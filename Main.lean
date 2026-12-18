/-
  Main.lean
  Native Lean 4 Certified Proof Engine & Narrative Compiler CLI (`vouchd`).

  Modes:
    1. Single-shot: `vouchd [verify] [file.json] [--json]`
       Exit codes: 0 = PROVED/VERIFIED, 2 = REJECTED (tamper/disk-diff/violation), 1 = parse/CLI error.
    2. Persistent warm daemon: `vouchd --serve`
       Reads one JSON request per line on stdin (up to 16 MB), evaluates via the certified
       O(N) Proof Engine and English Narrative Compiler with zero process-spawn overhead,
       and flushes one compact JSON response per line on stdout (always containing `"verified"`).

  Hardened per Audit CRIT-1 / HIGH-5 / MED-2:
    - Fail-closed strict JSON parsing (rejects unknown keys, type mismatches, non-objects,
      ambiguous dual fields, missing `contract`/`claims`, invalid path prefixes, duplicate
      conflicting snapshot entries).
    - Explicit `chainChecked` / `diskChecked` alongside accurate `chainIntact` / `diskReconciled`.
    - Clean IO error catching and strict CLI flag rejection.
-/
import Lean.Data.Json
import Vouch

open Lean
open Vouch

def maxRequestLineBytes : Nat := 16 * 1024 * 1024
def maxNatFieldValue : Nat := 9_007_199_254_740_991
def maxIntMagnitude  : Nat := 9_007_199_254_740_991
def maxFieldBytes    : Nat := 65536
def maxClaimsCount   : Nat := 256

private def parseBoundedStr (fieldName : String) (j : Json) : Except String String := do
  let s ← j.getStr?
  if s.utf8ByteSize > maxFieldBytes then
    throw s!"String field `{fieldName}` exceeds maximum allowed length ({maxFieldBytes} bytes)"
  return s

private def getBoundedStrField (j : Json) (k : String) : Except String String := do
  parseBoundedStr k (← j.getObjVal? k)

private def parseBoundedNat (j : Json) : Except String Nat := do
  match j with
  | .num n =>
    if n.exponent > 16 || n.mantissa < 0 || n.mantissa.natAbs > maxNatFieldValue then
      throw "Numeric magnitude exceeds bounded safe integer limit"
    let v ← FromJson.fromJson? (α := Nat) j
    if v > maxNatFieldValue then
      throw s!"Numeric value {v} exceeds maximum allowed ({maxNatFieldValue})"
    return v
  | _ => throw "Expected bounded non-negative integer"

private def parseBoundedInt (j : Json) : Except String Int := do
  match j with
  | .num n =>
    if n.exponent > 16 || n.mantissa.natAbs > maxIntMagnitude then
      throw "Numeric magnitude exceeds bounded safe integer limit"
    let v ← FromJson.fromJson? (α := Int) j
    if v.natAbs > maxIntMagnitude then
      throw s!"Signed integer magnitude exceeds maximum allowed ({maxIntMagnitude})"
    return v
  | _ => throw "Expected bounded signed integer"

private def getBoundedNatField (j : Json) (k : String) : Except String Nat := do
  parseBoundedNat (← j.getObjVal? k)

private def getBoundedIntField (j : Json) (k : String) : Except String Int := do
  parseBoundedInt (← j.getObjVal? k)

/-- Output-boundary sanitizer for serialized ledger/receipt lines: escapes Unicode bidi
    controls and redacts any event containing a secret marker so rejected receipts NEVER
    publish raw credentials to stdout/JSON (`#3`, `#17`, `#208`). -/
private def sanitizeLedgerLine (e : ActionEvent) (line : String) : String :=
  if isSecretEvent e then
    "[REDACTED: execution event contained a secret/credential marker]"
  else
    safeTruncateSanitize 1024 line

/-- Distinguish an actual secret/credential value in `taskTitle` (e.g. `ghp_<8+ alnum>`,
    `sk-ant-<8+ chars>`, PEM headers, or structural tokens) from benign prose naming a
    bare prefix like `"Add ghp_ token redaction"` (#10, #122). -/
private def hasTokenWithBody (pref : String) (minBody : Nat) (s : String) : Bool :=
  let prefCs := pref.toList
  let rec go : List Char → Bool
    | [] => false
    | cs@(_ :: rest) =>
      if Path.listHasPrefix prefCs cs then
        let body := (cs.drop prefCs.length).takeWhile fun c =>
          ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z') || ('0' ≤ c && c ≤ '9') || c == '_' || c == '-'
        if body.length ≥ minBody then true else go rest
      else go rest
  go s.toList

private def taskTitleHasCredentialValue (title : String) : Bool :=
  hasTokenWithBody "ghp_" 12 title ||
  hasTokenWithBody "gho_" 12 title ||
  hasTokenWithBody "ghs_" 12 title ||
  hasTokenWithBody "ghu_" 12 title ||
  hasTokenWithBody "github_pat_" 12 title ||
  hasTokenWithBody "sk-ant-" 12 title ||
  hasTokenWithBody "sk-proj-" 12 title ||
  Secrets.strContains title "-----BEGIN " ||
  Secrets.hasNpmTokenChars title.toList ||
  Secrets.hasAwsKeyChars title.toList ||
  Secrets.hasLegacyOpenAiKeyChars title.toList ||
  Secrets.hasStripeKeyChars title.toList ||
  Secrets.hasSlackTokenChars title.toList ||
  Secrets.hasGoogleApiKeyChars title.toList ||
  Secrets.hasHuggingFaceTokenChars title.toList

def parseActionEvent (j : Json) : Except String ActionEvent := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "fileCreated" =>
    let path ← getBoundedStrField j "path"
    let sha  ← getBoundedStrField j "sha256"
    let sz   ← getBoundedNatField j "bytes"
    return .fileCreated path sha sz
  | "fileEdited" =>
    let path ← getBoundedStrField j "path"
    let oldH ← getBoundedStrField j "oldHash"
    let newH ← getBoundedStrField j "newHash"
    return .fileEdited path oldH newH
  | "fileDeleted" =>
    let path ← getBoundedStrField j "path"
    return .fileDeleted path
  | "commandRun" =>
    let cmd  ← getBoundedStrField j "cmd"
    let code ← getBoundedIntField j "exitCode"
    let outH ← getBoundedStrField j "stdoutHash"
    return .commandRun cmd code outH
  | "networkCall" =>
    let host  ← getBoundedStrField j "host"
    let port  ← getBoundedNatField j "port"
    let bytes ← getBoundedNatField j "bytesSent"
    return .networkCall host port bytes
  | "testRun" =>
    let suite  ← getBoundedStrField j "suite"
    let passed ← getBoundedNatField j "passed"
    let failed ← getBoundedNatField j "failed"
    return .testRun suite passed failed
  | "secretDetected" =>
    let loc ← getBoundedStrField j "location"
    let pat ← getBoundedStrField j "pattern"
    return .secretDetected loc pat
  | other => throw s!"Unknown ActionEvent kind: {other}"

def parseTraceRecord (j : Json) : Except String TraceRecord := do
  let seq       ← getBoundedNatField j "seq"
  let prevHash  ← j.getObjValAs? String "prevHash"
  let eventJson ← j.getObjVal? "event"
  let event     ← parseActionEvent eventJson
  let entryHash ← j.getObjValAs? String "entryHash"
  return { seq, prevHash, event, entryHash }

def parseArrayWith {α : Type} (f : Json → Except String α) (j : Json) : Except String (List α) := do
  let arr ← j.getArr?
  let mut out : List α := []
  for item in arr do
    let v ← f item
    out := v :: out
  return out.reverse

def parseClaim (j : Json) : Except String Claim := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "onlyTouchedDir" =>
    let raw ← j.getObjValAs? String "dirPrefix"
    match Path.canonicalize? raw with
    | some _ => return .onlyTouchedDir raw
    | none   => throw s!"Claim `onlyTouchedDir` contains invalid or unsafe path prefix: `{raw}`"
  | "zeroNetworkCalls"   => return .zeroNetworkCalls
  | "allowedHosts"       =>
    let hs ← parseArrayWith (·.getStr?) (← j.getObjVal? "hosts")
    return .allowedHosts hs
  | "zeroFilesDeleted"   => return .zeroFilesDeleted
  | "zeroSecretsExposed" => return .zeroSecretsExposed
  | "maxFilesModified"   => return .maxFilesModified (← getBoundedNatField j "limit")
  | "createdFile" =>
    let raw ← j.getObjValAs? String "path"
    match Path.canonicalize? raw with
    | some _ => return .createdFile raw
    | none   => throw s!"Claim `createdFile` contains invalid or unsafe path: `{raw}`"
  | "commandSucceeded"   => return .commandSucceeded (← j.getObjValAs? String "cmd")
  | "allTestsPassed"     => return .allTestsPassed (← getBoundedNatField j "minPassed")
  | "exactActionCount"   => return .exactActionCount (← getBoundedNatField j "count")
  | other                => throw s!"Unknown Claim kind: {other}"

def parseSnapshotEntry (j : Json) : Except String (String × String) := do
  let p ← j.getObjValAs? String "path"
  let h ← j.getObjValAs? String "sha256"
  return (p, h)

/-- Parse and normalize a snapshot array, rejecting conflicting duplicate canonical keys (Audit LOW-3). -/
def parseStrictSnapshot (label : String) (j : Json) : Except String World.AssocFs := do
  let entries ← parseArrayWith parseSnapshotEntry j
  let mut acc : World.AssocFs := World.emptyFs
  for (p, h) in entries do
    let k := World.normKey p
    match acc[k]? with
    | some prev =>
      if prev != h then
        throw s!"{label}: conflicting duplicate canonical path `{k}` ({prev} vs {h})"
    | none =>
      acc := acc.insert k h
  return acc

/-- Strict key lookup helpers (Audit CRIT-1): absent key -> default, present wrong type/null -> error! -/
private def lookupKey? (kvs : List (String × Json)) (k : String) : Option Json :=
  (kvs.find? (fun (key, _) => key == k)).map Prod.snd

private def parseOptField {α : Type} (kvs : List (String × Json)) (k : String)
    (decoder : Json → Except String α) : Except String (Option α) := do
  match lookupKey? kvs k with
  | none => return none
  | some v =>
    match decoder v with
    | .ok x    => return some x
    | .error e => throw s!"Contract field `{k}` invalid: {e}"

private def parseOptFieldDefault {α : Type} (kvs : List (String × Json)) (k : String)
    (dft : α) (decoder : Json → Except String α) : Except String α := do
  match ← parseOptField kvs k decoder with
  | some x => return x
  | none   => return dft

private def protectedPolicyPrefixes : List String :=
  [ ".vouchd.json", ".vouchdignore", ".gitignore", ".cursorignore", ".geminiignore" ]

private def validatePathPrefix (fieldName s : String) : Except String String := do
  match Path.canonicalize? s with
  | some _ => return s
  | none   => throw s!"Contract field `{fieldName}` contains invalid or unsafe path prefix: `{s}`"

/-- Disprove-Hardening (Stage 0 Engine Audit + Apiiro late-2026 parity):
    Protected policy/ignore files (`.vouchd.json`, `.vouchdignore`, `.gitignore`,
    `.cursorignore`, `.geminiignore`) can NEVER be added to `ignoredPrefixes` inside
    the Lean 4 binary. -/
private def validateIgnoredPrefix (fieldName s : String) : Except String String := do
  match Path.canonicalize? s with
  | none => throw s!"Contract field `{fieldName}` contains invalid or unsafe path prefix: `{s}`"
  | some norm =>
    if protectedPolicyPrefixes.contains norm.toLower then
      throw s!"Contract field `{fieldName}` cannot ignore protected policy file: `{s}`"
    return s

private def allowedContractKeys : List String :=
  [ "taskTitle", "allowedDir", "allowedDirs", "forbiddenPaths", "forbiddenCommands"
  , "offlineOnly", "allowedHosts"
  , "forbidDeletes", "forbidSecrets", "maxFilesModified"
  , "requiredFiles", "requiredCommands", "minTestsPassed"
  , "requireFreshTests", "requireCleanProofBuild", "expectedActions", "ignoredPrefixes" ]

private def validateCommandPattern (fieldName s : String) : Except String String := do
  if (normalizeCommandText s).isEmpty then
    throw s!"Contract field `{fieldName}` contains empty or whitespace-only command pattern"
  return s

/-- Fail-closed strict contract parser (Audit CRIT-1). -/
def parseContract (j : Json) : Except String TaskContract := do
  let obj ← j.getObj?
  let kvs := obj.toList
  for (k, _) in kvs do
    if !allowedContractKeys.contains k then
      throw s!"Unknown contract key `{k}` (fail-closed validation)"
  let taskTitle        ← parseOptFieldDefault kvs "taskTitle" "Untitled Agent Task" (parseBoundedStr "taskTitle")
  let allowedDirRaw    ← parseOptField kvs "allowedDir" (·.getStr?)
  let allowedDir       ← match allowedDirRaw with
    | none   => pure none
    | some d => pure (some (← validatePathPrefix "allowedDir" d))
  let allowedDirsRawOpt ← parseOptField kvs "allowedDirs" (parseArrayWith (·.getStr?))
  let allowedDirs : Option (List String) ← match allowedDirsRawOpt with
    | none => pure none
    | some rawList =>
      let mut allowedDirsAcc : List String := []
      for d in rawList do
        let validDir ← validatePathPrefix "allowedDirs" d
        allowedDirsAcc := validDir :: allowedDirsAcc
      pure (some allowedDirsAcc.reverse)
  let forbiddenPathsRaw ← parseOptFieldDefault kvs "forbiddenPaths" [] (parseArrayWith (·.getStr?))
  let mut forbiddenPathsAcc : List String := []
  for fp in forbiddenPathsRaw do
    let validFp ← validatePathPrefix "forbiddenPaths" fp
    forbiddenPathsAcc := validFp :: forbiddenPathsAcc
  let forbiddenCmdsRaw ← parseOptFieldDefault kvs "forbiddenCommands" [] (parseArrayWith (·.getStr?))
  let mut forbiddenCmdsAcc : List String := []
  for pat in forbiddenCmdsRaw do
    let validPat ← validateCommandPattern "forbiddenCommands" pat
    forbiddenCmdsAcc := validPat :: forbiddenCmdsAcc
  let offlineOnly      ← parseOptFieldDefault kvs "offlineOnly" false (·.getBool?)
  let allowedHosts     ← parseOptField kvs "allowedHosts" (parseArrayWith (·.getStr?))
  let forbidDeletes    ← parseOptFieldDefault kvs "forbidDeletes" true (·.getBool?)
  let forbidSecrets    ← parseOptFieldDefault kvs "forbidSecrets" true (·.getBool?)
  if forbidSecrets && taskTitleHasCredentialValue taskTitle then
    throw "Contract field `taskTitle` contains a credential value while `forbidSecrets` is enabled"
  let maxFilesModified ← parseOptField kvs "maxFilesModified" parseBoundedNat
  let requiredFiles    ← parseOptFieldDefault kvs "requiredFiles" [] (parseArrayWith (parseBoundedStr "requiredFiles"))
  let requiredCommands ← parseOptFieldDefault kvs "requiredCommands" [] (parseArrayWith (parseBoundedStr "requiredCommands"))
  let minTestsPassed   ← parseOptField kvs "minTestsPassed" parseBoundedNat
  let requireFresh     ← parseOptFieldDefault kvs "requireFreshTests" false (·.getBool?)
  let requireCleanLean ← parseOptFieldDefault kvs "requireCleanProofBuild" false (·.getBool?)
  let expectedActions  ← parseOptField kvs "expectedActions" parseBoundedNat
  let ignoredRaw       ← parseOptFieldDefault kvs "ignoredPrefixes" [] (parseArrayWith (parseBoundedStr "ignoredPrefixes"))
  let forbiddenList    := forbiddenPathsAcc.reverse
  let mut ignoredPrefixes : List String := []
  for pref in ignoredRaw do
    let validPref ← validateIgnoredPrefix "ignoredPrefixes" pref
    -- Engine parity (#113): never let an ignoredPrefix shadow an explicitly forbidden path or required deliverable.
    let shadowsForbidden := forbiddenList.any (fun fp =>
      Path.isStrictlyWithinCaseInsensitive validPref fp || Path.isStrictlyWithinCaseInsensitive fp validPref)
    let shadowsRequired := requiredFiles.any (fun rf =>
      Path.isStrictlyWithinCaseInsensitive validPref rf)
    if !shadowsForbidden && !shadowsRequired then
      ignoredPrefixes := validPref :: ignoredPrefixes
  return {
    taskTitle         := taskTitle
    allowedDir        := allowedDir
    allowedDirs       := allowedDirs
    forbiddenPaths    := forbiddenList
    forbiddenCommands := forbiddenCmdsAcc.reverse
    offlineOnly       := offlineOnly
    allowedHosts      := allowedHosts
    forbidDeletes     := forbidDeletes
    forbidSecrets     := forbidSecrets
    maxFilesModified  := maxFilesModified
    requiredFiles     := requiredFiles
    requiredCommands  := requiredCommands
    minTestsPassed    := minTestsPassed
    requireFreshTests      := requireFresh
    requireCleanProofBuild := requireCleanLean
    expectedActions        := expectedActions
    ignoredPrefixes   := ignoredPrefixes.reverse
  }

private def allowedTopLevelKeys : List String :=
  [ "records", "genesis", "trace", "preSnapshot", "postSnapshot"
  , "contract", "claims", "ignoredPrefixes" ]

/-- Trusted in-memory prefix cache for warm `vouchd --serve` sessions.
    Backed by `Vouch.verifyChain_append`, `Vouch.findChainTamper_append_of_valid_prefix`,
    and `Vouch.chainHead_append`: verifies only newly appended `delta` records in O(|delta|)
    SHA-256 work while preserving 100% equivalence to full-history verification. -/
structure VerifiedChainPrefix where
  records : List TraceRecord
  len     : Nat
  head    : String

abbrev ChainCache := Std.HashMap String VerifiedChainPrefix

def maxChainCacheEntries : Nat := 16

/-- Pure core request evaluator with optional verified-prefix cache,
    returning `(ok, responseJson, humanText, updatedCache)`. -/
def evaluateRequestWithCache (cache : ChainCache) (parsed : Json) :
    Except String (Bool × Json × String × ChainCache) := do
  let topObj ← parsed.getObj?
  let topKvs := topObj.toList
  for (k, _) in topKvs do
    if !allowedTopLevelKeys.contains k then
      throw s!"Unknown top-level request key `{k}` (fail-closed validation)"

  let hasRecords  := (lookupKey? topKvs "records").isSome
  let hasTrace    := (lookupKey? topKvs "trace").isSome
  let hasContract := (lookupKey? topKvs "contract").isSome
  let hasClaims   := (lookupKey? topKvs "claims").isSome

  if hasRecords && hasTrace then
    throw "Ambiguous request: provide either `records` (with `genesis`) OR `trace`, not both"
  if !hasRecords && !hasTrace then
    throw "Missing required trace input: provide `records` (with `genesis`) or `trace`"
  if hasContract && hasClaims then
    throw "Ambiguous request: provide either `contract` OR `claims`, not both"
  if !hasContract && !hasClaims then
    throw "Missing verification target: provide either `contract` or `claims`"

  let (trace, hasChain, chainOk, chainError, headHash, nextCache) ←
    match lookupKey? topKvs "records" with
    | some recJson =>
      let genesis ← match lookupKey? topKvs "genesis" with
        | some gj => gj.getStr?
        | none    => throw "Missing required `genesis` string for `records`"
      let recs ← parseArrayWith parseTraceRecord recJson
      let (ok, err, head) :=
        match cache[genesis]? with
        | some entry =>
          if recs.length ≥ entry.len && recs.take entry.len == entry.records then
            let delta := recs.drop entry.len
            (verifyChainSuffix entry.head entry.len delta,
             findChainTamperSuffix entry.head entry.len delta,
             chainHead entry.head delta)
          else
            (verifyChain genesis recs, findChainTamper genesis recs, chainHead genesis recs)
        | none =>
          (verifyChain genesis recs, findChainTamper genesis recs, chainHead genesis recs)
      let updatedCache :=
        if ok then
          let base :=
            if cache.size ≥ maxChainCacheEntries && !cache.contains genesis then ∅ else cache
          base.insert genesis { records := recs, len := recs.length, head := head }
        else
          cache
      pure (recs.map (·.event), true, ok, err, head, updatedCache)
    | none =>
      let traceJson := (lookupKey? topKvs "trace").getD (Json.arr #[])
      let t ← parseArrayWith parseActionEvent traceJson
      pure (t, false, true, none, "", cache)

  let hasPreFs := (lookupKey? topKvs "preSnapshot").isSome
  let preFs : World.AssocFs ← match lookupKey? topKvs "preSnapshot" with
    | some j => parseStrictSnapshot "preSnapshot" j
    | none   => pure World.emptyFs

  let optPostFs : Option World.AssocFs ← match lookupKey? topKvs "postSnapshot" with
    | some j => pure (some (← parseStrictSnapshot "postSnapshot" j))
    | none   => pure none

  match lookupKey? topKvs "contract" with
  | some contractJson =>
    let contract ← parseContract contractJson
    if (compileContract contract).isEmpty && !hasChain && optPostFs.isNone then
      throw "Vacuous verification rejected: contract compiled to 0 clauses with neither hash-chain `records` nor `postSnapshot` disk check"
    let report := compileEnglishReport contract preFs trace optPostFs hasChain chainOk headHash chainError hasPreFs
    let ok := report.verdict == .provedCompliant
    let safeLedger := List.zipWith sanitizeLedgerLine trace report.ledger
    let clauseObjs := report.clauses.map fun cl =>
      Json.mkObj [
        ("requirement", Json.str cl.requirement),
        ("proved", Json.bool cl.proved),
        ("evidence", Json.str cl.evidence)
      ]
    let outObj := Json.mkObj [
      ("verified", Json.bool ok),
      ("taskTitle", Json.str report.taskTitle),
      ("verdict", Json.str (match report.verdict with
        | .provedCompliant            => "PROVED_COMPLIANT"
        | .rejectedChainTampered      => "REJECTED_CHAIN_TAMPERED"
        | .rejectedUnattestedDiskDiff => "REJECTED_UNATTESTED_DISK_DIFF"
        | .rejectedContractViolated   => "REJECTED_CONTRACT_VIOLATED")),
      ("chainChecked", Json.bool report.chainChecked),
      ("chainIntact", Json.bool report.chainIntact),
      ("chainHead", Json.str report.chainHead),
      ("chainError", match report.chainError with | none => Json.null | some e => Json.str e),
      ("diskChecked", Json.bool report.diskChecked),
      ("diskReconciled", Json.bool report.diskReconciled),
      ("diskDiffs", Json.arr (report.diskDiffs.map Json.str).toArray),
      ("metrics", Json.mkObj [
        ("totalActions", Json.num report.metrics.totalActions),
        ("mutationCount", Json.num report.metrics.mutationCount),
        ("deleteCount", Json.num report.metrics.deleteCount),
        ("networkCount", Json.num report.metrics.networkCount),
        ("secretCount", Json.num report.metrics.secretCount),
        ("testRunCount", Json.num report.metrics.testRunCount),
        ("testFailCount", Json.num report.metrics.testFailCount),
        ("totalTestsPassed", Json.num report.metrics.totalTestsPassed),
        ("testsFresh", Json.bool report.metrics.testsFresh)
      ]),
      ("actionCount", Json.num trace.length),
      ("summary", Json.str report.summary),
      ("clauses", Json.arr clauseObjs.toArray),
      ("ledger", Json.arr (safeLedger.map Json.str).toArray)
    ]
    let mut lines : Array String := #[
      "============================================================",
      report.summary,
      "============================================================"
    ]
    if report.chainChecked then
      match report.chainError with
      | none   => lines := lines.push s!"\n[CHAIN]   SHA-256 INTACT (head={report.chainHead})"
      | some e => lines := lines.push s!"\n[CHAIN]   TAMPERED -> {e}"
    if !report.diskDiffs.isEmpty then
      lines := lines.push "\n[UNATTESTED DISK DIFFS (SHELL BYPASS OR PRE-EDIT CONTINUITY VIOLATION)]"
      for diff in report.diskDiffs do
        lines := lines.push s!"  ! {diff}"
    lines := lines.push "\n[CONTRACT CLAUSES]"
    for cl in report.clauses do
      let tag := if cl.proved then "[PROVED]  " else "[VIOLATED]"
      lines := lines.push s!"  {tag} {cl.requirement}"
      lines := lines.push s!"             {cl.evidence}"
    lines := lines.push s!"\n[PROVED ENGLISH LEDGER] ({safeLedger.length} actions, 0 omitted)"
    let mut idx := 1
    for line in safeLedger do
      lines := lines.push s!"  {idx}. {line}"
      idx := idx + 1
    return (ok, outObj, String.intercalate "\n" lines.toList, nextCache)
  | none =>
    let claimsJson := (lookupKey? topKvs "claims").getD (Json.arr #[])
    let rawClaims ← parseArrayWith parseClaim claimsJson
    if rawClaims.length > maxClaimsCount then
      throw s!"Too many claims ({rawClaims.length}); maximum allowed is {maxClaimsCount}"
    if rawClaims.isEmpty && !hasChain && optPostFs.isNone then
      throw "Vacuous verification rejected: `claims` is empty with neither hash-chain `records` nor `postSnapshot` disk check"
    let mut seenKeys : Std.HashSet String := ∅
    let mut claims : List Claim := []
    for c in rawClaims do
      let key := toString (repr c)
      if !seenKeys.contains key then
        seenKeys := seenKeys.insert key
        claims := c :: claims
    claims := claims.reverse
    let topIgnoredRaw ← parseOptFieldDefault topKvs "ignoredPrefixes" [] (parseArrayWith (·.getStr?))
    let mut ignoredAcc : List String := []
    for pref in topIgnoredRaw do
      let validPref ← validateIgnoredPrefix "ignoredPrefixes" pref
      ignoredAcc := validPref :: ignoredAcc
    let ignoredPrefixes := ignoredAcc.reverse
    let d := buildDigestFrom preFs trace
    let rawDiffs := computeDiskDiffs ignoredPrefixes d optPostFs hasPreFs
    let diskChecked := optPostFs.isSome
    let diskOk := rawDiffs.isEmpty
    let ops := claims.map claimToOp
    let claimsOk := ops.all (fastEvalOp trace d)
    let verdictOk := chainOk && diskOk && claimsOk
    let receipt := List.zipWith sanitizeLedgerLine trace (renderTraceReceipt trace)
    let claimObjs : List Json := claims.map fun c =>
      let line := provePolicyOpLine trace d (claimToOp c)
      let cStr := truncateDisplayStr 512 (sanitizeDisplayStr (renderClaim c))
      if line.proved then
        Json.mkObj [
          ("claim", Json.str cStr),
          ("status", Json.str "PROVED"),
          ("evidence", Json.str line.evidence)
        ]
      else
        Json.mkObj [
          ("claim", Json.str cStr),
          ("status", Json.str "REJECTED"),
          ("reason", Json.str line.evidence)
        ]
    let safeDiffs := rawDiffs.map (fun x => truncateDisplayStr 512 (sanitizeDisplayStr (World.renderDiff x)))
    let outObj := Json.mkObj [
      ("verified", Json.bool verdictOk),
      ("chainChecked", Json.bool hasChain),
      ("chainIntact", Json.bool (hasChain && chainOk)),
      ("chainError", match chainError with | none => Json.null | some e => Json.str (sanitizeDisplayStr e)),
      ("chainHead", Json.str (sanitizeDisplayStr headHash)),
      ("diskChecked", Json.bool diskChecked),
      ("diskReconciled", Json.bool (diskChecked && diskOk)),
      ("diskDiffs", Json.arr (safeDiffs.map Json.str).toArray),
      ("actionCount", Json.num trace.length),
      ("claims", Json.arr claimObjs.toArray),
      ("receipt", Json.arr (receipt.map Json.str).toArray)
    ]
    let mut lines : Array String := #["============================================================"]
    if verdictOk then
      lines := lines.push "vouchd VERDICT: VERIFIED (ALL CLAIMS MATHEMATICALLY PROVED)"
    else if !chainOk then
      lines := lines.push "vouchd VERDICT: REJECTED (TRACE HASH-CHAIN TAMPERED)"
    else if !diskOk then
      lines := lines.push "vouchd VERDICT: REJECTED (UNATTESTED OS DISK DIFF)"
    else
      lines := lines.push "vouchd VERDICT: REJECTED (AGENT LIE / VIOLATION DETECTED)"
    lines := lines.push "============================================================"
    if hasChain then
      match chainError with
      | none   => lines := lines.push s!"\n[0] SHA-256 HASH CHAIN: INTACT (head={headHash}, {trace.length} records)"
      | some e => lines := lines.push s!"\n[0] SHA-256 HASH CHAIN: TAMPERED!\n    -> {e}"
    lines := lines.push "\n[1] CLAIM VERIFICATION (checked against ground-truth OS trace):"
    for c in claims do
      let line := provePolicyOpLine trace d (claimToOp c)
      if line.proved then
        lines := lines.push s!"  [PROVED]   {renderClaim c}"
      else
        lines := lines.push s!"  [REJECTED] {renderClaim c}"
        lines := lines.push s!"             -> {line.evidence}"
    lines := lines.push s!"\n[2] VERIFIED PLAIN-ENGLISH EXECUTION RECEIPT ({receipt.length} total actions, 0 omitted):"
    let mut idx := 1
    for line in receipt do
      lines := lines.push s!"  {idx}. {line}"
      idx := idx + 1
    return (verdictOk, outObj, String.intercalate "\n" lines.toList, nextCache)

def evaluateRequest (parsed : Json) : Except String (Bool × Json × String) := do
  let (ok, outObj, humanText, _) ← evaluateRequestWithCache ∅ parsed
  return (ok, outObj, humanText)

/-- Persistent warm NDJSON server loop (`vouchd --serve`): eliminates per-call OS process spawn
    and caches verified session chain prefixes for O(|delta|) incremental SHA-256 verification.
    Uses line-buffered `stdin.getLine` so interactive pipes return immediately on `\n`, enforces
    `maxRequestLineBytes`, and ALWAYS emits `"verified": false` on error. -/
def runServeLoop : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let mut cache : ChainCache := ∅
  repeat do
    let line ← try
      stdin.getLine
    catch e => do
      IO.eprintln s!"vouchd --serve stdin read error: {e}"
      return 1
    if line.isEmpty then
      break
    if line.utf8ByteSize > maxRequestLineBytes then
      let errJson := Json.mkObj [
        ("verified", Json.bool false),
        ("error", Json.str s!"Request exceeds max size ({maxRequestLineBytes} bytes)")
      ]
      try
        stdout.putStrLn errJson.compress
        stdout.flush
      catch _ => return 0
      continue
    let trimmed := line.trimAscii.toString
    if trimmed.isEmpty then
      continue
    let respJson : Json ←
      match Json.parse trimmed with
      | .error e => pure (Json.mkObj [("verified", Json.bool false), ("error", Json.str s!"JSON parse error: {e}")])
      | .ok j =>
        match evaluateRequestWithCache cache j with
        | .error e => pure (Json.mkObj [("verified", Json.bool false), ("error", Json.str e)])
        | .ok (_, outJson, _, nextCache) => do
          cache := nextCache
          pure outJson
    try
      stdout.putStrLn respJson.compress
      stdout.flush
    catch _ =>
      return 0
  return 0

def engineVersion : String := "vouchd v0.4.4 (Lean 4.37.0)"

def main (args : List String) : IO UInt32 := do
  let mut serve := false
  let mut jsonOut := false
  let mut showVersion := false
  let mut posArgs : List String := []
  for a in args do
    if a == "--serve" then
      serve := true
    else if a == "--json" then
      jsonOut := true
    else if a == "--version" || a == "-V" then
      showVersion := true
    else if a == "verify" then
      pure ()
    else if a.startsWith "-" then
      IO.eprintln s!"Unknown CLI flag: {a}"
      return 1
    else
      posArgs := posArgs ++ [a]

  if showVersion then
    IO.println engineVersion
    return 0

  if serve then
    if !posArgs.isEmpty then
      IO.eprintln "Usage error: --serve does not accept positional file arguments"
      return 1
    return ← runServeLoop

  let raw ← match posArgs with
    | [] =>
      try
        let stdin ← IO.getStdin
        stdin.readToEnd
      catch e => do
        IO.eprintln s!"Failed to read stdin: {e}"
        return 1
    | [filePath] =>
      try
        IO.FS.readFile filePath
      catch e => do
        IO.eprintln s!"Failed to read file `{filePath}`: {e}"
        return 1
    | _ => do
      IO.eprintln "Usage error: expected at most one input JSON file path"
      return 1

  let parsed ← match Json.parse raw with
    | .ok j => pure j
    | .error e => do IO.eprintln s!"JSON parse error: {e}"; return 1
  match evaluateRequest parsed with
  | .error e => do
    IO.eprintln e
    return 1
  | .ok (ok, outJson, humanText) => do
    if jsonOut then
      IO.println outJson.pretty
    else
      IO.println humanText
    if ok then return 0 else return 2
