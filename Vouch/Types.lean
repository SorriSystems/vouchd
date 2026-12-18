/-
  Vouch.Types
  Core typed execution trace, hash-chained record, and agent claim model for
  Proof-Carrying Agent Verification.

  An AI agent's internal reasoning (even unreadable neuralese or emergent agent-speak)
  is treated as an untrusted black box. Only real OS/sandbox tool executions recorded
  in the hash-chained `Trace` are ground truth.
-/

import Std.Data.HashMap
import Vouch.Secrets

namespace Vouch

/-- A single ground-truth execution event logged by the sandboxed tool runtime. -/
inductive ActionEvent where
  | fileCreated    (path : String) (sha256 : String) (bytes : Nat)
  | fileEdited     (path : String) (oldHash : String) (newHash : String)
  | fileDeleted    (path : String)
  | commandRun     (cmd : String) (exitCode : Int) (stdoutHash : String)
  | networkCall    (host : String) (port : Nat) (bytesSent : Nat)
  | testRun        (suite : String) (passed : Nat) (failed : Nat)
  | secretDetected (location : String) (pattern : String)
  deriving Repr, BEq, DecidableEq

/-- Ordered ground-truth execution trace produced by the sandboxed runtime. -/
abbrev Trace := List ActionEvent

/-- A tamper-evident hash-chained trace record linking `prevHash -> seq -> event -> entryHash`. -/
structure TraceRecord where
  seq       : Nat
  prevHash  : String
  event     : ActionEvent
  entryHash : String
  deriving Repr, BEq, DecidableEq

/-- Structured factual claims an AI agent wants to assert in its reply to the user. -/
inductive Claim where
  /-- Every file create/edit/delete stays strictly inside `dirPrefix` (and no `..` traversal). -/
  | onlyTouchedDir (dirPrefix : String)
  /-- Zero outbound or inbound network calls occurred during execution. -/
  | zeroNetworkCalls
  /-- Every network call (if any) strictly targeted one of `hosts` (DNS-normalized, optional `:port`). -/
  | allowedHosts (hosts : List String)
  /-- Zero files were deleted during execution. -/
  | zeroFilesDeleted
  /-- Zero secrets/tokens/keys were detected in written files, commands, hosts, or paths. -/
  | zeroSecretsExposed
  /-- At most `limit` filesystem mutations (create + edit + delete) occurred. -/
  | maxFilesModified (limit : Nat)
  /-- At least one `fileCreated` event created `path` (canonicalized). -/
  | createdFile (path : String)
  /-- The FINAL execution of `cmd` in the trace exited with code 0. -/
  | commandSucceeded (cmd : String)
  /-- At least one `testRun` occurred, every test suite's latest run has 0 failures, and latest unique-suite passed >= minPassed. -/
  | allTestsPassed (minPassed : Nat)
  /-- Completeness claim: total number of real actions executed equals `n` (no silent extra actions). -/
  | exactActionCount (n : Nat)
  deriving Repr, BEq, DecidableEq

/-- Normalize ASCII uppercase chars to lowercase and strip trailing DNS root dots (`.`). -/
def normalizeHost (h : String) : String :=
  let lowered := h.toList.map fun c =>
    if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c
  let rec dropDots : List Char → List Char
    | '.' :: rest => dropDots rest
    | other => other
  String.ofList (dropDots lowered.reverse).reverse

/-- Match `(host, port)` against an allowlist entry (`"api.github.com"` or `"api.github.com:443"`). -/
def hostMatchesEntry (host : String) (port : Nat) (entry : String) : Bool :=
  let normH := normalizeHost host
  let normE := normalizeHost entry
  if normE.toList.contains ':' then
    s!"{normH}:{port}" == normE
  else
    normH == normE

/-- True iff `e` touches a filesystem path that escapes `dirPrefix`
    (enforced uniformly via hardened `Path.isStrictlyWithin`). -/
def eventEscapesDir (dirPrefix : String) : ActionEvent → Bool
  | .fileCreated p _ _ => !Path.isStrictlyWithin dirPrefix p
  | .fileEdited  p _ _ => !Path.isStrictlyWithin dirPrefix p
  | .fileDeleted p     => !Path.isStrictlyWithin dirPrefix p
  | _                  => false

/-- True iff `e` touches a filesystem path that is NOT strictly within ANY directory in `dirs`.
    Empty `dirs` rejects every file mutation (fail-closed). Non-file events return `false`. -/
def eventEscapesDirs (dirs : List String) : ActionEvent → Bool
  | .fileCreated p _ _ => !(dirs.any (fun d => Path.isStrictlyWithin d p))
  | .fileEdited  p _ _ => !(dirs.any (fun d => Path.isStrictlyWithin d p))
  | .fileDeleted p     => !(dirs.any (fun d => Path.isStrictlyWithin d p))
  | _                  => false

/-- True iff `p` matches ANY forbidden path prefix in `forbidden` (case-insensitively for
    Windows/macOS parity), OR fails canonicalization (parent traversal `..`, trailing dot/space
    aliases `keys.pem.`/`keys.pem `, absolute/UNC/drive paths, NUL/control chars) while
    `forbidden` is non-empty. -/
def pathMatchesForbidden (forbidden : List String) (p : String) : Bool :=
  if forbidden.isEmpty then false
  else
    match Path.canonicalSegments? p with
    | none   => true
    | some _ => forbidden.any (fun pref => Path.isStrictlyWithinCaseInsensitive pref p)

/-- True iff `e` creates, edits, or deletes a file at or inside any forbidden path prefix
    (or uses an uncanonicalizable/traversal path while `forbidden` is non-empty). -/
def eventTouchesForbiddenPath (forbidden : List String) : ActionEvent → Bool
  | .fileCreated p _ _ => pathMatchesForbidden forbidden p
  | .fileEdited  p _ _ => pathMatchesForbidden forbidden p
  | .fileDeleted p     => pathMatchesForbidden forbidden p
  | _                  => false

/-- True iff `c` is ASCII whitespace (` `, `\t`, `\n`, `\r`). -/
def isAsciiSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- ASCII uppercase-to-lowercase conversion (total, kernel-reducible). -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def normalizeCmdChars : Bool → List Char → List Char
  | _, [] => []
  | prevSpace, c :: rest =>
    if isAsciiSpace c then
      normalizeCmdChars true rest
    else
      let lc := asciiLowerChar c
      if prevSpace then ' ' :: lc :: normalizeCmdChars false rest
      else lc :: normalizeCmdChars false rest

/-- Canonicalize command or forbidden-command pattern text: ASCII lowercase + collapse
    contiguous whitespace into single `' '` + strip leading/trailing whitespace.
    Defeats case-variation and extra-whitespace evasions (`GIT  COMMIT\t--NO-VERIFY`). -/
def normalizeCommandText (s : String) : List Char :=
  match normalizeCmdChars false s.toList with
  | ' ' :: rest => rest
  | other       => other

/-- True iff `cmd` contains forbidden command pattern `pattern` after canonical
    ASCII lowercasing and whitespace collapsing. Empty/whitespace-only patterns never match. -/
def commandMatchesPattern (pattern cmd : String) : Bool :=
  let pat := normalizeCommandText pattern
  if pat.isEmpty then false
  else Secrets.listContainsSublist pat (normalizeCommandText cmd)

/-- True iff `e` is a `commandRun` whose command string matches any pattern in `patterns`. -/
def eventRunsForbiddenCommand (patterns : List String) : ActionEvent → Bool
  | .commandRun cmd _ _ => patterns.any (fun pat => commandMatchesPattern pat cmd)
  | _                   => false

private def listEndsWith (suf xs : List Char) : Bool :=
  Path.listHasPrefix suf.reverse xs.reverse

private def trimTrailDotSpaceRev : List Char → List Char
  | '.' :: rest => trimTrailDotSpaceRev rest
  | ' ' :: rest => trimTrailDotSpaceRev rest
  | other       => other

private def lastPathSegmentChars (cs : List Char) : List Char :=
  let rec go (cur : List Char) : List Char → List Char
    | [] => cur.reverse
    | '/' :: rest => go [] rest
    | '\\' :: rest => go [] rest
    | c :: rest => go (c :: cur) rest
  go [] cs

/-- True iff path `p` refers to a Lean 4 source or toolchain/build manifest file at any depth
    (`.lean`, `lakefile.toml`, `lakefile.lean`, `lean-toolchain`, `lake-manifest.json`),
    defeating trailing-space/dot aliases (`Vouch/X.lean `) and nested package manifests. -/
def isLeanSourcePath (p : String) : Bool :=
  let rawLower := (Path.canonicalizeOrRaw p).toList.map asciiLowerChar
  let trimmed := (trimTrailDotSpaceRev rawLower.reverse).reverse
  let base := lastPathSegmentChars trimmed
  listEndsWith ['.','l','e','a','n'] trimmed ||
  base == ['l','a','k','e','f','i','l','e','.','t','o','m','l'] ||
  base == ['l','a','k','e','f','i','l','e','.','l','e','a','n'] ||
  base == ['l','e','a','n','-','t','o','o','l','c','h','a','i','n'] ||
  base == ['l','a','k','e','-','m','a','n','i','f','e','s','t','.','j','s','o','n']

/-- True iff `e` creates, edits, or deletes a Lean 4 source/manifest file. -/
def isLeanMutationEvent : ActionEvent → Bool
  | .fileCreated p _ _ => isLeanSourcePath p
  | .fileEdited  p _ _ => isLeanSourcePath p
  | .fileDeleted p     => isLeanSourcePath p
  | _                  => false

private def isShellMetaChar (c : Char) : Bool :=
  c == '|' || c == ';' || c == '&' || c == '`' || c == '$' ||
  c == '>' || c == '<' || c == '(' || c == ')' || c == '\n' || c == '\r'

private def splitSpaceChars (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | ' ' :: rest =>
      if cur.isEmpty then go [] rest
      else cur.reverse :: go [] rest
    | c :: rest => go (c :: cur) rest
  go [] cs

private def isLakeExeToken (tok : List Char) : Bool :=
  let base := lastPathSegmentChars tok
  base == ['l','a','k','e'] || base == ['l','a','k','e','.','e','x','e']

private def isUnsafeLakeBuildArg (arg : List Char) : Bool :=
  arg == ['-','h'] ||
  arg == ['-','-','h','e','l','p'] ||
  arg == ['-','v'] ||
  arg == ['-','-','v','e','r','s','i','o','n'] ||
  arg == ['-','-','d','r','y','-','r','u','n'] ||
  arg == ['-','-','n','o','-','b','u','i','l','d'] ||
  arg == ['-','-','o','l','d'] ||
  arg == ['-','d'] ||
  Path.listHasPrefix ['-','-','d','i','r'] arg ||
  arg == ['-','f'] ||
  Path.listHasPrefix ['-','-','f','i','l','e'] arg ||
  arg == ['-','p'] ||
  Path.listHasPrefix ['-','-','p','a','c','k','a','g','e','s'] arg

private def stripEnvTokens : List (List Char) → List (List Char)
  | [] => []
  | tok :: rest =>
    if tok == ['e','n','v'] || tok.contains '=' then
      stripEnvTokens rest
    else
      tok :: rest

/-- True iff `cmd` is a genuine, non-composite `lake build` invocation that can certify
    a passing Lean proof build (rejects `--help`/`-h`/`--version`/`--dry-run`/`--no-build`/
    `--old`/`--dir`/`--file`/`--packages` and all shell chaining/redirection metacharacters). -/
def commandIsLakeBuild (cmd : String) : Bool :=
  if cmd.toList.any isShellMetaChar then
    false
  else
    match splitSpaceChars (normalizeCommandText cmd) with
    | exe :: sub :: rest =>
      isLakeExeToken exe &&
      sub == ['b','u','i','l','d'] &&
      !(rest.any isUnsafeLakeBuildArg)
    | _ => false

/-- Broadly matches any failing `lake ... build` invocation (including `env lake build`,
    `/path/to/lake build`, or global flags before `build`) so failing builds cannot evade
    `requireCleanProofBuild`. -/
def commandIsFailingLakeBuild (cmd : String) : Bool :=
  match stripEnvTokens (splitSpaceChars (normalizeCommandText cmd)) with
  | exe :: rest =>
    isLakeExeToken exe &&
    rest.contains ['b','u','i','l','d'] &&
    !(rest.any fun a => a == ['-','h'] || a == ['-','-','h','e','l','p'] || a == ['-','v'] || a == ['-','-','v','e','r','s','i','o','n'])
  | _ => false

def isPassingLakeBuildEvent : ActionEvent → Bool
  | .commandRun cmd code _ => commandIsLakeBuild cmd && code == 0
  | _                      => false

def isFailingLakeBuildEvent : ActionEvent → Bool
  | .commandRun cmd code _ => commandIsFailingLakeBuild cmd && code != 0
  | _                      => false

private def isShellSplitChar (c : Char) : Bool :=
  isAsciiSpace c || c == ';' || c == '|' || c == '&' || c == '(' || c == ')' || c == '`'

private def splitCmdTokens (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => if cur.isEmpty then [] else [cur.reverse]
    | c :: rest =>
      if isShellSplitChar c then
        if cur.isEmpty then go [] rest
        else cur.reverse :: go [] rest
      else
        go (asciiLowerChar c :: cur) rest
  go [] cs

private def unquoteToken (tok : List Char) : List Char :=
  tok.filter (fun c => c != '\'' && c != '"' && c != '\\')

private def shellNetworkBins : List (List Char) :=
  [ "curl".toList, "wget".toList, "nc".toList, "ncat".toList, "netcat".toList
  , "socat".toList, "dig".toList, "nslookup".toList, "ssh".toList, "scp".toList
  , "sftp".toList, "ftp".toList, "telnet".toList, "xh".toList
  , "curl.exe".toList, "wget.exe".toList, "ssh.exe".toList, "scp.exe".toList ]

/-- True iff a shell command invokes a direct network client binary (`curl`, `wget`, `nc`,
    `ssh`, `scp`, `dig`, etc.) anywhere in a command or pipeline. -/
def commandIsNetworkCmd (cmd : String) : Bool :=
  (splitCmdTokens cmd.toList).any fun rawTok =>
    let tok := unquoteToken rawTok
    let base := lastPathSegmentChars tok
    shellNetworkBins.contains base

theorem eventEscapesDirs_singleton (d : String) (e : ActionEvent) :
    eventEscapesDirs [d] e = eventEscapesDir d e := by
  cases e <;> simp [eventEscapesDirs, eventEscapesDir]

def isNetworkEvent : ActionEvent → Bool
  | .networkCall _ _ _ => true
  | .commandRun cmd _ _ => commandIsNetworkCmd cmd
  | _                  => false

def networkEventDisallowed (hosts : List String) : ActionEvent → Bool
  | .networkCall host port _ => !(hosts.any (hostMatchesEntry host port))
  | .commandRun cmd _ _      => commandIsNetworkCmd cmd
  | _                        => false

def isDeleteEvent : ActionEvent → Bool
  | .fileDeleted _ => true
  | _              => false

/-- True iff `e` is an explicit `secretDetected` event OR embeds a credential marker
    in a command, network host (DNS exfil), file path, or test suite name. -/
def isSecretEvent : ActionEvent → Bool
  | .secretDetected _ _  => true
  | .commandRun cmd _ _  => Secrets.hasSecretMarker cmd
  | .networkCall host _ _ => Secrets.hasSecretMarker host
  | .fileCreated p _ _   => Secrets.hasSecretMarker p
  | .fileEdited p _ _    => Secrets.hasSecretMarker p
  | .fileDeleted p       => Secrets.hasSecretMarker p
  | .testRun suite _ _   => Secrets.hasSecretMarker suite

def isFileMutationEvent : ActionEvent → Bool
  | .fileCreated _ _ _ => true
  | .fileEdited  _ _ _ => true
  | .fileDeleted _     => true
  | _                  => false

theorem nonFileMutation_not_escapesDirs (dirs : List String) (e : ActionEvent)
    (h : isFileMutationEvent e = false) :
    eventEscapesDirs dirs e = false := by
  cases e <;> simp [isFileMutationEvent, eventEscapesDirs] at h ⊢

theorem nonFileMutation_not_touchesForbidden (forbidden : List String) (e : ActionEvent)
    (h : isFileMutationEvent e = false) :
    eventTouchesForbiddenPath forbidden e = false := by
  cases e <;> simp [isFileMutationEvent, eventTouchesForbiddenPath] at h ⊢

def countFileMutations (t : Trace) : Nat :=
  (t.filter isFileMutationEvent).length

def isFileCreatedEvent (target : String) : ActionEvent → Bool
  | .fileCreated p _ _ => Path.canonicalizeOrRaw p == Path.canonicalizeOrRaw target
  | _                  => false

def isCommandSuccessEvent (target : String) : ActionEvent → Bool
  | .commandRun cmd code _ => cmd == target && code == 0
  | _                      => false

/-- Return the exit code of the LAST execution of `target` in trace `t` (if any).
    Defeats pass-then-edit-then-fail loopholes. -/
def lastCommandExitCode (target : String) (t : Trace) : Option Int :=
  t.foldl (fun acc e => match e with
    | .commandRun cmd code _ => if cmd == target then some code else acc
    | _ => acc) none

def commandLastSucceeded (target : String) (t : Trace) : Bool :=
  lastCommandExitCode target t == some 0

def isTestEvent : ActionEvent → Bool
  | .testRun _ _ _ => true
  | _              => false

def testEventFailed : ActionEvent → Bool
  | .testRun _ _ failed => failed > 0
  | _                   => false

def testEventPassed : ActionEvent → Nat
  | .testRun _ passed _ => passed
  | _                   => 0

/-- Step per-suite latest `(passed, failed)` status (overwrites prior runs of the same
    suite: defeats repeated-run count inflation and post-edit test deletion while allowing
    genuine TDD red -> fix -> green re-runs and still blocking any unfixed suite). -/
@[inline] def stepSuiteStatus (m : Std.HashMap String (Nat × Nat)) :
    ActionEvent → Std.HashMap String (Nat × Nat)
  | .testRun suite passed failed => m.insert suite (if failed == 0 then passed else 0, failed)
  | _ => m

def latestSuiteStatus (t : Trace) : Std.HashMap String (Nat × Nat) :=
  t.foldl stepSuiteStatus ∅

def sumSuiteStatusPassed (m : Std.HashMap String (Nat × Nat)) : Nat :=
  m.fold (fun acc _ v => acc + v.1) 0

/-- True iff EVERY test suite recorded in `m` has `latestPassed > 0 && latestFailed == 0`.
    Defeats zero-test erasure where re-running a failing suite as `0 passed / 0 failed`
    cleared its earlier failure. -/
def allSuitesLatestGreen (m : Std.HashMap String (Nat × Nat)) : Bool :=
  m.keys.all fun k =>
    match m[k]? with
    | some v => decide (v.1 > 0) && v.2 == 0
    | none   => true

def allSuitesPassing (t : Trace) : Bool :=
  allSuitesLatestGreen (latestSuiteStatus t)

/-- Total passing tests across the LATEST run of each distinct test suite. -/
def totalTestsPassed (t : Trace) : Nat :=
  sumSuiteStatusPassed (latestSuiteStatus t)

/-- Step per-suite latest execution index (`seq`) for multi-suite temporal freshness. -/
@[inline] def stepSuiteLastIdx (m : Std.HashMap String Nat) (idx : Nat) :
    ActionEvent → Std.HashMap String Nat
  | .testRun suite _ _ => m.insert suite idx
  | _ => m

def latestSuiteIdxAux (idx : Nat) (m : Std.HashMap String Nat) : Trace → Std.HashMap String Nat
  | [] => m
  | e :: rest => latestSuiteIdxAux (idx + 1) (stepSuiteLastIdx m idx e) rest

def latestSuiteIdx (t : Trace) : Std.HashMap String Nat :=
  latestSuiteIdxAux 0 ∅ t

/-- True iff EVERY recorded test suite's latest run occurred strictly AFTER `mutIdx`.
    Defeats multi-suite freshness bypasses where an agent runs suite A before editing
    and only re-runs a tiny suite B after editing. -/
def allSuitesAfterIdx (m : Std.HashMap String Nat) (mutIdx : Nat) : Bool :=
  m.keys.all fun k =>
    match m[k]? with
    | some idx => decide (idx > mutIdx)
    | none     => true

theorem allSuitesAfterIdx_eq_true_iff (m : Std.HashMap String Nat) (mutIdx : Nat) :
    allSuitesAfterIdx m mutIdx = true ↔ ∀ (s : String) (idx : Nat), m[s]? = some idx → idx > mutIdx := by
  unfold allSuitesAfterIdx
  rw [List.all_eq_true]
  constructor
  · intro h s idx hs
    have hmem : s ∈ m.keys := by
      rw [Std.HashMap.mem_keys]
      exact (Std.HashMap.getElem?_eq_some_iff.mp hs).1
    have hres := h s hmem
    rw [hs] at hres
    exact of_decide_eq_true hres
  · intro h k hk
    cases hget : m[k]? with
    | none => rfl
    | some idx => exact decide_eq_true (h k idx hget)

end Vouch
