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

/-- True iff `p` matches ANY forbidden path prefix in `forbidden`, OR fails canonicalization
    (parent traversal `..`, absolute/UNC/drive paths, NUL/control chars) while `forbidden` is non-empty.
    Fail-closed: prevents traversal bypasses such as `src/../.env` when `allowedDir` is not set. -/
def pathMatchesForbidden (forbidden : List String) (p : String) : Bool :=
  if forbidden.isEmpty then false
  else
    match Path.canonicalSegments? p with
    | none   => true
    | some _ => forbidden.any (fun pref => Path.isStrictlyWithin pref p)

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

/-- True iff path `p` refers to a Lean 4 source or toolchain/build manifest file
    (`.lean`, `lakefile.toml`, `lakefile.lean`, `lean-toolchain`). -/
def isLeanSourcePath (p : String) : Bool :=
  let lower := (Path.canonicalizeOrRaw p).toList.map asciiLowerChar
  listEndsWith ['.','l','e','a','n'] lower ||
  lower == ['l','a','k','e','f','i','l','e','.','t','o','m','l'] ||
  lower == ['l','e','a','n','-','t','o','o','l','c','h','a','i','n']

/-- True iff `e` creates, edits, or deletes a Lean 4 source/manifest file. -/
def isLeanMutationEvent : ActionEvent → Bool
  | .fileCreated p _ _ => isLeanSourcePath p
  | .fileEdited  p _ _ => isLeanSourcePath p
  | .fileDeleted p     => isLeanSourcePath p
  | _                  => false

/-- True iff `cmd` is a genuine `lake build` invocation (canonicalized, excluding dry-run flags). -/
def commandIsLakeBuild (cmd : String) : Bool :=
  let norm := normalizeCommandText cmd
  let patLakeBuild : List Char := ['l','a','k','e',' ','b','u','i','l','d']
  let patDryRun    : List Char := ['-','-','d','r','y','-','r','u','n']
  let patNoBuild   : List Char := ['-','-','n','o','-','b','u','i','l','d']
  Path.listHasPrefix patLakeBuild norm &&
  (match norm.drop patLakeBuild.length with
   | [] => true
   | ' ' :: _ => true
   | _ => false) &&
  !Secrets.listContainsSublist patDryRun norm &&
  !Secrets.listContainsSublist patNoBuild norm

def isPassingLakeBuildEvent : ActionEvent → Bool
  | .commandRun cmd code _ => commandIsLakeBuild cmd && code == 0
  | _                      => false

def isFailingLakeBuildEvent : ActionEvent → Bool
  | .commandRun cmd code _ => commandIsLakeBuild cmd && code != 0
  | _                      => false

theorem eventEscapesDirs_singleton (d : String) (e : ActionEvent) :
    eventEscapesDirs [d] e = eventEscapesDir d e := by
  cases e <;> simp [eventEscapesDirs, eventEscapesDir]

def isNetworkEvent : ActionEvent → Bool
  | .networkCall _ _ _ => true
  | _                  => false

def networkEventDisallowed (hosts : List String) : ActionEvent → Bool
  | .networkCall host port _ => !(hosts.any (hostMatchesEntry host port))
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

/-- True iff EVERY test suite recorded in `m` has `latestFailed == 0`. -/
def allSuitesLatestGreen (m : Std.HashMap String (Nat × Nat)) : Bool :=
  m.keys.all fun k =>
    match m[k]? with
    | some v => v.2 == 0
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
