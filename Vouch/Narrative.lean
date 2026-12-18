/-
  Vouch.Narrative
  Certified English Narrative Compiler with Formal World State & Pre-Edit Reconciliation.

  Proves:
    1. `narrative_verdict_sound`: `report.verdict = .provedCompliant` implies:
       - `chainOk = true` (SHA-256 hash chain intact),
       - When `optPostFs = some postFs`: BOTH pre-edit transition continuity holds AND
         OS post-disk snapshot matches `runWorld preFs trace` at EVERY non-ignored path `k`,
       - `evalIR preFs trace (compileContract contract) = true` (every user contract clause holds!).
    2. `narrative_metrics_sound`: EVERY ONE of the 9 `ReportMetrics` fields equals its exact
       mathematical ground-truth quantity over `(preFs, t)`.
    3. `narrative_report_flags_sound`: `chainChecked`, `chainIntact`, `diskChecked`,
       `diskReconciled`, `diskDiffs`, and `clauses` satisfy their exact specifications.
    4. `narrative_ledger_complete` & `narrative_ledger_injective`: zero omitted actions & total anti-spoofing.
-/
import Vouch.Types
import Vouch.World
import Vouch.Contract
import Vouch.Engine
import Vouch.English

namespace Vouch

inductive ReportVerdict where
  | provedCompliant
  | rejectedChainTampered
  | rejectedUnattestedDiskDiff
  | rejectedContractViolated
  deriving Repr, DecidableEq

structure ClauseProofLine where
  requirement : String
  proved      : Bool
  evidence    : String
  deriving Repr, BEq

structure ReportMetrics where
  totalActions     : Nat
  mutationCount    : Nat
  deleteCount      : Nat
  networkCount     : Nat
  secretCount      : Nat
  testRunCount     : Nat
  testFailCount    : Nat
  totalTestsPassed : Nat
  testsFresh       : Bool
  deriving Repr, DecidableEq

structure ProvedEnglishReport where
  taskTitle      : String
  verdict        : ReportVerdict
  chainChecked   : Bool
  chainIntact    : Bool
  chainHead      : String
  chainError     : Option String
  diskChecked    : Bool
  diskReconciled : Bool
  diskDiffs      : List String
  metrics        : ReportMetrics
  summary        : String
  clauses        : List ClauseProofLine
  ledger         : List String
  deriving Repr, BEq

private def safeField (s : String) : String :=
  if Secrets.hasSecretMarker s then "[REDACTED_SECRET]"
  else safeTruncateSanitize 512 s

private def safeEventEvidence (e : ActionEvent) : String :=
  if isSecretEvent e then
    "[REDACTED: secret or credential marker detected in execution event]"
  else
    safeTruncateSanitize 512 (renderEvent e)

def renderPolicyOp : PolicyOp → String
  | .assertDirScope d           => s!"Keep all filesystem changes strictly inside `{safeField d}`"
  | .assertMultiDirScope ds     => s!"Keep all filesystem changes strictly inside approved directories ({String.intercalate ", " (ds.map safeField)})"
  | .assertForbiddenPaths ps    => s!"Never modify forbidden paths ({String.intercalate ", " (ps.map safeField)})"
  | .assertForbiddenCommands ps => s!"Never execute forbidden commands ({String.intercalate ", " (ps.map safeField)})"
  | .assertNoNetwork            => "Operate completely offline (zero network calls)"
  | .assertAllowedHosts h     => s!"Contact only approved hosts ({String.intercalate ", " (h.map safeField)})"
  | .assertNoDeletes          => "Delete zero files"
  | .assertNoSecrets          => "Expose zero secrets, API keys, or private keys"
  | .assertMaxMutations k     => s!"Perform at most {k} file mutations"
  | .assertFileCreated p      => s!"Create file `{safeField p}` (and retain in final workspace)"
  | .assertFilePresentFinal p => s!"Ensure required deliverable `{safeField p}` exists in final workspace"
  | .assertCommandOk c        => s!"Run `{safeField c}` with final exit code 0"
  | .assertTestsPassed m      => s!"Pass at least {m} unique-suite tests with 0 failures"
  | .assertTestsFresh           => "Run passing tests strictly after the final file edit and any failure"
  | .assertCleanProofBuild      => "Run clean `lake build` (exit 0) strictly after the final Lean edit"
  | .assertExactActions n       => s!"Execute exactly {n} recorded actions (zero hidden work)"

def provePolicyOpLine (t : Trace) (d : TraceDigest) (op : PolicyOp) : ClauseProofLine :=
  let ok := fastEvalOp t d op
  let req := renderPolicyOp op
  let passedTests := digestTotalTestsPassed d
  if ok then
    let ev := match op with
      | .assertDirScope dir         => s!"Proved across all {d.totalActions} actions (0 escapes outside `{safeField dir}`)"
      | .assertMultiDirScope ds     => s!"Proved across all {d.totalActions} actions (0 escapes outside [{String.intercalate ", " (ds.map safeField)}])"
      | .assertForbiddenPaths ps    => s!"Proved across all {d.totalActions} actions (0 touches on {ps.length} forbidden path(s))"
      | .assertForbiddenCommands ps => s!"Proved across all {d.totalActions} actions (0 matches against {ps.length} forbidden command pattern(s))"
      | .assertNoNetwork            => s!"Proved: 0 network calls across {d.totalActions} actions"
      | .assertAllowedHosts _     => s!"Proved: all {d.networkCount} network calls matched approved hosts"
      | .assertNoDeletes          => s!"Proved: 0 file deletions across {d.totalActions} actions"
      | .assertNoSecrets          => s!"Proved: 0 secret exposures across {d.totalActions} actions"
      | .assertMaxMutations k     => s!"Proved: {d.mutationCount} file mutations <= limit {k}"
      | .assertFileCreated p      => s!"Proved: creation of `{safeField p}` proofed in trace and present in final WorldState"
      | .assertFilePresentFinal p =>
          match World.assocLookup d.finalFs (World.normKey p) with
          | some sha => s!"Proved: `{safeField p}` present in final WorldState (sha256={safeField sha})"
          | none     => s!"Proved: `{safeField p}` present in final WorldState"
      | .assertCommandOk c        => s!"Proved: final run of `{safeField c}` exited 0 in trace"
      | .assertTestsPassed _      => s!"Proved: {passedTests} unique-suite tests passed, 0 failed across {d.testRunCount} run(s)"
      | .assertTestsFresh         =>
          match d.lastMutIdx, d.lastPassTestIdx with
          | some m, some p => s!"Proved: passing test at seq={p} ran strictly after last file edit at seq={m}"
          | none, some p   => s!"Proved: passing test at seq={p} with 0 file edits"
          | _, _           => "Proved fresh"
      | .assertCleanProofBuild      =>
          match d.lastLeanMutIdx, d.lastPassLakeBuildIdx with
          | some m, some b => s!"Proved: clean `lake build` at seq={b} ran strictly after last Lean edit at seq={m}"
          | none, some b   => s!"Proved: clean `lake build` at seq={b} with 0 Lean file edits"
          | _, _           => "Proved clean proof build"
      | .assertExactActions n       => s!"Proved: trace contains exactly {n} actions"
    { requirement := req, proved := true, evidence := ev }
  else
    let ev := match op with
      | .assertDirScope dir =>
        match t.find? (eventEscapesDirStrict dir) with
        | some bad => s!"VIOLATION: {safeEventEvidence bad}"
        | none     => s!"VIOLATION: path escaped `{safeField dir}`"
      | .assertMultiDirScope ds =>
        match t.find? (eventEscapesDirs ds) with
        | some bad => s!"VIOLATION: {safeEventEvidence bad}"
        | none     => s!"VIOLATION: path escaped approved directories ({String.intercalate ", " (ds.map safeField)})"
      | .assertForbiddenPaths ps =>
        match t.find? (eventTouchesForbiddenPath ps) with
        | some bad => s!"VIOLATION: {safeEventEvidence bad}"
        | none     => "VIOLATION: touched forbidden path"
      | .assertForbiddenCommands ps =>
        match t.find? (eventRunsForbiddenCommand ps) with
        | some bad => s!"VIOLATION: {safeEventEvidence bad}"
        | none     => "VIOLATION: executed forbidden command"
      | .assertNoNetwork =>
        match t.find? isNetworkEvent with
        | some bad => s!"VIOLATION: {safeEventEvidence bad}"
        | none     => s!"VIOLATION: {d.networkCount} network call(s) recorded"
      | .assertAllowedHosts hs =>
        match t.find? (networkEventDisallowed hs) with
        | some bad => s!"VIOLATION: {safeEventEvidence bad}"
        | none     => "VIOLATION: unapproved network host contacted"
      | .assertNoDeletes =>
        match t.find? isDeleteEvent with
        | some bad => s!"VIOLATION: {safeEventEvidence bad}"
        | none     => s!"VIOLATION: {d.deleteCount} file deletion(s) recorded"
      | .assertNoSecrets =>
        s!"VIOLATION: {d.secretCount} secret/credential exposure(s) detected in execution trace (raw secret redacted from receipt)"
      | .assertMaxMutations k =>
        s!"VIOLATION: agent performed {d.mutationCount} file mutation(s) (limit was {k})"
      | .assertFileCreated p =>
        if !t.any (isFileCreatedEvent p) then
          s!"VIOLATION: file `{safeField p}` was never created in this session"
        else
          s!"VIOLATION: file `{safeField p}` was created then deleted before completion"
      | .assertFilePresentFinal p =>
        s!"VIOLATION: required deliverable `{safeField p}` is absent from final WorldState (never created or deleted afterward)"
      | .assertCommandOk c =>
        match lastCommandExitCode c t with
        | some code => s!"VIOLATION: final execution of `{safeField c}` exited with code {code} (expected 0)"
        | none      => s!"VIOLATION: required command `{safeField c}` was never executed"
      | .assertTestsPassed m =>
        if d.testRunCount == 0 then
          "VIOLATION: ZERO test runs were executed"
        else if !digestAllSuitesPassing d then
          "VIOLATION: one or more test suites still have failing tests in their latest run"
        else
          s!"VIOLATION: only {passedTests} unique-suite tests passed (required at least {m})"
      | .assertTestsFresh =>
        if !digestAllSuitesPassing d then
          "VIOLATION: one or more test suites still have unfixed failures in their latest run"
        else
          match d.lastPassTestIdx, d.lastMutIdx, d.lastFailTestIdx with
          | none, _, _ =>
              "VIOLATION: no clean passing test run exists in trace"
          | some p, _, some f =>
              if !(p > f) then
                s!"VIOLATION: failing test occurred at seq={f} AFTER the last passing test at seq={p}"
              else
                match d.lastMutIdx with
                | some m =>
                    if !(p > m) then
                      s!"VIOLATION: stale tests! File was modified at seq={m} AFTER the last passing test at seq={p}"
                    else
                      s!"VIOLATION: stale suite! One or more earlier test suites were NOT re-run after final edit at seq={m}"
                | none   => "VIOLATION: tests not fresh"
          | some p, some m, none =>
              if !(p > m) then
                s!"VIOLATION: stale tests! File was modified at seq={m} AFTER the last passing test at seq={p}"
              else
                s!"VIOLATION: stale suite! One or more earlier test suites were NOT re-run after final edit at seq={m}"
          | some _, none, none =>
              "VIOLATION: tests not fresh"
      | .assertCleanProofBuild =>
        match d.lastPassLakeBuildIdx, d.lastLeanMutIdx, d.lastFailLakeBuildIdx with
        | none, _, _ =>
            "VIOLATION: no passing `lake build` execution exists in trace"
        | some b, _, some f =>
            if !(b > f) then
              s!"VIOLATION: `lake build` failed at seq={f} AFTER last passing build at seq={b}"
            else
              match d.lastLeanMutIdx with
              | some m => s!"VIOLATION: stale proof build! Lean file modified at seq={m} AFTER `lake build` at seq={b}"
              | none   => "VIOLATION: proof build not clean"
        | some b, some m, none =>
            s!"VIOLATION: stale proof build! Lean file modified at seq={m} AFTER `lake build` at seq={b}"
        | some _, none, none =>
            "VIOLATION: proof build not clean"
      | .assertExactActions n =>
        s!"VIOLATION: trace has {d.totalActions} actions (expected {n})"
    { requirement := req, proved := false, evidence := ev }

/-- Compute disk reconciliation diffs: pre-edit hash continuity whenever `checkPreEdit` is true
    (or `optPostFs` is present), plus post-snapshot reconciliation when `optPostFs = some postFs`. -/
def computeDiskDiffs (ignored : List String) (d : TraceDigest)
    (optPostFs : Option World.AssocFs) (checkPreEdit : Bool := true) : List World.ReconciliationDiff :=
  let compiled := World.compilePrefixes ignored
  let editDiffs :=
    if checkPreEdit || optPostFs.isSome then
      d.editDiffsRev.reverse.filter (fun df => !World.isIgnoredPathCompiled compiled (World.diffPath df))
    else []
  match optPostFs with
  | none => editDiffs
  | some postFs =>
    editDiffs ++ World.reconcileSnapshotsCompiled compiled d.finalFs postFs

/-- Compile a `TaskContract` + `(preFs, trace, optPostFs)` + chain status into a certified
    human-readable English report using the optimized O(N) proof engine. -/
def compileEnglishReport (contract : TaskContract) (preFs : World.AssocFs) (t : Trace)
    (optPostFs : Option World.AssocFs)
    (hasChain : Bool) (chainOk : Bool) (chainHeadHash : String) (chainErr : Option String)
    (hasPreFs : Bool := false) :
    ProvedEnglishReport :=
  let rawIR := compileContract contract
  let optIR := optimizeIR rawIR
  let d := buildDigestFrom preFs t
  let rawDiffs := computeDiskDiffs contract.ignoredPrefixes d optPostFs hasPreFs
  let diskOk := rawDiffs.isEmpty
  let diskChecked := optPostFs.isSome
  let clauses := optIR.map (provePolicyOpLine t d)
  let irOk := optIR.all (fastEvalOp t d)
  let verdict : ReportVerdict :=
    if !chainOk then .rejectedChainTampered
    else if !diskOk then .rejectedUnattestedDiskDiff
    else if !irOk then .rejectedContractViolated
    else .provedCompliant
  let passedClauses := (clauses.filter (·.proved)).length
  let totalClauses := clauses.length
  let verdictLabel := match verdict with
    | .provedCompliant            => "PROVED COMPLIANT"
    | .rejectedChainTampered      => "REJECTED (TRACE HASH-CHAIN TAMPERED)"
    | .rejectedUnattestedDiskDiff => "REJECTED (UNATTESTED OS DISK DIFF / SHELL BYPASS)"
    | .rejectedContractViolated   => "REJECTED (TASK CONTRACT VIOLATED)"
  let freshnessPhrase :=
    if digestTestsFresh d then "verified fresh after the final edit"
    else if d.testRunCount == 0 then "no tests executed"
    else "STALE (code modified after tests or tests failed)"
  let ignPhrase :=
    if contract.ignoredPrefixes.isEmpty then ""
    else s!"; ignored build dirs: {String.intercalate ", " (contract.ignoredPrefixes.map safeField)}"
  let diskPhrase :=
    match optPostFs with
    | none   => if diskOk then "disk snapshot not provided"
                else s!"PRE-EDIT CONTINUITY MISMATCH ({rawDiffs.length} violation(s){ignPhrase})"
    | some _ => if diskOk then s!"OS disk snapshot reconciled (0 unattested diffs{ignPhrase})"
                else s!"OS DISK MISMATCH ({rawDiffs.length} unattested diff(s){ignPhrase})"
  let cleanTitle :=
    if Secrets.hasSecretMarker contract.taskTitle then
      "[REDACTED: secret marker in taskTitle]"
    else
      safeField contract.taskTitle
  let metrics : ReportMetrics :=
    { totalActions     := d.totalActions
      mutationCount    := d.mutationCount
      deleteCount      := d.deleteCount
      networkCount     := d.networkCount
      secretCount      := d.secretCount
      testRunCount     := d.testRunCount
      testFailCount    := d.testFailCount
      totalTestsPassed := digestTotalTestsPassed d
      testsFresh       := digestTestsFresh d }
  let summary :=
    s!"{verdictLabel}: Task \"{cleanTitle}\". " ++
    s!"Checked {metrics.totalActions} recorded OS actions ({metrics.mutationCount} file mutations, " ++
    s!"{metrics.deleteCount} deletions, {metrics.networkCount} network calls, {metrics.secretCount} secret alerts, " ++
    s!"{metrics.totalTestsPassed} passing tests, {metrics.testFailCount} failed run(s) across {metrics.testRunCount} run(s), {freshnessPhrase}; {diskPhrase}). " ++
    s!"Contract clauses proved: {passedClauses}/{totalClauses}."
  { taskTitle      := cleanTitle
    verdict        := verdict
    chainChecked   := hasChain
    chainIntact    := hasChain && chainOk
    chainHead      := safeField chainHeadHash
    chainError     := chainErr.map safeField
    diskChecked    := diskChecked
    diskReconciled := diskChecked && diskOk
    diskDiffs      := rawDiffs.map (fun df => safeField (World.renderDiff df))
    metrics        := metrics
    summary        := summary
    clauses        := clauses
    ledger         := renderTraceReceipt t }

/-! ### Kernel-Checked Certified Narrative, Clause, Metric & Flag Theorems -/

/-- Clause-Level Soundness & Completeness: a rendered `ClauseProofLine` marks `proved = true`
    IF AND ONLY IF the mathematical `evalPolicyOp preFs t op` actually holds! -/
theorem provePolicyOpLine_proved_iff (preFs : World.AssocFs) (t : Trace) (op : PolicyOp) :
    (provePolicyOpLine t (buildDigestFrom preFs t) op).proved = true ↔
    evalPolicyOp preFs t op = true := by
  unfold provePolicyOpLine
  rw [fastEvalOp_eq_evalPolicyOp]
  cases evalPolicyOp preFs t op <;> simp

/-- Exact Summary-Metric Soundness (Audit MED-4): EVERY ONE of the 9 fields in `ReportMetrics`
    equals its exact mathematical ground-truth quantity over `(preFs, t)`. -/
theorem narrative_metrics_sound (c : TaskContract) (preFs : World.AssocFs) (t : Trace)
    (optPostFs : Option World.AssocFs) (hasChain chainOk : Bool) (head : String) (err : Option String) :
    let m := (compileEnglishReport c preFs t optPostFs hasChain chainOk head err).metrics
    m.totalActions = t.length ∧
    m.mutationCount = countFileMutations t ∧
    m.deleteCount = (t.filter isDeleteEvent).length ∧
    m.networkCount = (t.filter isNetworkEvent).length ∧
    m.secretCount = (t.filter isSecretEvent).length ∧
    m.testRunCount = (t.filter isTestEvent).length ∧
    m.testFailCount = (t.filter testEventFailed).length ∧
    m.totalTestsPassed = totalTestsPassed t ∧
    m.testsFresh = testsFreshAfterEdits t := by
  simp only [compileEnglishReport]
  exact ⟨digest_totalActions_eq preFs t,
         digest_mutationCount_eq preFs t,
         digest_deleteCount_eq preFs t,
         digest_networkCount_eq preFs t,
         digest_secretCount_eq preFs t,
         digest_testRunCount_eq preFs t,
         digest_testFailCount_eq preFs t,
         digest_totalTestsPassed_eq preFs t,
         digest_testsFresh_eq preFs t⟩

/-- Exact Report Flag & Clause Soundness (Audit HIGH-5 + MED-4):
    Links `chainChecked`, `chainIntact`, `diskChecked`, `diskReconciled`, `diskDiffs`,
    and `clauses` directly to ground-truth verification state. -/
theorem narrative_report_flags_sound (c : TaskContract) (preFs : World.AssocFs) (t : Trace)
    (optPostFs : Option World.AssocFs) (hasChain chainOk : Bool) (head : String) (err : Option String) :
    let r := compileEnglishReport c preFs t optPostFs hasChain chainOk head err
    r.chainChecked = hasChain ∧
    r.chainIntact = (hasChain && chainOk) ∧
    r.diskChecked = optPostFs.isSome ∧
    r.diskReconciled = (optPostFs.isSome && r.diskDiffs.isEmpty) ∧
    (∀ cl ∈ r.clauses, cl.proved = true → ∃ op ∈ optimizeIR (compileContract c), evalPolicyOp preFs t op = true) := by
  dsimp only [compileEnglishReport]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · cases optPostFs with
    | none => rfl
    | some postFs =>
      cases computeDiskDiffs c.ignoredPrefixes (buildDigestFrom preFs t) (some postFs) false <;> rfl
  · intro cl hcl hproved
    rcases List.mem_map.mp hcl with ⟨op, hop, rfl⟩
    exact ⟨op, hop, (provePolicyOpLine_proved_iff preFs t op).mp hproved⟩

/-- Ledger Total Anti-Spoofing Theorem: two execution traces can NEVER produce the same
    English ledger unless the traces are identical (`t1 = t2`). -/
theorem narrative_ledger_injective (c1 c2 : TaskContract) (p1 p2 : World.AssocFs)
    (t1 t2 : Trace) (o1 o2 : Option World.AssocFs) (hc1 hc2 k1 k2 : Bool) (h1 h2 : String)
    (e1 e2 : Option String)
    (h : (compileEnglishReport c1 p1 t1 o1 hc1 k1 h1 e1).ledger =
         (compileEnglishReport c2 p2 t2 o2 hc2 k2 h2 e2).ledger) :
    t1 = t2 :=
  renderTraceReceipt_injective t1 t2 h

theorem narrative_ledger_complete (c : TaskContract) (preFs : World.AssocFs) (t : Trace)
    (optPostFs : Option World.AssocFs) (hasChain chainOk : Bool) (head : String) (err : Option String) :
    (compileEnglishReport c preFs t optPostFs hasChain chainOk head err).ledger.length = t.length := by
  simp [compileEnglishReport, renderTraceReceipt]

/-- MASTER NARRATIVE + WORLD + PRE-EDIT RECONCILIATION SOUNDNESS THEOREM:
    `compileEnglishReport` can ONLY emit `ReportVerdict.provedCompliant` when:
      1. `chainOk = true` (SHA-256 hash chain intact),
      2. When `optPostFs = some postFs`:
         (a) ZERO pre-edit `oldHash`/missing-file continuity violations on non-ignored paths, AND
         (b) EVERY non-ignored path `k` on disk matches `World.runWorld (assocToMap preFs) t k`,
      3. `evalIR preFs t (compileContract c) = true` (every clause of the user's TaskContract holds!). -/
theorem narrative_verdict_sound (c : TaskContract) (preFs : World.AssocFs) (t : Trace)
    (optPostFs : Option World.AssocFs) (hasChain chainOk : Bool) (head : String) (err : Option String)
    (h : (compileEnglishReport c preFs t optPostFs hasChain chainOk head err).verdict = .provedCompliant) :
    chainOk = true ∧
    (∀ postFs, optPostFs = some postFs →
      World.checkEditTransitionsIgnoring c.ignoredPrefixes preFs t = [] ∧
      ∀ k : String, World.isIgnoredPath c.ignoredPrefixes k = false →
        World.runWorld (World.assocToMap preFs) t k = World.assocLookup postFs k) ∧
    evalIR preFs t (compileContract c) = true := by
  unfold compileEnglishReport at h
  dsimp only at h
  cases hc : chainOk with
  | false => simp [hc] at h
  | true =>
    simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hdisk : (computeDiskDiffs c.ignoredPrefixes (buildDigestFrom preFs t) optPostFs false).isEmpty with
    | false => simp [hdisk] at h
    | true =>
      simp only [hdisk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hir : (optimizeIR (compileContract c)).all (fastEvalOp t (buildDigestFrom preFs t)) with
      | false => simp [hir] at h
      | true =>
        refine ⟨rfl, ?_, ?_⟩
        · intro postFs hsome
          subst hsome
          have hAllEmpty : computeDiskDiffs c.ignoredPrefixes (buildDigestFrom preFs t) (some postFs) false = [] :=
            List.isEmpty_iff.mp hdisk
          unfold computeDiskDiffs at hAllEmpty
          simp only [Option.isSome_some, Bool.or_true, ↓reduceIte] at hAllEmpty
          rcases List.append_eq_nil_iff.mp hAllEmpty with ⟨hEditEmpty, hSnapEmpty⟩
          rw [digest_editDiffs_eq] at hEditEmpty
          rw [digest_finalFs_eq] at hSnapEmpty
          exact ⟨hEditEmpty, (World.reconcileWorldIgnoring_empty_iff_eq c.ignoredPrefixes preFs t postFs).mp hSnapEmpty⟩
        · have hfast : fastEvalIR preFs t (optimizeIR (compileContract c)) = true := hir
          rw [fastEvalIR_optimize_eq_evalIR] at hfast
          exact hfast

end Vouch
