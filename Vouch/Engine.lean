/-
  Vouch.Engine
  Single-pass O(N) Proof-Carrying Verification Engine (integrating `World.stepAssocWorld`,
  pre-edit transition continuity checks, per-suite latest test counts, and temporal
  pass/fail/edit freshness in the same single pass!) with Lean 4 kernel theorems proving
  exact semantic equivalence (`fastEvalIR_optimize_eq_evalIR`) to the declarative
  `(preFs, trace)` specification.
-/
import Vouch.Types
import Vouch.World
import Vouch.Contract
import Vouch.Chain

namespace Vouch

structure TraceDigest where
  totalActions     : Nat := 0
  mutationCount    : Nat := 0
  networkCount     : Nat := 0
  deleteCount      : Nat := 0
  secretCount      : Nat := 0
  testRunCount     : Nat := 0
  testFailCount    : Nat := 0
  suiteStatus      : Std.HashMap String (Nat × Nat) := ∅
  suiteLastIdx     : Std.HashMap String Nat := ∅
  lastMutIdx           : Option Nat := none
  lastPassTestIdx      : Option Nat := none
  lastFailTestIdx      : Option Nat := none
  lastLeanMutIdx       : Option Nat := none
  lastPassLakeBuildIdx : Option Nat := none
  lastFailLakeBuildIdx : Option Nat := none
  finalFs              : World.AssocFs := World.emptyFs
  editDiffsRev     : List World.ReconciliationDiff := []

@[inline] def initDigest (preFs : World.AssocFs) : TraceDigest :=
  { finalFs := preFs }

@[inline] def digestStep (d : TraceDigest) (e : ActionEvent) : TraceDigest :=
  let idx := d.totalActions
  let editDiffsRev' := match World.stepEditDiff d.finalFs e with
    | none    => d.editDiffsRev
    | some df => df :: d.editDiffsRev
  { totalActions     := idx + 1
    mutationCount    := d.mutationCount + (if isFileMutationEvent e then 1 else 0)
    networkCount     := d.networkCount + (if isNetworkEvent e then 1 else 0)
    deleteCount      := d.deleteCount + (if isDeleteEvent e then 1 else 0)
    secretCount      := d.secretCount + (if isSecretEvent e then 1 else 0)
    testRunCount     := d.testRunCount + (if isTestEvent e then 1 else 0)
    testFailCount    := d.testFailCount + (if testEventFailed e then 1 else 0)
    suiteStatus      := stepSuiteStatus d.suiteStatus e
    suiteLastIdx     := stepSuiteLastIdx d.suiteLastIdx idx e
    lastMutIdx       := if isFileMutationEvent e then some idx else d.lastMutIdx
    lastPassTestIdx  := match e with
      | .testRun _ passed failed => if passed > 0 && failed == 0 then some idx else d.lastPassTestIdx
      | _ => d.lastPassTestIdx
    lastFailTestIdx      := if testEventFailed e then some idx else d.lastFailTestIdx
    lastLeanMutIdx       := if isLeanMutationEvent e then some idx else d.lastLeanMutIdx
    lastPassLakeBuildIdx := if isPassingLakeBuildEvent e then some idx else d.lastPassLakeBuildIdx
    lastFailLakeBuildIdx := if isFailingLakeBuildEvent e then some idx else d.lastFailLakeBuildIdx
    finalFs              := World.stepAssocWorld d.finalFs e
    editDiffsRev     := editDiffsRev' }

def buildDigestFrom (preFs : World.AssocFs) (t : Trace) : TraceDigest :=
  t.foldl digestStep (initDigest preFs)

def buildDigest (t : Trace) : TraceDigest :=
  buildDigestFrom World.emptyFs t

@[inline] def digestTotalTestsPassed (d : TraceDigest) : Nat :=
  sumSuiteStatusPassed d.suiteStatus

@[inline] def digestAllSuitesPassing (d : TraceDigest) : Bool :=
  allSuitesLatestGreen d.suiteStatus

@[inline] def digestTestsFresh (d : TraceDigest) : Bool :=
  match d.lastPassTestIdx with
  | none => false
  | some p =>
    let afterEdit := match d.lastMutIdx with
      | none   => true
      | some m => decide (p > m) && allSuitesAfterIdx d.suiteLastIdx m
    let afterFail := match d.lastFailTestIdx with
      | none   => true
      | some f => decide (p > f)
    digestAllSuitesPassing d && afterEdit && afterFail

@[inline] def digestCleanProofBuild (d : TraceDigest) : Bool :=
  match d.lastPassLakeBuildIdx with
  | none => false
  | some b =>
    let afterLeanEdit := match d.lastLeanMutIdx with
      | none   => true
      | some m => decide (b > m)
    let afterFail := match d.lastFailLakeBuildIdx with
      | none   => true
      | some f => decide (b > f)
    afterLeanEdit && afterFail

def fastEvalOp (t : Trace) (d : TraceDigest) : PolicyOp → Bool
  | .assertDirScope dir         => t.all (fun e => !eventEscapesDirStrict dir e)
  | .assertMultiDirScope ds     =>
      if d.mutationCount == 0 then true
      else t.all (fun e => !eventEscapesDirs ds e)
  | .assertForbiddenPaths ps    =>
      if d.mutationCount == 0 then true
      else t.all (fun e => !eventTouchesForbiddenPath ps e)
  | .assertForbiddenCommands ps =>
      if ps.isEmpty then true
      else t.all (fun e => !eventRunsForbiddenCommand ps e)
  | .assertNoNetwork            => d.networkCount == 0
  | .assertAllowedHosts h     =>
      if d.networkCount == 0 then true
      else t.all (fun e => !networkEventDisallowed h e)
  | .assertNoDeletes          => d.deleteCount == 0
  | .assertNoSecrets          => d.secretCount == 0
  | .assertMaxMutations k     => decide (d.mutationCount ≤ k)
  | .assertFileCreated p      => t.any (isFileCreatedEvent p) && World.assocFileExists d.finalFs p
  | .assertFilePresentFinal p => World.assocFileExists d.finalFs p
  | .assertCommandOk c        => commandLastSucceeded c t
  | .assertTestsPassed m      =>
      (d.testRunCount > 0) &&
      digestAllSuitesPassing d &&
      decide (digestTotalTestsPassed d ≥ m)
  | .assertTestsFresh           => digestTestsFresh d
  | .assertCleanProofBuild      => digestCleanProofBuild d
  | .assertExactActions n       => d.totalActions == n

def fastEvalIR (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) : Bool :=
  let d := buildDigestFrom preFs t
  ir.all (fastEvalOp t d)

/-! ### Kernel-Checked Engine, Counter, World & Pre-Edit Equivalence Proofs -/

private theorem foldl_totalActions (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).totalActions = d.totalActions + t.length := by
  induction t generalizing d with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.length_cons, ih, digestStep]
    omega

theorem digest_totalActions_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).totalActions = t.length := by
  simpa [buildDigestFrom, initDigest] using foldl_totalActions t (initDigest preFs)

private theorem foldl_finalFs (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).finalFs = World.runAssocWorld d.finalFs t := by
  unfold World.runAssocWorld
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, ih, digestStep]

theorem digest_finalFs_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).finalFs = World.runAssocWorld preFs t := by
  simpa [buildDigestFrom, initDigest] using foldl_finalFs t (initDigest preFs)

private theorem foldl_editDiffsRev (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).editDiffsRev.reverse =
      d.editDiffsRev.reverse ++ World.checkEditTransitionsAux d.finalFs t := by
  induction t generalizing d with
  | nil => simp [World.checkEditTransitionsAux]
  | cons e rest ih =>
    simp only [List.foldl_cons, World.checkEditTransitionsAux, ih, digestStep]
    cases World.stepEditDiff d.finalFs e with
    | none => simp
    | some df => simp [List.reverse_cons, List.append_assoc]

theorem digest_editDiffs_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).editDiffsRev.reverse = World.checkEditTransitionsAux preFs t := by
  simpa [buildDigestFrom, initDigest] using foldl_editDiffsRev t (initDigest preFs)

private theorem foldl_filter_count (pred : ActionEvent → Bool)
    (proj : TraceDigest → Nat)
    (hstep : ∀ d e, proj (digestStep d e) = proj d + (if pred e then 1 else 0))
    (t : Trace) (d : TraceDigest) :
    proj (t.foldl digestStep d) = proj d + (t.filter pred).length := by
  induction t generalizing d with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, ih, hstep, List.filter_cons]
    cases pred e <;> simp <;> omega

theorem digest_mutationCount_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).mutationCount = countFileMutations t := by
  simpa [buildDigestFrom, initDigest, countFileMutations] using
    foldl_filter_count isFileMutationEvent (·.mutationCount) (fun _ _ => rfl) t (initDigest preFs)

theorem digest_networkCount_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).networkCount = (t.filter isNetworkEvent).length := by
  simpa [buildDigestFrom, initDigest] using
    foldl_filter_count isNetworkEvent (·.networkCount) (fun _ _ => rfl) t (initDigest preFs)

theorem digest_deleteCount_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).deleteCount = (t.filter isDeleteEvent).length := by
  simpa [buildDigestFrom, initDigest] using
    foldl_filter_count isDeleteEvent (·.deleteCount) (fun _ _ => rfl) t (initDigest preFs)

theorem digest_secretCount_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).secretCount = (t.filter isSecretEvent).length := by
  simpa [buildDigestFrom, initDigest] using
    foldl_filter_count isSecretEvent (·.secretCount) (fun _ _ => rfl) t (initDigest preFs)

theorem digest_testRunCount_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).testRunCount = (t.filter isTestEvent).length := by
  simpa [buildDigestFrom, initDigest] using
    foldl_filter_count isTestEvent (·.testRunCount) (fun _ _ => rfl) t (initDigest preFs)

theorem digest_testFailCount_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).testFailCount = (t.filter testEventFailed).length := by
  simpa [buildDigestFrom, initDigest] using
    foldl_filter_count testEventFailed (·.testFailCount) (fun _ _ => rfl) t (initDigest preFs)

private theorem foldl_suiteStatus (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).suiteStatus = t.foldl stepSuiteStatus d.suiteStatus := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, ih, digestStep]

theorem digest_totalTestsPassed_eq (preFs : World.AssocFs) (t : Trace) :
    digestTotalTestsPassed (buildDigestFrom preFs t) = totalTestsPassed t := by
  unfold digestTotalTestsPassed totalTestsPassed latestSuiteStatus buildDigestFrom initDigest
  rw [foldl_suiteStatus]

theorem digest_allSuitesPassing_eq (preFs : World.AssocFs) (t : Trace) :
    digestAllSuitesPassing (buildDigestFrom preFs t) = allSuitesPassing t := by
  unfold digestAllSuitesPassing allSuitesPassing latestSuiteStatus buildDigestFrom initDigest
  rw [foldl_suiteStatus]

private theorem foldl_counter_zero_iff (pred : ActionEvent → Bool)
    (proj : TraceDigest → Nat)
    (hstep : ∀ d e, proj (digestStep d e) = proj d + (if pred e then 1 else 0))
    (t : Trace) (d : TraceDigest) :
    (proj (t.foldl digestStep d) == 0) = ((proj d == 0) && t.all (fun e => !pred e)) := by
  induction t generalizing d with
  | nil => simp
  | cons e rest ih =>
    simp only [List.foldl_cons, List.all_cons, ih, hstep]
    cases hp : pred e
    · simp
    · have hnz : ((proj d + 1) == 0) = false := by simp
      simp [hnz]

theorem digest_mutationCount_zero_eq (preFs : World.AssocFs) (t : Trace) :
    ((buildDigestFrom preFs t).mutationCount == 0) = t.all (fun e => !isFileMutationEvent e) := by
  have h := foldl_counter_zero_iff isFileMutationEvent (·.mutationCount) (fun _ _ => rfl) t (initDigest preFs)
  simpa [buildDigestFrom, initDigest] using h

theorem digest_networkCount_zero_eq (preFs : World.AssocFs) (t : Trace) :
    ((buildDigestFrom preFs t).networkCount == 0) = t.all (fun e => !isNetworkEvent e) := by
  have h := foldl_counter_zero_iff isNetworkEvent (·.networkCount) (fun _ _ => rfl) t (initDigest preFs)
  simpa [buildDigestFrom, initDigest] using h

theorem digest_deleteCount_zero_eq (preFs : World.AssocFs) (t : Trace) :
    ((buildDigestFrom preFs t).deleteCount == 0) = t.all (fun e => !isDeleteEvent e) := by
  have h := foldl_counter_zero_iff isDeleteEvent (·.deleteCount) (fun _ _ => rfl) t (initDigest preFs)
  simpa [buildDigestFrom, initDigest] using h

theorem digest_secretCount_zero_eq (preFs : World.AssocFs) (t : Trace) :
    ((buildDigestFrom preFs t).secretCount == 0) = t.all (fun e => !isSecretEvent e) := by
  have h := foldl_counter_zero_iff isSecretEvent (·.secretCount) (fun _ _ => rfl) t (initDigest preFs)
  simpa [buildDigestFrom, initDigest] using h

theorem digest_testFailCount_zero_eq (preFs : World.AssocFs) (t : Trace) :
    ((buildDigestFrom preFs t).testFailCount == 0) = t.all (fun e => !testEventFailed e) := by
  have h := foldl_counter_zero_iff testEventFailed (·.testFailCount) (fun _ _ => rfl) t (initDigest preFs)
  simpa [buildDigestFrom, initDigest] using h

theorem digest_testRunCount_pos_eq (preFs : World.AssocFs) (t : Trace) :
    decide ((buildDigestFrom preFs t).testRunCount > 0) = t.any isTestEvent := by
  have hzero : ((buildDigestFrom preFs t).testRunCount == 0) = t.all (fun e => !isTestEvent e) := by
    have h := foldl_counter_zero_iff isTestEvent (·.testRunCount) (fun _ _ => rfl) t (initDigest preFs)
    simpa [buildDigestFrom, initDigest] using h
  have hneg : decide ((buildDigestFrom preFs t).testRunCount > 0) = !((buildDigestFrom preFs t).testRunCount == 0) := by
    cases h : (buildDigestFrom preFs t).testRunCount <;> simp
  rw [hneg, hzero]
  clear hzero hneg
  induction t with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_and, Bool.not_not, ih]

private theorem foldl_lastMutIdx_eq (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).lastMutIdx = lastFileMutationIdx.go d.totalActions d.lastMutIdx t := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, lastFileMutationIdx.go, ih, digestStep]

private theorem foldl_lastPassTestIdx_eq (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).lastPassTestIdx = lastPassingTestIdx.go d.totalActions d.lastPassTestIdx t := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, lastPassingTestIdx.go, ih, digestStep]
    rfl

private theorem foldl_lastFailTestIdx_eq (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).lastFailTestIdx = lastFailingTestIdx.go d.totalActions d.lastFailTestIdx t := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, lastFailingTestIdx.go, ih, digestStep]

private theorem foldl_suiteLastIdx_eq (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).suiteLastIdx = latestSuiteIdxAux d.totalActions d.suiteLastIdx t := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, latestSuiteIdxAux, ih, digestStep]

theorem digest_suiteLastIdx_eq (preFs : World.AssocFs) (t : Trace) :
    (buildDigestFrom preFs t).suiteLastIdx = latestSuiteIdx t := by
  simpa [buildDigestFrom, initDigest, latestSuiteIdx] using foldl_suiteLastIdx_eq t (initDigest preFs)

private theorem foldl_lastLeanMutIdx_eq (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).lastLeanMutIdx = lastLeanMutationIdx.go d.totalActions d.lastLeanMutIdx t := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, lastLeanMutationIdx.go, ih, digestStep]

private theorem foldl_lastPassLakeBuildIdx_eq (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).lastPassLakeBuildIdx = lastPassingLakeBuildIdx.go d.totalActions d.lastPassLakeBuildIdx t := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, lastPassingLakeBuildIdx.go, ih, digestStep]

private theorem foldl_lastFailLakeBuildIdx_eq (t : Trace) (d : TraceDigest) :
    (t.foldl digestStep d).lastFailLakeBuildIdx = lastFailingLakeBuildIdx.go d.totalActions d.lastFailLakeBuildIdx t := by
  induction t generalizing d with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons, lastFailingLakeBuildIdx.go, ih, digestStep]

theorem digest_cleanProofBuild_eq (preFs : World.AssocFs) (t : Trace) :
    digestCleanProofBuild (buildDigestFrom preFs t) = proofBuildCleanAfterEdits t := by
  unfold digestCleanProofBuild proofBuildCleanAfterEdits buildDigestFrom initDigest
    lastPassingLakeBuildIdx lastLeanMutationIdx lastFailingLakeBuildIdx
  rw [foldl_lastPassLakeBuildIdx_eq, foldl_lastLeanMutIdx_eq, foldl_lastFailLakeBuildIdx_eq]
  rfl

theorem digest_testsFresh_eq (preFs : World.AssocFs) (t : Trace) :
    digestTestsFresh (buildDigestFrom preFs t) = testsFreshAfterEdits t := by
  unfold digestTestsFresh testsFreshAfterEdits
  rw [digest_allSuitesPassing_eq preFs t, digest_suiteLastIdx_eq preFs t]
  unfold buildDigestFrom initDigest lastPassingTestIdx lastFileMutationIdx lastFailingTestIdx
  rw [foldl_lastPassTestIdx_eq, foldl_lastMutIdx_eq, foldl_lastFailTestIdx_eq]
  rfl

theorem fastEvalOp_eq_evalPolicyOp (preFs : World.AssocFs) (t : Trace) (op : PolicyOp) :
    fastEvalOp t (buildDigestFrom preFs t) op = evalPolicyOp preFs t op := by
  cases op with
  | assertDirScope d => rfl
  | assertMultiDirScope ds =>
    unfold fastEvalOp
    cases hmut : ((buildDigestFrom preFs t).mutationCount == 0) with
    | true =>
      simp only [↓reduceIte]
      have hzero : t.all (fun e => !isFileMutationEvent e) = true := by
        simpa [digest_mutationCount_zero_eq] using hmut
      exact (zeroMutations_implies_multiDirScope preFs t ds hzero).symm
    | false =>
      simp [evalPolicyOp]
  | assertForbiddenPaths ps =>
    unfold fastEvalOp
    cases hmut : ((buildDigestFrom preFs t).mutationCount == 0) with
    | true =>
      simp only [↓reduceIte]
      have hzero : t.all (fun e => !isFileMutationEvent e) = true := by
        simpa [digest_mutationCount_zero_eq] using hmut
      exact (zeroMutations_implies_forbiddenPaths preFs t ps hzero).symm
    | false =>
      simp [evalPolicyOp]
  | assertForbiddenCommands ps =>
    cases ps with
    | nil =>
      simp only [fastEvalOp, evalPolicyOp, List.isEmpty_nil, ↓reduceIte]
      symm
      rw [List.all_eq_true]
      intro e _
      cases e <;> rfl
    | cons p rest =>
      simp [fastEvalOp, evalPolicyOp]
  | assertNoNetwork =>
    simpa [fastEvalOp, evalPolicyOp] using digest_networkCount_zero_eq preFs t
  | assertAllowedHosts hs =>
    unfold fastEvalOp
    cases hnet : ((buildDigestFrom preFs t).networkCount == 0) with
    | true =>
      simp only [↓reduceIte]
      have hno : evalPolicyOp preFs t .assertNoNetwork = true := by
        simpa [evalPolicyOp, digest_networkCount_zero_eq] using hnet
      exact (noNetwork_implies_allowedHosts preFs t hs hno).symm
    | false =>
      simp [evalPolicyOp]
  | assertNoDeletes =>
    simpa [fastEvalOp, evalPolicyOp] using digest_deleteCount_zero_eq preFs t
  | assertNoSecrets =>
    simpa [fastEvalOp, evalPolicyOp] using digest_secretCount_zero_eq preFs t
  | assertMaxMutations k =>
    simp [fastEvalOp, evalPolicyOp, digest_mutationCount_eq]
  | assertFileCreated p =>
    simp [fastEvalOp, evalPolicyOp, digest_finalFs_eq]
  | assertFilePresentFinal p =>
    simp [fastEvalOp, evalPolicyOp, digest_finalFs_eq]
  | assertCommandOk c => rfl
  | assertTestsPassed m =>
    simp only [fastEvalOp, evalPolicyOp, digest_testRunCount_pos_eq,
               digest_allSuitesPassing_eq, digest_totalTestsPassed_eq]
  | assertTestsFresh =>
    simpa [fastEvalOp, evalPolicyOp] using digest_testsFresh_eq preFs t
  | assertCleanProofBuild =>
    simpa [fastEvalOp, evalPolicyOp] using digest_cleanProofBuild_eq preFs t
  | assertExactActions n =>
    simp [fastEvalOp, evalPolicyOp, digest_totalActions_eq]

/-- MASTER ENGINE + COMPILER + WORLD CERTIFICATION THEOREM:
    Running the fast single-pass `fastEvalIR` on the optimized `PolicyIR` produces the
    EXACT same verdict as evaluating the unoptimized reference specification `evalIR`
    over `(preFs, t)`. -/
theorem fastEvalIR_optimize_eq_evalIR (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) :
    fastEvalIR preFs t (optimizeIR ir) = evalIR preFs t ir := by
  unfold fastEvalIR
  have hstep : (optimizeIR ir).all (fastEvalOp t (buildDigestFrom preFs t)) =
               (optimizeIR ir).all (evalPolicyOp preFs t) := by
    congr 1
    funext op
    exact fastEvalOp_eq_evalPolicyOp preFs t op
  rw [hstep]
  exact evalIR_optimize_eq preFs t ir

end Vouch
