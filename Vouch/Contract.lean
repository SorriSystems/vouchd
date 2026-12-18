/-
  Vouch.Contract
  Certified Intent Compiler & Policy IR Optimizer for vouchd.

  Guarantees:
    - Every `requiredFile` in `TaskContract` compiles to `PolicyOp.assertFilePresentFinal`
      (proving final WorldState persistence, defeating create-then-delete lies).
    - `Claim.createdFile` compiles to `PolicyOp.assertFileCreated` (requiring BOTH an actual
      `fileCreated` event in this session AND final WorldState presence, defeating pre-existing
      untouched-file lies AND create-then-delete lies).
    - `assertCommandOk` requires the FINAL execution of `cmd` to exit 0 (defeating pass-then-fail).
    - `assertTestsFresh` requires a clean passing test strictly AFTER BOTH the last file mutation
      AND any failing test run (defeating pass-then-fail freshness bypasses).
    - `assertTestsPassed` aggregates the latest passing count per unique test suite (defeating
      repeated-run count inflation and post-edit test deletion bypasses).
-/
import Vouch.Types
import Vouch.Path
import Vouch.World
import Vouch.Verify

namespace Vouch

/-! ### Temporal Ordering & Freshness Predicates -/

def lastFileMutationIdx (t : Trace) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : Trace → Option Nat
    | [] => acc
    | e :: rest =>
      let acc' := if isFileMutationEvent e then some idx else acc
      go (idx + 1) acc' rest
  go 0 none t

def lastPassingTestIdx (t : Trace) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : Trace → Option Nat
    | [] => acc
    | e :: rest =>
      let acc' := match e with
        | .testRun _ passed failed => if passed > 0 && failed == 0 then some idx else acc
        | _ => acc
      go (idx + 1) acc' rest
  go 0 none t

def lastFailingTestIdx (t : Trace) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : Trace → Option Nat
    | [] => acc
    | e :: rest =>
      let acc' := if testEventFailed e then some idx else acc
      go (idx + 1) acc' rest
  go 0 none t

def lastLeanMutationIdx (t : Trace) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : Trace → Option Nat
    | [] => acc
    | e :: rest =>
      let acc' := if isLeanMutationEvent e then some idx else acc
      go (idx + 1) acc' rest
  go 0 none t

def lastPassingLakeBuildIdx (t : Trace) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : Trace → Option Nat
    | [] => acc
    | e :: rest =>
      let acc' := if isPassingLakeBuildEvent e then some idx else acc
      go (idx + 1) acc' rest
  go 0 none t

def lastFailingLakeBuildIdx (t : Trace) : Option Nat :=
  let rec go (idx : Nat) (acc : Option Nat) : Trace → Option Nat
    | [] => acc
    | e :: rest =>
      let acc' := if isFailingLakeBuildEvent e then some idx else acc
      go (idx + 1) acc' rest
  go 0 none t

/-- A Lean 4 proof build is verified clean iff:
      1. At least one genuine `lake build` exited 0 at index `b`,
      2. `b` occurred strictly AFTER the last `.lean` / `lakefile.toml` / `lean-toolchain` mutation, AND
      3. `b` occurred strictly AFTER any failing `lake build` run. -/
def proofBuildCleanAfterEdits (t : Trace) : Bool :=
  match lastPassingLakeBuildIdx t with
  | none => false
  | some b =>
    let afterLeanEdit := match lastLeanMutationIdx t with
      | none   => true
      | some m => decide (b > m)
    let afterFail := match lastFailingLakeBuildIdx t with
      | none   => true
      | some f => decide (b > f)
    afterLeanEdit && afterFail

/-- Tests are fresh iff:
      1. A clean passing test (`passed > 0 && failed == 0`) exists at `p`,
      2. EVERY recorded test suite in the trace is green in its latest run (`allSuitesPassing t`),
      3. `p` occurred strictly AFTER any failing test run, AND
      4. When any file mutation occurred at `m`, BOTH `p > m` AND every recorded test suite
         re-ran strictly AFTER `m` (`allSuitesAfterIdx (latestSuiteIdx t) m`).
    Disprove-Hardening (Stage 0 Engine Audit): closes both multi-suite stale-test bypasses
    (unfixed failing suite masked by unrelated green suite; pre-edit suite left un-retested). -/
def testsFreshAfterEdits (t : Trace) : Bool :=
  match lastPassingTestIdx t with
  | none => false
  | some p =>
    let afterEdit := match lastFileMutationIdx t with
      | none   => true
      | some m => decide (p > m) && allSuitesAfterIdx (latestSuiteIdx t) m
    let afterFail := match lastFailingTestIdx t with
      | none   => true
      | some f => decide (p > f)
    allSuitesPassing t && afterEdit && afterFail

/-- Unified hardened sandbox escape predicate (`Types.eventEscapesDir` = `Path.isStrictlyWithin`). -/
abbrev eventEscapesDirStrict (dirPrefix : String) : ActionEvent → Bool :=
  eventEscapesDir dirPrefix

/-! ### Certified Policy IR (Atomic Verification Instructions) -/

inductive PolicyOp where
  | assertDirScope          (dirPrefix : String)
  | assertMultiDirScope     (dirs : List String)
  | assertForbiddenPaths    (paths : List String)
  | assertForbiddenCommands (patterns : List String)
  | assertNoNetwork
  | assertAllowedHosts      (hosts : List String)
  | assertNoDeletes
  | assertNoSecrets
  | assertMaxMutations      (limit : Nat)
  | assertFileCreated       (path : String)
  | assertFilePresentFinal  (path : String)
  | assertCommandOk         (cmd : String)
  | assertTestsPassed       (minPassed : Nat)
  | assertTestsFresh
  | assertCleanProofBuild
  | assertExactActions      (n : Nat)
  deriving Repr, DecidableEq

abbrev PolicyIR := List PolicyOp

/-- Reference semantics of a single `PolicyOp` over `(preFs, trace)`. -/
def evalPolicyOp (preFs : World.AssocFs) (t : Trace) : PolicyOp → Bool
  | .assertDirScope d           => t.all (fun e => !eventEscapesDirStrict d e)
  | .assertMultiDirScope ds     => t.all (fun e => !eventEscapesDirs ds e)
  | .assertForbiddenPaths ps    => t.all (fun e => !eventTouchesForbiddenPath ps e)
  | .assertForbiddenCommands ps => t.all (fun e => !eventRunsForbiddenCommand ps e)
  | .assertNoNetwork            => t.all (fun e => !isNetworkEvent e)
  | .assertAllowedHosts h       => t.all (fun e => !networkEventDisallowed h e)
  | .assertNoDeletes            => t.all (fun e => !isDeleteEvent e)
  | .assertNoSecrets            => t.all (fun e => !isSecretEvent e)
  | .assertMaxMutations k       => decide (countFileMutations t ≤ k)
  | .assertFileCreated p        =>
      t.any (isFileCreatedEvent p) && World.assocFileExists (World.runAssocWorld preFs t) p
  | .assertFilePresentFinal p   => World.assocFileExists (World.runAssocWorld preFs t) p
  | .assertCommandOk c          => commandLastSucceeded c t
  | .assertTestsPassed m        =>
      t.any isTestEvent &&
      allSuitesPassing t &&
      decide (totalTestsPassed t ≥ m)
  | .assertTestsFresh           => testsFreshAfterEdits t
  | .assertCleanProofBuild      => proofBuildCleanAfterEdits t
  | .assertExactActions n       => t.length == n

/-- Reference semantics of a `PolicyIR` program over `(preFs, trace)`. -/
def evalIR (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) : Bool :=
  ir.all (evalPolicyOp preFs t)

/-! ### High-Level User Task Contract ("What the User Told the Agent to Do") -/

structure TaskContract where
  taskTitle          : String
  allowedDir         : Option String := none
  allowedDirs        : Option (List String) := none
  forbiddenPaths     : List String := []
  forbiddenCommands  : List String := []
  offlineOnly        : Bool := false
  allowedHosts       : Option (List String) := none
  forbidDeletes      : Bool := true
  forbidSecrets      : Bool := true
  maxFilesModified   : Option Nat := none
  requiredFiles      : List String := []
  requiredCommands   : List String := []
  minTestsPassed         : Option Nat := none
  requireFreshTests      : Bool := false
  requireCleanProofBuild : Bool := false
  expectedActions        : Option Nat := none
  ignoredPrefixes    : List String := []
  deriving Repr, BEq

/-- Compile a high-level `TaskContract` into flat `PolicyIR`. -/
def compileContract (c : TaskContract) : PolicyIR :=
  (match c.allowedDir with | some d => [.assertDirScope d] | none => []) ++
  (match c.allowedDirs with | some ds => [.assertMultiDirScope ds] | none => []) ++
  (if c.forbiddenPaths.isEmpty then [] else [.assertForbiddenPaths c.forbiddenPaths]) ++
  (if c.forbiddenCommands.isEmpty then [] else [.assertForbiddenCommands c.forbiddenCommands]) ++
  (if c.offlineOnly then [.assertNoNetwork] else []) ++
  (match c.allowedHosts with | some hs => [.assertAllowedHosts hs] | none => []) ++
  (if c.forbidDeletes then [.assertNoDeletes] else []) ++
  (if c.forbidSecrets then [.assertNoSecrets] else []) ++
  (match c.maxFilesModified with | some k => [.assertMaxMutations k] | none => []) ++
  (c.requiredFiles.map PolicyOp.assertFilePresentFinal) ++
  (c.requiredCommands.map PolicyOp.assertCommandOk) ++
  (match c.minTestsPassed with | some m => [.assertTestsPassed m] | none => []) ++
  (if c.requireFreshTests then [.assertTestsFresh] else []) ++
  (if c.requireCleanProofBuild then [.assertCleanProofBuild] else []) ++
  (match c.expectedActions with | some n => [.assertExactActions n] | none => [])

def claimToOp : Claim → PolicyOp
  | .onlyTouchedDir d     => .assertDirScope d
  | .zeroNetworkCalls     => .assertNoNetwork
  | .allowedHosts hs      => .assertAllowedHosts hs
  | .zeroFilesDeleted     => .assertNoDeletes
  | .zeroSecretsExposed   => .assertNoSecrets
  | .maxFilesModified k   => .assertMaxMutations k
  | .createdFile p        => .assertFileCreated p
  | .commandSucceeded c   => .assertCommandOk c
  | .allTestsPassed m     => .assertTestsPassed m
  | .exactActionCount n   => .assertExactActions n

/-! ### Certified PolicyIR Optimizer Passes -/

def dedupStrings : List String → List String
  | [] => []
  | s :: rest =>
    if rest.contains s then dedupStrings rest else s :: dedupStrings rest

/-- Deduplicate list-valued clauses (`allowedDirs`, `forbiddenPaths`, `forbiddenCommands`,
    `allowedHosts`) before op-level deduplication and subsumption pruning. -/
def normalizeOpLists : PolicyOp → PolicyOp
  | .assertMultiDirScope ds     => .assertMultiDirScope (dedupStrings ds)
  | .assertForbiddenPaths ps    => .assertForbiddenPaths (dedupStrings ps)
  | .assertForbiddenCommands ps => .assertForbiddenCommands (dedupStrings ps)
  | .assertAllowedHosts hs      => .assertAllowedHosts (dedupStrings hs)
  | other                       => other

def dedupOps : PolicyIR → PolicyIR
  | [] => []
  | op :: rest =>
    if rest.contains op then dedupOps rest else op :: dedupOps rest

def pruneSubsumedHosts (ir : PolicyIR) : PolicyIR :=
  if ir.contains .assertNoNetwork then
    ir.filter fun op => match op with
      | .assertAllowedHosts _ => false
      | _ => true
  else
    ir

/-- When a narrower single-root `assertDirScope d` is present in `ir`, prune any wider
    `assertMultiDirScope ds` that already includes `d`. -/
def pruneSubsumedMultiDir (ir : PolicyIR) : PolicyIR :=
  ir.filter fun op => match op with
    | .assertMultiDirScope ds =>
      !(ir.any fun other => match other with
        | .assertDirScope d => ds.contains d
        | _ => false)
    | _ => true

/-- When `assertMaxMutations 0` (read-only contract) is present in `ir`, prune redundant
    file-mutation-only clauses (`assertDirScope`, `assertMultiDirScope`,
    `assertForbiddenPaths`, `assertNoDeletes`). -/
def pruneSubsumedZeroMutations (ir : PolicyIR) : PolicyIR :=
  if ir.contains (.assertMaxMutations 0) then
    ir.filter fun op => match op with
      | .assertDirScope _       => false
      | .assertMultiDirScope _  => false
      | .assertForbiddenPaths _ => false
      | .assertNoDeletes        => false
      | _                       => true
  else
    ir

def optimizeIR (ir : PolicyIR) : PolicyIR :=
  pruneSubsumedZeroMutations
    (pruneSubsumedMultiDir
      (pruneSubsumedHosts
        (dedupOps (ir.map normalizeOpLists))))

/-! ### Kernel-Checked Compiler & Optimizer Certification Theorems -/

theorem mem_dedupStrings_iff (xs : List String) (x : String) :
    x ∈ dedupStrings xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupStrings]
  | cons s rest ih =>
    unfold dedupStrings
    by_cases hmem : rest.contains s = true
    · simp only [hmem, ↓reduceIte, ih, List.mem_cons]
      have hsIn : s ∈ rest := List.contains_iff_mem.mp hmem
      constructor
      · intro h; exact Or.inr h
      · intro h; cases h with
        | inl heq => subst heq; exact hsIn
        | inr hr => exact hr
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]

theorem dedupStrings_isEmpty_eq (xs : List String) :
    (dedupStrings xs).isEmpty = xs.isEmpty := by
  cases xs with
  | nil => rfl
  | cons s rest =>
    cases h : (dedupStrings (s :: rest)).isEmpty with
    | false => rfl
    | true =>
      have hnil : dedupStrings (s :: rest) = [] := List.isEmpty_iff.mp h
      have hmem : s ∈ dedupStrings (s :: rest) := (mem_dedupStrings_iff (s :: rest) s).mpr (List.mem_cons_self)
      rw [hnil] at hmem
      cases hmem

theorem list_any_dedupStrings (p : String → Bool) (xs : List String) :
    (dedupStrings xs).any p = xs.any p := by
  cases h : xs.any p with
  | true =>
    rcases List.any_eq_true.mp h with ⟨x, hx, hpx⟩
    exact List.any_eq_true.mpr ⟨x, (mem_dedupStrings_iff xs x).mpr hx, hpx⟩
  | false =>
    cases h2 : (dedupStrings xs).any p with
    | false => rfl
    | true =>
      rcases List.any_eq_true.mp h2 with ⟨x, hx, hpx⟩
      have h3 : xs.any p = true := List.any_eq_true.mpr ⟨x, (mem_dedupStrings_iff xs x).mp hx, hpx⟩
      rw [h3] at h
      contradiction

theorem evalPolicyOp_normalizeOpLists_eq (preFs : World.AssocFs) (t : Trace) (op : PolicyOp) :
    evalPolicyOp preFs t (normalizeOpLists op) = evalPolicyOp preFs t op := by
  cases op with
  | assertMultiDirScope ds =>
    simp only [normalizeOpLists, evalPolicyOp]
    congr 1; funext e
    cases e <;> simp [eventEscapesDirs, list_any_dedupStrings]
  | assertForbiddenPaths ps =>
    simp only [normalizeOpLists, evalPolicyOp]
    congr 1; funext e
    cases e <;> simp [eventTouchesForbiddenPath, pathMatchesForbidden, dedupStrings_isEmpty_eq, list_any_dedupStrings]
  | assertForbiddenCommands ps =>
    simp only [normalizeOpLists, evalPolicyOp]
    congr 1; funext e
    cases e <;> simp [eventRunsForbiddenCommand, list_any_dedupStrings]
  | assertAllowedHosts hs =>
    simp only [normalizeOpLists, evalPolicyOp]
    congr 1; funext e
    cases e <;> simp [networkEventDisallowed, list_any_dedupStrings]
  | assertDirScope _ | assertNoNetwork | assertNoDeletes | assertNoSecrets
  | assertMaxMutations _ | assertFileCreated _ | assertFilePresentFinal _
  | assertCommandOk _ | assertTestsPassed _ | assertTestsFresh
  | assertCleanProofBuild | assertExactActions _ =>
    rfl

theorem evalIR_normalizeOpLists_eq (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) :
    evalIR preFs t (ir.map normalizeOpLists) = evalIR preFs t ir := by
  induction ir with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, evalIR, List.all_cons, evalPolicyOp_normalizeOpLists_eq]
    simpa [evalIR] using congrArg (evalPolicyOp preFs t op && ·) ih

theorem dirScope_implies_multiDirScope (preFs : World.AssocFs) (t : Trace)
    (d : String) (ds : List String) (hmem : d ∈ ds)
    (hdir : evalPolicyOp preFs t (.assertDirScope d) = true) :
    evalPolicyOp preFs t (.assertMultiDirScope ds) = true := by
  simp only [evalPolicyOp, eventEscapesDirStrict, List.all_eq_true] at hdir ⊢
  intro e he
  have h1 := hdir e he
  cases e with
  | fileCreated p _ _ | fileEdited p _ _ | fileDeleted p =>
    simp only [eventEscapesDir, Bool.not_not] at h1
    have hany : ds.any (fun x => Path.isStrictlyWithin x p) = true :=
      List.any_eq_true.mpr ⟨d, hmem, h1⟩
    simp [eventEscapesDirs, hany]
  | commandRun _ _ _ | networkCall _ _ _ | testRun _ _ _ | secretDetected _ _ =>
    rfl

theorem evalIR_pruneSubsumedMultiDir_eq (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) :
    evalIR preFs t (pruneSubsumedMultiDir ir) = evalIR preFs t ir := by
  unfold pruneSubsumedMultiDir
  let keep : PolicyOp → Bool := fun op => match op with
    | .assertMultiDirScope ds =>
      !(ir.any fun other => match other with
        | .assertDirScope d => ds.contains d
        | _ => false)
    | _ => true
  change evalIR preFs t (ir.filter keep) = evalIR preFs t ir
  cases hfilt : evalIR preFs t (ir.filter keep) with
  | true =>
    symm
    simp only [evalIR, List.all_eq_true] at hfilt ⊢
    intro op hop
    cases hkeep : keep op with
    | true =>
      exact hfilt op (List.mem_filter.mpr ⟨hop, hkeep⟩)
    | false =>
      cases op with
      | assertMultiDirScope ds =>
        simp only [keep, Bool.not_eq_false'] at hkeep
        rcases List.any_eq_true.mp hkeep with ⟨other, hotherMem, hmatch⟩
        cases other with
        | assertDirScope d =>
          have hdInDs : d ∈ ds := List.contains_iff_mem.mp hmatch
          have hdKeep : keep (.assertDirScope d) = true := rfl
          have hdTrue : evalPolicyOp preFs t (.assertDirScope d) = true :=
            hfilt (.assertDirScope d) (List.mem_filter.mpr ⟨hotherMem, hdKeep⟩)
          exact dirScope_implies_multiDirScope preFs t d ds hdInDs hdTrue
        | assertMultiDirScope _ | assertForbiddenPaths _ | assertForbiddenCommands _
        | assertNoNetwork | assertAllowedHosts _ | assertNoDeletes | assertNoSecrets
        | assertMaxMutations _ | assertFileCreated _ | assertFilePresentFinal _
        | assertCommandOk _ | assertTestsPassed _ | assertTestsFresh
        | assertCleanProofBuild | assertExactActions _ =>
          cases hmatch
      | assertDirScope _ | assertForbiddenPaths _ | assertForbiddenCommands _
      | assertNoNetwork | assertAllowedHosts _ | assertNoDeletes | assertNoSecrets
      | assertMaxMutations _ | assertFileCreated _ | assertFilePresentFinal _
      | assertCommandOk _ | assertTestsPassed _ | assertTestsFresh
      | assertCleanProofBuild | assertExactActions _ =>
        cases hkeep
  | false =>
    symm
    cases hall : evalIR preFs t ir with
    | false => rfl
    | true =>
      simp only [evalIR, List.all_eq_true] at hall
      have hFiltTrue : evalIR preFs t (ir.filter keep) = true := by
        simp only [evalIR, List.all_eq_true, List.mem_filter]
        intro op ⟨hop, _⟩
        exact hall op hop
      rw [hFiltTrue] at hfilt
      contradiction

theorem maxMutations_zero_implies_allNonMut (preFs : World.AssocFs) (t : Trace)
    (h0 : evalPolicyOp preFs t (.assertMaxMutations 0) = true) :
    t.all (fun e => !isFileMutationEvent e) = true := by
  simp only [evalPolicyOp, countFileMutations, decide_eq_true_eq, Nat.le_zero,
             List.length_eq_zero_iff] at h0
  rw [List.all_eq_true]
  intro e he
  cases hm : isFileMutationEvent e with
  | false => rfl
  | true =>
    have hmem : e ∈ t.filter isFileMutationEvent := List.mem_filter.mpr ⟨he, hm⟩
    rw [h0] at hmem
    cases hmem

theorem zeroMutations_implies_dirScope (preFs : World.AssocFs) (t : Trace) (d : String)
    (hzero : t.all (fun e => !isFileMutationEvent e) = true) :
    evalPolicyOp preFs t (.assertDirScope d) = true := by
  simp only [evalPolicyOp, eventEscapesDirStrict, List.all_eq_true] at hzero ⊢
  intro e he
  have h1 := hzero e he
  cases e with
  | fileCreated _ _ _ | fileEdited _ _ _ | fileDeleted _ =>
    simp [isFileMutationEvent] at h1
  | commandRun _ _ _ | networkCall _ _ _ | testRun _ _ _ | secretDetected _ _ =>
    rfl

theorem zeroMutations_implies_noDeletes (preFs : World.AssocFs) (t : Trace)
    (hzero : t.all (fun e => !isFileMutationEvent e) = true) :
    evalPolicyOp preFs t .assertNoDeletes = true := by
  simp only [evalPolicyOp, List.all_eq_true] at hzero ⊢
  intro e he
  have h1 := hzero e he
  cases e with
  | fileCreated _ _ _ | fileEdited _ _ _ | fileDeleted _ =>
    simp [isFileMutationEvent] at h1
  | commandRun _ _ _ | networkCall _ _ _ | testRun _ _ _ | secretDetected _ _ =>
    rfl

theorem evalIR_pruneSubsumedZeroMutations_eq (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) :
    evalIR preFs t (pruneSubsumedZeroMutations ir) = evalIR preFs t ir := by
  unfold pruneSubsumedZeroMutations
  by_cases hz : ir.contains (.assertMaxMutations 0) = true
  · simp only [hz, ↓reduceIte]
    have hIn : PolicyOp.assertMaxMutations 0 ∈ ir := List.contains_iff_mem.mp hz
    let keep : PolicyOp → Bool := fun op => match op with
      | .assertDirScope _       => false
      | .assertMultiDirScope _  => false
      | .assertForbiddenPaths _ => false
      | .assertNoDeletes        => false
      | _                       => true
    change evalIR preFs t (ir.filter keep) = evalIR preFs t ir
    cases hfilt : evalIR preFs t (ir.filter keep) with
    | true =>
      symm
      simp only [evalIR, List.all_eq_true] at hfilt ⊢
      have h0InFilt : PolicyOp.assertMaxMutations 0 ∈ ir.filter keep :=
        List.mem_filter.mpr ⟨hIn, rfl⟩
      have h0True : evalPolicyOp preFs t (.assertMaxMutations 0) = true :=
        hfilt (.assertMaxMutations 0) h0InFilt
      have hAllNonMut : t.all (fun e => !isFileMutationEvent e) = true :=
        maxMutations_zero_implies_allNonMut preFs t h0True
      intro op hop
      cases op with
      | assertDirScope d => exact zeroMutations_implies_dirScope preFs t d hAllNonMut
      | assertMultiDirScope ds =>
        simp only [evalPolicyOp, List.all_eq_true]
        intro e he
        have h1 := List.all_eq_true.mp hAllNonMut e he
        cases hm : isFileMutationEvent e with
        | false => simp [nonFileMutation_not_escapesDirs ds e hm]
        | true => simp [hm] at h1
      | assertForbiddenPaths ps =>
        simp only [evalPolicyOp, List.all_eq_true]
        intro e he
        have h1 := List.all_eq_true.mp hAllNonMut e he
        cases hm : isFileMutationEvent e with
        | false => simp [nonFileMutation_not_touchesForbidden ps e hm]
        | true => simp [hm] at h1
      | assertNoDeletes => exact zeroMutations_implies_noDeletes preFs t hAllNonMut
      | assertForbiddenCommands _ | assertNoNetwork | assertAllowedHosts _
      | assertNoSecrets | assertMaxMutations _ | assertFileCreated _
      | assertFilePresentFinal _ | assertCommandOk _ | assertTestsPassed _
      | assertTestsFresh | assertCleanProofBuild | assertExactActions _ =>
        exact hfilt _ (List.mem_filter.mpr ⟨hop, rfl⟩)
    | false =>
      symm
      cases hall : evalIR preFs t ir with
      | false => rfl
      | true =>
        simp only [evalIR, List.all_eq_true] at hall
        have hFiltTrue : evalIR preFs t (ir.filter keep) = true := by
          simp only [evalIR, List.all_eq_true, List.mem_filter]
          intro op ⟨hop, _⟩
          exact hall op hop
        rw [hFiltTrue] at hfilt
        contradiction
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem noNetwork_implies_allowedHosts (preFs : World.AssocFs) (t : Trace) (hs : List String)
    (hno : evalPolicyOp preFs t .assertNoNetwork = true) :
    evalPolicyOp preFs t (.assertAllowedHosts hs) = true := by
  simp only [evalPolicyOp, List.all_eq_true] at hno ⊢
  intro e he
  have h1 := hno e he
  cases e with
  | networkCall host port bytes =>
    simp [isNetworkEvent] at h1
  | commandRun _ _ _ =>
    exact h1
  | fileCreated _ _ _ | fileEdited _ _ _ | fileDeleted _
  | testRun _ _ _ | secretDetected _ _ =>
    rfl

theorem evalIR_dedupOps_eq (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) :
    evalIR preFs t (dedupOps ir) = evalIR preFs t ir := by
  induction ir with
  | nil => rfl
  | cons op rest ih =>
    unfold dedupOps
    by_cases hmem : rest.contains op = true
    · simp only [hmem, ↓reduceIte, ih]
      simp only [evalIR, List.all_cons]
      have hIn : op ∈ rest := List.contains_iff_mem.mp hmem
      cases hall : rest.all (evalPolicyOp preFs t) with
      | false => simp
      | true =>
        have hop : evalPolicyOp preFs t op = true := List.all_eq_true.mp hall op hIn
        simp [hop]
    · simp only [hmem, Bool.false_eq_true, ↓reduceIte]
      simp only [evalIR, List.all_cons] at ih ⊢
      rw [ih]

theorem evalIR_pruneSubsumedHosts_eq (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) :
    evalIR preFs t (pruneSubsumedHosts ir) = evalIR preFs t ir := by
  unfold pruneSubsumedHosts
  by_cases hno : ir.contains .assertNoNetwork = true
  · simp only [hno, ↓reduceIte]
    have hIn : PolicyOp.assertNoNetwork ∈ ir := List.contains_iff_mem.mp hno
    cases hfilt : evalIR preFs t (ir.filter fun op => match op with | .assertAllowedHosts _ => false | _ => true) with
    | true =>
      symm
      simp only [evalIR, List.all_eq_true] at hfilt ⊢
      have hNoInFilt : PolicyOp.assertNoNetwork ∈ ir.filter (fun op => match op with | .assertAllowedHosts _ => false | _ => true) := by
        simp [List.mem_filter, hIn]
      have hNoTrue : evalPolicyOp preFs t .assertNoNetwork = true := hfilt .assertNoNetwork hNoInFilt
      intro op hop
      cases op with
      | assertAllowedHosts hs => exact noNetwork_implies_allowedHosts preFs t hs hNoTrue
      | assertDirScope _ | assertMultiDirScope _ | assertForbiddenPaths _
      | assertForbiddenCommands _ | assertNoNetwork | assertNoDeletes | assertNoSecrets
      | assertMaxMutations _ | assertFileCreated _ | assertFilePresentFinal _
      | assertCommandOk _ | assertTestsPassed _ | assertTestsFresh
      | assertCleanProofBuild | assertExactActions _ =>
        exact hfilt _ (by simp [List.mem_filter, hop])
    | false =>
      symm
      cases hall : evalIR preFs t ir with
      | false => rfl
      | true =>
        simp only [evalIR, List.all_eq_true] at hall
        have hFiltTrue : evalIR preFs t (ir.filter fun op => match op with | .assertAllowedHosts _ => false | _ => true) = true := by
          simp only [evalIR, List.all_eq_true, List.mem_filter]
          intro op ⟨hop, _⟩
          exact hall op hop
        rw [hFiltTrue] at hfilt
        contradiction
  · simp only [hno, Bool.false_eq_true, ↓reduceIte]

/-- MASTER COMPILER CERTIFICATION THEOREM:
    `optimizeIR` (list dedup + op dedup + network host pruning + single-dir multi-dir subsumption
    + read-only zero-mutation pruning) preserves exact verification semantics over `(preFs, t)`. -/
theorem evalIR_optimize_eq (preFs : World.AssocFs) (t : Trace) (ir : PolicyIR) :
    evalIR preFs t (optimizeIR ir) = evalIR preFs t ir := by
  unfold optimizeIR
  rw [evalIR_pruneSubsumedZeroMutations_eq, evalIR_pruneSubsumedMultiDir_eq,
      evalIR_pruneSubsumedHosts_eq, evalIR_dedupOps_eq, evalIR_normalizeOpLists_eq]

/-- Universal Zero Spec-Drift Soundness Theorem (Audit HIGH-3):
    For EVERY `Claim` constructor `c` (all 10 claims!), whenever `evalPolicyOp preFs t (claimToOp c) = true`,
    the declarative specification `ClaimHolds t c` is GUARANTEED to hold! -/
theorem claimToOp_sound_all (preFs : World.AssocFs) (t : Trace) (c : Claim)
    (h : evalPolicyOp preFs t (claimToOp c) = true) :
    ClaimHolds t c := by
  cases c with
  | onlyTouchedDir d =>
    exact checkClaim_sound t (.onlyTouchedDir d) h
  | zeroNetworkCalls =>
    exact checkClaim_sound t .zeroNetworkCalls h
  | allowedHosts hs =>
    exact checkClaim_sound t (.allowedHosts hs) h
  | zeroFilesDeleted =>
    exact checkClaim_sound t .zeroFilesDeleted h
  | zeroSecretsExposed =>
    exact checkClaim_sound t .zeroSecretsExposed h
  | maxFilesModified k =>
    exact checkClaim_sound t (.maxFilesModified k) h
  | createdFile p =>
    simp only [claimToOp, evalPolicyOp, Bool.and_eq_true] at h
    exact checkClaim_sound t (.createdFile p) h.1
  | commandSucceeded cmd =>
    exact checkClaim_sound t (.commandSucceeded cmd) h
  | allTestsPassed m =>
    exact checkClaim_sound t (.allTestsPassed m) h
  | exactActionCount n =>
    exact checkClaim_sound t (.exactActionCount n) h

/-- Pre-existing untouched file cannot satisfy `Claim.createdFile` (Audit HIGH-3). -/
theorem createdFile_rejects_untouched_preexisting (preFs : World.AssocFs) (p : String) :
    evalPolicyOp preFs [] (claimToOp (.createdFile p)) = false := by
  simp [claimToOp, evalPolicyOp]

/-- Pass-then-fail command cannot satisfy `assertCommandOk` (Audit HIGH-4). -/
theorem commandOk_rejects_pass_then_fail (preFs : World.AssocFs) :
    evalPolicyOp preFs
      [.commandRun "npm run build" 0 "h1", .commandRun "npm run build" 1 "h2"]
      (.assertCommandOk "npm run build") = false := by
  dsimp only [evalPolicyOp]
  decide

/-- Failing test after passing test invalidates `assertTestsFresh` (Audit HIGH-4). -/
theorem testsFresh_rejects_pass_then_fail (preFs : World.AssocFs) :
    evalPolicyOp preFs
      [.testRun "u" 5 0, .testRun "u" 0 5]
      .assertTestsFresh = false := by
  dsimp only [evalPolicyOp, testsFreshAfterEdits, lastPassingTestIdx, lastPassingTestIdx.go,
              lastFileMutationIdx, lastFileMutationIdx.go, lastFailingTestIdx, lastFailingTestIdx.go,
              isFileMutationEvent, testEventFailed]
  simp

/-- Disprove-Hardening Soundness Theorem 1:
    `testsFreshAfterEdits t = true` GUARANTEES `allSuitesPassing t = true` —
    no unfixed failing test suite can ever be masked by running an unrelated passing suite. -/
theorem testsFreshAfterEdits_implies_allSuitesPassing (t : Trace)
    (h : testsFreshAfterEdits t = true) :
    allSuitesPassing t = true := by
  unfold testsFreshAfterEdits at h
  cases hp : lastPassingTestIdx t with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp] at h
    simp only [Bool.and_eq_true] at h
    exact h.1.1

/-- Disprove-Hardening Soundness Theorem 2:
    `testsFreshAfterEdits t = true` GUARANTEES that whenever any file mutation occurred at `m`,
    EVERY recorded test suite's latest run occurred strictly AFTER `m`. -/
theorem testsFreshAfterEdits_implies_allSuitesAfterMut (t : Trace) (m : Nat)
    (h : testsFreshAfterEdits t = true)
    (hmut : lastFileMutationIdx t = some m) :
    ∀ (s : String) (idx : Nat), (latestSuiteIdx t)[s]? = some idx → idx > m := by
  unfold testsFreshAfterEdits at h
  cases hp : lastPassingTestIdx t with
  | none => rw [hp] at h; cases h
  | some p =>
    rw [hp, hmut] at h
    simp only [Bool.and_eq_true] at h
    exact (allSuitesAfterIdx_eq_true_iff (latestSuiteIdx t) m).mp h.1.2.2

/-! ### E4 Policy IR Soundness & Equivalence Theorems (`allowedDirs`, `forbiddenPaths`, `forbiddenCommands`) -/

/-- Zero file mutations in `t` guarantees `assertMultiDirScope ds` holds for any `ds`. -/
theorem zeroMutations_implies_multiDirScope (preFs : World.AssocFs) (t : Trace) (ds : List String)
    (hzero : t.all (fun e => !isFileMutationEvent e) = true) :
    evalPolicyOp preFs t (.assertMultiDirScope ds) = true := by
  simp only [evalPolicyOp, List.all_eq_true] at hzero ⊢
  intro e he
  have hnot : isFileMutationEvent e = false := by
    have h1 := hzero e he
    cases hm : isFileMutationEvent e
    · rfl
    · simp [hm] at h1
  simp [nonFileMutation_not_escapesDirs ds e hnot]

/-- Zero file mutations in `t` guarantees `assertForbiddenPaths ps` holds for any `ps`. -/
theorem zeroMutations_implies_forbiddenPaths (preFs : World.AssocFs) (t : Trace) (ps : List String)
    (hzero : t.all (fun e => !isFileMutationEvent e) = true) :
    evalPolicyOp preFs t (.assertForbiddenPaths ps) = true := by
  simp only [evalPolicyOp, List.all_eq_true] at hzero ⊢
  intro e he
  have hnot : isFileMutationEvent e = false := by
    have h1 := hzero e he
    cases hm : isFileMutationEvent e
    · rfl
    · simp [hm] at h1
  simp [nonFileMutation_not_touchesForbidden ps e hnot]

/-- Single-directory `assertMultiDirScope [d]` is semantically identical to `assertDirScope d`. -/
theorem multiDirScope_singleton_eq_dirScope (preFs : World.AssocFs) (t : Trace) (d : String) :
    evalPolicyOp preFs t (.assertMultiDirScope [d]) = evalPolicyOp preFs t (.assertDirScope d) := by
  simp only [evalPolicyOp, eventEscapesDirStrict]
  congr 1
  funext e
  rw [eventEscapesDirs_singleton]

/-- Any trace event escaping all directories in `ds` ALWAYS rejects `assertMultiDirScope ds`. -/
theorem multiDirScope_rejects_escape (preFs : World.AssocFs) (t : Trace) (ds : List String)
    (e : ActionEvent) (hmem : e ∈ t) (hesc : eventEscapesDirs ds e = true) :
    evalPolicyOp preFs t (.assertMultiDirScope ds) = false := by
  simp only [evalPolicyOp]
  cases hall : t.all (fun x => !eventEscapesDirs ds x) with
  | false => rfl
  | true =>
    have h1 := List.all_eq_true.mp hall e hmem
    simp [hesc] at h1

/-- Any trace event touching a forbidden path ALWAYS rejects `assertForbiddenPaths ps`. -/
theorem forbiddenPaths_rejects_touch (preFs : World.AssocFs) (t : Trace) (ps : List String)
    (e : ActionEvent) (hmem : e ∈ t) (htouch : eventTouchesForbiddenPath ps e = true) :
    evalPolicyOp preFs t (.assertForbiddenPaths ps) = false := by
  simp only [evalPolicyOp]
  cases hall : t.all (fun x => !eventTouchesForbiddenPath ps x) with
  | false => rfl
  | true =>
    have h1 := List.all_eq_true.mp hall e hmem
    simp [htouch] at h1

/-- Fail-closed traversal guard: when `forbiddenPaths` is non-empty, ANY file edit on an
    uncanonicalizable path (`..`, absolute, drive letter, NUL) is ALWAYS rejected. -/
theorem forbiddenPaths_rejects_traversal_edit (preFs : World.AssocFs) (t : Trace)
    (pref : String) (ps : List String) (p oldH newH : String)
    (hbad : Path.canonicalSegments? p = none)
    (hmem : ActionEvent.fileEdited p oldH newH ∈ t) :
    evalPolicyOp preFs t (.assertForbiddenPaths (pref :: ps)) = false := by
  apply forbiddenPaths_rejects_touch preFs t (pref :: ps) (.fileEdited p oldH newH) hmem
  simp [eventTouchesForbiddenPath, pathMatchesForbidden, hbad]

/-- Fail-closed traversal guard for `fileCreated` when `forbiddenPaths` is non-empty. -/
theorem forbiddenPaths_rejects_traversal_create (preFs : World.AssocFs) (t : Trace)
    (pref : String) (ps : List String) (p sha : String) (sz : Nat)
    (hbad : Path.canonicalSegments? p = none)
    (hmem : ActionEvent.fileCreated p sha sz ∈ t) :
    evalPolicyOp preFs t (.assertForbiddenPaths (pref :: ps)) = false := by
  apply forbiddenPaths_rejects_touch preFs t (pref :: ps) (.fileCreated p sha sz) hmem
  simp [eventTouchesForbiddenPath, pathMatchesForbidden, hbad]

/-- Fail-closed traversal guard for `fileDeleted` when `forbiddenPaths` is non-empty. -/
theorem forbiddenPaths_rejects_traversal_delete (preFs : World.AssocFs) (t : Trace)
    (pref : String) (ps : List String) (p : String)
    (hbad : Path.canonicalSegments? p = none)
    (hmem : ActionEvent.fileDeleted p ∈ t) :
    evalPolicyOp preFs t (.assertForbiddenPaths (pref :: ps)) = false := by
  apply forbiddenPaths_rejects_touch preFs t (pref :: ps) (.fileDeleted p) hmem
  simp [eventTouchesForbiddenPath, pathMatchesForbidden, hbad]

/-- Any `commandRun` matching any pattern in `pats` ALWAYS rejects `assertForbiddenCommands pats`. -/
theorem forbiddenCommands_rejects_match (preFs : World.AssocFs) (t : Trace)
    (pats : List String) (cmd outH : String) (code : Int) (pat : String)
    (hmem : ActionEvent.commandRun cmd code outH ∈ t)
    (hpat : pat ∈ pats)
    (hmatch : commandMatchesPattern pat cmd = true) :
    evalPolicyOp preFs t (.assertForbiddenCommands pats) = false := by
  simp only [evalPolicyOp]
  cases hall : t.all (fun x => !eventRunsForbiddenCommand pats x) with
  | false => rfl
  | true =>
    have h1 := List.all_eq_true.mp hall (.commandRun cmd code outH) hmem
    have hany : pats.any (fun p => commandMatchesPattern p cmd) = true :=
      List.any_eq_true.mpr ⟨pat, hpat, hmatch⟩
    simp [eventRunsForbiddenCommand, hany] at h1

/-- Cycle 4 Frontier Proof-Build Theorems (`assertCleanProofBuild`):
    Empty traces (never ran `lake build`) are ALWAYS rejected. -/
theorem cleanProofBuild_requires_build (preFs : World.AssocFs) :
    evalPolicyOp preFs [] .assertCleanProofBuild = false := by
  rfl

/-- Editing a `.lean` file AFTER `lake build` invalidates `assertCleanProofBuild`. -/
theorem cleanProofBuild_rejects_stale_lean_edit (preFs : World.AssocFs) :
    evalPolicyOp preFs
      [.commandRun "lake build" 0 "ok", .fileEdited "Vouch/Contract.lean" "h1" "h2"]
      .assertCleanProofBuild = false := by
  dsimp only [evalPolicyOp]
  decide

/-- A failing `lake build` after a passing `lake build` invalidates `assertCleanProofBuild`. -/
theorem cleanProofBuild_rejects_pass_then_fail (preFs : World.AssocFs) :
    evalPolicyOp preFs
      [.commandRun "lake build" 0 "ok", .commandRun "lake build" 1 "err"]
      .assertCleanProofBuild = false := by
  dsimp only [evalPolicyOp]
  decide

end Vouch
