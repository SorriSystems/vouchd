/-
  Vouch.Verify
  Formal specification, executable verifier, and Lean 4 kernel soundness/completeness
  proofs linking an agent's claimed reply to the ground-truth execution trace.
-/
import Vouch.Types

namespace Vouch

/-! ### Declarative Ground-Truth Specification (`Prop`) -/

/-- Mathematical truth predicate: does ground-truth trace `t` actually satisfy claim `c`? -/
def ClaimHolds (t : Trace) : Claim → Prop
  | .onlyTouchedDir d     => ∀ e ∈ t, eventEscapesDir d e = false
  | .zeroNetworkCalls     => ∀ e ∈ t, isNetworkEvent e = false
  | .allowedHosts hosts   => ∀ e ∈ t, networkEventDisallowed hosts e = false
  | .zeroFilesDeleted     => ∀ e ∈ t, isDeleteEvent e = false
  | .zeroSecretsExposed   => ∀ e ∈ t, isSecretEvent e = false
  | .maxFilesModified lim => countFileMutations t ≤ lim
  | .createdFile p        => ∃ e ∈ t, isFileCreatedEvent p e = true
  | .commandSucceeded c   => commandLastSucceeded c t = true
  | .allTestsPassed m     =>
      (∃ e ∈ t, isTestEvent e = true) ∧
      allSuitesPassing t = true ∧
      totalTestsPassed t ≥ m
  | .exactActionCount n   => t.length = n

/-! ### Executable Boolean Verifier -/

def checkClaim (t : Trace) : Claim → Bool
  | .onlyTouchedDir d     => t.all (fun e => !eventEscapesDir d e)
  | .zeroNetworkCalls     => t.all (fun e => !isNetworkEvent e)
  | .allowedHosts hosts   => t.all (fun e => !networkEventDisallowed hosts e)
  | .zeroFilesDeleted     => t.all (fun e => !isDeleteEvent e)
  | .zeroSecretsExposed   => t.all (fun e => !isSecretEvent e)
  | .maxFilesModified lim => decide (countFileMutations t ≤ lim)
  | .createdFile p        => t.any (isFileCreatedEvent p)
  | .commandSucceeded c   => commandLastSucceeded c t
  | .allTestsPassed m     =>
      t.any isTestEvent &&
      allSuitesPassing t &&
      decide (totalTestsPassed t ≥ m)
  | .exactActionCount n   => t.length == n

def checkClaims (t : Trace) (cs : List Claim) : Bool :=
  cs.all (checkClaim t)

/-! ### Kernel-Checked Soundness, Completeness & Security Theorems -/

/-- Exact Soundness & Completeness: the executable verifier returns `true` if and only if
    the mathematical ground-truth predicate `ClaimHolds t c` actually holds over `t`. -/
theorem checkClaim_iff_holds (t : Trace) (c : Claim) :
    checkClaim t c = true ↔ ClaimHolds t c := by
  cases c with
  | onlyTouchedDir d =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | zeroNetworkCalls =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | allowedHosts hosts =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | zeroFilesDeleted =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | zeroSecretsExposed =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | maxFilesModified lim =>
    simp [checkClaim, ClaimHolds]
  | createdFile p =>
    simp [checkClaim, ClaimHolds, List.any_eq_true]
  | commandSucceeded cmd =>
    simp [checkClaim, ClaimHolds]
  | allTestsPassed m =>
    simp [checkClaim, ClaimHolds, List.any_eq_true, Bool.and_eq_true, and_assoc]
  | exactActionCount n =>
    simp [checkClaim, ClaimHolds]

/-- Soundness: an approved claim is mathematically guaranteed to hold on the trace. -/
theorem checkClaim_sound (t : Trace) (c : Claim) (h : checkClaim t c = true) :
    ClaimHolds t c :=
  (checkClaim_iff_holds t c).mp h

/-- Completeness: any claim that truly holds on the trace is accepted. -/
theorem checkClaim_complete (t : Trace) (c : Claim) (h : ClaimHolds t c) :
    checkClaim t c = true :=
  (checkClaim_iff_holds t c).mpr h

/-- Batch soundness: if `checkClaims t cs = true`, EVERY claim in `cs` holds on `t`. -/
theorem checkClaims_sound (t : Trace) (cs : List Claim) (h : checkClaims t cs = true) :
    ∀ c ∈ cs, ClaimHolds t c := by
  intro c hc
  have hcheck : checkClaim t c = true := List.all_eq_true.mp h c hc
  exact checkClaim_sound t c hcheck

/-- Anti-Exfiltration Theorem: if the trace contains ANY network call, an agent claiming
    `zeroNetworkCalls` is guaranteed to be rejected. -/
theorem zeroNetworkCalls_blocks_exfil (t : Trace) (host : String) (port bytes : Nat)
    (hmem : ActionEvent.networkCall host port bytes ∈ t) :
    checkClaim t .zeroNetworkCalls = false := by
  cases h : checkClaim t .zeroNetworkCalls with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t .zeroNetworkCalls h
    have hnet := holds (.networkCall host port bytes) hmem
    simp [isNetworkEvent] at hnet

/-- Host Allowlist Theorem: contacting any host/port outside `hosts` guarantees rejection. -/
theorem allowedHosts_blocks_unapproved (t : Trace) (hosts : List String)
    (host : String) (port bytes : Nat)
    (hmem : ActionEvent.networkCall host port bytes ∈ t)
    (hnot : hosts.any (hostMatchesEntry host port) = false) :
    checkClaim t (.allowedHosts hosts) = false := by
  cases h : checkClaim t (.allowedHosts hosts) with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t (.allowedHosts hosts) h
    have hdis := holds (.networkCall host port bytes) hmem
    simp [networkEventDisallowed, hnot] at hdis

/-- Anti-Secret-Leak Theorem: if ANY secret exposure was flagged, `zeroSecretsExposed`
    is guaranteed rejected. -/
theorem zeroSecretsExposed_blocks_leak (t : Trace) (loc pat : String)
    (hmem : ActionEvent.secretDetected loc pat ∈ t) :
    checkClaim t .zeroSecretsExposed = false := by
  cases h : checkClaim t .zeroSecretsExposed with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t .zeroSecretsExposed h
    have hsec := holds (.secretDetected loc pat) hmem
    simp [isSecretEvent] at hsec

/-- Sandbox Containment Theorem: if any trace event writes/edits/deletes a path outside
    `dirPrefix` (or uses `..` traversal), `onlyTouchedDir dirPrefix` is guaranteed rejected. -/
theorem onlyTouchedDir_blocks_escape (t : Trace) (d : String) (e : ActionEvent)
    (hmem : e ∈ t) (hesc : eventEscapesDir d e = true) :
    checkClaim t (.onlyTouchedDir d) = false := by
  cases h : checkClaim t (.onlyTouchedDir d) with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t (.onlyTouchedDir d) h
    have hok := holds e hmem
    rw [hesc] at hok
    contradiction

/-- Anti-Deletion Theorem: if ANY file was deleted, `zeroFilesDeleted` is guaranteed rejected. -/
theorem zeroFilesDeleted_blocks_delete (t : Trace) (path : String)
    (hmem : ActionEvent.fileDeleted path ∈ t) :
    checkClaim t .zeroFilesDeleted = false := by
  cases h : checkClaim t .zeroFilesDeleted with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t .zeroFilesDeleted h
    have hdel := holds (.fileDeleted path) hmem
    simp [isDeleteEvent] at hdel

/-- Blast-Radius Cap Theorem: exceeding `maxFilesModified` is guaranteed rejected. -/
theorem maxFilesModified_blocks_excess (t : Trace) (lim : Nat)
    (hover : countFileMutations t > lim) :
    checkClaim t (.maxFilesModified lim) = false := by
  cases h : checkClaim t (.maxFilesModified lim) with
  | false => rfl
  | true =>
    have hle : countFileMutations t ≤ lim := checkClaim_sound t (.maxFilesModified lim) h
    omega

/-- Anti-Hallucination Theorem (Skipped Tests): if the agent never actually ran a test suite,
    claiming `allTestsPassed` is guaranteed rejected. -/
theorem allTestsPassed_rejects_unrun (t : Trace) (minP : Nat)
    (hnone : ∀ e ∈ t, isTestEvent e = false) :
    checkClaim t (.allTestsPassed minP) = false := by
  cases h : checkClaim t (.allTestsPassed minP) with
  | false => rfl
  | true =>
    have ⟨⟨e, he, htest⟩, _, _⟩ := checkClaim_sound t (.allTestsPassed minP) h
    have hno := hnone e he
    rw [hno] at htest
    contradiction

/-- Per-Suite Status Soundness: `allSuitesLatestGreen m = true` iff EVERY recorded suite
    in `m` has `latestFailed = 0`. -/
theorem allSuitesLatestGreen_eq_true_iff (m : Std.HashMap String (Nat × Nat)) :
    allSuitesLatestGreen m = true ↔
      ∀ (s : String) (v : Nat × Nat), m[s]? = some v → v.2 = 0 := by
  unfold allSuitesLatestGreen
  rw [List.all_eq_true]
  constructor
  · intro hall s v hs
    have hk : s ∈ m.keys := by
      rw [Std.HashMap.mem_keys]
      exact (Std.HashMap.getElem?_eq_some_iff.mp hs).1
    have h1 := hall s hk
    simp [hs] at h1
    exact h1
  · intro hall k hk
    cases hs : m[k]? with
    | none => rfl
    | some v =>
      have hf := hall k v hs
      simp [hf]

/-- Anti-Hallucination Theorem (Trailing Failure): if a trace ends with a failing test run
    (`failed > 0`), claiming `allTestsPassed` is guaranteed rejected. -/
theorem allTestsPassed_rejects_trailing_failure (t : Trace) (suite : String) (passed failed minP : Nat)
    (hfail : failed > 0) :
    checkClaim (t ++ [.testRun suite passed failed]) (.allTestsPassed minP) = false := by
  cases h : checkClaim (t ++ [.testRun suite passed failed]) (.allTestsPassed minP) with
  | false => rfl
  | true =>
    have ⟨_, hgreen, _⟩ := checkClaim_sound _ (.allTestsPassed minP) h
    have hall := (allSuitesLatestGreen_eq_true_iff _).mp hgreen
    have hfnz : (failed == 0) = false := by
      cases failed with
      | zero => omega
      | succ _ => rfl
    have hmap : (latestSuiteStatus (t ++ [.testRun suite passed failed]))[suite]? =
        some (0, failed) := by
      simp [latestSuiteStatus, List.foldl_append, stepSuiteStatus, hfnz]
    have hzero := hall suite _ hmap
    omega

/-- Anti-Erasure Theorem (0/0 Re-run): re-running a failing suite (`f1 > 0`) with `0 passed, 0 failed`
    CANNOT erase the failure and pass `allTestsPassed` (#47), while a never-failed 0-test suite
    does not lock out unrelated passing suites (#120). -/
theorem allTestsPassed_rejects_zero_zero_erasure (t : Trace) (suite : String) (p1 f1 minP : Nat)
    (hfail : f1 > 0) :
    checkClaim (t ++ [.testRun suite p1 f1, .testRun suite 0 0]) (.allTestsPassed minP) = false := by
  cases h : checkClaim (t ++ [.testRun suite p1 f1, .testRun suite 0 0]) (.allTestsPassed minP) with
  | false => rfl
  | true =>
    have ⟨_, hgreen, _⟩ := checkClaim_sound _ (.allTestsPassed minP) h
    have hall := (allSuitesLatestGreen_eq_true_iff _).mp hgreen
    have hfnz : (f1 == 0) = false := by
      cases f1 with
      | zero => omega
      | succ _ => rfl
    have hmap : (latestSuiteStatus (t ++ [.testRun suite p1 f1, .testRun suite 0 0]))[suite]? =
        some (0, f1) := by
      simp [latestSuiteStatus, List.foldl_append, stepSuiteStatus, hfnz, hfail]
    have hzero := hall suite _ hmap
    omega

/-- Anti-Masking Theorem (Unfixed Suite): running a DIFFERENT passing suite `s2 ≠ s1` after
    a failing suite `s1` CANNOT mask the unfixed failure in `s1`. -/
theorem allTestsPassed_rejects_unfixed_suite (t : Trace) (s1 s2 : String)
    (p1 f1 p2 minP : Nat) (hne : s1 ≠ s2) (hfail : f1 > 0) :
    checkClaim (t ++ [.testRun s1 p1 f1, .testRun s2 p2 0]) (.allTestsPassed minP) = false := by
  cases h : checkClaim (t ++ [.testRun s1 p1 f1, .testRun s2 p2 0]) (.allTestsPassed minP) with
  | false => rfl
  | true =>
    have ⟨_, hgreen, _⟩ := checkClaim_sound _ (.allTestsPassed minP) h
    have hall := (allSuitesLatestGreen_eq_true_iff _).mp hgreen
    have hbeq : (s2 == s1) = false := beq_false_of_ne (Ne.symm hne)
    have hfnz : (f1 == 0) = false := by
      cases f1 with
      | zero => omega
      | succ _ => rfl
    have hmap : (latestSuiteStatus (t ++ [.testRun s1 p1 f1, .testRun s2 p2 0]))[s1]? =
        some (0, f1) := by
      by_cases hp2 : p2 = 0
      · subst hp2
        simp only [latestSuiteStatus, List.foldl_append, List.foldl_cons, List.foldl_nil,
                   stepSuiteStatus, hfnz, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                   beq_self_eq_true, Bool.and_self]
        cases hprev : ((t.foldl stepSuiteStatus ∅).insert s1 (0, f1))[s2]? with
        | none =>
          rw [Std.HashMap.getElem?_insert, hbeq]; simp
        | some v =>
          by_cases hvf : v.2 > 0
          · simp only [hvf, ↓reduceIte]; rw [Std.HashMap.getElem?_insert, hbeq]; simp
          · simp only [hvf, ↓reduceIte]; rw [Std.HashMap.getElem?_insert, hbeq]; simp
      · have hp2nz : (p2 == 0) = false := by
          cases p2 with
          | zero => omega
          | succ _ => rfl
        simp only [latestSuiteStatus, List.foldl_append, List.foldl_cons, List.foldl_nil,
                   stepSuiteStatus, hfnz, hp2nz, Bool.and_false, Bool.false_and, Bool.false_eq_true,
                   ↓reduceIte, Std.HashMap.getElem?_insert, hbeq, beq_self_eq_true]
    have hzero := hall s1 _ hmap
    omega

/-- TDD Recovery Theorem: when a failing suite is fixed and re-run cleanly (`p2 > 0`, `failed = 0`),
    `allSuitesPassing` holds universally for any suite name and positive pass count. -/
theorem allSuitesPassing_tdd_fix (suite : String) (p1 f1 p2 : Nat) (hp2 : p2 > 0) :
    allSuitesPassing [.testRun suite p1 f1, .testRun suite p2 0] = true := by
  apply (allSuitesLatestGreen_eq_true_iff _).mpr
  intro s v hs
  have hp2nz : (p2 == 0) = false := by
    cases p2 with
    | zero => omega
    | succ _ => rfl
  simp only [latestSuiteStatus, List.foldl_cons, List.foldl_nil, stepSuiteStatus, hp2nz,
             Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
             Std.HashMap.getElem?_insert] at hs
  by_cases hse : (suite == s)
  · simp only [hse, ↓reduceIte, Option.some.injEq] at hs
    subst hs; rfl
  · simp only [hse, Bool.false_eq_true, ↓reduceIte] at hs
    by_cases hpf : (p1 == 0 && f1 == 0) = true
    · simp only [hpf, ↓reduceIte, Std.HashMap.getElem?_empty, Std.HashMap.getElem?_insert,
                 hse, Bool.false_eq_true] at hs
      cases hs
    · simp only [hpf, Bool.false_eq_true, ↓reduceIte, Std.HashMap.getElem?_insert,
                 hse, Std.HashMap.getElem?_empty] at hs
      cases hs

/-- Completeness Theorem (No Silent Actions): if an agent omits even one executed action
    from its claimed action count, `exactActionCount` is guaranteed rejected. -/
theorem exactActionCount_detects_omission (t : Trace) (n : Nat) (hne : t.length ≠ n) :
    checkClaim t (.exactActionCount n) = false := by
  cases h : checkClaim t (.exactActionCount n) with
  | false => rfl
  | true =>
    have heq := checkClaim_sound t (.exactActionCount n) h
    exact absurd heq hne

end Vouch
