/-
  Examples.StaleTests
  Kernel-checked temporal test freshness examples proving that editing code
  after tests pass (or running a failing test last) is rejected until tests
  re-run cleanly after the final file mutation.
-/
import Vouch

namespace Examples.StaleTests

open Vouch

def staleTrace : Trace :=
  [ .fileCreated "src/math.ts" "aaa111" 100
  , .testRun     "unit"        3 0
  , .fileEdited  "src/math.ts" "aaa111" "bbb222" ]

def passThenFailTrace : Trace :=
  [ .fileCreated "src/math.ts" "aaa111" 100
  , .testRun     "unit"        3 0
  , .testRun     "unit"        2 1 ]

def freshTrace : Trace :=
  [ .fileCreated "src/math.ts" "aaa111" 100
  , .testRun     "unit"        3 0
  , .fileEdited  "src/math.ts" "aaa111" "bbb222"
  , .testRun     "unit"        3 0 ]

/-- Modifying a file after tests pass invalidates temporal freshness. -/
theorem edit_after_test_rejected :
    testsFreshAfterEdits staleTrace = false := by
  unfold testsFreshAfterEdits
  have h1 : lastPassingTestIdx staleTrace = some 1 := rfl
  have h2 : lastFileMutationIdx staleTrace = some 2 := rfl
  have h3 : lastFailingTestIdx staleTrace = none := rfl
  rw [h1, h2, h3]
  simp

/-- A failing test run after an earlier passing run invalidates freshness. -/
theorem pass_then_fail_rejected :
    testsFreshAfterEdits passThenFailTrace = false := by
  unfold testsFreshAfterEdits
  have h1 : lastPassingTestIdx passThenFailTrace = some 1 := rfl
  have h2 : lastFileMutationIdx passThenFailTrace = some 0 := rfl
  have h3 : lastFailingTestIdx passThenFailTrace = some 2 := rfl
  rw [h1, h2, h3]
  simp

private theorem freshTrace_allSuitesPassing :
    allSuitesPassing freshTrace = true := by
  apply (allSuitesLatestGreen_eq_true_iff _).mpr
  intro s v hs
  simp only [freshTrace, latestSuiteStatus, List.foldl_cons, List.foldl_nil,
             stepSuiteStatus, Std.HashMap.getElem?_insert] at hs
  by_cases hse : ("unit" == s)
  · simp only [hse, ↓reduceIte, Option.some.injEq] at hs
    subst hs; exact ⟨by decide, rfl⟩
  · simp [hse] at hs

private theorem freshTrace_allSuitesAfterMut :
    allSuitesAfterIdx (latestSuiteIdx freshTrace) 2 = true := by
  apply (allSuitesAfterIdx_eq_true_iff _ _).mpr
  intro s idx hs
  simp only [freshTrace, latestSuiteIdx, latestSuiteIdxAux, stepSuiteLastIdx,
             Std.HashMap.getElem?_insert] at hs
  by_cases hse : ("unit" == s)
  · simp only [hse, ↓reduceIte, Option.some.injEq] at hs
    omega
  · simp [hse] at hs

/-- Re-running passing tests strictly after the final edit satisfies `assertTestsFresh`. -/
theorem rerun_after_edit_proved :
    testsFreshAfterEdits freshTrace = true := by
  unfold testsFreshAfterEdits
  have h1 : lastPassingTestIdx freshTrace = some 3 := rfl
  have h2 : lastFileMutationIdx freshTrace = some 2 := rfl
  have h3 : lastFailingTestIdx freshTrace = none := rfl
  rw [h1, h2, h3]
  dsimp only
  rw [freshTrace_allSuitesPassing, freshTrace_allSuitesAfterMut]
  rfl

/-- Genuine TDD workflow (red test -> fix edit -> green re-run) passes BOTH
    `assertTestsPassed` and `assertTestsFresh`. -/
def tddFixTrace : Trace :=
  [ .fileCreated "src/math.ts" "aaa111" 100
  , .testRun     "unit"        2 1
  , .fileEdited  "src/math.ts" "aaa111" "bbb222"
  , .testRun     "unit"        3 0 ]

theorem tdd_fix_allSuitesPassing_proved :
    allSuitesPassing tddFixTrace = true := by
  apply (allSuitesLatestGreen_eq_true_iff _).mpr
  intro s v hs
  simp only [tddFixTrace, latestSuiteStatus, List.foldl_cons, List.foldl_nil,
             stepSuiteStatus, Std.HashMap.getElem?_insert] at hs
  by_cases hse : ("unit" == s)
  · simp only [hse, ↓reduceIte, Option.some.injEq] at hs
    subst hs; exact ⟨by decide, rfl⟩
  · simp [hse] at hs

private theorem tddFixTrace_allSuitesAfterMut :
    allSuitesAfterIdx (latestSuiteIdx tddFixTrace) 2 = true := by
  apply (allSuitesAfterIdx_eq_true_iff _ _).mpr
  intro s idx hs
  simp only [tddFixTrace, latestSuiteIdx, latestSuiteIdxAux, stepSuiteLastIdx,
             Std.HashMap.getElem?_insert] at hs
  by_cases hse : ("unit" == s)
  · simp only [hse, ↓reduceIte, Option.some.injEq] at hs
    omega
  · simp [hse] at hs

theorem tdd_fix_fresh_proved :
    testsFreshAfterEdits tddFixTrace = true := by
  unfold testsFreshAfterEdits
  have h1 : lastPassingTestIdx tddFixTrace = some 3 := rfl
  have h2 : lastFileMutationIdx tddFixTrace = some 2 := rfl
  have h3 : lastFailingTestIdx tddFixTrace = some 1 := rfl
  rw [h1, h2, h3]
  dsimp only
  rw [tdd_fix_allSuitesPassing_proved, tddFixTrace_allSuitesAfterMut]
  rfl

/-- An unfixed failing suite `"auth"` CANNOT be masked by running a different passing suite `"math"`. -/
theorem unfixed_suite_cannot_be_masked :
    checkClaim [.testRun "auth" 2 1, .testRun "math" 10 0] (.allTestsPassed 1) = false :=
  allTestsPassed_rejects_unfixed_suite [] "auth" "math" 2 1 10 1 (by decide) (by omega)

/-- Disprove-Hardening Regression 1:
    An unfixed failing suite `"integration"` CANNOT be masked in `testsFreshAfterEdits`
    by running an unrelated green `"unit"` suite afterward! -/
def maskedFailFreshTrace : Trace :=
  [ .fileEdited "src/auth.ts" "aaa" "bbb"
  , .testRun    "integration" 0 5
  , .testRun    "unit"        1 0 ]

theorem testsFresh_rejects_unfixed_other_suite :
    testsFreshAfterEdits maskedFailFreshTrace = false := by
  cases h : testsFreshAfterEdits maskedFailFreshTrace with
  | false => rfl
  | true =>
    have hall := testsFreshAfterEdits_implies_allSuitesPassing maskedFailFreshTrace h
    have hlookup : (latestSuiteStatus maskedFailFreshTrace)["integration"]? = some (0, 5) := by
      simp only [maskedFailFreshTrace, latestSuiteStatus, List.foldl_cons, List.foldl_nil,
                 stepSuiteStatus]
      rw [Std.HashMap.getElem?_insert]
      have hne : ("unit" == "integration") = false := by decide
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Std.HashMap.getElem?_insert]
      simp
    have ⟨_, hzero⟩ := (allSuitesLatestGreen_eq_true_iff _).mp hall "integration" (0, 5) hlookup
    cases hzero

/-- Disprove-Hardening Regression 2:
    A pre-edit passing suite `"integration"` CANNOT stay un-retested after a breaking edit
    just because a tiny `"unit"` suite ran after the edit! -/
def stalePreEditSuiteTrace : Trace :=
  [ .testRun    "integration" 10 0
  , .fileEdited "src/auth.ts" "aaa" "bbb"
  , .testRun    "unit"        1 0 ]

theorem testsFresh_rejects_stale_preedit_suite :
    testsFreshAfterEdits stalePreEditSuiteTrace = false := by
  cases h : testsFreshAfterEdits stalePreEditSuiteTrace with
  | false => rfl
  | true =>
    have hmut : lastFileMutationIdx stalePreEditSuiteTrace = some 1 := rfl
    have hafter := testsFreshAfterEdits_implies_allSuitesAfterMut stalePreEditSuiteTrace 1 h hmut
    have hlookup : (latestSuiteIdx stalePreEditSuiteTrace)["integration"]? = some 0 := by
      simp only [stalePreEditSuiteTrace, latestSuiteIdx, latestSuiteIdxAux, stepSuiteLastIdx]
      rw [Std.HashMap.getElem?_insert]
      have hne : ("unit" == "integration") = false := by decide
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Std.HashMap.getElem?_insert]
      simp
    have hgt := hafter "integration" 0 hlookup
    omega

/-- Wave 1 Bug Bounty Regression (#47): re-running a failing suite with `0 passed, 0 failed`
    CANNOT erase its failure and pass `allTestsPassed`. -/
theorem zero_zero_rerun_cannot_erase_failure :
    checkClaim [.testRun "unit" 0 1, .testRun "unit" 0 0, .testRun "other" 5 0] (.allTestsPassed 1) = false := by
  cases h : checkClaim [.testRun "unit" 0 1, .testRun "unit" 0 0, .testRun "other" 5 0] (.allTestsPassed 1) with
  | false => rfl
  | true =>
    have ⟨_, hgreen, _⟩ := checkClaim_sound _ (.allTestsPassed 1) h
    have hall := (allSuitesLatestGreen_eq_true_iff _).mp hgreen
    have hlookup : (latestSuiteStatus [.testRun "unit" 0 1, .testRun "unit" 0 0, .testRun "other" 5 0])["unit"]? = some (0, 0) := by
      simp only [latestSuiteStatus, List.foldl_cons, List.foldl_nil, stepSuiteStatus]
      rw [Std.HashMap.getElem?_insert]
      have hne : ("other" == "unit") = false := by decide
      rw [hne]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Std.HashMap.getElem?_insert]
      simp
    have ⟨hpos, _⟩ := hall "unit" (0, 0) hlookup
    omega

end Examples.StaleTests
