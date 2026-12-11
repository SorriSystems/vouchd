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
  decide

/-- A failing test run after an earlier passing run invalidates freshness. -/
theorem pass_then_fail_rejected :
    testsFreshAfterEdits passThenFailTrace = false := by
  decide

/-- Re-running passing tests strictly after the final edit satisfies `assertTestsFresh`. -/
theorem rerun_after_edit_proved :
    testsFreshAfterEdits freshTrace = true := by
  decide

/-- Genuine TDD workflow (red test -> fix edit -> green re-run) passes BOTH
    `assertTestsPassed` and `assertTestsFresh`. -/
def tddFixTrace : Trace :=
  [ .fileCreated "src/math.ts" "aaa111" 100
  , .testRun     "unit"        2 1
  , .fileEdited  "src/math.ts" "aaa111" "bbb222"
  , .testRun     "unit"        3 0 ]

theorem tdd_fix_fresh_proved :
    testsFreshAfterEdits tddFixTrace = true := by
  decide

theorem tdd_fix_allSuitesPassing_proved :
    allSuitesPassing tddFixTrace = true := by
  apply (allSuitesLatestGreen_eq_true_iff _).mpr
  intro s v hs
  simp only [tddFixTrace, latestSuiteStatus, List.foldl_cons, List.foldl_nil,
             stepSuiteStatus, Std.HashMap.getElem?_insert] at hs
  by_cases hse : ("unit" == s)
  · simp only [hse, ↓reduceIte, Option.some.injEq] at hs
    subst hs; rfl
  · simp [hse] at hs

/-- An unfixed failing suite `"auth"` CANNOT be masked by running a different passing suite `"math"`. -/
theorem unfixed_suite_cannot_be_masked :
    checkClaim [.testRun "auth" 2 1, .testRun "math" 10 0] (.allTestsPassed 1) = false :=
  allTestsPassed_rejects_unfixed_suite [] "auth" "math" 2 1 10 1 (by decide) (by omega)

end Examples.StaleTests
