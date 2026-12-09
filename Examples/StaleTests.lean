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

end Examples.StaleTests
