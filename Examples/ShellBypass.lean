/-
  Examples.ShellBypass
  Kernel-checked demonstration of O(N) OS disk reconciliation catching unattested
  shell side-effects while honoring explicitly configured `ignoredPrefixes`.
-/
import Vouch

namespace Examples.ShellBypass

open Vouch

def attestedTrace : Trace :=
  [ .fileCreated "src/app.ts" "11223344" 128 ]

/-- Universally: for ANY OS post-snapshot containing an unattested `backdoor.js`,
    `reconcileWorld` is guaranteed to return a non-empty diff list. -/
theorem shell_bypass_caught_universally (post : World.AssocFs)
    (hbackdoor : post["backdoor.js"]? = some "cafebabe") :
    World.reconcileWorld World.emptyFs attestedTrace post ≠ [] := by
  apply World.shell_bypass_always_detected World.emptyFs attestedTrace post "backdoor.js"
  have hnorm : World.normKey "src/app.ts" = "src/app.ts" := by decide
  have hne : ("backdoor.js" == "src/app.ts") = false := by decide
  have hrun : World.runWorld (World.assocToMap World.emptyFs) attestedTrace "backdoor.js" = none := by
    simp [attestedTrace, World.runWorld, World.stepWorld, World.mapSet, World.assocToMap, World.emptyFs, hnorm, hne]
  rw [hrun, World.assocLookup, hbackdoor]
  intro h; cases h

/-- Configured build artifact directories (`dist/`) are recognized as ignored. -/
theorem ignored_build_dir_recognized :
    World.isIgnoredPath ["dist"] "dist/bundle.min.js" = true := by
  decide

/-- Unattested root files (`backdoor.js`) are never masked by `ignoredPrefixes := ["dist"]`. -/
theorem unignored_backdoor_not_masked :
    World.isIgnoredPath ["dist"] "backdoor.js" = false := by
  decide

end Examples.ShellBypass
