/-
  Vouch.ReplayCheck
  Independent External `.olean` Kernel Replay Checker (using Lean 4.37's
  `Lean.Kernel.Environment.replay` kernel replayer on the active toolchain).

  Loads every compiled `.olean` module in `Vouch` and `Examples` and replays ALL constants
  from scratch through a fresh empty Lean 4 kernel `Environment`, failing the build/CI
  if any `.olean` was corrupted, tampered, or failed independent kernel typechecking.
-/
import Lean

open Lean

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let targets : Array Name := #[`Vouch, `Examples]
  let env ← importModules (targets.map fun m => { module := m }) {}
  let constants : Std.HashMap Name ConstantInfo :=
    env.constants.map₁.fold (init := {}) fun acc n ci => acc.insert n ci
  let emptyKernelEnv := (← mkEmptyEnvironment).toKernelEnv
  let _ ← Kernel.Environment.replay constants emptyKernelEnv
  IO.println s!"[Kernel Replay Gate PASSED] Independently replayed {constants.size} compiled .olean constants across {targets.toList} through a fresh Lean 4.37 kernel Environment."
  return 0
