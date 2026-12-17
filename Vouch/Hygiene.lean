/-
  Vouch.Hygiene
  Build-time Lean 4 `MetaM` Statement-Hygiene, Axiom, Totality, Extern/ImplementedBy,
  Boilerplate-Filtering, and Exact-Index Proof-Structure Linkage Auditor.

  Enforces at compile time:
    1. Honest theorem count: excludes Lean auto-generated structural boilerplate only.
    2. Strict standard axioms ONLY (`[propext, Classical.choice, Quot.sound]`) across
       EVERY theorem AND EVERY definition under `Vouch.`.
    3. Zero custom axioms (`.axiomInfo`) and zero opaque/`partial` definitions (`.opaqueInfo`
       and non-total `.defnInfo`) under `Vouch.`.
    4. Zero `@[implemented_by]` or `@[extern]` overrides under `Vouch.`.
    5. Zero unused or unconstrained existential binders (`∃ x, ...`).
    6. Exact field-index proof linkage (`getStructureInfo?` + `getProjIdx?`) across ALL 9
       fields of `ReportMetrics` and ALL 9 proof fields of `ProvedEnglishReport`.
-/
import Lean

namespace Vouch.Hygiene

open Lean Meta

private def hasNumericSuffix (s pref : String) : Bool :=
  match s.splitOn pref with
  | [_, tail] => !tail.isEmpty && tail.toList.all (fun c => '0' ≤ c && c ≤ '9')
  | _ => false

private def isBoilerplateThm (userName : Name) : Bool :=
  let s := userName.toString
  s.endsWith ".noConfusion" ||
  s.endsWith ".noConfusionType" ||
  s.endsWith ".inj" ||
  s.endsWith ".injEq" ||
  s.endsWith ".sizeOf_spec" ||
  s.endsWith ".ctorIdx" ||
  s.endsWith ".ofNat_ctorIdx" ||
  s.endsWith ".eq_def" ||
  s.endsWith ".induct" ||
  s.endsWith ".induct_unfolding" ||
  s.endsWith ".fun_cases" ||
  hasNumericSuffix s ".eq_" ||
  hasNumericSuffix s ".match_" ||
  hasNumericSuffix s ".congr_eq_" ||
  (s.splitOn "._").length > 1

private def containsFVar (fv : FVarId) (e : Expr) : Bool :=
  (e.find? (fun sub => match sub with | .fvar id => id == fv | _ => false)).isSome

private partial def hasBindingConstraint (fv : FVarId) (e : Expr) : Bool :=
  match e with
  | .app (.app (.const ``And _) p) q =>
    hasBindingConstraint fv p || hasBindingConstraint fv q
  | .app (.app (.const ``Or _) p) q =>
    hasBindingConstraint fv p && hasBindingConstraint fv q
  | .app (.app (.app (.const ``Eq _) _) lhs) rhs =>
    (containsFVar fv lhs && !containsFVar fv rhs) ||
    (containsFVar fv rhs && !containsFVar fv lhs)
  | .forallE _ _ body _ => hasBindingConstraint fv body
  | .letE _ _ val body _ => hasBindingConstraint fv (body.instantiate1 val)
  | .app (.app (.const ``Exists _) _) (.lam _ _ body _) => hasBindingConstraint fv body
  | .mdata _ body => hasBindingConstraint fv body
  | _ =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConst && args.size ≥ 2 then
      args.any (containsFVar fv) && args.any (fun a => !containsFVar fv a)
    else
      false

private partial def scanExpr (thmName : Name) (e : Expr) : MetaM (Array String) := do
  match e with
  | .mdata _ body => scanExpr thmName body
  | .letE _ _ val body _ => scanExpr thmName (body.instantiate1 val)
  | .forallE n dom body bi =>
    withLocalDecl n bi dom fun fvar =>
      scanExpr thmName (body.instantiate1 fvar)
  | .app (.app (.const ``And _) p) q =>
    return (← scanExpr thmName p) ++ (← scanExpr thmName q)
  | .app (.app (.const ``Or _) p) q =>
    return (← scanExpr thmName p) ++ (← scanExpr thmName q)
  | .app (.app (.const ``Exists _) _) (.lam n dom body bi) =>
    withLocalDecl n bi dom fun fvar => do
      let instBody := body.instantiate1 fvar
      let fv := fvar.fvarId!
      let mut warns : Array String := #[]
      if !containsFVar fv instBody then
        warns := warns.push s!"{thmName}: UNUSED existential binder `{n}`"
      else if !hasBindingConstraint fv instBody then
        warns := warns.push s!"{thmName}: UNCONSTRAINED existential binder `{n}`"
      let sub ← scanExpr thmName instBody
      return warns ++ sub
  | _ => return #[]

/-- Exact projection-index field matcher (fixes Audit CRIT-2 wildcard `.proj` blind spot):
    matches ONLY `.const (structName ++ fieldName)` OR `.proj structName expectedIdx _`. -/
private def mentionsFieldExact (structName fieldName : Name) (expectedIdx : Nat) (e : Expr) : Bool :=
  let targetConst := structName ++ fieldName
  (e.find? (fun sub => match sub with
    | .const c _     => c == targetConst
    | .proj s idx _  => s == structName && idx == expectedIdx
    | _              => false)).isSome

/-- Verify that every required field of `structName` exists in `StructureInfo` and is
    explicitly constrained by exact projection index in at least one theorem in `thmNames`. -/
def auditStructLinkage (structName : Name) (requiredFields : List Name) (thmNames : List Name) :
    MetaM Unit := do
  let env ← getEnv
  let some sinfo := Lean.getStructureInfo? env structName
    | throwError s!"[Hygiene] `{structName}` is not a registered structure"
  let mut types : List Expr := []
  for tn in thmNames do
    match env.find? tn with
    | some (.thmInfo val) => types := val.type :: types
    | _ => throwError s!"[Hygiene] Missing soundness theorem `{tn}`"
  let mut missing : List Name := []
  for f in requiredFields do
    let some idx := sinfo.fieldNames.idxOf? f
      | throwError s!"[Hygiene] Field `{f}` does not exist on structure `{structName}`"
    if !types.any (mentionsFieldExact structName f idx) then
      missing := f :: missing
  if !missing.isEmpty then
    throwError s!"[Hygiene] Unlinked proof fields on `{structName}`: {missing}"

/-- Audit all declarations under `Vouch.` (excluding `Vouch.Hygiene.*`), enforcing:
    - Honest hand-authored theorem count
    - Strict `[propext, Classical.choice, Quot.sound]` axioms across ALL theorems AND definitions
    - Zero `.axiomInfo`, zero `.opaqueInfo` (catches `partial def` in Lean 4.36!), zero unsafe/partial defs
    - Zero `@[implemented_by]` and zero `@[extern]` overrides
    - Zero unconstrained existential binders
    - Exact-index proof-field linkage on `ReportMetrics` (9/9) and `ProvedEnglishReport` (9/9). -/
def auditVouch : MetaM Unit := do
  let env ← getEnv
  let allowed : Std.HashSet Name := Std.HashSet.ofList [`propext, `Classical.choice, `Quot.sound]
  let mut genuineThms : Nat := 0
  let mut boilerplateThms : Nat := 0
  let mut issues : Array String := #[]

  for (n, info) in env.constants.fold (init := #[]) (fun acc n info => acc.push (n, info)) do
    let userName := (Lean.privateToUserName? n).getD n
    let s := userName.toString
    if s.startsWith "Vouch." && !s.startsWith "Vouch.Hygiene." then
      if (Lean.Compiler.getImplementedBy? env n).isSome && !s.endsWith ".ctorIdx" then
        issues := issues.push s!"{userName}: DISALLOWED @[implemented_by] override"
      if Lean.isExtern env n then
        issues := issues.push s!"{userName}: DISALLOWED @[extern] override"
      match info with
      | .thmInfo val =>
        let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
        if !extra.isEmpty then
          issues := issues.push s!"{userName}: DISALLOWED AXIOMS {extra}"
        if isBoilerplateThm userName then
          boilerplateThms := boilerplateThms + 1
        else
          genuineThms := genuineThms + 1
          let w ← scanExpr userName val.type
          issues := issues ++ w
      | .defnInfo val =>
        let isUnsafeRecStub := s.endsWith "._unsafe_rec"
        let isImplStub := s.endsWith "._impl"
        if !isUnsafeRecStub && !isImplStub then
          let extra := (← collectAxioms n).toList.filter (!allowed.contains ·)
          if !extra.isEmpty then
            issues := issues.push s!"{userName}: DISALLOWED AXIOMS in def {extra}"
          if val.safety == .unsafe || val.safety == .partial then
            issues := issues.push s!"{userName}: DISALLOWED non-total def ({repr val.safety})"
      | .opaqueInfo _ =>
        issues := issues.push s!"{userName}: DISALLOWED opaque/partial definition"
      | .axiomInfo _ =>
        issues := issues.push s!"{userName}: DISALLOWED custom axiom"
      | _ => pure ()

  auditStructLinkage `Vouch.ReportMetrics
    [`totalActions, `mutationCount, `deleteCount, `networkCount, `secretCount,
     `testRunCount, `testFailCount, `totalTestsPassed, `testsFresh]
    [`Vouch.narrative_metrics_sound]

  auditStructLinkage `Vouch.ProvedEnglishReport
    [`verdict, `chainChecked, `chainIntact, `diskChecked, `diskReconciled,
     `diskDiffs, `metrics, `clauses, `ledger]
    [`Vouch.narrative_verdict_sound, `Vouch.narrative_report_flags_sound,
     `Vouch.narrative_metrics_sound, `Vouch.narrative_ledger_complete,
     `Vouch.narrative_ledger_injective]

  if !issues.isEmpty then
    throwError ("Vouch Hygiene Audit FAILED:\n" ++ String.intercalate "\n" issues.toList)

  IO.println s!"[Hygiene Audit PASSED] {genuineThms} genuine hand-authored theorems ({boilerplateThms} auto-generated filtered), 0 opaque/partial/unsafe defs, 0 custom axioms, 0 extern/implemented_by overrides, 0 unconstrained existentials, exact-index proof linkage (9/9 metrics + 9/9 report fields), strictly [propext, Classical.choice, Quot.sound]."

end Vouch.Hygiene
