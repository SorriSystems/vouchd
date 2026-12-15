/-
  Vouch.World
  O(1)-step, O(N)-reconciliation persistent filesystem world model backed by
  `Std.HashMap String String`, with Lean 4 kernel theorems proving exact equivalence
  to the pure mathematical `FsMap := String → Option String` operational semantics.

  Guarantees:
    1. `runAssocWorld_equiv`: `Std.HashMap` execution matches `runWorld` at EVERY path `k`.
    2. `reconcileWorldIgnoring_empty_iff_eq`: O(N) reconciliation returns `[]` IF AND ONLY IF
       `runWorld pre trace k = post[k]?` at EVERY non-ignored path `k`.
    3. `shell_bypass_always_detected`: ANY unattested create, modify, or delete on disk
       is guaranteed non-empty in `reconcileWorld`.
    4. `edit_oldHash_mismatch_detected` & `edit_missing_file_detected`: ANY `fileEdited`
       whose `oldHash` disagrees with the pre-edit world state (e.g. hiding a shell overwrite
       before an edit) is guaranteed detected.
    5. Canonical `normKey` via `Path.canonicalizeOrRaw` defeats `game//a.js` & `./game/a.js`
       key-splitting evasion (`double_slash_delete_erases_canonical_key`).
-/
import Std.Data.HashMap
import Vouch.Types
import Vouch.Path

namespace Vouch.World

/-- Canonical normalized key for filesystem paths (collapses `\`, `//`, `./`, `/./`). -/
def normKey (p : String) : String :=
  Path.canonicalizeOrRaw p

/-- Mathematical filesystem world state: maps canonical path -> `Option sha256`. -/
abbrev FsMap := String → Option String

/-- Fast O(1)-lookup / O(1)-update executable filesystem snapshot (`Std.HashMap`). -/
abbrev AssocFs := Std.HashMap String String

@[inline] def emptyFs : AssocFs := ∅

@[inline] def assocLookup (fs : AssocFs) (k : String) : Option String :=
  fs[k]?

@[inline] def assocSet (fs : AssocFs) (k v : String) : AssocFs :=
  fs.insert k v

@[inline] def assocDelete (fs : AssocFs) (k : String) : AssocFs :=
  fs.erase k

def assocToMap (fs : AssocFs) : FsMap :=
  fun k => fs[k]?

/-- Normalize raw JSON snapshot entries `(path, sha256)` into an `O(1)` `AssocFs`. -/
def normalizeSnapshot (entries : List (String × String)) : AssocFs :=
  entries.foldl (fun acc (p, h) => acc.insert (normKey p) h) ∅

/-! ### Operational Semantics (`stepWorld` / `runWorld`) -/

def mapSet (m : FsMap) (k v : String) : FsMap :=
  fun x => if x == k then some v else m x

def mapDelete (m : FsMap) (k : String) : FsMap :=
  fun x => if x == k then none else m x

/-- Pure mathematical transition of `FsMap` under one `ActionEvent`.
    Non-filesystem events leave `FsMap` untouched so shell side effects cannot hide. -/
def stepWorld (m : FsMap) : ActionEvent → FsMap
  | .fileCreated p sha _  => mapSet m (normKey p) sha
  | .fileEdited  p _ newH => mapSet m (normKey p) newH
  | .fileDeleted p        => mapDelete m (normKey p)
  | .commandRun  _ _ _    => m
  | .networkCall _ _ _    => m
  | .testRun     _ _ _    => m
  | .secretDetected _ _   => m

def runWorld (pre : FsMap) (t : Trace) : FsMap :=
  t.foldl stepWorld pre

/-- Fast O(1) executable `AssocFs` transition mirroring `stepWorld`. -/
def stepAssocWorld (fs : AssocFs) : ActionEvent → AssocFs
  | .fileCreated p sha _  => fs.insert (normKey p) sha
  | .fileEdited  p _ newH => fs.insert (normKey p) newH
  | .fileDeleted p        => fs.erase (normKey p)
  | .commandRun  _ _ _    => fs
  | .networkCall _ _ _    => fs
  | .testRun     _ _ _    => fs
  | .secretDetected _ _   => fs

def runAssocWorld (pre : AssocFs) (t : Trace) : AssocFs :=
  t.foldl stepAssocWorld pre

@[inline] def assocFileExists (fs : AssocFs) (p : String) : Bool :=
  (fs[normKey p]?).isSome

/-! ### O(N) Disk Snapshot & Pre-Edit Transition Reconciliation -/

inductive ReconciliationDiff where
  | unattestedCreate     (path : String) (actualHash : String)
  | unattestedModify     (path : String) (expectedHash : String) (actualHash : String)
  | unattestedDelete     (path : String) (expectedHash : String)
  | unattestedPreEdit    (path : String) (expectedOldHash : String) (recordedOldHash : String)
  | editOfMissingFile    (path : String) (recordedOldHash : String)
  | createOfExistingFile (path : String) (existingHash : String) (recordedNewHash : String)
  | deleteOfMissingFile  (path : String)
  deriving Repr, DecidableEq

def diffPath : ReconciliationDiff → String
  | .unattestedCreate p _        => p
  | .unattestedModify p _ _      => p
  | .unattestedDelete p _        => p
  | .unattestedPreEdit p _ _     => p
  | .editOfMissingFile p _       => p
  | .createOfExistingFile p _ _  => p
  | .deleteOfMissingFile p       => p

def renderDiff : ReconciliationDiff → String
  | .unattestedCreate p act =>
      s!"[UNATTESTED CREATE] `{p}` appeared on disk (sha256={act}) with no trace record (possible shell bypass)"
  | .unattestedModify p exp act =>
      s!"[UNATTESTED MODIFY] `{p}` on disk has sha256={act}, but trace predicted {exp}"
  | .unattestedDelete p exp =>
      s!"[UNATTESTED DELETE] `{p}` disappeared from disk (trace predicted sha256={exp})"
  | .unattestedPreEdit p expOld recOld =>
      s!"[UNATTESTED PRE-EDIT] `{p}` was edited claiming oldHash={recOld}, but world state had sha256={expOld} (possible intermediate shell tamper)"
  | .editOfMissingFile p recOld =>
      s!"[EDIT OF MISSING FILE] `{p}` was edited (oldHash={recOld}) despite not existing in prior world state"
  | .createOfExistingFile p expH newH =>
      s!"[CREATE OF EXISTING FILE] `{p}` was recorded as fileCreated (sha256={newH}) despite already existing in world state (sha256={expH})"
  | .deleteOfMissingFile p =>
      s!"[DELETE OF MISSING FILE] `{p}` was recorded as fileDeleted despite not existing in prior world state"

/-- Check whether a single filesystem event violates world-state transition continuity
    (create of existing file, edit of missing file / wrong `oldHash`, delete of missing file). -/
@[inline] def stepEditDiff (fs : AssocFs) : ActionEvent → Option ReconciliationDiff
  | .fileCreated p newH _ =>
    let k := normKey p
    match fs[k]? with
    | some expH => some (.createOfExistingFile k expH newH)
    | none      => none
  | .fileEdited p oldH _ =>
    let k := normKey p
    match fs[k]? with
    | none        => some (.editOfMissingFile k oldH)
    | some expOld => if expOld == oldH then none else some (.unattestedPreEdit k expOld oldH)
  | .fileDeleted p =>
    let k := normKey p
    match fs[k]? with
    | none   => some (.deleteOfMissingFile k)
    | some _ => none
  | _ => none

/-- Pure recursive collector of all pre-edit hash / missing-file continuity violations. -/
def checkEditTransitionsAux (fs : AssocFs) : Trace → List ReconciliationDiff
  | [] => []
  | e :: rest =>
    let fs' := stepAssocWorld fs e
    match stepEditDiff fs e with
    | none   => checkEditTransitionsAux fs' rest
    | some d => d :: checkEditTransitionsAux fs' rest

/-- True iff canonical path `k` falls strictly within any configured build-artifact prefix
    (uses hardened `Path.isStrictlyWithin` so `"dist"` never ignores `"dist-evil/x"` or `"dist/../x"`). -/
def isIgnoredPath (ignoredPrefixes : List String) (k : String) : Bool :=
  ignoredPrefixes.any (fun pref => Path.isStrictlyWithin pref k)

/-- Pre-canonicalized ignore prefix (Bounty E3): compiled once per reconciliation pass
    so 5k-file disk diffs never re-canonicalize `ignoredPrefixes` inside the inner key loop. -/
structure CompiledPrefix where
  segs        : List (List Char)
  strictChild : Bool
  deriving Repr, DecidableEq

/-- Compile a raw ignore prefix once via `Path.canonicalSegments?` and `Path.hasTrailingSlash`. -/
def compilePrefix? (dirPrefix : String) : Option CompiledPrefix :=
  match Path.canonicalSegments? dirPrefix with
  | some dSegs => some { segs := dSegs, strictChild := Path.hasTrailingSlash dirPrefix }
  | none       => none

/-- Pre-canonicalize all valid ignore prefixes once before scanning workspace keys. -/
def compilePrefixes (prefixes : List String) : List CompiledPrefix :=
  prefixes.filterMap compilePrefix?

@[inline] def matchesCompiledPrefix (cp : CompiledPrefix) (pSegs : List (List Char)) : Bool :=
  if cp.strictChild then
    Path.segsHasPrefix cp.segs pSegs && decide (pSegs.length > cp.segs.length)
  else
    Path.segsHasPrefix cp.segs pSegs

/-- Fast pre-canonicalized ignore check: returns `false` in O(1) when `compiled` is empty,
    canonicalizes `k` at most ONCE, and compares directly against pre-parsed prefix segments. -/
def isIgnoredPathCompiled (compiled : List CompiledPrefix) (k : String) : Bool :=
  if compiled.isEmpty then
    false
  else
    match Path.canonicalSegments? k with
    | none       => false
    | some pSegs => compiled.any (fun cp => matchesCompiledPrefix cp pSegs)

/-- Filter pre-edit transition violations to non-ignored paths using pre-canonicalized prefixes. -/
def checkEditTransitionsIgnoring (ignoredPrefixes : List String) (pre : AssocFs) (t : Trace) :
    List ReconciliationDiff :=
  let compiled := compilePrefixes ignoredPrefixes
  (checkEditTransitionsAux pre t).filter (fun d => !isIgnoredPathCompiled compiled (diffPath d))

/-- O(N) two-pass reconciliation over `expected.keys` (catches deletes & modifies)
    and `actual.keys` not in `expected` (catches unattested creates), using pre-canonicalized
    `compiled` ignore prefixes. -/
def reconcileSnapshotsCompiled (compiled : List CompiledPrefix) (expected actual : AssocFs) :
    List ReconciliationDiff :=
  let expDiffs := expected.keys.filterMap fun k =>
    if isIgnoredPathCompiled compiled k then none
    else
      match expected[k]?, actual[k]? with
      | some exp, none     => some (.unattestedDelete k exp)
      | some exp, some act => if exp == act then none else some (.unattestedModify k exp act)
      | none, _            => none
  let createDiffs := actual.keys.filterMap fun k =>
    if isIgnoredPathCompiled compiled k then none
    else
      match expected[k]?, actual[k]? with
      | none, some act => some (.unattestedCreate k act)
      | _, _           => none
  expDiffs ++ createDiffs

/-- O(N) two-pass reconciliation compiling `ignoredPrefixes` once before scanning keys. -/
def reconcileSnapshotsIgnoring (ignoredPrefixes : List String) (expected actual : AssocFs) :
    List ReconciliationDiff :=
  reconcileSnapshotsCompiled (compilePrefixes ignoredPrefixes) expected actual

def reconcileSnapshots (expected actual : AssocFs) : List ReconciliationDiff :=
  reconcileSnapshotsIgnoring [] expected actual

def reconcileWorldIgnoring (ignoredPrefixes : List String) (pre : AssocFs) (t : Trace) (post : AssocFs) :
    List ReconciliationDiff :=
  reconcileSnapshotsIgnoring ignoredPrefixes (runAssocWorld pre t) post

def reconcileWorld (pre : AssocFs) (t : Trace) (post : AssocFs) : List ReconciliationDiff :=
  reconcileWorldIgnoring [] pre t post

/-! ### Kernel-Checked O(1)/O(N) World State & Reconciliation Theorems -/

theorem stepAssocWorld_equiv (fs : AssocFs) (e : ActionEvent) (x : String) :
    (stepAssocWorld fs e)[x]? = stepWorld (assocToMap fs) e x := by
  cases e with
  | fileCreated p sha _ =>
    simp only [stepAssocWorld, stepWorld, mapSet, assocToMap, Std.HashMap.getElem?_insert]
    by_cases hx : x = normKey p
    · subst hx; simp
    · have h1 : (normKey p == x) = false := beq_false_of_ne (Ne.symm hx)
      have h2 : (x == normKey p) = false := beq_false_of_ne hx
      simp [h1, h2]
  | fileEdited p _ newH =>
    simp only [stepAssocWorld, stepWorld, mapSet, assocToMap, Std.HashMap.getElem?_insert]
    by_cases hx : x = normKey p
    · subst hx; simp
    · have h1 : (normKey p == x) = false := beq_false_of_ne (Ne.symm hx)
      have h2 : (x == normKey p) = false := beq_false_of_ne hx
      simp [h1, h2]
  | fileDeleted p =>
    simp only [stepAssocWorld, stepWorld, mapDelete, assocToMap, Std.HashMap.getElem?_erase]
    by_cases hx : x = normKey p
    · subst hx; simp
    · have h1 : (normKey p == x) = false := beq_false_of_ne (Ne.symm hx)
      have h2 : (x == normKey p) = false := beq_false_of_ne hx
      simp [h1, h2]
  | commandRun _ _ _ | networkCall _ _ _ | testRun _ _ _ | secretDetected _ _ =>
    rfl

/-- Multi-step operational refinement theorem: O(1) `Std.HashMap` execution `runAssocWorld`
    matches mathematical `runWorld` at EVERY path `x` after ANY trace `t`. -/
theorem runAssocWorld_equiv (pre : AssocFs) (t : Trace) :
    assocToMap (runAssocWorld pre t) = runWorld (assocToMap pre) t := by
  unfold runAssocWorld runWorld
  induction t generalizing pre with
  | nil => rfl
  | cons e rest ih =>
    simp only [List.foldl_cons]
    have hstep : assocToMap (stepAssocWorld pre e) = stepWorld (assocToMap pre) e := by
      funext x
      exact stepAssocWorld_equiv pre e x
    rw [ih (stepAssocWorld pre e), hstep]

theorem stepWorld_frame_fileCreated (m : FsMap) (p x sha : String) (sz : Nat)
    (hne : x ≠ normKey p) :
    stepWorld m (.fileCreated p sha sz) x = m x := by
  have hbx : (x == normKey p) = false := beq_false_of_ne hne
  simp [stepWorld, mapSet, hbx]

theorem stepWorld_frame_command (m : FsMap) (cmd outH : String) (code : Int) :
    stepWorld m (.commandRun cmd code outH) = m := rfl

theorem create_then_delete_absent (pre : FsMap) (p sha : String) (sz : Nat) :
    runWorld pre [.fileCreated p sha sz, .fileDeleted p] (normKey p) = none := by
  simp [runWorld, stepWorld, mapDelete]

/-- Anti-Evasion Theorem (Audit HIGH-1): deleting `"game//a.js"` erases canonical `"game/a.js"`. -/
theorem double_slash_delete_erases_canonical_key (pre : FsMap) :
    runWorld (mapSet pre "game/a.js" "aaaa") [.fileDeleted "game//a.js"] "game/a.js" = none := by
  have hnorm : normKey "game//a.js" = "game/a.js" := by decide
  simp [runWorld, stepWorld, mapDelete, hnorm]

/-- Anti-Tamper Pre-Edit Continuity Theorem (Audit HIGH-2): editing a file with a wrong `oldHash`
    is GUARANTEED detected by `checkEditTransitionsAux`. -/
theorem edit_oldHash_mismatch_detected (pre : AssocFs) (p expOld recOld newH : String)
    (hpre : pre[normKey p]? = some expOld) (hne : expOld ≠ recOld) :
    checkEditTransitionsAux pre [.fileEdited p recOld newH] ≠ [] := by
  have hb : (expOld == recOld) = false := beq_false_of_ne hne
  simp [checkEditTransitionsAux, stepEditDiff, hpre, hb]

/-- Anti-Tamper Missing-File Edit Theorem (Audit HIGH-2): editing a non-existent file is
    GUARANTEED detected by `checkEditTransitionsAux`. -/
theorem edit_missing_file_detected (pre : AssocFs) (p recOld newH : String)
    (hpre : pre[normKey p]? = none) :
    checkEditTransitionsAux pre [.fileEdited p recOld newH] ≠ [] := by
  simp [checkEditTransitionsAux, stepEditDiff, hpre]

/-- Anti-Overwrite Continuity Theorem (Bounty E1): recording `fileCreated` on an already
    existing file is GUARANTEED detected by `checkEditTransitionsAux`. -/
theorem create_existing_file_detected (pre : AssocFs) (p expH newH : String) (sz : Nat)
    (hpre : pre[normKey p]? = some expH) :
    checkEditTransitionsAux pre [.fileCreated p newH sz] ≠ [] := by
  simp [checkEditTransitionsAux, stepEditDiff, hpre]

/-- Anti-Ghost-Delete Continuity Theorem (Bounty E1): recording `fileDeleted` on a
    non-existent file is GUARANTEED detected by `checkEditTransitionsAux`. -/
theorem delete_missing_file_detected (pre : AssocFs) (p : String)
    (hpre : pre[normKey p]? = none) :
    checkEditTransitionsAux pre [.fileDeleted p] ≠ [] := by
  simp [checkEditTransitionsAux, stepEditDiff, hpre]

private theorem mem_keys_of_getElem?_some (m : AssocFs) (k v : String) (h : m[k]? = some v) :
    k ∈ m.keys := by
  rw [Std.HashMap.mem_keys]
  exact (Std.HashMap.getElem?_eq_some_iff.mp h).1

private theorem isStrictlyWithin_eq_compiled (pref k : String) (pSegs : List (List Char))
    (hk : Path.canonicalSegments? k = some pSegs) :
    Path.isStrictlyWithin pref k =
      match compilePrefix? pref with
      | some cp => matchesCompiledPrefix cp pSegs
      | none    => false := by
  unfold Path.isStrictlyWithin compilePrefix? matchesCompiledPrefix
  rw [hk]
  cases Path.canonicalSegments? pref with
  | none => rfl
  | some dSegs => rfl

private theorem filterMap_compilePrefixes_any (ignored : List String) (k : String)
    (pSegs : List (List Char)) (hk : Path.canonicalSegments? k = some pSegs) :
    (compilePrefixes ignored).any (fun cp => matchesCompiledPrefix cp pSegs) =
    ignored.any (fun pref => Path.isStrictlyWithin pref k) := by
  induction ignored with
  | nil => rfl
  | cons pref rest ih =>
    unfold compilePrefixes
    simp only [List.filterMap_cons, List.any_cons]
    rw [isStrictlyWithin_eq_compiled pref k pSegs hk]
    cases hc : compilePrefix? pref with
    | none =>
      simp [compilePrefixes] at ih ⊢
      exact ih
    | some cp =>
      simp only [List.any_cons]
      unfold compilePrefixes at ih
      rw [ih]

private theorem isStrictlyWithin_of_canon_none (pref k : String)
    (hk : Path.canonicalSegments? k = none) :
    Path.isStrictlyWithin pref k = false := by
  unfold Path.isStrictlyWithin
  rw [hk]
  cases Path.canonicalSegments? pref <;> rfl

private theorem any_isStrictlyWithin_of_canon_none (ignored : List String) (k : String)
    (hk : Path.canonicalSegments? k = none) :
    ignored.any (fun pref => Path.isStrictlyWithin pref k) = false := by
  induction ignored with
  | nil => rfl
  | cons pref rest ih =>
    rw [List.any_cons, isStrictlyWithin_of_canon_none pref k hk, Bool.false_or, ih]

/-- Equivalence Theorem (Bounty E3): pre-canonicalized `isIgnoredPathCompiled` agrees
    bit-for-bit with declarative `isIgnoredPath` for EVERY prefix list and EVERY path `k`. -/
theorem isIgnoredPathCompiled_eq (ignored : List String) (k : String) :
    isIgnoredPathCompiled (compilePrefixes ignored) k = isIgnoredPath ignored k := by
  unfold isIgnoredPathCompiled isIgnoredPath
  cases hcomp : compilePrefixes ignored with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte]
    cases hk : Path.canonicalSegments? k with
    | none =>
      exact (any_isStrictlyWithin_of_canon_none ignored k hk).symm
    | some pSegs =>
      have h := filterMap_compilePrefixes_any ignored k pSegs hk
      rw [hcomp] at h
      exact h
  | cons cp restComp =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    cases hk : Path.canonicalSegments? k with
    | none =>
      exact (any_isStrictlyWithin_of_canon_none ignored k hk).symm
    | some pSegs =>
      have h := filterMap_compilePrefixes_any ignored k pSegs hk
      rw [hcomp] at h
      exact h

/-- Pre-canonicalized reconciliation equivalence: `reconcileSnapshotsCompiled (compilePrefixes ignored)`
    produces the exact same diff list as `reconcileSnapshotsIgnoring ignored`. -/
theorem reconcileSnapshotsCompiled_eq (ignored : List String) (expected actual : AssocFs) :
    reconcileSnapshotsCompiled (compilePrefixes ignored) expected actual =
    reconcileSnapshotsIgnoring ignored expected actual := rfl

/-- MASTER O(N) RECONCILIATION SOUNDNESS & COMPLETENESS THEOREM (WITH IGNORED BUILD PREFIXES):
    `reconcileWorldIgnoring ignored pre t post = []` IF AND ONLY IF at EVERY non-ignored path `k`,
    `runWorld (assocToMap pre) t k = post[k]?`! -/
theorem reconcileWorldIgnoring_empty_iff_eq (ignored : List String) (pre : AssocFs) (t : Trace) (post : AssocFs) :
    reconcileWorldIgnoring ignored pre t post = [] ↔
    ∀ k : String, isIgnoredPath ignored k = false → runWorld (assocToMap pre) t k = assocLookup post k := by
  unfold reconcileWorldIgnoring reconcileSnapshotsIgnoring reconcileSnapshotsCompiled
  simp only [isIgnoredPathCompiled_eq]
  rw [← runAssocWorld_equiv pre t]
  generalize runAssocWorld pre t = exp
  constructor
  · intro hempty k hnotIgn
    rcases List.append_eq_nil_iff.mp hempty with ⟨hExpNil, hActNil⟩
    cases he : exp[k]? with
    | some v =>
      have hk : k ∈ exp.keys := mem_keys_of_getElem?_some exp k v he
      cases ha : post[k]? with
      | none =>
        have hmem : ReconciliationDiff.unattestedDelete k v ∈
            exp.keys.filterMap (fun k =>
              if isIgnoredPath ignored k then none
              else
                match exp[k]?, post[k]? with
                | some e, none => some (ReconciliationDiff.unattestedDelete k e)
                | some e, some a => if e == a then none else some (ReconciliationDiff.unattestedModify k e a)
                | none, _ => none) :=
          List.mem_filterMap.mpr ⟨k, hk, by simp [hnotIgn, he, ha]⟩
        rw [hExpNil] at hmem; cases hmem
      | some a =>
        by_cases hva : v = a
        · subst hva; simp [assocToMap, assocLookup, he, ha]
        · have hne : (v == a) = false := beq_false_of_ne hva
          have hmem : ReconciliationDiff.unattestedModify k v a ∈
              exp.keys.filterMap (fun k =>
                if isIgnoredPath ignored k then none
                else
                  match exp[k]?, post[k]? with
                  | some e, none => some (ReconciliationDiff.unattestedDelete k e)
                  | some e, some a => if e == a then none else some (ReconciliationDiff.unattestedModify k e a)
                  | none, _ => none) :=
            List.mem_filterMap.mpr ⟨k, hk, by simp [hnotIgn, he, ha, hne]⟩
          rw [hExpNil] at hmem; cases hmem
    | none =>
      cases ha : post[k]? with
      | none => simp [assocToMap, assocLookup, he, ha]
      | some a =>
        have hk : k ∈ post.keys := mem_keys_of_getElem?_some post k a ha
        have hmem : ReconciliationDiff.unattestedCreate k a ∈
            post.keys.filterMap (fun k =>
              if isIgnoredPath ignored k then none
              else
                match exp[k]?, post[k]? with
                | none, some a => some (ReconciliationDiff.unattestedCreate k a)
                | _, _ => none) :=
          List.mem_filterMap.mpr ⟨k, hk, by simp [hnotIgn, he, ha]⟩
        rw [hActNil] at hmem; cases hmem
  · intro hall
    apply List.append_eq_nil_iff.mpr
    constructor
    · cases h1 : exp.keys.filterMap (fun k =>
          if isIgnoredPath ignored k then none
          else
            match exp[k]?, post[k]? with
            | some e, none => some (ReconciliationDiff.unattestedDelete k e)
            | some e, some a => if e == a then none else some (ReconciliationDiff.unattestedModify k e a)
            | none, _ => none) with
      | nil => rfl
      | cons d rest =>
        have hmem : d ∈ exp.keys.filterMap (fun k =>
            if isIgnoredPath ignored k then none
            else
              match exp[k]?, post[k]? with
              | some e, none => some (ReconciliationDiff.unattestedDelete k e)
              | some e, some a => if e == a then none else some (ReconciliationDiff.unattestedModify k e a)
              | none, _ => none) := by rw [h1]; simp
        rcases List.mem_filterMap.mp hmem with ⟨x, _, hdx⟩
        cases hign : isIgnoredPath ignored x with
        | true => simp [hign] at hdx
        | false =>
          have heq : exp[x]? = post[x]? := by simpa [assocToMap, assocLookup] using hall x hign
          simp only [hign, Bool.false_eq_true, ↓reduceIte] at hdx
          rw [heq] at hdx
          cases hp : post[x]? <;> rw [hp] at hdx <;> simp at hdx
    · cases h2 : post.keys.filterMap (fun k =>
          if isIgnoredPath ignored k then none
          else
            match exp[k]?, post[k]? with
            | none, some a => some (ReconciliationDiff.unattestedCreate k a)
            | _, _ => none) with
      | nil => rfl
      | cons d rest =>
        have hmem : d ∈ post.keys.filterMap (fun k =>
            if isIgnoredPath ignored k then none
            else
              match exp[k]?, post[k]? with
              | none, some a => some (ReconciliationDiff.unattestedCreate k a)
              | _, _ => none) := by rw [h2]; simp
        rcases List.mem_filterMap.mp hmem with ⟨x, _, hdx⟩
        cases hign : isIgnoredPath ignored x with
        | true => simp [hign] at hdx
        | false =>
          have heq : exp[x]? = post[x]? := by simpa [assocToMap, assocLookup] using hall x hign
          simp only [hign, Bool.false_eq_true, ↓reduceIte] at hdx
          rw [heq] at hdx
          cases hp : post[x]? <;> rw [hp] at hdx <;> simp at hdx

/-- Exact zero-ignore specialization (`reconcileWorld = reconcileWorldIgnoring []`). -/
theorem reconcileWorld_empty_iff_eq (pre : AssocFs) (t : Trace) (post : AssocFs) :
    reconcileWorld pre t post = [] ↔
    ∀ k : String, runWorld (assocToMap pre) t k = assocLookup post k := by
  unfold reconcileWorld
  rw [reconcileWorldIgnoring_empty_iff_eq]
  simp [isIgnoredPath]

/-- Ignored-prefix anti-confusion theorem: ignoring `"dist"` NEVER ignores `"dist-evil/backdoor.js"`. -/
theorem ignoredPrefix_no_confusion :
    isIgnoredPath ["dist"] "dist-evil/backdoor.js" = false := by decide

theorem ignoredPrefix_no_traversal :
    isIgnoredPath ["dist/"] "dist/../secret.env" = false := by decide

theorem shell_bypass_always_detected (pre : AssocFs) (t : Trace) (post : AssocFs) (k : String)
    (hne : runWorld (assocToMap pre) t k ≠ assocLookup post k) :
    reconcileWorld pre t post ≠ [] := by
  intro hempty
  exact hne ((reconcileWorld_empty_iff_eq pre t post).mp hempty k)

end Vouch.World
