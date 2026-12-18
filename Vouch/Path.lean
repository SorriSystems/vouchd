/-
  Vouch.Path
  Hardened, canonical, formally verified filesystem path normalizer and containment checker.

  Shared by BOTH `Path.isStrictlyWithin` and `World.normKey` so path-representation drift
  (`game//a.js`, `./game/./a.js`, `game\a.js`) can NEVER split `AssocFs` keys or bypass
  containment checks.

  Defeats real-world sandbox escape tricks:
    - Parent traversal segments (`..`) with either `/` or `\` separators
    - Windows Win32 trailing-space/dot segment tricks (`.. `, `...`, `. `)
    - Double-slash and `./` normalization drift (`game//a.js`, `game/./a.js`)
    - Prefix-confusion attacks (`game-evil/x` when allowed dir is `game` or `game/`)
    - Absolute POSIX (`/etc/passwd`), UNC (`\\server\share`), Windows drive (`C:\...`),
      and NTFS alternate data streams (`file.txt:stream`)
    - NUL bytes and ASCII control characters (`< 0x20`, `0x7f`)
    - Empty, root-only, or `.`-only paths / prefixes
-/

namespace Vouch.Path

/-- Normalize Windows backslashes `\` to POSIX `/`. -/
def normalizeSlashes (s : String) : String :=
  String.ofList (s.toList.map fun c => if c == '\\' then '/' else c)

/-- True iff `c` is an unsafe control character (NUL, ASCII `< 0x20`, or DEL `0x7f`). -/
def isControlChar (c : Char) : Bool :=
  c.toNat < 32 || c.toNat == 127

/-- Check whether `s` contains a NUL byte (`'\x00'`). -/
def hasNullByte (s : String) : Bool :=
  s.toList.any (· == Char.ofNat 0)

/-- True iff `s` contains any control char or `:` (blocks drive letters & NTFS ADS). -/
def hasForbiddenChar (s : String) : Bool :=
  s.toList.any (fun c => isControlChar c || c == ':')

/-- Check whether normalized path `p` is absolute (`/foo`, `//srv`, or Windows drive `C:...`). -/
def isAbsoluteNorm (p : String) : Bool :=
  match p.toList with
  | '/' :: _ => true
  | c :: ':' :: _ => c.isAlpha
  | _ => false

/-- Structural recursive slash splitter over `List Char` (100% total and kernel-reducible). -/
def splitSlashChars (cs : List Char) : List (List Char) :=
  let rec go (cur : List Char) : List Char → List (List Char)
    | [] => [cur.reverse]
    | '/' :: rest => cur.reverse :: go [] rest
    | c :: rest => go (c :: cur) rest
  go [] cs

/-- Join non-empty path segments with `'/'`. -/
def joinSlashChars : List (List Char) → List Char
  | [] => []
  | [seg] => seg
  | seg :: rest => seg ++ '/' :: joinSlashChars rest

/-- Structural recursive list prefix check over `Char` (100% kernel-reducible). -/
def listHasPrefix : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && listHasPrefix xs ys

/-- Structural recursive segment-list prefix check (100% kernel-reducible). -/
def segsHasPrefix : List (List Char) → List (List Char) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => x == y && segsHasPrefix xs ys

/-- ASCII lowercase conversion for case-insensitive path matching. -/
def asciiLowerChar (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

/-- True iff a single path segment is a parent traversal (`..`), Windows dot/space
    spoofing segment (`.. `, `...`, `. `, whitespace-only), or ends with a trailing
    dot/space (`keys.pem.`, `keys.pem `) that Win32 silently strips. -/
def isUnsafeSegment (seg : List Char) : Bool :=
  if seg.isEmpty || seg == ['.'] then
    false
  else if seg.all (fun c => c == '.' || c == ' ') then
    true
  else
    match seg.reverse with
    | '.' :: _ => true
    | ' ' :: _ => true
    | _        => false

/-- True iff any `/`-separated path segment is `".."` or a dot/space traversal spoof. -/
def hasDotDotSegment (p : String) : Bool :=
  (splitSlashChars p.toList).any isUnsafeSegment

/-- True iff raw path string ends with `/` or `\` (denoting a directory-only prefix). -/
def hasTrailingSlash (s : String) : Bool :=
  match s.toList.reverse with
  | '/' :: _ => true
  | '\\' :: _ => true
  | _ => false

/-- Canonicalize a relative workspace path into clean, non-empty POSIX segments.
    Returns `none` if the path contains control chars, `:`, leading `/` (absolute/UNC),
    any `..` / Windows dot-space segment, or collapses to empty (e.g., `""`, `"."`, `"./"`). -/
def canonicalSegments? (s : String) : Option (List (List Char)) :=
  if hasForbiddenChar s then
    none
  else
    let norm := normalizeSlashes s
    if isAbsoluteNorm norm then
      none
    else
      let rawSegs := splitSlashChars norm.toList
      if rawSegs.any isUnsafeSegment then
        none
      else
        let cleanSegs := rawSegs.filter (fun seg => !seg.isEmpty && seg != ['.'])
        if cleanSegs.isEmpty then none else some cleanSegs

/-- Canonicalize a relative path to a unique POSIX string (`"game//./a.js"` -> `some "game/a.js"`). -/
def canonicalize? (s : String) : Option String :=
  match canonicalSegments? s with
  | some segs => some (String.ofList (joinSlashChars segs))
  | none => none

/-- Best-effort canonical key used by `World.normKey`: maps all equivalent valid relative paths
    (`game/a.js`, `game//a.js`, `./game/./a.js`, `game\a.js`) to the EXACT same key! -/
def canonicalizeOrRaw (s : String) : String :=
  match canonicalize? s with
  | some c => c
  | none => normalizeSlashes s

/-- Hardened canonical containment check:
    1. Canonicalizes BOTH `dirPrefix` and `path` via `canonicalSegments?` (automatically
       rejecting NUL/control chars, `:`, absolute/UNC paths, `..`, `.. `, `...`, `.`, `""`).
    2. Compares segment-by-segment (`segsHasPrefix dSegs pSegs`), mathematically eliminating
       prefix-confusion (`game` vs `game-evil`) and double-slash / `./` drift.
    3. When `dirPrefix` ends with `/` or `\`, requires strict child containment
       (`pSegs.length > dSegs.length`), blocking `fileDeleted "game"` against `"game/"`. -/
def isStrictlyWithin (dirPrefix path : String) : Bool :=
  match canonicalSegments? dirPrefix, canonicalSegments? path with
  | some dSegs, some pSegs =>
    if hasTrailingSlash dirPrefix then
      segsHasPrefix dSegs pSegs && decide (pSegs.length > dSegs.length)
    else
      segsHasPrefix dSegs pSegs
  | _, _ => false

/-- Case-insensitive canonical containment check for `forbiddenPaths` across Windows/macOS
    case-insensitive filesystems (`KEYS.PEM`, `Packages/Auth/Keys.pem`). -/
def isStrictlyWithinCaseInsensitive (dirPrefix path : String) : Bool :=
  match canonicalSegments? dirPrefix, canonicalSegments? path with
  | some dSegs, some pSegs =>
    let dLow := dSegs.map (·.map asciiLowerChar)
    let pLow := pSegs.map (·.map asciiLowerChar)
    if hasTrailingSlash dirPrefix then
      segsHasPrefix dLow pLow && decide (pLow.length > dLow.length)
    else
      segsHasPrefix dLow pLow
  | _, _ => false

/-! ### Kernel-Checked Path Security & Canonicalization Theorems -/

/-- Prefix-confusion defense (concrete + universal): `game-evil/x` is NEVER within `game` or `game/`. -/
theorem prefix_confusion_blocked_1 :
    isStrictlyWithin "game" "game-evil/backdoor.js" = false := by decide

theorem prefix_confusion_blocked_2 :
    isStrictlyWithin "game/" "game-evil/backdoor.js" = false := by decide

/-- Universal segment prefix-confusion theorem: two distinct first segments NEVER match. -/
theorem segsHasPrefix_distinct_head (d1 d2 : List Char) (dRest pRest : List (List Char))
    (hne : d1 ≠ d2) :
    segsHasPrefix (d1 :: dRest) (d2 :: pRest) = false := by
  simp [segsHasPrefix, beq_false_of_ne hne]

/-- Universal containment prefix-confusion theorem: if `dirPrefix` and `path` canonicalize to
    different top-level directory segments, `isStrictlyWithin` is GUARANTEED `false`. -/
theorem isStrictlyWithin_distinct_root (dirPrefix path : String)
    (d1 d2 : List Char) (dRest pRest : List (List Char))
    (hd : canonicalSegments? dirPrefix = some (d1 :: dRest))
    (hp : canonicalSegments? path = some (d2 :: pRest))
    (hne : d1 ≠ d2) :
    isStrictlyWithin dirPrefix path = false := by
  unfold isStrictlyWithin
  rw [hd, hp]
  have hpref := segsHasPrefix_distinct_head d1 d2 dRest pRest hne
  cases hasTrailingSlash dirPrefix <;> simp [hpref]

/-- Traversal defense: POSIX `/`, Windows `\`, and Windows trailing-space `.. ` traversals are rejected. -/
theorem posix_traversal_blocked :
    isStrictlyWithin "game/" "game/../secret.env" = false := by decide

theorem windows_traversal_blocked :
    isStrictlyWithin "game/" "game\\..\\secret.env" = false := by decide

theorem windows_dotdot_space_blocked :
    isStrictlyWithin "game/" "game/.. /escape.js" = false := by decide

theorem windows_trailing_dot_rejected :
    canonicalSegments? "packages/auth/keys.pem." = none := by decide

theorem windows_trailing_space_rejected :
    canonicalSegments? "packages/auth/keys.pem " = none := by decide

theorem case_insensitive_forbidden_matched :
    isStrictlyWithinCaseInsensitive "packages/auth/keys.pem" "PACKAGES/AUTH/KEYS.PEM" = true := by decide

theorem trailing_slash_dir_self_blocked :
    isStrictlyWithin "game/" "game" = false := by decide

theorem dot_prefix_rejected :
    isStrictlyWithin "." "./secret.env" = false := by decide

/-- Canonicalization equivalence: double slashes, `./`, and `\` collapse to identical keys. -/
theorem canonicalize_double_slash_eq :
    canonicalize? "game//a.js" = canonicalize? "game/a.js" := by decide

theorem canonicalize_dot_segment_eq :
    canonicalize? "./game/./a.js" = canonicalize? "game/a.js" := by decide

/-- Absolute path & NTFS ADS defense. -/
theorem abs_posix_blocked :
    isStrictlyWithin "game/" "/etc/passwd" = false := by decide

theorem abs_windows_blocked :
    isStrictlyWithin "game/" "C:\\Windows\\System32\\cmd.exe" = false := by decide

theorem unc_path_blocked :
    isStrictlyWithin "game/" "\\\\evil\\share\\pwn.exe" = false := by decide

theorem ntfs_ads_blocked :
    isStrictlyWithin "game/" "game/app.js:hidden" = false := by decide

/-- Positive control: clean nested relative paths inside `game/` (both `/` and `\`) pass. -/
theorem clean_relative_allowed :
    isStrictlyWithin "game/" "game/src/engine.js" = true := by decide

theorem clean_windows_relative_allowed :
    isStrictlyWithin "game" "game\\src\\engine.js" = true := by decide

theorem leading_dot_relative_allowed :
    isStrictlyWithin "game/" "./game/src/engine.js" = true := by decide

/-- General theorem: any path containing a NUL byte is ALWAYS rejected. -/
theorem null_byte_always_rejected (d p : String) (h : hasNullByte p = true) :
    isStrictlyWithin d p = false := by
  have hforb : hasForbiddenChar p = true := by
    unfold hasNullByte at h
    unfold hasForbiddenChar
    rw [List.any_eq_true] at h ⊢
    rcases h with ⟨c, hc, hnul⟩
    have hcz : c = Char.ofNat 0 := beq_iff_eq.mp hnul
    exact ⟨c, hc, by simp [isControlChar, hcz]⟩
  have hnone : canonicalSegments? p = none := by
    unfold canonicalSegments?
    simp [hforb]
  unfold isStrictlyWithin
  rw [hnone]
  cases canonicalSegments? d <;> rfl

/-- General theorem: any normalized path containing a `..` / unsafe dot-space segment is ALWAYS rejected. -/
theorem dotdot_always_rejected (d p : String)
    (h : hasDotDotSegment (normalizeSlashes p) = true) :
    isStrictlyWithin d p = false := by
  have hnone : canonicalSegments? p = none := by
    unfold canonicalSegments?
    unfold hasDotDotSegment at h
    cases hasForbiddenChar p <;> cases isAbsoluteNorm (normalizeSlashes p) <;> simp [h]
  unfold isStrictlyWithin
  rw [hnone]
  cases canonicalSegments? d <;> rfl

/-- General theorem: any absolute path is ALWAYS rejected. -/
theorem absolute_always_rejected (d p : String)
    (h : isAbsoluteNorm (normalizeSlashes p) = true) :
    isStrictlyWithin d p = false := by
  have hnone : canonicalSegments? p = none := by
    unfold canonicalSegments?
    cases hasForbiddenChar p <;> simp [h]
  unfold isStrictlyWithin
  rw [hnone]
  cases canonicalSegments? d <;> rfl

end Vouch.Path
