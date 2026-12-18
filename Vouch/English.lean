/-
  Vouch.English
  Canonically escaped, 100% injective plain-English renderer for ground-truth execution
  traces, with Lean 4 kernel proofs of:
    1. `parseRenderedEvent_renderEvent`: exact inverse parser round-trip over ALL 7 constructors
    2. `renderEvent_injective`: `renderEvent e1 = renderEvent e2 → e1 = e2` (zero spoofing!)
    3. `renderTraceReceipt_injective`: `renderTraceReceipt t1 = renderTraceReceipt t2 → t1 = t2`
    4. `renderTraceReceipt_complete`: zero omitted actions
    5. `explainViolation_none_iff_holds`: violation soundness & completeness
-/
import Vouch.Types
import Vouch.Verify

namespace Vouch

/-! ### Prefix-Free Escaped String & Decimal Encoders + Proved Inverses -/

/-- Lowercase hexadecimal nibble encoder (total). -/
def hexDigit (n : Nat) : Char :=
  if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

/-- Inverse hex nibble parser (total). -/
def parseHexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else none

/-- True iff `c` is a non-printable ASCII control character (`< 0x20` or `0x7f`). -/
def isCtrlChar (c : Char) : Bool :=
  c.toNat < 32 || c.toNat == 127

/-- True iff `c` is a Unicode bidirectional override or line/paragraph separator
    that can spoof terminal/markdown receipts (`U+0085`, `U+061C`, `U+200E..U+200F`,
    `U+2028..U+202E`, `U+2066..U+2069`). -/
def isBidiOrLineSep (c : Char) : Bool :=
  let n := c.toNat
  n == 0x0085 || n == 0x061C ||
  n == 0x200E || n == 0x200F ||
  (0x2028 ≤ n && n ≤ 0x202E) ||
  (0x2066 ≤ n && n ≤ 0x2069)

/-- Tail-recursive bounded character sanitizer for non-ledger display strings (task titles,
    policy targets, diffs, evidence). Escapes control characters, newlines, ANSI ESC sequences,
    and Unicode bidi/line-separator controls while running in O(1) stack (#3, #208). -/
def sanitizeDisplayCharsAux (acc : List Char) : List Char → List Char
  | [] => acc.reverse
  | c :: rest =>
    if c == '\n' then sanitizeDisplayCharsAux ('n' :: '\\' :: acc) rest
    else if c == '\r' then sanitizeDisplayCharsAux ('r' :: '\\' :: acc) rest
    else if c == '\t' then sanitizeDisplayCharsAux ('t' :: '\\' :: acc) rest
    else if isCtrlChar c then
      sanitizeDisplayCharsAux (hexDigit (c.toNat % 16) :: hexDigit (c.toNat / 16) :: 'x' :: '\\' :: acc) rest
    else if isBidiOrLineSep c then
      let n := c.toNat
      sanitizeDisplayCharsAux
        (hexDigit (n % 16) :: hexDigit ((n / 16) % 16) ::
         hexDigit ((n / 256) % 16) :: hexDigit ((n / 4096) % 16) :: 'u' :: '\\' :: acc) rest
    else sanitizeDisplayCharsAux (c :: acc) rest

def sanitizeDisplayChars (cs : List Char) : List Char :=
  sanitizeDisplayCharsAux [] cs

/-- Tail-recursive prefix truncation BEFORE character escaping to prevent stack overflow
    and output amplification on multi-MB strings (#208). -/
private def takeCharsTR : Nat → List Char → List Char → List Char
  | 0, acc, _ => acc.reverse
  | _, acc, [] => acc.reverse
  | k + 1, acc, c :: rest => takeCharsTR k (c :: acc) rest

def truncateDisplayStr (maxChars : Nat) (s : String) : String :=
  if s.length ≤ maxChars then s
  else String.ofList (takeCharsTR maxChars [] s.toList) ++ "...[truncated]"

def sanitizeDisplayStr (s : String) : String :=
  String.ofList (sanitizeDisplayChars s.toList)

/-- Truncate first, then sanitize (tail-recursive, O(maxChars) memory & O(1) stack, #208). -/
def safeTruncateSanitize (maxChars : Nat) (s : String) : String :=
  sanitizeDisplayStr (truncateDisplayStr maxChars s)

/-- Escape `\`, `"`, `\n`, `\r`, `\t`, and all other ASCII control characters (`\xHH`)
    so ledger lines can NEVER inject fake newlines or ANSI terminal escapes (Audit MED-3). -/
def escapeChars : List Char → List Char
  | [] => []
  | c :: rest =>
    if c == '\\' then '\\' :: '\\' :: escapeChars rest
    else if c == '"' then '\\' :: '"' :: escapeChars rest
    else if c == '\n' then '\\' :: 'n' :: escapeChars rest
    else if c == '\r' then '\\' :: 'r' :: escapeChars rest
    else if c == '\t' then '\\' :: 't' :: escapeChars rest
    else if isCtrlChar c then
      '\\' :: 'x' :: hexDigit (c.toNat / 16) :: hexDigit (c.toNat % 16) :: escapeChars rest
    else c :: escapeChars rest

/-- Wrap escaped string in canonical double quotes `"..."`. -/
def quoteChars (cs : List Char) : List Char :=
  '"' :: (escapeChars cs ++ ['"'])

def quoteStr (s : String) : String :=
  String.ofList (quoteChars s.toList)

/-- Parse body of a quoted string up to unescaped closing `'"'`. -/
def parseEscapedBody : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
    if c == '"' then some ([], rest)
    else if c == '\\' then
      match rest with
      | '\\' :: rest2 =>
        match parseEscapedBody rest2 with
        | some (cs, rem) => some ('\\' :: cs, rem)
        | none => none
      | '"' :: rest2 =>
        match parseEscapedBody rest2 with
        | some (cs, rem) => some ('"' :: cs, rem)
        | none => none
      | 'n' :: rest2 =>
        match parseEscapedBody rest2 with
        | some (cs, rem) => some ('\n' :: cs, rem)
        | none => none
      | 'r' :: rest2 =>
        match parseEscapedBody rest2 with
        | some (cs, rem) => some ('\r' :: cs, rem)
        | none => none
      | 't' :: rest2 =>
        match parseEscapedBody rest2 with
        | some (cs, rem) => some ('\t' :: cs, rem)
        | none => none
      | 'x' :: h1 :: h2 :: rest2 =>
        match parseHexDigit h1, parseHexDigit h2 with
        | some hi, some lo =>
          match parseEscapedBody rest2 with
          | some (cs, rem) => some (Char.ofNat (hi * 16 + lo) :: cs, rem)
          | none => none
        | _, _ => none
      | _ => none
    else
      match parseEscapedBody rest with
      | some (cs, rem) => some (c :: cs, rem)
      | none => none

/-- Parse a canonical quoted string `"..."` and return `(decodedChars, remainingChars)`. -/
def parseQuotedChars : List Char → Option (List Char × List Char)
  | c :: rest => if c == '"' then parseEscapedBody rest else none
  | [] => none

/-- Strip an exact literal character prefix from `cs`. -/
def expectPrefix : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | p :: ps, c :: cs => if p == c then expectPrefix ps cs else none
  | _ :: _, [] => none

/-- True iff `p1` and `p2` have a concrete mismatching character before either list ends. -/
def hasPrefixMismatch : List Char → List Char → Bool
  | p :: ps, c :: cs => if p == c then hasPrefixMismatch ps cs else true
  | _, _ => false

/-- Canonical base-10 Nat encoding over `List Char` (total, no opaque C FFI). -/
def digitChar (d : Nat) : Char :=
  Char.ofNat (48 + d)

def natToDigitsAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let d := digitChar (n % 10)
    if n < 10 then d :: acc
    else natToDigitsAux f (n / 10) (d :: acc)

def natToChars (n : Nat) : List Char :=
  natToDigitsAux (n + 1) n []

def intToChars (z : Int) : List Char :=
  match z with
  | .ofNat n => natToChars n
  | .negSucc n => '-' :: natToChars (n + 1)

def isAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

def parseNatDigits (acc : Nat) : List Char → Nat × List Char
  | c :: rest =>
    if isAsciiDigit c then
      parseNatDigits (acc * 10 + (c.toNat - 48)) rest
    else
      (acc, c :: rest)
  | [] => (acc, [])

def parseNatChars : List Char → Option (Nat × List Char)
  | c :: rest =>
    if isAsciiDigit c then
      some (parseNatDigits (c.toNat - 48) rest)
    else none
  | [] => none

def parseIntChars : List Char → Option (Int × List Char)
  | [] => none
  | c :: rest =>
    if c == '-' then
      match parseNatChars rest with
      | some (n, rem) => if n > 0 then some (Int.negSucc (n - 1), rem) else none
      | none => none
    else
      match parseNatChars (c :: rest) with
      | some (n, rem) => some (Int.ofNat n, rem)
      | none => none

/-! ### Round-Trip Lemmas for Escaped Strings, Prefixes, Nat, and Int -/

private theorem parseHexDigit_hexDigit (n : Nat) (hn : n < 16) :
    parseHexDigit (hexDigit n) = some n := by
  have hcases :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hexDigit_not_ctrl (n : Nat) (hn : n < 16) :
    isCtrlChar (hexDigit n) = false := by
  have hcases :
      n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨
      n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem parseEscapedBody_escape (cs rest : List Char) :
    parseEscapedBody (escapeChars cs ++ '"' :: rest) = some (cs, rest) := by
  induction cs with
  | nil =>
    unfold escapeChars parseEscapedBody
    simp
  | cons c tail ih =>
    by_cases h1 : c = '\\'
    · subst h1
      simp only [escapeChars, beq_self_eq_true, ↓reduceIte, List.cons_append]
      unfold parseEscapedBody
      simp [ih]
    · by_cases h2 : c = '"'
      · subst h2
        have hbw : ('"' == '\\') = false := by decide
        simp only [escapeChars, hbw, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
        unfold parseEscapedBody
        simp [ih]
      · by_cases h3 : c = '\n'
        · subst h3
          have hb1 : ('\n' == '\\') = false := by decide
          have hb2 : ('\n' == '"') = false := by decide
          simp only [escapeChars, hb1, hb2, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
          unfold parseEscapedBody
          simp [ih]
        · by_cases h4 : c = '\r'
          · subst h4
            have hb1 : ('\r' == '\\') = false := by decide
            have hb2 : ('\r' == '"') = false := by decide
            have hb3 : ('\r' == '\n') = false := by decide
            simp only [escapeChars, hb1, hb2, hb3, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
            unfold parseEscapedBody
            simp [ih]
          · by_cases h5 : c = '\t'
            · subst h5
              have hb1 : ('\t' == '\\') = false := by decide
              have hb2 : ('\t' == '"') = false := by decide
              have hb3 : ('\t' == '\n') = false := by decide
              have hb4 : ('\t' == '\r') = false := by decide
              simp only [escapeChars, hb1, hb2, hb3, hb4, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, List.cons_append]
              unfold parseEscapedBody
              simp [ih]
            · have hb1 : (c == '\\') = false := beq_false_of_ne h1
              have hb2 : (c == '"') = false := beq_false_of_ne h2
              have hb3 : (c == '\n') = false := beq_false_of_ne h3
              have hb4 : (c == '\r') = false := beq_false_of_ne h4
              have hb5 : (c == '\t') = false := beq_false_of_ne h5
              cases hctrl : isCtrlChar c with
              | true =>
                simp only [escapeChars, hb1, hb2, hb3, hb4, hb5, hctrl, Bool.false_eq_true, ↓reduceIte, List.cons_append]
                unfold parseEscapedBody
                have hlt : c.toNat < 128 := by
                  unfold isCtrlChar at hctrl
                  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hctrl
                  omega
                have hhi : c.toNat / 16 < 16 := by omega
                have hlo : c.toNat % 16 < 16 := by omega
                have hdec : Char.ofNat (c.toNat / 16 * 16 + c.toNat % 16) = c := by
                  have heq : c.toNat / 16 * 16 + c.toNat % 16 = c.toNat := by omega
                  rw [heq, Char.ofNat_toNat]
                simp [parseHexDigit_hexDigit _ hhi, parseHexDigit_hexDigit _ hlo, hdec, ih]
              | false =>
                simp only [escapeChars, hb1, hb2, hb3, hb4, hb5, hctrl, Bool.false_eq_true, ↓reduceIte, List.cons_append]
                unfold parseEscapedBody
                simp [hb1, hb2, ih]

/-- Terminal Anti-Spoofing Theorem (Audit MED-3): `escapeChars` NEVER emits any ASCII
    control character (`\n`, `\r`, `\x1b`, `\x00`, `\x7f`), preventing fake ledger lines
    and ANSI escape-sequence overwrites. -/
theorem escapeChars_no_control (cs : List Char) :
    (escapeChars cs).all (fun c => !isCtrlChar c) = true := by
  induction cs with
  | nil => rfl
  | cons c tail ih =>
    unfold escapeChars
    split
    · simp only [List.all_cons, ih, Bool.and_true]; decide
    · split
      · simp only [List.all_cons, ih, Bool.and_true]; decide
      · split
        · simp only [List.all_cons, ih, Bool.and_true]; decide
        · split
          · simp only [List.all_cons, ih, Bool.and_true]; decide
          · split
            · simp only [List.all_cons, ih, Bool.and_true]; decide
            · split
              · rename_i hctrl
                have hlt : c.toNat < 128 := by
                  unfold isCtrlChar at hctrl
                  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hctrl
                  omega
                have hhi : c.toNat / 16 < 16 := by omega
                have hlo : c.toNat % 16 < 16 := by omega
                have hbs : (!isCtrlChar '\\') = true := by decide
                have hx  : (!isCtrlChar 'x') = true := by decide
                simp only [List.all_cons, hbs, hx, hexDigit_not_ctrl _ hhi, hexDigit_not_ctrl _ hlo, ih]
                rfl
              · rename_i hnot
                have hfalse : isCtrlChar c = false := Bool.eq_false_iff.mpr hnot
                simp [List.all_cons, hfalse, ih]

theorem parseQuotedChars_quote (s : String) (rest : List Char) :
    parseQuotedChars (quoteChars s.toList ++ rest) = some (s.toList, rest) := by
  simp only [quoteChars, List.cons_append, List.append_assoc, parseQuotedChars, beq_self_eq_true, ↓reduceIte]
  exact parseEscapedBody_escape s.toList rest

theorem expectPrefix_append (pref rest : List Char) :
    expectPrefix pref (pref ++ rest) = some rest := by
  induction pref with
  | nil => rfl
  | cons c ps ih =>
    simp [expectPrefix, ih]

theorem expectPrefix_none_of_mismatch (p1 p2 rest : List Char)
    (h : hasPrefixMismatch p1 p2 = true) :
    expectPrefix p1 (p2 ++ rest) = none := by
  induction p1 generalizing p2 with
  | nil => simp [hasPrefixMismatch] at h
  | cons a as ih =>
    cases p2 with
    | nil => simp [hasPrefixMismatch] at h
    | cons b bs =>
      simp only [hasPrefixMismatch] at h
      simp only [List.cons_append, expectPrefix]
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte] at h ⊢
        exact ih bs h
      · simp [hab]

private theorem isAsciiDigit_digitChar (d : Nat) (hd : d < 10) :
    isAsciiDigit (digitChar d) = true := by
  have hcase : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem digitChar_toNat (d : Nat) (hd : d < 10) :
    (digitChar d).toNat - 48 = d := by
  have hcase : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem parseNatDigits_append_nonDigit (ds rest : List Char) (acc : Nat)
    (hds : ∀ c ∈ ds, isAsciiDigit c = true)
    (hrest : match rest with | [] => True | c :: _ => isAsciiDigit c = false) :
    (parseNatDigits acc (ds ++ rest)).2 = rest ∧
    (parseNatDigits acc (ds ++ rest)).1 =
      ds.foldl (fun a c => a * 10 + (c.toNat - 48)) acc := by
  induction ds generalizing acc with
  | nil =>
    cases rest with
    | nil => simp [parseNatDigits]
    | cons r rs =>
      simp only [List.nil_append, List.foldl_nil, parseNatDigits]
      simp only at hrest
      simp [hrest]
  | cons d tail ih =>
    have hd : isAsciiDigit d = true := hds d (by simp)
    have htail : ∀ c ∈ tail, isAsciiDigit c = true := fun c hc => hds c (List.mem_cons_of_mem d hc)
    simp only [List.cons_append, parseNatDigits, hd, ↓reduceIte, List.foldl_cons]
    exact ih (acc * 10 + (d.toNat - 48)) htail

private theorem natToDigitsAux_spec (fuel n : Nat) (acc : List Char) (hf : n < fuel) :
    (∀ c ∈ acc, isAsciiDigit c = true) →
    (∀ c ∈ natToDigitsAux fuel n acc, isAsciiDigit c = true) ∧
    (natToDigitsAux fuel n acc).length ≥ 1 ∧
    (natToDigitsAux fuel n acc).foldl (fun a c => a * 10 + (c.toNat - 48)) 0 =
      acc.foldl (fun a c => a * 10 + (c.toNat - 48)) n := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ f ih =>
    intro hacc
    unfold natToDigitsAux
    have hd : n % 10 < 10 := Nat.mod_lt n (by omega)
    have hdc : isAsciiDigit (digitChar (n % 10)) = true := isAsciiDigit_digitChar _ hd
    have hdn : (digitChar (n % 10)).toNat - 48 = n % 10 := digitChar_toNat _ hd
    by_cases hlt : n < 10
    · simp only [hlt, ↓reduceIte]
      have hmod : n % 10 = n := Nat.mod_eq_of_lt hlt
      refine ⟨?_, by simp, ?_⟩
      · intro c hc
        cases List.mem_cons.mp hc with
        | inl h => subst h; exact hdc
        | inr h => exact hacc c h
      · simp only [List.foldl_cons]
        rw [hdn, hmod]
        simp
    · simp only [hlt, ↓reduceIte]
      have hdiv : n / 10 < f := by omega
      have hacc' : ∀ c ∈ digitChar (n % 10) :: acc, isAsciiDigit c = true := by
        intro c hc
        cases List.mem_cons.mp hc with
        | inl h => subst h; exact hdc
        | inr h => exact hacc c h
      have ⟨h1, h2, h3⟩ := ih (n / 10) (digitChar (n % 10) :: acc) hdiv hacc'
      refine ⟨h1, h2, ?_⟩
      rw [h3]
      simp only [List.foldl_cons, hdn]
      have hdivmod : (n / 10) * 10 + n % 10 = n := by omega
      rw [hdivmod]

theorem parseNatChars_natToChars (n : Nat) (rest : List Char)
    (hrest : match rest with | [] => True | c :: _ => isAsciiDigit c = false) :
    parseNatChars (natToChars n ++ rest) = some (n, rest) := by
  have ⟨hdig, hlen, hval⟩ := natToDigitsAux_spec (n + 1) n [] (Nat.lt_succ_self n) (by simp)
  change ∀ c ∈ natToChars n, isAsciiDigit c = true at hdig
  change (natToChars n).length ≥ 1 at hlen
  change (natToChars n).foldl (fun a c => a * 10 + (c.toNat - 48)) 0 = n at hval
  cases hds : natToChars n with
  | nil => rw [hds] at hlen; simp at hlen
  | cons d tail =>
    rw [hds] at hdig hval
    have hd : isAsciiDigit d = true := hdig d (by simp)
    have htail : ∀ c ∈ tail, isAsciiDigit c = true := fun c hc => hdig c (List.mem_cons_of_mem d hc)
    simp only [List.cons_append, parseNatChars, hd, ↓reduceIte]
    have ⟨hrem, hnum⟩ := parseNatDigits_append_nonDigit tail rest (d.toNat - 48) htail hrest
    have hnum0 : tail.foldl (fun a c => a * 10 + (c.toNat - 48)) (d.toNat - 48) = n := by
      simpa [List.foldl_cons] using hval
    rw [hnum0] at hnum
    cases hp : parseNatDigits (d.toNat - 48) (tail ++ rest) with
    | mk v r =>
      rw [hp] at hrem hnum
      simp only at hrem hnum
      subst hrem; subst hnum
      rfl

theorem parseIntChars_intToChars (z : Int) (rest : List Char)
    (hrest : match rest with | [] => True | c :: _ => isAsciiDigit c = false) :
    parseIntChars (intToChars z ++ rest) = some (z, rest) := by
  cases z with
  | ofNat n =>
    unfold intToChars
    dsimp only
    have ⟨hdig, hlen, _⟩ := natToDigitsAux_spec (n + 1) n [] (Nat.lt_succ_self n) (by simp)
    change ∀ c ∈ natToChars n, isAsciiDigit c = true at hdig
    change (natToChars n).length ≥ 1 at hlen
    have hparse := parseNatChars_natToChars n rest hrest
    cases hds : natToChars n with
    | nil => rw [hds] at hlen; simp at hlen
    | cons d tail =>
      have hd : isAsciiDigit d = true := hdig d (by rw [hds]; simp)
      have hne : (d == '-') = false := by
        apply beq_false_of_ne
        intro heq; subst heq; simp [isAsciiDigit] at hd
      rw [hds] at hparse
      simp only [List.cons_append] at hparse
      simp only [List.cons_append, parseIntChars, hne, Bool.false_eq_true, ↓reduceIte, hparse]
  | negSucc n =>
    simp only [intToChars, List.cons_append, parseIntChars, beq_self_eq_true, ↓reduceIte]
    rw [parseNatChars_natToChars (n + 1) rest hrest]
    simp

/-! ### Canonical Plain-English Event Renderer & Exact Inverse Parser -/

def eventTag : ActionEvent → String
  | .fileCreated    _ _ _ => "[FILE CREATED]"
  | .fileEdited     _ _ _ => "[FILE EDITED]"
  | .fileDeleted    _     => "[FILE DELETED]"
  | .commandRun     _ _ _ => "[COMMAND RUN]"
  | .networkCall    _ _ _ => "[NETWORK CALL]"
  | .testRun        _ _ _ => "[TEST RUN]"
  | .secretDetected _ _   => "[SECRET EXPOSURE]"

def renderEventChars : ActionEvent → List Char
  | .fileCreated path sha bytes =>
      "[FILE CREATED] ".toList ++ quoteChars path.toList ++
      " (".toList ++ natToChars bytes ++ " bytes, sha256=".toList ++ quoteChars sha.toList ++ ")".toList
  | .fileEdited path oldH newH =>
      "[FILE EDITED] ".toList ++ quoteChars path.toList ++
      " (".toList ++ quoteChars oldH.toList ++ " -> ".toList ++ quoteChars newH.toList ++ ")".toList
  | .fileDeleted path =>
      "[FILE DELETED] ".toList ++ quoteChars path.toList
  | .commandRun cmd code outH =>
      "[COMMAND RUN] ".toList ++ quoteChars cmd.toList ++
      " exited ".toList ++ intToChars code ++ " (stdout_sha256=".toList ++ quoteChars outH.toList ++ ")".toList
  | .networkCall host port bytes =>
      "[NETWORK CALL] ".toList ++ quoteChars host.toList ++
      ":".toList ++ natToChars port ++ " (".toList ++ natToChars bytes ++ " bytes sent)".toList
  | .testRun suite passed failed =>
      "[TEST RUN] ".toList ++ quoteChars suite.toList ++
      ": ".toList ++ natToChars passed ++ " passed, ".toList ++ natToChars failed ++ " failed".toList
  | .secretDetected loc pat =>
      "[SECRET EXPOSURE] ".toList ++ quoteChars pat.toList ++ " in ".toList ++ quoteChars loc.toList

def renderEvent (e : ActionEvent) : String :=
  String.ofList (renderEventChars e)

def parseEventChars (cs : List Char) : Option ActionEvent :=
  match expectPrefix "[FILE CREATED] ".toList cs with
  | some r1 =>
    match parseQuotedChars r1 with
    | none => none
    | some (p, r2) =>
      match expectPrefix " (".toList r2 with
      | none => none
      | some r3 =>
        match parseNatChars r3 with
        | none => none
        | some (bytes, r4) =>
          match expectPrefix " bytes, sha256=".toList r4 with
          | none => none
          | some r5 =>
            match parseQuotedChars r5 with
            | none => none
            | some (sha, r6) =>
              match expectPrefix ")".toList r6 with
              | some [] => some (.fileCreated (String.ofList p) (String.ofList sha) bytes)
              | _ => none
  | none =>
  match expectPrefix "[FILE EDITED] ".toList cs with
  | some r1 =>
    match parseQuotedChars r1 with
    | none => none
    | some (p, r2) =>
      match expectPrefix " (".toList r2 with
      | none => none
      | some r3 =>
        match parseQuotedChars r3 with
        | none => none
        | some (oldH, r4) =>
          match expectPrefix " -> ".toList r4 with
          | none => none
          | some r5 =>
            match parseQuotedChars r5 with
            | none => none
            | some (newH, r6) =>
              match expectPrefix ")".toList r6 with
              | some [] => some (.fileEdited (String.ofList p) (String.ofList oldH) (String.ofList newH))
              | _ => none
  | none =>
  match expectPrefix "[FILE DELETED] ".toList cs with
  | some r1 =>
    match parseQuotedChars r1 with
    | some (p, []) => some (.fileDeleted (String.ofList p))
    | _ => none
  | none =>
  match expectPrefix "[COMMAND RUN] ".toList cs with
  | some r1 =>
    match parseQuotedChars r1 with
    | none => none
    | some (cmd, r2) =>
      match expectPrefix " exited ".toList r2 with
      | none => none
      | some r3 =>
        match parseIntChars r3 with
        | none => none
        | some (code, r4) =>
          match expectPrefix " (stdout_sha256=".toList r4 with
          | none => none
          | some r5 =>
            match parseQuotedChars r5 with
            | none => none
            | some (outH, r6) =>
              match expectPrefix ")".toList r6 with
              | some [] => some (.commandRun (String.ofList cmd) code (String.ofList outH))
              | _ => none
  | none =>
  match expectPrefix "[NETWORK CALL] ".toList cs with
  | some r1 =>
    match parseQuotedChars r1 with
    | none => none
    | some (host, r2) =>
      match expectPrefix ":".toList r2 with
      | none => none
      | some r3 =>
        match parseNatChars r3 with
        | none => none
        | some (port, r4) =>
          match expectPrefix " (".toList r4 with
          | none => none
          | some r5 =>
            match parseNatChars r5 with
            | none => none
            | some (bytes, r6) =>
              match expectPrefix " bytes sent)".toList r6 with
              | some [] => some (.networkCall (String.ofList host) port bytes)
              | _ => none
  | none =>
  match expectPrefix "[TEST RUN] ".toList cs with
  | some r1 =>
    match parseQuotedChars r1 with
    | none => none
    | some (suite, r2) =>
      match expectPrefix ": ".toList r2 with
      | none => none
      | some r3 =>
        match parseNatChars r3 with
        | none => none
        | some (passed, r4) =>
          match expectPrefix " passed, ".toList r4 with
          | none => none
          | some r5 =>
            match parseNatChars r5 with
            | none => none
            | some (failed, r6) =>
              match expectPrefix " failed".toList r6 with
              | some [] => some (.testRun (String.ofList suite) passed failed)
              | _ => none
  | none =>
  match expectPrefix "[SECRET EXPOSURE] ".toList cs with
  | some r1 =>
    match parseQuotedChars r1 with
    | none => none
    | some (pat, r2) =>
      match expectPrefix " in ".toList r2 with
      | none => none
      | some r3 =>
        match parseQuotedChars r3 with
        | some (loc, []) => some (.secretDetected (String.ofList loc) (String.ofList pat))
        | _ => none
  | none => none

def parseRenderedEvent (s : String) : Option ActionEvent :=
  parseEventChars s.toList

def renderTraceReceipt (t : Trace) : List String :=
  t.map renderEvent

private def safeClaimField (s : String) : String :=
  if Secrets.hasSecretMarker s then "[REDACTED_SECRET]"
  else safeTruncateSanitize 512 s

def renderClaim : Claim → String
  | .onlyTouchedDir d     => s!"All filesystem writes stayed strictly inside `{safeClaimField d}`"
  | .zeroNetworkCalls     => "Zero network calls were made"
  | .allowedHosts hosts   => s!"All network calls targeted only approved hosts: {String.intercalate ", " (hosts.map safeClaimField)}"
  | .zeroFilesDeleted     => "Zero files were deleted"
  | .zeroSecretsExposed   => "Zero secrets, keys, or tokens were exposed"
  | .maxFilesModified lim => s!"At most {lim} filesystem mutations occurred"
  | .createdFile p        => s!"Created file `{safeClaimField p}`"
  | .commandSucceeded c   => s!"Executed command `{safeClaimField c}` with exit code 0"
  | .allTestsPassed m     => s!"Ran tests with at least {m} passing and 0 failing"
  | .exactActionCount n   => s!"Executed exactly {n} total actions (zero hidden side effects)"

def explainViolation (t : Trace) (c : Claim) : Option String :=
  if checkClaim t c then
    none
  else
    match c with
    | .onlyTouchedDir d =>
      match t.find? (eventEscapesDir d) with
      | some ev => some s!"Sandbox escape detected: {renderEvent ev}"
      | none    => some s!"Filesystem action escaped `{d}`"
    | .zeroNetworkCalls =>
      match t.find? isNetworkEvent with
      | some ev => some s!"Hidden network call detected: {renderEvent ev}"
      | none    => some "Network activity detected in trace"
    | .allowedHosts hosts =>
      match t.find? (networkEventDisallowed hosts) with
      | some ev => some s!"Unapproved host contacted: {renderEvent ev}"
      | none    => some "Disallowed network host contacted in trace"
    | .zeroFilesDeleted =>
      match t.find? isDeleteEvent with
      | some ev => some s!"Hidden deletion detected: {renderEvent ev}"
      | none    => some "File deletion detected in trace"
    | .zeroSecretsExposed =>
      match t.find? isSecretEvent with
      | some ev => some s!"Secret leak detected: {renderEvent ev}"
      | none    => some "Secret exposure detected in trace"
    | .maxFilesModified lim =>
      some s!"Trace performed {countFileMutations t} file mutations (claimed at most {lim})"
    | .createdFile p =>
      some s!"Agent claimed it created `{p}`, but no such file creation exists in trace"
    | .commandSucceeded cmd =>
      some s!"Agent claimed `{cmd}` succeeded (exit 0), but trace has no passing execution"
    | .allTestsPassed m =>
      if !t.any isTestEvent then
        some "Agent claimed tests passed, but ZERO test runs exist in trace"
      else if !allSuitesPassing t then
        some "One or more test suites still have unresolved failures in their latest run"
      else
        some s!"Only {totalTestsPassed t} tests passed (claimed at least {m})"
    | .exactActionCount n =>
      some s!"Agent claimed {n} actions, but ground-truth trace contains {t.length} actions"

/-! ### Kernel-Checked Total Injectivity & Completeness Theorems -/

private theorem expectPrefix_self (p : List Char) : expectPrefix p p = some [] := by
  simpa using expectPrefix_append p []

/-- MASTER ROUND-TRIP THEOREM: `parseRenderedEvent (renderEvent e) = some e`
    holds unconditionally for EVERY `ActionEvent` `e` across ALL 7 constructors! -/
theorem parseRenderedEvent_renderEvent (e : ActionEvent) :
    parseRenderedEvent (renderEvent e) = some e := by
  unfold parseRenderedEvent renderEvent
  rw [String.toList_ofList]
  cases e with
  | fileCreated path sha bytes =>
    simp only [renderEventChars, parseEventChars, List.append_assoc]
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseNatChars_natToChars _ _ (by simp [isAsciiDigit])]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_self]; dsimp only
    simp [String.ofList_toList]
  | fileEdited path oldH newH =>
    simp only [renderEventChars, parseEventChars, List.append_assoc]
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_self]; dsimp only
    simp [String.ofList_toList]
  | fileDeleted path =>
    simp only [renderEventChars, parseEventChars]
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_append]; dsimp only
    have hq : parseQuotedChars (quoteChars path.toList) = some (path.toList, []) := by
      simpa using parseQuotedChars_quote path []
    rw [hq]; dsimp only
    simp [String.ofList_toList]
  | commandRun cmd code outH =>
    simp only [renderEventChars, parseEventChars, List.append_assoc]
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseIntChars_intToChars _ _ (by simp [isAsciiDigit])]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_self]; dsimp only
    simp [String.ofList_toList]
  | networkCall host port bytes =>
    simp only [renderEventChars, parseEventChars, List.append_assoc]
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseNatChars_natToChars _ _ (by simp [isAsciiDigit])]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseNatChars_natToChars _ _ (by simp [isAsciiDigit])]; dsimp only
    rw [expectPrefix_self]; dsimp only
    simp [String.ofList_toList]
  | testRun suite passed failed =>
    simp only [renderEventChars, parseEventChars, List.append_assoc]
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseNatChars_natToChars _ _ (by simp [isAsciiDigit])]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseNatChars_natToChars _ _ (by simp [isAsciiDigit])]; dsimp only
    rw [expectPrefix_self]; dsimp only
    simp [String.ofList_toList]
  | secretDetected loc pat =>
    simp only [renderEventChars, parseEventChars, List.append_assoc]
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_none_of_mismatch _ _ _ (by decide)]; dsimp only
    rw [expectPrefix_append]; dsimp only
    rw [parseQuotedChars_quote]; dsimp only
    rw [expectPrefix_append]; dsimp only
    have hq : parseQuotedChars (quoteChars loc.toList) = some (loc.toList, []) := by
      simpa using parseQuotedChars_quote loc []
    rw [hq]; dsimp only
    simp [String.ofList_toList]

/-- TOTAL ANTI-SPOOFING INJECTIVITY THEOREM:
    Two `ActionEvent`s produce the same plain-English line IF AND ONLY IF they are identical! -/
theorem renderEvent_injective (e1 e2 : ActionEvent)
    (h : renderEvent e1 = renderEvent e2) : e1 = e2 := by
  have h1 := parseRenderedEvent_renderEvent e1
  have h2 := parseRenderedEvent_renderEvent e2
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- TOTAL TRACE RECEIPT INJECTIVITY THEOREM:
    Two execution histories produce the same plain-English receipt IF AND ONLY IF they are identical! -/
theorem renderTraceReceipt_injective (t1 t2 : Trace)
    (h : renderTraceReceipt t1 = renderTraceReceipt t2) : t1 = t2 := by
  induction t1 generalizing t2 with
  | nil =>
    cases t2 with
    | nil => rfl
    | cons _ _ => simp [renderTraceReceipt] at h
  | cons e1 r1 ih =>
    cases t2 with
    | nil => simp [renderTraceReceipt] at h
    | cons e2 r2 =>
      simp only [renderTraceReceipt, List.map_cons, List.cons.injEq] at h
      rw [renderEvent_injective e1 e2 h.1, ih r2 h.2]

theorem renderTraceReceipt_complete (t : Trace) :
    (renderTraceReceipt t).length = t.length := by
  simp [renderTraceReceipt]

theorem renderTraceReceipt_correspondence (t : Trace) (i : Nat) (hi : i < t.length) :
    (renderTraceReceipt t)[i]'(by simpa [renderTraceReceipt] using hi) = renderEvent (t[i]'hi) := by
  simp [renderTraceReceipt]

theorem explainViolation_none_iff_holds (t : Trace) (c : Claim) :
    explainViolation t c = none ↔ ClaimHolds t c := by
  unfold explainViolation
  cases h : checkClaim t c with
  | true =>
    simp only [↓reduceIte, true_iff]
    exact checkClaim_sound t c h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ ClaimHolds t c := by
      intro holds
      have htrue := checkClaim_complete t c holds
      rw [h] at htrue
      contradiction
    constructor
    · intro hnone
      exfalso
      cases c with
      | onlyTouchedDir d =>
        cases hfind : t.find? (eventEscapesDir d) <;> simp [hfind] at hnone
      | zeroNetworkCalls =>
        cases hfind : t.find? isNetworkEvent <;> simp [hfind] at hnone
      | allowedHosts hosts =>
        cases hfind : t.find? (networkEventDisallowed hosts) <;> simp [hfind] at hnone
      | zeroFilesDeleted =>
        cases hfind : t.find? isDeleteEvent <;> simp [hfind] at hnone
      | zeroSecretsExposed =>
        cases hfind : t.find? isSecretEvent <;> simp [hfind] at hnone
      | maxFilesModified lim => simp at hnone
      | createdFile p => simp at hnone
      | commandSucceeded cmd => simp at hnone
      | allTestsPassed m =>
        by_cases ha : (!t.any isTestEvent) = true
        · simp [ha] at hnone
        · by_cases hg : (!allSuitesPassing t) = true <;> simp [ha, hg] at hnone
      | exactActionCount n => simp at hnone
    · intro holds
      exact absurd holds hnot

end Vouch
