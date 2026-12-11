/-
  Vouch.Chain
  Cryptographic SHA-256 hash-chain verification for tamper-evident execution traces,
  with Lean 4 kernel theorems proving:
    1. `verifyChainAux_iff_valid`: exact equivalence between executable checker and `ChainValid`.
    2. `findChainTamper_none_iff_verifyChain`: diagnostic locator agrees 100% with verifier.
    3. `verifyChain_rejects_*`: anti-tampering guarantees on bad hash, deleted head, broken link.
    4. `canonicalEventPayload_injective` & `computeEntryPreimage_injective`: universal mathematical
       proof that NO two distinct `(prevHash, seq, ActionEvent)` tuples can ever produce the same
       `vd-v2` SHA-256 preimage (`vd-v2|{len}:{prevHash}|{seq}|{payload}`).
    5. `verifyChain_append`, `verifyChain_append_sound`, `chainHead_append`, and
       `findChainTamper_append_of_valid_prefix`: proved O(delta) incremental chain suffix
       verification matching full-history verification from genesis.
-/
import Vouch.Types
import Vouch.Sha256

namespace Vouch

/-! ### Total Pure-Lean Base-10 & Prefix Framing Helpers (Zero C FFI) -/

private def chainDigitChar (d : Nat) : Char :=
  Char.ofNat (48 + d)

private def chainNatToDigitsAux (fuel n : Nat) (acc : List Char) : List Char :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    let d := chainDigitChar (n % 10)
    if n < 10 then d :: acc
    else chainNatToDigitsAux f (n / 10) (d :: acc)

private def chainNatToChars (n : Nat) : List Char :=
  chainNatToDigitsAux (n + 1) n []

private def chainIntToChars (z : Int) : List Char :=
  match z with
  | .ofNat n => chainNatToChars n
  | .negSucc n => '-' :: chainNatToChars (n + 1)

private def chainIsAsciiDigit (c : Char) : Bool :=
  '0' ≤ c && c ≤ '9'

private def chainParseNatDigits (acc : Nat) : List Char → Nat × List Char
  | c :: rest =>
    if chainIsAsciiDigit c then
      chainParseNatDigits (acc * 10 + (c.toNat - 48)) rest
    else
      (acc, c :: rest)
  | [] => (acc, [])

private def chainParseNatChars : List Char → Option (Nat × List Char)
  | c :: rest =>
    if chainIsAsciiDigit c then
      some (chainParseNatDigits (c.toNat - 48) rest)
    else none
  | [] => none

private def chainParseIntChars : List Char → Option (Int × List Char)
  | [] => none
  | c :: rest =>
    if c == '-' then
      match chainParseNatChars rest with
      | some (n, rem) => if n > 0 then some (Int.negSucc (n - 1), rem) else none
      | none => none
    else
      match chainParseNatChars (c :: rest) with
      | some (n, rem) => some (Int.ofNat n, rem)
      | none => none

private def chainExpectPrefix : List Char → List Char → Option (List Char)
  | [], cs => some cs
  | p :: ps, c :: cs => if p == c then chainExpectPrefix ps cs else none
  | _ :: _, [] => none

private def chainHasPrefixMismatch : List Char → List Char → Bool
  | p :: ps, c :: cs => if p == c then chainHasPrefixMismatch ps cs else true
  | _, _ => false

private def chainExpectChar (expected : Char) : List Char → Option (List Char)
  | c :: rest => if c == expected then some rest else none
  | [] => none

/-! ### Canonical Length-Prefixed `vd-v2` Preimage Encoder & Exact Inverse Parser -/

/-- Length-prefixed canonical string encoding `{s.toList.length}:{s}` (prefix-free for ALL strings,
    including arbitrary `|`, `:`, `\n`, `\0`, and multi-byte UTF-8). -/
def lenPrefixedChars (s : String) : List Char :=
  chainNatToChars s.toList.length ++ ':' :: s.toList

/-- Total inverse parser for `lenPrefixedChars`. -/
def parseLenPrefixedChars (cs : List Char) : Option (String × List Char) :=
  match chainParseNatChars cs with
  | some (n, ':' :: rest) =>
    if rest.length ≥ n then
      some (String.ofList (rest.take n), rest.drop n)
    else none
  | _ => none

/-- Deterministic canonical preimage character list for an `ActionEvent`
    (bit-for-bit identical to the runtime MCP server's `vd-v2` payload encoding). -/
def canonicalEventPayloadChars : ActionEvent → List Char
  | .fileCreated path sha bytes =>
      "fileCreated|".toList ++ lenPrefixedChars path ++
      '|' :: (lenPrefixedChars sha ++ '|' :: chainNatToChars bytes)
  | .fileEdited path oldH newH =>
      "fileEdited|".toList ++ lenPrefixedChars path ++
      '|' :: (lenPrefixedChars oldH ++ '|' :: lenPrefixedChars newH)
  | .fileDeleted path =>
      "fileDeleted|".toList ++ lenPrefixedChars path
  | .commandRun cmd code outH =>
      "commandRun|".toList ++ lenPrefixedChars cmd ++
      '|' :: (chainIntToChars code ++ '|' :: lenPrefixedChars outH)
  | .networkCall host port bytes =>
      "networkCall|".toList ++ lenPrefixedChars host ++
      '|' :: (chainNatToChars port ++ '|' :: chainNatToChars bytes)
  | .testRun suite passed failed =>
      "testRun|".toList ++ lenPrefixedChars suite ++
      '|' :: (chainNatToChars passed ++ '|' :: chainNatToChars failed)
  | .secretDetected loc pat =>
      "secretDetected|".toList ++ lenPrefixedChars loc ++
      '|' :: lenPrefixedChars pat

/-- Zero-copy runtime length-prefixed string encoding `{s.length}:{s}` (avoids `s.toList` allocation). -/
def lenPrefixed (s : String) : String :=
  String.ofList (chainNatToChars s.length) ++ ":" ++ s

/-- Fast zero-copy runtime canonical preimage for an `ActionEvent` (proved identical to
    `String.ofList (canonicalEventPayloadChars e)` via `canonicalEventPayload_eq_ofList`). -/
def canonicalEventPayload : ActionEvent → String
  | .fileCreated path sha bytes =>
      "fileCreated|" ++ lenPrefixed path ++ "|" ++ lenPrefixed sha ++ "|" ++
      String.ofList (chainNatToChars bytes)
  | .fileEdited path oldH newH =>
      "fileEdited|" ++ lenPrefixed path ++ "|" ++ lenPrefixed oldH ++ "|" ++ lenPrefixed newH
  | .fileDeleted path =>
      "fileDeleted|" ++ lenPrefixed path
  | .commandRun cmd code outH =>
      "commandRun|" ++ lenPrefixed cmd ++ "|" ++ String.ofList (chainIntToChars code) ++ "|" ++
      lenPrefixed outH
  | .networkCall host port bytes =>
      "networkCall|" ++ lenPrefixed host ++ "|" ++ String.ofList (chainNatToChars port) ++ "|" ++
      String.ofList (chainNatToChars bytes)
  | .testRun suite passed failed =>
      "testRun|" ++ lenPrefixed suite ++ "|" ++ String.ofList (chainNatToChars passed) ++ "|" ++
      String.ofList (chainNatToChars failed)
  | .secretDetected loc pat =>
      "secretDetected|" ++ lenPrefixed loc ++ "|" ++ lenPrefixed pat

/-- Exact total inverse parser for `canonicalEventPayloadChars`. -/
def parseCanonicalEventPayloadChars (cs : List Char) : Option ActionEvent :=
  match chainExpectPrefix "fileCreated|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (path, r2) =>
      match chainExpectChar '|' r2 with
      | some r3 =>
        match parseLenPrefixedChars r3 with
        | some (sha, r4) =>
          match chainExpectChar '|' r4 with
          | some r5 =>
            match chainParseNatChars r5 with
            | some (bytes, []) => some (.fileCreated path sha bytes)
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none =>
  match chainExpectPrefix "fileEdited|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (path, r2) =>
      match chainExpectChar '|' r2 with
      | some r3 =>
        match parseLenPrefixedChars r3 with
        | some (oldH, r4) =>
          match chainExpectChar '|' r4 with
          | some r5 =>
            match parseLenPrefixedChars r5 with
            | some (newH, []) => some (.fileEdited path oldH newH)
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none =>
  match chainExpectPrefix "fileDeleted|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (path, []) => some (.fileDeleted path)
    | _ => none
  | none =>
  match chainExpectPrefix "commandRun|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (cmd, r2) =>
      match chainExpectChar '|' r2 with
      | some r3 =>
        match chainParseIntChars r3 with
        | some (code, r4) =>
          match chainExpectChar '|' r4 with
          | some r5 =>
            match parseLenPrefixedChars r5 with
            | some (outH, []) => some (.commandRun cmd code outH)
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none =>
  match chainExpectPrefix "networkCall|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (host, r2) =>
      match chainExpectChar '|' r2 with
      | some r3 =>
        match chainParseNatChars r3 with
        | some (port, r4) =>
          match chainExpectChar '|' r4 with
          | some r5 =>
            match chainParseNatChars r5 with
            | some (bytes, []) => some (.networkCall host port bytes)
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none =>
  match chainExpectPrefix "testRun|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (suite, r2) =>
      match chainExpectChar '|' r2 with
      | some r3 =>
        match chainParseNatChars r3 with
        | some (passed, r4) =>
          match chainExpectChar '|' r4 with
          | some r5 =>
            match chainParseNatChars r5 with
            | some (failed, []) => some (.testRun suite passed failed)
            | _ => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none =>
  match chainExpectPrefix "secretDetected|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (loc, r2) =>
      match chainExpectChar '|' r2 with
      | some r3 =>
        match parseLenPrefixedChars r3 with
        | some (pat, []) => some (.secretDetected loc pat)
        | _ => none
      | none => none
    | none => none
  | none => none

/-- Domain-separated, length-prefixed entry preimage char list (`vd-v2|{len}:{prevHash}|{seq}|{payload}`). -/
def computeEntryPreimageChars (prevHash : String) (seq : Nat) (event : ActionEvent) : List Char :=
  "vd-v2|".toList ++ lenPrefixedChars prevHash ++
  '|' :: (chainNatToChars seq ++ '|' :: canonicalEventPayloadChars event)

/-- Fast zero-copy runtime domain-separated, length-prefixed entry preimage preventing
    `prevHash` / `genesis` delimiter-injection collisions across `(prevHash, seq, event)`. -/
def computeEntryPreimage (prevHash : String) (seq : Nat) (event : ActionEvent) : String :=
  "vd-v2|" ++ lenPrefixed prevHash ++ "|" ++ String.ofList (chainNatToChars seq) ++ "|" ++
  canonicalEventPayload event

/-- Exact total inverse parser for `computeEntryPreimageChars`. -/
def parseEntryPreimageChars (cs : List Char) : Option (String × Nat × ActionEvent) :=
  match chainExpectPrefix "vd-v2|".toList cs with
  | some r1 =>
    match parseLenPrefixedChars r1 with
    | some (prevHash, r2) =>
      match chainExpectChar '|' r2 with
      | some r3 =>
        match chainParseNatChars r3 with
        | some (seq, r4) =>
          match chainExpectChar '|' r4 with
          | some r5 =>
            match parseCanonicalEventPayloadChars r5 with
            | some ev => some (prevHash, seq, ev)
            | none => none
          | none => none
        | none => none
      | none => none
    | none => none
  | none => none

/-- Compute the expected SHA-256 entry hash for record `(seq, prevHash, event)`. -/
def computeEntryHash (prevHash : String) (seq : Nat) (event : ActionEvent) : String :=
  Sha256.sha256Hex (computeEntryPreimage prevHash seq event)

/-! ### Hash-Chain Specification, Full & Incremental Suffix Verifiers -/

/-- Inductive ground-truth specification of a valid, untampered hash chain starting from
    `(expectedPrev, expectedSeq)`. -/
inductive ChainValid : String → Nat → List TraceRecord → Prop where
  | nil (prev : String) (seq : Nat) : ChainValid prev seq []
  | cons (prev : String) (seq : Nat) (r : TraceRecord) (rest : List TraceRecord)
      (hSeq  : r.seq = seq)
      (hPrev : r.prevHash = prev)
      (hHash : r.entryHash = computeEntryHash prev seq r.event)
      (hRest : ChainValid r.entryHash (seq + 1) rest) :
      ChainValid prev seq (r :: rest)

/-- Executable hash-chain verifier over `records` starting at `(expectedPrev, expectedSeq)`. -/
def verifyChainAux (expectedPrev : String) (expectedSeq : Nat) : List TraceRecord → Bool
  | [] => true
  | r :: rest =>
      (r.seq == expectedSeq) &&
      (r.prevHash == expectedPrev) &&
      (r.entryHash == computeEntryHash expectedPrev expectedSeq r.event) &&
      verifyChainAux r.entryHash (expectedSeq + 1) rest

/-- Top-level executable chain verifier starting from session `genesis` hash at sequence `0`. -/
def verifyChain (genesis : String) (records : List TraceRecord) : Bool :=
  verifyChainAux genesis 0 records

/-- Incremental O(|delta|) chain suffix verifier: given an already-verified prefix of length
    `prefixLen` ending at `prefixHead`, verifies ONLY the newly appended suffix `delta`. -/
def verifyChainSuffix (prefixHead : String) (prefixLen : Nat) (delta : List TraceRecord) : Bool :=
  verifyChainAux prefixHead prefixLen delta

/-- Compute the final chain head hash (equals `genesis` when empty). -/
def chainHead (genesis : String) : List TraceRecord → String
  | [] => genesis
  | r :: rest => chainHead r.entryHash rest

/-- Locate the first tampered record index and reason, if any. -/
def findChainTamperAux (expectedPrev : String) (expectedSeq : Nat) : List TraceRecord → Option String
  | [] => none
  | r :: rest =>
      if r.seq != expectedSeq then
        some s!"Sequence gap/tamper at index {expectedSeq}: found seq={r.seq}"
      else if r.prevHash != expectedPrev then
        some s!"Broken prevHash link at seq={expectedSeq}: expected {expectedPrev}, found {r.prevHash}"
      else
        let expectedHash := computeEntryHash expectedPrev expectedSeq r.event
        if r.entryHash != expectedHash then
          some s!"SHA-256 hash mismatch at seq={expectedSeq}: expected {expectedHash}, found {r.entryHash}"
        else
          findChainTamperAux r.entryHash (expectedSeq + 1) rest

def findChainTamper (genesis : String) (records : List TraceRecord) : Option String :=
  findChainTamperAux genesis 0 records

/-- Incremental O(|delta|) diagnostic tamper locator for newly appended records after a verified prefix. -/
def findChainTamperSuffix (prefixHead : String) (prefixLen : Nat) (delta : List TraceRecord) : Option String :=
  findChainTamperAux prefixHead prefixLen delta

/-! ### Private Round-Trip Lemmas for Pure-Lean Encoders -/

private theorem chainExpectPrefix_append (pref rest : List Char) :
    chainExpectPrefix pref (pref ++ rest) = some rest := by
  induction pref with
  | nil => rfl
  | cons c ps ih => simp [chainExpectPrefix, ih]

private theorem chainExpectPrefix_none_of_mismatch (p1 p2 rest : List Char)
    (h : chainHasPrefixMismatch p1 p2 = true) :
    chainExpectPrefix p1 (p2 ++ rest) = none := by
  induction p1 generalizing p2 with
  | nil => simp [chainHasPrefixMismatch] at h
  | cons a as ih =>
    cases p2 with
    | nil => simp [chainHasPrefixMismatch] at h
    | cons b bs =>
      simp only [chainHasPrefixMismatch] at h
      simp only [List.cons_append, chainExpectPrefix]
      by_cases hab : (a == b) = true
      · simp only [hab, ↓reduceIte] at h ⊢
        exact ih bs h
      · simp [hab]

private theorem chainIsAsciiDigit_digitChar (d : Nat) (hd : d < 10) :
    chainIsAsciiDigit (chainDigitChar d) = true := by
  have hcase : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem chainDigitChar_toNat (d : Nat) (hd : d < 10) :
    (chainDigitChar d).toNat - 48 = d := by
  have hcase : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 9 := by omega
  rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem chainParseNatDigits_append_nonDigit (ds rest : List Char) (acc : Nat)
    (hds : ∀ c ∈ ds, chainIsAsciiDigit c = true)
    (hrest : match rest with | [] => True | c :: _ => chainIsAsciiDigit c = false) :
    (chainParseNatDigits acc (ds ++ rest)).2 = rest ∧
    (chainParseNatDigits acc (ds ++ rest)).1 =
      ds.foldl (fun a c => a * 10 + (c.toNat - 48)) acc := by
  induction ds generalizing acc with
  | nil =>
    cases rest with
    | nil => simp [chainParseNatDigits]
    | cons r rs =>
      simp only [List.nil_append, List.foldl_nil, chainParseNatDigits]
      simp only at hrest
      simp [hrest]
  | cons d tail ih =>
    have hd : chainIsAsciiDigit d = true := hds d (by simp)
    have htail : ∀ c ∈ tail, chainIsAsciiDigit c = true := fun c hc => hds c (List.mem_cons_of_mem d hc)
    simp only [List.cons_append, chainParseNatDigits, hd, ↓reduceIte, List.foldl_cons]
    exact ih (acc * 10 + (d.toNat - 48)) htail

private theorem chainNatToDigitsAux_spec (fuel n : Nat) (acc : List Char) (hf : n < fuel) :
    (∀ c ∈ acc, chainIsAsciiDigit c = true) →
    (∀ c ∈ chainNatToDigitsAux fuel n acc, chainIsAsciiDigit c = true) ∧
    (chainNatToDigitsAux fuel n acc).length ≥ 1 ∧
    (chainNatToDigitsAux fuel n acc).foldl (fun a c => a * 10 + (c.toNat - 48)) 0 =
      acc.foldl (fun a c => a * 10 + (c.toNat - 48)) n := by
  induction fuel generalizing n acc with
  | zero => omega
  | succ f ih =>
    intro hacc
    unfold chainNatToDigitsAux
    have hd : n % 10 < 10 := Nat.mod_lt n (by omega)
    have hdc : chainIsAsciiDigit (chainDigitChar (n % 10)) = true := chainIsAsciiDigit_digitChar _ hd
    have hdn : (chainDigitChar (n % 10)).toNat - 48 = n % 10 := chainDigitChar_toNat _ hd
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
      have hacc' : ∀ c ∈ chainDigitChar (n % 10) :: acc, chainIsAsciiDigit c = true := by
        intro c hc
        cases List.mem_cons.mp hc with
        | inl h => subst h; exact hdc
        | inr h => exact hacc c h
      have ⟨h1, h2, h3⟩ := ih (n / 10) (chainDigitChar (n % 10) :: acc) hdiv hacc'
      refine ⟨h1, h2, ?_⟩
      rw [h3]
      simp only [List.foldl_cons, hdn]
      have hdivmod : (n / 10) * 10 + n % 10 = n := by omega
      rw [hdivmod]

private theorem chainParseNatChars_roundtrip (n : Nat) (rest : List Char)
    (hrest : match rest with | [] => True | c :: _ => chainIsAsciiDigit c = false) :
    chainParseNatChars (chainNatToChars n ++ rest) = some (n, rest) := by
  have ⟨hdig, hlen, hval⟩ := chainNatToDigitsAux_spec (n + 1) n [] (Nat.lt_succ_self n) (by simp)
  change ∀ c ∈ chainNatToChars n, chainIsAsciiDigit c = true at hdig
  change (chainNatToChars n).length ≥ 1 at hlen
  change (chainNatToChars n).foldl (fun a c => a * 10 + (c.toNat - 48)) 0 = n at hval
  cases hds : chainNatToChars n with
  | nil => rw [hds] at hlen; simp at hlen
  | cons d tail =>
    rw [hds] at hdig hval
    have hd : chainIsAsciiDigit d = true := hdig d (by simp)
    have htail : ∀ c ∈ tail, chainIsAsciiDigit c = true := fun c hc => hdig c (List.mem_cons_of_mem d hc)
    simp only [List.cons_append, chainParseNatChars, hd, ↓reduceIte]
    have ⟨hrem, hnum⟩ := chainParseNatDigits_append_nonDigit tail rest (d.toNat - 48) htail hrest
    have hnum0 : tail.foldl (fun a c => a * 10 + (c.toNat - 48)) (d.toNat - 48) = n := by
      simpa [List.foldl_cons] using hval
    rw [hnum0] at hnum
    cases hp : chainParseNatDigits (d.toNat - 48) (tail ++ rest) with
    | mk v r =>
      rw [hp] at hrem hnum
      simp only at hrem hnum
      subst hrem; subst hnum
      rfl

private theorem chainParseIntChars_roundtrip (z : Int) (rest : List Char)
    (hrest : match rest with | [] => True | c :: _ => chainIsAsciiDigit c = false) :
    chainParseIntChars (chainIntToChars z ++ rest) = some (z, rest) := by
  cases z with
  | ofNat n =>
    unfold chainIntToChars
    dsimp only
    have ⟨hdig, hlen, _⟩ := chainNatToDigitsAux_spec (n + 1) n [] (Nat.lt_succ_self n) (by simp)
    change ∀ c ∈ chainNatToChars n, chainIsAsciiDigit c = true at hdig
    change (chainNatToChars n).length ≥ 1 at hlen
    have hparse := chainParseNatChars_roundtrip n rest hrest
    cases hds : chainNatToChars n with
    | nil => rw [hds] at hlen; simp at hlen
    | cons d tail =>
      have hd : chainIsAsciiDigit d = true := hdig d (by rw [hds]; simp)
      have hne : (d == '-') = false := by
        apply beq_false_of_ne
        intro heq; subst heq; simp [chainIsAsciiDigit] at hd
      rw [hds] at hparse
      simp only [List.cons_append] at hparse
      simp only [List.cons_append, chainParseIntChars, hne, Bool.false_eq_true, ↓reduceIte, hparse]
  | negSucc n =>
    simp only [chainIntToChars, List.cons_append, chainParseIntChars, beq_self_eq_true, ↓reduceIte]
    rw [chainParseNatChars_roundtrip (n + 1) rest hrest]
    simp

/-! ### Kernel-Checked Cryptographic Preimage Injectivity Theorems -/

/-- Exact round-trip proof for length-prefixed framing `{len}:{s}` over ALL strings
    (immune to arbitrary `|`, `:`, control characters, or UTF-8 content). -/
theorem parseLenPrefixedChars_roundtrip (s : String) (rest : List Char) :
    parseLenPrefixedChars (lenPrefixedChars s ++ rest) = some (s, rest) := by
  unfold lenPrefixedChars parseLenPrefixedChars
  rw [List.append_assoc, List.cons_append]
  have hcolon : chainIsAsciiDigit ':' = false := by decide
  rw [chainParseNatChars_roundtrip s.toList.length (':' :: (s.toList ++ rest)) hcolon]
  have hlen : (s.toList ++ rest).length ≥ s.toList.length := by
    simp only [List.length_append]
    omega
  simp only [hlen, ↓reduceIte, List.take_left, List.drop_left, String.ofList_toList]

/-- Exact round-trip proof for `canonicalEventPayloadChars` across ALL 7 `ActionEvent` constructors. -/
theorem parseCanonicalEventPayloadChars_roundtrip (e : ActionEvent) :
    parseCanonicalEventPayloadChars (canonicalEventPayloadChars e) = some e := by
  have hpipe : chainIsAsciiDigit '|' = false := by decide
  cases e with
  | fileCreated path sha bytes =>
    unfold canonicalEventPayloadChars parseCanonicalEventPayloadChars
    simp only [List.append_assoc, chainExpectPrefix_append]
    rw [parseLenPrefixedChars_roundtrip path]
    simp only [chainExpectChar, beq_self_eq_true, ↓reduceIte]
    rw [parseLenPrefixedChars_roundtrip sha]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hnat := chainParseNatChars_roundtrip bytes [] trivial
    rw [List.append_nil] at hnat
    rw [hnat]
  | fileEdited path oldH newH =>
    unfold canonicalEventPayloadChars parseCanonicalEventPayloadChars
    have hne1 : chainHasPrefixMismatch "fileCreated|".toList "fileEdited|".toList = true := by decide
    simp only [List.append_assoc, chainExpectPrefix_none_of_mismatch _ _ _ hne1, chainExpectPrefix_append]
    rw [parseLenPrefixedChars_roundtrip path]
    simp only [chainExpectChar, beq_self_eq_true, ↓reduceIte]
    rw [parseLenPrefixedChars_roundtrip oldH]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hlast := parseLenPrefixedChars_roundtrip newH []
    rw [List.append_nil] at hlast
    rw [hlast]
  | fileDeleted path =>
    unfold canonicalEventPayloadChars parseCanonicalEventPayloadChars
    have hne1 : chainHasPrefixMismatch "fileCreated|".toList "fileDeleted|".toList = true := by decide
    have hne2 : chainHasPrefixMismatch "fileEdited|".toList "fileDeleted|".toList = true := by decide
    simp only [chainExpectPrefix_none_of_mismatch _ _ _ hne1,
               chainExpectPrefix_none_of_mismatch _ _ _ hne2,
               chainExpectPrefix_append]
    have hlast := parseLenPrefixedChars_roundtrip path []
    rw [List.append_nil] at hlast
    rw [hlast]
  | commandRun cmd code outH =>
    unfold canonicalEventPayloadChars parseCanonicalEventPayloadChars
    have hne1 : chainHasPrefixMismatch "fileCreated|".toList "commandRun|".toList = true := by decide
    have hne2 : chainHasPrefixMismatch "fileEdited|".toList "commandRun|".toList = true := by decide
    have hne3 : chainHasPrefixMismatch "fileDeleted|".toList "commandRun|".toList = true := by decide
    simp only [List.append_assoc,
               chainExpectPrefix_none_of_mismatch _ _ _ hne1,
               chainExpectPrefix_none_of_mismatch _ _ _ hne2,
               chainExpectPrefix_none_of_mismatch _ _ _ hne3,
               chainExpectPrefix_append]
    rw [parseLenPrefixedChars_roundtrip cmd]
    simp only [chainExpectChar, beq_self_eq_true, ↓reduceIte]
    rw [chainParseIntChars_roundtrip code ('|' :: lenPrefixedChars outH) hpipe]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hlast := parseLenPrefixedChars_roundtrip outH []
    rw [List.append_nil] at hlast
    rw [hlast]
  | networkCall host port bytes =>
    unfold canonicalEventPayloadChars parseCanonicalEventPayloadChars
    have hne1 : chainHasPrefixMismatch "fileCreated|".toList "networkCall|".toList = true := by decide
    have hne2 : chainHasPrefixMismatch "fileEdited|".toList "networkCall|".toList = true := by decide
    have hne3 : chainHasPrefixMismatch "fileDeleted|".toList "networkCall|".toList = true := by decide
    have hne4 : chainHasPrefixMismatch "commandRun|".toList "networkCall|".toList = true := by decide
    simp only [List.append_assoc,
               chainExpectPrefix_none_of_mismatch _ _ _ hne1,
               chainExpectPrefix_none_of_mismatch _ _ _ hne2,
               chainExpectPrefix_none_of_mismatch _ _ _ hne3,
               chainExpectPrefix_none_of_mismatch _ _ _ hne4,
               chainExpectPrefix_append]
    rw [parseLenPrefixedChars_roundtrip host]
    simp only [chainExpectChar, beq_self_eq_true, ↓reduceIte]
    rw [chainParseNatChars_roundtrip port ('|' :: chainNatToChars bytes) hpipe]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hnat := chainParseNatChars_roundtrip bytes [] trivial
    rw [List.append_nil] at hnat
    rw [hnat]
  | testRun suite passed failed =>
    unfold canonicalEventPayloadChars parseCanonicalEventPayloadChars
    have hne1 : chainHasPrefixMismatch "fileCreated|".toList "testRun|".toList = true := by decide
    have hne2 : chainHasPrefixMismatch "fileEdited|".toList "testRun|".toList = true := by decide
    have hne3 : chainHasPrefixMismatch "fileDeleted|".toList "testRun|".toList = true := by decide
    have hne4 : chainHasPrefixMismatch "commandRun|".toList "testRun|".toList = true := by decide
    have hne5 : chainHasPrefixMismatch "networkCall|".toList "testRun|".toList = true := by decide
    simp only [List.append_assoc,
               chainExpectPrefix_none_of_mismatch _ _ _ hne1,
               chainExpectPrefix_none_of_mismatch _ _ _ hne2,
               chainExpectPrefix_none_of_mismatch _ _ _ hne3,
               chainExpectPrefix_none_of_mismatch _ _ _ hne4,
               chainExpectPrefix_none_of_mismatch _ _ _ hne5,
               chainExpectPrefix_append]
    rw [parseLenPrefixedChars_roundtrip suite]
    simp only [chainExpectChar, beq_self_eq_true, ↓reduceIte]
    rw [chainParseNatChars_roundtrip passed ('|' :: chainNatToChars failed) hpipe]
    simp only [beq_self_eq_true, ↓reduceIte]
    have hnat := chainParseNatChars_roundtrip failed [] trivial
    rw [List.append_nil] at hnat
    rw [hnat]
  | secretDetected loc pat =>
    unfold canonicalEventPayloadChars parseCanonicalEventPayloadChars
    have hne1 : chainHasPrefixMismatch "fileCreated|".toList "secretDetected|".toList = true := by decide
    have hne2 : chainHasPrefixMismatch "fileEdited|".toList "secretDetected|".toList = true := by decide
    have hne3 : chainHasPrefixMismatch "fileDeleted|".toList "secretDetected|".toList = true := by decide
    have hne4 : chainHasPrefixMismatch "commandRun|".toList "secretDetected|".toList = true := by decide
    have hne5 : chainHasPrefixMismatch "networkCall|".toList "secretDetected|".toList = true := by decide
    have hne6 : chainHasPrefixMismatch "testRun|".toList "secretDetected|".toList = true := by decide
    simp only [List.append_assoc,
               chainExpectPrefix_none_of_mismatch _ _ _ hne1,
               chainExpectPrefix_none_of_mismatch _ _ _ hne2,
               chainExpectPrefix_none_of_mismatch _ _ _ hne3,
               chainExpectPrefix_none_of_mismatch _ _ _ hne4,
               chainExpectPrefix_none_of_mismatch _ _ _ hne5,
               chainExpectPrefix_none_of_mismatch _ _ _ hne6,
               chainExpectPrefix_append]
    rw [parseLenPrefixedChars_roundtrip loc]
    simp only [chainExpectChar, beq_self_eq_true, ↓reduceIte]
    have hlast := parseLenPrefixedChars_roundtrip pat []
    rw [List.append_nil] at hlast
    rw [hlast]

/-- Runtime `lenPrefixed` equals its specification `String.ofList (lenPrefixedChars s)`. -/
theorem lenPrefixed_eq_ofList (s : String) :
    lenPrefixed s = String.ofList (lenPrefixedChars s) := by
  have h : (lenPrefixed s).toList = lenPrefixedChars s := by
    simp only [lenPrefixed, lenPrefixedChars, String.toList_append, String.toList_ofList,
               String.length_toList, List.append_assoc]
    rfl
  rw [← h, String.ofList_toList]

/-- Runtime `canonicalEventPayload` equals `String.ofList (canonicalEventPayloadChars e)`. -/
theorem canonicalEventPayload_eq_ofList (e : ActionEvent) :
    canonicalEventPayload e = String.ofList (canonicalEventPayloadChars e) := by
  have h : (canonicalEventPayload e).toList = canonicalEventPayloadChars e := by
    cases e <;>
      simp only [canonicalEventPayload, canonicalEventPayloadChars, lenPrefixed_eq_ofList,
                 String.toList_append, String.toList_ofList, List.append_assoc] <;>
      rfl
  rw [← h, String.ofList_toList]

/-- Runtime `computeEntryPreimage` equals `String.ofList (computeEntryPreimageChars prevHash seq event)`. -/
theorem computeEntryPreimage_eq_ofList (prevHash : String) (seq : Nat) (event : ActionEvent) :
    computeEntryPreimage prevHash seq event =
      String.ofList (computeEntryPreimageChars prevHash seq event) := by
  have h : (computeEntryPreimage prevHash seq event).toList =
      computeEntryPreimageChars prevHash seq event := by
    simp only [computeEntryPreimage, computeEntryPreimageChars, lenPrefixed_eq_ofList,
               canonicalEventPayload_eq_ofList, String.toList_append, String.toList_ofList,
               List.append_assoc]
    rfl
  rw [← h, String.ofList_toList]

/-- Universal Payload Injectivity: NO two distinct `ActionEvent`s can ever serialize to the
    same canonical payload string (mathematically rules out all delimiter & field-boundary collisions). -/
theorem canonicalEventPayload_injective (e1 e2 : ActionEvent)
    (h : canonicalEventPayload e1 = canonicalEventPayload e2) :
    e1 = e2 := by
  rw [canonicalEventPayload_eq_ofList, canonicalEventPayload_eq_ofList] at h
  have hchars : canonicalEventPayloadChars e1 = canonicalEventPayloadChars e2 := by
    have hlist := congrArg String.toList h
    simpa [String.toList_ofList] using hlist
  have hp1 := parseCanonicalEventPayloadChars_roundtrip e1
  have hp2 := parseCanonicalEventPayloadChars_roundtrip e2
  rw [hchars] at hp1
  rw [hp1] at hp2
  exact Option.some.inj hp2

/-- Exact round-trip proof for the full `vd-v2` SHA-256 entry preimage over `(prevHash, seq, event)`. -/
theorem parseEntryPreimageChars_roundtrip (prevHash : String) (seq : Nat) (event : ActionEvent) :
    parseEntryPreimageChars (computeEntryPreimageChars prevHash seq event) =
      some (prevHash, seq, event) := by
  have hpipe : chainIsAsciiDigit '|' = false := by decide
  unfold computeEntryPreimageChars parseEntryPreimageChars
  simp only [List.append_assoc, chainExpectPrefix_append]
  rw [parseLenPrefixedChars_roundtrip prevHash]
  simp only [chainExpectChar, beq_self_eq_true, ↓reduceIte]
  rw [chainParseNatChars_roundtrip seq ('|' :: canonicalEventPayloadChars event) hpipe]
  simp only [beq_self_eq_true, ↓reduceIte]
  rw [parseCanonicalEventPayloadChars_roundtrip event]

/-- Universal `vd-v2` Preimage Injectivity: if two `(prevHash, seq, ActionEvent)` triples
    produce the same SHA-256 preimage string, all three components are provably equal. -/
theorem computeEntryPreimage_injective
    (p1 p2 : String) (s1 s2 : Nat) (e1 e2 : ActionEvent)
    (h : computeEntryPreimage p1 s1 e1 = computeEntryPreimage p2 s2 e2) :
    p1 = p2 ∧ s1 = s2 ∧ e1 = e2 := by
  rw [computeEntryPreimage_eq_ofList, computeEntryPreimage_eq_ofList] at h
  have hchars : computeEntryPreimageChars p1 s1 e1 = computeEntryPreimageChars p2 s2 e2 := by
    have hlist := congrArg String.toList h
    simpa [String.toList_ofList] using hlist
  have hp1 := parseEntryPreimageChars_roundtrip p1 s1 e1
  have hp2 := parseEntryPreimageChars_roundtrip p2 s2 e2
  rw [hchars] at hp1
  rw [hp1] at hp2
  have htuple := Option.some.inj hp2.symm
  cases htuple
  exact ⟨rfl, rfl, rfl⟩

/-- Contrapositive domain separation: any difference in `prevHash`, `seq`, or `event`
    guarantees strictly distinct `vd-v2` SHA-256 preimages. -/
theorem computeEntryPreimage_ne_of_ne
    (p1 p2 : String) (s1 s2 : Nat) (e1 e2 : ActionEvent)
    (hne : p1 ≠ p2 ∨ s1 ≠ s2 ∨ e1 ≠ e2) :
    computeEntryPreimage p1 s1 e1 ≠ computeEntryPreimage p2 s2 e2 := by
  intro heq
  have ⟨hp, hs, he⟩ := computeEntryPreimage_injective p1 p2 s1 s2 e1 e2 heq
  rcases hne with h1 | h2 | h3
  · exact h1 hp
  · exact h2 hs
  · exact h3 he

/-! ### Kernel-Checked Anti-Tampering & Incremental Suffix Verification Theorems -/

/-- Exact Soundness & Completeness of the SHA-256 Hash-Chain Verifier. -/
theorem verifyChainAux_iff_valid (prev : String) (seq : Nat) (rs : List TraceRecord) :
    verifyChainAux prev seq rs = true ↔ ChainValid prev seq rs := by
  induction rs generalizing prev seq with
  | nil =>
    constructor
    · intro _; exact ChainValid.nil prev seq
    · intro _; rfl
  | cons r rest ih =>
    constructor
    · intro h
      simp only [verifyChainAux, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨⟨hSeq, hPrev⟩, hHash⟩, hRest⟩
      exact ChainValid.cons prev seq r rest hSeq hPrev hHash ((ih r.entryHash (seq + 1)).mp hRest)
    · intro h
      cases h with
      | cons _ _ _ _ hSeq hPrev hHash hRest =>
        simp only [verifyChainAux, Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨hSeq, hPrev⟩, hHash⟩, (ih r.entryHash (seq + 1)).mpr hRest⟩

/-- Exact agreement between `findChainTamperAux` and `verifyChainAux`. -/
theorem findChainTamperAux_none_iff_verifyChainAux (prev : String) (seq : Nat) (rs : List TraceRecord) :
    findChainTamperAux prev seq rs = none ↔ verifyChainAux prev seq rs = true := by
  induction rs generalizing prev seq with
  | nil => simp [findChainTamperAux, verifyChainAux]
  | cons r rest ih =>
    unfold findChainTamperAux verifyChainAux
    by_cases hSeq : r.seq = seq
    · by_cases hPrev : r.prevHash = prev
      · by_cases hHash : r.entryHash = computeEntryHash prev seq r.event
        · simp [hSeq, hPrev, hHash, ih]
        · simp [hSeq, hPrev, hHash]
      · simp [hSeq, hPrev]
    · simp [hSeq]

/-- Diagnostic tamper locator returns `none` IF AND ONLY IF `verifyChain` returns `true`. -/
theorem findChainTamper_none_iff_verifyChain (genesis : String) (rs : List TraceRecord) :
    findChainTamper genesis rs = none ↔ verifyChain genesis rs = true :=
  findChainTamperAux_none_iff_verifyChainAux genesis 0 rs

/-- Top-level chain verification soundness: `verifyChain g rs = true → ChainValid g 0 rs`. -/
theorem verifyChain_sound (genesis : String) (rs : List TraceRecord)
    (h : verifyChain genesis rs = true) :
    ChainValid genesis 0 rs :=
  (verifyChainAux_iff_valid genesis 0 rs).mp h

/-- Compositional chain head: the head of `xs ++ ys` equals advancing from `chainHead genesis xs`
    across `ys`. -/
theorem chainHead_append (genesis : String) (xs ys : List TraceRecord) :
    chainHead genesis (xs ++ ys) = chainHead (chainHead genesis xs) ys := by
  induction xs generalizing genesis with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.cons_append, chainHead]
    exact ih r.entryHash

/-- Compositional chain verification over concatenated segments `xs ++ ys`. -/
theorem verifyChainAux_append (prev : String) (seq : Nat) (xs ys : List TraceRecord) :
    verifyChainAux prev seq (xs ++ ys) =
      (verifyChainAux prev seq xs && verifyChainAux (chainHead prev xs) (seq + xs.length) ys) := by
  induction xs generalizing prev seq with
  | nil => simp [verifyChainAux, chainHead]
  | cons r rest ih =>
    simp only [List.cons_append, verifyChainAux, chainHead, List.length_cons]
    rw [ih r.entryHash (seq + 1)]
    have hidx : seq + 1 + rest.length = seq + (rest.length + 1) := by omega
    rw [hidx]
    simp only [Bool.and_assoc]

/-- Incremental O(|ys|) Chain Verification Equivalence: verifying `xs ++ ys` from genesis is
    boolean-identical to verifying `xs` once and verifying only the new suffix `ys` from
    `(chainHead genesis xs, xs.length)`. -/
theorem verifyChain_append (genesis : String) (xs ys : List TraceRecord) :
    verifyChain genesis (xs ++ ys) =
      (verifyChain genesis xs && verifyChainSuffix (chainHead genesis xs) xs.length ys) := by
  simpa [verifyChain, verifyChainSuffix, Nat.zero_add] using
    verifyChainAux_append genesis 0 xs ys

/-- Soundness of Incremental Suffix Verification: given a verified prefix `xs` and a verified
    O(|ys|) suffix `ys`, the entire concatenated trace `xs ++ ys` satisfies `ChainValid genesis 0`. -/
theorem verifyChain_append_sound (genesis : String) (xs ys : List TraceRecord)
    (hPrefix : verifyChain genesis xs = true)
    (hSuffix : verifyChainSuffix (chainHead genesis xs) xs.length ys = true) :
    ChainValid genesis 0 (xs ++ ys) := by
  apply verifyChain_sound
  rw [verifyChain_append, hPrefix, hSuffix]
  rfl

/-- Prefix Monotonicity: if `xs ++ ys` is valid, both prefix `xs` and suffix `ys` are valid. -/
theorem verifyChain_prefix_of_append (genesis : String) (xs ys : List TraceRecord)
    (h : verifyChain genesis (xs ++ ys) = true) :
    verifyChain genesis xs = true ∧
    verifyChainSuffix (chainHead genesis xs) xs.length ys = true := by
  rw [verifyChain_append, Bool.and_eq_true] at h
  exact h

/-- Incremental tamper diagnostic equivalence: when prefix `xs` is valid, scanning `xs ++ ys`
    for tampering yields the exact same diagnostic as scanning only suffix `ys`. -/
theorem findChainTamperAux_append_of_valid_prefix (prev : String) (seq : Nat)
    (xs ys : List TraceRecord) (hPrefix : verifyChainAux prev seq xs = true) :
    findChainTamperAux prev seq (xs ++ ys) =
      findChainTamperAux (chainHead prev xs) (seq + xs.length) ys := by
  induction xs generalizing prev seq with
  | nil => simp [chainHead]
  | cons r rest ih =>
    simp only [verifyChainAux, Bool.and_eq_true, beq_iff_eq] at hPrefix
    rcases hPrefix with ⟨⟨⟨hSeq, hPrev⟩, hHash⟩, hRest⟩
    simp only [List.cons_append, findChainTamperAux, chainHead, List.length_cons,
               hSeq, hPrev, hHash, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hidx : seq + 1 + rest.length = seq + (rest.length + 1) := by omega
    rw [← hidx]
    simpa [hHash] using ih r.entryHash (seq + 1) hRest

/-- Top-level incremental tamper diagnostic equivalence after a verified prefix `xs`. -/
theorem findChainTamper_append_of_valid_prefix (genesis : String) (xs ys : List TraceRecord)
    (hPrefix : verifyChain genesis xs = true) :
    findChainTamper genesis (xs ++ ys) =
      findChainTamperSuffix (chainHead genesis xs) xs.length ys := by
  simpa [findChainTamper, findChainTamperSuffix, Nat.zero_add] using
    findChainTamperAux_append_of_valid_prefix genesis 0 xs ys hPrefix

/-- Concrete anti-collision proof: the `prevHash` delimiter-injection collision from Audit CRIT-3
    produces strictly distinct preimages (now also a special case of `computeEntryPreimage_injective`). -/
theorem prevHash_delimiter_collision_blocked :
    computeEntryPreimage "g" 0 (.fileDeleted "a|0|fileDeleted|1:b") ≠
    computeEntryPreimage "g|0|fileDeleted|19:a" 0 (.fileDeleted "b") := by decide

/-- Anti-Tampering (Modified Hash): altering the first record's `entryHash` away from
    `computeEntryHash` is guaranteed rejected. -/
theorem verifyChain_rejects_bad_hash (genesis : String) (r : TraceRecord) (rest : List TraceRecord)
    (hbad : r.entryHash ≠ computeEntryHash genesis 0 r.event) :
    verifyChain genesis (r :: rest) = false := by
  cases h : verifyChain genesis (r :: rest) with
  | false => rfl
  | true =>
    have hv := verifyChain_sound genesis (r :: rest) h
    cases hv with
    | cons _ _ _ _ _ _ hHash _ => exact absurd hHash hbad

/-- Anti-Tampering (Deleted Head / Sequence Gap): deleting record 0 so the trace starts
    at `seq ≠ 0` is guaranteed rejected. -/
theorem verifyChain_rejects_deleted_head (genesis : String) (r : TraceRecord) (rest : List TraceRecord)
    (hbad : r.seq ≠ 0) :
    verifyChain genesis (r :: rest) = false := by
  cases h : verifyChain genesis (r :: rest) with
  | false => rfl
  | true =>
    have hv := verifyChain_sound genesis (r :: rest) h
    cases hv with
    | cons _ _ _ _ hSeq _ _ _ => exact absurd hSeq hbad

/-- Anti-Tampering (Broken Link): any mismatched `prevHash` at the head is guaranteed rejected. -/
theorem verifyChain_rejects_broken_link (genesis : String) (r : TraceRecord) (rest : List TraceRecord)
    (hbad : r.prevHash ≠ genesis) :
    verifyChain genesis (r :: rest) = false := by
  cases h : verifyChain genesis (r :: rest) with
  | false => rfl
  | true =>
    have hv := verifyChain_sound genesis (r :: rest) h
    cases hv with
    | cons _ _ _ _ _ hPrev _ _ => exact absurd hPrev hbad

end Vouch
