/-
  Vouch.Chain
  Cryptographic SHA-256 hash-chain verification for tamper-evident execution traces,
  with Lean 4 kernel theorems proving:
    1. `verifyChainAux_iff_valid`: exact equivalence between executable checker and `ChainValid`.
    2. `findChainTamper_none_iff_verifyChain`: diagnostic locator agrees 100% with verifier.
    3. `verifyChain_rejects_*`: anti-tampering guarantees on bad hash, deleted head, broken link.
    4. Domain-separated + length-prefixed `prevHash` (`vd-v2|{len}:{prevHash}|{seq}|{payload}`)
       preventing `genesis`/`prevHash` delimiter-injection preimage collisions.
-/
import Vouch.Types
import Vouch.Sha256

namespace Vouch

/-- Deterministic canonical preimage for an `ActionEvent` (length-delimited ASCII fields
    matching the runtime MCP server's SHA-256 chain computation bit-for-bit). -/
def canonicalEventPayload : ActionEvent → String
  | .fileCreated path sha bytes =>
      s!"fileCreated|{path.length}:{path}|{sha.length}:{sha}|{bytes}"
  | .fileEdited path oldH newH =>
      s!"fileEdited|{path.length}:{path}|{oldH.length}:{oldH}|{newH.length}:{newH}"
  | .fileDeleted path =>
      s!"fileDeleted|{path.length}:{path}"
  | .commandRun cmd code outH =>
      s!"commandRun|{cmd.length}:{cmd}|{code}|{outH.length}:{outH}"
  | .networkCall host port bytes =>
      s!"networkCall|{host.length}:{host}|{port}|{bytes}"
  | .testRun suite passed failed =>
      s!"testRun|{suite.length}:{suite}|{passed}|{failed}"
  | .secretDetected loc pat =>
      s!"secretDetected|{loc.length}:{loc}|{pat.length}:{pat}"

/-- Domain-separated, length-prefixed entry preimage preventing `prevHash` / `genesis`
    delimiter-injection collisions across `(prevHash, seq, event)`. -/
def computeEntryPreimage (prevHash : String) (seq : Nat) (event : ActionEvent) : String :=
  s!"vd-v2|{prevHash.length}:{prevHash}|{seq}|{canonicalEventPayload event}"

/-- Compute the expected SHA-256 entry hash for record `(seq, prevHash, event)`. -/
def computeEntryHash (prevHash : String) (seq : Nat) (event : ActionEvent) : String :=
  Sha256.sha256Hex (computeEntryPreimage prevHash seq event)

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

/-! ### Kernel-Checked Anti-Tampering & Preimage Separation Theorems -/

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

/-- Concrete anti-collision proof: the `prevHash` delimiter-injection collision from Audit CRIT-3
    now produces strictly distinct preimages. -/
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
