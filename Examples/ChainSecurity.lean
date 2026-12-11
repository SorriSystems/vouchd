/-
  Examples.ChainSecurity
  Kernel-checked demonstrations of universal `vd-v2` cryptographic preimage injectivity
  and O(|delta|) incremental chain suffix verification.
-/
import Vouch

namespace Examples.ChainSecurity

open Vouch

/-- Delimiter smuggling across different constructors (`fileDeleted` vs `commandRun`)
    can NEVER collide on `vd-v2` SHA-256 preimages. -/
theorem cross_constructor_preimage_separated (prev : String) (seq : Nat) :
    computeEntryPreimage prev seq (.fileDeleted "a|0|1:b") ≠
    computeEntryPreimage prev seq (.commandRun "a" 0 "b") := by
  apply computeEntryPreimage_ne_of_ne
  right; right
  intro h; cases h

/-- Sequence-index smuggling: identical events at distinct sequence numbers ALWAYS produce
    distinct `vd-v2` preimages regardless of `prevHash` or payload content. -/
theorem distinct_seq_preimage_separated (prev : String) (s1 s2 : Nat) (ev : ActionEvent)
    (hne : s1 ≠ s2) :
    computeEntryPreimage prev s1 ev ≠ computeEntryPreimage prev s2 ev := by
  apply computeEntryPreimage_ne_of_ne
  right; left; exact hne

/-- Multi-turn incremental chain verification: a valid prefix `xs` followed by a valid
    newly appended turn `ys` proves `ChainValid genesis 0 (xs ++ ys)` in O(|ys|) work. -/
theorem incremental_multiturn_chain_sound (genesis : String) (xs ys : List TraceRecord)
    (h1 : verifyChain genesis xs = true)
    (h2 : verifyChainSuffix (chainHead genesis xs) xs.length ys = true) :
    ChainValid genesis 0 (xs ++ ys) :=
  verifyChain_append_sound genesis xs ys h1 h2

end Examples.ChainSecurity
