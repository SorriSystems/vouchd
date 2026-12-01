/-
  Vouch.HygieneCheck
  Build-time gate that fails `lake build` if ANY theorem or definition violates axiom hygiene,
  totality (`partial`/`opaque`/`unsafe`), extern/implemented_by rules, existential binding
  hygiene, exact-index proof-field linkage, or multi-block FIPS 180-4 SHA-256 NIST vectors.
-/
import Vouch
import Vouch.Hygiene

open Vouch.Sha256 in
#eval show IO Unit from do
  let vectors : List (String × String × String) := [
    ("empty (0B)", "",
     "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
    ("abc (3B)", "abc",
     "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
    ("55B boundary (single block)", String.ofList (List.replicate 55 'a'),
     "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
    ("56B NIST 2-block", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
     "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
    ("64B exact block (2 blocks)", String.ofList (List.replicate 64 'a'),
     "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
    ("112B NIST 2-block", "abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
     "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1")
  ]
  for (label, input, expected) in vectors do
    let actual := sha256Hex input
    if actual != expected then
      throw <| IO.userError s!"NIST SHA-256 ({label}) FAILED: got {actual}, expected {expected}"
  IO.println s!"[SHA-256 NIST Gate PASSED] {vectors.length}/{vectors.length} single-block & multi-block vectors exact match (zero-panic pure Lean)."

#eval Vouch.Hygiene.auditVouch
