/-
  Vouch.Sha256
  Self-contained, pure Lean 4 FIPS 180-4 SHA-256 implementation + lowercase hex encoder.
  ZERO panicking `!` indexing (`getD` / `setIfInBounds` only), ZERO `partial def`,
  ZERO FFI, with Lean 4 kernel theorems proving fixed 32-byte digest and 64-char hex output.
-/

namespace Vouch.Sha256

private def kTable : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def initH : Array UInt32 := #[
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19
]

@[inline] private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

@[inline] private def ch (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ ((~~~x) &&& z)

@[inline] private def maj (x y z : UInt32) : UInt32 :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

@[inline] private def bigSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 2 ^^^ rotr32 x 13 ^^^ rotr32 x 22

@[inline] private def bigSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 6 ^^^ rotr32 x 11 ^^^ rotr32 x 25

@[inline] private def smallSigma0 (x : UInt32) : UInt32 :=
  rotr32 x 7 ^^^ rotr32 x 18 ^^^ (x >>> 3)

@[inline] private def smallSigma1 (x : UInt32) : UInt32 :=
  rotr32 x 17 ^^^ rotr32 x 19 ^^^ (x >>> 10)

@[inline] private def byteAt (bs : ByteArray) (i : Nat) : UInt8 :=
  if h : i < bs.size then bs[i] else 0

private def readU32BE (bs : ByteArray) (off : Nat) : UInt32 :=
  let b0 := (byteAt bs off).toUInt32
  let b1 := (byteAt bs (off + 1)).toUInt32
  let b2 := (byteAt bs (off + 2)).toUInt32
  let b3 := (byteAt bs (off + 3)).toUInt32
  (b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3

def padZeroCount (lenPlusOne : Nat) : Nat :=
  let rem := lenPlusOne % 64
  if rem ≤ 56 then 56 - rem else 120 - rem

def padMessage (msg : ByteArray) : ByteArray :=
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let out1 := msg.push 0x80
  let zeros := padZeroCount out1.size
  let lenBytes : ByteArray := ByteArray.mk #[
    ((bitLen >>> 56) &&& 0xff).toUInt8,
    ((bitLen >>> 48) &&& 0xff).toUInt8,
    ((bitLen >>> 40) &&& 0xff).toUInt8,
    ((bitLen >>> 32) &&& 0xff).toUInt8,
    ((bitLen >>> 24) &&& 0xff).toUInt8,
    ((bitLen >>> 16) &&& 0xff).toUInt8,
    ((bitLen >>> 8)  &&& 0xff).toUInt8,
    (bitLen &&& 0xff).toUInt8
  ]
  (out1 ++ ByteArray.mk (Array.replicate zeros 0x00)) ++ lenBytes

private def compressBlock (h : Array UInt32) (blk : ByteArray) (base : Nat) : Array UInt32 := Id.run do
  let mut w : Array UInt32 := Array.replicate 64 0
  for i in [0:16] do
    w := w.setIfInBounds i (readU32BE blk (base + i * 4))
  for i in [16:64] do
    let s0 := smallSigma0 (w.getD (i - 15) 0)
    let s1 := smallSigma1 (w.getD (i - 2) 0)
    w := w.setIfInBounds i (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)
  let mut a := h.getD 0 0
  let mut b := h.getD 1 0
  let mut c := h.getD 2 0
  let mut d := h.getD 3 0
  let mut e := h.getD 4 0
  let mut f := h.getD 5 0
  let mut g := h.getD 6 0
  let mut hh := h.getD 7 0
  for i in [0:64] do
    let t1 := hh + bigSigma1 e + ch e f g + kTable.getD i 0 + w.getD i 0
    let t2 := bigSigma0 a + maj a b c
    hh := g
    g := f
    f := e
    e := d + t1
    d := c
    c := b
    b := a
    a := t1 + t2
  return #[
    h.getD 0 0 + a, h.getD 1 0 + b, h.getD 2 0 + c, h.getD 3 0 + d,
    h.getD 4 0 + e, h.getD 5 0 + f, h.getD 6 0 + g, h.getD 7 0 + hh
  ]

private def wordToBytesBE (v : UInt32) : List UInt8 :=
  [ ((v >>> 24) &&& 0xff).toUInt8
  , ((v >>> 16) &&& 0xff).toUInt8
  , ((v >>> 8)  &&& 0xff).toUInt8
  , (v &&& 0xff).toUInt8 ]

def sha256List (msg : ByteArray) : List UInt8 :=
  let padded := padMessage msg
  let numBlocks := padded.size / 64
  let h := Id.run do
    let mut state := initH
    for blk in [0:numBlocks] do
      state := compressBlock state padded (blk * 64)
    return state
  wordToBytesBE (h.getD 0 0) ++ wordToBytesBE (h.getD 1 0) ++
  wordToBytesBE (h.getD 2 0) ++ wordToBytesBE (h.getD 3 0) ++
  wordToBytesBE (h.getD 4 0) ++ wordToBytesBE (h.getD 5 0) ++
  wordToBytesBE (h.getD 6 0) ++ wordToBytesBE (h.getD 7 0)

def sha256Bytes (msg : ByteArray) : ByteArray :=
  ByteArray.mk (sha256List msg).toArray

private def hexChar (n : UInt8) : Char :=
  if n < 10 then Char.ofNat (48 + n.toNat)
  else Char.ofNat (87 + n.toNat)

def bytesListToHexChars : List UInt8 → List Char
  | [] => []
  | b :: rest =>
    hexChar ((b >>> 4) &&& 0x0f) :: hexChar (b &&& 0x0f) :: bytesListToHexChars rest

def sha256Hex (s : String) : String :=
  String.ofList (bytesListToHexChars (sha256List s.toUTF8))

/-! ### Kernel-Checked SHA-256 Digest Geometry Theorems (Zero Panics) -/

theorem sha256List_length (msg : ByteArray) :
    (sha256List msg).length = 32 := by
  simp [sha256List, wordToBytesBE]

theorem sha256Bytes_size (msg : ByteArray) :
    (sha256Bytes msg).size = 32 := by
  unfold sha256Bytes
  change (sha256List msg).toArray.size = 32
  rw [List.size_toArray]
  exact sha256List_length msg

theorem bytesListToHexChars_length (bs : List UInt8) :
    (bytesListToHexChars bs).length = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
    simp only [bytesListToHexChars, List.length_cons, ih]
    omega

/-- FIPS 180-4 Padding Theorem: `padMessage` ALWAYS produces an exact multiple of 64 bytes
    (never leaving truncated trailing bytes unhashed). -/
theorem padMessage_size_mod_64 (msg : ByteArray) :
    (padMessage msg).size % 64 = 0 := by
  unfold padMessage padZeroCount
  simp only [ByteArray.size_append, ByteArray.size_push]
  change ((msg.size + 1 + (Array.replicate (if (msg.size + 1) % 64 ≤ 56 then 56 - (msg.size + 1) % 64 else 120 - (msg.size + 1) % 64) (0 : UInt8)).size) + 8) % 64 = 0
  rw [Array.size_replicate]
  split <;> omega

/-- Every SHA-256 hex digest is GUARANTEED to be exactly 64 characters long. -/
theorem sha256Hex_length (s : String) :
    (sha256Hex s).toList.length = 64 := by
  unfold sha256Hex
  rw [String.toList_ofList, bytesListToHexChars_length, sha256List_length]

end Vouch.Sha256
