import Jaune.Hash

/-!
# SHA-256 as published, and the kernel's equivalence to it

`Jaune/Hash.lean`'s `SHA256` namespace is an optimized hash: the eight working
variables are carried as scalars, the sixty-four-entry message schedule is
folded onto sixteen live words updated in place, and padding is fused into the
chunk walk so the message is never materialized twice. None of that is visible
in FIPS 180-4, and none of it should be: the standard defines SHA-256 with a
sixty-four-entry schedule `W`, six named functions, and a padded message parsed
into 512-bit blocks.

This module is that definition, transcribed from **NIST FIPS 180-4** (*Secure
Hash Standard*, August 2015) — section numbers are cited at each declaration —
and `Bytes.sha256_eq_fips` at the end proves the kernel computes it, for every
input.

The transcription is written from the standard, never read back out of the
kernel: the constants are the standard's tables, the schedule is the standard's
sixty-four entries, the round is the standard's `T₁`/`T₂` assignment, and the
padding is the standard's `l + 1 + k ≡ 448 mod 512`. Where the kernel and this
module disagree in shape they are meant to — that gap is what the theorem is
about. Where they would disagree in *value*, this module is right by definition
and the kernel is wrong.

Nothing here is on any execution path. The hash Jaune computes is
`Bytes.sha256`; these declarations exist to be read against the standard and to
give that function something to be equal to.
-/

namespace Jaune

open Jaune

namespace SHA256.FIPS

/-! ## §4.1.2 — the six logical functions -/

/-- FIPS 180-4 §4.1.2: `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
def Ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ ((~~~ x) &&& z)

/-- FIPS 180-4 §4.1.2: `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
def Maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/-- FIPS 180-4 §4.1.2: `Σ₀{256}(x) = ROTR²(x) ⊕ ROTR¹³(x) ⊕ ROTR²²(x)`. -/
def Sigma0 (x : UInt32) : UInt32 :=
  UInt32.rightRotation x 2 ^^^ UInt32.rightRotation x 13 ^^^ UInt32.rightRotation x 22

/-- FIPS 180-4 §4.1.2: `Σ₁{256}(x) = ROTR⁶(x) ⊕ ROTR¹¹(x) ⊕ ROTR²⁵(x)`. -/
def Sigma1 (x : UInt32) : UInt32 :=
  UInt32.rightRotation x 6 ^^^ UInt32.rightRotation x 11 ^^^ UInt32.rightRotation x 25

/-- FIPS 180-4 §4.1.2: `σ₀{256}(x) = ROTR⁷(x) ⊕ ROTR¹⁸(x) ⊕ SHR³(x)`. -/
def sigma0 (x : UInt32) : UInt32 :=
  UInt32.rightRotation x 7 ^^^ UInt32.rightRotation x 18 ^^^ (x >>> 3)

/-- FIPS 180-4 §4.1.2: `σ₁{256}(x) = ROTR¹⁷(x) ⊕ ROTR¹⁹(x) ⊕ SHR¹⁰(x)`. -/
def sigma1 (x : UInt32) : UInt32 :=
  UInt32.rightRotation x 17 ^^^ UInt32.rightRotation x 19 ^^^ (x >>> 10)

/-! ## §4.2.2 and §5.3.3 — the constants -/

/-- FIPS 180-4 §4.2.2: the sixty-four constant 32-bit words `K₀{256} … K₆₃{256}`,
the first thirty-two bits of the fractional parts of the cube roots of the first
sixty-four prime numbers, in the order the standard tabulates them. -/
def K : Vector UInt32 64 :=
  #v[ 0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
      0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
      0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
      0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
      0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
      0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
      0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
      0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
      0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
      0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
      0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
      0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
      0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
      0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
      0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
      0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2 ]

/-- FIPS 180-4 §5.3.3: the initial hash value `H{0}` for SHA-256, the first
thirty-two bits of the fractional parts of the square roots of the first eight
prime numbers. -/
def H0 : Vector UInt32 8 :=
  #v[ 0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
      0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19 ]

/-! ## §5.1.1 and §5.2.1 — padding and parsing -/

/-- FIPS 180-4 §5.1.1: the number of zero *bytes* between the appended `1` bit
and the 64-bit length, for a message of `len` bytes.

The standard states it in bits: append the bit `1`, then `k` zero bits, where
`k` is the smallest non-negative solution of `l + 1 + k ≡ 448 mod 512`. Every
quantity there is a whole number of bytes for a byte-oriented message, so the
same condition reads: pad to `56 mod 64` bytes. -/
def padZeros (len : Nat) : Nat := (119 - len % 64) % 64

/-- FIPS 180-4 §5.1.1: the padded message — the message, the bit `1` as the byte
`0x80`, `k` zero bits, then `l` as a 64-bit big-endian block. -/
def pad (m : List UInt8) : List UInt8 :=
  m ++ ((0x80 : UInt8) ::
    (List.replicate (padZeros m.length) (0x00 : UInt8) ++
      UInt64.toBytes (8 * m.length).toUInt64))

/-- FIPS 180-4 §5.2.1: the padded message is parsed into `N` 512-bit blocks. -/
def blocksByCount : Nat → List UInt8 → List (List UInt8)
  | 0, _ => []
  | n + 1, m => m.take 64 :: blocksByCount n (m.drop 64)

/-- FIPS 180-4 §5.2.1: the `N = ℓ / 512` blocks of the padded message. -/
def blocks (m : List UInt8) : List (List UInt8) := blocksByCount (m.length / 64) m

/-- FIPS 180-4 §5.2.1: a 512-bit block is parsed as sixteen 32-bit words,
big-endian — `M₀{i} … M₁₅{i}`. -/
def toWords (b : List UInt8) : Vector UInt32 16 :=
  Vector.ofFn fun i =>
    UInt32.ofBytes
      (b.getD (4 * i.val) 0)
      (b.getD (4 * i.val + 1) 0)
      (b.getD (4 * i.val + 2) 0)
      (b.getD (4 * i.val + 3) 0)

/-! ## §6.2.2 — the message schedule and the sixty-four rounds -/

/-- FIPS 180-4 §6.2.2, step 1, second case: given `W₀ … W_{t-1}`, the next
schedule entry is `Wₜ = σ₁(W_{t-2}) + W_{t-7} + σ₀(W_{t-15}) + W_{t-16}`. -/
def scheduleStep (W : Array UInt32) (t : Nat) : Array UInt32 :=
  W.push (sigma1 (W.getD (t - 2) 0) + W.getD (t - 7) 0 +
    sigma0 (W.getD (t - 15) 0) + W.getD (t - 16) 0)

/-- FIPS 180-4 §6.2.2, step 1: the sixty-four-entry message schedule of a block.
`Wₜ = Mₜ{i}` for `0 ≤ t ≤ 15`, and the recurrence above for `16 ≤ t ≤ 63`. -/
def schedule (M : Vector UInt32 16) : Array UInt32 :=
  (List.range' 16 48).foldl scheduleStep M.toArray

/-- The eight working variables `a, b, c, d, e, f, g, h` of FIPS 180-4 §6.2.2,
step 2. -/
structure WorkingVariables where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

/-- FIPS 180-4 §6.2.2, step 3: one round `t` of the compression function.

    T₁ = h + Σ₁{256}(e) + Ch(e, f, g) + Kₜ{256} + Wₜ
    T₂ = Σ₀{256}(a) + Maj(a, b, c)
    h = g;  g = f;  f = e;  e = d + T₁;  d = c;  c = b;  b = a;  a = T₁ + T₂
-/
def step (W : Array UInt32) (v : WorkingVariables) (t : Nat) : WorkingVariables :=
  let T₁ : UInt32 :=
    v.h + Sigma1 v.e + Ch v.e v.f v.g + K.getD t 0 + W.getD t 0
  let T₂ : UInt32 := Sigma0 v.a + Maj v.a v.b v.c
  { a := T₁ + T₂, b := v.a, c := v.b, d := v.c,
    e := v.d + T₁, f := v.e, g := v.f, h := v.g }

/-- FIPS 180-4 §6.2.2: the compression function on one block — initialize the
working variables with the current hash value (step 2), run rounds `t = 0` to
`63` (step 3), and compute the next hash value by adding the working variables
into it (step 4). -/
def compress (H : Vector UInt32 8) (M : Vector UInt32 16) : Vector UInt32 8 :=
  let v : WorkingVariables :=
    (List.range 64).foldl (step (schedule M))
      { a := H[0], b := H[1], c := H[2], d := H[3],
        e := H[4], f := H[5], g := H[6], h := H[7] }
  #v[ H[0] + v.a, H[1] + v.b, H[2] + v.c, H[3] + v.d,
      H[4] + v.e, H[5] + v.f, H[6] + v.g, H[7] + v.h ]

/-- FIPS 180-4 §6.2: SHA-256 — pad and parse the message (§5.1.1, §5.2.1), then
run the compression function over the blocks in order starting from `H{0}`
(§5.3.3). -/
def hashWords (m : List UInt8) : Vector UInt32 8 :=
  (blocks (pad m)).foldl (fun H b => compress H (toWords b)) H0

/-- FIPS 180-4 §6.2.2: the resulting 256-bit message digest is
`H₀{N} ‖ H₁{N} ‖ H₂{N} ‖ H₃{N} ‖ H₄{N} ‖ H₅{N} ‖ H₆{N} ‖ H₇{N}`. -/
def hash (m : List UInt8) : Hash32 :=
  let H : Vector UInt32 8 := hashWords m
  UInt32s.toU256 H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]

end SHA256.FIPS

namespace SHA256

open SHA256.FIPS

/-! ## The kernel computes it

Everything below is the bridge from `Jaune/Hash.lean`'s optimized kernel to the
transcription above. -/

/-! ### The message schedule

The kernel never materializes the sixty-four-entry schedule: it keeps sixteen
live words and overwrites `w[t % 16]` with `Wₜ` at round `t`, which is sound
exactly because the recurrence reaches back no further than sixteen entries.
The three lemmas here give the reference schedule the two properties that
bridge needs — that folding only ever appends, and that entry `t` satisfies the
standard's recurrence. -/

/-- Folding `scheduleStep` appends one entry per index. -/
theorem size_scheduleFold (a : Array UInt32) (s n : Nat) :
    ((List.range' s n).foldl scheduleStep a).size = a.size + n := by
  induction n generalizing a s with
  | zero => simp
  | succ n ih =>
    rw [show List.range' s (n + 1) = s :: List.range' (s + 1) n from rfl]
    rw [List.foldl_cons, ih]
    simp [scheduleStep]
    omega

/-- Pushing never disturbs an entry already present. -/
theorem getD_push_lt (a : Array UInt32) (x : UInt32) (i : Nat) (h : i < a.size) :
    (a.push x).getD i 0 = a.getD i 0 := by
  simp [Array.getD, h, Nat.lt_succ_of_lt, Array.getElem_push_lt]

/-- Folding `scheduleStep` never disturbs an entry already present. -/
theorem getD_scheduleFold (a : Array UInt32) (s n i : Nat) (h : i < a.size) :
    ((List.range' s n).foldl scheduleStep a).getD i 0 = a.getD i 0 := by
  induction n generalizing a s with
  | zero => simp
  | succ n ih =>
    rw [show List.range' s (n + 1) = s :: List.range' (s + 1) n from rfl]
    rw [List.foldl_cons, ih _ _ (by simp [scheduleStep]; omega)]
    rw [scheduleStep, getD_push_lt _ _ _ h]

/-- The entry a push adds. -/
theorem getD_push_self (a : Array UInt32) (x : UInt32) :
    (a.push x).getD a.size 0 = x := by
  simp [Array.getD]

/-- One more fold step computes the schedule recurrence at the array's own end. -/
theorem getD_scheduleFold_self (a : Array UInt32) (n : Nat) (hn : 0 < n) :
    ((List.range' a.size n).foldl scheduleStep a).getD a.size 0 =
      sigma1 (a.getD (a.size - 2) 0) + a.getD (a.size - 7) 0 +
        sigma0 (a.getD (a.size - 15) 0) + a.getD (a.size - 16) 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show List.range' a.size (m + 1) = a.size :: List.range' (a.size + 1) m from rfl,
    List.foldl_cons]
  simp only [scheduleStep]
  rw [getD_scheduleFold _ _ _ _ (by simp)]
  exact getD_push_self _ _

/-- The schedule has the sixty-four entries FIPS 180-4 §6.2.2 gives it. -/
theorem size_schedule (M : Vector UInt32 16) : (schedule M).size = 64 := by
  simp [schedule, size_scheduleFold]

/-- FIPS 180-4 §6.2.2, step 1, first case: `Wₜ = Mₜ` for `0 ≤ t ≤ 15`. -/
theorem getD_schedule_lt (M : Vector UInt32 16) (t : Nat) (h : t < 16) :
    (schedule M).getD t 0 = M.toArray.getD t 0 :=
  getD_scheduleFold _ _ _ _ (by simpa using h)

/-- FIPS 180-4 §6.2.2, step 1, second case: the schedule recurrence, as an
equation about the sixty-four-entry schedule rather than about a rolling
window. -/
theorem getD_schedule_recurrence (M : Vector UInt32 16) (t : Nat)
    (h16 : 16 ≤ t) (h64 : t < 64) :
    (schedule M).getD t 0 =
      sigma1 ((schedule M).getD (t - 2) 0) + (schedule M).getD (t - 7) 0 +
        sigma0 ((schedule M).getD (t - 15) 0) + (schedule M).getD (t - 16) 0 := by
  have hAsize : ((List.range' 16 (t - 16)).foldl scheduleStep M.toArray).size = t := by
    rw [size_scheduleFold]; simp; omega
  have hsplit : List.range' 16 48
      = List.range' 16 (t - 16) ++ List.range' t (64 - t) := by
    conv_lhs => rw [show (48 : Nat) = (t - 16) + (64 - t) by omega]
    rw [← List.range'_append_1]
    congr 2
    omega
  have hfold : schedule M = (List.range' t (64 - t)).foldl scheduleStep
      ((List.range' 16 (t - 16)).foldl scheduleStep M.toArray) := by
    rw [schedule, hsplit, List.foldl_append]
  have hpres : ∀ i, i < t → (schedule M).getD i 0
      = ((List.range' 16 (t - 16)).foldl scheduleStep M.toArray).getD i 0 := by
    intro i hi
    rw [hfold]
    exact getD_scheduleFold _ _ _ _ (by omega)
  rw [hpres (t - 2) (by omega), hpres (t - 7) (by omega), hpres (t - 15) (by omega),
    hpres (t - 16) (by omega), hfold]
  clear hpres hfold hsplit
  generalize (List.range' 16 (t - 16)).foldl scheduleStep M.toArray = A at hAsize ⊢
  subst hAsize
  exact getD_scheduleFold_self A (64 - A.size) (by omega)

/-! ### The sixty-four rounds

The kernel counts rounds down (`n` remaining, so the round index is
`t = 64 - n`) and carries its working variables as eight scalars; the reference
counts up over `List.range 64` and carries a record. `List.range'` peels one
index per kernel step, which is what lets a single induction on `n` line the
two up. -/

/-- The kernel's eight scalar working variables, as the reference's record. -/
def workingVariablesVector (v : FIPS.WorkingVariables) : Vector UInt32 8 :=
  #v[v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]

private def addRoundVector (H h' : Vector UInt32 8) : Vector UInt32 8 :=
  #v[H[0] + h'[0], H[1] + h'[1], H[2] + h'[2], H[3] + h'[3],
    H[4] + h'[4], H[5] + h'[5], H[6] + h'[6], H[7] + h'[7]]

private def addRoundWorkingVariables (H : Vector UInt32 8) (v : FIPS.WorkingVariables) : Vector UInt32 8 :=
  #v[H[0] + v.a, H[1] + v.b, H[2] + v.c, H[3] + v.d,
    H[4] + v.e, H[5] + v.f, H[6] + v.g, H[7] + v.h]

private theorem addRoundVector_workingVariablesVector (H : Vector UInt32 8) (v : FIPS.WorkingVariables) :
    addRoundVector H (workingVariablesVector v) = addRoundWorkingVariables H v := rfl

/-- The kernel's round-constant table is the standard's `K{256}`.

This is `rfl` and it is still worth stating: the two tables were transcribed
from FIPS 180-4 §4.2.2 independently, so had either drifted, this would not
close. -/
theorem roundConstants_eq : roundConstants = FIPS.K := rfl

/-- The rolling window invariant. At round `t` the kernel's sixteen live words
hold exactly the last sixteen entries of the reference's sixty-four-entry
schedule: `W_{t-k}` sits at index `(t - k) % 16`, for every `k` in range. -/
def WindowOk (M : Vector UInt32 16) (t : Nat) (w : Vector UInt32 16) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 16 → k ≤ t →
    w.getD ((t - k) % 16) 0 = (FIPS.schedule M).getD (t - k) 0

/-- Reading back the word a schedule write just placed. -/
theorem getD_set_self (w : Vector UInt32 16) (i : Nat) (x : UInt32) (h : i < 16) :
    (w.set i x h).getD i 0 = x := by
  simp [Vector.getD, Array.getD, h]

/-- A schedule write leaves the other fifteen words alone. -/
theorem getD_set_ne (w : Vector UInt32 16) (i j : Nat) (x : UInt32) (h : i < 16)
    (hj : j < 16) (hne : j ≠ i) :
    (w.set i x h).getD j 0 = w.getD j 0 := by
  have hne' : i ≠ j := Ne.symm hne
  simp [Vector.getD, Array.getD, hj, hne']

theorem rounds_eq (p : Array UInt8) (n : Nat) :
    ∀ (hn : n ≤ 64) (w : Vector UInt32 16) (v : FIPS.WorkingVariables),
      WindowOk (FIPS.toWords p.toList) (64 - n) w →
      rounds p n hn w v.a v.b v.c v.d v.e v.f v.g v.h
        = workingVariablesVector (List.foldl (FIPS.step (FIPS.schedule (FIPS.toWords p.toList)))
            v (List.range' (64 - n) n)) := by
  induction n with
  | zero => intro hn w v _; rfl
  | succ n ih =>
    intro hn w v hw
    have hKg : ∀ (i : Nat) (h : i < 64), (FIPS.K[i]'h) = FIPS.K.getD i 0 := by
      intro i h; simp [Vector.getD, h]
    simp only [rounds, roundConstants_eq, hKg]
    set t := 64 - (n + 1) with ht
    simp only [← ht]
    have htlt : t < 64 := by omega
    have htn : 64 - n = t + 1 := by omega
    rw [htn] at ih
    rw [show List.range' t (n + 1) = t :: List.range' (t + 1) n from rfl, List.foldl_cons]
    set M := FIPS.toWords p.toList with hM
    set W := FIPS.schedule M with hW
    -- Freeze `t`, `M` and `W` here: `W` is a forty-eight-step fold,
    -- and any tactic that whnf's it pays for the whole schedule.
    clear_value W M
    have hwj :
        (if t < 16 then
            UInt32.ofBytes (p.getD (4 * (t % 16)) 0) (p.getD (4 * (t % 16) + 1) 0)
              (p.getD (4 * (t % 16) + 2) 0) (p.getD (4 * (t % 16) + 3) 0)
          else
            w.getD (t % 16) 0 +
                  (UInt32.rightRotation (w.getD ((t % 16 + 1) % 16) 0) 7 ^^^
                      UInt32.rightRotation (w.getD ((t % 16 + 1) % 16) 0) 18 ^^^
                    w.getD ((t % 16 + 1) % 16) 0 >>> 3) +
                w.getD ((t % 16 + 9) % 16) 0 +
              (UInt32.rightRotation (w.getD ((t % 16 + 14) % 16) 0) 17 ^^^
                  UInt32.rightRotation (w.getD ((t % 16 + 14) % 16) 0) 19 ^^^
                w.getD ((t % 16 + 14) % 16) 0 >>> 10))
          = W.getD t 0 := by
      by_cases hlt : t < 16
      · rw [ite_eq_left hlt, hW, getD_schedule_lt _ _ hlt, hM]
        simp [FIPS.toWords, Nat.mod_eq_of_lt hlt, hlt]
      · rw [ite_eq_right hlt]
        have h16 : 16 ≤ t := by omega
        rw [hW, getD_schedule_recurrence _ _ h16 htlt]
        rw [show t % 16 = (t - 16) % 16 by omega,
          show ((t - 16) % 16 + 1) % 16 = (t - 15) % 16 by omega,
          show ((t - 16) % 16 + 9) % 16 = (t - 7) % 16 by omega,
          show ((t - 16) % 16 + 14) % 16 = (t - 2) % 16 by omega]
        rw [hw 16 (by omega) (by omega) (by omega), hw 15 (by omega) (by omega) (by omega),
          hw 7 (by omega) (by omega) (by omega), hw 2 (by omega) (by omega) (by omega)]
        -- Both sides now read the same four schedule entries; abstract them so
        -- the reassociation below cannot descend into the schedule fold.
        generalize (FIPS.schedule M).getD (t - 2) 0 = w2
        generalize (FIPS.schedule M).getD (t - 7) 0 = w7
        generalize (FIPS.schedule M).getD (t - 15) 0 = w15
        generalize (FIPS.schedule M).getD (t - 16) 0 = w16
        simp only [FIPS.sigma0, FIPS.sigma1]
        ac_rfl
    rw [hwj]
    refine ih (by omega) _ (FIPS.step W v t) ?_
    intro k hk1 hk16 hkt
    rcases Nat.eq_or_lt_of_le hk1 with hk | hk
    · subst hk
      simp only [Nat.add_sub_cancel]
      rw [getD_set_self, hW]
    · have hne : (t + 1 - k) % 16 ≠ t % 16 := by omega
      rw [getD_set_ne _ _ _ _ _ (by omega) hne]
      have := hw (k - 1) (by omega) (by omega) (by omega)
      rw [show t - (k - 1) = t + 1 - k by omega] at this
      exact this

/-- `rounds_eq` with the working variables as the eight scalars the kernel
actually carries, so that it matches `consumeChunk` on the nose. -/
theorem rounds_eq' (p : Array UInt8) (n : Nat) (hn : n ≤ 64) (w : Vector UInt32 16)
    (a b c d e f g h : UInt32)
    (hw : WindowOk (FIPS.toWords p.toList) (64 - n) w) :
    rounds p n hn w a b c d e f g h
      = workingVariablesVector (List.foldl (FIPS.step (FIPS.schedule (FIPS.toWords p.toList)))
          ⟨a, b, c, d, e, f, g, h⟩ (List.range' (64 - n) n)) :=
  rounds_eq p n hn w ⟨a, b, c, d, e, f, g, h⟩ hw

/-- All sixty-four rounds, from the kernel's zeroed window, for any proof of
the fixed bound. -/
private theorem rounds_eq_full_of_le (p : Array UInt8) (hn : 64 ≤ 64)
    (a b c d e f g h : UInt32) :
    rounds p 64 hn (Vector.replicate 16 0) a b c d e f g h
      = workingVariablesVector (List.foldl (FIPS.step (FIPS.schedule (FIPS.toWords p.toList)))
          ⟨a, b, c, d, e, f, g, h⟩ (List.range 64)) := by
  rw [List.range_eq_range']
  exact rounds_eq' p 64 hn _ a b c d e f g h (by intro k hk1 _ hkt; omega)

/-- All sixty-four rounds, from the kernel's zeroed window: the invariant is
vacuous at round 0, so no hypothesis survives. -/
theorem rounds_eq_full (p : Array UInt8) (a b c d e f g h : UInt32) :
    rounds p 64 (by omega) (Vector.replicate 16 0) a b c d e f g h
      = workingVariablesVector (List.foldl (FIPS.step (FIPS.schedule (FIPS.toWords p.toList)))
          ⟨a, b, c, d, e, f, g, h⟩ (List.range 64)) :=
  rounds_eq_full_of_le p (by omega) a b c d e f g h

private theorem compress_eq_addRoundWorkingVariables (H : Vector UInt32 8) (M : Vector UInt32 16) :
    FIPS.compress H M = addRoundWorkingVariables H
      (List.foldl (FIPS.step (FIPS.schedule M))
        { a := H[0], b := H[1], c := H[2], d := H[3],
          e := H[4], f := H[5], g := H[6], h := H[7] } (List.range 64)) := rfl

/-- Keep the eight additions behind `addRoundVector` while relating the round
result to `compress`.  Rewriting through `consumeChunk`'s `let` exposes the
concrete sixty-four-round fold once per projection, which is needlessly costly
for kernel reduction. -/
private theorem roundResult_eq_compress (H : Vector UInt32 8) (p : Array UInt8)
    (hn : 64 ≤ 64) :
    (let h' := rounds p 64 hn (Vector.replicate 16 0)
      H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]
    #v[H[0] + h'[0], H[1] + h'[1], H[2] + h'[2], H[3] + h'[3],
      H[4] + h'[4], H[5] + h'[5], H[6] + h'[6], H[7] + h'[7]]) =
      FIPS.compress H (FIPS.toWords p.toList) := by
  change addRoundVector H (rounds p 64 hn (Vector.replicate 16 0)
    H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]) =
      FIPS.compress H (FIPS.toWords p.toList)
  rw [compress_eq_addRoundWorkingVariables]
  exact Eq.trans
    (congrArg (addRoundVector H)
      (rounds_eq_full_of_le p hn H[0] H[1] H[2] H[3] H[4] H[5] H[6] H[7]))
    (addRoundVector_workingVariablesVector H _)

/-- The kernel's compression of one 64-byte chunk is the standard's, on the
sixteen words that chunk parses to. -/
theorem consumeChunk_eq (H : Vector UInt32 8) (p : Array UInt8) :
    consumeChunk H p = FIPS.compress H (FIPS.toWords p.toList) := by
  unfold consumeChunk
  exact roundResult_eq_compress H p _

/-! ### Padding and parsing

FIPS 180-4 §5.1.1 appends the bit `1`, the zero bits, and the length; §5.2.1
then parses the result into 512-bit blocks. The kernel does neither as a pass
of its own: `Bytes.toChunks` walks the message sixty-four bytes at a time and,
once fewer than sixty-four remain, emits directly the one or two chunks the
padding calls for — so the padded message is never built. The lemmas here take
that walk apart and reassemble `pad` and `blocks` from it.

The four cases of the walk are the four of the standard, read through `len % 64`:
with fifty-five or fewer bytes left the message, the `0x80`, the zeros and the
length all still fit in one block; with fifty-six to sixty-three they no longer
do and the padding spills into a second. -/

/-! #### The list and array primitives the chunks are built from -/

/-- Overwriting the entry just past a prefix. -/
theorem set_append_length {ξ : Type u} (pre : List ξ) (p : ξ) (post : List ξ) (x : ξ) :
    (pre ++ p :: post).set pre.length x = pre ++ x :: post := by
  induction pre with
  | nil => rfl
  | cons a l ih => simp

/-- `List.splitToArray`'s worker at an exhausted budget returns what it holds. -/
theorem splitToArray_go_zero {ξ : Type u} (idx : Nat) (a : Array ξ)
    (h : idx + 0 = a.size) (xs : List ξ) :
    List.splitToArray.go idx a 0 h xs = (a, xs) := by
  cases xs with
  | nil => rfl
  | cons y ys => rfl

/-- One step of `List.splitToArray`'s worker. -/
theorem splitToArray_go_succ {ξ : Type u} (idx : Nat) (a : Array ξ) (n : Nat)
    (h : idx + (n + 1) = a.size) (y : ξ) (ys : List ξ) :
    List.splitToArray.go idx a (n + 1) h (y :: ys)
      = List.splitToArray.go (idx + 1) (a.set idx y (by omega)) n
          (by rw [Array.size_set]; omega) ys := rfl

/-- One step of `Array.writeD`. -/
theorem writeIfInBounds_cons {ξ : Type u} (a : Array ξ) (n : Nat) (y : ξ) (ys : List ξ)
    (h : n < a.size) :
    Array.writeIfInBounds a n (y :: ys) = Array.writeIfInBounds (a.set n y h) (n + 1) ys := by
  rw [Array.writeIfInBounds, dite_eq_left h]

/-- `List.splitToArray`'s worker, in closed form, for as long as the list has
entries left to give. -/
theorem splitToArray_go_eq {ξ : Type u} :
    ∀ (n idx : Nat) (a : Array ξ) (h : idx + n = a.size) (xs pre post : List ξ),
      a.toList = pre ++ post → pre.length = idx → n ≤ xs.length →
      List.splitToArray.go idx a n h xs = (⟨pre ++ xs.take n⟩, xs.drop n) := by
  intro n
  induction n with
  | zero =>
    intro idx a h xs pre post hap hpre _
    have hlen : pre.length + post.length = a.size := by
      rw [← List.length_append, ← hap, Array.length_toList]
    have hpost : post = [] := by
      apply List.eq_nil_of_length_eq_zero; omega
    subst hpost
    rw [splitToArray_go_zero]
    simp [← hap]
  | succ n ih =>
    intro idx a h xs pre post hap hpre hle
    cases xs with
    | nil => simp at hle
    | cons y ys =>
      have hlen : pre.length + post.length = a.size := by
        rw [← List.length_append, ← hap, Array.length_toList]
      cases post with
      | nil => simp at hlen; omega
      | cons q post' =>
        rw [splitToArray_go_succ]
        rw [ih (idx + 1) (a.set idx y (by omega)) (by rw [Array.size_set]; omega) ys
              (pre ++ [y]) post'
              (by rw [Array.toList_set, hap, ← hpre, set_append_length]; simp)
              (by simp [hpre]) (by simpa using hle)]
        simp

/-- `List.splitToArray` splits off exactly the first `n` entries when the list
has that many. -/
theorem splitToArray_eq {ξ : Type u} (n : Nat) (xs : List ξ) (x : ξ)
    (hn : n ≤ xs.length) :
    List.splitToArray n xs x = (⟨xs.take n⟩, xs.drop n) := by
  have h := splitToArray_go_eq n 0 (Array.replicate n x) (by simp) xs []
    (List.replicate n x) (by simp) rfl hn
  simpa [List.splitToArray] using h

/-- `Array.writeD` overwrites exactly the window it is pointed at. -/
theorem writeIfInBounds_eq {ξ : Type u} :
    ∀ (ys : List ξ) (a : Array ξ) (pre mid : List ξ) (n : Nat),
      a.toList = pre ++ mid → pre.length = n → mid.length = ys.length →
      Array.writeIfInBounds a n ys = ⟨pre ++ ys⟩ := by
  intro ys
  induction ys with
  | nil =>
    intro a pre mid n ha _ hm
    have hmid : mid = [] := by
      apply List.eq_nil_of_length_eq_zero; simpa using hm
    subst hmid
    rw [show Array.writeIfInBounds a n ([] : List ξ) = a from rfl]
    apply Array.ext'
    simpa using ha
  | cons y ys ih =>
    intro a pre mid n ha hn hm
    cases mid with
    | nil => simp at hm
    | cons q mid' =>
      have hsz : n < a.size := by
        rw [← Array.length_toList, ha]; simp [← hn]
      rw [writeIfInBounds_cons a n y ys hsz]
      rw [ih (a.set n y hsz) (pre ++ [y]) mid' (n + 1)
            (by rw [Array.toList_set, ha, ← hn, set_append_length]; simp)
            (by simp [hn]) (by simpa using hm)]
      simp

/-- The single chunk the kernel emits for the empty message. -/
theorem padChunk_eq (lb : List UInt8) (h8 : lb.length = 8)
    (h : 0 < (Array.replicate 64 (0x00 : UInt8)).size) :
    Array.writeIfInBounds ((Array.replicate 64 (0x00 : UInt8)).set 0 0x80 h) 56 lb
      = ⟨(0x80 : UInt8) :: (List.replicate 55 (0x00 : UInt8) ++ lb)⟩ := by
  refine writeIfInBounds_eq lb _ ((0x80 : UInt8) :: List.replicate 55 (0x00 : UInt8))
    (List.replicate 8 (0x00 : UInt8)) 56 ?_ (by simp) (by simp [h8])
  rw [Array.toList_set, Array.toList_replicate,
    show (64 : Nat) = 63 + 1 from rfl, List.replicate_succ]
  simp [show (63 : Nat) = 55 + 8 from rfl]

/-! #### Parsing a padded message into blocks -/

/-- No blocks parse out of the empty message. -/
theorem blocks_nil : FIPS.blocks ([] : List UInt8) = [] := rfl

/-- Parsing splits off a sixty-four byte prefix as one block. -/
theorem blocks_append_64 (p rest : List UInt8) (hp : p.length = 64) :
    FIPS.blocks (p ++ rest) = p :: FIPS.blocks rest := by
  have hlen : (p ++ rest).length / 64 = rest.length / 64 + 1 := by
    rw [List.length_append, hp]; omega
  rw [FIPS.blocks, hlen, FIPS.blocksByCount, List.take_left' hp, List.drop_left' hp,
    FIPS.blocks]

/-- A padded message of exactly one block parses to exactly that block. -/
theorem blocks_of_length_64 (l : List UInt8) (h : l.length = 64) :
    FIPS.blocks l = [l] := by
  simpa [blocks_nil] using blocks_append_64 l [] h

/-! #### The four branches of the kernel's chunk walk -/

/-- With no bytes left, the kernel emits one all-padding chunk. -/
theorem toChunks_nil (lb : Bytes) (n : Nat) (xs : Bytes)
    (h : 0 < (Array.replicate 64 (0x00 : UInt8)).size) :
    Bytes.toChunks lb n.succ xs 0
      = [Array.writeIfInBounds ((Array.replicate 64 (0x00 : UInt8)).set 0 0x80 h) 56 lb] :=
  Bytes.toChunks.eq_2 lb xs n

/-- With sixty-four or more bytes left, the kernel peels a chunk and recurses. -/
theorem toChunks_add_64 (lb : Bytes) (k : Nat) (xs : Bytes) (len : Nat) :
    Bytes.toChunks lb k.succ xs (len + 64)
      = (List.splitToArray 64 xs 0).1
          :: Bytes.toChunks lb k (List.splitToArray 64 xs 0).2 len := rfl

/-- With fifty-six to sixty-three bytes left, the length no longer fits beside
them, so the kernel emits two chunks. -/
theorem toChunks_add_56 (lb : Bytes) (n j : Nat) (xs : Bytes) (hj : j < 8) :
    Bytes.toChunks lb n.succ xs (j + 56)
      = [⟨xs ++ (0x80 : UInt8) :: List.replicate (64 - (xs.length + 1)) (0x00 : UInt8)⟩,
         ⟨List.replicate 56 (0x00 : UInt8) ++ lb⟩] :=
  Bytes.toChunks.eq_4 lb xs n j (by omega)

/-- With one to fifty-five bytes left, message, padding and length all fit in
one chunk. -/
theorem toChunks_lt_56 (lb : Bytes) (n : Nat) (xs : Bytes) (len : Nat)
    (h1 : 0 < len) (h2 : len < 56) :
    Bytes.toChunks lb n.succ xs len
      = [⟨xs ++ (0x80 : UInt8) :: List.replicate (64 - (xs.length + 9)) (0x00 : UInt8)
            ++ lb⟩] :=
  Bytes.toChunks.eq_5 lb xs len n (by omega) (by intro len' hl; omega) (by intro m hl; omega)

/-! #### The walk is FIPS 180-4's padding and parsing -/

/-- The kernel's chunk walk produces exactly the blocks FIPS 180-4 parses the
padded message into.

The fuel `(len / 64).succ` is the kernel's own, and it is exactly enough: each
step consumes sixty-four bytes, and the last step spends what is left. The
`Array.mk` on the right is where the two representations meet — the kernel's
chunks are arrays holding precisely the bytes of the standard's blocks. -/
theorem toChunks_eq (lenBytes : List UInt8) (h8 : lenBytes.length = 8) :
    ∀ (len : Nat) (m : List UInt8), m.length = len →
      Bytes.toChunks lenBytes (len / 64).succ m len
        = (FIPS.blocks (m ++ ((0x80 : UInt8) ::
            (List.replicate (FIPS.padZeros len) (0x00 : UInt8) ++ lenBytes)))).map Array.mk := by
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro m hm
    rcases Nat.lt_or_ge len 64 with hlt | hge
    · rcases Nat.eq_zero_or_pos len with rfl | hpos
      · have hm0 : m = [] := by simpa using hm
        subst hm0
        rw [show (0 : Nat) / 64 = 0 from rfl, toChunks_nil lenBytes 0 [] (by simp),
          padChunk_eq lenBytes h8, show FIPS.padZeros 0 = 55 from rfl]
        rw [blocks_of_length_64 _ (by simp [h8])]
        simp
      · rcases Nat.lt_or_ge len 56 with h56 | h56
        · rw [show len / 64 = 0 from by omega,
            toChunks_lt_56 lenBytes 0 m len hpos h56,
            show FIPS.padZeros len = 55 - len from by unfold FIPS.padZeros; omega, hm]
          rw [blocks_of_length_64 _ (by simp [h8, hm]; omega)]
          simp [show 64 - (len + 9) = 55 - len from by omega]
        · obtain ⟨j, rfl⟩ : ∃ j, len = j + 56 := ⟨len - 56, by omega⟩
          have hj : j < 8 := by omega
          rw [show (j + 56) / 64 = 0 from by omega,
            toChunks_add_56 lenBytes 0 j m hj,
            show FIPS.padZeros (j + 56) = (7 - j) + 56 from by unfold FIPS.padZeros; omega,
            List.replicate_add, hm]
          rw [show (m ++ ((0x80 : UInt8) :: (List.replicate (7 - j) (0x00 : UInt8)
                    ++ List.replicate 56 (0x00 : UInt8) ++ lenBytes)))
                = (m ++ ((0x80 : UInt8) :: List.replicate (7 - j) (0x00 : UInt8)))
                    ++ (List.replicate 56 (0x00 : UInt8) ++ lenBytes) from by simp]
          rw [blocks_append_64 _ _ (by simp [hm]; omega),
            blocks_of_length_64 _ (by simp [h8])]
          simp [show 64 - (j + 56 + 1) = 7 - j from by omega]
    · obtain ⟨len', rfl⟩ : ∃ len', len = len' + 64 := ⟨len - 64, by omega⟩
      rw [show (len' + 64) / 64 = (len' / 64).succ from by omega,
        toChunks_add_64, splitToArray_eq 64 m 0 (by omega)]
      dsimp only
      rw [ih len' (by omega) (m.drop 64) (by simp [hm]),
        show FIPS.padZeros (len' + 64) = FIPS.padZeros len' from by
          unfold FIPS.padZeros; omega]
      have h64 : (m.take 64).length = 64 := by rw [List.length_take, hm]; omega
      conv_rhs => rw [← List.take_append_drop 64 m, List.append_assoc]
      rw [blocks_append_64 (m.take 64) _ h64]
      simp

/-! ### Composition

What remains between one block and the whole hash is only the walk over the
blocks. The kernel's chunks are arrays of exactly the reference's block bytes,
so `List.foldl_map` lines the two walks up. -/

/-- The kernel's chunk walk is the standard's block walk. -/
theorem foldl_consumeChunk_eq (H : Vector UInt32 8) (bs : List (List UInt8)) :
    List.foldl consumeChunk H (bs.map Array.mk)
      = List.foldl (fun H b => FIPS.compress H (FIPS.toWords b)) H bs := by
  rw [List.foldl_map]
  induction bs generalizing H with
  | nil => simp
  | cons b bs ih => rw [List.foldl_cons, List.foldl_cons, consumeChunk_eq, ih]

/-- The length field FIPS 180-4 §5.1.1 appends is eight bytes wide. -/
theorem length_toBytes (x : UInt64) : (UInt64.toBytes x).length = 8 := rfl

/-- The kernel's initial state is the standard's `H{0}`. Like
`roundConstants_eq` this is `rfl`, and states that two independent
transcriptions of a FIPS 180-4 table agree. -/
theorem initChunk_eq : initChunk = FIPS.H0 := rfl

end SHA256

/-- **Jaune's SHA-256 is SHA-256 as published.**

`Bytes.sha256` — the optimized kernel in `Jaune/Hash.lean`, padding included —
computes exactly the function FIPS 180-4 defines, on every input.

Read the right-hand side against the standard rather than against the kernel:
that is what it is for, and checking it is the one thing this theorem cannot do
for a reader. `TRUSTED.md` states what the theorem does and does not claim. -/
theorem Bytes.sha256_eq_fips (m : Bytes) : Bytes.sha256 m = SHA256.FIPS.hash m := by
  show SHA256.run m = SHA256.FIPS.hash m
  have hchunks : SHA256.Bytes.toChunks (UInt64.toBytes (m.length * 8).toUInt64)
      (m.length / 64).succ m m.length = (SHA256.FIPS.blocks (SHA256.FIPS.pad m)).map Array.mk := by
    rw [SHA256.toChunks_eq _ (SHA256.length_toBytes _) m.length m rfl, SHA256.FIPS.pad,
      Nat.mul_comm 8 m.length]
  simp only [SHA256.run, SHA256.FIPS.hash, SHA256.FIPS.hashWords, hchunks,
    SHA256.foldl_consumeChunk_eq, SHA256.initChunk_eq]

end Jaune
