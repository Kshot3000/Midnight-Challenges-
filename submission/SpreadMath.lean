import Solution.MidnightSHA256Pareto.Config
import Midnight.SHA256.Semantics.Rotations
import Midnight.SHA256.Semantics.Bitwise
import Midnight.SHA256.WitnessSemantics
import Midnight.SHA256.Spec

/-! # Arithmetic of the spread representation for the II2-9fix-3D SHA-256 circuit

Pure number theory over `Nat` (plus identities in `Midnight.F`) used by the `II2` circuit
proofs. Everything lives in `II2.Math`. The spread function is `Midnight.SHA256.spread`; the SHA
spec functions are those of `Specs.SHA256`; `rotCoef`, `wE`, `wA`, `f0`, `f1`, and `spreadMask`
come from `Solution.MidnightSHA256Pareto.Config`.
-/

namespace II2.Math

open Midnight.SHA256 (spread)
open Midnight (F)

/-! ## 1. Spread basics -/

theorem spread_0 : spread 0 = 0 := Midnight.SHA256.Semantics.spread_zero

theorem spread_rec (n : Nat) : spread n = n % 2 + 4 * spread (n / 2) :=
  Midnight.SHA256.Semantics.spread_unfold n

theorem spread_1 : spread 1 = 1 := by
  rw [spread_rec]; simp

theorem spread_2 : spread 2 = 4 := by
  rw [spread_rec]; simp [spread_1]

theorem spread_3 : spread 3 = 5 := by
  rw [spread_rec]; simp [spread_1]

/-- Spread on a bit is the identity. -/
theorem spread_of_lt_two {b : Nat} (h : b < 2) : spread b = b := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · exact spread_0
  · exact spread_1

/-- Values of spread on two-bit inputs, as a closed formula: `0, 1, 4, 5`. -/
theorem spread_of_lt_four {n : Nat} (h : n < 4) : spread n = n % 2 + 4 * (n / 2) := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl | rfl
  · exact spread_0
  · exact spread_1
  · exact spread_2
  · exact spread_3

theorem spread_lt_four_pow {x n : Nat} (h : x < 2 ^ n) : spread x < 4 ^ n := by
  have := Midnight.SHA256.Semantics.spread_lt h
  rwa [pow_mul, show (2 : Nat) ^ 2 = 4 by norm_num] at this

/-- Concatenation: the high part moves by twice as many bits. -/
theorem spread_append {x : Nat} (n y : Nat) (h : x < 2 ^ n) :
    spread (x + 2 ^ n * y) = spread x + 4 ^ n * spread y := by
  rw [Midnight.SHA256.Semantics.spread_concat n y h, pow_mul]
  norm_num

theorem spread_two_pow_mul (n y : Nat) : spread (2 ^ n * y) = 4 ^ n * spread y := by
  simpa [spread_0] using spread_append (x := 0) n y (by positivity)

theorem spread_testBit_two_mul (n i : Nat) : (spread n).testBit (2 * i) = n.testBit i :=
  Midnight.SHA256.Semantics.spread_testBit_even n i

theorem spread_testBit_two_mul_add_one (n i : Nat) : (spread n).testBit (2 * i + 1) = false :=
  Midnight.SHA256.Semantics.spread_testBit_odd n i

theorem spread_injective : Function.Injective spread := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← spread_testBit_two_mul a i, h, spread_testBit_two_mul]

theorem spread_inj {a b : Nat} : spread a = spread b ↔ a = b :=
  spread_injective.eq_iff

theorem le_spread (n : Nat) : n ≤ spread n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [spread_rec]
      have := ih (n / 2) (by omega)
      omega

/-! ## 2. Chunk recomposition (Norm 10-10-10-2, E 6-5-10-2-2-7, A 2-10-2-8-10) -/

theorem spread_chunks {u0 u1 u2 t : Nat} (h0 : u0 < 2 ^ 10) (h1 : u1 < 2 ^ 10)
    (h2 : u2 < 2 ^ 10) (_ht : t < 4) :
    spread u0 + 4 ^ 10 * spread u1 + 4 ^ 20 * spread u2 + 4 ^ 30 * spread t =
      spread (u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * t) := by
  have e3 : u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * t =
      u0 + 2 ^ 10 * (u1 + 2 ^ 10 * (u2 + 2 ^ 10 * t)) := by ring
  rw [e3, spread_append 10 _ h0, spread_append 10 _ h1, spread_append 10 _ h2]
  ring

theorem chunks_lt {u0 u1 u2 t : Nat} (h0 : u0 < 2 ^ 10) (h1 : u1 < 2 ^ 10)
    (h2 : u2 < 2 ^ 10) (ht : t < 4) :
    u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * t < 2 ^ 32 := by
  omega

/-- Spread of an II2 E word: limbs `(0,6), (6,5), (11,10), (21,2), (23,2), (25,7)`. -/
theorem spread_eWord {e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) :
    spread (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4) =
      spread e0 + 4 ^ 6 * spread e1 + 4 ^ 11 * spread e2 + 4 ^ 21 * spread e2a +
        4 ^ 23 * spread e2b + 4 ^ 25 * spread e4 := by
  have e : e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4 =
      e0 + 2 ^ 6 * (e1 + 2 ^ 5 * (e2 + 2 ^ 10 * (e2a + 2 ^ 2 * (e2b + 2 ^ 2 * e4)))) := by ring
  rw [e, spread_append 6 _ h0, spread_append 5 _ h1, spread_append 10 _ h2,
    spread_append 2 _ h2a, spread_append 2 _ h2b]
  ring

/-- Spread of an II2 A word: limbs `(0,2), (2,10), (12,2), (14,8), (22,10)`. -/
theorem spread_aWord {a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) :
    spread (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) =
      spread a0 + 4 ^ 2 * spread a1 + 4 ^ 12 * spread a12 + 4 ^ 14 * spread a3 +
        4 ^ 22 * spread a4 := by
  have e : a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4 =
      a0 + 2 ^ 2 * (a1 + 2 ^ 10 * (a12 + 2 ^ 2 * (a3 + 2 ^ 8 * a4))) := by ring
  rw [e, spread_append 2 _ h0, spread_append 10 _ h1, spread_append 2 _ h12,
    spread_append 8 _ h3]
  ring

/-- The honest chunking of a 32-bit word (10-10-10-2). -/
theorem chunks_of_word {u : Nat} (h : u < 2 ^ 32) :
    u = u % 2 ^ 10 + 2 ^ 10 * (u / 2 ^ 10 % 2 ^ 10) + 2 ^ 20 * (u / 2 ^ 20 % 2 ^ 10) +
      2 ^ 30 * (u / 2 ^ 30) ∧ u / 2 ^ 30 < 4 := by
  omega

/-- Horner-form spread plane accumulation matching `Norm-0`, `Norm-1`, `Xor-2`/`Maj-2`. -/
theorem norm_horner {u0 u1 u2 u3 v0 v1 v2 v3 : Nat}
    (hu0 : u0 < 2 ^ 10) (hu1 : u1 < 2 ^ 10) (hu2 : u2 < 2 ^ 10) (hu3 : u3 < 4)
    (hv0 : v0 < 2 ^ 10) (hv1 : v1 < 2 ^ 10) (hv2 : v2 < 2 ^ 10) (hv3 : v3 < 4) :
    4 ^ 10 * (4 ^ 10 * (4 ^ 10 * (spread u3 + 2 * spread v3) + (spread u2 + 2 * spread v2)) +
      (spread u1 + 2 * spread v1)) + (spread u0 + 2 * spread v0) =
      spread (u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * u3) +
        2 * spread (v0 + 2 ^ 10 * v1 + 2 ^ 20 * v2 + 2 ^ 30 * v3) := by
  rw [← spread_chunks hu0 hu1 hu2 hu3, ← spread_chunks hv0 hv1 hv2 hv3]
  ring

/-! ## 3. Normalisation -/

/-- Completeness direction: a sum of three spread words splits into XOR and majority planes. -/
theorem spread_add_three_eq (x y z : Nat) :
    spread x + spread y + spread z =
      spread (x ^^^ y ^^^ z) + 2 * spread (Specs.SHA256.Maj x y z) :=
  Midnight.SHA256.Semantics.spread_add_three x y z

theorem spread_add_two_eq (x y : Nat) :
    spread x + spread y = spread (x ^^^ y) + 2 * spread (x &&& y) :=
  Midnight.SHA256.Semantics.spread_add_two x y

/-- The even/odd planes of a number are unique. -/
theorem spread_planes_inj {a b c d : Nat} (h : spread a + 2 * spread b = spread c + 2 * spread d) :
    a = c ∧ b = d :=
  Midnight.SHA256.Semantics.interleave_injective h

/-- Normalisation of a sum of three spread words. No bounds are needed. -/
theorem normalise3 {u v x y z : Nat}
    (h : spread u + 2 * spread v = spread x + spread y + spread z) :
    u = x ^^^ y ^^^ z ∧ v = Specs.SHA256.Maj x y z :=
  Midnight.SHA256.Semantics.spread_triple_sound h.symm

/-- Normalisation of a sum of two spread words. No bounds are needed. -/
theorem normalise2 {u v x y : Nat}
    (h : spread u + 2 * spread v = spread x + spread y) :
    u = x ^^^ y ∧ v = x &&& y :=
  Midnight.SHA256.Semantics.spread_pair_sound h.symm

/-- Odd-plane form (the maj block, `2 * spread u + spread v = spread x + spread y + spread z`). -/
theorem normalise3_odd {u v x y z : Nat}
    (h : 2 * spread u + spread v = spread x + spread y + spread z) :
    u = Specs.SHA256.Maj x y z ∧ v = x ^^^ y ^^^ z := by
  have := normalise3 (u := v) (v := u) (x := x) (y := y) (z := z) (by omega)
  exact ⟨this.2, this.1⟩

/-- Odd-plane form with two inputs. -/
theorem normalise2_odd {u v x y : Nat}
    (h : 2 * spread u + spread v = spread x + spread y) :
    u = x &&& y ∧ v = x ^^^ y := by
  have := normalise2 (u := v) (v := u) (x := x) (y := y) (by omega)
  exact ⟨this.2, this.1⟩

theorem xor_lt_two_pow32 {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : x ^^^ y < 2 ^ 32 :=
  Nat.xor_lt_two_pow hx hy

theorem and_lt_two_pow32 {x y : Nat} (hx : x < 2 ^ 32) : x &&& y < 2 ^ 32 :=
  lt_of_le_of_lt Nat.and_le_left hx

theorem maj_lt {x y z : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    Specs.SHA256.Maj x y z < 2 ^ 32 := by
  unfold Specs.SHA256.Maj
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (and_lt_two_pow32 hx) (and_lt_two_pow32 hx))
    (and_lt_two_pow32 hy)

/-! ## 4. Even/odd split (honest prover) -/

/-- `Witness.evenBits` and `Witness.oddBits` (CleanMidnight's `compactEven` of `s` and of `s >>> 1`)
are the even-position and odd-position bits. -/
theorem spread_evenBits_add_oddBits {s : Nat} (h : s < 2 ^ 64) :
    spread (Midnight.SHA256.Witness.evenBits s) +
      2 * spread (Midnight.SHA256.Witness.oddBits s) = s :=
  Midnight.SHA256.Witness.interleave_even_odd s h

theorem evenBits_lt32 (s : Nat) : Midnight.SHA256.Witness.evenBits s < 2 ^ 32 :=
  Midnight.SHA256.Witness.evenBits_lt s

theorem oddBits_lt32 (s : Nat) : Midnight.SHA256.Witness.oddBits s < 2 ^ 32 :=
  Midnight.SHA256.Witness.oddBits_lt s

/-- Existence form of the split. -/
theorem exists_planes {s : Nat} (h : s < 2 ^ 64) :
    ∃ u v, u < 2 ^ 32 ∧ v < 2 ^ 32 ∧ spread u + 2 * spread v = s :=
  ⟨_, _, evenBits_lt32 s, oddBits_lt32 s, spread_evenBits_add_oddBits h⟩

/-! ## 5. Complement -/

theorem spreadMask_eq : II2.spreadMask = 0x5555555555555555 := by decide

theorem spreadMask_eq_spread : II2.spreadMask = spread (2 ^ 32 - 1) := by
  rw [Midnight.SHA256.Semantics.spread_mask32, spreadMask_eq]

theorem not32_eq_complement (e : Nat) :
    Specs.SHA256.not32 e = Midnight.SHA256.Semantics.complement 32 e := rfl

theorem not32_lt {e : Nat} (h : e < 2 ^ 32) : Specs.SHA256.not32 e < 2 ^ 32 :=
  Midnight.SHA256.Semantics.complement_lt h

theorem not32_eq_sub {e : Nat} (h : e < 2 ^ 32) : Specs.SHA256.not32 e = 2 ^ 32 - 1 - e := by
  have h1 : e &&& Specs.SHA256.not32 e = 0 :=
    Midnight.SHA256.Semantics.and_complement_eq_zero h
  have h2 : e ^^^ Specs.SHA256.not32 e = 2 ^ 32 - 1 := by
    simp [Specs.SHA256.not32]
  have h3 := Nat.sum_eq_xor_plus_twice_and e (Specs.SHA256.not32 e)
  rw [h1, h2] at h3
  omega

theorem spread_add_spread_not32 {e : Nat} (h : e < 2 ^ 32) :
    spread e + spread (Specs.SHA256.not32 e) = II2.spreadMask := by
  rw [spreadMask_eq_spread]
  exact Midnight.SHA256.Semantics.spread_complement h

theorem spread_le_spreadMask {e : Nat} (h : e < 2 ^ 32) : spread e ≤ II2.spreadMask := by
  have := spread_add_spread_not32 h
  omega

theorem spreadMask_sub_spread {e : Nat} (h : e < 2 ^ 32) :
    II2.spreadMask - spread e = spread (Specs.SHA256.not32 e) := by
  have := spread_add_spread_not32 h
  omega

/-- Field form of the complement (`spread (~e) = spreadMask - spread e`). -/
theorem spread_not32_field {e : Nat} (h : e < 2 ^ 32) :
    (spread (Specs.SHA256.not32 e) : F) = (II2.spreadMask : F) - (spread e : F) := by
  rw [← spread_add_spread_not32 h]
  push_cast
  ring

theorem spread_planes_lt {u v : Nat} (hu : u < 2 ^ 32) (hv : v < 2 ^ 32) :
    spread u + 2 * spread v < 2 ^ 64 := by
  have := spread_le_spreadMask hu
  have := spread_le_spreadMask hv
  rw [spreadMask_eq] at *
  omega

theorem spread_add_three_lt {x y z : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    spread x + spread y + spread z < 2 ^ 64 := by
  have := spread_le_spreadMask hx
  have := spread_le_spreadMask hy
  have := spread_le_spreadMask hz
  rw [spreadMask_eq] at *
  omega

/-! ## 6. Choice -/

theorem choice_add {e : Nat} (he : e < 2 ^ 32) (f g : Nat) :
    (e &&& f) + (Specs.SHA256.not32 e &&& g) = Specs.SHA256.Ch e f g :=
  Midnight.SHA256.Semantics.choice_add_eq_xor he f g

theorem Ch_lt {e : Nat} (he : e < 2 ^ 32) (f g : Nat) : Specs.SHA256.Ch e f g < 2 ^ 32 :=
  Nat.xor_lt_two_pow (and_lt_two_pow32 he) (and_lt_two_pow32 (not32_lt he))

theorem choice_add_lt {e : Nat} (he : e < 2 ^ 32) (f g : Nat) :
    (e &&& f) + (Specs.SHA256.not32 e &&& g) < 2 ^ 32 := by
  rw [choice_add he]; exact Ch_lt he f g

/-! ## 7. Rotations and shifts on piece decompositions

A piece list is least significant first, each entry `(width, value)`. Starting at offset `base`,
piece `i` sits at offset `o_i = base + Σ_{j<i} width_j`. -/

abbrev Pieces := List (Nat × Nat)

/-- Total width. -/
def piecesWidth : Pieces → Nat
  | [] => 0
  | (l, _) :: ps => l + piecesWidth ps

/-- Every piece fits in its width. -/
def PiecesBounded (ps : Pieces) : Prop := ∀ p ∈ ps, p.2 < 2 ^ p.1

/-- The piece boundaries: every piece offset, and the end. A rotation or shift amount that is a
boundary straddles no piece. -/
def piecesBoundaries (base : Nat) : Pieces → List Nat
  | [] => [base]
  | (l, _) :: ps => base :: piecesBoundaries (base + l) ps

/-- `Σ_i 2^(o_i) * p_i`. -/
def piecesPlain (base : Nat) : Pieces → Nat
  | [] => 0
  | (l, v) :: ps => 2 ^ base * v + piecesPlain (base + l) ps

/-- `Σ_i c(o_i) * spread p_i`. -/
def spreadWeighted (c : Nat → Nat) (base : Nat) : Pieces → Nat
  | [] => 0
  | (l, v) :: ps => c base * spread v + spreadWeighted c (base + l) ps

section Pieces

theorem piecesBounded_cons {p : Nat × Nat} {ps : Pieces} :
    PiecesBounded (p :: ps) ↔ p.2 < 2 ^ p.1 ∧ PiecesBounded ps := by
  simp [PiecesBounded]

theorem piecesBounded_append {ps qs : Pieces} :
    PiecesBounded (ps ++ qs) ↔ PiecesBounded ps ∧ PiecesBounded qs := by
  simp only [PiecesBounded, List.mem_append]
  constructor
  · intro h; exact ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩
  · rintro ⟨h1, h2⟩ p (hp | hp)
    · exact h1 p hp
    · exact h2 p hp

theorem piecesWidth_append (ps qs : Pieces) :
    piecesWidth (ps ++ qs) = piecesWidth ps + piecesWidth qs := by
  induction ps with
  | nil => simp [piecesWidth]
  | cons p ps ih => obtain ⟨l, v⟩ := p; simp [piecesWidth, ih]; omega

theorem piecesPlain_base (base : Nat) (ps : Pieces) :
    piecesPlain base ps = 2 ^ base * piecesPlain 0 ps := by
  induction ps generalizing base with
  | nil => simp [piecesPlain]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    simp only [piecesPlain, Nat.zero_add]
    rw [ih (base + l), ih l, pow_add]
    ring

theorem piecesPlain_append (base : Nat) (ps qs : Pieces) :
    piecesPlain base (ps ++ qs) = piecesPlain base ps + piecesPlain (base + piecesWidth ps) qs := by
  induction ps generalizing base with
  | nil => simp [piecesPlain, piecesWidth]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    simp only [List.cons_append, piecesPlain, piecesWidth, ih (base + l)]
    rw [Nat.add_assoc base l]
    ring

theorem spreadWeighted_append (c : Nat → Nat) (base : Nat) (ps qs : Pieces) :
    spreadWeighted c base (ps ++ qs) =
      spreadWeighted c base ps + spreadWeighted c (base + piecesWidth ps) qs := by
  induction ps generalizing base with
  | nil => simp [spreadWeighted, piecesWidth]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    simp only [List.cons_append, spreadWeighted, piecesWidth, ih (base + l)]
    rw [Nat.add_assoc base l]
    ring

theorem spreadWeighted_base (c : Nat → Nat) (base : Nat) (ps : Pieces) :
    spreadWeighted c base ps = spreadWeighted (fun o => c (base + o)) 0 ps := by
  induction ps generalizing base c with
  | nil => simp [spreadWeighted]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    simp only [spreadWeighted, Nat.add_zero, Nat.zero_add]
    rw [ih c (base + l), ih (fun o => c (base + o)) l]
    simp only [Nat.add_assoc]

theorem spreadWeighted_add (c d : Nat → Nat) (base : Nat) (ps : Pieces) :
    spreadWeighted (fun o => c o + d o) base ps =
      spreadWeighted c base ps + spreadWeighted d base ps := by
  induction ps generalizing base with
  | nil => simp [spreadWeighted]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    simp only [spreadWeighted, ih]
    ring

theorem spreadWeighted_mul (k : Nat) (c : Nat → Nat) (base : Nat) (ps : Pieces) :
    spreadWeighted (fun o => k * c o) base ps = k * spreadWeighted c base ps := by
  induction ps generalizing base with
  | nil => simp [spreadWeighted]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    simp only [spreadWeighted, ih]
    ring

theorem spreadWeighted_zero (base : Nat) (ps : Pieces) :
    spreadWeighted (fun _ => 0) base ps = 0 := by
  induction ps generalizing base with
  | nil => simp [spreadWeighted]
  | cons p ps ih => obtain ⟨l, v⟩ := p; simp [spreadWeighted, ih]

theorem spreadWeighted_list_sum (c : Nat → Nat → Nat) (rs : List Nat) (base : Nat)
    (ps : Pieces) :
    spreadWeighted (fun o => (rs.map fun r => c r o).sum) base ps =
      (rs.map fun r => spreadWeighted (c r) base ps).sum := by
  induction rs with
  | nil => simpa using spreadWeighted_zero base ps
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [spreadWeighted_add (c r) (fun o => (rs.map fun r => c r o).sum), ih]

/-- Only the coefficients at the offsets of nonzero-width pieces matter. -/
theorem spreadWeighted_congr {c d : Nat → Nat} {base : Nat} {ps : Pieces}
    (hb : PiecesBounded ps)
    (h : ∀ o, base ≤ o → o < base + piecesWidth ps → c o = d o) :
    spreadWeighted c base ps = spreadWeighted d base ps := by
  induction ps generalizing base with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    rw [piecesBounded_cons] at hb
    simp only [spreadWeighted, piecesWidth] at h ⊢
    rw [ih hb.2 (fun o h1 h2 => h o (by omega) (by omega))]
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · have : v = 0 := by simpa using hb.1
      simp [this]
    · rw [h base le_rfl (by omega)]

theorem piecesPlain_lt {ps : Pieces} (hb : PiecesBounded ps) :
    piecesPlain 0 ps < 2 ^ piecesWidth ps := by
  induction ps with
  | nil => simp [piecesPlain, piecesWidth]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    rw [piecesBounded_cons] at hb
    simp only [piecesPlain, piecesWidth, Nat.zero_add, pow_zero, Nat.one_mul]
    rw [piecesPlain_base, pow_add]
    have h1 := ih hb.2
    have h2 : v < 2 ^ l := hb.1
    have : v + 2 ^ l * piecesPlain 0 ps ≤ 2 ^ l - 1 + 2 ^ l * (2 ^ piecesWidth ps - 1) := by
      gcongr <;> omega
    have hpos : 1 ≤ 2 ^ piecesWidth ps := Nat.one_le_two_pow
    have hpos' : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    calc v + 2 ^ l * piecesPlain 0 ps ≤ 2 ^ l - 1 + 2 ^ l * (2 ^ piecesWidth ps - 1) := this
      _ < 2 ^ l * 2 ^ piecesWidth ps := by
        rw [Nat.mul_sub, Nat.mul_one]
        have : 2 ^ l ≤ 2 ^ l * 2 ^ piecesWidth ps := Nat.le_mul_of_pos_right _ hpos
        omega

/-- The spread of the word is `Σ_i 4^(o_i) * spread p_i`. -/
theorem spread_piecesPlain {ps : Pieces} (hb : PiecesBounded ps) (base : Nat) :
    spread (piecesPlain base ps) = spreadWeighted (fun o => 4 ^ o) base ps := by
  induction ps generalizing base with
  | nil => simp [piecesPlain, spreadWeighted]
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    rw [piecesBounded_cons] at hb
    simp only [piecesPlain, spreadWeighted]
    rw [← ih hb.2 (base + l), piecesPlain_base (base + l)]
    have e1 : 2 ^ base * v + 2 ^ (base + l) * piecesPlain 0 ps =
        2 ^ base * (v + 2 ^ l * piecesPlain 0 ps) := by
      ring
    rw [e1, spread_two_pow_mul, spread_append l _ hb.1,
      show 2 ^ (base + l) * piecesPlain 0 ps = 2 ^ base * (2 ^ l * piecesPlain 0 ps) by ring,
      spread_two_pow_mul, spread_two_pow_mul]
    ring

/-- A boundary splits the piece list. -/
theorem split_of_mem_piecesBoundaries {base r : Nat} {ps : Pieces}
    (h : r ∈ piecesBoundaries base ps) :
    ∃ lo hi, ps = lo ++ hi ∧ base + piecesWidth lo = r := by
  induction ps generalizing base with
  | nil =>
    simp only [piecesBoundaries, List.mem_singleton] at h
    exact ⟨[], [], rfl, by simp [piecesWidth, h]⟩
  | cons p ps ih =>
    obtain ⟨l, v⟩ := p
    simp only [piecesBoundaries, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨[], (l, v) :: ps, rfl, by simp [piecesWidth]⟩
    · obtain ⟨lo, hi, rfl, hw⟩ := ih h
      exact ⟨(l, v) :: lo, hi, rfl, by simp only [piecesWidth]; omega⟩

/-- General rotation lemma: if the pieces tile `[0, 32)` and `r` is a piece boundary, the spread
of the rotated word is `Σ_i 4^((o_i + 32 - r) % 32) * spread p_i`. -/
theorem spread_rotRight32_pieces {ps : Pieces} (hb : PiecesBounded ps) (hw : piecesWidth ps = 32)
    {r : Nat} (hr : r < 32) (hmem : r ∈ piecesBoundaries 0 ps) :
    spread (rotRight32 (piecesPlain 0 ps) r) =
      spreadWeighted (fun o => 4 ^ ((o + 32 - r) % 32)) 0 ps := by
  obtain ⟨lo, hi, rfl, hlo⟩ := split_of_mem_piecesBoundaries hmem
  rw [Nat.zero_add] at hlo
  subst hlo
  rw [piecesBounded_append] at hb
  rw [piecesWidth_append] at hw
  have hL := piecesPlain_lt hb.1
  have hH := piecesPlain_lt hb.2
  have hword :
      piecesPlain 0 (lo ++ hi) = piecesPlain 0 lo + 2 ^ piecesWidth lo * piecesPlain 0 hi := by
    rw [piecesPlain_append, Nat.zero_add, piecesPlain_base (piecesWidth lo) hi]
  have hrot : rotRight32 (piecesPlain 0 (lo ++ hi)) (piecesWidth lo) =
      piecesPlain 0 hi + 2 ^ (32 - piecesWidth lo) * piecesPlain 0 lo := by
    simp only [rotRight32, Nat.mod_eq_of_lt hr, hword]
    have hpos : 0 < 2 ^ piecesWidth lo := by positivity
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hL, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt hL]
    ring
  have hHi : piecesPlain 0 hi < 2 ^ (32 - piecesWidth lo) := by
    rw [show 32 - piecesWidth lo = piecesWidth hi by omega]; exact hH
  rw [hrot, spread_append _ _ hHi, spread_piecesPlain hb.1, spread_piecesPlain hb.2,
    spreadWeighted_append, Nat.zero_add, ← spreadWeighted_mul,
    Nat.add_comm (spreadWeighted _ 0 lo)]
  congr 1
  · rw [spreadWeighted_base _ (piecesWidth lo) hi]
    apply spreadWeighted_congr hb.2
    intro o _ ho
    congr 1
    omega
  · apply spreadWeighted_congr hb.1
    intro o _ ho
    rw [← pow_add]
    congr 1
    omega

/-- General shift lemma: if `s` is a piece boundary, the spread of `w / 2^s` is
`Σ_{o_i ≥ s} 4^(o_i - s) * spread p_i`. -/
theorem spread_shiftRight_pieces {ps : Pieces} (hb : PiecesBounded ps) {s : Nat}
    (hmem : s ∈ piecesBoundaries 0 ps) :
    spread (piecesPlain 0 ps / 2 ^ s) =
      spreadWeighted (fun o => if o ≥ s then 4 ^ (o - s) else 0) 0 ps := by
  obtain ⟨lo, hi, rfl, hlo⟩ := split_of_mem_piecesBoundaries hmem
  rw [Nat.zero_add] at hlo
  subst hlo
  rw [piecesBounded_append] at hb
  have hL := piecesPlain_lt hb.1
  have hword :
      piecesPlain 0 (lo ++ hi) = piecesPlain 0 lo + 2 ^ piecesWidth lo * piecesPlain 0 hi := by
    rw [piecesPlain_append, Nat.zero_add, piecesPlain_base (piecesWidth lo) hi]
  have hpos : 0 < 2 ^ piecesWidth lo := by positivity
  rw [hword, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hL, Nat.zero_add,
    spread_piecesPlain hb.2, spreadWeighted_append, Nat.zero_add]
  have h1 : spreadWeighted
      (fun o => if o ≥ piecesWidth lo then 4 ^ (o - piecesWidth lo) else 0) 0 lo = 0 := by
    rw [spreadWeighted_congr (d := fun _ => 0) hb.1, spreadWeighted_zero]
    intro o _ ho
    simp only [Nat.zero_add] at ho
    simp [show ¬ o ≥ piecesWidth lo by omega]
  rw [h1, Nat.zero_add, spreadWeighted_base _ (piecesWidth lo) hi]
  apply spreadWeighted_congr hb.2
  intro o _ _
  simp

/-- The combination used by the gates: weights `II2.rotCoef o rots shr`. -/
theorem spreadWeighted_rotCoef {ps : Pieces} (hb : PiecesBounded ps) (hw : piecesWidth ps = 32)
    (rots : List Nat) (shr : Option Nat)
    (hrots : ∀ r ∈ rots, r < 32 ∧ r ∈ piecesBoundaries 0 ps)
    (hshr : ∀ s, shr = some s → s ∈ piecesBoundaries 0 ps) :
    spreadWeighted (fun o => II2.rotCoef o rots shr) 0 ps =
      (rots.map fun r => spread (rotRight32 (piecesPlain 0 ps) r)).sum +
        (match shr with | some s => spread (piecesPlain 0 ps / 2 ^ s) | none => 0) := by
  unfold II2.rotCoef
  rw [spreadWeighted_add, spreadWeighted_list_sum (fun r o => 4 ^ ((o + 32 - r) % 32))]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro r hr
    exact (spread_rotRight32_pieces hb hw (hrots r hr).1 (hrots r hr).2).symm
  · cases shr with
    | none => exact spreadWeighted_zero 0 ps
    | some s => exact (spread_shiftRight_pieces hb (hshr s rfl)).symm

end Pieces

/-! ### The four gate corollaries -/

section Corollaries

/-- The general lemma for three rotations (the Sigma functions). -/
theorem spreadWeighted_rot3 {ps : Pieces} (hb : PiecesBounded ps) (hw : piecesWidth ps = 32)
    {r1 r2 r3 : Nat}
    (h1 : r1 < 32 ∧ r1 ∈ piecesBoundaries 0 ps) (h2 : r2 < 32 ∧ r2 ∈ piecesBoundaries 0 ps)
    (h3 : r3 < 32 ∧ r3 ∈ piecesBoundaries 0 ps) :
    spreadWeighted (fun o => II2.rotCoef o [r1, r2, r3]) 0 ps =
      spread (rotRight32 (piecesPlain 0 ps) r1) + spread (rotRight32 (piecesPlain 0 ps) r2) +
        spread (rotRight32 (piecesPlain 0 ps) r3) := by
  have := spreadWeighted_rotCoef hb hw [r1, r2, r3] none (by simp [*]) (by simp)
  simpa [Nat.add_assoc] using this

/-- The general lemma for two rotations and a shift (the sigma functions). -/
theorem spreadWeighted_rot2_shr {ps : Pieces} (hb : PiecesBounded ps) (hw : piecesWidth ps = 32)
    {r1 r2 s : Nat}
    (h1 : r1 < 32 ∧ r1 ∈ piecesBoundaries 0 ps) (h2 : r2 < 32 ∧ r2 ∈ piecesBoundaries 0 ps)
    (hs : s ∈ piecesBoundaries 0 ps) :
    spreadWeighted (fun o => II2.rotCoef o [r1, r2] (some s)) 0 ps =
      spread (rotRight32 (piecesPlain 0 ps) r1) + spread (rotRight32 (piecesPlain 0 ps) r2) +
        spread (piecesPlain 0 ps / 2 ^ s) := by
  have := spreadWeighted_rotCoef hb hw [r1, r2] (some s) (by simp [*]) (by simp [*])
  simpa [Nat.add_assoc] using this

/-- Key identity used by `E-1` (`e1_z1`): offset 23 does not wrap past 32 relative to offset 21,
so `rotCoef 23 [6, 11, 25] = 16 * rotCoef 21 [6, 11, 25]`. -/
theorem rotCoef_e_23 :
    II2.rotCoef 23 [6, 11, 25] = 16 * II2.rotCoef 21 [6, 11, 25] := by
  decide

theorem wE_23 : II2.wE 23 = 16 * II2.wE 21 := by
  unfold II2.wE
  rw [rotCoef_e_23]
  push_cast
  ring

/-- Sigma1 input of an II2 E unit: pieces at offsets 0, 6, 11, 21, 23, 25 with widths
6, 5, 10, 2, 2, 7. -/
theorem sigma1E_spread {e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) (h4 : e4 < 2 ^ 7) :
    II2.rotCoef 0 [6, 11, 25] * spread e0 + II2.rotCoef 6 [6, 11, 25] * spread e1 +
        II2.rotCoef 11 [6, 11, 25] * spread e2 + II2.rotCoef 21 [6, 11, 25] * spread e2a +
        II2.rotCoef 23 [6, 11, 25] * spread e2b + II2.rotCoef 25 [6, 11, 25] * spread e4 =
      spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 6) +
        spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 11) +
        spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 25) := by
  have hb : PiecesBounded [(6, e0), (5, e1), (10, e2), (2, e2a), (2, e2b), (7, e4)] := by
    simp only [PiecesBounded, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq]
    exact ⟨h0, h1, h2, h2a, h2b, h4⟩
  have key := spreadWeighted_rot3 hb rfl (r1 := 6) (r2 := 11) (r3 := 25)
    (by simp [piecesBoundaries]) (by simp [piecesBoundaries]) (by simp [piecesBoundaries])
  have hp : piecesPlain 0 [(6, e0), (5, e1), (10, e2), (2, e2a), (2, e2b), (7, e4)] =
      e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4 := by
    simp only [piecesPlain]; ring
  have hl : spreadWeighted (fun o => II2.rotCoef o [6, 11, 25]) 0
        [(6, e0), (5, e1), (10, e2), (2, e2a), (2, e2b), (7, e4)] =
      II2.rotCoef 0 [6, 11, 25] * spread e0 + II2.rotCoef 6 [6, 11, 25] * spread e1 +
        II2.rotCoef 11 [6, 11, 25] * spread e2 + II2.rotCoef 21 [6, 11, 25] * spread e2a +
        II2.rotCoef 23 [6, 11, 25] * spread e2b + II2.rotCoef 25 [6, 11, 25] * spread e4 := by
    simp only [spreadWeighted, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]
  rw [hp, hl] at key
  exact key

/-- Sigma0 input of an A unit, with the 2-bit piece at offset 12 split into its two bits:
pieces (offset, width) = (0,2), (2,10), (12,1), (13,1), (14,8), (22,10). -/
theorem sigma0A_spread_bits {a0 a1 b12 b13 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : b12 < 2) (h13 : b13 < 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10) :
    II2.rotCoef 0 [2, 13, 22] * spread a0 + II2.rotCoef 2 [2, 13, 22] * spread a1 +
        II2.rotCoef 12 [2, 13, 22] * b12 + II2.rotCoef 13 [2, 13, 22] * b13 +
        II2.rotCoef 14 [2, 13, 22] * spread a3 + II2.rotCoef 22 [2, 13, 22] * spread a4 =
      spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * b12 + 2 ^ 13 * b13 + 2 ^ 14 * a3 +
          2 ^ 22 * a4) 2) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * b12 + 2 ^ 13 * b13 + 2 ^ 14 * a3 +
          2 ^ 22 * a4) 13) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * b12 + 2 ^ 13 * b13 + 2 ^ 14 * a3 +
          2 ^ 22 * a4) 22) := by
  have hb : PiecesBounded [(2, a0), (10, a1), (1, b12), (1, b13), (8, a3), (10, a4)] := by
    simp only [PiecesBounded, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
      forall_eq, pow_one]
    exact ⟨h0, h1, h12, h13, h3, h4⟩
  have key := spreadWeighted_rot3 hb rfl (r1 := 2) (r2 := 13) (r3 := 22)
    (by simp [piecesBoundaries]) (by simp [piecesBoundaries]) (by simp [piecesBoundaries])
  have hp : piecesPlain 0 [(2, a0), (10, a1), (1, b12), (1, b13), (8, a3), (10, a4)] =
      a0 + 2 ^ 2 * a1 + 2 ^ 12 * b12 + 2 ^ 13 * b13 + 2 ^ 14 * a3 + 2 ^ 22 * a4 := by
    simp only [piecesPlain]; ring
  have hl : spreadWeighted (fun o => II2.rotCoef o [2, 13, 22]) 0
        [(2, a0), (10, a1), (1, b12), (1, b13), (8, a3), (10, a4)] =
      II2.rotCoef 0 [2, 13, 22] * spread a0 + II2.rotCoef 2 [2, 13, 22] * spread a1 +
        II2.rotCoef 12 [2, 13, 22] * b12 + II2.rotCoef 13 [2, 13, 22] * b13 +
        II2.rotCoef 14 [2, 13, 22] * spread a3 + II2.rotCoef 22 [2, 13, 22] * spread a4 := by
    simp only [spreadWeighted, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, spread_of_lt_two h12,
      spread_of_lt_two h13]
  rw [hp, hl] at key
  exact key

/-- Sigma0 input of an A unit as the gate states it: the 2-bit piece `a12` at offset 12
contributes its low bit `a12 % 2` at offset 12 and its high bit `a12 / 2` at offset 13. -/
theorem sigma0A_spread {a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10) :
    II2.rotCoef 0 [2, 13, 22] * spread a0 + II2.rotCoef 2 [2, 13, 22] * spread a1 +
        II2.rotCoef 12 [2, 13, 22] * (a12 % 2) + II2.rotCoef 13 [2, 13, 22] * (a12 / 2) +
        II2.rotCoef 14 [2, 13, 22] * spread a3 + II2.rotCoef 22 [2, 13, 22] * spread a4 =
      spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 2) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 13) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 22) := by
  have hw : a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4 =
      a0 + 2 ^ 2 * a1 + 2 ^ 12 * (a12 % 2) + 2 ^ 13 * (a12 / 2) + 2 ^ 14 * a3 + 2 ^ 22 * a4 := by
    omega
  rw [hw]
  exact sigma0A_spread_bits h0 h1 (Nat.mod_lt _ (by norm_num)) (by omega) h3 h4

/-- The W piece layout with the 2-bit piece at offset 17 split into bits:
(offset, width) = (0,3), (3,4), (7,3), (10,7), (17,1), (18,1), (19,6), (25,7). -/
def wPieces (w0 w1 w2 w3 b17 b18 w5 w6 : Nat) : Pieces :=
  [(3, w0), (4, w1), (3, w2), (7, w3), (1, b17), (1, b18), (6, w5), (7, w6)]

theorem wPieces_bounded {w0 w1 w2 w3 b17 b18 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h17 : b17 < 2) (h18 : b18 < 2) (h5 : w5 < 2 ^ 6)
    (h6 : w6 < 2 ^ 7) : PiecesBounded (wPieces w0 w1 w2 w3 b17 b18 w5 w6) := by
  simp only [wPieces, PiecesBounded, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp,
    forall_eq, pow_one]
  exact ⟨h0, h1, h2, h3, h17, h18, h5, h6⟩

theorem wPieces_piecesPlain (w0 w1 w2 w3 b17 b18 w5 w6 : Nat) :
    piecesPlain 0 (wPieces w0 w1 w2 w3 b17 b18 w5 w6) =
      w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * b17 + 2 ^ 18 * b18 + 2 ^ 19 * w5 +
        2 ^ 25 * w6 := by
  simp only [wPieces, piecesPlain]; ring

/-- sigma0 input of a W unit (bits form). -/
theorem sigma0W_spread_bits {w0 w1 w2 w3 b17 b18 w5 w6 : Nat} (h0 : w0 < 2 ^ 3)
    (h1 : w1 < 2 ^ 4) (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h17 : b17 < 2) (h18 : b18 < 2)
    (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.rotCoef 0 [7, 18] (some 3) * spread w0 + II2.rotCoef 3 [7, 18] (some 3) * spread w1 +
        II2.rotCoef 7 [7, 18] (some 3) * spread w2 + II2.rotCoef 10 [7, 18] (some 3) * spread w3 +
        II2.rotCoef 17 [7, 18] (some 3) * b17 + II2.rotCoef 18 [7, 18] (some 3) * b18 +
        II2.rotCoef 19 [7, 18] (some 3) * spread w5 + II2.rotCoef 25 [7, 18] (some 3) * spread w6 =
      spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * b17 +
          2 ^ 18 * b18 + 2 ^ 19 * w5 + 2 ^ 25 * w6) 7) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * b17 +
          2 ^ 18 * b18 + 2 ^ 19 * w5 + 2 ^ 25 * w6) 18) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * b17 +
          2 ^ 18 * b18 + 2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 3) := by
  have key := spreadWeighted_rot2_shr (wPieces_bounded h0 h1 h2 h3 h17 h18 h5 h6) rfl
    (r1 := 7) (r2 := 18) (s := 3)
    (by simp [piecesBoundaries, wPieces]) (by simp [piecesBoundaries, wPieces])
    (by simp [piecesBoundaries, wPieces])
  have hl : spreadWeighted (fun o => II2.rotCoef o [7, 18] (some 3)) 0
        (wPieces w0 w1 w2 w3 b17 b18 w5 w6) =
      II2.rotCoef 0 [7, 18] (some 3) * spread w0 + II2.rotCoef 3 [7, 18] (some 3) * spread w1 +
        II2.rotCoef 7 [7, 18] (some 3) * spread w2 + II2.rotCoef 10 [7, 18] (some 3) * spread w3 +
        II2.rotCoef 17 [7, 18] (some 3) * b17 + II2.rotCoef 18 [7, 18] (some 3) * b18 +
        II2.rotCoef 19 [7, 18] (some 3) * spread w5 +
        II2.rotCoef 25 [7, 18] (some 3) * spread w6 := by
    simp only [wPieces, spreadWeighted, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero,
      spread_of_lt_two h17, spread_of_lt_two h18]
  rw [wPieces_piecesPlain, hl] at key
  exact key

/-- sigma1 input of a W unit (bits form). -/
theorem sigma1W_spread_bits {w0 w1 w2 w3 b17 b18 w5 w6 : Nat} (h0 : w0 < 2 ^ 3)
    (h1 : w1 < 2 ^ 4) (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h17 : b17 < 2) (h18 : b18 < 2)
    (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.rotCoef 0 [17, 19] (some 10) * spread w0 + II2.rotCoef 3 [17, 19] (some 10) * spread w1 +
        II2.rotCoef 7 [17, 19] (some 10) * spread w2 +
        II2.rotCoef 10 [17, 19] (some 10) * spread w3 +
        II2.rotCoef 17 [17, 19] (some 10) * b17 + II2.rotCoef 18 [17, 19] (some 10) * b18 +
        II2.rotCoef 19 [17, 19] (some 10) * spread w5 +
        II2.rotCoef 25 [17, 19] (some 10) * spread w6 =
      spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * b17 +
          2 ^ 18 * b18 + 2 ^ 19 * w5 + 2 ^ 25 * w6) 17) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * b17 +
          2 ^ 18 * b18 + 2 ^ 19 * w5 + 2 ^ 25 * w6) 19) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * b17 +
          2 ^ 18 * b18 + 2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 10) := by
  have key := spreadWeighted_rot2_shr (wPieces_bounded h0 h1 h2 h3 h17 h18 h5 h6) rfl
    (r1 := 17) (r2 := 19) (s := 10)
    (by simp [piecesBoundaries, wPieces]) (by simp [piecesBoundaries, wPieces])
    (by simp [piecesBoundaries, wPieces])
  have hl : spreadWeighted (fun o => II2.rotCoef o [17, 19] (some 10)) 0
        (wPieces w0 w1 w2 w3 b17 b18 w5 w6) =
      II2.rotCoef 0 [17, 19] (some 10) * spread w0 + II2.rotCoef 3 [17, 19] (some 10) * spread w1 +
        II2.rotCoef 7 [17, 19] (some 10) * spread w2 +
        II2.rotCoef 10 [17, 19] (some 10) * spread w3 +
        II2.rotCoef 17 [17, 19] (some 10) * b17 + II2.rotCoef 18 [17, 19] (some 10) * b18 +
        II2.rotCoef 19 [17, 19] (some 10) * spread w5 +
        II2.rotCoef 25 [17, 19] (some 10) * spread w6 := by
    simp only [wPieces, spreadWeighted, Nat.add_assoc, Nat.reduceAdd, Nat.add_zero,
      spread_of_lt_two h17, spread_of_lt_two h18]
  rw [wPieces_piecesPlain, hl] at key
  exact key

theorem wWord_bits {w0 w1 w2 w3 w4 w5 w6 : Nat} :
    w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 + 2 ^ 19 * w5 + 2 ^ 25 * w6 =
      w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * (w4 % 2) + 2 ^ 18 * (w4 / 2) +
        2 ^ 19 * w5 + 2 ^ 25 * w6 := by
  omega

/-- sigma0 input of a W unit as the gate states it: the 2-bit piece `w4` at offset 17 contributes
`w4 % 2` at offset 17 and `w4 / 2` at offset 18. -/
theorem sigma0W_spread {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.rotCoef 0 [7, 18] (some 3) * spread w0 + II2.rotCoef 3 [7, 18] (some 3) * spread w1 +
        II2.rotCoef 7 [7, 18] (some 3) * spread w2 + II2.rotCoef 10 [7, 18] (some 3) * spread w3 +
        II2.rotCoef 17 [7, 18] (some 3) * (w4 % 2) + II2.rotCoef 18 [7, 18] (some 3) * (w4 / 2) +
        II2.rotCoef 19 [7, 18] (some 3) * spread w5 + II2.rotCoef 25 [7, 18] (some 3) * spread w6 =
      spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 7) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 18) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 3) := by
  rw [wWord_bits]
  exact sigma0W_spread_bits h0 h1 h2 h3 (Nat.mod_lt _ (by norm_num)) (by omega) h5 h6

/-- sigma1 input of a W unit as the gate states it. -/
theorem sigma1W_spread {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.rotCoef 0 [17, 19] (some 10) * spread w0 + II2.rotCoef 3 [17, 19] (some 10) * spread w1 +
        II2.rotCoef 7 [17, 19] (some 10) * spread w2 +
        II2.rotCoef 10 [17, 19] (some 10) * spread w3 +
        II2.rotCoef 17 [17, 19] (some 10) * (w4 % 2) +
        II2.rotCoef 18 [17, 19] (some 10) * (w4 / 2) +
        II2.rotCoef 19 [17, 19] (some 10) * spread w5 +
        II2.rotCoef 25 [17, 19] (some 10) * spread w6 =
      spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 17) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 19) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 10) := by
  rw [wWord_bits]
  exact sigma1W_spread_bits h0 h1 h2 h3 (Nat.mod_lt _ (by norm_num)) (by omega) h5 h6

/-! ### Combining with normalisation -/

theorem upperSigma1_of_spread_eq {u v w : Nat}
    (h : spread u + 2 * spread v =
      spread (rotRight32 w 6) + spread (rotRight32 w 11) + spread (rotRight32 w 25)) :
    u = Specs.SHA256.upperSigma1 w :=
  (normalise3 h).1

theorem upperSigma0_of_spread_eq {u v w : Nat}
    (h : spread u + 2 * spread v =
      spread (rotRight32 w 2) + spread (rotRight32 w 13) + spread (rotRight32 w 22)) :
    u = Specs.SHA256.upperSigma0 w :=
  (normalise3 h).1

theorem lowerSigma0_of_spread_eq {u v w : Nat}
    (h : spread u + 2 * spread v =
      spread (rotRight32 w 7) + spread (rotRight32 w 18) + spread (w / 2 ^ 3)) :
    u = Specs.SHA256.lowerSigma0 w :=
  (normalise3 h).1

theorem lowerSigma1_of_spread_eq {u v w : Nat}
    (h : spread u + 2 * spread v =
      spread (rotRight32 w 17) + spread (rotRight32 w 19) + spread (w / 2 ^ 10)) :
    u = Specs.SHA256.lowerSigma1 w :=
  (normalise3 h).1

theorem upperSigma1_of_pieces {u v e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) (h4 : e4 < 2 ^ 7)
    (h : spread u + 2 * spread v =
      II2.rotCoef 0 [6, 11, 25] * spread e0 + II2.rotCoef 6 [6, 11, 25] * spread e1 +
        II2.rotCoef 11 [6, 11, 25] * spread e2 + II2.rotCoef 21 [6, 11, 25] * spread e2a +
        II2.rotCoef 23 [6, 11, 25] * spread e2b + II2.rotCoef 25 [6, 11, 25] * spread e4) :
    u = Specs.SHA256.upperSigma1
      (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4) := by
  rw [sigma1E_spread h0 h1 h2 h2a h2b h4] at h
  exact upperSigma1_of_spread_eq h

theorem upperSigma0_of_pieces {u v a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10)
    (h : spread u + 2 * spread v =
      II2.rotCoef 0 [2, 13, 22] * spread a0 + II2.rotCoef 2 [2, 13, 22] * spread a1 +
        II2.rotCoef 12 [2, 13, 22] * (a12 % 2) + II2.rotCoef 13 [2, 13, 22] * (a12 / 2) +
        II2.rotCoef 14 [2, 13, 22] * spread a3 + II2.rotCoef 22 [2, 13, 22] * spread a4) :
    u = Specs.SHA256.upperSigma0 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) := by
  rw [sigma0A_spread h0 h1 h12 h3 h4] at h
  exact upperSigma0_of_spread_eq h

theorem lowerSigma0_of_pieces {u v w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3)
    (h1 : w1 < 2 ^ 4) (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6)
    (h6 : w6 < 2 ^ 7)
    (h : spread u + 2 * spread v =
      II2.rotCoef 0 [7, 18] (some 3) * spread w0 + II2.rotCoef 3 [7, 18] (some 3) * spread w1 +
        II2.rotCoef 7 [7, 18] (some 3) * spread w2 + II2.rotCoef 10 [7, 18] (some 3) * spread w3 +
        II2.rotCoef 17 [7, 18] (some 3) * (w4 % 2) + II2.rotCoef 18 [7, 18] (some 3) * (w4 / 2) +
        II2.rotCoef 19 [7, 18] (some 3) * spread w5 +
        II2.rotCoef 25 [7, 18] (some 3) * spread w6) :
    u = Specs.SHA256.lowerSigma0 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
      2 ^ 19 * w5 + 2 ^ 25 * w6) := by
  rw [sigma0W_spread h0 h1 h2 h3 h4 h5 h6] at h
  exact lowerSigma0_of_spread_eq h

theorem lowerSigma1_of_pieces {u v w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3)
    (h1 : w1 < 2 ^ 4) (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6)
    (h6 : w6 < 2 ^ 7)
    (h : spread u + 2 * spread v =
      II2.rotCoef 0 [17, 19] (some 10) * spread w0 + II2.rotCoef 3 [17, 19] (some 10) * spread w1 +
        II2.rotCoef 7 [17, 19] (some 10) * spread w2 +
        II2.rotCoef 10 [17, 19] (some 10) * spread w3 +
        II2.rotCoef 17 [17, 19] (some 10) * (w4 % 2) +
        II2.rotCoef 18 [17, 19] (some 10) * (w4 / 2) +
        II2.rotCoef 19 [17, 19] (some 10) * spread w5 +
        II2.rotCoef 25 [17, 19] (some 10) * spread w6) :
    u = Specs.SHA256.lowerSigma1 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
      2 ^ 19 * w5 + 2 ^ 25 * w6) := by
  rw [sigma1W_spread h0 h1 h2 h3 h4 h5 h6] at h
  exact lowerSigma1_of_spread_eq h

/-! ### Bounds for the honest prover -/

theorem rotRight32_lt32 {w : Nat} (h : w < 2 ^ 32) (r : Nat) : rotRight32 w r < 2 ^ 32 :=
  Utils.Rotation.rotRight32_lt w r h

theorem rot3_sum_lt {w : Nat} (h : w < 2 ^ 32) (r1 r2 r3 : Nat) :
    spread (rotRight32 w r1) + spread (rotRight32 w r2) + spread (rotRight32 w r3) < 2 ^ 64 :=
  spread_add_three_lt (rotRight32_lt32 h r1) (rotRight32_lt32 h r2) (rotRight32_lt32 h r3)

theorem rot2_shr_sum_lt {w : Nat} (h : w < 2 ^ 32) (r1 r2 s : Nat) :
    spread (rotRight32 w r1) + spread (rotRight32 w r2) + spread (w / 2 ^ s) < 2 ^ 64 :=
  spread_add_three_lt (rotRight32_lt32 h r1) (rotRight32_lt32 h r2)
    (lt_of_le_of_lt (Nat.div_le_self _ _) h)

end Corollaries

/-! ## 8. Piece decompositions exist and are unique -/

section Decompositions

/-- II2 E layout: widths 6, 5, 10, 2, 2, 7 at offsets 0, 6, 11, 21, 23, 25. -/
theorem eLayout_recompose {w : Nat} (h : w < 2 ^ 32) :
    w % 2 ^ 6 + 2 ^ 6 * (w / 2 ^ 6 % 2 ^ 5) + 2 ^ 11 * (w / 2 ^ 11 % 2 ^ 10) +
      2 ^ 21 * (w / 2 ^ 21 % 2 ^ 2) + 2 ^ 23 * (w / 2 ^ 23 % 2 ^ 2) +
      2 ^ 25 * (w / 2 ^ 25 % 2 ^ 7) = w := by
  omega

theorem eLayout_unique {w e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) (h4 : e4 < 2 ^ 7)
    (h : w = e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4) :
    e0 = w % 2 ^ 6 ∧ e1 = w / 2 ^ 6 % 2 ^ 5 ∧ e2 = w / 2 ^ 11 % 2 ^ 10 ∧
      e2a = w / 2 ^ 21 % 2 ^ 2 ∧ e2b = w / 2 ^ 23 % 2 ^ 2 ∧ e4 = w / 2 ^ 25 % 2 ^ 7 := by
  subst h
  omega

theorem eLayout_lt {e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) (h4 : e4 < 2 ^ 7) :
    e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4 < 2 ^ 32 := by
  omega

/-- II2 A layout: widths 2, 10, 2, 8, 10 at offsets 0, 2, 12, 14, 22. -/
theorem aLayout_recompose {w : Nat} (h : w < 2 ^ 32) :
    w % 2 ^ 2 + 2 ^ 2 * (w / 2 ^ 2 % 2 ^ 10) + 2 ^ 12 * (w / 2 ^ 12 % 2 ^ 2) +
      2 ^ 14 * (w / 2 ^ 14 % 2 ^ 8) + 2 ^ 22 * (w / 2 ^ 22 % 2 ^ 10) = w := by
  omega

theorem aLayout_unique {w a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10)
    (h : w = a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) :
    a0 = w % 2 ^ 2 ∧ a1 = w / 2 ^ 2 % 2 ^ 10 ∧ a12 = w / 2 ^ 12 % 2 ^ 2 ∧
      a3 = w / 2 ^ 14 % 2 ^ 8 ∧ a4 = w / 2 ^ 22 % 2 ^ 10 := by
  subst h
  omega

theorem aLayout_lt {a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10) :
    a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4 < 2 ^ 32 := by
  omega

/-- II2 W layout: widths 3, 4, 3, 7, 2, 6, 7 at offsets 0, 3, 7, 10, 17, 19, 25. -/
theorem wLayout_recompose {w : Nat} (h : w < 2 ^ 32) :
    w % 2 ^ 3 + 2 ^ 3 * (w / 2 ^ 3 % 2 ^ 4) + 2 ^ 7 * (w / 2 ^ 7 % 2 ^ 3) +
      2 ^ 10 * (w / 2 ^ 10 % 2 ^ 7) + 2 ^ 17 * (w / 2 ^ 17 % 2 ^ 2) +
      2 ^ 19 * (w / 2 ^ 19 % 2 ^ 6) + 2 ^ 25 * (w / 2 ^ 25 % 2 ^ 7) = w := by
  omega

theorem wLayout_unique {w w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7)
    (h : w = w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 + 2 ^ 19 * w5 +
      2 ^ 25 * w6) :
    w0 = w % 2 ^ 3 ∧ w1 = w / 2 ^ 3 % 2 ^ 4 ∧ w2 = w / 2 ^ 7 % 2 ^ 3 ∧
      w3 = w / 2 ^ 10 % 2 ^ 7 ∧ w4 = w / 2 ^ 17 % 2 ^ 2 ∧ w5 = w / 2 ^ 19 % 2 ^ 6 ∧
      w6 = w / 2 ^ 25 % 2 ^ 7 := by
  subst h
  omega

theorem wLayout_lt {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 + 2 ^ 19 * w5 + 2 ^ 25 * w6 <
      2 ^ 32 := by
  omega

/-- The 10-10-10-2 chunking is unique. -/
theorem chunks_unique {u u0 u1 u2 t : Nat} (h0 : u0 < 2 ^ 10) (h1 : u1 < 2 ^ 10)
    (h2 : u2 < 2 ^ 10) (_ht : t < 4) (h : u = u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * t) :
    u0 = u % 2 ^ 10 ∧ u1 = u / 2 ^ 10 % 2 ^ 10 ∧ u2 = u / 2 ^ 20 % 2 ^ 10 ∧
      t = u / 2 ^ 30 := by
  subst h
  omega

end Decompositions

/-! ## 9. Moving equations between `F` and `Nat` -/

section Casts

theorem two_pow_254_lt : 2 ^ 254 < BLS12_381.scalarFieldSize := by
  norm_num [BLS12_381.scalarFieldSize]

theorem F_val_natCast {n : Nat} (h : n < 2 ^ 254) : ((n : F)).val = n :=
  ZMod.val_natCast_of_lt (h.trans two_pow_254_lt)

theorem F_natCast_val (y : F) : ((y.val : Nat) : F) = y := ZMod.natCast_zmod_val y

theorem F_natCast_inj {a b : Nat} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254) :
    (a : F) = (b : F) ↔ a = b :=
  ⟨Midnight.SHA256.Semantics.nat_eq_of_field_eq (ha.trans two_pow_254_lt)
    (hb.trans two_pow_254_lt), fun h => h ▸ rfl⟩

/-- The form used for circuit values: everything is below `2^64`. -/
theorem eq_of_natCast_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : (a : F) = (b : F)) : a = b :=
  (F_natCast_inj (ha.trans (by norm_num)) (hb.trans (by norm_num))).1 h

theorem eq_of_natCast_sub_eq_zero {a b : Nat} (ha : a < 2 ^ 254) (hb : b < 2 ^ 254)
    (h : (a : F) - (b : F) = 0) : a = b :=
  (F_natCast_inj ha hb).1 (sub_eq_zero.1 h)

theorem F_natCast_eq_zero_iff {a : Nat} (ha : a < 2 ^ 254) : (a : F) = 0 ↔ a = 0 := by
  have := F_natCast_inj ha (b := 0) (by positivity)
  simpa using this

theorem F_two_ne_zero : (2 : F) ≠ 0 := by
  intro h
  have := (F_natCast_eq_zero_iff (a := 2) (by norm_num)).1 (by exact_mod_cast h)
  omega

theorem F_three_ne_zero : (3 : F) ≠ 0 := by
  intro h
  have := (F_natCast_eq_zero_iff (a := 3) (by norm_num)).1 (by exact_mod_cast h)
  omega

theorem F_four_pow_ne_zero (n : Nat) : ((4 : F) ^ n) ≠ 0 := by
  apply pow_ne_zero
  intro h
  have := (F_natCast_eq_zero_iff (a := 4) (by norm_num)).1 (by exact_mod_cast h)
  omega

theorem p4_mul_inv (n : Nat) : II2.p4 n * (II2.p4 n)⁻¹ = 1 :=
  mul_inv_cancel₀ (F_four_pow_ne_zero n)

end Casts

/-! ## 10. Two-bit helpers in `F` (`r2`, `sp2_3`, `sp2_3_2`, `sp2_3_16`, `cubLoHi`, `bLo`, `bHi`) -/

section TwoBit

theorem r2_eq_zero_iff (y : F) :
    y * (y - 1) * (y - 2) * (y - 3) = 0 ↔ ∃ n : Nat, n < 4 ∧ y = (n : F) := by
  constructor
  · intro h
    simp only [mul_eq_zero, sub_eq_zero] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨0, by norm_num, by simp [h]⟩
    · exact ⟨1, by norm_num, by simp [h]⟩
    · exact ⟨2, by norm_num, by simp [h]⟩
    · exact ⟨3, by norm_num, by simp [h]⟩
  · rintro ⟨n, hn, rfl⟩
    interval_cases n <;> norm_num

/-- The range check for a 2-bit cell, in the form a circuit proof consumes it. -/
theorem val_lt_four_of_r2 {y : F} (h : y * (y - 1) * (y - 2) * (y - 3) = 0) :
    y.val < 4 ∧ ((y.val : Nat) : F) = y := by
  obtain ⟨n, hn, rfl⟩ := (r2_eq_zero_iff y).1 h
  rw [F_val_natCast (by omega)]
  exact ⟨hn, rfl⟩

/-- `sp2`: the cubic through `(0,0), (1,1), (2,4), (3,5)` (as in `Synth.sp2F`). -/
theorem sp2_eq {n : Nat} (hn : n < 4) :
    (n : F) * (-(4 : F) / 3 + n * (3 + (-(2 : F) / 3) * n)) = (spread n : F) := by
  have h3 := F_three_ne_zero
  rw [spread_of_lt_four hn]
  interval_cases n <;> push_cast <;> field_simp <;> norm_num

/-- `sp2_3`: `y * (y * (9 - 2*y) - 4) = 3 * spread y` on `{0, 1, 2, 3}` (as in `Config.sp2_3`). -/
theorem sp2_3_eq {n : Nat} (hn : n < 4) :
    (n : F) * ((n : F) * (9 - ((n : F) + (n : F))) - 4) = 3 * (spread n : F) := by
  rw [spread_of_lt_four hn]
  interval_cases n <;> norm_num

/-- `sp2_3_2`: `y * (y * (18 - 4*y) - 8) = 6 * spread y` on `{0, 1, 2, 3}` (as in `Config.sp2_3_2`). -/
theorem sp2_3_2_eq {n : Nat} (hn : n < 4) :
    (n : F) * ((n : F) * (18 - 4 * (n : F)) - 8) = 6 * (spread n : F) := by
  rw [spread_of_lt_four hn]
  interval_cases n <;> norm_num

/-- `sp2_3_16`: `y * (y * (144 - 32*y) - 64) = 48 * spread y` on `{0, 1, 2, 3}`
(as in `Config.sp2_3_16`). -/
theorem sp2_3_16_eq {n : Nat} (hn : n < 4) :
    (n : F) * ((n : F) * (144 - 32 * (n : F)) - 64) = 48 * (spread n : F) := by
  rw [spread_of_lt_four hn]
  interval_cases n <;> norm_num

/-- `bLo`: the low bit of a 2-bit value (as in `Synth.bLoF`). -/
theorem bLo_eq {n : Nat} (hn : n < 4) :
    (1 : F) / 3 * (n * (n - 2) * (2 * n - 5)) = ((n % 2 : Nat) : F) := by
  have h3 := F_three_ne_zero
  interval_cases n <;> push_cast <;> field_simp <;> norm_num

/-- `bHi` given the low bit. -/
theorem bHi_eq' {n : Nat} (hn : n < 4) :
    (1 : F) / 2 * (n - ((n % 2 : Nat) : F)) = ((n / 2 : Nat) : F) := by
  have h2 := F_two_ne_zero
  interval_cases n <;> push_cast <;> field_simp <;> norm_num

/-- `bHi` as `Synth.bHiF` states it: `(1/2) * (y - bLo y)`. -/
theorem bHi_eq {n : Nat} (hn : n < 4) :
    (1 : F) / 2 * (n - (1 : F) / 3 * (n * (n - 2) * (2 * n - 5))) = ((n / 2 : Nat) : F) := by
  rw [bLo_eq hn, bHi_eq' hn]

/-- Field-level evaluation of `Config.cubLoHi`: computes `cLo * (n % 2) + cHi * (n / 2)` for `n < 4`. -/
def cubLoHiF (cLo cHi y : F) : F :=
  let halfHi : F := cHi / 2
  let eff : F := (cLo - halfHi) / 3
  y * (y * (2 * eff * y + -(9 * eff)) + (10 * eff + halfHi))

theorem cubLoHiF_eq (cLo cHi : F) {n : Nat} (hn : n < 4) :
    cubLoHiF cLo cHi (n : F) = cLo * ((n % 2 : Nat) : F) + cHi * ((n / 2 : Nat) : F) := by
  unfold cubLoHiF
  have h2 := F_two_ne_zero
  have h3 := F_three_ne_zero
  interval_cases n <;> dsimp only <;> push_cast <;> field_simp <;> ring

theorem cubLoHi_eq (cLo cHi : F) {n : Nat} (hn : n < 4) :
    let halfHi : F := cHi / 2
    let eff : F := (cLo - halfHi) / 3
    (n : F) * ((n : F) * (2 * eff * (n : F) + -(9 * eff)) + (10 * eff + halfHi)) =
      cLo * ((n % 2 : Nat) : F) + cHi * ((n / 2 : Nat) : F) :=
  cubLoHiF_eq cLo cHi hn

theorem spread_le_two_mul {n : Nat} (hn : n < 4) : spread n ≤ 2 * n := by
  rw [spread_of_lt_four hn]; omega

/-- Over `Nat`: `2 n - spread n` is the low bit. -/
theorem two_mul_sub_spread {n : Nat} (hn : n < 4) : 2 * n - spread n = n % 2 := by
  rw [spread_of_lt_four hn]; omega

/-- Over `Nat`: `(spread n - n) / 2` is the high bit. -/
theorem spread_sub_div_two {n : Nat} (hn : n < 4) : (spread n - n) / 2 = n / 2 := by
  rw [spread_of_lt_four hn]; omega

theorem two_mul_sub_spread_field {n : Nat} (hn : n < 4) :
    2 * (n : F) - (spread n : F) = ((n % 2 : Nat) : F) := by
  rw [spread_of_lt_four hn]
  interval_cases n <;> norm_num

theorem spread_sub_div_two_field {n : Nat} (hn : n < 4) :
    ((spread n : F) - (n : F)) / 2 = ((n / 2 : Nat) : F) := by
  have h2 := F_two_ne_zero
  rw [spread_of_lt_four hn]
  interval_cases n <;> push_cast <;> field_simp <;> norm_num

theorem div_two_mul_spread_sub {n : Nat} (hn : n < 4) (c : F) :
    c / 2 * ((spread n : F) - (n : F)) = c * ((n / 2 : Nat) : F) := by
  rw [← spread_sub_div_two_field hn]
  ring

end TwoBit

/-! ## 11. Bytes, inverted carry, and unreduced W[62]/W[63] -/

section Bytes

theorem bytes_lt {b0 b1 b2 b3 : Nat} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256)
    (h3 : b3 < 256) : 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 < 2 ^ 32 := by
  omega

theorem bytes_unique {b0 b1 b2 b3 c0 c1 c2 c3 : Nat} (_h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) (_k0 : c0 < 256) (k1 : c1 < 256) (k2 : c2 < 256)
    (k3 : c3 < 256)
    (h : 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 =
      2 ^ 24 * c0 + 2 ^ 16 * c1 + 2 ^ 8 * c2 + c3) :
    b0 = c0 ∧ b1 = c1 ∧ b2 = c2 ∧ b3 = c3 := by
  omega

theorem bytesToWord32BE_eq (b0 b1 b2 b3 : Nat) :
    Specs.SHA256.bytesToWord32BE b0 b1 b2 b3 = 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 := by
  unfold Specs.SHA256.bytesToWord32BE; ring

theorem wordByte_zero (w : Nat) : Midnight.SHA256.Spec.wordByte w 0 = w / 2 ^ 24 % 256 := rfl
theorem wordByte_one (w : Nat) : Midnight.SHA256.Spec.wordByte w 1 = w / 2 ^ 16 % 256 := rfl
theorem wordByte_two (w : Nat) : Midnight.SHA256.Spec.wordByte w 2 = w / 2 ^ 8 % 256 := rfl
theorem wordByte_three (w : Nat) : Midnight.SHA256.Spec.wordByte w 3 = w % 256 := by
  simp [Midnight.SHA256.Spec.wordByte]

/-- `wordByte` only reads the low 32 bits. -/
theorem wordByte_mod (w : Nat) (i : Fin 4) :
    Midnight.SHA256.Spec.wordByte (w % 2 ^ 32) i = Midnight.SHA256.Spec.wordByte w i := by
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, wordByte_zero,
    wordByte_one, wordByte_two, wordByte_three] <;> omega

/-- The bytes of a word plus a carry above bit 32 are the word's `wordByte`s. -/
theorem wordByte_of_bytes {s b0 b1 b2 b3 c : Nat} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256)
    (h : s = 2 ^ 24 * b0 + 2 ^ 16 * b1 + 2 ^ 8 * b2 + b3 + 2 ^ 32 * c) :
    Midnight.SHA256.Spec.wordByte s 0 = b0 ∧ Midnight.SHA256.Spec.wordByte s 1 = b1 ∧
      Midnight.SHA256.Spec.wordByte s 2 = b2 ∧ Midnight.SHA256.Spec.wordByte s 3 = b3 := by
  rw [wordByte_zero, wordByte_one, wordByte_two, wordByte_three]
  subst h
  omega

/-- The bytes recompose a 32-bit word. -/
theorem bytes_of_word {w : Nat} (h : w < 2 ^ 32) :
    2 ^ 24 * Midnight.SHA256.Spec.wordByte w 0 + 2 ^ 16 * Midnight.SHA256.Spec.wordByte w 1 +
      2 ^ 8 * Midnight.SHA256.Spec.wordByte w 2 + Midnight.SHA256.Spec.wordByte w 3 = w := by
  rw [wordByte_zero, wordByte_one, wordByte_two, wordByte_three]
  omega

/-- Carry form: `s = word + 2^32 c` with `word < 2^32` fixes `word = s % 2^32`. -/
theorem mod_of_eq_add_carry {s word c : Nat} (hw : word < 2 ^ 32) (h : s = word + 2 ^ 32 * c) :
    word = s % 2 ^ 32 ∧ c = s / 2 ^ 32 := by
  subst h; omega

/-! ### Inverted 4-bit carry (`bytesOutOps`) -/

/-- For a 4-bit carry `c < 16`, bitwise XOR with `15` is `15 - c`. -/
theorem fifteen_xor_eq_sub {c : Nat} (hc : c < 16) : 15 ^^^ c = 15 - c := by
  interval_cases c <;> decide

theorem fifteen_xor_lt {c : Nat} (hc : c < 16) : 15 ^^^ c < 16 := by
  rw [fifteen_xor_eq_sub hc]; omega

theorem natCast_fifteen_sub {c : Nat} (hc : c < 16) :
    ((15 - c : Nat) : F) = 15 - (c : F) := by
  rw [Nat.cast_sub (by omega)]
  norm_num

/-- Soundness form of the inverted-carry `EA0` equation in `bytesOutOps`:
`src = word + (15 * 2^32 - ivVal) - 2^32 * invCarry` in `F` implies
`src + ivVal = word + 2^32 * (15 - invCarry)` in `Nat`. -/
theorem invCarry_sound {src word ivVal invCarry : Nat}
    (hsrc : src < 2 ^ 64) (hword : word < 2 ^ 32) (hiv : ivVal < 2 ^ 32) (hc : invCarry < 16)
    (heq : (src : F) = (word : F) + (15 * II2.p2 32 - (ivVal : F)) - II2.p2 32 * (invCarry : F)) :
    src + ivVal = word + 2 ^ 32 * (15 - invCarry) ∧ word = (src + ivVal) % 2 ^ 32 := by
  have hf : ((src + ivVal + 2 ^ 32 * invCarry : Nat) : F) = ((word + 15 * 2 ^ 32 : Nat) : F) := by
    push_cast
    unfold II2.p2 at heq
    linear_combination heq
  have hn : src + ivVal + 2 ^ 32 * invCarry = word + 15 * 2 ^ 32 :=
    (F_natCast_inj (by omega) (by omega)).1 hf
  have hsum : src + ivVal = word + 2 ^ 32 * (15 - invCarry) := by omega
  exact ⟨hsum, (mod_of_eq_add_carry hword hsum).1⟩

/-- Completeness form of the inverted-carry `EA0` equation in `bytesOutOps`. -/
theorem invCarry_complete {src ivVal : Nat} (hc : (src + ivVal) / 2 ^ 32 < 16) :
    (src : F) = (((src + ivVal) % 2 ^ 32 : Nat) : F) + (15 * II2.p2 32 - (ivVal : F)) -
      II2.p2 32 * ((15 ^^^ ((src + ivVal) / 2 ^ 32) : Nat) : F) := by
  rw [fifteen_xor_eq_sub hc, natCast_fifteen_sub hc]
  have hdiv : (src : F) + (ivVal : F) =
      (((src + ivVal) % 2 ^ 32 : Nat) : F) + II2.p2 32 * (((src + ivVal) / 2 ^ 32 : Nat) : F) := by
    unfold II2.p2
    have hnat : src + ivVal = (src + ivVal) % 2 ^ 32 + 2 ^ 32 * ((src + ivVal) / 2 ^ 32) := by
      omega
    have hcast : ((src + ivVal : Nat) : F) =
        (((src + ivVal) % 2 ^ 32 + 2 ^ 32 * ((src + ivVal) / 2 ^ 32) : Nat) : F) :=
      congrArg Nat.cast hnat
    push_cast at hcast
    linear_combination hcast
  linear_combination hdiv

/-! ### Unreduced `W[62]`, `W[63]` -/

theorem add_mod_two_pow32 (a b : Nat) : (a + b % 2 ^ 32) % 2 ^ 32 = (a + b) % 2 ^ 32 := by
  omega

theorem mod_add_two_pow32 (a b : Nat) : (a % 2 ^ 32 + b) % 2 ^ 32 = (a + b) % 2 ^ 32 := by
  omega

theorem unreduced_sum4_lt {a b c d : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hc : c < 2 ^ 32) (hd : d < 2 ^ 32) :
    a + b + c + d < 4 * 2 ^ 32 := by
  omega

theorem unreduced_decomp {w : Nat} (hw : w < 4 * 2 ^ 32) :
    w = w % 2 ^ 32 + 2 ^ 32 * (w / 2 ^ 32) ∧ w / 2 ^ 32 < 4 := by
  omega

theorem unreduced_t1_mod (hVal sig1 ch k wUnred : Nat) :
    (hVal + sig1 + ch + k + wUnred) % 2 ^ 32 =
      (hVal + sig1 + ch + k + wUnred % 2 ^ 32) % 2 ^ 32 := by
  omega

end Bytes

/-! ## 12. Field forms of the gate sums -/

section FieldForms

/-- Cast form of the 10-10-10-2 recomposition (`U`, `V` of the norm blocks). -/
theorem spread_chunks_field {u0 u1 u2 t : Nat} (h0 : u0 < 2 ^ 10) (h1 : u1 < 2 ^ 10)
    (h2 : u2 < 2 ^ 10) (ht : t < 4) :
    (spread u0 : F) + (4 : F) ^ 10 * (spread u1 : F) + (4 : F) ^ 20 * (spread u2 : F) +
        (4 : F) ^ 30 * (spread t : F) =
      ((spread (u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * t) : Nat) : F) := by
  rw [← spread_chunks h0 h1 h2 ht]
  push_cast
  ring

/-- Field form of Horner spread plane accumulation for Norm blocks. -/
theorem norm_horner_field {u0 u1 u2 u3 v0 v1 v2 v3 : Nat}
    (hu0 : u0 < 2 ^ 10) (hu1 : u1 < 2 ^ 10) (hu2 : u2 < 2 ^ 10) (hu3 : u3 < 4)
    (hv0 : v0 < 2 ^ 10) (hv1 : v1 < 2 ^ 10) (hv2 : v2 < 2 ^ 10) (hv3 : v3 < 4) :
    (4 : F) ^ 10 * ((4 : F) ^ 10 * ((4 : F) ^ 10 * ((spread u3 : F) + 2 * (spread v3 : F)) +
        ((spread u2 : F) + 2 * (spread v2 : F))) +
        ((spread u1 : F) + 2 * (spread v1 : F))) +
      ((spread u0 : F) + 2 * (spread v0 : F)) =
      ((spread (u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * u3) +
        2 * spread (v0 + 2 ^ 10 * v1 + 2 ^ 20 * v2 + 2 ^ 30 * v3) : Nat) : F) := by
  rw [← norm_horner hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3]
  push_cast
  ring

theorem spread_eWord_field {e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) :
    (spread e0 : F) + (4 : F) ^ 6 * (spread e1 : F) + (4 : F) ^ 11 * (spread e2 : F) +
        (4 : F) ^ 21 * (spread e2a : F) + (4 : F) ^ 23 * (spread e2b : F) +
        (4 : F) ^ 25 * (spread e4 : F) =
      ((spread (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
        2 ^ 25 * e4) : Nat) : F) := by
  rw [spread_eWord h0 h1 h2 h2a h2b]
  push_cast
  ring

theorem spread_aWord_field {a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) :
    (spread a0 : F) + (4 : F) ^ 2 * (spread a1 : F) + (4 : F) ^ 12 * (spread a12 : F) +
        (4 : F) ^ 14 * (spread a3 : F) + (4 : F) ^ 22 * (spread a4 : F) =
      ((spread (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) : Nat) : F) := by
  rw [spread_aWord h0 h1 h12 h3]
  push_cast
  ring

theorem sigma1E_field {e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) (h4 : e4 < 2 ^ 7) :
    II2.wE 0 * (spread e0 : F) + II2.wE 6 * (spread e1 : F) + II2.wE 11 * (spread e2 : F) +
        II2.wE 21 * (spread e2a : F) + II2.wE 23 * (spread e2b : F) +
        II2.wE 25 * (spread e4 : F) =
      ((spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 6) +
        spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 11) +
        spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 25) : Nat) : F) := by
  unfold II2.wE
  rw [← sigma1E_spread h0 h1 h2 h2a h2b h4]
  push_cast
  ring

/-- `E-1`/`E-2` gate form of `sigma1E_field`: combines `wE 21` and `wE 23 = 16 * wE 21`. -/
theorem sigma1E_gate_field {e0 e1 e2 e2a e2b e4 : Nat} (h0 : e0 < 2 ^ 6) (h1 : e1 < 2 ^ 5)
    (h2 : e2 < 2 ^ 10) (h2a : e2a < 2 ^ 2) (h2b : e2b < 2 ^ 2) (h4 : e4 < 2 ^ 7) :
    II2.wE 0 * (spread e0 : F) + II2.wE 6 * (spread e1 : F) + II2.wE 11 * (spread e2 : F) +
        II2.wE 21 * ((spread e2a : F) + 16 * (spread e2b : F)) +
        II2.wE 25 * (spread e4 : F) =
      ((spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 6) +
        spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 11) +
        spread (rotRight32 (e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b +
          2 ^ 25 * e4) 25) : Nat) : F) := by
  rw [← sigma1E_field h0 h1 h2 h2a h2b h4, wE_23]
  ring

/-- Sigma0 input of an A unit in field form (bits form). -/
theorem sigma0A_field_bits {a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10) :
    II2.wA 0 * (spread a0 : F) + II2.wA 2 * (spread a1 : F) +
        II2.wA 12 * ((a12 % 2 : Nat) : F) + II2.wA 13 * ((a12 / 2 : Nat) : F) +
        II2.wA 14 * (spread a3 : F) + II2.wA 22 * (spread a4 : F) =
      ((spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 2) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 13) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 22) :
          Nat) : F) := by
  unfold II2.wA
  rw [← sigma0A_spread h0 h1 h12 h3 h4]
  push_cast
  ring

/-- Sigma0 input of an A unit using `bLo`/`bHi` (as in `Synth.aUnitOps`). -/
theorem sigma0A_field {a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10) :
    II2.wA 0 * (spread a0 : F) + II2.wA 2 * (spread a1 : F) +
        II2.wA 12 * ((1 : F) / 3 * ((a12 : F) * ((a12 : F) - 2) * (2 * (a12 : F) - 5))) +
        II2.wA 13 * ((1 : F) / 2 * ((a12 : F) -
          (1 : F) / 3 * ((a12 : F) * ((a12 : F) - 2) * (2 * (a12 : F) - 5)))) +
        II2.wA 14 * (spread a3 : F) + II2.wA 22 * (spread a4 : F) =
      ((spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 2) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 13) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 22) :
          Nat) : F) := by
  have h12' : a12 < 4 := by simpa using h12
  rw [bLo_eq h12', bHi_eq' h12']
  exact sigma0A_field_bits h0 h1 h12 h3 h4

/-- Sigma0 input of an A unit using `cubLoHiF` (matching `Config.gateR2`'s `a1_z1`). -/
theorem sigma0A_cubLoHi_field {a0 a1 a12 a3 a4 : Nat} (h0 : a0 < 2 ^ 2) (h1 : a1 < 2 ^ 10)
    (h12 : a12 < 2 ^ 2) (h3 : a3 < 2 ^ 8) (h4 : a4 < 2 ^ 10) :
    II2.wA 0 * (spread a0 : F) + II2.wA 2 * (spread a1 : F) +
        cubLoHiF (II2.wA 12) (II2.wA 13) (a12 : F) +
        II2.wA 14 * (spread a3 : F) + II2.wA 22 * (spread a4 : F) =
      ((spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 2) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 13) +
        spread (rotRight32 (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) 22) :
          Nat) : F) := by
  rw [cubLoHiF_eq _ _ (by simpa using h12)]
  have := sigma0A_field_bits h0 h1 h12 h3 h4
  linear_combination this

/-- sigma0 input of a W unit in field form (bits form). -/
theorem sigma0W_field_bits {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.f0 0 * (spread w0 : F) + II2.f0 3 * (spread w1 : F) + II2.f0 7 * (spread w2 : F) +
        II2.f0 10 * (spread w3 : F) + II2.f0 17 * ((w4 % 2 : Nat) : F) +
        II2.f0 18 * ((w4 / 2 : Nat) : F) + II2.f0 19 * (spread w5 : F) +
        II2.f0 25 * (spread w6 : F) =
      ((spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 7) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 18) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 3) : Nat) : F) := by
  unfold II2.f0
  rw [← sigma0W_spread h0 h1 h2 h3 h4 h5 h6]
  push_cast
  ring

/-- sigma0 input of a W unit using `bLo`/`bHi` (as in `Synth.wUnitOps`). -/
theorem sigma0W_field {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.f0 0 * (spread w0 : F) + II2.f0 3 * (spread w1 : F) + II2.f0 7 * (spread w2 : F) +
        II2.f0 10 * (spread w3 : F) +
        II2.f0 17 * ((1 : F) / 3 * ((w4 : F) * ((w4 : F) - 2) * (2 * (w4 : F) - 5))) +
        II2.f0 18 * ((1 : F) / 2 * ((w4 : F) -
          (1 : F) / 3 * ((w4 : F) * ((w4 : F) - 2) * (2 * (w4 : F) - 5)))) +
        II2.f0 19 * (spread w5 : F) + II2.f0 25 * (spread w6 : F) =
      ((spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 7) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 18) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 3) : Nat) : F) := by
  have h4' : w4 < 4 := by simpa using h4
  rw [bLo_eq h4', bHi_eq' h4']
  exact sigma0W_field_bits h0 h1 h2 h3 h4 h5 h6

/-- sigma0 input of a W unit using `cubLoHiF` (matching `Config.gateR2`'s `w0_y1`). -/
theorem sigma0W_cubLoHi_field {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.f0 0 * (spread w0 : F) + II2.f0 3 * (spread w1 : F) + II2.f0 7 * (spread w2 : F) +
        II2.f0 10 * (spread w3 : F) + cubLoHiF (II2.f0 17) (II2.f0 18) (w4 : F) +
        II2.f0 19 * (spread w5 : F) + II2.f0 25 * (spread w6 : F) =
      ((spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 7) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 18) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 3) : Nat) : F) := by
  rw [cubLoHiF_eq _ _ (by simpa using h4)]
  have := sigma0W_field_bits h0 h1 h2 h3 h4 h5 h6
  linear_combination this

/-- sigma1 input of a W unit in field form (bits form). -/
theorem sigma1W_field_bits {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.f1 0 * (spread w0 : F) + II2.f1 3 * (spread w1 : F) + II2.f1 7 * (spread w2 : F) +
        II2.f1 10 * (spread w3 : F) + II2.f1 17 * ((w4 % 2 : Nat) : F) +
        II2.f1 18 * ((w4 / 2 : Nat) : F) + II2.f1 19 * (spread w5 : F) +
        II2.f1 25 * (spread w6 : F) =
      ((spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 17) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 19) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 10) : Nat) : F) := by
  unfold II2.f1
  rw [← sigma1W_spread h0 h1 h2 h3 h4 h5 h6]
  push_cast
  ring

/-- sigma1 input of a W unit using `bLo`/`bHi` (as in `Synth.wUnitOps`). -/
theorem sigma1W_field {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.f1 0 * (spread w0 : F) + II2.f1 3 * (spread w1 : F) + II2.f1 7 * (spread w2 : F) +
        II2.f1 10 * (spread w3 : F) +
        II2.f1 17 * ((1 : F) / 3 * ((w4 : F) * ((w4 : F) - 2) * (2 * (w4 : F) - 5))) +
        II2.f1 18 * ((1 : F) / 2 * ((w4 : F) -
          (1 : F) / 3 * ((w4 : F) * ((w4 : F) - 2) * (2 * (w4 : F) - 5)))) +
        II2.f1 19 * (spread w5 : F) + II2.f1 25 * (spread w6 : F) =
      ((spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 17) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 19) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 10) : Nat) : F) := by
  have h4' : w4 < 4 := by simpa using h4
  rw [bLo_eq h4', bHi_eq' h4']
  exact sigma1W_field_bits h0 h1 h2 h3 h4 h5 h6

/-- sigma1 input of a W unit using `cubLoHiF` (matching `Config.gateR2`'s `w0_z1`). -/
theorem sigma1W_cubLoHi_field {w0 w1 w2 w3 w4 w5 w6 : Nat} (h0 : w0 < 2 ^ 3) (h1 : w1 < 2 ^ 4)
    (h2 : w2 < 2 ^ 3) (h3 : w3 < 2 ^ 7) (h4 : w4 < 2 ^ 2) (h5 : w5 < 2 ^ 6) (h6 : w6 < 2 ^ 7) :
    II2.f1 0 * (spread w0 : F) + II2.f1 3 * (spread w1 : F) + II2.f1 7 * (spread w2 : F) +
        II2.f1 10 * (spread w3 : F) + cubLoHiF (II2.f1 17) (II2.f1 18) (w4 : F) +
        II2.f1 19 * (spread w5 : F) + II2.f1 25 * (spread w6 : F) =
      ((spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 17) +
        spread (rotRight32 (w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) 19) +
        spread ((w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 +
          2 ^ 19 * w5 + 2 ^ 25 * w6) / 2 ^ 10) : Nat) : F) := by
  rw [cubLoHiF_eq _ _ (by simpa using h4)]
  have := sigma1W_field_bits h0 h1 h2 h3 h4 h5 h6
  linear_combination this

end FieldForms

end II2.Math
