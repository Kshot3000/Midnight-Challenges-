import Solution.MidnightSHA256Pareto.UnitSound
import Solution.MidnightSHA256Pareto.SpecBridge
import Solution.MidnightSHA256Pareto.Structure

namespace II2.MainSound
open Halo2 Midnight Midnight.Keygen
open Midnight.SHA256 (spread)
open Specs.SHA256 (upperSigma0 upperSigma1 lowerSigma0 lowerSigma1 Ch Maj not32)
open II2 II2.Lookup II2.Sound II2.Spec II2.Math II2.Structure

/-! # Soundness of the II2-9fix-3D SHA-256 main region

Proves `main_sound`: if every operation of `II2.mainOps` holds and the lookup table is loaded,
the 24 message cells hold bytes and the 32 digest cells hold the SHA-256 digest of those bytes. -/

/-! ## Arithmetic helpers -/

theorem spread_lt64 {x : ℕ} (h : x < 2 ^ 32) : spread x < 2 ^ 64 := by
  have := spread_lt_four_pow h
  rwa [show (4 : ℕ) ^ 32 = 2 ^ 64 by norm_num] at this

theorem cast_inj {a b : ℕ} (ha : a < 2 ^ 200) (hb : b < 2 ^ 200) (h : (a : F) = (b : F)) :
    a = b :=
  (F_natCast_inj (lt_trans ha (by norm_num)) (lt_trans hb (by norm_num))).1 h

theorem upperSigma1_lt {x : ℕ} (h : x < 2 ^ 32) : upperSigma1 x < 2 ^ 32 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotRight32_lt32 h 6) (rotRight32_lt32 h 11))
    (rotRight32_lt32 h 25)

theorem upperSigma0_lt {x : ℕ} (h : x < 2 ^ 32) : upperSigma0 x < 2 ^ 32 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotRight32_lt32 h 2) (rotRight32_lt32 h 13))
    (rotRight32_lt32 h 22)

theorem shr_lt {x : ℕ} (h : x < 2 ^ 32) (s : ℕ) : x / 2 ^ s < 2 ^ 32 :=
  lt_of_le_of_lt (Nat.div_le_self _ _) h

theorem lowerSigma0_lt {x : ℕ} (h : x < 2 ^ 32) : lowerSigma0 x < 2 ^ 32 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotRight32_lt32 h 7) (rotRight32_lt32 h 18))
    (shr_lt h 3)

theorem lowerSigma1_lt {x : ℕ} (h : x < 2 ^ 32) : lowerSigma1 x < 2 ^ 32 :=
  Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (rotRight32_lt32 h 17) (rotRight32_lt32 h 19))
    (shr_lt h 10)

/-! ## Cell facts -/

section Cells
variable (place : RegionIndex → ℕ) (env : Environment F) (self : RegionIndex)

/-- The three cells of an E unit at row `R` hold the word `e`. -/
def ECellsAt (R e : ℕ) : Prop :=
  cv place env (cell self cZ (R + 1)) = (e : F) ∧
  cv place env (cell self cX (R + 3)) = (spread e : F) ∧
  cv place env (cell self cZ (R + 3)) =
    ((spread (rotRight32 e 6) + spread (rotRight32 e 11) + spread (rotRight32 e 25) : ℕ) : F)

/-- The three cells of an A unit at row `R` hold the word `a`. -/
def ACellsAt (R a : ℕ) : Prop :=
  cv place env (cell self cZ (R + 1)) = (a : F) ∧
  cv place env (cell self cX (R + 3)) = (spread a : F) ∧
  cv place env (cell self cZ (R + 3)) =
    ((spread (rotRight32 a 2) + spread (rotRight32 a 13) + spread (rotRight32 a 22) : ℕ) : F)

/-- The three cells of a W unit at row `R` hold the word `w`. -/
def WCellsAt (R w : ℕ) : Prop :=
  cv place env (cell self cZ R) = (w : F) ∧
  cv place env (cell self cX (R + 3)) =
    ((spread (rotRight32 w 7) + spread (rotRight32 w 18) + spread (w / 2 ^ 3) : ℕ) : F) ∧
  cv place env (cell self cZ (R + 3)) =
    ((spread (rotRight32 w 17) + spread (rotRight32 w 19) + spread (w / 2 ^ 10) : ℕ) : F)

end Cells

/-! ## Unit cores -/

section Cores
variable {place : RegionIndex → ℕ} {env : Environment F} {self : RegionIndex}

/-- `xorNormOps ... false` fed a sum of three spread words. -/
theorem xcore_false {r x y z : ℕ} {accIn : Option Cell} {add1 sIn : Cell} {kf : ℕ}
    (loaded : TablesLoaded env)
    (H : Holds place self env (xorNormOps self r accIn add1 sIn kf false))
    (hs : cv place env sIn = ((spread x + spread y + spread z : ℕ) : F))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    (∀ c, accIn = some c → cv place env (cell self cZ r) = cv place env c) ∧
    cv place env (cell self cZ (r + 3)) =
      cv place env (cell self cZ r) + cv place env add1 + ((x ^^^ y ^^^ z : ℕ) : F) + (kf : F) := by
  obtain ⟨u, v, hu, hv, h1, hacc, h2⟩ := xorNorm_sound loaded H
  simp only [Bool.false_eq_true, ↓reduceIte] at h2
  have hl := spread_planes_lt hu hv
  have hr := spread_add_three_lt hx hy hz
  have e : spread u + 2 * spread v = spread x + spread y + spread z :=
    cast_inj (by omega) (by omega) (h1.symm.trans hs)
  rw [(normalise3 e).1] at h2
  exact ⟨hacc, h2⟩

/-- `xorNormOps ... true` (carry-splitting before W) fed a sum of three spread words. -/
theorem xcore_true {r x y z : ℕ} {accIn : Option Cell} {add1 sIn : Cell} {kf : ℕ}
    (loaded : TablesLoaded env)
    (H : Holds place self env (xorNormOps self r accIn add1 sIn kf true))
    (hs : cv place env sIn = ((spread x + spread y + spread z : ℕ) : F))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    (∀ c, accIn = some c → cv place env (cell self cZ r) = cv place env c) ∧
    cv place env (cell self cZ (r + 3)) + 2 ^ 32 * cv place env (cell self cY (r + 3)) =
      cv place env (cell self cZ r) + cv place env add1 + ((x ^^^ y ^^^ z : ℕ) : F) + (kf : F) := by
  obtain ⟨u, v, hu, hv, h1, hacc, h2⟩ := xorNorm_sound loaded H
  simp only [↓reduceIte] at h2
  have hl := spread_planes_lt hu hv
  have hr := spread_add_three_lt hx hy hz
  have e : spread u + 2 * spread v = spread x + spread y + spread z :=
    cast_inj (by omega) (by omega) (h1.symm.trans hs)
  rw [(normalise3 e).1] at h2
  exact ⟨hacc, h2⟩

/-- `majNormOps ... false` fed two spread words: adds `x &&& y`. -/
theorem mcore2_pos {r x y : ℕ} {s1 s2 : Cell} {kfExtra : ℕ} (loaded : TablesLoaded env)
    (H : Holds place self env (majNormOps self r s1 s2 kfExtra false))
    (hs : cv place env s1 + cv place env s2 + (kfExtra : F) = ((spread x + spread y : ℕ) : F))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    cv place env (cell self cZ (r + 3)) = cv place env (cell self cZ r) + ((x &&& y : ℕ) : F) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := majNorm_sound loaded H
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hl := spread_planes_lt hu hv
  have hx' := spread_lt64 hx
  have hy' := spread_lt64 hy
  have e : spread u + 2 * spread v = spread x + spread y :=
    cast_inj (by omega) (by omega) (h1.symm.trans hs)
  rw [h2, (normalise2 e).2]

/-- `majNormOps ... true` fed `(spreadMask - s1) + s2 + kfExtra = spread x + spread y`: adds `x &&& y`. -/
theorem mcore2_neg {r x y : ℕ} {s1 s2 : Cell} {kfExtra : ℕ} (loaded : TablesLoaded env)
    (H : Holds place self env (majNormOps self r s1 s2 kfExtra true))
    (hs : ((spreadMask : F) - cv place env s1) + cv place env s2 + (kfExtra : F) =
      ((spread x + spread y : ℕ) : F))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    cv place env (cell self cZ (r + 3)) = cv place env (cell self cZ r) + ((x &&& y : ℕ) : F) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := majNorm_sound loaded H
  simp only [↓reduceIte] at h1
  have hl := spread_planes_lt hu hv
  have hx' := spread_lt64 hx
  have hy' := spread_lt64 hy
  have e : spread u + 2 * spread v = spread x + spread y :=
    cast_inj (by omega) (by omega) (h1.symm.trans hs)
  rw [h2, (normalise2 e).2]

/-- `majNormOps ... false` fed three spread words: adds `Maj x y z`. -/
theorem mcore3 {r x y z : ℕ} {s1 s2 : Cell} {kfExtra : ℕ} (loaded : TablesLoaded env)
    (H : Holds place self env (majNormOps self r s1 s2 kfExtra false))
    (hs : cv place env s1 + cv place env s2 + (kfExtra : F) =
      ((spread x + spread y + spread z : ℕ) : F))
    (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hz : z < 2 ^ 32) :
    cv place env (cell self cZ (r + 3)) = cv place env (cell self cZ r) + ((Maj x y z : ℕ) : F) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := majNorm_sound loaded H
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  have hl := spread_planes_lt hu hv
  have hr := spread_add_three_lt hx hy hz
  have e : spread u + 2 * spread v = spread x + spread y + spread z :=
    cast_inj (by omega) (by omega) (h1.symm.trans hs)
  rw [h2, (normalise3 e).2]

/-- E unit whose incoming sum is `n`: its cells hold `n mod 2^32`. -/
theorem ecore {R n e : ℕ} {zIn : Option Cell} {xIn : Cell} {k : ℕ} (loaded : TablesLoaded env)
    (H : Holds place self env (eUnitOps self R zIn xIn k))
    (h : (match zIn with | some zc => cv place env zc | none => cv place env (cell self cZ R)) +
      cv place env xIn + (k : F) = (n : F))
    (hn : n < 2 ^ 200) (he : e = n % 2 ^ 32) : ECellsAt place env self R e := by
  obtain ⟨E, c, hE, hc, hzIn, hsum, h1, h2, h3⟩ := eUnit_sound loaded H
  have hz : cv place env (cell self cZ R) + cv place env xIn + (k : F) = (n : F) := by
    cases zIn with
    | none => exact h
    | some zc => rw [hzIn zc rfl]; exact h
  have e1 : n = E + 2 ^ 32 * c := cast_inj hn (by omega) (by rw [← hz, hsum]; push_cast; ring)
  have : E = e := by rw [he, e1]; omega
  subst this
  exact ⟨h1, h2, h3⟩

/-- A unit whose incoming sum is `n`: its cells hold `n mod 2^32`. -/
theorem acore {R n a : ℕ} {zIn : Option Cell} {k : ℕ} {prevSp : Option Cell}
    (loaded : TablesLoaded env) (hzero : cv place env (zeroCell self) = 0)
    (H : Holds place self env (aUnitOps self R zIn k prevSp))
    (h : (match zIn with | some zc => cv place env zc | none => cv place env (cell self cZ R)) +
      (k : F) = (n : F))
    (hn : n < 2 ^ 200) (ha : a = n % 2 ^ 32) :
    ACellsAt place env self R a ∧
      (∀ prev, prevSp = some prev →
        cv place env (cell self cZ (R + 4)) = (spread a : F) + cv place env prev) := by
  obtain ⟨A, c, hA, hc, hzIn, hsum, h1, h2, h3, hpair⟩ := aUnit_sound loaded hzero H
  have hz : cv place env (cell self cZ R) + (k : F) = (n : F) := by
    cases zIn with
    | none => exact h
    | some zc => rw [hzIn zc rfl]; exact h
  have e1 : n = A + 2 ^ 32 * c := cast_inj hn (by omega) (by rw [← hz, hsum]; push_cast; ring)
  have : A = a := by rw [ha, e1]; omega
  subst this
  exact ⟨⟨h1, h2, h3⟩, hpair⟩

/-- W unit when `Z(R)` is already known to be a 32-bit word `w` (for `W[1..5]`). -/
theorem wcore_direct {R w : ℕ} {carryZero : Bool} (loaded : TablesLoaded env)
    (H : Holds place self env (wUnitOps self R carryZero))
    (hz : cv place env (cell self cZ R) = (w : F)) (hw : w < 2 ^ 32) :
    WCellsAt place env self R w := by
  obtain ⟨W, -, hW, -, -, h1, h2, h3⟩ := wUnit_sound loaded H
  have : W = w := cast_inj (by omega) (by omega) (h1.symm.trans hz)
  subst this
  exact ⟨h1, h2, h3⟩

/-- W unit paired with a preceding `Xor-2W` giving `Z(R) + 2^32 * Y(R) = n`. -/
theorem wcore_carry {R n w : ℕ} {carryZero : Bool} (loaded : TablesLoaded env)
    (H : Holds place self env (wUnitOps self R carryZero))
    (hsum : cv place env (cell self cZ R) + 2 ^ 32 * cv place env (cell self cY R) = (n : F))
    (hn : n < 2 ^ 200) (hw : w = n % 2 ^ 32) :
    WCellsAt place env self R w := by
  obtain ⟨W, c, hW, hc, hy, h1, h2, h3⟩ := wUnit_sound loaded H
  have e1 : n = W + 2 ^ 32 * c :=
    cast_inj hn (by omega) (by rw [← hsum, h1, hy]; push_cast; ring)
  have : W = w := by rw [hw, e1]; omega
  subst this
  exact ⟨h1, h2, h3⟩

end Cores

/-! ## Honest functions and unreduced `W[62..63]` -/

section Honest
variable (m : Midnight.SHA256.Spec.Message)

theorem Efn_init : Efn m 0 = iv 7 ∧ Efn m 1 = iv 6 ∧ Efn m 2 = iv 5 ∧ Efn m 3 = iv 4 := by
  obtain ⟨-, -, -, -, e3, e2, e1, e0⟩ := honest_init m
  exact ⟨e0, e1, e2, e3⟩

theorem Afn_init : Afn m 0 = iv 3 ∧ Afn m 1 = iv 2 ∧ Afn m 2 = iv 1 ∧ Afn m 3 = iv 0 := by
  obtain ⟨a3, a2, a1, a0, -, -, -, -⟩ := honest_init m
  exact ⟨a0, a1, a2, a3⟩

theorem roundStep (t : ℕ) : RoundStep (Wfn m) (Afn m) (Efn m) t :=
  (honest_isTrace m (t + 1)).2 t (by omega)

theorem Efn_lt (s : ℕ) : Efn m s < 2 ^ 32 := by
  by_cases h : 4 ≤ s
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
    rw [(roundStep m t).2]
    exact Nat.mod_lt _ (by norm_num)
  · obtain ⟨e0, e1, e2, e3⟩ := Efn_init m
    interval_cases s
    · rw [e0]; exact iv_lt 7 (by norm_num)
    · rw [e1]; exact iv_lt 6 (by norm_num)
    · rw [e2]; exact iv_lt 5 (by norm_num)
    · rw [e3]; exact iv_lt 4 (by norm_num)

theorem Afn_lt (s : ℕ) : Afn m s < 2 ^ 32 := by
  by_cases h : 4 ≤ s
  · obtain ⟨t, rfl⟩ : ∃ t, s = t + 4 := ⟨s - 4, by omega⟩
    rw [(roundStep m t).1]
    exact Nat.mod_lt _ (by norm_num)
  · obtain ⟨e0, e1, e2, e3⟩ := Afn_init m
    interval_cases s
    · rw [e0]; exact iv_lt 3 (by norm_num)
    · rw [e1]; exact iv_lt 2 (by norm_num)
    · rw [e2]; exact iv_lt 1 (by norm_num)
    · rw [e3]; exact iv_lt 0 (by norm_num)

/-- Unreduced schedule sum for `t ≥ 16` (used directly without mod-`2^32` reduction at `t = 62, 63`). -/
def Wunred (t : ℕ) : ℕ :=
  lowerSigma1 (Wfn m (t - 2)) + Wfn m (t - 7) + lowerSigma0 (Wfn m (t - 15)) + Wfn m (t - 16)

/-- The raw word entering round `t`'s `c1` accumulator: reduced `Wfn m t` for `t ≤ 61`,
unreduced `Wunred m t` for `t = 62, 63`. -/
def Wraw (t : ℕ) : ℕ :=
  if t ≤ 61 then Wfn m t else Wunred m t

/-- The raw `T1` sum accumulated in `Z(rnd t + 9)` before mod-`2^32` reduction. -/
def T1raw (t : ℕ) : ℕ :=
  Efn m t + upperSigma1 (Efn m (t + 3)) + Ch (Efn m (t + 3)) (Efn m (t + 2)) (Efn m (t + 1)) +
    kc t + Wraw m t

theorem Wunred_lt {t : ℕ} (ht1 : 16 ≤ t) (ht2 : t < 64)
    (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32) : Wunred m t < 4 * 2 ^ 32 := by
  unfold Wunred
  exact unreduced_sum4_lt (lowerSigma1_lt (hWlt (t - 2) (by omega))) (hWlt (t - 7) (by omega))
    (lowerSigma0_lt (hWlt (t - 15) (by omega))) (hWlt (t - 16) (by omega))

theorem Wunred_mod {t : ℕ} (ht1 : 16 ≤ t) (ht2 : t < 64) : Wunred m t % 2 ^ 32 = Wfn m t :=
  ((Wfn_isSchedule m).2 t ht1 ht2).symm

theorem Wraw_lt {t : ℕ} (ht : t < 64) (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32) :
    Wraw m t < 4 * 2 ^ 32 := by
  unfold Wraw
  split_ifs with h
  · have := hWlt t ht; omega
  · exact Wunred_lt m (by omega) ht hWlt

theorem Wraw_mod {t : ℕ} (ht : t < 64) (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32) :
    Wraw m t % 2 ^ 32 = Wfn m t := by
  unfold Wraw
  split_ifs with h
  · exact Nat.mod_eq_of_lt (hWlt t ht)
  · exact Wunred_mod m (by omega) ht

theorem T1raw_lt {t : ℕ} (ht : t < 64) (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32) :
    T1raw m t < 8 * 2 ^ 32 := by
  unfold T1raw
  have := upperSigma1_lt (Efn_lt m (t + 3))
  have := Ch_lt (Efn_lt m (t + 3)) (Efn m (t + 2)) (Efn m (t + 1))
  have := Efn_lt m t
  have := kc_lt t ht
  have := Wraw_lt m ht hWlt
  omega

theorem T1raw_mod {t : ℕ} (ht : t < 64) (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32) :
    T1raw m t % 2 ^ 32 = T1 (Wfn m) (Efn m) t % 2 ^ 32 := by
  unfold T1raw T1
  rw [unreduced_t1_mod, Wraw_mod m ht hWlt]

theorem T2_lt (t : ℕ) : T2 (Afn m) t < 2 ^ 33 := by
  unfold T2
  have := upperSigma0_lt (Afn_lt m (t + 3))
  have := maj_lt (Afn_lt m (t + 3)) (Afn_lt m (t + 2)) (z := Afn m (t + 1))
  omega

end Honest

/-! ## Facts per index -/

section Facts
variable (place : RegionIndex → ℕ) (env : Environment F) (self : RegionIndex)
  (m : Midnight.SHA256.Spec.Message)

/-- The E cells of index `s ≥ 1` (circuit `E_s`, shifted index `s + 3`). -/
def EF (s : ℕ) : Prop := ECellsAt place env self (eRow s) (Efn m (s + 3))

/-- The A cells of index `s ≥ 1`, and the pair cell from `s = 2` on. -/
def AF (s : ℕ) : Prop :=
  ACellsAt place env self (aRow s) (Afn m (s + 3)) ∧
  (2 ≤ s → cv place env (aPair self s) =
    ((spread (Afn m (s + 3)) + spread (Afn m (s + 2)) : ℕ) : F))

/-- The W cells of a non-constant index `s ≤ 61`. -/
def WF (s : ℕ) : Prop :=
  cv place env (wPlain self s) = (Wfn m s : F) ∧ (1 ≤ s → WCellsAt place env self (wRow s) (Wfn m s))

/-- `W_s` as an addend (`s ≤ 61`): `wPlain self s` plus the folded constant. -/
def WAddOK (s : ℕ) : Prop :=
  cv place env (wPlain self s) + ((if constW s then wConst s else 0 : ℕ) : F) = (Wfn m s : F)

end Facts

/-! ## Message words -/

section Words
variable {place : RegionIndex → ℕ} {env : Environment F} {self : RegionIndex}
  {m : Midnight.SHA256.Spec.Message}

theorem bytes_of_unit {first : RegionIndex} {t r : ℕ}
    (loaded : TablesLoaded env)
    (H : Holds place self env (bytesInOps self r (byteCell first (4 * t))
      (byteCell first (4 * t + 1)) (byteCell first (4 * t + 2)) (byteCell first (4 * t + 3)))) :
    ∀ k, k < 4 → ∃ x : ℕ, x < 256 ∧ cv place env (byteCell first (4 * t + k)) = (x : F) := by
  obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, e0, e1, e2, e3, -⟩ := bytesIn_sound loaded H
  intro k hk
  interval_cases k
  · exact ⟨x0, h0, e0⟩
  · exact ⟨x1, h1, e1⟩
  · exact ⟨x2, h2, e2⟩
  · exact ⟨x3, h3, e3⟩

theorem bytes_word {first : RegionIndex} {t r : ℕ} (ht : t < 6)
    (loaded : TablesLoaded env)
    (hm : ∀ i (hi : i < 24), m[i] = (cv place env (byteCell first i)).val)
    (H : Holds place self env (bytesInOps self r (byteCell first (4 * t))
      (byteCell first (4 * t + 1)) (byteCell first (4 * t + 2)) (byteCell first (4 * t + 3)))) :
    cv place env (cell self cZ (r + 2)) = (Wfn m t : F) := by
  obtain ⟨x0, x1, x2, x3, h0, h1, h2, h3, e0, e1, e2, e3, ew⟩ := bytesIn_sound loaded H
  have hw : Wfn m t = msgWord m t := (Wfn_isSchedule m).1.1 t ht
  have b0 : byteOf m (4 * t) = x0 := by
    rw [byteOf_eq m _ (by omega), hm _ (by omega), e0, F_val_natCast (by omega)]
  have b1 : byteOf m (4 * t + 1) = x1 := by
    rw [byteOf_eq m _ (by omega), hm _ (by omega), e1, F_val_natCast (by omega)]
  have b2 : byteOf m (4 * t + 2) = x2 := by
    rw [byteOf_eq m _ (by omega), hm _ (by omega), e2, F_val_natCast (by omega)]
  have b3 : byteOf m (4 * t + 3) = x3 := by
    rw [byteOf_eq m _ (by omega), hm _ (by omega), e3, F_val_natCast (by omega)]
  rw [ew, hw, msgWord, b0, b1, b2, b3, bytesToWord32BE_eq]

theorem wPlain_eq_wRow {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 61) (h : t ≤ 5 ∨ 16 ≤ t) :
    wPlain self t = cell self cZ (wRow t) := by
  unfold wPlain
  have h0 : t ≠ 0 := by omega
  rcases h with h5 | h16
  · simp [h0, h5]
  · simp [h0, show ¬ t ≤ 5 by omega, show ¬ t ≤ 15 by omega, ht2]

theorem waddOK {s : ℕ} (hs : s ≤ 61) (hzero : cv place env (zeroCell self) = 0)
    (hW : constW s = false → cv place env (wPlain self s) = (Wfn m s : F)) :
    WAddOK place env self m s := by
  unfold WAddOK
  cases h : constW s
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero]
    exact hW h
  · simp only [↓reduceIte]
    have hb : 6 ≤ s ∧ s ≤ 15 := by simpa [constW] using h
    have hwp : wPlain self s = zeroCell self := by
      unfold wPlain
      simp [show s ≠ 0 by omega, show ¬ s ≤ 5 by omega, hb.2]
    rw [hwp, hzero, zero_add, wConst_eq_W m (Wfn m) (Wfn_isSchedule m) s hb.1 hb.2]

/-- `W_t` for `t = 1..5`: message bytes, then a W unit. -/
theorem word_bytes {first : RegionIndex} {t : ℕ} (ht1 : 1 ≤ t) (ht5 : t ≤ 5)
    (loaded : TablesLoaded env)
    (hm : ∀ i (hi : i < 24), m[i] = (cv place env (byteCell first i)).val)
    (hWlt : Wfn m t < 2 ^ 32) (H : Holds place self env (wordOps first self t)) :
    WCellsAt place env self (wRow t) (Wfn m t) := by
  obtain ⟨Hb, Hw⟩ := (wordOps_forall_small _ first self t ht5).mp H
  have hz := bytes_word (by omega) loaded hm Hb
  rw [← wRow_small t ht1 ht5]
  exact wcore_direct loaded Hw hz hWlt

/-- `W_t` for `t = 16..61`: one or two `xorNormOps` blocks, then a W unit. -/
theorem word_sched {first : RegionIndex} {t : ℕ} (h16 : 16 ≤ t) (ht61 : t ≤ 61)
    (loaded : TablesLoaded env) (hzero : cv place env (zeroCell self) = 0)
    (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32)
    (H : Holds place self env (wordOps first self t))
    (hS1 : s1Const t = false → WCellsAt place env self (wRow (t - 2)) (Wfn m (t - 2)))
    (hS0 : s0Const t = false → WCellsAt place env self (wRow (t - 15)) (Wfn m (t - 15)))
    (hA7 : WAddOK place env self m (t - 7)) (hA16 : WAddOK place env self m (t - 16)) :
    WCellsAt place env self (wRow t) (Wfn m t) := by
  have hsched : Wfn m t = Wunred m t % 2 ^ 32 := (Wunred_mod m h16 (by omega)).symm
  have hunred_lt : Wunred m t < 4 * 2 ^ 32 := Wunred_lt m h16 (by omega) hWlt
  have b2 := hWlt (t - 2) (by omega)
  have b15 := hWlt (t - 15) (by omega)
  have e1 : lowerSigma1 (Wfn m (t - 2)) = rotRight32 (Wfn m (t - 2)) 17 ^^^
      rotRight32 (Wfn m (t - 2)) 19 ^^^ Wfn m (t - 2) / 2 ^ 10 := rfl
  have e0 : lowerSigma0 (Wfn m (t - 15)) = rotRight32 (Wfn m (t - 15)) 7 ^^^
      rotRight32 (Wfn m (t - 15)) 18 ^^^ Wfn m (t - 15) / 2 ^ 3 := rfl
  unfold WAddOK at hA7 hA16
  by_cases hs1 : t ≤ 17
  · -- s1Const t = true, s0Const t = false (t = 16, 17)
    obtain ⟨Hx, Hw⟩ := (wordOps_forall_s1 _ first self t h16 hs1).mp H
    have hs1t : s1Const t = true := by simp [s1Const]; omega
    have hs0f : s0Const t = false := by simp [s0Const]; omega
    have hwc : wConst (t - 2) = Wfn m (t - 2) :=
      wConst_eq_W m (Wfn m) (Wfn_isSchedule m) (t - 2) (by omega) (by omega)
    obtain ⟨-, hsig0, -⟩ := hS0 hs0f
    obtain ⟨hacc, hsum⟩ := xcore_true loaded Hx hsig0
      (rotRight32_lt32 b15 7) (rotRight32_lt32 b15 18) (shr_lt b15 3)
    have hzk := hacc _ rfl
    have hk : schedConst t = lowerSigma1 (Wfn m (t - 2)) +
        (if constW (t - 7) then wConst (t - 7) else 0) +
        (if constW (t - 16) then wConst (t - 16) else 0) := by
      unfold schedConst; simp only [hs1t, hs0f, Bool.false_eq_true, ↓reduceIte, add_zero]; rw [hwc]
    rw [← wRow_s1 t h16 hs1]
    apply wcore_carry loaded (by rwa [wRow_s1 t h16 hs1]) (n := Wunred m t) _ (by omega) hsched
    rw [hsum, hzk, ← e0, hk]
    unfold Wunred
    simp only [Nat.cast_add]
    linear_combination hA7 + hA16
  · by_cases hs0 : 21 ≤ t ∧ t ≤ 30
    · -- s1Const t = false, s0Const t = true (t = 21..30)
      obtain ⟨Hx, Hw⟩ := (wordOps_forall_s0 _ first self t hs0.1 hs0.2).mp H
      have hs1f : s1Const t = false := by simp [s1Const]; omega
      have hs0t : s0Const t = true := by simp [s0Const]; omega
      have hwc : wConst (t - 15) = Wfn m (t - 15) :=
        wConst_eq_W m (Wfn m) (Wfn_isSchedule m) (t - 15) (by omega) (by omega)
      obtain ⟨-, -, hsig1⟩ := hS1 hs1f
      obtain ⟨hacc, hsum⟩ := xcore_true loaded Hx hsig1
        (rotRight32_lt32 b2 17) (rotRight32_lt32 b2 19) (shr_lt b2 10)
      have hzk := hacc _ rfl
      have hk : schedConst t = lowerSigma0 (Wfn m (t - 15)) +
          (if constW (t - 7) then wConst (t - 7) else 0) +
          (if constW (t - 16) then wConst (t - 16) else 0) := by
        unfold schedConst; simp only [hs1f, hs0t, Bool.false_eq_true, ↓reduceIte, zero_add]; rw [hwc]
      rw [← wRow_s0 t hs0.1 hs0.2]
      apply wcore_carry loaded (by rwa [wRow_s0 t hs0.1 hs0.2]) (n := Wunred m t) _ (by omega) hsched
      rw [hsum, hzk, ← e1, hk]
      unfold Wunred
      simp only [Nat.cast_add]
      linear_combination hA7 + hA16
    · -- both sigma words non-constant: (18 ≤ t ≤ 20) ∨ (31 ≤ t ≤ 61)
      have hboth : (18 ≤ t ∧ t ≤ 20) ∨ (31 ≤ t ∧ t ≤ 61) := by omega
      obtain ⟨Hx1, Hx2, Hw⟩ := (wordOps_forall_both _ first self t hboth).mp H
      have hs1f : s1Const t = false := by simp [s1Const]; omega
      have hs0f : s0Const t = false := by simp [s0Const]; omega
      obtain ⟨-, -, hsig1⟩ := hS1 hs1f
      obtain ⟨-, hsig0, -⟩ := hS0 hs0f
      obtain ⟨hacc1, hsum1⟩ := xcore_false loaded Hx1 hsig1
        (rotRight32_lt32 b2 17) (rotRight32_lt32 b2 19) (shr_lt b2 10)
      have hzk1 := hacc1 _ rfl
      obtain ⟨-, hsum2⟩ := xcore_true loaded Hx2 hsig0
        (rotRight32_lt32 b15 7) (rotRight32_lt32 b15 18) (shr_lt b15 3)
      have hk : schedConst t = (if constW (t - 7) then wConst (t - 7) else 0) +
          (if constW (t - 16) then wConst (t - 16) else 0) := by
        unfold schedConst; simp only [hs1f, hs0f, Bool.false_eq_true, ↓reduceIte, zero_add]
      rw [← wRow_both t hboth]
      apply wcore_carry loaded (by rwa [wRow_both t hboth]) (n := Wunred m t) _ (by omega) hsched
      have hrow6 : base t + 3 + 3 = base t + 6 := by omega
      rw [hrow6] at hsum2
      rw [hsum2, hsum1, hzk1, hzero, ← e1, ← e0, hk]
      unfold Wunred
      simp only [Nat.cast_add]
      linear_combination hA7 + hA16

/-- `W_t` for `t = 62, 63`: unreduced sum chained straight into `Z(rnd t)`. -/
theorem word_unred {first : RegionIndex} {t : ℕ} (h62 : 62 ≤ t) (ht63 : t ≤ 63)
    (loaded : TablesLoaded env) (hzero : cv place env (zeroCell self) = 0)
    (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32)
    (H : Holds place self env (wordOps first self t))
    (hS1 : WCellsAt place env self (wRow (t - 2)) (Wfn m (t - 2)))
    (hS0 : WCellsAt place env self (wRow (t - 15)) (Wfn m (t - 15)))
    (hA7 : WAddOK place env self m (t - 7)) (hA16 : WAddOK place env self m (t - 16)) :
    cv place env (cell self cZ (rnd t)) = (Wunred m t : F) := by
  obtain ⟨Hx1, Hx2⟩ := (wordOps_forall_unred _ first self t h62).mp H
  have b2 := hWlt (t - 2) (by omega)
  have b15 := hWlt (t - 15) (by omega)
  have e1 : lowerSigma1 (Wfn m (t - 2)) = rotRight32 (Wfn m (t - 2)) 17 ^^^
      rotRight32 (Wfn m (t - 2)) 19 ^^^ Wfn m (t - 2) / 2 ^ 10 := rfl
  have e0 : lowerSigma0 (Wfn m (t - 15)) = rotRight32 (Wfn m (t - 15)) 7 ^^^
      rotRight32 (Wfn m (t - 15)) 18 ^^^ Wfn m (t - 15) / 2 ^ 3 := rfl
  obtain ⟨hacc1, hsum1⟩ := xcore_false loaded Hx1 hS1.2.2
    (rotRight32_lt32 b2 17) (rotRight32_lt32 b2 19) (shr_lt b2 10)
  have hzk1 := hacc1 _ rfl
  obtain ⟨-, hsum2⟩ := xcore_false loaded Hx2 hS0.2.1
    (rotRight32_lt32 b15 7) (rotRight32_lt32 b15 18) (shr_lt b15 3)
  have hsc : schedConst t = 0 := by
    rcases (by omega : t = 62 ∨ t = 63) with rfl | rfl
    · exact schedConst_62
    · exact schedConst_63
  have hc7 : constW (t - 7) = false := by simp [constW]; omega
  have hc16 : constW (t - 16) = false := by simp [constW]; omega
  unfold WAddOK at hA7 hA16
  simp only [hc7, hc16, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero] at hA7 hA16
  rw [← rnd_unred t h62 ht63, show base t + 6 = base t + 3 + 3 by omega,
    hsum2, hsum1, hzk1, hzero, hsc, ← e1, ← e0]
  unfold Wunred
  push_cast
  linear_combination hA7 + hA16

end Words

/-! ## One round (`c1..c5`, plus `A_{t+1}` and `E_{t+1}` for `t < 63`) -/

section Round
variable {place : RegionIndex → ℕ} {env : Environment F} {self : RegionIndex}
  {m : Midnight.SHA256.Spec.Message}

/-- Common core of `roundOps self t` (`1 ≤ t ≤ 63`): computes `Z(rnd t + 9) = T1raw m t`
and `Z(rnd t + 15) = T1raw m t + T2 (Afn m) t`. -/
theorem round_c1_c5 {t : ℕ} (ht1 : 1 ≤ t) (ht63 : t ≤ 63)
    (loaded : TablesLoaded env) (hzero : cv place env (zeroCell self) = 0)
    (H : Holds place self env (roundOps self t))
    (hEt : EF place env self m t) (hE1 : 2 ≤ t → EF place env self m (t - 1))
    (hE2 : 3 ≤ t → EF place env self m (t - 2)) (hE3 : 4 ≤ t → EF place env self m (t - 3))
    (hAt : AF place env self m t) (hA2 : 3 ≤ t → AF place env self m (t - 2))
    (hW : cv place env (wPlain self t) + ((if constW t then wConst t else 0 : ℕ) : F) =
      (Wraw m t : F)) :
    cv place env (cell self cZ (rnd t + 9)) = (T1raw m t : F) ∧
    cv place env (cell self cZ (rnd t + 15)) = ((T1raw m t + T2 (Afn m) t : ℕ) : F) := by
  unfold roundOps at H
  simp only [holds_append] at H
  obtain ⟨⟨⟨⟨⟨Hc1, Hc2⟩, Hc3⟩, Hc4⟩, Hc5⟩, -⟩ := H
  have hE3lt := Efn_lt m (t + 3)
  have hE2lt := Efn_lt m (t + 2)
  have hE1lt := Efn_lt m (t + 1)
  have hA3lt := Afn_lt m (t + 3)
  have hA2lt := Afn_lt m (t + 2)
  have hA1lt := Afn_lt m (t + 1)
  -- c1: Z(rnd t + 3) = Σ1(e_t) + h + Wraw_t + kc_t
  obtain ⟨hacc1, hsum1⟩ := xcore_false loaded Hc1 hEt.2.2
    (rotRight32_lt32 hE3lt 6) (rotRight32_lt32 hE3lt 11) (rotRight32_lt32 hE3lt 25)
  have hz0_c1 : cv place env (cell self cZ (rnd t)) = cv place env (wPlain self t) := by
    by_cases h62 : 62 ≤ t
    · have hwp : wPlain self t = cell self cZ (rnd t) := by
        unfold wPlain
        simp [show t ≠ 0 by omega, show ¬ t ≤ 5 by omega, show ¬ t ≤ 15 by omega,
          show ¬ t ≤ 61 by omega]
      rw [hwp]
    · exact hacc1 (wPlain self t) (by simp [h62])
  have hEs' : cv place env (eSp self t) = (spread (Efn m (t + 3)) : F) := hEt.2.1
  have hh_ok : cv place env (if 4 ≤ t then ePlain self (t - 3) else zeroCell self) +
      ((if 4 ≤ t then 0 else e0 (3 - t) : ℕ) : F) = (Efn m t : F) := by
    by_cases h4 : 4 ≤ t
    · simp only [h4, ↓reduceIte, Nat.cast_zero, add_zero]
      have := (hE3 h4).1
      rw [show t - 3 + 3 = t by omega] at this
      exact this
    · simp only [h4, ↓reduceIte, hzero, zero_add]
      have he : Efn m t = e0 (3 - t) := by
        obtain ⟨-, e1, e2, e3⟩ := Efn_init m
        rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
        · exact e1
        · exact e2
        · exact e3
      rw [he]
  have hc1 : cv place env (cell self cZ (rnd t + 3)) =
      ((upperSigma1 (Efn m (t + 3)) + Efn m t + Wraw m t + kc t : ℕ) : F) := by
    rw [hsum1, hz0_c1, show upperSigma1 (Efn m (t + 3)) = rotRight32 (Efn m (t + 3)) 6 ^^^
      rotRight32 (Efn m (t + 3)) 11 ^^^ rotRight32 (Efn m (t + 3)) 25 from rfl]
    simp only [Nat.cast_add]
    linear_combination hh_ok + hW
  -- c2: Z(rnd t + 6) = Z(rnd t + 3) + (e_t &&& f_t)
  have hc2 : cv place env (cell self cZ (rnd t + 6)) =
      cv place env (cell self cZ (rnd t + 3)) + ((Efn m (t + 3) &&& Efn m (t + 2) : ℕ) : F) := by
    by_cases h2 : 2 ≤ t
    · simp only [h2, ↓reduceIte] at Hc2
      have hf : cv place env (eSp self (t - 1)) = (spread (Efn m (t + 2)) : F) := by
        have := (hE1 h2).2.1
        rw [show t - 1 + 3 = t + 2 by omega] at this
        exact this
      exact mcore2_pos loaded Hc2 (by rw [hEs', hf]; push_cast; ring) hE3lt hE2lt
    · simp only [h2, ↓reduceIte] at Hc2
      have ht_eq : t = 1 := by omega
      have hf : Efn m (t + 2) = e0 0 := by
        obtain ⟨-, -, -, e3⟩ := Efn_init m
        rw [ht_eq]; exact e3
      exact mcore2_pos loaded Hc2
        (by rw [hzero, hEs', hf]; simp only [sp]; push_cast; ring) hE3lt hE2lt
  -- c3: Z(rnd t + 9) = Z(rnd t + 6) + (not32 e_t &&& g_t) = T1raw m t
  have hc3 : cv place env (cell self cZ (rnd t + 9)) =
      cv place env (cell self cZ (rnd t + 6)) +
        ((not32 (Efn m (t + 3)) &&& Efn m (t + 1) : ℕ) : F) := by
    have hneg : (spreadMask : F) - cv place env (eSp self t) =
        (spread (not32 (Efn m (t + 3))) : F) := by
      rw [hEs', spread_not32_field hE3lt]
    by_cases h3 : 3 ≤ t
    · simp only [h3, ↓reduceIte] at Hc3
      have hg : cv place env (eSp self (t - 2)) = (spread (Efn m (t + 1)) : F) := by
        have := (hE2 h3).2.1
        rw [show t - 2 + 3 = t + 1 by omega] at this
        exact this
      exact mcore2_neg loaded Hc3
        (by rw [hneg, hg]; push_cast; ring) (not32_lt hE3lt) hE1lt
    · simp only [h3, ↓reduceIte] at Hc3
      have hg : Efn m (t + 1) = e0 (2 - t) := by
        obtain ⟨-, -, e2, e3⟩ := Efn_init m
        rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
        · exact e2
        · exact e3
      exact mcore2_neg loaded Hc3
        (by rw [hneg, hzero, hg]; simp only [sp]; push_cast; ring) (not32_lt hE3lt) hE1lt
  have hT1raw : cv place env (cell self cZ (rnd t + 9)) = (T1raw m t : F) := by
    rw [hc3, hc2, hc1]
    unfold T1raw
    rw [← choice_add hE3lt (Efn m (t + 2)) (Efn m (t + 1))]
    push_cast
    ring
  -- c4: Z(rnd t + 12) = T1raw m t + Σ0(a_t)
  obtain ⟨-, hsum4⟩ := xcore_false loaded Hc4 hAt.1.2.2
    (rotRight32_lt32 hA3lt 2) (rotRight32_lt32 hA3lt 13) (rotRight32_lt32 hA3lt 22)
  have hc4 : cv place env (cell self cZ (rnd t + 12)) =
      ((T1raw m t + upperSigma0 (Afn m (t + 3)) : ℕ) : F) := by
    rw [show rnd t + 12 = rnd t + 9 + 3 by omega, hsum4, hT1raw, hzero,
      show upperSigma0 (Afn m (t + 3)) = rotRight32 (Afn m (t + 3)) 2 ^^^
        rotRight32 (Afn m (t + 3)) 13 ^^^ rotRight32 (Afn m (t + 3)) 22 from rfl]
    push_cast
    ring
  -- c5: Z(rnd t + 15) = Z(rnd t + 12) + Maj(a_t, b_t, c_t) = T1raw m t + T2 (Afn m) t
  have hc5 : cv place env (cell self cZ (rnd t + 15)) =
      cv place env (cell self cZ (rnd t + 12)) +
        ((Maj (Afn m (t + 3)) (Afn m (t + 2)) (Afn m (t + 1)) : ℕ) : F) := by
    by_cases h3 : 3 ≤ t
    · simp only [h3, ↓reduceIte] at Hc5
      have hp := hAt.2 (by omega)
      have hc : cv place env (aSp self (t - 2)) = (spread (Afn m (t + 1)) : F) := by
        have := (hA2 h3).1.2.1
        rw [show t - 2 + 3 = t + 1 by omega] at this
        exact this
      exact mcore3 loaded Hc5 (by rw [hp, hc]; push_cast; ring) hA3lt hA2lt hA1lt
    · by_cases h2 : t = 2
      · rw [ite_eq_right h3, ite_eq_left h2] at Hc5
        have hp : cv place env (aPair self 2) =
            ((spread (Afn m (t + 3)) + spread (Afn m (t + 2)) : ℕ) : F) := by
          have := hAt.2 (by omega)
          rw [h2] at this ⊢
          exact this
        have hc : Afn m (t + 1) = a0 0 := by
          obtain ⟨-, -, -, a3⟩ := Afn_init m
          rw [h2]; exact a3
        exact mcore3 loaded Hc5
          (by rw [hzero, hp, hc]; simp only [sp]; push_cast; ring) hA3lt hA2lt hA1lt
      · have h1 : t = 1 := by omega
        rw [ite_eq_right h3, ite_eq_right h2] at Hc5
        have ha : cv place env (aSp self 1) = (spread (Afn m (t + 3)) : F) := by
          have : cv place env (aSp self t) = (spread (Afn m (t + 3)) : F) := hAt.1.2.1
          rw [h1] at this ⊢
          exact this
        have hb : Afn m (t + 2) = a0 0 := by
          obtain ⟨-, -, -, a3⟩ := Afn_init m
          rw [h1]; exact a3
        have hc : Afn m (t + 1) = a0 1 := by
          obtain ⟨-, -, a2, -⟩ := Afn_init m
          rw [h1]; exact a2
        exact mcore3 loaded Hc5
          (by rw [hzero, ha, hb, hc]; simp only [sp]; push_cast; ring) hA3lt hA2lt hA1lt
  refine ⟨hT1raw, ?_⟩
  rw [hc5, hc4]
  unfold T2
  push_cast
  ring

/-- Round `t` (`1 ≤ t < 63`) produces `EF (t + 1)` and `AF (t + 1)`. -/
theorem round_step {t : ℕ} (ht1 : 1 ≤ t) (ht63 : t < 63)
    (loaded : TablesLoaded env) (hzero : cv place env (zeroCell self) = 0)
    (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32)
    (H : Holds place self env (roundOps self t))
    (hEt : EF place env self m t) (hE1 : 2 ≤ t → EF place env self m (t - 1))
    (hE2 : 3 ≤ t → EF place env self m (t - 2)) (hE3 : 4 ≤ t → EF place env self m (t - 3))
    (hAt : AF place env self m t) (hA2 : 3 ≤ t → AF place env self m (t - 2))
    (hA3 : 4 ≤ t → AF place env self m (t - 3))
    (hW : cv place env (wPlain self t) + ((if constW t then wConst t else 0 : ℕ) : F) =
      (Wraw m t : F)) :
    EF place env self m (t + 1) ∧ AF place env self m (t + 1) := by
  obtain ⟨hT1raw, hT12⟩ := round_c1_c5 ht1 (by omega) loaded hzero H hEt hE1 hE2 hE3 hAt hA2 hW
  unfold roundOps at H
  simp only [holds_append, ht63, ↓reduceIte] at H
  obtain ⟨-, HaUnit, HeUnit⟩ := H
  have hT1lt := T1raw_lt m (t := t) (by omega) hWlt
  have hT2lt := T2_lt m t
  have hT1mod := T1raw_mod m (t := t) (by omega) hWlt
  have hA0lt := Afn_lt m t
  obtain ⟨rA, rE⟩ := roundStep m t
  have hrA : Afn m (t + 4) = (T1raw m t + T2 (Afn m) t) % 2 ^ 32 := by
    rw [rA, ← mod_add_two_pow32, ← hT1mod, mod_add_two_pow32]
  have hrE : Efn m (t + 4) = (T1raw m t + Afn m t) % 2 ^ 32 := by
    rw [rE, Nat.add_comm, ← mod_add_two_pow32, ← hT1mod, mod_add_two_pow32]
  -- A_{t+1} at rnd t + 15 = aRow (t + 1)
  obtain ⟨hAu, hApair⟩ := acore loaded hzero HaUnit (n := T1raw m t + T2 (Afn m) t)
    (a := Afn m (t + 4)) (by rw [hT12]; push_cast; ring) (by omega) hrA
  -- d input for E_{t+1}
  have hd_ok : cv place env (if 4 ≤ t then aPlain self (t - 3) else zeroCell self) +
      ((if 4 ≤ t then 0 else a0 (3 - t) : ℕ) : F) = (Afn m t : F) := by
    by_cases h4 : 4 ≤ t
    · simp only [h4, ↓reduceIte, Nat.cast_zero, add_zero]
      have := (hA3 h4).1.1
      rw [show t - 3 + 3 = t by omega] at this
      exact this
    · simp only [h4, ↓reduceIte, hzero, zero_add]
      have ha : Afn m t = a0 (3 - t) := by
        obtain ⟨-, a1, a2, a3⟩ := Afn_init m
        rcases (by omega : t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl
        · exact a1
        · exact a2
        · exact a3
      rw [ha]
  -- E_{t+1} at rnd t + 20 = eRow (t + 1)
  have hEu := ecore loaded HeUnit (n := T1raw m t + Afn m t) (e := Efn m (t + 4))
    (by dsimp only; rw [hT1raw, add_assoc, hd_ok]; push_cast; ring) (by omega) hrE
  have hAs' : cv place env (aSp self t) = (spread (Afn m (t + 3)) : F) := hAt.1.2.1
  refine ⟨?_, ?_, ?_⟩
  · show ECellsAt place env self (eRow (t + 1)) (Efn m (t + 1 + 3))
    rw [eRow_succ t ht1 ht63]; exact hEu
  · show ACellsAt place env self (aRow (t + 1)) (Afn m (t + 1 + 3))
    rw [aRow_succ t ht1 ht63]; exact hAu
  · intro _
    show cv place env (cell self cZ (aRow (t + 1) + 4)) = _
    rw [aRow_succ t ht1 ht63, hApair (aSp self t) rfl, hAs']
    push_cast
    ring

end Round

/-! ## Induction over rounds `0 .. 62` -/

section Induction
variable (place : RegionIndex → ℕ) (env : Environment F) (self : RegionIndex)
  (m : Midnight.SHA256.Spec.Message)

/-- After round `n` (`n ≤ 62`): E and A cells of `1 .. n + 1` and W cells of non-constant
indices `s ≤ n` (`s ≤ 61`) hold the honest values. -/
def Good (n : ℕ) : Prop :=
  (∀ s, 1 ≤ s → s ≤ n + 1 → EF place env self m s ∧ AF place env self m s) ∧
  (∀ s, s ≤ n → s ≤ 61 → constW s = false → WF place env self m s)

variable {place env self m}

theorem good_zero {first : RegionIndex} (loaded : TablesLoaded env)
    (hzero : cv place env (zeroCell self) = 0)
    (hm : ∀ i (hi : i < 24), m[i] = (cv place env (byteCell first i)).val)
    (hW0 : Wfn m 0 < 2 ^ 32)
    (Hb : Holds place self env (bytesInOps self w0Row (byteCell first 0) (byteCell first 1)
      (byteCell first 2) (byteCell first 3)))
    (He : Holds place self env (eUnitOps self e1Row none (zeroCell self) (m32 (iv 3 + t1Const))))
    (Ha : Holds place self env (aUnitOps self a1Row (some (wPlain self 0))
      (m32 (t1Const + t2Const)) none)) :
    Good place env self m 0 := by
  have hz4 : cv place env (wPlain self 0) = (Wfn m 0 : F) :=
    bytes_word (t := 0) (r := w0Row) (by omega) loaded hm Hb
  obtain ⟨r1, r2⟩ := round0_folded (Wfn m) (Afn m) (Efn m) (honest_isTrace m 1)
  have hm1 : m32 (iv 3 + t1Const) < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hm2 : m32 (t1Const + t2Const) < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hE := ecore loaded He (n := m32 (iv 3 + t1Const) + Wfn m 0) (e := Efn m 4)
    (by
      show cv place env (wPlain self 0) + cv place env (zeroCell self) + _ = _
      rw [hz4, hzero]; push_cast; ring) (by omega) r1
  have hA := (acore loaded hzero Ha (n := m32 (t1Const + t2Const) + Wfn m 0) (a := Afn m 4)
    (by dsimp only; rw [hz4]; push_cast; ring) (by omega) r2).1
  refine ⟨fun s h1 h2 => ?_, fun s h1 _ _ => ?_⟩
  · obtain rfl : s = 1 := by omega
    exact ⟨hE, hA, fun h => absurd h (by omega)⟩
  · obtain rfl : s = 0 := by omega
    exact ⟨hz4, fun h => absurd h (by omega)⟩

theorem good_succ {first : RegionIndex} {n : ℕ} (hn : n + 1 ≤ 62)
    (loaded : TablesLoaded env) (hzero : cv place env (zeroCell self) = 0)
    (hm : ∀ i (hi : i < 24), m[i] = (cv place env (byteCell first i)).val)
    (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32) (G : Good place env self m n)
    (Hw : Holds place self env (wordOps first self (n + 1)))
    (Hr : Holds place self env (roundOps self (n + 1))) : Good place env self m (n + 1) := by
  obtain ⟨GE, GW⟩ := G
  have hP : ∀ s, s ≤ n → s ≤ 61 → constW s = false → cv place env (wPlain self s) = (Wfn m s : F) :=
    fun s hs h61 hc => (GW s hs h61 hc).1
  have hWF : ∀ s, s ≤ n + 1 → s ≤ 61 → constW s = false → WF place env self m s := by
    intro s hs h61 hc
    rcases Nat.lt_or_ge s (n + 1) with h | h
    · exact GW s (by omega) h61 hc
    · obtain rfl : s = n + 1 := by omega
      have hW : WCellsAt place env self (wRow (n + 1)) (Wfn m (n + 1)) := by
        by_cases h5 : n + 1 ≤ 5
        · exact word_bytes (by omega) h5 loaded hm (hWlt _ (by omega)) Hw
        · have h16 : 16 ≤ n + 1 := by simp [constW] at hc; omega
          refine word_sched h16 h61 loaded hzero hWlt Hw (fun h1 => ?_) (fun h0 => ?_)
            (waddOK (by omega) hzero (hP _ (by omega) (by omega)))
            (waddOK (by omega) hzero (hP _ (by omega) (by omega)))
          · have : 18 ≤ n + 1 := by simp [s1Const] at h1; omega
            exact (GW (n + 1 - 2) (by omega) (by omega) (by simp [constW]; omega)).2 (by omega)
          · have : n + 1 < 21 ∨ 30 < n + 1 := by simp [s0Const] at h0; omega
            exact (GW (n + 1 - 15) (by omega) (by omega) (by simp [constW]; omega)).2 (by omega)
      have hwp : wPlain self (n + 1) = cell self cZ (wRow (n + 1)) :=
        wPlain_eq_wRow (by omega) h61 (by simp [constW] at hc; omega)
      exact ⟨by rw [hwp]; exact hW.1, fun _ => hW⟩
  have hW_round : cv place env (wPlain self (n + 1)) +
      ((if constW (n + 1) then wConst (n + 1) else 0 : ℕ) : F) = (Wraw m (n + 1) : F) := by
    by_cases h61 : n + 1 ≤ 61
    · have hok := waddOK (s := n + 1) h61 hzero (fun hc => (hWF (n + 1) le_rfl h61 hc).1)
      unfold Wraw
      rw [ite_eq_left h61]
      exact hok
    · have h62 : n + 1 = 62 := by omega
      have hcw : constW (n + 1) = false := by simp [constW]; omega
      have hwp : wPlain self (n + 1) = cell self cZ (rnd (n + 1)) := by
        unfold wPlain; simp [show ¬ n + 1 ≤ 5 by omega,
          show ¬ n + 1 ≤ 15 by omega, h61]
      have hun := word_unred (by omega) (by omega) loaded hzero hWlt Hw
        ((GW (n + 1 - 2) (by omega) (by omega) (by simp [constW]; omega)).2 (by omega))
        ((GW (n + 1 - 15) (by omega) (by omega) (by simp [constW]; omega)).2 (by omega))
        (waddOK (by omega) hzero (hP _ (by omega) (by omega)))
        (waddOK (by omega) hzero (hP _ (by omega) (by omega)))
      unfold Wraw
      simp only [hcw, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero, h61, hwp]
      exact hun
  have hR := round_step (t := n + 1) (by omega) (by omega) loaded hzero hWlt Hr
    (GE (n + 1) (by omega) le_rfl).1
    (fun _ => (GE (n + 1 - 1) (by omega) (by omega)).1)
    (fun _ => (GE (n + 1 - 2) (by omega) (by omega)).1)
    (fun _ => (GE (n + 1 - 3) (by omega) (by omega)).1)
    (GE (n + 1) (by omega) le_rfl).2
    (fun _ => (GE (n + 1 - 2) (by omega) (by omega)).2)
    (fun _ => (GE (n + 1 - 3) (by omega) (by omega)).2)
    hW_round
  refine ⟨fun s h1 h2 => ?_, hWF⟩
  rcases Nat.lt_or_ge s (n + 2) with h | h
  · exact GE s h1 (by omega)
  · obtain rfl : s = n + 2 := by omega
    exact hR

end Induction

/-! ## Digest bytes -/

section Digest
variable {place : RegionIndex → ℕ} {env : Environment F} {self : RegionIndex}
  {m : Midnight.SHA256.Spec.Message}

theorem digest_byte_std {j : ℕ} (hj : j < 32) (hw4 : j / 4 ≠ 4)
    {src : Cell} {v : ℕ}
    (loaded : TablesLoaded env) (hzero : cv place env (zeroCell self) = 0)
    (H : Holds place self env (bytesOutOps self (digRow (j / 4)) src (iv (j / 4))))
    (hsrc : cv place env src = (v : F)) (hv : v < 2 ^ 64)
    (hmod : (iv (j / 4) + finalWord (Afn m) (Efn m) (j / 4)) % 2 ^ 32 =
      (v + iv (j / 4)) % 2 ^ 32) :
    Midnight.SHA256.Spec.wordByte ((iv (j / 4) + finalWord (Afn m) (Efn m) (j / 4)) % 2 ^ 32)
        ⟨j % 4, by omega⟩ =
      (cv place env (digestCell self j)).val := by
  obtain ⟨x0, x1, x2, x3, ic, h0, h1, h2, h3, hic, heq, e0, e1, e2, e3⟩ :=
    bytesOut_sound loaded hzero H
  rw [hsrc] at heq
  have hsum := (invCarry_sound hv (bytes_lt h0 h1 h2 h3) (iv_lt (j / 4) (by omega)) hic heq).1
  obtain ⟨w0, w1, w2, w3⟩ := wordByte_of_bytes h0 h1 h2 h3 hsum
  rw [hmod, wordByte_mod]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h
  · have hd : digestCell self j = cell self cX (digRow (j / 4)) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 0 from Fin.ext h, w0, hd, e0, F_val_natCast (by omega)]
  · have hd : digestCell self j = cell self cZ (digRow (j / 4)) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 1 from Fin.ext h, w1, hd, e1, F_val_natCast (by omega)]
  · have hd : digestCell self j = cell self cX (digRow (j / 4) + 1) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 2 from Fin.ext h, w2, hd, e2, F_val_natCast (by omega)]
  · have hd : digestCell self j = cell self cZ (digRow (j / 4) + 1) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 3 from Fin.ext h, w3, hd, e3, F_val_natCast (by omega)]

theorem digest_byte_4 {j : ℕ} (_hj : j < 32) (hw4 : j / 4 = 4)
    (loaded : TablesLoaded env) (hWlt : ∀ s, s < 64 → Wfn m s < 2 ^ 32)
    (H : Holds place self env (bytesOut4Ops self (digRow 4) (aPlain self 60)
      (cell self cZ (rnd 63 + 9)) (iv 4)))
    (ha60 : cv place env (aPlain self 60) = (Afn m 63 : F))
    (ht1 : cv place env (cell self cZ (rnd 63 + 9)) = (T1raw m 63 : F)) :
    Midnight.SHA256.Spec.wordByte ((iv (j / 4) + finalWord (Afn m) (Efn m) (j / 4)) % 2 ^ 32)
        ⟨j % 4, by omega⟩ =
      (cv place env (digestCell self j)).val := by
  obtain ⟨x0, x1, x2, x3, c, h0, h1, h2, h3, hc, heq, e0, e1, e2, e3⟩ := bytesOut4_sound loaded H
  have ha60_lt := Afn_lt m 63
  have ht1_lt := T1raw_lt m (t := 63) (by omega) hWlt
  have hiv4 := iv_lt 4 (by omega)
  have hsum : Afn m 63 + T1raw m 63 + iv 4 =
      2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 + 2 ^ 32 * c := by
    apply cast_inj (by omega) (by omega)
    rw [ha60, ht1] at heq
    push_cast at heq ⊢
    linear_combination heq
  obtain ⟨w0, w1, w2, w3⟩ := wordByte_of_bytes h0 h1 h2 h3 hsum
  have hmod : (iv (j / 4) + finalWord (Afn m) (Efn m) (j / 4)) % 2 ^ 32 =
      (Afn m 63 + T1raw m 63 + iv 4) % 2 ^ 32 := by
    rw [hw4]
    have hf4 : finalWord (Afn m) (Efn m) 4 = Efn m 67 := by unfold finalWord; simp
    have rE := (roundStep m 63).2
    have hT1mod := T1raw_mod m (t := 63) (by omega) hWlt
    rw [hf4, rE]
    omega
  rw [hmod, wordByte_mod]
  rcases (by omega : j % 4 = 0 ∨ j % 4 = 1 ∨ j % 4 = 2 ∨ j % 4 = 3) with h | h | h | h
  · have hd : digestCell self j = cell self cX (digRow 4 + 2) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 0 from Fin.ext h, w0, hd, e0, F_val_natCast (by omega)]
  · have hd : digestCell self j = cell self cZ (digRow 4 + 2) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 1 from Fin.ext h, w1, hd, e1, F_val_natCast (by omega)]
  · have hd : digestCell self j = cell self cX (digRow 4 + 2 + 1) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 2 from Fin.ext h, w2, hd, e2, F_val_natCast (by omega)]
  · have hd : digestCell self j = cell self cZ (digRow 4 + 2 + 1) := by
      unfold digestCell; simp [hw4, h]
    rw [show (⟨j % 4, by omega⟩ : Fin 4) = 3 from Fin.ext h, w3, hd, e3, F_val_natCast (by omega)]

end Digest

/-! ## Main theorem -/

open Challenge.Instances.MidnightSHA256Pareto in
/-- Soundness of the main region: if every operation of `mainOps` holds and the lookup table is
loaded, the extracted message is bytes and the 32 digest cells hold its SHA-256 digest. -/
theorem main_sound (first : RegionIndex) (env : Placed Environment F)
    (constraints : ∀ op ∈ II2.mainOps first (first + 24),
      op.Constraints env.place (first + 24) env.env)
    (loaded : II2.Lookup.TablesLoaded env.env) :
    SHA256.Spec.Bytes (Interface.extract () first env) ∧
      ∀ (j : ℕ) (hj : j < 32), (SHA256.Spec.digest (Interface.extract () first env))[j] =
        (AssignedCell.eval env.place env.env (II2.digestCell (first + 24) j)).val := by
  obtain ⟨Hpre, HR, Hd⟩ := (mainOps_forall _ first (first + 24)).mp constraints
  obtain ⟨Hz, Hb0, He1, Ha1⟩ := (prefixOps_forall _ first (first + 24)).mp Hpre
  have hzero : cv env.place env.env (zeroCell (first + 24)) = 0 := zeroUnit_sound Hz
  set m := Interface.extract () first env with hm_def
  have hm : ∀ i (hi : i < 24), m[i] = (cv env.place env.env (byteCell first i)).val :=
    fun i hi => extract_getElem_advice () first env i hi
  -- 1. All 24 extracted message cells are bytes (< 256)
  have hbyte : ∀ i, i < 24 →
      ∃ x : ℕ, x < 256 ∧ cv env.place env.env (byteCell first i) = (x : F) := by
    intro i hi
    obtain ⟨q, k, hk, rfl⟩ : ∃ q k, k < 4 ∧ i = 4 * q + k :=
      ⟨i / 4, i % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 4).symm⟩
    rcases Nat.eq_zero_or_pos q with hq | hq
    · subst hq
      exact bytes_of_unit (t := 0) loaded Hb0 k hk
    · obtain ⟨Hw, -⟩ := HR q hq (by omega)
      obtain ⟨Hb, -⟩ := (wordOps_forall_small _ first (first + 24) q (by omega)).mp Hw
      exact bytes_of_unit loaded Hb k hk
  have hB : SHA256.Spec.Bytes m := by
    intro ⟨i, hi⟩
    obtain ⟨x, hx, ex⟩ := hbyte i hi
    show m[i] < 256
    rw [hm i hi, ex, F_val_natCast (by omega)]
    exact hx
  have hWlt : ∀ t, t < 64 → Wfn m t < 2 ^ 32 := schedule_lt m hB (Wfn m) (Wfn_isSchedule m)
  -- 2. Induction through rounds 0..62
  have G : ∀ n, n ≤ 62 → Good env.place env.env (first + 24) m n := by
    intro n
    induction n with
    | zero => intro _; exact good_zero loaded hzero hm (hWlt 0 (by omega)) Hb0 He1 Ha1
    | succ n ih =>
      intro hn
      obtain ⟨Hw, Hrd⟩ := HR (n + 1) (by omega) (by omega)
      exact good_succ hn loaded hzero hm hWlt (ih (by omega)) Hw Hrd
  obtain ⟨GE, GW⟩ := G 62 le_rfl
  -- 3. Round 63 (unreduced W[63], c1..c5 feeding directly into H[0] and H[4])
  obtain ⟨Hw63, Hr63⟩ := HR 63 (by omega) le_rfl
  have hP62 : ∀ s, s ≤ 61 → constW s = false →
      cv env.place env.env (wPlain (first + 24) s) = (Wfn m s : F) :=
    fun s h61 hc => (GW s (by omega) h61 hc).1
  have hW63_unred : cv env.place env.env (cell (first + 24) cZ (rnd 63)) = (Wunred m 63 : F) :=
    word_unred (t := 63) (by omega) le_rfl loaded hzero hWlt Hw63
      ((GW 61 (by omega) (by omega) (by decide)).2 (by omega))
      ((GW 48 (by omega) (by omega) (by decide)).2 (by omega))
      (waddOK (by omega) hzero (hP62 _ (by omega)))
      (waddOK (by omega) hzero (hP62 _ (by omega)))
  have hW63_in : cv env.place env.env (wPlain (first + 24) 63) +
      ((if constW 63 then wConst 63 else 0 : ℕ) : F) = (Wraw m 63 : F) := by
    have hwp : wPlain (first + 24) 63 = cell (first + 24) cZ (rnd 63) := rfl
    have hcw : constW 63 = false := by decide
    unfold Wraw
    simp only [hwp, hcw, Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, add_zero,
      show ¬ (63 : ℕ) ≤ 61 by omega]
    exact hW63_unred
  obtain ⟨hT1_63, hT12_63⟩ := round_c1_c5 (t := 63) (by omega) le_rfl loaded hzero Hr63
    (GE 63 (by omega) le_rfl).1
    (fun _ => (GE 62 (by omega) (by omega)).1)
    (fun _ => (GE 61 (by omega) (by omega)).1)
    (fun _ => (GE 60 (by omega) (by omega)).1)
    (GE 63 (by omega) le_rfl).2
    (fun _ => (GE 61 (by omega) (by omega)).2)
    hW63_in
  rw [← base_64_eq_rnd63] at hT12_63
  -- 4. Digest bytes
  refine ⟨hB, fun j hj => ?_⟩
  rw [digest_getElem m (Wfn m) (Afn m) (Efn m) (Wfn_isSchedule m) (honest_isTrace m 64) j hj]
  have hi : j / 4 < 8 := by omega
  have Hdi : Holds env.place (first + 24) env.env (digestOps (first + 24) (j / 4)) := Hd (j / 4) hi
  have hT1lt := T1raw_lt m (t := 63) (by omega) hWlt
  have hT2lt := T2_lt m 63
  have hT1mod := T1raw_mod m (t := 63) (by omega) hWlt
  obtain ⟨rA63, -⟩ := roundStep m 63
  rcases (by omega : j / 4 = 0 ∨ j / 4 = 1 ∨ j / 4 = 2 ∨ j / 4 = 3 ∨
      j / 4 = 4 ∨ j / 4 = 5 ∨ j / 4 = 6 ∨ j / 4 = 7) with
    hw | hw | hw | hw | hw | hw | hw | hw
  · -- word 0: H[0] = (base 64 + iv 0) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOutOps (first + 24) (digRow (j / 4)) (cell (first + 24) cZ (base 64)) (iv (j / 4))) := by
      simpa [hw, digestOps] using Hdi
    refine digest_byte_std hj (by omega) loaded hzero Hdi' hT12_63 (by omega) ?_
    rw [hw]
    have hf0 : finalWord (Afn m) (Efn m) 0 = Afn m 67 := by unfold finalWord; simp
    rw [hf0, rA63]
    omega
  · -- word 1: H[1] = (aPlain 63 + iv 1) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOutOps (first + 24) (digRow (j / 4)) (aPlain (first + 24) 63) (iv (j / 4))) := by
      simpa [hw, digestOps] using Hdi
    refine digest_byte_std hj (by omega) loaded hzero Hdi' (v := Afn m 66)
      (GE 63 (by omega) (by omega)).2.1.1 (by have := Afn_lt m 66; omega) ?_
    rw [hw]; unfold finalWord; simp; omega
  · -- word 2: H[2] = (aPlain 62 + iv 2) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOutOps (first + 24) (digRow (j / 4)) (aPlain (first + 24) 62) (iv (j / 4))) := by
      simpa [hw, digestOps] using Hdi
    refine digest_byte_std hj (by omega) loaded hzero Hdi' (v := Afn m 65)
      (GE 62 (by omega) (by omega)).2.1.1 (by have := Afn_lt m 65; omega) ?_
    rw [hw]; unfold finalWord; simp; omega
  · -- word 3: H[3] = (aPlain 61 + iv 3) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOutOps (first + 24) (digRow (j / 4)) (aPlain (first + 24) 61) (iv (j / 4))) := by
      simpa [hw, digestOps] using Hdi
    refine digest_byte_std hj (by omega) loaded hzero Hdi' (v := Afn m 64)
      (GE 61 (by omega) (by omega)).2.1.1 (by have := Afn_lt m 64; omega) ?_
    rw [hw]; unfold finalWord; simp; omega
  · -- word 4: H[4] = (aPlain 60 + Z(rnd 63 + 9) + iv 4) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOut4Ops (first + 24) (digRow 4) (aPlain (first + 24) 60)
          (cell (first + 24) cZ (rnd 63 + 9)) (iv 4)) := by
      simpa [hw, digestOps] using Hdi
    exact digest_byte_4 hj hw loaded hWlt Hdi' (GE 60 (by omega) (by omega)).2.1.1 hT1_63
  · -- word 5: H[5] = (ePlain 63 + iv 5) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOutOps (first + 24) (digRow (j / 4)) (ePlain (first + 24) 63) (iv (j / 4))) := by
      simpa [hw, digestOps] using Hdi
    refine digest_byte_std hj (by omega) loaded hzero Hdi' (v := Efn m 66)
      (GE 63 (by omega) (by omega)).1.1 (by have := Efn_lt m 66; omega) ?_
    rw [hw]; unfold finalWord; simp; omega
  · -- word 6: H[6] = (ePlain 62 + iv 6) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOutOps (first + 24) (digRow (j / 4)) (ePlain (first + 24) 62) (iv (j / 4))) := by
      simpa [hw, digestOps] using Hdi
    refine digest_byte_std hj (by omega) loaded hzero Hdi' (v := Efn m 65)
      (GE 62 (by omega) (by omega)).1.1 (by have := Efn_lt m 65; omega) ?_
    rw [hw]; unfold finalWord; simp; omega
  · -- word 7: H[7] = (ePlain 61 + iv 7) mod 2^32
    have Hdi' : Holds env.place (first + 24) env.env
        (bytesOutOps (first + 24) (digRow (j / 4)) (ePlain (first + 24) 61) (iv (j / 4))) := by
      simpa [hw, digestOps] using Hdi
    refine digest_byte_std hj (by omega) loaded hzero Hdi' (v := Efn m 64)
      (GE 61 (by omega) (by omega)).1.1 (by have := Efn_lt m 64; omega) ?_
    rw [hw]; unfold finalWord; simp; omega

end II2.MainSound
