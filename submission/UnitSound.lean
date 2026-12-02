import Solution.MidnightSHA256Pareto.Synth
import Solution.MidnightSHA256Pareto.GateEquations
import Solution.MidnightSHA256Pareto.LookupSemantics
import Solution.MidnightSHA256Pareto.SpreadMath

/-! # Per-unit soundness of the II2-9fix-3D SHA-256 circuit -/

namespace II2.Sound
open Halo2 Midnight Midnight.Keygen
open Midnight.SHA256 (spread)
open II2 II2.Lookup II2.Gates II2.Math

/-- Every operation of `ops` holds. -/
def Holds (place : RegionIndex → ℕ) (self : RegionIndex) (env : Environment F)
    (ops : List (RegionOperation F)) : Prop :=
  ∀ op ∈ ops, op.Constraints place self env

/-- The value of a cell. -/
abbrev cv (place : RegionIndex → ℕ) (env : Environment F) (c : AssignedCell F) : F :=
  AssignedCell.eval place env c

section Basic
variable {place : RegionIndex → ℕ} {self : RegionIndex} {env : Environment F}

theorem holds_nil : Holds place self env [] := by simp [Holds]

theorem holds_append {a b : List (RegionOperation F)} :
    Holds place self env (a ++ b) ↔ Holds place self env a ∧ Holds place self env b := by
  simp only [Holds, List.mem_append]
  constructor
  · intro h; exact ⟨fun op hop => h op (.inl hop), fun op hop => h op (.inr hop)⟩
  · rintro ⟨h1, h2⟩ op (hop | hop)
    · exact h1 op hop
    · exact h2 op hop

theorem holds_cons {o : RegionOperation F} {a : List (RegionOperation F)} :
    Holds place self env (o :: a) ↔ o.Constraints place self env ∧ Holds place self env a := by
  simp only [Holds, List.mem_cons, forall_eq_or_imp]

theorem holds_flatMap {α : Type} {l : List α} {f : α → List (RegionOperation F)} :
    Holds place self env (l.flatMap f) ↔ ∀ x ∈ l, Holds place self env (f x) := by
  simp only [Holds, List.mem_flatMap]
  constructor
  · intro h x hx op hop; exact h op ⟨x, hx, hop⟩
  · rintro h op ⟨x, hx, hop⟩; exact h x hx op hop

theorem cv_cell (col : Column .advice) (row : ℕ) :
    cv place env (cell self col row) = env.advice col ((place self + row : ℕ) : ℤ) := rfl

theorem row_add_one (row : ℕ) :
    ((place self + (row + 1) : ℕ) : ℤ) = ((place self + row : ℕ) : ℤ) + 1 := by
  omega

theorem rv_x0 (row : ℕ) :
    (rowValsOf env (place self + row)).x0 = cv place env (cell self cX row) := rfl

theorem rv_x1 (row : ℕ) :
    (rowValsOf env (place self + row)).x1 = cv place env (cell self cX (row + 1)) := by
  simp only [rowValsOf, cv_cell, cX, row_add_one]

theorem rv_y0 (row : ℕ) :
    (rowValsOf env (place self + row)).y0 = cv place env (cell self cY row) := rfl

theorem rv_y1 (row : ℕ) :
    (rowValsOf env (place self + row)).y1 = cv place env (cell self cY (row + 1)) := by
  simp only [rowValsOf, cv_cell, cY, row_add_one]

theorem rv_z0 (row : ℕ) :
    (rowValsOf env (place self + row)).z0 = cv place env (cell self cZ row) := rfl

theorem rv_z1 (row : ℕ) :
    (rowValsOf env (place self + row)).z1 = cv place env (cell self cZ (row + 1)) := by
  simp only [rowValsOf, cv_cell, cZ, row_add_one]

theorem rv_p0 (row : ℕ) :
    (rowValsOf env (place self + row)).p0 = cv place env (cell self cP0 row) := rfl

theorem rv_s0 (row : ℕ) :
    (rowValsOf env (place self + row)).s0 = cv place env (cell self cS0 row) := rfl

theorem rv_p1 (row : ℕ) :
    (rowValsOf env (place self + row)).p1 = cv place env (cell self cP1 row) := rfl

theorem rv_s1 (row : ℕ) :
    (rowValsOf env (place self + row)).s1 = cv place env (cell self cS1 row) := rfl

/-! ## 1. Copies, `rowOps`, and `activation 1` -/

theorem copy_sound {src : AssignedCell F} {col : Column .advice} {row : ℕ}
    (h : Holds place self env (copyOps self src col row)) :
    cv place env (cell self col row) = cv place env src :=
  h _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))

theorem activation1_sound {row : ℕ} (h : Holds place self env (activation 1 row)) :
    R2Holds (rowValsOf env (place self + row)) := by
  rw [activation1_eq, holds_cons] at h
  exact (gR2_constraints_iff place self env row).mp h.1

theorem rowOps_sound {row : ℕ} {tg m1 m2 : ℤ} {kf : F} {v0 v1 : U}
    {w0 w1 : ℕ} (hrt : (tg, w0, w1) ∈ rowTypes) (loaded : TablesLoaded env)
    (h : Holds place self env (rowOps self row tg m1 m2 kf v0 v1)) :
    let rv := rowValsOf env (place self + row)
    rv.t = (tg : F) ∧ rv.m1 = (m1 : F) ∧ rv.m2 = (m2 : F) ∧ rv.kf = kf ∧
    LinHolds rv ∧
    (∃ x0 : ℕ, x0 < 2 ^ w0 ∧ rv.p0 = (x0 : F) ∧ rv.s0 = (spread x0 : F)) ∧
    (∃ x1 : ℕ, x1 < 2 ^ w1 ∧ rv.p1 = (x1 : F) ∧ rv.s1 = (spread x1 : F)) := by
  unfold rowOps at h
  rw [activation0_eq] at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨-, -, -, -, ht, hm1, hm2, hkf⟩, hlin, hl0, hl1⟩ := h
  have ht' : env.fixed ⟨0⟩ ((place self + row : ℕ) : ℤ) = (tg : F) := ht
  have hm1' : env.fixed ⟨1⟩ ((place self + row : ℕ) : ℤ) = (m1 : F) := hm1
  have hm2' : env.fixed ⟨2⟩ ((place self + row : ℕ) : ℤ) = (m2 : F) := hm2
  have hkf' : env.fixed ⟨3⟩ ((place self + row : ℕ) : ℤ) = kf := hkf
  have hL : LinHolds (rowValsOf env (place self + row)) :=
    (gLin_constraints_iff place self env row).mp hlin
  obtain ⟨h0, h1⟩ := lookups_sound hrt loaded ht' hl0 hl1
  exact ⟨ht', hm1', hm2', hkf', hL, h0, h1⟩

/-- Version of `rowOps_sound` when lookup values are not needed (e.g. `A-3`). -/
theorem rowOps_lin {row : ℕ} {tg m1 m2 : ℤ} {kf : F} {v0 v1 : U}
    (h : Holds place self env (rowOps self row tg m1 m2 kf v0 v1)) :
    let rv := rowValsOf env (place self + row)
    rv.t = (tg : F) ∧ rv.m1 = (m1 : F) ∧ rv.m2 = (m2 : F) ∧ rv.kf = kf ∧ LinHolds rv := by
  unfold rowOps at h
  rw [activation0_eq] at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨-, -, -, -, ht, hm1, hm2, hkf⟩, hlin, -, -⟩ := h
  exact ⟨ht, hm1, hm2, hkf, (gLin_constraints_iff place self env row).mp hlin⟩

private theorem div_three_zero {x : F} (h : 3 * x = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_left F_three_ne_zero

private theorem sp2_3F_eq {n : ℕ} (hn : n < 4) :
    Gates.sp2_3F (n : F) = 3 * (spread n : F) := sp2_3_eq hn

private theorem sp2_3_2F_eq {n : ℕ} (hn : n < 4) :
    Gates.sp2_3_2F (n : F) = 6 * (spread n : F) := sp2_3_2_eq hn

private theorem sp2_3_16F_eq {n : ℕ} (hn : n < 4) :
    Gates.sp2_3_16F (n : F) = 48 * (spread n : F) := sp2_3_16_eq hn

private theorem cubLoHiF_gates_eq_math (cLo cHi y : F) :
    Gates.cubLoHiF cLo cHi y = Math.cubLoHiF cLo cHi y := rfl

private theorem cubLoHiF_eq_gates (cLo cHi : F) {n : ℕ} (hn : n < 4) :
    Gates.cubLoHiF cLo cHi (n : F) = cLo * ((n % 2 : ℕ) : F) + cHi * ((n / 2 : ℕ) : F) :=
  Math.cubLoHiF_eq cLo cHi hn

/-! ## 2. Zero unit -/

theorem zeroUnit_sound (h : Holds place self env (zeroUnitOps self)) :
    cv place env (zeroCell self) = 0 := by
  unfold zeroUnitOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨-, hx0⟩, hx1⟩, hr0⟩ := h
  have cx0 := copy_sound hx0
  have cx1 := copy_sound hx1
  obtain ⟨ht, hm1, hm2, -, hlin⟩ := rowOps_lin hr0
  have heq := (lin_iff_A3 (by simpa using ht) (by simpa using hm1) (by simpa using hm2)).mp hlin
  rw [rv_z1, rv_x0, rv_x1, cx0, cx1] at heq
  change cv place env (zeroCell self) - (cv place env (zeroCell self) + cv place env (zeroCell self)) = 0 at heq
  linear_combination -heq

/-! ## 3. Bytes in -/

theorem bytesIn_sound {r : ℕ} {b0 b1 b2 b3 : Cell} (loaded : TablesLoaded env)
    (h : Holds place self env (bytesInOps self r b0 b1 b2 b3)) :
    ∃ x0 x1 x2 x3 : ℕ, x0 < 256 ∧ x1 < 256 ∧ x2 < 256 ∧ x3 < 256 ∧
      cv place env b0 = (x0 : F) ∧ cv place env b1 = (x1 : F) ∧
      cv place env b2 = (x2 : F) ∧ cv place env b3 = (x3 : F) ∧
      cv place env (cell self cZ (r + 2)) =
        ((2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 : ℕ) : F) := by
  unfold bytesInOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hr0⟩, -⟩, hb2⟩, hb3⟩, hr1⟩, -⟩ := h
  have cb0 := copy_sound hb0
  have cb1 := copy_sound hb1
  have cb2 := copy_sound hb2
  have cb3 := copy_sound hb3
  have hrt8 : ((8 : ℤ), 8, 8) ∈ rowTypes := by decide
  obtain ⟨ht0, hm10, hm20, -, hlin0, ⟨x0, hx0, ep00, -⟩, ⟨x1, hx1, ep10, -⟩⟩ :=
    rowOps_sound hrt8 loaded hr0
  obtain ⟨ht1, hm11, hm21, -, hlin1, ⟨x2, hx2, ep01, -⟩, ⟨x3, hx3, ep11, -⟩⟩ :=
    rowOps_sound hrt8 loaded hr1
  obtain ⟨gx0, gz0, gy1⟩ :=
    (lin_iff_Bytes0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hlin0
  obtain ⟨gx1, gz1, gz2⟩ :=
    (lin_iff_Bytes1 (by simpa using ht1) (by simpa using hm11) (by simpa using hm21)).mp hlin1
  rw [rv_x0, cb0, ep00] at gx0
  rw [rv_z0, cb1, ep10] at gz0
  rw [rv_y1, ep00, ep10] at gy1
  rw [rv_x0, cb2, ep01] at gx1
  rw [rv_z0, cb3, ep11] at gz1
  rw [rv_z1, rv_y0, ep01, ep11] at gz2
  refine ⟨x0, x1, x2, x3, by simpa using hx0, by simpa using hx1, by simpa using hx2,
    by simpa using hx3, sub_eq_zero.mp gx0, sub_eq_zero.mp gz0, sub_eq_zero.mp gx1,
    sub_eq_zero.mp gz1, ?_⟩
  have hz2 : cv place env (cell self cZ (r + 2)) =
      p2 16 * (p2 8 * (x0 : F) + (x1 : F)) + p2 8 * (x2 : F) + (x3 : F) := by
    linear_combination gz2 + p2 16 * gy1
  rw [hz2]
  unfold p2
  push_cast
  ring

/-! ## 4. Bytes out (regular and word 4) -/

theorem bytesOut_sound {r : ℕ} {src : Cell} {ivVal : ℕ} (loaded : TablesLoaded env)
    (hzero : cv place env (zeroCell self) = 0)
    (h : Holds place self env (bytesOutOps self r src ivVal)) :
    ∃ x0 x1 x2 x3 invCarry : ℕ,
      x0 < 256 ∧ x1 < 256 ∧ x2 < 256 ∧ x3 < 256 ∧ invCarry < 16 ∧
      cv place env src =
        ((2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 : ℕ) : F) +
          (15 * p2 32 - (ivVal : F)) - p2 32 * (invCarry : F) ∧
      cv place env (cell self cX r) = (x0 : F) ∧
      cv place env (cell self cZ r) = (x1 : F) ∧
      cv place env (cell self cX (r + 1)) = (x2 : F) ∧
      cv place env (cell self cZ (r + 1)) = (x3 : F) := by
  unfold bytesOutOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hr0⟩, ⟨-, -, -⟩⟩, hr1⟩, -⟩, hzx⟩, hr2⟩, hsrc⟩ := h
  have czx := copy_sound hzx
  have csrc := copy_sound hsrc
  have hrt8 : ((8 : ℤ), 8, 8) ∈ rowTypes := by decide
  have hrt0 : ((0 : ℤ), 0, 4) ∈ rowTypes := by decide
  obtain ⟨ht0, hm10, hm20, -, hlin0, ⟨x0, hx0, ep00, -⟩, ⟨x1, hx1, ep10, -⟩⟩ :=
    rowOps_sound hrt8 loaded hr0
  obtain ⟨ht1, hm11, hm21, -, hlin1, ⟨x2, hx2, ep01, -⟩, ⟨x3, hx3, ep11, -⟩⟩ :=
    rowOps_sound hrt8 loaded hr1
  obtain ⟨ht2, hm12, hm22, hkf2, hlin2, -, ⟨ic, hic, ep12, -⟩⟩ :=
    rowOps_sound hrt0 loaded hr2
  obtain ⟨gx0, gz0, gy1⟩ :=
    (lin_iff_Bytes0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hlin0
  obtain ⟨gx1, gz1, gz2⟩ :=
    (lin_iff_Bytes1 (by simpa using ht1) (by simpa using hm11) (by simpa using hm21)).mp hlin1
  have gea :=
    (lin_iff_EA0 (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
  rw [rv_x0, ep00] at gx0
  rw [rv_z0, ep10] at gz0
  rw [rv_y1, ep00, ep10] at gy1
  rw [rv_x0, ep01] at gx1
  rw [rv_z0, ep11] at gz1
  rw [rv_z1, rv_y0, ep01, ep11] at gz2
  rw [rv_z1, rv_x0, rv_z0, csrc, czx, hzero, hkf2, ep12] at gea
  refine ⟨x0, x1, x2, x3, ic, by simpa using hx0, by simpa using hx1, by simpa using hx2,
    by simpa using hx3, by simpa using hic, ?_,
    sub_eq_zero.mp gx0, sub_eq_zero.mp gz0, sub_eq_zero.mp gx1, sub_eq_zero.mp gz1⟩
  have hword : cv place env (cell self cZ (r + 2)) =
      ((2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 : ℕ) : F) := by
    have hz2 : cv place env (cell self cZ (r + 2)) =
        p2 16 * (p2 8 * (x0 : F) + (x1 : F)) + p2 8 * (x2 : F) + (x3 : F) := by
      linear_combination gz2 + p2 16 * gy1
    rw [hz2]; unfold p2; push_cast; ring
  rw [hword] at gea
  linear_combination gea

theorem bytesOut4_sound {r : ℕ} {addCell srcCell : Cell} {ivVal : ℕ} (loaded : TablesLoaded env)
    (h : Holds place self env (bytesOut4Ops self r addCell srcCell ivVal)) :
    ∃ x0 x1 x2 x3 c : ℕ,
      x0 < 256 ∧ x1 < 256 ∧ x2 < 256 ∧ x3 < 256 ∧ c < 16 ∧
      cv place env addCell + cv place env srcCell + (ivVal : F) =
        ((2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 : ℕ) : F) + 2 ^ 32 * (c : F) ∧
      cv place env (cell self cX (r + 2)) = (x0 : F) ∧
      cv place env (cell self cZ (r + 2)) = (x1 : F) ∧
      cv place env (cell self cX (r + 3)) = (x2 : F) ∧
      cv place env (cell self cZ (r + 3)) = (x3 : F) := by
  unfold bytesOut4Ops at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hadd, hsrc⟩, hr0⟩, -⟩, hr2⟩, -⟩, hr3⟩, hcopy⟩ := h
  have cadd := copy_sound hadd
  have csrc := copy_sound hsrc
  have ceq := copy_sound hcopy
  have hrt0 : ((0 : ℤ), 0, 4) ∈ rowTypes := by decide
  have hrt8 : ((8 : ℤ), 8, 8) ∈ rowTypes := by decide
  obtain ⟨ht0, hm10, hm20, hkf0, hlin0, -, ⟨c, hc, ep10, -⟩⟩ :=
    rowOps_sound hrt0 loaded hr0
  obtain ⟨ht2, hm12, hm22, -, hlin2, ⟨x0, hx0, ep02, -⟩, ⟨x1, hx1, ep12, -⟩⟩ :=
    rowOps_sound hrt8 loaded hr2
  obtain ⟨ht3, hm13, hm23, -, hlin3, ⟨x2, hx2, ep03, -⟩, ⟨x3, hx3, ep13, -⟩⟩ :=
    rowOps_sound hrt8 loaded hr3
  have gea :=
    (lin_iff_EA0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hlin0
  obtain ⟨gx2, gz2, gy3⟩ :=
    (lin_iff_Bytes0 (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
  obtain ⟨gx3, gz3, gz4⟩ :=
    (lin_iff_Bytes1 (by simpa using ht3) (by simpa using hm13) (by simpa using hm23)).mp hlin3
  rw [rv_z1, rv_x0, rv_z0, cadd, csrc, hkf0, ep10] at gea
  rw [rv_x0, ep02] at gx2
  rw [rv_z0, ep12] at gz2
  rw [rv_y1, ep02, ep12] at gy3
  rw [rv_x0, ep03] at gx3
  rw [rv_z0, ep13] at gz3
  rw [rv_z1, rv_y0, ep03, ep13] at gz4
  refine ⟨x0, x1, x2, x3, c, by simpa using hx0, by simpa using hx1, by simpa using hx2,
    by simpa using hx3, by simpa using hc, ?_,
    sub_eq_zero.mp gx2, sub_eq_zero.mp gz2, sub_eq_zero.mp gx3, sub_eq_zero.mp gz3⟩
  have hword : cv place env (cell self cZ (r + 1)) =
      ((2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 : ℕ) : F) := by
    have hz4 : cv place env (cell self cZ (r + 4)) =
        p2 16 * (p2 8 * (x0 : F) + (x1 : F)) + p2 8 * (x2 : F) + (x3 : F) := by
      linear_combination gz4 + p2 16 * gy3
    rw [← ceq, hz4]; unfold p2; push_cast; ring
  rw [hword] at gea
  unfold p2 at gea
  linear_combination -gea

/-! ## 5. Xor normalisation (`xorNormOps`) -/

theorem xorNorm_sound {r : ℕ} {accIn : Option Cell} {add1 sIn : Cell} {kf : ℕ} {beforeW : Bool}
    (loaded : TablesLoaded env)
    (h : Holds place self env (xorNormOps self r accIn add1 sIn kf beforeW)) :
    ∃ u v : ℕ, u < 2 ^ 32 ∧ v < 2 ^ 32 ∧
      cv place env sIn = ((spread u + 2 * spread v : ℕ) : F) ∧
      (∀ c, accIn = some c → cv place env (cell self cZ r) = cv place env c) ∧
      (if beforeW then
        cv place env (cell self cZ (r + 3)) + 2 ^ 32 * cv place env (cell self cY (r + 3)) =
          cv place env (cell self cZ r) + cv place env add1 + (u : F) + (kf : F)
      else
        cv place env (cell self cZ (r + 3)) =
          cv place env (cell self cZ r) + cv place env add1 + (u : F) + (kf : F)) := by
  unfold xorNormOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hacc, hadd1⟩, hsIn⟩, ⟨-, -⟩⟩, hr0⟩, ha1⟩, ⟨-, -⟩⟩, hr1⟩, ⟨-, -⟩⟩, htail⟩ := h
  have cadd1 := copy_sound hadd1
  have csIn := copy_sound hsIn
  have haccEq : ∀ c, accIn = some c → cv place env (cell self cZ r) = cv place env c := by
    intro c hc; subst hc; exact copy_sound hacc
  have hrt10 : ((10 : ℤ), 10, 10) ∈ rowTypes := by decide
  -- Row r: Norm-0
  obtain ⟨ht0, hm10, hm20, hkf0, -, ⟨u2, hu2, ep00, es00⟩, ⟨v2, hv2, -, es10⟩⟩ :=
    rowOps_sound hrt10 loaded hr0
  have hr2 := activation1_sound ha1
  obtain ⟨grx0, gry0, gn0y, gn0z⟩ :=
    (r2_iff_Norm0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hr2
  obtain ⟨u3, hu3, eu3⟩ := (r2_eq_zero_iff _).mp grx0
  obtain ⟨v3, hv3, ev3⟩ := (r2_eq_zero_iff _).mp gry0
  rw [eu3, ev3, es00, es10, rv_y1] at gn0y
  have hspu3 : sp2_3F (u3 : F) = 3 * (spread u3 : F) := sp2_3_eq hu3
  have hspv3 : sp2_3_2F (v3 : F) = 6 * (spread v3 : F) := sp2_3_2_eq hv3
  rw [hspu3, hspv3] at gn0y
  have hy1 : cv place env (cell self cY (r + 1)) =
      (4 : F) ^ 10 * ((spread u3 : F) + 2 * (spread v3 : F)) +
        ((spread u2 : F) + 2 * (spread v2 : F)) := by
    have h3 : (3 : F) * (cv place env (cell self cY (r + 1)) -
        ((4 : F) ^ 10 * ((spread u3 : F) + 2 * (spread v3 : F)) +
          ((spread u2 : F) + 2 * (spread v2 : F)))) = 0 := by
      unfold p4 at gn0y; linear_combination gn0y
    linear_combination div_three_zero h3
  rw [eu3, ev3, ep00, hkf0, rv_z1, rv_z0] at gn0z
  have hz1 : cv place env (cell self cZ (r + 1)) =
      cv place env (cell self cZ r) + (2 : F) ^ 30 * (u3 : F) + (2 : F) ^ 20 * (u2 : F) := by
    unfold p2 at gn0z; linear_combination gn0z
  -- Row r+1: Norm-1 (Xor-1, m2 = 0, kf = 0)
  obtain ⟨ht1, hm11, hm21, hkf1, hlin1, ⟨u1, hu1, ep01, es01⟩, ⟨v1, hv1, -, es11⟩⟩ :=
    rowOps_sound hrt10 loaded hr1
  obtain ⟨gn1y, gn1z⟩ :=
    (lin_iff_Norm1 (by simpa using ht1) (by simpa using hm11) (Or.inl (by simpa using hm21))).mp hlin1
  rw [rv_y1, rv_y0, es01, es11, hm21] at gn1y
  have hy2 : cv place env (cell self cY (r + 2)) =
      (4 : F) ^ 10 * cv place env (cell self cY (r + 1)) +
        ((spread u1 : F) + 2 * (spread v1 : F)) := by
    unfold p4 at gn1y; simp only [Int.cast_zero, zero_mul, mul_zero, add_zero] at gn1y
    linear_combination gn1y
  rw [rv_z1, rv_z0, rv_x0, ep01, hkf1, cadd1] at gn1z
  have hz2 : cv place env (cell self cZ (r + 2)) =
      cv place env (cell self cZ (r + 1)) + (2 : F) ^ 10 * (u1 : F) + cv place env add1 := by
    unfold p2 at gn1z; linear_combination gn1z
  -- Row r+2: Xor-2 or Xor-2W
  cases beforeW
  · -- beforeW = false: Xor-2
    simp only [Bool.false_eq_true, ↓reduceIte, holds_append, holds_cons, holds_nil, and_true] at htail ⊢
    obtain ⟨hr2, -⟩ := htail
    obtain ⟨ht2, hm12, hm22, hkf2, hlin2, ⟨u0, hu0, ep02, es02⟩, ⟨v0, hv0, -, es12⟩⟩ :=
      rowOps_sound hrt10 loaded hr2
    obtain ⟨gx2y, gx2z⟩ :=
      (lin_iff_Xor2 (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
    rw [rv_y0, rv_x0, es02, es12, csIn] at gx2y
    rw [rv_z1, rv_z0, ep02, hkf2] at gx2z
    refine ⟨u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * u3,
      v0 + 2 ^ 10 * v1 + 2 ^ 20 * v2 + 2 ^ 30 * v3,
      chunks_lt hu0 hu1 hu2 hu3, chunks_lt hv0 hv1 hv2 hv3, ?_, haccEq, ?_⟩
    · have hhor := norm_horner_field hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      rw [← hhor]
      unfold p4 at gx2y
      linear_combination -gx2y + (4 : F) ^ 10 * hy2 + (4 : F) ^ 20 * hy1
    · push_cast
      linear_combination gx2z + hz2 + hz1
  · -- beforeW = true: Xor-2W
    simp only [↓reduceIte, holds_append, holds_cons, holds_nil, and_true] at htail ⊢
    obtain ⟨hr2, -, -⟩ := htail
    obtain ⟨ht2, hm12, hm22, hkf2, hlin2, ⟨u0, hu0, ep02, es02⟩, ⟨v0, hv0, -, es12⟩⟩ :=
      rowOps_sound hrt10 loaded hr2
    obtain ⟨gx2y, gx2z⟩ :=
      (lin_iff_Xor2W (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
    rw [rv_y0, rv_x0, es02, es12, csIn] at gx2y
    rw [rv_z1, rv_z0, rv_y1, ep02, hkf2] at gx2z
    refine ⟨u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * u3,
      v0 + 2 ^ 10 * v1 + 2 ^ 20 * v2 + 2 ^ 30 * v3,
      chunks_lt hu0 hu1 hu2 hu3, chunks_lt hv0 hv1 hv2 hv3, ?_, haccEq, ?_⟩
    · have hhor := norm_horner_field hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
      rw [← hhor]
      unfold p4 at gx2y
      linear_combination -gx2y + (4 : F) ^ 10 * hy2 + (4 : F) ^ 20 * hy1
    · unfold p2 at gx2z
      push_cast
      linear_combination gx2z + hz2 + hz1

/-! ## 6. Maj/Ch normalisation (`majNormOps`) -/

theorem majNorm_sound {r : ℕ} {s1 s2 : Cell} {kfExtra : ℕ} {neg1 : Bool}
    (loaded : TablesLoaded env)
    (h : Holds place self env (majNormOps self r s1 s2 kfExtra neg1)) :
    ∃ u v : ℕ, u < 2 ^ 32 ∧ v < 2 ^ 32 ∧
      (if neg1 then
        ((spreadMask : F) - cv place env s1) + cv place env s2 + (kfExtra : F) =
          ((spread u + 2 * spread v : ℕ) : F)
      else
        cv place env s1 + cv place env s2 + (kfExtra : F) =
          ((spread u + 2 * spread v : ℕ) : F)) ∧
      cv place env (cell self cZ (r + 3)) = cv place env (cell self cZ r) + (v : F) := by
  unfold majNormOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1, hs2⟩, ⟨-, -⟩⟩, hr0⟩, ha1⟩, ⟨-, -⟩⟩, hr1⟩, ⟨-, -⟩⟩, hr2⟩, -⟩ := h
  have cs1 := copy_sound hs1
  have cs2 := copy_sound hs2
  have hrt10 : ((10 : ℤ), 10, 10) ∈ rowTypes := by decide
  -- Row r: Norm-0 (kf = 1)
  obtain ⟨ht0, hm10, hm20, hkf0, -, ⟨u2, hu2, -, es00⟩, ⟨v2, hv2, ep10, es10⟩⟩ :=
    rowOps_sound hrt10 loaded hr0
  have hr2_0 := activation1_sound ha1
  obtain ⟨grx0, gry0, gn0y, gn0z⟩ :=
    (r2_iff_Norm0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hr2_0
  obtain ⟨u3, hu3, eu3⟩ := (r2_eq_zero_iff _).mp grx0
  obtain ⟨v3, hv3, ev3⟩ := (r2_eq_zero_iff _).mp gry0
  rw [eu3, ev3, es00, es10, rv_y1] at gn0y
  have hspu3 : sp2_3F (u3 : F) = 3 * (spread u3 : F) := sp2_3_eq hu3
  have hspv3 : sp2_3_2F (v3 : F) = 6 * (spread v3 : F) := sp2_3_2_eq hv3
  rw [hspu3, hspv3] at gn0y
  have hy1 : cv place env (cell self cY (r + 1)) =
      (4 : F) ^ 10 * ((spread u3 : F) + 2 * (spread v3 : F)) +
        ((spread u2 : F) + 2 * (spread v2 : F)) := by
    have h3 : (3 : F) * (cv place env (cell self cY (r + 1)) -
        ((4 : F) ^ 10 * ((spread u3 : F) + 2 * (spread v3 : F)) +
          ((spread u2 : F) + 2 * (spread v2 : F)))) = 0 := by
      unfold p4 at gn0y; linear_combination gn0y
    linear_combination div_three_zero h3
  rw [eu3, ev3, ep10, hkf0, rv_z1, rv_z0] at gn0z
  have hz1 : cv place env (cell self cZ (r + 1)) =
      cv place env (cell self cZ r) + (2 : F) ^ 30 * (v3 : F) + (2 : F) ^ 20 * (v2 : F) := by
    unfold p2 at gn0z; linear_combination gn0z
  -- Row r+1: Norm-1 (m2 = ±1, kf = 1)
  obtain ⟨ht1, hm11, hm21, hkf1, hlin1, ⟨u1, hu1, -, es01⟩, ⟨v1, hv1, ep11, es11⟩⟩ :=
    rowOps_sound hrt10 loaded hr1
  have hm2_cases : (rowValsOf env (place self + (r + 1))).m2 = 0 ∨
      (rowValsOf env (place self + (r + 1))).m2 = 1 ∨
      (rowValsOf env (place self + (r + 1))).m2 = -1 := by
    cases neg1 <;> simp at hm21 <;> [exact Or.inr (Or.inl hm21); exact Or.inr (Or.inr hm21)]
  obtain ⟨gn1y, gn1z⟩ :=
    (lin_iff_Norm1 (by simpa using ht1) (by simpa using hm11) hm2_cases).mp hlin1
  rw [rv_y1, rv_y0, rv_x0, es01, es11, cs1, hm21] at gn1y
  rw [rv_z1, rv_z0, ep11, hkf1] at gn1z
  have hz2 : cv place env (cell self cZ (r + 2)) =
      cv place env (cell self cZ (r + 1)) + (2 : F) ^ 10 * (v1 : F) := by
    unfold p2 at gn1z; linear_combination gn1z
  -- Row r+2: Maj-2
  obtain ⟨ht2, hm12, hm22, hkf2, hlin2, ⟨u0, hu0, -, es02⟩, ⟨v0, hv0, ep12, es12⟩⟩ :=
    rowOps_sound hrt10 loaded hr2
  obtain ⟨gm2y, gm2z⟩ :=
    (lin_iff_Maj2 (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
  rw [rv_y0, rv_x0, es02, es12, cs2, hkf2] at gm2y
  rw [rv_z1, rv_z0, ep12] at gm2z
  have hhor := norm_horner_field hu0 hu1 hu2 hu3 hv0 hv1 hv2 hv3
  have hinv := p4_mul_inv 10
  refine ⟨u0 + 2 ^ 10 * u1 + 2 ^ 20 * u2 + 2 ^ 30 * u3,
    v0 + 2 ^ 10 * v1 + 2 ^ 20 * v2 + 2 ^ 30 * v3,
    chunks_lt hu0 hu1 hu2 hu3, chunks_lt hv0 hv1 hv2 hv3, ?_, ?_⟩
  · cases neg1
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_one, one_mul] at gn1y gm2y ⊢
      rw [show r + 1 + 1 = r + 2 from rfl] at gn1y
      rw [← hhor]
      have hcomb : (4 : F) ^ 10 * ((4 : F) ^ 10 * cv place env (cell self cY (r + 1)) +
          ((spread u1 : F) + 2 * (spread v1 : F))) +
          ((spread u0 : F) + 2 * (spread v0 : F)) -
          cv place env s1 - cv place env s2 - (kfExtra : F) = 0 := by
        unfold p4 at gn1y gm2y hinv
        linear_combination gm2y - (4 : F) ^ 10 * gn1y + cv place env s1 * hinv
      linear_combination -hcomb + (4 : F) ^ 20 * hy1
    · simp only [↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at gn1y gm2y ⊢
      rw [Nat.cast_add] at gm2y
      rw [show r + 1 + 1 = r + 2 from rfl] at gn1y
      rw [← hhor]
      have hcomb : (4 : F) ^ 10 * ((4 : F) ^ 10 * cv place env (cell self cY (r + 1)) +
          ((spread u1 : F) + 2 * (spread v1 : F))) +
          ((spread u0 : F) + 2 * (spread v0 : F)) +
          cv place env s1 - cv place env s2 - ((spreadMask : F) + (kfExtra : F)) = 0 := by
        unfold p4 at gn1y gm2y hinv
        linear_combination gm2y - (4 : F) ^ 10 * gn1y - cv place env s1 * hinv
      linear_combination -hcomb + (4 : F) ^ 20 * hy1
  · push_cast
    linear_combination gm2z + hz2 + hz1

/-! ## 7. E unit (`eUnitOps`) -/

theorem eUnit_sound {r : ℕ} {zIn : Option Cell} {xIn : Cell} {kf : ℕ}
    (loaded : TablesLoaded env)
    (h : Holds place self env (eUnitOps self r zIn xIn kf)) :
    ∃ E c : ℕ, E < 2 ^ 32 ∧ c < 16 ∧
      (∀ zc, zIn = some zc → cv place env (cell self cZ r) = cv place env zc) ∧
      cv place env (cell self cZ r) + cv place env xIn + (kf : F) = (E : F) + 2 ^ 32 * (c : F) ∧
      cv place env (cell self cZ (r + 1)) = (E : F) ∧
      cv place env (cell self cX (r + 3)) = (spread E : F) ∧
      cv place env (cell self cZ (r + 3)) =
        ((spread (rotRight32 E 6) + spread (rotRight32 E 11) + spread (rotRight32 E 25) : ℕ) : F) := by
  unfold eUnitOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hzIn, hxIn⟩, hr0⟩, -, -, -⟩, hr1⟩, ha1⟩, -, -, -⟩, hr2⟩, -, -⟩ := h
  have cxIn := copy_sound hxIn
  have hzInEq : ∀ zc, zIn = some zc → cv place env (cell self cZ r) = cv place env zc := by
    intro zc hzc; subst hzc; exact copy_sound hzIn
  -- Row r: EA0
  obtain ⟨ht0, hm10, hm20, hkf0, hlin0, -, ⟨c, hc, ep10, -⟩⟩ :=
    rowOps_sound (by decide : ((0 : ℤ), 0, 4) ∈ rowTypes) loaded hr0
  have gea :=
    (lin_iff_EA0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hlin0
  rw [rv_z1, rv_x0, rv_z0, cxIn, hkf0, ep10] at gea
  -- Row r+1: E-1
  obtain ⟨ht1, hm11, hm21, -, -, ⟨e0, he0, ep01, es01⟩, ⟨e1, he1, ep11, es11⟩⟩ :=
    rowOps_sound (by decide : ((6 : ℤ), 6, 5) ∈ rowTypes) loaded hr1
  have hr2_1 := activation1_sound ha1
  obtain ⟨grx1, gry1, ge1x, ge1y, ge1z⟩ :=
    (r2_iff_E1 (by simpa using ht1) (by simpa using hm11) (by simpa using hm21)).mp hr2_1
  obtain ⟨e2a, he2a, ee2a⟩ := (r2_eq_zero_iff _).mp grx1
  obtain ⟨e2b, he2b, ee2b⟩ := (r2_eq_zero_iff _).mp gry1
  rw [rv_x1, rv_z0, ep01, ep11, ee2a, ee2b] at ge1x
  rw [rv_y1, es01, es11, ee2a, ee2b, sp2_3F_eq he2a, sp2_3_16F_eq he2b] at ge1y
  rw [rv_z1, es01, es11, ee2a, ee2b, sp2_3F_eq he2a, sp2_3_16F_eq he2b] at ge1z
  have hy2 : cv place env (cell self cY (r + 2)) =
      (spread e0 : F) + (4 : F) ^ 6 * (spread e1 : F) +
        (4 : F) ^ 21 * (spread e2a : F) + (4 : F) ^ 23 * (spread e2b : F) := by
    have h3 : (3 : F) * (cv place env (cell self cY (r + 2)) -
        ((spread e0 : F) + (4 : F) ^ 6 * (spread e1 : F) +
          (4 : F) ^ 21 * (spread e2a : F) + (4 : F) ^ 23 * (spread e2b : F))) = 0 := by
      unfold p4 at ge1y
      have h423 : (4 : F) ^ 23 = 16 * (4 : F) ^ 21 := by ring
      rw [h423]; linear_combination ge1y
    linear_combination div_three_zero h3
  have hz2 : cv place env (cell self cZ (r + 2)) =
      wE 0 * (spread e0 : F) + wE 6 * (spread e1 : F) +
        wE 21 * ((spread e2a : F) + 16 * (spread e2b : F)) := by
    have h3 : (3 : F) * (cv place env (cell self cZ (r + 2)) -
        (wE 0 * (spread e0 : F) + wE 6 * (spread e1 : F) +
          wE 21 * ((spread e2a : F) + 16 * (spread e2b : F)))) = 0 := by
      linear_combination ge1z
    linear_combination div_three_zero h3
  -- Row r+2: E-2
  obtain ⟨ht2, hm12, hm22, -, hlin2, ⟨e4, he4, ep02, es02⟩, ⟨e2, he2, ep12, es12⟩⟩ :=
    rowOps_sound (by decide : ((7 : ℤ), 7, 10) ∈ rowTypes) loaded hr2
  obtain ⟨ge2x, ge2y, ge2z⟩ :=
    (lin_iff_E2 (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
  rw [rv_x0, ep02, ep12] at ge2x
  rw [rv_x1, rv_y0, es02, es12] at ge2y
  rw [rv_z1, rv_z0, es02, es12] at ge2z
  have he2a' : e2a < 2 ^ 2 := by omega
  have he2b' : e2b < 2 ^ 2 := by omega
  have hE : cv place env (cell self cZ (r + 1)) =
      ((e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4 : ℕ) : F) := by
    unfold p2 at ge1x ge2x
    push_cast
    linear_combination -ge1x + ge2x
  refine ⟨e0 + 2 ^ 6 * e1 + 2 ^ 11 * e2 + 2 ^ 21 * e2a + 2 ^ 23 * e2b + 2 ^ 25 * e4, c,
    eLayout_lt he0 he1 he2 he2a' he2b' he4, by simpa using hc, hzInEq, ?_, hE, ?_, ?_⟩
  · unfold p2 at gea
    rw [← hE]; linear_combination -gea
  · rw [← spread_eWord_field he0 he1 he2 he2a' he2b']
    unfold p4 at ge2y
    linear_combination ge2y + hy2
  · rw [← sigma1E_gate_field he0 he1 he2 he2a' he2b' he4]
    linear_combination ge2z + hz2

/-! ## 8. A unit (`aUnitOps`) -/

theorem aUnit_sound {r : ℕ} {zIn : Option Cell} {kf : ℕ} {prevSp : Option Cell}
    (loaded : TablesLoaded env)
    (hzero : cv place env (zeroCell self) = 0)
    (h : Holds place self env (aUnitOps self r zIn kf prevSp)) :
    ∃ A c : ℕ, A < 2 ^ 32 ∧ c < 16 ∧
      (∀ zc, zIn = some zc → cv place env (cell self cZ r) = cv place env zc) ∧
      cv place env (cell self cZ r) + (kf : F) = (A : F) + 2 ^ 32 * (c : F) ∧
      cv place env (cell self cZ (r + 1)) = (A : F) ∧
      cv place env (cell self cX (r + 3)) = (spread A : F) ∧
      cv place env (cell self cZ (r + 3)) =
        ((spread (rotRight32 A 2) + spread (rotRight32 A 13) + spread (rotRight32 A 22) : ℕ) : F) ∧
      (∀ prev, prevSp = some prev →
        cv place env (cell self cZ (r + 4)) = (spread A : F) + cv place env prev) := by
  unfold aUnitOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hzIn, hzx⟩, hr0⟩, -, -, -⟩, hr1⟩, ha1⟩, -, -, -⟩, hr2⟩, -, -⟩, hpair⟩ := h
  have czx := copy_sound hzx
  have hzInEq : ∀ zc, zIn = some zc → cv place env (cell self cZ r) = cv place env zc := by
    intro zc hzc; subst hzc; exact copy_sound hzIn
  -- Row r: EA0
  obtain ⟨ht0, hm10, hm20, hkf0, hlin0, -, ⟨c, hc, ep10, -⟩⟩ :=
    rowOps_sound (by decide : ((0 : ℤ), 0, 4) ∈ rowTypes) loaded hr0
  have gea :=
    (lin_iff_EA0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hlin0
  rw [rv_z1, rv_x0, rv_z0, czx, hzero, hkf0, ep10] at gea
  -- Row r+1: A-1
  obtain ⟨ht1, hm11, hm21, -, -, ⟨a1, ha1', ep01, es01⟩, ⟨a4, ha4, ep11, es11⟩⟩ :=
    rowOps_sound (by decide : ((10 : ℤ), 10, 10) ∈ rowTypes) loaded hr1
  have hr2_1 := activation1_sound ha1
  obtain ⟨grx1, gry1, ga1x, ga1y, ga1z⟩ :=
    (r2_iff_A1 (by simpa using ht1) (by simpa using hm11) (by simpa using hm21)).mp hr2_1
  obtain ⟨a0, ha0, ea0⟩ := (r2_eq_zero_iff _).mp grx1
  obtain ⟨a12, ha12, ea12⟩ := (r2_eq_zero_iff _).mp gry1
  rw [rv_x1, rv_z0, ep01, ep11, ea0, ea12] at ga1x
  rw [rv_y1, es01, es11, ea0, ea12, sp2_3F_eq ha0, sp2_3F_eq ha12] at ga1y
  rw [rv_z1, es01, es11, ea0, ea12, sp2_3F_eq ha0, cubLoHiF_eq_gates _ _ ha12] at ga1z
  have hy2 : cv place env (cell self cY (r + 2)) =
      (spread a0 : F) + (4 : F) ^ 2 * (spread a1 : F) +
        (4 : F) ^ 12 * (spread a12 : F) + (4 : F) ^ 22 * (spread a4 : F) := by
    have h3 : (3 : F) * (cv place env (cell self cY (r + 2)) -
        ((spread a0 : F) + (4 : F) ^ 2 * (spread a1 : F) +
          (4 : F) ^ 12 * (spread a12 : F) + (4 : F) ^ 22 * (spread a4 : F))) = 0 := by
      unfold p4 at ga1y; linear_combination ga1y
    linear_combination div_three_zero h3
  have hz2 : cv place env (cell self cZ (r + 2)) =
      wA 0 * (spread a0 : F) + wA 2 * (spread a1 : F) +
        wA 12 * ((a12 % 2 : ℕ) : F) + wA 13 * ((a12 / 2 : ℕ) : F) +
        wA 22 * (spread a4 : F) := by
    have h3 : (3 : F) * (cv place env (cell self cZ (r + 2)) -
        (wA 0 * (spread a0 : F) + wA 2 * (spread a1 : F) +
          wA 12 * ((a12 % 2 : ℕ) : F) + wA 13 * ((a12 / 2 : ℕ) : F) +
          wA 22 * (spread a4 : F))) = 0 := by
      linear_combination ga1z
    linear_combination div_three_zero h3
  -- Row r+2: A-2
  obtain ⟨ht2, hm12, hm22, -, hlin2, ⟨a3, ha3, ep02, es02⟩, -⟩ :=
    rowOps_sound (by decide : ((8 : ℤ), 8, 8) ∈ rowTypes) loaded hr2
  obtain ⟨ga2x, ga2y, ga2z⟩ :=
    (lin_iff_A2 (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
  rw [rv_x0, ep02] at ga2x
  rw [rv_x1, rv_y0, es02] at ga2y
  rw [rv_z1, rv_z0, es02] at ga2z
  have ha0' : a0 < 2 ^ 2 := by omega
  have ha12' : a12 < 2 ^ 2 := by omega
  have hA : cv place env (cell self cZ (r + 1)) =
      ((a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4 : ℕ) : F) := by
    unfold p2 at ga1x ga2x
    push_cast
    linear_combination -ga1x + ga2x
  have hSp : cv place env (cell self cX (r + 3)) =
      (spread (a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4) : F) := by
    rw [← spread_aWord_field ha0' ha1' ha12' ha3]
    unfold p4 at ga2y
    linear_combination ga2y + hy2
  refine ⟨a0 + 2 ^ 2 * a1 + 2 ^ 12 * a12 + 2 ^ 14 * a3 + 2 ^ 22 * a4, c,
    aLayout_lt ha0' ha1' ha12' ha3 ha4, by simpa using hc, hzInEq, ?_, hA, hSp, ?_, ?_⟩
  · unfold p2 at gea
    rw [← hA]; linear_combination -gea
  · rw [← sigma0A_field_bits ha0' ha1' ha12' ha3 ha4]
    linear_combination ga2z + hz2
  · intro prev hprev
    subst hprev
    simp only [holds_append, holds_cons, holds_nil, and_true] at hpair
    obtain ⟨⟨hr3, hcp⟩, -⟩ := hpair
    have ccp := copy_sound hcp
    obtain ⟨ht3, hm13, hm23, -, hlin3⟩ := rowOps_lin hr3
    have ga3 := (lin_iff_A3 (by simpa using ht3) (by simpa using hm13) (by simpa using hm23)).mp hlin3
    rw [rv_z1, rv_x0, rv_x1, hSp, ccp] at ga3
    linear_combination ga3

/-! ## 9. W unit (`wUnitOps`) -/

theorem wUnit_sound {r : ℕ} {carryZero : Bool} (loaded : TablesLoaded env)
    (h : Holds place self env (wUnitOps self r carryZero)) :
    ∃ W c : ℕ, W < 2 ^ 32 ∧ c < 4 ∧
      cv place env (cell self cY r) = (c : F) ∧
      cv place env (cell self cZ r) = (W : F) ∧
      cv place env (cell self cX (r + 3)) =
        ((spread (rotRight32 W 7) + spread (rotRight32 W 18) + spread (W / 2 ^ 3) : ℕ) : F) ∧
      cv place env (cell self cZ (r + 3)) =
        ((spread (rotRight32 W 17) + spread (rotRight32 W 19) + spread (W / 2 ^ 10) : ℕ) : F) := by
  unfold wUnitOps at h
  simp only [holds_append, holds_cons, holds_nil, and_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, hr0⟩, ha1⟩, -, -, -⟩, hr1⟩, -, -, -⟩, hr2⟩, -, -⟩ := h
  -- Row r: W-0
  obtain ⟨ht0, hm10, hm20, -, -, ⟨w0, hw0, ep00, es00⟩, ⟨w1, hw1, ep10, es10⟩⟩ :=
    rowOps_sound (by decide : ((3 : ℤ), 3, 4) ∈ rowTypes) loaded hr0
  have hr2_0 := activation1_sound ha1
  obtain ⟨grx0, gry0, gw0x, gw0y, gw0z⟩ :=
    (r2_iff_W0 (by simpa using ht0) (by simpa using hm10) (by simpa using hm20)).mp hr2_0
  obtain ⟨w4, hw4, ew4⟩ := (r2_eq_zero_iff _).mp grx0
  obtain ⟨c, hc, ec⟩ := (r2_eq_zero_iff _).mp gry0
  rw [rv_y0] at ec
  rw [rv_x1, rv_z0, ep00, ep10, ew4] at gw0x
  rw [rv_y1, es00, es10, ew4] at gw0y
  rw [rv_z1, es00, es10, ew4] at gw0z
  -- Row r+1: W-1
  obtain ⟨ht1, hm11, hm21, -, hlin1, ⟨w2, hw2, ep01, es01⟩, ⟨w3, hw3, ep11, es11⟩⟩ :=
    rowOps_sound (by decide : ((4 : ℤ), 3, 7) ∈ rowTypes) loaded hr1
  obtain ⟨gw1x, gw1y, gw1z⟩ :=
    (lin_iff_W1 (by simpa using ht1) (by simpa using hm11) (by simpa using hm21)).mp hlin1
  rw [rv_x1, rv_x0, ep01, ep11] at gw1x
  rw [rv_y1, rv_y0, es01, es11] at gw1y
  rw [rv_z1, rv_z0, es01, es11] at gw1z
  -- Row r+2: W-2
  obtain ⟨ht2, hm12, hm22, -, hlin2, ⟨w5, hw5, ep02, es02⟩, ⟨w6, hw6, ep12, es12⟩⟩ :=
    rowOps_sound (by decide : ((5 : ℤ), 6, 7) ∈ rowTypes) loaded hr2
  obtain ⟨gw2x, gw2y, gw2z⟩ :=
    (lin_iff_W2 (by simpa using ht2) (by simpa using hm12) (by simpa using hm22)).mp hlin2
  rw [rv_x0, ep02, ep12] at gw2x
  rw [rv_x1, rv_y0, es02, es12] at gw2y
  rw [rv_z1, rv_z0, es02, es12] at gw2z
  have hw4' : w4 < 2 ^ 2 := by omega
  refine ⟨w0 + 2 ^ 3 * w1 + 2 ^ 7 * w2 + 2 ^ 10 * w3 + 2 ^ 17 * w4 + 2 ^ 19 * w5 + 2 ^ 25 * w6,
    c, wLayout_lt hw0 hw1 hw2 hw3 hw4' hw5 hw6, hc, ec, ?_, ?_, ?_⟩
  · unfold p2 at gw0x gw1x gw2x
    push_cast
    linear_combination -gw0x - gw1x + gw2x
  · rw [← sigma0W_cubLoHi_field hw0 hw1 hw2 hw3 hw4' hw5 hw6]
    rw [cubLoHiF_gates_eq_math] at gw0y
    linear_combination gw2y + gw1y + gw0y
  · rw [← sigma1W_cubLoHi_field hw0 hw1 hw2 hw3 hw4' hw5 hw6]
    rw [cubLoHiF_gates_eq_math] at gw0z
    linear_combination gw2z + gw1z + gw0z

end Basic

end II2.Sound
