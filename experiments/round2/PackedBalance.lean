import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace Round2PackedBalance

/-- Recover both integer balances from the packed field equation once the small
    balance fits below the radix and the combined value cannot wrap the field. -/
theorem unpack {p : ℕ} {radix plain spread : ℤ}
    (plainFits : |plain| < radix) (noWrap : |plain + radix * spread| < (p : ℤ))
    (packedZero : ((plain + radix * spread : ℤ) : ZMod p) = 0) :
    plain = 0 ∧ spread = 0 := by
  have div : (p : ℤ) ∣ plain + radix * spread :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp packedZero
  have zero : plain + radix * spread = 0 := Int.eq_zero_of_abs_lt_dvd div noWrap
  have radixPos : 0 < radix := (abs_nonneg plain).trans_lt plainFits
  have bounds := abs_lt.mp plainFits
  have spreadZero : spread = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with negative | positive
    · have h : spread ≤ -1 := by omega
      have hp := mul_le_mul_of_nonneg_left h radixPos.le
      simp only [mul_neg, mul_one] at hp
      linarith
    · have h : 1 ≤ spread := by omega
      have hp := mul_le_mul_of_nonneg_left h radixPos.le
      simp only [mul_one] at hp
      linarith
  exact ⟨by simpa only [spreadZero, mul_zero, add_zero] using zero, spreadZero⟩

/-- Combine one row of the plain and spread recurrences when adjacent packing
    coefficients are compatible. -/
theorem step {F : Type} [CommRing F]
    {a s aNext sNext x p u w z c b d packing packingNext : F}
    (plain : a = p + w * aNext - z * sNext + b * x)
    (spread : s = u + c * sNext + d * x)
    (compatible : packing * c - z = w * packingNext) :
    a + packing * s =
      p + packing * u + w * (aNext + packingNext * sNext) + (b + packing * d) * x := by
  rw [plain, spread]
  linear_combination sNext * compatible

/-- A packed root in the field leaves a free balance until bounds are proved. -/
theorem packedRootAmbiguous {F : Type} [Field F] (packing : F) :
    ∃ plain spread : F, spread ≠ 0 ∧ plain + packing * spread = 0 := by
  exact ⟨-packing, 1, one_ne_zero, by simp⟩

#print axioms unpack
#print axioms step
#print axioms packedRootAmbiguous

end Round2PackedBalance
