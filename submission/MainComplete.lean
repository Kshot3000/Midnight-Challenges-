import Solution.MidnightSHA256Pareto.UnitComplete
import Solution.MidnightSHA256Pareto.Structure
import Solution.MidnightSHA256Pareto.SpecBridge

/-! # Completeness of the II2-9fix-3D main region (honest prover)

A forward pass over `II2.mainOps` that tracks bounds (and spread-form for `eSp`) on the cells
later units read. Every unit's completeness lemma (`II2.Complete.*_complete`) requires its input
cells to be casts of naturals in range; this file proves the honest witness keeps them in range
across the prefix, rounds `1..62`, round `63`, and the 8 digest units, then assembles all
constraints via `II2.Structure.mainOps_forall`. -/

namespace II2.MainComplete
open Halo2 Midnight
open Challenge.MidnightSHA256Pareto Challenge.Instances.MidnightSHA256Pareto
open Midnight.SHA256.Semantics
open Midnight.SHA256 (spread)
open II2 II2.Complete

section Preds
variable (place : RegionIndex → ℕ) (rg : RegionIndex) (env : ProverEnvironment F)

/-- The cell holds a natural at most `B`. -/
def Bd (c : Cell) (B : ℕ) : Prop := ∃ n, n ≤ B ∧ cv place env c = (n : F)

/-- Facts about the E unit for `E_s` (`1 ≤ s ≤ 63`) that later units read. -/
structure EOk (s : ℕ) : Prop where
  p : Bd place env (ePlain rg s) (2 ^ 32 - 1)
  sp : ∃ e, e < 2 ^ 32 ∧ cv place env (eSp rg s) = (spread e : F)
  sig : Bd place env (eSig rg s) (2 ^ 64 - 1)

/-- Facts about the A unit for `A_s` (`1 ≤ s ≤ 63`) that later units read. -/
structure AOk (s : ℕ) : Prop where
  p : Bd place env (aPlain rg s) (2 ^ 32 - 1)
  sp : Bd place env (aSp rg s) II2.spreadMask
  sig : Bd place env (aSig rg s) (2 ^ 64 - 1)
  pair : 2 ≤ s → Bd place env (aPair rg s) (2 * II2.spreadMask)

/-- Facts about a non-constant reduced word `W_s` (`s ≤ 61`) that later units read. -/
structure WOk (s : ℕ) : Prop where
  p : Bd place env (wPlain rg s) (2 ^ 32 - 1)
  sig0 : 1 ≤ s → Bd place env (wSig0 rg s) (2 ^ 64 - 1)
  sig1 : 1 ≤ s → Bd place env (wSig1 rg s) (2 ^ 64 - 1)

/-- Invariant before round `n` (`1 ≤ n ≤ 63`): E and A units `1..n`, and reduced words `0..n-1`. -/
def Good (n : ℕ) : Prop :=
  (∀ s, 1 ≤ s → s ≤ n → EOk place rg env s ∧ AOk place rg env s) ∧
  (∀ s, s < n → s ≤ 61 → constW s = false → WOk place rg env s)

end Preds

/-! ## Arithmetic helpers -/

theorem M_eq : II2.spreadMask = 6148914691236517205 := II2.Math.spreadMask_eq

theorem sp_le {n : ℕ} (h : n < 2 ^ 32) : II2.sp n ≤ II2.spreadMask :=
  II2.Math.spread_le_spreadMask h

theorem cast_sum2 {x : F} {a b : ℕ} (h : x = (a : F) + (b : F)) : x = ((a + b : ℕ) : F) := by
  rw [h, Nat.cast_add]

theorem cast_sum4 {x : F} {a b c d : ℕ} (h : x = (a : F) + (b : F) + (c : F) + (d : F)) :
    x = ((a + b + c + d : ℕ) : F) := by
  rw [h, Nat.cast_add, Nat.cast_add, Nat.cast_add]

theorem bd_pair {x : F} {A n : ℕ} (hA : A < 2 ^ 32) (hn : n ≤ II2.spreadMask)
    (h : x = (spread A : F) + (n : F)) :
    ∃ m : ℕ, m ≤ 2 * II2.spreadMask ∧ x = (m : F) := by
  have := II2.Math.spread_le_spreadMask hA
  exact ⟨_, by omega, cast_sum2 h⟩

theorem wConst_le (t : ℕ) : II2.wConst t ≤ 2 ^ 32 - 1 := by
  unfold II2.wConst; split_ifs <;> norm_num

theorem constW_false {s : ℕ} (h : s ≤ 5 ∨ 16 ≤ s) : II2.constW s = false := by
  simp only [II2.constW, decide_eq_false_iff_not]; omega

theorem constW_true {s : ℕ} (h1 : 6 ≤ s) (h2 : s ≤ 15) : II2.constW s = true := by
  simp only [II2.constW, decide_eq_true_eq]; omega

theorem sched_s1 : ∀ t, 16 ≤ t → t ≤ 17 →
    (if II2.constW (t - 7) then 0 else 2 ^ 32 - 1) +
      (if II2.constW (t - 16) then 0 else 2 ^ 32 - 1) +
      (2 ^ 32 - 1) + II2.schedConst t < 4 * 2 ^ 32 := by
  decide +kernel

theorem sched_s0 : ∀ t, 21 ≤ t → t ≤ 30 →
    (if II2.constW (t - 7) then 0 else 2 ^ 32 - 1) +
      (if II2.constW (t - 16) then 0 else 2 ^ 32 - 1) +
      (2 ^ 32 - 1) + II2.schedConst t < 4 * 2 ^ 32 := by
  decide +kernel

theorem sched_both : ∀ t, t ≤ 61 → ((18 ≤ t ∧ t ≤ 20) ∨ (31 ≤ t ∧ t ≤ 61)) →
    (if II2.constW (t - 7) then 0 else 2 ^ 32 - 1) +
      (if II2.constW (t - 16) then 0 else 2 ^ 32 - 1) +
      2 * (2 ^ 32 - 1) + II2.schedConst t < 4 * 2 ^ 32 := by
  decide +kernel

theorem kfT1_le (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 63) :
    II2.kc t + (if 4 ≤ t then 0 else II2.e0 (3 - t)) +
      (if II2.constW t then II2.wConst t else 0) ≤
    (if 4 ≤ t then 1 else 2) * (2 ^ 32 - 1) + (if II2.constW t then 2 ^ 32 - 1 else 0) := by
  have hk := II2.Spec.kc_lt t (by omega)
  have he : (if 4 ≤ t then 0 else II2.e0 (3 - t)) ≤ (if 4 ≤ t then 0 else 2 ^ 32 - 1) := by
    split_ifs
    · exact le_rfl
    · have := II2.Spec.iv_lt (4 + (3 - t)) (by omega); exact Nat.le_sub_one_of_lt this
  have hw : (if II2.constW t then II2.wConst t else 0) ≤
      (if II2.constW t then 2 ^ 32 - 1 else 0) := by
    split_ifs
    · exact wConst_le t
    · exact le_rfl
  split_ifs at * <;> omega

theorem kfE_le (t : ℕ) : (if 4 ≤ t then 0 else II2.a0 (3 - t)) ≤ 2 ^ 32 - 1 := by
  split_ifs
  · omega
  · unfold II2.a0; have := II2.Spec.iv_lt (3 - t) (by omega); omega

/-! ## Splitting `roundOps` -/

section RoundSplit
variable (P : RegionOperation F → Prop)

theorem roundOps_forall (self : RegionIndex) (t : ℕ) :
    (∀ op ∈ II2.roundOps self t, P op) ↔
      (∀ op ∈ II2.xorNormOps self (II2.rnd t) (if 62 ≤ t then none else some (II2.wPlain self t))
        (if 4 ≤ t then II2.ePlain self (t - 3) else II2.zeroCell self) (II2.eSig self t)
        (II2.kc t + (if 4 ≤ t then 0 else II2.e0 (3 - t)) +
          (if II2.constW t then II2.wConst t else 0)) false, P op) ∧
      (∀ op ∈ (if 2 ≤ t then
          II2.majNormOps self (II2.rnd t + 3) (II2.eSp self t) (II2.eSp self (t - 1)) 0 false
        else
          II2.majNormOps self (II2.rnd t + 3) (II2.zeroCell self) (II2.eSp self t)
            (II2.sp (II2.e0 0)) false), P op) ∧
      (∀ op ∈ (if 3 ≤ t then
          II2.majNormOps self (II2.rnd t + 6) (II2.eSp self t) (II2.eSp self (t - 2)) 0 true
        else
          II2.majNormOps self (II2.rnd t + 6) (II2.eSp self t) (II2.zeroCell self)
            (II2.sp (II2.e0 (2 - t))) true), P op) ∧
      (∀ op ∈ II2.xorNormOps self (II2.rnd t + 9) none (II2.zeroCell self)
        (II2.aSig self t) 0 false, P op) ∧
      (∀ op ∈ (if 3 ≤ t then
          II2.majNormOps self (II2.rnd t + 12) (II2.aPair self t) (II2.aSp self (t - 2)) 0 false
        else if t = 2 then
          II2.majNormOps self (II2.rnd t + 12) (II2.zeroCell self) (II2.aPair self 2)
            (II2.sp (II2.a0 0)) false
        else
          II2.majNormOps self (II2.rnd t + 12) (II2.zeroCell self) (II2.aSp self 1)
            (II2.sp (II2.a0 0) + II2.sp (II2.a0 1)) false), P op) ∧
      (∀ op ∈ (if t < 63 then
          II2.aUnitOps self (II2.rnd t + 15) none 0 (some (II2.aSp self t)) ++
          II2.eUnitOps self (II2.rnd t + 20) (some (II2.cell self II2.cZ (II2.rnd t + 9)))
            (if 4 ≤ t then II2.aPlain self (t - 3) else II2.zeroCell self)
            (if 4 ≤ t then 0 else II2.a0 (3 - t))
        else []), P op) := by
  simp only [II2.roundOps, List.forall_mem_append, and_assoc]

end RoundSplit

/-! ## Words -/

section Words
variable {place : RegionIndex → ℕ} {self : RegionIndex} {env : ProverEnvironment F}

theorem bd_zero (hz : cv place env (zeroCell self) = 0) {B : ℕ} :
    Bd place env (zeroCell self) B :=
  ⟨0, Nat.zero_le _, by rw [hz, Nat.cast_zero]⟩

/-- Bound on `wPlain self s` for `s < n` (`s ≤ 61`): `0` when `constW s`, else `2^32 - 1`. -/
theorem wPlain_bd (hz : cv place env (zeroCell self) = 0) {n : ℕ}
    (hWs : ∀ s, s < n → s ≤ 61 → constW s = false → WOk place self env s)
    (s : ℕ) (hs : s < n) (hs61 : s ≤ 61) :
    Bd place env (wPlain self s) (if constW s then 0 else 2 ^ 32 - 1) := by
  cases hc : constW s
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact (hWs s hs hs61 hc).p
  · simp only [↓reduceIte]
    have h6 : 6 ≤ s ∧ s ≤ 15 := by simp only [II2.constW, decide_eq_true_eq] at hc; exact hc
    have hwp : wPlain self s = zeroCell self := by
      unfold wPlain
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h6.2]
    rw [hwp]
    exact bd_zero hz

/-- Words `1..5`: `bytesInOps` + `wUnitOps (carryZero = true)`. -/
theorem word_small (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (first : RegionIndex)
    (hby : ∀ i, i < 24 → ∃ x : ℕ, x < 256 ∧ cv place env (byteCell first i) = (x : F))
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 5) (hw : Wit place self env (wordOps first self t)) :
    Holds place self env (wordOps first self t) ∧ WOk place self env t := by
  obtain ⟨wB, wW⟩ := (Structure.wordOps_forall_small (fun op => op.ExtendsWitness place self env)
    first self t h2).1 hw
  obtain ⟨x0, hx0, e0⟩ := hby (4 * t) (by omega)
  obtain ⟨x1, hx1, e1⟩ := hby (4 * t + 1) (by omega)
  obtain ⟨x2, hx2, e2⟩ := hby (4 * t + 2) (by omega)
  obtain ⟨x3, hx3, e3⟩ := hby (4 * t + 3) (by omega)
  obtain ⟨HB, vB⟩ := bytesIn_complete wB loaded hsize e0 e1 e2 e3 hx0 hx1 hx2 hx3
  have hlt := II2.Math.bytes_lt hx0 hx1 hx2 hx3
  obtain ⟨HW, uS0, uS1⟩ := wUnit_complete wW loaded hsize vB hlt (fun h => absurd h (by decide))
  have hr : base t + 2 = wRow t := Structure.wRow_small t h1 h2
  refine ⟨(Structure.wordOps_forall_small (fun op => op.Constraints place self env.toEnvironment)
    first self t h2).2 ⟨HB, HW⟩, ?_, fun _ => ?_, fun _ => ?_⟩
  · have hwp : wPlain self t = cell self cZ (base t + 2) := by
      unfold wPlain
      rw [ite_eq_right (by omega), ite_eq_left h2, ← hr]
    rw [hwp]; exact ⟨_, by omega, vB⟩
  · show Bd place env (cell self cX (wRow t + 3)) _
    rw [← hr]
    exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot2_shr_sum_lt hlt _ _ _), uS0⟩
  · show Bd place env (cell self cZ (wRow t + 3)) _
    rw [← hr]
    exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot2_shr_sum_lt hlt _ _ _), uS1⟩

/-- Helper closing a `wUnitOps self (wRow t) false` once `Z(wRow t)` and `Y(wRow t)` are known. -/
theorem wunit_fin (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (t : ℕ) (h16 : 16 ≤ t) (h61 : t ≤ 61)
    {T : ℕ} (hT : T < 4 * 2 ^ 32)
    (hw : Wit place self env (wUnitOps self (wRow t) false))
    (eZ : cv place env (cell self cZ (wRow t)) = ((T % 2 ^ 32 : ℕ) : F))
    (eY : cv place env (cell self cY (wRow t)) = ((T / 2 ^ 32 : ℕ) : F)) :
    Holds place self env (wUnitOps self (wRow t) false) ∧ WOk place self env t := by
  have hlt : T % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  obtain ⟨HW, uS0, uS1⟩ := wUnit_complete hw loaded hsize eZ hlt (fun _ => ⟨T / 2 ^ 32, by omega, eY⟩)
  refine ⟨HW, ?_, fun _ => ?_, fun _ => ?_⟩
  · have hwp : wPlain self t = cell self cZ (wRow t) := by
      unfold wPlain
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h61]
    rw [hwp]; exact ⟨_, by omega, eZ⟩
  · exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot2_shr_sum_lt hlt _ _ _), uS0⟩
  · exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot2_shr_sum_lt hlt _ _ _), uS1⟩

/-- Reduced schedule words `16..61`. -/
theorem word_sched (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (first : RegionIndex) (t : ℕ) (h16 : 16 ≤ t) (h61 : t ≤ 61)
    (hWs : ∀ s, s < t → s ≤ 61 → constW s = false → WOk place self env s)
    (hw : Wit place self env (wordOps first self t)) :
    Holds place self env (wordOps first self t) ∧ WOk place self env t := by
  have hz' : cv place env (zeroCell self) = ((0 : ℕ) : F) := by rw [hz, Nat.cast_zero]
  obtain ⟨A7, hA7, eA7⟩ := wPlain_bd hz hWs (t - 7) (by omega) (by omega)
  obtain ⟨A16, hA16, eA16⟩ := wPlain_bd hz hWs (t - 16) (by omega) (by omega)
  by_cases hs1 : t ≤ 17
  · obtain ⟨wX, wWU⟩ := (Structure.wordOps_forall_s1
      (fun op => op.ExtendsWitness place self env) first self t h16 hs1).1 hw
    obtain ⟨S0, hS0, eS0⟩ := (hWs (t - 15) (by omega) (by omega) (constW_false (by omega))).sig0 (by omega)
    have hbd := sched_s1 t h16 hs1
    have q0 := II2.Math.evenBits_lt32 S0
    obtain ⟨HX, vZ, vY⟩ := xorNormW_complete wX loaded hsize eA7 eA16 eS0 (by omega) (by omega)
    have hr := Structure.wRow_s1 t h16 hs1
    rw [hr] at vZ vY
    obtain ⟨HW, hWt⟩ := wunit_fin loaded hsize t h16 h61 (by omega) wWU vZ vY
    exact ⟨(Structure.wordOps_forall_s1 (fun op => op.Constraints place self env.toEnvironment)
      first self t h16 hs1).2 ⟨HX, HW⟩, hWt⟩
  · by_cases hs0 : 21 ≤ t ∧ t ≤ 30
    · obtain ⟨wX, wWU⟩ := (Structure.wordOps_forall_s0
        (fun op => op.ExtendsWitness place self env) first self t hs0.1 hs0.2).1 hw
      obtain ⟨S1, hS1, eS1⟩ := (hWs (t - 2) (by omega) (by omega) (constW_false (by omega))).sig1 (by omega)
      have hbd := sched_s0 t hs0.1 hs0.2
      have q1 := II2.Math.evenBits_lt32 S1
      obtain ⟨HX, vZ, vY⟩ := xorNormW_complete wX loaded hsize eA7 eA16 eS1 (by omega) (by omega)
      have hr := Structure.wRow_s0 t hs0.1 hs0.2
      rw [hr] at vZ vY
      obtain ⟨HW, hWt⟩ := wunit_fin loaded hsize t h16 h61 (by omega) wWU vZ vY
      exact ⟨(Structure.wordOps_forall_s0 (fun op => op.Constraints place self env.toEnvironment)
        first self t hs0.1 hs0.2).2 ⟨HX, HW⟩, hWt⟩
    · have hboth : (18 ≤ t ∧ t ≤ 20) ∨ (31 ≤ t ∧ t ≤ 61) := by omega
      obtain ⟨wX1, wX2, wWU⟩ := (Structure.wordOps_forall_both
        (fun op => op.ExtendsWitness place self env) first self t hboth).1 hw
      obtain ⟨S1, hS1, eS1⟩ := (hWs (t - 2) (by omega) (by omega) (constW_false (by omega))).sig1 (by omega)
      obtain ⟨HX1, v1⟩ := xorNorm_complete wX1 loaded hsize eA7 eA16 eS1 (by omega)
      have v1' : cv place env (cell self cZ (base t + 3)) = _ := cast_sum4 v1
      obtain ⟨S0, hS0, eS0⟩ := (hWs (t - 15) (by omega) (by omega) (constW_false (by omega))).sig0 (by omega)
      have hbd := sched_both t h61 hboth
      have q1 := II2.Math.evenBits_lt32 S1
      have q0 := II2.Math.evenBits_lt32 S0
      obtain ⟨HX2, vZ, vY⟩ := xorNormW_complete wX2 loaded hsize v1' hz' eS0 (by omega) (by omega)
      have hr : base t + 3 + 3 = wRow t := by have := Structure.wRow_both t hboth; omega
      rw [hr] at vZ vY
      obtain ⟨HW, hWt⟩ := wunit_fin loaded hsize t h16 h61 (by omega) wWU vZ vY
      exact ⟨(Structure.wordOps_forall_both (fun op => op.Constraints place self env.toEnvironment)
        first self t hboth).2 ⟨HX1, HX2, HW⟩, hWt⟩

/-- Unreduced schedule words `62, 63`: two `xorNormOps (beforeW = false)`, chained into `Z(rnd t)`. -/
theorem word_unred (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (first : RegionIndex) (t : ℕ) (h62 : 62 ≤ t) (h63 : t ≤ 63)
    (hWs : ∀ s, s < t → s ≤ 61 → constW s = false → WOk place self env s)
    (hw : Wit place self env (wordOps first self t)) :
    Holds place self env (wordOps first self t) ∧
      Bd place env (cell self cZ (rnd t)) (4 * (2 ^ 32 - 1)) := by
  have hz' : cv place env (zeroCell self) = ((0 : ℕ) : F) := by rw [hz, Nat.cast_zero]
  obtain ⟨wX1, wX2⟩ := (Structure.wordOps_forall_unred
    (fun op => op.ExtendsWitness place self env) first self t h62).1 hw
  obtain ⟨A7, hA7, eA7⟩ := (hWs (t - 7) (by omega) (by omega) (constW_false (by omega))).p
  obtain ⟨A16, hA16, eA16⟩ := (hWs (t - 16) (by omega) (by omega) (constW_false (by omega))).p
  obtain ⟨S1, hS1, eS1⟩ := (hWs (t - 2) (by omega) (by omega) (constW_false (by omega))).sig1 (by omega)
  obtain ⟨S0, hS0, eS0⟩ := (hWs (t - 15) (by omega) (by omega) (constW_false (by omega))).sig0 (by omega)
  obtain ⟨HX1, v1⟩ := xorNorm_complete wX1 loaded hsize eA7 eA16 eS1 (by omega)
  have v1' : cv place env (cell self cZ (base t + 3)) = _ := cast_sum4 v1
  obtain ⟨HX2, v2⟩ := xorNorm_complete wX2 loaded hsize v1' hz' eS0 (by omega)
  have v2' : cv place env (cell self cZ (base t + 3 + 3)) = _ := cast_sum4 v2
  have hsc : II2.schedConst t = 0 := by
    rcases (by omega : t = 62 ∨ t = 63) with rfl | rfl
    · exact II2.Spec.schedConst_62
    · exact II2.Spec.schedConst_63
  have q1 := II2.Math.evenBits_lt32 S1
  have q0 := II2.Math.evenBits_lt32 S0
  have hr : base t + 3 + 3 = rnd t := by have := Structure.rnd_unred t h62 h63; omega
  rw [hr] at v2'
  refine ⟨(Structure.wordOps_forall_unred (fun op => op.Constraints place self env.toEnvironment)
    first self t h62).2 ⟨HX1, HX2⟩, _, by omega, v2'⟩

end Words

/-! ## Rounds -/

section Rounds
variable {place : RegionIndex → ℕ} {self : RegionIndex} {env : ProverEnvironment F}

theorem sel_hCell (hz : cv place env (zeroCell self) = 0) (t : ℕ) (hG : Good place self env t) :
    Bd place env (if 4 ≤ t then ePlain self (t - 3) else zeroCell self)
      (if 4 ≤ t then 2 ^ 32 - 1 else 0) := by
  split_ifs with h
  · exact (hG.1 (t - 3) (by omega) (by omega)).1.p
  · exact bd_zero hz

theorem sel_dCell (hz : cv place env (zeroCell self) = 0) (t : ℕ) (hG : Good place self env t) :
    Bd place env (if 4 ≤ t then aPlain self (t - 3) else zeroCell self) (2 ^ 32 - 1) := by
  split_ifs with h
  · exact (hG.1 (t - 3) (by omega) (by omega)).2.p
  · exact bd_zero hz

/-- The five normalisation blocks `c1..c5` of round `t` (`1 ≤ t ≤ 63`), returning bounds on
`Z(rnd t + 9)` (`c3`, `≤ 9*(2^32 - 1)`) and `Z(rnd t + 15)` (`c5`, `≤ 11*(2^32 - 1)`). -/
theorem round_c1_to_c5 (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 63) (hG : Good place self env t)
    (hAcc : match (if 62 ≤ t then none else some (wPlain self t)) with
      | some c => Bd place env c (if constW t then 0 else 2 ^ 32 - 1)
      | none => Bd place env (cell self cZ (rnd t)) (4 * (2 ^ 32 - 1)))
    (w1 : Wit place self env (xorNormOps self (rnd t) (if 62 ≤ t then none else some (wPlain self t))
      (if 4 ≤ t then ePlain self (t - 3) else zeroCell self) (eSig self t)
      (kc t + (if 4 ≤ t then 0 else e0 (3 - t)) + (if constW t then wConst t else 0)) false))
    (w2 : Wit place self env (if 2 ≤ t then
        majNormOps self (rnd t + 3) (eSp self t) (eSp self (t - 1)) 0 false
      else
        majNormOps self (rnd t + 3) (zeroCell self) (eSp self t) (sp (e0 0)) false))
    (w3 : Wit place self env (if 3 ≤ t then
        majNormOps self (rnd t + 6) (eSp self t) (eSp self (t - 2)) 0 true
      else
        majNormOps self (rnd t + 6) (eSp self t) (zeroCell self) (sp (e0 (2 - t))) true))
    (w4 : Wit place self env (xorNormOps self (rnd t + 9) none (zeroCell self) (aSig self t) 0 false))
    (w5 : Wit place self env (if 3 ≤ t then
        majNormOps self (rnd t + 12) (aPair self t) (aSp self (t - 2)) 0 false
      else if t = 2 then
        majNormOps self (rnd t + 12) (zeroCell self) (aPair self 2) (sp (a0 0)) false
      else
        majNormOps self (rnd t + 12) (zeroCell self) (aSp self 1) (sp (a0 0) + sp (a0 1)) false)) :
    Holds place self env (xorNormOps self (rnd t) (if 62 ≤ t then none else some (wPlain self t))
      (if 4 ≤ t then ePlain self (t - 3) else zeroCell self) (eSig self t)
      (kc t + (if 4 ≤ t then 0 else e0 (3 - t)) + (if constW t then wConst t else 0)) false) ∧
    Holds place self env (if 2 ≤ t then
        majNormOps self (rnd t + 3) (eSp self t) (eSp self (t - 1)) 0 false
      else
        majNormOps self (rnd t + 3) (zeroCell self) (eSp self t) (sp (e0 0)) false) ∧
    Holds place self env (if 3 ≤ t then
        majNormOps self (rnd t + 6) (eSp self t) (eSp self (t - 2)) 0 true
      else
        majNormOps self (rnd t + 6) (eSp self t) (zeroCell self) (sp (e0 (2 - t))) true) ∧
    Holds place self env (xorNormOps self (rnd t + 9) none (zeroCell self) (aSig self t) 0 false) ∧
    Holds place self env (if 3 ≤ t then
        majNormOps self (rnd t + 12) (aPair self t) (aSp self (t - 2)) 0 false
      else if t = 2 then
        majNormOps self (rnd t + 12) (zeroCell self) (aPair self 2) (sp (a0 0)) false
      else
        majNormOps self (rnd t + 12) (zeroCell self) (aSp self 1) (sp (a0 0) + sp (a0 1)) false) ∧
    Bd place env (cell self cZ (rnd t + 9)) (9 * (2 ^ 32 - 1)) ∧
    Bd place env (cell self cZ (rnd t + 15)) (11 * (2 ^ 32 - 1)) := by
  obtain ⟨hE, hA⟩ := hG.1 t h1 le_rfl
  have hz' : cv place env (zeroCell self) = ((0 : ℕ) : F) := by rw [hz, Nat.cast_zero]
  have hM := M_eq
  -- c1
  obtain ⟨S1, hS1, eS1⟩ := hE.sig
  obtain ⟨hVal, hhVal, ehVal⟩ := sel_hCell hz t hG
  have hkf1 := kfT1_le t h1 h2
  have hC1 : Holds place self env (xorNormOps self (rnd t)
        (if 62 ≤ t then none else some (wPlain self t))
        (if 4 ≤ t then ePlain self (t - 3) else zeroCell self) (eSig self t)
        (kc t + (if 4 ≤ t then 0 else e0 (3 - t)) + (if constW t then wConst t else 0)) false) ∧
      Bd place env (cell self cZ (rnd t + 3)) (7 * (2 ^ 32 - 1)) := by
    by_cases h62 : 62 ≤ t
    · simp only [h62, ↓reduceIte] at hAcc w1 ⊢
      obtain ⟨wVal, hwVal, ewVal⟩ := hAcc
      obtain ⟨H1, v1⟩ := xorNorm_complete w1 loaded hsize ewVal ehVal eS1 (by omega)
      have v1' : cv place env (cell self cZ (rnd t + 3)) = _ := cast_sum4 v1
      have q1 := II2.Math.evenBits_lt32 S1
      have hcw : constW t = false := constW_false (by omega)
      have h4 : 4 ≤ t := by omega
      have hbd : wVal + hVal + SHA256.Witness.evenBits S1 +
          (kc t + (if 4 ≤ t then 0 else e0 (3 - t)) + (if constW t then wConst t else 0)) ≤
          7 * (2 ^ 32 - 1) := by
        simp only [hcw, Bool.false_eq_true, ↓reduceIte, h4] at hkf1 hhVal ⊢
        omega
      exact ⟨H1, _, hbd, v1'⟩
    · simp only [h62, ↓reduceIte] at hAcc w1 ⊢
      obtain ⟨wVal, hwVal, ewVal⟩ := hAcc
      obtain ⟨H1, v1⟩ := xorNorm_complete w1 loaded hsize ewVal ehVal eS1 (by omega)
      have v1' : cv place env (cell self cZ (rnd t + 3)) = _ := cast_sum4 v1
      have q1 := II2.Math.evenBits_lt32 S1
      exact ⟨H1, _, by split_ifs at hkf1 hhVal hwVal ⊢ <;> omega, v1'⟩
  obtain ⟨H1, c1v, hc1v, ec1v⟩ := hC1
  -- c2
  obtain ⟨et, het, eet⟩ := hE.sp
  have hsp_et := II2.Math.spread_le_spreadMask het
  have hC2 : Holds place self env (if 2 ≤ t then
        majNormOps self (rnd t + 3) (eSp self t) (eSp self (t - 1)) 0 false
      else
        majNormOps self (rnd t + 3) (zeroCell self) (eSp self t) (sp (e0 0)) false) ∧
      Bd place env (cell self cZ (rnd t + 6)) (8 * (2 ^ 32 - 1)) := by
    by_cases h2t : 2 ≤ t
    · simp only [h2t, ↓reduceIte] at w2 ⊢
      obtain ⟨et1, het1, eet1⟩ := (hG.1 (t - 1) (by omega) (by omega)).1.sp
      have hsp1 := II2.Math.spread_le_spreadMask het1
      obtain ⟨H2, v2⟩ := majNormPos_complete w2 loaded hsize eet eet1 (by omega)
      rw [ec1v] at v2
      have v2' : cv place env (cell self cZ (rnd t + 3 + 3)) = _ := cast_sum2 v2
      have q2 := II2.Math.oddBits_lt32 (spread et + spread et1 + 0)
      exact ⟨H2, _, by omega, v2'⟩
    · simp only [h2t, ↓reduceIte] at w2 ⊢
      have hk := sp_le (n := e0 0) (II2.Spec.iv_lt _ (by norm_num))
      obtain ⟨H2, v2⟩ := majNormPos_complete w2 loaded hsize hz' eet (by omega)
      rw [ec1v] at v2
      have v2' : cv place env (cell self cZ (rnd t + 3 + 3)) = _ := cast_sum2 v2
      have q2 := II2.Math.oddBits_lt32 (0 + spread et + sp (e0 0))
      exact ⟨H2, _, by omega, v2'⟩
  obtain ⟨H2, c2v, hc2v, ec2v⟩ := hC2
  -- c3 (neg1 = true!)
  have hC3 : Holds place self env (if 3 ≤ t then
        majNormOps self (rnd t + 6) (eSp self t) (eSp self (t - 2)) 0 true
      else
        majNormOps self (rnd t + 6) (eSp self t) (zeroCell self) (sp (e0 (2 - t))) true) ∧
      Bd place env (cell self cZ (rnd t + 9)) (9 * (2 ^ 32 - 1)) := by
    by_cases h3t : 3 ≤ t
    · simp only [h3t, ↓reduceIte] at w3 ⊢
      obtain ⟨et2, het2, eet2⟩ := (hG.1 (t - 2) (by omega) (by omega)).1.sp
      have hsp2 := II2.Math.spread_le_spreadMask het2
      obtain ⟨H3, v3⟩ := majNormNeg_complete w3 loaded hsize het eet eet2 (by omega)
      rw [ec2v] at v3
      have v3' : cv place env (cell self cZ (rnd t + 6 + 3)) = _ := cast_sum2 v3
      have q3 := II2.Math.oddBits_lt32 ((II2.spreadMask - spread et) + spread et2 + 0)
      exact ⟨H3, _, by omega, v3'⟩
    · simp only [h3t, ↓reduceIte] at w3 ⊢
      have hk := sp_le (n := e0 (2 - t)) (II2.Spec.iv_lt _ (by omega))
      obtain ⟨H3, v3⟩ := majNormNeg_complete w3 loaded hsize het eet hz' (by omega)
      rw [ec2v] at v3
      have v3' : cv place env (cell self cZ (rnd t + 6 + 3)) = _ := cast_sum2 v3
      have q3 := II2.Math.oddBits_lt32 ((II2.spreadMask - spread et) + 0 + sp (e0 (2 - t)))
      exact ⟨H3, _, by omega, v3'⟩
  obtain ⟨H3, c3v, hc3v, ec3v⟩ := hC3
  -- c4
  obtain ⟨S4, hS4, eS4⟩ := hA.sig
  obtain ⟨H4, v4⟩ := xorNorm_complete w4 loaded hsize ec3v hz' eS4 (by omega)
  have v4' : cv place env (cell self cZ (rnd t + 9 + 3)) = _ := cast_sum4 v4
  have q4 := II2.Math.evenBits_lt32 S4
  set c4v := c3v + 0 + SHA256.Witness.evenBits S4 + 0
  have hc4v : c4v ≤ 10 * (2 ^ 32 - 1) := by omega
  -- c5
  have hC5 : Holds place self env (if 3 ≤ t then
        majNormOps self (rnd t + 12) (aPair self t) (aSp self (t - 2)) 0 false
      else if t = 2 then
        majNormOps self (rnd t + 12) (zeroCell self) (aPair self 2) (sp (a0 0)) false
      else
        majNormOps self (rnd t + 12) (zeroCell self) (aSp self 1) (sp (a0 0) + sp (a0 1)) false) ∧
      Bd place env (cell self cZ (rnd t + 15)) (11 * (2 ^ 32 - 1)) := by
    by_cases h3t : 3 ≤ t
    · simp only [h3t, ↓reduceIte] at w5 ⊢
      obtain ⟨p0, hp0, ep0⟩ := hA.pair (by omega)
      obtain ⟨p1, hp1, ep1⟩ := (hG.1 (t - 2) (by omega) (by omega)).2.sp
      obtain ⟨H5, v5⟩ := majNormPos_complete w5 loaded hsize ep0 ep1 (by omega)
      rw [v4'] at v5
      have v5' : cv place env (cell self cZ (rnd t + 12 + 3)) = _ := cast_sum2 v5
      have q5 := II2.Math.oddBits_lt32 (p0 + p1 + 0)
      exact ⟨H5, _, by omega, v5'⟩
    · by_cases h2t : t = 2
      · subst h2t
        simp only [show ¬ (3 : ℕ) ≤ 2 by decide, ↓reduceIte] at w5 ⊢
        obtain ⟨p0, hp0, ep0⟩ := hA.pair (by omega)
        have hk0 := sp_le (n := a0 0) (II2.Spec.iv_lt _ (by norm_num))
        obtain ⟨H5, v5⟩ := majNormPos_complete w5 loaded hsize hz' ep0 (by omega)
        rw [v4'] at v5
        have v5' : cv place env (cell self cZ (rnd 2 + 12 + 3)) = _ := cast_sum2 v5
        have q5 := II2.Math.oddBits_lt32 (0 + p0 + sp (a0 0))
        exact ⟨H5, _, by omega, v5'⟩
      · have h1t : t = 1 := by omega
        simp only [h3t, h2t, ↓reduceIte] at w5 ⊢
        obtain ⟨p0, hp0, ep0⟩ := hA.sp
        have hk0 := sp_le (n := a0 0) (II2.Spec.iv_lt _ (by norm_num))
        have hk1 := sp_le (n := a0 1) (II2.Spec.iv_lt _ (by norm_num))
        rw [h1t] at ep0
        obtain ⟨H5, v5⟩ := majNormPos_complete w5 loaded hsize hz' ep0 (by omega)
        rw [v4'] at v5
        have v5' : cv place env (cell self cZ (rnd t + 12 + 3)) = _ := cast_sum2 v5
        have q5 := II2.Math.oddBits_lt32 (0 + p0 + (sp (a0 0) + sp (a0 1)))
        exact ⟨H5, _, by omega, v5'⟩
  obtain ⟨H5, bd5⟩ := hC5
  exact ⟨H1, H2, H3, H4, H5, ⟨c3v, hc3v, ec3v⟩, bd5⟩

/-- Round `t` for `1 ≤ t < 63`: holds and produces `E_{t+1}` and `A_{t+1}`. -/
theorem round_step_lt (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (t : ℕ) (h1 : 1 ≤ t) (hlt : t < 63) (hG : Good place self env t)
    (hAcc : match (if 62 ≤ t then none else some (wPlain self t)) with
      | some c => Bd place env c (if constW t then 0 else 2 ^ 32 - 1)
      | none => Bd place env (cell self cZ (rnd t)) (4 * (2 ^ 32 - 1)))
    (hw : Wit place self env (roundOps self t)) :
    Holds place self env (roundOps self t) ∧ EOk place self env (t + 1) ∧
      AOk place self env (t + 1) := by
  obtain ⟨w1, w2, w3, w4, w5, wTail⟩ :=
    (roundOps_forall (fun op => op.ExtendsWitness place self env) self t).1 hw
  obtain ⟨H1, H2, H3, H4, H5, ⟨c3v, hc3v, ec3v⟩, ⟨c5v, hc5v, ec5v⟩⟩ :=
    round_c1_to_c5 loaded hsize hz t h1 (by omega) hG hAcc w1 w2 w3 w4 w5
  simp only [hlt, ↓reduceIte, List.forall_mem_append] at wTail
  obtain ⟨wA, wE⟩ := wTail
  obtain ⟨HA, uAP, uASp, uASig, uAPair⟩ := aUnit_complete wA loaded hsize hz ec5v (by omega)
  obtain ⟨dVal, hdVal, edVal⟩ := sel_dCell hz t hG
  have hkfE := kfE_le t
  obtain ⟨HE, uEP, uESp, uESig⟩ := eUnit_complete wE loaded hsize ec3v edVal (by omega)
  have hTailH : Holds place self env (if t < 63 then
      aUnitOps self (rnd t + 15) none 0 (some (aSp self t)) ++
      eUnitOps self (rnd t + 20) (some (cell self cZ (rnd t + 9)))
        (if 4 ≤ t then aPlain self (t - 3) else zeroCell self)
        (if 4 ≤ t then 0 else a0 (3 - t))
    else []) := by
    simp only [hlt, ↓reduceIte, holds_append]
    exact ⟨HA, HE⟩
  refine ⟨(roundOps_forall (fun op => op.Constraints place self env.toEnvironment)
    self t).2 ⟨H1, H2, H3, H4, H5, hTailH⟩, ?_, ?_⟩
  · have he := Structure.eRow_succ t h1 hlt
    have hE32 : (c3v + dVal + (if 4 ≤ t then 0 else a0 (3 - t))) % 2 ^ 32 < 2 ^ 32 :=
      Nat.mod_lt _ (by norm_num)
    refine ⟨?_, ?_, ?_⟩
    · show Bd place env (cell self cZ (eRow (t + 1) + 1)) _
      rw [he]; exact ⟨_, by omega, uEP⟩
    · show ∃ e, e < 2 ^ 32 ∧ cv place env (cell self cX (eRow (t + 1) + 3)) = (spread e : F)
      rw [he]; exact ⟨_, hE32, uESp⟩
    · show Bd place env (cell self cZ (eRow (t + 1) + 3)) _
      rw [he]
      exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot3_sum_lt hE32 _ _ _), uESig⟩
  · have ha := Structure.aRow_succ t h1 hlt
    have hA32 : (c5v + 0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    refine ⟨?_, ?_, ?_, fun _ => ?_⟩
    · show Bd place env (cell self cZ (aRow (t + 1) + 1)) _
      rw [ha]; exact ⟨_, by omega, uAP⟩
    · show Bd place env (cell self cX (aRow (t + 1) + 3)) _
      rw [ha]; exact ⟨_, II2.Math.spread_le_spreadMask hA32, uASp⟩
    · show Bd place env (cell self cZ (aRow (t + 1) + 3)) _
      rw [ha]
      exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot3_sum_lt hA32 _ _ _), uASig⟩
    · show Bd place env (cell self cZ (aRow (t + 1) + 4)) _
      rw [ha]
      obtain ⟨nA, hnA, eA⟩ := (hG.1 t h1 le_rfl).2.sp
      have hp := uAPair (aSp self t) rfl
      rw [eA] at hp
      exact bd_pair hA32 hnA hp

/-- Round 63: holds and leaves bounds on `Z(base 64)` (`a64_c5`) and `Z(rnd 63 + 9)` (`c3_63`). -/
theorem round_step_63 (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (hG : Good place self env 63)
    (hW63 : Bd place env (cell self cZ (rnd 63)) (4 * (2 ^ 32 - 1)))
    (hw : Wit place self env (roundOps self 63)) :
    Holds place self env (roundOps self 63) ∧
      Bd place env (cell self cZ (base 64)) (11 * (2 ^ 32 - 1)) ∧
      Bd place env (cell self cZ (rnd 63 + 9)) (9 * (2 ^ 32 - 1)) := by
  obtain ⟨w1, w2, w3, w4, w5, -⟩ :=
    (roundOps_forall (fun op => op.ExtendsWitness place self env) self 63).1 hw
  obtain ⟨H1, H2, H3, H4, H5, bd3, bd5⟩ :=
    round_c1_to_c5 loaded hsize hz 63 (by norm_num) le_rfl hG (by simpa using hW63) w1 w2 w3 w4 w5
  have hTailH : Holds place self env (if (63 : ℕ) < 63 then
      aUnitOps self (rnd 63 + 15) none 0 (some (aSp self 63)) ++
      eUnitOps self (rnd 63 + 20) (some (cell self cZ (rnd 63 + 9)))
        (if 4 ≤ 63 then aPlain self (63 - 3) else zeroCell self)
        (if 4 ≤ 63 then 0 else a0 (3 - 63))
    else []) := by simp
  refine ⟨(roundOps_forall (fun op => op.Constraints place self env.toEnvironment)
    self 63).2 ⟨H1, H2, H3, H4, H5, hTailH⟩, ?_, bd3⟩
  rw [Structure.base_64_eq_rnd63]
  exact bd5

end Rounds

/-! ## Prefix, induction over rounds `1..62`, round 63, and digest -/

section Assembly
variable {place : RegionIndex → ℕ} {self : RegionIndex} {env : ProverEnvironment F}

/-- Word + round step for `1 ≤ t ≤ 62`, moving `Good t` to `Good (t + 1)`. -/
theorem step_lt (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (first : RegionIndex)
    (hby : ∀ i, i < 24 → ∃ x : ℕ, x < 256 ∧ cv place env (byteCell first i) = (x : F))
    (t : ℕ) (h1 : 1 ≤ t) (hlt : t < 63) (hG : Good place self env t)
    (hwW : Wit place self env (wordOps first self t)) (hwR : Wit place self env (roundOps self t)) :
    Holds place self env (wordOps first self t) ∧ Holds place self env (roundOps self t) ∧
      Good place self env (t + 1) := by
  by_cases h62 : 62 ≤ t
  · obtain rfl : t = 62 := by omega
    obtain ⟨HW, hW62⟩ := word_unred loaded hsize hz first 62 le_rfl (by norm_num) hG.2 hwW
    obtain ⟨HR, hE, hA⟩ := round_step_lt loaded hsize hz 62 (by norm_num) (by norm_num) hG
      (by simpa using hW62) hwR
    refine ⟨HW, HR, fun s hs1 hs2 => ?_, fun s hs hs61 hc => hG.2 s (by omega) hs61 hc⟩
    rcases Nat.lt_or_ge s 63 with h | h
    · exact hG.1 s hs1 (by omega)
    · obtain rfl : s = 63 := by omega
      exact ⟨hE, hA⟩
  · have hword : Holds place self env (wordOps first self t) ∧
        (constW t = false → WOk place self env t) := by
      by_cases ha : t ≤ 5
      · obtain ⟨H, hW⟩ := word_small loaded hsize first hby t h1 ha hwW
        exact ⟨H, fun _ => hW⟩
      · by_cases hb : t ≤ 15
        · rw [Structure.wordOps_mid first self t (by omega) hb]
          refine ⟨holds_nil, fun h => ?_⟩
          rw [constW_true (by omega) hb] at h
          exact absurd h (by decide)
        · obtain ⟨H, hW⟩ := word_sched loaded hsize hz first t (by omega) (by omega) hG.2 hwW
          exact ⟨H, fun _ => hW⟩
    obtain ⟨HW, hWt⟩ := hword
    have hWs : ∀ s, s < t + 1 → s ≤ 61 → constW s = false → WOk place self env s := by
      intro s hs hs61 hc
      rcases Nat.lt_or_ge s t with h | h
      · exact hG.2 s h hs61 hc
      · obtain rfl : s = t := by omega
        exact hWt hc
    have hAcc : match (if 62 ≤ t then none else some (wPlain self t)) with
        | some c => Bd place env c (if constW t then 0 else 2 ^ 32 - 1)
        | none => Bd place env (cell self cZ (rnd t)) (4 * (2 ^ 32 - 1)) := by
      simp only [h62, ↓reduceIte]
      exact wPlain_bd hz hWs t (by omega) (by omega)
    obtain ⟨HR, hE, hA⟩ := round_step_lt loaded hsize hz t h1 hlt hG hAcc hwR
    refine ⟨HW, HR, fun s hs1 hs2 => ?_, hWs⟩
    rcases Nat.lt_or_ge s (t + 1) with h | h
    · exact hG.1 s hs1 (by omega)
    · obtain rfl : s = t + 1 := by omega
      exact ⟨hE, hA⟩

/-- Rounds `1..62` by induction. -/
theorem rounds_1_to_62 (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (first : RegionIndex)
    (hby : ∀ i, i < 24 → ∃ x : ℕ, x < 256 ∧ cv place env (byteCell first i) = (x : F))
    (hG1 : Good place self env 1)
    (hw : ∀ t, 1 ≤ t → t ≤ 62 →
      Wit place self env (wordOps first self t) ∧ Wit place self env (roundOps self t)) :
    ∀ n, n ≤ 62 → Good place self env (n + 1) ∧
      ∀ t, 1 ≤ t → t ≤ n →
        Holds place self env (wordOps first self t) ∧ Holds place self env (roundOps self t) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨hG1, fun t h1 h2 => absurd h2 (by omega)⟩
  | succ n ih =>
    intro hn
    obtain ⟨hG, hH⟩ := ih (by omega)
    obtain ⟨hwW, hwR⟩ := hw (n + 1) (by omega) hn
    obtain ⟨HW, HR, hG'⟩ := step_lt loaded hsize hz first hby (n + 1) (by omega) (by omega) hG hwW hwR
    refine ⟨hG', fun t h1 h2 => ?_⟩
    rcases Nat.lt_or_ge t (n + 1) with h | h
    · exact hH t h1 (by omega)
    · obtain rfl : t = n + 1 := by omega
      exact ⟨HW, HR⟩

/-- Prefix: `zeroUnitOps`, `W[0]`, `E_1`, `A_1`. -/
theorem prefix_step (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (first : RegionIndex)
    (hby : ∀ i, i < 24 → ∃ x : ℕ, x < 256 ∧ cv place env (byteCell first i) = (x : F))
    (hw : Wit place self env (prefixOps first self)) :
    Holds place self env (prefixOps first self) ∧ cv place env (zeroCell self) = 0 ∧
      Good place self env 1 := by
  obtain ⟨wZ, wB, wE, wA⟩ :=
    (Structure.prefixOps_forall (fun op => op.ExtendsWitness place self env) first self).1 hw
  obtain ⟨HZ, hz⟩ := zeroUnit_complete wZ loaded hsize
  have hz' : cv place env (zeroCell self) = ((0 : ℕ) : F) := by rw [hz, Nat.cast_zero]
  obtain ⟨x0, hx0, e0⟩ := hby 0 (by norm_num)
  obtain ⟨x1, hx1, e1⟩ := hby 1 (by norm_num)
  obtain ⟨x2, hx2, e2⟩ := hby 2 (by norm_num)
  obtain ⟨x3, hx3, e3⟩ := hby 3 (by norm_num)
  obtain ⟨HB, vB⟩ := bytesIn_complete wB loaded hsize e0 e1 e2 e3 hx0 hx1 hx2 hx3
  have vB' : cv place env (cell self cZ 4) = _ := vB
  have hlt := II2.Math.bytes_lt hx0 hx1 hx2 hx3
  have hkE : II2.m32 (II2.iv 3 + II2.t1Const) < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hkA : II2.m32 (II2.t1Const + II2.t2Const) < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  obtain ⟨HE, uEP, uESp, uESig⟩ := eUnit_complete wE loaded hsize vB' hz' (by omega)
  have hwp0 : wPlain self 0 = cell self cZ 4 := rfl
  obtain ⟨HA, uAP, uASp, uASig, -⟩ := aUnit_complete wA loaded hsize hz (by rw [hwp0]; exact vB') (by omega)
  refine ⟨(Structure.prefixOps_forall (fun op => op.Constraints place self env.toEnvironment)
    first self).2 ⟨HZ, HB, HE, HA⟩, hz, fun s hs1 hs2 => ?_, fun s hs _ _ => ?_⟩
  · obtain rfl : s = 1 := by omega
    have hE32 : (2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 + 0 +
        m32 (iv 3 + t1Const)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    have hA32 : (2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 +
        m32 (t1Const + t2Const)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, fun h => absurd h (by omega)⟩⟩
    · exact ⟨_, by omega, uEP⟩
    · exact ⟨_, hE32, uESp⟩
    · exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot3_sum_lt hE32 _ _ _), uESig⟩
    · exact ⟨_, by omega, uAP⟩
    · exact ⟨_, II2.Math.spread_le_spreadMask hA32, uASp⟩
    · exact ⟨_, Nat.le_sub_one_of_lt (II2.Math.rot3_sum_lt hA32 _ _ _), uASig⟩
  · obtain rfl : s = 0 := by omega
    refine ⟨⟨_, by omega, vB'⟩, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩

/-- All 8 digest units (`bytesOutOps` for `i ≠ 4`, `bytesOut4Ops` for `i = 4`). -/
theorem digest_step (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) (hz : cv place env (zeroCell self) = 0)
    (hG63 : Good place self env 63)
    (hA64 : Bd place env (cell self cZ (base 64)) (11 * (2 ^ 32 - 1)))
    (hC3 : Bd place env (cell self cZ (rnd 63 + 9)) (9 * (2 ^ 32 - 1)))
    (i : ℕ) (hi : i < 8) (hw : Wit place self env (digestOps self i)) :
    Holds place self env (digestOps self i) := by
  have hiv := II2.Spec.iv_lt i hi
  interval_cases i
  · obtain ⟨n, hn, en⟩ := hA64
    exact bytesOut_complete hw loaded hsize hz en (by omega)
  · obtain ⟨n, hn, en⟩ := (hG63.1 63 (by norm_num) le_rfl).2.p
    exact bytesOut_complete hw loaded hsize hz en (by omega)
  · obtain ⟨n, hn, en⟩ := (hG63.1 62 (by norm_num) (by norm_num)).2.p
    exact bytesOut_complete hw loaded hsize hz en (by omega)
  · obtain ⟨n, hn, en⟩ := (hG63.1 61 (by norm_num) (by norm_num)).2.p
    exact bytesOut_complete hw loaded hsize hz en (by omega)
  · obtain ⟨a, ha, ea⟩ := (hG63.1 60 (by norm_num) (by norm_num)).2.p
    obtain ⟨c, hc, ec⟩ := hC3
    exact bytesOut4_complete hw loaded hsize ea ec (by omega)
  · obtain ⟨n, hn, en⟩ := (hG63.1 63 (by norm_num) le_rfl).1.p
    exact bytesOut_complete hw loaded hsize hz en (by omega)
  · obtain ⟨n, hn, en⟩ := (hG63.1 62 (by norm_num) (by norm_num)).1.p
    exact bytesOut_complete hw loaded hsize hz en (by omega)
  · obtain ⟨n, hn, en⟩ := (hG63.1 61 (by norm_num) (by norm_num)).1.p
    exact bytesOut_complete hw loaded hsize hz en (by omega)

end Assembly

/-! ## The message bytes -/

theorem byte_vals (first : RegionIndex) (env : Placed ProverEnvironment F)
    (bytes : ∀ i : Fin 24, env.env.get II2.cX ((env.place (first + i) + 0 : ℕ)) =
      ((Preimage.privatePrograms[i]).eval ⟨env.place, env.env⟩)[0])
    (hint : SHA256.Spec.Bytes (Preimage.hintMessage env.env.hint)) :
    ∀ i, i < 24 → ∃ x : ℕ, x < 256 ∧ cv env.place env.env (byteCell first i) = (x : F) := by
  intro i hi
  have h1 := hint ⟨i, hi⟩
  rw [II2.Spec.hintMessage_getElem] at h1
  exact ⟨_, h1, (bytes ⟨i, hi⟩).trans (II2.Math.F_natCast_val _).symm⟩

/-! ## The main theorem -/

theorem main_complete (first : RegionIndex) (env : Placed ProverEnvironment F)
    (bytes : ∀ i : Fin 24, env.env.get II2.cX ((env.place (first + i) + 0 : ℕ)) =
      ((Preimage.privatePrograms[i]).eval ⟨env.place, env.env⟩)[0])
    (witnesses : ∀ op ∈ II2.mainOps first (first + 24),
      op.ExtendsWitness env.place (first + 24) env.env)
    (rows : env.env.usableRows = 2040)
    (hint : SHA256.Spec.Bytes (Preimage.hintMessage env.env.hint))
    (loaded : II2.Lookup.TablesLoaded env.env.toEnvironment) :
    (∀ op ∈ II2.mainOps first (first + 24),
      op.Constraints env.place (first + 24) env.env.toEnvironment) ∧
    Interface.extract () first env.toEnvironment = Preimage.hintMessage env.env.hint := by
  have hsize : II2.tableRows.length ≤ env.env.usableRows := by
    rw [II2.Lookup.tableRows_length, rows]; norm_num
  have hby := byte_vals first env bytes hint
  obtain ⟨wPre, wR, wD⟩ := (Structure.mainOps_forall
    (fun op => op.ExtendsWitness env.place (first + 24) env.env) first (first + 24)).1 witnesses
  obtain ⟨HP, hz, hG1⟩ := prefix_step loaded hsize first hby wPre
  obtain ⟨hG63, HR62⟩ := rounds_1_to_62 loaded hsize hz first hby hG1
    (fun t h1 h2 => wR t h1 (by omega)) 62 le_rfl
  obtain ⟨wW63, wR63⟩ := wR 63 (by norm_num) le_rfl
  obtain ⟨HW63, hW63⟩ := word_unred loaded hsize hz first 63 (by norm_num) le_rfl hG63.2 wW63
  obtain ⟨HR63, hA64, hC3⟩ := round_step_63 loaded hsize hz hG63 hW63 wR63
  refine ⟨(Structure.mainOps_forall
    (fun op => op.Constraints env.place (first + 24) env.env.toEnvironment) first (first + 24)).2
    ⟨HP, fun t h1 h2 => ?_, fun i hi => digest_step loaded hsize hz hG63 hA64 hC3 i hi (wD i hi)⟩, ?_⟩
  · rcases Nat.lt_or_ge t 63 with h | h
    · exact HR62 t h1 (by omega)
    · obtain rfl : t = 63 := by omega
      exact ⟨HW63, HR63⟩
  · rw [II2.Spec.extract_eq_ofFn, II2.Spec.hintMessage_eq_ofFn]
    congr 1
    funext i
    exact congrArg ZMod.val (bytes i)

end II2.MainComplete
