import Solution.MidnightSHA256Pareto.Synth
import Solution.MidnightSHA256Pareto.GateEquations
import Solution.MidnightSHA256Pareto.LookupSemantics
import Solution.MidnightSHA256Pareto.SpreadMath

/-! # Completeness of the II2-9fix-3D units (honest prover)

For each unit constructor of `Synth.lean`: if every cell holds the value its witness program
computes (`Wit`), the tables are loaded into enough usable rows, and the unit's inputs are in
range, then every constraint of the unit holds (`Holds`) and its output cells have the stated
values.

Main theorems in `II2.Complete`:
1. `copy_complete`
2. `rowOps_wit`
3. `zeroUnit_complete`
4. `bytesIn_complete`
5. `bytesOut_complete`
6. `bytesOut4_complete`
7. `xorNorm_complete` / `xorNormW_complete`
8. `majNormPos_complete` / `majNormNeg_complete`
9. `eUnit_complete`
10. `aUnit_complete`
11. `wUnit_complete`
-/

set_option linter.unusedSimpArgs false

namespace II2.Complete
open Halo2 Midnight Midnight.Keygen
open Midnight.SHA256 (spread)

section Basics
variable (place : RegionIndex → ℕ) (self : RegionIndex) (env : ProverEnvironment F)

/-- Every operation of `ops` is witnessed by the honest environment. -/
def Wit (ops : List Op) : Prop := ∀ op ∈ ops, op.ExtendsWitness place self env

/-- Every constraint of `ops` holds. -/
def Holds (ops : List Op) : Prop := ∀ op ∈ ops, op.Constraints place self env.toEnvironment

/-- Value of a cell. -/
abbrev cv (c : Cell) : F := AssignedCell.eval place env.toEnvironment c

/-- Value of an optional input cell (`some c` reads `c`; `none` reads the chained `Z(r)`). -/
abbrev optCv (c : Option Cell) (r : ℕ) : F :=
  match c with
  | some cell' => cv place env cell'
  | none => cv place env (cell self cZ r)

/-- The evaluation context of witness programs in the honest environment. -/
abbrev pctx : Witgen.CtxOver F (Placed ProverEnvironment F) := { env := ⟨place, env⟩ }

/-- The 64-bit integer value of a witness expression. -/
abbrev uv (v : U) : ℕ := (v.eval (pctx place env)).toNat

variable {place self env}

@[simp] theorem wit_nil : Wit place self env [] := by simp [Wit]
theorem wit_append {a b : List Op} :
    Wit place self env (a ++ b) ↔ Wit place self env a ∧ Wit place self env b :=
  List.forall_mem_append
theorem wit_cons {op : Op} {ops : List Op} :
    Wit place self env (op :: ops) ↔ op.ExtendsWitness place self env ∧ Wit place self env ops :=
  List.forall_mem_cons

@[simp] theorem holds_nil : Holds place self env [] := by simp [Holds]
theorem holds_append {a b : List Op} :
    Holds place self env (a ++ b) ↔ Holds place self env a ∧ Holds place self env b :=
  List.forall_mem_append
theorem holds_cons {op : Op} {ops : List Op} :
    Holds place self env (op :: ops) ↔
      op.Constraints place self env.toEnvironment ∧ Holds place self env ops :=
  List.forall_mem_cons

/-! ### Reading cells and `RowVals` -/

theorem cv_cell (col : Column .advice) (row : ℕ) :
    cv place env (cell self col row) = env.toEnvironment.advice col ((place self + row : ℕ) : ℤ) :=
  rfl

theorem rowVals_p0 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).p0 =
      cv place env (cell self cP0 row) := rfl

theorem rowVals_x0 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).x0 =
      cv place env (cell self cX row) := rfl

theorem rowVals_x1 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).x1 =
      cv place env (cell self cX (row + 1)) := by
  simp only [II2.Gates.rowValsOf, cv_cell, cX]; congr 1

theorem rowVals_s0 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).s0 =
      cv place env (cell self cS0 row) := rfl

theorem rowVals_p1 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).p1 =
      cv place env (cell self cP1 row) := rfl

theorem rowVals_s1 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).s1 =
      cv place env (cell self cS1 row) := rfl

theorem rowVals_y0 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).y0 =
      cv place env (cell self cY row) := rfl

theorem rowVals_y1 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).y1 =
      cv place env (cell self cY (row + 1)) := by
  simp only [II2.Gates.rowValsOf, cv_cell, cY]; congr 1

theorem rowVals_z0 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).z0 =
      cv place env (cell self cZ row) := rfl

theorem rowVals_z1 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).z1 =
      cv place env (cell self cZ (row + 1)) := by
  simp only [II2.Gates.rowValsOf, cv_cell, cZ]; congr 1

theorem rowVals_t (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).t =
      env.toEnvironment.fixed fTag ((place self + row : ℕ) : ℤ) := rfl

theorem rowVals_m1 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).m1 =
      env.toEnvironment.fixed fM1 ((place self + row : ℕ) : ℤ) := rfl

theorem rowVals_m2 (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).m2 =
      env.toEnvironment.fixed fM2 ((place self + row : ℕ) : ℤ) := rfl

theorem rowVals_kf (row : ℕ) :
    (II2.Gates.rowValsOf env.toEnvironment (place self + row)).kf =
      env.toEnvironment.fixed fK ((place self + row : ℕ) : ℤ) := rfl

/-- Rewrite `rowValsOf` field projections into `cv (cell self col row)` and `fixed` reads. -/
macro "rv_norm" : tactic => `(tactic| simp only [rowVals_p0, rowVals_x0, rowVals_x1, rowVals_s0,
  rowVals_p1, rowVals_s1, rowVals_y0, rowVals_y1, rowVals_z0, rowVals_z1,
  rowVals_t, rowVals_m1, rowVals_m2, rowVals_kf])

/-- Push `Nat` casts through `+`, `*`, `^` and numerals, without evaluating numerals. -/
macro "cast_out" : tactic => `(tactic| simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
  Nat.cast_ofNat])
macro "cast_out" " at " h:ident : tactic => `(tactic| simp only [Nat.cast_add, Nat.cast_mul,
  Nat.cast_pow, Nat.cast_ofNat] at $h:ident)

/-! ### Witness programs -/

theorem nat_cv {col : Column .advice} {row : ℕ} {v : U}
    (h : (nat col row v).ExtendsWitness place self env) :
    cv place env (cell self col row) = (uv place env v : F) := by
  have h' := h
  simp only [nat, RegionOperation.ExtendsWitness] at h'
  rw [SHA256.WitnessIR.eval_program] at h'
  exact h'

theorem fld_cv {col : Column .advice} {row : ℕ} {e : FX}
    (h : (fld col row e).ExtendsWitness place self env) :
    cv place env (cell self col row) = e.eval (pctx place env) := by
  have h' := h
  simp only [fld, RegionOperation.ExtendsWitness] at h'
  rw [Halo2.eval_ofFExpr_zero] at h'
  exact h'

theorem fixF_val {col : Column .fixed} {row : ℕ} {v : F}
    (h : (fixF col row v).ExtendsWitness place self env) :
    env.toEnvironment.fixed col ((place self + row : ℕ) : ℤ) = v := h

theorem fixI_val {col : Column .fixed} {row : ℕ} {v : ℤ}
    (h : (fixI col row v).ExtendsWitness place self env) :
    env.toEnvironment.fixed col ((place self + row : ℕ) : ℤ) = (v : F) := h

theorem fixF_holds {col : Column .fixed} {row : ℕ} {v : F}
    (h : (fixF col row v).ExtendsWitness place self env) :
    (fixF col row v).Constraints place self env.toEnvironment := h

theorem fixI_holds {col : Column .fixed} {row : ℕ} {v : ℤ}
    (h : (fixI col row v).ExtendsWitness place self env) :
    (fixI col row v).Constraints place self env.toEnvironment := h

theorem activation1_holds_iff {row : ℕ} :
    Holds place self env (activation 1 row) ↔
      II2.Gates.R2Holds (II2.Gates.rowValsOf env.toEnvironment (place self + row)) := by
  simp only [II2.Gates.activation1_eq, holds_cons, holds_nil, and_true, II2.Gates.gR2_constraints_iff]

/-! ### Field expressions -/

@[simp] theorem eval_fx (c : Cell) : (fx c).eval (pctx place env) = cv place env c := rfl
@[simp] theorem eval_fc (x : F) : (fc x).eval (pctx place env) = x := rfl
@[simp] theorem eval_fn (n : ℕ) : (fn n).eval (pctx place env) = (n : F) := rfl
@[simp] theorem eval_fadd (a b : FX) :
    (a + b).eval (pctx place env) = a.eval (pctx place env) + b.eval (pctx place env) := rfl
@[simp] theorem eval_fmul (a b : FX) :
    (a * b).eval (pctx place env) = a.eval (pctx place env) * b.eval (pctx place env) := rfl
@[simp] theorem eval_fsub (a b : FX) :
    (fsub a b).eval (pctx place env) = a.eval (pctx place env) - b.eval (pctx place env) := by
  show a.eval (pctx place env) + (-1) * b.eval (pctx place env) = _
  ring

theorem eval_sp2F {y : FX} {n : ℕ} (hy : y.eval (pctx place env) = (n : F)) (hn : n < 4) :
    (sp2F y).eval (pctx place env) = (spread n : F) := by
  simp only [sp2F, eval_fmul, eval_fadd, eval_fc, hy]
  exact II2.Math.sp2_eq hn

theorem eval_bLoF {y : FX} {n : ℕ} (hy : y.eval (pctx place env) = (n : F)) (hn : n < 4) :
    (bLoF y).eval (pctx place env) = ((n % 2 : ℕ) : F) := by
  simp only [bLoF, eval_fmul, eval_fadd, eval_fc, hy]
  have h : (1 : F) / 3 * ((n : F) * ((n : F) + -2) * (2 * (n : F) + -5)) =
      (1 : F) / 3 * ((n : F) * ((n : F) - 2) * (2 * (n : F) - 5)) := by ring
  rw [h]
  exact II2.Math.bLo_eq hn

theorem eval_bHiF {y : FX} {n : ℕ} (hy : y.eval (pctx place env) = (n : F)) (hn : n < 4) :
    (bHiF y).eval (pctx place env) = ((n / 2 : ℕ) : F) := by
  simp only [bHiF, eval_fmul, eval_fsub, eval_fc, hy, eval_bLoF hy hn]
  exact II2.Math.bHi_eq' hn

/-! ### 64-bit integer expressions -/

theorem rd_uv {c : Cell} {n : ℕ} (h : cv place env c = (n : F)) (hn : n < 2 ^ 64) :
    uv place env (rd c) = n := by
  simp only [uv, rd]
  rw [SHA256.WitnessIR.eval_readNat, Halo2.WitgenEnv.readVar_halo2]
  change ZMod.val (cv place env c) % 2 ^ 64 = n
  rw [h, II2.Math.F_val_natCast (hn.trans (by norm_num)), Nat.mod_eq_of_lt hn]

theorem uc_uv {n : ℕ} (hn : n < 2 ^ 64) : uv place env (uc n) = n := by
  simp only [uv, uc, Witgen.U64ExprOver.eval, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt hn

theorem lxor_uv (a b : U) : uv place env (.lxor a b) = uv place env a ^^^ uv place env b := by
  simp only [uv, Witgen.U64ExprOver.eval, UInt64.toNat_xor]

theorem limb_uv (v : U) (o w : ℕ) (ho : o < 64 := by decide) (hw : w < 64 := by decide) :
    uv place env (SHA256.WitnessIR.limb v (o, w)) = uv place env v / 2 ^ o % 2 ^ w := by
  simp only [uv]
  rw [SHA256.WitnessIR.eval_limb _ _ _ ho hw]
  simp only [SHA256.Witness.limb, Nat.shiftRight_eq_div_pow]

theorem limb_uv_of {w : U} {x : ℕ} (hw : uv place env w = x) (o k : ℕ)
    (ho : o < 64 := by decide) (hk : k < 64 := by decide) :
    uv place env (SHA256.WitnessIR.limb w (o, k)) = x / 2 ^ o % 2 ^ k := by
  rw [limb_uv w o k ho hk, hw]

theorem sum_uv (vs : List U) :
    uv place env (SHA256.WitnessIR.sum vs) = (vs.map (uv place env)).sum % 2 ^ 64 :=
  SHA256.WitnessIR.eval_sum _ vs

theorem sum32_uv (vs : List U) :
    uv place env (SHA256.WitnessIR.sum32 vs) = (vs.map (uv place env)).sum % 2 ^ 32 := by
  simp only [uv]
  rw [SHA256.WitnessIR.eval_sum32]
  rfl

theorem carry32_uv (vs : List U) (h : (vs.map (uv place env)).sum < 2 ^ 64) :
    uv place env (SHA256.WitnessIR.carry32 vs) = (vs.map (uv place env)).sum / 2 ^ 32 := by
  simp only [uv]
  rw [SHA256.WitnessIR.eval_carry32 _ _ h]
  rfl

theorem spread32_uv (v : U) (h : uv place env v < 2 ^ 32) :
    uv place env (SHA256.WitnessIR.spread32 v) = spread (uv place env v) := by
  simp only [uv]
  rw [SHA256.WitnessIR.eval_spread32]
  exact SHA256.Witness.spread32_eq_spread _ h

theorem evenBits_uv (v : U) :
    uv place env (SHA256.WitnessIR.evenBits v) = SHA256.Witness.evenBits (uv place env v) :=
  SHA256.WitnessIR.eval_evenBits _ v

theorem oddBits_uv (v : U) :
    uv place env (SHA256.WitnessIR.oddBits v) = SHA256.Witness.oddBits (uv place env v) :=
  SHA256.WitnessIR.eval_oddBits _ v

theorem negateSpread_uv (v : U) :
    uv place env (SHA256.WitnessIR.negateSpread v) =
      SHA256.Witness.negateSpread (uv place env v) :=
  SHA256.WitnessIR.eval_negateSpread _ v

end Basics

/-! ## Arithmetic helpers -/

section Arith

theorem r2F_nat {n : ℕ} (hn : n < 4) : II2.Gates.r2F (n : F) = 0 := by
  unfold II2.Gates.r2F; exact (II2.Math.r2_eq_zero_iff _).2 ⟨n, hn, rfl⟩

theorem sp2_3F_nat {n : ℕ} (hn : n < 4) : II2.Gates.sp2_3F (n : F) = 3 * (spread n : F) := by
  unfold II2.Gates.sp2_3F; exact II2.Math.sp2_3_eq hn

theorem sp2_3_2F_nat {n : ℕ} (hn : n < 4) : II2.Gates.sp2_3_2F (n : F) = 6 * (spread n : F) := by
  unfold II2.Gates.sp2_3_2F; exact II2.Math.sp2_3_2_eq hn

theorem sp2_3_16F_nat {n : ℕ} (hn : n < 4) : II2.Gates.sp2_3_16F (n : F) = 48 * (spread n : F) := by
  unfold II2.Gates.sp2_3_16F; exact II2.Math.sp2_3_16_eq hn

theorem cubLoHiF_nat (cLo cHi : F) {n : ℕ} (hn : n < 4) :
    II2.Gates.cubLoHiF cLo cHi (n : F) = cLo * ((n % 2 : ℕ) : F) + cHi * ((n / 2 : ℕ) : F) :=
  II2.Math.cubLoHiF_eq cLo cHi hn

theorem rowTypes_widths_le {c0 : ℤ} {w0 w1 : ℕ} (h : (c0, w0, w1) ∈ II2.rowTypes) :
    w0 ≤ 10 ∧ w1 ≤ 10 := by
  simp only [II2.rowTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  omega

/-- On a spread word `spread e`, `Witness.negateSpread` equals `spread (not32 e)`. -/
theorem negateSpread_spread (e : ℕ) :
    SHA256.Witness.negateSpread (spread e) = spread (Specs.SHA256.not32 e) := by
  have heven : SHA256.Witness.evenMask = spread (2 ^ 32 - 1) := by
    rw [← II2.Math.spreadMask_eq_spread, II2.Math.spreadMask_eq]; rfl
  rw [SHA256.Witness.negateSpread, heven]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
  · rw [II2.Math.spread_testBit_two_mul, II2.Math.spread_testBit_two_mul,
      II2.Math.spread_testBit_two_mul, ← Nat.testBit_xor]
    rfl
  · rw [II2.Math.spread_testBit_two_mul_add_one, II2.Math.spread_testBit_two_mul_add_one,
      II2.Math.spread_testBit_two_mul_add_one]
    rfl

theorem negateSpread_spread_eq_sub {e : ℕ} (he : e < 2 ^ 32) :
    SHA256.Witness.negateSpread (spread e) = II2.spreadMask - spread e := by
  rw [negateSpread_spread e, ← II2.Math.spreadMask_sub_spread he]

theorem chunk_out {u : ℕ} (h : u < 2 ^ 32) :
    ((u % 2 ^ 10 : ℕ) : F) + II2.p2 10 * ((u / 2 ^ 10 % 2 ^ 10 : ℕ) : F) +
      II2.p2 20 * ((u / 2 ^ 20 % 2 ^ 10 : ℕ) : F) +
      II2.p2 30 * ((u / 2 ^ 30 % 2 ^ 2 : ℕ) : F) = (u : F) := by
  unfold II2.p2
  have e : u % 2 ^ 10 + 2 ^ 10 * (u / 2 ^ 10 % 2 ^ 10) + 2 ^ 20 * (u / 2 ^ 20 % 2 ^ 10) +
      2 ^ 30 * (u / 2 ^ 30 % 2 ^ 2) = u := by omega
  conv_rhs => rw [← e]
  cast_out

end Arith

section Units
variable {place : RegionIndex → ℕ} {self : RegionIndex} {env : ProverEnvironment F}

/-! ## 1. Copy -/

theorem copy_complete {src : Cell} {col : Column .advice} {row : ℕ}
    (hw : Wit place self env (copyOps self src col row)) :
    Holds place self env (copyOps self src col row) ∧
      cv place env (cell self col row) = cv place env src := by
  simp only [copyOps, wit_cons, wit_nil, and_true] at hw
  have hv : cv place env (cell self col row) = cv place env src := by
    have h := hw.1
    simp only [RegionOperation.ExtendsWitness] at h
    rw [Halo2.eval_ofFExpr_zero] at h
    exact h
  refine ⟨?_, hv⟩
  simp only [copyOps, holds_cons, holds_nil, and_true]
  exact ⟨trivial, hv⟩

abbrev optCopyOps (self : RegionIndex) (r : ℕ) (opt : Option Cell) : List Op :=
  match opt with
  | some c => copyOps self c cZ r
  | none => []

theorem optCopy_complete {r : ℕ} {opt : Option Cell} {v : F}
    (hw : Wit place self env (optCopyOps self r opt))
    (hv : optCv place self env opt r = v) :
    Holds place self env (optCopyOps self r opt) ∧
      cv place env (cell self cZ r) = v := by
  cases opt with
  | none => exact ⟨holds_nil, hv⟩
  | some c =>
    obtain ⟨h1, h2⟩ := copy_complete hw
    exact ⟨h1, h2.trans hv⟩

/-! ## 2. Lookup + linear-gate row (`rowOps`) -/

/-- Extract all cell and fixed values from `rowOps`, plus a closure discharging `Holds (rowOps ...)`
once `LinHolds` is proved for that row. -/
theorem rowOps_wit {row w0 w1 : ℕ} {tg m1 m2 : ℤ} {kf : F} {v0 v1 : U} {x0 x1 : ℕ}
    (hrt : (tg, w0, w1) ∈ II2.rowTypes)
    (hwit : Wit place self env (rowOps self row tg m1 m2 kf v0 v1))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (h0 : uv place env v0 = x0) (hx0 : x0 < 2 ^ w0)
    (h1 : uv place env v1 = x1) (hx1 : x1 < 2 ^ w1) :
    (II2.Gates.LinHolds (II2.Gates.rowValsOf env.toEnvironment (place self + row)) →
      Holds place self env (rowOps self row tg m1 m2 kf v0 v1)) ∧
    cv place env (cell self cP0 row) = (x0 : F) ∧
    cv place env (cell self cS0 row) = (spread x0 : F) ∧
    cv place env (cell self cP1 row) = (x1 : F) ∧
    cv place env (cell self cS1 row) = (spread x1 : F) ∧
    env.toEnvironment.fixed fTag ((place self + row : ℕ) : ℤ) = (tg : F) ∧
    env.toEnvironment.fixed fM1 ((place self + row : ℕ) : ℤ) = (m1 : F) ∧
    env.toEnvironment.fixed fM2 ((place self + row : ℕ) : ℤ) = (m2 : F) ∧
    env.toEnvironment.fixed fK ((place self + row : ℕ) : ℤ) = kf := by
  have ⟨hw0, hw1⟩ := rowTypes_widths_le hrt
  have hx0' : x0 < 2 ^ 32 :=
    lt_of_lt_of_le hx0 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hx1' : x1 < 2 ^ 32 :=
    lt_of_lt_of_le hx1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  simp only [rowOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨hP0, hS0, hP1, hS1, hT, hM1, hM2, hK⟩, -⟩ := hwit
  have vP0 : cv place env (cell self cP0 row) = (x0 : F) := by rw [nat_cv hP0, h0]
  have vP1 : cv place env (cell self cP1 row) = (x1 : F) := by rw [nat_cv hP1, h1]
  have r0 := rd_uv vP0 (by omega)
  have r1 := rd_uv vP1 (by omega)
  have vS0 : cv place env (cell self cS0 row) = (spread x0 : F) := by
    rw [nat_cv hS0, spread32_uv _ (by rw [r0]; exact hx0'), r0]
  have vS1 : cv place env (cell self cS1 row) = (spread x1 : F) := by
    rw [nat_cv hS1, spread32_uv _ (by rw [r1]; exact hx1'), r1]
  have vT := fixI_val hT
  have vM1 := fixI_val hM1
  have vM2 := fixI_val hM2
  have vK := fixF_val hK
  refine ⟨fun hLin => ?_, vP0, vS0, vP1, vS1, vT, vM1, vM2, vK⟩
  simp only [rowOps, II2.Gates.activation0_eq, holds_append, holds_cons, holds_nil, and_true]
  have ⟨hl0, hl1⟩ := II2.Lookup.lookups_complete hrt loaded hsize hx0 hx1 vT vP0 vS0 vP1 vS1
  exact ⟨⟨trivial, trivial, trivial, trivial, fixI_holds hT, fixI_holds hM1, fixI_holds hM2,
    fixF_holds hK⟩, (II2.Gates.gLin_constraints_iff place self env.toEnvironment row).2 hLin,
    hl0, hl1⟩

/-! ## 3. Zero unit -/

theorem zeroUnit_complete
    (hwit : Wit place self env (zeroUnitOps self))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows) :
    Holds place self env (zeroUnitOps self) ∧ cv place env (zeroCell self) = 0 := by
  have u0 : uv place env (uc 0) = 0 := uc_uv (by norm_num)
  simp only [zeroUnitOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨hZ1, hcX0⟩, hcX1⟩, hR0⟩ := hwit
  have vZ1 : cv place env (zeroCell self) = 0 := by
    show cv place env (cell self cZ 1) = 0
    rw [nat_cv hZ1, u0, Nat.cast_zero]
  obtain ⟨hcX0h, vX0⟩ := copy_complete hcX0
  obtain ⟨hcX1h, vX1⟩ := copy_complete hcX1
  have hrt : ((10 : ℤ), 10, 10) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, -, -, -, -, vT, vM1, vM2, -⟩ :=
    rowOps_wit hrt hR0 loaded hsize u0 (by norm_num) u0 (by norm_num)
  refine ⟨?_, vZ1⟩
  simp only [zeroUnitOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨trivial, hcX0h⟩, hcX1h⟩, hR0h ?_⟩
  rw [II2.Gates.lin_iff_A3 (by rv_norm; rw [vT]; norm_num)
    (by rv_norm; rw [vM1]; norm_num) (by rv_norm; rw [vM2]; norm_num)]
  rv_norm
  change cv place env (zeroCell self) - (cv place env (cell self cX 0) + cv place env (cell self cX 1)) = 0
  rw [vX0, vX1, vZ1]
  ring

/-! ## 4. Bytes in -/

theorem bytesIn_complete {r : ℕ} {b0 b1 b2 b3 : Cell} {x0 x1 x2 x3 : ℕ}
    (hwit : Wit place self env (bytesInOps self r b0 b1 b2 b3))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (h0 : cv place env b0 = (x0 : F)) (h1 : cv place env b1 = (x1 : F))
    (h2 : cv place env b2 = (x2 : F)) (h3 : cv place env b3 = (x3 : F))
    (hx0 : x0 < 256) (hx1 : x1 < 256) (hx2 : x2 < 256) (hx3 : x3 < 256) :
    Holds place self env (bytesInOps self r b0 b1 b2 b3) ∧
      cv place env (cell self cZ (r + 2)) =
        ((2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 : ℕ) : F) := by
  simp only [bytesInOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hR0⟩, hY1⟩, hc2⟩, hc3⟩, hR1⟩, hZ2⟩ := hwit
  obtain ⟨hc0h, vX0⟩ := copy_complete hc0
  obtain ⟨hc1h, vZ0⟩ := copy_complete hc1
  obtain ⟨hc2h, vX1⟩ := copy_complete hc2
  obtain ⟨hc3h, vZ1⟩ := copy_complete hc3
  rw [h0] at vX0; rw [h1] at vZ0; rw [h2] at vX1; rw [h3] at vZ1
  have h88 : ((8 : ℤ), 8, 8) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, vP00, -, vP10, -, vT0, vM10, vM20, -⟩ := rowOps_wit h88 hR0 loaded hsize
    (rd_uv vX0 (by omega)) (by omega) (rd_uv vZ0 (by omega)) (by omega)
  obtain ⟨hR1h, vP01, -, vP11, -, vT1, vM11, vM21, -⟩ := rowOps_wit h88 hR1 loaded hsize
    (rd_uv vX1 (by omega)) (by omega) (rd_uv vZ1 (by omega)) (by omega)
  have vY1 := fld_cv hY1
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vY1
  have vZ2 := fld_cv hZ2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ2
  have hZ2val : cv place env (cell self cZ (r + 2)) =
      ((2 ^ 24 * x0 + 2 ^ 16 * x1 + 2 ^ 8 * x2 + x3 : ℕ) : F) := by
    rw [vZ2, vY1, vP00, vP10, vP01, vP11]
    unfold II2.p2
    cast_out
    ring
  refine ⟨?_, hZ2val⟩
  simp only [bytesInOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hc0h, hc1h⟩, hR0h ?_⟩, trivial⟩, hc2h⟩, hc3h⟩, hR1h ?_⟩, trivial⟩
  · rw [II2.Gates.lin_iff_Bytes0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    refine ⟨by rw [vX0, vP00, sub_self], by rw [vZ0, vP10, sub_self], by rw [vY1]; ring⟩
  · rw [II2.Gates.lin_iff_Bytes1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (by rv_norm; rw [vM21]; norm_num)]
    rv_norm
    refine ⟨by rw [vX1, vP01, sub_self], by rw [vZ1, vP11, sub_self], by rw [vZ2]; ring⟩

/-! ## 5. Bytes out (inverted carry, 4-row unit) -/

theorem bytesOut_complete {r : ℕ} {src : Cell} {ivVal T : ℕ}
    (hwit : Wit place self env (bytesOutOps self r src ivVal))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hz : cv place env (zeroCell self) = 0)
    (hT : cv place env src = (T : F)) (hb : T + ivVal < 16 * 2 ^ 32) :
    Holds place self env (bytesOutOps self r src ivVal) := by
  simp only [bytesOutOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX0, hZ0⟩, hR0⟩, hY1, hX1, hZ1⟩, hR1⟩, hZ2⟩, hcZero⟩, hR2⟩, hcSrc⟩ := hwit
  have rSrc := rd_uv hT (by omega)
  have uIv := uc_uv (place := place) (env := env) (show ivVal < 2 ^ 64 by omega)
  have u15 := uc_uv (place := place) (env := env) (show 15 < 2 ^ 64 by norm_num)
  have u0 := uc_uv (place := place) (env := env) (show 0 < 2 ^ 64 by norm_num)
  set W := (T + ivVal) % 2 ^ 32 with hWdef
  have hW32 : W < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have htot : uv place env (SHA256.WitnessIR.sum32 [rd src, uc ivVal]) = W := by
    rw [sum32_uv]
    simp only [List.map_cons, List.map_nil, rSrc, uIv, List.sum_cons, List.sum_nil, Nat.add_zero]
    rfl
  have hcar : uv place env (SHA256.WitnessIR.carry32 [rd src, uc ivVal]) =
      (T + ivVal) / 2 ^ 32 := by
    rw [carry32_uv]
    · simp only [List.map_cons, List.map_nil, rSrc, uIv, List.sum_cons, List.sum_nil, Nat.add_zero]
    · simp only [List.map_cons, List.map_nil, rSrc, uIv, List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
  have hinv : uv place env (.lxor (uc 15) (SHA256.WitnessIR.carry32 [rd src, uc ivVal])) =
      15 ^^^ ((T + ivVal) / 2 ^ 32) := by
    rw [lxor_uv, u15, hcar]
  have vX0 : cv place env (cell self cX r) = (SHA256.Spec.wordByte W 0 : F) := by
    rw [nat_cv hX0, limb_uv_of htot 24 8, II2.Math.wordByte_zero]; norm_num
  have vZ0 : cv place env (cell self cZ r) = (SHA256.Spec.wordByte W 1 : F) := by
    rw [nat_cv hZ0, limb_uv_of htot 16 8, II2.Math.wordByte_one]; norm_num
  have vX1 : cv place env (cell self cX (r + 1)) = (SHA256.Spec.wordByte W 2 : F) := by
    rw [nat_cv hX1, limb_uv_of htot 8 8, II2.Math.wordByte_two]; norm_num
  have vZ1 : cv place env (cell self cZ (r + 1)) = (SHA256.Spec.wordByte W 3 : F) := by
    rw [nat_cv hZ1, limb_uv_of htot 0 8, II2.Math.wordByte_three]
    simp only [pow_zero, Nat.div_one]; norm_num
  have w0 := SHA256.Spec.wordByte_lt W 0
  have w1 := SHA256.Spec.wordByte_lt W 1
  have w2 := SHA256.Spec.wordByte_lt W 2
  have w3 := SHA256.Spec.wordByte_lt W 3
  have h88 : ((8 : ℤ), 8, 8) ∈ II2.rowTypes := by decide
  have h04 : ((0 : ℤ), 0, 4) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, vP00, -, vP10, -, vT0, vM10, vM20, -⟩ := rowOps_wit h88 hR0 loaded hsize
    (rd_uv vX0 (by omega)) (by omega) (rd_uv vZ0 (by omega)) (by omega)
  obtain ⟨hR1h, vP01, -, vP11, -, vT1, vM11, vM21, -⟩ := rowOps_wit h88 hR1 loaded hsize
    (rd_uv vX1 (by omega)) (by omega) (rd_uv vZ1 (by omega)) (by omega)
  have hcar16 : (T + ivVal) / 2 ^ 32 < 16 := by omega
  obtain ⟨hR2h, -, -, vP12, -, vT2, vM12, vM22, vK2⟩ := rowOps_wit h04 hR2 loaded hsize
    u0 (by norm_num) hinv (by have := II2.Math.fifteen_xor_lt hcar16; omega)
  have vY1 := fld_cv hY1
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vY1
  have vZ2 := fld_cv hZ2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ2
  obtain ⟨hcZeroh, vX2⟩ := copy_complete hcZero
  obtain ⟨hcSrch, vZ3⟩ := copy_complete hcSrc
  rw [hz] at vX2
  rw [hT] at vZ3
  have hZ2W : cv place env (cell self cZ (r + 2)) = (W : F) := by
    rw [vZ2, vY1, vP00, vP10, vP01, vP11]
    have hbW := II2.Math.bytes_of_word hW32
    conv_rhs => rw [← hbW]
    unfold II2.p2
    cast_out
    ring
  simp only [bytesOutOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, hR0h ?_⟩, trivial, trivial, trivial⟩, hR1h ?_⟩, trivial⟩,
    hcZeroh⟩, hR2h ?_⟩, hcSrch⟩
  · rw [II2.Gates.lin_iff_Bytes0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    refine ⟨by rw [vX0, vP00, sub_self], by rw [vZ0, vP10, sub_self], by rw [vY1]; ring⟩
  · rw [II2.Gates.lin_iff_Bytes1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (by rv_norm; rw [vM21]; norm_num)]
    rv_norm
    refine ⟨by rw [vX1, vP01, sub_self], by rw [vZ1, vP11, sub_self], by rw [vZ2]; ring⟩
  · rw [II2.Gates.lin_iff_EA0 (by rv_norm; rw [vT2]; norm_num)
      (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
    rv_norm
    rw [vZ3, vX2, hZ2W, vK2, vP12]
    have hinvEq := II2.Math.invCarry_complete hcar16
    linear_combination hinvEq

/-! ## 6. Bytes out for H[4] (forward EA0 + Bytes-0/1, 5-row unit) -/

theorem bytesOut4_complete {r : ℕ} {addCell srcCell : Cell} {ivVal A S : ℕ}
    (hwit : Wit place self env (bytesOut4Ops self r addCell srcCell ivVal))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hA : cv place env addCell = (A : F)) (hS : cv place env srcCell = (S : F))
    (hb : A + S + ivVal < 16 * 2 ^ 32) :
    Holds place self env (bytesOut4Ops self r addCell srcCell ivVal) := by
  simp only [bytesOut4Ops, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨hcAdd, hcSrc⟩, hR0⟩, hZ1, hX2, hZ2⟩, hR2⟩, hY3, hX3, hZ3⟩, hR3⟩, hcZ4⟩ := hwit
  obtain ⟨hcAddh, vX0⟩ := copy_complete hcAdd
  obtain ⟨hcSrch, vZ0⟩ := copy_complete hcSrc
  rw [hA] at vX0; rw [hS] at vZ0
  have rX0 := rd_uv vX0 (by omega)
  have rZ0 := rd_uv vZ0 (by omega)
  have uIv := uc_uv (place := place) (env := env) (show ivVal < 2 ^ 64 by omega)
  have u0 := uc_uv (place := place) (env := env) (show 0 < 2 ^ 64 by norm_num)
  set W := (A + S + ivVal) % 2 ^ 32 with hWdef
  have hW32 : W < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  have hcar : uv place env (SHA256.WitnessIR.carry32
      [rd (cell self cX r), rd (cell self cZ r), uc ivVal]) = (A + S + ivVal) / 2 ^ 32 := by
    rw [carry32_uv]
    · simp only [List.map_cons, List.map_nil, rX0, rZ0, uIv, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      congr 1; omega
    · simp only [List.map_cons, List.map_nil, rX0, rZ0, uIv, List.sum_cons, List.sum_nil,
        Nat.add_zero]
      omega
  have vZ1 : cv place env (cell self cZ (r + 1)) = (W : F) := by
    rw [nat_cv hZ1, sum32_uv]
    simp only [List.map_cons, List.map_nil, rX0, rZ0, uIv, List.sum_cons, List.sum_nil, Nat.add_zero]
    congr 1; omega
  have rZ1 := rd_uv vZ1 (by omega)
  have vX2 : cv place env (cell self cX (r + 2)) = (SHA256.Spec.wordByte W 0 : F) := by
    rw [nat_cv hX2, limb_uv_of rZ1 24 8, II2.Math.wordByte_zero]; norm_num
  have vZ2 : cv place env (cell self cZ (r + 2)) = (SHA256.Spec.wordByte W 1 : F) := by
    rw [nat_cv hZ2, limb_uv_of rZ1 16 8, II2.Math.wordByte_one]; norm_num
  have vX3 : cv place env (cell self cX (r + 3)) = (SHA256.Spec.wordByte W 2 : F) := by
    rw [nat_cv hX3, limb_uv_of rZ1 8 8, II2.Math.wordByte_two]; norm_num
  have vZ3 : cv place env (cell self cZ (r + 3)) = (SHA256.Spec.wordByte W 3 : F) := by
    rw [nat_cv hZ3, limb_uv_of rZ1 0 8, II2.Math.wordByte_three]
    simp only [pow_zero, Nat.div_one]; norm_num
  have w0 := SHA256.Spec.wordByte_lt W 0
  have w1 := SHA256.Spec.wordByte_lt W 1
  have w2 := SHA256.Spec.wordByte_lt W 2
  have w3 := SHA256.Spec.wordByte_lt W 3
  have h04 : ((0 : ℤ), 0, 4) ∈ II2.rowTypes := by decide
  have h88 : ((8 : ℤ), 8, 8) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, -, -, vP10, -, vT0, vM10, vM20, vK0⟩ := rowOps_wit h04 hR0 loaded hsize
    u0 (by norm_num) hcar (by omega)
  obtain ⟨hR2h, vP02, -, vP12, -, vT2, vM12, vM22, -⟩ := rowOps_wit h88 hR2 loaded hsize
    (rd_uv vX2 (by omega)) (by omega) (rd_uv vZ2 (by omega)) (by omega)
  obtain ⟨hR3h, vP03, -, vP13, -, vT3, vM13, vM23, -⟩ := rowOps_wit h88 hR3 loaded hsize
    (rd_uv vX3 (by omega)) (by omega) (rd_uv vZ3 (by omega)) (by omega)
  have vY3 := fld_cv hY3
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vY3
  obtain ⟨hcZ4h, vZ4⟩ := copy_complete hcZ4
  rw [vZ1] at vZ4
  simp only [bytesOut4Ops, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨hcAddh, hcSrch⟩, hR0h ?_⟩, trivial, trivial, trivial⟩, hR2h ?_⟩,
    trivial, trivial, trivial⟩, hR3h ?_⟩, hcZ4h⟩
  · rw [II2.Gates.lin_iff_EA0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    rw [vZ1, vX0, vZ0, vK0, vP10]
    have hdiv : A + S + ivVal = W + 2 ^ 32 * ((A + S + ivVal) / 2 ^ 32) := by omega
    have hF := congrArg (fun n : ℕ => (n : F)) hdiv
    unfold II2.p2
    cast_out at hF
    linear_combination -hF
  · rw [II2.Gates.lin_iff_Bytes0 (by rv_norm; rw [vT2]; norm_num)
      (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
    rv_norm
    refine ⟨by rw [vX2, vP02, sub_self], by rw [vZ2, vP12, sub_self], by rw [vY3]; ring⟩
  · rw [II2.Gates.lin_iff_Bytes1 (by rv_norm; rw [vT3]; norm_num)
      (by rv_norm; rw [vM13]; norm_num) (by rv_norm; rw [vM23]; norm_num)]
    rv_norm
    refine ⟨by rw [vX3, vP03, sub_self], by rw [vZ3, vP13, sub_self], ?_⟩
    rw [vZ4, vY3, vP02, vP12, vP03, vP13]
    have hF := congrArg (fun n : ℕ => (n : F)) (II2.Math.bytes_of_word hW32)
    unfold II2.p2
    cast_out at hF
    linear_combination -hF

/-! ## 7. Xor normalisation (`xorNormOps`) -/

/-- Shared prefix proof for `xorNormOps` (rows `r` and `r + 1`), returning the accumulated values
at `r + 2` together with all constraints before `tailOps`. -/
private theorem xorNorm_body {r : ℕ} {accIn : Option Cell} {add1 sIn : Cell}
    {kf : ℕ} {beforeW : Bool} {A0 A1 : F} {S : ℕ}
    (hwit : Wit place self env (xorNormOps self r accIn add1 sIn kf beforeW))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hAcc : optCv place self env accIn r = A0)
    (hAdd1 : cv place env add1 = A1)
    (hS : cv place env sIn = (S : F)) (hSlt : S < 2 ^ 64) :
    let Uv := SHA256.Witness.evenBits S
    let Vv := SHA256.Witness.oddBits S
    let tailOps :=
      if beforeW then
        let tot : List U := [rd (cell self cZ r), rd (cell self cX (r + 1)),
          SHA256.WitnessIR.evenBits (rd (cell self cX (r + 2))), uc kf]
        rowOps self (r + 2) 10 0 1 (kf : F)
          (SHA256.WitnessIR.limb (SHA256.WitnessIR.evenBits (rd (cell self cX (r + 2)))) (0, 10))
          (SHA256.WitnessIR.limb (SHA256.WitnessIR.oddBits (rd (cell self cX (r + 2)))) (0, 10)) ++
        [nat cY (r + 3) (SHA256.WitnessIR.carry32 tot), nat cZ (r + 3) (SHA256.WitnessIR.sum32 tot)]
      else
        rowOps self (r + 2) 10 1 1 (kf : F)
          (SHA256.WitnessIR.limb (SHA256.WitnessIR.evenBits (rd (cell self cX (r + 2)))) (0, 10))
          (SHA256.WitnessIR.limb (SHA256.WitnessIR.oddBits (rd (cell self cX (r + 2)))) (0, 10)) ++
        [fld cZ (r + 3) (fx (cell self cZ (r + 2)) + fx (cell self cP0 (r + 2)) + fn kf)]
    Wit place self env tailOps ∧
    (Holds place self env tailOps → Holds place self env (xorNormOps self r accIn add1 sIn kf beforeW)) ∧
    cv place env (cell self cZ r) = A0 ∧
    cv place env (cell self cX (r + 1)) = A1 ∧
    cv place env (cell self cX (r + 2)) = (S : F) ∧
    uv place env (SHA256.WitnessIR.evenBits (rd (cell self cX (r + 2)))) = Uv ∧
    uv place env (SHA256.WitnessIR.oddBits (rd (cell self cX (r + 2)))) = Vv ∧
    II2.p4 10 * cv place env (cell self cY (r + 2)) +
      (spread (Uv % 2 ^ 10) : F) + 2 * (spread (Vv % 2 ^ 10) : F) = (S : F) ∧
    cv place env (cell self cZ (r + 2)) + ((Uv % 2 ^ 10 : ℕ) : F) = A0 + A1 + (Uv : F) := by
  dsimp only
  simp only [xorNormOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hAccW, hcAdd1⟩, hcS⟩, hX0, hY0⟩, hR0⟩, hA1⟩, hY1, hZ1⟩, hR1⟩, hY2, hZ2⟩, hTailW⟩ := hwit
  obtain ⟨hAccH, vZ0⟩ := optCopy_complete hAccW hAcc
  obtain ⟨hcAdd1h, vX1⟩ := copy_complete hcAdd1
  obtain ⟨hcSh, vX2⟩ := copy_complete hcS
  rw [hAdd1] at vX1
  rw [hS] at vX2
  have rX2 := rd_uv vX2 hSlt
  set Uv := SHA256.Witness.evenBits S
  set Vv := SHA256.Witness.oddBits S
  have hU32 : Uv < 2 ^ 32 := II2.Math.evenBits_lt32 S
  have hV32 : Vv < 2 ^ 32 := II2.Math.oddBits_lt32 S
  have hu : uv place env (SHA256.WitnessIR.evenBits (rd (cell self cX (r + 2)))) = Uv := by
    rw [evenBits_uv, rX2]
  have hv : uv place env (SHA256.WitnessIR.oddBits (rd (cell self cX (r + 2)))) = Vv := by
    rw [oddBits_uv, rX2]
  have vX0 : cv place env (cell self cX r) = ((Uv / 2 ^ 30 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hX0, limb_uv_of hu 30 2]
  have vY0 : cv place env (cell self cY r) = ((Vv / 2 ^ 30 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hY0, limb_uv_of hv 30 2]
  have hu3 : Uv / 2 ^ 30 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have hv3 : Vv / 2 ^ 30 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have h10 : ((10 : ℤ), 10, 10) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, vP00, vS00, vP10, vS10, vT0, vM10, vM20, vK0⟩ := rowOps_wit h10 hR0 loaded hsize
    (limb_uv_of hu 20 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of hv 20 10) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hR1h, vP01, vS01, vP11, vS11, vT1, vM11, vM21, vK1⟩ := rowOps_wit h10 hR1 loaded hsize
    (limb_uv_of hu 10 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of hv 10 10) (Nat.mod_lt _ (by norm_num))
  have vY1 := fld_cv hY1
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vY1
  rw [eval_sp2F (by simp [vX0]) hu3, eval_sp2F (by simp [vY0]) hv3] at vY1
  have vZ1 := fld_cv hZ1
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vZ1
  have vY2 := fld_cv hY2
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vY2
  have vZ2 := fld_cv hZ2
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vZ2
  have hHorner : II2.p4 10 * cv place env (cell self cY (r + 2)) +
      (spread (Uv % 2 ^ 10) : F) + 2 * (spread (Vv % 2 ^ 10) : F) = (S : F) := by
    rw [vY2, vY1, vS00, vS10, vS01, vS11]
    have hh := II2.Math.norm_horner_field
      (Nat.mod_lt Uv (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Uv / 2 ^ 10) (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Uv / 2 ^ 20) (show 0 < 2 ^ 10 by norm_num)) hu3
      (Nat.mod_lt Vv (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Vv / 2 ^ 10) (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Vv / 2 ^ 20) (show 0 < 2 ^ 10 by norm_num)) hv3
    have hUrec : Uv % 2 ^ 10 + 2 ^ 10 * (Uv / 2 ^ 10 % 2 ^ 10) +
        2 ^ 20 * (Uv / 2 ^ 20 % 2 ^ 10) + 2 ^ 30 * (Uv / 2 ^ 30 % 2 ^ 2) = Uv := by omega
    have hVrec : Vv % 2 ^ 10 + 2 ^ 10 * (Vv / 2 ^ 10 % 2 ^ 10) +
        2 ^ 20 * (Vv / 2 ^ 20 % 2 ^ 10) + 2 ^ 30 * (Vv / 2 ^ 30 % 2 ^ 2) = Vv := by omega
    rw [hUrec, hVrec, II2.Math.spread_evenBits_add_oddBits hSlt] at hh
    unfold II2.p4
    linear_combination hh
  have hZ2eq : cv place env (cell self cZ (r + 2)) + ((Uv % 2 ^ 10 : ℕ) : F) =
      A0 + A1 + (Uv : F) := by
    rw [vZ2, vZ1, vZ0, vX1, vX0, vP00, vP01]
    have hc := chunk_out hU32
    linear_combination hc
  refine ⟨hTailW, fun hTailH => ?_, vZ0, vX1, vX2, hu, hv, hHorner, hZ2eq⟩
  simp only [xorNormOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hAccH, hcAdd1h⟩, hcSh⟩, trivial, trivial⟩, hR0h ?_⟩, ?_⟩,
    trivial, trivial⟩, hR1h ?_⟩, trivial, trivial⟩, hTailH⟩
  · exact II2.Gates.lin_holds_Norm0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)
  · rw [activation1_holds_iff, II2.Gates.r2_iff_Norm0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    refine ⟨by rw [vX0]; exact r2F_nat hu3, by rw [vY0]; exact r2F_nat hv3, ?_, ?_⟩
    · rw [vY1, vX0, vY0, sp2_3F_nat hu3, sp2_3_2F_nat hv3]; ring
    · rw [vZ1, vK0]; ring
  · rw [II2.Gates.lin_iff_Norm1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (Or.inl (by rv_norm; rw [vM21]; norm_num))]
    rv_norm
    refine ⟨?_, ?_⟩
    · rw [vY2, vM21]; push_cast; ring
    · rw [vZ2, vK1]; ring

/-- `xorNormOps` with `beforeW = false`: holds and writes `A0 + A1 + evenBits S + kf` to `Z(r+3)`. -/
theorem xorNorm_complete {r : ℕ} {accIn : Option Cell} {add1 sIn : Cell}
    {kf : ℕ} {A0 A1 : F} {S : ℕ}
    (hwit : Wit place self env (xorNormOps self r accIn add1 sIn kf false))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hAcc : optCv place self env accIn r = A0)
    (hAdd1 : cv place env add1 = A1)
    (hS : cv place env sIn = (S : F)) (hSlt : S < 2 ^ 64) :
    Holds place self env (xorNormOps self r accIn add1 sIn kf false) ∧
      cv place env (cell self cZ (r + 3)) =
        A0 + A1 + (SHA256.Witness.evenBits S : F) + (kf : F) := by
  obtain ⟨hTailW, hBodyH, -, -, vX2, hu, hv, hHorner, hZ2eq⟩ :=
    xorNorm_body hwit loaded hsize hAcc hAdd1 hS hSlt
  simp only [Bool.false_eq_true, ↓reduceIte, wit_append, wit_cons, wit_nil, and_true] at hTailW
  obtain ⟨hR2, hZ3⟩ := hTailW
  have h10 : ((10 : ℤ), 10, 10) ∈ II2.rowTypes := by decide
  obtain ⟨hR2h, vP02, vS02, -, vS12, vT2, vM12, vM22, vK2⟩ := rowOps_wit h10 hR2 loaded hsize
    (limb_uv_of hu 0 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of hv 0 10) (Nat.mod_lt _ (by norm_num))
  simp only [pow_zero, Nat.div_one] at vP02 vS02 vS12
  have vZ3 := fld_cv hZ3
  simp only [eval_fadd, eval_fx, eval_fn] at vZ3
  have hZ3val : cv place env (cell self cZ (r + 3)) =
      A0 + A1 + (SHA256.Witness.evenBits S : F) + (kf : F) := by
    rw [vZ3, vP02, hZ2eq]
  refine ⟨hBodyH ?_, hZ3val⟩
  simp only [Bool.false_eq_true, ↓reduceIte, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨hR2h ?_, trivial⟩
  rw [II2.Gates.lin_iff_Xor2 (by rv_norm; rw [vT2]; norm_num)
    (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
  rv_norm
  refine ⟨?_, ?_⟩
  · rw [vS02, vS12, vX2]; linear_combination hHorner
  · rw [vZ3, vK2]; ring

/-- `xorNormOps` with `beforeW = true`: holds and writes `sum32` to `Z(r+3)` and `carry32` to `Y(r+3)`. -/
theorem xorNormW_complete {r : ℕ} {accIn : Option Cell} {add1 sIn : Cell}
    {kf A0 A1 S : ℕ}
    (hwit : Wit place self env (xorNormOps self r accIn add1 sIn kf true))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hAcc : optCv place self env accIn r = (A0 : F))
    (hAdd1 : cv place env add1 = (A1 : F))
    (hS : cv place env sIn = (S : F)) (hSlt : S < 2 ^ 64)
    (hSumLt : A0 + A1 + SHA256.Witness.evenBits S + kf < 2 ^ 64) :
    Holds place self env (xorNormOps self r accIn add1 sIn kf true) ∧
      cv place env (cell self cZ (r + 3)) =
        (((A0 + A1 + SHA256.Witness.evenBits S + kf) % 2 ^ 32 : ℕ) : F) ∧
      cv place env (cell self cY (r + 3)) =
        (((A0 + A1 + SHA256.Witness.evenBits S + kf) / 2 ^ 32 : ℕ) : F) := by
  obtain ⟨hTailW, hBodyH, vZ0, vX1, vX2, hu, hv, hHorner, hZ2eq⟩ :=
    xorNorm_body hwit loaded hsize hAcc hAdd1 hS hSlt
  simp only [↓reduceIte, wit_append, wit_cons, wit_nil, and_true] at hTailW
  obtain ⟨hR2, hY3, hZ3⟩ := hTailW
  have h10 : ((10 : ℤ), 10, 10) ∈ II2.rowTypes := by decide
  obtain ⟨hR2h, vP02, vS02, -, vS12, vT2, vM12, vM22, vK2⟩ := rowOps_wit h10 hR2 loaded hsize
    (limb_uv_of hu 0 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of hv 0 10) (Nat.mod_lt _ (by norm_num))
  simp only [pow_zero, Nat.div_one] at vP02 vS02 vS12
  have rZ0 := rd_uv vZ0 (by omega)
  have rX1 := rd_uv vX1 (by omega)
  have ukf := uc_uv (place := place) (env := env) (show kf < 2 ^ 64 by omega)
  set T := A0 + A1 + SHA256.Witness.evenBits S + kf
  have htotList : ([rd (cell self cZ r), rd (cell self cX (r + 1)),
      SHA256.WitnessIR.evenBits (rd (cell self cX (r + 2))), uc kf].map (uv place env)).sum = T := by
    simp only [List.map_cons, List.map_nil, rZ0, rX1, hu, ukf, List.sum_cons, List.sum_nil,
      Nat.add_zero]
    omega
  have vY3 : cv place env (cell self cY (r + 3)) = ((T / 2 ^ 32 : ℕ) : F) := by
    rw [nat_cv hY3, carry32_uv _ (by rw [htotList]; exact hSumLt), htotList]
  have vZ3 : cv place env (cell self cZ (r + 3)) = ((T % 2 ^ 32 : ℕ) : F) := by
    rw [nat_cv hZ3, sum32_uv, htotList]
  refine ⟨hBodyH ?_, vZ3, vY3⟩
  simp only [↓reduceIte, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨hR2h ?_, trivial, trivial⟩
  rw [II2.Gates.lin_iff_Xor2W (by rv_norm; rw [vT2]; norm_num)
    (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
  rv_norm
  refine ⟨?_, ?_⟩
  · rw [vS02, vS12, vX2]; linear_combination hHorner
  · rw [vZ3, vY3, vK2]
    have hdiv : T = T % 2 ^ 32 + 2 ^ 32 * (T / 2 ^ 32) := by omega
    have hF := congrArg (fun n : ℕ => (n : F)) hdiv
    have hTcast : (T : F) = (A0 : F) + (A1 : F) + (SHA256.Witness.evenBits S : F) + (kf : F) := by
      simp only [T]; cast_out
    unfold II2.p2
    cast_out at hF
    rw [← vP02] at hZ2eq
    linear_combination -hF + hTcast - hZ2eq

/-! ## 8. Maj/Ch normalisation (`majNormOps`) -/

/-- Shared proof for `majNormOps` parameterized by `neg1 : Bool` and the target natural `S`
evaluated by the witness sum. -/
private theorem majNorm_core {r : ℕ} {s1 s2 : Cell} {kfExtra : ℕ} {neg1 : Bool} {S : ℕ}
    (hwit : Wit place self env (majNormOps self r s1 s2 kfExtra neg1))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hSlt : S < 2 ^ 64)
    (hS_uv : uv place env (if neg1 then
        SHA256.WitnessIR.sum [SHA256.WitnessIR.negateSpread (rd (cell self cX (r + 1))),
          rd (cell self cX (r + 2)), uc kfExtra]
      else
        SHA256.WitnessIR.sum [rd (cell self cX (r + 1)), rd (cell self cX (r + 2)), uc kfExtra]) = S)
    (hS_field : (S : F) - (if neg1 then (-1 : F) else 1) * cv place env s1 - cv place env s2 -
      (if neg1 then ((II2.spreadMask + kfExtra : ℕ) : F) else (kfExtra : F)) = 0) :
    Holds place self env (majNormOps self r s1 s2 kfExtra neg1) ∧
      cv place env (cell self cZ (r + 3)) =
        cv place env (cell self cZ r) + (SHA256.Witness.oddBits S : F) := by
  simp only [majNormOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hX0, hY0⟩, hR0⟩, hA1⟩, hY1, hZ1⟩, hR1⟩, hY2, hZ2⟩, hR2⟩, hZ3⟩ := hwit
  obtain ⟨hc1h, vX1⟩ := copy_complete hc1
  obtain ⟨hc2h, vX2⟩ := copy_complete hc2
  set Uv := SHA256.Witness.evenBits S
  set Vv := SHA256.Witness.oddBits S
  have hU32 : Uv < 2 ^ 32 := II2.Math.evenBits_lt32 S
  have hV32 : Vv < 2 ^ 32 := II2.Math.oddBits_lt32 S
  set sExpr : U := if neg1 then
      SHA256.WitnessIR.sum [SHA256.WitnessIR.negateSpread (rd (cell self cX (r + 1))),
        rd (cell self cX (r + 2)), uc kfExtra]
    else
      SHA256.WitnessIR.sum [rd (cell self cX (r + 1)), rd (cell self cX (r + 2)), uc kfExtra]
  have hu : uv place env (SHA256.WitnessIR.evenBits sExpr) = Uv := by
    rw [evenBits_uv, hS_uv]
  have hv : uv place env (SHA256.WitnessIR.oddBits sExpr) = Vv := by
    rw [oddBits_uv, hS_uv]
  have vX0 : cv place env (cell self cX r) = ((Uv / 2 ^ 30 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hX0, limb_uv_of hu 30 2]
  have vY0 : cv place env (cell self cY r) = ((Vv / 2 ^ 30 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hY0, limb_uv_of hv 30 2]
  have hu3 : Uv / 2 ^ 30 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have hv3 : Vv / 2 ^ 30 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have h10 : ((10 : ℤ), 10, 10) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, vP00, vS00, vP10, vS10, vT0, vM10, vM20, vK0⟩ := rowOps_wit h10 hR0 loaded hsize
    (limb_uv_of hu 20 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of hv 20 10) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hR1h, vP01, vS01, vP11, vS11, vT1, vM11, vM21, vK1⟩ := rowOps_wit h10 hR1 loaded hsize
    (limb_uv_of hu 10 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of hv 10 10) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hR2h, vP02, vS02, vP12, vS12, vT2, vM12, vM22, vK2⟩ := rowOps_wit h10 hR2 loaded hsize
    (limb_uv_of hu 0 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of hv 0 10) (Nat.mod_lt _ (by norm_num))
  simp only [pow_zero, Nat.div_one] at vP02 vS02 vP12 vS12
  have vY1 := fld_cv hY1
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vY1
  rw [eval_sp2F (by simp [vX0]) hu3, eval_sp2F (by simp [vY0]) hv3] at vY1
  have vZ1 := fld_cv hZ1
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vZ1
  have vY2 := fld_cv hY2
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vY2
  have vZ2 := fld_cv hZ2
  simp only [eval_fadd, eval_fmul, eval_fc, eval_fx] at vZ2
  have vZ3 := fld_cv hZ3
  simp only [eval_fadd, eval_fx] at vZ3
  have hZ3val : cv place env (cell self cZ (r + 3)) =
      cv place env (cell self cZ r) + (Vv : F) := by
    rw [vZ3, vZ2, vZ1, vY0, vP10, vP11, vP12]
    have hc := chunk_out hV32
    linear_combination hc
  refine ⟨?_, hZ3val⟩
  simp only [majNormOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hc1h, hc2h⟩, trivial, trivial⟩, hR0h ?_⟩, ?_⟩,
    trivial, trivial⟩, hR1h ?_⟩, trivial, trivial⟩, hR2h ?_⟩, trivial⟩
  · exact II2.Gates.lin_holds_Norm0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)
  · rw [activation1_holds_iff, II2.Gates.r2_iff_Norm0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    refine ⟨by rw [vX0]; exact r2F_nat hu3, by rw [vY0]; exact r2F_nat hv3, ?_, ?_⟩
    · rw [vY1, vX0, vY0, sp2_3F_nat hu3, sp2_3_2F_nat hv3]; ring
    · rw [vZ1, vK0]; ring
  · have hm2 : (II2.Gates.rowValsOf env.toEnvironment (place self + (r + 1))).m2 = 0 ∨
        (II2.Gates.rowValsOf env.toEnvironment (place self + (r + 1))).m2 = 1 ∨
        (II2.Gates.rowValsOf env.toEnvironment (place self + (r + 1))).m2 = -1 := by
      rv_norm; rw [vM21]; cases neg1 <;> simp
    rw [II2.Gates.lin_iff_Norm1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) hm2]
    rv_norm
    refine ⟨?_, ?_⟩
    · rw [vY2, vM21]; cases neg1 <;> simp <;> ring
    · rw [vZ2, vK1]; ring
  · rw [II2.Gates.lin_iff_Maj2 (by rv_norm; rw [vT2]; norm_num)
      (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
    rv_norm
    refine ⟨?_, by rw [vZ3]; ring⟩
    rw [vY2, vY1, vS00, vS10, vS01, vS11, vS02, vS12, vX1, vX2, vK2]
    have hh := II2.Math.norm_horner_field
      (Nat.mod_lt Uv (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Uv / 2 ^ 10) (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Uv / 2 ^ 20) (show 0 < 2 ^ 10 by norm_num)) hu3
      (Nat.mod_lt Vv (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Vv / 2 ^ 10) (show 0 < 2 ^ 10 by norm_num))
      (Nat.mod_lt (Vv / 2 ^ 20) (show 0 < 2 ^ 10 by norm_num)) hv3
    have hUrec : Uv % 2 ^ 10 + 2 ^ 10 * (Uv / 2 ^ 10 % 2 ^ 10) +
        2 ^ 20 * (Uv / 2 ^ 20 % 2 ^ 10) + 2 ^ 30 * (Uv / 2 ^ 30 % 2 ^ 2) = Uv := by omega
    have hVrec : Vv % 2 ^ 10 + 2 ^ 10 * (Vv / 2 ^ 10 % 2 ^ 10) +
        2 ^ 20 * (Vv / 2 ^ 20 % 2 ^ 10) + 2 ^ 30 * (Vv / 2 ^ 30 % 2 ^ 2) = Vv := by omega
    rw [hUrec, hVrec, II2.Math.spread_evenBits_add_oddBits hSlt] at hh
    have hinv := II2.Math.p4_mul_inv 10
    unfold II2.p4 at hinv ⊢
    linear_combination hh + hS_field - (if neg1 then (-1 : F) else 1) * cv place env s1 * hinv

/-- `majNormOps` with `neg1 = false`: `sTot = S1 + S2 + kfExtra`. -/
theorem majNormPos_complete {r : ℕ} {s1 s2 : Cell} {kfExtra S1 S2 : ℕ}
    (hwit : Wit place self env (majNormOps self r s1 s2 kfExtra false))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hs1 : cv place env s1 = (S1 : F)) (hs2 : cv place env s2 = (S2 : F))
    (hSlt : S1 + S2 + kfExtra < 2 ^ 64) :
    Holds place self env (majNormOps self r s1 s2 kfExtra false) ∧
      cv place env (cell self cZ (r + 3)) =
        cv place env (cell self cZ r) + (SHA256.Witness.oddBits (S1 + S2 + kfExtra) : F) := by
  have hwit' := hwit
  simp only [majNormOps, wit_append, wit_cons, wit_nil, and_true] at hwit'
  have vX1 : cv place env (cell self cX (r + 1)) = (S1 : F) :=
    (copy_complete hwit'.1.1.1.1.1.1.1.1.1).2.trans hs1
  have vX2 : cv place env (cell self cX (r + 2)) = (S2 : F) :=
    (copy_complete hwit'.1.1.1.1.1.1.1.1.2).2.trans hs2
  have rX1 := rd_uv vX1 (by omega)
  have rX2 := rd_uv vX2 (by omega)
  have ukf := uc_uv (place := place) (env := env) (show kfExtra < 2 ^ 64 by omega)
  apply majNorm_core hwit loaded hsize hSlt
  · simp only [Bool.false_eq_true, ↓reduceIte, sum_uv, List.map_cons, List.map_nil,
      rX1, rX2, ukf, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · simp only [Bool.false_eq_true, ↓reduceIte, hs1, hs2]
    cast_out; ring

/-- `majNormOps` with `neg1 = true`: `s1 = spread e` (`e < 2^32`),
`sTot = (spreadMask - spread e) + S2 + kfExtra`. -/
theorem majNormNeg_complete {r : ℕ} {s1 s2 : Cell} {kfExtra e S2 : ℕ}
    (hwit : Wit place self env (majNormOps self r s1 s2 kfExtra true))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (he : e < 2 ^ 32) (hs1 : cv place env s1 = (spread e : F))
    (hs2 : cv place env s2 = (S2 : F))
    (hSlt : (II2.spreadMask - spread e) + S2 + kfExtra < 2 ^ 64) :
    Holds place self env (majNormOps self r s1 s2 kfExtra true) ∧
      cv place env (cell self cZ (r + 3)) =
        cv place env (cell self cZ r) +
          (SHA256.Witness.oddBits ((II2.spreadMask - spread e) + S2 + kfExtra) : F) := by
  have hwit' := hwit
  simp only [majNormOps, wit_append, wit_cons, wit_nil, and_true] at hwit'
  have vX1 : cv place env (cell self cX (r + 1)) = (spread e : F) :=
    (copy_complete hwit'.1.1.1.1.1.1.1.1.1).2.trans hs1
  have vX2 : cv place env (cell self cX (r + 2)) = (S2 : F) :=
    (copy_complete hwit'.1.1.1.1.1.1.1.1.2).2.trans hs2
  have hle : spread e ≤ II2.spreadMask := II2.Math.spread_le_spreadMask he
  have hsp64 : spread e < 2 ^ 64 := by
    have := II2.Math.spreadMask_eq; omega
  have rX1 := rd_uv vX1 hsp64
  have rX2 := rd_uv vX2 (by omega)
  have ukf := uc_uv (place := place) (env := env) (show kfExtra < 2 ^ 64 by omega)
  apply majNorm_core hwit loaded hsize hSlt
  · simp only [↓reduceIte, sum_uv, List.map_cons, List.map_nil, negateSpread_uv,
      rX1, rX2, ukf, negateSpread_spread_eq_sub he, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  · simp only [↓reduceIte, hs1, hs2]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub hle, Nat.cast_add]
    ring

/-! ## 9. E unit (`eUnitOps`) -/

theorem eUnit_complete {r : ℕ} {zIn : Option Cell} {xIn : Cell} {kf T D : ℕ}
    (hwit : Wit place self env (eUnitOps self r zIn xIn kf))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hT : optCv place self env zIn r = (T : F))
    (hD : cv place env xIn = (D : F))
    (hb : T + D + kf < 16 * 2 ^ 32) :
    let E : ℕ := (T + D + kf) % 2 ^ 32
    Holds place self env (eUnitOps self r zIn xIn kf) ∧
      cv place env (cell self cZ (r + 1)) = (E : F) ∧
      cv place env (cell self cX (r + 3)) = (spread E : F) ∧
      cv place env (cell self cZ (r + 3)) =
        ((spread (rotRight32 E 6) + spread (rotRight32 E 11) + spread (rotRight32 E 25) : ℕ) : F) := by
  dsimp only
  set E : ℕ := (T + D + kf) % 2 ^ 32 with hEdef
  have hE32 : E < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  simp only [eUnitOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hZinW, hcX⟩, hR0⟩, hZ1, hX1, hY1⟩, hR1⟩, hA1⟩, hX2, hY2, hZ2⟩, hR2⟩, hX3, hZ3⟩ := hwit
  obtain ⟨hZinH, vZ0⟩ := optCopy_complete hZinW hT
  obtain ⟨hcXh, vX0⟩ := copy_complete hcX
  rw [hD] at vX0
  have rX0 := rd_uv vX0 (by omega)
  have rZ0 := rd_uv vZ0 (by omega)
  have ukf := uc_uv (place := place) (env := env) (show kf < 2 ^ 64 by omega)
  have u0 := uc_uv (place := place) (env := env) (show 0 < 2 ^ 64 by norm_num)
  have htotList : ([rd (cell self cX r), rd (cell self cZ r), uc kf].map (uv place env)).sum =
      D + T + kf := by
    simp only [List.map_cons, List.map_nil, rX0, rZ0, ukf, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  have hcar : uv place env (SHA256.WitnessIR.carry32
      [rd (cell self cX r), rd (cell self cZ r), uc kf]) = (T + D + kf) / 2 ^ 32 := by
    rw [carry32_uv _ (by rw [htotList]; omega), htotList]
    congr 1; omega
  have vZ1 : cv place env (cell self cZ (r + 1)) = (E : F) := by
    rw [nat_cv hZ1, sum32_uv, htotList]
    congr 1; omega
  have rZ1 := rd_uv vZ1 (by omega)
  have vX1 : cv place env (cell self cX (r + 1)) = ((E / 2 ^ 21 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hX1, limb_uv_of rZ1 21 2]
  have vY1 : cv place env (cell self cY (r + 1)) = ((E / 2 ^ 23 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hY1, limb_uv_of rZ1 23 2]
  have h04 : ((0 : ℤ), 0, 4) ∈ II2.rowTypes := by decide
  have h65 : ((6 : ℤ), 6, 5) ∈ II2.rowTypes := by decide
  have h710 : ((7 : ℤ), 7, 10) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, -, -, vP10, -, vT0, vM10, vM20, vK0⟩ := rowOps_wit h04 hR0 loaded hsize
    u0 (by norm_num) hcar (by omega)
  obtain ⟨hR1h, vP01, vS01, vP11, vS11, vT1, vM11, vM21, -⟩ := rowOps_wit h65 hR1 loaded hsize
    (limb_uv_of rZ1 0 6) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of rZ1 6 5) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hR2h, vP02, vS02, vP12, vS12, vT2, vM12, vM22, -⟩ := rowOps_wit h710 hR2 loaded hsize
    (limb_uv_of rZ1 25 7) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of rZ1 11 10) (Nat.mod_lt _ (by norm_num))
  simp only [pow_zero, Nat.div_one] at vP01 vS01
  have b0 := Nat.mod_lt E (show 0 < 2 ^ 6 by norm_num)
  have b1 := Nat.mod_lt (E / 2 ^ 6) (show 0 < 2 ^ 5 by norm_num)
  have b2 := Nat.mod_lt (E / 2 ^ 11) (show 0 < 2 ^ 10 by norm_num)
  have b2a : E / 2 ^ 21 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have b2b : E / 2 ^ 23 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have b4 := Nat.mod_lt (E / 2 ^ 25) (show 0 < 2 ^ 7 by norm_num)
  have vX2 := fld_cv hX2
  simp only [eval_fsub, eval_fadd, eval_fmul, eval_fx, eval_fc] at vX2
  have vY2 := fld_cv hY2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vY2
  rw [eval_sp2F (by simp [vX1]) b2a, eval_sp2F (by simp [vY1]) b2b] at vY2
  have vZ2 := fld_cv hZ2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ2
  rw [eval_sp2F (by simp [vX1]) b2a, eval_sp2F (by simp [vY1]) b2b] at vZ2
  have vX3 := fld_cv hX3
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vX3
  have vZ3 := fld_cv hZ3
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ3
  have hrec := II2.Math.eLayout_recompose hE32
  have hX3E : cv place env (cell self cX (r + 3)) = (spread E : F) := by
    have h := II2.Math.spread_eWord_field b0 b1 b2 b2a b2b (e4 := E / 2 ^ 25 % 2 ^ 7)
    rw [hrec] at h
    rw [vX3, vY2, vS01, vS11, vS02, vS12]
    unfold II2.p4
    linear_combination h
  have hZ3E : cv place env (cell self cZ (r + 3)) =
      ((spread (rotRight32 E 6) + spread (rotRight32 E 11) + spread (rotRight32 E 25) : ℕ) : F) := by
    have h := II2.Math.sigma1E_field b0 b1 b2 b2a b2b b4
    rw [hrec] at h
    rw [vZ3, vZ2, vS01, vS11, vS02, vS12]
    linear_combination h
  refine ⟨?_, vZ1, hX3E, hZ3E⟩
  simp only [eUnitOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨hZinH, hcXh⟩, hR0h ?_⟩, trivial, trivial, trivial⟩, hR1h ?_⟩, ?_⟩,
    trivial, trivial, trivial⟩, hR2h ?_⟩, trivial, trivial⟩
  · rw [II2.Gates.lin_iff_EA0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    rw [vZ1, vX0, vZ0, vK0, vP10]
    have hdiv : T + D + kf = E + 2 ^ 32 * ((T + D + kf) / 2 ^ 32) := by omega
    have hF := congrArg (fun n : ℕ => (n : F)) hdiv
    unfold II2.p2
    cast_out at hF
    linear_combination -hF
  · exact II2.Gates.lin_holds_E1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (by rv_norm; rw [vM21]; norm_num)
  · rw [activation1_holds_iff, II2.Gates.r2_iff_E1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (by rv_norm; rw [vM21]; norm_num)]
    rv_norm
    refine ⟨by rw [vX1]; exact r2F_nat b2a, by rw [vY1]; exact r2F_nat b2b, ?_, ?_, ?_⟩
    · rw [vX2]; unfold II2.p2; ring
    · rw [vY2, vX1, vY1, sp2_3F_nat b2a, sp2_3_16F_nat b2b]; unfold II2.p4; ring
    · rw [vZ2, vX1, vY1, sp2_3F_nat b2a, sp2_3_16F_nat b2b, II2.Math.wE_23]; ring
  · rw [II2.Gates.lin_iff_E2 (by rv_norm; rw [vT2]; norm_num)
      (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
    rv_norm
    refine ⟨?_, by rw [vX3]; ring, by rw [vZ3]; ring⟩
    rw [vX2, vZ1, vP01, vP11, vX1, vY1, vP02, vP12]
    have hF := congrArg (fun n : ℕ => (n : F)) hrec
    unfold II2.p2
    cast_out at hF
    linear_combination -hF

/-! ## 10. A unit (`aUnitOps`) -/

abbrev aPairOps (self : RegionIndex) (r : ℕ) (prevSp : Option Cell) : List Op :=
  match prevSp with
  | none => []
  | some prev =>
    rowOps self (r + 3) 10 1 (-1) 0 (uc 0) (uc 0) ++
    copyOps self prev cX (r + 4) ++
    [fld cZ (r + 4) (fx (cell self cX (r + 3)) + fx (cell self cX (r + 4)))]

private theorem aPair_complete {r A : ℕ} {prevSp : Option Cell}
    (hwit : Wit place self env (aPairOps self r prevSp))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hX3A : cv place env (cell self cX (r + 3)) = (spread A : F)) :
    Holds place self env (aPairOps self r prevSp) ∧
    (∀ prev, prevSp = some prev →
      cv place env (cell self cZ (r + 4)) = (spread A : F) + cv place env prev) := by
  cases prevSp with
  | none => exact ⟨holds_nil, fun _ h => absurd h (by simp)⟩
  | some prev =>
    simp only [wit_append, wit_cons, wit_nil, and_true] at hwit
    obtain ⟨⟨hR3, hcPrev⟩, hZ4⟩ := hwit
    have h10 : ((10 : ℤ), 10, 10) ∈ II2.rowTypes := by decide
    have u0 := uc_uv (place := place) (env := env) (show 0 < 2 ^ 64 by norm_num)
    obtain ⟨hR3h, -, -, -, -, vT3, vM13, vM23, -⟩ := rowOps_wit h10 hR3 loaded hsize
      u0 (by norm_num) u0 (by norm_num)
    obtain ⟨hcPrevh, vX4⟩ := copy_complete hcPrev
    have vZ4 := fld_cv hZ4
    simp only [eval_fadd, eval_fx] at vZ4
    refine ⟨?_, fun prev' hp => ?_⟩
    · simp only [holds_append, holds_cons, holds_nil, and_true]
      refine ⟨⟨hR3h ?_, hcPrevh⟩, trivial⟩
      rw [II2.Gates.lin_iff_A3 (by rv_norm; rw [vT3]; norm_num)
        (by rv_norm; rw [vM13]; norm_num) (by rv_norm; rw [vM23]; norm_num)]
      rv_norm
      rw [vZ4]; ring
    · cases hp
      rw [vZ4, hX3A, vX4]

theorem aUnit_complete {r : ℕ} {zIn prevSp : Option Cell} {kf T : ℕ}
    (hwit : Wit place self env (aUnitOps self r zIn kf prevSp))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hz : cv place env (zeroCell self) = 0)
    (hT : optCv place self env zIn r = (T : F))
    (hb : T + kf < 16 * 2 ^ 32) :
    let A : ℕ := (T + kf) % 2 ^ 32
    Holds place self env (aUnitOps self r zIn kf prevSp) ∧
      cv place env (cell self cZ (r + 1)) = (A : F) ∧
      cv place env (cell self cX (r + 3)) = (spread A : F) ∧
      cv place env (cell self cZ (r + 3)) =
        ((spread (rotRight32 A 2) + spread (rotRight32 A 13) + spread (rotRight32 A 22) : ℕ) : F) ∧
      (∀ prev, prevSp = some prev →
        cv place env (cell self cZ (r + 4)) = (spread A : F) + cv place env prev) := by
  dsimp only
  set A : ℕ := (T + kf) % 2 ^ 32 with hAdef
  have hA32 : A < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
  simp only [aUnitOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hZinW, hcZero⟩, hR0⟩, hZ1, hX1, hY1⟩, hR1⟩, hA1⟩, hX2, hY2, hZ2⟩, hR2⟩,
    hX3, hZ3⟩, hPairW⟩ := hwit
  obtain ⟨hZinH, vZ0⟩ := optCopy_complete hZinW hT
  obtain ⟨hcZeroh, vX0⟩ := copy_complete hcZero
  rw [hz] at vX0
  have rX0 : uv place env (rd (cell self cX r)) = 0 := rd_uv (by rw [vX0, Nat.cast_zero]) (by norm_num)
  have rZ0 := rd_uv vZ0 (by omega)
  have ukf := uc_uv (place := place) (env := env) (show kf < 2 ^ 64 by omega)
  have u0 := uc_uv (place := place) (env := env) (show 0 < 2 ^ 64 by norm_num)
  have htotList : ([rd (cell self cX r), rd (cell self cZ r), uc kf].map (uv place env)).sum =
      T + kf := by
    simp only [List.map_cons, List.map_nil, rX0, rZ0, ukf, List.sum_cons, List.sum_nil,
      Nat.zero_add, Nat.add_zero]
  have hcar : uv place env (SHA256.WitnessIR.carry32
      [rd (cell self cX r), rd (cell self cZ r), uc kf]) = (T + kf) / 2 ^ 32 := by
    rw [carry32_uv _ (by rw [htotList]; omega), htotList]
  have vZ1 : cv place env (cell self cZ (r + 1)) = (A : F) := by
    rw [nat_cv hZ1, sum32_uv, htotList]
  have rZ1 := rd_uv vZ1 (by omega)
  have vX1 : cv place env (cell self cX (r + 1)) = ((A % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hX1, limb_uv_of rZ1 0 2]; simp only [pow_zero, Nat.div_one]
  have vY1 : cv place env (cell self cY (r + 1)) = ((A / 2 ^ 12 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hY1, limb_uv_of rZ1 12 2]
  have h04 : ((0 : ℤ), 0, 4) ∈ II2.rowTypes := by decide
  have h10 : ((10 : ℤ), 10, 10) ∈ II2.rowTypes := by decide
  have h88 : ((8 : ℤ), 8, 8) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, -, -, vP10, -, vT0, vM10, vM20, vK0⟩ := rowOps_wit h04 hR0 loaded hsize
    u0 (by norm_num) hcar (by omega)
  obtain ⟨hR1h, vP01, vS01, vP11, vS11, vT1, vM11, vM21, -⟩ := rowOps_wit h10 hR1 loaded hsize
    (limb_uv_of rZ1 2 10) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of rZ1 22 10) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hR2h, vP02, vS02, -, -, vT2, vM12, vM22, -⟩ := rowOps_wit h88 hR2 loaded hsize
    (limb_uv_of rZ1 14 8) (Nat.mod_lt _ (by norm_num))
    u0 (by norm_num)
  have b0 : A % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have b1 := Nat.mod_lt (A / 2 ^ 2) (show 0 < 2 ^ 10 by norm_num)
  have b12 : A / 2 ^ 12 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have b3 := Nat.mod_lt (A / 2 ^ 14) (show 0 < 2 ^ 8 by norm_num)
  have b4 := Nat.mod_lt (A / 2 ^ 22) (show 0 < 2 ^ 10 by norm_num)
  have vX2 := fld_cv hX2
  simp only [eval_fsub, eval_fadd, eval_fmul, eval_fx, eval_fc] at vX2
  have vY2 := fld_cv hY2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vY2
  rw [eval_sp2F (by simp [vX1]) b0, eval_sp2F (by simp [vY1]) b12] at vY2
  have vZ2 := fld_cv hZ2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ2
  rw [eval_sp2F (by simp [vX1]) b0, eval_bLoF (by simp [vY1]) b12,
    eval_bHiF (by simp [vY1]) b12] at vZ2
  have vX3 := fld_cv hX3
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vX3
  have vZ3 := fld_cv hZ3
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ3
  have hrec := II2.Math.aLayout_recompose hA32
  have hX3A : cv place env (cell self cX (r + 3)) = (spread A : F) := by
    have h := II2.Math.spread_aWord_field b0 b1 b12 b3 (a4 := A / 2 ^ 22 % 2 ^ 10)
    rw [hrec] at h
    rw [vX3, vY2, vS01, vS11, vS02]
    unfold II2.p4
    linear_combination h
  have hZ3A : cv place env (cell self cZ (r + 3)) =
      ((spread (rotRight32 A 2) + spread (rotRight32 A 13) + spread (rotRight32 A 22) : ℕ) : F) := by
    have h := II2.Math.sigma0A_field_bits b0 b1 b12 b3 b4
    rw [hrec] at h
    rw [vZ3, vZ2, vS01, vS11, vS02]
    linear_combination h
  obtain ⟨hPairH, hPairV⟩ := aPair_complete hPairW loaded hsize hX3A
  refine ⟨?_, vZ1, hX3A, hZ3A, hPairV⟩
  simp only [aUnitOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hZinH, hcZeroh⟩, hR0h ?_⟩, trivial, trivial, trivial⟩, hR1h ?_⟩, ?_⟩,
    trivial, trivial, trivial⟩, hR2h ?_⟩, trivial, trivial⟩, hPairH⟩
  · rw [II2.Gates.lin_iff_EA0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    rw [vZ1, vX0, vZ0, vK0, vP10]
    have hdiv : T + kf = A + 2 ^ 32 * ((T + kf) / 2 ^ 32) := by omega
    have hF := congrArg (fun n : ℕ => (n : F)) hdiv
    unfold II2.p2
    cast_out at hF
    linear_combination -hF
  · exact II2.Gates.lin_holds_A1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (by rv_norm; rw [vM21]; norm_num)
  · rw [activation1_holds_iff, II2.Gates.r2_iff_A1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (by rv_norm; rw [vM21]; norm_num)]
    rv_norm
    refine ⟨by rw [vX1]; exact r2F_nat b0, by rw [vY1]; exact r2F_nat b12, ?_, ?_, ?_⟩
    · rw [vX2]; ring
    · rw [vY2, vX1, vY1, sp2_3F_nat b0, sp2_3F_nat b12]; ring
    · rw [vZ2, vX1, vY1, sp2_3F_nat b0, cubLoHiF_nat _ _ b12]; ring
  · rw [II2.Gates.lin_iff_A2 (by rv_norm; rw [vT2]; norm_num)
      (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
    rv_norm
    refine ⟨?_, by rw [vX3]; ring, by rw [vZ3]; ring⟩
    rw [vX2, vZ1, vX1, vP01, vY1, vP11, vP02]
    have hF := congrArg (fun n : ℕ => (n : F)) hrec
    unfold II2.p2
    cast_out at hF
    linear_combination -hF

/-! ## 11. W unit (`wUnitOps`) -/

theorem wUnit_complete {r W : ℕ} {carryZero : Bool}
    (hwit : Wit place self env (wUnitOps self r carryZero))
    (loaded : II2.Lookup.TablesLoaded env.toEnvironment)
    (hsize : II2.tableRows.length ≤ env.usableRows)
    (hW : cv place env (cell self cZ r) = (W : F)) (hW32 : W < 2 ^ 32)
    (hCarry : carryZero = false → ∃ c : ℕ, c < 4 ∧ cv place env (cell self cY r) = (c : F)) :
    Holds place self env (wUnitOps self r carryZero) ∧
      cv place env (cell self cX (r + 3)) =
        ((spread (rotRight32 W 7) + spread (rotRight32 W 18) + spread (W / 2 ^ 3) : ℕ) : F) ∧
      cv place env (cell self cZ (r + 3)) =
        ((spread (rotRight32 W 17) + spread (rotRight32 W 19) + spread (W / 2 ^ 10) : ℕ) : F) := by
  simp only [wUnitOps, wit_append, wit_cons, wit_nil, and_true] at hwit
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hX0, hY0W⟩, hR0⟩, hA1⟩, hX1, hY1, hZ1⟩, hR1⟩, hX2, hY2, hZ2⟩, hR2⟩, hX3, hZ3⟩ := hwit
  have ⟨hY0H, hR2Y0⟩ :
      Holds place self env (if carryZero then [nat cY r (uc 0)] else []) ∧
      II2.Gates.r2F (cv place env (cell self cY r)) = 0 := by
    cases carryZero with
    | true =>
      simp only [↓reduceIte, wit_cons, wit_nil, and_true] at hY0W
      have vY0 : cv place env (cell self cY r) = ((0 : ℕ) : F) := by
        rw [nat_cv hY0W, uc_uv (by norm_num)]
      refine ⟨by simp [holds_cons, holds_nil, nat, RegionOperation.Constraints], ?_⟩
      rw [vY0]; exact r2F_nat (by norm_num)
    | false =>
      obtain ⟨c, hc4, hcv⟩ := hCarry rfl
      refine ⟨by simp, ?_⟩
      rw [hcv]; exact r2F_nat hc4
  have rZ0 := rd_uv hW (by omega)
  have vX0 : cv place env (cell self cX r) = ((W / 2 ^ 17 % 2 ^ 2 : ℕ) : F) := by
    rw [nat_cv hX0, limb_uv_of rZ0 17 2]
  have h34 : ((3 : ℤ), 3, 4) ∈ II2.rowTypes := by decide
  have h47 : ((4 : ℤ), 3, 7) ∈ II2.rowTypes := by decide
  have h57 : ((5 : ℤ), 6, 7) ∈ II2.rowTypes := by decide
  obtain ⟨hR0h, vP00, vS00, vP10, vS10, vT0, vM10, vM20, -⟩ := rowOps_wit h34 hR0 loaded hsize
    (limb_uv_of rZ0 0 3) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of rZ0 3 4) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hR1h, vP01, vS01, vP11, vS11, vT1, vM11, vM21, -⟩ := rowOps_wit h47 hR1 loaded hsize
    (limb_uv_of rZ0 7 3) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of rZ0 10 7) (Nat.mod_lt _ (by norm_num))
  obtain ⟨hR2h, vP02, vS02, vP12, vS12, vT2, vM12, vM22, -⟩ := rowOps_wit h57 hR2 loaded hsize
    (limb_uv_of rZ0 19 6) (Nat.mod_lt _ (by norm_num))
    (limb_uv_of rZ0 25 7) (Nat.mod_lt _ (by norm_num))
  simp only [pow_zero, Nat.div_one] at vP00 vS00
  have b0 := Nat.mod_lt W (show 0 < 2 ^ 3 by norm_num)
  have b1 := Nat.mod_lt (W / 2 ^ 3) (show 0 < 2 ^ 4 by norm_num)
  have b2 := Nat.mod_lt (W / 2 ^ 7) (show 0 < 2 ^ 3 by norm_num)
  have b3 := Nat.mod_lt (W / 2 ^ 10) (show 0 < 2 ^ 7 by norm_num)
  have b4 : W / 2 ^ 17 % 2 ^ 2 < 4 := Nat.mod_lt _ (by norm_num)
  have b5 := Nat.mod_lt (W / 2 ^ 19) (show 0 < 2 ^ 6 by norm_num)
  have b6 := Nat.mod_lt (W / 2 ^ 25) (show 0 < 2 ^ 7 by norm_num)
  have vX1 := fld_cv hX1
  simp only [eval_fsub, eval_fadd, eval_fmul, eval_fx, eval_fc] at vX1
  have vY1 := fld_cv hY1
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vY1
  rw [eval_bLoF (by simp [vX0]) b4, eval_bHiF (by simp [vX0]) b4] at vY1
  have vZ1 := fld_cv hZ1
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ1
  rw [eval_bLoF (by simp [vX0]) b4, eval_bHiF (by simp [vX0]) b4] at vZ1
  have vX2 := fld_cv hX2
  simp only [eval_fsub, eval_fadd, eval_fmul, eval_fx, eval_fc] at vX2
  have vY2 := fld_cv hY2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vY2
  have vZ2 := fld_cv hZ2
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ2
  have vX3 := fld_cv hX3
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vX3
  have vZ3 := fld_cv hZ3
  simp only [eval_fadd, eval_fmul, eval_fx, eval_fc] at vZ3
  have hrec := II2.Math.wLayout_recompose hW32
  have hX3W : cv place env (cell self cX (r + 3)) =
      ((spread (rotRight32 W 7) + spread (rotRight32 W 18) + spread (W / 2 ^ 3) : ℕ) : F) := by
    have h := II2.Math.sigma0W_field_bits b0 b1 b2 b3 b4 b5 b6
    rw [hrec] at h
    rw [vX3, vY2, vY1, vS00, vS10, vS01, vS11, vS02, vS12]
    linear_combination h
  have hZ3W : cv place env (cell self cZ (r + 3)) =
      ((spread (rotRight32 W 17) + spread (rotRight32 W 19) + spread (W / 2 ^ 10) : ℕ) : F) := by
    have h := II2.Math.sigma1W_field_bits b0 b1 b2 b3 b4 b5 b6
    rw [hrec] at h
    rw [vZ3, vZ2, vZ1, vS00, vS10, vS01, vS11, vS02, vS12]
    linear_combination h
  refine ⟨?_, hX3W, hZ3W⟩
  simp only [wUnitOps, holds_append, holds_cons, holds_nil, and_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨trivial, hY0H⟩, hR0h ?_⟩, ?_⟩, trivial, trivial, trivial⟩, hR1h ?_⟩,
    trivial, trivial, trivial⟩, hR2h ?_⟩, trivial, trivial⟩
  · exact II2.Gates.lin_holds_W0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)
  · rw [activation1_holds_iff, II2.Gates.r2_iff_W0 (by rv_norm; rw [vT0]; norm_num)
      (by rv_norm; rw [vM10]; norm_num) (by rv_norm; rw [vM20]; norm_num)]
    rv_norm
    refine ⟨by rw [vX0]; exact r2F_nat b4, hR2Y0, by rw [vX1]; ring, ?_, ?_⟩
    · rw [vY1, vX0, cubLoHiF_nat _ _ b4]; ring
    · rw [vZ1, vX0, cubLoHiF_nat _ _ b4]; ring
  · rw [II2.Gates.lin_iff_W1 (by rv_norm; rw [vT1]; norm_num)
      (by rv_norm; rw [vM11]; norm_num) (by rv_norm; rw [vM21]; norm_num)]
    rv_norm
    refine ⟨by rw [vX2]; unfold II2.p2; ring, by rw [vY2]; ring, by rw [vZ2]; ring⟩
  · rw [II2.Gates.lin_iff_W2 (by rv_norm; rw [vT2]; norm_num)
      (by rv_norm; rw [vM12]; norm_num) (by rv_norm; rw [vM22]; norm_num)]
    rv_norm
    refine ⟨?_, by rw [vX3]; ring, by rw [vZ3]; ring⟩
    rw [vX2, vX1, hW, vP00, vP10, vX0, vP01, vP11, vP02, vP12]
    have hF := congrArg (fun n : ℕ => (n : F)) hrec
    unfold II2.p2
    cast_out at hF
    linear_combination -hF

end Units

end II2.Complete
