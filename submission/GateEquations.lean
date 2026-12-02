import Solution.MidnightSHA256Pareto.LookupSemantics

/-! # Field equations for the two II2 custom gates (`gateR2` and `gateLin`)

Proves:
- Exact identification of `cleanGates` (`gR2` on selector 1, `gLin` on complex selector 0)
- `activation 0 row = [.enableGate gLin row, .enableLookup lookup0 [⟨0, false⟩] row, .enableLookup lookup1 [⟨0, false⟩] row]`
- `activation 1 row = [.enableGate gR2 row]`
- Per-mode `↔` characterizations for all 16 mode families (4 `qR2` modes + 12 `qL` modes),
  and trivial satisfaction of `gateLin` on the 4 `qR2` modes. -/
namespace II2.Gates
open Halo2 Midnight Midnight.Keygen II2 II2.Lookup

set_option linter.unusedSimpArgs false

abbrev aq (c : Nat) (r : Int) : E := .var (.advice ⟨c⟩ r)
abbrev fq (c : Nat) (r : Int) : E := .var (.fixed ⟨c⟩ r)

/-! ## Field-level helper polynomials -/

def sp2_3F (y : F) : F := y * (y * (9 - (y + y)) - 4)
def sp2_3_2F (y : F) : F := y * (y * (18 - 4 * y) - 8)
def sp2_3_16F (y : F) : F := y * (y * (144 - 32 * y) - 64)
def r2F (y : F) : F := y * (y - 1) * (y - 2) * (y - 3)
def cubLoHiF (cLo cHi y : F) : F :=
  let halfHi : F := cHi / 2
  let eff : F := (cLo - halfHi) / 3
  y * (y * (2 * eff * y + -(9 * eff)) + (10 * eff + halfHi))

section EvalHelpers
variable (v : Halo2.Query → F)

@[simp] theorem eval_const_e (c : F) : (Expression.const c).eval v = c := rfl
@[simp] theorem eval_mul_e (a b : E) : (Expression.mul a b).eval v = a.eval v * b.eval v := rfl
@[simp] theorem eval_add_e (a b : E) : (Expression.add a b).eval v = a.eval v + b.eval v := rfl
@[simp] theorem eval_sub' (a b : E) : (a - b).eval v = a.eval v - b.eval v := by
  show (Expression.add a (Expression.mul (Expression.const (-1)) b)).eval v = _
  simp only [Expression.eval]; ring
@[simp] theorem eval_neg' (a : E) : (-a).eval v = -(a.eval v) := by
  show (Expression.mul (Expression.const (-1)) a).eval v = _
  simp only [Expression.eval]; ring
@[simp] theorem eval_add' (a b : E) : (a + b).eval v = a.eval v + b.eval v := rfl
@[simp] theorem eval_mul' (a b : E) : (a * b).eval v = a.eval v * b.eval v := rfl
@[simp] theorem eval_sc (c : F) (e : E) : (sc c e).eval v = c * e.eval v := rfl
@[simp] theorem eval_cst (c : F) : (cst c).eval v = c := rfl

theorem eval_smulNat (n : Nat) (e : E) : (smulNat n e).eval v = (n : F) * e.eval v := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [smulNat, cst, Expression.eval]
    | 1 => simp [smulNat]
    | k + 2 =>
      unfold smulNat
      by_cases he : (k + 2) % 2 = 0
      · simp only [he, beq_self_eq_true, ↓reduceIte, eval_add']
        rw [ih ((k + 2) / 2) (by omega)]
        have h2 : (2 : F) * (((k + 2) / 2 : Nat) : F) = ((k + 2 : Nat) : F) := by
          have hnat : 2 * ((k + 2) / 2) = k + 2 := by omega
          rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul, hnat]
        linear_combination (e.eval v) * h2
      · simp only [he, beq_iff_eq, ↓reduceIte, eval_add']
        rw [ih (k + 1) (by omega)]
        push_cast; ring

@[simp] theorem eval_smul (k : Int) (e : E) : (smul k e).eval v = (k : F) * e.eval v := by
  unfold smul
  split_ifs with h
  · rw [eval_neg', eval_smulNat]
    have : (k.natAbs : F) = -(k : F) := by
      have hk : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (le_of_lt h)
      rw [← Int.cast_natCast, hk, Int.cast_neg]
    rw [this]; ring
  · rw [eval_smulNat]
    have hk : (k.natAbs : ℤ) = k := Int.ofNat_natAbs_of_nonneg (not_lt.mp h)
    have : (k.natAbs : F) = (k : F) := by
      rw [← Int.cast_natCast, hk]
    rw [this]

@[simp] theorem eval_sp2_3 (y : E) : (sp2_3 y).eval v = sp2_3F (y.eval v) := by
  simp [sp2_3, sp2_3F]; exact Or.inl (by ring)
@[simp] theorem eval_sp2_3_2 (y : E) : (sp2_3_2 y).eval v = sp2_3_2F (y.eval v) := by
  simp [sp2_3_2, sp2_3_2F]; exact Or.inl (by ring)
@[simp] theorem eval_sp2_3_16 (y : E) : (sp2_3_16 y).eval v = sp2_3_16F (y.eval v) := by
  simp [sp2_3_16, sp2_3_16F]; exact Or.inl (by ring)
@[simp] theorem eval_r2 (y : E) : (r2 y).eval v = r2F (y.eval v) := by
  simp [r2, r2F]; ring
@[simp] theorem eval_cubLoHi (cLo cHi : F) (y : E) :
    (cubLoHi cLo cHi y).eval v = cubLoHiF cLo cHi (y.eval v) := by
  simp [cubLoHi, cubLoHiF]

end EvalHelpers

/-! ## Gate bodies and identification with `cleanGates` -/

theorem enable_iff {place : RegionIndex → ℕ} {self : RegionIndex} {env : Environment F} {row : ℕ}
    (g : Halo2.Gate F) (s : ℕ) (simple : Bool) (body : List E)
    (hs : g.selector.index = s)
    (hp : g.constraints.map (·.poly) = body.map (fun p => querySelector ⟨s, simple⟩ * p)) :
    (RegionOperation.enableGate g row).Constraints place self env ↔
    ∀ p ∈ body, p.eval (Query.eval env (fun i => if i = s then 1 else 0) (place self + row : ℕ)) = 0 := by
  simp only [RegionOperation.Constraints]
  rw [List.forall_iff_forall_mem]
  subst hs
  have key : ∀ p : E,
      Expression.eval (Query.eval env (fun i => if i = g.selector.index then 1 else 0) ↑(place self + row))
        (querySelector (F := F) ⟨g.selector.index, simple⟩ * p) =
      Expression.eval (Query.eval env (fun i => if i = g.selector.index then 1 else 0) ↑(place self + row)) p := by
    intro p
    simp [querySelector, Expression.eval, Query.eval]
  constructor
  · intro h p hp'
    have hm : querySelector (F := F) ⟨g.selector.index, simple⟩ * p ∈ g.constraints.map (·.poly) := by
      rw [hp]; exact List.mem_map_of_mem hp'
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
    have := h x hx
    rw [hxe, key] at this
    exact this
  · intro h x hx
    have hm : x.poly ∈ g.constraints.map (·.poly) := List.mem_map_of_mem hx
    rw [hp] at hm
    obtain ⟨p, hpb, hpe⟩ := List.mem_map.mp hm
    rw [← hpe, key]
    exact h p hpb

def r2Body : List E :=
  let p0 := aq 0 0; let x0 := aq 1 0; let x1 := aq 1 1
  let s0 := aq 2 0; let p1 := aq 3 0; let s1 := aq 4 0
  let y0 := aq 5 0; let y1 := aq 5 1; let z0 := aq 6 0; let z1 := aq 6 1
  let t := fq 0 0; let m1 := fq 1 0; let m2 := fq 2 0; let kf := fq 3 0
  let pN0 := t - cst 6 - smul 4 m1 + smul 3 m2
  let pE1 := t - cst 10 + smul 7 m2
  let pA1 := m1
  let pW0 := m2
  let n0_y1 := smul 3 (y1 - s0 - (s1 + s1)) - sc (p4 10) (sp2_3 x0 + sp2_3_2 y0)
  let n0_z1 := z1 - z0 - sc (p2 30) (x0 + kf * (y0 - x0)) - sc (p2 20) (p0 + kf * (p1 - p0))
  let e1_x1 := x1 - (z0 - p0 - sc (p2 6) p1 - sc (p2 21) (x0 + smul 4 y0))
  let e1_y1 := smul 3 (y1 - s0) - sc (3 * p4 6) s1 - sc (p4 21) (sp2_3 x0 + sp2_3_16 y0)
  let e1_z1 := smul 3 z1 - sc (3 * eSigmaRatio) y1 - sc (3 * (wE 0 - eSigmaRatio)) s0 -
    sc (3 * (wE 6 - eSigmaRatio * p4 6)) s1
  let a1_x1 := x1 - (z0 - x0 - smul 4 p0 - sc (p2 12) y0 - sc (p2 22) p1)
  let a1_y1 := smul 3 y1 - sp2_3 x0 - sc (3 * p4 2) s0 - sc (p4 12) (sp2_3 y0) - sc (3 * p4 22) s1
  let a1_z1 := smul 3 z1 - sc (3 * wA 0) y1 - sc (3 * (wA 2 - wA 0 * p4 2)) s0 -
    cubLoHi (3 * wA 12 - 3 * aSigmaFactor) (3 * wA 13 - 12 * aSigmaFactor) y0 -
    sc (3 * (wA 22 - wA 0 * p4 22)) s1
  let w0_x1 := x1 - (z0 - p0 - smul 8 p1 - sc (p2 17) x0)
  let w0_y1 := y1 - (sc (f0 0) s0 + sc (f0 3) s1 + cubLoHi (f0 17) (f0 18) x0)
  let w0_z1 := z1 - sc wSigmaRatio y1 - sc (f1 0 - wSigmaRatio * f0 0) s0 -
    sc (f1 3 - wSigmaRatio * f0 3) s1 -
    sc (bitLinear (f1 17) (f1 18) - wSigmaRatio * bitLinear (f0 17) (f0 18)) x0
  [r2 x0, r2 y0,
   pN0 * n0_y1 + pE1 * e1_x1 + pA1 * a1_x1 + pW0 * w0_x1,
   pN0 * n0_z1 + pE1 * e1_y1 + pA1 * a1_y1 + pW0 * w0_y1,
   pE1 * e1_z1 + pA1 * a1_z1 + pW0 * w0_z1]

def linBody : List E :=
  let p0 := aq 0 0; let x0 := aq 1 0; let x1 := aq 1 1
  let s0 := aq 2 0; let p1 := aq 3 0; let s1 := aq 4 0
  let y0 := aq 5 0; let y1 := aq 5 1; let z0 := aq 6 0; let z1 := aq 6 1
  let t := fq 0 0; let m1 := fq 1 0; let m2 := fq 2 0; let kf := fq 3 0
  let inv4_10 : F := (p4 10)⁻¹
  let indN1 := m1 * (m1 - cst 1)
  let n1_y1 := y1 - sc (p4 10) y0 - s0 - (s1 + s1) + sc inv4_10 (m2 * x0)
  let n1_z1 := z1 - z0 - sc (p2 10) (p0 + kf * (p1 - p0)) - (x0 - kf * x0)
  let y0_xor := sc (p4 10) y0 + s0 + (s1 + s1) - x0
  let qx2w := qX2W t m1 m2
  let qm2  := qM2 t m1 m2
  let qa3  := qA3 t m1 m2
  let qea0 := qEA0 t m1 m2
  let qe2  := qE2 t m1 m2
  let qa2  := qA2 t m1 m2
  let qw1  := qW1 t m1 m2
  let qw2  := qW2 t m1 m2
  let qbb  := qBb t m1 m2
  let qb0  := qB0 t m1 m2
  let qb1  := qB1 t m1 m2
  let m2_L1 := qNormal t m1 m2 * y0_xor - qm2 * kf + qa3 * (z1 - (x0 + x1))
  let non10_L1 :=
    qea0 * (z1 - (x0 + z0 + kf - sc (p2 32) p1)) +
    qe2  * (x0 - (sc (p2 25) p0 + sc (p2 11) p1)) +
    qa2  * (x0 - sc (p2 14) p0) +
    qw1  * (x1 - (x0 - sc (p2 7) (p0 + smul 8 p1))) +
    qw2  * (x0 - (sc (p2 19) p0 + sc (p2 25) p1)) +
    qbb  * (x0 - p0)
  let m2_L2 :=
    qXor t m1 m2 * (z1 - z0 - p0 - kf) +
    qx2w * sc (p2 32) y1 +
    qm2  * (z1 - z0 - p1)
  let non10_L2 :=
    qe2 * (x1 - (y0 + sc (p4 25) s0 + sc (p4 11) s1)) +
    qa2 * (x1 - (y0 + sc (p4 14) s0)) +
    qw1 * (y1 - (y0 + sc (f0 7) s0 + sc (f0 10) s1)) +
    qw2 * (x1 - (y0 + sc (f0 19) s0 + sc (f0 25) s1)) +
    qbb * (z0 - p1)
  let non10_L3 :=
    qe2 * (z1 - (z0 + sc (wE 25) s0 + sc (wE 11) s1)) +
    qa2 * (z1 - (z0 + sc (wA 14) s0)) +
    qw1 * (z1 - (z0 + sc (f1 7) s0 + sc (f1 10) s1)) +
    qw2 * (z1 - (z0 + sc (f1 19) s0 + sc (f1 25) s1)) +
    qb0 * (y1 - (sc (p2 8) p0 + p1)) +
    qb1 * (z1 - (sc (p2 16) y0 + sc (p2 8) p0 + p1))
  [indN1 * n1_y1 + m2 * m2_L1 + (t - cst 10) * non10_L1,
   indN1 * n1_z1 + m2 * m2_L2 + (t - cst 10) * non10_L2,
   (t - cst 10) * non10_L3]

def gR2 : Halo2.Gate F := cleanGates[0]'(by decide +kernel)
def gLin : Halo2.Gate F := cleanGates[1]'(by decide +kernel)

set_option maxRecDepth 100000 in
theorem gates_sel1_eq : cleanGates.filter (fun g => g.selector.index == 1) = [gR2] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gates_sel0_eq : cleanGates.filter (fun g => g.selector.index == 0) = [gLin] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem gR2_sel : gR2.selector.index = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem gLin_sel : gLin.selector.index = 0 := by decide +kernel

set_option maxRecDepth 200000 in
theorem gR2_polys :
    gR2.constraints.map (·.poly) = r2Body.map (fun p => querySelector ⟨1, true⟩ * p) := by
  decide +kernel

set_option maxRecDepth 200000 in
theorem gLin_polys :
    gLin.constraints.map (·.poly) = linBody.map (fun p => querySelector ⟨0, false⟩ * p) := by
  decide +kernel

theorem activation0_eq (row : ℕ) : activation 0 row =
    [.enableGate gLin row, .enableLookup lookup0 [⟨0, false⟩] row,
     .enableLookup lookup1 [⟨0, false⟩] row] := by
  simp [activation, gates_sel0_eq, lookups_source]

theorem activation1_eq (row : ℕ) : activation 1 row = [.enableGate gR2 row] := by
  simp [activation, gates_sel1_eq, lookups_sel1_empty]

/-! ## Abstract row-state predicates for `gateR2` and `gateLin` -/

/-- The 14 field values read at row `r` (`advice 0..6` at rot 0, `X,Y,Z` at rot +1, `fixed 0..3`). -/
structure RowVals where
  p0 : F
  x0 : F
  x1 : F
  s0 : F
  p1 : F
  s1 : F
  y0 : F
  y1 : F
  z0 : F
  z1 : F
  t  : F
  m1 : F
  m2 : F
  kf : F

def rowValsOf (env : Environment F) (r : ℕ) : RowVals where
  p0 := env.advice ⟨0⟩ (r : ℤ)
  x0 := env.advice ⟨1⟩ (r : ℤ)
  x1 := env.advice ⟨1⟩ ((r : ℤ) + 1)
  s0 := env.advice ⟨2⟩ (r : ℤ)
  p1 := env.advice ⟨3⟩ (r : ℤ)
  s1 := env.advice ⟨4⟩ (r : ℤ)
  y0 := env.advice ⟨5⟩ (r : ℤ)
  y1 := env.advice ⟨5⟩ ((r : ℤ) + 1)
  z0 := env.advice ⟨6⟩ (r : ℤ)
  z1 := env.advice ⟨6⟩ ((r : ℤ) + 1)
  t  := env.fixed  ⟨0⟩ (r : ℤ)
  m1 := env.fixed  ⟨1⟩ (r : ℤ)
  m2 := env.fixed  ⟨2⟩ (r : ℤ)
  kf := env.fixed  ⟨3⟩ (r : ℤ)

/-! ## Field-level versions of the 12 indicator quotients -/

def qX2F  (t m1 m2 : F) : F := ((-(m1 + m1) + (-m2 + (t + -5))) * m1) + (((-m2 + (t + -8)) * m2) + (-t + 9))
def qX2WF (t m1 _m2 : F) : F := (((t + t) + (-20 * m1 + -16)) * t) + (((35 * m1 + 95) * m1) + 30)
def qM2F  (t _m1 m2 : F) : F := (((m2 + m2) + (-t + 10)) * m2) + (t + -12)
def qA3F  (t m1 m2 : F) : F := ((m2 + (-(t + t) + (3 * m1 + 14))) * m2) + ((t + t) + (-3 * m1 + -15))
def qEA0F (t m1 m2 : F) : F := ((t + (-5 * m1 + ((m2 + m2) + -10))) * t) + (((-7 * m2 + 32) * m1) + (-9 * m2 + 24))
def qE2F  (t m1 _m2 : F) : F := (-m1) * t + 8 * m1
def qA2F  (_t m1 m2 : F) : F := (m2 + (3 * m1 + -1)) * m2
def qW1F  (t m1 m2 : F) : F := ((-t + (9 * m1 + ((m2 + m2) + 6))) * t) + (((-m2 + -56) * m1) + (-15 * m2))
def qW2F  (t m1 m2 : F) : F := (t + (-5 * m1 + -3)) * m2
def qBbF  (t m1 m2 : F) : F := (3 * m1 * t) + (((-m2 + (-3 * m1 + 1)) * m2) + (-21 * m1))
def qB0F  (_t _m1 m2 : F) : F := (m2 + -1) * m2
def qB1F  (t m1 m2 : F) : F := ((m1 + m1) * t) + (((-m2 + (-(m1 + m1) + 1)) * m2) + (-14 * m1))

section QEval
variable (v : Halo2.Query → F)
@[simp] theorem eval_qX2W (t m1 m2 : E) : (qX2W t m1 m2).eval v = qX2WF (t.eval v) (m1.eval v) (m2.eval v) := by simp [qX2W, qX2WF]
@[simp] theorem eval_qXor (t m1 m2 : E) : (qXor t m1 m2).eval v =
    qX2F (t.eval v) (m1.eval v) (m2.eval v) + qX2WF (t.eval v) (m1.eval v) (m2.eval v) := by
  simp [qXor, qX2F, qX2WF]
  ring
@[simp] theorem eval_qNormal (t m1 m2 : E) : (qNormal t m1 m2).eval v =
    qX2F (t.eval v) (m1.eval v) (m2.eval v) + qX2WF (t.eval v) (m1.eval v) (m2.eval v) +
      qM2F (t.eval v) (m1.eval v) (m2.eval v) := by
  simp [qNormal, qX2F, qX2WF, qM2F]
  ring
@[simp] theorem eval_qM2 (t m1 m2 : E) : (qM2 t m1 m2).eval v =
    qM2F (t.eval v) (m1.eval v) (m2.eval v) := by
  simp [qM2, qM2F]
  ring
@[simp] theorem eval_qA3 (t m1 m2 : E) : (qA3 t m1 m2).eval v =
    qA3F (t.eval v) (m1.eval v) (m2.eval v) := by
  simp [qA3, qA3F]
  ring
@[simp] theorem eval_qEA0 (t m1 m2 : E) : (qEA0 t m1 m2).eval v = qEA0F (t.eval v) (m1.eval v) (m2.eval v) := by simp [qEA0, qEA0F]
@[simp] theorem eval_qE2 (t m1 m2 : E) : (qE2 t m1 m2).eval v =
    qE2F (t.eval v) (m1.eval v) (m2.eval v) := by
  simp [qE2, qE2F]
  ring
@[simp] theorem eval_qA2  (t m1 m2 : E) : (qA2  t m1 m2).eval v = qA2F  (t.eval v) (m1.eval v) (m2.eval v) := by simp [qA2, qA2F]
@[simp] theorem eval_qW1  (t m1 m2 : E) : (qW1  t m1 m2).eval v = qW1F  (t.eval v) (m1.eval v) (m2.eval v) := by simp [qW1, qW1F]
@[simp] theorem eval_qW2  (t m1 m2 : E) : (qW2  t m1 m2).eval v = qW2F  (t.eval v) (m1.eval v) (m2.eval v) := by simp [qW2, qW2F]
@[simp] theorem eval_qBb  (t m1 m2 : E) : (qBb  t m1 m2).eval v = qBbF  (t.eval v) (m1.eval v) (m2.eval v) := by simp [qBb, qBbF]
@[simp] theorem eval_qB0  (t m1 m2 : E) : (qB0  t m1 m2).eval v = qB0F  (t.eval v) (m1.eval v) (m2.eval v) := by simp [qB0, qB0F]
@[simp] theorem eval_qB1  (t m1 m2 : E) : (qB1  t m1 m2).eval v = qB1F  (t.eval v) (m1.eval v) (m2.eval v) := by simp [qB1, qB1F]
end QEval

/-- The 5 equations of `gateR2` evaluated on `rv : RowVals`. -/
def R2Holds (rv : RowVals) : Prop :=
  let pN0 := rv.t - 6 - 4 * rv.m1 + 3 * rv.m2
  let pE1 := rv.t - 10 + 7 * rv.m2
  let pA1 := rv.m1
  let pW0 := rv.m2
  let n0_y1 := 3 * (rv.y1 - rv.s0 - (rv.s1 + rv.s1)) - p4 10 * (sp2_3F rv.x0 + sp2_3_2F rv.y0)
  let n0_z1 := rv.z1 - rv.z0 - p2 30 * (rv.x0 + rv.kf * (rv.y0 - rv.x0)) -
    p2 20 * (rv.p0 + rv.kf * (rv.p1 - rv.p0))
  let e1_x1 := rv.x1 - (rv.z0 - rv.p0 - p2 6 * rv.p1 - p2 21 * (rv.x0 + 4 * rv.y0))
  let e1_y1 := 3 * (rv.y1 - rv.s0) - (3 * p4 6) * rv.s1 - p4 21 * (sp2_3F rv.x0 + sp2_3_16F rv.y0)
  let e1_z1 := 3 * rv.z1 - (3 * eSigmaRatio) * rv.y1 - (3 * (wE 0 - eSigmaRatio)) * rv.s0 -
    (3 * (wE 6 - eSigmaRatio * p4 6)) * rv.s1
  let a1_x1 := rv.x1 - (rv.z0 - rv.x0 - 4 * rv.p0 - p2 12 * rv.y0 - p2 22 * rv.p1)
  let a1_y1 := 3 * rv.y1 - sp2_3F rv.x0 - (3 * p4 2) * rv.s0 - p4 12 * sp2_3F rv.y0 -
    (3 * p4 22) * rv.s1
  let a1_z1 := 3 * rv.z1 - (3 * wA 0) * rv.y1 - (3 * (wA 2 - wA 0 * p4 2)) * rv.s0 -
    cubLoHiF (3 * wA 12 - 3 * aSigmaFactor) (3 * wA 13 - 12 * aSigmaFactor) rv.y0 -
    (3 * (wA 22 - wA 0 * p4 22)) * rv.s1
  let w0_x1 := rv.x1 - (rv.z0 - rv.p0 - 8 * rv.p1 - p2 17 * rv.x0)
  let w0_y1 := rv.y1 - (f0 0 * rv.s0 + f0 3 * rv.s1 + cubLoHiF (f0 17) (f0 18) rv.x0)
  let w0_z1 := rv.z1 - wSigmaRatio * rv.y1 - (f1 0 - wSigmaRatio * f0 0) * rv.s0 -
    (f1 3 - wSigmaRatio * f0 3) * rv.s1 -
    (bitLinear (f1 17) (f1 18) - wSigmaRatio * bitLinear (f0 17) (f0 18)) * rv.x0
  r2F rv.x0 = 0 ∧ r2F rv.y0 = 0 ∧
  pN0 * n0_y1 + pE1 * e1_x1 + pA1 * a1_x1 + pW0 * w0_x1 = 0 ∧
  pN0 * n0_z1 + pE1 * e1_y1 + pA1 * a1_y1 + pW0 * w0_y1 = 0 ∧
  pE1 * e1_z1 + pA1 * a1_z1 + pW0 * w0_z1 = 0

/-- The 3 equations of `gateLin` evaluated on `rv : RowVals`. -/
def LinHolds (rv : RowVals) : Prop :=
  let inv4_10 : F := (p4 10)⁻¹
  let indN1 := rv.m1 * (rv.m1 - 1)
  let n1_y1 := rv.y1 - p4 10 * rv.y0 - rv.s0 - (rv.s1 + rv.s1) + inv4_10 * (rv.m2 * rv.x0)
  let n1_z1 := rv.z1 - rv.z0 - p2 10 * (rv.p0 + rv.kf * (rv.p1 - rv.p0)) - (rv.x0 - rv.kf * rv.x0)
  let y0_xor := p4 10 * rv.y0 + rv.s0 + (rv.s1 + rv.s1) - rv.x0
  let qx2  := qX2F  rv.t rv.m1 rv.m2
  let qx2w := qX2WF rv.t rv.m1 rv.m2
  let qm2  := qM2F  rv.t rv.m1 rv.m2
  let qa3  := qA3F  rv.t rv.m1 rv.m2
  let qea0 := qEA0F rv.t rv.m1 rv.m2
  let qe2  := qE2F  rv.t rv.m1 rv.m2
  let qa2  := qA2F  rv.t rv.m1 rv.m2
  let qw1  := qW1F  rv.t rv.m1 rv.m2
  let qw2  := qW2F  rv.t rv.m1 rv.m2
  let qbb  := qBbF  rv.t rv.m1 rv.m2
  let qb0  := qB0F  rv.t rv.m1 rv.m2
  let qb1  := qB1F  rv.t rv.m1 rv.m2
  let m2_L1 := (qx2 + qx2w + qm2) * y0_xor - qm2 * rv.kf + qa3 * (rv.z1 - (rv.x0 + rv.x1))
  let non10_L1 :=
    qea0 * (rv.z1 - (rv.x0 + rv.z0 + rv.kf - p2 32 * rv.p1)) +
    qe2  * (rv.x0 - (p2 25 * rv.p0 + p2 11 * rv.p1)) +
    qa2  * (rv.x0 - p2 14 * rv.p0) +
    qw1  * (rv.x1 - (rv.x0 - p2 7 * (rv.p0 + 8 * rv.p1))) +
    qw2  * (rv.x0 - (p2 19 * rv.p0 + p2 25 * rv.p1)) +
    qbb  * (rv.x0 - rv.p0)
  let m2_L2 :=
    (qx2 + qx2w) * (rv.z1 - rv.z0 - rv.p0 - rv.kf) +
    qx2w * (p2 32 * rv.y1) +
    qm2  * (rv.z1 - rv.z0 - rv.p1)
  let non10_L2 :=
    qe2 * (rv.x1 - (rv.y0 + p4 25 * rv.s0 + p4 11 * rv.s1)) +
    qa2 * (rv.x1 - (rv.y0 + p4 14 * rv.s0)) +
    qw1 * (rv.y1 - (rv.y0 + f0 7 * rv.s0 + f0 10 * rv.s1)) +
    qw2 * (rv.x1 - (rv.y0 + f0 19 * rv.s0 + f0 25 * rv.s1)) +
    qbb * (rv.z0 - rv.p1)
  let non10_L3 :=
    qe2 * (rv.z1 - (rv.z0 + wE 25 * rv.s0 + wE 11 * rv.s1)) +
    qa2 * (rv.z1 - (rv.z0 + wA 14 * rv.s0)) +
    qw1 * (rv.z1 - (rv.z0 + f1 7 * rv.s0 + f1 10 * rv.s1)) +
    qw2 * (rv.z1 - (rv.z0 + f1 19 * rv.s0 + f1 25 * rv.s1)) +
    qb0 * (rv.y1 - (p2 8 * rv.p0 + rv.p1)) +
    qb1 * (rv.z1 - (p2 16 * rv.y0 + p2 8 * rv.p0 + rv.p1))
  indN1 * n1_y1 + rv.m2 * m2_L1 + (rv.t - 10) * non10_L1 = 0 ∧
  indN1 * n1_z1 + rv.m2 * m2_L2 + (rv.t - 10) * non10_L2 = 0 ∧
  (rv.t - 10) * non10_L3 = 0

theorem gR2_constraints_iff (place : RegionIndex → ℕ) (self : RegionIndex) (env : Environment F)
    (row : ℕ) :
    (RegionOperation.enableGate gR2 row).Constraints place self env ↔
      R2Holds (rowValsOf env (place self + row)) := by
  rw [enable_iff gR2 1 true r2Body gR2_sel gR2_polys]
  simp only [r2Body, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    R2Holds, rowValsOf, aq, fq, eval_add', eval_sub', eval_neg', eval_mul', eval_sc, eval_cst,
    eval_smul, eval_sp2_3, eval_sp2_3_2, eval_sp2_3_16, eval_r2, eval_cubLoHi,
    Expression.eval, Query.eval, Int.add_zero, Int.cast_ofNat]

theorem gLin_constraints_iff (place : RegionIndex → ℕ) (self : RegionIndex) (env : Environment F)
    (row : ℕ) :
    (RegionOperation.enableGate gLin row).Constraints place self env ↔
      LinHolds (rowValsOf env (place self + row)) := by
  rw [enable_iff gLin 0 false linBody gLin_sel gLin_polys]
  simp only [linBody, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    LinHolds, rowValsOf, aq, fq, eval_add', eval_sub', eval_neg', eval_mul', eval_sc, eval_cst,
    eval_smul, eval_qXor, eval_qNormal, eval_qX2W, eval_qM2, eval_qA3, eval_qEA0, eval_qE2, eval_qA2,
    eval_qW1, eval_qW2, eval_qBb, eval_qB0, eval_qB1,
    Expression.eval, Query.eval, Int.add_zero, Int.cast_ofNat]

/-! ## Per-mode specializations (`↔` lemmas for all 16 mode families) -/

private theorem mul_const_eq_zero {c x : F} (hc : c ≠ 0) : c * x = 0 ↔ x = 0 :=
  ⟨fun h => (mul_eq_zero.mp h).resolve_left hc, fun h => by rw [h, mul_zero]⟩

private theorem eSigmaRatio_mul : eSigmaRatio * p4 21 = wE 21 := by decide +kernel

private theorem wSigmaRatio_mul :
    wSigmaRatio * bitSpread (f0 17) (f0 18) = bitSpread (f1 17) (f1 18) := by
  decide +kernel

private theorem cubLoHiF_as_spread (lo hi y : F) :
    cubLoHiF lo hi y = bitLinear lo hi * y + bitSpread lo hi * sp2_3F y := by
  unfold cubLoHiF bitLinear bitSpread sp2_3F
  ring

private theorem cubLoHiF_sub (lo hi d y : F) :
    cubLoHiF (lo - 3 * d) (hi - 12 * d) y = cubLoHiF lo hi y - d * sp2_3F y := by
  unfold cubLoHiF sp2_3F
  have h2 : (2 : F) ≠ 0 := by decide
  have h3 : (3 : F) ≠ 0 := by decide
  field_simp [h2, h3]
  ring

/-! ### `gateR2` modes -/

theorem r2_iff_Norm0 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 0) :
    R2Holds rv ↔
      r2F rv.x0 = 0 ∧ r2F rv.y0 = 0 ∧
      3 * (rv.y1 - rv.s0 - (rv.s1 + rv.s1)) - p4 10 * (sp2_3F rv.x0 + sp2_3_2F rv.y0) = 0 ∧
      rv.z1 - rv.z0 - p2 30 * (rv.x0 + rv.kf * (rv.y0 - rv.x0)) -
        p2 20 * (rv.p0 + rv.kf * (rv.p1 - rv.p0)) = 0 := by
  unfold R2Holds
  rw [ht, hm1, hm2]
  have h4 : (4 : F) ≠ 0 := by decide
  simp only [mul_zero, zero_mul, add_zero, sub_zero]
  norm_num [mul_const_eq_zero h4]

theorem r2_iff_E1 {rv : RowVals} (ht : rv.t = 6) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 0) :
    R2Holds rv ↔
      r2F rv.x0 = 0 ∧ r2F rv.y0 = 0 ∧
      rv.x1 - (rv.z0 - rv.p0 - p2 6 * rv.p1 - p2 21 * (rv.x0 + 4 * rv.y0)) = 0 ∧
      3 * (rv.y1 - rv.s0) - (3 * p4 6) * rv.s1 - p4 21 * (sp2_3F rv.x0 + sp2_3_16F rv.y0) = 0 ∧
      3 * rv.z1 - (3 * wE 0) * rv.s0 - (3 * wE 6) * rv.s1 -
        wE 21 * (sp2_3F rv.x0 + sp2_3_16F rv.y0) = 0 := by
  unfold R2Holds
  rw [ht, hm1, hm2]
  have hm4 : (-4 : F) ≠ 0 := by decide
  have h0 : (6 : F) - 6 - 4 * 0 + 3 * 0 = 0 := by norm_num
  have h1 : (6 : F) - 10 + 7 * 0 = -4 := by norm_num
  rw [h0, h1]
  simp only [zero_mul, zero_add, add_zero, mul_const_eq_zero hm4]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hSpread => ?_
  have h := eSigmaRatio_mul
  have hCorrect :
      3 * rv.z1 - (3 * eSigmaRatio) * rv.y1 - (3 * (wE 0 - eSigmaRatio)) * rv.s0 -
        (3 * (wE 6 - eSigmaRatio * p4 6)) * rv.s1 =
      (3 * rv.z1 - (3 * wE 0) * rv.s0 - (3 * wE 6) * rv.s1 -
        wE 21 * (sp2_3F rv.x0 + sp2_3_16F rv.y0)) -
      eSigmaRatio * (3 * (rv.y1 - rv.s0) - (3 * p4 6) * rv.s1 -
        p4 21 * (sp2_3F rv.x0 + sp2_3_16F rv.y0)) := by
    linear_combination -(sp2_3F rv.x0 + sp2_3_16F rv.y0) * h
  rw [hCorrect, hSpread, mul_zero, sub_zero]

theorem r2_iff_A1 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = 0) :
    R2Holds rv ↔
      r2F rv.x0 = 0 ∧ r2F rv.y0 = 0 ∧
      rv.x1 - (rv.z0 - rv.x0 - 4 * rv.p0 - p2 12 * rv.y0 - p2 22 * rv.p1) = 0 ∧
      3 * rv.y1 - sp2_3F rv.x0 - (3 * p4 2) * rv.s0 - p4 12 * sp2_3F rv.y0 -
        (3 * p4 22) * rv.s1 = 0 ∧
      3 * rv.z1 - wA 0 * sp2_3F rv.x0 - (3 * wA 2) * rv.s0 -
        cubLoHiF (3 * wA 12) (3 * wA 13) rv.y0 - (3 * wA 22) * rv.s1 = 0 := by
  unfold R2Holds
  rw [ht, hm1, hm2]
  have h0 : (10 : F) - 6 - 4 * 1 + 3 * 0 = 0 := by norm_num
  have h1 : (10 : F) - 10 + 7 * 0 = 0 := by norm_num
  rw [h0, h1]
  simp only [zero_mul, one_mul, zero_add, add_zero]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hSpread => ?_
  have hCorrect :
      3 * rv.z1 - (3 * wA 0) * rv.y1 - (3 * (wA 2 - wA 0 * p4 2)) * rv.s0 -
        cubLoHiF (3 * wA 12 - 3 * aSigmaFactor) (3 * wA 13 - 12 * aSigmaFactor) rv.y0 -
        (3 * (wA 22 - wA 0 * p4 22)) * rv.s1 =
      (3 * rv.z1 - wA 0 * sp2_3F rv.x0 - (3 * wA 2) * rv.s0 -
        cubLoHiF (3 * wA 12) (3 * wA 13) rv.y0 - (3 * wA 22) * rv.s1) -
      wA 0 * (3 * rv.y1 - sp2_3F rv.x0 - (3 * p4 2) * rv.s0 -
        p4 12 * sp2_3F rv.y0 - (3 * p4 22) * rv.s1) := by
    rw [cubLoHiF_sub]
    unfold aSigmaFactor
    ring
  rw [hCorrect, hSpread, mul_zero, sub_zero]

theorem r2_iff_W0 {rv : RowVals} (ht : rv.t = 3) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 1) :
    R2Holds rv ↔
      r2F rv.x0 = 0 ∧ r2F rv.y0 = 0 ∧
      rv.x1 - (rv.z0 - rv.p0 - 8 * rv.p1 - p2 17 * rv.x0) = 0 ∧
      rv.y1 - (f0 0 * rv.s0 + f0 3 * rv.s1 + cubLoHiF (f0 17) (f0 18) rv.x0) = 0 ∧
      rv.z1 - (f1 0 * rv.s0 + f1 3 * rv.s1 + cubLoHiF (f1 17) (f1 18) rv.x0) = 0 := by
  unfold R2Holds
  rw [ht, hm1, hm2]
  have h0 : (3 : F) - 6 - 4 * 0 + 3 * 1 = 0 := by norm_num
  have h1 : (3 : F) - 10 + 7 * 1 = 0 := by norm_num
  rw [h0, h1]
  simp only [zero_mul, one_mul, zero_add, add_zero]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun hSpread => ?_
  have h := wSigmaRatio_mul
  have hCorrect :
      rv.z1 - wSigmaRatio * rv.y1 - (f1 0 - wSigmaRatio * f0 0) * rv.s0 -
        (f1 3 - wSigmaRatio * f0 3) * rv.s1 -
        (bitLinear (f1 17) (f1 18) - wSigmaRatio * bitLinear (f0 17) (f0 18)) * rv.x0 =
      (rv.z1 - (f1 0 * rv.s0 + f1 3 * rv.s1 + cubLoHiF (f1 17) (f1 18) rv.x0)) -
      wSigmaRatio * (rv.y1 - (f0 0 * rv.s0 + f0 3 * rv.s1 + cubLoHiF (f0 17) (f0 18) rv.x0)) := by
    rw [cubLoHiF_as_spread, cubLoHiF_as_spread]
    linear_combination -(sp2_3F rv.x0) * h
  rw [hCorrect, hSpread, mul_zero, sub_zero]

/-! ### `gateLin` vanishes trivially on the 4 `qR2` modes -/

theorem lin_holds_Norm0 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 0) :
    LinHolds rv := by
  unfold LinHolds; rw [ht, hm1, hm2]; norm_num

theorem lin_holds_A1 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = 0) :
    LinHolds rv := by
  unfold LinHolds; rw [ht, hm1, hm2]; norm_num

theorem lin_holds_E1 {rv : RowVals} (ht : rv.t = 6) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 0) :
    LinHolds rv := by
  unfold LinHolds; rw [ht, hm1, hm2]
  simp only [qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  refine ⟨?_, ?_, ?_⟩ <;> ring

theorem lin_holds_W0 {rv : RowVals} (ht : rv.t = 3) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 1) :
    LinHolds rv := by
  unfold LinHolds; rw [ht, hm1, hm2]
  simp only [qX2F, qX2WF, qM2F, qA3F, qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-! ### `gateLin` on the 12 active linear/Norm-1 modes -/

theorem lin_iff_Norm1 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 2)
    (hm2 : rv.m2 = 0 ∨ rv.m2 = 1 ∨ rv.m2 = -1) :
    LinHolds rv ↔
      rv.y1 - p4 10 * rv.y0 - rv.s0 - (rv.s1 + rv.s1) + (p4 10)⁻¹ * (rv.m2 * rv.x0) = 0 ∧
      rv.z1 - rv.z0 - p2 10 * (rv.p0 + rv.kf * (rv.p1 - rv.p0)) - (rv.x0 - rv.kf * rv.x0) = 0 := by
  unfold LinHolds
  rw [ht, hm1]
  have h2 : (2 : F) ≠ 0 := by decide
  rcases hm2 with h | h | h <;> rw [h] <;>
    simp only [qX2F, qX2WF, qM2F, qA3F, sub_self, zero_mul, add_zero, and_true] <;>
    · have hc1 : ∀ a b c : F, (2 : F) * (2 - 1) * a + 0 = 0 ↔ a = 0 := fun a _ _ => by
        rw [add_zero]; norm_num [mul_const_eq_zero h2]
      norm_num [mul_const_eq_zero h2]

theorem lin_iff_Xor2 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = 1) :
    LinHolds rv ↔
      p4 10 * rv.y0 + rv.s0 + (rv.s1 + rv.s1) - rv.x0 = 0 ∧
      rv.z1 - rv.z0 - rv.p0 - rv.kf = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have h2 : (2 : F) ≠ 0 := by decide
  simp only [qX2F, qX2WF, qM2F, qA3F]
  norm_num [mul_const_eq_zero h2]

theorem lin_iff_Xor2W {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 1) :
    LinHolds rv ↔
      p4 10 * rv.y0 + rv.s0 + (rv.s1 + rv.s1) - rv.x0 = 0 ∧
      rv.z1 - rv.z0 - rv.p0 - rv.kf + p2 32 * rv.y1 = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have h70 : (70 : F) ≠ 0 := by decide
  simp only [qX2F, qX2WF, qM2F, qA3F]
  constructor
  · rintro ⟨h1, h2, _⟩
    have h1' : (70 : F) * (p4 10 * rv.y0 + rv.s0 + (rv.s1 + rv.s1) - rv.x0) = 0 := by
      linear_combination h1
    have h2' : (70 : F) * (rv.z1 - rv.z0 - rv.p0 - rv.kf + p2 32 * rv.y1) = 0 := by
      linear_combination h2
    exact ⟨(mul_const_eq_zero h70).mp h1', (mul_const_eq_zero h70).mp h2'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by linear_combination 70 * h1, by linear_combination 70 * h2, by ring⟩

theorem lin_iff_Maj2 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = 2) :
    LinHolds rv ↔
      p4 10 * rv.y0 + rv.s0 + (rv.s1 + rv.s1) - rv.x0 - rv.kf = 0 ∧
      rv.z1 - rv.z0 - rv.p1 = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have h12 : (12 : F) ≠ 0 := by decide
  simp only [qX2F, qX2WF, qM2F, qA3F]
  constructor
  · rintro ⟨h1, h2, _⟩
    have h1' : (12 : F) * (p4 10 * rv.y0 + rv.s0 + (rv.s1 + rv.s1) - rv.x0 - rv.kf) = 0 := by
      linear_combination h1
    have h2' : (12 : F) * (rv.z1 - rv.z0 - rv.p1) = 0 := by linear_combination h2
    exact ⟨(mul_const_eq_zero h12).mp h1', (mul_const_eq_zero h12).mp h2'⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by linear_combination 12 * h1, by linear_combination 12 * h2, by ring⟩

theorem lin_iff_A3 {rv : RowVals} (ht : rv.t = 10) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = -1) :
    LinHolds rv ↔ rv.z1 - (rv.x0 + rv.x1) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm6 : (-6 : F) ≠ 0 := by decide
  simp only [qX2F, qX2WF, qM2F, qA3F]
  constructor
  · rintro ⟨h1, _, _⟩
    have h1' : (-6 : F) * (rv.z1 - (rv.x0 + rv.x1)) = 0 := by linear_combination h1
    exact (mul_const_eq_zero hm6).mp h1'
  · intro h1
    refine ⟨by linear_combination -6 * h1, by ring, by ring⟩

theorem lin_iff_EA0 {rv : RowVals} (ht : rv.t = 0) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 0) :
    LinHolds rv ↔ rv.z1 - (rv.x0 + rv.z0 + rv.kf - p2 32 * rv.p1) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm240 : (-240 : F) ≠ 0 := by decide
  simp only [qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  constructor
  · rintro ⟨h1, _, _⟩
    have h1' : (-240 : F) * (rv.z1 - (rv.x0 + rv.z0 + rv.kf - p2 32 * rv.p1)) = 0 := by
      linear_combination h1
    exact (mul_const_eq_zero hm240).mp h1'
  · intro h1
    refine ⟨by linear_combination -240 * h1, by ring, by ring⟩

theorem lin_iff_E2 {rv : RowVals} (ht : rv.t = 7) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = 0) :
    LinHolds rv ↔
      rv.x0 - (p2 25 * rv.p0 + p2 11 * rv.p1) = 0 ∧
      rv.x1 - (rv.y0 + p4 25 * rv.s0 + p4 11 * rv.s1) = 0 ∧
      rv.z1 - (rv.z0 + wE 25 * rv.s0 + wE 11 * rv.s1) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm3 : (-3 : F) ≠ 0 := by decide
  simp only [qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_const_eq_zero hm3).mp (by linear_combination h1),
           (mul_const_eq_zero hm3).mp (by linear_combination h2),
           (mul_const_eq_zero hm3).mp (by linear_combination h3)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination -3 * h1, by linear_combination -3 * h2, by linear_combination -3 * h3⟩

theorem lin_iff_A2 {rv : RowVals} (ht : rv.t = 8) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = 1) :
    LinHolds rv ↔
      rv.x0 - p2 14 * rv.p0 = 0 ∧
      rv.x1 - (rv.y0 + p4 14 * rv.s0) = 0 ∧
      rv.z1 - (rv.z0 + wA 14 * rv.s0) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm6 : (-6 : F) ≠ 0 := by decide
  simp only [qX2F, qX2WF, qM2F, qA3F, qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_const_eq_zero hm6).mp (by linear_combination h1),
           (mul_const_eq_zero hm6).mp (by linear_combination h2),
           (mul_const_eq_zero hm6).mp (by linear_combination h3)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination -6 * h1, by linear_combination -6 * h2, by linear_combination -6 * h3⟩

theorem lin_iff_W1 {rv : RowVals} (ht : rv.t = 4) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 0) :
    LinHolds rv ↔
      rv.x1 - (rv.x0 - p2 7 * (rv.p0 + 8 * rv.p1)) = 0 ∧
      rv.y1 - (rv.y0 + f0 7 * rv.s0 + f0 10 * rv.s1) = 0 ∧
      rv.z1 - (rv.z0 + f1 7 * rv.s0 + f1 10 * rv.s1) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm48 : (-48 : F) ≠ 0 := by decide
  simp only [qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_const_eq_zero hm48).mp (by linear_combination h1),
           (mul_const_eq_zero hm48).mp (by linear_combination h2),
           (mul_const_eq_zero hm48).mp (by linear_combination h3)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination -48 * h1, by linear_combination -48 * h2, by linear_combination -48 * h3⟩

theorem lin_iff_W2 {rv : RowVals} (ht : rv.t = 5) (hm1 : rv.m1 = 0) (hm2 : rv.m2 = 1) :
    LinHolds rv ↔
      rv.x0 - (p2 19 * rv.p0 + p2 25 * rv.p1) = 0 ∧
      rv.x1 - (rv.y0 + f0 19 * rv.s0 + f0 25 * rv.s1) = 0 ∧
      rv.z1 - (rv.z0 + f1 19 * rv.s0 + f1 25 * rv.s1) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm10 : (-10 : F) ≠ 0 := by decide
  simp only [qX2F, qX2WF, qM2F, qA3F, qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_const_eq_zero hm10).mp (by linear_combination h1),
           (mul_const_eq_zero hm10).mp (by linear_combination h2),
           (mul_const_eq_zero hm10).mp (by linear_combination h3)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination -10 * h1, by linear_combination -10 * h2, by linear_combination -10 * h3⟩

theorem lin_iff_Bytes0 {rv : RowVals} (ht : rv.t = 8) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = -2) :
    LinHolds rv ↔
      rv.x0 - rv.p0 = 0 ∧
      rv.z0 - rv.p1 = 0 ∧
      rv.y1 - (p2 8 * rv.p0 + rv.p1) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm6 : (-6 : F) ≠ 0 := by decide
  have hm12 : (-12 : F) ≠ 0 := by decide
  simp only [qX2F, qX2WF, qM2F, qA3F, qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_const_eq_zero hm6).mp (by linear_combination h1),
           (mul_const_eq_zero hm6).mp (by linear_combination h2),
           (mul_const_eq_zero hm12).mp (by linear_combination h3)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination -6 * h1, by linear_combination -6 * h2, by linear_combination -12 * h3⟩

theorem lin_iff_Bytes1 {rv : RowVals} (ht : rv.t = 8) (hm1 : rv.m1 = 1) (hm2 : rv.m2 = 0) :
    LinHolds rv ↔
      rv.x0 - rv.p0 = 0 ∧
      rv.z0 - rv.p1 = 0 ∧
      rv.z1 - (p2 16 * rv.y0 + p2 8 * rv.p0 + rv.p1) = 0 := by
  unfold LinHolds
  rw [ht, hm1, hm2]
  have hm6 : (-6 : F) ≠ 0 := by decide
  have hm4 : (-4 : F) ≠ 0 := by decide
  simp only [qEA0F, qE2F, qA2F, qW1F, qW2F, qBbF, qB0F, qB1F]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(mul_const_eq_zero hm6).mp (by linear_combination h1),
           (mul_const_eq_zero hm6).mp (by linear_combination h2),
           (mul_const_eq_zero hm4).mp (by linear_combination h3)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by linear_combination -6 * h1, by linear_combination -6 * h2, by linear_combination -4 * h3⟩

end II2.Gates
