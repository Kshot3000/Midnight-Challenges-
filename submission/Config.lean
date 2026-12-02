import Midnight.Frontend.Configure
import Midnight.Keygen.ConfigureLawful
import Midnight.Backend.Compile

/-! # II2-9fix-3D Configuration for Midnight SHA-256

7 advice columns:
  0: P0 (rot {0})
  1: X  (rot {0, 1}, equality enabled)
  2: S0 (rot {0})
  3: P1 (rot {0})
  4: S1 (rot {0})
  5: Y  (rot {0, 1}, local-only — NOT in permutation)
  6: Z  (rot {0, 1}, equality enabled)

Instance columns:
  0: _committed
  1: inst (equality enabled) -> 3 permutation columns (X, Z, inst), 1 permutation product!

Fixed columns (4 regular + 3 lookup table + 2 selectors = 9 non-perm, 12 total with 3 perm):
  0: tag
  1: m1
  2: m2
  3: kf
  4: tTag (table)
  5: tPlain (table)
  6: tSpread (table)

Selectors:
  0: qL  (complexSelector — owns both the batched spread lookup AND the 3-poly linear gate)
  1: qR2 (selector — owns the 5-poly degree-5 range/cubic gate)

Total advice queries = 4*1 + 3*2 = 10 across 2 distinct rotation sets ({0}, {0,1}).
-/
namespace II2
open Halo2 (Column Selector ComplexSelector TableColumn)
open Midnight Midnight.Frontend Midnight.Keygen

def sc (c : F) (t : E) : E := .mul (.const c) t
def cst (c : F) : E := .const c
def p2 (e : Nat) : F := (2 : F) ^ e
def p4 (e : Nat) : F := (4 : F) ^ e

/-- Multiplication by a small natural constant via additions (0 field multiplications). -/
def smulNat : Nat → E → E
  | 0, _ => cst 0
  | 1, e => e
  | n + 2, e =>
    if (n + 2) % 2 == 0 then
      let h := smulNat ((n + 2) / 2) e
      h + h
    else
      e + smulNat (n + 1) e

def smul (k : Int) (e : E) : E :=
  if k < 0 then -(smulNat k.natAbs e) else smulNat k.natAbs e

/-- `3 * sp2(y) = y * (y * (9 - 2*y) - 4)` in 2 multiplications. -/
def sp2_3 (y : E) : E := y * (y * (cst 9 - (y + y)) - cst 4)
/-- `6 * sp2(y)` in 2 multiplications. -/
def sp2_3_2 (y : E) : E := y * (y * (cst 18 - smul 4 y) - cst 8)
/-- `48 * sp2(y)` in 2 multiplications. -/
def sp2_3_16 (y : E) : E := y * (y * (cst 144 - smul 32 y) - cst 64)
/-- Vanishes exactly on 0, 1, 2, 3 (3 multiplications). -/
def r2 (y : E) : E := y * (y - cst 1) * (y - cst 2) * (y - cst 3)

/-- `cLo * bLo(y) + cHi * bHi(y)` as a single 3-multiplication Horner cubic in `y`. -/
def cubLoHi (cLo cHi : F) (y : E) : E :=
  let halfHi : F := cHi / 2
  let eff : F := (cLo - halfHi) / 3
  y * (y * (sc (2 * eff) y + cst (-(9 * eff))) + cst (10 * eff + halfHi))

def rotCoef (o : Nat) (rots : List Nat) (shr : Option Nat := none) : Nat :=
  (rots.map fun r => 4 ^ ((o + 32 - r) % 32)).sum +
    (match shr with | some s => if o ≥ s then 4 ^ (o - s) else 0 | none => 0)

def wE (o : Nat) : F := (rotCoef o [6, 11, 25] : F)
def wA (o : Nat) : F := (rotCoef o [2, 13, 22] : F)
def f0 (o : Nat) : F := (rotCoef o [7, 18] (some 3) : F)
def f1 (o : Nat) : F := (rotCoef o [17, 19] (some 10) : F)

/-- Coefficients of a two-bit linear combination in the basis `y, 3 * spread(y)`. -/
def bitLinear (lo hi : F) : F := 6 * ((lo - hi / 2) / 3) + hi / 2
def bitSpread (lo hi : F) : F := -((lo - hi / 2) / 3)

/-- Multiples of the preceding spread equation used to eliminate shared cubics. -/
def eSigmaRatio : F := wE 21 / p4 21
def aSigmaFactor : F := wA 0 * p4 12
def wSigmaRatio : F := bitSpread (f1 17) (f1 18) / bitSpread (f0 17) (f0 18)

def spreadMask : Nat := (4 ^ 32 - 1) / 3

/-- Quadratic tag map for slot 1: fixed points at 10 and 8, and maps 7 ↦ 10 (reusing the 10-bit table). -/
def tagMapInt (c : Int) : Int := c + (c - 10) * (c - 8)
def tagMapE (t : E) : E := t + (t - cst 10) * (t - cst 8)

/-! ## Factored degree-≤2 indicator quotients for `gateLin`

Each `q*` for `tag = 10` modes is multiplied by `m2`; each `q*` for `tag ≠ 10` modes is multiplied
by `(t - 10)`. Together with `indN1 = m1 * (m1 - 1)` for `Norm-1` (`m1 = 2`), all 18 points in
`(tag, m1, m2)` are cleanly separated. -/

def qX2W (t m1 _m2 : E) : E :=
  (((t + t) + (-smul 20 m1 + cst (-16))) * t) + (((sc 35 m1 + cst 95) * m1) + cst 30)

/-- The sum of the two xor filters, with common quadratic terms collected. -/
def qXor (t m1 m2 : E) : E :=
  (smul 33 m1 - m2 - smul 19 t + cst 90) * m1 +
    (t - m2 - cst 8) * m2 + (t + t - cst 17) * t + cst 39

/-- The sum of both xor filters and the majority filter. The `t * m2` terms cancel. -/
def qNormal (t m1 m2 : E) : E :=
  (smul 33 m1 - m2 - smul 19 t + cst 90) * m1 +
    (m2 + cst 2) * m2 + (t + t - cst 16) * t + cst 27

def qM2 (t _m1 m2 : E) : E :=
  (m2 - cst 1) * (m2 + m2 - t + cst 12)

def qA3 (t m1 m2 : E) : E :=
  (m2 - cst 1) * (m2 - (t + t) + smul 3 m1 + cst 15)

def qEA0 (t m1 m2 : E) : E :=
  ((t + (-smul 5 m1 + ((m2 + m2) + cst (-10)))) * t) +
    (((-smul 7 m2 + cst 32) * m1) + (-smul 9 m2 + cst 24))

def qE2 (t m1 _m2 : E) : E := m1 * (cst 8 - t)

def qA2 (_t m1 m2 : E) : E := (m2 + (smul 3 m1 + cst (-1))) * m2

def qW1 (t m1 m2 : E) : E :=
  ((-t + (smul 9 m1 + ((m2 + m2) + cst 6))) * t) +
    (((-m2 + cst (-56)) * m1) + (-smul 15 m2))

def qW2 (t m1 m2 : E) : E := (t + (-smul 5 m1 + cst (-3))) * m2

def qBb (t m1 m2 : E) : E :=
  (smul 3 m1 * t) + (((-m2 + (-smul 3 m1 + cst 1)) * m2) + (-smul 21 m1))

def qB0 (_t _m1 m2 : E) : E := (m2 + cst (-1)) * m2

def qB1 (t m1 m2 : E) : E :=
  ((m1 + m1) * t) + (((-m2 + (-(m1 + m1) + cst 1)) * m2) + (-smul 14 m1))

structure Cols where
  P0 : Column .advice
  X  : Column .advice
  S0 : Column .advice
  P1 : Column .advice
  S1 : Column .advice
  Y  : Column .advice
  Z  : Column .advice
  tag : Column .fixed
  m1  : Column .fixed
  m2  : Column .fixed
  kf  : Column .fixed

section Gates
variable (c : Cols)

/-- Degree-5 gate for the 4 `r2`-bearing row types: Norm-0, E-1, A-1, W-0.
5 constraints: `r2(X0)`, `r2(Y0)`, and 3 merged disjoint-mode equations. -/
def gateR2 (q : Selector) : Configure Unit :=
  gate "r2" q do
    let p0 ← advice c.P0 0
    let x0 ← advice c.X 0; let x1 ← advice c.X 1
    let s0 ← advice c.S0 0
    let p1 ← advice c.P1 0
    let s1 ← advice c.S1 0
    let y0 ← advice c.Y 0; let y1 ← advice c.Y 1
    let z0 ← advice c.Z 0; let z1 ← advice c.Z 1
    let t  ← fixed c.tag
    let m1 ← fixed c.m1
    let m2 ← fixed c.m2
    let kf ← fixed c.kf
    let pN0 := t - cst 6 - smul 4 m1 + smul 3 m2
    let pE1 := t - cst 10 + smul 7 m2
    let pA1 := m1
    let pW0 := m2
    let n0_y1 := smul 3 (y1 - s0 - (s1 + s1)) - sc (p4 10) (sp2_3 x0 + sp2_3_2 y0)
    let n0_z1 := z1 - z0 - sc (p2 30) (x0 + kf * (y0 - x0)) - sc (p2 20) (p0 + kf * (p1 - p0))
    let e1_x1 := x1 - (z0 - p0 - sc (p2 6) p1 - sc (p2 21) (x0 + smul 4 y0))
    let e1_y1 := smul 3 (y1 - s0) - sc (3 * p4 6) s1 - sc (p4 21) (sp2_3 x0 + sp2_3_16 y0)
    -- Eliminate the shared cubics using the preceding spread equation in each mode.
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
    return #[
      ("r2_X0", r2 x0),
      ("r2_Y0", r2 y0),
      ("R2_1", pN0 * n0_y1 + pE1 * e1_x1 + pA1 * a1_x1 + pW0 * w0_x1),
      ("R2_2", pN0 * n0_z1 + pE1 * e1_y1 + pA1 * a1_y1 + pW0 * w0_y1),
      ("R2_3",               pE1 * e1_z1 + pA1 * a1_z1 + pW0 * w0_z1)
    ]

/-- Degree-5 gate owned by `qL.toSelector` for all 12 linear/quadratic modes:
Norm-1, Xor-2, Xor-2W, Maj-2, A-3, EA0, E-2, A-2, W-1, W-2, Bytes-0, Bytes-1.
Only 3 merged constraints! -/
def gateLin (q : Selector) : Configure Unit :=
  gate "lin" q do
    let p0 ← advice c.P0 0
    let x0 ← advice c.X 0; let x1 ← advice c.X 1
    let s0 ← advice c.S0 0
    let p1 ← advice c.P1 0
    let s1 ← advice c.S1 0
    let y0 ← advice c.Y 0; let y1 ← advice c.Y 1
    let z0 ← advice c.Z 0; let z1 ← advice c.Z 1
    let t  ← fixed c.tag
    let m1 ← fixed c.m1
    let m2 ← fixed c.m2
    let kf ← fixed c.kf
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
    return #[
      ("L_1", indN1 * n1_y1 + m2 * m2_L1 + (t - cst 10) * non10_L1),
      ("L_2", indN1 * n1_z1 + m2 * m2_L2 + (t - cst 10) * non10_L2),
      ("L_3", (t - cst 10) * non10_L3)
    ]

end Gates

def configure : Configure Unit := do
  let P0 ← adviceColumn
  let X  ← adviceColumn
  let S0 ← adviceColumn
  let P1 ← adviceColumn
  let S1 ← adviceColumn
  let Y  ← adviceColumn
  let Z  ← adviceColumn
  let tag ← fixedColumn
  let m1  ← fixedColumn
  let m2  ← fixedColumn
  let kf  ← fixedColumn
  let _committed ← instanceColumn
  let inst ← instanceColumn
  enableEquality X
  enableEquality Z
  enableEquality inst
  let qL  ← complexSelector
  let tTag    ← lookupTableColumn
  let tPlain  ← lookupTableColumn
  let tSpread ← lookupTableColumn
  let qR2 ← selector
  let c : Cols := { P0, X, S0, P1, S1, Y, Z, tag, m1, m2, kf }
  batchedLookup "spread" (some qL) do
    let g  ← fixed tag
    let a0 ← advice P0
    let a1 ← advice P1
    let b0 ← advice S0
    let b1 ← advice S1
    return #[(#[g, tagMapE g], tTag), (#[a0, a1], tPlain), (#[b0, b1], tSpread)]
  gateR2 c qR2
  gateLin c qL.toSelector

def configured : CS := Backend.compile configure

set_option maxRecDepth 100000 in
theorem gates_valid : configured.gates.toList.all GateSpec.valid = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem lookups_valid : configured.lookups.toList.all BatchedLookup.valid = true := by decide +kernel

end II2
