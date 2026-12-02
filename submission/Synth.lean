import Solution.MidnightSHA256Pareto.Config
import Clean.Specs.SHA256
import Midnight.SHA256.Tables
import Midnight.SHA256.WitnessIR
import Midnight.SHA256.Semantics.Formal
import Challenge.Instances.MidnightSHA256Pareto.Interface

/-! # II2-9fix-3D Circuit Synthesis

Closed-form operation stream for the 7-advice, 9-non-perm-fixed, 1-step-rotation SHA-256 circuit:
24 one-cell byte regions in `cX`, one main region of 2,015 rows (`24 + 2015 = 2039 ≤ 2040`),
and 3 lookup table loads of 1,873 rows. -/
namespace II2
open Halo2 Midnight Midnight.Keygen
open Midnight.SHA256
open Challenge.Instances.MidnightSHA256Pareto

abbrev Cell := AssignedCell F
abbrev Op := RegionOperation F
abbrev U := U64Expr F
abbrev FX := FExpr F

def cleanGates : List (Halo2.Gate F) :=
  configured.gates.toList.attach.map fun ⟨g, hg⟩ =>
    g.toClean ((List.all_eq_true.mp gates_valid) g hg)

def cleanLookups : List (Halo2.LookupArgument F) :=
  configured.lookups.toList.attach.flatMap fun ⟨l, hl⟩ =>
    l.toClean ((List.all_eq_true.mp lookups_valid) l hl)

/-- All gate and lookup enables owned by selector `s` at `row`.
- `s = 0` (`qL`): enables `gateLin` AND both tuples of the `spread` batched lookup.
- `s = 1` (`qR2`): enables `gateR2`. -/
def activation (s row : Nat) : List Op :=
  (cleanGates.filter (·.selector.index == s)).map (fun g => .enableGate g row) ++
    (cleanLookups.filter (·.masterSelector.index == s)).map
      (fun l => .enableLookup l [⟨s, false⟩] row)

/-! ## Table (1,873 rows ≤ 2,040) -/

/-- `(tag0, width0, width1)` per row type; slot 1 tag is `tagMapInt tag0`. -/
def rowTypes : List (Int × Nat × Nat) :=
  [(10, 10, 10), (8, 8, 8), (7, 7, 10), (6, 6, 5),
   (3, 3, 4), (4, 3, 7), (5, 6, 7), (0, 0, 4)]

/-- Distinct `(tagCode, width)` segments emitted into the 3 table columns (total 1,873 rows). -/
def tableSegments : List (Int × Nat) :=
  [(10, 10), (8, 8), (7, 7), (6, 6), (14, 5), (3, 3), (38, 4),
   (4, 3), (28, 7), (5, 6), (20, 7), (0, 0), (80, 4)]

def spreadRowsOf (code : Int) (width : Nat) : List (F × F × F) :=
  (List.range (2 ^ width)).map fun (x : Nat) => ((code : F), (x : F), (SHA256.spread x : F))

def tableRows : List (F × F × F) :=
  tableSegments.flatMap fun (c, w) => spreadRowsOf c w

/-- Table columns are fixed 4, 5, 6 (after tag=0, m1=1, m2=2, kf=3). -/
def tables : Circuit F Unit := do
  loadTable ⟨⟨4⟩⟩ (tableRows.map (·.1))
  loadTable ⟨⟨5⟩⟩ (tableRows.map (·.2.1))
  loadTable ⟨⟨6⟩⟩ (tableRows.map (·.2.2))

/-! ## Columns -/

def cP0 : Column .advice := ⟨0⟩
def cX  : Column .advice := ⟨1⟩
def cS0 : Column .advice := ⟨2⟩
def cP1 : Column .advice := ⟨3⟩
def cS1 : Column .advice := ⟨4⟩
def cY  : Column .advice := ⟨5⟩
def cZ  : Column .advice := ⟨6⟩

def fTag : Column .fixed := ⟨0⟩
def fM1  : Column .fixed := ⟨1⟩
def fM2  : Column .fixed := ⟨2⟩
def fK   : Column .fixed := ⟨3⟩

def cell (self : RegionIndex) (col : Column .advice) (row : Nat) : Cell := .of self row col

/-! ## Witness helpers -/

def rd (c : Cell) : U := WitnessIR.readNat c
def uc (n : Nat) : U := .const (UInt64.ofNat n)
def fx (c : Cell) : FX := .expr c
def fc (x : F) : FX := .const x
def fn (n : Nat) : FX := .const (n : F)
def fsub (a b : FX) : FX := a + fc (-1) * b

def nat (col : Column .advice) (row : Nat) (v : U) : Op := .assignAdvice col row (WitnessIR.program v)
def fld (col : Column .advice) (row : Nat) (e : FX) : Op := .assignAdvice col row (.ofFExpr e)

def copyOps (self : RegionIndex) (src : Cell) (col : Column .advice) (row : Nat) : List Op :=
  [.assignAdvice col row (.ofFExpr (.expr src)), .constrainEqual (.of self row col) src.cell]

def fixF (col : Column .fixed) (row : Nat) (v : F) : Op := .assignFixed col row v
def fixI (col : Column .fixed) (row : Nat) (v : Int) : Op := .assignFixed col row (v : F)

/-- Assign lookup slots `(P0, S0, P1, S1)`, fixed `(tag, m1, m2, kf)`, and enable `qL` (selector 0). -/
def rowOps (self : RegionIndex) (row : Nat) (tg m1 m2 : Int) (kf : F) (v0 v1 : U) : List Op :=
  [nat cP0 row v0, nat cS0 row (WitnessIR.spread32 (rd (cell self cP0 row))),
   nat cP1 row v1, nat cS1 row (WitnessIR.spread32 (rd (cell self cP1 row))),
   fixI fTag row tg, fixI fM1 row m1, fixI fM2 row m2, fixF fK row kf] ++ activation 0 row

/-- 2-bit low/high bit field expressions matching `W-0` and `A-1` gates. -/
def bLoF (y : FX) : FX :=
  fc ((1 : F) / 3) * (y * (y + fc (-2)) * (fc 2 * y + fc (-5)))
def bHiF (y : FX) : FX := fc ((1 : F) / 2) * fsub y (bLoF y)
def sp2F (y : FX) : FX :=
  y * (fc (-(4 : F) / 3) + y * (fc 3 + fc (-(2 : F) / 3) * y))

/-! ## SHA-256 constants -/

def iv (i : Nat) : Nat := Specs.SHA256.H0.toArray[i]!
def kc (t : Nat) : Nat := (Specs.SHA256.K.toArray[t]!).toNat
def a0 (i : Nat) : Nat := iv i
def e0 (i : Nat) : Nat := iv (4 + i)
def wConst (t : Nat) : Nat := if t = 6 then 0x80000000 else if t = 15 then 192 else 0
def sp (x : Nat) : Nat := SHA256.spread x
def m32 (x : Nat) : Nat := x % 2 ^ 32

def t1Const : Nat :=
  iv 7 + Specs.SHA256.upperSigma1 (iv 4) + Specs.SHA256.Ch (iv 4) (iv 5) (iv 6) + kc 0
def t2Const : Nat := Specs.SHA256.upperSigma0 (iv 0) + Specs.SHA256.Maj (iv 0) (iv 1) (iv 2)

def s1Const (t : Nat) : Bool := decide (t ≤ 17)
def s0Const (t : Nat) : Bool := decide (21 ≤ t ∧ t ≤ 30)
def constW (t : Nat) : Bool := decide (6 ≤ t ∧ t ≤ 15)

def schedConst (t : Nat) : Nat :=
  (if s1Const t then Specs.SHA256.lowerSigma1 (wConst (t - 2)) else 0) +
  (if s0Const t then Specs.SHA256.lowerSigma0 (wConst (t - 15)) else 0) +
  (if constW (t - 7) then wConst (t - 7) else 0) +
  (if constW (t - 16) then wConst (t - 16) else 0)

/-! ## Closed-form row layout -/

def zeroRow : Nat := 0
def w0Row   : Nat := 2
def e1Row   : Nat := 4
def a1Row   : Nat := 8

def wordRows (t : Nat) : Nat :=
  if t ≤ 5 then 6
  else if t ≤ 15 then 0
  else if t ≤ 17 then 7
  else if t ≤ 20 then 10
  else if t ≤ 30 then 7
  else if t ≤ 61 then 10
  else 6  -- t = 62, 63: unreduced σ1 + σ0 chained straight into c1!

def roundRows (t : Nat) : Nat :=
  if t < 63 then 24 else 15

def base : Nat → Nat
  | 0 => 12
  | 1 => 12
  | t + 1 => base t + wordRows t + roundRows t

/-- Start row of round `t`'s `c1` block (`1 ≤ t ≤ 63`). -/
def rnd (t : Nat) : Nat := base t + wordRows t

/-- Start row of `W[t]`'s W-unit (`1 ≤ t ≤ 5` or `16 ≤ t ≤ 61`). -/
def wRow (t : Nat) : Nat :=
  if t ≤ 5 then base t + 2
  else rnd t - 4

/-- Start row of digest word `i` (`i < 8`), starting at `base 64 + 1` (= 1982).
Words 0..3 take 4 rows each, word 4 takes 5 rows, words 5..7 take 4 rows each. -/
def digRow (i : Nat) : Nat :=
  if i ≤ 4 then base 64 + 1 + 4 * i else base 64 + 2 + 4 * i

/-! ## Cell addresses -/

def byteCell (first i : Nat) : Cell := .of (first + i) 0 cX
def zeroCell (self : RegionIndex) : Cell := cell self cZ 1

def wPlain (self : RegionIndex) (t : Nat) : Cell :=
  if t = 0 then cell self cZ 4
  else if t ≤ 5 then cell self cZ (wRow t)
  else if t ≤ 15 then zeroCell self
  else if t ≤ 61 then cell self cZ (wRow t)
  else cell self cZ (rnd t) -- W[62], W[63] unreduced, chained straight into c1's Z(rnd t)!

def wSig0 (self : RegionIndex) (t : Nat) : Cell := cell self cX (wRow t + 3)
def wSig1 (self : RegionIndex) (t : Nat) : Cell := cell self cZ (wRow t + 3)

/-- Row of `A_t` (`1 ≤ t ≤ 63`). `A_1` is at `a1Row`; `A_{t+1}` (`t ≥ 1`) is at `rnd t + 15`. -/
def aRow (t : Nat) : Nat := if t ≤ 1 then a1Row else rnd (t - 1) + 15
/-- Row of `E_t` (`1 ≤ t ≤ 63`). `E_1` is at `e1Row`; `E_{t+1}` (`t ≥ 1`) is at `rnd t + 20`. -/
def eRow (t : Nat) : Nat := if t ≤ 1 then e1Row else rnd (t - 1) + 20

def aPlain (self : RegionIndex) (t : Nat) : Cell := cell self cZ (aRow t + 1)
def aSp    (self : RegionIndex) (t : Nat) : Cell := cell self cX (aRow t + 3)
def aSig   (self : RegionIndex) (t : Nat) : Cell := cell self cZ (aRow t + 3)
def aPair  (self : RegionIndex) (t : Nat) : Cell := cell self cZ (aRow t + 4)

def ePlain (self : RegionIndex) (t : Nat) : Cell := cell self cZ (eRow t + 1)
def eSp    (self : RegionIndex) (t : Nat) : Cell := cell self cX (eRow t + 3)
def eSig   (self : RegionIndex) (t : Nat) : Cell := cell self cZ (eRow t + 3)

/-! ## Unit constructors -/

/-- Zero anchor at rows `0, 1`: `A-3` (`Z1 = X0 + X1`) with `X0 = X1 = Z1` forces `Z(1) = 0`. -/
def zeroUnitOps (self : RegionIndex) : List Op :=
  [nat cZ 1 (uc 0)] ++
  copyOps self (zeroCell self) cX 0 ++
  copyOps self (zeroCell self) cX 1 ++
  rowOps self 0 10 1 (-1) 0 (uc 0) (uc 0)

/-- Pack 4 input bytes into a big-endian 32-bit word at `Z(r + 2)`. -/
def bytesInOps (self : RegionIndex) (r : Nat) (b0 b1 b2 b3 : Cell) : List Op :=
  copyOps self b0 cX r ++ copyOps self b1 cZ r ++
  rowOps self r 8 1 (-2) 0 (rd (cell self cX r)) (rd (cell self cZ r)) ++
  [fld cY (r + 1) (fc (p2 8) * fx (cell self cP0 r) + fx (cell self cP1 r))] ++
  copyOps self b2 cX (r + 1) ++ copyOps self b3 cZ (r + 1) ++
  rowOps self (r + 1) 8 1 0 0 (rd (cell self cX (r + 1))) (rd (cell self cZ (r + 1))) ++
  [fld cZ (r + 2) (fc (p2 16) * fx (cell self cY (r + 1)) +
    fc (p2 8) * fx (cell self cP0 (r + 1)) + fx (cell self cP1 (r + 1)))]

/-- Unpack `(src + iv) mod 2^32` into 4 bytes at `X(r), Z(r), X(r+1), Z(r+1)` using inverted carry
in `EA0` at row `r + 2`, constraining `Z(r + 3) = src`. Height = 4 rows. -/
def bytesOutOps (self : RegionIndex) (r : Nat) (src : Cell) (ivVal : Nat) : List Op :=
  let tot : List U := [rd src, uc ivVal]
  let wv : U := WitnessIR.sum32 tot
  let invCarry : U := .lxor (uc 15) (WitnessIR.carry32 tot)
  let kfInv : F := 15 * p2 32 - (ivVal : F)
  [nat cX r (WitnessIR.limb wv (24, 8)), nat cZ r (WitnessIR.limb wv (16, 8))] ++
  rowOps self r 8 1 (-2) 0 (rd (cell self cX r)) (rd (cell self cZ r)) ++
  [fld cY (r + 1) (fc (p2 8) * fx (cell self cP0 r) + fx (cell self cP1 r)),
   nat cX (r + 1) (WitnessIR.limb wv (8, 8)), nat cZ (r + 1) (WitnessIR.limb wv (0, 8))] ++
  rowOps self (r + 1) 8 1 0 0 (rd (cell self cX (r + 1))) (rd (cell self cZ (r + 1))) ++
  [fld cZ (r + 2) (fc (p2 16) * fx (cell self cY (r + 1)) +
    fc (p2 8) * fx (cell self cP0 (r + 1)) + fx (cell self cP1 (r + 1)))] ++
  copyOps self (zeroCell self) cX (r + 2) ++
  rowOps self (r + 2) 0 0 0 kfInv (uc 0) invCarry ++
  copyOps self src cZ (r + 3)

/-- Digest word 4 (`H[4] = (c3_63 + a60 + iv4) mod 2^32`): forward `EA0` at `r`, `Z(r+1) = wv`,
then `Bytes-0/1` at `r+2, r+3`, constraining `Z(r+4) = Z(r+1)`. Height = 5 rows. -/
def bytesOut4Ops (self : RegionIndex) (r : Nat) (addCell srcCell : Cell) (ivVal : Nat) : List Op :=
  let tot : List U := [rd (cell self cX r), rd (cell self cZ r), uc ivVal]
  let wv : U := rd (cell self cZ (r + 1))
  copyOps self addCell cX r ++ copyOps self srcCell cZ r ++
  rowOps self r 0 0 0 (ivVal : F) (uc 0) (WitnessIR.carry32 tot) ++
  [nat cZ (r + 1) (WitnessIR.sum32 tot),
   nat cX (r + 2) (WitnessIR.limb wv (24, 8)), nat cZ (r + 2) (WitnessIR.limb wv (16, 8))] ++
  rowOps self (r + 2) 8 1 (-2) 0 (rd (cell self cX (r + 2))) (rd (cell self cZ (r + 2))) ++
  [fld cY (r + 3) (fc (p2 8) * fx (cell self cP0 (r + 2)) + fx (cell self cP1 (r + 2))),
   nat cX (r + 3) (WitnessIR.limb wv (8, 8)), nat cZ (r + 3) (WitnessIR.limb wv (0, 8))] ++
  rowOps self (r + 3) 8 1 0 0 (rd (cell self cX (r + 3))) (rd (cell self cZ (r + 3))) ++
  copyOps self (cell self cZ (r + 1)) cZ (r + 4)

/-- 3-row Xor normalisation (`r, r+1, r+2`), writing output to `Z(r+3)` (and `Y(r+3) = carry` if
`beforeW = true`). When `accIn = none`, `Z(r)` is already assigned by the preceding block. -/
def xorNormOps (self : RegionIndex) (r : Nat) (accIn : Option Cell)
    (add1 sIn : Cell) (kf : Nat) (beforeW : Bool := false) : List Op :=
  let s : U := rd (cell self cX (r + 2))
  let u : U := WitnessIR.evenBits s
  let v : U := WitnessIR.oddBits s
  let y1e : FX := fc (p4 10) * (sp2F (fx (cell self cX r)) + fc 2 * sp2F (fx (cell self cY r))) +
    fx (cell self cS0 r) + fc 2 * fx (cell self cS1 r)
  let z1e : FX := fx (cell self cZ r) + fc (p2 30) * fx (cell self cX r) +
    fc (p2 20) * fx (cell self cP0 r)
  let y2e : FX := fc (p4 10) * fx (cell self cY (r + 1)) +
    fx (cell self cS0 (r + 1)) + fc 2 * fx (cell self cS1 (r + 1))
  let z2e : FX := fx (cell self cZ (r + 1)) + fc (p2 10) * fx (cell self cP0 (r + 1)) +
    fx (cell self cX (r + 1))
  let tailOps : List Op :=
    if beforeW then
      let tot : List U := [rd (cell self cZ r), rd (cell self cX (r + 1)), u, uc kf]
      rowOps self (r + 2) 10 0 1 (kf : F) (WitnessIR.limb u (0, 10)) (WitnessIR.limb v (0, 10)) ++
      [nat cY (r + 3) (WitnessIR.carry32 tot), nat cZ (r + 3) (WitnessIR.sum32 tot)]
    else
      rowOps self (r + 2) 10 1 1 (kf : F) (WitnessIR.limb u (0, 10)) (WitnessIR.limb v (0, 10)) ++
      [fld cZ (r + 3) (fx (cell self cZ (r + 2)) + fx (cell self cP0 (r + 2)) + fn kf)]
  (match accIn with | some c => copyOps self c cZ r | none => []) ++
  copyOps self add1 cX (r + 1) ++
  copyOps self sIn cX (r + 2) ++
  [nat cX r (WitnessIR.limb u (30, 2)), nat cY r (WitnessIR.limb v (30, 2))] ++
  rowOps self r 10 0 0 0 (WitnessIR.limb u (20, 10)) (WitnessIR.limb v (20, 10)) ++
  activation 1 r ++
  [fld cY (r + 1) y1e, fld cZ (r + 1) z1e] ++
  rowOps self (r + 1) 10 2 0 0 (WitnessIR.limb u (10, 10)) (WitnessIR.limb v (10, 10)) ++
  [fld cY (r + 2) y2e, fld cZ (r + 2) z2e] ++
  tailOps

/-- 3-row Maj/Ch normalisation (`r, r+1, r+2`), chained from `Z(r)` (`accIn`), writing `Z(r+3)`.
- `neg1 = false`: `sTot = s1 + s2 + kf` (`Maj-1+`, `m2 = 1`).
- `neg1 = true`:  `sTot = (spreadMask - s1) + s2 + kfExtra` (`Maj-1-`, `m2 = -1`, `kf = spreadMask + kfExtra`). -/
def majNormOps (self : RegionIndex) (r : Nat) (s1 s2 : Cell) (kfExtra : Nat) (neg1 : Bool) : List Op :=
  let s : U :=
    if neg1 then
      WitnessIR.sum [WitnessIR.negateSpread (rd (cell self cX (r + 1))),
        rd (cell self cX (r + 2)), uc kfExtra]
    else
      WitnessIR.sum [rd (cell self cX (r + 1)), rd (cell self cX (r + 2)), uc kfExtra]
  let u : U := WitnessIR.evenBits s
  let v : U := WitnessIR.oddBits s
  let m2_1 : Int := if neg1 then -1 else 1
  let sgnF : F := if neg1 then -1 else 1
  let kf2 : F := if neg1 then ((spreadMask + kfExtra : Nat) : F) else (kfExtra : F)
  let y1e : FX := fc (p4 10) * (sp2F (fx (cell self cX r)) + fc 2 * sp2F (fx (cell self cY r))) +
    fx (cell self cS0 r) + fc 2 * fx (cell self cS1 r)
  let z1e : FX := fx (cell self cZ r) + fc (p2 30) * fx (cell self cY r) +
    fc (p2 20) * fx (cell self cP1 r)
  let y2e : FX := fc (p4 10) * fx (cell self cY (r + 1)) +
    fx (cell self cS0 (r + 1)) + fc 2 * fx (cell self cS1 (r + 1)) +
    fc (-sgnF * (p4 10)⁻¹) * fx (cell self cX (r + 1))
  let z2e : FX := fx (cell self cZ (r + 1)) + fc (p2 10) * fx (cell self cP1 (r + 1))
  copyOps self s1 cX (r + 1) ++
  copyOps self s2 cX (r + 2) ++
  [nat cX r (WitnessIR.limb u (30, 2)), nat cY r (WitnessIR.limb v (30, 2))] ++
  rowOps self r 10 0 0 1 (WitnessIR.limb u (20, 10)) (WitnessIR.limb v (20, 10)) ++
  activation 1 r ++
  [fld cY (r + 1) y1e, fld cZ (r + 1) z1e] ++
  rowOps self (r + 1) 10 2 m2_1 1 (WitnessIR.limb u (10, 10)) (WitnessIR.limb v (10, 10)) ++
  [fld cY (r + 2) y2e, fld cZ (r + 2) z2e] ++
  rowOps self (r + 2) 10 1 2 kf2 (WitnessIR.limb u (0, 10)) (WitnessIR.limb v (0, 10)) ++
  [fld cZ (r + 3) (fx (cell self cZ (r + 2)) + fx (cell self cP1 (r + 2)))]

/-- 4-row E unit (`r..r+3`): `EA0` at `r`, `E-1` at `r+1`, `E-2` at `r+2`, outputs at `r+3`.
When `zIn = none`, `Z(r)` is already assigned. -/
def eUnitOps (self : RegionIndex) (r : Nat) (zIn : Option Cell) (xIn : Cell) (kf : Nat) : List Op :=
  let tot : List U := [rd (cell self cX r), rd (cell self cZ r), uc kf]
  let e : U := rd (cell self cZ (r + 1))
  let x2e : FX := fsub (fx (cell self cZ (r + 1)))
    (fx (cell self cP0 (r + 1)) + fc (p2 6) * fx (cell self cP1 (r + 1)) +
     fc (p2 21) * fx (cell self cX (r + 1)) + fc (p2 23) * fx (cell self cY (r + 1)))
  let y2e : FX := fx (cell self cS0 (r + 1)) + fc (p4 6) * fx (cell self cS1 (r + 1)) +
    fc (p4 21) * sp2F (fx (cell self cX (r + 1))) + fc (p4 23) * sp2F (fx (cell self cY (r + 1)))
  let z2e : FX := fc (wE 0) * fx (cell self cS0 (r + 1)) + fc (wE 6) * fx (cell self cS1 (r + 1)) +
    fc (wE 21) * sp2F (fx (cell self cX (r + 1))) + fc (wE 23) * sp2F (fx (cell self cY (r + 1)))
  let x3e : FX := fx (cell self cY (r + 2)) + fc (p4 25) * fx (cell self cS0 (r + 2)) +
    fc (p4 11) * fx (cell self cS1 (r + 2))
  let z3e : FX := fx (cell self cZ (r + 2)) + fc (wE 25) * fx (cell self cS0 (r + 2)) +
    fc (wE 11) * fx (cell self cS1 (r + 2))
  (match zIn with | some c => copyOps self c cZ r | none => []) ++
  copyOps self xIn cX r ++
  rowOps self r 0 0 0 (kf : F) (uc 0) (WitnessIR.carry32 tot) ++
  [nat cZ (r + 1) (WitnessIR.sum32 tot),
   nat cX (r + 1) (WitnessIR.limb e (21, 2)),
   nat cY (r + 1) (WitnessIR.limb e (23, 2))] ++
  rowOps self (r + 1) 6 0 0 0 (WitnessIR.limb e (0, 6)) (WitnessIR.limb e (6, 5)) ++
  activation 1 (r + 1) ++
  [fld cX (r + 2) x2e, fld cY (r + 2) y2e, fld cZ (r + 2) z2e] ++
  rowOps self (r + 2) 7 1 0 0 (WitnessIR.limb e (25, 7)) (WitnessIR.limb e (11, 10)) ++
  [fld cX (r + 3) x3e, fld cZ (r + 3) z3e]

/-- 4-row or 5-row A unit (`r..r+3`, plus `r+4` when `prevSp = some _`):
`EA0` at `r`, `A-1` at `r+1`, `A-2` at `r+2`, outputs at `r+3`, optional `A-3` (`aPair`) at `r+3..r+4`. -/
def aUnitOps (self : RegionIndex) (r : Nat) (zIn : Option Cell) (kf : Nat)
    (prevSp : Option Cell) : List Op :=
  let tot : List U := [rd (cell self cX r), rd (cell self cZ r), uc kf]
  let a : U := rd (cell self cZ (r + 1))
  let x2e : FX := fsub (fx (cell self cZ (r + 1)))
    (fx (cell self cX (r + 1)) + fc 4 * fx (cell self cP0 (r + 1)) +
     fc (p2 12) * fx (cell self cY (r + 1)) + fc (p2 22) * fx (cell self cP1 (r + 1)))
  let y2e : FX := sp2F (fx (cell self cX (r + 1))) + fc (p4 2) * fx (cell self cS0 (r + 1)) +
    fc (p4 12) * sp2F (fx (cell self cY (r + 1))) + fc (p4 22) * fx (cell self cS1 (r + 1))
  let z2e : FX := fc (wA 0) * sp2F (fx (cell self cX (r + 1))) +
    fc (wA 2) * fx (cell self cS0 (r + 1)) +
    fc (wA 12) * bLoF (fx (cell self cY (r + 1))) +
    fc (wA 13) * bHiF (fx (cell self cY (r + 1))) +
    fc (wA 22) * fx (cell self cS1 (r + 1))
  let x3e : FX := fx (cell self cY (r + 2)) + fc (p4 14) * fx (cell self cS0 (r + 2))
  let z3e : FX := fx (cell self cZ (r + 2)) + fc (wA 14) * fx (cell self cS0 (r + 2))
  let pairOps : List Op :=
    match prevSp with
    | none => []
    | some prev =>
      rowOps self (r + 3) 10 1 (-1) 0 (uc 0) (uc 0) ++
      copyOps self prev cX (r + 4) ++
      [fld cZ (r + 4) (fx (cell self cX (r + 3)) + fx (cell self cX (r + 4)))]
  (match zIn with | some c => copyOps self c cZ r | none => []) ++
  copyOps self (zeroCell self) cX r ++
  rowOps self r 0 0 0 (kf : F) (uc 0) (WitnessIR.carry32 tot) ++
  [nat cZ (r + 1) (WitnessIR.sum32 tot),
   nat cX (r + 1) (WitnessIR.limb a (0, 2)),
   nat cY (r + 1) (WitnessIR.limb a (12, 2))] ++
  rowOps self (r + 1) 10 1 0 0 (WitnessIR.limb a (2, 10)) (WitnessIR.limb a (22, 10)) ++
  activation 1 (r + 1) ++
  [fld cX (r + 2) x2e, fld cY (r + 2) y2e, fld cZ (r + 2) z2e] ++
  rowOps self (r + 2) 8 1 1 0 (WitnessIR.limb a (14, 8)) (uc 0) ++
  [fld cX (r + 3) x3e, fld cZ (r + 3) z3e] ++
  pairOps

/-- 4-row W unit (`r..r+3`): `W-0` at `r`, `W-1` at `r+1`, `W-2` at `r+2`, outputs `σ0` at `X(r+3)`
and `σ1` at `Z(r+3)`. `Z(r)` is already assigned (`w_plain`); if `carryZero = true` (W[1..5]),
assigns `Y(r) = 0`, otherwise `Y(r)` was already assigned by `Xor-2W`. -/
def wUnitOps (self : RegionIndex) (r : Nat) (carryZero : Bool) : List Op :=
  let w : U := rd (cell self cZ r)
  let x1e : FX := fsub (fx (cell self cZ r))
    (fx (cell self cP0 r) + fc 8 * fx (cell self cP1 r) + fc (p2 17) * fx (cell self cX r))
  let y1e : FX := fc (f0 0) * fx (cell self cS0 r) + fc (f0 3) * fx (cell self cS1 r) +
    fc (f0 17) * bLoF (fx (cell self cX r)) + fc (f0 18) * bHiF (fx (cell self cX r))
  let z1e : FX := fc (f1 0) * fx (cell self cS0 r) + fc (f1 3) * fx (cell self cS1 r) +
    fc (f1 17) * bLoF (fx (cell self cX r)) + fc (f1 18) * bHiF (fx (cell self cX r))
  let x2e : FX := fsub (fx (cell self cX (r + 1)))
    (fc (p2 7) * fx (cell self cP0 (r + 1)) + fc (p2 10) * fx (cell self cP1 (r + 1)))
  let y2e : FX := fx (cell self cY (r + 1)) +
    fc (f0 7) * fx (cell self cS0 (r + 1)) + fc (f0 10) * fx (cell self cS1 (r + 1))
  let z2e : FX := fx (cell self cZ (r + 1)) +
    fc (f1 7) * fx (cell self cS0 (r + 1)) + fc (f1 10) * fx (cell self cS1 (r + 1))
  let x3e : FX := fx (cell self cY (r + 2)) +
    fc (f0 19) * fx (cell self cS0 (r + 2)) + fc (f0 25) * fx (cell self cS1 (r + 2))
  let z3e : FX := fx (cell self cZ (r + 2)) +
    fc (f1 19) * fx (cell self cS0 (r + 2)) + fc (f1 25) * fx (cell self cS1 (r + 2))
  [nat cX r (WitnessIR.limb w (17, 2))] ++
  (if carryZero then [nat cY r (uc 0)] else []) ++
  rowOps self r 3 0 1 0 (WitnessIR.limb w (0, 3)) (WitnessIR.limb w (3, 4)) ++
  activation 1 r ++
  [fld cX (r + 1) x1e, fld cY (r + 1) y1e, fld cZ (r + 1) z1e] ++
  rowOps self (r + 1) 4 0 0 0 (WitnessIR.limb w (7, 3)) (WitnessIR.limb w (10, 7)) ++
  [fld cX (r + 2) x2e, fld cY (r + 2) y2e, fld cZ (r + 2) z2e] ++
  rowOps self (r + 2) 5 0 1 0 (WitnessIR.limb w (19, 6)) (WitnessIR.limb w (25, 7)) ++
  [fld cX (r + 3) x3e, fld cZ (r + 3) z3e]

/-! ## Full main region assembly -/

def prefixOps (first self : RegionIndex) : List Op :=
  zeroUnitOps self ++
  bytesInOps self w0Row (byteCell first 0) (byteCell first 1) (byteCell first 2) (byteCell first 3) ++
  eUnitOps self e1Row none (zeroCell self) (m32 (iv 3 + t1Const)) ++
  aUnitOps self a1Row (some (wPlain self 0)) (m32 (t1Const + t2Const)) none

def wordOps (first self : RegionIndex) (t : Nat) : List Op :=
  if t ≤ 5 then
    bytesInOps self (base t) (byteCell first (4 * t)) (byteCell first (4 * t + 1))
      (byteCell first (4 * t + 2)) (byteCell first (4 * t + 3)) ++
    wUnitOps self (base t + 2) true
  else if t ≤ 15 then []
  else if t ≤ 61 then
    (if s1Const t then
      xorNormOps self (base t) (some (wPlain self (t - 7))) (wPlain self (t - 16))
        (wSig0 self (t - 15)) (schedConst t) true
    else if s0Const t then
      xorNormOps self (base t) (some (wPlain self (t - 7))) (wPlain self (t - 16))
        (wSig1 self (t - 2)) (schedConst t) true
    else
      xorNormOps self (base t) (some (wPlain self (t - 7))) (wPlain self (t - 16))
        (wSig1 self (t - 2)) (schedConst t) false ++
      xorNormOps self (base t + 3) none (zeroCell self) (wSig0 self (t - 15)) 0 true) ++
    wUnitOps self (wRow t) false
  else
    -- t = 62, 63: unreduced W[t] chained straight into Z(rnd t) of c1!
    xorNormOps self (base t) (some (wPlain self (t - 7))) (wPlain self (t - 16))
      (wSig1 self (t - 2)) (schedConst t) false ++
    xorNormOps self (base t + 3) none (zeroCell self) (wSig0 self (t - 15)) 0 false

def roundOps (self : RegionIndex) (t : Nat) : List Op :=
  let r := rnd t
  let hCell : Cell := if 4 ≤ t then ePlain self (t - 3) else zeroCell self
  let dCell : Cell := if 4 ≤ t then aPlain self (t - 3) else zeroCell self
  let kfT1 : Nat := kc t + (if 4 ≤ t then 0 else e0 (3 - t)) +
    (if constW t then wConst t else 0)
  let c1Acc : Option Cell := if 62 ≤ t then none else some (wPlain self t)
  -- c1: Sig1(e_t) + W[t] + h + K[t]
  xorNormOps self r c1Acc hCell (eSig self t) kfT1 false ++
  -- c2: Ch1(e_t, f)
  (if 2 ≤ t then
    majNormOps self (r + 3) (eSp self t) (eSp self (t - 1)) 0 false
  else
    majNormOps self (r + 3) (zeroCell self) (eSp self t) (sp (e0 0)) false) ++
  -- c3: Ch2(~e_t, g)
  (if 3 ≤ t then
    majNormOps self (r + 6) (eSp self t) (eSp self (t - 2)) 0 true
  else
    majNormOps self (r + 6) (eSp self t) (zeroCell self) (sp (e0 (2 - t))) true) ++
  -- c4: Sig0(a_t) + T1 (chained from Z(r+9) = c3!)
  xorNormOps self (r + 9) none (zeroCell self) (aSig self t) 0 false ++
  -- c5: Maj(a_t, b, c) + c4
  (if 3 ≤ t then
    majNormOps self (r + 12) (aPair self t) (aSp self (t - 2)) 0 false
  else if t = 2 then
    majNormOps self (r + 12) (zeroCell self) (aPair self 2) (sp (a0 0)) false
  else
    majNormOps self (r + 12) (zeroCell self) (aSp self 1) (sp (a0 0) + sp (a0 1)) false) ++
  -- For t < 63, emit A_{t+1} (chained from c5!) and E_{t+1} (from c3 + d)
  (if t < 63 then
    aUnitOps self (r + 15) none 0 (some (aSp self t)) ++
    eUnitOps self (r + 20) (some (cell self cZ (r + 9))) dCell (if 4 ≤ t then 0 else a0 (3 - t))
  else [])

def digestOps (self : RegionIndex) (i : Nat) : List Op :=
  match i with
  | 0 => bytesOutOps self (digRow 0) (cell self cZ (base 64)) (iv 0)
  | 1 => bytesOutOps self (digRow 1) (aPlain self 63) (iv 1)
  | 2 => bytesOutOps self (digRow 2) (aPlain self 62) (iv 2)
  | 3 => bytesOutOps self (digRow 3) (aPlain self 61) (iv 3)
  | 4 => bytesOut4Ops self (digRow 4) (aPlain self 60) (cell self cZ (rnd 63 + 9)) (iv 4)
  | 5 => bytesOutOps self (digRow 5) (ePlain self 63) (iv 5)
  | 6 => bytesOutOps self (digRow 6) (ePlain self 62) (iv 6)
  | _ => bytesOutOps self (digRow 7) (ePlain self 61) (iv 7)

def mainOps (first self : RegionIndex) : List Op :=
  prefixOps first self ++
  (List.range 63).flatMap (fun j => wordOps first self (j + 1) ++ roundOps self (j + 1)) ++
  (List.range 8).flatMap (digestOps self)

def digestCell (self : RegionIndex) (j : Nat) : Cell :=
  let w := j / 4
  let r := if w = 4 then digRow 4 + 2 else digRow w
  match j % 4 with
  | 0 => cell self cX r
  | 1 => cell self cZ r
  | 2 => cell self cX (r + 1)
  | _ => cell self cZ (r + 1)

open Midnight.SHA256.Semantics in
def main : Circuit F (Var Interface.Output F) := fun first =>
  (Vector.ofFn fun j : Fin 32 => digestCell (first + 24) j.val,
   (List.finRange 24).map (fun i => Operation.region "byte"
      [.assignAdvice cX 0 Preimage.privatePrograms[i]]) ++
     [.region "main" (mainOps first (first + 24))] ++ tables.operations 0,
   first + 25)

def blank : Circuit F (Var Interface.Output F) :=
  fun i => (Vector.ofFn fun _ => default, List.replicate 25 (.region "" []), i + 25)

open Midnight.SHA256.Semantics in
def configureWithCounts (_ : Unit) : Halo2.Configure F ConfigureCounts := do
  let start ← Preimage.startCounts
  II2.configure
  return start

def synthesizeFrom (start : ConfigureCounts) (_ : Var Interface.Input F) :
    Circuit F (Var Interface.Output F) :=
  if start = {} then main else blank

end II2
