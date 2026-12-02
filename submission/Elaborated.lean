import Solution.MidnightSHA256Pareto.MainDef

/-! # `ElaboratedCircuit` for the II2-9fix-3D candidate

The structural facts about `Solution.MidnightSHA256Pareto.synthesize`'s operation stream, for every
starting region index and every starting counts. From counts other than `{}` synthesis is
`II2.blank`, 25 empty regions, and every field is immediate. From `{}` it is `II2.main first`:
24 byte regions, the main region `II2.mainOps first (first + 24)`, and three table loads.

The main region is handled unit by unit, for an arbitrary `first`:

* `OpOK` (shape): every gate and lookup comes from `II2.activation`, so lies in `II2.cleanGates` /
  `II2.cleanLookups`; lookups enable exactly their master selector; fixed writes go to columns
  `0..3`; copies join cells of columns `X` (`1`) and `Z` (`6`).
* `Good` (provenance): units chain `Z(r)` (and `Y(r)` before a W-unit) across boundaries, tracked
  by `Carry` (`.none`, `.zOnly`, `.yz`). Each unit constructor is proved, for symbolic rows and
  source cells, to read and copy only its sources, any chained `Z(r)`, and cells it assigned
  earlier (`*_assigned`), and to populate `X` and `Z` on its owned rows plus its outgoing carry.
* `Dist` (distinct writes): each unit writes each advice/fixed position in its half-open slice
  `[(R, cIn), (R', cOut))` once, and consecutive units have disjoint slices.
-/

namespace II2.Elab
open Halo2 Midnight Challenge.MidnightSHA256Pareto Solution.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto

/-! ## Configuration -/

noncomputable instance instGateR2 (c : II2.Cols) (q : Selector) :
    ElaboratedConfigure (II2.gateR2 c q) := by
  unfold II2.gateR2; infer_instance

noncomputable instance instGateLin (c : II2.Cols) (q : Selector) :
    ElaboratedConfigure (II2.gateLin c q) := by
  unfold II2.gateLin; infer_instance

noncomputable instance configureInfoII2 (input : Unit) :
    ElaboratedConfigure (II2.configureWithCounts input) := by
  unfold II2.configureWithCounts II2.configure
  elaborate_configure

@[instance_reducible] noncomputable def configureInfo (input : Unit) :
    ElaboratedConfigure (Solution.MidnightSHA256Pareto.configureII2 input) :=
  configureInfoII2 input

theorem configure_output (input : Unit) (counts : ConfigureCounts) :
    (Solution.MidnightSHA256Pareto.configureII2 input).output counts = counts := by
  unfold Solution.MidnightSHA256Pareto.configureII2 II2.configureWithCounts
  rfl

set_option maxRecDepth 100000 in
theorem configure_gates :
    ((Solution.MidnightSHA256Pareto.configureII2 ()).delta {}).gates = II2.cleanGates := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem configure_lookups :
    ((Solution.MidnightSHA256Pareto.configureII2 ()).delta {}).lookups = II2.cleanLookups := by
  decide +kernel

theorem configure_fixedColumns :
    (Solution.MidnightSHA256Pareto.configureII2 ()).fixedColumns {} =
      [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩] := by
  decide +kernel

theorem configure_permutation :
    ((Solution.MidnightSHA256Pareto.configureII2 ()).delta {}).permutationRequests =
      [(⟨1⟩ : Column .advice).toAny, (⟨6⟩ : Column .advice).toAny,
        (⟨1⟩ : Column .instance).toAny] := by
  decide +kernel

theorem configure_constants :
    ((Solution.MidnightSHA256Pareto.configureII2 ()).delta {}).constants = [] := by
  decide +kernel


section Shape

/-! ## Local shape of the operations -/

/-- A cell in equality-enabled column `X` (`1`) or `Z` (`6`). -/
def XZ (c : Cell) : Prop := c.cell.column = cX.toAny ∨ c.cell.column = cZ.toAny

@[simp] theorem XZ_cellX (self row : ℕ) : XZ (cell self cX row) := Or.inl rfl
@[simp] theorem XZ_cellZ (self row : ℕ) : XZ (cell self cZ row) := Or.inr rfl
@[simp] theorem XZ_byteCell (first i : ℕ) : XZ (byteCell first i) := Or.inl rfl
@[simp] theorem XZ_zeroCell (self : ℕ) : XZ (zeroCell self) := Or.inr rfl
theorem XZ_ite {c : Prop} [Decidable c] {a b : Cell} (ha : XZ a) (hb : XZ b) :
    XZ (if c then a else b) := by
  split <;> assumption

@[simp] theorem XZ_wPlain (self t : ℕ) : XZ (wPlain self t) := by
  unfold wPlain; split_ifs <;> simp
@[simp] theorem XZ_wSig0 (self t : ℕ) : XZ (wSig0 self t) := Or.inl rfl
@[simp] theorem XZ_wSig1 (self t : ℕ) : XZ (wSig1 self t) := Or.inr rfl
@[simp] theorem XZ_aPlain (self t : ℕ) : XZ (aPlain self t) := Or.inr rfl
@[simp] theorem XZ_aSp (self t : ℕ) : XZ (aSp self t) := Or.inl rfl
@[simp] theorem XZ_aSig (self t : ℕ) : XZ (aSig self t) := Or.inr rfl
@[simp] theorem XZ_aPair (self t : ℕ) : XZ (aPair self t) := Or.inr rfl
@[simp] theorem XZ_ePlain (self t : ℕ) : XZ (ePlain self t) := Or.inr rfl
@[simp] theorem XZ_eSp (self t : ℕ) : XZ (eSp self t) := Or.inl rfl
@[simp] theorem XZ_eSig (self t : ℕ) : XZ (eSig self t) := Or.inr rfl

/-- The shape every operation of the main region has. -/
def OpOK : RegionOperation F → Prop
  | .assignAdvice _ _ _ => True
  | .assignFixed c _ _ => c.index < 4
  | .enableGate g _ => g ∈ II2.cleanGates
  | .enableLookup l en _ => l ∈ II2.cleanLookups ∧ en = [⟨l.masterSelector.index, false⟩]
  | .constrainEqual a b =>
      (a.column = cX.toAny ∨ a.column = cZ.toAny) ∧ (b.column = cX.toAny ∨ b.column = cZ.toAny)
  | _ => False

theorem activation_ok (s row : ℕ) : (II2.activation s row).Forall OpOK := by
  unfold II2.activation
  rw [List.forall_append, List.forall_map_iff, List.forall_map_iff, List.forall_iff_forall_mem,
    List.forall_iff_forall_mem]
  refine ⟨fun g hg => (List.mem_filter.mp hg).1, fun l hl => ?_⟩
  obtain ⟨hl, hs⟩ := List.mem_filter.mp hl
  refine ⟨hl, ?_⟩
  simp only [beq_iff_eq] at hs
  simp [hs]

theorem copyOps_ok (self : ℕ) (src : Cell) (col : Column .advice) (row : ℕ)
    (hcol : col = cX ∨ col = cZ) (hsrc : XZ src) : (copyOps self src col row).Forall OpOK := by
  unfold XZ at hsrc
  rcases hcol with rfl | rfl <;>
    simp [copyOps, OpOK, Cell.of, hsrc]

theorem rowOps_ok (self row : ℕ) (tg m1 m2 : Int) (kf : F) (v0 v1 : U) :
    (rowOps self row tg m1 m2 kf v0 v1).Forall OpOK := by
  simp only [rowOps, List.forall_append, activation_ok, and_true]
  simp [OpOK, nat, fixI, fixF, fTag, fM1, fM2, fK]

theorem zeroUnitOps_ok (self : ℕ) : (zeroUnitOps self).Forall OpOK := by
  unfold zeroUnitOps
  simp only [List.forall_append, rowOps_ok]
  simp [copyOps, OpOK, nat, zeroCell, cell, Cell.of, AssignedCell.of_cell]

theorem bytesInOps_ok (self r : ℕ) (b0 b1 b2 b3 : Cell)
    (h0 : XZ b0) (h1 : XZ b1) (h2 : XZ b2) (h3 : XZ b3) :
    (bytesInOps self r b0 b1 b2 b3).Forall OpOK := by
  simp only [bytesInOps, List.forall_append, rowOps_ok,
    copyOps_ok self _ cX _ (Or.inl rfl), copyOps_ok self _ cZ _ (Or.inr rfl), h0, h1, h2, h3]
  simp [OpOK, fld]

theorem bytesOutOps_ok (self r : ℕ) (src : Cell) (ivVal : ℕ) (hs : XZ src) :
    (bytesOutOps self r src ivVal).Forall OpOK := by
  simp only [bytesOutOps, List.forall_append, rowOps_ok,
    copyOps_ok self _ cX _ (Or.inl rfl), copyOps_ok self _ cZ _ (Or.inr rfl), XZ_zeroCell, hs]
  simp [OpOK, nat, fld]

theorem bytesOut4Ops_ok (self r : ℕ) (addCell srcCell : Cell) (ivVal : ℕ)
    (ha : XZ addCell) (hs : XZ srcCell) :
    (bytesOut4Ops self r addCell srcCell ivVal).Forall OpOK := by
  simp only [bytesOut4Ops, List.forall_append, rowOps_ok,
    copyOps_ok self _ cX _ (Or.inl rfl), copyOps_ok self _ cZ _ (Or.inr rfl), XZ_cellZ, ha, hs]
  simp [OpOK, nat, fld]

theorem xorNormOps_ok (self r : ℕ) (accIn : Option Cell) (add1 sIn : Cell) (kf : ℕ)
    (beforeW : Bool) (hacc : ∀ c, accIn = some c → XZ c) (hadd1 : XZ add1) (hsIn : XZ sIn) :
    (xorNormOps self r accIn add1 sIn kf beforeW).Forall OpOK := by
  cases accIn with
  | none =>
    cases beforeW <;>
      simp only [xorNormOps, List.forall_append, rowOps_ok, activation_ok,
        copyOps_ok self _ cX _ (Or.inl rfl), hadd1, hsIn, Bool.false_eq_true, ite_true, ite_false] <;>
      simp [OpOK, nat, fld]
  | some c =>
    have hc := hacc c rfl
    cases beforeW <;>
      simp only [xorNormOps, List.forall_append, rowOps_ok, activation_ok,
        copyOps_ok self _ cX _ (Or.inl rfl), copyOps_ok self _ cZ _ (Or.inr rfl), hc, hadd1, hsIn,
        Bool.false_eq_true, ite_true, ite_false] <;>
      simp [OpOK, nat, fld]

theorem majNormOps_ok (self r : ℕ) (s1 s2 : Cell) (kfExtra : ℕ) (neg1 : Bool)
    (hs1 : XZ s1) (hs2 : XZ s2) :
    (majNormOps self r s1 s2 kfExtra neg1).Forall OpOK := by
  simp only [majNormOps, List.forall_append, rowOps_ok, activation_ok,
    copyOps_ok self _ cX _ (Or.inl rfl), hs1, hs2]
  simp [OpOK, nat, fld]

theorem eUnitOps_ok (self r : ℕ) (zIn : Option Cell) (xIn : Cell) (kf : ℕ)
    (hz : ∀ c, zIn = some c → XZ c) (hx : XZ xIn) :
    (eUnitOps self r zIn xIn kf).Forall OpOK := by
  cases zIn with
  | none =>
    simp only [eUnitOps, List.forall_append, rowOps_ok, activation_ok,
      copyOps_ok self _ cX _ (Or.inl rfl), hx]
    simp [OpOK, nat, fld]
  | some c =>
    have hc := hz c rfl
    simp only [eUnitOps, List.forall_append, rowOps_ok, activation_ok,
      copyOps_ok self _ cX _ (Or.inl rfl), copyOps_ok self _ cZ _ (Or.inr rfl), hc, hx]
    simp [OpOK, nat, fld]

theorem aUnitOps_ok (self r : ℕ) (zIn : Option Cell) (kf : ℕ) (prevSp : Option Cell)
    (hz : ∀ c, zIn = some c → XZ c) (hp : ∀ c, prevSp = some c → XZ c) :
    (aUnitOps self r zIn kf prevSp).Forall OpOK := by
  cases zIn with
  | none =>
    cases prevSp with
    | none =>
      simp only [aUnitOps, List.forall_append, rowOps_ok, activation_ok,
        copyOps_ok self _ cX _ (Or.inl rfl), XZ_zeroCell]
      simp [OpOK, nat, fld]
    | some p =>
      have hp' := hp p rfl
      simp only [aUnitOps, List.forall_append, rowOps_ok, activation_ok,
        copyOps_ok self _ cX _ (Or.inl rfl), XZ_zeroCell, hp']
      simp [OpOK, nat, fld]
  | some c =>
    have hc := hz c rfl
    cases prevSp with
    | none =>
      simp only [aUnitOps, List.forall_append, rowOps_ok, activation_ok,
        copyOps_ok self _ cX _ (Or.inl rfl), copyOps_ok self _ cZ _ (Or.inr rfl), XZ_zeroCell, hc]
      simp [OpOK, nat, fld]
    | some p =>
      have hp' := hp p rfl
      simp only [aUnitOps, List.forall_append, rowOps_ok, activation_ok,
        copyOps_ok self _ cX _ (Or.inl rfl), copyOps_ok self _ cZ _ (Or.inr rfl), XZ_zeroCell,
        hc, hp']
      simp [OpOK, nat, fld]

theorem wUnitOps_ok (self r : ℕ) (carryZero : Bool) :
    (wUnitOps self r carryZero).Forall OpOK := by
  cases carryZero <;>
    simp only [wUnitOps, List.forall_append, rowOps_ok, activation_ok,
      Bool.false_eq_true, ite_true, ite_false] <;>
    simp [OpOK, nat, fld]

attribute [local simp] XZ_ite

theorem wordOps_ok (first self t : ℕ) : (wordOps first self t).Forall OpOK := by
  unfold wordOps
  split_ifs
  · rw [List.forall_append]
    exact ⟨bytesInOps_ok _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp), wUnitOps_ok _ _ _⟩
  · simp
  · rw [List.forall_append]
    exact ⟨xorNormOps_ok _ _ _ _ _ _ _ (by simp) (by simp) (by simp), wUnitOps_ok _ _ _⟩
  · rw [List.forall_append]
    exact ⟨xorNormOps_ok _ _ _ _ _ _ _ (by simp) (by simp) (by simp), wUnitOps_ok _ _ _⟩
  · simp only [List.forall_append]
    exact ⟨⟨xorNormOps_ok _ _ _ _ _ _ _ (by simp) (by simp) (by simp),
      xorNormOps_ok _ _ _ _ _ _ _ (by simp) (by simp) (by simp)⟩, wUnitOps_ok _ _ _⟩
  · rw [List.forall_append]
    exact ⟨xorNormOps_ok _ _ _ _ _ _ _ (by simp) (by simp) (by simp),
      xorNormOps_ok _ _ _ _ _ _ _ (by simp) (by simp) (by simp)⟩

theorem roundOps_ok (self t : ℕ) : (roundOps self t).Forall OpOK := by
  unfold roundOps
  dsimp only
  simp only [List.forall_append, and_assoc]
  refine ⟨xorNormOps_ok _ _ _ _ _ _ _
      (by intro c hc; by_cases h62 : 62 ≤ t <;> simp [h62] at hc; subst hc; simp)
      (by simp) (by simp),
    ?_, ?_, xorNormOps_ok _ _ _ _ _ _ _ (by simp) (by simp) (by simp), ?_, ?_⟩
  · split_ifs <;> exact majNormOps_ok _ _ _ _ _ _ (by simp) (by simp)
  · split_ifs <;> exact majNormOps_ok _ _ _ _ _ _ (by simp) (by simp)
  · split_ifs <;> exact majNormOps_ok _ _ _ _ _ _ (by simp) (by simp)
  · by_cases h63 : t < 63
    · simp only [h63, ite_true, List.forall_append]
      exact ⟨aUnitOps_ok _ _ _ _ _ (by simp) (by simp),
        eUnitOps_ok _ _ _ _ _ (by simp) (by simp)⟩
    · simp [h63]

theorem digestOps_ok (self i : ℕ) : (digestOps self i).Forall OpOK := by
  unfold digestOps
  match i with
  | 0 | 1 | 2 | 3 | 5 | 6 | _ + 7 => exact bytesOutOps_ok _ _ _ _ (by simp)
  | 4 => exact bytesOut4Ops_ok _ _ _ _ _ (by simp) (by simp)

theorem mainOps_ok (first self : ℕ) : (mainOps first self).Forall OpOK := by
  simp only [mainOps, prefixOps, List.forall_append, and_assoc]
  refine ⟨zeroUnitOps_ok _,
    bytesInOps_ok _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp),
    eUnitOps_ok _ _ _ _ _ (by simp) (by simp),
    aUnitOps_ok _ _ _ _ _ (by simp) (by simp), ?_, ?_⟩ <;>
    rw [List.forall_iff_forall_mem] <;> simp only [List.mem_flatMap]
  · rintro op ⟨j, -, hop⟩
    rw [List.mem_append] at hop
    rcases hop with hop | hop
    · exact List.forall_iff_forall_mem.mp (wordOps_ok _ _ _) op hop
    · exact List.forall_iff_forall_mem.mp (roundOps_ok _ _) op hop
  · rintro op ⟨i, -, hop⟩
    exact List.forall_iff_forall_mem.mp (digestOps_ok _ _) op hop

end Shape

/-! ## Reads of witness programs -/

/-- Every cell a u64 expression reads is in `S`. -/
def RIn (S : List Halo2.Cell) (v : U) : Prop := ∀ c ∈ Witgen.u64Reads v, c.cell ∈ S
/-- Every cell a field expression reads is in `S`. -/
def FIn (S : List Halo2.Cell) (e : FX) : Prop := ∀ c ∈ Witgen.fieldReads e, c.cell ∈ S

section Reads
variable {S : List Halo2.Cell}

@[simp] theorem RIn_rd (c : Cell) : RIn S (rd c) ↔ c.cell ∈ S := by
  simp [RIn, rd, SHA256.WitnessIR.readNat, Witgen.u64Reads, Witgen.fieldReads]

@[simp] theorem RIn_uc (n : ℕ) : RIn S (uc n) := by
  simp [RIn, uc, Witgen.u64Reads]

@[simp] theorem RIn_const (n : UInt64) : RIn S (.const n) := by
  simp [RIn, Witgen.u64Reads]

@[simp] theorem RIn_lxor (a b : U) : RIn S (.lxor a b) ↔ RIn S a ∧ RIn S b := by
  simp [RIn, Witgen.u64Reads, or_imp, forall_and]

@[simp] theorem RIn_negateSpread (v : U) : RIn S (SHA256.WitnessIR.negateSpread v) ↔ RIn S v := by
  simp [SHA256.WitnessIR.negateSpread]

@[simp] theorem RIn_limb (v : U) (sl : SHA256.Witness.Slice) :
    RIn S (SHA256.WitnessIR.limb v sl) ↔ RIn S v := by
  simp [RIn, SHA256.WitnessIR.limb, Witgen.u64Reads]

theorem RIn_foldl_spread (v : U) (l : List ℕ) (init : U) :
    RIn S (l.foldl (fun acc i => .lor acc (.shiftL (.land (.shiftR v (.const (UInt64.ofNat i)))
        (.const 1)) (.const (UInt64.ofNat (2 * i))))) init) ↔ RIn S init ∧ (l ≠ [] → RIn S v) := by
  induction l generalizing init with
  | nil => simp
  | cons i l ih =>
    rw [List.foldl_cons, ih]
    simp only [RIn, Witgen.u64Reads, List.mem_append, List.append_nil, or_imp, forall_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, -⟩
      exact ⟨h1, fun _ => h2⟩
    · rintro ⟨h1, h2⟩
      have h2 := h2 (List.cons_ne_nil _ _)
      exact ⟨⟨h1, h2⟩, fun _ => h2⟩

@[simp] theorem RIn_spread32 (v : U) : RIn S (SHA256.WitnessIR.spread32 v) ↔ RIn S v := by
  unfold SHA256.WitnessIR.spread32
  rw [RIn_foldl_spread]
  simp

@[simp] theorem RIn_compactEven (v : U) : RIn S (SHA256.WitnessIR.compactEven v) ↔ RIn S v := by
  simp only [RIn, SHA256.WitnessIR.compactEven, Witgen.u64Reads, List.mem_append, List.append_nil,
    or_self]

@[simp] theorem RIn_evenBits (v : U) : RIn S (SHA256.WitnessIR.evenBits v) ↔ RIn S v :=
  RIn_compactEven v

@[simp] theorem RIn_oddBits (v : U) : RIn S (SHA256.WitnessIR.oddBits v) ↔ RIn S v := by
  unfold SHA256.WitnessIR.oddBits
  rw [RIn_compactEven]
  simp [RIn, Witgen.u64Reads]

@[simp] theorem RIn_sum (l : List U) : RIn S (SHA256.WitnessIR.sum l) ↔ ∀ v ∈ l, RIn S v := by
  induction l with
  | nil => simp [SHA256.WitnessIR.sum, RIn, Witgen.u64Reads]
  | cons v l ih =>
    simp only [SHA256.WitnessIR.sum, List.foldr_cons] at ih ⊢
    simp only [RIn, Witgen.u64Reads, List.mem_append, or_imp, forall_and] at ih ⊢
    rw [ih]
    simp

@[simp] theorem RIn_sum32 (l : List U) : RIn S (SHA256.WitnessIR.sum32 l) ↔ ∀ v ∈ l, RIn S v := by
  rw [← RIn_sum]
  simp [RIn, SHA256.WitnessIR.sum32, Witgen.u64Reads]

@[simp] theorem RIn_carry32 (l : List U) :
    RIn S (SHA256.WitnessIR.carry32 l) ↔ ∀ v ∈ l, RIn S v := by
  rw [← RIn_sum]
  simp [RIn, SHA256.WitnessIR.carry32, Witgen.u64Reads]

@[simp] theorem FIn_fx (c : Cell) : FIn S (fx c) ↔ c.cell ∈ S := by
  simp [FIn, fx, Witgen.fieldReads]

@[simp] theorem FIn_expr (c : Cell) : FIn S (.expr c) ↔ c.cell ∈ S := by
  simp [FIn, Witgen.fieldReads]

@[simp] theorem FIn_ofU64 (v : U) : FIn S (.ofU64 v) ↔ RIn S v := by
  simp [FIn, RIn, Witgen.fieldReads]

@[simp] theorem FIn_fc (x : F) : FIn S (fc x) := by
  simp [FIn, fc, Witgen.fieldReads]

@[simp] theorem FIn_fn (n : ℕ) : FIn S (fn n) := by
  simp [FIn, fn, Witgen.fieldReads]

@[simp] theorem FIn_add (a b : FX) : FIn S (a + b) ↔ FIn S a ∧ FIn S b := by
  simp [FIn, fieldReads_hAdd, or_imp, forall_and]

@[simp] theorem FIn_mul (a b : FX) : FIn S (a * b) ↔ FIn S a ∧ FIn S b := by
  simp [FIn, fieldReads_hMul, or_imp, forall_and]

@[simp] theorem FIn_fsub (a b : FX) : FIn S (fsub a b) ↔ FIn S a ∧ FIn S b := by
  simp [fsub]

@[simp] theorem FIn_bLoF (y : FX) : FIn S (bLoF y) ↔ FIn S y := by
  simp [bLoF]

@[simp] theorem FIn_bHiF (y : FX) : FIn S (bHiF y) ↔ FIn S y := by
  simp [bHiF]

@[simp] theorem FIn_sp2F (y : FX) : FIn S (sp2F y) ↔ FIn S y := by
  simp [sp2F]

end Reads

/-! ## Consumption by single operations -/

section Consumes
variable {S : List Halo2.Cell}

theorem consumes_ofFExpr {col : Column .advice} {row : ℕ} {e : FX} (h : FIn S e) :
    RegionOperation.ConsumesFrom RegionOperation.Consumes S
      (.assignAdvice col row (Witgen.WitgenIROver.ofFExpr e)) := by
  rw [RegionOperation.consumesFrom_consumes_iff, RegionOperation.consumesFrom_copies_iff,
    RegionOperation.consumesFrom_reads_iff]
  refine ⟨by simp [RegionOperation.copiedCells], Witgen.fieldReads e,
    witnessFunctionSupport_ofFExpr e, fun c hc _ => h c hc⟩

theorem consumes_nat {col : Column .advice} {row : ℕ} {v : U} (h : RIn S v) :
    RegionOperation.ConsumesFrom RegionOperation.Consumes S (nat col row v) :=
  consumes_ofFExpr (e := .ofU64 v) h

theorem consumes_fld {col : Column .advice} {row : ℕ} {e : FX} (h : FIn S e) :
    RegionOperation.ConsumesFrom RegionOperation.Consumes S (fld col row e) :=
  consumes_ofFExpr h

theorem consumes_eq {a b : Halo2.Cell} (ha : a ∈ S) (hb : b ∈ S) :
    RegionOperation.ConsumesFrom RegionOperation.Consumes S (.constrainEqual a b : RegionOperation F) := by
  rw [RegionOperation.consumesFrom_consumes_iff, RegionOperation.consumesFrom_copies_iff,
    RegionOperation.consumesFrom_reads_iff]
  simp [RegionOperation.copiedCells, ha, hb]

theorem consumes_fixed {col : Column .fixed} {row : ℕ} {x : F} :
    RegionOperation.ConsumesFrom RegionOperation.Consumes S (.assignFixed col row x) := by
  rw [RegionOperation.consumesFrom_consumes_iff, RegionOperation.consumesFrom_copies_iff,
    RegionOperation.consumesFrom_reads_iff]
  simp [RegionOperation.copiedCells]

end Consumes

/-- Operations that consume and assign nothing. -/
def Inert : RegionOperation F → Prop
  | .enableGate _ _ => True
  | .enableLookup _ _ _ => True
  | _ => False

theorem activation_inert (s row : ℕ) : (II2.activation s row).Forall Inert := by
  unfold II2.activation
  rw [List.forall_append, List.forall_map_iff, List.forall_map_iff, List.forall_iff_forall_mem,
    List.forall_iff_forall_mem]
  exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩

theorem assignedFrom_inert_append {ops rest : RegionOperations F} (h : ops.Forall Inert)
    (self : ℕ) (S : List Halo2.Cell) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (ops ++ rest) ↔
      RegionOperations.AssignedFrom RegionOperation.Consumes self S rest := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    rw [List.forall_cons] at h
    rw [List.cons_append, RegionOperations.assignedFrom_cons_iff]
    cases op <;> simp only [Inert, false_and] at h
    all_goals
      rw [RegionOperation.consumesFrom_consumes_iff, RegionOperation.consumesFrom_copies_iff,
        RegionOperation.consumesFrom_reads_iff]
      simpa [RegionOperation.copiedCells, RegionOperation.assignedCells] using ih h.2

theorem assignedFrom_activation (s row self : ℕ) (S : List Halo2.Cell) (rest : RegionOperations F) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (II2.activation s row ++ rest) ↔
      RegionOperations.AssignedFrom RegionOperation.Consumes self S rest :=
  assignedFrom_inert_append (activation_inert s row) self S

theorem assignedFrom_activation_nil (s row self : ℕ) (S : List Halo2.Cell) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (II2.activation s row) := by
  have := (assignedFrom_activation s row self S []).mpr (.nil S)
  simpa using this

@[simp] theorem assignedCells_nat (self : ℕ) (col : Column .advice) (row : ℕ) (v : U) :
    (nat col row v).assignedCells self = [Halo2.Cell.of self row col] := rfl
@[simp] theorem assignedCells_fld (self : ℕ) (col : Column .advice) (row : ℕ) (e : FX) :
    (fld col row e).assignedCells self = [Halo2.Cell.of self row col] := rfl

section Units
variable (self r : ℕ) (S : List Halo2.Cell)

theorem zeroUnitOps_assigned :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (zeroUnitOps self) := by
  simp only [zeroUnitOps, rowOps, copyOps, fixI, fixF, nat,
    SHA256.WitnessIR.program, List.cons_append, List.nil_append,
    RegionOperations.assignedFrom_cons_iff, assignedFrom_activation_nil,
    RegionOperation.assignedCells]
  simp [consumes_ofFExpr, consumes_eq, consumes_fixed, zeroCell, cell, AssignedCell.of_cell]

theorem bytesInOps_assigned (b0 b1 b2 b3 : Cell)
    (h0 : b0.cell ∈ S) (h1 : b1.cell ∈ S) (h2 : b2.cell ∈ S) (h3 : b3.cell ∈ S) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (bytesInOps self r b0 b1 b2 b3) := by
  simp only [bytesInOps, rowOps, copyOps, fixI, fixF, nat, fld,
    SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
    RegionOperations.assignedFrom_cons_iff, assignedFrom_activation,
    RegionOperation.assignedCells]
  simp [consumes_ofFExpr, consumes_eq, consumes_fixed, cell, AssignedCell.of_cell,
    RegionOperations.AssignedFrom.nil, h0, h1, h2, h3]

theorem bytesOutOps_assigned (src : Cell) (ivVal : ℕ)
    (hsrc : src.cell ∈ S) (hz : (zeroCell self).cell ∈ S) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (bytesOutOps self r src ivVal) := by
  simp only [bytesOutOps, rowOps, copyOps, fixI, fixF, nat, fld,
    SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
    RegionOperations.assignedFrom_cons_iff, assignedFrom_activation,
    RegionOperation.assignedCells]
  simp [consumes_ofFExpr, consumes_eq, consumes_fixed, cell, AssignedCell.of_cell,
    RegionOperations.AssignedFrom.nil, hsrc, hz]

theorem bytesOut4Ops_assigned (addCell srcCell : Cell) (ivVal : ℕ)
    (hadd : addCell.cell ∈ S) (hsrc : srcCell.cell ∈ S) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S
      (bytesOut4Ops self r addCell srcCell ivVal) := by
  simp only [bytesOut4Ops, rowOps, copyOps, fixI, fixF, nat, fld,
    SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
    RegionOperations.assignedFrom_cons_iff, assignedFrom_activation,
    RegionOperation.assignedCells]
  simp [consumes_ofFExpr, consumes_eq, consumes_fixed, cell, AssignedCell.of_cell,
    RegionOperations.AssignedFrom.nil, hadd, hsrc]

theorem xorNormOps_assigned (accIn : Option Cell) (add1 sIn : Cell) (kf : ℕ) (beforeW : Bool)
    (hacc : match accIn with | some c => c.cell ∈ S | none => Halo2.Cell.of self r cZ ∈ S)
    (hadd1 : add1.cell ∈ S) (hsIn : sIn.cell ∈ S) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S
      (xorNormOps self r accIn add1 sIn kf beforeW) := by
  cases accIn <;> cases beforeW <;>
    simp only [xorNormOps, rowOps, copyOps, fixI, fixF, nat, fld,
      SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
      Bool.false_eq_true, ite_true, ite_false, RegionOperations.assignedFrom_cons_iff,
      assignedFrom_activation, RegionOperation.assignedCells] <;>
    simp [consumes_ofFExpr, consumes_eq, consumes_fixed, cell, AssignedCell.of_cell,
      RegionOperations.AssignedFrom.nil, hacc, hadd1, hsIn]

theorem majNormOps_assigned (s1 s2 : Cell) (kfExtra : ℕ) (neg1 : Bool)
    (hZ : Halo2.Cell.of self r cZ ∈ S) (hs1 : s1.cell ∈ S) (hs2 : s2.cell ∈ S) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S
      (majNormOps self r s1 s2 kfExtra neg1) := by
  cases neg1 <;>
    simp only [majNormOps, rowOps, copyOps, fixI, fixF, nat, fld,
      SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
      Bool.false_eq_true, ite_true, ite_false, RegionOperations.assignedFrom_cons_iff,
      assignedFrom_activation, RegionOperation.assignedCells] <;>
    simp [consumes_ofFExpr, consumes_eq, consumes_fixed, cell, AssignedCell.of_cell,
      RegionOperations.AssignedFrom.nil, hZ, hs1, hs2]

theorem eUnitOps_assigned (zIn : Option Cell) (xIn : Cell) (kf : ℕ)
    (hzIn : match zIn with | some c => c.cell ∈ S | none => Halo2.Cell.of self r cZ ∈ S)
    (hxIn : xIn.cell ∈ S) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (eUnitOps self r zIn xIn kf) := by
  cases zIn <;>
    simp only [eUnitOps, rowOps, copyOps, fixI, fixF, nat, fld,
      SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
      RegionOperations.assignedFrom_cons_iff, assignedFrom_activation,
      RegionOperation.assignedCells] <;>
    simp [consumes_ofFExpr, consumes_eq, consumes_fixed, cell, AssignedCell.of_cell,
      RegionOperations.AssignedFrom.nil, hzIn, hxIn]

theorem aUnitOps_assigned (zIn : Option Cell) (kf : ℕ) (prevSp : Option Cell)
    (hzIn : match zIn with | some c => c.cell ∈ S | none => Halo2.Cell.of self r cZ ∈ S)
    (hzero : (zeroCell self).cell ∈ S)
    (hprev : match prevSp with | some p => p.cell ∈ S | none => True) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S
      (aUnitOps self r zIn kf prevSp) := by
  cases zIn <;> cases prevSp <;>
    simp only [aUnitOps, rowOps, copyOps, fixI, fixF, nat, fld,
      SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
      RegionOperations.assignedFrom_cons_iff, assignedFrom_activation,
      RegionOperation.assignedCells] <;>
    simp [consumes_ofFExpr, consumes_eq, consumes_fixed, cell, AssignedCell.of_cell,
      RegionOperations.AssignedFrom.nil, hzIn, hzero, hprev]

theorem wUnitOps_assigned (carryZero : Bool) (hZ : Halo2.Cell.of self r cZ ∈ S) :
    RegionOperations.AssignedFrom RegionOperation.Consumes self S (wUnitOps self r carryZero) := by
  cases carryZero <;>
    simp only [wUnitOps, rowOps, fixI, fixF, nat, fld,
      SHA256.WitnessIR.program, List.append_assoc, List.cons_append, List.nil_append,
      Bool.false_eq_true, ite_true, ite_false, RegionOperations.assignedFrom_cons_iff,
      assignedFrom_activation, RegionOperation.assignedCells] <;>
    simp [consumes_ofFExpr, consumes_fixed, cell, AssignedCell.of_cell,
      RegionOperations.AssignedFrom.nil, hZ]

end Units

/-! ## Layout facts, decided by the kernel -/

/-- Row index of `wPlain self t` (always in column `cZ`). -/
def wPlainRow (t : ℕ) : ℕ :=
  if t = 0 then 4
  else if t ≤ 5 then wRow t
  else if t ≤ 15 then 1
  else if t ≤ 61 then wRow t
  else rnd t

theorem wPlain_eq (self t : ℕ) : wPlain self t = cell self cZ (wPlainRow t) := by
  unfold wPlain wPlainRow zeroCell
  split_ifs <;> rfl

theorem word_rows_lo : ∀ t ∈ List.range 64, 1 ≤ t →
    12 ≤ base t ∧
    (t ≤ 5 → rnd t = base t + 6) ∧
    (6 ≤ t → t ≤ 15 → rnd t = base t) ∧
    (16 ≤ t →
      1 ≤ wPlainRow (t - 7) ∧ wPlainRow (t - 7) < base t ∧
      1 ≤ wPlainRow (t - 16) ∧ wPlainRow (t - 16) < base t) := by
  decide +kernel

theorem word_rows_mid : ∀ t ∈ List.range 64, 16 ≤ t → t ≤ 61 →
    (s1Const t = true →
      wRow (t - 15) + 3 < base t ∧ wRow t = base t + 3 ∧ rnd t = base t + 7) ∧
    (s1Const t = false → s0Const t = true →
      wRow (t - 2) + 3 < base t ∧ wRow t = base t + 3 ∧ rnd t = base t + 7) ∧
    (s1Const t = false → s0Const t = false →
      wRow (t - 2) + 3 < base t ∧ wRow (t - 15) + 3 < base t ∧
      wRow t = base t + 6 ∧ rnd t = base t + 10) := by
  decide +kernel

theorem word_rows_hi : ∀ t ∈ List.range 64, 62 ≤ t →
    wRow (t - 2) + 3 < base t ∧ wRow (t - 15) + 3 < base t ∧ rnd t = base t + 6 := by
  decide +kernel

theorem round_rows : ∀ t ∈ List.range 64, 1 ≤ t →
    12 ≤ rnd t ∧
    (t < 62 → 1 ≤ wPlainRow t ∧ wPlainRow t < rnd t) ∧
    (4 ≤ t → eRow (t - 3) + 1 < rnd t) ∧
    eRow t + 3 < rnd t ∧
    (2 ≤ t → eRow (t - 1) + 3 < rnd t + 3) ∧
    (3 ≤ t → eRow (t - 2) + 3 < rnd t + 6) ∧
    aRow t + 3 < rnd t + 9 ∧
    (3 ≤ t → aRow t + 4 < rnd t + 12 ∧ aRow (t - 2) + 3 < rnd t + 12) ∧
    (t = 2 → aRow 2 + 4 < rnd 2 + 12) ∧
    (4 ≤ t → aRow (t - 3) + 1 < rnd t + 20) ∧
    (t < 63 → base (t + 1) = rnd t + 24) ∧
    (t = 63 → base 64 = rnd 63 + 15) := by
  decide +kernel

theorem digest_rows :
    12 ≤ base 64 ∧
    aRow 63 + 1 < base 64 ∧ aRow 62 + 1 < base 64 ∧ aRow 61 + 1 < base 64 ∧
    aRow 60 + 1 < base 64 ∧ rnd 63 + 9 < base 64 ∧
    eRow 63 + 1 < base 64 ∧ eRow 62 + 1 < base 64 ∧ eRow 61 + 1 < base 64 := by
  decide +kernel

/-! ## Boundary carry state -/

/-- Cells of the frontier row `R` already assigned by the preceding unit. -/
inductive Carry where
  | none   -- no cell at row `R` assigned yet
  | zOnly  -- `cZ R` already assigned
  | yz     -- `cY R` and `cZ R` already assigned
  deriving DecidableEq

/-- Incoming carry at `base t` (`1 ≤ t ≤ 64`). -/
def baseCarry (t : ℕ) : Carry := if t = 64 then .zOnly else .none
/-- Carry between `wordOps t` and `roundOps t` (`1 ≤ t ≤ 63`). -/
def rndCarry (t : ℕ) : Carry := if 62 ≤ t then .zOnly else .none

/-! ## Provenance across units -/

/-- The `X` and `Z` cells of rows `1..R-1`, `Z(R)` when `c ≠ .none`, and the 24 byte cells are
available. -/
def Inv (first self R : ℕ) (c : Carry) (S : List Halo2.Cell) : Prop :=
  (∀ row, 1 ≤ row → row < R → Halo2.Cell.of self row cX ∈ S ∧ Halo2.Cell.of self row cZ ∈ S) ∧
    (c ≠ .none → Halo2.Cell.of self R cZ ∈ S) ∧
    ∀ i < 24, (byteCell first i).cell ∈ S

/-- A cell available wherever `Inv first self R c` holds. -/
def Src (first self R : ℕ) (c : Carry) (x : Cell) : Prop :=
  ∀ S, Inv first self R c S → x.cell ∈ S

section Src
variable {first self R : ℕ} {c : Carry}

theorem Inv.mono_S {S S' : List Halo2.Cell} (h : Inv first self R c S) (hsub : ∀ x ∈ S, x ∈ S') :
    Inv first self R c S' :=
  ⟨fun row h1 h2 => ⟨hsub _ (h.1 row h1 h2).1, hsub _ (h.1 row h1 h2).2⟩,
   fun hc => hsub _ (h.2.1 hc),
   fun i hi => hsub _ (h.2.2 i hi)⟩

theorem src_X {row : ℕ} (h1 : 1 ≤ row) (h2 : row < R) : Src first self R c (cell self cX row) :=
  fun _ hS => (hS.1 row h1 h2).1

theorem src_Z {row : ℕ} (h1 : 1 ≤ row) (h2 : row < R) : Src first self R c (cell self cZ row) :=
  fun _ hS => (hS.1 row h1 h2).2

theorem src_carryZ (hc : c ≠ .none) : Src first self R c (cell self cZ R) :=
  fun _ hS => hS.2.1 hc

theorem src_byte {i : ℕ} (h : i < 24) : Src first self R c (byteCell first i) :=
  fun _ hS => hS.2.2 i h

theorem src_zero (h : 1 < R) : Src first self R c (zeroCell self) :=
  src_Z (le_refl 1) h

theorem src_wPlain {t : ℕ} (h1 : 1 ≤ wPlainRow t) (h2 : wPlainRow t < R) :
    Src first self R c (wPlain self t) := by
  rw [wPlain_eq]
  exact src_Z h1 h2

theorem src_ite {p : Prop} [Decidable p] {a b : Cell}
    (ha : p → Src first self R c a) (hb : ¬p → Src first self R c b) :
    Src first self R c (if p then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

end Src

/-- `ops` consumes only available cells and advances the provenance frontier from `(R, cIn)` to
`(R', cOut)`. -/
def Good (first self R : ℕ) (cIn : Carry) (R' : ℕ) (cOut : Carry) (ops : RegionOperations F) : Prop :=
  ∀ S, Inv first self R cIn S →
    RegionOperations.AssignedFrom RegionOperation.Consumes self S ops ∧
      Inv first self R' cOut (RegionOperations.assignedCellsAfter self S ops)

section Good
variable {first self : ℕ}

theorem Good.seq {R R1 R2 R3 : ℕ} {c0 c1 c2 c3 : Carry} {A B : RegionOperations F}
    (hA : Good first self R c0 R1 c1 A) (hB : Good first self R2 c2 R3 c3 B)
    (hR : R1 = R2) (hc : c1 = c2) : Good first self R c0 R3 c3 (A ++ B) := by
  subst hR hc
  intro S hS
  obtain ⟨hA1, hA2⟩ := hA S hS
  obtain ⟨hB1, hB2⟩ := hB _ hA2
  rw [RegionOperations.assignedFrom_append_iff, RegionOperations.assignedCellsAfter_append]
  exact ⟨⟨hA1, hB1⟩, hB2⟩

theorem Good.nil {R : ℕ} {c : Carry} : Good first self R c R c [] :=
  fun S hS => ⟨.nil S, hS⟩

theorem Good.cast {R R' R1 R1' : ℕ} {cIn cOut cIn1 cOut1 : Carry} {ops : RegionOperations F}
    (h : Good first self R cIn R' cOut ops) (h1 : R1 = R) (hc1 : cIn1 = cIn)
    (h2 : R1' = R') (hc2 : cOut1 = cOut) : Good first self R1 cIn1 R1' cOut1 ops := by
  subst h1 hc1 h2 hc2; exact h

theorem Good.preserve {R : ℕ} {c : Carry} {ops : RegionOperations F}
    (hA : ∀ S, Inv first self R c S → RegionOperations.AssignedFrom RegionOperation.Consumes self S ops) :
    Good first self R c R c ops :=
  fun S hS => ⟨hA S hS, hS.mono_S fun _ hx =>
    RegionOperations.mem_assignedCellsAfter_of_mem _ _ _ _ hx⟩

theorem Good.flatMap {f : ℕ → ℕ} {cf : ℕ → Carry} {g : ℕ → RegionOperations F} (n : ℕ)
    (h : ∀ j < n, Good first self (f j) (cf j) (f (j + 1)) (cf (j + 1)) (g j)) :
    Good first self (f 0) (cf 0) (f n) (cf n) ((List.range n).flatMap g) := by
  induction n with
  | zero => exact Good.nil
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (ih fun j hj => h j (by omega)).seq (h n (by omega)) rfl rfl

end Good

/-- What a unit of height `h` starting at `(r, cIn)` must assign to establish `Inv (r + h) cOut`:
- `X(r)` always, and `Z(r)` whenever `cIn = .none`,
- both `X(r + k)` and `Z(r + k)` for `1 ≤ k < h`,
- `Z(r + h)` whenever `cOut ≠ .none`. -/
def Fills (self r h : ℕ) (cIn cOut : Carry) (ops : RegionOperations F) : Prop :=
  let A := RegionOperations.assignedCells ops self
  (Halo2.Cell.of self r cX ∈ A) ∧
  (cIn = .none → Halo2.Cell.of self r cZ ∈ A) ∧
  (∀ k, 1 ≤ k → k < h → Halo2.Cell.of self (r + k) cX ∈ A ∧ Halo2.Cell.of self (r + k) cZ ∈ A) ∧
  (cOut ≠ .none → Halo2.Cell.of self (r + h) cZ ∈ A)

theorem good_of_unit {first self r h : ℕ} {cIn cOut : Carry} {ops : RegionOperations F}
    (hA : ∀ S, Inv first self r cIn S →
      RegionOperations.AssignedFrom RegionOperation.Consumes self S ops)
    (hF : Fills self r h cIn cOut ops) : Good first self r cIn (r + h) cOut ops := by
  intro S hS
  obtain ⟨hXr, hZr, hmid, hOut⟩ := hF
  refine ⟨hA S hS, fun row h1 h2 => ?_, fun hc => ?_, fun i hi => ?_⟩
  · rw [RegionOperations.mem_assignedCellsAfter_iff, RegionOperations.mem_assignedCellsAfter_iff,
      List.mem_append, List.mem_append]
    by_cases hlt : row < r
    · exact ⟨Or.inl (hS.1 row h1 hlt).1, Or.inl (hS.1 row h1 hlt).2⟩
    · by_cases heq : row = r
      · subst heq
        refine ⟨Or.inr hXr, ?_⟩
        cases cIn
        · exact Or.inr (hZr rfl)
        · exact Or.inl (hS.2.1 (by decide))
        · exact Or.inl (hS.2.1 (by decide))
      · obtain ⟨hx, hz⟩ := hmid (row - r) (by omega) (by omega)
        rw [show r + (row - r) = row by omega] at hx hz
        exact ⟨Or.inr hx, Or.inr hz⟩
  · rw [RegionOperations.mem_assignedCellsAfter_iff, List.mem_append]
    exact Or.inr (hOut hc)
  · exact RegionOperations.mem_assignedCellsAfter_of_mem _ _ _ _ (hS.2.2 i hi)

theorem assignedCells_activation (s row self : ℕ) :
    RegionOperations.assignedCells (II2.activation s row) self = [] := by
  have h := activation_inert s row
  unfold RegionOperations.assignedCells
  rw [List.flatMap_eq_nil_iff]
  intro op hop
  have := List.forall_iff_forall_mem.mp h op hop
  cases op <;> simp_all [Inert, RegionOperation.assignedCells]

/-- Simp tactic closing `Fills` goals for every unit. -/
macro "fills_tac" : tactic => `(tactic|
  (dsimp only [Fills]
   try simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_true, ite_false]
   refine ⟨?_, ?_, ?_, ?_⟩
   · simp [bytesInOps, xorNormOps, majNormOps, eUnitOps, aUnitOps, wUnitOps,
       rowOps, copyOps, fixI, fixF, nat, fld,
       RegionOperations.assignedCells_append, RegionOperations.assignedCells_cons,
       RegionOperations.assignedCells_nil, RegionOperation.assignedCells, assignedCells_activation]
   · intro hc
     first
     | (simp at hc; done)
     | simp [bytesInOps, xorNormOps, majNormOps, eUnitOps, aUnitOps, wUnitOps,
         rowOps, copyOps, fixI, fixF, nat, fld,
         RegionOperations.assignedCells_append, RegionOperations.assignedCells_cons,
         RegionOperations.assignedCells_nil, RegionOperation.assignedCells, assignedCells_activation]
   · intro k hk1 hk2
     interval_cases k <;>
     simp [bytesInOps, xorNormOps, majNormOps, eUnitOps, aUnitOps, wUnitOps,
       rowOps, copyOps, fixI, fixF, nat, fld,
       RegionOperations.assignedCells_append, RegionOperations.assignedCells_cons,
       RegionOperations.assignedCells_nil, RegionOperation.assignedCells, assignedCells_activation]
   · intro hc
     first
     | (simp at hc; done)
     | simp [bytesInOps, xorNormOps, majNormOps, eUnitOps, aUnitOps, wUnitOps,
         rowOps, copyOps, fixI, fixF, nat, fld,
         RegionOperations.assignedCells_append, RegionOperations.assignedCells_cons,
         RegionOperations.assignedCells_nil, RegionOperation.assignedCells, assignedCells_activation]))

section UnitsGood
variable {first self : ℕ}

theorem zeroUnitOps_good : Good first self 0 .none 2 .none (zeroUnitOps self) := by
  intro S hS
  refine ⟨zeroUnitOps_assigned self S, fun row h1 h2 => ?_, fun hc => absurd rfl hc, fun i hi => ?_⟩
  · have hrow : row = 1 := by omega
    subst hrow
    rw [RegionOperations.mem_assignedCellsAfter_iff, RegionOperations.mem_assignedCellsAfter_iff,
      List.mem_append, List.mem_append]
    exact ⟨Or.inr (by simp [zeroUnitOps, rowOps, copyOps, fixI, fixF, nat,
      RegionOperations.assignedCells_cons, RegionOperation.assignedCells, assignedCells_activation]),
      Or.inr (by simp [zeroUnitOps, rowOps, copyOps, fixI, fixF, nat,
        RegionOperations.assignedCells_cons, RegionOperation.assignedCells, assignedCells_activation])⟩
  · exact RegionOperations.mem_assignedCellsAfter_of_mem _ _ _ _ (hS.2.2 i hi)

theorem bytesInOps_good (r : ℕ) {b0 b1 b2 b3 : Cell}
    (h0 : Src first self r .none b0) (h1 : Src first self r .none b1)
    (h2 : Src first self r .none b2) (h3 : Src first self r .none b3) :
    Good first self r .none (r + 2) .zOnly (bytesInOps self r b0 b1 b2 b3) :=
  good_of_unit (fun S hS => bytesInOps_assigned self r S b0 b1 b2 b3
    (h0 S hS) (h1 S hS) (h2 S hS) (h3 S hS)) (by fills_tac)

theorem xorNormOps_good (r : ℕ) {accIn : Option Cell} {add1 sIn : Cell} (kf : ℕ) (beforeW : Bool)
    (hacc : match accIn with | some c => Src first self r .none c | none => True)
    (hadd1 : Src first self r (if accIn.isSome then .none else .zOnly) add1)
    (hsIn : Src first self r (if accIn.isSome then .none else .zOnly) sIn) :
    Good first self r (if accIn.isSome then .none else .zOnly)
      (r + 3) (if beforeW then .yz else .zOnly)
      (xorNormOps self r accIn add1 sIn kf beforeW) := by
  cases accIn with
  | none =>
    cases beforeW <;>
    · exact good_of_unit (fun S hS => xorNormOps_assigned self r S none add1 sIn kf _
        (hS.2.1 (by decide)) (hadd1 S hS) (hsIn S hS)) (by fills_tac)
  | some c =>
    cases beforeW <;>
    · exact good_of_unit (fun S hS => xorNormOps_assigned self r S (some c) add1 sIn kf _
        (hacc S hS) (hadd1 S hS) (hsIn S hS)) (by fills_tac)

theorem majNormOps_good (r : ℕ) {s1 s2 : Cell} (kfExtra : ℕ) (neg1 : Bool)
    (hs1 : Src first self r .zOnly s1) (hs2 : Src first self r .zOnly s2) :
    Good first self r .zOnly (r + 3) .zOnly (majNormOps self r s1 s2 kfExtra neg1) :=
  good_of_unit (fun S hS => majNormOps_assigned self r S s1 s2 kfExtra neg1
    (hS.2.1 (by decide)) (hs1 S hS) (hs2 S hS)) (by fills_tac)

theorem eUnitOps_good (r : ℕ) {zIn : Option Cell} {xIn : Cell} (kf : ℕ)
    (hzIn : match zIn with | some c => Src first self r .none c | none => True)
    (hxIn : Src first self r (if zIn.isSome then .none else .zOnly) xIn) :
    Good first self r (if zIn.isSome then .none else .zOnly) (r + 4) .none
      (eUnitOps self r zIn xIn kf) := by
  cases zIn with
  | none =>
    exact good_of_unit (fun S hS => eUnitOps_assigned self r S none xIn kf
      (hS.2.1 (by decide)) (hxIn S hS)) (by fills_tac)
  | some c =>
    exact good_of_unit (fun S hS => eUnitOps_assigned self r S (some c) xIn kf
      (hzIn S hS) (hxIn S hS)) (by fills_tac)

theorem aUnitOps_good (r : ℕ) {zIn : Option Cell} (kf : ℕ) {prevSp : Option Cell}
    (hzIn : match zIn with | some c => Src first self r .none c | none => True)
    (hzero : Src first self r (if zIn.isSome then .none else .zOnly) (zeroCell self))
    (hprev : match prevSp with
      | some p => Src first self r (if zIn.isSome then .none else .zOnly) p
      | none => True) :
    Good first self r (if zIn.isSome then .none else .zOnly)
      (r + if prevSp.isSome then 5 else 4) .none
      (aUnitOps self r zIn kf prevSp) := by
  cases zIn with
  | none =>
    cases prevSp with
    | none =>
      exact good_of_unit (fun S hS => aUnitOps_assigned self r S none kf none
        (hS.2.1 (by decide)) (hzero S hS) trivial) (by fills_tac)
    | some p =>
      exact good_of_unit (fun S hS => aUnitOps_assigned self r S none kf (some p)
        (hS.2.1 (by decide)) (hzero S hS) (hprev S hS)) (by fills_tac)
  | some c =>
    cases prevSp with
    | none =>
      exact good_of_unit (fun S hS => aUnitOps_assigned self r S (some c) kf none
        (hzIn S hS) (hzero S hS) trivial) (by fills_tac)
    | some p =>
      exact good_of_unit (fun S hS => aUnitOps_assigned self r S (some c) kf (some p)
        (hzIn S hS) (hzero S hS) (hprev S hS)) (by fills_tac)

theorem wUnitOps_good (r : ℕ) (carryZero : Bool) :
    Good first self r (if carryZero then .zOnly else .yz) (r + 4) .none
      (wUnitOps self r carryZero) := by
  cases carryZero <;>
  · exact good_of_unit (fun S hS => wUnitOps_assigned self r S _
      (hS.2.1 (by decide))) (by fills_tac)

end UnitsGood


/-! ## Distinct writes -/

/-- Positions an operation writes: advice `(column, row)` and fixed `(column + 7, row)`. -/
def wr : RegionOperation F → List (ℕ × ℕ)
  | .assignAdvice c row _ => [(c.index, row)]
  | .assignFixed c row _ => [(c.index + 7, row)]
  | _ => []

/-- Positions at row `R` already occupied by the incoming carry `c`. -/
def Taken (R : ℕ) : Carry → ℕ × ℕ → Prop
  | .none, _ => False
  | .zOnly, p => p = (6, R)
  | .yz, p => p = (5, R) ∨ p = (6, R)

theorem Taken.row {R : ℕ} {c : Carry} {p : ℕ × ℕ} (h : Taken R c p) : p.2 = R := by
  cases c with
  | none => exact h.elim
  | zOnly => rw [Taken] at h; rw [h]
  | yz => rcases h with rfl | rfl <;> rfl

/-- Half-open write slice `[(R, cIn), (R', cOut))`. -/
def InSlice (R : ℕ) (cIn : Carry) (R' : ℕ) (cOut : Carry) (p : ℕ × ℕ) : Prop :=
  (R ≤ p.2 ∧ p.2 < R' ∧ ¬ Taken R cIn p) ∨ Taken R' cOut p

/-- `ops` writes each position at most once, all within `InSlice R cIn R' cOut`. -/
def Dist (R : ℕ) (cIn : Carry) (R' : ℕ) (cOut : Carry) (ops : RegionOperations F) : Prop :=
  R ≤ R' ∧ (R = R' → cIn = cOut ∧ ops.flatMap wr = []) ∧ (ops.flatMap wr).Nodup ∧
    ∀ p ∈ ops.flatMap wr, InSlice R cIn R' cOut p

theorem Dist.seq {R R1 R2 R3 : ℕ} {c0 c1 c2 c3 : Carry} {A B : RegionOperations F}
    (hA : Dist R c0 R1 c1 A) (hB : Dist R2 c2 R3 c3 B) (hR : R1 = R2) (hc : c1 = c2) :
    Dist R c0 R3 c3 (A ++ B) := by
  subst hR hc
  obtain ⟨hA0, hAeq, hA1, hA2⟩ := hA
  obtain ⟨hB0, hBeq, hB1, hB2⟩ := hB
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro heq
    have h1 : R = R1 := by omega
    have h2 : R1 = R3 := by omega
    obtain ⟨hcA, hwA⟩ := hAeq h1
    obtain ⟨hcB, hwB⟩ := hBeq h2
    exact ⟨hcA.trans hcB, by rw [List.flatMap_append, hwA, hwB]; rfl⟩
  · rw [List.flatMap_append, List.nodup_append]
    refine ⟨hA1, hB1, fun p hp q hq hpq => ?_⟩
    subst hpq
    have hlt1 : R < R1 := by
      by_contra h
      have hw := (hAeq (by omega)).2
      rw [hw] at hp; exact List.not_mem_nil hp
    have hlt2 : R1 < R3 := by
      by_contra h
      have hw := (hBeq (by omega)).2
      rw [hw] at hq; exact List.not_mem_nil hq
    rcases hA2 p hp with ⟨_, hp1, _⟩ | hp1
    · rcases hB2 p hq with ⟨hq1, _, _⟩ | hq1
      · omega
      · have := hq1.row; omega
    · rcases hB2 p hq with ⟨_, _, hnt⟩ | hq1
      · exact hnt hp1
      · have := hp1.row; have := hq1.row; omega
  · intro p hp
    rw [List.flatMap_append, List.mem_append] at hp
    rcases hp with hp | hp
    · have hlt1 : R < R1 := by
        by_contra h
        have hw := (hAeq (by omega)).2
        rw [hw] at hp; exact List.not_mem_nil hp
      rcases hA2 p hp with ⟨h1, h2, h3⟩ | h1
      · exact Or.inl ⟨h1, by omega, h3⟩
      · by_cases hlt2 : R1 < R3
        · refine Or.inl ⟨by have := h1.row; omega, by have := h1.row; omega, fun ht => ?_⟩
          have := h1.row; have := ht.row; omega
        · have heq : R1 = R3 := by omega
          have hc13 := (hBeq heq).1
          subst heq hc13
          exact Or.inr h1
    · have hlt2 : R1 < R3 := by
        by_contra h
        have hw := (hBeq (by omega)).2
        rw [hw] at hp; exact List.not_mem_nil hp
      rcases hB2 p hp with ⟨h1, h2, h3⟩ | h1
      · refine Or.inl ⟨by omega, h2, fun ht => ?_⟩
        by_cases hlt1 : R < R1
        · have := ht.row; omega
        · have heq : R = R1 := by omega
          have hc01 := (hAeq heq).1
          subst heq hc01
          exact h3 ht
      · exact Or.inr h1

theorem Dist.nil {R : ℕ} {c : Carry} : Dist R c R c [] :=
  ⟨le_rfl, fun _ => ⟨rfl, rfl⟩, List.nodup_nil, by simp⟩

theorem Dist.cast {R R' R1 R1' : ℕ} {cIn cOut cIn1 cOut1 : Carry} {ops : RegionOperations F}
    (h : Dist R cIn R' cOut ops) (h1 : R1 = R) (hc1 : cIn1 = cIn)
    (h2 : R1' = R') (hc2 : cOut1 = cOut) : Dist R1 cIn1 R1' cOut1 ops := by
  subst h1 hc1 h2 hc2; exact h

theorem Dist.advance {R R' : ℕ} {cOut : Carry} {ops : RegionOperations F}
    (h : Dist R .none R' cOut ops) : Dist R .none (R' + 1) .none ops := by
  obtain ⟨h0, -, h1, h2⟩ := h
  refine ⟨by omega, fun heq => by omega, h1, fun p hp => ?_⟩
  rcases h2 p hp with ⟨ha, hb, _⟩ | ha
  · exact Or.inl ⟨ha, by omega, fun hf => hf⟩
  · have := ha.row
    exact Or.inl ⟨by omega, by omega, fun hf => hf⟩

theorem Dist.flatMap {f : ℕ → ℕ} {cf : ℕ → Carry} {g : ℕ → RegionOperations F} (n : ℕ)
    (h : ∀ j < n, Dist (f j) (cf j) (f (j + 1)) (cf (j + 1)) (g j)) :
    Dist (f 0) (cf 0) (f n) (cf n) ((List.range n).flatMap g) := by
  induction n with
  | zero => exact Dist.nil
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (ih fun j hj => h j (by omega)).seq (h n (by omega)) rfl rfl

theorem wr_activation (s row : ℕ) : (II2.activation s row).flatMap wr = [] := by
  have h := activation_inert s row
  rw [List.flatMap_eq_nil_iff]
  intro op hop
  have := List.forall_iff_forall_mem.mp h op hop
  cases op <;> simp_all [Inert, wr]

/-- Simp tactic closing `Dist` goals for every unit. -/
macro "dist_tac" : tactic => `(tactic|
  (dsimp only [Dist]
   try simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, ite_true, ite_false]
   refine ⟨by omega, fun h => by omega, ?_, ?_⟩
   · simp [zeroUnitOps, bytesInOps, bytesOutOps, bytesOut4Ops, xorNormOps, majNormOps,
       eUnitOps, aUnitOps, wUnitOps, rowOps, copyOps, fixI, fixF, nat, fld,
       List.flatMap_append, List.flatMap_cons, wr, wr_activation,
       cP0, cX, cS0, cP1, cS1, cY, cZ, fTag, fM1, fM2, fK]
   · simp [zeroUnitOps, bytesInOps, bytesOutOps, bytesOut4Ops, xorNormOps, majNormOps,
       eUnitOps, aUnitOps, wUnitOps, rowOps, copyOps, fixI, fixF, nat, fld,
       List.flatMap_append, List.flatMap_cons, wr, wr_activation,
       cP0, cX, cS0, cP1, cS1, cY, cZ, fTag, fM1, fM2, fK,
       InSlice, Taken, Nat.add_lt_add_iff_left]))

section UnitsDist
variable (self r : ℕ)

theorem zeroUnitOps_dist : Dist 0 .none 2 .none (zeroUnitOps self) := by
  refine ⟨by omega, fun h => by omega, ?_, ?_⟩
  · simp [zeroUnitOps, rowOps, copyOps, fixI, fixF, nat,
      List.flatMap_cons, wr, wr_activation, cP0, cX, cS0, cP1, cS1, cZ, fTag, fM1, fM2, fK]
  · simp [zeroUnitOps, rowOps, copyOps, fixI, fixF, nat,
      List.flatMap_cons, wr, wr_activation, cP0, cX, cS0, cP1, cS1, cZ, fTag, fM1, fM2, fK,
      InSlice, Taken]

theorem bytesInOps_dist (b0 b1 b2 b3 : Cell) :
    Dist r .none (r + 2) .zOnly (bytesInOps self r b0 b1 b2 b3) := by
  dist_tac

theorem bytesOutOps_dist (src : Cell) (ivVal : ℕ) :
    Dist r .none (r + 4) .none (bytesOutOps self r src ivVal) := by
  dist_tac

theorem bytesOut4Ops_dist (addCell srcCell : Cell) (ivVal : ℕ) :
    Dist r .none (r + 5) .none (bytesOut4Ops self r addCell srcCell ivVal) := by
  dist_tac

theorem xorNormOps_dist (accIn : Option Cell) (add1 sIn : Cell) (kf : ℕ) (beforeW : Bool) :
    Dist r (if accIn.isSome then .none else .zOnly) (r + 3) (if beforeW then .yz else .zOnly)
      (xorNormOps self r accIn add1 sIn kf beforeW) := by
  cases accIn <;> cases beforeW <;> dist_tac

theorem majNormOps_dist (s1 s2 : Cell) (kfExtra : ℕ) (neg1 : Bool) :
    Dist r .zOnly (r + 3) .zOnly (majNormOps self r s1 s2 kfExtra neg1) := by
  dist_tac

theorem eUnitOps_dist (zIn : Option Cell) (xIn : Cell) (kf : ℕ) :
    Dist r (if zIn.isSome then .none else .zOnly) (r + 4) .none (eUnitOps self r zIn xIn kf) := by
  cases zIn <;> dist_tac

theorem aUnitOps_dist (zIn : Option Cell) (kf : ℕ) (prevSp : Option Cell) :
    Dist r (if zIn.isSome then .none else .zOnly) (r + if prevSp.isSome then 5 else 4) .none
      (aUnitOps self r zIn kf prevSp) := by
  cases zIn <;> cases prevSp <;> dist_tac

theorem wUnitOps_dist (carryZero : Bool) :
    Dist r (if carryZero then .zOnly else .yz) (r + 4) .none (wUnitOps self r carryZero) := by
  cases carryZero <;> dist_tac

end UnitsDist


/-! ## Provenance and distinct writes together -/

/-- `Good` and `Dist` over the same boundary states. -/
def Fine (first self R : ℕ) (cIn : Carry) (R' : ℕ) (cOut : Carry) (ops : RegionOperations F) : Prop :=
  Good first self R cIn R' cOut ops ∧ Dist R cIn R' cOut ops

section Fine
variable {first self : ℕ}

theorem Fine.seq {R R1 R2 R3 : ℕ} {c0 c1 c2 c3 : Carry} {A B : RegionOperations F}
    (hA : Fine first self R c0 R1 c1 A) (hB : Fine first self R2 c2 R3 c3 B)
    (hR : R1 = R2) (hc : c1 = c2) : Fine first self R c0 R3 c3 (A ++ B) :=
  ⟨hA.1.seq hB.1 hR hc, hA.2.seq hB.2 hR hc⟩

theorem Fine.nil {R : ℕ} {c : Carry} : Fine first self R c R c [] :=
  ⟨Good.nil, Dist.nil⟩

theorem Fine.cast {R R' R1 R1' : ℕ} {cIn cOut cIn1 cOut1 : Carry} {ops : RegionOperations F}
    (h : Fine first self R cIn R' cOut ops) (h1 : R1 = R) (hc1 : cIn1 = cIn)
    (h2 : R1' = R') (hc2 : cOut1 = cOut) : Fine first self R1 cIn1 R1' cOut1 ops :=
  ⟨h.1.cast h1 hc1 h2 hc2, h.2.cast h1 hc1 h2 hc2⟩

theorem Fine.flatMap {f : ℕ → ℕ} {cf : ℕ → Carry} {g : ℕ → RegionOperations F} (n : ℕ)
    (h : ∀ j < n, Fine first self (f j) (cf j) (f (j + 1)) (cf (j + 1)) (g j)) :
    Fine first self (f 0) (cf 0) (f n) (cf n) ((List.range n).flatMap g) :=
  ⟨Good.flatMap n fun j hj => (h j hj).1, Dist.flatMap n fun j hj => (h j hj).2⟩

theorem zeroUnitOps_fine : Fine first self 0 .none 2 .none (zeroUnitOps self) :=
  ⟨zeroUnitOps_good, zeroUnitOps_dist self⟩

theorem bytesInOps_fine (r : ℕ) {b0 b1 b2 b3 : Cell}
    (h0 : Src first self r .none b0) (h1 : Src first self r .none b1)
    (h2 : Src first self r .none b2) (h3 : Src first self r .none b3) :
    Fine first self r .none (r + 2) .zOnly (bytesInOps self r b0 b1 b2 b3) :=
  ⟨bytesInOps_good r h0 h1 h2 h3, bytesInOps_dist self r b0 b1 b2 b3⟩

theorem xorNormOps_fine (r : ℕ) {accIn : Option Cell} {add1 sIn : Cell} (kf : ℕ) (beforeW : Bool)
    (hacc : match accIn with | some c => Src first self r .none c | none => True)
    (hadd1 : Src first self r (if accIn.isSome then .none else .zOnly) add1)
    (hsIn : Src first self r (if accIn.isSome then .none else .zOnly) sIn) :
    Fine first self r (if accIn.isSome then .none else .zOnly)
      (r + 3) (if beforeW then .yz else .zOnly)
      (xorNormOps self r accIn add1 sIn kf beforeW) :=
  ⟨xorNormOps_good r kf beforeW hacc hadd1 hsIn, xorNormOps_dist self r accIn add1 sIn kf beforeW⟩

theorem majNormOps_fine (r : ℕ) {s1 s2 : Cell} (kfExtra : ℕ) (neg1 : Bool)
    (hs1 : Src first self r .zOnly s1) (hs2 : Src first self r .zOnly s2) :
    Fine first self r .zOnly (r + 3) .zOnly (majNormOps self r s1 s2 kfExtra neg1) :=
  ⟨majNormOps_good r kfExtra neg1 hs1 hs2, majNormOps_dist self r s1 s2 kfExtra neg1⟩

theorem eUnitOps_fine (r : ℕ) {zIn : Option Cell} {xIn : Cell} (kf : ℕ)
    (hzIn : match zIn with | some c => Src first self r .none c | none => True)
    (hxIn : Src first self r (if zIn.isSome then .none else .zOnly) xIn) :
    Fine first self r (if zIn.isSome then .none else .zOnly) (r + 4) .none
      (eUnitOps self r zIn xIn kf) :=
  ⟨eUnitOps_good r kf hzIn hxIn, eUnitOps_dist self r zIn xIn kf⟩

theorem aUnitOps_fine (r : ℕ) {zIn : Option Cell} (kf : ℕ) {prevSp : Option Cell}
    (hzIn : match zIn with | some c => Src first self r .none c | none => True)
    (hzero : Src first self r (if zIn.isSome then .none else .zOnly) (zeroCell self))
    (hprev : match prevSp with
      | some p => Src first self r (if zIn.isSome then .none else .zOnly) p
      | none => True) :
    Fine first self r (if zIn.isSome then .none else .zOnly)
      (r + if prevSp.isSome then 5 else 4) .none
      (aUnitOps self r zIn kf prevSp) :=
  ⟨aUnitOps_good r kf hzIn hzero hprev, aUnitOps_dist self r zIn kf prevSp⟩

theorem wUnitOps_fine (r : ℕ) (carryZero : Bool) :
    Fine first self r (if carryZero then .zOnly else .yz) (r + 4) .none
      (wUnitOps self r carryZero) :=
  ⟨wUnitOps_good r carryZero, wUnitOps_dist self r carryZero⟩

end Fine

section Rounds
variable {first self : ℕ}

theorem prefixOps_fine : Fine first self 0 .none (base 1) (baseCarry 1) (prefixOps first self) := by
  unfold prefixOps
  refine (((zeroUnitOps_fine.seq
    (bytesInOps_fine w0Row (src_byte (by omega)) (src_byte (by omega))
      (src_byte (by omega)) (src_byte (by omega))) rfl rfl).seq
    (eUnitOps_fine e1Row (zIn := none) _ trivial (src_zero (by decide))) rfl rfl).seq
    (aUnitOps_fine a1Row (zIn := some (wPlain self 0)) _ (prevSp := none)
      (src_wPlain (by decide) (by decide)) (src_zero (by decide)) trivial) rfl rfl).cast
    rfl rfl rfl rfl

theorem wordOps_fine (t : ℕ) (ht : t ∈ List.range 64) (h1 : 1 ≤ t) :
    Fine first self (base t) (baseCarry t) (rnd t) (rndCarry t) (wordOps first self t) := by
  obtain ⟨hb12, hle5, hle15, hge16⟩ := word_rows_lo t ht h1
  have ht' := List.mem_range.mp ht
  have hbc : baseCarry t = .none := by unfold baseCarry; simp; omega
  by_cases h5 : t ≤ 5
  · have hrnd := hle5 h5
    have hrc : rndCarry t = .none := by unfold rndCarry; simp; omega
    simp only [wordOps, h5, ite_true]
    exact ((bytesInOps_fine (base t) (src_byte (by omega)) (src_byte (by omega))
      (src_byte (by omega)) (src_byte (by omega))).seq
      (wUnitOps_fine (base t + 2) true) rfl rfl).cast rfl hbc (by omega) hrc
  by_cases h15 : t ≤ 15
  · have hrnd := hle15 (by omega) h15
    have hrc : rndCarry t = .none := by unfold rndCarry; simp; omega
    simp only [wordOps, h5, h15, ite_true, ite_false]
    exact Fine.nil.cast rfl hbc hrnd hrc
  obtain ⟨hw7a, hw7b, hw16a, hw16b⟩ := hge16 (by omega)
  by_cases h61 : t ≤ 61
  · obtain ⟨ks1, ks0, kboth⟩ := word_rows_mid t ht (by omega) h61
    have hrc : rndCarry t = .none := by unfold rndCarry; simp; omega
    simp only [wordOps, h5, h15, h61, ite_true, ite_false]
    cases hs1 : s1Const t
    · cases hs0 : s0Const t
      · obtain ⟨h2, h15', hwr, hrnd⟩ := kboth hs1 hs0
        simp only [Bool.false_eq_true, ite_false]
        exact (((xorNormOps_fine (base t) (accIn := some _) _ false
          (src_wPlain hw7a hw7b) (src_wPlain hw16a hw16b) (src_Z (by omega) h2)).seq
          (xorNormOps_fine (base t + 3) (accIn := none) _ true
            trivial (src_zero (by omega)) (src_X (by omega) (by omega))) rfl rfl).seq
          (wUnitOps_fine (wRow t) false) hwr.symm rfl).cast rfl hbc (by omega) hrc
      · obtain ⟨h2, hwr, hrnd⟩ := ks0 hs1 hs0
        simp only [Bool.false_eq_true, ite_false, ite_true]
        exact ((xorNormOps_fine (base t) (accIn := some _) _ true
          (src_wPlain hw7a hw7b) (src_wPlain hw16a hw16b) (src_Z (by omega) h2)).seq
          (wUnitOps_fine (wRow t) false) hwr.symm rfl).cast rfl hbc (by omega) hrc
    · obtain ⟨h15', hwr, hrnd⟩ := ks1 hs1
      simp only [ite_true]
      exact ((xorNormOps_fine (base t) (accIn := some _) _ true
        (src_wPlain hw7a hw7b) (src_wPlain hw16a hw16b) (src_X (by omega) h15')).seq
        (wUnitOps_fine (wRow t) false) hwr.symm rfl).cast rfl hbc (by omega) hrc
  · obtain ⟨h2, h15', hrnd⟩ := word_rows_hi t ht (by omega)
    have hrc : rndCarry t = .zOnly := by unfold rndCarry; simp; omega
    simp only [wordOps, h5, h15, h61, ite_false]
    exact ((xorNormOps_fine (base t) (accIn := some _) _ false
      (src_wPlain hw7a hw7b) (src_wPlain hw16a hw16b) (src_Z (by omega) h2)).seq
      (xorNormOps_fine (base t + 3) (accIn := none) _ false
        trivial (src_zero (by omega)) (src_X (by omega) (by omega))) rfl rfl).cast
      rfl hbc (by omega) hrc

theorem roundOps_fine (t : ℕ) (ht : t ∈ List.range 64) (h1 : 1 ≤ t) :
    Fine first self (rnd t) (rndCarry t) (base (t + 1)) (baseCarry (t + 1)) (roundOps self t) := by
  obtain ⟨hr12, hwP, he3, he0, he1, he2, ha0, ha3, ha2, ha3d, hnext, hlast⟩ := round_rows t ht h1
  have ht' := List.mem_range.mp ht
  unfold roundOps
  dsimp only
  have hc1 : Fine first self (rnd t) (rndCarry t) (rnd t + 3) .zOnly
      (xorNormOps self (rnd t) (if 62 ≤ t then none else some (wPlain self t))
        (if 4 ≤ t then ePlain self (t - 3) else zeroCell self) (eSig self t)
        (kc t + (if 4 ≤ t then 0 else e0 (3 - t)) + if constW t then wConst t else 0) false) := by
    by_cases h62 : 62 ≤ t
    · have hrc : rndCarry t = .zOnly := by unfold rndCarry; simp [h62]
      simp only [h62, ite_true]
      exact (xorNormOps_fine (rnd t) (accIn := none) _ false trivial
        (src_ite (fun h => src_Z (by omega) (he3 h)) (fun _ => src_zero (by omega)))
        (src_Z (by omega) he0)).cast rfl hrc rfl rfl
    · have hrc : rndCarry t = .none := by unfold rndCarry; simp [h62]
      obtain ⟨hw1, hw2⟩ := hwP (by omega)
      simp only [h62, ite_false]
      exact (xorNormOps_fine (rnd t) (accIn := some _) _ false
        (src_wPlain hw1 hw2)
        (src_ite (fun h => src_Z (by omega) (he3 h)) (fun _ => src_zero (by omega)))
        (src_Z (by omega) he0)).cast rfl hrc rfl rfl
  have hc2 : Fine first self (rnd t + 3) .zOnly (rnd t + 6) .zOnly
      (if 2 ≤ t then majNormOps self (rnd t + 3) (eSp self t) (eSp self (t - 1)) 0 false
       else majNormOps self (rnd t + 3) (zeroCell self) (eSp self t) (sp (e0 0)) false) := by
    by_cases h2 : 2 ≤ t
    · simp only [h2, ite_true]
      exact majNormOps_fine (rnd t + 3) 0 false
        (src_X (by omega) (by omega)) (src_X (by omega) (he1 h2))
    · simp only [h2, ite_false]
      exact majNormOps_fine (rnd t + 3) _ false
        (src_zero (by omega)) (src_X (by omega) (by omega))
  have hc3 : Fine first self (rnd t + 6) .zOnly (rnd t + 9) .zOnly
      (if 3 ≤ t then majNormOps self (rnd t + 6) (eSp self t) (eSp self (t - 2)) 0 true
       else majNormOps self (rnd t + 6) (eSp self t) (zeroCell self) (sp (e0 (2 - t))) true) := by
    by_cases h3 : 3 ≤ t
    · simp only [h3, ite_true]
      exact majNormOps_fine (rnd t + 6) 0 true
        (src_X (by omega) (by omega)) (src_X (by omega) (he2 h3))
    · simp only [h3, ite_false]
      exact majNormOps_fine (rnd t + 6) _ true
        (src_X (by omega) (by omega)) (src_zero (by omega))
  have hc4 : Fine first self (rnd t + 9) .zOnly (rnd t + 12) .zOnly
      (xorNormOps self (rnd t + 9) none (zeroCell self) (aSig self t) 0 false) :=
    xorNormOps_fine (rnd t + 9) (accIn := none) 0 false trivial
      (src_zero (by omega)) (src_Z (by omega) ha0)
  have hc5 : Fine first self (rnd t + 12) .zOnly (rnd t + 15) .zOnly
      (if 3 ≤ t then majNormOps self (rnd t + 12) (aPair self t) (aSp self (t - 2)) 0 false
       else if t = 2 then majNormOps self (rnd t + 12) (zeroCell self) (aPair self 2) (sp (a0 0)) false
       else majNormOps self (rnd t + 12) (zeroCell self) (aSp self 1) (sp (a0 0) + sp (a0 1)) false) := by
    by_cases h3 : 3 ≤ t
    · obtain ⟨hp, hs⟩ := ha3 h3
      simp only [h3, ite_true]
      exact majNormOps_fine (rnd t + 12) 0 false (src_Z (by omega) hp) (src_X (by omega) hs)
    · by_cases h2 : t = 2
      · subst h2
        simp only [h3, ite_false, ite_true]
        exact majNormOps_fine (rnd 2 + 12) _ false
          (src_zero (by omega)) (src_Z (by omega) (ha2 rfl))
      · have h1' : t = 1 := by omega
        subst h1'
        simp only [h3, h2, ite_false]
        exact majNormOps_fine (rnd 1 + 12) _ false
          (src_zero (by omega)) (src_X (by omega) (by omega))
  have h15 : Fine first self (rnd t) (rndCarry t) (rnd t + 15) .zOnly _ :=
    ((((hc1.seq hc2 rfl rfl).seq hc3 (by omega) rfl).seq hc4 (by omega) rfl).seq
      hc5 (by omega) rfl).cast rfl rfl (by omega) rfl
  by_cases h63 : t < 63
  · have hbc : baseCarry (t + 1) = .none := by unfold baseCarry; simp; omega
    have hbn := hnext h63
    simp only [h63, ite_true]
    have ha := aUnitOps_fine (first := first) (rnd t + 15) (zIn := none) 0
      (prevSp := some (aSp self t)) trivial (src_zero (by omega)) (src_X (by omega) (by omega))
    have he := eUnitOps_fine (first := first) (rnd t + 20)
      (zIn := some (cell self cZ (rnd t + 9))) (if 4 ≤ t then 0 else a0 (3 - t))
      (src_Z (by omega) (by omega))
      (src_ite (fun h => src_Z (by omega) (ha3d h)) (fun _ => src_zero (by omega)))
    exact (h15.seq (ha.seq he rfl rfl) rfl rfl).cast rfl rfl (by omega) hbc
  · have ht63 : t = 63 := by omega
    subst ht63
    simp only [h63, ite_false, List.append_nil]
    exact h15.cast rfl rfl (hlast rfl) rfl

theorem digestOps_good (i : ℕ) :
    Good first self (base 64) .zOnly (base 64) .zOnly (digestOps self i) := by
  obtain ⟨hb12, ha63, ha62, ha61, ha60, hr9, he63, he62, he61⟩ := digest_rows
  refine Good.preserve fun S hS => ?_
  have hz : (zeroCell self).cell ∈ S := src_zero (by omega) S hS
  unfold digestOps
  match i with
  | 0 => exact bytesOutOps_assigned self _ S _ _ (src_carryZ (by decide) S hS) hz
  | 1 => exact bytesOutOps_assigned self _ S _ _ (src_Z (by omega) ha63 S hS) hz
  | 2 => exact bytesOutOps_assigned self _ S _ _ (src_Z (by omega) ha62 S hS) hz
  | 3 => exact bytesOutOps_assigned self _ S _ _ (src_Z (by omega) ha61 S hS) hz
  | 4 =>
    exact bytesOut4Ops_assigned self _ S _ _ _
      (src_Z (by omega) ha60 S hS) (src_Z (by omega) hr9 S hS)
  | 5 => exact bytesOutOps_assigned self _ S _ _ (src_Z (by omega) he63 S hS) hz
  | 6 => exact bytesOutOps_assigned self _ S _ _ (src_Z (by omega) he62 S hS) hz
  | _ + 7 => exact bytesOutOps_assigned self _ S _ _ (src_Z (by omega) he61 S hS) hz

theorem digRow_step_ne4 (i : ℕ) (h : i ≠ 4) : digRow (i + 1) = digRow i + 4 := by
  unfold digRow
  split_ifs <;> omega

theorem digRow_step_4 : digRow 5 = digRow 4 + 5 := by
  unfold digRow
  simp only [show 5 ≤ 4 ↔ False by decide, show 4 ≤ 4 ↔ True by decide, ite_true, ite_false]

theorem digestOps_dist (i : ℕ) (hi : i < 8) :
    Dist (digRow i) .none (digRow (i + 1)) .none (digestOps self i) := by
  unfold digestOps
  match i with
  | 0 => exact (bytesOutOps_dist self (digRow 0) _ _).cast rfl rfl (digRow_step_ne4 0 (by omega)) rfl
  | 1 => exact (bytesOutOps_dist self (digRow 1) _ _).cast rfl rfl (digRow_step_ne4 1 (by omega)) rfl
  | 2 => exact (bytesOutOps_dist self (digRow 2) _ _).cast rfl rfl (digRow_step_ne4 2 (by omega)) rfl
  | 3 => exact (bytesOutOps_dist self (digRow 3) _ _).cast rfl rfl (digRow_step_ne4 3 (by omega)) rfl
  | 4 => exact (bytesOut4Ops_dist self (digRow 4) _ _ _).cast rfl rfl digRow_step_4 rfl
  | 5 => exact (bytesOutOps_dist self (digRow 5) _ _).cast rfl rfl (digRow_step_ne4 5 (by omega)) rfl
  | 6 => exact (bytesOutOps_dist self (digRow 6) _ _).cast rfl rfl (digRow_step_ne4 6 (by omega)) rfl
  | 7 => exact (bytesOutOps_dist self (digRow 7) _ _).cast rfl rfl (digRow_step_ne4 7 (by omega)) rfl
  | n + 8 => exact absurd hi (by omega)

theorem rounds_fine :
    Fine first self 0 .none (base 64) .zOnly
      (prefixOps first self ++
        (List.range 63).flatMap (fun j => wordOps first self (j + 1) ++ roundOps self (j + 1))) := by
  refine (prefixOps_fine.seq
    (Fine.flatMap (f := fun j => base (j + 1)) (cf := fun j => baseCarry (j + 1)) 63 ?_)
    rfl rfl).cast rfl rfl rfl rfl
  intro j hj
  have hm : j + 1 ∈ List.range 64 := List.mem_range.mpr (by omega)
  exact (wordOps_fine (j + 1) hm (by omega)).seq (roundOps_fine (j + 1) hm (by omega)) rfl rfl

theorem mainOps_good :
    Good first self 0 .none (base 64) .zOnly (mainOps first self) := by
  unfold mainOps
  refine rounds_fine.1.seq
    (Good.flatMap (f := fun _ => base 64) (cf := fun _ => .zOnly) 8 fun i _ => digestOps_good i)
    rfl rfl

theorem mainOps_dist :
    Dist 0 .none (digRow 8) .none (mainOps first self) := by
  unfold mainOps
  refine rounds_fine.2.advance.seq
    (Dist.flatMap (f := digRow) (cf := fun _ => .none) 8 fun i hi => digestOps_dist (self := self) i hi)
    (by unfold digRow; simp) rfl

end Rounds


/-! ## The whole circuit -/

section Circuit
open SHA256.Semantics

/-- The 24 one-cell byte regions. -/
def byteOps : Operations F :=
  (List.finRange 24).map fun i => .region "byte" [.assignAdvice cX 0 Preimage.privatePrograms[i]]

/-- The three table loads. -/
def tableOps : Operations F :=
  [.loadTable ⟨⟨4⟩⟩ (II2.tableRows.map (·.1)), .loadTable ⟨⟨5⟩⟩ (II2.tableRows.map (·.2.1)),
    .loadTable ⟨⟨6⟩⟩ (II2.tableRows.map (·.2.2))]

theorem main_operations (first : ℕ) :
    main.operations first = byteOps ++ (.region "main" (mainOps first (first + 24)) :: tableOps) :=
  rfl

theorem blank_operations (i : ℕ) :
    blank.operations i = List.replicate 25 (.region "" [] : Operation F) :=
  rfl

theorem mem_blank {i : ℕ} {op : Operation F} (h : op ∈ blank.operations i) : op = .region "" [] :=
  (List.mem_replicate.mp h).2

theorem byteOps_regionCount : byteOps.regionCount = 24 := rfl

theorem tableRows_ne_nil : II2.tableRows ≠ [] := by
  decide +kernel

theorem cleanLookups_aux : II2.cleanLookups.Forall (·.auxiliarySelectorIndices = []) := by
  decide +kernel

theorem synth_main (config : ConfigII2) (h : @Eq ConfigureCounts config {})
    (input : Var Interface.Input F) : Solution.MidnightSHA256Pareto.synthesizeII2 config input = main := by
  simp only [Solution.MidnightSHA256Pareto.synthesizeII2, synthesizeFrom, h, ↓reduceIte]

theorem synth_blank (config : ConfigII2) (h : ¬@Eq ConfigureCounts config {})
    (input : Var Interface.Input F) : Solution.MidnightSHA256Pareto.synthesizeII2 config input = blank := by
  simp only [Solution.MidnightSHA256Pareto.synthesizeII2, synthesizeFrom, h, ↓reduceIte]

/-- Every operation of a byte region assigns column `X` at row 0 from a hint. -/
theorem mem_byteOps {op : Operation F} (h : op ∈ byteOps) :
    ∃ i : Fin 24, op = .region "byte" [.assignAdvice cX 0 Preimage.privatePrograms[i]] := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
  exact ⟨i, rfl⟩

/-! ### Registration and lookup activations -/

theorem opOK_registered {op : RegionOperation F} (h : OpOK op) :
    RegionOperation.KeygenRegistered II2.cleanGates II2.cleanLookups
      [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]
      [cX.toAny, cZ.toAny, (⟨1⟩ : Column .instance).toAny] op := by
  cases op with
  | assignFixed c row x =>
    obtain ⟨n⟩ := c
    simp only [OpOK] at h
    simp only [RegionOperation.KeygenRegistered, List.mem_cons, Column.mk.injEq]
    omega
  | constrainEqual a b =>
    simp only [OpOK] at h
    simp only [RegionOperation.KeygenRegistered, List.mem_cons]
    tauto
  | enableGate g row => exact h
  | enableLookup l en row => exact h.1
  | assignAdvice => trivial
  | constrainConstant => exact h.elim
  | constrainInstance => exact h.elim

theorem main_registered (first : ℕ) :
    (main.operations first).KeygenRegistered II2.cleanGates II2.cleanLookups
      [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩]
      [cX.toAny, cZ.toAny, (⟨1⟩ : Column .instance).toAny] := by
  rw [main_operations, Operations.KeygenRegistered.append,
    Operations.KeygenRegistered.region_cons]
  refine ⟨?_, (mainOps_ok first (first + 24)).imp fun _ h => opOK_registered h, ?_⟩
  · rw [Operations.KeygenRegistered, List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨i, rfl⟩ := mem_byteOps hop
    simp [Operation.KeygenRegistered, RegionOperation.KeygenRegistered]
  · simp [tableOps, Operations.KeygenRegistered, Operation.KeygenRegistered]

theorem opOK_lookupWF {op : RegionOperation F} (h : OpOK op) :
    RegionOperation.LookupActivationWellFormed op := by
  cases op with
  | enableLookup l en row =>
    obtain ⟨-, rfl⟩ := h
    exact ⟨⟨_, List.mem_singleton_self _, rfl⟩, by simp⟩
  | _ => trivial

theorem main_lookupWF (first : ℕ) : (main.operations first).LookupActivationsWellFormed := by
  rw [main_operations, Operations.LookupActivationsWellFormed, List.forall_append,
    List.forall_cons]
  refine ⟨?_, (mainOps_ok first (first + 24)).imp fun _ h => opOK_lookupWF h, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨i, rfl⟩ := mem_byteOps hop
    simp [Operation.LookupActivationsWellFormed, RegionOperations.LookupActivationsWellFormed,
      RegionOperation.LookupActivationWellFormed]
  · simp [tableOps, Operation.LookupActivationsWellFormed]

theorem aux_nil_of_opOK {l : LookupArgument F} {en : List Selector} {row : ℕ}
    (h : OpOK (.enableLookup l en row)) : l.auxiliarySelectorIndices = [] :=
  List.forall_iff_forall_mem.mp cleanLookups_aux l h.1

theorem regionAgree_of_ok {ops : RegionOperations F} (h : ops.Forall OpOK) :
    RegionOperations.LookupSelectorAssignmentsAgree ops := by
  rw [RegionOperations.LookupSelectorAssignmentsAgree, List.forall_iff_forall_mem]
  intro op hop
  have hok := List.forall_iff_forall_mem.mp h op hop
  cases op with
  | enableLookup l en row =>
    simp [RegionOperation.LookupSelectorAssignmentsAgreeWith, aux_nil_of_opOK hok]
  | _ => trivial

theorem main_agree (first : ℕ) : (main.operations first).LookupSelectorAssignmentsAgree := by
  rw [main_operations, Operations.LookupSelectorAssignmentsAgree, List.forall_append,
    List.forall_cons]
  refine ⟨?_, regionAgree_of_ok (mainOps_ok first (first + 24)), ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨i, rfl⟩ := mem_byteOps hop
    exact regionAgree_of_ok (by simp [OpOK])
  · simp [tableOps, Operation.LookupSelectorAssignmentsAgree]

theorem regionAnchored_of_ok {ops : RegionOperations F} (h : ops.Forall OpOK)
    (anchor : ℕ → FloorPlanner.RegionColumn) : RegionOperations.LookupSelectorsAnchoredBy ops anchor := by
  intro l en row hmem s hs
  rw [aux_nil_of_opOK (List.forall_iff_forall_mem.mp h _ hmem)] at hs
  exact absurd hs List.not_mem_nil

theorem main_anchored (first : ℕ) (anchor : ℕ → FloorPlanner.RegionColumn) :
    (main.operations first).LookupSelectorsAnchoredBy anchor := by
  rw [main_operations, Operations.LookupSelectorsAnchoredBy, List.forall_append,
    List.forall_cons]
  refine ⟨?_, regionAnchored_of_ok (mainOps_ok first (first + 24)) anchor, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨i, rfl⟩ := mem_byteOps hop
    exact regionAnchored_of_ok (by simp [OpOK]) anchor
  · simp [tableOps]

/-! ### Distinct writes -/

theorem flatMap_sublist {α β : Type} (l : List α) {f g : α → List β}
    (h : ∀ a, (f a).Sublist (g a)) : (l.flatMap f).Sublist (l.flatMap g) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.flatMap_cons]; exact (h a).append ih

theorem adviceWritesDistinct_of_wr {ops : RegionOperations F} (h : (ops.flatMap wr).Nodup) :
    RegionOperations.AdviceWritesDistinct ops := by
  unfold RegionOperations.AdviceWritesDistinct RegionOperations.adviceWrites
  have hsub : ((ops.flatMap RegionOperation.adviceWrites).map
      (fun p : Column .advice × ℕ => (p.1.index, p.2))).Sublist (ops.flatMap wr) := by
    rw [List.map_flatMap]
    apply flatMap_sublist
    intro op
    cases op <;> simp [RegionOperation.adviceWrites, wr]
  refine List.Nodup.of_map _ (hsub.nodup h)

theorem nodup_flatMap_key {α β : Type} {f : α → List β} :
    ∀ {l : List α}, (l.flatMap f).Nodup → ∀ {a b : α} {k : β}, a ∈ l → b ∈ l → k ∈ f a →
      k ∈ f b → a = b
  | [], _, _, _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: l, h, a, b, k, ha, hb, hka, hkb => by
    rw [List.flatMap_cons, List.nodup_append] at h
    obtain ⟨_, h2, h3⟩ := h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd rfl (h3 k hka k (List.mem_flatMap.mpr ⟨b, hb', hkb⟩))
    · exact absurd rfl (h3 k hkb k (List.mem_flatMap.mpr ⟨a, ha', hka⟩))
    · exact nodup_flatMap_key h2 ha' hb' hka hkb

theorem fixedAgree_of_wr {ops : RegionOperations F} (h : (ops.flatMap wr).Nodup) :
    RegionOperations.FixedAssignmentsAgree ops := by
  intro column row x y hx hy
  have := nodup_flatMap_key (k := (column.index + 7, row)) h hx hy (by simp [wr]) (by simp [wr])
  injection this

theorem mainOps_wr (first self : ℕ) : ((mainOps first self).flatMap wr).Nodup :=
  (mainOps_dist (first := first) (self := self)).2.2.1

theorem main_distinct (first : ℕ) : (main.operations first).AdviceWritesDistinct := by
  rw [main_operations, Operations.AdviceWritesDistinct, List.forall_append, List.forall_cons]
  refine ⟨?_, adviceWritesDistinct_of_wr (mainOps_wr first (first + 24)), ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨i, rfl⟩ := mem_byteOps hop
    simp [Operation.AdviceWritesDistinct, RegionOperations.AdviceWritesDistinct,
      RegionOperations.adviceWrites, RegionOperation.adviceWrites]
  · simp [tableOps, Operation.AdviceWritesDistinct]

/-! ### Fixed writes -/

theorem regionFixedColumns_ok {ops : RegionOperations F} (h : ops.Forall OpOK) :
    ∀ c ∈ RegionOperations.fixedColumns ops, c.index < 4 := by
  intro c hc
  rw [RegionOperations.fixedColumns, List.mem_filterMap] at hc
  obtain ⟨op, hop, hc⟩ := hc
  have hok := List.forall_iff_forall_mem.mp h op hop
  cases op <;> simp_all [OpOK]

theorem byteOps_loaded : byteOps.loadedTableColumns = [] := by
  unfold Operations.loadedTableColumns
  rw [List.filterMap_eq_nil_iff]
  intro op hop
  obtain ⟨i, rfl⟩ := mem_byteOps hop
  rfl

theorem byteOps_regionFixed : byteOps.regionFixedColumns = [] := by
  unfold Operations.regionFixedColumns
  rw [List.flatMap_eq_nil_iff]
  intro op hop
  obtain ⟨i, rfl⟩ := mem_byteOps hop
  rfl

theorem main_fixed (first : ℕ) : (main.operations first).FixedWritesLawful [] := by
  have hloaded : (main.operations first).loadedTableColumns = [⟨4⟩, ⟨5⟩, ⟨6⟩] := by
    rw [main_operations, Operations.loadedTableColumns_append, byteOps_loaded]
    simp [tableOps, tableRows_ne_nil]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [main_operations, List.forall_append, List.forall_cons]
    refine ⟨List.forall_iff_forall_mem.mpr fun op hop => ?_,
      fixedAgree_of_wr (mainOps_wr first (first + 24)),
      by simp [tableOps, Operation.FixedAssignmentsAgree]⟩
    obtain ⟨i, rfl⟩ := mem_byteOps hop
    intro c row x y hx
    simp at hx
  · rw [hloaded]; decide
  · rw [hloaded, List.disjoint_left]
    intro c hc hreg
    rw [main_operations, Operations.regionFixedColumns_append, byteOps_regionFixed,
      List.nil_append] at hreg
    simp only [Operations.regionFixedColumns, List.flatMap_cons, tableOps, List.flatMap_nil,
      List.append_nil] at hreg
    have := regionFixedColumns_ok (mainOps_ok first (first + 24)) c hreg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> simp at this
  · exact List.disjoint_nil_right _

/-! ### Consumed cells -/

theorem FIn_hintGet (S : List Halo2.Cell) (h : String) (c : ℕ) (o : Fin c) :
    FIn S (.hintGet h c (.const 0) o) := by
  simp [FIn, Witgen.fieldReads, Witgen.u64Reads]

theorem byteOps_assignedFrom_gen (l : List (Fin 24)) (region : ℕ) (S : List Halo2.Cell) :
    Operations.AssignedFrom RegionOperation.Consumes region S
      (l.map fun i => .region "byte" [.assignAdvice cX 0 Preimage.privatePrograms[i]]) := by
  induction l generalizing region S with
  | nil => exact .nil region S
  | cons i l ih =>
    rw [List.map_cons, Operations.assignedFrom_region_iff]
    refine ⟨?_, ih _ _⟩
    rw [RegionOperations.assignedFrom_cons_iff]
    refine ⟨?_, .nil _⟩
    have : Preimage.privatePrograms[i] =
        Witgen.WitgenIROver.ofFExpr (.hintGet Preimage.hintKey 24 (.const 0) i) := by
      simp [Preimage.privatePrograms]
    rw [this]
    exact consumes_ofFExpr (FIn_hintGet _ _ _ _)

theorem mem_assignedCellsFrom_byteOps_gen (l : List (Fin 24)) (region k : ℕ)
    (hk : k < l.length) :
    Halo2.Cell.of (region + k) 0 cX ∈ Operations.assignedCellsFrom
      (l.map fun i => .region "byte" [.assignAdvice cX 0 Preimage.privatePrograms[i]]) region := by
  induction l generalizing region k with
  | nil => simp at hk
  | cons i l ih =>
    simp only [List.map_cons, Operations.assignedCellsFrom, List.mem_append]
    cases k with
    | zero =>
      left
      simp [RegionOperations.assignedCells, RegionOperation.assignedCells]
    | succ k =>
      right
      have := ih (region + 1) k (by simpa using hk)
      rwa [show region + 1 + k = region + (k + 1) by omega] at this

theorem byteOps_assignedFrom (region : ℕ) (S : List Halo2.Cell) :
    Operations.AssignedFrom RegionOperation.Consumes region S byteOps :=
  byteOps_assignedFrom_gen _ region S

theorem byte_mem (first : ℕ) (i : ℕ) (hi : i < 24) :
    (byteCell first i).cell ∈ Operations.assignedCellsFrom byteOps first := by
  have := mem_assignedCellsFrom_byteOps_gen (List.finRange 24) first i (by simpa using hi)
  simpa [byteCell, byteOps, AssignedCell.of_cell] using this

theorem main_consumed (first : ℕ) : (main.operations first).ConsumedCellsAssigned first [] := by
  rw [main_operations, Operations.ConsumedCellsAssigned]
  apply Operations.AssignedFrom.append (byteOps_assignedFrom first [])
  rw [byteOps_regionCount, Operations.assignedFrom_region_iff]
  refine ⟨((mainOps_good (first := first) (self := first + 24)) _
    ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun hc => absurd rfl hc, fun i hi => ?_⟩).1, ?_⟩
  · rw [List.nil_append]
    exact byte_mem first i hi
  · simp only [tableOps, Operations.assignedFrom_loadTable_iff]
    exact .nil _ _

theorem blank_consumed (i : ℕ) : (blank.operations i).ConsumedCellsAssigned i [] := by
  rw [blank_operations]
  generalize 25 = n
  induction n generalizing i with
  | zero => exact .nil i []
  | succ n ih =>
    rw [List.replicate_succ, Operations.ConsumedCellsAssigned, Operations.assignedFrom_region_iff]
    exact ⟨.nil _, ih (i + 1)⟩

theorem regionCount_replicate (n : ℕ) :
    Operations.regionCount (List.replicate n (.region "" [] : Operation F)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Operations.regionCount, ih]
    omega

end Circuit

/-! ## The instance -/

@[instance_reducible] noncomputable def elaborated :
    Halo2.ElaboratedCircuit Midnight.F Unit Solution.MidnightSHA256Pareto.ConfigII2
      Challenge.Instances.MidnightSHA256Pareto.Interface.Input
      Challenge.Instances.MidnightSHA256Pareto.Interface.Output
      Solution.MidnightSHA256Pareto.configureII2
      Solution.MidnightSHA256Pareto.synthesizeII2 where
  configureInfo := configureInfo
  registered := by
    rintro ⟨⟩ counts _ input i
    simp only [configure_output]
    by_cases hstart : counts = {}
    · subst hstart
      rw [synth_main _ rfl]
      refine (main_registered i).mono ?_ ?_ ?_ ?_
      · intro gate hgate
        exact List.mem_append_right _ (by rw [configure_gates]; exact hgate)
      · intro argument hargument
        exact List.mem_append_right _ (by rw [configure_lookups]; exact hargument)
      · intro column hcolumn
        exact List.mem_append_right _ (by rw [configure_fixedColumns]; exact hcolumn)
      · intro column hcolumn
        exact List.mem_append_left _
          (List.mem_append_right _ (by rw [configure_permutation]; exact hcolumn))
    · rw [synth_blank _ hstart, Operations.KeygenRegistered, List.forall_iff_forall_mem]
      intro op hop
      rw [mem_blank hop]
      trivial
  consumedCellsAssigned := by
    rintro ⟨⟩ counts _ input i
    show ((Solution.MidnightSHA256Pareto.synthesizeII2
      ((Solution.MidnightSHA256Pareto.configureII2 ()).output counts) input).operations i).ConsumedCellsAssigned
      i []
    rw [configure_output]
    by_cases hstart : counts = {}
    · rw [synth_main _ hstart]; exact main_consumed i
    · rw [synth_blank _ hstart]; exact blank_consumed i
  adviceWritesConsistent := by
    rintro ⟨⟩ counts _ _ input i
    rw [configure_output]
    apply Operations.AdviceWritesDistinct.toConsistent
    by_cases hstart : counts = {}
    · rw [synth_main _ hstart]; exact main_distinct i
    · rw [synth_blank _ hstart, Operations.AdviceWritesDistinct, List.forall_iff_forall_mem]
      intro op hop
      rw [mem_blank hop]
      exact List.nodup_nil
  fixedWritesLawful := by
    rintro ⟨⟩ counts _ input i
    show ((Solution.MidnightSHA256Pareto.synthesizeII2
      ((Solution.MidnightSHA256Pareto.configureII2 ()).output counts) input).operations i).FixedWritesLawful
      ([] ++ ((Solution.MidnightSHA256Pareto.configureII2 ()).delta counts).constants)
    rw [configure_output]
    by_cases hstart : counts = {}
    · subst hstart
      rw [synth_main _ rfl, configure_constants]
      exact main_fixed i
    · rw [synth_blank _ hstart]
      apply Operations.HasNoFixedWrites.fixedWritesLawful
      rw [Operations.HasNoFixedWrites, List.forall_iff_forall_mem]
      intro op hop
      rw [mem_blank hop]
      trivial
  lookupActivationsWellFormed := by
    intro config input i
    by_cases hstart : @Eq ConfigureCounts config {}
    · rw [synth_main _ hstart]; exact main_lookupWF i
    · rw [synth_blank _ hstart, Operations.LookupActivationsWellFormed, List.forall_iff_forall_mem]
      intro op hop
      rw [mem_blank hop]
      trivial
  lookupSelectorAssignmentsAgree_of_registered := by
    rintro ⟨⟩ counts _ input i
    intro _ _ _
    show Operations.LookupSelectorAssignmentsAgree
      ((Solution.MidnightSHA256Pareto.synthesizeII2
        ((Solution.MidnightSHA256Pareto.configureII2 ()).output counts) input).operations i)
    rw [configure_output]
    by_cases hstart : counts = {}
    · rw [synth_main _ hstart]; exact main_agree i
    · rw [synth_blank _ hstart, Operations.LookupSelectorAssignmentsAgree,
        List.forall_iff_forall_mem]
      intro op hop
      rw [mem_blank hop]
      exact RegionOperations.lookupSelectorAssignmentsAgree_nil
  lookupSelectorsAnchoredBy_of_registered := by
    rintro ⟨⟩ counts _ input i anchor _ _
    rw [configure_output]
    by_cases hstart : counts = {}
    · rw [synth_main _ hstart]; exact main_anchored i anchor
    · rw [synth_blank _ hstart, Operations.LookupSelectorsAnchoredBy,
        List.forall_iff_forall_mem]
      intro op hop
      rw [mem_blank hop]
      exact fun argument enabled row hmember => (List.not_mem_nil hmember).elim
  regionCount _ := 25
  regionCount_eq := by
    intro config input i
    show 25 = _
    by_cases hstart : @Eq ConfigureCounts config {}
    · rw [synth_main _ hstart, main_operations, Operations.regionCount_append,
        byteOps_regionCount]
      rfl
    · rw [synth_blank _ hstart, blank_operations, regionCount_replicate]
  synthesisSummary config input i :=
    FloorPlanner.synthesisSummary ((Solution.MidnightSHA256Pareto.synthesizeII2 config input).operations i)
  synthesisSummary_eq _ _ _ := rfl

end II2.Elab
