import Solution.MidnightSHA256Pareto.MainDef
import Midnight.Math.FloorPlanner.SimpleShapes
import Midnight.SHA256.Admission.ConfigurationFacts
import Midnight.Chips.CertifiedCircuit

/-! The computational obligations of `II2` (`candidate`): its configuration and compiled Rust
candidate, its measured resources, and Rust's admission of it.

The main region's operations are handled in two ways. Row and column bounds, copy endpoints
and the absence of constants and instance copies are one kernel-evaluated Boolean pass over the
stream (`main_ok`). Selector enables are handled structurally: every enable lies in a whole
`II2.activation s r` block of the region (`blocks_main`), which gives registration and activation
closure without inspecting the stream. -/

namespace II2.Compiled
open Halo2 Halo2.FloorPlanner Midnight Midnight.Keygen Midnight.Chips
open Midnight.SHA256.Semantics Midnight.Math.FloorPlanner
open Challenge.MidnightSHA256Pareto Challenge.MidnightSHA256Pareto.Configured
open Solution.MidnightSHA256Pareto

/-! ## 1-3. Configuration, source and compiled candidate -/

private theorem bind_plan {α β : Type} (p : Halo2.Configure F α) (f : α → Halo2.Configure F β)
    (counts : ConfigureCounts) :
    (p >>= f).plan counts =
      (((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).1,
        (p.plan counts).2.1.append
          ((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).2.1,
        (p.plan counts).2.2.append
          ((f (p.plan counts).1).plan ((p.plan counts).2.2.apply counts)).2.2) :=
  rfl

private theorem pure_plan {α : Type} (a : α) (counts : ConfigureCounts) :
    (pure a : Halo2.Configure F α).plan counts = (a, {}, {}) :=
  rfl

private theorem startCounts_plan (counts : ConfigureCounts) :
    (Preimage.startCounts : Halo2.Configure F ConfigureCounts).plan counts = (counts, {}, {}) :=
  rfl

private theorem countDelta_empty_append (delta : ConfigureCountDelta) :
    ({} : ConfigureCountDelta).append delta = delta := by
  cases delta
  simp [ConfigureCountDelta.append]

private theorem countDelta_append_empty (delta : ConfigureCountDelta) :
    delta.append ({} : ConfigureCountDelta) = delta := by
  cases delta
  simp [ConfigureCountDelta.append]

private theorem countDelta_empty_apply (counts : ConfigureCounts) :
    ({} : ConfigureCountDelta).apply counts = counts := by
  cases counts
  simp [ConfigureCountDelta.apply]

private theorem run_snd {α : Type} (p : Halo2.Configure F α) (cs : ConstraintSystem F) :
    (p.run cs).2 =
      (p.plan (ConfigureCounts.ofConstraintSystem cs)).2.1.apply cs
        ((p.plan (ConfigureCounts.ofConstraintSystem cs)).2.2.apply
          (ConfigureCounts.ofConstraintSystem cs)) :=
  rfl

/-- The program registers what `II2.configure` does: the start counts it reads and returns
register nothing. -/
theorem program_plan (counts : ConfigureCounts) :
    (candidateII2.program.plan counts).2 = (II2.configure.plan counts).2 := by
  unfold Configured.Candidate.program candidateII2 Solution.MidnightSHA256Pareto.configureII2
    II2.configureWithCounts
  dsimp only
  rw [bind_plan, startCounts_plan]
  dsimp only
  rw [countDelta_empty_apply, bind_plan]
  dsimp only
  rw [pure_plan]
  dsimp only
  rw [ConfigureDelta.empty_append, countDelta_empty_append, ConfigureDelta.append_empty,
    countDelta_append_empty]

/-- 2. The backend compiles the candidate's program to `II2.configured`. -/
theorem source_eq : Backend.compile candidateII2.program = II2.configured := by
  unfold II2.configured Backend.compile
  rw [run_snd, run_snd, program_plan]

theorem configure_output (counts : ConfigureCounts) :
    (II2.configureWithCounts ()).output counts = counts := by
  simp only [II2.configureWithCounts, Halo2.Configure.output_bind, Halo2.Configure.output_pure]
  rfl

/-- 1. Rust synthesizes with the empty counts. -/
theorem config_eq : candidateII2.config = ({} : ConfigureCounts) := by
  show ((II2.configureWithCounts ()).run {}).1 = _
  rw [Halo2.Configure.run_fst, ConfigureCounts.ofConstraintSystem_empty]
  exact configure_output {}

def rust : Rust.Candidate :=
  { source := II2.configured, k := 11, circuit := Configured.publish II2.main, planner := .simple }

/-- 3. The compiled candidate. -/
theorem compiled_eq : candidateII2.compiled = rust := by
  have circuit : candidateII2.circuit = Configured.publish II2.main := by
    show publish (II2.synthesizeFrom candidateII2.config ()) = _
    rw [config_eq]
    simp [II2.synthesizeFrom]
  unfold Configured.Candidate.compiled
  rw [source_eq, circuit]
  rfl

/-! ## The source configuration -/

set_option maxRecDepth 100000

theorem sourceState : II2.configured.selectorFixedStart = none := by decide +kernel
theorem noErrors : II2.configured.errors = #[] := by decide +kernel
theorem adviceQueries :
    QueryLayout.Allocated II2.configured.numAdvice II2.configured.adviceQueries := by decide +kernel
theorem fixedQueries :
    QueryLayout.Allocated II2.configured.numFixed II2.configured.fixedQueries := by decide +kernel
theorem instanceQueries :
    QueryLayout.Allocated II2.configured.numInstance II2.configured.instanceQueries := by
  decide +kernel
theorem no_trash : II2.configured.trashcans = #[] := by decide +kernel

theorem gateAllocation : II2.configured.gates.toList.Forall
    (fun gate => gate.selectorUses.Forall (·.index < II2.configured.numSelectors) ∧
      gate.queries.toList.Forall II2.configured.RegistersQuery) := by
  decide +kernel

theorem gatesLawful : II2.configured.gateSpecs.Forall (GateSpec.Lawful II2.configured) := by
  simp only [CS.gateSpecs, no_trash, Array.append_empty]
  apply List.forall_iff_forall_mem.mpr
  intro gate member
  have valid := List.all_eq_true.mp II2.gates_valid gate member
  have allocated := List.forall_iff_forall_mem.mp gateAllocation gate member
  exact Midnight.SHA256.Admission.gateLawful_of_valid _ _ valid allocated.1 allocated.2

theorem lookupsLawful :
    II2.configured.lookups.toList.Forall (BatchedLookup.Lawful II2.configured) := by
  unfold BatchedLookup.Lawful Halo2.Expression.Registered
  decide +kernel

theorem permutationLawful : II2.configured.permutation.toList.Nodup ∧
    II2.configured.permutation.toList.Forall II2.configured.RegistersPermutation := by
  decide +kernel

theorem selectorKinds : II2.configured.selectorUses.Forall (fun q =>
    II2.configured.selectorUses.Forall (fun r => q.index = r.index → q.simple = r.simple)) := by
  decide +kernel

theorem constantsWellFormed : II2.configured.ConstantsWellFormed := by decide +kernel
theorem validated : II2.configured.validate.isOk = true := by decide +kernel

theorem configuration : II2.configured.WellFormed :=
  ⟨sourceState, noErrors, adviceQueries, fixedQueries, instanceQueries,
    gatesLawful, lookupsLawful, permutationLawful,
    by rw [no_trash]; trivial, by rw [no_trash]; trivial, by rw [no_trash]; trivial,
    selectorKinds, constantsWellFormed, validated⟩

def checked : CS.Checked := ⟨II2.configured, configuration⟩

theorem gatesOwned : II2.configured.gateSpecs.all (fun g => !g.rows) = true := by
  have owned : II2.configured.gates.toList.all (fun g => !g.rows) = true := by decide +kernel
  simpa only [CS.gateSpecs, no_trash, Array.append_empty] using owned

theorem lookupsOwned : II2.configured.lookups.toList.all (·.owned) = true := by decide +kernel
theorem selectorsUsed : II2.configured.unusedSelectors = [] := by decide +kernel

theorem counts : II2.configured.counts = ⟨7, 7, 2, 2⟩ := by
  have h : II2.configured.numAdvice = 7 ∧ II2.configured.numFixed = 7 ∧
      II2.configured.numInstance = 2 ∧ II2.configured.numSelectors = 2 := by decide +kernel
  unfold CS.counts
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]

theorem constantColumn : II2.configured.constantColumn = none := by decide +kernel
theorem noConstantColumns : II2.configured.constantColumns = #[] := by decide +kernel
theorem blinding : II2.configured.blindingFactors = 7 := by decide +kernel

theorem usable : Rust.usableRows rust = 2040 := by
  unfold Rust.usableRows
  rw [show rust.source = II2.configured from rfl, blinding]
  rfl

theorem layoutUsable : (CertifiedCircuit.layoutConfig II2.configured 11).usableRows = 2040 := by
  unfold CertifiedCircuit.layoutConfig Layout.Config.usableRows Layout.Config.rows
  rw [blinding]
  rfl

theorem permAny : (CertifiedCircuit.permutationColumns II2.configured).map Halo2.Layout.ColRef.toAny =
    [⟨.advice, 1⟩, ⟨.advice, 6⟩, ⟨.instance, 1⟩] := by decide +kernel

theorem fixedCols : CertifiedCircuit.fixedColumns II2.configured =
    [⟨0⟩, ⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩, ⟨5⟩, ⟨6⟩] := by
  decide +kernel

attribute [local irreducible] II2.configured

theorem gates_eq : checked.toCleanDelta.gates = II2.cleanGates := by
  have noHandles : checked.rowsHandles = [] := checked.rowsHandles_of_owned gatesOwned
  have noLookupHandles : checked.lookupHandles = [] :=
    checked.lookupHandles_of_owned lookupsOwned
  have noUnusedHandles : checked.unusedHandles = [] :=
    checked.unusedHandles_of_used selectorsUsed
  change checked.gateHandles ++ checked.rowsHandles ++ checked.lookupHandles ++
    checked.unusedHandles = _
  rw [noHandles, noLookupHandles, noUnusedHandles, List.append_nil, List.append_nil,
    List.append_nil]
  unfold II2.cleanGates
  dsimp only [checked, CS.Checked.gateHandles, CS.gateSpecs]
  have same : (II2.configured.gates ++ II2.configured.trashcans).toList =
      II2.configured.gates.toList := by
    rw [no_trash, Array.append_empty]
  rw [List.attach_congr same, List.map_map]
  rfl

theorem lookups_eq : checked.toCleanDelta.lookups = II2.cleanLookups := by
  unfold II2.cleanLookups
  rfl

theorem gateSelectors : II2.cleanGates.all (·.selector.index < 2) = true := by decide +kernel
theorem lookupSelectors : II2.cleanLookups.all (·.masterSelector.index < 2) = true := by
  decide +kernel


/-! ## The operation stream -/

/-- The main region's operations. -/
abbrev B : List (RegionOperation F) := II2.mainOps 0 24

def byteOps : Operations F := (List.finRange 24).map fun i =>
  Operation.region "byte" [.assignAdvice II2.cX 0 Preimage.privatePrograms[i]]

def outCopies : Operations F := (Preimage.expose (II2.main.output 0).toArray).operations 25

def loadOps : Operations F := II2.tables.operations 0

theorem main_ops : II2.main.operations 0 = byteOps ++ [.region "main" B] ++ loadOps := rfl

theorem ops_eq : Rust.operations rust =
    byteOps ++ (.region "main" B :: (outCopies ++ loadOps)) := by
  show List.filter _ (II2.main.operations 0) ++ (_ ++ List.filter _ (II2.main.operations 0)) = _
  rw [main_ops]
  have h1 : List.filter (fun op => !isLoad op) byteOps = byteOps := by
    apply List.filter_eq_self.mpr
    intro op hop
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hop
    rfl
  have h2 : List.filter isLoad byteOps = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro op hop
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hop
    simp [isLoad]
  have h3 : List.filter (fun op => !isLoad op) loadOps = [] := rfl
  have h4 : List.filter isLoad loadOps = loadOps := rfl
  simp only [List.filter_append, h1, h2, h3, h4]
  rfl

attribute [local irreducible] II2.mainOps

theorem mem_byteOps {op : Operation F} (h : op ∈ byteOps) :
    ∃ p, op = .region "byte" [.assignAdvice II2.cX 0 p] := by
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp h
  exact ⟨_, rfl⟩

theorem outCopies_eq : outCopies = (List.range 32).map fun j =>
    Operation.constrainInstance (II2.main.output 0).toArray[j]!.cell ⟨1⟩ j := by
  unfold outCopies
  rw [Preimage.expose_operations]
  rfl

theorem mem_outCopies {op : Operation F} (h : op ∈ outCopies) :
    ∃ j < 32, op = .constrainInstance (II2.main.output 0).toArray[j]!.cell ⟨1⟩ j := by
  rw [outCopies_eq] at h
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h
  exact ⟨j, List.mem_range.mp hj, rfl⟩

theorem loadOps_eq : loadOps =
    [.loadTable ⟨⟨4⟩⟩ (II2.tableRows.map (·.1)), .loadTable ⟨⟨5⟩⟩ (II2.tableRows.map (·.2.1)),
      .loadTable ⟨⟨6⟩⟩ (II2.tableRows.map (·.2.2))] := rfl

theorem tableRows_length : II2.tableRows.length = 1873 := by decide +kernel

/-! ## The regions -/

private theorem indexedRegions_append (left right : Operations F) (i : RegionIndex) :
    (indexedRegions (left ++ right) i).1 =
      (indexedRegions left i).1 ++ (indexedRegions right (indexedRegions left i).2).1 := by
  induction left generalizing i with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | region _ body =>
      simp only [List.cons_append, indexedRegions, ih]
    | constrainInstance _ _ _ | loadTable _ _ =>
      exact ih i

theorem byteRegions : indexedRegions byteOps 0 =
    ((List.finRange 24).map fun i => (i.val, [.assignAdvice II2.cX 0 Preimage.privatePrograms[i]]),
      24) := rfl

theorem tailRegions : (indexedRegions (outCopies ++ loadOps) 25).1 = [] := by
  rw [indexedRegions_append, outCopies_eq]
  rfl

theorem regions_eq : (indexedRegions (Rust.operations rust) 0).1 =
    (List.finRange 24).map (fun i => (i.val, [.assignAdvice II2.cX 0 Preimage.privatePrograms[i]])) ++
      [(24, B)] := by
  rw [ops_eq, indexedRegions_append, byteRegions]
  show _ ++ (24, B) :: (indexedRegions (outCopies ++ loadOps) 25).1 = _
  rw [tailRegions]

theorem mem_regions {idx : Nat} {body : RegionOperations F}
    (h : (idx, body) ∈ (indexedRegions (Rust.operations rust) 0).1) :
    (idx < 24 ∧ ∃ p, body = [.assignAdvice II2.cX 0 p]) ∨ (idx = 24 ∧ body = B) := by
  rw [regions_eq] at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, -, he⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at he
    exact Or.inl ⟨he.1 ▸ i.isLt, _, he.2.symm⟩
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact Or.inr h

/-! ## Placement -/

def byteShapes : List RegionShapeSummary := List.replicate 24 ⟨[.column .advice 1], 1⟩

theorem observe_eq : SimpleShapes.observe (Rust.operations rust) =
    byteShapes ++ [SimpleShapes.region B] := by
  rw [ops_eq, SimpleShapes.observe_append]
  have bytes : SimpleShapes.observe byteOps = byteShapes := by decide +kernel
  have tail : SimpleShapes.observe (outCopies ++ loadOps) = [] := by
    rw [SimpleShapes.observe_append, outCopies_eq]
    rfl
  rw [bytes]
  show _ ++ SimpleShapes.region B :: SimpleShapes.observe (outCopies ++ loadOps) = _
  rw [tail]

private theorem indexRegionSummaries_append (i : Nat) (xs ys : List RegionShapeSummary) :
    indexRegionSummaries i (xs ++ ys) =
      indexRegionSummaries i xs ++ indexRegionSummaries (i + xs.length) ys := by
  induction xs generalizing i with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, indexRegionSummaries, ih, List.length_cons, List.cons.injEq,
      true_and]
    rw [show i + 1 + rest.length = i + (rest.length + 1) by omega]

private theorem start_fold (cs : List RegionColumn) (init : Nat) :
    cs.foldl (fun row column =>
        max row (SimplePlacement.lookup [(.column .advice 1, 24)] column)) init =
      max init (if (RegionColumn.column .advice 1) ∈ cs then 24 else 0) := by
  induction cs generalizing init with
  | nil => simp
  | cons c rest ih =>
    rw [List.foldl_cons, ih]
    simp only [SimplePlacement.lookup, List.mem_cons]
    by_cases hc : RegionColumn.column .advice 1 = c
    · subst hc
      simp only [beq_self_eq_true, ↓reduceIte, true_or]
      split <;> omega
    · have hc' : (RegionColumn.column .advice 1 == c) = false := by simpa using hc
      simp only [hc', Bool.false_eq_true, ↓reduceIte, hc, false_or]
      split <;> omega

theorem starts_of (m : RegionShapeSummary) (hm : RegionColumn.column .advice 1 ∈ m.columns) :
    SimpleShapes.starts (byteShapes ++ [m]) = List.range 25 := by
  unfold SimpleShapes.starts
  rw [indexRegionSummaries_append, List.foldl_append]
  have first : (indexRegionSummaries 0 byteShapes).foldl SimplePlacement.modelStep ⟨[], []⟩ =
      ⟨[(.column .advice 1, 24)], List.range 24⟩ := by decide +kernel
  rw [first]
  show (SimplePlacement.modelStep ⟨[(.column .advice 1, 24)], List.range 24⟩
    (measureRegionSummary 24 m)).2 = _
  simp only [SimplePlacement.modelStep, measureRegionSummary]
  rw [start_fold]
  simp only [hm, ↓reduceIte]
  decide

theorem mainColumns : RegionColumn.column .advice 1 ∈ (SimpleShapes.region B).columns := by
  have h : B = II2.nat II2.cZ 1 (II2.uc 0) ::
      .assignAdvice II2.cX 0 (.ofFExpr (.expr (II2.zeroCell 24))) :: (B.drop 2) := by
    unfold B II2.mainOps II2.prefixOps II2.zeroUnitOps II2.copyOps
    rfl
  rw [h, SimpleShapes.region, SimpleShapes.region]
  exact (mem_unionColumns_iff _ _ _).mpr
    (Or.inr ((mem_unionColumns_iff _ _ _).mpr (Or.inl (by decide))))

theorem starts_eq : SimpleFloorPlanner.starts (Rust.operations rust) = List.range 25 := by
  rw [← SimpleShapes.starts_observe_native, observe_eq]
  exact starts_of _ mainColumns

theorem rust_starts : Rust.starts rust = List.range 25 := by
  change Chips.Layout.Planner.simple.starts II2.configured.constantColumn (Rust.operations rust) = _
  rw [constantColumn]
  exact starts_eq


/-! ## The main region, checked once by the kernel -/

def colOK (c : AnyColumn) : Bool :=
  c.kind == .advice && (c.index == 1 || c.index == 6)

/-- A copy endpoint: an equality-enabled advice cell of a byte region's row 0 or of the main
region's first 2015 rows. -/
def cellOK (c : Halo2.Cell) : Bool :=
  colOK c.column &&
    ((c.regionIndex == 24 && c.rowOffset < 2015) || (c.regionIndex < 24 && c.rowOffset == 0))

/-- What the main region's operations satisfy: allocated columns, rows below 2015, copy endpoints
as `cellOK`, and no deferred constant or instance copy. Enables are `blocks_main`'s. -/
def opOK : RegionOperation F → Bool
  | .assignAdvice c row _ => c.index < 7 && row < 2015
  | .assignFixed c row _ => c.index < 4 && row < 2015
  | .enableGate _ row => row < 2015
  | .enableLookup _ _ row => row < 2015
  | .constrainEqual a b => cellOK a && cellOK b
  | _ => false

set_option maxRecDepth 1000000 in
theorem main_ok : B.all opOK = true := by decide +kernel

theorem opOK_of_mem {op : RegionOperation F} (h : op ∈ B) : opOK op = true :=
  List.all_eq_true.mp main_ok op h

theorem extent_of_ok {op : RegionOperation F} (h : opOK op = true) :
    regionOperationRowExtent op ≤ 2015 := by
  cases op <;> simp_all [opOK, regionOperationRowExtent]

private theorem region_rowCount_le (body : RegionOperations F) (n : Nat)
    (h : ∀ op ∈ body, regionOperationRowExtent op ≤ n) : (SimpleShapes.region body).rowCount ≤ n := by
  induction body with
  | nil => exact Nat.zero_le _
  | cons op rest ih =>
    simp only [SimpleShapes.region]
    exact Nat.max_le.mpr ⟨h op List.mem_cons_self,
      ih fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem le_region_rowCount {body : RegionOperations F} {op : RegionOperation F}
    (h : op ∈ body) : regionOperationRowExtent op ≤ (SimpleShapes.region body).rowCount := by
  induction body with
  | nil => cases h
  | cons x rest ih =>
    simp only [SimpleShapes.region]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem digRow7 : II2.digRow 7 = 2011 := by decide

theorem topOp_mem : RegionOperation.assignAdvice II2.cZ (II2.digRow 7 + 3)
    (.ofFExpr (.expr (II2.ePlain 24 61))) ∈ B := by
  unfold B II2.mainOps
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨7, by simp, ?_⟩
  unfold II2.digestOps II2.bytesOutOps II2.copyOps
  simp

theorem mainRowCount : (SimpleShapes.region B).rowCount = 2015 := by
  apply Nat.le_antisymm
  · exact region_rowCount_le B 2015 fun op h => extent_of_ok (opOK_of_mem h)
  · have := le_region_rowCount topOp_mem
    simp only [regionOperationRowExtent, digRow7] at this
    exact this

/-! ## 4. Resources -/

theorem usedRows_eq : RowResources.usedRows rust = 2039 := by
  unfold RowResources.usedRows
  rw [rust_starts, ← SimpleShapes.observe_eq, observe_eq]
  have key : ∀ m : RegionShapeSummary, m.rowCount = 2015 →
      V1.slottedSummaryEndFrom (byteShapes ++ [m]) (List.range 25) = 2039 := by
    rintro ⟨cols, rc⟩ h
    subst h
    rfl
  exact key _ mainRowCount

set_option maxRecDepth 1000000 in
theorem measure_rust : RowResources.measure rust = claimedII2 := by
  have resources : Resources.measure rust.source rust.k = ⟨2048, 7, 12, 4, 1, 1, 9, 1, 0, 994⟩ := by
    decide +kernel
  have queries : QueryResources.queryEvaluations rust.source rust.k = 30 := by decide +kernel
  have work : WorkResources.counts rust.source rust.k = ⟨171, 2, 3, 24, 1, 7⟩ := by decide +kernel
  unfold RowResources.measure claimedII2
  rw [resources, queries, work, usedRows_eq]

/-- 4. The measured resources. -/
theorem mainCost : RowResources.measure candidateII2.compiled = claimedII2 := by
  rw [compiled_eq]
  exact measure_rust


/-! ## 5. Exportability -/

set_option maxRecDepth 1000000 in
theorem exportable_rust : Rust.Exportable rust := by
  unfold Rust.Exportable
  decide +kernel

/-- 5. Every witness program is in the exported IR fragment. -/
theorem exportable : Rust.Exportable candidateII2.compiled := by
  rw [compiled_eq]
  exact exportable_rust

/-! ## Selector enables, structurally -/

/-- Operations that enable a selector. -/
def acts : RegionOperation F → Bool
  | .enableGate _ _ | .enableLookup _ _ _ => true
  | _ => false

/-- Every enable of `L` lies in a whole activation block `II2.activation s r` contained in `L`. -/
def Blocks (L : List (RegionOperation F)) : Prop :=
  ∀ op ∈ L, acts op = true → ∃ s r, op ∈ II2.activation s r ∧ II2.activation s r ⊆ L

theorem blocks_nil : Blocks [] := fun _ h => (List.not_mem_nil h).elim

theorem blocks_append {A C : List (RegionOperation F)} (hA : Blocks A) (hC : Blocks C) :
    Blocks (A ++ C) := by
  intro op hop hacts
  rcases List.mem_append.mp hop with h | h
  · obtain ⟨s, r, hm, hs⟩ := hA op h hacts
    exact ⟨s, r, hm, fun x hx => List.mem_append_left _ (hs hx)⟩
  · obtain ⟨s, r, hm, hs⟩ := hC op h hacts
    exact ⟨s, r, hm, fun x hx => List.mem_append_right _ (hs hx)⟩

theorem blocks_cons {op : RegionOperation F} {L : List (RegionOperation F)}
    (hop : acts op = false) (hL : Blocks L) : Blocks (op :: L) := by
  intro x hx hacts
  rcases List.mem_cons.mp hx with rfl | h
  · rw [hop] at hacts; cases hacts
  · obtain ⟨s, r, hm, hs⟩ := hL x h hacts
    exact ⟨s, r, hm, fun y hy => List.mem_cons_of_mem _ (hs hy)⟩

theorem blocks_act (s r : Nat) : Blocks (II2.activation s r) :=
  fun _ hop _ => ⟨s, r, hop, fun _ h => h⟩

theorem blocks_ite {c : Prop} [Decidable c] {a b : List (RegionOperation F)}
    (ha : Blocks a) (hb : Blocks b) : Blocks (if c then a else b) := by
  split <;> assumption

theorem blocks_flatMap {α : Type} {xs : List α} {f : α → List (RegionOperation F)}
    (h : ∀ x, Blocks (f x)) : Blocks (xs.flatMap f) := by
  induction xs with
  | nil => exact blocks_nil
  | cons x rest ih =>
    rw [List.flatMap_cons]
    exact blocks_append (h x) ih

/-- Splits a unit into its literal operations and the blocks and units it is built from. -/
syntax "ii2_compiled_blocks" ("[" term,* "]")? : tactic
macro_rules
  | `(tactic| ii2_compiled_blocks) => `(tactic| ii2_compiled_blocks [])
  | `(tactic| ii2_compiled_blocks [$units,*]) => `(tactic| repeat (first
      | with_reducible apply blocks_act
      $[| with_reducible apply $units:term]*
      | with_reducible apply blocks_append
      | with_reducible apply blocks_nil
      | with_reducible apply blocks_ite
      | ((with_reducible apply blocks_cons); rfl)))

theorem blocks_copy (self : Nat) (src : II2.Cell) (col : Column .advice) (row : Nat) :
    Blocks (II2.copyOps self src col row) := by
  unfold II2.copyOps; ii2_compiled_blocks

theorem blocks_row (self row : Nat) (tg m1 m2 : Int) (kf : F) (v0 v1 : II2.U) :
    Blocks (II2.rowOps self row tg m1 m2 kf v0 v1) := by
  unfold II2.rowOps; ii2_compiled_blocks

theorem blocks_zero (self : Nat) : Blocks (II2.zeroUnitOps self) := by
  unfold II2.zeroUnitOps; ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_bytesIn (self r : Nat) (b0 b1 b2 b3 : II2.Cell) :
    Blocks (II2.bytesInOps self r b0 b1 b2 b3) := by
  unfold II2.bytesInOps; ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_bytesOut (self r : Nat) (src : II2.Cell) (ivVal : Nat) :
    Blocks (II2.bytesOutOps self r src ivVal) := by
  unfold II2.bytesOutOps; dsimp only; ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_bytesOut4 (self r : Nat) (addCell srcCell : II2.Cell) (ivVal : Nat) :
    Blocks (II2.bytesOut4Ops self r addCell srcCell ivVal) := by
  unfold II2.bytesOut4Ops; dsimp only; ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_xor (self r : Nat) (accIn : Option II2.Cell) (add1 sIn : II2.Cell) (kf : Nat)
    (beforeW : Bool) : Blocks (II2.xorNormOps self r accIn add1 sIn kf beforeW) := by
  unfold II2.xorNormOps
  cases accIn <;> cases beforeW <;> dsimp only <;> ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_maj (self r : Nat) (s1 s2 : II2.Cell) (kfExtra : Nat) (neg1 : Bool) :
    Blocks (II2.majNormOps self r s1 s2 kfExtra neg1) := by
  unfold II2.majNormOps; dsimp only; ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_e (self r : Nat) (zIn : Option II2.Cell) (xIn : II2.Cell) (kf : Nat) :
    Blocks (II2.eUnitOps self r zIn xIn kf) := by
  unfold II2.eUnitOps
  cases zIn <;> dsimp only <;> ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_a (self r : Nat) (zIn : Option II2.Cell) (kf : Nat) (prevSp : Option II2.Cell) :
    Blocks (II2.aUnitOps self r zIn kf prevSp) := by
  unfold II2.aUnitOps
  cases zIn <;> cases prevSp <;> dsimp only <;> ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_w (self r : Nat) (carryZero : Bool) :
    Blocks (II2.wUnitOps self r carryZero) := by
  unfold II2.wUnitOps
  cases carryZero <;> dsimp only <;> ii2_compiled_blocks [blocks_copy, blocks_row]

theorem blocks_word (first self t : Nat) : Blocks (II2.wordOps first self t) := by
  unfold II2.wordOps; ii2_compiled_blocks [blocks_bytesIn, blocks_w, blocks_xor]

theorem blocks_round (self t : Nat) : Blocks (II2.roundOps self t) := by
  unfold II2.roundOps; dsimp only; ii2_compiled_blocks [blocks_xor, blocks_maj, blocks_a, blocks_e]

theorem blocks_digest (self i : Nat) : Blocks (II2.digestOps self i) := by
  unfold II2.digestOps
  match i with
  | 0 | 1 | 2 | 3 | 5 | 6 | _ + 7 => exact blocks_bytesOut _ _ _ _
  | 4 => exact blocks_bytesOut4 _ _ _ _ _

theorem blocks_main : Blocks B := by
  unfold B II2.mainOps II2.prefixOps
  apply blocks_append
  · apply blocks_append
    · ii2_compiled_blocks [blocks_zero, blocks_bytesIn, blocks_e, blocks_a]
    · exact blocks_flatMap fun j => blocks_append (blocks_word _ _ _) (blocks_round _ _)
  · exact blocks_flatMap fun i => blocks_digest _ i


/-! ## What the enables of the main region give -/

theorem mem_activation {op : RegionOperation F} {s r : Nat} (h : op ∈ II2.activation s r) :
    (∃ g ∈ II2.cleanGates, g.selector.index = s ∧ op = .enableGate g r) ∨
      (∃ l ∈ II2.cleanLookups, l.masterSelector.index = s ∧
        op = .enableLookup l [⟨s, false⟩] r) := by
  unfold II2.activation at h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h
    obtain ⟨hg, hs⟩ := List.mem_filter.mp hg
    exact Or.inl ⟨g, hg, by simpa using hs, rfl⟩
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    obtain ⟨hl, hs⟩ := List.mem_filter.mp hl
    exact Or.inr ⟨l, hl, by simpa using hs, rfl⟩

theorem gate_mem_activation {g : Gate F} (hg : g ∈ II2.cleanGates) (r : Nat) :
    RegionOperation.enableGate g r ∈ II2.activation g.selector.index r := by
  unfold II2.activation
  exact List.mem_append_left _ (List.mem_map.mpr ⟨g, List.mem_filter.mpr ⟨hg, by simp⟩, rfl⟩)

theorem lookup_mem_activation {l : LookupArgument F} (hl : l ∈ II2.cleanLookups) (r : Nat) :
    RegionOperation.enableLookup l [⟨l.masterSelector.index, false⟩] r ∈
      II2.activation l.masterSelector.index r := by
  unfold II2.activation
  exact List.mem_append_right _ (List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp⟩, rfl⟩)

theorem main_gate {g : Gate F} {row : Nat} (h : .enableGate g row ∈ B) :
    g ∈ II2.cleanGates ∧ II2.activation g.selector.index row ⊆ B := by
  obtain ⟨s, r, hm, hsub⟩ := blocks_main _ h rfl
  rcases mem_activation hm with ⟨g', hg', hs, he⟩ | ⟨l, -, -, he⟩
  · cases he
    subst hs
    exact ⟨hg', hsub⟩
  · cases he

theorem main_lookup {l : LookupArgument F} {en : List Selector} {row : Nat}
    (h : .enableLookup l en row ∈ B) :
    l ∈ II2.cleanLookups ∧ en = [⟨l.masterSelector.index, false⟩] ∧
      II2.activation l.masterSelector.index row ⊆ B := by
  obtain ⟨s, r, hm, hsub⟩ := blocks_main _ h rfl
  rcases mem_activation hm with ⟨g, -, -, he⟩ | ⟨l', hl', hs, he⟩
  · cases he
  · cases he
    subst hs
    exact ⟨hl', rfl, hsub⟩

theorem gate_selector {g : Gate F} (h : g ∈ II2.cleanGates) : g.selector.index < 2 := by
  simpa using List.all_eq_true.mp gateSelectors g h

theorem lookup_selector {l : LookupArgument F} (h : l ∈ II2.cleanLookups) :
    l.masterSelector.index < 2 := by
  simpa using List.all_eq_true.mp lookupSelectors l h

/-- An enable of the main region at `(s, row)`: an allocated selector, a row of the region, and
the whole block of `s` at `row`. -/
theorem main_activates {op : RegionOperation F} {s row : Nat} (h : op ∈ B)
    (hact : op.ActivatesSelectorAt s row) : s < 2 ∧ row < 2015 ∧ II2.activation s row ⊆ B := by
  have hok := opOK_of_mem h
  cases op with
  | enableGate g r =>
    obtain ⟨hs, hr⟩ := hact
    subst hs hr
    obtain ⟨hg, hsub⟩ := main_gate h
    exact ⟨gate_selector hg, by simpa [opOK] using hok, hsub⟩
  | enableLookup l en r =>
    obtain ⟨⟨c, hc, hcs⟩, hr⟩ := hact
    subst hr
    obtain ⟨hl, hen, hsub⟩ := main_lookup h
    subst hen
    rw [List.mem_singleton] at hc
    subst hc
    subst hcs
    exact ⟨lookup_selector hl, by simpa [opOK] using hok, hsub⟩
  | _ => simp [RegionOperation.ActivatesSelectorAt] at hact

theorem activationClosed :
    OperationsLawful.ActivationClosed II2.cleanGates II2.cleanLookups B := by
  unfold OperationsLawful.ActivationClosed OperationsLawful.localActivations
  rw [List.forall_iff_forall_mem]
  rintro ⟨s, row⟩ hact
  obtain ⟨idx, body, op, localRow, hreg, hop, hacts, hrow⟩ :=
    (mem_activations_iff _ _ s row).mp hact
  rw [List.mem_singleton, Prod.mk.injEq] at hreg
  obtain ⟨rfl, rfl⟩ := hreg
  have hrow' : row = localRow := by simpa using hrow
  subst hrow'
  obtain ⟨-, -, hsub⟩ := main_activates hop hacts
  refine ⟨?_, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro g hg _ hgs
    dsimp only at hgs ⊢
    exact hsub (by rw [← hgs]; exact gate_mem_activation hg row)
  · rw [List.forall_iff_forall_mem]
    intro l hl hls
    dsimp only at hls ⊢
    exact ⟨_, hsub (by rw [← hls]; exact lookup_mem_activation hl row)⟩

/-! ## Copy endpoints and the published copies -/

theorem cellOK_spec {c : Halo2.Cell} (h : cellOK c = true) :
    c.column ∈ ([⟨.advice, 1⟩, ⟨.advice, 6⟩, ⟨.instance, 1⟩] : List AnyColumn) ∧
      c.regionIndex < 25 ∧ c.regionIndex + c.rowOffset < 2040 := by
  obtain ⟨region, offset, ⟨kind, index⟩⟩ := c
  simp only [cellOK, colOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hk, hi⟩, hr⟩ := h
  have key : ∀ r o : ℕ, (r = 24 ∧ o < 2015 ∨ r < 24 ∧ o = 0) → r < 25 ∧ r + o < 2040 := by
    intro r o h
    omega
  subst hk
  refine ⟨?_, key region offset hr⟩
  rcases hi with rfl | rfl <;> simp

def outOK : Operation F → Bool
  | .constrainInstance cell col row => cellOK cell && col.index == 1 && row < 32
  | _ => false

set_option maxRecDepth 1000000 in
theorem outCopies_ok : outCopies.all outOK = true := by decide +kernel

theorem place_range {i : Nat} (h : i < 25) : Halo2.Layout.place (List.range 25) i = i := by
  unfold Halo2.Layout.place
  rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_range]

theorem endpoint_cell {c : Halo2.Cell} (h : cellOK c = true) :
    CopyLawful.EndpointValid (CertifiedCircuit.permutationColumns II2.configured)
      (List.range 25) 2040 (.cell c) := by
  obtain ⟨hcol, hreg, hrow⟩ := cellOK_spec h
  refine ⟨by rw [permAny]; exact hcol, by simpa using hreg, ?_⟩
  rw [place_range hreg]
  exact hrow

/-! ## 6. Every-row meaning: none beyond `Constraints` -/

set_option maxRecDepth 1000000 in
theorem tableColumns_eq :
    OperationsLawful.tableColumns (Rust.operations rust) = [4, 5, 6] := by decide +kernel

theorem lookupsStated : II2.configured.lookups.toList.all (·.stated (Rust.operations rust)) = true := by
  simp only [BatchedLookup.stated, tableColumns_eq]
  decide +kernel

theorem rowsHold_rust : Rust.RowsHold rust := fun _ _ _ _ _ _ =>
  ⟨CertifiedCircuit.RowGatesHold.of_owned gatesOwned _ _ _,
    CertifiedCircuit.RowLookupsHold.of_stated lookupsStated _ _⟩

/-- 6. The configuration has no `rows` gate and its lookup is stated. -/
theorem rowsHold : Rust.RowsHold candidateII2.compiled := by
  rw [compiled_eq]
  exact rowsHold_rust


/-! ## 7. Admission -/

theorem starts_simple :
    Layout.Planner.simple.starts none (Rust.operations rust) = List.range 25 := starts_eq

theorem instructionValid {op : RegionOperation F} (h : op ∈ B) :
    OperationsLawful.InstructionValid ⟨7, 7, 2, 2⟩ 24 2040 op := by
  have hok := opOK_of_mem h
  cases op with
  | assignAdvice c row p =>
    simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1
  | assignFixed c row v =>
    simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨by show c.index < 7; omega, by omega⟩
  | enableGate g row =>
    obtain ⟨hs, hr, -⟩ := main_activates h ⟨rfl, rfl⟩
    exact ⟨hs, by omega⟩
  | enableLookup l en row =>
    obtain ⟨hl, hen, -⟩ := main_lookup h
    have hr : row < 2015 := by simpa [opOK] using hok
    exact ⟨hen, lookup_selector hl, by omega⟩
  | constrainEqual | constrainConstant | constrainInstance => trivial

theorem tablesValid :
    (Rust.operations rust).Forall (OperationsLawful.TableValid ⟨7, 7, 2, 2⟩ 2040) := by
  rw [ops_eq, List.forall_append, List.forall_cons, List.forall_append]
  refine ⟨?_, trivial, ?_, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨p, rfl⟩ := mem_byteOps hop
    trivial
  · rw [List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨j, -, rfl⟩ := mem_outCopies hop
    trivial
  · rw [loadOps_eq]
    simp only [List.forall_cons, OperationsLawful.TableValid, List.length_map, tableRows_length]
    exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, trivial⟩

def operationsLawful : OperationsLawful.Lawful (Rust.operations rust) II2.cleanGates
    II2.cleanLookups ⟨7, 7, 2, 2⟩ (Layout.Planner.simple.starts none (Rust.operations rust)) 2040 where
  regions := by
    rw [List.forall_iff_forall_mem, starts_simple]
    rintro ⟨idx, body⟩ hmem
    rcases mem_regions hmem with ⟨hidx, p, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨by simp; omega, ?_, trivial⟩
      simp only [List.forall_cons, OperationsLawful.InstructionValid]
      exact ⟨by decide, trivial⟩
    · refine ⟨by simp, ?_, activationClosed⟩
      rw [List.forall_iff_forall_mem]
      intro op hop
      exact instructionValid hop
  tables := tablesValid
  tablesDistinct := by rw [tableColumns_eq]; decide
  instanceCopies := by
    rw [List.forall_iff_forall_mem]
    rintro ⟨idx, body⟩ hmem
    rcases mem_regions hmem with ⟨-, p, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · dsimp only
      unfold OperationsLawful.instanceCopiesLocal
      rw [List.all_eq_true]
      intro op hop
      have hok := opOK_of_mem hop
      cases op
      all_goals first | rfl | simp [opOK] at hok

theorem registered : (Rust.operations rust).KeygenRegistered II2.cleanGates II2.cleanLookups
    (CertifiedCircuit.fixedColumns II2.configured)
    ((CertifiedCircuit.permutationColumns II2.configured).map Halo2.Layout.ColRef.toAny) := by
  rw [permAny, fixedCols, ops_eq]
  unfold Operations.KeygenRegistered
  rw [List.forall_append, List.forall_cons, List.forall_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.forall_iff_forall_mem]
    intro op hop
    obtain ⟨p, rfl⟩ := mem_byteOps hop
    trivial
  · show B.Forall _
    rw [List.forall_iff_forall_mem]
    intro op hop
    have hok := opOK_of_mem hop
    cases op with
    | assignAdvice => trivial
    | assignFixed c row v =>
      simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨i⟩ := c
      show (⟨i⟩ : Column .fixed) ∈ _
      have hi : i < 4 := hok.1
      interval_cases i <;> simp
    | enableGate g row => exact (main_gate hop).1
    | enableLookup l en row => exact (main_lookup hop).1
    | constrainEqual a b =>
      simp only [opOK, Bool.and_eq_true] at hok
      exact ⟨(cellOK_spec hok.1).1, (cellOK_spec hok.2).1⟩
    | constrainConstant | constrainInstance => simp [opOK] at hok
  · rw [List.forall_iff_forall_mem]
    intro op hop
    have hok := List.all_eq_true.mp outCopies_ok op hop
    obtain ⟨j, -, rfl⟩ := mem_outCopies hop
    simp only [outOK, Bool.and_eq_true] at hok
    exact ⟨(cellOK_spec hok.1.1).1, by simp [Column.toAny]⟩
  · rw [loadOps_eq]
    simp [Operation.KeygenRegistered]

private theorem laidOut_append (left right : Operations F) (n : Nat) :
    CopyLawful.laidOut n (left ++ right) =
      (CopyLawful.laidOut n left && CopyLawful.laidOut (n + left.regionCount) right) := by
  induction left generalizing n with
  | nil => simp [CopyLawful.laidOut, Operations.regionCount]
  | cons op rest ih =>
    cases op with
    | region name body =>
      simp only [List.cons_append, CopyLawful.laidOut, Operations.regionCount, ih, Bool.and_assoc]
      rw [show n + 1 + Operations.regionCount rest = n + (1 + Operations.regionCount rest) by omega]
    | constrainInstance cell column row =>
      simp only [List.cons_append, CopyLawful.laidOut, Operations.regionCount, ih, Bool.and_assoc]
    | loadTable table values =>
      simp only [List.cons_append, CopyLawful.laidOut, Operations.regionCount, ih]

set_option maxRecDepth 1000000 in
theorem laidOut_ok : CopyLawful.laidOut 0 (Rust.operations rust) = true := by
  rw [ops_eq, laidOut_append]
  have h1 : CopyLawful.laidOut 0 byteOps = true := by decide +kernel
  have h2 : Operations.regionCount byteOps = 24 := by decide +kernel
  have h3 : CopyLawful.laidOut 25 (outCopies ++ loadOps) = true := by decide +kernel
  have h4 : B.all (CopyLawful.regionLaidOut 24) = true := by
    rw [List.all_eq_true]
    intro op hop
    have hok := opOK_of_mem hop
    cases op with
    | constrainEqual a b =>
      simp only [opOK, Bool.and_eq_true] at hok
      have ha := (cellOK_spec hok.1).2.1
      have hb := (cellOK_spec hok.2).2.1
      simp only [CopyLawful.regionLaidOut, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨Nat.le_of_lt_succ ha, Nat.le_of_lt_succ hb⟩
    | constrainConstant | constrainInstance => simp [opOK] at hok
    | _ => rfl
  rw [h1, h2]
  show (true && (B.all (CopyLawful.regionLaidOut (0 + 24)) &&
    CopyLawful.laidOut (0 + 24 + 1) (outCopies ++ loadOps))) = true
  rw [h4, h3]
  rfl

theorem noConstants : CopyLawful.NoDeferredConstants (Rust.operations rust) := by
  intro name body hmem cell value hc
  rw [ops_eq] at hmem
  rcases List.mem_append.mp hmem with h | h
  · obtain ⟨p, hp⟩ := mem_byteOps h
    cases hp
    simp at hc
  · rcases List.mem_cons.mp h with h | h
    · cases h
      have := opOK_of_mem hc
      simp [opOK] at this
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨j, -, hj⟩ := mem_outCopies h
        cases hj
      · rw [loadOps_eq] at h
        simp at h

theorem endpoints : CopyLawful.EndpointsValid (Rust.operations rust)
    (CertifiedCircuit.permutationColumns II2.configured)
    (Layout.Planner.simple.starts none (Rust.operations rust)) 2040 := by
  rw [starts_simple]
  unfold CopyLawful.EndpointsValid
  rw [List.forall_iff_forall_mem]
  intro copy hcopy
  rw [ops_eq] at hcopy
  unfold operationDeclaredCopies at hcopy
  obtain ⟨op, hop, hc⟩ := List.mem_flatMap.mp hcopy
  rcases List.mem_append.mp hop with h | h
  · obtain ⟨p, rfl⟩ := mem_byteOps h
    simp [regionDeclaredCopies, regionOperationDeclaredCopy?] at hc
  · rcases List.mem_cons.mp h with rfl | h
    · obtain ⟨op', hop', hsome⟩ := List.mem_filterMap.mp hc
      have hok := opOK_of_mem hop'
      cases op' with
      | constrainEqual a b =>
        simp only [regionOperationDeclaredCopy?, Option.some.injEq] at hsome
        subst hsome
        simp only [opOK, Bool.and_eq_true] at hok
        exact And.intro (endpoint_cell hok.1) (endpoint_cell hok.2)
      | _ => first | (simp [opOK] at hok; done) | simp [regionOperationDeclaredCopy?] at hsome
    · rcases List.mem_append.mp h with h | h
      · have hok := List.all_eq_true.mp outCopies_ok op h
        obtain ⟨j, hj, rfl⟩ := mem_outCopies h
        simp only [List.mem_singleton] at hc
        subst hc
        simp only [outOK, Bool.and_eq_true] at hok
        refine And.intro (endpoint_cell hok.1.1) ⟨by rw [permAny]; simp [Column.toAny], ?_⟩
        show j < 2040
        omega
      · rw [loadOps_eq] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl <;> simp at hc

def copiesLawful : CopyLawful.Lawful (Rust.operations rust) II2.cleanGates II2.cleanLookups
    (CertifiedCircuit.fixedColumns II2.configured) (CertifiedCircuit.permutationColumns II2.configured)
    (Layout.Planner.simple.starts none (Rust.operations rust)) 2040 none .simple where
  registered := registered
  laidOut := laidOut_ok
  constants := noConstants
  endpoints := endpoints


theorem layoutFixed : (CertifiedCircuit.layoutConfig II2.configured 11).numFixed = 7 :=
  congrArg ConfigureCounts.numFixedColumns counts

theorem layoutSelectors : (CertifiedCircuit.layoutConfig II2.configured 11).numSelectors = 2 :=
  congrArg ConfigureCounts.numSelectors counts

theorem layoutConstant : (CertifiedCircuit.layoutConfig II2.configured 11).constant = none :=
  constantColumn

theorem table_bounds (ops : Operations F) (counts : ConfigureCounts) (usable : Nat)
    (tables : ops.Forall (OperationsLawful.TableValid counts usable))
    (write : Halo2.Layout.FixedAssignment Nat)
    (member : write ∈ Halo2.Layout.tableFixed scalarNat usable ops) :
    write.1 < counts.numFixedColumns ∧ write.2.1 < usable := by
  induction ops with
  | nil => simp [Halo2.Layout.tableFixed] at member
  | cons op rest ih =>
    rw [List.forall_cons] at tables
    obtain ⟨head, tail⟩ := tables
    cases op with
    | region name body | constrainInstance cell column row => exact ih tail member
    | loadTable table values =>
      change table.inner.index < counts.numFixedColumns ∧ values.length < usable at head
      simp only [Halo2.Layout.tableFixed, List.mem_append] at member
      rcases member with (block | fill) | later
      · obtain ⟨row, bound, rfl⟩ := List.mem_map.mp block
        have hr := List.mem_range.mp bound
        exact ⟨head.1, by dsimp; omega⟩
      · by_cases empty : values.isEmpty = true
        · simp [empty] at fill
        rw [ite_eq_right empty] at fill
        obtain ⟨row, bound, rfl⟩ := List.mem_map.mp fill
        have hr := List.mem_range.mp bound
        exact ⟨head.1, by dsimp; omega⟩
      · exact ih tail later

theorem fixedBounds (write : LayoutLawful.Write)
    (member : write ∈ Layout.sourceFixedWrites (Rust.operations rust)
      (CertifiedCircuit.layoutConfig II2.configured 11) .simple) :
    write.1 < (CertifiedCircuit.layoutConfig II2.configured 11).numFixed ∧
      write.2.1 < (CertifiedCircuit.layoutConfig II2.configured 11).usableRows := by
  have hmem := Layout.mem_sourceFixedWrites_none layoutConstant member
  rw [layoutUsable] at hmem ⊢
  rw [layoutFixed]
  rcases List.mem_append.mp hmem with h | h
  · exact table_bounds _ ⟨7, 7, 2, 2⟩ 2040 tablesValid write h
  · obtain ⟨⟨idx, body⟩, hreg, hw⟩ := List.mem_flatMap.mp h
    obtain ⟨op, hop, hsome⟩ := List.mem_filterMap.mp hw
    rcases mem_regions hreg with ⟨-, p, rfl⟩ | ⟨rfl, rfl⟩
    · rw [List.mem_singleton] at hop
      subst hop
      simp at hsome
    · cases op with
      | assignFixed c row v =>
        simp only [Option.some.injEq] at hsome
        subst hsome
        have hok := opOK_of_mem hop
        simp only [opOK, Bool.and_eq_true, decide_eq_true_eq] at hok
        have hplace : Halo2.Layout.place (Layout.simpleStarts (Rust.operations rust)) 24 = 24 := by
          rw [Layout.simpleStarts, starts_eq]
          exact place_range (by decide)
        dsimp only
        rw [hplace]
        omega
      | _ => simp at hsome

theorem activationBounds (entry : Nat × Nat)
    (member : entry ∈ Layout.sourceActivations (Rust.operations rust)
      (CertifiedCircuit.layoutConfig II2.configured 11).constant .simple) :
    entry.1 < (CertifiedCircuit.layoutConfig II2.configured 11).numSelectors ∧
      entry.2 < (CertifiedCircuit.layoutConfig II2.configured 11).usableRows := by
  rw [layoutUsable, layoutSelectors]
  obtain ⟨s, row⟩ := entry
  have member' : (s, row) ∈ Halo2.activations (List.range 25)
      (indexedRegions (Rust.operations rust) 0).1 := by
    rw [← starts_simple, ← layoutConstant]
    exact member
  obtain ⟨idx, body, op, localRow, hreg, hop, hacts, hrow⟩ :=
    (mem_activations_iff _ _ s row).mp member'
  rcases mem_regions hreg with ⟨-, p, rfl⟩ | ⟨rfl, rfl⟩
  · rw [List.mem_singleton] at hop
    subst hop
    simp [RegionOperation.ActivatesSelectorAt] at hacts
  · obtain ⟨hs, hr, -⟩ := main_activates hop hacts
    have h24 : (List.range 25).getD 24 0 = 24 := rfl
    rw [h24] at hrow
    exact ⟨hs, by dsimp only; omega⟩

def layoutCert : Layout.CertifiedLayout (Rust.operations rust)
    (CertifiedCircuit.permutationColumns II2.configured)
    (CertifiedCircuit.layoutConfig II2.configured 11) .simple where
  fixedCertificate :=
    { sourceLawful := { bounds := fixedBounds }
      usable_le_rows := by rw [layoutUsable]; decide
      activationBounds := activationBounds }

/-- Rust's admission certificate of the published circuit. -/
def certificate : CertifiedCircuit.Certificate II2.configured (Rust.operations rust) 11 .simple where
  configuration := configuration
  rows := by rw [blinding]; decide
  layout := layoutCert
  copies := by
    change CopyLawful.Lawful _ checked.toCleanDelta.gates checked.toCleanDelta.lookups _ _
      (Layout.Planner.simple.starts II2.configured.constantColumn (Rust.operations rust))
      (CertifiedCircuit.layoutConfig II2.configured 11).usableRows II2.configured.constantColumn .simple
    rw [gates_eq, lookups_eq, layoutUsable, constantColumn]
    exact copiesLawful
  operations := by
    change OperationsLawful.Lawful _ checked.toCleanDelta.gates checked.toCleanDelta.lookups
      II2.configured.counts
      (Layout.Planner.simple.starts II2.configured.constantColumn (Rust.operations rust))
      (CertifiedCircuit.layoutConfig II2.configured 11).usableRows
    rw [gates_eq, lookups_eq, layoutUsable, constantColumn, counts]
    exact operationsLawful

set_option maxRecDepth 1000000 in
theorem admitted_rust : Admitted rust where
  supportedDomain := by decide +kernel
  publicColumns := by decide +kernel
  digestRows := by rw [usable]; decide
  lookupCounts := by rw [usable]; decide +kernel
  admission := ⟨certificate⟩
  v1Stated := by intro h; cases h
  constantsApart := by
    intro column hcolumn
    rw [show rust.source = II2.configured from rfl, noConstantColumns] at hcolumn
    cases hcolumn
  points := by decide +kernel
  fits := by rw [usedRows_eq, usable]; decide

/-- 7. Rust admits the compiled candidate. -/
theorem admitted : Admitted candidateII2.compiled := by
  rw [compiled_eq]
  exact admitted_rust

end II2.Compiled
