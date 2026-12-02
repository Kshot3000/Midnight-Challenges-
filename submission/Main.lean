import Solution.MidnightSHA256Pareto.Compiled
import Solution.MidnightSHA256Pareto.Elaborated
import Solution.MidnightSHA256Pareto.Structure
import Solution.MidnightSHA256Pareto.MainSound
import Solution.MidnightSHA256Pareto.MainComplete

/-! SHA-256 of a private 24-byte message on a 2^11 domain.

This circuit builds on Gregor Mitscha-Baude's public verified submission
a048b19b-2b0b-4d3e-9905-1afd3f3c69c8. The changes eliminate shared cubics from
the sigma equations and collect common coefficients in the normalization filters.

- 7 advice columns read only at rotations 0 and +1 (30 query evaluations, 24 opened polynomials)
- 12 fixed columns total (4 regular mode/constant columns, 3 table columns, 2 selectors, 3 perm cols)
- 1 tagged batched spread lookup argument (quadratic tag map, 1 helper, 2 input tuples, 9 tuple cells)
- 2 merged gates (`gateR2` degree-5 on `qR2`, `gateLin` degree-5 on `qL`, 171 expression multiplications)
- 2039 used rows out of 2040 usable rows (`k = 11`, Simple planner). -/
namespace Solution.MidnightSHA256Pareto

open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto.Interface

@[reducible] def claimed : RowResources.Vector :=
  { domainRows := 2048, adviceColumns := 7, fixedColumns := 12, quotientChunks := 4,
    lookupArguments := 1, lookupHelpers := 1, lookupTupleCells := 9, permutationProducts := 1,
    additiveArguments := 0, expressionOps := 994, queryEvaluations := 30,
    expressionMultiplications := 171, lookupInputTuples := 2, permutationColumns := 3,
    openedPolynomials := 24, instanceQueries := 1, blindingFactors := 7, usedRows := 2039 }

def Config : Type := ConfigureCounts
def configure : Unit → Configure F Config := II2.configureWithCounts
def synthesize : Config → Var Input F → Circuit F (Var Output F) := II2.synthesizeFrom
noncomputable instance elaborated :
    ElaboratedCircuit F Unit Config Input Output configure synthesize :=
  II2.Elab.elaborated
def k : Nat := 11
def planner : Rust.Planner := .simple

abbrev candidate : Configured.Candidate :=
  { Config := Config, configure := configure, synthesize := synthesize, k := k, planner := planner }

theorem usableRows_eq : Rust.usableRows candidate.compiled = 2040 := by
  show Rust.usableRows candidateII2.compiled = 2040
  rw [II2.Compiled.compiled_eq]; exact II2.Compiled.usable

theorem soundness : FormalCircuit.Soundness (elaborated := elaborated) configure synthesize
    candidate.config extract (EnvAssumptions (Rust.usableRows candidate.compiled))
    Assumptions Spec :=
  II2.Structure.soundness_of_main (Rust.usableRows candidate.compiled) II2.Elab.elaborated
    (fun first env _ constraints loaded => II2.MainSound.main_sound first env constraints loaded)

theorem completeness : FormalCircuit.Completeness (elaborated := elaborated) configure synthesize
    candidate.config extract (EnvAssumptions (Rust.usableRows candidate.compiled))
    Assumptions ProverAssumptions ProverSpec :=
  II2.Structure.completeness_of_main (Rust.usableRows candidate.compiled) II2.Elab.elaborated
    (fun first env bytes witnesses tables rows hint =>
      have loaded := II2.Lookup.tablesLoaded_of_witnesses tables
      have core := II2.MainComplete.main_complete first env bytes witnesses
        (rows.trans usableRows_eq) hint loaded
      ⟨core.1, loaded, core.2⟩)

theorem mainCost : RowResources.measure candidate.compiled = claimed := II2.Compiled.mainCost
theorem admitted : Admitted candidate.compiled := II2.Compiled.admitted
theorem rowsHold : Rust.RowsHold candidate.compiled := II2.Compiled.rowsHold
theorem exportable : Rust.Exportable candidate.compiled := II2.Compiled.exportable

theorem checked : Configured.Checked candidate elaborated claimed :=
  { soundness, completeness, mainCost, admitted, rowsHold, exportable }

end Solution.MidnightSHA256Pareto
