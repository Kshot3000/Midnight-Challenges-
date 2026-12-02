import Solution.MidnightSHA256Pareto.Synth
import Challenge.MidnightSHA256Pareto.Configured

/-! The II2-9fix-3D candidate under internal names used by the proof modules;
`Main.lean` restates it under the challenge template's exact names. -/
namespace Solution.MidnightSHA256Pareto
open Halo2 Midnight Challenge.MidnightSHA256Pareto
open Challenge.Instances.MidnightSHA256Pareto.Interface

@[reducible] def claimedII2 : RowResources.Vector :=
  { domainRows := 2048, adviceColumns := 7, fixedColumns := 12, quotientChunks := 4,
    lookupArguments := 1, lookupHelpers := 1, lookupTupleCells := 9, permutationProducts := 1,
    additiveArguments := 0, expressionOps := 994, queryEvaluations := 30,
    expressionMultiplications := 171, lookupInputTuples := 2, permutationColumns := 3,
    openedPolynomials := 24, instanceQueries := 1, blindingFactors := 7, usedRows := 2039 }

def ConfigII2 : Type := ConfigureCounts
def configureII2 : Unit → Configure F ConfigII2 := II2.configureWithCounts
def synthesizeII2 : ConfigII2 → Var Input F → Circuit F (Var Output F) := II2.synthesizeFrom
def kII2 : Nat := 11
def plannerII2 : Rust.Planner := .simple

abbrev candidateII2 : Configured.Candidate :=
  { Config := ConfigII2, configure := configureII2, synthesize := synthesizeII2,
    k := kII2, planner := plannerII2 }

end Solution.MidnightSHA256Pareto
