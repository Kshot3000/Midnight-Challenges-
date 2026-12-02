import Midnight.Frontend.Configure
import Challenge.MidnightSHA256Pareto.WorkResources
import Lean.Data.Json

/-! Configuration experiments for the zkGolf Midnight SHA-256 challenge.

The reference configuration follows the shared two-lane hybrid from mmahut’s public
submission `2383e067-e65f-4a16-a9fd-04f81a66c474`, credited there to rot256 and
subsequent contributors. The other configurations measure proposed resource changes.
These definitions configure gates and lookups only. They do not synthesize SHA-256.
-/

namespace Round2ConfigProbe
open Midnight Midnight.Frontend
open Halo2 (Expression)
open Challenge.MidnightSHA256Pareto
open Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def leader : Configure Unit := do
  let a0C ← adviceColumn
  let xC ← adviceColumn
  let s0C ← adviceColumn
  let a1C ← adviceColumn
  let s1C ← adviceColumn
  let wC ← fixedColumn
  let cC ← fixedColumn
  let bC ← fixedColumn
  let dC ← fixedColumn
  let _i0 ← instanceColumn
  let i1 ← instanceColumn
  enableEquality xC
  enableEquality i1
  let q ← complexSelector
  let tT ← lookupTableColumn
  let tP ← lookupTableColumn
  let tS ← lookupTableColumn
  batchedLookup "hybB lookup" (some q) do
    let w ← fixed wC
    let c ← fixed cC
    let b ← fixed bC
    let d ← fixed dC
    let x ← advice xC 0
    let xn ← advice xC 1
    let a0 ← advice a0C 0
    let a0n ← advice a0C 1
    let s0 ← advice s0C 0
    let s0n ← advice s0C 1
    let a1 ← advice a1C 0
    let a1n ← advice a1C 1
    let s1 ← advice s1C 0
    let s1n ← advice s1C 1
    return #[(#[w, w], tT),
      (#[a0 + Expression.const (-1 : F) * s0 + w * (a0n + s0n) + b * x,
         a1 + Expression.const (-1 : F) * s1 + w * (a1n + s1n) + b * xn], tP),
      (#[s0 + c * s0n + d * x, s1 + c * s1n + d * xn], tS)]
  gate "hybB root" q do
    let c ← fixed cC
    let d ← fixed dC
    let a0n ← advice a0C 1
    let s0n ← advice s0C 1
    let a1n ← advice a1C 1
    let s1n ← advice s1C 1
    return #[("paired A'", (c + Expression.const ((2 : F) ^ 25)) * d * (a0n * (a0n + a1n) + a1n * (a1n + a1n))),
      ("lane0 S'", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s0n),
      ("lane1 S'", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s1n)]


def singlePortRotation : Configure Unit := do
  let a0C ← adviceColumn
  let xC ← adviceColumn
  let s0C ← adviceColumn
  let a1C ← adviceColumn
  let s1C ← adviceColumn
  let wC ← fixedColumn
  let cC ← fixedColumn
  let bC ← fixedColumn
  let dC ← fixedColumn
  let _i0 ← instanceColumn
  let i1 ← instanceColumn
  enableEquality xC
  enableEquality i1
  let q ← complexSelector
  let tT ← lookupTableColumn
  let tP ← lookupTableColumn
  let tS ← lookupTableColumn
  batchedLookup "hybB lookup" (some q) do
    let w ← fixed wC
    let c ← fixed cC
    let b ← fixed bC
    let d ← fixed dC
    let x ← advice xC 0
    let a0 ← advice a0C 0
    let a0n ← advice a0C 1
    let s0 ← advice s0C 0
    let s0n ← advice s0C 1
    let a1 ← advice a1C 0
    let a1n ← advice a1C 1
    let s1 ← advice s1C 0
    let s1n ← advice s1C 1
    return #[(#[w, w], tT),
      (#[a0 + Expression.const (-1 : F) * s0 + w * (a0n + s0n) + b * x,
         a1 + Expression.const (-1 : F) * s1 + w * (a1n + s1n) + b * x], tP),
      (#[s0 + c * s0n + d * x, s1 + c * s1n + d * x], tS)]
  gate "hybB root" q do
    let c ← fixed cC
    let d ← fixed dC
    let a0n ← advice a0C 1
    let s0n ← advice s0C 1
    let a1n ← advice a1C 1
    let s1n ← advice s1C 1
    return #[("paired A'", (c + Expression.const ((2 : F) ^ 25)) * d * (a0n * (a0n + a1n) + a1n * (a1n + a1n))),
      ("lane0 S'", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s0n),
      ("lane1 S'", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s1n)]


def inlinePairedS : Configure Unit := do
  let a0C ← adviceColumn
  let xC ← adviceColumn
  let s0C ← adviceColumn
  let a1C ← adviceColumn
  let s1C ← adviceColumn
  let wC ← fixedColumn
  let cC ← fixedColumn
  let bC ← fixedColumn
  let dC ← fixedColumn
  let _i0 ← instanceColumn
  let i1 ← instanceColumn
  enableEquality xC
  enableEquality i1
  let q ← complexSelector
  let tT ← lookupTableColumn
  let tP ← lookupTableColumn
  let tS ← lookupTableColumn
  batchedLookup "hybB lookup" (some q) do
    let w ← fixed wC
    let c ← fixed cC
    let b ← fixed bC
    let d ← fixed dC
    let x ← advice xC 0
    let xn ← advice xC 1
    let a0 ← advice a0C 0
    let a0n ← advice a0C 1
    let s0 ← advice s0C 0
    let s0n ← advice s0C 1
    let a1 ← advice a1C 0
    let a1n ← advice a1C 1
    let s1 ← advice s1C 0
    let s1n ← advice s1C 1
    return #[(#[w, w], tT),
      (#[a0 + Expression.const (-1 : F) * s0 + w * (a0n + s0n) + b * x,
         a1 + Expression.const (-1 : F) * s1 + w * (a1n + s1n) + b * xn], tP),
      (#[s0 + c * s0n + d * x, s1 + c * s1n + d * xn], tS)]
  gate "hybB root" q do
    let c ← fixed cC
    let d ← fixed dC
    let a0n ← advice a0C 1
    let s0n ← advice s0C 1
    let a1n ← advice a1C 1
    let s1n ← advice s1C 1
    return #[("A roots", (c + Expression.const ((2 : F) ^ 25)) * d * (a0n * (a0n + a1n) + a1n * (a1n + a1n))),
      ("S roots", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * (s0n * (s0n + s1n) + s1n * (s1n + s1n)))]


def fixedPairedS : Configure Unit := do
  let a0C ← adviceColumn
  let xC ← adviceColumn
  let s0C ← adviceColumn
  let a1C ← adviceColumn
  let s1C ← adviceColumn
  let wC ← fixedColumn
  let cC ← fixedColumn
  let bC ← fixedColumn
  let dC ← fixedColumn
  let smC ← fixedColumn
  let _i0 ← instanceColumn
  let i1 ← instanceColumn
  enableEquality xC
  enableEquality i1
  let q ← complexSelector
  let tT ← lookupTableColumn
  let tP ← lookupTableColumn
  let tS ← lookupTableColumn
  batchedLookup "hybB lookup" (some q) do
    let w ← fixed wC
    let c ← fixed cC
    let b ← fixed bC
    let d ← fixed dC
    let x ← advice xC 0
    let xn ← advice xC 1
    let a0 ← advice a0C 0
    let a0n ← advice a0C 1
    let s0 ← advice s0C 0
    let s0n ← advice s0C 1
    let a1 ← advice a1C 0
    let a1n ← advice a1C 1
    let s1 ← advice s1C 0
    let s1n ← advice s1C 1
    return #[(#[w, w], tT),
      (#[a0 + Expression.const (-1 : F) * s0 + w * (a0n + s0n) + b * x,
         a1 + Expression.const (-1 : F) * s1 + w * (a1n + s1n) + b * xn], tP),
      (#[s0 + c * s0n + d * x, s1 + c * s1n + d * xn], tS)]
  gate "hybB root" q do
    let c ← fixed cC
    let d ← fixed dC
    let sm ← fixed smC
    let a0n ← advice a0C 1
    let s0n ← advice s0C 1
    let a1n ← advice a1C 1
    let s1n ← advice s1C 1
    return #[("A roots", (c + Expression.const ((2 : F) ^ 25)) * d * (a0n * (a0n + a1n) + a1n * (a1n + a1n))),
      ("S roots", sm * (s0n * (s0n + s1n) + s1n * (s1n + s1n)))]


def fixedPairedAS : Configure Unit := do
  let a0C ← adviceColumn
  let xC ← adviceColumn
  let s0C ← adviceColumn
  let a1C ← adviceColumn
  let s1C ← adviceColumn
  let wC ← fixedColumn
  let cC ← fixedColumn
  let bC ← fixedColumn
  let dC ← fixedColumn
  let amC ← fixedColumn
  let smC ← fixedColumn
  let _i0 ← instanceColumn
  let i1 ← instanceColumn
  enableEquality xC
  enableEquality i1
  let q ← complexSelector
  let tT ← lookupTableColumn
  let tP ← lookupTableColumn
  let tS ← lookupTableColumn
  batchedLookup "hybB lookup" (some q) do
    let w ← fixed wC
    let c ← fixed cC
    let b ← fixed bC
    let d ← fixed dC
    let x ← advice xC 0
    let xn ← advice xC 1
    let a0 ← advice a0C 0
    let a0n ← advice a0C 1
    let s0 ← advice s0C 0
    let s0n ← advice s0C 1
    let a1 ← advice a1C 0
    let a1n ← advice a1C 1
    let s1 ← advice s1C 0
    let s1n ← advice s1C 1
    return #[(#[w, w], tT),
      (#[a0 + Expression.const (-1 : F) * s0 + w * (a0n + s0n) + b * x,
         a1 + Expression.const (-1 : F) * s1 + w * (a1n + s1n) + b * xn], tP),
      (#[s0 + c * s0n + d * x, s1 + c * s1n + d * xn], tS)]
  gate "hybB root" q do
    let am ← fixed amC
    let sm ← fixed smC
    let a0n ← advice a0C 1
    let s0n ← advice s0C 1
    let a1n ← advice a1C 1
    let s1n ← advice s1C 1
    return #[("A roots", am * (a0n * (a0n + a1n) + a1n * (a1n + a1n))),
      ("S roots", sm * (s0n * (s0n + s1n) + s1n * (s1n + s1n)))]


def fourLaneK10 : Configure Unit := do
  let a0C ← adviceColumn
  let xC ← adviceColumn
  let s0C ← adviceColumn
  let a1C ← adviceColumn
  let s1C ← adviceColumn
  let a2C ← adviceColumn
  let s2C ← adviceColumn
  let a3C ← adviceColumn
  let s3C ← adviceColumn
  let wC ← fixedColumn
  let cC ← fixedColumn
  let bC ← fixedColumn
  let dC ← fixedColumn
  let _i0 ← instanceColumn
  let i1 ← instanceColumn
  enableEquality xC
  enableEquality i1
  let q ← complexSelector
  let tT ← lookupTableColumn
  let tP ← lookupTableColumn
  let tS ← lookupTableColumn
  batchedLookup "hybB lookup" (some q) do
    let w ← fixed wC
    let c ← fixed cC
    let b ← fixed bC
    let d ← fixed dC
    let x ← advice xC 0
    let xn ← advice xC 1
    let a0 ← advice a0C 0
    let a0n ← advice a0C 1
    let s0 ← advice s0C 0
    let s0n ← advice s0C 1
    let a1 ← advice a1C 0
    let a1n ← advice a1C 1
    let s1 ← advice s1C 0
    let s1n ← advice s1C 1
    let x2 ← advice xC 2
    let x3 ← advice xC 3
    let a2 ← advice a2C 0
    let a2n ← advice a2C 1
    let s2 ← advice s2C 0
    let s2n ← advice s2C 1
    let a3 ← advice a3C 0
    let a3n ← advice a3C 1
    let s3 ← advice s3C 0
    let s3n ← advice s3C 1
    return #[(#[w, w, w, w], tT), (#[a0 + Expression.const (-1 : F) * s0 + w * (a0n + s0n) + b * x, a1 + Expression.const (-1 : F) * s1 + w * (a1n + s1n) + b * xn, a2 + Expression.const (-1 : F) * s2 + w * (a2n + s2n) + b * x2, a3 + Expression.const (-1 : F) * s3 + w * (a3n + s3n) + b * x3], tP), (#[s0 + c * s0n + d * x, s1 + c * s1n + d * xn, s2 + c * s2n + d * x2, s3 + c * s3n + d * x3], tS)]
  gate "hybB root" q do
    let c ← fixed cC
    let d ← fixed dC
    let a0n ← advice a0C 1
    let s0n ← advice s0C 1
    let a1n ← advice a1C 1
    let s1n ← advice s1C 1
    let a2n ← advice a2C 1
    let s2n ← advice s2C 1
    let a3n ← advice a3C 1
    let s3n ← advice s3C 1
    return #[("A roots 0", (c + Expression.const ((2 : F) ^ 25)) * d * (a0n * (a0n + a1n) + a1n * (a1n + a1n))),
      ("A roots 2", (c + Expression.const ((2 : F) ^ 25)) * d * (a2n * (a2n + a3n) + a3n * (a3n + a3n))),
      ("S root 0", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s0n),
      ("S root 1", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s1n),
      ("S root 2", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s2n),
      ("S root 3", (c + Expression.const ((2 : F) ^ 25)) * d * (c + 1) * s3n)]


def packedSpread : Configure Unit := do
  let a0C ← adviceColumn
  let xC ← adviceColumn
  let s0C ← adviceColumn
  let a1C ← adviceColumn
  let s1C ← adviceColumn
  let wC ← fixedColumn
  let packingC ← fixedColumn
  let bC ← fixedColumn
  let maskC ← fixedColumn
  let _i0 ← instanceColumn
  let i1 ← instanceColumn
  enableEquality xC
  enableEquality i1
  let q ← complexSelector
  let tT ← lookupTableColumn
  let tP ← lookupTableColumn
  let tS ← lookupTableColumn
  batchedLookup "packed spread digits" (some q) do
    let w ← fixed wC
    let k ← fixed packingC
    let b ← fixed bC
    let x ← advice xC 0
    let xn ← advice xC 1
    let a0 ← advice a0C 0
    let a0n ← advice a0C 1
    let s0 ← advice s0C 0
    let a1 ← advice a1C 0
    let a1n ← advice a1C 1
    let s1 ← advice s1C 0
    return #[(#[w, w], tT),
      (#[a0 + w * a0n + b * x + k * s0,
         a1 + w * a1n + b * xn + k * s1], tP),
      (#[s0, s1], tS)]
  gate "packed accumulator root" q do
    let m ← fixed maskC
    let a0n ← advice a0C 1
    let a1n ← advice a1C 1
    return #[("packed roots", m * (a0n * (a0n + a1n) + a1n * (a1n + a1n)))]


def measure (name : String) (k : Nat) (configuration : Configure Unit) : Json :=
  let source := Midnight.Backend.compile configuration
  let r := Resources.measure source k
  let w := WorkResources.counts source k
  Json.mkObj [ ("name", toJson name), ("configuration_accepted", toJson source.validate.isOk),
     ("domain_rows", toJson r.domainRows), ("advice_columns", toJson r.adviceColumns),
     ("fixed_columns", toJson r.fixedColumns), ("quotient_chunks", toJson r.quotientChunks),
     ("lookup_arguments", toJson r.lookupArguments), ("lookup_helpers", toJson r.lookupHelpers),
     ("lookup_tuple_cells", toJson r.lookupTupleCells), ("permutation_products", toJson r.permutationProducts),
     ("additive_arguments", toJson r.additiveArguments), ("expression_ops", toJson r.expressionOps),
     ("query_evaluations", toJson (QueryResources.queryEvaluations source k)),
     ("expression_multiplications", toJson w.expressionMultiplications),
     ("lookup_input_tuples", toJson w.lookupInputTuples), ("permutation_columns", toJson w.permutationColumns),
     ("opened_polynomials", toJson w.openedPolynomials), ("instance_queries", toJson w.instanceQueries),
     ("blinding_factors", toJson w.blindingFactors)]
#eval IO.println (Json.arr #[
  measure "leader" 11 leader,
  measure "singlePortRotation" 11 singlePortRotation,
  measure "inlinePairedS" 11 inlinePairedS,
  measure "fixedPairedS" 11 fixedPairedS,
  measure "fixedPairedAS" 11 fixedPairedAS,
  measure "fourLaneK10" 10 fourLaneK10,
  measure "packedSpread" 11 packedSpread]).compress

end Round2ConfigProbe
