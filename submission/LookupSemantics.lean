import Solution.MidnightSHA256Pareto.Synth

/-! # Meaning of the II2 spread lookup

One batched lookup owned by complex selector 0 (`qL`) with two 3-cell tuples against
table columns fixed 4 (`tTag`), fixed 5 (`tPlain`), fixed 6 (`tSpread`):
- slot 0: `(tag, P0, S0)`
- slot 1: `(tag + (tag - 10) * (tag - 8), P1, S1)`

All 13 tag segments in `tableSegments` have pairwise distinct codes in `[0..80]`, totaling
1,873 rows (`≤ 2,040`). -/
namespace II2.Lookup
open Halo2 Midnight Midnight.Keygen

/-! ## 1. The two lookup operations -/

def lookup0 : LookupArgument F where
  masterSelector := ⟨0⟩
  inputs := [queryFixed ⟨0⟩, queryAdvice ⟨0⟩ 0, queryAdvice ⟨2⟩ 0]
  tables := [queryFixed ⟨4⟩, queryFixed ⟨5⟩, queryFixed ⟨6⟩]
  inputsNoSimpleSelectors := by selector_free
  tablesFree := by selector_free
  arity := rfl

def lookup1 : LookupArgument F where
  masterSelector := ⟨0⟩
  inputs := [tagMapE (queryFixed ⟨0⟩), queryAdvice ⟨3⟩ 0, queryAdvice ⟨4⟩ 0]
  tables := [queryFixed ⟨4⟩, queryFixed ⟨5⟩, queryFixed ⟨6⟩]
  inputsNoSimpleSelectors := by
    simp only [tagMapE, cst, List.forall_iff_forall_mem, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> selector_free
  tablesFree := by selector_free
  arity := rfl

set_option maxRecDepth 100000 in
theorem lookups_source :
    cleanLookups.filter (fun l => l.masterSelector.index == 0) = [lookup0, lookup1] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem lookups_sel1_empty :
    cleanLookups.filter (fun l => l.masterSelector.index == 1) = [] := by
  decide +kernel

theorem lookup0_constraints (place : RegionIndex → ℕ) (self : RegionIndex) (env : Environment F)
    (row : ℕ) :
    (RegionOperation.enableLookup lookup0 [⟨0, false⟩] row).Constraints place self env ↔
      ∃ tableRow : ℕ, tableRow < env.usableRows ∧
        (env.fixed ⟨0⟩ ((place self + row : ℕ) : ℤ),
          env.advice ⟨0⟩ ((place self + row : ℕ) : ℤ),
          env.advice ⟨2⟩ ((place self + row : ℕ) : ℤ)) =
        (env.fixed ⟨4⟩ (tableRow : ℤ), env.fixed ⟨5⟩ (tableRow : ℤ),
          env.fixed ⟨6⟩ (tableRow : ℤ)) := by
  simp only [RegionOperation.Constraints, lookup0, queryFixed, queryAdvice, List.map_cons,
    List.map_nil, Expression.eval, Query.eval, Int.add_zero, List.cons.injEq, and_true,
    Prod.mk.injEq]

private theorem eval_sub_expr (v : Halo2.Query → F) (a b : E) :
    (a - b).eval v = a.eval v - b.eval v := by
  show (Expression.add a (Expression.mul (Expression.const (-1)) b)).eval v = _
  simp only [Expression.eval]; ring

theorem lookup1_constraints (place : RegionIndex → ℕ) (self : RegionIndex) (env : Environment F)
    (row : ℕ) :
    (RegionOperation.enableLookup lookup1 [⟨0, false⟩] row).Constraints place self env ↔
      ∃ tableRow : ℕ, tableRow < env.usableRows ∧
        (let t := env.fixed ⟨0⟩ ((place self + row : ℕ) : ℤ)
         (t + (t - 10) * (t - 8),
          env.advice ⟨3⟩ ((place self + row : ℕ) : ℤ),
          env.advice ⟨4⟩ ((place self + row : ℕ) : ℤ))) =
        (env.fixed ⟨4⟩ (tableRow : ℤ), env.fixed ⟨5⟩ (tableRow : ℤ),
          env.fixed ⟨6⟩ (tableRow : ℤ)) := by
  simp only [RegionOperation.Constraints, lookup1, tagMapE, cst, queryFixed, queryAdvice,
    List.map_cons, List.map_nil, Expression.eval, eval_sub_expr, Query.eval, Int.add_zero,
    List.cons.injEq, and_true, Prod.mk.injEq]

/-! ## 2. Loaded table -/

theorem tables_operations (i : RegionIndex) : tables.operations i =
    [.loadTable ⟨⟨4⟩⟩ (tableRows.map (·.1)),
     .loadTable ⟨⟨5⟩⟩ (tableRows.map (·.2.1)),
     .loadTable ⟨⟨6⟩⟩ (tableRows.map (·.2.2))] := rfl

def TablesLoaded (env : Environment F) : Prop :=
  TableLoaded env ⟨⟨4⟩⟩ (tableRows.map (·.1)) ∧
  TableLoaded env ⟨⟨5⟩⟩ (tableRows.map (·.2.1)) ∧
  TableLoaded env ⟨⟨6⟩⟩ (tableRows.map (·.2.2))

theorem tables_constraints_iff (place : RegionIndex → ℕ) (env : Environment F) (i : RegionIndex) :
    Constraints place env (tables.operations i) i ↔ TablesLoaded env := by
  rw [tables_operations]
  simp only [Constraints, TablesLoaded, TableLoaded, and_true, and_assoc]

theorem tablesLoaded_of_constraints {place : RegionIndex → ℕ} {env : Environment F}
    {i : RegionIndex} (h : Constraints place env (tables.operations i) i) : TablesLoaded env :=
  (tables_constraints_iff place env i).mp h

theorem tablesLoaded_of_witnesses {place : RegionIndex → ℕ} {env : ProverEnvironment F}
    {i : RegionIndex} (h : ExtendsWitnesses place env (tables.operations i) i) :
    TablesLoaded env.toEnvironment :=
  @tablesLoaded_of_constraints place env.toEnvironment i h

theorem tableRows_length : tableRows.length = 1873 := by
  simp [tableRows, tableSegments, spreadRowsOf]

theorem tableRows_ne_nil : tableRows ≠ [] := by
  intro h
  have := tableRows_length
  rw [h] at this
  simp at this

theorem TablesLoaded.row_mem {env : Environment F} (h : TablesLoaded env) (tableRow : ℕ)
    (hrow : tableRow < env.usableRows) :
    (env.fixed ⟨4⟩ (tableRow : ℤ), env.fixed ⟨5⟩ (tableRow : ℤ), env.fixed ⟨6⟩ (tableRow : ℤ))
      ∈ tableRows := by
  have hm := SHA256.Semantics.triple_row_mem (α := F × F × F) (rows := tableRows)
    (c₀ := ⟨4⟩) (c₁ := ⟨5⟩) (c₂ := ⟨6⟩)
    (p₀ := fun e => e.1) (p₁ := fun e => e.2.1) (p₂ := fun e => e.2.2)
    h.1 h.2.1 h.2.2 tableRows_ne_nil tableRow hrow
  simpa only [Prod.mk.eta, List.map_id'] using hm

theorem TablesLoaded.exists_row {env : Environment F} (h : TablesLoaded env)
    (hsize : tableRows.length ≤ env.usableRows) {c p s : F} (hm : (c, p, s) ∈ tableRows) :
    ∃ tableRow : ℕ, tableRow < env.usableRows ∧
      (c, p, s) = (env.fixed ⟨4⟩ (tableRow : ℤ), env.fixed ⟨5⟩ (tableRow : ℤ),
        env.fixed ⟨6⟩ (tableRow : ℤ)) := by
  obtain ⟨tableRow, hrow, h4, h5, h6⟩ :=
    SHA256.Semantics.triple_mem_has_row (α := F × F × F) (rows := tableRows)
      (c₀ := ⟨4⟩) (c₁ := ⟨5⟩) (c₂ := ⟨6⟩)
      (p₀ := fun e => e.1) (p₁ := fun e => e.2.1) (p₂ := fun e => e.2.2)
      h.1 h.2.1 h.2.2 hsize hm
  exact ⟨tableRow, hrow, by rw [h4, h5, h6]⟩

/-! ## 3. Table membership by tag code -/

theorem mem_spreadRowsOf {code : ℤ} {width : ℕ} {c p s : F} :
    (c, p, s) ∈ spreadRowsOf code width ↔
      c = (code : F) ∧ ∃ x : ℕ, x < 2 ^ width ∧ p = (x : F) ∧ s = (SHA256.spread x : F) := by
  simp only [spreadRowsOf, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨x, hx, rfl, rfl, rfl⟩; exact ⟨rfl, x, hx, rfl, rfl⟩
  · rintro ⟨rfl, x, hx, rfl, rfl⟩; exact ⟨x, hx, rfl, rfl, rfl⟩

theorem mem_tableRows_iff {c p s : F} :
    (c, p, s) ∈ tableRows ↔
      ∃ code width, (code, width) ∈ tableSegments ∧
        c = (code : F) ∧ ∃ x : ℕ, x < 2 ^ width ∧ p = (x : F) ∧ s = (SHA256.spread x : F) := by
  simp only [tableRows, List.mem_flatMap, Prod.exists, mem_spreadRowsOf]

theorem intCast_eq_iff {a b : ℤ} (h₁ : -2 ^ 64 < a - b) (h₂ : a - b < 2 ^ 64) :
    (a : F) = (b : F) ↔ a = b := by
  constructor
  · intro h
    have h0 : ((a - b : ℤ) : F) = 0 := by rw [Int.cast_sub, h, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hp : (2 : ℤ) ^ 64 < (BLS12_381.scalarFieldSize : ℤ) := by
      norm_num [BLS12_381.scalarFieldSize]
    have := Int.eq_zero_of_abs_lt_dvd h0 (abs_lt.mpr ⟨by linarith, by linarith⟩)
    linarith
  · rintro rfl; rfl

theorem segment_bounds {code : ℤ} {width : ℕ} (h : (code, width) ∈ tableSegments) :
    0 ≤ code ∧ code ≤ 80 := by
  simp only [tableSegments, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  omega

theorem segment_functional {code : ℤ} {w w' : ℕ}
    (h : (code, w) ∈ tableSegments) (h' : (code, w') ∈ tableSegments) : w = w' := by
  simp only [tableSegments, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h h'
  omega

theorem mem_tableRows_of_code {code : ℤ} {width : ℕ} (hs : (code, width) ∈ tableSegments)
    {c p s : F} (hm : (c, p, s) ∈ tableRows) (hc : c = (code : F)) :
    ∃ x : ℕ, x < 2 ^ width ∧ p = (x : F) ∧ s = (SHA256.spread x : F) := by
  obtain ⟨code', width', hs', hc', hx⟩ := mem_tableRows_iff.mp hm
  have hb := segment_bounds hs
  have hb' := segment_bounds hs'
  rw [hc, intCast_eq_iff (by omega) (by omega)] at hc'
  subst hc'
  rw [segment_functional hs hs']
  exact hx

theorem mem_tableRows_intro {code : ℤ} {width : ℕ} (hs : (code, width) ∈ tableSegments)
    {x : ℕ} (hx : x < 2 ^ width) :
    ((code : F), (x : F), (SHA256.spread x : F)) ∈ tableRows :=
  mem_tableRows_iff.mpr ⟨code, width, hs, rfl, x, hx, rfl, rfl⟩

theorem rowTypes_mem_segments {c0 : ℤ} {w0 w1 : ℕ} (h : (c0, w0, w1) ∈ rowTypes) :
    (c0, w0) ∈ tableSegments ∧ (tagMapInt c0, w1) ∈ tableSegments := by
  simp only [rowTypes, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp [tagMapInt, tableSegments]

/-- Soundness of both lookup slots on a row with `(c0, w0, w1) ∈ rowTypes` and `tag = c0`. -/
theorem lookups_sound {place : RegionIndex → ℕ} {self : RegionIndex} {env : Environment F}
    {row : ℕ} {c0 : ℤ} {w0 w1 : ℕ}
    (hrt : (c0, w0, w1) ∈ rowTypes)
    (hloaded : TablesLoaded env)
    (htag : env.fixed ⟨0⟩ ((place self + row : ℕ) : ℤ) = (c0 : F))
    (hl0 : (RegionOperation.enableLookup lookup0 [⟨0, false⟩] row).Constraints place self env)
    (hl1 : (RegionOperation.enableLookup lookup1 [⟨0, false⟩] row).Constraints place self env) :
    (∃ x0 : ℕ, x0 < 2 ^ w0 ∧
      env.advice ⟨0⟩ ((place self + row : ℕ) : ℤ) = (x0 : F) ∧
      env.advice ⟨2⟩ ((place self + row : ℕ) : ℤ) = (SHA256.spread x0 : F)) ∧
    (∃ x1 : ℕ, x1 < 2 ^ w1 ∧
      env.advice ⟨3⟩ ((place self + row : ℕ) : ℤ) = (x1 : F) ∧
      env.advice ⟨4⟩ ((place self + row : ℕ) : ℤ) = (SHA256.spread x1 : F)) := by
  obtain ⟨hs0, hs1⟩ := rowTypes_mem_segments hrt
  obtain ⟨tr0, htr0, heq0⟩ := (lookup0_constraints place self env row).mp hl0
  obtain ⟨tr1, htr1, heq1⟩ := (lookup1_constraints place self env row).mp hl1
  have hm0 := hloaded.row_mem tr0 htr0
  have hm1 := hloaded.row_mem tr1 htr1
  rw [← heq0] at hm0
  rw [← heq1] at hm1
  refine ⟨mem_tableRows_of_code hs0 hm0 htag, mem_tableRows_of_code hs1 hm1 ?_⟩
  simp only [htag, tagMapInt]
  push_cast
  ring

/-- Completeness of both lookup slots on a row with `(c0, w0, w1) ∈ rowTypes`. -/
theorem lookups_complete {place : RegionIndex → ℕ} {self : RegionIndex} {env : Environment F}
    {row : ℕ} {c0 : ℤ} {w0 w1 x0 x1 : ℕ}
    (hrt : (c0, w0, w1) ∈ rowTypes)
    (hloaded : TablesLoaded env)
    (hsize : tableRows.length ≤ env.usableRows)
    (hx0 : x0 < 2 ^ w0) (hx1 : x1 < 2 ^ w1)
    (htag : env.fixed ⟨0⟩ ((place self + row : ℕ) : ℤ) = (c0 : F))
    (hp0 : env.advice ⟨0⟩ ((place self + row : ℕ) : ℤ) = (x0 : F))
    (hs0 : env.advice ⟨2⟩ ((place self + row : ℕ) : ℤ) = (SHA256.spread x0 : F))
    (hp1 : env.advice ⟨3⟩ ((place self + row : ℕ) : ℤ) = (x1 : F))
    (hs1 : env.advice ⟨4⟩ ((place self + row : ℕ) : ℤ) = (SHA256.spread x1 : F)) :
    (RegionOperation.enableLookup lookup0 [⟨0, false⟩] row).Constraints place self env ∧
    (RegionOperation.enableLookup lookup1 [⟨0, false⟩] row).Constraints place self env := by
  obtain ⟨hseg0, hseg1⟩ := rowTypes_mem_segments hrt
  constructor
  · rw [lookup0_constraints, htag, hp0, hs0]
    exact hloaded.exists_row hsize (mem_tableRows_intro hseg0 hx0)
  · rw [lookup1_constraints, htag, hp1, hs1]
    have hmap : ((c0 : F) + ((c0 : F) - 10) * ((c0 : F) - 8)) = ((tagMapInt c0 : ℤ) : F) := by
      simp only [tagMapInt]; push_cast; ring
    dsimp only
    rw [hmap]
    exact hloaded.exists_row hsize (mem_tableRows_intro hseg1 hx1)

end II2.Lookup
