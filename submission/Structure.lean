import Solution.MidnightSHA256Pareto.MainDef
import Solution.MidnightSHA256Pareto.LookupSemantics

set_option linter.unusedSimpArgs false
namespace II2.Structure
open Halo2 Midnight
open Challenge.MidnightSHA256Pareto Challenge.Instances.MidnightSHA256Pareto
open Midnight.SHA256.Semantics

/-! ## 1. Region bodies as membership -/

theorem regionConstraints_iff_mem (place : RegionIndex → ℕ) (self : RegionIndex)
    (env : Environment F) (ops : RegionOperations F) :
    RegionOperations.Constraints place self env ops ↔
      ∀ op ∈ ops, op.Constraints place self env := by
  induction ops with
  | nil => simp [RegionOperations.Constraints]
  | cons op ops ih => simp [RegionOperations.Constraints, ih]

theorem regionExtendsWitnesses_iff_mem (place : RegionIndex → ℕ) (self : RegionIndex)
    (env : ProverEnvironment F) (ops : RegionOperations F) :
    RegionOperations.ExtendsWitnesses place self env ops ↔
      ∀ op ∈ ops, op.ExtendsWitness place self env := by
  induction ops with
  | nil => simp [RegionOperations.ExtendsWitnesses]
  | cons op ops ih => simp [RegionOperations.ExtendsWitnesses, ih]

/-! ## 2. Splitting `II2.mainOps` -/

section Split
variable (P : RegionOperation F → Prop)

theorem mainOps_forall (first self : RegionIndex) :
    (∀ op ∈ II2.mainOps first self, P op) ↔
      (∀ op ∈ II2.prefixOps first self, P op) ∧
      (∀ t, 1 ≤ t → t ≤ 63 →
        (∀ op ∈ II2.wordOps first self t, P op) ∧ (∀ op ∈ II2.roundOps self t, P op)) ∧
      (∀ i, i < 8 → ∀ op ∈ II2.digestOps self i, P op) := by
  simp only [II2.mainOps, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range]
  rw [and_assoc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun t ht1 ht2 => ?_, fun i hi => h3 i hi⟩
    have := h2 (t - 1) (by omega)
    rw [Nat.sub_add_cancel ht1] at this
    exact this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun j hj => h2 (j + 1) (by omega) (by omega), fun i hi => h3 i hi⟩

theorem prefixOps_forall (first self : RegionIndex) :
    (∀ op ∈ II2.prefixOps first self, P op) ↔
      (∀ op ∈ II2.zeroUnitOps self, P op) ∧
      (∀ op ∈ II2.bytesInOps self II2.w0Row (II2.byteCell first 0) (II2.byteCell first 1)
        (II2.byteCell first 2) (II2.byteCell first 3), P op) ∧
      (∀ op ∈ II2.eUnitOps self II2.e1Row none (II2.zeroCell self)
        (II2.m32 (II2.iv 3 + II2.t1Const)), P op) ∧
      (∀ op ∈ II2.aUnitOps self II2.a1Row (some (II2.wPlain self 0))
        (II2.m32 (II2.t1Const + II2.t2Const)) none, P op) := by
  simp only [II2.prefixOps, List.forall_mem_append]
  tauto

theorem wordOps_forall_small (first self : RegionIndex) (t : ℕ) (ht : t ≤ 5) :
    (∀ op ∈ II2.wordOps first self t, P op) ↔
      (∀ op ∈ II2.bytesInOps self (II2.base t) (II2.byteCell first (4 * t))
        (II2.byteCell first (4 * t + 1)) (II2.byteCell first (4 * t + 2))
        (II2.byteCell first (4 * t + 3)), P op) ∧
      (∀ op ∈ II2.wUnitOps self (II2.base t + 2) true, P op) := by
  simp only [II2.wordOps, ht, ↓reduceIte, List.forall_mem_append]

theorem wordOps_mid (first self : RegionIndex) (t : ℕ) (h1 : 6 ≤ t) (h2 : t ≤ 15) :
    II2.wordOps first self t = [] := by
  have : ¬ t ≤ 5 := by omega
  simp [II2.wordOps, this, h2]

theorem not_s1Const_and_s0Const (t : ℕ) : ¬ (II2.s1Const t = true ∧ II2.s0Const t = true) := by
  simp only [II2.s1Const, II2.s0Const, decide_eq_true_eq]
  omega

theorem wordOps_forall_s1 (first self : RegionIndex) (t : ℕ) (ht1 : 16 ≤ t) (ht2 : t ≤ 17) :
    (∀ op ∈ II2.wordOps first self t, P op) ↔
      (∀ op ∈ II2.xorNormOps self (II2.base t) (some (II2.wPlain self (t - 7)))
        (II2.wPlain self (t - 16)) (II2.wSig0 self (t - 15)) (II2.schedConst t) true, P op) ∧
      (∀ op ∈ II2.wUnitOps self (II2.wRow t) false, P op) := by
  have h5 : ¬ t ≤ 5 := by omega
  have h15 : ¬ t ≤ 15 := by omega
  have h61 : t ≤ 61 := by omega
  have hs1 : II2.s1Const t = true := by simp [II2.s1Const]; omega
  simp only [II2.wordOps, h5, h15, h61, hs1, ↓reduceIte, List.forall_mem_append]

theorem wordOps_forall_s0 (first self : RegionIndex) (t : ℕ) (ht1 : 21 ≤ t) (ht2 : t ≤ 30) :
    (∀ op ∈ II2.wordOps first self t, P op) ↔
      (∀ op ∈ II2.xorNormOps self (II2.base t) (some (II2.wPlain self (t - 7)))
        (II2.wPlain self (t - 16)) (II2.wSig1 self (t - 2)) (II2.schedConst t) true, P op) ∧
      (∀ op ∈ II2.wUnitOps self (II2.wRow t) false, P op) := by
  have h5 : ¬ t ≤ 5 := by omega
  have h15 : ¬ t ≤ 15 := by omega
  have h61 : t ≤ 61 := by omega
  have hs1 : II2.s1Const t = false := by simp [II2.s1Const]; omega
  have hs0 : II2.s0Const t = true := by simp [II2.s0Const]; omega
  simp only [II2.wordOps, h5, h15, h61, hs1, hs0, ↓reduceIte, Bool.false_eq_true,
    List.forall_mem_append]

theorem wordOps_forall_both (first self : RegionIndex) (t : ℕ)
    (ht : (18 ≤ t ∧ t ≤ 20) ∨ (31 ≤ t ∧ t ≤ 61)) :
    (∀ op ∈ II2.wordOps first self t, P op) ↔
      (∀ op ∈ II2.xorNormOps self (II2.base t) (some (II2.wPlain self (t - 7)))
        (II2.wPlain self (t - 16)) (II2.wSig1 self (t - 2)) (II2.schedConst t) false, P op) ∧
      (∀ op ∈ II2.xorNormOps self (II2.base t + 3) none (II2.zeroCell self)
        (II2.wSig0 self (t - 15)) 0 true, P op) ∧
      (∀ op ∈ II2.wUnitOps self (II2.wRow t) false, P op) := by
  have h5 : ¬ t ≤ 5 := by omega
  have h15 : ¬ t ≤ 15 := by omega
  have h61 : t ≤ 61 := by omega
  have hs1 : II2.s1Const t = false := by simp [II2.s1Const]; omega
  have hs0 : II2.s0Const t = false := by simp [II2.s0Const]; omega
  simp only [II2.wordOps, h5, h15, h61, hs1, hs0, ↓reduceIte, Bool.false_eq_true,
    List.forall_mem_append, and_assoc]

theorem wordOps_forall_unred (first self : RegionIndex) (t : ℕ) (ht : 62 ≤ t) :
    (∀ op ∈ II2.wordOps first self t, P op) ↔
      (∀ op ∈ II2.xorNormOps self (II2.base t) (some (II2.wPlain self (t - 7)))
        (II2.wPlain self (t - 16)) (II2.wSig1 self (t - 2)) (II2.schedConst t) false, P op) ∧
      (∀ op ∈ II2.xorNormOps self (II2.base t + 3) none (II2.zeroCell self)
        (II2.wSig0 self (t - 15)) 0 false, P op) := by
  have h5 : ¬ t ≤ 5 := by omega
  have h15 : ¬ t ≤ 15 := by omega
  have h61 : ¬ t ≤ 61 := by omega
  simp only [II2.wordOps, h5, h15, h61, ↓reduceIte, List.forall_mem_append]

end Split

/-! ## 3. Whole circuit -/

def byteRegions : Operations F :=
  (List.finRange 24).map fun i => .region "byte" [.assignAdvice II2.cX 0 Preimage.privatePrograms[i]]

theorem main_operations (first : RegionIndex) :
    II2.main.operations first =
      byteRegions ++ (.region "main" (II2.mainOps first (first + 24)) :: II2.tables.operations 0) :=
  rfl

theorem constraints_finRegions {n : ℕ} (place : RegionIndex → ℕ) (env : Environment F)
    (name : String) (f : Fin n → RegionOperations F) (j : RegionIndex) :
    Constraints place env ((List.finRange n).map fun i => .region name (f i)) j ↔
      ∀ i : Fin n, RegionOperations.Constraints place (j + i) env (f i) := by
  induction n generalizing j with
  | zero => simp [Constraints]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [Constraints]
    have := ih (f := fun i => f i.succ) (j + 1)
    simp only [Function.comp_def]
    rw [this, Fin.forall_fin_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem extendsWitnesses_finRegions {n : ℕ} (place : RegionIndex → ℕ) (env : ProverEnvironment F)
    (name : String) (f : Fin n → RegionOperations F) (j : RegionIndex) :
    ExtendsWitnesses place env ((List.finRange n).map fun i => .region name (f i)) j ↔
      ∀ i : Fin n, RegionOperations.ExtendsWitnesses place (j + i) env (f i) := by
  induction n generalizing j with
  | zero => simp [ExtendsWitnesses]
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    simp only [ExtendsWitnesses]
    have := ih (f := fun i => f i.succ) (j + 1)
    simp only [Function.comp_def]
    rw [this, Fin.forall_fin_succ]
    simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem regionCount_finRegions {n : ℕ} (name : String) (f : Fin n → RegionOperations F) :
    Operations.regionCount ((List.finRange n).map fun i => .region name (f i)) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_map]
    have := ih (f := fun i => f i.succ)
    simp only [Function.comp_def] at this ⊢
    simp only [Operations.regionCount, this]
    omega

theorem byteRegions_regionCount : byteRegions.regionCount = 24 :=
  regionCount_finRegions (n := 24) "byte"
    (fun i => [.assignAdvice II2.cX 0 Preimage.privatePrograms[i]])

theorem byteRegions_constraints (place : RegionIndex → ℕ) (env : Environment F) (j : RegionIndex) :
    Constraints place env byteRegions j := by
  unfold byteRegions
  rw [constraints_finRegions (n := 24) place env "byte"
    (fun i => [.assignAdvice II2.cX 0 Preimage.privatePrograms[i]]) j]
  intro i
  simp [RegionOperations.Constraints, RegionOperation.Constraints]

theorem main_constraints_iff (place : RegionIndex → ℕ) (env : Environment F) (first : RegionIndex) :
    Constraints place env (II2.main.operations first) first ↔
      (∀ op ∈ II2.mainOps first (first + 24), op.Constraints place (first + 24) env) ∧
        II2.Lookup.TablesLoaded env := by
  rw [main_operations, constraints_append, byteRegions_regionCount]
  simp only [Constraints]
  rw [regionConstraints_iff_mem place (first + 24) env,
    show II2.tables.operations 0 = II2.tables.operations (first + 24 + 1) from rfl,
    II2.Lookup.tables_constraints_iff place env (first + 24 + 1)]
  exact ⟨fun ⟨_, h, t⟩ => ⟨h, t⟩, fun ⟨h, t⟩ => ⟨byteRegions_constraints place env first, h, t⟩⟩

theorem main_extendsWitnesses_iff (place : RegionIndex → ℕ) (env : ProverEnvironment F)
    (first : RegionIndex) :
    ExtendsWitnesses place env (II2.main.operations first) first ↔
      (∀ i : Fin 24, env.get II2.cX ((place (first + i) + 0 : ℕ)) =
        ((Preimage.privatePrograms[i]).eval ⟨place, env⟩)[0]) ∧
      (∀ op ∈ II2.mainOps first (first + 24), op.ExtendsWitness place (first + 24) env) ∧
      ExtendsWitnesses place env (II2.tables.operations (first + 25)) (first + 25) := by
  rw [main_operations, extendsWitnesses_append, byteRegions_regionCount]
  simp only [ExtendsWitnesses]
  rw [regionExtendsWitnesses_iff_mem place (first + 24) env, byteRegions,
    extendsWitnesses_finRegions (n := 24) place env "byte"
      (fun i => [.assignAdvice II2.cX 0 Preimage.privatePrograms[i]]) first]
  simp only [RegionOperations.ExtendsWitnesses, RegionOperation.ExtendsWitness, and_true]
  rfl

/-! ## 4. Output & Top-level reduction -/

theorem main_output_getElem (first : RegionIndex) (j : ℕ) (h : j < 32) :
    (Configured.cells (II2.main.output first))[j] = II2.digestCell (first + 24) j := by
  change (Vector.ofFn fun j : Fin 32 => II2.digestCell (first + 24) j.val)[j] = _
  rw [Vector.getElem_ofFn]

theorem main_output_eval (env : Placed Environment F) (first : RegionIndex) (j : ℕ) (h : j < 32) :
    (Configured.values (eval env (II2.main.output first)))[j] =
      AssignedCell.eval env.place env.env (II2.digestCell (first + 24) j) := by
  rw [Configured.eval_digest env _ j h]
  exact congrArg _ (main_output_getElem first j h)

theorem config_eq : Solution.MidnightSHA256Pareto.candidateII2.config = ({} : ConfigureCounts) := rfl

theorem synthesize_eq (input : Var Interface.Input F) :
    Solution.MidnightSHA256Pareto.synthesizeII2 Solution.MidnightSHA256Pareto.candidateII2.config input =
      II2.main := by
  rw [config_eq]
  simp [Solution.MidnightSHA256Pareto.synthesizeII2, II2.synthesizeFrom]

section TopLevel

theorem soundness_of_main (usable : ℕ)
    (e : ElaboratedCircuit F Unit Solution.MidnightSHA256Pareto.ConfigII2 Interface.Input Interface.Output
      Solution.MidnightSHA256Pareto.configureII2 Solution.MidnightSHA256Pareto.synthesizeII2)
    (h : ∀ (first : RegionIndex) (env : Placed Environment F),
      env.env.usableRows = usable →
      (∀ op ∈ II2.mainOps first (first + 24), op.Constraints env.place (first + 24) env.env) →
      II2.Lookup.TablesLoaded env.env →
      SHA256.Spec.Bytes (Interface.extract () first env) ∧
        ∀ (j : ℕ) (hj : j < 32), (SHA256.Spec.digest (Interface.extract () first env))[j] =
          (AssignedCell.eval env.place env.env (II2.digestCell (first + 24) j)).val) :
    FormalCircuit.Soundness (elaborated := e) Solution.MidnightSHA256Pareto.configureII2
      Solution.MidnightSHA256Pareto.synthesizeII2 Solution.MidnightSHA256Pareto.candidateII2.config
      Interface.extract (Interface.EnvAssumptions usable) Interface.Assumptions Interface.Spec := by
  intro i₀ env input rows _ satisfied
  rw [synthesize_eq, main_constraints_iff] at satisfied
  obtain ⟨bytes, values⟩ := h i₀ env rows satisfied.1 satisfied.2
  refine ⟨bytes, ?_⟩
  rw [e.output_eq, synthesize_eq]
  apply Vector.ext
  intro j hj
  rw [Vector.getElem_map]
  have := main_output_eval env i₀ j hj
  simp only [Configured.values] at this
  rw [this]
  exact values j hj

theorem completeness_of_main (usable : ℕ)
    (e : ElaboratedCircuit F Unit Solution.MidnightSHA256Pareto.ConfigII2 Interface.Input Interface.Output
      Solution.MidnightSHA256Pareto.configureII2 Solution.MidnightSHA256Pareto.synthesizeII2)
    (h : ∀ (first : RegionIndex) (env : Placed ProverEnvironment F),
      (∀ i : Fin 24, env.env.get II2.cX ((env.place (first + i) + 0 : ℕ)) =
        ((Preimage.privatePrograms[i]).eval ⟨env.place, env.env⟩)[0]) →
      (∀ op ∈ II2.mainOps first (first + 24), op.ExtendsWitness env.place (first + 24) env.env) →
      ExtendsWitnesses env.place env.env (II2.tables.operations (first + 25)) (first + 25) →
      env.env.usableRows = usable →
      SHA256.Spec.Bytes (Preimage.hintMessage env.env.hint) →
      (∀ op ∈ II2.mainOps first (first + 24),
        op.Constraints env.place (first + 24) env.env.toEnvironment) ∧
      II2.Lookup.TablesLoaded env.env.toEnvironment ∧
      Interface.extract () first env.toEnvironment = Preimage.hintMessage env.env.hint) :
    FormalCircuit.Completeness (elaborated := e) Solution.MidnightSHA256Pareto.configureII2
      Solution.MidnightSHA256Pareto.synthesizeII2 Solution.MidnightSHA256Pareto.candidateII2.config
      Interface.extract (Interface.EnvAssumptions usable) Interface.Assumptions
      Interface.ProverAssumptions Interface.ProverSpec := by
  intro i₀ env input witnesses rows _ bytes
  rw [synthesize_eq, main_extendsWitnesses_iff] at witnesses
  obtain ⟨hb, hm, ht⟩ := witnesses
  obtain ⟨cons, loaded, extracted⟩ := h i₀ env hb hm ht rows bytes
  rw [synthesize_eq, main_constraints_iff]
  exact ⟨⟨cons, loaded⟩, extracted⟩

end TopLevel

/-! ## 5. Layout arithmetic -/

section Layout

private theorem all_rows : ∀ t : Fin 64, 1 ≤ t.val →
    (t.val < 63 → II2.aRow (t.val + 1) = II2.rnd t.val + 15 ∧ II2.eRow (t.val + 1) = II2.rnd t.val + 20 ∧
      II2.base (t.val + 1) = II2.rnd t.val + 24) ∧
    (t.val = 63 → II2.base 64 = II2.rnd 63 + 15) ∧
    ((t.val ≤ 5 ∨ (16 ≤ t.val ∧ t.val ≤ 61)) → II2.wRow t.val + 4 = II2.rnd t.val) ∧
    (t.val ≤ 5 → II2.base t.val + 2 = II2.wRow t.val) ∧
    ((16 ≤ t.val ∧ t.val ≤ 17) → II2.base t.val + 3 = II2.wRow t.val) ∧
    ((21 ≤ t.val ∧ t.val ≤ 30) → II2.base t.val + 3 = II2.wRow t.val) ∧
    (((18 ≤ t.val ∧ t.val ≤ 20) ∨ (31 ≤ t.val ∧ t.val ≤ 61)) → II2.base t.val + 6 = II2.wRow t.val) ∧
    (62 ≤ t.val → II2.base t.val + 6 = II2.rnd t.val) := by
  decide +kernel

theorem aRow_succ (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 63) : II2.aRow (t + 1) = II2.rnd t + 15 :=
  ((all_rows ⟨t, by omega⟩ h1).1 h2).1

theorem eRow_succ (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 63) : II2.eRow (t + 1) = II2.rnd t + 20 :=
  ((all_rows ⟨t, by omega⟩ h1).1 h2).2.1

theorem base_succ (t : ℕ) (h1 : 1 ≤ t) (h2 : t < 63) : II2.base (t + 1) = II2.rnd t + 24 :=
  ((all_rows ⟨t, by omega⟩ h1).1 h2).2.2

theorem base_64_eq_rnd63 : II2.base 64 = II2.rnd 63 + 15 :=
  (all_rows ⟨63, by decide⟩ (by decide)).2.1 rfl

theorem wRow_add_four (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 61) (h : t ≤ 5 ∨ 16 ≤ t) :
    II2.wRow t + 4 = II2.rnd t :=
  (all_rows ⟨t, by omega⟩ h1).2.2.1 (by dsimp; omega)

theorem wRow_small (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ 5) : II2.base t + 2 = II2.wRow t :=
  (all_rows ⟨t, by omega⟩ h1).2.2.2.1 h2

theorem wRow_s1 (t : ℕ) (h1 : 16 ≤ t) (h2 : t ≤ 17) : II2.base t + 3 = II2.wRow t :=
  (all_rows ⟨t, by omega⟩ (by dsimp; omega)).2.2.2.2.1 ⟨h1, h2⟩

theorem wRow_s0 (t : ℕ) (h1 : 21 ≤ t) (h2 : t ≤ 30) : II2.base t + 3 = II2.wRow t :=
  (all_rows ⟨t, by omega⟩ (by dsimp; omega)).2.2.2.2.2.1 ⟨h1, h2⟩

theorem wRow_both (t : ℕ) (h : (18 ≤ t ∧ t ≤ 20) ∨ (31 ≤ t ∧ t ≤ 61)) :
    II2.base t + 6 = II2.wRow t :=
  (all_rows ⟨t, by omega⟩ (by dsimp; omega)).2.2.2.2.2.2.1 h

theorem rnd_unred (t : ℕ) (h1 : 62 ≤ t) (h2 : t ≤ 63) : II2.base t + 6 = II2.rnd t :=
  (all_rows ⟨t, by omega⟩ (by dsimp; omega)).2.2.2.2.2.2.2 h1

theorem base_64_val : II2.base 64 = 1981 := by decide +kernel

end Layout

end II2.Structure
