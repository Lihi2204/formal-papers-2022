module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Colin Hagemeyer, "Learning Linear
   Symmetries in Data Using Moment Matching", arXiv:2204.01213 (v1),
   https://arxiv.org/abs/2204.01213. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2204_01213.Defs

/-!
# Worst-Case Intractability via Graph Automorphism Reduction

This module formalizes Section 3 (`Proposition 1`) of Colin Hagemeyer,
*Learning Linear Symmetries in Data Using Moment Matching* (`arXiv:2204.01213v1`).

Specifically, for any finite simple graph `Γ` on `n > 0` vertices, we construct the probability
measure `graphEncodingMeasure Γ` on `ℝ^n = EuclideanSpace ℝ (Fin n)` supported on the standard
basis vectors `e_i` (with weight `(n + 2 |E(Γ)|)⁻¹`) and edge-sum vectors `e_i + e_j` for
`{i, j} ∈ E(Γ)` (with weight `2 (n + 2 |E(Γ)|)⁻¹`), and prove a bijection between graph
automorphisms `σ : Γ ≃g Γ` and linear symmetries `A : ℝ^n →ₗ[ℝ] ℝ^n` of `graphEncodingMeasure Γ`.
-/

public section

open MeasureTheory SimpleGraph

namespace Papers.arxiv_2204_01213

section GraphEncodingMeasure

/-- The graph-encoding measure `μ_Γ` on `ℝ^n = EuclideanSpace ℝ (Fin n)` from Section 3
(`arXiv:2204.01213v1`, line 350):
`μ_Γ = (n + 2 |E(Γ)|)⁻¹ (∑_i δ_{e_i} + ∑_{i, j : Γ.Adj i j} δ_{e_i + e_j})`,
where each unordered edge `{i, j}` appears twice in the ordered sum `(i, j)` and `(j, i)`. -/
@[expose]
noncomputable def graphEncodingMeasure {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ENNReal.ofReal ((n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) •
    (∑ i : Fin n, Measure.dirac (EuclideanSpace.single i 1) +
      ∑ i : Fin n, ∑ j : Fin n,
        if Γ.Adj i j then Measure.dirac (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
        else 0)

lemma graphEncodingMeasure_def {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] :
    graphEncodingMeasure Γ =
      ENNReal.ofReal ((n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) •
        (∑ i : Fin n, Measure.dirac (EuclideanSpace.single i 1) +
          ∑ i : Fin n, ∑ j : Fin n,
            if Γ.Adj i j then
              Measure.dirac (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)
            else 0) :=
  rfl

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_adj_ite_eq_two_mul_card {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] :
    (∑ i : Fin n, ∑ j : Fin n, if Γ.Adj i j then (1 : ℕ) else 0) = 2 * Γ.edgeFinset.card := by
  have hdeg : ∀ i : Fin n, (∑ j : Fin n, if Γ.Adj i j then (1 : ℕ) else 0) = Γ.degree i := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext j
    simp [SimpleGraph.mem_neighborFinset]
  simp_rw [hdeg]
  exact Γ.sum_degrees_eq_twice_card_edges

/-- The graph-encoding measure `graphEncodingMeasure Γ` has total mass `1` whenever `n ≠ 0`. -/
instance isProbabilityMeasure_graphEncodingMeasure {n : ℕ} [NeZero n]
    (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] :
    IsProbabilityMeasure (graphEncodingMeasure Γ) := by
  refine ⟨?_⟩
  rw [graphEncodingMeasure_def, smul_apply, add_apply, finset_sum_measure_apply,
    finset_sum_measure_apply]
  have h1 : (∑ i : Fin n, Measure.dirac (EuclideanSpace.single i (1 : ℝ)) Set.univ) =
      (n : ENNReal) := by
    simp
  have h2 : (∑ i : Fin n, (∑ j : Fin n,
      if Γ.Adj i j then
        Measure.dirac (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
      else 0) Set.univ) = ((2 * Γ.edgeFinset.card : ℕ) : ENNReal) := by
    have hterm : ∀ i : Fin n, (∑ j : Fin n,
        if Γ.Adj i j then
          Measure.dirac (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
        else 0) Set.univ =
        ((∑ j : Fin n, if Γ.Adj i j then (1 : ℕ) else 0 : ℕ) : ENNReal) := by
      intro i
      rw [finset_sum_measure_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    simp_rw [hterm]
    rw [← Nat.cast_sum, sum_adj_ite_eq_two_mul_card]
  rw [h1, h2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hZ : (0 : ℝ) < (n + 2 * Γ.edgeFinset.card : ℝ) := by positivity
  have hsum : (n : ENNReal) + ((2 * Γ.edgeFinset.card : ℕ) : ENNReal) =
      ENNReal.ofReal (n + 2 * Γ.edgeFinset.card : ℝ) := by
    rw [← Nat.cast_add, ← ENNReal.ofReal_natCast]
    push_cast
    rfl
  rw [hsum, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), inv_mul_cancel₀ hZ.ne',
    ENNReal.ofReal_one]

/-- Explicit `0 < n` form of `isProbabilityMeasure_graphEncodingMeasure`. -/
theorem isProbabilityMeasure_graphEncodingMeasure_of_pos {n : ℕ} (hn : 0 < n)
    (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj] :
    IsProbabilityMeasure (graphEncodingMeasure Γ) := by
  have : NeZero n := ⟨hn.ne'⟩
  infer_instance

private lemma single_apply_eq {n : ℕ} (i k : Fin n) :
    (EuclideanSpace.single i (1 : ℝ)) k = if k = i then 1 else 0 := by
  simp [PiLp.single_apply]

private lemma single_ne_single {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    EuclideanSpace.single i (1 : ℝ) ≠ EuclideanSpace.single j 1 := by
  intro h
  have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
  simp [hij] at hk

private lemma single_ne_single_add_single {n : ℕ} (k : Fin n) {i j : Fin n} (hij : i ≠ j) :
    EuclideanSpace.single k (1 : ℝ) ≠
      EuclideanSpace.single i 1 + EuclideanSpace.single j 1 := by
  intro h
  by_cases hki : k = i
  · subst hki
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v j) h
    simp [hij.symm] at hj
  · have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
    simp [hki, hij] at hi

private lemma single_add_single_eq_iff {n : ℕ} {i j i' j' : Fin n} (hij : i ≠ j) :
    EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1 =
      EuclideanSpace.single i' 1 + EuclideanSpace.single j' 1 ↔
      (i = i' ∧ j = j') ∨ (i = j' ∧ j = i') := by
  constructor
  · intro h
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) h
    simp only [PiLp.add_apply, single_apply_eq, ↓reduceIte, hij, ↓reduceIte, add_zero] at hi
    have hcases : i = i' ∨ i = j' := by
      by_contra hneither
      push Not at hneither
      simp [hneither.1, hneither.2] at hi
    rcases hcases with rfl | rfl
    · left
      refine ⟨rfl, ?_⟩
      have hsub : EuclideanSpace.single j (1 : ℝ) = EuclideanSpace.single j' 1 :=
        add_left_cancel h
      by_contra hjj'
      exact single_ne_single hjj' hsub
    · right
      refine ⟨rfl, ?_⟩
      rw [add_comm (EuclideanSpace.single i' (1 : ℝ))] at h
      have hsub : EuclideanSpace.single j (1 : ℝ) = EuclideanSpace.single i' 1 :=
        add_left_cancel h
      by_contra hji'
      exact single_ne_single hji' hsub
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _

/-- Each standard basis vector `e_i` receives probability `(n + 2 |E(Γ)|)⁻¹` under
`graphEncodingMeasure Γ`. -/
theorem graphEncodingMeasure_singleton_basis {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj]
    (i : Fin n) :
    (graphEncodingMeasure Γ) {EuclideanSpace.single i 1} =
      ENNReal.ofReal ((n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) := by
  rw [graphEncodingMeasure_def, smul_apply, add_apply, finset_sum_measure_apply,
    finset_sum_measure_apply]
  have h1 : (∑ k : Fin n, Measure.dirac (EuclideanSpace.single k (1 : ℝ))
      {EuclideanSpace.single i 1}) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [single_ne_single hki])]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have h2 : (∑ p : Fin n, (∑ q : Fin n,
      if Γ.Adj p q then
        Measure.dirac (EuclideanSpace.single p (1 : ℝ) + EuclideanSpace.single q 1)
      else 0) {EuclideanSpace.single i 1}) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    split_ifs with hadj
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [(single_ne_single_add_single i (Γ.ne_of_adj hadj)).symm])]
    · simp
  rw [h1, h2, add_zero, smul_eq_mul, mul_one]

/-- For distinct vertices `i ≠ j`, the edge vector `e_i + e_j` receives probability
`2 (n + 2 |E(Γ)|)⁻¹` if `Γ.Adj i j` and `0` otherwise. -/
theorem graphEncodingMeasure_singleton_edge {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj]
    {i j : Fin n} (hij : i ≠ j) :
    (graphEncodingMeasure Γ) {EuclideanSpace.single i 1 + EuclideanSpace.single j 1} =
      if Γ.Adj i j then ENNReal.ofReal (2 * (n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) else 0 := by
  rw [graphEncodingMeasure_def, smul_apply, add_apply, finset_sum_measure_apply,
    finset_sum_measure_apply]
  have h1 : (∑ k : Fin n, Measure.dirac (EuclideanSpace.single k (1 : ℝ))
      {EuclideanSpace.single i 1 + EuclideanSpace.single j 1}) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp [single_ne_single_add_single k hij])]
  have h2 : (∑ p : Fin n, (∑ q : Fin n,
      if Γ.Adj p q then
        Measure.dirac (EuclideanSpace.single p (1 : ℝ) + EuclideanSpace.single q 1)
      else 0) {EuclideanSpace.single i 1 + EuclideanSpace.single j 1}) =
      if Γ.Adj i j then 2 else 0 := by
    have hterm : ∀ p q : Fin n,
        (if Γ.Adj p q then
          Measure.dirac (EuclideanSpace.single p (1 : ℝ) + EuclideanSpace.single q 1)
        else 0) {EuclideanSpace.single i 1 + EuclideanSpace.single j 1} =
        if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (if Γ.Adj i j then 1 else 0) else 0 := by
      intro p q
      by_cases hpq : (p = i ∧ q = j) ∨ (p = j ∧ q = i)
      · rw [ite_eq_left_iff.mpr (fun h => absurd hpq h)]
        rcases hpq with ⟨hp, hq⟩ | ⟨hp, hq⟩
        · rw [hp, hq]
          by_cases hadj : Γ.Adj i j <;> simp [hadj]
        · rw [hp, hq]
          have hadj_iff : Γ.Adj j i ↔ Γ.Adj i j := ⟨fun h => h.symm, fun h => h.symm⟩
          by_cases hadj : Γ.Adj i j
          · have hadj' : Γ.Adj j i := hadj_iff.mpr hadj
            simp [hadj, hadj', add_comm]
          · have hadj' : ¬ Γ.Adj j i := mt hadj_iff.mp hadj
            simp [hadj, hadj']
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hpq)]
        split_ifs with hadj
        · rw [Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem]
          simp only [Set.mem_singleton_iff]
          intro heq
          exact hpq ((single_add_single_eq_iff (Γ.ne_of_adj hadj)).mp heq)
        · simp
    simp_rw [finset_sum_measure_apply, hterm]
    by_cases hadj : Γ.Adj i j
    · simp only [hadj, ↓reduceIte]
      have hsum_pair :
          (∑ p : Fin n, ∑ q : Fin n,
            if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then (1 : ENNReal) else 0) =
          (∑ p : Fin n, if p = i then (1 : ENNReal) else 0) +
            (∑ p : Fin n, if p = j then (1 : ENNReal) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpi : p = i
        · subst hpi
          simp [hij]
        · by_cases hpj : p = j
          · subst hpj
            simp [hij.symm]
          · simp [hpi, hpj]
      rw [hsum_pair]
      simp [one_add_one_eq_two]
    · simp [hadj]
  rw [h1, zero_add, h2]
  split_ifs with hadj
  · have hZ : (0 : ℝ) ≤ (n + 2 * Γ.edgeFinset.card : ℝ)⁻¹ := by positivity
    rw [smul_eq_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul hZ, mul_comm]
  · simp

/-- Any vector outside `{e_i}` and `{e_i + e_j : Γ.Adj i j}` has measure zero under
`graphEncodingMeasure Γ`. -/
theorem graphEncodingMeasure_singleton_other {n : ℕ} (Γ : SimpleGraph (Fin n)) [DecidableRel Γ.Adj]
    {x : EuclideanSpace ℝ (Fin n)}
    (hbasis : ∀ i : Fin n, x ≠ EuclideanSpace.single i 1)
    (hedge : ∀ i j : Fin n, Γ.Adj i j →
      x ≠ EuclideanSpace.single i 1 + EuclideanSpace.single j 1) :
    (graphEncodingMeasure Γ) {x} = 0 := by
  rw [graphEncodingMeasure_def, smul_apply, add_apply, finset_sum_measure_apply,
    finset_sum_measure_apply]
  have h1 : (∑ i : Fin n, Measure.dirac (EuclideanSpace.single i (1 : ℝ)) {x}) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (by simp [(hbasis i).symm])]
  have h2 : (∑ i : Fin n, (∑ j : Fin n,
      if Γ.Adj i j then
        Measure.dirac (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
      else 0) {x}) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [finset_sum_measure_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hadj
    · rw [Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (by simp [(hedge i j hadj).symm])]
    · simp
  rw [h1, h2, add_zero, smul_zero]

end GraphEncodingMeasure

section GraphAutomorphismReduction

/-- The permutation linear operator `P_σ : ℝ^n →ₗ[ℝ] ℝ^n` induced by a graph automorphism
`σ : Γ ≃g Γ`, sending each standard basis vector `e_i` to `e_{σ i}`. -/
@[expose]
def permLinearMap {n : ℕ} {Γ : SimpleGraph (Fin n)} (σ : Γ ≃g Γ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun k => x.ofLp (σ.symm k)
  map_add' _ _ := by ext k; rfl
  map_smul' _ _ := by ext k; rfl

@[simp]
lemma permLinearMap_apply {n : ℕ} {Γ : SimpleGraph (Fin n)} (σ : Γ ≃g Γ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (permLinearMap σ x) k = x (σ.symm k) :=
  rfl

@[simp]
lemma permLinearMap_single {n : ℕ} {Γ : SimpleGraph (Fin n)} (σ : Γ ≃g Γ) (i : Fin n) :
    permLinearMap σ (EuclideanSpace.single i 1) = EuclideanSpace.single (σ i) 1 := by
  ext k
  simp [RelIso.symm_apply_eq]

@[simp]
lemma permLinearMap_refl {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    permLinearMap (SimpleGraph.Iso.refl : Γ ≃g Γ) = LinearMap.id := by
  ext x k
  rfl

/-- `permLinearMap` is injective on graph automorphisms `Γ ≃g Γ`. -/
theorem permLinearMap_injective {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    Function.Injective (@permLinearMap n Γ) := by
  intro σ₁ σ₂ h
  ext i
  have hi := congrArg (fun T : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) =>
    (T (EuclideanSpace.single i 1)) (σ₁ i)) h
  simp only [permLinearMap_single, single_apply_eq, ↓reduceIte] at hi
  by_contra hne
  have hne' : σ₁ i ≠ σ₂ i := fun heq => hne (congrArg Fin.val heq)
  simp [hne'] at hi

/-- A graph automorphism `σ : Γ ≃g Γ` induces a nontrivial linear operator iff `σ` is nontrivial. -/
theorem permLinearMap_ne_id_iff {n : ℕ} {Γ : SimpleGraph (Fin n)} (σ : Γ ≃g Γ) :
    permLinearMap σ ≠ LinearMap.id ↔ σ ≠ SimpleGraph.Iso.refl := by
  rw [← permLinearMap_refl Γ]
  exact (permLinearMap_injective Γ).ne_iff

private lemma map_finset_sum_measure {ι α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : Measurable f) (s : Finset ι) (μ : ι → Measure α) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.map_add _ _ hf, ih]

/-- Every graph automorphism `σ : Γ ≃g Γ` induces a linear symmetry of `graphEncodingMeasure Γ`. -/
theorem permLinearMap_isLinearSymmetry {n : ℕ} (hn : 0 < n) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] (σ : Γ ≃g Γ) :
    have : NeZero n := ⟨hn.ne'⟩
    IsLinearSymmetry (graphEncodingMeasure Γ) (permLinearMap σ) := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [isLinearSymmetry_iff]
  have hmeas : Measurable (permLinearMap σ) :=
    (permLinearMap σ).continuous_of_finiteDimensional.measurable
  refine ⟨hmeas, ?_⟩
  rw [graphEncodingMeasure_def, Measure.map_smul,
    Measure.map_add _ _ hmeas, map_finset_sum_measure hmeas,
    map_finset_sum_measure hmeas]
  · congr 1
    congr 1
    · have hdir : ∀ i : Fin n,
          (Measure.dirac (EuclideanSpace.single i (1 : ℝ))).map (permLinearMap σ) =
            Measure.dirac (EuclideanSpace.single (σ i) 1) := by
        intro i
        rw [Measure.map_dirac' hmeas, permLinearMap_single]
      simp_rw [hdir]
      exact Equiv.sum_comp σ.toEquiv fun i => Measure.dirac (EuclideanSpace.single i 1)
    · have houter : ∀ i : Fin n,
          (∑ j : Fin n,
            if Γ.Adj i j then
              Measure.dirac (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
            else 0).map (permLinearMap σ) =
          ∑ j : Fin n,
            if Γ.Adj (σ i) j then
              Measure.dirac (EuclideanSpace.single (σ i) (1 : ℝ) + EuclideanSpace.single j 1)
            else 0 := by
        intro i
        rw [map_finset_sum_measure hmeas]
        have hinner : ∀ j : Fin n,
            (if Γ.Adj i j then
              Measure.dirac (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
            else 0).map (permLinearMap σ) =
            if Γ.Adj (σ i) (σ j) then
              Measure.dirac (EuclideanSpace.single (σ i) (1 : ℝ) + EuclideanSpace.single (σ j) 1)
            else 0 := by
          intro j
          by_cases hadj : Γ.Adj i j
          · have hadj' : Γ.Adj (σ i) (σ j) := σ.map_rel_iff.mpr hadj
            rw [ite_eq_left_iff.mpr (fun h => absurd hadj h),
              ite_eq_left_iff.mpr (fun h => absurd hadj' h),
              Measure.map_dirac' hmeas, map_add, permLinearMap_single, permLinearMap_single]
          · have hadj' : ¬ Γ.Adj (σ i) (σ j) := mt σ.map_rel_iff.mp hadj
            rw [ite_eq_right_iff.mpr (fun h => absurd h hadj),
              ite_eq_right_iff.mpr (fun h => absurd h hadj'), Measure.map_zero]
        simp_rw [hinner]
        exact Equiv.sum_comp σ.toEquiv fun j =>
          if Γ.Adj (σ i) j then
            Measure.dirac (EuclideanSpace.single (σ i) (1 : ℝ) + EuclideanSpace.single j 1)
          else 0
      simp_rw [houter]
      exact Equiv.sum_comp σ.toEquiv fun i => ∑ j : Fin n,
        if Γ.Adj i j then
          Measure.dirac (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j 1)
        else 0
  · exact hmeas.aemeasurable

/-- Forward direction of **Proposition 1** (`arXiv:2204.01213v1`, Section 3): `permLinearMap`
maps `Γ ≃g Γ` injectively into linear symmetries of `graphEncodingMeasure Γ`, preserving
nontriviality. -/
theorem graphIso_to_linearSymmetry {n : ℕ} (hn : 0 < n) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] :
    have : NeZero n := ⟨hn.ne'⟩
    (∀ σ : Γ ≃g Γ, IsLinearSymmetry (graphEncodingMeasure Γ) (permLinearMap σ)) ∧
      Function.Injective (@permLinearMap n Γ) ∧
      (∀ σ : Γ ≃g Γ, permLinearMap σ ≠ LinearMap.id ↔ σ ≠ SimpleGraph.Iso.refl) :=
  ⟨permLinearMap_isLinearSymmetry hn Γ, permLinearMap_injective Γ, fun σ =>
    permLinearMap_ne_id_iff σ⟩

private lemma linearSymmetry_bijective {n : ℕ} (hn : 0 < n) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : have : NeZero n := ⟨hn.ne'⟩
      IsLinearSymmetry (graphEncodingMeasure Γ) A) :
    Function.Bijective A := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [isLinearSymmetry_iff] at hA
  have hZ : (0 : ℝ) < (n + 2 * Γ.edgeFinset.card : ℝ) := by positivity
  have hrange_meas : MeasurableSet (Set.range A) :=
    (Submodule.isClosed_of_finiteDimensional (LinearMap.range A)).measurableSet
  have hrange_prob : (graphEncodingMeasure Γ) (Set.range A) = 1 := by
    calc
      (graphEncodingMeasure Γ) (Set.range A)
          = ((graphEncodingMeasure Γ).map A) (Set.range A) := by rw [hA.map_eq]
      _ = (graphEncodingMeasure Γ) (A ⁻¹' Set.range A) :=
            Measure.map_apply A.continuous_of_finiteDimensional.measurable hrange_meas
      _ = (graphEncodingMeasure Γ) Set.univ := by
            congr 1
            ext x
            simp
      _ = 1 := measure_univ
  have hbasis_mem : ∀ i : Fin n, EuclideanSpace.single i (1 : ℝ) ∈ LinearMap.range A := by
    intro i
    by_contra hnot
    have hsub : Set.range A ⊆ ({EuclideanSpace.single i (1 : ℝ)} : Set _)ᶜ := by
      intro y hy hyeq
      rw [Set.mem_singleton_iff] at hyeq
      rw [hyeq] at hy
      exact hnot hy
    have hle : (graphEncodingMeasure Γ) (Set.range A) ≤
        (graphEncodingMeasure Γ) ({EuclideanSpace.single i (1 : ℝ)} : Set _)ᶜ :=
      measure_mono hsub
    rw [hrange_prob, prob_compl_eq_one_sub (measurableSet_singleton _),
      graphEncodingMeasure_singleton_basis] at hle
    have hpos : (0 : ENNReal) < ENNReal.ofReal ((n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) :=
      ENNReal.ofReal_pos.mpr (inv_pos.mpr hZ)
    have hlt : 1 - ENNReal.ofReal ((n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) < 1 :=
      ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
    exact not_lt_of_ge hle hlt
  have hsurj : Function.Surjective A := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro x _
    have hx : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    rw [hx]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbasis_mem i)
  exact ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

private lemma linearSymmetry_measure_singleton {n : ℕ} (hn : 0 < n) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : have : NeZero n := ⟨hn.ne'⟩
      IsLinearSymmetry (graphEncodingMeasure Γ) A)
    (hA_inj : Function.Injective A) (x : EuclideanSpace ℝ (Fin n)) :
    (graphEncodingMeasure Γ) {A x} = (graphEncodingMeasure Γ) {x} := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [isLinearSymmetry_iff] at hA
  have hpre : A ⁻¹' {A x} = {x} := by
    ext y
    simp [hA_inj.eq_iff]
  calc
    (graphEncodingMeasure Γ) {A x}
        = ((graphEncodingMeasure Γ).map A) {A x} := by rw [hA.map_eq]
    _ = (graphEncodingMeasure Γ) (A ⁻¹' {A x}) :=
          Measure.map_apply A.continuous_of_finiteDimensional.measurable (measurableSet_singleton _)
    _ = (graphEncodingMeasure Γ) {x} := by rw [hpre]

/-- Reverse direction of **Proposition 1** (`arXiv:2204.01213v1`, Section 3): every linear symmetry
`A` of `graphEncodingMeasure Γ` equals `permLinearMap σ` for a unique graph automorphism
`σ : Γ ≃g Γ`. -/
theorem linearSymmetry_to_graphIso {n : ℕ} (hn : 0 < n) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] {A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : have : NeZero n := ⟨hn.ne'⟩
      IsLinearSymmetry (graphEncodingMeasure Γ) A) :
    ∃! σ : Γ ≃g Γ, permLinearMap σ = A := by
  have hZ : (0 : ℝ) < (n + 2 * Γ.edgeFinset.card : ℝ) := by positivity
  have hZinv_pos : (0 : ℝ) < (n + 2 * Γ.edgeFinset.card : ℝ)⁻¹ := inv_pos.mpr hZ
  have hA_inj : Function.Injective A := (linearSymmetry_bijective hn Γ hA).1
  have hmap_basis : ∀ i : Fin n, ∃ k : Fin n,
      A (EuclideanSpace.single i 1) = EuclideanSpace.single k 1 := by
    intro i
    have hm : (graphEncodingMeasure Γ) {A (EuclideanSpace.single i 1)} =
        ENNReal.ofReal ((n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) := by
      rw [linearSymmetry_measure_singleton hn Γ hA hA_inj, graphEncodingMeasure_singleton_basis]
    by_contra hno
    push Not at hno
    have hnot_edge : ∀ p q : Fin n, Γ.Adj p q →
        A (EuclideanSpace.single i 1) ≠
          EuclideanSpace.single p 1 + EuclideanSpace.single q 1 := by
      intro p q hadj heq
      have hmeas_edge := graphEncodingMeasure_singleton_edge Γ (Γ.ne_of_adj hadj)
      rw [← heq, ite_eq_left_iff.mpr (fun h => absurd hadj h), hm] at hmeas_edge
      have hscalar := (ENNReal.ofReal_eq_ofReal_iff hZinv_pos.le
        (mul_nonneg zero_le_two hZinv_pos.le)).mp hmeas_edge
      linarith
    have hzero := graphEncodingMeasure_singleton_other Γ hno hnot_edge
    rw [hm] at hzero
    exact (ENNReal.ofReal_pos.mpr hZinv_pos).ne' hzero
  let f : Fin n → Fin n := fun i => Classical.choose (hmap_basis i)
  have hf : ∀ i : Fin n, A (EuclideanSpace.single i 1) = EuclideanSpace.single (f i) 1 :=
    fun i => Classical.choose_spec (hmap_basis i)
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ heq
    have h1 : A (EuclideanSpace.single i₁ 1) = A (EuclideanSpace.single i₂ 1) := by
      rw [hf i₁, hf i₂, heq]
    have h2 : EuclideanSpace.single i₁ (1 : ℝ) = EuclideanSpace.single i₂ 1 := hA_inj h1
    by_contra hne
    exact single_ne_single hne h2
  let σ₀ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hσ₀ : ∀ i : Fin n, A (EuclideanSpace.single i 1) = EuclideanSpace.single (σ₀ i) 1 := hf
  have hσ₀_adj : ∀ i j : Fin n, Γ.Adj i j → Γ.Adj (σ₀ i) (σ₀ j) := by
    intro i j hadj
    have hij : i ≠ j := Γ.ne_of_adj hadj
    have hσij : σ₀ i ≠ σ₀ j := σ₀.injective.ne hij
    have hm1 : (graphEncodingMeasure Γ)
        {A (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)} =
        ENNReal.ofReal (2 * (n + 2 * Γ.edgeFinset.card : ℝ)⁻¹) := by
      rw [linearSymmetry_measure_singleton hn Γ hA hA_inj,
        graphEncodingMeasure_singleton_edge Γ hij, ite_eq_left_iff.mpr (fun h => absurd hadj h)]
    have hm2 : (graphEncodingMeasure Γ)
        {A (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)} =
        if Γ.Adj (σ₀ i) (σ₀ j) then
          ENNReal.ofReal (2 * (n + 2 * Γ.edgeFinset.card : ℝ)⁻¹)
        else 0 := by
      rw [map_add, hσ₀ i, hσ₀ j, graphEncodingMeasure_singleton_edge Γ hσij]
    rw [hm1] at hm2
    by_contra hnot_adj
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnot_adj)] at hm2
    exact (ENNReal.ofReal_pos.mpr (mul_pos zero_lt_two hZinv_pos)).ne' hm2
  have hm_pos : 0 < orderOf σ₀ := orderOf_pos σ₀
  have hm_pow : σ₀ ^ orderOf σ₀ = 1 := pow_orderOf_eq_one σ₀
  have hσ₀_pow_adj : ∀ (k : ℕ) (i j : Fin n), Γ.Adj i j → Γ.Adj ((σ₀ ^ k) i) ((σ₀ ^ k) j) := by
    intro k
    induction k with
    | zero => intro i j h; exact h
    | succ k ih =>
      intro i j h
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hσ₀_adj _ _ (ih i j h)
  have hσ₀_iff : ∀ {i j : Fin n}, Γ.Adj (σ₀ i) (σ₀ j) ↔ Γ.Adj i j := by
    intro i j
    refine ⟨fun hadj => ?_, hσ₀_adj i j⟩
    have hpow := hσ₀_pow_adj (orderOf σ₀ - 1) (σ₀ i) (σ₀ j) hadj
    have hreduce : ∀ x : Fin n, (σ₀ ^ (orderOf σ₀ - 1)) (σ₀ x) = x := by
      intro x
      rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hm_pos, hm_pow,
        Equiv.Perm.one_apply]
    rwa [hreduce i, hreduce j] at hpow
  let σ : Γ ≃g Γ := { toEquiv := σ₀, map_rel_iff' := hσ₀_iff }
  have hσA : permLinearMap σ = A := by
    ext x k
    have hx : x = ∑ i : Fin n, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext r
      simp [Pi.single_apply]
    have hA_eq : A x = permLinearMap σ x := by
      conv_lhs => rw [hx]
      conv_rhs => rw [hx]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, permLinearMap_single]
      exact congrArg (fun v => x i • v) (hσ₀ i)
    exact congrArg (fun v : EuclideanSpace ℝ (Fin n) => v k) hA_eq.symm
  exact ⟨σ, hσA, fun τ hτ => permLinearMap_injective Γ (hτ.trans hσA.symm)⟩

/-- **Proposition 1** (`arXiv:2204.01213v1`, Section 3): A simple graph
`Γ` on `n > 0` vertices admits a nontrivial graph automorphism if and only if the induced
probability distribution `graphEncodingMeasure Γ` on `ℝ^n` admits a nontrivial linear symmetry. -/
theorem prop_intractability_reduction {n : ℕ} (hn : 0 < n) (Γ : SimpleGraph (Fin n))
    [DecidableRel Γ.Adj] :
    have : NeZero n := ⟨hn.ne'⟩
    (∃ σ : Γ ≃g Γ, σ ≠ SimpleGraph.Iso.refl) ↔
      (∃ A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
        IsLinearSymmetry (graphEncodingMeasure Γ) A ∧ A ≠ LinearMap.id) := by
  have : NeZero n := ⟨hn.ne'⟩
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨permLinearMap σ, permLinearMap_isLinearSymmetry hn Γ σ,
      (permLinearMap_ne_id_iff σ).mpr hσ⟩
  · rintro ⟨A, hA, hAne⟩
    obtain ⟨σ, hσA, _⟩ := linearSymmetry_to_graphIso hn Γ hA
    refine ⟨σ, (permLinearMap_ne_id_iff σ).mp ?_⟩
    rwa [hσA]

end GraphAutomorphismReduction

end Papers.arxiv_2204_01213
