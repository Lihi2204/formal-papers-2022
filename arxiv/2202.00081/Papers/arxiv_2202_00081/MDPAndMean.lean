module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.Operator

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Return-Pair Encodings, Dimension-One Reduction, and Ordinary Bellman Equations

This module formalizes the state and state-action return pair encodings, the $d = 1$ reduction
of the simplified distributional Bellman operator, continuity of the state and state-action
distributional Bellman operators, and the ordinary Bellman equations for expected returns from
Sections 1.1 and 1.2 of Julian Gerstenberg, Ralph Neininger, and Denis Spiegel,
*On solutions of the distributional Bellman equation* (`arXiv:2202.00081v3`).

## Main declarations

- `Papers.arxiv_2202_00081.stateReturnPairLaw`,
  `Papers.arxiv_2202_00081.bellmanOp_stateReturnPairLaw`,
  `Papers.arxiv_2202_00081.stateBellmanOp_fixedPoint_iff_stateReturnPairLaw`.
- `Papers.arxiv_2202_00081.stateActionReturnPairLaw`,
  `Papers.arxiv_2202_00081.bellmanOp_stateActionReturnPairLaw`,
  `Papers.arxiv_2202_00081.stateActionBellmanOp_fixedPoint_iff_stateActionReturnPairLaw`.
- `Papers.arxiv_2202_00081.continuous_stateBellmanOp`,
  `Papers.arxiv_2202_00081.continuous_stateBellmanOp_apply`,
  `Papers.arxiv_2202_00081.continuous_stateActionBellmanOp`,
  `Papers.arxiv_2202_00081.continuous_stateActionBellmanOp_apply`.
- `Papers.arxiv_2202_00081.bellmanOp_one_eq_prod_map`,
  `Papers.arxiv_2202_00081.toMeasure_bellmanOp_one_eq_conv`,
  `Papers.arxiv_2202_00081.bellmanOp_one_eq_law_of_indep`,
  `Papers.arxiv_2202_00081.fixedPoint_one_iff`.
- `Papers.arxiv_2202_00081.expectedReward`,
  `Papers.arxiv_2202_00081.nextStateProb`,
  `Papers.arxiv_2202_00081.integral_id_bellmanOp`,
  `Papers.arxiv_2202_00081.stateValue_bellmanEq_of_fixedPoint`,
  `Papers.arxiv_2202_00081.stateActionValue_bellmanEq_of_fixedPoint`,
  `Papers.arxiv_2202_00081.coupled_value_bellmanEq_of_coupled_fixedPoint`.

## Source correspondence

- Section 1.1 (`arXiv:2202.00081v3`): `expectedReward` and `nextStateProb`
  (`eq:mdp-reduced`), `stateValue_bellmanEq_of_fixedPoint`,
  `stateActionValue_bellmanEq_of_fixedPoint`, and
  `coupled_value_bellmanEq_of_coupled_fixedPoint` (`eq:value`, `eq:be`).
- Section 1.2 (`arXiv:2202.00081v3`): `stateReturnPairLaw` (`example:statereturn`),
  `stateActionReturnPairLaw`, and `bellmanOp_one_eq_law_of_indep` (`eq:d=1`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2202_00081

/-! ### 3a. Examples: State Return, State-Action Return, and `d = 1` Reduction -/

section ExamplesAndDimOne

section MDPPairLaws

variable {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

lemma measurable_stateActionReturn_inner (π : Policy S A)
    (e : S × A ≃ Fin (Fintype.card (S × A))) :
    Measurable (fun q : S × ℝ ↦ (π q.1 : Measure A).map (fun a' ↦ (q.2, e (q.1, a')))) := by
  classical
  refine Measure.measurable_of_measurable_coe _ fun U hU ↦ ?_
  have h_eq : (fun q : S × ℝ ↦ ((π q.1 : Measure A).map (fun a' ↦ (q.2, e (q.1, a')))) U) =
      fun q : S × ℝ ↦ ∑ a' : A, (π q.1 {a'} : ℝ≥0∞) * U.indicator 1 (q.2, e (q.1, a')) := by
    ext q
    rw [Measure.map_apply Measurable.of_discrete hU,
      ← lintegral_indicator_one
        ((Measurable.of_discrete : Measurable fun a' ↦ (q.2, e (q.1, a'))) hU),
      measure_fintype_eq_sum_dirac (π q.1 : Measure A), ← Measure.sum_fintype,
      lintegral_sum_measure, tsum_fintype]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ (by fun_prop)]
    simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply,
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [h_eq]
  refine Finset.measurable_fun_sum Finset.univ fun a' _ ↦ Measurable.mul ?_ ?_
  · exact (ENNReal.continuous_coe.measurable.comp
      (Measurable.of_discrete : Measurable fun s' : S ↦ π s' {a'})).comp measurable_fst
  · exact (measurable_one.indicator hU).comp
      (measurable_snd.prodMk ((Measurable.of_discrete : Measurable fun s' : S ↦ e (s', a')).comp
        measurable_fst))

/-- Marginal pair laws on `Fin (Fintype.card S)` encoding the state return distributional Bellman
operator of `(ρ, π)`. -/
noncomputable def stateReturnPairLaw (ρ : MDP S A) (π : Policy S A) :
    Fin (Fintype.card S) → ProbabilityMeasure (ℝ × Fin (Fintype.card S)) :=
  fun i ↦ ⟨(π ((Fintype.equivFin S).symm i) : Measure A).bind fun a ↦
      (ρ ((Fintype.equivFin S).symm i) a : Measure (S × ℝ)).map
        (fun q : S × ℝ ↦ (q.2, Fintype.equivFin S q.1)),
    isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable
      (ae_of_all _ fun a ↦ ((ρ ((Fintype.equivFin S).symm i) a).map
        (fun q : S × ℝ ↦ (q.2, Fintype.equivFin S q.1))).prop)⟩

omit [MeasurableSingletonClass S] in
/-- Definitional unfolding of `stateReturnPairLaw`. -/
lemma stateReturnPairLaw_def (ρ : MDP S A) (π : Policy S A) (i : Fin (Fintype.card S)) :
    (stateReturnPairLaw ρ π i : Measure (ℝ × Fin (Fintype.card S))) =
      (π ((Fintype.equivFin S).symm i) : Measure A).bind fun a ↦
        (ρ ((Fintype.equivFin S).symm i) a : Measure (S × ℝ)).map
          (fun q : S × ℝ ↦ (q.2, Fintype.equivFin S q.1)) := rfl

/-- Evaluation of `stateReturnPairLaw ρ π i` on a rectangle `B ×ˢ {j}`. -/
lemma stateReturnPairLaw_apply (ρ : MDP S A) (π : Policy S A)
    (i j : Fin (Fintype.card S)) {B : Set ℝ} (hB : MeasurableSet B) :
    (stateReturnPairLaw ρ π i : Measure (ℝ × Fin (Fintype.card S))) (B ×ˢ {j}) =
      ∑ a : A, (π ((Fintype.equivFin S).symm i) {a} : ℝ≥0∞) *
        (ρ ((Fintype.equivFin S).symm i) a : Measure (S × ℝ))
          ({(Fintype.equivFin S).symm j} ×ˢ B) := by
  let e := Fintype.equivFin S
  have hmap : Measurable (fun q : S × ℝ ↦ (q.2, e q.1)) :=
    measurable_snd.prodMk ((Measurable.of_discrete : Measurable e).comp measurable_fst)
  rw [stateReturnPairLaw_def, bind_fintype_eq_sum, ← Measure.sum_fintype,
    Measure.sum_apply _ (hB.prod (measurableSet_singleton j)), tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.map_apply hmap (hB.prod (measurableSet_singleton j))]
  have hset : (fun q : S × ℝ ↦ (q.2, e q.1)) ⁻¹' (B ×ˢ {j}) = {e.symm j} ×ˢ B := by
    ext ⟨s', r⟩; simp [e, e.eq_symm_apply, and_comm]
  rw [hset]; dsimp only [e]; simp [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]

/-- Conjugacy between `bellmanOp γ (stateReturnPairLaw ρ π)` and `stateBellmanOp ρ π γ`. -/
theorem bellmanOp_stateReturnPairLaw (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S → ProbabilityMeasure ℝ) (s : S) :
    bellmanOp γ (stateReturnPairLaw ρ π) (η ∘ (Fintype.equivFin S).symm)
        (Fintype.equivFin S s) = stateBellmanOp ρ π γ η s := by
  let e := Fintype.equivFin S
  have hmap : Measurable (fun q : S × ℝ ↦ (q.2, e q.1)) :=
    measurable_snd.prodMk ((Measurable.of_discrete : Measurable e).comp measurable_fst)
  apply ProbabilityMeasure.toMeasure_injective; ext B hB
  rw [bellmanOp_apply_eq_lintegral_pairLaw γ (stateReturnPairLaw ρ π) (η ∘ e.symm) (e s) hB,
    stateBellmanOp_apply_measurableSet ρ π γ η s hB, tsum_fintype, stateReturnPairLaw_def,
    bind_fintype_eq_sum, ← Measure.sum_fintype, lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, e.symm_apply_apply, lintegral_map _ hmap]
  · simp [e]
  · dsimp only [Function.comp_apply]
    have hcomp : (fun p : ℝ × Fin (Fintype.card S) ↦
        (affinePushforward p.1 γ (η (e.symm p.2)) : Measure ℝ) B) =
        (fun q : Fin (Fintype.card S) × ℝ ↦
          (affinePushforward q.2 γ (η (e.symm q.1)) : Measure ℝ) B) ∘ Prod.swap := rfl
    rw [hcomp]
    exact ((Measure.measurable_coe hB).comp
      (measurable_prod_toMeasure_affinePushforward γ (η ∘ e.symm))).comp measurable_swap

/-- Fixed-point equivalence between `stateBellmanOp ρ π γ` and
`bellmanOp γ (stateReturnPairLaw ρ π)`. -/
theorem stateBellmanOp_fixedPoint_iff_stateReturnPairLaw (ρ : MDP S A) (π : Policy S A)
    (γ : ℝ) (η : S → ProbabilityMeasure ℝ) :
    stateBellmanOp ρ π γ η = η ↔
      bellmanOp γ (stateReturnPairLaw ρ π) (η ∘ (Fintype.equivFin S).symm) =
        η ∘ (Fintype.equivFin S).symm := by
  let e := Fintype.equivFin S
  constructor
  · intro hfix; ext1 i; simpa [e] using
      (bellmanOp_stateReturnPairLaw ρ π γ η (e.symm i)).trans (congrFun hfix (e.symm i))
  · intro hfix; ext1 s; have hs := congrFun hfix (e s)
    dsimp only [Function.comp_apply, e] at hs; rw [Equiv.symm_apply_apply] at hs
    exact (bellmanOp_stateReturnPairLaw ρ π γ η s).symm.trans hs

/-- Marginal pair laws on `Fin (Fintype.card (S × A))` encoding the state-action return
distributional Bellman operator of `(ρ, π)`. -/
noncomputable def stateActionReturnPairLaw (ρ : MDP S A) (π : Policy S A) :
    Fin (Fintype.card (S × A)) → ProbabilityMeasure (ℝ × Fin (Fintype.card (S × A))) :=
  fun i ↦ ⟨(ρ ((Fintype.equivFin (S × A)).symm i).1
      ((Fintype.equivFin (S × A)).symm i).2 : Measure (S × ℝ)).bind fun q ↦
      (π q.1 : Measure A).map (fun a' ↦ (q.2, Fintype.equivFin (S × A) (q.1, a'))),
    isProbabilityMeasure_bind
      (measurable_stateActionReturn_inner π (Fintype.equivFin (S × A))).aemeasurable
      (ae_of_all _ fun q ↦ ((π q.1).map (fun a' ↦ (q.2, Fintype.equivFin (S × A) (q.1, a')))).prop)⟩

/-- Definitional unfolding of `stateActionReturnPairLaw`. -/
lemma stateActionReturnPairLaw_def (ρ : MDP S A) (π : Policy S A)
    (i : Fin (Fintype.card (S × A))) :
    (stateActionReturnPairLaw ρ π i : Measure (ℝ × Fin (Fintype.card (S × A)))) =
      (ρ ((Fintype.equivFin (S × A)).symm i).1
        ((Fintype.equivFin (S × A)).symm i).2 : Measure (S × ℝ)).bind fun q ↦
        (π q.1 : Measure A).map (fun a' ↦ (q.2, Fintype.equivFin (S × A) (q.1, a'))) := rfl

/-- Evaluation of `stateActionReturnPairLaw ρ π i` on a rectangle `B ×ˢ {j}`. -/
lemma stateActionReturnPairLaw_apply (ρ : MDP S A) (π : Policy S A)
    (i j : Fin (Fintype.card (S × A))) {B : Set ℝ} (hB : MeasurableSet B) :
    (stateActionReturnPairLaw ρ π i : Measure (ℝ × Fin (Fintype.card (S × A)))) (B ×ˢ {j}) =
      (ρ ((Fintype.equivFin (S × A)).symm i).1
          ((Fintype.equivFin (S × A)).symm i).2 : Measure (S × ℝ))
          ({((Fintype.equivFin (S × A)).symm j).1} ×ˢ B) *
        (π ((Fintype.equivFin (S × A)).symm j).1
          {((Fintype.equivFin (S × A)).symm j).2} : ℝ≥0∞) := by
  let e := Fintype.equivFin (S × A); rcases h_ej : e.symm j with ⟨s', a'⟩
  have hj : j = e (s', a') := by rw [← h_ej, Equiv.apply_symm_apply]
  rw [stateActionReturnPairLaw_def, Measure.bind_apply (hB.prod (measurableSet_singleton j))
    (measurable_stateActionReturn_inner π e).aemeasurable]
  have h_integrand : (fun q : S × ℝ ↦
      ((π q.1 : Measure A).map (fun a'' ↦ (q.2, e (q.1, a'')))) (B ×ˢ {j})) =
      Set.indicator ({s'} ×ˢ B) (fun _ ↦ (π s' {a'} : ℝ≥0∞)) := by
    ext ⟨q1, q2⟩
    rw [Measure.map_apply Measurable.of_discrete (hB.prod (measurableSet_singleton j))]
    by_cases hmem : (q1, q2) ∈ ({s'} ×ˢ B : Set (S × ℝ))
    · simp only [Set.mem_prod, Set.mem_singleton_iff] at hmem; rcases hmem with ⟨rfl, hq2⟩
      rw [Set.indicator_of_mem (by simp [hq2])]
      have hpre : (fun a'' : A ↦ (q2, e (q1, a''))) ⁻¹' (B ×ˢ {j}) = {a'} := by
        ext a''; simp [hq2, hj, e.apply_eq_iff_eq]
      rw [hpre, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
    · rw [Set.indicator_of_notMem hmem]
      have hemp : (fun a'' : A ↦ (q2, e (q1, a''))) ⁻¹' (B ×ˢ {j}) = ∅ := by
        ext a''; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hq2 heq; apply hmem
        exact ⟨(Prod.ext_iff.mp (e.injective (heq.trans hj))).1, hq2⟩
      simp [hemp]
  rw [h_integrand, lintegral_indicator (measurableSet_singleton s' |>.prod hB),
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]

/-- Conjugacy between `bellmanOp γ (stateActionReturnPairLaw ρ π)` and
`stateActionBellmanOp ρ π γ`. -/
theorem bellmanOp_stateActionReturnPairLaw (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S × A → ProbabilityMeasure ℝ) (p : S × A) :
    bellmanOp γ (stateActionReturnPairLaw ρ π) (η ∘ (Fintype.equivFin (S × A)).symm)
        (Fintype.equivFin (S × A) p) = stateActionBellmanOp ρ π γ η p := by
  let e := Fintype.equivFin (S × A); obtain ⟨s, a⟩ := p
  apply ProbabilityMeasure.toMeasure_injective; ext B hB
  rw [bellmanOp_apply_eq_lintegral_pairLaw γ (stateActionReturnPairLaw ρ π)
      (η ∘ e.symm) (e (s, a)) hB, stateActionBellmanOp_apply_measurableSet ρ π γ η s a hB]
  simp_rw [tsum_fintype]
  have hmeas_int : Measurable (fun u : ℝ × Fin (Fintype.card (S × A)) ↦
      (affinePushforward u.1 γ (η ((Fintype.equivFin (S × A)).symm u.2)) : Measure ℝ) B) := by
    have hcomp : (fun u : ℝ × Fin (Fintype.card (S × A)) ↦
        (affinePushforward u.1 γ (η (e.symm u.2)) : Measure ℝ) B) =
        (fun v : Fin (Fintype.card (S × A)) × ℝ ↦
          (affinePushforward v.2 γ (η (e.symm v.1)) : Measure ℝ) B) ∘ Prod.swap := rfl
    change Measurable ((fun v : Fin (Fintype.card (S × A)) × ℝ ↦
      (affinePushforward v.2 γ (η (e.symm v.1)) : Measure ℝ) B) ∘ Prod.swap)
    exact ((Measure.measurable_coe hB).comp
      (measurable_prod_toMeasure_affinePushforward γ (η ∘ e.symm))).comp measurable_swap
  rw [stateActionReturnPairLaw_def]; dsimp only [e, Function.comp_apply] at hmeas_int ⊢
  rw [Equiv.symm_apply_apply]; dsimp only
  rw [Measure.lintegral_bind
    (measurable_stateActionReturn_inner π (Fintype.equivFin (S × A))).aemeasurable
    hmeas_int.aemeasurable]
  refine lintegral_congr fun q ↦ ?_
  rw [lintegral_map hmeas_int Measurable.of_discrete,
    measure_fintype_eq_sum_dirac (π q.1 : Measure A), ← Measure.sum_fintype,
    lintegral_sum_measure, tsum_fintype]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ Measurable.of_discrete]; simp

/-- Fixed-point equivalence between `stateActionBellmanOp ρ π γ` and
`bellmanOp γ (stateActionReturnPairLaw ρ π)`. -/
theorem stateActionBellmanOp_fixedPoint_iff_stateActionReturnPairLaw (ρ : MDP S A)
    (π : Policy S A) (γ : ℝ) (η : S × A → ProbabilityMeasure ℝ) :
    stateActionBellmanOp ρ π γ η = η ↔
      bellmanOp γ (stateActionReturnPairLaw ρ π) (η ∘ (Fintype.equivFin (S × A)).symm) =
        η ∘ (Fintype.equivFin (S × A)).symm := by
  let e := Fintype.equivFin (S × A)
  constructor
  · intro hfix; ext1 i; simpa [e] using
      (bellmanOp_stateActionReturnPairLaw ρ π γ η (e.symm i)).trans (congrFun hfix (e.symm i))
  · intro hfix; ext1 p; have hp := congrFun hfix (e p)
    dsimp only [Function.comp_apply, e] at hp; rw [Equiv.symm_apply_apply] at hp
    exact (bellmanOp_stateActionReturnPairLaw ρ π γ η p).symm.trans hp

end MDPPairLaws

section ContinuityStateAndAction

variable {S A : Type*} [Finite S] [Finite A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- Componentwise continuity of `stateBellmanOp` in the topology of weak convergence. -/
theorem continuous_stateBellmanOp_apply (ρ : MDP S A) (π : Policy S A) (γ : ℝ) (s : S) :
    Continuous (fun η : S → ProbabilityMeasure ℝ ↦ stateBellmanOp ρ π γ η s) := by
  obtain ⟨_⟩ := nonempty_fintype S; obtain ⟨_⟩ := nonempty_fintype A
  have h_eq : (fun η : S → ProbabilityMeasure ℝ ↦ stateBellmanOp ρ π γ η s) =
      fun η ↦ bellmanOp γ (stateReturnPairLaw ρ π)
        (η ∘ (Fintype.equivFin S).symm) (Fintype.equivFin S s) :=
    funext fun η ↦ (bellmanOp_stateReturnPairLaw ρ π γ η s).symm
  rw [h_eq]
  exact (continuous_bellmanOp_apply γ (stateReturnPairLaw ρ π) (Fintype.equivFin S s)).comp
    (continuous_pi fun i ↦ continuous_apply ((Fintype.equivFin S).symm i))

/-- Continuity of `stateBellmanOp ρ π γ` on `S → ProbabilityMeasure ℝ` in the topology of weak
convergence. -/
theorem continuous_stateBellmanOp (ρ : MDP S A) (π : Policy S A) (γ : ℝ) :
    Continuous (stateBellmanOp ρ π γ) :=
  continuous_pi fun s ↦ continuous_stateBellmanOp_apply ρ π γ s

/-- Componentwise continuity of `stateActionBellmanOp` in the topology of weak convergence. -/
theorem continuous_stateActionBellmanOp_apply (ρ : MDP S A) (π : Policy S A) (γ : ℝ) (p : S × A) :
    Continuous (fun η : S × A → ProbabilityMeasure ℝ ↦ stateActionBellmanOp ρ π γ η p) := by
  obtain ⟨_⟩ := nonempty_fintype S; obtain ⟨_⟩ := nonempty_fintype A
  have h_eq : (fun η : S × A → ProbabilityMeasure ℝ ↦ stateActionBellmanOp ρ π γ η p) =
      fun η ↦ bellmanOp γ (stateActionReturnPairLaw ρ π)
        (η ∘ (Fintype.equivFin (S × A)).symm) (Fintype.equivFin (S × A) p) :=
    funext fun η ↦ (bellmanOp_stateActionReturnPairLaw ρ π γ η p).symm
  rw [h_eq]; exact (continuous_bellmanOp_apply γ (stateActionReturnPairLaw ρ π)
    (Fintype.equivFin (S × A) p)).comp
    (continuous_pi fun i ↦ continuous_apply ((Fintype.equivFin (S × A)).symm i))

/-- Continuity of `stateActionBellmanOp ρ π γ` on `S × A → ProbabilityMeasure ℝ` in the topology
of weak convergence. -/
theorem continuous_stateActionBellmanOp (ρ : MDP S A) (π : Policy S A) (γ : ℝ) :
    Continuous (stateActionBellmanOp ρ π γ) :=
  continuous_pi fun p ↦ continuous_stateActionBellmanOp_apply ρ π γ p

end ContinuityStateAndAction

/-- Specialization of `bellmanOp` to `d = 1`: `bellmanOp γ pairLaw η 0` is the pushforward of
`(pairLaw 0).map Prod.fst × (η 0)` under `(r, g) ↦ γ * g + r`. -/
theorem bellmanOp_one_eq_prod_map (γ : ℝ)
    (pairLaw : Fin 1 → ProbabilityMeasure (ℝ × Fin 1)) (η : Fin 1 → ProbabilityMeasure ℝ) :
    bellmanOp γ pairLaw η 0 =
      (((pairLaw 0).map Prod.fst).prod (η 0)).map (fun p : ℝ × ℝ ↦ γ * p.2 + p.1) := by
  apply ProbabilityMeasure.toMeasure_injective; ext B hB
  rw [bellmanOp_apply_eq_lintegral_pairLaw γ pairLaw η 0 hB, ProbabilityMeasure.toMeasure_map,
    ProbabilityMeasure.toMeasure_prod, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (by fun_prop) hB,
    Measure.prod_apply ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ γ * p.2 + p.1) hB),
    lintegral_map _ measurable_fst]
  · refine lintegral_congr fun p ↦ ?_
    rw [Subsingleton.elim p.2 0, affinePushforward_toMeasure_apply _ _ _ hB]
    congr 1; ext x; simp [add_comm]
  · exact measurable_measure_prodMk_left
      ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ γ * p.2 + p.1) hB)

/-- Measure-convolution form of the `d = 1` specialization: `bellmanOp γ pairLaw η 0` is the
convolution of `(pairLaw 0).map Prod.fst` and `(η 0).map (fun x ↦ γ * x)`. -/
theorem toMeasure_bellmanOp_one_eq_conv (γ : ℝ)
    (pairLaw : Fin 1 → ProbabilityMeasure (ℝ × Fin 1)) (η : Fin 1 → ProbabilityMeasure ℝ) :
    (bellmanOp γ pairLaw η 0 : Measure ℝ) =
      ((pairLaw 0 : Measure (ℝ × Fin 1)).map Prod.fst) ∗
        ((η 0 : Measure ℝ).map (fun x ↦ γ * x)) := by
  rw [congrArg ProbabilityMeasure.toMeasure (bellmanOp_one_eq_prod_map γ pairLaw η),
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_map, Measure.conv]
  conv_rhs =>
    rw [← Measure.map_id (μ := (pairLaw 0 : Measure (ℝ × Fin 1)).map Prod.fst),
      Measure.map_prod_map ((pairLaw 0 : Measure (ℝ × Fin 1)).map Prod.fst) (η 0 : Measure ℝ)
        measurable_id (by fun_prop : Measurable fun x : ℝ ↦ γ * x),
      Measure.map_map (by fun_prop)
        (measurable_id.prodMap (by fun_prop : Measurable fun x : ℝ ↦ γ * x))]
  congr 1; ext ⟨r, x⟩; simp [add_comm]

/-- Random-variable form of the `d = 1` specialization: for independent `R` with law
`(pairLaw 0).map Prod.fst` and `G` with law `η 0`, `γ * G + R` has law `bellmanOp γ pairLaw η 0`. -/
theorem bellmanOp_one_eq_law_of_indep (γ : ℝ)
    (pairLaw : Fin 1 → ProbabilityMeasure (ℝ × Fin 1)) (η : Fin 1 → ProbabilityMeasure ℝ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (R G : Ω → ℝ)
    (hR : HasLaw R ((pairLaw 0 : Measure (ℝ × Fin 1)).map Prod.fst) P)
    (hG : HasLaw G (η 0 : Measure ℝ) P) (hind : IndepFun R G P) :
    P.map (fun ω ↦ γ * G ω + R ω) = (bellmanOp γ pairLaw η 0 : Measure ℝ) := by
  rw [congrArg ProbabilityMeasure.toMeasure (bellmanOp_one_eq_prod_map γ pairLaw η),
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_map]
  have h_comp : (fun ω ↦ γ * G ω + R ω) =
      (fun p : ℝ × ℝ ↦ γ * p.2 + p.1) ∘ (fun ω ↦ (R ω, G ω)) := rfl
  rw [h_comp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      (hR.aemeasurable.prodMk hG.aemeasurable),
    hind.map_prod_eq_prod_map_map hR.aemeasurable hG.aemeasurable, hR.map_eq, hG.map_eq]

/-- Fixed-point equation `bellmanOp γ pairLaw η = η` in dimension `d = 1`. -/
theorem fixedPoint_one_iff (γ : ℝ)
    (pairLaw : Fin 1 → ProbabilityMeasure (ℝ × Fin 1)) (η : Fin 1 → ProbabilityMeasure ℝ) :
    bellmanOp γ pairLaw η = η ↔
      (((pairLaw 0).map Prod.fst).prod (η 0)).map (fun p : ℝ × ℝ ↦ γ * p.2 + p.1) = η 0 := by
  rw [← bellmanOp_one_eq_prod_map γ pairLaw η]
  exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ (Subsingleton.elim i 0) ▸ h⟩

end ExamplesAndDimOne


/-! ### 4. Ordinary Bellman Equations for Expected Returns -/

section OrdinaryBellman

/-- Immediate expected reward `r_{(s, a)} = ∫ r dρ_{(s, a)}(s', r)`. -/
noncomputable def expectedReward {S A : Type*} [MeasurableSpace S]
    (ρ : MDP S A) (s : S) (a : A) : ℝ := ∫ p : S × ℝ, p.2 ∂(ρ s a : Measure (S × ℝ))

/-- Definitional unfolding of `expectedReward`. -/
lemma expectedReward_def {S A : Type*} [MeasurableSpace S]
    (ρ : MDP S A) (s : S) (a : A) :
    expectedReward ρ s a = ∫ p : S × ℝ, p.2 ∂(ρ s a : Measure (S × ℝ)) := rfl

/-- Next-state transition probability `p_{(s, a)}(s') = ρ_{(s, a)}({s'} × ℝ)`. -/
noncomputable def nextStateProb {S A : Type*} [MeasurableSpace S]
    (ρ : MDP S A) (s : S) (a : A) (s' : S) : ℝ :=
  (ρ s a : Measure (S × ℝ)).real ({s'} ×ˢ Set.univ)

/-- Definitional unfolding of `nextStateProb`. -/
lemma nextStateProb_def {S A : Type*} [MeasurableSpace S]
    (ρ : MDP S A) (s : S) (a : A) (s' : S) :
    nextStateProb ρ s a s' = (ρ s a : Measure (S × ℝ)).real ({s'} ×ˢ Set.univ) := rfl

/-- Next-state transition probabilities are nonnegative. -/
lemma nextStateProb_nonneg {S A : Type*} [MeasurableSpace S]
    (ρ : MDP S A) (s : S) (a : A) (s' : S) : 0 ≤ nextStateProb ρ s a s' := ENNReal.toReal_nonneg

/-- Next-state transition probabilities out of `(s, a)` sum to `1`. -/
lemma sum_nextStateProb_eq_one {S A : Type*} [Fintype S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (ρ : MDP S A) (s : S) (a : A) :
    ∑ s' : S, nextStateProb ρ s a s' = 1 := by
  simp only [nextStateProb_def, Measure.real]
  rw [← ENNReal.toReal_sum (fun s' _ ↦ measure_ne_top _ _)]
  have hdisj : Pairwise (Disjoint on fun s' : S ↦ ({s'} : Set S) ×ˢ (Set.univ : Set ℝ)) :=
    fun s₁ s₂ hs ↦ Set.disjoint_prod.mpr (Or.inl (Set.disjoint_singleton.mpr hs))
  have hunion : (⋃ s' ∈ (Finset.univ : Finset S), ({s'} : Set S) ×ˢ (Set.univ : Set ℝ)) =
      Set.univ := by ext ⟨s', r⟩; simp
  rw [← measure_biUnion_finset (fun s₁ _ s₂ _ hs ↦ hdisj hs)
    (fun s' _ ↦ (measurableSet_singleton s').prod MeasurableSet.univ), hunion, measure_univ,
    ENNReal.toReal_one]

private lemma integrable_bellman_coord_term {d : ℕ} (c : ℝ)
    (μ₁ : Measure (ℝ × Fin d)) [IsFiniteMeasure μ₁]
    (η : Fin d → ProbabilityMeasure ℝ) (hη : ∀ j, Integrable id (η j : Measure ℝ)) (j : Fin d) :
    Integrable (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ (if z.1.2 = j then c else 0) * z.2 j)
      (μ₁.prod (Measure.pi fun k ↦ (η k : Measure ℝ))) := by
  have hf : Integrable (fun p : ℝ × Fin d ↦ if p.2 = j then c else 0) μ₁ :=
    Integrable.of_bound (Measurable.ite (measurable_snd (measurableSet_singleton j))
      measurable_const measurable_const).aestronglyMeasurable
      |c| (ae_of_all _ fun p ↦ by split_ifs <;> simp)
  have hηj : Integrable id ((Measure.pi fun k ↦ (η k : Measure ℝ)).map (Function.eval j)) := by
    rw [(measurePreserving_eval (fun k ↦ (η k : Measure ℝ)) j).map_eq]; exact hη j
  exact hf.mul_prod ((integrable_map_measure
    (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
    (measurable_pi_apply j).aemeasurable).mp hηj)

/-- Integrability of the identity function under `bellmanOp γ pairLaw η i` when `η` and
`Prod.fst` under `pairLaw i` have finite first moments. -/
lemma integrable_id_bellmanOp {d : ℕ} (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (η : Fin d → ProbabilityMeasure ℝ) (i : Fin d)
    (hη : ∀ j, Integrable id (η j : Measure ℝ))
    (hR : Integrable Prod.fst (pairLaw i : Measure (ℝ × Fin d))) :
    Integrable id (bellmanOp γ pairLaw η i : Measure ℝ) := by
  rw [bellmanOp_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_pi,
    integrable_map_measure (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
      (continuous_bellman_eval γ).aemeasurable]
  set μ₁ := (pairLaw i : Measure (ℝ × Fin d)); set μ₂ := Measure.pi (fun j ↦ (η j : Measure ℝ))
  have h2 : Integrable (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ γ * z.2 z.1.2) (μ₁.prod μ₂) := by
    have h_eq : (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ γ * z.2 z.1.2) =
        fun z ↦ ∑ j : Fin d, (if z.1.2 = j then γ else 0) * z.2 j := by ext z; simp
    rw [h_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦ integrable_bellman_coord_term γ μ₁ η hη j
  exact (hR.comp_fst μ₂).add h2

/-- First-moment identity for `bellmanOp γ pairLaw η i`. -/
theorem integral_id_bellmanOp {d : ℕ} (γ : ℝ)
    (pairLaw : Fin d → ProbabilityMeasure (ℝ × Fin d))
    (η : Fin d → ProbabilityMeasure ℝ) (i : Fin d)
    (hη : ∀ j, Integrable id (η j : Measure ℝ))
    (hR : Integrable Prod.fst (pairLaw i : Measure (ℝ × Fin d))) :
    ∫ g : ℝ, g ∂(bellmanOp γ pairLaw η i : Measure ℝ) =
      (∫ p : ℝ × Fin d, p.1 ∂(pairLaw i : Measure (ℝ × Fin d))) +
        γ * ∑ j : Fin d, (transProb pairLaw i j : ℝ) * ∫ g : ℝ, g ∂(η j : Measure ℝ) := by
  set μ₁ := (pairLaw i : Measure (ℝ × Fin d)); set μ₂ := Measure.pi (fun j ↦ (η j : Measure ℝ))
  have h1 : Integrable (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ z.1.1) (μ₁.prod μ₂) := hR.comp_fst μ₂
  have h_term : ∀ j : Fin d, Integrable (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦
      (if z.1.2 = j then (1 : ℝ) else 0) * z.2 j) (μ₁.prod μ₂) :=
    integrable_bellman_coord_term 1 μ₁ η hη
  have h_eq : (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ γ * z.2 z.1.2) =
      fun z ↦ γ * ∑ j : Fin d, (if z.1.2 = j then (1 : ℝ) else 0) * z.2 j := by ext z; simp
  have h2 : Integrable (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦ γ * z.2 z.1.2) (μ₁.prod μ₂) := by
    rw [h_eq]; exact (integrable_finsetSum Finset.univ fun j _ ↦ h_term j).const_mul γ
  rw [bellmanOp_def, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    ProbabilityMeasure.toMeasure_pi]
  change ∫ y : ℝ, id y ∂((μ₁.prod μ₂).map (fun z : (ℝ × Fin d) × (Fin d → ℝ) ↦
    z.1.1 + γ * z.2 z.1.2)) = _
  rw [integral_map (continuous_bellman_eval γ).aemeasurable
    (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)]
  dsimp only [id_eq]; rw [integral_add h1 h2]
  have hfst : (∫ z : (ℝ × Fin d) × (Fin d → ℝ), z.1.1 ∂(μ₁.prod μ₂)) =
      ∫ p : ℝ × Fin d, p.1 ∂μ₁ := by rw [integral_prod _ h1]; simp
  rw [hfst, h_eq, integral_const_mul, integral_finsetSum Finset.univ fun j _ ↦ h_term j]
  apply congrArg (_ + ·); apply congrArg (γ * ·); refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_prod_mul (f := fun p : ℝ × Fin d ↦ if p.2 = j then (1 : ℝ) else 0)
    (g := fun w : Fin d → ℝ ↦ w j)]
  congr 1
  · have h_ind : (fun p : ℝ × Fin d ↦ if p.2 = j then (1 : ℝ) else 0) =
        ((Set.univ : Set ℝ) ×ˢ ({j} : Set (Fin d))).indicator (fun _ ↦ (1 : ℝ)) := by
      ext ⟨r, k⟩; simp [Set.indicator_apply]
    rw [h_ind, integral_indicator (MeasurableSet.univ.prod (measurableSet_singleton j)),
      integral_const, Measure.real_def, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, smul_eq_mul, mul_one]; rfl
  · have himg : (∫ y : ℝ, id y ∂(μ₂.map (Function.eval j))) =
        ∫ w : Fin d → ℝ, id (Function.eval j w) ∂μ₂ :=
      integral_map (measurable_pi_apply j).aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
    rw [(measurePreserving_eval (fun k ↦ (η k : Measure ℝ)) j).map_eq] at himg
    exact himg.symm

section StateAndActionValues

variable {S A : Type*} [Fintype S] [Fintype A] [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A]

/-- First-moment identity for `stateBellmanOp`. -/
theorem integral_id_stateBellmanOp (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S → ProbabilityMeasure ℝ) (s : S) (hη : ∀ s', Integrable id (η s' : Measure ℝ))
    (hρ : ∀ a, Integrable (fun p : S × ℝ ↦ p.2) (ρ s a : Measure (S × ℝ))) :
    ∫ g : ℝ, g ∂(stateBellmanOp ρ π γ η s : Measure ℝ) =
      ∑ a : A, (π s {a} : ℝ) * (expectedReward ρ s a +
        γ * ∑ s' : S, nextStateProb ρ s a s' * ∫ g : ℝ, g ∂(η s' : Measure ℝ)) := by
  let e := Fintype.equivFin S
  have hmap_meas : Measurable (fun q : S × ℝ ↦ (q.2, e q.1)) :=
    measurable_snd.prodMk ((Measurable.of_discrete : Measurable e).comp measurable_fst)
  rw [← bellmanOp_stateReturnPairLaw ρ π γ η s]
  have hη' : ∀ j, Integrable id ((η ∘ e.symm) j : Measure ℝ) := fun j ↦ hη (e.symm j)
  have hmap_int : ∀ a : A, Integrable (fun p : ℝ × Fin (Fintype.card S) ↦ p.1)
      ((ρ s a : Measure (S × ℝ)).map (fun q : S × ℝ ↦ (q.2, e q.1))) := fun a ↦
    (integrable_map_measure measurable_fst.aestronglyMeasurable hmap_meas.aemeasurable).mpr (hρ a)
  have hR' : Integrable Prod.fst
      (stateReturnPairLaw ρ π (e s) : Measure (ℝ × Fin (Fintype.card S))) := by
    rw [stateReturnPairLaw_def, e.symm_apply_apply, bind_fintype_eq_sum]
    exact integrable_finsetSum_measure.mpr fun a _ ↦
      (hmap_int a).smul_measure (measure_ne_top (π s : Measure A) {a})
  rw [integral_id_bellmanOp γ (stateReturnPairLaw ρ π) (η ∘ e.symm) (e s) hη' hR']
  have hrew : (∫ p : ℝ × Fin (Fintype.card S), p.1
      ∂(stateReturnPairLaw ρ π (e s) : Measure (ℝ × Fin (Fintype.card S)))) =
      ∑ a : A, (π s {a} : ℝ) * expectedReward ρ s a := by
    rw [stateReturnPairLaw_def, e.symm_apply_apply, bind_fintype_eq_sum]
    trans ∑ a : A, ∫ p : ℝ × Fin (Fintype.card S), p.1
      ∂((π s : Measure A) {a} • ((ρ s a : Measure (S × ℝ)).map (fun q : S × ℝ ↦ (q.2, e q.1))))
    · exact integral_finsetSum_measure fun a _ ↦
        (hmap_int a).smul_measure (measure_ne_top (π s : Measure A) {a})
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ← Measure.real,
      ProbabilityMeasure.measureReal_eq_coe_coeFn,
      integral_map hmap_meas.aemeasurable measurable_fst.aestronglyMeasurable]; rfl
  have hnext : ∀ j : Fin (Fintype.card S),
      (transProb (stateReturnPairLaw ρ π) (e s) j : ℝ) =
        ∑ a : A, (π s {a} : ℝ) * nextStateProb ρ s a (e.symm j) := by
    intro j
    rw [transProb_def, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real,
      stateReturnPairLaw_apply ρ π (e s) j MeasurableSet.univ, e.symm_apply_apply,
      ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, nextStateProb_def, Measure.real]
  rw [hrew]; simp_rw [hnext, Function.comp_apply]
  rw [e.symm.sum_comp (fun s' ↦ (∑ a : A, (π s {a} : ℝ) * nextStateProb ρ s a s') *
    ∫ g : ℝ, g ∂(η s' : Measure ℝ))]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_add]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ congrArg₂ (· + ·) rfl
    (Finset.sum_congr rfl fun s' _ ↦ by ring)

/-- Ordinary state Bellman equation: if `η` is a fixed point of `stateBellmanOp ρ π γ` with
finite first moments and `ρ` has finite reward expectations, then `v s := ∫ g, g dη_s(g)`
satisfies `v s = ∑ a, π s {a} * (r_{(s,a)} + γ * ∑ s', p_{(s,a)}(s') * v s')`. -/
theorem stateValue_bellmanEq_of_fixedPoint (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    {η : S → ProbabilityMeasure ℝ} (hfix : stateBellmanOp ρ π γ η = η)
    (hη : ∀ s, Integrable id (η s : Measure ℝ))
    (hρ : ∀ s a, Integrable (fun p : S × ℝ ↦ p.2) (ρ s a : Measure (S × ℝ))) :
    let v : S → ℝ := fun s ↦ ∫ g : ℝ, g ∂(η s : Measure ℝ)
    ∀ s : S, v s = ∑ a : A, (π s {a} : ℝ) *
      (expectedReward ρ s a + γ * ∑ s' : S, nextStateProb ρ s a s' * v s') := by
  intro v s; have hs := integral_id_stateBellmanOp ρ π γ η s hη (hρ s); rwa [hfix] at hs

private lemma map_fst_stateActionReturnPairLaw (ρ : MDP S A) (π : Policy S A) (s : S) (a : A) :
    ((stateActionReturnPairLaw ρ π (Fintype.equivFin (S × A) (s, a)) :
      Measure (ℝ × Fin (Fintype.card (S × A))))).map Prod.fst =
      (ρ s a : Measure (S × ℝ)).map Prod.snd := by
  let e := Fintype.equivFin (S × A); rw [stateActionReturnPairLaw_def, e.symm_apply_apply]
  dsimp only; rw [Measure.map_bind (measurable_stateActionReturn_inner π e).aemeasurable
    measurable_fst.aemeasurable]
  have h_inner : (fun q : S × ℝ ↦
      ((π q.1 : Measure A).map (fun a' ↦ (q.2, e (q.1, a')))).map Prod.fst) =
      fun q : S × ℝ ↦ Measure.dirac q.2 := by
    ext q; rw [Measure.map_map measurable_fst Measurable.of_discrete]; simp [Function.comp_def]
  rw [h_inner, Measure.bind_dirac_eq_map _ measurable_snd]

/-- First-moment identity for `stateActionBellmanOp`. -/
theorem integral_id_stateActionBellmanOp (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    (η : S × A → ProbabilityMeasure ℝ) (s : S) (a : A)
    (hη : ∀ p, Integrable id (η p : Measure ℝ))
    (hρ : Integrable (fun p : S × ℝ ↦ p.2) (ρ s a : Measure (S × ℝ))) :
    ∫ g : ℝ, g ∂(stateActionBellmanOp ρ π γ η (s, a) : Measure ℝ) =
      expectedReward ρ s a + γ * ∑ s' : S, nextStateProb ρ s a s' *
        ∑ a' : A, (π s' {a'} : ℝ) * ∫ g : ℝ, g ∂(η (s', a') : Measure ℝ) := by
  let e := Fintype.equivFin (S × A); rw [← bellmanOp_stateActionReturnPairLaw ρ π γ η (s, a)]
  have hη' : ∀ j, Integrable id ((η ∘ e.symm) j : Measure ℝ) := fun j ↦ hη (e.symm j)
  have hR' : Integrable Prod.fst
      (stateActionReturnPairLaw ρ π (e (s, a)) : Measure (ℝ × Fin (Fintype.card (S × A)))) := by
    have hρ_snd : Integrable id ((ρ s a : Measure (S × ℝ)).map Prod.snd) :=
      (integrable_map_measure (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
        measurable_snd.aemeasurable).mpr hρ
    rw [← map_fst_stateActionReturnPairLaw] at hρ_snd
    exact (integrable_map_measure (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)
      measurable_fst.aemeasurable).mp hρ_snd
  rw [integral_id_bellmanOp γ (stateActionReturnPairLaw ρ π) (η ∘ e.symm) (e (s, a)) hη' hR']
  have hrew : (∫ u : ℝ × Fin (Fintype.card (S × A)), u.1
      ∂(stateActionReturnPairLaw ρ π (e (s, a)) :
        Measure (ℝ × Fin (Fintype.card (S × A))))) = expectedReward ρ s a := by
    change (∫ u : ℝ × Fin (Fintype.card (S × A)), id (Prod.fst u)
      ∂(stateActionReturnPairLaw ρ π (e (s, a)) :
        Measure (ℝ × Fin (Fintype.card (S × A))))) = _
    rw [← integral_map measurable_fst.aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _),
      map_fst_stateActionReturnPairLaw, integral_map measurable_snd.aemeasurable
        (aestronglyMeasurable_id : AEStronglyMeasurable (id : ℝ → ℝ) _)]; rfl
  have hnext : ∀ j : Fin (Fintype.card (S × A)),
      (transProb (stateActionReturnPairLaw ρ π) (e (s, a)) j : ℝ) =
        nextStateProb ρ s a (e.symm j).1 * (π (e.symm j).1 {(e.symm j).2} : ℝ) := by
    intro j
    rw [transProb_def, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, Measure.real,
      stateActionReturnPairLaw_apply ρ π (e (s, a)) j MeasurableSet.univ, e.symm_apply_apply,
      ENNReal.toReal_mul, ENNReal.coe_toReal, nextStateProb_def, Measure.real]
  rw [hrew]; congr 1; simp_rw [hnext, Function.comp_apply]
  rw [e.symm.sum_comp (fun p : S × A ↦
    (nextStateProb ρ s a p.1 * (π p.1 {p.2} : ℝ)) * ∫ g : ℝ, g ∂(η p : Measure ℝ)),
    Fintype.sum_prod_type]
  congr 1; refine Finset.sum_congr rfl fun s' _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ by ring

/-- Ordinary state-action Bellman equation: if `η` is a fixed point of `stateActionBellmanOp ρ π γ`
with finite first moments and `ρ` has finite reward expectations, then
`q (s, a) := ∫ g, g dη_{(s,a)}(g)` satisfies
`q (s, a) = r_{(s,a)} + γ * ∑ s', p_{(s,a)}(s') * ∑ a', π s' {a'} * q (s', a')`. -/
theorem stateActionValue_bellmanEq_of_fixedPoint (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    {η : S × A → ProbabilityMeasure ℝ} (hfix : stateActionBellmanOp ρ π γ η = η)
    (hη : ∀ p, Integrable id (η p : Measure ℝ))
    (hρ : ∀ s a, Integrable (fun p : S × ℝ ↦ p.2) (ρ s a : Measure (S × ℝ))) :
    let q : S × A → ℝ := fun p ↦ ∫ g : ℝ, g ∂(η p : Measure ℝ)
    ∀ s : S, ∀ a : A, q (s, a) = expectedReward ρ s a +
      γ * ∑ s' : S, nextStateProb ρ s a s' * ∑ a' : A, (π s' {a'} : ℝ) * q (s', a') := by
  intro q s a
  have hsa := integral_id_stateActionBellmanOp ρ π γ η s a hη (hρ s a)
  rwa [hfix] at hsa

/-- Coupled ordinary Bellman equations for `(v, q)` arising from a coupled solution `(ηS, ηSA)` of
the state and state-action distributional equations. -/
theorem coupled_value_bellmanEq_of_coupled_fixedPoint (ρ : MDP S A) (π : Policy S A) (γ : ℝ)
    {ηS : S → ProbabilityMeasure ℝ} {ηSA : S × A → ProbabilityMeasure ℝ}
    (h1 : ∀ s, ηS s = stateMixture π ηSA s)
    (h2 : ∀ s a, ηSA (s, a) = stateActionBackup ρ γ ηS (s, a))
    (hηSA : ∀ p, Integrable id (ηSA p : Measure ℝ))
    (hρ : ∀ s a, Integrable (fun p : S × ℝ ↦ p.2) (ρ s a : Measure (S × ℝ))) :
    let v : S → ℝ := fun s ↦ ∫ g : ℝ, g ∂(ηS s : Measure ℝ)
    let q : S × A → ℝ := fun p ↦ ∫ g : ℝ, g ∂(ηSA p : Measure ℝ)
    (∀ s : S, v s = ∑ a : A, (π s {a} : ℝ) * q (s, a)) ∧
      (∀ s : S, ∀ a : A, q (s, a) = expectedReward ρ s a +
        γ * ∑ s' : S, nextStateProb ρ s a s' * v s') := by
  intro v q
  have h_eq : ∀ s : S, v s = ∑ a : A, (π s {a} : ℝ) * q (s, a) := by
    intro s; dsimp [v, q]; rw [h1 s, stateMixture_def, bind_fintype_eq_sum]
    trans ∑ a : A, ∫ g : ℝ, g ∂((π s : Measure A) {a} • (ηSA (s, a) : Measure ℝ))
    · exact integral_finsetSum_measure fun a _ ↦
        (hηSA (s, a)).smul_measure (measure_ne_top (π s : Measure A) {a})
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul_measure, smul_eq_mul, ← Measure.real,
      ProbabilityMeasure.measureReal_eq_coe_coeFn]
  refine ⟨h_eq, fun s a ↦ ?_⟩
  have hfixSA : stateActionBellmanOp ρ π γ ηSA = ηSA :=
    ((coupled_state_stateAction_fixedPoint_iff ρ π γ ηS ηSA).mp ⟨h1, h2⟩).2.1
  have hq := stateActionValue_bellmanEq_of_fixedPoint ρ π γ hfixSA hηSA hρ s a
  simpa [v, q, h_eq] using hq

end StateAndActionValues

end OrdinaryBellman

end Papers.arxiv_2202_00081
