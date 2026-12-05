module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Marcos M. Vasconcelos, "Strategic
   multi-task coordination over regular networks of robots with limited computation and
   communication capabilities", arXiv:2212.10968 (v1), https://arxiv.org/abs/2212.10968.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_10968.PosteriorAndBeliefs
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Prod

/-!
# Conditional Neighbor Beliefs and Exact Expected-Payoff Disintegration

This module defines agent `i`'s conditional belief `neighborBelief P γ_j y` about a neighbor
playing `task1`, the conditional expected utilities `condExpectedUtilityTask1` and
`condExpectedUtilityTask2`, and proves the exact reduction of `expectedPayoff` to an
`obsMarginalMeasure` integral of conditional expected utilities (Section IV, Equations (15)–(16) of
`arXiv:2212.10968v1`), in Lean with standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_10968.neighborBelief`, `measurable_neighborBelief`: Agent `i`'s conditional
  probability belief that a neighbor choosing `γ_j` plays `task1`.
* `Papers.arxiv_2212_10968.condExpectedUtilityTask1`, `condExpectedUtilityTask2`,
  `condExpectedUtilityTask1_sub_task2`, `condExpectedUtilityTask2_le_task1_iff`: Conditional
  expected utilities and Equation (16) best-response threshold inequality.
* `Papers.arxiv_2212_10968.integrable_condExpectedUtilityTask1`,
  `integrable_condExpectedUtilityTask2`, `expectedPayoff_eq_integral_obsMarginalMeasure`:
  Exact disintegration of `expectedPayoff` onto `obsMarginalMeasure`.

## Source correspondence

* Section IV, Equations (15)–(16): `neighborBelief`, `condExpectedUtilityTask1`,
  `condExpectedUtilityTask2`, `condExpectedUtilityTask2_le_task1_iff`,
  `expectedPayoff_eq_integral_obsMarginalMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology NNReal ENNReal BigOperators Matrix

namespace Papers.arxiv_2212_10968

/-- Agent `i`'s conditional probability belief `π(γ_j, y) = P(γ_j(Θ + Z^{(j)}) = 1 | Y^{(i)} = y)`
that a neighbor using measurable policy `γ_j` chooses `task1`, given observation `y`. -/
def neighborBelief (P : GaussianGameParams) (γ_j : Policy) (y : Fin 2 → ℝ) : ℝ :=
  ∫ θ, P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun t ↦ θ t + z t) = task1}
    ∂P.posteriorMeasure y

theorem neighborBelief_def (P : GaussianGameParams) (γ_j : Policy) (y : Fin 2 → ℝ) :
    neighborBelief P γ_j y =
      ∫ θ, P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun t ↦ θ t + z t) = task1}
        ∂P.posteriorMeasure y := (rfl)

theorem neighborBelief_nonneg (P : GaussianGameParams) (γ_j : Policy) (y : Fin 2 → ℝ) :
    0 ≤ neighborBelief P γ_j y :=
  integral_nonneg fun _ ↦ measureReal_nonneg

theorem neighborBelief_le_one (P : GaussianGameParams) (γ_j : Policy) (y : Fin 2 → ℝ) :
    neighborBelief P γ_j y ≤ 1 := by
  have hbound :
      ∫ θ, P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun t ↦ θ t + z t) = task1}
        ∂P.posteriorMeasure y ≤
        ∫ _ : Fin 2 → ℝ, (1 : ℝ) ∂P.posteriorMeasure y := by
    by_cases hint : Integrable
        (fun θ ↦ P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun t ↦ θ t + z t) = task1})
        (P.posteriorMeasure y)
    · exact integral_mono hint (integrable_const _) fun _ ↦ measureReal_le_one
    · rw [integral_undef hint, integral_const, probReal_univ, smul_eq_mul, mul_one]
      exact zero_le_one
  rw [integral_const, probReal_univ, smul_eq_mul, mul_one] at hbound
  exact hbound

/-- Agent `i`'s conditional expected utility for choosing `task1` given neighbor action beliefs
`π_i : Fin N → ℝ` and conditional task difficulty expectations `Eθ : Fin 2 → ℝ`. -/
def condExpectedUtilityTask1 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) (π_i : Fin N → ℝ) (Eθ : Fin 2 → ℝ) : ℝ :=
  (1 / (G.degree i : ℝ)) * (∑ j ∈ G.neighborFinset i, π_i j) -
    (G.degree i : ℝ) * (Eθ 0 / (N : ℝ))

theorem condExpectedUtilityTask1_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) (π_i : Fin N → ℝ) (Eθ : Fin 2 → ℝ) :
    condExpectedUtilityTask1 G i π_i Eθ =
      (1 / (G.degree i : ℝ)) * (∑ j ∈ G.neighborFinset i, π_i j) -
        (G.degree i : ℝ) * (Eθ 0 / (N : ℝ)) := (rfl)

/-- Agent `i`'s conditional expected utility for choosing `task2` given neighbor action beliefs
`π_i : Fin N → ℝ` and conditional task difficulty expectations `Eθ : Fin 2 → ℝ`. -/
def condExpectedUtilityTask2 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) (π_i : Fin N → ℝ) (Eθ : Fin 2 → ℝ) : ℝ :=
  (1 / (G.degree i : ℝ)) * (∑ j ∈ G.neighborFinset i, (1 - π_i j)) -
    (G.degree i : ℝ) * (Eθ 1 / (N : ℝ))

theorem condExpectedUtilityTask2_def {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (i : Fin N) (π_i : Fin N → ℝ) (Eθ : Fin 2 → ℝ) :
    condExpectedUtilityTask2 G i π_i Eθ =
      (1 / (G.degree i : ℝ)) * (∑ j ∈ G.neighborFinset i, (1 - π_i j)) -
        (G.degree i : ℝ) * (Eθ 1 / (N : ℝ)) := (rfl)

/-- Exact difference between the conditional expected utility of `task1` and `task2` when agent `i`
has positive degree. -/
theorem condExpectedUtilityTask1_sub_task2 {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {i : Fin N} (hdeg : 0 < G.degree i) (π_i : Fin N → ℝ) (Eθ : Fin 2 → ℝ) :
    condExpectedUtilityTask1 G i π_i Eθ - condExpectedUtilityTask2 G i π_i Eθ =
      (2 / (G.degree i : ℝ)) *
        ((∑ j ∈ G.neighborFinset i, π_i j) - (G.degree i : ℝ) / 2 -
          (G.degree i : ℝ) ^ 2 / (2 * (N : ℝ)) * (Eθ 0 - Eθ 1)) := by
  have hd : (G.degree i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdeg.ne'
  rw [condExpectedUtilityTask1_def, condExpectedUtilityTask2_def, Finset.sum_sub_distrib,
    Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul, mul_one]
  field_simp
  ring

/-- **Best-Response Conditional Utility Threshold** (Equation (16)): for an agent `i` with
`0 < G.degree i`, choosing `task1` yields conditional expected utility at least that of `task2`
if and only if
`|N_i| / 2 + (|N_i|^2 / (2 * N)) * (Eθ_1 - Eθ_2) ≤ ∑_{j ∈ N_i} π_{ij}`. -/
theorem condExpectedUtilityTask2_le_task1_iff {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] {i : Fin N} (hdeg : 0 < G.degree i) (π_i : Fin N → ℝ) (Eθ : Fin 2 → ℝ) :
    condExpectedUtilityTask2 G i π_i Eθ ≤ condExpectedUtilityTask1 G i π_i Eθ ↔
      (G.degree i : ℝ) / 2 + (G.degree i : ℝ) ^ 2 / (2 * (N : ℝ)) * (Eθ 0 - Eθ 1) ≤
        ∑ j ∈ G.neighborFinset i, π_i j := by
  have hd : (0 : ℝ) < (G.degree i : ℝ) := Nat.cast_pos.mpr hdeg
  have h2d : (0 : ℝ) < 2 / (G.degree i : ℝ) := div_pos two_pos hd
  rw [← sub_nonneg, condExpectedUtilityTask1_sub_task2 G hdeg π_i Eθ,
    mul_nonneg_iff_of_pos_left h2d]
  constructor <;> intro h <;> linarith

private theorem measurable_pairwiseUtility_eval {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (i : Fin N) {α : Type*} [MeasurableSpace α]
    {θf : α → Fin 2 → ℝ} (hθ : Measurable θf)
    {a₁f a₂f : α → TaskId} (ha₁ : Measurable a₁f) (ha₂ : Measurable a₂f) :
    Measurable (fun x ↦ pairwiseUtility G (θf x) i (a₁f x) (a₂f x)) := by
  simp_rw [pairwiseUtility_def]
  exact Measurable.ite (ha₁ (measurableSet_singleton task1))
    ((Measurable.ite (ha₂ (measurableSet_singleton task1)) measurable_const measurable_const).sub
      (((measurable_pi_apply 0).comp hθ).div_const _))
    ((Measurable.ite (ha₂ (measurableSet_singleton task2)) measurable_const measurable_const).sub
      (((measurable_pi_apply 1).comp hθ).div_const _))

private theorem abs_pairwiseUtility_le {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (θ : Fin 2 → ℝ) (i : Fin N) (a_i a_j : TaskId) :
    |pairwiseUtility G θ i a_i a_j| ≤
      1 / (G.degree i : ℝ) + (|θ 0| + |θ 1|) / (N : ℝ) := by
  have hdeg : (0 : ℝ) ≤ 1 / (G.degree i : ℝ) := by positivity
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rcases eq_task1_or_eq_task2 a_i with rfl | rfl <;>
    rcases eq_task1_or_eq_task2 a_j with rfl | rfl
  · rw [pairwiseUtility_task1_task1]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hdeg, abs_div, abs_of_nonneg hN]
    gcongr
    linarith [abs_nonneg (θ 1)]
  · rw [pairwiseUtility_task1_task2, abs_neg, abs_div, abs_of_nonneg hN]
    have hle : |θ 0| / (N : ℝ) ≤ (|θ 0| + |θ 1|) / (N : ℝ) := by
      gcongr; linarith [abs_nonneg (θ 1)]
    linarith
  · rw [pairwiseUtility_task2_task1, abs_neg, abs_div, abs_of_nonneg hN]
    have hle : |θ 1| / (N : ℝ) ≤ (|θ 0| + |θ 1|) / (N : ℝ) := by
      gcongr; linarith [abs_nonneg (θ 0)]
    linarith
  · rw [pairwiseUtility_task2_task2]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hdeg, abs_div, abs_of_nonneg hN]
    gcongr
    linarith [abs_nonneg (θ 0)]

theorem measurable_neighborBelief (P : GaussianGameParams) {γ_j : Policy} (hγ_j : Measurable γ_j) :
    Measurable (neighborBelief P γ_j) := by
  let S : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {q | γ_j (fun t ↦ q.1 t + q.2 t) = task1}
  have hS : MeasurableSet S :=
    (hγ_j.comp (measurable_pi_iff.mpr fun t ↦
      ((measurable_pi_apply t).comp measurable_fst).add
        ((measurable_pi_apply t).comp measurable_snd))) (measurableSet_singleton task1)
  let qf : (Fin 2 → ℝ) → ℝ := fun θ ↦ P.noiseVecMeasure.real (Prod.mk θ ⁻¹' S)
  have hqf_meas : Measurable qf :=
    (measurable_measure_prodMk_left hS).ennreal_toReal
  have hsm : StronglyMeasurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ qf p.2) :=
    (hqf_meas.comp measurable_snd).stronglyMeasurable
  have hsm_ker := hsm.integral_kernel_prod_right' (κ := P.posteriorKernel)
  have heq : neighborBelief P γ_j =
      fun y ↦ ∫ θ, qf θ ∂(P.posteriorKernel y) := by
    funext y
    rw [neighborBelief_def, P.posteriorKernel_apply]
    rfl
  rw [heq]
  exact hsm_ker.measurable

theorem integrable_condExpectedUtilityTask1 {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (i : Fin N)
    {Γ : StrategyProfile N} (hΓ : ∀ j ∈ G.neighborFinset i, Measurable (Γ j)) :
    Integrable (fun y ↦ condExpectedUtilityTask1 G i (fun j ↦ neighborBelief P (Γ j) y)
      (fun t ↦ P.posteriorMean t (y t))) P.obsMarginalMeasure := by
  have hsum : Integrable
      (fun y ↦ ∑ j ∈ G.neighborFinset i, neighborBelief P (Γ j) y) P.obsMarginalMeasure := by
    refine integrable_finsetSum _ fun j hj ↦ ?_
    exact Integrable.of_mem_Icc 0 1 (measurable_neighborBelief P (hΓ j hj)).aemeasurable
      (ae_of_all _ fun y ↦ ⟨neighborBelief_nonneg P (Γ j) y, neighborBelief_le_one P (Γ j) y⟩)
  have hy0 : Integrable (fun y : Fin 2 → ℝ ↦ P.posteriorMean 0 (y 0) / (N : ℝ))
      P.obsMarginalMeasure := by
    have hid := (integrable_eval_obsMarginalMeasure P 0).const_mul (P.posteriorShrinkage 0)
    simpa [GaussianGameParams.posteriorMean_def] using hid.div_const (N : ℝ)
  simp_rw [condExpectedUtilityTask1_def]
  exact (hsum.const_mul _).sub (hy0.const_mul _)

theorem integrable_condExpectedUtilityTask2 {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (i : Fin N)
    {Γ : StrategyProfile N} (hΓ : ∀ j ∈ G.neighborFinset i, Measurable (Γ j)) :
    Integrable (fun y ↦ condExpectedUtilityTask2 G i (fun j ↦ neighborBelief P (Γ j) y)
      (fun t ↦ P.posteriorMean t (y t))) P.obsMarginalMeasure := by
  have hsum : Integrable
      (fun y ↦ ∑ j ∈ G.neighborFinset i, (1 - neighborBelief P (Γ j) y))
      P.obsMarginalMeasure := by
    refine integrable_finsetSum _ fun j hj ↦ (integrable_const 1).sub ?_
    exact Integrable.of_mem_Icc 0 1 (measurable_neighborBelief P (hΓ j hj)).aemeasurable
      (ae_of_all _ fun y ↦ ⟨neighborBelief_nonneg P (Γ j) y, neighborBelief_le_one P (Γ j) y⟩)
  have hy1 : Integrable (fun y : Fin 2 → ℝ ↦ P.posteriorMean 1 (y 1) / (N : ℝ))
      P.obsMarginalMeasure := by
    have hid := (integrable_eval_obsMarginalMeasure P 1).const_mul (P.posteriorShrinkage 1)
    simpa [GaussianGameParams.posteriorMean_def] using hid.div_const (N : ℝ)
  simp_rw [condExpectedUtilityTask2_def]
  exact (hsum.const_mul _).sub (hy1.const_mul _)

private theorem integral_pairwiseUtility_noise_posterior {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (i : Fin N)
    {γ_j : Policy} (hγ_j : Measurable γ_j) (a_i : TaskId) (y : Fin 2 → ℝ) :
    (∫ θ, ∫ z, pairwiseUtility G θ i a_i (γ_j (fun t ↦ θ t + z t)) ∂P.noiseVecMeasure
      ∂P.posteriorMeasure y) =
      if a_i = task1 then
        (1 / (G.degree i : ℝ)) * neighborBelief P γ_j y - P.posteriorMean 0 (y 0) / (N : ℝ)
      else
        (1 / (G.degree i : ℝ)) * (1 - neighborBelief P γ_j y) -
          P.posteriorMean 1 (y 1) / (N : ℝ) := by
  have hz_int (θ : Fin 2 → ℝ) (t : TaskId) :
      ∫ z : Fin 2 → ℝ, (if γ_j (fun s ↦ θ s + z s) = t then (1 / (G.degree i : ℝ)) else 0)
        ∂P.noiseVecMeasure =
        (1 / (G.degree i : ℝ)) *
          P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = t} := by
    have hS : MeasurableSet {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = t} :=
      (hγ_j.comp (measurable_pi_iff.mpr fun s ↦ measurable_const.add (measurable_pi_apply s)))
        (measurableSet_singleton t)
    have hind :
        (fun z : Fin 2 → ℝ ↦ if γ_j (fun s ↦ θ s + z s) = t then (1 / (G.degree i : ℝ)) else 0) =
          {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = t}.indicator
            (fun _ ↦ (1 / (G.degree i : ℝ))) := by
      funext z; simp [Set.indicator]
    rw [hind, integral_indicator hS, integral_const, smul_eq_mul, Measure.real_def,
      Measure.restrict_apply' hS, Set.univ_inter, ← Measure.real_def, mul_comm]
  have hinner (θ : Fin 2 → ℝ) :
      (∫ z : Fin 2 → ℝ, pairwiseUtility G θ i a_i (γ_j (fun s ↦ θ s + z s)) ∂P.noiseVecMeasure) =
        if a_i = task1 then
          (1 / (G.degree i : ℝ)) *
            P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = task1} -
            θ 0 / (N : ℝ)
        else
          (1 / (G.degree i : ℝ)) *
            (1 - P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = task1}) -
            θ 1 / (N : ℝ) := by
    split_ifs with ha
    · subst ha
      have hpw : (fun z : Fin 2 → ℝ ↦ pairwiseUtility G θ i task1 (γ_j (fun s ↦ θ s + z s))) =
          fun z ↦ (if γ_j (fun s ↦ θ s + z s) = task1 then (1 / (G.degree i : ℝ)) else 0) -
            θ 0 / (N : ℝ) := by
        funext z; simp [pairwiseUtility_def]
      have hi1 : Integrable (fun z : Fin 2 → ℝ ↦
          if γ_j (fun s ↦ θ s + z s) = task1 then (1 / (G.degree i : ℝ)) else 0)
          P.noiseVecMeasure :=
        Integrable.of_mem_Icc 0 (1 / (G.degree i : ℝ))
          ((Measurable.ite
            ((hγ_j.comp (measurable_pi_iff.mpr fun s ↦
              measurable_const.add (measurable_pi_apply s))) (measurableSet_singleton task1))
            measurable_const measurable_const).aemeasurable)
          (ae_of_all _ fun z ↦ by
            split_ifs
            · exact ⟨by positivity, le_rfl⟩
            · exact ⟨le_rfl, by positivity⟩)
      rw [hpw, integral_sub hi1 (integrable_const _), hz_int θ task1, integral_const,
        probReal_univ, one_smul]
    · have hpw : (fun z : Fin 2 → ℝ ↦ pairwiseUtility G θ i a_i (γ_j (fun s ↦ θ s + z s))) =
          fun z ↦ (if γ_j (fun s ↦ θ s + z s) = task2 then (1 / (G.degree i : ℝ)) else 0) -
            θ 1 / (N : ℝ) := by
        funext z; simp [pairwiseUtility_def, ha]
      have hi2 : Integrable (fun z : Fin 2 → ℝ ↦
          if γ_j (fun s ↦ θ s + z s) = task2 then (1 / (G.degree i : ℝ)) else 0)
          P.noiseVecMeasure :=
        Integrable.of_mem_Icc 0 (1 / (G.degree i : ℝ))
          ((Measurable.ite
            ((hγ_j.comp (measurable_pi_iff.mpr fun s ↦
              measurable_const.add (measurable_pi_apply s))) (measurableSet_singleton task2))
            measurable_const measurable_const).aemeasurable)
          (ae_of_all _ fun z ↦ by
            split_ifs
            · exact ⟨by positivity, le_rfl⟩
            · exact ⟨le_rfl, by positivity⟩)
      have hcompl : {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = task2} =
          {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = task1}ᶜ := by
        ext z; simp [not_eq_task1_iff]
      have hS1 : MeasurableSet {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = task1} :=
        (hγ_j.comp (measurable_pi_iff.mpr fun s ↦ measurable_const.add (measurable_pi_apply s)))
          (measurableSet_singleton task1)
      rw [hpw, integral_sub hi2 (integrable_const _), hz_int θ task2, hcompl,
        measureReal_compl hS1, probReal_univ, integral_const, probReal_univ, one_smul]
  simp_rw [hinner]
  let q : (Fin 2 → ℝ) → ℝ := fun θ ↦
    P.noiseVecMeasure.real {z : Fin 2 → ℝ | γ_j (fun s ↦ θ s + z s) = task1}
  have hS_joint :
      MeasurableSet {p : (Fin 2 → ℝ) × (Fin 2 → ℝ) | γ_j (fun s ↦ p.1 s + p.2 s) = task1} :=
    (hγ_j.comp (measurable_pi_iff.mpr fun s ↦
      ((measurable_pi_apply s).comp measurable_fst).add
        ((measurable_pi_apply s).comp measurable_snd))) (measurableSet_singleton task1)
  have hq_meas : Measurable q := (measurable_measure_prodMk_left hS_joint).ennreal_toReal
  have hq_int : Integrable q (P.posteriorMeasure y) :=
    Integrable.of_mem_Icc 0 1 hq_meas.aemeasurable
      (ae_of_all _ fun _ ↦ ⟨measureReal_nonneg, measureReal_le_one⟩)
  have hθ_int (t : Fin 2) :
      Integrable (fun θ : Fin 2 → ℝ ↦ θ t / (N : ℝ)) (P.posteriorMeasure y) :=
    (integrable_eval_posteriorMeasure P y t).div_const (N : ℝ)
  split_ifs with ha
  · have hq0 : Integrable (fun θ : Fin 2 → ℝ ↦ (1 / (G.degree i : ℝ)) * q θ)
        (P.posteriorMeasure y) := hq_int.const_mul _
    rw [integral_sub hq0 (hθ_int 0), integral_const_mul, integral_div,
      P.integral_eval_posteriorMeasure y 0]
    rfl
  · have h1mq : Integrable (fun θ : Fin 2 → ℝ ↦ 1 - q θ) (P.posteriorMeasure y) :=
      (integrable_const 1).sub hq_int
    have hq1 : Integrable (fun θ : Fin 2 → ℝ ↦ (1 / (G.degree i : ℝ)) * (1 - q θ))
        (P.posteriorMeasure y) := h1mq.const_mul _
    rw [integral_sub hq1 (hθ_int 1), integral_const_mul, integral_sub (integrable_const 1) hq_int,
      integral_const, probReal_univ, one_smul, integral_div,
      P.integral_eval_posteriorMeasure y 1]
    rfl

/-- **Exact Expected-Payoff Disintegration** (Section IV, Equation (15)):
for any measurable policy `γ_i` and any strategy profile `Γ` measurable on `G.neighborFinset i`,
agent `i`'s actual expected payoff `expectedPayoff G P i γ_i Γ` equals the `obsMarginalMeasure`
integral of the conditional expected utility (`condExpectedUtilityTask1` or `2`). -/
theorem expectedPayoff_eq_integral_obsMarginalMeasure {N : ℕ} (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (P : GaussianGameParams) (i : Fin N)
    {γ_i : Policy} (hγ_i : Measurable γ_i) {Γ : StrategyProfile N}
    (hΓ : ∀ j ∈ G.neighborFinset i, Measurable (Γ j)) :
    expectedPayoff G P i γ_i Γ =
      ∫ y, (if γ_i y = task1 then
          condExpectedUtilityTask1 G i (fun j ↦ neighborBelief P (Γ j) y)
            (fun t ↦ P.posteriorMean t (y t))
        else
          condExpectedUtilityTask2 G i (fun j ↦ neighborBelief P (Γ j) y)
            (fun t ↦ P.posteriorMean t (y t))) ∂P.obsMarginalMeasure := by
  let term (j : Fin N) (ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ)) : ℝ :=
    pairwiseUtility G ω.1 i (γ_i (agentObs i ω)) (Γ j (agentObs j ω))
  have hmp_fst : MeasurePreserving Prod.fst (P.exogenousMeasure N) P.priorMeasure := by
    rw [GaussianGameParams.exogenousMeasure_def]
    exact measurePreserving_fst
  have h_exo_abs (t : Fin 2) :
      Integrable (fun ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ) ↦ |ω.1 t|)
        (P.exogenousMeasure N) :=
    hmp_fst.integrable_comp_of_integrable (integrable_abs_eval_priorMeasure P t)
  have hterm_int (j : Fin N) (hj : j ∈ G.neighborFinset i) :
      Integrable (term j) (P.exogenousMeasure N) := by
    have hmeas : Measurable (term j) :=
      measurable_pairwiseUtility_eval G i measurable_fst
        (hγ_i.comp (measurable_agentObs i)) ((hΓ j hj).comp (measurable_agentObs j))
    have hdom : Integrable (fun ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ) ↦
        1 / (G.degree i : ℝ) + (|ω.1 0| + |ω.1 1|) / (N : ℝ)) (P.exogenousMeasure N) :=
      (integrable_const _).add (((h_exo_abs 0).add (h_exo_abs 1)).div_const (N : ℝ))
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_pairwiseUtility_le G ω.1 i (γ_i (agentObs i ω)) (Γ j (agentObs j ω))
  have hsum_exo : expectedPayoff G P i γ_i Γ =
      ∑ j ∈ G.neighborFinset i, ∫ ω, term j ω ∂(P.exogenousMeasure N) := by
    rw [expectedPayoff_def]
    simp_rw [localUtility_def, realizedActions_apply]
    exact integral_finsetSum _ hterm_int
  have hsingle (j : Fin N) (hj : j ∈ G.neighborFinset i) :
      (∫ ω, term j ω ∂(P.exogenousMeasure N)) =
        ∫ y, (if γ_i y = task1 then
            (1 / (G.degree i : ℝ)) * neighborBelief P (Γ j) y - P.posteriorMean 0 (y 0) / (N : ℝ)
          else
            (1 / (G.degree i : ℝ)) * (1 - neighborBelief P (Γ j) y) -
              P.posteriorMean 1 (y 1) / (N : ℝ)) ∂P.obsMarginalMeasure := by
    have hji : j ≠ i := ((G.mem_neighborFinset i j).mp hj).ne'
    let F : ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × (Fin 2 → ℝ) → ℝ :=
      fun q ↦ pairwiseUtility G q.1.2 i (γ_i q.1.1) (Γ j (fun t ↦ q.1.2 t + q.2 t))
    have hF_meas : Measurable F := by
      refine measurable_pairwiseUtility_eval G i (measurable_snd.comp measurable_fst)
        (hγ_i.comp (measurable_fst.comp measurable_fst)) ?_
      refine (hΓ j hj).comp (measurable_pi_iff.mpr fun t ↦ ?_)
      exact ((measurable_pi_apply t).comp (measurable_snd.comp measurable_fst)).add
        ((measurable_pi_apply t).comp measurable_snd)
    have hφ_meas : Measurable (fun ω : (Fin 2 → ℝ) × (Fin N → Fin 2 → ℝ) ↦
        ((agentObs i ω, ω.1), ω.2 j)) :=
      ((measurable_agentObs i).prodMk measurable_fst).prodMk
        ((measurable_pi_apply j).comp measurable_snd)
    have hmap := map_agentObs_fst_noise_exogenousMeasure P hji
    have hterm_F : (fun ω ↦ F ((agentObs i ω, ω.1), ω.2 j)) = term j := by
      funext ω; simp [F, term, agentObs_def]
    have hF_int :
        Integrable F ((P.obsMarginalMeasure ⊗ₘ P.posteriorKernel).prod P.noiseVecMeasure) := by
      rw [← hmap, integrable_map_measure hF_meas.aestronglyMeasurable hφ_meas.aemeasurable]
      simpa only [Function.comp_def, hterm_F] using hterm_int j hj
    have hint1 :
        (∫ ω, term j ω ∂(P.exogenousMeasure N)) =
          ∫ q, F q ∂((P.obsMarginalMeasure ⊗ₘ P.posteriorKernel).prod P.noiseVecMeasure) := by
      rw [← hmap, integral_map hφ_meas.aemeasurable hF_meas.aestronglyMeasurable]
      simp only [hterm_F]
    have hint2 :
        (∫ q, F q ∂((P.obsMarginalMeasure ⊗ₘ P.posteriorKernel).prod P.noiseVecMeasure)) =
          ∫ yθ, (∫ z, F (yθ, z) ∂P.noiseVecMeasure)
            ∂(P.obsMarginalMeasure ⊗ₘ P.posteriorKernel) :=
      integral_prod F hF_int
    have hint3 :
        (∫ yθ, (∫ z, F (yθ, z) ∂P.noiseVecMeasure)
            ∂(P.obsMarginalMeasure ⊗ₘ P.posteriorKernel)) =
          ∫ y, ∫ θ, (∫ z, F ((y, θ), z) ∂P.noiseVecMeasure) ∂P.posteriorKernel y
            ∂P.obsMarginalMeasure :=
      Measure.integral_compProd hF_int.integral_prod_left
    rw [hint1, hint2, hint3]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [P.posteriorKernel_apply]
    exact integral_pairwiseUtility_noise_posterior G P i (hΓ j hj) (γ_i y) y
  have hy_term_int (j : Fin N) (hj : j ∈ G.neighborFinset i) :
      Integrable (fun y ↦ if γ_i y = task1 then
          (1 / (G.degree i : ℝ)) * neighborBelief P (Γ j) y - P.posteriorMean 0 (y 0) / (N : ℝ)
        else
          (1 / (G.degree i : ℝ)) * (1 - neighborBelief P (Γ j) y) -
            P.posteriorMean 1 (y 1) / (N : ℝ)) P.obsMarginalMeasure := by
    have hm1 : Measurable (fun y : Fin 2 → ℝ ↦
        (1 / (G.degree i : ℝ)) * neighborBelief P (Γ j) y - P.posteriorMean 0 (y 0) / (N : ℝ)) := by
      simp_rw [GaussianGameParams.posteriorMean_def]
      exact (measurable_const.mul (measurable_neighborBelief P (hΓ j hj))).sub
        ((measurable_const.mul (measurable_pi_apply (0 : Fin 2))).div_const _)
    have hm2 : Measurable (fun y : Fin 2 → ℝ ↦
        (1 / (G.degree i : ℝ)) * (1 - neighborBelief P (Γ j) y) -
          P.posteriorMean 1 (y 1) / (N : ℝ)) := by
      simp_rw [GaussianGameParams.posteriorMean_def]
      exact (measurable_const.mul (measurable_const.sub
        (measurable_neighborBelief P (hΓ j hj)))).sub
        ((measurable_const.mul (measurable_pi_apply (1 : Fin 2))).div_const _)
    have hmeas : Measurable (fun y : Fin 2 → ℝ ↦ if γ_i y = task1 then
        (1 / (G.degree i : ℝ)) * neighborBelief P (Γ j) y - P.posteriorMean 0 (y 0) / (N : ℝ)
      else
        (1 / (G.degree i : ℝ)) * (1 - neighborBelief P (Γ j) y) -
          P.posteriorMean 1 (y 1) / (N : ℝ)) :=
      Measurable.ite (p := fun y ↦ γ_i y = task1) (hγ_i (measurableSet_singleton task1)) hm1 hm2
    have hdom : Integrable (fun y : Fin 2 → ℝ ↦
        1 / (G.degree i : ℝ) + (|y 0| + |y 1|) / (N : ℝ)) P.obsMarginalMeasure :=
      (integrable_const _).add
        (((integrable_abs_eval_obsMarginalMeasure P 0).add
          (integrable_abs_eval_obsMarginalMeasure P 1)).div_const (N : ℝ))
    refine hdom.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_eq_abs]
    have hb0 : 0 ≤ neighborBelief P (Γ j) y := neighborBelief_nonneg P (Γ j) y
    have hb1 : neighborBelief P (Γ j) y ≤ 1 := neighborBelief_le_one P (Γ j) y
    have hd0 : |P.posteriorMean 0 (y 0)| ≤ |y 0| := by
      rw [GaussianGameParams.posteriorMean_def, abs_mul,
        abs_of_pos (P.posteriorShrinkage_pos 0)]
      exact mul_le_of_le_one_left (abs_nonneg _) (P.posteriorShrinkage_lt_one 0).le
    have hd1 : |P.posteriorMean 1 (y 1)| ≤ |y 1| := by
      rw [GaussianGameParams.posteriorMean_def, abs_mul,
        abs_of_pos (P.posteriorShrinkage_pos 1)]
      exact mul_le_of_le_one_left (abs_nonneg _) (P.posteriorShrinkage_lt_one 1).le
    have hdeg : (0 : ℝ) ≤ 1 / (G.degree i : ℝ) := by positivity
    have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    split_ifs
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hdeg, abs_of_nonneg hb0, abs_div, abs_of_nonneg hN]
      have h1 : 1 / (G.degree i : ℝ) * neighborBelief P (Γ j) y ≤ 1 / (G.degree i : ℝ) :=
        mul_le_of_le_one_right hdeg hb1
      have h2 : |P.posteriorMean 0 (y 0)| / (N : ℝ) ≤ (|y 0| + |y 1|) / (N : ℝ) := by
        gcongr; linarith [abs_nonneg (y 1)]
      linarith
    · refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hdeg, abs_of_nonneg (sub_nonneg.mpr hb1), abs_div,
        abs_of_nonneg hN]
      have h1 : 1 / (G.degree i : ℝ) * (1 - neighborBelief P (Γ j) y) ≤ 1 / (G.degree i : ℝ) :=
        mul_le_of_le_one_right hdeg (by linarith)
      have h2 : |P.posteriorMean 1 (y 1)| / (N : ℝ) ≤ (|y 0| + |y 1|) / (N : ℝ) := by
        gcongr; linarith [abs_nonneg (y 0)]
      linarith
  rw [hsum_exo, Finset.sum_congr rfl hsingle, ← integral_finsetSum _ hy_term_int]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  split_ifs with h
  · simp only [condExpectedUtilityTask1_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
  · simp only [condExpectedUtilityTask2_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

end Papers.arxiv_2212_10968
