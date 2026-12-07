module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonin Della Noce, Paul-Henry Cournède,
   "Analysis of the dynamics induced by a competition index in a heterogeneous population of
   plants: from an individual-based model to a macroscopic model", arXiv:2207.01748,
   https://arxiv.org/abs/2207.01748. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.ODE.PicardLindelof
public import Papers.arxiv_2207_01748.FinitePopulation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Population Empirical Measure and Empirical Flow

Formalization of Section 3.1 (Definition 1, Proposition 2, Eqs. (13)–(19)) and the empirical flow
variation-of-constants representation (Appendix A.1, Eq. (71)) of Della Noce and Cournède
(`arXiv:2207.01748`).

## Main declarations

* `Papers.arxiv_2207_01748.populationEmpiricalMeasure` — Definition 1 (Eq. (13)):
  the empirical probability measure `μ̂_N(t, z⁰_{1:N})`.
* `Papers.arxiv_2207_01748.meanCompetitionPotential` and
  `Papers.arxiv_2207_01748.empiricalCompetitionIndex` — the measure-valued competition
  potential and finite-sample corrected index `Ĉ_N(s, x, μ̂_N(t))` (Eq. (16)), together with
  bounds `empiricalCompetitionIndex_populationEmpiricalMeasure_bounds` (Eq. (18)) and exact
  particle evaluation `empiricalCompetitionIndex_populationEmpiricalMeasure_eq_finite`.
* `Papers.arxiv_2207_01748.effectiveGamma` — the effective damping rate
  `γ_N(θ) = γ (1 - log(S / sₘ) / (2 (N - 1) Rₘ))` (Eq. (71)).
* `Papers.arxiv_2207_01748.existsUnique_empiricalFlow`,
  `Papers.arxiv_2207_01748.empiricalFlow`, `Papers.arxiv_2207_01748.empiricalFlow_bounds`,
  `Papers.arxiv_2207_01748.empiricalFlow_eq_finitePlantSol`,
  `Papers.arxiv_2207_01748.populationEmpiricalMeasure_eq_map_empiricalFlow`, and
  `Papers.arxiv_2207_01748.empiricalFlow_integral_eq` — Proposition 2
  (`schneider_article.tex:439-471`), uniform bounds Eq. (19), pushforward property Eq. (14),
  and integral formula Eq. (71).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped NNReal Topology

namespace Papers.arxiv_2207_01748

noncomputable section

/-! ### Definition 1: Population empirical measure and empirical competition index -/

/-- **Definition 1 (Eq. (13), `schneider_article.tex:413-416`)**: the population empirical
probability measure
`μ̂_N(t, z⁰_{1:N}) = (1 / N) ∑_{i=1}^N δ_{(s_i(t), x_i, S_i, γ_i)}` on `ℝ × ℝ² × ℝ × ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def populationEmpiricalMeasure {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (t : ℝ) :
    ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :=
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin N ↦
    (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t i,
     x i, S i, γ i)

lemma populationEmpiricalMeasure_def {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (t : ℝ) :
    populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ t =
      have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      TauCeti.Probability.empiricalMeasureOfFintype fun i : Fin N ↦
        (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t i,
         x i, S i, γ i) :=
  rfl

/-- Average pairwise competition potential `∫ C(s, s', ‖x - x'‖) dμ(s', x', S', γ')`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanCompetitionPotential (sₘ Rₘ σᵣ σₓ : ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) : ℝ :=
  ∫ z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
    competitionPotential sₘ Rₘ σᵣ σₓ s z.1 ‖x - z.2.1‖ ∂(μ : Measure _)

lemma meanCompetitionPotential_def (sₘ Rₘ σᵣ σₓ : ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x μ =
      ∫ z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ,
        competitionPotential sₘ Rₘ σᵣ σₓ s z.1 ‖x - z.2.1‖ ∂(μ : Measure _) :=
  rfl

/-- **Equation (16) (`schneider_article.tex:458`)**: empirical competition index
`Ĉ_N(s, x, μ) = (N / (N - 1)) ∫ C(s, s', ‖x - x'‖) dμ - C(s, s, 0) / (N - 1)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalCompetitionIndex (N : ℕ) (sₘ Rₘ σᵣ σₓ : ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) : ℝ :=
  ((N : ℝ) / ((N : ℝ) - 1)) * meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x μ -
    competitionPotential sₘ Rₘ σᵣ σₓ s s 0 / ((N : ℝ) - 1)

lemma empiricalCompetitionIndex_def (N : ℕ) (sₘ Rₘ σᵣ σₓ : ℝ)
    (s : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)) :
    empiricalCompetitionIndex N sₘ Rₘ σᵣ σₓ s x μ =
      ((N : ℝ) / ((N : ℝ) - 1)) * meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x μ -
        competitionPotential sₘ Rₘ σᵣ σₓ s s 0 / ((N : ℝ) - 1) :=
  rfl

private lemma measurable_competitionPotential_snd (sₘ Rₘ σᵣ σₓ s : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun z : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ ↦
      competitionPotential sₘ Rₘ σᵣ σₓ s z.1 ‖x₀ - z.2.1‖) := by
  simp_rw [competitionPotential_def]
  refine Measurable.mul ?_ ?_
  · refine Measurable.div ?_ ?_
    · exact Real.measurable_log.comp (measurable_fst.div_const sₘ)
    · exact measurable_const.mul (measurable_const.add
        ((continuous_norm.measurable.comp
          (measurable_const.sub (measurable_fst.comp measurable_snd))).pow_const 2
          |>.div_const _))
  · refine measurable_const.add (Real.continuous_tanh.measurable.comp ?_)
    exact (Real.measurable_log.comp (measurable_fst.div_const s)).div_const σᵣ

theorem meanCompetitionPotential_populationEmpiricalMeasure {N : ℕ} (hN : 2 ≤ N)
    (sₘ Rₘ σᵣ σₓ : ℝ) (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (t : ℝ) {s : ℝ} (_hs : 0 < s) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let s_sol := finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
    meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x₀
        (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ t) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ s (s_sol t j) ‖x₀ - x j‖ := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  dsimp [meanCompetitionPotential, populationEmpiricalMeasure]
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype
    (measurable_competitionPotential_snd sₘ Rₘ σᵣ σₓ s x₀).stronglyMeasurable]
  simp [Fintype.card_fin, smul_eq_mul]

theorem meanCompetitionPotential_populationEmpiricalMeasure_mem_Icc {N : ℕ} (hN : 2 ≤ N)
    (sₘ Rₘ σᵣ σₓ : ℝ) (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : 0 < s) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let μ := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ t
    0 ≤ meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x₀ μ ∧
      meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x₀ μ ≤ 1 := by
  intro μ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  rw [meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ t hs x₀]
  have hmem := fun j ↦
    finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ ht j
  constructor
  · refine mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ ?_)
    exact competitionPotential_nonneg hsₘ hRₘ (hmem j).1.le
  · calc (N : ℝ)⁻¹ * ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ s _ ‖x₀ - x j‖
        ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr hN_pos.le)
          exact competitionPotential_le_one hsₘ hRₘ (hmem j).1.le
            ((hmem j).2.le.trans (hS_high j).le)
      _ = (N : ℝ)⁻¹ * (N : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hN_pos.ne'

/-- **Equation (18) (`schneider_article.tex:479-480`)**: bounds on `Ĉ_N(s, x₀, μ̂_N(t))` for any
`s > 0`, `x₀ ∈ ℝ²`, and `t ≥ 0`. -/
theorem empiricalCompetitionIndex_populationEmpiricalMeasure_bounds {N : ℕ} (hN : 2 ≤ N)
    (sₘ Rₘ σᵣ σₓ : ℝ) (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) {s : ℝ} (hs : 0 < s) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    let μ := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ t;
    -(Real.log (s / sₘ) / (2 * Rₘ * ((N : ℝ) - 1))) ≤
      empiricalCompetitionIndex N sₘ Rₘ σᵣ σₓ s x₀ μ ∧
    empiricalCompetitionIndex N sₘ Rₘ σᵣ σₓ s x₀ μ ≤
      (N : ℝ) / ((N : ℝ) - 1) -
        Real.log (s / sₘ) / (2 * Rₘ * ((N : ℝ) - 1)) := by
  intro μ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  obtain ⟨hc0, hc1⟩ := meanCompetitionPotential_populationEmpiricalMeasure_mem_Icc hN sₘ Rₘ σᵣ σₓ
    hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ ht hs x₀
  dsimp [empiricalCompetitionIndex]
  rw [competitionPotential_self_zero sₘ Rₘ σᵣ σₓ s]
  have hdiv : Real.log (s / sₘ) / (2 * Rₘ) / ((N : ℝ) - 1) =
      Real.log (s / sₘ) / (2 * Rₘ * ((N : ℝ) - 1)) := div_div _ _ _
  rw [hdiv]
  have hratio_nonneg : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) := div_nonneg hN_pos.le hN1.le
  constructor
  · have : 0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) * meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x₀ _ :=
      mul_nonneg hratio_nonneg hc0
    linarith
  · have : ((N : ℝ) / ((N : ℝ) - 1)) * meanCompetitionPotential sₘ Rₘ σᵣ σₓ s x₀ _ ≤
        (N : ℝ) / ((N : ℝ) - 1) := mul_le_of_le_one_right hratio_nonneg hc1
    linarith

/-- Evaluating `Ĉ_N(s_i(t), x_i, μ̂_N(t))` recovers the `N`-plant competition index `C_i^N(t)`. -/
theorem empiricalCompetitionIndex_populationEmpiricalMeasure_eq_finite {N : ℕ} (hN : 2 ≤ N)
    (sₘ Rₘ σᵣ σₓ : ℝ) (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin N) :
    let s := finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
    let μ := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ t
    empiricalCompetitionIndex N sₘ Rₘ σᵣ σₓ (s t i) (x i) μ =
      finiteCompetitionIndex sₘ Rₘ σᵣ σₓ x (s t) i := by
  intro s μ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have hsi_pos : 0 < s t i := hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
    x s₀ S γ hs₀_low hs₀_high hS_high hγ ht i).1
  dsimp [empiricalCompetitionIndex]
  rw [meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ t hsi_pos (x i), finiteCompetitionIndex_def]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun j : Fin N ↦ competitionPotential sₘ Rₘ σᵣ σₓ (s t i) (s t j) ‖x i - x j‖)
    (Finset.mem_univ i)
  rw [← hsplit, sub_self, norm_zero]
  have hmul_cancel : ((N : ℝ) / ((N : ℝ) - 1)) * ((N : ℝ)⁻¹ *
      (competitionPotential sₘ Rₘ σᵣ σₓ (s t i) (s t i) 0 +
        ∑ j ∈ Finset.univ.erase i,
          competitionPotential sₘ Rₘ σᵣ σₓ (s t i) (s t j) ‖x i - x j‖)) =
      competitionPotential sₘ Rₘ σᵣ σₓ (s t i) (s t i) 0 / ((N : ℝ) - 1) +
      ((N : ℝ) - 1)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        competitionPotential sₘ Rₘ σᵣ σₓ (s t i) (s t j) ‖x i - x j‖ := by
    field_simp [hN_pos.ne', hN1.ne']
  rw [hmul_cancel]
  ring

/-! ### Proposition 2: Empirical flow `ŝ_N` -/

/-- Effective damping rate `γ_N(θ) = γ (1 - log(S / sₘ) / (2 (N - 1) Rₘ))` (`schneider_article.tex`,
Appendix A.1, Eq. (71)). -/
@[expose, nolint defsWithUnderscore]
def effectiveGamma (N : ℕ) (sₘ Rₘ S γ : ℝ) : ℝ :=
  γ * (1 - Real.log (S / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ))

lemma effectiveGamma_def (N : ℕ) (sₘ Rₘ S γ : ℝ) :
    effectiveGamma N sₘ Rₘ S γ = γ * (1 - Real.log (S / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ)) :=
  rfl

theorem effectiveGamma_bounds {N : ℕ} (hN : 2 ≤ N) {sₘ Rₘ S γ : ℝ}
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hS_low : sₘ < S) (hS_high : S < sₘ * Real.exp Rₘ)
    (hγ : 0 < γ) :
    γ / 2 < effectiveGamma N sₘ Rₘ S γ ∧ effectiveGamma N sₘ Rₘ S γ < γ := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have hR_pos : 0 < Real.log (S / sₘ) := Real.log_pos ((one_lt_div hsₘ).mpr hS_low)
  have hR_lt : Real.log (S / sₘ) < Rₘ := by
    rw [← Real.log_exp Rₘ]
    exact Real.log_lt_log (div_pos (hsₘ.trans hS_low) hsₘ)
      ((div_lt_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS_high))
  have hden_pos : 0 < 2 * ((N : ℝ) - 1) * Rₘ := by positivity
  have hfrac_pos : 0 < Real.log (S / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) := div_pos hR_pos hden_pos
  have hfrac_lt : Real.log (S / sₘ) / (2 * ((N : ℝ) - 1) * Rₘ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hden_pos (by norm_num)]
    nlinarith
  dsimp [effectiveGamma]
  constructor <;> nlinarith

/-- Right-hand side of the empirical flow ODE (Eq. (16)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def empiricalFlowRhs (N : ℕ) (sₘ Rₘ σᵣ σₓ : ℝ)
    (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) (s : ℝ) : ℝ :=
  θ.2.2 * s * (Real.log (θ.2.1 / sₘ) *
    (1 - empiricalCompetitionIndex N sₘ Rₘ σᵣ σₓ s θ.1 μ) - Real.log (s / sₘ))

lemma empiricalFlowRhs_def (N : ℕ) (sₘ Rₘ σᵣ σₓ : ℝ)
    (μ : ProbabilityMeasure (ℝ × EuclideanSpace ℝ (Fin 2) × ℝ × ℝ))
    (θ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) (s : ℝ) :
    empiricalFlowRhs N sₘ Rₘ σᵣ σₓ μ θ s =
      θ.2.2 * s * (Real.log (θ.2.1 / sₘ) *
        (1 - empiricalCompetitionIndex N sₘ Rₘ σᵣ σₓ s θ.1 μ) - Real.log (s / sₘ)) :=
  rfl

private lemma exists_local_nonautonomous_ode {f : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hf_cont : ∀ u : ℝ, ContinuousOn (fun t ↦ f t u) (Ici 0))
    (hf_lip : ∀ t ≥ 0, LipschitzWith K (f t)) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, y t₀ = y₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + 1 / ((K : ℝ) + 1)),
        HasDerivWithinAt y (f t (y t)) (Icc t₀ (t₀ + 1 / ((K : ℝ) + 1))) t := by
  let δ : ℝ := 1 / ((K : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hsub_ici : Icc t₀ (t₀ + δ) ⊆ Ici t₀ := fun _ ht ↦ ht.1
  have hsub_zero : Ici t₀ ⊆ Ici 0 := fun _ ht ↦ ht₀.trans ht
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf_cont y₀).mono (hsub_ici.trans hsub_zero))
  let Mpos : ℝ := max M 0
  let aval : ℝ := Mpos + 1
  let Lval : ℝ := Mpos + (K : ℝ) * aval
  let a : ℝ≥0 := ⟨aval, by positivity⟩
  let L : ℝ≥0 := ⟨Lval, by positivity⟩
  have hpl : IsPicardLindelof f (⟨t₀, ⟨le_rfl, le_add_of_nonneg_right hδ.le⟩⟩ : Icc t₀ (t₀ + δ))
      y₀ a 0 L K := by
    refine
      { lipschitzOnWith := fun t ht ↦ (hf_lip t (ht₀.trans ht.1)).lipschitzOnWith.mono
          (subset_univ _)
        continuousOn := fun u _ ↦ (hf_cont u).mono (hsub_ici.trans hsub_zero)
        norm_le := fun t ht u hu ↦ ?_
        mul_max_le := ?_ }
    · have hdist : dist u y₀ ≤ aval := Metric.mem_closedBall.mp hu
      have hstep := (hf_lip t (ht₀.trans ht.1)).dist_le_mul u y₀
      rw [Real.dist_eq] at hstep
      have hfy₀ : ‖f t y₀‖ ≤ Mpos := (hM t ht).trans (le_max_left _ _)
      calc ‖f t u‖ ≤ ‖f t u - f t y₀‖ + ‖f t y₀‖ := norm_le_norm_sub_add _ _
        _ ≤ (K : ℝ) * dist u y₀ + Mpos := by
            gcongr
            exact Real.norm_eq_abs _ ▸ hstep
        _ ≤ (K : ℝ) * aval + Mpos := by gcongr
        _ = (L : ℝ) := by change (K : ℝ) * aval + Mpos = Lval; dsimp [Lval]; ring
    · have hbound : (L : ℝ) * max ((t₀ + δ) - t₀) (t₀ - t₀) ≤ (a : ℝ) - (0 : ℝ≥0) := by
        change Lval * max ((t₀ + δ) - t₀) (t₀ - t₀) ≤ aval - 0
        dsimp [Lval, aval, δ]
        rw [add_sub_cancel_left, sub_self, max_eq_left hδ.le, sub_zero]
        have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
        have hnum : Mpos + (K : ℝ) * (Mpos + 1) ≤ ((K : ℝ) + 1) * (Mpos + 1) := by
          nlinarith [le_max_right M 0]
        calc (Mpos + (K : ℝ) * (Mpos + 1)) * (1 / ((K : ℝ) + 1))
            = (Mpos + (K : ℝ) * (Mpos + 1)) / ((K : ℝ) + 1) := by ring
          _ ≤ (((K : ℝ) + 1) * (Mpos + 1)) / ((K : ℝ) + 1) := by gcongr
          _ = Mpos + 1 := mul_div_cancel_left₀ _ hK1.ne'
      exact hbound
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem exists_global_nonautonomous_ode {f : ℝ → ℝ → ℝ} {K : ℝ≥0}
    (hf_cont : ∀ u : ℝ, ContinuousOn (fun t ↦ f t u) (Ici 0))
    (hf_lip : ∀ t ≥ 0, LipschitzWith K (f t)) (y₀ : ℝ) :
    ∃ y : ℝ → ℝ, y 0 = y₀ ∧ ∀ t ≥ 0, HasDerivAt y (f t (y t)) t := by
  classical
  let δ : ℝ := 1 / ((K : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hex : ∀ (n : ℕ) (y : ℝ), ∃ seg : ℝ → ℝ, seg ((n : ℝ) * δ) = y ∧
      ∀ t ∈ Icc ((n : ℝ) * δ) ((n : ℝ) * δ + δ),
        HasDerivWithinAt seg (f t (seg t)) (Icc ((n : ℝ) * δ) ((n : ℝ) * δ + δ)) t :=
    fun n y ↦ exists_local_nonautonomous_ode hf_cont hf_lip (by positivity) y
  choose seg hseg0 hsegd using hex
  let pt : ℕ → ℝ := Nat.rec y₀ (fun n y ↦ seg n y (((n + 1 : ℕ) : ℝ) * δ))
  have hpt0 : pt 0 = y₀ := rfl
  have hpt_succ : ∀ n, pt (n + 1) = seg n (pt n) (((n + 1 : ℕ) : ℝ) * δ) := fun _ ↦ rfl
  let y : ℝ → ℝ := fun t ↦
    if t < 0 then y₀ + t * f 0 y₀
    else seg (Nat.floor (t / δ)) (pt (Nat.floor (t / δ))) t
  have hy_nonneg : ∀ t ≥ 0, y t = seg (Nat.floor (t / δ)) (pt (Nat.floor (t / δ))) t := by
    intro t ht; simp [y, not_lt.mpr ht]
  have hy_seg : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      y t = seg n (pt n) t := by
    intro n t ht
    have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
    rw [hy_nonneg t ht0]
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hfl : Nat.floor ((((n + 1 : ℕ) : ℝ) * δ) / δ) = n + 1 := by
        rw [mul_div_cancel_right₀ _ hδ.ne', Nat.floor_natCast]
      rw [hfl, hpt_succ, hseg0]
    · have hge : (n : ℝ) ≤ t / δ := (le_div_iff₀ hδ).mpr ht.1
      have hlt' : t / δ < ((n + 1 : ℕ) : ℝ) := (div_lt_iff₀ hδ).mpr hlt
      have hfl : Nat.floor (t / δ) = n :=
        (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg n) hge)).mpr ⟨hge, by simpa using hlt'⟩
      rw [hfl]
  have hy0 : y 0 = y₀ := by
    have h0 : (0 : ℝ) ∈ Icc ((0 : ℕ) * δ) (((0 + 1 : ℕ) : ℝ) * δ) := by simp [hδ.le]
    rw [hy_seg 0 0 h0, hpt0]
    simpa using hseg0 0 y₀
  have hderiv_seg : ∀ n : ℕ, ∀ t ∈ Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ),
      HasDerivWithinAt y (f t (y t)) (Icc ((n : ℝ) * δ) (((n + 1 : ℕ) : ℝ) * δ)) t := by
    intro n t ht
    have htop : ((n + 1 : ℕ) : ℝ) * δ = (n : ℝ) * δ + δ := by push_cast; ring
    have hd := hsegd n (pt n) t (htop ▸ ht)
    rw [← htop] at hd
    rw [hy_seg n t ht]
    exact hd.congr (fun u hu ↦ hy_seg n u hu) (hy_seg n t ht)
  refine ⟨y, hy0, fun t ht ↦ ?_⟩
  let n : ℕ := Nat.floor (t / δ)
  have hge : (n : ℝ) * δ ≤ t := (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))
  have hlt : t < ((n + 1 : ℕ) : ℝ) * δ := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t / δ))
  rcases eq_or_lt_of_le hge with h_eq | hgt
  · rw [← h_eq]
    have hd_right : HasDerivWithinAt y (f ((n : ℝ) * δ) (y ((n : ℝ) * δ)))
        (Ici ((n : ℝ) * δ)) ((n : ℝ) * δ) :=
      (hderiv_seg n ((n : ℝ) * δ) ⟨le_rfl, by push_cast; linarith⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE (by push_cast; linarith))
    have hd_left : HasDerivWithinAt y (f ((n : ℝ) * δ) (y ((n : ℝ) * δ)))
        (Iic ((n : ℝ) * δ)) ((n : ℝ) * δ) := by
      rcases eq_or_ne n 0 with hn0 | hn
      · rw [hn0]
        simp only [Nat.cast_zero, zero_mul, hy0]
        have hlin : HasDerivWithinAt (fun u : ℝ ↦ y₀ + u * f 0 y₀) (f 0 y₀) (Iic 0) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (f 0 y₀)).const_add y₀ |>.hasDerivWithinAt
        refine hlin.congr (fun u hu ↦ ?_) (by simp [hy0])
        rcases eq_or_lt_of_le hu with rfl | hneg
        · simp [hy0]
        · simp [y, hneg]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [hm]
        exact (hderiv_seg m (((m + 1 : ℕ) : ℝ) * δ)
          ⟨by push_cast; linarith, le_rfl⟩).mono_of_mem_nhdsWithin
          (Icc_mem_nhdsLE (by push_cast; linarith))
    have hunion := hd_left.union hd_right
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  · exact (hderiv_seg n t ⟨hgt.le, hlt.le⟩).hasDerivAt (Icc_mem_nhds hgt hlt)

/-- Clamped logarithmic vector field governing the empirical flow `r(t) = log(ŝ_N(t) / sₘ)`
(`schneider_article.tex`, Appendix A.1, Eq. (71)). -/
@[nolint defsWithUnderscore]
noncomputable def clampedLogEmpField {N : ℕ} (Rₘ σᵣ σₓ : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (r_sol : ℝ → Fin N → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (R₀ γ₀ : ℝ) (t r : ℝ) : ℝ :=
  let cr := max (-2 * Rₘ) (min (2 * Rₘ) r)
  let avg := (N : ℝ)⁻¹ * ∑ j : Fin N, logCompetitionPotential Rₘ σᵣ σₓ cr (r_sol t j) ‖x₀ - x j‖
  γ₀ * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) * avg) - effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * r

theorem clampedLogEmpField_lipschitz {N : ℕ} (hN : 2 ≤ N) {Rₘ σᵣ : ℝ} (σₓ : ℝ)
    (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (r_sol : ℝ → Fin N → ℝ) (hr_sol : ∀ t : ℝ, ∀ j, r_sol t j ∈ Icc 0 Rₘ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) {R₀ γ₀ : ℝ} (hR₀_pos : 0 < R₀) (hR₀_lt : R₀ < Rₘ)
    (hγ₀ : 0 < γ₀) :
    ∃ K : ℝ≥0, ∀ t : ℝ,
      LipschitzWith K (clampedLogEmpField Rₘ σᵣ σₓ x r_sol x₀ R₀ γ₀ t) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
    linarith
  have heff := effectiveGamma_bounds hN zero_lt_one hRₘ (Real.one_lt_exp_iff.mpr hR₀_pos)
    (by simpa using Real.exp_lt_exp.mpr hR₀_lt) hγ₀
  have heff_pos : 0 < effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ := by linarith
  let Kpot : ℝ := 1 / Rₘ + 1 / (2 * σᵣ)
  have hKpot_nonneg : 0 ≤ Kpot := by positivity
  let K : ℝ := γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) * Kpot +
    effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀
  have hK_nonneg : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨⟨K, hK_nonneg⟩, fun t ↦ LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  dsimp [clampedLogEmpField]
  let cu : ℝ := max (-2 * Rₘ) (min (2 * Rₘ) u)
  let cv : ℝ := max (-2 * Rₘ) (min (2 * Rₘ) v)
  have hc_diff : |cu - cv| ≤ |u - v| := by
    have h := (clampBox_lipschitz (-2 * Rₘ) (2 * Rₘ)).dist_le_mul u v
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h
    exact h
  have hsum_diff : |(N : ℝ)⁻¹ * ∑ j : Fin N,
        logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| ≤ Kpot * |u - v| := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hN_pos)]
    have hsum : |∑ j : Fin N, (logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
        logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖)| ≤
        (N : ℝ) * (Kpot * |u - v|) := by
      calc |∑ j : Fin N, _|
          ≤ ∑ j : Fin N, |logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
              logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin N, (Kpot * |u - v|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hb := logCompetitionPotential_lipschitz_in_box (σₓ := σₓ)
              (r₁ := cu) (r₂ := cv) hRₘ hσᵣ ‖x₀ - x j‖ (hr_sol t j) (hr_sol t j)
            rw [sub_self, abs_zero, add_zero] at hb
            exact hb.trans (mul_le_mul_of_nonneg_left hc_diff hKpot_nonneg)
        _ = (N : ℝ) * (Kpot * |u - v|) := by simp
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (Kpot * |u - v|)) := by gcongr
      _ = Kpot * |u - v| := inv_mul_cancel_left₀ hN_pos.ne' _
  have heq : (γ₀ * R₀ * (1 - (N : ℝ) / ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * ∑ j,
        logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖)) -
        effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * u) -
      (γ₀ * R₀ * (1 - (N : ℝ) / ((N : ℝ) - 1) * ((N : ℝ)⁻¹ * ∑ j,
        logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖)) -
        effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * v) =
      γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
        ((N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖ -
         (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖) -
      effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v) := by ring
  rw [heq]
  have habs1 : |γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
      ((N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖ -
       (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖)| =
      γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
        |(N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
         (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| := by
    rw [abs_mul, abs_of_nonneg (by positivity), abs_sub_comm]
  have habs2 : |effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v)| =
      effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * |u - v| := by
    rw [abs_mul, abs_of_pos heff_pos]
  calc |γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) * _ -
          effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v)|
      ≤ |γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) * _| +
          |effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * (u - v)| := abs_sub _ _
    _ = γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) *
          |(N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cu (r_sol t j) ‖x₀ - x j‖ -
           (N : ℝ)⁻¹ * ∑ j, logCompetitionPotential Rₘ σᵣ σₓ cv (r_sol t j) ‖x₀ - x j‖| +
          effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * |u - v| := by rw [habs1, habs2]
    _ ≤ γ₀ * R₀ * ((N : ℝ) / ((N : ℝ) - 1)) * (Kpot * |u - v|) +
          effectiveGamma N 1 Rₘ (Real.exp R₀) γ₀ * |u - v| := by gcongr
    _ = K * |u - v| := by dsimp [K]; ring

/-- **Proposition 2 (`schneider_article.tex:439-471`)**: global existence and uniqueness of the
empirical flow `ŝ_N(t, s⁰, θ₀, z⁰_{1:N})` on `[0, ∞)` (extended constantly to `(-∞, 0)`), together
with uniform positive upper and lower bounds (Eq. (19)). -/
theorem existsUnique_empiricalFlow {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
    (hs_init_low : sₘ < s_init) (hs_init_high : s_init < θ₀.2.1)
    (hS₀_high : θ₀.2.1 < sₘ * Real.exp Rₘ) (hγ₀ : 0 < θ₀.2.2) :
    let μ := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ
    ∃! f : ℝ → ℝ,
      (∀ t < 0, f t = s_init) ∧
      f 0 = s_init ∧
      (∀ t ≥ 0, HasDerivWithinAt f (empiricalFlowRhs N sₘ Rₘ σᵣ σₓ (μ t) θ₀ (f t)) (Ici 0) t) ∧
      (∀ t ≥ 0,
        sₘ * Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) ≤ f t ∧
        f t ≤ sₘ * Real.exp ((6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ)) := by
  intro μ
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have h2N3 : (0 : ℝ) < 2 * (N : ℝ) - 3 := by linarith
  let s_sol := finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
  let r_sol : ℝ → Fin N → ℝ := fun t j ↦ Real.log (s_sol t j / sₘ)
  have hr_sol_mem : ∀ t : ℝ, ∀ j, r_sol t j ∈ Icc 0 Rₘ := by
    intro t j
    have hmem_s : s_sol t j ∈ Ioo sₘ (S j) := by
      rcases lt_or_ge t 0 with hneg | ht
      · obtain ⟨s_ex, ⟨hs_neg, _, _, _⟩, hs_uniq⟩ := existsUnique_finitePlantSol hN sₘ Rₘ σᵣ σₓ
          hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ
        have hs_eq : s_sol = s_ex := hs_uniq _
          (Classical.choose_spec (existsUnique_finitePlantSol hN sₘ Rₘ σᵣ σₓ
            hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ)).1
        rw [hs_eq, hs_neg t hneg]
        exact ⟨hs₀_low j, hs₀_high j⟩
      · exact finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ ht j
    obtain ⟨h1, h2⟩ := hmem_s
    refine ⟨Real.log_nonneg ((one_le_div hsₘ).mpr h1.le), ?_⟩
    have hlt_R : r_sol t j < Rₘ := by
      dsimp [r_sol]
      rw [← Real.log_exp Rₘ]
      exact Real.log_lt_log (div_pos (hsₘ.trans h1) hsₘ)
        ((div_lt_iff₀ hsₘ).mpr (by simpa [mul_comm] using h2.trans (hS_high j)))
    exact hlt_R.le
  let R₀ : ℝ := Real.log (θ₀.2.1 / sₘ)
  let r₀ : ℝ := Real.log (s_init / sₘ)
  have hS₀_pos : 0 < θ₀.2.1 := hsₘ.trans (hs_init_low.trans hs_init_high)
  have hs_init_pos : 0 < s_init := hsₘ.trans hs_init_low
  have hR₀_pos : 0 < R₀ := Real.log_pos ((one_lt_div hsₘ).mpr (hs_init_low.trans hs_init_high))
  have hR₀_lt : R₀ < Rₘ := by
    dsimp [R₀]
    rw [← Real.log_exp Rₘ]
    exact Real.log_lt_log (div_pos hS₀_pos hsₘ)
      ((div_lt_iff₀ hsₘ).mpr (by simpa [mul_comm] using hS₀_high))
  have hr₀_pos : 0 < r₀ := Real.log_pos ((one_lt_div hsₘ).mpr hs_init_low)
  have hr₀_lt : r₀ < R₀ :=
    Real.log_lt_log (div_pos hs_init_pos hsₘ) (div_lt_div_of_pos_right hs_init_high hsₘ)
  let γN : ℝ := effectiveGamma N 1 Rₘ (Real.exp R₀) θ₀.2.2
  have heff := effectiveGamma_bounds hN zero_lt_one hRₘ (Real.one_lt_exp_iff.mpr hR₀_pos)
    (by simpa using Real.exp_lt_exp.mpr hR₀_lt) hγ₀
  have hγN_pos : 0 < γN := by dsimp [γN]; linarith
  have hγN_eq : γN = θ₀.2.2 * (1 - R₀ / (2 * ((N : ℝ) - 1) * Rₘ)) := by
    dsimp [γN, effectiveGamma]
    rw [div_one, Real.log_exp]
  obtain ⟨K, hK⟩ := clampedLogEmpField_lipschitz hN σₓ hRₘ hσᵣ x r_sol hr_sol_mem
    θ₀.1 hR₀_pos hR₀_lt hγ₀
  have hf_cont : ∀ u : ℝ, ContinuousOn
      (fun t ↦ clampedLogEmpField Rₘ σᵣ σₓ x r_sol θ₀.1 R₀ θ₀.2.2 t u) (Ici 0) := by
    intro u
    dsimp [clampedLogEmpField]
    refine ContinuousOn.sub (ContinuousOn.mul continuousOn_const
      (continuousOn_const.sub (ContinuousOn.mul continuousOn_const
        (ContinuousOn.mul continuousOn_const ?_)))) continuousOn_const
    classical
    refine Finset.induction_on (Finset.univ : Finset (Fin N)) (by simp [continuousOn_const])
      fun j S' hj ih ↦ ?_
    simp only [Finset.sum_insert hj]
    refine ContinuousOn.add ?_ ih
    simp_rw [logCompetitionPotential_def]
    refine ContinuousOn.mul (ContinuousOn.div ?_ continuousOn_const
      (fun _ _ ↦ by positivity)) ?_
    · intro τ hτ
      exact (hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ j).continuousWithinAt.div_const sₘ |>.log
        (div_pos (hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
          x s₀ S γ hs₀_low hs₀_high hS_high hγ hτ j).1) hsₘ).ne'
    · refine continuousOn_const.add (Real.continuous_tanh.comp_continuousOn
        (ContinuousOn.div_const ?_ σᵣ))
      intro τ hτ
      exact ((hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ j).continuousWithinAt.div_const sₘ |>.log
        (div_pos (hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ
          x s₀ S γ hs₀_low hs₀_high hS_high hγ hτ j).1) hsₘ).ne').sub continuousWithinAt_const
  obtain ⟨r, hr0, hr_deriv⟩ := exists_global_nonautonomous_ode hf_cont (fun t _ ↦ hK t) r₀
  have havg_bounds : ∀ t ≥ 0, ∀ u : ℝ,
      let avg := (N : ℝ)⁻¹ * ∑ j : Fin N,
        logCompetitionPotential Rₘ σᵣ σₓ (max (-2 * Rₘ) (min (2 * Rₘ) u))
          (r_sol t j) ‖θ₀.1 - x j‖
      0 ≤ avg ∧ avg ≤ 1 := by
    intro t _ht u
    dsimp only
    constructor
    · refine mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ ?_)
      have hp := competitionPotential_nonneg (σᵣ := σᵣ) (σₓ := σₓ)
        (s := Real.exp (max (-2 * Rₘ) (min (2 * Rₘ) u))) (d := ‖θ₀.1 - x j‖)
        zero_lt_one hRₘ (Real.one_le_exp (hr_sol_mem t j).1)
      have heq := competitionPotential_eq_logCompetitionPotential zero_lt_one Rₘ σᵣ σₓ
        (max (-2 * Rₘ) (min (2 * Rₘ) u)) (r_sol t j) ‖θ₀.1 - x j‖
      simp only [one_mul] at heq
      linarith only [hp, heq]
    · calc (N : ℝ)⁻¹ * ∑ j : Fin N,
            logCompetitionPotential Rₘ σᵣ σₓ (max (-2 * Rₘ) (min (2 * Rₘ) u))
              (r_sol t j) ‖θ₀.1 - x j‖
          ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (1 : ℝ) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
              (inv_nonneg.mpr hN_pos.le)
            rw [logCompetitionPotential_def]
            have hrj := hr_sol_mem t j
            have hden : 2 * Rₘ ≤ 2 * Rₘ * (1 + ‖θ₀.1 - x j‖ ^ 2 / σₓ ^ 2) := by
              have : 0 ≤ ‖θ₀.1 - x j‖ ^ 2 / σₓ ^ 2 := by positivity
              nlinarith
            have hfrac : r_sol t j / (2 * Rₘ * (1 + ‖θ₀.1 - x j‖ ^ 2 / σₓ ^ 2)) ≤ 1 / 2 := by
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              nlinarith [hrj.2]
            have htan0 := one_add_tanh_nonneg ((r_sol t j - max (-2 * Rₘ) (min (2 * Rₘ) u)) / σᵣ)
            have htan2 := one_add_tanh_le_two ((r_sol t j - max (-2 * Rₘ) (min (2 * Rₘ) u)) / σᵣ)
            nlinarith
        _ = 1 := by simp [inv_mul_cancel₀ hN_pos.ne']
  have hr_box : ∀ t ≥ 0,
      -2 * Rₘ / (2 * (N : ℝ) - 3) ≤ r t ∧
      r t ≤ (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ := by
    intro t ht
    have hcont : ContinuousOn r (Ici 0) :=
      fun τ hτ ↦ (hr_deriv τ hτ).continuousAt.continuousWithinAt
    have hle_rhs : ∀ τ ≥ 0,
        clampedLogEmpField Rₘ σᵣ σₓ x r_sol θ₀.1 R₀ θ₀.2.2 τ (r τ) ≤
          θ₀.2.2 * R₀ - γN * r τ := by
      intro τ hτ
      have ha0 := (havg_bounds τ hτ (r τ)).1
      dsimp [clampedLogEmpField]
      have hnonneg : 0 ≤ ((N : ℝ) / ((N : ℝ) - 1)) *
          ((N : ℝ)⁻¹ * ∑ j : Fin N,
            logCompetitionPotential Rₘ σᵣ σₓ (max (-2 * Rₘ) (min (2 * Rₘ) (r τ)))
              (r_sol τ j) ‖θ₀.1 - x j‖) :=
        mul_nonneg (div_nonneg hN_pos.le hN1.le) ha0
      have hprod : θ₀.2.2 * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
          ((N : ℝ)⁻¹ * ∑ j : Fin N,
            logCompetitionPotential Rₘ σᵣ σₓ (max (-2 * Rₘ) (min (2 * Rₘ) (r τ)))
              (r_sol τ j) ‖θ₀.1 - x j‖)) ≤ θ₀.2.2 * R₀ :=
        mul_le_of_le_one_right (mul_nonneg hγ₀.le hR₀_pos.le) (by linarith only [hnonneg])
      linarith only [hprod]
    have hge_rhs : ∀ τ ≥ 0,
        -(θ₀.2.2 * R₀ / ((N : ℝ) - 1)) - γN * r τ ≤
          clampedLogEmpField Rₘ σᵣ σₓ x r_sol θ₀.1 R₀ θ₀.2.2 τ (r τ) := by
      intro τ hτ
      have ha1 := (havg_bounds τ hτ (r τ)).2
      dsimp [clampedLogEmpField]
      set avg := (N : ℝ)⁻¹ * ∑ j : Fin N,
        logCompetitionPotential Rₘ σᵣ σₓ (max (-2 * Rₘ) (min (2 * Rₘ) (r τ)))
          (r_sol τ j) ‖θ₀.1 - x j‖
      have hle1 : ((N : ℝ) / ((N : ℝ) - 1)) * avg ≤ (N : ℝ) / ((N : ℝ) - 1) :=
        mul_le_of_le_one_right (div_nonneg hN_pos.le hN1.le) ha1
      have hsub_ge : -(1 / ((N : ℝ) - 1)) ≤ 1 - ((N : ℝ) / ((N : ℝ) - 1)) * avg := by
        have : 1 - (N : ℝ) / ((N : ℝ) - 1) = -(1 / ((N : ℝ) - 1)) := by
          field_simp [hN1.ne']; ring
        linarith
      have hprod : -(θ₀.2.2 * R₀ / ((N : ℝ) - 1)) ≤
          θ₀.2.2 * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) * avg) := by
        calc -(θ₀.2.2 * R₀ / ((N : ℝ) - 1))
            = (θ₀.2.2 * R₀) * -(1 / ((N : ℝ) - 1)) := by ring
          _ ≤ (θ₀.2.2 * R₀) * (1 - ((N : ℝ) / ((N : ℝ) - 1)) * avg) :=
              mul_le_mul_of_nonneg_left hsub_ge (mul_nonneg hγ₀.le hR₀_pos.le)
      linarith
    have hlow := gronwall_linear_ge_Ici hγN_pos.ne' hcont hr_deriv hge_rhs ht
    have hhigh := gronwall_linear_le_Ici hγN_pos.ne' hcont hr_deriv hle_rhs ht
    rw [hr0] at hlow hhigh
    have hγN_lower : θ₀.2.2 * (2 * (N : ℝ) - 3) / (2 * ((N : ℝ) - 1)) ≤ γN := by
      rw [hγN_eq]
      have hfrac_le : R₀ / (2 * ((N : ℝ) - 1) * Rₘ) ≤ 1 / (2 * ((N : ℝ) - 1)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hR₀_lt]
      have h1 : 1 - 1 / (2 * ((N : ℝ) - 1)) ≤ 1 - R₀ / (2 * ((N : ℝ) - 1) * Rₘ) := by linarith
      calc θ₀.2.2 * (2 * (N : ℝ) - 3) / (2 * ((N : ℝ) - 1))
          = θ₀.2.2 * (1 - 1 / (2 * ((N : ℝ) - 1))) := by field_simp [hN1.ne']; ring
        _ ≤ θ₀.2.2 * (1 - R₀ / (2 * ((N : ℝ) - 1) * Rₘ)) :=
            mul_le_mul_of_nonneg_left h1 hγ₀.le
    constructor
    · set c₁ : ℝ := θ₀.2.2 * R₀ / ((N : ℝ) - 1) / γN
      have hratio_le : c₁ ≤ 2 * Rₘ / (2 * (N : ℝ) - 3) := by
        dsimp [c₁]
        rw [div_div, div_le_div_iff₀ (mul_pos hN1 hγN_pos) h2N3]
        calc θ₀.2.2 * R₀ * (2 * (N : ℝ) - 3)
            ≤ θ₀.2.2 * Rₘ * (2 * (N : ℝ) - 3) := by gcongr
          _ = 2 * Rₘ * (θ₀.2.2 * (2 * (N : ℝ) - 3) / 2) := by ring
          _ = 2 * Rₘ * (((N : ℝ) - 1) * (θ₀.2.2 * (2 * (N : ℝ) - 3) / (2 * ((N : ℝ) - 1)))) := by
              field_simp [hN1.ne']
          _ ≤ 2 * Rₘ * (((N : ℝ) - 1) * γN) := by gcongr
      have hneg_div : -(θ₀.2.2 * R₀ / ((N : ℝ) - 1)) / γN = -c₁ := neg_div _ _
      rw [hneg_div, sub_neg_eq_add] at hlow
      have hr0_ge : 0 ≤ r₀ + c₁ := by
        have hc1_nonneg : 0 ≤ c₁ := by dsimp [c₁]; positivity
        linarith only [hr₀_pos, hc1_nonneg]
      have hterm : 0 ≤ (r₀ + c₁) * Real.exp (-γN * t) :=
        mul_nonneg hr0_ge (Real.exp_pos _).le
      have hneg_bound : -(2 * Rₘ / (2 * (N : ℝ) - 3)) = -2 * Rₘ / (2 * (N : ℝ) - 3) := by ring
      linarith only [hlow, hratio_le, hterm, hneg_bound]
    · set c₂ : ℝ := θ₀.2.2 * R₀ / γN
      have hratio_le : c₂ ≤ 2 * ((N : ℝ) - 1) / (2 * (N : ℝ) - 3) * Rₘ := by
        dsimp [c₂]
        rw [div_le_iff₀ hγN_pos]
        calc θ₀.2.2 * R₀ ≤ θ₀.2.2 * Rₘ := by gcongr
          _ = (2 * ((N : ℝ) - 1) / (2 * (N : ℝ) - 3) * Rₘ) *
                (θ₀.2.2 * (2 * (N : ℝ) - 3) / (2 * ((N : ℝ) - 1))) := by
              field_simp [hN1.ne', h2N3.ne']
          _ ≤ (2 * ((N : ℝ) - 1) / (2 * (N : ℝ) - 3) * Rₘ) * γN := by gcongr
      have htop_le : 2 * ((N : ℝ) - 1) / (2 * (N : ℝ) - 3) * Rₘ ≤
          (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ := by
        gcongr
        linarith only [hN_ge2]
      have hexp_le : Real.exp (-γN * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγN_pos.le) ht)
      rcases le_or_gt r₀ c₂ with hle_init | hgt_init
      · have hneg : (r₀ - c₂) * Real.exp (-γN * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_init) (Real.exp_pos _).le
        linarith only [hhigh, hratio_le, htop_le, hneg]
      · have hpos_diff : 0 < r₀ - c₂ := sub_pos.mpr hgt_init
        have hstep : (r₀ - c₂) * Real.exp (-γN * t) ≤ r₀ - c₂ :=
          mul_le_of_le_one_right hpos_diff.le hexp_le
        have hr₀_le_top : r₀ ≤ (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ := by
          have h1 : (1 : ℝ) ≤ (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) := by
            rw [one_le_div h2N3]; linarith only [hN_ge2]
          nlinarith [hr₀_lt, hR₀_lt, hRₘ]
        linarith only [hhigh, hstep, hr₀_le_top]
  have hr_clamp_box : ∀ t ≥ 0, r t ∈ Icc (-2 * Rₘ) (2 * Rₘ) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hr_box t ht
    constructor
    · have : -2 * Rₘ ≤ -2 * Rₘ / (2 * (N : ℝ) - 3) := by
        rw [div_eq_mul_inv]
        have hinv : (2 * (N : ℝ) - 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hN_ge2])
        nlinarith [hRₘ]
      linarith only [h1, this]
    · have hratio_le : θ₀.2.2 * R₀ / γN ≤ 2 * Rₘ := by
        rw [div_le_iff₀ hγN_pos]
        have hγN_half : θ₀.2.2 / 2 ≤ γN := by dsimp [γN]; linarith only [heff.1]
        nlinarith [hR₀_lt, hγ₀, hRₘ]
      have hexp_le : Real.exp (-γN * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hγN_pos, ht])
      have hhigh := gronwall_linear_le_Ici hγN_pos.ne'
        (fun τ hτ ↦ (hr_deriv τ hτ).continuousAt.continuousWithinAt) hr_deriv
        (fun τ hτ ↦ by
          have ha0 := (havg_bounds τ hτ (r τ)).1
          dsimp [clampedLogEmpField]
          have hsub1 : 1 - ((N : ℝ) / ((N : ℝ) - 1)) *
              ((N : ℝ)⁻¹ * ∑ j : Fin N,
                logCompetitionPotential Rₘ σᵣ σₓ (max (-2 * Rₘ) (min (2 * Rₘ) (r τ)))
                  (r_sol τ j) ‖θ₀.1 - x j‖) ≤ 1 :=
            sub_le_self 1 (mul_nonneg (div_nonneg hN_pos.le hN1.le) ha0)
          have hprod : θ₀.2.2 * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
              ((N : ℝ)⁻¹ * ∑ j : Fin N,
                logCompetitionPotential Rₘ σᵣ σₓ (max (-2 * Rₘ) (min (2 * Rₘ) (r τ)))
                  (r_sol τ j) ‖θ₀.1 - x j‖)) ≤ θ₀.2.2 * R₀ :=
            mul_le_of_le_one_right (mul_nonneg hγ₀.le hR₀_pos.le) hsub1
          exact sub_le_sub_right hprod _) ht
      rw [hr0] at hhigh
      rcases le_or_gt r₀ (θ₀.2.2 * R₀ / γN) with hle_i | hgt_i
      · have hneg : (r₀ - θ₀.2.2 * R₀ / γN) * Real.exp (-γN * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_i) (Real.exp_pos _).le
        linarith only [hhigh, hratio_le, hneg]
      · have hstep : (r₀ - θ₀.2.2 * R₀ / γN) * Real.exp (-γN * t) ≤ r₀ - θ₀.2.2 * R₀ / γN :=
          mul_le_of_le_one_right (sub_pos.mpr hgt_i).le hexp_le
        linarith only [hhigh, hstep, hr₀_lt, hR₀_lt, hRₘ]
  let f : ℝ → ℝ := fun t ↦ if t < 0 then s_init else sₘ * Real.exp (r t)
  have hf_nonneg : ∀ t ≥ 0, f t = sₘ * Real.exp (r t) := fun t ht ↦ by simp [f, not_lt.mpr ht]
  refine ⟨f, ⟨fun t ht ↦ by simp [f, ht], ?_, ?_, ?_⟩, ?_⟩
  · simp [f, hr0, r₀, Real.exp_log (div_pos hs_init_pos hsₘ), mul_div_cancel₀ _ hsₘ.ne']
  · intro t ht
    have hexp_deriv : HasDerivAt (fun τ ↦ sₘ * Real.exp (r τ))
        (sₘ * (Real.exp (r t) * clampedLogEmpField Rₘ σᵣ σₓ x r_sol θ₀.1 R₀ θ₀.2.2 t (r t))) t :=
      (hr_deriv t ht).exp.const_mul sₘ
    have hclamp : max (-2 * Rₘ) (min (2 * Rₘ) (r t)) = r t := by
      obtain ⟨h1, h2⟩ := hr_clamp_box t ht
      rw [min_eq_right h2, max_eq_right h1]
    have hft_pos : 0 < f t := by
      rw [hf_nonneg t ht]; exact mul_pos hsₘ (Real.exp_pos _)
    have hrhs_eq : sₘ * (Real.exp (r t) *
          clampedLogEmpField Rₘ σᵣ σₓ x r_sol θ₀.1 R₀ θ₀.2.2 t (r t)) =
        empiricalFlowRhs N sₘ Rₘ σᵣ σₓ (μ t) θ₀ (f t) := by
      rw [hf_nonneg t ht, empiricalFlowRhs, empiricalCompetitionIndex,
        meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
          hs₀_low hs₀_high hS_high hγ t (mul_pos hsₘ (Real.exp_pos _)) θ₀.1,
        competitionPotential_self_zero sₘ Rₘ σᵣ σₓ (sₘ * Real.exp (r t))]
      dsimp [clampedLogEmpField]
      rw [hclamp]
      have hlog_f : Real.log (sₘ * Real.exp (r t) / sₘ) = r t := by
        rw [mul_div_cancel_left₀ _ hsₘ.ne', Real.log_exp]
      rw [hlog_f]
      dsimp [γN, effectiveGamma]
      rw [div_one, Real.log_exp]
      have hpot_eq : ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ (sₘ * Real.exp (r t))
            (s_sol t j) ‖θ₀.1 - x j‖ =
          ∑ j : Fin N, logCompetitionPotential Rₘ σᵣ σₓ (r t) (r_sol t j) ‖θ₀.1 - x j‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsj_eq : s_sol t j = sₘ * Real.exp (r_sol t j) := by
          dsimp [r_sol]
          have hsj_pos := hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ ht j).1
          rw [Real.exp_log (div_pos hsj_pos hsₘ), mul_div_cancel₀ _ hsₘ.ne']
        rw [hsj_eq, competitionPotential_eq_logCompetitionPotential hsₘ]
      rw [hpot_eq]
      have hdiv2 : r t / (2 * Rₘ) / ((N : ℝ) - 1) = r t / (2 * ((N : ℝ) - 1) * Rₘ) := by
        rw [div_div, show 2 * Rₘ * ((N : ℝ) - 1) = 2 * ((N : ℝ) - 1) * Rₘ by ring]
      rw [hdiv2]
      dsimp [R₀]
      ring
    rw [← hrhs_eq]
    exact hexp_deriv.hasDerivWithinAt.congr (fun τ hτ ↦ by simp [f, not_lt.mpr hτ])
      (by simp [f, not_lt.mpr ht])
  · intro t ht
    rw [hf_nonneg t ht]
    obtain ⟨h1, h2⟩ := hr_box t ht
    exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h1) hsₘ.le,
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hsₘ.le⟩
  · clear hr_clamp_box hr_box havg_bounds
    rintro f' ⟨hf'_neg, hf'0, hf'_deriv, hf'_box⟩
    ext t
    rcases lt_or_ge t 0 with hneg | ht
    · rw [hf'_neg t hneg]; simp [f, hneg]
    · let r' : ℝ → ℝ := fun τ ↦ Real.log (f' τ / sₘ)
      have hr'0 : r' 0 = r₀ := by simp [r', r₀, hf'0]
      have hf'_pos : ∀ τ ≥ 0, 0 < f' τ := fun τ hτ ↦
        lt_of_lt_of_le (mul_pos hsₘ (Real.exp_pos _)) (hf'_box τ hτ).1
      have hr'_deriv_ode : ∀ τ ≥ 0, HasDerivWithinAt r'
          (θ₀.2.2 * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
            ((N : ℝ)⁻¹ * ∑ j : Fin N,
              competitionPotential sₘ Rₘ σᵣ σₓ (f' τ) (s_sol τ j) ‖θ₀.1 - x j‖)) -
            γN * r' τ) (Ici 0) τ := by
        intro τ hτ
        have hpos_div : 0 < f' τ / sₘ := div_pos (hf'_pos τ hτ) hsₘ
        have hlog_d : HasDerivWithinAt r'
            ((empiricalFlowRhs N sₘ Rₘ σᵣ σₓ (μ τ) θ₀ (f' τ) / sₘ) / (f' τ / sₘ)) (Ici 0) τ :=
          ((hf'_deriv τ hτ).div_const sₘ).log hpos_div.ne'
        convert hlog_d using 1
        rw [empiricalFlowRhs, empiricalCompetitionIndex,
          meanCompetitionPotential_populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ τ (hf'_pos τ hτ) θ₀.1,
          competitionPotential_self_zero sₘ Rₘ σᵣ σₓ (f' τ), hγN_eq]
        have hne : f' τ ≠ 0 := (hf'_pos τ hτ).ne'
        dsimp [r', R₀]
        field_simp [hne, hsₘ.ne', hRₘ.ne', hN1.ne']
        ring
      have hr'_box : ∀ τ ≥ 0, r' τ ∈ Icc (-2 * Rₘ) (2 * Rₘ) := by
        intro τ hτ
        obtain ⟨hb1, _⟩ := hf'_box τ hτ
        constructor
        · have hle1 : sₘ * Real.exp (-2 * Rₘ) ≤ f' τ := by
            have hle_exp : -2 * Rₘ ≤ -2 * Rₘ / (2 * (N : ℝ) - 3) := by
              rw [div_eq_mul_inv]
              have hinv : (2 * (N : ℝ) - 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
              nlinarith [hRₘ]
            exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_exp) hsₘ.le).trans hb1
          have hdiv_le : Real.exp (-2 * Rₘ) ≤ f' τ / sₘ :=
            (le_div_iff₀ hsₘ).mpr (by linarith only [hle1, mul_comm sₘ (Real.exp (-2 * Rₘ))])
          have hlog1 := Real.log_le_log (Real.exp_pos _) hdiv_le
          rwa [Real.log_exp] at hlog1
        · let z : ℝ → ℝ := fun u ↦
            Real.exp (γN * u) * r' u - (θ₀.2.2 * R₀ / γN) * (Real.exp (γN * u) - 1)
          have hdz : ∀ u ∈ Icc (0 : ℝ) τ, HasDerivWithinAt z
              (Real.exp (γN * u) * (θ₀.2.2 * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
                ((N : ℝ)⁻¹ * ∑ j : Fin N,
                  competitionPotential sₘ Rₘ σᵣ σₓ (f' u) (s_sol u j) ‖θ₀.1 - x j‖)) -
                θ₀.2.2 * R₀)) (Ici 0) u := by
            intro u hu
            have hexp : HasDerivAt (fun v ↦ Real.exp (γN * v)) (Real.exp (γN * u) * γN) u :=
              (Real.hasDerivAt_exp (γN * u)).comp u (by simpa using (hasDerivAt_id u).const_mul γN)
            have h1 := hexp.hasDerivWithinAt.mul (hr'_deriv_ode u hu.1)
            have h2 := ((hexp.sub_const 1).hasDerivWithinAt (s := Ici 0)).const_mul
              (θ₀.2.2 * R₀ / γN)
            convert h1.sub h2 using 1
            field_simp [hγN_pos.ne']
            ring
          have hantitone : AntitoneOn z (Icc 0 τ) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc 0 τ)
              (fun u hu ↦ (hdz u hu).continuousWithinAt.mono Icc_subset_Ici_self)
              (fun u hu ↦ ?_)
              (fun u hu ↦ ?_)
            · rw [interior_Icc] at hu
              exact ((hdz u ⟨hu.1.le, hu.2.le⟩).hasDerivAt
                (Ici_mem_nhds hu.1)).differentiableAt.differentiableWithinAt
            · rw [interior_Icc] at hu
              have hdz_at := (hdz u ⟨hu.1.le, hu.2.le⟩).hasDerivAt (Ici_mem_nhds hu.1)
              rw [hdz_at.deriv]
              have havg_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
                  competitionPotential sₘ Rₘ σᵣ σₓ (f' u) (s_sol u j) ‖θ₀.1 - x j‖ := by
                refine mul_nonneg (inv_nonneg.mpr hN_pos.le) (Finset.sum_nonneg fun j _ ↦ ?_)
                have hsj_ge := (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
                  hs₀_low hs₀_high hS_high hγ hu.1.le j).1.le
                exact competitionPotential_nonneg hsₘ hRₘ hsj_ge
              have hsub1 : 1 - ((N : ℝ) / ((N : ℝ) - 1)) *
                  ((N : ℝ)⁻¹ * ∑ j : Fin N,
                    competitionPotential sₘ Rₘ σᵣ σₓ (f' u) (s_sol u j) ‖θ₀.1 - x j‖) ≤ 1 :=
                sub_le_self 1 (mul_nonneg (div_nonneg hN_pos.le hN1.le) havg_nonneg)
              have hprod : θ₀.2.2 * R₀ * (1 - ((N : ℝ) / ((N : ℝ) - 1)) *
                  ((N : ℝ)⁻¹ * ∑ j : Fin N,
                    competitionPotential sₘ Rₘ σᵣ σₓ (f' u) (s_sol u j) ‖θ₀.1 - x j‖)) ≤
                  θ₀.2.2 * R₀ :=
                mul_le_of_le_one_right (mul_nonneg hγ₀.le hR₀_pos.le) hsub1
              exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hprod)
          have hzt : z τ ≤ r' 0 := by
            have hz0 : z 0 = r' 0 := by simp [z]
            rw [← hz0]
            exact hantitone ⟨le_rfl, hτ⟩ ⟨hτ, le_rfl⟩ hτ
          have hmul := mul_le_mul_of_nonneg_left hzt (Real.exp_pos (-γN * τ)).le
          dsimp [z] at hmul
          clear hdz hzt z hantitone
          have hexp_cancel : Real.exp (-γN * τ) * Real.exp (γN * τ) = 1 := by
            rw [← Real.exp_add, show -γN * τ + γN * τ = 0 by ring, Real.exp_zero]
          have hrew : Real.exp (-γN * τ) *
              (Real.exp (γN * τ) * r' τ - θ₀.2.2 * R₀ / γN * (Real.exp (γN * τ) - 1)) =
              r' τ - θ₀.2.2 * R₀ / γN + (θ₀.2.2 * R₀ / γN) * Real.exp (-γN * τ) := by
            calc Real.exp (-γN * τ) *
                  (Real.exp (γN * τ) * r' τ - θ₀.2.2 * R₀ / γN * (Real.exp (γN * τ) - 1))
                = (Real.exp (-γN * τ) * Real.exp (γN * τ)) * r' τ -
                    (θ₀.2.2 * R₀ / γN) * (Real.exp (-γN * τ) * Real.exp (γN * τ)) +
                    (θ₀.2.2 * R₀ / γN) * Real.exp (-γN * τ) := by ring
              _ = r' τ - θ₀.2.2 * R₀ / γN + (θ₀.2.2 * R₀ / γN) * Real.exp (-γN * τ) := by
                    rw [hexp_cancel]; ring
          rw [hrew, hr'0] at hmul
          have hratio_le : θ₀.2.2 * R₀ / γN ≤ 2 * Rₘ := by
            rw [div_le_iff₀ hγN_pos]
            have hγN_half : θ₀.2.2 / 2 ≤ γN := by dsimp [γN]; linarith only [heff.1]
            calc θ₀.2.2 * R₀ ≤ θ₀.2.2 * Rₘ :=
                  mul_le_mul_of_nonneg_left hR₀_lt.le hγ₀.le
              _ = 2 * Rₘ * (θ₀.2.2 / 2) := by ring
              _ ≤ 2 * Rₘ * γN :=
                  mul_le_mul_of_nonneg_left hγN_half (by positivity)
          have hexp_le : Real.exp (-γN * τ) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγN_pos.le) hτ)
          rcases le_or_gt r₀ (θ₀.2.2 * R₀ / γN) with hle_i | hgt_i
          · have hneg : (r₀ - θ₀.2.2 * R₀ / γN) * Real.exp (-γN * τ) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_i) (Real.exp_pos _).le
            linarith only [hmul, hratio_le, hneg]
          · have hstep : (r₀ - θ₀.2.2 * R₀ / γN) * Real.exp (-γN * τ) ≤ r₀ - θ₀.2.2 * R₀ / γN :=
              mul_le_of_le_one_right (sub_pos.mpr hgt_i).le hexp_le
            linarith only [hmul, hstep, hr₀_lt, hR₀_lt, hRₘ]
      have hr'_clamped : ∀ τ ≥ 0, HasDerivWithinAt r'
          (clampedLogEmpField Rₘ σᵣ σₓ x r_sol θ₀.1 R₀ θ₀.2.2 τ (r' τ)) (Ici 0) τ := by
        intro τ hτ
        have hclamp : max (-2 * Rₘ) (min (2 * Rₘ) (r' τ)) = r' τ := by
          obtain ⟨h1, h2⟩ := hr'_box τ hτ
          rw [min_eq_right h2, max_eq_right h1]
        convert hr'_deriv_ode τ hτ using 1
        dsimp [clampedLogEmpField]
        rw [hclamp]
        have hpot_eq : ∑ j : Fin N, competitionPotential sₘ Rₘ σᵣ σₓ (f' τ)
              (s_sol τ j) ‖θ₀.1 - x j‖ =
            ∑ j : Fin N, logCompetitionPotential Rₘ σᵣ σₓ (r' τ) (r_sol τ j) ‖θ₀.1 - x j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hf'_eq : f' τ = sₘ * Real.exp (r' τ) := by
            dsimp [r']
            rw [Real.exp_log (div_pos (hf'_pos τ hτ) hsₘ), mul_div_cancel₀ _ hsₘ.ne']
          have hsj_eq : s_sol τ j = sₘ * Real.exp (r_sol τ j) := by
            dsimp [r_sol]
            have hsj_pos := hsₘ.trans (finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
              hs₀_low hs₀_high hS_high hγ hτ j).1
            rw [Real.exp_log (div_pos hsj_pos hsₘ), mul_div_cancel₀ _ hsₘ.ne']
          rw [hf'_eq, hsj_eq, competitionPotential_eq_logCompetitionPotential hsₘ]
        rw [hpot_eq]
      have heq_r : r' t = r t :=
        ODE_solution_unique hK
          (fun τ hτ ↦ (hr'_clamped τ hτ.1).continuousWithinAt.mono Icc_subset_Ici_self)
          (fun τ hτ ↦ (hr'_clamped τ hτ.1).mono (Ici_subset_Ici.mpr hτ.1))
          (fun τ hτ ↦ (hr_deriv τ hτ.1).continuousAt.continuousWithinAt)
          (fun τ hτ ↦ (hr_deriv τ hτ.1).hasDerivWithinAt)
          (hr'0.trans hr0.symm) ⟨ht, le_rfl⟩
      rw [hf_nonneg t ht]
      dsimp [r'] at heq_r
      rw [← heq_r, Real.exp_log (div_pos (hf'_pos t ht) hsₘ), mul_div_cancel₀ _ hsₘ.ne']

/-- **Empirical flow `ŝ_N(t, s⁰, θ₀, z⁰_{1:N})`** (`schneider_article.tex`, Proposition 2,
Eq. (17)), canonically extended by `s_init` outside the invariant parameter tube. -/
@[nolint defsWithUnderscore]
noncomputable def empiricalFlow {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : sₘ < s_init ∧ s_init < θ₀.2.1 ∧ θ₀.2.1 < sₘ * Real.exp Rₘ ∧ 0 < θ₀.2.2 then
    Classical.choose (existsUnique_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀ h.1 h.2.1 h.2.2.1 h.2.2.2) t
  else s_init

lemma empiricalFlow_of_not_mem {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
    (h : ¬(sₘ < s_init ∧ s_init < θ₀.2.1 ∧ θ₀.2.1 < sₘ * Real.exp Rₘ ∧ 0 < θ₀.2.2))
    (t : ℝ) :
    empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀ t = s_init := by
  rw [empiricalFlow]
  exact dite_eq_right h

private lemma empiricalFlow_eq_choose {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
    (hs_init_low : sₘ < s_init) (hs_init_high : s_init < θ₀.2.1)
    (hS₀_high : θ₀.2.1 < sₘ * Real.exp Rₘ) (hγ₀ : 0 < θ₀.2.2) :
    empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ s_init θ₀ =
      Classical.choose (existsUnique_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀) := by
  ext t
  rw [empiricalFlow]
  split_ifs with h
  · rfl
  · exact absurd ⟨hs_init_low, hs_init_high, hS₀_high, hγ₀⟩ h

private lemma empiricalFlow_spec {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
    (hs_init_low : sₘ < s_init) (hs_init_high : s_init < θ₀.2.1)
    (hS₀_high : θ₀.2.1 < sₘ * Real.exp Rₘ) (hγ₀ : 0 < θ₀.2.2) :
    let f := empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀
    let μ := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ
    (∀ t < 0, f t = s_init) ∧
    f 0 = s_init ∧
    (∀ t ≥ 0, HasDerivWithinAt f (empiricalFlowRhs N sₘ Rₘ σᵣ σₓ (μ t) θ₀ (f t)) (Ici 0) t) ∧
    (∀ t ≥ 0,
      sₘ * Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) ≤ f t ∧
      f t ≤ sₘ * Real.exp ((6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ)) := by
  dsimp only
  rw [empiricalFlow_eq_choose hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀]
  exact (Classical.choose_spec (existsUnique_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀)).1

theorem empiricalFlow_neg {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) {t : ℝ} (ht : t < 0) :
    empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀ t = s_init := by
  rw [empiricalFlow]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀ h.1 h.2.1 h.2.2.1 h.2.2.2)).1.1 t ht
  · rfl

@[simp]
theorem empiricalFlow_zero {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ) :
    empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀ 0 = s_init := by
  rw [empiricalFlow]
  split_ifs with h
  · exact (Classical.choose_spec (existsUnique_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀ h.1 h.2.1 h.2.2.1 h.2.2.2)).1.2.1
  · rfl

theorem hasDerivWithinAt_empiricalFlow {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
    (hs_init_low : sₘ < s_init) (hs_init_high : s_init < θ₀.2.1)
    (hS₀_high : θ₀.2.1 < sₘ * Real.exp Rₘ) (hγ₀ : 0 < θ₀.2.2)
    {t : ℝ} (ht : 0 ≤ t) :
    let f := empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀
    let μ := populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ
    HasDerivWithinAt f (empiricalFlowRhs N sₘ Rₘ σᵣ σₓ (μ t) θ₀ (f t)) (Ici 0) t :=
  (empiricalFlow_spec hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀).2.2.1 t ht

/-- **Equation (19) (`schneider_article.tex:485-486`)**: uniform positive lower and upper bounds
on the empirical flow `ŝ_N(t, s⁰, θ₀, z⁰_{1:N})` for all `t ≥ 0`. -/
theorem empiricalFlow_bounds {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (s_init : ℝ) (θ₀ : EuclideanSpace ℝ (Fin 2) × ℝ × ℝ)
    (hs_init_low : sₘ < s_init) (hs_init_high : s_init < θ₀.2.1)
    (hS₀_high : θ₀.2.1 < sₘ * Real.exp Rₘ) (hγ₀ : 0 < θ₀.2.2)
    {t : ℝ} (ht : 0 ≤ t) :
    let f := empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ s_init θ₀
    sₘ * Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) ≤ f t ∧
      f t ≤ sₘ * Real.exp ((6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ) :=
  (empiricalFlow_spec hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ s_init θ₀ hs_init_low hs_init_high hS₀_high hγ₀).2.2.2 t ht

/-- **Particle consistency (`schneider_article.tex:490`)**: evaluating the empirical flow at the
`i`-th initial plant `(s_i⁰, θ_i)` reproduces `s_i(t)`. -/
theorem empiricalFlow_eq_finitePlantSol {N : ℕ} (hN : 2 ≤ N) (sₘ Rₘ σᵣ σₓ : ℝ)
    (hsₘ : 0 < sₘ) (hRₘ : 0 < Rₘ) (hσᵣ : 0 < σᵣ)
    (x : Fin N → EuclideanSpace ℝ (Fin 2)) (s₀ S γ : Fin N → ℝ)
    (hs₀_low : ∀ i, sₘ < s₀ i) (hs₀_high : ∀ i, s₀ i < S i)
    (hS_high : ∀ i, S i < sₘ * Real.exp Rₘ) (hγ : ∀ i, 0 < γ i)
    (i : Fin N) (t : ℝ) :
    empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ (s₀ i) (x i, S i, γ i) t =
      finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ t i := by
  obtain ⟨f_emp, _, huniq⟩ := existsUnique_empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
    hs₀_low hs₀_high hS_high hγ (s₀ i) (x i, S i, γ i)
    (hs₀_low i) (hs₀_high i) (hS_high i) (hγ i)
  have hN_ge2 : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN
  have h2N3 : (0 : ℝ) < 2 * (N : ℝ) - 3 := by linarith
  have hspec :
      (∀ τ < 0, finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ τ i = s₀ i) ∧
      finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ 0 i = s₀ i ∧
      (∀ τ ≥ 0, HasDerivWithinAt
        (fun u ↦ finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ u i)
        (empiricalFlowRhs N sₘ Rₘ σᵣ σₓ
          (populationEmpiricalMeasure hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
            hs₀_low hs₀_high hS_high hγ τ)
          (x i, S i, γ i)
          (finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ i))
        (Ici 0) τ) ∧
      (∀ τ ≥ 0,
        sₘ * Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) ≤
          finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ i ∧
        finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ i ≤
          sₘ * Real.exp ((6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro τ hτ
      have hneg := (existsUnique_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ).choose_spec.1.1 τ hτ
      exact congrFun hneg i
    · simp [finitePlantSol_zero]
    · intro τ hτ
      convert hasDerivWithinAt_finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ i using 1
      rw [empiricalFlowRhs, empiricalCompetitionIndex_populationEmpiricalMeasure_eq_finite hN sₘ Rₘ
        σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ hτ i, plantSystemRhs_def]
    · intro τ hτ
      obtain ⟨h1, h2⟩ := finitePlantSol_mem_Ioo hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
        hs₀_low hs₀_high hS_high hγ hτ i
      constructor
      · have hexp_le : Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) h2N3.le)
        calc sₘ * Real.exp (-2 * Rₘ / (2 * (N : ℝ) - 3)) ≤ sₘ * 1 :=
              mul_le_mul_of_nonneg_left hexp_le hsₘ.le
          _ = sₘ := mul_one sₘ
          _ ≤ _ := h1.le
      · have hexp_ge : Real.exp Rₘ ≤ Real.exp ((6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ) := by
          refine Real.exp_le_exp.mpr ?_
          have hfrac : 1 ≤ (6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) := by
            rw [one_le_div h2N3]; linarith
          nlinarith [hRₘ]
        calc _ ≤ S i := h2.le
          _ ≤ sₘ * Real.exp Rₘ := (hS_high i).le
          _ ≤ sₘ * Real.exp ((6 * (N : ℝ) - 5) / (2 * (N : ℝ) - 3) * Rₘ) :=
              mul_le_mul_of_nonneg_left hexp_ge hsₘ.le
  have hemp_eq : empiricalFlow hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ (s₀ i) (x i, S i, γ i) = f_emp :=
    huniq _ (empiricalFlow_spec hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ
      hs₀_low hs₀_high hS_high hγ (s₀ i) (x i, S i, γ i)
      (hs₀_low i) (hs₀_high i) (hS_high i) (hγ i))
  have hsol_eq :
      (fun τ ↦ finitePlantSol hN sₘ Rₘ σᵣ σₓ hsₘ hRₘ hσᵣ x s₀ S γ hs₀_low hs₀_high hS_high hγ τ i) =
        f_emp :=
    huniq _ hspec
  exact congrFun (hemp_eq.trans hsol_eq.symm) t

end

end Papers.arxiv_2207_01748
