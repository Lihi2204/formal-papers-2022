module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.GreenBenchmark
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2201_09411.IndexFunctions
import Papers.arxiv_2201_09411.ModalSarFlow

/-!
# Section 2.5 Best Worst-Case Mean-Square Error Bounds and Disproofs

Formalizes Lemma 2 and Lemma 3 (Eqs. (57)–(63), lines 641–753) of
Ye Zhang and Chuchu Chen, *Stochastic asymptotical regularization for linear inverse problems*
(`arXiv:2201.09411v1`, `ChenZhang.tex`), under standard Lean
axioms:

1. **Best worst-case MSE**: `bestWorstMSE`, nonnegativity, upper/lower
   interface lemmas, and the exact perturbation bound
   `𝔼‖x(t; ỹ) - x(t; y)‖² ≤ vainikkoConst² t ‖ỹ - y‖²`.
2. **Lemma 2**: exact bound `bestWorstMSE ... δ ≤ C₆ vainikkoConst² δ²`
   (and `≤ 2 C₆ vainikkoConst² δ²`) when noise-free MSE vanishes for `t ≥ C₆`, plus concrete
   instantiation on `greenOp` and `greenBenchX` (`nonvacuity_bestWorst1_greenBench`).
3. **Literal Lemma 3 disproofs**:
   - `not_literal_bestWorst2_t_delta_existence`: `f(s) = s / (1 + s)` on `(greenOp, greenCovOp)`
     gives `0 < MSE(t; y)` for all `t > 0`, yet `t⁻¹ MSE(t; y) → 0` as `t → 0⁺` and is bounded
     above, so `t_δ` fails to exist for large `δ`.
   - `not_literal_bestWorst2_lower_bound`: `f = 1` on `(greenOp, greenCovOp)` gives `0 < MSE(t; y)`
     for all `t > 0`, `∃ δ > 0, t_δ > 0, MSE(t_δ; y) = δ² t_δ`, yet `bestWorstMSE ... δ = 0`.
   - `not_uniform_spectral_gap_exp_neg_two_pow`: `lam j = exp(-(2 : ℝ) ^ j)` refutes uniform
     spectral-gap containment for arbitrary singular value sequences.
4. **Repaired Lemma 3 two-sided bounds (`bestWorstMSE_le_of_mse_eq_sq_mul` and
   `bestWorst2_lower_bound`)**: upper bound `2 (1 + vainikkoConst²) δ² t_δ` and sharp lower bound
   `min (exp (-2)) ((1 - exp (-1 / κ_A))²) δ² t_δ ≤ bestWorstMSE ... δ` for all `δ > 0` under
   spectral gap and noise-free MSE antitonicity.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Best Worst-Case MSE Definition and Perturbation Inequality -/

section BestWorstDefinitions

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Best worst-case mean-square error over noisy data `ỹ ∈ closedBall y δ` and regularization
times `t > 0` (Section 2.5, lines 644–655):
`sup_{ỹ ∈ B_δ(y)} inf_{t > 0} 𝔼‖x(t; ỹ) - x†‖²`. -/
noncomputable def bestWorstMSE (A : X →L[ℝ] Y) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup ((fun y' : Y ↦
    sInf ((fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) ''
        Set.Ioi (0 : ℝ≥0))) '' Metric.closedBall y δ)

theorem bestWorstMSE_def (A : X →L[ℝ] Y) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (δ : ℝ) :
    bestWorstMSE A x₀ x_dag y hβ u lam q f δ =
      sSup ((fun y' : Y ↦
        sInf ((fun t : ℝ≥0 ↦
          ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) ''
            Set.Ioi (0 : ℝ≥0))) '' Metric.closedBall y δ) := by
  rfl

theorem bestWorstMSE_nonneg (A : X →L[ℝ] Y) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) (δ : ℝ) :
    0 ≤ bestWorstMSE A x₀ x_dag y hβ u lam q f δ := by
  rw [bestWorstMSE_def]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨y', _, rfl⟩
  refine Real.sInf_nonneg ?_
  rintro _ ⟨t, _, rfl⟩
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem bestWorstMSE_le_of_forall_inf (A : X →L[ℝ] Y) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) {δ B : ℝ} (hδ : 0 ≤ δ)
    (hbound : ∀ y' ∈ Metric.closedBall y δ,
      sInf ((fun t : ℝ≥0 ↦
        ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) ''
          Set.Ioi (0 : ℝ≥0)) ≤ B) :
    bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ B := by
  rw [bestWorstMSE_def]
  refine csSup_le ⟨_, ⟨y, Metric.mem_closedBall_self hδ, rfl⟩⟩ ?_
  rintro _ ⟨y', hy', rfl⟩
  exact hbound y' hy'

theorem bestWorstMSE_le_of_forall (A : X →L[ℝ] Y) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P)
    (u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) (lam q : ℕ → ℝ)
    (f : ℝ → ℝ) {δ B : ℝ} (hδ : 0 ≤ δ) {t : ℝ≥0} (ht : 0 < t)
    (hbound : ∀ y' ∈ Metric.closedBall y δ,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤ B) :
    bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ B := by
  refine bestWorstMSE_le_of_forall_inf A x₀ x_dag y hβ u lam q f hδ fun y' hy' ↦ ?_
  have hbdd : BddBelow ((fun s : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f s) ω - x_dag‖ ^ 2 ∂P) ''
        Set.Ioi (0 : ℝ≥0)) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  exact (csInf_le hbdd ⟨t, ht, rfl⟩).trans (hbound y' hy')

theorem bddAbove_bestWorstMSE_image {A : X →L[ℝ] Y} (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P)
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (δ : ℝ) :
    BddAbove ((fun y' : Y ↦
      sInf ((fun t : ℝ≥0 ↦
        ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) ''
          Set.Ioi (0 : ℝ≥0))) '' Metric.closedBall y δ) := by
  let M : ℝ :=
    (‖showalterMean A x₀ y 1 - x_dag‖ + vainikkoConst * max δ 0) ^ 2 +
      (auxSupNorm f) ^ 2 * invGramTrace lam q
  refine ⟨M, ?_⟩
  rintro _ ⟨y', hy', rfl⟩
  have hbdd : BddBelow ((fun s : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f s) ω - x_dag‖ ^ 2 ∂P) ''
        Set.Ioi (0 : ℝ≥0)) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  refine (csInf_le hbdd ⟨1, zero_lt_one, rfl⟩).trans ?_
  dsimp only
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y' hβ u hA.lam_pos hq htr hf 1]
  have hdist : ‖y' - y‖ ≤ max δ 0 :=
    (dist_eq_norm y' y ▸ Metric.mem_closedBall.mp hy').trans (le_max_left δ 0)
  have hdiff : ‖showalterMean A x₀ y' (1 : ℝ≥0) - showalterMean A x₀ y (1 : ℝ≥0)‖ ≤
      vainikkoConst * max δ 0 := by
    have h1 := norm_showalterMean_sub_showalterMean_le hA x₀ y' y (1 : ℝ≥0).coe_nonneg
    simp only [NNReal.coe_one, Real.sqrt_one, mul_one] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hdist vainikkoConst_pos.le)
  have htri : ‖showalterMean A x₀ y' 1 - x_dag‖ ≤
      ‖showalterMean A x₀ y 1 - x_dag‖ + vainikkoConst * max δ 0 := by
    calc ‖showalterMean A x₀ y' 1 - x_dag‖
        = ‖(showalterMean A x₀ y 1 - x_dag) +
            (showalterMean A x₀ y' 1 - showalterMean A x₀ y 1)‖ := by abel_nf
      _ ≤ ‖showalterMean A x₀ y 1 - x_dag‖ +
            ‖showalterMean A x₀ y' 1 - showalterMean A x₀ y 1‖ := norm_add_le _ _
      _ ≤ ‖showalterMean A x₀ y 1 - x_dag‖ + vainikkoConst * max δ 0 :=
          add_le_add_right hdiff _
  have hbias_sq : ‖showalterMean A x₀ y' 1 - x_dag‖ ^ 2 ≤
      (‖showalterMean A x₀ y 1 - x_dag‖ + vainikkoConst * max δ 0) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hvar : ∫ ω, ‖(sarNoiseL2 hβ u lam q f 1) ω‖ ^ 2 ∂P ≤
      (auxSupNorm f) ^ 2 * invGramTrace lam q :=
    integral_norm_sarNoiseL2_sq_le_mul_invGramTrace hβ u hA.lam_pos hq htr hf 1
  exact add_le_add hbias_sq hvar

theorem le_bestWorstMSE_of_mem {A : X →L[ℝ] Y} (x₀ x_dag : X) {y y' : Y} {δ : ℝ}
    (hβ : IsIndepBrownianFamily β P)
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hy' : y' ∈ Metric.closedBall y δ) :
    sInf ((fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) ''
        Set.Ioi (0 : ℝ≥0)) ≤ bestWorstMSE A x₀ x_dag y hβ u lam q f δ := by
  rw [bestWorstMSE_def]
  exact le_csSup (bddAbove_bestWorstMSE_image x₀ x_dag y hβ hA hq htr hf δ) ⟨y', hy', rfl⟩

theorem le_bestWorstMSE_of_mem_forall {A : X →L[ℝ] Y} (x₀ x_dag : X) {y y' : Y} {δ c : ℝ}
    (hβ : IsIndepBrownianFamily β P)
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    (hy' : y' ∈ Metric.closedBall y δ)
    (hc : ∀ t : ℝ≥0, 0 < t →
      c ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) :
    c ≤ bestWorstMSE A x₀ x_dag y hβ u lam q f δ := by
  have hle : c ≤ sInf ((fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) ''
        Set.Ioi (0 : ℝ≥0)) := by
    refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hc t ht
  exact hle.trans (le_bestWorstMSE_of_mem x₀ x_dag hβ hA hq htr hf hy')

/-- Deterministic perturbation identity and Vainikko bound:
`𝔼‖x(t; ỹ) - x(t; y)‖² ≤ vainikkoConst² * t * ‖ỹ - y‖²`. -/
theorem integral_norm_sarMildSolutionL2_sub_sarMildSolutionL2_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (x₀ : X) (y' y : Y) (hβ : IsIndepBrownianFamily β P)
    (f : ℝ → ℝ) (t : ℝ≥0) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω -
        (sarMildSolutionL2 A x₀ y hβ u lam q f t) ω‖ ^ 2 ∂P ≤
      vainikkoConst ^ 2 * (t : ℝ) * ‖y' - y‖ ^ 2 := by
  have := hβ.isProbabilityMeasure
  have hae : (fun ω ↦ ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω -
      (sarMildSolutionL2 A x₀ y hβ u lam q f t) ω‖ ^ 2) =ᵐ[P]
      fun _ ↦ ‖showalterMean A x₀ y' t - showalterMean A x₀ y t‖ ^ 2 := by
    filter_upwards [coeFn_sarMildSolutionL2 A x₀ y' hβ u lam q f t,
      coeFn_sarMildSolutionL2 A x₀ y hβ u lam q f t] with ω h1 h2
    rw [h1, h2]
    congr 2
    abel
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  exact norm_showalterMean_sub_showalterMean_sq_le hA x₀ y' y t.coe_nonneg

/-- Master perturbed-data MSE estimate (proof of Lemma 2, line 666): for `ỹ ∈ closedBall y δ`,
`𝔼‖x(t; ỹ) - x†‖² ≤ 2 𝔼‖x(t; y) - x†‖² + 2 vainikkoConst² t δ²`. -/
theorem integral_norm_sarMildSolutionL2_perturbation_sq_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) {y y' : Y} {δ : ℝ}
    (hy' : y' ∈ Metric.closedBall y δ) (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ}
    (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
      2 * (∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) +
        2 * vainikkoConst ^ 2 * (t : ℝ) * δ ^ 2 := by
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y' hβ u hA.lam_pos hq htr hf t,
    bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y hβ u hA.lam_pos hq htr hf t]
  let a : ℝ := ‖showalterMean A x₀ y t - x_dag‖
  let b : ℝ := ‖showalterMean A x₀ y' t - showalterMean A x₀ y t‖
  have htri : ‖showalterMean A x₀ y' t - x_dag‖ ≤ a + b := by
    calc ‖showalterMean A x₀ y' t - x_dag‖
        = ‖(showalterMean A x₀ y t - x_dag) +
            (showalterMean A x₀ y' t - showalterMean A x₀ y t)‖ := by abel_nf
      _ ≤ a + b := norm_add_le _ _
  have hsq_ab : ‖showalterMean A x₀ y' t - x_dag‖ ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    have h1 : ‖showalterMean A x₀ y' t - x_dag‖ ^ 2 ≤ (a + b) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (a - b)]
  have hb_sq : b ^ 2 ≤ vainikkoConst ^ 2 * (t : ℝ) * δ ^ 2 := by
    have hnoise := norm_showalterMean_sub_showalterMean_sq_le hA x₀ y' y t.coe_nonneg
    have hnorm : ‖y' - y‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (dist_eq_norm y' y ▸ Metric.mem_closedBall.mp hy') 2
    exact hnoise.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hvar : 0 ≤ ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  linarith

end BestWorstDefinitions

/-! ### 2. Lemma 2 and Concrete Non-Vacuity -/

section BestWorstOne

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Sharp version of Lemma 2 (Eqs. (57)–(58), lines 648–669): if `𝔼‖x(t; y) - x†‖² = 0` for
all `t ≥ C₆ > 0`, then `bestWorstMSE ... δ ≤ C₆ * vainikkoConst ^ 2 * δ ^ 2`. -/
theorem bestWorstMSE_le_mul_sq_of_eq_zero {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {C₆ δ : ℝ} (hC₆ : 0 < C₆) (hδ : 0 ≤ δ)
    (hzero : ∀ t : ℝ≥0, C₆ ≤ (t : ℝ) →
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P = 0) :
    bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ C₆ * vainikkoConst ^ 2 * δ ^ 2 := by
  let t₀ : ℝ≥0 := ⟨C₆, hC₆.le⟩
  have ht₀ : 0 < t₀ := hC₆
  have hm0 := hzero t₀ le_rfl
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y hβ u hA.lam_pos hq htr hf t₀]
    at hm0
  have hbias_nn : 0 ≤ ‖showalterMean A x₀ y t₀ - x_dag‖ ^ 2 := sq_nonneg _
  have hvar_nn : 0 ≤ ∫ ω, ‖(sarNoiseL2 hβ u lam q f t₀) ω‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hbias0 : ‖showalterMean A x₀ y t₀ - x_dag‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith) hbias_nn)
  have hvar0 : ∫ ω, ‖(sarNoiseL2 hβ u lam q f t₀) ω‖ ^ 2 ∂P = 0 :=
    le_antisymm (by linarith) hvar_nn
  have hmean_eq : showalterMean A x₀ y t₀ = x_dag := sub_eq_zero.mp (norm_eq_zero.mp hbias0)
  refine bestWorstMSE_le_of_forall A x₀ x_dag y hβ u lam q f hδ ht₀ fun y' hy' ↦ ?_
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y' hβ u hA.lam_pos hq htr hf t₀,
    hvar0, add_zero, ← hmean_eq]
  have hnoise := norm_showalterMean_sub_showalterMean_sq_le hA x₀ y' y t₀.coe_nonneg
  have hnorm : ‖y' - y‖ ^ 2 ≤ δ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (dist_eq_norm y' y ▸ Metric.mem_closedBall.mp hy') 2
  have hbound : vainikkoConst ^ 2 * (t₀ : ℝ) * ‖y' - y‖ ^ 2 ≤
      C₆ * vainikkoConst ^ 2 * δ ^ 2 := by
    calc vainikkoConst ^ 2 * (t₀ : ℝ) * ‖y' - y‖ ^ 2
        ≤ vainikkoConst ^ 2 * (t₀ : ℝ) * δ ^ 2 :=
          mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = C₆ * vainikkoConst ^ 2 * δ ^ 2 := by change vainikkoConst ^ 2 * C₆ * δ ^ 2 = _; ring
  exact hnoise.trans hbound

/-- **Lemma 2 (Eq. (57), line 654)**: if `𝔼‖x(t; y) - x†‖² = 0` for all `t ≥ C₆ > 0`,
then `bestWorstMSE ... δ ≤ 2 * C₆ * vainikkoConst ^ 2 * δ ^ 2`. -/
theorem bestWorstMSE_le_of_eq_zero {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {C₆ δ : ℝ} (hC₆ : 0 < C₆) (hδ : 0 ≤ δ)
    (hzero : ∀ t : ℝ≥0, C₆ ≤ (t : ℝ) →
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P = 0) :
    bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ 2 * C₆ * vainikkoConst ^ 2 * δ ^ 2 := by
  refine (bestWorstMSE_le_mul_sq_of_eq_zero hA hq htr x₀ x_dag y hβ hf hC₆ hδ hzero).trans ?_
  have hnn : 0 ≤ C₆ * vainikkoConst ^ 2 * δ ^ 2 := by positivity
  linarith

/-- Non-vacuity witness for Lemma 2 on `(greenOp, greenCovOp)` with
`x₀ = x† = greenBenchX`, `y = greenBenchY`, and `f = 0`. -/
theorem nonvacuity_bestWorst1_greenBench :
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun j t ω ↦ gluedWienerProcess t (ω j)
    let P : Measure (ℕ → ℕ → C(unitInterval, ℝ)) :=
      Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ : IsIndepBrownianFamily β P := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    greenOp greenBenchX = greenBenchY ∧
      IsBoundedAuxFun (0 : ℝ → ℝ) ∧
      (∀ t : ℝ≥0, (1 : ℝ) ≤ (t : ℝ) →
        ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ
          greenKerPerpBasis greenSingularVal greenCovEigenval 0 t) ω - greenBenchX‖ ^ 2 ∂P = 0) ∧
      (∀ δ ≥ 0,
        bestWorstMSE greenOp greenBenchX greenBenchX greenBenchY hβ
          greenKerPerpBasis greenSingularVal greenCovEigenval 0 δ ≤
          2 * (1 : ℝ) * vainikkoConst ^ 2 * δ ^ 2) := by
  intro β P hβ
  have hzero : ∀ t : ℝ≥0, (1 : ℝ) ≤ (t : ℝ) →
      ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval 0 t) ω - greenBenchX‖ ^ 2 ∂P = 0 := by
    intro t _
    rw [bias_variance_decomposition_sarMildSolutionL2 greenOp greenBenchX greenBenchX greenBenchY
      hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval isBoundedAuxFun_zero t,
      showalterMean_exact_sub greenOp greenBenchX greenBenchX greenOp_greenBenchX t,
      sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add,
      integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval isBoundedAuxFun_zero t]
    have hvar0 : ∀ j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) 0 t = 0 := by
      intro j
      rw [modalSarVariance_def]
      simp [intervalIntegral.integral_zero]
    rw [tsum_congr hvar0, tsum_zero]
  refine ⟨greenOp_greenBenchX, isBoundedAuxFun_zero, hzero, fun δ hδ ↦ ?_⟩
  exact bestWorstMSE_le_of_eq_zero isSingularBasis_greenOp greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval greenBenchX greenBenchX greenBenchY hβ
    isBoundedAuxFun_zero zero_lt_one hδ hzero

end BestWorstOne

/-! ### 3. Modal Integrability, Spectral Gap Helper, and Lemma 3 Disproofs -/

section BestWorstTwoDisproofs

private lemma intervalIntegrable_modalSarVariance_integrand {lam_j q_j : ℝ} (hq : 0 ≤ q_j)
    {f : ℝ → ℝ} (hf : IsBoundedAuxFun f) (t : ℝ≥0) :
    IntervalIntegrable
      (fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
      volume 0 (t : ℝ) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg]
  let c : ℝ := 2 * lam_j ^ 2
  let M : ℝ := auxSupNorm f
  have hdom : IntegrableOn (fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2)
      (Set.Ioc 0 (t : ℝ)) volume :=
    ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-c * ((t : ℝ) - s)) * M ^ 2)
      |>.continuousOn).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hmeas_f : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (t : ℝ))) := by
    have hmem := (isBoundedAuxFun_iff f).mp hf
    exact hmem.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (fun _ (hx : _ ∈ Set.Ioc 0 (t : ℝ)) ↦ hx.1.le) le_rfl)
  have hmeas : AEStronglyMeasurable
      (fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2)
      (volume.restrict (Set.Ioc 0 (t : ℝ))) :=
    ((by fun_prop : Continuous fun s ↦ q_j * Real.exp (-2 * lam_j ^ 2 * ((t : ℝ) - s)))
      |>.aestronglyMeasurable).mul (hmeas_f.pow 2)
  refine hdom.mono' hmeas ?_
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 (t : ℝ)), |f s| ≤ M :=
    ae_restrict_of_ae_restrict_of_subset
      (fun _ (hx : _ ∈ Set.Ioc 0 (t : ℝ)) ↦ hx.1.le) (ae_abs_le_auxSupNorm_Ici hf)
  filter_upwards [hae] with s hs_bound
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hq (Real.exp_pos _).le) (sq_nonneg _))]
  have hsq : (f s) ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs_bound 2
  have hexp_eq : -c * ((t : ℝ) - s) = -2 * lam_j ^ 2 * ((t : ℝ) - s) := by dsimp [c]; ring
  rw [hexp_eq]
  exact mul_le_mul_of_nonneg_left hsq (mul_nonneg hq (Real.exp_pos _).le)

private lemma isIndexFunction_id_div_one_add :
    IsIndexFunction (fun s : ℝ ↦ s / (1 + s)) := by
  rw [isIndexFunction_iff]
  refine ⟨fun x hx ↦ div_pos hx (by linarith), ?_, ?_, ?_⟩
  · exact continuousOn_id.div (continuousOn_const.add continuousOn_id) fun x hx ↦
      by linarith [hx.out]
  · intro x hx y hy hxy
    rw [div_lt_div_iff₀ (by linarith [hx.out]) (by linarith [hy.out])]
    nlinarith
  · have hc : ContinuousAt (fun s : ℝ ↦ s / (1 + s)) 0 :=
      continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma isBoundedAuxFun_id_div_one_add :
    IsBoundedAuxFun (fun s : ℝ ↦ s / (1 + s)) := by
  refine IsBoundedAuxFun.of_bound ?_ (M := 1) fun s hs ↦ ?_
  · exact aestronglyMeasurable_Ici_of_continuousOn_Ioi
      (isIndexFunction_id_div_one_add.continuousOn)
  · rw [abs_of_nonneg (div_nonneg hs (by linarith))]
    exact (div_le_one (by linarith)).mpr (by linarith)

/-- **Disproof 1 for literal Lemma 3 (Eq. (59), lines 672–696)**:
for `f(s) = s / (1 + s)` on `(greenOp, greenCovOp)` with `x₀ = x† = greenBenchX` and
`y = greenBenchY`, `0 < MSE(t; y)` for all `t > 0`, yet `t⁻¹ MSE(t; y) → 0` as `t → 0⁺` and is
bounded above, so the balancing equation `MSE(t_δ; y) = δ² t_δ` fails to admit a root `t_δ > 0`
for sufficiently large `δ > 0`. -/
theorem not_literal_bestWorst2_t_delta_existence :
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun j t ω ↦ gluedWienerProcess t (ω j)
    let P : Measure (ℕ → ℕ → C(unitInterval, ℝ)) :=
      Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ : IsIndepBrownianFamily β P := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let f : ℝ → ℝ := fun s ↦ s / (1 + s)
    let mse : ℝ≥0 → ℝ := fun t ↦
      ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - greenBenchX‖ ^ 2 ∂P
    IsIndexFunction f ∧ IsBoundedAuxFun f ∧
      (∀ t : ℝ≥0, 0 < t → 0 < mse t) ∧
      Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * mse t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) ∧
      BddAbove ((fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * mse t) '' Set.Ioi 0) ∧
      (∃ δ > 0, ¬ ∃ t_δ : ℝ≥0, 0 < t_δ ∧ mse t_δ = δ ^ 2 * (t_δ : ℝ)) := by
  intro β P hβ f mse
  have hf_idx : IsIndexFunction f := isIndexFunction_id_div_one_add
  have hf_bdd : IsBoundedAuxFun f := isBoundedAuxFun_id_div_one_add
  have hmse_eq : ∀ t : ℝ≥0, mse t =
      ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
    intro t
    change ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ
      greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - greenBenchX‖ ^ 2 ∂P = _
    rw [bias_variance_decomposition_sarMildSolutionL2 greenOp greenBenchX greenBenchX greenBenchY
      hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t,
      showalterMean_exact_sub greenOp greenBenchX greenBenchX greenOp_greenBenchX t,
      sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add,
      integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bdd t]
  have hpos : ∀ t : ℝ≥0, 0 < t → 0 < mse t := by
    intro t ht
    rw [hmse_eq t]
    have hsum := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t
    have hmode0 : modalSarVariance (greenSingularVal 0) (greenCovEigenval 0) f t ≤
        ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t :=
      hsum.le_tsum 0 fun j _ ↦ modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ f t
    refine lt_of_lt_of_le ?_ hmode0
    rw [modalSarVariance_def]
    have ht_pos : (0 : ℝ) < (t : ℝ) := ht
    have hden_pos : 0 < 1 + (t : ℝ) := by linarith
    have hfrac_pos : 0 < ((t : ℝ) / 2) / (1 + (t : ℝ)) :=
      div_pos (half_pos ht_pos) hden_pos
    let c₀ : ℝ := greenCovEigenval 0 *
      Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ)) * (((t : ℝ) / 2) / (1 + (t : ℝ))) ^ 2
    have hc₀_pos : 0 < c₀ :=
      mul_pos (mul_pos (greenCovEigenval_pos 0) (Real.exp_pos _)) (sq_pos_of_pos hfrac_pos)
    have hint_all := intervalIntegrable_modalSarVariance_integrand
      (lam_j := greenSingularVal 0) (greenCovEigenval_nonneg 0) hf_bdd t
    have hhalf_nn : 0 ≤ (t : ℝ) / 2 := by linarith [t.coe_nonneg]
    have hhalf_le : (t : ℝ) / 2 ≤ (t : ℝ) := by linarith [t.coe_nonneg]
    have hsub_int : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
        greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
          (f s) ^ 2) ≤
        ∫ s in (0 : ℝ)..(t : ℝ),
          greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
            (f s) ^ 2 := by
      refine intervalIntegral.integral_mono_interval hhalf_nn hhalf_le le_rfl ?_ hint_all
      filter_upwards with s
      exact mul_nonneg (mul_nonneg (greenCovEigenval_nonneg 0) (Real.exp_pos _).le) (sq_nonneg _)
    have hlow_const : ((t : ℝ) / 2) * c₀ ≤ ∫ s in ((t : ℝ) / 2)..(t : ℝ),
        greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
          (f s) ^ 2 := by
      have hconst_int : ∫ _ in ((t : ℝ) / 2)..(t : ℝ), c₀ = ((t : ℝ) / 2) * c₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst_int]
      refine intervalIntegral.integral_mono_on hhalf_le intervalIntegrable_const
        (hint_all.mono_set (Set.uIcc_subset_uIcc_right
          (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨hhalf_nn, hhalf_le⟩)))
        fun s hs ↦ ?_
      have hexp : Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ)) ≤
          Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) := by
        apply Real.exp_le_exp.mpr
        have h1 : 0 ≤ 2 * (greenSingularVal 0) ^ 2 * s :=
          mul_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) (hhalf_nn.trans hs.1)
        linarith
      have hfs : ((t : ℝ) / 2) / (1 + (t : ℝ)) ≤ f s := by
        have hs_pos : 0 ≤ s := hhalf_nn.trans hs.1
        calc ((t : ℝ) / 2) / (1 + (t : ℝ))
            ≤ s / (1 + (t : ℝ)) :=
              div_le_div_of_nonneg_right hs.1 (by linarith [t.coe_nonneg])
          _ ≤ s / (1 + s) :=
              div_le_div_of_nonneg_left hs_pos (by linarith) (by linarith [hs.2])
      have hfs_sq : (((t : ℝ) / 2) / (1 + (t : ℝ))) ^ 2 ≤ (f s) ^ 2 :=
        pow_le_pow_left₀ hfrac_pos.le hfs 2
      dsimp only [c₀]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hexp (greenCovEigenval_nonneg 0))
        hfs_sq (sq_nonneg _) (mul_nonneg (greenCovEigenval_nonneg 0) (Real.exp_pos _).le)
    have hprod_pos : 0 < ((t : ℝ) / 2) * c₀ := mul_pos (half_pos ht) hc₀_pos
    linarith
  let Q : ℝ := ∑' j : ℕ, greenCovEigenval j
  have hQ_nn : 0 ≤ Q := tsum_nonneg greenCovEigenval_nonneg
  have hmse_le_mul : ∀ t : ℝ≥0, mse t ≤ Q * (t : ℝ) := by
    intro t
    rw [hmse_eq t]
    have hsum_var := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t
    have hsum_rhs := summable_greenCovEigenval.mul_right (t : ℝ)
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_var hsum_rhs
    rw [modalSarVariance_def]
    have h1 : (∫ s in (0 : ℝ)..(t : ℝ),
        greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
          (f s) ^ 2) ≤
        ∫ _ in (0 : ℝ)..(t : ℝ), greenCovEigenval j := by
      refine intervalIntegral.integral_mono_on t.coe_nonneg
        (intervalIntegrable_modalSarVariance_integrand (greenCovEigenval_nonneg j) hf_bdd t)
        intervalIntegrable_const fun s hs ↦ ?_
      have hexp1 : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ 2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
          linarith)
      have hfs1 : (f s) ^ 2 ≤ 1 := by
        have hfs_nn : 0 ≤ f s := div_nonneg hs.1 (by linarith [hs.1])
        have hfs_le : f s ≤ 1 := (div_le_one (by linarith [hs.1])).mpr (by linarith [hs.1])
        nlinarith
      calc greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
              (f s) ^ 2
          ≤ greenCovEigenval j * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (greenCovEigenval_nonneg j)) hfs1
              (sq_nonneg _) (mul_nonneg (greenCovEigenval_nonneg j) zero_le_one)
        _ = greenCovEigenval j := by ring
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hmse_le_cube : ∀ t : ℝ≥0, mse t ≤ Q * (t : ℝ) ^ 3 := by
    intro t
    rw [hmse_eq t]
    have hsum_var := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t
    have hsum_rhs := summable_greenCovEigenval.mul_right ((t : ℝ) ^ 3)
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_var hsum_rhs
    rw [modalSarVariance_def]
    have h1 : (∫ s in (0 : ℝ)..(t : ℝ),
        greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
          (f s) ^ 2) ≤
        ∫ _ in (0 : ℝ)..(t : ℝ), greenCovEigenval j * (t : ℝ) ^ 2 := by
      refine intervalIntegral.integral_mono_on t.coe_nonneg
        (intervalIntegrable_modalSarVariance_integrand (greenCovEigenval_nonneg j) hf_bdd t)
        intervalIntegrable_const fun s hs ↦ ?_
      have hexp1 : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ 2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
          linarith)
      have hfs_le : f s ≤ (t : ℝ) := by
        dsimp only [f]
        exact (div_le_self hs.1 (by linarith [hs.1])).trans hs.2
      have hfs_sq : (f s) ^ 2 ≤ (t : ℝ) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hs.1 (by linarith [hs.1])) hfs_le 2
      calc greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
              (f s) ^ 2
          ≤ greenCovEigenval j * 1 * (t : ℝ) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hexp1 (greenCovEigenval_nonneg j)) hfs_sq
              (sq_nonneg _) (mul_nonneg (greenCovEigenval_nonneg j) zero_le_one)
        _ = greenCovEigenval j * (t : ℝ) ^ 2 := by ring
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  have htend0 : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * mse t) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have htop : Tendsto (fun t : ℝ≥0 ↦ Q * (t : ℝ) ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
        NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using (hcoe.pow 2).const_mul Q
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_nonneg (inv_nonneg.mpr t.coe_nonneg) (hpos t ht).le
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := ht
      calc (t : ℝ)⁻¹ * mse t
          ≤ (t : ℝ)⁻¹ * (Q * (t : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left (hmse_le_cube t) (inv_nonneg.mpr t.coe_nonneg)
        _ = Q * (t : ℝ) ^ 2 := by field_simp [ht_pos.ne']
  have hbdd_above : BddAbove ((fun t : ℝ≥0 ↦ (t : ℝ)⁻¹ * mse t) '' Set.Ioi 0) := by
    refine ⟨Q, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := ht
    calc (t : ℝ)⁻¹ * mse t
        ≤ (t : ℝ)⁻¹ * (Q * (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (hmse_le_mul t) (inv_nonneg.mpr t.coe_nonneg)
      _ = Q := by field_simp [ht_pos.ne']
  refine ⟨hf_idx, hf_bdd, hpos, htend0, hbdd_above, Real.sqrt (Q + 1), Real.sqrt_pos.mpr
    (by linarith), ?_⟩
  rintro ⟨t_δ, ht_δ, hEq⟩
  have ht_pos : (0 : ℝ) < (t_δ : ℝ) := ht_δ
  have hsq : Real.sqrt (Q + 1) ^ 2 = Q + 1 := Real.sq_sqrt (by linarith)
  rw [hsq] at hEq
  have hle := hmse_le_mul t_δ
  nlinarith

/-- **Disproof 2 for literal Lemma 3 (Eq. (60), lines 672–683)**:
for `f = 1` on `(greenOp, greenCovOp)` with `x₀ = x† = greenBenchX` and `y = greenBenchY`,
`0 < MSE(t; y)` for all `t > 0`, `∃ δ > 0, t_δ > 0, MSE(t_δ; y) = δ² t_δ`, yet
`bestWorstMSE ... δ = 0`, refuting `∃ C₈ > 0, C₈ δ² t_δ ≤ bestWorstMSE ... δ`. -/
theorem not_literal_bestWorst2_lower_bound :
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun j t ω ↦ gluedWienerProcess t (ω j)
    let P : Measure (ℕ → ℕ → C(unitInterval, ℝ)) :=
      Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ : IsIndepBrownianFamily β P := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let f : ℝ → ℝ := fun _ ↦ 1
    let mse : MeasureTheory.Lp ℝ 2 unitIccMeasure → ℝ≥0 → ℝ := fun y' t ↦
      ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX y' hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - greenBenchX‖ ^ 2 ∂P
    IsBoundedAuxFun f ∧
      (∀ t : ℝ≥0, 0 < t → 0 < mse greenBenchY t) ∧
      ∃ δ > 0, ∃ t_δ : ℝ≥0, 0 < t_δ ∧ mse greenBenchY t_δ = δ ^ 2 * (t_δ : ℝ) ∧
        bestWorstMSE greenOp greenBenchX greenBenchX greenBenchY hβ
          greenKerPerpBasis greenSingularVal greenCovEigenval f δ = 0 ∧
        ¬ ∃ C₈ > 0, C₈ * δ ^ 2 * (t_δ : ℝ) ≤
          bestWorstMSE greenOp greenBenchX greenBenchX greenBenchY hβ
            greenKerPerpBasis greenSingularVal greenCovEigenval f δ := by
  intro β P hβ f mse
  have hf_bdd : IsBoundedAuxFun f := isBoundedAuxFun_const 1
  have hmse_y : ∀ t : ℝ≥0, mse greenBenchY t =
      ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
    intro t
    change ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ
      greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - greenBenchX‖ ^ 2 ∂P = _
    rw [bias_variance_decomposition_sarMildSolutionL2 greenOp greenBenchX greenBenchX greenBenchY
      hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t,
      showalterMean_exact_sub greenOp greenBenchX greenBenchX greenOp_greenBenchX t,
      sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add,
      integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bdd t]
  have hpos : ∀ t : ℝ≥0, 0 < t → 0 < mse greenBenchY t := by
    intro t ht
    rw [hmse_y t]
    have hsum := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t
    have hmode0 :=
      hsum.le_tsum 0 fun j _ ↦ modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ f t
    refine lt_of_lt_of_le ?_ hmode0
    rw [modalSarVariance_def]
    let c₀ : ℝ := greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ))
    have hc₀_pos : 0 < c₀ := mul_pos (greenCovEigenval_pos 0) (Real.exp_pos _)
    have hconst : ∫ _ in (0 : ℝ)..(t : ℝ), c₀ = (t : ℝ) * c₀ := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hlow : (t : ℝ) * c₀ ≤ ∫ s in (0 : ℝ)..(t : ℝ),
        greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
          (f s) ^ 2 := by
      rw [← hconst]
      refine intervalIntegral.integral_mono_on t.coe_nonneg intervalIntegrable_const
        (intervalIntegrable_modalSarVariance_integrand (greenCovEigenval_nonneg 0) hf_bdd t)
        fun s hs ↦ ?_
      have hexp : Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ)) ≤
          Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) := by
        apply Real.exp_le_exp.mpr
        have h1 : 0 ≤ 2 * (greenSingularVal 0) ^ 2 * s := mul_nonneg (by positivity) hs.1
        linarith
      simp only [f, one_pow, mul_one]
      exact mul_le_mul_of_nonneg_left hexp (greenCovEigenval_nonneg 0)
    have hprod_pos : 0 < (t : ℝ) * c₀ := mul_pos ht hc₀_pos
    linarith
  let δ : ℝ := Real.sqrt (mse greenBenchY 1)
  have hmse1_pos : 0 < mse greenBenchY 1 := hpos 1 zero_lt_one
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hmse1_pos
  have hmse1_eq : mse greenBenchY 1 = δ ^ 2 * ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one, mul_one, Real.sq_sqrt hmse1_pos.le]
  let Q : ℝ := ∑' j : ℕ, greenCovEigenval j
  have hQ_nn : 0 ≤ Q := tsum_nonneg greenCovEigenval_nonneg
  have hbw_zero : bestWorstMSE greenOp greenBenchX greenBenchX greenBenchY hβ
      greenKerPerpBasis greenSingularVal greenCovEigenval f δ = 0 := by
    refine le_antisymm ?_ (bestWorstMSE_nonneg _ _ _ _ _ _ _ _ _ _)
    refine bestWorstMSE_le_of_forall_inf greenOp greenBenchX greenBenchX greenBenchY hβ
      greenKerPerpBasis greenSingularVal greenCovEigenval f hδ_pos.le fun y' hy' ↦ ?_
    have hbdd : BddBelow ((fun t : ℝ≥0 ↦ mse y' t) '' Set.Ioi (0 : ℝ≥0)) :=
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
    let C : ℝ := vainikkoConst ^ 2 * δ ^ 2 + Q
    have hC_pos : 0 < C + 1 := by positivity
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]
    let tε : ℝ≥0 := ⟨ε / (C + 1), div_nonneg hε.le hC_pos.le⟩
    have htε_pos : 0 < tε := div_pos hε hC_pos
    refine (csInf_le hbdd ⟨tε, htε_pos, rfl⟩).trans ?_
    change mse y' tε ≤ ε
    dsimp only [mse]
    rw [bias_variance_decomposition_sarMildSolutionL2 greenOp greenBenchX greenBenchX y'
      hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd tε,
      integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bdd tε]
    have hmean_eq : showalterMean greenOp greenBenchX greenBenchY tε = greenBenchX := by
      rw [← sub_eq_zero,
        showalterMean_exact_sub greenOp greenBenchX greenBenchX greenOp_greenBenchX tε,
        sub_self, map_zero]
    have hbias_le : ‖showalterMean greenOp greenBenchX y' tε - greenBenchX‖ ^ 2 ≤
        vainikkoConst ^ 2 * (tε : ℝ) * δ ^ 2 := by
      have h1 := norm_showalterMean_sub_showalterMean_sq_le isSingularBasis_greenOp
        greenBenchX y' greenBenchY tε.coe_nonneg
      rw [hmean_eq] at h1
      have hnorm : ‖y' - greenBenchY‖ ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (dist_eq_norm y' greenBenchY ▸ Metric.mem_closedBall.mp hy') 2
      exact h1.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    have hvar_le : (∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f tε) ≤
        Q * (tε : ℝ) := by
      have hsum_var := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bdd tε
      have hsum_rhs := summable_greenCovEigenval.mul_right (tε : ℝ)
      rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_var hsum_rhs
      rw [modalSarVariance_def]
      have h1 : (∫ s in (0 : ℝ)..(tε : ℝ),
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tε : ℝ) - s)) *
            (f s) ^ 2) ≤
          ∫ _ in (0 : ℝ)..(tε : ℝ), greenCovEigenval j := by
        refine intervalIntegral.integral_mono_on tε.coe_nonneg
          (intervalIntegrable_modalSarVariance_integrand (greenCovEigenval_nonneg j) hf_bdd tε)
          intervalIntegrable_const fun s hs ↦ ?_
        have hexp1 : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tε : ℝ) - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by
            have h1 : 0 ≤ 2 * (greenSingularVal j) ^ 2 * ((tε : ℝ) - s) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
            linarith)
        simp only [f, one_pow, mul_one]
        exact mul_le_of_le_one_right (greenCovEigenval_nonneg j) hexp1
      refine h1.trans_eq ?_
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    calc ‖showalterMean greenOp greenBenchX y' tε - greenBenchX‖ ^ 2 +
          ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f tε
        ≤ vainikkoConst ^ 2 * (tε : ℝ) * δ ^ 2 + Q * (tε : ℝ) := add_le_add hbias_le hvar_le
      _ = C * (tε : ℝ) := by dsimp [C]; ring
      _ ≤ (C + 1) * (tε : ℝ) := by nlinarith [tε.coe_nonneg]
      _ = ε := by change (C + 1) * (ε / (C + 1)) = ε; field_simp [hC_pos.ne']
  refine ⟨hf_bdd, hpos, δ, hδ_pos, 1, zero_lt_one, hmse1_eq, hbw_zero, ?_⟩
  rintro ⟨C₈, hC₈, hle⟩
  rw [hbw_zero] at hle
  have hpos_prod : 0 < C₈ * δ ^ 2 * ((1 : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_one, mul_one]
    exact mul_pos hC₈ (sq_pos_of_pos hδ_pos)
  linarith

/-- **Disproof 3 (proof of Lemma 3, line 721)**: for `lam j = exp (-(2 : ℝ) ^ j)`,
there is no constant `κ_A ≥ 1` such that every `s ∈ (0, (lam 0)²]` brackets an eigenvalue
`(lam j)² ∈ [s / κ_A, s]`. -/
theorem not_uniform_spectral_gap_exp_neg_two_pow :
    let lam : ℕ → ℝ := fun j ↦ Real.exp (-(2 : ℝ) ^ j)
    (∀ j, 0 < lam j) ∧ Antitone lam ∧ Tendsto lam atTop (𝓝 0) ∧
      ¬ ∃ κ_A : ℝ, 1 ≤ κ_A ∧ ∀ s ∈ Set.Ioc 0 ((lam 0) ^ 2),
        ∃ j : ℕ, s / κ_A ≤ (lam j) ^ 2 ∧ (lam j) ^ 2 ≤ s := by
  intro lam
  refine ⟨fun j ↦ Real.exp_pos _, ?_, ?_, ?_⟩
  · intro i j hij
    apply Real.exp_le_exp.mpr
    have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hij
    linarith
  · have harg : Tendsto (fun j : ℕ ↦ -((2 : ℝ) ^ j)) atTop atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (-b)
      refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
      have h1 : (j : ℝ) < (2 : ℝ) ^ j := by
        exact_mod_cast Nat.lt_two_pow_self (n := j)
      have h2 : (-b : ℝ) < (j : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hj)
      linarith
    exact Real.tendsto_exp_atBot.comp harg
  · rintro ⟨κ_A, hκ, hgap⟩
    let j : ℕ := Nat.ceil (max 1 κ_A)
    have hj1 : 1 ≤ j := Nat.one_le_ceil_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    have hκ_j : κ_A ≤ (j : ℝ) := (le_max_right 1 κ_A).trans (Nat.le_ceil _)
    have hj_pow : (j : ℝ) < (2 : ℝ) ^ j := by
      exact_mod_cast Nat.lt_two_pow_self (n := j)
    have h2pow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj1
      simpa using (by exact_mod_cast this : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ j)
    have hsq_eq : ∀ k : ℕ, (lam k) ^ 2 = Real.exp (-((2 : ℝ) ^ (k + 1))) := by
      intro k
      dsimp only [lam]
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      rw [pow_succ]
      ring
    let s : ℝ := Real.exp (-3 * (2 : ℝ) ^ j)
    have hs_mem : s ∈ Set.Ioc 0 ((lam 0) ^ 2) := by
      refine ⟨Real.exp_pos _, ?_⟩
      rw [hsq_eq 0, pow_one]
      apply Real.exp_le_exp.mpr
      linarith
    obtain ⟨k, hlb, hub⟩ := hgap s hs_mem
    rw [hsq_eq k] at hlb hub
    have hexp_le : (3 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) := by
      have hlog := Real.exp_le_exp.mp hub
      linarith
    have hk_ge : j + 1 ≤ k := by
      by_contra hlt
      have hle : k + 1 ≤ j + 1 := by omega
      have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (j + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      have h2j1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by rw [pow_succ]; ring
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      linarith
    have hpow_k : 4 * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (k + 1) := by
      have hle : j + 2 ≤ k + 1 := Nat.add_le_add_right hk_ge 1
      have h1 : (2 : ℝ) ^ (j + 2) ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hle
      have h2 : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by rw [pow_succ, pow_succ]; ring
      linarith
    have hκ_pos : 0 < κ_A := zero_lt_one.trans_le hκ
    have hcomb : Real.exp ((2 : ℝ) ^ j) ≤ κ_A := by
      have h1 : Real.exp (-3 * (2 : ℝ) ^ j) ≤ Real.exp (-((2 : ℝ) ^ (k + 1))) * κ_A :=
        (div_le_iff₀ hκ_pos).mp hlb
      have h2 : Real.exp (-((2 : ℝ) ^ (k + 1))) ≤ Real.exp (-4 * (2 : ℝ) ^ j) :=
        Real.exp_le_exp.mpr (by linarith)
      have h3 : Real.exp (-3 * (2 : ℝ) ^ j) ≤ κ_A * Real.exp (-4 * (2 : ℝ) ^ j) := by
        calc Real.exp (-3 * (2 : ℝ) ^ j)
            ≤ Real.exp (-((2 : ℝ) ^ (k + 1))) * κ_A := h1
          _ = κ_A * Real.exp (-((2 : ℝ) ^ (k + 1))) := mul_comm _ _
          _ ≤ κ_A * Real.exp (-4 * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left h2 hκ_pos.le
      have h4 : Real.exp (-3 * (2 : ℝ) ^ j) * Real.exp (4 * (2 : ℝ) ^ j) ≤
          (κ_A * Real.exp (-4 * (2 : ℝ) ^ j)) * Real.exp (4 * (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos (4 * (2 : ℝ) ^ j)).le
      rw [← Real.exp_add, show -3 * (2 : ℝ) ^ j + 4 * (2 : ℝ) ^ j = (2 : ℝ) ^ j by ring] at h4
      rw [mul_assoc, ← Real.exp_add, show -4 * (2 : ℝ) ^ j + 4 * (2 : ℝ) ^ j = 0 by ring,
        Real.exp_zero, mul_one] at h4
      exact h4
    have hlt_exp : (2 : ℝ) ^ j < Real.exp ((2 : ℝ) ^ j) := by
      linarith [Real.add_one_le_exp ((2 : ℝ) ^ j)]
    linarith

/-- Consecutive squared-singular-value ratio control `(lam j)² ≤ κ_A (lam (j + 1))²` implies the
uniform spectral-gap containment property on `(0, (lam 0)²]`. -/
theorem exists_spectral_gap_of_sq_ratio_le {lam : ℕ → ℝ}
    (hlam_tend : Tendsto lam atTop (𝓝 0)) {κ_A : ℝ} (hκ : 1 ≤ κ_A)
    (hratio : ∀ j, (lam j) ^ 2 ≤ κ_A * (lam (j + 1)) ^ 2) :
    ∀ s ∈ Set.Ioc 0 ((lam 0) ^ 2), ∃ j : ℕ, s / κ_A ≤ (lam j) ^ 2 ∧ (lam j) ^ 2 ≤ s := by
  classical
  intro s hs
  have hex : ∃ j : ℕ, (lam j) ^ 2 ≤ s := by
    have hsq : Tendsto (fun j : ℕ ↦ (lam j) ^ 2) atTop (𝓝 0) := by
      simpa using hlam_tend.pow 2
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hsq (gt_mem_nhds hs.1))
    exact ⟨N, (hN N le_rfl).le⟩
  let j : ℕ := Nat.find hex
  refine ⟨j, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
  · rw [hj0]
    have hκ_pos : 0 < κ_A := zero_lt_one.trans_le hκ
    exact (div_le_self hs.1.le hκ).trans hs.2
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have hm_lt : m < j := by omega
    have hnot : ¬ (lam m) ^ 2 ≤ s := Nat.find_min hex hm_lt
    have hs_lt : s < (lam m) ^ 2 := lt_of_not_ge hnot
    have hκ_pos : 0 < κ_A := zero_lt_one.trans_le hκ
    calc s / κ_A ≤ (lam m) ^ 2 / κ_A := div_le_div_of_nonneg_right hs_lt.le hκ_pos.le
      _ ≤ (lam (m + 1)) ^ 2 := (div_le_iff₀' hκ_pos).mpr (hratio m)
      _ = (lam j) ^ 2 := by congr 2; omega

end BestWorstTwoDisproofs

/-! ### 4. Repaired Lemma 3 Upper and Lower Bounds -/

section BestWorstTwoRepaired

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Repaired Lemma 3 upper bound (Eq. (60), line 705)**:
for any `t_δ > 0` satisfying `MSE(t_δ; y) = δ² t_δ`,
`bestWorstMSE ... δ ≤ 2 * (1 + vainikkoConst ^ 2) * δ ^ 2 * (t_δ : ℝ)`. -/
theorem bestWorstMSE_le_of_mse_eq_sq_mul {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {δ : ℝ} (hδ : 0 ≤ δ) {t_δ : ℝ≥0} (htδ : 0 < t_δ)
    (hmse : ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t_δ) ω - x_dag‖ ^ 2 ∂P =
      δ ^ 2 * (t_δ : ℝ)) :
    bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤
      2 * (1 + vainikkoConst ^ 2) * δ ^ 2 * (t_δ : ℝ) := by
  refine bestWorstMSE_le_of_forall A x₀ x_dag y hβ u lam q f hδ htδ fun y' hy' ↦ ?_
  have hpert := integral_norm_sarMildSolutionL2_perturbation_sq_le hA hq htr x₀ x_dag hy' hβ hf t_δ
  rw [hmse] at hpert
  linarith

private lemma showalterMean_add_smul_sub_showalterMean {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (x₀ : X) (y : Y) (c t : ℝ) (j : ℕ) :
    showalterMean A x₀ (y + c • v j) t - showalterMean A x₀ y t =
      (c * (1 - Real.exp (-(lam j) ^ 2 * t)) / lam j) • (u j : X) := by
  have hcont : ∀ w : Y,
      Continuous (fun s : ℝ ↦ NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint w)) :=
    fun w ↦ (((differentiable_exp_smul_const (𝕂 := ℝ) A.gramOp).continuous).comp
      (continuous_const.sub continuous_id).neg).clm_apply continuous_const
  have hsub : showalterMean A x₀ (y + c • v j) t - showalterMean A x₀ y t =
      ∫ s in (0 : ℝ)..t, NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint (c • v j)) := by
    rw [showalterMean_def, showalterMean_def, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub ((hcont _).intervalIntegrable 0 t)
        ((hcont _).intervalIntegrable 0 t)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← map_sub (NormedSpace.exp (-(t - s) • A.gramOp)), ← map_sub A.adjoint]
    simp
  rw [hsub]
  have hcongr : (∫ s in (0 : ℝ)..t,
      NormedSpace.exp (-(t - s) • A.gramOp) (A.adjoint (c • v j))) =
      ∫ s in (0 : ℝ)..t,
        (c * lam j * Real.exp (-(lam j) ^ 2 * (t - s))) • (u j : X) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [map_smul A.adjoint, hA.adjoint_apply_v j, smul_smul,
      map_smul (NormedSpace.exp (-(t - s) • A.gramOp)),
      exp_neg_smul_gramOp_apply_u hA (t - s) j, smul_smul]
  rw [hcongr, intervalIntegral.integral_smul_const]
  congr 1
  let d : ℝ := (lam j) ^ 2
  have hd_ne : d ≠ 0 := pow_ne_zero 2 (hA.lam_pos j).ne'
  let G : ℝ → ℝ := fun s ↦ c * lam j * (Real.exp (-d * (t - s)) / d)
  have hG_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt G (c * lam j * Real.exp (-d * (t - s))) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -d * (t - r)) d s := by
      simpa using ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-d)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-d * (t - r)) / d)
        (Real.exp (-d * (t - s))) s := by
      refine ((Real.hasDerivAt_exp (-d * (t - s))).comp s hlin |>.div_const d).congr_deriv ?_
      field_simp [hd_ne]
    exact hexp.const_mul (c * lam j)
  have hG_int : IntervalIntegrable (fun s ↦ c * lam j * Real.exp (-d * (t - s))) volume 0 t :=
    (by fun_prop : Continuous fun s ↦ c * lam j * Real.exp (-d * (t - s))).intervalIntegrable 0 t
  change (∫ s in (0 : ℝ)..t, c * lam j * Real.exp (-d * (t - s))) = _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_int]
  simp only [G, sub_self, mul_zero, Real.exp_zero, sub_zero, d]
  have hlam_ne : lam j ≠ 0 := (hA.lam_pos j).ne'
  field_simp [hlam_ne]

private lemma inner_exp_neg_smul_gramOp_u {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (z : X) (t : ℝ) (j : ℕ) :
    ⟪NormedSpace.exp (-t • A.gramOp) z, (u j : X)⟫_ℝ =
      Real.exp (-(lam j) ^ 2 * t) * ⟪z, (u j : X)⟫_ℝ := by
  have hsm0 : showalterMean A z 0 t = NormedSpace.exp (-t • A.gramOp) z := by
    simp only [showalterMean_def, map_zero, intervalIntegral.integral_zero, add_zero]
  have hinner := inner_u_showalterMean hA z 0 t j
  rw [hsm0, inner_zero_left, mul_zero, add_zero] at hinner
  exact hinner

private lemma exists_mem_closedBall_mse_ge_add_mode {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ k, 0 ≤ q k)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) :
    ∃ y' ∈ Metric.closedBall y δ, ∀ t : ℝ≥0,
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P +
          δ ^ 2 * (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) ^ 2 / (lam j) ^ 2 ≤
        ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P := by
  let s_δ : ℝ := if 0 ≤ ⟪x₀ - x_dag, (u j : X)⟫_ℝ then 1 else -1
  let y' : Y := y + (s_δ * δ) • v j
  have hs_sq : s_δ ^ 2 = 1 := by dsimp [s_δ]; split_ifs <;> norm_num
  have hs_abs : |s_δ| = 1 := by dsimp [s_δ]; split_ifs <;> norm_num
  have hs_inner : 0 ≤ s_δ * ⟪x₀ - x_dag, (u j : X)⟫_ℝ := by
    dsimp [s_δ]
    split_ifs with h
    · simpa using h
    · linarith [not_le.mp h]
  have hy'_mem : y' ∈ Metric.closedBall y δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : y' - y = (s_δ * δ) • v j := by dsimp [y']; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, abs_of_nonneg hδ, one_mul,
      hA.orthonormal_v.1 j, mul_one]
  refine ⟨y', hy'_mem, fun t ↦ ?_⟩
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y' hβ u hA.lam_pos hq htr hf t,
    bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y hβ u hA.lam_pos hq htr hf t]
  let a : X := showalterMean A x₀ y t - x_dag
  let α : ℝ := s_δ * δ * (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) / lam j
  let b : X := α • (u j : X)
  have hb_eq : showalterMean A x₀ y' t - showalterMean A x₀ y t = b :=
    showalterMean_add_smul_sub_showalterMean hA x₀ y (s_δ * δ) (t : ℝ) j
  have hsplit : showalterMean A x₀ y' t - x_dag = a + b := by
    rw [← hb_eq]
    dsimp only [a]
    abel
  have hcross : 0 ≤ ⟪a, b⟫_ℝ := by
    dsimp only [a, b]
    rw [showalterMean_exact_sub A x₀ x_dag hy (t : ℝ), real_inner_smul_right,
      inner_exp_neg_smul_gramOp_u hA (x₀ - x_dag) (t : ℝ) j]
    have hrew : α * (Real.exp (-(lam j) ^ 2 * (t : ℝ)) * ⟪x₀ - x_dag, (u j : X)⟫_ℝ) =
        (δ * (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) / lam j *
          Real.exp (-(lam j) ^ 2 * (t : ℝ))) * (s_δ * ⟪x₀ - x_dag, (u j : X)⟫_ℝ) := by
      dsimp only [α]; ring
    rw [hrew]
    have h1 : 0 ≤ 1 - Real.exp (-(lam j) ^ 2 * (t : ℝ)) := by
      rw [sub_nonneg, Real.exp_le_one_iff]
      have hnonneg : 0 ≤ (lam j) ^ 2 * (t : ℝ) := mul_nonneg (sq_nonneg _) t.coe_nonneg
      linarith
    exact mul_nonneg
      (mul_nonneg (div_nonneg (mul_nonneg hδ h1) (hA.lam_pos j).le) (Real.exp_pos _).le)
      hs_inner
  have hnorm_b : ‖b‖ ^ 2 = δ ^ 2 * (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) ^ 2 / (lam j) ^ 2 := by
    have hu1 : ‖(u j : X)‖ = 1 := u.orthonormal.1 j
    dsimp only [b]
    rw [norm_smul, Real.norm_eq_abs, hu1, mul_one, sq_abs]
    dsimp only [α]
    rw [div_pow, mul_pow, mul_pow, hs_sq, one_mul]
  have hnorm_sq : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖showalterMean A x₀ y' t - x_dag‖ ^ 2 := by
    rw [hsplit, norm_add_sq_real]
    linarith
  rw [hnorm_b] at hnorm_sq
  dsimp only [a] at hnorm_sq
  linarith

/-- **Repaired Lemma 3 lower bound when `(t_δ : ℝ)⁻¹ ≤ ‖A‖ ^ 2` (Eq. (60), lines
721–750)**: recovers the sharp gap constant `(1 - Real.exp (-1 / κ_A)) ^ 2`. -/
theorem bestWorst2_lower_bound_of_inv_le_opNorm_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X} {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {κ_A : ℝ} (hκ : 1 ≤ κ_A)
    (hgap : ∀ s ∈ Set.Ioc 0 (‖A‖ ^ 2), ∃ j : ℕ, s / κ_A ≤ (lam j) ^ 2 ∧ (lam j) ^ 2 ≤ s)
    (hanti : AntitoneOn (fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) (Set.Ioi (0 : ℝ≥0)))
    {δ : ℝ} (hδ : 0 < δ) {t_δ : ℝ≥0} (htδ : 0 < t_δ) (htδ_inv : (t_δ : ℝ)⁻¹ ≤ ‖A‖ ^ 2)
    (hmse : ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t_δ) ω - x_dag‖ ^ 2 ∂P =
      δ ^ 2 * (t_δ : ℝ)) :
    (1 - Real.exp (-1 / κ_A)) ^ 2 * δ ^ 2 * (t_δ : ℝ) ≤
      bestWorstMSE A x₀ x_dag y hβ u lam q f δ := by
  have htδ_pos : (0 : ℝ) < (t_δ : ℝ) := htδ
  have hs_mem : (t_δ : ℝ)⁻¹ ∈ Set.Ioc 0 (‖A‖ ^ 2) := ⟨inv_pos.mpr htδ_pos, htδ_inv⟩
  obtain ⟨j, hlam_lb, hlam_ub⟩ := hgap (t_δ : ℝ)⁻¹ hs_mem
  obtain ⟨y', hy'_mem, hy'_lb⟩ :=
    exists_mem_closedBall_mse_ge_add_mode hA hq htr x₀ x_dag hy hβ hf hδ.le j
  refine le_bestWorstMSE_of_mem_forall x₀ x_dag hβ hA hq htr hf hy'_mem fun t ht ↦ ?_
  have hκ_pos : 0 < κ_A := zero_lt_one.trans_le hκ
  have hconst_le_one : (1 - Real.exp (-1 / κ_A)) ^ 2 ≤ 1 := by
    have h1 : 0 ≤ 1 - Real.exp (-1 / κ_A) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hκ_pos.le))
    have h2 : 1 - Real.exp (-1 / κ_A) ≤ 1 := by linarith [Real.exp_pos (-1 / κ_A)]
    nlinarith
  rcases le_or_gt t t_δ with htt | htt
  · have h_anti := hanti ht htδ htt
    have h_mode_nn : 0 ≤ δ ^ 2 * (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) ^ 2 / (lam j) ^ 2 := by
      positivity
    calc (1 - Real.exp (-1 / κ_A)) ^ 2 * δ ^ 2 * (t_δ : ℝ)
        ≤ 1 * δ ^ 2 * (t_δ : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst_le_one (sq_nonneg _))
            t_δ.coe_nonneg
      _ = ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t_δ) ω - x_dag‖ ^ 2 ∂P := by
          rw [one_mul, hmse]
      _ ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P := h_anti
      _ ≤ _ := by linarith [hy'_lb t]
  · have ht_ge : (t_δ : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr htt.le
    have h1κ : 1 / κ_A ≤ (lam j) ^ 2 * (t : ℝ) := by
      have h1 : (t_δ : ℝ)⁻¹ / κ_A * (t_δ : ℝ) ≤ (lam j) ^ 2 * (t : ℝ) :=
        mul_le_mul hlam_lb ht_ge t_δ.coe_nonneg (sq_nonneg _)
      have h2 : (t_δ : ℝ)⁻¹ / κ_A * (t_δ : ℝ) = 1 / κ_A := by field_simp [htδ_pos.ne']
      linarith
    have hexp : Real.exp (-(lam j) ^ 2 * (t : ℝ)) ≤ Real.exp (-1 / κ_A) :=
      Real.exp_le_exp.mpr (by linarith [show (-1 : ℝ) / κ_A = -(1 / κ_A) by ring])
    have hsub_pos : 0 ≤ 1 - Real.exp (-1 / κ_A) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hκ_pos.le))
    have hsq : (1 - Real.exp (-1 / κ_A)) ^ 2 ≤
        (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) ^ 2 :=
      pow_le_pow_left₀ hsub_pos (by linarith) 2
    have hlam_inv : (t_δ : ℝ) ≤ ((lam j) ^ 2)⁻¹ := by
      have h1 := inv_anti₀ (sq_pos_of_pos (hA.lam_pos j)) hlam_ub
      rwa [inv_inv] at h1
    have hmse_nn : 0 ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    calc (1 - Real.exp (-1 / κ_A)) ^ 2 * δ ^ 2 * (t_δ : ℝ)
        ≤ (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) ^ 2 * δ ^ 2 * ((lam j) ^ 2)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) hlam_inv
            t_δ.coe_nonneg (by positivity)
      _ = δ ^ 2 * (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) ^ 2 / (lam j) ^ 2 := by
          rw [div_eq_mul_inv]; ring
      _ ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P +
            δ ^ 2 * (1 - Real.exp (-(lam j) ^ 2 * (t : ℝ))) ^ 2 / (lam j) ^ 2 :=
          le_add_of_nonneg_left hmse_nn
      _ ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P := hy'_lb t

private lemma exp_neg_two_mul_mse_le_of_le_inv_opNorm_sq {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {t_δ t : ℝ≥0} (ht1 : t_δ ≤ t) (ht2 : (t : ℝ) ≤ (‖A‖ ^ 2)⁻¹) :
    Real.exp (-2) *
        ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t_δ) ω - x_dag‖ ^ 2 ∂P ≤
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P := by
  rw [bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y hβ u hA.lam_pos hq htr hf t_δ,
    bias_variance_decomposition_sarMildSolutionL2 A x₀ x_dag y hβ u hA.lam_pos hq htr hf t,
    mul_add]
  have hA_pos : 0 < ‖A‖ := (lam_zero_eq_opNorm hA) ▸ hA.lam_pos 0
  have hdiff_nn : 0 ≤ (t : ℝ) - (t_δ : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht1)
  have hdiff_le : (t : ℝ) - (t_δ : ℝ) ≤ (‖A‖ ^ 2)⁻¹ := by linarith [t_δ.coe_nonneg]
  have hlam_bound : ∀ j : ℕ, 2 * (lam j) ^ 2 * ((t : ℝ) - (t_δ : ℝ)) ≤ 2 := fun j ↦ by
    have hlam_le : (lam j) ^ 2 ≤ ‖A‖ ^ 2 := by
      rw [← lam_zero_eq_opNorm hA]
      exact pow_le_pow_left₀ (hA.lam_pos j).le (hA.lam_antitone (Nat.zero_le j)) 2
    calc 2 * (lam j) ^ 2 * ((t : ℝ) - (t_δ : ℝ))
        ≤ 2 * ‖A‖ ^ 2 * (‖A‖ ^ 2)⁻¹ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlam_le zero_le_two) hdiff_le hdiff_nn
            (by positivity)
      _ = 2 := by field_simp [hA_pos.ne']
  have hbias_le : Real.exp (-2) * ‖showalterMean A x₀ y t_δ - x_dag‖ ^ 2 ≤
      ‖showalterMean A x₀ y t - x_dag‖ ^ 2 := by
    rw [showalterMean_exact_sub A x₀ x_dag hy (t_δ : ℝ),
      showalterMean_exact_sub A x₀ x_dag hy (t : ℝ),
      ← tsum_norm_exp_neg_smul_gramOp_sq hA (t_δ : ℝ) hx,
      ← tsum_norm_exp_neg_smul_gramOp_sq hA (t : ℝ) hx, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_)
      ((summable_norm_exp_neg_smul_gramOp_sq hA (t_δ : ℝ) hx).mul_left (Real.exp (-2)))
      (summable_norm_exp_neg_smul_gramOp_sq hA (t : ℝ) hx)
    have hexp : Real.exp (-2) * Real.exp (-2 * (lam j) ^ 2 * (t_δ : ℝ)) ≤
        Real.exp (-2 * (lam j) ^ 2 * (t : ℝ)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hlam_bound j])
    calc Real.exp (-2) * (Real.exp (-2 * (lam j) ^ 2 * (t_δ : ℝ)) * ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2)
        = (Real.exp (-2) * Real.exp (-2 * (lam j) ^ 2 * (t_δ : ℝ))) *
            ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 := by ring
      _ ≤ Real.exp (-2 * (lam j) ^ 2 * (t : ℝ)) * ⟪x₀ - x_dag, (u j : X)⟫_ℝ ^ 2 :=
          mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have hvar_le : Real.exp (-2) * ∫ ω, ‖(sarNoiseL2 hβ u lam q f t_δ) ω‖ ^ 2 ∂P ≤
      ∫ ω, ‖(sarNoiseL2 hβ u lam q f t) ω‖ ^ 2 ∂P := by
    rw [integral_norm_sarNoiseL2_sq hβ u hA.lam_pos hq htr hf t_δ,
      integral_norm_sarNoiseL2_sq hβ u hA.lam_pos hq htr hf t, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun j ↦ ?_)
      ((summable_modalSarVariance hA.lam_pos hq htr hf t_δ).mul_left (Real.exp (-2)))
      (summable_modalSarVariance hA.lam_pos hq htr hf t)
    rw [modalSarVariance_def, modalSarVariance_def, ← intervalIntegral.integral_const_mul]
    have hint_tδ := intervalIntegrable_modalSarVariance_integrand (lam_j := lam j) (hq j) hf t_δ
    have hint_t := intervalIntegrable_modalSarVariance_integrand (lam_j := lam j) (hq j) hf t
    have hsub_tδ : (∫ s in (0 : ℝ)..(t_δ : ℝ),
        Real.exp (-2) * (q j * Real.exp (-2 * (lam j) ^ 2 * ((t_δ : ℝ) - s)) * (f s) ^ 2)) ≤
        ∫ s in (0 : ℝ)..(t_δ : ℝ),
          q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2 := by
      refine intervalIntegral.integral_mono_on t_δ.coe_nonneg
        (hint_tδ.const_mul _)
        (hint_t.mono_set (Set.uIcc_subset_uIcc_left
          (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨t_δ.coe_nonneg, NNReal.coe_le_coe.mpr ht1⟩)))
        fun s _ ↦ ?_
      have hexp : Real.exp (-2) * Real.exp (-2 * (lam j) ^ 2 * ((t_δ : ℝ) - s)) ≤
          Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [hlam_bound j])
      calc Real.exp (-2) * (q j * Real.exp (-2 * (lam j) ^ 2 * ((t_δ : ℝ) - s)) * (f s) ^ 2)
          = q j * (Real.exp (-2) * Real.exp (-2 * (lam j) ^ 2 * ((t_δ : ℝ) - s))) *
              (f s) ^ 2 := by ring
        _ ≤ q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp (hq j)) (sq_nonneg _)
    have hmono : (∫ s in (0 : ℝ)..(t_δ : ℝ),
        q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2) ≤
        ∫ s in (0 : ℝ)..(t : ℝ),
          q j * Real.exp (-2 * (lam j) ^ 2 * ((t : ℝ) - s)) * (f s) ^ 2 := by
      refine intervalIntegral.integral_mono_interval le_rfl t_δ.coe_nonneg
        (NNReal.coe_le_coe.mpr ht1) ?_ hint_t
      filter_upwards with s
      exact mul_nonneg (mul_nonneg (hq j) (Real.exp_pos _).le) (sq_nonneg _)
    exact hsub_tδ.trans hmono
  exact add_le_add hbias_le hvar_le

/-- **Repaired Lemma 3 lower bound (Eq. (60), lines 681 & 721–750)** for ALL `δ > 0`:
under `x₀ - x† ∈ (ker A)ᗮ`, `A x† = y`, spectral-gap containment with `κ_A ≥ 1`, and noise-free
MSE antitonicity on `(0, ∞)`,
`min (Real.exp (-2)) ((1 - Real.exp (-1 / κ_A)) ^ 2) * δ ^ 2 * (t_δ : ℝ) ≤ bestWorstMSE ... δ`. -/
theorem bestWorst2_lower_bound {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {κ_A : ℝ} (hκ : 1 ≤ κ_A)
    (hgap : ∀ s ∈ Set.Ioc 0 (‖A‖ ^ 2), ∃ j : ℕ, s / κ_A ≤ (lam j) ^ 2 ∧ (lam j) ^ 2 ≤ s)
    (hanti : AntitoneOn (fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) (Set.Ioi (0 : ℝ≥0)))
    {δ : ℝ} (hδ : 0 < δ) {t_δ : ℝ≥0} (htδ : 0 < t_δ)
    (hmse : ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t_δ) ω - x_dag‖ ^ 2 ∂P =
      δ ^ 2 * (t_δ : ℝ)) :
    min (Real.exp (-2)) ((1 - Real.exp (-1 / κ_A)) ^ 2) * δ ^ 2 * (t_δ : ℝ) ≤
      bestWorstMSE A x₀ x_dag y hβ u lam q f δ := by
  by_cases hle : (t_δ : ℝ)⁻¹ ≤ ‖A‖ ^ 2
  · have h1 := bestWorst2_lower_bound_of_inv_le_opNorm_sq hA hq htr hy hβ hf hκ hgap hanti
      hδ htδ hle hmse
    have hmin : min (Real.exp (-2)) ((1 - Real.exp (-1 / κ_A)) ^ 2) ≤
        (1 - Real.exp (-1 / κ_A)) ^ 2 := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmin (sq_nonneg _))
      t_δ.coe_nonneg).trans h1
  · have hgt : ‖A‖ ^ 2 < (t_δ : ℝ)⁻¹ := lt_of_not_ge hle
    have htδ_pos : (0 : ℝ) < (t_δ : ℝ) := htδ
    have hA_pos : 0 < ‖A‖ := (lam_zero_eq_opNorm hA) ▸ hA.lam_pos 0
    have hmul : (t_δ : ℝ) * ‖A‖ ^ 2 < 1 := by
      have h1 : ‖A‖ ^ 2 < 1 / (t_δ : ℝ) := by simpa [one_div] using hgt
      linarith [(lt_div_iff₀ htδ_pos).mp h1]
    have ht_inv_lt : (t_δ : ℝ) < (‖A‖ ^ 2)⁻¹ := by
      rw [← one_div, lt_div_iff₀ (sq_pos_of_pos hA_pos)]
      exact hmul
    obtain ⟨y', hy'_mem, hy'_lb⟩ :=
      exists_mem_closedBall_mse_ge_add_mode hA hq htr x₀ x_dag hy hβ hf hδ.le 0
    have hExp2_lb : Real.exp (-2) * δ ^ 2 * (t_δ : ℝ) ≤
        bestWorstMSE A x₀ x_dag y hβ u lam q f δ := by
      refine le_bestWorstMSE_of_mem_forall x₀ x_dag hβ hA hq htr hf hy'_mem fun t ht ↦ ?_
      have h_mode_nn : 0 ≤ δ ^ 2 * (1 - Real.exp (-(lam 0) ^ 2 * (t : ℝ))) ^ 2 / (lam 0) ^ 2 := by
        positivity
      rcases le_or_gt t t_δ with htt | htt
      · have hexp_le1 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
        calc Real.exp (-2) * δ ^ 2 * (t_δ : ℝ)
            ≤ 1 * δ ^ 2 * (t_δ : ℝ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp_le1 (sq_nonneg _))
                t_δ.coe_nonneg
          _ = ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t_δ) ω - x_dag‖ ^ 2 ∂P := by
              rw [one_mul, hmse]
          _ ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P :=
              hanti ht htδ htt
          _ ≤ _ := by linarith [hy'_lb t]
      · by_cases ht2 : (t : ℝ) ≤ (‖A‖ ^ 2)⁻¹
        · have hmid := exp_neg_two_mul_mse_le_of_le_inv_opNorm_sq hA hq htr hx hy hβ hf htt.le ht2
          rw [hmse, ← mul_assoc] at hmid
          exact hmid.trans (by linarith [hy'_lb t])
        · have ht_ge : (‖A‖ ^ 2)⁻¹ ≤ (t : ℝ) := (lt_of_not_ge ht2).le
          have hlam0_sq : (lam 0) ^ 2 = ‖A‖ ^ 2 := by rw [lam_zero_eq_opNorm hA]
          have harg1 : 1 ≤ (lam 0) ^ 2 * (t : ℝ) := by
            rw [hlam0_sq]
            have h1 := mul_le_mul_of_nonneg_left ht_ge (sq_nonneg ‖A‖)
            rwa [mul_inv_cancel₀ (pow_ne_zero 2 hA_pos.ne')] at h1
          have hexp_t : Real.exp (-(lam 0) ^ 2 * (t : ℝ)) ≤ Real.exp (-1) :=
            Real.exp_le_exp.mpr (by linarith)
          have h1m_nn : 0 ≤ 1 - Real.exp (-1 : ℝ) :=
            sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by norm_num))
          have h1m_sq : (1 - Real.exp (-1 : ℝ)) ^ 2 ≤
              (1 - Real.exp (-(lam 0) ^ 2 * (t : ℝ))) ^ 2 :=
            pow_le_pow_left₀ h1m_nn (by linarith) 2
          have hexp2_le : Real.exp (-2 : ℝ) ≤ (1 - Real.exp (-1 : ℝ)) ^ 2 := by
            have h2lt : (2 : ℝ) < Real.exp 1 := by
              linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
            have hexp1_le : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
              rw [Real.exp_neg, one_div]
              exact inv_anti₀ two_pos h2lt.le
            have hsub : Real.exp (-1 : ℝ) ≤ 1 - Real.exp (-1 : ℝ) := by linarith
            have hsq := pow_le_pow_left₀ (Real.exp_pos (-1 : ℝ)).le hsub 2
            rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-1) = -2 by norm_num] at hsq
          have hmse_nn :
              0 ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P :=
            integral_nonneg fun _ ↦ sq_nonneg _
          calc Real.exp (-2) * δ ^ 2 * (t_δ : ℝ)
              ≤ (1 - Real.exp (-1)) ^ 2 * δ ^ 2 * (t_δ : ℝ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp2_le (sq_nonneg _))
                  t_δ.coe_nonneg
            _ ≤ (1 - Real.exp (-(lam 0) ^ 2 * (t : ℝ))) ^ 2 * δ ^ 2 * ((lam 0) ^ 2)⁻¹ :=
                mul_le_mul (mul_le_mul_of_nonneg_right h1m_sq (sq_nonneg _))
                  (by rw [hlam0_sq]; exact ht_inv_lt.le) t_δ.coe_nonneg (by positivity)
            _ = δ ^ 2 * (1 - Real.exp (-(lam 0) ^ 2 * (t : ℝ))) ^ 2 / (lam 0) ^ 2 := by
                rw [div_eq_mul_inv]; ring
            _ ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P +
                  δ ^ 2 * (1 - Real.exp (-(lam 0) ^ 2 * (t : ℝ))) ^ 2 / (lam 0) ^ 2 :=
                le_add_of_nonneg_left hmse_nn
            _ ≤ ∫ ω, ‖(sarMildSolutionL2 A x₀ y' hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P := hy'_lb t
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
      t_δ.coe_nonneg).trans hExp2_lb

end BestWorstTwoRepaired

end Papers.arxiv_2201_09411
