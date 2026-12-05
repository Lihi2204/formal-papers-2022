module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peiwen Qiu, Yining Li, Zhuqing Liu,
   Prashant Khanduri, Jia Liu, Ness B. Shroff, Elizabeth Serena Bentley, Kurt Turck, "DIAMOND:
   Taming Sample and Communication Complexities in Decentralized Bilevel Optimization",
   arXiv:2212.02376 (v1), https://arxiv.org/abs/2212.02376. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_02376.TrajectoryL2
public import Papers.arxiv_2212_02376.UpperLowerDescent

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Momentum Error Recursions and Gradient-Difference Estimates (`arXiv:2212.02376v1`)

Initial `t = 0` variance bounds for `e_0^f` and `e_0^g`, upper- and lower-level momentum
estimation error recursions (Lemmas 6 and 7), and the stochastic gradient-difference bound
`𝔼[‖p_{t+1} - p_t‖²]` (Lemma 8, fourth inequality) for `arXiv:2212.02376v1`, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.integral_norm_errF_zero_sq_le`,
  `Papers.arxiv_2212_02376.integral_norm_errG_zero_sq_le`: initial momentum variance bounds.
* `Papers.arxiv_2212_02376.lemma_error_f`, `Papers.arxiv_2212_02376.lemma_error_f_sum`:
  upper-level momentum error recursion (Lemma 6).
* `Papers.arxiv_2212_02376.lemma_error_g`, `Papers.arxiv_2212_02376.lemma_error_g_sum`:
  lower-level momentum error recursion (Lemma 7).
* `Papers.arxiv_2212_02376.lemma_iterates_p_diff`: stochastic bound on `𝔼[‖p_{t+1} - p_t‖²]`
  (Lemma 8, fourth inequality).

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec5_ConvergenceAnalysis.tex:225-234` (`\label{lemma:error_f}`, Step 3, Lemma 6):
  `lemma_error_f`, `lemma_error_f_sum`.
* `Sec5_ConvergenceAnalysis.tex:242-250` (`\label{lemma:error_g}`, Step 4, Lemma 7):
  `lemma_error_g`, `lemma_error_g_sum`.
* `Sec5_ConvergenceAnalysis.tex:258-277` (`\label{lemma:iterates}`, Step 5 fourth inequality):
  `lemma_iterates_p_diff`.

## Formalization Notes

* `Sec5_ConvergenceAnalysis.tex:246`: prints `2 r_{t+1}^2 \sigma_g^2`
  as a typographical misprint for `2 \gamma_{t+1}^2 \sigma_g^2`
  (`2 * sched.γ (t + 1) ^ 2 * pm.σ_g ^ 2`).
* `Sec5_ConvergenceAnalysis.tex:229-231,271-274`: use the squared mean-square smoothness
  constant `L_K² = pm.L_K_sq K`.
-/

public section

open Filter MeasureTheory Optimization.Bilevel Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2212_02376

/-! ### 1. One-Step Conditional Second-Moment Helpers -/

section ConditionalStepHelpers

variable {ι E F Ξ Ζ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]

private lemma neumann_momentum_step_le
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (i : ι) (x₁ x₀ : E) (y₁ y₀ : F) (p₀ : E) (v₀ : F) (η β : ℝ)
    (hy_step : y₁ = y₀ - β • v₀) :
    let ν := neumannSampleMeasure (π_f i) (π_g i) K
    let G₁ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁
    let G₀ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₀ y₀
    let μ₁ := surrogateHypergrad (P.f i) (P.g i) x₁ y₁ +
      biasVec P π_f π_g fStoch gStoch pm.L_g K i x₁ y₁
    let μ₀ := surrogateHypergrad (P.f i) (P.g i) x₀ y₀ +
      biasVec P π_f π_g fStoch gStoch pm.L_g K i x₀ y₀
    let eg₀ := v₀ - partialGradY (P.g i) x₀ y₀
    (∫ s, ‖G₁ s + (1 - η) • (p₀ - G₀ s) - μ₁‖ ^ 2 ∂ν) ≤
      (1 - η) ^ 2 * ‖p₀ - μ₀‖ ^ 2 +
      2 * η ^ 2 * pm.σ_f ^ 2 +
      4 * (1 - η) ^ 2 * pm.L_K_sq K * ‖x₁ - x₀‖ ^ 2 +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖eg₀‖ ^ 2 +
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2 := by
  have := horacle.prob_f i
  have := horacle.prob_g i
  have := isProbabilityMeasure_neumannSampleMeasure (π_f i) (π_g i) K
  let ν := neumannSampleMeasure (π_f i) (π_g i) K
  let G₁ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁
  let G₀ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₀ y₀
  let μ₁ := surrogateHypergrad (P.f i) (P.g i) x₁ y₁ +
    biasVec P π_f π_g fStoch gStoch pm.L_g K i x₁ y₁
  let μ₀ := surrogateHypergrad (P.f i) (P.g i) x₀ y₀ +
    biasVec P π_f π_g fStoch gStoch pm.L_g K i x₀ y₀
  let eg₀ := v₀ - partialGradY (P.g i) x₀ y₀
  change (∫ s, ‖G₁ s + (1 - η) • (p₀ - G₀ s) - μ₁‖ ^ 2 ∂ν) ≤
    (1 - η) ^ 2 * ‖p₀ - μ₀‖ ^ 2 +
    2 * η ^ 2 * pm.σ_f ^ 2 +
    4 * (1 - η) ^ 2 * pm.L_K_sq K * ‖x₁ - x₀‖ ^ 2 +
    8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖eg₀‖ ^ 2 +
    8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2
  have hG₁_ml : MemLp G₁ 2 ν := memLp_two_neumannEst_const horacle hsg i x₁ y₁
  have hG₀_ml : MemLp G₀ 2 ν := memLp_two_neumannEst_const horacle hsg i x₀ y₀
  have hG₁_int : Integrable G₁ ν := hG₁_ml.integrable one_le_two
  have hG₀_int : Integrable G₀ ν := hG₀_ml.integrable one_le_two
  have hμ₁_eq : (∫ s, G₁ s ∂ν) = μ₁ := by
    simp only [μ₁, biasVec_apply]
    abel
  have hμ₀_eq : (∫ s, G₀ s ∂ν) = μ₀ := by
    simp only [μ₀, biasVec_apply]
    abel
  let Δ : NeumannSample Ξ Ζ K → E := fun s ↦
    η • (G₁ s - μ₁) + (1 - η) • ((G₁ s - G₀ s) - (μ₁ - μ₀))
  have hΔ_ml : MemLp Δ 2 ν :=
    ((hG₁_ml.sub (memLp_const μ₁)).const_smul η).add
      (((hG₁_ml.sub hG₀_ml).sub (memLp_const (μ₁ - μ₀))).const_smul (1 - η))
  have hΔ_mean : ∫ s, Δ s ∂ν = 0 := by
    have h1 : Integrable (fun s ↦ G₁ s - μ₁) ν := hG₁_int.sub (integrable_const μ₁)
    have h12 : Integrable (fun s ↦ G₁ s - G₀ s) ν := hG₁_int.sub hG₀_int
    have h2 : Integrable (fun s ↦ (G₁ s - G₀ s) - (μ₁ - μ₀)) ν :=
      h12.sub (integrable_const (μ₁ - μ₀))
    have hi1 : ∫ s, (G₁ s - μ₁) ∂ν = 0 := by
      rw [integral_sub hG₁_int (integrable_const μ₁), hμ₁_eq, integral_const,
        probReal_univ, one_smul, sub_self]
    have hi2 : ∫ s, ((G₁ s - G₀ s) - (μ₁ - μ₀)) ∂ν = 0 := by
      rw [integral_sub h12 (integrable_const (μ₁ - μ₀)),
        integral_sub hG₁_int hG₀_int, hμ₁_eq, hμ₀_eq, integral_const,
        probReal_univ, one_smul, sub_self]
    have hs1 : Integrable (fun s ↦ η • (G₁ s - μ₁)) ν := h1.smul η
    have hs2 : Integrable (fun s ↦ (1 - η) • ((G₁ s - G₀ s) - (μ₁ - μ₀))) ν :=
      h2.smul (1 - η)
    dsimp only [Δ]
    rw [integral_add hs1 hs2, integral_smul, integral_smul,
      hi1, hi2, smul_zero, smul_zero, add_zero]
  have hsplit : ∀ s, G₁ s + (1 - η) • (p₀ - G₀ s) - μ₁ = (1 - η) • (p₀ - μ₀) + Δ s := fun s ↦ by
    dsimp only [Δ]
    module
  have hint_rew : (∫ s, ‖G₁ s + (1 - η) • (p₀ - G₀ s) - μ₁‖ ^ 2 ∂ν) =
      ∫ s, ‖(1 - η) • (p₀ - μ₀) + Δ s‖ ^ 2 ∂ν :=
    integral_congr_ae (Eventually.of_forall fun s ↦ congrArg (‖·‖ ^ 2) (hsplit s))
  rw [hint_rew]
  rw [integral_norm_add_sq_of_integral_eq_zero ((1 - η) • (p₀ - μ₀)) hΔ_ml hΔ_mean,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpt : ∀ s, ‖Δ s‖ ^ 2 ≤
      2 * η ^ 2 * ‖G₁ s - μ₁‖ ^ 2 +
      2 * (1 - η) ^ 2 * ‖(G₁ s - G₀ s) - ∫ s', (G₁ s' - G₀ s') ∂ν‖ ^ 2 := fun s ↦ by
    have hint_diff : ∫ s', (G₁ s' - G₀ s') ∂ν = μ₁ - μ₀ := by
      rw [integral_sub hG₁_int hG₀_int, hμ₁_eq, hμ₀_eq]
    rw [hint_diff]
    have h2 := norm_add_sq_le_two' (η • (G₁ s - μ₁))
      ((1 - η) • ((G₁ s - G₀ s) - (μ₁ - μ₀)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at h2
    linarith
  have hΔ_sq : Integrable (fun s ↦ ‖Δ s‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hΔ_ml.aestronglyMeasurable).mp hΔ_ml
  have h1_sq : Integrable (fun s ↦ ‖G₁ s - μ₁‖ ^ 2) ν := by
    simpa only [μ₁, sub_add_eq_sub_sub] using hsg.integrable_var_f i x₁ y₁
  have h2_sq : Integrable (fun s ↦ ‖(G₁ s - G₀ s) - ∫ s', (G₁ s' - G₀ s') ∂ν‖ ^ 2) ν := by
    have hml := (hG₁_ml.sub hG₀_ml).sub (memLp_const (∫ s', (G₁ s' - G₀ s') ∂ν))
    exact (memLp_two_iff_integrable_sq_norm hml.aestronglyMeasurable).mp hml
  have hΔ_le : (∫ s, ‖Δ s‖ ^ 2 ∂ν) ≤
      2 * η ^ 2 * (∫ s, ‖G₁ s - μ₁‖ ^ 2 ∂ν) +
      2 * (1 - η) ^ 2 * (∫ s, ‖(G₁ s - G₀ s) - ∫ s', (G₁ s' - G₀ s') ∂ν‖ ^ 2 ∂ν) := by
    have h1c : Integrable (fun s ↦ 2 * η ^ 2 * ‖G₁ s - μ₁‖ ^ 2) ν := h1_sq.const_mul _
    have h2c : Integrable
        (fun s ↦ 2 * (1 - η) ^ 2 * ‖(G₁ s - G₀ s) - ∫ s', (G₁ s' - G₀ s') ∂ν‖ ^ 2) ν :=
      h2_sq.const_mul _
    have hmono := integral_mono hΔ_sq (h1c.add h2c) hpt
    dsimp only [Pi.add_apply] at hmono
    rwa [integral_add h1c h2c, integral_const_mul, integral_const_mul] at hmono
  have hvar : (∫ s, ‖G₁ s - μ₁‖ ^ 2 ∂ν) ≤ pm.σ_f ^ 2 := by
    simpa only [μ₁, sub_add_eq_sub_sub] using hsg.var_f_le i x₁ y₁
  have hlip : (∫ s, ‖(G₁ s - G₀ s) - ∫ s', (G₁ s' - G₀ s') ∂ν‖ ^ 2 ∂ν) ≤
      pm.L_K_sq K * (‖x₁ - x₀‖ ^ 2 + ‖y₁ - y₀‖ ^ 2) :=
    (integral_norm_sub_integral_sq_le (hG₁_ml.sub hG₀_ml)).trans
      (lemma_lip_sg_sq hlo hμL horacle hsf i x₁ y₁ x₀ y₀)
  have hy_diff :
      ‖y₁ - y₀‖ ^ 2 ≤ 2 * β ^ 2 * ‖eg₀‖ ^ 2 + 2 * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2 := by
    have hvy : y₁ - y₀ = -(β • (partialGradY (P.g i) x₀ y₀ + eg₀)) := by
      rw [hy_step]; dsimp only [eg₀]; module
    rw [hvy, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum := norm_add_sq_le_two' (partialGradY (P.g i) x₀ y₀) eg₀
    nlinarith [sq_nonneg β]
  have hLK0 : 0 ≤ pm.L_K_sq K := by
    rw [BilevelParams.L_K_sq_def]; exact neumannLipSqConst_nonneg hlo.μ_g_pos hμL K
  have hΔ_bound : (∫ s, ‖Δ s‖ ^ 2 ∂ν) ≤
      2 * η ^ 2 * pm.σ_f ^ 2 +
      2 * (1 - η) ^ 2 * (pm.L_K_sq K *
        (‖x₁ - x₀‖ ^ 2 + 2 * β ^ 2 * ‖eg₀‖ ^ 2 +
          2 * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2)) := by
    have ht1 : 2 * η ^ 2 * (∫ s, ‖G₁ s - μ₁‖ ^ 2 ∂ν) ≤ 2 * η ^ 2 * pm.σ_f ^ 2 :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    have ht2 : 2 * (1 - η) ^ 2 * (∫ s, ‖(G₁ s - G₀ s) - ∫ s', (G₁ s' - G₀ s') ∂ν‖ ^ 2 ∂ν) ≤
        2 * (1 - η) ^ 2 * (pm.L_K_sq K *
          (‖x₁ - x₀‖ ^ 2 + 2 * β ^ 2 * ‖eg₀‖ ^ 2 +
            2 * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (hlip.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hLK0
    linarith
  have hcoeff0 : 0 ≤ (1 - η) ^ 2 * pm.L_K_sq K := mul_nonneg (sq_nonneg _) hLK0
  have hx_le : 2 * (1 - η) ^ 2 * pm.L_K_sq K * ‖x₁ - x₀‖ ^ 2 ≤
      4 * (1 - η) ^ 2 * pm.L_K_sq K * ‖x₁ - x₀‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x₁ - x₀‖]
  have heg_le : 4 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖eg₀‖ ^ 2 ≤
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖eg₀‖ ^ 2 := by
    have h0 : 0 ≤ (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖eg₀‖ ^ 2 := by positivity
    linarith
  have hgy_le : 4 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2 ≤
      8 * (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2 := by
    have h0 : 0 ≤ (1 - η) ^ 2 * pm.L_K_sq K * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2 := by
      positivity
    linarith
  linarith

private lemma gradY_momentum_step_le
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ}
    (_hlo : LowerLevelAssumption P.g pm)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (i : ι) (x₁ x₀ : E) (y₁ y₀ : F) (v₀ : F) (γ β : ℝ)
    (hy_step : y₁ = y₀ - β • v₀) :
    let ν := π_g i
    let H₁ := fun ζ ↦ partialGradY (gStoch i ζ) x₁ y₁
    let H₀ := fun ζ ↦ partialGradY (gStoch i ζ) x₀ y₀
    let ν₁ := partialGradY (P.g i) x₁ y₁
    let ν₀ := partialGradY (P.g i) x₀ y₀
    let eg₀ := v₀ - ν₀
    (∫ ζ, ‖H₁ ζ + (1 - γ) • (v₀ - H₀ ζ) - ν₁‖ ^ 2 ∂ν) ≤
      (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) * ‖eg₀‖ ^ 2 +
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * ‖x₁ - x₀‖ ^ 2 +
      2 * γ ^ 2 * pm.σ_g ^ 2 +
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖ν₀‖ ^ 2 := by
  have := horacle.prob_g i
  let ν := π_g i
  let H₁ : Ζ → F := fun ζ ↦ partialGradY (gStoch i ζ) x₁ y₁
  let H₀ : Ζ → F := fun ζ ↦ partialGradY (gStoch i ζ) x₀ y₀
  let ν₁ := partialGradY (P.g i) x₁ y₁
  let ν₀ := partialGradY (P.g i) x₀ y₀
  let eg₀ := v₀ - ν₀
  change (∫ ζ, ‖H₁ ζ + (1 - γ) • (v₀ - H₀ ζ) - ν₁‖ ^ 2 ∂ν) ≤
    (1 - γ) ^ 2 * (1 + 8 * pm.L_g ^ 2 * β ^ 2) * ‖eg₀‖ ^ 2 +
    4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * ‖x₁ - x₀‖ ^ 2 +
    2 * γ ^ 2 * pm.σ_g ^ 2 +
    8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖ν₀‖ ^ 2
  have hH₁_ml : MemLp H₁ 2 ν := memLp_two_gradY_const horacle hsg i x₁ y₁
  have hH₀_ml : MemLp H₀ 2 ν := memLp_two_gradY_const horacle hsg i x₀ y₀
  have hH₁_int : Integrable H₁ ν := hH₁_ml.integrable one_le_two
  have hH₀_int : Integrable H₀ ν := hH₀_ml.integrable one_le_two
  have hν₁_eq : (∫ ζ, H₁ ζ ∂ν) = ν₁ := horacle.integral_gradY_g i x₁ y₁
  have hν₀_eq : (∫ ζ, H₀ ζ ∂ν) = ν₀ := horacle.integral_gradY_g i x₀ y₀
  let Δ : Ζ → F := fun ζ ↦
    γ • (H₁ ζ - ν₁) + (1 - γ) • ((H₁ ζ - H₀ ζ) - (ν₁ - ν₀))
  have hΔ_ml : MemLp Δ 2 ν :=
    ((hH₁_ml.sub (memLp_const ν₁)).const_smul γ).add
      (((hH₁_ml.sub hH₀_ml).sub (memLp_const (ν₁ - ν₀))).const_smul (1 - γ))
  have hΔ_mean : ∫ ζ, Δ ζ ∂ν = 0 := by
    have h1 : Integrable (fun ζ ↦ H₁ ζ - ν₁) ν := hH₁_int.sub (integrable_const ν₁)
    have h12 : Integrable (fun ζ ↦ H₁ ζ - H₀ ζ) ν := hH₁_int.sub hH₀_int
    have h2 : Integrable (fun ζ ↦ (H₁ ζ - H₀ ζ) - (ν₁ - ν₀)) ν :=
      h12.sub (integrable_const (ν₁ - ν₀))
    have hi1 : ∫ ζ, (H₁ ζ - ν₁) ∂ν = 0 := by
      rw [integral_sub hH₁_int (integrable_const ν₁), hν₁_eq, integral_const,
        probReal_univ, one_smul, sub_self]
    have hi2 : ∫ ζ, ((H₁ ζ - H₀ ζ) - (ν₁ - ν₀)) ∂ν = 0 := by
      rw [integral_sub h12 (integrable_const (ν₁ - ν₀)),
        integral_sub hH₁_int hH₀_int, hν₁_eq, hν₀_eq, integral_const,
        probReal_univ, one_smul, sub_self]
    have hs1 : Integrable (fun ζ ↦ γ • (H₁ ζ - ν₁)) ν := h1.smul γ
    have hs2 : Integrable (fun ζ ↦ (1 - γ) • ((H₁ ζ - H₀ ζ) - (ν₁ - ν₀))) ν :=
      h2.smul (1 - γ)
    dsimp only [Δ]
    rw [integral_add hs1 hs2, integral_smul, integral_smul,
      hi1, hi2, smul_zero, smul_zero, add_zero]
  have hsplit : ∀ ζ, H₁ ζ + (1 - γ) • (v₀ - H₀ ζ) - ν₁ = (1 - γ) • eg₀ + Δ ζ := fun ζ ↦ by
    dsimp only [eg₀, Δ]
    module
  have hint_rew : (∫ ζ, ‖H₁ ζ + (1 - γ) • (v₀ - H₀ ζ) - ν₁‖ ^ 2 ∂ν) =
      ∫ ζ, ‖(1 - γ) • eg₀ + Δ ζ‖ ^ 2 ∂ν :=
    integral_congr_ae (Eventually.of_forall fun ζ ↦ congrArg (‖·‖ ^ 2) (hsplit ζ))
  rw [hint_rew]
  rw [integral_norm_add_sq_of_integral_eq_zero ((1 - γ) • eg₀) hΔ_ml hΔ_mean,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hpt : ∀ ζ, ‖Δ ζ‖ ^ 2 ≤
      2 * γ ^ 2 * ‖H₁ ζ - ν₁‖ ^ 2 +
      2 * (1 - γ) ^ 2 * ‖(H₁ ζ - H₀ ζ) - ∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν‖ ^ 2 := fun ζ ↦ by
    have hint_diff : ∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν = ν₁ - ν₀ := by
      rw [integral_sub hH₁_int hH₀_int, hν₁_eq, hν₀_eq]
    rw [hint_diff]
    have h2 := norm_add_sq_le_two' (γ • (H₁ ζ - ν₁)) ((1 - γ) • ((H₁ ζ - H₀ ζ) - (ν₁ - ν₀)))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
      sq_abs, sq_abs] at h2
    linarith
  have hΔ_sq : Integrable (fun ζ ↦ ‖Δ ζ‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hΔ_ml.aestronglyMeasurable).mp hΔ_ml
  have h1_sq : Integrable (fun ζ ↦ ‖H₁ ζ - ν₁‖ ^ 2) ν := hsg.integrable_var_g i x₁ y₁
  have h2_sq : Integrable (fun ζ ↦ ‖(H₁ ζ - H₀ ζ) - ∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν‖ ^ 2) ν := by
    have hml := (hH₁_ml.sub hH₀_ml).sub (memLp_const (∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν))
    exact (memLp_two_iff_integrable_sq_norm hml.aestronglyMeasurable).mp hml
  have hΔ_le : (∫ ζ, ‖Δ ζ‖ ^ 2 ∂ν) ≤
      2 * γ ^ 2 * (∫ ζ, ‖H₁ ζ - ν₁‖ ^ 2 ∂ν) +
      2 * (1 - γ) ^ 2 * (∫ ζ, ‖(H₁ ζ - H₀ ζ) - ∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν‖ ^ 2 ∂ν) := by
    have h1c : Integrable (fun ζ ↦ 2 * γ ^ 2 * ‖H₁ ζ - ν₁‖ ^ 2) ν := h1_sq.const_mul _
    have h2c : Integrable
        (fun ζ ↦ 2 * (1 - γ) ^ 2 * ‖(H₁ ζ - H₀ ζ) - ∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν‖ ^ 2) ν :=
      h2_sq.const_mul _
    have hmono := integral_mono hΔ_sq (h1c.add h2c) hpt
    dsimp only [Pi.add_apply] at hmono
    rwa [integral_add h1c h2c, integral_const_mul, integral_const_mul] at hmono
  have hvar : (∫ ζ, ‖H₁ ζ - ν₁‖ ^ 2 ∂ν) ≤ pm.σ_g ^ 2 := hsg.var_g_le i x₁ y₁
  have hlip_pt : ∀ ζ, ‖H₁ ζ - H₀ ζ‖ ^ 2 ≤ pm.L_g ^ 2 * (‖x₁ - x₀‖ ^ 2 + ‖y₁ - y₀‖ ^ 2) :=
    fun ζ ↦ by
      have hl := (hsf.sample_lower ζ).lip_gradY i x₁ y₁ x₀ y₀
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
      rwa [mul_pow, WithLp.prod_norm_sq_eq_of_L2] at hsq
  have hdiff_sq_int : Integrable (fun ζ ↦ ‖H₁ ζ - H₀ ζ‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (hH₁_ml.sub hH₀_ml).aestronglyMeasurable).mp
      (hH₁_ml.sub hH₀_ml)
  have hlip_int : (∫ ζ, ‖H₁ ζ - H₀ ζ‖ ^ 2 ∂ν) ≤
      pm.L_g ^ 2 * (‖x₁ - x₀‖ ^ 2 + ‖y₁ - y₀‖ ^ 2) := by
    have hmono := integral_mono hdiff_sq_int (integrable_const _) hlip_pt
    simpa [integral_const] using hmono
  have hlip : (∫ ζ, ‖(H₁ ζ - H₀ ζ) - ∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν‖ ^ 2 ∂ν) ≤
      pm.L_g ^ 2 * (‖x₁ - x₀‖ ^ 2 + ‖y₁ - y₀‖ ^ 2) :=
    (integral_norm_sub_integral_sq_le (hH₁_ml.sub hH₀_ml)).trans hlip_int
  have hy_diff : ‖y₁ - y₀‖ ^ 2 ≤ 2 * β ^ 2 * ‖eg₀‖ ^ 2 + 2 * β ^ 2 * ‖ν₀‖ ^ 2 := by
    have hvy : y₁ - y₀ = -(β • (ν₀ + eg₀)) := by
      rw [hy_step]; dsimp only [eg₀]; module
    rw [hvy, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum := norm_add_sq_le_two' ν₀ eg₀
    nlinarith [sq_nonneg β]
  have hLg0 : 0 ≤ pm.L_g ^ 2 := sq_nonneg _
  have hΔ_bound : (∫ ζ, ‖Δ ζ‖ ^ 2 ∂ν) ≤
      2 * γ ^ 2 * pm.σ_g ^ 2 +
      2 * (1 - γ) ^ 2 * (pm.L_g ^ 2 *
        (‖x₁ - x₀‖ ^ 2 + 2 * β ^ 2 * ‖eg₀‖ ^ 2 + 2 * β ^ 2 * ‖ν₀‖ ^ 2)) := by
    have ht1 : 2 * γ ^ 2 * (∫ ζ, ‖H₁ ζ - ν₁‖ ^ 2 ∂ν) ≤ 2 * γ ^ 2 * pm.σ_g ^ 2 :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    have ht2 : 2 * (1 - γ) ^ 2 * (∫ ζ, ‖(H₁ ζ - H₀ ζ) - ∫ ζ', (H₁ ζ' - H₀ ζ') ∂ν‖ ^ 2 ∂ν) ≤
        2 * (1 - γ) ^ 2 * (pm.L_g ^ 2 *
          (‖x₁ - x₀‖ ^ 2 + 2 * β ^ 2 * ‖eg₀‖ ^ 2 + 2 * β ^ 2 * ‖ν₀‖ ^ 2)) := by
      refine mul_le_mul_of_nonneg_left (hlip.trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_left (by linarith) hLg0
    linarith
  have hcoeff0 : 0 ≤ (1 - γ) ^ 2 * pm.L_g ^ 2 := mul_nonneg (sq_nonneg _) hLg0
  have hx_le : 2 * (1 - γ) ^ 2 * pm.L_g ^ 2 * ‖x₁ - x₀‖ ^ 2 ≤
      4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * ‖x₁ - x₀‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x₁ - x₀‖]
  have heg_le : 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖eg₀‖ ^ 2 ≤
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖eg₀‖ ^ 2 := by
    have h0 : 0 ≤ (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖eg₀‖ ^ 2 := by positivity
    linarith
  have hgy_le : 4 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖ν₀‖ ^ 2 ≤
      8 * (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖ν₀‖ ^ 2 := by
    have h0 : 0 ≤ (1 - γ) ^ 2 * pm.L_g ^ 2 * β ^ 2 * ‖ν₀‖ ^ 2 := by positivity
    linarith
  linarith

private lemma neumann_p_diff_step_le
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (i : ι) (x₁ x₀ : E) (y₁ y₀ : F) (p₀ : E) (v₀ : F) (η β : ℝ)
    (hy_step : y₁ = y₀ - β • v₀) :
    let ν := neumannSampleMeasure (π_f i) (π_g i) K
    let G₁ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁
    let G₀ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₀ y₀
    let μ₀ := surrogateHypergrad (P.f i) (P.g i) x₀ y₀ +
      biasVec P π_f π_g fStoch gStoch pm.L_g K i x₀ y₀
    let ef₀ := p₀ - μ₀
    let eg₀ := v₀ - partialGradY (P.g i) x₀ y₀
    (∫ s, ‖(G₁ s + (1 - η) • (p₀ - G₀ s)) - p₀‖ ^ 2 ∂ν) ≤
      3 * η ^ 2 * ‖ef₀‖ ^ 2 +
      3 * η ^ 2 * pm.σ_f ^ 2 +
      3 * pm.L_K_sq K * ‖x₁ - x₀‖ ^ 2 +
      6 * pm.L_K_sq K * β ^ 2 * ‖eg₀‖ ^ 2 +
      6 * pm.L_K_sq K * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2 := by
  have := horacle.prob_f i
  have := horacle.prob_g i
  have := isProbabilityMeasure_neumannSampleMeasure (π_f i) (π_g i) K
  let ν := neumannSampleMeasure (π_f i) (π_g i) K
  let G₁ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁
  let G₀ := neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₀ y₀
  let μ₀ := surrogateHypergrad (P.f i) (P.g i) x₀ y₀ +
    biasVec P π_f π_g fStoch gStoch pm.L_g K i x₀ y₀
  let ef₀ := p₀ - μ₀
  let eg₀ := v₀ - partialGradY (P.g i) x₀ y₀
  have hG₁_ml : MemLp G₁ 2 ν := memLp_two_neumannEst_const horacle hsg i x₁ y₁
  have hG₀_ml : MemLp G₀ 2 ν := memLp_two_neumannEst_const horacle hsg i x₀ y₀
  have hpt : ∀ s, ‖(G₁ s + (1 - η) • (p₀ - G₀ s)) - p₀‖ ^ 2 ≤
      3 * ‖G₁ s - G₀ s‖ ^ 2 + 3 * η ^ 2 * ‖G₀ s - μ₀‖ ^ 2 + 3 * η ^ 2 * ‖ef₀‖ ^ 2 := fun s ↦ by
    have heq : (G₁ s + (1 - η) • (p₀ - G₀ s)) - p₀ =
        (G₁ s - G₀ s) + η • (G₀ s - μ₀) + (-(η • ef₀)) := by
      dsimp only [ef₀]
      module
    rw [heq]
    have h3 := norm_add3_sq_le_three' (G₁ s - G₀ s) (η • (G₀ s - μ₀)) (-(η • ef₀))
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs] at h3
    linarith
  have hL_ml := (hG₁_ml.add ((memLp_const p₀).sub hG₀_ml |>.const_smul (1 - η))).sub
    (memLp_const p₀)
  have hL_sq : Integrable (fun s ↦ ‖(G₁ s + (1 - η) • (p₀ - G₀ s)) - p₀‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hL_ml.aestronglyMeasurable).mp hL_ml
  have h1_sq : Integrable (fun s ↦ ‖G₁ s - G₀ s‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm (hG₁_ml.sub hG₀_ml).aestronglyMeasurable).mp
      (hG₁_ml.sub hG₀_ml)
  have h2_sq : Integrable (fun s ↦ ‖G₀ s - μ₀‖ ^ 2) ν := by
    simpa only [μ₀, sub_add_eq_sub_sub] using hsg.integrable_var_f i x₀ y₀
  have h1c : Integrable (fun s ↦ 3 * ‖G₁ s - G₀ s‖ ^ 2) ν := h1_sq.const_mul 3
  have h2c : Integrable (fun s ↦ 3 * η ^ 2 * ‖G₀ s - μ₀‖ ^ 2) ν :=
    h2_sq.const_mul (3 * η ^ 2)
  have h12c : Integrable (fun s ↦ 3 * ‖G₁ s - G₀ s‖ ^ 2 + 3 * η ^ 2 * ‖G₀ s - μ₀‖ ^ 2) ν :=
    h1c.add h2c
  have h3c : Integrable (fun _ : NeumannSample Ξ Ζ K ↦ 3 * η ^ 2 * ‖ef₀‖ ^ 2) ν :=
    integrable_const _
  have hint := integral_mono hL_sq (h12c.add h3c) hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_add h12c h3c, integral_add h1c h2c,
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at hint
  have hlip := lemma_lip_sg_sq (K := K) hlo hμL horacle hsf i x₁ y₁ x₀ y₀
  have hvar : (∫ s, ‖G₀ s - μ₀‖ ^ 2 ∂ν) ≤ pm.σ_f ^ 2 := by
    simpa only [μ₀, sub_add_eq_sub_sub] using hsg.var_f_le i x₀ y₀
  have hy_diff : ‖y₁ - y₀‖ ^ 2 ≤
      2 * β ^ 2 * ‖eg₀‖ ^ 2 + 2 * β ^ 2 * ‖partialGradY (P.g i) x₀ y₀‖ ^ 2 := by
    have hvy : y₁ - y₀ = -(β • (partialGradY (P.g i) x₀ y₀ + eg₀)) := by
      rw [hy_step]; dsimp only [eg₀]; module
    rw [hvy, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum := norm_add_sq_le_two' (partialGradY (P.g i) x₀ y₀) eg₀
    nlinarith [sq_nonneg β]
  have hLK0 : 0 ≤ pm.L_K_sq K := by
    rw [BilevelParams.L_K_sq_def]; exact neumannLipSqConst_nonneg hlo.μ_g_pos hμL K
  nlinarith

end ConditionalStepHelpers

private lemma integrable_finset_sum_fun {α ι G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] {s : Finset ι} {f : ι → α → G}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun' {α ι G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {s : Finset ι} {f : ι → α → G}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hi1 : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have his : Integrable (fun x ↦ ∑ j ∈ s, f j x) μ :=
      integrable_finset_sum_fun fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add hi1 his, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_le_of_diamond_step_le {ι E F Ξ Ζ : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {T K t : ℕ} [NeZero K] (ht : t < T)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    {F G : AlgSample T ι Ξ Ζ K → ℝ}
    (hF : Integrable F (algMeasure T π_f π_g K))
    (hG : Integrable G (algMeasure T π_f π_g K))
    (hG_indep : ∀ s s₀ rest,
      G ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) = G ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest)))
    (hstep : ∀ s₀ rest,
      (∫ s, F ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) ∂stepMeasure π_f π_g K) ≤
        G ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest))) :
    (∫ ω, F ω ∂algMeasure T π_f π_g K) ≤ ∫ ω, G ω ∂algMeasure T π_f π_g K := by
  obtain ⟨s₀⟩ := nonempty_stepSample K horacle
  exact integral_le_of_algSplit_step_le ht horacle s₀ hF hG
    (fun s rest ↦ hG_indep s s₀ rest) (fun rest ↦ hstep s₀ rest)

private lemma diamondIter_algSplit_eq_of_le {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (net : ConsensusNetwork ι) (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T t : ℕ} (ht : t < T) (s s₀ : StepSample ι Ξ Ζ K) (rest : Fin T → StepSample ι Ξ Ζ K) :
    diamondIter net fStoch gStoch L_g K sched init ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) t =
      diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest)) t :=
  diamondIter_eq_of_le net fStoch gStoch L_g K sched init
    ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest))
    (Nat.le_of_lt ht) (fun _ hj ↦ algSplit_symm_eq_on_le ht s s₀ rest hj)

private lemma diamondIter_algSplit_succ_triple {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace Ξ] [MeasurableSpace Ζ]
    (net : ConsensusNetwork ι) (fStoch : ι → Ξ → E → F → ℝ) (gStoch : ι → Ζ → E → F → ℝ)
    (L_g : ℝ) (K : ℕ) (sched : DiamondSchedule) (init : DiamondInit ι E F)
    {T t : ℕ} (ht : t < T) (s s₀ : StepSample ι Ξ Ζ K) (rest : Fin T → StepSample ι Ξ Ζ K) :
    diamondIter net fStoch gStoch L_g K sched init ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) t =
      diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest)) t ∧
    (diamondIter net fStoch gStoch L_g K sched init
      ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) (t + 1)).x =
      (diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest)) (t + 1)).x ∧
    (diamondIter net fStoch gStoch L_g K sched init
      ((algSplit T ι Ξ Ζ K ht).symm (s, rest)) (t + 1)).y =
      (diamondIter net fStoch gStoch L_g K sched init
        ((algSplit T ι Ξ Ζ K ht).symm (s₀, rest)) (t + 1)).y :=
  ⟨diamondIter_algSplit_eq_of_le net fStoch gStoch L_g K sched init ht s s₀ rest,
   diamondIter_x_succ_algSplit_symm net fStoch gStoch L_g K sched init ht s s₀ rest,
   diamondIter_y_succ_algSplit_symm net fStoch gStoch L_g K sched init ht s s₀ rest⟩

/-! ### 2. Initial Variance Bounds and Momentum Error Recursions (Lemmas 6, 7, 8 pt 4) -/

section MomentumTracking

variable {ι E F Ξ Ζ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  [MeasurableSpace Ξ] [MeasurableSpace Ζ]
  {P : DecentralizedBilevelProblem ι E F}
  (net : ConsensusNetwork ι)
  {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
  {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
  {pm : BilevelParams} {K : ℕ} [NeZero K] (sched : DiamondSchedule) (init : DiamondInit ι E F)

/-- Initial upper-level momentum variance bound `𝔼[‖e_0^f‖²] ≤ m σ_f²` when `η_0 = 1`. -/
theorem integral_norm_errF_zero_sq_le
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hη0 : sched.η 0 = 1) (T : ℕ) :
    (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω 0)‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤ (Fintype.card ι : ℝ) * pm.σ_f ^ 2 := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hnorm : (fun ω : AlgSample T ι Ξ Ζ K ↦ ‖errF P π_f π_g fStoch gStoch pm.L_g K
      (diamondIter net fStoch gStoch pm.L_g K sched init ω 0)‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2 :=
    funext fun ω ↦ by rw [PiLp.norm_sq_eq_of_L2]
  have hint_i : ∀ i : ι, Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2)
      (algMeasure T π_f π_g K) := fun i ↦ by
    have hmp := measurePreserving_sampleAt_fst (T := T) K (Nat.zero_le T) horacle i
    have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
        ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2) =
        (fun s ↦ ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
            (init.x0 i) (init.y0 i) s -
          surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i) -
          biasVec P π_f π_g fStoch gStoch pm.L_g K i (init.x0 i) (init.y0 i)‖ ^ 2) ∘
          fun ω ↦ (sampleAt ω 0 i).1 := by
      funext ω
      simp [errF_apply, diamondIter_p_zero_apply, diamondIter_x_zero, diamondIter_y_zero, hη0]
    rw [heq]
    exact hmp.integrable_comp_of_integrable (hsg.integrable_var_f i (init.x0 i) (init.y0 i))
  have hle_i : ∀ i : ι, (∫ ω : AlgSample T ι Ξ Ζ K,
      ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤ pm.σ_f ^ 2 := fun i ↦ by
    have hmp := measurePreserving_sampleAt_fst (T := T) K (Nat.zero_le T) horacle i
    have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
        ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2) =
        fun ω ↦ ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K
            (init.x0 i) (init.y0 i) (sampleAt ω 0 i).1 -
          surrogateHypergrad (P.f i) (P.g i) (init.x0 i) (init.y0 i) -
          biasVec P π_f π_g fStoch gStoch pm.L_g K i (init.x0 i) (init.y0 i)‖ ^ 2 := by
      funext ω
      simp [errF_apply, diamondIter_p_zero_apply, diamondIter_x_zero, diamondIter_y_zero, hη0]
    rw [heq, integral_comp_of_measurePreserving hmp
      (hsg.integrable_var_f i (init.x0 i) (init.y0 i)).aestronglyMeasurable]
    exact hsg.var_f_le i (init.x0 i) (init.y0 i)
  rw [hnorm, integral_finset_sum_fun' fun i _ ↦ hint_i i]
  calc ∑ i : ι, (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2
        ∂algMeasure T π_f π_g K)
      ≤ ∑ _i : ι, pm.σ_f ^ 2 := Finset.sum_le_sum fun i _ ↦ hle_i i
    _ = (Fintype.card ι : ℝ) * pm.σ_f ^ 2 := by simp [nsmul_eq_mul]

/-- Initial lower-level momentum variance bound `𝔼[‖e_0^g‖²] ≤ m σ_g²` when `γ_0 = 1`. -/
theorem integral_norm_errG_zero_sq_le
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hγ0 : sched.γ 0 = 1) (T : ℕ) :
    (∫ ω, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω 0)‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤ (Fintype.card ι : ℝ) * pm.σ_g ^ 2 := by
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hnorm : (fun ω : AlgSample T ι Ξ Ζ K ↦ ‖errG P
      (diamondIter net fStoch gStoch pm.L_g K sched init ω 0)‖ ^ 2) =
      fun ω ↦ ∑ i : ι, ‖errG P
        (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2 :=
    funext fun ω ↦ by rw [PiLp.norm_sq_eq_of_L2]
  have hint_i : ∀ i : ι, Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2)
      (algMeasure T π_f π_g K) := fun i ↦ by
    have hmp := measurePreserving_sampleAt_snd (T := T) K (Nat.zero_le T) horacle i
    have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2) =
        (fun ζ ↦ ‖partialGradY (gStoch i ζ) (init.x0 i) (init.y0 i) -
          partialGradY (P.g i) (init.x0 i) (init.y0 i)‖ ^ 2) ∘
          fun ω ↦ (sampleAt ω 0 i).2 := by
      funext ω
      simp [errG_apply, diamondIter_v_zero_apply, diamondIter_x_zero, diamondIter_y_zero, hγ0]
    rw [heq]
    exact hmp.integrable_comp_of_integrable (hsg.integrable_var_g i (init.x0 i) (init.y0 i))
  have hle_i : ∀ i : ι, (∫ ω : AlgSample T ι Ξ Ζ K,
      ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤ pm.σ_g ^ 2 := fun i ↦ by
    have hmp := measurePreserving_sampleAt_snd (T := T) K (Nat.zero_le T) horacle i
    have heq : (fun ω : AlgSample T ι Ξ Ζ K ↦
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2) =
        fun ω ↦ ‖partialGradY (gStoch i (sampleAt ω 0 i).2) (init.x0 i) (init.y0 i) -
          partialGradY (P.g i) (init.x0 i) (init.y0 i)‖ ^ 2 := by
      funext ω
      simp [errG_apply, diamondIter_v_zero_apply, diamondIter_x_zero, diamondIter_y_zero, hγ0]
    rw [heq, integral_comp_of_measurePreserving hmp
      (hsg.integrable_var_g i (init.x0 i) (init.y0 i)).aestronglyMeasurable]
    exact hsg.var_g_le i (init.x0 i) (init.y0 i)
  rw [hnorm, integral_finset_sum_fun' fun i _ ↦ hint_i i]
  calc ∑ i : ι, (∫ ω, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω 0) i‖ ^ 2
        ∂algMeasure T π_f π_g K)
      ≤ ∑ _i : ι, pm.σ_g ^ 2 := Finset.sum_le_sum fun i _ ↦ hle_i i
    _ = (Fintype.card ι : ℝ) * pm.σ_g ^ 2 := by simp [nsmul_eq_mul]

/-- Per-agent upper-level momentum estimation error recursion (Lemma 6). -/
theorem lemma_error_f
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hup : UpperLevelAssumption P.f pm)
    {T t : ℕ} (ht : t < T) (i : ι) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K (stNext ω) i‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤
      ∫ ω, ((1 - sched.η (t + 1)) ^ 2 *
          ‖errF P π_f π_g fStoch gStoch pm.L_g K (st ω) i‖ ^ 2 +
        2 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
        4 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * ‖(stNext ω).x i - (st ω).x i‖ ^ 2 +
        8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 * ‖errG P (st ω) i‖ ^ 2 +
        8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
          ‖partialGradY (P.g i) ((st ω).x i) ((st ω).y i)‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hF := integrable_norm_errF_apply_sq net sched init hup hlo hμL horacle hsf hsg ht i
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - sched.η (t + 1)) ^ 2 *
        ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      2 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
      4 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
        ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) := by
    have ht_le : t ≤ T := Nat.le_of_lt ht
    exact ((((integrable_norm_errF_apply_sq net sched init hup hlo hμL horacle hsf hsg
      ht_le i).const_mul _).add (integrable_const _)).add
      ((integrable_norm_x_apply_sub_sq net sched init hlo hμL horacle hsf hsg
        ht i).const_mul _)).add
      ((integrable_norm_errG_apply_sq net sched init hlo hμL horacle hsf hsg
        ht_le i).const_mul _) |>.add
      ((integrable_norm_partialGradY_sq net sched init hlo hμL horacle hsf hsg
        ht_le i).const_mul _)
  refine integral_le_of_diamond_step_le ht horacle hF hG (fun s s₀ rest ↦ ?_) fun s₀ rest ↦ ?_
  · obtain ⟨hst, hx, _⟩ := diamondIter_algSplit_succ_triple
      net fStoch gStoch pm.L_g K sched init ht s s₀ rest
    rw [hst, hx]
  · let e := algSplit T ι Ξ Ζ K ht
    let ω₀ := e.symm (s₀, rest)
    let st₀ := diamondIter net fStoch gStoch pm.L_g K sched init ω₀ t
    let x₁ := (diamondIter net fStoch gStoch pm.L_g K sched init ω₀ (t + 1)).x i
    let y₁ := (diamondIter net fStoch gStoch pm.L_g K sched init ω₀ (t + 1)).y i
    have hy_step : y₁ = st₀.y i - sched.β t • st₀.v i := by
      dsimp only [y₁, st₀]
      rw [diamondIter_y_succ, PiLp.sub_apply, PiLp.smul_apply]
    have hstep_eq : (fun s : StepSample ι Ξ Ζ K ↦
        ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (s, rest)) (t + 1)) i‖ ^ 2) =
        (fun s' ↦ ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s' +
            (1 - sched.η (t + 1)) • (st₀.p i -
              neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (st₀.x i) (st₀.y i) s') -
            (surrogateHypergrad (P.f i) (P.g i) x₁ y₁ +
              biasVec P π_f π_g fStoch gStoch pm.L_g K i x₁ y₁)‖ ^ 2) ∘
          fun s : StepSample ι Ξ Ζ K ↦ (s i).1 := by
      funext s
      obtain ⟨hst, hx, hy⟩ := diamondIter_algSplit_succ_triple
        net fStoch gStoch pm.L_g K sched init ht s s₀ rest
      dsimp only [Function.comp_apply, x₁, y₁, st₀, ω₀, e]
      rw [errF_apply, diamondIter_p_succ_apply, sampleAt_algSplit_symm_succ, hx, hy, hst,
        sub_add_eq_sub_sub]
    have hmp := measurePreserving_step_fst K horacle i
    have := horacle.prob_f i; have := horacle.prob_g i
    have := isProbabilityMeasure_neumannSampleMeasure (π_f i) (π_g i) K
    have hasm : AEStronglyMeasurable (fun s' ↦
        ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s' +
          (1 - sched.η (t + 1)) • (st₀.p i -
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (st₀.x i) (st₀.y i) s') -
          (surrogateHypergrad (P.f i) (P.g i) x₁ y₁ +
            biasVec P π_f π_g fStoch gStoch pm.L_g K i x₁ y₁)‖ ^ 2)
        (neumannSampleMeasure (π_f i) (π_g i) K) := by
      have h1 := memLp_two_neumannEst_const horacle hsg i x₁ y₁
      have h2 := memLp_two_neumannEst_const horacle hsg i (st₀.x i) (st₀.y i)
      have hcomb := (h1.add ((memLp_const (st₀.p i) |>.sub h2).const_smul
        (1 - sched.η (t + 1)))).sub
        (memLp_const (surrogateHypergrad (P.f i) (P.g i) x₁ y₁ +
          biasVec P π_f π_g fStoch gStoch pm.L_g K i x₁ y₁))
      exact hcomb.aestronglyMeasurable.norm.pow 2
    rw [show (∫ s : StepSample ι Ξ Ζ K, ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (s, rest)) (t + 1)) i‖ ^ 2
          ∂stepMeasure π_f π_g K) =
        ∫ s', ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s' +
          (1 - sched.η (t + 1)) • (st₀.p i -
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (st₀.x i) (st₀.y i) s') -
          (surrogateHypergrad (P.f i) (P.g i) x₁ y₁ +
            biasVec P π_f π_g fStoch gStoch pm.L_g K i x₁ y₁)‖ ^ 2
          ∂neumannSampleMeasure (π_f i) (π_g i) K from by
      rw [hstep_eq]
      exact integral_comp_of_measurePreserving hmp hasm]
    simpa only [errF_apply, errG_apply, sub_add_eq_sub_sub] using
      neumann_momentum_step_le hlo hμL horacle hsf hsg i x₁ (st₀.x i) y₁ (st₀.y i)
        (st₀.p i) (st₀.v i) (sched.η (t + 1)) (sched.β t) hy_step

/-- Agent-summed upper-level momentum estimation error recursion (Lemma 6 summed over `i : ι`). -/
theorem lemma_error_f_sum
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hup : UpperLevelAssumption P.f pm)
    {T t : ℕ} (ht : t < T) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖errF P π_f π_g fStoch gStoch pm.L_g K (stNext ω)‖ ^ 2
        ∂algMeasure T π_f π_g K) ≤
      ∫ ω, ((1 - sched.η (t + 1)) ^ 2 *
          ‖errF P π_f π_g fStoch gStoch pm.L_g K (st ω)‖ ^ 2 +
        2 * (Fintype.card ι : ℝ) * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
        4 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * ‖(stNext ω).x - (st ω).x‖ ^ 2 +
        8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 * ‖errG P (st ω)‖ ^ 2 +
        8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) ((st ω).x i) ((st ω).y i)‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hint_lhs : ∀ i : ι, Integrable (fun ω ↦
      ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) i‖ ^ 2)
      (algMeasure T π_f π_g K) := fun i ↦
    integrable_norm_errF_apply_sq net sched init hup hlo hμL horacle hsf hsg ht i
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    lemma_error_f net sched init hlo hμL horacle hsf hsg hup ht i
  dsimp only at hsum_i
  have hint_rhs_i : ∀ i : ι, Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - sched.η (t + 1)) ^ 2 *
        ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      2 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
      4 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
        ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) := fun i ↦
    ((((integrable_norm_errF_apply_sq net sched init hup hlo hμL horacle hsf hsg
      ht_le i).const_mul _).add (integrable_const _)).add
      ((integrable_norm_x_apply_sub_sq net sched init hlo hμL horacle hsf hsg
        ht i).const_mul _)).add
      ((integrable_norm_errG_apply_sq net sched init hlo hμL horacle hsf hsg
        ht_le i).const_mul _) |>.add
      ((integrable_norm_partialGradY_sq net sched init hlo hμL horacle hsf hsg
        ht_le i).const_mul _)
  rw [← integral_finset_sum_fun' (fun i _ ↦ hint_lhs i),
    ← integral_finset_sum_fun' (fun i _ ↦ hint_rhs_i i)] at hsum_i
  have heq_lhs : (fun ω : AlgSample T ι Ξ Ζ K ↦
      ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) i‖ ^ 2) =
      fun ω ↦ ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 :=
    funext fun ω ↦ by rw [PiLp.norm_sq_eq_of_L2]
  have heq_rhs : (fun ω : AlgSample T ι Ξ Ζ K ↦ ∑ i : ι, (
      (1 - sched.η (t + 1)) ^ 2 *
        ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      2 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
      4 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
        ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)) =
      fun ω ↦
        (1 - sched.η (t + 1)) ^ 2 *
          ‖errF P π_f π_g fStoch gStoch pm.L_g K
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        2 * (Fintype.card ι : ℝ) * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
        4 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x -
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 +
        8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        8 * (1 - sched.η (t + 1)) ^ 2 * pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i)
            ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
            ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 := by
    funext ω
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    ring
  simpa only [heq_lhs, heq_rhs] using hsum_i

/-- Per-agent lower-level momentum estimation error recursion (Lemma 7,
with the misprinted `r_{t+1}` corrected to `γ_{t+1}`). -/
theorem lemma_error_g
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t < T) (i : ι) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖errG P (stNext ω) i‖ ^ 2 ∂algMeasure T π_f π_g K) ≤
      ∫ ω, ((1 - sched.γ (t + 1)) ^ 2 * (1 + 8 * pm.L_g ^ 2 * sched.β t ^ 2) *
          ‖errG P (st ω) i‖ ^ 2 +
        4 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * ‖(stNext ω).x i - (st ω).x i‖ ^ 2 +
        2 * sched.γ (t + 1) ^ 2 * pm.σ_g ^ 2 +
        8 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * sched.β t ^ 2 *
          ‖partialGradY (P.g i) ((st ω).x i) ((st ω).y i)‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have hF := integrable_norm_errG_apply_sq net sched init hlo hμL horacle hsf hsg ht i
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - sched.γ (t + 1)) ^ 2 * (1 + 8 * pm.L_g ^ 2 * sched.β t ^ 2) *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      4 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      2 * sched.γ (t + 1) ^ 2 * pm.σ_g ^ 2 +
      8 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * sched.β t ^ 2 *
        ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) := by
    have ht_le : t ≤ T := Nat.le_of_lt ht
    exact (((integrable_norm_errG_apply_sq net sched init hlo hμL horacle hsf hsg
      ht_le i).const_mul _).add
      ((integrable_norm_x_apply_sub_sq net sched init hlo hμL horacle hsf hsg
        ht i).const_mul _)).add (integrable_const _) |>.add
      ((integrable_norm_partialGradY_sq net sched init hlo hμL horacle hsf hsg
        ht_le i).const_mul _)
  refine integral_le_of_diamond_step_le ht horacle hF hG (fun s s₀ rest ↦ ?_) fun s₀ rest ↦ ?_
  · obtain ⟨hst, hx, _⟩ := diamondIter_algSplit_succ_triple
      net fStoch gStoch pm.L_g K sched init ht s s₀ rest
    rw [hst, hx]
  · let e := algSplit T ι Ξ Ζ K ht
    let ω₀ := e.symm (s₀, rest)
    let st₀ := diamondIter net fStoch gStoch pm.L_g K sched init ω₀ t
    let x₁ := (diamondIter net fStoch gStoch pm.L_g K sched init ω₀ (t + 1)).x i
    let y₁ := (diamondIter net fStoch gStoch pm.L_g K sched init ω₀ (t + 1)).y i
    have hy_step : y₁ = st₀.y i - sched.β t • st₀.v i := by
      dsimp only [y₁, st₀]
      rw [diamondIter_y_succ, PiLp.sub_apply, PiLp.smul_apply]
    have hstep_eq : (fun s : StepSample ι Ξ Ζ K ↦
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (s, rest)) (t + 1))
          i‖ ^ 2) =
        (fun ζ ↦ ‖partialGradY (gStoch i ζ) x₁ y₁ +
            (1 - sched.γ (t + 1)) • (st₀.v i - partialGradY (gStoch i ζ) (st₀.x i) (st₀.y i)) -
            partialGradY (P.g i) x₁ y₁‖ ^ 2) ∘
          fun s : StepSample ι Ξ Ζ K ↦ (s i).2 := by
      funext s
      obtain ⟨hst, hx, hy⟩ := diamondIter_algSplit_succ_triple
        net fStoch gStoch pm.L_g K sched init ht s s₀ rest
      dsimp only [Function.comp_apply, x₁, y₁, st₀, ω₀, e]
      rw [errG_apply, diamondIter_v_succ_apply, sampleAt_algSplit_symm_succ, hx, hy, hst]
    have hmp := measurePreserving_step_snd K horacle i
    have := horacle.prob_g i
    have hasm : AEStronglyMeasurable (fun ζ ↦
        ‖partialGradY (gStoch i ζ) x₁ y₁ +
          (1 - sched.γ (t + 1)) • (st₀.v i - partialGradY (gStoch i ζ) (st₀.x i) (st₀.y i)) -
          partialGradY (P.g i) x₁ y₁‖ ^ 2) (π_g i) := by
      have h1 := memLp_two_gradY_const horacle hsg i x₁ y₁
      have h2 := memLp_two_gradY_const horacle hsg i (st₀.x i) (st₀.y i)
      have hcomb := (h1.add ((memLp_const (st₀.v i) |>.sub h2).const_smul
        (1 - sched.γ (t + 1)))).sub (memLp_const (partialGradY (P.g i) x₁ y₁))
      exact hcomb.aestronglyMeasurable.norm.pow 2
    rw [show (∫ s : StepSample ι Ξ Ζ K, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init
          (e.symm (s, rest)) (t + 1)) i‖ ^ 2 ∂stepMeasure π_f π_g K) =
        ∫ ζ, ‖partialGradY (gStoch i ζ) x₁ y₁ +
          (1 - sched.γ (t + 1)) • (st₀.v i - partialGradY (gStoch i ζ) (st₀.x i) (st₀.y i)) -
          partialGradY (P.g i) x₁ y₁‖ ^ 2 ∂π_g i from by
      rw [hstep_eq]
      exact integral_comp_of_measurePreserving hmp hasm]
    simpa only [errG_apply] using
      gradY_momentum_step_le hlo horacle hsf hsg i x₁ (st₀.x i) y₁ (st₀.y i)
        (st₀.v i) (sched.γ (t + 1)) (sched.β t) hy_step

/-- Agent-summed lower-level momentum estimation error recursion (Lemma 7 summed over `i : ι`). -/
theorem lemma_error_g_sum
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    {T t : ℕ} (ht : t < T) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖errG P (stNext ω)‖ ^ 2 ∂algMeasure T π_f π_g K) ≤
      ∫ ω, ((1 - sched.γ (t + 1)) ^ 2 * (1 + 8 * pm.L_g ^ 2 * sched.β t ^ 2) *
          ‖errG P (st ω)‖ ^ 2 +
        4 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * ‖(stNext ω).x - (st ω).x‖ ^ 2 +
        2 * (Fintype.card ι : ℝ) * sched.γ (t + 1) ^ 2 * pm.σ_g ^ 2 +
        8 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) ((st ω).x i) ((st ω).y i)‖ ^ 2)
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hint_lhs : ∀ i : ι, Integrable (fun ω ↦
      ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) i‖ ^ 2)
      (algMeasure T π_f π_g K) := fun i ↦
    integrable_norm_errG_apply_sq net sched init hlo hμL horacle hsf hsg ht i
  have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    lemma_error_g net sched init hlo hμL horacle hsf hsg ht i
  dsimp only at hsum_i
  have hint_rhs_i : ∀ i : ι, Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      (1 - sched.γ (t + 1)) ^ 2 * (1 + 8 * pm.L_g ^ 2 * sched.β t ^ 2) *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      4 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      2 * sched.γ (t + 1) ^ 2 * pm.σ_g ^ 2 +
      8 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * sched.β t ^ 2 *
        ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) := fun i ↦
    (((integrable_norm_errG_apply_sq net sched init hlo hμL horacle hsf hsg
      ht_le i).const_mul _).add
      ((integrable_norm_x_apply_sub_sq net sched init hlo hμL horacle hsf hsg
        ht i).const_mul _)).add (integrable_const _) |>.add
      ((integrable_norm_partialGradY_sq net sched init hlo hμL horacle hsf hsg
        ht_le i).const_mul _)
  rw [← integral_finset_sum_fun' (fun i _ ↦ hint_lhs i),
    ← integral_finset_sum_fun' (fun i _ ↦ hint_rhs_i i)] at hsum_i
  have heq_lhs : (fun ω : AlgSample T ι Ξ Ζ K ↦
      ∑ i : ι, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)) i‖ ^ 2) =
      fun ω ↦ ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1))‖ ^ 2 :=
    funext fun ω ↦ by rw [PiLp.norm_sq_eq_of_L2]
  have heq_rhs : (fun ω : AlgSample T ι Ξ Ζ K ↦ ∑ i : ι, (
      (1 - sched.γ (t + 1)) ^ 2 * (1 + 8 * pm.L_g ^ 2 * sched.β t ^ 2) *
        ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      4 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x i -
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i‖ ^ 2 +
      2 * sched.γ (t + 1) ^ 2 * pm.σ_g ^ 2 +
      8 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * sched.β t ^ 2 *
        ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)) =
      fun ω ↦
        (1 - sched.γ (t + 1)) ^ 2 * (1 + 8 * pm.L_g ^ 2 * sched.β t ^ 2) *
          ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 +
        4 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 *
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)).x -
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x‖ ^ 2 +
        2 * (Fintype.card ι : ℝ) * sched.γ (t + 1) ^ 2 * pm.σ_g ^ 2 +
        8 * (1 - sched.γ (t + 1)) ^ 2 * pm.L_g ^ 2 * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i)
            ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
            ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 := by
    funext ω
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    ring
  simpa only [heq_lhs, heq_rhs] using hsum_i

/-- Stochastic bound on `𝔼[‖p_{t+1} - p_t‖²]` (Lemma 8 fourth inequality). -/
theorem lemma_iterates_p_diff
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (hsg : StochasticGradAssumption P π_f π_g fStoch gStoch pm K)
    (hup : UpperLevelAssumption P.f pm)
    {T t : ℕ} (ht : t < T) :
    let st (ω : AlgSample T ι Ξ Ζ K) := diamondIter net fStoch gStoch pm.L_g K sched init ω t
    let stNext (ω : AlgSample T ι Ξ Ζ K) :=
      diamondIter net fStoch gStoch pm.L_g K sched init ω (t + 1)
    (∫ ω, ‖(stNext ω).p - (st ω).p‖ ^ 2 ∂algMeasure T π_f π_g K) ≤
      ∫ ω, (3 * sched.η (t + 1) ^ 2 *
          ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K (st ω) i‖ ^ 2 +
        24 * pm.L_K_sq K * (Fintype.card ι : ℝ) * sched.α t ^ 2 *
          ‖Matrix.consensusMean (st ω).u‖ ^ 2 +
        12 * pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) ((st ω).x i) ((st ω).y i)‖ ^ 2 +
        48 * pm.L_K_sq K *
          ‖(st ω).x - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).x)‖ ^ 2 +
        24 * pm.L_K_sq K * sched.α t ^ 2 *
          ‖(st ω).u - Matrix.consensusBroadcast (Matrix.consensusMean (st ω).u)‖ ^ 2 +
        12 * pm.L_K_sq K * sched.β t ^ 2 * ∑ i : ι, ‖errG P (st ω) i‖ ^ 2 +
        3 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 * (Fintype.card ι : ℝ))
        ∂algMeasure T π_f π_g K := by
  dsimp only
  have := isProbabilityMeasure_algMeasure T K horacle.prob_f horacle.prob_g
  have ht_le : t ≤ T := Nat.le_of_lt ht
  have hF := integrable_norm_p_sub_sq net sched init hlo hμL horacle hsf hsg ht
  have h1 := integrable_norm_errF_sq net sched init hup hlo hμL horacle hsf hsg ht_le
  have h2 := integrable_norm_consensusMean_u_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h3 : Integrable (fun ω ↦ ∑ i : ι, ‖partialGradY (P.g i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
      ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2)
      (algMeasure T π_f π_g K) :=
    integrable_finset_sum_fun fun i _ ↦
      integrable_norm_partialGradY_sq net sched init hlo hμL horacle hsf hsg ht_le i
  have h4 := integrable_norm_x_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h5 := integrable_norm_u_sub_mean_sq net sched init hlo hμL horacle hsf hsg ht_le
  have h6 := integrable_norm_errG_sq net sched init hlo hμL horacle hsf hsg ht_le
  have hsum_ef : ∀ ω : AlgSample T ι Ξ Ζ K,
      ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 =
      ‖errF P π_f π_g fStoch gStoch pm.L_g K
        (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
  have hsum_eg : ∀ ω : AlgSample T ι Ξ Ζ K,
      ∑ i : ι, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 =
      ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t)‖ ^ 2 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
  have hG : Integrable (fun ω : AlgSample T ι Ξ Ζ K ↦
      3 * sched.η (t + 1) ^ 2 *
        ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      24 * pm.L_K_sq K * (Fintype.card ι : ℝ) * sched.α t ^ 2 *
        ‖Matrix.consensusMean
          (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u‖ ^ 2 +
      12 * pm.L_K_sq K * sched.β t ^ 2 *
        ∑ i : ι, ‖partialGradY (P.g i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).x i)
          ((diamondIter net fStoch gStoch pm.L_g K sched init ω t).y i)‖ ^ 2 +
      48 * pm.L_K_sq K *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).x -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).x)‖ ^ 2 +
      24 * pm.L_K_sq K * sched.α t ^ 2 *
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init ω t).u -
          Matrix.consensusBroadcast (Matrix.consensusMean
            (diamondIter net fStoch gStoch pm.L_g K sched init ω t).u)‖ ^ 2 +
      12 * pm.L_K_sq K * sched.β t ^ 2 *
        ∑ i : ι, ‖errG P (diamondIter net fStoch gStoch pm.L_g K sched init ω t) i‖ ^ 2 +
      3 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 * (Fintype.card ι : ℝ))
      (algMeasure T π_f π_g K) := by
    simp_rw [hsum_ef, hsum_eg]
    exact ((((((h1.const_mul _).add (h2.const_mul _)).add (h3.const_mul _)).add
      (h4.const_mul _)).add (h5.const_mul _)).add (h6.const_mul _)).add (integrable_const _)
  refine integral_le_of_diamond_step_le ht horacle hF hG (fun s s₀ rest ↦ ?_) fun s₀ rest ↦ ?_
  · rw [diamondIter_algSplit_eq_of_le net fStoch gStoch pm.L_g K sched init ht s s₀ rest]
  · let e := algSplit T ι Ξ Ζ K ht
    let ω₀ := e.symm (s₀, rest)
    let st₀ := diamondIter net fStoch gStoch pm.L_g K sched init ω₀ t
    let x₁ := (diamondIter net fStoch gStoch pm.L_g K sched init ω₀ (t + 1)).x
    let y₁ := (diamondIter net fStoch gStoch pm.L_g K sched init ω₀ (t + 1)).y
    have hnorm_split : (fun s : StepSample ι Ξ Ζ K ↦
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (s, rest)) (t + 1)).p -
          (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (s, rest)) t).p‖ ^ 2) =
        fun s ↦ ∑ i : ι, ‖(diamondIter net fStoch gStoch pm.L_g K sched init
            (e.symm (s, rest)) (t + 1)).p i -
          st₀.p i‖ ^ 2 := by
      funext s
      have hst := diamondIter_algSplit_eq_of_le net fStoch gStoch pm.L_g K sched init ht s s₀ rest
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [PiLp.sub_apply, hst, st₀, ω₀, e]
    have heq_p : ∀ i : ι,
        (fun s : StepSample ι Ξ Ζ K ↦
          ‖(diamondIter net fStoch gStoch pm.L_g K sched init
              (e.symm (s, rest)) (t + 1)).p i - st₀.p i‖ ^ 2) =
        (fun s' ↦ ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (x₁ i) (y₁ i) s' +
          (1 - sched.η (t + 1)) • (st₀.p i -
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (st₀.x i) (st₀.y i) s') -
          st₀.p i‖ ^ 2) ∘ fun s ↦ (s i).1 := fun i ↦ by
      funext s
      obtain ⟨hst, hx, hy⟩ := diamondIter_algSplit_succ_triple
        net fStoch gStoch pm.L_g K sched init ht s s₀ rest
      dsimp only [Function.comp_apply, x₁, y₁, st₀, ω₀, e]
      rw [diamondIter_p_succ_apply, sampleAt_algSplit_symm_succ, hx, hy, hst]
    have hcomb_ml : ∀ i : ι, MemLp (fun s' ↦
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (x₁ i) (y₁ i) s' +
          (1 - sched.η (t + 1)) • (st₀.p i -
            neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (st₀.x i) (st₀.y i) s') -
          st₀.p i) 2 (neumannSampleMeasure (π_f i) (π_g i) K) := fun i ↦ by
      have := horacle.prob_f i; have := horacle.prob_g i
      have := isProbabilityMeasure_neumannSampleMeasure (π_f i) (π_g i) K
      have h1_ml := memLp_two_neumannEst_const horacle hsg i (x₁ i) (y₁ i)
      have h0_ml := memLp_two_neumannEst_const horacle hsg i (st₀.x i) (st₀.y i)
      exact (h1_ml.add ((memLp_const (st₀.p i) |>.sub h0_ml).const_smul
        (1 - sched.η (t + 1)))).sub (memLp_const (st₀.p i))
    have hint_s : ∀ i : ι, Integrable (fun s : StepSample ι Ξ Ζ K ↦
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init
            (e.symm (s, rest)) (t + 1)).p i - st₀.p i‖ ^ 2)
        (stepMeasure π_f π_g K) := fun i ↦ by
      rw [heq_p i]
      exact (measurePreserving_step_fst K horacle i).integrable_comp_of_integrable
        ((memLp_two_iff_integrable_sq_norm (hcomb_ml i).aestronglyMeasurable).mp (hcomb_ml i))
    have hle_i : ∀ i : ι, (∫ s : StepSample ι Ξ Ζ K,
        ‖(diamondIter net fStoch gStoch pm.L_g K sched init
            (e.symm (s, rest)) (t + 1)).p i - st₀.p i‖ ^ 2
        ∂stepMeasure π_f π_g K) ≤
        3 * sched.η (t + 1) ^ 2 * ‖errF P π_f π_g fStoch gStoch pm.L_g K st₀ i‖ ^ 2 +
        3 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
        3 * pm.L_K_sq K * ‖x₁ i - st₀.x i‖ ^ 2 +
        6 * pm.L_K_sq K * sched.β t ^ 2 * ‖errG P st₀ i‖ ^ 2 +
        6 * pm.L_K_sq K * sched.β t ^ 2 *
          ‖partialGradY (P.g i) (st₀.x i) (st₀.y i)‖ ^ 2 := fun i ↦ by
      have hy_step : y₁ i = st₀.y i - sched.β t • st₀.v i := by
        dsimp only [y₁, st₀]; rw [diamondIter_y_succ, PiLp.sub_apply, PiLp.smul_apply]
      rw [show (∫ s : StepSample ι Ξ Ζ K, ‖(diamondIter net fStoch gStoch pm.L_g K sched init
            (e.symm (s, rest)) (t + 1)).p i - st₀.p i‖ ^ 2 ∂stepMeasure π_f π_g K) =
          ∫ s', ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (x₁ i) (y₁ i) s' +
            (1 - sched.η (t + 1)) • (st₀.p i -
              neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K (st₀.x i) (st₀.y i) s') -
            st₀.p i‖ ^ 2 ∂neumannSampleMeasure (π_f i) (π_g i) K from by
        rw [heq_p i]
        exact integral_comp_of_measurePreserving (measurePreserving_step_fst K horacle i)
          ((hcomb_ml i).aestronglyMeasurable.norm.pow 2)]
      simpa only [errF_apply, errG_apply, sub_add_eq_sub_sub] using
        neumann_p_diff_step_le hlo hμL horacle hsf hsg i (x₁ i) (st₀.x i) (y₁ i) (st₀.y i)
          (st₀.p i) (st₀.v i) (sched.η (t + 1)) (sched.β t) hy_step
    have hsum_step : (∫ s, ‖(diamondIter net fStoch gStoch pm.L_g K sched init
          (e.symm (s, rest)) (t + 1)).p -
        (diamondIter net fStoch gStoch pm.L_g K sched init (e.symm (s, rest)) t).p‖ ^ 2
        ∂stepMeasure π_f π_g K) ≤
        3 * sched.η (t + 1) ^ 2 * ∑ i : ι, ‖errF P π_f π_g fStoch gStoch pm.L_g K st₀ i‖ ^ 2 +
        3 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 * (Fintype.card ι : ℝ) +
        3 * pm.L_K_sq K * ‖x₁ - st₀.x‖ ^ 2 +
        6 * pm.L_K_sq K * sched.β t ^ 2 * ∑ i : ι, ‖errG P st₀ i‖ ^ 2 +
        6 * pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) (st₀.x i) (st₀.y i)‖ ^ 2 := by
      rw [hnorm_split, integral_finset_sum_fun' fun i _ ↦ hint_s i]
      calc ∑ i : ι, (∫ s, ‖(diamondIter net fStoch gStoch pm.L_g K sched init
            (e.symm (s, rest)) (t + 1)).p i - st₀.p i‖ ^ 2 ∂stepMeasure π_f π_g K)
          ≤ ∑ i : ι, (3 * sched.η (t + 1) ^ 2 *
              ‖errF P π_f π_g fStoch gStoch pm.L_g K st₀ i‖ ^ 2 +
            3 * sched.η (t + 1) ^ 2 * pm.σ_f ^ 2 +
            3 * pm.L_K_sq K * ‖x₁ i - st₀.x i‖ ^ 2 +
            6 * pm.L_K_sq K * sched.β t ^ 2 * ‖errG P st₀ i‖ ^ 2 +
            6 * pm.L_K_sq K * sched.β t ^ 2 *
              ‖partialGradY (P.g i) (st₀.x i) (st₀.y i)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hle_i i
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
            have hx_eq : ∑ i : ι, ‖x₁ i - st₀.x i‖ ^ 2 = ‖x₁ - st₀.x‖ ^ 2 := by
              rw [PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply]
            rw [hx_eq]
            ring
    have hxd := lemma_iterates_xdiff_pointwise net fStoch gStoch pm.L_g K sched init ω₀ t
    dsimp only at hxd
    have hLK0 : 0 ≤ pm.L_K_sq K := by
      rw [BilevelParams.L_K_sq_def]; exact neumannLipSqConst_nonneg hlo.μ_g_pos hμL K
    have hmul_x := mul_le_mul_of_nonneg_left hxd (by positivity : 0 ≤ 3 * pm.L_K_sq K)
    have ht1 : 3 * pm.L_K_sq K * (8 * ‖st₀.x -
        Matrix.consensusBroadcast (Matrix.consensusMean st₀.x)‖ ^ 2 +
        4 * sched.α t ^ 2 * ‖st₀.u -
          Matrix.consensusBroadcast (Matrix.consensusMean st₀.u)‖ ^ 2 +
        4 * sched.α t ^ 2 * (Fintype.card ι : ℝ) * ‖Matrix.consensusMean st₀.u‖ ^ 2) ≤
        48 * pm.L_K_sq K * ‖st₀.x -
          Matrix.consensusBroadcast (Matrix.consensusMean st₀.x)‖ ^ 2 +
        24 * pm.L_K_sq K * sched.α t ^ 2 * ‖st₀.u -
          Matrix.consensusBroadcast (Matrix.consensusMean st₀.u)‖ ^ 2 +
        24 * pm.L_K_sq K * (Fintype.card ι : ℝ) * sched.α t ^ 2 *
          ‖Matrix.consensusMean st₀.u‖ ^ 2 := by
      have h1_nn : 0 ≤ pm.L_K_sq K *
          ‖st₀.x - Matrix.consensusBroadcast (Matrix.consensusMean st₀.x)‖ ^ 2 := by positivity
      have h2_nn : 0 ≤ pm.L_K_sq K * sched.α t ^ 2 *
          ‖st₀.u - Matrix.consensusBroadcast (Matrix.consensusMean st₀.u)‖ ^ 2 := by positivity
      have h3_nn : 0 ≤ pm.L_K_sq K * (Fintype.card ι : ℝ) * sched.α t ^ 2 *
          ‖Matrix.consensusMean st₀.u‖ ^ 2 := by positivity
      linarith
    have heg_w : 6 * pm.L_K_sq K * sched.β t ^ 2 * ∑ i : ι, ‖errG P st₀ i‖ ^ 2 ≤
        12 * pm.L_K_sq K * sched.β t ^ 2 * ∑ i : ι, ‖errG P st₀ i‖ ^ 2 := by
      have hnn : 0 ≤ pm.L_K_sq K * sched.β t ^ 2 * ∑ i : ι, ‖errG P st₀ i‖ ^ 2 :=
        mul_nonneg (mul_nonneg hLK0 (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    have hgy_w : 6 * pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) (st₀.x i) (st₀.y i)‖ ^ 2 ≤
        12 * pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) (st₀.x i) (st₀.y i)‖ ^ 2 := by
      have hnn : 0 ≤ pm.L_K_sq K * sched.β t ^ 2 *
          ∑ i : ι, ‖partialGradY (P.g i) (st₀.x i) (st₀.y i)‖ ^ 2 :=
        mul_nonneg (mul_nonneg hLK0 (sq_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
    dsimp only [ω₀, st₀, x₁, e] at hsum_step hmul_x ht1 heg_w hgy_w ⊢
    linarith

end MomentumTracking

end Papers.arxiv_2212_02376
