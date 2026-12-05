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

public import Papers.arxiv_2212_02376.Algorithm

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Implicit Hypergradients, Supporting Smoothness / Bias Bounds, and Parameter Positivity

Implicit hypergradient calculus, Lipschitz smoothness of surrogate and exact hypergradients,
mean-square and expected-norm smoothness and exponential bias bounds for the truncated Neumann
estimator, and strict positivity of the Lyapunov and step-size constants for `arXiv:2212.02376v1`,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_02376.isMinOn_yStar`, `Papers.arxiv_2212_02376.yStar_eq_of_isMinOn`,
  `Papers.arxiv_2212_02376.partialGradY_yStar_eq_zero`,
  `Papers.arxiv_2212_02376.hasGradientAt_localUpperObj`,
  `Papers.arxiv_2212_02376.gradient_localUpperObj_eq`,
  `Papers.arxiv_2212_02376.hasGradientAt_globalUpperObj`,
  `Papers.arxiv_2212_02376.gradient_globalUpperObj_eq`,
  `Papers.arxiv_2212_02376.hasLipschitzGrad_globalUpperObj`.
* `Papers.arxiv_2212_02376.lemma_lip_surrogate`,
  `Papers.arxiv_2212_02376.lemma_lip_yStar`,
  `Papers.arxiv_2212_02376.lemma_lip_hypergrad`,
  `Papers.arxiv_2212_02376.lemma_lip`,
  `Papers.arxiv_2212_02376.lemma_lip_sg_sq`,
  `Papers.arxiv_2212_02376.lemma_lip_sg`,
  `Papers.arxiv_2212_02376.lemma_bias`,
  `Papers.arxiv_2212_02376.norm_biasVec_le`,
  `Papers.arxiv_2212_02376.norm_biasVec_le_inv_T`.
* `BilevelParams` positivity and denominator-safety lemmas (`L_y_pos`, `L_l_pos`, `L_mu_g_pos`,
  `L_K_sq_pos`, `cBarY_pos`, `cBeta_pos`, `cBarEta_pos`, `cBarGamma_pos`, `cBarU_pos`,
  `one_sub_three_cBarU_cBarEta_ge_half`, `cEta_pos`, `cGamma_pos`, `alphaMax_pos`).

## Source correspondence

Anchored to compiled `arXiv:2212.02376v1`:

* `Sec4_Algorithm.tex:28-36`:
  `isMinOn_yStar`, `partialGradY_yStar_eq_zero`, `hasGradientAt_localUpperObj`,
  `gradient_localUpperObj_eq`, `gradient_globalUpperObj_eq`.
* `Sec5_ConvergenceAnalysis.tex:101-114` (`\label{lemma_Lip}`, Lemma 1):
  `lemma_lip_surrogate`, `lemma_lip_yStar`, `lemma_lip_hypergrad`, `lemma_lip`,
  `hasLipschitzGrad_globalUpperObj`.
* `Sec5_ConvergenceAnalysis.tex:116-127` (`\label{lemma_Lip_sg}`, Lemma 2):
  `lemma_lip_sg_sq`, `lemma_lip_sg`.
* `Sec5_ConvergenceAnalysis.tex:129-135` (`\label{lemma_Bias}`, Lemma 3) and `316`:
  `lemma_bias`, `norm_biasVec_le`, `norm_biasVec_le_inv_T`.
* `Sec5_ConvergenceAnalysis.tex:141-156`:
  `BilevelParams.one_sub_three_cBarU_cBarEta_ge_half`, `BilevelParams.alphaMax_pos`.

## Formalization Notes

* Lemma 2: `lemma_lip_sg_sq` proves the mean-square bound with `L_K² =
  pm.L_K_sq K` (used in Lemmas 6 and 8), while `lemma_lip_sg` proves the expected-norm bound with
  `L_K = √(L_K²)`.
-/

public section

open MeasureTheory Set Optimization.Bilevel PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace

namespace Papers.arxiv_2212_02376

/-! ### 1. Lower-Level Minimizer Optimality and Implicit Hypergradients -/

section ImplicitHypergradient

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Slice `C²` regularity of `y ↦ g_i(x, y)` derived from joint `C²` regularity on `E × F`. -/
theorem LowerLevelAssumption.contDiff_g_snd {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (i : ι) (x : E) :
    ContDiff ℝ 2 (g i x) := by
  have hinj : ContDiff ℝ 2 (fun y : F ↦ WithLp.toLp 2 (x, y)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.contDiff.comp
      (contDiff_const.prodMk contDiff_id)
  exact (hlo.contDiff_g i).comp hinj

/-- Slice `L_g`-Lipschitzness of `y ↦ ∇_y g_i(x, y)` derived from joint `L_g`-Lipschitzness. -/
theorem LowerLevelAssumption.lip_gradY_snd {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (i : ι) (x : E) (y₁ y₂ : F) :
    ‖partialGradY (g i) x y₁ - partialGradY (g i) x y₂‖ ≤ pm.L_g * ‖y₁ - y₂‖ := by
  have h := hlo.lip_gradY i x y₁ x y₂
  have hnorm : ‖WithLp.toLp 2 (x - x, y₁ - y₂)‖ = ‖y₁ - y₂‖ := by
    have hsq : ‖WithLp.toLp 2 (x - x, y₁ - y₂)‖ ^ 2 = ‖y₁ - y₂‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp
    nlinarith [norm_nonneg (WithLp.toLp 2 (x - x, y₁ - y₂)), norm_nonneg (y₁ - y₂)]
  rwa [hnorm] at h

/-- Under `LowerLevelAssumption`, `P.yStar i x` is a global minimizer of `y ↦ P.g i x y`. -/
theorem isMinOn_yStar {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hlo : LowerLevelAssumption P.g pm) (i : ι) (x : E) :
    IsMinOn (P.g i x) univ (P.yStar i x) := by
  classical
  have hdiff : Differentiable ℝ (P.g i x) :=
    (hlo.contDiff_g_snd i x).differentiable (by decide)
  obtain ⟨y₀, hy₀, _⟩ :=
    existsUnique_argMin_of_strongConvexOn hlo.μ_g_pos (hlo.strongConvex_y i x) hdiff
  have hex : ∃ y : F, IsMinOn (P.g i x) univ y := ⟨y₀, hy₀⟩
  simp only [DecentralizedBilevelProblem.yStar_def, lowerArgMin_def, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- Uniqueness characterization of `P.yStar i x` under `LowerLevelAssumption`. -/
theorem yStar_eq_of_isMinOn {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hlo : LowerLevelAssumption P.g pm) {i : ι} {x : E} {y : F}
    (hy : IsMinOn (P.g i x) univ y) :
    P.yStar i x = y := by
  have hdiff : Differentiable ℝ (P.g i x) :=
    (hlo.contDiff_g_snd i x).differentiable (by decide)
  obtain ⟨y₀, _, huniq⟩ :=
    existsUnique_argMin_of_strongConvexOn hlo.μ_g_pos (hlo.strongConvex_y i x) hdiff
  exact (huniq _ (isMinOn_yStar hlo i x)).trans (huniq _ hy).symm

/-- First-order optimality `∇_y g_i(x, y_i*(x)) = 0` at the lower-level minimizer. -/
theorem partialGradY_yStar_eq_zero {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hlo : LowerLevelAssumption P.g pm) (i : ι) (x : E) :
    partialGradY (P.g i) x (P.yStar i x) = 0 := by
  rw [partialGradY_apply]
  have hdiff : Differentiable ℝ (P.g i x) :=
    (hlo.contDiff_g_snd i x).differentiable (by decide)
  have hconv : ConvexOn ℝ univ (P.g i x) :=
    (hlo.strongConvex_y i x).convexOn fun r ↦ by have := hlo.μ_g_pos; positivity
  exact (isMinOn_iff_gradient_eq_zero_of_convexOn hconv
    (fun y ↦ (hdiff y).hasGradientAt) (P.yStar i x)).mp (isMinOn_yStar hlo i x)

/-- Fréchet differentiability and implicit hypergradient formula for `l_i(x) = f_i(x, y_i*(x))`. -/
theorem hasGradientAt_localUpperObj {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (i : ι) (x : E) :
    HasGradientAt (P.localUpperObj i)
      (surrogateHypergrad (P.f i) (P.g i) x (P.yStar i x)) x := by
  have hfun : P.localUpperObj i = fun x' ↦ P.f i x' (P.yStar i x') :=
    funext fun x' ↦ P.localUpperObj_apply i x'
  rw [hfun]
  exact hasGradientAt_bilevelReduced hlo.μ_g_pos (hup.contDiff_f i) (hlo.contDiff_g i)
    (hlo.strongConvex_y i) (hlo.bound_hessXY i) (isMinOn_yStar hlo i) x

/-- Pointwise implicit hypergradient identity `∇ l_i(x) = ∇̄ f_i(x, y_i*(x))`. -/
theorem gradient_localUpperObj_eq {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (i : ι) (x : E) :
    gradient (P.localUpperObj i) x =
      surrogateHypergrad (P.f i) (P.g i) x (P.yStar i x) :=
  (hasGradientAt_localUpperObj hup hlo i x).gradient

/-- Fréchet gradient of the global reduced objective `l(x) = (1 / m) ∑_i l_i(x)`. -/
theorem hasGradientAt_globalUpperObj [Fintype ι]
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm) (x : E) :
    HasGradientAt P.globalUpperObj
      ((Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, gradient (P.localUpperObj i) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul, map_sum,
    DecentralizedBilevelProblem.globalUpperObj_def]
  have hsum : HasFDerivAt (fun z ↦ ∑ i : ι, P.localUpperObj i z)
      (∑ i : ι, (InnerProductSpace.toDual ℝ E) (gradient (P.localUpperObj i) x)) x := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    rw [← hasGradientAt_iff_hasFDerivAt, gradient_localUpperObj_eq hup hlo i x]
    exact hasGradientAt_localUpperObj hup hlo i x
  simpa only [smul_eq_mul] using hsum.const_mul (Fintype.card ι : ℝ)⁻¹

/-- Global reduced gradient average `∇ l(x) = (1 / m) ∑_i ∇ l_i(x)`. -/
theorem gradient_globalUpperObj_eq [Fintype ι]
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm) (x : E) :
    gradient P.globalUpperObj x =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, gradient (P.localUpperObj i) x :=
  (hasGradientAt_globalUpperObj hup hlo x).gradient

end ImplicitHypergradient

/-! ### 2. Smoothness and Bias Bounds for Exact, Surrogate, and Neumann Hypergradients -/

section SupportingLemmas

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Joint `L_f`-Lipschitzness of `∇̄ f_i` on `(E × F, ‖·‖_2)`. -/
theorem norm_surrogateHypergrad_sub_le_of_assumptions
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F) :
    ‖surrogateHypergrad (P.f i) (P.g i) x₁ y₁ -
        surrogateHypergrad (P.f i) (P.g i) x₂ y₂‖ ≤
      pm.L_f * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖ := by
  rw [BilevelParams.L_f_def]
  exact norm_surrogateHypergrad_sub_le hlo.μ_g_pos (hlo.contDiff_g i) (hlo.strongConvex_y i)
    (hup.lip_gradX i) (hup.lip_gradY i) (hup.bound_gradY i) (hlo.bound_hessXY i)
    (hlo.lip_hessXY i) (hlo.lip_hessYY i) x₁ y₁ x₂ y₂

/-- Surrogate approximation bound `‖∇̄ f_i(x, y) - ∇ l_i(x)‖ ≤ L_f ‖y_i*(x) - y‖`. -/
theorem lemma_lip_surrogate {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (i : ι) (x : E) (y : F) :
    ‖surrogateHypergrad (P.f i) (P.g i) x y - gradient (P.localUpperObj i) x‖ ≤
      pm.L_f * ‖P.yStar i x - y‖ := by
  have hfun : P.localUpperObj i = fun x' ↦ P.f i x' (P.yStar i x') :=
    funext fun x' ↦ P.localUpperObj_apply i x'
  rw [BilevelParams.L_f_def, hfun]
  exact norm_surrogateHypergrad_sub_gradient_le hlo.μ_g_pos (hup.contDiff_f i) (hlo.contDiff_g i)
    (hlo.strongConvex_y i) (hup.lip_gradX i) (hup.lip_gradY i) (hup.bound_gradY i)
    (hlo.bound_hessXY i) (hlo.lip_hessXY i) (hlo.lip_hessYY i) (isMinOn_yStar hlo i) x y

/-- Lower-level minimizer Lipschitz bound `‖y_i*(x₁) - y_i*(x₂)‖ ≤ L_y ‖x₁ - x₂‖`. -/
theorem lemma_lip_yStar {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hlo : LowerLevelAssumption P.g pm) (i : ι) (x₁ x₂ : E) :
    ‖P.yStar i x₁ - P.yStar i x₂‖ ≤ pm.L_y * ‖x₁ - x₂‖ := by
  rw [BilevelParams.L_y_def]
  exact norm_argMin_sub_le hlo.μ_g_pos (hlo.contDiff_g i) (hlo.strongConvex_y i)
    (hlo.bound_hessXY i) (isMinOn_yStar hlo i) x₁ x₂

/-- Local hypergradient Lipschitz bound `‖∇ l_i(x₁) - ∇ l_i(x₂)‖ ≤ L_l ‖x₁ - x₂‖`. -/
theorem lemma_lip_hypergrad {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (i : ι) (x₁ x₂ : E) :
    ‖gradient (P.localUpperObj i) x₁ - gradient (P.localUpperObj i) x₂‖ ≤
      pm.L_l * ‖x₁ - x₂‖ := by
  have hfun : P.localUpperObj i = fun x' ↦ P.f i x' (P.yStar i x') :=
    funext fun x' ↦ P.localUpperObj_apply i x'
  rw [BilevelParams.L_l_def, hfun]
  exact norm_gradient_bilevelReduced_sub_le hlo.μ_g_pos hup.L_fx_nonneg hup.L_fy_nonneg
    hlo.L_gxy_nonneg hlo.L_gyy_nonneg (hup.contDiff_f i) (hlo.contDiff_g i)
    (hlo.strongConvex_y i) (hup.lip_gradX i) (hup.lip_gradY i) (hup.bound_gradY i)
    (hlo.bound_hessXY i) (hlo.lip_hessXY i) (hlo.lip_hessYY i) (isMinOn_yStar hlo i) x₁ x₂

/-- Combined deterministic bilevel Lipschitz bounds for `∇̄ f_i`, `y_i*`, and `∇ l_i`. -/
theorem lemma_lip {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (i : ι) (x x₁ x₂ : E) (y : F) :
    ‖surrogateHypergrad (P.f i) (P.g i) x y - gradient (P.localUpperObj i) x‖ ≤
      pm.L_f * ‖P.yStar i x - y‖ ∧
    ‖P.yStar i x₁ - P.yStar i x₂‖ ≤ pm.L_y * ‖x₁ - x₂‖ ∧
    ‖gradient (P.localUpperObj i) x₁ - gradient (P.localUpperObj i) x₂‖ ≤
      pm.L_l * ‖x₁ - x₂‖ :=
  ⟨lemma_lip_surrogate hup hlo i x y, lemma_lip_yStar hlo i x₁ x₂,
    lemma_lip_hypergrad hup hlo i x₁ x₂⟩

/-- Nonnegativity of `L_f` under upper- and lower-level regularity. -/
theorem L_f_nonneg {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm) :
    0 ≤ pm.L_f := by
  have hμ := hlo.μ_g_pos
  have hc := hlo.C_gxy_pos.le
  have h1 := hup.L_fx_nonneg
  have h2 := hup.L_fy_nonneg
  have h3 := hup.C_fy_nonneg
  have h4 := hlo.L_gxy_nonneg
  have h5 := hlo.L_gyy_nonneg
  rw [BilevelParams.L_f_def, surrogateLipConst_apply]
  positivity

/-- Nonnegativity of `L_l` under upper- and lower-level regularity. -/
theorem L_l_nonneg {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm) :
    0 ≤ pm.L_l := by
  have hLf := L_f_nonneg hup hlo
  have hμ := hlo.μ_g_pos
  have hc := hlo.C_gxy_pos.le
  rw [BilevelParams.L_l_def, hypergradLipConst_apply, ← BilevelParams.L_f_def]
  positivity

/-- The global reduced objective `l(x) = (1 / m) ∑_i l_i(x)` has `L_l`-Lipschitz gradient on any
nonempty finite agent set `ι`. -/
theorem hasLipschitzGrad_globalUpperObj [Fintype ι] [Nonempty ι]
    {P : DecentralizedBilevelProblem ι E F} {pm : BilevelParams}
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm) :
    TauCeti.HasLipschitzGrad pm.L_l P.globalUpperObj (gradient P.globalUpperObj) := by
  refine ⟨L_l_nonneg hup hlo, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · rw [← hasGradientAt_iff_hasFDerivAt_innerSL, gradient_globalUpperObj_eq hup hlo x]
    exact hasGradientAt_globalUpperObj hup hlo x
  · rw [gradient_globalUpperObj_eq hup hlo x₁,
      gradient_globalUpperObj_eq hup hlo x₂, ← smul_sub, ← Finset.sum_sub_distrib,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    have hcard_pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, (gradient (P.localUpperObj i) x₁ -
            gradient (P.localUpperObj i) x₂)‖
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gradient (P.localUpperObj i) x₁ -
            gradient (P.localUpperObj i) x₂‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, (pm.L_l * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i _ ↦ lemma_lip_hypergrad hup hlo i x₁ x₂) (by positivity)
      _ = pm.L_l * ‖x₁ - x₂‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hcard_pos.ne', one_mul]

section StochasticLemmas

variable {Ξ Ζ : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ζ]

/-- Bochner integrability of `neumannHypergradEst` at `(x, y)` under `StochasticBilevelOracle`. -/
theorem integrable_neumannHypergradEst_of_oracle
    {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (L_g : ℝ) (K : ℕ) [NeZero K] (i : ι) (x : E) (y : F) :
    Integrable (neumannHypergradEst (fStoch i) (gStoch i) L_g K x y)
      (neumannSampleMeasure (π_f i) (π_g i) K) := by
  have := horacle.prob_f i
  have := horacle.prob_g i
  exact integrable_neumannHypergradEst L_g x y
    (horacle.integrable_gradX_f i x y) (horacle.integrable_gradY_f i x y)
    (horacle.integrable_hessXY_g i x y) (horacle.integrable_hessYY_g i x y)

/-- Mean-square smoothness bound `𝔼[‖∇̂ f_i(x₁, y₁; ξ̄) - ∇̂ f_i(x₂, y₂; ξ̄)‖²] ≤ L_K² (‖x₁ - x₂‖² +
‖y₁ - y₂‖²)`. -/
theorem lemma_lip_sg_sq {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F) :
    (∫ s, ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s -
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₂ y₂ s‖ ^ 2
        ∂neumannSampleMeasure (π_f i) (π_g i) K) ≤
      pm.L_K_sq K * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
  have := horacle.prob_f i
  have := horacle.prob_g i
  rw [BilevelParams.L_K_sq_def]
  exact integral_norm_neumannHypergradEst_sub_sq_le hlo.μ_g_pos hμL
    hlo.L_gxy_nonneg hlo.L_gyy_nonneg
    (fun z x ↦ (hsf.sample_lower z).contDiff_g_snd i x)
    (fun z x ↦ (hsf.sample_lower z).strongConvex_y i x)
    (fun z x y' y'' ↦ (hsf.sample_lower z).lip_gradY_snd i x y' y'')
    (fun ξ u₁ v₁ u₂ v₂ ↦ (hsf.sample_upper ξ).lip_gradX i u₁ v₁ u₂ v₂)
    (fun ξ u₁ v₁ u₂ v₂ ↦ (hsf.sample_upper ξ).lip_gradY i u₁ v₁ u₂ v₂)
    (fun ξ u v ↦ (hsf.sample_upper ξ).bound_gradY i u v)
    (fun z u v ↦ (hsf.sample_lower z).bound_hessXY i u v)
    (fun z u₁ v₁ u₂ v₂ ↦ (hsf.sample_lower z).lip_hessXY i u₁ v₁ u₂ v₂)
    (fun z u₁ v₁ u₂ v₂ ↦ (hsf.sample_lower z).lip_hessYY i u₁ v₁ u₂ v₂)
    x₁ y₁ x₂ y₂
    (integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i x₁ y₁)
    (integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i x₂ y₂)

/-- Expected-norm smoothness bound `𝔼[‖∇̂ f_i(x₁, y₁; ξ̄) - ∇̂ f_i(x₂, y₂; ξ̄)‖] ≤ L_K (‖x₁ - x₂‖ +
‖y₁ - y₂‖)` with `L_K = √(L_K²)`. -/
theorem lemma_lip_sg {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hlo : LowerLevelAssumption P.g pm) (hμL : pm.μ_g < pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hsf : StochasticObjAssumption fStoch gStoch pm)
    (i : ι) (x₁ : E) (y₁ : F) (x₂ : E) (y₂ : F) :
    (∫ s, ‖neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₁ y₁ s -
        neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x₂ y₂ s‖
        ∂neumannSampleMeasure (π_f i) (π_g i) K) ≤
      pm.L_K K * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
  have := horacle.prob_f i
  have := horacle.prob_g i
  rw [BilevelParams.L_K_def, BilevelParams.L_K_sq_def]
  exact integral_norm_neumannHypergradEst_sub_le hlo.μ_g_pos hμL
    hlo.L_gxy_nonneg hlo.L_gyy_nonneg
    (fun z x ↦ (hsf.sample_lower z).contDiff_g_snd i x)
    (fun z x ↦ (hsf.sample_lower z).strongConvex_y i x)
    (fun z x y' y'' ↦ (hsf.sample_lower z).lip_gradY_snd i x y' y'')
    (fun ξ u₁ v₁ u₂ v₂ ↦ (hsf.sample_upper ξ).lip_gradX i u₁ v₁ u₂ v₂)
    (fun ξ u₁ v₁ u₂ v₂ ↦ (hsf.sample_upper ξ).lip_gradY i u₁ v₁ u₂ v₂)
    (fun ξ u v ↦ (hsf.sample_upper ξ).bound_gradY i u v)
    (fun z u v ↦ (hsf.sample_lower z).bound_hessXY i u v)
    (fun z u₁ v₁ u₂ v₂ ↦ (hsf.sample_lower z).lip_hessXY i u₁ v₁ u₂ v₂)
    (fun z u₁ v₁ u₂ v₂ ↦ (hsf.sample_lower z).lip_hessYY i u₁ v₁ u₂ v₂)
    x₁ y₁ x₂ y₂
    (integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i x₁ y₁)
    (integrable_neumannHypergradEst_of_oracle horacle pm.L_g K i x₂ y₂)

/-- Exponential bias bound `‖∇̄ f_i(x, y) - 𝔼[∇̂ f_i(x, y; ξ̄_i)]‖ ≤ (C_{g_{xy}} C_{f_y} / μ_g)
(1 - μ_g / L_g)^K`. -/
theorem lemma_bias {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g ≤ pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (i : ι) (x : E) (y : F) :
    ‖surrogateHypergrad (P.f i) (P.g i) x y -
        ∫ s, neumannHypergradEst (fStoch i) (gStoch i) pm.L_g K x y s
          ∂neumannSampleMeasure (π_f i) (π_g i) K‖ ≤
      pm.C_gxy * pm.C_fy / pm.μ_g * (1 - pm.μ_g / pm.L_g) ^ K := by
  have := horacle.prob_f i
  have := horacle.prob_g i
  exact norm_surrogateHypergrad_sub_integral_neumannHypergradEst_le hlo.μ_g_pos hμL x y
    (hlo.contDiff_g_snd i x) (hlo.strongConvex_y i x) (hlo.lip_gradY_snd i x)
    (hup.bound_gradY i x y) (hlo.bound_hessXY i x y)
    (horacle.integrable_gradX_f i x y) (horacle.integrable_gradY_f i x y)
    (horacle.integrable_hessXY_g i x y) (horacle.integrable_hessYY_g i x y)
    (horacle.integral_gradX_f i x y) (horacle.integral_gradY_f i x y)
    (horacle.integral_hessXY_g i x y) (horacle.integral_hessYY_g i x y)

/-- Exponential decay bound on `‖biasVec ... i x y‖`. -/
theorem norm_biasVec_le {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K : ℕ} [NeZero K]
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g ≤ pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (i : ι) (x : E) (y : F) :
    ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i x y‖ ≤
      pm.C_gxy * pm.C_fy / pm.μ_g * (1 - pm.μ_g / pm.L_g) ^ K := by
  rw [biasVec_apply, norm_sub_rev]
  exact lemma_bias hup hlo hμL horacle i x y

/-- Logarithmic Neumann sample count `K ≥ (L_g / μ_g) log(C_{g_{xy}} C_{f_y} T / μ_g)` implies
`‖biasVec ... i x y‖ ≤ 1 / T`. -/
theorem norm_biasVec_le_inv_T {P : DecentralizedBilevelProblem ι E F}
    {π_f : ι → Measure Ξ} {π_g : ι → Measure Ζ}
    {fStoch : ι → Ξ → E → F → ℝ} {gStoch : ι → Ζ → E → F → ℝ}
    {pm : BilevelParams} {K T : ℕ} [NeZero K] (hT : 1 ≤ T)
    (hup : UpperLevelAssumption P.f pm) (hlo : LowerLevelAssumption P.g pm)
    (hμL : pm.μ_g ≤ pm.L_g)
    (horacle : StochasticBilevelOracle P π_f π_g fStoch gStoch)
    (hK : (pm.L_g / pm.μ_g) * Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g) ≤ (K : ℝ))
    (i : ι) (x : E) (y : F) :
    ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i x y‖ ≤ 1 / (T : ℝ) := by
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hT
  have hμ := hlo.μ_g_pos
  have hL : 0 < pm.L_g := hμ.trans_le hμL
  have hbias := norm_biasVec_le (K := K) hup hlo hμL horacle i x y
  rcases eq_or_lt_of_le hup.C_fy_nonneg with hC0 | hCpos
  · rw [← hC0, mul_zero, zero_div, zero_mul] at hbias
    exact hbias.trans (by positivity)
  · have hA_pos : 0 < pm.C_gxy * pm.C_fy / pm.μ_g :=
      div_pos (mul_pos hlo.C_gxy_pos hCpos) hμ
    have hAT_pos : 0 < pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g :=
      div_pos (mul_pos (mul_pos hlo.C_gxy_pos hCpos) hT_pos) hμ
    have hq0 : 0 ≤ 1 - pm.μ_g / pm.L_g := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
    have h1_exp : 1 - pm.μ_g / pm.L_g ≤ Real.exp (-(pm.μ_g / pm.L_g)) := by
      linarith [Real.add_one_le_exp (-(pm.μ_g / pm.L_g))]
    have hpow_exp : (1 - pm.μ_g / pm.L_g) ^ K ≤ Real.exp (-(K : ℝ) * (pm.μ_g / pm.L_g)) := by
      calc (1 - pm.μ_g / pm.L_g) ^ K
          ≤ Real.exp (-(pm.μ_g / pm.L_g)) ^ K := pow_le_pow_left₀ hq0 h1_exp K
        _ = Real.exp (-(K : ℝ) * (pm.μ_g / pm.L_g)) := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hlog_le : Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g) ≤
        (K : ℝ) * (pm.μ_g / pm.L_g) := by
      have hmul := mul_le_mul_of_nonneg_right hK (div_nonneg hμ.le hL.le)
      have hcancel : (pm.L_g / pm.μ_g) *
          Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g) * (pm.μ_g / pm.L_g) =
          Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g) := by
        field_simp [hμ.ne', hL.ne']
      rwa [hcancel] at hmul
    have hexp_le : Real.exp (-(K : ℝ) * (pm.μ_g / pm.L_g)) ≤
        (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g)⁻¹ := by
      calc Real.exp (-(K : ℝ) * (pm.μ_g / pm.L_g))
          ≤ Real.exp (-Real.log (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g)) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g)⁻¹ := by
            rw [Real.exp_neg, Real.exp_log hAT_pos]
    calc ‖biasVec P π_f π_g fStoch gStoch pm.L_g K i x y‖
        ≤ pm.C_gxy * pm.C_fy / pm.μ_g * (1 - pm.μ_g / pm.L_g) ^ K := hbias
      _ ≤ pm.C_gxy * pm.C_fy / pm.μ_g * (pm.C_gxy * pm.C_fy * (T : ℝ) / pm.μ_g)⁻¹ :=
          mul_le_mul_of_nonneg_left (hpow_exp.trans hexp_le) hA_pos.le
      _ = 1 / (T : ℝ) := by field_simp [hμ.ne', hlo.C_gxy_pos.ne', hCpos.ne', hT_pos.ne']

end StochasticLemmas

end SupportingLemmas

/-! ### 3. Strict Positivity and Denominator Safety of Lyapunov and Step-Size Constants -/

section ParameterPositivity

variable {ι E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Strict positivity `0 < L_y`. -/
theorem BilevelParams.L_y_pos {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) : 0 < pm.L_y := by
  rw [BilevelParams.L_y_def, argMinLipConst_apply]
  exact div_pos hlo.C_gxy_pos hlo.μ_g_pos

/-- Strict positivity `0 < L_l` whenever `0 < L_f`. -/
theorem BilevelParams.L_l_pos {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hLf : 0 < pm.L_f) : 0 < pm.L_l := by
  have hμ := hlo.μ_g_pos
  have hc := hlo.C_gxy_pos
  rw [BilevelParams.L_l_def, hypergradLipConst_apply, ← BilevelParams.L_f_def]
  positivity

/-- Strict positivity `0 < L_{μ_g}` whenever `0 < μ_g < L_g`. -/
theorem BilevelParams.L_mu_g_pos {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hμL : pm.μ_g < pm.L_g) : 0 < pm.L_mu_g := by
  have hμ := hlo.μ_g_pos
  have hL : 0 < pm.L_g := hμ.trans hμL
  rw [BilevelParams.L_mu_g_def]
  positivity

/-- Strict positivity `0 < L_K²` whenever `0 < L_f`, `0 < μ_g < L_g`, and `[NeZero K]`. -/
theorem BilevelParams.L_K_sq_pos {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (_hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (K : ℕ) [NeZero K] :
    0 < pm.L_K_sq K := by
  have hμ := hlo.μ_g_pos
  have hsub : 0 < pm.L_g - pm.μ_g := sub_pos.mpr hμL
  have hden : 0 < 2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2 := by nlinarith
  have hKpos : (0 : ℝ) < K := by exact_mod_cast NeZero.pos K
  by_contra hle; push Not at hle
  have hnn : 0 ≤ pm.L_K_sq K := by
    rw [BilevelParams.L_K_sq_def]
    exact neumannLipSqConst_nonneg hμ hμL K
  have hzero : pm.L_K_sq K = 0 := le_antisymm hle hnn
  rw [BilevelParams.L_K_sq_def, neumannLipSqConst_apply] at hzero
  have ht1 : 0 ≤ 2 * pm.L_fx ^ 2 := by positivity
  have ht2 : 0 ≤ 6 * pm.C_gxy ^ 2 * pm.L_fy ^ 2 * (K : ℝ) /
      (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) := by positivity
  have ht3 : 0 ≤ 6 * pm.C_fy ^ 2 * pm.L_gxy ^ 2 * (K : ℝ) /
      (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) := by positivity
  have ht4 : 0 ≤ 6 * pm.C_gxy ^ 2 * pm.C_fy ^ 2 * pm.L_gyy ^ 2 * (K : ℝ) ^ 3 /
      ((pm.L_g - pm.μ_g) ^ 2 * (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2)) := by positivity
  have hz1 : pm.L_fx = 0 := by nlinarith
  have hz2 : pm.L_fy = 0 := by
    have hnum0 : 6 * pm.C_gxy ^ 2 * pm.L_fy ^ 2 * (K : ℝ) = 0 :=
      (div_eq_zero_iff.mp (by linarith)).resolve_right hden.ne'
    have hc2 : 0 < pm.C_gxy ^ 2 := sq_pos_of_pos hlo.C_gxy_pos
    have hfac : 0 < 6 * pm.C_gxy ^ 2 * (K : ℝ) := mul_pos (mul_pos (by norm_num) hc2) hKpos
    have hsq0 : pm.L_fy ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq0
  have hz3 : pm.C_fy * pm.L_gxy = 0 := by
    have hnum0 : 6 * (pm.C_fy * pm.L_gxy) ^ 2 * (K : ℝ) = 0 := by
      have h0 : 6 * pm.C_fy ^ 2 * pm.L_gxy ^ 2 * (K : ℝ) = 0 :=
        (div_eq_zero_iff.mp (by linarith)).resolve_right hden.ne'
      linarith [show 6 * (pm.C_fy * pm.L_gxy) ^ 2 * (K : ℝ) =
        6 * pm.C_fy ^ 2 * pm.L_gxy ^ 2 * (K : ℝ) by ring]
    have hfac : 0 < 6 * (K : ℝ) := mul_pos (by norm_num) hKpos
    have hsq0 : (pm.C_fy * pm.L_gxy) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq0
  have hz4 : pm.C_fy * pm.L_gyy = 0 := by
    have hden4 : 0 < (pm.L_g - pm.μ_g) ^ 2 * (2 * pm.μ_g * pm.L_g - pm.μ_g ^ 2) := by positivity
    have h0 : 6 * pm.C_gxy ^ 2 * (pm.C_fy * pm.L_gyy) ^ 2 * (K : ℝ) ^ 3 = 0 := by
      have h0' : 6 * pm.C_gxy ^ 2 * pm.C_fy ^ 2 * pm.L_gyy ^ 2 * (K : ℝ) ^ 3 = 0 :=
        (div_eq_zero_iff.mp (by linarith)).resolve_right hden4.ne'
      linarith [show 6 * pm.C_gxy ^ 2 * (pm.C_fy * pm.L_gyy) ^ 2 * (K : ℝ) ^ 3 =
        6 * pm.C_gxy ^ 2 * pm.C_fy ^ 2 * pm.L_gyy ^ 2 * (K : ℝ) ^ 3 by ring]
    have hc2 : 0 < pm.C_gxy ^ 2 := sq_pos_of_pos hlo.C_gxy_pos
    have hfac : 0 < 6 * pm.C_gxy ^ 2 * (K : ℝ) ^ 3 :=
      mul_pos (mul_pos (by norm_num) hc2) (pow_pos hKpos 3)
    have hsq0 : (pm.C_fy * pm.L_gyy) ^ 2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hsq0
  have hLf0 : pm.L_f = 0 := by
    rw [BilevelParams.L_f_def, surrogateLipConst_apply, hz1, hz2]
    have hrew : 0 + 0 * pm.C_gxy / pm.μ_g +
        pm.C_fy * (pm.L_gxy / pm.μ_g + pm.L_gyy * pm.C_gxy / pm.μ_g ^ 2) =
        (pm.C_fy * pm.L_gxy) / pm.μ_g +
          (pm.C_fy * pm.L_gyy) * pm.C_gxy / pm.μ_g ^ 2 := by ring
    rw [hrew, hz3, hz4]
    ring
  linarith

/-- Strict positivity `0 < \bar{c}_y`. -/
theorem BilevelParams.cBarY_pos {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hLf : 0 < pm.L_f) {m : ℕ} (hm : 0 < m) :
    0 < pm.cBarY m := by
  have hLy := pm.L_y_pos hlo
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [BilevelParams.cBarY_def, lt_min_iff]
  exact ⟨Real.sqrt_pos.mpr (by positivity), Real.sqrt_pos.mpr (by positivity)⟩

/-- Strict positivity `0 < c_β`. -/
theorem BilevelParams.cBeta_pos {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f)
    {m : ℕ} (hm : 0 < m) :
    0 < pm.cBeta m := by
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hcY := pm.cBarY_pos hlo hLf hm
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [BilevelParams.cBeta_def]
  positivity

/-- Strict positivity `0 < \bar{c}_η`. -/
theorem BilevelParams.cBarEta_pos {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (m K : ℕ) [NeZero K] :
    0 < pm.cBarEta m K := by
  have hLK := pm.L_K_sq_pos hup hlo hμL hLf K
  rw [BilevelParams.cBarEta_def]
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Strict positivity `0 < \bar{c}_γ`. -/
theorem BilevelParams.cBarGamma_pos {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hlo : LowerLevelAssumption g pm) (hμL : pm.μ_g < pm.L_g) (m : ℕ) :
    0 < pm.cBarGamma m := by
  have hL : 0 < pm.L_g := hlo.μ_g_pos.trans hμL
  rw [BilevelParams.cBarGamma_def]
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Strict positivity `0 < \bar{c}_u`. -/
theorem BilevelParams.cBarU_pos {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (m K : ℕ) [NeZero K] :
    0 < pm.cBarU m K := by
  have hLK := pm.L_K_sq_pos hup hlo hμL hLf K
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  rw [BilevelParams.cBarU_def, lt_min_iff]
  exact ⟨by positivity, by positivity⟩

/-- Uniform denominator margin `1 / 2 ≤ 1 - 3 \bar{c}_u \bar{c}_η` in `c_η`. -/
theorem BilevelParams.one_sub_three_cBarU_cBarEta_ge_half
    {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) (m K : ℕ) [NeZero K] :
    1 / 2 ≤ 1 - 3 * pm.cBarU m K * pm.cBarEta m K := by
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hle : pm.cBarU m K ≤ 1 / (6 * pm.cBarEta m K) := by
    rw [BilevelParams.cBarU_def]
    exact min_le_right _ _
  have hmul : 3 * pm.cBarU m K * pm.cBarEta m K ≤ 1 / 2 := by
    calc 3 * pm.cBarU m K * pm.cBarEta m K
        ≤ 3 * (1 / (6 * pm.cBarEta m K)) * pm.cBarEta m K := by gcongr
      _ = 1 / 2 := by field_simp [hcE.ne']; norm_num
  linarith

/-- Strict positivity `0 < c_η`. -/
theorem BilevelParams.cEta_pos {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] :
    0 < pm.cEta m K := by
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hden := pm.one_sub_three_cBarU_cBarEta_ge_half hup hlo hμL hLf m K
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [BilevelParams.cEta_def]
  positivity

/-- Strict positivity `0 < c_γ`. -/
theorem BilevelParams.cGamma_pos {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K] :
    0 < pm.cGamma m K := by
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hcY := pm.cBarY_pos hlo hLf hm
  have hcB := pm.cBeta_pos hlo hμL hLf hm
  have hLK := pm.L_K_sq_pos hup hlo hμL hLf K
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hcG := pm.cBarGamma_pos hlo hμL m
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  rw [BilevelParams.cGamma_def]
  positivity

/-- Strict positivity `0 < alphaMax` whenever `0 < L_f`, `0 < μ_g < L_g`, `0 < m`, `[NeZero K]`,
and `lam < 1`. -/
theorem BilevelParams.alphaMax_pos {f : ι → E → F → ℝ} {g : ι → E → F → ℝ} {pm : BilevelParams}
    (hup : UpperLevelAssumption f pm) (hlo : LowerLevelAssumption g pm)
    (hμL : pm.μ_g < pm.L_g) (hLf : 0 < pm.L_f) {m : ℕ} (hm : 0 < m) (K : ℕ) [NeZero K]
    {lam : ℝ} (hlam : lam < 1) :
    0 < pm.alphaMax m K lam := by
  have hμ := hlo.μ_g_pos
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < pm.L_g := hμ.trans hμL
  have hLy := pm.L_y_pos hlo
  have hLl := pm.L_l_pos hlo hLf
  have hLmu := pm.L_mu_g_pos hlo hμL
  have hLK := pm.L_K_sq_pos hup hlo hμL hLf K
  have hcY := pm.cBarY_pos hlo hLf hm
  have hcB := pm.cBeta_pos hlo hμL hLf hm
  have hcE := pm.cBarEta_pos hup hlo hμL hLf m K
  have hcG := pm.cBarGamma_pos hlo hμL m
  have hcU := pm.cBarU_pos hup hlo hμL hLf m K
  have hcEta := pm.cEta_pos hup hlo hμL hLf hm K
  have hcGam := pm.cGamma_pos hup hlo hμL hLf hm K
  rw [BilevelParams.alphaMax_def]
  repeat' refine lt_min ?_ ?_
  · exact Real.sqrt_pos.mpr (by positivity)
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · positivity
  · exact Real.sqrt_pos.mpr (by positivity)
  · positivity
  · exact div_pos (mul_pos hcY h1lam) (by positivity)
  · positivity
  · exact div_pos one_pos (Real.sqrt_pos.mpr hcEta)
  · exact div_pos one_pos (Real.sqrt_pos.mpr hcGam)
  · exact div_pos one_pos (mul_pos hcB (add_pos hμ hL))

end ParameterPositivity

end Papers.arxiv_2212_02376
