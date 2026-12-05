/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Taghvaei, Bamdad Hosseini, "An
   Optimal Transport Formulation of Bayes' Law for Nonlinear Filtering Algorithms",
   arXiv:2203.11869, https://arxiv.org/abs/2203.11869. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2203_11869.Defs
public import Papers.arxiv_2203_11869.FPFTaylor
public import Papers.arxiv_2203_11869.MeasurableSelection

import PaperLib.Analysis.Calculus.CubicTaylor
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Papers.arxiv_2203_11869.EnKF
import Papers.arxiv_2203_11869.FPF
import Papers.arxiv_2203_11869.FPFConjugate
import Papers.arxiv_2203_11869.ICNNAndEmpirical
import Papers.arxiv_2203_11869.VariationalBayes
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability

/-!
# Counterexamples for Compiled Source Discrepancies (`arXiv:2203.11869v2`)

Self-contained, genuine-carrier counterexamples and sharpness examples under standard Lean axioms
for `main.tex` (`arXiv:2203.11869v2`):

1. **Section 2 (`eq:OT-f`, lines 280–281, 292–311, 314–324) — Real-valuedness, support &
   sharpness**: `arXiv:2203.11869v2` removed the `v1` uniqueness claim (and per-`y` bounded
   variance / `≪ Leb`), so `real_convex_brenier_nonexistence_counterexample` remains a direct
   counterexample to `v2`'s literal real-valued `∀ y ∈ ℝ^m` claim without `volume ≪ P_X`
   (`P_X = Unif([-1, 1])` pushing to `𝒩(0, 1)` admits no globally finite real-valued convex
   potential). Meanwhile, `dual_minimizer_nonunique_counterexample` (`erratumPotentialOne` vs.
   `erratumPotentialTwo`) and `normalized_dual_minimizer_nonunique_of_disconnected_counterexample`
   (`P_X = (1 / 2) Unif([-2, -1]) + (1 / 2) Unif([1, 2])`) are retained as sharpness examples
   showing why mean-zero `y`-normalization and `volume ≪ P_X` are needed for uniqueness
   (`eq_of_isMKDualMinimizer_of_integral_eq_zero`).
2. **Section 3 (`sec:computational`, lines 348–353) — V-statistic finite-sample bias**:
   `empiricalDualObj_biased_vs_uStatDualObj` gives `𝔼[empiricalDualObj] = 1 / 2 ≠ 0` vs.
   `𝔼[uStatDualObj] = 0` for `N = 2` coupled standard normal pairs and `f x y = x * y`.
3. **Section 3.1 (`sec:EnKF`, `eq:J-FQ`, `prop:quadratic`, lines 401, 420–434, 437) — Bias sign &
   covariance**: `enkfQuadObj_bias_sign_counterexample` evaluates `enkfQuadObj` at `bTilde = 1`
   (`1`) vs. `b - A mx - K my = -1` (`3`); `v2` changed `Σ.PosDef` to `Σ_X.PosDef`
   (`covX.PosDef`), which is still insufficient: `enkf_uncentered_vs_centered_cov_counterexample`
   exhibits `Σ = 1` (`PosDef`) and `covX = 1` (`PosDef`) with singular `covY = 0` and non-unique
   gain `K`, while `enkf_schur_degenerate_counterexample` exhibits `covX = 1` (`PosDef`) and
   `covY = 1` (`PosDef`) with degenerate Schur complement `covX - covXY * covY⁻¹ * covXYᵀ = 0`
   (`optimalEnkFA = 0`, non-`PosDef`, and `0 < enkfQuadObj` with infimum `0` unattained).
4. **Section 4 (`prop:FPF`, `eq:J-FPF`, lines 585–600, 606) — Constant term & general drift**:
   `fpfPotential_constant_term_counterexample` shows
   `mkDualObj ... (fpfPotential 0 0 dt) = 1 ≠ 1 / 2` for `X ~ N(0, 1)`;
   `fpfGeneralDriftTarget_ne_fpfDriftTarget_counterexample` shows
   `fpfGeneralDriftTarget p h ϕ 1 1 = 0 ≠ -1 = fpfDriftTarget P_X h ϕ 1 1` for `ϕ x = 2 * x`.
5. **Appendix B (`prop:FPF`, lines 708–716) — Fourth-order conjugate expansion**:
   `fpfAppendixConjugate4_missing_thirdDeriv_counterexample` shows that `fpfConjugatePoly4`
   at `ϕ = Real.sin`, `ψ = 0`, `x = 0`, `dt = 0` equals `(1 / 2) * y ^ 2 - (1 / 6) * y ^ 4`
   rather than `(1 / 2) * y ^ 2`, leaving a `(1 / 12) * y ^ 4` lower bound on the error for
   small `y ≠ 0`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix MatrixOrder Gradient Topology

namespace Papers.arxiv_2203_11869

/-! ### Shared Standard Gaussian Moment Helpers -/

section GaussianHelpers

private lemma integral_sq_stdGaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_one] using hvar

private lemma integrable_sq_stdGaussianReal :
    Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
  have hsq : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).norm.integrable_sq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

private lemma hasLaw_fst_prodStdGaussian :
    HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩

private lemma hasLaw_snd_prodStdGaussian :
    HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩

private lemma integrable_fst_half_sq :
    Integrable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  hasLaw_fst_prodStdGaussian.integrable_comp
    (integrable_sq_stdGaussianReal.const_mul (1 / 2 : ℝ))

private lemma integrable_snd_id :
    Integrable (fun p : ℝ × ℝ ↦ p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  hasLaw_snd_prodStdGaussian.integrable_comp
    ((memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two)

private lemma integral_fst_half_sq :
    ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * p.1 ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 / 2 := by
  have hcomp : ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * p.1 ^ 2
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ x : ℝ, (1 / 2 : ℝ) * x ^ 2 ∂(gaussianReal 0 1) := by
    simpa only [Function.comp_def] using hasLaw_fst_prodStdGaussian.integral_comp
      (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (by fun_prop)
  rw [hcomp, integral_const_mul, integral_sq_stdGaussianReal, mul_one]

private lemma integral_snd_id :
    ∫ p : ℝ × ℝ, p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  have hcomp : ∫ p : ℝ × ℝ, p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      ∫ y : ℝ, y ∂(gaussianReal 0 1) := by
    simpa only [Function.comp_def, id_eq] using
      hasLaw_snd_prodStdGaussian.integral_comp (f := id) (by fun_prop)
  rw [hcomp, integral_id_gaussianReal]

end GaussianHelpers

/-! ### 1. Section 2 (`eq:OT-f`): Non-Uniqueness of Dual Potentials -/

section DualNonUniqueness

/-- First quadratic dual potential `f₁(x, y) = (1 / 2) * x ^ 2`. -/
@[expose] def erratumPotentialOne (x _y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2

/-- Definitional unfolding of `erratumPotentialOne`. -/
theorem erratumPotentialOne_def :
    erratumPotentialOne = fun x _y : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 := rfl

/-- Pointwise evaluation of `erratumPotentialOne`. -/
@[simp, grind =]
theorem erratumPotentialOne_apply (x y : ℝ) :
    erratumPotentialOne x y = (1 / 2 : ℝ) * x ^ 2 := rfl

/-- Second quadratic dual potential `f₂(x, y) = (1 / 2) * x ^ 2 + y`, differing from
`erratumPotentialOne` by a `y`-dependent additive constant. -/
@[expose] def erratumPotentialTwo (x y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * x ^ 2 + y

/-- Definitional unfolding of `erratumPotentialTwo`. -/
theorem erratumPotentialTwo_def :
    erratumPotentialTwo = fun x y : ℝ ↦ (1 / 2 : ℝ) * x ^ 2 + y := rfl

/-- Pointwise evaluation of `erratumPotentialTwo`. -/
@[simp, grind =]
theorem erratumPotentialTwo_apply (x y : ℝ) :
    erratumPotentialTwo x y = (1 / 2 : ℝ) * x ^ 2 + y := rfl

private lemma convexOn_half_sq :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hdiff :
      a * ((1 / 2 : ℝ) * x₁ ^ 2) + b * ((1 / 2 : ℝ) * x₂ ^ 2) -
        (1 / 2 : ℝ) * (a • x₁ + b • x₂) ^ 2 =
      (1 / 2 : ℝ) * (a * b) * (x₁ - x₂) ^ 2 := by
    simp only [smul_eq_mul]
    rw [show a = 1 - b by linarith]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (a * b) * (x₁ - x₂) ^ 2 := by positivity
  simp only [smul_eq_mul] at hdiff ⊢
  linarith

private lemma realPartialFenchelConjugate_erratumPotentialOne (x y : ℝ) :
    realPartialFenchelConjugate erratumPotentialOne x y =
      (((1 / 2 : ℝ) * x ^ 2 : ℝ) : EReal) := by
  have hsq (z : ℝ) :
      ⟪z, x⟫ - erratumPotentialOne z y =
        (1 / 2 : ℝ) * x ^ 2 - (1 / 2 : ℝ) * (z - x) ^ 2 := by
    simp only [erratumPotentialOne_apply, RCLike.inner_apply, conj_trivial]
    ring
  rw [realPartialFenchelConjugate_def]
  apply le_antisymm
  · refine TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ ?_
    rw [innerₗ_apply_apply, ← EReal.coe_sub, EReal.coe_le_coe_iff, hsq z]
    have hnn : 0 ≤ (1 / 2 : ℝ) * (z - x) ^ 2 := by positivity
    linarith
  · have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
      (fun z ↦ (erratumPotentialOne z y : EReal)) x x
    simpa only [innerₗ_apply_apply, ← EReal.coe_sub, hsq x, sub_self, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, sub_zero] using hle

private lemma realPartialFenchelConjugate_erratumPotentialTwo (x y : ℝ) :
    realPartialFenchelConjugate erratumPotentialTwo x y =
      (((1 / 2 : ℝ) * x ^ 2 - y : ℝ) : EReal) := by
  have hfun : (fun z : ℝ ↦ (erratumPotentialTwo z y : EReal)) =
      fun z : ℝ ↦ (erratumPotentialOne z y : EReal) + (y : EReal) := by
    ext z
    simp [erratumPotentialTwo_apply, erratumPotentialOne_apply, EReal.coe_add]
  rw [realPartialFenchelConjugate_def, hfun, TauCeti.fenchelConjugate_add_const,
    ← realPartialFenchelConjugate_def, realPartialFenchelConjugate_erratumPotentialOne,
    ← EReal.coe_sub]

/-- `erratumPotentialOne` is an admissible dual potential for `gaussianReal 0 1`. -/
theorem isDualPotential_erratumPotentialOne :
    IsDualPotential (gaussianReal 0 1) erratumPotentialOne :=
  ⟨(by simp only [erratumPotentialOne_apply]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ erratumPotentialOne p.1 p.2).measurable,
    fun _ ↦ convexOn_half_sq, fun _ ↦ integrable_sq_stdGaussianReal.const_mul (1 / 2 : ℝ)⟩

/-- `erratumPotentialTwo` is an admissible dual potential for `gaussianReal 0 1`. -/
theorem isDualPotential_erratumPotentialTwo :
    IsDualPotential (gaussianReal 0 1) erratumPotentialTwo :=
  ⟨(by simp only [erratumPotentialTwo_apply]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ erratumPotentialTwo p.1 p.2).measurable,
    fun y ↦ convexOn_half_sq.add (convexOn_const y convex_univ),
    fun y ↦ (integrable_sq_stdGaussianReal.const_mul (1 / 2 : ℝ)).add (integrable_const y)⟩

/-- `erratumPotentialOne` satisfies `IsDualIntegrable` under the product standard normal
coupling `P_XY = (gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem isDualIntegrable_erratumPotentialOne :
    IsDualIntegrable (gaussianReal 0 1) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) erratumPotentialOne :=
  ⟨integrable_fst_half_sq,
    Eventually.of_forall fun p ↦ by
      rw [realPartialFenchelConjugate_erratumPotentialOne]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
    by simpa only [realPartialFenchelConjugate_erratumPotentialOne, EReal.toReal_coe] using
      integrable_fst_half_sq⟩

/-- `erratumPotentialTwo` satisfies `IsDualIntegrable` under the product standard normal
coupling `P_XY = (gaussianReal 0 1).prod (gaussianReal 0 1)`. -/
theorem isDualIntegrable_erratumPotentialTwo :
    IsDualIntegrable (gaussianReal 0 1) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) erratumPotentialTwo :=
  ⟨integrable_fst_half_sq.add integrable_snd_id,
    Eventually.of_forall fun p ↦ by
      rw [realPartialFenchelConjugate_erratumPotentialTwo]
      exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
    by simp_rw [realPartialFenchelConjugate_erratumPotentialTwo, EReal.toReal_coe]
       exact integrable_fst_half_sq.sub integrable_snd_id⟩

/-- Both `erratumPotentialOne` and `erratumPotentialTwo` evaluate to `1` under `mkDualObj` for
independent standard normal variables. -/
theorem mkDualObj_erratumPotentialOne_and_two :
    mkDualObj (gaussianReal 0 1) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) erratumPotentialOne = 1 ∧
    mkDualObj (gaussianReal 0 1) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) erratumPotentialTwo = 1 := by
  constructor
  · simp only [mkDualObj_def, erratumPotentialOne_apply,
      realPartialFenchelConjugate_erratumPotentialOne, EReal.toReal_coe, integral_fst_half_sq]
    norm_num
  · simp only [mkDualObj_def, erratumPotentialTwo_apply,
      realPartialFenchelConjugate_erratumPotentialTwo, EReal.toReal_coe]
    rw [integral_add integrable_fst_half_sq integrable_snd_id,
      integral_sub integrable_fst_half_sq integrable_snd_id,
      integral_fst_half_sq, integral_snd_id]
    norm_num

private lemma one_le_mkDualObj_of_indepStdGaussian {g : ℝ → ℝ → ℝ}
    (hg_int : IsDualIntegrable (gaussianReal 0 1) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) g) :
    1 ≤ mkDualObj (gaussianReal 0 1) (gaussianReal 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) g := by
  obtain ⟨hg_f, hg_fin, hg_conj⟩ := hg_int
  have hfy : (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ≤ᶠ[ae ((gaussianReal 0 1).prod (gaussianReal 0 1))]
      fun p : ℝ × ℝ ↦ g p.1 p.2 + (realPartialFenchelConjugate g p.1 p.2).toReal := by
    filter_upwards [hg_fin] with p hp
    have hle := TauCeti.le_toReal_add_toReal_fenchelConjugate (innerₗ ℝ)
      (f := fun z : ℝ ↦ (g z p.2 : EReal)) (x := p.1) (y := p.1)
      (EReal.coe_ne_top _) hp.1
    rw [innerₗ_apply_apply, EReal.toReal_coe, RCLike.inner_apply, conj_trivial, ← sq] at hle
    simpa only [realPartialFenchelConjugate_def] using hle
  have hint_sq : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hasLaw_fst_prodStdGaussian.integrable_comp integrable_sq_stdGaussianReal
  have hval_sq :
      ∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 := by
    have hcomp : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
        ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) := by
      simpa only [Function.comp_def] using
        hasLaw_fst_prodStdGaussian.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    rw [hcomp, integral_sq_stdGaussianReal]
  rw [mkDualObj_def, ← integral_add hg_f hg_conj]
  calc (1 : ℝ) = ∫ p : ℝ × ℝ, p.1 ^ 2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        hval_sq.symm
    _ ≤ ∫ p : ℝ × ℝ, (g p.1 p.2 + (realPartialFenchelConjugate g p.1 p.2).toReal)
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        integral_mono_ae hint_sq (hg_f.add hg_conj) hfy

private lemma gradient_half_sq_add_const (c x : ℝ) :
    gradient (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 + c) x = x := by
  have hderiv : HasGradientAt (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + c) x x := by
    simpa only [one_smul] using TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) c x
  exact (hderiv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    simp [Real.norm_eq_abs])).gradient

/-- Sharpness example for Section 2 (`eq:OT-f`, `main.tex` lines 292–311, `arXiv:2203.11869v2`,
noting `v2` dropped `v1`'s uniqueness claim): without `y`-dependent mean-zero normalization, for
independent standard normal variables, `erratumPotentialOne` and `erratumPotentialTwo` are distinct
(not even `P_XY`-a.e. equal) global minimizers of `mkDualObj` whose gradients `x ↦ x` both push
`P_X` to the conditional posterior `P_{X|Y=y} = P_X`. -/
theorem dual_minimizer_nonunique_counterexample :
    let P_X := gaussianReal 0 1
    let P_Y := gaussianReal 0 1
    let P_XY := P_X.prod P_Y
    IsMKDualMinimizer P_X P_Y P_XY erratumPotentialOne ∧
    IsMKDualMinimizer P_X P_Y P_XY erratumPotentialTwo ∧
    (∀ y : ℝ,
      HasLaw (fun x ↦ gradient (fun z ↦ erratumPotentialOne z y) x) P_X P_X ∧
      HasLaw (fun x ↦ gradient (fun z ↦ erratumPotentialTwo z y) x) P_X P_X) ∧
    erratumPotentialOne ≠ erratumPotentialTwo ∧
    ¬ (Function.uncurry erratumPotentialOne =ᵐ[P_XY] Function.uncurry erratumPotentialTwo) := by
  intro P_X P_Y P_XY
  obtain ⟨hv1, hv2⟩ := mkDualObj_erratumPotentialOne_and_two
  refine ⟨⟨isDualPotential_erratumPotentialOne, isDualIntegrable_erratumPotentialOne,
      fun g _ hg_int ↦ ?_⟩,
    ⟨isDualPotential_erratumPotentialTwo, isDualIntegrable_erratumPotentialTwo,
      fun g _ hg_int ↦ ?_⟩,
    fun y ↦ ?_, ?_, ?_⟩
  · dsimp only [P_X, P_Y, P_XY] at hg_int ⊢
    linarith [one_le_mkDualObj_of_indepStdGaussian hg_int]
  · dsimp only [P_X, P_Y, P_XY] at hg_int ⊢
    linarith [one_le_mkDualObj_of_indepStdGaussian hg_int]
  · have hg1 : (fun x ↦ gradient (fun z ↦ erratumPotentialOne z y) x) = id := by
      ext x
      simpa only [erratumPotentialOne_apply, add_zero, id_eq] using gradient_half_sq_add_const 0 x
    have hg2 : (fun x ↦ gradient (fun z ↦ erratumPotentialTwo z y) x) = id := by
      ext x
      exact gradient_half_sq_add_const y x
    rw [hg1, hg2]
    exact ⟨⟨measurable_id.aemeasurable, Measure.map_id⟩,
      ⟨measurable_id.aemeasurable, Measure.map_id⟩⟩
  · intro h
    have h01 := congrFun (congrFun h 0) 1
    simp [erratumPotentialOne_apply, erratumPotentialTwo_apply] at h01
  · intro hae
    have hy0 : (fun p : ℝ × ℝ ↦ p.2) =ᵐ[P_XY] 0 := by
      filter_upwards [hae] with p hp
      simp only [Function.uncurry, erratumPotentialOne_apply,
        erratumPotentialTwo_apply, Pi.zero_apply] at hp ⊢
      linarith
    have hvar_eq : Var[fun p : ℝ × ℝ ↦ p.2; P_XY] = Var[0; P_XY] := variance_congr hy0
    have hvar_snd : Var[fun p : ℝ × ℝ ↦ p.2; P_XY] = 1 := by
      have hmp := MeasureTheory.measurePreserving_snd (μ := P_X) (ν := P_Y)
      have hmap_var := variance_id_map (μ := P_XY) (X := Prod.snd) measurable_snd.aemeasurable
      rw [hmp.map_eq, variance_id_gaussianReal, NNReal.coe_one] at hmap_var
      exact hmap_var.symm
    rw [hvar_snd, variance_zero] at hvar_eq
    norm_num at hvar_eq

/-- Markov kernel equal to `gaussianReal 0 1` at `y = 0` and `P_X` for `y ≠ 0`, which
disintegrates `P_X.prod (gaussianReal 0 1)` (`HasCondDistrib`) while placing a full-support
Gaussian fiber at `y = 0`. -/
@[expose] def erratumPiecewiseKernel (P_X : Measure ℝ) : Kernel ℝ ℝ :=
  let _ : DecidablePred (fun y : ℝ ↦ y ∈ ({0} : Set ℝ)) := Classical.decPred _
  Kernel.piecewise (measurableSet_singleton (0 : ℝ))
    (Kernel.const ℝ (gaussianReal 0 1)) (Kernel.const ℝ P_X)

/-- Definitional unfolding of `erratumPiecewiseKernel`. -/
theorem erratumPiecewiseKernel_def (P_X : Measure ℝ) :
    erratumPiecewiseKernel P_X =
      let _ : DecidablePred (fun y : ℝ ↦ y ∈ ({0} : Set ℝ)) := Classical.decPred _
      Kernel.piecewise (measurableSet_singleton (0 : ℝ))
        (Kernel.const ℝ (gaussianReal 0 1)) (Kernel.const ℝ P_X) := rfl

/-- Evaluation of `erratumPiecewiseKernel` at `y = 0`. -/
@[simp, grind =]
theorem erratumPiecewiseKernel_zero (P_X : Measure ℝ) :
    erratumPiecewiseKernel P_X 0 = gaussianReal 0 1 := by
  classical
  simp [erratumPiecewiseKernel_def, Kernel.piecewise_apply]

/-- Evaluation of `erratumPiecewiseKernel` away from `y = 0`. -/
@[simp, grind =]
theorem erratumPiecewiseKernel_of_ne_zero (P_X : Measure ℝ) {y : ℝ} (hy : y ≠ 0) :
    erratumPiecewiseKernel P_X y = P_X := by
  classical
  simp [erratumPiecewiseKernel_def, Kernel.piecewise_apply, hy]

/-- Counterexample showing necessity of full support `volume ≪ P_X` for everywhere-finite
real-valued convex Brenier potentials (`main.tex` lines 280–281, 292–311, `arXiv:2203.11869v2`):
for the Lebesgue-a.c., finite-variance prior `P_X = Unif([-1, 1])`, `P_Y = 𝒩(0, 1)`,
`P_XY = P_X ⊗ P_Y`, and `κ = erratumPiecewiseKernel P_X` (satisfying `κ y ≪ volume`,
`MemLp id 2 (κ y)`, and `HasCondDistrib Prod.fst Prod.snd κ P_XY`), no globally convex
`φ : ℝ → ℝ` has `∇ φ` pushing `P_X` to `κ 0 = 𝒩(0, 1)`. -/
theorem real_convex_brenier_nonexistence_counterexample :
    let P_X : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • ((volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1))
    let P_Y : Measure ℝ := gaussianReal 0 1
    let P_XY : Measure (ℝ × ℝ) := P_X.prod P_Y
    let κ : Kernel ℝ ℝ := erratumPiecewiseKernel P_X
    IsProbabilityMeasure P_X ∧
    IsProbabilityMeasure P_Y ∧
    IsMarkovKernel κ ∧
    P_X ≪ (volume : Measure ℝ) ∧
    MemLp (id : ℝ → ℝ) 2 P_X ∧
    HasLaw Prod.fst P_X P_XY ∧
    HasLaw Prod.snd P_Y P_XY ∧
    (∀ y : ℝ, κ y ≪ (volume : Measure ℝ)) ∧
    (∀ y : ℝ, MemLp (id : ℝ → ℝ) 2 (κ y)) ∧
    HasCondDistrib Prod.fst Prod.snd κ P_XY ∧
    (¬ ∃ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ ∧
      HasLaw (gradient φ) (gaussianReal 0 1) P_X) ∧
    (¬ ∃ fBar : ℝ → ℝ → ℝ,
      (∀ y : ℝ, ConvexOn ℝ Set.univ (fun x ↦ fBar x y)) ∧
      (∀ y : ℝ, HasLaw (fun x ↦ gradient (fun z ↦ fBar z y) x) (κ y) P_X)) := by
  intro P_X P_Y P_XY κ
  have hPX_prob : IsProbabilityMeasure P_X := ⟨by
    simp only [P_X, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num [show (1 : ℝ) - (-1 : ℝ) = 2 by ring]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hPY_prob : IsProbabilityMeasure P_Y := inferInstance
  have hκ_markov : IsMarkovKernel κ := ⟨fun y ↦ by
    by_cases hy : y = 0
    · simpa only [κ, hy, erratumPiecewiseKernel_zero] using hPY_prob
    · simpa only [κ, erratumPiecewiseKernel_of_ne_zero P_X hy] using hPX_prob⟩
  have hPX_ac : P_X ≪ (volume : Measure ℝ) := by
    intro s hs
    simp only [P_X, smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply' measurableSet_Icc,
      measure_mono_null Set.inter_subset_left hs, mul_zero]
  have hPX_ae_Ioo : ∀ᵐ x ∂P_X, x ∈ Set.Ioo (-1 : ℝ) 1 := by
    dsimp only [P_X]
    rw [ae_iff, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
    have hsub : {x : ℝ | x ∉ Set.Ioo (-1 : ℝ) 1} ∩ Set.Icc (-1 : ℝ) 1 ⊆ {(-1 : ℝ), (1 : ℝ)} := by
      intro x ⟨hx_not, hx_le, hx_ge⟩
      by_cases h1 : x = -1
      · exact Or.inl h1
      · by_cases h2 : x = 1
        · exact Or.inr h2
        · exact False.elim (hx_not ⟨lt_of_le_of_ne hx_le (Ne.symm h1),
            lt_of_le_of_ne hx_ge h2⟩)
    have hvol0 : (volume : Measure ℝ) ({(-1 : ℝ), (1 : ℝ)}) = 0 :=
      Set.Finite.measure_zero (by simp) volume
    rw [measure_mono_null hsub hvol0, mul_zero]
  have hPX_2 : MemLp (id : ℝ → ℝ) 2 P_X := by
    refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
    filter_upwards [hPX_ae_Ioo] with x hx
    exact abs_le.mpr ⟨hx.1.le, hx.2.le⟩
  have hX_law : HasLaw Prod.fst P_X P_XY := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hY_law : HasLaw Prod.snd P_Y P_XY := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hκ_ac : ∀ y : ℝ, κ y ≪ (volume : Measure ℝ) := fun y ↦ by
    dsimp only [κ]
    by_cases hy : y = 0
    · rw [hy, erratumPiecewiseKernel_zero]
      exact gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero
    · rw [erratumPiecewiseKernel_of_ne_zero P_X hy]
      exact hPX_ac
  have hκ_2 : ∀ y : ℝ, MemLp (id : ℝ → ℝ) 2 (κ y) := fun y ↦ by
    dsimp only [κ]
    by_cases hy : y = 0
    · rw [hy, erratumPiecewiseKernel_zero]
      exact memLp_id_gaussianReal (μ := 0) (v := 1) 2
    · rw [erratumPiecewiseKernel_of_ne_zero P_X hy]
      exact hPX_2
  have hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY := by
    have hκ_ae : κ =ᵐ[P_Y] Kernel.const ℝ P_X := by
      have h0 : P_Y ({(0 : ℝ)} : Set ℝ) = 0 :=
        gaussianReal_absolutelyContinuous 0 (v := 1) one_ne_zero (measure_singleton 0)
      have hset : {y : ℝ | ¬ y ≠ 0} = {(0 : ℝ)} := by ext y; simp
      filter_upwards [ae_iff.mpr (by rw [hset]; exact h0)] with y hy
      exact erratumPiecewiseKernel_of_ne_zero P_X hy
    refine ⟨measurable_swap.aemeasurable, ?_⟩
    change P_XY.map Prod.swap = (P_XY.map Prod.snd) ⊗ₘ κ
    dsimp only [P_XY]
    rw [Measure.prod_swap, show (P_X.prod P_Y).map Prod.snd = P_Y from Measure.snd_prod,
      Measure.compProd_congr hκ_ae, Measure.compProd_const]
  have hno_phi : ¬ ∃ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ ∧
      HasLaw (gradient φ) (gaussianReal 0 1) P_X := by
    rintro ⟨φ, hconv, hlaw⟩
    set M : ℝ := φ 2 - φ 1 + 1
    have hgrad_lt : ∀ᵐ x ∂P_X, gradient φ x < M := by
      filter_upwards [hPX_ae_Ioo, ae_differentiableAt_of_convexOn hPX_ac hconv]
        with x hx hdiff
      have h2x : 0 < (2 : ℝ) - x := by linarith [hx.2]
      have htan : gradient φ x * (2 - x) ≤ φ 2 - φ x := by
        simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using
          hconv.inner_gradient_sub_le hdiff 2
      have hconv_pt := hconv.2
      have hsec := @hconv_pt x (Set.mem_univ _) 2 (Set.mem_univ _)
        (1 / (2 - x)) ((1 - x) / (2 - x))
        (by positivity) (div_nonneg (by linarith [hx.2]) h2x.le)
        (by field_simp [h2x.ne']; ring)
      have hcomb : (1 / (2 - x)) • x + ((1 - x) / (2 - x)) • (2 : ℝ) = 1 := by
        simp only [smul_eq_mul]; field_simp [h2x.ne']; ring
      rw [hcomb, smul_eq_mul, smul_eq_mul] at hsec
      have hdiff_bound : φ 2 - φ x ≤ (2 - x) * (φ 2 - φ 1) := by
        have hmul := mul_le_mul_of_nonneg_left hsec h2x.le
        field_simp [h2x.ne'] at hmul
        linarith
      have hle_slope : (2 - x) * gradient φ x ≤ (2 - x) * (φ 2 - φ 1) := by linarith
      have hle_fin : gradient φ x ≤ φ 2 - φ 1 := by nlinarith
      linarith
    have hmap0 : (gaussianReal 0 1) (Set.Ioi M) = 0 := by
      rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ioi]
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hgrad_lt)
      exact not_lt.mpr (le_of_lt hx)
    have hvol_ne : (volume : Measure ℝ) (Set.Ioi M) ≠ 0 :=
      isOpen_Ioi.measure_ne_zero volume Set.nonempty_Ioi
    exact hvol_ne (gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero hmap0)
  have hno_fBar : ¬ ∃ fBar : ℝ → ℝ → ℝ,
      (∀ y : ℝ, ConvexOn ℝ Set.univ (fun x ↦ fBar x y)) ∧
      (∀ y : ℝ, HasLaw (fun x ↦ gradient (fun z ↦ fBar z y) x) (κ y) P_X) := by
    rintro ⟨fBar, hconv, hlaw⟩
    refine hno_phi ⟨fun x ↦ fBar x 0, hconv 0, ?_⟩
    simpa only [κ, erratumPiecewiseKernel_zero] using hlaw 0
  exact ⟨hPX_prob, hPY_prob, hκ_markov, hPX_ac, hPX_2, hX_law, hY_law, hκ_ac, hκ_2, hcond,
    hno_phi, hno_fBar⟩

/-- Globally convex potential matching `(1 / 2) * x ^ 2 + 1 / 2` on `(-∞, -1]` and
`(1 / 2) * x ^ 2 + 5 / 2` on `[1, +∞)`, interpolated linearly by `x + 2` across `[-1, 1]`. -/
@[expose] def erratumDisconnectedPotential (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (max (-x - 1) 0) ^ 2 + (1 / 2 : ℝ) * (max (x - 1) 0) ^ 2 - x +
    2 * max (x + 1) 0

/-- Definitional unfolding of `erratumDisconnectedPotential`. -/
theorem erratumDisconnectedPotential_def :
    erratumDisconnectedPotential = fun x : ℝ ↦
      (1 / 2 : ℝ) * (max (-x - 1) 0) ^ 2 + (1 / 2 : ℝ) * (max (x - 1) 0) ^ 2 - x +
        2 * max (x + 1) 0 := rfl

/-- Pointwise evaluation of `erratumDisconnectedPotential`. -/
@[simp, grind =]
theorem erratumDisconnectedPotential_apply (x : ℝ) :
    erratumDisconnectedPotential x =
      (1 / 2 : ℝ) * (max (-x - 1) 0) ^ 2 + (1 / 2 : ℝ) * (max (x - 1) 0) ^ 2 - x +
        2 * max (x + 1) 0 := rfl

private lemma convexOn_half_sq_posPart :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (1 / 2 : ℝ) * (max t 0) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have h0 : 0 ≤ max (a * x + b * y) 0 := le_max_right _ _
  have hle : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 :=
    max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (by positivity)
  have hsq1 : (max (a * x + b * y) 0) ^ 2 ≤ (a * max x 0 + b * max y 0) ^ 2 := by
    nlinarith
  have hsq2 : (a * max x 0 + b * max y 0) ^ 2 ≤
      a * (max x 0) ^ 2 + b * (max y 0) ^ 2 := by
    have hdiff : a * (max x 0) ^ 2 + b * (max y 0) ^ 2 -
        (a * max x 0 + b * max y 0) ^ 2 = a * b * (max x 0 - max y 0) ^ 2 := by
      rw [show a = 1 - b by linarith]; ring
    have hnn : 0 ≤ a * b * (max x 0 - max y 0) ^ 2 := by positivity
    linarith
  linarith

private lemma convexOn_comp_affine {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (m c : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ g (m * x + c)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only
  simp only [smul_eq_mul]
  have hlin : m * (a * x + b * y) + c = a * (m * x + c) + b * (m * y + c) := by
    rw [show a = 1 - b by linarith]; ring
  rw [hlin]
  simpa only [smul_eq_mul] using hg.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

private lemma convexOn_erratumDisconnectedPotential :
    ConvexOn ℝ Set.univ erratumDisconnectedPotential := by
  have h1 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2 : ℝ) * (max (-x - 1) 0) ^ 2) := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      convexOn_comp_affine convexOn_half_sq_posPart (-1) (-1)
  have h2 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ (1 / 2 : ℝ) * (max (x - 1) 0) ^ 2) := by
    simpa only [one_mul, ← sub_eq_add_neg] using
      convexOn_comp_affine convexOn_half_sq_posPart 1 (-1)
  have h3 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -x) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]; linarith
  have h4 : ConvexOn ℝ Set.univ (fun x : ℝ ↦ 2 * max (x + 1) 0) := by
    have hmax : ConvexOn ℝ Set.univ (fun t : ℝ ↦ max t 0) :=
      ConvexOn.sup (convexOn_id convex_univ) (convexOn_const 0 convex_univ)
    simpa only [one_mul, smul_eq_mul] using
      (convexOn_comp_affine hmax 1 1).smul (by norm_num : (0 : ℝ) ≤ 2)
  have hsum := ((h1.add h2).add h3).add h4
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [Pi.add_apply, smul_eq_mul, sub_eq_add_neg, erratumDisconnectedPotential_apply] using
    hsum.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

private lemma erratumDisconnectedPotential_of_le_neg_one {x : ℝ} (hx : x ≤ -1) :
    erratumDisconnectedPotential x = (1 / 2 : ℝ) * x ^ 2 + 1 / 2 := by
  rw [erratumDisconnectedPotential_apply, max_eq_left (by linarith : 0 ≤ -x - 1),
    max_eq_right (by linarith : x - 1 ≤ 0), max_eq_right (by linarith : x + 1 ≤ 0)]
  ring

private lemma erratumDisconnectedPotential_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    erratumDisconnectedPotential x = (1 / 2 : ℝ) * x ^ 2 + 5 / 2 := by
  rw [erratumDisconnectedPotential_apply, max_eq_right (by linarith : -x - 1 ≤ 0),
    max_eq_left (by linarith : 0 ≤ x - 1), max_eq_left (by linarith : 0 ≤ x + 1)]
  ring

/-- Sharpness example justifying `volume ≪ P_X` in `eq_of_isMKDualMinimizer_of_integral_eq_zero`
(`main.tex` lines 292–311, `arXiv:2203.11869v2`): for the disconnected Lebesgue-a.c.,
finite-variance prior `P_X = (1/2) Unif([-2, -1]) + (1/2) Unif([1, 2])`, `P_Y = 𝒩(0, 1)`,
`P_XY = P_X ⊗ P_Y`, and `κ = Kernel.const ℝ P_X`, two mean-zero globally convex dual minimizers
`f₁` and `f₂` satisfy `IsBrenierPotentialFor P_X (κ y)` and `IsMKDualMinimizer P_X P_Y P_XY`,
yet fail uniqueness `P_X`-a.e. for every `y`. -/
theorem normalized_dual_minimizer_nonunique_of_disconnected_counterexample :
    let P_X : Measure ℝ :=
      (2⁻¹ : ℝ≥0∞) • ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) (-1))) +
      (2⁻¹ : ℝ≥0∞) • ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2))
    let P_Y : Measure ℝ := gaussianReal 0 1
    let P_XY : Measure (ℝ × ℝ) := P_X.prod P_Y
    let κ : Kernel ℝ ℝ := Kernel.const ℝ P_X
    let c₁ : ℝ := ∫ x : ℝ, (1 / 2 : ℝ) * x ^ 2 ∂P_X
    let f₁ : ℝ → ℝ → ℝ := fun x _y ↦ (1 / 2 : ℝ) * x ^ 2 - c₁
    let f₂ : ℝ → ℝ → ℝ := fun x _y ↦ erratumDisconnectedPotential x - (c₁ + 3 / 2)
    IsProbabilityMeasure P_X ∧
    IsProbabilityMeasure P_Y ∧
    IsMarkovKernel κ ∧
    P_X ≪ (volume : Measure ℝ) ∧
    MemLp (id : ℝ → ℝ) 2 P_X ∧
    HasLaw Prod.fst P_X P_XY ∧
    HasLaw Prod.snd P_Y P_XY ∧
    (∀ y : ℝ, κ y ≪ (volume : Measure ℝ)) ∧
    (∀ y : ℝ, MemLp (id : ℝ → ℝ) 2 (κ y)) ∧
    HasCondDistrib Prod.fst Prod.snd κ P_XY ∧
    IsMKDualMinimizer P_X P_Y P_XY f₁ ∧
    IsMKDualMinimizer P_X P_Y P_XY f₂ ∧
    (∀ y : ℝ, IsBrenierPotentialFor P_X (κ y) (fun x ↦ f₁ x y)) ∧
    (∀ y : ℝ, IsBrenierPotentialFor P_X (κ y) (fun x ↦ f₂ x y)) ∧
    (∀ x ∈ Set.Icc (-2 : ℝ) (-1), ∀ y : ℝ, f₂ x y - f₁ x y = -1) ∧
    (∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y : ℝ, f₂ x y - f₁ x y = 1) ∧
    ¬ (∀ᵐ y ∂P_Y, (fun x ↦ f₁ x y) =ᵐ[P_X] fun x ↦ f₂ x y) := by
  intro P_X P_Y P_XY κ c₁ f₁ f₂
  let μ₁ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • ((volume : Measure ℝ).restrict (Set.Icc (-2 : ℝ) (-1)))
  let μ₂ : Measure ℝ := (2⁻¹ : ℝ≥0∞) • ((volume : Measure ℝ).restrict (Set.Icc (1 : ℝ) 2))
  have hPX_split : P_X = μ₁ + μ₂ := rfl
  have hμ₁_univ : μ₁ Set.univ = 2⁻¹ := by
    simp only [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num [show (-1 : ℝ) - (-2 : ℝ) = 1 by ring]
  have hμ₂_univ : μ₂ Set.univ = 2⁻¹ := by
    simp only [μ₂, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num [show (2 : ℝ) - (1 : ℝ) = 1 by ring]
  have hμ₁_fin : IsFiniteMeasure μ₁ :=
    ⟨by rw [hμ₁_univ]; exact ENNReal.inv_lt_top.mpr (by norm_num)⟩
  have hμ₂_fin : IsFiniteMeasure μ₂ :=
    ⟨by rw [hμ₂_univ]; exact ENNReal.inv_lt_top.mpr (by norm_num)⟩
  have hPX_prob : IsProbabilityMeasure P_X := ⟨by
    rw [hPX_split, add_apply, hμ₁_univ, hμ₂_univ]
    exact ENNReal.inv_two_add_inv_two⟩
  have hPY_prob : IsProbabilityMeasure P_Y := inferInstance
  have hκ_markov : IsMarkovKernel κ := ⟨fun _ ↦ by simpa only [κ, Kernel.const_apply]⟩
  have hPX_ac : P_X ≪ (volume : Measure ℝ) := by
    intro s hs
    rw [hPX_split, add_apply]
    have h1 : μ₁ s = 0 := by
      simp only [μ₁, smul_apply, smul_eq_mul]
      rw [Measure.restrict_apply' measurableSet_Icc,
        measure_mono_null Set.inter_subset_left hs, mul_zero]
    have h2 : μ₂ s = 0 := by
      simp only [μ₂, smul_apply, smul_eq_mul]
      rw [Measure.restrict_apply' measurableSet_Icc,
        measure_mono_null Set.inter_subset_left hs, mul_zero]
    rw [h1, h2, add_zero]
  have hPX_ae_Ioo : ∀ᵐ x ∂P_X, x ∈ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo (1 : ℝ) 2 := by
    rw [ae_iff, hPX_split, add_apply]
    have h1 : μ₁ {a : ℝ | a ∉ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo (1 : ℝ) 2} = 0 := by
      dsimp only [μ₁]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
      have hsub : {x : ℝ | x ∉ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo (1 : ℝ) 2} ∩
          Set.Icc (-2 : ℝ) (-1) ⊆ {(-2 : ℝ), (-1 : ℝ)} := by
        intro x ⟨hx_not, hx_le, hx_ge⟩
        by_cases ha : x = -2
        · exact Or.inl ha
        · by_cases hb : x = -1
          · exact Or.inr hb
          · exact False.elim (hx_not (Or.inl ⟨lt_of_le_of_ne hx_le (Ne.symm ha),
              lt_of_le_of_ne hx_ge hb⟩))
      rw [measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume), mul_zero]
    have h2 : μ₂ {a : ℝ | a ∉ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo (1 : ℝ) 2} = 0 := by
      dsimp only [μ₂]
      rw [smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
      have hsub : {x : ℝ | x ∉ Set.Ioo (-2 : ℝ) (-1) ∪ Set.Ioo (1 : ℝ) 2} ∩
          Set.Icc (1 : ℝ) 2 ⊆ {(1 : ℝ), (2 : ℝ)} := by
        intro x ⟨hx_not, hx_le, hx_ge⟩
        by_cases ha : x = 1
        · exact Or.inl ha
        · by_cases hb : x = 2
          · exact Or.inr hb
          · exact False.elim (hx_not (Or.inr ⟨lt_of_le_of_ne hx_le (Ne.symm ha),
              lt_of_le_of_ne hx_ge hb⟩))
      rw [measure_mono_null hsub (Set.Finite.measure_zero (by simp) volume), mul_zero]
    rw [h1, h2, add_zero]
  have hPX_2 : MemLp (id : ℝ → ℝ) 2 P_X := by
    refine MemLp.of_bound aestronglyMeasurable_id 2 ?_
    filter_upwards [hPX_ae_Ioo] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_le]
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · constructor <;> linarith
    · constructor <;> linarith
  have hX_law : HasLaw Prod.fst P_X P_XY := ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hY_law : HasLaw Prod.snd P_Y P_XY := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hcond : HasCondDistrib Prod.fst Prod.snd κ P_XY := by
    refine ⟨measurable_swap.aemeasurable, ?_⟩
    change P_XY.map Prod.swap = (P_XY.map Prod.snd) ⊗ₘ κ
    dsimp only [P_XY]
    rw [Measure.prod_swap, show (P_X.prod P_Y).map Prod.snd = P_Y from Measure.snd_prod,
      Measure.compProd_const]
  have hsq_int : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) P_X := by
    have h : Integrable (fun x : ℝ ↦ ‖x‖ ^ 2) P_X := by
      simpa using hPX_2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simpa only [Real.norm_eq_abs, sq_abs] using h.const_mul (1 / 2 : ℝ)
  have hdisc_cont : Continuous erratumDisconnectedPotential := by
    simp only [erratumDisconnectedPotential_def]; fun_prop
  have hdisc_int1 : Integrable erratumDisconnectedPotential μ₁ :=
    (hdisc_cont.integrableOn_Icc (a := -2) (b := -1)).smul_measure (by norm_num)
  have hdisc_int2 : Integrable erratumDisconnectedPotential μ₂ :=
    (hdisc_cont.integrableOn_Icc (a := 1) (b := 2)).smul_measure (by norm_num)
  have hdisc_int : Integrable erratumDisconnectedPotential P_X := by
    rw [hPX_split]; exact hdisc_int1.add_measure hdisc_int2
  have hsq_int1 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) μ₁ :=
    hsq_int.mono_measure (hPX_split ▸ Measure.le_add_right le_rfl)
  have hsq_int2 : Integrable (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) μ₂ :=
    hsq_int.mono_measure (hPX_split ▸ Measure.le_add_left le_rfl)
  have hdisc_eq1 : ∫ x, erratumDisconnectedPotential x ∂μ₁ =
      (∫ x, (1 / 2 : ℝ) * x ^ 2 ∂μ₁) + 1 / 4 := by
    have hae : erratumDisconnectedPotential =ᵐ[μ₁] fun x ↦ (1 / 2 : ℝ) * x ^ 2 + 1 / 2 := by
      change ∀ᵐ x ∂μ₁, erratumDisconnectedPotential x = (1 / 2 : ℝ) * x ^ 2 + 1 / 2
      dsimp only [μ₁]
      rw [ae_iff, smul_apply, smul_eq_mul,
        Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet]
      have hsub : {x : ℝ | ¬ erratumDisconnectedPotential x = (1 / 2 : ℝ) * x ^ 2 + 1 / 2} ∩
          Set.Icc (-2 : ℝ) (-1) = ∅ := by
        ext x
        exact ⟨fun ⟨hnot, hx⟩ ↦ hnot (erratumDisconnectedPotential_of_le_neg_one hx.2),
          False.elim⟩
      rw [hsub, measure_empty, mul_zero]
    rw [integral_congr_ae hae, integral_add hsq_int1 (integrable_const _), integral_const,
      Measure.real_def, hμ₁_univ]
    norm_num [smul_eq_mul]
  have hdisc_eq2 : ∫ x, erratumDisconnectedPotential x ∂μ₂ =
      (∫ x, (1 / 2 : ℝ) * x ^ 2 ∂μ₂) + 5 / 4 := by
    have hae : erratumDisconnectedPotential =ᵐ[μ₂] fun x ↦ (1 / 2 : ℝ) * x ^ 2 + 5 / 2 := by
      change ∀ᵐ x ∂μ₂, erratumDisconnectedPotential x = (1 / 2 : ℝ) * x ^ 2 + 5 / 2
      dsimp only [μ₂]
      rw [ae_iff, smul_apply, smul_eq_mul,
        Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet]
      have hsub : {x : ℝ | ¬ erratumDisconnectedPotential x = (1 / 2 : ℝ) * x ^ 2 + 5 / 2} ∩
          Set.Icc (1 : ℝ) 2 = ∅ := by
        ext x
        exact ⟨fun ⟨hnot, hx⟩ ↦ hnot (erratumDisconnectedPotential_of_one_le hx.1),
          False.elim⟩
      rw [hsub, measure_empty, mul_zero]
    rw [integral_congr_ae hae, integral_add hsq_int2 (integrable_const _), integral_const,
      Measure.real_def, hμ₂_univ]
    norm_num [smul_eq_mul]
  have hdisc_integral : ∫ x, erratumDisconnectedPotential x ∂P_X = c₁ + 3 / 2 := by
    rw [hPX_split, integral_add_measure hdisc_int1 hdisc_int2, hdisc_eq1, hdisc_eq2]
    have hc1 : c₁ = (∫ x, (1 / 2 : ℝ) * x ^ 2 ∂μ₁) + ∫ x, (1 / 2 : ℝ) * x ^ 2 ∂μ₂ := by
      dsimp only [c₁]; rw [hPX_split, integral_add_measure hsq_int1 hsq_int2]
    linarith
  have hf1_conv : ∀ y : ℝ, ConvexOn ℝ Set.univ (fun x ↦ f₁ x y) := fun _ ↦
    convexOn_half_sq.sub (concaveOn_const c₁ convex_univ)
  have hf2_conv : ∀ y : ℝ, ConvexOn ℝ Set.univ (fun x ↦ f₂ x y) := fun _ ↦
    convexOn_erratumDisconnectedPotential.sub (concaveOn_const (c₁ + 3 / 2) convex_univ)
  have hf1_int : ∀ y : ℝ, Integrable (fun x ↦ f₁ x y) P_X := fun _ ↦
    hsq_int.sub (integrable_const c₁)
  have hf2_int : ∀ y : ℝ, Integrable (fun x ↦ f₂ x y) P_X := fun _ ↦
    hdisc_int.sub (integrable_const (c₁ + 3 / 2))
  have hf1_mean0 : ∀ y : ℝ, ∫ x, f₁ x y ∂P_X = 0 := fun _ ↦ by
    simp only [f₁]
    rw [integral_sub hsq_int (integrable_const c₁), integral_const, probReal_univ, one_smul]
    dsimp only [c₁]; ring
  have hf2_mean0 : ∀ y : ℝ, ∫ x, f₂ x y ∂P_X = 0 := fun _ ↦ by
    simp only [f₂]
    rw [integral_sub hdisc_int (integrable_const (c₁ + 3 / 2)), hdisc_integral,
      integral_const, probReal_univ, one_smul]
    ring
  have hf1_grad : ∀ x y : ℝ, gradient (fun z ↦ f₁ z y) x = x := fun x y ↦ by
    have heq : (fun z : ℝ ↦ f₁ z y) = fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2 + (-c₁) := by
      ext z; simp only [f₁, sub_eq_add_neg]
    rw [heq]; exact gradient_half_sq_add_const (-c₁) x
  have hf2_grad : ∀ y : ℝ, (fun x ↦ gradient (fun z ↦ f₂ z y) x) =ᵐ[P_X] id := fun y ↦ by
    filter_upwards [hPX_ae_Ioo] with x hx
    rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
    · have hev : (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + (1 / 2 - (c₁ + 3 / 2))) =ᶠ[𝓝 x]
          fun z : ℝ ↦ f₂ z y := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩] with z hz
        simp only [f₂, erratumDisconnectedPotential_of_le_neg_one hz.2.le,
          Real.norm_eq_abs, sq_abs]
        ring
      have hg : HasGradientAt (fun z : ℝ ↦ f₂ z y) x x := by
        simpa only [one_smul] using
          (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (1 / 2 - (c₁ + 3 / 2)) x
            ).congr_of_eventuallyEq hev.symm
      exact hg.gradient
    · have hev : (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2 + (5 / 2 - (c₁ + 3 / 2))) =ᶠ[𝓝 x]
          fun z : ℝ ↦ f₂ z y := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx1, hx2⟩] with z hz
        simp only [f₂, erratumDisconnectedPotential_of_one_le hz.1.le,
          Real.norm_eq_abs, sq_abs]
        ring
      have hg : HasGradientAt (fun z : ℝ ↦ f₂ z y) x x := by
        simpa only [one_smul] using
          (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) (5 / 2 - (c₁ + 3 / 2)) x
            ).congr_of_eventuallyEq hev.symm
      exact hg.gradient
  have hbren1 : ∀ y : ℝ, IsBrenierPotentialFor P_X (κ y) (fun x ↦ f₁ x y) := fun y ↦ by
    have hgrad_id : (fun x ↦ gradient (fun z ↦ f₁ z y) x) = id := funext fun x ↦ hf1_grad x y
    refine ⟨⟨hf1_conv y, hf1_int y, hf1_mean0 y⟩, ?_, ?_⟩
    · simp only [κ, Kernel.const_apply, hgrad_id]; exact HasLaw.id
    · simp only [κ, Kernel.const_apply, hgrad_id]
      exact TauCeti.isKantorovichOptimalTransportMap_id (fun x ↦ by simp [quadHalfCost_apply]) P_X
  have hbren2 : ∀ y : ℝ, IsBrenierPotentialFor P_X (κ y) (fun x ↦ f₂ x y) := fun y ↦ by
    refine ⟨⟨hf2_conv y, hf2_int y, hf2_mean0 y⟩, ?_, ?_⟩
    · simp only [κ, Kernel.const_apply]
      exact HasLaw.id.congr (hf2_grad y)
    · simp only [κ, Kernel.const_apply]
      exact (TauCeti.isKantorovichOptimalTransportMap_id
        (fun x ↦ by simp [quadHalfCost_apply]) P_X).congr (hf2_grad y)
  have hf1_meas : Measurable (Function.uncurry f₁) := by
    have hcont : Continuous (Function.uncurry f₁) := by
      simp only [f₁]; fun_prop
    exact hcont.measurable
  have hf2_meas : Measurable (Function.uncurry f₂) := by
    have hcont : Continuous (Function.uncurry f₂) := by
      simp only [f₂]
      exact (hdisc_cont.comp continuous_fst).sub continuous_const
    exact hcont.measurable
  have hf1_grad_meas :
      Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ f₁ z y) x) := by
    have heq : (Function.uncurry fun x y ↦ gradient (fun z ↦ f₁ z y) x) = Prod.fst := by
      ext p; exact hf1_grad p.1 p.2
    rw [heq]; exact measurable_fst
  have hf2_grad_meas :
      Measurable (Function.uncurry fun x y ↦ gradient (fun z ↦ f₂ z y) x) := by
    have heq : (Function.uncurry fun x y ↦ gradient (fun z ↦ f₂ z y) x) =
        (fun x ↦ gradient (fun z ↦ f₂ z 0) x) ∘ Prod.fst := rfl
    rw [heq]; exact (TauCeti.measurable_gradient _).comp measurable_fst
  have hmk1 : IsMKDualMinimizer P_X P_Y P_XY f₁ :=
    isMKDualMinimizer_normalized_brenier hPX_ac hPX_2 hX_law hY_law (fun _ ↦ hPX_2) hcond
      hf1_meas hf1_grad_meas hbren1
  have hmk2 : IsMKDualMinimizer P_X P_Y P_XY f₂ :=
    isMKDualMinimizer_normalized_brenier hPX_ac hPX_2 hX_law hY_law (fun _ ↦ hPX_2) hcond
      hf2_meas hf2_grad_meas hbren2
  have hdiff_left : ∀ x ∈ Set.Icc (-2 : ℝ) (-1), ∀ y : ℝ, f₂ x y - f₁ x y = -1 := by
    intro x hx y
    simp only [f₁, f₂, erratumDisconnectedPotential_of_le_neg_one hx.2]
    ring
  have hdiff_right : ∀ x ∈ Set.Icc (1 : ℝ) 2, ∀ y : ℝ, f₂ x y - f₁ x y = 1 := by
    intro x hx y
    simp only [f₁, f₂, erratumDisconnectedPotential_of_one_le hx.1]
    ring
  have hnot_unique : ¬ (∀ᵐ y ∂P_Y, (fun x ↦ f₁ x y) =ᵐ[P_X] fun x ↦ f₂ x y) := by
    intro hae
    obtain ⟨y, hy⟩ := hae.exists
    have hsub : Set.Ioo (-2 : ℝ) (-1) ⊆ {x : ℝ | f₁ x y ≠ f₂ x y} := by
      intro x hx hEq
      have hd := hdiff_left x ⟨hx.1.le, hx.2.le⟩ y
      linarith
    have hpos : 0 < P_X (Set.Ioo (-2 : ℝ) (-1)) := by
      rw [hPX_split, add_apply]
      refine lt_of_lt_of_le ?_ (le_self_add)
      simp only [μ₁, smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_Icc]
      have hinter : Set.Ioo (-2 : ℝ) (-1) ∩ Set.Icc (-2 : ℝ) (-1) = Set.Ioo (-2 : ℝ) (-1) :=
        Set.inter_eq_left.mpr Set.Ioo_subset_Icc_self
      rw [hinter, Real.volume_Ioo]
      norm_num [show (-1 : ℝ) - (-2 : ℝ) = 1 by ring]
    exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hy))
  exact ⟨hPX_prob, hPY_prob, hκ_markov, hPX_ac, hPX_2, hX_law, hY_law, fun _ ↦ hPX_ac,
    fun _ ↦ hPX_2, hcond, hmk1, hmk2, hbren1, hbren2, hdiff_left, hdiff_right, hnot_unique⟩

end DualNonUniqueness

/-! ### 2. Section 3 (`sec:computational`): Finite-Sample Bias of `empiricalDualObj` -/

section EmpiricalEstimatorBias

/-- Two-point i.i.d. coupled standard normal sample `Z i ω = (ω i, ω i)` on `Fin 2 → ℝ`. -/
@[expose] def erratumSample (i : Fin 2) (ω : Fin 2 → ℝ) : ℝ × ℝ :=
  (ω i, ω i)

/-- Definitional unfolding of `erratumSample`. -/
theorem erratumSample_def (i : Fin 2) (ω : Fin 2 → ℝ) :
    erratumSample i ω = (ω i, ω i) := rfl

/-- Pointwise evaluation of `erratumSample`. -/
@[simp, grind =]
theorem erratumSample_apply (i : Fin 2) (ω : Fin 2 → ℝ) :
    erratumSample i ω = (ω i, ω i) := rfl

private lemma toReal_realPartialFenchelConjugate_mul (x y : ℝ) :
    (realPartialFenchelConjugate (fun u v : ℝ ↦ u * v) x y).toReal = 0 := by
  by_cases hxy : x = y
  · subst hxy
    have hzero (z : ℝ) : ⟪z, x⟫ - z * x = 0 := by
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [realPartialFenchelConjugate_def]
    have hconj : TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun z : ℝ ↦ ((z * x : ℝ) : EReal)) x = 0 := by
      refine le_antisymm
        (TauCeti.fenchelConjugate_le (innerₗ ℝ) fun z ↦ by
          rw [innerₗ_apply_apply, ← EReal.coe_sub, hzero z, EReal.coe_zero]) ?_
      simpa only [innerₗ_apply_apply, ← EReal.coe_sub, hzero 0, EReal.coe_zero] using
        TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun z : ℝ ↦ ((z * x : ℝ) : EReal)) 0 x
    rw [hconj, EReal.toReal_zero]
  · rw [realPartialFenchelConjugate_def]
    have htop : TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun w : ℝ ↦ ((w * y : ℝ) : EReal)) x = ⊤ := by
      rw [eq_top_iff]
      refine le_of_forall_lt fun c hc ↦ ?_
      rcases eq_or_ne c (⊥ : EReal) with rfl | hbot
      · exact (EReal.bot_lt_coe (0 : ℝ)).trans_le (by
          simpa [innerₗ_apply_apply] using TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
            (fun w : ℝ ↦ ((w * y : ℝ) : EReal)) 0 x)
      lift c to ℝ using ⟨hc.ne, hbot⟩
      set z : ℝ := (|c| + 1) / (x - y)
      have hsub := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ)
        (fun w : ℝ ↦ ((w * y : ℝ) : EReal)) z x
      have hval : ⟪z, x⟫ - z * y = |c| + 1 := by
        simp only [RCLike.inner_apply, conj_trivial, z]
        calc x * ((|c| + 1) / (x - y)) - (|c| + 1) / (x - y) * y
            = ((|c| + 1) / (x - y)) * (x - y) := by ring
          _ = |c| + 1 := div_mul_cancel₀ _ (sub_ne_zero.mpr hxy)
      rw [innerₗ_apply_apply, ← EReal.coe_sub, hval] at hsub
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self c])) hsub
    rw [htop, EReal.toReal_top]

/-- Counterexample to finite-sample unbiasedness of the V-statistic `empiricalDualObj` in
Section 3 (`sec:computational`, `main.tex` lines 348–353, `arXiv:2203.11869v2`): for `N = 2`
i.i.d. coupled standard normal pairs `Z i ω = (ω i, ω i)` and `f(x, y) = x * y`,
`𝔼[empiricalDualObj] = 1 / 2 ≠ 0` whereas the off-diagonal U-statistic `uStatDualObj` is
unbiased with expectation `0`. -/
theorem empiricalDualObj_biased_vs_uStatDualObj :
    let P : Measure (Fin 2 → ℝ) := Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1)
    let P_XY : Measure (ℝ × ℝ) := (gaussianReal 0 1).map (fun x : ℝ ↦ (x, x))
    let f : ℝ → ℝ → ℝ := fun x y ↦ x * y
    iIndepFun erratumSample P ∧
    (∀ i : Fin 2, HasLaw (erratumSample i) P_XY P) ∧
    (∫ ω, empiricalDualObj 2 f
      (fun i ↦ (erratumSample i ω).1) (fun i ↦ (erratumSample i ω).2) ∂P = 1 / 2) ∧
    (∫ ω, empiricalDualObj 2 f
      (fun i ↦ (erratumSample i ω).1) (fun i ↦ (erratumSample i ω).2) ∂P ≠ 0) ∧
    (∫ ω, uStatDualObj 2 f
      (fun i ↦ (erratumSample i ω).1) (fun i ↦ (erratumSample i ω).2) ∂P = 0) := by
  intro P P_XY f
  have hdiag_meas : Measurable (fun x : ℝ ↦ (x, x)) := by fun_prop
  have hIndep : iIndepFun erratumSample P :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ x ↦ (x, x)) (fun _ ↦ hdiag_meas)
  have hLaw : ∀ i : Fin 2, HasLaw (erratumSample i) P_XY P := fun i ↦
    HasLaw.comp ⟨hdiag_meas.aemeasurable, rfl⟩
      ⟨(measurable_pi_apply i).aemeasurable,
        (measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) i).map_eq⟩
  have hX : P_XY.fst = gaussianReal 0 1 := by
    rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]; exact Measure.map_id
  have hY : P_XY.snd = gaussianReal 0 1 := by
    rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]; exact Measure.map_id
  have hf_prod : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    have h1 := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable one_le_two
    simpa only [f, Function.id_def] using h1.mul_prod h1
  have hf_xy : Integrable (fun p : ℝ × ℝ ↦ f p.1 p.2) P_XY := by
    rw [integrable_map_measure (by fun_prop) hdiag_meas.aemeasurable]
    simpa only [f, Function.comp_def, ← sq] using integrable_sq_stdGaussianReal
  have hconj_zero :
      (fun p : ℝ × ℝ ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) = 0 :=
    funext fun p ↦ toReal_realPartialFenchelConjugate_mul p.1 p.2
  have hf_conj :
      Integrable (fun p : ℝ × ℝ ↦ (realPartialFenchelConjugate f p.1 p.2).toReal) P_XY :=
    hconj_zero ▸ integrable_zero (ℝ × ℝ) ℝ P_XY
  have hint_prod_val :
      ∫ p : ℝ × ℝ, f p.1 p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
    dsimp only [f]
    rw [integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun y : ℝ ↦ y),
      integral_id_gaussianReal, mul_zero]
  have hint_xy_val : ∫ p : ℝ × ℝ, f p.1 p.2 ∂P_XY = 1 := by
    rw [integral_map hdiag_meas.aemeasurable (by fun_prop)]
    simpa only [f, Function.comp_def, ← sq] using integral_sq_stdGaussianReal
  have hint_conj_val :
      ∫ p : ℝ × ℝ, (realPartialFenchelConjugate f p.1 p.2).toReal ∂P_XY = 0 :=
    hconj_zero ▸ integral_zero (ℝ × ℝ) ℝ
  have hmk : mkDualObj (gaussianReal 0 1) (gaussianReal 0 1) P_XY f = 0 := by
    rw [mkDualObj_def, hint_prod_val, hint_conj_val, add_zero]
  have hemp := integral_empiricalDualObj (by norm_num : 1 ≤ 2) hIndep hLaw hX hY
    hf_prod hf_xy hf_conj
  rw [hmk, hint_xy_val, hint_prod_val] at hemp
  have hemp_val : ∫ ω, empiricalDualObj 2 f
      (fun i ↦ (erratumSample i ω).1) (fun i ↦ (erratumSample i ω).2) ∂P = 1 / 2 := by
    linarith [show (0 : ℝ) + (1 / ((2 : ℕ) : ℝ)) * (1 - 0) = 1 / 2 by norm_num]
  have hustat := integral_uStatDualObj (le_refl 2) hIndep hLaw hX hY hf_prod hf_conj
  rw [hmk] at hustat
  exact ⟨hIndep, hLaw, hemp_val, by linarith, hustat⟩

end EmpiricalEstimatorBias

/-! ### 3. Section 3.1 (`sec:EnKF`, `eq:J-FQ`, `prop:quadratic`): Bias Sign and Covariance -/

section EnKFErrata

/-- Counterexample to the centered bias sign in Section 3.1 (`eq:J-FQ`, `main.tex` line 401,
`arXiv:2203.11869v2`): on `Fin 1` with `covX = 1`, `covY = 1`, `covXY = 0`, `mx = 1`, `my = 0`,
`A = 1`, `K = 0`, `b = 0`, the true centered bias `bTilde = A mx + K my + b = mx = 1` achieves the
global minimum `enkfQuadObj = 1`, whereas substituting the paper's `b - A mx - K my = -1` yields
`3 ≠ 1`. -/
theorem enkfQuadObj_bias_sign_counterexample :
    let covX : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covY : Matrix (Fin 1) (Fin 1) ℝ := 1
    let covXY : Matrix (Fin 1) (Fin 1) ℝ := 0
    let mx : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
    let my : EuclideanSpace ℝ (Fin 1) := 0
    let A : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := 0
    let b : EuclideanSpace ℝ (Fin 1) := 0
    let bTildeTrue := A.toEuclideanLin mx + K.toEuclideanLin my + b
    let bTildePaper := b - A.toEuclideanLin mx - K.toEuclideanLin my
    enkfQuadObj covX covY covXY mx A K bTildeTrue = 1 ∧
    enkfQuadObj covX covY covXY mx A K bTildePaper = 3 ∧
    enkfQuadObj covX covY covXY mx A K bTildePaper ≠
      enkfQuadObj covX covY covXY mx A K bTildeTrue ∧
    ∀ bTilde : EuclideanSpace ℝ (Fin 1),
      enkfQuadObj covX covY covXY mx A K bTildeTrue ≤
        enkfQuadObj covX covY covXY mx A K bTilde := by
  intro covX covY covXY mx my A K b bTildeTrue bTildePaper
  have hformula (v : EuclideanSpace ℝ (Fin 1)) :
      enkfQuadObj covX covY covXY mx A K v = 1 + (1 / 2 : ℝ) * (v 0 - 1) ^ 2 := by
    simp only [enkfQuadObj_def, covX, covY, covXY, A, K, mx, Matrix.one_mul, inv_one,
      Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_one, Matrix.trace_zero, Fintype.card_fin,
      Nat.cast_one, PiLp.inner_apply, PiLp.sub_apply, Matrix.toLpLin_apply, Matrix.one_mulVec,
      RCLike.inner_apply, conj_trivial, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, WithLp.ofLp_sub, Pi.sub_apply]
    ring
  rw [hformula bTildeTrue, hformula bTildePaper,
    show bTildeTrue 0 = 1 by simp [bTildeTrue, A, K, mx, my, b],
    show bTildePaper 0 = -1 by simp [bTildePaper, A, K, mx, my, b]]
  exact ⟨by norm_num, by norm_num, by norm_num, fun v ↦ by
    rw [hformula v]; linarith [show 0 ≤ (1 / 2 : ℝ) * (v 0 - 1) ^ 2 by positivity]⟩

/-- Joint embedding `x ↦ (x, 1)` into `EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)`
with `X ~ gaussianReal 0 1` and deterministic `Y ≡ 1`. -/
@[expose] def erratumEnkfEmbed (x : ℝ) : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)))

/-- Definitional unfolding of `erratumEnkfEmbed`. -/
theorem erratumEnkfEmbed_def :
    erratumEnkfEmbed = fun x : ℝ ↦
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := rfl

/-- Pointwise evaluation of `erratumEnkfEmbed`. -/
@[simp, grind =]
theorem erratumEnkfEmbed_apply (x : ℝ) :
    erratumEnkfEmbed x =
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := rfl

/-- Counterexample to Section 3.1 (`prop:quadratic`, `main.tex` lines 420–434, 437,
`arXiv:2203.11869v2`), refuting both `v1`'s uncentered `Σ.PosDef` and `v2`'s centered
`covX.PosDef`: for `X ~ gaussianReal 0 1` and deterministic `Y ≡ 1`, `Sigma = 1` (`PosDef`) and
`covX = 1` (`PosDef`), yet the centered observation covariance `covY` is `0` (singular) and every
gain `K` attains the same objective value `1`. -/
theorem enkf_uncentered_vs_centered_cov_counterexample :
    let P_XY : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (gaussianReal 0 1).map erratumEnkfEmbed
    let Sigma := secondMomentMatrix P_XY (fun p ↦ EuclideanSpace.sumEquivProd.symm p)
    let covX := TauCeti.covMatrix (P_XY.map Prod.fst)
    let covY := TauCeti.covMatrix (P_XY.map Prod.snd)
    let covXY := crossCovMatrix P_XY Prod.fst Prod.snd
    let mx := ∫ p, p.1 ∂P_XY
    Sigma = (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) ∧
    Sigma.PosDef ∧
    covX = (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
    covX.PosDef ∧
    covY = 0 ∧
    ∀ K₁ K₂ : Matrix (Fin 1) (Fin 1) ℝ,
      enkfQuadObj covX covY covXY mx 1 K₁ mx = 1 ∧
      enkfQuadObj covX covY covXY mx 1 K₂ mx = 1 := by
  intro P_XY Sigma covX covY covXY mx
  have hemb_meas : Measurable erratumEnkfEmbed := by
    simp only [erratumEnkfEmbed_def]; fun_prop
  have hSigma : Sigma = (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) := by
    ext i j
    simp only [Sigma, secondMomentMatrix_apply, P_XY]
    rw [integral_map hemb_meas.aemeasurable (by fun_prop)]
    fin_cases i <;> fin_cases j <;>
      simp [erratumEnkfEmbed_apply, ← sq, integral_sq_stdGaussianReal, integral_id_gaussianReal]
  have hcovY : covY = 0 := by
    have hmap : P_XY.map Prod.snd =
        Measure.dirac (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
      simp only [P_XY]; rw [Measure.map_map measurable_snd hemb_meas]
      exact (Measure.map_const _ _).trans (by simp)
    ext i j; simp [covY, TauCeti.covMatrix_apply, hmap, covariance]
  have hcovX : covX = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covX, TauCeti.covMatrix_apply, P_XY, Measure.map_map measurable_fst hemb_meas,
      Matrix.one_apply_eq]
    rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, erratumEnkfEmbed_apply,
      covariance_self measurable_id'.aemeasurable, variance_fun_id_gaussianReal, NNReal.coe_one]
  have hcovXY : covXY = 0 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covXY, crossCovMatrix_apply, P_XY, Matrix.zero_apply]
    rw [covariance_map (by fun_prop) (by fun_prop) hemb_meas.aemeasurable]
    simp [Function.comp_def, erratumEnkfEmbed_apply, covariance_const_right]
  have hobj (K : Matrix (Fin 1) (Fin 1) ℝ) : enkfQuadObj covX covY covXY mx 1 K mx = 1 := by
    simp only [enkfQuadObj_def, hcovX, hcovY, hcovXY, Matrix.one_mul, inv_one,
      Matrix.zero_mul, Matrix.trace_one, Matrix.trace_zero, Fintype.card_fin,
      Nat.cast_one, sub_self, map_zero, inner_zero_right, mul_zero]
    norm_num
  exact ⟨hSigma, hSigma ▸ Matrix.PosDef.one, hcovX, hcovX ▸ Matrix.PosDef.one, hcovY,
    fun K₁ K₂ ↦ ⟨hobj K₁, hobj K₂⟩⟩

/-- Counterexample to Section 3.1 (`prop:quadratic`, `main.tex` lines 420–434, 437,
`arXiv:2203.11869v2`) when both marginal covariances `covX` and `covY` are positive definite yet
the Schur complement vanishes: for `X ~ gaussianReal 0 1` and `Y = X`, `covX = 1` (`PosDef`),
`covY = 1` (`PosDef`), and `covXY = 1`, so `covX - covXY * covY⁻¹ * covXYᵀ = 0`,
`optimalEnkFA covX covY covXY = 0` (not `PosDef`), and `enkfQuadObj` is strictly positive on
every `A.PosDef` with infimum `0` unattained on `A.PosDef`. -/
theorem enkf_schur_degenerate_counterexample :
    let P_XY : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      (gaussianReal 0 1).map
        (fun x : ℝ ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x)))
    let covX := TauCeti.covMatrix (P_XY.map Prod.fst)
    let covY := TauCeti.covMatrix (P_XY.map Prod.snd)
    let covXY := crossCovMatrix P_XY Prod.fst Prod.snd
    let mx := ∫ p, p.1 ∂P_XY
    covX = 1 ∧
    covX.PosDef ∧
    covY = 1 ∧
    covY.PosDef ∧
    covXY = 1 ∧
    covX - covXY * covY⁻¹ * covXYᵀ = 0 ∧
    optimalEnkFA covX covY covXY = 0 ∧
    ¬ (optimalEnkFA covX covY covXY).PosDef ∧
    (∀ (A : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (bTilde : EuclideanSpace ℝ (Fin 1)),
      A.PosDef → 0 < enkfQuadObj covX covY covXY mx A K bTilde) ∧
    (∀ ε : ℝ, 0 < ε → ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (bTilde : EuclideanSpace ℝ (Fin 1)),
      A.PosDef ∧ enkfQuadObj covX covY covXY mx A K bTilde < ε) := by
  intro P_XY covX covY covXY mx
  let emb : ℝ → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ (WithLp.toLp 2 (fun _ : Fin 1 ↦ x), WithLp.toLp 2 (fun _ : Fin 1 ↦ x))
  have hemb_meas : Measurable emb := by fun_prop
  have hPXY : P_XY = (gaussianReal 0 1).map emb := rfl
  have hcovX : covX = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covX, TauCeti.covMatrix_apply, hPXY, Measure.map_map measurable_fst hemb_meas,
      Matrix.one_apply_eq]
    rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, emb, covariance_self measurable_id'.aemeasurable,
      variance_fun_id_gaussianReal, NNReal.coe_one]
  have hcovY : covY = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covY, TauCeti.covMatrix_apply, hPXY, Measure.map_map measurable_snd hemb_meas,
      Matrix.one_apply_eq]
    rw [covariance_map (by fun_prop) (by fun_prop) (by fun_prop)]
    simp only [Function.comp_def, emb, covariance_self measurable_id'.aemeasurable,
      variance_fun_id_gaussianReal, NNReal.coe_one]
  have hcovXY : covXY = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [covXY, crossCovMatrix_apply, hPXY, Matrix.one_apply_eq]
    rw [covariance_map (by fun_prop) (by fun_prop) hemb_meas.aemeasurable]
    simp only [Function.comp_def, emb, covariance_self measurable_id'.aemeasurable,
      variance_fun_id_gaussianReal, NNReal.coe_one]
  have hschur : covX - covXY * covY⁻¹ * covXYᵀ = 0 := by
    simp [hcovX, hcovY, hcovXY]
  have hAstar : optimalEnkFA covX covY covXY = 0 := by
    rw [optimalEnkFA_def, hschur]
    simp [CFC.sqrt_zero]
  have hnot_pos : ¬ (optimalEnkFA covX covY covXY).PosDef := by
    rw [hAstar]
    intro h0
    have hpos := h0.re_dotProduct_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) (fun h ↦ by
      have h00 := congrFun h 0
      norm_num at h00)
    simp at hpos
  have hmx : mx = 0 := by
    have hlin : (fun x : ℝ ↦ (emb x).1) =
        fun x : ℝ ↦ x • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
      ext x i
      simp [emb]
    rw [show mx = ∫ p, p.1 ∂((gaussianReal 0 1).map emb) from rfl,
      integral_map hemb_meas.aemeasurable continuous_fst.aestronglyMeasurable,
      hlin, integral_smul_const (f := fun x : ℝ ↦ x), integral_id_gaussianReal, zero_smul]
  have hobj_formula (A : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (bTilde : EuclideanSpace ℝ (Fin 1)) :
      enkfQuadObj covX covY covXY mx A K bTilde =
        (1 / 2 : ℝ) * A 0 0 +
          (1 / 2 : ℝ) * A⁻¹ 0 0 * ((K 0 0 - 1) ^ 2 + (bTilde 0) ^ 2) := by
    simp only [enkfQuadObj_def, hcovX, hcovY, hcovXY, hmx, sub_zero,
      Matrix.mul_one, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ring
  have hpos_obj : ∀ (A : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
      (bTilde : EuclideanSpace ℝ (Fin 1)),
      A.PosDef → 0 < enkfQuadObj covX covY covXY mx A K bTilde := by
    intro A K bTilde hA
    have ha_pos : 0 < A 0 0 := by
      have h := hA.re_dotProduct_pos (x := fun _ : Fin 1 ↦ (1 : ℝ)) (fun h ↦ by
        have h00 := congrFun h 0
        norm_num at h00)
      simpa [dotProduct, Matrix.mulVec] using h
    have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    have hmul : (A⁻¹ * A) 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 := by
      rw [Matrix.nonsing_inv_mul _ hAdet]
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.one_apply_eq] at hmul
    have hAinv0 : A⁻¹ 0 0 = (A 0 0)⁻¹ := eq_inv_of_mul_eq_one_left hmul
    rw [hobj_formula A K bTilde, hAinv0]
    have hnonneg :
        0 ≤ (1 / 2 : ℝ) * (A 0 0)⁻¹ * ((K 0 0 - 1) ^ 2 + (bTilde 0) ^ 2) := by
      positivity
    linarith
  have hinf_obj : ∀ ε : ℝ, 0 < ε →
      ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin 1) ℝ)
        (bTilde : EuclideanSpace ℝ (Fin 1)),
        A.PosDef ∧ enkfQuadObj covX covY covXY mx A K bTilde < ε := by
    intro ε hε
    refine ⟨ε • (1 : Matrix (Fin 1) (Fin 1) ℝ), 1, 0, Matrix.PosDef.one.smul hε, ?_⟩
    rw [hobj_formula]
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      PiLp.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero]
    linarith
  exact ⟨hcovX, hcovX ▸ Matrix.PosDef.one, hcovY, hcovY ▸ Matrix.PosDef.one, hcovXY,
    hschur, hAstar, hnot_pos, hpos_obj, hinf_obj⟩

end EnKFErrata

/-! ### 4. Section 4 (`sec:FPF`, `prop:FPF`, `eq:J-FPF`, Appendix B): Constant Term, Drift,
  Conjugate -/

section FPFErrata

/-- Counterexample to the leading constant `(1 / 2) σ_x^2` in Section 4 (`prop:FPF`,
`eq:J-FPF`, `main.tex` lines 585–600, `arXiv:2203.11869v2`): for `P_X = gaussianReal 0 1`
(`𝔼[‖X‖^2] = 1`), `h = 0`, `ϕ = 0`, `ψ = 0`, `σw = 1`, and any `dt > 0`
(`P_Y = gaussianReal 0 ⟨dt, hdt.le⟩`), `fpfPotential 0 0 dt` is dual integrable and
`mkDualObj P_X P_Y (P_X.prod P_Y) (fpfPotential 0 0 dt) = 1 ≠ 1 / 2`. -/
theorem fpfPotential_constant_term_counterexample {dt : ℝ} (hdt : 0 < dt) :
    let P_X : Measure ℝ := gaussianReal 0 1
    let P_Y : Measure ℝ := gaussianReal 0 ⟨dt, hdt.le⟩
    let P_XY : Measure (ℝ × ℝ) := P_X.prod P_Y
    IsDualIntegrable P_X P_Y P_XY (fpfPotential 0 0 dt) ∧
    (∫ x : ℝ, ‖x‖ ^ 2 ∂P_X = 1) ∧
    mkDualObj P_X P_Y P_XY (fpfPotential 0 0 dt) = 1 ∧
    mkDualObj P_X P_Y P_XY (fpfPotential 0 0 dt) ≠
      (1 / 2 : ℝ) * ∫ x : ℝ, ‖x‖ ^ 2 ∂P_X := by
  intro P_X P_Y P_XY
  have hf_eq : fpfPotential (0 : ℝ → ℝ) (0 : ℝ → ℝ) dt = erratumPotentialOne :=
    funext fun x ↦ funext fun y ↦ by
      simp [fpfPotential_def, erratumPotentialOne_apply, Real.norm_eq_abs]
  have hPY : IsProbabilityMeasure P_Y :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨dt, hdt.le⟩
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) P_X P_XY :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hf_int : Integrable (fun p : ℝ × ℝ ↦ erratumPotentialOne p.1 p.2) P_XY :=
    hfst.integrable_comp (integrable_sq_stdGaussianReal.const_mul (1 / 2 : ℝ))
  have hconj_int : Integrable
      (fun p : ℝ × ℝ ↦ (realPartialFenchelConjugate erratumPotentialOne p.1 p.2).toReal) P_XY := by
    simp_rw [realPartialFenchelConjugate_erratumPotentialOne, EReal.toReal_coe]
    exact hf_int
  have hdual_int : IsDualIntegrable P_X P_Y P_XY (fpfPotential 0 0 dt) := by
    rw [hf_eq]
    refine ⟨hf_int, Eventually.of_forall fun p ↦ ?_, hconj_int⟩
    rw [realPartialFenchelConjugate_erratumPotentialOne]
    exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩
  have hnorm_sq : ∫ x : ℝ, ‖x‖ ^ 2 ∂P_X = 1 := by
    simpa only [P_X, Real.norm_eq_abs, sq_abs] using integral_sq_stdGaussianReal
  have hint_half : ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * p.1 ^ 2 ∂P_XY = 1 / 2 := by
    have hcomp : ∫ p : ℝ × ℝ, (1 / 2 : ℝ) * p.1 ^ 2 ∂P_XY =
        ∫ x : ℝ, (1 / 2 : ℝ) * x ^ 2 ∂P_X := by
      simpa only [Function.comp_def] using
        hfst.integral_comp (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (by fun_prop)
    rw [hcomp, integral_const_mul, integral_sq_stdGaussianReal, mul_one]
  have hmk : mkDualObj P_X P_Y P_XY (fpfPotential 0 0 dt) = 1 := by
    rw [hf_eq, mkDualObj_def]
    simp_rw [erratumPotentialOne_apply, realPartialFenchelConjugate_erratumPotentialOne,
      EReal.toReal_coe]
    rw [hint_half]
    norm_num
  exact ⟨hdual_int, hnorm_sq, hmk, by linarith⟩

/-- Counterexample to the unconditional identification of the general Euler–Lagrange drift
with `v` in Section 4 (`prop:FPF`, `main.tex` lines 585–600, 606, `arXiv:2203.11869v2`):
for `P_X = gaussianReal 0 1` (with density `p = gaussianPDFReal 0 1`), `h x = x`, `σw = 1`,
and `ϕ x = 2 * x` (which violates the weighted Poisson equation),
`fpfGeneralDriftTarget p h ϕ 1 1 = 0` whereas `fpfDriftTarget P_X h ϕ 1 1 = -1`. -/
theorem fpfGeneralDriftTarget_ne_fpfDriftTarget_counterexample :
    let P_X : Measure ℝ := gaussianReal 0 1
    let p : ℝ → ℝ := gaussianPDFReal 0 1
    let h : ℝ → ℝ := fun x ↦ x
    let ϕ : ℝ → ℝ := fun x ↦ 2 * x
    fpfGeneralDriftTarget p h ϕ 1 1 = 0 ∧
    fpfDriftTarget P_X h ϕ 1 1 = -1 ∧
    fpfGeneralDriftTarget p h ϕ 1 ≠ fpfDriftTarget P_X h ϕ 1 := by
  intro P_X p h ϕ
  have hgrad_phi : ∀ x : ℝ, gradient ϕ x = 2 := fun x ↦
    (by simpa only [ϕ, id_eq, mul_one] using (hasDerivAt_id x).const_mul (2 : ℝ) :
      HasDerivAt ϕ 2 x).hasGradientAt.gradient
  have hfderiv_grad : fderiv ℝ (gradient ϕ) 1 = 0 := by
    rw [show gradient ϕ = fun _ : ℝ ↦ (2 : ℝ) from funext hgrad_phi]; exact fderiv_const_apply 2
  have hdrift_v : fpfDriftTarget P_X h ϕ 1 1 = -1 := by
    rw [fpfDriftTarget_def, hfderiv_grad, hgrad_phi 1]
    simp only [P_X, h, integral_id_gaussianReal, zero_apply, add_zero, smul_eq_mul]; norm_num
  have hp_eq : p = fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    ext z; simp only [p, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]; congr 2; ring
  have hp_deriv : deriv p 1 = -p 1 := by
    rw [hp_eq]
    have hinner : HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2) (-1) 1 := by
      convert (hasDerivAt_pow 2 (1 : ℝ)).const_mul (-(1 / 2 : ℝ)) using 1; norm_num
    rw [((hinner.exp).const_mul (√(2 * Real.pi))⁻¹).deriv]; ring
  have hp_ne : p 1 ≠ 0 := (gaussianPDFReal_pos 0 1 1 one_ne_zero).ne'
  have htrace_eq :
      LinearMap.trace ℝ ℝ (fderiv ℝ (fun z ↦ p z • gradient ϕ z) 1 : ℝ →ₗ[ℝ] ℝ) = -2 * p 1 := by
    rw [show (fun z : ℝ ↦ p z • gradient ϕ z) = fun z : ℝ ↦ 2 * p z from
        funext fun z ↦ by rw [hgrad_phi z, smul_eq_mul, mul_comm],
      LinearMap.trace_eq_matrix_trace ℝ (OrthonormalBasis.singleton (Fin 1) ℝ).toBasis]
    simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
      OrthonormalBasis.toBasis_singleton, Module.Basis.singleton_apply,
      Module.Basis.singleton_repr, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hdiff_p : DifferentiableAt ℝ p 1 := by rw [hp_eq]; fun_prop
    change deriv (fun z : ℝ ↦ 2 * p z) 1 = -2 * p 1
    rw [deriv_const_mul (2 : ℝ) hdiff_p, hp_deriv]; ring
  have hgen : fpfGeneralDriftTarget p h ϕ 1 1 = 0 := by
    rw [fpfGeneralDriftTarget_def, htrace_eq, hfderiv_grad, hgrad_phi 1]
    simp only [h, zero_apply, smul_eq_mul]; field_simp [hp_ne]; ring
  exact ⟨hgen, hdrift_v, fun heq ↦ by
    have h1 := congrFun heq 1; rw [hgen, hdrift_v] at h1; norm_num at h1⟩

private lemma fderiv_smul_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c c' : ℝ → ℝ} (hc : ∀ z : ℝ, HasDerivAt c (c' z) z) (L : F) :
    fderiv ℝ (fun z : ℝ ↦ c z • L) =
      fun z : ℝ ↦ c' z • ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) L := by
  funext z
  apply ContinuousLinearMap.ext
  intro u
  have hd : HasDerivAt (fun s : ℝ ↦ c s • L) (c' z • L) z := (hc z).smul_const L
  simp only [hd.hasFDerivAt.fderiv, ContinuousLinearMap.smulRight_apply, smul_apply]
  exact smul_comm u (c' z) L

private lemma fpfConjugatePoly4_and_odd5_sin_zero (y : ℝ) :
    fpfConjugatePoly4 Real.sin 0 0 y 0 = (1 / 2 : ℝ) * y ^ 2 - (1 / 6 : ℝ) * y ^ 4 ∧
      fpfConjugateOdd5 Real.sin 0 0 y 0 = 0 := by
  have hη : fpfPerturb Real.sin (0 : ℝ → ℝ) y 0 = fun z : ℝ ↦ y * Real.sin z := by
    ext z; simp [fpfPerturb_apply, mul_comm]
  let L₁ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (1 : ℝ)
  let L₂ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) L₁
  let L₃ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) L₂
  let L₄ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) L₃
  have h1 : ∀ z : ℝ, HasDerivAt (fun s : ℝ ↦ y * Real.sin s) (y * Real.cos z) z := fun z ↦
    (Real.hasDerivAt_sin z).const_mul y
  have h2 : ∀ z : ℝ, HasDerivAt (fun s : ℝ ↦ y * Real.cos s) (-(y * Real.sin z)) z := fun z ↦ by
    simpa [mul_neg] using (Real.hasDerivAt_cos z).const_mul y
  have h3 : ∀ z : ℝ, HasDerivAt (fun s : ℝ ↦ -(y * Real.sin s)) (-(y * Real.cos z)) z := fun z ↦
    (h1 z).fun_neg
  have h4 : ∀ z : ℝ, HasDerivAt (fun s : ℝ ↦ -(y * Real.cos s)) (y * Real.sin z) z := fun z ↦ by
    simpa [neg_neg] using (h2 z).fun_neg
  have hf1 : fderiv ℝ (fun z : ℝ ↦ y * Real.sin z) = fun z : ℝ ↦ (y * Real.cos z) • L₁ := by
    simpa only [smul_eq_mul, mul_one] using fderiv_smul_hasDerivAt h1 (1 : ℝ)
  have hf2 : fderiv ℝ (fderiv ℝ (fun z : ℝ ↦ y * Real.sin z)) =
      fun z : ℝ ↦ (-(y * Real.sin z)) • L₂ := by
    rw [hf1]; exact fderiv_smul_hasDerivAt h2 L₁
  have hf3 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : ℝ ↦ y * Real.sin z))) =
      fun z : ℝ ↦ (-(y * Real.cos z)) • L₃ := by
    rw [hf2]; exact fderiv_smul_hasDerivAt h3 L₂
  have hf4 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : ℝ ↦ y * Real.sin z)))) =
      fun z : ℝ ↦ (y * Real.sin z) • L₄ := by
    rw [hf3]; exact fderiv_smul_hasDerivAt h4 L₃
  have hgrad : gradient (fun z : ℝ ↦ y * Real.sin z) = fun z : ℝ ↦ y * Real.cos z := by
    ext z; exact (h1 z).hasGradientAt.gradient
  have hfgrad0 : fderiv ℝ (gradient (fun z : ℝ ↦ y * Real.sin z)) 0 = 0 := by
    rw [hgrad]
    have hfg : fderiv ℝ (fun z : ℝ ↦ y * Real.cos z) =
        fun z : ℝ ↦ (-(y * Real.sin z)) • L₁ := by
      simpa only [smul_eq_mul, mul_one] using fderiv_smul_hasDerivAt h2 (1 : ℝ)
    rw [hfg]; dsimp only; rw [Real.sin_zero, mul_zero, neg_zero, zero_smul]
  have hf2_0 : fderiv ℝ (fderiv ℝ (fun z : ℝ ↦ y * Real.sin z)) 0 = 0 := by
    rw [hf2]; dsimp only; rw [Real.sin_zero, mul_zero, neg_zero, zero_smul]
  have hf3_0 : fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : ℝ ↦ y * Real.sin z))) 0 y y y = -y ^ 4 := by
    rw [hf3]; dsimp only; rw [Real.cos_zero, mul_one]
    simp only [smul_apply, smul_eq_mul, L₃, L₂, L₁,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, mul_one]
    ring
  have hf4_0 :
      fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ (fun z : ℝ ↦ y * Real.sin z)))) 0 = 0 := by
    rw [hf4]; dsimp only; rw [Real.sin_zero, mul_zero]
    exact ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦
      ContinuousLinearMap.ext fun c ↦ ContinuousLinearMap.ext fun d ↦ by simp
  have hgrad0 : gradient (fun z : ℝ ↦ y * Real.sin z) 0 = y := by
    rw [hgrad]; dsimp only; rw [Real.cos_zero, mul_one]
  refine ⟨?_, ?_⟩
  · rw [fpfConjugatePoly4_def, hη, hfgrad0, hf2_0, hgrad0, hf3_0]
    simp [Real.norm_eq_abs, sq_abs]
    ring
  · rw [fpfConjugateOdd5_def, hη, hfgrad0, hf2_0, hf4_0, hgrad0]
    simp

/-- Counterexample to the literal fourth-order conjugate identity in Section 4 / Appendix B
(`prop:FPF`, `main.tex` lines 708–716, `arXiv:2203.11869v2`), which omits
`+(1 / 6) D³η(∇η, ∇η, ∇η)`: for `ϕ = Real.sin`, `ψ = 0`, `x = 0`, and `dt = 0`,
`fpfConjugatePoly4 Real.sin 0 0 y 0 = (1 / 2) * y ^ 2 - (1 / 6) * y ^ 4`, whereas the
Appendix B formula evaluates to `(1 / 2) * y ^ 2` and deviates from the exact conjugate
`(realPartialFenchelConjugate (fpfPotential Real.sin 0 0) 0 y).toReal` by at least
`(1 / 12) * y ^ 4` for all sufficiently small `y ≠ 0` (since the missing third-derivative
term dominates the `O(|y| ^ 6)` remainder and `fpfConjugateOdd5 = 0`). -/
theorem fpfAppendixConjugate4_missing_thirdDeriv_counterexample :
    (∀ y : ℝ, fpfConjugatePoly4 Real.sin 0 0 y 0 = (1 / 2 : ℝ) * y ^ 2 - (1 / 6 : ℝ) * y ^ 4) ∧
    (∃ C > 0, ∃ y₀ > 0, ∀ y : ℝ, |y| ≤ y₀ →
      |(realPartialFenchelConjugate (fpfPotential Real.sin 0 0) 0 y).toReal -
        ((1 / 2 : ℝ) * y ^ 2 - (1 / 6 : ℝ) * y ^ 4)| ≤ C * |y| ^ 6) ∧
    (∃ y₁ > 0, ∀ y : ℝ, 0 < |y| → |y| ≤ y₁ →
      (1 / 12 : ℝ) * y ^ 4 ≤
        |(realPartialFenchelConjugate (fpfPotential Real.sin 0 0) 0 y).toReal -
          (1 / 2 : ℝ) * y ^ 2|) := by
  have hpoly4 : ∀ y : ℝ,
      fpfConjugatePoly4 Real.sin 0 0 y 0 = (1 / 2 : ℝ) * y ^ 2 - (1 / 6 : ℝ) * y ^ 4 :=
    fun y ↦ (fpfConjugatePoly4_and_odd5_sin_zero y).1
  have hzero_bd : ContDiff.IsContDiffBoundedVal 5 (0 : ℝ → ℝ) :=
    ContDiff.isContDiffBoundedVal_const 5 (0 : ℝ)
  obtain ⟨C, hC, hrem⟩ := abs_conjugate_sub_poly4_sub_odd5_le
    (ContDiff.isContDiffBoundedVal_sin 5) hzero_bd
  let Nsin : ℝ := ContDiff.contDiffBoundedNorm 5 Real.sin
  have hNsin : 0 ≤ Nsin := ContDiff.contDiffBoundedNorm_nonneg 5 Real.sin
  let y₀ : ℝ := min 1 (1 / (4 * (Nsin + 1)))
  have hy₀_pos : 0 < y₀ := lt_min one_pos (by positivity)
  have hbound0 : ∀ y : ℝ, |y| ≤ y₀ →
      |(realPartialFenchelConjugate (fpfPotential Real.sin 0 0) 0 y).toReal -
        ((1 / 2 : ℝ) * y ^ 2 - (1 / 6 : ℝ) * y ^ 4)| ≤ C * |y| ^ 6 := by
    intro y hy
    have hy1 : |y| ≤ 1 := hy.trans (min_le_left _ _)
    have hyN : |y| ≤ 1 / (4 * (Nsin + 1)) := hy.trans (min_le_right _ _)
    have hsmall : |y| * Nsin + |(0 : ℝ)| * ContDiff.contDiffBoundedNorm 5 (0 : ℝ → ℝ) ≤ 1 / 4 := by
      have h1 : |y| * Nsin ≤ (1 / (4 * (Nsin + 1))) * Nsin :=
        mul_le_mul_of_nonneg_right hyN hNsin
      have h2 : (1 / (4 * (Nsin + 1))) * Nsin ≤ 1 / 4 := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        linarith
      simpa using h1.trans h2
    have hr1 : |y| + |(0 : ℝ)| ≤ 1 := by simpa using hy1
    have hbd := hrem 0 y 0 hsmall hr1
    rw [(fpfConjugatePoly4_and_odd5_sin_zero y).1, (fpfConjugatePoly4_and_odd5_sin_zero y).2,
      add_zero] at hbd
    simpa using hbd
  let y₁ : ℝ := min y₀ (min 1 (1 / (12 * C)))
  have hy₁_pos : 0 < y₁ := lt_min hy₀_pos (lt_min one_pos (by positivity))
  refine ⟨hpoly4, ⟨C, hC, y₀, hy₀_pos, hbound0⟩, ⟨y₁, hy₁_pos, fun y _ hy ↦ ?_⟩⟩
  have hy0 : |y| ≤ y₀ := hy.trans (min_le_left _ _)
  have hy1 : |y| ≤ 1 := hy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hyC : |y| ≤ 1 / (12 * C) := hy.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCy : C * |y| ≤ 1 / 12 := by
    calc C * |y| ≤ C * (1 / (12 * C)) := mul_le_mul_of_nonneg_left hyC hC.le
      _ = 1 / 12 := by field_simp [hC.ne']
  have hCy6 : C * |y| ^ 6 ≤ (1 / 12 : ℝ) * y ^ 4 := by
    have hy4 : |y| ^ 4 = y ^ 4 := by
      calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
        _ = (y ^ 2) ^ 2 := by rw [sq_abs]
        _ = y ^ 4 := by ring
    have hmul : (C * |y|) * |y| ≤ (1 / 12 : ℝ) * 1 :=
      mul_le_mul hCy hy1 (abs_nonneg y) (by norm_num)
    have h6 : C * |y| ^ 6 = ((C * |y|) * |y|) * |y| ^ 4 := by ring
    rw [h6, ← hy4]
    simpa [mul_one] using mul_le_mul_of_nonneg_right hmul (pow_nonneg (abs_nonneg y) 4)
  have hup := (abs_le.mp ((hbound0 y hy0).trans hCy6)).2
  set r := (realPartialFenchelConjugate (fpfPotential Real.sin 0 0) 0 y).toReal
  have hneg : (1 / 12 : ℝ) * y ^ 4 ≤ -(r - (1 / 2 : ℝ) * y ^ 2) := by linarith
  exact hneg.trans (neg_le_abs _)

end FPFErrata

end Papers.arxiv_2203_11869
