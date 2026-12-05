module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Orvieto, Simon Lacoste-Julien,
   Nicolas Loizou, "Dynamics of SGD with Stochastic Polyak Stepsizes: Truly Adaptive Variants
   and Convergence to Exact Solution", arXiv:2205.04583, https://arxiv.org/abs/2205.04583.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04583.BiasDynamics
public import Papers.arxiv_2205_04583.DecSPS
public import Papers.arxiv_2205_04583.NonSmoothAndComparison

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Regularized Logistic Regression Application, Exact Convergence, and Source Discrepancies

This module formalizes the `\ell_2`-regularized binary logistic regression objective from Section 6
of `arXiv:2205.04583v1`, proves its nonnegativity, `L_i`-smoothness (`L_i = ‖a_i‖^2 / 4 + λ`),
`λ`-strong convexity, unique global minimizer, exact asymptotic `DecSPS` convergence to `f(x^*)`,
and a concrete non-interpolated 2D logistic regression witness instantiating both `SPS_max^l` and
`DecSPS`. It also formalizes the sharp bias separation equivalence and counterexample for the
unconditional `\tilde x ≠ x^*` claim in Appendix C.1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_04583.regLogisticComponent`,
  `Papers.arxiv_2205_04583.regLogisticGrad`,
  `Papers.arxiv_2205_04583.regLogisticObj`: component losses, gradients, and empirical objective
  for `\ell_2`-regularized logistic regression on `EuclideanSpace ℝ (Fin d)`.
* `Papers.arxiv_2205_04583.regLogisticComponent_nonneg`,
  `Papers.arxiv_2205_04583.hasFDerivAt_regLogisticComponent`,
  `Papers.arxiv_2205_04583.hasLipschitzGrad_regLogisticComponent`,
  `Papers.arxiv_2205_04583.convexOn_regLogisticComponent`,
  `Papers.arxiv_2205_04583.strongConvexOn_regLogisticComponent`,
  `Papers.arxiv_2205_04583.existsUnique_isMinOn_regLogisticObj`: structural properties and
  unique minimizer existence for regularized logistic regression.
* `Papers.arxiv_2205_04583.decSPS_unbounded_stronglyConvex_tendsto`,
  `Papers.arxiv_2205_04583.regLogistic_spsMaxLB_rate`,
  `Papers.arxiv_2205_04583.regLogistic_decSPS_rate`,
  `Papers.arxiv_2205_04583.regLogistic_decSPS_tendsto`,
  `Papers.arxiv_2205_04583.exists_noninterpolated_fin2_regLogistic_witness`: exact asymptotic
  convergence of `DecSPS`, specialization to regularized logistic regression, and a concrete
  non-interpolated 2D logistic witness with unique minimizer `0` and `f(0) = log 2 > 0`.
* `Papers.arxiv_2205_04583.xTilde_sub_xStar_eq`,
  `Papers.arxiv_2205_04583.xTilde_ne_xStar_iff`,
  `Papers.arxiv_2205_04583.exists_counterexample_prop_bias_unconditional`: exact algebraic
  characterization of `\tilde x ≠ x^*` via pairwise curvature-minimizer cross differences and
  counterexample to the unconditional `\tilde x ≠ x^*` statement in .

## Source correspondence

* Section 6 (, `\ell_2`-regularized logistic loss), Section 5.2, and Appendix C.1 in
  `neurips_2022.tex` (`arXiv:2205.04583v1`).

## Formalization Notes

* In Appendix C.1 (, `neurips_2022.tex`, line
  1020, `arXiv:2205.04583v1`), `\tilde x = n⁻¹ ∑_{i=1}^n x_i^* ≠ (∑_{i=1}^n a_i x_i^*) /
  (∑_{i=1}^n a_i) = x^*` is stated unconditionally for `f_i(x) = (a_i / 2)(x - x_i^*)^2`. When
  all curvatures `a_i` are equal (even if `x_i^*` are distinct, so interpolation fails) or more
  generally when `∑_{i,j} (a_i - a_j)(x_i^* - x_j^*) = 0`, one has `\tilde x = x^*`.
  `Papers.arxiv_2205_04583.exists_counterexample_prop_bias_unconditional` exhibits a concrete
  non-interpolated 2-component counterexample (`a = ![1, 1]`, `x^* = ![1, -1]`) with
  `xTilde = 0 = xStar`, and `Papers.arxiv_2205_04583.xTilde_ne_xStar_iff` proves the sharp
  necessary and sufficient condition.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2205_04583

/-! ### Scalar logistic loss calculus and Lipschitz gradient properties -/

section LogisticScalar

private noncomputable def softplus (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t)

private noncomputable def logisticSigmoid (t : ℝ) : ℝ :=
  Real.exp t / (1 + Real.exp t)

private lemma softplus_nonneg (t : ℝ) : 0 ≤ softplus t := by
  dsimp only [softplus]
  exact Real.log_nonneg (by linarith [Real.exp_pos t])

private lemma hasDerivAt_softplus (t : ℝ) : HasDerivAt softplus (logisticSigmoid t) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp s) (Real.exp t) t := by
    simpa using (Real.hasDerivAt_exp t).const_add 1
  exact h1.log (by positivity)

private lemma hasDerivAt_logisticSigmoid (t : ℝ) :
    HasDerivAt logisticSigmoid (logisticSigmoid t * (1 - logisticSigmoid t)) t := by
  have hden : 1 + Real.exp t ≠ 0 := by positivity
  have hdiv := (Real.hasDerivAt_exp t).div ((Real.hasDerivAt_exp t).const_add 1) hden
  refine hdiv.congr_deriv ?_
  dsimp only [logisticSigmoid]
  field_simp

private lemma logisticSigmoid_pos (t : ℝ) : 0 < logisticSigmoid t := by
  dsimp only [logisticSigmoid]
  positivity

private lemma logisticSigmoid_lt_one (t : ℝ) : logisticSigmoid t < 1 := by
  dsimp only [logisticSigmoid]
  rw [div_lt_one (by positivity)]
  linarith

private lemma deriv_logisticSigmoid_pos (t : ℝ) :
    0 < logisticSigmoid t * (1 - logisticSigmoid t) :=
  mul_pos (logisticSigmoid_pos t) (sub_pos.2 (logisticSigmoid_lt_one t))

private lemma deriv_logisticSigmoid_le_quarter (t : ℝ) :
    logisticSigmoid t * (1 - logisticSigmoid t) ≤ 1 / 4 := by
  have hsq : 0 ≤ (2 * logisticSigmoid t - 1) ^ 2 := sq_nonneg _
  linarith

private lemma strictMono_logisticSigmoid : StrictMono logisticSigmoid :=
  strictMono_of_deriv_pos fun t ↦ (hasDerivAt_logisticSigmoid t).deriv ▸
    deriv_logisticSigmoid_pos t

private lemma abs_logisticSigmoid_sub_le (u v : ℝ) :
    |logisticSigmoid u - logisticSigmoid v| ≤ (1 / 4 : ℝ) * |u - v| := by
  rcases le_total u v with huv | hvu
  · rcases eq_or_lt_of_le huv with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope logisticSigmoid
        (fun t ↦ logisticSigmoid t * (1 - logisticSigmoid t)) hlt
        (fun t _ ↦ (hasDerivAt_logisticSigmoid t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_logisticSigmoid t)
      have hsub_pos : 0 < v - u := sub_pos.2 hlt
      have hdiff : logisticSigmoid v - logisticSigmoid u =
          (logisticSigmoid c * (1 - logisticSigmoid c)) * (v - u) := by
        rw [eq_div_iff hsub_pos.ne'] at hc
        exact hc.symm
      rw [← neg_sub (logisticSigmoid v) (logisticSigmoid u), abs_neg,
        abs_of_pos (sub_pos.2 (strictMono_logisticSigmoid hlt)),
        ← neg_sub v u, abs_neg, abs_of_pos hsub_pos, hdiff]
      exact mul_le_mul_of_nonneg_right (deriv_logisticSigmoid_le_quarter c) hsub_pos.le
  · rcases eq_or_lt_of_le hvu with rfl | hlt
    · simp
    · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope logisticSigmoid
        (fun t ↦ logisticSigmoid t * (1 - logisticSigmoid t)) hlt
        (fun t _ ↦ (hasDerivAt_logisticSigmoid t).continuousAt.continuousWithinAt)
        (fun t _ ↦ hasDerivAt_logisticSigmoid t)
      have hsub_pos : 0 < u - v := sub_pos.2 hlt
      have hdiff : logisticSigmoid u - logisticSigmoid v =
          (logisticSigmoid c * (1 - logisticSigmoid c)) * (u - v) := by
        rw [eq_div_iff hsub_pos.ne'] at hc
        exact hc.symm
      rw [abs_of_pos (sub_pos.2 (strictMono_logisticSigmoid hlt)), abs_of_pos hsub_pos, hdiff]
      exact mul_le_mul_of_nonneg_right (deriv_logisticSigmoid_le_quarter c) hsub_pos.le

private lemma convexOn_softplus : ConvexOn ℝ univ softplus :=
  (PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge (m := (0 : ℝ)) convex_univ
    (fun t _ ↦ hasDerivAt_softplus t) (fun t _ ↦ hasDerivAt_logisticSigmoid t)
    (fun t _ ↦ (deriv_logisticSigmoid_pos t).le)).convexOn fun r ↦
      mul_nonneg (div_nonneg (le_refl (0 : ℝ)) zero_le_two) (sq_nonneg r)

end LogisticScalar

/-! ### Regularized logistic regression objective on Euclidean space -/

section RegLogistic

variable {d n : ℕ}

/-- Component loss `f_i(x) = log(1 + exp(y_i * ⟪a_i, x⟫)) + (λ / 2) * ‖x‖^2` for
`\ell_2`-regularized binary logistic regression on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def regLogisticComponent (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.log (1 + Real.exp (y i * ⟪a i, x⟫_ℝ)) + (lam / 2) * ‖x‖ ^ 2

/-- Defining formula for `Papers.arxiv_2205_04583.regLogisticComponent`. -/
theorem regLogisticComponent_def (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    regLogisticComponent a y lam i x =
      Real.log (1 + Real.exp (y i * ⟪a i, x⟫_ℝ)) + (lam / 2) * ‖x‖ ^ 2 := rfl

/-- Gradient `∇f_i(x) = (y_i * σ(y_i * ⟪a_i, x⟫)) • a_i + λ • x` of the `\ell_2`-regularized
binary logistic regression component loss. -/
noncomputable def regLogisticGrad (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (y i * (Real.exp (y i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (y i * ⟪a i, x⟫_ℝ)))) • a i + lam • x

/-- Defining formula for `Papers.arxiv_2205_04583.regLogisticGrad`. -/
theorem regLogisticGrad_def (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    regLogisticGrad a y lam i x =
      (y i * (Real.exp (y i * ⟪a i, x⟫_ℝ) / (1 + Real.exp (y i * ⟪a i, x⟫_ℝ)))) • a i + lam • x :=
  rfl

/-- Full empirical objective `f(x) = n⁻¹ ∑_{i=1}^n f_i(x)` for `\ell_2`-regularized binary
logistic regression. -/
noncomputable def regLogisticObj (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  fullObj (regLogisticComponent a y lam) x

/-- Defining formula for `Papers.arxiv_2205_04583.regLogisticObj`. -/
theorem regLogisticObj_def (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regLogisticObj a y lam x = fullObj (regLogisticComponent a y lam) x := rfl

/-- Nonnegativity of every component loss `regLogisticComponent` when `0 ≤ λ`. -/
theorem regLogisticComponent_nonneg (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ regLogisticComponent a y lam i x := by
  rw [regLogisticComponent_def]
  exact add_nonneg (softplus_nonneg _) (mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg _))

/-- Fréchet derivative of `regLogisticComponent a y lam i` at every `x`. -/
theorem hasFDerivAt_regLogisticComponent (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (lam : ℝ) (i : Fin n) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (regLogisticComponent a y lam i) (innerSL ℝ (regLogisticGrad a y lam i x)) x := by
  let lin : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := y i • innerSL ℝ (a i)
  have hlin_apply : ∀ z : EuclideanSpace ℝ (Fin d), lin z = y i * ⟪a i, z⟫_ℝ := fun z ↦ by
    simp [lin, smul_eq_mul]
  have h1 : HasFDerivAt (fun z ↦ softplus (y i * ⟪a i, z⟫_ℝ))
      (logisticSigmoid (y i * ⟪a i, x⟫_ℝ) • lin) x := by
    have hsp := (hasDerivAt_softplus (y i * ⟪a i, x⟫_ℝ)).comp_hasFDerivAt x lin.hasFDerivAt
    simpa only [Function.comp_def, hlin_apply] using hsp
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (lam / 2) * ‖z‖ ^ 2)
      ((lam / 2) • (2 • innerSL ℝ x)) x :=
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_smul (lam / 2)
  refine (h1.add h2).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, lin, innerSL_apply_apply, regLogisticGrad_def,
    logisticSigmoid, inner_add_left, real_inner_smul_left, nsmul_eq_mul, smul_eq_mul]
  ring

/-- Global `L_i`-smoothness of `regLogisticComponent a y lam i` with
`L_i = ‖a_i‖^2 / 4 + λ` whenever `0 ≤ λ` and `|y_i| ≤ 1` (in particular for `y_i ∈ {-1, 1}`). -/
theorem hasLipschitzGrad_regLogisticComponent (a : Fin n → EuclideanSpace ℝ (Fin d))
    {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1) {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin n) :
    TauCeti.HasLipschitzGrad (‖a i‖ ^ 2 / 4 + lam)
      (regLogisticComponent a y lam i) (regLogisticGrad a y lam i) := by
  refine ⟨by positivity, hasFDerivAt_regLogisticComponent a y lam i, fun u v ↦ ?_⟩
  have hdiff : regLogisticGrad a y lam i u - regLogisticGrad a y lam i v =
      (y i * (logisticSigmoid (y i * ⟪a i, u⟫_ℝ) -
          logisticSigmoid (y i * ⟪a i, v⟫_ℝ))) • a i +
        lam • (u - v) := by
    simp only [regLogisticGrad_def, logisticSigmoid]
    module
  have hsig := abs_logisticSigmoid_sub_le (y i * ⟪a i, u⟫_ℝ) (y i * ⟪a i, v⟫_ℝ)
  have harg :
      |y i * ⟪a i, u⟫_ℝ - y i * ⟪a i, v⟫_ℝ| ≤ |y i| * (‖a i‖ * ‖u - v‖) := by
    rw [← mul_sub, abs_mul, ← inner_sub_right]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (a i) (u - v)) (abs_nonneg _)
  have hy2 : |y i| * |y i| ≤ 1 := by
    nlinarith [abs_nonneg (y i), hy i]
  have hterm1 :
      ‖(y i * (logisticSigmoid (y i * ⟪a i, u⟫_ℝ) -
          logisticSigmoid (y i * ⟪a i, v⟫_ℝ))) • a i‖ ≤
        (‖a i‖ ^ 2 / 4) * ‖u - v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |y i| * |logisticSigmoid (y i * ⟪a i, u⟫_ℝ) -
            logisticSigmoid (y i * ⟪a i, v⟫_ℝ)| * ‖a i‖
        ≤ |y i| * ((1 / 4 : ℝ) * (|y i| * (‖a i‖ * ‖u - v‖))) * ‖a i‖ := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hsig.trans (mul_le_mul_of_nonneg_left harg (by positivity)))
              (abs_nonneg _))
            (norm_nonneg _)
      _ = (|y i| * |y i|) * ((‖a i‖ ^ 2 / 4) * ‖u - v‖) := by ring
      _ ≤ 1 * ((‖a i‖ ^ 2 / 4) * ‖u - v‖) := by
          exact mul_le_mul_of_nonneg_right hy2 (by positivity)
      _ = (‖a i‖ ^ 2 / 4) * ‖u - v‖ := one_mul _
  have hterm2 : ‖lam • (u - v)‖ ≤ lam * ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg hlam]
  rw [hdiff]
  calc ‖(y i * (logisticSigmoid (y i * ⟪a i, u⟫_ℝ) -
          logisticSigmoid (y i * ⟪a i, v⟫_ℝ))) • a i + lam • (u - v)‖
      ≤ ‖(y i * (logisticSigmoid (y i * ⟪a i, u⟫_ℝ) -
          logisticSigmoid (y i * ⟪a i, v⟫_ℝ))) • a i‖ + ‖lam • (u - v)‖ := norm_add_le _ _
    _ ≤ (‖a i‖ ^ 2 / 4) * ‖u - v‖ + lam * ‖u - v‖ := add_le_add hterm1 hterm2
    _ = (‖a i‖ ^ 2 / 4 + lam) * ‖u - v‖ := by ring

/-- Convexity of the unregularized logistic component `x ↦ log(1 + exp(y_i * ⟪a_i, x⟫))`. -/
theorem convexOn_logisticComponent (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (i : Fin n) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.log (1 + Real.exp (y i * ⟪a i, x⟫_ℝ))) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  have harg : y i * ⟪a i, s • u + t • v⟫_ℝ =
      s * (y i * ⟪a i, u⟫_ℝ) + t * (y i * ⟪a i, v⟫_ℝ) := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    ring
  change softplus (y i * ⟪a i, s • u + t • v⟫_ℝ) ≤
    s * softplus (y i * ⟪a i, u⟫_ℝ) + t * softplus (y i * ⟪a i, v⟫_ℝ)
  rw [harg]
  exact convexOn_softplus.2 (mem_univ _) (mem_univ _) hs ht hst

private lemma strongConvexOn_half_mul_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (m : ℝ) :
    StrongConvexOn univ m (fun x : E ↦ m / 2 * ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun u _ v _ s t _ _ hst ↦ ?_⟩
  have hadd : ‖s • u + t • v‖ ^ 2 =
      s ^ 2 * ‖u‖ ^ 2 + 2 * s * t * ⟪u, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
    ring
  have huv : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := norm_sub_sq_real u v
  change m / 2 * ‖s • u + t • v‖ ^ 2 ≤
    s * (m / 2 * ‖u‖ ^ 2) + t * (m / 2 * ‖v‖ ^ 2) - s * t * (m / 2 * ‖u - v‖ ^ 2)
  rw [hadd, huv]
  have hs0 : s - s ^ 2 - s * t = 0 := by
    calc s - s ^ 2 - s * t = s * (1 - (s + t)) := by ring
      _ = 0 := by rw [hst, sub_self, mul_zero]
  have ht0 : t - t ^ 2 - s * t = 0 := by
    calc t - t ^ 2 - s * t = t * (1 - (s + t)) := by ring
      _ = 0 := by rw [hst, sub_self, mul_zero]
  have hid :
      s * (m / 2 * ‖u‖ ^ 2) + t * (m / 2 * ‖v‖ ^ 2) -
        s * t * (m / 2 * (‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2)) -
        m / 2 * (s ^ 2 * ‖u‖ ^ 2 + 2 * s * t * ⟪u, v⟫_ℝ + t ^ 2 * ‖v‖ ^ 2) =
      m / 2 * ((s - s ^ 2 - s * t) * ‖u‖ ^ 2 + (t - t ^ 2 - s * t) * ‖v‖ ^ 2) := by ring
  rw [hs0, ht0, zero_mul, zero_mul, add_zero, mul_zero] at hid
  linarith

/-- Global `λ`-strong convexity of `regLogisticComponent a y lam i` for any `λ : ℝ`. -/
theorem strongConvexOn_regLogisticComponent (a : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (lam : ℝ) (i : Fin n) :
    StrongConvexOn univ lam (regLogisticComponent a y lam i) := by
  refine ⟨convex_univ, fun u _ v _ s t hs ht hst ↦ ?_⟩
  have hlog := (convexOn_logisticComponent a y i).2 (mem_univ u) (mem_univ v) hs ht hst
  have hq := (strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin d)) lam).2
    (mem_univ u) (mem_univ v) hs ht hst
  simp only [regLogisticComponent_def, smul_eq_mul] at hlog hq ⊢
  linarith

/-- Global convexity of `regLogisticComponent a y lam i` whenever `0 ≤ λ`. -/
theorem convexOn_regLogisticComponent (a : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {lam : ℝ} (hlam : 0 ≤ lam) (i : Fin n) :
    ConvexOn ℝ univ (regLogisticComponent a y lam i) :=
  (strongConvexOn_regLogisticComponent a y lam i).convexOn fun r ↦
    mul_nonneg (div_nonneg hlam zero_le_two) (sq_nonneg r)

/-- Existence and uniqueness of the global minimizer `x^*` of `regLogisticObj a y lam` when
`0 < n`, `0 < λ`, and `|y_i| ≤ 1`. -/
theorem existsUnique_isMinOn_regLogisticObj (hn : 0 < n)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃! xStar : EuclideanSpace ℝ (Fin d), IsMinOn (regLogisticObj a y lam) univ xStar := by
  have hstrong : StrongConvexOn univ lam (fullObj (regLogisticComponent a y lam)) :=
    strongConvexOn_univ_fullObj hn (regLogisticComponent a y lam)
      (strongConvexOn_regLogisticComponent a y lam)
  have hsmooth : TauCeti.HasLipschitzGrad
      (maxSmooth hn (fun i ↦ ‖a i‖ ^ 2 / 4 + lam))
      (fullObj (regLogisticComponent a y lam)) (fullGrad (regLogisticGrad a y lam)) :=
    hasLipschitzGrad_fullObj hn (regLogisticComponent a y lam) (regLogisticGrad a y lam)
      (fun i ↦ (hasLipschitzGrad_regLogisticComponent a hy hlam.le i).mono
        (le_maxSmooth hn (fun j ↦ ‖a j‖ ^ 2 / 4 + lam) i))
  exact existsUnique_isMinOn_of_strongConvexOn_of_hasLipschitzGrad hlam hstrong hsmooth

end RegLogistic

/-! ### Exact DecSPS convergence and logistic regression instantiation -/

section LogisticConvergence

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun K : ℕ ↦ Real.sqrt K) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun K hK ↦
    (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (y := (K : ℝ)) (Nat.ceil_le.1 hK))⟩

/-- Exact asymptotic convergence `E[f(x̄^K) - f(x^*)] → 0` as `K → ∞` for `DecSPS` with
`c_k = √(k + 1)` under componentwise strong convexity and smoothness (without bounded-domain
assumptions). -/
theorem decSPS_unbounded_stronglyConvex_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    {f : Fin n → H → ℝ} {g : Fin n → H → H} (lStar : Finset (Fin n) → ℝ)
    {μ L : Fin n → ℝ} (hμ : ∀ i, 0 < μ i) (hstrong : ∀ i, StrongConvexOn univ (μ i) (f i))
    (hL : ∀ i, 0 < L i) (hsmooth : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (g i))
    {γ_b : ℝ} (hγb : 0 < γ_b) (hlStar : ∀ S ∈ batchFinset n B, ∀ y, lStar S ≤ batchObj f S y)
    (x₀ : H) {xStar : H} (hmin : IsMinOn (fullObj f) univ xStar) :
    Tendsto (fun K : ℕ ↦ ∫ ω, (fullObj f (cesaroIter
          (decSPSIter f g lStar (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω) K) -
        fullObj f xStar) ∂(iidBatchMeasure n B))
      atTop (𝓝 0) := by
  have _ : IsProbabilityMeasure (iidBatchMeasure n B) := isProbabilityMeasure_iidBatchMeasure hBn
  let C : ℝ := 2 * decSmoothTilde hn L (Real.sqrt ((0 : ℝ) + 1)) γ_b *
      decSPSMaxRadiusSq hn B f lStar μ L γ_b x₀ xStar + 2 * sigmaHatSq f lStar xStar B
  have hzero : Tendsto (fun K : ℕ ↦ C / Real.sqrt K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with K _
    exact integral_nonneg fun ω ↦ sub_nonneg.2 (hmin (mem_univ _))
  · filter_upwards [eventually_ge_atTop 1] with K hK
    exact decSPS_unbounded_stronglyConvex_rate hn hB1 hBn hK lStar hμ hstrong hL hsmooth
      hγb hlStar x₀ hmin

/-- Linear convergence to a neighborhood of size proportional to `f(x^*)` for `SPS_max^l` with
`lStar = 0` applied to `\ell_2`-regularized logistic regression. -/
theorem regLogistic_spsMaxLB_rate {d n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1)
    {lam c γ_b : ℝ} (hlam : 0 < lam) (hc : 1 / 2 ≤ c) (hγb : 0 < γ_b)
    (x₀ xStar : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    let f := regLogisticComponent a y lam
    let g := regLogisticGrad a y lam
    let L : Fin n → ℝ := fun i ↦ ‖a i‖ ^ 2 / 4 + lam
    ∫ ω, ‖spsMaxLBIter f g (fun _ ↦ 0) c γ_b x₀ ω k - xStar‖ ^ 2
        ∂(iidBatchMeasure n B) ≤
      (1 - lam * min (1 / (2 * c * maxSmooth hn L)) γ_b) ^ k * ‖x₀ - xStar‖ ^ 2 +
        2 * γ_b * fullObj f xStar / (lam * min (1 / (2 * c * maxSmooth hn L)) γ_b) := by
  intro f g L
  exact spsMaxLB_nonneg_stronglyConvex_rate hn hB1 hBn hc hγb hlam
    (fun _ ↦ by positivity)
    (convexOn_regLogisticComponent a y hlam.le)
    (hasLipschitzGrad_regLogisticComponent a hy hlam.le)
    (strongConvexOn_univ_fullObj hn f (strongConvexOn_regLogisticComponent a y lam))
    (regLogisticComponent_nonneg a y hlam.le)
    x₀ xStar k

/-- Explicit `O(1 / √K)` convergence rate to the exact minimizer `x^*` for `DecSPS` with
`lStar = 0` and `c_k = √(k + 1)` applied to `\ell_2`-regularized logistic regression without
bounded-domain assumptions. -/
theorem regLogistic_decSPS_rate {d n B K : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (hK : 0 < K) (a : Fin n → EuclideanSpace ℝ (Fin d)) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1)
    {lam γ_b : ℝ} (hlam : 0 < lam) (hγb : 0 < γ_b)
    (x₀ : EuclideanSpace ℝ (Fin d)) {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (regLogisticObj a y lam) univ xStar) :
    let f := regLogisticComponent a y lam
    let g := regLogisticGrad a y lam
    let L : Fin n → ℝ := fun i ↦ ‖a i‖ ^ 2 / 4 + lam
    ∫ ω, (regLogisticObj a y lam (cesaroIter
          (decSPSIter f g (fun _ ↦ 0) (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω) K) -
        regLogisticObj a y lam xStar) ∂(iidBatchMeasure n B) ≤
      (2 * decSmoothTilde hn L (Real.sqrt ((0 : ℝ) + 1)) γ_b *
            decSPSMaxRadiusSq hn B f (fun _ ↦ 0) (fun _ ↦ lam) L γ_b x₀ xStar +
          2 * sigmaHatSq f (fun _ ↦ 0) xStar B) /
        Real.sqrt K := by
  intro f g L
  exact decSPS_unbounded_stronglyConvex_rate hn hB1 hBn hK (fun _ ↦ 0)
    (fun _ ↦ hlam) (strongConvexOn_regLogisticComponent a y lam)
    (fun _ ↦ by positivity)
    (hasLipschitzGrad_regLogisticComponent a hy hlam.le)
    hγb
    (fun S _ z ↦ by
      rw [batchObj_def]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ regLogisticComponent_nonneg a y hlam.le i z))
    x₀ hmin

/-- Asymptotic convergence `E[f(x̄^K) - f(x^*)] → 0` as `K → ∞` for `DecSPS` with `lStar = 0`
and `c_k = √(k + 1)` on `\ell_2`-regularized logistic regression. -/
theorem regLogistic_decSPS_tendsto {d n B : ℕ} (hn : 0 < n) (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (a : Fin n → EuclideanSpace ℝ (Fin d)) {y : Fin n → ℝ} (hy : ∀ i, |y i| ≤ 1)
    {lam γ_b : ℝ} (hlam : 0 < lam) (hγb : 0 < γ_b)
    (x₀ : EuclideanSpace ℝ (Fin d)) {xStar : EuclideanSpace ℝ (Fin d)}
    (hmin : IsMinOn (regLogisticObj a y lam) univ xStar) :
    let f := regLogisticComponent a y lam
    let g := regLogisticGrad a y lam
    Tendsto (fun K : ℕ ↦ ∫ ω, (regLogisticObj a y lam (cesaroIter
          (decSPSIter f g (fun _ ↦ 0) (fun k ↦ Real.sqrt ((k : ℝ) + 1)) γ_b x₀ ω) K) -
        regLogisticObj a y lam xStar) ∂(iidBatchMeasure n B))
      atTop (𝓝 0) := by
  intro f g
  exact decSPS_unbounded_stronglyConvex_tendsto hn hB1 hBn (fun _ ↦ 0)
    (fun _ ↦ hlam) (strongConvexOn_regLogisticComponent a y lam)
    (fun _ ↦ by positivity)
    (hasLipschitzGrad_regLogisticComponent a hy hlam.le)
    hγb
    (fun S _ z ↦ by
      rw [batchObj_def]
      exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun i _ ↦ regLogisticComponent_nonneg a y hlam.le i z))
    x₀ hmin

/-- Concrete non-interpolated 2D `\ell_2`-regularized logistic regression witness on
`EuclideanSpace ℝ (Fin 2)` with `a_0 = a_1 = (1, 0)`, `y_0 = 1`, `y_1 = -1`, and `λ = 1`:
the unique global minimizer is `x^* = 0` with `f(0) = log 2 > 0` (non-interpolated, nonzero
minimizer gradients `‖∇f_i(0)‖ = 1 / 2`), all component losses are nonnegative, and both
`regLogistic_spsMaxLB_rate` and `regLogistic_decSPS_tendsto` apply simultaneously. -/
theorem exists_noninterpolated_fin2_regLogistic_witness :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ) (lam : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)),
      (∀ i, |y i| ≤ 1) ∧ 0 < lam ∧
      (∀ i z, 0 ≤ regLogisticComponent a y lam i z) ∧
      (∀ i, TauCeti.HasLipschitzGrad (5 / 4 : ℝ)
        (regLogisticComponent a y lam i) (regLogisticGrad a y lam i)) ∧
      (∀ i, StrongConvexOn univ lam (regLogisticComponent a y lam i)) ∧
      IsMinOn (regLogisticObj a y lam) univ xStar ∧
      (∀ z, IsMinOn (regLogisticObj a y lam) univ z → z = xStar) ∧
      regLogisticObj a y lam xStar = Real.log 2 ∧
      0 < regLogisticObj a y lam xStar ∧
      (∀ i, regLogisticGrad a y lam i xStar ≠ 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀_norm : ‖e₀‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [e₀]
  let a : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
  let y : Fin 2 → ℝ := ![1, -1]
  have hy : ∀ i : Fin 2, |y i| ≤ 1 := by
    intro i
    fin_cases i <;> norm_num [y]
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad (5 / 4 : ℝ)
      (regLogisticComponent a y 1 i) (regLogisticGrad a y 1 i) := by
    intro i
    have hL : ‖a i‖ ^ 2 / 4 + (1 : ℝ) = 5 / 4 := by
      dsimp only [a]
      rw [he₀_norm]
      norm_num
    simpa [hL] using hasLipschitzGrad_regLogisticComponent a hy zero_le_one i
  have hstrong_full : StrongConvexOn univ (1 : ℝ) (regLogisticObj a y 1) :=
    strongConvexOn_univ_fullObj (by decide : 0 < 2) (regLogisticComponent a y 1)
      (strongConvexOn_regLogisticComponent a y 1)
  have hgrad0 : fullGrad (regLogisticGrad a y 1) 0 = 0 := by
    rw [fullGrad_def, Fin.sum_univ_two]
    simp only [regLogisticGrad_def, inner_zero_right, mul_zero, Real.exp_zero, smul_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, a, y]
    norm_num
  have hmin0 : IsMinOn (regLogisticObj a y 1) univ 0 := by
    intro z _
    have hsmooth_full : TauCeti.HasLipschitzGrad (5 / 4 : ℝ)
        (regLogisticObj a y 1) (fullGrad (regLogisticGrad a y 1)) :=
      hasLipschitzGrad_fullObj (by decide : 0 < 2) (regLogisticComponent a y 1)
        (regLogisticGrad a y 1) hsmooth
    have htan := hstrong_full.add_inner_add_half_le_of_hasFDerivAt
      (hsmooth_full.hasFDerivAt 0) z
    rw [hgrad0, inner_zero_left, add_zero, sub_zero] at htan
    exact htan.trans' (le_add_of_nonneg_right (by positivity))
  have huniq : ∀ z : EuclideanSpace ℝ (Fin 2), IsMinOn (regLogisticObj a y 1) univ z → z = 0 := by
    intro z hz
    have hle := hstrong_full.half_mul_norm_sub_sq_le_of_isMin hmin0 z
    have hle0 : regLogisticObj a y 1 z ≤ regLogisticObj a y 1 0 := hz (mem_univ 0)
    have hnorm0 : ‖z - 0‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖z - 0‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm0))
  have hval0 : regLogisticObj a y 1 0 = Real.log 2 := by
    rw [regLogisticObj_def, fullObj_def, Fin.sum_univ_two]
    simp only [regLogisticComponent_def, inner_zero_right, mul_zero, Real.exp_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, a, y]
    norm_num
    ring
  have hgrad_ne : ∀ i : Fin 2, regLogisticGrad a y 1 i 0 ≠ 0 := by
    intro i hzi
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero, zero_pow two_ne_zero] at he₀_norm
      norm_num at he₀_norm
    fin_cases i
    · have h1 : ((1 / 2 : ℝ) • e₀) = 0 := by
        simpa [regLogisticGrad_def, a, y] using hzi
      exact he₀_ne ((smul_eq_zero.1 h1).resolve_left (by norm_num))
    · have h1 : ((-1 / 2 : ℝ) • e₀) = 0 := by
        simpa [regLogisticGrad_def, a, y] using hzi
      exact he₀_ne ((smul_eq_zero.1 h1).resolve_left (by norm_num))
  exact ⟨a, y, 1, 0, hy, zero_lt_one, regLogisticComponent_nonneg a y zero_le_one, hsmooth,
    strongConvexOn_regLogisticComponent a y 1, hmin0, huniq, hval0,
    hval0 ▸ Real.log_pos one_lt_two, hgrad_ne⟩

end LogisticConvergence

/-! ### Sharp characterization and counterexample for Proposition 2 -/

section BiasErratum

/-- Exact algebraic decomposition of the bias `x̃ - x^*` in 1D finite-sum quadratics:
`x̃ - x^* = (2 * n * ∑_{i=1}^n a_i)⁻¹ * ∑_{i=1}^n ∑_{j=1}^n (a_j - a_i) * (x_i^* - x_j^*)`. -/
theorem xTilde_sub_xStar_eq {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∑ i : Fin n, a i ≠ 0) (xMin : Fin n → ℝ) :
    xTilde xMin - xStar a xMin =
      ((2 : ℝ) * (n : ℝ) * ∑ i : Fin n, a i)⁻¹ *
        ∑ i : Fin n, ∑ j : Fin n, (a j - a i) * (xMin i - xMin j) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hsum_ident :
      ∑ i : Fin n, ∑ j : Fin n, (a j - a i) * (xMin i - xMin j) =
        2 * ((∑ j : Fin n, a j) * (∑ i : Fin n, xMin i) -
          (n : ℝ) * ∑ i : Fin n, a i * xMin i) := by
    have hsplit : ∀ i j : Fin n, (a j - a i) * (xMin i - xMin j) =
        a j * xMin i - a j * xMin j - a i * xMin i + a i * xMin j := fun i j ↦ by ring
    have h1 : (∑ i : Fin n, ∑ j : Fin n, a j * xMin i) =
        (∑ j : Fin n, a j) * ∑ i : Fin n, xMin i := by
      simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h2 : (∑ _i : Fin n, ∑ j : Fin n, a j * xMin j) =
        (n : ℝ) * ∑ j : Fin n, a j * xMin j := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ i : Fin n, ∑ _j : Fin n, a i * xMin i) =
        (n : ℝ) * ∑ i : Fin n, a i * xMin i := by
      simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    have h4 : (∑ i : Fin n, ∑ j : Fin n, a i * xMin j) =
        (∑ i : Fin n, a i) * ∑ j : Fin n, xMin j := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2, h3, h4]
    ring
  rw [xTilde_def, xStar_def, hsum_ident]
  field_simp

/-- Necessary and sufficient condition for `x̃ ≠ x^*` in 1D finite-sum quadratics with `0 < n`
and `∑_{i=1}^n a_i ≠ 0`: `x̃ ≠ x^*` holds if and only if
`∑_{i=1}^n ∑_{j=1}^n (a_i - a_j) * (x_i^* - x_j^*) ≠ 0`. -/
theorem xTilde_ne_xStar_iff {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ}
    (ha : ∑ i : Fin n, a i ≠ 0) (xMin : Fin n → ℝ) :
    xTilde xMin ≠ xStar a xMin ↔
      ∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (xMin i - xMin j) ≠ 0 := by
  have hden : ((2 : ℝ) * (n : ℝ) * ∑ i : Fin n, a i)⁻¹ ≠ 0 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    exact inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hn0) ha)
  have hsym : ∑ i : Fin n, ∑ j : Fin n, (a j - a i) * (xMin i - xMin j) =
      -(∑ i : Fin n, ∑ j : Fin n, (a i - a j) * (xMin i - xMin j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [← sub_ne_zero, xTilde_sub_xStar_eq hn ha xMin, hsym, mul_neg, neg_ne_zero,
    mul_ne_zero_iff_left hden]

/-- Counterexample refuting the unconditional `x̃ ≠ x^*` assertion in the 1D quadratic bias
statement: for `n = 2` with positive curvatures `a = ![1, 1]` and distinct
component minimizers `x^* = ![1, -1]` (so interpolation fails), every hypothesis holds, yet
`x̃ = 0 = x^*`. -/
theorem exists_counterexample_prop_bias_unconditional :
    ∃ (n : ℕ) (a xMin : Fin n → ℝ),
      0 < n ∧ (∀ i, 0 < a i) ∧ (∃ i j, xMin i ≠ xMin j) ∧
      xTilde xMin = xStar a xMin := by
  refine ⟨2, ![1, 1], ![1, -1], by decide, Fin.forall_fin_two.2 ⟨zero_lt_one, zero_lt_one⟩,
    ⟨0, 1, by norm_num⟩, ?_⟩
  simp [xTilde_def, xStar_def, Fin.sum_univ_two]

end BiasErratum

/-! ### Sharp-growth differentiability inconsistency and 2D non-smooth witness -/

section AsiDuchiSharpErratum

/-- Inconsistency of global Fréchet differentiability with shared minimizers (`f_S(x^*) = 0`)
and sharp growth on any nontrivial inner product
space: if `f_i` are differentiable (`HasFDerivAt (f i) (innerSL ℝ (g i x)) x`), `1 ≤ B ≤ n`,
`f_S(x^*) = 0` is minimal for every `B`-element batch `S`, and sharp growth holds with
`0 < lam₀, 0 < lam₁`, then `False`. -/
theorem asiDuchi_sharp_growth_differentiable_inconsistent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {n B : ℕ} (hB1 : 1 ≤ B) (hBn : B ≤ n)
    (f : Fin n → H → ℝ) (g : Fin n → H → H)
    (hg : ∀ i x, HasFDerivAt (f i) (innerSL ℝ (g i x)) x) (xStar : H)
    (hinterp : ∀ S ∈ batchFinset n B, IsMinOn (batchObj f S) univ xStar ∧ batchObj f S xStar = 0)
    {lam₀ lam₁ : ℝ} (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hsharp : ∀ (α : ℝ) (x : H), 0 < α →
      min (lam₀ * α) (lam₁ * ‖x - xStar‖) * ‖x - xStar‖ ≤
        (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
          min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2)) :
    False := by
  have hS_fderiv : ∀ S ∈ batchFinset n B, HasFDerivAt (batchObj f S) (0 : H →L[ℝ] ℝ) xStar := by
    intro S hS
    have hfd0 := hasFDerivAt_batchObj f g S xStar fun i _ ↦ hg i xStar
    have hmin_loc : IsLocalMin (batchObj f S) xStar := (hinterp S hS).1.isLocalMin Filter.univ_mem
    rwa [hmin_loc.hasFDerivAt_eq_zero hfd0] at hfd0
  have hfull_xStar : fullObj f xStar = 0 := by
    rw [← batchObj_powersetCard_eq f hB1 hBn xStar,
      Finset.sum_eq_zero fun S hS ↦ (hinterp S hS).2, mul_zero]
  have hfull_fderiv : HasFDerivAt (fullObj f) (0 : H →L[ℝ] ℝ) xStar := by
    have hsum := HasFDerivAt.sum fun S (hS : S ∈ batchFinset n B) ↦ hS_fderiv S hS
    simp only [Finset.sum_const_zero] at hsum
    have hscaled := hsum.const_smul (Nat.choose n B : ℝ)⁻¹
    rw [smul_zero] at hscaled
    exact hscaled.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ by simp [batchObj_powersetCard_eq f hB1 hBn x])
  have hbound_nhds := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hfull_fderiv).bound
    (by positivity : 0 < lam₀ / 2)
  rw [Metric.eventually_nhds_iff] at hbound_nhds
  obtain ⟨δ, hδ_pos, hδ⟩ := hbound_nhds
  obtain ⟨w, hw⟩ := exists_ne (0 : H)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  set r : ℝ := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (by positivity) zero_lt_one
  have hr_lt : r < δ := (min_le_left _ _).trans_lt (by linarith)
  set h : H := (r / ‖w‖) • w
  have hh_norm : ‖h‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hw_pos.ne']
  have hh_pos : 0 < ‖h‖ := hh_norm ▸ hr_pos
  have hh_dist : dist h 0 < δ := by simpa [dist_zero_right, hh_norm] using hr_lt
  have hfull_upper : fullObj f (xStar + h) ≤ (lam₀ / 2) * ‖h‖ := by
    have hb := hδ hh_dist
    simp only [hfull_xStar, sub_zero, zero_apply, Real.norm_eq_abs] at hb
    exact (le_abs_self _).trans hb
  set α : ℝ := lam₁ * ‖h‖ / lam₀
  have hα_pos : 0 < α := div_pos (mul_pos hlam₁ hh_pos) hlam₀
  have hsg := hsharp α (xStar + h) hα_pos
  have hsub_eq : (xStar + h) - xStar = h := add_sub_cancel_left xStar h
  rw [hsub_eq] at hsg
  have hlhs : min (lam₀ * α) (lam₁ * ‖h‖) * ‖h‖ = α * (lam₀ * ‖h‖) := by
    have hlam_eq : lam₀ * α = lam₁ * ‖h‖ := by dsimp only [α]; field_simp
    rw [min_eq_left hlam_eq.le]
    ring
  have hrhs : (Nat.choose n B : ℝ)⁻¹ * ∑ S ∈ batchFinset n B,
        min (α * batchObj f S (xStar + h))
          (batchObj f S (xStar + h) ^ 2 / ‖batchGrad g S (xStar + h)‖ ^ 2) ≤
      α * fullObj f (xStar + h) := by
    have hsum_le : ∑ S ∈ batchFinset n B,
          min (α * batchObj f S (xStar + h))
            (batchObj f S (xStar + h) ^ 2 / ‖batchGrad g S (xStar + h)‖ ^ 2) ≤
        ∑ S ∈ batchFinset n B, α * batchObj f S (xStar + h) :=
      Finset.sum_le_sum fun S _ ↦ min_le_left _ _
    have hmul_le := mul_le_mul_of_nonneg_left hsum_le
      (inv_nonneg.2 (Nat.cast_nonneg (Nat.choose n B)))
    rw [← Finset.mul_sum] at hmul_le
    refine hmul_le.trans_eq ?_
    rw [← mul_assoc, mul_comm (Nat.choose n B : ℝ)⁻¹ α, mul_assoc,
      batchObj_powersetCard_eq f hB1 hBn (xStar + h)]
  have hfull_lower : lam₀ * ‖h‖ ≤ fullObj f (xStar + h) :=
    (mul_le_mul_iff_right₀ hα_pos).1 (hlhs ▸ hsg.trans hrhs)
  nlinarith

/-- Non-smooth 2D witness instantiating subdifferential sharp growth and exact asymptotic
convergence `E[‖x^K - 0‖^2] → 0` (`asiDuchi_sharp_growth_tendsto_zero`) for all `0 < α₀` and
`β < 1`: on `EuclideanSpace ℝ (Fin 2)` with `n = 2`, `B = 1`, `f_i(x) = |x_i|`, shared minimizer
`x^* = 0` (`f_S(0) = 0`), and unit-norm subgradients `g_i(x) = sign(x_i) • e_i`, sharp growth holds
with `lam₀ = 1 / 4` and `lam₁ = 1 / 8`. -/
theorem exists_fin2_asiDuchi_sharp_witness :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      (∀ i, ConvexOn ℝ univ (f i)) ∧
      (∀ i x, g i x ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun y ↦ (f i y : EReal)) x) ∧
      (∀ i x, ‖g i x‖ = 1) ∧
      (∀ S ∈ batchFinset 2 1,
        IsMinOn (batchObj f S) univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
          batchObj f S (0 : EuclideanSpace ℝ (Fin 2)) = 0) ∧
      (∀ (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 < α →
        min ((1 / 4 : ℝ) * α) ((1 / 8 : ℝ) * ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖) *
            ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖ ≤
          (Nat.choose 2 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset 2 1,
            min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2)) ∧
      (∀ (α₀ β : ℝ), 0 < α₀ → β < 1 → ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        Tendsto (fun K ↦
            ∫ ω, ‖asiDuchiIter (fun k ↦ α₀ * ((k : ℝ) + 1) ^ (-β)) f g x₀ ω K -
              (0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ∂(iidBatchMeasure 2 1))
          atTop (𝓝 0)) := by
  let e : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦ |x i|
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun i x ↦ if 0 ≤ x i then e i else -e i
  have he_norm : ∀ i : Fin 2, ‖e i‖ = 1 := by
    intro i
    have hsq : ‖e i‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      fin_cases i <;> simp [e]
    nlinarith [norm_nonneg (e i)]
  have he_inner : ∀ (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)), ⟪z, e i⟫_ℝ = z i := by
    intro i z
    fin_cases i <;> simp [PiLp.inner_apply, Fin.sum_univ_two, e]
  have hf_cvx : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := by
    refine fun i ↦ ⟨convex_univ, fun u _ v _ s t hs ht _ ↦ ?_⟩
    change |(s • u + t • v) i| ≤ s * |u i| + t * |v i|
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
  have hg_sub : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)),
      g i x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun y ↦ (f i y : EReal)) x := by
    intro i x
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro y
    rw [innerₗ_apply_apply]
    dsimp only [f, g]
    by_cases hxi : 0 ≤ x i
    · rw [ite_eq_left hxi, he_inner, PiLp.sub_apply, abs_of_nonneg hxi]
      linarith [le_abs_self (y i)]
    · rw [ite_eq_right hxi, inner_neg_right, he_inner, PiLp.sub_apply,
        abs_of_neg (lt_of_not_ge hxi)]
      linarith [neg_le_abs (y i)]
  have hg_norm : ∀ (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)), ‖g i x‖ = 1 := by
    intro i x
    dsimp only [g]
    split_ifs <;> simp [he_norm i]
  have hb21 : batchFinset 2 1 =
      ({({0} : Finset (Fin 2)), ({1} : Finset (Fin 2))} : Finset (Finset (Fin 2))) := by
    decide
  have hinterp : ∀ S ∈ batchFinset 2 1,
      IsMinOn (batchObj f S) univ (0 : EuclideanSpace ℝ (Fin 2)) ∧
        batchObj f S (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
    intro S hS
    rw [hb21, Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with rfl | rfl
    · refine ⟨fun y _ ↦ ?_, by simp [batchObj_singleton, f]⟩
      rw [Set.mem_ofPred_eq, batchObj_singleton, batchObj_singleton]
      simp [f]
    · refine ⟨fun y _ ↦ ?_, by simp [batchObj_singleton, f]⟩
      rw [Set.mem_ofPred_eq, batchObj_singleton, batchObj_singleton]
      simp [f]
  have hsharp : ∀ (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)), 0 < α →
      min ((1 / 4 : ℝ) * α) ((1 / 8 : ℝ) * ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖) *
          ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖ ≤
        (Nat.choose 2 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset 2 1,
          min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2) := by
    intro α x hα
    set u : ℝ := |x 0|
    set v : ℝ := |x 1|
    set d : ℝ := ‖x - (0 : EuclideanSpace ℝ (Fin 2))‖
    have hd_nonneg : 0 ≤ d := norm_nonneg _
    have hd_sq : d ^ 2 = u ^ 2 + v ^ 2 := by
      dsimp only [d, u, v]
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [sq_abs]
    have hhalf_le : d / 2 ≤ u ∨ d / 2 ≤ v := by
      by_contra! hlt
      have hu2 : u ^ 2 < (d / 2) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (x 0)]) hlt.1
      have hv2 : v ^ 2 < (d / 2) ^ 2 := sq_lt_sq' (by linarith [abs_nonneg (x 1)]) hlt.2
      nlinarith [sq_nonneg d]
    have hrhs_eq : (Nat.choose 2 1 : ℝ)⁻¹ * ∑ S ∈ batchFinset 2 1,
          min (α * batchObj f S x) (batchObj f S x ^ 2 / ‖batchGrad g S x‖ ^ 2) =
        (1 / 2 : ℝ) * (min (α * u) (u ^ 2) + min (α * v) (v ^ 2)) := by
      rw [hb21, Finset.sum_pair (by decide), batchObj_singleton, batchObj_singleton,
        batchGrad_singleton, batchGrad_singleton, hg_norm 0 x, hg_norm 1 x]
      norm_num [f, u, v]
    have hmin_eq : min ((1 / 4 : ℝ) * α) ((1 / 8 : ℝ) * d) * d =
        (1 / 2 : ℝ) * min (α * (d / 2)) ((d / 2) ^ 2) := by
      rw [min_mul_of_nonneg _ _ hd_nonneg, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      congr 1 <;> ring
    rw [hrhs_eq, hmin_eq]
    have hu_min_nonneg : 0 ≤ min (α * u) (u ^ 2) := le_min (by positivity) (sq_nonneg u)
    have hv_min_nonneg : 0 ≤ min (α * v) (v ^ 2) := le_min (by positivity) (sq_nonneg v)
    rcases hhalf_le with hdu | hdv
    · have h1 : min (α * (d / 2)) ((d / 2) ^ 2) ≤ min (α * u) (u ^ 2) :=
        min_le_min (mul_le_mul_of_nonneg_left hdu hα.le)
          (sq_le_sq' (by linarith) hdu)
      linarith
    · have h1 : min (α * (d / 2)) ((d / 2) ^ 2) ≤ min (α * v) (v ^ 2) :=
        min_le_min (mul_le_mul_of_nonneg_left hdv hα.le)
          (sq_le_sq' (by linarith) hdv)
      linarith
  refine ⟨f, g, hf_cvx, hg_sub, hg_norm, hinterp, hsharp, fun α₀ β hα₀ hβ x₀ ↦ ?_⟩
  exact asiDuchi_sharp_growth_tendsto_zero (by decide) le_rfl (by decide) f g hg_sub 0 hinterp
    (by norm_num) (by norm_num) hsharp hα₀ hβ x₀

end AsiDuchiSharpErratum

end Papers.arxiv_2205_04583

end
