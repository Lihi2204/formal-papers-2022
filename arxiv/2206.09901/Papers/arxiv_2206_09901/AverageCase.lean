module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Cunha, Gauthier Gidel, Fabian
   Pedregosa, Damien Scieur, Courtney Paquette, "Only Tails Matter: Average-Case Universality
   and Robustness in the Convex Regime", arXiv:2206.09901v2, https://arxiv.org/abs/2206.09901.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Notation
public import TauCeti.Analysis.Matrix.FunctionalCalculus
public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux

import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Average-Case Analysis of First-Order Methods on Random Quadratics

Formalization of the average-case framework, polynomial link, empirical and expected spectral
distributions, expected convergence metrics, and residual-polynomial optimality from
`arXiv:2206.09901v2` (all declarations inside `Papers.arxiv_2206_09901`).

## Main declarations

* `Optimization.quadObj`, `Optimization.quadGrad`, `Optimization.hasGradientAt_quadObj`,
  `Optimization.quadObj_sub_eq`, `Optimization.quadGrad_eq_zero_at_xStar`,
  `Optimization.IsFirstOrderMethod`, `Optimization.ObliviousFOM`, `Optimization.obliviousFOMIter`,
  `Optimization.exists_residualPoly_of_isFirstOrderMethod`, `Optimization.obliviousFOMPoly`,
  `Optimization.momentumMethodIter`, `Optimization.momentumMethodPoly`,
  `Optimization.momentumMethodIter_eq_aeval_momentumMethodPoly`,
  `Optimization.gradDescentFOM`, `Optimization.momentumMethodFOM`.
* `ProbabilityTheory.empiricalSpectralDist`, `ProbabilityTheory.expectedSpectralDist`,
  `ProbabilityTheory.isProbabilityMeasure_expectedSpectralDist`,
  `ProbabilityTheory.ae_pos_expectedSpectralDist`,
  `ProbabilityTheory.integral_expectedSpectralDist_eq_trace`,
  `ProbabilityTheory.expected_sq_norm_sub_eq`, `ProbabilityTheory.expected_quadObj_eq`,
  `ProbabilityTheory.expected_sq_norm_quadGrad_eq`,
  `ProbabilityTheory.expected_metrics_of_normalized_cov`,
  `ProbabilityTheory.ex_twoDimRandomQuad`, `ProbabilityTheory.thm25_missing_dim_counterexample`.
* `Polynomial.optimalResidualPoly`, `Polynomial.integral_optimalResidualPoly_le`,
  `Polynomial.existsUnique_optimalResidualPoly`,
  `Polynomial.optimalResidualPoly_threeTermRecurrence`,
  `Polynomial.optimalResidualPoly_residual_threeTermRecurrence`,
  `Polynomial.optimalResidualPoly_eq_momentumMethodPoly`.

## Source correspondence

* `main.tex` (Section 2, lines 274–383; Appendix A, lines 700–752):
  Problem 2.1 (`main.tex:282–288`), FOM definition (Eq. (1), `main.tex:294–296`),
  Proposition 2.2 (`main.tex:306–312`), Remark 2.3 (`main.tex:316–326`),
  Definition 2.4 (ESD, `main.tex:333–345`), Theorem 2.5 (`main.tex:350–358`, repaired), and
  Proposition 2.6 (`main.tex:364–371`).

## Formalization notes

* Theorem 2.5 (`main.tex:350–358, 700–726` of `arXiv:2206.09901v2`): under
  $\mathbb{E}[(\mathbf{x}_0 - \mathbf{x}^\star)(\mathbf{x}_0 - \mathbf{x}^\star)^\top] = R^2 I_d$,
  the normalized empirical spectral distribution
  $\mu_H = \frac{1}{d}\sum_{i=1}^d \delta_{\lambda_i}$ gives
  $\mathbb{E}[\mathrm{tr}(g(H))] = d \int g(\lambda)\,d\mu(\lambda)$, introducing a dimension
  factor $d$ in all three convergence metrics (`ProbabilityTheory.expected_sq_norm_sub_eq`,
  `ProbabilityTheory.expected_quadObj_eq`, `ProbabilityTheory.expected_sq_norm_quadGrad_eq`,
  witnessed at $d = 2$ by `ProbabilityTheory.ex_twoDimRandomQuad`); the formulas without $d$ hold
  under normalized covariance $(R^2 / d) I_d$
  (`ProbabilityTheory.expected_metrics_of_normalized_cov`).
-/

public section
noncomputable section
open scoped ENNReal Gradient InnerProductSpace Matrix Polynomial ProbabilityTheory

namespace Papers.arxiv_2206_09901

/-! ### 1. Quadratic Objectives, Gradients, and First-Order Methods -/
namespace Optimization
section QuadraticObjective
variable {d : ℕ}

/-- Quadratic objective `(1 / 2) * ⟪x - xStar, H (x - xStar)⟫_ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def quadObj (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ

theorem quadObj_def (H : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadObj H xStar x = (1 / 2 : ℝ) * ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ := rfl

/-- Linear gradient map `x ↦ H (x - xStar)` of `quadObj H xStar` when `H` is symmetric. -/
@[expose] def quadGrad (H : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) := H.toEuclideanLin (x - xStar)

theorem quadGrad_def (H : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadGrad H xStar x = H.toEuclideanLin (x - xStar) := rfl

@[simp, grind =]
theorem quadObj_at_xStar (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    quadObj H xStar xStar = 0 := by simp [quadObj_def]

@[simp, grind =]
theorem quadGrad_eq_zero_at_xStar (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) : quadGrad H xStar xStar = 0 := by simp [quadGrad_def]

/-- Objective gap `quadObj H xStar x - quadObj H xStar xStar` in quadratic-form notation. -/
theorem quadObj_sub_eq (H : Matrix (Fin d) (Fin d) ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    quadObj H xStar x - quadObj H xStar xStar =
      (1 / 2 : ℝ) * ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ := by
  rw [quadObj_at_xStar, sub_zero, quadObj_def]

/-- A positive-semidefinite matrix yields a nonnegative quadratic objective. -/
theorem quadObj_nonneg {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosSemidef)
    (xStar x : EuclideanSpace ℝ (Fin d)) : 0 ≤ quadObj H xStar x := by
  rw [quadObj_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change 0 ≤ (1 / 2 : ℝ) * ⟪x - xStar, Matrix.toEuclideanCLM (𝕜 := ℝ) H (x - xStar)⟫_ℝ
  rw [Matrix.inner_toEuclideanCLM]
  exact mul_nonneg (by positivity) (hH.re_dotProduct_nonneg (x - xStar).ofLp)

/-- For a positive-definite matrix `H`, `quadGrad H xStar x = 0` holds iff `x = xStar`. -/
theorem quadGrad_eq_zero_iff {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.PosDef)
    (xStar x : EuclideanSpace ℝ (Fin d)) : quadGrad H xStar x = 0 ↔ x = xStar := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quadGrad_eq_zero_at_xStar H xStar⟩
  by_contra hne
  have hpos := hH.re_dotProduct_pos fun hz ↦ hne (sub_eq_zero.mp (WithLp.ofLp_injective _ hz))
  have hzero : ⟪x - xStar, H.toEuclideanLin (x - xStar)⟫_ℝ = 0 := by
    rw [← quadGrad_def, h, inner_zero_right]
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] at hzero
  change ⟪x - xStar, Matrix.toEuclideanCLM (𝕜 := ℝ) H (x - xStar)⟫_ℝ = 0 at hzero
  rw [Matrix.inner_toEuclideanCLM] at hzero; simp only [RCLike.re_to_real, star_trivial] at hpos
  linarith

/-- For a symmetric matrix `H`, `quadObj H xStar` has gradient `quadGrad H xStar x` at `x`. -/
theorem hasGradientAt_quadObj {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadObj H xStar) (quadGrad H xStar x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L := H.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y - xStar)
      (ContinuousLinearMap.id ℝ _) x := (hasFDerivAt_id x).sub_const xStar
  refine ((hsub.inner ℝ (L.hasFDerivAt.comp x hsub)).const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_iff_isSymm.mpr hH)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply,
    quadGrad_def, smul_eq_mul, L, LinearMap.coe_toContinuousLinearMap', Function.comp_def]
  rw [← hsym (x - xStar) v, real_inner_comm v (H.toEuclideanLin (x - xStar))]; ring

/-- For a symmetric matrix `H`, `∇ (quadObj H xStar) x = quadGrad H xStar x`. -/
theorem gradient_quadObj {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    ∇ (quadObj H xStar) x = quadGrad H xStar x := (hasGradientAt_quadObj hH xStar x).gradient

end QuadraticObjective

section FirstOrderMethods

variable {d : ℕ}

/-- A sequence `x` is generated by a *first-order method* for `(H, xStar)` if `x t - x 0` lies
in the linear span of `{quadGrad H xStar (x k) | k < t}`. -/
@[expose] def IsFirstOrderMethod (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar : EuclideanSpace ℝ (Fin d)) (x : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t : ℕ, x t - x 0 ∈
    Submodule.span ℝ (Set.image (fun k : Fin t ↦ quadGrad H xStar (x k)) Set.univ)

theorem isFirstOrderMethod_def (H : Matrix (Fin d) (Fin d) ℝ) (xStar : EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderMethod H xStar x = ∀ t : ℕ, x t - x 0 ∈
      Submodule.span ℝ (Set.image (fun k : Fin t ↦ quadGrad H xStar (x k)) Set.univ) := rfl

@[simp, grind =]
theorem isFirstOrderMethod_iff {H : Matrix (Fin d) (Fin d) ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {x : ℕ → EuclideanSpace ℝ (Fin d)} :
    IsFirstOrderMethod H xStar x ↔ ∀ t : ℕ, x t - x 0 ∈
      Submodule.span ℝ (Set.image (fun k : Fin t ↦ quadGrad H xStar (x k)) Set.univ) := Iff.rfl

/-- An *oblivious* first-order method with deterministic triangular coefficient array `coeff t k`
(`k < t`) independent of `(H, xStar, x₀)`. -/
@[ext]
structure ObliviousFOM where
  /-- Step-`t` update coefficient multiplying `quadGrad H xStar (x k)` for `k < t`. -/
  coeff : (t : ℕ) → Fin t → ℝ

/-- Iterates generated by an oblivious first-order method `m` starting from `x₀` on `(H, xStar)`.
-/
@[expose] def obliviousFOMIter (m : ObliviousFOM) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  x₀ + ∑ k : Fin t, m.coeff t k • quadGrad H xStar (obliviousFOMIter m H xStar x₀ k)
decreasing_by exact k.isLt

theorem obliviousFOMIter_def (m : ObliviousFOM) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    obliviousFOMIter m H xStar x₀ t =
      x₀ + ∑ k : Fin t, m.coeff t k • quadGrad H xStar (obliviousFOMIter m H xStar x₀ k) := by
  rw [obliviousFOMIter]

@[simp, grind =]
theorem obliviousFOMIter_zero (m : ObliviousFOM) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) : obliviousFOMIter m H xStar x₀ 0 = x₀ := by
  rw [obliviousFOMIter_def]; simp

/-- Every oblivious first-order method generates a first-order method trajectory. -/
theorem isFirstOrderMethod_obliviousFOMIter (m : ObliviousFOM) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderMethod H xStar (obliviousFOMIter m H xStar x₀) := fun t ↦ by
  rw [obliviousFOMIter_zero, obliviousFOMIter_def, add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Set.mem_univ k, rfl⟩)

private lemma aeval_toEuclideanLin (H : Matrix (Fin d) (Fin d) ℝ) (p : ℝ[X]) :
    Polynomial.aeval H.toEuclideanLin p = (Polynomial.aeval H p).toEuclideanLin := by
  change Polynomial.aeval ((Matrix.toLpLinAlgEquiv 2 (R := ℝ) (n := Fin d)) H) p =
    (Matrix.toLpLinAlgEquiv 2 (R := ℝ) (n := Fin d)) (Polynomial.aeval H p)
  exact Polynomial.aeval_algHom_apply
    (Matrix.toLpLinAlgEquiv 2 (R := ℝ) (n := Fin d)) H p

/-- For any trajectory `x` of a first-order method on `(H, xStar)`, at each step `t` there exists a
residual polynomial `P` (`P.natDegree ≤ t`, `P.eval 0 = 1`) such that
`x t - xStar = Polynomial.aeval H.toEuclideanLin P (x 0 - xStar)`. -/
theorem exists_residualPoly_of_isFirstOrderMethod {H : Matrix (Fin d) (Fin d) ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)} {x : ℕ → EuclideanSpace ℝ (Fin d)}
    (hx : IsFirstOrderMethod H xStar x) (t : ℕ) :
    ∃ P : ℝ[X], P.natDegree ≤ t ∧ P.eval 0 = 1 ∧
      x t - xStar = Polynomial.aeval H.toEuclideanLin P (x 0 - xStar) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hmem := hx t
    rw [Set.image_univ, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    choose Q hQ_deg _ hQ_eq using fun k : Fin t ↦ ih k.1 k.isLt
    let P : ℝ[X] := 1 + ∑ k : Fin t, Polynomial.C (c k) * Polynomial.X * Q k
    refine ⟨P, (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
        Polynomial.natDegree_mul_le.trans ?_)), by simp [P, Polynomial.eval_finsetSum], ?_⟩
    · have hCX : (Polynomial.C (c k) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
      have hk : (k : ℕ) + 1 ≤ t := k.isLt; have hQk := hQ_deg k; omega
    rw [show x t - xStar = (x 0 - xStar) + (x t - x 0) by abel, ← hc]
    simp only [P, map_add, map_one, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply, mul_apply_eq_comp,
      Module.algebraMap_end_apply]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [quadGrad_def, hQ_eq k])

/-- Deterministic residual polynomial sequence of an oblivious first-order method `m`. -/
@[expose] def obliviousFOMPoly (m : ObliviousFOM) (t : ℕ) : ℝ[X] :=
  1 + ∑ k : Fin t, Polynomial.C (m.coeff t k) * Polynomial.X * obliviousFOMPoly m k
decreasing_by exact k.isLt

theorem obliviousFOMPoly_def (m : ObliviousFOM) (t : ℕ) :
    obliviousFOMPoly m t =
      1 + ∑ k : Fin t, Polynomial.C (m.coeff t k) * Polynomial.X * obliviousFOMPoly m k := by
  rw [obliviousFOMPoly]

@[simp, grind =]
theorem obliviousFOMPoly_zero (m : ObliviousFOM) : obliviousFOMPoly m 0 = 1 := by
  rw [obliviousFOMPoly_def]; simp

@[simp, grind =]
theorem eval_zero_obliviousFOMPoly (m : ObliviousFOM) (t : ℕ) :
    (obliviousFOMPoly m t).eval 0 = 1 := by
  rw [obliviousFOMPoly_def]; simp [Polynomial.eval_finsetSum]

theorem natDegree_obliviousFOMPoly_le (m : ObliviousFOM) (t : ℕ) :
    (obliviousFOMPoly m t).natDegree ≤ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rw [obliviousFOMPoly_def]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦ Polynomial.natDegree_mul_le.trans ?_))
    have hCX : (Polynomial.C (m.coeff t k) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
    have hQk := ih k.1 k.isLt; have hk := k.isLt; omega

/-- Uniform polynomial representation for an oblivious first-order method across `(H, xStar, x₀)`.
-/
theorem obliviousFOMIter_sub_eq_aeval (m : ObliviousFOM) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    obliviousFOMIter m H xStar x₀ t - xStar =
      Polynomial.aeval H.toEuclideanLin (obliviousFOMPoly m t) (x₀ - xStar) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    have hsub : obliviousFOMIter m H xStar x₀ t - xStar = (x₀ - xStar) + ∑ k : Fin t,
        m.coeff t k • quadGrad H xStar (obliviousFOMIter m H xStar x₀ k) := by
      rw [obliviousFOMIter_def]; abel
    rw [hsub, obliviousFOMPoly_def]
    simp only [map_add, map_one, map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      LinearMap.add_apply, one_apply_eq_self, LinearMap.sum_apply, mul_apply_eq_comp]
    exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by
      rw [quadGrad_def, ih k.1 k.isLt, Module.algebraMap_end_apply])

/-- Gradient descent with constant step size `α` packaged as an `ObliviousFOM`. -/
@[expose] def gradDescentFOM (α : ℝ) : ObliviousFOM := ⟨fun _ _ ↦ -α⟩

@[simp, grind =]
theorem gradDescentFOM_coeff (α : ℝ) (t : ℕ) (k : Fin t) :
    (gradDescentFOM α).coeff t k = -α := rfl

/-- One-step gradient descent update identity for `gradDescentFOM α`. -/
theorem obliviousFOMIter_gradDescentFOM_succ (α : ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    obliviousFOMIter (gradDescentFOM α) H xStar x₀ (t + 1) =
      obliviousFOMIter (gradDescentFOM α) H xStar x₀ t -
        α • quadGrad H xStar (obliviousFOMIter (gradDescentFOM α) H xStar x₀ t) := by
  conv_lhs => rw [obliviousFOMIter_def, Fin.sum_univ_castSucc]
  conv_rhs => enter [1]; rw [obliviousFOMIter_def]
  simp only [gradDescentFOM_coeff, Fin.val_castSucc, Fin.val_last, neg_smul, sub_eq_add_neg]; abel

end FirstOrderMethods

section MomentumMethods

variable {d : ℕ}

/-- Momentum first-order iteration `x_{t+1} = x_t + h_t • quadGrad(x_t) + m_t • (x_t - x_{t-1})`
with `x_{-1} = x₀` (via `0 - 1 = 0` on `ℕ`). -/
def momentumMethodIter (h m : ℕ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | t + 1 =>
    let xt := momentumMethodIter h m H xStar x₀ t
    xt + h t • quadGrad H xStar xt + m t • (xt - momentumMethodIter h m H xStar x₀ (t - 1))

@[simp, grind =]
theorem momentumMethodIter_zero (h m : ℕ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) : momentumMethodIter h m H xStar x₀ 0 = x₀ := by
  rw [momentumMethodIter]

@[simp, grind =]
theorem momentumMethodIter_succ (h m : ℕ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    momentumMethodIter h m H xStar x₀ (t + 1) = momentumMethodIter h m H xStar x₀ t +
      h t • quadGrad H xStar (momentumMethodIter h m H xStar x₀ t) +
      m t • (momentumMethodIter h m H xStar x₀ t - momentumMethodIter h m H xStar x₀ (t - 1)) := by
  conv_lhs => rw [momentumMethodIter]

/-- Residual polynomial recurrence for momentum methods: `P₀ = 1` and
`P_{t+1} = P_t + C (h t) * X * P_t + C (m t) * (P_t - P_{t-1})`. -/
def momentumMethodPoly (h m : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | t + 1 =>
    let pt := momentumMethodPoly h m t
    pt + Polynomial.C (h t) * Polynomial.X * pt +
      Polynomial.C (m t) * (pt - momentumMethodPoly h m (t - 1))

@[simp, grind =]
theorem momentumMethodPoly_zero (h m : ℕ → ℝ) : momentumMethodPoly h m 0 = 1 := by
  rw [momentumMethodPoly]

@[simp, grind =]
theorem momentumMethodPoly_succ (h m : ℕ → ℝ) (t : ℕ) :
    momentumMethodPoly h m (t + 1) = momentumMethodPoly h m t +
      Polynomial.C (h t) * Polynomial.X * momentumMethodPoly h m t +
      Polynomial.C (m t) * (momentumMethodPoly h m t - momentumMethodPoly h m (t - 1)) := by
  conv_lhs => rw [momentumMethodPoly]

private lemma eval_zero_and_natDegree_momentumMethodPoly (h m : ℕ → ℝ) (t : ℕ) :
    (momentumMethodPoly h m t).eval 0 = 1 ∧ (momentumMethodPoly h m t).natDegree ≤ t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp
    | succ s =>
      have ih_s := ih s (Nat.lt_succ_self s); have ih_prev := ih (s - 1) (by omega)
      refine ⟨by simp [momentumMethodPoly_succ, ih_s.1, ih_prev.1], ?_⟩
      have hCX : (Polynomial.C (h s) * Polynomial.X).natDegree ≤ 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X.le
      have h1 : (momentumMethodPoly h m s + Polynomial.C (h s) * Polynomial.X *
          momentumMethodPoly h m s).natDegree ≤ s + 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le (ih_s.2.trans (Nat.le_succ s))
          (Polynomial.natDegree_mul_le.trans (by omega)))
      have h2 : (Polynomial.C (m s) * (momentumMethodPoly h m s -
          momentumMethodPoly h m (s - 1))).natDegree ≤ s + 1 :=
        (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
          (max_le (ih_s.2.trans (Nat.le_succ s)) (ih_prev.2.trans (by omega))))
      rw [momentumMethodPoly_succ]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)

@[simp, grind =]
theorem eval_zero_momentumMethodPoly (h m : ℕ → ℝ) (t : ℕ) :
    (momentumMethodPoly h m t).eval 0 = 1 := (eval_zero_and_natDegree_momentumMethodPoly h m t).1

theorem natDegree_momentumMethodPoly_le (h m : ℕ → ℝ) (t : ℕ) :
    (momentumMethodPoly h m t).natDegree ≤ t := (eval_zero_and_natDegree_momentumMethodPoly h m t).2

/-- Iterates of a momentum method satisfy `x t - xStar = P_t(H.toEuclideanLin) (x₀ - xStar)` for
`P_t = momentumMethodPoly h m t`. -/
theorem momentumMethodIter_eq_aeval_momentumMethodPoly (h m : ℕ → ℝ)
    (H : Matrix (Fin d) (Fin d) ℝ) (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    momentumMethodIter h m H xStar x₀ t - xStar =
      Polynomial.aeval H.toEuclideanLin (momentumMethodPoly h m t) (x₀ - xStar) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp
    | succ s =>
      have ih_s := ih s (Nat.lt_succ_self s); have ih_prev := ih (s - 1) (by omega)
      have hsub : momentumMethodIter h m H xStar x₀ (s + 1) - xStar =
          (momentumMethodIter h m H xStar x₀ s - xStar) +
            h s • H.toEuclideanLin (momentumMethodIter h m H xStar x₀ s - xStar) +
            m s • ((momentumMethodIter h m H xStar x₀ s - xStar) -
              (momentumMethodIter h m H xStar x₀ (s - 1) - xStar)) := by
        rw [momentumMethodIter_succ, quadGrad_def]; abel_nf
      rw [hsub, ih_s, ih_prev, momentumMethodPoly_succ]
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, LinearMap.add_apply,
        mul_apply_eq_comp, Module.algebraMap_end_apply,
        show (Polynomial.aeval H.toEuclideanLin (momentumMethodPoly h m s -
          momentumMethodPoly h m (s - 1))) =
          Polynomial.aeval H.toEuclideanLin (momentumMethodPoly h m s) -
          Polynomial.aeval H.toEuclideanLin (momentumMethodPoly h m (s - 1)) from map_sub _ _ _,
        LinearMap.sub_apply]

private def momentumCoeff (h m : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, k => if k = 0 then h 0 else 0
  | t + 2, k => if k = t + 1 then h (t + 1)
    else (1 + m (t + 1)) * momentumCoeff h m (t + 1) k - m (t + 1) * momentumCoeff h m t k

private lemma momentumCoeff_of_le (h m : ℕ → ℝ) : ∀ t k, t ≤ k → momentumCoeff h m t k = 0 := by
  intro t
  induction t using Nat.twoStepInduction with
  | zero => intro k _; simp [momentumCoeff]
  | one => intro k hk; simp [momentumCoeff, show k ≠ 0 by omega]
  | more s ih0 ih1 =>
    intro k hk; rw [momentumCoeff, ite_eq_right (by omega), ih1 k (by omega), ih0 k (by omega)]
    ring

/-- Any momentum method realized as an oblivious first-order method `ObliviousFOM`. -/
def momentumMethodFOM (h m : ℕ → ℝ) : ObliviousFOM := ⟨fun t k ↦ momentumCoeff h m t k⟩

/-- `obliviousFOMIter (momentumMethodFOM h m)` reproduces `momentumMethodIter h m`. -/
theorem obliviousFOMIter_momentumMethodFOM_eq (h m : ℕ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    obliviousFOMIter (momentumMethodFOM h m) H xStar x₀ t =
      momentumMethodIter h m H xStar x₀ t := by
  have hm_coeff : ∀ n (k : Fin n), (momentumMethodFOM h m).coeff n k = momentumCoeff h m n k :=
    fun _ _ ↦ rfl
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | s
    · simp
    · rw [obliviousFOMIter_def, momentumMethodIter_succ, Nat.zero_sub, momentumMethodIter_zero,
        sub_self, smul_zero, add_zero, Fin.sum_univ_one, hm_coeff]; simp [momentumCoeff]
    · have ih_s1 := ih (s + 1) (by omega); have ih_s := ih s (by omega)
      have h_s1 : momentumMethodIter h m H xStar x₀ (s + 1) - x₀ = ∑ k : Fin (s + 1),
          momentumCoeff h m (s + 1) k • quadGrad H xStar (momentumMethodIter h m H xStar x₀ k) := by
        rw [← ih_s1, obliviousFOMIter_def, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hm_coeff, ih k.1 (by omega)]
      have h_s : momentumMethodIter h m H xStar x₀ s - x₀ = ∑ k : Fin (s + 1),
          momentumCoeff h m s k • quadGrad H xStar (momentumMethodIter h m H xStar x₀ k) := by
        rw [Fin.sum_univ_castSucc, Fin.val_last, momentumCoeff_of_le h m s s le_rfl, zero_smul,
          add_zero, ← ih_s, obliviousFOMIter_def, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hm_coeff, Fin.val_castSucc, ih k.1 (by omega)]
      rw [obliviousFOMIter_def, Fin.sum_univ_castSucc]
      have hlast : (momentumMethodFOM h m).coeff (s + 2) (Fin.last (s + 1)) • quadGrad H xStar
          (obliviousFOMIter (momentumMethodFOM h m) H xStar x₀ (Fin.last (s + 1))) =
          h (s + 1) • quadGrad H xStar (momentumMethodIter h m H xStar x₀ (s + 1)) := by
        rw [hm_coeff, Fin.val_last, ih (s + 1) (by omega)]; simp [momentumCoeff]
      have hfront : ∑ k : Fin (s + 1), (momentumMethodFOM h m).coeff (s + 2) k.castSucc •
          quadGrad H xStar (obliviousFOMIter (momentumMethodFOM h m) H xStar x₀ k.castSucc) =
          (1 + m (s + 1)) • (momentumMethodIter h m H xStar x₀ (s + 1) - x₀) -
            m (s + 1) • (momentumMethodIter h m H xStar x₀ s - x₀) := by
        rw [h_s1, h_s, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hm_coeff, Fin.val_castSucc, ih k.1 (by omega)]
          simp only [momentumCoeff, ite_eq_right (Nat.ne_of_lt k.isLt), sub_smul, smul_smul]
      rw [hfront, hlast]
      conv_rhs => rw [show s + 2 = (s + 1) + 1 from rfl, momentumMethodIter_succ,
        Nat.add_sub_cancel]
      module

/-- Every momentum method trajectory satisfies `IsFirstOrderMethod`. -/
theorem isFirstOrderMethod_momentumMethodIter (h m : ℕ → ℝ) (H : Matrix (Fin d) (Fin d) ℝ)
    (xStar x₀ : EuclideanSpace ℝ (Fin d)) :
    IsFirstOrderMethod H xStar (momentumMethodIter h m H xStar x₀) := by
  have hfun : momentumMethodIter h m H xStar x₀ =
      obliviousFOMIter (momentumMethodFOM h m) H xStar x₀ :=
    funext fun t ↦ (obliviousFOMIter_momentumMethodFOM_eq h m H xStar x₀ t).symm
  rw [hfun]; exact isFirstOrderMethod_obliviousFOMIter (momentumMethodFOM h m) H xStar x₀

end MomentumMethods

end Optimization

/-! ### 2. Expected Spectral Distributions and Expected Convergence Metrics -/

namespace ProbabilityTheory

section SpectralDistributions

open MeasureTheory

variable {Ω : Type*} {d : ℕ}

/-- Empirical spectral distribution `μ_H(ω) = d⁻¹ ∑ᵢ δ_{λᵢ(H(ω))}` of a random SPD matrix. -/
@[expose] def empiricalSpectralDist (hd : 0 < d) (H : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ ω, (H ω).PosDef) (ω : Ω) : Measure ℝ :=
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  ((H ω).spectralMeasure (hH ω).isHermitian : Measure ℝ)

theorem empiricalSpectralDist_def (hd : 0 < d) (H : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ ω, (H ω).PosDef) (ω : Ω) :
    empiricalSpectralDist hd H hH ω =
      (have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
      ((H ω).spectralMeasure (hH ω).isHermitian : Measure ℝ)) := rfl

/-- Integrating `g : ℝ → ℝ` against `empiricalSpectralDist` equals the normalized trace of
`cfc g (H ω)`. -/
theorem integral_empiricalSpectralDist (hd : 0 < d) (H : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ ω, (H ω).PosDef) (ω : Ω) (g : ℝ → ℝ) :
    ∫ x, g x ∂(empiricalSpectralDist hd H hH ω) = (d : ℝ)⁻¹ * (cfc g (H ω)).trace := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [empiricalSpectralDist_def, Matrix.integral_spectralMeasure, Fintype.card_fin, smul_eq_mul,
    Matrix.IsHermitian.trace_cfc (hH ω).isHermitian g]
  simp

private lemma isProbabilityMeasure_empiricalSpectralDist (hd : 0 < d)
    (H : Ω → Matrix (Fin d) (Fin d) ℝ) (hH : ∀ ω, (H ω).PosDef) (ω : Ω) :
    IsProbabilityMeasure (empiricalSpectralDist hd H hH ω) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩; rw [empiricalSpectralDist_def]; infer_instance

section ExpectedESD

variable [MeasureSpace Ω]

/-- Expected spectral distribution `μ = 𝔼[μ_H]` of a random SPD matrix `H`. -/
@[expose] def expectedSpectralDist (hd : 0 < d) (H : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ ω, (H ω).PosDef) : Measure ℝ :=
  (ℙ : Measure Ω).bind (empiricalSpectralDist hd H hH)

theorem expectedSpectralDist_def (hd : 0 < d) (H : Ω → Matrix (Fin d) (Fin d) ℝ)
    (hH : ∀ ω, (H ω).PosDef) :
    expectedSpectralDist hd H hH = (ℙ : Measure Ω).bind (empiricalSpectralDist hd H hH) := rfl

private lemma aemeasurable_empiricalSpectralDist (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ) :
    AEMeasurable (empiricalSpectralDist hd H hH) ℙ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hsub : AEMeasurable (fun ω ↦ (⟨H ω, (hH ω).isHermitian⟩ :
      {A : Matrix (Fin d) (Fin d) ℝ // A.IsHermitian})) ℙ := by
    change AEMeasurable (Set.codRestrict H {A | A.IsHermitian} fun ω ↦ (hH ω).isHermitian) ℙ
    exact hH_meas.subtype_mk
  exact (measurable_subtype_coe.comp Matrix.measurable_spectralMeasure).comp_aemeasurable hsub

/-- The expected spectral distribution of a measurable random SPD matrix is a probability measure.
-/
theorem isProbabilityMeasure_expectedSpectralDist [IsProbabilityMeasure (ℙ : Measure Ω)]
    (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef)
    (hH_meas : AEMeasurable H ℙ) : IsProbabilityMeasure (expectedSpectralDist hd H hH) :=
  MeasureTheory.isProbabilityMeasure_bind (aemeasurable_empiricalSpectralDist hd hH hH_meas)
    (Filter.Eventually.of_forall fun ω ↦ isProbabilityMeasure_empiricalSpectralDist hd H hH ω)

/-- The expected spectral distribution of a measurable random SPD matrix is supported on `(0, ∞)`
almost everywhere. -/
theorem ae_pos_expectedSpectralDist (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ) :
    ∀ᵐ x ∂(expectedSpectralDist hd H hH), 0 < x := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [ae_iff, show {x : ℝ | ¬ (0 < x)} = Set.Iic 0 by ext x; simp, expectedSpectralDist_def,
    Measure.bind_apply measurableSet_Iic (aemeasurable_empiricalSpectralDist hd hH hH_meas)]
  have hzero : ∀ ω, empiricalSpectralDist hd H hH ω (Set.Iic 0) = 0 := fun ω ↦ by
    rw [empiricalSpectralDist_def, Matrix.spectralMeasure_apply (H ω) (hH ω).isHermitian
      measurableSet_Iic]
    have hsum : ∑ i : Fin d, (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ≥0∞)
        ((hH ω).isHermitian.eigenvalues i) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [not_le.mpr ((hH ω).eigenvalues_pos i)]
    simp [hsum]
  simp [hzero]

/-- The expected spectral distribution of a measurable random SPD matrix is concentrated on
`[0, ∞)`. -/
theorem ae_nonneg_expectedSpectralDist (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ) :
    ∀ᵐ x ∂(expectedSpectralDist hd H hH), 0 ≤ x :=
  (ae_pos_expectedSpectralDist hd hH hH_meas).mono fun _ hx ↦ hx.le

/-- Integrating an integrable observable `g : ℝ → ℝ` against the expected spectral distribution
equals the expected normalized trace of `cfc g (H ω)`. -/
theorem integral_expectedSpectralDist_eq_trace (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ) {g : ℝ → ℝ}
    (hg : Integrable g (expectedSpectralDist hd H hH)) :
    ∫ lam, g lam ∂(expectedSpectralDist hd H hH) = ∫ ω, (d : ℝ)⁻¹ * (cfc g (H ω)).trace ∂ℙ := by
  rw [expectedSpectralDist_def,
    Measure.integral_bind (aemeasurable_empiricalSpectralDist hd hH hH_meas) hg]
  simp_rw [integral_empiricalSpectralDist]

/-- Integrating a polynomial `p : ℝ[X]` against the expected spectral distribution equals the
expected normalized trace of `Polynomial.aeval (H ω) p`. -/
theorem integral_expectedSpectralDist_eval_eq_trace (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {p : ℝ[X]} (hp : Integrable (fun lam ↦ p.eval lam) (expectedSpectralDist hd H hH)) :
    ∫ lam, p.eval lam ∂(expectedSpectralDist hd H hH) =
      ∫ ω, (d : ℝ)⁻¹ * (Polynomial.aeval (H ω) p).trace ∂ℙ := by
  rw [integral_expectedSpectralDist_eq_trace hd hH hH_meas hp]
  congr 1 with ω; rw [cfc_polynomial p (H ω) (hH ω).isHermitian.isSelfAdjoint]

private lemma integrable_eval_expectedSpectralDist (hd : 0 < d)
    {H : Ω → Matrix (Fin d) (Fin d) ℝ} (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {p : ℝ[X]} (hp : ∀ m ≤ p.natDegree, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) :
    Integrable (fun lam : ℝ ↦ p.eval lam) (expectedSpectralDist hd H hH) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpow : ∀ k ≤ p.natDegree,
      Integrable (fun lam : ℝ ↦ lam ^ k) (expectedSpectralDist hd H hH) := fun k hk ↦ by
    refine ⟨(continuous_pow k).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, expectedSpectralDist_def,
      Measure.lintegral_bind (aemeasurable_empiricalSpectralDist hd hH hH_meas)
        (continuous_pow k).measurable.eNorm.aemeasurable]
    have hω : ∀ ω, ∫⁻ lam, ‖lam ^ k‖ₑ ∂(empiricalSpectralDist hd H hH ω) =
        ‖(d : ℝ)⁻¹ * (H ω ^ k).trace‖ₑ := fun ω ↦ by
      rw [empiricalSpectralDist_def, Matrix.lintegral_spectralMeasure, Fintype.card_fin]
      have heig : ∀ i : Fin d, 0 ≤ (hH ω).isHermitian.eigenvalues i ^ k := fun i ↦
        pow_nonneg ((hH ω).eigenvalues_pos i).le k
      have htr_eq : ∑ i : Fin d, (hH ω).isHermitian.eigenvalues i ^ k = (H ω ^ k).trace := by
        simpa using ((hH ω).isHermitian.trace_pow_eq_sum_eigenvalues_pow k).symm
      have hsum : ∑ i : Fin d, ‖(hH ω).isHermitian.eigenvalues i ^ k‖ₑ =
          ENNReal.ofReal (H ω ^ k).trace := by
        simp_rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (heig _)]
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ heig i, htr_eq]
      have htr : 0 ≤ (H ω ^ k).trace := htr_eq ▸ Finset.sum_nonneg fun i _ ↦ heig i
      rw [hsum, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr hd),
        ← ENNReal.ofReal_mul (by positivity), Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (by positivity) htr)]
    simp_rw [hω]; exact ((hp k hk).const_mul (d : ℝ)⁻¹).hasFiniteIntegral
  simp_rw [Polynomial.eval_eq_sum_range]
  exact integrable_finsetSum _ fun m hm ↦
    (hpow m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).const_mul _

end ExpectedESD

end SpectralDistributions

section ExpectedMetrics

open MeasureTheory

variable {Ω : Type*} [MeasureSpace Ω] {d : ℕ}

private lemma posSemidef_pow {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosSemidef) (m : ℕ) :
    (B ^ m).PosSemidef := by
  induction m using Nat.twoStepInduction with
  | zero => simpa using Matrix.PosSemidef.one
  | one => simpa using hB
  | more k ih0 _ =>
    rw [show k + 2 = (k + 1) + 1 from rfl, pow_succ, pow_succ']
    have h1 := ih0.mul_mul_conjTranspose_same B
    rwa [hB.isHermitian.eq] at h1

private lemma abs_entry_le_trace_of_posSemidef {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B.PosSemidef) (i j : Fin d) : |B i j| ≤ B.trace := by
  have hdiag : ∀ k : Fin d, 0 ≤ B k k := fun k ↦ by
    have h := hB.re_dotProduct_nonneg (Pi.single k 1)
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
  have htr_nonneg : 0 ≤ B.trace := Finset.sum_nonneg fun k _ ↦ hdiag k
  by_cases hij : i = j
  · subst hij; rw [abs_of_nonneg (hdiag i)]
    exact Finset.single_le_sum (fun k _ ↦ hdiag k) (Finset.mem_univ i)
  · have hpos : ∀ s : ℝ, 0 ≤ B i i + 2 * s * B i j + s ^ 2 * B j j := fun s ↦ by
      have h := hB.re_dotProduct_nonneg (Pi.single i (1 : ℝ) + Pi.single j s)
      have hsym : B j i = B i j := by simpa using (hB.isHermitian.apply j i).symm
      have hquad : (Pi.single i (1 : ℝ) + Pi.single j s) ⬝ᵥ B *ᵥ
          (Pi.single i (1 : ℝ) + Pi.single j s) =
          B i i + s * (B i j + B j i) + s ^ 2 * B j j := by
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, add_mul, mul_add,
          ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Finset.sum_add_distrib,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      rw [RCLike.re_to_real, star_trivial, hquad, hsym] at h; linarith
    have hij_sum : B i i + B j j ≤ B.trace := by
      have hpair : B i i + B j j = ∑ k ∈ ({i, j} : Finset (Fin d)), B k k := by
        rw [Finset.sum_pair hij]
      rw [hpair]; exact Finset.sum_le_univ_sum_of_nonneg hdiag
    have h1 := hpos 1; have h2 := hpos (-1); rw [abs_le]; constructor <;> linarith

private lemma integrable_aeval_entry {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ) {q : ℝ[X]}
    (hq : ∀ m ≤ q.natDegree, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) (i j : Fin d) :
    Integrable (fun ω ↦ (Polynomial.aeval (H ω) q) i j) ℙ := by
  have hpow_int : ∀ m ≤ q.natDegree, Integrable (fun ω ↦ (H ω ^ m) i j) ℙ := fun m hm ↦ by
    refine (hq m hm).mono (((continuous_pow m).matrix_elem i j).measurable.comp_aemeasurable
      hH_meas).aestronglyMeasurable ?_
    filter_upwards with ω; simp only [Real.norm_eq_abs]
    have hpsd := posSemidef_pow (hH ω).posSemidef m
    have htr : 0 ≤ (H ω ^ m).trace := Finset.sum_nonneg fun k _ ↦ by
      have h := hpsd.re_dotProduct_nonneg (Pi.single k 1)
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h
    rw [abs_of_nonneg htr]; exact abs_entry_le_trace_of_posSemidef hpsd i j
  rw [show (fun ω ↦ (Polynomial.aeval (H ω) q) i j) = fun ω ↦
      ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * (H ω ^ m) i j from funext fun ω ↦ by
    rw [Polynomial.aeval_eq_sum_range]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]]
  exact integrable_finsetSum _ fun m hm ↦
    (hpow_int m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).const_mul _

private lemma inner_aeval_toEuclideanLin {H : Matrix (Fin d) (Fin d) ℝ} (hH : H.IsSymm)
    (p q : ℝ[X]) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪Polynomial.aeval H.toEuclideanLin p v, Polynomial.aeval H.toEuclideanLin q v⟫_ℝ =
      ⟪v, (Polynomial.aeval H (p * q)).toEuclideanLin v⟫_ℝ := by
  have htr : (Polynomial.aeval H p)ᵀ = Polynomial.aeval H p := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, Matrix.transpose_add, ha, hb]
    | monomial n a =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C, map_pow,
        Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
        Matrix.transpose_smul, Matrix.transpose_pow, hH.eq]
  rw [Optimization.aeval_toEuclideanLin, Optimization.aeval_toEuclideanLin,
    ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  change ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (Polynomial.aeval H p) v,
      Matrix.toEuclideanCLM (𝕜 := ℝ) (Polynomial.aeval H q) v⟫_ℝ = _
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    ← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, htr,
    ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def, ← map_mul, ← map_mul]
  rfl

private lemma expected_poly_quad_eq (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)} (P : ℝ[X]) (k : ℕ)
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ}
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    (hH_int : ∀ m ≤ 2 * P.natDegree + k, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) :
    ∫ ω, ⟪Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω),
        Polynomial.aeval (H ω).toEuclideanLin (Polynomial.X ^ k * P) (x₀ ω - xStar ω)⟫_ℝ ∂ℙ =
      (d : ℝ) * R ^ 2 *
        ∫ lam, P.eval lam ^ 2 * lam ^ k ∂(expectedSpectralDist hd H hH) := by
  let v := fun ω ↦ x₀ ω - xStar ω; let q := P ^ 2 * Polynomial.X ^ k
  have hdeg : q.natDegree ≤ 2 * P.natDegree + k := Polynomial.natDegree_mul_le.trans <| by
    have hP2 : (P ^ 2).natDegree ≤ 2 * P.natDegree := by
      rw [sq]; exact Polynomial.natDegree_mul_le.trans (by omega)
    have hXk : (Polynomial.X ^ k : ℝ[X]).natDegree ≤ k := by simp
    omega
  have hq : ∀ m ≤ q.natDegree, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ :=
    fun m hm ↦ hH_int m (hm.trans hdeg)
  have hM_meas : ∀ i j : Fin d,
      Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Polynomial.aeval A q) i j) := fun i j ↦ by
    have hcont : Continuous fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Polynomial.aeval A q) i j := by
      rw [show (fun A : Matrix (Fin d) (Fin d) ℝ ↦ (Polynomial.aeval A q) i j) = fun A ↦
          ∑ m ∈ Finset.range (q.natDegree + 1), q.coeff m * (A ^ m) i j by
        ext A; rw [Polynomial.aeval_eq_sum_range]; simp [Matrix.sum_apply, Matrix.smul_apply]]
      fun_prop
    exact hcont.measurable
  have hv_coord : ∀ i j : Fin d, Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ u i * u j) :=
    fun i j ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).measurable
  have hpair : ∀ i j : Fin d,
      (fun ω ↦ (Polynomial.aeval (H ω) q) i j) ⟂ᵢ[ℙ] (fun ω ↦ v ω i * v ω j) := fun i j ↦
    hIndep.comp₀ hH_meas hv_meas (hM_meas i j).aemeasurable (hv_coord i j).aemeasurable
  have hM_int := integrable_aeval_entry hH hH_meas hq
  have hprod_int : ∀ i j, Integrable (fun ω ↦ (Polynomial.aeval (H ω) q) i j * (v ω i * v ω j)) ℙ :=
    fun i j ↦ (hpair i j).integrable_mul (hM_int i j) (hv_int i j)
  have hprod_exp : ∀ i j,
      ∫ ω, (Polynomial.aeval (H ω) q) i j * (v ω i * v ω j) ∂ℙ =
        (∫ ω, (Polynomial.aeval (H ω) q) i j ∂ℙ) * (R ^ 2 * (if i = j then 1 else 0)) :=
    fun i j ↦ by
      rw [(hpair i j).integral_fun_mul_eq_mul_integral
        (hM_int i j).aestronglyMeasurable (hv_int i j).aestronglyMeasurable, hcov i j]
  have hpt : (fun ω ↦ ⟪Polynomial.aeval (H ω).toEuclideanLin P (v ω),
        Polynomial.aeval (H ω).toEuclideanLin (Polynomial.X ^ k * P) (v ω)⟫_ℝ) =
      fun ω ↦ ∑ i : Fin d, ∑ j : Fin d, (Polynomial.aeval (H ω) q) i j * (v ω i * v ω j) :=
    funext fun ω ↦ by
      rw [inner_aeval_toEuclideanLin (hH ω).isHermitian.isSymm,
        show P * (Polynomial.X ^ k * P) = q by dsimp only [q]; ring,
        ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      change ⟪v ω, Matrix.toEuclideanCLM (𝕜 := ℝ) (Polynomial.aeval (H ω) q) (v ω)⟫_ℝ = _
      rw [Matrix.inner_toEuclideanCLM]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hpt, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hprod_int i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hprod_int _ j, hprod_exp]
  have hdiag : ∀ i : Fin d,
      ∑ j : Fin d, (∫ ω, (Polynomial.aeval (H ω) q) i j ∂ℙ) * (R ^ 2 * (if i = j then 1 else 0)) =
        R ^ 2 * ∫ ω, (Polynomial.aeval (H ω) q) i i ∂ℙ := fun i ↦ by
    rw [Finset.sum_eq_single i]
    · simp [mul_comm]
    · intro j _ hij; simp [hij.symm]
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  simp_rw [hdiag, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ ↦ hM_int i i]
  have htr : (fun ω ↦ ∑ i : Fin d, (Polynomial.aeval (H ω) q) i i) =
      fun ω ↦ (Polynomial.aeval (H ω) q).trace := rfl
  have hq_eval : (fun lam : ℝ ↦ q.eval lam) = fun lam ↦ P.eval lam ^ 2 * lam ^ k := by
    ext lam; simp [q]
  rw [htr, ← hq_eval, integral_expectedSpectralDist_eval_eq_trace hd hH hH_meas
    (integrable_eval_expectedSpectralDist hd hH hH_meas hq)]
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [← integral_const_mul, ← integral_const_mul]; congr 1 with ω; field_simp [hd_ne]

/-- **Repaired average-case iterate norm-squared identity**: when `H` and `x₀ - xStar` are
independent with `𝔼[(x₀ - xStar)(x₀ - xStar)ᵀ] = R^2 I_d` and `x t - xStar = P(H)(x₀ - xStar)`,
`𝔼[‖x t - xStar‖^2] = d * R^2 * ∫ P(λ)^2 dμ(λ)`. -/
theorem expected_sq_norm_sub_eq (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)} (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (P : ℝ[X])
    (hx : ∀ ω, x t ω - xStar ω = Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω))
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ}
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    (hH_int : ∀ m ≤ 2 * P.natDegree, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) :
    ∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ =
      (d : ℝ) * R ^ 2 * ∫ lam, P.eval lam ^ 2 ∂(expectedSpectralDist hd H hH) := by
  have h := expected_poly_quad_eq hd hH hH_meas P 0 hv_meas hv_int hIndep hcov
    (by simpa using hH_int)
  simpa only [← hx, real_inner_self_eq_norm_sq, pow_zero, one_mul, mul_one] using h

/-- **Repaired average-case objective-gap identity**: under the hypotheses of
`expected_sq_norm_sub_eq`, `𝔼[quadObj H xStar (x t)] = (d * R^2 / 2) * ∫ P(λ)^2 * λ dμ(λ)`. -/
theorem expected_quadObj_eq (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)} (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (P : ℝ[X])
    (hx : ∀ ω, x t ω - xStar ω = Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω))
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ}
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    (hH_int : ∀ m ≤ 2 * P.natDegree + 1, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) :
    ∫ ω, Optimization.quadObj (H ω) (xStar ω) (x t ω) ∂ℙ =
      ((d : ℝ) * R ^ 2 / 2) * ∫ lam, P.eval lam ^ 2 * lam ∂(expectedSpectralDist hd H hH) := by
  have h := expected_poly_quad_eq hd hH hH_meas P 1 hv_meas hv_int hIndep hcov hH_int
  have hpt : (fun ω ↦ Optimization.quadObj (H ω) (xStar ω) (x t ω)) = fun ω ↦ (1 / 2 : ℝ) *
      ⟪Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω),
        Polynomial.aeval (H ω).toEuclideanLin (Polynomial.X ^ 1 * P) (x₀ ω - xStar ω)⟫_ℝ :=
    funext fun ω ↦ by
      rw [Optimization.quadObj_def, hx ω, pow_one, map_mul, mul_apply_eq_comp, Polynomial.aeval_X]
  rw [hpt, integral_const_mul, h]; simp only [pow_one]; ring

/-- **Repaired average-case gradient-norm-squared identity**: under the hypotheses of
`expected_sq_norm_sub_eq`, `𝔼[‖quadGrad H xStar (x t)‖^2] = d * R^2 * ∫ P(λ)^2 * λ^2 dμ(λ)`.
-/
theorem expected_sq_norm_quadGrad_eq (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)} (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (P : ℝ[X])
    (hx : ∀ ω, x t ω - xStar ω = Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω))
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ}
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ = R ^ 2 * (if i = j then 1 else 0))
    (hH_int : ∀ m ≤ 2 * P.natDegree + 2, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) :
    ∫ ω, ‖Optimization.quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ =
      (d : ℝ) * R ^ 2 * ∫ lam, P.eval lam ^ 2 * lam ^ 2 ∂(expectedSpectralDist hd H hH) := by
  have h := expected_poly_quad_eq hd hH hH_meas P 2 hv_meas hv_int hIndep hcov hH_int
  have hpt : (fun ω ↦ ‖Optimization.quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2) = fun ω ↦
      ⟪Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω),
        Polynomial.aeval (H ω).toEuclideanLin (Polynomial.X ^ 2 * P) (x₀ ω - xStar ω)⟫_ℝ :=
    funext fun ω ↦ by
      rw [← real_inner_self_eq_norm_sq, Optimization.quadGrad_def, hx ω]
      have hX : (H ω).toEuclideanLin (Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω)) =
          Polynomial.aeval (H ω).toEuclideanLin (Polynomial.X * P) (x₀ ω - xStar ω) := by
        rw [map_mul, mul_apply_eq_comp, Polynomial.aeval_X]
      rw [hX, inner_aeval_toEuclideanLin (hH ω).isHermitian.isSymm,
        inner_aeval_toEuclideanLin (hH ω).isHermitian.isSymm,
        show Polynomial.X * P * (Polynomial.X * P) = P * (Polynomial.X ^ 2 * P) by ring]
  rw [hpt, h]

/-- Normalized-covariance corollary: when `𝔼[(x₀ - xStar)(x₀ - xStar)ᵀ] = (R^2 / d) I_d`, the
dimension factor `d` cancels from all three expected convergence metrics. -/
theorem expected_metrics_of_normalized_cov (hd : 0 < d) {H : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hH : ∀ ω, (H ω).PosDef) (hH_meas : AEMeasurable H ℙ)
    {xStar x₀ : Ω → EuclideanSpace ℝ (Fin d)} (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (P : ℝ[X])
    (hx : ∀ ω, x t ω - xStar ω = Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω))
    (hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ)
    (hv_int : ∀ i j : Fin d, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ)
    (hIndep : H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω)) {R : ℝ}
    (hcov : ∀ i j : Fin d,
      ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
        (R ^ 2 / (d : ℝ)) * (if i = j then 1 else 0))
    (hH_int : ∀ m ≤ 2 * P.natDegree + 2, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) :
    (∫ ω, ‖x t ω - xStar ω‖ ^ 2 ∂ℙ =
        R ^ 2 * ∫ lam, P.eval lam ^ 2 ∂(expectedSpectralDist hd H hH)) ∧
      (∫ ω, Optimization.quadObj (H ω) (xStar ω) (x t ω) ∂ℙ =
        (R ^ 2 / 2) * ∫ lam, P.eval lam ^ 2 * lam ∂(expectedSpectralDist hd H hH)) ∧
      (∫ ω, ‖Optimization.quadGrad (H ω) (xStar ω) (x t ω)‖ ^ 2 ∂ℙ =
        R ^ 2 * ∫ lam, P.eval lam ^ 2 * lam ^ 2 ∂(expectedSpectralDist hd H hH)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; let R' : ℝ := R / Real.sqrt d
  have hR' : R' ^ 2 = R ^ 2 / (d : ℝ) := by rw [div_pow, Real.sq_sqrt hd_pos.le]
  have hcov' : ∀ i j : Fin d, ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
      R' ^ 2 * (if i = j then 1 else 0) := fun i j ↦ by rw [hR', hcov i j]
  have hscale : (d : ℝ) * R' ^ 2 = R ^ 2 := by rw [hR', mul_div_cancel₀ _ hd_pos.ne']
  exact ⟨by rw [expected_sq_norm_sub_eq hd hH hH_meas x t P hx hv_meas hv_int hIndep hcov'
      (fun m hm ↦ hH_int m (by omega)), hscale],
    by rw [expected_quadObj_eq hd hH hH_meas x t P hx hv_meas hv_int hIndep hcov'
      (fun m hm ↦ hH_int m (by omega)), hscale],
    by rw [expected_sq_norm_quadGrad_eq hd hH hH_meas x t P hx hv_meas hv_int hIndep hcov' hH_int,
      hscale]⟩

private noncomputable def twoDimProbFst : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • Measure.count
private noncomputable def twoDimProbSnd : Measure (Fin 4) := (4⁻¹ : ℝ≥0∞) • Measure.count
private noncomputable def twoDimProbMeasure := twoDimProbFst.prod twoDimProbSnd
private lemma isProbabilityMeasure_twoDimProbFst : IsProbabilityMeasure twoDimProbFst :=
  ⟨by simp [twoDimProbFst, ENNReal.inv_mul_cancel]⟩
private lemma isProbabilityMeasure_twoDimProbSnd : IsProbabilityMeasure twoDimProbSnd :=
  ⟨by simp [twoDimProbSnd, ENNReal.inv_mul_cancel]⟩
private lemma isProbabilityMeasure_twoDimProbMeasure : IsProbabilityMeasure twoDimProbMeasure :=
  @Measure.prod.instIsProbabilityMeasure _ _ _ _ twoDimProbFst twoDimProbSnd
    isProbabilityMeasure_twoDimProbFst isProbabilityMeasure_twoDimProbSnd
private def twoDimHessianFst (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (if a = 0 then ![1, 2] else ![2, 3])
private def twoDimErrSnd (b : Fin 4) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![if b.val < 2 then (1 : ℝ) else -1, if b.val % 2 = 0 then 1 else -1]
private lemma twoDimHessianFst_posDef (a : Fin 2) : (twoDimHessianFst a).PosDef := by
  rw [twoDimHessianFst, Matrix.posDef_diagonal_iff]; fin_cases a <;> intro i <;> fin_cases i <;>
    norm_num
private lemma twoDimHessianFst_apply (a i j : Fin 2) : twoDimHessianFst a i j =
    if i = j then (if a = 0 then (if i = 0 then 1 else 2) else (if i = 0 then 2 else 3))
    else 0 := by fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [twoDimHessianFst]
private lemma twoDimErrSnd_apply (b : Fin 4) (i : Fin 2) : twoDimErrSnd b i =
    if i = 0 then (if b.val < 2 then 1 else -1) else (if b.val % 2 = 0 then 1 else -1) := by
  fin_cases i <;> simp [twoDimErrSnd]
private lemma integral_twoDimProbMeasure (f : Fin 2 × Fin 4 → ℝ) :
    ∫ ω, f ω ∂twoDimProbMeasure = (8 : ℝ)⁻¹ * ∑ a : Fin 2, ∑ b : Fin 4, f (a, b) := by
  have := isProbabilityMeasure_twoDimProbFst; have := isProbabilityMeasure_twoDimProbSnd
  have h1 : ∀ a, ∫ b, f (a, b) ∂twoDimProbSnd = (4 : ℝ)⁻¹ * ∑ b, f (a, b) := fun a ↦ by
    rw [twoDimProbSnd, integral_smul_measure, integral_count, smul_eq_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
  rw [twoDimProbMeasure, integral_prod _ Integrable.of_finite]; simp_rw [h1]
  rw [twoDimProbFst, integral_smul_measure, integral_count, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← Finset.mul_sum]; ring

/-- Non-degenerate `d = 2` witness on `Ω = Fin 2 × Fin 4` with non-constant random SPD matrix `H`
(eigenvalues `1, 2` and `2, 3`) and independent Rademacher initialization error (`R = 1`),
verifying all hypotheses and exact numerical values (`1 / 4`, `1 / 4`, `5 / 4`) of the repaired
expected metric identities for one step of gradient descent with step size `1 / 2`. -/
theorem ex_twoDimRandomQuad :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (H : Ω → Matrix (Fin 2) (Fin 2) ℝ) (hH : ∀ ω, (H ω).PosDef)
      (xStar x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (P : ℝ[X]),
      ¬ (∀ ω₁ ω₂, H ω₁ = H ω₂) ∧
      Measurable H ∧ H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω) ∧
      AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ ∧
      (∀ i j : Fin 2, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ) ∧
      (∀ i j : Fin 2, ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂ℙ =
        (1 : ℝ) ^ 2 * (if i = j then 1 else 0)) ∧
      P.natDegree = 1 ∧ P.eval 0 = 1 ∧
      P = Optimization.obliviousFOMPoly (Optimization.gradDescentFOM (1 / 2)) 1 ∧
      (∀ m ≤ 2 * P.natDegree + 2, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) ∧
      let x : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
        Optimization.obliviousFOMIter (Optimization.gradDescentFOM (1 / 2))
          (H ω) (xStar ω) (x₀ ω) t
      (∀ ω, x 1 ω - xStar ω = Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω)) ∧
      (∫ ω, ‖x 1 ω - xStar ω‖ ^ 2 ∂ℙ = (2 : ℝ) * (1 : ℝ) ^ 2 *
          ∫ lam, P.eval lam ^ 2 ∂(expectedSpectralDist (by decide) H hH) ∧
        ∫ ω, ‖x 1 ω - xStar ω‖ ^ 2 ∂ℙ = 1 / 4) ∧
      (∫ ω, Optimization.quadObj (H ω) (xStar ω) (x 1 ω) ∂ℙ = ((2 : ℝ) * (1 : ℝ) ^ 2 / 2) *
          ∫ lam, P.eval lam ^ 2 * lam ∂(expectedSpectralDist (by decide) H hH) ∧
        ∫ ω, Optimization.quadObj (H ω) (xStar ω) (x 1 ω) ∂ℙ = 1 / 4) ∧
      (∫ ω, ‖Optimization.quadGrad (H ω) (xStar ω) (x 1 ω)‖ ^ 2 ∂ℙ = (2 : ℝ) * (1 : ℝ) ^ 2 *
          ∫ lam, P.eval lam ^ 2 * lam ^ 2 ∂(expectedSpectralDist (by decide) H hH) ∧
        ∫ ω, ‖Optimization.quadGrad (H ω) (xStar ω) (x 1 ω)‖ ^ 2 ∂ℙ = 5 / 4) := by
  let mΩ : MeasureSpace (Fin 2 × Fin 4) := ⟨twoDimProbMeasure⟩
  have := isProbabilityMeasure_twoDimProbMeasure
  let H : Fin 2 × Fin 4 → Matrix (Fin 2) (Fin 2) ℝ := fun ω ↦ twoDimHessianFst ω.1
  have hH : ∀ ω, (H ω).PosDef := fun ω ↦ twoDimHessianFst_posDef ω.1
  let xStar : Fin 2 × Fin 4 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let x₀ : Fin 2 × Fin 4 → EuclideanSpace ℝ (Fin 2) := fun ω ↦ twoDimErrSnd ω.2
  let P : ℝ[X] := 1 - Polynomial.C (1 / 2 : ℝ) * Polynomial.X
  have hNonConst : ¬ (∀ ω₁ ω₂, H ω₁ = H ω₂) := fun hall ↦ by
    simpa [H, twoDimHessianFst_apply] using congrFun (congrFun (hall (0, 0) (1, 0)) 0) 0
  have hH_meas : Measurable H := measurable_of_countable H
  have hIndep : H ⟂ᵢ[twoDimProbMeasure] (fun ω ↦ x₀ ω - xStar ω) := by
    have := isProbabilityMeasure_twoDimProbFst; have := isProbabilityMeasure_twoDimProbSnd
    rw [show (fun ω ↦ x₀ ω - xStar ω) = fun ω ↦ twoDimErrSnd ω.2 by ext ω; simp [x₀, xStar]]
    exact _root_.ProbabilityTheory.indepFun_prod (measurable_of_countable _)
      (measurable_of_countable _)
  have hv_meas : AEMeasurable (fun ω ↦ x₀ ω - xStar ω) twoDimProbMeasure :=
    (measurable_of_countable _).aemeasurable
  have hv_int : ∀ i j : Fin 2, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j)
      twoDimProbMeasure := fun _ _ ↦ Integrable.of_finite
  have hcov : ∀ i j : Fin 2, ∫ ω, (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j ∂twoDimProbMeasure =
      (1 : ℝ) ^ 2 * (if i = j then 1 else 0) := fun i j ↦ by
    rw [integral_twoDimProbMeasure, Fin.sum_univ_two, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;> simp [x₀, xStar, twoDimErrSnd_apply] <;> norm_num [Fin.isValue]
  have hP_deg : P.natDegree = 1 := by
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt (by simp),
      Polynomial.natDegree_C_mul (by norm_num), Polynomial.natDegree_X]
  have hP_zero : P.eval 0 = 1 := by simp [P]
  let x : ℕ → Fin 2 × Fin 4 → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
    Optimization.obliviousFOMIter (Optimization.gradDescentFOM (1 / 2)) (H ω) (xStar ω) (x₀ ω) t
  have hP_eq : P = Optimization.obliviousFOMPoly (Optimization.gradDescentFOM (1 / 2)) 1 := by
    rw [Optimization.obliviousFOMPoly_def, Fin.sum_univ_one]
    simp [P, Optimization.gradDescentFOM_coeff, sub_eq_add_neg]
  have hx : ∀ ω, x 1 ω - xStar ω =
      Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω) := fun ω ↦ by
    rw [hP_eq]; exact Optimization.obliviousFOMIter_sub_eq_aeval _ _ _ _ 1
  have hH_int : ∀ m ≤ 2 * P.natDegree + 2, Integrable (fun ω ↦ (H ω ^ m).trace)
      twoDimProbMeasure := fun _ _ ↦ Integrable.of_finite
  have hm1 := @expected_sq_norm_sub_eq _ mΩ 2 (by decide) H hH hH_meas.aemeasurable xStar x₀ x 1 P
    hx hv_meas hv_int hIndep 1 hcov (fun m hm ↦ hH_int m (by omega))
  have hm2 := @expected_quadObj_eq _ mΩ 2 (by decide) H hH hH_meas.aemeasurable xStar x₀ x 1 P hx
    hv_meas hv_int hIndep 1 hcov (fun m hm ↦ hH_int m (by omega))
  have hm3 := @expected_sq_norm_quadGrad_eq _ mΩ 2 (by decide) H hH hH_meas.aemeasurable xStar x₀
    x 1 P hx hv_meas hv_int hIndep 1 hcov hH_int
  have hx1_coord : ∀ a b i, (x 1 (a, b) - xStar (a, b)) i =
      (1 - (1 / 2 : ℝ) * H (a, b) i i) * twoDimErrSnd b i := fun a b i ↦ by
    have hstep : x 1 (a, b) - xStar (a, b) =
        twoDimErrSnd b - (1 / 2 : ℝ) • (H (a, b)).toEuclideanLin (twoDimErrSnd b) := by
      rw [hx (a, b)]
      have hP_aeval : Polynomial.aeval (H (a, b)).toEuclideanLin P =
          1 - (1 / 2 : ℝ) • (H (a, b)).toEuclideanLin := by
        dsimp only [P]
        simp only [map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
          Module.algebraMap_end_eq_smul_id, smul_mul_assoc]; rfl
      rw [hP_aeval]; simp only [x₀, xStar, sub_zero, LinearMap.sub_apply, one_apply_eq_self,
        LinearMap.smul_apply]
    rw [hstep]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, H]
    fin_cases i <;> fin_cases a <;> simp [twoDimHessianFst_apply] <;> ring
  have hval1 : ∫ ω, ‖x 1 ω - xStar ω‖ ^ 2 ∂twoDimProbMeasure = 1 / 4 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
    rw [integral_twoDimProbMeasure, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [hx1_coord, H, twoDimHessianFst_apply, twoDimErrSnd_apply]; norm_num [Fin.isValue]
  have hval2 : ∫ ω, Optimization.quadObj (H ω) (xStar ω) (x 1 ω) ∂twoDimProbMeasure = 1 / 4 := by
    have hq_pt : ∀ a b, Optimization.quadObj (H (a, b)) (xStar (a, b)) (x 1 (a, b)) =
        (1 / 2 : ℝ) * ((x 1 (a, b) - xStar (a, b)) 0 ^ 2 * H (a, b) 0 0 +
          (x 1 (a, b) - xStar (a, b)) 1 ^ 2 * H (a, b) 1 1) := fun a b ↦ by
      rw [Optimization.quadObj_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      change (1 / 2 : ℝ) * ⟪x 1 (a, b) - xStar (a, b),
          Matrix.toEuclideanCLM (𝕜 := ℝ) (H (a, b)) (x 1 (a, b) - xStar (a, b))⟫_ℝ = _
      rw [Matrix.inner_toEuclideanCLM]; simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, H]
      fin_cases a <;> simp [twoDimHessianFst_apply] <;> ring
    rw [integral_twoDimProbMeasure, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [hq_pt, hx1_coord, H, twoDimHessianFst_apply, twoDimErrSnd_apply]
    norm_num [Fin.isValue]
  have hval3 :
      ∫ ω, ‖Optimization.quadGrad (H ω) (xStar ω) (x 1 ω)‖ ^ 2 ∂twoDimProbMeasure = 5 / 4 := by
    have hg_pt : ∀ a b, ‖Optimization.quadGrad (H (a, b)) (xStar (a, b)) (x 1 (a, b))‖ ^ 2 =
        (H (a, b) 0 0 * (x 1 (a, b) - xStar (a, b)) 0) ^ 2 +
          (H (a, b) 1 1 * (x 1 (a, b) - xStar (a, b)) 1) ^ 2 := fun a b ↦ by
      rw [Optimization.quadGrad_def, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs, H]
      fin_cases a <;> simp [twoDimHessianFst_apply]
    rw [integral_twoDimProbMeasure, Fin.sum_univ_two, Fin.sum_univ_four]
    simp only [hg_pt, hx1_coord, H, twoDimHessianFst_apply, twoDimErrSnd_apply]
    norm_num [Fin.isValue]
  exact ⟨Fin 2 × Fin 4, mΩ, isProbabilityMeasure_twoDimProbMeasure, H, hH, xStar, x₀, P,
    hNonConst, hH_meas, hIndep, hv_meas, hv_int, hcov, hP_deg, hP_zero, hP_eq, hH_int, hx,
    ⟨hm1, hval1⟩, ⟨hm2, hval2⟩, ⟨hm3, hval3⟩⟩

/-- Refutation of the unscaled Theorem 2.5 formulas (`main.tex:354–356`, missing `d`). -/
theorem thm25_missing_dim_counterexample :
    ∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
      (H : Ω → Matrix (Fin 2) (Fin 2) ℝ) (hH : ∀ ω, (H ω).PosDef)
      (xStar x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (P : ℝ[X]),
      ¬ (∀ ω₁ ω₂, H ω₁ = H ω₂) ∧
      Measurable H ∧ H ⟂ᵢ[ℙ] (fun ω ↦ x₀ ω - xStar ω) ∧
      AEMeasurable (fun ω ↦ x₀ ω - xStar ω) ℙ ∧
      (∀ i j : Fin 2, Integrable (fun ω ↦ (x₀ ω - xStar ω) i * (x₀ ω - xStar ω) j) ℙ) ∧
      (∀ i j, ∫ ω, (x₀ ω - xStar ω) i *
        (x₀ ω - xStar ω) j ∂ℙ = (1 : ℝ) ^ 2 * (if i = j then 1 else 0)) ∧
      P.natDegree = 1 ∧ P.eval 0 = 1 ∧
      P = Optimization.obliviousFOMPoly (Optimization.gradDescentFOM (1 / 2)) 1 ∧
      (∀ m ≤ 4, Integrable (fun ω ↦ (H ω ^ m).trace) ℙ) ∧
      let x := fun t ω ↦ Optimization.obliviousFOMIter
        (Optimization.gradDescentFOM (1 / 2)) (H ω) (xStar ω) (x₀ ω) t
      (∀ ω, x 1 ω - xStar ω = Polynomial.aeval (H ω).toEuclideanLin P (x₀ ω - xStar ω)) ∧
      let μ := expectedSpectralDist (by decide) H hH
      ∫ ω, ‖x 1 ω - xStar ω‖ ^ 2 ∂ℙ ≠ 1 ^ 2 * ∫ lam, P.eval lam ^ 2 ∂μ ∧
      ∫ ω, Optimization.quadObj (H ω) (xStar ω) (x 1 ω) ∂ℙ ≠ (1 ^ 2 / 2) *
        ∫ lam, P.eval lam ^ 2 * lam ∂μ ∧
      ∫ ω, ‖Optimization.quadGrad (H ω) (xStar ω) (x 1 ω)‖ ^ 2 ∂ℙ ≠ 1 ^ 2 *
        ∫ lam, P.eval lam ^ 2 * lam ^ 2 ∂μ := by
  obtain ⟨Ω, m, hP, H, hH, xS, x₀, P, hNC, hHm, hI, hvm, hvi, hC, hdeg, h0, hPeq, hHint, hx,
      ⟨h1, v1⟩, ⟨h2, v2⟩, ⟨h3, v3⟩⟩ := ex_twoDimRandomQuad
  exact ⟨Ω, m, hP, H, hH, xS, x₀, P, hNC, hHm, hI, hvm, hvi, hC, hdeg, h0, hPeq,
    fun m hm ↦ hHint m (by omega), hx, by linarith, by linarith, by linarith⟩

end ExpectedMetrics

end ProbabilityTheory

/-! ### 3. Residual-Polynomial Optimality and Three-Term Recurrences -/

namespace Polynomial

section OptimalResidualPoly

open _root_.Polynomial MeasureTheory

/-- Monic orthogonal polynomials for `p ↦ ∫ p(x) x^k dν(x)` via Gram–Schmidt on `{X ^ n}`. -/
@[expose] def monicWeightedPoly (ν : Measure ℝ) (k : ℕ) (n : ℕ) : ℝ[X] :=
  X ^ n - ∑ j : Fin n,
    C ((∫ x, (X ^ n * monicWeightedPoly ν k j).eval x * x ^ k ∂ν) /
      (∫ x, (monicWeightedPoly ν k j ^ 2).eval x * x ^ k ∂ν)) *
      monicWeightedPoly ν k j
decreasing_by all_goals exact Fin.isLt _

private lemma monicWeightedPoly_monic_and_natDegree (ν : Measure ℝ) (k n : ℕ) :
    (monicWeightedPoly ν k n).Monic ∧ (monicWeightedPoly ν k n).natDegree = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    set S : ℝ[X] := ∑ j : Fin n,
      C ((∫ x, (X ^ n * monicWeightedPoly ν k j).eval x * x ^ k ∂ν) /
        (∫ x, (monicWeightedPoly ν k j ^ 2).eval x * x ^ k ∂ν)) * monicWeightedPoly ν k j
    have hM : monicWeightedPoly ν k n = X ^ n - S := by conv_lhs => rw [monicWeightedPoly]
    have hdeg_lt : S.degree < (X ^ n : ℝ[X]).degree := by
      refine Finset.sum_induction _ (fun q : ℝ[X] ↦ q.degree < (X ^ n : ℝ[X]).degree)
        (fun _ _ ha hb ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt ha hb))
        (by rw [degree_zero, degree_X_pow]; exact WithBot.bot_lt_coe n) fun j _ ↦ ?_
      rw [degree_X_pow]
      calc (C _ * monicWeightedPoly ν k j).degree
          ≤ (C _).degree + (monicWeightedPoly ν k j).degree := degree_mul_le _ _
        _ ≤ 0 + ((monicWeightedPoly ν k j).natDegree : WithBot ℕ) :=
          add_le_add degree_C_le degree_le_natDegree
        _ < (n : WithBot ℕ) := by
          rw [zero_add, (ih j.1 j.isLt).2]; exact WithBot.coe_lt_coe.mpr j.isLt
    have hdeg_eq : (X ^ n - S).degree = (X ^ n : ℝ[X]).degree :=
      degree_sub_eq_left_of_degree_lt hdeg_lt
    rw [degree_X_pow] at hdeg_eq
    rw [hM]; exact ⟨(monic_X_pow n).sub_of_left hdeg_lt, natDegree_eq_of_degree_eq_some hdeg_eq⟩

private lemma integrable_eval_mul_pow {ν : Measure ℝ} (hν : HasFiniteMoments ν) (k : ℕ)
    (p : ℝ[X]) : Integrable (fun x : ℝ ↦ p.eval x * x ^ k) ν := by
  rw [show (fun x : ℝ ↦ p.eval x * x ^ k) = fun x : ℝ ↦ (p * X ^ k).eval x by ext x; simp]
  exact integrable_eval_of_hasFiniteMoments hν (p * X ^ k)

private lemma integrable_eval_sq_mul_pow {ν : Measure ℝ} (hν : HasFiniteMoments ν) (k : ℕ)
    (p : ℝ[X]) : Integrable (fun x : ℝ ↦ p.eval x ^ 2 * x ^ k) ν := by
  rw [show (fun x : ℝ ↦ p.eval x ^ 2 * x ^ k) = fun x : ℝ ↦ (p ^ 2).eval x * x ^ k by ext x; simp]
  exact integrable_eval_mul_pow hν k (p ^ 2)

private noncomputable def weightedMomentLin {ν : Measure ℝ} (hν : HasFiniteMoments ν)
    (k : ℕ) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x, p.eval x * x ^ k ∂ν
  map_add' p q := by
    simp only [eval_add, add_mul]
    exact integral_add (integrable_eval_mul_pow hν k p) (integrable_eval_mul_pow hν k q)
  map_smul' c p := by
    rw [show (fun x : ℝ ↦ (c • p).eval x * x ^ k) = fun x : ℝ ↦ c * (p.eval x * x ^ k) by
      ext x; simp [smul_eq_C_mul, mul_assoc]]
    exact integral_const_mul c _

private lemma integral_sq_mul_pow_pos_of_nonneg {ν : Measure ℝ} (hν : HasFiniteMoments ν)
    (hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x) {l : ℕ}
    (hν_nondeg : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x, Q.eval x ^ 2 * x ^ (l + 2) ∂ν)
    {Q : ℝ[X]} (hQ : Q ≠ 0) : 0 < ∫ x, Q.eval x ^ 2 * x ^ (l + 1) ∂ν := by
  have hint := integrable_eval_sq_mul_pow hν (l + 1) Q
  have hae_nn : 0 ≤ᵐ[ν] fun x : ℝ ↦ Q.eval x ^ 2 * x ^ (l + 1) :=
    hν_nonneg.mono fun x hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx _)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hae_nn) fun heq ↦ ?_
  have hae_zero : (fun x : ℝ ↦ Q.eval x ^ 2 * x ^ (l + 1)) =ᵐ[ν] fun _ ↦ 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hae_nn hint).mp heq.symm
  have hae_zero' : (fun x : ℝ ↦ Q.eval x ^ 2 * x ^ (l + 2)) =ᵐ[ν] fun _ ↦ 0 := by
    filter_upwards [hae_zero] with x hx
    rw [show Q.eval x ^ 2 * x ^ (l + 2) = (Q.eval x ^ 2 * x ^ (l + 1)) * x by ring, hx, zero_mul]
  have hzero : ∫ x, Q.eval x ^ 2 * x ^ (l + 2) ∂ν = 0 := by
    rw [integral_congr_ae hae_zero', integral_zero]
  exact (hν_nondeg Q hQ).ne' hzero

private lemma monicWeightedPoly_mul_eq_zero_of_degree_lt {ν : Measure ℝ}
    (hν : HasFiniteMoments ν) (hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x) {l : ℕ}
    (hν_nondeg : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x, Q.eval x ^ 2 * x ^ (l + 2) ∂ν)
    {t : ℕ} {q : ℝ[X]} (hq : q.degree < t) :
    weightedMomentLin hν (l + 1) (monicWeightedPoly ν (l + 1) t * q) = 0 := by
  have hpos : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x, (Q ^ 2).eval x * x ^ (l + 1) ∂ν := fun Q hQ ↦ by
    simpa only [eval_pow] using integral_sq_mul_pow_pos_of_nonneg hν hν_nonneg hν_nondeg hQ
  have hortho : ∀ n m : ℕ, m < n → weightedMomentLin hν (l + 1)
      (monicWeightedPoly ν (l + 1) n * monicWeightedPoly ν (l + 1) m) = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro m hmn
      have hsym : ∀ j : Fin n, j.1 ≠ m → weightedMomentLin hν (l + 1)
          (monicWeightedPoly ν (l + 1) j * monicWeightedPoly ν (l + 1) m) = 0 := fun j hne ↦ by
        rcases lt_or_gt_of_ne hne with hjm | hmj
        · rw [mul_comm]; exact ih m hmn j.1 hjm
        · exact ih j.1 j.isLt m hmj
      conv_lhs => rw [monicWeightedPoly]
      rw [sub_mul, map_sub, Finset.sum_mul, map_sum]
      have hsum : ∑ j : Fin n, weightedMomentLin hν (l + 1)
          (C ((∫ x, (X ^ n * monicWeightedPoly ν (l + 1) j).eval x * x ^ (l + 1) ∂ν) /
            (∫ x, (monicWeightedPoly ν (l + 1) j ^ 2).eval x * x ^ (l + 1) ∂ν)) *
              monicWeightedPoly ν (l + 1) j * monicWeightedPoly ν (l + 1) m) =
          weightedMomentLin hν (l + 1) (X ^ n * monicWeightedPoly ν (l + 1) m) := by
        let mFin : Fin n := ⟨m, hmn⟩; rw [Finset.sum_eq_single mFin]
        · rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul, ← sq]
          exact div_mul_cancel₀ _
            (hpos _ (monicWeightedPoly_monic_and_natDegree ν (l + 1) m).1.ne_zero).ne'
        · intro j _ hj; rw [mul_assoc, ← smul_eq_C_mul, map_smul, smul_eq_mul,
            hsym j (Fin.val_ne_of_ne hj), mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ mFin) hnot
      rw [hsum, sub_self]
  suffices hgen : ∀ d : ℕ, ∀ q : ℝ[X], q.natDegree ≤ d → q.degree < t →
      weightedMomentLin hν (l + 1) (monicWeightedPoly ν (l + 1) t * q) = 0 from
    hgen q.natDegree q le_rfl hq
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro q hqd hqt
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hq_deg : q.natDegree < t := (natDegree_lt_iff_degree_lt hq0).mpr hqt
      let M := monicWeightedPoly ν (l + 1) q.natDegree
      have hM := monicWeightedPoly_monic_and_natDegree ν (l + 1) q.natDegree
      let r := q - C q.leadingCoeff * M
      rw [show q = C q.leadingCoeff * M + r by simp [r], mul_add, map_add,
        show monicWeightedPoly ν (l + 1) t * (C q.leadingCoeff * M) = q.leadingCoeff •
          (monicWeightedPoly ν (l + 1) t * M) by rw [smul_eq_C_mul]; ring,
        map_smul, hortho t q.natDegree hq_deg, smul_zero, zero_add]
      by_cases hr0 : r = 0
      · simp [hr0]
      · have hr_lt : r.degree < q.degree := by
          have hlc0 : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq0
          have hdeg_eq : q.degree = (C q.leadingCoeff * M).degree := by
            rw [degree_C_mul hlc0, degree_eq_natDegree hM.1.ne_zero, hM.2, degree_eq_natDegree hq0]
          have hlc_eq : q.leadingCoeff = (C q.leadingCoeff * M).leadingCoeff := by
            rw [leadingCoeff_mul, leadingCoeff_C, hM.1, mul_one]
          exact Polynomial.degree_sub_lt_left hdeg_eq hq0 hlc_eq
        have hr_nat : r.natDegree < d := by
          rw [degree_eq_natDegree hr0, degree_eq_natDegree hq0] at hr_lt
          have hlt : r.natDegree < q.natDegree := WithBot.coe_lt_coe.mp hr_lt; omega
        exact ih r.natDegree hr_nat r le_rfl (hr_lt.trans hqt)

/-- Optimal degree-`t` residual polynomial for objective weight `λ ^ l dν`, obtained by
normalizing `monicWeightedPoly ν (l + 1) t` at `0`. -/
@[expose] def optimalResidualPoly (ν : Measure ℝ) (l t : ℕ) : ℝ[X] :=
  C ((monicWeightedPoly ν (l + 1) t).eval 0)⁻¹ * monicWeightedPoly ν (l + 1) t

theorem optimalResidualPoly_def (ν : Measure ℝ) (l t : ℕ) :
    optimalResidualPoly ν l t =
      C ((monicWeightedPoly ν (l + 1) t).eval 0)⁻¹ * monicWeightedPoly ν (l + 1) t := rfl

private lemma residual_sub_eq_X_mul {P P₀ : ℝ[X]} {t : ℕ} (hP_deg : P.natDegree ≤ t)
    (hP_zero : P.eval 0 = 1) (hP₀_deg : P₀.natDegree ≤ t) (hP₀_zero : P₀.eval 0 = 1) :
    ∃ Q : ℝ[X], P = P₀ + X * Q ∧ Q.degree < t := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (by simp [hP_zero, hP₀_zero] : (P - P₀).eval 0 = 0)
  simp only [C_0, sub_zero] at hQ; refine ⟨Q, eq_add_of_sub_eq' hQ, ?_⟩
  by_cases hQ0 : Q = 0
  · simp only [hQ0, degree_zero]; exact WithBot.bot_lt_coe t
  · have hdeg_sub : (P - P₀).natDegree ≤ t := (natDegree_sub_le P P₀).trans (max_le hP_deg hP₀_deg)
    have hdeg_XQ : (X * Q).natDegree = Q.natDegree + 1 := natDegree_X_mul hQ0
    rw [← hQ] at hdeg_XQ
    have hlt : Q.natDegree < t := by omega
    rw [degree_eq_natDegree hQ0]; exact WithBot.coe_lt_coe.mpr hlt

section OptimalResidualPolyTheorems

variable {ν : Measure ℝ} (hν : HasFiniteMoments ν) (hν_nonneg : ∀ᵐ x ∂ν, 0 ≤ x) {l : ℕ}
  (hν_nondeg : ∀ Q : ℝ[X], Q ≠ 0 → 0 < ∫ x, Q.eval x ^ 2 * x ^ (l + 2) ∂ν)

include hν hν_nonneg hν_nondeg

private lemma monicWeightedPoly_eval_zero_ne_zero (t : ℕ) :
    (monicWeightedPoly ν (l + 1) t).eval 0 ≠ 0 := by
  cases t with
  | zero =>
    rw [eq_one_of_monic_natDegree_zero (monicWeightedPoly_monic_and_natDegree ν (l + 1) 0).1
      (monicWeightedPoly_monic_and_natDegree ν (l + 1) 0).2]; simp
  | succ s =>
    intro hev; obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr hev; simp only [C_0, sub_zero] at hQ
    have hQ_ne : Q ≠ 0 := fun hQ0 ↦
      (monicWeightedPoly_monic_and_natDegree ν (l + 1) (s + 1)).1.ne_zero (by simp [hQ, hQ0])
    have hdegX : (X * Q).natDegree = Q.natDegree + 1 := natDegree_X_mul hQ_ne
    rw [← hQ, (monicWeightedPoly_monic_and_natDegree ν (l + 1) (s + 1)).2] at hdegX
    have hlt : Q.natDegree < s + 1 := by omega
    have hdegQ : Q.degree < ↑(s + 1) := by
      rw [degree_eq_natDegree hQ_ne]; exact WithBot.coe_lt_coe.mpr hlt
    have hzero := monicWeightedPoly_mul_eq_zero_of_degree_lt hν hν_nonneg hν_nondeg hdegQ
    have hfun : (fun x : ℝ ↦ (X * Q * Q).eval x * x ^ (l + 1)) =
        fun x : ℝ ↦ Q.eval x ^ 2 * x ^ (l + 2) := by
      ext x; simp only [eval_mul, eval_X, pow_succ]; ring
    rw [hQ] at hzero; change ∫ x, (X * Q * Q).eval x * x ^ (l + 1) ∂ν = 0 at hzero
    rw [hfun] at hzero; exact (hν_nondeg Q hQ_ne).ne' hzero

/-- Exact degree of `optimalResidualPoly ν l t`. -/
theorem optimalResidualPoly_natDegree_eq (t : ℕ) : (optimalResidualPoly ν l t).natDegree = t := by
  rw [optimalResidualPoly_def, natDegree_C_mul
    (inv_ne_zero (monicWeightedPoly_eval_zero_ne_zero hν hν_nonneg hν_nondeg t))]
  exact (monicWeightedPoly_monic_and_natDegree ν (l + 1) t).2

/-- Degree upper bound `(optimalResidualPoly ν l t).natDegree ≤ t`. -/
theorem optimalResidualPoly_natDegree_le (t : ℕ) : (optimalResidualPoly ν l t).natDegree ≤ t :=
  (optimalResidualPoly_natDegree_eq hν hν_nonneg hν_nondeg t).le

/-- Nonvanishing of `optimalResidualPoly ν l t`. -/
theorem optimalResidualPoly_ne_zero (t : ℕ) : optimalResidualPoly ν l t ≠ 0 := by
  rw [optimalResidualPoly_def]
  exact mul_ne_zero (C_ne_zero.mpr (inv_ne_zero
    (monicWeightedPoly_eval_zero_ne_zero hν hν_nonneg hν_nondeg t)))
    (monicWeightedPoly_monic_and_natDegree ν (l + 1) t).1.ne_zero

/-- Residual normalization `(optimalResidualPoly ν l t).eval 0 = 1`. -/
theorem optimalResidualPoly_eval_zero (t : ℕ) : (optimalResidualPoly ν l t).eval 0 = 1 := by
  rw [optimalResidualPoly_def, eval_mul, eval_C,
    inv_mul_cancel₀ (monicWeightedPoly_eval_zero_ne_zero hν hν_nonneg hν_nondeg t)]

/-- Orthogonality of `optimalResidualPoly ν l t` to every polynomial `Q` of degree `< t` with
respect to `x ^ (l + 1) dν`. -/
theorem optimalResidualPoly_orthogonal (t : ℕ) {Q : ℝ[X]} (hQ : Q.degree < t) :
    ∫ x, (optimalResidualPoly ν l t).eval x * Q.eval x * x ^ (l + 1) ∂ν = 0 := by
  have hM := monicWeightedPoly_mul_eq_zero_of_degree_lt hν hν_nonneg hν_nondeg hQ
  change ∫ x, (monicWeightedPoly ν (l + 1) t * Q).eval x * x ^ (l + 1) ∂ν = 0 at hM
  simp only [eval_mul, mul_assoc] at hM
  rw [optimalResidualPoly_def]; simp only [eval_mul, eval_C, mul_assoc, integral_const_mul, hM,
    mul_zero]

/-- Orthogonality of `optimalResidualPoly ν l t` to every `Q` with `Q.natDegree < t` with respect
to `x ^ (l + 1) dν`. -/
theorem optimalResidualPoly_orthogonal_of_natDegree_lt (t : ℕ) {Q : ℝ[X]} (hQ : Q.natDegree < t) :
    ∫ x, (optimalResidualPoly ν l t).eval x * Q.eval x * x ^ (l + 1) ∂ν = 0 := by
  by_cases hQ0 : Q = 0
  · simp [hQ0]
  · exact optimalResidualPoly_orthogonal hν hν_nonneg hν_nondeg t
      ((natDegree_lt_iff_degree_lt hQ0).mp hQ)

/-- Uniqueness of the orthogonal residual polynomial: any residual polynomial `P` of degree `≤ t`
orthogonal to all polynomials of degree `< t` with respect to `x ^ (l + 1) dν` equals
`optimalResidualPoly ν l t`. -/
theorem eq_optimalResidualPoly_of_orthogonal {t : ℕ} {P : ℝ[X]} (hP_deg : P.natDegree ≤ t)
    (hP_zero : P.eval 0 = 1)
    (hP_orth : ∀ Q : ℝ[X], Q.natDegree < t → ∫ x, P.eval x * Q.eval x * x ^ (l + 1) ∂ν = 0) :
    P = optimalResidualPoly ν l t := by
  obtain ⟨Q, hPQ, hQ_deg⟩ := residual_sub_eq_X_mul hP_deg hP_zero
    (optimalResidualPoly_natDegree_le hν hν_nonneg hν_nondeg t)
    (optimalResidualPoly_eval_zero hν hν_nonneg hν_nondeg t)
  by_cases hQ0 : Q = 0
  · simp [hPQ, hQ0]
  · exfalso; have hP_Q := hP_orth Q ((natDegree_lt_iff_degree_lt hQ0).mpr hQ_deg)
    have hfun : (fun x : ℝ ↦ P.eval x * Q.eval x * x ^ (l + 1)) = fun x : ℝ ↦
        (optimalResidualPoly ν l t).eval x * Q.eval x * x ^ (l + 1) +
          Q.eval x ^ 2 * x ^ (l + 2) := by
      ext x; rw [hPQ]; simp only [eval_add, eval_mul, eval_X, pow_succ]; ring
    have hi1 : Integrable (fun x : ℝ ↦ (optimalResidualPoly ν l t).eval x * Q.eval x * x ^ (l + 1))
        ν := by
      rw [show (fun x : ℝ ↦ (optimalResidualPoly ν l t).eval x * Q.eval x * x ^ (l + 1)) =
        fun x : ℝ ↦ (optimalResidualPoly ν l t * Q).eval x * x ^ (l + 1) by ext x; simp]
      exact integrable_eval_mul_pow hν (l + 1) (optimalResidualPoly ν l t * Q)
    rw [hfun, integral_add hi1 (integrable_eval_sq_mul_pow hν (l + 2) Q),
      optimalResidualPoly_orthogonal hν hν_nonneg hν_nondeg t hQ_deg, zero_add] at hP_Q
    exact (hν_nondeg Q hQ0).ne' hP_Q

private lemma integral_residual_add_X_mul {t : ℕ} {P Q : ℝ[X]}
    (hPQ : P = optimalResidualPoly ν l t + X * Q) (hQ_deg : Q.degree < t) :
    ∫ x, P.eval x ^ 2 * x ^ l ∂ν =
      ∫ x, (optimalResidualPoly ν l t).eval x ^ 2 * x ^ l ∂ν +
        ∫ x, Q.eval x ^ 2 * x ^ (l + 2) ∂ν := by
  let P₀ := optimalResidualPoly ν l t
  have h2 : Integrable (fun x : ℝ ↦ 2 * (P₀.eval x * Q.eval x * x ^ (l + 1))) ν := by
    rw [show (fun x : ℝ ↦ 2 * (P₀.eval x * Q.eval x * x ^ (l + 1))) =
      fun x : ℝ ↦ 2 * ((P₀ * Q).eval x * x ^ (l + 1)) by ext x; simp]
    exact (integrable_eval_mul_pow hν (l + 1) (P₀ * Q)).const_mul 2
  have h3 := integrable_eval_sq_mul_pow hν (l + 2) Q
  have hfun : (fun x : ℝ ↦ P.eval x ^ 2 * x ^ l) = fun x : ℝ ↦ P₀.eval x ^ 2 * x ^ l +
      ((fun x : ℝ ↦ 2 * (P₀.eval x * Q.eval x * x ^ (l + 1))) +
        fun x : ℝ ↦ Q.eval x ^ 2 * x ^ (l + 2)) x := by
    ext x; rw [hPQ]; simp only [Pi.add_apply, eval_add, eval_mul, eval_X, pow_succ]; ring
  rw [hfun, integral_add (integrable_eval_sq_mul_pow hν l P₀) (h2.add h3)]
  simp only [Pi.add_apply]
  rw [integral_add h2 h3, integral_const_mul,
    optimalResidualPoly_orthogonal hν hν_nonneg hν_nondeg t hQ_deg, mul_zero, zero_add]

/-- Minimality of `optimalResidualPoly ν l t` among all degree-`≤ t` residual polynomials with
respect to `∫ P(λ)^2 λ^l dν`. -/
theorem integral_optimalResidualPoly_le {t : ℕ} {P : ℝ[X]} (hP_deg : P.natDegree ≤ t)
    (hP_zero : P.eval 0 = 1) :
    ∫ x, (optimalResidualPoly ν l t).eval x ^ 2 * x ^ l ∂ν ≤ ∫ x, P.eval x ^ 2 * x ^ l ∂ν := by
  obtain ⟨Q, hPQ, hQ_deg⟩ := residual_sub_eq_X_mul hP_deg hP_zero
    (optimalResidualPoly_natDegree_le hν hν_nonneg hν_nondeg t)
    (optimalResidualPoly_eval_zero hν hν_nonneg hν_nondeg t)
  rw [integral_residual_add_X_mul hν hν_nonneg hν_nondeg hPQ hQ_deg]
  have hnn : 0 ≤ ∫ x, Q.eval x ^ 2 * x ^ (l + 2) ∂ν :=
    integral_nonneg_of_ae (hν_nonneg.mono fun x hx ↦ mul_nonneg (sq_nonneg _) (pow_nonneg hx _))
  linarith

/-- Strict minimality of `optimalResidualPoly ν l t` among degree-`≤ t` residual polynomials
distinct from `optimalResidualPoly ν l t`. -/
theorem integral_optimalResidualPoly_lt {t : ℕ} {P : ℝ[X]} (hP_deg : P.natDegree ≤ t)
    (hP_zero : P.eval 0 = 1) (hne : P ≠ optimalResidualPoly ν l t) :
    ∫ x, (optimalResidualPoly ν l t).eval x ^ 2 * x ^ l ∂ν < ∫ x, P.eval x ^ 2 * x ^ l ∂ν := by
  obtain ⟨Q, hPQ, hQ_deg⟩ := residual_sub_eq_X_mul hP_deg hP_zero
    (optimalResidualPoly_natDegree_le hν hν_nonneg hν_nondeg t)
    (optimalResidualPoly_eval_zero hν hν_nonneg hν_nondeg t)
  have hQ0 : Q ≠ 0 := fun h0 ↦ hne (by simp [hPQ, h0])
  rw [integral_residual_add_X_mul hν hν_nonneg hν_nondeg hPQ hQ_deg]; linarith [hν_nondeg Q hQ0]

/-- Existence and uniqueness of the optimal residual polynomial characterized by both weighted
orthogonality and variance-weighted quadratic minimization. -/
theorem existsUnique_optimalResidualPoly (t : ℕ) :
    ∃! P₀ : ℝ[X], P₀.natDegree ≤ t ∧ P₀.eval 0 = 1 ∧
      (∀ Q : ℝ[X], Q.natDegree < t → ∫ x, P₀.eval x * Q.eval x * x ^ (l + 1) ∂ν = 0) ∧
      (∀ P : ℝ[X], P.natDegree ≤ t → P.eval 0 = 1 →
        ∫ x, P₀.eval x ^ 2 * x ^ l ∂ν ≤ ∫ x, P.eval x ^ 2 * x ^ l ∂ν) :=
  ⟨optimalResidualPoly ν l t, ⟨optimalResidualPoly_natDegree_le hν hν_nonneg hν_nondeg t,
      optimalResidualPoly_eval_zero hν hν_nonneg hν_nondeg t,
      fun _ hQ ↦ optimalResidualPoly_orthogonal_of_natDegree_lt hν hν_nonneg hν_nondeg t hQ,
      fun _ hdeg h0 ↦ integral_optimalResidualPoly_le hν hν_nonneg hν_nondeg hdeg h0⟩,
    fun _ ⟨hdeg, h0, horth, _⟩ ↦
      eq_optimalResidualPoly_of_orthogonal hν hν_nonneg hν_nondeg hdeg h0 horth⟩

/-- Three-term recurrence for `(optimalResidualPoly ν l t)` via
`Polynomial.exists_threeTermRecurrence_of_orthogonal`. -/
theorem optimalResidualPoly_threeTermRecurrence :
    ∃ a b c : ℕ → ℝ, (∀ n, a n ≠ 0) ∧
      X * optimalResidualPoly ν l 0 =
        C (a 0) * optimalResidualPoly ν l 1 + C (b 0) * optimalResidualPoly ν l 0 ∧
      ∀ n, X * optimalResidualPoly ν l (n + 1) =
        C (a (n + 1)) * optimalResidualPoly ν l (n + 2) +
          C (b (n + 1)) * optimalResidualPoly ν l (n + 1) +
          C (c (n + 1)) * optimalResidualPoly ν l n := by
  refine exists_threeTermRecurrence_of_orthogonal (I := weightedMomentLin hν (l + 1))
    (P := optimalResidualPoly ν l) (fun n ↦ ?_) (fun m n hmn ↦ ?_) (fun n ↦ ?_)
  · exact (degree_eq_natDegree (optimalResidualPoly_ne_zero hν hν_nonneg hν_nondeg n)).trans
      (congrArg Nat.cast (optimalResidualPoly_natDegree_eq hν hν_nonneg hν_nondeg n))
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · change ∫ x,
          (optimalResidualPoly ν l m * optimalResidualPoly ν l n).eval x * x ^ (l + 1) ∂ν = 0
      rw [mul_comm]; simpa only [eval_mul, mul_assoc] using
        optimalResidualPoly_orthogonal_of_natDegree_lt hν hν_nonneg hν_nondeg n
          (by rw [optimalResidualPoly_natDegree_eq hν hν_nonneg hν_nondeg m]; exact hlt)
    · change ∫ x,
          (optimalResidualPoly ν l m * optimalResidualPoly ν l n).eval x * x ^ (l + 1) ∂ν = 0
      simpa only [eval_mul, mul_assoc] using
        optimalResidualPoly_orthogonal_of_natDegree_lt hν hν_nonneg hν_nondeg m
          (by rw [optimalResidualPoly_natDegree_eq hν hν_nonneg hν_nondeg n]; exact hgt)
  · change ∫ x, (optimalResidualPoly ν l n * optimalResidualPoly ν l n).eval x * x ^ (l + 1) ∂ν ≠ 0
    rw [show (fun x : ℝ ↦
        (optimalResidualPoly ν l n * optimalResidualPoly ν l n).eval x * x ^ (l + 1)) =
        fun x : ℝ ↦ (optimalResidualPoly ν l n).eval x ^ 2 * x ^ (l + 1) by ext x; simp [sq]]
    exact (integral_sq_mul_pow_pos_of_nonneg hν hν_nonneg hν_nondeg
      (optimalResidualPoly_ne_zero hν hν_nonneg hν_nondeg n)).ne'

/-- Normalized residual three-term recurrence for `P_t = optimalResidualPoly ν l t`:
`P_{t+1} = (a_t + b_t X) P_t + (1 - a_t) P_{t-1}` with `a_0 = 1`. -/
theorem optimalResidualPoly_residual_threeTermRecurrence :
    ∃ a b : ℕ → ℝ, a 0 = 1 ∧
      ∀ t, optimalResidualPoly ν l (t + 1) =
        (C (a t) + C (b t) * X) * optimalResidualPoly ν l t +
          C (1 - a t) * optimalResidualPoly ν l (t - 1) := by
  obtain ⟨u, v, w, hu, h0, hrec⟩ := optimalResidualPoly_threeTermRecurrence hν hν_nonneg hν_nondeg
  have hP0 := optimalResidualPoly_eval_zero hν hν_nonneg hν_nondeg
  have h0_sum : u 0 + v 0 = 0 := by simpa [hP0] using (congrArg (Polynomial.eval 0) h0).symm
  have hrec_sum : ∀ n, u (n + 1) + v (n + 1) + w (n + 1) = 0 := fun n ↦ by
    simpa [hP0] using (congrArg (Polynomial.eval 0) (hrec n)).symm
  let a : ℕ → ℝ := fun t ↦ if t = 0 then 1 else -v t / u t; let b : ℕ → ℝ := fun t ↦ (u t)⁻¹
  refine ⟨a, b, rfl, fun t ↦ ?_⟩
  cases t with
  | zero =>
    have h0' : C (u 0)⁻¹ * (X * optimalResidualPoly ν l 0) =
        optimalResidualPoly ν l 1 + C ((u 0)⁻¹ * v 0) * optimalResidualPoly ν l 0 := by
      simpa only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (hu 0), C_1, one_mul] using
        congrArg (C (u 0)⁻¹ * ·) h0
    have hv0 : (u 0)⁻¹ * v 0 = -1 := by
      rw [show v 0 = -u 0 by linarith [h0_sum], mul_neg, inv_mul_cancel₀ (hu 0)]
    rw [eq_sub_of_add_eq h0'.symm, hv0]
    simp only [a, b, ↓reduceIte, sub_self, map_zero, zero_mul, add_zero, map_one, map_neg]; ring
  | succ n =>
    have hr' : C (u (n + 1))⁻¹ * (X * optimalResidualPoly ν l (n + 1)) =
        optimalResidualPoly ν l (n + 2) +
          C ((u (n + 1))⁻¹ * v (n + 1)) * optimalResidualPoly ν l (n + 1) +
          C ((u (n + 1))⁻¹ * w (n + 1)) * optimalResidualPoly ν l n := by
      simpa only [mul_add, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (hu (n + 1)), C_1, one_mul]
        using congrArg (C (u (n + 1))⁻¹ * ·) (hrec n)
    have hP2 : optimalResidualPoly ν l (n + 2) =
        C (u (n + 1))⁻¹ * (X * optimalResidualPoly ν l (n + 1)) -
          C ((u (n + 1))⁻¹ * v (n + 1)) * optimalResidualPoly ν l (n + 1) -
          C ((u (n + 1))⁻¹ * w (n + 1)) * optimalResidualPoly ν l n := by
      rw [eq_sub_iff_add_eq, eq_sub_iff_add_eq, add_right_comm, ← hr']
    have ha_eq : (u (n + 1))⁻¹ * v (n + 1) = -(-v (n + 1) / u (n + 1)) := by ring
    have hw_eq : (u (n + 1))⁻¹ * w (n + 1) = -(1 - -v (n + 1) / u (n + 1)) := by
      rw [show w (n + 1) = -(u (n + 1) + v (n + 1)) by linarith [hrec_sum n]]
      field_simp [hu (n + 1)]; ring
    rw [hP2, ha_eq, hw_eq]
    simp only [a, b, Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, C_neg]; ring

/-- The optimal residual polynomial family `optimalResidualPoly ν l` is generated by a
momentum method polynomial recurrence `Optimization.momentumMethodPoly`. -/
theorem optimalResidualPoly_eq_momentumMethodPoly :
    ∃ h m : ℕ → ℝ, ∀ t, optimalResidualPoly ν l t = Optimization.momentumMethodPoly h m t := by
  obtain ⟨a, b, _, hrec⟩ := optimalResidualPoly_residual_threeTermRecurrence hν hν_nonneg hν_nondeg
  refine ⟨b, fun t ↦ a t - 1, fun t ↦ ?_⟩
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => simp [optimalResidualPoly_def, eq_one_of_monic_natDegree_zero
        (monicWeightedPoly_monic_and_natDegree ν (l + 1) 0).1
        (monicWeightedPoly_monic_and_natDegree ν (l + 1) 0).2]
    | succ s => rw [hrec s, Optimization.momentumMethodPoly_succ, ← ih s (Nat.lt_succ_self s),
        ← ih (s - 1) (by omega)]; simp only [C_sub, C_1]; ring

end OptimalResidualPolyTheorems
end OptimalResidualPoly
end Polynomial
end Papers.arxiv_2206_09901
end
