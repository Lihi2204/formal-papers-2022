module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Derivative Tensors, Centered Moment Scalars, Standing Assumptions, and Benchmark Identities

This module formalizes the Fréchet derivative tensors, second, third, and fourth centered moment
tensors, contracted asymptotic scalars $\sigma_1, \sigma_2, \sigma_3, \sigma_4, \sigma'_3,
\sigma_{12}$, standing regularity, moment, positivity, and symmetry assumptions, and analytical
benchmark identities under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.stdBasis`, `Papers.arxiv_2208_07996.gradVec`,
  `Papers.arxiv_2208_07996.hessianMatrix`, `Papers.arxiv_2208_07996.thirdDerivTensor`,
  `Papers.arxiv_2208_07996.thirdForm`:
  standard Euclidean basis, gradient vector, Hessian matrix, third-order Fréchet derivative tensor,
  and trilinear tensor contraction.
- `Papers.arxiv_2208_07996.moment2Matrix`, `Papers.arxiv_2208_07996.moment3Tensor`,
  `Papers.arxiv_2208_07996.moment4Tensor`,
  `Papers.arxiv_2208_07996.sigma1`, `Papers.arxiv_2208_07996.sigma2`,
  `Papers.arxiv_2208_07996.sigma3`, `Papers.arxiv_2208_07996.sigma4`,
  `Papers.arxiv_2208_07996.sigma3Prime`,
  `Papers.arxiv_2208_07996.scalingMatrixA`, `Papers.arxiv_2208_07996.sigma12`:
  second, third, and fourth centered moment tensors $M_2, M_3, M_4$ and contracted asymptotic
  scalars.
- `Papers.arxiv_2208_07996.HasFiniteMomentsUpTo8`,
  `Papers.arxiv_2208_07996.HasBoundedFourthDeriv`,
  `Papers.arxiv_2208_07996.IsConvexWithBoundedFourthDeriv`,
  `Papers.arxiv_2208_07996.HasFiniteMomentsAllOrders`,
  `Papers.arxiv_2208_07996.HasPositiveLowerBound`,
  `Papers.arxiv_2208_07996.IsSymmetricAbout`:
  standing moment, smoothness, convexity, positivity, and symmetry assumptions.
- `Papers.arxiv_2208_07996.relativeRMSE`, `Papers.arxiv_2208_07996.relativeBias`,
  `Papers.arxiv_2208_07996.concaveOn_ciInf_affine`,
  `Papers.arxiv_2208_07996.discreteEntropyCovTrace`:
  relative evaluation metrics, concavity of parametric infima of affine families, and Miller–Madow
  discrete entropy covariance-Hessian trace identity.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{sec:thm}` (§3),
  `\label{assump:pos}`: `stdBasis`, `gradVec`, `hessianMatrix`, `thirdDerivTensor`, `thirdForm`,
  `moment2Matrix`, `moment3Tensor`, `moment4Tensor`, `sigma1`, `sigma2`, `sigma3`, `sigma4`,
  `sigma3Prime`, `scalingMatrixA`, `sigma12`, `sigma12_eq_mul_of_dim_one`,
  `HasFiniteMomentsUpTo8`, `HasBoundedFourthDeriv`, `IsConvexWithBoundedFourthDeriv`,
  `HasFiniteMomentsAllOrders`, `HasPositiveLowerBound`, `IsSymmetricAbout`.
- `\label{sec:exp}` (§4),
  `\label{eqn:opt_cons}`: `relativeRMSE`, `relativeBias`, `concaveOn_ciInf_affine`,
  `convexOn_ciSup_affine`, `discreteEntropyCovMatrix`, `discreteEntropyHessianMatrix`,
  `discreteEntropyCovTrace`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Derivatives, Moment Tensors, Contracted Scalars, and Standing Assumptions -/

/-- The $a$-th standard basis vector $\mathbf{e}_a \in \mathbb{R}^d$. -/
noncomputable def stdBasis {d : ℕ} (a : Fin d) : EuclideanSpace ℝ (Fin d) :=
  EuclideanSpace.single a 1

/-- Defining formula for `stdBasis`. -/
lemma stdBasis_def {d : ℕ} (a : Fin d) :
    stdBasis a = EuclideanSpace.single a 1 :=
  by rfl

/-- Coordinate evaluation of `stdBasis`: $(\mathbf{e}_a)^b = \delta_{ab}$. -/
@[simp, grind =]
theorem stdBasis_apply {d : ℕ} (a b : Fin d) :
    stdBasis a b = if b = a then 1 else 0 := by
  simp [stdBasis_def, PiLp.single_apply]

/-- Each standard basis vector $\mathbf{e}_a$ has Euclidean norm $1$. -/
@[simp, grind =]
theorem norm_stdBasis {d : ℕ} (a : Fin d) :
    ‖stdBasis a‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 a

/-- Expansion of any vector $\mathbf{v} \in \mathbb{R}^d$ in the standard basis:
$\mathbf{v} = \sum_{a=1}^d v^a \mathbf{e}_a$. -/
theorem eq_sum_stdBasis {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    v = ∑ a : Fin d, v a • stdBasis a := by
  ext b
  change (EuclideanSpace.proj b) v = (EuclideanSpace.proj b) (∑ a : Fin d, v a • stdBasis a)
  rw [map_sum]
  simp only [map_smul, EuclideanSpace.coe_proj, stdBasis_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The gradient vector $\nabla F(\mathbf{x}) \in \mathbb{R}^d$ of $F : \mathbb{R}^d \to \mathbb{R}$
at $\mathbf{x}$, with coordinates $\partial_a F(\mathbf{x}) = DF(\mathbf{x})[\mathbf{e}_a]$. -/
noncomputable def gradVec {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun a : Fin d ↦ fderiv ℝ F x (stdBasis a)

/-- Defining formula for `gradVec`. -/
lemma gradVec_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradVec F x = WithLp.toLp 2 fun a : Fin d ↦ fderiv ℝ F x (stdBasis a) :=
  by rfl

/-- Coordinate evaluation of `gradVec`:
$(\nabla F(\mathbf{x}))^a = DF(\mathbf{x})[\mathbf{e}_a]$. -/
@[simp, grind =]
theorem gradVec_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    gradVec F x a = fderiv ℝ F x (stdBasis a) :=
  by rfl

/-- The Euclidean inner product $\langle \nabla F(\mathbf{x}), \mathbf{v} \rangle$ equals the
Fréchet derivative $DF(\mathbf{x})[\mathbf{v}]$. -/
theorem inner_gradVec_eq_fderiv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    ⟪gradVec F x, v⟫_ℝ = fderiv ℝ F x v := by
  conv_rhs => rw [eq_sum_stdBasis v]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [gradVec_apply, map_smul, smul_eq_mul]
  change v a * fderiv ℝ F x (stdBasis a) = v a * fderiv ℝ F x (stdBasis a)
  rfl

/-- The Hessian matrix $H(\mathbf{x}) = \nabla^2 F(\mathbf{x}) \in \mathbb{R}^{d \times d}$ with
entries $\partial^2_{ab} F(\mathbf{x}) = D^2 F(\mathbf{x})[\mathbf{e}_a, \mathbf{e}_b]$. -/
noncomputable def hessianMatrix {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b ↦ iteratedFDeriv ℝ 2 F x ![stdBasis a, stdBasis b]

/-- Defining formula for `hessianMatrix`. -/
lemma hessianMatrix_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix F x = fun a b ↦ iteratedFDeriv ℝ 2 F x ![stdBasis a, stdBasis b] :=
  by rfl

/-- Entry evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    hessianMatrix F x a b = iteratedFDeriv ℝ 2 F x ![stdBasis a, stdBasis b] :=
  by rfl

private lemma continuousMultilinearMap_update_eq_sum {d k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) ℝ)
    (m : Fin k → EuclideanSpace ℝ (Fin d)) (i : Fin k) (w : EuclideanSpace ℝ (Fin d)) :
    M (Function.update m i w) =
      ∑ a : Fin d, w a * M (Function.update m i (stdBasis a)) := by
  change M.toMultilinearMap (Function.update m i w) =
    ∑ a : Fin d, w a * M (Function.update m i (stdBasis a))
  conv_lhs => rw [eq_sum_stdBasis w]
  rw [M.map_update_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change M (Function.update m i (w a • stdBasis a)) =
    w a * M (Function.update m i (stdBasis a))
  rw [M.map_update_smul, smul_eq_mul]

private lemma update_vec2_zero {α : Type*} (u v z : α) :
    Function.update ![u, v] (0 : Fin 2) z = ![z, v] := by ext i; fin_cases i <;> rfl

private lemma update_vec2_one {α : Type*} (u v z : α) :
    Function.update ![u, v] (1 : Fin 2) z = ![u, z] := by ext i; fin_cases i <;> rfl

private lemma update_vec3_zero {α : Type*} (u v w z : α) :
    Function.update ![u, v, w] (0 : Fin 3) z = ![z, v, w] := by ext i; fin_cases i <;> rfl

private lemma update_vec3_one {α : Type*} (u v w z : α) :
    Function.update ![u, v, w] (1 : Fin 3) z = ![u, z, w] := by ext i; fin_cases i <;> rfl

private lemma update_vec3_two {α : Type*} (u v w z : α) :
    Function.update ![u, v, w] (2 : Fin 3) z = ![u, v, z] := by ext i; fin_cases i <;> rfl

/-- The quadratic form
$\|\mathbf{v}\|_{H(\mathbf{x})}^2 = \mathbf{v}^T \nabla^2 F(\mathbf{x}) \mathbf{v}$
equals the second Fréchet derivative $D^2 F(\mathbf{x})[\mathbf{v}, \mathbf{v}]$. -/
theorem quadForm_hessianMatrix_eq_iteratedFDeriv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    quadForm (hessianMatrix F x) v = iteratedFDeriv ℝ 2 F x ![v, v] := by
  let M := iteratedFDeriv ℝ 2 F x
  have h0 : M ![v, v] = ∑ a : Fin d, v a * M ![stdBasis a, v] := by
    simpa only [update_vec2_zero] using continuousMultilinearMap_update_eq_sum M ![v, v] 0 v
  have h1 : ∀ a : Fin d, M ![stdBasis a, v] =
      ∑ b : Fin d, v b * M ![stdBasis a, stdBasis b] := fun a ↦ by
    simpa only [update_vec2_one] using
      continuousMultilinearMap_update_eq_sum M ![stdBasis a, v] 1 v
  change quadForm (hessianMatrix F x) v = M ![v, v]
  rw [h0]
  simp_rw [h1, quadForm_def, hessianMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- The third-order derivative tensor $\nabla^3 F(\mathbf{x}) \in \mathbb{R}^{d \times d \times d}$
with components
$\partial^3_{abc} F(\mathbf{x}) = D^3 F(\mathbf{x})[\mathbf{e}_a, \mathbf{e}_b, \mathbf{e}_c]$. -/
noncomputable def thirdDerivTensor {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → Fin d → Fin d → ℝ :=
  fun a b c ↦ iteratedFDeriv ℝ 3 F x ![stdBasis a, stdBasis b, stdBasis c]

/-- Defining formula for `thirdDerivTensor`. -/
lemma thirdDerivTensor_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    thirdDerivTensor F x =
      fun a b c ↦ iteratedFDeriv ℝ 3 F x ![stdBasis a, stdBasis b, stdBasis c] := by rfl

/-- Entry evaluation of `thirdDerivTensor`. -/
@[simp, grind =]
theorem thirdDerivTensor_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (a b c : Fin d) :
    thirdDerivTensor F x a b c =
      iteratedFDeriv ℝ 3 F x ![stdBasis a, stdBasis b, stdBasis c] := by rfl

/-- Trilinear contraction $T_{abc} u^a v^b w^c = \sum_{a,b,c=1}^d T_{abc} u^a v^b w^c$ of a rank-3
tensor $T$ against vectors $\mathbf{u}, \mathbf{v}, \mathbf{w} \in \mathbb{R}^d$. -/
noncomputable def thirdForm {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (u v w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, T a b c * u a * v b * w c

/-- Defining formula for `thirdForm`. -/
lemma thirdForm_def {d : ℕ} (T : Fin d → Fin d → Fin d → ℝ)
    (u v w : EuclideanSpace ℝ (Fin d)) :
    thirdForm T u v w = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, T a b c * u a * v b * w c := by rfl

/-- Contracting `thirdDerivTensor F x` against $(\mathbf{u}, \mathbf{v}, \mathbf{w})$ via
`thirdForm` equals the third Fréchet derivative
$D^3 F(\mathbf{x})[\mathbf{u}, \mathbf{v}, \mathbf{w}]$. -/
theorem thirdForm_thirdDerivTensor_eq_iteratedFDeriv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x u v w : EuclideanSpace ℝ (Fin d)) :
    thirdForm (thirdDerivTensor F x) u v w = iteratedFDeriv ℝ 3 F x ![u, v, w] := by
  let M := iteratedFDeriv ℝ 3 F x
  have h0 : M ![u, v, w] = ∑ a : Fin d, u a * M ![stdBasis a, v, w] := by
    simpa only [update_vec3_zero] using continuousMultilinearMap_update_eq_sum M ![u, v, w] 0 u
  have h1 : ∀ a : Fin d, M ![stdBasis a, v, w] =
      ∑ b : Fin d, v b * M ![stdBasis a, stdBasis b, w] := fun a ↦ by
    simpa only [update_vec3_one] using
      continuousMultilinearMap_update_eq_sum M ![stdBasis a, v, w] 1 v
  have h2 : ∀ a b : Fin d, M ![stdBasis a, stdBasis b, w] =
      ∑ c : Fin d, w c * M ![stdBasis a, stdBasis b, stdBasis c] := fun a b ↦ by
    simpa only [update_vec3_two] using
      continuousMultilinearMap_update_eq_sum M ![stdBasis a, stdBasis b, w] 2 w
  change thirdForm (thirdDerivTensor F x) u v w = M ![u, v, w]
  rw [h0]
  simp_rw [h1, h2, thirdForm_def, thirdDerivTensor_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ by ring

/-- The second centered moment matrix
$M_2 = \mathbb{E}_\mu[(\mathbf{x} - \mathbf{x}^*)(\mathbf{x} - \mathbf{x}^*)^T] \in
\mathbb{R}^{d \times d}$. -/
noncomputable def moment2Matrix {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b ↦ ∫ x, (x a - xStar μ a) * (x b - xStar μ b) ∂μ

/-- Defining formula for `moment2Matrix`. -/
lemma moment2Matrix_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    moment2Matrix μ = fun a b ↦ ∫ x, (x a - xStar μ a) * (x b - xStar μ b) ∂μ := by rfl

/-- Entry evaluation of `moment2Matrix`. -/
@[simp, grind =]
theorem moment2Matrix_apply {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (a b : Fin d) :
    moment2Matrix μ a b = ∫ x, (x a - xStar μ a) * (x b - xStar μ b) ∂μ := by rfl

/-- Symmetry of the second centered moment matrix $M_2$: $(M_2)^{ab} = (M_2)^{ba}$. -/
theorem moment2Matrix_symm {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (a b : Fin d) :
    moment2Matrix μ a b = moment2Matrix μ b a := by
  simp only [moment2Matrix_apply, mul_comm]

/-- When all second centered coordinate products are integrable under $\mu$, the quadratic form
$\mathbf{v}^T M_2 \mathbf{v}$ equals $\int (\sum_a v^a (x^a - (x^*)^a))^2\,\mathrm{d}\mu$ and is
nonnegative. -/
theorem quadForm_moment2Matrix_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ2 : ∀ a b : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x a - xStar μ a) * (x b - xStar μ b)) μ)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ quadForm (moment2Matrix μ) v := by
  have hterm : ∀ a b : Fin d,
      v a * moment2Matrix μ a b * v b =
        ∫ x, v a * ((x a - xStar μ a) * (x b - xStar μ b)) * v b ∂μ := fun a b ↦ by
    rw [moment2Matrix_apply, ← integral_const_mul, ← integral_mul_const]
  have hint_ab : ∀ a b : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        v a * ((x a - xStar μ a) * (x b - xStar μ b)) * v b) μ :=
    fun a b ↦ ((hμ2 a b).const_mul (v a)).mul_const (v b)
  have hint_a : ∀ a : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∑ b : Fin d, v a * ((x a - xStar μ a) * (x b - xStar μ b)) * v b) μ :=
    fun a ↦ integrable_finsetSum Finset.univ fun b _ ↦ hint_ab a b
  rw [quadForm_def]
  simp_rw [hterm]
  have hsum : (∑ a : Fin d, ∑ b : Fin d,
      ∫ x, v a * ((x a - xStar μ a) * (x b - xStar μ b)) * v b ∂μ) =
      ∫ x, (∑ a : Fin d, v a * (x a - xStar μ a)) ^ 2 ∂μ := by
    simp_rw [← integral_finsetSum Finset.univ (fun b _ ↦ hint_ab _ b)]
    rw [← integral_finsetSum Finset.univ (fun a _ ↦ hint_a a)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsum]
  exact integral_nonneg fun x ↦ sq_nonneg _

/-- The third centered moment tensor
$M_3 = \mathbb{E}_\mu[(\mathbf{x} - \mathbf{x}^*)^{\otimes 3}] \in
\mathbb{R}^{d \times d \times d}$. -/
noncomputable def moment3Tensor {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Fin d → Fin d → Fin d → ℝ :=
  fun a b c ↦ ∫ x, (x a - xStar μ a) * (x b - xStar μ b) * (x c - xStar μ c) ∂μ

/-- Entry evaluation of `moment3Tensor`. -/
@[simp, grind =]
theorem moment3Tensor_apply {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (a b c : Fin d) :
    moment3Tensor μ a b c =
      ∫ x, (x a - xStar μ a) * (x b - xStar μ b) * (x c - xStar μ c) ∂μ :=
  by rfl

/-- Point symmetry of a measure $\mu$ on $\mathbb{R}^d$ with respect to $\mathbf{x}_0$:
reflection $\mathbf{x} \mapsto 2 \mathbf{x}_0 - \mathbf{x}$ preserves $\mu$. -/
def IsSymmetricAbout {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) : Prop :=
  Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • x₀ - x) μ = μ

/-- Equivalence characterization of `IsSymmetricAbout`. -/
@[simp, grind =]
theorem isSymmetricAbout_iff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    IsSymmetricAbout μ x₀ ↔
      Measure.map (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 : ℝ) • x₀ - x) μ = μ :=
  by rfl

/-- When $\mu$ is symmetric with respect to its mean $\mathbf{x}^*$, all entries of the third
centered moment tensor $M_3$ vanish. -/
theorem moment3Tensor_eq_zero_of_symmetric {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hsym : IsSymmetricAbout μ (xStar μ)) (a b c : Fin d) :
    moment3Tensor μ a b c = 0 := by
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ (2 : ℝ) • xStar μ - x
  let f : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (x a - xStar μ a) * (x b - xStar μ b) * (x c - xStar μ c)
  have hT_cont : Continuous T := continuous_const.sub continuous_id
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hT_neg : ∀ x : EuclideanSpace ℝ (Fin d), f (T x) = -f x := fun x ↦ by
    have hcoord : ∀ i : Fin d, (T x) i = 2 * xStar μ i - x i := fun _ ↦ rfl
    dsimp [f]
    simp_rw [hcoord]
    ring
  have hmap : Measure.map T μ = μ := hsym
  have hint_eq : ∫ x, f x ∂μ = -∫ x, f x ∂μ := by
    calc ∫ x, f x ∂μ
        = ∫ x, f x ∂(Measure.map T μ) := by rw [hmap]
      _ = ∫ x, f (T x) ∂μ := integral_map hT_cont.aemeasurable hf_cont.aestronglyMeasurable
      _ = ∫ x, -f x ∂μ := by simp_rw [hT_neg]
      _ = -∫ x, f x ∂μ := integral_neg f
  rw [moment3Tensor_apply]
  change ∫ x, f x ∂μ = 0
  linarith

/-- The fourth centered moment tensor
$M_4 = \mathbb{E}_\mu[(\mathbf{x} - \mathbf{x}^*)^{\otimes 4}] \in
\mathbb{R}^{d \times d \times d \times d}$. -/
noncomputable def moment4Tensor {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Fin d → Fin d → Fin d → Fin d → ℝ :=
  fun a b c e ↦
    ∫ x, (x a - xStar μ a) * (x b - xStar μ b) * (x c - xStar μ c) * (x e - xStar μ e) ∂μ

/-- Defining formula for `moment4Tensor`. -/
lemma moment4Tensor_def {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    moment4Tensor μ = fun a b c e ↦
      ∫ x, (x a - xStar μ a) * (x b - xStar μ b) *
        (x c - xStar μ c) * (x e - xStar μ e) ∂μ :=
  by rfl

/-- Entry evaluation of `moment4Tensor`. -/
@[simp, grind =]
theorem moment4Tensor_apply {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (a b c e : Fin d) :
    moment4Tensor μ a b c e =
      ∫ x, (x a - xStar μ a) * (x b - xStar μ b) *
        (x c - xStar μ c) * (x e - xStar μ e) ∂μ :=
  by rfl

/-- First asymptotic scalar
$\sigma_1 = \partial_a F(\mathbf{x}^*)\,\partial_b F(\mathbf{x}^*)\,(M_2)^{ab} =
\nabla F(\mathbf{x}^*)^T M_2 \nabla F(\mathbf{x}^*)$. -/
noncomputable def sigma1 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d,
    gradVec F (xStar μ) a * gradVec F (xStar μ) b * moment2Matrix μ a b

/-- Defining formula for `sigma1`. -/
lemma sigma1_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma1 F μ = ∑ a : Fin d, ∑ b : Fin d,
      gradVec F (xStar μ) a * gradVec F (xStar μ) b * moment2Matrix μ a b := by rfl

/-- `sigma1 F μ` equals the quadratic form $\nabla F(\mathbf{x}^*)^T M_2 \nabla F(\mathbf{x}^*)$. -/
theorem sigma1_eq_quadForm {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma1 F μ = quadForm (moment2Matrix μ) (gradVec F (xStar μ)) := by
  simp only [sigma1_def, quadForm_def]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- When the second centered coordinate products are integrable under $\mu$, $\sigma_1 \ge 0$. -/
theorem sigma1_nonneg {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (hμ2 : ∀ a b : Fin d,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x a - xStar μ a) * (x b - xStar μ b)) μ) :
    0 ≤ sigma1 F μ := by
  rw [sigma1_eq_quadForm]
  exact quadForm_moment2Matrix_nonneg μ hμ2 (gradVec F (xStar μ))

/-- Second asymptotic scalar
$\sigma_2 = \partial^2_{ab} F(\mathbf{x}^*)\,(M_2)^{ab} =
\mathrm{Tr}(M_2 \nabla^2 F(\mathbf{x}^*))$. -/
noncomputable def sigma2 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, hessianMatrix F (xStar μ) a b * moment2Matrix μ a b

/-- Defining formula for `sigma2`. -/
lemma sigma2_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma2 F μ = ∑ a : Fin d, ∑ b : Fin d, hessianMatrix F (xStar μ) a b * moment2Matrix μ a b :=
  by rfl

/-- `sigma2 F μ` equals $\mathrm{Tr}(M_2 \nabla^2 F(\mathbf{x}^*))$. -/
theorem sigma2_eq_trace {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma2 F μ = Matrix.trace (moment2Matrix μ * hessianMatrix F (xStar μ)) := by
  simp only [sigma2_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [moment2Matrix_symm μ b a, mul_comm]

/-- Third asymptotic scalar
$\sigma_3 = \partial_a F(\mathbf{x}^*)\,\partial^2_{bc} F(\mathbf{x}^*)\,(M_3)^{abc}$. -/
noncomputable def sigma3 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    gradVec F (xStar μ) a * hessianMatrix F (xStar μ) b c * moment3Tensor μ a b c

/-- Defining formula for `sigma3`. -/
lemma sigma3_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma3 F μ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      gradVec F (xStar μ) a * hessianMatrix F (xStar μ) b c * moment3Tensor μ a b c := by rfl

/-- When $\mu$ is symmetric with respect to $\mathbf{x}^*$, $\sigma_3 = 0$. -/
theorem sigma3_eq_zero_of_symmetric {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsym : IsSymmetricAbout μ (xStar μ)) :
    sigma3 F μ = 0 := by
  simp only [sigma3_def, moment3Tensor_eq_zero_of_symmetric hsym, mul_zero,
    Finset.sum_const_zero]

/-- Fourth asymptotic scalar
$\sigma_4 =
\partial_a F(\mathbf{x}^*)\,(M_2)^{ab}\,\partial^3_{bce} F(\mathbf{x}^*)\,(M_2)^{ce}$. -/
noncomputable def sigma4 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
    gradVec F (xStar μ) a * moment2Matrix μ a b *
      thirdDerivTensor F (xStar μ) b c e * moment2Matrix μ c e

/-- Defining formula for `sigma4`. -/
lemma sigma4_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma4 F μ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      gradVec F (xStar μ) a * moment2Matrix μ a b *
        thirdDerivTensor F (xStar μ) b c e * moment2Matrix μ c e := by rfl

/-- Third-order scaling asymptotic scalar
$\sigma'_3 = \partial_a F(\mathbf{x}^*)\,\partial_b F(\mathbf{x}^*)\,
\partial_c F(\mathbf{x}^*)\,(M_3)^{abc}$. -/
noncomputable def sigma3Prime {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
    gradVec F (xStar μ) a * gradVec F (xStar μ) b *
      gradVec F (xStar μ) c * moment3Tensor μ a b c

/-- Defining formula for `sigma3Prime`. -/
lemma sigma3Prime_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma3Prime F μ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      gradVec F (xStar μ) a * gradVec F (xStar μ) b *
        gradVec F (xStar μ) c * moment3Tensor μ a b c := by rfl

/-- When $\mu$ is symmetric with respect to $\mathbf{x}^*$, $\sigma'_3 = 0$. -/
theorem sigma3Prime_eq_zero_of_symmetric {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hsym : IsSymmetricAbout μ (xStar μ)) :
    sigma3Prime F μ = 0 := by
  simp only [sigma3Prime_def, moment3Tensor_eq_zero_of_symmetric hsym, mul_zero,
    Finset.sum_const_zero]

/-- The auxiliary matrix
$A(\mathbf{x}) = \nabla^2 F(\mathbf{x}) +
\frac{2 \nabla F(\mathbf{x}) \nabla F(\mathbf{x})^T}{F(\mathbf{x})}$
governing the second-order expansion of the scaling debiasing quantity. -/
noncomputable def scalingMatrixA {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b ↦ hessianMatrix F x a b + 2 * gradVec F x a * gradVec F x b / F x

/-- Defining formula for `scalingMatrixA`. -/
lemma scalingMatrixA_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scalingMatrixA F x =
      fun a b ↦ hessianMatrix F x a b + 2 * gradVec F x a * gradVec F x b / F x := by rfl

/-- Entry evaluation of `scalingMatrixA`. -/
@[simp, grind =]
theorem scalingMatrixA_apply {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    scalingMatrixA F x a b =
      hessianMatrix F x a b + 2 * gradVec F x a * gradVec F x b / F x := by rfl

/-- The cross-coupled quadratic-Hessian scalar
$\sigma_{12} =
\nabla F(\mathbf{x}^*)^T M_2 \nabla^2 F(\mathbf{x}^*) M_2 \nabla F(\mathbf{x}^*)$. -/
noncomputable def sigma12 {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
    gradVec F (xStar μ) a * moment2Matrix μ a b *
      hessianMatrix F (xStar μ) b c * moment2Matrix μ c e * gradVec F (xStar μ) e

/-- Defining formula for `sigma12`. -/
lemma sigma12_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    sigma12 F μ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ e : Fin d,
      gradVec F (xStar μ) a * moment2Matrix μ a b *
        hessianMatrix F (xStar μ) b c * moment2Matrix μ c e * gradVec F (xStar μ) e := by rfl

/-- In dimension $d = 1$, the matrix contraction
$\sigma_{12} = \nabla F(\mathbf{x}^*)^T M_2 H(\mathbf{x}^*) M_2 \nabla F(\mathbf{x}^*)$
coincides with the scalar product $\sigma_1 \sigma_2$. -/
theorem sigma12_eq_mul_of_dim_one (F : EuclideanSpace ℝ (Fin 1) → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin 1))) :
    sigma12 F μ = sigma1 F μ * sigma2 F μ := by
  simp only [sigma12_def, sigma1_def, sigma2_def, Fin.sum_univ_one]
  ring

/-- Finite-moment hypothesis up to order $8$: the distribution $\mu$ on $\mathbb{R}^d$ integrates
$\|\mathbf{x}\|^k$ for every $0 \le k \le 8$. -/
def HasFiniteMomentsUpTo8 {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ k : ℕ, k ≤ 8 → Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k) μ

/-- Defining formula for `HasFiniteMomentsUpTo8`. -/
lemma hasFiniteMomentsUpTo8_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMomentsUpTo8 μ =
      (∀ k : ℕ, k ≤ 8 → Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k) μ) := by rfl

/-- Equivalence characterization of `HasFiniteMomentsUpTo8`. -/
@[simp, grind =]
theorem hasFiniteMomentsUpTo8_iff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMomentsUpTo8 μ ↔
      ∀ k : ℕ, k ≤ 8 → Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k) μ := by rfl

/-- Fourth-order smoothness and uniform derivative bound hypothesis (`Assumption 2`):
$F : \mathbb{R}^d \to \mathbb{R}$ is $C^4$-smooth and has uniformly bounded fourth-order Fréchet
derivative. -/
def HasBoundedFourthDeriv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 4 F ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F x‖ ≤ M

/-- Equivalence characterization of `HasBoundedFourthDeriv`. -/
@[simp, grind =]
theorem hasBoundedFourthDeriv_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasBoundedFourthDeriv F ↔
      ContDiff ℝ 4 F ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F x‖ ≤ M := by rfl

/-- Convexity and fourth-order smoothness hypothesis: $F : \mathbb{R}^d \to \mathbb{R}$ is convex
on $\mathbb{R}^d$, is $C^4$-smooth, and has uniformly bounded fourth-order Fréchet derivative. -/
def IsConvexWithBoundedFourthDeriv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ F ∧ ContDiff ℝ 4 F ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F x‖ ≤ M

/-- Defining formula for `IsConvexWithBoundedFourthDeriv`. -/
lemma isConvexWithBoundedFourthDeriv_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConvexWithBoundedFourthDeriv F =
      (ConvexOn ℝ Set.univ F ∧ ContDiff ℝ 4 F ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F x‖ ≤ M) := by rfl

/-- Equivalence characterization of `IsConvexWithBoundedFourthDeriv`. -/
@[simp, grind =]
theorem isConvexWithBoundedFourthDeriv_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsConvexWithBoundedFourthDeriv F ↔
      ConvexOn ℝ Set.univ F ∧ ContDiff ℝ 4 F ∧
        ∃ M : ℝ, 0 ≤ M ∧ ∀ x : EuclideanSpace ℝ (Fin d), ‖iteratedFDeriv ℝ 4 F x‖ ≤ M := by rfl

/-- `IsConvexWithBoundedFourthDeriv` implies `HasBoundedFourthDeriv`. -/
theorem IsConvexWithBoundedFourthDeriv.hasBoundedFourthDeriv {d : ℕ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hF : IsConvexWithBoundedFourthDeriv F) :
    HasBoundedFourthDeriv F :=
  hF.2

/-- Finite-moment hypothesis of all orders: the distribution $\mu$ on $\mathbb{R}^d$ integrates
$\|\mathbf{x}\|^k$ for every natural number $k$. -/
def HasFiniteMomentsAllOrders {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k) μ

/-- Defining formula for `HasFiniteMomentsAllOrders`. -/
lemma hasFiniteMomentsAllOrders_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMomentsAllOrders μ =
      (∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k) μ) := by rfl

/-- Equivalence characterization of `HasFiniteMomentsAllOrders`. -/
@[simp, grind =]
theorem hasFiniteMomentsAllOrders_iff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    HasFiniteMomentsAllOrders μ ↔
      ∀ k : ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k) μ := by rfl

/-- `HasFiniteMomentsAllOrders` implies `HasFiniteMomentsUpTo8`. -/
theorem HasFiniteMomentsAllOrders.hasFiniteMomentsUpTo8 {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasFiniteMomentsAllOrders μ) :
    HasFiniteMomentsUpTo8 μ :=
  fun k _ ↦ hμ k

/-- Uniform positive lower-bound hypothesis: there exists a constant $B > 0$ such that
$F(\mathbf{x}) \ge B$ for every $\mathbf{x} \in \mathbb{R}^d$. -/
def HasPositiveLowerBound {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ x : EuclideanSpace ℝ (Fin d), B ≤ F x

/-- Defining formula for `HasPositiveLowerBound`. -/
lemma hasPositiveLowerBound_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPositiveLowerBound F =
      (∃ B : ℝ, 0 < B ∧ ∀ x : EuclideanSpace ℝ (Fin d), B ≤ F x) := by rfl

/-- Equivalence characterization of `HasPositiveLowerBound`. -/
@[simp, grind =]
theorem hasPositiveLowerBound_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPositiveLowerBound F ↔
      ∃ B : ℝ, 0 < B ∧ ∀ x : EuclideanSpace ℝ (Fin d), B ≤ F x := by rfl

/-! ### Section 2: Evaluation Metrics and Analytical Benchmark Identities -/

/-- Relative root mean squared error $\mathrm{RMSE}_r$ across $R$ experimental trials comparing a
debiased estimator against the naive estimator relative to the true value
$F^* = F(\mathbf{x}^*)$. -/
noncomputable def relativeRMSE {R : ℕ} (F_debias F_naive : Fin R → ℝ) (F_star : ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin R, (F_debias i - F_star) ^ 2) /
    Real.sqrt (∑ i : Fin R, (F_naive i - F_star) ^ 2)

/-- Defining formula for `relativeRMSE`. -/
lemma relativeRMSE_def {R : ℕ} (F_debias F_naive : Fin R → ℝ) (F_star : ℝ) :
    relativeRMSE F_debias F_naive F_star =
      Real.sqrt (∑ i : Fin R, (F_debias i - F_star) ^ 2) /
        Real.sqrt (∑ i : Fin R, (F_naive i - F_star) ^ 2) := by rfl

/-- `relativeRMSE` is always nonnegative. -/
theorem relativeRMSE_nonneg {R : ℕ} (F_debias F_naive : Fin R → ℝ) (F_star : ℝ) :
    0 ≤ relativeRMSE F_debias F_naive F_star := by
  rw [relativeRMSE_def]
  positivity

/-- Relative bias $\mathrm{Bias}_r$ across $R$ experimental trials comparing a debiased estimator
against the naive estimator relative to the true value $F^* = F(\mathbf{x}^*)$. -/
noncomputable def relativeBias {R : ℕ} (F_debias F_naive : Fin R → ℝ) (F_star : ℝ) : ℝ :=
  (∑ i : Fin R, (F_debias i - F_star)) / ∑ i : Fin R, (F_naive i - F_star)

/-- Defining formula for `relativeBias`. -/
lemma relativeBias_def {R : ℕ} (F_debias F_naive : Fin R → ℝ) (F_star : ℝ) :
    relativeBias F_debias F_naive F_star =
      (∑ i : Fin R, (F_debias i - F_star)) / ∑ i : Fin R, (F_naive i - F_star) := by rfl

/-- Concavity of the optimal value of a linearly parameterized minimization problem: for any
nonempty index type $X$, maps $f : X \to \mathbb{R}^d$ and $g : X \to \mathbb{R}$, when the family
$x \mapsto \langle \alpha, f(x) \rangle + g(x)$ is bounded below for all $\alpha \in \mathbb{R}^d$,
the optimal-value function $F(\alpha) = \inf_{x \in X} (\langle \alpha, f(x) \rangle + g(x))$ is
concave on $\mathbb{R}^d$. -/
theorem concaveOn_ciInf_affine {X : Type*} [Nonempty X] {d : ℕ}
    (f : X → EuclideanSpace ℝ (Fin d)) (g : X → ℝ)
    (hbdd : ∀ α : EuclideanSpace ℝ (Fin d), BddBelow (Set.range fun x : X ↦ ⟪α, f x⟫_ℝ + g x)) :
    ConcaveOn ℝ Set.univ (fun α : EuclideanSpace ℝ (Fin d) ↦ ⨅ x : X, (⟪α, f x⟫_ℝ + g x)) := by
  refine ⟨convex_univ, fun α _ β _ a b ha hb hab ↦ ?_⟩
  refine le_ciInf fun x ↦ ?_
  have hα : (⨅ y : X, (⟪α, f y⟫_ℝ + g y)) ≤ ⟪α, f x⟫_ℝ + g x := ciInf_le (hbdd α) x
  have hβ : (⨅ y : X, (⟪β, f y⟫_ℝ + g y)) ≤ ⟪β, f x⟫_ℝ + g x := ciInf_le (hbdd β) x
  calc a • (⨅ y : X, (⟪α, f y⟫_ℝ + g y)) + b • (⨅ y : X, (⟪β, f y⟫_ℝ + g y))
      ≤ a * (⟪α, f x⟫_ℝ + g x) + b * (⟪β, f x⟫_ℝ + g x) := by
        simp only [smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hα ha) (mul_le_mul_of_nonneg_left hβ hb)
    _ = ⟪a • α + b • β, f x⟫_ℝ + (a + b) * g x := by
        rw [inner_add_left, inner_smul_left, inner_smul_left]
        simp only [conj_trivial]
        ring
    _ = ⟪a • α + b • β, f x⟫_ℝ + g x := by rw [hab, one_mul]

/-- Convexity of a pointwise supremum of affine functions
$F(\mathbf{b}) = \sup_{u \in U} (\langle u, \mathbf{b} \rangle + h(u))$ when bounded above at each
$\mathbf{b} \in \mathbb{R}^d$, capturing the dual optimal-value convexity of linearly constrained
programs. -/
theorem convexOn_ciSup_affine {U : Type*} [Nonempty U] {d : ℕ}
    (φ : U → EuclideanSpace ℝ (Fin d)) (h : U → ℝ)
    (hbdd : ∀ b : EuclideanSpace ℝ (Fin d), BddAbove (Set.range fun u : U ↦ ⟪φ u, b⟫_ℝ + h u)) :
    ConvexOn ℝ Set.univ (fun b : EuclideanSpace ℝ (Fin d) ↦ ⨆ u : U, (⟪φ u, b⟫_ℝ + h u)) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ a₁ a₂ ha₁ ha₂ hab ↦ ?_⟩
  refine ciSup_le fun u ↦ ?_
  have hb₁ : ⟪φ u, b₁⟫_ℝ + h u ≤ ⨆ v : U, (⟪φ u, b₁⟫_ℝ + h u |> fun _ ↦ ⟪φ v, b₁⟫_ℝ + h v) :=
    le_ciSup (hbdd b₁) u
  have hb₂ : ⟪φ u, b₂⟫_ℝ + h u ≤ ⨆ v : U, (⟪φ v, b₂⟫_ℝ + h v) := le_ciSup (hbdd b₂) u
  calc ⟪φ u, a₁ • b₁ + a₂ • b₂⟫_ℝ + h u
      = ⟪φ u, a₁ • b₁ + a₂ • b₂⟫_ℝ + (a₁ + a₂) * h u := by rw [hab, one_mul]
    _ = a₁ * (⟪φ u, b₁⟫_ℝ + h u) + a₂ * (⟪φ u, b₂⟫_ℝ + h u) := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        ring
    _ ≤ a₁ • (⨆ v : U, (⟪φ v, b₁⟫_ℝ + h v)) + a₂ • (⨆ v : U, (⟪φ v, b₂⟫_ℝ + h v)) := by
        simp only [smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hb₁ ha₁) (mul_le_mul_of_nonneg_left hb₂ ha₂)

/-- Multinomial single-draw covariance matrix $C = \mathrm{diag}(p) - p p^T$ for a discrete
probability distribution $p \in \mathbb{R}^d$. -/
def discreteEntropyCovMatrix {d : ℕ} (p : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b ↦ (if a = b then p a else 0) - p a * p b

/-- Defining formula for `discreteEntropyCovMatrix`. -/
lemma discreteEntropyCovMatrix_def {d : ℕ} (p : Fin d → ℝ) :
    discreteEntropyCovMatrix p = fun a b ↦ (if a = b then p a else 0) - p a * p b := by rfl

/-- Entry evaluation of `discreteEntropyCovMatrix`. -/
@[simp, grind =]
theorem discreteEntropyCovMatrix_apply {d : ℕ} (p : Fin d → ℝ) (a b : Fin d) :
    discreteEntropyCovMatrix p a b = (if a = b then p a else 0) - p a * p b := by rfl

/-- Diagonal Hessian matrix $H = \mathrm{diag}(-1 / p_1, \dots, -1 / p_d)$ of the discrete Shannon
entropy functional $H(p) = -\sum_{i=1}^d p_i \ln p_i$. -/
noncomputable def discreteEntropyHessianMatrix {d : ℕ} (p : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  fun a b ↦ if a = b then -(p a)⁻¹ else 0

/-- Defining formula for `discreteEntropyHessianMatrix`. -/
lemma discreteEntropyHessianMatrix_def {d : ℕ} (p : Fin d → ℝ) :
    discreteEntropyHessianMatrix p = fun a b ↦ if a = b then -(p a)⁻¹ else 0 := by rfl

/-- Entry evaluation of `discreteEntropyHessianMatrix`. -/
@[simp, grind =]
theorem discreteEntropyHessianMatrix_apply {d : ℕ} (p : Fin d → ℝ) (a b : Fin d) :
    discreteEntropyHessianMatrix p a b = if a = b then -(p a)⁻¹ else 0 := by rfl

/-- Miller–Madow covariance-Hessian trace identity for discrete entropy:
for any probability vector $p : \mathrm{Fin}\,d \to \mathbb{R}$ with nonvanishing coordinates and
$\sum_{i=1}^d p_i = 1$, the covariance matrix $C = \mathrm{diag}(p) - p p^T$ and entropy Hessian
$H = \mathrm{diag}(-1 / p)$ satisfy $\mathrm{Tr}(C H) = -(d - 1)$. -/
theorem discreteEntropyCovTrace {d : ℕ} (p : Fin d → ℝ) (hp_ne : ∀ a : Fin d, p a ≠ 0)
    (hp_sum : ∑ a : Fin d, p a = 1) :
    Matrix.trace (discreteEntropyCovMatrix p * discreteEntropyHessianMatrix p) =
      -((d : ℝ) - 1) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, discreteEntropyCovMatrix_apply,
    discreteEntropyHessianMatrix_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  have hterm : ∀ a : Fin d, (p a - p a * p a) * -(p a)⁻¹ = -1 + p a := fun a ↦ by
    have ha := hp_ne a
    field_simp [ha]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hp_sum]
  ring

end Papers.arxiv_2208_07996
