module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mach, Lothar Reichel, and Marc Van
   Barel, "Adaptive cross approximation for Tikhonov regularization in general form",
   arXiv:2204.05740 (v1), https://arxiv.org/abs/2204.05740 (2022-04-12). Original paper copyright
   (c) 2022 Thomas Mach, Lothar Reichel, and Marc Van Barel, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.GeneralTikhonov
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# First-Kind Fredholm Integral Operators and General-Form Tikhonov Regularization

Formalization of Section 1 of Thomas Mach, Lothar Reichel, and Marc Van Barel, *Adaptive cross
approximation for Tikhonov regularization in general form*, `arXiv:2204.05740v1`: continuous
first-kind Fredholm integral operators, weak Galerkin electrostatic stiffness matrices for the
Coulomb potential kernel, and general-form Euclidean Tikhonov regularization with its normal
equations, quadratic excess identity, and trivial-kernel unique-solvability characterization.

## Main declarations

- **Fredholm integral operator and electrostatic Galerkin stiffness matrix**:
  `Papers.arxiv_2204_05740.fredholmFirstKind`,
  `Papers.arxiv_2204_05740.fredholmFirstKind_add`,
  `Papers.arxiv_2204_05740.fredholmFirstKind_smul`,
  `Papers.arxiv_2204_05740.kernelGalerkinStiffness`,
  `Papers.arxiv_2204_05740.isSymm_kernelGalerkinStiffness`,
  `Papers.arxiv_2204_05740.coulombKernel`,
  `Papers.arxiv_2204_05740.coulombKernel_symm`,
  `Papers.arxiv_2204_05740.kernelGalerkinStiffness_coulomb_apply`,
  `Papers.arxiv_2204_05740.isSymm_kernelGalerkinStiffness_coulomb`.
- **General-form Euclidean Tikhonov minimization**:
  `Papers.arxiv_2204_05740.acaTikhonovNormal`,
  `Papers.arxiv_2204_05740.acaTikhonovNormal_isHermitian`,
  `Papers.arxiv_2204_05740.acaTikhonovNormal_eq_genTikhonovNormal`,
  `Papers.arxiv_2204_05740.acaTikhonovNormal_posSemidef`,
  `Papers.arxiv_2204_05740.acaTikhonovNormal_posDef_iff`,
  `Papers.arxiv_2204_05740.acaTikhonovNormal_posDef`,
  `Papers.arxiv_2204_05740.isUnit_acaTikhonovNormal`,
  `Papers.arxiv_2204_05740.acaTikhonovObj`,
  `Papers.arxiv_2204_05740.acaTikhonovObj_one_eq_tikhonovObjective`,
  `Papers.arxiv_2204_05740.acaTikhonovObj_eq_two_mul_genTikhonovObj`,
  `Papers.arxiv_2204_05740.acaTikhonovSol`,
  `Papers.arxiv_2204_05740.acaTikhonovSol_one_eq_tikhonovMatrix`,
  `Papers.arxiv_2204_05740.ofLp_acaTikhonovSol_eq_genTikhonovSol`,
  `Papers.arxiv_2204_05740.acaTikhonovNormal_toEuclideanLin_acaTikhonovSol`,
  `Papers.arxiv_2204_05740.isMinOn_acaTikhonovObj_iff_normal_eq`,
  `Papers.arxiv_2204_05740.acaTikhonovObj_sub_acaTikhonovSol`,
  `Papers.arxiv_2204_05740.isMinOn_acaTikhonovObj_iff_eq_sol`,
  `Papers.arxiv_2204_05740.isMinOn_acaTikhonovObj_acaTikhonovSol`,
  `Papers.arxiv_2204_05740.existsUnique_isMinOn_acaTikhonovObj`,
  `Papers.arxiv_2204_05740.existsUnique_isMinOn_acaTikhonovObj_iff`.

## Source correspondence

- `paper15.tex`, Section 1:
  - First-kind Fredholm integral operator (`\eqref{inteq}`, lines 127–136) and electrostatic
    Galerkin stiffness matrix (Example 1.1, `\eqref{potential}`, lines 251–266):
    `Papers.arxiv_2204_05740.fredholmFirstKind`,
    `Papers.arxiv_2204_05740.fredholmFirstKind_def`,
    `Papers.arxiv_2204_05740.fredholmFirstKind_zero`,
    `Papers.arxiv_2204_05740.fredholmFirstKind_add`,
    `Papers.arxiv_2204_05740.fredholmFirstKind_smul`,
    `Papers.arxiv_2204_05740.kernelGalerkinStiffness`,
    `Papers.arxiv_2204_05740.kernelGalerkinStiffness_def`,
    `Papers.arxiv_2204_05740.kernelGalerkinStiffness_apply`,
    `Papers.arxiv_2204_05740.isSymm_kernelGalerkinStiffness`,
    `Papers.arxiv_2204_05740.coulombKernel`,
    `Papers.arxiv_2204_05740.coulombKernel_def`,
    `Papers.arxiv_2204_05740.coulombKernel_self`,
    `Papers.arxiv_2204_05740.coulombKernel_symm`,
    `Papers.arxiv_2204_05740.kernelGalerkinStiffness_coulomb_apply`,
    `Papers.arxiv_2204_05740.isSymm_kernelGalerkinStiffness_coulomb`.
  - General-form Tikhonov regularization (`\eqref{tikhonov}`, `\eqref{nullcond}`, `\eqref{tiksol}`,
    lines 160–188):
    `Papers.arxiv_2204_05740.acaTikhonovNormal`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_def`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_zero_param`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_transpose`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_isHermitian`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_eq_genTikhonovNormal`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_posSemidef`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_posDef_iff`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_posDef`,
    `Papers.arxiv_2204_05740.isUnit_acaTikhonovNormal`,
    `Papers.arxiv_2204_05740.acaTikhonovObj`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_def`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_zero_param`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_at_zero`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_one_eq_tikhonovObjective`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_eq_two_mul_genTikhonovObj`,
    `Papers.arxiv_2204_05740.acaTikhonovSol`,
    `Papers.arxiv_2204_05740.acaTikhonovSol_def`,
    `Papers.arxiv_2204_05740.acaTikhonovSol_zero_rhs`,
    `Papers.arxiv_2204_05740.acaTikhonovSol_one_eq_tikhonovMatrix`,
    `Papers.arxiv_2204_05740.ofLp_acaTikhonovSol_eq_genTikhonovSol`,
    `Papers.arxiv_2204_05740.acaTikhonovNormal_toEuclideanLin_acaTikhonovSol`,
    `Papers.arxiv_2204_05740.isMinOn_acaTikhonovObj_iff_normal_eq`,
    `Papers.arxiv_2204_05740.acaTikhonovObj_sub_acaTikhonovSol`,
    `Papers.arxiv_2204_05740.isMinOn_acaTikhonovObj_iff_eq_sol`,
    `Papers.arxiv_2204_05740.isMinOn_acaTikhonovObj_acaTikhonovSol`,
    `Papers.arxiv_2204_05740.existsUnique_isMinOn_acaTikhonovObj`,
    `Papers.arxiv_2204_05740.existsUnique_isMinOn_acaTikhonovObj_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_05740

open Matrix
open PaperLib.Matrix (vecL2NormSq vecL2NormSq_def)
open scoped InnerProductSpace Matrix

/-! ### 1. Fredholm integral operator and electrostatic Galerkin stiffness matrix -/

section FredholmAndGalerkin

/-- **Fredholm integral operator of the first kind**: given a measure `ν` on `α`, a kernel
`κ : β → α → ℝ`, and an input function `x : α → ℝ`, evaluates `(𝒜 x)(s) = ∫ t, κ s t * x t ∂ν`. -/
noncomputable def fredholmFirstKind {α β : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) (κ : β → α → ℝ) (x : α → ℝ) (s : β) : ℝ :=
  ∫ t, κ s t * x t ∂ν

/-- Definitional expansion of `Papers.arxiv_2204_05740.fredholmFirstKind`. -/
theorem fredholmFirstKind_def {α β : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) (κ : β → α → ℝ) (x : α → ℝ) (s : β) :
    fredholmFirstKind ν κ x s = ∫ t, κ s t * x t ∂ν := by rfl

/-- Evaluating `Papers.arxiv_2204_05740.fredholmFirstKind` at the zero function yields `0`. -/
@[simp, grind =] theorem fredholmFirstKind_zero {α β : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) (κ : β → α → ℝ) (s : β) :
    fredholmFirstKind ν κ 0 s = 0 := by simp [fredholmFirstKind_def]

/-- Pointwise additivity of `Papers.arxiv_2204_05740.fredholmFirstKind` under Bochner
integrability of both kernel products. -/
theorem fredholmFirstKind_add {α β : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) (κ : β → α → ℝ) {x y : α → ℝ} {s : β}
    (hx : MeasureTheory.Integrable (fun t ↦ κ s t * x t) ν)
    (hy : MeasureTheory.Integrable (fun t ↦ κ s t * y t) ν) :
    fredholmFirstKind ν κ (x + y) s =
      fredholmFirstKind ν κ x s + fredholmFirstKind ν κ y s := by
  rw [fredholmFirstKind_def, fredholmFirstKind_def, fredholmFirstKind_def,
    ← MeasureTheory.integral_add hx hy]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- Pointwise real scalar homogeneity of `Papers.arxiv_2204_05740.fredholmFirstKind`. -/
theorem fredholmFirstKind_smul {α β : Type*} [MeasurableSpace α]
    (ν : MeasureTheory.Measure α) (κ : β → α → ℝ) (c : ℝ) (x : α → ℝ) (s : β) :
    fredholmFirstKind ν κ (c • x) s = c * fredholmFirstKind ν κ x s := by
  rw [fredholmFirstKind_def, fredholmFirstKind_def, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Weak kernel Galerkin stiffness matrix** on a measure space `(S, ν)` with kernel
`K : S → S → ℝ` and basis functions `v : n → S → ℝ`, with entries
`k_{ij} = ∫ x, ∫ y, K x y * v j x * v i y ∂ν ∂ν`. -/
noncomputable def kernelGalerkinStiffness {S n : Type*} [MeasurableSpace S]
    (ν : MeasureTheory.Measure S) (K : S → S → ℝ) (v : n → S → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ ∫ x, ∫ y, K x y * v j x * v i y ∂ν ∂ν

/-- Definitional expansion of `Papers.arxiv_2204_05740.kernelGalerkinStiffness`. -/
theorem kernelGalerkinStiffness_def {S n : Type*} [MeasurableSpace S]
    (ν : MeasureTheory.Measure S) (K : S → S → ℝ) (v : n → S → ℝ) :
    kernelGalerkinStiffness ν K v =
      Matrix.of fun i j ↦ ∫ x, ∫ y, K x y * v j x * v i y ∂ν ∂ν := by rfl

/-- Entrywise formula for `Papers.arxiv_2204_05740.kernelGalerkinStiffness`. -/
@[simp, grind =] theorem kernelGalerkinStiffness_apply {S n : Type*} [MeasurableSpace S]
    (ν : MeasureTheory.Measure S) (K : S → S → ℝ) (v : n → S → ℝ) (i j : n) :
    kernelGalerkinStiffness ν K v i j = ∫ x, ∫ y, K x y * v j x * v i y ∂ν ∂ν := by rfl

/-- **Symmetry of the weak kernel Galerkin stiffness matrix**: for an `SFinite` measure `ν`, any
pointwise symmetric kernel `K` whose basis-weighted product integrands are `(ν.prod ν)`-integrable
induces a symmetric matrix `kernelGalerkinStiffness ν K v`. -/
theorem isSymm_kernelGalerkinStiffness {S n : Type*} [MeasurableSpace S]
    (ν : MeasureTheory.Measure S) [MeasureTheory.SFinite ν]
    {K : S → S → ℝ} {v : n → S → ℝ} (hK : ∀ x y, K x y = K y x)
    (hint : ∀ i j,
      MeasureTheory.Integrable (Function.uncurry fun x y ↦ K x y * v j x * v i y) (ν.prod ν)) :
    (kernelGalerkinStiffness ν K v).IsSymm := by
  rw [IsSymm.ext_iff]
  intro i j
  rw [kernelGalerkinStiffness_apply, kernelGalerkinStiffness_apply,
    MeasureTheory.integral_integral_swap (hint j i)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [hK y x]
  ring

/-- **Electrostatic Coulomb potential kernel** `(4 * π * ε₀ * ‖x - y‖)⁻¹` on any seminormed
additive commutative group `E` (returning `0` on the diagonal `x = y` by real inversion). -/
noncomputable def coulombKernel {E : Type*} [SeminormedAddCommGroup E]
    (ε₀ : ℝ) (x y : E) : ℝ :=
  (4 * Real.pi * ε₀ * ‖x - y‖)⁻¹

/-- Definitional expansion of `Papers.arxiv_2204_05740.coulombKernel`. -/
theorem coulombKernel_def {E : Type*} [SeminormedAddCommGroup E] (ε₀ : ℝ) (x y : E) :
    coulombKernel ε₀ x y = (4 * Real.pi * ε₀ * ‖x - y‖)⁻¹ := by rfl

/-- On the diagonal `x = y`, `Papers.arxiv_2204_05740.coulombKernel` evaluates to `0`. -/
@[simp, grind =] theorem coulombKernel_self {E : Type*} [SeminormedAddCommGroup E]
    (ε₀ : ℝ) (x : E) : coulombKernel ε₀ x x = 0 := by simp [coulombKernel_def]

/-- **Pointwise symmetry of the Coulomb kernel**: `coulombKernel ε₀ x y = coulombKernel ε₀ y x`. -/
theorem coulombKernel_symm {E : Type*} [SeminormedAddCommGroup E] (ε₀ : ℝ) (x y : E) :
    coulombKernel ε₀ x y = coulombKernel ε₀ y x := by
  rw [coulombKernel_def, coulombKernel_def, norm_sub_rev]

/-- Explicit double-integral entry formula
`k_{ij} = ∫ x, ∫ y, (v j x * v i y) / (4 * π * ε₀ * ‖x - y‖) ∂ν ∂ν` for the Coulomb Galerkin
stiffness matrix. -/
theorem kernelGalerkinStiffness_coulomb_apply {E n : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    (ν : MeasureTheory.Measure E) (ε₀ : ℝ) (v : n → E → ℝ) (i j : n) :
    kernelGalerkinStiffness ν (coulombKernel ε₀) v i j =
      ∫ x, ∫ y, (v j x * v i y) / (4 * Real.pi * ε₀ * ‖x - y‖) ∂ν ∂ν := by
  rw [kernelGalerkinStiffness_apply]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  rw [coulombKernel_def, div_eq_inv_mul]
  ring

/-- **Symmetry of the electrostatic Coulomb Galerkin stiffness matrix**: for any `SFinite` surface
or volume measure `ν` on `E`, `kernelGalerkinStiffness ν (coulombKernel ε₀) v` is symmetric
whenever its off-diagonal singular double integrals are `(ν.prod ν)`-integrable. -/
theorem isSymm_kernelGalerkinStiffness_coulomb {E n : Type*}
    [SeminormedAddCommGroup E] [MeasurableSpace E]
    (ν : MeasureTheory.Measure E) [MeasureTheory.SFinite ν] (ε₀ : ℝ) {v : n → E → ℝ}
    (hint : ∀ i j, MeasureTheory.Integrable
      (Function.uncurry fun x y ↦ coulombKernel ε₀ x y * v j x * v i y) (ν.prod ν)) :
    (kernelGalerkinStiffness ν (coulombKernel ε₀) v).IsSymm :=
  isSymm_kernelGalerkinStiffness ν (coulombKernel_symm ε₀) hint

end FredholmAndGalerkin

/-! ### 2. General-form Euclidean Tikhonov minimization -/

section EuclideanNormHelpers

private lemma norm_sq_eq_vecL2NormSq {ι : Type*} [Fintype ι] (u : EuclideanSpace ℝ ι) :
    ‖u‖ ^ 2 = vecL2NormSq u.ofLp := by
  rw [EuclideanSpace.norm_sq_eq, vecL2NormSq_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

private lemma norm_toEuclideanLin_sub_sq_eq_vecL2NormSq {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) (g : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    ‖A.toEuclideanLin x - g‖ ^ 2 = vecL2NormSq (A *ᵥ x.ofLp - g.ofLp) :=
  norm_sq_eq_vecL2NormSq _

private lemma norm_toEuclideanLin_sq_eq_vecL2NormSq {p n : Type*} [Fintype p] [Fintype n]
    [DecidableEq n] (L : Matrix p n ℝ) (x : EuclideanSpace ℝ n) :
    ‖L.toEuclideanLin x‖ ^ 2 = vecL2NormSq (L *ᵥ x.ofLp) :=
  norm_sq_eq_vecL2NormSq _

end EuclideanNormHelpers

section GeneralTikhonovNormal

variable {m n p : Type*} [Fintype m] [Fintype p]

/-- **General-form Tikhonov normal matrix** `Aᵀ * A + μ • (Lᵀ * L) : Matrix n n ℝ`. -/
def acaTikhonovNormal (A : Matrix m n ℝ) (L : Matrix p n ℝ) (μ : ℝ) : Matrix n n ℝ :=
  Aᵀ * A + μ • (Lᵀ * L)

/-- Definitional expansion of `Papers.arxiv_2204_05740.acaTikhonovNormal`. -/
theorem acaTikhonovNormal_def (A : Matrix m n ℝ) (L : Matrix p n ℝ) (μ : ℝ) :
    acaTikhonovNormal A L μ = Aᵀ * A + μ • (Lᵀ * L) := by rfl

/-- At `μ = 0`, `Papers.arxiv_2204_05740.acaTikhonovNormal A L 0` reduces to `Aᵀ * A`. -/
@[simp, grind =] theorem acaTikhonovNormal_zero_param (A : Matrix m n ℝ) (L : Matrix p n ℝ) :
    acaTikhonovNormal A L 0 = Aᵀ * A := by simp [acaTikhonovNormal_def]

/-- `Papers.arxiv_2204_05740.acaTikhonovNormal A L μ` is symmetric under transposition. -/
@[simp, grind =] theorem acaTikhonovNormal_transpose (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (μ : ℝ) : (acaTikhonovNormal A L μ)ᵀ = acaTikhonovNormal A L μ := by
  rw [acaTikhonovNormal_def, transpose_add, transpose_smul, transpose_mul, transpose_transpose,
    transpose_mul, transpose_transpose]

/-- `Papers.arxiv_2204_05740.acaTikhonovNormal A L μ` is Hermitian over `ℝ`. -/
theorem acaTikhonovNormal_isHermitian (A : Matrix m n ℝ) (L : Matrix p n ℝ) (μ : ℝ) :
    (acaTikhonovNormal A L μ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  exact acaTikhonovNormal_transpose A L μ

/-- Algebraic bridge between `Papers.arxiv_2204_05740.acaTikhonovNormal` (`Aᵀ A + μ Lᵀ L`) and
`Matrix.genTikhonovNormal` (`μ Lᵀ L + Aᵀ A`). -/
theorem acaTikhonovNormal_eq_genTikhonovNormal (A : Matrix m n ℝ) (L : Matrix p n ℝ) (μ : ℝ) :
    acaTikhonovNormal A L μ = genTikhonovNormal L A μ := by
  rw [acaTikhonovNormal_def, genTikhonovNormal_def, add_comm]

/-- For `0 ≤ μ`, `Papers.arxiv_2204_05740.acaTikhonovNormal A L μ` is positive semidefinite. -/
theorem acaTikhonovNormal_posSemidef [Finite n] (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) : (acaTikhonovNormal A L μ).PosSemidef := by
  rw [acaTikhonovNormal_eq_genTikhonovNormal]
  exact genTikhonovNormal_posSemidef L A hμ

/-- For `0 < μ`, `Aᵀ * A + μ • (Lᵀ * L)` is positive definite if and only if
`HasJointTrivialKernel A L` (`ker A ∩ ker L = {0}`). -/
theorem acaTikhonovNormal_posDef_iff [Fintype n] (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    {μ : ℝ} (hμ : 0 < μ) :
    (acaTikhonovNormal A L μ).PosDef ↔ HasJointTrivialKernel A L := by
  rw [acaTikhonovNormal_eq_genTikhonovNormal, genTikhonovNormal_posDef_iff L A hμ,
    hasJointTrivialKernel_comm]

/-- Positive definiteness of `Papers.arxiv_2204_05740.acaTikhonovNormal A L μ` under
`HasJointTrivialKernel A L` and `0 < μ`. -/
theorem acaTikhonovNormal_posDef [Fintype n] {A : Matrix m n ℝ} {L : Matrix p n ℝ} {μ : ℝ}
    (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) : (acaTikhonovNormal A L μ).PosDef :=
  (acaTikhonovNormal_posDef_iff A L hμ).mpr hker

/-- Invertibility (`IsUnit`) of `Papers.arxiv_2204_05740.acaTikhonovNormal A L μ` under
`HasJointTrivialKernel A L` and `0 < μ`. -/
theorem isUnit_acaTikhonovNormal [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    {μ : ℝ} (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) :
    IsUnit (acaTikhonovNormal A L μ) :=
  (acaTikhonovNormal_posDef hker hμ).isUnit

end GeneralTikhonovNormal

section GeneralTikhonovObj

variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **General-form Euclidean Tikhonov objective**
`‖A x - g‖² + μ * ‖L x‖²` on `EuclideanSpace ℝ n`. -/
noncomputable def acaTikhonovObj (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) (x : EuclideanSpace ℝ n) : ℝ :=
  ‖A.toEuclideanLin x - g‖ ^ 2 + μ * ‖L.toEuclideanLin x‖ ^ 2

/-- Definitional expansion of `Papers.arxiv_2204_05740.acaTikhonovObj`. -/
theorem acaTikhonovObj_def (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) (x : EuclideanSpace ℝ n) :
    acaTikhonovObj A L g μ x = ‖A.toEuclideanLin x - g‖ ^ 2 + μ * ‖L.toEuclideanLin x‖ ^ 2 := by
  rfl

/-- At `μ = 0`, `Papers.arxiv_2204_05740.acaTikhonovObj` reduces to
`‖A.toEuclideanLin x - g‖ ^ 2`. -/
@[simp, grind =] theorem acaTikhonovObj_zero_param (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (x : EuclideanSpace ℝ n) :
    acaTikhonovObj A L g 0 x = ‖A.toEuclideanLin x - g‖ ^ 2 := by simp [acaTikhonovObj_def]

/-- Evaluating `Papers.arxiv_2204_05740.acaTikhonovObj` at `x = 0` yields `‖g‖ ^ 2`. -/
@[simp, grind =] theorem acaTikhonovObj_at_zero (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) :
    acaTikhonovObj A L g μ 0 = ‖g‖ ^ 2 := by simp [acaTikhonovObj_def]

/-- When the regularization matrix is the identity `1 : Matrix n n ℝ`,
`Papers.arxiv_2204_05740.acaTikhonovObj` coincides with the standard-form
`Matrix.tikhonovObjective`. -/
theorem acaTikhonovObj_one_eq_tikhonovObjective (A : Matrix m n ℝ) (g : EuclideanSpace ℝ m)
    (μ : ℝ) (x : EuclideanSpace ℝ n) :
    acaTikhonovObj A (1 : Matrix n n ℝ) g μ x = A.tikhonovObjective g μ x := by
  rw [acaTikhonovObj_def, tikhonovObjective_def, toEuclideanLin, toLpLin_one, LinearMap.id_apply]

/-- Exact scaling bridge between `Papers.arxiv_2204_05740.acaTikhonovObj` and
`Matrix.genTikhonovObj`:
`acaTikhonovObj A L g μ x = 2 * genTikhonovObj L A 0 g.ofLp μ x.ofLp`. -/
theorem acaTikhonovObj_eq_two_mul_genTikhonovObj (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) (x : EuclideanSpace ℝ n) :
    acaTikhonovObj A L g μ x = 2 * genTikhonovObj L A 0 g.ofLp μ x.ofLp := by
  rw [acaTikhonovObj_def, genTikhonovObj_def, norm_toEuclideanLin_sub_sq_eq_vecL2NormSq,
    norm_toEuclideanLin_sq_eq_vecL2NormSq, sub_zero]
  ring

end GeneralTikhonovObj

section GeneralTikhonovSol

variable {m n p : Type*} [Fintype m] [DecidableEq m] [Fintype p] [Fintype n] [DecidableEq n]

/-- **Closed-form general-form Tikhonov regularized solution**
`x_μ = ((Aᵀ * A + μ • (Lᵀ * L))⁻¹ * Aᵀ) g` in `EuclideanSpace ℝ n`. -/
noncomputable def acaTikhonovSol (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) : EuclideanSpace ℝ n :=
  ((acaTikhonovNormal A L μ)⁻¹ * Aᵀ).toEuclideanLin g

/-- Definitional expansion of `Papers.arxiv_2204_05740.acaTikhonovSol`. -/
theorem acaTikhonovSol_def (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) :
    acaTikhonovSol A L g μ = ((acaTikhonovNormal A L μ)⁻¹ * Aᵀ).toEuclideanLin g := by rfl

/-- At `g = 0`, `Papers.arxiv_2204_05740.acaTikhonovSol` evaluates to `0`. -/
@[simp, grind =] theorem acaTikhonovSol_zero_rhs (A : Matrix m n ℝ) (L : Matrix p n ℝ) (μ : ℝ) :
    acaTikhonovSol A L 0 μ = 0 := by simp [acaTikhonovSol_def]

/-- When `L = 1`, `Papers.arxiv_2204_05740.acaTikhonovSol` coincides with the standard-form
`(A.tikhonovMatrix μ).toEuclideanLin g`. -/
theorem acaTikhonovSol_one_eq_tikhonovMatrix (A : Matrix m n ℝ) (g : EuclideanSpace ℝ m) (μ : ℝ) :
    acaTikhonovSol A (1 : Matrix n n ℝ) g μ = (A.tikhonovMatrix μ).toEuclideanLin g := by
  have hmat : (acaTikhonovNormal A (1 : Matrix n n ℝ) μ)⁻¹ * Aᵀ = A.tikhonovMatrix μ := by
    rw [acaTikhonovNormal_def, tikhonovMatrix_def, conjTranspose_eq_transpose_of_trivial,
      transpose_one, Matrix.mul_one, RCLike.ofReal_real_eq_id, id_eq]
  rw [acaTikhonovSol_def, hmat]

/-- Coordinate bridge between `Papers.arxiv_2204_05740.acaTikhonovSol` and
`Matrix.genTikhonovSol`: `(acaTikhonovSol A L g μ).ofLp = genTikhonovSol L A 0 g.ofLp μ`. -/
theorem ofLp_acaTikhonovSol_eq_genTikhonovSol (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) (μ : ℝ) :
    (acaTikhonovSol A L g μ).ofLp = genTikhonovSol L A 0 g.ofLp μ := by
  rw [acaTikhonovSol_def, toLpLin_apply, WithLp.ofLp_toLp, ← mulVec_mulVec, genTikhonovSol_def,
    acaTikhonovNormal_eq_genTikhonovNormal, genTikhonovRHS_def, mulVec_zero, smul_zero, zero_add]

/-- **Normal equation for `Papers.arxiv_2204_05740.acaTikhonovSol`**: under
`HasJointTrivialKernel A L` and `0 < μ`, `(Aᵀ * A + μ • (Lᵀ * L)) x_μ = Aᵀ g` in
`EuclideanSpace ℝ n`. -/
theorem acaTikhonovNormal_toEuclideanLin_acaTikhonovSol {A : Matrix m n ℝ} {L : Matrix p n ℝ}
    {μ : ℝ} (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) (g : EuclideanSpace ℝ m) :
    (acaTikhonovNormal A L μ).toEuclideanLin (acaTikhonovSol A L g μ) = Aᵀ.toEuclideanLin g := by
  have hdet : IsUnit (acaTikhonovNormal A L μ).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_acaTikhonovNormal hker hμ)
  rw [acaTikhonovSol_def, toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- **Global optimality characterization (no kernel assumption)**: for `0 ≤ μ`, `xStar` globally
minimizes `acaTikhonovObj A L g μ` if and only if `xStar` satisfies the Euclidean normal equation
`(acaTikhonovNormal A L μ).toEuclideanLin xStar = Aᵀ.toEuclideanLin g`. -/
theorem isMinOn_acaTikhonovObj_iff_normal_eq (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 ≤ μ) (xStar : EuclideanSpace ℝ n) :
    IsMinOn (acaTikhonovObj A L g μ) Set.univ xStar ↔
      (acaTikhonovNormal A L μ).toEuclideanLin xStar = Aᵀ.toEuclideanLin g := by
  have hmin_iff : IsMinOn (acaTikhonovObj A L g μ) Set.univ xStar ↔
      IsMinOn (genTikhonovObj L A 0 g.ofLp μ) Set.univ xStar.ofLp := by
    rw [isMinOn_univ_iff, isMinOn_univ_iff]
    refine ⟨fun h v ↦ ?_, fun h x ↦ ?_⟩
    · have hv := h (WithLp.toLp 2 v)
      rw [acaTikhonovObj_eq_two_mul_genTikhonovObj,
        acaTikhonovObj_eq_two_mul_genTikhonovObj] at hv
      linarith
    · have hx := h x.ofLp
      rw [acaTikhonovObj_eq_two_mul_genTikhonovObj, acaTikhonovObj_eq_two_mul_genTikhonovObj]
      linarith
  rw [hmin_iff, isMinOn_genTikhonovObj_iff_normal_eq L A 0 g.ofLp hμ xStar.ofLp,
    ← acaTikhonovNormal_eq_genTikhonovNormal, genTikhonovRHS_def, mulVec_zero, smul_zero, zero_add,
    ← (WithLp.ofLp_injective 2).eq_iff]
  rfl

/-- **Exact quadratic excess identity** around `Papers.arxiv_2204_05740.acaTikhonovSol` under
`HasJointTrivialKernel A L` and `0 < μ`. -/
theorem acaTikhonovObj_sub_acaTikhonovSol {A : Matrix m n ℝ} {L : Matrix p n ℝ} {μ : ℝ}
    (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) (g : EuclideanSpace ℝ m)
    (x : EuclideanSpace ℝ n) :
    acaTikhonovObj A L g μ x - acaTikhonovObj A L g μ (acaTikhonovSol A L g μ) =
      ‖A.toEuclideanLin (x - acaTikhonovSol A L g μ)‖ ^ 2 +
        μ * ‖L.toEuclideanLin (x - acaTikhonovSol A L g μ)‖ ^ 2 := by
  have hu : IsUnit (genTikhonovNormal L A μ) := isUnit_genTikhonovNormal hker.symm hμ
  have hdiff := genTikhonovObj_sub_genTikhonovSol hu 0 g.ofLp x.ofLp
  rw [acaTikhonovObj_eq_two_mul_genTikhonovObj, acaTikhonovObj_eq_two_mul_genTikhonovObj,
    ofLp_acaTikhonovSol_eq_genTikhonovSol, ← mul_sub, hdiff,
    norm_toEuclideanLin_sq_eq_vecL2NormSq, norm_toEuclideanLin_sq_eq_vecL2NormSq,
    WithLp.ofLp_sub, ofLp_acaTikhonovSol_eq_genTikhonovSol]
  ring

/-- **Unique global minimizer characterization**: under `HasJointTrivialKernel A L` and `0 < μ`,
`xStar` globally minimizes `acaTikhonovObj A L g μ` if and only if
`xStar = acaTikhonovSol A L g μ`. -/
theorem isMinOn_acaTikhonovObj_iff_eq_sol {A : Matrix m n ℝ} {L : Matrix p n ℝ} {μ : ℝ}
    (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) (g : EuclideanSpace ℝ m)
    (xStar : EuclideanSpace ℝ n) :
    IsMinOn (acaTikhonovObj A L g μ) Set.univ xStar ↔ xStar = acaTikhonovSol A L g μ := by
  refine ⟨fun hmin ↦ ?_, fun h ↦ ?_⟩
  · have hle : acaTikhonovObj A L g μ xStar ≤ acaTikhonovObj A L g μ (acaTikhonovSol A L g μ) :=
      isMinOn_univ_iff.mp hmin (acaTikhonovSol A L g μ)
    have hex := acaTikhonovObj_sub_acaTikhonovSol hker hμ g xStar
    set d := xStar - acaTikhonovSol A L g μ
    have hAd_nn : 0 ≤ ‖A.toEuclideanLin d‖ ^ 2 := sq_nonneg _
    have hLd_nn : 0 ≤ ‖L.toEuclideanLin d‖ ^ 2 := sq_nonneg _
    have hμLd_nn : 0 ≤ μ * ‖L.toEuclideanLin d‖ ^ 2 := mul_nonneg hμ.le hLd_nn
    have hAd0 : ‖A.toEuclideanLin d‖ ^ 2 = 0 := by linarith
    have hμLd0 : μ * ‖L.toEuclideanLin d‖ ^ 2 = 0 := by linarith
    have hLd0 : ‖L.toEuclideanLin d‖ ^ 2 = 0 := (mul_eq_zero.mp hμLd0).resolve_left hμ.ne'
    have hA_mul : A *ᵥ d.ofLp = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hAd0))
    have hL_mul : L *ᵥ d.ofLp = 0 :=
      congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hLd0))
    exact sub_eq_zero.mp (WithLp.ofLp_injective 2 (hker d.ofLp hA_mul hL_mul))
  · rw [h, isMinOn_univ_iff]
    intro x
    have hex := acaTikhonovObj_sub_acaTikhonovSol hker hμ g x
    have hnn : 0 ≤ ‖A.toEuclideanLin (x - acaTikhonovSol A L g μ)‖ ^ 2 +
        μ * ‖L.toEuclideanLin (x - acaTikhonovSol A L g μ)‖ ^ 2 := by positivity
    linarith

/-- Under `HasJointTrivialKernel A L` and `0 < μ`,
`Papers.arxiv_2204_05740.acaTikhonovSol A L g μ` is a global minimizer of
`Papers.arxiv_2204_05740.acaTikhonovObj A L g μ`. -/
theorem isMinOn_acaTikhonovObj_acaTikhonovSol {A : Matrix m n ℝ} {L : Matrix p n ℝ} {μ : ℝ}
    (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) (g : EuclideanSpace ℝ m) :
    IsMinOn (acaTikhonovObj A L g μ) Set.univ (acaTikhonovSol A L g μ) :=
  (isMinOn_acaTikhonovObj_iff_eq_sol hker hμ g _).mpr rfl

end GeneralTikhonovSol

section GeneralTikhonovUniqueIff

variable {m n p : Type*} [Fintype m] [Fintype p] [Fintype n] [DecidableEq n]

/-- Existence and uniqueness of the global minimizer of
`Papers.arxiv_2204_05740.acaTikhonovObj A L g μ` under `HasJointTrivialKernel A L` and
`0 < μ`. -/
theorem existsUnique_isMinOn_acaTikhonovObj {A : Matrix m n ℝ} {L : Matrix p n ℝ} {μ : ℝ}
    (hker : HasJointTrivialKernel A L) (hμ : 0 < μ) (g : EuclideanSpace ℝ m) :
    ∃! x : EuclideanSpace ℝ n, IsMinOn (acaTikhonovObj A L g μ) Set.univ x := by
  classical
  exact ⟨acaTikhonovSol A L g μ, isMinOn_acaTikhonovObj_acaTikhonovSol hker hμ g,
    fun _ hx ↦ (isMinOn_acaTikhonovObj_iff_eq_sol hker hμ g _).mp hx⟩

/-- **Necessary and sufficient trivial-kernel condition for unique Tikhonov solvability**: for
every `0 < μ` and every right-hand side `g : EuclideanSpace ℝ m`, `acaTikhonovObj A L g μ` admits a
unique global minimizer on `EuclideanSpace ℝ n` if and only if `HasJointTrivialKernel A L`
(`ker A ∩ ker L = {0}`). -/
theorem existsUnique_isMinOn_acaTikhonovObj_iff (A : Matrix m n ℝ) (L : Matrix p n ℝ)
    (g : EuclideanSpace ℝ m) {μ : ℝ} (hμ : 0 < μ) :
    (∃! x : EuclideanSpace ℝ n, IsMinOn (acaTikhonovObj A L g μ) Set.univ x) ↔
      HasJointTrivialKernel A L := by
  refine ⟨?_, fun hker ↦ existsUnique_isMinOn_acaTikhonovObj hker hμ g⟩
  rintro ⟨xStar, hmin, huniq⟩ v hAv hLv
  let d : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hAd : A.toEuclideanLin d = 0 := WithLp.ofLp_injective 2 hAv
  have hLd : L.toEuclideanLin d = 0 := WithLp.ofLp_injective 2 hLv
  have hobj_eq : acaTikhonovObj A L g μ (xStar + d) = acaTikhonovObj A L g μ xStar := by
    rw [acaTikhonovObj_def, acaTikhonovObj_def, map_add, hAd, add_zero, map_add, hLd, add_zero]
  have hmin_shift : IsMinOn (acaTikhonovObj A L g μ) Set.univ (xStar + d) := by
    rw [isMinOn_univ_iff] at hmin ⊢
    intro y
    rw [hobj_eq]
    exact hmin y
  have heq : xStar + d = xStar := huniq (xStar + d) hmin_shift
  have hd0 : d = 0 := by simpa using heq
  exact congrArg WithLp.ofLp hd0

end GeneralTikhonovUniqueIff

end Papers.arxiv_2204_05740
