module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lili Ju, Xiao Li, and Zhonghua Qiao, "Generalized SAV-Exponential Integrator Schemes for
Allen--Cahn Type Gradient Flows", arXiv:2203.04532, https://arxiv.org/abs/2203.04532
(journal version: SIAM Journal on Numerical Analysis (2022), DOI: 10.1137/21M1446496).
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.NumericalAnalysis.FiniteDifference.PeriodicLaplacian2D
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Two-Dimensional Periodic Spatial Discretization and Semidiscrete Allen--Cahn Flow

This module formalizes the central finite-difference spatial discretization on the two-dimensional
periodic grid `ZMod M × ZMod M`, discrete inner products and norms, spectral and matrix-exponential
operator bounds, and the spatially discretized Allen--Cahn gradient flow:

1. **Periodic discrete Laplacian and forward discrete gradient**:
   `discreteLaplacian` ($\Delta_h = -h^{-2} L_{2\mathrm{D}}$) with its five-point
   stencil, symmetry, Hermitianness, negative semidefiniteness, constant kernel, zero-sum
   conservation, and Metzler off-diagonal nonnegativity, together with
   `discreteGrad` ($\nabla_h v$).
2. **Discrete $L^2$ inner products, $L^2$ norms, $L^\infty$ norm, and summation by parts**:
   `discInner`, `discL2Norm`, `discVecInner`,
   `discVecL2Norm`, and `discLinfNorm`, with Cauchy--Schwarz,
   operator-norm bounds in `L²` and `L∞`, polarized difference-square identities, and discrete
   summation by parts $\langle v, \Delta_h w \rangle = -\langle \nabla_h v, \nabla_h w \rangle$.
3. **Exact Fourier eigenvalues and spectrum of $\Delta_h$**:
   `discreteLaplacianEig`, complex 2D Fourier modes
   `fourierMode2D`, exact real-spectrum characterization
   `spectrum_discreteLaplacian_eq`, and the sharp `L²` operator-norm bound
   `‖Δ_h‖ ≤ 8 / h ^ 2`.
4. **Matrix-exponential `L∞` contraction estimate**:
   `linfty_opNorm_exp_laplacian_sub_eq`,
   `linfty_opNorm_exp_laplacian_sub_le`, and
   `discLinfNorm_exp_laplacian_sub_mulVec_le` establishing
   $\|e^{a \Delta_h - b I}\|_\infty \le e^{-b}$ for $a \ge 0$.
5. **Discrete Ginzburg--Landau energy, semidiscrete Allen--Cahn ODE, and bulk-energy bounds**:
   `bulkEnergy`, `discEnergy`,
   `IsSemidiscreteSolutionOn`, `IsSemidiscreteSolution`,
   exact energy dissipation, the semidiscrete maximum bound principle, and uniform bulk-energy
   bounds on $L^\infty$-balls.

## Main declarations

* `discreteLaplacian`, `discreteGrad`: 2D periodic central
  Laplacian and forward discrete gradient on `ZMod M × ZMod M → ℝ`.
* `discInner`, `discL2Norm`, `discVecInner`,
  `discVecL2Norm`, `discLinfNorm`: discrete scalar/vector inner
  products and `L²`/`L∞` norms, with `discInner_discreteLaplacian_right`,
  `discInner_discreteLaplacian_symm`, and
  `discInner_self_discreteLaplacian`.
* `discreteLaplacianEig`, `fourierMode2D`,
  `spectrum_discreteLaplacian_eq`,
  `l2_opNorm_discreteLaplacian_le`: exact Fourier eigenvalues, spectrum, and `L²`
  operator-norm bound of `discreteLaplacian`.
* `linfty_opNorm_exp_laplacian_sub_eq`,
  `linfty_opNorm_exp_laplacian_sub_le`,
  `discLinfNorm_exp_laplacian_sub_mulVec_le`: `L∞` operator-norm bound for
  `exp(a • Δ_h - b • 1)`.
* `bulkEnergy`, `discEnergy`,
  `IsSemidiscreteSolutionOn`, `IsSemidiscreteSolution`,
  `hasDerivAt_discEnergy_of_semidiscrete`,
  `discEnergy_le_of_isSemidiscreteSolutionOn`,
  `discLinfNorm_le_of_isSemidiscreteSolutionOn`,
  `exists_bulkEnergy_bounds`: discrete energy dissipation, semidiscrete maximum
  bound principle, and uniform bulk-energy bounds.

## Source correspondence

* `GSAV-EI_f.tex` (`arXiv:2203.04532`):
  * : `discreteLaplacian`,
    `discreteGrad`, `discInner`,
    `discL2Norm`, `discVecInner`,
    `discVecL2Norm`, `discLinfNorm`,
    `discInner_discreteLaplacian_right`,
    `discInner_discreteLaplacian_symm`,
    `discInner_self_discreteLaplacian`.
  * : `discreteLaplacianEig`,
    `discreteLaplacianEig_nonpos`,
    `neg_eight_div_sq_le_discreteLaplacianEig`,
    `spectrum_discreteLaplacian_eq`,
    `l2_opNorm_discreteLaplacian_le`.
  * , : `bulkEnergy`,
    `discEnergy`, `IsSemidiscreteSolutionOn`,
    `IsSemidiscreteSolution`,
    `hasDerivAt_discEnergy_of_semidiscrete`,
    `deriv_discEnergy_nonpos_of_semidiscrete`,
    `discEnergy_le_of_isSemidiscreteSolutionOn`.
  * : `discLinfNorm_le_of_isSemidiscreteSolutionOn`,
    `discLinfNorm_le_of_isSemidiscreteSolution`.
  * : `linfty_opNorm_exp_laplacian_sub_eq`,
    `linfty_opNorm_exp_laplacian_sub_le`,
    `discLinfNorm_exp_laplacian_sub_mulVec_le`.
  * : `exists_bulkEnergy_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology ZMod

namespace Papers.arxiv_2203_04532

/-! ### 1. Periodic Discrete Laplacian and Discrete Gradient on `ZMod M × ZMod M` -/

section Operators

/-- The two-dimensional `M`-periodic central finite-difference Laplacian $\Delta_h$ with mesh size
`h` on `ZMod M × ZMod M`, defined as `(-(h ^ 2)⁻¹) • Matrix.periodicLaplacian2D M`. -/
noncomputable def discreteLaplacian (M : ℕ) [NeZero M] (h : ℝ) :
    Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ :=
  (-(h ^ 2)⁻¹) • Matrix.periodicLaplacian2D M

theorem discreteLaplacian_def (M : ℕ) [NeZero M] (h : ℝ) :
    discreteLaplacian M h = (-(h ^ 2)⁻¹) • Matrix.periodicLaplacian2D M := rfl

@[simp, grind =]
theorem discreteLaplacian_apply (M : ℕ) [NeZero M] (h : ℝ) (p q : ZMod M × ZMod M) :
    discreteLaplacian M h p q = -(h ^ 2)⁻¹ * Matrix.periodicLaplacian2D M p q := by
  rw [discreteLaplacian_def, Matrix.smul_apply, smul_eq_mul]

/-- Exact five-point central finite-difference stencil of `discreteLaplacian`. -/
theorem discreteLaplacian_mulVec (M : ℕ) [NeZero M] (h : ℝ) (v : ZMod M × ZMod M → ℝ)
    (i j : ZMod M) :
    (discreteLaplacian M h *ᵥ v) (i, j) =
      (v (i + 1, j) + v (i - 1, j) + v (i, j + 1) + v (i, j - 1) - 4 * v (i, j)) / h ^ 2 := by
  rw [discreteLaplacian_def, Matrix.smul_mulVec, Pi.smul_apply, Matrix.periodicLaplacian2D_mulVec,
    smul_eq_mul]
  ring

/-- `discreteLaplacian M h` is a symmetric real matrix. -/
theorem isSymm_discreteLaplacian (M : ℕ) [NeZero M] (h : ℝ) :
    (discreteLaplacian M h).IsSymm := by
  rw [Matrix.IsSymm, discreteLaplacian_def, Matrix.transpose_smul,
    (Matrix.isSymm_periodicLaplacian2D M).eq]

/-- `discreteLaplacian M h` is Hermitian over `ℝ`. -/
theorem isHermitian_discreteLaplacian (M : ℕ) [NeZero M] (h : ℝ) :
    (discreteLaplacian M h).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_discreteLaplacian M h

/-- `-discreteLaplacian M h` is positive semidefinite. -/
theorem posSemidef_neg_discreteLaplacian (M : ℕ) [NeZero M] (h : ℝ) :
    (-discreteLaplacian M h).PosSemidef := by
  have heq : -discreteLaplacian M h = (h ^ 2)⁻¹ • Matrix.periodicLaplacian2D M := by
    rw [discreteLaplacian_def, neg_smul, neg_neg]
  rw [heq]
  exact (Matrix.posSemidef_periodicLaplacian2D M).smul (by positivity)

/-- Constant grid functions lie in the kernel of `discreteLaplacian M h`. -/
@[simp]
theorem discreteLaplacian_mulVec_const (M : ℕ) [NeZero M] (h c : ℝ) :
    discreteLaplacian M h *ᵥ (fun _ ↦ c) = 0 := by
  rw [discreteLaplacian_def, Matrix.smul_mulVec, Matrix.periodicLaplacian2D_mulVec_const, smul_zero]

/-- Discrete conservation law: the grid sum of `discreteLaplacian M h *ᵥ v` vanishes. -/
theorem sum_discreteLaplacian_mulVec (M : ℕ) [NeZero M] (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    ∑ p : ZMod M × ZMod M, (discreteLaplacian M h *ᵥ v) p = 0 := by
  rw [discreteLaplacian_def, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, Matrix.sum_periodicLaplacian2D_mulVec,
    mul_zero]

/-- `discreteLaplacian M h` is a Metzler matrix (all off-diagonal entries are
nonnegative). -/
theorem isMetzler_discreteLaplacian (M : ℕ) [NeZero M] (h : ℝ) :
    (discreteLaplacian M h).IsMetzler := by
  rw [Matrix.isMetzler_iff]
  intro p q hpq
  rw [discreteLaplacian_apply, Matrix.periodicLaplacian2D_apply]
  have h1 :
      (if p.1 = q.1 then
        (if q.2 = p.2 then (2 : ℝ) else 0) - (if q.2 = p.2 + 1 then 1 else 0) -
          (if q.2 = p.2 - 1 then 1 else 0)
      else 0) ≤ 0 := by
    by_cases hp1 : p.1 = q.1
    · have hq2 : q.2 ≠ p.2 := fun hq2 ↦ hpq (Prod.ext hp1 hq2.symm)
      simp only [hp1, hq2, ite_true, ite_false]
      split_ifs <;> norm_num
    · simp [hp1]
  have h2 :
      (if p.2 = q.2 then
        (if q.1 = p.1 then (2 : ℝ) else 0) - (if q.1 = p.1 + 1 then 1 else 0) -
          (if q.1 = p.1 - 1 then 1 else 0)
      else 0) ≤ 0 := by
    by_cases hp2 : p.2 = q.2
    · have hq1 : q.1 ≠ p.1 := fun hq1 ↦ hpq (Prod.ext hq1.symm hp2)
      simp only [hp2, hq1, ite_true, ite_false]
      split_ifs <;> norm_num
    · simp [hp2]
  have hinv : 0 ≤ (h ^ 2)⁻¹ := by positivity
  nlinarith

/-- The two-dimensional `M`-periodic forward discrete gradient $\nabla_h v$ with mesh size `h` on
`ZMod M × ZMod M`, returning `((v(i + 1, j) - v(i, j)) / h, (v(i, j + 1) - v(i, j)) / h)`. -/
noncomputable def discreteGrad (M : ℕ) [NeZero M] (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ) :=
  (h⁻¹ • (Matrix.periodicDiffY M *ᵥ v), h⁻¹ • (Matrix.periodicDiffX M *ᵥ v))

theorem discreteGrad_def (M : ℕ) [NeZero M] (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteGrad M h v =
      (h⁻¹ • (Matrix.periodicDiffY M *ᵥ v), h⁻¹ • (Matrix.periodicDiffX M *ᵥ v)) := rfl

@[simp, grind =]
theorem discreteGrad_fst_apply (M : ℕ) [NeZero M] (h : ℝ) (v : ZMod M × ZMod M → ℝ)
    (i j : ZMod M) :
    (discreteGrad M h v).1 (i, j) = (v (i + 1, j) - v (i, j)) / h := by
  rw [discreteGrad_def]
  simp only [Pi.smul_apply, Matrix.periodicDiffY_mulVec, smul_eq_mul, inv_mul_eq_div]

@[simp, grind =]
theorem discreteGrad_snd_apply (M : ℕ) [NeZero M] (h : ℝ) (v : ZMod M × ZMod M → ℝ)
    (i j : ZMod M) :
    (discreteGrad M h v).2 (i, j) = (v (i, j + 1) - v (i, j)) / h := by
  rw [discreteGrad_def]
  simp only [Pi.smul_apply, Matrix.periodicDiffX_mulVec, smul_eq_mul, inv_mul_eq_div]

@[simp]
theorem discreteGrad_add (M : ℕ) [NeZero M] (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discreteGrad M h (v + w) = discreteGrad M h v + discreteGrad M h w := by
  simp only [discreteGrad_def, Matrix.mulVec_add, smul_add, Prod.mk_add_mk]

@[simp]
theorem discreteGrad_sub (M : ℕ) [NeZero M] (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discreteGrad M h (v - w) = discreteGrad M h v - discreteGrad M h w := by
  simp only [discreteGrad_def, Matrix.mulVec_sub, smul_sub, Prod.mk_sub_mk]

@[simp]
theorem discreteGrad_neg (M : ℕ) [NeZero M] (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteGrad M h (-v) = -discreteGrad M h v := by
  simp only [discreteGrad_def, Matrix.mulVec_neg, smul_neg, Prod.neg_mk]

@[simp]
theorem discreteGrad_smul (M : ℕ) [NeZero M] (h c : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discreteGrad M h (c • v) = c • discreteGrad M h v := by
  simp only [discreteGrad_def, Matrix.mulVec_smul, smul_comm h⁻¹ c, Prod.smul_mk]

@[simp]
theorem discreteGrad_zero (M : ℕ) [NeZero M] (h : ℝ) : discreteGrad M h 0 = 0 := by
  simp only [discreteGrad_def, Matrix.mulVec_zero, smul_zero, Prod.mk_zero_zero]

@[simp]
theorem discreteGrad_const (M : ℕ) [NeZero M] (h c : ℝ) :
    discreteGrad M h (fun _ ↦ c) = 0 := by
  ext ⟨i, j⟩ <;> simp

end Operators

/-! ### 2. Discrete Inner Products, Norms, and Summation by Parts -/

section NormsAndInner

variable {M : ℕ} [NeZero M]

/-- The discrete $L^2$ inner product $\langle v, w \rangle = h^2 \sum_{p} v_p w_p$ on
`ZMod M × ZMod M → ℝ`. -/
def discInner (h : ℝ) (v w : ZMod M × ZMod M → ℝ) : ℝ :=
  h ^ 2 * ∑ p : ZMod M × ZMod M, v p * w p

theorem discInner_def (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v w = h ^ 2 * ∑ p : ZMod M × ZMod M, v p * w p := rfl

/-- Symmetry of `discInner`. -/
theorem discInner_comm (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v w = discInner h w v := by
  rw [discInner_def, discInner_def]
  exact congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun p _ ↦ mul_comm (v p) (w p))

@[simp] theorem discInner_add_left (h : ℝ) (u v w : ZMod M × ZMod M → ℝ) :
    discInner h (u + v) w = discInner h u w + discInner h v w := by
  simp only [discInner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]

@[simp] theorem discInner_add_right (h : ℝ) (u v w : ZMod M × ZMod M → ℝ) :
    discInner h u (v + w) = discInner h u v + discInner h u w := by
  simp only [discInner_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

@[simp] theorem discInner_sub_left (h : ℝ) (u v w : ZMod M × ZMod M → ℝ) :
    discInner h (u - v) w = discInner h u w - discInner h v w := by
  simp only [discInner_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]

@[simp] theorem discInner_sub_right (h : ℝ) (u v w : ZMod M × ZMod M → ℝ) :
    discInner h u (v - w) = discInner h u v - discInner h u w := by
  simp only [discInner_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp] theorem discInner_neg_left (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h (-v) w = -discInner h v w := by
  simp only [discInner_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, mul_neg]

@[simp] theorem discInner_neg_right (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v (-w) = -discInner h v w := by
  simp only [discInner_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

@[simp] theorem discInner_smul_left (h c : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h (c • v) w = c * discInner h v w := by
  simp only [discInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

@[simp] theorem discInner_smul_right (h c : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v (c • w) = c * discInner h v w := by
  rw [discInner_comm, discInner_smul_left, discInner_comm]

@[simp] theorem discInner_zero_left (h : ℝ) (w : ZMod M × ZMod M → ℝ) :
    discInner h (0 : ZMod M × ZMod M → ℝ) w = 0 := by simp [discInner_def]

@[simp] theorem discInner_zero_right (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discInner h v (0 : ZMod M × ZMod M → ℝ) = 0 := by simp [discInner_def]

/-- Nonnegativity of the self-inner product `discInner h v v`. -/
theorem discInner_self_nonneg (h : ℝ) (v : ZMod M × ZMod M → ℝ) : 0 ≤ discInner h v v :=
  mul_nonneg (sq_nonneg h) (Finset.sum_nonneg fun p _ ↦ mul_self_nonneg (v p))

/-- Expresses `discInner h v w` in terms of `dotProduct v w`. -/
theorem discInner_eq_h_sq_mul_dotProduct (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v w = h ^ 2 * dotProduct v w := rfl

/-- Expresses `discInner h v w` in terms of the Euclidean inner product on
`EuclideanSpace ℝ (ZMod M × ZMod M)`. -/
theorem discInner_eq_h_sq_mul_inner_toLp (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v w = h ^ 2 * ⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫ := by
  rw [discInner_def, PiLp.inner_apply]
  exact congrArg (h ^ 2 * ·) (Finset.sum_congr rfl fun p _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, PiLp.toLp_apply, PiLp.toLp_apply, mul_comm])

/-- The discrete $L^2$ norm $\|v\| = \sqrt{\langle v, v \rangle}$ on `ZMod M × ZMod M → ℝ`. -/
noncomputable def discL2Norm (h : ℝ) (v : ZMod M × ZMod M → ℝ) : ℝ :=
  Real.sqrt (discInner h v v)

theorem discL2Norm_def (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h v = Real.sqrt (discInner h v v) := rfl

/-- Nonnegativity of `discL2Norm`. -/
theorem discL2Norm_nonneg (h : ℝ) (v : ZMod M × ZMod M → ℝ) : 0 ≤ discL2Norm h v :=
  Real.sqrt_nonneg _

@[simp] theorem discL2Norm_sq (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h v ^ 2 = discInner h v v := Real.sq_sqrt (discInner_self_nonneg h v)

/-- Expresses `discL2Norm h v` as `|h|` times the Euclidean `L²` norm of `v`. -/
theorem discL2Norm_eq_abs_mul_euclideanNorm (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h v = |h| * ‖WithLp.toLp 2 v‖ := by
  rw [discL2Norm_def, discInner_eq_h_sq_mul_inner_toLp, real_inner_self_eq_norm_sq,
    ← sq_abs h, ← mul_pow, Real.sqrt_sq (mul_nonneg (abs_nonneg h) (norm_nonneg _))]

/-- For `0 ≤ h`, `discL2Norm h v = h * ‖WithLp.toLp 2 v‖`. -/
theorem discL2Norm_eq_mul_euclideanNorm {h : ℝ} (hh : 0 ≤ h) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h v = h * ‖WithLp.toLp 2 v‖ := by
  rw [discL2Norm_eq_abs_mul_euclideanNorm, abs_of_nonneg hh]

@[simp] theorem discL2Norm_zero (h : ℝ) : discL2Norm h (0 : ZMod M × ZMod M → ℝ) = 0 := by
  rw [discL2Norm_def, discInner_zero_left, Real.sqrt_zero]

@[simp] theorem discL2Norm_neg (h : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h (-v) = discL2Norm h v := by
  rw [discL2Norm_def, discInner_neg_left, discInner_neg_right, neg_neg, ← discL2Norm_def]

/-- Homogeneity of `discL2Norm` under scalar multiplication. -/
theorem discL2Norm_smul (h c : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h (c • v) = |c| * discL2Norm h v := by
  rw [discL2Norm_eq_abs_mul_euclideanNorm, discL2Norm_eq_abs_mul_euclideanNorm, WithLp.toLp_smul,
    norm_smul, Real.norm_eq_abs]; ring

/-- Triangle inequality for `discL2Norm`. -/
theorem discL2Norm_add_le (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discL2Norm h (v + w) ≤ discL2Norm h v + discL2Norm h w := by
  rw [discL2Norm_eq_abs_mul_euclideanNorm, discL2Norm_eq_abs_mul_euclideanNorm,
    discL2Norm_eq_abs_mul_euclideanNorm, ← mul_add, WithLp.toLp_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg h)

/-- Triangle inequality for differences in `discL2Norm`. -/
theorem discL2Norm_sub_le (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discL2Norm h (v - w) ≤ discL2Norm h v + discL2Norm h w := by
  simpa only [sub_eq_add_neg, discL2Norm_neg] using discL2Norm_add_le h v (-w)

/-- Discrete Cauchy--Schwarz inequality for `discInner` and
`discL2Norm`. -/
theorem abs_discInner_le (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    |discInner h v w| ≤ discL2Norm h v * discL2Norm h w := by
  rw [discInner_eq_h_sq_mul_inner_toLp, abs_mul, abs_pow, discL2Norm_eq_abs_mul_euclideanNorm,
    discL2Norm_eq_abs_mul_euclideanNorm]
  calc |h| ^ 2 * |⟪WithLp.toLp 2 v, WithLp.toLp 2 w⟫|
      ≤ |h| ^ 2 * (‖WithLp.toLp 2 v‖ * ‖WithLp.toLp 2 w‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (sq_nonneg _)
    _ = |h| * ‖WithLp.toLp 2 v‖ * (|h| * ‖WithLp.toLp 2 w‖) := by ring

/-- One-sided Cauchy--Schwarz inequality `discInner h v w ≤ discL2Norm h v * discL2Norm h w`. -/
theorem discInner_le_discL2Norm_mul (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v w ≤ discL2Norm h v * discL2Norm h w :=
  (le_abs_self _).trans (abs_discInner_le h v w)

/-- Polarized difference-of-squares identity for `discL2Norm`:
`‖a‖² - ‖b‖² = 2 ⟨a, a - b⟩ - ‖a - b‖²`. -/
theorem discL2Norm_sub_sq_identity (h : ℝ) (a b : ZMod M × ZMod M → ℝ) :
    discL2Norm h a ^ 2 - discL2Norm h b ^ 2 =
      2 * discInner h a (a - b) - discL2Norm h (a - b) ^ 2 := by
  simp only [discL2Norm_sq, discInner_sub_left, discInner_sub_right, discInner_comm h b a]; ring

/-- For `h ≠ 0`, `discL2Norm h v = 0` if and only if `v = 0`. -/
theorem discL2Norm_eq_zero_iff {h : ℝ} (hh : h ≠ 0) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h v = 0 ↔ v = 0 := by
  rw [discL2Norm_eq_abs_mul_euclideanNorm, mul_eq_zero, abs_eq_zero, norm_eq_zero,
    WithLp.toLp_eq_zero]
  exact ⟨fun h0 ↦ h0.resolve_left hh, fun hv ↦ Or.inr hv⟩

/-- Operator-norm bound for matrix-vector multiplication in `discL2Norm`. -/
theorem discL2Norm_mulVec_le_l2OpNorm (h : ℝ)
    (A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h (A *ᵥ v) ≤
      (open scoped Matrix.Norms.L2Operator in ‖A‖) * discL2Norm h v := by
  open scoped Matrix.Norms.L2Operator in
  rw [discL2Norm_eq_abs_mul_euclideanNorm, discL2Norm_eq_abs_mul_euclideanNorm]
  have hle : ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ ‖A‖ * ‖WithLp.toLp 2 v‖ :=
    A.l2_opNorm_mulVec (WithLp.toLp 2 v)
  calc |h| * ‖WithLp.toLp 2 (A *ᵥ v)‖
      ≤ |h| * (‖A‖ * ‖WithLp.toLp 2 v‖) := mul_le_mul_of_nonneg_left hle (abs_nonneg h)
    _ = ‖A‖ * (|h| * ‖WithLp.toLp 2 v‖) := by ring

/-- The discrete $L^2$ inner product on two-component grid vector fields:
$\langle \mathbf{v}, \mathbf{w} \rangle = \langle v^1, w^1 \rangle + \langle v^2, w^2 \rangle$. -/
def discVecInner (h : ℝ)
    (v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) : ℝ :=
  discInner h v.1 w.1 + discInner h v.2 w.2

theorem discVecInner_def (h : ℝ)
    (v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h v w = discInner h v.1 w.1 + discInner h v.2 w.2 := rfl

/-- Symmetry of `discVecInner`. -/
theorem discVecInner_comm (h : ℝ)
    (v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h v w = discVecInner h w v := by
  rw [discVecInner_def, discVecInner_def, discInner_comm h v.1, discInner_comm h v.2]

@[simp] theorem discVecInner_add_left (h : ℝ)
    (u v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h (u + v) w = discVecInner h u w + discVecInner h v w := by
  simp only [discVecInner_def, Prod.fst_add, Prod.snd_add, discInner_add_left]; ring

@[simp] theorem discVecInner_add_right (h : ℝ)
    (u v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h u (v + w) = discVecInner h u v + discVecInner h u w := by
  simp only [discVecInner_def, Prod.fst_add, Prod.snd_add, discInner_add_right]; ring

@[simp] theorem discVecInner_sub_left (h : ℝ)
    (u v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h (u - v) w = discVecInner h u w - discVecInner h v w := by
  simp only [discVecInner_def, Prod.fst_sub, Prod.snd_sub, discInner_sub_left]; ring

@[simp] theorem discVecInner_sub_right (h : ℝ)
    (u v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h u (v - w) = discVecInner h u v - discVecInner h u w := by
  simp only [discVecInner_def, Prod.fst_sub, Prod.snd_sub, discInner_sub_right]; ring

@[simp] theorem discVecInner_neg_left (h : ℝ)
    (v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h (-v) w = -discVecInner h v w := by
  simp only [discVecInner_def, Prod.fst_neg, Prod.snd_neg, discInner_neg_left]; ring

@[simp] theorem discVecInner_neg_right (h : ℝ)
    (v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h v (-w) = -discVecInner h v w := by
  simp only [discVecInner_def, Prod.fst_neg, Prod.snd_neg, discInner_neg_right]; ring

@[simp] theorem discVecInner_smul_left (h c : ℝ)
    (v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h (c • v) w = c * discVecInner h v w := by
  simp only [discVecInner_def, Prod.smul_fst, Prod.smul_snd, discInner_smul_left]; ring

@[simp] theorem discVecInner_smul_right (h c : ℝ)
    (v w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecInner h v (c • w) = c * discVecInner h v w := by
  simp only [discVecInner_def, Prod.smul_fst, Prod.smul_snd, discInner_smul_right]; ring

@[simp] theorem discVecInner_zero_left (h : ℝ)
    (w : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) : discVecInner h 0 w = 0 := by
  simp [discVecInner_def]

@[simp] theorem discVecInner_zero_right (h : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) : discVecInner h v 0 = 0 := by
  simp [discVecInner_def]

/-- Nonnegativity of `discVecInner h v v`. -/
theorem discVecInner_self_nonneg (h : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) : 0 ≤ discVecInner h v v :=
  add_nonneg (discInner_self_nonneg h v.1) (discInner_self_nonneg h v.2)

/-- The discrete $L^2$ norm $\|\mathbf{v}\| = \sqrt{\langle \mathbf{v}, \mathbf{v} \rangle}$ on
two-component grid vector fields. -/
noncomputable def discVecL2Norm (h : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) : ℝ :=
  Real.sqrt (discVecInner h v v)

theorem discVecL2Norm_def (h : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecL2Norm h v = Real.sqrt (discVecInner h v v) := rfl

/-- Nonnegativity of `discVecL2Norm`. -/
theorem discVecL2Norm_nonneg (h : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) : 0 ≤ discVecL2Norm h v :=
  Real.sqrt_nonneg _

@[simp]
theorem discVecL2Norm_sq (h : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecL2Norm h v ^ 2 = discVecInner h v v := Real.sq_sqrt (discVecInner_self_nonneg h v)

@[simp]
theorem discVecL2Norm_zero (h : ℝ) :
    discVecL2Norm h (0 : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) = 0 := by
  rw [discVecL2Norm_def, discVecInner_zero_left, Real.sqrt_zero]

@[simp]
theorem discVecL2Norm_neg (h : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecL2Norm h (-v) = discVecL2Norm h v := by
  rw [discVecL2Norm_def, discVecInner_neg_left, discVecInner_neg_right, neg_neg,
    ← discVecL2Norm_def]

/-- Homogeneity of `discVecL2Norm` under scalar multiplication. -/
theorem discVecL2Norm_smul (h c : ℝ)
    (v : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecL2Norm h (c • v) = |c| * discVecL2Norm h v := by
  rw [discVecL2Norm_def, discVecInner_smul_left, discVecInner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, ← discVecL2Norm_def]

/-- Polarized difference-of-squares identity for `discVecL2Norm`:
`‖a‖² - ‖b‖² = 2 ⟨a, a - b⟩ - ‖a - b‖²`. -/
theorem discVecL2Norm_sub_sq_identity (h : ℝ)
    (a b : (ZMod M × ZMod M → ℝ) × (ZMod M × ZMod M → ℝ)) :
    discVecL2Norm h a ^ 2 - discVecL2Norm h b ^ 2 =
      2 * discVecInner h a (a - b) - discVecL2Norm h (a - b) ^ 2 := by
  simp only [discVecL2Norm_sq, discVecInner_sub_left, discVecInner_sub_right,
    discVecInner_comm h b a]; ring

/-- The discrete $L^\infty$ norm $\|v\|_\infty = \max_{p} |v_p|$ on `ZMod M × ZMod M → ℝ`, defined
via the canonical `Pi` supremum norm `‖v‖`. -/
noncomputable def discLinfNorm (v : ZMod M × ZMod M → ℝ) : ℝ := ‖v‖

theorem discLinfNorm_def (v : ZMod M × ZMod M → ℝ) : discLinfNorm v = ‖v‖ := rfl

/-- Nonnegativity of `discLinfNorm`. -/
theorem discLinfNorm_nonneg (v : ZMod M × ZMod M → ℝ) : 0 ≤ discLinfNorm v := norm_nonneg v

@[simp]
theorem discLinfNorm_zero : discLinfNorm (0 : ZMod M × ZMod M → ℝ) = 0 := norm_zero

@[simp]
theorem discLinfNorm_neg (v : ZMod M × ZMod M → ℝ) : discLinfNorm (-v) = discLinfNorm v :=
  norm_neg v

/-- Every pointwise absolute value `|v p|` is bounded by `discLinfNorm v`. -/
theorem abs_apply_le_discLinfNorm (v : ZMod M × ZMod M → ℝ) (p : ZMod M × ZMod M) :
    |v p| ≤ discLinfNorm v := by
  simpa only [Real.norm_eq_abs, discLinfNorm_def] using norm_le_pi_norm v p

/-- Characterization of upper bounds on `discLinfNorm v` for `0 ≤ c`. -/
theorem discLinfNorm_le_iff {v : ZMod M × ZMod M → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    discLinfNorm v ≤ c ↔ ∀ p : ZMod M × ZMod M, |v p| ≤ c := by
  rw [discLinfNorm_def, pi_norm_le_iff_of_nonneg hc]
  simp only [Real.norm_eq_abs]

/-- Triangle inequality for `discLinfNorm`. -/
theorem discLinfNorm_add_le (v w : ZMod M × ZMod M → ℝ) :
    discLinfNorm (v + w) ≤ discLinfNorm v + discLinfNorm w := norm_add_le v w

/-- Triangle inequality for differences in `discLinfNorm`. -/
theorem discLinfNorm_sub_le (v w : ZMod M × ZMod M → ℝ) :
    discLinfNorm (v - w) ≤ discLinfNorm v + discLinfNorm w := norm_sub_le v w

/-- Homogeneity of `discLinfNorm` under scalar multiplication. -/
theorem discLinfNorm_smul (c : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discLinfNorm (c • v) = |c| * discLinfNorm v := by
  rw [discLinfNorm_def, discLinfNorm_def, norm_smul, Real.norm_eq_abs]

@[simp]
theorem discLinfNorm_const (c : ℝ) : discLinfNorm (fun _ : ZMod M × ZMod M ↦ c) = |c| :=
  le_antisymm ((discLinfNorm_le_iff (abs_nonneg c)).mpr fun _ ↦ le_rfl)
    (abs_apply_le_discLinfNorm (fun _ ↦ c) (0, 0))

/-- Operator-norm bound for matrix-vector multiplication in `discLinfNorm` under
the induced `L∞` matrix norm. -/
theorem discLinfNorm_mulVec_le_linftyOpNorm
    (A : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) (v : ZMod M × ZMod M → ℝ) :
    discLinfNorm (A *ᵥ v) ≤
      (open scoped Matrix.Norms.Operator in ‖A‖) * discLinfNorm v := by
  open scoped Matrix.Norms.Operator in
  exact Matrix.linfty_opNorm_mulVec A v

/-- Explicit grid-maximum representation of `discLinfNorm`. -/
theorem discLinfNorm_eq_sup' (v : ZMod M × ZMod M → ℝ) :
    discLinfNorm v = Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |v p|) := by
  refine le_antisymm ?_
    (Finset.sup'_le Finset.univ_nonempty _ fun p _ ↦ abs_apply_le_discLinfNorm v p)
  have hnn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun p ↦ |v p|) :=
    (abs_nonneg (v (0, 0))).trans (Finset.le_sup' (fun p ↦ |v p|) (Finset.mem_univ (0, 0)))
  exact (discLinfNorm_le_iff hnn).mpr fun p ↦ Finset.le_sup' (fun q ↦ |v q|) (Finset.mem_univ p)

/-- Embedding estimate from `discLinfNorm` into `discL2Norm`: for `0 ≤ h`,
`discL2Norm h v ≤ discLinfNorm v * (M * h)`. -/
theorem discL2Norm_le_discLinfNorm_mul {h : ℝ} (hh : 0 ≤ h) (v : ZMod M × ZMod M → ℝ) :
    discL2Norm h v ≤ discLinfNorm v * ((M : ℝ) * h) := by
  have hrhs_nn : 0 ≤ discLinfNorm v * ((M : ℝ) * h) :=
    mul_nonneg (discLinfNorm_nonneg v) (mul_nonneg (Nat.cast_nonneg M) hh)
  rw [← Real.sqrt_sq hrhs_nn, discL2Norm_def]
  refine Real.sqrt_le_sqrt ?_
  rw [discInner_def]
  have hsum : ∑ p : ZMod M × ZMod M, v p * v p ≤ (M : ℝ) ^ 2 * discLinfNorm v ^ 2 := by
    calc ∑ p : ZMod M × ZMod M, v p * v p
        ≤ ∑ _p : ZMod M × ZMod M, discLinfNorm v ^ 2 := Finset.sum_le_sum fun p _ ↦ by
          have hsq : v p ^ 2 ≤ discLinfNorm v ^ 2 := sq_le_sq.mpr <| by
            rw [abs_of_nonneg (discLinfNorm_nonneg v)]
            exact abs_apply_le_discLinfNorm v p
          simpa only [sq] using hsq
      _ = (M : ℝ) ^ 2 * discLinfNorm v ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  calc h ^ 2 * ∑ p : ZMod M × ZMod M, v p * v p
      ≤ h ^ 2 * ((M : ℝ) ^ 2 * discLinfNorm v ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (sq_nonneg h)
    _ = (discLinfNorm v * ((M : ℝ) * h)) ^ 2 := by ring

/-- Exact `discL2Norm` of a constant grid function for `0 ≤ h`. -/
theorem discL2Norm_const {h : ℝ} (hh : 0 ≤ h) (c : ℝ) :
    discL2Norm h (fun _ : ZMod M × ZMod M ↦ c) = |c| * ((M : ℝ) * h) := by
  have hrhs_nn : 0 ≤ |c| * ((M : ℝ) * h) :=
    mul_nonneg (abs_nonneg c) (mul_nonneg (Nat.cast_nonneg M) hh)
  rw [discL2Norm_def, discInner_def, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    ZMod.card, nsmul_eq_mul]
  have heq : h ^ 2 * (↑(M * M) * (c * c)) = (|c| * ((M : ℝ) * h)) ^ 2 := by
    rw [Nat.cast_mul, ← sq c, ← sq_abs c]; ring
  rw [heq, Real.sqrt_sq hrhs_nn]

/-- Discrete summation by parts on the periodic 2D grid: for `h ≠ 0`,
`⟨v, Δ_h w⟩ = -⟨∇_h v, ∇_h w⟩`. -/
theorem discInner_discreteLaplacian_right {h : ℝ} (hh : h ≠ 0)
    (v w : ZMod M × ZMod M → ℝ) :
    discInner h v (discreteLaplacian M h *ᵥ w) =
      -discVecInner h (discreteGrad M h v) (discreteGrad M h w) := by
  have hx : dotProduct v ((Matrix.periodicDiffX M)ᵀ *ᵥ (Matrix.periodicDiffX M *ᵥ w)) =
      dotProduct (Matrix.periodicDiffX M *ᵥ v) (Matrix.periodicDiffX M *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hy : dotProduct v ((Matrix.periodicDiffY M)ᵀ *ᵥ (Matrix.periodicDiffY M *ᵥ w)) =
      dotProduct (Matrix.periodicDiffY M *ᵥ v) (Matrix.periodicDiffY M *ᵥ w) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [discInner_eq_h_sq_mul_dotProduct, discreteLaplacian_def, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.periodicLaplacian2D_def, Matrix.add_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hx, hy, discVecInner_def,
    discreteGrad_def, discreteGrad_def, discInner_smul_left, discInner_smul_right,
    discInner_smul_left, discInner_smul_right, discInner_eq_h_sq_mul_dotProduct,
    discInner_eq_h_sq_mul_dotProduct]
  field_simp; ring

/-- Self-adjointness of `discreteLaplacian` with respect to
`discInner`. -/
theorem discInner_discreteLaplacian_symm (h : ℝ) (v w : ZMod M × ZMod M → ℝ) :
    discInner h v (discreteLaplacian M h *ᵥ w) =
      discInner h (discreteLaplacian M h *ᵥ v) w := by
  rw [discInner_eq_h_sq_mul_dotProduct, discInner_eq_h_sq_mul_dotProduct]
  congr 1
  calc dotProduct v (discreteLaplacian M h *ᵥ w)
      = dotProduct (v ᵥ* discreteLaplacian M h) w := Matrix.dotProduct_mulVec _ _ _
    _ = dotProduct (v ᵥ* (discreteLaplacian M h)ᵀ) w := by rw [(isSymm_discreteLaplacian M h).eq]
    _ = dotProduct (discreteLaplacian M h *ᵥ v) w := by rw [Matrix.vecMul_transpose]

/-- Left summation by parts: for `h ≠ 0`, `⟨Δ_h v, w⟩ = -⟨∇_h v, ∇_h w⟩`. -/
theorem discInner_discreteLaplacian_left {h : ℝ} (hh : h ≠ 0)
    (v w : ZMod M × ZMod M → ℝ) :
    discInner h (discreteLaplacian M h *ᵥ v) w =
      -discVecInner h (discreteGrad M h v) (discreteGrad M h w) := by
  rw [← discInner_discreteLaplacian_symm, discInner_discreteLaplacian_right hh]

/-- Discrete Dirichlet-energy identity: for `h ≠ 0`, `⟨v, Δ_h v⟩ = -‖∇_h v‖²`. -/
theorem discInner_self_discreteLaplacian {h : ℝ} (hh : h ≠ 0) (v : ZMod M × ZMod M → ℝ) :
    discInner h v (discreteLaplacian M h *ᵥ v) =
      -discVecL2Norm h (discreteGrad M h v) ^ 2 := by
  rw [discInner_discreteLaplacian_right hh, discVecL2Norm_sq]

end NormsAndInner

/-! ### 3. Exact Eigenvalues, Complex Fourier Modes, and Spectrum of `Δ_h` -/

section Spectrum2D

/-- The `(k, l)`-th Fourier eigenvalue of `discreteLaplacian M h`:
$\lambda_{kl} = -(4 / h^2) (\sin^2(\pi k / M) + \sin^2(\pi l / M))$. -/
noncomputable def discreteLaplacianEig (M : ℕ) (h : ℝ) (k l : ZMod M) : ℝ :=
  -(4 / h ^ 2) * (Real.sin (Real.pi * (k.val : ℝ) / (M : ℝ)) ^ 2 +
    Real.sin (Real.pi * (l.val : ℝ) / (M : ℝ)) ^ 2)

theorem discreteLaplacianEig_def (M : ℕ) (h : ℝ) (k l : ZMod M) :
    discreteLaplacianEig M h k l =
      -(4 / h ^ 2) * (Real.sin (Real.pi * (k.val : ℝ) / (M : ℝ)) ^ 2 +
        Real.sin (Real.pi * (l.val : ℝ) / (M : ℝ)) ^ 2) := rfl

/-- Bridge from `discreteLaplacianEig` to `Matrix.periodicLaplacian2DEig`. -/
theorem discreteLaplacianEig_eq_neg_inv_sq_mul (M : ℕ) (h : ℝ) (k l : ZMod M) :
    discreteLaplacianEig M h k l = -(h ^ 2)⁻¹ * Matrix.periodicLaplacian2DEig M (k, l) := by
  rw [discreteLaplacianEig_def, Matrix.periodicLaplacian2DEig_def, Matrix.periodicLaplacianEig_def,
    Matrix.periodicLaplacianEig_def]; ring

@[simp]
theorem discreteLaplacianEig_zero (M : ℕ) (h : ℝ) : discreteLaplacianEig M h 0 0 = 0 := by
  rw [discreteLaplacianEig_eq_neg_inv_sq_mul, ← Prod.zero_eq_mk,
    Matrix.periodicLaplacian2DEig_zero, mul_zero]

/-- Every eigenvalue `discreteLaplacianEig M h k l` is nonpositive. -/
theorem discreteLaplacianEig_nonpos (M : ℕ) (h : ℝ) (k l : ZMod M) :
    discreteLaplacianEig M h k l ≤ 0 := by
  rw [discreteLaplacianEig_eq_neg_inv_sq_mul]
  have h1 : 0 ≤ (h ^ 2)⁻¹ := by positivity
  nlinarith [Matrix.periodicLaplacian2DEig_nonneg M (k, l)]

/-- Sharp spectral lower bound `-(8 / h ^ 2) ≤ discreteLaplacianEig M h k l`. -/
theorem neg_eight_div_sq_le_discreteLaplacianEig (M : ℕ) (h : ℝ) (k l : ZMod M) :
    -(8 / h ^ 2) ≤ discreteLaplacianEig M h k l := by
  rw [discreteLaplacianEig_eq_neg_inv_sq_mul]
  have hmul : (h ^ 2)⁻¹ * Matrix.periodicLaplacian2DEig M (k, l) ≤ (h ^ 2)⁻¹ * 8 :=
    mul_le_mul_of_nonneg_left (Matrix.periodicLaplacian2DEig_le_eight M (k, l)) (by positivity)
  linarith [show -(h ^ 2)⁻¹ * 8 = -(8 / h ^ 2) by ring]

/-- The `(k, l)`-th two-dimensional complex Fourier mode on `ZMod M × ZMod M`. -/
noncomputable def fourierMode2D (M : ℕ) [NeZero M] (k l : ZMod M)
    (p : ZMod M × ZMod M) : ℂ :=
  ZMod.stdAddChar (k * p.1) * ZMod.stdAddChar (l * p.2)

theorem fourierMode2D_def (M : ℕ) [NeZero M] (k l : ZMod M) :
    fourierMode2D M k l = fun p ↦ ZMod.stdAddChar (k * p.1) * ZMod.stdAddChar (l * p.2) := rfl

@[simp, grind =]
theorem fourierMode2D_apply (M : ℕ) [NeZero M] (k l : ZMod M) (p : ZMod M × ZMod M) :
    fourierMode2D M k l p = ZMod.stdAddChar (k * p.1) * ZMod.stdAddChar (l * p.2) := rfl

private noncomputable def dft2D {M : ℕ} [NeZero M] (z : ZMod M × ZMod M → ℂ)
    (k l : ZMod M) : ℂ :=
  𝓕 (fun i ↦ 𝓕 (fun j ↦ z (i, j)) l) k

private lemma dft2D_eq_zero_iff {M : ℕ} [NeZero M] {z : ZMod M × ZMod M → ℂ} :
    (∀ k l : ZMod M, dft2D z k l = 0) ↔ z = 0 := by
  refine ⟨fun h ↦ ?_, fun hz k l ↦ ?_⟩
  · ext ⟨i, j⟩
    have hl : ∀ l : ZMod M, 𝓕 (fun j' ↦ z (i, j')) l = 0 := fun l ↦ by
      have hk : 𝓕 (fun i' ↦ 𝓕 (fun j' ↦ z (i', j')) l) = 0 := funext fun k ↦ h k l
      exact congrFun (ZMod.dft.injective (hk.trans ZMod.dft.map_zero.symm)) i
    exact congrFun (ZMod.dft.injective ((funext hl).trans ZMod.dft.map_zero.symm)) j
  · subst hz
    simp only [dft2D, Pi.zero_apply]
    change 𝓕 (fun _ : ZMod M ↦ 𝓕 (0 : ZMod M → ℂ) l) k = 0
    rw [ZMod.dft.map_zero]
    change 𝓕 (0 : ZMod M → ℂ) k = 0
    rw [ZMod.dft.map_zero, Pi.zero_apply]

private lemma dft2D_smul {M : ℕ} [NeZero M] (c : ℂ) (z : ZMod M × ZMod M → ℂ) (k l : ZMod M) :
    dft2D (c • z) k l = c * dft2D z k l := by
  simp only [dft2D]
  have h1 : (fun i ↦ 𝓕 (fun j ↦ (c • z) (i, j)) l) = c • fun i ↦ 𝓕 (fun j ↦ z (i, j)) l :=
    funext fun i ↦ congrFun (ZMod.dft.map_smul c (fun j ↦ z (i, j))) l
  rw [h1, ZMod.dft.map_smul, Pi.smul_apply, smul_eq_mul]

private lemma dft2D_discreteLaplacian_map_mulVec {M : ℕ} [NeZero M] (h : ℝ)
    (z : ZMod M × ZMod M → ℂ) (k l : ZMod M) :
    dft2D (((discreteLaplacian M h).map Complex.ofReal) *ᵥ z) k l =
      (discreteLaplacianEig M h k l : ℂ) * dft2D z k l := by
  have hstencil : ∀ i j : ZMod M,
      (((discreteLaplacian M h).map Complex.ofReal) *ᵥ z) (i, j) =
        ((-(h ^ 2)⁻¹ : ℝ) : ℂ) *
          ((((Matrix.periodicLaplacian M).map Complex.ofReal *ᵥ fun i' ↦ z (i', j)) i) +
            (((Matrix.periodicLaplacian M).map Complex.ofReal *ᵥ fun j' ↦ z (i, j')) j)) := by
    intro i j
    have hsum : ∀ p : ZMod M × ZMod M,
        (((discreteLaplacian M h).map Complex.ofReal) *ᵥ z) p =
          ((-(h ^ 2)⁻¹ : ℝ) : ℂ) *
            (((Matrix.periodicLaplacian2D M).map Complex.ofReal *ᵥ z) p) := fun p ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, discreteLaplacian_apply,
        Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum]
    rw [hsum]; congr 1
    have h2d : ((Matrix.periodicLaplacian2D M).map Complex.ofReal *ᵥ z) (i, j) =
        4 * z (i, j) - z (i, j + 1) - z (i, j - 1) - z (i + 1, j) - z (i - 1, j) := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply,
        Matrix.periodicLaplacian2D_apply, Complex.ofReal_add, Complex.ofReal_sub,
        apply_ite Complex.ofReal, Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_one,
        add_mul, Finset.sum_add_distrib]
      have hs1 : (∑ x : ZMod M, ∑ y : ZMod M,
          (if i = x then (if y = j then (2 : ℂ) else 0) - (if y = j + 1 then 1 else 0) -
            (if y = j - 1 then 1 else 0) else 0) * z (x, y)) =
          2 * z (i, j) - z (i, j + 1) - z (i, j - 1) := by
        rw [Finset.sum_comm]
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_mul,
          one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      have hs2 : (∑ x : ZMod M, ∑ y : ZMod M,
          (if j = y then (if x = i then (2 : ℂ) else 0) - (if x = i + 1 then 1 else 0) -
            (if x = i - 1 then 1 else 0) else 0) * z (x, y)) =
          2 * z (i, j) - z (i + 1, j) - z (i - 1, j) := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sub_mul,
          one_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      rw [hs1, hs2]; ring
    rw [h2d, Matrix.periodicLaplacian_map_ofReal_mulVec,
      Matrix.periodicLaplacian_map_ofReal_mulVec]; ring
  let g : ZMod M → ℂ := fun i ↦ 𝓕 (fun j ↦ z (i, j)) l
  have hinner : ∀ i : ZMod M,
      𝓕 (fun j ↦ (((discreteLaplacian M h).map Complex.ofReal) *ᵥ z) (i, j)) l =
        ((-(h ^ 2)⁻¹ : ℝ) : ℂ) *
          (((Matrix.periodicLaplacian M).map Complex.ofReal *ᵥ g) i +
            (Matrix.periodicLaplacianEig M l : ℂ) * g i) := by
    intro i
    have hfun : (fun j ↦ (((discreteLaplacian M h).map Complex.ofReal) *ᵥ z) (i, j)) =
        ((-(h ^ 2)⁻¹ : ℝ) : ℂ) •
          ((2 : ℂ) • (fun j ↦ z (i, j)) - (fun j ↦ z (i + 1, j)) - (fun j ↦ z (i - 1, j)) +
            ((Matrix.periodicLaplacian M).map Complex.ofReal *ᵥ fun j' ↦ z (i, j'))) := by
      ext j
      rw [hstencil, Matrix.periodicLaplacian_map_ofReal_mulVec]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    rw [hfun, map_smul, Pi.smul_apply, smul_eq_mul]; congr 1
    rw [map_add, map_sub, map_sub, map_smul,
      Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.dft_periodicLaplacian_map_mulVec, Matrix.periodicLaplacian_map_ofReal_mulVec]
  simp only [dft2D]
  have houter : (fun i ↦ 𝓕 (fun j ↦ (((discreteLaplacian M h).map Complex.ofReal) *ᵥ z) (i, j)) l) =
      ((-(h ^ 2)⁻¹ : ℝ) : ℂ) •
        ((Matrix.periodicLaplacian M).map Complex.ofReal *ᵥ g +
          (Matrix.periodicLaplacianEig M l : ℂ) • g) := by
    ext i; rw [hinner]; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [houter, ZMod.dft.map_smul, ZMod.dft.map_add, ZMod.dft.map_smul, Pi.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Matrix.dft_periodicLaplacian_map_mulVec,
    discreteLaplacianEig_eq_neg_inv_sq_mul, Matrix.periodicLaplacian2DEig_def]
  push_cast; ring

private lemma dft_stdAddChar_mul {M : ℕ} [NeZero M] (k : ZMod M) :
    𝓕 (fun i : ZMod M ↦ ZMod.stdAddChar (k * i)) =
      (Pi.single k (M : ℂ) : ZMod M → ℂ) := by
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have heq : (fun i : ZMod M ↦ ZMod.stdAddChar (k * i)) =
      𝓕⁻ (Pi.single k (M : ℂ) : ZMod M → ℂ) := by
    ext i
    rw [ZMod.invDFT_apply]
    have hsum : (∑ m : ZMod M, ZMod.stdAddChar (m * i) •
        (Pi.single k (M : ℂ) : ZMod M → ℂ) m) = ZMod.stdAddChar (k * i) * (M : ℂ) := by
      simp only [Pi.single_apply, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [hsum, smul_eq_mul, mul_comm (ZMod.stdAddChar _), inv_mul_cancel_left₀ hM]
  rw [heq, ZMod.dft.apply_symm_apply]

/-- Complex 2D Fourier eigenvector equation for `discreteLaplacian`:
`(Δ_h *ᵥ fourierMode2D M k l) = discreteLaplacianEig M h k l • fourierMode2D M k l`. -/
theorem discreteLaplacian_map_ofReal_mulVec_fourierMode2D (M : ℕ) [NeZero M] (h : ℝ)
    (k l : ZMod M) :
    ((discreteLaplacian M h).map Complex.ofReal) *ᵥ fourierMode2D M k l =
      (discreteLaplacianEig M h k l : ℂ) • fourierMode2D M k l := by
  let ek : ZMod M → ℂ := Pi.single k (M : ℂ)
  let el : ZMod M → ℂ := Pi.single l (M : ℂ)
  have hdft : ∀ k' l' : ZMod M, dft2D (fourierMode2D M k l) k' l' = ek k' * el l' := by
    intro k' l'
    simp only [dft2D, fourierMode2D_apply]
    have h1 : (fun i : ZMod M ↦ 𝓕 (fun j : ZMod M ↦
        ZMod.stdAddChar (k * i) * ZMod.stdAddChar (l * j)) l') =
        (el l') • fun i : ZMod M ↦ ZMod.stdAddChar (k * i) := by
      ext i
      have hmul : (fun j : ZMod M ↦ ZMod.stdAddChar (k * i) * ZMod.stdAddChar (l * j)) =
          ZMod.stdAddChar (k * i) • fun j : ZMod M ↦ ZMod.stdAddChar (l * j) := rfl
      rw [hmul, ZMod.dft.map_smul, dft_stdAddChar_mul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_comm]
    rw [h1, ZMod.dft.map_smul, dft_stdAddChar_mul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hdiff : ∀ k' l' : ZMod M,
      dft2D ((((discreteLaplacian M h).map Complex.ofReal) *ᵥ fourierMode2D M k l) -
        (discreteLaplacianEig M h k l : ℂ) • fourierMode2D M k l) k' l' = 0 := by
    intro k' l'
    have hsub : dft2D ((((discreteLaplacian M h).map Complex.ofReal) *ᵥ fourierMode2D M k l) -
        (discreteLaplacianEig M h k l : ℂ) • fourierMode2D M k l) k' l' =
        dft2D (((discreteLaplacian M h).map Complex.ofReal) *ᵥ fourierMode2D M k l) k' l' -
          dft2D ((discreteLaplacianEig M h k l : ℂ) • fourierMode2D M k l) k' l' := by
      simp only [dft2D, Pi.sub_apply]
      have hs : (fun i ↦ 𝓕 (fun j ↦
          (((discreteLaplacian M h).map Complex.ofReal) *ᵥ fourierMode2D M k l) (i, j) -
            ((discreteLaplacianEig M h k l : ℂ) • fourierMode2D M k l) (i, j)) l') =
          (fun i ↦ 𝓕 (fun j ↦
            (((discreteLaplacian M h).map Complex.ofReal) *ᵥ fourierMode2D M k l) (i, j)) l') -
          (fun i ↦ 𝓕 (fun j ↦
            ((discreteLaplacianEig M h k l : ℂ) • fourierMode2D M k l) (i, j)) l') :=
        funext fun i ↦ congrFun (map_sub 𝓕 _ _) l'
      rw [hs, map_sub, Pi.sub_apply]
    rw [hsub, dft2D_discreteLaplacian_map_mulVec, dft2D_smul, hdft]
    by_cases hk : k' = k <;> by_cases hl : l' = l
    · subst hk hl; ring
    · simp [el, Pi.single_eq_of_ne hl]
    · simp [ek, Pi.single_eq_of_ne hk]
    · simp [ek, Pi.single_eq_of_ne hk]
  exact sub_eq_zero.mp (dft2D_eq_zero_iff.mp hdiff)

/-- Exact real-spectrum characterization of `discreteLaplacian M h`:
`spectrum ℝ (discreteLaplacian M h)` coincides with the range of `discreteLaplacianEig M h`. -/
theorem spectrum_discreteLaplacian_eq (M : ℕ) [NeZero M] (h : ℝ) :
    spectrum ℝ (discreteLaplacian M h) =
      Set.range (fun p : ZMod M × ZMod M ↦ discreteLaplacianEig M h p.1 p.2) := by
  let hA := isHermitian_discreteLaplacian M h
  rw [hA.spectrum_real_eq_range_eigenvalues]
  ext μ
  constructor
  · rintro ⟨p, rfl⟩
    let v : ZMod M × ZMod M → ℝ := ⇑(hA.eigenvectorBasis p)
    have hv_ne : v ≠ 0 :=
      (WithLp.ofLp_eq_zero 2).ne.mpr (hA.eigenvectorBasis.orthonormal.ne_zero p)
    have hv_eig : discreteLaplacian M h *ᵥ v = (hA.eigenvalues p) • v :=
      hA.mulVec_eigenvectorBasis p
    let z : ZMod M × ZMod M → ℂ := fun q ↦ (v q : ℂ)
    have hz_ne : z ≠ 0 := fun hz ↦ hv_ne <| funext fun q ↦
      Complex.ofReal_eq_zero.mp (congrFun hz q)
    have hdft_ne : ¬ ∀ k l : ZMod M, dft2D z k l = 0 := mt dft2D_eq_zero_iff.mp hz_ne
    push Not at hdft_ne
    obtain ⟨k, l, hkl⟩ := hdft_ne
    have hmap : ((discreteLaplacian M h).map Complex.ofReal) *ᵥ z =
        ((hA.eigenvalues p : ℝ) : ℂ) • z := by
      ext q
      have hq := congrArg Complex.ofReal (congrFun hv_eig q)
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
        Complex.ofReal_mul, Pi.smul_apply, smul_eq_mul, z] using hq
    have heq : (discreteLaplacianEig M h k l : ℂ) * dft2D z k l =
        (hA.eigenvalues p : ℂ) * dft2D z k l := by
      rw [← dft2D_discreteLaplacian_map_mulVec, hmap, dft2D_smul]
    exact ⟨(k, l), Complex.ofReal_inj.mp (mul_right_cancel₀ hkl heq)⟩
  · rintro ⟨⟨k, l⟩, rfl⟩
    rw [← hA.spectrum_real_eq_range_eigenvalues, spectrum.mem_iff]
    rintro ⟨u, hu⟩
    let v : ZMod M × ZMod M → ℝ := fun q ↦ (fourierMode2D M k l q).re
    have hv0 : v (0, 0) = 1 := by simp [v, fourierMode2D_apply]
    have hv_eig : discreteLaplacian M h *ᵥ v = discreteLaplacianEig M h k l • v := by
      ext q
      have hq := congrArg Complex.re
        (congrFun (discreteLaplacian_map_ofReal_mulVec_fourierMode2D M h k l) q)
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.re_sum,
        Complex.re_ofReal_mul, Pi.smul_apply, smul_eq_mul, v] using hq
    have hsub0 : (algebraMap ℝ (Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ)
        (discreteLaplacianEig M h k l) - discreteLaplacian M h) *ᵥ v = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, hv_eig, sub_self]
    have hv_zero : v = 0 := by
      calc v = (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) *ᵥ v :=
            (Matrix.one_mulVec v).symm
        _ = (↑u⁻¹ * (algebraMap ℝ _ (discreteLaplacianEig M h k l) -
              discreteLaplacian M h)) *ᵥ v := by rw [← hu, Units.inv_mul]
        _ = ↑u⁻¹ *ᵥ ((algebraMap ℝ _ (discreteLaplacianEig M h k l) -
              discreteLaplacian M h) *ᵥ v) := (Matrix.mulVec_mulVec v _ _).symm
        _ = 0 := by rw [hsub0, Matrix.mulVec_zero]
    exact one_ne_zero (by rw [← hv0, hv_zero, Pi.zero_apply])

/-- Every Hermitian eigenvalue of `discreteLaplacian M h` is nonpositive. -/
theorem eigenvalues_discreteLaplacian_nonpos (M : ℕ) [NeZero M] (h : ℝ) (p : ZMod M × ZMod M) :
    (isHermitian_discreteLaplacian M h).eigenvalues p ≤ 0 := by
  have hmem := (isHermitian_discreteLaplacian M h).eigenvalues_mem_spectrum_real p
  rw [spectrum_discreteLaplacian_eq] at hmem
  obtain ⟨⟨k, l⟩, hkl⟩ := hmem
  exact hkl ▸ discreteLaplacianEig_nonpos M h k l

/-- Every Hermitian eigenvalue of `discreteLaplacian M h` satisfies
`-(8 / h ^ 2) ≤ λ`. -/
theorem neg_eight_div_sq_le_eigenvalues_discreteLaplacian (M : ℕ) [NeZero M] (h : ℝ)
    (p : ZMod M × ZMod M) :
    -(8 / h ^ 2) ≤ (isHermitian_discreteLaplacian M h).eigenvalues p := by
  have hmem := (isHermitian_discreteLaplacian M h).eigenvalues_mem_spectrum_real p
  rw [spectrum_discreteLaplacian_eq] at hmem
  obtain ⟨⟨k, l⟩, hkl⟩ := hmem
  exact hkl ▸ neg_eight_div_sq_le_discreteLaplacianEig M h k l

/-- Sharp `L²` operator-norm bound `‖discreteLaplacian M h‖ ≤ 8 / h ^ 2`. -/
theorem l2_opNorm_discreteLaplacian_le (M : ℕ) [NeZero M] (h : ℝ) :
    (open scoped Matrix.Norms.L2Operator in ‖discreteLaplacian M h‖) ≤ 8 / h ^ 2 := by
  open scoped Matrix.Norms.L2Operator in
  let hA := isHermitian_discreteLaplacian M h
  have hspec : ‖discreteLaplacian M h‖ = ‖hA.eigenvalues‖ := by
    conv_lhs => rw [hA.spectral_theorem]
    simp only [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, Matrix.l2_opNorm_diagonal, RCLike.ofReal_real_eq_id,
      Function.id_comp]
  rw [hspec]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨neg_eight_div_sq_le_eigenvalues_discreteLaplacian M h p,
    (eigenvalues_discreteLaplacian_nonpos M h p).trans (by positivity)⟩

end Spectrum2D

/-! ### 4. Matrix-Exponential `L∞` Contraction Bound -/

section MatrixExponentialBound

private lemma row_sum_exp_smul_discreteLaplacian (M : ℕ) [NeZero M] (h a : ℝ)
    (p : ZMod M × ZMod M) :
    ∑ q : ZMod M × ZMod M, NormedSpace.exp (a • discreteLaplacian M h) p q = 1 := by
  let A := discreteLaplacian M h
  let r : ℝ → ℝ := fun t ↦ ∑ q : ZMod M × ZMod M, NormedSpace.exp (t • A) p q
  have hr_deriv : ∀ t : ℝ, HasDerivAt r 0 t := by
    intro t
    have hd : HasDerivAt r (∑ q : ZMod M × ZMod M, (NormedSpace.exp (t • A) * A) p q) t :=
      HasDerivAt.fun_sum fun q _ ↦ Matrix.hasDerivAt_exp_smul_const_apply A t p q
    have hzero : ∑ q : ZMod M × ZMod M, (NormedSpace.exp (t • A) * A) p q = 0 := by
      simp_rw [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      have hrow : ∑ q : ZMod M × ZMod M, A s q = (A *ᵥ fun _ ↦ (1 : ℝ)) s := by
        simp only [Matrix.mulVec, dotProduct, mul_one]
      rw [hrow, discreteLaplacian_mulVec_const, Pi.zero_apply, mul_zero]
    rwa [hzero] at hd
  have hmono := monotone_of_deriv_nonneg (fun t ↦ (hr_deriv t).differentiableAt)
    (fun t ↦ by rw [(hr_deriv t).deriv])
  have hanti := antitone_of_deriv_nonpos (fun t ↦ (hr_deriv t).differentiableAt)
    (fun t ↦ by rw [(hr_deriv t).deriv])
  have hconst : r a = r 0 := by
    rcases le_total a 0 with hle | hge
    · exact le_antisymm (hmono hle) (hanti hle)
    · exact le_antisymm (hanti hge) (hmono hge)
  have hr0 : r 0 = 1 := by
    simp only [r, zero_smul, NormedSpace.exp_zero, Matrix.one_apply, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  exact hconst.trans hr0

/-- Exact induced `L∞` operator norm of `exp(a • discreteLaplacian M h - b • 1)` for `0 ≤ a`:
`‖exp(a • Δ_h - b • 1)‖_∞ = exp(-b)`. -/
theorem linfty_opNorm_exp_laplacian_sub_eq (M : ℕ) [NeZero M] (h : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) :
    (open scoped Matrix.Norms.Operator in
      ‖NormedSpace.exp (a • discreteLaplacian M h -
        b • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ))‖) = Real.exp (-b) := by
  open scoped Matrix.Norms.Operator in
  let A := discreteLaplacian M h
  have hsplit : a • A - b • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) =
      (-b) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ) + a • A := by
    rw [sub_eq_add_neg, neg_smul, add_comm]
  have hcomm : Commute ((-b) • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ)) (a • A) :=
    (Commute.one_left (a • A)).smul_left (-b)
  have hexp : NormedSpace.exp (a • A - b • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ)) =
      Real.exp (-b) • NormedSpace.exp (a • A) := by
    rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
      Matrix.one_mul]
  have hnn : (NormedSpace.exp (a • A)).IsEntrywiseNonneg :=
    (Matrix.isMetzler_iff_forall_exp_nonneg A).mp (isMetzler_discreteLaplacian M h) a ha
  have hnorm1 : ‖NormedSpace.exp (a • A)‖ = 1 := by
    rw [Matrix.linfty_opNorm_def]
    have hrow : ∀ p : ZMod M × ZMod M,
        (∑ q : ZMod M × ZMod M, ‖NormedSpace.exp (a • A) p q‖₊) = (1 : ℝ≥0) := by
      intro p
      ext; push_cast
      have hcongr : ∑ q : ZMod M × ZMod M, ‖NormedSpace.exp (a • A) p q‖ =
          ∑ q : ZMod M × ZMod M, NormedSpace.exp (a • A) p q :=
        Finset.sum_congr rfl fun q _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hnn p q)]
      rw [hcongr]
      exact row_sum_exp_smul_discreteLaplacian M h a p
    simp_rw [hrow]
    rw [Finset.sup_const Finset.univ_nonempty, NNReal.coe_one]
  rw [hexp, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-b)), hnorm1, mul_one]

/-- Induced `L∞` operator-norm bound `‖exp(a • discreteLaplacian M h - b • 1)‖_∞ ≤ exp(-b)` for
`0 ≤ a`. -/
theorem linfty_opNorm_exp_laplacian_sub_le (M : ℕ) [NeZero M] (h : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) :
    (open scoped Matrix.Norms.Operator in
      ‖NormedSpace.exp (a • discreteLaplacian M h -
        b • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ))‖) ≤ Real.exp (-b) :=
  (linfty_opNorm_exp_laplacian_sub_eq M h ha b).le

/-- Contraction semigroup bound: for `0 ≤ a` and `0 ≤ b`,
`‖exp(a • discreteLaplacian M h - b • 1)‖_∞ ≤ 1`. -/
theorem linfty_opNorm_exp_laplacian_sub_le_one (M : ℕ) [NeZero M] (h : ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (open scoped Matrix.Norms.Operator in
      ‖NormedSpace.exp (a • discreteLaplacian M h -
        b • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ))‖) ≤ 1 :=
  (linfty_opNorm_exp_laplacian_sub_le M h ha b).trans
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb))

/-- Vector `L∞` contraction bound for `exp(a • discreteLaplacian M h - b • 1) *ᵥ v` when `0 ≤ a`. -/
theorem discLinfNorm_exp_laplacian_sub_mulVec_le (M : ℕ) [NeZero M] (h : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (b : ℝ) (v : ZMod M × ZMod M → ℝ) :
    discLinfNorm (NormedSpace.exp (a • discreteLaplacian M h -
      b • (1 : Matrix (ZMod M × ZMod M) (ZMod M × ZMod M) ℝ)) *ᵥ v) ≤
      Real.exp (-b) * discLinfNorm v :=
  (discLinfNorm_mulVec_le_linftyOpNorm _ v).trans <|
    mul_le_mul_of_nonneg_right (linfty_opNorm_exp_laplacian_sub_le M h ha b) (discLinfNorm_nonneg v)

end MatrixExponentialBound

/-! ### 5. Discrete Energy, Semidiscrete Allen--Cahn Flow, MBP, and Bulk-Energy Bounds -/

section SemidiscreteAllenCahn

variable {M : ℕ} [NeZero M]

/-- The discrete bulk energy $E_{1h}(v) = \langle F(v), 1 \rangle$ on `ZMod M × ZMod M → ℝ`. -/
def bulkEnergy (h : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) : ℝ :=
  discInner h (fun p ↦ F (v p)) (fun _ ↦ 1)

theorem bulkEnergy_def (h : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    bulkEnergy h F v = discInner h (fun p ↦ F (v p)) (fun _ ↦ 1) := rfl

/-- Explicit grid-sum formula for `bulkEnergy`. -/
theorem bulkEnergy_eq_sum (h : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    bulkEnergy h F v = h ^ 2 * ∑ p : ZMod M × ZMod M, F (v p) := by
  simp only [bulkEnergy_def, discInner_def, mul_one]

/-- The spatially discretized Ginzburg--Landau energy functional
$E_h(v) = \frac{\varepsilon^2}{2} \|\nabla_h v\|^2 + \langle F(v), 1 \rangle$. -/
noncomputable def discEnergy (h ε : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) : ℝ :=
  (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h v) ^ 2 + bulkEnergy h F v

theorem discEnergy_def (h ε : ℝ) (F : ℝ → ℝ) (v : ZMod M × ZMod M → ℝ) :
    discEnergy h ε F v =
      (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h v) ^ 2 + bulkEnergy h F v := rfl

/-- Predicate stating that `u : ℝ → ZMod M × ZMod M → ℝ` solves the space-discrete Allen--Cahn ODE
$u_h'(t) = \varepsilon^2 \Delta_h u_h(t) + f(u_h(t))$ at every `t ∈ Set.Icc 0 T`. -/
def IsSemidiscreteSolutionOn (h ε : ℝ) (f : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t

theorem isSemidiscreteSolutionOn_def (h ε : ℝ) (f : ℝ → ℝ) (T : ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) :
    IsSemidiscreteSolutionOn h ε f T u ↔
      ∀ t ∈ Icc 0 T,
        HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t := Iff.rfl

@[grind =]
theorem isSemidiscreteSolutionOn_iff {h ε : ℝ} {f : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} :
    IsSemidiscreteSolutionOn h ε f T u ↔
      ∀ t ∈ Icc 0 T,
        HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t := Iff.rfl

/-- Predicate stating that `u : ℝ → ZMod M × ZMod M → ℝ` solves the space-discrete Allen--Cahn ODE
for all `t ≥ 0`. -/
def IsSemidiscreteSolution (h ε : ℝ) (f : ℝ → ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t

theorem isSemidiscreteSolution_def (h ε : ℝ) (f : ℝ → ℝ)
    (u : ℝ → ZMod M × ZMod M → ℝ) :
    IsSemidiscreteSolution h ε f u ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t := Iff.rfl

@[grind =]
theorem isSemidiscreteSolution_iff {h ε : ℝ} {f : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} :
    IsSemidiscreteSolution h ε f u ↔
      ∀ t : ℝ, 0 ≤ t →
        HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t := Iff.rfl

/-- Restriction of a global `[0, ∞)` semidiscrete solution to `[0, T]`. -/
theorem IsSemidiscreteSolution.on_Icc {h ε : ℝ} {f : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} (hu : IsSemidiscreteSolution h ε f u) (T : ℝ) :
    IsSemidiscreteSolutionOn h ε f T u := fun t ht ↦ hu t ht.1

/-- Time derivative of `bulkEnergy h F (u s)` along any differentiable grid trajectory `u` when
`F' = -f`: $\frac{d}{dt} E_{1h}(u(t)) = -\langle f(u(t)), u'(t) \rangle$. -/
theorem hasDerivAt_bulkEnergy (h : ℝ) {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (-f x) x)
    {u : ℝ → ZMod M × ZMod M → ℝ} {u' : ZMod M × ZMod M → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ bulkEnergy h F (u s)) (-discInner h (fun p ↦ f (u t p)) u') t := by
  have hsum : HasDerivAt (fun s ↦ ∑ p : ZMod M × ZMod M, F (u s p))
      (∑ p : ZMod M × ZMod M, -f (u t p) * u' p) t :=
    HasDerivAt.fun_sum fun p _ ↦ (hF (u t p)).comp t (hasDerivAt_pi.mp hu p)
  have hmul := hsum.const_mul (h ^ 2)
  have hfun : (fun s ↦ h ^ 2 * ∑ p : ZMod M × ZMod M, F (u s p)) =
      fun s ↦ bulkEnergy h F (u s) := funext fun s ↦ (bulkEnergy_eq_sum h F (u s)).symm
  have hval : h ^ 2 * ∑ p : ZMod M × ZMod M, -f (u t p) * u' p =
      -discInner h (fun p ↦ f (u t p)) u' := by
    simp only [discInner_def, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rwa [hfun, hval] at hmul

/-- Time derivative of `discEnergy h ε F (u s)` along any differentiable grid trajectory `u` for
`h ≠ 0` and `F' = -f`:
$\frac{d}{dt} E_h(u(t)) = -\langle \varepsilon^2 \Delta_h u(t) + f(u(t)), u'(t) \rangle$. -/
theorem hasDerivAt_discEnergy {h : ℝ} (hh : h ≠ 0) (ε : ℝ) {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x)
    {u : ℝ → ZMod M × ZMod M → ℝ} {u' : ZMod M × ZMod M → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ discEnergy h ε F (u s))
      (-discInner h (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) u') t := by
  let A := discreteLaplacian M h
  have hAu : ∀ p : ZMod M × ZMod M, HasDerivAt (fun s ↦ (A *ᵥ u s) p) ((A *ᵥ u') p) t := fun p ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum (u := Finset.univ) fun q _ ↦ (hasDerivAt_pi.mp hu q).const_mul (A p q)
  have hquad_sum : HasDerivAt (fun s ↦ ∑ p : ZMod M × ZMod M, u s p * (A *ᵥ u s) p)
      (∑ p : ZMod M × ZMod M, (u' p * (A *ᵥ u t) p + u t p * (A *ᵥ u') p)) t :=
    HasDerivAt.fun_sum fun p _ ↦ (hasDerivAt_pi.mp hu p).mul (hAu p)
  have hdir : HasDerivAt (fun s ↦ (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u s)) ^ 2)
      (-discInner h (ε ^ 2 • (A *ᵥ u t)) u') t := by
    have hfun_eq : (fun s ↦ (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u s)) ^ 2) =
        fun s ↦ -(ε ^ 2 / 2) * h ^ 2 * ∑ p : ZMod M × ZMod M, u s p * (A *ᵥ u s) p := by
      ext s
      have hsbp := discInner_self_discreteLaplacian hh (u s)
      rw [discInner_def] at hsbp
      change (ε ^ 2 / 2) * discVecL2Norm h (discreteGrad M h (u s)) ^ 2 =
        -(ε ^ 2 / 2) * h ^ 2 * ∑ p : ZMod M × ZMod M, u s p * (discreteLaplacian M h *ᵥ u s) p
      linear_combination (ε ^ 2 / 2) * hsbp
    have hd := hquad_sum.const_mul (-(ε ^ 2 / 2) * h ^ 2)
    have hval : -(ε ^ 2 / 2) * h ^ 2 *
        ∑ p : ZMod M × ZMod M, (u' p * (A *ᵥ u t) p + u t p * (A *ᵥ u') p) =
        -discInner h (ε ^ 2 • (A *ᵥ u t)) u' := by
      have hsplit : h ^ 2 * ∑ p : ZMod M × ZMod M, (u' p * (A *ᵥ u t) p + u t p * (A *ᵥ u') p) =
          discInner h u' (A *ᵥ u t) + discInner h (u t) (A *ᵥ u') := by
        simp only [discInner_def, Finset.sum_add_distrib, mul_add]
      calc -(ε ^ 2 / 2) * h ^ 2 *
            ∑ p : ZMod M × ZMod M, (u' p * (A *ᵥ u t) p + u t p * (A *ᵥ u') p)
          = -(ε ^ 2 / 2) * (discInner h u' (A *ᵥ u t) + discInner h (u t) (A *ᵥ u')) := by
            rw [← hsplit]; ring
        _ = -discInner h (ε ^ 2 • (A *ᵥ u t)) u' := by
            rw [discInner_discreteLaplacian_symm h (u t) u', discInner_comm h u' (A *ᵥ u t),
              discInner_smul_left]; ring
    rw [hfun_eq]; rwa [hval] at hd
  have htot := hdir.fun_add (hasDerivAt_bulkEnergy h hF hu)
  have hval_tot : -discInner h (ε ^ 2 • (A *ᵥ u t)) u' +
      -discInner h (fun p ↦ f (u t p)) u' =
      -discInner h (ε ^ 2 • (A *ᵥ u t) + fun p ↦ f (u t p)) u' := by
    rw [discInner_add_left]; ring
  simpa only [discEnergy_def, hval_tot] using htot

/-- Exact semidiscrete energy dissipation identity: along the space-discrete Allen--Cahn flow,
$\frac{d}{dt} E_h(u(t)) = -\|\varepsilon^2 \Delta_h u(t) + f(u(t))\|^2$. -/
theorem hasDerivAt_discEnergy_of_semidiscrete {h : ℝ} (hh : h ≠ 0) (ε : ℝ) {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) {u : ℝ → ZMod M × ZMod M → ℝ} {t : ℝ}
    (hu : HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t) :
    HasDerivAt (fun s ↦ discEnergy h ε F (u s))
      (-discL2Norm h (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) ^ 2) t := by
  simpa only [discL2Norm_sq] using hasDerivAt_discEnergy hh ε hF hu

/-- Nonpositivity of the time derivative of `discEnergy` along the space-discrete Allen--Cahn
flow. -/
theorem deriv_discEnergy_nonpos_of_semidiscrete {h : ℝ} (hh : h ≠ 0) (ε : ℝ) {F f : ℝ → ℝ}
    (hF : ∀ x, HasDerivAt F (-f x) x) {u : ℝ → ZMod M × ZMod M → ℝ} {t : ℝ}
    (hu : HasDerivAt u (ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) t) :
    deriv (fun s ↦ discEnergy h ε F (u s)) t ≤ 0 := by
  rw [(hasDerivAt_discEnergy_of_semidiscrete hh ε hF hu).deriv]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Monotone energy decay on `[0, T]` for any solution of `IsSemidiscreteSolutionOn`. -/
theorem discEnergy_le_of_isSemidiscreteSolutionOn {h : ℝ} (hh : h ≠ 0) {ε T : ℝ}
    {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (-f x) x)
    {u : ℝ → ZMod M × ZMod M → ℝ} (hu : IsSemidiscreteSolutionOn h ε f T u)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : t₁ ≤ t₂) :
    discEnergy h ε F (u t₂) ≤ discEnergy h ε F (u t₁) := by
  have hsub : Icc t₁ t₂ ⊆ Icc 0 T := fun s hs ↦ ⟨ht₁.1.trans hs.1, hs.2.trans ht₂.2⟩
  have hcont : ContinuousOn (fun s ↦ discEnergy h ε F (u s)) (Icc t₁ t₂) :=
    fun s hs ↦ (hasDerivAt_discEnergy_of_semidiscrete hh ε hF (hu s (hsub hs)))
      |>.continuousAt.continuousWithinAt
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t₂) hcont
    (fun s hs ↦ (hasDerivAt_discEnergy_of_semidiscrete hh ε hF
      (hu s (hsub (interior_subset hs)))).hasDerivWithinAt)
    (fun _ _ ↦ neg_nonpos.mpr (sq_nonneg _))
  exact hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle

/-- Monotone energy decay on `[0, ∞)` for any solution of `IsSemidiscreteSolution`. -/
theorem discEnergy_le_of_isSemidiscreteSolution {h : ℝ} (hh : h ≠ 0) {ε : ℝ}
    {F f : ℝ → ℝ} (hF : ∀ x, HasDerivAt F (-f x) x)
    {u : ℝ → ZMod M × ZMod M → ℝ} (hu : IsSemidiscreteSolution h ε f u)
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (hle : t₁ ≤ t₂) :
    discEnergy h ε F (u t₂) ≤ discEnergy h ε F (u t₁) :=
  discEnergy_le_of_isSemidiscreteSolutionOn hh hF (hu.on_Icc t₂) ⟨ht₁, hle⟩
    ⟨ht₁.trans hle, le_rfl⟩ hle

private lemma hasDerivAt_sq_max_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max s 0) ^ 2) (2 * max r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [max_eq_right hs.le]
    rw [max_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun δ : ℝ ↦ |δ|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun δ : ℝ ↦ |δ|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun δ : ℝ ↦ |δ|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : δ ≠ 0)
    simp only [zero_add, max_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmax_le : |max δ 0| ≤ |δ| := by
      rcases le_total δ 0 with h0 | h0
      · rw [max_eq_right h0, abs_zero]; exact abs_nonneg δ
      · rw [max_eq_left h0]
    calc |δ|⁻¹ * (|max δ 0| * |max δ 0|)
        ≤ |δ|⁻¹ * (|δ| * |δ|) := mul_le_mul_of_nonneg_left
            (mul_le_mul hmax_le hmax_le (abs_nonneg _) (abs_nonneg _))
            (inv_nonneg.mpr (abs_nonneg δ))
      _ = |δ| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hδ), one_mul]
  · have hev : (fun s : ℝ ↦ (max s 0) ^ 2) =ᶠ[𝓝 r] fun s : ℝ ↦ s ^ 2 := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [max_eq_left hs.le]
    rw [max_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq hev

private lemma sum_max_zero_mul_discreteLaplacian_nonpos (h : ℝ) (z : ZMod M × ZMod M → ℝ) :
    ∑ p : ZMod M × ZMod M, max (z p) 0 * (discreteLaplacian M h *ᵥ z) p ≤ 0 := by
  let w : ZMod M × ZMod M → ℝ := fun p ↦ max (z p) 0
  have hpt : ∀ p : ZMod M × ZMod M,
      w p * (discreteLaplacian M h *ᵥ z) p ≤ w p * (discreteLaplacian M h *ᵥ w) p := by
    rintro ⟨i, j⟩
    rcases le_or_gt (z (i, j)) 0 with hle | hgt
    · have hw0 : w (i, j) = 0 := max_eq_right hle
      rw [hw0, zero_mul, zero_mul]
    · have hwij : w (i, j) = z (i, j) := max_eq_left hgt.le
      have hlap : (discreteLaplacian M h *ᵥ z) (i, j) ≤ (discreteLaplacian M h *ᵥ w) (i, j) := by
        rw [discreteLaplacian_mulVec, discreteLaplacian_mulVec]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg h)
        linarith [le_max_left (z (i + 1, j)) 0, le_max_left (z (i - 1, j)) 0,
          le_max_left (z (i, j + 1)) 0, le_max_left (z (i, j - 1)) 0]
      exact mul_le_mul_of_nonneg_left hlap (le_max_right _ _)
  have hw_nonpos : ∑ p : ZMod M × ZMod M, w p * (discreteLaplacian M h *ᵥ w) p ≤ 0 := by
    change dotProduct w (discreteLaplacian M h *ᵥ w) ≤ 0
    rw [discreteLaplacian_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h1 : 0 ≤ (h ^ 2)⁻¹ := by positivity
    have h2 : 0 ≤ dotProduct w (Matrix.periodicLaplacian2D M *ᵥ w) := by
      rw [Matrix.dotProduct_periodicLaplacian2D_mulVec]
      exact Finset.sum_nonneg fun p _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  exact (Finset.sum_le_sum fun p _ ↦ hpt p).trans hw_nonpos

private lemma coord_le_of_isSemidiscreteSolutionOn {h ε β T : ℝ} {f : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} (hf : ContDiff ℝ 1 f) (hf_pos : f β ≤ 0)
    (hu : IsSemidiscreteSolutionOn h ε f T u) (hu0 : ∀ p, u 0 p ≤ β) :
    ∀ t ∈ Icc 0 T, ∀ p, u t p ≤ β := by
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    fun t ht ↦ (hu t ht).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hu_cont
  let R : ℝ := max |β| (max B 0)
  have hβ_mem : β ∈ Icc (-R) R := abs_le.mp (le_max_left _ _)
  have hu_mem : ∀ t ∈ Icc 0 T, ∀ p : ZMod M × ZMod M, u t p ∈ Icc (-R) R := fun t ht p ↦
    abs_le.mp <| (abs_apply_le_discLinfNorm (u t) p).trans <|
      (hB t ht).trans ((le_max_left B 0).trans (le_max_right _ _))
  obtain ⟨L₀, hL₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuous_deriv le_rfl).continuousOn
  let L : ℝ := max L₀ 0
  have hf_lip : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R, |f x - f y| ≤ L * |x - y| := by
    intro x hx y hy
    simpa only [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (s := Icc (-R) R)
      (fun z _ ↦ hf.differentiable one_ne_zero z)
      (fun z hz ↦ (hL₀ z hz).trans (le_max_left _ _)) (convex_Icc (-R) R) hy hx
  let E : ℝ → ℝ := fun t ↦ ∑ p : ZMod M × ZMod M, (max (u t p - β) 0) ^ 2
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivAt E
      (2 * ∑ p : ZMod M × ZMod M, max (u t p - β) 0 *
        (ε ^ 2 * (discreteLaplacian M h *ᵥ u t) p + f (u t p))) t := by
    intro t ht
    have hsum : HasDerivAt E (∑ p : ZMod M × ZMod M, 2 * max (u t p - β) 0 *
        (ε ^ 2 * (discreteLaplacian M h *ᵥ u t) p + f (u t p))) t :=
      HasDerivAt.fun_sum fun p _ ↦ by
        have hup : HasDerivAt (fun s ↦ u s p - β)
            (ε ^ 2 * (discreteLaplacian M h *ᵥ u t) p + f (u t p)) t := by
          simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
            (hasDerivAt_pi.mp (hu t ht) p).sub_const β
        exact (hasDerivAt_sq_max_zero (u t p - β)).comp t hup
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_cont : ContinuousOn E (Icc 0 T) :=
    fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun p _ ↦ by
    rw [max_eq_right (sub_nonpos.mpr (hu0 p)), zero_pow two_ne_zero]
  have hE_ineq : ∀ t ∈ Ioo 0 T, deriv E t ≤ (2 * L) * E t := by
    intro t ht
    have ht_cc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    rw [(hE_deriv t ht_cc).deriv]
    have hdiff : ∑ p : ZMod M × ZMod M,
        max (u t p - β) 0 * (ε ^ 2 * (discreteLaplacian M h *ᵥ u t) p) ≤ 0 := by
      have hshift : discreteLaplacian M h *ᵥ u t =
          discreteLaplacian M h *ᵥ fun q ↦ u t q - β := by
        have heq : (fun q ↦ u t q - β) = u t - fun _ ↦ β := rfl
        rw [heq, Matrix.mulVec_sub, discreteLaplacian_mulVec_const, sub_zero]
      have hpull : ∑ p : ZMod M × ZMod M,
          max (u t p - β) 0 * (ε ^ 2 * (discreteLaplacian M h *ᵥ u t) p) =
          ε ^ 2 * ∑ p : ZMod M × ZMod M,
            max (u t p - β) 0 * (discreteLaplacian M h *ᵥ fun q ↦ u t q - β) p := by
        rw [hshift, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [hpull]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε)
        (sum_max_zero_mul_discreteLaplacian_nonpos h fun q ↦ u t q - β)
    have hreact : ∑ p : ZMod M × ZMod M, max (u t p - β) 0 * f (u t p) ≤ L * E t := by
      calc ∑ p : ZMod M × ZMod M, max (u t p - β) 0 * f (u t p)
          ≤ ∑ p : ZMod M × ZMod M, L * (max (u t p - β) 0) ^ 2 := Finset.sum_le_sum fun p _ ↦ by
            rcases le_or_gt (u t p) β with hle | hgt
            · rw [max_eq_right (sub_nonpos.mpr hle), zero_mul, zero_pow two_ne_zero, mul_zero]
            · have hpos : 0 < u t p - β := sub_pos.mpr hgt
              rw [max_eq_left hpos.le]
              have hfb : (u t p - β) * f β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hpos.le hf_pos
              have hlip := hf_lip (u t p) (hu_mem t ht_cc p) β hβ_mem
              rw [abs_of_pos hpos] at hlip
              have hmul_le : (u t p - β) * (f (u t p) - f β) ≤
                  (u t p - β) * (L * (u t p - β)) :=
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans hlip) hpos.le
              nlinarith
        _ = L * E t := by rw [← Finset.mul_sum]
    have hsplit : ∑ p : ZMod M × ZMod M, max (u t p - β) 0 *
        (ε ^ 2 * (discreteLaplacian M h *ᵥ u t) p + f (u t p)) =
        (∑ p : ZMod M × ZMod M,
          max (u t p - β) 0 * (ε ^ 2 * (discreteLaplacian M h *ᵥ u t) p)) +
        ∑ p : ZMod M × ZMod M, max (u t p - β) 0 * f (u t p) := by
      simp only [mul_add, Finset.sum_add_distrib]
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t (Ioo_subset_Icc_self ht)).differentiableAt) hE0
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht p
  have hp0 : (max (u t p - β) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hE_zero ht) p (Finset.mem_univ p)
  have hle0 : u t p - β ≤ 0 := (le_max_left _ _).trans (sq_eq_zero_iff.mp hp0).le
  linarith

/-- **Semidiscrete maximum bound principle on `[0, T]`**: if `f` is `C¹` with `f β ≤ 0 ≤ f (-β)` and
`u` solves `IsSemidiscreteSolutionOn h ε f T u` with `discLinfNorm (u 0) ≤ β`, then
`discLinfNorm (u t) ≤ β` for every `t ∈ Set.Icc 0 T`. -/
theorem discLinfNorm_le_of_isSemidiscreteSolutionOn {h ε β T : ℝ} {f : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} (hf : ContDiff ℝ 1 f) (hf_pos : f β ≤ 0)
    (hf_neg : 0 ≤ f (-β)) (hu : IsSemidiscreteSolutionOn h ε f T u)
    (hu0 : discLinfNorm (u 0) ≤ β) :
    ∀ t ∈ Icc 0 T, discLinfNorm (u t) ≤ β := by
  have hβ_nn : 0 ≤ β := (discLinfNorm_nonneg (u 0)).trans hu0
  have hu_upper : ∀ t ∈ Icc 0 T, ∀ p, u t p ≤ β :=
    coord_le_of_isSemidiscreteSolutionOn hf hf_pos hu fun p ↦
      (le_abs_self _).trans ((abs_apply_le_discLinfNorm (u 0) p).trans hu0)
  let g : ℝ → ℝ := fun x ↦ -f (-x)
  have hg_diff : ContDiff ℝ 1 g := (hf.comp contDiff_neg).neg
  have hg_pos : g β ≤ 0 := neg_nonpos.mpr hf_neg
  have hneg_sol : IsSemidiscreteSolutionOn h ε g T (-u) := by
    intro t ht
    have hd := (hu t ht).neg
    have hrhs : -(ε ^ 2 • (discreteLaplacian M h *ᵥ u t) + fun p ↦ f (u t p)) =
        ε ^ 2 • (discreteLaplacian M h *ᵥ (-u) t) + fun p ↦ g ((-u) t p) := by
      ext p
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, Matrix.mulVec_neg, smul_neg,
        smul_eq_mul, neg_neg, g]
      ring
    rwa [hrhs] at hd
  have hu_lower : ∀ t ∈ Icc 0 T, ∀ p, (-u) t p ≤ β :=
    coord_le_of_isSemidiscreteSolutionOn hg_diff hg_pos hneg_sol fun p ↦
      (neg_le_abs _).trans ((abs_apply_le_discLinfNorm (u 0) p).trans hu0)
  intro t ht
  rw [discLinfNorm_le_iff hβ_nn]
  exact fun p ↦ abs_le.mpr ⟨neg_le.mp (hu_lower t ht p), hu_upper t ht p⟩

/-- **Semidiscrete maximum bound principle on `[0, ∞)`**: if `f` is `C¹` with `f β ≤ 0 ≤ f (-β)`
and `u` solves `IsSemidiscreteSolution h ε f u` with `discLinfNorm (u 0) ≤ β`, then
`discLinfNorm (u t) ≤ β` for every `t ≥ 0`. -/
theorem discLinfNorm_le_of_isSemidiscreteSolution {h ε β : ℝ} {f : ℝ → ℝ}
    {u : ℝ → ZMod M × ZMod M → ℝ} (hf : ContDiff ℝ 1 f) (hf_pos : f β ≤ 0)
    (hf_neg : 0 ≤ f (-β)) (hu : IsSemidiscreteSolution h ε f u)
    (hu0 : discLinfNorm (u 0) ≤ β) :
    ∀ t : ℝ, 0 ≤ t → discLinfNorm (u t) ≤ β :=
  fun t ht ↦ discLinfNorm_le_of_isSemidiscreteSolutionOn hf hf_pos hf_neg (hu.on_Icc t) hu0
    t ⟨ht, le_rfl⟩

/-- Uniform lower and upper bounds on the discrete bulk energy `bulkEnergy h F v` over the closed
`L∞`-ball `{v | discLinfNorm v ≤ β}` for any continuous potential `F`. -/
theorem exists_bulkEnergy_bounds (h β : ℝ) {F : ℝ → ℝ} (hF : Continuous F) :
    ∃ C_sub ≥ 0, ∃ C_sup ≥ 0,
      ∀ v : ZMod M × ZMod M → ℝ, discLinfNorm v ≤ β →
        -C_sub ≤ bulkEnergy h F v ∧ bulkEnergy h F v ≤ C_sup := by
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (-β) β) hF.continuousOn
  let C : ℝ := h ^ 2 * (M : ℝ) ^ 2 * max K 0
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, C, hC, fun v hv ↦ ?_⟩
  have hvp_mem : ∀ p : ZMod M × ZMod M, v p ∈ Icc (-β) β := fun p ↦
    abs_le.mp ((abs_apply_le_discLinfNorm v p).trans hv)
  have habs_sum : |bulkEnergy h F v| ≤ C := by
    rw [bulkEnergy_eq_sum, abs_mul, abs_of_nonneg (sq_nonneg h)]
    calc h ^ 2 * |∑ p : ZMod M × ZMod M, F (v p)|
        ≤ h ^ 2 * ∑ p : ZMod M × ZMod M, |F (v p)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg h)
      _ ≤ h ^ 2 * ∑ _p : ZMod M × ZMod M, max K 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ by
            simpa only [Real.norm_eq_abs] using (hK (v p) (hvp_mem p)).trans (le_max_left _ _))
            (sq_nonneg h)
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
          push_cast; ring
  exact abs_le.mp habs_sum

end SemidiscreteAllenCahn

end Papers.arxiv_2203_04532
