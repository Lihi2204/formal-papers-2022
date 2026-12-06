module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Doicu, Lei Zhao, Adrian Doicu, "A
   numerical analysis of planar central and balanced configurations in the (n+1)-body problem
   with a small mass", arXiv:2207.04413 (v1), https://arxiv.org/abs/2207.04413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.NBody.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Planar N-Body Potential Analyticity, Derivatives, and Identities

Real-analyticity, first and second Fréchet derivatives, structural Hessian identities, and
restricted $(n+1)$-body potential calculus on planar configuration space `PlanarConfig n` and
general real inner-product spaces.

## Main declarations

- `PlanarVec`, `PlanarConfig`, `rot90`, `rot90_apply`, `rot90_apply_zero`, `rot90_apply_one`,
  `rot90_sq`, `inner_rot90_self`, `inner_self_rot90`, `rot90_adjoint`, `rot90_inj`,
  `rot90_ne_zero_iff`, `rotConfig`, `newtonianPotential_rotConfig`, `diagMat2`,
  `diagMat2_toEuclideanLin_apply`: planar Euclidean carriers, quarter-turn rotation isometry,
  and $2 \times 2$ diagonal anisotropy matrices.
- `analyticAt_norm_sq`, `analyticAt_norm_rpow`, `analyticAt_inv_norm`, `analyticAt_inv_cube_smul`,
  `invCubeKernelFDeriv`, `hasFDerivAt_inv_cube_smul`, `inner_invCubeKernelFDeriv`,
  `invCubeKernelFDeriv_neg`, `invCubeKernelFDeriv_self`: real-analyticity and Fréchet calculus of
  inverse-norm kernels on arbitrary real inner-product spaces.
- `analyticAt_newtonianPotential`, `analyticOnNhd_newtonianPotential`, `analyticAt_newtonianGrad`,
  `analyticOnNhd_newtonianGrad`, `newtonianGradFDeriv`, `hasFDerivAt_newtonianGrad`,
  `massInnerCLM`, `newtonianHessianCLM`, `hasFDerivAt_fderiv_newtonianPotential`,
  `fderiv_fderiv_newtonianPotential_apply`: real-analyticity and first/second derivatives of
  `Dynamics.newtonianPotential` and `Dynamics.newtonianGrad` on the collision-free locus.
- `massInner_newtonianGradFDeriv_symm`, `newtonianHessianCLM_symm`, `newtonianGradFDeriv_const`,
  `newtonianGradFDeriv_self`, `newtonianGrad_rotConfig`, `newtonianGradFDeriv_rotConfig`,
  `sum_mass_inner_newtonianGrad_rot90`: Hessian symmetry, translation nullspace, Euler
  homogeneity, planar rotational equivariance, and Noether rotational force cancellation.
- `matInertiaOrigin`, `matMulConfig`, `analyticAt_matInertiaOrigin`,
  `hasFDerivAt_half_matInertiaOrigin`, `hasFDerivAt_matInertiaOrigin`,
  `hasFDerivAt_fderiv_half_matInertiaOrigin`, `restrictedPotential`, `restrictedGrad`,
  `restrictedHessianLin`, `analyticAt_restrictedPotential`, `analyticAt_restrictedPotential_right`,
  `hasGradientAt_restrictedPotential`, `analyticAt_restrictedGrad`,
  `analyticAt_restrictedGrad_right`, `hasFDerivAt_restrictedGrad`,
  `restrictedHessianLin_isSymm`, `hasFDerivAt_fderiv_restrictedPotential`: analyticity, gradient,
  and Hessian of the $\mathbf{S}$-weighted inertia form and the restricted $(n+1)$-body
  potential.

## Source correspondence

From `AlgorithmNmasZeroFinal.tex`:
- Section 2: planar carriers, Newtonian potential/gradient derivatives, symmetry, and
  rotational identities.
- Section 3: real-analyticity, gradient, and Hessian of the restricted $(n+1)$-body
  potential $V_{\mathbf{S}n}$ and the $\mathbf{S}$-weighted inertia quadratic form.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_04413

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Planar carriers, quarter-turn rotation, and diagonal matrices -/

section PlanarCarriers

/-- Planar Euclidean space $\mathbb{R}^2$. -/
abbrev PlanarVec := EuclideanSpace ℝ (Fin 2)

/-- Planar $n$-body configuration space $(\mathbb{R}^2)^n$. -/
abbrev PlanarConfig (n : ℕ) := Fin n → PlanarVec

/-- Counterclockwise $90^\circ$ rotation $(x, y) \mapsto (-y, x)$ on `PlanarVec` as a linear
isometry. -/
noncomputable def rot90 : PlanarVec →ₗᵢ[ℝ] PlanarVec where
  toLinearMap :=
    { toFun := fun v ↦ WithLp.toLp 2 ![-v 1, v 0]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp }
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_sq]
    ring

/-- Vector evaluation formula for `rot90`. -/
lemma rot90_apply (v : PlanarVec) : rot90 v = WithLp.toLp 2 ![-v 1, v 0] := by rfl

/-- First coordinate of `rot90 v` equals `-v 1`. -/
@[simp, grind =]
lemma rot90_apply_zero (v : PlanarVec) : rot90 v 0 = -v 1 := by rfl

/-- Second coordinate of `rot90 v` equals `v 0`. -/
@[simp, grind =]
lemma rot90_apply_one (v : PlanarVec) : rot90 v 1 = v 0 := by rfl

/-- Applying `rot90` twice negates the vector. -/
@[simp, grind =]
lemma rot90_sq (v : PlanarVec) : rot90 (rot90 v) = -v := by
  ext i
  fin_cases i <;> simp

/-- Every planar vector is orthogonal to its $90^\circ$ rotation. -/
@[simp, grind =]
lemma inner_rot90_self (v : PlanarVec) : ⟪rot90 v, v⟫_ℝ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, rot90_apply_zero, rot90_apply_one]
  ring

/-- Inner product of `v` with `rot90 v` vanishes identically. -/
@[simp, grind =]
lemma inner_self_rot90 (v : PlanarVec) : ⟪v, rot90 v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rot90_self]

/-- `rot90` is skew-adjoint with respect to the Euclidean inner product. -/
lemma rot90_adjoint (u v : PlanarVec) : ⟪rot90 u, v⟫_ℝ = -⟪u, rot90 v⟫_ℝ := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Fin.isValue, RCLike.inner_apply, conj_trivial,
    rot90_apply_zero, rot90_apply_one]
  ring

/-- Injectivity of `rot90`. -/
lemma rot90_inj : Function.Injective rot90 :=
  rot90.injective

/-- `rot90 v` is nonzero if and only if `v` is nonzero. -/
@[simp, grind =]
lemma rot90_ne_zero_iff (v : PlanarVec) : rot90 v ≠ 0 ↔ v ≠ 0 :=
  map_ne_zero_iff rot90 rot90_inj

/-- Diagonal $90^\circ$ rotation of an $n$-body planar configuration. -/
noncomputable def rotConfig {n : ℕ} (q : PlanarConfig n) : PlanarConfig n :=
  fun i ↦ rot90 (q i)

/-- Definitional equality for `rotConfig`. -/
lemma rotConfig_def {n : ℕ} (q : PlanarConfig n) :
    rotConfig q = fun i ↦ rot90 (q i) := by rfl

/-- Componentwise evaluation of `rotConfig`. -/
@[simp, grind =]
lemma rotConfig_apply {n : ℕ} (q : PlanarConfig n) (i : Fin n) :
    rotConfig q i = rot90 (q i) := by rfl

/-- Applying `rotConfig` twice negates a planar configuration. -/
@[simp, grind =]
lemma rotConfig_sq {n : ℕ} (q : PlanarConfig n) : rotConfig (rotConfig q) = -q := by
  ext i j
  simp

/-- Additivity of `rotConfig`. -/
@[simp, grind =]
lemma rotConfig_add {n : ℕ} (q₁ q₂ : PlanarConfig n) :
    rotConfig (q₁ + q₂) = rotConfig q₁ + rotConfig q₂ := by
  ext i j
  simp

/-- Subtractivity of `rotConfig`. -/
@[simp, grind =]
lemma rotConfig_sub {n : ℕ} (q₁ q₂ : PlanarConfig n) :
    rotConfig (q₁ - q₂) = rotConfig q₁ - rotConfig q₂ := by
  ext i j
  simp

/-- Scalar-multiplication equivariance of `rotConfig`. -/
@[simp, grind =]
lemma rotConfig_smul {n : ℕ} (c : ℝ) (q : PlanarConfig n) :
    rotConfig (c • q) = c • rotConfig q := by
  ext i j
  simp

/-- Injectivity of `rotConfig`. -/
lemma rotConfig_inj {n : ℕ} : Function.Injective (rotConfig (n := n)) :=
  fun _ _ h ↦ funext fun i ↦ rot90_inj (congr_fun h i)

/-- Diagonal $90^\circ$ rotation preserves collision-freeness. -/
@[grind =]
lemma isCollisionFree_rotConfig_iff {n : ℕ} {q : PlanarConfig n} :
    Dynamics.IsCollisionFree (rotConfig q) ↔ Dynamics.IsCollisionFree q :=
  Dynamics.isCollisionFree_comp_linearIsometry_iff rot90

/-- Diagonal $90^\circ$ rotation preserves `Dynamics.newtonianPotential`. -/
@[simp, grind =]
lemma newtonianPotential_rotConfig {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    Dynamics.newtonianPotential m (rotConfig q) = Dynamics.newtonianPotential m q :=
  Dynamics.newtonianPotential_comp_linearIsometry rot90 m q

/-- Every planar configuration is mass-orthogonal to its $90^\circ$ rotation. -/
@[simp, grind =]
lemma massInner_rotConfig_self {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n) :
    Dynamics.massInner m (rotConfig q) q = 0 := by
  simp [Dynamics.massInner_def]

/-- `rotConfig` is skew-adjoint with respect to `Dynamics.massInner`. -/
lemma massInner_rotConfig_adjoint {n : ℕ} (m : Fin n → ℝ) (u v : PlanarConfig n) :
    Dynamics.massInner m (rotConfig u) v = -Dynamics.massInner m u (rotConfig v) := by
  simp only [Dynamics.massInner_def, rotConfig_apply, rot90_adjoint, mul_neg,
    Finset.sum_neg_distrib]

/-- Diagonal $2 \times 2$ anisotropy matrix $\mathrm{diag}(\sigma_x, \sigma_y)$. -/
noncomputable def diagMat2 (σx σy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![σx, σy]

/-- Definitional equality for `diagMat2`. -/
lemma diagMat2_def (σx σy : ℝ) : diagMat2 σx σy = Matrix.diagonal ![σx, σy] := by rfl

/-- Every `diagMat2 σx σy` is symmetric. -/
@[simp]
lemma diagMat2_isSymm (σx σy : ℝ) : (diagMat2 σx σy).IsSymm := by
  rw [diagMat2_def]
  exact Matrix.isSymm_diagonal _

/-- `diagMat2 1 1` is the $2 \times 2$ identity matrix. -/
@[simp, grind =]
lemma diagMat2_one_one : diagMat2 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagMat2_def]

/-- Action of `(diagMat2 σx σy).toEuclideanLin` on `PlanarVec`. -/
lemma diagMat2_toEuclideanLin_apply (σx σy : ℝ) (v : PlanarVec) :
    (diagMat2 σx σy).toEuclideanLin v = WithLp.toLp 2 ![σx * v 0, σy * v 1] := by
  ext i
  fin_cases i <;> simp [diagMat2_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal]

/-- First coordinate of `(diagMat2 σx σy).toEuclideanLin v`. -/
@[simp, grind =]
lemma diagMat2_toEuclideanLin_zero (σx σy : ℝ) (v : PlanarVec) :
    (diagMat2 σx σy).toEuclideanLin v 0 = σx * v 0 := by
  simp [diagMat2_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Second coordinate of `(diagMat2 σx σy).toEuclideanLin v`. -/
@[simp, grind =]
lemma diagMat2_toEuclideanLin_one (σx σy : ℝ) (v : PlanarVec) :
    (diagMat2 σx σy).toEuclideanLin v 1 = σy * v 1 := by
  simp [diagMat2_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

/-- Quadratic bilinear evaluation of `diagMat2 σx σy` on `PlanarVec`. -/
lemma inner_diagMat2_toEuclideanLin (σx σy : ℝ) (u v : PlanarVec) :
    ⟪u, (diagMat2 σx σy).toEuclideanLin v⟫_ℝ = σx * u 0 * v 0 + σy * u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, diagMat2_toEuclideanLin_zero,
    diagMat2_toEuclideanLin_one]
  ring

private lemma isSymmetric_toEuclideanLin_of_isSymm {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) : S.toEuclideanLin.IsSymmetric := by
  refine Matrix.isSymmetric_toEuclideanLin_iff.mpr ?_
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hS.eq

private lemma inner_toEuclideanLin_comm {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (u v : PlanarVec) :
    ⟪u, S.toEuclideanLin v⟫_ℝ = ⟪S.toEuclideanLin u, v⟫_ℝ :=
  (isSymmetric_toEuclideanLin_of_isSymm hS u v).symm

end PlanarCarriers

/-! ### Inverse-norm analyticity and derivatives on inner-product spaces -/

section InvNormAnalytic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On any real inner-product space, `x ↦ ‖x‖ ^ 2` is real-analytic everywhere. -/
theorem analyticAt_norm_sq (x₀ : E) : AnalyticAt ℝ (fun x : E ↦ ‖x‖ ^ 2) x₀ := by
  have hbil : AnalyticAt ℝ (fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ) (x₀, x₀) :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).analyticAt_bilinear (x₀, x₀)
  exact (hbil.comp₂ analyticAt_id analyticAt_id).congr
    (.of_forall fun x ↦ real_inner_self_eq_norm_sq x)

/-- Away from the origin, every real power `x ↦ ‖x‖ ^ p` is real-analytic on any real
inner-product space. -/
theorem analyticAt_norm_rpow (p : ℝ) {x₀ : E} (hx₀ : x₀ ≠ 0) :
    AnalyticAt ℝ (fun x : E ↦ ‖x‖ ^ p) x₀ := by
  have hsq : 0 < ‖x₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx₀) 2
  have hlog : AnalyticAt ℝ (fun x : E ↦ Real.log (‖x‖ ^ 2)) x₀ :=
    (analyticAt_log hsq).comp (f := fun x : E ↦ ‖x‖ ^ 2) (analyticAt_norm_sq x₀)
  have hexp : AnalyticAt ℝ (fun x : E ↦ Real.exp ((p / 2) * Real.log (‖x‖ ^ 2))) x₀ :=
    analyticAt_rexp.comp (analyticAt_const.mul hlog)
  refine hexp.congr ?_
  filter_upwards [eventually_ne_nhds hx₀] with x hx
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Real.log_pow, Nat.cast_ofNat, Real.rpow_def_of_pos hxpos]
  congr 1
  ring

/-- Away from the origin, `x ↦ ‖x‖⁻¹` is real-analytic on any real inner-product space. -/
theorem analyticAt_inv_norm {x₀ : E} (hx₀ : x₀ ≠ 0) :
    AnalyticAt ℝ (fun x : E ↦ ‖x‖⁻¹) x₀ := by
  refine (analyticAt_norm_rpow (-1 : ℝ) hx₀).congr (.of_forall fun x ↦ ?_)
  exact Real.rpow_neg_one ‖x‖

/-- Away from the origin, `x ↦ (‖x‖ ^ 3)⁻¹ • x` is real-analytic on any real inner-product
space. -/
theorem analyticAt_inv_cube_smul {x₀ : E} (hx₀ : x₀ ≠ 0) :
    AnalyticAt ℝ (fun x : E ↦ (‖x‖ ^ 3)⁻¹ • x) x₀ := by
  refine (((analyticAt_inv_norm hx₀).pow 3).smul analyticAt_id).congr (.of_forall fun x ↦ ?_)
  simp [inv_pow]

/-- Fréchet derivative of the inverse-cube force kernel `y ↦ (‖y‖ ^ 3)⁻¹ • y` at `x`:
`v ↦ (‖x‖ ^ 3)⁻¹ • v - (3 * (‖x‖ ^ 5)⁻¹ * ⟪x, v⟫_ℝ) • x`. -/
noncomputable def invCubeKernelFDeriv (x : E) : E →L[ℝ] E :=
  (‖x‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E -
    (3 * (‖x‖ ^ 5)⁻¹) • (innerSL ℝ x).smulRight x

/-- Definitional equality for `invCubeKernelFDeriv`. -/
lemma invCubeKernelFDeriv_def (x : E) :
    invCubeKernelFDeriv x =
      (‖x‖ ^ 3)⁻¹ • ContinuousLinearMap.id ℝ E -
        (3 * (‖x‖ ^ 5)⁻¹) • (innerSL ℝ x).smulRight x := by rfl

/-- Evaluation formula for `invCubeKernelFDeriv`. -/
@[simp, grind =]
lemma invCubeKernelFDeriv_apply (x v : E) :
    invCubeKernelFDeriv x v =
      (‖x‖ ^ 3)⁻¹ • v - (3 * (‖x‖ ^ 5)⁻¹ * ⟪x, v⟫_ℝ) • x := by
  simp only [invCubeKernelFDeriv_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul]

/-- Fréchet differentiability of `y ↦ (‖y‖ ^ 3)⁻¹ • y` away from the origin. -/
theorem hasFDerivAt_inv_cube_smul {x : E} (hx : x ≠ 0) :
    HasFDerivAt (fun y : E ↦ (‖y‖ ^ 3)⁻¹ • y) (invCubeKernelFDeriv x) x := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrpow :
      HasFDerivAt (fun y : E ↦ ‖y‖ ^ (-3 : ℝ))
        ((-3 * ‖x‖ ^ (-5 : ℝ)) • innerSL ℝ x) x := by
    simpa [show (-3 : ℝ) - 2 = -5 by norm_num] using
      TauCeti.hasFDerivAt_norm_rpow_of_ne (-3 : ℝ) hx
  have hsmul := hrpow.smul (hasFDerivAt_id x)
  have hfn : (fun y : E ↦ ‖y‖ ^ (-3 : ℝ)) • (id : E → E) = fun y : E ↦ (‖y‖ ^ 3)⁻¹ • y := by
    funext y
    change ‖y‖ ^ (-3 : ℝ) • y = (‖y‖ ^ 3)⁻¹ • y
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg (norm_nonneg y),
      Real.rpow_natCast]
  rw [hfn] at hsmul
  refine hsmul.congr_fderiv ?_
  ext v
  have hr3 : ‖x‖ ^ (-3 : ℝ) = (‖x‖ ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnx.le, Real.rpow_natCast]
  have hr5 : ‖x‖ ^ (-5 : ℝ) = (‖x‖ ^ 5)⁻¹ := by
    rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hnx.le, Real.rpow_natCast]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, id_eq, smul_eq_mul,
    invCubeKernelFDeriv_apply, hr3, hr5]
  rw [show (-3 * (‖x‖ ^ 5)⁻¹ * ⟪x, v⟫_ℝ) = -(3 * (‖x‖ ^ 5)⁻¹ * ⟪x, v⟫_ℝ) by ring, neg_smul]
  abel

/-- `invCubeKernelFDeriv x` is symmetric with respect to the inner product. -/
theorem inner_invCubeKernelFDeriv (x u v : E) :
    ⟪invCubeKernelFDeriv x u, v⟫_ℝ = ⟪u, invCubeKernelFDeriv x v⟫_ℝ := by
  simp only [invCubeKernelFDeriv_apply, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm u x]
  ring

/-- `invCubeKernelFDeriv` is an even function of `x`. -/
@[simp, grind =]
theorem invCubeKernelFDeriv_neg (x : E) :
    invCubeKernelFDeriv (-x) = invCubeKernelFDeriv x := by
  ext v
  simp only [invCubeKernelFDeriv_apply, norm_neg, inner_neg_left, smul_neg, neg_smul,
    mul_neg, neg_neg]

/-- Euler homogeneity of `invCubeKernelFDeriv`: evaluating at `x` yields `-2` times the kernel. -/
theorem invCubeKernelFDeriv_self (x : E) :
    invCubeKernelFDeriv x x = (-2 : ℝ) • ((‖x‖ ^ 3)⁻¹ • x) := by
  by_cases hx : x = 0
  · subst hx
    simp
  have hnx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [invCubeKernelFDeriv_apply, real_inner_self_eq_norm_sq, smul_smul, ← sub_smul]
  congr 1
  field_simp [hnx]
  ring

end InvNormAnalytic

/-! ### Analyticity and first/second derivatives of Newtonian potential and gradient -/

section MassInnerCLM

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bundled continuous bilinear mass-inner-product operator on `Fin n → E`. -/
noncomputable def massInnerCLM {n : ℕ} (m : Fin n → ℝ) :
    (Fin n → E) →L[ℝ] ((Fin n → E) →L[ℝ] ℝ) :=
  ∑ i : Fin n,
    m i • (((ContinuousLinearMap.compL ℝ (Fin n → E) E ℝ).flip
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i)).comp
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i)))

/-- Definitional equality for `massInnerCLM`. -/
lemma massInnerCLM_def {n : ℕ} (m : Fin n → ℝ) :
    massInnerCLM E m = ∑ i : Fin n,
      m i • (((ContinuousLinearMap.compL ℝ (Fin n → E) E ℝ).flip
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i)).comp
        ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i))) := by rfl

/-- Evaluation of `massInnerCLM` equals `Dynamics.massInner`. -/
@[simp, grind =]
lemma massInnerCLM_apply {n : ℕ} (m : Fin n → ℝ) (u v : Fin n → E) :
    massInnerCLM E m u v = Dynamics.massInner m u v := by
  simp only [massInnerCLM, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul, Dynamics.massInner_def]

private lemma massInnerCLM_eq_massInnerSL {n : ℕ} (m : Fin n → ℝ) (u : Fin n → E) :
    massInnerCLM E m u = Dynamics.massInnerSL m u := by
  ext v
  simp only [massInnerCLM_apply, Dynamics.massInnerSL_apply]

end MassInnerCLM

/-- The collision-free configuration locus is open in `Fin n → E`. -/
theorem isOpen_isCollisionFree {n : ℕ} {E : Type*} [TopologicalSpace E] [T2Space E] :
    IsOpen {q : Fin n → E | Dynamics.IsCollisionFree q} := by
  have heq : {q : Fin n → E | Dynamics.IsCollisionFree q} =
      ⋂ (a : Fin n) (b : Fin n), {q : Fin n → E | a ≠ b → q a ≠ q b} := by
    ext q
    simp [Dynamics.isCollisionFree_iff]
  rw [heq]
  refine isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ ?_
  by_cases hab : a ≠ b
  · have hopen : IsOpen {q : Fin n → E | q a ≠ q b} :=
      (isClosed_eq (continuous_apply a) (continuous_apply b)).isOpen_compl
    simpa [hab] using hopen
  · simp [hab]

section NewtonianCalculus

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Newtonian self-potential is real-analytic at every collision-free configuration. -/
theorem analyticAt_newtonianPotential (m : Fin n → ℝ) {q : Fin n → E}
    (hq : Dynamics.IsCollisionFree q) :
    AnalyticAt ℝ (Dynamics.newtonianPotential m) q := by
  have hfun : (Dynamics.newtonianPotential m : (Fin n → E) → ℝ) =
      fun y : Fin n → E ↦ ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        (m p.1 * m p.2) * ‖y p.1 - y p.2‖⁻¹ := by
    funext y
    rw [Dynamics.newtonianPotential_def]
    exact Finset.sum_congr rfl fun p _ ↦ div_eq_mul_inv _ _
  rw [hfun]
  refine Finset.analyticAt_fun_sum _ fun p hp ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hsub : q p.1 - q p.2 ≠ 0 := hq.sub_ne_zero (ne_of_lt hp)
  let L : (Fin n → E) →L[ℝ] E :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) p.1 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) p.2
  have hterm : AnalyticAt ℝ (fun y : Fin n → E ↦ ‖y p.1 - y p.2‖⁻¹) q :=
    (analyticAt_inv_norm hsub).comp (f := ⇑L) (L.analyticAt q)
  exact analyticAt_const.mul hterm

/-- The Newtonian self-potential is real-analytic on the open collision-free locus. -/
theorem analyticOnNhd_newtonianPotential (m : Fin n → ℝ) :
    AnalyticOnNhd ℝ (Dynamics.newtonianPotential m)
      {q : Fin n → E | Dynamics.IsCollisionFree q} :=
  fun _ hq ↦ analyticAt_newtonianPotential m hq

/-- The Newtonian mass-metric gradient is real-analytic at every collision-free configuration. -/
theorem analyticAt_newtonianGrad (m : Fin n → ℝ) {q : Fin n → E}
    (hq : Dynamics.IsCollisionFree q) :
    AnalyticAt ℝ (Dynamics.newtonianGrad m) q := by
  have hfun : (Dynamics.newtonianGrad m : (Fin n → E) → Fin n → E) =
      fun (y : Fin n → E) (i : Fin n) ↦
        ∑ j ∈ Finset.univ.erase i, m j • ((‖y j - y i‖ ^ 3)⁻¹ • (y j - y i)) := by
    funext y i
    rw [Dynamics.newtonianGrad_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (y i) (y j), div_eq_mul_inv, mul_smul]
  rw [hfun]
  refine AnalyticAt.pi fun i ↦ Finset.analyticAt_fun_sum _ fun j hj ↦ ?_
  have hsub : q j - q i ≠ 0 := hq.sub_ne_zero (Finset.ne_of_mem_erase hj)
  let L : (Fin n → E) →L[ℝ] E :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i
  have hterm : AnalyticAt ℝ (fun y : Fin n → E ↦ (‖y j - y i‖ ^ 3)⁻¹ • (y j - y i)) q :=
    (analyticAt_inv_cube_smul hsub).comp (f := ⇑L) (L.analyticAt q)
  exact hterm.const_smul (c := m j)

/-- The Newtonian mass-metric gradient is real-analytic on the open collision-free locus. -/
theorem analyticOnNhd_newtonianGrad (m : Fin n → ℝ) :
    AnalyticOnNhd ℝ (Dynamics.newtonianGrad m)
      {q : Fin n → E | Dynamics.IsCollisionFree q} :=
  fun _ hq ↦ analyticAt_newtonianGrad m hq

/-- Fréchet derivative of `Dynamics.newtonianGrad m` at configuration `q`. -/
noncomputable def newtonianGradFDeriv (m : Fin n → ℝ) (q : Fin n → E) :
    (Fin n → E) →L[ℝ] (Fin n → E) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j ∈ Finset.univ.erase i,
      m j • (invCubeKernelFDeriv (q j - q i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i)

/-- Definitional equality for `newtonianGradFDeriv`. -/
lemma newtonianGradFDeriv_def (m : Fin n → ℝ) (q : Fin n → E) :
    newtonianGradFDeriv m q = ContinuousLinearMap.pi fun i ↦
      ∑ j ∈ Finset.univ.erase i,
        m j • (invCubeKernelFDeriv (q j - q i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i) := by rfl

/-- Componentwise evaluation of `newtonianGradFDeriv`. -/
@[simp, grind =]
lemma newtonianGradFDeriv_apply (m : Fin n → ℝ) (q v : Fin n → E) (i : Fin n) :
    newtonianGradFDeriv m q v i =
      ∑ j ∈ Finset.univ.erase i, m j • invCubeKernelFDeriv (q j - q i) (v j - v i) := by
  simp only [newtonianGradFDeriv, ContinuousLinearMap.pi_apply, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.proj_apply]

/-- Fréchet differentiability of `Dynamics.newtonianGrad m` at any collision-free
configuration. -/
theorem hasFDerivAt_newtonianGrad (m : Fin n → ℝ) {q : Fin n → E}
    (hq : Dynamics.IsCollisionFree q) :
    HasFDerivAt (Dynamics.newtonianGrad m) (newtonianGradFDeriv m q) q := by
  have hfun : (Dynamics.newtonianGrad m : (Fin n → E) → Fin n → E) =
      fun (y : Fin n → E) (i : Fin n) ↦
        ∑ j ∈ Finset.univ.erase i, m j • ((‖y j - y i‖ ^ 3)⁻¹ • (y j - y i)) := by
    funext y i
    rw [Dynamics.newtonianGrad_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_sub_rev (y i) (y j), div_eq_mul_inv, mul_smul]
  rw [hfun, newtonianGradFDeriv, hasFDerivAt_pi]
  intro i
  have hterm : ∀ j ∈ Finset.univ.erase i,
      HasFDerivAt (fun y : Fin n → E ↦ m j • ((‖y j - y i‖ ^ 3)⁻¹ • (y j - y i)))
        (m j • ((invCubeKernelFDeriv (q j - q i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j -
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i))) q := by
    intro j hj
    have hsub : q j - q i ≠ 0 := hq.sub_ne_zero (Finset.ne_of_mem_erase hj)
    exact ((hasFDerivAt_inv_cube_smul hsub).comp q
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) j -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ E) i).hasFDerivAt).const_smul
      (m j)
  exact HasFDerivAt.fun_sum hterm

/-- Hessian of `Dynamics.newtonianPotential m` at configuration `q` as a continuous bilinear
form `(Fin n → E) →L[ℝ] ((Fin n → E) →L[ℝ] ℝ)`. -/
noncomputable def newtonianHessianCLM (m : Fin n → ℝ) (q : Fin n → E) :
    (Fin n → E) →L[ℝ] ((Fin n → E) →L[ℝ] ℝ) :=
  (massInnerCLM E m).comp (newtonianGradFDeriv m q)

/-- Definitional equality for `newtonianHessianCLM`. -/
lemma newtonianHessianCLM_def (m : Fin n → ℝ) (q : Fin n → E) :
    newtonianHessianCLM m q = (massInnerCLM E m).comp (newtonianGradFDeriv m q) := by rfl

/-- Evaluation of `newtonianHessianCLM` in terms of `Dynamics.massInner` and
`newtonianGradFDeriv`. -/
@[simp, grind =]
lemma newtonianHessianCLM_apply (m : Fin n → ℝ) (q u v : Fin n → E) :
    newtonianHessianCLM m q u v = Dynamics.massInner m (newtonianGradFDeriv m q u) v := by
  simp only [newtonianHessianCLM_def, ContinuousLinearMap.comp_apply, massInnerCLM_apply]

/-- Second Fréchet differentiability of `Dynamics.newtonianPotential m` at any collision-free
configuration. -/
theorem hasFDerivAt_fderiv_newtonianPotential (m : Fin n → ℝ) {q : Fin n → E}
    (hq : Dynamics.IsCollisionFree q) :
    HasFDerivAt (fderiv ℝ (Dynamics.newtonianPotential m)) (newtonianHessianCLM m q) q := by
  have hev : fderiv ℝ (Dynamics.newtonianPotential m) =ᶠ[nhds q]
      fun y ↦ massInnerCLM E m (Dynamics.newtonianGrad m y) := by
    filter_upwards [isOpen_isCollisionFree.mem_nhds hq] with y hy
    rw [(Dynamics.hasFDerivAt_newtonianPotential m hy).fderiv, massInnerCLM_eq_massInnerSL]
  have hd : HasFDerivAt (fun y ↦ massInnerCLM E m (Dynamics.newtonianGrad m y))
      (newtonianHessianCLM m q) q :=
    (massInnerCLM E m).hasFDerivAt.comp q (hasFDerivAt_newtonianGrad m hq)
  exact hd.congr_of_eventuallyEq hev

/-- Evaluation formula for the second Fréchet derivative of `Dynamics.newtonianPotential m`. -/
theorem fderiv_fderiv_newtonianPotential_apply (m : Fin n → ℝ) {q : Fin n → E}
    (hq : Dynamics.IsCollisionFree q) (u v : Fin n → E) :
    fderiv ℝ (fderiv ℝ (Dynamics.newtonianPotential m)) q u v =
      newtonianHessianCLM m q u v := by
  rw [(hasFDerivAt_fderiv_newtonianPotential m hq).fderiv]

end NewtonianCalculus

/-! ### Structural identities of the Newtonian Hessian and planar rotations -/

section HessianIdentities

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sum_erase_swap {α : Type*} [DecidableEq α] (s : Finset α) (F : α → α → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, F j i = ∑ i ∈ s, ∑ j ∈ s.erase i, F i j := by
  have hL : ∑ i ∈ s, ∑ j ∈ s.erase i, F j i =
      ∑ i ∈ s, ∑ j ∈ s, if j = i then 0 else F j i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.filter_ne' s i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j = i <;> simp [h]
  have hR : ∑ i ∈ s, ∑ j ∈ s.erase i, F i j =
      ∑ i ∈ s, ∑ j ∈ s, if j = i then 0 else F i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.filter_ne' s i, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases h : j = i <;> simp [h]
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j <;> simp [h, eq_comm]

private lemma massInner_newtonianGradFDeriv_eq_half_sum (m : Fin n → ℝ) (q u v : Fin n → E) :
    Dynamics.massInner m (newtonianGradFDeriv m q u) v =
      -(1 / 2 : ℝ) * ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        m i * m j * ⟪invCubeKernelFDeriv (q j - q i) (u j - u i), v j - v i⟫_ℝ := by
  set F : Fin n → Fin n → ℝ :=
    fun i j ↦ m i * m j * ⟪invCubeKernelFDeriv (q j - q i) (u j - u i), v i⟫_ℝ
  have h1 : Dynamics.massInner m (newtonianGradFDeriv m q u) v =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j := by
    simp only [Dynamics.massInner_def, newtonianGradFDeriv_apply, sum_inner, real_inner_smul_left,
      Finset.mul_sum, F]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have h2 : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F j i =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j :=
    sum_erase_swap Finset.univ F
  have hsum : 2 * Dynamics.massInner m (newtonianGradFDeriv m q u) v =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (F i j + F j i) := by
    rw [two_mul, h1]
    nth_rw 2 [← h2]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
  have hpair : ∀ i : Fin n, ∀ j ∈ Finset.univ.erase i, F i j + F j i =
      -(m i * m j * ⟪invCubeKernelFDeriv (q j - q i) (u j - u i), v j - v i⟫_ℝ) := by
    intro i j _
    dsimp only [F]
    have hK : invCubeKernelFDeriv (q i - q j) = invCubeKernelFDeriv (q j - q i) := by
      rw [← neg_sub (q j) (q i), invCubeKernelFDeriv_neg]
    have hu : u i - u j = -(u j - u i) := (neg_sub (u j) (u i)).symm
    rw [hK, hu, map_neg, inner_neg_left, inner_sub_right]
    ring
  have h2eq : 2 * Dynamics.massInner m (newtonianGradFDeriv m q u) v =
      -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i,
        m i * m j * ⟪invCubeKernelFDeriv (q j - q i) (u j - u i), v j - v i⟫_ℝ) := by
    rw [hsum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ hpair i j hj
  linarith

/-- Self-adjointness of `newtonianGradFDeriv m q` with respect to `Dynamics.massInner m`. -/
theorem massInner_newtonianGradFDeriv_symm (m : Fin n → ℝ) (q u v : Fin n → E) :
    Dynamics.massInner m (newtonianGradFDeriv m q u) v =
      Dynamics.massInner m u (newtonianGradFDeriv m q v) := by
  rw [massInner_newtonianGradFDeriv_eq_half_sum, Dynamics.massInner_comm,
    massInner_newtonianGradFDeriv_eq_half_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_invCubeKernelFDeriv, real_inner_comm (u j - u i)]

/-- Symmetry of the Newtonian Hessian bilinear form `newtonianHessianCLM m q`. -/
theorem newtonianHessianCLM_symm (m : Fin n → ℝ) (q u v : Fin n → E) :
    newtonianHessianCLM m q u v = newtonianHessianCLM m q v u := by
  rw [newtonianHessianCLM_apply, newtonianHessianCLM_apply,
    massInner_newtonianGradFDeriv_symm, Dynamics.massInner_comm]

/-- Translation nullspace of `newtonianGradFDeriv`: every constant displacement lies in the
kernel. -/
@[simp]
theorem newtonianGradFDeriv_const (m : Fin n → ℝ) (q : Fin n → E) (c : E) :
    newtonianGradFDeriv m q (fun _ ↦ c) = 0 := by
  ext i
  simp only [newtonianGradFDeriv_apply, sub_self, map_zero, smul_zero, Finset.sum_const_zero,
    Pi.zero_apply]

/-- Euler homogeneity of `newtonianGradFDeriv`: at any collision-free configuration `q`,
`D(∇_M U)(q) q = -2 ∇_M U(q)`. -/
theorem newtonianGradFDeriv_self (m : Fin n → ℝ) {q : Fin n → E}
    (hq : Dynamics.IsCollisionFree q) :
    newtonianGradFDeriv m q q = (-2 : ℝ) • Dynamics.newtonianGrad m q := by
  have hcurve : HasDerivAt (fun t : ℝ ↦ t • q) q 1 := by
    convert (hasDerivAt_id (1 : ℝ)).smul_const q using 1
    · rfl
    · exact (one_smul ℝ q).symm
  have hL : HasDerivAt (fun t : ℝ ↦ Dynamics.newtonianGrad m (t • q))
      (newtonianGradFDeriv m q q) 1 := by
    have hgrad1 :
        HasFDerivAt (Dynamics.newtonianGrad m) (newtonianGradFDeriv m q) ((1 : ℝ) • q) := by
      simpa only [one_smul] using hasFDerivAt_newtonianGrad m hq
    exact hgrad1.comp_hasDerivAt 1 hcurve
  have hev : (fun t : ℝ ↦ Dynamics.newtonianGrad m (t • q)) =ᶠ[nhds (1 : ℝ)]
      fun t : ℝ ↦ (t ^ 2)⁻¹ • Dynamics.newtonianGrad m q := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    exact Dynamics.newtonianGrad_smul ht m q
  have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹) (-2 : ℝ) 1 := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) 2 1 := by
      simpa using (hasDerivAt_pow 2 (1 : ℝ))
    convert hsq.inv (by norm_num) using 1
    norm_num
  have hR : HasDerivAt (fun t : ℝ ↦ (t ^ 2)⁻¹ • Dynamics.newtonianGrad m q)
      ((-2 : ℝ) • Dynamics.newtonianGrad m q) 1 := by
    convert hpow.smul_const (Dynamics.newtonianGrad m q) using 1
  exact (hL.congr_of_eventuallyEq hev.symm).unique hR

/-! #### Planar rotation equivariance and Noether rotational cancellation -/

/-- Planar rotation by angle `θ` as a linear isometry of `PlanarVec`. -/
private noncomputable def rotAngle (θ : ℝ) : PlanarVec →ₗᵢ[ℝ] PlanarVec where
  toLinearMap :=
    { toFun := fun v ↦
        WithLp.toLp 2 ![Real.cos θ * v 0 - Real.sin θ * v 1,
          Real.sin θ * v 0 + Real.cos θ * v 1]
      map_add' := fun u v ↦ by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp <;> ring }
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [hcs, one_mul]

private lemma rotAngle_zero (v : PlanarVec) : rotAngle 0 v = v := by
  ext i
  fin_cases i <;> simp [rotAngle]

private lemma hasDerivAt_rotAngle (v : PlanarVec) :
    HasDerivAt (fun θ ↦ rotAngle θ v) (rot90 v) 0 := by
  let φ : ℝ → Fin 2 → ℝ := fun θ ↦
    ![Real.cos θ * v 0 - Real.sin θ * v 1, Real.sin θ * v 0 + Real.cos θ * v 1]
  have hφ : HasDerivAt φ ![-v 1, v 0] 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · convert ((Real.hasDerivAt_cos 0).mul_const (v 0)).sub
        ((Real.hasDerivAt_sin 0).mul_const (v 1)) using 1
      · funext x; rfl
      · simp
    · convert ((Real.hasDerivAt_sin 0).mul_const (v 0)).add
        ((Real.hasDerivAt_cos 0).mul_const (v 1)) using 1
      · funext x; rfl
      · simp
  have hcomp : HasDerivAt (fun θ ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm (φ θ))
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v 1, v 0]) 0 :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
      0 hφ
  refine (hcomp.congr_of_eventuallyEq (.of_forall fun θ ↦ ?_)).congr_deriv ?_
  · ext i
    fin_cases i <;> simp [rotAngle, φ]
  · ext i
    fin_cases i <;> simp [rot90_apply_zero, rot90_apply_one]

/-- Equivariance of `Dynamics.newtonianGrad` under diagonal $90^\circ$ rotation `rotConfig`. -/
theorem newtonianGrad_rotConfig (m : Fin n → ℝ) (q : PlanarConfig n) :
    Dynamics.newtonianGrad m (rotConfig q) = rotConfig (Dynamics.newtonianGrad m q) :=
  Dynamics.newtonianGrad_comp_linearIsometry rot90 m q

/-- Infinitesimal rotational equivariance: at any collision-free planar configuration `q`,
`D(∇_M U)(q) (rotConfig q) = rotConfig (∇_M U(q))`. -/
theorem newtonianGradFDeriv_rotConfig (m : Fin n → ℝ) {q : PlanarConfig n}
    (hq : Dynamics.IsCollisionFree q) :
    newtonianGradFDeriv m q (rotConfig q) = rotConfig (Dynamics.newtonianGrad m q) := by
  have hcurve : HasDerivAt (fun θ : ℝ ↦ fun i ↦ rotAngle θ (q i)) (rotConfig q) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_rotAngle (q i)
  have h0 : (fun i ↦ rotAngle 0 (q i)) = q := funext fun i ↦ rotAngle_zero (q i)
  have hgrad0 : HasFDerivAt (Dynamics.newtonianGrad m) (newtonianGradFDeriv m q)
      (fun i ↦ rotAngle 0 (q i)) := by
    simpa only [h0] using hasFDerivAt_newtonianGrad m hq
  have hL : HasDerivAt (fun θ : ℝ ↦ Dynamics.newtonianGrad m (fun i ↦ rotAngle θ (q i)))
      (newtonianGradFDeriv m q (rotConfig q)) 0 :=
    hgrad0.comp_hasDerivAt 0 hcurve
  have heq : (fun θ : ℝ ↦ Dynamics.newtonianGrad m (fun i ↦ rotAngle θ (q i))) =
      fun θ : ℝ ↦ fun i ↦ rotAngle θ (Dynamics.newtonianGrad m q i) := by
    funext θ
    exact Dynamics.newtonianGrad_comp_linearIsometry (rotAngle θ) m q
  have hR : HasDerivAt (fun θ : ℝ ↦ fun i ↦ rotAngle θ (Dynamics.newtonianGrad m q i))
      (rotConfig (Dynamics.newtonianGrad m q)) 0 :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_rotAngle (Dynamics.newtonianGrad m q i)
  rw [heq] at hL
  exact hL.unique hR

/-- Noether rotational force cancellation: the angular moment of Newtonian forces vanishes
identically for every planar configuration. -/
theorem sum_mass_inner_newtonianGrad_rot90 (m : Fin n → ℝ) (q : PlanarConfig n) :
    ∑ i, m i * ⟪Dynamics.newtonianGrad m q i, rot90 (q i)⟫_ℝ = 0 := by
  set F : Fin n → Fin n → ℝ :=
    fun i j ↦ (m i * m j / ‖q i - q j‖ ^ 3) * ⟪q j - q i, rot90 (q i)⟫_ℝ
  have hrew : (∑ i, m i * ⟪Dynamics.newtonianGrad m q i, rot90 (q i)⟫_ℝ) =
      ∑ i, ∑ j ∈ Finset.univ.erase i, F i j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Dynamics.newtonianGrad_apply, sum_inner, real_inner_smul_left, Finset.mul_sum, F]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F j i =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, F i j :=
    sum_erase_swap Finset.univ F
  have htwice : 2 * (∑ i, m i * ⟪Dynamics.newtonianGrad m q i, rot90 (q i)⟫_ℝ) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, (F i j + F j i) := by
    rw [two_mul, hrew]
    nth_rw 2 [← hswap]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm
  have hpair : ∀ i j : Fin n, F i j + F j i = 0 := by
    intro i j
    dsimp only [F]
    rw [norm_sub_rev (q j) (q i)]
    have hdiff : ⟪q j - q i, rot90 (q i)⟫_ℝ + ⟪q i - q j, rot90 (q j)⟫_ℝ = 0 := by
      have hneg : q i - q j = -(q j - q i) := (neg_sub (q j) (q i)).symm
      rw [hneg, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right, ← map_sub,
        show q i - q j = -(q j - q i) from hneg, map_neg, inner_neg_right,
        inner_self_rot90, neg_zero]
    calc (m i * m j / ‖q i - q j‖ ^ 3) * ⟪q j - q i, rot90 (q i)⟫_ℝ +
          (m j * m i / ‖q i - q j‖ ^ 3) * ⟪q i - q j, rot90 (q j)⟫_ℝ
        = (m i * m j / ‖q i - q j‖ ^ 3) *
            (⟪q j - q i, rot90 (q i)⟫_ℝ + ⟪q i - q j, rot90 (q j)⟫_ℝ) := by ring
      _ = 0 := by rw [hdiff, mul_zero]
  have hzero : 2 * (∑ i, m i * ⟪Dynamics.newtonianGrad m q i, rot90 (q i)⟫_ℝ) = 0 := by
    rw [htwice]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ hpair i j
  linarith

/-- Mass-inner-product formulation of Noether rotational force cancellation. -/
theorem massInner_newtonianGrad_rotConfig (m : Fin n → ℝ) (q : PlanarConfig n) :
    Dynamics.massInner m (Dynamics.newtonianGrad m q) (rotConfig q) = 0 := by
  simpa [Dynamics.massInner_def, rotConfig_apply] using sum_mass_inner_newtonianGrad_rot90 m q

end HessianIdentities

/-! ### Anisotropic inertia form and restricted (n+1)-body potential calculus -/

section RestrictedCalculus

variable {n : ℕ}

/-- $\mathbf{S}$-weighted moment of inertia about the origin
$I_{\mathbf{S}}^{(0)}(m, q) = \sum_i m_i \langle q_i, \mathbf{S} q_i \rangle$. -/
noncomputable def matInertiaOrigin (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) : ℝ :=
  ∑ i, m i * ⟪q i, S.toEuclideanLin (q i)⟫_ℝ

/-- Definitional equality for `matInertiaOrigin`. -/
lemma matInertiaOrigin_def (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) :
    matInertiaOrigin S m q = ∑ i, m i * ⟪q i, S.toEuclideanLin (q i)⟫_ℝ := by rfl

/-- Diagonal matrix action `q ↦ (fun i ↦ S q_i)` on planar configurations as a continuous
linear map. -/
noncomputable def matMulConfig (S : Matrix (Fin 2) (Fin 2) ℝ) :
    PlanarConfig n →L[ℝ] PlanarConfig n :=
  ContinuousLinearMap.pi fun i ↦
    (LinearMap.toContinuousLinearMap S.toEuclideanLin).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i)

/-- Definitional equality for `matMulConfig`. -/
lemma matMulConfig_def (S : Matrix (Fin 2) (Fin 2) ℝ) :
    matMulConfig (n := n) S = ContinuousLinearMap.pi fun i ↦
      (LinearMap.toContinuousLinearMap S.toEuclideanLin).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i) := by rfl

/-- Componentwise evaluation of `matMulConfig`. -/
@[simp, grind =]
lemma matMulConfig_apply (S : Matrix (Fin 2) (Fin 2) ℝ) (q : PlanarConfig n) (i : Fin n) :
    matMulConfig S q i = S.toEuclideanLin (q i) := by
  simp [matMulConfig]

/-- Real-analyticity of the single-body quadratic form `v ↦ ⟪v, S v⟫_ℝ`. -/
private theorem analyticAt_inner_toEuclideanLin (S : Matrix (Fin 2) (Fin 2) ℝ) (v₀ : PlanarVec) :
    AnalyticAt ℝ (fun v : PlanarVec ↦ ⟪v, S.toEuclideanLin v⟫_ℝ) v₀ := by
  have hbil : AnalyticAt ℝ (fun p : PlanarVec × PlanarVec ↦ ⟪p.1, p.2⟫_ℝ)
      (v₀, S.toEuclideanLin v₀) :=
    (innerSL ℝ : PlanarVec →L[ℝ] PlanarVec →L[ℝ] ℝ).analyticAt_bilinear
      (v₀, S.toEuclideanLin v₀)
  exact hbil.comp₂ analyticAt_id
    ((LinearMap.toContinuousLinearMap S.toEuclideanLin).analyticAt v₀)

/-- Real-analyticity of `matInertiaOrigin S m` everywhere on `PlanarConfig n`. -/
theorem analyticAt_matInertiaOrigin (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) :
    AnalyticAt ℝ (matInertiaOrigin S m) q := by
  rw [show matInertiaOrigin S m =
      fun x : PlanarConfig n ↦ ∑ i, m i * ⟪x i, S.toEuclideanLin (x i)⟫_ℝ from rfl]
  refine Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul ?_
  let pr : PlanarConfig n →L[ℝ] PlanarVec :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i
  exact (analyticAt_inner_toEuclideanLin S (q i)).comp (f := ⇑pr) (pr.analyticAt q)

private lemma hasFDerivAt_half_inner_toEuclideanLin {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.IsSymm) (v₀ : PlanarVec) :
    HasFDerivAt (fun v : PlanarVec ↦ (1 / 2 : ℝ) * ⟪v, S.toEuclideanLin v⟫_ℝ)
      (innerSL ℝ (S.toEuclideanLin v₀)) v₀ := by
  have hS_lin : HasFDerivAt (fun v : PlanarVec ↦ S.toEuclideanLin v)
      (LinearMap.toContinuousLinearMap S.toEuclideanLin) v₀ :=
    (LinearMap.toContinuousLinearMap S.toEuclideanLin).hasFDerivAt
  have hquad := ((hasFDerivAt_id v₀).inner ℝ hS_lin).const_mul (1 / 2 : ℝ)
  refine hquad.congr_fderiv ?_
  ext w
  simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul, innerSL_apply_apply, id_eq]
  rw [inner_toEuclideanLin_comm hS v₀ w, real_inner_comm w (S.toEuclideanLin v₀)]
  ring

/-- Fréchet derivative of the $\mathbf{S}$-weighted inertia potential
`(1 / 2) * matInertiaOrigin S m` for symmetric `S`. -/
theorem hasFDerivAt_half_matInertiaOrigin {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    HasFDerivAt (fun x : PlanarConfig n ↦ (1 / 2 : ℝ) * matInertiaOrigin S m x)
      (Dynamics.massInnerSL m (matMulConfig S q)) q := by
  have hfun : (fun x : PlanarConfig n ↦ (1 / 2 : ℝ) * matInertiaOrigin S m x) =
      fun x : PlanarConfig n ↦ ∑ i, m i * ((1 / 2 : ℝ) * ⟪x i, S.toEuclideanLin (x i)⟫_ℝ) := by
    funext x
    rw [matInertiaOrigin_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun]
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun x : PlanarConfig n ↦ m i * ((1 / 2 : ℝ) * ⟪x i, S.toEuclideanLin (x i)⟫_ℝ))
        (m i • ((innerSL ℝ (S.toEuclideanLin (q i))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i))) q := by
    intro i
    let pr : PlanarConfig n →L[ℝ] PlanarVec :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i
    simpa only [Function.comp_def, pr, ContinuousLinearMap.proj_apply] using
      ((hasFDerivAt_half_inner_toEuclideanLin hS (q i)).comp q pr.hasFDerivAt).const_mul (m i)
  refine (HasFDerivAt.fun_sum fun i _ ↦ hterm i).congr_fderiv ?_
  ext δq
  simp [Dynamics.massInnerSL_apply, Dynamics.massInner_def]

/-- Fréchet derivative of `matInertiaOrigin S m` for symmetric `S`. -/
theorem hasFDerivAt_matInertiaOrigin {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    HasFDerivAt (matInertiaOrigin S m) (2 • Dynamics.massInnerSL m (matMulConfig S q)) q := by
  have heq : matInertiaOrigin S m =
      fun x : PlanarConfig n ↦ 2 * ((1 / 2 : ℝ) * matInertiaOrigin S m x) := by
    funext x
    ring
  rw [heq]
  simpa [two_smul] using (hasFDerivAt_half_matInertiaOrigin hS m q).const_mul (2 : ℝ)

/-- Second Fréchet derivative of `(1 / 2) * matInertiaOrigin S m` for symmetric `S`. -/
theorem hasFDerivAt_fderiv_half_matInertiaOrigin {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) :
    HasFDerivAt (fderiv ℝ (fun x : PlanarConfig n ↦ (1 / 2 : ℝ) * matInertiaOrigin S m x))
      ((massInnerCLM PlanarVec m).comp (matMulConfig S)) q := by
  have heq : fderiv ℝ (fun x : PlanarConfig n ↦ (1 / 2 : ℝ) * matInertiaOrigin S m x) =
      fun x ↦ massInnerCLM PlanarVec m (matMulConfig S x) := by
    funext x
    rw [(hasFDerivAt_half_matInertiaOrigin hS m x).fderiv, massInnerCLM_eq_massInnerSL]
  rw [heq]
  exact (massInnerCLM PlanarVec m).hasFDerivAt.comp q (matMulConfig S).hasFDerivAt

/-- Restricted $(n+1)$-body potential $V_{\mathbf{S}n}(m, q, q_{n+1})$ for primary positions `q`
and infinitesimal-mass particle position `qNext`. -/
noncomputable def restrictedPotential (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : ℝ :=
  (∑ j, m j / ‖q j - qNext‖) +
    (1 / 2) * Dynamics.newtonianPotential m q * ⟪qNext, S.toEuclideanLin qNext⟫_ℝ

/-- Definitional equality for `restrictedPotential`. -/
lemma restrictedPotential_def (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) :
    restrictedPotential S m q qNext =
      (∑ j, m j / ‖q j - qNext‖) +
        (1 / 2) * Dynamics.newtonianPotential m q * ⟪qNext, S.toEuclideanLin qNext⟫_ℝ := by rfl

/-- Gradient $\nabla_{q_{n+1}} V_{\mathbf{S}n}(m, q, q_{n+1})$ of the restricted $(n+1)$-body
potential with respect to the infinitesimal-mass position `qNext`. -/
noncomputable def restrictedGrad (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : PlanarVec :=
  (∑ j, (m j / ‖q j - qNext‖ ^ 3) • (q j - qNext)) +
    Dynamics.newtonianPotential m q • S.toEuclideanLin qNext

/-- Definitional equality for `restrictedGrad`. -/
lemma restrictedGrad_def (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) :
    restrictedGrad S m q qNext =
      (∑ j, (m j / ‖q j - qNext‖ ^ 3) • (q j - qNext)) +
        Dynamics.newtonianPotential m q • S.toEuclideanLin qNext := by rfl

/-- Linear operator $D^2_{q_{n+1}} V_{\mathbf{S}n}(m, q, q_{n+1})$ representing the Hessian of
the restricted $(n+1)$-body potential with respect to `qNext`. -/
noncomputable def restrictedHessianLin (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) : PlanarVec →L[ℝ] PlanarVec :=
  -(∑ j, m j • invCubeKernelFDeriv (q j - qNext)) +
    Dynamics.newtonianPotential m q • LinearMap.toContinuousLinearMap S.toEuclideanLin

/-- Definitional equality for `restrictedHessianLin`. -/
lemma restrictedHessianLin_def (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext : PlanarVec) :
    restrictedHessianLin S m q qNext =
      -(∑ j, m j • invCubeKernelFDeriv (q j - qNext)) +
        Dynamics.newtonianPotential m q • LinearMap.toContinuousLinearMap S.toEuclideanLin := by rfl

/-- Evaluation formula for `restrictedHessianLin`. -/
@[simp, grind =]
lemma restrictedHessianLin_apply (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) (qNext v : PlanarVec) :
    restrictedHessianLin S m q qNext v =
      -(∑ j, m j • invCubeKernelFDeriv (q j - qNext) v) +
        Dynamics.newtonianPotential m q • S.toEuclideanLin v := by
  simp [restrictedHessianLin_def]

/-- Joint real-analyticity of `restrictedPotential` in `(q, qNext)` when `q` is collision-free
and `qNext` avoids all primary positions `q j`. -/
theorem analyticAt_restrictedPotential (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) {qNext : PlanarVec}
    (hsep : ∀ j, q j ≠ qNext) :
    AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦ restrictedPotential S m p.1 p.2)
      (q, qNext) := by
  have hfun : (fun p : PlanarConfig n × PlanarVec ↦ restrictedPotential S m p.1 p.2) =
      fun p : PlanarConfig n × PlanarVec ↦ (∑ j, m j * ‖p.1 j - p.2‖⁻¹) +
        (1 / 2 : ℝ) * Dynamics.newtonianPotential m p.1 * ⟪p.2, S.toEuclideanLin p.2⟫_ℝ := by
    funext p
    rw [restrictedPotential_def]
    simp only [div_eq_mul_inv]
  rw [hfun]
  refine AnalyticAt.add ?_ ?_
  · refine Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul ?_
    let L : PlanarConfig n × PlanarVec →L[ℝ] PlanarVec :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) j).comp
        (ContinuousLinearMap.fst ℝ (PlanarConfig n) PlanarVec) -
        ContinuousLinearMap.snd ℝ (PlanarConfig n) PlanarVec
    exact (analyticAt_inv_norm (sub_ne_zero.mpr (hsep j))).comp (f := ⇑L) (L.analyticAt (q, qNext))
  · have hU : AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦
        Dynamics.newtonianPotential m p.1) (q, qNext) :=
      (analyticAt_newtonianPotential m hq).comp_of_eq analyticAt_fst rfl
    have hQ : AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦
        ⟪p.2, S.toEuclideanLin p.2⟫_ℝ) (q, qNext) :=
      (analyticAt_inner_toEuclideanLin S qNext).comp_of_eq analyticAt_snd rfl
    exact (analyticAt_const.mul hU).mul hQ

/-- Real-analyticity of `restrictedPotential S m q` in `qNext` alone when `qNext` avoids all
primary positions `q j`. -/
theorem analyticAt_restrictedPotential_right (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) {qNext : PlanarVec} (hsep : ∀ j, q j ≠ qNext) :
    AnalyticAt ℝ (restrictedPotential S m q) qNext := by
  have hfun : restrictedPotential S m q =
      fun z : PlanarVec ↦ (∑ j, m j * ‖q j - z‖⁻¹) +
        ((1 / 2) * Dynamics.newtonianPotential m q) * ⟪z, S.toEuclideanLin z⟫_ℝ := by
    funext z
    rw [restrictedPotential_def, mul_assoc]
    simp only [div_eq_mul_inv]
  rw [hfun]
  refine AnalyticAt.add ?_ (analyticAt_const.mul (analyticAt_inner_toEuclideanLin S qNext))
  refine Finset.analyticAt_fun_sum _ fun j _ ↦ analyticAt_const.mul ?_
  have hinv : AnalyticAt ℝ (fun x : PlanarVec ↦ ‖x‖⁻¹) (q j - qNext) :=
    analyticAt_inv_norm (sub_ne_zero.mpr (hsep j))
  exact hinv.comp (f := fun z : PlanarVec ↦ q j - z) (analyticAt_const.sub analyticAt_id)

/-- Gradient formula for `restrictedPotential S m q` in `qNext` when `S` is symmetric and `qNext`
avoids all primary positions. -/
theorem hasGradientAt_restrictedPotential {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) {qNext : PlanarVec} (hsep : ∀ j, q j ≠ qNext) :
    HasFDerivAt (restrictedPotential S m q) (innerSL ℝ (restrictedGrad S m q qNext)) qNext := by
  have hfun : restrictedPotential S m q =
      fun z : PlanarVec ↦ (∑ j, m j * ‖q j - z‖⁻¹) +
        Dynamics.newtonianPotential m q * ((1 / 2 : ℝ) * ⟪z, S.toEuclideanLin z⟫_ℝ) := by
    funext z
    rw [restrictedPotential_def]
    simp only [div_eq_mul_inv]
    ring
  rw [hfun]
  have hterm : ∀ j : Fin n,
      HasFDerivAt (fun z : PlanarVec ↦ m j * ‖q j - z‖⁻¹)
        (m j • ((-((‖q j - qNext‖ ^ 3)⁻¹)) • (innerSL ℝ (q j - qNext)).comp
          (-ContinuousLinearMap.id ℝ PlanarVec))) qNext := by
    intro j
    have hsub : q j - qNext ≠ 0 := sub_ne_zero.mpr (hsep j)
    have hnorm : ‖q j - qNext‖ ≠ 0 := norm_ne_zero_iff.mpr hsub
    have hd_sub : HasFDerivAt (fun z : PlanarVec ↦ q j - z)
        (-ContinuousLinearMap.id ℝ PlanarVec) qNext :=
      ((hasFDerivAt_const (q j) qNext).sub (hasFDerivAt_id qNext)).congr_fderiv
        (zero_sub (ContinuousLinearMap.id ℝ PlanarVec))
    have hd_inv : HasFDerivAt (fun z : PlanarVec ↦ ‖q j - z‖⁻¹)
        ((-((‖q j - qNext‖ ^ 3)⁻¹)) • (innerSL ℝ (q j - qNext)).comp
          (-ContinuousLinearMap.id ℝ PlanarVec)) qNext := by
      have h1 := ((hasDerivAt_inv hnorm).comp_hasFDerivAt (q j - qNext)
        (TauCeti.hasFDerivAt_norm_of_ne hsub)).comp qNext hd_sub
      refine h1.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul]
      field_simp [hnorm]
    exact hd_inv.const_mul (m j)
  have hsum : HasFDerivAt (fun z : PlanarVec ↦ ∑ j, m j * ‖q j - z‖⁻¹)
      (innerSL ℝ (∑ j, (m j / ‖q j - qNext‖ ^ 3) • (q j - qNext))) qNext := by
    refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, sum_inner,
      real_inner_smul_left]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hne : ‖q j - qNext‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hsep j))
    rw [inner_neg_right]
    field_simp [hne]
  have hquad : HasFDerivAt
      (fun z : PlanarVec ↦
        Dynamics.newtonianPotential m q * ((1 / 2 : ℝ) * ⟪z, S.toEuclideanLin z⟫_ℝ))
      (innerSL ℝ (Dynamics.newtonianPotential m q • S.toEuclideanLin qNext)) qNext := by
    refine ((hasFDerivAt_half_inner_toEuclideanLin hS qNext).const_mul
      (Dynamics.newtonianPotential m q)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  refine (hsum.add hquad).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, innerSL_apply_apply, restrictedGrad_def, inner_add_left]

/-- Joint real-analyticity of `restrictedGrad` in `(q, qNext)` when `q` is collision-free and
`qNext` avoids all primary positions `q j`. -/
theorem analyticAt_restrictedGrad (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    {q : PlanarConfig n} (hq : Dynamics.IsCollisionFree q) {qNext : PlanarVec}
    (hsep : ∀ j, q j ≠ qNext) :
    AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦ restrictedGrad S m p.1 p.2)
      (q, qNext) := by
  have hfun : (fun p : PlanarConfig n × PlanarVec ↦ restrictedGrad S m p.1 p.2) =
      fun p : PlanarConfig n × PlanarVec ↦
        (∑ j, m j • ((‖p.1 j - p.2‖ ^ 3)⁻¹ • (p.1 j - p.2))) +
          Dynamics.newtonianPotential m p.1 • S.toEuclideanLin p.2 := by
    funext p
    rw [restrictedGrad_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_smul]
  rw [hfun]
  refine AnalyticAt.add ?_ ?_
  · refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    let L : PlanarConfig n × PlanarVec →L[ℝ] PlanarVec :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) j).comp
        (ContinuousLinearMap.fst ℝ (PlanarConfig n) PlanarVec) -
        ContinuousLinearMap.snd ℝ (PlanarConfig n) PlanarVec
    have hL : AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦ p.1 j - p.2) (q, qNext) :=
      L.analyticAt (q, qNext)
    have hterm : AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦
        (‖p.1 j - p.2‖ ^ 3)⁻¹ • (p.1 j - p.2)) (q, qNext) :=
      (analyticAt_inv_cube_smul (sub_ne_zero.mpr (hsep j))).comp_of_eq hL rfl
    exact hterm.const_smul (c := m j)
  · have hU : AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦
        Dynamics.newtonianPotential m p.1) (q, qNext) :=
      (analyticAt_newtonianPotential m hq).comp_of_eq analyticAt_fst rfl
    have hS_an : AnalyticAt ℝ (fun p : PlanarConfig n × PlanarVec ↦ S.toEuclideanLin p.2)
        (q, qNext) :=
      ((LinearMap.toContinuousLinearMap S.toEuclideanLin).comp
        (ContinuousLinearMap.snd ℝ (PlanarConfig n) PlanarVec)).analyticAt _
    exact hU.smul hS_an

/-- Real-analyticity of `restrictedGrad S m q` in `qNext` alone when `qNext` avoids all primary
positions `q j`. -/
theorem analyticAt_restrictedGrad_right (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) {qNext : PlanarVec} (hsep : ∀ j, q j ≠ qNext) :
    AnalyticAt ℝ (restrictedGrad S m q) qNext := by
  have hfun : restrictedGrad S m q =
      fun z : PlanarVec ↦ (∑ j, m j • ((‖q j - z‖ ^ 3)⁻¹ • (q j - z))) +
        Dynamics.newtonianPotential m q • S.toEuclideanLin z := by
    funext z
    rw [restrictedGrad_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_smul]
  rw [hfun]
  refine AnalyticAt.add ?_ ?_
  · refine Finset.analyticAt_fun_sum _ fun j _ ↦ ?_
    have hterm : AnalyticAt ℝ (fun z : PlanarVec ↦ (‖q j - z‖ ^ 3)⁻¹ • (q j - z)) qNext :=
      (analyticAt_inv_cube_smul (sub_ne_zero.mpr (hsep j))).comp
        (f := fun z : PlanarVec ↦ q j - z) (analyticAt_const.sub analyticAt_id)
    exact hterm.const_smul (c := m j)
  · exact ((LinearMap.toContinuousLinearMap S.toEuclideanLin).analyticAt qNext).const_smul
      (c := Dynamics.newtonianPotential m q)

/-- Fréchet derivative of `restrictedGrad S m q` with respect to `qNext`. -/
theorem hasFDerivAt_restrictedGrad (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (q : PlanarConfig n) {qNext : PlanarVec} (hsep : ∀ j, q j ≠ qNext) :
    HasFDerivAt (restrictedGrad S m q) (restrictedHessianLin S m q qNext) qNext := by
  have hfun : restrictedGrad S m q =
      fun z : PlanarVec ↦ (∑ j, m j • ((‖q j - z‖ ^ 3)⁻¹ • (q j - z))) +
        Dynamics.newtonianPotential m q • S.toEuclideanLin z := by
    funext z
    rw [restrictedGrad_def]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv, mul_smul]
  rw [hfun]
  have hterm : ∀ j : Fin n,
      HasFDerivAt (fun z : PlanarVec ↦ m j • ((‖q j - z‖ ^ 3)⁻¹ • (q j - z)))
        (m j • ((invCubeKernelFDeriv (q j - qNext)).comp (-ContinuousLinearMap.id ℝ PlanarVec)))
        qNext := by
    intro j
    have hsub : q j - qNext ≠ 0 := sub_ne_zero.mpr (hsep j)
    have hd_sub : HasFDerivAt (fun z : PlanarVec ↦ q j - z)
        (-ContinuousLinearMap.id ℝ PlanarVec) qNext :=
      ((hasFDerivAt_const (q j) qNext).sub (hasFDerivAt_id qNext)).congr_fderiv
        (zero_sub (ContinuousLinearMap.id ℝ PlanarVec))
    exact ((hasFDerivAt_inv_cube_smul hsub).comp qNext hd_sub).const_smul (m j)
  have hsum : HasFDerivAt (fun z : PlanarVec ↦ ∑ j, m j • ((‖q j - z‖ ^ 3)⁻¹ • (q j - z)))
      (-(∑ j, m j • invCubeKernelFDeriv (q j - qNext))) qNext := by
    refine (HasFDerivAt.fun_sum fun j _ ↦ hterm j).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, smul_neg, Finset.sum_neg_distrib]
  have hlin : HasFDerivAt (fun z : PlanarVec ↦ Dynamics.newtonianPotential m q • S.toEuclideanLin z)
      (Dynamics.newtonianPotential m q • LinearMap.toContinuousLinearMap S.toEuclideanLin)
      qNext :=
    ((LinearMap.toContinuousLinearMap S.toEuclideanLin).hasFDerivAt).const_smul
      (Dynamics.newtonianPotential m q)
  exact (hsum.add hlin).congr_fderiv (restrictedHessianLin_def S m q qNext).symm

/-- Symmetry of `restrictedHessianLin` when `S` is symmetric. -/
theorem restrictedHessianLin_isSymm {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) (qNext u v : PlanarVec) :
    ⟪restrictedHessianLin S m q qNext u, v⟫_ℝ =
      ⟪u, restrictedHessianLin S m q qNext v⟫_ℝ := by
  simp only [restrictedHessianLin_apply, inner_add_left, inner_add_right, inner_neg_left,
    inner_neg_right, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    inner_invCubeKernelFDeriv, inner_toEuclideanLin_comm hS u v]

/-- Second Fréchet derivative of `restrictedPotential S m q` with respect to `qNext` for symmetric
`S`. -/
theorem hasFDerivAt_fderiv_restrictedPotential {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.IsSymm)
    (m : Fin n → ℝ) (q : PlanarConfig n) {qNext : PlanarVec} (hsep : ∀ j, q j ≠ qNext) :
    HasFDerivAt (fderiv ℝ (restrictedPotential S m q))
      ((innerSL ℝ : PlanarVec →L[ℝ] PlanarVec →L[ℝ] ℝ).comp (restrictedHessianLin S m q qNext))
      qNext := by
  have hev : fderiv ℝ (restrictedPotential S m q) =ᶠ[nhds qNext]
      fun z ↦ innerSL ℝ (restrictedGrad S m q z) := by
    have hopen : IsOpen {z : PlanarVec | ∀ j : Fin n, q j ≠ z} := by
      have heq : {z : PlanarVec | ∀ j : Fin n, q j ≠ z} =
          ⋂ j : Fin n, {z : PlanarVec | z ≠ q j} := by
        ext z
        simp [ne_comm]
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦ isOpen_ne
    filter_upwards [hopen.mem_nhds hsep] with z hz
    exact (hasGradientAt_restrictedPotential hS m q hz).fderiv
  have hd : HasFDerivAt (fun z ↦ (innerSL ℝ : PlanarVec →L[ℝ] PlanarVec →L[ℝ] ℝ)
        (restrictedGrad S m q z))
      ((innerSL ℝ : PlanarVec →L[ℝ] PlanarVec →L[ℝ] ℝ).comp (restrictedHessianLin S m q qNext))
      qNext :=
    (innerSL ℝ : PlanarVec →L[ℝ] PlanarVec →L[ℝ] ℝ).hasFDerivAt.comp qNext
      (hasFDerivAt_restrictedGrad S m q hsep)
  exact hd.congr_of_eventuallyEq hev

end RestrictedCalculus

end Papers.arxiv_2207_04413
