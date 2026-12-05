module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionel-Dumitrel Ghiba, Mircea Birsan,
   Patrizio Neff, "A linear isotropic Cosserat shell model including terms up to $O(h^5)$.
   Existence and uniqueness", arXiv:2208.04574, https://arxiv.org/abs/2208.04574. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2208_04574.WeakFormulationH3

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Sobolev.W1p.CompactSupport

/-!
# Circular-Cylinder Reference Shell and Truncated $O(h^3)$ Skew-Slope Analysis

Explicit curved reference shell `circularCylinderParam`
(`y_0(x_1, x_2) = (\sin x_1, x_2, -\cos x_1)`) over the bounded open unit disk `unitDiskOpens`,
smooth compactly supported builder for `ShellH10 unitDiskOpens`, affine decomposition of the
truncated $O(h^3)$ bilinear form `shellBilinFormH3` in the Cosserat couple modulus `\mu_c`, and an
explicit nonzero state `th1h3CounterexampleState` in `\mathcal{A}_{\mathrm{lin}}` with strictly
negative `\mu_c`-slope at thickness `h = 1 / 10`, formalized under standard Lean axioms.

## Main declarations

- **Circular-cylinder reference shell**: `unitDiskOpens`, `isBounded_unitDiskOpens`,
  `circularCylinderParam`, `contDiff_circularCylinderParam`, `contDiffAt_circularCylinderParam`,
  `injOn_circularCylinderParam_unitDisk`, `circularCylinderParam_mem_sobolevH1`, and exact
  pointwise geometric formulas (`paramTangent_circularCylinderParam`,
  `normalCross_circularCylinderParam`, `norm_normalCross_circularCylinderParam`,
  `normalCross_circularCylinderParam_ne_zero`, `unitNormal_circularCylinderParam`,
  `det_gradTheta0_circularCylinderParam`, `norm_gradTheta0_circularCylinderParam`,
  `transpose_mul_gradTheta0_circularCylinderParam`, `inv_gradTheta0_circularCylinderParam`,
  `firstFundForm_circularCylinderParam`, `secondFundFormMat_circularCylinderParam`,
  `weingartenMap_circularCylinderParam`, `gaussCurv_circularCylinderParam`,
  `meanCurv_circularCylinderParam`, `max_principalCurv_circularCylinderParam`).
- **Smooth compactly supported `H^1_0` builder**: `mkShellH10UnitDisk`,
  `mkShellH10UnitDisk_val_ae`, `mkShellH10UnitDisk_grad_ae`, `mkShellH10UnitDisk_ne_zero`.
- **Affine `\mu_c` decomposition & negative-energy Sobolev state**: `shellBilinFormH3Base`,
  `shellBilinFormH3SkewSlope`, `shellBilinFormH3Base_symm`, `shellBilinFormH3SkewSlope_symm`,
  `shellBilinFormH3SkewSlope_self_eq_integral`, `shellBilinFormH3_eq_base_add_smul`,
  `shellBilinFormH3_apply_eq_base_add_mul`, `shellBilinFormH3_exists_neg_of_skewSlope_neg`,
  `th1h3CounterexampleState`, `th1h3CounterexampleState_ne_zero`,
  `shellBilinFormH3SkewSlope_counterexample_neg`, `th1h3_exists_neg_energy_large_muc`.

## Source correspondence

- `linear-models.tex` (`arXiv:2208.04574v1`, CC0 1.0):
  Section 3.3 (`\eqref{26lin}`, `\eqref{26lin2}`, `\eqref{e89lh3}`, `\eqref{wfproblemh3}`, and the
  large-`\mu_c` coercivity failure of the truncated $O(h^3)$ form analyzed in
  `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_04574

open Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

private def coord2ProjL (α : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) α

@[simp]
private lemma coord2ProjL_apply (α : Fin 2) (x : ℝ²) : coord2ProjL α x = x α := rfl

private lemma hasDeriv_sin_coord0 (x : ℝ²) :
    HasFDerivAt (fun p : ℝ² ↦ Real.sin (p 0)) (Real.cos (x 0) • coord2ProjL 0) x :=
  (Real.hasDerivAt_sin (coord2ProjL 0 x)).comp_hasFDerivAt x (coord2ProjL 0).hasFDerivAt

private lemma hasDeriv_cos_coord0 (x : ℝ²) :
    HasFDerivAt (fun p : ℝ² ↦ Real.cos (p 0)) ((-Real.sin (x 0)) • coord2ProjL 0) x :=
  (Real.hasDerivAt_cos (coord2ProjL 0 x)).comp_hasFDerivAt x (coord2ProjL 0).hasFDerivAt

/-! ### 1. Bounded Disk `unitDiskOpens` and Circular-Cylinder Reference Shell -/

section CircularCylinderGeometry

/-- Open unit disk `B(0, 1) \subset \mathbb{R}^2` as a bounded smooth reference domain. -/
def unitDiskOpens : Opens ℝ² := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem unitDiskOpens_def : unitDiskOpens = ⟨Metric.ball 0 1, Metric.isOpen_ball⟩ := by rfl

@[simp]
theorem coe_unitDiskOpens : (unitDiskOpens : Set ℝ²) = Metric.ball 0 1 := by rfl

/-- The open unit disk `unitDiskOpens` is metrically bounded in `\mathbb{R}^2`. -/
theorem isBounded_unitDiskOpens : Bornology.IsBounded (unitDiskOpens : Set ℝ²) :=
  Metric.isBounded_ball

/-- Unit-radius circular-cylinder reference midsurface
`y_0(x_1, x_2) = (\sin x_1, x_2, -\cos x_1)`. -/
def circularCylinderParam (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![Real.sin (p 0), p 1, -Real.cos (p 0)]

theorem circularCylinderParam_def (p : ℝ²) :
    circularCylinderParam p = WithLp.toLp 2 ![Real.sin (p 0), p 1, -Real.cos (p 0)] := by rfl

private lemma circularCylinderParam_eq_basis (p : ℝ²) :
    circularCylinderParam p =
      Real.sin (coord2ProjL 0 p) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        coord2ProjL 1 p • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) -
        Real.cos (coord2ProjL 0 p) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  ext i; fin_cases i <;> simp [circularCylinderParam_def]

/-- `circularCylinderParam` is `C^\infty` on `\mathbb{R}^2`. -/
theorem contDiff_circularCylinderParam : ContDiff ℝ (⊤ : ℕ∞) circularCylinderParam := by
  rw [funext circularCylinderParam_eq_basis]
  exact (((Real.contDiff_sin.comp (coord2ProjL 0).contDiff).smul contDiff_const).add
    ((coord2ProjL 1).contDiff.smul contDiff_const)).sub
    ((Real.contDiff_cos.comp (coord2ProjL 0).contDiff).smul contDiff_const)

/-- `circularCylinderParam` is `C^2` at every point `x \in \mathbb{R}^2`. -/
theorem contDiffAt_circularCylinderParam (x : ℝ²) : ContDiffAt ℝ 2 circularCylinderParam x :=
  (contDiff_circularCylinderParam.of_le (by simp)).contDiffAt

/-- `circularCylinderParam` is injective on `unitDiskOpens` (`|x_1| < 1 < \pi / 2`). -/
theorem injOn_circularCylinderParam_unitDisk :
    Set.InjOn circularCylinderParam (unitDiskOpens : Set ℝ²) := by
  intro p hp q hq hpq
  have hp_norm : |p 0| < 1 := lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p 0) (mem_ball_zero_iff.mp hp)
  have hq_norm : |q 0| < 1 := lt_of_le_of_lt
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le q 0) (mem_ball_zero_iff.mp hq)
  have hpi : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hp_mem : p 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [(abs_lt.mp hp_norm).1], by linarith [(abs_lt.mp hp_norm).2]⟩
  have hq_mem : q 0 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [(abs_lt.mp hq_norm).1], by linarith [(abs_lt.mp hq_norm).2]⟩
  have h0 : p 0 = q 0 := Real.injOn_sin hp_mem hq_mem
    (by simpa [circularCylinderParam_def] using congrArg (fun v : ℝ³ ↦ v 0) hpq)
  have h1 : p 1 = q 1 := by
    simpa [circularCylinderParam_def] using congrArg (fun v : ℝ³ ↦ v 1) hpq
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Each coordinate of `circularCylinderParam` belongs to `H^1(unitDiskOpens)`. -/
theorem circularCylinderParam_mem_sobolevH1 :
    ∃ Y : PiLp 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume unitDiskOpens 2),
      ∀ i : Fin 3, TauCeti.W1p.value (Y i) =ᵐ[volume.restrict (unitDiskOpens : Set ℝ²)]
        fun x ↦ circularCylinderParam x i := by
  have hex : ∀ i : Fin 3, ∃ y : TauCeti.W1p volume unitDiskOpens 2,
      TauCeti.W1p.value y =ᵐ[volume.restrict (unitDiskOpens : Set ℝ²)]
        fun x ↦ circularCylinderParam x i := fun i ↦ by
    have hcd : ContDiff ℝ 1 (fun x ↦ circularCylinderParam x i) :=
      ((PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i).contDiff.comp
        contDiff_circularCylinderParam).of_le (by simp)
    obtain ⟨y, hy, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitDiskOpens) (p := 2) isOpen_univ hcd.contDiffOn
      (isCompact_closedBall (0 : ℝ²) 1) ball_subset_closedBall (Set.subset_univ _)
    exact ⟨y, hy⟩
  exact ⟨WithLp.toLp 2 fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec⟩

private lemma hasFDerivAt_circularCylinderParam (x : ℝ²) :
    HasFDerivAt circularCylinderParam
      ((Real.cos (x 0) • coord2ProjL 0).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
        (coord2ProjL 1).smulRight (EuclideanSpace.single (1 : Fin 3) 1) -
        ((-Real.sin (x 0)) • coord2ProjL 0).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1)) x := by
  have h := (((hasDeriv_sin_coord0 x).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
    ((coord2ProjL 1).hasFDerivAt.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).fun_sub
    ((hasDeriv_cos_coord0 x).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    simpa using circularCylinderParam_eq_basis p)

/-- Coordinate tangent vectors `a_1(x) = (\cos x_1, 0, \sin x_1)` and `a_2(x) = (0, 1, 0)` of
`circularCylinderParam`. -/
theorem paramTangent_circularCylinderParam (x : ℝ²) (α : Fin 2) :
    ParametricSurface.paramTangent circularCylinderParam x α =
      if α = 0 then WithLp.toLp 2 ![Real.cos (x 0), 0, Real.sin (x 0)]
      else WithLp.toLp 2 ![0, 1, 0] := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_circularCylinderParam x).fderiv]
  fin_cases α <;> ext i <;> fin_cases i <;> simp

/-- Unnormalized cross-product normal `a_1(x) \times a_2(x) = (-\sin x_1, 0, \cos x_1)` of
`circularCylinderParam`. -/
theorem normalCross_circularCylinderParam (x : ℝ²) :
    ParametricSurface.normalCross circularCylinderParam x =
      WithLp.toLp 2 ![-Real.sin (x 0), 0, Real.cos (x 0)] := by
  rw [ParametricSurface.normalCross_def, paramTangent_circularCylinderParam,
    paramTangent_circularCylinderParam]
  ext i; fin_cases i <;> simp [cross_apply]

/-- At every `x \in \mathbb{R}^2`, `‖normalCross circularCylinderParam x‖ = 1`. -/
theorem norm_normalCross_circularCylinderParam (x : ℝ²) :
    ‖ParametricSurface.normalCross circularCylinderParam x‖ = 1 := by
  have hsq : ‖ParametricSurface.normalCross circularCylinderParam x‖ ^ 2 = 1 := by
    rw [normalCross_circularCylinderParam, ← real_inner_self_eq_norm_sq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]; nlinarith [Real.sin_sq_add_cos_sq (x 0)]
  nlinarith [norm_nonneg (ParametricSurface.normalCross circularCylinderParam x)]

/-- `circularCylinderParam` is regular at every `x \in \mathbb{R}^2`. -/
theorem normalCross_circularCylinderParam_ne_zero (x : ℝ²) :
    ParametricSurface.normalCross circularCylinderParam x ≠ 0 := by
  intro h; have hn := norm_normalCross_circularCylinderParam x; rw [h, norm_zero] at hn
  norm_num at hn

/-- Unit normal vector `n_0(x) = (-\sin x_1, 0, \cos x_1)` of `circularCylinderParam`. -/
theorem unitNormal_circularCylinderParam (x : ℝ²) :
    ParametricSurface.unitNormal circularCylinderParam x =
      WithLp.toLp 2 ![-Real.sin (x 0), 0, Real.cos (x 0)] := by
  rw [ParametricSurface.unitNormal_def, norm_normalCross_circularCylinderParam, inv_one, one_smul,
    normalCross_circularCylinderParam]

/-- First fundamental form `I_{y_0}(x) = I_2` of `circularCylinderParam`. -/
theorem firstFundForm_circularCylinderParam (x : ℝ²) :
    ParametricSurface.firstFundForm circularCylinderParam x = 1 := by
  ext α β
  rw [ParametricSurface.firstFundForm_apply, paramTangent_circularCylinderParam,
    paramTangent_circularCylinderParam, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  fin_cases α <;> fin_cases β <;> simp [dotProduct, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (x 0)]

/-- Determinant `det(\nabla \Theta(x, 0)) = 1` on `circularCylinderParam`. -/
theorem det_gradTheta0_circularCylinderParam (x : ℝ²) :
    (gradTheta0 circularCylinderParam x).det = 1 := by
  rw [det_gradTheta0_eq_norm_normalCross, norm_normalCross_circularCylinderParam]

/-- Orthogonality `(gradTheta0 ...)ᵀ * gradTheta0 circularCylinderParam x = 1`. -/
theorem transpose_mul_gradTheta0_circularCylinderParam (x : ℝ²) :
    (gradTheta0 circularCylinderParam x)ᵀ * gradTheta0 circularCylinderParam x = 1 := by
  rw [transpose_gradTheta0_mul_gradTheta0 (normalCross_circularCylinderParam_ne_zero x),
    firstFundForm_circularCylinderParam, liftHat_one]

/-- Right-orthogonality `gradTheta0 circularCylinderParam x * (gradTheta0 ...)ᵀ = 1`. -/
theorem gradTheta0_mul_transpose_circularCylinderParam (x : ℝ²) :
    gradTheta0 circularCylinderParam x * (gradTheta0 circularCylinderParam x)ᵀ = 1 :=
  mul_eq_one_comm.mpr (transpose_mul_gradTheta0_circularCylinderParam x)

/-- Inverse formula `(gradTheta0 circularCylinderParam x)⁻¹ = (gradTheta0 ...)ᵀ`. -/
theorem inv_gradTheta0_circularCylinderParam (x : ℝ²) :
    (gradTheta0 circularCylinderParam x)⁻¹ = (gradTheta0 circularCylinderParam x)ᵀ :=
  Matrix.inv_eq_left_inv (transpose_mul_gradTheta0_circularCylinderParam x)

/-- Frobenius norm `‖gradTheta0 circularCylinderParam x‖ = √3`. -/
theorem norm_gradTheta0_circularCylinderParam (x : ℝ²) :
    ‖gradTheta0 circularCylinderParam x‖ = √3 := by
  have hsq : ‖gradTheta0 circularCylinderParam x‖ ^ 2 = 3 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      transpose_mul_gradTheta0_circularCylinderParam, Matrix.trace_one, Fintype.card_fin]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma paramSecondDeriv_circularCylinderParam (x : ℝ²) (α β : Fin 2) :
    ParametricSurface.paramSecondDeriv circularCylinderParam x α β =
      if α = 0 ∧ β = 0 then WithLp.toLp 2 ![-Real.sin (x 0), 0, Real.cos (x 0)] else 0 := by
  rw [ParametricSurface.paramSecondDeriv_def]
  fin_cases β
  · change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent circularCylinderParam q 0) x
      (EuclideanSpace.single α 1) =
        if α = 0 ∧ (0 : Fin 2) = 0 then WithLp.toLp 2 ![-Real.sin (x 0), 0, Real.cos (x 0)] else 0
    have htan0 : (fun q ↦ ParametricSurface.paramTangent circularCylinderParam q 0) = fun q ↦
        Real.cos (q 0) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          Real.sin (q 0) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
      funext q; rw [paramTangent_circularCylinderParam]; ext i; fin_cases i <;> simp
    have hd : HasFDerivAt (fun q ↦ ParametricSurface.paramTangent circularCylinderParam q 0)
        (((-Real.sin (x 0)) • coord2ProjL 0).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
          (Real.cos (x 0) • coord2ProjL 0).smulRight
            (EuclideanSpace.single (2 : Fin 3) 1)) x := by
      rw [htan0]; exact ((hasDeriv_cos_coord0 x).smul_const
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).fun_add
        ((hasDeriv_sin_coord0 x).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    rw [hd.fderiv]; fin_cases α <;> ext i <;> fin_cases i <;> simp
  · change fderiv ℝ (fun q ↦ ParametricSurface.paramTangent circularCylinderParam q 1) x
      (EuclideanSpace.single α 1) =
        if α = 0 ∧ (1 : Fin 2) = 0 then WithLp.toLp 2 ![-Real.sin (x 0), 0, Real.cos (x 0)] else 0
    have htan1 : (fun q ↦ ParametricSurface.paramTangent circularCylinderParam q 1) =
        fun _ ↦ WithLp.toLp 2 ![0, 1, 0] := by
      funext q; simp [paramTangent_circularCylinderParam]
    rw [htan1, fderiv_const_apply]; fin_cases α <;> simp

/-- Second fundamental form `II_{y_0}(x) = \mathrm{diag}(1, 0)` of `circularCylinderParam`. -/
theorem secondFundFormMat_circularCylinderParam (x : ℝ²) :
    ParametricSurface.secondFundFormMat circularCylinderParam x =
      Matrix.of ![![1, 0], ![0, 0]] := by
  ext α β
  rw [ParametricSurface.secondFundFormMat_apply, paramSecondDeriv_circularCylinderParam,
    unitNormal_circularCylinderParam, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  fin_cases α <;> fin_cases β <;> simp [dotProduct, Fin.sum_univ_three]
  nlinarith [Real.sin_sq_add_cos_sq (x 0)]

/-- Weingarten map `L_{y_0}(x) = \mathrm{diag}(1, 0)` of `circularCylinderParam`. -/
theorem weingartenMap_circularCylinderParam (x : ℝ²) :
    weingartenMap circularCylinderParam x = Matrix.of ![![1, 0], ![0, 0]] := by
  rw [weingartenMap_def, firstFundForm_circularCylinderParam,
    Matrix.inv_eq_left_inv (Matrix.one_mul (1 : Matrix (Fin 2) (Fin 2) ℝ)), Matrix.one_mul,
    secondFundFormMat_circularCylinderParam]

/-- Curvature tensor `B_{y_0}(x) = Q(x) \mathrm{diag}(1, 0, 0) Q(x)^T` on
`circularCylinderParam`. -/
theorem tensorB_circularCylinderParam (x : ℝ²) :
    tensorB circularCylinderParam x =
      gradTheta0 circularCylinderParam x * liftFlat (Matrix.of ![![1, 0], ![0, 0]]) *
        (gradTheta0 circularCylinderParam x)ᵀ := by
  rw [tensorB_eq_gradTheta0_mul_liftFlat_mul_inv (contDiffAt_circularCylinderParam x)
    (normalCross_circularCylinderParam_ne_zero x), weingartenMap_circularCylinderParam,
    inv_gradTheta0_circularCylinderParam]

/-- Alternator tensor `C_{y_0}(x) = Q(x) alternator2Flat Q(x)^T` on `circularCylinderParam`. -/
theorem tensorC_circularCylinderParam (x : ℝ²) :
    tensorC circularCylinderParam x =
      gradTheta0 circularCylinderParam x * alternator2Flat *
        (gradTheta0 circularCylinderParam x)ᵀ := by
  rw [tensorC_def, det_gradTheta0_circularCylinderParam, inv_gradTheta0_circularCylinderParam,
    transpose_transpose, one_smul]

/-- Gaussian curvature `K(x) = 0` on `circularCylinderParam`. -/
theorem gaussCurv_circularCylinderParam (x : ℝ²) : gaussCurv circularCylinderParam x = 0 := by
  rw [gaussCurv_eq_det_weingartenMap, weingartenMap_circularCylinderParam, Matrix.det_fin_two]
  simp

/-- Mean curvature `H(x) = 1 / 2` on `circularCylinderParam`. -/
theorem meanCurv_circularCylinderParam (x : ℝ²) : meanCurv circularCylinderParam x = 1 / 2 := by
  have h := two_mul_meanCurv_eq_trace_weingartenMap circularCylinderParam x
  rw [weingartenMap_circularCylinderParam, Matrix.trace_fin_two] at h
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h; linarith

/-- Maximum absolute principal curvature `\max(|\kappa_1|, |\kappa_2|) = 1` on
`circularCylinderParam`. -/
theorem max_principalCurv_circularCylinderParam (x : ℝ²) :
    max |principalCurv1 circularCylinderParam x|
      |principalCurv2 circularCylinderParam x| = 1 := by
  have hsq : √(max (meanCurv circularCylinderParam x ^ 2 - gaussCurv circularCylinderParam x) 0) =
      1 / 2 := by
    rw [meanCurv_circularCylinderParam, gaussCurv_circularCylinderParam]
    have hmax : max ((1 / 2 : ℝ) ^ 2 - 0) 0 = (1 / 2 : ℝ) ^ 2 := by norm_num
    rw [hmax, Real.sqrt_sq (by norm_num)]
  have h1 : principalCurv1 circularCylinderParam x = 1 := by
    rw [principalCurv1_def, hsq, meanCurv_circularCylinderParam]; norm_num
  have h2 : principalCurv2 circularCylinderParam x = 0 := by
    rw [principalCurv2_def, hsq, meanCurv_circularCylinderParam]; norm_num
  rw [h1, h2]; norm_num

end CircularCylinderGeometry

/-! ### 2. Smooth Compactly Supported `ShellH10 unitDiskOpens` Builder -/

section SmoothH10Builder

private lemma exists_w1p_mem_w1p0_unitDisk {f : ℝ² → ℝ} (hf_cd : ContDiff ℝ 1 f)
    (hf_supp : ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), f x = 0) :
    ∃ u : TauCeti.W1p0 volume unitDiskOpens 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume unitDiskOpens 2) =ᵐ[
        volume.restrict (unitDiskOpens : Set ℝ²)] f ∧
      TauCeti.W1p.gradient (u : TauCeti.W1p volume unitDiskOpens 2) =ᵐ[
        volume.restrict (unitDiskOpens : Set ℝ²)] ∇ f := by
  obtain ⟨w, hw_val, hw_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact
      (mu := volume) (Omega := unitDiskOpens) (p := 2) isOpen_univ hf_cd.contDiffOn
      (isCompact_closedBall (0 : ℝ²) 1) ball_subset_closedBall (Set.subset_univ _)
  have hw_mem : w ∈ TauCeti.w1p0Submodule volume unitDiskOpens 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_isCompact (by simp)
      (isCompact_closedBall (0 : ℝ²) (1 / 2))
      (closedBall_subset_ball (by norm_num)) ?_
    filter_upwards [hw_val] with x hx hx_not
    rw [hx, hf_supp x hx_not]
  exact ⟨⟨w, hw_mem⟩, hw_val, hw_grad⟩

/-- Embeds any `C^1` vector field `v : \mathbb{R}^2 \to \mathbb{R}^3` supported in
`\overline{B}(0, 1 / 2)` into `ShellH10 unitDiskOpens = H^1_0(B(0, 1); \mathbb{R}^3)`. -/
def mkShellH10UnitDisk (v : ℝ² → Fin 3 → ℝ)
    (hv_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ v x i))
    (hv_supp : ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), v x = 0) :
    ShellH10 unitDiskOpens :=
  WithLp.toLp 2 fun i ↦
    (exists_w1p_mem_w1p0_unitDisk (hv_cd i) fun x hx ↦ congrFun (hv_supp x hx) i).choose

private lemma mkShellH10UnitDisk_shellValL_ae (v : ℝ² → Fin 3 → ℝ)
    (hv_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ v x i))
    (hv_supp : ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), v x = 0) (i : Fin 3) :
    ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set ℝ²),
      shellValL i (mkShellH10UnitDisk v hv_cd hv_supp) x = v x i := by
  rw [shellValL_apply]
  exact (exists_w1p_mem_w1p0_unitDisk (hv_cd i) fun x hx ↦
    congrFun (hv_supp x hx) i).choose_spec.1

private lemma mkShellH10UnitDisk_shellDerivL_ae (v : ℝ² → Fin 3 → ℝ)
    (hv_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ v x i))
    (hv_supp : ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), v x = 0) (i : Fin 3) (α : Fin 2) :
    ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set ℝ²),
      shellDerivL i α (mkShellH10UnitDisk v hv_cd hv_supp) x =
        fderiv ℝ (fun q ↦ v q i) x (EuclideanSpace.single α 1) := by
  rw [shellDerivL_apply]
  let u := (exists_w1p_mem_w1p0_unitDisk (hv_cd i) fun x hx ↦
    congrFun (hv_supp x hx) i).choose
  have hgrad := (exists_w1p_mem_w1p0_unitDisk (hv_cd i) fun x hx ↦
    congrFun (hv_supp x hx) i).choose_spec.2
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae α
    (u : TauCeti.W1p volume unitDiskOpens 2), hgrad] with x hpd hg
  have hcoe : (mkShellH10UnitDisk v hv_cd hv_supp i : TauCeti.W1p volume unitDiskOpens 2) =
      (u : TauCeti.W1p volume unitDiskOpens 2) := rfl
  rw [hcoe, hpd, hg]; exact InnerProductSpace.toDual_symm_apply

/-- Pointwise value vector `shellH10ValEval (mkShellH10UnitDisk v ...)` agrees a.e. on
`unitDiskOpens` with `v`. -/
theorem mkShellH10UnitDisk_val_ae (v : ℝ² → Fin 3 → ℝ)
    (hv_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ v x i))
    (hv_supp : ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), v x = 0) :
    ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set ℝ²),
      shellH10ValEval (mkShellH10UnitDisk v hv_cd hv_supp) x = v x := by
  have hall : ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set ℝ²), ∀ i : Fin 3,
      shellValL i (mkShellH10UnitDisk v hv_cd hv_supp) x = v x i :=
    ae_all_iff.mpr (mkShellH10UnitDisk_shellValL_ae v hv_cd hv_supp)
  filter_upwards [hall] with x hx
  ext i; exact (shellH10ValEval_apply _ x i).trans (hx i)

/-- Pointwise gradient matrix `shellH10GradEval (mkShellH10UnitDisk v ...)` agrees a.e. on
`unitDiskOpens` with the classical Fréchet derivative matrix of `v`. -/
theorem mkShellH10UnitDisk_grad_ae (v : ℝ² → Fin 3 → ℝ)
    (hv_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ v x i))
    (hv_supp : ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), v x = 0) :
    ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set ℝ²),
      shellH10GradEval (mkShellH10UnitDisk v hv_cd hv_supp) x =
        Matrix.of fun i α ↦ fderiv ℝ (fun q ↦ v q i) x (EuclideanSpace.single α 1) := by
  have hall : ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set ℝ²), ∀ i : Fin 3, ∀ α : Fin 2,
      shellDerivL i α (mkShellH10UnitDisk v hv_cd hv_supp) x =
        fderiv ℝ (fun q ↦ v q i) x (EuclideanSpace.single α 1) :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (mkShellH10UnitDisk_shellDerivL_ae v hv_cd hv_supp i)
  filter_upwards [hall] with x hx
  ext i α; exact (shellH10GradEval_apply _ x i α).trans (hx i α)

/-- If `v` is nonzero at some point of `unitDiskOpens`, then `mkShellH10UnitDisk v ... ≠ 0`. -/
theorem mkShellH10UnitDisk_ne_zero (v : ℝ² → Fin 3 → ℝ)
    (hv_cd : ∀ i : Fin 3, ContDiff ℝ 1 (fun x ↦ v x i))
    (hv_supp : ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), v x = 0)
    (hex : ∃ x₀ ∈ (unitDiskOpens : Set ℝ²), v x₀ ≠ 0) :
    mkShellH10UnitDisk v hv_cd hv_supp ≠ 0 := by
  intro hzero
  obtain ⟨x₀, hx₀, hvx₀⟩ := hex
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hvx₀
  have hval0 : shellValL i (mkShellH10UnitDisk v hv_cd hv_supp) = 0 := by rw [hzero, map_zero]
  have hae : ∀ᵐ x ∂volume.restrict (unitDiskOpens : Set ℝ²), v x i = 0 := by
    filter_upwards [mkShellH10UnitDisk_shellValL_ae v hv_cd hv_supp i,
      Lp.coeFn_zero ℝ 2 (volume.restrict (unitDiskOpens : Set ℝ²))] with x hval hz
    rw [← hval, hval0]; exact hz
  let U : Set ℝ² := {x : ℝ² | v x i ≠ 0} ∩ (unitDiskOpens : Set ℝ²)
  have hU_pos : 0 < volume U :=
    ((isOpen_ne_fun (hv_cd i).continuous continuous_const).inter unitDiskOpens.isOpen).measure_pos
      volume ⟨x₀, hi, hx₀⟩
  have hU_zero : volume U = 0 := by
    have hr := ae_iff.mp hae
    rwa [Measure.restrict_apply
      (isOpen_ne_fun (hv_cd i).continuous continuous_const).measurableSet] at hr
  exact hU_pos.ne' hU_zero

end SmoothH10Builder

/-! ### 3. Affine `\mu_c` Decomposition of `shellBilinFormH3` & Negative-Energy State -/

section AffineMucAndCounterexample

section AffineMuc

variable {ω : Opens ℝ²} {y₀ : ℝ² → ℝ³}

/-- `\mu_c = 0` base component `\mathcal{B}^{\mathrm{lin}}_{h^3}\big|_{\mu_c = 0}` of the
truncated $O(h^3)$ bilinear form. -/
def shellBilinFormH3Base (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam Lc b₁ b₂ b₃ h : ℝ) : AdmissibleSpace ω →L[ℝ] AdmissibleSpace ω →L[ℝ] ℝ :=
  shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam 0 Lc b₁ b₂ b₃ h

theorem shellBilinFormH3Base_def (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax) (μ lam Lc b₁ b₂ b₃ h : ℝ) :
    shellBilinFormH3Base hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h =
      shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam 0 Lc b₁ b₂ b₃ h := by rfl

/-- Linear `\mu_c`-slope component
`\mathcal{B}^{\mathrm{lin}}_{h^3}\big|_{\mu_c = 1} -
\mathcal{B}^{\mathrm{lin}}_{h^3}\big|_{\mu_c = 0}`. -/
def shellBilinFormH3SkewSlope (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam Lc b₁ b₂ b₃ h : ℝ) : AdmissibleSpace ω →L[ℝ] AdmissibleSpace ω →L[ℝ] ℝ :=
  shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam 1 Lc b₁ b₂ b₃ h -
    shellBilinFormH3Base hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h

theorem shellBilinFormH3SkewSlope_def (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax) (μ lam Lc b₁ b₂ b₃ h : ℝ) :
    shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h =
      shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam 1 Lc b₁ b₂ b₃ h -
        shellBilinFormH3Base hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h := by rfl

/-- Symmetry of `shellBilinFormH3Base`. -/
theorem shellBilinFormH3Base_symm (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam Lc b₁ b₂ b₃ h : ℝ) (u v : AdmissibleSpace ω) :
    shellBilinFormH3Base hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u v =
      shellBilinFormH3Base hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h v u :=
  shellBilinFormH3_symm hy₀ hΘ ha₀ hdet hκ μ lam 0 Lc b₁ b₂ b₃ h u v

private lemma symm_bilin_ext_of_diag {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {F G : A →L[ℝ] A →L[ℝ] ℝ} (hF : ∀ u v, F u v = F v u) (hG : ∀ u v, G u v = G v u)
    (hdiag : ∀ w, F w w = G w w) : F = G := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  have h1 := hdiag (u + v)
  have hexpF : F (u + v) (u + v) = F u u + F u v + (F v u + F v v) := by
    rw [map_add, map_add, add_apply, add_apply]; ring
  have hexpG : G (u + v) (u + v) = G u u + G u v + (G v u + G v v) := by
    rw [map_add, map_add, add_apply, add_apply]; ring
  rw [hexpF, hexpG, hF v u, hG v u, hdiag u, hdiag v] at h1; linarith

/-- Symmetry of `shellBilinFormH3SkewSlope`. -/
theorem shellBilinFormH3SkewSlope_symm (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam Lc b₁ b₂ b₃ h : ℝ) (u v : AdmissibleSpace ω) :
    shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u v =
      shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h v u :=
  congrArg₂ Sub.sub
    (shellBilinFormH3_symm hy₀ hΘ ha₀ hdet hκ μ lam 1 Lc b₁ b₂ b₃ h u v)
    (shellBilinFormH3Base_symm hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u v)

/-- Diagonal integral representation of `shellBilinFormH3SkewSlope`. -/
theorem shellBilinFormH3SkewSlope_self_eq_integral (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam Lc b₁ b₂ b₃ h : ℝ) (u : AdmissibleSpace ω) :
    shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u u =
      ∫ x in (ω : Set ℝ²),
        (shellEnergyH3 μ lam 1 Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
            (tensorB y₀ x) (tensorC y₀ x)
            (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
            (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x) -
          shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
            (tensorB y₀ x) (tensorC y₀ x)
            (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet u) x)
            (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet u) x)) *
          (gradTheta0 y₀ x).det :=
  (congrArg₂ (fun a b : ℝ ↦ a - b)
    (shellBilinFormH3_self_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam 1 Lc b₁ b₂ b₃ h u)
    (shellBilinFormH3_self_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam 0 Lc b₁ b₂ b₃ h u)).trans
    ((integral_sub
      (integrable_shellEnergyH3 hy₀ hΘ ha₀ hdet hκ μ lam 1 Lc b₁ b₂ b₃ h u)
      (integrable_shellEnergyH3 hy₀ hΘ ha₀ hdet hκ μ lam 0 Lc b₁ b₂ b₃ h u)).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)))

private lemma shellEnergyH3_affine_muc_mul (μ lam μc Lc b₁ b₂ b₃ h K H D : ℝ)
    (B C E Kmat : Matrix (Fin 3) (Fin 3) ℝ) :
    shellEnergyH3 μ lam μc Lc b₁ b₂ b₃ h K H B C E Kmat * D =
      shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ h K H B C E Kmat * D +
        μc * ((shellEnergyH3 μ lam 1 Lc b₁ b₂ b₃ h K H B C E Kmat -
          shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ h K H B C E Kmat) * D) := by
  simp only [shellEnergyH3_def, shellEnergy_def, shellEnergyBilin_def]; ring

/-- Exact affine decomposition of `shellBilinFormH3` with respect to the Cosserat couple modulus
`\mu_c`. -/
theorem shellBilinFormH3_eq_base_add_smul (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) :
    shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h =
      shellBilinFormH3Base hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h +
        μc • shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h := by
  refine symm_bilin_ext_of_diag
    (shellBilinFormH3_symm hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h)
    (fun u v ↦ congrArg₂ (fun a b : ℝ ↦ a + b)
      (shellBilinFormH3Base_symm hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u v)
      (congrArg (μc * ·)
        (shellBilinFormH3SkewSlope_symm hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u v)))
    fun w ↦ ?_
  have hi0 := integrable_shellEnergyH3 hy₀ hΘ ha₀ hdet hκ μ lam 0 Lc b₁ b₂ b₃ h w
  have hi1 := integrable_shellEnergyH3 hy₀ hΘ ha₀ hdet hκ μ lam 1 Lc b₁ b₂ b₃ h w
  have hisub : Integrable (fun x ↦
      (shellEnergyH3 μ lam 1 Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet w) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet w) x) -
        shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ h (gaussCurv y₀ x) (meanCurv y₀ x)
          (tensorB y₀ x) (tensorC y₀ x)
          (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet w) x)
          (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet w) x)) *
        (gradTheta0 y₀ x).det) (volume.restrict (ω : Set ℝ²)) :=
    (hi1.sub hi0).congr (Filter.Eventually.of_forall fun _ ↦ (sub_mul _ _ _).symm)
  refine (shellBilinFormH3_self_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h w).trans ?_
  refine ((integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      shellEnergyH3_affine_muc_mul μ lam μc Lc b₁ b₂ b₃ h _ _ _ _ _ _ _)).trans
    ((integral_add hi0 (hisub.const_mul μc)).trans
      (congrArg₂ (fun a b : ℝ ↦ a + b) rfl (integral_const_mul μc _)))).trans ?_
  exact congrArg₂ (fun a b : ℝ ↦ a + b)
    (shellBilinFormH3_self_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam 0 Lc b₁ b₂ b₃ h w).symm
    (congrArg (μc * ·)
      (shellBilinFormH3SkewSlope_self_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h w).symm)

private lemma clm_bilin_eval_of_eq {A : Type*} [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    {H F G : A →L[ℝ] A →L[ℝ] ℝ} {c : ℝ} (heq : H = F + c • G) (u v : A) :
    H u v = F u v + c * G u v := by
  rw [heq, add_apply, add_apply, smul_apply, smul_apply, smul_eq_mul]

/-- Pointwise evaluation of the affine `\mu_c` decomposition of `shellBilinFormH3`. -/
theorem shellBilinFormH3_apply_eq_base_add_mul (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    (μ lam μc Lc b₁ b₂ b₃ h : ℝ) (u v : AdmissibleSpace ω) :
    shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u v =
      shellBilinFormH3Base hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u v +
        μc * shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u v :=
  clm_bilin_eval_of_eq
    (shellBilinFormH3_eq_base_add_smul hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h) u v

private lemma exists_large_muc_neg_scalar (H : ℝ → ℝ) (B0 S M : ℝ)
    (heq : ∀ μc, H μc = B0 + μc * S) (hS : S < 0) :
    ∃ μc : ℝ, M < μc ∧ 0 < μc ∧ H μc < 0 := by
  have hnegS : 0 < -S := neg_pos.mpr hS
  refine ⟨max (max M 0) (|B0| / (-S)) + 1, ?_, ?_, ?_⟩
  · linarith [(le_max_left M 0).trans (le_max_left (max M 0) (|B0| / (-S)))]
  · linarith [(le_max_right M 0).trans (le_max_left (max M 0) (|B0| / (-S)))]
  · rw [heq]
    have hdiv : |B0| / (-S) < max (max M 0) (|B0| / (-S)) + 1 := by
      linarith [le_max_right (max M 0) (|B0| / (-S))]
    have habs : |B0| < (max (max M 0) (|B0| / (-S)) + 1) * (-S) :=
      (div_lt_iff₀ hnegS).mp hdiv
    linarith [le_abs_self B0]

/-- Any admissible state `u` with strictly negative `\mu_c`-slope has strictly negative truncated
$O(h^3)$ energy for arbitrarily large positive `\mu_c`. -/
theorem shellBilinFormH3_exists_neg_of_skewSlope_neg
    (hy₀ : ∀ x ∈ (ω : Set ℝ²), ContDiffAt ℝ 2 y₀ x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (ω : Set ℝ²), ‖gradTheta0 y₀ x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀) (hdet : ∀ x ∈ (ω : Set ℝ²), a₀ ≤ (gradTheta0 y₀ x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (ω : Set ℝ²),
      max |principalCurv1 y₀ x| |principalCurv2 y₀ x| ≤ κMax)
    {μ lam Lc b₁ b₂ b₃ h : ℝ} {u : AdmissibleSpace ω} (M : ℝ)
    (hslope : shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ h u u < 0) :
    ∃ μc : ℝ, M < μc ∧ 0 < μc ∧
      shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u < 0 :=
  exists_large_muc_neg_scalar _ _ _ M (fun μc ↦
    shellBilinFormH3_apply_eq_base_add_mul hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ h u u) hslope

end AffineMuc

private def cylCutoffBump : ContDiffBump (0 : ℝ²) where
  rIn := 1 / 4; rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def cylPsi (x : ℝ²) : ℝ := x 0 * x 1 * cylCutoffBump x
private def cylD1Psi (x : ℝ²) : ℝ := fderiv ℝ cylPsi x (EuclideanSpace.single 0 1)
private def cylD2Psi (x : ℝ²) : ℝ := fderiv ℝ cylPsi x (EuclideanSpace.single 1 1)
private def cylMixedPsi (x : ℝ²) : ℝ := fderiv ℝ cylD2Psi x (EuclideanSpace.single 0 1)

private lemma contDiff_cylPsi : ContDiff ℝ (⊤ : ℕ∞) cylPsi := by
  change ContDiff ℝ (⊤ : ℕ∞) fun x ↦ coord2ProjL 0 x * coord2ProjL 1 x * cylCutoffBump x
  exact ((coord2ProjL 0).contDiff.mul (coord2ProjL 1).contDiff).mul cylCutoffBump.contDiff

private lemma contDiff_cylD1Psi : ContDiff ℝ (⊤ : ℕ∞) cylD1Psi :=
  (contDiff_cylPsi.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_cylD2Psi : ContDiff ℝ (⊤ : ℕ∞) cylD2Psi :=
  (contDiff_cylPsi.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_cylMixedPsi : ContDiff ℝ (⊤ : ℕ∞) cylMixedPsi :=
  (contDiff_cylD2Psi.fderiv_right (by simp)).clm_apply contDiff_const

private lemma fderiv_cylD1Psi_one_eq_cylMixedPsi (x : ℝ²) :
    fderiv ℝ cylD1Psi x (EuclideanSpace.single 1 1) = cylMixedPsi x := by
  have h2 : ContDiffAt ℝ 2 cylPsi x := (contDiff_cylPsi.of_le (by simp)).contDiffAt
  have hd1 : HasFDerivAt cylD1Psi
      ((fderiv ℝ (fderiv ℝ cylPsi) x).flip (EuclideanSpace.single 0 1)) x :=
    h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 0 1)
  have hd2 : HasFDerivAt cylD2Psi
      ((fderiv ℝ (fderiv ℝ cylPsi) x).flip (EuclideanSpace.single 1 1)) x :=
    h2.hasFDerivAt_fderiv_apply le_rfl (EuclideanSpace.single 1 1)
  rw [cylMixedPsi, hd1.fderiv, hd2.fderiv]
  exact (h2.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1)

private lemma cylPsi_vanish_outside {x : ℝ²} (hx : x ∉ Metric.closedBall (0 : ℝ²) (1 / 2)) :
    cylPsi x = 0 ∧ cylD1Psi x = 0 ∧ cylD2Psi x = 0 := by
  have hopen : IsOpen ((Metric.closedBall (0 : ℝ²) (1 / 2))ᶜ) := isClosed_closedBall.isOpen_compl
  have hzero_on : ∀ y ∈ (Metric.closedBall (0 : ℝ²) (1 / 2))ᶜ, cylPsi y = 0 := fun y hy ↦ by
    have hd : cylCutoffBump.rOut ≤ dist y 0 := by
      change (1 / 2 : ℝ) ≤ dist y 0
      exact le_of_lt (not_le.mp (by simpa [mem_closedBall] using hy))
    simp [cylPsi, cylCutoffBump.zero_of_le_dist hd]
  have hev : cylPsi =ᶠ[𝓝 x] 0 := Filter.Eventually.mono (hopen.mem_nhds hx) hzero_on
  have hfd : fderiv ℝ cylPsi x = 0 := by rw [hev.fderiv_eq]; simp
  exact ⟨hzero_on x hx, by simp [cylD1Psi, hfd], by simp [cylD2Psi, hfd]⟩

private lemma cylPsi_eq_prod_on_ball {x : ℝ²} (hx : x ∈ Metric.ball (0 : ℝ²) (1 / 4)) :
    cylPsi x = x 0 * x 1 := by
  rw [cylPsi, cylCutoffBump.one_of_mem_closedBall (ball_subset_closedBall hx), mul_one]

private lemma fderiv_prod_coords (x : ℝ²) :
    HasFDerivAt (fun q : ℝ² ↦ q 0 * q 1) (x 0 • coord2ProjL 1 + x 1 • coord2ProjL 0) x :=
  ((coord2ProjL 0).hasFDerivAt (x := x)).fun_mul ((coord2ProjL 1).hasFDerivAt (x := x))

private lemma cylD2Psi_eq_coord0_on_ball {x : ℝ²} (hx : x ∈ Metric.ball (0 : ℝ²) (1 / 4)) :
    cylD2Psi x = x 0 := by
  have hev : cylPsi =ᶠ[𝓝 x] fun q : ℝ² ↦ q 0 * q 1 :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hx) fun _ hq ↦ cylPsi_eq_prod_on_ball hq
  rw [cylD2Psi, hev.fderiv_eq, (fderiv_prod_coords x).fderiv]; simp

private lemma cylMixedPsi_zero : cylMixedPsi 0 = 1 := by
  have hev : cylD2Psi =ᶠ[𝓝 (0 : ℝ²)] coord2ProjL 0 :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
      fun _ hq ↦ cylD2Psi_eq_coord0_on_ball hq
  rw [cylMixedPsi, hev.fderiv_eq, (coord2ProjL 0).fderiv]; simp

private def cylDispVec (x : ℝ²) : Fin 3 → ℝ :=
  ![-(601 * cylPsi x * Real.sin (x 0)), cylD2Psi x, 601 * cylPsi x * Real.cos (x 0)]

private def cylRotVec (x : ℝ²) : Fin 3 → ℝ :=
  ![601 * cylD2Psi x * Real.cos (x 0), -(601 * cylD1Psi x), 601 * cylD2Psi x * Real.sin (x 0)]

private lemma contDiff_cylDispVec (i : Fin 3) : ContDiff ℝ 1 (fun x ↦ cylDispVec x i) := by
  fin_cases i
  · exact (((contDiff_const.mul contDiff_cylPsi).mul
      (Real.contDiff_sin.comp (coord2ProjL 0).contDiff)).neg).of_le (by simp)
  · exact contDiff_cylD2Psi.of_le (by simp)
  · exact ((contDiff_const.mul contDiff_cylPsi).mul
      (Real.contDiff_cos.comp (coord2ProjL 0).contDiff)).of_le (by simp)

private lemma contDiff_cylRotVec (i : Fin 3) : ContDiff ℝ 1 (fun x ↦ cylRotVec x i) := by
  fin_cases i
  · exact ((contDiff_const.mul contDiff_cylD2Psi).mul
      (Real.contDiff_cos.comp (coord2ProjL 0).contDiff)).of_le (by simp)
  · exact ((contDiff_const.mul contDiff_cylD1Psi).neg).of_le (by simp)
  · exact ((contDiff_const.mul contDiff_cylD2Psi).mul
      (Real.contDiff_sin.comp (coord2ProjL 0).contDiff)).of_le (by simp)

private lemma supp_cylDispVec :
    ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), cylDispVec x = 0 := fun x hx ↦ by
  obtain ⟨h0, _, h2⟩ := cylPsi_vanish_outside hx
  ext i; fin_cases i <;> simp [cylDispVec, h0, h2]

private lemma supp_cylRotVec :
    ∀ x ∉ Metric.closedBall (0 : ℝ²) (1 / 2), cylRotVec x = 0 := fun x hx ↦ by
  obtain ⟨_, h1, h2⟩ := cylPsi_vanish_outside hx
  ext i; fin_cases i <;> simp [cylRotVec, h1, h2]

/-- Explicit smooth compactly supported state `(v_0, \vartheta_0) \in \mathcal{A}_{\mathrm{lin}}`
on `unitDiskOpens` exhibiting negative `\mu_c`-slope of `shellBilinFormH3` on
`circularCylinderParam` at `h = 1 / 10`. -/
def th1h3CounterexampleState : AdmissibleSpace unitDiskOpens :=
  WithLp.toLp 2
    (mkShellH10UnitDisk cylDispVec contDiff_cylDispVec supp_cylDispVec,
      mkShellH10UnitDisk cylRotVec contDiff_cylRotVec supp_cylRotVec)

/-- `th1h3CounterexampleState` is nonzero in `AdmissibleSpace unitDiskOpens`. -/
theorem th1h3CounterexampleState_ne_zero : th1h3CounterexampleState ≠ 0 := by
  intro h0
  refine mkShellH10UnitDisk_ne_zero cylDispVec contDiff_cylDispVec supp_cylDispVec ?_
    (congrArg WithLp.fst h0)
  let x₀ : ℝ² := EuclideanSpace.single 0 (1 / 8 : ℝ)
  have hx₀_sq : ‖x₀‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]; simp [x₀]; norm_num
  have hx₀_norm : ‖x₀‖ = 1 / 8 := by nlinarith [norm_nonneg x₀]
  refine ⟨x₀, mem_ball_zero_iff.mpr (by linarith), fun hv ↦ ?_⟩
  have hv1 := congrFun hv 1
  have hd2 : cylD2Psi x₀ = 1 / 8 := by
    rw [cylD2Psi_eq_coord0_on_ball (mem_ball_zero_iff.mpr (by linarith))]; simp [x₀]
  simp only [cylDispVec, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply, hd2] at hv1
  norm_num at hv1

private lemma grad_cylDispVec (x : ℝ²) :
    (Matrix.of fun i α ↦ fderiv ℝ (fun q ↦ cylDispVec q i) x (EuclideanSpace.single α 1)) =
      Matrix.of ![![-(601 * cylD1Psi x * Real.sin (x 0) + 601 * cylPsi x * Real.cos (x 0)),
          -(601 * cylD2Psi x * Real.sin (x 0))],
        ![cylMixedPsi x, fderiv ℝ cylD2Psi x (EuclideanSpace.single 1 1)],
        ![601 * cylD1Psi x * Real.cos (x 0) - 601 * cylPsi x * Real.sin (x 0),
          601 * cylD2Psi x * Real.cos (x 0)]] := by
  have hψ := (contDiff_cylPsi.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
  have h0 := ((hψ.const_mul (601 : ℝ)).fun_mul (hasDeriv_sin_coord0 x)).fun_neg
  have h2 := (hψ.const_mul (601 : ℝ)).fun_mul (hasDeriv_cos_coord0 x)
  ext i α; fin_cases i
  · dsimp only [Matrix.of_apply]
    change fderiv ℝ (fun q ↦ -(601 * cylPsi q * Real.sin (q 0))) x (EuclideanSpace.single α 1) = _
    rw [h0.fderiv]; fin_cases α <;> simp [cylD1Psi, cylD2Psi] <;> ring
  · dsimp only [Matrix.of_apply]
    change fderiv ℝ cylD2Psi x (EuclideanSpace.single α 1) = _
    fin_cases α <;> simp [cylMixedPsi]
  · dsimp only [Matrix.of_apply]
    change fderiv ℝ (fun q ↦ 601 * cylPsi q * Real.cos (q 0)) x (EuclideanSpace.single α 1) = _
    rw [h2.fderiv]; fin_cases α <;> simp [cylD1Psi, cylD2Psi] <;> ring

private lemma grad_cylRotVec (x : ℝ²) :
    (Matrix.of fun i α ↦ fderiv ℝ (fun q ↦ cylRotVec q i) x (EuclideanSpace.single α 1)) =
      Matrix.of ![![601 * cylMixedPsi x * Real.cos (x 0) - 601 * cylD2Psi x * Real.sin (x 0),
          601 * fderiv ℝ cylD2Psi x (EuclideanSpace.single 1 1) * Real.cos (x 0)],
        ![-(601 * fderiv ℝ cylD1Psi x (EuclideanSpace.single 0 1)), -(601 * cylMixedPsi x)],
        ![601 * cylMixedPsi x * Real.sin (x 0) + 601 * cylD2Psi x * Real.cos (x 0),
          601 * fderiv ℝ cylD2Psi x (EuclideanSpace.single 1 1) * Real.sin (x 0)]] := by
  have hd1 := (contDiff_cylD1Psi.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
  have hd2 := (contDiff_cylD2Psi.differentiable (by simp)).differentiableAt.hasFDerivAt (x := x)
  have h0 := (hd2.const_mul (601 : ℝ)).fun_mul (hasDeriv_cos_coord0 x)
  have h1 := (hd1.const_mul (601 : ℝ)).fun_neg
  have h2 := (hd2.const_mul (601 : ℝ)).fun_mul (hasDeriv_sin_coord0 x)
  ext i α; fin_cases i
  · dsimp only [Matrix.of_apply]
    change fderiv ℝ (fun q ↦ 601 * cylD2Psi q * Real.cos (q 0)) x (EuclideanSpace.single α 1) = _
    rw [h0.fderiv]; fin_cases α <;> simp [cylMixedPsi] <;> ring
  · dsimp only [Matrix.of_apply]
    change fderiv ℝ (fun q ↦ -(601 * cylD1Psi q)) x (EuclideanSpace.single α 1) = _
    rw [h1.fderiv]; fin_cases α <;> simp [fderiv_cylD1Psi_one_eq_cylMixedPsi]
  · dsimp only [Matrix.of_apply]
    change fderiv ℝ (fun q ↦ 601 * cylD2Psi q * Real.sin (q 0)) x (EuclideanSpace.single α 1) = _
    rw [h2.fderiv]; fin_cases α <;> simp [cylMixedPsi] <;> ring

private lemma gradTheta0_circularCylinderParam_explicit (x : ℝ²) :
    gradTheta0 circularCylinderParam x =
      Matrix.of ![![Real.cos (x 0), 0, -Real.sin (x 0)],
        ![0, 1, 0], ![Real.sin (x 0), 0, Real.cos (x 0)]] := by
  ext i j; rw [gradTheta0_apply, appendCol_apply]; fin_cases j
  · dsimp only
    simp only [Fin.zero_eta, Fin.isValue, Nat.ofNat_pos, ↓reduceDIte, gradSurfaceMat_apply,
      paramTangent_circularCylinderParam, ↓reduceIte]; fin_cases i <;> simp
  · dsimp only; have hlt : (1 : ℕ) < 2 := by decide
    simp only [Fin.mk_one, Fin.isValue, hlt, ↓reduceDIte, gradSurfaceMat_apply,
      paramTangent_circularCylinderParam, one_ne_zero, ↓reduceIte]; fin_cases i <;> simp
  · dsimp only; have hnlt : ¬ (2 : ℕ) < 2 := by decide
    simp only [Fin.reduceFinMk, hnlt, ↓reduceDIte, unitNormalVec_apply,
      unitNormal_circularCylinderParam]; fin_cases i <;> simp

private lemma inner_infinitesimalRotation_conj {Q A B : Matrix (Fin 3) (Fin 3) ℝ}
    (hQT : Qᵀ * Q = 1) :
    ⟪Matrix.infinitesimalRotation (Q * A * Qᵀ),
      Matrix.infinitesimalRotation (Q * B * Qᵀ)⟫_ℝ =
      ⟪Matrix.infinitesimalRotation A, Matrix.infinitesimalRotation B⟫_ℝ := by
  have hskew : ∀ X : Matrix (Fin 3) (Fin 3) ℝ,
      Matrix.infinitesimalRotation (Q * X * Qᵀ) = Q * Matrix.infinitesimalRotation X * Qᵀ :=
    fun X ↦ by
      rw [Matrix.infinitesimalRotation_def, Matrix.infinitesimalRotation_def, transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc Q, ← Matrix.mul_sub,
        ← Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  rw [hskew A, hskew B, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
  let SA := Matrix.infinitesimalRotation A; let SB := Matrix.infinitesimalRotation B
  calc
    ((Q * SA * Qᵀ)ᵀ * (Q * SB * Qᵀ)).trace
        = ((Q * (SAᵀ * (Qᵀ * Q) * SB)) * Qᵀ).trace := by
          simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = ((Q * (SAᵀ * SB)) * Qᵀ).trace := by rw [hQT, Matrix.mul_one]
    _ = (Qᵀ * (Q * (SAᵀ * SB))).trace := Matrix.trace_mul_comm _ _
    _ = (SAᵀ * SB).trace := by rw [← Matrix.mul_assoc, hQT, Matrix.one_mul]

private lemma norm_sq_infinitesimalRotation_conj {Q A : Matrix (Fin 3) (Fin 3) ℝ}
    (hQT : Qᵀ * Q = 1) :
    ‖Matrix.infinitesimalRotation (Q * A * Qᵀ)‖ ^ 2 = ‖Matrix.infinitesimalRotation A‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    inner_infinitesimalRotation_conj hQT]

private lemma cyl_frame_linStrain_eq (x : ℝ²) :
    let Q := gradTheta0 circularCylinderParam x
    let vGrad := Matrix.of fun i α ↦
      fderiv ℝ (fun q ↦ cylDispVec q i) x (EuclideanSpace.single α 1)
    Qᵀ * linStrainMat (gradSurfaceMat circularCylinderParam x) Q⁻¹ vGrad (cylRotVec x) * Q =
      Matrix.of ![![-(601 * cylPsi x), 0, 0],
        ![cylMixedPsi x, fderiv ℝ cylD2Psi x (EuclideanSpace.single 1 1), 0], ![0, 0, 0]] := by
  intro Q vGrad
  have hQinv : Q⁻¹ = Qᵀ := inv_gradTheta0_circularCylinderParam x
  have hQTQ : Qᵀ * Q = 1 := transpose_mul_gradTheta0_circularCylinderParam x
  rw [linStrainMat_def, hQinv]; simp only [Matrix.mul_assoc, hQTQ, Matrix.mul_one, mul_appendZero]
  have hsurf : gradSurfaceMat circularCylinderParam x =
      Matrix.of ![![Real.cos (x 0), 0], ![0, 1], ![Real.sin (x 0), 0]] := by
    ext i α; rw [gradSurfaceMat_apply, paramTangent_circularCylinderParam]
    fin_cases i <;> fin_cases α <;> simp
  have hQ : Q = _ := gradTheta0_circularCylinderParam_explicit x
  have hvG : vGrad = _ := grad_cylDispVec x
  change appendZero
    (Qᵀ * (vGrad - anti (cylRotVec x) * gradSurfaceMat circularCylinderParam x)) = _
  rw [hQ, hvG, hsurf]
  have hsc := Real.sin_sq_add_cos_sq (x 0)
  ext i j; fin_cases i <;> fin_cases j <;>
    (try (simp [appendZero_apply, Matrix.mul_apply, Fin.sum_univ_three, cylRotVec, anti_apply];
          done))
  · simp only [Fin.zero_eta, Fin.isValue, appendZero_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.ofNat_pos, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, of_apply,
      cons_val_zero, cons_val_one, cons_val, Matrix.sub_apply, cylRotVec, anti_apply]
    linear_combination -(601 * cylPsi x) * hsc
  · simp only [Fin.mk_one, Fin.zero_eta, Fin.isValue, appendZero_apply, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.ofNat_pos, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, of_apply, cons_val_zero, cons_val_one, cons_val, Matrix.sub_apply,
      cylRotVec, anti_apply]; ring
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, appendZero_apply, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.ofNat_pos, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, of_apply, cons_val_zero, cons_val_one, cons_val, Matrix.sub_apply,
      cylRotVec, anti_apply]; ring

private lemma cyl_frame_linCurv_eq (x : ℝ²) :
    let Q := gradTheta0 circularCylinderParam x
    let ϑGrad := Matrix.of fun i α ↦
      fderiv ℝ (fun q ↦ cylRotVec q i) x (EuclideanSpace.single α 1)
    Qᵀ * linCurvMat Q⁻¹ ϑGrad * Q =
      Matrix.of ![![601 * cylMixedPsi x,
          601 * fderiv ℝ cylD2Psi x (EuclideanSpace.single 1 1), 0],
        ![-(601 * fderiv ℝ cylD1Psi x (EuclideanSpace.single 0 1)), -(601 * cylMixedPsi x), 0],
        ![601 * cylD2Psi x, 0, 0]] := by
  intro Q ϑGrad
  have hQinv : Q⁻¹ = Qᵀ := inv_gradTheta0_circularCylinderParam x
  have hQTQ : Qᵀ * Q = 1 := transpose_mul_gradTheta0_circularCylinderParam x
  rw [linCurvMat_def, hQinv]; simp only [Matrix.mul_assoc, hQTQ, Matrix.mul_one, mul_appendZero]
  have hQ : Q = _ := gradTheta0_circularCylinderParam_explicit x
  have hϑG : ϑGrad = _ := grad_cylRotVec x
  change appendZero (Qᵀ * ϑGrad) = _
  rw [hQ, hϑG]
  have hsc := Real.sin_sq_add_cos_sq (x 0)
  ext i j; fin_cases i <;> fin_cases j <;>
    (try (simp [appendZero_apply, Matrix.mul_apply, Fin.sum_univ_three]; done))
  · simp only [Fin.zero_eta, Fin.isValue, appendZero_apply, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.ofNat_pos, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply, of_apply,
      cons_val_zero, cons_val_one, cons_val]
    linear_combination (601 * cylMixedPsi x) * hsc
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, appendZero_apply, Fin.val_one,
      Nat.one_lt_ofNat, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
      of_apply, cons_val_zero, cons_val_one, cons_val]
    linear_combination (601 * fderiv ℝ cylD2Psi x (EuclideanSpace.single 1 1)) * hsc
  · simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue, appendZero_apply, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, Nat.ofNat_pos, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_three,
      transpose_apply, of_apply, cons_val_zero, cons_val_one, cons_val]
    linear_combination (601 * cylD2Psi x) * hsc
  · simp only [Fin.reduceFinMk, Fin.mk_one, Fin.isValue, appendZero_apply, Fin.val_one,
      Nat.one_lt_ofNat, ↓reduceDIte, Matrix.mul_apply, Fin.sum_univ_three, transpose_apply,
      of_apply, cons_val_zero, cons_val_one, cons_val]; ring

private def cylSkewUnit : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -(1 / 2 : ℝ), 0], ![1 / 2, 0, 0], ![0, 0, 0]]

private lemma inner_smul_cylSkewUnit (a b : ℝ) :
    ⟪a • cylSkewUnit, b • cylSkewUnit⟫_ℝ = a * b / 2 := by
  simp only [frobenius_real_inner_eq_sum_mul, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul,
    cylSkewUnit, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma skew_cyl_frame_matrices (a b c d e f : ℝ) :
    let Eh : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![a, 0, 0], ![b, c, 0], ![0, 0, 0]]
    let Kh : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![601 * b, 601 * c, 0], ![d, -(601 * b), 0], ![e, 0, 0]]
    let B0 : Matrix (Fin 3) (Fin 3) ℝ := liftFlat (Matrix.of ![![1, 0], ![0, 0]])
    let Sh : Matrix (Fin 3) (Fin 3) ℝ := Eh * B0 + alternator2Flat * Kh
    f = -600 * b →
      Matrix.infinitesimalRotation Eh = b • cylSkewUnit ∧
      Matrix.infinitesimalRotation Sh = b • cylSkewUnit ∧
      Matrix.infinitesimalRotation (Sh * B0) = f • cylSkewUnit := by
  intro Eh Kh B0 Sh hf
  have hSh : Sh =
      Matrix.of ![![a + d, -(601 * b), 0], ![-600 * b, -(601 * c), 0], ![0, 0, 0]] := by
    ext i j
    have hij : Sh i j = ∑ k : Fin 3, Eh i k * B0 k j +
        ∑ k : Fin 3, alternator2Flat i k * Kh k j := by simp [Sh, Matrix.mul_apply]
    rw [hij]; fin_cases i <;> fin_cases j <;> simp [Eh, Kh, B0, Fin.sum_univ_three]; ring
  have hSB : Sh * B0 = Matrix.of ![![a + d, 0, 0], ![-600 * b, 0, 0], ![0, 0, 0]] := by
    ext i j; have hij : (Sh * B0) i j = ∑ k : Fin 3, Sh i k * B0 k j := Matrix.mul_apply
    rw [hij, hSh]; fin_cases i <;> fin_cases j <;> simp [B0, Fin.sum_univ_three]
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Eh, cylSkewUnit, Matrix.infinitesimalRotation_apply] <;> ring
  · rw [hSh]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [cylSkewUnit, Matrix.infinitesimalRotation_apply] <;> ring
  · rw [hSB, hf]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [cylSkewUnit, Matrix.infinitesimalRotation_apply] <;> ring

private lemma cyl_skew_diff_pointwise (μ lam Lc b₁ b₂ b₃ : ℝ) (x : ℝ²) :
    let vGrad := Matrix.of fun i α ↦
      fderiv ℝ (fun q ↦ cylDispVec q i) x (EuclideanSpace.single α 1)
    let ϑGrad := Matrix.of fun i α ↦
      fderiv ℝ (fun q ↦ cylRotVec q i) x (EuclideanSpace.single α 1)
    let E := linStrainMat (gradSurfaceMat circularCylinderParam x)
      (gradTheta0 circularCylinderParam x)⁻¹ vGrad (cylRotVec x)
    let Kmat := linCurvMat (gradTheta0 circularCylinderParam x)⁻¹ ϑGrad
    shellEnergyH3 μ lam 1 Lc b₁ b₂ b₃ (1 / 10)
        (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x)
        (tensorB circularCylinderParam x) (tensorC circularCylinderParam x) E Kmat -
      shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ (1 / 10)
        (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x)
        (tensorB circularCylinderParam x) (tensorC circularCylinderParam x) E Kmat =
      -((1 / 10 : ℝ) ^ 3 / 24) * cylMixedPsi x ^ 2 := by
  intro vGrad ϑGrad E Kmat
  let Q := gradTheta0 circularCylinderParam x
  let B := tensorB circularCylinderParam x; let C := tensorC circularCylinderParam x
  let B0 : Matrix (Fin 3) (Fin 3) ℝ := liftFlat (Matrix.of ![![1, 0], ![0, 0]])
  let Eh := Qᵀ * E * Q; let Kh := Qᵀ * Kmat * Q; let Sh := Eh * B0 + alternator2Flat * Kh
  have hQTQ : Qᵀ * Q = 1 := transpose_mul_gradTheta0_circularCylinderParam x
  have hQQT : Q * Qᵀ = 1 := gradTheta0_mul_transpose_circularCylinderParam x
  have hE_conj : E = Q * Eh * Qᵀ := by
    calc E = (Q * Qᵀ) * E * (Q * Qᵀ) := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
      _ = Q * Eh * Qᵀ := by simp only [Eh, Matrix.mul_assoc]
  have hK_conj : Kmat = Q * Kh * Qᵀ := by
    calc Kmat = (Q * Qᵀ) * Kmat * (Q * Qᵀ) := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
      _ = Q * Kh * Qᵀ := by simp only [Kh, Matrix.mul_assoc]
  have hB_conj : B = Q * B0 * Qᵀ := tensorB_circularCylinderParam x
  have hC_conj : C = Q * alternator2Flat * Qᵀ := tensorC_circularCylinderParam x
  have hS_conj : E * B + C * Kmat = Q * Sh * Qᵀ := by
    have h1 : E * B = Q * (Eh * B0) * Qᵀ := by
      rw [hE_conj, hB_conj]; simp only [Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc Qᵀ, hQTQ, Matrix.one_mul]
    have h2 : C * Kmat = Q * (alternator2Flat * Kh) * Qᵀ := by
      rw [hC_conj, hK_conj]; simp only [Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc Qᵀ, hQTQ, Matrix.one_mul]
    rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
  have hSB_conj : (E * B + C * Kmat) * B = Q * (Sh * B0) * Qᵀ := by
    rw [hS_conj, hB_conj]; simp only [Matrix.mul_assoc]
    congr 2; rw [← Matrix.mul_assoc Qᵀ, hQTQ, Matrix.one_mul]
  have hdiff :
      shellEnergyH3 μ lam 1 Lc b₁ b₂ b₃ (1 / 10)
          (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x) B C E Kmat -
        shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ (1 / 10)
          (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x) B C E Kmat =
      ((1 / 10 : ℝ) + gaussCurv circularCylinderParam x * (1 / 10 : ℝ) ^ 3 / 12) *
          ‖Matrix.infinitesimalRotation E‖ ^ 2 +
        ((1 / 10 : ℝ) ^ 3 / 12) * ‖Matrix.infinitesimalRotation (E * B + C * Kmat)‖ ^ 2 -
        ((1 / 10 : ℝ) ^ 3 / 3) * meanCurv circularCylinderParam x *
          ⟪Matrix.infinitesimalRotation E,
            Matrix.infinitesimalRotation (E * B + C * Kmat)⟫_ℝ +
        ((1 / 10 : ℝ) ^ 3 / 6) *
          ⟪Matrix.infinitesimalRotation E,
            Matrix.infinitesimalRotation ((E * B + C * Kmat) * B)⟫_ℝ := by
    simp only [shellEnergyH3_def, shellEnergy_def, shellEnergyBilin_def]; ring
  rw [hdiff, gaussCurv_circularCylinderParam, meanCurv_circularCylinderParam,
    congrArg Matrix.infinitesimalRotation hSB_conj,
    congrArg Matrix.infinitesimalRotation hS_conj,
    congrArg Matrix.infinitesimalRotation hE_conj,
    norm_sq_infinitesimalRotation_conj hQTQ, norm_sq_infinitesimalRotation_conj hQTQ,
    inner_infinitesimalRotation_conj hQTQ, inner_infinitesimalRotation_conj hQTQ]
  obtain ⟨hSkE, hSkS, hSkSB⟩ := skew_cyl_frame_matrices
    (-(601 * cylPsi x)) (cylMixedPsi x) (fderiv ℝ cylD2Psi x (EuclideanSpace.single 1 1))
    (-(601 * fderiv ℝ cylD1Psi x (EuclideanSpace.single 0 1))) (601 * cylD2Psi x)
    (-600 * cylMixedPsi x) rfl
  have hEh := cyl_frame_linStrain_eq x; have hKh := cyl_frame_linCurv_eq x
  have hRotE : Matrix.infinitesimalRotation Eh = cylMixedPsi x • cylSkewUnit := by
    dsimp only [Eh]; rw [hEh]; exact hSkE
  have hRotS : Matrix.infinitesimalRotation Sh = cylMixedPsi x • cylSkewUnit := by
    dsimp only [Sh, Eh, Kh, B0]; rw [hEh, hKh]; exact hSkS
  have hRotSB : Matrix.infinitesimalRotation (Sh * B0) =
      (-600 * cylMixedPsi x) • cylSkewUnit := by
    dsimp only [Sh, Eh, Kh, B0]; rw [hEh, hKh]; exact hSkSB
  rw [hRotSB, hRotS, hRotE, ← real_inner_self_eq_norm_sq, inner_smul_cylSkewUnit,
    inner_smul_cylSkewUnit]; ring

private lemma integral_cylMixedPsi_sq_pos :
    0 < ∫ x in (unitDiskOpens : Set ℝ²), cylMixedPsi x ^ 2 := by
  have hcont : Continuous (fun x : ℝ² ↦ cylMixedPsi x ^ 2) :=
    contDiff_cylMixedPsi.continuous.pow 2
  have hint : IntegrableOn (fun x : ℝ² ↦ cylMixedPsi x ^ 2) (unitDiskOpens : Set ℝ²) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ²) 1)).mono_set
      ball_subset_closedBall
  have hnn : 0 ≤ᵐ[volume.restrict (unitDiskOpens : Set ℝ²)] fun x : ℝ² ↦ cylMixedPsi x ^ 2 :=
    Filter.Eventually.of_forall fun x ↦ sq_nonneg (cylMixedPsi x)
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  refine ((isOpen_ne_fun hcont continuous_const).inter unitDiskOpens.isOpen).measure_pos volume
    ⟨0, ?_, mem_ball_self zero_lt_one⟩
  simp [cylMixedPsi_zero]

private lemma cyl_skew_integrand_congr (μ lam Lc b₁ b₂ b₃ : ℝ) (x : ℝ²)
    {E0 K0 : Matrix (Fin 3) (Fin 3) ℝ} {vG ϑG : Matrix (Fin 3) (Fin 2) ℝ} {ϑV : Fin 3 → ℝ}
    (hE : E0 = linStrainMat (gradSurfaceMat circularCylinderParam x)
      (gradTheta0 circularCylinderParam x)⁻¹ vG ϑV)
    (hK : K0 = linCurvMat (gradTheta0 circularCylinderParam x)⁻¹ ϑG)
    (hgd : vG = Matrix.of fun i α ↦ fderiv ℝ (fun q ↦ cylDispVec q i) x
      (EuclideanSpace.single α 1))
    (hvr : ϑV = cylRotVec x)
    (hgr : ϑG = Matrix.of fun i α ↦ fderiv ℝ (fun q ↦ cylRotVec q i) x
      (EuclideanSpace.single α 1)) :
    (shellEnergyH3 μ lam 1 Lc b₁ b₂ b₃ (1 / 10)
        (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x)
        (tensorB circularCylinderParam x) (tensorC circularCylinderParam x) E0 K0 -
      shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ (1 / 10)
        (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x)
        (tensorB circularCylinderParam x) (tensorC circularCylinderParam x) E0 K0) *
      (gradTheta0 circularCylinderParam x).det =
    -((1 / 10 : ℝ) ^ 3 / 24) * cylMixedPsi x ^ 2 := by
  subst hE hK hgd hvr hgr
  rw [det_gradTheta0_circularCylinderParam, mul_one]
  exact cyl_skew_diff_pointwise μ lam Lc b₁ b₂ b₃ x

/-- On `circularCylinderParam` over `unitDiskOpens` at thickness `h = 1 / 10`, the `\mu_c`-slope
`shellBilinFormH3SkewSlope` evaluated at `th1h3CounterexampleState` is strictly negative for all
constitutive parameters `\mu, \lambda, L_c, b_1, b_2, b_3`. -/
theorem shellBilinFormH3SkewSlope_counterexample_neg
    (hy₀ : ∀ x ∈ (unitDiskOpens : Set ℝ²), ContDiffAt ℝ 2 circularCylinderParam x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (unitDiskOpens : Set ℝ²), ‖gradTheta0 circularCylinderParam x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hdet : ∀ x ∈ (unitDiskOpens : Set ℝ²), a₀ ≤ (gradTheta0 circularCylinderParam x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (unitDiskOpens : Set ℝ²),
      max |principalCurv1 circularCylinderParam x|
        |principalCurv2 circularCylinderParam x| ≤ κMax)
    (μ lam Lc b₁ b₂ b₃ : ℝ) :
    shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ (1 / 10)
      th1h3CounterexampleState th1h3CounterexampleState < 0 := by
  have hae :
      (fun x ↦
        (shellEnergyH3 μ lam 1 Lc b₁ b₂ b₃ (1 / 10)
            (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x)
            (tensorB circularCylinderParam x) (tensorC circularCylinderParam x)
            (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet th1h3CounterexampleState) x)
            (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet th1h3CounterexampleState) x) -
          shellEnergyH3 μ lam 0 Lc b₁ b₂ b₃ (1 / 10)
            (gaussCurv circularCylinderParam x) (meanCurv circularCylinderParam x)
            (tensorB circularCylinderParam x) (tensorC circularCylinderParam x)
            (shellL2MatEval (linStrainOp hy₀ hΘ ha₀ hdet th1h3CounterexampleState) x)
            (shellL2MatEval (linCurvOp hy₀ hΘ ha₀ hdet th1h3CounterexampleState) x)) *
          (gradTheta0 circularCylinderParam x).det) =ᵐ[volume.restrict (unitDiskOpens : Set ℝ²)]
      fun x ↦ -((1 / 10 : ℝ) ^ 3 / 24) * cylMixedPsi x ^ 2 := by
    filter_upwards [linStrainOp_apply_ae hy₀ hΘ ha₀ hdet th1h3CounterexampleState,
      linCurvOp_apply_ae hy₀ hΘ ha₀ hdet th1h3CounterexampleState,
      mkShellH10UnitDisk_grad_ae cylDispVec contDiff_cylDispVec supp_cylDispVec,
      mkShellH10UnitDisk_val_ae cylRotVec contDiff_cylRotVec supp_cylRotVec,
      mkShellH10UnitDisk_grad_ae cylRotVec contDiff_cylRotVec supp_cylRotVec] with
      x hE hK hgd hvr hgr
    exact cyl_skew_integrand_congr μ lam Lc b₁ b₂ b₃ x hE hK hgd hvr hgr
  have heval :
      shellBilinFormH3SkewSlope hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ (1 / 10)
        th1h3CounterexampleState th1h3CounterexampleState =
      -((1 / 10 : ℝ) ^ 3 / 24) * ∫ x in (unitDiskOpens : Set ℝ²), cylMixedPsi x ^ 2 :=
    (shellBilinFormH3SkewSlope_self_eq_integral hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃ (1 / 10)
      th1h3CounterexampleState).trans
      ((integral_congr_ae hae).trans (integral_const_mul _ _))
  exact heval.trans_lt (mul_neg_of_neg_of_pos (by norm_num) integral_cylMixedPsi_sq_pos)

/-- For arbitrarily large positive Cosserat couple modulus `\mu_c > M`, the truncated $O(h^3)$
bilinear form on `circularCylinderParam` at `h = 1 / 10` takes a strictly negative value at the
nonzero admissible state `th1h3CounterexampleState`. -/
theorem th1h3_exists_neg_energy_large_muc
    (hy₀ : ∀ x ∈ (unitDiskOpens : Set ℝ²), ContDiffAt ℝ 2 circularCylinderParam x)
    (hΘ : ∃ MΘ : ℝ, ∀ x ∈ (unitDiskOpens : Set ℝ²), ‖gradTheta0 circularCylinderParam x‖ ≤ MΘ)
    {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hdet : ∀ x ∈ (unitDiskOpens : Set ℝ²), a₀ ≤ (gradTheta0 circularCylinderParam x).det)
    (hκ : ∃ κMax : ℝ, ∀ x ∈ (unitDiskOpens : Set ℝ²),
      max |principalCurv1 circularCylinderParam x|
        |principalCurv2 circularCylinderParam x| ≤ κMax)
    (μ lam Lc b₁ b₂ b₃ M : ℝ) :
    ∃ μc : ℝ, M < μc ∧ 0 < μc ∧
      shellBilinFormH3 hy₀ hΘ ha₀ hdet hκ μ lam μc Lc b₁ b₂ b₃ (1 / 10)
        th1h3CounterexampleState th1h3CounterexampleState < 0 :=
  shellBilinFormH3_exists_neg_of_skewSlope_neg hy₀ hΘ ha₀ hdet hκ M
    (shellBilinFormH3SkewSlope_counterexample_neg hy₀ hΘ ha₀ hdet hκ μ lam Lc b₁ b₂ b₃)

end AffineMucAndCounterexample

end Papers.arxiv_2208_04574

end
