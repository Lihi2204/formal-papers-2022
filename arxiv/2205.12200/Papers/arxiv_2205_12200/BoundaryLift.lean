module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Papers.arxiv_2205_12200.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Boundary Forcing Space, Stationary Kawahara Lift, and 1D Sobolev Nonlinearity

Function-space infrastructure, stationary boundary lifting, and bilinear Sobolev estimates for
bounded mild solutions of the boundary-forced Kawahara equation on `I = (0, 1)`, following
Roberto de A. Capistrano-Filho and Isadora Maria de Jesus, *Massera's theorems for a higher order
dispersive system* (`arXiv:2205.12200v1`, *Acta Applicandae Mathematicae* 185, 5 (2023)), proved
under standard Lean axioms.

## Main declarations

* `ContDiffBoundedOne`: the Banach space `C¹_b(ℝ)` of bounded continuously differentiable real
  boundary forcings `φ : ℝ → ℝ` with norm `‖φ‖ = ‖φ‖_{C_b(ℝ)} + ‖φ'‖_{C_b(ℝ)}`, complete metric
  structure, and isometric time-shift operators `ContDiffBoundedOne.shift` /
  `ContDiffBoundedOne.shiftL`.
* `SolutionSpace`, `solutionBall`, `solutionShift`, `solutionShiftL`: the bounded continuous
  trajectory space `X = C_b(ℝ, H²(I))`, closed ball `X_ρ`, and isometric time-translation group.
* `kawaharaLift`, `kawaharaLiftHk`, `kawaharaLiftDerivHk`, `kawaharaLiftProdDerivHk`: stationary
  fifth-order Kawahara boundary lift `A_α(x)` solving `A_α''' - A_α''''' = 0` with exact boundary
  traces `A_α(0) = -1`, `A_α(1) = A_α'(0) = A_α'(1) = 0`, and `A_α''(1) = α A_α''(0)` for
  `|α| < 1`.
* `liftedCoeffA`, `liftedCoeffB`, `liftedForcingF`: lifted variable-coefficient and forcing curves
  in `SolutionSpace`, with norm and time-shift difference bounds.
* `paperQuadraticLift`, `paperQuadraticLiftHk`, `paperQuadraticLift_boundary_discrepancy`: the
  quadratic profile written in Section 2.3 and a formal proof of its Neumann boundary trace
  incompatibility with homogeneous `H²_α(I)` mild solutions, contrasted with `kawaharaLift`.
* `mulHk1L2`, `burgerNonlin`, `advectTerm`, `reactTerm`: continuous bilinear multiplication
  `H¹(I) × L²(I) → L²(I)` and 1D Agmon-Sobolev bounds for `y y_x`, `a y_x`, and `b y`.

## Source correspondence

* Section 1.4 (`main.tex` L183–187, L203): `ContDiffBoundedOne`,
  `norm_contDiffBoundedOne_def`, `SolutionSpace`, `solutionBall`, `mem_solutionBall_iff`.
* Section 2.3 (`main.tex` L380–409, L541–553): `kawaharaLift`, `liftedCoeffA`, `liftedCoeffB`,
  `liftedForcingF`, `norm_liftedCoeffA_le`, `norm_liftedCoeffB_le`, `norm_liftedForcingF_le`,
  `paperQuadraticLift`, `paperQuadraticLift_boundary_discrepancy`.
* Section 2.3 (`main.tex` L436–502) & Section 3.3 (`main.tex` L690–739): `mulHk1L2`,
  `burgerNonlin`, `advectTerm`, `reactTerm`, `norm_burgerNonlin_le`, `norm_burgerNonlin_sub_le`,
  `norm_advectTerm_le`, `norm_reactTerm_le`, and shift-difference estimates.
-/

public noncomputable section

open MeasureTheory Set Filter Topology BoundedContinuousFunction
open scoped Topology ContDiff

namespace Papers.arxiv_2205_12200

/-! ### 1. Boundary forcing Banach space `C¹_b(ℝ)` (`ContDiffBoundedOne`) -/

private def addRightContinuousMap (h : ℝ) : C(ℝ, ℝ) :=
  ⟨fun t ↦ t + h, continuous_id.add continuous_const⟩

private theorem norm_compContinuous_addRight {E : Type*} [SeminormedAddCommGroup E]
    (f : ℝ →ᵇ E) (h : ℝ) : ‖f.compContinuous (addRightContinuousMap h)‖ = ‖f‖ := by
  apply le_antisymm (f.norm_compContinuous_le (addRightContinuousMap h))
  have hinv : (f.compContinuous (addRightContinuousMap h)).compContinuous
      (addRightContinuousMap (-h)) = f := by ext t; simp [addRightContinuousMap]
  calc ‖f‖ = ‖(f.compContinuous (addRightContinuousMap h)).compContinuous
        (addRightContinuousMap (-h))‖ := by rw [hinv]
    _ ≤ ‖f.compContinuous (addRightContinuousMap h)‖ :=
        norm_compContinuous_le _ (addRightContinuousMap (-h))

/-- The Banach space `C¹_b(ℝ)` of bounded continuously differentiable functions `φ : ℝ → ℝ` with
bounded derivative, equipped with the norm `‖φ‖ = sup_t |φ(t)| + sup_t |φ'(t)|`. -/
structure ContDiffBoundedOne : Type where
  /-- Underlying bounded continuous function `φ ∈ C_b(ℝ, ℝ)`. -/
  valBCF : ℝ →ᵇ ℝ
  /-- Underlying bounded continuous derivative `φ' ∈ C_b(ℝ, ℝ)`. -/
  derivBCF : ℝ →ᵇ ℝ
  /-- Pointwise derivative compatibility `HasDerivAt φ (φ'(t)) t` on `ℝ`. -/
  hasDerivAt_valBCF : ∀ t : ℝ, HasDerivAt valBCF (derivBCF t) t

namespace ContDiffBoundedOne

instance instFunLike : FunLike ContDiffBoundedOne ℝ ℝ where
  coe φ := ⇑φ.valBCF
  coe_injective φ ψ h := by
    have hval : φ.valBCF = ψ.valBCF := BoundedContinuousFunction.ext (congrFun h)
    have hder : φ.derivBCF = ψ.derivBCF := BoundedContinuousFunction.ext fun t ↦ by
      rw [← (φ.hasDerivAt_valBCF t).deriv, ← (ψ.hasDerivAt_valBCF t).deriv, hval]
    cases φ; cases ψ; simp only [mk.injEq]; exact ⟨hval, hder⟩

@[simp] theorem coe_valBCF (φ : ContDiffBoundedOne) : (φ.valBCF : ℝ → ℝ) = φ := by rfl
@[simp] theorem valBCF_apply (φ : ContDiffBoundedOne) (t : ℝ) : φ.valBCF t = φ t := by rfl
@[ext] theorem ext {φ ψ : ContDiffBoundedOne} (h : ∀ t, φ t = ψ t) : φ = ψ := DFunLike.ext φ ψ h

theorem hasDerivAt (φ : ContDiffBoundedOne) (t : ℝ) : HasDerivAt φ (φ.derivBCF t) t :=
  φ.hasDerivAt_valBCF t

theorem differentiable (φ : ContDiffBoundedOne) : Differentiable ℝ φ :=
  fun t ↦ (φ.hasDerivAt t).differentiableAt

@[simp] theorem derivBCF_apply (φ : ContDiffBoundedOne) (t : ℝ) : φ.derivBCF t = deriv φ t :=
  ((φ.hasDerivAt t).deriv).symm

theorem deriv_eq_derivBCF (φ : ContDiffBoundedOne) : deriv (φ : ℝ → ℝ) = φ.derivBCF :=
  funext fun t ↦ (φ.derivBCF_apply t).symm

theorem continuous (φ : ContDiffBoundedOne) : Continuous φ := φ.valBCF.continuous

theorem continuous_deriv (φ : ContDiffBoundedOne) : Continuous (deriv φ) := by
  rw [φ.deriv_eq_derivBCF]; exact φ.derivBCF.continuous

theorem contDiff (φ : ContDiffBoundedOne) : ContDiff ℝ 1 φ :=
  contDiff_one_iff_deriv.mpr ⟨φ.differentiable, φ.continuous_deriv⟩

instance instZero : Zero ContDiffBoundedOne := ⟨⟨0, 0, fun t ↦ hasDerivAt_const t (0 : ℝ)⟩⟩
instance instAdd : Add ContDiffBoundedOne :=
  ⟨fun φ ψ ↦ ⟨φ.valBCF + ψ.valBCF, φ.derivBCF + ψ.derivBCF,
    fun t ↦ (φ.hasDerivAt_valBCF t).add (ψ.hasDerivAt_valBCF t)⟩⟩
instance instNeg : Neg ContDiffBoundedOne :=
  ⟨fun φ ↦ ⟨-φ.valBCF, -φ.derivBCF, fun t ↦ (φ.hasDerivAt_valBCF t).neg⟩⟩
instance instSub : Sub ContDiffBoundedOne :=
  ⟨fun φ ψ ↦ ⟨φ.valBCF - ψ.valBCF, φ.derivBCF - ψ.derivBCF,
    fun t ↦ (φ.hasDerivAt_valBCF t).sub (ψ.hasDerivAt_valBCF t)⟩⟩
instance instSMulReal : SMul ℝ ContDiffBoundedOne :=
  ⟨fun c φ ↦ ⟨c • φ.valBCF, c • φ.derivBCF, fun t ↦ (φ.hasDerivAt_valBCF t).const_smul c⟩⟩

instance instIsZeroApply : IsZeroApply ContDiffBoundedOne := ⟨fun _ ↦ by rfl⟩
instance instIsAddApply : IsAddApply ContDiffBoundedOne := ⟨fun _ _ _ ↦ by rfl⟩
instance instIsNegApply : IsNegApply ContDiffBoundedOne := ⟨fun _ _ ↦ by rfl⟩
instance instIsSubApply : IsSubApply ContDiffBoundedOne := ⟨fun _ _ _ ↦ by rfl⟩
instance instIsSMulApplyReal : IsSMulApply ℝ ContDiffBoundedOne := ⟨fun _ _ _ ↦ by rfl⟩

@[simp] theorem valBCF_zero : (0 : ContDiffBoundedOne).valBCF = 0 := by rfl
@[simp] theorem derivBCF_zero : (0 : ContDiffBoundedOne).derivBCF = 0 := by rfl
@[simp] theorem valBCF_add (φ ψ : ContDiffBoundedOne) :
    (φ + ψ).valBCF = φ.valBCF + ψ.valBCF := by rfl
@[simp] theorem derivBCF_add (φ ψ : ContDiffBoundedOne) :
    (φ + ψ).derivBCF = φ.derivBCF + ψ.derivBCF := by rfl
@[simp] theorem valBCF_neg (φ : ContDiffBoundedOne) : (-φ).valBCF = -φ.valBCF := by rfl
@[simp] theorem derivBCF_neg (φ : ContDiffBoundedOne) : (-φ).derivBCF = -φ.derivBCF := by rfl
@[simp] theorem valBCF_sub (φ ψ : ContDiffBoundedOne) :
    (φ - ψ).valBCF = φ.valBCF - ψ.valBCF := by rfl
@[simp] theorem derivBCF_sub (φ ψ : ContDiffBoundedOne) :
    (φ - ψ).derivBCF = φ.derivBCF - ψ.derivBCF := by rfl
@[simp] theorem valBCF_smul (c : ℝ) (φ : ContDiffBoundedOne) :
    (c • φ).valBCF = c • φ.valBCF := by rfl
@[simp] theorem derivBCF_smul (c : ℝ) (φ : ContDiffBoundedOne) :
    (c • φ).derivBCF = c • φ.derivBCF := by rfl

instance instAddCommGroup : AddCommGroup ContDiffBoundedOne where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext t; exact add_assoc (a t) (b t) (c t)
  zero_add a := by ext t; exact zero_add (a t)
  add_zero a := by ext t; exact add_zero (a t)
  neg_add_cancel a := by ext t; exact neg_add_cancel (a t)
  sub_eq_add_neg a b := by ext t; exact sub_eq_add_neg (a t) (b t)
  add_comm a b := by ext t; exact add_comm (a t) (b t)

instance instNormedAddCommGroup : NormedAddCommGroup ContDiffBoundedOne :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun φ ↦ ‖φ.valBCF‖ + ‖φ.derivBCF‖
      map_zero' := by simp [valBCF_zero, derivBCF_zero]
      add_le' := fun φ ψ ↦ by
        simp only [valBCF_add, derivBCF_add]
        linarith [norm_add_le φ.valBCF ψ.valBCF, norm_add_le φ.derivBCF ψ.derivBCF]
      neg' := fun φ ↦ by simp [valBCF_neg, derivBCF_neg]
      eq_zero_of_map_eq_zero' := fun φ h ↦ by
        have h1 : ‖φ.valBCF‖ = 0 :=
          le_antisymm (by linarith [norm_nonneg φ.derivBCF]) (norm_nonneg φ.valBCF)
        exact ext fun t ↦ congrArg (fun f : ℝ →ᵇ ℝ ↦ f t) (norm_eq_zero.mp h1) }
theorem norm_def (φ : ContDiffBoundedOne) : ‖φ‖ = ‖φ.valBCF‖ + ‖φ.derivBCF‖ := by rfl
theorem dist_def (φ ψ : ContDiffBoundedOne) :
    dist φ ψ = ‖φ.valBCF - ψ.valBCF‖ + ‖φ.derivBCF - ψ.derivBCF‖ := by
  rw [dist_eq_norm, norm_def, valBCF_sub, derivBCF_sub]

instance instNormedSpace : NormedSpace ℝ ContDiffBoundedOne where
  one_smul _ := by ext t; simp
  mul_smul _ _ _ := by ext t; simp [mul_assoc]
  smul_zero _ := by ext t; simp
  smul_add _ _ _ := by ext t; simp [mul_add]
  add_smul _ _ _ := by ext t; simp [add_mul]
  zero_smul _ := by ext t; simp
  norm_smul_le c φ := by
    rw [norm_def, norm_def, valBCF_smul, derivBCF_smul, norm_smul, norm_smul, mul_add]

instance instCompleteSpace : CompleteSpace ContDiffBoundedOne := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hlip0 : LipschitzWith 1 (fun φ : ContDiffBoundedOne ↦ φ.valBCF) :=
    LipschitzWith.mk_one fun φ ψ ↦ by
      rw [dist_eq_norm, dist_def]; linarith [norm_nonneg (φ.derivBCF - ψ.derivBCF)]
  have hlip1 : LipschitzWith 1 (fun φ : ContDiffBoundedOne ↦ φ.derivBCF) :=
    LipschitzWith.mk_one fun φ ψ ↦ by
      rw [dist_eq_norm, dist_def]; linarith [norm_nonneg (φ.valBCF - ψ.valBCF)]
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete (hlip0.uniformContinuous.comp_cauchySeq hu)
  obtain ⟨g₁, hg₁⟩ := cauchySeq_tendsto_of_complete (hlip1.uniformContinuous.comp_cauchySeq hu)
  have hunif0 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₀
  have hunif1 := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hg₁
  let g : ContDiffBoundedOne := ⟨g₀, g₁, fun t ↦ hasDerivAt_of_tendstoUniformly hunif1
    (Filter.Eventually.of_forall fun n x ↦ (u n).hasDerivAt_valBCF x)
    (fun x ↦ hunif0.tendsto_at x) t⟩
  refine ⟨g, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp hg₀ (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hg₁ (ε / 2) (half_pos hε)] with n hn0 hn1
  rw [dist_def]; rw [dist_eq_norm] at hn0 hn1
  dsimp only [Function.comp_apply, g] at hn0 hn1 ⊢; linarith

theorem norm_valBCF_le (φ : ContDiffBoundedOne) : ‖φ.valBCF‖ ≤ ‖φ‖ := by
  rw [norm_def]; linarith [norm_nonneg φ.derivBCF]
theorem norm_derivBCF_le (φ : ContDiffBoundedOne) : ‖φ.derivBCF‖ ≤ ‖φ‖ := by
  rw [norm_def]; linarith [norm_nonneg φ.valBCF]
theorem abs_apply_le_valBCF (φ : ContDiffBoundedOne) (t : ℝ) : |φ t| ≤ ‖φ.valBCF‖ := by
  simpa only [Real.norm_eq_abs, valBCF_apply] using φ.valBCF.norm_coe_le_norm t
theorem abs_apply_le_norm (φ : ContDiffBoundedOne) (t : ℝ) : |φ t| ≤ ‖φ‖ :=
  (φ.abs_apply_le_valBCF t).trans φ.norm_valBCF_le
theorem abs_deriv_le_derivBCF (φ : ContDiffBoundedOne) (t : ℝ) : |deriv φ t| ≤ ‖φ.derivBCF‖ := by
  rw [← φ.derivBCF_apply t]; simpa only [Real.norm_eq_abs] using φ.derivBCF.norm_coe_le_norm t
theorem abs_deriv_le_norm (φ : ContDiffBoundedOne) (t : ℝ) : |deriv φ t| ≤ ‖φ‖ :=
  (φ.abs_deriv_le_derivBCF t).trans φ.norm_derivBCF_le

/-- Time-shifted boundary forcing `(φ.shift h)(t) = φ(t + h)`. -/
def shift (φ : ContDiffBoundedOne) (h : ℝ) : ContDiffBoundedOne where
  valBCF := φ.valBCF.compContinuous (addRightContinuousMap h)
  derivBCF := φ.derivBCF.compContinuous (addRightContinuousMap h)
  hasDerivAt_valBCF t := by
    simpa [addRightContinuousMap] using
      (φ.hasDerivAt_valBCF (t + h)).comp t ((hasDerivAt_id t).add_const h)

@[simp] theorem shift_apply (φ : ContDiffBoundedOne) (h t : ℝ) : φ.shift h t = φ (t + h) := by rfl
@[simp] theorem deriv_shift_apply (φ : ContDiffBoundedOne) (h t : ℝ) :
    deriv (φ.shift h) t = deriv φ (t + h) := by
  rw [← (φ.shift h).derivBCF_apply t, ← φ.derivBCF_apply (t + h)]; rfl
@[simp] theorem shift_zero (φ : ContDiffBoundedOne) : φ.shift 0 = φ := by ext t; simp
theorem shift_add (φ : ContDiffBoundedOne) (h₁ h₂ : ℝ) :
    (φ.shift h₁).shift h₂ = φ.shift (h₁ + h₂) := by
  ext t; rw [shift_apply, shift_apply, shift_apply]; congr 1; ring
theorem shift_map_add (φ ψ : ContDiffBoundedOne) (h : ℝ) :
    (φ + ψ).shift h = φ.shift h + ψ.shift h := by ext _; rfl
theorem shift_map_sub (φ ψ : ContDiffBoundedOne) (h : ℝ) :
    (φ - ψ).shift h = φ.shift h - ψ.shift h := by ext _; rfl
theorem shift_map_smul (c : ℝ) (φ : ContDiffBoundedOne) (h : ℝ) :
    (c • φ).shift h = c • φ.shift h := by ext _; rfl
@[simp] theorem norm_valBCF_shift (φ : ContDiffBoundedOne) (h : ℝ) :
    ‖(φ.shift h).valBCF‖ = ‖φ.valBCF‖ := norm_compContinuous_addRight φ.valBCF h
@[simp] theorem norm_derivBCF_shift (φ : ContDiffBoundedOne) (h : ℝ) :
    ‖(φ.shift h).derivBCF‖ = ‖φ.derivBCF‖ := norm_compContinuous_addRight φ.derivBCF h
@[simp] theorem norm_shift (φ : ContDiffBoundedOne) (h : ℝ) : ‖φ.shift h‖ = ‖φ‖ := by
  rw [norm_def, norm_def, norm_valBCF_shift, norm_derivBCF_shift]

/-- Isometric linear equivalence on `ContDiffBoundedOne` induced by `t ↦ t + h`. -/
def shiftL (h : ℝ) : ContDiffBoundedOne ≃ₗᵢ[ℝ] ContDiffBoundedOne where
  toFun φ := φ.shift h
  invFun φ := φ.shift (-h)
  left_inv φ := by dsimp only; rw [shift_add, add_neg_cancel, shift_zero]
  right_inv φ := by dsimp only; rw [shift_add, neg_add_cancel, shift_zero]
  map_add' φ ψ := shift_map_add φ ψ h
  map_smul' c φ := shift_map_smul c φ h
  norm_map' φ := norm_shift φ h

@[simp] theorem shiftL_apply (h : ℝ) (φ : ContDiffBoundedOne) : shiftL h φ = φ.shift h := by rfl
@[simp] theorem shiftL_symm_apply (h : ℝ) (φ : ContDiffBoundedOne) :
    (shiftL h).symm φ = φ.shift (-h) := by rfl

/-- Construct an element of `ContDiffBoundedOne` from a `C¹` function `φ : ℝ → ℝ` with uniform
pointwise bounds on `φ` and `deriv φ`. -/
def ofBounded (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (M₀ M₁ : ℝ)
    (h0 : ∀ t, |φ t| ≤ M₀) (h1 : ∀ t, |deriv φ t| ≤ M₁) : ContDiffBoundedOne where
  valBCF := BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.continuous M₀
    fun t ↦ by simpa only [Real.norm_eq_abs] using h0 t
  derivBCF := BoundedContinuousFunction.ofNormedAddCommGroup (deriv φ)
    (contDiff_one_iff_deriv.mp hφ).2 M₁ fun t ↦ by simpa only [Real.norm_eq_abs] using h1 t
  hasDerivAt_valBCF t := ((contDiff_one_iff_deriv.mp hφ).1 t).hasDerivAt

@[simp] theorem ofBounded_apply (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (M₀ M₁ : ℝ)
    (h0 : ∀ t, |φ t| ≤ M₀) (h1 : ∀ t, |deriv φ t| ≤ M₁) (t : ℝ) :
    ofBounded φ hφ M₀ M₁ h0 h1 t = φ t := by rfl

theorem norm_ofBounded_le (φ : ℝ → ℝ) (hφ : ContDiff ℝ 1 φ) (M₀ M₁ : ℝ)
    (h0 : ∀ t, |φ t| ≤ M₀) (h1 : ∀ t, |deriv φ t| ≤ M₁) :
    ‖ofBounded φ hφ M₀ M₁ h0 h1‖ ≤ M₀ + M₁ := by
  have hM₀ : 0 ≤ M₀ := (abs_nonneg (φ 0)).trans (h0 0)
  have hM₁ : 0 ≤ M₁ := (abs_nonneg (deriv φ 0)).trans (h1 0)
  rw [norm_def]
  exact add_le_add
    (norm_ofNormedAddCommGroup_le hφ.continuous hM₀
      fun t ↦ by simpa only [Real.norm_eq_abs] using h0 t)
    (norm_ofNormedAddCommGroup_le (contDiff_one_iff_deriv.mp hφ).2 hM₁
      fun t ↦ by simpa only [Real.norm_eq_abs] using h1 t)

/-- Constant boundary forcing `t ↦ c` in `ContDiffBoundedOne`. -/
def const (c : ℝ) : ContDiffBoundedOne :=
  ⟨BoundedContinuousFunction.const ℝ c, 0, fun t ↦ hasDerivAt_const t c⟩

@[simp] theorem const_apply (c t : ℝ) : const c t = c := by rfl
@[simp] theorem norm_const (c : ℝ) : ‖const c‖ = |c| := by
  rw [norm_def]
  change ‖BoundedContinuousFunction.const ℝ c‖ + ‖(0 : ℝ →ᵇ ℝ)‖ = |c|
  rw [BoundedContinuousFunction.norm_const_eq c, Real.norm_eq_abs, norm_zero, add_zero]

end ContDiffBoundedOne

/-- Explicit norm formula `‖φ‖ = ‖φ.valBCF‖ + ‖φ.derivBCF‖` on `ContDiffBoundedOne`. -/
theorem norm_contDiffBoundedOne_def (φ : ContDiffBoundedOne) :
    ‖φ‖ = ‖φ.valBCF‖ + ‖φ.derivBCF‖ := ContDiffBoundedOne.norm_def φ

/-! ### 2. Solution space `X = C_b(ℝ, H²(I))` and closed ball `X_ρ` -/

/-- Bounded continuous `H²(I)`-valued trajectory space `X = C_b(ℝ, H²(I))` equipped with the
supremum norm `‖u‖ = sup_{t ∈ ℝ} ‖u(t)‖_{H²(I)}`. -/
abbrev SolutionSpace : Type := ℝ →ᵇ HkSpace 2

/-- Closed ball `X_ρ = {u ∈ X | ‖u‖ ≤ ρ}` in `SolutionSpace`. -/
def solutionBall (ρ : ℝ) : Set SolutionSpace := Metric.closedBall (0 : SolutionSpace) ρ
theorem mem_solutionBall_iff {ρ : ℝ} {u : SolutionSpace} :
    u ∈ solutionBall ρ ↔ ‖u‖ ≤ ρ := by simp [solutionBall, Metric.mem_closedBall, dist_zero_right]
theorem isClosed_solutionBall (ρ : ℝ) : IsClosed (solutionBall ρ) := Metric.isClosed_closedBall
theorem norm_apply_le_of_mem_solutionBall {ρ : ℝ} {u : SolutionSpace}
    (hu : u ∈ solutionBall ρ) (t : ℝ) : ‖u t‖ ≤ ρ :=
  (u.norm_coe_le_norm t).trans (mem_solutionBall_iff.mp hu)

/-- Time translation `(solutionShift h u)(t) = u(t + h)` on `SolutionSpace`. -/
def solutionShift (h : ℝ) (u : SolutionSpace) : SolutionSpace :=
  u.compContinuous (addRightContinuousMap h)
theorem solutionShift_apply (h : ℝ) (u : SolutionSpace) (t : ℝ) :
    solutionShift h u t = u (t + h) := by rfl
@[simp] theorem solutionShift_zero (u : SolutionSpace) : solutionShift 0 u = u := by
  ext t; rw [solutionShift_apply, add_zero]
theorem solutionShift_add (h₁ h₂ : ℝ) (u : SolutionSpace) :
    solutionShift h₂ (solutionShift h₁ u) = solutionShift (h₁ + h₂) u := by
  ext t; rw [solutionShift_apply, solutionShift_apply, solutionShift_apply]; congr 1; ring
theorem solutionShift_map_add (h : ℝ) (u v : SolutionSpace) :
    solutionShift h (u + v) = solutionShift h u + solutionShift h v := by rfl
theorem solutionShift_map_sub (h : ℝ) (u v : SolutionSpace) :
    solutionShift h (u - v) = solutionShift h u - solutionShift h v := by rfl
theorem solutionShift_map_smul (h : ℝ) (c : ℝ) (u : SolutionSpace) :
    solutionShift h (c • u) = c • solutionShift h u := by rfl
theorem norm_solutionShift (h : ℝ) (u : SolutionSpace) : ‖solutionShift h u‖ = ‖u‖ :=
  norm_compContinuous_addRight u h

/-- Isometric linear equivalence on `SolutionSpace` given by time translation `t ↦ t + h`. -/
def solutionShiftL (h : ℝ) : SolutionSpace ≃ₗᵢ[ℝ] SolutionSpace where
  toFun := solutionShift h
  invFun := solutionShift (-h)
  left_inv u := by rw [solutionShift_add, add_neg_cancel, solutionShift_zero]
  right_inv u := by rw [solutionShift_add, neg_add_cancel, solutionShift_zero]
  map_add' := solutionShift_map_add h
  map_smul' c u := solutionShift_map_smul h c u
  norm_map' := norm_solutionShift h
theorem solutionShiftL_apply (h : ℝ) (u : SolutionSpace) :
    solutionShiftL h u = solutionShift h u := by rfl
theorem solutionShiftL_symm_apply (h : ℝ) (u : SolutionSpace) :
    (solutionShiftL h).symm u = solutionShift (-h) u := by rfl

/-! ### 3. Stationary Kawahara boundary lift `A_α(x)` and lifted forcing curves -/

private theorem kawaharaLiftDet_hyperbolic (α : ℝ) :
    kawaharaLiftDet α =
      (2 * Real.cosh 1 - 2 - Real.sinh 1) * (Real.sinh 1 - (1 - α) * (Real.cosh 1 - 1)) -
        (2 * Real.sinh 1 - 1 - Real.cosh 1) * ((Real.cosh 1 - α) - (1 - α) * Real.sinh 1) := by
  have he : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  rw [kawaharaLiftDet_eq, Real.cosh_eq, Real.sinh_eq, Real.exp_neg 1]; field_simp [he]; ring

/-- Quadratic coefficient `c₂(α)` of the stationary Kawahara boundary lift `A_α(x)`. -/
def kawaharaLiftC2 (α : ℝ) : ℝ :=
  -2 * (Real.sinh 1 * Real.sinh 1 - (Real.cosh 1 - 1) * (Real.cosh 1 - α)) / kawaharaLiftDet α
/-- Hyperbolic-cosine coefficient `c₃(α)` of the stationary Kawahara boundary lift `A_α(x)`. -/
def kawaharaLiftC3 (α : ℝ) : ℝ :=
  2 * (Real.sinh 1 - (1 - α) * (Real.cosh 1 - 1)) / kawaharaLiftDet α
/-- Hyperbolic-sine coefficient `c₄(α)` of the stationary Kawahara boundary lift `A_α(x)`. -/
def kawaharaLiftC4 (α : ℝ) : ℝ :=
  -2 * ((Real.cosh 1 - α) - (1 - α) * Real.sinh 1) / kawaharaLiftDet α

/-- Stationary fifth-order Kawahara boundary lift `A_α(x)` solving `A_α''' - A_α''''' = 0` on `ℝ`
with `A_α(0) = -1`, `A_α(1) = A_α'(0) = A_α'(1) = 0`, and `A_α''(1) = α A_α''(0)` (`|α| < 1`). -/
def kawaharaLift (α x : ℝ) : ℝ :=
  -1 + kawaharaLiftC2 α * (x ^ 2 / 2) + kawaharaLiftC3 α * (Real.cosh x - 1) +
    kawaharaLiftC4 α * (Real.sinh x - x)
theorem kawaharaLift_def (α x : ℝ) :
    kawaharaLift α x = -1 + kawaharaLiftC2 α * (x ^ 2 / 2) +
      kawaharaLiftC3 α * (Real.cosh x - 1) + kawaharaLiftC4 α * (Real.sinh x - x) := by rfl

private theorem kawaharaLift_cramer_row1 {α : ℝ} (hα : |α| < 1) :
    kawaharaLiftC2 α * (1 / 2) + kawaharaLiftC3 α * (Real.cosh 1 - 1) +
      kawaharaLiftC4 α * (Real.sinh 1 - 1) = 1 := by
  have hdet : kawaharaLiftDet α ≠ 0 := kawaharaLiftDet_ne_zero hα
  rw [kawaharaLiftC2, kawaharaLiftC3, kawaharaLiftC4]
  field_simp [hdet]; rw [kawaharaLiftDet_hyperbolic α]; ring
private theorem kawaharaLift_cramer_row2 (α : ℝ) :
    kawaharaLiftC2 α + kawaharaLiftC3 α * Real.sinh 1 +
      kawaharaLiftC4 α * (Real.cosh 1 - 1) = 0 := by
  rw [kawaharaLiftC2, kawaharaLiftC3, kawaharaLiftC4]; ring
private theorem kawaharaLift_cramer_row3 (α : ℝ) :
    (1 - α) * kawaharaLiftC2 α + (Real.cosh 1 - α) * kawaharaLiftC3 α +
      Real.sinh 1 * kawaharaLiftC4 α = 0 := by
  rw [kawaharaLiftC2, kawaharaLiftC3, kawaharaLiftC4]; ring

theorem contDiff_kawaharaLift_any (α : ℝ) (n : ℕ∞ω) : ContDiff ℝ n (kawaharaLift α) := by
  unfold kawaharaLift; fun_prop
theorem contDiff_kawaharaLift (α : ℝ) {n : ℕ∞ω} (_hn : n ≤ ∞) : ContDiff ℝ n (kawaharaLift α) :=
  contDiff_kawaharaLift_any α n
theorem contDiff_kawaharaLift_nat (α : ℝ) (k : ℕ) : ContDiff ℝ k (kawaharaLift α) :=
  contDiff_kawaharaLift_any α k

theorem hasDerivAt_kawaharaLift (α x : ℝ) :
    HasDerivAt (kawaharaLift α) (kawaharaLiftC2 α * x + kawaharaLiftC3 α * Real.sinh x +
      kawaharaLiftC4 α * (Real.cosh x - 1)) x := by
  unfold kawaharaLift
  have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    convert ((hasDerivAt_pow 2 x).div_const (2 : ℝ)) using 1; ring
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.cosh y - 1) (Real.sinh x) x := by
    simpa using (Real.hasDerivAt_cosh x).sub_const (1 : ℝ)
  have h3 : HasDerivAt (fun y : ℝ ↦ Real.sinh y - y) (Real.cosh x - 1) x :=
    (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x)
  convert (((hasDerivAt_const x (-1 : ℝ)).add (h1.const_mul (kawaharaLiftC2 α))).add
    (h2.const_mul (kawaharaLiftC3 α))).add (h3.const_mul (kawaharaLiftC4 α)) using 1; ring

theorem deriv_kawaharaLift_eq (α : ℝ) :
    deriv (kawaharaLift α) = fun x ↦
      kawaharaLiftC2 α * x + kawaharaLiftC3 α * Real.sinh x +
        kawaharaLiftC4 α * (Real.cosh x - 1) :=
  funext fun x ↦ (hasDerivAt_kawaharaLift α x).deriv

theorem deriv_kawaharaLift_apply (α x : ℝ) :
    deriv (kawaharaLift α) x = kawaharaLiftC2 α * x + kawaharaLiftC3 α * Real.sinh x +
      kawaharaLiftC4 α * (Real.cosh x - 1) := (hasDerivAt_kawaharaLift α x).deriv

theorem contDiff_deriv_kawaharaLift_any (α : ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (deriv (kawaharaLift α)) := by rw [deriv_kawaharaLift_eq]; fun_prop
theorem contDiff_deriv_kawaharaLift_nat (α : ℝ) (k : ℕ) : ContDiff ℝ k (deriv (kawaharaLift α)) :=
  contDiff_deriv_kawaharaLift_any α k
theorem contDiff_kawaharaLift_mul_deriv_nat (α : ℝ) (k : ℕ) :
    ContDiff ℝ k (fun x ↦ kawaharaLift α x * deriv (kawaharaLift α) x) :=
  (contDiff_kawaharaLift_nat α k).mul (contDiff_deriv_kawaharaLift_nat α k)

private theorem iteratedDeriv_two_kawaharaLift (α : ℝ) :
    iteratedDeriv 2 (kawaharaLift α) = fun x ↦
      kawaharaLiftC2 α + kawaharaLiftC3 α * Real.cosh x + kawaharaLiftC4 α * Real.sinh x := by
  ext x
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, deriv_kawaharaLift_eq]
  have h1 : HasDerivAt (fun y : ℝ ↦ kawaharaLiftC2 α * y) (kawaharaLiftC2 α) x := by
    simpa using (hasDerivAt_id x).const_mul (kawaharaLiftC2 α)
  have h2 := (Real.hasDerivAt_sinh x).const_mul (kawaharaLiftC3 α)
  have h3 : HasDerivAt (fun y : ℝ ↦ kawaharaLiftC4 α * (Real.cosh y - 1))
      (kawaharaLiftC4 α * Real.sinh x) x := by
    have hc : HasDerivAt (fun y : ℝ ↦ Real.cosh y - 1) (Real.sinh x) x := by
      simpa using (Real.hasDerivAt_cosh x).sub_const (1 : ℝ)
    exact hc.const_mul (kawaharaLiftC4 α)
  exact ((h1.add h2).add h3).deriv

private theorem iteratedDeriv_three_kawaharaLift (α : ℝ) :
    iteratedDeriv 3 (kawaharaLift α) = fun x ↦
      kawaharaLiftC3 α * Real.sinh x + kawaharaLiftC4 α * Real.cosh x := by
  ext x
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_two_kawaharaLift]
  have hd : HasDerivAt (fun y ↦ kawaharaLiftC2 α + kawaharaLiftC3 α * Real.cosh y +
      kawaharaLiftC4 α * Real.sinh y)
      (kawaharaLiftC3 α * Real.sinh x + kawaharaLiftC4 α * Real.cosh x) x := by
    convert (((hasDerivAt_const x (kawaharaLiftC2 α)).add
      ((Real.hasDerivAt_cosh x).const_mul (kawaharaLiftC3 α))).add
      ((Real.hasDerivAt_sinh x).const_mul (kawaharaLiftC4 α))) using 1; ring
  exact hd.deriv

private theorem iteratedDeriv_four_kawaharaLift (α : ℝ) :
    iteratedDeriv 4 (kawaharaLift α) = fun x ↦
      kawaharaLiftC3 α * Real.cosh x + kawaharaLiftC4 α * Real.sinh x := by
  ext x; rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_three_kawaharaLift]
  exact (((Real.hasDerivAt_sinh x).const_mul (kawaharaLiftC3 α)).add
    ((Real.hasDerivAt_cosh x).const_mul (kawaharaLiftC4 α))).deriv

private theorem iteratedDeriv_five_kawaharaLift (α : ℝ) :
    iteratedDeriv 5 (kawaharaLift α) = fun x ↦
      kawaharaLiftC3 α * Real.sinh x + kawaharaLiftC4 α * Real.cosh x := by
  ext x; rw [show (5 : ℕ) = 4 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_four_kawaharaLift]
  exact (((Real.hasDerivAt_cosh x).const_mul (kawaharaLiftC3 α)).add
    ((Real.hasDerivAt_sinh x).const_mul (kawaharaLiftC4 α))).deriv

@[simp] theorem kawaharaLift_zero_all (α : ℝ) : kawaharaLift α 0 = -1 := by simp [kawaharaLift]
theorem kawaharaLift_zero {α : ℝ} (_hα : |α| < 1) : kawaharaLift α 0 = -1 :=
  kawaharaLift_zero_all α
theorem kawaharaLift_one {α : ℝ} (hα : |α| < 1) : kawaharaLift α 1 = 0 := by
  rw [kawaharaLift]; linarith [kawaharaLift_cramer_row1 hα]
@[simp] theorem deriv_kawaharaLift_zero (α : ℝ) : deriv (kawaharaLift α) 0 = 0 := by
  simp [deriv_kawaharaLift_apply]
theorem deriv_kawaharaLift_one {α : ℝ} (_hα : |α| < 1) : deriv (kawaharaLift α) 1 = 0 := by
  rw [deriv_kawaharaLift_apply, mul_one]; exact kawaharaLift_cramer_row2 α
theorem iteratedDeriv_two_kawaharaLift_one {α : ℝ} (_hα : |α| < 1) :
    iteratedDeriv 2 (kawaharaLift α) 1 = α * iteratedDeriv 2 (kawaharaLift α) 0 := by
  rw [iteratedDeriv_two_kawaharaLift]
  simp only [Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero, add_zero]
  linarith [kawaharaLift_cramer_row3 α]
theorem kawaharaLift_stationary_ode (α x : ℝ) :
    iteratedDeriv 3 (kawaharaLift α) x - iteratedDeriv 5 (kawaharaLift α) x = 0 := by
  rw [iteratedDeriv_three_kawaharaLift, iteratedDeriv_five_kawaharaLift, sub_self]

/-- Canonical `H^k(I)` embedding of the stationary Kawahara boundary lift `A_α`. -/
def kawaharaLiftHk (α : ℝ) (k : ℕ) : HkSpace k :=
  ofContDiffHk k (kawaharaLift α) (contDiff_kawaharaLift_nat α k)
/-- Canonical `H^k(I)` embedding of the spatial derivative `A_α'`. -/
def kawaharaLiftDerivHk (α : ℝ) (k : ℕ) : HkSpace k :=
  ofContDiffHk k (deriv (kawaharaLift α)) (contDiff_deriv_kawaharaLift_nat α k)
/-- Canonical `H^k(I)` embedding of the product `A_α A_α'`. -/
def kawaharaLiftProdDerivHk (α : ℝ) (k : ℕ) : HkSpace k :=
  ofContDiffHk k (fun x ↦ kawaharaLift α x * deriv (kawaharaLift α) x)
    (contDiff_kawaharaLift_mul_deriv_nat α k)

theorem derivStepL_kawaharaLiftHk (α : ℝ) (k : ℕ) :
    derivStepL k (kawaharaLiftHk α (k + 1)) = kawaharaLiftDerivHk α k := by
  apply valueHkL_injective k; apply Lp.ext_iff.mpr
  have h1 : (valueHkL k (derivStepL k (kawaharaLiftHk α (k + 1))) : ℝ → ℝ) =ᵐ[
      volume.restrict (unitIntervalOpen : Set ℝ)] deriv (kawaharaLift α) := by
    rw [kawaharaLiftHk, derivStepL_ofContDiffHk]
    exact valueHkL_ofContDiffHk_ae k (deriv (kawaharaLift α)) _
  exact h1.trans (valueHkL_ofContDiffHk_ae k (deriv (kawaharaLift α))
    (contDiff_deriv_kawaharaLift_nat α k)).symm

theorem kawaharaDiffL_kawaharaLiftHk (α : ℝ) : kawaharaDiffL (kawaharaLiftHk α 5) = 0 := by
  rw [kawaharaDiffL_apply, kawaharaLiftHk]; apply Lp.ext
  let u5 := ofContDiffHk 5 (kawaharaLift α) (contDiff_kawaharaLift_nat α 5)
  filter_upwards [Lp.coeFn_add (-iteratedDerivLpL 3 5 (by decide) u5)
      (iteratedDerivLpL 5 5 le_rfl u5),
    Lp.coeFn_neg (iteratedDerivLpL 3 5 (by decide) u5),
    iteratedDerivLpL_ofContDiffHk_ae 3 5 (by decide) (kawaharaLift α)
      (contDiff_kawaharaLift_nat α 5),
    iteratedDerivLpL_ofContDiffHk_ae 5 5 le_rfl (kawaharaLift α)
      (contDiff_kawaharaLift_nat α 5),
    Lp.coeFn_zero ℝ 2 (volume.restrict (unitIntervalOpen : Set ℝ))] with x hadd hneg h3x h5x h0
  rw [hadd, Pi.add_apply, hneg, Pi.neg_apply, h3x, h5x, h0, Pi.zero_apply]
  linarith [kawaharaLift_stationary_ode α x]

@[simp] theorem traceZeroL_zero_kawaharaLiftHk (α : ℝ) {k : ℕ} (hk : 0 < k) :
    traceZeroL 0 k hk (kawaharaLiftHk α k) = -1 := by
  rw [kawaharaLiftHk, traceZeroL_ofContDiffHk, iteratedDeriv_zero, kawaharaLift_zero_all]
theorem traceOneL_zero_kawaharaLiftHk {α : ℝ} (hα : |α| < 1) {k : ℕ} (hk : 0 < k) :
    traceOneL 0 k hk (kawaharaLiftHk α k) = 0 := by
  rw [kawaharaLiftHk, traceOneL_ofContDiffHk, iteratedDeriv_zero, kawaharaLift_one hα]
@[simp] theorem traceZeroL_one_kawaharaLiftHk (α : ℝ) {k : ℕ} (hk : 1 < k) :
    traceZeroL 1 k hk (kawaharaLiftHk α k) = 0 := by
  rw [kawaharaLiftHk, traceZeroL_ofContDiffHk, iteratedDeriv_one, deriv_kawaharaLift_zero]
theorem traceOneL_one_kawaharaLiftHk {α : ℝ} (hα : |α| < 1) {k : ℕ} (hk : 1 < k) :
    traceOneL 1 k hk (kawaharaLiftHk α k) = 0 := by
  rw [kawaharaLiftHk, traceOneL_ofContDiffHk, iteratedDeriv_one, deriv_kawaharaLift_one hα]
theorem traceOneL_two_kawaharaLiftHk {α : ℝ} (hα : |α| < 1) {k : ℕ} (hk : 2 < k) :
    traceOneL 2 k hk (kawaharaLiftHk α k) = α * traceZeroL 2 k hk (kawaharaLiftHk α k) := by
  rw [kawaharaLiftHk, traceOneL_ofContDiffHk, traceZeroL_ofContDiffHk]
  exact iteratedDeriv_two_kawaharaLift_one hα

/-- Lifted transport coefficient `a(t) = -φ(t) A_α ∈ X = C_b(ℝ, H²(I))`. -/
def liftedCoeffA (α : ℝ) (φ : ContDiffBoundedOne) : SolutionSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ (-φ t) • kawaharaLiftHk α 2)
    (φ.continuous.neg.smul continuous_const) (‖kawaharaLiftHk α 2‖ * ‖φ.valBCF‖)
    fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_left (φ.abs_apply_le_valBCF t) (norm_nonneg _)
/-- Lifted reaction coefficient `b(t) = -φ(t) A_α' ∈ X = C_b(ℝ, H²(I))`. -/
def liftedCoeffB (α : ℝ) (φ : ContDiffBoundedOne) : SolutionSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t ↦ (-φ t) • kawaharaLiftDerivHk α 2)
    (φ.continuous.neg.smul continuous_const) (‖kawaharaLiftDerivHk α 2‖ * ‖φ.valBCF‖)
    fun t ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_neg, mul_comm]
      exact mul_le_mul_of_nonneg_left (φ.abs_apply_le_valBCF t) (norm_nonneg _)
/-- Lifted inhomogeneous forcing `f(t) = φ'(t) A_α - φ(t)² A_α A_α' ∈ X = C_b(ℝ, H²(I))`. -/
def liftedForcingF (α : ℝ) (φ : ContDiffBoundedOne) : SolutionSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t ↦ (deriv φ t) • kawaharaLiftHk α 2 - (φ t ^ 2) • kawaharaLiftProdDerivHk α 2)
    ((φ.continuous_deriv.smul continuous_const).sub ((φ.continuous.pow 2).smul continuous_const))
    (‖kawaharaLiftHk α 2‖ * ‖φ.derivBCF‖ + ‖kawaharaLiftProdDerivHk α 2‖ * ‖φ.valBCF‖ ^ 2)
    fun t ↦ by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (φ.abs_deriv_le_derivBCF t) (norm_nonneg _)
      · rw [norm_smul, Real.norm_eq_abs, abs_pow, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (φ.abs_apply_le_valBCF t) 2) (norm_nonneg _)

theorem liftedCoeffA_apply (α : ℝ) (φ : ContDiffBoundedOne) (t : ℝ) :
    liftedCoeffA α φ t = (-φ t) • kawaharaLiftHk α 2 := by rfl
theorem liftedCoeffB_apply (α : ℝ) (φ : ContDiffBoundedOne) (t : ℝ) :
    liftedCoeffB α φ t = (-φ t) • kawaharaLiftDerivHk α 2 := by rfl
theorem liftedForcingF_apply (α : ℝ) (φ : ContDiffBoundedOne) (t : ℝ) :
    liftedForcingF α φ t =
      (deriv φ t) • kawaharaLiftHk α 2 - (φ t ^ 2) • kawaharaLiftProdDerivHk α 2 := by rfl

theorem liftedCoeffA_sub (α : ℝ) (φ ψ : ContDiffBoundedOne) :
    liftedCoeffA α (φ - ψ) = liftedCoeffA α φ - liftedCoeffA α ψ := by
  ext t; rw [liftedCoeffA_apply, sub_apply, sub_apply, liftedCoeffA_apply, liftedCoeffA_apply,
    neg_sub, sub_smul, neg_smul, neg_smul]; abel
theorem liftedCoeffB_sub (α : ℝ) (φ ψ : ContDiffBoundedOne) :
    liftedCoeffB α (φ - ψ) = liftedCoeffB α φ - liftedCoeffB α ψ := by
  ext t; rw [liftedCoeffB_apply, sub_apply, sub_apply, liftedCoeffB_apply, liftedCoeffB_apply,
    neg_sub, sub_smul, neg_smul, neg_smul]; abel

@[simp] theorem solutionShift_liftedCoeffA (α : ℝ) (φ : ContDiffBoundedOne) (σ : ℝ) :
    solutionShift σ (liftedCoeffA α φ) = liftedCoeffA α (φ.shift σ) := by ext t; rfl
@[simp] theorem solutionShift_liftedCoeffB (α : ℝ) (φ : ContDiffBoundedOne) (σ : ℝ) :
    solutionShift σ (liftedCoeffB α φ) = liftedCoeffB α (φ.shift σ) := by ext t; rfl
@[simp] theorem solutionShift_liftedForcingF (α : ℝ) (φ : ContDiffBoundedOne) (σ : ℝ) :
    solutionShift σ (liftedForcingF α φ) = liftedForcingF α (φ.shift σ) := by
  ext t; rw [solutionShift_apply, liftedForcingF_apply, liftedForcingF_apply,
    ContDiffBoundedOne.deriv_shift_apply, ContDiffBoundedOne.shift_apply]

theorem norm_liftedCoeffA_le (α : ℝ) (φ : ContDiffBoundedOne) :
    ‖liftedCoeffA α φ‖ ≤ ‖kawaharaLiftHk α 2‖ * ‖φ‖ :=
  (norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
    (mul_le_mul_of_nonneg_left φ.norm_valBCF_le (norm_nonneg _))
theorem norm_liftedCoeffB_le (α : ℝ) (φ : ContDiffBoundedOne) :
    ‖liftedCoeffB α φ‖ ≤ ‖kawaharaLiftDerivHk α 2‖ * ‖φ‖ :=
  (norm_ofNormedAddCommGroup_le _ (by positivity) _).trans
    (mul_le_mul_of_nonneg_left φ.norm_valBCF_le (norm_nonneg _))
theorem norm_liftedForcingF_le_quad (α : ℝ) (φ : ContDiffBoundedOne) :
    ‖liftedForcingF α φ‖ ≤
      ‖kawaharaLiftHk α 2‖ * ‖φ‖ + ‖kawaharaLiftProdDerivHk α 2‖ * ‖φ‖ ^ 2 := by
  refine (norm_ofNormedAddCommGroup_le _ (by positivity) _).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left φ.norm_derivBCF_le (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) φ.norm_valBCF_le 2) (norm_nonneg _)

theorem norm_liftedForcingF_le (α : ℝ) {φ : ContDiffBoundedOne} (hφ : ‖φ‖ ≤ 1) :
    ‖liftedForcingF α φ‖ ≤ (‖kawaharaLiftHk α 2‖ + ‖kawaharaLiftProdDerivHk α 2‖) * ‖φ‖ := by
  have hsq : ‖φ‖ ^ 2 ≤ ‖φ‖ := by
    have hmul : 0 ≤ ‖φ‖ * (1 - ‖φ‖) := mul_nonneg (norm_nonneg φ) (sub_nonneg.mpr hφ); nlinarith
  refine (norm_liftedForcingF_le_quad α φ).trans ?_
  calc ‖kawaharaLiftHk α 2‖ * ‖φ‖ + ‖kawaharaLiftProdDerivHk α 2‖ * ‖φ‖ ^ 2
      ≤ ‖kawaharaLiftHk α 2‖ * ‖φ‖ + ‖kawaharaLiftProdDerivHk α 2‖ * ‖φ‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (norm_nonneg _))
    _ = (‖kawaharaLiftHk α 2‖ + ‖kawaharaLiftProdDerivHk α 2‖) * ‖φ‖ := by ring

theorem norm_liftedCoeffA_sub_le (α : ℝ) (φ ψ : ContDiffBoundedOne) :
    ‖liftedCoeffA α φ - liftedCoeffA α ψ‖ ≤ ‖kawaharaLiftHk α 2‖ * ‖φ - ψ‖ := by
  rw [← liftedCoeffA_sub]; exact norm_liftedCoeffA_le α (φ - ψ)
theorem norm_liftedCoeffB_sub_le (α : ℝ) (φ ψ : ContDiffBoundedOne) :
    ‖liftedCoeffB α φ - liftedCoeffB α ψ‖ ≤ ‖kawaharaLiftDerivHk α 2‖ * ‖φ - ψ‖ := by
  rw [← liftedCoeffB_sub]; exact norm_liftedCoeffB_le α (φ - ψ)

theorem norm_liftedForcingF_sub_le (α : ℝ) (φ ψ : ContDiffBoundedOne) :
    ‖liftedForcingF α φ - liftedForcingF α ψ‖ ≤
      (‖kawaharaLiftHk α 2‖ + (‖φ‖ + ‖ψ‖) * ‖kawaharaLiftProdDerivHk α 2‖) * ‖φ - ψ‖ := by
  have hC : 0 ≤ (‖kawaharaLiftHk α 2‖ +
      (‖φ‖ + ‖ψ‖) * ‖kawaharaLiftProdDerivHk α 2‖) * ‖φ - ψ‖ := by positivity
  rw [BoundedContinuousFunction.norm_le hC]; intro t
  have hd : deriv ⇑(φ - ψ) t = deriv φ t - deriv ψ t := by
    rw [← (φ - ψ).derivBCF_apply, ← φ.derivBCF_apply, ← ψ.derivBCF_apply]; rfl
  have hdiff : (liftedForcingF α φ - liftedForcingF α ψ) t =
      (deriv ⇑(φ - ψ) t) • kawaharaLiftHk α 2 -
        ((φ - ψ) t * (φ t + ψ t)) • kawaharaLiftProdDerivHk α 2 := by
    rw [sub_apply, liftedForcingF_apply, liftedForcingF_apply, hd, sub_apply]
    have hsq : (φ t - ψ t) * (φ t + ψ t) = φ t ^ 2 - ψ t ^ 2 := by ring
    rw [hsq, sub_smul, sub_smul]; abel
  rw [hdiff]; refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(deriv ⇑(φ - ψ) t) • kawaharaLiftHk α 2‖ ≤ ‖kawaharaLiftHk α 2‖ * ‖φ - ψ‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left ((φ - ψ).abs_deriv_le_norm t) (norm_nonneg _)
  have h2 : ‖((φ - ψ) t * (φ t + ψ t)) • kawaharaLiftProdDerivHk α 2‖ ≤
      (‖φ‖ + ‖ψ‖) * ‖kawaharaLiftProdDerivHk α 2‖ * ‖φ - ψ‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hsum : |φ t + ψ t| ≤ ‖φ‖ + ‖ψ‖ :=
      (abs_add_le _ _).trans (add_le_add (φ.abs_apply_le_norm t) (ψ.abs_apply_le_norm t))
    have hprod : |(φ - ψ) t| * |φ t + ψ t| ≤ ‖φ - ψ‖ * (‖φ‖ + ‖ψ‖) :=
      mul_le_mul ((φ - ψ).abs_apply_le_norm t) hsum (abs_nonneg _) (norm_nonneg _)
    calc |(φ - ψ) t| * |φ t + ψ t| * ‖kawaharaLiftProdDerivHk α 2‖
        ≤ ‖φ - ψ‖ * (‖φ‖ + ‖ψ‖) * ‖kawaharaLiftProdDerivHk α 2‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = (‖φ‖ + ‖ψ‖) * ‖kawaharaLiftProdDerivHk α 2‖ * ‖φ - ψ‖ := by ring
  linarith

theorem norm_solutionShift_liftedCoeffA_sub_le (α : ℝ) (φ : ContDiffBoundedOne) (σ : ℝ) :
    ‖solutionShift σ (liftedCoeffA α φ) - liftedCoeffA α φ‖ ≤
      ‖kawaharaLiftHk α 2‖ * ‖φ.shift σ - φ‖ := by
  rw [solutionShift_liftedCoeffA]; exact norm_liftedCoeffA_sub_le α (φ.shift σ) φ
theorem norm_solutionShift_liftedCoeffB_sub_le (α : ℝ) (φ : ContDiffBoundedOne) (σ : ℝ) :
    ‖solutionShift σ (liftedCoeffB α φ) - liftedCoeffB α φ‖ ≤
      ‖kawaharaLiftDerivHk α 2‖ * ‖φ.shift σ - φ‖ := by
  rw [solutionShift_liftedCoeffB]; exact norm_liftedCoeffB_sub_le α (φ.shift σ) φ
theorem norm_solutionShift_liftedForcingF_sub_le (α : ℝ) (φ : ContDiffBoundedOne) (σ : ℝ) :
    ‖solutionShift σ (liftedForcingF α φ) - liftedForcingF α φ‖ ≤
      (‖kawaharaLiftHk α 2‖ + 2 * ‖φ‖ * ‖kawaharaLiftProdDerivHk α 2‖) * ‖φ.shift σ - φ‖ := by
  rw [solutionShift_liftedForcingF]
  refine (norm_liftedForcingF_sub_le α (φ.shift σ) φ).trans_eq ?_
  rw [φ.norm_shift σ]; ring

/-! ### 4. Quadratic profile boundary-trace discrepancy vs. `kawaharaLift` -/

/-- The quadratic boundary-lift profile `((α - 1)/(α + 1)) x² + (2/(α + 1)) x - 1`. -/
def paperQuadraticLift (α x : ℝ) : ℝ :=
  ((α - 1) / (α + 1)) * x ^ 2 + (2 / (α + 1)) * x - 1

theorem paperQuadraticLift_def (α x : ℝ) :
    paperQuadraticLift α x = ((α - 1) / (α + 1)) * x ^ 2 + (2 / (α + 1)) * x - 1 := by rfl
theorem contDiff_paperQuadraticLift (α : ℝ) (k : ℕ) :
    ContDiff ℝ k (paperQuadraticLift α) := by unfold paperQuadraticLift; fun_prop
@[simp] theorem paperQuadraticLift_zero (α : ℝ) : paperQuadraticLift α 0 = -1 := by
  simp [paperQuadraticLift]
theorem paperQuadraticLift_one {α : ℝ} (hα : |α| < 1) : paperQuadraticLift α 1 = 0 := by
  have hden : α + 1 ≠ 0 := by linarith [(abs_lt.mp hα).1]
  rw [paperQuadraticLift]; field_simp [hden]; ring

theorem deriv_paperQuadraticLift_apply (α x : ℝ) :
    deriv (paperQuadraticLift α) x = 2 * ((α - 1) / (α + 1)) * x + 2 / (α + 1) := by
  have hd : HasDerivAt (paperQuadraticLift α)
      (2 * ((α - 1) / (α + 1)) * x + 2 / (α + 1)) x := by
    unfold paperQuadraticLift
    have h1 : HasDerivAt (fun y : ℝ ↦ ((α - 1) / (α + 1)) * y ^ 2)
        (2 * ((α - 1) / (α + 1)) * x) x := by
      convert (hasDerivAt_pow 2 x).const_mul ((α - 1) / (α + 1)) using 1; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ (2 / (α + 1)) * y) (2 / (α + 1)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 / (α + 1))
    convert (h1.add h2).sub (hasDerivAt_const x (1 : ℝ)) using 1; ring
  exact hd.deriv

@[simp] theorem deriv_paperQuadraticLift_zero (α : ℝ) :
    deriv (paperQuadraticLift α) 0 = 2 / (α + 1) := by simp [deriv_paperQuadraticLift_apply]

/-- Canonical `H^k(I)` embedding of `paperQuadraticLift α`. -/
def paperQuadraticLiftHk (α : ℝ) (k : ℕ) : HkSpace k :=
  ofContDiffHk k (paperQuadraticLift α) (contDiff_paperQuadraticLift α k)

theorem paperQuadraticLiftHk_eq_ofContDiffHk (α : ℝ) (k : ℕ) :
    paperQuadraticLiftHk α k =
      ofContDiffHk k (paperQuadraticLift α) (contDiff_paperQuadraticLift α k) := by rfl

/-- For every `|α| < 1`, nonzero boundary datum `φ(t) ≠ 0`, and homogeneous `H²_α(I)` state
`y(t) ∈ hkAlphaSubmodule α 2`:
1. `y_x(0, t) = 0 ≠ (2 / (α + 1)) φ(t)`, and `u_t := y(t) - φ(t) paperQuadraticLiftHk α 2` has
   nonzero Neumann trace `(u_t)_x(0) = -(2 / (α + 1)) φ(t) ≠ 0`;
2. `u_α := y(t) - φ(t) kawaharaLiftHk α 2` satisfies all four boundary conditions of order `< 2`
   (`u_α(0) = φ(t)`, `u_α(1) = 0`, `(u_α)_x(0) = 0`, `(u_α)_x(1) = 0`), and any `H⁵_α(I)` lift
   `w - φ(t) kawaharaLiftHk α 5` also satisfies `(w - φ(t) A_α)_{xx}(1) = α (...)_{xx}(0)`. -/
theorem paperQuadraticLift_boundary_discrepancy {α : ℝ} (hα : |α| < 1)
    (φ : ContDiffBoundedOne) (t : ℝ) (hφt : φ t ≠ 0)
    (y : ℝ → HkSpace 2) (hy : y t ∈ hkAlphaSubmodule α 2) :
    let u_quad : HkSpace 2 := y t - (φ t) • paperQuadraticLiftHk α 2
    let u_kaw : HkSpace 2 := y t - (φ t) • kawaharaLiftHk α 2
    (traceZeroL 1 2 (by decide) (y t) = 0 ∧ (2 / (α + 1)) * φ t ≠ 0) ∧
    (traceZeroL 1 2 (by decide) u_quad = -(2 / (α + 1)) * φ t ∧
      traceZeroL 1 2 (by decide) u_quad ≠ 0) ∧
    (traceZeroL 0 2 (by decide) u_kaw = φ t ∧
      traceOneL 0 2 (by decide) u_kaw = 0 ∧
      traceZeroL 1 2 (by decide) u_kaw = 0 ∧
      traceOneL 1 2 (by decide) u_kaw = 0) ∧
    (∀ w : HkSpace 5, w ∈ hkAlphaSubmodule α 5 →
      traceOneL 2 5 (by decide) (w - (φ t) • kawaharaLiftHk α 5) =
        α * traceZeroL 2 5 (by decide) (w - (φ t) • kawaharaLiftHk α 5)) := by
  have hden_pos : 0 < α + 1 := by linarith [(abs_lt.mp hα).1]
  have hprod_ne : (2 / (α + 1)) * φ t ≠ 0 :=
    mul_ne_zero (div_ne_zero two_ne_zero hden_pos.ne') hφt
  obtain ⟨hy00, hy01, hy10, hy11⟩ := mem_hkAlphaSubmodule_two_iff.mp hy
  have hquad_tr : traceZeroL 1 2 (by decide) (paperQuadraticLiftHk α 2) = 2 / (α + 1) := by
    rw [paperQuadraticLiftHk, traceZeroL_ofContDiffHk, iteratedDeriv_one,
      deriv_paperQuadraticLift_zero]
  have hu_quad :
      traceZeroL 1 2 (by decide) (y t - (φ t) • paperQuadraticLiftHk α 2) =
        -(2 / (α + 1)) * φ t := by
    rw [map_sub, map_smul, hy10, hquad_tr, smul_eq_mul]; ring
  refine ⟨⟨hy10, hprod_ne⟩, ⟨hu_quad, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hu_quad, neg_mul]; exact neg_ne_zero.mpr hprod_ne
  · rw [map_sub, map_smul, hy00, traceZeroL_zero_kawaharaLiftHk α (by decide), smul_eq_mul]; ring
  · rw [map_sub, map_smul, hy01, traceOneL_zero_kawaharaLiftHk hα (by decide), smul_eq_mul]; ring
  · rw [map_sub, map_smul, hy10, traceZeroL_one_kawaharaLiftHk α (by decide), smul_eq_mul]; ring
  · rw [map_sub, map_smul, hy11, traceOneL_one_kawaharaLiftHk hα (by decide), smul_eq_mul]; ring
  · intro w hw
    obtain ⟨_, _, _, _, hw2⟩ :=
      (mem_hkAlphaSubmodule_of_three_le_of_le_five (by decide) le_rfl).mp hw
    rw [map_sub, map_sub, map_smul, map_smul, hw2,
      traceOneL_two_kawaharaLiftHk hα (by decide), smul_eq_mul, smul_eq_mul]; ring

/-- Concrete non-vacuity witness at `α = 0`, `φ ≡ 1`, `y ≡ 0`, `t = 0`:
`0 - 1 • paperQuadraticLiftHk 0 2` has `(u_quad)_x(0) = -2 ≠ 0`, whereas
`0 - 1 • kawaharaLiftHk 0 2` satisfies all Kawahara boundary conditions. -/
theorem paperQuadraticLift_boundary_discrepancy_zero :
    traceZeroL 1 2 (by decide) ((0 : HkSpace 2) - (1 : ℝ) • paperQuadraticLiftHk 0 2) = -2 ∧
      traceZeroL 1 2 (by decide) ((0 : HkSpace 2) - (1 : ℝ) • kawaharaLiftHk 0 2) = 0 := by
  have h := paperQuadraticLift_boundary_discrepancy (α := 0) (by norm_num)
    (ContDiffBoundedOne.const 1) 0 (by simp) (fun _ ↦ 0) (Submodule.zero_mem _)
  refine ⟨?_, h.2.2.1.2.2.1⟩
  have hq := h.2.1.1; simp only [ContDiffBoundedOne.const_apply] at hq; linarith

/-! ### 5. 1D Sobolev bilinear multiplication `H¹(I) × L²(I) → L²(I)` and Agmon estimates -/

private theorem memLp_valueHkOne_mul (w : HkSpace 1) (g : L2Space) :
    MemLp (fun x ↦ valueHkL 1 w x * g x) 2 (volume.restrict (unitIntervalOpen : Set ℝ)) := by
  let μ := volume.restrict (unitIntervalOpen : Set ℝ)
  have hmeas : AEStronglyMeasurable (fun x ↦ valueHkL 1 w x * g x) μ :=
    (Lp.aestronglyMeasurable (valueHkL 1 w)).mul (Lp.aestronglyMeasurable g)
  have hdom : MemLp (fun x ↦ (Real.sqrt 2 * ‖w‖) * ‖g x‖) 2 μ :=
    (Lp.memLp g).norm.const_mul (Real.sqrt 2 * ‖w‖)
  have hrep := iteratedDerivLpL_ae_eq_iteratedRepL 0 1 zero_lt_one w
  rw [iteratedDerivLpL_zero] at hrep; refine hdom.mono' hmeas ?_
  filter_upwards [hrep] with x hx; rw [norm_mul, Real.norm_eq_abs, hx]
  exact mul_le_mul_of_nonneg_right
    (abs_iteratedRepL_le 0 1 zero_lt_one w (Set.projIcc 0 1 zero_le_one x)) (norm_nonneg _)

private def rawMulHk1L2 (w : HkSpace 1) (g : L2Space) : L2Space :=
  (memLp_valueHkOne_mul w g).toLp (fun x ↦ valueHkL 1 w x * g x)
private theorem rawMulHk1L2_ae_eq (w : HkSpace 1) (g : L2Space) :
    (rawMulHk1L2 w g : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ valueHkL 1 w x * g x := (memLp_valueHkOne_mul w g).coeFn_toLp

private theorem norm_rawMulHk1L2_le (w : HkSpace 1) (g : L2Space) :
    ‖rawMulHk1L2 w g‖ ≤ Real.sqrt 2 * ‖w‖ * ‖g‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul (c := Real.sqrt 2 * ‖w‖)
    (f := rawMulHk1L2 w g) (g := g) ?_
  have hrep := iteratedDerivLpL_ae_eq_iteratedRepL 0 1 zero_lt_one w
  rw [iteratedDerivLpL_zero] at hrep
  filter_upwards [rawMulHk1L2_ae_eq w g, hrep] with x hx hwx
  rw [hx, norm_mul, Real.norm_eq_abs, hwx]
  exact mul_le_mul_of_nonneg_right
    (abs_iteratedRepL_le 0 1 zero_lt_one w (Set.projIcc 0 1 zero_le_one x)) (norm_nonneg _)

private def mulHk1L2Linear : HkSpace 1 →ₗ[ℝ] L2Space →ₗ[ℝ] L2Space where
  toFun w :=
    { toFun := fun g ↦ rawMulHk1L2 w g
      map_add' := fun g₁ g₂ ↦ Lp.ext <| by
        filter_upwards [rawMulHk1L2_ae_eq w (g₁ + g₂),
          Lp.coeFn_add (rawMulHk1L2 w g₁) (rawMulHk1L2 w g₂), rawMulHk1L2_ae_eq w g₁,
          rawMulHk1L2_ae_eq w g₂, Lp.coeFn_add g₁ g₂] with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c g ↦ Lp.ext <| by
        simp only [RingHom.id_apply]
        filter_upwards [rawMulHk1L2_ae_eq w (c • g), Lp.coeFn_smul c (rawMulHk1L2 w g),
          rawMulHk1L2_ae_eq w g, Lp.coeFn_smul c g] with x h1 h2 h3 h4
        rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
  map_add' w₁ w₂ := LinearMap.ext fun g ↦ Lp.ext <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hw : (valueHkL 1 (w₁ + w₂) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
        fun x ↦ valueHkL 1 w₁ x + valueHkL 1 w₂ x := by
      rw [map_add]; exact Lp.coeFn_add (valueHkL 1 w₁) (valueHkL 1 w₂)
    filter_upwards [rawMulHk1L2_ae_eq (w₁ + w₂) g,
      Lp.coeFn_add (rawMulHk1L2 w₁ g) (rawMulHk1L2 w₂ g),
      rawMulHk1L2_ae_eq w₁ g, rawMulHk1L2_ae_eq w₂ g, hw] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4, h5, add_mul]
  map_smul' c w := LinearMap.ext fun g ↦ Lp.ext <| by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    have hw : (valueHkL 1 (c • w) : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
        fun x ↦ c * valueHkL 1 w x := by rw [map_smul]; exact Lp.coeFn_smul c (valueHkL 1 w)
    filter_upwards [rawMulHk1L2_ae_eq (c • w) g, Lp.coeFn_smul c (rawMulHk1L2 w g),
      rawMulHk1L2_ae_eq w g, hw] with x h1 h2 h3 h4
    rw [h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul, mul_assoc]

/-- Continuous bilinear pointwise multiplication `H¹(I) →L[ℝ] L²(I) →L[ℝ] L²(I)` induced by the
1D Sobolev embedding `‖w‖_{L^\infty(I)} ≤ √2 ‖w‖_{H¹(I)}`. -/
def mulHk1L2 : HkSpace 1 →L[ℝ] L2Space →L[ℝ] L2Space :=
  LinearMap.mkContinuous₂ mulHk1L2Linear (Real.sqrt 2) fun w g ↦ norm_rawMulHk1L2_le w g

/-- Alias of `mulHk1L2` typed directly on `H1Space`. -/
abbrev mulH1L2 : H1Space →L[ℝ] L2Space →L[ℝ] L2Space := mulHk1L2.comp h1ToHkOneL

theorem mulHk1L2_ae_eq (w : HkSpace 1) (g : L2Space) :
    (mulHk1L2 w g : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ valueHkL 1 w x * g x := rawMulHk1L2_ae_eq w g
theorem norm_mulHk1L2_le (w : HkSpace 1) (g : L2Space) :
    ‖mulHk1L2 w g‖ ≤ Real.sqrt 2 * ‖w‖ * ‖g‖ := norm_rawMulHk1L2_le w g
theorem norm_mulHk1L2_opNorm_le : ‖mulHk1L2‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous₂_norm_le mulHk1L2Linear (Real.sqrt_nonneg 2) _
private theorem norm_lowerOrderHkL_one_le (y : HkSpace 2) : ‖lowerOrderHkL 1 y‖ ≤ ‖y‖ := by
  rw [lowerOrderHkL_apply]; exact TauCeti.Wkp.norm_lowerOrder_le 1 y

/-- Convective Kawahara nonlinearity `y ↦ y y_x` from `H²(I)` to `L²(I)`. -/
def burgerNonlin (y : HkSpace 2) : L2Space :=
  mulHk1L2 (lowerOrderHkL 1 y) (iteratedDerivLpL 1 2 (by decide) y)
/-- Linearized advection term `(a, y) ↦ a y_x` from `H²(I) × H²(I)` to `L²(I)`. -/
def advectTerm (a y : HkSpace 2) : L2Space :=
  mulHk1L2 (lowerOrderHkL 1 a) (iteratedDerivLpL 1 2 (by decide) y)
/-- Linearized reaction term `(b, y) ↦ b y` from `H²(I) × H²(I)` to `L²(I)`. -/
def reactTerm (b y : HkSpace 2) : L2Space :=
  mulHk1L2 (lowerOrderHkL 1 b) (valueHkL 2 y)

theorem burgerNonlin_def (y : HkSpace 2) :
    burgerNonlin y = mulHk1L2 (lowerOrderHkL 1 y) (iteratedDerivLpL 1 2 (by decide) y) := by rfl
theorem advectTerm_def (a y : HkSpace 2) :
    advectTerm a y = mulHk1L2 (lowerOrderHkL 1 a) (iteratedDerivLpL 1 2 (by decide) y) := by rfl
theorem reactTerm_def (b y : HkSpace 2) :
    reactTerm b y = mulHk1L2 (lowerOrderHkL 1 b) (valueHkL 2 y) := by rfl
private theorem valueHkL_one_lowerOrderHkL_one (y : HkSpace 2) :
    valueHkL 1 (lowerOrderHkL 1 y) = valueHkL 2 y := by
  rw [valueHkL_apply, valueHkL_apply, lowerOrderHkL_apply, ← TauCeti.Wkp.value_succ 1 y]

theorem burgerNonlin_ae_eq (y : HkSpace 2) :
    (burgerNonlin y : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ valueHkL 2 y x * iteratedDerivLpL 1 2 (by decide) y x := by
  have h := mulHk1L2_ae_eq (lowerOrderHkL 1 y) (iteratedDerivLpL 1 2 (by decide) y)
  rwa [valueHkL_one_lowerOrderHkL_one] at h
theorem advectTerm_ae_eq (a y : HkSpace 2) :
    (advectTerm a y : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ valueHkL 2 a x * iteratedDerivLpL 1 2 (by decide) y x := by
  have h := mulHk1L2_ae_eq (lowerOrderHkL 1 a) (iteratedDerivLpL 1 2 (by decide) y)
  rwa [valueHkL_one_lowerOrderHkL_one] at h
theorem reactTerm_ae_eq (b y : HkSpace 2) :
    (reactTerm b y : ℝ → ℝ) =ᵐ[volume.restrict (unitIntervalOpen : Set ℝ)]
      fun x ↦ valueHkL 2 b x * valueHkL 2 y x := by
  have h := mulHk1L2_ae_eq (lowerOrderHkL 1 b) (valueHkL 2 y)
  rwa [valueHkL_one_lowerOrderHkL_one] at h

theorem advectTerm_sub_left (a₁ a₂ y : HkSpace 2) :
    advectTerm (a₁ - a₂) y = advectTerm a₁ y - advectTerm a₂ y := by simp [advectTerm, map_sub]
theorem advectTerm_sub_right (a y₁ y₂ : HkSpace 2) :
    advectTerm a (y₁ - y₂) = advectTerm a y₁ - advectTerm a y₂ := by simp [advectTerm, map_sub]
theorem reactTerm_sub_left (b₁ b₂ y : HkSpace 2) :
    reactTerm (b₁ - b₂) y = reactTerm b₁ y - reactTerm b₂ y := by simp [reactTerm, map_sub]
theorem reactTerm_sub_right (b y₁ y₂ : HkSpace 2) :
    reactTerm b (y₁ - y₂) = reactTerm b y₁ - reactTerm b y₂ := by simp [reactTerm, map_sub]

theorem norm_burgerNonlin_le (y : HkSpace 2) : ‖burgerNonlin y‖ ≤ Real.sqrt 2 * ‖y‖ ^ 2 := by
  calc ‖burgerNonlin y‖
      ≤ Real.sqrt 2 * ‖lowerOrderHkL 1 y‖ * ‖iteratedDerivLpL 1 2 (by decide) y‖ :=
        norm_mulHk1L2_le _ _
    _ ≤ Real.sqrt 2 * ‖y‖ * ‖y‖ := by
        gcongr
        · exact norm_lowerOrderHkL_one_le y
        · exact norm_iteratedDerivLpL_apply_le 1 2 (by decide) y
    _ = Real.sqrt 2 * ‖y‖ ^ 2 := by ring

theorem norm_burgerNonlin_sub_le (y z : HkSpace 2) :
    ‖burgerNonlin y - burgerNonlin z‖ ≤ Real.sqrt 2 * ‖y - z‖ * ‖y + z‖ := by
  let L₀ := lowerOrderHkL 1; let L₁ := iteratedDerivLpL 1 2 (by decide)
  have hdecomp : burgerNonlin y - burgerNonlin z =
      (1 / 2 : ℝ) • (mulHk1L2 (L₀ (y - z)) (L₁ (y + z)) +
        mulHk1L2 (L₀ (y + z)) (L₁ (y - z))) := by
    have hsum : mulHk1L2 (L₀ (y - z)) (L₁ (y + z)) + mulHk1L2 (L₀ (y + z)) (L₁ (y - z)) =
        (2 : ℝ) • (burgerNonlin y - burgerNonlin z) := by
      simp only [burgerNonlin, L₀, L₁, map_sub, map_add, sub_apply, add_apply, two_smul]; abel
    rw [hsum, smul_smul]; norm_num
  rw [hdecomp, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]
  have h1 : ‖mulHk1L2 (L₀ (y - z)) (L₁ (y + z))‖ ≤ Real.sqrt 2 * ‖y - z‖ * ‖y + z‖ := by
    refine (norm_mulHk1L2_le _ _).trans ?_; gcongr
    · exact norm_lowerOrderHkL_one_le (y - z)
    · exact norm_iteratedDerivLpL_apply_le 1 2 (by decide) (y + z)
  have h2 : ‖mulHk1L2 (L₀ (y + z)) (L₁ (y - z))‖ ≤ Real.sqrt 2 * ‖y + z‖ * ‖y - z‖ := by
    refine (norm_mulHk1L2_le _ _).trans ?_; gcongr
    · exact norm_lowerOrderHkL_one_le (y + z)
    · exact norm_iteratedDerivLpL_apply_le 1 2 (by decide) (y - z)
  have hadd := (norm_add_le (mulHk1L2 (L₀ (y - z)) (L₁ (y + z)))
    (mulHk1L2 (L₀ (y + z)) (L₁ (y - z)))).trans (add_le_add h1 h2)
  linarith

theorem norm_advectTerm_le (a y : HkSpace 2) : ‖advectTerm a y‖ ≤ Real.sqrt 2 * ‖a‖ * ‖y‖ := by
  refine (norm_mulHk1L2_le _ _).trans ?_; gcongr
  · exact norm_lowerOrderHkL_one_le a
  · exact norm_iteratedDerivLpL_apply_le 1 2 (by decide) y

theorem norm_advectTerm_sub_le (a₁ a₂ y₁ y₂ : HkSpace 2) :
    ‖advectTerm a₁ y₁ - advectTerm a₂ y₂‖ ≤
      Real.sqrt 2 * ‖a₁‖ * ‖y₁ - y₂‖ + Real.sqrt 2 * ‖a₁ - a₂‖ * ‖y₂‖ := by
  have heq : advectTerm a₁ y₁ - advectTerm a₂ y₂ =
      advectTerm a₁ (y₁ - y₂) + advectTerm (a₁ - a₂) y₂ := by
    rw [advectTerm_sub_right, advectTerm_sub_left]; abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (norm_advectTerm_le a₁ (y₁ - y₂))
    (norm_advectTerm_le (a₁ - a₂) y₂))

theorem norm_reactTerm_le (b y : HkSpace 2) : ‖reactTerm b y‖ ≤ Real.sqrt 2 * ‖b‖ * ‖y‖ := by
  refine (norm_mulHk1L2_le _ _).trans ?_; gcongr
  · exact norm_lowerOrderHkL_one_le b
  · exact norm_valueHkL_apply_le 2 y

theorem norm_reactTerm_sub_le (b₁ b₂ y₁ y₂ : HkSpace 2) :
    ‖reactTerm b₁ y₁ - reactTerm b₂ y₂‖ ≤
      Real.sqrt 2 * ‖b₁‖ * ‖y₁ - y₂‖ + Real.sqrt 2 * ‖b₁ - b₂‖ * ‖y₂‖ := by
  have heq : reactTerm b₁ y₁ - reactTerm b₂ y₂ =
      reactTerm b₁ (y₁ - y₂) + reactTerm (b₁ - b₂) y₂ := by
    rw [reactTerm_sub_right, reactTerm_sub_left]; abel
  rw [heq]
  exact (norm_add_le _ _).trans (add_le_add (norm_reactTerm_le b₁ (y₁ - y₂))
    (norm_reactTerm_le (b₁ - b₂) y₂))

theorem continuous_burgerNonlin : Continuous burgerNonlin :=
  mulHk1L2.isBoundedBilinearMap.continuous.comp
    ((lowerOrderHkL 1).continuous.prodMk (iteratedDerivLpL 1 2 (by decide)).continuous)
theorem continuous_advectTerm :
    Continuous fun p : HkSpace 2 × HkSpace 2 ↦ advectTerm p.1 p.2 :=
  mulHk1L2.isBoundedBilinearMap.continuous.comp
    ((lowerOrderHkL 1).continuous.prodMap (iteratedDerivLpL 1 2 (by decide)).continuous)
theorem continuous_reactTerm :
    Continuous fun p : HkSpace 2 × HkSpace 2 ↦ reactTerm p.1 p.2 :=
  mulHk1L2.isBoundedBilinearMap.continuous.comp
    ((lowerOrderHkL 1).continuous.prodMap (valueHkL 2).continuous)
theorem continuous_burgerNonlin_comp (y : SolutionSpace) :
    Continuous fun s : ℝ ↦ burgerNonlin (y s) := continuous_burgerNonlin.comp y.continuous
theorem continuous_advectTerm_comp (a y : SolutionSpace) :
    Continuous fun s : ℝ ↦ advectTerm (a s) (y s) :=
  continuous_advectTerm.comp (a.continuous.prodMk y.continuous)
theorem continuous_reactTerm_comp (b y : SolutionSpace) :
    Continuous fun s : ℝ ↦ reactTerm (b s) (y s) :=
  continuous_reactTerm.comp (b.continuous.prodMk y.continuous)

end Papers.arxiv_2205_12200
