module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v1), https://arxiv.org/abs/2211.03627v1, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.Analysis.Sobolev.Duality.Riesz
public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import PaperLib.NumericalAnalysis.FiniteElement.UnitIntervalP1
public import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.Wkp.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Dirichlet Sobolev Hilbert Spaces on the Unit Interval `(0, 1)`

Genuine, complete Hilbert-space Dirichlet Sobolev carriers on the unit interval `Ω₁ = (0, 1) ⊆ ℝ`
supporting the 1D Poisson variational formulations in Carlos Uriarte, David Pardo, Ignacio Muga,
and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial Differential Equations
using Neural Networks* (`arXiv:2211.03627v1`):

1. **`DirichletH10`**: `H¹₀(0, 1) = W^{1,2}_0((0, 1))` equipped with the Dirichlet
   energy inner product `⟪u, v⟫ = ∫₀¹ u'(x) v'(x) dx` (`TauCeti.W1p0.dirichletForm`), complete
   and continuously linearly equivalent to `TauCeti.W1p0 volume Ω₁ 2`, with continuous point
   evaluation `dirichletH10EvalAt` and the Dirac functional `diracHalfH10`
   at `x₀ = 1 / 2`, proved not to be represented by any `f ∈ L²(0, 1)`.
2. **`DirichletH2` and `DirichletH2Lap`**: the closed second-order subspace
   `H²(0, 1) ∩ H¹₀(0, 1) ⊆ W^{2,2}((0, 1))`, endowed both with the genuine `H²` graph inner
   product (`DirichletH2`) and with the Laplacian inner product `⟪-u'', -v''⟫_{L²}`
   (`DirichletH2Lap`). The operator `u ↦ -u''` gives a continuous linear equivalence
   `DirichletH2 ≃L[ℝ] L²(0, 1)` and a linear isometry equivalence
   `DirichletH2Lap ≃ₗᵢ[ℝ] L²(0, 1)`. Integration-by-parts identities connect `DirichletH2`,
   `DirichletH10`, and `L²(0, 1)`.

## Main declarations

* `Ω₁`, `setIntegral_Ω₁_eq_intervalIntegral`,
  `inner_unitIntervalL2_eq_intervalIntegral`,
  `abs_intervalRepresentativeL_le_norm_gradient_of_trace_zero`,
  `norm_value_le_norm_gradient_of_trace_zero`,
  `w1p0_norm_value_le_norm_gradient`, `isCoercive_dirichletForm`,
  `dirichletLaplacianCLE`.
* `DirichletH10`, `dirichletH10EquivW1p0`,
  `dirichletH10ValueL`, `dirichletH10DerivL`,
  `dirichletH10Forcing`, `dirichletH10EvalAt`,
  `abs_dirichletH10EvalAt_le`, `diracHalfH10`,
  `not_exists_unitIntervalL2_eq_diracHalfH10`,
  `not_exists_dirichletH10Forcing_eq_diracHalfH10`,
  `diracHalfH10_ne_zero`.
* `dirichletH2Submodule`, `DirichletH2`, `h2ValueL`,
  `firstDerivL`, `secondDerivL`, `negSecondDerivL`,
  `dirichletH2ToH10L`, `norm_le_sqrt17_mul_norm_negSecondDerivL`,
  `negSecondDerivCLE`, `DirichletH2Lap`, `negSecondDerivLIso`,
  `dirichletH2EquivDirichletH2Lap`.
* `intervalIntegral_negSecondDerivL_mul_eq_deriv`,
  `inner_negSecondDerivL_value_eq_inner_dirichletH10`,
  `intervalIntegral_negSecondDerivL_mul_eq_symm`,
  `inner_negSecondDerivL_value_comm`.

## Source correspondence

* `main.tex`:
  * Section 2.4, Example 1: strong, weak, and
    ultraweak spaces `DirichletH2`, `DirichletH2Lap`, `DirichletH10`, `UnitIntervalL2`, and
    integration-by-parts identities.
  * Section 5.3: Dirac delta
    functional `diracHalfH10 ∈ (H¹₀(0, 1))' \ L²(0, 1)`
    (`not_exists_unitIntervalL2_eq_diracHalfH10`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace RealInnerProductSpace

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-- The open unit interval `(0, 1) ⊆ ℝ` as a `TopologicalSpace.Opens ℝ`. -/
abbrev Ω₁ : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

local instance instIsFiniteMeasureΩ₁ : IsFiniteMeasure (volume.restrict (Ω₁ : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Shared Unit-Interval Integrals and 1D Poincaré Bounds -/

/-- The set integral over `Ω₁ = (0, 1)` equals the interval integral `∫ x in 0..1, f x`. -/
theorem setIntegral_Ω₁_eq_intervalIntegral (f : ℝ → ℝ) :
    ∫ x in (Ω₁ : Set ℝ), f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

/-- The `UnitIntervalL2` inner product as an interval integral `∫ x in 0..1, f x * g x`. -/
theorem inner_unitIntervalL2_eq_intervalIntegral (f g : UnitIntervalL2) :
    ⟪f, g⟫_ℝ = ∫ x in (0 : ℝ)..1, f x * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    simp [RCLike.inner_apply, mul_comm])

private lemma intervalIntegral_abs_gradient_le_norm (w : TauCeti.W1p volume Ω₁ 2) :
    ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient w s| ≤ ‖TauCeti.W1p.gradient w‖ := by
  have h := Lp.integral_norm_le_mul_norm (TauCeti.W1p.gradient w)
  simp only [Measure.restrict_apply_univ, Opens.coe_mk, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, ENNReal.one_rpow, ENNReal.toReal_one, one_mul, Real.norm_eq_abs] at h
  rwa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

/-- Pointwise Sobolev bound `|w(t)| ≤ ‖w'‖_{L²}` for `w ∈ W^{1,2}((0, 1))` vanishing at either
endpoint `x = 0` or `x = 1`. -/
theorem abs_intervalRepresentativeL_le_norm_gradient_of_trace_zero
    (w : TauCeti.W1p volume Ω₁ 2)
    (htr : (TauCeti.W1p.intervalTraceL zero_lt_one w).1 = 0 ∨
      (TauCeti.W1p.intervalTraceL zero_lt_one w).2 = 0)
    (t : Icc (0 : ℝ) 1) :
    |TauCeti.W1p.intervalRepresentativeL zero_lt_one w t| ≤ ‖TauCeti.W1p.gradient w‖ := by
  have hint : IntervalIntegrable (TauCeti.W1p.gradient w : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
      ((Lp.memLp (TauCeti.W1p.gradient w)).integrable (by norm_num))
  rcases htr with h0 | h1
  · have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ t
    have h0' : TauCeti.W1p.intervalRepresentativeL zero_lt_one w
        ⟨0, left_mem_Icc.mpr zero_le_one⟩ = 0 := by
      simpa [TauCeti.W1p.intervalTraceL_apply] using h0
    rw [h0', sub_zero] at hftc
    calc |TauCeti.W1p.intervalRepresentativeL zero_lt_one w t|
        = ‖∫ s in (0 : ℝ)..t.1, TauCeti.W1p.gradient w s‖ := by rw [← hftc, Real.norm_eq_abs]
      _ ≤ ∫ s in (0 : ℝ)..t.1, ‖TauCeti.W1p.gradient w s‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.1
      _ = ∫ s in (0 : ℝ)..t.1, |TauCeti.W1p.gradient w s| := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient w s| :=
          intervalIntegral.integral_mono_interval le_rfl t.2.1 t.2.2
            (ae_of_all _ fun _ ↦ abs_nonneg _) hint.abs
      _ ≤ ‖TauCeti.W1p.gradient w‖ := intervalIntegral_abs_gradient_le_norm w
  · have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w
      t ⟨1, right_mem_Icc.mpr zero_le_one⟩
    have h1' : TauCeti.W1p.intervalRepresentativeL zero_lt_one w
        ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
      simpa [TauCeti.W1p.intervalTraceL_apply] using h1
    rw [h1', zero_sub] at hftc
    calc |TauCeti.W1p.intervalRepresentativeL zero_lt_one w t|
        = ‖∫ s in t.1..1, TauCeti.W1p.gradient w s‖ := by
          rw [show TauCeti.W1p.intervalRepresentativeL zero_lt_one w t =
            -∫ s in t.1..1, TauCeti.W1p.gradient w s by linarith, abs_neg, Real.norm_eq_abs]
      _ ≤ ∫ s in t.1..1, ‖TauCeti.W1p.gradient w s‖ :=
          intervalIntegral.norm_integral_le_integral_norm t.2.2
      _ = ∫ s in t.1..1, |TauCeti.W1p.gradient w s| := by simp_rw [Real.norm_eq_abs]
      _ ≤ ∫ s in (0 : ℝ)..1, |TauCeti.W1p.gradient w s| :=
          intervalIntegral.integral_mono_interval t.2.1 t.2.2 le_rfl
            (ae_of_all _ fun _ ↦ abs_nonneg _) hint.abs
      _ ≤ ‖TauCeti.W1p.gradient w‖ := intervalIntegral_abs_gradient_le_norm w

/-- One-dimensional Poincaré bound `‖w‖_{L²} ≤ ‖w'‖_{L²}` for `w ∈ W^{1,2}((0, 1))` with a zero
endpoint trace. -/
theorem norm_value_le_norm_gradient_of_trace_zero (w : TauCeti.W1p volume Ω₁ 2)
    (htr : (TauCeti.W1p.intervalTraceL zero_lt_one w).1 = 0 ∨
      (TauCeti.W1p.intervalTraceL zero_lt_one w).2 = 0) :
    ‖TauCeti.W1p.value w‖ ≤ ‖TauCeti.W1p.gradient w‖ := by
  have hbound : ∀ᵐ x ∂volume.restrict (Ω₁ : Set ℝ),
      ‖TauCeti.W1p.value w x‖ ≤ ‖TauCeti.W1p.gradient w‖ := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w,
      ae_restrict_mem measurableSet_Ioo] with x hval hx
    rw [hval, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx), Real.norm_eq_abs]
    exact abs_intervalRepresentativeL_le_norm_gradient_of_trace_zero w htr
      ⟨x, Ioo_subset_Icc_self hx⟩
  have hle := Lp.norm_le_of_ae_bound (norm_nonneg (TauCeti.W1p.gradient w)) hbound
  have hmeas : (measureUnivNNReal (volume.restrict (Ω₁ : Set ℝ)) : ℝ) = 1 := by
    rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal, Measure.restrict_apply_univ,
      Opens.coe_mk, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  rwa [hmeas, Real.one_rpow, one_mul] at hle

/-- **One-dimensional Poincaré inequality on `W^{1,2}_0((0, 1))`**: `‖u‖_{L²} ≤ ‖u'‖_{L²}`. -/
theorem w1p0_norm_value_le_norm_gradient (u : TauCeti.W1p0 volume Ω₁ 2) :
    ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω₁ 2)‖ ≤
      ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω₁ 2)‖ := by
  apply norm_value_le_norm_gradient_of_trace_zero
  left
  rw [TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.2, Prod.fst_zero]

/-- **Dirichlet form coercivity bound on `W^{1,2}_0((0, 1))`**: `(1 / 2) ‖u‖_{H¹}² ≤ ‖u'‖_{L²}²`. -/
theorem mul_norm_sq_le_dirichletForm_self (u : TauCeti.W1p0 volume Ω₁ 2) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ TauCeti.W1p0.dirichletForm volume Ω₁ u u := by
  have hnorm_sq : ‖u‖ ^ 2 =
      ‖TauCeti.W1p.value (u : TauCeti.W1p volume Ω₁ 2)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω₁ 2)‖ ^ 2 := by
    rw [← Submodule.norm_coe]
    exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (u : TauCeti.W1p volume Ω₁ 2)
  have hpoinc := pow_le_pow_left₀ (norm_nonneg _) (w1p0_norm_value_le_norm_gradient u) 2
  rw [TauCeti.W1p0.dirichletForm_apply_self, hnorm_sq]
  linarith

/-- On `Ω₁ = (0, 1)`, `TauCeti.W1p0.dirichletForm volume Ω₁` is coercive on `W^{1,2}_0((0, 1))`. -/
theorem isCoercive_dirichletForm : IsCoercive (TauCeti.W1p0.dirichletForm volume Ω₁) := by
  refine ⟨1 / 2, by norm_num, fun u ↦ ?_⟩
  rw [mul_assoc, ← sq]
  exact mul_norm_sq_le_dirichletForm_self u

/-- The 1D Dirichlet Laplacian `W^{1,2}_0((0, 1)) ≃L[ℝ] StrongDual ℝ (W^{1,2}_0((0, 1)))` via
Lax–Milgram coercivity of the Dirichlet gradient form. -/
def dirichletLaplacianCLE :
    TauCeti.W1p0 volume Ω₁ 2 ≃L[ℝ] StrongDual ℝ (TauCeti.W1p0 volume Ω₁ 2) :=
  isCoercive_dirichletForm.continuousLinearEquivOfBilin.trans
    (InnerProductSpace.toDual ℝ (TauCeti.W1p0 volume Ω₁ 2)).toContinuousLinearEquiv

/-- Explicit Lax–Milgram composition formula for `dirichletLaplacianCLE`. -/
theorem dirichletLaplacianCLE_def :
    dirichletLaplacianCLE =
      isCoercive_dirichletForm.continuousLinearEquivOfBilin.trans
        (InnerProductSpace.toDual ℝ (TauCeti.W1p0 volume Ω₁ 2)).toContinuousLinearEquiv := by
  rfl

@[grind =]
theorem dirichletLaplacianCLE_apply (u v : TauCeti.W1p0 volume Ω₁ 2) :
    dirichletLaplacianCLE u v =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (u : TauCeti.W1p volume Ω₁ 2) x *
          TauCeti.W1p.gradient (v : TauCeti.W1p volume Ω₁ 2) x := by
  change InnerProductSpace.toDual ℝ (TauCeti.W1p0 volume Ω₁ 2)
      (isCoercive_dirichletForm.continuousLinearEquivOfBilin u) v = _
  rw [InnerProductSpace.toDual_apply_apply, IsCoercive.continuousLinearEquivOfBilin_apply,
    TauCeti.W1p0.dirichletForm_apply, setIntegral_Ω₁_eq_intervalIntegral]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x _ ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-! ### 1. `DirichletH10`: `H¹₀(0, 1)` with the Dirichlet Energy Inner Product -/

/-- `H¹₀(0, 1) = W^{1,2}_0((0, 1))` equipped with the Dirichlet energy inner product
`⟪u, v⟫ = ∫₀¹ u'(x) v'(x) dx`. -/
@[ext]
structure DirichletH10 where
  /-- The underlying `W^{1,2}_0((0, 1))` Sobolev element. -/
  toW1p0 : TauCeti.W1p0 volume Ω₁ 2

namespace DirichletH10

instance : Zero DirichletH10 := ⟨⟨0⟩⟩
instance : Add DirichletH10 := ⟨fun u v ↦ ⟨u.toW1p0 + v.toW1p0⟩⟩
instance : Neg DirichletH10 := ⟨fun u ↦ ⟨-u.toW1p0⟩⟩
instance : Sub DirichletH10 := ⟨fun u v ↦ ⟨u.toW1p0 - v.toW1p0⟩⟩
instance : SMul ℕ DirichletH10 := ⟨fun n u ↦ ⟨n • u.toW1p0⟩⟩
instance : SMul ℤ DirichletH10 := ⟨fun n u ↦ ⟨n • u.toW1p0⟩⟩
instance : SMul ℝ DirichletH10 := ⟨fun c u ↦ ⟨c • u.toW1p0⟩⟩

@[simp] theorem toW1p0_zero : (0 : DirichletH10).toW1p0 = 0 := by rfl
@[simp] theorem toW1p0_add (u v : DirichletH10) : (u + v).toW1p0 = u.toW1p0 + v.toW1p0 := by rfl
@[simp] theorem toW1p0_neg (u : DirichletH10) : (-u).toW1p0 = -u.toW1p0 := by rfl
@[simp] theorem toW1p0_sub (u v : DirichletH10) : (u - v).toW1p0 = u.toW1p0 - v.toW1p0 := by rfl
@[simp] theorem toW1p0_smul (c : ℝ) (u : DirichletH10) : (c • u).toW1p0 = c • u.toW1p0 := by rfl

/-- Injectivity of `DirichletH10.toW1p0`. -/
theorem toW1p0_injective : Function.Injective DirichletH10.toW1p0 :=
  fun _ _ h ↦ DirichletH10.ext h

instance instAddCommGroup : AddCommGroup DirichletH10 :=
  fast_instance% toW1p0_injective.addCommGroup _ toW1p0_zero toW1p0_add toW1p0_neg toW1p0_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ DirichletH10 :=
  fast_instance% toW1p0_injective.module ℝ
    { toFun := toW1p0, map_zero' := toW1p0_zero, map_add' := toW1p0_add } toW1p0_smul

/-- Inner-product core on `DirichletH10` induced by `TauCeti.W1p0.dirichletForm`. -/
@[instance_reducible, expose] def innerCore : InnerProductSpace.Core ℝ DirichletH10 where
  inner u v := TauCeti.W1p0.dirichletForm volume Ω₁ u.toW1p0 v.toW1p0
  conj_inner_symm u v := by
    simp only [conj_trivial, TauCeti.W1p0.dirichletForm_apply]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ real_inner_comm _ _)
  re_inner_nonneg u := by
    rw [RCLike.re_to_real, TauCeti.W1p0.dirichletForm_apply_self]
    exact sq_nonneg _
  definite u hu := by
    rw [TauCeti.W1p0.dirichletForm_apply_self, sq_eq_zero_iff, norm_eq_zero] at hu
    have hval0 : TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Ω₁ 2) = 0 := by
      have hpoinc := w1p0_norm_value_le_norm_gradient u.toW1p0
      rw [hu, norm_zero] at hpoinc
      exact norm_le_zero_iff.mp hpoinc
    apply toW1p0_injective
    apply Subtype.ext
    apply TauCeti.W1p.ext_value
    rw [hval0, toW1p0_zero, ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  add_left u v w := by
    change TauCeti.W1p0.dirichletForm volume Ω₁ (u.toW1p0 + v.toW1p0) w.toW1p0 = _
    simp only [map_add, add_apply]
  smul_left u v r := by
    change TauCeti.W1p0.dirichletForm volume Ω₁ (r • u.toW1p0) v.toW1p0 = _
    simp only [map_smul, smul_apply, smul_eq_mul, conj_trivial]

instance instNormedAddCommGroup : NormedAddCommGroup DirichletH10 :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ DirichletH10 :=
  InnerProductSpace.ofCore innerCore.toCore

/-- Characterization of the `DirichletH10` inner product via `TauCeti.W1p0.dirichletForm`. -/
theorem inner_eq_dirichletForm (u v : DirichletH10) :
    ⟪u, v⟫_ℝ = TauCeti.W1p0.dirichletForm volume Ω₁ u.toW1p0 v.toW1p0 := by
  rfl

/-- Integral representation `⟪u, v⟫ = ∫₀¹ u'(x) v'(x) dx` of the `DirichletH10` inner product. -/
theorem inner_eq_intervalIntegral (u v : DirichletH10) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Ω₁ 2) x *
        TauCeti.W1p.gradient (v.toW1p0 : TauCeti.W1p volume Ω₁ 2) x := by
  rw [inner_eq_dirichletForm, TauCeti.W1p0.dirichletForm_apply, setIntegral_Ω₁_eq_intervalIntegral]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ _ ↦ ?_)
  simp [RCLike.inner_apply, mul_comm]

/-- Squared Dirichlet energy norm `‖u‖² = ‖u'‖_{L²}²`. -/
theorem norm_sq_eq (u : DirichletH10) :
    ‖u‖ ^ 2 = ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_dirichletForm,
    TauCeti.W1p0.dirichletForm_apply_self]

/-- The Dirichlet energy norm equals the `L²(0, 1)` norm of the weak derivative. -/
theorem norm_eq (u : DirichletH10) :
    ‖u‖ = ‖TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq]

/-- Upper comparison against the ambient `W^{1,2}_0` graph norm: `‖u‖ ≤ ‖u.toW1p0‖`. -/
theorem norm_le_norm_toW1p0 (u : DirichletH10) : ‖u‖ ≤ ‖u.toW1p0‖ := by
  rw [norm_eq, ← Submodule.norm_coe]
  exact TauCeti.W1p.norm_gradient_le (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)

/-- Coercive comparison from the ambient `W^{1,2}_0` graph norm: `‖u.toW1p0‖ ≤ √2 ‖u‖`. -/
theorem norm_toW1p0_le (u : DirichletH10) : ‖u.toW1p0‖ ≤ Real.sqrt 2 * ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two, norm_sq_eq,
    ← TauCeti.W1p0.dirichletForm_apply_self]
  linarith [mul_norm_sq_le_dirichletForm_self u.toW1p0]

/-- Integral expression of the ambient `W^{1,2}_0` norm using the continuous representative. -/
theorem norm_toW1p0_sq_eq_intervalIntegral (u : DirichletH10) :
    ‖u.toW1p0‖ ^ 2 = ∫ x in (0 : ℝ)..1,
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)
        (projIcc 0 1 zero_le_one x) ^ 2 +
          TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Ω₁ 2) x ^ 2) := by
  rw [← Submodule.norm_coe]
  exact TauCeti.W1p.norm_sq_eq_intervalIntegral_intervalRepresentativeL zero_lt_one
    (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)

end DirichletH10

/-- Continuous linear equivalence between `DirichletH10` (Dirichlet norm) and
`TauCeti.W1p0 volume Ω₁ 2` (full `H¹` graph norm). -/
def dirichletH10EquivW1p0 : DirichletH10 ≃L[ℝ] TauCeti.W1p0 volume Ω₁ 2 :=
  let toL : DirichletH10 →L[ℝ] TauCeti.W1p0 volume Ω₁ 2 :=
    LinearMap.mkContinuous
      { toFun := DirichletH10.toW1p0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (Real.sqrt 2) DirichletH10.norm_toW1p0_le
  let invL : TauCeti.W1p0 volume Ω₁ 2 →L[ℝ] DirichletH10 :=
    LinearMap.mkContinuous
      { toFun := DirichletH10.mk, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun u ↦ by simpa using DirichletH10.norm_le_norm_toW1p0 ⟨u⟩
  ContinuousLinearEquiv.equivOfInverse toL invL (fun _ ↦ rfl) (fun _ ↦ rfl)

@[grind =]
theorem dirichletH10EquivW1p0_apply (u : DirichletH10) :
    dirichletH10EquivW1p0 u = u.toW1p0 := by
  rfl

@[grind =]
theorem dirichletH10EquivW1p0_symm_apply (u : TauCeti.W1p0 volume Ω₁ 2) :
    dirichletH10EquivW1p0.symm u = ⟨u⟩ := by
  rfl

instance DirichletH10.instCompleteSpace : CompleteSpace DirichletH10 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcov : CauchySeq (fun n ↦ (u n).toW1p0) :=
    dirichletH10EquivW1p0.toContinuousLinearMap.uniformContinuous.comp_cauchySeq hu
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hcov
  refine ⟨⟨v⟩, ?_⟩
  have hfn : (fun n ↦ dirichletH10EquivW1p0.symm (u n).toW1p0) = u := by
    funext n; exact dirichletH10EquivW1p0_symm_apply (u n).toW1p0
  rw [← hfn, show (⟨v⟩ : DirichletH10) = dirichletH10EquivW1p0.symm v from rfl]
  exact (dirichletH10EquivW1p0.symm.continuous.tendsto v).comp hv

instance DirichletH10.instNontrivial : Nontrivial DirichletH10 :=
  let ntw : Nontrivial (TauCeti.W1p0 volume Ω₁ 2) :=
    TauCeti.W1p0.nontrivial_of_nonempty (mu := volume) (Omega := Ω₁) (p := 2) ⟨1 / 2, by norm_num⟩
  let _ := ntw
  dirichletH10EquivW1p0.symm.injective.nontrivial

/-- Continuous `L²(0, 1)` value embedding `DirichletH10 →L[ℝ] UnitIntervalL2`. -/
def dirichletH10ValueL : DirichletH10 →L[ℝ] UnitIntervalL2 :=
  TauCeti.W1p0.valueL.comp dirichletH10EquivW1p0.toContinuousLinearMap

/-- Definitional formula for `dirichletH10ValueL`. -/
theorem dirichletH10ValueL_def :
    dirichletH10ValueL = TauCeti.W1p0.valueL.comp dirichletH10EquivW1p0.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem dirichletH10ValueL_apply (u : DirichletH10) :
    dirichletH10ValueL u = TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Ω₁ 2) := by
  rw [dirichletH10ValueL_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, dirichletH10EquivW1p0_apply, TauCeti.W1p0.valueL_apply]

/-- Continuous weak-derivative map `DirichletH10 →L[ℝ] UnitIntervalL2`. -/
def dirichletH10DerivL : DirichletH10 →L[ℝ] UnitIntervalL2 :=
  (TauCeti.W1p0.gradientL (mu := volume) (Omega := Ω₁) (p := 2)).comp
    dirichletH10EquivW1p0.toContinuousLinearMap

/-- Definitional formula for `dirichletH10DerivL`. -/
theorem dirichletH10DerivL_def :
    dirichletH10DerivL =
      (TauCeti.W1p0.gradientL (mu := volume) (Omega := Ω₁) (p := 2)).comp
        dirichletH10EquivW1p0.toContinuousLinearMap := by
  rfl

@[simp, grind =]
theorem dirichletH10DerivL_apply (u : DirichletH10) :
    dirichletH10DerivL u = TauCeti.W1p.gradient (u.toW1p0 : TauCeti.W1p volume Ω₁ 2) := by
  rw [dirichletH10DerivL_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, dirichletH10EquivW1p0_apply, TauCeti.W1p0.gradientL_apply]

/-- Continuous forcing functional `v ↦ ⟪f, v⟫_{L²}` induced by `f : UnitIntervalL2` on
`DirichletH10`. -/
def dirichletH10Forcing (f : UnitIntervalL2) : StrongDual ℝ DirichletH10 :=
  (innerSL ℝ f).comp dirichletH10ValueL

@[simp, grind =]
theorem dirichletH10Forcing_apply (f : UnitIntervalL2) (u : DirichletH10) :
    dirichletH10Forcing f u =
      ⟪f, TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)⟫_ℝ := by
  rw [dirichletH10Forcing, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    dirichletH10ValueL_apply]

/-- Continuous point evaluation functional `u ↦ u(x₀)` on `DirichletH10` for `x₀ ∈ [0, 1]`. -/
def dirichletH10EvalAt (x₀ : Icc (0 : ℝ) 1) : StrongDual ℝ DirichletH10 :=
  ((ContinuousMap.evalCLM ℝ x₀).comp
    (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)).comp
    ((TauCeti.w1p0Submodule volume Ω₁ 2).toSubmodule.subtypeL.comp
      dirichletH10EquivW1p0.toContinuousLinearMap)

/-- Definitional formula for `dirichletH10EvalAt`. -/
theorem dirichletH10EvalAt_def (x₀ : Icc (0 : ℝ) 1) :
    dirichletH10EvalAt x₀ =
      ((ContinuousMap.evalCLM ℝ x₀).comp
        (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)).comp
        ((TauCeti.w1p0Submodule volume Ω₁ 2).toSubmodule.subtypeL.comp
          dirichletH10EquivW1p0.toContinuousLinearMap) := by
  rfl

@[simp, grind =]
theorem dirichletH10EvalAt_apply (x₀ : Icc (0 : ℝ) 1) (u : DirichletH10) :
    dirichletH10EvalAt x₀ u =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (u.toW1p0 : TauCeti.W1p volume Ω₁ 2) x₀ := by
  rw [dirichletH10EvalAt_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, dirichletH10EquivW1p0_apply,
    Submodule.subtypeL_apply, ContinuousMap.evalCLM_apply]

/-- Pointwise Sobolev bound `|u(x₀)| ≤ ‖u‖` on `DirichletH10`. -/
theorem abs_dirichletH10EvalAt_le (x₀ : Icc (0 : ℝ) 1) (u : DirichletH10) :
    |dirichletH10EvalAt x₀ u| ≤ ‖u‖ := by
  rw [dirichletH10EvalAt_apply, DirichletH10.norm_eq]
  apply abs_intervalRepresentativeL_le_norm_gradient_of_trace_zero
  left
  rw [TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one u.toW1p0.2,
    Prod.fst_zero]

/-- The Dirac delta functional `δ_{1/2}(v) = v(1 / 2)` in `StrongDual ℝ DirichletH10`. -/
def diracHalfH10 : StrongDual ℝ DirichletH10 :=
  dirichletH10EvalAt ⟨1 / 2, by norm_num⟩

/-- Definitional formula for `diracHalfH10`. -/
theorem diracHalfH10_def :
    diracHalfH10 = dirichletH10EvalAt ⟨1 / 2, by norm_num⟩ := by
  rfl

@[simp, grind =]
theorem diracHalfH10_apply (u : DirichletH10) :
    diracHalfH10 u =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)
        ⟨1 / 2, by norm_num⟩ := by
  rw [diracHalfH10_def, dirichletH10EvalAt_apply]

private def centerBumpFun (r : ℝ) (hr0 : 0 < r) : ContDiffBump (1 / 2 : ℝ) :=
  ⟨r / 2, r, half_pos hr0, by linarith⟩

private lemma centerBumpFun_tsupport_subset {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    tsupport (centerBumpFun r hr0) ⊆ (Ω₁ : Set ℝ) := by
  rw [(centerBumpFun r hr0).tsupport_eq]
  intro x hx
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
  have hrOut : (centerBumpFun r hr0).rOut = r := rfl
  rw [hrOut] at hx
  exact ⟨by linarith, by linarith⟩

private def centerBumpTestFun (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1 / 2) : 𝓓(Ω₁, ℝ) :=
  ⟨centerBumpFun r hr0, (centerBumpFun r hr0).contDiff, (centerBumpFun r hr0).hasCompactSupport,
    centerBumpFun_tsupport_subset hr0 hr1⟩

private def dirichletH10CenterBump (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1 / 2) : DirichletH10 :=
  ⟨⟨TauCeti.W1p.ofTestFunctionₗ volume Ω₁ 2 (centerBumpTestFun r hr0 hr1),
    TauCeti.W1p.ofTestFunctionₗ_mem_w1p0Submodule (centerBumpTestFun r hr0 hr1)⟩⟩

private lemma dirichletH10CenterBump_eval (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    diracHalfH10 (dirichletH10CenterBump r hr0 hr1) = 1 := by
  let b := centerBumpFun r hr0
  let φ := centerBumpTestFun r hr0 hr1
  let w : TauCeti.W1p volume Ω₁ 2 := TauCeti.W1p.ofTestFunctionₗ volume Ω₁ 2 φ
  let wc : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ b t.1, b.continuous.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w = wc := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one w wc]
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω₁) (p := 2) φ,
      ae_restrict_mem measurableSet_Ioo] with x hx hmx
    change TauCeti.W1p.value w x = b (projIcc 0 1 zero_le_one x)
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx)]
    exact hx
  rw [diracHalfH10_apply]
  change TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨1 / 2, by norm_num⟩ = 1
  rw [hrep]
  exact b.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hr0).le)

private lemma dirichletH10CenterBump_norm_sq_le (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ‖dirichletH10ValueL (dirichletH10CenterBump r hr0 hr1)‖ ^ 2 ≤ 2 * r := by
  let b := centerBumpFun r hr0
  let φ := centerBumpTestFun r hr0 hr1
  let w : TauCeti.W1p volume Ω₁ 2 := TauCeti.W1p.ofTestFunctionₗ volume Ω₁ 2 φ
  rw [dirichletH10ValueL_apply]
  change ‖TauCeti.W1p.value w‖ ^ 2 ≤ 2 * r
  rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq]
  have hcongr : ∫ x in (Ω₁ : Set ℝ), (TauCeti.W1p.value w x) ^ 2 =
      ∫ x in (Ω₁ : Set ℝ), (b x) ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω₁) (p := 2) φ]
      with x hx
    rw [hx]
    rfl
  rw [hcongr]
  let K : Set ℝ := Metric.closedBall (1 / 2 : ℝ) r
  have hK_sub : K ⊆ (Ω₁ : Set ℝ) := fun x hx ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    exact ⟨by linarith, by linarith⟩
  have hle_ind : ∀ x ∈ (Ω₁ : Set ℝ), (b x) ^ 2 ≤ K.indicator (fun _ ↦ (1 : ℝ)) x := fun x _ ↦ by
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
      nlinarith [b.nonneg (x := x), b.le_one (x := x)]
    · have hb0 : b x = 0 := by
        apply b.zero_of_le_dist
        rw [Metric.mem_closedBall, not_le] at hxK
        exact hxK.le
      rw [Set.indicator_of_notMem hxK, hb0, sq, mul_zero]
  have hb_int : IntegrableOn (fun x ↦ (b x) ^ 2) (Ω₁ : Set ℝ) volume :=
    (b.continuous.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hK_int : IntegrableOn (K.indicator (fun _ ↦ (1 : ℝ))) (Ω₁ : Set ℝ) volume :=
    (integrableOn_const (by simp : volume (Ω₁ : Set ℝ) ≠ ⊤)).indicator measurableSet_closedBall
  calc ∫ x in (Ω₁ : Set ℝ), (b x) ^ 2
      ≤ ∫ x in (Ω₁ : Set ℝ), K.indicator (fun _ ↦ (1 : ℝ)) x :=
        setIntegral_mono_on hb_int hK_int measurableSet_Ioo hle_ind
    _ = ∫ x in K, (1 : ℝ) := by
        rw [setIntegral_indicator measurableSet_closedBall, inter_eq_self_of_subset_right hK_sub]
    _ = volume.real K := by simp
    _ = 2 * r := by rw [Real.volume_real_closedBall]; linarith

/-- **Non-representability of `δ_{1/2}` in `L²(0, 1)`**: no `f : UnitIntervalL2` satisfies
`v(1 / 2) = ⟪f, v⟫_{L²}` for all `v ∈ H¹₀(0, 1)`. -/
theorem not_exists_unitIntervalL2_eq_diracHalfH10 :
    ¬ ∃ f : UnitIntervalL2, ∀ u : DirichletH10,
      diracHalfH10 u = ⟪f, TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Ω₁ 2)⟫_ℝ := by
  rintro ⟨f, hf⟩
  let r : ℝ := 1 / (4 * (‖f‖ ^ 2 + 1))
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg ‖f‖]
  let u := dirichletH10CenterBump r hr0 hr1
  have hu1 : diracHalfH10 u = 1 := dirichletH10CenterBump_eval r hr0 hr1
  have hcs : |diracHalfH10 u| ≤ ‖f‖ * ‖dirichletH10ValueL u‖ := by
    rw [hf u, dirichletH10ValueL_apply]
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm f
      (TauCeti.W1p.value (u.toW1p0 : TauCeti.W1p volume Ω₁ 2))
  have hsq : (1 : ℝ) ^ 2 ≤ (‖f‖ * ‖dirichletH10ValueL u‖) ^ 2 :=
    pow_le_pow_left₀ zero_le_one (by simpa [hu1] using hcs) 2
  have hnorm_sq := dirichletH10CenterBump_norm_sq_le r hr0 hr1
  have hmul_lt : ‖f‖ ^ 2 * (2 * r) < 1 := by
    have hpos : 0 < 4 * (‖f‖ ^ 2 + 1) := by positivity
    rw [show ‖f‖ ^ 2 * (2 * r) = (2 * ‖f‖ ^ 2) / (4 * (‖f‖ ^ 2 + 1)) by dsimp [r]; ring,
      div_lt_one hpos]
    nlinarith [sq_nonneg ‖f‖]
  nlinarith [sq_nonneg ‖f‖]

/-- **Dirac delta lies outside `L²(0, 1)`**: `diracHalfH10 ≠ dirichletH10Forcing f` for any
`f : UnitIntervalL2`. -/
theorem not_exists_dirichletH10Forcing_eq_diracHalfH10 :
    ¬ ∃ f : UnitIntervalL2, dirichletH10Forcing f = diracHalfH10 := by
  rintro ⟨f, hf⟩
  exact not_exists_unitIntervalL2_eq_diracHalfH10
    ⟨f, fun u ↦ (DFunLike.congr_fun hf u).symm.trans (dirichletH10Forcing_apply f u)⟩

/-- `diracHalfH10` is a nonzero element of `StrongDual ℝ DirichletH10`. -/
theorem diracHalfH10_ne_zero : diracHalfH10 ≠ 0 := by
  intro h0
  have heval := DFunLike.congr_fun h0 (dirichletH10CenterBump (1 / 4) (by norm_num) (by norm_num))
  rw [dirichletH10CenterBump_eval, zero_apply] at heval
  norm_num at heval

/-! ### 2. `DirichletH2` and `DirichletH2Lap`: `H²(0, 1) ∩ H¹₀(0, 1)` -/

/-- Closed second-order Sobolev subspace `H²(0, 1) ∩ H¹₀(0, 1) ⊆ W^{2,2}((0, 1))`. -/
def dirichletH2Submodule : ClosedSubmodule ℝ (TauCeti.Wkp volume Ω₁ 2 2) :=
  (TauCeti.w1p0Submodule volume Ω₁ 2).comap (TauCeti.Wkp.firstOrderL 1)

@[grind =]
theorem mem_dirichletH2Submodule_iff (u : TauCeti.Wkp volume Ω₁ 2 2) :
    u ∈ dirichletH2Submodule ↔
      TauCeti.Wkp.lowerOrder 1 u ∈ TauCeti.w1p0Submodule volume Ω₁ 2 := by
  rw [dirichletH2Submodule, ClosedSubmodule.mem_comap, TauCeti.Wkp.firstOrderL_apply,
    TauCeti.Wkp.firstOrder_one]
  rfl

/-- Evaluation at `1 : ℝ` for linear maps `ℝ →L[ℝ] ℝ`. -/
@[expose] def evalOneCLM : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)

private lemma norm_evalOneCLM_apply (A : ℝ →L[ℝ] ℝ) : ‖evalOneCLM A‖ = ‖A‖ := by
  refine le_antisymm (by simpa [evalOneCLM] using A.le_opNorm (1 : ℝ)) ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hx : A x = x * A 1 := by
    simpa only [smul_eq_mul, mul_one] using A.map_smul x (1 : ℝ)
  rw [hx, Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_refl _) (norm_nonneg x)

/-- Second-order scalar weak derivative `u'' ∈ UnitIntervalL2` of `u ∈ W^{2,2}((0, 1))`. -/
@[expose] def wkpSecondDeriv (u : TauCeti.Wkp volume Ω₁ 2 2) : UnitIntervalL2 :=
  evalOneCLM.compLpL 2 (volume.restrict (Ω₁ : Set ℝ)) (TauCeti.Wkp.iteratedGradient 1 u)

private lemma wkpSecondDeriv_add (u v : TauCeti.Wkp volume Ω₁ 2 2) :
    wkpSecondDeriv (u + v) = wkpSecondDeriv u + wkpSecondDeriv v := by
  simp only [wkpSecondDeriv, ← TauCeti.Wkp.iteratedGradientL_apply, map_add]

private lemma wkpSecondDeriv_smul (c : ℝ) (u : TauCeti.Wkp volume Ω₁ 2 2) :
    wkpSecondDeriv (c • u) = c • wkpSecondDeriv u := by
  simp only [wkpSecondDeriv, ← TauCeti.Wkp.iteratedGradientL_apply, map_smul]

private lemma norm_wkpSecondDeriv (u : TauCeti.Wkp volume Ω₁ 2 2) :
    ‖wkpSecondDeriv u‖ = ‖TauCeti.Wkp.iteratedGradient 1 u‖ := by
  rw [wkpSecondDeriv, Lp.norm_def, Lp.norm_def]
  congr 1
  refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
  filter_upwards [evalOneCLM.coeFn_compLpL (μ := volume.restrict (Ω₁ : Set ℝ)) (p := 2)
    (TauCeti.Wkp.iteratedGradient 1 u)] with x hx
  rw [hx, norm_evalOneCLM_apply]

private lemma lowerOrder_one_zero :
    TauCeti.Wkp.lowerOrder 1 (0 : TauCeti.Wkp volume Ω₁ 2 2) = 0 := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_zero]

private lemma lowerOrder_one_add (u v : TauCeti.Wkp volume Ω₁ 2 2) :
    (TauCeti.Wkp.lowerOrder 1 (u + v) : TauCeti.W1p volume Ω₁ 2) =
      (TauCeti.Wkp.lowerOrder 1 u : TauCeti.W1p volume Ω₁ 2) +
        (TauCeti.Wkp.lowerOrder 1 v : TauCeti.W1p volume Ω₁ 2) := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_add, TauCeti.Wkp.lowerOrderL_apply,
    TauCeti.Wkp.lowerOrderL_apply]

private lemma lowerOrder_one_smul (c : ℝ) (u : TauCeti.Wkp volume Ω₁ 2 2) :
    (TauCeti.Wkp.lowerOrder 1 (c • u) : TauCeti.W1p volume Ω₁ 2) =
      c • (TauCeti.Wkp.lowerOrder 1 u : TauCeti.W1p volume Ω₁ 2) := by
  rw [← TauCeti.Wkp.lowerOrderL_apply, map_smul, TauCeti.Wkp.lowerOrderL_apply]

private lemma gradient_lowerOrder_one_add (u v : TauCeti.Wkp volume Ω₁ 2 2) :
    TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u + v)) =
      TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) +
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v) := by
  let D : TauCeti.Wkp volume Ω₁ 2 2 →L[ℝ] UnitIntervalL2 :=
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω₁) (p := 2)).comp (TauCeti.Wkp.firstOrderL 1)
  have hD (w : TauCeti.Wkp volume Ω₁ 2 2) :
      D w = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) := by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply,
      TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
  simpa only [hD] using map_add D u v

private lemma gradient_lowerOrder_one_smul (c : ℝ) (u : TauCeti.Wkp volume Ω₁ 2 2) :
    TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (c • u)) =
      c • TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u) := by
  let D : TauCeti.Wkp volume Ω₁ 2 2 →L[ℝ] UnitIntervalL2 :=
    (TauCeti.W1p.gradientL (mu := volume) (Omega := Ω₁) (p := 2)).comp (TauCeti.Wkp.firstOrderL 1)
  have hD (w : TauCeti.Wkp volume Ω₁ 2 2) :
      D w = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w) := by
    rw [ContinuousLinearMap.comp_apply, TauCeti.W1p.gradientL_apply,
      TauCeti.Wkp.firstOrderL_apply, TauCeti.Wkp.firstOrder_one]
  simpa only [hD] using map_smul D c u

/-- Genuine Hilbert Sobolev space `H²(0, 1) ∩ H¹₀(0, 1)` equipped with its `H²` graph inner
product matching the canonical `W^{2,2}` norm. -/
@[ext]
structure DirichletH2 where
  /-- The underlying `W^{2,2}((0, 1))` Sobolev element. -/
  toWkp : TauCeti.Wkp volume Ω₁ 2 2
  /-- Homogeneous Dirichlet boundary condition (`u ∈ W^{1,2}_0((0, 1))`). -/
  mem_w1p0 : TauCeti.Wkp.lowerOrder 1 toWkp ∈ TauCeti.w1p0Submodule volume Ω₁ 2

namespace DirichletH2

instance : Zero DirichletH2 :=
  ⟨⟨0, by rw [lowerOrder_one_zero]; exact (TauCeti.w1p0Submodule volume Ω₁ 2).zero_mem⟩⟩
instance : Add DirichletH2 :=
  ⟨fun u v ↦ ⟨u.toWkp + v.toWkp, by
    rw [lowerOrder_one_add]
    exact (TauCeti.w1p0Submodule volume Ω₁ 2).add_mem u.mem_w1p0 v.mem_w1p0⟩⟩
instance : Neg DirichletH2 :=
  ⟨fun u ↦ ⟨-u.toWkp, (mem_dirichletH2Submodule_iff _).mp
    (dirichletH2Submodule.neg_mem ((mem_dirichletH2Submodule_iff u.toWkp).mpr u.mem_w1p0))⟩⟩
instance : Sub DirichletH2 :=
  ⟨fun u v ↦ ⟨u.toWkp - v.toWkp, (mem_dirichletH2Submodule_iff _).mp
    (dirichletH2Submodule.sub_mem ((mem_dirichletH2Submodule_iff u.toWkp).mpr u.mem_w1p0)
      ((mem_dirichletH2Submodule_iff v.toWkp).mpr v.mem_w1p0))⟩⟩
instance : SMul ℕ DirichletH2 :=
  ⟨fun n u ↦ ⟨n • u.toWkp, (mem_dirichletH2Submodule_iff _).mp
    (dirichletH2Submodule.toAddSubmonoid.nsmul_mem
      ((mem_dirichletH2Submodule_iff u.toWkp).mpr u.mem_w1p0) n)⟩⟩
instance : SMul ℤ DirichletH2 :=
  ⟨fun n u ↦ ⟨n • u.toWkp, (mem_dirichletH2Submodule_iff _).mp
    (dirichletH2Submodule.toAddSubgroup.zsmul_mem
      ((mem_dirichletH2Submodule_iff u.toWkp).mpr u.mem_w1p0) n)⟩⟩
instance : SMul ℝ DirichletH2 :=
  ⟨fun c u ↦ ⟨c • u.toWkp, by
    rw [lowerOrder_one_smul]; exact (TauCeti.w1p0Submodule volume Ω₁ 2).smul_mem c u.mem_w1p0⟩⟩

@[simp] theorem toWkp_zero : (0 : DirichletH2).toWkp = 0 := by rfl
@[simp] theorem toWkp_add (u v : DirichletH2) : (u + v).toWkp = u.toWkp + v.toWkp := by rfl
@[simp] theorem toWkp_neg (u : DirichletH2) : (-u).toWkp = -u.toWkp := by rfl
@[simp] theorem toWkp_sub (u v : DirichletH2) : (u - v).toWkp = u.toWkp - v.toWkp := by rfl
@[simp] theorem toWkp_smul (c : ℝ) (u : DirichletH2) : (c • u).toWkp = c • u.toWkp := by rfl

/-- Injectivity of `DirichletH2.toWkp`. -/
theorem toWkp_injective : Function.Injective DirichletH2.toWkp :=
  fun _ _ h ↦ DirichletH2.ext h

instance instAddCommGroup : AddCommGroup DirichletH2 :=
  fast_instance% toWkp_injective.addCommGroup _ toWkp_zero toWkp_add toWkp_neg toWkp_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ DirichletH2 :=
  fast_instance% toWkp_injective.module ℝ
    { toFun := toWkp, map_zero' := toWkp_zero, map_add' := toWkp_add } toWkp_smul

/-- Inner-product core on `DirichletH2` matching the canonical `W^{2,2}` norm. -/
@[instance_reducible, expose] def innerCore : InnerProductSpace.Core ℝ DirichletH2 where
  inner u v :=
    ⟪TauCeti.Wkp.value 2 u.toWkp, TauCeti.Wkp.value 2 v.toWkp⟫_ℝ +
      ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp),
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v.toWkp)⟫_ℝ +
      ⟪wkpSecondDeriv u.toWkp, wkpSecondDeriv v.toWkp⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by
    rw [RCLike.re_to_real]
    exact add_nonneg (add_nonneg real_inner_self_nonneg real_inner_self_nonneg)
      real_inner_self_nonneg
  definite u hu := by
    have h0 : ⟪TauCeti.Wkp.value 2 u.toWkp, TauCeti.Wkp.value 2 u.toWkp⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := TauCeti.Wkp.value 2 u.toWkp),
        real_inner_self_nonneg (x := TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp)),
        real_inner_self_nonneg (x := wkpSecondDeriv u.toWkp)]
    apply toWkp_injective
    apply TauCeti.Wkp.ext 2
    rw [inner_self_eq_zero.mp h0, toWkp_zero, ← TauCeti.Wkp.valueL_apply, map_zero]
  add_left u v w := by
    change ⟪TauCeti.Wkp.value 2 (u.toWkp + v.toWkp), TauCeti.Wkp.value 2 w.toWkp⟫_ℝ +
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u.toWkp + v.toWkp)),
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 w.toWkp)⟫_ℝ +
        ⟪wkpSecondDeriv (u.toWkp + v.toWkp), wkpSecondDeriv w.toWkp⟫_ℝ = _
    rw [TauCeti.Wkp.value_add, gradient_lowerOrder_one_add, wkpSecondDeriv_add,
      inner_add_left, inner_add_left, inner_add_left]
    ring
  smul_left u v r := by
    change ⟪TauCeti.Wkp.value 2 (r • u.toWkp), TauCeti.Wkp.value 2 v.toWkp⟫_ℝ +
        ⟪TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (r • u.toWkp)),
          TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v.toWkp)⟫_ℝ +
        ⟪wkpSecondDeriv (r • u.toWkp), wkpSecondDeriv v.toWkp⟫_ℝ = _
    rw [TauCeti.Wkp.value_smul, gradient_lowerOrder_one_smul, wkpSecondDeriv_smul,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, conj_trivial]
    ring

instance instNormedAddCommGroup : NormedAddCommGroup DirichletH2 :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ DirichletH2 :=
  InnerProductSpace.ofCore innerCore.toCore

/-- Squared `DirichletH2` norm as `‖u‖_{L²}² + ‖u'‖_{L²}² + ‖u''‖_{L²}²`. -/
theorem norm_sq_eq (u : DirichletH2) :
    ‖u‖ ^ 2 = ‖TauCeti.Wkp.value 2 u.toWkp‖ ^ 2 +
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp)‖ ^ 2 +
      ‖wkpSecondDeriv u.toWkp‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  rfl

/-- Exact equality between the `DirichletH2` Hilbert norm and the ambient `W^{2,2}` norm. -/
theorem norm_toWkp (u : DirichletH2) : ‖u.toWkp‖ = ‖u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_eq, TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u.toWkp,
    TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 0
      (TauCeti.Wkp.lowerOrder 1 u.toWkp),
    TauCeti.Wkp.lowerOrder_zero, TauCeti.Wkp.iteratedGradient_zero,
    TauCeti.Wkp.value_lowerOrder_one, norm_wkpSecondDeriv]

instance instCompleteSpace : CompleteSpace DirichletH2 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hsub : CompleteSpace dirichletH2Submodule.toSubmodule :=
    dirichletH2Submodule.isClosed.completeSpace_coe
  let toSub : DirichletH2 → dirichletH2Submodule.toSubmodule := fun x ↦
    ⟨x.toWkp, (mem_dirichletH2Submodule_iff x.toWkp).mpr x.mem_w1p0⟩
  have hiso : Isometry toSub := Isometry.of_dist_eq fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, ← Submodule.norm_coe, Submodule.coe_sub]
    change ‖x.toWkp - y.toWkp‖ = ‖x - y‖
    rw [← toWkp_sub, norm_toWkp]
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (hiso.uniformContinuous.comp_cauchySeq hu)
  let vH2 : DirichletH2 := ⟨v.1, (mem_dirichletH2Submodule_iff v.1).mp v.2⟩
  refine ⟨vH2, ?_⟩
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hv ε hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have hdist := hN n hn
  rw [dist_eq_norm] at hdist ⊢
  change ‖(u n - vH2).toWkp‖ < ε at hdist
  rwa [norm_toWkp] at hdist

end DirichletH2

/-- Continuous `L²(0, 1)` value projection `DirichletH2 →L[ℝ] UnitIntervalL2`. -/
def h2ValueL : DirichletH2 →L[ℝ] UnitIntervalL2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.Wkp.value 2 u.toWkp
      map_add' := fun u v ↦ by rw [DirichletH2.toWkp_add, TauCeti.Wkp.value_add]
      map_smul' := fun c u ↦ by
        rw [DirichletH2.toWkp_smul, TauCeti.Wkp.value_smul, RingHom.id_apply] }
    1 fun u ↦ by rw [one_mul, ← DirichletH2.norm_toWkp]; exact TauCeti.Wkp.norm_value_le 2 u.toWkp

@[simp, grind =]
theorem h2ValueL_apply (u : DirichletH2) : h2ValueL u = TauCeti.Wkp.value 2 u.toWkp := by
  rfl

/-- Continuous first weak-derivative map `DirichletH2 →L[ℝ] UnitIntervalL2`. -/
def firstDerivL : DirichletH2 →L[ℝ] UnitIntervalL2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp)
      map_add' := fun u v ↦ by
        rw [DirichletH2.toWkp_add, gradient_lowerOrder_one_add]
      map_smul' := fun c u ↦ by
        rw [DirichletH2.toWkp_smul, gradient_lowerOrder_one_smul, RingHom.id_apply] }
    1 fun u ↦ by
      rw [one_mul, ← DirichletH2.norm_toWkp]
      exact (TauCeti.W1p.norm_gradient_le _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 u.toWkp)

@[simp, grind =]
theorem firstDerivL_apply (u : DirichletH2) :
    firstDerivL u = TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp) := by
  rfl

/-- Continuous second weak-derivative map `u ↦ u''` from `DirichletH2` to `UnitIntervalL2`. -/
def secondDerivL : DirichletH2 →L[ℝ] UnitIntervalL2 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ wkpSecondDeriv u.toWkp
      map_add' := fun u v ↦ by rw [DirichletH2.toWkp_add, wkpSecondDeriv_add]
      map_smul' := fun c u ↦ by rw [DirichletH2.toWkp_smul, wkpSecondDeriv_smul, RingHom.id_apply] }
    1 fun u ↦ by
      change ‖wkpSecondDeriv u.toWkp‖ ≤ 1 * ‖u‖
      rw [one_mul, ← DirichletH2.norm_toWkp, norm_wkpSecondDeriv]
      exact TauCeti.Wkp.norm_iteratedGradient_le 1 u.toWkp

/-- Almost everywhere on `(0, 1)`, `secondDerivL u` equals `Wkp.iteratedGradient 1 u.toWkp x 1`. -/
theorem secondDerivL_ae (u : DirichletH2) :
    (secondDerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ TauCeti.Wkp.iteratedGradient 1 u.toWkp x 1 := by
  change (evalOneCLM.compLpL 2 (volume.restrict (Ω₁ : Set ℝ))
    (TauCeti.Wkp.iteratedGradient 1 u.toWkp) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] _
  exact evalOneCLM.coeFn_compLpL (μ := volume.restrict (Ω₁ : Set ℝ)) (p := 2)
    (TauCeti.Wkp.iteratedGradient 1 u.toWkp)

/-- Norm bound `‖secondDerivL u‖ ≤ ‖u‖`. -/
theorem norm_secondDerivL_le (u : DirichletH2) : ‖secondDerivL u‖ ≤ ‖u‖ := by
  change ‖wkpSecondDeriv u.toWkp‖ ≤ ‖u‖
  rw [norm_wkpSecondDeriv, ← DirichletH2.norm_toWkp]
  exact TauCeti.Wkp.norm_iteratedGradient_le 1 u.toWkp

/-- Negative second weak-derivative map `u ↦ -u''` from `DirichletH2` to `UnitIntervalL2`. -/
def negSecondDerivL : DirichletH2 →L[ℝ] UnitIntervalL2 :=
  -secondDerivL

/-- Definitional formula for `negSecondDerivL`. -/
theorem negSecondDerivL_def : negSecondDerivL = -secondDerivL := by
  rfl

@[simp, grind =]
theorem negSecondDerivL_apply (u : DirichletH2) : negSecondDerivL u = -secondDerivL u := by
  rfl

/-- Almost everywhere on `(0, 1)`, `negSecondDerivL u` equals
`-Wkp.iteratedGradient 1 u.toWkp x 1`. -/
theorem negSecondDerivL_ae (u : DirichletH2) :
    (negSecondDerivL u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -TauCeti.Wkp.iteratedGradient 1 u.toWkp x 1 := by
  rw [negSecondDerivL_apply]
  filter_upwards [Lp.coeFn_neg (secondDerivL u), secondDerivL_ae u] with x hn hs
  rw [hn, Pi.neg_apply, hs]

/-- Norm bound `‖negSecondDerivL u‖ ≤ ‖u‖`. -/
theorem norm_negSecondDerivL_le (u : DirichletH2) : ‖negSecondDerivL u‖ ≤ ‖u‖ := by
  rw [negSecondDerivL_apply, norm_neg]
  exact norm_secondDerivL_le u

/-- Continuous inclusion `DirichletH2 →L[ℝ] DirichletH10`. -/
def dirichletH2ToH10L : DirichletH2 →L[ℝ] DirichletH10 :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨⟨TauCeti.Wkp.lowerOrder 1 u.toWkp, u.mem_w1p0⟩⟩
      map_add' := fun u v ↦
        DirichletH10.toW1p0_injective (Subtype.ext (lowerOrder_one_add u.toWkp v.toWkp))
      map_smul' := fun c u ↦
        DirichletH10.toW1p0_injective (Subtype.ext (lowerOrder_one_smul c u.toWkp)) }
    1 fun u ↦ by
      rw [one_mul]
      change ‖(⟨⟨TauCeti.Wkp.lowerOrder 1 u.toWkp, u.mem_w1p0⟩⟩ : DirichletH10)‖ ≤ ‖u‖
      rw [DirichletH10.norm_eq, ← firstDerivL_apply, ← DirichletH2.norm_toWkp]
      exact (TauCeti.W1p.norm_gradient_le _).trans (TauCeti.Wkp.norm_lowerOrder_le 1 u.toWkp)

@[simp, grind =]
theorem dirichletH2ToH10L_apply_toW1p0 (u : DirichletH2) :
    (dirichletH2ToH10L u).toW1p0 = ⟨TauCeti.Wkp.lowerOrder 1 u.toWkp, u.mem_w1p0⟩ := by
  rfl

/-- Exact inner product identity on `DirichletH2`. -/
theorem DirichletH2.inner_eq (u v : DirichletH2) :
    ⟪u, v⟫_ℝ = ⟪h2ValueL u, h2ValueL v⟫_ℝ + ⟪firstDerivL u, firstDerivL v⟫_ℝ +
      ⟪secondDerivL u, secondDerivL v⟫_ℝ := by
  rfl

/-- Classical `C¹((0, 1))` regularity of the continuous representative of `u : DirichletH2`. -/
theorem DirichletH2.hasDerivAt_intervalRepresentativeL (u : DirichletH2) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one
        (TauCeti.Wkp.lowerOrder 1 u.toWkp) (projIcc 0 1 zero_le_one t))
      (TauCeti.Wkp.derivIntervalRepresentativeL zero_lt_one u.toWkp ⟨x, Ioo_subset_Icc_self hx⟩)
      x :=
  TauCeti.Wkp.hasDerivAt_intervalRepresentativeL zero_lt_one u.toWkp hx

/-- Coercive lower bound `‖u‖ ≤ √17 ‖-u''‖_{L²}` on `DirichletH2`, deduced from
`TauCeti.Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule`. -/
theorem norm_le_sqrt17_mul_norm_negSecondDerivL (u : DirichletH2) :
    ‖u‖ ≤ Real.sqrt 17 * ‖negSecondDerivL u‖ := by
  have hlo := TauCeti.Wkp.norm_lowerOrder_le_of_mem_w1p0Submodule zero_lt_one u.toWkp u.mem_w1p0
  have h4 : (2 * (1 - 0 : ℝ) + 2 * (1 - 0 : ℝ) ^ 2) = 4 := by norm_num
  have h2nd : ‖TauCeti.Wkp.iteratedGradient 1 u.toWkp‖ = ‖negSecondDerivL u‖ := by
    rw [negSecondDerivL_apply, norm_neg]
    change ‖TauCeti.Wkp.iteratedGradient 1 u.toWkp‖ = ‖wkpSecondDeriv u.toWkp‖
    exact (norm_wkpSecondDeriv u.toWkp).symm
  rw [h4, h2nd] at hlo
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt 17 * ‖negSecondDerivL u‖) ^ 2 := by
    rw [← DirichletH2.norm_toWkp,
      TauCeti.Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq 1 u.toWkp, h2nd,
      mul_pow, Real.sq_sqrt (by norm_num)]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hlo 2]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Explicit coercivity bound `(√17)⁻¹ ‖u‖ ≤ ‖negSecondDerivL u‖` on `DirichletH2`. -/
theorem inv_sqrt17_mul_norm_le_norm_negSecondDerivL (u : DirichletH2) :
    (Real.sqrt 17)⁻¹ * ‖u‖ ≤ ‖negSecondDerivL u‖ := by
  rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  exact norm_le_sqrt17_mul_norm_negSecondDerivL u

private lemma bijective_negSecondDerivL : Function.Bijective negSecondDerivL := by
  constructor
  · intro u v huv
    apply sub_eq_zero.mp
    have h0 := norm_le_sqrt17_mul_norm_negSecondDerivL (u - v)
    rw [map_sub, huv, sub_self, norm_zero, mul_zero] at h0
    exact norm_le_zero_iff.mp h0
  · intro f
    obtain ⟨w, hw1, hw2⟩ :=
      TauCeti.Wkp.exists_firstOrder_mem_w1p0Submodule_and_iteratedGradient_ae_eq
        (p := 2) (by norm_num) zero_lt_one (Lp.memLp (-f : UnitIntervalL2))
    rw [TauCeti.Wkp.firstOrder_one] at hw1
    let u : DirichletH2 := ⟨w, hw1⟩
    refine ⟨u, Lp.ext ?_⟩
    filter_upwards [negSecondDerivL_ae u, hw2, Lp.coeFn_neg f] with x hx1 hx2 hneg
    rw [hx1, hx2, hneg, Pi.neg_apply, neg_neg]

/-- **Isomorphism `-d²/dx² : DirichletH2 ≃L[ℝ] UnitIntervalL2`**, bounded above by `1` and below by
`(√17)⁻¹ > 0`. -/
def negSecondDerivCLE : DirichletH2 ≃L[ℝ] UnitIntervalL2 :=
  let e : DirichletH2 ≃ₗ[ℝ] UnitIntervalL2 :=
    LinearEquiv.ofBijective negSecondDerivL.toLinearMap bijective_negSecondDerivL
  let invL : UnitIntervalL2 →L[ℝ] DirichletH2 :=
    LinearMap.mkContinuous e.symm.toLinearMap (Real.sqrt 17) fun f ↦ by
      have h := norm_le_sqrt17_mul_norm_negSecondDerivL (e.symm f)
      have heq : negSecondDerivL (e.symm f) = f := e.apply_symm_apply f
      rwa [heq] at h
  ContinuousLinearEquiv.equivOfInverse negSecondDerivL invL
    (fun u ↦ e.symm_apply_apply u) (fun f ↦ e.apply_symm_apply f)

@[simp, grind =]
theorem negSecondDerivCLE_apply (u : DirichletH2) :
    negSecondDerivCLE u = negSecondDerivL u := by
  rfl

@[grind =]
theorem negSecondDerivL_negSecondDerivCLE_symm (f : UnitIntervalL2) :
    negSecondDerivL (negSecondDerivCLE.symm f) = f :=
  negSecondDerivCLE.apply_symm_apply f

instance DirichletH2.instNontrivial : Nontrivial DirichletH2 := by
  have h0 : (dirichletSineL2 0 : UnitIntervalL2) ≠ 0 := by
    intro hzero
    have hnorm := orthonormal_dirichletSineL2.norm_eq_one 0
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨⟨negSecondDerivCLE.symm (dirichletSineL2 0), 0, fun h ↦ h0 (by
    have := congrArg negSecondDerivCLE h
    simpa using this)⟩⟩

/-- `H²(0, 1) ∩ H¹₀(0, 1)` equipped with the second-derivative inner product
`⟪u, v⟫ = ⟪-u'', -v''⟫_{L²}`. -/
@[ext]
structure DirichletH2Lap where
  /-- The underlying `DirichletH2` Sobolev element. -/
  toDirichletH2 : DirichletH2

namespace DirichletH2Lap

instance : Zero DirichletH2Lap := ⟨⟨0⟩⟩
instance : Add DirichletH2Lap := ⟨fun u v ↦ ⟨u.toDirichletH2 + v.toDirichletH2⟩⟩
instance : Neg DirichletH2Lap := ⟨fun u ↦ ⟨-u.toDirichletH2⟩⟩
instance : Sub DirichletH2Lap := ⟨fun u v ↦ ⟨u.toDirichletH2 - v.toDirichletH2⟩⟩
instance : SMul ℕ DirichletH2Lap := ⟨fun n u ↦ ⟨n • u.toDirichletH2⟩⟩
instance : SMul ℤ DirichletH2Lap := ⟨fun n u ↦ ⟨n • u.toDirichletH2⟩⟩
instance : SMul ℝ DirichletH2Lap := ⟨fun c u ↦ ⟨c • u.toDirichletH2⟩⟩

@[simp] theorem toDirichletH2_zero : (0 : DirichletH2Lap).toDirichletH2 = 0 := by rfl
@[simp] theorem toDirichletH2_add (u v : DirichletH2Lap) :
    (u + v).toDirichletH2 = u.toDirichletH2 + v.toDirichletH2 := by rfl
@[simp] theorem toDirichletH2_neg (u : DirichletH2Lap) :
    (-u).toDirichletH2 = -u.toDirichletH2 := by rfl
@[simp] theorem toDirichletH2_sub (u v : DirichletH2Lap) :
    (u - v).toDirichletH2 = u.toDirichletH2 - v.toDirichletH2 := by rfl
@[simp] theorem toDirichletH2_smul (c : ℝ) (u : DirichletH2Lap) :
    (c • u).toDirichletH2 = c • u.toDirichletH2 := by rfl

/-- Injectivity of `DirichletH2Lap.toDirichletH2`. -/
theorem toDirichletH2_injective : Function.Injective DirichletH2Lap.toDirichletH2 :=
  fun _ _ h ↦ DirichletH2Lap.ext h

instance instAddCommGroup : AddCommGroup DirichletH2Lap :=
  fast_instance% toDirichletH2_injective.addCommGroup _ toDirichletH2_zero toDirichletH2_add
    toDirichletH2_neg toDirichletH2_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ DirichletH2Lap :=
  fast_instance% toDirichletH2_injective.module ℝ
    { toFun := toDirichletH2, map_zero' := toDirichletH2_zero, map_add' := toDirichletH2_add }
    toDirichletH2_smul

/-- Inner-product core on `DirichletH2Lap` given by `⟪-u'', -v''⟫_{L²}`. -/
@[instance_reducible, expose] def innerCore : InnerProductSpace.Core ℝ DirichletH2Lap where
  inner u v := ⟪negSecondDerivL u.toDirichletH2, negSecondDerivL v.toDirichletH2⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite u hu := by
    apply toDirichletH2_injective
    apply negSecondDerivCLE.injective
    rw [negSecondDerivCLE_apply, inner_self_eq_zero.mp hu, toDirichletH2_zero, map_zero]
  add_left u v w := by
    change ⟪negSecondDerivL (u.toDirichletH2 + v.toDirichletH2),
        negSecondDerivL w.toDirichletH2⟫_ℝ = _
    simp only [map_add, inner_add_left]
  smul_left u v r := by
    change ⟪negSecondDerivL (r • u.toDirichletH2), negSecondDerivL v.toDirichletH2⟫_ℝ = _
    simp only [map_smul, real_inner_smul_left, conj_trivial]

instance instNormedAddCommGroup : NormedAddCommGroup DirichletH2Lap :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ DirichletH2Lap :=
  InnerProductSpace.ofCore innerCore.toCore

/-- Characterization of the `DirichletH2Lap` inner product `⟪u, v⟫ = ⟪-u'', -v''⟫_{L²}`. -/
theorem inner_eq (u v : DirichletH2Lap) :
    ⟪u, v⟫_ℝ = ⟪negSecondDerivL u.toDirichletH2, negSecondDerivL v.toDirichletH2⟫_ℝ := by
  rfl

/-- Integral representation `⟪u, v⟫ = ∫₀¹ (-u''(x)) (-v''(x)) dx` on `DirichletH2Lap`. -/
theorem inner_eq_intervalIntegral (u v : DirichletH2Lap) :
    ⟪u, v⟫_ℝ = ∫ x in (0 : ℝ)..1,
      (negSecondDerivL u.toDirichletH2 : ℝ → ℝ) x *
        (negSecondDerivL v.toDirichletH2 : ℝ → ℝ) x := by
  rw [inner_eq, inner_unitIntervalL2_eq_intervalIntegral]

end DirichletH2Lap

/-- Linear isometric equivalence `-d²/dx² : DirichletH2Lap ≃ₗᵢ[ℝ] UnitIntervalL2`. -/
def negSecondDerivLIso : DirichletH2Lap ≃ₗᵢ[ℝ] UnitIntervalL2 where
  toFun u := negSecondDerivL u.toDirichletH2
  invFun f := ⟨negSecondDerivCLE.symm f⟩
  left_inv u := DirichletH2Lap.toDirichletH2_injective
    (negSecondDerivCLE.symm_apply_apply u.toDirichletH2)
  right_inv f := negSecondDerivCLE.apply_symm_apply f
  map_add' u₁ u₂ := by
    change negSecondDerivL (u₁.toDirichletH2 + u₂.toDirichletH2) =
      negSecondDerivL u₁.toDirichletH2 + negSecondDerivL u₂.toDirichletH2
    exact map_add negSecondDerivL _ _
  map_smul' c u := by
    change negSecondDerivL (c • u.toDirichletH2) = c • negSecondDerivL u.toDirichletH2
    exact map_smul negSecondDerivL c u.toDirichletH2
  norm_map' u := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    rfl

@[simp, grind =]
theorem negSecondDerivLIso_apply (u : DirichletH2Lap) :
    negSecondDerivLIso u = negSecondDerivL u.toDirichletH2 := by
  rfl

@[simp, grind =]
theorem negSecondDerivLIso_symm_apply (f : UnitIntervalL2) :
    negSecondDerivLIso.symm f = ⟨negSecondDerivCLE.symm f⟩ := by
  rfl

instance DirichletH2Lap.instCompleteSpace : CompleteSpace DirichletH2Lap := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcov : CauchySeq (fun n ↦ negSecondDerivLIso (u n)) :=
    negSecondDerivLIso.isometry.uniformContinuous.comp_cauchySeq hu
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete hcov
  refine ⟨negSecondDerivLIso.symm f, ?_⟩
  have hfn : (fun n ↦ negSecondDerivLIso.symm (negSecondDerivLIso (u n))) = u := by
    ext1 n; exact negSecondDerivLIso.symm_apply_apply (u n)
  rw [← hfn]
  exact (negSecondDerivLIso.symm.continuous.tendsto f).comp hf

instance DirichletH2Lap.instNontrivial : Nontrivial DirichletH2Lap := by
  have ntl : Nontrivial UnitIntervalL2 :=
    (negSecondDerivCLE.toEquiv.nontrivial_congr).mp DirichletH2.instNontrivial
  let _ := ntl
  exact negSecondDerivLIso.symm.injective.nontrivial

/-- Continuous linear equivalence between `DirichletH2` and `DirichletH2Lap`. -/
def dirichletH2EquivDirichletH2Lap : DirichletH2 ≃L[ℝ] DirichletH2Lap :=
  negSecondDerivCLE.trans negSecondDerivLIso.symm.toContinuousLinearEquiv

@[simp, grind =]
theorem dirichletH2EquivDirichletH2Lap_apply (u : DirichletH2) :
    dirichletH2EquivDirichletH2Lap u = ⟨u⟩ := by
  apply DirichletH2Lap.toDirichletH2_injective
  dsimp only [dirichletH2EquivDirichletH2Lap, ContinuousLinearEquiv.trans_apply]
  change (negSecondDerivLIso.symm (negSecondDerivCLE u)).toDirichletH2 = u
  rw [negSecondDerivLIso_symm_apply, negSecondDerivCLE.symm_apply_apply]

@[simp, grind =]
theorem dirichletH2EquivDirichletH2Lap_symm_apply (u : DirichletH2Lap) :
    dirichletH2EquivDirichletH2Lap.symm u = u.toDirichletH2 := by
  apply dirichletH2EquivDirichletH2Lap.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, dirichletH2EquivDirichletH2Lap_apply]

/-! #### Integration-by-parts identities connecting `DirichletH2`, `DirichletH10`, and `L²(0, 1)` -/

/-- **First-order integration by parts**: `∫₀¹ (-u''(x)) v(x) dx = ∫₀¹ u'(x) v'(x) dx` for
`u ∈ H²(0, 1) ∩ H¹₀(0, 1)` and `v ∈ H¹₀(0, 1)`. -/
theorem intervalIntegral_negSecondDerivL_mul_eq_deriv (u : DirichletH2) (v : DirichletH10) :
    ∫ x in (0 : ℝ)..1,
        (negSecondDerivL u : ℝ → ℝ) x *
          TauCeti.W1p.value (v.toW1p0 : TauCeti.W1p volume Ω₁ 2) x =
      ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp) x *
          TauCeti.W1p.gradient (v.toW1p0 : TauCeti.W1p volume Ω₁ 2) x := by
  let du := TauCeti.Wkp.derivW1pL 0 1 2 u.toWkp
  let vw : TauCeti.W1p volume Ω₁ 2 := v.toW1p0
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one vw du
  have htr : TauCeti.W1p.intervalTraceL zero_lt_one vw = 0 :=
    TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one v.toW1p0.2
  rw [htr, Prod.snd_zero, Prod.fst_zero, zero_mul, zero_mul, sub_zero, zero_sub] at hibp
  have hae_L : (fun x ↦ (negSecondDerivL u : ℝ → ℝ) x * TauCeti.W1p.value vw x) =ᵐ[
      volume.restrict (Ioc (0 : ℝ) 1)]
      fun x ↦ -(TauCeti.W1p.intervalRepresentativeL zero_lt_one vw (projIcc 0 1 zero_le_one x) *
        TauCeti.W1p.gradient du x) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [negSecondDerivL_ae u,
      TauCeti.Wkp.gradient_derivW1pL_ae (a := 0) (b := 1) (p := 2) u.toWkp,
      TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one vw] with x h1 h2 h3
    rw [h1, ← h2, h3]
    ring
  have hae_R : (fun x ↦ TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp) x *
      TauCeti.W1p.gradient vw x) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      fun x ↦ TauCeti.W1p.gradient vw x *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one du (projIcc 0 1 zero_le_one x) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one du] with x hrep
    rw [TauCeti.Wkp.value_derivW1pL] at hrep
    rw [hrep, mul_comm]
  have hL : ∫ x in (0 : ℝ)..1, (negSecondDerivL u : ℝ → ℝ) x * TauCeti.W1p.value vw x =
      -∫ x in (0 : ℝ)..1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one vw (projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient du x := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_Ioc).mp hae_L |>.mono fun x hx hmem ↦
        hx (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmem))
  have hR : ∫ x in (0 : ℝ)..1,
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp) x * TauCeti.W1p.gradient vw x =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient vw x *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one du (projIcc 0 1 zero_le_one x) :=
    intervalIntegral.integral_congr_ae
      ((ae_restrict_iff' measurableSet_Ioc).mp hae_R |>.mono fun x hx hmem ↦
        hx (uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hmem))
  rw [hL, hR, hibp, neg_neg]

/-- Inner-product form of first-order integration by parts:
`⟪-u'', v⟫_{L²} = ⟪u, v⟫_{H¹₀}` for `u ∈ DirichletH2` and `v ∈ DirichletH10`. -/
theorem inner_negSecondDerivL_value_eq_inner_dirichletH10 (u : DirichletH2) (v : DirichletH10) :
    ⟪negSecondDerivL u, TauCeti.W1p.value (v.toW1p0 : TauCeti.W1p volume Ω₁ 2)⟫_ℝ =
      ⟪dirichletH2ToH10L u, v⟫_ℝ := by
  rw [inner_unitIntervalL2_eq_intervalIntegral, DirichletH10.inner_eq_intervalIntegral]
  exact intervalIntegral_negSecondDerivL_mul_eq_deriv u v

/-- **Second-order symmetric integration by parts**:
`∫₀¹ (-u''(x)) v(x) dx = ∫₀¹ u(x) (-v''(x)) dx` for `u, v ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem intervalIntegral_negSecondDerivL_mul_eq_symm (u v : DirichletH2) :
    ∫ x in (0 : ℝ)..1, (negSecondDerivL u : ℝ → ℝ) x * TauCeti.Wkp.value 2 v.toWkp x =
      ∫ x in (0 : ℝ)..1, TauCeti.Wkp.value 2 u.toWkp x * (negSecondDerivL v : ℝ → ℝ) x := by
  have h1 := intervalIntegral_negSecondDerivL_mul_eq_deriv u (dirichletH2ToH10L v)
  have h2 := intervalIntegral_negSecondDerivL_mul_eq_deriv v (dirichletH2ToH10L u)
  simp only [dirichletH2ToH10L_apply_toW1p0, TauCeti.Wkp.value_lowerOrder_one] at h1 h2
  rw [h1]
  have hcomm : ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp) x *
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v.toWkp) x =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 v.toWkp) x *
        TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 u.toWkp) x :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  rw [hcomm, ← h2]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- `L²` inner-product form of symmetric second-order integration by parts:
`⟪-u'', v⟫_{L²} = ⟪u, -v''⟫_{L²}` for `u, v ∈ DirichletH2`. -/
theorem inner_negSecondDerivL_value_comm (u v : DirichletH2) :
    ⟪negSecondDerivL u, h2ValueL v⟫_ℝ = ⟪h2ValueL u, negSecondDerivL v⟫_ℝ := by
  rw [inner_unitIntervalL2_eq_intervalIntegral, inner_unitIntervalL2_eq_intervalIntegral]
  exact intervalIntegral_negSecondDerivL_mul_eq_symm u v

end Papers.arxiv_2211_03627

end
