module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v3), https://arxiv.org/abs/2211.03627v3, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2211_03627.DirichletSpaces1D

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Right-Zero Trace Sobolev Hilbert Space `H¹₀)(0, 1)`

Genuine, complete Hilbert-space test carrier `H¹₀)(0, 1) = {v ∈ W^{1,2}(0, 1) : v(1) = 0}`
supporting the 1D ultraweak pure convection formulation in Carlos Uriarte, David Pardo, Ignacio
Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for solving Partial Differential
Equations using Neural Networks* (`arXiv:2211.03627v3`, Section 5.4).

## Main declarations

* `rightZeroH1Submodule`, `mem_rightZeroH1Submodule_iff`: closed subspace
  `H¹₀)(0, 1) = {v ∈ W^{1,2}(0, 1) : v(1) = 0}`.
* `RightZeroH1`, `RightZeroH1.intervalRepresentativeL_eq_neg_integral`,
  `RightZeroH1.value_ae_eq_neg_integral`,
  `RightZeroH1.norm_value_le_norm_gradient`,
  `RightZeroH1.inner_eq_intervalIntegral`,
  `RightZeroH1.norm_eq_norm_gradient`, `RightZeroH1.norm_value_le`,
  `RightZeroH1.norm_toW1p_le`: the complete Hilbert space equipped with
  `⟪v₁, v₂⟫ = ∫₀¹ v₁'(x) v₂'(x) dx`, integral representation `v(x) = -∫ₓ¹ v'(s) ds`, and
  Poincaré bound `‖v‖_{L²} ≤ ‖v'‖_{L²}`.
* `invNegDerivRightZero`, `gradient_invNegDerivRightZero`,
  `intervalRepresentativeL_invNegDerivRightZero`, `negDerivRightZero`:
  linear isometric equivalence `v ↦ -v' : RightZeroH1 ≃ₗᵢ[ℝ] UnitIntervalL2` and its explicit
  integral inverse `(Tu)(x) = ∫ₓ¹ u(s) ds`.
* `rightZeroH1ToW1pL`, `rightZeroH1ValueL`, `rightZeroH1EvalAt`,
  `abs_rightZeroH1EvalAt_le`, `rightZeroH1EvalAt_invNegDerivRightZero`,
  `diracHalfRightZeroH1`, `diracHalfRightZeroH1_ne_zero`: continuous
  embeddings and point-evaluation functionals including `δ_{1/2}(v) = v(1 / 2)`.

## Source correspondence

* `main.tex`:
  * Section 5.4: test space `RightZeroH1 = H¹₀)(0, 1)`, integral operator
    `invNegDerivRightZero`, and point evaluation `diracHalfRightZeroH1`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace

local instance instIsFiniteMeasureΩ₁' : IsFiniteMeasure (volume.restrict (Ω₁ : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### `RightZeroH1`: `H¹₀)(0, 1) = {v ∈ W^{1,2}(0, 1) : v(1) = 0}` -/

private def rightTraceL : TauCeti.W1p volume Ω₁ 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (TauCeti.W1p.intervalTraceL (p := 2) zero_lt_one)

/-- Closed submodule `H¹₀)(0, 1) = {v ∈ W^{1,2}(0, 1) : v(1) = 0}` of `W^{1,2}(0, 1)`. -/
def rightZeroH1Submodule : ClosedSubmodule ℝ (TauCeti.W1p volume Ω₁ 2) :=
  (⊥ : ClosedSubmodule ℝ ℝ).comap rightTraceL

@[simp, grind =]
theorem mem_rightZeroH1Submodule_iff (v : TauCeti.W1p volume Ω₁ 2) :
    v ∈ rightZeroH1Submodule ↔ (TauCeti.W1p.intervalTraceL zero_lt_one v).2 = 0 := by
  rw [rightZeroH1Submodule, ClosedSubmodule.mem_comap, ClosedSubmodule.mem_bot]
  rfl

/-- Hilbert Sobolev space `H¹₀)(0, 1) = {v ∈ W^{1,2}(0, 1) : v(1) = 0}` equipped with the
derivative inner product `⟪v₁, v₂⟫ = ∫₀¹ v₁'(x) v₂'(x) dx`. -/
@[ext]
structure RightZeroH1 where
  /-- The underlying `W^{1,2}((0, 1))` Sobolev element. -/
  toW1p : TauCeti.W1p volume Ω₁ 2
  /-- Homogeneous right-endpoint trace condition `v(1) = 0`. -/
  right_trace_zero : (TauCeti.W1p.intervalTraceL zero_lt_one toW1p).2 = 0

namespace RightZeroH1

instance : Zero RightZeroH1 := ⟨⟨0, by simp⟩⟩
instance : Add RightZeroH1 :=
  ⟨fun v₁ v₂ ↦ ⟨v₁.toW1p + v₂.toW1p, by
    rw [map_add, Prod.snd_add, v₁.right_trace_zero, v₂.right_trace_zero, add_zero]⟩⟩
instance : Neg RightZeroH1 :=
  ⟨fun v ↦ ⟨-v.toW1p, by rw [map_neg, Prod.snd_neg, v.right_trace_zero, neg_zero]⟩⟩
instance : Sub RightZeroH1 :=
  ⟨fun v₁ v₂ ↦ ⟨v₁.toW1p - v₂.toW1p, by
    rw [map_sub, Prod.snd_sub, v₁.right_trace_zero, v₂.right_trace_zero, sub_zero]⟩⟩
instance : SMul ℕ RightZeroH1 :=
  ⟨fun n v ↦ ⟨n • v.toW1p, by
    rw [map_nsmul]
    change n • (TauCeti.W1p.intervalTraceL zero_lt_one v.toW1p).2 = 0
    rw [v.right_trace_zero, smul_zero]⟩⟩
instance : SMul ℤ RightZeroH1 :=
  ⟨fun n v ↦ ⟨n • v.toW1p, by
    rw [map_zsmul]
    change n • (TauCeti.W1p.intervalTraceL zero_lt_one v.toW1p).2 = 0
    rw [v.right_trace_zero, smul_zero]⟩⟩
instance : SMul ℝ RightZeroH1 :=
  ⟨fun c v ↦ ⟨c • v.toW1p, by
    rw [map_smul]
    change c • (TauCeti.W1p.intervalTraceL zero_lt_one v.toW1p).2 = 0
    rw [v.right_trace_zero, smul_zero]⟩⟩

@[simp] theorem toW1p_zero : (0 : RightZeroH1).toW1p = 0 := by rfl
@[simp] theorem toW1p_add (v₁ v₂ : RightZeroH1) :
    (v₁ + v₂).toW1p = v₁.toW1p + v₂.toW1p := by rfl
@[simp] theorem toW1p_neg (v : RightZeroH1) : (-v).toW1p = -v.toW1p := by rfl
@[simp] theorem toW1p_sub (v₁ v₂ : RightZeroH1) :
    (v₁ - v₂).toW1p = v₁.toW1p - v₂.toW1p := by rfl
@[simp] theorem toW1p_smul (c : ℝ) (v : RightZeroH1) : (c • v).toW1p = c • v.toW1p := by rfl

/-- Injectivity of `RightZeroH1.toW1p`. -/
theorem toW1p_injective : Function.Injective RightZeroH1.toW1p :=
  fun _ _ h ↦ RightZeroH1.ext h

instance instAddCommGroup : AddCommGroup RightZeroH1 :=
  fast_instance% toW1p_injective.addCommGroup _ toW1p_zero toW1p_add toW1p_neg toW1p_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleReal : Module ℝ RightZeroH1 :=
  fast_instance% toW1p_injective.module ℝ
    { toFun := toW1p, map_zero' := toW1p_zero, map_add' := toW1p_add } toW1p_smul

/-- Exact integral representation `v(x) = -∫ₓ¹ v'(s) ds` for every `x ∈ [0, 1]`. -/
theorem intervalRepresentativeL_eq_neg_integral (v : RightZeroH1) (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one v.toW1p x =
      -∫ s in x.1..1, TauCeti.W1p.gradient v.toW1p s := by
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one v.toW1p
    x ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have h1 : TauCeti.W1p.intervalRepresentativeL zero_lt_one v.toW1p
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ = 0 := by
    simpa [TauCeti.W1p.intervalTraceL_apply] using v.right_trace_zero
  linarith

/-- Almost everywhere on `(0, 1)`, `v(x) = -∫ₓ¹ v'(s) ds`. -/
theorem value_ae_eq_neg_integral (v : RightZeroH1) :
    (TauCeti.W1p.value v.toW1p : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ -∫ s in x..1, TauCeti.W1p.gradient v.toW1p s := by
  filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v.toW1p,
    ae_restrict_mem measurableSet_Ioo] with x hx hmx
  rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmx)]
  exact intervalRepresentativeL_eq_neg_integral v ⟨x, Ioo_subset_Icc_self hmx⟩

/-- **Poincaré bound on `H¹₀)(0, 1)`**: `‖v‖_{L²} ≤ ‖v'‖_{L²}`. -/
theorem norm_value_le_norm_gradient (v : RightZeroH1) :
    ‖TauCeti.W1p.value v.toW1p‖ ≤ ‖TauCeti.W1p.gradient v.toW1p‖ :=
  norm_value_le_norm_gradient_of_trace_zero v.toW1p (Or.inr v.right_trace_zero)

/-- Inner-product core on `RightZeroH1` given by `⟪v₁', v₂'⟫_{L²}`. -/
@[instance_reducible, expose] def innerCore : InnerProductSpace.Core ℝ RightZeroH1 where
  inner v₁ v₂ := ⟪TauCeti.W1p.gradient v₁.toW1p, TauCeti.W1p.gradient v₂.toW1p⟫_ℝ
  conj_inner_symm _ _ := by simp only [conj_trivial, real_inner_comm]
  re_inner_nonneg _ := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite v hv := by
    have hg0 : TauCeti.W1p.gradient v.toW1p = 0 := inner_self_eq_zero.mp hv
    have hv0 : TauCeti.W1p.value v.toW1p = 0 := by
      have hp := norm_value_le_norm_gradient v
      rw [hg0, norm_zero] at hp
      exact norm_le_zero_iff.mp hp
    apply toW1p_injective
    apply TauCeti.W1p.ext_value
    rw [hv0, toW1p_zero, ← TauCeti.W1p.valueL_apply, map_zero]
  add_left v₁ v₂ v₃ := by
    change ⟪TauCeti.W1p.gradient (v₁.toW1p + v₂.toW1p), TauCeti.W1p.gradient v₃.toW1p⟫_ℝ = _
    simp only [TauCeti.W1p.gradient_add, inner_add_left]
  smul_left v₁ v₂ c := by
    change ⟪TauCeti.W1p.gradient (c • v₁.toW1p), TauCeti.W1p.gradient v₂.toW1p⟫_ℝ = _
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply,
      real_inner_smul_left, conj_trivial]

instance instNormedAddCommGroup : NormedAddCommGroup RightZeroH1 :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := innerCore)

instance instInnerProductSpace : InnerProductSpace ℝ RightZeroH1 :=
  InnerProductSpace.ofCore innerCore.toCore

/-- Integral representation `⟪v₁, v₂⟫ = ∫₀¹ v₁'(x) v₂'(x) dx` on `RightZeroH1`. -/
theorem inner_eq_intervalIntegral (v₁ v₂ : RightZeroH1) :
    ⟪v₁, v₂⟫_ℝ = ∫ x in (0 : ℝ)..1,
      TauCeti.W1p.gradient v₁.toW1p x * TauCeti.W1p.gradient v₂.toW1p x := by
  change ⟪TauCeti.W1p.gradient v₁.toW1p, TauCeti.W1p.gradient v₂.toW1p⟫_ℝ = _
  exact inner_unitIntervalL2_eq_intervalIntegral _ _

/-- Exact equality `‖v‖ = ‖v'‖_{L²}` on `RightZeroH1`. -/
theorem norm_eq_norm_gradient (v : RightZeroH1) : ‖v‖ = ‖TauCeti.W1p.gradient v.toW1p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  rfl

/-- `L²` value norm bound `‖v‖_{L²} ≤ ‖v‖` on `RightZeroH1`. -/
theorem norm_value_le (v : RightZeroH1) : ‖TauCeti.W1p.value v.toW1p‖ ≤ ‖v‖ := by
  rw [norm_eq_norm_gradient]
  exact norm_value_le_norm_gradient v

/-- Graph norm comparison `‖v.toW1p‖ ≤ √2 ‖v‖` on `RightZeroH1`. -/
theorem norm_toW1p_le (v : RightZeroH1) : ‖v.toW1p‖ ≤ Real.sqrt 2 * ‖v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt zero_le_two,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq, norm_eq_norm_gradient]
  linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_value_le_norm_gradient v) 2]

end RightZeroH1

private lemma neg_gradient_inv_aux (u : UnitIntervalL2) :
    ∃ w : TauCeti.W1p volume Ω₁ 2,
      TauCeti.W1p.gradient w = -u ∧
      ∀ x : Icc (0 : ℝ) 1,
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w x = ∫ s in x.1..1, (u : ℝ → ℝ) s := by
  have hu_int : IntegrableOn (u : ℝ → ℝ) (Ioo 0 1) volume :=
    (Lp.memLp u).integrable (by norm_num)
  have hu_interval : IntervalIntegrable (u : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 hu_int
  let C : ℝ := ∫ s in (0 : ℝ)..1, (u : ℝ → ℝ) s
  let V : ℝ → ℝ := fun x ↦ ∫ s in x..1, (u : ℝ → ℝ) s
  have hV_eq : ∀ x ∈ Icc (0 : ℝ) 1, V x = C - ∫ s in (0 : ℝ)..x, (u : ℝ → ℝ) s := fun x hx ↦ by
    have h1 := hu_interval.mono_set (uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc hx))
    have h2 := hu_interval.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc hx) right_mem_uIcc)
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    dsimp [V, C]
    linarith
  have hprim_cont : ContinuousOn (fun x ↦ ∫ s in (0 : ℝ)..x, (u : ℝ → ℝ) s) (Icc 0 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo hu_int
      (left_mem_Icc.mpr zero_le_one)
  have hV_cont : ContinuousOn V (Icc 0 1) :=
    (continuousOn_const.sub hprim_cont).congr fun x hx ↦ hV_eq x hx
  have hV_memLp : MemLp V 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_unitInterval_of_continuousOn hV_cont
  have hweak_V : TauCeti.HasWeakLineDerivOn volume Ω₁ V (fun x ↦ -(u : ℝ → ℝ) x) 1 := by
    have h0 := (TauCeti.hasWeakLineDerivOn_const (μ := volume) (Ω := Ω₁) (v := 1) C).sub
      (TauCeti.hasWeakLineDerivOn_intervalIntegral_left hu_int)
    refine (h0.congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (by ext x; simp))
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hV_eq x (Ioo_subset_Icc_self hx)).symm
  have hF : TauCeti.HasWeakFDerivOn volume Ω₁ (hV_memLp.toLp V)
      (fun x ↦ innerSL ℝ ((-u : UnitIntervalL2) x)) := by
    refine TauCeti.hasWeakFDerivOn_iff.2 fun v ↦ ?_
    have hsmul := hweak_V.smul_direction v
    simp only [smul_eq_mul, mul_one] at hsmul
    refine (hsmul.congr_ae hV_memLp.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_neg u] with x hx
    simp only [Pi.smul_apply, smul_eq_mul, hx, Pi.neg_apply, innerSL_apply_apply,
      RCLike.inner_apply, conj_trivial]
  let w : TauCeti.W1p volume Ω₁ 2 := TauCeti.W1p.mk (hV_memLp.toLp V) (-u) hF
  refine ⟨w, TauCeti.W1p.gradient_mk _ _ _, fun x ↦ ?_⟩
  let wc : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun t ↦ V t.1, hV_cont.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one w = wc := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one w wc]
    rw [TauCeti.W1p.value_mk]
    filter_upwards [hV_memLp.coeFn_toLp, ae_restrict_mem measurableSet_Ioo] with t ht hmt
    change hV_memLp.toLp V t = V (projIcc 0 1 zero_le_one t)
    rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hmt)]
    exact ht
  rw [hrep]
  rfl

/-- Inverse of `v ↦ -v'` from `UnitIntervalL2` into `RightZeroH1`, with continuous representative
`x ↦ ∫ₓ¹ u(s) ds`. -/
def invNegDerivRightZero (u : UnitIntervalL2) : RightZeroH1 :=
  ⟨(neg_gradient_inv_aux u).choose, by
    rw [TauCeti.W1p.intervalTraceL_apply]
    simpa using (neg_gradient_inv_aux u).choose_spec.2 ⟨1, right_mem_Icc.mpr zero_le_one⟩⟩

/-- Weak derivative identity `(invNegDerivRightZero u)' = -u`. -/
@[simp, grind =]
theorem gradient_invNegDerivRightZero (u : UnitIntervalL2) :
    TauCeti.W1p.gradient (invNegDerivRightZero u).toW1p = -u :=
  (neg_gradient_inv_aux u).choose_spec.1

/-- Explicit integral formula for the continuous representative of `invNegDerivRightZero u`:
`(invNegDerivRightZero u)(x) = ∫ₓ¹ u(s) ds` for every `x ∈ [0, 1]`. -/
@[grind =]
theorem intervalRepresentativeL_invNegDerivRightZero (u : UnitIntervalL2) (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (invNegDerivRightZero u).toW1p x =
      ∫ s in x.1..1, (u : ℝ → ℝ) s :=
  (neg_gradient_inv_aux u).choose_spec.2 x

/-- Linear isometric equivalence `RightZeroH1 ≃ₗᵢ[ℝ] UnitIntervalL2` given by `v ↦ -v'`, with
inverse `invNegDerivRightZero`. -/
def negDerivRightZero : RightZeroH1 ≃ₗᵢ[ℝ] UnitIntervalL2 where
  toFun v := -TauCeti.W1p.gradient v.toW1p
  invFun := invNegDerivRightZero
  left_inv v := by
    apply RightZeroH1.toW1p_injective
    apply sub_eq_zero.mp
    have hg : TauCeti.W1p.gradient ((invNegDerivRightZero (-TauCeti.W1p.gradient v.toW1p)).toW1p -
        v.toW1p) = 0 := by
      rw [TauCeti.W1p.gradient_sub, gradient_invNegDerivRightZero, neg_neg, sub_self]
    have hv : TauCeti.W1p.value ((invNegDerivRightZero (-TauCeti.W1p.gradient v.toW1p)).toW1p -
        v.toW1p) = 0 := by
      have hp :=
        (invNegDerivRightZero (-TauCeti.W1p.gradient v.toW1p) - v).norm_value_le_norm_gradient
      change ‖TauCeti.W1p.value ((invNegDerivRightZero (-TauCeti.W1p.gradient v.toW1p)).toW1p -
        v.toW1p)‖ ≤ ‖TauCeti.W1p.gradient
          ((invNegDerivRightZero (-TauCeti.W1p.gradient v.toW1p)).toW1p - v.toW1p)‖ at hp
      rw [hg, norm_zero] at hp
      exact norm_le_zero_iff.mp hp
    apply TauCeti.W1p.ext_value
    rw [hv, ← TauCeti.W1p.valueL_apply, map_zero]
  right_inv u := by
    dsimp only
    rw [gradient_invNegDerivRightZero, neg_neg]
  map_add' v₁ v₂ := by
    change -TauCeti.W1p.gradient (v₁.toW1p + v₂.toW1p) =
      -TauCeti.W1p.gradient v₁.toW1p + -TauCeti.W1p.gradient v₂.toW1p
    rw [TauCeti.W1p.gradient_add, neg_add]
  map_smul' c v := by
    change -TauCeti.W1p.gradient (c • v.toW1p) = c • (-TauCeti.W1p.gradient v.toW1p)
    rw [← TauCeti.W1p.gradientL_apply, map_smul, TauCeti.W1p.gradientL_apply, smul_neg]
  norm_map' v := by
    change ‖-TauCeti.W1p.gradient v.toW1p‖ = ‖v‖
    rw [norm_neg, RightZeroH1.norm_eq_norm_gradient]

/-- Definitional formula for `negDerivRightZero`. -/
theorem negDerivRightZero_def (v : RightZeroH1) :
    negDerivRightZero v = -TauCeti.W1p.gradient v.toW1p := by
  rfl

@[simp, grind =]
theorem negDerivRightZero_apply (v : RightZeroH1) :
    negDerivRightZero v = -TauCeti.W1p.gradient v.toW1p := by
  rfl

@[simp, grind =]
theorem negDerivRightZero_symm_apply (u : UnitIntervalL2) :
    negDerivRightZero.symm u = invNegDerivRightZero u := by
  rfl

instance RightZeroH1.instCompleteSpace : CompleteSpace RightZeroH1 := by
  refine Metric.complete_of_cauchySeq_tendsto fun v hv ↦ ?_
  have hcov : CauchySeq (fun n ↦ negDerivRightZero (v n)) :=
    negDerivRightZero.isometry.uniformContinuous.comp_cauchySeq hv
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcov
  refine ⟨negDerivRightZero.symm u, ?_⟩
  have hfn : (fun n ↦ negDerivRightZero.symm (negDerivRightZero (v n))) = v := by
    ext1 n; exact negDerivRightZero.symm_apply_apply (v n)
  rw [← hfn]
  exact (negDerivRightZero.symm.continuous.tendsto u).comp hu

instance RightZeroH1.instNontrivial : Nontrivial RightZeroH1 := by
  have h0 : (dirichletSineL2 0 : UnitIntervalL2) ≠ 0 := by
    intro hzero
    have hnorm := orthonormal_dirichletSineL2.norm_eq_one 0
    rw [hzero, norm_zero] at hnorm
    norm_num at hnorm
  exact ⟨⟨invNegDerivRightZero (dirichletSineL2 0), 0, fun h ↦ h0 (by
    have := congrArg negDerivRightZero h
    rw [← negDerivRightZero_symm_apply, negDerivRightZero.apply_symm_apply, map_zero] at this
    exact this)⟩⟩

/-- Continuous inclusion `RightZeroH1 →L[ℝ] W^{1,2}((0, 1))`. -/
def rightZeroH1ToW1pL : RightZeroH1 →L[ℝ] TauCeti.W1p volume Ω₁ 2 :=
  LinearMap.mkContinuous
    { toFun := RightZeroH1.toW1p
      map_add' := RightZeroH1.toW1p_add
      map_smul' := RightZeroH1.toW1p_smul }
    (Real.sqrt 2) RightZeroH1.norm_toW1p_le

@[grind =]
theorem rightZeroH1ToW1pL_apply (v : RightZeroH1) : rightZeroH1ToW1pL v = v.toW1p := by
  rfl

/-- Continuous `L²(0, 1)` value embedding `RightZeroH1 →L[ℝ] UnitIntervalL2`. -/
def rightZeroH1ValueL : RightZeroH1 →L[ℝ] UnitIntervalL2 :=
  TauCeti.W1p.valueL.comp rightZeroH1ToW1pL

@[simp, grind =]
theorem rightZeroH1ValueL_apply (v : RightZeroH1) :
    rightZeroH1ValueL v = TauCeti.W1p.value v.toW1p := by
  rw [rightZeroH1ValueL, ContinuousLinearMap.comp_apply, rightZeroH1ToW1pL_apply,
    TauCeti.W1p.valueL_apply]

/-- Continuous point evaluation functional `v ↦ v(x₀)` on `RightZeroH1` for `x₀ ∈ [0, 1]`. -/
def rightZeroH1EvalAt (x₀ : Icc (0 : ℝ) 1) : StrongDual ℝ RightZeroH1 :=
  ((ContinuousMap.evalCLM ℝ x₀).comp
    (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)).comp rightZeroH1ToW1pL

/-- Definitional formula for `rightZeroH1EvalAt`. -/
theorem rightZeroH1EvalAt_def (x₀ : Icc (0 : ℝ) 1) :
    rightZeroH1EvalAt x₀ =
      ((ContinuousMap.evalCLM ℝ x₀).comp
        (TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one)).comp rightZeroH1ToW1pL := by
  rfl

@[simp, grind =]
theorem rightZeroH1EvalAt_apply (x₀ : Icc (0 : ℝ) 1) (v : RightZeroH1) :
    rightZeroH1EvalAt x₀ v = TauCeti.W1p.intervalRepresentativeL zero_lt_one v.toW1p x₀ := by
  rw [rightZeroH1EvalAt_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    rightZeroH1ToW1pL_apply, ContinuousMap.evalCLM_apply]

/-- Pointwise bound `|v(x₀)| ≤ ‖v‖` on `RightZeroH1`. -/
theorem abs_rightZeroH1EvalAt_le (x₀ : Icc (0 : ℝ) 1) (v : RightZeroH1) :
    |rightZeroH1EvalAt x₀ v| ≤ ‖v‖ := by
  rw [rightZeroH1EvalAt_apply, RightZeroH1.norm_eq_norm_gradient]
  exact abs_intervalRepresentativeL_le_norm_gradient_of_trace_zero v.toW1p
    (Or.inr v.right_trace_zero) x₀

/-- Evaluation of `rightZeroH1EvalAt x₀` on `invNegDerivRightZero u`: `∫ₓ¹ u(s) ds`. -/
@[grind =]
theorem rightZeroH1EvalAt_invNegDerivRightZero (x₀ : Icc (0 : ℝ) 1) (u : UnitIntervalL2) :
    rightZeroH1EvalAt x₀ (invNegDerivRightZero u) = ∫ s in x₀.1..1, (u : ℝ → ℝ) s := by
  rw [rightZeroH1EvalAt_apply, intervalRepresentativeL_invNegDerivRightZero]

/-- The Dirac delta functional `δ_{1/2}(v) = v(1 / 2)` as an element of
`StrongDual ℝ RightZeroH1`. -/
def diracHalfRightZeroH1 : StrongDual ℝ RightZeroH1 :=
  rightZeroH1EvalAt ⟨1 / 2, by norm_num⟩

/-- Definitional formula for `diracHalfRightZeroH1`. -/
theorem diracHalfRightZeroH1_def :
    diracHalfRightZeroH1 = rightZeroH1EvalAt ⟨1 / 2, by norm_num⟩ := by
  rfl

@[simp, grind =]
theorem diracHalfRightZeroH1_apply (v : RightZeroH1) :
    diracHalfRightZeroH1 v =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one v.toW1p ⟨1 / 2, by norm_num⟩ := by
  rw [diracHalfRightZeroH1_def, rightZeroH1EvalAt_apply]

/-- `diracHalfRightZeroH1` is a nonzero element of `StrongDual ℝ RightZeroH1`,
witnessed by `invNegDerivRightZero (Lp.const 2 _ 1)` which evaluates to `1 / 2` at `1 / 2`. -/
theorem diracHalfRightZeroH1_ne_zero : diracHalfRightZeroH1 ≠ 0 := by
  intro h0
  let c₁ : UnitIntervalL2 := Lp.const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)
  have heval := DFunLike.congr_fun h0 (invNegDerivRightZero c₁)
  rw [diracHalfRightZeroH1_apply, intervalRepresentativeL_invNegDerivRightZero,
    zero_apply] at heval
  have hc₁ : ∫ s in (1 / 2 : ℝ)..1, (c₁ : ℝ → ℝ) s = 1 / 2 := by
    have hcongr : ∫ s in (1 / 2 : ℝ)..1, (c₁ : ℝ → ℝ) s = ∫ _s in (1 / 2 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae1 : ∀ᵐ s ∂volume.restrict (Ioc (1 / 2 : ℝ) 1), (c₁ : ℝ → ℝ) s = 1 := by
        change (c₁ : ℝ → ℝ) =ᵐ[volume.restrict (Ioc (1 / 2 : ℝ) 1)] Function.const ℝ (1 : ℝ)
        rw [← restrict_Ioo_eq_restrict_Ioc]
        exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_left (by norm_num))
          (Lp.coeFn_const 2 (volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ))
      rw [ae_restrict_iff' measurableSet_Ioc] at hae1
      filter_upwards [hae1] with s hs hsI
      rw [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hsI
      exact hs hsI
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  linarith

end Papers.arxiv_2211_03627

end
