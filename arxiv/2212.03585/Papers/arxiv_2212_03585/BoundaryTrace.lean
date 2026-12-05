module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_03585.EnergyEstimates
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Boundary Traces, Multiplier Integration by Parts, and Auxiliary Elliptic Solver

This module builds the Section 4 analytic infrastructure for `Papers.«arxiv-2212.03585»`:
* Lifting `h10Deriv u` to `W^{1,2}(0, 1)` whenever `IsH2Dirichlet u`, yielding the continuous
  representative `h10DerivRep u` and endpoint traces `h10DerivTrace0 u = u_x(0)` and
  `h10DerivTrace1 u = u_x(1)`, together with the second-order integration-by-parts formula for
  `[u_x φ_x]_{x=0}^{x=1}` (`\eqref{4:15}`).
* Integration-by-parts identities with the multiplier `q(x) = 2 - 4x` (`\eqref{4:19}`) needed in
  Lemma 4.5 (`\eqref{4:22}`, `\eqref{4:27}`, `\eqref{4:28}`).
* The repaired auxiliary elliptic multiplier `w` (`-w_{xx} = (b/μ) φ_x`, `w(0) = w(1) = 0`) as a
  bounded linear operator `ellipticMultiplierW : L2Space →L[ℝ] H10Space`, satisfying `\eqref{4:8}`,
  `\eqref{4:9}`, and `\eqref{4:10}` for Lemma 4.3 and Lemma 4.7.
* The exponentially weighted `y`-direction integration-by-parts identity on `L²(0, 1; H¹(0, 1))`
  for `I_4(t) = ∫₀¹ ∫₀¹ e^{-2τ y} z² dy dx` (Lemma 4.6, `\eqref{4:29}`–`\eqref{4:30}`).

## Main declarations

* `h10DerivLift`, `h10DerivTrace0`, `h10DerivTrace1`: `W^{1,2}` lift and endpoint traces of `u_x`.
* `h2_ibp_first`: `u_x(1) φ_x(1) - u_x(0) φ_x(0) = ∫₀¹ (u_xx φ_x + u_x φ_xx) dx`.
* `multiplierQ`: `q(x) = 2 - 4x`, with `h2_multiplierQ_ibp`, `h10_multiplierQ_ibp`, and
  `h10_multiplierQ_nonlinearity_ibp`.
* `constUnitL2`, `ellipticMultiplierW`: bounded linear operator solving `-w_{xx} = (b/μ) φ_x`,
  `w(0) = w(1) = 0`.
* `delayWeightL2`, `delay_weighted_ibp_y`: weighted `y`-integration by parts for `I_4`.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`, Section 4:
  `\eqref{4:6}` (repaired), `\eqref{4:8}`–`\eqref{4:10}`, `\eqref{4:15}`, `\eqref{4:19}`,
  `\eqref{4:22}`–`\eqref{4:28}`, `\eqref{4:29}`–`\eqref{4:30}`.

## Formalization Notes

* `\eqref{4:6}` (line 531) writes `-w_x = (b/μ) φ`, `w(0) = w(1) = 0`, which is overdetermined when
  `∫₀¹ φ dx ≠ 0`; `ellipticMultiplierW` solves the repaired elliptic problem `-w_{xx} = (b/μ) φ_x`,
  `w(0) = w(1) = 0`, i.e., `w(x) = (b/μ)(x ∫₀¹ φ(s) ds - ∫₀ˣ φ(s) ds)`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalBT : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareBT : IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

private instance instIsFiniteMeasureIooBT :
    IsFiniteMeasure (volume.restrict ((⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : Opens ℝ) : Set ℝ)) :=
  Real.isFiniteMeasure_restrict_Ioo 0 1

private def h10ToW1p (φ : H10Space) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := φ.1

private lemma h10ToW1p_mem (φ : H10Space) :
    h10ToW1p φ ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
  φ.2

/-- Constant function on `(0, 1)` viewed as an element of `L²(0, 1)`. -/
def constUnitL2 (c : ℝ) : L2Space := (memLp_const c).toLp (fun _ => c)

theorem constUnitL2_ae_eq (c : ℝ) :
    constUnitL2 c =ᵐ[unitIntervalMeasure] fun _ => c :=
  (memLp_const c).coeFn_toLp

private lemma l2_inner_eq_integralBT (f g : L2Space) :
    ⟪f, g⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, f x * g x := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

private lemma ae_uIoc_of_ae_unitIntervalBT {P : ℝ → Prop}
    (h : ∀ᵐ s ∂unitIntervalMeasure, P s) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ᵐ s, s ∈ uIoc 0 y → P s := by
  rw [uIoc_of_le hy0]
  have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), P s := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact h
  exact (ae_restrict_iff' measurableSet_Ioc).mp
    (ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hy1) h_ioc)

/-- Every `h ∈ L²(0, 1)` and `c₀ ∈ ℝ` define a `W^{1,2}(0, 1)` primitive whose value is
`c₀ + ∫₀ʸ h(s) ds`, weak derivative is `h`, and endpoint traces are `(c₀, c₀ + ∫₀¹ h(s) ds)`. -/
private lemma exists_w1p_primitiveBT (h : L2Space) (c₀ : ℝ) :
    ∃ u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
        (fun y => c₀ + ∫ s in (0 : ℝ)..y, h s) ∧
      TauCeti.W1p.gradient u = h ∧
      TauCeti.W1p.intervalTraceL zero_lt_one u = (c₀, c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) := by
  let g : ℝ → ℝ := fun y => c₀ + ∫ s in (0 : ℝ)..y, h s
  have hint_h : IntegrableOn h (Ioo (0 : ℝ) 1) := (Lp.memLp h).integrable (by norm_num)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    refine continuousOn_const.add ?_
    simpa using TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hint_h (left_mem_Icc.2 zero_le_one)
  have hg_memLp : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) 1)) :=
      (hg_cont.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
    rw [memLp_two_iff_integrable_sq hmeas]
    exact ((hg_cont.pow 2).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hw_prim : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun y => ∫ s in (0 : ℝ)..y, h s) h 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left hint_h
  have hw_const : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (fun _ => c₀) (0 : ℝ → ℝ) 1 :=
    TauCeti.hasWeakLineDerivOn_const c₀
  have hw_g : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g h 1 := by
    convert hw_const.add hw_prim using 1
    simp
  let D : ℝ → ℝ →L[ℝ] ℝ := fun y => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (h y)
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g D := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    convert hw_g.smul_direction v using 1
    · funext y; simp [D]
    · simp
  have hD_memLp : MemLp D 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (Lp.memLp h).of_le
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable h))
      (ae_of_all _ fun y => by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        simp [D, mul_comm])
  obtain ⟨u, hu_val, hu_grad_ae⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hg_memLp hD_memLp hw_fderiv
  have hu_grad : TauCeti.W1p.gradient u = h := by
    refine Lp.ext (?_ :
      (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] (h : ℝ → ℝ))
    filter_upwards [hu_grad_ae] with y hy
    rw [hy]
    have hdual : (InnerProductSpace.toDual ℝ ℝ) (h y) = D y :=
      ContinuousLinearMap.ext fun v => by simp [D]
    rw [← hdual, LinearIsometryEquiv.symm_apply_apply]
  let gC : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict g, hg_cont.domRestrict⟩
  have hrep_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one u = gC := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with y hy hyIoo
    rw [hy, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hyIoo)]
    rfl
  have htr : TauCeti.W1p.intervalTraceL zero_lt_one u =
      (c₀, c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrep_eq]
    ext
    · change g 0 = c₀
      simp [g]
    · change g 1 = c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s
      simp [g]
  exact ⟨u, hu_val, hu_grad, htr⟩

/-! ### Section 1: Lifting `h10Deriv u` to `W^{1,2}(0, 1)` and second-order boundary traces -/

private lemma exists_w1p_h10Deriv {u : H10Space} (hu : IsH2Dirichlet u) :
    ∃ v : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value v = h10Deriv u ∧
      TauCeti.W1p.gradient v = weakSecondDeriv u := by
  let w : L2Space := weakSecondDeriv u
  obtain ⟨v₀, _, hv₀_grad, _⟩ := exists_w1p_primitiveBT w 0
  let v₀Val : L2Space := TauCeti.W1p.value v₀
  let d : L2Space := h10Deriv u - v₀Val
  have hd_orth : ∀ φ : H10Space, ∫ x in Ioo (0 : ℝ) 1, d x * h10Deriv φ x = 0 := by
    intro φ
    have hφ0 : TauCeti.W1p.intervalTraceL zero_lt_one (h10ToW1p φ) = (0, 0) :=
      (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one
        (h10ToW1p φ)).mp (h10ToW1p_mem φ)
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one v₀
      (h10ToW1p φ)
    rw [hφ0] at hibp
    simp only [mul_zero, sub_self, zero_sub] at hibp
    have hae1 : (fun x => v₀Val x * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
        fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one v₀
          (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (h10ToW1p φ) x := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v₀] with x hx
      exact congrArg (· * h10Deriv φ x) hx
    have hae2 : (fun x => w x * h10Val φ x) =ᵐ[unitIntervalMeasure]
        fun x => TauCeti.W1p.gradient v₀ x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10ToW1p φ)
            (projIcc 0 1 zero_le_one x) := by
      rw [hv₀_grad]
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one
        (h10ToW1p φ)] with x hx
      exact congrArg (w x * ·) hx
    have hv₀_int : ∫ x in Ioo (0 : ℝ) 1, v₀Val x * h10Deriv φ x =
        - ∫ x in Ioo (0 : ℝ) 1, w x * h10Val φ x := by
      calc ∫ x in Ioo (0 : ℝ) 1, v₀Val x * h10Deriv φ x
          = ∫ x in Ioo (0 : ℝ) 1,
              TauCeti.W1p.intervalRepresentativeL zero_lt_one v₀ (projIcc 0 1 zero_le_one x) *
                TauCeti.W1p.gradient (h10ToW1p φ) x := integral_congr_ae hae1
        _ = ∫ x in (0 : ℝ)..1,
              TauCeti.W1p.intervalRepresentativeL zero_lt_one v₀ (projIcc 0 1 zero_le_one x) *
                TauCeti.W1p.gradient (h10ToW1p φ) x := by
              rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        _ = - ∫ x in (0 : ℝ)..1,
              TauCeti.W1p.gradient v₀ x *
                TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10ToW1p φ)
                  (projIcc 0 1 zero_le_one x) := hibp
        _ = - ∫ x in Ioo (0 : ℝ) 1,
              TauCeti.W1p.gradient v₀ x *
                TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10ToW1p φ)
                  (projIcc 0 1 zero_le_one x) := by
              rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        _ = - ∫ x in Ioo (0 : ℝ) 1, w x * h10Val φ x :=
              congrArg Neg.neg (integral_congr_ae hae2).symm
    have hint1 : Integrable (fun x => h10Deriv u x * h10Deriv φ x) unitIntervalMeasure :=
      (Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Deriv φ))
    have hint2 : Integrable (fun x => v₀Val x * h10Deriv φ x) unitIntervalMeasure :=
      (Lp.memLp v₀Val).integrable_mul (Lp.memLp (h10Deriv φ))
    have hae_sub : (fun x => d x * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
        fun x => h10Deriv u x * h10Deriv φ x - v₀Val x * h10Deriv φ x := by
      filter_upwards [Lp.coeFn_sub (h10Deriv u) v₀Val] with x hx
      rw [hx, Pi.sub_apply, sub_mul]
    change ∫ x, d x * h10Deriv φ x ∂unitIntervalMeasure = 0
    rw [integral_congr_ae hae_sub, integral_sub hint1 hint2]
    change (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv φ x) -
      (∫ x in Ioo (0 : ℝ) 1, v₀Val x * h10Deriv φ x) = 0
    rw [hv₀_int, weakSecondDeriv_spec hu φ]
    ring
  set m : ℝ := ∫ x in Ioo (0 : ℝ) 1, d x
  let mL2 : L2Space := constUnitL2 m
  let d₀ : L2Space := d - mL2
  have hd₀_int : ∫ x in (0 : ℝ)..(1 : ℝ), d₀ x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hi_d : Integrable (d : ℝ → ℝ) unitIntervalMeasure := (Lp.memLp d).integrable (by norm_num)
    have hi_m : Integrable (mL2 : ℝ → ℝ) unitIntervalMeasure :=
      (Lp.memLp mL2).integrable (by norm_num)
    have hae_sub : (fun x => d₀ x) =ᵐ[unitIntervalMeasure] fun x => d x - mL2 x :=
      Lp.coeFn_sub d mL2
    have hm_int : ∫ x in Ioo (0 : ℝ) 1, mL2 x = m := by
      change ∫ x, mL2 x ∂unitIntervalMeasure = m
      rw [integral_congr_ae (constUnitL2_ae_eq m), integral_const, Measure.real,
        unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    change ∫ x, d₀ x ∂unitIntervalMeasure = 0
    rw [integral_congr_ae hae_sub, integral_sub hi_d hi_m]
    change m - ∫ x in Ioo (0 : ℝ) 1, mL2 x = 0
    rw [hm_int, sub_self]
  obtain ⟨ΦW, _, hΦW_grad, hΦW_tr⟩ := exists_w1p_primitiveBT d₀ 0
  rw [zero_add, hd₀_int] at hΦW_tr
  have hΦ_mem : ΦW ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one ΦW).mpr
      hΦW_tr
  let Φ : H10Space := ⟨ΦW, hΦ_mem⟩
  have hΦ_deriv : h10Deriv Φ = d₀ := hΦW_grad
  have hd₀_sq : ∫ x in Ioo (0 : ℝ) 1, (d₀ x) ^ 2 = 0 := by
    have hae_sq : (fun x => (d₀ x) ^ 2) =ᵐ[unitIntervalMeasure]
        fun x => d x * h10Deriv Φ x - mL2 x * h10Deriv Φ x := by
      filter_upwards [Lp.coeFn_sub d mL2] with x hx
      have hd₀x : d₀ x = d x - mL2 x := hx
      rw [hΦ_deriv, hd₀x]
      ring
    have hi1 : Integrable (fun x => d x * h10Deriv Φ x) unitIntervalMeasure :=
      (Lp.memLp d).integrable_mul (Lp.memLp (h10Deriv Φ))
    have hi2 : Integrable (fun x => mL2 x * h10Deriv Φ x) unitIntervalMeasure :=
      (Lp.memLp mL2).integrable_mul (Lp.memLp (h10Deriv Φ))
    have hm_orth : ∫ x in Ioo (0 : ℝ) 1, mL2 x * h10Deriv Φ x = 0 := by
      have hae_m : (fun x => mL2 x * h10Deriv Φ x) =ᵐ[unitIntervalMeasure]
          fun x => m * d₀ x := by
        filter_upwards [constUnitL2_ae_eq m] with x hx
        rw [hx, hΦ_deriv]
      change ∫ x, mL2 x * h10Deriv Φ x ∂unitIntervalMeasure = 0
      rw [integral_congr_ae hae_m, integral_const_mul]
      have hd₀_ioo : ∫ x in Ioo (0 : ℝ) 1, d₀ x = 0 := by
        rwa [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      change m * ∫ x in Ioo (0 : ℝ) 1, d₀ x = 0
      rw [hd₀_ioo, mul_zero]
    change ∫ x, (d₀ x) ^ 2 ∂unitIntervalMeasure = 0
    rw [integral_congr_ae hae_sq, integral_sub hi1 hi2]
    change (∫ x in Ioo (0 : ℝ) 1, d x * h10Deriv Φ x) -
      (∫ x in Ioo (0 : ℝ) 1, mL2 x * h10Deriv Φ x) = 0
    rw [hd_orth Φ, hm_orth, sub_zero]
  have hd₀_zero : d₀ = 0 := by
    have hn : ‖d₀‖ ^ 2 = 0 := by rw [l2_norm_sq_eq_integral, hd₀_sq]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
  have hd_eq : d = mL2 := sub_eq_zero.mp hd₀_zero
  refine ⟨v₀ + TauCeti.W1p.const m, ?_, ?_⟩
  · refine Lp.ext ?_
    have hm_const : TauCeti.W1p.value (TauCeti.W1p.const m :
        TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) =ᵐ[unitIntervalMeasure]
        fun _ => m := by
      rw [TauCeti.W1p.value_const]
      exact Lp.coeFn_const (p := (2 : ℝ≥0∞)) (μ := unitIntervalMeasure) m
    have hsub_ae : (d : ℝ → ℝ) =ᵐ[unitIntervalMeasure] fun x => h10Deriv u x - v₀Val x :=
      Lp.coeFn_sub (h10Deriv u) v₀Val
    have hdm_ae : (d : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (mL2 : ℝ → ℝ) := by
      rw [hd_eq]
    filter_upwards [TauCeti.W1p.value_add_ae v₀ (TauCeti.W1p.const m), hm_const,
      constUnitL2_ae_eq m, hsub_ae, hdm_ae] with x h1 hmc hm2 hsub hdm
    have hval : TauCeti.W1p.value (v₀ + TauCeti.W1p.const m) x =
        v₀Val x + TauCeti.W1p.value
          (TauCeti.W1p.const m : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) x := h1
    change TauCeti.W1p.value (v₀ + TauCeti.W1p.const m) x = h10Deriv u x
    linarith
  · rw [TauCeti.W1p.gradient_add, TauCeti.W1p.gradient_const, add_zero]
    exact hv₀_grad

/-- Lift of `h10Deriv u` to `W^{1,2}(0, 1)` when `u ∈ H²(0, 1) ∩ H¹₀(0, 1)` (totalized to `0`
otherwise). -/
def h10DerivLift (u : H10Space) : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := by
  classical
  exact if h : IsH2Dirichlet u then Classical.choose (exists_w1p_h10Deriv h) else 0

theorem h10DerivLift_value {u : H10Space} (hu : IsH2Dirichlet u) :
    TauCeti.W1p.value (h10DerivLift u) = h10Deriv u := by
  classical
  simp only [h10DerivLift, hu, ↓reduceDIte]
  exact (Classical.choose_spec (exists_w1p_h10Deriv hu)).1

theorem h10DerivLift_gradient {u : H10Space} (hu : IsH2Dirichlet u) :
    TauCeti.W1p.gradient (h10DerivLift u) = weakSecondDeriv u := by
  classical
  simp only [h10DerivLift, hu, ↓reduceDIte]
  exact (Classical.choose_spec (exists_w1p_h10Deriv hu)).2

/-- Continuous representative of `u_x` on `[0, 1]` for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
def h10DerivRep (u : H10Space) : C(Icc (0 : ℝ) 1, ℝ) :=
  TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10DerivLift u)

/-- Left endpoint trace `u_x(0)` of `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
def h10DerivTrace0 (u : H10Space) : ℝ :=
  (TauCeti.W1p.intervalTraceL zero_lt_one (h10DerivLift u)).1

/-- Right endpoint trace `u_x(1)` of `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
def h10DerivTrace1 (u : H10Space) : ℝ :=
  (TauCeti.W1p.intervalTraceL zero_lt_one (h10DerivLift u)).2

theorem h10DerivTrace0_eq_rep (u : H10Space) :
    h10DerivTrace0 u = h10DerivRep u ⟨0, left_mem_Icc.2 zero_le_one⟩ := by
  simp only [h10DerivTrace0, h10DerivRep, TauCeti.W1p.intervalTraceL_apply]

theorem h10DerivTrace1_eq_rep (u : H10Space) :
    h10DerivTrace1 u = h10DerivRep u ⟨1, right_mem_Icc.2 zero_le_one⟩ := by
  simp only [h10DerivTrace1, h10DerivRep, TauCeti.W1p.intervalTraceL_apply]

@[simp]
theorem h10DerivTrace0_zero : h10DerivTrace0 0 = 0 := by
  have heq : TauCeti.W1p.value (h10DerivLift 0) = TauCeti.W1p.value 0 := by
    rw [h10DerivLift_value isH2Dirichlet_zero, h10Deriv_zero]
    change (0 : L2Space) =
      TauCeti.W1p.value (0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    rfl
  have hlift : h10DerivLift 0 = 0 := TauCeti.W1p.ext_value heq
  simp [h10DerivTrace0, hlift]

@[simp]
theorem h10DerivTrace1_zero : h10DerivTrace1 0 = 0 := by
  have heq : TauCeti.W1p.value (h10DerivLift 0) = TauCeti.W1p.value 0 := by
    rw [h10DerivLift_value isH2Dirichlet_zero, h10Deriv_zero]
    change (0 : L2Space) =
      TauCeti.W1p.value (0 : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    rw [← TauCeti.W1p.valueL_apply, map_zero]
    rfl
  have hlift : h10DerivLift 0 = 0 := TauCeti.W1p.ext_value heq
  simp [h10DerivTrace1, hlift]

/-- **Second-order integration by parts (`\eqref{4:15}`)**: for `u, φ ∈ H²(0, 1) ∩ H¹₀(0, 1)`,
`u_x(1) φ_x(1) - u_x(0) φ_x(0) = ∫₀¹ (u_xx φ_x + u_x φ_xx) dx`. -/
theorem h2_ibp_first {u φ : H10Space} (hu : IsH2Dirichlet u) (hφ : IsH2Dirichlet φ) :
    h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ =
      ∫ x in Ioo (0 : ℝ) 1,
        (weakSecondDeriv u x * h10Deriv φ x + h10Deriv u x * weakSecondDeriv φ x) := by
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one
    (h10DerivLift u) (h10DerivLift φ)
  have htr : (TauCeti.W1p.intervalTraceL zero_lt_one (h10DerivLift u)).2 *
      (TauCeti.W1p.intervalTraceL zero_lt_one (h10DerivLift φ)).2 -
      (TauCeti.W1p.intervalTraceL zero_lt_one (h10DerivLift u)).1 *
      (TauCeti.W1p.intervalTraceL zero_lt_one (h10DerivLift φ)).1 =
      h10DerivTrace1 u * h10DerivTrace1 φ - h10DerivTrace0 u * h10DerivTrace0 φ := rfl
  have hae1 : (fun x => h10Deriv u x * weakSecondDeriv φ x) =ᵐ[unitIntervalMeasure]
      fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10DerivLift u)
        (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (h10DerivLift φ) x := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (h10DerivLift u)]
      with x hx
    change TauCeti.W1p.value (h10DerivLift u) x = _ at hx
    rw [h10DerivLift_value hu, h10DerivLift_gradient hφ] at *
    exact congrArg (· * weakSecondDeriv φ x) hx
  have hae2 : (fun x => weakSecondDeriv u x * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
      fun x => TauCeti.W1p.gradient (h10DerivLift u) x *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10DerivLift φ)
          (projIcc 0 1 zero_le_one x) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (h10DerivLift φ)]
      with x hx
    change TauCeti.W1p.value (h10DerivLift φ) x = _ at hx
    rw [h10DerivLift_value hφ, h10DerivLift_gradient hu] at *
    exact congrArg (weakSecondDeriv u x * ·) hx
  have i1 : ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * weakSecondDeriv φ x =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10DerivLift u)
        (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient (h10DerivLift φ) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hae1
  have i2 : ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Deriv φ x =
      ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient (h10DerivLift u) x *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (h10DerivLift φ)
          (projIcc 0 1 zero_le_one x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hae2
  have hi_l : Integrable (fun x => weakSecondDeriv u x * h10Deriv φ x) unitIntervalMeasure :=
    (Lp.memLp (weakSecondDeriv u)).integrable_mul (Lp.memLp (h10Deriv φ))
  have hi_r : Integrable (fun x => h10Deriv u x * weakSecondDeriv φ x) unitIntervalMeasure :=
    (Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (weakSecondDeriv φ))
  change _ = ∫ x, (weakSecondDeriv u x * h10Deriv φ x + h10Deriv u x * weakSecondDeriv φ x)
    ∂unitIntervalMeasure
  rw [integral_add hi_l hi_r]
  change _ = (∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Deriv φ x) +
    (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * weakSecondDeriv φ x)
  rw [i1, i2, hibp, htr]
  ring

/-! ### Section 2: Multiplier `q(x) = 2 - 4x` and integration by parts (`\eqref{4:19}`) -/

/-- The boundary multiplier `q(x) = 2 - 4x` defined in `\eqref{4:19}`. -/
@[expose] def multiplierQ (x : ℝ) : ℝ := 2 - 4 * x

theorem multiplierQ_def (x : ℝ) : multiplierQ x = 2 - 4 * x := rfl

theorem abs_multiplierQ_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    |multiplierQ x| ≤ 2 := by
  rw [multiplierQ, abs_le]
  constructor <;> linarith

private lemma ac_multiplierQ : AbsolutelyContinuousOnInterval multiplierQ 0 1 := by
  have heq : multiplierQ = fun x => 2 + ∫ _ in (0 : ℝ)..x, (-4 : ℝ) := by
    ext x
    simp [multiplierQ]
    ring
  have hprim : AbsolutelyContinuousOnInterval (fun x => ∫ _ in (0 : ℝ)..x, (-4 : ℝ)) 0 1 :=
    (continuous_const.intervalIntegrable (μ := volume) 0 1)
      |>.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  rw [heq]
  exact AbsolutelyContinuousOnInterval.comp_of_contDiffAt hprim
    fun _ _ => contDiffAt_const.add contDiffAt_id

private lemma ac_comp_contDiff_w1p (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    let rep : ℝ → ℝ := fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one w
      (projIcc 0 1 zero_le_one x)
    AbsolutelyContinuousOnInterval (fun x => ψ (rep x)) 0 1 ∧
      ∀ᵐ x, x ∈ uIoc 0 1 →
        HasDerivAt (fun t => ψ (rep t)) (deriv ψ (rep x) * TauCeti.W1p.gradient w x) x := by
  intro rep
  refine ⟨AbsolutelyContinuousOnInterval.comp_of_contDiffAt
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one w)
    fun _ _ => hψ.contDiffAt, ?_⟩
  filter_upwards [TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one w] with x hx hmem
  exact ((hψ.differentiable one_ne_zero (rep x)).hasDerivAt).comp x (hx hmem)

private lemma multiplierQ_w1p_comp_ibp
    (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) :
    let rep : ℝ → ℝ := fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one w
      (projIcc 0 1 zero_le_one x)
    ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * (deriv ψ (rep x) * TauCeti.W1p.gradient w x) =
      (-2) * ψ (TauCeti.W1p.intervalTraceL zero_lt_one w).2 -
        2 * ψ (TauCeti.W1p.intervalTraceL zero_lt_one w).1 +
        4 * ∫ x in Ioo (0 : ℝ) 1, ψ (rep x) := by
  intro rep
  obtain ⟨hcomp_ac, hcomp_der⟩ := ac_comp_contDiff_w1p w hψ
  have hq_der : ∀ᵐ x, x ∈ uIoc (0 : ℝ) 1 → HasDerivAt multiplierQ (-4 : ℝ) x :=
    ae_of_all _ fun x _ => by
      have hc := (hasDerivAt_const x (2 : ℝ)).sub ((hasDerivAt_id x).const_mul 4)
      have hc' : HasDerivAt multiplierQ (0 - 4 * 1) x := hc
      convert hc' using 1
      norm_num
  have hibp := ac_multiplierQ.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hcomp_ac hq_der
    hcomp_der
  have hibp' : ∫ x in (0 : ℝ)..1, multiplierQ x * (deriv ψ (rep x) * TauCeti.W1p.gradient w x) =
      multiplierQ 1 * ψ (rep 1) - multiplierQ 0 * ψ (rep 0) -
        ∫ x in (0 : ℝ)..1, (-4 : ℝ) * ψ (rep x) := hibp
  have hL : ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * (deriv ψ (rep x) * TauCeti.W1p.gradient w x) =
      ∫ x in (0 : ℝ)..1, multiplierQ x * (deriv ψ (rep x) * TauCeti.W1p.gradient w x) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hR : ∫ x in (0 : ℝ)..1, (-4 : ℝ) * ψ (rep x) =
      -4 * ∫ x in Ioo (0 : ℝ) 1, ψ (rep x) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have hrep0 : rep 0 = (TauCeti.W1p.intervalTraceL zero_lt_one w).1 := by
    rw [TauCeti.W1p.intervalTraceL_apply]
    simp [rep]
  have hrep1 : rep 1 = (TauCeti.W1p.intervalTraceL zero_lt_one w).2 := by
    rw [TauCeti.W1p.intervalTraceL_apply]
    simp [rep]
  rw [hL, hibp', hR, hrep0, hrep1]
  simp only [multiplierQ]
  ring

/-- Multiplier `q(x) = 2 - 4x` integration by parts for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`:
`∫₀¹ q(x) u_xx(x) u_x(x) dx = -(u_x(1)² + u_x(0)²) + 2 ∫₀¹ u_x(x)² dx`. -/
theorem h2_multiplierQ_ibp {u : H10Space} (hu : IsH2Dirichlet u) :
    ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * weakSecondDeriv u x * h10Deriv u x =
      -((h10DerivTrace1 u) ^ 2 + (h10DerivTrace0 u) ^ 2) +
        2 * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 := by
  let w := h10DerivLift u
  let rep : ℝ → ℝ := fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one w
    (projIcc 0 1 zero_le_one x)
  have hibp := multiplierQ_w1p_comp_ibp w (ψ := fun y => y ^ 2) (by fun_prop)
  have hae_rep : (h10Deriv u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] rep := by
    have h := TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w
    rw [show TauCeti.W1p.value w = h10Deriv u from h10DerivLift_value hu] at h
    exact h
  have hwg_eq : TauCeti.W1p.gradient w = weakSecondDeriv u := h10DerivLift_gradient hu
  have haeL : (fun x => multiplierQ x * weakSecondDeriv u x * h10Deriv u x) =ᵐ[unitIntervalMeasure]
      fun x => (1 / 2 : ℝ) *
        (multiplierQ x * (deriv (fun y : ℝ => y ^ 2) (rep x) * TauCeti.W1p.gradient w x)) := by
    rw [hwg_eq]
    filter_upwards [hae_rep] with x hx
    have hd : deriv (fun y : ℝ => y ^ 2) (rep x) = 2 * rep x := by
      simp
    rw [hd, hx]
    change multiplierQ x * weakSecondDeriv u x * rep x =
      1 / 2 * (multiplierQ x * (2 * rep x * weakSecondDeriv u x))
    ring
  have haeR : (fun x => (h10Deriv u x) ^ 2) =ᵐ[unitIntervalMeasure] fun x => (rep x) ^ 2 := by
    filter_upwards [hae_rep] with x hx
    exact congrArg (· ^ 2) hx
  have hL : ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * weakSecondDeriv u x * h10Deriv u x =
      (1 / 2 : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
        multiplierQ x * (deriv (fun y : ℝ => y ^ 2) (rep x) * TauCeti.W1p.gradient w x) := by
    change ∫ x, _ ∂unitIntervalMeasure = (1 / 2 : ℝ) * ∫ x, _ ∂unitIntervalMeasure
    rw [← integral_const_mul]
    exact integral_congr_ae haeL
  have hR : ∫ x in Ioo (0 : ℝ) 1, (rep x) ^ 2 = ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 :=
    (integral_congr_ae haeR).symm
  rw [hL, hibp, hR]
  change (1 / 2 : ℝ) * ((-2) * (h10DerivTrace1 u) ^ 2 - 2 * (h10DerivTrace0 u) ^ 2 +
    4 * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2) = _
  ring

/-- Multiplier `q(x) = 2 - 4x` integration by parts for `v ∈ H¹₀(0, 1)`:
`∫₀¹ q(x) v_x(x) v(x) dx = 2 ∫₀¹ v(x)² dx`. -/
theorem h10_multiplierQ_ibp (v : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * h10Deriv v x * h10Val v x =
      2 * ∫ x in Ioo (0 : ℝ) 1, (h10Val v x) ^ 2 := by
  let w := h10ToW1p v
  let rep : ℝ → ℝ := fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one w
    (projIcc 0 1 zero_le_one x)
  have hibp := multiplierQ_w1p_comp_ibp w (ψ := fun y => y ^ 2) (by fun_prop)
  have hv0 : TauCeti.W1p.intervalTraceL zero_lt_one w = (0, 0) :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one w).mp
      (h10ToW1p_mem v)
  have haeL : (fun x => multiplierQ x * h10Deriv v x * h10Val v x) =ᵐ[unitIntervalMeasure]
      fun x => (1 / 2 : ℝ) *
        (multiplierQ x * (deriv (fun y : ℝ => y ^ 2) (rep x) * TauCeti.W1p.gradient w x)) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w] with x hx
    have hx' : h10Val v x = rep x := hx
    have hwg : TauCeti.W1p.gradient w x = h10Deriv v x := rfl
    have hd : deriv (fun y : ℝ => y ^ 2) (rep x) = 2 * rep x := by
      simp
    rw [hd, hwg, ← hx']
    ring
  have haeR : (fun x => (h10Val v x) ^ 2) =ᵐ[unitIntervalMeasure] fun x => (rep x) ^ 2 := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w] with x hx
    have hx' : h10Val v x = rep x := hx
    exact congrArg (· ^ 2) hx'
  have hL : ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * h10Deriv v x * h10Val v x =
      (1 / 2 : ℝ) * ∫ x in Ioo (0 : ℝ) 1,
        multiplierQ x * (deriv (fun y : ℝ => y ^ 2) (rep x) * TauCeti.W1p.gradient w x) := by
    change ∫ x, _ ∂unitIntervalMeasure = (1 / 2 : ℝ) * ∫ x, _ ∂unitIntervalMeasure
    rw [← integral_const_mul]
    exact integral_congr_ae haeL
  have hR : ∫ x in Ioo (0 : ℝ) 1, (rep x) ^ 2 = ∫ x in Ioo (0 : ℝ) 1, (h10Val v x) ^ 2 :=
    (integral_congr_ae haeR).symm
  rw [hL, hibp, hv0, hR]
  norm_num
  ring

/-- Nonlinear multiplier identity used in `\eqref{4:22}` -> `\eqref{4:27}`:
`∫₀¹ q(x) f(φ(x)) φ_x(x) dx = 4 ∫₀¹ \hat{f}(φ(x)) dx` for `φ ∈ H¹₀(0, 1)`. -/
theorem h10_multiplierQ_nonlinearity_ibp {f : ℝ → ℝ} {k₀ θ : ℝ}
    (hf : NonlinearityGrowth f k₀ θ) (φ : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * f (h10Val φ x) * h10Deriv φ x =
      4 * ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) := by
  have hcont : Continuous f := nonlinearityGrowth_continuous hf
  have hpot_diff : ∀ y : ℝ, HasDerivAt (nonlinearityPotential f) (f y) y := by
    intro y
    have hfun : nonlinearityPotential f = fun z => ∫ s in (0 : ℝ)..z, f s :=
      funext (nonlinearityPotential_eq f)
    rw [hfun]
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 y)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 y)) hcont.continuousAt
  have hpot_cd : ContDiff ℝ 1 (nonlinearityPotential f) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun y => (hpot_diff y).differentiableAt, ?_⟩
    have hderiv_eq : deriv (nonlinearityPotential f) = f := funext fun y => (hpot_diff y).deriv
    rwa [hderiv_eq]
  let w := h10ToW1p φ
  let rep : ℝ → ℝ := fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one w
    (projIcc 0 1 zero_le_one x)
  have hibp := multiplierQ_w1p_comp_ibp w hpot_cd
  have hφ0 : TauCeti.W1p.intervalTraceL zero_lt_one w = (0, 0) :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one w).mp
      (h10ToW1p_mem φ)
  have hpot0 : nonlinearityPotential f 0 = 0 := by
    rw [nonlinearityPotential_eq, intervalIntegral.integral_same]
  have haeL : (fun x => multiplierQ x * f (h10Val φ x) * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
      fun x => multiplierQ x *
        (deriv (nonlinearityPotential f) (rep x) * TauCeti.W1p.gradient w x) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w] with x hx
    have hx' : h10Val φ x = rep x := hx
    have hwg : TauCeti.W1p.gradient w x = h10Deriv φ x := rfl
    rw [(hpot_diff (rep x)).deriv, hwg, hx']
    ring
  have haeR : (fun x => nonlinearityPotential f (h10Val φ x)) =ᵐ[unitIntervalMeasure]
      fun x => nonlinearityPotential f (rep x) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one w] with x hx
    have hx' : h10Val φ x = rep x := hx
    exact congrArg (nonlinearityPotential f) hx'
  have hL : ∫ x in Ioo (0 : ℝ) 1, multiplierQ x * f (h10Val φ x) * h10Deriv φ x =
      ∫ x in Ioo (0 : ℝ) 1,
        multiplierQ x * (deriv (nonlinearityPotential f) (rep x) * TauCeti.W1p.gradient w x) :=
    integral_congr_ae haeL
  have hR : ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (rep x) =
      ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) :=
    (integral_congr_ae haeR).symm
  rw [hL, hibp, hφ0, hpot0, hR]
  ring

/-! ### Section 3: Auxiliary elliptic multiplier `w` (`\eqref{4:6}` repaired) -/

private lemma exists_ellipticMultiplierW_h10 (b μ : ℝ) (g : L2Space) :
    ∃ w : H10Space,
      h10Deriv w = (b / μ) • (constUnitL2 (∫ x in Ioo (0 : ℝ) 1, g x) - g) := by
  set m : ℝ := ∫ x in Ioo (0 : ℝ) 1, g x
  let mL2 : L2Space := constUnitL2 m
  let h : L2Space := (b / μ) • (mL2 - g)
  have hh_int : ∫ x in (0 : ℝ)..(1 : ℝ), h x = 0 := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hi_m : Integrable (mL2 : ℝ → ℝ) unitIntervalMeasure :=
      (Lp.memLp mL2).integrable (by norm_num)
    have hi_g : Integrable (g : ℝ → ℝ) unitIntervalMeasure := (Lp.memLp g).integrable (by norm_num)
    have hae : (fun x => h x) =ᵐ[unitIntervalMeasure] fun x => (b / μ) * (mL2 x - g x) := by
      filter_upwards [Lp.coeFn_smul (b / μ) (mL2 - g), Lp.coeFn_sub mL2 g] with x h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply]
    have hm_int : ∫ x in Ioo (0 : ℝ) 1, mL2 x = m := by
      change ∫ x, mL2 x ∂unitIntervalMeasure = m
      rw [integral_congr_ae (constUnitL2_ae_eq m), integral_const, Measure.real,
        unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    change ∫ x, h x ∂unitIntervalMeasure = 0
    rw [integral_congr_ae hae, integral_const_mul, integral_sub hi_m hi_g]
    change (b / μ) * ((∫ x in Ioo (0 : ℝ) 1, mL2 x) - m) = 0
    rw [hm_int, sub_self, mul_zero]
  obtain ⟨wW, _, hwW_grad, hwW_tr⟩ := exists_w1p_primitiveBT h 0
  rw [zero_add, hh_int] at hwW_tr
  have hw_mem : wW ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one wW).mpr
      hwW_tr
  exact ⟨⟨wW, hw_mem⟩, hwW_grad⟩

private def ellipticMultiplierWRaw (b μ : ℝ) (g : L2Space) : H10Space := by
  classical
  exact Classical.choose (exists_ellipticMultiplierW_h10 b μ g)

private lemma h10Deriv_ellipticMultiplierWRaw (b μ : ℝ) (g : L2Space) :
    h10Deriv (ellipticMultiplierWRaw b μ g) =
      (b / μ) • (constUnitL2 (∫ x in Ioo (0 : ℝ) 1, g x) - g) := by
  classical
  exact Classical.choose_spec (exists_ellipticMultiplierW_h10 b μ g)

private lemma norm_sub_mean_sq_le (g : L2Space) :
    ‖constUnitL2 (∫ x in Ioo (0 : ℝ) 1, g x) - g‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  set m : ℝ := ∫ x in Ioo (0 : ℝ) 1, g x
  let mL2 : L2Space := constUnitL2 m
  have hm_sq : ‖mL2‖ ^ 2 = m ^ 2 := by
    rw [l2_norm_sq_eq_integral]
    change ∫ x, (mL2 x) ^ 2 ∂unitIntervalMeasure = m ^ 2
    have hae : (fun x => (mL2 x) ^ 2) =ᵐ[unitIntervalMeasure] fun _ => m ^ 2 := by
      filter_upwards [constUnitL2_ae_eq m] with x hx
      rw [hx]
    rw [integral_congr_ae hae, integral_const, Measure.real, unitIntervalMeasure_def,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
      ENNReal.toReal_one, one_smul]
  have hm_g : ⟪mL2, g⟫_ℝ = m ^ 2 := by
    rw [l2_inner_eq_integralBT]
    change ∫ x, mL2 x * g x ∂unitIntervalMeasure = m ^ 2
    have hae : (fun x => mL2 x * g x) =ᵐ[unitIntervalMeasure] fun x => m * g x := by
      filter_upwards [constUnitL2_ae_eq m] with x hx
      rw [hx]
    rw [integral_congr_ae hae, integral_const_mul]
    change m * m = m ^ 2
    ring
  rw [norm_sub_sq_real, hm_sq, hm_g]
  nlinarith [sq_nonneg m]

private lemma h10Deriv_ellipticMultiplierWRaw_add (b μ : ℝ) (g₁ g₂ : L2Space) :
    h10Deriv (ellipticMultiplierWRaw b μ (g₁ + g₂)) =
      h10Deriv (ellipticMultiplierWRaw b μ g₁ + ellipticMultiplierWRaw b μ g₂) := by
  rw [h10Deriv_add, h10Deriv_ellipticMultiplierWRaw, h10Deriv_ellipticMultiplierWRaw,
    h10Deriv_ellipticMultiplierWRaw]
  have hi1 : Integrable (g₁ : ℝ → ℝ) unitIntervalMeasure := (Lp.memLp g₁).integrable (by norm_num)
  have hi2 : Integrable (g₂ : ℝ → ℝ) unitIntervalMeasure := (Lp.memLp g₂).integrable (by norm_num)
  have hm_add : (∫ s in Ioo (0 : ℝ) 1, (g₁ + g₂) s) =
      (∫ s in Ioo (0 : ℝ) 1, g₁ s) + (∫ s in Ioo (0 : ℝ) 1, g₂ s) := by
    change ∫ s, (g₁ + g₂) s ∂unitIntervalMeasure =
      (∫ s, g₁ s ∂unitIntervalMeasure) + (∫ s, g₂ s ∂unitIntervalMeasure)
    have hae : (fun s => (g₁ + g₂) s) =ᵐ[unitIntervalMeasure] fun s => g₁ s + g₂ s := by
      filter_upwards [Lp.coeFn_add g₁ g₂] with s hs
      exact hs
    rw [integral_congr_ae hae, integral_add hi1 hi2]
  set m₁ := ∫ s in Ioo (0 : ℝ) 1, g₁ s
  set m₂ := ∫ s in Ioo (0 : ℝ) 1, g₂ s
  set m₁₂ := ∫ s in Ioo (0 : ℝ) 1, (g₁ + g₂) s
  ext
  filter_upwards [Lp.coeFn_smul (b / μ) (constUnitL2 m₁₂ - (g₁ + g₂)),
    Lp.coeFn_sub (constUnitL2 m₁₂) (g₁ + g₂),
    constUnitL2_ae_eq m₁₂, Lp.coeFn_add g₁ g₂,
    Lp.coeFn_add ((b / μ) • (constUnitL2 m₁ - g₁)) ((b / μ) • (constUnitL2 m₂ - g₂)),
    Lp.coeFn_smul (b / μ) (constUnitL2 m₁ - g₁),
    Lp.coeFn_sub (constUnitL2 m₁) g₁,
    constUnitL2_ae_eq m₁,
    Lp.coeFn_smul (b / μ) (constUnitL2 m₂ - g₂),
    Lp.coeFn_sub (constUnitL2 m₂) g₂,
    constUnitL2_ae_eq m₂] with
    y a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11
  rw [a1, Pi.smul_apply, a2, Pi.sub_apply, a3, a4, Pi.add_apply,
    a5, Pi.add_apply, a6, Pi.smul_apply, a7, Pi.sub_apply, a8,
    a9, Pi.smul_apply, a10, Pi.sub_apply, a11, smul_eq_mul, smul_eq_mul, smul_eq_mul, hm_add]
  ring

private lemma h10Deriv_ellipticMultiplierWRaw_smul (b μ c : ℝ) (g : L2Space) :
    h10Deriv (ellipticMultiplierWRaw b μ (c • g)) =
      h10Deriv (c • ellipticMultiplierWRaw b μ g) := by
  rw [h10Deriv_smul, h10Deriv_ellipticMultiplierWRaw, h10Deriv_ellipticMultiplierWRaw]
  have hm_smul : (∫ s in Ioo (0 : ℝ) 1, (c • g) s) = c * ∫ s in Ioo (0 : ℝ) 1, g s := by
    change ∫ s, (c • g) s ∂unitIntervalMeasure = c * ∫ s, g s ∂unitIntervalMeasure
    have hae : (fun s => (c • g) s) =ᵐ[unitIntervalMeasure] fun s => c * g s := by
      filter_upwards [Lp.coeFn_smul c g] with s hs
      rw [hs, Pi.smul_apply, smul_eq_mul]
    rw [integral_congr_ae hae, integral_const_mul]
  set m := ∫ s in Ioo (0 : ℝ) 1, g s
  set mc := ∫ s in Ioo (0 : ℝ) 1, (c • g) s
  ext
  filter_upwards [Lp.coeFn_smul (b / μ) (constUnitL2 mc - c • g),
    Lp.coeFn_sub (constUnitL2 mc) (c • g),
    constUnitL2_ae_eq mc, Lp.coeFn_smul c g,
    Lp.coeFn_smul c ((b / μ) • (constUnitL2 m - g)),
    Lp.coeFn_smul (b / μ) (constUnitL2 m - g),
    Lp.coeFn_sub (constUnitL2 m) g,
    constUnitL2_ae_eq m] with y a1 a2 a3 a4 a5 a6 a7 a8
  rw [a1, Pi.smul_apply, a2, Pi.sub_apply, a3, a4, Pi.smul_apply,
    a5, Pi.smul_apply, a6, Pi.smul_apply, a7, Pi.sub_apply, a8,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hm_smul]
  ring

/-- Bounded linear operator solving the repaired auxiliary elliptic problem `\eqref{4:6}`:
`-w_{xx} = (b/μ) φ_x`, `w(0) = w(1) = 0`, explicitly `w(x) = (b/μ)(x ∫₀¹ g(s) ds - ∫₀ˣ g(s) ds)`. -/
def ellipticMultiplierW (b μ : ℝ) : L2Space →L[ℝ] H10Space :=
  LinearMap.mkContinuous
    { toFun := ellipticMultiplierWRaw b μ
      map_add' := fun g₁ g₂ => by
        have hd := h10Deriv_ellipticMultiplierWRaw_add b μ g₁ g₂
        apply h10_ext _ hd
        have hsub0 : h10Deriv (ellipticMultiplierWRaw b μ (g₁ + g₂) -
            (ellipticMultiplierWRaw b μ g₁ + ellipticMultiplierWRaw b μ g₂)) = 0 := by
          rw [h10Deriv_sub, hd, sub_self]
        have hpoin := poincare_h10 (ellipticMultiplierWRaw b μ (g₁ + g₂) -
          (ellipticMultiplierWRaw b μ g₁ + ellipticMultiplierWRaw b μ g₂))
        rw [hsub0, norm_zero] at hpoin
        have hv0 : h10Val (ellipticMultiplierWRaw b μ (g₁ + g₂) -
            (ellipticMultiplierWRaw b μ g₁ + ellipticMultiplierWRaw b μ g₂)) = 0 :=
          norm_eq_zero.mp (le_antisymm hpoin (norm_nonneg _))
        rwa [h10Val_sub, sub_eq_zero] at hv0
      map_smul' := fun c g => by
        have hd := h10Deriv_ellipticMultiplierWRaw_smul b μ c g
        apply h10_ext _ hd
        have hsub0 : h10Deriv (ellipticMultiplierWRaw b μ (c • g) -
            c • ellipticMultiplierWRaw b μ g) = 0 := by
          rw [h10Deriv_sub, hd, sub_self]
        have hpoin := poincare_h10 (ellipticMultiplierWRaw b μ (c • g) -
          c • ellipticMultiplierWRaw b μ g)
        rw [hsub0, norm_zero] at hpoin
        have hv0 : h10Val (ellipticMultiplierWRaw b μ (c • g) -
            c • ellipticMultiplierWRaw b μ g) = 0 :=
          norm_eq_zero.mp (le_antisymm hpoin (norm_nonneg _))
        rwa [h10Val_sub, sub_eq_zero] at hv0 }
    (Real.sqrt 2 * |b / μ|) fun g => by
      have hsq : ‖ellipticMultiplierWRaw b μ g‖ ^ 2 ≤ (Real.sqrt 2 * |b / μ| * ‖g‖) ^ 2 := by
        rw [h10_norm_sq_eq]
        have hpoin := pow_le_pow_left₀ (norm_nonneg _)
          (poincare_h10 (ellipticMultiplierWRaw b μ g)) 2
        have hder : ‖h10Deriv (ellipticMultiplierWRaw b μ g)‖ ^ 2 ≤ (b / μ) ^ 2 * ‖g‖ ^ 2 := by
          rw [h10Deriv_ellipticMultiplierWRaw, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          exact mul_le_mul_of_nonneg_left (norm_sub_mean_sq_le g) (sq_nonneg _)
        rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, sq_abs]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

@[simp]
theorem h10Deriv_ellipticMultiplierW (b μ : ℝ) (g : L2Space) :
    h10Deriv (ellipticMultiplierW b μ g) =
      (b / μ) • (constUnitL2 (∫ x in Ioo (0 : ℝ) 1, g x) - g) :=
  h10Deriv_ellipticMultiplierWRaw b μ g

/-- For `φ ∈ H¹₀(0, 1)`, `w = ellipticMultiplierW b μ (h10Val φ)` belongs to `H²(0, 1) ∩ H¹₀(0, 1)`
with `-w_{xx} = (b/μ) φ_x`. -/
theorem ellipticMultiplierW_isH2 (b μ : ℝ) (φ : H10Space) :
    IsH2Dirichlet (ellipticMultiplierW b μ (h10Val φ)) ∧
      weakSecondDeriv (ellipticMultiplierW b μ (h10Val φ)) = (-(b / μ)) • h10Deriv φ := by
  let w := ellipticMultiplierW b μ (h10Val φ)
  set m : ℝ := ∫ x in Ioo (0 : ℝ) 1, h10Val φ x
  let mL2 : L2Space := constUnitL2 m
  have hspec : ∀ ψ : H10Space,
      ∫ x in Ioo (0 : ℝ) 1, ((-(b / μ)) • h10Deriv φ) x * h10Val ψ x =
        - ∫ x in Ioo (0 : ℝ) 1, h10Deriv w x * h10Deriv ψ x := by
    intro ψ
    have haeL : (fun x => ((-(b / μ)) • h10Deriv φ) x * h10Val ψ x) =ᵐ[unitIntervalMeasure]
        fun x => (-(b / μ)) * (h10Deriv φ x * h10Val ψ x) := by
      filter_upwards [Lp.coeFn_smul (-(b / μ)) (h10Deriv φ)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
    have hm_orth : ∫ x in Ioo (0 : ℝ) 1, mL2 x * h10Deriv ψ x = 0 := by
      have hae_m : (fun x => mL2 x * h10Deriv ψ x) =ᵐ[unitIntervalMeasure]
          fun x => m * h10Deriv ψ x := by
        filter_upwards [constUnitL2_ae_eq m] with x hx
        rw [hx]
      change ∫ x, mL2 x * h10Deriv ψ x ∂unitIntervalMeasure = 0
      rw [integral_congr_ae hae_m, integral_const_mul]
      have hψ0 : ∫ x in Ioo (0 : ℝ) 1, h10Deriv ψ x = 0 := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
        exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule zero_le_one
          (h10ToW1p_mem ψ)
      change m * ∫ x in Ioo (0 : ℝ) 1, h10Deriv ψ x = 0
      rw [hψ0, mul_zero]
    have haeR : (fun x => h10Deriv w x * h10Deriv ψ x) =ᵐ[unitIntervalMeasure]
        fun x => (b / μ) * (mL2 x * h10Deriv ψ x - h10Val φ x * h10Deriv ψ x) := by
      have hd := h10Deriv_ellipticMultiplierW b μ (h10Val φ)
      filter_upwards [Lp.coeFn_smul (b / μ) (mL2 - h10Val φ), Lp.coeFn_sub mL2 (h10Val φ)]
        with x h1 h2
      dsimp only [w]
      rw [hd, h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply]
      ring
    have hi1 : Integrable (fun x => mL2 x * h10Deriv ψ x) unitIntervalMeasure :=
      (Lp.memLp mL2).integrable_mul (Lp.memLp (h10Deriv ψ))
    have hi2 : Integrable (fun x => h10Val φ x * h10Deriv ψ x) unitIntervalMeasure :=
      (Lp.memLp (h10Val φ)).integrable_mul (Lp.memLp (h10Deriv ψ))
    change (∫ x, ((-(b / μ)) • h10Deriv φ) x * h10Val ψ x ∂unitIntervalMeasure) =
      - ∫ x, h10Deriv w x * h10Deriv ψ x ∂unitIntervalMeasure
    rw [integral_congr_ae haeL, integral_const_mul, integral_congr_ae haeR, integral_const_mul,
      integral_sub hi1 hi2]
    change -(b / μ) * (∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Val ψ x) =
      -((b / μ) * ((∫ x in Ioo (0 : ℝ) 1, mL2 x * h10Deriv ψ x) -
        (∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Deriv ψ x)))
    rw [hm_orth, h10_ibp_first φ ψ]
    ring
  exact ⟨(isH2Dirichlet_iff w).mpr ⟨(-(b / μ)) • h10Deriv φ, hspec⟩,
    weakSecondDeriv_eq_of_spec hspec⟩

/-- **`L²`-gradient bound `\eqref{4:9}` for `ellipticMultiplierW`**:
`μ ∫₀¹ w_x² dx ≤ (b² / μ) ∫₀¹ φ² dx ≤ ξ ∫₀¹ φ_x² dx` whenever `0 < μ` and `b² ≤ μ ξ`. -/
theorem mu_integral_h10Deriv_ellipticMultiplierW_le {μ ξ b : ℝ} (hμ : 0 < μ)
    (hb_bound : b ^ 2 ≤ μ * ξ) (φ : H10Space) :
    μ * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv (ellipticMultiplierW b μ (h10Val φ)) x) ^ 2 ≤
      ξ * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
  have h1 : ‖h10Deriv (ellipticMultiplierW b μ (h10Val φ))‖ ^ 2 ≤
      (b / μ) ^ 2 * ‖h10Val φ‖ ^ 2 := by
    rw [h10Deriv_ellipticMultiplierW, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_mean_sq_le (h10Val φ)) (sq_nonneg _)
  rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral] at h1
  have h2 : μ * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv (ellipticMultiplierW b μ (h10Val φ)) x) ^ 2 ≤
      (b ^ 2 / μ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 hμ.le
    calc μ * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv (ellipticMultiplierW b μ (h10Val φ)) x) ^ 2
        ≤ μ * ((b / μ) ^ 2 * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) := hmul
      _ = (b ^ 2 / μ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by field_simp [hμ.ne']
  have h3 : (b ^ 2 / μ) * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 ≤
      ξ * ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 :=
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hμ).mpr (by linarith))
      (integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg _)
  have hξ : 0 ≤ ξ := nonneg_of_mul_nonneg_right ((sq_nonneg b).trans hb_bound) hμ
  exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left (poincare_h10_sq φ) hξ))

/-- **`L²`-norm bound `\eqref{4:10}` for `ellipticMultiplierW`**:
`∫₀¹ (ellipticMultiplierW b μ g)² dx ≤ (b² / μ²) ∫₀¹ g² dx`. -/
theorem integral_h10Val_ellipticMultiplierW_le (b μ : ℝ) (g : L2Space) :
    ∫ x in Ioo (0 : ℝ) 1, (h10Val (ellipticMultiplierW b μ g) x) ^ 2 ≤
      (b ^ 2 / μ ^ 2) * ∫ x in Ioo (0 : ℝ) 1, (g x) ^ 2 := by
  have hp := poincare_h10_sq (ellipticMultiplierW b μ g)
  have hder : ‖h10Deriv (ellipticMultiplierW b μ g)‖ ^ 2 ≤ (b / μ) ^ 2 * ‖g‖ ^ 2 := by
    rw [h10Deriv_ellipticMultiplierW, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_left (norm_sub_mean_sq_le g) (sq_nonneg _)
  rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral] at hder
  have hdiv : (b / μ) ^ 2 = b ^ 2 / μ ^ 2 := div_pow b μ 2
  rw [hdiv] at hder
  exact hp.trans hder

/-- Key identity canceling the `b u_x φ` cross term in `I_2'` (`\eqref{4:8}`): for
`u ∈ H²(0, 1) ∩ H¹₀(0, 1)` and `φ ∈ H¹₀(0, 1)`, writing `w = ellipticMultiplierW b μ (h10Val φ)`,
`μ ⟪u_xx, w⟫_{L²} + b ⟪φ_x, w⟫_{L²} = b ⟪u_x, φ⟫_{L²} + μ ∫₀¹ w_x² dx`. -/
theorem inner_ellipticMultiplierW_balance {μ : ℝ} (hμ : μ ≠ 0) (b : ℝ)
    {u : H10Space} (hu : IsH2Dirichlet u) (φ : H10Space) :
    let w := ellipticMultiplierW b μ (h10Val φ)
    μ * ⟪weakSecondDeriv u, h10Val w⟫_ℝ + b * ⟪h10Deriv φ, h10Val w⟫_ℝ =
      b * ⟪h10Deriv u, h10Val φ⟫_ℝ + μ * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv w x) ^ 2 := by
  intro w
  set m : ℝ := ∫ x in Ioo (0 : ℝ) 1, h10Val φ x
  let mL2 : L2Space := constUnitL2 m
  have hm_orth : ∀ v : H10Space, ⟪h10Deriv v, mL2⟫_ℝ = 0 := by
    intro v
    rw [l2_inner_eq_integralBT]
    have hae : (fun x => h10Deriv v x * mL2 x) =ᵐ[unitIntervalMeasure]
        fun x => m * h10Deriv v x := by
      filter_upwards [constUnitL2_ae_eq m] with x hx
      rw [hx, mul_comm]
    change ∫ x, h10Deriv v x * mL2 x ∂unitIntervalMeasure = 0
    rw [integral_congr_ae hae, integral_const_mul]
    have hv0 : ∫ x in Ioo (0 : ℝ) 1, h10Deriv v x = 0 := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule zero_le_one
        (h10ToW1p_mem v)
    change m * ∫ x in Ioo (0 : ℝ) 1, h10Deriv v x = 0
    rw [hv0, mul_zero]
  have h1 : ⟪weakSecondDeriv u, h10Val w⟫_ℝ = -⟪h10Deriv u, h10Deriv w⟫_ℝ := by
    rw [l2_inner_eq_integralBT, weakSecondDeriv_spec hu w, l2_inner_eq_integralBT]
  have h2 : ⟪h10Deriv u, h10Deriv w⟫_ℝ = -(b / μ) * ⟪h10Deriv u, h10Val φ⟫_ℝ := by
    have hd : h10Deriv w = (b / μ) • (mL2 - h10Val φ) := h10Deriv_ellipticMultiplierW b μ (h10Val φ)
    rw [hd, inner_smul_right, inner_sub_right, hm_orth u, zero_sub]
    ring
  have h3 : ⟪h10Deriv φ, h10Val w⟫_ℝ = -⟪h10Val φ, h10Deriv w⟫_ℝ := by
    rw [l2_inner_eq_integralBT, l2_inner_eq_integralBT]
    have hsub := h10_ibp_first w φ
    have hcomm1 : (∫ x in Ioo (0 : ℝ) 1, h10Val w x * h10Deriv φ x) =
        ∫ x in Ioo (0 : ℝ) 1, h10Deriv φ x * h10Val w x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    have hcomm2 : (∫ x in Ioo (0 : ℝ) 1, h10Deriv w x * h10Val φ x) =
        ∫ x in Ioo (0 : ℝ) 1, h10Val φ x * h10Deriv w x :=
      integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
    linarith
  have h4 : ⟪h10Val φ, h10Deriv w⟫_ℝ = -(μ / b) * ⟪h10Deriv w, h10Deriv w⟫_ℝ := by
    by_cases hb : b = 0
    · have hw0 : h10Deriv w = 0 := by
        dsimp only [w]
        rw [h10Deriv_ellipticMultiplierW, hb, zero_div, zero_smul]
      rw [hw0, inner_zero_right, inner_zero_right, mul_zero]
    · have hd : h10Deriv w = (b / μ) • (mL2 - h10Val φ) :=
        h10Deriv_ellipticMultiplierW b μ (h10Val φ)
      have h_inner_m : ⟪h10Deriv w, mL2⟫_ℝ = 0 := hm_orth w
      have h_norm_sq : ⟪h10Deriv w, h10Deriv w⟫_ℝ =
          (b / μ) * (⟪h10Deriv w, mL2⟫_ℝ - ⟪h10Deriv w, h10Val φ⟫_ℝ) := by
        calc ⟪h10Deriv w, h10Deriv w⟫_ℝ
            = ⟪h10Deriv w, (b / μ) • (mL2 - h10Val φ)⟫_ℝ := by conv_rhs => rw [← hd]
          _ = (b / μ) * (⟪h10Deriv w, mL2⟫_ℝ - ⟪h10Deriv w, h10Val φ⟫_ℝ) := by
              rw [inner_smul_right, inner_sub_right]
      have hcomm : ⟪h10Deriv w, h10Val φ⟫_ℝ = ⟪h10Val φ, h10Deriv w⟫_ℝ :=
        real_inner_comm _ _
      rw [h_inner_m, zero_sub, hcomm] at h_norm_sq
      calc ⟪h10Val φ, h10Deriv w⟫_ℝ
          = (μ / b) * (-(b / μ * -⟪h10Val φ, h10Deriv w⟫_ℝ)) := by
              field_simp [hb, hμ]
        _ = (μ / b) * (-⟪h10Deriv w, h10Deriv w⟫_ℝ) := by rw [← h_norm_sq]
        _ = -(μ / b) * ⟪h10Deriv w, h10Deriv w⟫_ℝ := by ring
  have h5 : ⟪h10Deriv w, h10Deriv w⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (h10Deriv w x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  rw [h1, h2, h3, h4, h5]
  by_cases hb : b = 0
  · have hw0 : h10Deriv w = 0 := by
      dsimp only [w]
      rw [h10Deriv_ellipticMultiplierW, hb, zero_div, zero_smul]
    have hae0 : (fun x => (h10Deriv w x) ^ 2) =ᵐ[unitIntervalMeasure] fun _ => (0 : ℝ) := by
      rw [hw0]
      filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
      rw [hx, Pi.zero_apply, zero_pow two_ne_zero]
    have hint0 : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv w x) ^ 2 = 0 := by
      change ∫ x, (h10Deriv w x) ^ 2 ∂unitIntervalMeasure = 0
      rw [integral_congr_ae hae0, integral_zero]
    rw [hb, hint0]
    ring
  · field_simp [hμ, hb]

/-! ### Section 4: Weighted `y`-integration by parts (`\eqref{4:29}`–`\eqref{4:30}`) -/

private lemma ae_snd_Ioo_unitSquare :
    ∀ᵐ p ∂unitSquareMeasure, p.2 ∈ Ioo (0 : ℝ) 1 := by
  rw [unitSquareMeasure_def, unitIntervalMeasure_def]
  have h2 : ∀ᵐ y ∂volume.restrict (Ioo (0 : ℝ) 1), y ∈ Ioo (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioo
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).mpr
    (ae_of_all _ fun _ => h2)

private lemma memLp_delayWeight (τ : ℝ) (z : L2SquareSpace) :
    MemLp (fun p : ℝ × ℝ => Real.exp (-τ * p.2) * z p) 2 unitSquareMeasure := by
  have hg_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => Real.exp (-τ * p.2) * z p)
      unitSquareMeasure :=
    (Real.continuous_exp.comp
      (continuous_const.mul continuous_snd)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable z)
  refine (Lp.memLp z).norm.const_mul (Real.exp |τ|) |>.mono hg_meas ?_
  filter_upwards [ae_snd_Ioo_unitSquare] with p hp
  have hexp : Real.exp (-τ * p.2) ≤ Real.exp |τ| := by
    apply Real.exp_le_exp.mpr
    calc -τ * p.2 ≤ |-τ * p.2| := le_abs_self _
      _ = |τ| * |p.2| := by rw [abs_mul, abs_neg]
      _ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left
          (abs_le.mpr ⟨by linarith [hp.1], hp.2.le⟩) (abs_nonneg _)
      _ = |τ| := mul_one _
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_abs]
  exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)

/-- Bounded linear operator on `L²((0, 1)²)` multiplying `z(x, y)` by `e^{-τ y}`. -/
def delayWeightL2 (τ : ℝ) : L2SquareSpace →L[ℝ] L2SquareSpace :=
  LinearMap.mkContinuous
    { toFun := fun z => (memLp_delayWeight τ z).toLp (fun p => Real.exp (-τ * p.2) * z p)
      map_add' := fun z₁ z₂ => by
        ext
        filter_upwards [(memLp_delayWeight τ (z₁ + z₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_delayWeight τ z₁).toLp (fun p => Real.exp (-τ * p.2) * z₁ p))
            ((memLp_delayWeight τ z₂).toLp (fun p => Real.exp (-τ * p.2) * z₂ p)),
          (memLp_delayWeight τ z₁).coeFn_toLp,
          (memLp_delayWeight τ z₂).coeFn_toLp,
          Lp.coeFn_add z₁ z₂] with p a1 a2 a3 a4 a5
        rw [a1, a5, Pi.add_apply, a2, Pi.add_apply, a3, a4]
        ring
      map_smul' := fun c z => by
        ext
        filter_upwards [(memLp_delayWeight τ (c • z)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_delayWeight τ z).toLp (fun p => Real.exp (-τ * p.2) * z p)),
          (memLp_delayWeight τ z).coeFn_toLp,
          Lp.coeFn_smul c z] with p a1 a2 a3 a4
        simp only [RingHom.id_apply] at a2 ⊢
        rw [a1, a4, Pi.smul_apply, smul_eq_mul, a2, Pi.smul_apply, smul_eq_mul, a3]
        ring }
    (Real.exp |τ|) fun z => by
      let w := (memLp_delayWeight τ z).toLp (fun p => Real.exp (-τ * p.2) * z p)
      have hsq : ‖w‖ ^ 2 ≤ (Real.exp |τ| * ‖z‖) ^ 2 := by
        rw [l2Square_norm_sq_eq_integral, mul_pow, l2Square_norm_sq_eq_integral]
        have hi1 : Integrable (fun p : ℝ × ℝ => (w p) ^ 2) unitSquareMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).norm.integrable_sq
        have hzsq : Integrable (fun p : ℝ × ℝ => (z p) ^ 2) unitSquareMeasure := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z).norm.integrable_sq
        rw [← integral_const_mul ((Real.exp |τ|) ^ 2)]
        refine integral_mono_ae hi1 (hzsq.const_mul _) ?_
        filter_upwards [(memLp_delayWeight τ z).coeFn_toLp, ae_snd_Ioo_unitSquare] with p hp hy
        have hexp : Real.exp (-τ * p.2) ≤ Real.exp |τ| := by
          apply Real.exp_le_exp.mpr
          calc -τ * p.2 ≤ |-τ * p.2| := le_abs_self _
            _ = |τ| * |p.2| := by rw [abs_mul, abs_neg]
            _ ≤ |τ| * 1 := mul_le_mul_of_nonneg_left
                (abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩) (abs_nonneg _)
            _ = |τ| := mul_one _
        have hexp_sq : (Real.exp (-τ * p.2)) ^ 2 ≤ (Real.exp |τ|) ^ 2 :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp 2
        rw [hp, mul_pow]
        exact mul_le_mul_of_nonneg_right hexp_sq (sq_nonneg _)
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

theorem delayWeightL2_ae_eq (τ : ℝ) (z : L2SquareSpace) :
    delayWeightL2 τ z =ᵐ[unitSquareMeasure] fun p => Real.exp (-τ * p.2) * z p :=
  (memLp_delayWeight τ z).coeFn_toLp

theorem norm_sq_delayWeightL2_eq (τ : ℝ) (z : L2SquareSpace) :
    ‖delayWeightL2 τ z‖ ^ 2 = ∫ p, Real.exp (-2 * τ * p.2) * (z p) ^ 2 ∂unitSquareMeasure := by
  rw [l2Square_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [delayWeightL2_ae_eq τ z] with p hp
  rw [hp, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

theorem inner_delayWeightL2_eq (τ : ℝ) (z w : L2SquareSpace) :
    ⟪delayWeightL2 τ z, delayWeightL2 τ w⟫_ℝ =
      ∫ p, Real.exp (-2 * τ * p.2) * z p * w p ∂unitSquareMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [delayWeightL2_ae_eq τ z, delayWeightL2_ae_eq τ w] with p hz hw
  rw [RCLike.inner_apply, conj_trivial, hz, hw]
  have hexp : Real.exp (-τ * p.2) * Real.exp (-τ * p.2) = Real.exp (-2 * τ * p.2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc Real.exp (-τ * p.2) * w p * (Real.exp (-τ * p.2) * z p)
      = (Real.exp (-τ * p.2) * Real.exp (-τ * p.2)) * z p * w p := by ring
    _ = Real.exp (-2 * τ * p.2) * z p * w p := by rw [hexp]

private lemma ae_snd_measurable_of_prodBT (f : L2SquareSpace) :
    ∀ᵐ x ∂unitIntervalMeasure,
      AEStronglyMeasurable (fun y => f (x, y)) unitIntervalMeasure := by
  have hm := Lp.aestronglyMeasurable f
  have hae := hm.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  have hmeas : StronglyMeasurable (fun y => hm.mk f (x, y)) :=
    hm.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)
  exact hmeas.aestronglyMeasurable.congr (hx.mono fun y hy => hy.symm)

/-- **Exponentially weighted `y`-integration by parts (`\eqref{4:30}`)**: for
`z ∈ L²(0, 1; H¹(0, 1))`,
`2 ∫₀¹ ∫₀¹ e^{-2τ y} z_y(x, y) z(x, y) dy dx = e^{-2τ} ∫₀¹ z(x, 1)² dx - ∫₀¹ z(x, 0)² dx +`
`2τ ∫₀¹ ∫₀¹ e^{-2τ y} z(x, y)² dy dx`. -/
theorem delay_weighted_ibp_y (τ : ℝ) {z : L2SquareSpace} (hz : IsH1Delay z) :
    2 * ∫ p, Real.exp (-2 * τ * p.2) * delayDerivY z p * z p ∂unitSquareMeasure =
      Real.exp (-2 * τ) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
        (∫ x in Ioo (0 : ℝ) 1, (delayTraceZero z x) ^ 2) +
        2 * τ * ∫ p, Real.exp (-2 * τ * p.2) * (z p) ^ 2 ∂unitSquareMeasure := by
  obtain ⟨hs1, hs2⟩ := delayDerivY_spec hz
  have hint_prod : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * τ * p.2) *
      delayDerivY z p * z p) unitSquareMeasure := by
    have hprod : Integrable (fun p : ℝ × ℝ =>
        delayWeightL2 τ (delayDerivY z) p * delayWeightL2 τ z p) unitSquareMeasure :=
      (Lp.memLp (delayWeightL2 τ (delayDerivY z))).integrable_mul (Lp.memLp (delayWeightL2 τ z))
    refine hprod.congr ?_
    filter_upwards [delayWeightL2_ae_eq τ (delayDerivY z), delayWeightL2_ae_eq τ z] with p h1 h2
    rw [h1, h2]
    have hexp : Real.exp (-τ * p.2) * Real.exp (-τ * p.2) = Real.exp (-2 * τ * p.2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-τ * p.2) * delayDerivY z p * (Real.exp (-τ * p.2) * z p)
        = (Real.exp (-τ * p.2) * Real.exp (-τ * p.2)) * delayDerivY z p * z p := by ring
      _ = Real.exp (-2 * τ * p.2) * delayDerivY z p * z p := by rw [hexp]
  have hint_zsq : Integrable (fun p : ℝ × ℝ => Real.exp (-2 * τ * p.2) * (z p) ^ 2)
      unitSquareMeasure := by
    have hprod : Integrable (fun p : ℝ × ℝ => (delayWeightL2 τ z p) ^ 2) unitSquareMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayWeightL2 τ z)).norm.integrable_sq
    refine hprod.congr ?_
    filter_upwards [delayWeightL2_ae_eq τ z] with p hp
    rw [hp, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hzy_sq : Integrable (fun p : ℝ × ℝ => (delayDerivY z p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayDerivY z)).norm.integrable_sq
  have hslice_sq : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => (delayDerivY z (x, y)) ^ 2) unitIntervalMeasure := hzy_sq.prod_right_ae
  have hslice_meas := ae_snd_measurable_of_prodBT (delayDerivY z)
  have hs1' : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      z (x, y) = delayTraceZero z x + ∫ s in (0 : ℝ)..y, delayDerivY z (x, s) :=
    Measure.ae_ae_of_ae_prod hs1
  have hint_z1 : Integrable (fun x => (delayTraceOne z x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayTraceOne z)).norm.integrable_sq
  have hint_z0 : Integrable (fun x => (delayTraceZero z x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayTraceZero z)).norm.integrable_sq
  have hae_x : ∀ᵐ x ∂unitIntervalMeasure,
      2 * ∫ y in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * y) * delayDerivY z (x, y) * z (x, y) =
        Real.exp (-2 * τ) * (delayTraceOne z x) ^ 2 - (delayTraceZero z x) ^ 2 +
          2 * τ * ∫ y in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * y) * (z (x, y)) ^ 2 := by
    filter_upwards [hslice_sq, hslice_meas, hs1', hs2] with x hsq hm hy hz1
    have hmem : MemLp (fun y => delayDerivY z (x, y)) 2 unitIntervalMeasure := by
      rw [memLp_two_iff_integrable_sq hm]
      exact hsq
    let hxL2 : L2Space := hmem.toLp (fun y => delayDerivY z (x, y))
    have hhx : ∀ y ∈ Ioo (0 : ℝ) 1,
        ∫ s in (0 : ℝ)..y, hxL2 s = ∫ s in (0 : ℝ)..y, delayDerivY z (x, s) := by
      intro y hyIoo
      exact intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalBT hmem.coeFn_toLp hyIoo.1.le hyIoo.2.le)
    have hhx1 : ∫ s in (0 : ℝ)..(1 : ℝ), hxL2 s =
        ∫ s in (0 : ℝ)..(1 : ℝ), delayDerivY z (x, s) :=
      intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalBT hmem.coeFn_toLp zero_le_one le_rfl)
    obtain ⟨uW, huW_val, huW_grad, huW_tr⟩ := exists_w1p_primitiveBT hxL2 (delayTraceZero z x)
    let rep : ℝ → ℝ := fun y => TauCeti.W1p.intervalRepresentativeL zero_lt_one uW
      (projIcc 0 1 zero_le_one y)
    obtain ⟨hsq_ac, hsq_der⟩ := ac_comp_contDiff_w1p uW (ψ := fun r => r ^ 2) (by fun_prop)
    have hexp_ac : AbsolutelyContinuousOnInterval (fun y => Real.exp (-2 * τ * y)) 0 1 := by
      have hint_e : IntervalIntegrable (fun y : ℝ => (-2 * τ) * Real.exp (-2 * τ * y))
          volume 0 1 :=
        (by fun_prop : Continuous fun y : ℝ =>
          (-2 * τ) * Real.exp (-2 * τ * y)).intervalIntegrable 0 1
      have heq : (fun y => Real.exp (-2 * τ * y)) =
          fun y => 1 + ∫ s in (0 : ℝ)..y, (-2 * τ) * Real.exp (-2 * τ * s) := by
        ext y
        have hexp_d : ∀ r : ℝ, HasDerivAt (fun t : ℝ => Real.exp (-2 * τ * t))
            (-2 * τ * Real.exp (-2 * τ * r)) r := fun r => by
          simpa [mul_comm] using ((hasDerivAt_id r).const_mul (-2 * τ)).exp
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ => hexp_d r)
          ((by fun_prop : Continuous fun r : ℝ =>
            (-2 * τ) * Real.exp (-2 * τ * r)).intervalIntegrable (μ := volume) 0 y)
        simp only [mul_zero, Real.exp_zero] at hftc
        linarith
      rw [heq]
      exact AbsolutelyContinuousOnInterval.comp_of_contDiffAt
        (hint_e.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
        fun _ _ => contDiffAt_const.add contDiffAt_id
    have hexp_der : ∀ᵐ y, y ∈ uIoc (0 : ℝ) 1 →
        HasDerivAt (fun t => Real.exp (-2 * τ * t)) (-2 * τ * Real.exp (-2 * τ * y)) y :=
      ae_of_all _ fun y _ => by
        simpa [mul_comm] using ((hasDerivAt_id y).const_mul (-2 * τ)).exp
    have ha := hexp_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hsq_ac hexp_der
      (by
        filter_upwards [hsq_der] with y hy hmemy
        have hd := hy hmemy
        have hderiv_sq : deriv (fun r : ℝ => r ^ 2) (rep y) = 2 * rep y := by
          simp
        rw [hderiv_sq, huW_grad] at hd
        exact hd)
    have hrep0 : rep 0 = delayTraceZero z x := by
      have hfst := congrArg Prod.fst huW_tr
      rw [TauCeti.W1p.intervalTraceL_apply] at hfst
      simpa [rep, projIcc_of_mem zero_le_one (left_mem_Icc.2 zero_le_one)] using hfst
    have hrep1 : rep 1 = delayTraceOne z x := by
      have hsnd := congrArg Prod.snd huW_tr
      rw [TauCeti.W1p.intervalTraceL_apply] at hsnd
      rw [hhx1, ← hz1] at hsnd
      simpa [rep, projIcc_of_mem zero_le_one (right_mem_Icc.2 zero_le_one)] using hsnd
    have hae_rep : rep =ᵐ[unitIntervalMeasure] fun y => z (x, y) := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one uW,
        huW_val, hy, ae_restrict_mem measurableSet_Ioo] with y a1 a2 a3 hyIoo
      have hval : TauCeti.W1p.value uW y = rep y := a1
      rw [← hval, a2, a3, hhx y hyIoo]
    have hL : (∫ y in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * y) * delayDerivY z (x, y) * z (x, y)) =
        (1 / 2 : ℝ) * ∫ y in (0 : ℝ)..1, Real.exp (-2 * τ * y) * (2 * rep y * hxL2 y) := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul (1 / 2 : ℝ)]
      refine integral_congr_ae ?_
      filter_upwards [hae_rep, hmem.coeFn_toLp] with y hr hzy
      have hzy' : hxL2 y = delayDerivY z (x, y) := hzy
      rw [← hr, ← hzy']
      ring
    have hR : (∫ y in (0 : ℝ)..1, (-2 * τ * Real.exp (-2 * τ * y)) * (rep y) ^ 2) =
        -2 * τ * ∫ y in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * y) * (z (x, y)) ^ 2 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul (-2 * τ)]
      refine integral_congr_ae ?_
      filter_upwards [hae_rep] with y hr
      rw [← hr]
      ring
    have heq_sub : ∫ y in (0 : ℝ)..1, Real.exp (-2 * τ * y) * (2 * rep y * hxL2 y) =
        Real.exp (-2 * τ * 1) * (rep 1) ^ 2 - Real.exp (-2 * τ * 0) * (rep 0) ^ 2 -
          ∫ y in (0 : ℝ)..1, (-2 * τ * Real.exp (-2 * τ * y)) * (rep y) ^ 2 := ha
    rw [hL, heq_sub, hR, hrep0, hrep1]
    simp only [mul_one, mul_zero, Real.exp_zero]
    ring
  have hprod1 : (∫ p, Real.exp (-2 * τ * p.2) * delayDerivY z p * z p ∂unitSquareMeasure) =
      ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1,
        Real.exp (-2 * τ * y) * delayDerivY z (x, y) * z (x, y) := by
    have h : (∫ p, Real.exp (-2 * τ * p.2) * delayDerivY z p * z p
        ∂(unitIntervalMeasure.prod unitIntervalMeasure)) =
        ∫ x, ∫ y, Real.exp (-2 * τ * y) * delayDerivY z (x, y) * z (x, y)
          ∂unitIntervalMeasure ∂unitIntervalMeasure :=
      integral_prod _ hint_prod
    exact h
  have hprod2 : (∫ p, Real.exp (-2 * τ * p.2) * (z p) ^ 2 ∂unitSquareMeasure) =
      ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * y) * (z (x, y)) ^ 2 := by
    have h : (∫ p, Real.exp (-2 * τ * p.2) * (z p) ^ 2
        ∂(unitIntervalMeasure.prod unitIntervalMeasure)) =
        ∫ x, ∫ y, Real.exp (-2 * τ * y) * (z (x, y)) ^ 2
          ∂unitIntervalMeasure ∂unitIntervalMeasure :=
      integral_prod _ hint_zsq
    exact h
  rw [hprod1, hprod2]
  change (2 * ∫ x, (∫ y in Ioo (0 : ℝ) 1,
      Real.exp (-2 * τ * y) * delayDerivY z (x, y) * z (x, y)) ∂unitIntervalMeasure) = _
  rw [← integral_const_mul, integral_congr_ae hae_x]
  have hiA : Integrable (fun x => Real.exp (-2 * τ) * (delayTraceOne z x) ^ 2)
      unitIntervalMeasure := hint_z1.const_mul _
  have hiB : Integrable (fun x => (delayTraceZero z x) ^ 2) unitIntervalMeasure := hint_z0
  have hiAB : Integrable (fun x => Real.exp (-2 * τ) * (delayTraceOne z x) ^ 2 -
      (delayTraceZero z x) ^ 2) unitIntervalMeasure := hiA.sub hiB
  have hiC : Integrable (fun x => 2 * τ * ∫ y in Ioo (0 : ℝ) 1,
      Real.exp (-2 * τ * y) * (z (x, y)) ^ 2) unitIntervalMeasure := by
    have h : Integrable (fun x => ∫ y, Real.exp (-2 * τ * y) * (z (x, y)) ^ 2
        ∂unitIntervalMeasure) unitIntervalMeasure :=
      hint_zsq.integral_prod_left
    exact h.const_mul (2 * τ)
  change ∫ x, ((Real.exp (-2 * τ) * (delayTraceOne z x) ^ 2 - (delayTraceZero z x) ^ 2) +
    2 * τ * ∫ y in Ioo (0 : ℝ) 1, Real.exp (-2 * τ * y) * (z (x, y)) ^ 2)
    ∂unitIntervalMeasure = _
  rw [integral_add hiAB hiC, integral_sub hiA hiB, integral_const_mul, integral_const_mul]
  rfl

end Papers.arxiv_2212_03585

end
