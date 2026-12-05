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

public import Papers.arxiv_2212_03585.ExponentialStability

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Counterexamples to Literal Errata in `arXiv:2212.03585`

This module constructs standard-Lean-axioms-only counterexamples disproving the literal statements
of the localized mathematical typos in
`CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`
(all repaired in the upstream formalization modules):

* Lemma 3.3 `\eqref{3:20}` (lines 418–452): `∃ C_E > 0` fails under closed `\eqref{3:4}` when
  `μ₁ = μ₂` or `η ∈ {τ μ₂, τ (2 μ₁ - μ₂)}` (`erratum_3_20_endpoint_not_strictly_coercive`).
* `\eqref{4:6}` (line 531): `-w_x = (b/μ) φ` with `w(0) = w(1) = 0` has no solution when
  `∫₀¹ φ dx ≠ 0` (`erratum_4_6_overdetermined_ode`).
* `\eqref{4:6a}` (line 570) & Lemma 4.2 constant `c₁` (line 545): `∫₀¹ f(φ) φ dx ≤ c₁ ∫₀¹ φ_x²`
  cannot hold with `c₁` independent of initial energy when `θ > 0`
  (`erratum_4_6a_no_energy_independent_bound`).
* Lemma 4.3 `\eqref{4:7}` (line 580): literal coefficient `μ₂² c_p / (4 λ₂)` fails for small
  `μ₂ c_p` and large delay trace (`erratum_4_7_delay_coeff_false`).
* Lemma 4.4 `\eqref{4:15}` (line 632) and `\eqref{4:13}` (line 615): omitting `b / √ξ` on the
  boundary bracket `δ [φ_x u_x]₀¹` fails when `b / √ξ = 2 ≠ 1`
  (`erratum_4_15_missing_boundary_scale`, `erratum_4_13_missing_boundary_scale`).
* Lemma 4.4 `\eqref{4:18}` (line 669): omitting `‖φ_x‖^{2θ}` in `6 k₀² / √ξ` fails for large
  amplitudes under cubic nonlinearity (`erratum_4_18_missing_energy_growth`).
* Lemma 4.6 `\eqref{4:30}` (line 742): writing `-e^{2τ} / τ` instead of `-e^{-2τ} / τ` fails
  for every `τ > 0` (`erratum_4_30_wrong_exp_sign`).
* `\eqref{4:43}` (line 893): the spurious leading minus sign in `E(t) ≤ -(γ₂ / γ₁) E(0) e^{-γ t}`
  fails whenever `E(U₀) > 0` (`erratum_4_43_spurious_minus_sign`,
  `erratum_4_43_spurious_minus_sign_witness`).

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`, Sections 3–4:
  lines 418–452, 531, 570, 580, 615, 632, 669, 742, 893; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory Set TauCeti.Semigroups
open scoped InnerProductSpace Real

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalErr :
    IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareErr :
    IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

/-! ### Section 1: Smooth `W^{1,2}` lift and polynomial test family `x^n (1 - x)` -/

private lemma unitIntervalMeasure_real_univ :
    unitIntervalMeasure.real (univ : Set ℝ) = 1 := by
  rw [Measure.real, unitIntervalMeasure_def, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]

private lemma integral_sq_zero_l2 :
    ∫ x in Ioo (0 : ℝ) 1, ((0 : L2Space) x) ^ 2 = 0 := by
  have hae : (fun x => ((0 : L2Space) x) ^ 2) =ᵐ[unitIntervalMeasure] fun _ => (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
    rw [hx, Pi.zero_apply, zero_pow two_ne_zero]
  change ∫ x, ((0 : L2Space) x) ^ 2 ∂unitIntervalMeasure = 0
  rw [integral_congr_ae hae, integral_zero]

private lemma exists_w1p_of_hasDerivAt {g g' : ℝ → ℝ} (hg' : Continuous g')
    (hd : ∀ x : ℝ, HasDerivAt g (g' x) x) :
    ∃ u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value u =ᵐ[unitIntervalMeasure] g ∧
      TauCeti.W1p.gradient u =ᵐ[unitIntervalMeasure] g' ∧
      TauCeti.W1p.intervalTraceL zero_lt_one u = (g 0, g 1) := by
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨Mg, hMg⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hg.norm.continuousOn
  have hg_mem : MemLp g 2 unitIntervalMeasure :=
    MemLp.of_bound hg.aestronglyMeasurable Mg
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx =>
        hMg ⟨x, Ioo_subset_Icc_self hx, rfl⟩))
  let D : ℝ → ℝ →L[ℝ] ℝ := fderiv ℝ g
  have hD_eq : ∀ x : ℝ, D x = ContinuousLinearMap.toSpanSingleton ℝ (g' x) := fun x =>
    (hd x).hasFDerivAt.fderiv
  have hD_cont : Continuous D := by
    let ℓ : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)
    have heq : D = fun x => ℓ (g' x) := by
      funext x
      refine ContinuousLinearMap.ext fun v => ?_
      simp [ℓ, hD_eq x]
    rw [heq]
    exact ℓ.continuous.comp hg'
  obtain ⟨Md, hMd⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hD_cont.norm.continuousOn
  have hD_mem : MemLp D 2 unitIntervalMeasure :=
    MemLp.of_bound hD_cont.aestronglyMeasurable Md
      ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx =>
        hMd ⟨x, Ioo_subset_Icc_self hx, rfl⟩))
  have hD_loc : LocallyIntegrableOn D (Ioo (0 : ℝ) 1) volume :=
    (hD_cont.locallyIntegrable (μ := volume)).locallyIntegrableOn (Ioo 0 1)
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ g D :=
    TauCeti.hasWeakFDerivOn_of_differentiableOn hD_loc fun x _ => (hd x).differentiableAt
  obtain ⟨u, hu_val, hu_grad_ae⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hg_mem hD_mem hw_fderiv
  have hu_grad : TauCeti.W1p.gradient u =ᵐ[unitIntervalMeasure] g' := by
    filter_upwards [hu_grad_ae] with x hx
    rw [hx, hD_eq x]
    have hdual : (InnerProductSpace.toDual ℝ ℝ) (g' x) =
        ContinuousLinearMap.toSpanSingleton ℝ (g' x) :=
      ContinuousLinearMap.ext fun v => by simp
    rw [← hdual, LinearIsometryEquiv.symm_apply_apply]
  let gC : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict g, hg.continuousOn.domRestrict⟩
  have hrep : TauCeti.W1p.intervalRepresentativeL zero_lt_one u = gC := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    rw [hx, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hxIoo)]
    rfl
  have htr : TauCeti.W1p.intervalTraceL zero_lt_one u = (g 0, g 1) := by
    rw [TauCeti.W1p.intervalTraceL_apply, hrep]
    rfl
  exact ⟨u, hu_val, hu_grad, htr⟩

private def polyRaw (n : ℕ) (x : ℝ) : ℝ := x ^ n - x ^ (n + 1)

private def polyDerivRaw (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * x ^ (n - 1) - ((n : ℝ) + 1) * x ^ n

private def polySecondRaw (n : ℕ) (x : ℝ) : ℝ :=
  (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ (n - 2) - ((n : ℝ) + 1) * (n : ℝ) * x ^ (n - 1)

private lemma hasDerivAt_polyRaw (n : ℕ) (x : ℝ) :
    HasDerivAt (polyRaw n) (polyDerivRaw n x) x := by
  have h : HasDerivAt (fun t : ℝ => t ^ n - t ^ (n + 1))
      ((n : ℝ) * x ^ (n - 1) - ((n + 1 : ℕ) : ℝ) * x ^ (n + 1 - 1)) x :=
    (hasDerivAt_pow n x).sub (hasDerivAt_pow (n + 1) x)
  exact h.congr_deriv (by simp [polyDerivRaw, Nat.cast_add, Nat.cast_one])

private lemma hasDerivAt_polyDerivRaw (n : ℕ) (x : ℝ) :
    HasDerivAt (polyDerivRaw n) (polySecondRaw n x) x := by
  have h : HasDerivAt (polyDerivRaw n)
      ((n : ℝ) * (((n - 1 : ℕ) : ℝ) * x ^ (n - 1 - 1)) -
        ((n : ℝ) + 1) * ((n : ℝ) * x ^ (n - 1))) x :=
    ((hasDerivAt_pow (n - 1) x).const_mul (n : ℝ)).fun_sub
      ((hasDerivAt_pow n x).const_mul ((n : ℝ) + 1))
  exact h.congr_deriv (by simp only [polySecondRaw, Nat.sub_sub]; ring)

private lemma polyH10_exists (n : ℕ) (hn : 1 ≤ n) :
    ∃ φ : H10Space,
      h10Val φ =ᵐ[unitIntervalMeasure] polyRaw n ∧
      h10Deriv φ =ᵐ[unitIntervalMeasure] polyDerivRaw n := by
  have hc : Continuous (polyDerivRaw n) := by unfold polyDerivRaw; fun_prop
  obtain ⟨u, hu_val, hu_grad, htr⟩ := exists_w1p_of_hasDerivAt hc (hasDerivAt_polyRaw n)
  have h0 : polyRaw n 0 = 0 := by
    simp [polyRaw, zero_pow (Nat.ne_of_gt hn), zero_pow (Nat.succ_ne_zero n)]
  have h1 : polyRaw n 1 = 0 := by simp [polyRaw]
  rw [h0, h1] at htr
  have mem_w1p0 : u ∈ TauCeti.w1p0Submodule volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one u).mpr htr
  exact ⟨⟨u, mem_w1p0⟩, hu_val, hu_grad⟩

private def polyH10 (n : ℕ) (hn : 1 ≤ n) : H10Space :=
  Classical.choose (polyH10_exists n hn)

private lemma h10Val_polyH10 (n : ℕ) (hn : 1 ≤ n) :
    h10Val (polyH10 n hn) =ᵐ[unitIntervalMeasure] polyRaw n :=
  (Classical.choose_spec (polyH10_exists n hn)).1

private lemma h10Deriv_polyH10 (n : ℕ) (hn : 1 ≤ n) :
    h10Deriv (polyH10 n hn) =ᵐ[unitIntervalMeasure] polyDerivRaw n :=
  (Classical.choose_spec (polyH10_exists n hn)).2

private lemma polyH10_isH2_spec (n : ℕ) (hn : 1 ≤ n) :
    IsH2Dirichlet (polyH10 n hn) ∧
      weakSecondDeriv (polyH10 n hn) =ᵐ[unitIntervalMeasure] polySecondRaw n := by
  have hc2 : Continuous (polySecondRaw n) := by unfold polySecondRaw; fun_prop
  obtain ⟨v, hv_val, hv_grad, _⟩ := exists_w1p_of_hasDerivAt hc2 (hasDerivAt_polyDerivRaw n)
  let gv : L2Space := TauCeti.W1p.gradient v
  have hv_eq : TauCeti.W1p.value v = h10Deriv (polyH10 n hn) := by
    ext1
    exact hv_val.trans (h10Deriv_polyH10 n hn).symm
  have hspec : ∀ ψ : H10Space,
      ∫ x in Ioo (0 : ℝ) 1, gv x * h10Val ψ x =
        -∫ x in Ioo (0 : ℝ) 1, h10Deriv (polyH10 n hn) x * h10Deriv ψ x := by
    intro ψ
    let ψW : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 := ψ.1
    have hψ0 : TauCeti.W1p.intervalTraceL zero_lt_one ψW = (0, 0) :=
      (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one
        ψW).mp ψ.2
    have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one v ψW
    rw [hψ0] at hibp
    simp only [mul_zero, sub_self, zero_sub] at hibp
    have haeL : (fun x => gv x * h10Val ψ x) =ᵐ[unitIntervalMeasure]
        fun x => gv x *
          TauCeti.W1p.intervalRepresentativeL zero_lt_one ψW (projIcc 0 1 zero_le_one x) := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one ψW] with x hx
      exact congrArg (gv x * ·) hx
    have haeR : (fun x => h10Deriv (polyH10 n hn) x * h10Deriv ψ x) =ᵐ[unitIntervalMeasure]
        fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one v (projIcc 0 1 zero_le_one x) *
          TauCeti.W1p.gradient ψW x := by
      filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v] with x hx
      change TauCeti.W1p.value v x = _ at hx
      rw [hv_eq] at hx
      exact congrArg (· * h10Deriv ψ x) hx
    have hibp' :
        ∫ x in (0 : ℝ)..1, gv x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one ψW (projIcc 0 1 zero_le_one x) =
          -∫ x in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one v
            (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient ψW x := by
      change ∫ x in (0 : ℝ)..1, TauCeti.W1p.gradient v x * _ = _
      exact neg_eq_iff_eq_neg.mp hibp.symm
    calc ∫ x in Ioo (0 : ℝ) 1, gv x * h10Val ψ x
        = ∫ x in Ioo (0 : ℝ) 1, gv x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one ψW (projIcc 0 1 zero_le_one x) := by
          change ∫ x, _ ∂unitIntervalMeasure = ∫ x, _ ∂unitIntervalMeasure
          exact integral_congr_ae haeL
      _ = ∫ x in (0 : ℝ)..1, gv x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one ψW (projIcc 0 1 zero_le_one x) := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = -∫ x in (0 : ℝ)..1, TauCeti.W1p.intervalRepresentativeL zero_lt_one v
            (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient ψW x := hibp'
      _ = -∫ x in Ioo (0 : ℝ) 1, TauCeti.W1p.intervalRepresentativeL zero_lt_one v
            (projIcc 0 1 zero_le_one x) * TauCeti.W1p.gradient ψW x := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = -∫ x in Ioo (0 : ℝ) 1, h10Deriv (polyH10 n hn) x * h10Deriv ψ x := by
          congr 1
          change ∫ x, _ ∂unitIntervalMeasure = ∫ x, _ ∂unitIntervalMeasure
          exact (integral_congr_ae haeR).symm
  have hw2 : weakSecondDeriv (polyH10 n hn) = gv := weakSecondDeriv_eq_of_spec hspec
  refine ⟨(isH2Dirichlet_iff (polyH10 n hn)).mpr ⟨gv, hspec⟩, ?_⟩
  rw [hw2]
  exact hv_grad

private lemma polyH10_isH2 (n : ℕ) (hn : 1 ≤ n) : IsH2Dirichlet (polyH10 n hn) :=
  (polyH10_isH2_spec n hn).1

private lemma polyH10_isH2_and_bracket (n : ℕ) (hn : 2 ≤ n) :
    IsH2Dirichlet (polyH10 n (by omega)) ∧
      h10DerivTrace1 (polyH10 n (by omega)) * h10DerivTrace1 (polyH10 n (by omega)) -
        h10DerivTrace0 (polyH10 n (by omega)) * h10DerivTrace0 (polyH10 n (by omega)) = 1 := by
  obtain ⟨hH2, hw2⟩ := polyH10_isH2_spec n (by omega)
  refine ⟨hH2, ?_⟩
  rw [h2_ibp_first hH2 hH2]
  have hae :
      (fun x => weakSecondDeriv (polyH10 n (by omega)) x * h10Deriv (polyH10 n (by omega)) x +
          h10Deriv (polyH10 n (by omega)) x * weakSecondDeriv (polyH10 n (by omega)) x) =ᵐ[
          unitIntervalMeasure]
        fun x => 2 * polyDerivRaw n x * polySecondRaw n x := by
    filter_upwards [hw2, h10Deriv_polyH10 n (by omega)] with x hx1 hx2
    rw [hx1, hx2]
    ring
  have hderiv_sq : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => (polyDerivRaw n t) ^ 2)
        (2 * polyDerivRaw n x * polySecondRaw n x) x := by
    intro x _
    simpa [mul_assoc] using (hasDerivAt_polyDerivRaw n x).fun_pow 2
  have hcont : Continuous (fun t => 2 * polyDerivRaw n t * polySecondRaw n t) := by
    unfold polyDerivRaw polySecondRaw; fun_prop
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sq (hcont.intervalIntegrable 0 1)
  have h0 : polyDerivRaw n 0 = 0 := by
    simp [polyDerivRaw, zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n ≠ 0)]
  have h1 : polyDerivRaw n 1 = -1 := by simp [polyDerivRaw]
  change ∫ x, _ ∂unitIntervalMeasure = 1
  rw [integral_congr_ae hae]
  change ∫ x in Ioo (0 : ℝ) 1, _ = 1
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc, h1, h0]
  norm_num

private lemma intervalIntegral_unitInterval_eq (g : ℝ → ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, g x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

private lemma integral_polyH10_one :
    ∫ x in Ioo (0 : ℝ) 1, h10Val (polyH10 1 le_rfl) x = 1 / 6 := by
  change ∫ x, h10Val (polyH10 1 le_rfl) x ∂unitIntervalMeasure = 1 / 6
  rw [integral_congr_ae (h10Val_polyH10 1 le_rfl)]
  change ∫ x in Ioo (0 : ℝ) 1, polyRaw 1 x = 1 / 6
  rw [intervalIntegral_unitInterval_eq]
  have heq : (fun x : ℝ => polyRaw 1 x) = fun x => x ^ 1 - x ^ 2 := by
    ext x; simp [polyRaw]
  rw [heq, intervalIntegral.integral_sub ((continuous_pow 1).intervalIntegrable 0 1)
    ((continuous_pow 2).intervalIntegrable 0 1)]
  simp [integral_pow]
  norm_num

private lemma integral_polyH10_one_sq :
    ∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 2 = 1 / 30 := by
  have hae : (fun x => (h10Val (polyH10 1 le_rfl) x) ^ 2) =ᵐ[unitIntervalMeasure]
      fun x => x ^ 2 - 2 * x ^ 3 + x ^ 4 := by
    filter_upwards [h10Val_polyH10 1 le_rfl] with x hx
    rw [hx, polyRaw]; ring
  change ∫ x, (h10Val (polyH10 1 le_rfl) x) ^ 2 ∂unitIntervalMeasure = 1 / 30
  rw [integral_congr_ae hae]
  change ∫ x in Ioo (0 : ℝ) 1, (x ^ 2 - 2 * x ^ 3 + x ^ 4) = 1 / 30
  rw [intervalIntegral_unitInterval_eq]
  have h1 := (continuous_pow 2).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h2 := ((continuous_pow 3).const_mul (2 : ℝ)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h3 := (continuous_pow 4).intervalIntegrable (μ := volume) (0 : ℝ) 1
  rw [intervalIntegral.integral_add (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_const_mul]
  simp [integral_pow]
  norm_num

private lemma integral_polyH10_one_cube :
    ∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 3 = 1 / 140 := by
  have hae : (fun x => (h10Val (polyH10 1 le_rfl) x) ^ 3) =ᵐ[unitIntervalMeasure]
      fun x => x ^ 3 - 3 * x ^ 4 + 3 * x ^ 5 - x ^ 6 := by
    filter_upwards [h10Val_polyH10 1 le_rfl] with x hx
    rw [hx, polyRaw]; ring
  change ∫ x, (h10Val (polyH10 1 le_rfl) x) ^ 3 ∂unitIntervalMeasure = 1 / 140
  rw [integral_congr_ae hae]
  change ∫ x in Ioo (0 : ℝ) 1, (x ^ 3 - 3 * x ^ 4 + 3 * x ^ 5 - x ^ 6) = 1 / 140
  rw [intervalIntegral_unitInterval_eq]
  have h3 := (continuous_pow 3).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h4 := ((continuous_pow 4).const_mul (3 : ℝ)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h5 := ((continuous_pow 5).const_mul (3 : ℝ)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h6 := (continuous_pow 6).intervalIntegrable (μ := volume) (0 : ℝ) 1
  rw [intervalIntegral.integral_sub ((h3.sub h4).add h5) h6,
    intervalIntegral.integral_add (h3.sub h4) h5, intervalIntegral.integral_sub h3 h4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp [integral_pow]
  norm_num

private lemma integral_polyH10_one_pow4 :
    ∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 4 = 1 / 630 := by
  have hae : (fun x => (h10Val (polyH10 1 le_rfl) x) ^ 4) =ᵐ[unitIntervalMeasure]
      fun x => x ^ 4 - 4 * x ^ 5 + 6 * x ^ 6 - 4 * x ^ 7 + x ^ 8 := by
    filter_upwards [h10Val_polyH10 1 le_rfl] with x hx
    rw [hx, polyRaw]; ring
  change ∫ x, (h10Val (polyH10 1 le_rfl) x) ^ 4 ∂unitIntervalMeasure = 1 / 630
  rw [integral_congr_ae hae]
  change ∫ x in Ioo (0 : ℝ) 1, (x ^ 4 - 4 * x ^ 5 + 6 * x ^ 6 - 4 * x ^ 7 + x ^ 8) = 1 / 630
  rw [intervalIntegral_unitInterval_eq]
  have h4 := (continuous_pow 4).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h5 := ((continuous_pow 5).const_mul (4 : ℝ)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h6 := ((continuous_pow 6).const_mul (6 : ℝ)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h7 := ((continuous_pow 7).const_mul (4 : ℝ)).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h8 := (continuous_pow 8).intervalIntegrable (μ := volume) (0 : ℝ) 1
  rw [intervalIntegral.integral_add (((h4.sub h5).add h6).sub h7) h8,
    intervalIntegral.integral_sub ((h4.sub h5).add h6) h7,
    intervalIntegral.integral_add (h4.sub h5) h6, intervalIntegral.integral_sub h4 h5,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp [integral_pow]
  norm_num

private lemma integral_polyH10_deriv_sq (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in Ioo (0 : ℝ) 1, (h10Deriv (polyH10 n hn) x) ^ 2 =
      (n : ℝ) / (4 * (n : ℝ) ^ 2 - 1) := by
  have hae : (fun x => (h10Deriv (polyH10 n hn) x) ^ 2) =ᵐ[unitIntervalMeasure]
      fun x => (n : ℝ) ^ 2 * x ^ (2 * (n - 1)) -
        2 * (n : ℝ) * ((n : ℝ) + 1) * x ^ (2 * n - 1) +
        ((n : ℝ) + 1) ^ 2 * x ^ (2 * n) := by
    filter_upwards [h10Deriv_polyH10 n hn] with x hx
    rw [hx, polyDerivRaw, sub_sq]
    have hpow1 : (x ^ (n - 1)) ^ 2 = x ^ (2 * (n - 1)) := by rw [← pow_mul, mul_comm]
    have hpow2 : x ^ (n - 1) * x ^ n = x ^ (2 * n - 1) := by
      rw [← pow_add, show n - 1 + n = 2 * n - 1 by omega]
    have hpow3 : (x ^ n) ^ 2 = x ^ (2 * n) := by rw [← pow_mul, mul_comm]
    calc ((n : ℝ) * x ^ (n - 1)) ^ 2 -
          2 * ((n : ℝ) * x ^ (n - 1)) * (((n : ℝ) + 1) * x ^ n) +
          (((n : ℝ) + 1) * x ^ n) ^ 2
        = (n : ℝ) ^ 2 * (x ^ (n - 1)) ^ 2 -
            2 * (n : ℝ) * ((n : ℝ) + 1) * (x ^ (n - 1) * x ^ n) +
            ((n : ℝ) + 1) ^ 2 * (x ^ n) ^ 2 := by ring
      _ = _ := by rw [hpow1, hpow2, hpow3]
  change ∫ x, (h10Deriv (polyH10 n hn) x) ^ 2 ∂unitIntervalMeasure =
    (n : ℝ) / (4 * (n : ℝ) ^ 2 - 1)
  rw [integral_congr_ae hae]
  change ∫ x in Ioo (0 : ℝ) 1,
      ((n : ℝ) ^ 2 * x ^ (2 * (n - 1)) - 2 * (n : ℝ) * ((n : ℝ) + 1) * x ^ (2 * n - 1) +
        ((n : ℝ) + 1) ^ 2 * x ^ (2 * n)) =
    (n : ℝ) / (4 * (n : ℝ) ^ 2 - 1)
  rw [intervalIntegral_unitInterval_eq]
  have i1 : IntervalIntegrable (fun x : ℝ => (n : ℝ) ^ 2 * x ^ (2 * (n - 1))) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have i2 : IntervalIntegrable (fun x : ℝ => 2 * (n : ℝ) * ((n : ℝ) + 1) * x ^ (2 * n - 1))
      volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have i3 : IntervalIntegrable (fun x : ℝ => ((n : ℝ) + 1) ^ 2 * x ^ (2 * n)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  have hcast1 : ((2 * (n - 1) : ℕ) : ℝ) + 1 = 2 * (n : ℝ) - 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn, Nat.cast_one]
    ring
  have hcast2 : ((2 * n - 1 : ℕ) : ℝ) + 1 = 2 * (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    ring
  have hcast3 : ((2 * n : ℕ) : ℝ) + 1 = 2 * (n : ℝ) + 1 := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  rw [hcast1, hcast2, hcast3]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden1 : 2 * (n : ℝ) - 1 ≠ 0 := by linarith
  have hden2 : 2 * (n : ℝ) ≠ 0 := by linarith
  have hden3 : 2 * (n : ℝ) + 1 ≠ 0 := by linarith
  have hden4 : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    nlinarith
  simp only [mul_one_div]
  rw [div_sub_div _ _ hden1 hden2, div_add_div _ _ (mul_ne_zero hden1 hden2) hden3,
    div_eq_div_iff (mul_ne_zero (mul_ne_zero hden1 hden2) hden3) hden4]
  ring

/-! ### Section 2: Counterexamples to `\eqref{3:20}` and `\eqref{4:6}`–`\eqref{4:7}` -/

private lemma exists_delay_linear_trace (z_init : L2Space) (A : ℝ) :
    ∃ z : L2SquareSpace,
      IsH1Delay z ∧
      delayTraceZero z = z_init ∧
      delayTraceOne z = z_init + (-A) • h10Val (polyH10 1 le_rfl) := by
  let g : ℝ × ℝ → ℝ := fun p => -A * (p.1 - p.1 ^ 2)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hIoo_prod : ∀ᵐ p ∂unitSquareMeasure, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    have h1 : ∀ᵐ p ∂unitSquareMeasure, p.1 ∈ Ioo (0 : ℝ) 1 := by
      rw [unitSquareMeasure_def, unitIntervalMeasure_def]
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_fst)).mpr
        (ae_restrict_iff' measurableSet_Ioo |>.mpr (ae_of_all _ fun _ hx =>
          ae_of_all _ fun _ => hx))
    have h2 : ∀ᵐ p ∂unitSquareMeasure, p.2 ∈ Ioo (0 : ℝ) 1 := by
      rw [unitSquareMeasure_def, unitIntervalMeasure_def]
      exact (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).mpr
        (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Ioo)
    exact h1.and h2
  have hg_mem : MemLp g 2 unitSquareMeasure := by
    refine MemLp.of_bound hg_cont.aestronglyMeasurable |A| ?_
    filter_upwards [hIoo_prod] with p hp
    rw [Real.norm_eq_abs, show g p = -A * (p.1 - p.1 ^ 2) from rfl, abs_mul, abs_neg]
    have h01 : |p.1 - p.1 ^ 2| ≤ 1 := abs_le.mpr
      ⟨by nlinarith [hp.1.1, hp.1.2], by nlinarith [hp.1.1, hp.1.2]⟩
    calc |A| * |p.1 - p.1 ^ 2| ≤ |A| * 1 := mul_le_mul_of_nonneg_left h01 (abs_nonneg _)
      _ = |A| := mul_one _
  let zy : L2SquareSpace := hg_mem.toLp g
  obtain ⟨z, hzH1, _, hz0, _, hz1⟩ := exists_delay_primitive_of_l2 z_init zy
  refine ⟨z, hzH1, hz0, ?_⟩
  have hae_zy : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, zy (x, y) = g (x, y) :=
    Measure.ae_ae_of_ae_prod hg_mem.coeFn_toLp
  ext
  filter_upwards [hz1, hae_zy, h10Val_polyH10 1 le_rfl,
    Lp.coeFn_add z_init ((-A) • h10Val (polyH10 1 le_rfl)),
    Lp.coeFn_smul (-A) (h10Val (polyH10 1 le_rfl))] with x hzx hzyx hφ hadd hsm
  have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), zy (x, s) = g (x, s) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]; exact hzyx
  have h_uIoc : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 → zy (x, s) = g (x, s) := by
    rw [uIoc_of_le zero_le_one]
    exact (ae_restrict_iff' measurableSet_Ioc).mp h_ioc
  have hint : ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s) = -A * (x - x ^ 2) := by
    rw [intervalIntegral.integral_congr_ae h_uIoc]
    simp [g]
  rw [hzx, hint, hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hφ, polyRaw]
  ring

/-- **Erratum Lemma 3.3 `\eqref{3:20}` (lines 418–452)**: under closed `\eqref{3:4}`
(`τ μ₂ ≤ η ≤ τ (2 μ₁ - μ₂)`), literal `∃ C_E > 0` fails whenever `μ₂ = μ₁` (so `η = τ μ₁`):
for every valid parameter tuple and nonlinearity `f`, taking `U₀ = (0, 0, 0, ψ₀, z₀)` with
`ψ₀ ≠ 0` and `z₀(·, 1) = -ψ₀` yields `dE/dt(0) = 0` while `∫ ψ₀² + ∫ z₀(·, 1)² > 0`. -/
theorem erratum_3_20_endpoint_not_strictly_coercive {ρ μ J δ ξ b τ μ₁ k₀ θ : ℝ}
    {f : ℝ → ℝ} [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁)
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) :
    let μ₂ : ℝ := μ₁
    let η : ℝ := τ * μ₁
    let _ : Fact (0 < η) := ⟨mul_pos hτ hμ₁⟩
    0 < μ₂ ∧ μ₂ ≤ μ₁ ∧ τ * μ₂ ≤ η ∧ η ≤ τ * (2 * μ₁ - μ₂) ∧
      ∃ U₀ ∈ operatorDomain ρ μ J δ ξ b η,
        ∃ U : ℝ → EnergySpace ρ μ J δ ξ b η,
          IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U ∧
          ∀ C_E : ℝ, 0 < C_E →
            ∀ dE : ℝ,
              HasDerivWithinAt (fun s => porousElasticEnergy ρ μ J δ ξ b η f (U s)) dE (Ici 0) 0 →
              -C_E * ((∫ x in Ioo (0 : ℝ) 1, (U 0).toState.2.2.2.1 x ^ 2) +
                (∫ x in Ioo (0 : ℝ) 1, delayTraceOne (U 0).toState.2.2.2.2 x ^ 2)) < dE := by
  let _ : Fact (0 < τ * μ₁) := ⟨mul_pos hτ hμ₁⟩
  refine ⟨hμ₁, le_rfl, le_rfl, le_of_eq (by ring), ?_⟩
  let φ₁ := polyH10 1 le_rfl
  let ψ₀ := h10Val φ₁
  obtain ⟨z₀, hz₀_H1, hz₀_tr0, hz₀_tr1⟩ := exists_delay_linear_trace ψ₀ 2
  have hz₁_eq : delayTraceOne z₀ = -ψ₀ := by
    rw [hz₀_tr1]
    have h1 : ψ₀ + (-2 : ℝ) • ψ₀ = -ψ₀ := by module
    exact h1
  let U₀ : EnergySpace ρ μ J δ ξ b (τ * μ₁) := ⟨(0, 0, 0, ψ₀, z₀)⟩
  have hU₀_dom : U₀ ∈ operatorDomain ρ μ J δ ξ b (τ * μ₁) :=
    ⟨isH2Dirichlet_zero, ⟨0, h10Val_zero⟩, isH2Dirichlet_zero, ⟨φ₁, rfl⟩,
      hz₀_H1, hz₀_tr0.symm⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := ρ) (μ := μ) (J := J)
    (δ := δ) (ξ := ξ) (b := b) (η := τ * μ₁) hτ hμ₁ hμ₁ le_rfl (le_of_eq (by ring))
  obtain ⟨U, hU⟩ := exists_strongSolution_of_mem_operatorDomain hτ hμ₁ le_rfl
    (le_of_eq (by ring)) hf hf_pot hgen hU₀_dom
  refine ⟨U₀, hU₀_dom, U, hU, fun C_E hCE dE hdE => ?_⟩
  obtain ⟨hdom0, hexact⟩ := energy_hasDerivWithinAt_exact hf hU le_rfl
  have hU0_eq : U 0 = U₀ := ((isPorousElasticStrongSolution_iff f U₀ U).mp hU).2.1
  have hdE_eq :
      dE = ⟪porousElasticOperator ρ μ J δ ξ b (τ * μ₁) τ μ₁ μ₁ ⟨U 0, hdom0⟩, U 0⟫_ℝ :=
    (hdE.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hexact.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hdom_sub :
      (⟨U 0, hdom0⟩ : (porousElasticOperator ρ μ J δ ξ b (τ * μ₁) τ μ₁ μ₁).domain) =
        ⟨U₀, hU₀_dom⟩ := Subtype.ext hU0_eq
  rw [hdE_eq, hdom_sub, hU0_eq, inner_porousElasticOperator_self_eq hτ.ne' ⟨U₀, hU₀_dom⟩]
  dsimp only [U₀]
  rw [hz₁_eq]
  have hpsi_sq : ∫ x in Ioo (0 : ℝ) 1, (ψ₀ x) ^ 2 = 1 / 30 := integral_polyH10_one_sq
  have hneg_psi_sq : ∫ x in Ioo (0 : ℝ) 1, ((-ψ₀ : L2Space) x) ^ 2 = 1 / 30 := by
    have hae : (fun x => ((-ψ₀ : L2Space) x) ^ 2) =ᵐ[unitIntervalMeasure] fun x => (ψ₀ x) ^ 2 := by
      filter_upwards [Lp.coeFn_neg ψ₀] with x hx
      rw [hx, Pi.neg_apply, neg_sq]
    change ∫ x, _ ∂unitIntervalMeasure = 1 / 30
    rw [integral_congr_ae hae]
    exact hpsi_sq
  have hneg_psi_mul : ∫ x in Ioo (0 : ℝ) 1, (-ψ₀ : L2Space) x * ψ₀ x = -(1 / 30) := by
    have hae : (fun x => (-ψ₀ : L2Space) x * ψ₀ x) =ᵐ[unitIntervalMeasure]
        fun x => -(ψ₀ x) ^ 2 := by
      filter_upwards [Lp.coeFn_neg ψ₀] with x hx
      rw [hx, Pi.neg_apply]
      ring
    change ∫ x, _ ∂unitIntervalMeasure = -(1 / 30)
    rw [integral_congr_ae hae, integral_neg]
    exact neg_inj.mpr hpsi_sq
  have hdiv : τ * μ₁ / (2 * τ) = μ₁ / 2 := by field_simp [hτ.ne']
  rw [hpsi_sq, hneg_psi_sq, hneg_psi_mul, hdiv]
  nlinarith

/-- **Erratum `\eqref{4:6}` (line 531)**: the overdetermined ODE `-w_x = (b / μ) φ` with
`w(0) = w(1) = 0` (`w ∈ H¹₀(0, 1)`) admits no solution whenever `∫₀¹ φ dx ≠ 0`, even for
smooth nonzero `φ ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem erratum_4_6_overdetermined_ode {b μ : ℝ} (hb : b ≠ 0) (hμ : 0 < μ) :
    ∃ φ : H10Space, IsH2Dirichlet φ ∧ φ ≠ 0 ∧
      ¬ ∃ w : H10Space, h10Deriv w = (-(b / μ)) • h10Val φ := by
  let φ := polyH10 1 le_rfl
  refine ⟨φ, polyH10_isH2 1 le_rfl, ?_, ?_⟩
  · intro h0
    have hmean := integral_polyH10_one
    have hzero : ∫ x in Ioo (0 : ℝ) 1, h10Val φ x = 0 := by
      change ∫ x in Ioo (0 : ℝ) 1, h10Val (polyH10 1 le_rfl) x = 0
      rw [show polyH10 1 le_rfl = φ from rfl, h0, h10Val_zero]
      have hae : (fun x => (0 : L2Space) x) =ᵐ[unitIntervalMeasure] fun _ => (0 : ℝ) := by
        filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
        rw [hx, Pi.zero_apply]
      change ∫ x, (0 : L2Space) x ∂unitIntervalMeasure = 0
      rw [integral_congr_ae hae, integral_zero]
    linarith
  · rintro ⟨w, hw⟩
    have hw_int : ∫ x in Ioo (0 : ℝ) 1, h10Deriv w x = 0 := by
      rw [intervalIntegral_unitInterval_eq]
      exact TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule zero_le_one w.2
    have hrhs_int : ∫ x in Ioo (0 : ℝ) 1, ((-(b / μ)) • h10Val φ) x = -(b / μ) * (1 / 6) := by
      have hae : (fun x => ((-(b / μ)) • h10Val φ) x) =ᵐ[unitIntervalMeasure]
          fun x => -(b / μ) * h10Val φ x := by
        filter_upwards [Lp.coeFn_smul (-(b / μ)) (h10Val φ)] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
      change ∫ x, ((-(b / μ)) • h10Val φ) x ∂unitIntervalMeasure = _
      rw [integral_congr_ae hae, integral_const_mul]
      change -(b / μ) * (∫ x in Ioo (0 : ℝ) 1, h10Val (polyH10 1 le_rfl) x) = _
      rw [integral_polyH10_one]
    rw [hw, hrhs_int] at hw_int
    have hne : -(b / μ) * (1 / 6) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hb hμ.ne')) (by norm_num)
    exact hne hw_int

/-- **Erratum `\eqref{4:6a}` (line 570) & Lemma 4.2 constant `c₁` (line 545)**: for cubic
nonlinearity `f(x) = x³` (`k₀ = 3, θ = 2`), no energy-independent constant `c₁` satisfies
`∫₀¹ f(φ) φ dx ≤ c₁ ∫₀¹ φ_x² dx` uniformly over strong solutions in `D(𝒜)`. -/
theorem erratum_4_6a_no_energy_independent_bound {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂)) (c₁ : ℝ) :
    let f : ℝ → ℝ := fun x => x ^ 3
    NonlinearityGrowth f 3 2 ∧ NonlinearityPotential f ∧
      ∃ U₀ ∈ operatorDomain ρ μ J δ ξ b η,
        ∃ U : ℝ → EnergySpace ρ μ J δ ξ b η,
          IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U ∧
          c₁ * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv (U 0).toState.2.2.1 x) ^ 2) <
            ∫ x in Ioo (0 : ℝ) 1,
              f (h10Val (U 0).toState.2.2.1 x) * h10Val (U 0).toState.2.2.1 x := by
  dsimp only
  have hf := cubic_nonlinearityGrowth
  have hf_pot := cubic_nonlinearityPotential
  refine ⟨hf, hf_pot, ?_⟩
  set R : ℝ := max 1 (210 * max c₁ 0 + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge1
  let φ₁ := polyH10 1 le_rfl
  let φ := R • φ₁
  have hφH2 : IsH2Dirichlet φ := isH2Dirichlet_smul R (polyH10_isH2 1 le_rfl)
  let U₀ : EnergySpace ρ μ J δ ξ b η := ⟨(0, 0, φ, 0, 0)⟩
  have hU₀_dom : U₀ ∈ operatorDomain ρ μ J δ ξ b η :=
    ⟨isH2Dirichlet_zero, ⟨0, h10Val_zero⟩, hφH2, ⟨0, h10Val_zero⟩, isH1Delay_zero,
      delayTraceZero_zero.symm⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := ρ) (μ := μ) (J := J)
    (δ := δ) (ξ := ξ) (b := b) (η := η) hτ hμ₁ hμ₂ hη_lo hη_hi
  obtain ⟨U, hU⟩ := exists_strongSolution_of_mem_operatorDomain hτ hμ₂ hη_lo hη_hi hf hf_pot
    hgen hU₀_dom
  refine ⟨U₀, hU₀_dom, U, hU, ?_⟩
  have hU0_phi : (U 0).toState.2.2.1 = φ := by
    rw [((isPorousElasticStrongSolution_iff (fun x : ℝ => x ^ 3) U₀ U).mp hU).2.1]
  rw [hU0_phi]
  have hder_sq : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 = R ^ 2 / 3 := by
    have hae : (fun x => (h10Deriv φ x) ^ 2) =ᵐ[unitIntervalMeasure]
        fun x => R ^ 2 * (h10Deriv φ₁ x) ^ 2 := by
      filter_upwards [Lp.coeFn_smul R (h10Deriv φ₁)] with x hx
      change (h10Deriv (R • φ₁) x) ^ 2 = _
      rw [h10Deriv_smul, hx, Pi.smul_apply, smul_eq_mul]
      ring
    change ∫ x, (h10Deriv φ x) ^ 2 ∂unitIntervalMeasure = R ^ 2 / 3
    rw [integral_congr_ae hae, integral_const_mul]
    have h1 := integral_polyH10_deriv_sq 1 le_rfl
    norm_num at h1
    change R ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ₁ x) ^ 2) = R ^ 2 / 3
    rw [show φ₁ = polyH10 1 le_rfl from rfl, h1]
    ring
  have hf_int : ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 3 * h10Val φ x = R ^ 4 / 630 := by
    have hae : (fun x => (h10Val φ x) ^ 3 * h10Val φ x) =ᵐ[unitIntervalMeasure]
        fun x => R ^ 4 * (h10Val φ₁ x) ^ 4 := by
      filter_upwards [Lp.coeFn_smul R (h10Val φ₁)] with x hx
      change (h10Val (R • φ₁) x) ^ 3 * h10Val (R • φ₁) x = _
      rw [h10Val_smul, hx, Pi.smul_apply, smul_eq_mul]
      ring
    change ∫ x, (h10Val φ x) ^ 3 * h10Val φ x ∂unitIntervalMeasure = R ^ 4 / 630
    rw [integral_congr_ae hae, integral_const_mul]
    change R ^ 4 * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ₁ x) ^ 4) = R ^ 4 / 630
    rw [show φ₁ = polyH10 1 le_rfl from rfl, integral_polyH10_one_pow4]
    ring
  rw [hder_sq, hf_int]
  have hc1_lt : 210 * c₁ < R := by
    have hmax : 210 * c₁ ≤ 210 * max c₁ 0 := by gcongr; exact le_max_left _ _
    have hle : 210 * max c₁ 0 + 1 ≤ R := le_max_right _ _
    linarith
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hgt : 210 * c₁ < R ^ 2 := lt_of_lt_of_le hc1_lt hR2
  have hdiff : 0 < R ^ 2 / 630 * (R ^ 2 - 210 * c₁) := mul_pos (by positivity) (by linarith)
  linarith

private lemma exists_delay_linear_z (A : ℝ) :
    ∃ z : L2SquareSpace,
      IsH1Delay z ∧
      delayTraceZero z = 0 ∧
      delayTraceOne z = (-A) • h10Val (polyH10 1 le_rfl) := by
  obtain ⟨z, hzH1, hz0, hz1⟩ := exists_delay_linear_trace 0 A
  rw [zero_add] at hz1
  exact ⟨z, hzH1, hz0, hz1⟩

/-- **Erratum `\eqref{4:7}` (Lemma 4.3, line 580)**: the literal inequality
`dI₂/dt ≤ (μ₂ λ₂ - δ) ∫ φ_x² + ... + (μ₂² c_p / (4 λ₂)) ∫ z(·,1)² - ∫ \hat{f}(φ)` fails
when `μ₂ c_p` is small and the delay trace `z(·, 1)` is large (`μ₂² c_p` should be `μ₂ c_p`). -/
theorem erratum_4_7_delay_coeff_false {c_p : ℝ} (hc_p : 0 < c_p) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let _ : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
    let _ : Fact ((1 : ℝ) ^ 2 ≤ 1 * 1) := ⟨by norm_num⟩
    let μ₂ : ℝ := 1 / (20 * c_p)
    let μ₁ : ℝ := μ₂ + 1
    let η : ℝ := μ₁
    let _ : Fact (0 < μ₂) := ⟨by positivity⟩
    let _ : Fact (0 < μ₁) := ⟨by positivity⟩
    let _ : Fact (0 < η) := ⟨by positivity⟩
    let f : ℝ → ℝ := fun x => x ^ 3
    let l₂ : ℝ := 60 * c_p
    let l₂' : ℝ := 1
    0 < μ₂ ∧ 0 < μ₁ ∧ 1 * μ₂ < η ∧ η < 1 * (2 * μ₁ - μ₂) ∧ (1 : ℝ) / 1 = 1 / 1 ∧
      0 < l₂ ∧ 0 < l₂' ∧ NonlinearityGrowth f 3 2 ∧ NonlinearityPotential f ∧
      ∃ U₀ ∈ operatorDomain 1 1 1 1 1 1 η,
        ∃ U : ℝ → EnergySpace 1 1 1 1 1 1 η,
          IsPorousElasticStrongSolution (τ := 1) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U ∧
          ∀ dI₂ : ℝ, HasDerivWithinAt (fun s => functionalI2 μ₁ (U s)) dI₂ (Ici 0) 0 →
            let (_, v, φ, ψ, z) := (U 0).toState
            (μ₂ * l₂ - 1) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
              (1 + 1 * 1 ^ 2 / (4 * 1 ^ 2 * l₂')) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
              (1 * l₂' * c_p) * (∫ x in Ioo (0 : ℝ) 1, (v x) ^ 2) +
              (μ₂ ^ 2 * c_p / (4 * l₂)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
              ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) < dI₂ := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let _ : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  let _ : Fact ((1 : ℝ) ^ 2 ≤ 1 * 1) := ⟨by norm_num⟩
  set μ₂ : ℝ := 1 / (20 * c_p)
  set μ₁ : ℝ := μ₂ + 1
  set η : ℝ := μ₁
  have hμ₂ : 0 < μ₂ := by positivity
  have hμ₁ : 0 < μ₁ := by positivity
  have hη : 0 < η := by positivity
  let _ : Fact (0 < μ₂) := ⟨hμ₂⟩
  let _ : Fact (0 < μ₁) := ⟨hμ₁⟩
  let _ : Fact (0 < η) := ⟨hη⟩
  set f : ℝ → ℝ := fun x => x ^ 3
  set l₂ : ℝ := 60 * c_p
  set l₂' : ℝ := 1
  have hl₂ : 0 < l₂ := by positivity
  have hl₂' : 0 < l₂' := zero_lt_one
  have hf := cubic_nonlinearityGrowth
  have hf_pot := cubic_nonlinearityPotential
  refine ⟨hμ₂, hμ₁, by linarith, by linarith, rfl, hl₂, hl₂', hf, hf_pot, ?_⟩
  set A : ℝ := 120 / μ₂
  let φ₁ := polyH10 1 le_rfl
  obtain ⟨z₀, hz₀_H1, hz₀_tr0, hz₀_tr1⟩ := exists_delay_linear_z A
  let U₀ : EnergySpace 1 1 1 1 1 1 η := ⟨(0, 0, φ₁, 0, z₀)⟩
  have hU₀_dom : U₀ ∈ operatorDomain 1 1 1 1 1 1 η :=
    ⟨isH2Dirichlet_zero, ⟨0, h10Val_zero⟩, polyH10_isH2 1 le_rfl,
      ⟨0, h10Val_zero⟩, hz₀_H1, hz₀_tr0.symm⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := 1) (μ := 1) (J := 1)
    (δ := 1) (ξ := 1) (b := 1) (η := η) zero_lt_one hμ₁ hμ₂ (by linarith) (by linarith)
  obtain ⟨U, hU⟩ := exists_strongSolution_of_mem_operatorDomain zero_lt_one hμ₂
    (by linarith) (by linarith) hf hf_pot hgen hU₀_dom
  refine ⟨U₀, hU₀_dom, U, hU, fun dI₂ hdI₂ => ?_⟩
  have hd_exact := functionalI2_hasDerivWithinAt (continuous_pow 3) hU le_rfl
  have hd_eq :
      dI₂ =
        (-1 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv (U 0).toState.2.2.1 x) ^ 2) +
          1 * (∫ x in Ioo (0 : ℝ) 1, ((U 0).toState.2.2.2.1 x) ^ 2) -
          1 * (∫ x in Ioo (0 : ℝ) 1, (h10Val (U 0).toState.2.2.1 x) ^ 2) +
          1 * ⟪(U 0).toState.2.1,
            h10Val (ellipticMultiplierW 1 1 (U 0).toState.2.2.2.1)⟫_ℝ +
          1 * (∫ x in Ioo (0 : ℝ) 1,
            (h10Deriv (ellipticMultiplierW 1 1 (h10Val (U 0).toState.2.2.1)) x) ^ 2) -
          μ₂ * (∫ x in Ioo (0 : ℝ) 1,
            delayTraceOne (U 0).toState.2.2.2.2 x * h10Val (U 0).toState.2.2.1 x) -
          ∫ x in Ioo (0 : ℝ) 1, f (h10Val (U 0).toState.2.2.1 x) * h10Val (U 0).toState.2.2.1 x) :=
    (hdI₂.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd_exact.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hU0_eq : U 0 = U₀ := ((isPorousElasticStrongSolution_iff f U₀ U).mp hU).2.1
  rw [hU0_eq] at hd_eq ⊢
  dsimp only at hd_eq ⊢
  have h0_v : (∫ x in Ioo (0 : ℝ) 1, ((0 : L2Space) x) ^ 2) = 0 := integral_sq_zero_l2
  have h_w_sq : ∫ x in Ioo (0 : ℝ) 1,
      (h10Deriv (ellipticMultiplierW 1 1 (h10Val φ₁)) x) ^ 2 = 1 / 180 := by
    have hd_w := h10Deriv_ellipticMultiplierW 1 1 (h10Val φ₁)
    have hae : (fun x => (h10Deriv (ellipticMultiplierW 1 1 (h10Val φ₁)) x) ^ 2) =ᵐ[
        unitIntervalMeasure] fun x => (1 / 6 - h10Val φ₁ x) ^ 2 := by
      filter_upwards [Lp.coeFn_smul (1 / 1 : ℝ) (constUnitL2 (∫ x in Ioo (0 : ℝ) 1, h10Val φ₁ x) -
          h10Val φ₁),
        Lp.coeFn_sub (constUnitL2 (∫ x in Ioo (0 : ℝ) 1, h10Val φ₁ x)) (h10Val φ₁),
        constUnitL2_ae_eq (∫ x in Ioo (0 : ℝ) 1, h10Val φ₁ x)] with x a1 a2 a3
      rw [hd_w, a1, Pi.smul_apply, smul_eq_mul, a2, Pi.sub_apply, a3]
      rw [show φ₁ = polyH10 1 le_rfl from rfl, integral_polyH10_one]
      ring
    have hae2 : (fun x => (1 / 6 - h10Val φ₁ x) ^ 2) =ᵐ[unitIntervalMeasure]
        fun x => (1 / 36 : ℝ) - (1 / 3 : ℝ) * h10Val φ₁ x + (h10Val φ₁ x) ^ 2 :=
      ae_of_all _ fun x => by ring
    have hint1 : Integrable (fun x => h10Val φ₁ x) unitIntervalMeasure :=
      (Lp.memLp (h10Val φ₁)).integrable (by norm_num)
    have hint2 : Integrable (fun x => (h10Val φ₁ x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ₁)).norm.integrable_sq
    have hint12 : Integrable (fun x => (1 / 36 : ℝ) - (1 / 3 : ℝ) * h10Val φ₁ x)
        unitIntervalMeasure := by
      convert (integrable_const (1 / 36 : ℝ)).sub (hint1.const_mul (1 / 3))
    change ∫ x, (h10Deriv (ellipticMultiplierW 1 1 (h10Val φ₁)) x) ^ 2 ∂unitIntervalMeasure =
      1 / 180
    rw [integral_congr_ae (hae.trans hae2), integral_add hint12 hint2,
      integral_sub (integrable_const (1 / 36 : ℝ)) (hint1.const_mul (1 / 3)),
      integral_const_mul, integral_const, unitIntervalMeasure_real_univ, one_smul]
    change 1 / 36 - (1 / 3) * (∫ x in Ioo (0 : ℝ) 1, h10Val (polyH10 1 le_rfl) x) +
      (∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 2) = 1 / 180
    rw [integral_polyH10_one, integral_polyH10_one_sq]
    norm_num
  have hz1_phi : ∫ x in Ioo (0 : ℝ) 1, delayTraceOne z₀ x * h10Val φ₁ x = -A / 30 := by
    have hae : (fun x => delayTraceOne z₀ x * h10Val φ₁ x) =ᵐ[unitIntervalMeasure]
        fun x => -A * (h10Val φ₁ x) ^ 2 := by
      rw [hz₀_tr1]
      filter_upwards [Lp.coeFn_smul (-A) (h10Val φ₁)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
      ring
    change ∫ x, delayTraceOne z₀ x * h10Val φ₁ x ∂unitIntervalMeasure = -A / 30
    rw [integral_congr_ae hae, integral_const_mul]
    change -A * (∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 2) = -A / 30
    rw [integral_polyH10_one_sq]
    ring
  have hz1_sq : ∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z₀ x) ^ 2 = A ^ 2 / 30 := by
    have hae : (fun x => (delayTraceOne z₀ x) ^ 2) =ᵐ[unitIntervalMeasure]
        fun x => A ^ 2 * (h10Val φ₁ x) ^ 2 := by
      rw [hz₀_tr1]
      filter_upwards [Lp.coeFn_smul (-A) (h10Val φ₁)] with x hx
      rw [hx, Pi.smul_apply, smul_eq_mul]
      ring
    change ∫ x, (delayTraceOne z₀ x) ^ 2 ∂unitIntervalMeasure = A ^ 2 / 30
    rw [integral_congr_ae hae, integral_const_mul]
    change A ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 2) = A ^ 2 / 30
    rw [integral_polyH10_one_sq]
    ring
  have hf_mul : ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ₁ x) * h10Val φ₁ x = 1 / 630 := by
    have heq : (fun x => f (h10Val φ₁ x) * h10Val φ₁ x) = fun x => (h10Val φ₁ x) ^ 4 := by
      ext x; dsimp only [f]; ring
    rw [heq]
    exact integral_polyH10_one_pow4
  have hpot_int : ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ₁ x) = 1 / 2520 := by
    have hae : (fun x => nonlinearityPotential f (h10Val φ₁ x)) =
        fun x => (1 / 4 : ℝ) * (h10Val φ₁ x) ^ 4 := by
      ext x
      rw [nonlinearityPotential_eq]
      dsimp only [f]
      simp [integral_pow]
      ring
    change ∫ x, nonlinearityPotential f (h10Val φ₁ x) ∂unitIntervalMeasure = 1 / 2520
    rw [hae, integral_const_mul]
    change (1 / 4 : ℝ) * (∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 4) = 1 / 2520
    rw [integral_polyH10_one_pow4]
    norm_num
  have hder_phi : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ₁ x) ^ 2 = 1 / 3 := by
    have h1 := integral_polyH10_deriv_sq 1 le_rfl
    norm_num at h1
    exact h1
  have hval_phi : ∫ x in Ioo (0 : ℝ) 1, (h10Val φ₁ x) ^ 2 = 1 / 30 := integral_polyH10_one_sq
  have h0_inn : ⟪(0 : L2Space), h10Val (ellipticMultiplierW 1 1 (0 : L2Space))⟫_ℝ = 0 := by
    rw [inner_zero_left]
  rw [hd_eq, hder_phi, h0_v, hval_phi, h0_inn, h_w_sq, hz1_phi, hf_mul, hz1_sq, hpot_int]
  have hA_val : μ₂ * A = 120 := by dsimp only [A]; field_simp [hμ₂.ne']
  have hlhs_val :
      (1 / (20 * c_p) * l₂ - 1) * (1 / 3) + (1 + 1 * 1 ^ 2 / (4 * 1 ^ 2 * 1)) * 0 +
          1 * 1 * c_p * 0 + (1 / (20 * c_p)) ^ 2 * c_p / (4 * l₂) * (A ^ 2 / 30) - 1 / 2520 =
        (1 / 3) * (μ₂ * l₂) + (μ₂ * A) ^ 2 * c_p / (120 * l₂) - (1 / 3 + 1 / 2520) := by
    dsimp only [μ₂]
    ring
  have hμ₂cp : μ₂ * c_p = 1 / 20 := by dsimp only [μ₂]; field_simp [hc_p.ne']
  have h1 : (1 / 3) * (μ₂ * l₂) = 1 := by
    calc (1 / 3) * (μ₂ * l₂) = (1 / 3) * (μ₂ * (60 * c_p)) := rfl
      _ = 20 * (μ₂ * c_p) := by ring
      _ = 20 * (1 / 20) := by rw [hμ₂cp]
      _ = 1 := by norm_num
  have h2 : (μ₂ * A) ^ 2 * c_p / (120 * l₂) = 2 := by
    rw [hA_val]
    dsimp only [l₂]
    field_simp [hc_p.ne']
    norm_num
  have hsep :
      -(1 : ℝ) * (1 / 3) + 1 * 0 - 1 * (1 / 30) + 1 * 0 + 1 * (1 / 180) - μ₂ * (-A / 30) -
        1 / 630 =
      (μ₂ * A) / 30 - (1 / 3 + 1 / 30 - 1 / 180 + 1 / 630) := by ring
  have hRHS_val :
      -(1 : ℝ) * (1 / 3) + 1 * 0 - 1 * (1 / 30) + 1 * 0 + 1 * (1 / 180) - μ₂ * (-A / 30) -
        1 / 630 =
      4 - (1 / 3 + 1 / 30 - 1 / 180 + 1 / 630) := by
    rw [hsep, hA_val]; norm_num
  rw [hlhs_val, h1, h2, hRHS_val]
  norm_num

/-! ### Section 3: Counterexamples to `\eqref{4:15}`, `\eqref{4:13}`, `\eqref{4:18}` -/

private lemma abs_integral_cube_mul_deriv_le (φ : H10Space)
    (hnorm : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 ≤ 1) :
    |∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 3 * h10Deriv φ x| ≤
      ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
  have hi_l : Integrable (fun x => (h10Val φ x) ^ 3 * h10Deriv φ x) unitIntervalMeasure := by
    have h6 : MemLp (fun x => (h10Val φ x) ^ 3) 2 unitIntervalMeasure := by
      have hae : ∀ᵐ x ∂unitIntervalMeasure, ‖(h10Val φ x) ^ 3‖ ≤ ‖h10Deriv φ‖ ^ 3 := by
        filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 3
      exact MemLp.of_bound ((Lp.aestronglyMeasurable (h10Val φ)).pow 3) (‖h10Deriv φ‖ ^ 3) hae
    exact h6.integrable_mul (Lp.memLp (h10Deriv φ))
  have hi_d : Integrable (fun x => (h10Deriv φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv φ)).norm.integrable_sq
  set I := ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2
  have hI_sq : ‖h10Deriv φ‖ ^ 2 = I := l2_norm_sq_eq_integral _
  have hI_nn : 0 ≤ I := integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hpt : ∀ᵐ x ∂unitIntervalMeasure,
      ‖(h10Val φ x) ^ 3 * h10Deriv φ x‖ ≤
        (1 / 2 : ℝ) * I ^ 3 + (1 / 2 : ℝ) * (h10Deriv φ x) ^ 2 := by
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    have h6 : (|h10Val φ x| ^ 3) ^ 2 ≤ I ^ 3 := by
      calc (|h10Val φ x| ^ 3) ^ 2 = (|h10Val φ x| ^ 2) ^ 3 := by ring
        _ ≤ (‖h10Deriv φ‖ ^ 2) ^ 3 :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (abs_nonneg _) hx 2) 3
        _ = I ^ 3 := by rw [hI_sq]
    have hsq : 0 ≤ (|h10Val φ x| ^ 3 - |h10Deriv φ x|) ^ 2 := sq_nonneg _
    have hyoung : |h10Val φ x| ^ 3 * |h10Deriv φ x| ≤
        (1 / 2 : ℝ) * (|h10Val φ x| ^ 3) ^ 2 + (1 / 2 : ℝ) * (h10Deriv φ x) ^ 2 := by
      nlinarith [sq_abs (h10Deriv φ x)]
    linarith
  have hi_r : Integrable (fun x => (1 / 2 : ℝ) * I ^ 3 + (1 / 2 : ℝ) * (h10Deriv φ x) ^ 2)
      unitIntervalMeasure :=
    (integrable_const _).add (hi_d.const_mul _)
  calc |∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 3 * h10Deriv φ x|
      = ‖∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 3 * h10Deriv φ x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, ‖(h10Val φ x) ^ 3 * h10Deriv φ x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioo (0 : ℝ) 1, ((1 / 2 : ℝ) * I ^ 3 + (1 / 2 : ℝ) * (h10Deriv φ x) ^ 2) :=
        integral_mono_ae hi_l.norm hi_r hpt
    _ = (1 / 2 : ℝ) * I ^ 3 + (1 / 2 : ℝ) * I := by
        change ∫ x, ((1 / 2 : ℝ) * I ^ 3 + (1 / 2 : ℝ) * (h10Deriv φ x) ^ 2) ∂unitIntervalMeasure =
          _
        rw [integral_add (integrable_const _) (hi_d.const_mul _), integral_const,
          unitIntervalMeasure_real_univ, one_smul, integral_const_mul]
        rfl
    _ ≤ I := by
        have hI3 : I ^ 3 ≤ I := by
          nlinarith [mul_le_mul_of_nonneg_left hnorm hI_nn,
            mul_le_mul_of_nonneg_right hnorm (sq_nonneg I)]
        linarith

private lemma coupled_sq_integral_le_of_eq (φ : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, (2 * h10Deriv φ x + 1 * h10Val φ x) ^ 2 ≤
      10 * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
  have hi_l : Integrable (fun x => (2 * h10Deriv φ x + 1 * h10Val φ x) ^ 2)
      unitIntervalMeasure := by
    have hid : Integrable (fun x => (h10Deriv φ x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv φ)).norm.integrable_sq
    have hiv : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
    refine ((hid.const_mul 8).add (hiv.const_mul 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (2 * h10Deriv φ x - h10Val φ x)]
  have hid : Integrable (fun x => (h10Deriv φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv φ)).norm.integrable_sq
  have hiv : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
  have hi_r : Integrable (fun x => 8 * (h10Deriv φ x) ^ 2 + 2 * (h10Val φ x) ^ 2)
      unitIntervalMeasure :=
    (hid.const_mul 8).add (hiv.const_mul 2)
  have h1 : ∫ x in Ioo (0 : ℝ) 1, (2 * h10Deriv φ x + 1 * h10Val φ x) ^ 2 ≤
      8 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
        2 * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) := by
    calc ∫ x in Ioo (0 : ℝ) 1, (2 * h10Deriv φ x + 1 * h10Val φ x) ^ 2
        ≤ ∫ x in Ioo (0 : ℝ) 1, (8 * (h10Deriv φ x) ^ 2 + 2 * (h10Val φ x) ^ 2) :=
          integral_mono hi_l hi_r fun x => by
            nlinarith [sq_nonneg (2 * h10Deriv φ x - h10Val φ x)]
      _ = 8 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
            2 * (∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2) := by
          change ∫ x, (8 * (h10Deriv φ x) ^ 2 + 2 * (h10Val φ x) ^ 2) ∂unitIntervalMeasure = _
          rw [integral_add (hid.const_mul 8) (hiv.const_mul 2), integral_const_mul,
            integral_const_mul]
          rfl
  linarith [poincare_h10_sq φ]

private lemma integral_pow4_le_of_deriv_sq_le_one (φ : H10Space)
    (hnorm : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 ≤ 1) :
    ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 4 ≤ ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := by
  have hi4 : Integrable (fun x => (h10Val φ x) ^ 4) unitIntervalMeasure := by
    have hae : ∀ᵐ x ∂unitIntervalMeasure, ‖(h10Val φ x) ^ 4‖ ≤ ‖h10Deriv φ‖ ^ 4 := by
      filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 4
    have hm : MemLp (fun x => (h10Val φ x) ^ 4) 2 unitIntervalMeasure :=
      MemLp.of_bound ((Lp.aestronglyMeasurable (h10Val φ)).pow 4) (‖h10Deriv φ‖ ^ 4) hae
    exact hm.integrable one_le_two
  have hiv : Integrable (fun x => (h10Val φ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val φ)).norm.integrable_sq
  have hle_val : ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 4 ≤
      ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 2 := by
    refine integral_mono_ae hi4 hiv ?_
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ] with x hx
    have hsq : |h10Val φ x| ^ 2 ≤ 1 := by
      have : |h10Val φ x| ^ 2 ≤ ‖h10Deriv φ‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [l2_norm_sq_eq_integral] at this
      exact this.trans hnorm
    rw [sq_abs] at hsq
    calc (h10Val φ x) ^ 4 = (h10Val φ x) ^ 2 * (h10Val φ x) ^ 2 := by ring
      _ ≤ 1 * (h10Val φ x) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = (h10Val φ x) ^ 2 := one_mul _
  exact hle_val.trans (poincare_h10_sq φ)

private lemma polyH10_deriv_sq_le_one_div (n : ℕ) (hn : 2 ≤ n) :
    ∫ x in Ioo (0 : ℝ) 1, (h10Deriv (polyH10 n (by omega)) x) ^ 2 ≤ 1 / (3 * (n : ℝ)) := by
  rw [integral_polyH10_deriv_sq n (by omega)]
  have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have h1 : 3 * (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  have hden : 0 < 4 * (n : ℝ) ^ 2 - 1 := by nlinarith
  rw [div_le_div_iff₀ hden (by positivity)]
  nlinarith

/-- **Erratum `\eqref{4:15}` (Lemma 4.4, line 632)**: the literal identity omits `b / √ξ` on the
boundary bracket `δ [φ_x u_x]₀¹` (and omits `-(δ / √ξ)(ξ - b² / μ) ∫ φ_x² dx`). For
`ρ = μ = 8`, `J = δ = ξ = 1`, `b = 2` (`ρ/μ = J/δ = 1`, `b² = 4 ≤ 8 = μ ξ`), and
`U₀ = (φ₁₀, 0, φ₁₀, 0, 0)`, exact `dI₃/dt(0) > 1.5`, whereas literal `\eqref{4:15}` is `< 1.1`. -/
theorem erratum_4_15_missing_boundary_scale :
    let _ : Fact ((0 : ℝ) < 8) := ⟨by norm_num⟩
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
    let _ : Fact ((2 : ℝ) ≠ 0) := ⟨by norm_num⟩
    let _ : Fact ((2 : ℝ) ^ 2 ≤ 8 * 1) := ⟨by norm_num⟩
    let f : ℝ → ℝ := fun x => x ^ 3
    (8 : ℝ) / 8 = 1 / 1 ∧ (1 : ℝ) * 1 < 2 ∧ (2 : ℝ) < 1 * (2 * 2 - 1) ∧
      NonlinearityGrowth f 3 2 ∧ NonlinearityPotential f ∧
      ∃ U₀ ∈ operatorDomain 8 8 1 1 1 2 2,
        ∃ U : ℝ → EnergySpace 8 8 1 1 1 2 2,
          IsPorousElasticStrongSolution (τ := 1) (μ₁ := 2) (μ₂ := 1) f U₀ U ∧
          ∀ dI₃ : ℝ, HasDerivWithinAt (fun s => functionalI3 (U s)) dI₃ (Ici 0) 0 →
            let (u, _, φ, ψ, z) := (U 0).toState
            1 * (h10DerivTrace1 φ * h10DerivTrace1 u - h10DerivTrace0 φ * h10DerivTrace0 u) -
                Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1,
                  (2 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x) ^ 2) -
                2 * (∫ x in Ioo (0 : ℝ) 1,
                  ψ x * (2 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x)) -
                1 * (∫ x in Ioo (0 : ℝ) 1,
                  delayTraceOne z x * (2 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x)) -
                (2 / Real.sqrt 1) * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x) -
                Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Val φ x) +
                1 * Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) < dI₃ := by
  let _ : Fact ((0 : ℝ) < 8) := ⟨by norm_num⟩
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
  let _ : Fact ((2 : ℝ) ≠ 0) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ) ^ 2 ≤ 8 * 1) := ⟨by norm_num⟩
  set f : ℝ → ℝ := fun x => x ^ 3
  have hf := cubic_nonlinearityGrowth
  have hf_pot := cubic_nonlinearityPotential
  refine ⟨by norm_num, by norm_num, by norm_num, hf, hf_pot, ?_⟩
  let φ := polyH10 10 (by norm_num)
  obtain ⟨hφH2, hbr⟩ := polyH10_isH2_and_bracket 10 (by norm_num)
  let U₀ : EnergySpace 8 8 1 1 1 2 2 := ⟨(φ, 0, φ, 0, 0)⟩
  have hU₀_dom : U₀ ∈ operatorDomain 8 8 1 1 1 2 2 :=
    ⟨hφH2, ⟨0, h10Val_zero⟩, hφH2, ⟨0, h10Val_zero⟩, isH1Delay_zero, delayTraceZero_zero.symm⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := 8) (μ := 8) (J := 1)
    (δ := 1) (ξ := 1) (b := 2) (η := 2) zero_lt_one zero_lt_two zero_lt_one (by norm_num)
    (by norm_num)
  obtain ⟨U, hU⟩ := exists_strongSolution_of_mem_operatorDomain zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) hf hf_pot hgen hU₀_dom
  refine ⟨U₀, hU₀_dom, U, hU, fun dI₃ hdI₃ => ?_⟩
  have hd_exact := functionalI3_hasDerivWithinAt (ρ := 8) (μ := 8) (J := 1) (δ := 1)
    (ξ := 1) (b := 2) (η := 2) (τ := 1) (μ₁ := 2) (μ₂ := 1) (f := f)
    (by norm_num) (show Continuous f from continuous_pow 3) hU le_rfl
  have hd_eq :
      dI₃ =
        ((2 * 1 / Real.sqrt 1) *
            (h10DerivTrace1 (U 0).toState.1 * h10DerivTrace1 (U 0).toState.2.2.1 -
              h10DerivTrace0 (U 0).toState.1 * h10DerivTrace0 (U 0).toState.2.2.1) -
          (1 / Real.sqrt 1) * (1 - 2 ^ 2 / 8) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv (U 0).toState.2.2.1 x) ^ 2) -
          Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1,
            (2 / Real.sqrt 1 * h10Deriv (U 0).toState.1 x +
              Real.sqrt 1 * h10Val (U 0).toState.2.2.1 x) ^ 2) -
          2 * (∫ x in Ioo (0 : ℝ) 1,
            (U 0).toState.2.2.2.1 x *
              (2 / Real.sqrt 1 * h10Deriv (U 0).toState.1 x +
                Real.sqrt 1 * h10Val (U 0).toState.2.2.1 x)) -
          1 * (∫ x in Ioo (0 : ℝ) 1,
            delayTraceOne (U 0).toState.2.2.2.2 x *
              (2 / Real.sqrt 1 * h10Deriv (U 0).toState.1 x +
                Real.sqrt 1 * h10Val (U 0).toState.2.2.1 x)) -
          (2 / Real.sqrt 1) * (∫ x in Ioo (0 : ℝ) 1,
            f (h10Val (U 0).toState.2.2.1 x) * h10Deriv (U 0).toState.1 x) -
          Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1,
            f (h10Val (U 0).toState.2.2.1 x) * h10Val (U 0).toState.2.2.1 x) +
          1 * Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1, ((U 0).toState.2.2.2.1 x) ^ 2)) :=
    (hdI₃.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd_exact.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [((isPorousElasticStrongSolution_iff f U₀ U).mp hU).2.1] at hd_eq ⊢
  dsimp only [U₀] at hd_eq ⊢
  have h0_psi : ∀ q : ℝ → ℝ, ∫ x in Ioo (0 : ℝ) 1, (0 : L2Space) x * q x = 0 := by
    intro q
    have hae : (fun x => (0 : L2Space) x * q x) =ᵐ[unitIntervalMeasure] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    change ∫ x, (0 : L2Space) x * q x ∂unitIntervalMeasure = 0
    rw [integral_congr_ae hae, integral_zero]
  have hI_le : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 ≤ 1 / 30 := by
    have h := polyH10_deriv_sq_le_one_div 10 (by norm_num)
    norm_num at h
    exact h
  have hI_le1 : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 ≤ 1 := hI_le.trans (by norm_num)
  have hS_le : ∫ x in Ioo (0 : ℝ) 1, (2 * h10Deriv φ x + 1 * h10Val φ x) ^ 2 ≤
      10 * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := coupled_sq_integral_le_of_eq φ
  have hS_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (2 * h10Deriv φ x + 1 * h10Val φ x) ^ 2 :=
    integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hcub := abs_integral_cube_mul_deriv_le φ hI_le1
  have hpow4_le : ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 4 ≤
      ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 := integral_pow4_le_of_deriv_sq_le_one φ hI_le1
  have hpow4_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (h10Val φ x) ^ 4 :=
    integral_nonneg fun x => by positivity
  rw [hd_eq, Real.sqrt_one, delayTraceOne_zero, hbr, h0_psi, integral_sq_zero_l2]
  simp only [div_one, one_mul, mul_one, mul_zero, sub_zero, add_zero]
  have hf3_eq : (fun x => f (h10Val φ x) * h10Deriv φ x) =
      fun x => (h10Val φ x) ^ 3 * h10Deriv φ x := rfl
  have hf4_eq : (fun x => f (h10Val φ x) * h10Val φ x) = fun x => (h10Val φ x) ^ 4 := by
    ext x; dsimp only [f]; ring
  rw [hf3_eq, hf4_eq]
  have hcub_bnd := abs_le.mp hcub
  linarith

/-- **Erratum `\eqref{4:13}` (Lemma 4.4, line 615)**: for any candidate Poincaré constant `c_p`,
the literal inequality omits `b / √ξ` on `δ [φ_x u_x]₀¹`. Taking `ρ = μ = 8`, `J = δ = ξ = 1`,
`b = 2` (`ρ/μ = J/δ = 1`, `b² = 4 ≤ 8 = μ ξ`), and `U₀ = (φ_n, 0, φ_n, 0, 0)` for large `n`,
exact `dI₃/dt(0)` exceeds the literal `\eqref{4:13}` RHS at `t = 0`. -/
theorem erratum_4_13_missing_boundary_scale (c_p : ℝ) :
    let _ : Fact ((0 : ℝ) < 8) := ⟨by norm_num⟩
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
    let _ : Fact ((2 : ℝ) ≠ 0) := ⟨by norm_num⟩
    let _ : Fact ((2 : ℝ) ^ 2 ≤ 8 * 1) := ⟨by norm_num⟩
    let f : ℝ → ℝ := fun x => x ^ 3
    (8 : ℝ) / 8 = 1 / 1 ∧ (1 : ℝ) * 1 < 2 ∧ (2 : ℝ) < 1 * (2 * 2 - 1) ∧
      NonlinearityGrowth f 3 2 ∧ NonlinearityPotential f ∧
      ∃ U₀ ∈ operatorDomain 8 8 1 1 1 2 2,
        ∃ U : ℝ → EnergySpace 8 8 1 1 1 2 2,
          IsPorousElasticStrongSolution (τ := 1) (μ₁ := 2) (μ₂ := 1) f U₀ U ∧
          ∀ dI₃ : ℝ, HasDerivWithinAt (fun s => functionalI3 (U s)) dI₃ (Ici 0) 0 →
            let (u, _, φ, ψ, z) := (U 0).toState
            1 * (h10DerivTrace1 φ * h10DerivTrace1 u - h10DerivTrace0 φ * h10DerivTrace0 u) -
                (3 * Real.sqrt 1 / 8) * (∫ x in Ioo (0 : ℝ) 1,
                  (2 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x) ^ 2) +
                (1 * Real.sqrt 1 + 2 ^ 2 / Real.sqrt 1) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
                (1 ^ 2 * c_p / (12 * Real.sqrt 1) + 6 * 3 ^ 2 / Real.sqrt 1) *
                  (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) +
                (1 ^ 2 / Real.sqrt 1) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
                Real.sqrt 1 * ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) < dI₃ := by
  let _ : Fact ((0 : ℝ) < 8) := ⟨by norm_num⟩
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
  let _ : Fact ((2 : ℝ) ≠ 0) := ⟨by norm_num⟩
  let _ : Fact ((2 : ℝ) ^ 2 ≤ 8 * 1) := ⟨by norm_num⟩
  set f : ℝ → ℝ := fun x => x ^ 3
  have hf := cubic_nonlinearityGrowth
  have hf_pot := cubic_nonlinearityPotential
  refine ⟨by norm_num, by norm_num, by norm_num, hf, hf_pot, ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max c_p 0 / 12 + 68)
  set n : ℕ := max 2 m
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_m : m ≤ n := le_max_right _ _
  let φ := polyH10 n (by omega)
  obtain ⟨hφH2, hbr⟩ := polyH10_isH2_and_bracket n hn2
  let U₀ : EnergySpace 8 8 1 1 1 2 2 := ⟨(φ, 0, φ, 0, 0)⟩
  have hU₀_dom : U₀ ∈ operatorDomain 8 8 1 1 1 2 2 :=
    ⟨hφH2, ⟨0, h10Val_zero⟩, hφH2, ⟨0, h10Val_zero⟩, isH1Delay_zero, delayTraceZero_zero.symm⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := 8) (μ := 8) (J := 1)
    (δ := 1) (ξ := 1) (b := 2) (η := 2) zero_lt_one zero_lt_two zero_lt_one (by norm_num)
    (by norm_num)
  obtain ⟨U, hU⟩ := exists_strongSolution_of_mem_operatorDomain zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) hf hf_pot hgen hU₀_dom
  refine ⟨U₀, hU₀_dom, U, hU, fun dI₃ hdI₃ => ?_⟩
  have hd_exact := functionalI3_hasDerivWithinAt (ρ := 8) (μ := 8) (J := 1) (δ := 1)
    (ξ := 1) (b := 2) (η := 2) (τ := 1) (μ₁ := 2) (μ₂ := 1) (f := f)
    (by norm_num) (show Continuous f from continuous_pow 3) hU le_rfl
  have hd_eq :
      dI₃ =
        ((2 * 1 / Real.sqrt 1) *
            (h10DerivTrace1 (U 0).toState.1 * h10DerivTrace1 (U 0).toState.2.2.1 -
              h10DerivTrace0 (U 0).toState.1 * h10DerivTrace0 (U 0).toState.2.2.1) -
          (1 / Real.sqrt 1) * (1 - 2 ^ 2 / 8) *
            (∫ x in Ioo (0 : ℝ) 1, (h10Deriv (U 0).toState.2.2.1 x) ^ 2) -
          Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1,
            (2 / Real.sqrt 1 * h10Deriv (U 0).toState.1 x +
              Real.sqrt 1 * h10Val (U 0).toState.2.2.1 x) ^ 2) -
          2 * (∫ x in Ioo (0 : ℝ) 1,
            (U 0).toState.2.2.2.1 x *
              (2 / Real.sqrt 1 * h10Deriv (U 0).toState.1 x +
                Real.sqrt 1 * h10Val (U 0).toState.2.2.1 x)) -
          1 * (∫ x in Ioo (0 : ℝ) 1,
            delayTraceOne (U 0).toState.2.2.2.2 x *
              (2 / Real.sqrt 1 * h10Deriv (U 0).toState.1 x +
                Real.sqrt 1 * h10Val (U 0).toState.2.2.1 x)) -
          (2 / Real.sqrt 1) * (∫ x in Ioo (0 : ℝ) 1,
            f (h10Val (U 0).toState.2.2.1 x) * h10Deriv (U 0).toState.1 x) -
          Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1,
            f (h10Val (U 0).toState.2.2.1 x) * h10Val (U 0).toState.2.2.1 x) +
          1 * Real.sqrt 1 * (∫ x in Ioo (0 : ℝ) 1, ((U 0).toState.2.2.2.1 x) ^ 2)) :=
    (hdI₃.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hd_exact.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [((isPorousElasticStrongSolution_iff f U₀ U).mp hU).2.1] at hd_eq ⊢
  dsimp only [U₀] at hd_eq ⊢
  have h0_psi : ∀ q : ℝ → ℝ, ∫ x in Ioo (0 : ℝ) 1, (0 : L2Space) x * q x = 0 := by
    intro q
    have hae : (fun x => (0 : L2Space) x * q x) =ᵐ[unitIntervalMeasure] fun _ => (0 : ℝ) := by
      filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    change ∫ x, (0 : L2Space) x * q x ∂unitIntervalMeasure = 0
    rw [integral_congr_ae hae, integral_zero]
  have hI_le : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 ≤ 1 / (3 * (n : ℝ)) :=
    polyH10_deriv_sq_le_one_div n hn2
  have hI_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 :=
    integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hI_le1 : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 ≤ 1 := by
    have hn_r : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn2
    have : 1 / (3 * (n : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact hI_le.trans this
  have hS_le := coupled_sq_integral_le_of_eq φ
  have hS_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (2 * h10Deriv φ x + 1 * h10Val φ x) ^ 2 :=
    integral_nonneg (μ := unitIntervalMeasure) fun _ => sq_nonneg _
  have hcub := abs_integral_cube_mul_deriv_le φ hI_le1
  have hpow4_le := integral_pow4_le_of_deriv_sq_le_one φ hI_le1
  have hpot_nn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) :=
    integral_nonneg fun x => ((nonlinearityPotential_iff f).mp hf_pot _).1
  rw [hd_eq, Real.sqrt_one, delayTraceOne_zero, hbr, h0_psi, integral_sq_zero_l2]
  simp only [div_one, one_mul, mul_one, mul_zero, one_pow, add_zero, sub_zero]
  simp only [one_mul] at hS_le hS_nn
  have hf3_eq : (fun x => f (h10Val φ x) * h10Deriv φ x) =
      fun x => (h10Val φ x) ^ 3 * h10Deriv φ x := rfl
  have hf4_eq : (fun x => f (h10Val φ x) * h10Val φ x) = fun x => (h10Val φ x) ^ 4 := by
    ext x; dsimp only [f]; ring
  rw [hf3_eq, hf4_eq]
  have hcub_bnd := abs_le.mp hcub
  set I := ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2
  have hcp_le : c_p ≤ max c_p 0 := le_max_left _ _
  have hRHS_bd :
      1 + (c_p / 12 + 54) * I - ∫ x in Ioo (0 : ℝ) 1, nonlinearityPotential f (h10Val φ x) ≤
        1 + (max c_p 0 / 12 + 54) * I := by
    have hmul : (c_p / 12 + 54) * I ≤ (max c_p 0 / 12 + 54) * I :=
      mul_le_mul_of_nonneg_right (by linarith) hI_nn
    linarith
  have hbound : (max c_p 0 / 12 + 68) * I < 1 := by
    have hlt : max c_p 0 / 12 + 68 < 3 * (n : ℝ) := by
      have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hn_m
      have hn_pos : (0 : ℝ) < n := by positivity
      linarith
    have hprod : (max c_p 0 / 12 + 68) * (1 / (3 * (n : ℝ))) < 1 := by
      rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]
      exact hlt
    exact (mul_le_mul_of_nonneg_left hI_le (by positivity)).trans_lt hprod
  linarith

/-- **Erratum `\eqref{4:18}` (Lemma 4.4, line 669)**: omitting `‖φ_x‖^{2θ}` in the `6 k₀² / √ξ`
coefficient makes literal `\eqref{4:18}` false for cubic `f(x) = x³` at large amplitude `R`, since
the LHS grows like `R⁴` while the RHS is quadratic in `R`. -/
theorem erratum_4_18_missing_energy_growth (c_p : ℝ) :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
    let _ : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
    let _ : Fact ((1 : ℝ) ^ 2 ≤ 1 * 1) := ⟨by norm_num⟩
    let f : ℝ → ℝ := fun x => x ^ 3
    (1 : ℝ) / 1 = 1 / 1 ∧ (1 : ℝ) * 1 < 2 ∧ (2 : ℝ) < 1 * (2 * 2 - 1) ∧
      NonlinearityGrowth f 3 2 ∧ NonlinearityPotential f ∧
      ∃ U₀ ∈ operatorDomain 1 1 1 1 1 1 2,
        ∃ U : ℝ → EnergySpace 1 1 1 1 1 1 2,
          IsPorousElasticStrongSolution (τ := 1) (μ₁ := 2) (μ₂ := 1) f U₀ U ∧
          let (u, _, φ, _, _) := (U 0).toState
          (Real.sqrt 1 / 8) * (∫ x in Ioo (0 : ℝ) 1,
              (1 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x) ^ 2) +
            (1 ^ 2 * c_p / (12 * Real.sqrt 1) + 6 * 3 ^ 2 / Real.sqrt 1) *
              (∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2) <
          -(1 / Real.sqrt 1) * ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
  let _ : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  let _ : Fact ((1 : ℝ) ^ 2 ≤ 1 * 1) := ⟨by norm_num⟩
  set f : ℝ → ℝ := fun x => x ^ 3
  have hf := cubic_nonlinearityGrowth
  have hf_pot := cubic_nonlinearityPotential
  refine ⟨rfl, by norm_num, by norm_num, hf, hf_pot, ?_⟩
  set C : ℝ := 1 / 288 + (c_p / 12 + 54) / 3
  set R : ℝ := max 1 (2520 * max C 0 + 1)
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  let φ₁ := polyH10 1 le_rfl
  let w₁ := ellipticMultiplierW 1 1 (h10Val φ₁)
  let φ := R • φ₁
  let u := R • w₁
  have hφH2 : IsH2Dirichlet φ :=
    isH2Dirichlet_smul R (polyH10_isH2 1 le_rfl)
  have huH2 : IsH2Dirichlet u := isH2Dirichlet_smul R (ellipticMultiplierW_isH2 1 1 φ₁).1
  let U₀ : EnergySpace 1 1 1 1 1 1 2 := ⟨(u, 0, φ, 0, 0)⟩
  have hU₀_dom : U₀ ∈ operatorDomain 1 1 1 1 1 1 2 :=
    ⟨huH2, ⟨0, h10Val_zero⟩, hφH2, ⟨0, h10Val_zero⟩, isH1Delay_zero, delayTraceZero_zero.symm⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := 1) (μ := 1) (J := 1)
    (δ := 1) (ξ := 1) (b := 1) (η := 2) zero_lt_one zero_lt_two zero_lt_one (by norm_num)
    (by norm_num)
  obtain ⟨U, hU⟩ := exists_strongSolution_of_mem_operatorDomain zero_lt_one zero_lt_one
    (by norm_num) (by norm_num) hf hf_pot hgen hU₀_dom
  refine ⟨U₀, hU₀_dom, U, hU, ?_⟩
  rw [((isPorousElasticStrongSolution_iff f U₀ U).mp hU).2.1]
  dsimp only
  have hw₁_ae : h10Deriv w₁ =ᵐ[unitIntervalMeasure] fun x => 1 / 6 - h10Val φ₁ x := by
    have hd_w := h10Deriv_ellipticMultiplierW 1 1 (h10Val φ₁)
    filter_upwards [Lp.coeFn_smul (1 / 1 : ℝ) (constUnitL2 (∫ x in Ioo (0 : ℝ) 1, h10Val φ₁ x) -
        h10Val φ₁),
      Lp.coeFn_sub (constUnitL2 (∫ x in Ioo (0 : ℝ) 1, h10Val φ₁ x)) (h10Val φ₁),
      constUnitL2_ae_eq (∫ x in Ioo (0 : ℝ) 1, h10Val φ₁ x)] with x a1 a2 a3
    rw [show w₁ = ellipticMultiplierW 1 1 (h10Val φ₁) from rfl, hd_w, a1, Pi.smul_apply,
      smul_eq_mul, a2, Pi.sub_apply, a3, show φ₁ = polyH10 1 le_rfl from rfl,
      integral_polyH10_one]
    ring
  have hS_sq : ∫ x in Ioo (0 : ℝ) 1,
      (1 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x) ^ 2 = R ^ 2 / 36 := by
    have hae : (fun x => (1 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x) ^ 2) =ᵐ[
        unitIntervalMeasure] fun _ => (R / 6) ^ 2 := by
      filter_upwards [Lp.coeFn_smul R (h10Deriv w₁), Lp.coeFn_smul R (h10Val φ₁), hw₁_ae] with
        x h1 h2 h3
      change (1 / Real.sqrt 1 * h10Deriv (R • w₁) x + Real.sqrt 1 * h10Val (R • φ₁) x) ^ 2 = _
      rw [h10Deriv_smul, h10Val_smul, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, h3, Real.sqrt_one]
      ring
    change ∫ x, (1 / Real.sqrt 1 * h10Deriv u x + Real.sqrt 1 * h10Val φ x) ^ 2
      ∂unitIntervalMeasure = R ^ 2 / 36
    rw [integral_congr_ae hae, integral_const, unitIntervalMeasure_real_univ, one_smul]
    ring
  have hder_sq : ∫ x in Ioo (0 : ℝ) 1, (h10Deriv φ x) ^ 2 = R ^ 2 / 3 := by
    have hae : (fun x => (h10Deriv φ x) ^ 2) =ᵐ[unitIntervalMeasure]
        fun x => R ^ 2 * (h10Deriv φ₁ x) ^ 2 := by
      filter_upwards [Lp.coeFn_smul R (h10Deriv φ₁)] with x hx
      change (h10Deriv (R • φ₁) x) ^ 2 = _
      rw [h10Deriv_smul, hx, Pi.smul_apply, smul_eq_mul]
      ring
    change ∫ x, (h10Deriv φ x) ^ 2 ∂unitIntervalMeasure = R ^ 2 / 3
    rw [integral_congr_ae hae, integral_const_mul]
    have h1 := integral_polyH10_deriv_sq 1 le_rfl
    norm_num at h1
    change R ^ 2 * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv (polyH10 1 le_rfl) x) ^ 2) = R ^ 2 / 3
    rw [h1]
    ring
  have hf_ux : -(1 / Real.sqrt 1) * ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x =
      R ^ 4 / 2520 := by
    have hae : (fun x => f (h10Val φ x) * h10Deriv u x) =ᵐ[unitIntervalMeasure]
        fun x => R ^ 4 * ((1 / 6) * (h10Val φ₁ x) ^ 3 - (h10Val φ₁ x) ^ 4) := by
      filter_upwards [Lp.coeFn_smul R (h10Val φ₁), Lp.coeFn_smul R (h10Deriv w₁), hw₁_ae] with
        x h1 h2 h3
      dsimp only [f]
      change (h10Val (R • φ₁) x) ^ 3 * h10Deriv (R • w₁) x = _
      rw [h10Val_smul, h10Deriv_smul, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, h3]
      ring
    have hint3 : Integrable (fun x => (1 / 6 : ℝ) * (h10Val φ₁ x) ^ 3) unitIntervalMeasure := by
      have hae3 : ∀ᵐ x ∂unitIntervalMeasure, ‖(h10Val φ₁ x) ^ 3‖ ≤ ‖h10Deriv φ₁‖ ^ 3 := by
        filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ₁] with x hx
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 3
      have hm : MemLp (fun x => (h10Val φ₁ x) ^ 3) 2 unitIntervalMeasure :=
        MemLp.of_bound ((Lp.aestronglyMeasurable (h10Val φ₁)).pow 3) (‖h10Deriv φ₁‖ ^ 3) hae3
      exact (hm.integrable one_le_two).const_mul _
    have hint4 : Integrable (fun x => (h10Val φ₁ x) ^ 4) unitIntervalMeasure := by
      have hae4 : ∀ᵐ x ∂unitIntervalMeasure, ‖(h10Val φ₁ x) ^ 4‖ ≤ ‖h10Deriv φ₁‖ ^ 4 := by
        filter_upwards [ae_abs_h10Val_le_norm_h10Deriv φ₁] with x hx
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hx 4
      have hm : MemLp (fun x => (h10Val φ₁ x) ^ 4) 2 unitIntervalMeasure :=
        MemLp.of_bound ((Lp.aestronglyMeasurable (h10Val φ₁)).pow 4) (‖h10Deriv φ₁‖ ^ 4) hae4
      exact hm.integrable one_le_two
    have hint : ∫ x in Ioo (0 : ℝ) 1, f (h10Val φ x) * h10Deriv u x = -R ^ 4 / 2520 := by
      change ∫ x, f (h10Val φ x) * h10Deriv u x ∂unitIntervalMeasure = -R ^ 4 / 2520
      rw [integral_congr_ae hae, integral_const_mul, integral_sub hint3 hint4, integral_const_mul]
      change R ^ 4 * ((1 / 6) * (∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 3) -
        ∫ x in Ioo (0 : ℝ) 1, (h10Val (polyH10 1 le_rfl) x) ^ 4) = -R ^ 4 / 2520
      rw [integral_polyH10_one_cube, integral_polyH10_one_pow4]
      ring
    rw [hint, Real.sqrt_one]
    ring
  rw [hS_sq, hder_sq, hf_ux, Real.sqrt_one]
  have hRHS_eq : (1 / 8) * (R ^ 2 / 36) + (1 ^ 2 * c_p / (12 * 1) + 6 * 3 ^ 2 / 1) * (R ^ 2 / 3) =
      C * R ^ 2 := by
    dsimp only [C]; ring
  rw [hRHS_eq]
  have hC_lt : 2520 * C < R := by
    have h1 : 2520 * C ≤ 2520 * max C 0 := by gcongr; exact le_max_left _ _
    have h2 : 2520 * max C 0 + 1 ≤ R := le_max_right _ _
    linarith
  have hR2 : R ≤ R ^ 2 := by nlinarith
  have hgt : 2520 * C < R ^ 2 := lt_of_lt_of_le hC_lt hR2
  have hdiff : 0 < R ^ 2 / 2520 * (R ^ 2 - 2520 * C) := mul_pos (by positivity) (by linarith)
  linarith

/-! ### Section 4: Counterexamples to `\eqref{4:30}` and `\eqref{4:43}` -/

/-- **Erratum `\eqref{4:30}` (Lemma 4.6, line 742)**: the literal delay-boundary exponent
`-e^{2τ} / τ` violates `dI₄/dt(0)` for every valid parameter tuple
`(ρ, μ, J, δ, ξ, b, η, τ, μ₁, μ₂)` and every admissible nonlinearity `f` (the exact coefficient is
`-e^{-2τ} / τ`). -/
theorem erratum_4_30_wrong_exp_sign {ρ μ J δ ξ b η τ μ₁ μ₂ k₀ θ : ℝ} {f : ℝ → ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂))
    (hf : NonlinearityGrowth f k₀ θ) (hf_pot : NonlinearityPotential f) :
    ∃ U₀ ∈ operatorDomain ρ μ J δ ξ b η,
      ∃ U : ℝ → EnergySpace ρ μ J δ ξ b η,
        IsPorousElasticStrongSolution (τ := τ) (μ₁ := μ₁) (μ₂ := μ₂) f U₀ U ∧
        ¬ HasDerivWithinAt (fun s => functionalI4 τ (U s))
          (-2 * functionalI4 τ (U 0) -
            (Real.exp (2 * τ) / τ) *
              (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne (U 0).toState.2.2.2.2 x) ^ 2) +
            (1 / τ) * (∫ x in Ioo (0 : ℝ) 1, ((U 0).toState.2.2.2.1 x) ^ 2))
          (Ici 0) 0 := by
  let zy : L2SquareSpace := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
  obtain ⟨z₁, hz₁_H1, _, hz₁_tr0, _, hz₁_tr1⟩ := exists_delay_primitive_of_l2 0 zy
  have hae_zy : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, zy (x, y) = 1 :=
    Measure.ae_ae_of_ae_prod ((memLp_const (1 : ℝ)).coeFn_toLp (μ := unitSquareMeasure))
  have htr1_eq : delayTraceOne z₁ = constUnitL2 1 := by
    ext
    filter_upwards [hz₁_tr1, hae_zy, Lp.coeFn_zero ℝ 2 unitIntervalMeasure,
      constUnitL2_ae_eq 1] with x hzx hzyx hx0 h1
    have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), zy (x, s) = 1 := by
      rw [← restrict_Ioo_eq_restrict_Ioc]; exact hzyx
    have h_uIoc : ∀ᵐ s, s ∈ uIoc (0 : ℝ) 1 → zy (x, s) = 1 := by
      rw [uIoc_of_le zero_le_one]
      exact (ae_restrict_iff' measurableSet_Ioc).mp h_ioc
    have hint : ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s) = 1 := by
      rw [intervalIntegral.integral_congr_ae h_uIoc]
      simp
    rw [hzx, hx0, Pi.zero_apply, zero_add, hint, h1]
  let U₀ : EnergySpace ρ μ J δ ξ b η := ⟨(0, 0, 0, 0, z₁)⟩
  have hU₀_dom : U₀ ∈ operatorDomain ρ μ J δ ξ b η :=
    ⟨isH2Dirichlet_zero, ⟨0, h10Val_zero⟩, isH2Dirichlet_zero, ⟨0, h10Val_zero⟩,
      hz₁_H1, hz₁_tr0.symm⟩
  obtain ⟨S, hgen⟩ := exists_contractionSemigroup_porousElastic (ρ := ρ) (μ := μ) (J := J)
    (δ := δ) (ξ := ξ) (b := b) (η := η) hτ hμ₁ hμ₂ hη_lo hη_hi
  obtain ⟨U, hU⟩ := exists_strongSolution_of_mem_operatorDomain hτ hμ₂ hη_lo hη_hi hf hf_pot
    hgen hU₀_dom
  refine ⟨U₀, hU₀_dom, U, hU, fun hfalse => ?_⟩
  have hexact := functionalI4_hasDerivWithinAt hτ hU le_rfl
  have heq :
      (-2 * functionalI4 τ (U 0) -
          (Real.exp (2 * τ) / τ) *
            (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne (U 0).toState.2.2.2.2 x) ^ 2) +
          (1 / τ) * (∫ x in Ioo (0 : ℝ) 1, ((U 0).toState.2.2.2.1 x) ^ 2)) =
        (-2 * functionalI4 τ (U 0) -
          (Real.exp (-2 * τ) / τ) *
            (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne (U 0).toState.2.2.2.2 x) ^ 2) +
          (1 / τ) * (∫ x in Ioo (0 : ℝ) 1, ((U 0).toState.2.2.2.1 x) ^ 2)) :=
    (hfalse.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
      (hexact.derivWithin (uniqueDiffWithinAt_Ici 0))
  rw [((isPorousElasticStrongSolution_iff f U₀ U).mp hU).2.1] at heq
  have hz1_int : ∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z₁ x) ^ 2 = 1 := by
    have hae : (fun x => (delayTraceOne z₁ x) ^ 2) =ᵐ[unitIntervalMeasure] fun _ => (1 : ℝ) := by
      rw [htr1_eq]
      filter_upwards [constUnitL2_ae_eq 1] with x hx
      rw [hx]; norm_num
    change ∫ x, (delayTraceOne z₁ x) ^ 2 ∂unitIntervalMeasure = 1
    rw [integral_congr_ae hae, integral_const, unitIntervalMeasure_real_univ, one_smul]
  rw [hz1_int, integral_sq_zero_l2, mul_one, mul_zero, add_zero] at heq
  have hexp_eq : Real.exp (2 * τ) = Real.exp (-2 * τ) := by
    have hsub : Real.exp (2 * τ) / τ = Real.exp (-2 * τ) / τ := by linarith
    exact (div_left_inj₀ hτ.ne').mp hsub
  have h2t : 2 * τ = -2 * τ := Real.exp_injective hexp_eq
  linarith

/-- **Erratum `\eqref{4:43}` (line 893)**: the literal conclusion
`E(t) ≤ -(γ₂ / γ₁) E(0) e^{-(β₂ / γ₂) t}` fails at `t = 0` for any trajectory `U` with
`U 0 = U₀` and `0 < E(U₀)` whenever `0 < γ₁` and `0 < γ₂`. -/
theorem erratum_4_43_spurious_minus_sign {ρ μ J δ ξ b η : ℝ} {f : ℝ → ℝ}
    {U₀ : EnergySpace ρ μ J δ ξ b η} {U : ℝ → EnergySpace ρ μ J δ ξ b η}
    {γ₁ γ₂ β₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hU0 : U 0 = U₀)
    (hE₀ : 0 < porousElasticEnergy ρ μ J δ ξ b η f U₀) :
    ¬ (∀ t : ℝ, 0 ≤ t →
      porousElasticEnergy ρ μ J δ ξ b η f (U t) ≤
        -(γ₂ / γ₁) * porousElasticEnergy ρ μ J δ ξ b η f U₀ * Real.exp (-(β₂ / γ₂) * t)) := by
  intro h
  have h0 := h 0 le_rfl
  rw [hU0, mul_zero, Real.exp_zero, mul_one] at h0
  have hneg : -(γ₂ / γ₁) * porousElasticEnergy ρ μ J δ ξ b η f U₀ < 0 := by
    have hratio : 0 < γ₂ / γ₁ := div_pos hγ₂ hγ₁
    nlinarith
  linarith

/-- Concrete strong-solution counterexample to the literal negative bound `\eqref{4:43}` using
the admissible witness from `nonempty_admissible_porousElastic_witness`. -/
theorem erratum_4_43_spurious_minus_sign_witness :
    let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
    let _ : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
    let _ : Fact ((1 : ℝ) ^ 2 ≤ 1 * 1) := ⟨by norm_num⟩
    ∃ (U₀ : EnergySpace 1 1 1 1 1 1 2) (U : ℝ → EnergySpace 1 1 1 1 1 1 2),
      let f : ℝ → ℝ := fun x => x ^ 3
      IsPorousElasticStrongSolution (τ := 1) (μ₁ := 2) (μ₂ := 1) f U₀ U ∧
      0 < porousElasticEnergy 1 1 1 1 1 1 2 f U₀ ∧
      ∀ {γ₁ γ₂ β₂ : ℝ}, 0 < γ₁ → 0 < γ₂ →
        ¬ (∀ t : ℝ, 0 ≤ t →
          porousElasticEnergy 1 1 1 1 1 1 2 f (U t) ≤
            -(γ₂ / γ₁) * porousElasticEnergy 1 1 1 1 1 1 2 f U₀ * Real.exp (-(β₂ / γ₂) * t)) := by
  let _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let _ : Fact ((0 : ℝ) < 2) := ⟨zero_lt_two⟩
  let _ : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩
  let _ : Fact ((1 : ℝ) ^ 2 ≤ 1 * 1) := ⟨by norm_num⟩
  obtain ⟨U₀, _, U, _, _, hE₀, _, _, _, hU_str, _, _⟩ :=
    nonempty_admissible_porousElastic_witness
  refine ⟨U₀, U, hU_str, hE₀, fun hγ₁ hγ₂ => ?_⟩
  exact erratum_4_43_spurious_minus_sign hγ₁ hγ₂
    ((isPorousElasticStrongSolution_iff _ _ _).mp hU_str).2.1 hE₀

end Papers.arxiv_2212_03585

end
