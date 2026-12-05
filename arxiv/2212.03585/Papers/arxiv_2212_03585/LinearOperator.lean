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

public import Papers.arxiv_2212_03585.DelaySpace
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Linear Porous-Elastic Operator `𝒜` and Dissipativity

This module defines the domain `D(𝒜)` (`\eqref{3:2}`) and the unbounded linear operator
`𝒜 : ℋ →ₗ.[ℝ] ℋ` (`\eqref{3:1a}`) for the 1D porous-elastic system with time delay, proves
integration-by-parts identities on `H¹₀(0, 1)` and `H²(0, 1) ∩ H¹₀(0, 1)`, and proves the
dissipativity identity and inequality (`\eqref{3:20}`) under `\eqref{3:4}`.

## Main declarations

* `h10_ibp_first`, `h10_ibp_symm`, `h10Val_injective`, `denseRange_h10Val`: integration by
  parts, injectivity, and dense embedding of `H¹₀(0, 1)` into `L²(0, 1)`.
* `IsH2Dirichlet`, `weakSecondDeriv`: characterization of `H²(0, 1) ∩ H¹₀(0, 1)` and weak second
  derivative `u_xx ∈ L²(0, 1)`.
* `operatorDomain`: the domain `D(𝒜)` from `\eqref{3:2}` as a submodule of `ℋ`.
* `porousElasticOperator`: the linear operator `𝒜 : ℋ →ₗ.[ℝ] ℋ` from `\eqref{3:1a}`.
* `inner_porousElasticOperator_self_eq`, `isDissipative_porousElasticOperator`: dissipativity
  identity and inequality from Lemma 3.1 (`\eqref{3:20}`).

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2: `\eqref{3:1a}`, `\eqref{3:2}`, `\eqref{3:4}`.
  - Section 3: Lemma 3.1 (`\label{L:3:1}`), dissipativity `\eqref{3:20}`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Real

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalL : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

/-! ### Section 1: Integration by parts and density on `H¹₀(0, 1)` -/

/-- **Integration by parts on `H¹₀(0, 1)`**: for `u, v ∈ H¹₀(0, 1)`,
`∫₀¹ u(x) v_x(x) dx = - ∫₀¹ u_x(x) v(x) dx`. -/
theorem h10_ibp_first (u v : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Deriv v x =
      - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val v x := by
  let uW : TauCeti.W1p volume unitIntervalOpen 2 := u.1
  let vW : TauCeti.W1p volume unitIntervalOpen 2 := v.1
  have hu0 : TauCeti.W1p.intervalTraceL zero_lt_one uW = (0, 0) :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one uW).mp u.2
  have hv0 : TauCeti.W1p.intervalTraceL zero_lt_one vW = (0, 0) :=
    (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by norm_num) zero_lt_one vW).mp v.2
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one uW vW
  rw [hu0, hv0] at hibp
  simp only [zero_mul, sub_self, zero_sub] at hibp
  have haeL : (fun x => h10Val u x * h10Deriv v x) =ᵐ[unitIntervalMeasure]
      fun x => TauCeti.W1p.intervalRepresentativeL zero_lt_one uW (projIcc 0 1 zero_le_one x) *
        TauCeti.W1p.gradient vW x := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one uW] with x hx
    exact congrArg (· * TauCeti.W1p.gradient vW x) hx
  have haeR : (fun x => h10Deriv u x * h10Val v x) =ᵐ[unitIntervalMeasure]
      fun x => TauCeti.W1p.gradient uW x *
        TauCeti.W1p.intervalRepresentativeL zero_lt_one vW (projIcc 0 1 zero_le_one x) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one vW] with x hx
    exact congrArg (TauCeti.W1p.gradient uW x * ·) hx
  calc ∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Deriv v x
      = ∫ x in Ioo (0 : ℝ) 1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one uW (projIcc 0 1 zero_le_one x) *
            TauCeti.W1p.gradient vW x := integral_congr_ae haeL
    _ = ∫ x in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one uW (projIcc 0 1 zero_le_one x) *
            TauCeti.W1p.gradient vW x := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = - ∫ x in (0 : ℝ)..1,
          TauCeti.W1p.gradient uW x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one vW (projIcc 0 1 zero_le_one x) := hibp
    _ = - ∫ x in Ioo (0 : ℝ) 1,
          TauCeti.W1p.gradient uW x *
            TauCeti.W1p.intervalRepresentativeL zero_lt_one vW (projIcc 0 1 zero_le_one x) := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    _ = - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val v x :=
          congrArg Neg.neg (integral_congr_ae haeR).symm

/-- Symmetric form of integration by parts:
`∫₀¹ (u_x v + v_x u) dx = 0` for `u, v ∈ H¹₀(0, 1)`. -/
theorem h10_ibp_symm (u v : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x * h10Val v x + h10Deriv v x * h10Val u x) = 0 := by
  have hint1 : Integrable (fun x => h10Deriv u x * h10Val v x) unitIntervalMeasure :=
    (Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Val v))
  have hint2 : Integrable (fun x => h10Deriv v x * h10Val u x) unitIntervalMeasure :=
    (Lp.memLp (h10Deriv v)).integrable_mul (Lp.memLp (h10Val u))
  change ∫ x, (h10Deriv u x * h10Val v x + h10Deriv v x * h10Val u x) ∂unitIntervalMeasure = 0
  rw [integral_add hint1 hint2]
  have hcomm : (∫ x, h10Deriv v x * h10Val u x ∂unitIntervalMeasure) =
      ∫ x in Ioo (0 : ℝ) 1, h10Val u x * h10Deriv v x := by
    refine integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  rw [hcomm, h10_ibp_first u v]
  change (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val v x) +
    -(∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Val v x) = 0
  ring

/-- Injectivity of the embedding `H¹₀(0, 1) ↪ L²(0, 1)`. -/
theorem h10Val_injective : Function.Injective h10Val := by
  intro u v huv
  have hsub : h10Val (u - v) = 0 := by rw [h10Val_sub, huv, sub_self]
  have h0 : u - v = 0 := by
    apply h10_ext
    · rw [hsub, h10Val_zero]
    have hftc := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule (u - v).2
    have h0ae : h10Val (u - v) =ᵐ[unitIntervalMeasure] fun _ => (0 : ℝ) := by
      rw [hsub]
      filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
      rw [hx, Pi.zero_apply]
    have hgrad_int : ∀ y ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..y, h10Deriv (u - v) s = 0 := by
      have hint_d : IntegrableOn (h10Deriv (u - v)) (Ioo (0 : ℝ) 1) :=
        (Lp.memLp (h10Deriv (u - v))).integrable (by norm_num)
      have hcont : ContinuousOn (fun y => ∫ s in (0 : ℝ)..y, h10Deriv (u - v) s) (Icc 0 1) := by
        simpa using TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
          hint_d (left_mem_Icc.2 zero_le_one)
      have hae0 : (fun y => ∫ s in (0 : ℝ)..y, h10Deriv (u - v) s) =ᵐ[unitIntervalMeasure]
          fun _ => (0 : ℝ) := by
        filter_upwards [hftc, h0ae] with y h1 h2
        exact h1.symm.trans h2
      intro y hy
      by_contra hne
      have hnhds : {t ∈ Icc (0 : ℝ) 1 | ∫ s in (0 : ℝ)..t, h10Deriv (u - v) s ≠ 0} ∈
          nhdsWithin y (Icc 0 1) :=
        Filter.inter_mem self_mem_nhdsWithin
          ((hcont.continuousWithinAt hy).preimage_mem_nhdsWithin (isOpen_ne.mem_nhds hne))
      obtain ⟨U, hUopen, hyU, hUsub⟩ := mem_nhdsWithin.mp hnhds
      have hopen2 : IsOpen (U ∩ Ioo (0 : ℝ) 1) := hUopen.inter isOpen_Ioo
      have hne2 : (U ∩ Ioo (0 : ℝ) 1).Nonempty := by
        rw [Metric.isOpen_iff] at hUopen
        obtain ⟨r, hr, hball⟩ := hUopen y hyU
        by_cases hy0 : y = 0
        · refine ⟨min (1 / 2) (r / 2), hball ?_, ?_⟩
          · rw [Metric.mem_ball, hy0, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
            linarith [min_le_right (1 / 2 : ℝ) (r / 2)]
          · exact ⟨by positivity, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
        · by_cases hy1 : y = 1
          · refine ⟨max (1 / 2) (1 - r / 2), hball ?_, ?_⟩
            · rw [Metric.mem_ball, hy1, Real.dist_eq]
              have hle : 1 - r / 2 ≤ max (1 / 2) (1 - r / 2) := le_max_right _ _
              have hle1 : max (1 / 2) (1 - r / 2) ≤ 1 :=
                max_le (by norm_num) (by linarith)
              rw [abs_of_nonpos (by linarith), neg_sub]
              linarith
            · exact ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
                max_lt (by norm_num) (by linarith)⟩
          · refine ⟨y, hball (Metric.mem_ball_self hr), ?_⟩
            exact ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩
      have hpos : 0 < unitIntervalMeasure (U ∩ Ioo (0 : ℝ) 1) := by
        rw [unitIntervalMeasure_def, Measure.restrict_apply hopen2.measurableSet,
          inter_eq_left.mpr inter_subset_right]
        exact hopen2.measure_pos volume hne2
      have hzero : unitIntervalMeasure (U ∩ Ioo (0 : ℝ) 1) = 0 := by
        refine measure_mono_null (fun t ht => ?_) hae0
        have hmem := hUsub ⟨ht.1, Ioo_subset_Icc_self ht.2⟩
        exact fun heq => hmem.2 heq
      exact hpos.ne' hzero
    have hsin : ∀ k : ℕ, 0 < k →
        ∫ t in (0 : ℝ)..1, h10Deriv (u - v) t * Real.sin (k * π * (t - 0) / (1 - 0)) = 0 := by
      intro k _
      have hint_d : IntervalIntegrable (h10Deriv (u - v)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact (Lp.memLp (h10Deriv (u - v))).integrable (by norm_num)
      let φ : ℝ → ℝ := fun t => Real.sin (k * π * t)
      have hφ : ContDiff ℝ 1 φ := by
        unfold φ; fun_prop
      have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
        zero_le_one hφ hint_d
      have hlhs : ∫ t in (0 : ℝ)..1, deriv φ t • ∫ s in (0 : ℝ)..t, h10Deriv (u - v) s = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        rw [uIcc_of_le zero_le_one] at ht
        rw [hgrad_int t ht, smul_zero]
      have hφ1 : φ 1 = 0 := by
        simp [φ, Real.sin_nat_mul_pi]
      rw [hlhs, hφ1, zero_smul, zero_sub] at hibp
      have hibp' : ∫ t in (0 : ℝ)..1, φ t • h10Deriv (u - v) t = 0 := neg_eq_zero.mp hibp.symm
      refine (intervalIntegral.integral_congr fun t _ => ?_).trans hibp'
      simp [φ, smul_eq_mul, mul_comm]
    have hint_ioc : IntegrableOn (h10Deriv (u - v) : ℝ → ℝ) (Ioc 0 1) volume := by
      rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
      exact (Lp.memLp (h10Deriv (u - v))).integrable (by norm_num)
    have hae_ioc := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hint_ioc hsin
    ext
    have hae_ioo : (h10Deriv (u - v) : ℝ → ℝ) =ᵐ[unitIntervalMeasure] 0 := by
      change (h10Deriv (u - v) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] 0
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact hae_ioc
    have h0_ae : (h10Deriv 0 : ℝ → ℝ) =ᵐ[unitIntervalMeasure] 0 := by
      rw [h10Deriv_zero]
      exact Lp.coeFn_zero ℝ 2 unitIntervalMeasure
    filter_upwards [hae_ioo, h0_ae] with x h1 h2
    exact (h1.trans (Pi.zero_apply x)).trans (h2.trans (Pi.zero_apply x)).symm
  exact sub_eq_zero.mp h0

/-- `H¹₀(0, 1)` embeds densely into `L²(0, 1)`. -/
theorem denseRange_h10Val : DenseRange h10Val := by
  have h : h10Val = ⇑(TauCeti.W1p0.valueL (mu := volume) (Omega := unitIntervalOpen) (p := 2)) := by
    funext u
    exact (TauCeti.W1p0.valueL_apply u).symm
  rw [h]
  exact TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := unitIntervalOpen)

/-- Fundamental lemma on `H¹₀(0, 1)`: if `d ∈ L²(0, 1)` satisfies `∫₀¹ d(x) φ(x) dx = 0` for all
`φ ∈ H¹₀(0, 1)`, then `d = 0`. -/
theorem l2_eq_zero_of_forall_h10_integral_eq_zero {d : L2Space}
    (hd : ∀ φ : H10Space, ∫ x in Ioo (0 : ℝ) 1, d x * h10Val φ x = 0) : d = 0 := by
  have horth : ∀ φ : H10Space, ⟪d, h10Val φ⟫_ℝ = 0 := by
    intro φ
    rw [L2.inner_def]
    have hcomm : (∫ x, ⟪d x, h10Val φ x⟫_ℝ ∂unitIntervalMeasure) =
        ∫ x in Ioo (0 : ℝ) 1, d x * h10Val φ x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hcomm, hd φ]
  have hall : ∀ w : L2Space, ⟪d, w⟫_ℝ = 0 := by
    have hcont : Continuous (fun w : L2Space => ⟪d, w⟫_ℝ) := continuous_const.inner continuous_id
    have hclosed : IsClosed {w : L2Space | ⟪d, w⟫_ℝ = 0} := isClosed_eq hcont continuous_const
    intro w
    have hmem : w ∈ closure (range h10Val) := denseRange_h10Val w
    exact closure_minimal (range_subset_iff.mpr horth) hclosed hmem
  exact inner_self_eq_zero.mp (hall d)

/-- Unique `H¹₀(0, 1)` preimage of `v ∈ L²(0, 1)` when `∃ vH : H10Space, h10Val vH = v`
(totalized to `0` otherwise). -/
def h10Lift (v : L2Space) : H10Space := by
  classical
  exact if h : ∃ vH : H10Space, h10Val vH = v then Classical.choose h else 0

theorem h10Val_h10Lift {v : L2Space} (hv : ∃ vH : H10Space, h10Val vH = v) :
    h10Val (h10Lift v) = v := by
  classical
  simp only [h10Lift, hv, ↓reduceDIte]
  exact Classical.choose_spec hv

theorem h10Lift_h10Val (vH : H10Space) : h10Lift (h10Val vH) = vH :=
  h10Val_injective (h10Val_h10Lift ⟨vH, rfl⟩)

theorem h10Lift_zero : h10Lift 0 = 0 := by
  rw [← h10Val_zero]
  exact h10Lift_h10Val 0

theorem h10Lift_add {v w : L2Space} (hv : ∃ vH, h10Val vH = v) (hw : ∃ wH, h10Val wH = w) :
    h10Lift (v + w) = h10Lift v + h10Lift w := by
  apply h10Val_injective
  have hvw : ∃ uH, h10Val uH = v + w :=
    ⟨h10Lift v + h10Lift w, by rw [h10Val_add, h10Val_h10Lift hv, h10Val_h10Lift hw]⟩
  rw [h10Val_h10Lift hvw, h10Val_add, h10Val_h10Lift hv, h10Val_h10Lift hw]

theorem h10Lift_smul (c : ℝ) {v : L2Space} (hv : ∃ vH, h10Val vH = v) :
    h10Lift (c • v) = c • h10Lift v := by
  apply h10Val_injective
  have hcv : ∃ uH, h10Val uH = c • v :=
    ⟨c • h10Lift v, by rw [h10Val_smul, h10Val_h10Lift hv]⟩
  rw [h10Val_h10Lift hcv, h10Val_smul, h10Val_h10Lift hv]

/-! ### Section 2: `H²(0, 1) ∩ H¹₀(0, 1)` and weak second derivatives -/

/-- `u ∈ H¹₀(0, 1)` belongs to `H²(0, 1) ∩ H¹₀(0, 1)` iff `u_x` admits a weak derivative
`w ∈ L²(0, 1)` satisfying `∫₀¹ w φ dx = - ∫₀¹ u_x φ_x dx` for all `φ ∈ H¹₀(0, 1)`. -/
def IsH2Dirichlet (u : H10Space) : Prop :=
  ∃ w : L2Space, ∀ φ : H10Space,
    ∫ x in Ioo (0 : ℝ) 1, w x * h10Val φ x = - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv φ x

@[simp]
theorem isH2Dirichlet_iff (u : H10Space) :
    IsH2Dirichlet u ↔ ∃ w : L2Space, ∀ φ : H10Space,
      ∫ x in Ioo (0 : ℝ) 1, w x * h10Val φ x =
        - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv φ x :=
  Iff.rfl

/-- The weak second derivative `u_xx ∈ L²(0, 1)` of `u ∈ H²(0, 1) ∩ H¹₀(0, 1)` (totalized to `0`
outside `H²(0, 1) ∩ H¹₀(0, 1)`). -/
def weakSecondDeriv (u : H10Space) : L2Space := by
  classical
  exact if h : IsH2Dirichlet u then Classical.choose h else 0

/-- Integration-by-parts characterization of `weakSecondDeriv u` for `u ∈ H²(0, 1) ∩ H¹₀(0, 1)`. -/
theorem weakSecondDeriv_spec {u : H10Space} (hu : IsH2Dirichlet u) (φ : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Val φ x =
      - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv φ x := by
  classical
  simp only [weakSecondDeriv, hu, ↓reduceDIte]
  exact Classical.choose_spec hu φ

/-- Uniqueness of `weakSecondDeriv`: any `w ∈ L²(0, 1)` satisfying the weak second derivative
identity equals `weakSecondDeriv u`. -/
theorem weakSecondDeriv_eq_of_spec {u : H10Space} {w : L2Space}
    (hw : ∀ φ : H10Space,
      ∫ x in Ioo (0 : ℝ) 1, w x * h10Val φ x =
        - ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv φ x) :
    weakSecondDeriv u = w := by
  have hu : IsH2Dirichlet u := ⟨w, hw⟩
  suffices hdiff : weakSecondDeriv u - w = 0 from sub_eq_zero.mp hdiff
  refine l2_eq_zero_of_forall_h10_integral_eq_zero fun φ => ?_
  have hint1 : Integrable (fun x => weakSecondDeriv u x * h10Val φ x) unitIntervalMeasure :=
    (Lp.memLp (weakSecondDeriv u)).integrable_mul (Lp.memLp (h10Val φ))
  have hint2 : Integrable (fun x => w x * h10Val φ x) unitIntervalMeasure :=
    (Lp.memLp w).integrable_mul (Lp.memLp (h10Val φ))
  have hae : (fun x => (weakSecondDeriv u - w) x * h10Val φ x) =ᵐ[unitIntervalMeasure]
      fun x => weakSecondDeriv u x * h10Val φ x - w x * h10Val φ x := by
    filter_upwards [Lp.coeFn_sub (weakSecondDeriv u) w] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  change ∫ x, (weakSecondDeriv u - w) x * h10Val φ x ∂unitIntervalMeasure = 0
  rw [integral_congr_ae hae, integral_sub hint1 hint2]
  change (∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Val φ x) -
    (∫ x in Ioo (0 : ℝ) 1, w x * h10Val φ x) = 0
  rw [weakSecondDeriv_spec hu φ, hw φ, sub_self]

theorem isH2Dirichlet_zero : IsH2Dirichlet 0 := by
  refine ⟨0, fun φ => ?_⟩
  have hae0 : (fun x => (0 : L2Space) x * h10Val φ x) =ᵐ[unitIntervalMeasure]
      fun _ => (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have hae1 : (fun x => (0 : L2Space) x * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
      fun _ => (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  simp only [h10Deriv_zero]
  change (∫ x, (0 : L2Space) x * h10Val φ x ∂unitIntervalMeasure) =
    - ∫ x, (0 : L2Space) x * h10Deriv φ x ∂unitIntervalMeasure
  rw [integral_congr_ae hae0, integral_congr_ae hae1, integral_zero, neg_zero]

theorem weakSecondDeriv_zero : weakSecondDeriv 0 = 0 := by
  refine weakSecondDeriv_eq_of_spec fun φ => ?_
  have hae0 : (fun x => (0 : L2Space) x * h10Val φ x) =ᵐ[unitIntervalMeasure]
      fun _ => (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  have hae1 : (fun x => (0 : L2Space) x * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
      fun _ => (0 : ℝ) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx
    rw [hx, Pi.zero_apply, zero_mul]
  simp only [h10Deriv_zero]
  change (∫ x, (0 : L2Space) x * h10Val φ x ∂unitIntervalMeasure) =
    - ∫ x, (0 : L2Space) x * h10Deriv φ x ∂unitIntervalMeasure
  rw [integral_congr_ae hae0, integral_congr_ae hae1, integral_zero, neg_zero]

private lemma isH2Dirichlet_add_aux {u v : H10Space} (hu : IsH2Dirichlet u) (hv : IsH2Dirichlet v) :
    ∀ φ : H10Space,
      ∫ x in Ioo (0 : ℝ) 1, (weakSecondDeriv u + weakSecondDeriv v) x * h10Val φ x =
        - ∫ x in Ioo (0 : ℝ) 1, h10Deriv (u + v) x * h10Deriv φ x := by
  intro φ
  have hint1 : Integrable (fun x => weakSecondDeriv u x * h10Val φ x) unitIntervalMeasure :=
    (Lp.memLp (weakSecondDeriv u)).integrable_mul (Lp.memLp (h10Val φ))
  have hint2 : Integrable (fun x => weakSecondDeriv v x * h10Val φ x) unitIntervalMeasure :=
    (Lp.memLp (weakSecondDeriv v)).integrable_mul (Lp.memLp (h10Val φ))
  have hint3 : Integrable (fun x => h10Deriv u x * h10Deriv φ x) unitIntervalMeasure :=
    (Lp.memLp (h10Deriv u)).integrable_mul (Lp.memLp (h10Deriv φ))
  have hint4 : Integrable (fun x => h10Deriv v x * h10Deriv φ x) unitIntervalMeasure :=
    (Lp.memLp (h10Deriv v)).integrable_mul (Lp.memLp (h10Deriv φ))
  have haeL :
      (fun x => (weakSecondDeriv u + weakSecondDeriv v) x * h10Val φ x) =ᵐ[unitIntervalMeasure]
      fun x => weakSecondDeriv u x * h10Val φ x + weakSecondDeriv v x * h10Val φ x := by
    filter_upwards [Lp.coeFn_add (weakSecondDeriv u) (weakSecondDeriv v)] with x hx
    rw [hx, Pi.add_apply, add_mul]
  have haeR : (fun x => h10Deriv (u + v) x * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
      fun x => h10Deriv u x * h10Deriv φ x + h10Deriv v x * h10Deriv φ x := by
    rw [h10Deriv_add]
    filter_upwards [Lp.coeFn_add (h10Deriv u) (h10Deriv v)] with x hx
    rw [hx, Pi.add_apply, add_mul]
  change (∫ x, (weakSecondDeriv u + weakSecondDeriv v) x * h10Val φ x ∂unitIntervalMeasure) =
    - ∫ x, h10Deriv (u + v) x * h10Deriv φ x ∂unitIntervalMeasure
  rw [integral_congr_ae haeL, integral_congr_ae haeR, integral_add hint1 hint2,
    integral_add hint3 hint4]
  change (∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Val φ x) +
      (∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv v x * h10Val φ x) =
    -((∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv φ x) +
      (∫ x in Ioo (0 : ℝ) 1, h10Deriv v x * h10Deriv φ x))
  rw [weakSecondDeriv_spec hu φ, weakSecondDeriv_spec hv φ]
  ring

theorem isH2Dirichlet_add {u v : H10Space} (hu : IsH2Dirichlet u) (hv : IsH2Dirichlet v) :
    IsH2Dirichlet (u + v) :=
  ⟨weakSecondDeriv u + weakSecondDeriv v, isH2Dirichlet_add_aux hu hv⟩

theorem weakSecondDeriv_add {u v : H10Space} (hu : IsH2Dirichlet u) (hv : IsH2Dirichlet v) :
    weakSecondDeriv (u + v) = weakSecondDeriv u + weakSecondDeriv v :=
  weakSecondDeriv_eq_of_spec (isH2Dirichlet_add_aux hu hv)

private lemma isH2Dirichlet_smul_aux (c : ℝ) {u : H10Space} (hu : IsH2Dirichlet u) :
    ∀ φ : H10Space,
      ∫ x in Ioo (0 : ℝ) 1, (c • weakSecondDeriv u) x * h10Val φ x =
        - ∫ x in Ioo (0 : ℝ) 1, h10Deriv (c • u) x * h10Deriv φ x := by
  intro φ
  have haeL : (fun x => (c • weakSecondDeriv u) x * h10Val φ x) =ᵐ[unitIntervalMeasure]
      fun x => c * (weakSecondDeriv u x * h10Val φ x) := by
    filter_upwards [Lp.coeFn_smul c (weakSecondDeriv u)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have haeR : (fun x => h10Deriv (c • u) x * h10Deriv φ x) =ᵐ[unitIntervalMeasure]
      fun x => c * (h10Deriv u x * h10Deriv φ x) := by
    rw [h10Deriv_smul]
    filter_upwards [Lp.coeFn_smul c (h10Deriv u)] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]
  change (∫ x, (c • weakSecondDeriv u) x * h10Val φ x ∂unitIntervalMeasure) =
    - ∫ x, h10Deriv (c • u) x * h10Deriv φ x ∂unitIntervalMeasure
  rw [integral_congr_ae haeL, integral_congr_ae haeR, integral_const_mul, integral_const_mul]
  change c * (∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Val φ x) =
    -(c * (∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv φ x))
  rw [weakSecondDeriv_spec hu φ]
  ring

theorem isH2Dirichlet_smul (c : ℝ) {u : H10Space} (hu : IsH2Dirichlet u) :
    IsH2Dirichlet (c • u) :=
  ⟨c • weakSecondDeriv u, isH2Dirichlet_smul_aux c hu⟩

theorem weakSecondDeriv_smul (c : ℝ) {u : H10Space} (hu : IsH2Dirichlet u) :
    weakSecondDeriv (c • u) = c • weakSecondDeriv u :=
  weakSecondDeriv_eq_of_spec (isH2Dirichlet_smul_aux c hu)

/-! ### Section 3: Domain `D(𝒜)`, linear operator `𝒜`, and dissipativity (`\eqref{3:20}`) -/

/-- **Operator domain `D(𝒜)` from `\eqref{3:2}`**:
`D(𝒜) = {(u, v, φ, ψ, z) ∈ (H²(0, 1) ∩ H¹₀(0, 1)) × H¹₀(0, 1) × (H²(0, 1) ∩ H¹₀(0, 1)) ×
H¹₀(0, 1) × L²(0, 1; H¹(0, 1)) : ψ(x) = z(x, 0) in L²(0, 1)}`. -/
@[expose] def operatorDomain (ρ μ J δ ξ b η : ℝ) : Submodule ℝ (EnergySpace ρ μ J δ ξ b η) where
  carrier := {U |
    IsH2Dirichlet U.toState.1 ∧
    (∃ vH : H10Space, h10Val vH = U.toState.2.1) ∧
    IsH2Dirichlet U.toState.2.2.1 ∧
    (∃ psiH : H10Space, h10Val psiH = U.toState.2.2.2.1) ∧
    IsH1Delay U.toState.2.2.2.2 ∧
    U.toState.2.2.2.1 = delayTraceZero U.toState.2.2.2.2}
  zero_mem' := by
    refine ⟨isH2Dirichlet_zero, ⟨0, h10Val_zero⟩, isH2Dirichlet_zero, ⟨0, h10Val_zero⟩,
      isH1Delay_zero, ?_⟩
    exact delayTraceZero_zero.symm
  add_mem' {U V} hU hV := by
    refine ⟨isH2Dirichlet_add hU.1 hV.1,
      ⟨h10Lift U.toState.2.1 + h10Lift V.toState.2.1, by
        rw [h10Val_add, h10Val_h10Lift hU.2.1, h10Val_h10Lift hV.2.1]; rfl⟩,
      isH2Dirichlet_add hU.2.2.1 hV.2.2.1,
      ⟨h10Lift U.toState.2.2.2.1 + h10Lift V.toState.2.2.2.1, by
        rw [h10Val_add, h10Val_h10Lift hU.2.2.2.1, h10Val_h10Lift hV.2.2.2.1]; rfl⟩,
      isH1Delay_add hU.2.2.2.2.1 hV.2.2.2.2.1, ?_⟩
    change U.toState.2.2.2.1 + V.toState.2.2.2.1 =
      delayTraceZero (U.toState.2.2.2.2 + V.toState.2.2.2.2)
    rw [delayTraceZero_add hU.2.2.2.2.1 hV.2.2.2.2.1, hU.2.2.2.2.2, hV.2.2.2.2.2]
  smul_mem' c {U} hU := by
    refine ⟨isH2Dirichlet_smul c hU.1,
      ⟨c • h10Lift U.toState.2.1, by rw [h10Val_smul, h10Val_h10Lift hU.2.1]; rfl⟩,
      isH2Dirichlet_smul c hU.2.2.1,
      ⟨c • h10Lift U.toState.2.2.2.1, by rw [h10Val_smul, h10Val_h10Lift hU.2.2.2.1]; rfl⟩,
      isH1Delay_smul c hU.2.2.2.2.1, ?_⟩
    change c • U.toState.2.2.2.1 = delayTraceZero (c • U.toState.2.2.2.2)
    rw [delayTraceZero_smul c hU.2.2.2.2.1, hU.2.2.2.2.2]

/-- **Unbounded linear operator `𝒜 : ℋ →ₗ.[ℝ] ℋ` defined in `\eqref{3:1a}`**:
`𝒜(u, v, φ, ψ, z) = (v, (μ/ρ) u_xx + (b/ρ) φ_x, ψ,
(δ/J) φ_xx - (b/J) u_x - (ξ/J) φ - (μ₁/J) ψ - (μ₂/J) z(·, 1), -(1/τ) z_y)`. -/
@[expose] def porousElasticOperator (ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ) :
    EnergySpace ρ μ J δ ξ b η →ₗ.[ℝ] EnergySpace ρ μ J δ ξ b η where
  domain := operatorDomain ρ μ J δ ξ b η
  toFun :=
    { toFun := fun U =>
        let (u, v, phi, psi, z) := U.1.toState
        ⟨(h10Lift v,
          (μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv phi,
          h10Lift psi,
          (δ / J) • weakSecondDeriv phi - (b / J) • h10Deriv u - (ξ / J) • h10Val phi -
            (μ₁ / J) • psi - (μ₂ / J) • delayTraceOne z,
          (-τ⁻¹) • delayDerivY z)⟩
      map_add' := fun U V => by
        obtain ⟨hU1, hUv, hU2, hUpsi, hUz, _⟩ := U.2
        obtain ⟨hV1, hVv, hV2, hVpsi, hVz, _⟩ := V.2
        apply EnergySpace.ext
        change
          (h10Lift (U.1.toState.2.1 + V.1.toState.2.1),
            (μ / ρ) • weakSecondDeriv (U.1.toState.1 + V.1.toState.1) +
              (b / ρ) • h10Deriv (U.1.toState.2.2.1 + V.1.toState.2.2.1),
            h10Lift (U.1.toState.2.2.2.1 + V.1.toState.2.2.2.1),
            (δ / J) • weakSecondDeriv (U.1.toState.2.2.1 + V.1.toState.2.2.1) -
              (b / J) • h10Deriv (U.1.toState.1 + V.1.toState.1) -
              (ξ / J) • h10Val (U.1.toState.2.2.1 + V.1.toState.2.2.1) -
              (μ₁ / J) • (U.1.toState.2.2.2.1 + V.1.toState.2.2.2.1) -
              (μ₂ / J) • delayTraceOne (U.1.toState.2.2.2.2 + V.1.toState.2.2.2.2),
            (-τ⁻¹) • delayDerivY (U.1.toState.2.2.2.2 + V.1.toState.2.2.2.2)) =
          (h10Lift U.1.toState.2.1 + h10Lift V.1.toState.2.1,
            ((μ / ρ) • weakSecondDeriv U.1.toState.1 + (b / ρ) • h10Deriv U.1.toState.2.2.1) +
              ((μ / ρ) • weakSecondDeriv V.1.toState.1 + (b / ρ) • h10Deriv V.1.toState.2.2.1),
            h10Lift U.1.toState.2.2.2.1 + h10Lift V.1.toState.2.2.2.1,
            ((δ / J) • weakSecondDeriv U.1.toState.2.2.1 - (b / J) • h10Deriv U.1.toState.1 -
              (ξ / J) • h10Val U.1.toState.2.2.1 - (μ₁ / J) • U.1.toState.2.2.2.1 -
              (μ₂ / J) • delayTraceOne U.1.toState.2.2.2.2) +
              ((δ / J) • weakSecondDeriv V.1.toState.2.2.1 - (b / J) • h10Deriv V.1.toState.1 -
                (ξ / J) • h10Val V.1.toState.2.2.1 - (μ₁ / J) • V.1.toState.2.2.2.1 -
                (μ₂ / J) • delayTraceOne V.1.toState.2.2.2.2),
            (-τ⁻¹) • delayDerivY U.1.toState.2.2.2.2 + (-τ⁻¹) • delayDerivY V.1.toState.2.2.2.2)
        refine Prod.ext (h10Lift_add hUv hVv) ?_
        refine Prod.ext ?_ ?_
        · rw [weakSecondDeriv_add hU1 hV1, h10Deriv_add]
          module
        refine Prod.ext (h10Lift_add hUpsi hVpsi) ?_
        refine Prod.ext ?_ ?_
        · rw [weakSecondDeriv_add hU2 hV2, h10Deriv_add U.1.toState.1 V.1.toState.1,
            h10Val_add, delayTraceOne_add hUz hVz]
          module
        · rw [delayDerivY_add hUz hVz]
          module
      map_smul' := fun c U => by
        obtain ⟨hU1, hUv, hU2, hUpsi, hUz, _⟩ := U.2
        apply EnergySpace.ext
        change
          (h10Lift (c • U.1.toState.2.1),
            (μ / ρ) • weakSecondDeriv (c • U.1.toState.1) +
              (b / ρ) • h10Deriv (c • U.1.toState.2.2.1),
            h10Lift (c • U.1.toState.2.2.2.1),
            (δ / J) • weakSecondDeriv (c • U.1.toState.2.2.1) -
              (b / J) • h10Deriv (c • U.1.toState.1) -
              (ξ / J) • h10Val (c • U.1.toState.2.2.1) -
              (μ₁ / J) • (c • U.1.toState.2.2.2.1) -
              (μ₂ / J) • delayTraceOne (c • U.1.toState.2.2.2.2),
            (-τ⁻¹) • delayDerivY (c • U.1.toState.2.2.2.2)) =
          (c • h10Lift U.1.toState.2.1,
            c • ((μ / ρ) • weakSecondDeriv U.1.toState.1 + (b / ρ) • h10Deriv U.1.toState.2.2.1),
            c • h10Lift U.1.toState.2.2.2.1,
            c • ((δ / J) • weakSecondDeriv U.1.toState.2.2.1 - (b / J) • h10Deriv U.1.toState.1 -
              (ξ / J) • h10Val U.1.toState.2.2.1 - (μ₁ / J) • U.1.toState.2.2.2.1 -
              (μ₂ / J) • delayTraceOne U.1.toState.2.2.2.2),
            c • ((-τ⁻¹) • delayDerivY U.1.toState.2.2.2.2))
        refine Prod.ext (h10Lift_smul c hUv) ?_
        refine Prod.ext ?_ ?_
        · rw [weakSecondDeriv_smul c hU1, h10Deriv_smul]
          module
        refine Prod.ext (h10Lift_smul c hUpsi) ?_
        refine Prod.ext ?_ ?_
        · rw [weakSecondDeriv_smul c hU2, h10Deriv_smul c U.1.toState.1,
            h10Val_smul, delayTraceOne_smul c hUz]
          module
        · rw [delayDerivY_smul c hUz]
          module }

/-- Pointwise evaluation formula for `porousElasticOperator`. -/
theorem porousElasticOperator_apply {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    (U : (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂).domain) :
    porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ U =
      let (u, v, phi, psi, z) := U.1.toState
      ⟨(h10Lift v,
        (μ / ρ) • weakSecondDeriv u + (b / ρ) • h10Deriv phi,
        h10Lift psi,
        (δ / J) • weakSecondDeriv phi - (b / J) • h10Deriv u - (ξ / J) • h10Val phi -
          (μ₁ / J) • psi - (μ₂ / J) • delayTraceOne z,
        (-τ⁻¹) • delayDerivY z)⟩ := rfl

/-- **Dissipativity identity `\eqref{3:20}`**: for every `U = (u, v, φ, ψ, z) ∈ D(𝒜)`,
`⟪𝒜 U, U⟫_ℋ = (-μ₁ + η / (2 τ)) ∫₀¹ ψ² dx - μ₂ ∫₀¹ z(x, 1) ψ(x) dx`
`- (η / (2 τ)) ∫₀¹ z(x, 1)² dx`. -/
theorem inner_porousElasticOperator_self_eq {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : τ ≠ 0) (U : (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂).domain) :
    ⟪porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂ U, (U : EnergySpace ρ μ J δ ξ b η)⟫_ℝ =
      (-μ₁ + η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (U.1.toState.2.2.2.1 x) ^ 2) -
        μ₂ * (∫ x in Ioo (0 : ℝ) 1,
          delayTraceOne U.1.toState.2.2.2.2 x * U.1.toState.2.2.2.1 x) -
        (η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne U.1.toState.2.2.2.2 x) ^ 2) := by
  have hρ : (0 : ℝ) < ρ := Fact.out
  have hJ : (0 : ℝ) < J := Fact.out
  obtain ⟨huH2, hvH1, hphiH2, hpsiH1, hzH1, hpsi_z0⟩ := U.2
  set u := U.1.toState.1
  set v := U.1.toState.2.1
  set phi := U.1.toState.2.2.1
  set psi := U.1.toState.2.2.2.1
  set z := U.1.toState.2.2.2.2
  have hv_lift : h10Val (h10Lift v) = v := h10Val_h10Lift hvH1
  have hpsi_lift : h10Val (h10Lift psi) = psi := h10Val_h10Lift hpsiH1
  have hpsi_lift' : h10Val (h10Lift psi) = psi := hpsi_lift
  rw [EnergySpace.inner_eq, energyInner_eq_inner, porousElasticOperator_apply]
  dsimp only
  change h10Val (h10Lift (U : EnergySpace ρ μ J δ ξ b η).1.2.2.2.1) =
    (U : EnergySpace ρ μ J δ ξ b η).1.2.2.2.1 at hpsi_lift
  rw [hpsi_lift]
  rw [inner_add_left, inner_smul_left, inner_smul_left]
  rw [inner_sub_left, inner_sub_left, inner_sub_left, inner_sub_left,
    inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left]
  rw [inner_smul_left]
  simp only [starRingEnd_apply, star_trivial]
  have h_uxx_v : ⟪weakSecondDeriv u, v⟫_ℝ = -⟪h10Deriv u, h10Deriv (h10Lift v)⟫_ℝ := by
    conv_lhs => rw [← hv_lift]
    rw [L2.inner_def, L2.inner_def]
    have h1 : (∫ x, ⟪weakSecondDeriv u x, h10Val (h10Lift v) x⟫_ℝ ∂unitIntervalMeasure) =
        ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv u x * h10Val (h10Lift v) x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : (∫ x, ⟪h10Deriv u x, h10Deriv (h10Lift v) x⟫_ℝ ∂unitIntervalMeasure) =
        ∫ x in Ioo (0 : ℝ) 1, h10Deriv u x * h10Deriv (h10Lift v) x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1, h2, weakSecondDeriv_spec huH2 (h10Lift v)]
  have h_phixx_psi : ⟪weakSecondDeriv phi, psi⟫_ℝ = -⟪h10Deriv phi, h10Deriv (h10Lift psi)⟫_ℝ := by
    conv_lhs => rw [← hpsi_lift']
    rw [L2.inner_def, L2.inner_def]
    have h1 : (∫ x, ⟪weakSecondDeriv phi x, h10Val (h10Lift psi) x⟫_ℝ ∂unitIntervalMeasure) =
        ∫ x in Ioo (0 : ℝ) 1, weakSecondDeriv phi x * h10Val (h10Lift psi) x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : (∫ x, ⟪h10Deriv phi x, h10Deriv (h10Lift psi) x⟫_ℝ ∂unitIntervalMeasure) =
        ∫ x in Ioo (0 : ℝ) 1, h10Deriv phi x * h10Deriv (h10Lift psi) x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1, h2, weakSecondDeriv_spec hphiH2 (h10Lift psi)]
  have h_phix_v_ux_psi : ⟪h10Deriv phi, v⟫_ℝ + ⟪h10Deriv (h10Lift v), h10Val phi⟫_ℝ = 0 := by
    conv_lhs => arg 1; rw [← hv_lift]
    rw [L2.inner_def, L2.inner_def]
    have h1 : (∫ x, ⟪h10Deriv phi x, h10Val (h10Lift v) x⟫_ℝ ∂unitIntervalMeasure) =
        ∫ x in Ioo (0 : ℝ) 1, h10Val (h10Lift v) x * h10Deriv phi x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial]
    have h2 : (∫ x, ⟪h10Deriv (h10Lift v) x, h10Val phi x⟫_ℝ ∂unitIntervalMeasure) =
        ∫ x in Ioo (0 : ℝ) 1, h10Deriv (h10Lift v) x * h10Val phi x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1, h2, h10_ibp_first (h10Lift v) phi]
    ring
  have h_zy_z : ⟪delayDerivY z, z⟫_ℝ =
      ((∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
        (∫ x in Ioo (0 : ℝ) 1, (psi x) ^ 2)) / 2 := by
    rw [L2.inner_def]
    have h1 : (∫ p, ⟪delayDerivY z p, z p⟫_ℝ ∂unitSquareMeasure) =
        ∫ p, delayDerivY z p * z p ∂unitSquareMeasure := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1]
    have hibp := delay_ibp_y hzH1
    rw [← hpsi_z0] at hibp
    linarith
  have h_psi_sq : ⟪psi, psi⟫_ℝ = ∫ x in Ioo (0 : ℝ) 1, (psi x) ^ 2 := by
    rw [real_inner_self_eq_norm_sq, l2_norm_sq_eq_integral]
  have h_z1_psi : ⟪delayTraceOne z, psi⟫_ℝ =
      ∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * psi x := by
    rw [L2.inner_def]
    simp only [unitIntervalMeasure_def]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [h_uxx_v, h_phixx_psi, h_zy_z, h_psi_sq, h_z1_psi]
  have hcancel :
      ρ * ((μ / ρ) * -⟪h10Deriv u, h10Deriv (h10Lift v)⟫_ℝ + (b / ρ) * ⟪h10Deriv phi, v⟫_ℝ) +
      J * ((δ / J) * -⟪h10Deriv phi, h10Deriv (h10Lift psi)⟫_ℝ - (b / J) * ⟪h10Deriv u, psi⟫_ℝ -
        (ξ / J) * ⟪h10Val phi, psi⟫_ℝ -
        (μ₁ / J) * (∫ x in Ioo (0 : ℝ) 1, (psi x) ^ 2) -
        (μ₂ / J) * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * psi x)) +
      δ * ⟪h10Deriv (h10Lift psi), h10Deriv phi⟫_ℝ + μ * ⟪h10Deriv (h10Lift v), h10Deriv u⟫_ℝ +
      b * (⟪h10Deriv (h10Lift v), h10Val phi⟫_ℝ + ⟪h10Deriv u, psi⟫_ℝ) +
      ξ * ⟪psi, h10Val phi⟫_ℝ +
      η * (-τ⁻¹ * (((∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
        (∫ x in Ioo (0 : ℝ) 1, (psi x) ^ 2)) / 2)) =
      (-μ₁ + η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (psi x) ^ 2) -
        μ₂ * (∫ x in Ioo (0 : ℝ) 1, delayTraceOne z x * psi x) -
        (η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) +
      b * (⟪h10Deriv phi, v⟫_ℝ + ⟪h10Deriv (h10Lift v), h10Val phi⟫_ℝ) +
      μ * (⟪h10Deriv (h10Lift v), h10Deriv u⟫_ℝ - ⟪h10Deriv u, h10Deriv (h10Lift v)⟫_ℝ) +
      δ * (⟪h10Deriv (h10Lift psi), h10Deriv phi⟫_ℝ - ⟪h10Deriv phi, h10Deriv (h10Lift psi)⟫_ℝ) +
      ξ * (⟪psi, h10Val phi⟫_ℝ - ⟪h10Val phi, psi⟫_ℝ) := by
    field_simp [hρ.ne', hJ.ne', hτ]
    ring
  rw [hcancel, h_phix_v_ux_psi, real_inner_comm (h10Deriv (h10Lift v)) (h10Deriv u),
    real_inner_comm (h10Deriv (h10Lift psi)) (h10Deriv phi),
    real_inner_comm psi (h10Val phi)]
  ring

/-- **Dissipativity of `𝒜` (Lemma 3.1 `\label{L:3:1}`)**: under `\eqref{3:4}`
(`τ μ₂ ≤ η ≤ τ (2 μ₁ - μ₂)` with `μ₂ > 0`), `𝒜` is dissipative on `ℋ`. -/
theorem isDissipative_porousElasticOperator {ρ μ J δ ξ b η τ μ₁ μ₂ : ℝ}
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (hτ : 0 < τ) (hμ₂ : 0 < μ₂) (hη_lo : τ * μ₂ ≤ η) (hη_hi : η ≤ τ * (2 * μ₁ - μ₂)) :
    TauCeti.Semigroups.IsDissipative (porousElasticOperator ρ μ J δ ξ b η τ μ₁ μ₂) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos]
  intro U
  rw [inner_porousElasticOperator_self_eq hτ.ne' U]
  set ψ := U.1.toState.2.2.2.1
  set z1 := delayTraceOne U.1.toState.2.2.2.2
  have hint_z1 : Integrable (fun x => (z1 x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z1).norm.integrable_sq
  have hint_ψ : Integrable (fun x => (ψ x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp ψ).norm.integrable_sq
  have hint_cross : Integrable (fun x => z1 x * ψ x) unitIntervalMeasure :=
    (Lp.memLp z1).integrable_mul (Lp.memLp ψ)
  have hyoung : -(μ₂ * ∫ x in Ioo (0 : ℝ) 1, z1 x * ψ x) ≤
      (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) +
        (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
    have hpt : ∀ x, -μ₂ * (z1 x * ψ x) ≤ (μ₂ / 2) * (z1 x) ^ 2 + (μ₂ / 2) * (ψ x) ^ 2 := by
      intro x
      nlinarith [sq_nonneg (z1 x + ψ x)]
    have hint1 : IntegrableOn (fun x => -μ₂ * (z1 x * ψ x)) (Ioo (0 : ℝ) 1) :=
      hint_cross.const_mul (-μ₂)
    have hint2 : IntegrableOn (fun x => (μ₂ / 2) * (z1 x) ^ 2 + (μ₂ / 2) * (ψ x) ^ 2)
        (Ioo (0 : ℝ) 1) := (hint_z1.const_mul _).add (hint_ψ.const_mul _)
    calc -(μ₂ * ∫ x in Ioo (0 : ℝ) 1, z1 x * ψ x)
        = (-μ₂) * ∫ x in Ioo (0 : ℝ) 1, z1 x * ψ x := by ring
      _ = ∫ x in Ioo (0 : ℝ) 1, -μ₂ * (z1 x * ψ x) := by
          rw [← integral_const_mul (-μ₂)]
      _ ≤ ∫ x in Ioo (0 : ℝ) 1, ((μ₂ / 2) * (z1 x) ^ 2 + (μ₂ / 2) * (ψ x) ^ 2) :=
          integral_mono hint1 hint2 hpt
      _ = (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) +
            (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) := by
          change (∫ x, ((μ₂ / 2) * (z1 x) ^ 2 + (μ₂ / 2) * (ψ x) ^ 2) ∂unitIntervalMeasure) = _
          rw [integral_add (hint_z1.const_mul _) (hint_ψ.const_mul _),
            integral_const_mul, integral_const_mul]
          rfl
  have hc1 : -μ₁ + η / (2 * τ) + μ₂ / 2 ≤ 0 := by
    have hmul : 2 * τ * (-μ₁ + η / (2 * τ) + μ₂ / 2) ≤ 0 := by
      have hsimp : 2 * τ * (-μ₁ + η / (2 * τ) + μ₂ / 2) =
          η - τ * (2 * μ₁ - μ₂) := by field_simp [hτ.ne']; ring
      linarith
    exact nonpos_of_mul_nonpos_right hmul (by positivity)
  have hc2 : μ₂ / 2 - η / (2 * τ) ≤ 0 := by
    have hmul : 2 * τ * (μ₂ / 2 - η / (2 * τ)) ≤ 0 := by
      have hsimp : 2 * τ * (μ₂ / 2 - η / (2 * τ)) = τ * μ₂ - η := by field_simp [hτ.ne']
      linarith
    exact nonpos_of_mul_nonpos_right hmul (by positivity)
  have h1 : ((-μ₁ + η / (2 * τ)) * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
      (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) ≤ 0 := by
    have h := mul_nonpos_of_nonpos_of_nonneg hc1
      (integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg (ψ x))
    change ((-μ₁ + η / (2 * τ)) * ∫ x, (ψ x) ^ 2 ∂unitIntervalMeasure) +
      (μ₂ / 2) * (∫ x, (ψ x) ^ 2 ∂unitIntervalMeasure) ≤ 0
    linarith
  have h2 : (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) -
      (η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) ≤ 0 := by
    have h := mul_nonpos_of_nonpos_of_nonneg hc2
      (integral_nonneg (μ := unitIntervalMeasure) fun x => sq_nonneg (z1 x))
    change (μ₂ / 2) * (∫ x, (z1 x) ^ 2 ∂unitIntervalMeasure) -
      (η / (2 * τ)) * (∫ x, (z1 x) ^ 2 ∂unitIntervalMeasure) ≤ 0
    linarith
  calc ((-μ₁ + η / (2 * τ)) * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) -
        μ₂ * (∫ x in Ioo (0 : ℝ) 1, z1 x * ψ x) -
        (η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2)
      ≤ ((-μ₁ + η / (2 * τ)) * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
          ((μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) +
            (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2)) -
          (η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) := by
        linarith [hyoung]
    _ = (((-μ₁ + η / (2 * τ)) * ∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2) +
          (μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (ψ x) ^ 2)) +
        ((μ₂ / 2) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2) -
          (η / (2 * τ)) * (∫ x in Ioo (0 : ℝ) 1, (z1 x) ^ 2)) := by
        ring
    _ ≤ 0 := add_nonpos h1 h2

end Papers.arxiv_2212_03585

end
