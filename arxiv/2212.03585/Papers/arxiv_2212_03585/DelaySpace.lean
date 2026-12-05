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

public import Papers.arxiv_2212_03585.EnergySpace

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.SineSeries
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Delay Space `L²(0, 1; H¹(0, 1))`, Traces, Integration by Parts, and Primitives

This module characterizes the delay component space `L²(0, 1; H¹(0, 1))` appearing in the domain
`D(𝒜)` (`\eqref{3:2}`) of the porous-elastic delay operator `\eqref{3:1a}`, defines the weak
`y`-derivative `z_y` and boundary traces `z(·, 0), z(·, 1) ∈ L²(0, 1)`, proves the `y`-direction
integration-by-parts identity (`\eqref{3:22}`), and constructs primitives in `y` (`\eqref{3:13}`)
together with small-norm boundary-lifting cutoffs for domain density.

## Main declarations

* `IsH1Delay`: membership predicate for `z ∈ L²(0, 1; H¹(0, 1))`.
* `delayDerivY`, `delayTraceZero`, `delayTraceOne`: weak `y`-derivative and traces at `y = 0, 1`.
* `delayDerivY_spec`, `delayDerivY_eq_of_spec`: FTC specification and uniqueness.
* `delay_ibp_y`: 2D integration by parts `2 ∫₀¹ ∫₀¹ z_y z dy dx = ∫₀¹ z(x,1)² dx - ∫₀¹ z(x,0)² dx`.
* `exists_delay_primitive_of_l2`: constructs `z ∈ L²(0, 1; H¹(0, 1))` with prescribed trace
  `z(·, 0) = z₀` and weak `y`-derivative `z_y = zy`.
* `exists_delay_cutoff_boundary`: constructs `z ∈ L²(0, 1; H¹(0, 1))` with `z(·, 0) = h10Val ψ`
  and arbitrarily small `L²((0, 1)²)` norm.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`:
  - Section 2: `\eqref{3:2}` (`IsH1Delay`, `delayTraceZero`), `\eqref{3:1a}` (`delayDerivY`,
    `delayTraceOne`).
  - Section 3: `\eqref{3:13}` (`exists_delay_primitive_of_l2`), `\eqref{3:22}` (`delay_ibp_y`).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Real

namespace Papers.arxiv_2212_03585

private instance instIsFiniteMeasureUnitIntervalD : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure_def]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

private instance instIsFiniteMeasureUnitSquareD : IsFiniteMeasure unitSquareMeasure := by
  rw [unitSquareMeasure_def]
  infer_instance

/-- Helper: restrict a `unitIntervalMeasure`-a.e. property to `uIoc 0 y` for `0 ≤ y ≤ 1`. -/
private lemma ae_uIoc_of_ae_unitIntervalD {P : ℝ → Prop}
    (h : ∀ᵐ s ∂unitIntervalMeasure, P s) {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ∀ᵐ s, s ∈ uIoc 0 y → P s := by
  rw [uIoc_of_le hy0]
  have h_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) 1), P s := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact h
  have h_sub : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) y), P s :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hy1) h_ioc
  exact (ae_restrict_iff' measurableSet_Ioc).mp h_sub

/-- `z ∈ L²((0, 1)²)` belongs to `L²(0, 1; H¹(0, 1))` iff it possesses a weak `y`-derivative
`zy ∈ L²((0, 1)²)` and boundary traces `z₀, z₁ ∈ L²(0, 1)` at `y = 0` and `y = 1` linked by
the fundamental theorem of calculus in `y`. -/
def IsH1Delay (z : L2SquareSpace) : Prop :=
  ∃ (zy : L2SquareSpace) (z0 z1 : L2Space),
    (∀ᵐ p ∂unitSquareMeasure, z p = z0 p.1 + ∫ s in (0 : ℝ)..p.2, zy (p.1, s)) ∧
    (∀ᵐ x ∂unitIntervalMeasure, z1 x = z0 x + ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s))

@[simp]
theorem isH1Delay_iff (z : L2SquareSpace) :
    IsH1Delay z ↔ ∃ (zy : L2SquareSpace) (z0 z1 : L2Space),
      (∀ᵐ p ∂unitSquareMeasure, z p = z0 p.1 + ∫ s in (0 : ℝ)..p.2, zy (p.1, s)) ∧
      (∀ᵐ x ∂unitIntervalMeasure, z1 x = z0 x + ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s)) :=
  Iff.rfl

/-- Helper: upgrade slicewise a.e. equality on `L2SquareSpace` to product a.e. equality. -/
private lemma ae_prod_of_ae_ae_lp {f g : L2SquareSpace}
    (h : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, f (x, y) = g (x, y)) :
    f =ᵐ[unitSquareMeasure] g := by
  have hmf := Lp.aestronglyMeasurable f
  have hmg := Lp.aestronglyMeasurable g
  let mf := hmf.mk f
  let mg := hmg.mk g
  have hmeas : MeasurableSet {p : ℝ × ℝ | mf p = mg p} :=
    measurableSet_eq_fun hmf.stronglyMeasurable_mk.measurable hmg.stronglyMeasurable_mk.measurable
  have hae_m : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, mf (x, y) = mg (x, y) := by
    have h1 : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, f (x, y) = mf (x, y) := by
      have hae := hmf.ae_eq_mk
      exact Measure.ae_ae_of_ae_prod hae
    have h2 : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, g (x, y) = mg (x, y) := by
      have hae := hmg.ae_eq_mk
      exact Measure.ae_ae_of_ae_prod hae
    filter_upwards [h, h1, h2] with x hx h1x h2x
    filter_upwards [hx, h1x, h2x] with y hy h1y h2y
    rw [← h1y, ← h2y, hy]
  have hm_prod : mf =ᵐ[unitSquareMeasure] mg := by
    rw [unitSquareMeasure_def]
    exact (Measure.ae_prod_iff_ae_ae hmeas).mpr hae_m
  exact hmf.ae_eq_mk.trans (hm_prod.trans hmg.ae_eq_mk.symm)

/-- Helper: every `h ∈ L²(0, 1)` and `c₀ ∈ ℝ` define a `W^{1,2}(0, 1)` function whose continuous
representative is `y ↦ c₀ + ∫₀ʸ h(s) ds`, weak derivative is `h`, and endpoint traces are
`(c₀, c₀ + ∫₀¹ h(s) ds)`. -/
private lemma exists_w1p_primitive (h : L2Space) (c₀ : ℝ) :
    ∃ u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value u =ᵐ[unitIntervalMeasure] (fun y => c₀ + ∫ s in (0 : ℝ)..y, h s) ∧
      TauCeti.W1p.gradient u = h ∧
      TauCeti.W1p.intervalTraceL zero_lt_one u = (c₀, c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) := by
  let g : ℝ → ℝ := fun y => c₀ + ∫ s in (0 : ℝ)..y, h s
  have hint_h : IntegrableOn h (Ioo (0 : ℝ) 1) := (Lp.memLp h).integrable (by norm_num)
  have hg_cont : ContinuousOn g (Icc 0 1) := by
    refine continuousOn_const.add ?_
    simpa using TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hint_h (left_mem_Icc.2 zero_le_one)
  have hg_memLp : MemLp g 2 unitIntervalMeasure := by
    have hmeas : AEStronglyMeasurable g unitIntervalMeasure :=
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
  have hD_memLp : MemLp D 2 unitIntervalMeasure :=
    (Lp.memLp h).of_le
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable h))
      (ae_of_all _ fun y => by
        refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
        simp [D, mul_comm])
  obtain ⟨u, hu_val, hu_grad_ae⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hg_memLp hD_memLp hw_fderiv
  have hu_grad : TauCeti.W1p.gradient u = h := by
    refine Lp.ext (?_ : (TauCeti.W1p.gradient u : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (h : ℝ → ℝ))
    filter_upwards [hu_grad_ae] with y hy
    rw [hy]
    have hdual : (InnerProductSpace.toDual ℝ ℝ) (h y) = D y :=
      ContinuousLinearMap.ext fun v => by simp [D]
    rw [← hdual, LinearIsometryEquiv.symm_apply_apply]
  let gC : C(Icc (0 : ℝ) 1, ℝ) := ⟨(Icc (0 : ℝ) 1).domRestrict g, hg_cont.domRestrict⟩
  have hrep_eq : TauCeti.W1p.intervalRepresentativeL zero_lt_one u = gC := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff zero_lt_one]
    filter_upwards [hu_val, ae_restrict_mem measurableSet_Ioo] with y hy hyIoo
    rw [hy]
    have hproj : projIcc 0 1 zero_le_one y = ⟨y, Ioo_subset_Icc_self hyIoo⟩ :=
      projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hyIoo)
    rw [hproj]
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

/-- 1D Newton–Leibniz identity for `g(y) = c₀ + ∫₀ʸ h(s) ds` with `h ∈ L²(0, 1)`. -/
private lemma integral_mul_primitive_eq (h : L2Space) (c₀ : ℝ) :
    2 * ∫ y in Ioo (0 : ℝ) 1, h y * (c₀ + ∫ s in (0 : ℝ)..y, h s) =
      (c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) ^ 2 - c₀ ^ 2 := by
  obtain ⟨u, hu_val, hu_grad, htr⟩ := exists_w1p_primitive h c₀
  have hibp := TauCeti.W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub zero_lt_one u u
  rw [htr] at hibp
  have hae1 : (fun y => TauCeti.W1p.intervalRepresentativeL zero_lt_one u
      (projIcc 0 1 zero_le_one y) * TauCeti.W1p.gradient u y) =ᵐ[unitIntervalMeasure]
      fun y => h y * (c₀ + ∫ s in (0 : ℝ)..y, h s) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u,
      hu_val] with y h1 h2
    rw [← h1, h2, hu_grad, mul_comm]
    rfl
  have hae2 : (fun y => TauCeti.W1p.gradient u y *
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        (projIcc 0 1 zero_le_one y)) =ᵐ[unitIntervalMeasure]
      fun y => h y * (c₀ + ∫ s in (0 : ℝ)..y, h s) := by
    filter_upwards [TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one u,
      hu_val] with y h1 h2
    rw [← h1, h2, hu_grad]
    rfl
  have hint_y : ∫ y in (0 : ℝ)..1, TauCeti.W1p.gradient u y *
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y) =
      ∫ y in Ioo (0 : ℝ) 1, h y * (c₀ + ∫ s in (0 : ℝ)..y, h s) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae hae2
  have hI : ∫ y in Ioo (0 : ℝ) 1, h y * (c₀ + ∫ s in (0 : ℝ)..y, h s) =
      (c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) ^ 2 - c₀ ^ 2 -
        ∫ y in Ioo (0 : ℝ) 1, h y * (c₀ + ∫ s in (0 : ℝ)..y, h s) := by
    calc ∫ y in Ioo (0 : ℝ) 1, h y * (c₀ + ∫ s in (0 : ℝ)..y, h s)
        = ∫ y in Ioo (0 : ℝ) 1,
            TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y) *
              TauCeti.W1p.gradient u y := integral_congr_ae hae1.symm
      _ = ∫ y in (0 : ℝ)..1,
            TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y) *
              TauCeti.W1p.gradient u y := by
            rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      _ = (c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) * (c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) -
            c₀ * c₀ - ∫ y in (0 : ℝ)..1,
              TauCeti.W1p.gradient u y *
                TauCeti.W1p.intervalRepresentativeL zero_lt_one u (projIcc 0 1 zero_le_one y) :=
            hibp
      _ = (c₀ + ∫ s in (0 : ℝ)..(1 : ℝ), h s) ^ 2 - c₀ ^ 2 -
            ∫ y in Ioo (0 : ℝ) 1, h y * (c₀ + ∫ s in (0 : ℝ)..y, h s) := by
            rw [hint_y]
            ring
  linarith

/-- If `c₀ + ∫₀ʸ h(s) ds = 0` a.e. on `(0, 1)` for `h ∈ L²(0, 1)`, then `h = 0` and `c₀ = 0`. -/
private lemma eq_zero_of_primitive_ae_eq_zero {h : L2Space} {c₀ : ℝ}
    (h0 : ∀ᵐ y ∂unitIntervalMeasure, (0 : ℝ) = c₀ + ∫ s in (0 : ℝ)..y, h s) :
    h = 0 ∧ c₀ = 0 := by
  have hint_h : IntegrableOn h (Ioo (0 : ℝ) 1) := (Lp.memLp h).integrable (by norm_num)
  have hcont : ContinuousOn (fun y => c₀ + ∫ s in (0 : ℝ)..y, h s) (Icc 0 1) := by
    refine continuousOn_const.add ?_
    simpa using TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hint_h (left_mem_Icc.2 zero_le_one)
  have hall : ∀ y ∈ Icc (0 : ℝ) 1, c₀ + ∫ s in (0 : ℝ)..y, h s = 0 := by
    intro y hy
    by_contra hne
    have hnhds : {t ∈ Icc (0 : ℝ) 1 | c₀ + ∫ s in (0 : ℝ)..t, h s ≠ 0} ∈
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
            have hle1 : max (1 / 2) (1 - r / 2) ≤ 1 := max_le (by norm_num) (by linarith)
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
      refine measure_mono_null (fun t ht => ?_) h0
      have hmem := hUsub ⟨ht.1, Ioo_subset_Icc_self ht.2⟩
      exact fun heq => hmem.2 heq.symm
    exact hpos.ne' hzero
  have hc0 : c₀ = 0 := by
    have := hall 0 (left_mem_Icc.2 zero_le_one)
    simpa using this
  have hprim0 : ∀ y ∈ Icc (0 : ℝ) 1, ∫ s in (0 : ℝ)..y, h s = 0 := by
    intro y hy
    have := hall y hy
    linarith
  have hsin : ∀ k : ℕ, 0 < k →
      ∫ t in (0 : ℝ)..1, h t * Real.sin (k * π * (t - 0) / (1 - 0)) = 0 := by
    intro k _
    have hint_iv : IntervalIntegrable h volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
      exact hint_h
    let φ : ℝ → ℝ := fun t => Real.sin (k * π * t)
    have hφ : ContDiff ℝ 1 φ := by
      unfold φ; fun_prop
    have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
      zero_le_one hφ hint_iv
    have hlhs : ∫ t in (0 : ℝ)..1, deriv φ t • ∫ s in (0 : ℝ)..t, h s = 0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      rw [uIcc_of_le zero_le_one] at ht
      rw [hprim0 t ht, smul_zero]
    have hφ1 : φ 1 = 0 := by simp [φ, Real.sin_nat_mul_pi]
    rw [hlhs, hφ1, zero_smul, zero_sub] at hibp
    have hibp' : ∫ t in (0 : ℝ)..1, φ t • h t = 0 := neg_eq_zero.mp hibp.symm
    refine (intervalIntegral.integral_congr fun t _ => ?_).trans hibp'
    simp [φ, smul_eq_mul, mul_comm]
  have hint_ioc : IntegrableOn (h : ℝ → ℝ) (Ioc 0 1) volume := by
    rw [IntegrableOn, ← restrict_Ioo_eq_restrict_Ioc]
    exact hint_h
  have hae_ioc := TauCeti.ae_eq_zero_of_forall_integral_mul_sin_eq_zero hint_ioc hsin
  have hh0 : h = 0 := by
    ext
    have hae_ioo : (h : ℝ → ℝ) =ᵐ[unitIntervalMeasure] 0 := by
      change (h : ℝ → ℝ) =ᵐ[volume.restrict (Ioo 0 1)] 0
      rw [restrict_Ioo_eq_restrict_Ioc]
      exact hae_ioc
    filter_upwards [hae_ioo, Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x h1 h2
    exact h1.trans (h2.trans (Pi.zero_apply x)).symm
  exact ⟨hh0, hc0⟩

/-- Helper: for any `f ∈ L²((0, 1)²)`, a.e. `x`-slice `y ↦ f(x, y)` is strongly measurable. -/
private lemma ae_snd_measurable_of_prod (f : L2SquareSpace) :
    ∀ᵐ x ∂unitIntervalMeasure,
      AEStronglyMeasurable (fun y => f (x, y)) unitIntervalMeasure := by
  have hm := Lp.aestronglyMeasurable f
  have hae := hm.ae_eq_mk
  filter_upwards [Measure.ae_ae_of_ae_prod hae] with x hx
  have hmeas : StronglyMeasurable (fun y => hm.mk f (x, y)) :=
    hm.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id)
  exact hmeas.aestronglyMeasurable.congr (hx.mono fun y hy => hy.symm)

/-- Weak `y`-derivative `z_y ∈ L²((0, 1)²)` of `z ∈ L²(0, 1; H¹(0, 1))` (totalized to `0`
otherwise). -/
def delayDerivY (z : L2SquareSpace) : L2SquareSpace := by
  classical
  exact if h : IsH1Delay z then Classical.choose h else 0

/-- Trace `z(·, 0) ∈ L²(0, 1)` of `z ∈ L²(0, 1; H¹(0, 1))` at `y = 0`. -/
def delayTraceZero (z : L2SquareSpace) : L2Space := by
  classical
  exact if h : IsH1Delay z then Classical.choose (Classical.choose_spec h) else 0

/-- Trace `z(·, 1) ∈ L²(0, 1)` of `z ∈ L²(0, 1; H¹(0, 1))` at `y = 1`. -/
def delayTraceOne (z : L2SquareSpace) : L2Space := by
  classical
  exact if h : IsH1Delay z then
    Classical.choose (Classical.choose_spec (Classical.choose_spec h)) else 0

theorem delayDerivY_spec {z : L2SquareSpace} (hz : IsH1Delay z) :
    (∀ᵐ p ∂unitSquareMeasure,
      z p = delayTraceZero z p.1 + ∫ s in (0 : ℝ)..p.2, delayDerivY z (p.1, s)) ∧
    (∀ᵐ x ∂unitIntervalMeasure,
      delayTraceOne z x = delayTraceZero z x + ∫ s in (0 : ℝ)..(1 : ℝ), delayDerivY z (x, s)) := by
  classical
  simp only [delayDerivY, delayTraceZero, delayTraceOne, hz, ↓reduceDIte]
  exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hz))

/-- Uniqueness of `(delayDerivY, delayTraceZero, delayTraceOne)` from the FTC specification. -/
theorem delayDerivY_eq_of_spec {z zy : L2SquareSpace} {z0 z1 : L2Space}
    (h1 : ∀ᵐ p ∂unitSquareMeasure, z p = z0 p.1 + ∫ s in (0 : ℝ)..p.2, zy (p.1, s))
    (h2 : ∀ᵐ x ∂unitIntervalMeasure, z1 x = z0 x + ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s)) :
    delayDerivY z = zy ∧ delayTraceZero z = z0 ∧ delayTraceOne z = z1 := by
  have hz : IsH1Delay z := ⟨zy, z0, z1, h1, h2⟩
  obtain ⟨hs1, hs2⟩ := delayDerivY_spec hz
  have hzy_sq : Integrable (fun p : ℝ × ℝ => (delayDerivY z - zy) p ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayDerivY z - zy)).norm.integrable_sq
  have hzy_int : Integrable (fun p : ℝ × ℝ => delayDerivY z p) unitSquareMeasure :=
    (Lp.memLp (delayDerivY z)).integrable (by norm_num)
  have hzy'_int : Integrable (fun p : ℝ × ℝ => zy p) unitSquareMeasure :=
    (Lp.memLp zy).integrable (by norm_num)
  have hsub_ae : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      (delayDerivY z - zy) (x, y) = delayDerivY z (x, y) - zy (x, y) := by
    have hprod := Lp.coeFn_sub (delayDerivY z) zy
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
    filter_upwards [hx] with y hy
    exact hy.trans (Pi.sub_apply _ _ _)
  have hs1' : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      z (x, y) = delayTraceZero z x + ∫ s in (0 : ℝ)..y, delayDerivY z (x, s) :=
    Measure.ae_ae_of_ae_prod hs1
  have h1' : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      z (x, y) = z0 x + ∫ s in (0 : ℝ)..y, zy (x, s) := Measure.ae_ae_of_ae_prod h1
  have hi1 : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => delayDerivY z (x, y)) unitIntervalMeasure := hzy_int.prod_right_ae
  have hi2 : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => zy (x, y)) unitIntervalMeasure := hzy'_int.prod_right_ae
  have hslice_sq : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => (delayDerivY z - zy) (x, y) ^ 2) unitIntervalMeasure :=
    hzy_sq.prod_right_ae
  have hslice_meas := ae_snd_measurable_of_prod (delayDerivY z - zy)
  have hslice_zero : ∀ᵐ x ∂unitIntervalMeasure,
      (∀ᵐ y ∂unitIntervalMeasure, (delayDerivY z - zy) (x, y) = 0) ∧
        (delayTraceZero z - z0) x = 0 ∧ (delayTraceOne z - z1) x = 0 := by
    filter_upwards [hs1', h1', hi1, hi2, hsub_ae, Lp.coeFn_sub (delayTraceZero z) z0,
      hs2, h2, Lp.coeFn_sub (delayTraceOne z) z1, hslice_sq, hslice_meas] with
      x a1 a2 i1 i2 hsuby hsub0 b1 b2 hsub1 hsq hm
    have hmem : MemLp (fun y => (delayDerivY z - zy) (x, y)) 2 unitIntervalMeasure := by
      rw [memLp_two_iff_integrable_sq hm]; exact hsq
    let hxL2 : L2Space := hmem.toLp (fun y => (delayDerivY z - zy) (x, y))
    have hhx : ∀ y ∈ Ioo (0 : ℝ) 1,
        ∫ s in (0 : ℝ)..y, hxL2 s = ∫ s in (0 : ℝ)..y, (delayDerivY z - zy) (x, s) := by
      intro y hyIoo
      exact intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD hmem.coeFn_toLp hyIoo.1.le hyIoo.2.le)
    have hy' : ∀ᵐ y ∂unitIntervalMeasure,
        (0 : ℝ) = (delayTraceZero z - z0) x + ∫ s in (0 : ℝ)..y, hxL2 s := by
      filter_upwards [a1, a2, ae_restrict_mem measurableSet_Ioo] with y hy1 hy2 hyIoo
      have hsub_int : ∫ s in (0 : ℝ)..y, (delayDerivY z - zy) (x, s) =
          (∫ s in (0 : ℝ)..y, delayDerivY z (x, s)) - (∫ s in (0 : ℝ)..y, zy (x, s)) := by
        rw [intervalIntegral.integral_congr_ae
          (ae_uIoc_of_ae_unitIntervalD hsuby hyIoo.1.le hyIoo.2.le)]
        have j1 : IntervalIntegrable (fun s => delayDerivY z (x, s)) volume 0 y := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hyIoo.1.le]
          exact i1.mono_measure (Measure.restrict_mono
            (fun s (hs : s ∈ Ioo (0 : ℝ) y) => (⟨hs.1, hs.2.trans hyIoo.2⟩ : s ∈ Ioo (0 : ℝ) 1))
            le_rfl)
        have j2 : IntervalIntegrable (fun s => zy (x, s)) volume 0 y := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hyIoo.1.le]
          exact i2.mono_measure (Measure.restrict_mono
            (fun s (hs : s ∈ Ioo (0 : ℝ) y) => (⟨hs.1, hs.2.trans hyIoo.2⟩ : s ∈ Ioo (0 : ℝ) 1))
            le_rfl)
        exact intervalIntegral.integral_sub j1 j2
      rw [hhx y hyIoo, hsub0, Pi.sub_apply, hsub_int]
      linarith
    obtain ⟨hxL2_zero, hz0_x⟩ := eq_zero_of_primitive_ae_eq_zero hy'
    have hzy_x : ∀ᵐ y ∂unitIntervalMeasure, (delayDerivY z - zy) (x, y) = 0 := by
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with y ha hb
      have hval : hxL2 y = 0 := by rw [hxL2_zero, hb, Pi.zero_apply]
      exact ha.symm.trans hval
    have hint1 : ∫ s in (0 : ℝ)..(1 : ℝ), (delayDerivY z - zy) (x, s) = 0 := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      change ∫ s, (delayDerivY z - zy) (x, s) ∂unitIntervalMeasure = 0
      rw [integral_congr_ae hzy_x, integral_zero]
    have hsub1_int : ∫ s in (0 : ℝ)..(1 : ℝ), (delayDerivY z - zy) (x, s) =
        (∫ s in (0 : ℝ)..(1 : ℝ), delayDerivY z (x, s)) -
          (∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s)) := by
      rw [intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD hsuby zero_le_one le_rfl)]
      have j1 : IntervalIntegrable (fun s => delayDerivY z (x, s)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact i1
      have j2 : IntervalIntegrable (fun s => zy (x, s)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact i2
      exact intervalIntegral.integral_sub j1 j2
    have hz1_x : (delayTraceOne z - z1) x = 0 := by
      rw [hsub1, Pi.sub_apply]
      have hd0 : delayTraceZero z x - z0 x = 0 := by
        rw [← Pi.sub_apply, ← hsub0]; exact hz0_x
      linarith [hint1, hsub1_int]
    exact ⟨hzy_x, hz0_x, hz1_x⟩
  have hzy_eq : delayDerivY z = zy := by
    suffices h : delayDerivY z - zy = 0 from sub_eq_zero.mp h
    ext
    refine ae_prod_of_ae_ae_lp ?_
    have h0p := Lp.coeFn_zero ℝ 2 unitSquareMeasure
    filter_upwards [hslice_zero, Measure.ae_ae_of_ae_prod h0p] with x hx h0x
    filter_upwards [hx.1, h0x] with y hy1 hy2
    exact hy1.trans hy2.symm
  have hz0_eq : delayTraceZero z = z0 := by
    suffices h : delayTraceZero z - z0 = 0 from sub_eq_zero.mp h
    ext
    filter_upwards [hslice_zero, Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx h0x
    exact hx.2.1.trans (h0x.trans (Pi.zero_apply x)).symm
  have hz1_eq : delayTraceOne z = z1 := by
    suffices h : delayTraceOne z - z1 = 0 from sub_eq_zero.mp h
    ext
    filter_upwards [hslice_zero, Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx h0x
    exact hx.2.2.trans (h0x.trans (Pi.zero_apply x)).symm
  exact ⟨hzy_eq, hz0_eq, hz1_eq⟩

/-- Helper: if `Q (x, y)` holds for every `y ∈ (0, 1)` whenever `x` lies outside a
`unitIntervalMeasure`-null set, then `Q p` holds `unitSquareMeasure`-almost everywhere. -/
private lemma ae_prod_of_ae_fst_Ioo {Q : ℝ × ℝ → Prop}
    (h : ∀ᵐ x ∂unitIntervalMeasure, ∀ y ∈ Ioo (0 : ℝ) 1, Q (x, y)) :
    ∀ᵐ p ∂unitSquareMeasure, Q p := by
  let S := toMeasurable unitIntervalMeasure {x | ¬ ∀ y ∈ Ioo (0 : ℝ) 1, Q (x, y)}
  have hS_null : unitIntervalMeasure S = 0 := by
    rw [measure_toMeasurable, ae_iff] at *
    exact h
  have hprod_null : unitSquareMeasure (S ×ˢ univ ∪ univ ×ˢ (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
    refine measure_union_null ?_ ?_
    · rw [unitSquareMeasure_def]; rw [Measure.prod_prod, hS_null, zero_mul]
    · rw [unitSquareMeasure_def]; rw [Measure.prod_prod]
      have h2 : unitIntervalMeasure (Ioo (0 : ℝ) 1)ᶜ = 0 := by
        rw [unitIntervalMeasure_def]
        rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
      rw [h2, mul_zero]
  rw [Filter.Eventually, mem_ae_iff]
  refine measure_mono_null (fun p hp => ?_) hprod_null
  simp only [mem_compl_iff, mem_ofPred_eq, mem_union, mem_prod, mem_univ,
    and_true, true_and] at hp ⊢
  by_cases hy : p.2 ∈ Ioo (0 : ℝ) 1
  · exact Or.inl (subset_toMeasurable _ _ fun hall => hp (hall p.2 hy))
  · exact Or.inr hy

private lemma isH1Delay_zero_aux :
    (∀ᵐ p ∂unitSquareMeasure,
      (0 : L2SquareSpace) p = (0 : L2Space) p.1 +
        ∫ s in (0 : ℝ)..p.2, (0 : L2SquareSpace) (p.1, s)) ∧
    (∀ᵐ x ∂unitIntervalMeasure,
      (0 : L2Space) x = (0 : L2Space) x +
        ∫ s in (0 : ℝ)..(1 : ℝ), (0 : L2SquareSpace) (x, s)) := by
  have hzy0 : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      (0 : L2SquareSpace) (x, y) = 0 := by
    have h0p := Lp.coeFn_zero ℝ 2 unitSquareMeasure
    filter_upwards [Measure.ae_ae_of_ae_prod h0p] with x hx
    filter_upwards [hx] with y hy
    exact hy.trans (Pi.zero_apply _)
  have hint_all : ∀ᵐ p ∂unitSquareMeasure,
      (0 : L2Space) p.1 + ∫ s in (0 : ℝ)..p.2, (0 : L2SquareSpace) (p.1, s) = 0 := by
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [hzy0, Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx h0x y hyIoo
    have hint0 : ∫ s in (0 : ℝ)..y, (0 : L2SquareSpace) (x, s) = 0 := by
      rw [intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD hx hyIoo.1.le hyIoo.2.le)]
      simp only [intervalIntegral.integral_zero]
    rw [h0x, Pi.zero_apply, hint0, add_zero]
  refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 unitSquareMeasure, hint_all] with p hp h2
    rw [hp, Pi.zero_apply, h2]
  · filter_upwards [hzy0, Lp.coeFn_zero ℝ 2 unitIntervalMeasure] with x hx h0x
    have hint0 : ∫ s in (0 : ℝ)..(1 : ℝ), (0 : L2SquareSpace) (x, s) = 0 := by
      rw [intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD hx zero_le_one le_rfl)]
      simp only [intervalIntegral.integral_zero]
    rw [h0x, Pi.zero_apply, hint0, add_zero]

theorem isH1Delay_zero : IsH1Delay 0 :=
  ⟨0, 0, 0, isH1Delay_zero_aux.1, isH1Delay_zero_aux.2⟩

theorem delayDerivY_zero : delayDerivY 0 = 0 :=
  (delayDerivY_eq_of_spec isH1Delay_zero_aux.1 isH1Delay_zero_aux.2).1

theorem delayTraceZero_zero : delayTraceZero 0 = 0 :=
  (delayDerivY_eq_of_spec isH1Delay_zero_aux.1 isH1Delay_zero_aux.2).2.1

theorem delayTraceOne_zero : delayTraceOne 0 = 0 :=
  (delayDerivY_eq_of_spec isH1Delay_zero_aux.1 isH1Delay_zero_aux.2).2.2

private lemma isH1Delay_add_aux {z w : L2SquareSpace} (hz : IsH1Delay z) (hw : IsH1Delay w) :
    (∀ᵐ p ∂unitSquareMeasure,
      (z + w) p = (delayTraceZero z + delayTraceZero w) p.1 +
        ∫ s in (0 : ℝ)..p.2, (delayDerivY z + delayDerivY w) (p.1, s)) ∧
    (∀ᵐ x ∂unitIntervalMeasure,
      (delayTraceOne z + delayTraceOne w) x = (delayTraceZero z + delayTraceZero w) x +
        ∫ s in (0 : ℝ)..(1 : ℝ), (delayDerivY z + delayDerivY w) (x, s)) := by
  obtain ⟨hz1, hz2⟩ := delayDerivY_spec hz
  obtain ⟨hw1, hw2⟩ := delayDerivY_spec hw
  have hi1 : Integrable (fun p : ℝ × ℝ => delayDerivY z p) unitSquareMeasure :=
    (Lp.memLp (delayDerivY z)).integrable (by norm_num)
  have hi2 : Integrable (fun p : ℝ × ℝ => delayDerivY w p) unitSquareMeasure :=
    (Lp.memLp (delayDerivY w)).integrable (by norm_num)
  have hi1' : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => delayDerivY z (x, y)) unitIntervalMeasure := hi1.prod_right_ae
  have hi2' : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => delayDerivY w (x, y)) unitIntervalMeasure := hi2.prod_right_ae
  have hsuby : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      (delayDerivY z + delayDerivY w) (x, y) = delayDerivY z (x, y) + delayDerivY w (x, y) := by
    have hprod := Lp.coeFn_add (delayDerivY z) (delayDerivY w)
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
    filter_upwards [hx] with y hy
    exact hy.trans (Pi.add_apply _ _ _)
  have hint_prod : ∀ᵐ p ∂unitSquareMeasure,
      ∫ s in (0 : ℝ)..p.2, (delayDerivY z + delayDerivY w) (p.1, s) =
        (∫ s in (0 : ℝ)..p.2, delayDerivY z (p.1, s)) +
          (∫ s in (0 : ℝ)..p.2, delayDerivY w (p.1, s)) := by
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [hsuby, hi1', hi2'] with x a4 i1 i2 y hyIoo
    rw [intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_unitIntervalD a4 hyIoo.1.le hyIoo.2.le)]
    have j1 : IntervalIntegrable (fun s => delayDerivY z (x, s)) volume 0 y := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hyIoo.1.le]
      exact i1.mono_measure (Measure.restrict_mono
        (fun s (hs : s ∈ Ioo (0 : ℝ) y) => (⟨hs.1, hs.2.trans hyIoo.2⟩ : s ∈ Ioo (0 : ℝ) 1))
        le_rfl)
    have j2 : IntervalIntegrable (fun s => delayDerivY w (x, s)) volume 0 y := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hyIoo.1.le]
      exact i2.mono_measure (Measure.restrict_mono
        (fun s (hs : s ∈ Ioo (0 : ℝ) y) => (⟨hs.1, hs.2.trans hyIoo.2⟩ : s ∈ Ioo (0 : ℝ) 1))
        le_rfl)
    exact intervalIntegral.integral_add j1 j2
  have hz0_prod : ∀ᵐ p ∂unitSquareMeasure,
      (delayTraceZero z + delayTraceZero w) p.1 =
        delayTraceZero z p.1 + delayTraceZero w p.1 := by
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [Lp.coeFn_add (delayTraceZero z) (delayTraceZero w)] with x hx _ _
    rw [hx, Pi.add_apply]
  refine ⟨?_, ?_⟩
  · filter_upwards [hz1, hw1, Lp.coeFn_add z w, hz0_prod, hint_prod] with p hpz hpw hzw h0 hi
    rw [hzw, Pi.add_apply, h0, hi, hpz, hpw]
    ring
  · filter_upwards [hz2, hw2, hsuby, hi1', hi2',
      Lp.coeFn_add (delayTraceZero z) (delayTraceZero w),
      Lp.coeFn_add (delayTraceOne z) (delayTraceOne w)] with x b1 b2 a4 i1 i2 a0 a1
    have hint_add : ∫ s in (0 : ℝ)..(1 : ℝ), (delayDerivY z + delayDerivY w) (x, s) =
        (∫ s in (0 : ℝ)..(1 : ℝ), delayDerivY z (x, s)) +
          (∫ s in (0 : ℝ)..(1 : ℝ), delayDerivY w (x, s)) := by
      rw [intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD a4 zero_le_one le_rfl)]
      have j1 : IntervalIntegrable (fun s => delayDerivY z (x, s)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact i1
      have j2 : IntervalIntegrable (fun s => delayDerivY w (x, s)) volume 0 1 := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]; exact i2
      exact intervalIntegral.integral_add j1 j2
    rw [a1, Pi.add_apply, a0, Pi.add_apply, hint_add, b1, b2]
    ring

theorem isH1Delay_add {z w : L2SquareSpace} (hz : IsH1Delay z) (hw : IsH1Delay w) :
    IsH1Delay (z + w) :=
  ⟨delayDerivY z + delayDerivY w, delayTraceZero z + delayTraceZero w,
    delayTraceOne z + delayTraceOne w, (isH1Delay_add_aux hz hw).1, (isH1Delay_add_aux hz hw).2⟩

theorem delayDerivY_add {z w : L2SquareSpace} (hz : IsH1Delay z) (hw : IsH1Delay w) :
    delayDerivY (z + w) = delayDerivY z + delayDerivY w :=
  (delayDerivY_eq_of_spec (isH1Delay_add_aux hz hw).1 (isH1Delay_add_aux hz hw).2).1

theorem delayTraceZero_add {z w : L2SquareSpace} (hz : IsH1Delay z) (hw : IsH1Delay w) :
    delayTraceZero (z + w) = delayTraceZero z + delayTraceZero w :=
  (delayDerivY_eq_of_spec (isH1Delay_add_aux hz hw).1 (isH1Delay_add_aux hz hw).2).2.1

theorem delayTraceOne_add {z w : L2SquareSpace} (hz : IsH1Delay z) (hw : IsH1Delay w) :
    delayTraceOne (z + w) = delayTraceOne z + delayTraceOne w :=
  (delayDerivY_eq_of_spec (isH1Delay_add_aux hz hw).1 (isH1Delay_add_aux hz hw).2).2.2

private lemma isH1Delay_smul_aux (c : ℝ) {z : L2SquareSpace} (hz : IsH1Delay z) :
    (∀ᵐ p ∂unitSquareMeasure,
      (c • z) p = (c • delayTraceZero z) p.1 +
        ∫ s in (0 : ℝ)..p.2, (c • delayDerivY z) (p.1, s)) ∧
    (∀ᵐ x ∂unitIntervalMeasure,
      (c • delayTraceOne z) x = (c • delayTraceZero z) x +
        ∫ s in (0 : ℝ)..(1 : ℝ), (c • delayDerivY z) (x, s)) := by
  obtain ⟨hz1, hz2⟩ := delayDerivY_spec hz
  have hsuby : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      (c • delayDerivY z) (x, y) = c * delayDerivY z (x, y) := by
    have hprod := Lp.coeFn_smul c (delayDerivY z)
    filter_upwards [Measure.ae_ae_of_ae_prod hprod] with x hx
    filter_upwards [hx] with y hy
    exact hy.trans (Pi.smul_apply c (delayDerivY z) (x, y) ▸ smul_eq_mul c _)
  have hint_prod : ∀ᵐ p ∂unitSquareMeasure,
      ∫ s in (0 : ℝ)..p.2, (c • delayDerivY z) (p.1, s) =
        c * ∫ s in (0 : ℝ)..p.2, delayDerivY z (p.1, s) := by
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [hsuby] with x a3 y hyIoo
    rw [intervalIntegral.integral_congr_ae
      (ae_uIoc_of_ae_unitIntervalD a3 hyIoo.1.le hyIoo.2.le),
      intervalIntegral.integral_const_mul]
  have hz0_prod : ∀ᵐ p ∂unitSquareMeasure,
      (c • delayTraceZero z) p.1 = c * delayTraceZero z p.1 := by
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [Lp.coeFn_smul c (delayTraceZero z)] with x hx _ _
    rw [hx, Pi.smul_apply, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · filter_upwards [hz1, Lp.coeFn_smul c z, hz0_prod, hint_prod] with p hpz hcz h0 hi
    rw [hcz, Pi.smul_apply, smul_eq_mul, h0, hi, hpz]
    ring
  · filter_upwards [hz2, hsuby, Lp.coeFn_smul c (delayTraceZero z),
      Lp.coeFn_smul c (delayTraceOne z)] with x b1 a3 a0 a1
    have hint_smul : ∫ s in (0 : ℝ)..(1 : ℝ), (c • delayDerivY z) (x, s) =
        c * ∫ s in (0 : ℝ)..(1 : ℝ), delayDerivY z (x, s) := by
      rw [intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD a3 zero_le_one le_rfl),
        intervalIntegral.integral_const_mul]
    rw [a1, Pi.smul_apply, smul_eq_mul, a0, Pi.smul_apply, smul_eq_mul, hint_smul, b1]
    ring

theorem isH1Delay_smul (c : ℝ) {z : L2SquareSpace} (hz : IsH1Delay z) :
    IsH1Delay (c • z) :=
  ⟨c • delayDerivY z, c • delayTraceZero z, c • delayTraceOne z,
    (isH1Delay_smul_aux c hz).1, (isH1Delay_smul_aux c hz).2⟩

theorem delayDerivY_smul (c : ℝ) {z : L2SquareSpace} (hz : IsH1Delay z) :
    delayDerivY (c • z) = c • delayDerivY z :=
  (delayDerivY_eq_of_spec (isH1Delay_smul_aux c hz).1 (isH1Delay_smul_aux c hz).2).1

theorem delayTraceZero_smul (c : ℝ) {z : L2SquareSpace} (hz : IsH1Delay z) :
    delayTraceZero (c • z) = c • delayTraceZero z :=
  (delayDerivY_eq_of_spec (isH1Delay_smul_aux c hz).1 (isH1Delay_smul_aux c hz).2).2.1

theorem delayTraceOne_smul (c : ℝ) {z : L2SquareSpace} (hz : IsH1Delay z) :
    delayTraceOne (c • z) = c • delayTraceOne z :=
  (delayDerivY_eq_of_spec (isH1Delay_smul_aux c hz).1 (isH1Delay_smul_aux c hz).2).2.2

/-- **2D `y`-integration by parts on `L²(0, 1; H¹(0, 1))`**:
`2 ∫₀¹ ∫₀¹ z_y(x, y) z(x, y) dy dx = ∫₀¹ z(x, 1)² dx - ∫₀¹ z(x, 0)² dx`. -/
theorem delay_ibp_y {z : L2SquareSpace} (hz : IsH1Delay z) :
    2 * ∫ p, delayDerivY z p * z p ∂unitSquareMeasure =
      (∫ x in Ioo (0 : ℝ) 1, (delayTraceOne z x) ^ 2) -
        (∫ x in Ioo (0 : ℝ) 1, (delayTraceZero z x) ^ 2) := by
  obtain ⟨hs1, hs2⟩ := delayDerivY_spec hz
  have hint_prod : Integrable (fun p : ℝ × ℝ => delayDerivY z p * z p) unitSquareMeasure :=
    (Lp.memLp (delayDerivY z)).integrable_mul (Lp.memLp z)
  have hzy_sq : Integrable (fun p : ℝ × ℝ => (delayDerivY z p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayDerivY z)).norm.integrable_sq
  have hslice_sq : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => (delayDerivY z (x, y)) ^ 2) unitIntervalMeasure := hzy_sq.prod_right_ae
  have hslice_meas := ae_snd_measurable_of_prod (delayDerivY z)
  have hs1' : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      z (x, y) = delayTraceZero z x + ∫ s in (0 : ℝ)..y, delayDerivY z (x, s) :=
    Measure.ae_ae_of_ae_prod hs1
  have hint_z1 : Integrable (fun x => (delayTraceOne z x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayTraceOne z)).norm.integrable_sq
  have hint_z0 : Integrable (fun x => (delayTraceZero z x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (delayTraceZero z)).norm.integrable_sq
  have hae_x : ∀ᵐ x ∂unitIntervalMeasure,
      2 * ∫ y in Ioo (0 : ℝ) 1, delayDerivY z (x, y) * z (x, y) =
        (delayTraceOne z x) ^ 2 - (delayTraceZero z x) ^ 2 := by
    filter_upwards [hslice_sq, hslice_meas, hs1', hs2] with x hsq hm hy hz1
    have hmem : MemLp (fun y => delayDerivY z (x, y)) 2 unitIntervalMeasure := by
      rw [memLp_two_iff_integrable_sq hm]
      exact hsq
    let hxL2 : L2Space := hmem.toLp (fun y => delayDerivY z (x, y))
    have hhx : ∀ y ∈ Ioo (0 : ℝ) 1,
        ∫ s in (0 : ℝ)..y, hxL2 s = ∫ s in (0 : ℝ)..y, delayDerivY z (x, s) := by
      intro y hyIoo
      exact intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD hmem.coeFn_toLp hyIoo.1.le hyIoo.2.le)
    have hhx1 : ∫ s in (0 : ℝ)..(1 : ℝ), hxL2 s = ∫ s in (0 : ℝ)..(1 : ℝ), delayDerivY z (x, s) :=
      intervalIntegral.integral_congr_ae
        (ae_uIoc_of_ae_unitIntervalD hmem.coeFn_toLp zero_le_one le_rfl)
    have hae_y : (fun y => delayDerivY z (x, y) * z (x, y)) =ᵐ[unitIntervalMeasure]
        fun y => hxL2 y * (delayTraceZero z x + ∫ s in (0 : ℝ)..y, hxL2 s) := by
      filter_upwards [hmem.coeFn_toLp, hy, ae_restrict_mem measurableSet_Ioo] with y h1' h2' hyIoo
      rw [h1', h2', hhx y hyIoo]
    change 2 * (∫ y, delayDerivY z (x, y) * z (x, y) ∂unitIntervalMeasure) = _
    rw [integral_congr_ae hae_y]
    change 2 * (∫ y in Ioo (0 : ℝ) 1, hxL2 y * (delayTraceZero z x + ∫ s in (0 : ℝ)..y, hxL2 s)) = _
    rw [integral_mul_primitive_eq hxL2 (delayTraceZero z x), hhx1, ← hz1]
  have hprod_eq : (∫ p, delayDerivY z p * z p ∂unitSquareMeasure) =
      ∫ x in Ioo (0 : ℝ) 1, ∫ y in Ioo (0 : ℝ) 1, delayDerivY z (x, y) * z (x, y) := by
    have hprod_int : (∫ p, delayDerivY z p * z p ∂(unitIntervalMeasure.prod unitIntervalMeasure)) =
        ∫ x, ∫ y, delayDerivY z (x, y) * z (x, y) ∂unitIntervalMeasure ∂unitIntervalMeasure :=
      integral_prod _ hint_prod
    exact hprod_int
  rw [hprod_eq]
  change (2 * ∫ x, (∫ y in Ioo (0 : ℝ) 1, delayDerivY z (x, y) * z (x, y)) ∂unitIntervalMeasure) = _
  rw [← integral_const_mul, integral_congr_ae hae_x]
  change ∫ x, ((delayTraceOne z x) ^ 2 - (delayTraceZero z x) ^ 2) ∂unitIntervalMeasure = _
  rw [integral_sub hint_z1 hint_z0]
  rfl

/-- **Primitive in `y` on `(0, 1)²` (`\eqref{3:13}`)**: given `z₀ ∈ L²(0, 1)` and
`zy ∈ L²((0, 1)²)`, there exists `z ∈ L²(0, 1; H¹(0, 1))` with `z(x, 0) = z₀(x)`,
`z_y(x, y) = zy(x, y)`, and `z(x, 1) = z₀(x) + ∫₀¹ zy(x, s) ds`. -/
theorem exists_delay_primitive_of_l2 (z0 : L2Space) (zy : L2SquareSpace) :
    ∃ z : L2SquareSpace,
      IsH1Delay z ∧
      delayDerivY z = zy ∧
      delayTraceZero z = z0 ∧
      (∀ᵐ p ∂unitSquareMeasure, z p = z0 p.1 + ∫ s in (0 : ℝ)..p.2, zy (p.1, s)) ∧
      (∀ᵐ x ∂unitIntervalMeasure,
        delayTraceOne z x = z0 x + ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s)) := by
  let mz := (Lp.aestronglyMeasurable z0).mk z0
  let mzy := (Lp.aestronglyMeasurable zy).mk zy
  have hmz_meas : StronglyMeasurable mz := (Lp.aestronglyMeasurable z0).stronglyMeasurable_mk
  have hmzy_meas : StronglyMeasurable mzy := (Lp.aestronglyMeasurable zy).stronglyMeasurable_mk
  let K : (ℝ × ℝ) × ℝ → ℝ := fun q => if q.2 < q.1.2 then mzy (q.1.1, q.2) else 0
  have hK_meas : StronglyMeasurable K := by
    refine StronglyMeasurable.ite
      (isOpen_lt continuous_snd (continuous_snd.comp continuous_fst)).measurableSet ?_
      stronglyMeasurable_const
    exact hmzy_meas.comp_measurable
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  let prim_mk : ℝ × ℝ → ℝ := fun p => ∫ s in Ioo (0 : ℝ) 1, K (p, s)
  have hprim_meas : StronglyMeasurable prim_mk :=
    hK_meas.integral_prod_right' (ν := unitIntervalMeasure)
  let g_mk : ℝ × ℝ → ℝ := fun p => mz p.1 + prim_mk p
  have hg_mk_meas : StronglyMeasurable g_mk :=
    (hmz_meas.comp_measurable measurable_fst).add hprim_meas
  let g : ℝ × ℝ → ℝ := fun p => z0 p.1 + ∫ s in (0 : ℝ)..p.2, zy (p.1, s)
  have hzy_int : Integrable (fun p : ℝ × ℝ => zy p) unitSquareMeasure :=
    (Lp.memLp zy).integrable (by norm_num)
  have hzy_sq : Integrable (fun p : ℝ × ℝ => (zy p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp zy).norm.integrable_sq
  have hae_mzy : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure, zy (x, y) = mzy (x, y) := by
    have hae := (Lp.aestronglyMeasurable zy).ae_eq_mk
    exact Measure.ae_ae_of_ae_prod hae
  have hi_zy : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => zy (x, y)) unitIntervalMeasure := hzy_int.prod_right_ae
  have hsq_zy : ∀ᵐ x ∂unitIntervalMeasure,
      Integrable (fun y => (zy (x, y)) ^ 2) unitIntervalMeasure := hzy_sq.prod_right_ae
  have hae_g : g =ᵐ[unitSquareMeasure] g_mk := by
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [(Lp.aestronglyMeasurable z0).ae_eq_mk, hae_mzy, hi_zy] with
      x hz0x hmzyx hix y hyIoo
    have hint1 : (∫ s in (0 : ℝ)..y, zy (x, s)) = ∫ s in (0 : ℝ)..y, mzy (x, s) :=
      intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_unitIntervalD hmzyx hyIoo.1.le hyIoo.2.le)
    have hint2 : (∫ s in (0 : ℝ)..y, mzy (x, s)) = prim_mk (x, y) := by
      rw [intervalIntegral.integral_of_le hyIoo.1.le, integral_Ioc_eq_integral_Ioo]
      dsimp only [prim_mk, K]
      set Sy : Set ℝ := {s : ℝ | s < y}
      have hSy : MeasurableSet Sy := (isOpen_lt continuous_id continuous_const).measurableSet
      have hsub : Ioo (0 : ℝ) y = Sy ∩ Ioo (0 : ℝ) 1 := by
        ext s
        simp only [Sy, mem_Ioo, mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2, h.1, h.2.trans hyIoo.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
      have hind : (fun s => if s < y then mzy (x, s) else 0) =
          Sy.indicator (fun s => mzy (x, s)) := by
        ext s; simp only [Sy, Set.indicator_apply, Set.mem_ofPred_eq]
      rw [hind, integral_indicator hSy, Measure.restrict_restrict hSy, ← hsub]
    dsimp only [g, g_mk]
    rw [hz0x, hint1, hint2]
  have hg_meas : AEStronglyMeasurable g unitSquareMeasure :=
    hg_mk_meas.aestronglyMeasurable.congr hae_g.symm
  have hslice_bound : ∀ᵐ x ∂unitIntervalMeasure, ∀ y ∈ Ioo (0 : ℝ) 1,
      (g (x, y)) ^ 2 ≤ 2 * (z0 x) ^ 2 + 2 * ∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2 := by
    filter_upwards [hi_zy, hsq_zy] with x hix hsqx y hyIoo
    have habs : |∫ s in (0 : ℝ)..y, zy (x, s)| ≤ ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)| := by
      rw [intervalIntegral.integral_of_le hyIoo.1.le, integral_Ioc_eq_integral_Ioo]
      calc |∫ s in Ioo (0 : ℝ) y, zy (x, s)|
          ≤ ∫ s in Ioo (0 : ℝ) y, |zy (x, s)| := by
            simpa [Real.norm_eq_abs] using
              (norm_integral_le_integral_norm (fun s => zy (x, s)) :
                ‖∫ s in Ioo (0 : ℝ) y, zy (x, s)‖ ≤ ∫ s in Ioo (0 : ℝ) y, ‖zy (x, s)‖)
        _ ≤ ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)| :=
            setIntegral_mono_set hix.norm (ae_of_all _ fun _ => abs_nonneg _)
              (ae_of_all _ fun s hs => ⟨hs.1, hs.2.trans hyIoo.2⟩)
    have hcs : (∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 ≤ ∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2 := by
      have hvar : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, (|zy (x, s)| - ∫ t in Ioo (0 : ℝ) 1, |zy (x, t)|) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      set m : ℝ := ∫ t in Ioo (0 : ℝ) 1, |zy (x, t)|
      have hexp : Integrable (fun s => (‖zy (x, s)‖ - m) ^ 2) unitIntervalMeasure := by
        have heq : (fun s => (‖zy (x, s)‖ - m) ^ 2) =
            fun s => (zy (x, s)) ^ 2 - 2 * m * ‖zy (x, s)‖ + m ^ 2 := by
          ext s; rw [Real.norm_eq_abs, sub_sq, sq_abs]; ring
        rw [heq]
        exact (hsqx.sub (hix.norm.const_mul (2 * m))).add (integrable_const (m ^ 2))
      have hint_exp : ∫ s in Ioo (0 : ℝ) 1, (|zy (x, s)| - m) ^ 2 =
          (∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2) - m ^ 2 := by
        have hcongr : (fun s => (|zy (x, s)| - m) ^ 2) =ᵐ[unitIntervalMeasure]
            ((fun s => (zy (x, s)) ^ 2) + (-(fun s => 2 * m * ‖zy (x, s)‖) + fun _ => m ^ 2)) :=
          ae_of_all _ fun s => by
            simp only [Pi.add_apply, Pi.neg_apply, Real.norm_eq_abs, sub_sq, sq_abs]; ring
        have hint_eq : ∫ s in Ioo (0 : ℝ) 1, (|zy (x, s)| - m) ^ 2 =
            ∫ s, (((fun s => (zy (x, s)) ^ 2) +
              (-(fun s => 2 * m * ‖zy (x, s)‖) + fun _ => m ^ 2)) : ℝ → ℝ) s
              ∂unitIntervalMeasure :=
          integral_congr_ae hcongr
        have hint_tail : Integrable (fun s => -(2 * m * ‖zy (x, s)‖) + m ^ 2) unitIntervalMeasure :=
          (hix.norm.const_mul (2 * m)).neg.add (integrable_const (m ^ 2))
        have hint_cm : Integrable (fun _ : ℝ => m ^ 2) unitIntervalMeasure :=
          integrable_const (m ^ 2)
        rw [hint_eq]
        dsimp only [Pi.add_apply, Pi.neg_apply]
        rw [integral_add hsqx hint_tail,
          integral_add (f := fun s => -(2 * m * ‖zy (x, s)‖)) (g := fun _ => m ^ 2)
            (hix.norm.const_mul (2 * m)).neg hint_cm,
          integral_neg, integral_const_mul, integral_const,
          Measure.real, unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo,
          sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
        simp only [Real.norm_eq_abs]
        change (∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2) + (-(2 * m * m) + m ^ 2) = _
        ring
      linarith
    have htri : |g (x, y)| ≤ |z0 x| + ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)| :=
      (abs_add_le _ _).trans (add_le_add le_rfl habs)
    have hsq1 : (g (x, y)) ^ 2 ≤ (|z0 x| + ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 := by
      rw [← sq_abs (g (x, y))]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hsq2 : (|z0 x| + ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 ≤
        2 * |z0 x| ^ 2 + 2 * (∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 := by
      nlinarith [sq_nonneg (|z0 x| - ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|)]
    rw [sq_abs] at hsq2
    linarith
  let B : ℝ → ℝ := fun x => 2 * (z0 x) ^ 2 + 2 * ∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2
  have hB_int : Integrable B unitIntervalMeasure := by
    have hz0_sq : Integrable (fun x => (z0 x) ^ 2) unitIntervalMeasure := by
      simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z0).norm.integrable_sq
    have hzy_proj : Integrable
        (fun x => ∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2) unitIntervalMeasure := by
      exact hzy_sq.integral_prod_left
    exact (hz0_sq.const_mul 2).add (hzy_proj.const_mul 2)
  have hB_prod_int : Integrable (fun p : ℝ × ℝ => B p.1) unitSquareMeasure := by
    rw [unitSquareMeasure_def]
    exact hB_int.comp_fst (ν := unitIntervalMeasure)
  have hg_memLp : MemLp g 2 unitSquareMeasure := by
    rw [memLp_two_iff_integrable_sq hg_meas]
    refine hB_prod_int.mono' (hg_meas.pow 2) ?_
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [hslice_bound] with x hx y hyIoo
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hx y hyIoo
  let g1 : ℝ → ℝ := fun x => z0 x + ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s)
  have hg1_meas : AEStronglyMeasurable g1 unitIntervalMeasure := by
    have hprim1 : AEStronglyMeasurable (fun x => ∫ s in Ioo (0 : ℝ) 1, mzy (x, s))
        unitIntervalMeasure :=
      (hmzy_meas.integral_prod_right' (ν := unitIntervalMeasure)).aestronglyMeasurable
    have hae1 : g1 =ᵐ[unitIntervalMeasure] fun x => mz x + ∫ s in Ioo (0 : ℝ) 1, mzy (x, s) := by
      filter_upwards [(Lp.aestronglyMeasurable z0).ae_eq_mk, hae_mzy] with x hz0x hmzyx
      dsimp only [g1]
      rw [hz0x, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      congr 1
      exact integral_congr_ae hmzyx
    exact (hmz_meas.aestronglyMeasurable.add hprim1).congr hae1.symm
  have hg1_memLp : MemLp g1 2 unitIntervalMeasure := by
    rw [memLp_two_iff_integrable_sq hg1_meas]
    refine hB_int.mono' (hg1_meas.pow 2) ?_
    filter_upwards [hi_zy, hsq_zy] with x hix hsqx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have habs : |∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s)| ≤ ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)| := by
      rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
      simpa [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (fun s => zy (x, s)) :
          ‖∫ s in Ioo (0 : ℝ) 1, zy (x, s)‖ ≤ ∫ s in Ioo (0 : ℝ) 1, ‖zy (x, s)‖)
    have hcs : (∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 ≤ ∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2 := by
      have hvar : 0 ≤ ∫ s in Ioo (0 : ℝ) 1, (|zy (x, s)| - ∫ t in Ioo (0 : ℝ) 1, |zy (x, t)|) ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      set m : ℝ := ∫ t in Ioo (0 : ℝ) 1, |zy (x, t)|
      have hexp : Integrable (fun s => (‖zy (x, s)‖ - m) ^ 2) unitIntervalMeasure := by
        have heq : (fun s => (‖zy (x, s)‖ - m) ^ 2) =
            fun s => (zy (x, s)) ^ 2 - 2 * m * ‖zy (x, s)‖ + m ^ 2 := by
          ext s; rw [Real.norm_eq_abs, sub_sq, sq_abs]; ring
        rw [heq]
        exact (hsqx.sub (hix.norm.const_mul (2 * m))).add (integrable_const (m ^ 2))
      have hint_exp : ∫ s in Ioo (0 : ℝ) 1, (|zy (x, s)| - m) ^ 2 =
          (∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2) - m ^ 2 := by
        have hcongr : (fun s => (|zy (x, s)| - m) ^ 2) =ᵐ[unitIntervalMeasure]
            ((fun s => (zy (x, s)) ^ 2) + (-(fun s => 2 * m * ‖zy (x, s)‖) + fun _ => m ^ 2)) :=
          ae_of_all _ fun s => by
            simp only [Pi.add_apply, Pi.neg_apply, Real.norm_eq_abs, sub_sq, sq_abs]; ring
        have hint_eq : ∫ s in Ioo (0 : ℝ) 1, (|zy (x, s)| - m) ^ 2 =
            ∫ s, (((fun s => (zy (x, s)) ^ 2) +
              (-(fun s => 2 * m * ‖zy (x, s)‖) + fun _ => m ^ 2)) : ℝ → ℝ) s
              ∂unitIntervalMeasure :=
          integral_congr_ae hcongr
        have hint_tail : Integrable (fun s => -(2 * m * ‖zy (x, s)‖) + m ^ 2) unitIntervalMeasure :=
          (hix.norm.const_mul (2 * m)).neg.add (integrable_const (m ^ 2))
        have hint_cm : Integrable (fun _ : ℝ => m ^ 2) unitIntervalMeasure :=
          integrable_const (m ^ 2)
        rw [hint_eq]
        dsimp only [Pi.add_apply, Pi.neg_apply]
        rw [integral_add hsqx hint_tail,
          integral_add (f := fun s => -(2 * m * ‖zy (x, s)‖)) (g := fun _ => m ^ 2)
            (hix.norm.const_mul (2 * m)).neg hint_cm,
          integral_neg, integral_const_mul, integral_const,
          Measure.real, unitIntervalMeasure_def, Measure.restrict_apply_univ, Real.volume_Ioo,
          sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
        simp only [Real.norm_eq_abs]
        change (∫ s in Ioo (0 : ℝ) 1, (zy (x, s)) ^ 2) + (-(2 * m * m) + m ^ 2) = _
        ring
      linarith
    have htri : |g1 x| ≤ |z0 x| + ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)| :=
      (abs_add_le _ _).trans (add_le_add le_rfl habs)
    have hsq1 : (g1 x) ^ 2 ≤ (|z0 x| + ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 := by
      rw [← sq_abs (g1 x)]
      exact pow_le_pow_left₀ (abs_nonneg _) htri 2
    have hsq2 : (|z0 x| + ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 ≤
        2 * |z0 x| ^ 2 + 2 * (∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|) ^ 2 := by
      nlinarith [sq_nonneg (|z0 x| - ∫ s in Ioo (0 : ℝ) 1, |zy (x, s)|)]
    rw [sq_abs] at hsq2
    linarith
  let z : L2SquareSpace := hg_memLp.toLp g
  let z1 : L2Space := hg1_memLp.toLp g1
  have h1 : ∀ᵐ p ∂unitSquareMeasure, z p = z0 p.1 + ∫ s in (0 : ℝ)..p.2, zy (p.1, s) :=
    hg_memLp.coeFn_toLp
  have h2 : ∀ᵐ x ∂unitIntervalMeasure, z1 x = z0 x + ∫ s in (0 : ℝ)..(1 : ℝ), zy (x, s) :=
    hg1_memLp.coeFn_toLp
  obtain ⟨hzy_eq, hz0_eq, hz1_eq⟩ := delayDerivY_eq_of_spec h1 h2
  refine ⟨z, ⟨zy, z0, z1, h1, h2⟩, hzy_eq, hz0_eq, h1, ?_⟩
  have hcongr : (delayTraceOne z : ℝ → ℝ) =ᵐ[unitIntervalMeasure] (z1 : ℝ → ℝ) := by
    rw [hz1_eq]
  filter_upwards [h2, hcongr] with x hx1 hx2
  rw [hx2, hx1]

/-- **Boundary-trace lifting with small `L²((0, 1)²)` norm**: for any `z₀ ∈ L²(0, 1)` and
`0 < ε < 1`, there exists `z ∈ L²(0, 1; H¹(0, 1))` with `z(·, 0) = z₀` and
`‖z‖_{L²((0, 1)²)} ≤ √ε ‖z₀‖_{L²(0, 1)}`. -/
theorem exists_delay_cutoff_boundary (z0 : L2Space) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ z : L2SquareSpace,
      IsH1Delay z ∧ delayTraceZero z = z0 ∧ ‖z‖ ≤ Real.sqrt ε * ‖z0‖ := by
  let mz := (Lp.aestronglyMeasurable z0).mk z0
  have hmz_meas : StronglyMeasurable mz := (Lp.aestronglyMeasurable z0).stronglyMeasurable_mk
  let zy_raw : ℝ × ℝ → ℝ := fun p => if p.2 < ε then (-ε⁻¹) * z0 p.1 else 0
  let zy_mk : ℝ × ℝ → ℝ := fun p => if p.2 < ε then (-ε⁻¹) * mz p.1 else 0
  have hzy_mk_meas : StronglyMeasurable zy_mk :=
    StronglyMeasurable.ite (isOpen_lt continuous_snd continuous_const).measurableSet
      (stronglyMeasurable_const.mul (hmz_meas.comp_measurable measurable_fst))
      stronglyMeasurable_const
  have hae_zy : zy_raw =ᵐ[unitSquareMeasure] zy_mk := by
    refine ae_prod_of_ae_fst_Ioo ?_
    filter_upwards [(Lp.aestronglyMeasurable z0).ae_eq_mk] with x hx y _
    dsimp only [zy_raw, zy_mk]
    split_ifs with hlt
    · rw [hx]
    · rfl
  have hzy_meas : AEStronglyMeasurable zy_raw unitSquareMeasure :=
    hzy_mk_meas.aestronglyMeasurable.congr hae_zy.symm
  have hz0_sq : Integrable (fun x => (z0 x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z0).norm.integrable_sq
  have hzy_memLp : MemLp zy_raw 2 unitSquareMeasure := by
    rw [memLp_two_iff_integrable_sq hzy_meas]
    refine ((hz0_sq.const_mul (ε⁻¹ ^ 2)).comp_fst (μ := unitIntervalMeasure)
      (ν := unitIntervalMeasure)).mono' (hzy_meas.pow 2) ?_
    refine ae_of_all _ fun p => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [zy_raw]
    split_ifs
    · have heq : (-ε⁻¹ * z0 p.1) ^ 2 = ε⁻¹ ^ 2 * (z0 p.1) ^ 2 := by ring
      rw [heq]
    · rw [zero_pow two_ne_zero]
      positivity
  let zy : L2SquareSpace := hzy_memLp.toLp zy_raw
  obtain ⟨z, hzH1, _, hz0_eq, hz_ae, _⟩ := exists_delay_primitive_of_l2 z0 zy
  have hae_zy_prod : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
      zy (x, y) = zy_raw (x, y) := by
    have hprod := hzy_memLp.coeFn_toLp
    exact Measure.ae_ae_of_ae_prod hprod
  have hz_bound : ∀ᵐ p ∂unitSquareMeasure,
      (z p) ^ 2 ≤ (z0 p.1) ^ 2 * (if p.2 < ε then (1 : ℝ) else 0) := by
    have hz_xy : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
        z (x, y) = z0 x + ∫ s in (0 : ℝ)..y, zy (x, s) := Measure.ae_ae_of_ae_prod hz_ae
    let mzz := (Lp.aestronglyMeasurable z).mk z
    have hmzz_meas : Measurable mzz := (Lp.aestronglyMeasurable z).stronglyMeasurable_mk.measurable
    have hmz_meas' : Measurable mz := (Lp.aestronglyMeasurable z0).stronglyMeasurable_mk.measurable
    have hind_meas : Measurable (fun y : ℝ => if y < ε then (1 : ℝ) else 0) :=
      Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet
        measurable_const measurable_const
    have hmeas_mk : MeasurableSet
        {p : ℝ × ℝ | (mzz p) ^ 2 ≤ (mz p.1) ^ 2 * (if p.2 < ε then (1 : ℝ) else 0)} :=
      measurableSet_le (hmzz_meas.pow_const 2)
        ((hmz_meas'.comp measurable_fst).pow_const 2 |>.mul (hind_meas.comp measurable_snd))
    have hae_mzz : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
        z (x, y) = mzz (x, y) := by
      have hae := (Lp.aestronglyMeasurable z).ae_eq_mk
      exact Measure.ae_ae_of_ae_prod hae
    have hae_xy_mk : ∀ᵐ x ∂unitIntervalMeasure, ∀ᵐ y ∂unitIntervalMeasure,
        (mzz (x, y)) ^ 2 ≤ (mz x) ^ 2 * (if y < ε then (1 : ℝ) else 0) := by
      filter_upwards [hz_xy, hae_zy_prod, hae_mzz,
        (Lp.aestronglyMeasurable z0).ae_eq_mk] with x hx hzyx hmzzx hmz0x
      filter_upwards [hx, hzyx, hmzzx, ae_restrict_mem measurableSet_Ioo] with
        y hzy_eq _ hmzz_eq hyIoo
      dsimp only [mz]
      rw [← hmzz_eq, ← hmz0x]
      have hint_eq : ∫ s in (0 : ℝ)..y, zy (x, s) = ∫ s in (0 : ℝ)..y, zy_raw (x, s) :=
        intervalIntegral.integral_congr_ae (ae_uIoc_of_ae_unitIntervalD hzyx hyIoo.1.le hyIoo.2.le)
      rw [hzy_eq, hint_eq]
      by_cases hyε : y < ε
      · have h1 : ∫ s in (0 : ℝ)..y, zy_raw (x, s) = y * ((-ε⁻¹) * z0 x) := by
          rw [intervalIntegral.integral_of_le hyIoo.1.le, integral_Ioc_eq_integral_Ioo]
          have hcongr : EqOn (fun s => zy_raw (x, s)) (fun _ => (-ε⁻¹) * z0 x) (Ioo 0 y) := by
            intro s hs
            dsimp only [zy_raw]
            simp only [hs.2.trans hyε, ↓reduceIte]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
            Real.volume_real_Ioo_of_le hyIoo.1.le, sub_zero, smul_eq_mul]
        rw [h1]
        simp only [hyε, ↓reduceIte, mul_one]
        have hfac : z0 x + y * ((-ε⁻¹) * z0 x) = (1 - y * ε⁻¹) * z0 x := by ring
        rw [hfac, mul_pow]
        have h0 : 0 ≤ 1 - y * ε⁻¹ := by
          have : y * ε⁻¹ ≤ 1 := (mul_inv_le_iff₀ hε0).mpr (by linarith)
          linarith
        have h1' : 1 - y * ε⁻¹ ≤ 1 := by
          have : 0 ≤ y * ε⁻¹ := mul_nonneg hyIoo.1.le (inv_nonneg.mpr hε0.le)
          linarith
        have hsq1 : (1 - y * ε⁻¹) ^ 2 ≤ 1 := by nlinarith
        exact (mul_le_mul_of_nonneg_right hsq1 (sq_nonneg _)).trans_eq (one_mul _)
      · rw [not_lt] at hyε
        have hε_le_y : ε ≤ y := hyε
        have hi1 : IntervalIntegrable (fun s => zy_raw (x, s)) volume 0 ε := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hε0.le]
          have hcongr : EqOn (fun s => zy_raw (x, s)) (fun _ => (-ε⁻¹) * z0 x) (Ioo 0 ε) := by
            intro s hs; dsimp only [zy_raw]; simp only [hs.2, ↓reduceIte]
          exact (integrableOn_const (hs := by simp [Real.volume_Ioo])).congr_fun
            hcongr.symm measurableSet_Ioo
        have hi2 : IntervalIntegrable (fun s => zy_raw (x, s)) volume ε y := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hε_le_y]
          have hcongr : EqOn (fun s => zy_raw (x, s)) (fun _ => (0 : ℝ)) (Ioo ε y) := by
            intro s hs; dsimp only [zy_raw]; simp only [not_lt.mpr hs.1.le, ↓reduceIte]
          exact (integrableOn_const (hs := by simp [Real.volume_Ioo])).congr_fun
            hcongr.symm measurableSet_Ioo
        have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        have ha : ∫ s in (0 : ℝ)..ε, zy_raw (x, s) = -z0 x := by
          rw [intervalIntegral.integral_of_le hε0.le, integral_Ioc_eq_integral_Ioo]
          have hcongr : EqOn (fun s => zy_raw (x, s)) (fun _ => (-ε⁻¹) * z0 x) (Ioo 0 ε) := by
            intro s hs; dsimp only [zy_raw]; simp only [hs.2, ↓reduceIte]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_const,
            Real.volume_real_Ioo_of_le hε0.le, sub_zero, smul_eq_mul]
          field_simp [hε0.ne']
        have hb : ∫ s in ε..y, zy_raw (x, s) = 0 := by
          rw [intervalIntegral.integral_of_le hε_le_y, integral_Ioc_eq_integral_Ioo]
          have hcongr : EqOn (fun s => zy_raw (x, s)) (fun _ => (0 : ℝ)) (Ioo ε y) := by
            intro s hs; dsimp only [zy_raw]; simp only [not_lt.mpr hs.1.le, ↓reduceIte]
          rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
          exact integral_zero ℝ ℝ
        rw [← hsplit, ha, hb]
        simp only [add_zero, add_neg_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact mul_nonneg (sq_nonneg _) (by split_ifs <;> norm_num)
    have hprod_mk : ∀ᵐ p ∂unitSquareMeasure,
        (mzz p) ^ 2 ≤ (mz p.1) ^ 2 * (if p.2 < ε then (1 : ℝ) else 0) := by
      rw [unitSquareMeasure_def]
      exact (Measure.ae_prod_iff_ae_ae hmeas_mk).mpr hae_xy_mk
    have hae_z0_prod : ∀ᵐ p ∂unitSquareMeasure, z0 p.1 = mz p.1 := by
      refine ae_prod_of_ae_fst_Ioo ?_
      filter_upwards [(Lp.aestronglyMeasurable z0).ae_eq_mk] with x hx _ _
      exact hx
    filter_upwards [hprod_mk, (Lp.aestronglyMeasurable z).ae_eq_mk, hae_z0_prod] with p hp hzp hz0p
    rw [hzp, hz0p]
    exact hp
  have hz_sq_int : Integrable (fun p : ℝ × ℝ => (z p) ^ 2) unitSquareMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp z).norm.integrable_sq
  let indε : ℝ → ℝ := fun y => if y < ε then (1 : ℝ) else 0
  have hindε_int : Integrable indε unitIntervalMeasure := by
    have hmeas : Measurable indε :=
      Measurable.ite (isOpen_lt continuous_id continuous_const).measurableSet
        measurable_const measurable_const
    exact (integrable_const (1 : ℝ)).mono' hmeas.aestronglyMeasurable
      (ae_of_all _ fun y => by dsimp only [indε]; split_ifs <;> norm_num)
  have hprod_int : Integrable (fun p : ℝ × ℝ => (z0 p.1) ^ 2 * indε p.2) unitSquareMeasure := by
    rw [unitSquareMeasure_def]
    exact hz0_sq.mul_prod hindε_int
  have hnorm_sq : ‖z‖ ^ 2 ≤ ε * ‖z0‖ ^ 2 := by
    rw [l2Square_norm_sq_eq_integral]
    calc ∫ p, (z p) ^ 2 ∂unitSquareMeasure
        ≤ ∫ p, (z0 p.1) ^ 2 * indε p.2 ∂unitSquareMeasure :=
          integral_mono_ae hz_sq_int hprod_int hz_bound
      _ = (∫ x in Ioo (0 : ℝ) 1, (z0 x) ^ 2) * (∫ y in Ioo (0 : ℝ) 1, indε y) := by
          rw [unitSquareMeasure_def]
          exact integral_prod_mul (fun x => (z0 x) ^ 2) indε
      _ = ‖z0‖ ^ 2 * ε := by
          rw [← l2_norm_sq_eq_integral]
          congr 1
          set S : Set ℝ := {y : ℝ | y < ε}
          have hS : MeasurableSet S := (isOpen_lt continuous_id continuous_const).measurableSet
          have hsub : Ioo (0 : ℝ) ε = S ∩ Ioo (0 : ℝ) 1 := by
            ext y
            simp only [S, mem_Ioo, mem_inter_iff, Set.mem_ofPred_eq]
            exact ⟨fun h => ⟨h.2, h.1, h.2.trans hε1⟩, fun h => ⟨h.2.1, h.1⟩⟩
          have hind_eq : indε = S.indicator (fun _ => (1 : ℝ)) := by
            ext y; simp only [indε, S, Set.indicator_apply, Set.mem_ofPred_eq]
          change ∫ y, S.indicator (fun _ => (1 : ℝ)) y ∂(volume.restrict (Ioo (0 : ℝ) 1)) = ε
          rw [integral_indicator hS, Measure.restrict_restrict hS,
            ← hsub, setIntegral_const, Real.volume_real_Ioo_of_le hε0.le, sub_zero,
            smul_eq_mul, mul_one]
      _ = ε * ‖z0‖ ^ 2 := mul_comm _ _
  refine ⟨z, hzH1, hz0_eq, ?_⟩
  have hsq' : ‖z‖ ^ 2 ≤ (Real.sqrt ε * ‖z0‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hε0.le]
    exact hnorm_sq
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'

end Papers.arxiv_2212_03585

end
