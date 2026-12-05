module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Caggio, Filippo Dell'Oro, "Gevrey
   regularity for the Euler-Bernoulli beam equation with localized structural damping",
   arXiv:2212.07110 (arXiv:2212.07110v1), https://arxiv.org/abs/2212.07110. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07110.ResolventSystem

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Left-Boundary Curvature Resolvent Bound (`arXiv:2212.07110v1`, §5 Lemma 5.4)

Under standard Lean axioms, this module formalizes the high-frequency left-boundary curvature
estimate (`|v_{xx}(0)|` controlled by `|λ|^{-1/2} |v_{xxx}(0)|` plus `|λ|^{-3/4} (‖z‖_ℋ + ‖ẑ‖_ℋ)`)
for the imaginary-axis resolvent system on the undamped subinterval `(0, ℓ₀)` via variation of
parameters (`φ_λ`, `J_{1λ}`..`J_{4λ}`), the auxiliary transport variable `ψ_λ`, the exponential
boundary remainder `K_λ`, and single-variable integration by parts (`P_{1λ}`..`P_{3λ}`).

## Main declarations

* `Papers.arxiv_2212_07110.leftResolventRhs`, `Papers.arxiv_2212_07110.beamResolventSol_v4_eq`
* `Papers.arxiv_2212_07110.leftPhiHk`, `Papers.arxiv_2212_07110.leftJ1`..`leftJ4`,
  `Papers.arxiv_2212_07110.leftPhiHk_eval_eq_J`
* `Papers.arxiv_2212_07110.leftPsiHk`, `Papers.arxiv_2212_07110.leftK`,
  `Papers.arxiv_2212_07110.integral_exp_neg_mul_leftJ1_add_leftJ2_eq`,
  `Papers.arxiv_2212_07110.integral_exp_neg_mul_leftJ1_add_leftJ2_eq_leftK_add`
* `Papers.arxiv_2212_07110.leftP1`..`leftP3`,
  `Papers.arxiv_2212_07110.integral_exp_neg_mul_leftJ3_eq`,
  `Papers.arxiv_2212_07110.norm_integral_exp_neg_mul_leftJ3_add_leftJ4_le`
* `Papers.arxiv_2212_07110.left_d2_zero_resolvent_bound`: §5 Lemma 5.4.

## Source correspondence

* `main.tex` (`arXiv:2212.07110v1`, §5 Lemma 5.4
  `\label{POINT2similar}`, L870–1012): `leftResolventRhs`, `beamResolventSol_v4_eq`, `leftPhiHk`,
  `leftPhiHk_d2_add_abs_smul`, `leftJ1`..`leftJ4`, `leftPhiHk_eval_eq_J`, `leftPsiHk`,
  `leftPsiHk_eval_eq`, `integral_exp_neg_mul_leftJ1_add_leftJ2_eq`, `leftK`,
  `integral_exp_neg_mul_leftJ1_add_leftJ2_eq_leftK_add`, `norm_leftK_le`, `leftP1`..`leftP3`,
  `integral_exp_neg_mul_leftJ3_eq`, `norm_integral_exp_neg_mul_leftJ3_le`,
  `norm_integral_exp_neg_mul_leftJ4_le`, `norm_integral_exp_neg_mul_leftJ3_add_leftJ4_le`,
  `left_d2_zero_resolvent_bound`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2212_07110

open Filter MeasureTheory Set Sobolev TauCeti TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

/-! ### 1. Exponential Integration by Parts and Weighted `L²` Helpers -/

private lemma integral_congr_ae_of_Ioo {ℓ₀ c d : ℝ} (hac : 0 ≤ c) (hcd : c ≤ d) (hdb : d ≤ ℓ₀)
    {f g : ℝ → ℂ} (hfg : f =ᵐ[volume.restrict (Set.Ioo 0 ℓ₀)] g) :
    ∫ t in c..d, f t = ∫ t in c..d, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hfg, volume.ae_ne ℓ₀] with t ht hnℓ hI
  rw [Set.uIoc_of_le hcd] at hI
  exact ht ⟨lt_of_le_of_lt hac hI.1, lt_of_le_of_ne (hI.2.trans hdb) hnℓ⟩

private lemma hasDerivAt_cexp_linear (α : ℂ) (t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (α * (y : ℂ))) (α * Complex.exp (α * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun y : ℝ ↦ α * (y : ℂ)) α t := by
    simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul α
  exact ((Complex.hasDerivAt_exp (α * (t : ℂ))).comp t hlin).congr_deriv (mul_comm _ _)

private lemma memLp_cexp_mul {ℓ₀ : ℝ} (β : ℂ)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) :
    MemLp (fun t : ℝ ↦ Complex.exp (β * (t : ℂ)) * g t) 2
      ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) := by
  have hcont : Continuous (fun t : ℝ ↦ Complex.exp (β * (t : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ Complex.exp (β * (t : ℂ)) * g t)
      ((volume : Measure ℝ).restrict (Set.Ioo 0 ℓ₀)) :=
    hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
  change MemLp _ 2 ((volume : Measure ℝ).restrict (Set.Ioo 0 ℓ₀))
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hb : ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ).restrict (Set.Ioo 0 ℓ₀),
      ‖‖Complex.exp (β * (t : ℂ))‖ ^ 2‖ ≤ Real.exp (|β.re| * ℓ₀) ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _), Complex.norm_exp]
    refine pow_le_pow_left₀ (Real.exp_nonneg _) (Real.exp_le_exp.mpr ?_) 2
    rw [show (β * (t : ℂ)).re = β.re * t by simp]
    exact (le_abs_self _).trans <| by
      rw [abs_mul, abs_of_pos ht.1]; exact mul_le_mul_of_nonneg_left ht.2.le (abs_nonneg _)
  exact (((Lp.memLp g).norm.integrable_sq).bdd_mul (hcont.norm.pow 2).aestronglyMeasurable
    hb).congr (Filter.Eventually.of_forall fun t ↦ by simp only [Pi.pow_apply, norm_mul, mul_pow])

private lemma intervalIntegrable_cexp_mul {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (β : ℂ)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)))
    {c d : ℝ} (hc : c ∈ Set.Icc 0 ℓ₀) (hd : d ∈ Set.Icc 0 ℓ₀) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.exp (β * (t : ℂ)) * g t) volume c d := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) := ⟨by simp⟩
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hℓ₀.le).2
    ((memLp_cexp_mul β g).integrable one_le_two)).mono_set
    (Set.uIcc_subset_uIcc (Set.mem_uIcc_of_le hc.1 hc.2) (Set.mem_uIcc_of_le hd.1 hd.2))

private lemma exp_mul_hk1_sub_eq_integral {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) (α : ℂ) {c d : Set.Icc 0 ℓ₀} (hcd : c.1 ≤ d.1) :
    Complex.exp (α * (d.1 : ℂ)) * hkIterEvalL hℓ₀ zero_lt_one d u -
        Complex.exp (α * (c.1 : ℂ)) * hkIterEvalL hℓ₀ zero_lt_one c u =
      ∫ t in c.1..d.1, Complex.exp (α * (t : ℂ)) *
        (hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl u t +
          α * hkValueL (intervalOpens 0 ℓ₀) 1 u t) := by
  let Ω := intervalOpens 0 ℓ₀
  set F : ℝ → ℂ := fun t ↦ hkIterRepL hℓ₀ zero_lt_one u (Set.projIcc 0 ℓ₀ hℓ₀.le t)
  have hF_all : IsInH1Interval 0 ℓ₀ F := isInH1Interval_hkIterRepL hℓ₀ zero_lt_one u
  have hF_cd : IsInH1Interval c.1 d.1 F := by
    obtain ⟨hcF, w', hw', hmF⟩ := isInH1Interval_iff.mp hF_all
    exact isInH1Interval_iff.mpr ⟨hcF.mono (Set.Icc_subset_Icc c.2.1 d.2.2), w',
      hw'.mono (show (⟨Set.Ioo c.1 d.1, isOpen_Ioo⟩ : Opens ℝ) ≤ ⟨Set.Ioo 0 ℓ₀, isOpen_Ioo⟩ from
        Set.Ioo_subset_Ioo c.2.1 d.2.2),
      hmF.mono_measure (Measure.restrict_mono (Set.Ioo_subset_Ioo c.2.1 d.2.2) le_rfl)⟩
  set E : ℝ → ℂ := fun t ↦ Complex.exp (α * (t : ℂ))
  have hE_cd : IsInH1Interval c.1 d.1 (fun t ↦ star (E t)) :=
    (isInH1Interval_of_contDiff
      (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff))).star
  have hibp := integral_deriv_mul_star_add_mul_deriv_star hcd hF_cd hE_cd
  have hF0_ae : (hkValueL Ω 1 u : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 ℓ₀)] F := by
    simpa only [F, hkIterRepL_zero] using hkValueL_ae_eq_hkRepL hℓ₀ le_rfl u
  have hF1_ae := hF_all.ae_eq_deriv
    ((hasWeakLineDerivOn_hkIterDerivL Ω 0 1 le_rfl u).congr_ae hF0_ae)
  have h1 : ∫ t in c.1..d.1, deriv F t * star (star (E t)) =
      ∫ t in c.1..d.1, E t * hkIterDerivL Ω 1 1 le_rfl u t :=
    (integral_congr_ae_of_Ioo c.2.1 hcd d.2.2 <|
      hF1_ae.mono fun t ht ↦ by rw [ht, star_star, mul_comm]).symm
  have h2 : ∫ t in c.1..d.1, F t * star (deriv (fun y ↦ star (E y)) t) =
      ∫ t in c.1..d.1, E t * (α * hkValueL Ω 1 u t) :=
    (integral_congr_ae_of_Ioo c.2.1 hcd d.2.2 <| hF0_ae.mono fun t ht ↦ by
      rw [ht, ← deriv_star_complex,
        show (fun y ↦ star (star (E y))) = E from funext fun _ ↦ star_star _,
        (hasDerivAt_cexp_linear α t).deriv]; ring).symm
  have hint1 := intervalIntegrable_cexp_mul hℓ₀ α (hkIterDerivL Ω 1 1 le_rfl u) c.2 d.2
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ E t * (α * hkValueL Ω 1 u t)) volume c.1 d.1 := by
    simpa only [show (fun t : ℝ ↦ E t * (α * hkValueL Ω 1 u t)) =
      fun t : ℝ ↦ α * (E t * hkValueL Ω 1 u t) from funext fun _ ↦ by ring] using
      (intervalIntegrable_cexp_mul hℓ₀ α (hkValueL Ω 1 u) c.2 d.2).const_mul α
  have hFc : F c.1 = hkIterEvalL hℓ₀ zero_lt_one c u := by
    simp only [F, hkIterEvalL_def, Set.projIcc_of_mem hℓ₀.le c.2]
  have hFd : F d.1 = hkIterEvalL hℓ₀ zero_lt_one d u := by
    simp only [F, hkIterEvalL_def, Set.projIcc_of_mem hℓ₀.le d.2]
  rw [h1, h2, ← intervalIntegral.integral_add hint1 hint2, hFc, hFd, star_star, star_star,
    mul_comm _ (E d.1), mul_comm _ (E c.1)] at hibp
  simpa only [E, ← mul_add] using hibp.symm

private lemma exp_mul_hk1_sub_eq_integral_of_eq {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) (α : ℂ)
    (f : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)))
    (hf : hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl u +
      α • hkValueL (intervalOpens 0 ℓ₀) 1 u = f)
    {c d : Set.Icc 0 ℓ₀} (hcd : c.1 ≤ d.1) :
    Complex.exp (α * (d.1 : ℂ)) * hkIterEvalL hℓ₀ zero_lt_one d u -
        Complex.exp (α * (c.1 : ℂ)) * hkIterEvalL hℓ₀ zero_lt_one c u =
      ∫ t in c.1..d.1, Complex.exp (α * (t : ℂ)) * f t := by
  rw [exp_mul_hk1_sub_eq_integral hℓ₀ u α hcd, ← hf]
  refine integral_congr_ae_of_Ioo c.2.1 hcd d.2.2 ?_
  filter_upwards [Lp.coeFn_add (hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl u)
    (α • hkValueL (intervalOpens 0 ℓ₀) 1 u),
    Lp.coeFn_smul α (hkValueL (intervalOpens 0 ℓ₀) 1 u)] with t hadd hsm
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]

private lemma exp_mul_hk1_right_eq_split {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀)
    (u : HkOpen1D (intervalOpens 0 ℓ₀) 1) (hu0 : hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) u = 0)
    (α : ℂ) :
    Complex.exp (α * (ℓ₀ : ℂ)) * hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) u =
      (∫ t in (0 : ℝ)..ℓ₀,
          Complex.exp (α * (t : ℂ)) * hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl u t) +
        α * ∫ t in (0 : ℝ)..ℓ₀,
          Complex.exp (α * (t : ℂ)) * hkValueL (intervalOpens 0 ℓ₀) 1 u t := by
  let Ω := intervalOpens 0 ℓ₀
  have h := exp_mul_hk1_sub_eq_integral hℓ₀ u α (c := leftEndpt hℓ₀) (d := rightEndpt hℓ₀) hℓ₀.le
  rw [hu0, mul_zero, sub_zero, coe_leftEndpt, coe_rightEndpt] at h
  have h0m := Set.left_mem_Icc.mpr hℓ₀.le
  have hℓm := Set.right_mem_Icc.mpr hℓ₀.le
  have hI1 := intervalIntegrable_cexp_mul hℓ₀ α (hkIterDerivL Ω 1 1 le_rfl u) h0m hℓm
  have hI2 : IntervalIntegrable
      (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) * (α * hkValueL Ω 1 u t)) volume 0 ℓ₀ := by
    simpa only [show (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) * (α * hkValueL Ω 1 u t)) =
      fun t : ℝ ↦ α * (Complex.exp (α * (t : ℂ)) * hkValueL Ω 1 u t) from funext fun _ ↦ by ring]
      using (intervalIntegrable_cexp_mul hℓ₀ α (hkValueL Ω 1 u) h0m hℓm).const_mul α
  simp only [mul_add] at h
  rw [h, intervalIntegral.integral_add hI1 hI2,
    show (fun t : ℝ ↦ Complex.exp (α * (t : ℂ)) * (α * hkValueL Ω 1 u t)) =
      fun t : ℝ ↦ α * (Complex.exp (α * (t : ℂ)) * hkValueL Ω 1 u t) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul]

private lemma norm_integral_osc_lp_le {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) (sgn s : ℝ)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) :
    ‖∫ t in (0 : ℝ)..ℓ₀, Complex.exp (Complex.I * (sgn : ℂ) * (s : ℂ) * (t : ℂ)) * g t‖ ≤
      Real.sqrt ℓ₀ * ‖g‖ := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) := ⟨by simp⟩
  have hunit : ∀ t : ℝ, ‖Complex.exp (Complex.I * (sgn : ℂ) * (s : ℂ) * (t : ℂ)) * g t‖ = ‖g t‖ :=
    fun t ↦ by
      rw [norm_mul, Complex.norm_exp,
        show (Complex.I * (sgn : ℂ) * (s : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero, one_mul]
  have hlp := Lp.integral_norm_le_mul_norm g
  simp only [Measure.restrict_apply_univ, coe_intervalOpens, Real.volume_Ioo, sub_zero] at hlp
  rw [show (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 by norm_num,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hℓ₀.le, ← Real.sqrt_eq_rpow] at hlp
  calc ‖∫ t in (0 : ℝ)..ℓ₀, Complex.exp (Complex.I * (sgn : ℂ) * (s : ℂ) * (t : ℂ)) * g t‖
      ≤ ∫ t in (0 : ℝ)..ℓ₀, ‖Complex.exp (Complex.I * (sgn : ℂ) * (s : ℂ) * (t : ℂ)) * g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hℓ₀.le
    _ = ∫ t in Set.Ioo 0 ℓ₀, ‖g t‖ := by
        simp only [hunit, intervalIntegral.integral_of_le hℓ₀.le, ← restrict_Ioo_eq_restrict_Ioc]
    _ ≤ Real.sqrt ℓ₀ * ‖g‖ := hlp

private lemma norm_integral_exp_neg_lp_le_inv_sqrt {ℓ₀ s : ℝ} (hℓ₀ : 0 < ℓ₀) (hs : 0 < s)
    (g : Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀))) :
    ‖∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-(s : ℂ) * (t : ℂ)) * g t‖ ≤ (Real.sqrt s)⁻¹ * ‖g‖ := by
  let Ω := intervalOpens 0 ℓ₀
  let E : ℝ → ℝ := fun t ↦ Real.exp (-s * t)
  have hE_cont : Continuous E := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hE_mem : MemLp E 2 ((volume : Measure ℝ).restrict Ω) := by
    change MemLp E 2 (volume.restrict (Set.Ioo 0 ℓ₀))
    rw [memLp_two_iff_integrable_sq_norm hE_cont.aestronglyMeasurable]
    exact ((hE_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioo_subset_Icc_self
  let uE := hE_mem.toLp E
  let vg := (Lp.memLp g).norm.toLp (fun t ↦ ‖g t‖)
  have hinner : ∫ t in Set.Ioo 0 ℓ₀, E t * ‖g t‖ = ⟪uE, vg⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hE_mem.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with t hu hv
    change E t * ‖g t‖ = ⟪(hE_mem.toLp E) t, ((Lp.memLp g).norm.toLp (fun y ↦ ‖g y‖)) t⟫_ℝ
    rw [hu, hv, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  have hvg_norm : ‖vg‖ = ‖g‖ := by
    dsimp only [vg]; rw [Lp.norm_toLp, Lp.norm_def g, eLpNorm_norm]; exact Lp.aestronglyMeasurable g
  have huE_le : ‖uE‖ ≤ (Real.sqrt s)⁻¹ := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun y ↦ -(Real.exp (-2 * s * y) / (2 * s)))
        (Real.exp (-2 * s * t)) t := fun t ↦
      (((Real.hasDerivAt_exp _).comp t
        (((hasDerivAt_id' t).const_mul (-2 * s)).congr_deriv (mul_one _))).div_const (2 * s)).neg
        |>.congr_deriv (by field_simp [hs.ne'])
    have hsq : ‖uE‖ ^ 2 = (1 - Real.exp (-2 * s * ℓ₀)) / (2 * s) := by
      rw [← Lp.integral_norm_sq_eq_norm_sq uE]
      change ∫ t in Set.Ioo 0 ℓ₀, ‖uE t‖ ^ 2 = _
      have hc : ∫ t in Set.Ioo 0 ℓ₀, ‖uE t‖ ^ 2 = ∫ t in (0 : ℝ)..ℓ₀, Real.exp (-2 * s * t) := by
        rw [intervalIntegral.integral_of_le hℓ₀.le, ← restrict_Ioo_eq_restrict_Ioc]
        refine integral_congr_ae (hE_mem.coeFn_toLp.mono fun t ht ↦ ?_)
        change ‖(hE_mem.toLp E) t‖ ^ 2 = Real.exp (-2 * s * t)
        rw [ht, Real.norm_of_nonneg (Real.exp_nonneg _), sq, ← Real.exp_add]; congr 1; ring
      rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 ℓ₀)]
      simp only [mul_zero, Real.exp_zero]; ring
    rw [← Real.sqrt_sq (norm_nonneg uE), hsq, ← Real.sqrt_inv]
    refine Real.sqrt_le_sqrt ((div_le_div_of_nonneg_right
      (sub_le_self 1 (Real.exp_nonneg _)) (by positivity)).trans ?_)
    rw [one_div, inv_le_inv₀ (by positivity) hs]; linarith
  calc ‖∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-(s : ℂ) * (t : ℂ)) * g t‖
      ≤ ∫ t in (0 : ℝ)..ℓ₀, ‖Complex.exp (-(s : ℂ) * (t : ℂ)) * g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hℓ₀.le
    _ = ∫ t in Set.Ioo 0 ℓ₀, E t * ‖g t‖ := by
        rw [intervalIntegral.integral_of_le hℓ₀.le, ← restrict_Ioo_eq_restrict_Ioc]
        exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [E]; rw [norm_mul, Complex.norm_exp]; simp)
    _ ≤ ‖uE‖ * ‖vg‖ := by rw [hinner]; exact real_inner_le_norm uE vg
    _ ≤ (Real.sqrt s)⁻¹ * ‖g‖ := by
        rw [hvg_norm]; exact mul_le_mul_of_nonneg_right huE_le (norm_nonneg g)

private lemma norm_hkIterEvalL_two_le {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) {j : ℕ} (hj : j + 1 ≤ 2)
    (x : Set.Icc 0 ℓ₀) (u : H2Left ℓ₀ hℓ₀) :
    ‖hkIterEvalL hℓ₀ hj x u.val‖ ≤
      2 * hkGagliardoConst 0 ℓ₀ * hkClampedPoincareConst 0 ℓ₀ * ‖u‖ := by
  let Ω := intervalOpens 0 ℓ₀
  have hgn := norm_hkIterEvalL_sq_le_gagliardo hℓ₀ hj x u.val
  have h0 := norm_hkIterDerivL_le Ω j 2 (Nat.le_of_succ_le hj) u.val
  have h1 := norm_hkIterDerivL_le Ω (j + 1) 2 hj u.val
  have hC := hkGagliardoConst_pos hℓ₀
  have hP := hkClampedPoincareConst_pos 0 ℓ₀
  rw [mul_assoc ((hkGagliardoConst 0 ℓ₀) ^ 2)] at hgn
  have hprod : ‖hkIterDerivL Ω j 2 (Nat.le_of_succ_le hj) u.val‖ *
      (‖hkIterDerivL Ω j 2 (Nat.le_of_succ_le hj) u.val‖ +
        ‖hkIterDerivL Ω (j + 1) 2 hj u.val‖) ≤ 2 * ‖u.val‖ ^ 2 :=
    (mul_le_mul h0 (add_le_add h0 h1) (by positivity) (norm_nonneg _)).trans_eq (by ring)
  have hsq : ‖hkIterEvalL hℓ₀ hj x u.val‖ ^ 2 ≤ (2 * hkGagliardoConst 0 ℓ₀ * ‖u.val‖) ^ 2 :=
    (hgn.trans (mul_le_mul_of_nonneg_left hprod (sq_nonneg _))).trans
      (by nlinarith [sq_nonneg (hkGagliardoConst 0 ℓ₀ * ‖u.val‖)])
  exact (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq).trans <| by
    rw [mul_assoc (2 * hkGagliardoConst 0 ℓ₀)]
    exact mul_le_mul_of_nonneg_left (norm_val_h2Left_le u) (by positivity)

private lemma abs_mul_exp_neg_sqrt_le {ℓ₀ lam : ℝ} (hℓ₀ : 0 < ℓ₀) (hlam : 1 ≤ |lam|) :
    |lam| * Real.exp (-Real.sqrt |lam| * ℓ₀) ≤ (24 / ℓ₀ ^ 4) / |lam| ^ (3 / 4 : ℝ) := by
  set s := Real.sqrt |lam|
  have hpow := Real.pow_div_factorial_le_exp (s * ℓ₀)
    (mul_nonneg (Real.sqrt_nonneg |lam|) hℓ₀.le) 4
  rw [mul_pow, show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sq_sqrt (abs_nonneg lam),
    show (Nat.factorial 4 : ℝ) = 24 by norm_num] at hpow
  have hexp_le : Real.exp (-s * ℓ₀) ≤ 24 / (ℓ₀ ^ 4 * |lam| ^ 2) := by
    rw [neg_mul, Real.exp_neg]; exact (inv_anti₀ (by positivity) hpow).trans_eq (by field_simp)
  have hrpow_le : |lam| ^ (3 / 4 : ℝ) ≤ |lam| := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hlam (by norm_num : (3 / 4 : ℝ) ≤ 1)
  calc |lam| * Real.exp (-s * ℓ₀)
      ≤ |lam| * (24 / (ℓ₀ ^ 4 * |lam| ^ 2)) := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg lam)
    _ = (24 / ℓ₀ ^ 4) / |lam| := by field_simp [show |lam| ≠ 0 by linarith]
    _ ≤ (24 / ℓ₀ ^ 4) / |lam| ^ (3 / 4 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (by linarith) _) hrpow_le

private lemma sqrt_mul_exp_neg_sqrt_le {ℓ₀ lam : ℝ} (hℓ₀ : 0 < ℓ₀) (hlam : 1 ≤ |lam|) :
    Real.sqrt |lam| * Real.exp (-Real.sqrt |lam| * ℓ₀) ≤ (24 / ℓ₀ ^ 4) / |lam| ^ (3 / 4 : ℝ) := by
  have hs1 : 1 ≤ Real.sqrt |lam| := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlam
  have hs_le : Real.sqrt |lam| ≤ |lam| := by
    simpa only [mul_one, Real.mul_self_sqrt (abs_nonneg lam)] using
      mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg |lam|)
  exact (mul_le_mul_of_nonneg_right hs_le (Real.exp_nonneg _)).trans
    (abs_mul_exp_neg_sqrt_le hℓ₀ hlam)

private lemma exp_neg_sqrt_le_quarter {ℓ₀ lam : ℝ} (hℓ₀ : 0 < ℓ₀)
    (hlam : max 1 (9 / ℓ₀ ^ 2) ≤ |lam|) :
    Real.exp (-Real.sqrt |lam| * ℓ₀) ≤ 1 / 4 := by
  have h9 : (3 / ℓ₀) ^ 2 ≤ |lam| :=
    (show (3 / ℓ₀) ^ 2 = 9 / ℓ₀ ^ 2 by ring).trans_le ((le_max_right 1 _).trans hlam)
  have h3 : 3 / ℓ₀ ≤ Real.sqrt |lam| := by
    simpa only [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 3 / ℓ₀)] using Real.sqrt_le_sqrt h9
  have hsℓ : 3 ≤ Real.sqrt |lam| * ℓ₀ := by
    simpa only [div_mul_cancel₀ 3 hℓ₀.ne'] using mul_le_mul_of_nonneg_right h3 hℓ₀.le
  rw [neg_mul, Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity)
    ((by linarith : (4 : ℝ) ≤ Real.sqrt |lam| * ℓ₀ + 1).trans (Real.add_one_le_exp _))

private lemma one_le_norm_one_add_I_mul (sgn : ℝ) : 1 ≤ ‖(1 : ℂ) + Complex.I * (sgn : ℂ)‖ := by
  simpa only [show ((1 : ℂ) + Complex.I * (sgn : ℂ)).re = 1 by simp, abs_one] using
    Complex.abs_re_le_norm ((1 : ℂ) + Complex.I * (sgn : ℂ))

private lemma one_add_I_mul_ne_zero (sgn : ℝ) : (1 : ℂ) + Complex.I * (sgn : ℂ) ≠ 0 := fun h ↦ by
  have := one_le_norm_one_add_I_mul sgn; rw [h, norm_zero] at this; linarith

/-! ### 2. Auxiliary Variables `φ_λ`, `J_{1..4}`, `ψ_λ`, and `K_λ` -/

section LeftAuxiliary

variable {ℓ₀ ℓ : ℝ}

/-- Right-hand side `i λ v̂ + V̂ ∈ L²(0, ℓ₀)` of the eliminated fourth-order resolvent equation on
`(0, ℓ₀)`. -/
@[expose] def leftResolventRhs (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    Lp ℂ 2 ((volume : Measure ℝ).restrict (intervalOpens 0 ℓ₀)) :=
  (Complex.I * (lam : ℂ)) • hkValueL (intervalOpens 0 ℓ₀) 2 zHat.v.val + zHat.vVel

/-- Eliminated fourth-order resolvent identity `v_{xxxx} - |λ|² v = i λ v̂ + V̂` in `L²(0, ℓ₀)`. -/
theorem beamResolventSol_v4_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    let z := beamResolventSol hℓ₀ hℓ lam zHat
    hkIterDerivL (intervalOpens 0 ℓ₀) 4 4 le_rfl (domainV4 z) -
        (Complex.ofReal |lam| ^ 2) • hkValueL (intervalOpens 0 ℓ₀) 4 (domainV4 z) =
      leftResolventRhs hℓ₀ hℓ lam zHat := by
  let Ω := intervalOpens 0 ℓ₀
  set z := beamResolventSol hℓ₀ hℓ lam zHat
  have hR1 := beamResolventSol_R1s_deriv hℓ₀ hℓ lam zHat 0 (by omega)
  simp only [hkIterDerivL_zero] at hR1
  rw [domainV2_spec z, ← domainV4_spec z, hkValueL_hkLowerOrderLeL] at hR1
  have hvVel : (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel =
      (Complex.I * (lam : ℂ)) • hkValueL Ω 4 (domainV4 z) - hkValueL Ω 2 zHat.v.val :=
    eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp hR1).symm
  have hR2 := beamResolventSol_R2s hℓ₀ hℓ lam zHat
  change (Complex.I * (lam : ℂ)) • (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).vVel +
      hkIterDerivL Ω 4 4 le_rfl (domainV4 z) = zHat.vVel at hR2
  have hsq : (Complex.I * (lam : ℂ)) * (Complex.I * (lam : ℂ)) = -(Complex.ofReal |lam| ^ 2) := by
    have habs : (lam : ℂ) ^ 2 = Complex.ofReal |lam| ^ 2 := by exact_mod_cast (sq_abs lam).symm
    calc (Complex.I * (lam : ℂ)) * (Complex.I * (lam : ℂ))
        = Complex.I ^ 2 * (lam : ℂ) ^ 2 := by ring
      _ = -(Complex.ofReal |lam| ^ 2) := by rw [Complex.I_sq, habs]; ring
  rw [hvVel, smul_sub, smul_smul, hsq, neg_smul] at hR2
  dsimp only; rw [leftResolventRhs, ← hR2]; abel

/-- Second-order Sobolev combination `φ_λ = v_{xx} - |λ| v ∈ H²(0, ℓ₀)` on the undamped segment. -/
@[expose] def leftPhiHk (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    HkOpen1D (intervalOpens 0 ℓ₀) 2 :=
  let v₄ := domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)
  hkDerivL (intervalOpens 0 ℓ₀) 2 (hkDerivL (intervalOpens 0 ℓ₀) 3 v₄) -
    Complex.ofReal |lam| • hkLowerOrderLeL (intervalOpens 0 ℓ₀) 2 4 (by omega) v₄

/-- Left-endpoint value trace `φ_λ(0) = v_{xx}(0)`. -/
@[simp, grind =]
theorem leftPhiHk_eval_zero (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterEvalL hℓ₀ (by omega : 0 < 2) (leftEndpt hℓ₀) (leftPhiHk hℓ₀ hℓ lam zHat) =
      hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
        (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) := by
  rw [leftPhiHk, map_sub, map_smul, hkIterEvalL_hkLowerOrderLeL, domainV4_eval_zero,
    smul_zero, sub_zero]; rfl

/-- Left-endpoint derivative trace `φ_{λ,x}(0) = v_{xxx}(0)`. -/
@[simp, grind =]
theorem leftPhiHk_deriv_eval_zero (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterEvalL hℓ₀ (by omega : 1 < 2) (leftEndpt hℓ₀) (leftPhiHk hℓ₀ hℓ lam zHat) =
      hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀)
        (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) := by
  rw [leftPhiHk, map_sub, map_smul, hkIterEvalL_hkLowerOrderLeL, domainV4_deriv_eval_zero,
    smul_zero, sub_zero]; rfl

/-- `L²(0, ℓ₀)` value identity `φ_λ = v_{xx} - |λ| v`. -/
theorem leftPhiHk_value_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    let z := beamResolventSol hℓ₀ hℓ lam zHat
    hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) =
      hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val -
        Complex.ofReal |lam| •
          hkValueL (intervalOpens 0 ℓ₀) 2 (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val := by
  set z := beamResolventSol hℓ₀ hℓ lam zHat
  dsimp only; rw [leftPhiHk, map_sub, map_smul, domainV4_spec z]; congr 1
  rw [← domainV4_spec z, hkIterDerivL_hkLowerOrderLeL]; rfl

/-- Second-order Helmholtz-type ODE `φ_{λ,xx} + |λ| φ_λ = i λ v̂ + V̂` in `L²(0, ℓ₀)`. -/
theorem leftPhiHk_d2_add_abs_smul (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl (leftPhiHk hℓ₀ hℓ lam zHat) +
        Complex.ofReal |lam| • hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) =
      leftResolventRhs hℓ₀ hℓ lam zHat := by
  let Ω := intervalOpens 0 ℓ₀
  set v₄ := domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)
  rw [leftPhiHk, map_sub, map_smul, map_sub, map_smul,
    show hkIterDerivL Ω 2 2 le_rfl (hkDerivL Ω 2 (hkDerivL Ω 3 v₄)) =
      hkIterDerivL Ω 4 4 le_rfl v₄ from rfl,
    hkIterDerivL_hkLowerOrderLeL Ω le_rfl (by omega) v₄,
    show hkValueL Ω 2 (hkDerivL Ω 2 (hkDerivL Ω 3 v₄)) = hkIterDerivL Ω 2 4 (by omega) v₄ from rfl,
    hkValueL_hkLowerOrderLeL Ω 2 4 (by omega) v₄, smul_sub, smul_smul, ← sq,
    ← beamResolventSol_v4_eq hℓ₀ hℓ lam zHat]
  abel

/-- First homogeneous oscillatory mode `J_{1λ}(x) = (√|λ| v_{xx}(0) - i v_{xxx}(0)) e^{i√|λ| x}`. -/
@[expose] def leftJ1 (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)
    (x : ℝ) : ℂ :=
  let v₄ := domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)
  ((Real.sqrt |lam| : ℂ) * hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) v₄ -
      Complex.I * hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) v₄) *
    Complex.exp (Complex.I * (Real.sqrt |lam| : ℂ) * (x : ℂ))

/-- Second homogeneous oscillatory mode
`J_{2λ}(x) = (√|λ| v_{xx}(0) + i v_{xxx}(0)) e^{-i√|λ| x}`. -/
@[expose] def leftJ2 (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)
    (x : ℝ) : ℂ :=
  let v₄ := domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)
  ((Real.sqrt |lam| : ℂ) * hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) v₄ +
      Complex.I * hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) v₄) *
    Complex.exp (-Complex.I * (Real.sqrt |lam| : ℂ) * (x : ℂ))

/-- First variation-of-parameters integral
`J_{3λ}(x) = ∫_0^x e^{i√|λ|(s - x)} (i λ v̂(s) + V̂(s)) ds`. -/
@[expose] def leftJ3 (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)
    (x : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..x,
    Complex.exp (Complex.I * (Real.sqrt |lam| : ℂ) * ((s : ℂ) - (x : ℂ))) *
      leftResolventRhs hℓ₀ hℓ lam zHat s

/-- Second variation-of-parameters integral
`J_{4λ}(x) = -∫_0^x e^{-i√|λ|(s - x)} (i λ v̂(s) + V̂(s)) ds`. -/
@[expose] def leftJ4 (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)
    (x : ℝ) : ℂ :=
  -∫ s in (0 : ℝ)..x,
    Complex.exp (-Complex.I * (Real.sqrt |lam| : ℂ) * ((s : ℂ) - (x : ℂ))) *
      leftResolventRhs hℓ₀ hℓ lam zHat s

private def oscConv (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam sgn : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (t : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..t,
    Complex.exp (Complex.I * (sgn : ℂ) * (Real.sqrt |lam| : ℂ) * ((y : ℂ) - (t : ℂ))) *
      leftResolventRhs hℓ₀ hℓ lam zHat y

private lemma oscConv_one_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    oscConv hℓ₀ hℓ lam 1 zHat = leftJ3 hℓ₀ hℓ lam zHat := by
  ext t; simp [oscConv, leftJ3]

private lemma oscConv_neg_one_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    (fun t ↦ -oscConv hℓ₀ hℓ lam (-1) zHat t) = leftJ4 hℓ₀ hℓ lam zHat := by
  ext t; rw [oscConv, leftJ4]; congr 1; refine intervalIntegral.integral_congr fun y _ ↦ ?_
  congr 1; congr 1; push_cast; ring

private lemma continuousOn_oscConv (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam sgn : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ContinuousOn (oscConv hℓ₀ hℓ lam sgn zHat) (Set.Icc 0 ℓ₀) := by
  let β : ℂ := Complex.I * (sgn : ℂ) * (Real.sqrt |lam| : ℂ)
  have hfac : oscConv hℓ₀ hℓ lam sgn zHat = fun x : ℝ ↦
      Complex.exp (-β * (x : ℂ)) *
        ∫ t in (0 : ℝ)..x, Complex.exp (β * (t : ℂ)) * leftResolventRhs hℓ₀ hℓ lam zHat t := by
    ext x; rw [oscConv, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; dsimp only [β]; ring
  rw [hfac]
  have hI := intervalIntegrable_cexp_mul hℓ₀ β (leftResolventRhs hℓ₀ hℓ lam zHat)
    (Set.left_mem_Icc.mpr hℓ₀.le) (Set.right_mem_Icc.mpr hℓ₀.le)
  exact (Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)).continuousOn.mul
    (Set.uIcc_of_le hℓ₀.le ▸ intervalIntegral.continuousOn_primitive_interval' hI Set.left_mem_uIcc)

private lemma leftPhiHk_mode_eval (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) {sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (x : Set.Icc 0 ℓ₀) :
    let Ω := intervalOpens 0 ℓ₀
    let φ := leftPhiHk hℓ₀ hℓ lam zHat
    let μ : ℂ := Complex.I * (sgn : ℂ) * (Real.sqrt |lam| : ℂ)
    let Φ : HkOpen1D Ω 1 := hkDerivL Ω 1 φ + μ • hkLowerOrderL Ω 1 φ
    hkIterEvalL hℓ₀ zero_lt_one x Φ =
      Complex.exp (μ * (x.1 : ℂ)) *
          (hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀)
              (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) +
            μ * hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
              (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat))) +
        oscConv hℓ₀ hℓ lam (-sgn) zHat x.1 := by
  let Ω := intervalOpens 0 ℓ₀
  set φ := leftPhiHk hℓ₀ hℓ lam zHat
  let μ : ℂ := Complex.I * (sgn : ℂ) * (Real.sqrt |lam| : ℂ)
  let Φ : HkOpen1D Ω 1 := hkDerivL Ω 1 φ + μ • hkLowerOrderL Ω 1 φ
  have hμ_sq : (-μ) * μ = Complex.ofReal |lam| := by
    have hs_sq : (Real.sqrt |lam| : ℂ) ^ 2 = Complex.ofReal |lam| := by
      exact_mod_cast Real.sq_sqrt (abs_nonneg lam)
    have hsgnC : (sgn : ℂ) ^ 2 = 1 := by exact_mod_cast hsgn
    calc (-μ) * μ = -(Complex.I ^ 2) * (sgn : ℂ) ^ 2 * (Real.sqrt |lam| : ℂ) ^ 2 := by
            dsimp only [μ]; ring
      _ = Complex.ofReal |lam| := by rw [Complex.I_sq, hsgnC, hs_sq]; ring
  have hode : hkIterDerivL Ω 1 1 le_rfl Φ + (-μ) • hkValueL Ω 1 Φ =
      leftResolventRhs hℓ₀ hℓ lam zHat := by
    dsimp only [Φ]
    rw [map_add, map_smul, map_add, map_smul, hkIterDerivL_hkLowerOrderL, hkValueL_hkLowerOrderL,
      show hkIterDerivL Ω 1 1 le_rfl (hkDerivL Ω 1 φ) = hkIterDerivL Ω 2 2 le_rfl φ from rfl,
      show hkValueL Ω 1 (hkDerivL Ω 1 φ) = hkIterDerivL Ω 1 2 (by omega) φ from rfl,
      smul_add, smul_smul, hμ_sq, neg_smul, ← leftPhiHk_d2_add_abs_smul hℓ₀ hℓ lam zHat]
    abel
  have hIBP := exp_mul_hk1_sub_eq_integral_of_eq hℓ₀ Φ (-μ) (leftResolventRhs hℓ₀ hℓ lam zHat)
    hode (c := leftEndpt hℓ₀) (d := x) x.2.1
  rw [coe_leftEndpt, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hIBP
  have hm := congrArg (Complex.exp (μ * (x.1 : ℂ)) * ·) hIBP
  have hcancel : Complex.exp (μ * (x.1 : ℂ)) * Complex.exp (-μ * (x.1 : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp [neg_mul]
  have hconv : Complex.exp (μ * (x.1 : ℂ)) *
      (∫ t in (0 : ℝ)..x.1, Complex.exp (-μ * (t : ℂ)) * leftResolventRhs hℓ₀ hℓ lam zHat t) =
      oscConv hℓ₀ hℓ lam (-sgn) zHat x.1 := by
    rw [oscConv, ← intervalIntegral.integral_const_mul]
    congr 1; ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; dsimp only [μ]; push_cast; ring
  have hΦ0 : hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) Φ =
      hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) +
        μ * hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) := by
    dsimp only [Φ, φ]
    rw [map_add, map_smul, smul_eq_mul, ← hkLowerOrderLeL_succ_self, hkIterEvalL_hkLowerOrderLeL,
      ← hkIterEvalL_succ_apply hℓ₀ (by omega : 0 + 1 < 1 + 1), leftPhiHk_deriv_eval_zero,
      leftPhiHk_eval_zero]
  rw [mul_sub, ← mul_assoc, hcancel, one_mul, hconv, hΦ0] at hm
  dsimp only; linear_combination hm

/-- Variation-of-parameters representation
`φ_λ(x) = (1 / (2 √|λ|)) * (J_{1λ}(x) + J_{2λ}(x) + i J_{3λ}(x) + i J_{4λ}(x))` on `[0, ℓ₀]` for
`λ ≠ 0`. -/
theorem leftPhiHk_eval_eq_J (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) {lam : ℝ} (hlam : lam ≠ 0)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (x : Set.Icc 0 ℓ₀) :
    hkIterEvalL hℓ₀ (by omega : 0 < 2) x (leftPhiHk hℓ₀ hℓ lam zHat) =
      (1 / (2 * (Real.sqrt |lam| : ℂ))) *
        (leftJ1 hℓ₀ hℓ lam zHat x.1 + leftJ2 hℓ₀ hℓ lam zHat x.1 +
          Complex.I * leftJ3 hℓ₀ hℓ lam zHat x.1 + Complex.I * leftJ4 hℓ₀ hℓ lam zHat x.1) := by
  let Ω := intervalOpens 0 ℓ₀
  set φ := leftPhiHk hℓ₀ hℓ lam zHat
  let sC : ℂ := (Real.sqrt |lam| : ℂ)
  have hsC_ne : sC ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
  have hp := leftPhiHk_mode_eval hℓ₀ hℓ lam (sgn := 1) (by norm_num) zHat x
  have hm := leftPhiHk_mode_eval hℓ₀ hℓ lam (sgn := -1) (by norm_num) zHat x
  dsimp only at hp hm
  have hosc_m1 : oscConv hℓ₀ hℓ lam (-1) zHat x.1 = -leftJ4 hℓ₀ hℓ lam zHat x.1 := by
    rw [← oscConv_neg_one_eq, neg_neg]
  rw [hosc_m1] at hp
  rw [show (-(-1 : ℝ) : ℝ) = 1 by norm_num, oscConv_one_eq] at hm
  have hdiff : hkIterEvalL hℓ₀ zero_lt_one x
        (hkDerivL Ω 1 φ + (Complex.I * ((1 : ℝ) : ℂ) * sC) • hkLowerOrderL Ω 1 φ) -
      hkIterEvalL hℓ₀ zero_lt_one x
        (hkDerivL Ω 1 φ + (Complex.I * ((-1 : ℝ) : ℂ) * sC) • hkLowerOrderL Ω 1 φ) =
      2 * Complex.I * sC * hkIterEvalL hℓ₀ (by omega : 0 < 2) x φ := by
    rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← hkLowerOrderLeL_succ_self, hkIterEvalL_hkLowerOrderLeL]; push_cast; ring
  have hlin : 2 * sC * hkIterEvalL hℓ₀ (by omega : 0 < 2) x φ =
      leftJ1 hℓ₀ hℓ lam zHat x.1 + leftJ2 hℓ₀ hℓ lam zHat x.1 +
        Complex.I * leftJ3 hℓ₀ hℓ lam zHat x.1 + Complex.I * leftJ4 hℓ₀ hℓ lam zHat x.1 := by
    have hsub := hdiff.symm.trans (by rw [hp, hm])
    rw [leftJ1, leftJ2]
    dsimp only [sC] at hsub ⊢
    push_cast at hsub
    rw [show Complex.exp (Complex.I * 1 * (Real.sqrt |lam| : ℂ) * (x.1 : ℂ)) =
        Complex.exp (Complex.I * (Real.sqrt |lam| : ℂ) * (x.1 : ℂ)) by ring_nf,
      show Complex.exp (Complex.I * (-1) * (Real.sqrt |lam| : ℂ) * (x.1 : ℂ)) =
        Complex.exp (-Complex.I * (Real.sqrt |lam| : ℂ) * (x.1 : ℂ)) by ring_nf] at hsub
    set d2 := hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
      (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat))
    linear_combination -Complex.I * hsub +
      (2 * (Real.sqrt |lam| : ℂ) * hkIterEvalL hℓ₀ (by omega : 0 < 2) x φ -
        (Real.sqrt |lam| : ℂ) * d2 *
          (Complex.exp (Complex.I * (Real.sqrt |lam| : ℂ) * (x.1 : ℂ)) +
            Complex.exp (-Complex.I * (Real.sqrt |lam| : ℂ) * (x.1 : ℂ)))) * Complex.I_sq
  calc hkIterEvalL hℓ₀ (by omega : 0 < 2) x φ
      = (1 / (2 * sC)) * (2 * sC * hkIterEvalL hℓ₀ (by omega : 0 < 2) x φ) := by
          field_simp [hsC_ne]
    _ = _ := by rw [hlin]

/-- Auxiliary first-order Sobolev variable `ψ_λ = v_x + √|λ| v ∈ H¹(0, ℓ₀)`. -/
@[expose] def leftPsiHk (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    HkOpen1D (intervalOpens 0 ℓ₀) 1 :=
  let v := (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val
  hkDerivL (intervalOpens 0 ℓ₀) 1 v +
    (Real.sqrt |lam| : ℂ) • hkLowerOrderL (intervalOpens 0 ℓ₀) 1 v

/-- Left-endpoint vanishing `ψ_λ(0) = 0` from the clamped conditions `v(0) = v_x(0) = 0`. -/
@[simp, grind =]
theorem leftPsiHk_eval_zero (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat) = 0 := by
  set v := (beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ).v
  rw [leftPsiHk, map_add, map_smul, ← hkLowerOrderLeL_succ_self, hkIterEvalL_hkLowerOrderLeL,
    ← hkIterEvalL_succ_apply hℓ₀ (by omega : 0 + 1 < 1 + 1), v.deriv_eval_zero, v.eval_zero,
    smul_zero, add_zero]

/-- First-order transport relation `ψ_{λ,x} - √|λ| ψ_λ = φ_λ` in `L²(0, ℓ₀)`. -/
theorem leftPsiHk_deriv_sub_smul (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    hkIterDerivL (intervalOpens 0 ℓ₀) 1 1 le_rfl (leftPsiHk hℓ₀ hℓ lam zHat) +
        (-(Real.sqrt |lam| : ℂ)) • hkValueL (intervalOpens 0 ℓ₀) 1 (leftPsiHk hℓ₀ hℓ lam zHat) =
      hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) := by
  let Ω := intervalOpens 0 ℓ₀
  have hs_sq : (Real.sqrt |lam| : ℂ) * (Real.sqrt |lam| : ℂ) = Complex.ofReal |lam| := by
    exact_mod_cast Real.mul_self_sqrt (abs_nonneg lam)
  rw [leftPsiHk, map_add, map_smul, map_add, map_smul, hkIterDerivL_hkLowerOrderL,
    hkValueL_hkLowerOrderL,
    show hkIterDerivL Ω 1 1 le_rfl (hkDerivL Ω 1 _) = hkIterDerivL Ω 2 2 le_rfl _ from rfl,
    show hkValueL Ω 1 (hkDerivL Ω 1 _) = hkIterDerivL Ω 1 2 (by omega) _ from rfl,
    smul_add, smul_smul, neg_mul, hs_sq, neg_smul, leftPhiHk_value_eq]
  dsimp only [Ω]; module

/-- Backward exponential integral representation of `ψ_λ(x)` from `x = ℓ₀` on `[0, ℓ₀]`. -/
theorem leftPsiHk_eval_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) (x : Set.Icc 0 ℓ₀) :
    hkIterEvalL hℓ₀ zero_lt_one x (leftPsiHk hℓ₀ hℓ lam zHat) =
      Complex.exp ((Real.sqrt |lam| : ℂ) * ((x.1 : ℂ) - (ℓ₀ : ℂ))) *
          hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat) -
        ∫ s in x.1..ℓ₀,
          Complex.exp ((Real.sqrt |lam| : ℂ) * ((x.1 : ℂ) - (s : ℂ))) *
            hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) s := by
  let sC : ℂ := (Real.sqrt |lam| : ℂ)
  have hIBP := exp_mul_hk1_sub_eq_integral_of_eq hℓ₀ (leftPsiHk hℓ₀ hℓ lam zHat) (-sC)
    (hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat))
    (leftPsiHk_deriv_sub_smul hℓ₀ hℓ lam zHat) (c := x) (d := rightEndpt hℓ₀) x.2.2
  rw [coe_rightEndpt] at hIBP
  have hm := congrArg (Complex.exp (sC * (x.1 : ℂ)) * ·) hIBP
  have hexp1 : Complex.exp (sC * (x.1 : ℂ)) * Complex.exp (-sC * (ℓ₀ : ℂ)) =
      Complex.exp (sC * ((x.1 : ℂ) - (ℓ₀ : ℂ))) := by rw [← Complex.exp_add]; congr 1; ring
  have hexp2 : Complex.exp (sC * (x.1 : ℂ)) * Complex.exp (-sC * (x.1 : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp [neg_mul]
  have hexp_int : Complex.exp (sC * (x.1 : ℂ)) *
      (∫ t in x.1..ℓ₀, Complex.exp (-sC * (t : ℂ)) *
        hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) t) =
      ∫ t in x.1..ℓ₀, Complex.exp (sC * ((x.1 : ℂ) - (t : ℂ))) *
        hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) t := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext t; rw [← mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [mul_sub, ← mul_assoc, hexp1, ← mul_assoc, hexp2, one_mul, hexp_int] at hm
  linear_combination -hm

/-- Exponential integral identity relating `J_{1λ} + J_{2λ}` to `ψ_λ(ℓ₀)` and `J_{3λ} + J_{4λ}`. -/
theorem integral_exp_neg_mul_leftJ1_add_leftJ2_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) {lam : ℝ}
    (hlam : lam ≠ 0) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ∫ s in (0 : ℝ)..ℓ₀,
        Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) *
          (leftJ1 hℓ₀ hℓ lam zHat s + leftJ2 hℓ₀ hℓ lam zHat s) =
      2 * (Real.sqrt |lam| : ℂ) * Complex.exp (-(Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ)) *
          hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat) -
        Complex.I * ∫ s in (0 : ℝ)..ℓ₀,
          Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) *
            (leftJ3 hℓ₀ hℓ lam zHat s + leftJ4 hℓ₀ hℓ lam zHat s) := by
  let sC : ℂ := (Real.sqrt |lam| : ℂ)
  have hsC_ne : sC ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
  have h0 := leftPsiHk_eval_eq hℓ₀ hℓ lam zHat (leftEndpt hℓ₀)
  rw [leftPsiHk_eval_zero, coe_leftEndpt, Complex.ofReal_zero, zero_sub, mul_neg, ← neg_mul] at h0
  have hint_phi : ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (sC * (0 - (t : ℂ))) *
      hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) t =
      (1 / (2 * sC)) * ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) *
        ((leftJ1 hℓ₀ hℓ lam zHat t + leftJ2 hℓ₀ hℓ lam zHat t) +
          Complex.I * (leftJ3 hℓ₀ hℓ lam zHat t + leftJ4 hℓ₀ hℓ lam zHat t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine integral_congr_ae_of_Ioo le_rfl hℓ₀.le le_rfl ?_
    filter_upwards [hkValueL_ae_eq_hkRepL hℓ₀ (by omega : 1 ≤ 2) (leftPhiHk hℓ₀ hℓ lam zHat),
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    have ht_cc : t ∈ Set.Icc 0 ℓ₀ := Set.Ioo_subset_Icc_self htI
    have hrep : hkRepL hℓ₀ (by omega : 1 ≤ 2) (leftPhiHk hℓ₀ hℓ lam zHat)
        (Set.projIcc 0 ℓ₀ hℓ₀.le t) =
        hkIterEvalL hℓ₀ (by omega : 0 < 2) ⟨t, ht_cc⟩ (leftPhiHk hℓ₀ hℓ lam zHat) := by
      rw [hkIterEvalL_def, hkIterRepL_zero, Set.projIcc_of_mem hℓ₀.le ht_cc]
    rw [ht, hrep, leftPhiHk_eval_eq_J hℓ₀ hℓ hlam zHat ⟨t, ht_cc⟩]
    dsimp only [sC]; ring_nf
  have hcont_exp : ContinuousOn (fun t : ℝ ↦ Complex.exp (-sC * (t : ℂ))) (Set.Icc 0 ℓ₀) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hI12 : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-sC * (t : ℂ)) *
      (leftJ1 hℓ₀ hℓ lam zHat t + leftJ2 hℓ₀ hℓ lam zHat t)) volume 0 ℓ₀ := by
    refine (Set.uIcc_of_le hℓ₀.le ▸ hcont_exp.mul (Continuous.continuousOn ?_)).intervalIntegrable
    unfold leftJ1 leftJ2; fun_prop
  have hI34 : IntervalIntegrable (fun t : ℝ ↦ Complex.exp (-sC * (t : ℂ)) *
      (Complex.I * (leftJ3 hℓ₀ hℓ lam zHat t + leftJ4 hℓ₀ hℓ lam zHat t))) volume 0 ℓ₀ := by
    rw [← oscConv_one_eq, ← oscConv_neg_one_eq]
    exact (Set.uIcc_of_le hℓ₀.le ▸ hcont_exp.mul (continuousOn_const.mul
      ((continuousOn_oscConv hℓ₀ hℓ lam 1 zHat).add
        (continuousOn_oscConv hℓ₀ hℓ lam (-1) zHat).neg))).intervalIntegrable
  have hsplit := intervalIntegral.integral_add hI12 hI34
  simp only [← mul_add] at hsplit
  rw [show (fun t : ℝ ↦ Complex.exp (-sC * (t : ℂ)) *
      (Complex.I * (leftJ3 hℓ₀ hℓ lam zHat t + leftJ4 hℓ₀ hℓ lam zHat t))) =
      fun t : ℝ ↦ Complex.I * (Complex.exp (-sC * (t : ℂ)) *
        (leftJ3 hℓ₀ hℓ lam zHat t + leftJ4 hℓ₀ hℓ lam zHat t)) from funext fun _ ↦ by ring,
    intervalIntegral.integral_const_mul] at hsplit
  change 0 = Complex.exp (-sC * (ℓ₀ : ℂ)) *
      hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat) -
    ∫ s in (0 : ℝ)..ℓ₀, Complex.exp (sC * (0 - (s : ℂ))) *
      hkValueL (intervalOpens 0 ℓ₀) 2 (leftPhiHk hℓ₀ hℓ lam zHat) s at h0
  rw [hint_phi, hsplit] at h0
  have hm := congrArg ((2 * sC) * ·) h0
  rw [mul_zero, mul_sub, ← mul_assoc (2 * sC) (1 / (2 * sC)),
    show (2 * sC) * (1 / (2 * sC)) = 1 by field_simp [hsC_ne], one_mul] at hm
  dsimp only [sC] at hm; linear_combination hm

/-- Exponential boundary remainder `K_λ` from integrating `e^{-√|λ| s} (J_{1λ}(s) + J_{2λ}(s))` on
`(0, ℓ₀)`. -/
@[expose] def leftK (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ℂ :=
  leftJ1 hℓ₀ hℓ lam zHat 0 *
      Complex.exp ((Complex.I - 1) * (Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ)) /
      ((Complex.I - 1) * (Real.sqrt |lam| : ℂ)) -
    leftJ2 hℓ₀ hℓ lam zHat 0 *
      Complex.exp (-(Complex.I + 1) * (Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ)) /
      ((Complex.I + 1) * (Real.sqrt |lam| : ℂ))

/-- Exact evaluation of `∫_0^{ℓ₀} e^{-√|λ| s} (J_{1λ}(s) + J_{2λ}(s)) ds` as
`K_λ + v_{xx}(0) + v_{xxx}(0) / √|λ|`. -/
theorem integral_exp_neg_mul_leftJ1_add_leftJ2_eq_leftK_add (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ)
    {lam : ℝ} (hlam : lam ≠ 0) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ∫ s in (0 : ℝ)..ℓ₀,
        Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) *
          (leftJ1 hℓ₀ hℓ lam zHat s + leftJ2 hℓ₀ hℓ lam zHat s) =
      leftK hℓ₀ hℓ lam zHat +
        hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) +
        hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) / (Real.sqrt |lam| : ℂ) := by
  let sC : ℂ := (Real.sqrt |lam| : ℂ)
  have hsC_ne : sC ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
  have hc1_base : Complex.I - 1 ≠ 0 := fun hc ↦ by
    have := congrArg Complex.re hc; norm_num at this
  have hc2_base : Complex.I + 1 ≠ 0 := fun hc ↦ by
    have := congrArg Complex.re hc; norm_num at this
  let c₁ : ℂ := (Complex.I - 1) * sC
  let c₂ : ℂ := -(Complex.I + 1) * sC
  have hc₁ : c₁ ≠ 0 := mul_ne_zero hc1_base hsC_ne
  have hc₂ : c₂ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc2_base) hsC_ne
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ leftJ1 hℓ₀ hℓ lam zHat 0 *
      Complex.exp (c₁ * (t : ℂ))) volume 0 ℓ₀ :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      |>.intervalIntegrable 0 ℓ₀).const_mul _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ leftJ2 hℓ₀ hℓ lam zHat 0 *
      Complex.exp (c₂ * (t : ℂ))) volume 0 ℓ₀ :=
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
      |>.intervalIntegrable 0 ℓ₀).const_mul _
  have hrew : (fun t : ℝ ↦ Complex.exp (-sC * (t : ℂ)) *
      (leftJ1 hℓ₀ hℓ lam zHat t + leftJ2 hℓ₀ hℓ lam zHat t)) =
      fun t : ℝ ↦ leftJ1 hℓ₀ hℓ lam zHat 0 * Complex.exp (c₁ * (t : ℂ)) +
        leftJ2 hℓ₀ hℓ lam zHat 0 * Complex.exp (c₂ * (t : ℂ)) := by
    ext t
    have he1 : Complex.exp (-sC * (t : ℂ)) * Complex.exp (Complex.I * sC * (t : ℂ)) =
        Complex.exp (c₁ * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; dsimp [c₁]; ring
    have he2 : Complex.exp (-sC * (t : ℂ)) * Complex.exp (-Complex.I * sC * (t : ℂ)) =
        Complex.exp (c₂ * (t : ℂ)) := by rw [← Complex.exp_add]; congr 1; dsimp [c₂]; ring
    simp only [leftJ1, leftJ2, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    dsimp only [sC] at he1 he2 ⊢
    linear_combination
      ((Real.sqrt |lam| : ℂ) * hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) -
        Complex.I * hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat))) * he1 +
      ((Real.sqrt |lam| : ℂ) * hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)) +
        Complex.I * hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀)
          (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat))) * he2
  rw [show (Real.sqrt |lam| : ℂ) = sC from rfl, hrew, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_exp_mul_complex hc₁, integral_exp_mul_complex hc₂, leftK, leftJ1, leftJ2]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  set d2 := hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀)
    (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat))
  set d3 := hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀)
    (domainV4 (beamResolventSol hℓ₀ hℓ lam zHat))
  dsimp only [c₁, c₂, sC] at *
  set E1 := Complex.exp ((Complex.I - 1) * (Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ))
  set E2 := Complex.exp (-(Complex.I + 1) * (Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ))
  field_simp [hc1_base, hc2_base, hsC_ne]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exponentially small upper bound on `‖K_λ‖` for `λ ≠ 0`. -/
theorem norm_leftK_le (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) {lam : ℝ} (hlam : lam ≠ 0)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    let v₄ := domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)
    ‖leftK hℓ₀ hℓ lam zHat‖ ≤
      2 * Real.exp (-Real.sqrt |lam| * ℓ₀) *
          ‖hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) v₄‖ +
        (2 * Real.exp (-Real.sqrt |lam| * ℓ₀) / Real.sqrt |lam|) *
          ‖hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) v₄‖ := by
  set v₄ := domainV4 (beamResolventSol hℓ₀ hℓ lam zHat)
  set s := Real.sqrt |lam|
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (abs_pos.mpr hlam)
  set d2 := hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) v₄
  set d3 := hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) v₄
  have hJ10 : ‖leftJ1 hℓ₀ hℓ lam zHat 0‖ ≤ s * ‖d2‖ + ‖d3‖ := by
    rw [leftJ1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact (norm_sub_le _ _).trans_eq
      (by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hs_pos.le])
  have hJ20 : ‖leftJ2 hℓ₀ hℓ lam zHat 0‖ ≤ s * ‖d2‖ + ‖d3‖ := by
    rw [leftJ2, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact (norm_add_le _ _).trans_eq
      (by rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_of_nonneg hs_pos.le])
  have hden1 : s ≤ ‖(Complex.I - 1) * (s : ℂ)‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hs_pos.le]
    have h1 : 1 ≤ ‖Complex.I - 1‖ := by
      simpa only [show (Complex.I - 1).re = -1 by simp, abs_neg, abs_one] using
        Complex.abs_re_le_norm (Complex.I - 1)
    nlinarith
  have hden2 : s ≤ ‖(Complex.I + 1) * (s : ℂ)‖ := by
    rw [norm_mul, Complex.norm_of_nonneg hs_pos.le]
    have h1 : 1 ≤ ‖Complex.I + 1‖ := by
      simpa only [show (Complex.I + 1).re = 1 by simp, abs_one] using
        Complex.abs_re_le_norm (Complex.I + 1)
    nlinarith
  have ht1 : ‖leftJ1 hℓ₀ hℓ lam zHat 0 * Complex.exp ((Complex.I - 1) * (s : ℂ) * (ℓ₀ : ℂ)) /
      ((Complex.I - 1) * (s : ℂ))‖ ≤ (s * ‖d2‖ + ‖d3‖) * Real.exp (-s * ℓ₀) / s := by
    rw [norm_div, norm_mul, Complex.norm_exp,
      show ((Complex.I - 1) * (s : ℂ) * (ℓ₀ : ℂ)).re = -s * ℓ₀ by simp]
    exact (div_le_div_of_nonneg_left (by positivity) hs_pos hden1).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ10 (Real.exp_nonneg _)) hs_pos.le)
  have ht2 : ‖leftJ2 hℓ₀ hℓ lam zHat 0 * Complex.exp (-(Complex.I + 1) * (s : ℂ) * (ℓ₀ : ℂ)) /
      ((Complex.I + 1) * (s : ℂ))‖ ≤ (s * ‖d2‖ + ‖d3‖) * Real.exp (-s * ℓ₀) / s := by
    rw [norm_div, norm_mul, Complex.norm_exp,
      show (-(Complex.I + 1) * (s : ℂ) * (ℓ₀ : ℂ)).re = -s * ℓ₀ by simp]
    exact (div_le_div_of_nonneg_left (by positivity) hs_pos hden2).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ20 (Real.exp_nonneg _)) hs_pos.le)
  rw [leftK]
  exact (norm_sub_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by field_simp [hs_pos.ne']; ring))

end LeftAuxiliary

/-! ### 3. Integration by Parts `P_{1..3}` and Lemma 5.4 -/

section LeftResolventBound

variable {ℓ₀ ℓ : ℝ}

/-- First integration-by-parts term `P_{1λ}` for `∫_0^{ℓ₀} e^{-√|λ| s} J_{3λ}(s) ds`. -/
@[expose] def leftP1 (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ℂ :=
  -(Complex.exp (-(Complex.I + 1) * (Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ)) /
      ((Complex.I + 1) * (Real.sqrt |lam| : ℂ))) *
    ∫ s in (0 : ℝ)..ℓ₀,
      Complex.exp (Complex.I * (Real.sqrt |lam| : ℂ) * (s : ℂ)) *
        leftResolventRhs hℓ₀ hℓ lam zHat s

/-- Second integration-by-parts boundary term `P_{2λ}` for `∫_0^{ℓ₀} e^{-√|λ| s} J_{3λ}(s) ds`. -/
@[expose] def leftP2 (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ℂ :=
  -((Complex.I * (lam : ℂ)) / ((Complex.I + 1) * Complex.ofReal |lam|)) *
    (Complex.exp (-(Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ)) * h2LeftEvalRightL hℓ₀ zHat.v +
      (Complex.exp (-(Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ)) / (Real.sqrt |lam| : ℂ)) *
        h2LeftDerivEvalRightL hℓ₀ zHat.v)

/-- Third integration-by-parts bulk term `P_{3λ}` for `∫_0^{ℓ₀} e^{-√|λ| s} J_{3λ}(s) ds`. -/
@[expose] def leftP3 (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) (lam : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) : ℂ :=
  ((Complex.I * (lam : ℂ)) / ((Complex.I + 1) * (Real.sqrt |lam| : ℂ) ^ 3)) *
      (∫ s in (0 : ℝ)..ℓ₀,
        Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) *
          hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl zHat.v.val s) +
    (1 / ((Complex.I + 1) * (Real.sqrt |lam| : ℂ))) *
      ∫ s in (0 : ℝ)..ℓ₀, Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) * zHat.vVel s

private lemma h2Left_exp_ibp_twice (hℓ₀ : 0 < ℓ₀) {s : ℝ} (hs : 0 < s) (u : H2Left ℓ₀ hℓ₀) :
    ∫ t in (0 : ℝ)..ℓ₀,
        Complex.exp (-(s : ℂ) * (t : ℂ)) * hkValueL (intervalOpens 0 ℓ₀) 2 u.val t =
      -(Complex.exp (-(s : ℂ) * (ℓ₀ : ℂ)) / (s : ℂ)) * h2LeftEvalRightL hℓ₀ u -
        (Complex.exp (-(s : ℂ) * (ℓ₀ : ℂ)) / (s : ℂ) ^ 2) * h2LeftDerivEvalRightL hℓ₀ u +
        (1 / (s : ℂ) ^ 2) * ∫ t in (0 : ℝ)..ℓ₀,
          Complex.exp (-(s : ℂ) * (t : ℂ)) *
            hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl u.val t := by
  let Ω := intervalOpens 0 ℓ₀
  have hsC_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hu0 : hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) (hkLowerOrderL Ω 1 u.val) = 0 := by
    rw [← hkLowerOrderLeL_succ_self, hkIterEvalL_hkLowerOrderLeL]; exact u.eval_zero
  have hu1 : hkIterEvalL hℓ₀ zero_lt_one (leftEndpt hℓ₀) (hkDerivL Ω 1 u.val) = 0 := by
    rw [← hkIterEvalL_succ_apply hℓ₀ (by omega : 0 + 1 < 1 + 1)]; exact u.deriv_eval_zero
  have h0 := exp_mul_hk1_right_eq_split hℓ₀ (hkLowerOrderL Ω 1 u.val) hu0 (-(s : ℂ))
  have h1 := exp_mul_hk1_right_eq_split hℓ₀ (hkDerivL Ω 1 u.val) hu1 (-(s : ℂ))
  rw [← hkLowerOrderLeL_succ_self, hkIterEvalL_hkLowerOrderLeL, ← h2LeftEvalRightL_apply,
    hkLowerOrderLeL_succ_self, hkIterDerivL_hkLowerOrderL, hkValueL_hkLowerOrderL] at h0
  change Complex.exp (-(s : ℂ) * (ℓ₀ : ℂ)) * h2LeftEvalRightL hℓ₀ u =
    (∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-(s : ℂ) * (t : ℂ)) *
        hkIterDerivL Ω 1 2 (by omega) u.val t) +
      -(s : ℂ) * ∫ t in (0 : ℝ)..ℓ₀,
        Complex.exp (-(s : ℂ) * (t : ℂ)) * hkValueL Ω 2 u.val t at h0
  rw [← hkIterEvalL_succ_apply hℓ₀ (by omega : 0 + 1 < 1 + 1), ← h2LeftDerivEvalRightL_apply,
    show hkIterDerivL Ω 1 1 le_rfl (hkDerivL Ω 1 u.val) = hkIterDerivL Ω 2 2 le_rfl u.val from rfl,
    show hkValueL Ω 1 (hkDerivL Ω 1 u.val) = hkIterDerivL Ω 1 2 (by omega) u.val from rfl] at h1
  set Eℓ := Complex.exp (-(s : ℂ) * (ℓ₀ : ℂ))
  set I0 := ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-(s : ℂ) * (t : ℂ)) * hkValueL Ω 2 u.val t
  set I2 := ∫ t in (0 : ℝ)..ℓ₀,
    Complex.exp (-(s : ℂ) * (t : ℂ)) * hkIterDerivL Ω 2 2 le_rfl u.val t
  field_simp [hsC_ne]
  linear_combination (s : ℂ) * h0 + h1

private lemma integral_exp_neg_mul_oscConv_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) {lam : ℝ}
    (hlam : lam ≠ 0) (sgn : ℝ) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    let sC : ℂ := (Real.sqrt |lam| : ℂ)
    let γ : ℂ := ((1 : ℂ) + Complex.I * (sgn : ℂ)) * sC
    ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * oscConv hℓ₀ hℓ lam sgn zHat t =
      -(Complex.exp (-γ * (ℓ₀ : ℂ)) / γ) *
          (∫ y in (0 : ℝ)..ℓ₀,
            Complex.exp (Complex.I * (sgn : ℂ) * sC * (y : ℂ)) *
              leftResolventRhs hℓ₀ hℓ lam zHat y) -
        ((Complex.I * (lam : ℂ)) / (((1 : ℂ) + Complex.I * (sgn : ℂ)) * Complex.ofReal |lam|)) *
          (Complex.exp (-sC * (ℓ₀ : ℂ)) * h2LeftEvalRightL hℓ₀ zHat.v +
            (Complex.exp (-sC * (ℓ₀ : ℂ)) / sC) * h2LeftDerivEvalRightL hℓ₀ zHat.v) +
        (((Complex.I * (lam : ℂ)) / (((1 : ℂ) + Complex.I * (sgn : ℂ)) * sC ^ 3)) *
            (∫ t in (0 : ℝ)..ℓ₀,
              Complex.exp (-sC * (t : ℂ)) *
                hkIterDerivL (intervalOpens 0 ℓ₀) 2 2 le_rfl zHat.v.val t) +
          (1 / γ) * ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * zHat.vVel t) := by
  let Ω := intervalOpens 0 ℓ₀
  have hs_pos : 0 < Real.sqrt |lam| := Real.sqrt_pos.mpr (abs_pos.mpr hlam)
  let sC : ℂ := (Real.sqrt |lam| : ℂ)
  have hsC_ne : sC ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hs_ne : (Real.sqrt |lam| : ℂ) ≠ 0 := hsC_ne
  have hc_ne : (1 : ℂ) + Complex.I * (sgn : ℂ) ≠ 0 := one_add_I_mul_ne_zero sgn
  let γ : ℂ := ((1 : ℂ) + Complex.I * (sgn : ℂ)) * sC
  have hγ_ne : γ ≠ 0 := mul_ne_zero hc_ne hsC_ne
  set f := leftResolventRhs hℓ₀ hℓ lam zHat
  let β : ℂ := Complex.I * (sgn : ℂ) * sC
  have hmem := memLp_cexp_mul β f
  let d₀ : HkOpen1D Ω 0 := (hkZeroEquivLp Ω).symm (hmem.toLp (fun y ↦ Complex.exp (β * y) * f y))
  have hd0_ae : (hkValueL Ω 0 d₀ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo 0 ℓ₀)]
      fun y : ℝ ↦ Complex.exp (β * (y : ℂ)) * f y := by
    rw [show d₀ = (hkZeroEquivLp Ω).symm _ from rfl, hkValueL_zero_symm_hkZeroEquivLp]
    exact hmem.coeFn_toLp
  have hIBP := exp_mul_hk1_right_eq_split hℓ₀ (leftAntiderivHkL hℓ₀ 0 d₀)
    (hkIterEvalL_zero_leftAntiderivHkL_left hℓ₀ 0 d₀) (-γ)
  have hUR : hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftAntiderivHkL hℓ₀ 0 d₀) =
      ∫ y in (0 : ℝ)..ℓ₀, Complex.exp (β * (y : ℂ)) * f y := by
    rw [hkIterEvalL_zero_leftAntiderivHkL hℓ₀ 0 (rightEndpt hℓ₀) d₀, coe_rightEndpt]
    exact integral_congr_ae_of_Ioo le_rfl hℓ₀.le le_rfl hd0_ae
  have hd_antideriv : hkIterDerivL Ω 1 1 le_rfl (leftAntiderivHkL hℓ₀ 0 d₀) = hkValueL Ω 0 d₀ := by
    change hkIterDerivL Ω 0 0 le_rfl (hkDerivL Ω 0 _) = _
    rw [hkDerivL_leftAntiderivHkL, hkIterDerivL_zero]
  have hterm1 : ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-γ * (t : ℂ)) *
      hkIterDerivL Ω 1 1 le_rfl (leftAntiderivHkL hℓ₀ 0 d₀) t =
      ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * f t := by
    rw [hd_antideriv]
    refine integral_congr_ae_of_Ioo le_rfl hℓ₀.le le_rfl (hd0_ae.mono fun t ht ↦ ?_)
    dsimp only; rw [ht, ← mul_assoc, ← Complex.exp_add]; congr 2; dsimp only [γ, β]; ring
  have hterm2 : ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-γ * (t : ℂ)) *
      hkValueL Ω 1 (leftAntiderivHkL hℓ₀ 0 d₀) t =
      ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * oscConv hℓ₀ hℓ lam sgn zHat t := by
    refine integral_congr_ae_of_Ioo le_rfl hℓ₀.le le_rfl ?_
    filter_upwards [hkValueL_leftAntiderivHkL_ae hℓ₀ 0 d₀,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [ht, integral_congr_ae_of_Ioo le_rfl htI.1.le htI.2.le hd0_ae, oscConv,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    congr 1; ext y; rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    congr 2; dsimp only [γ, β, sC]; ring
  rw [hUR, hterm1, hterm2] at hIBP
  have hstep1 : ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * oscConv hℓ₀ hℓ lam sgn zHat t =
      -(Complex.exp (-γ * (ℓ₀ : ℂ)) / γ) *
          (∫ y in (0 : ℝ)..ℓ₀, Complex.exp (β * (y : ℂ)) * f y) +
        (1 / γ) * ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * f t := by
    set Eγ := Complex.exp (-γ * (ℓ₀ : ℂ))
    set Iosc := ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * oscConv hℓ₀ hℓ lam sgn zHat t
    set Iβ := ∫ y in (0 : ℝ)..ℓ₀, Complex.exp (β * (y : ℂ)) * f y
    set If := ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * f t
    have hγ_def : γ = ((1 : ℂ) + Complex.I * (sgn : ℂ)) * sC := rfl
    field_simp [hγ_ne]; linear_combination hIBP - Iosc * hγ_def
  have hf_split : ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * f t =
      (Complex.I * (lam : ℂ)) *
          (∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * hkValueL Ω 2 zHat.v.val t) +
        ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * zHat.vVel t := by
    have hc : ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * f t =
        ∫ t in (0 : ℝ)..ℓ₀, ((Complex.I * (lam : ℂ)) *
            (Complex.exp (-sC * (t : ℂ)) * hkValueL Ω 2 zHat.v.val t) +
          Complex.exp (-sC * (t : ℂ)) * zHat.vVel t) := by
      refine integral_congr_ae_of_Ioo le_rfl hℓ₀.le le_rfl ?_
      dsimp only [f]; rw [leftResolventRhs]
      filter_upwards [Lp.coeFn_add ((Complex.I * (lam : ℂ)) • hkValueL Ω 2 zHat.v.val) zHat.vVel,
        Lp.coeFn_smul (Complex.I * (lam : ℂ)) (hkValueL Ω 2 zHat.v.val)] with t hadd hsm
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]; ring
    have h0m := Set.left_mem_Icc.mpr hℓ₀.le
    have hℓm := Set.right_mem_Icc.mpr hℓ₀.le
    rw [hc, intervalIntegral.integral_add
      ((intervalIntegrable_cexp_mul hℓ₀ (-sC) (hkValueL Ω 2 zHat.v.val) h0m hℓm).const_mul _)
      (intervalIntegrable_cexp_mul hℓ₀ (-sC) zHat.vVel h0m hℓm),
      intervalIntegral.integral_const_mul]
  have hs_sq : Complex.ofReal |lam| = sC ^ 2 := by
    dsimp only [sC]; exact_mod_cast (Real.sq_sqrt (abs_nonneg lam)).symm
  dsimp only
  rw [hstep1, hf_split, show sC = (Real.sqrt |lam| : ℂ) from rfl,
    h2Left_exp_ibp_twice hℓ₀ hs_pos zHat.v, hs_sq]
  dsimp only [γ, β, sC]
  set Eγ := Complex.exp (-(((1 : ℂ) + Complex.I * (sgn : ℂ)) * (Real.sqrt |lam| : ℂ)) * (ℓ₀ : ℂ))
  set Es := Complex.exp (-(Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ))
  set Iβ := ∫ y in (0 : ℝ)..ℓ₀,
    Complex.exp (Complex.I * (sgn : ℂ) * (Real.sqrt |lam| : ℂ) * (y : ℂ)) * f y
  set Id2 := ∫ t in (0 : ℝ)..ℓ₀,
    Complex.exp (-(Real.sqrt |lam| : ℂ) * (t : ℂ)) * hkIterDerivL Ω 2 2 le_rfl zHat.v.val t
  set IV := ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-(Real.sqrt |lam| : ℂ) * (t : ℂ)) * zHat.vVel t
  field_simp [hc_ne, hs_ne]; ring

/-- Integration-by-parts decomposition
`∫_0^{ℓ₀} e^{-√|λ| s} J_{3λ}(s) ds = P_{1λ} + P_{2λ} + P_{3λ}` for `λ ≠ 0`. -/
theorem integral_exp_neg_mul_leftJ3_eq (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) {lam : ℝ} (hlam : lam ≠ 0)
    (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ∫ s in (0 : ℝ)..ℓ₀,
        Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) * leftJ3 hℓ₀ hℓ lam zHat s =
      leftP1 hℓ₀ hℓ lam zHat + leftP2 hℓ₀ hℓ lam zHat + leftP3 hℓ₀ hℓ lam zHat := by
  have hosc := integral_exp_neg_mul_oscConv_eq hℓ₀ hℓ hlam 1 zHat
  dsimp only at hosc
  rw [oscConv_one_eq, show -(((1 : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) * (Real.sqrt |lam| : ℂ)) =
      -(Complex.I + 1) * (Real.sqrt |lam| : ℂ) by push_cast; ring,
    show (1 : ℂ) + Complex.I * ((1 : ℝ) : ℂ) = Complex.I + 1 by push_cast; ring,
    show Complex.I * ((1 : ℝ) : ℂ) * (Real.sqrt |lam| : ℂ) =
      Complex.I * (Real.sqrt |lam| : ℂ) by push_cast; ring] at hosc
  rw [hosc, leftP1, leftP2, leftP3]; ring

private lemma norm_integral_exp_neg_mul_oscConv_le (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (sgn lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      ‖∫ s in (0 : ℝ)..ℓ₀,
          Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) * oscConv hℓ₀ hℓ lam sgn zHat s‖ ≤
        c / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by
  let Ω := intervalOpens 0 ℓ₀
  let CP := hkClampedPoincareConst 0 ℓ₀
  let CGN := hkGagliardoConst 0 ℓ₀
  have hCP : 0 < CP := hkClampedPoincareConst_pos 0 ℓ₀
  have hCGN : 0 < CGN := hkGagliardoConst_pos hℓ₀
  let c₁ : ℝ := Real.sqrt ℓ₀ * (CP + 1) * (24 / ℓ₀ ^ 4)
  let c₂ : ℝ := 4 * CGN * CP * (24 / ℓ₀ ^ 4)
  refine ⟨c₁ + c₂ + 2, by positivity, fun sgn lam hlam zHat ↦ ?_⟩
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam; linarith
  set s := Real.sqrt |lam|
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs1 : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlam
  let sC : ℂ := (s : ℂ)
  let γ : ℂ := ((1 : ℂ) + Complex.I * (sgn : ℂ)) * sC
  have h1i : 1 ≤ ‖(1 : ℂ) + Complex.I * (sgn : ℂ)‖ := one_le_norm_one_add_I_mul sgn
  have hγ_ge : s ≤ ‖γ‖ := by
    dsimp only [γ, sC]; rw [norm_mul, Complex.norm_of_nonneg hs_pos.le]; nlinarith
  have hf_norm : ‖leftResolventRhs hℓ₀ hℓ lam zHat‖ ≤ (CP + 1) * |lam| * ‖zHat‖ := by
    rw [leftResolventRhs]
    have hv_lp : ‖hkValueL Ω 2 zHat.v.val‖ ≤ CP * ‖zHat‖ :=
      (norm_hkValueL_le Ω 2 zHat.v.val).trans ((norm_val_h2Left_le zHat.v).trans
        (mul_le_mul_of_nonneg_left (norm_v_le zHat) hCP.le))
    have hV_lp : ‖zHat.vVel‖ ≤ |lam| * ‖zHat‖ :=
      (norm_vVel_le zHat).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hlam (norm_nonneg zHat))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_left hv_lp (abs_nonneg lam)]
  have hb1 : ‖-(Complex.exp (-γ * (ℓ₀ : ℂ)) / γ) *
      (∫ y in (0 : ℝ)..ℓ₀, Complex.exp (Complex.I * (sgn : ℂ) * sC * (y : ℂ)) *
        leftResolventRhs hℓ₀ hℓ lam zHat y)‖ ≤ c₁ / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by
    rw [norm_mul, norm_neg, norm_div, Complex.norm_exp,
      show (-γ * (ℓ₀ : ℂ)).re = -s * ℓ₀ by dsimp only [γ, sC]; simp]
    have hdiv := div_le_div_of_nonneg_left (Real.exp_nonneg (-s * ℓ₀)) hs_pos hγ_ge
    have hosc := (norm_integral_osc_lp_le hℓ₀ sgn s (leftResolventRhs hℓ₀ hℓ lam zHat)).trans
      (mul_le_mul_of_nonneg_left hf_norm (Real.sqrt_nonneg _))
    have hprod : Real.exp (-s * ℓ₀) / ‖γ‖ *
        ‖∫ t in (0 : ℝ)..ℓ₀, Complex.exp (Complex.I * (sgn : ℂ) * (s : ℂ) * (t : ℂ)) *
          leftResolventRhs hℓ₀ hℓ lam zHat t‖ ≤
        Real.sqrt ℓ₀ * (CP + 1) * (s * Real.exp (-s * ℓ₀)) * ‖zHat‖ :=
      (mul_le_mul hdiv hosc (norm_nonneg _) (by positivity)).trans_eq <| by
        rw [show |lam| = s ^ 2 from (Real.sq_sqrt (abs_nonneg lam)).symm]
        field_simp [hs_pos.ne']
    refine hprod.trans ?_
    dsimp only [c₁, s]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sqrt_mul_exp_neg_sqrt_le hℓ₀ hlam) (by positivity))
      (norm_nonneg _)).trans_eq (by ring)
  have hb2 : ‖((Complex.I * (lam : ℂ)) / (((1 : ℂ) + Complex.I * (sgn : ℂ)) *
      Complex.ofReal |lam|)) *
      (Complex.exp (-sC * (ℓ₀ : ℂ)) * h2LeftEvalRightL hℓ₀ zHat.v +
        (Complex.exp (-sC * (ℓ₀ : ℂ)) / sC) * h2LeftDerivEvalRightL hℓ₀ zHat.v)‖ ≤
      c₂ / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by
    have hcoef : ‖(Complex.I * (lam : ℂ)) /
        (((1 : ℂ) + Complex.I * (sgn : ℂ)) * Complex.ofReal |lam|)‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_of_nonneg (abs_nonneg lam)]
      exact (div_le_one (mul_pos (by linarith) (by linarith))).mpr
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1i (abs_nonneg lam))
    have htr0 : ‖h2LeftEvalRightL hℓ₀ zHat.v‖ ≤ 2 * CGN * CP * ‖zHat‖ := by
      rw [h2LeftEvalRightL_apply]
      exact (norm_hkIterEvalL_two_le hℓ₀ (by omega : 0 + 1 ≤ 2) (rightEndpt hℓ₀) zHat.v).trans
        (mul_le_mul_of_nonneg_left (norm_v_le zHat) (by positivity))
    have htr1 : ‖h2LeftDerivEvalRightL hℓ₀ zHat.v‖ ≤ 2 * CGN * CP * ‖zHat‖ := by
      rw [h2LeftDerivEvalRightL_apply]
      exact (norm_hkIterEvalL_two_le hℓ₀ (by omega : 1 + 1 ≤ 2) (rightEndpt hℓ₀) zHat.v).trans
        (mul_le_mul_of_nonneg_left (norm_v_le zHat) (by positivity))
    have hsum : ‖Complex.exp (-sC * (ℓ₀ : ℂ)) * h2LeftEvalRightL hℓ₀ zHat.v +
        (Complex.exp (-sC * (ℓ₀ : ℂ)) / sC) * h2LeftDerivEvalRightL hℓ₀ zHat.v‖ ≤
        Real.exp (-s * ℓ₀) * (4 * CGN * CP * ‖zHat‖) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_div, Complex.norm_exp,
        show (-sC * (ℓ₀ : ℂ)).re = -s * ℓ₀ by dsimp only [sC]; simp,
        Complex.norm_of_nonneg hs_pos.le]
      linarith [mul_le_mul_of_nonneg_left htr0 (Real.exp_nonneg (-s * ℓ₀)),
        mul_le_mul (div_le_self (Real.exp_nonneg (-s * ℓ₀)) hs1) htr1 (norm_nonneg _)
          (Real.exp_nonneg (-s * ℓ₀))]
    rw [norm_mul]
    have hexp_b : Real.exp (-s * ℓ₀) ≤ (24 / ℓ₀ ^ 4) / |lam| ^ (3 / 4 : ℝ) :=
      (le_mul_of_one_le_left (Real.exp_nonneg _) hs1).trans (sqrt_mul_exp_neg_sqrt_le hℓ₀ hlam)
    refine (mul_le_mul hcoef hsum (norm_nonneg _) zero_le_one).trans ?_
    dsimp only [c₂]
    calc 1 * (Real.exp (-s * ℓ₀) * (4 * CGN * CP * ‖zHat‖))
        ≤ 1 * (((24 / ℓ₀ ^ 4) / |lam| ^ (3 / 4 : ℝ)) * (4 * CGN * CP * ‖zHat‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_b (by positivity)) zero_le_one
      _ = (4 * CGN * CP * (24 / ℓ₀ ^ 4)) / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by ring
  have hb3 : ‖(((Complex.I * (lam : ℂ)) / (((1 : ℂ) + Complex.I * (sgn : ℂ)) * sC ^ 3)) *
        (∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) *
          hkIterDerivL Ω 2 2 le_rfl zHat.v.val t) +
      (1 / γ) * ∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-sC * (t : ℂ)) * zHat.vVel t)‖ ≤
      2 / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by
    have hs_rpow : s * Real.sqrt s = |lam| ^ (3 / 4 : ℝ) := by
      have h12 : s = |lam| ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow |lam|
      have h14 : Real.sqrt s = |lam| ^ (1 / 4 : ℝ) := by
        rw [h12, Real.sqrt_eq_rpow, ← Real.rpow_mul (abs_nonneg lam)]; norm_num
      rw [h14, h12, ← Real.rpow_add (by linarith)]; norm_num
    have hdiv_eq : |lam| / s ^ 3 = 1 / s := by
      rw [show |lam| = s ^ 2 from (Real.sq_sqrt (abs_nonneg lam)).symm]; field_simp [hs_pos.ne']
    have hcoef1 : ‖(Complex.I * (lam : ℂ)) / (((1 : ℂ) + Complex.I * (sgn : ℂ)) * sC ^ 3)‖ ≤
        1 / s := by
      rw [norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, Complex.norm_of_nonneg hs_pos.le, ← hdiv_eq]
      exact div_le_div_of_nonneg_left (abs_nonneg lam) (by positivity)
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1i (by positivity))
    have hcoef2 : ‖(1 : ℂ) / γ‖ ≤ 1 / s := by
      rw [norm_div, norm_one]; exact one_div_le_one_div_of_le hs_pos hγ_ge
    have hv_d2 : ‖hkIterDerivL Ω 2 2 le_rfl zHat.v.val‖ ≤ ‖zHat‖ := by
      rw [← H2Left.norm_def]; exact norm_v_le zHat
    have hp1 := mul_le_mul hcoef1
      ((norm_integral_exp_neg_lp_le_inv_sqrt hℓ₀ hs_pos
        (hkIterDerivL Ω 2 2 le_rfl zHat.v.val)).trans
        (mul_le_mul_of_nonneg_left hv_d2 (by positivity))) (norm_nonneg _) (by positivity)
    have hp2 := mul_le_mul hcoef2
      ((norm_integral_exp_neg_lp_le_inv_sqrt hℓ₀ hs_pos zHat.vVel).trans
        (mul_le_mul_of_nonneg_left (norm_vVel_le zHat) (by positivity)))
      (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    exact (add_le_add hp1 hp2).trans_eq <| by
      rw [← hs_rpow]; field_simp [hs_pos.ne', (Real.sqrt_pos.mpr hs_pos).ne']; ring
  rw [integral_exp_neg_mul_oscConv_eq hℓ₀ hℓ hlam_ne sgn zHat]
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hb1 hb2) hb3).trans_eq (by ring))

/-- High-frequency decay of `∫_0^{ℓ₀} e^{-√|λ| s} J_{3λ}(s) ds` at rate `|λ|^{-3/4} ‖ẑ‖_ℋ`. -/
theorem norm_integral_exp_neg_mul_leftJ3_le (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      ‖∫ s in (0 : ℝ)..ℓ₀,
          Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) * leftJ3 hℓ₀ hℓ lam zHat s‖ ≤
        c / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by
  obtain ⟨c, hc, hb⟩ := norm_integral_exp_neg_mul_oscConv_le hℓ₀ hℓ
  exact ⟨c, hc, fun lam hlam zHat ↦ by simpa only [oscConv_one_eq] using hb 1 lam hlam zHat⟩

/-- High-frequency decay of `∫_0^{ℓ₀} e^{-√|λ| s} J_{4λ}(s) ds` at rate `|λ|^{-3/4} ‖ẑ‖_ℋ`. -/
theorem norm_integral_exp_neg_mul_leftJ4_le (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      ‖∫ s in (0 : ℝ)..ℓ₀,
          Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) * leftJ4 hℓ₀ hℓ lam zHat s‖ ≤
        c / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by
  obtain ⟨c, hc, hb⟩ := norm_integral_exp_neg_mul_oscConv_le hℓ₀ hℓ
  refine ⟨c, hc, fun lam hlam zHat ↦ ?_⟩
  rw [← oscConv_neg_one_eq]; simp only [mul_neg, intervalIntegral.integral_neg, norm_neg]
  exact hb (-1) lam hlam zHat

/-- Combined variation-of-parameters integral decay
`‖∫_0^{ℓ₀} e^{-√|λ| s} (J_{3λ}(s) + J_{4λ}(s)) ds‖ ≤ (c / |λ|^{3/4}) ‖ẑ‖_ℋ`. -/
theorem norm_integral_exp_neg_mul_leftJ3_add_leftJ4_le (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (lam : ℝ), 1 ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
      ‖∫ s in (0 : ℝ)..ℓ₀,
          Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) *
            (leftJ3 hℓ₀ hℓ lam zHat s + leftJ4 hℓ₀ hℓ lam zHat s)‖ ≤
        c / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ := by
  obtain ⟨c₃, hc₃, hb₃⟩ := norm_integral_exp_neg_mul_leftJ3_le hℓ₀ hℓ
  obtain ⟨c₄, hc₄, hb₄⟩ := norm_integral_exp_neg_mul_leftJ4_le hℓ₀ hℓ
  refine ⟨c₃ + c₄, by positivity, fun lam hlam zHat ↦ ?_⟩
  have hce : ContinuousOn (fun t : ℝ ↦ Complex.exp (-(Real.sqrt |lam| : ℂ) * (t : ℂ)))
      (Set.Icc 0 ℓ₀) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
  have hI3 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) *
      leftJ3 hℓ₀ hℓ lam zHat s) volume 0 ℓ₀ := by
    rw [← oscConv_one_eq]
    exact (Set.uIcc_of_le hℓ₀.le ▸ hce.mul (continuousOn_oscConv hℓ₀ hℓ lam 1 zHat))
      |>.intervalIntegrable
  have hI4 : IntervalIntegrable (fun s : ℝ ↦ Complex.exp (-(Real.sqrt |lam| : ℂ) * (s : ℂ)) *
      leftJ4 hℓ₀ hℓ lam zHat s) volume 0 ℓ₀ := by
    rw [← oscConv_neg_one_eq]
    exact (Set.uIcc_of_le hℓ₀.le ▸ hce.mul (continuousOn_oscConv hℓ₀ hℓ lam (-1) zHat).neg)
      |>.intervalIntegrable
  simp only [mul_add]; rw [intervalIntegral.integral_add hI3 hI4]
  exact (norm_add_le _ _).trans
    ((add_le_add (hb₃ lam hlam zHat) (hb₄ lam hlam zHat)).trans_eq (by ring))

private lemma norm_psi_rightEndpt_term_le (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) {lam : ℝ}
    (hlam : 1 ≤ |lam|) (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ) :
    ‖2 * (Real.sqrt |lam| : ℂ) * Complex.exp (-(Real.sqrt |lam| : ℂ) * (ℓ₀ : ℂ)) *
        hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat)‖ ≤
      (8 * hkGagliardoConst 0 ℓ₀ * hkClampedPoincareConst 0 ℓ₀ * (24 / ℓ₀ ^ 4)) /
        |lam| ^ (3 / 4 : ℝ) *
        ‖(beamResolventSol hℓ₀ hℓ lam zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ := by
  set z := beamResolventSol hℓ₀ hℓ lam zHat
  set s := Real.sqrt |lam|
  have hs1 : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlam
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg |lam|
  let C := hkGagliardoConst 0 ℓ₀ * hkClampedPoincareConst 0 ℓ₀
  have hC : 0 < C := mul_pos (hkGagliardoConst_pos hℓ₀) (hkClampedPoincareConst_pos 0 ℓ₀)
  have h2C : 0 ≤ 2 * C := by linarith
  have h2GP : 0 ≤ 2 * hkGagliardoConst 0 ℓ₀ * hkClampedPoincareConst 0 ℓ₀ :=
    mul_nonneg (mul_nonneg zero_le_two (hkGagliardoConst_pos hℓ₀).le)
      (hkClampedPoincareConst_pos 0 ℓ₀).le
  have hd0 : ‖hkIterEvalL hℓ₀ (by omega : 0 < 2) (rightEndpt hℓ₀)
      (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val‖ ≤ 2 * C * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ := by
    simpa only [C, mul_assoc] using
      (norm_hkIterEvalL_two_le hℓ₀ (by omega : 0 + 1 ≤ 2) (rightEndpt hℓ₀)
        (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v).trans (mul_le_mul_of_nonneg_left (norm_v_le _) h2GP)
  have hd1 : ‖hkIterEvalL hℓ₀ (by omega : 1 < 2) (rightEndpt hℓ₀)
      (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val‖ ≤ s * (2 * C * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖) := by
    have h1 : ‖hkIterEvalL hℓ₀ (by omega : 1 < 2) (rightEndpt hℓ₀)
        (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v.val‖ ≤ 2 * C * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ := by
      simpa only [C, mul_assoc] using
        (norm_hkIterEvalL_two_le hℓ₀ (by omega : 1 + 1 ≤ 2) (rightEndpt hℓ₀)
          (z : BeamState ℓ₀ ℓ hℓ₀ hℓ).v).trans (mul_le_mul_of_nonneg_left (norm_v_le _) h2GP)
    exact h1.trans
      (le_mul_of_one_le_left (mul_nonneg h2C (norm_nonneg _)) hs1)
  have hpsi_le : ‖hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat)‖ ≤
      s * (4 * C * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖) := by
    rw [leftPsiHk, map_add, map_smul, smul_eq_mul, ← hkLowerOrderLeL_succ_self,
      hkIterEvalL_hkLowerOrderLeL, ← hkIterEvalL_succ_apply hℓ₀ (by omega : 0 + 1 < 1 + 1)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_of_nonneg hs_nn]
    linarith [mul_le_mul_of_nonneg_left hd0 hs_nn]
  rw [norm_mul, norm_mul, norm_mul, RCLike.norm_ofNat, Complex.norm_of_nonneg hs_nn,
    Complex.norm_exp, show (-(s : ℂ) * (ℓ₀ : ℂ)).re = -s * ℓ₀ by simp]
  have hprod := (mul_le_mul_of_nonneg_left hpsi_le
    (by positivity : 0 ≤ 2 * s * Real.exp (-s * ℓ₀))).trans_eq <| by
    calc 2 * s * Real.exp (-s * ℓ₀) * (s * (4 * C * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖))
        = 8 * C * ((s * s) * Real.exp (-s * ℓ₀)) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ := by ring
      _ = 8 * C * (|lam| * Real.exp (-s * ℓ₀)) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ := by
            rw [Real.mul_self_sqrt (abs_nonneg lam)]
  exact hprod.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sqrt_le hℓ₀ hlam) (by linarith))
    (norm_nonneg _)).trans_eq (by dsimp only [C]; ring))

/-- High-frequency left-boundary curvature estimate for the imaginary-axis resolvent solution:
for structural constants `c > 0` and `Λ₀ ≥ 1` depending only on `ℓ₀` and `ℓ`, every `|λ| ≥ Λ₀` and
`ẑ ∈ ℋ` satisfy
`‖v_{xx}(0)‖ ≤ (c / |λ|^{1/2}) ‖v_{xxx}(0)‖ + (c / |λ|^{3/4}) (‖z‖_ℋ + ‖ẑ‖_ℋ)`. -/
theorem left_d2_zero_resolvent_bound {ℓ₀ ℓ : ℝ} (hℓ₀ : 0 < ℓ₀) (hℓ : ℓ₀ < ℓ) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ₀ : ℝ, 1 ≤ Λ₀ ∧
      ∀ (lam : ℝ), Λ₀ ≤ |lam| → ∀ (zHat : BeamState ℓ₀ ℓ hℓ₀ hℓ),
        let z := beamResolventSol hℓ₀ hℓ lam zHat
        ‖hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) (domainV4 z)‖ ≤
          c / |lam| ^ (1 / 2 : ℝ) *
              ‖hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) (domainV4 z)‖ +
            c / |lam| ^ (3 / 4 : ℝ) *
              (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by
  obtain ⟨cJ, hcJ, hbJ⟩ := norm_integral_exp_neg_mul_leftJ3_add_leftJ4_le hℓ₀ hℓ
  let cψ : ℝ := 8 * hkGagliardoConst 0 ℓ₀ * hkClampedPoincareConst 0 ℓ₀ * (24 / ℓ₀ ^ 4)
  let c : ℝ := max 3 (2 * max cψ cJ)
  refine ⟨c, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3) (le_max_left _ _),
    max 1 (9 / ℓ₀ ^ 2), le_max_left 1 _, fun lam hlam zHat ↦ ?_⟩
  set z := beamResolventSol hℓ₀ hℓ lam zHat
  have hlam1 : 1 ≤ |lam| := (le_max_left 1 (9 / ℓ₀ ^ 2)).trans hlam
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by simp [h0] at hlam1; linarith
  set s := Real.sqrt |lam|
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  set d2 := hkIterEvalL hℓ₀ (by omega : 2 < 4) (leftEndpt hℓ₀) (domainV4 z)
  set d3 := hkIterEvalL hℓ₀ (by omega : 3 < 4) (leftEndpt hℓ₀) (domainV4 z)
  have hd2_eq : d2 =
      2 * (s : ℂ) * Complex.exp (-(s : ℂ) * (ℓ₀ : ℂ)) *
          hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat) -
        Complex.I * (∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-(s : ℂ) * (t : ℂ)) *
          (leftJ3 hℓ₀ hℓ lam zHat t + leftJ4 hℓ₀ hℓ lam zHat t)) -
        leftK hℓ₀ hℓ lam zHat - d3 / (s : ℂ) := by
    linear_combination integral_exp_neg_mul_leftJ1_add_leftJ2_eq hℓ₀ hℓ hlam_ne zHat -
      integral_exp_neg_mul_leftJ1_add_leftJ2_eq_leftK_add hℓ₀ hℓ hlam_ne zHat
  have hnorm4 : ∀ a b₁ b₂ b₃ : ℂ, ‖a - b₁ - b₂ - b₃‖ ≤ ‖a‖ + ‖b₁‖ + ‖b₂‖ + ‖b₃‖ :=
    fun a b₁ b₂ b₃ ↦ by
      linarith [norm_sub_le (a - b₁ - b₂) b₃, norm_sub_le (a - b₁) b₂, norm_sub_le a b₁]
  have htri : ‖d2‖ ≤
      ‖2 * (s : ℂ) * Complex.exp (-(s : ℂ) * (ℓ₀ : ℂ)) *
          hkIterEvalL hℓ₀ zero_lt_one (rightEndpt hℓ₀) (leftPsiHk hℓ₀ hℓ lam zHat)‖ +
        ‖∫ t in (0 : ℝ)..ℓ₀, Complex.exp (-(s : ℂ) * (t : ℂ)) *
          (leftJ3 hℓ₀ hℓ lam zHat t + leftJ4 hℓ₀ hℓ lam zHat t)‖ +
        ‖leftK hℓ₀ hℓ lam zHat‖ + ‖d3‖ / s := by
    rw [hd2_eq]
    refine (hnorm4 _ _ _ _).trans_eq ?_
    simp only [norm_mul Complex.I, Complex.norm_I, one_mul, norm_div,
      Complex.norm_of_nonneg hs_pos.le]
  have hK_bound : ‖leftK hℓ₀ hℓ lam zHat‖ ≤ (1 / 2) * ‖d2‖ + (1 / (2 * s)) * ‖d3‖ := by
    have hK0 := norm_leftK_le hℓ₀ hℓ hlam_ne zHat
    have hq := exp_neg_sqrt_le_quarter hℓ₀ hlam
    have ha := mul_le_mul_of_nonneg_right (by linarith : 2 * Real.exp (-s * ℓ₀) ≤ 1 / 2)
      (norm_nonneg d2)
    have hb := mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_right (by linarith : 2 * Real.exp (-s * ℓ₀) ≤ 1 / 2)
        hs_pos.le).trans_eq (by ring : (1 / 2) / s = 1 / (2 * s))) (norm_nonneg d3)
    dsimp only [z, s, d2, d3] at hK0 ha hb ⊢
    linarith
  have hψ_bound := norm_psi_rightEndpt_term_le hℓ₀ hℓ hlam1 zHat
  have hJ_bound := hbJ lam hlam1 zHat
  have hrp34_pos : 0 < |lam| ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hm1 : cψ / |lam| ^ (3 / 4 : ℝ) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ ≤
      max cψ cJ / |lam| ^ (3 / 4 : ℝ) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left _ _) hrp34_pos.le) (norm_nonneg _)
  have hm2 : cJ / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ ≤ max cψ cJ / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ :=
    mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right _ _) hrp34_pos.le) (norm_nonneg _)
  have hm_comb : cψ / |lam| ^ (3 / 4 : ℝ) * ‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ +
      cJ / |lam| ^ (3 / 4 : ℝ) * ‖zHat‖ ≤
      max cψ cJ / |lam| ^ (3 / 4 : ℝ) * (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) :=
    (add_le_add hm1 hm2).trans_eq (by ring)
  have hm_two : 2 * (max cψ cJ / |lam| ^ (3 / 4 : ℝ) *
      (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖)) =
      (2 * max cψ cJ) / |lam| ^ (3 / 4 : ℝ) *
        (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by ring
  have hsum_d3 : 2 * ((1 / (2 * s)) * ‖d3‖ + ‖d3‖ / s) = (3 / s) * ‖d3‖ := by
    field_simp [hs_pos.ne']; ring
  have hd2_two : ‖d2‖ ≤ (3 / s) * ‖d3‖ +
      (2 * max cψ cJ) / |lam| ^ (3 / 4 : ℝ) *
        (‖(z : BeamState ℓ₀ ℓ hℓ₀ hℓ)‖ + ‖zHat‖) := by linarith
  have hs_rpow : s = |lam| ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow |lam|
  have hrp12_pos : 0 < |lam| ^ (1 / 2 : ℝ) := by rw [← hs_rpow]; exact hs_pos
  refine hd2_two.trans ?_
  rw [hs_rpow]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left 3 _) hrp12_pos.le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right 3 _) hrp34_pos.le) (by positivity))

end LeftResolventBound

end Papers.arxiv_2212_07110

end
