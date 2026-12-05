module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlong Bao, Fangqin Ye, "A Carleson type
   measure and a family of M\"obius invariant function spaces", arXiv:2208.03706v1,
   https://arxiv.org/abs/2208.03706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03706.Defs

import PaperLib.Analysis.Complex.AnalyticBesov.Duality
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Derivative

/-!
# Polar Coordinates and Forelli–Rudin Estimates on `Complex.diskArea`

Polar integration on `Complex.diskArea` and the classical Forelli–Rudin weighted area kernel
estimates (`forelliRudin_diskArea_le`, `forelliRudin_diskArea_lt_le`,
`forelliRudin_diskArea_eq_le`), together with weighted inner-function defect/derivative integral
definitions and elementary Schwarz–Pick lower bounds, under standard Lean axioms for Guanlong
Bao and Fangqin Ye, *"A Carleson type measure and a family of Möbius invariant function spaces"*
(`arXiv:2208.03706v1`).

## Main declarations
- **Polar integration on `Complex.diskArea`**: `lintegral_diskArea_polar`.
- **Forelli–Rudin weighted area estimates**: `forelliRudin_diskArea_le`,
  `forelliRudin_diskArea_lt_le`, `forelliRudin_diskArea_eq_le`.
- **Inner-function defect vs derivative definitions & Schwarz–Pick lower bound**:
  `innerDefectIntegral`, `innerDerivIntegral`, `one_sub_norm_sq_mul_norm_deriv_le_one_sub_norm_sq`,
  `fSpaceEnergy_mono_of_norm_le_one`, `innerDerivIntegral_le_innerDefectIntegral`.

## Source correspondence
`main.tex` (`arXiv:2208.03706v1`), Section 2 (lines 255–270) and
Section 3 (lines 377–415).

## Formalization notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2208_03706

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real

noncomputable section

private lemma diskArea_ae_mem_ball_fr : ∀ᵐ z ∂Complex.diskArea, z ∈ ball (0 : ℂ) 1 := by
  rw [ae_iff, Complex.diskArea_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_ball,
    show {z : ℂ | z ∉ ball (0 : ℂ) 1} ∩ ball (0 : ℂ) 1 = ∅ from
      Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.1 h.2, measure_empty, mul_zero]

private lemma one_sub_norm_sq_pos_fr {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < 1 - ‖z‖ ^ 2 :=
  TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)

/-! ### 1. Polar Coordinates on `Complex.diskArea` and Forelli–Rudin Estimates -/

section PolarAndForelliRudin
private lemma polarCoord_symm_eq_exp (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma lintegral_Ioo_neg_pi_pi_eq_Ioc_two_pi {Φ : ℝ → ℝ≥0∞}
    (hper : ∀ θ : ℝ, Φ (θ + 2 * Real.pi) = Φ θ) :
    ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, Φ θ = ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), Φ θ := by
  have hae1 : (Set.Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume]
      Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi := by
    have hsub : Set.Ioo (-Real.pi) Real.pi \ {0} =
        Set.Ioo (-Real.pi) 0 ∪ Set.Ioo 0 Real.pi := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h1, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h1, ·⟩) (⟨·, h2⟩),
        fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans Real.pi_pos⟩, h2.ne⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨⟨(neg_neg_of_pos Real.pi_pos).trans h1, h2⟩, h1.ne'⟩)⟩
    exact (hsub ▸ (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (by simp)))).symm
  have hae2 : (Set.Ioc (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume]
      Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) := by
    have hsub : Set.Ioo (0 : ℝ) (2 * Real.pi) \ {Real.pi} =
        Set.Ioo 0 Real.pi ∪ Set.Ioo Real.pi (2 * Real.pi) := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun ⟨⟨h0, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h0, ·⟩) (⟨·, h2⟩),
        fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨⟨h0, by linarith [Real.pi_pos]⟩, h1.ne⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨⟨by linarith [Real.pi_pos], h2⟩, h1.ne'⟩)⟩
    exact Ioo_ae_eq_Ioc.symm.trans
      (hsub ▸ (sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (by simp))).symm)
  have hdisj1 : Disjoint (Set.Ioo (-Real.pi) 0) (Set.Ioo 0 Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (h2.1.trans h1.2).false
  have hdisj2 : Disjoint (Set.Ioo (0 : ℝ) Real.pi) (Set.Ioo Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ (h1.2.trans h2.1).false
  have hshift : ∫⁻ θ in Set.Ioo (-Real.pi) 0, Φ θ =
      ∫⁻ θ in Set.Ioo Real.pi (2 * Real.pi), Φ θ := by
    have himg : (fun θ : ℝ ↦ θ + 2 * Real.pi) '' Set.Ioo (-Real.pi) 0 =
        Set.Ioo Real.pi (2 * Real.pi) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioo]
      exact ⟨fun ⟨x, ⟨hx1, hx2⟩, hy⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨hy1, hy2⟩ ↦ ⟨y - 2 * Real.pi, ⟨by linarith, by linarith⟩, sub_add_cancel _ _⟩⟩
    rw [← himg, ← (measurePreserving_add_right volume (2 * Real.pi)).setLIntegral_comp_emb
      (MeasurableEquiv.addRight (2 * Real.pi)).measurableEmbedding Φ]
    exact setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ (hper θ).symm
  rw [setLIntegral_congr hae1, lintegral_union measurableSet_Ioo hdisj1,
    setLIntegral_congr hae2, lintegral_union measurableSet_Ioo hdisj2, hshift, add_comm]

theorem lintegral_ball_polar {R : ℝ} (_hR : 0 < R) {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in ball (0 : ℂ) R, g z =
      ∫⁻ r in Set.Ioo (0 : ℝ) R, ENNReal.ofReal r *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  have hlhs : ∫⁻ z in ball (0 : ℂ) R, g z = ∫⁻ z, (ball (0 : ℂ) R).indicator g z :=
    (lintegral_indicator measurableSet_ball g).symm
  rw [hlhs, ← Complex.lintegral_comp_polarCoord_symm]
  have htarget : ∫⁻ p in polarCoord.target,
        ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) =
      ∫⁻ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p) := by
    have hsmul : ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • (ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) =
        ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 * (ball (0 : ℂ) R).indicator g (Complex.polarCoord.symm p) :=
      setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun _ _ ↦ smul_eq_mul _ _
    have htarget_eq : (polarCoord.target : Set (ℝ × ℝ)) =
        Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [hsmul, htarget_eq,
      ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    refine lintegral_congr fun ⟨r, θ⟩ ↦ ?_
    by_cases hθ : θ ∈ Set.Ioo (-Real.pi) Real.pi
    · by_cases hr0 : 0 < r
      · have hmem_ball : (Complex.polarCoord.symm (r, θ) : ℂ) ∈ ball (0 : ℂ) R ↔ r < R := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hr0]
        by_cases hrR : r < R
        · have h1 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
          have h2 : (r, θ) ∈ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hr0, hrR⟩, hθ⟩
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2,
            Set.indicator_of_mem (hmem_ball.mpr hrR)]
        · have h1 : (r, θ) ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hr0, hθ⟩
          have h2 : (r, θ) ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi :=
            fun h ↦ hrR h.1.2
          rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
            Set.indicator_of_notMem (hmem_ball.not.mpr hrR), mul_zero]
      · have h1 : (r, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr0 h.1
        have h2 : (r, θ) ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hr0 h.1.1
        rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : (r, θ) ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      have h2 : (r, θ) ∉ Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun h ↦ hθ h.2
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  have hsymm : Measurable (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) := by
    have h1 : (fun p : ℝ × ℝ ↦ (Complex.polarCoord.symm p : ℂ)) =
        fun p : ℝ × ℝ ↦ (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I) := by
      ext p; exact polarCoord_symm_eq_exp p.1 p.2
    rw [h1]
    exact (Complex.continuous_ofReal.measurable.comp measurable_fst).mul
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul measurable_const))
  have hprod_meas :
      Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 * g (Complex.polarCoord.symm p)) :=
    (measurable_fst.ennreal_ofReal).mul (hg.comp hsymm)
  rw [htarget, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ hprod_meas.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioo fun r _ ↦ ?_
  have hr_meas : Measurable (fun θ : ℝ ↦ g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) :=
    hg.comp (measurable_const.mul (Complex.continuous_exp.measurable.comp
      (Complex.continuous_ofReal.measurable.mul measurable_const)))
  have hcongr : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) =
      ENNReal.ofReal r * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
    rw [← lintegral_const_mul _ hr_meas]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    rw [polarCoord_symm_eq_exp]
  rw [hcongr]
  congr 1
  exact lintegral_Ioo_neg_pi_pi_eq_Ioc_two_pi fun θ ↦ by
    rw [show ((θ + 2 * Real.pi : ℝ) : ℂ) * Complex.I =
      (θ : ℂ) * Complex.I + 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem lintegral_diskArea_polar {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂Complex.diskArea =
      ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal r *
        ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
          g ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := by
  rw [Complex.diskArea_def, lintegral_smul_measure, smul_eq_mul,
    lintegral_ball_polar zero_lt_one hg]

private lemma circle_lintegral_forelliRudin_le {q : ℝ} (hq : 1 < q) :
    ∃ C₀ > 0, ∀ w ∈ ball (0 : ℂ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ENNReal.ofReal (‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-q)) ≤
          ENNReal.ofReal (C₀ * (1 - r * ‖w‖) ^ (1 - q)) := by
  obtain ⟨C₀, hC₀, hFR⟩ := Complex.forelliRudin_circle_integral_le hq
  refine ⟨C₀, hC₀, fun w hw r hr ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hrw_mem : r * ‖w‖ ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1.le (norm_nonneg w),
      (mul_lt_mul_of_pos_left hw1 hr.1).trans (by linarith [hr.2])⟩
  let φ : ℝ := Complex.arg (star w)
  have hstar_w : star w = (‖w‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    have h := (Complex.norm_mul_exp_arg_mul_I (star w)).symm
    rwa [norm_star] at h
  let ψ : ℝ → ℝ := fun u ↦ ‖1 - ((r * ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ ^ (-q)
  have hterm : ∀ θ : ℝ,
      ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-q) = ψ (θ + φ) := fun θ ↦ by
    dsimp only [ψ]; congr 2; rw [hstar_w]; push_cast
    rw [mul_assoc, mul_left_comm (Complex.exp _), ← Complex.exp_add]; ring_nf
  have hpos : ∀ u : ℝ, 0 < ‖1 - ((r * ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ))‖ :=
    fun u ↦ by
      have h1 := norm_sub_norm_le (1 : ℂ)
        (((r * ‖w‖ : ℝ) : ℂ) * Complex.exp (Complex.I * (u : ℂ)))
      rw [norm_one, norm_mul, Complex.norm_of_nonneg hrw_mem.1,
        show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one] at h1
      rw [show Complex.I * (u : ℂ) = (u : ℂ) * Complex.I by ring]; linarith [hrw_mem.2]
  have hcont : Continuous ψ :=
    Continuous.rpow_const (Continuous.norm (continuous_const.sub (continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))))
      fun u ↦ Or.inl (hpos u).ne'
  have hper : Function.Periodic ψ (2 * Real.pi) := fun u ↦ by
    dsimp only [ψ]
    rw [show Complex.I * ((u + 2 * Real.pi : ℝ) : ℂ) = Complex.I * u + 2 * Real.pi * Complex.I
      by push_cast; ring, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hint_shift : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-q) =
      ∫ u in (0 : ℝ)..(2 * Real.pi), ψ u := by
    simp_rw [hterm]
    rw [intervalIntegral.integral_comp_add_right ψ φ, zero_add,
      show 2 * Real.pi + φ = φ + 2 * Real.pi by ring, hper.intervalIntegral_add_eq φ 0]
    simp
  have hcont_orig : Continuous (fun θ : ℝ ↦
      ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-q)) := by
    simp_rw [hterm]; exact hcont.comp (continuous_id.add continuous_const)
  rw [← ofReal_integral_eq_lintegral_ofReal hcont_orig.integrableOn_Ioc
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le, hint_shift]
  exact ENNReal.ofReal_le_ofReal (hFR (r * ‖w‖) hrw_mem)

theorem intervalIntegrable_one_sub_rpow {γ a : ℝ} (hγ : -1 < γ) (ha : a ≤ 1) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ γ) (Set.Ioo a 1) volume := by
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ γ) volume 0 (1 - a) :=
    intervalIntegral.intervalIntegrable_rpow' hγ
  have hint_r : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ γ) volume a 1 := by
    have h1 := (hint_u.comp_sub_left 1).symm
    rwa [sub_zero, sub_sub_cancel] at h1
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hint_r

private lemma forelliRudin_radial_slice_le {α q C₀ : ℝ}
    (hcirc : ∀ w ∈ ball (0 : ℂ) 1, ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
          (‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-q)) ≤
        ENNReal.ofReal (C₀ * (1 - r * ‖w‖) ^ (1 - q)))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
        ((1 - ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) ^ α /
          ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q) ≤
      ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C₀ * ((1 - r) ^ α * (1 - r * ‖w‖) ^ (1 - q))) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr.2
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hr2_le : (1 - r ^ 2) ^ α ≤ max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α := by
    rcases le_or_gt 0 α with hα0 | hα0
    · exact (Real.rpow_le_rpow h1r2.le (by nlinarith [hr.2] : 1 - r ^ 2 ≤ 2 * (1 - r)) hα0).trans
        ((Real.mul_rpow zero_le_two h1r.le).trans_le
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    · exact (Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1, hr.2]) hα0.le).trans
        (le_mul_of_one_le_left (Real.rpow_nonneg h1r.le α) (le_max_left _ _))
  have heq_int : ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
        ((1 - ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) ^ α /
          ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ q) =
      ENNReal.ofReal ((1 - r ^ 2) ^ α) * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
        (‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (-q)) := by
    rw [← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    rw [norm_mul, Complex.norm_of_nonneg hr.1.le, Complex.norm_exp_ofReal_mul_I, mul_one,
      div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg _), ENNReal.ofReal_mul (by positivity)]
  rw [heq_int]
  calc ENNReal.ofReal r * (ENNReal.ofReal ((1 - r ^ 2) ^ α) * _)
      ≤ 1 * (ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * (1 - r) ^ α) *
          ENNReal.ofReal (C₀ * (1 - r * ‖w‖) ^ (1 - q))) :=
        mul_le_mul (ENNReal.ofReal_le_one.mpr hr.2.le)
          (mul_le_mul (ENNReal.ofReal_le_ofReal hr2_le) (hcirc w hw r hr) zero_le (by positivity))
          zero_le zero_le
    _ = ENNReal.ofReal (max 1 ((2 : ℝ) ^ α) * C₀ * ((1 - r) ^ α * (1 - r * ‖w‖) ^ (1 - q))) := by
        rw [one_mul, ← ENNReal.ofReal_mul (by positivity)]; ring_nf

/-- **Forelli–Rudin weighted area estimate (supercritical case $\beta > 0$)**: for $\alpha > -1$ and
$\beta > 0$, there exists $C > 0$ such that
$\int_{\mathbb{D}} \frac{(1 - \|z\|^2)^\alpha}{\|1 - \bar{w} z\|^{2 + \alpha + \beta}}\,dm(z)
\le C (1 - \|w\|^2)^{-\beta}$ for all $w \in \mathbb{D}$. -/
theorem forelliRudin_diskArea_le {α β : ℝ} (hα : -1 < α) (hβ : 0 < β) :
    ∃ C > 0, ∀ w ∈ ball (0 : ℂ) 1,
      ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ (2 + α + β))
        ∂Complex.diskArea ≤ ENNReal.ofReal (C * (1 - ‖w‖ ^ 2) ^ (-β)) := by
  have hα1 : 0 < α + 1 := by linarith
  have hq : 1 < 2 + α + β := by linarith
  obtain ⟨C₀, hC₀, hcirc⟩ := circle_lintegral_forelliRudin_le hq
  let Kα : ℝ := max 1 ((2 : ℝ) ^ α)
  have hKα_pos : 0 < Kα := lt_max_of_lt_left zero_lt_one
  let C : ℝ := Real.pi⁻¹ * Kα * C₀ * (1 / β + 1 / (α + 1)) * (2 : ℝ) ^ β
  refine ⟨C, by positivity, fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have hmeas : Measurable (fun z : ℂ ↦
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ (2 + α + β))) := by fun_prop
  rw [lintegral_diskArea_polar hmeas]
  have hrad_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
        ((1 - ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) ^ α /
          ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (2 + α + β)) ≤
      ENNReal.ofReal (Kα * C₀ * ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α + β)))) := fun r hr ↦ by
    have hs := forelliRudin_radial_slice_le (α := α) hcirc hw hr
    rwa [show (1 : ℝ) - (2 + α + β) = -(1 + α + β) by ring] at hs
  have hsplit_int : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α + β))) ≤
      ENNReal.ofReal ((1 / β + 1 / (α + 1)) * (1 - ‖w‖) ^ (-β)) := by
    have hcov : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 ‖w‖ ∪ Set.Icc ‖w‖ 1 := fun r hr ↦
      (lt_or_ge r ‖w‖).imp (⟨hr.1, ·⟩) (⟨·, hr.2.le⟩)
    have hsub_union : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α + β))) ≤
        (∫⁻ r in Set.Ioo (0 : ℝ) ‖w‖, ENNReal.ofReal ((1 - r) ^ (-1 - β))) +
        (∫⁻ r in Set.Ioo ‖w‖ 1,
          ENNReal.ofReal ((1 - r) ^ α * (1 - ‖w‖) ^ (-(1 + α + β)))) := by
      refine ((lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)).trans ?_
      rw [← setLIntegral_congr Ioo_ae_eq_Icc]
      refine add_le_add (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
        (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
      · have h1r : 0 < 1 - r := by linarith [hr.2, hw1]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α + β))
            ≤ (1 - r) ^ α * (1 - r) ^ (-(1 + α + β)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1, hw1]) (by linarith))
                (Real.rpow_nonneg h1r.le α)
          _ = (1 - r) ^ (-1 - β) := by rw [← Real.rpow_add h1r]; congr 1; ring
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h1w (by nlinarith [hr.2, norm_nonneg w]) (by linarith))
          (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) α))
    have hI1 : ∫⁻ r in Set.Ioo (0 : ℝ) ‖w‖, ENNReal.ofReal ((1 - r) ^ (-1 - β)) ≤
        ENNReal.ofReal ((1 / β) * (1 - ‖w‖) ^ (-β)) := by
      by_cases hw0 : ‖w‖ = 0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have hcont1 : ContinuousOn (fun r : ℝ ↦ (1 - r) ^ (-1 - β)) (Set.Icc 0 ‖w‖) :=
          ContinuousOn.rpow_const (continuous_const.sub continuous_id).continuousOn fun r hr ↦
            Or.inl (sub_ne_zero.mpr (hr.2.trans_lt hw1).ne')
        have hint1 : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (-1 - β)) (Set.Ioo 0 ‖w‖) volume :=
          hcont1.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint1
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
            Real.rpow_nonneg (by linarith [hr.2, hw1]) _),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hw_pos.le,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-1 - β)) 1,
          sub_zero, integral_rpow (Or.inr ⟨by linarith, Set.notMem_uIcc_of_lt h1w one_pos⟩)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [Real.one_rpow, show -1 - β + 1 = -β by ring,
          show (1 - (1 - ‖w‖) ^ (-β)) / (-β) = ((1 - ‖w‖) ^ (-β) - 1) / β by ring]
        linarith [div_le_div_of_nonneg_right
          (show (1 - ‖w‖) ^ (-β) - 1 ≤ (1 - ‖w‖) ^ (-β) by linarith) hβ.le,
          show ((1 - ‖w‖) ^ (-β)) / β = (1 / β) * (1 - ‖w‖) ^ (-β) by ring]
    have hI2 : ∫⁻ r in Set.Ioo ‖w‖ 1,
          ENNReal.ofReal ((1 - r) ^ α * (1 - ‖w‖) ^ (-(1 + α + β))) ≤
        ENNReal.ofReal ((1 / (α + 1)) * (1 - ‖w‖) ^ (-β)) := by
      have hint_on : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α * (1 - ‖w‖) ^ (-(1 + α + β)))
          (Set.Ioo ‖w‖ 1) volume :=
        (intervalIntegrable_one_sub_rpow hα hw1.le).mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) α) (Real.rpow_nonneg h1w.le _)),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hw1.le,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ α) 1, sub_self,
        integral_rpow (Or.inl hα), Real.zero_rpow hα1.ne', sub_zero]
      refine le_of_eq (congrArg ENNReal.ofReal ?_)
      rw [div_mul_eq_mul_div, ← Real.rpow_add h1w, show α + 1 + -(1 + α + β) = -β by ring]; ring
    refine hsub_union.trans ((add_le_add hI1 hI2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  have hpi_inv : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, _
      ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Kα * C₀ * ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α + β)))) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hrad_le) _
    _ = ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (Kα * C₀) *
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α + β)))) := by
        congr 1; simp_rw [ENNReal.ofReal_mul (mul_nonneg hKα_pos.le hC₀.le)]
        exact lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (Kα * C₀) *
          ENNReal.ofReal ((1 / β + 1 / (α + 1)) * (1 - ‖w‖) ^ (-β))) :=
        mul_le_mul_right (mul_le_mul_right hsplit_int _) _
    _ ≤ ENNReal.ofReal (C * (1 - ‖w‖ ^ 2) ^ (-β)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hpi_inv]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_fr hw
        have h1w_le : (1 - ‖w‖) ^ (-β) ≤ (2 : ℝ) ^ β * (1 - ‖w‖ ^ 2) ^ (-β) := by
          have h1 : (1 - ‖w‖ ^ 2) / 2 ≤ 1 - ‖w‖ := by nlinarith [hw1]
          calc (1 - ‖w‖) ^ (-β) ≤ ((1 - ‖w‖ ^ 2) / 2) ^ (-β) :=
                Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr hβ.le)
            _ = (2 : ℝ) ^ β * (1 - ‖w‖ ^ 2) ^ (-β) := by
                rw [div_eq_mul_inv, Real.mul_rpow h1w2_pos.le (by norm_num),
                  Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv, mul_comm]
        have hcoef : 0 ≤ Real.pi⁻¹ * Kα * C₀ * (1 / β + 1 / (α + 1)) := by positivity
        dsimp only [C]
        calc Real.pi⁻¹ * (Kα * C₀ * ((1 / β + 1 / (α + 1)) * (1 - ‖w‖) ^ (-β)))
            = Real.pi⁻¹ * Kα * C₀ * (1 / β + 1 / (α + 1)) * (1 - ‖w‖) ^ (-β) := by ring
          _ ≤ Real.pi⁻¹ * Kα * C₀ * (1 / β + 1 / (α + 1)) *
                ((2 : ℝ) ^ β * (1 - ‖w‖ ^ 2) ^ (-β)) := mul_le_mul_of_nonneg_left h1w_le hcoef
          _ = Real.pi⁻¹ * Kα * C₀ * (1 / β + 1 / (α + 1)) * (2 : ℝ) ^ β *
                (1 - ‖w‖ ^ 2) ^ (-β) := by ring

/-- **Forelli–Rudin weighted area estimate (subcritical case $c < 2 + \alpha$)**: for $\alpha > -1$
and $c < 2 + \alpha$, there exists $C > 0$ such that
$\int_{\mathbb{D}} \frac{(1 - \|z\|^2)^\alpha}{\|1 - \bar{w} z\|^c}\,dm(z) \le C$ for all
$w \in \mathbb{D}$. -/
theorem forelliRudin_diskArea_lt_le {α c : ℝ} (hα : -1 < α) (hc : c < 2 + α) :
    ∃ C > 0, ∀ w ∈ ball (0 : ℂ) 1,
      ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ c) ∂Complex.diskArea ≤
        ENNReal.ofReal C := by
  let c' : ℝ := max ((3 + α) / 2) ((c + 2 + α) / 2)
  have hc'1 : 1 < c' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hc_lt : c < c' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hc'_ub : c' < 2 + α := max_lt (by linarith) (by linarith)
  have hden_c' : 0 < 2 + α - c' := by linarith
  obtain ⟨C₀, hC₀, hcirc⟩ := circle_lintegral_forelliRudin_le hc'1
  let Kα : ℝ := max 1 ((2 : ℝ) ^ α)
  have hKα_pos : 0 < Kα := lt_max_of_lt_left zero_lt_one
  let C : ℝ := Real.pi⁻¹ * Kα * (2 : ℝ) ^ (c' - c) * C₀ / (2 + α - c')
  refine ⟨C, by positivity, fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hmeas : Measurable (fun z : ℂ ↦
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ c)) := by fun_prop
  have hmeas' : Measurable (fun z : ℂ ↦
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ c')) := by fun_prop
  have hpt : ∀ᵐ z ∂Complex.diskArea,
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ c) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (c' - c)) *
          ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ c') := by
    filter_upwards [diskArea_ae_mem_ball_fr] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hd_pos : 0 < ‖1 - star w * z‖ :=
      norm_pos_iff.mpr (Complex.one_sub_star_mul_ne_zero hw1 hz1.le)
    have hd_le2 : ‖1 - star w * z‖ ≤ 2 :=
      (norm_sub_le 1 _).trans (by
        rw [norm_one, norm_mul, norm_star]
        nlinarith [norm_nonneg w, norm_nonneg z, hw1, hz1])
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_left_comm ((2 : ℝ) ^ (c' - c))]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (one_sub_norm_sq_pos_fr hz).le α)
    rw [← Real.rpow_neg hd_pos.le, ← Real.rpow_neg hd_pos.le]
    have h1 : (‖1 - star w * z‖ / 2) ^ (-c) ≤ (‖1 - star w * z‖ / 2) ^ (-c') :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) (by linarith)
    rw [div_eq_mul_inv, Real.mul_rpow hd_pos.le (by norm_num),
      Real.mul_rpow hd_pos.le (by norm_num), Real.inv_rpow zero_le_two, Real.inv_rpow zero_le_two,
      Real.rpow_neg zero_le_two, Real.rpow_neg zero_le_two, inv_inv, inv_inv] at h1
    calc ‖1 - star w * z‖ ^ (-c)
        = (‖1 - star w * z‖ ^ (-c) * (2 : ℝ) ^ c) * (2 : ℝ) ^ (-c) := by
          rw [mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ (‖1 - star w * z‖ ^ (-c') * (2 : ℝ) ^ c') * (2 : ℝ) ^ (-c) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (2 : ℝ) ^ (c' - c) * ‖1 - star w * z‖ ^ (-c') := by
          rw [mul_assoc, ← Real.rpow_add two_pos, ← sub_eq_add_neg, mul_comm]
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul _ hmeas', lintegral_diskArea_polar hmeas']
  have hrad_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
        ((1 - ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) ^ α /
          ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ c') ≤
      ENNReal.ofReal (Kα * C₀ * (1 - r) ^ (1 + α - c')) := fun r hr ↦ by
    have h1r : 0 < 1 - r := sub_pos.mpr hr.2
    have hs := forelliRudin_radial_slice_le (α := α) hcirc hw hr
    have hrw_ge : (1 - r * ‖w‖) ^ (1 - c') ≤ (1 - r) ^ (1 - c') :=
      Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1, hw1]) (by linarith)
    refine hs.trans (ENNReal.ofReal_le_ofReal ?_)
    calc max 1 ((2 : ℝ) ^ α) * C₀ * ((1 - r) ^ α * (1 - r * ‖w‖) ^ (1 - c'))
        ≤ Kα * C₀ * ((1 - r) ^ α * (1 - r) ^ (1 - c')) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hrw_ge (Real.rpow_nonneg h1r.le α))
            (mul_nonneg hKα_pos.le hC₀.le)
      _ = Kα * C₀ * (1 - r) ^ (1 + α - c') := by
          rw [← Real.rpow_add h1r, show α + (1 - c') = 1 + α - c' by ring]
  have hint_r : ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((1 - r) ^ (1 + α - c')) =
      ENNReal.ofReal (1 / (2 + α - c')) := by
    have hexp : -1 < 1 + α - c' := by linarith
    have hint_on : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (1 + α - c')) (Set.Ioo 0 1) volume :=
      intervalIntegrable_one_sub_rpow hexp zero_le_one
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
        Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) _),
      Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 + α - c')) 1,
      sub_self, sub_zero, integral_rpow (Or.inl hexp), Real.one_rpow,
      show 1 + α - c' + 1 = 2 + α - c' by ring, Real.zero_rpow hden_c'.ne', sub_zero]
  have hpi_inv : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  calc ENNReal.ofReal ((2 : ℝ) ^ (c' - c)) * (ENNReal.ofReal Real.pi⁻¹ * _)
      ≤ ENNReal.ofReal ((2 : ℝ) ^ (c' - c)) * (ENNReal.ofReal Real.pi⁻¹ *
          ∫⁻ r in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (Kα * C₀ * (1 - r) ^ (1 + α - c'))) :=
        mul_le_mul_right (mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hrad_le) _) _
    _ = ENNReal.ofReal C := by
        simp_rw [ENNReal.ofReal_mul (mul_nonneg hKα_pos.le hC₀.le)]
        rw [lintegral_const_mul _ (by fun_prop), hint_r, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul hpi_inv, ← ENNReal.ofReal_mul (by positivity)]
        dsimp only [C]; congr 1; ring

/-- **Forelli–Rudin weighted area estimate (critical case $c = 2 + \alpha$)**: for $\alpha > -1$,
there exists $C > 0$ such that
$\int_{\mathbb{D}} \frac{(1 - \|z\|^2)^\alpha}{\|1 - \bar{w} z\|^{2 + \alpha}}\,dm(z)
\le C \log\left(\frac{4}{1 - \|w\|^2}\right)$ for all $w \in \mathbb{D}$. -/
theorem forelliRudin_diskArea_eq_le {α : ℝ} (hα : -1 < α) :
    ∃ C > 0, ∀ w ∈ ball (0 : ℂ) 1,
      ∫⁻ z, ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ (2 + α)) ∂Complex.diskArea ≤
        ENNReal.ofReal (C * Real.log (4 / (1 - ‖w‖ ^ 2))) := by
  have hα1 : 0 < α + 1 := by linarith
  have hq : 1 < 2 + α := by linarith
  obtain ⟨C₀, hC₀, hcirc⟩ := circle_lintegral_forelliRudin_le hq
  let Kα : ℝ := max 1 ((2 : ℝ) ^ α)
  have hKα_pos : 0 < Kα := lt_max_of_lt_left zero_lt_one
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C : ℝ := Real.pi⁻¹ * Kα * C₀ * (1 + 1 / ((α + 1) * Real.log 2))
  refine ⟨C, by positivity, fun w hw ↦ ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w : 0 < 1 - ‖w‖ := sub_pos.mpr hw1
  have h1w2 : 0 < 1 - ‖w‖ ^ 2 := one_sub_norm_sq_pos_fr hw
  have hlog4_ge : Real.log 2 ≤ Real.log (4 / (1 - ‖w‖ ^ 2)) :=
    Real.log_le_log zero_lt_two (by rw [le_div_iff₀ h1w2]; nlinarith [norm_nonneg w])
  have hlog_sub_le : -Real.log (1 - ‖w‖) ≤ Real.log (4 / (1 - ‖w‖ ^ 2)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr h1w)
      (by rw [inv_eq_one_div, div_le_div_iff₀ h1w h1w2]; nlinarith [norm_nonneg w])
  have hmeas : Measurable (fun z : ℂ ↦
      ENNReal.ofReal ((1 - ‖z‖ ^ 2) ^ α / ‖1 - star w * z‖ ^ (2 + α))) := by fun_prop
  rw [lintegral_diskArea_polar hmeas]
  have hrad_le : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal r * ∫⁻ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal
        ((1 - ‖(r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2) ^ α /
          ‖1 - star w * ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ (2 + α)) ≤
      ENNReal.ofReal (Kα * C₀ * ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α)))) := fun r hr ↦ by
    have hs := forelliRudin_radial_slice_le (α := α) hcirc hw hr
    rwa [show (1 : ℝ) - (2 + α) = -(1 + α) by ring] at hs
  have hsplit : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α))) ≤
      ENNReal.ofReal ((1 + 1 / ((α + 1) * Real.log 2)) * Real.log (4 / (1 - ‖w‖ ^ 2))) := by
    have hcov : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 ‖w‖ ∪ Set.Icc ‖w‖ 1 := fun r hr ↦
      (lt_or_ge r ‖w‖).imp (⟨hr.1, ·⟩) (⟨·, hr.2.le⟩)
    have hsub_u : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α))) ≤
        (∫⁻ r in Set.Ioo (0 : ℝ) ‖w‖, ENNReal.ofReal ((1 - r)⁻¹)) +
        (∫⁻ r in Set.Ioo ‖w‖ 1, ENNReal.ofReal ((1 - r) ^ α * (1 - ‖w‖) ^ (-(1 + α)))) := by
      refine ((lintegral_mono_set hcov).trans (lintegral_union_le _ _ _)).trans ?_
      rw [← setLIntegral_congr Ioo_ae_eq_Icc]
      refine add_le_add (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
        (setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_)
      · have h1r : 0 < 1 - r := by linarith [hr.2, hw1]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α))
            ≤ (1 - r) ^ α * (1 - r) ^ (-(1 + α)) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos h1r (by nlinarith [hr.1, hw1]) (by linarith))
                (Real.rpow_nonneg h1r.le α)
          _ = (1 - r)⁻¹ := by
              rw [← Real.rpow_add h1r, show α + -(1 + α) = -1 by ring, Real.rpow_neg_one]
      · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos h1w (by nlinarith [hr.2, norm_nonneg w]) (by linarith))
          (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) α))
    have hI1 : ∫⁻ r in Set.Ioo (0 : ℝ) ‖w‖, ENNReal.ofReal ((1 - r)⁻¹) ≤
        ENNReal.ofReal (Real.log (4 / (1 - ‖w‖ ^ 2))) := by
      by_cases hw0 : ‖w‖ = 0
      · simp [hw0]
      · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
        have hcont1 : ContinuousOn (fun r : ℝ ↦ (1 - r)⁻¹) (Set.Icc 0 ‖w‖) :=
          ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun r hr ↦
            sub_ne_zero.mpr (hr.2.trans_lt hw1).ne'
        have hint1 : IntegrableOn (fun r : ℝ ↦ (1 - r)⁻¹) (Set.Ioo 0 ‖w‖) volume :=
          hcont1.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        rw [← ofReal_integral_eq_lintegral_ofReal hint1
          (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
            inv_nonneg.mpr (by linarith [hr.2, hw1])),
          Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hw_pos.le,
          intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u⁻¹) 1, sub_zero,
          integral_inv_of_pos h1w zero_lt_one, one_div, Real.log_inv]
        exact ENNReal.ofReal_le_ofReal hlog_sub_le
    have hI2 : ∫⁻ r in Set.Ioo ‖w‖ 1, ENNReal.ofReal ((1 - r) ^ α * (1 - ‖w‖) ^ (-(1 + α))) ≤
        ENNReal.ofReal ((1 / ((α + 1) * Real.log 2)) * Real.log (4 / (1 - ‖w‖ ^ 2))) := by
      have hint_on : IntegrableOn (fun r : ℝ ↦ (1 - r) ^ α * (1 - ‖w‖) ^ (-(1 + α)))
          (Set.Ioo ‖w‖ 1) volume :=
        (intervalIntegrable_one_sub_rpow hα hw1.le).mul_const _
      rw [← ofReal_integral_eq_lintegral_ofReal hint_on
        (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hr.2.le) α) (Real.rpow_nonneg h1w.le _)),
        Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hw1.le,
        intervalIntegral.integral_mul_const,
        intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ α) 1, sub_self,
        integral_rpow (Or.inl hα), Real.zero_rpow hα1.ne', sub_zero]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_mul_eq_mul_div, ← Real.rpow_add h1w, show α + 1 + -(1 + α) = 0 by ring,
        Real.rpow_zero]
      calc (1 : ℝ) / (α + 1) = (1 / ((α + 1) * Real.log 2)) * Real.log 2 := by
            field_simp [hlog2_pos.ne', hα1.ne']
        _ ≤ (1 / ((α + 1) * Real.log 2)) * Real.log (4 / (1 - ‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hlog4_ge (by positivity)
    refine hsub_u.trans ((add_le_add hI1 hI2).trans_eq ?_)
    rw [← ENNReal.ofReal_add (hlog2_pos.le.trans hlog4_ge)
      (mul_nonneg (by positivity) (hlog2_pos.le.trans hlog4_ge)), one_add_mul]
  have hpi_inv : 0 ≤ Real.pi⁻¹ := inv_nonneg.mpr Real.pi_pos.le
  calc ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1, _
      ≤ ENNReal.ofReal Real.pi⁻¹ * ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (Kα * C₀ * ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α)))) :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioo hrad_le) _
    _ = ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (Kα * C₀) *
          ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - r) ^ α * (1 - r * ‖w‖) ^ (-(1 + α)))) := by
        congr 1; simp_rw [ENNReal.ofReal_mul (mul_nonneg hKα_pos.le hC₀.le)]
        exact lintegral_const_mul _ (by fun_prop)
    _ ≤ ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal (Kα * C₀) *
          ENNReal.ofReal ((1 + 1 / ((α + 1) * Real.log 2)) * Real.log (4 / (1 - ‖w‖ ^ 2)))) :=
        mul_le_mul_right (mul_le_mul_right hsplit _) _
    _ = ENNReal.ofReal (C * Real.log (4 / (1 - ‖w‖ ^ 2))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hpi_inv]
        dsimp only [C]; congr 1; ring

end PolarAndForelliRudin

/-! ### 2. Weighted Inner-Function Defect vs Derivative Integrals -/

section InnerDefectAndDeriv

/-- Möbius-weighted inner-function defect integral
$\int_{\mathbb{D}} \|f(z)\|^{p^*} (1 - \|S(z)\|^2)^p (1 - \|z\|^2)^{q - p}
(1 - \|\sigma_a(z)\|^2)^s\,dm(z)$ valued in `ℝ≥0∞`. -/
def innerDefectIntegral (p q s pStar : ℝ) (f S : ℂ → ℂ) (a : ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal
    (‖f z‖ ^ pStar * (1 - ‖S z‖ ^ 2) ^ p * (1 - ‖z‖ ^ 2) ^ (q - p) *
      (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea

theorem innerDefectIntegral_def (p q s pStar : ℝ) (f S : ℂ → ℂ) (a : ℂ) :
    innerDefectIntegral p q s pStar f S a = ∫⁻ z, ENNReal.ofReal
      (‖f z‖ ^ pStar * (1 - ‖S z‖ ^ 2) ^ p * (1 - ‖z‖ ^ 2) ^ (q - p) *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea := rfl

/-- Möbius-weighted inner-function derivative integral
$\int_{\mathbb{D}} \|f(z)\|^{p^*} \|S'(z)\|^p (1 - \|z\|^2)^q
(1 - \|\sigma_a(z)\|^2)^s\,dm(z)$ valued in `ℝ≥0∞`. -/
def innerDerivIntegral (p q s pStar : ℝ) (f S : ℂ → ℂ) (a : ℂ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal
    (‖f z‖ ^ pStar * ‖deriv S z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q *
      (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea

theorem innerDerivIntegral_def (p q s pStar : ℝ) (f S : ℂ → ℂ) (a : ℂ) :
    innerDerivIntegral p q s pStar f S a = ∫⁻ z, ENNReal.ofReal
      (‖f z‖ ^ pStar * ‖deriv S z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q *
        (1 - ‖Complex.mobiusInvolution a z‖ ^ 2) ^ s) ∂Complex.diskArea := rfl

/-- Schwarz–Pick contraction bound $(1 - \|z\|^2)\|g'(z)\| \le 1 - \|g(z)\|^2$ for any holomorphic
function $g$ on $\mathbb{D}$ satisfying $\|g(z)\| \le 1$ for all $z \in \mathbb{D}$. -/
theorem one_sub_norm_sq_mul_norm_deriv_le_one_sub_norm_sq {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 - ‖z‖ ^ 2) * ‖deriv g z‖ ≤ 1 - ‖g z‖ ^ 2 := by
  by_cases hex : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖g z₀‖ = 1
  · obtain ⟨z₀, hz₀, hnorm1⟩ := hex
    have hconst : Set.EqOn g (Function.const ℂ (g z₀)) (ball (0 : ℂ) 1) :=
      Complex.eq_const_of_exists_max hg hz₀ fun w hw ↦ (hle w hw).trans_eq hnorm1.symm
    have hder0 : deriv g z = 0 := by
      have hev : g =ᶠ[𝓝 z] fun _ ↦ g z₀ :=
        Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw ↦ hconst hw
      rw [hev.deriv_eq, deriv_const]
    have hgz : g z = g z₀ := hconst hz
    rw [hder0, norm_zero, mul_zero, hgz, hnorm1, one_pow, sub_self]
  · push Not at hex
    have hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦
      mem_ball_zero_iff.mpr (lt_of_le_of_ne (hle w hw) (hex w hw))
    have hsp := TauCeti.norm_deriv_div_one_sub_norm_sq_le hg hmaps hz
    have h1z : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_fr hz
    have h1g : 0 < 1 - ‖g z‖ ^ 2 := one_sub_norm_sq_pos_fr (hmaps hz)
    rw [div_le_div_iff₀ h1g h1z, one_mul] at hsp
    linarith

/-- Monotonicity of `fSpaceEnergy p s g` in the integrability exponent $p$ ($0 < p_1 \le p_2$) for
any holomorphic function $g$ on $\mathbb{D}$ bounded by $1$ in modulus. -/
theorem fSpaceEnergy_mono_of_norm_le_one {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ ≤ p₂) (s : ℝ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hle : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1) :
    fSpaceEnergy p₂ s g ≤ fSpaceEnergy p₁ s g := by
  rw [fSpaceEnergy_def, fSpaceEnergy_def]
  refine iSup₂_mono fun a ha ↦ lintegral_mono_ae ?_
  filter_upwards [diskArea_ae_mem_ball_fr] with z hz
  refine ENNReal.ofReal_le_ofReal ?_
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_fr hz
  have hsp : ‖deriv g z‖ * (1 - ‖z‖ ^ 2) ≤ 1 := by
    linarith [one_sub_norm_sq_mul_norm_deriv_le_one_sub_norm_sq hg hle hz, sq_nonneg ‖g z‖]
  refine mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (one_sub_norm_sq_pos_fr (Complex.mapsTo_mobiusInvolution_ball ha hz)).le s)
  by_cases hd0 : deriv g z = 0
  · simp [hd0, Real.zero_rpow hp₁.ne', Real.zero_rpow (hp₁.trans_le hp₁₂).ne']
  · have hd_pos : 0 < ‖deriv g z‖ := norm_pos_iff.mpr hd0
    have hprod_le : (‖deriv g z‖ * (1 - ‖z‖ ^ 2)) ^ (p₂ - p₁) ≤ 1 :=
      Real.rpow_le_one (by positivity) hsp (sub_nonneg.mpr hp₁₂)
    calc ‖deriv g z‖ ^ p₂ * (1 - ‖z‖ ^ 2) ^ (p₂ - 2)
        = (‖deriv g z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (p₁ - 2)) *
            (‖deriv g z‖ * (1 - ‖z‖ ^ 2)) ^ (p₂ - p₁) := by
          rw [Real.mul_rpow hd_pos.le hz_pos.le, mul_mul_mul_comm, ← Real.rpow_add hd_pos,
            ← Real.rpow_add hz_pos]
          congr 2 <;> ring
      _ ≤ ‖deriv g z‖ ^ p₁ * (1 - ‖z‖ ^ 2) ^ (p₁ - 2) :=
          mul_le_of_le_one_right (by positivity) hprod_le

/-- **General lower bound for weighted inner-function integrals**: for every $p > 0$, real
parameters $q, s, p^* \in \mathbb{R}$, function $f : \mathbb{C} \to \mathbb{C}$, inner function $S$
on $\mathbb{D}$, and $a \in \mathbb{D}$, `innerDerivIntegral` is at most `innerDefectIntegral`. -/
theorem innerDerivIntegral_le_innerDefectIntegral {p : ℝ} (hp : 0 < p) (q s pStar : ℝ)
    (f : ℂ → ℂ) {S : ℂ → ℂ} (hS : Complex.IsDiskInnerFunction S) {a : ℂ}
    (ha : a ∈ ball (0 : ℂ) 1) :
    innerDerivIntegral p q s pStar f S a ≤ innerDefectIntegral p q s pStar f S a := by
  rw [innerDerivIntegral_def, innerDefectIntegral_def]
  refine lintegral_mono_ae ?_
  filter_upwards [diskArea_ae_mem_ball_fr] with z hz
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (one_sub_norm_sq_pos_fr (Complex.mapsTo_mobiusInvolution_ball ha hz)).le s))
  have hz_pos : 0 < 1 - ‖z‖ ^ 2 := one_sub_norm_sq_pos_fr hz
  have hsp := one_sub_norm_sq_mul_norm_deriv_le_one_sub_norm_sq hS.differentiableOn
    (fun w hw ↦ hS.norm_le_one hw) hz
  have hrew : ‖deriv S z‖ ^ p * (1 - ‖z‖ ^ 2) ^ q =
      (‖deriv S z‖ * (1 - ‖z‖ ^ 2)) ^ p * (1 - ‖z‖ ^ 2) ^ (q - p) := by
    rw [Real.mul_rpow (norm_nonneg _) hz_pos.le, mul_assoc, ← Real.rpow_add hz_pos,
      add_sub_cancel]
  rw [mul_assoc (‖f z‖ ^ pStar), hrew, mul_assoc (‖f z‖ ^ pStar)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hz_pos.le _))
    (Real.rpow_nonneg (norm_nonneg _) _)
  exact Real.rpow_le_rpow (by positivity) (by linarith) hp.le


end InnerDefectAndDeriv

end

end Papers.arxiv_2208_03706
