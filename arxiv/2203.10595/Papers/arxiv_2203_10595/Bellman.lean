/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "On the Fragility of the
   Basis on the Hamilton-Jacobi-Bellman Equation in Economic Dynamics", arXiv:2203.10595 (v4),
   https://arxiv.org/abs/2203.10595, DOI: https://doi.org/10.1016/j.jmateco.2024.102940.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2203_10595.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Dynamic-Programming Bellman Inequalities and Concavity of the Value Function

Trajectory concatenation across switching times, the finite-horizon dynamic-programming Bellman
inequality and optimality equality, and concavity of the
value function $\bar{V}$ on $\mathbb{R}_{++}$ under Assumptions U and F.

## Main declarations

* `Papers.arxiv_2203_10595.concatFun`, `Papers.arxiv_2203_10595.IsAdmissible.concat`:
  concatenation of admissible trajectories across a switching time $t > 0$.
* `Papers.arxiv_2203_10595.eval6_bellman_ineq`,
  `Papers.arxiv_2203_10595.eval7_bellman_eq`:
  finite-horizon Bellman inequality and optimality equality.
* `Papers.arxiv_2203_10595.valueFunctionReal_concaveOn`:
  concavity of $\bar{V}$ on $(0, \infty)$.

## Source correspondence

* `main.tex` (`arXiv:2203.10595v4`):
  Appendix Section B (, , Subsections B.1--B.2).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2203_10595

section ConcatAndBellman

/-- Concatenation of two functions `g₁` on `[0, t]` and `g₂(· - t)` on `(t, ∞)`. -/
@[expose] noncomputable def concatFun (g₁ g₂ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  if s ≤ t then g₁ s else g₂ (s - t)

theorem concatFun_def (g₁ g₂ : ℝ → ℝ) (t s : ℝ) :
    concatFun g₁ g₂ t s = if s ≤ t then g₁ s else g₂ (s - t) := rfl

@[simp]
theorem concatFun_of_le (g₁ g₂ : ℝ → ℝ) {t s : ℝ} (hst : s ≤ t) :
    concatFun g₁ g₂ t s = g₁ s := by simp [concatFun_def, hst]

@[simp]
theorem concatFun_of_gt (g₁ g₂ : ℝ → ℝ) {t s : ℝ} (hts : t < s) :
    concatFun g₁ g₂ t s = g₂ (s - t) := by simp [concatFun_def, not_le.mpr hts]

private lemma measurable_ereal_toReal : Measurable EReal.toReal :=
  EReal.measurable_of_measurable_real measurable_id

private lemma measurable_ereal_toENNReal : Measurable EReal.toENNReal :=
  EReal.measurable_of_measurable_real ENNReal.measurable_ofReal

private lemma measurable_ereal_neg_toENNReal : Measurable (fun x : EReal ↦ (-x).toENNReal) :=
  EReal.measurable_of_measurable_real (ENNReal.measurable_ofReal.comp measurable_neg)

private lemma lintegral_Ioi_split_shift {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ s in Ioi (0 : ℝ), φ s) =
      (∫⁻ s in Ioc (0 : ℝ) t, φ s) + ∫⁻ s in Ioi (0 : ℝ), φ (s + t) := by
  conv_lhs => rw [← Ioc_union_Ioi_eq_Ioi ht]
  rw [lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]; congr 1
  have hmp : MeasurePreserving (fun s : ℝ ↦ s + t)
      (volume.restrict (Ioi (0 : ℝ))) (volume.restrict (Ioi t)) := by
    have hpre : (fun s : ℝ ↦ s + t) ⁻¹' Ioi t = Ioi (0 : ℝ) := by ext s; simp
    simpa [hpre] using (measurePreserving_add_right (volume : Measure ℝ) t).restrict_preimage
      (s := Ioi t) measurableSet_Ioi
  exact (hmp.lintegral_comp hφ).symm

private lemma lintegral_Ioc_eq_ofReal_intervalIntegral {g : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hg_nn : ∀ s ∈ Ioc 0 t, 0 ≤ g s) (hg_int : IntervalIntegrable g volume 0 t) :
    (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (g s)) = ENNReal.ofReal (∫ s in (0 : ℝ)..t, g s) := by
  rw [intervalIntegral.integral_of_le ht,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hg_int)
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hg_nn))]

private lemma integral_discounted_split_at {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (hmeas : Measurable (fun s ↦ u (c s))) {t : ℝ} (ht : 0 ≤ t) :
    posDiscountedIntegral ρ u c =
      (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c s)).toENNReal) +
        ENNReal.ofReal (Real.exp (-ρ * t)) * posDiscountedIntegral ρ u (fun s ↦ c (s + t)) ∧
    negDiscountedIntegral ρ u c =
      (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (c s)).toENNReal) +
        ENNReal.ofReal (Real.exp (-ρ * t)) * negDiscountedIntegral ρ u (fun s ↦ c (s + t)) := by
  have hexp : ∀ s : ℝ, ENNReal.ofReal (Real.exp (-ρ * (s + t))) =
      ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (Real.exp (-ρ * s)) := fun s ↦ by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; ring_nf
  have hm_exp : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-ρ * s))) :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
  refine ⟨?_, ?_⟩
  · rw [posDiscountedIntegral_def]
    rw [lintegral_Ioi_split_shift
      (φ := fun s ↦ ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c s)).toENNReal)
      (hm_exp.mul (measurable_ereal_toENNReal.comp hmeas)) ht]
    congr 1; simp_rw [hexp, mul_assoc]
    exact lintegral_const_mul (ENNReal.ofReal (Real.exp (-ρ * t)))
      (f := fun s ↦ ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c (s + t))).toENNReal)
      (hm_exp.mul (measurable_ereal_toENNReal.comp (hmeas.comp (measurable_id.add_const t))))
  · rw [negDiscountedIntegral_def]
    rw [lintegral_Ioi_split_shift
      (φ := fun s ↦ ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (c s)).toENNReal)
      (hm_exp.mul (measurable_ereal_neg_toENNReal.comp hmeas)) ht]
    congr 1; simp_rw [hexp, mul_assoc]
    exact lintegral_const_mul (ENNReal.ofReal (Real.exp (-ρ * t)))
      (f := fun s ↦ ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (c (s + t))).toENNReal)
      (hm_exp.mul (measurable_ereal_neg_toENNReal.comp (hmeas.comp (measurable_id.add_const t))))

private lemma finite_parts_of_bounds {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (hdef : IntegralDefined ρ u c) (hbot : ⊥ < discountedUtility ρ u c)
    (htop : discountedUtility ρ u c < ⊤) :
    posDiscountedIntegral ρ u c < ⊤ ∧ negDiscountedIntegral ρ u c < ⊤ := by
  rw [discountedUtility_def] at hbot htop
  rcases hdef.pos_or_neg_lt_top with hp | hn
  · refine ⟨hp, ?_⟩
    by_contra hnt; rw [not_lt, top_le_iff] at hnt
    rw [hnt, ← EReal.coe_ennreal_toReal hp.ne] at hbot; simp at hbot
  · refine ⟨?_, hn⟩
    by_contra hpt; rw [not_lt, top_le_iff] at hpt
    rw [hpt, ← EReal.coe_ennreal_toReal hn.ne] at htop; simp at htop

theorem finite_parts_of_discountedUtility_eq_coe {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (hdef : IntegralDefined ρ u c) {v : ℝ} (hv : discountedUtility ρ u c = (v : EReal)) :
    posDiscountedIntegral ρ u c < ⊤ ∧ negDiscountedIntegral ρ u c < ⊤ :=
  finite_parts_of_bounds hdef (hv ▸ EReal.bot_lt_coe v) (hv ▸ EReal.coe_lt_top v)

theorem integrableOn_discounted_toReal_of_finite_parts {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (hmeas : Measurable (fun s ↦ u (c s)))
    (hp : posDiscountedIntegral ρ u c < ⊤) (hn : negDiscountedIntegral ρ u c < ⊤) :
    IntegrableOn (fun s ↦ Real.exp (-ρ * s) * (u (c s)).toReal) (Ioi 0) ∧
      ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ⊥ < u (c s) ∧ u (c s) < ⊤ := by
  have hnot_bot : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), u (c s) ≠ ⊥ := by
    by_contra hbot; rw [ae_iff] at hbot
    have hpos_m : 0 < volume.restrict (Ioi (0 : ℝ)) {s | u (c s) = ⊥} :=
      pos_iff_ne_zero.mpr (by simpa [Classical.not_not] using hbot)
    have hge : ∫⁻ _ in {s | u (c s) = ⊥}, (⊤ : ℝ≥0∞) ∂(volume.restrict (Ioi (0 : ℝ))) ≤
        negDiscountedIntegral ρ u c :=
      (setLIntegral_mono' (hmeas (measurableSet_singleton ⊥)) fun s hs ↦ by
        have hs' : u (c s) = ⊥ := hs
        rw [hs', EReal.neg_bot, EReal.toENNReal_top,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']).trans
        (setLIntegral_le_lintegral _ _)
    rw [setLIntegral_const, ENNReal.top_mul hpos_m.ne'] at hge
    exact not_top_lt (hge.trans_lt hn)
  have hnot_top : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), u (c s) ≠ ⊤ := by
    by_contra htop; rw [ae_iff] at htop
    have hpos_m : 0 < volume.restrict (Ioi (0 : ℝ)) {s | u (c s) = ⊤} :=
      pos_iff_ne_zero.mpr (by simpa [Classical.not_not] using htop)
    have hge : ∫⁻ _ in {s | u (c s) = ⊤}, (⊤ : ℝ≥0∞) ∂(volume.restrict (Ioi (0 : ℝ))) ≤
        posDiscountedIntegral ρ u c :=
      (setLIntegral_mono' (hmeas (measurableSet_singleton ⊤)) fun s hs ↦ by
        have hs' : u (c s) = ⊤ := hs
        rw [hs', EReal.toENNReal_top,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne']).trans
        (setLIntegral_le_lintegral _ _)
    rw [setLIntegral_const, ENNReal.top_mul hpos_m.ne'] at hge
    exact not_top_lt (hge.trans_lt hp)
  have hae_fin : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ⊥ < u (c s) ∧ u (c s) < ⊤ := by
    filter_upwards [hnot_bot, hnot_top] with s hb ht
    exact ⟨bot_lt_iff_ne_bot.mpr hb, lt_top_iff_ne_top.mpr ht⟩
  have hsm : AEStronglyMeasurable (fun s ↦ Real.exp (-ρ * s) * (u (c s)).toReal)
      (volume.restrict (Ioi 0)) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.mul
      (measurable_ereal_toReal.comp hmeas)).aestronglyMeasurable
  have hnorm : HasFiniteIntegral (fun s ↦ Real.exp (-ρ * s) * (u (c s)).toReal)
      (volume.restrict (Ioi 0)) := by
    dsimp [HasFiniteIntegral]
    have hm_exp : Measurable (fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-ρ * s))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hsum : (∫⁻ s in Ioi (0 : ℝ),
        (ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c s)).toENNReal +
          ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (c s)).toENNReal)) =
        posDiscountedIntegral ρ u c + negDiscountedIntegral ρ u c :=
      lintegral_add_left
        (f := fun s ↦ ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c s)).toENNReal)
        (hm_exp.mul (measurable_ereal_toENNReal.comp hmeas)) _
    refine (?_ : _ ≤ posDiscountedIntegral ρ u c + negDiscountedIntegral ρ u c).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hp, hn⟩)
    rw [← hsum]; refine lintegral_mono_ae ?_
    filter_upwards [hae_fin] with s ⟨hb, ht⟩
    cases huc : u (c s) with
    | bot => rw [huc] at hb; simp at hb
    | top => rw [huc] at ht; simp at ht
    | coe r =>
      rw [EReal.toReal_coe, Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _),
        ENNReal.ofReal_mul (Real.exp_nonneg _), ← mul_add]
      refine mul_le_mul_right ?_ _
      rcases le_total 0 r with hr0 | hr0
      · simp [abs_of_nonneg hr0, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr0)]
      · simp [abs_of_nonpos hr0, ENNReal.ofReal_of_nonpos hr0]
  exact ⟨⟨hsm, hnorm⟩, hae_fin⟩

theorem discountedUtility_eq_integral_of_integrableOn {ρ : ℝ} {u : ℝ → EReal} {c : ℝ → ℝ}
    (hmeas : Measurable (fun s ↦ u (c s)))
    (hp : posDiscountedIntegral ρ u c < ⊤) (hn : negDiscountedIntegral ρ u c < ⊤) :
    discountedUtility ρ u c =
      ((∫ s in Ioi (0 : ℝ), Real.exp (-ρ * s) * (u (c s)).toReal : ℝ) : EReal) := by
  obtain ⟨hint, hae_fin⟩ := integrableOn_discounted_toReal_of_finite_parts hmeas hp hn
  have hpos_eq : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-ρ * s) * (u (c s)).toReal)) =
      posDiscountedIntegral ρ u c := by
    refine lintegral_congr_ae ?_; filter_upwards [hae_fin] with s ⟨hb, ht⟩
    cases huc : u (c s) with
    | bot => rw [huc] at hb; simp at hb
    | top => rw [huc] at ht; simp at ht
    | coe r =>
      rw [EReal.toReal_coe, EReal.real_coe_toENNReal,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hneg_eq : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (-(Real.exp (-ρ * s) * (u (c s)).toReal))) =
      negDiscountedIntegral ρ u c := by
    refine lintegral_congr_ae ?_; filter_upwards [hae_fin] with s ⟨hb, ht⟩
    cases huc : u (c s) with
    | bot => rw [huc] at hb; simp at hb
    | top => rw [huc] at ht; simp at ht
    | coe r =>
      rw [EReal.toReal_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal,
        show -(Real.exp (-ρ * s) * r) = Real.exp (-ρ * s) * (-r) by ring,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [discountedUtility_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    EReal.coe_sub _ _, hpos_eq, hneg_eq, EReal.coe_ennreal_toReal hp.ne,
    EReal.coe_ennreal_toReal hn.ne]

theorem integrableOn_concat_Icc {g₁ g₂ : ℝ → ℝ} {t B : ℝ} (ht : 0 ≤ t) (htB : t ≤ B)
    (hg₁ : IntegrableOn g₁ (Icc 0 t)) (hg₂ : IntegrableOn g₂ (Icc 0 (B - t))) :
    IntegrableOn (concatFun g₁ g₂ t) (Icc 0 B) := by
  have h1 : IntegrableOn (concatFun g₁ g₂ t) (Icc 0 t) :=
    hg₁.congr_fun (fun x hx ↦ (concatFun_of_le g₁ g₂ hx.2).symm) measurableSet_Icc
  have h2 : IntegrableOn (concatFun g₁ g₂ t) (Icc t B) := by
    have hmp : MeasurePreserving (fun r : ℝ ↦ r - t)
        (volume.restrict (Icc t B)) (volume.restrict (Icc 0 (B - t))) := by
      have hpre : (fun r : ℝ ↦ r - t) ⁻¹' Icc 0 (B - t) = Icc t B := by
        ext r; simp only [mem_preimage, mem_Icc]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      simpa [hpre] using (measurePreserving_sub_right (volume : Measure ℝ) t).restrict_preimage
        (s := Icc 0 (B - t)) measurableSet_Icc
    refine (hmp.integrable_comp_of_integrable hg₂).congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ x : ℝ, x ≠ t := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with x hxt hx
    exact (concatFun_of_gt g₁ g₂ (lt_of_le_of_ne hx.1 hxt.symm)).symm
  rw [← Icc_union_Icc_eq_Icc ht htB]; exact h1.union h2

private lemma isAdmissible_concat_of_integralDefined {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    {k₀ : ℝ} {k₁ c₁ k₂ c₂ : ℝ → ℝ} (hf : AssumptionF f)
    (hadm₁ : IsAdmissible ρ u f k₀ k₁ c₁) {t : ℝ} (ht : 0 < t)
    (hadm₂ : IsAdmissible ρ u f (k₁ t) k₂ c₂)
    (hdef : IntegralDefined ρ u (concatFun c₁ c₂ t)) :
    IsAdmissible ρ u f k₀ (concatFun k₁ k₂ t) (concatFun c₁ c₂ t) := by
  have hk0 : concatFun k₁ k₂ t 0 = k₀ := by
    rw [concatFun_of_le k₁ k₂ ht.le, hadm₁.apply_zero]
  have hk_nn : ∀ s ≥ 0, 0 ≤ concatFun k₁ k₂ t s := fun s hs ↦ by
    rcases le_or_gt s t with hst | hts
    · rw [concatFun_of_le k₁ k₂ hst]; exact hadm₁.k_nonneg hs
    · rw [concatFun_of_gt k₁ k₂ hts]; exact hadm₂.k_nonneg (by linarith)
  have hc_nn : ∀ s ≥ 0, 0 ≤ concatFun c₁ c₂ t s := fun s hs ↦ by
    rcases le_or_gt s t with hst | hts
    · rw [concatFun_of_le c₁ c₂ hst]; exact hadm₁.c_nonneg hs
    · rw [concatFun_of_gt c₁ c₂ hts]; exact hadm₂.c_nonneg (by linarith)
  have hc_loc : LocallyIntegrableOn (concatFun c₁ c₂ t) (Ici 0) := fun s hs ↦ by
    let B : ℝ := max (t + 1) (s + 1)
    have htB : t ≤ B := by dsimp [B]; linarith [le_max_left (t + 1) (s + 1)]
    have hsB : s < B := by dsimp [B]; linarith [le_max_right (t + 1) (s + 1)]
    have hs0 : (-1 : ℝ) < s := by linarith [mem_Ici.mp hs]
    refine ⟨Ici 0 ∩ Ioo (-1) B,
      inter_mem_nhdsWithin (Ici 0) (isOpen_Ioo.mem_nhds ⟨hs0, hsB⟩),
      (integrableOn_concat_Icc ht.le htB
        (hadm₁.c_locallyIntegrableOn.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
        (hadm₂.c_locallyIntegrableOn.integrableOn_compact_subset Icc_subset_Ici_self
          isCompact_Icc)).mono_set fun x hx ↦ ⟨hx.1, hx.2.2.le⟩⟩
  have hk_cont : ∀ T > 0, ContinuousOn (concatFun k₁ k₂ t) (Icc 0 T) := fun T hT ↦ by
    have hk₁_cont : ContinuousOn k₁ (Icc 0 (max t T)) := by
      simpa only [uIcc_of_le (ht.le.trans (le_max_left t T))] using
        (hadm₁.k_ac (lt_of_lt_of_le ht (le_max_left t T))).continuousOn
    rcases le_or_gt T t with hTt | htT
    · exact (hk₁_cont.mono (Icc_subset_Icc_right (hTt.trans (le_max_left t T)))).congr
        fun s hs ↦ concatFun_of_le k₁ k₂ (hs.2.trans hTt)
    · have hk₂_cont : ContinuousOn k₂ (Icc 0 (T - t)) := by
        simpa only [uIcc_of_le (sub_nonneg.mpr htT.le)] using
          (hadm₂.k_ac (sub_pos.mpr htT)).continuousOn
      have hleft : ContinuousOn (concatFun k₁ k₂ t) (Icc 0 t) :=
        (hk₁_cont.mono (Icc_subset_Icc_right (le_max_left t T))).congr
          fun s hs ↦ concatFun_of_le k₁ k₂ hs.2
      have hright : ContinuousOn (concatFun k₁ k₂ t) (Icc t T) := by
        have hcomp : ContinuousOn (fun s ↦ k₂ (s - t)) (Icc t T) :=
          hk₂_cont.comp (continuous_id.sub continuous_const).continuousOn
            fun s hs ↦ ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 t⟩
        refine hcomp.congr fun s hs ↦ ?_
        dsimp only
        rcases eq_or_lt_of_le hs.1 with rfl | hst
        · rw [concatFun_of_le k₁ k₂ le_rfl, sub_self, hadm₂.apply_zero]
        · exact concatFun_of_gt k₁ k₂ hst
      rw [← Icc_union_Icc_eq_Icc ht.le htT.le]
      exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  have hk_ac_and_deriv : ∀ T > 0,
      AbsolutelyContinuousOnInterval (concatFun k₁ k₂ t) 0 T ∧
        ∀ᵐ r ∂volume.restrict (Icc 0 T),
          HasDerivAt (concatFun k₁ k₂ t)
            (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) r := fun T hT ↦ by
    have hdiff_int :
        IntegrableOn (fun r ↦ f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) (Icc 0 T) :=
      ((hf.continuousOn.comp (hk_cont T hT) fun r hr ↦ hk_nn r hr.1).integrableOn_Icc).sub
        (hc_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le hdiff_int).mpr fun s hs ↦ ?_
    rw [hk0]
    rcases le_or_gt s t with hst | hts
    · have hcongr : (∫ r in (0 : ℝ)..s, (f (k₁ r) - c₁ r)) =
          ∫ r in (0 : ℝ)..s, (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le hs.1] at hr
          rw [concatFun_of_le k₁ k₂ (hr.2.trans hst), concatFun_of_le c₁ c₂ (hr.2.trans hst)]
      rw [concatFun_of_le k₁ k₂ hst, hadm₁.eq_add_intervalIntegral hf hs.1, hcongr]
    · have hi_0t :
          IntervalIntegrable (fun r ↦ f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
          (hdiff_int.mono_set (Icc_subset_Icc_right (hts.le.trans hs.2)))
      have hi_ts :
          IntervalIntegrable (fun r ↦ f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) volume t s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hts.le).mpr
          (hdiff_int.mono_set (Icc_subset_Icc ht.le hs.2))
      have hcongr1 : (∫ r in (0 : ℝ)..t, (f (k₁ r) - c₁ r)) =
          ∫ r in (0 : ℝ)..t, (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le ht.le] at hr
          rw [concatFun_of_le k₁ k₂ hr.2, concatFun_of_le c₁ c₂ hr.2]
      have hcongr2 : (∫ r in (0 : ℝ)..(s - t), (f (k₂ r) - c₂ r)) =
          ∫ r in t..s, (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) := by
        have hcomp := intervalIntegral.integral_comp_sub_right (fun r ↦ f (k₂ r) - c₂ r) t
          (a := t) (b := s)
        rw [sub_self] at hcomp; rw [← hcomp]
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ r : ℝ, r ≠ t := by simp [ae_iff, measure_singleton]
        filter_upwards [hne] with r hrt hr
        rw [uIoc_of_le hts.le] at hr
        have hgt : t < r := lt_of_le_of_ne hr.1.le hrt.symm
        rw [concatFun_of_gt k₁ k₂ hgt, concatFun_of_gt c₁ c₂ hgt]
      calc concatFun k₁ k₂ t s = k₂ (s - t) := concatFun_of_gt k₁ k₂ hts
        _ = k₁ t + ∫ r in (0 : ℝ)..(s - t), (f (k₂ r) - c₂ r) :=
            hadm₂.eq_add_intervalIntegral hf (sub_nonneg.mpr hts.le)
        _ = (k₀ + ∫ r in (0 : ℝ)..t, (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r)) +
              ∫ r in t..s, (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) := by
            rw [hadm₁.eq_add_intervalIntegral hf ht.le, hcongr1, hcongr2]
        _ = k₀ + ∫ r in (0 : ℝ)..s, (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) := by
            rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hi_0t hi_ts]
  have hae_ioi : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)),
      HasDerivAt (concatFun k₁ k₂ t)
        (f (concatFun k₁ k₂ t r) - concatFun c₁ c₂ t r) r := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ (ae_restrict_iff' measurableSet_Icc).mp
      (hk_ac_and_deriv ((n + 1 : ℕ) : ℝ) (by positivity)).2] with r hall hr
    obtain ⟨n, hn⟩ := exists_nat_gt r
    exact hall n ⟨hr.le, by push_cast; linarith⟩
  exact isAdmissible_iff.mpr
    ⟨hk_nn, hc_nn, fun T hT ↦ (hk_ac_and_deriv T hT).1, hc_loc, hdef, hae_ioi, hk0⟩

theorem measurable_u_concatFun {u : ℝ → EReal} {c₁ c₂ : ℝ → ℝ}
    (hmeas₁ : Measurable (fun s ↦ u (c₁ s))) (hmeas₂ : Measurable (fun s ↦ u (c₂ s))) (t : ℝ) :
    Measurable (fun s ↦ u (concatFun c₁ c₂ t s)) := by
  have heq : (fun s ↦ u (concatFun c₁ c₂ t s)) =
      fun s ↦ if s ≤ t then u (c₁ s) else u (c₂ (s - t)) := by
    ext s; dsimp [concatFun]; split_ifs <;> rfl
  rw [heq]
  exact Measurable.ite measurableSet_Iic hmeas₁ (hmeas₂.comp (measurable_id.sub_const t))

theorem integral_discounted_concat_split {ρ : ℝ} {u : ℝ → EReal} {c₁ c₂ : ℝ → ℝ}
    (hmeas₁ : Measurable (fun s ↦ u (c₁ s))) (hmeas₂ : Measurable (fun s ↦ u (c₂ s)))
    {t : ℝ} (ht : 0 ≤ t) :
    posDiscountedIntegral ρ u (concatFun c₁ c₂ t) =
      (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c₁ s)).toENNReal) +
        ENNReal.ofReal (Real.exp (-ρ * t)) * posDiscountedIntegral ρ u c₂ ∧
    negDiscountedIntegral ρ u (concatFun c₁ c₂ t) =
      (∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (c₁ s)).toENNReal) +
        ENNReal.ofReal (Real.exp (-ρ * t)) * negDiscountedIntegral ρ u c₂ := by
  obtain ⟨hp, hn⟩ := integral_discounted_split_at (ρ := ρ)
    (measurable_u_concatFun hmeas₁ hmeas₂ t) ht
  have hp_sh : posDiscountedIntegral ρ u (fun s ↦ concatFun c₁ c₂ t (s + t)) =
      posDiscountedIntegral ρ u c₂ :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      have hgt : t < s + t := by linarith [mem_Ioi.mp hs]
      dsimp only; rw [concatFun_of_gt c₁ c₂ hgt, add_sub_cancel_right]
  have hn_sh : negDiscountedIntegral ρ u (fun s ↦ concatFun c₁ c₂ t (s + t)) =
      negDiscountedIntegral ρ u c₂ :=
    setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
      have hgt : t < s + t := by linarith [mem_Ioi.mp hs]
      dsimp only; rw [concatFun_of_gt c₁ c₂ hgt, add_sub_cancel_right]
  have hp_ioc :
      (∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-ρ * s)) * (u (concatFun c₁ c₂ t s)).toENNReal) =
        ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c₁ s)).toENNReal :=
    setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [concatFun_of_le c₁ c₂ hs.2]
  have hn_ioc :
      (∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (concatFun c₁ c₂ t s)).toENNReal) =
        ∫⁻ s in Ioc (0 : ℝ) t, ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (c₁ s)).toENNReal :=
    setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by rw [concatFun_of_le c₁ c₂ hs.2]
  rw [hp_sh, hp_ioc] at hp; rw [hn_sh, hn_ioc] at hn
  exact ⟨hp, hn⟩

/-- Concatenation of two admissible trajectories `(k₁, c₁) ∈ A_{k₀}` and
`(k₂, c₂) ∈ A_{k₁(t)}` at switching time `t > 0` produces an admissible trajectory in `A_{k₀}`
whenever `(k₂, c₂)` has finite positive and negative discounted utility integrals. -/
theorem IsAdmissible.concat {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ} {k₀ : ℝ}
    {k₁ c₁ k₂ c₂ : ℝ → ℝ} (hf : AssumptionF f)
    (hadm₁ : IsAdmissible ρ u f k₀ k₁ c₁) {t : ℝ} (ht : 0 < t)
    (hadm₂ : IsAdmissible ρ u f (k₁ t) k₂ c₂)
    (hfin₂ : posDiscountedIntegral ρ u c₂ < ⊤ ∧ negDiscountedIntegral ρ u c₂ < ⊤) :
    IsAdmissible ρ u f k₀ (concatFun k₁ k₂ t) (concatFun c₁ c₂ t) := by
  have hmeas_c := measurable_u_concatFun
    hadm₁.integralDefined.measurable hadm₂.integralDefined.measurable t
  refine isAdmissible_concat_of_integralDefined hf hadm₁ ht hadm₂ (integralDefined_iff.mpr
    ⟨hmeas_c, ?_⟩)
  obtain ⟨hpos_split, hneg_split⟩ := integral_discounted_concat_split
    hadm₁.integralDefined.measurable hadm₂.integralDefined.measurable ht.le
  rcases hadm₁.integralDefined.pos_or_neg_lt_top with hp₁ | hn₁
  · left; rw [hpos_split]
    exact ENNReal.add_lt_top.mpr
      ⟨(lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hp₁,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₂.1⟩
  · right; rw [hneg_split]
    exact ENNReal.add_lt_top.mpr
      ⟨(lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hn₁,
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₂.2⟩

private lemma concat_discountedUtility_eq {ρ : ℝ} {u : ℝ → EReal} {c₁ c₂ : ℝ → ℝ}
    (hmeas₁ : Measurable (fun s ↦ u (c₁ s))) (hmeas₂ : Measurable (fun s ↦ u (c₂ s)))
    {t : ℝ} (ht : 0 < t)
    (hc₁_fin : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), ⊥ < u (c₁ s) ∧ u (c₁ s) < ⊤)
    (hc₁_int : IntervalIntegrable (fun s ↦ Real.exp (-ρ * s) * (u (c₁ s)).toReal) volume 0 t)
    (hfin₂ : posDiscountedIntegral ρ u c₂ < ⊤ ∧ negDiscountedIntegral ρ u c₂ < ⊤) :
    discountedUtility ρ u (concatFun c₁ c₂ t) =
      ((∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (c₁ s)).toReal : ℝ) : EReal) +
        ((Real.exp (-ρ * t) : ℝ) : EReal) * discountedUtility ρ u c₂ := by
  obtain ⟨hpos_split, hneg_split⟩ := integral_discounted_concat_split hmeas₁ hmeas₂ ht.le
  let g (s : ℝ) : ℝ := Real.exp (-ρ * s) * (u (c₁ s)).toReal
  have hg_pos_int : IntervalIntegrable (fun s ↦ max (g s) 0) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hc₁_int).pos_part
  have hg_neg_int : IntervalIntegrable (fun s ↦ max (-g s) 0) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp hc₁_int.neg).pos_part
  have hpos_ioc :
      (∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-ρ * s)) * (u (c₁ s)).toENNReal) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..t, max (g s) 0) := by
    rw [← lintegral_Ioc_eq_ofReal_intervalIntegral ht.le (fun _ _ ↦ le_max_right _ _) hg_pos_int]
    refine lintegral_congr_ae ?_
    filter_upwards [hc₁_fin] with s ⟨hb, ht_top⟩
    dsimp [g]
    cases huc : u (c₁ s) with
    | bot => rw [huc] at hb; simp at hb
    | top => rw [huc] at ht_top; simp at ht_top
    | coe r =>
      rw [EReal.toReal_coe, EReal.real_coe_toENNReal]
      rcases le_total 0 r with hr0 | hr0
      · rw [max_eq_left (mul_nonneg (Real.exp_nonneg _) hr0),
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
      · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hr0),
          ENNReal.ofReal_of_nonpos hr0, mul_zero, ENNReal.ofReal_zero]
  have hneg_ioc :
      (∫⁻ s in Ioc (0 : ℝ) t,
          ENNReal.ofReal (Real.exp (-ρ * s)) * (-u (c₁ s)).toENNReal) =
        ENNReal.ofReal (∫ s in (0 : ℝ)..t, max (-g s) 0) := by
    rw [← lintegral_Ioc_eq_ofReal_intervalIntegral ht.le (fun _ _ ↦ le_max_right _ _) hg_neg_int]
    refine lintegral_congr_ae ?_
    filter_upwards [hc₁_fin] with s ⟨hb, ht_top⟩
    dsimp [g]
    cases huc : u (c₁ s) with
    | bot => rw [huc] at hb; simp at hb
    | top => rw [huc] at ht_top; simp at ht_top
    | coe r =>
      rw [EReal.toReal_coe, ← EReal.coe_neg, EReal.real_coe_toENNReal]
      rcases le_total 0 r with hr0 | hr0
      · rw [max_eq_right (neg_nonpos.mpr (mul_nonneg (Real.exp_nonneg _) hr0)),
          ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hr0), mul_zero, ENNReal.ofReal_zero]
      · rw [max_eq_left (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hr0)),
          show -(Real.exp (-ρ * s) * r) = Real.exp (-ρ * s) * (-r) by ring,
          ENNReal.ofReal_mul (Real.exp_nonneg _)]
  rw [hpos_ioc] at hpos_split; rw [hneg_ioc] at hneg_split
  have hg_split : (∫ s in (0 : ℝ)..t, g s) =
      (∫ s in (0 : ℝ)..t, max (g s) 0) - ∫ s in (0 : ℝ)..t, max (-g s) 0 := by
    rw [← intervalIntegral.integral_sub hg_pos_int hg_neg_int]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rcases le_total 0 (g s) with hgs | hgs <;> simp [hgs]
  have hp_c : posDiscountedIntegral ρ u (concatFun c₁ c₂ t) < ⊤ := by
    rw [hpos_split]; exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₂.1⟩
  have hn_c : negDiscountedIntegral ρ u (concatFun c₁ c₂ t) < ⊤ := by
    rw [hneg_split]; exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₂.2⟩
  have hp_toReal : (posDiscountedIntegral ρ u (concatFun c₁ c₂ t)).toReal =
      (∫ s in (0 : ℝ)..t, max (g s) 0) +
        Real.exp (-ρ * t) * (posDiscountedIntegral ρ u c₂).toReal := by
    rw [hpos_split, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₂.1).ne,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg ht.le fun _ _ ↦ le_max_right _ _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  have hn_toReal : (negDiscountedIntegral ρ u (concatFun c₁ c₂ t)).toReal =
      (∫ s in (0 : ℝ)..t, max (-g s) 0) +
        Real.exp (-ρ * t) * (negDiscountedIntegral ρ u c₂).toReal := by
    rw [hneg_split, ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin₂.2).ne,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg ht.le fun _ _ ↦ le_max_right _ _),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg _)]
  rw [discountedUtility_def, ← EReal.coe_ennreal_toReal hp_c.ne,
    ← EReal.coe_ennreal_toReal hn_c.ne, discountedUtility_def,
    ← EReal.coe_ennreal_toReal hfin₂.1.ne, ← EReal.coe_ennreal_toReal hfin₂.2.ne,
    hp_toReal, hn_toReal, hg_split]
  norm_cast; ring

/-- **Bellman inequality (, Appendix Subsection B.1).**
For any admissible pair `(k, c) ∈ A_{k₀}` (`k₀ > 0`) and `t > 0` with `k(t) > 0`, when `u(c(s))`
is finite and discounted-integrable on `[0, t]` and `valueFunction` is finite on `(0, ∞)`,
`∫_0^t e^{-ρ s} u(c(s)) ds + e^{-ρ t} V̄(k(t)) ≤ V̄(k₀)`. -/
theorem eval6_bellman_ineq {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hU : AssumptionU u) (hF : AssumptionF f)
    {k₀ : ℝ} (hk₀ : 0 < k₀) {k c : ℝ → ℝ} (hadm : IsAdmissible ρ u f k₀ k c)
    {t : ℝ} (ht_pos : 0 < t) (hkt_pos : 0 < k t)
    (hc_bot : ∀ s ∈ Icc 0 t, ⊥ < u (c s))
    (hc_int : IntervalIntegrable (fun s ↦ Real.exp (-ρ * s) * (u (c s)).toReal) volume 0 t)
    (hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal)) :
    (((∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (c s)).toReal) +
        Real.exp (-ρ * t) * valueFunctionReal ρ u f (k t) : ℝ) : EReal) ≤
      valueFunction ρ u f k₀ := by
  obtain ⟨v₀, hv₀⟩ := hfin k₀ hk₀
  obtain ⟨vt, hvt⟩ := hfin (k t) hkt_pos
  rw [hv₀, show valueFunctionReal ρ u f (k t) = vt by simp [valueFunctionReal_def, hvt],
    EReal.coe_le_coe_iff]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hexp_pos : 0 < Real.exp (-ρ * t) := Real.exp_pos _
  have hlt : ((vt - ε / Real.exp (-ρ * t) : ℝ) : EReal) < valueFunction ρ u f (k t) := by
    rw [hvt, EReal.coe_lt_coe_iff]; linarith [div_pos hε hexp_pos]
  obtain ⟨k₂, c₂, hadm₂, hgt₂⟩ := exists_isAdmissible_gt_of_lt_valueFunction hlt
  have hle₂ : discountedUtility ρ u c₂ ≤ (vt : EReal) :=
    hvt ▸ le_valueFunction_of_isAdmissible hadm₂
  have hfin₂ := finite_parts_of_bounds hadm₂.integralDefined
    ((EReal.bot_lt_coe _).trans hgt₂) (hle₂.trans_lt (EReal.coe_lt_top vt))
  have hconcat_le : discountedUtility ρ u (concatFun c c₂ t) ≤ (v₀ : EReal) :=
    hv₀ ▸ le_valueFunction_of_isAdmissible (hadm.concat hF ht_pos hadm₂ hfin₂)
  have hc_fin : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), ⊥ < u (c s) ∧ u (c s) < ⊤ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
      ⟨hc_bot s ⟨hs.1.le, hs.2⟩, hU.lt_top (hadm.c_nonneg hs.1.le)⟩)
  rw [concat_discountedUtility_eq hadm.integralDefined.measurable hadm₂.integralDefined.measurable
    ht_pos hc_fin hc_int hfin₂] at hconcat_le
  set w₂ : ℝ := (posDiscountedIntegral ρ u c₂).toReal - (negDiscountedIntegral ρ u c₂).toReal
  have h2_eq : discountedUtility ρ u c₂ = (w₂ : EReal) := by
    rw [discountedUtility_def, ← EReal.coe_ennreal_toReal hfin₂.1.ne,
      ← EReal.coe_ennreal_toReal hfin₂.2.ne]; rfl
  rw [h2_eq] at hgt₂ hconcat_le; norm_cast at hgt₂ hconcat_le
  have hmul : Real.exp (-ρ * t) * vt - ε ≤ Real.exp (-ρ * t) * w₂ := by
    have := mul_le_mul_of_nonneg_left hgt₂.le hexp_pos.le
    rwa [mul_sub, mul_div_cancel₀ _ hexp_pos.ne'] at this
  linarith

/-- **Bellman optimality equality (, Appendix Subsection B.1).**
If `(k*, c*) ∈ A_{k₀}` is an optimal solution and `t > 0`, then:
1. the time-shifted trajectory `(s ↦ k*(s + t), s ↦ c*(s + t))` is an optimal solution from `k*(t)`,
2. `s ↦ e^{-ρ s} u(c*(s)).toReal` is interval-integrable on `[0, t]`, and
3. `V̄(k₀) = ∫_0^t e^{-ρ s} u(c*(s)) ds + e^{-ρ t} V̄(k*(t))`. -/
theorem eval7_bellman_eq {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hF : AssumptionF f)
    {k₀ : ℝ} {kstar cstar : ℝ → ℝ} (hopt : IsOptimalSolution ρ u f k₀ kstar cstar)
    {t : ℝ} (ht_pos : 0 < t) :
    IsOptimalSolution ρ u f (kstar t) (fun s ↦ kstar (s + t)) (fun s ↦ cstar (s + t)) ∧
      IntervalIntegrable (fun s ↦ Real.exp (-ρ * s) * (u (cstar s)).toReal) volume 0 t ∧
      valueFunctionReal ρ u f k₀ =
        (∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (cstar s)).toReal) +
          Real.exp (-ρ * t) * valueFunctionReal ρ u f (kstar t) := by
  let kplus : ℝ → ℝ := fun s ↦ kstar (s + t)
  let cplus : ℝ → ℝ := fun s ↦ cstar (s + t)
  obtain ⟨v₀, hv₀⟩ := hopt.finite
  have hfin₀ := finite_parts_of_discountedUtility_eq_coe hopt.isAdmissible.integralDefined hv₀
  obtain ⟨hpos_split, hneg_split⟩ :=
    integral_discounted_split_at (ρ := ρ) hopt.isAdmissible.integralDefined.measurable ht_pos.le
  have hexp_pos : 0 < Real.exp (-ρ * t) := Real.exp_pos _
  have hfin_plus : posDiscountedIntegral ρ u cplus < ⊤ ∧ negDiscountedIntegral ρ u cplus < ⊤ := by
    refine ⟨?_, ?_⟩
    · by_contra hpt; rw [not_lt, top_le_iff] at hpt
      have hle : ENNReal.ofReal (Real.exp (-ρ * t)) * posDiscountedIntegral ρ u cplus ≤
          posDiscountedIntegral ρ u cstar := by rw [hpos_split]; exact le_add_self
      rw [hpt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hexp_pos).ne'] at hle
      exact not_top_lt (hle.trans_lt hfin₀.1)
    · by_contra hnt; rw [not_lt, top_le_iff] at hnt
      have hle : ENNReal.ofReal (Real.exp (-ρ * t)) * negDiscountedIntegral ρ u cplus ≤
          negDiscountedIntegral ρ u cstar := by rw [hneg_split]; exact le_add_self
      rw [hnt, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hexp_pos).ne'] at hle
      exact not_top_lt (hle.trans_lt hfin₀.2)
  have hplus_adm : IsAdmissible ρ u f (kstar t) kplus cplus := by
    have hcplus_loc : LocallyIntegrableOn cplus (Ici 0) := fun s hs ↦ by
      obtain ⟨U, hU_mem, hU_int⟩ := hopt.isAdmissible.c_locallyIntegrableOn (s + t)
        (by simp; linarith [mem_Ici.mp hs])
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhdsWithin_iff.mp hU_mem
      refine ⟨Ici 0 ∩ Metric.ball s r,
        inter_mem_nhdsWithin (Ici 0) (Metric.ball_mem_nhds s hr_pos), ?_⟩
      have hpre : (fun x : ℝ ↦ x + t) ⁻¹' (Ici t ∩ Metric.ball (s + t) r) =
          Ici 0 ∩ Metric.ball s r := by
        ext x; simp only [mem_preimage, mem_inter_iff, Metric.mem_ball, Real.dist_eq, mem_Ici]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by simpa [add_sub_add_right_eq_sub] using h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by linarith, by simpa [add_sub_add_right_eq_sub] using h2⟩⟩
      have hmp : MeasurePreserving (fun x : ℝ ↦ x + t)
          (volume.restrict (Ici 0 ∩ Metric.ball s r))
          (volume.restrict (Ici t ∩ Metric.ball (s + t) r)) := by
        rw [← hpre]
        exact (measurePreserving_add_right (volume : Measure ℝ) t).restrict_preimage
          (s := Ici t ∩ Metric.ball (s + t) r) (measurableSet_Ici.inter measurableSet_ball)
      exact hmp.integrable_comp_of_integrable
        (hU_int.mono_set fun y ⟨hy1, hy2⟩ ↦ hr_sub ⟨hy2, by simp; linarith [mem_Ici.mp hy1]⟩)
    have hae_d : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt kplus (f (kplus s) - cplus s) s := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have hae := (measurePreserving_add_right (volume : Measure ℝ) t).quasiMeasurePreserving.ae
        ((ae_restrict_iff' measurableSet_Ioi).mp hopt.isAdmissible.ae_hasDerivAt)
      filter_upwards [hae] with s hs hs0
      exact ((hs (mem_Ioi.mpr (by linarith [mem_Ioi.mp hs0]))).comp s
        ((hasDerivAt_id s).add_const t)).congr_deriv (by ring)
    have hac_plus : ∀ T > 0, AbsolutelyContinuousOnInterval kplus 0 T := fun T hT ↦ by
      have hk_cont : ContinuousOn kplus (Icc 0 T) := by
        have hac := hopt.isAdmissible.k_ac (by linarith : 0 < T + t)
        have hc0 : ContinuousOn kstar (Icc 0 (T + t)) := by
          simpa only [uIcc_of_le (by linarith : 0 ≤ T + t)] using hac.continuousOn
        exact hc0.comp (continuous_id.add continuous_const).continuousOn
          fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hdiff_int : IntegrableOn (fun s ↦ f (kplus s) - cplus s) (Icc 0 T) :=
        ((hF.continuousOn.comp hk_cont fun s hs ↦
          hopt.isAdmissible.k_nonneg (by linarith [hs.1])).integrableOn_Icc).sub
          (hcplus_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
      refine ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hT.le hdiff_int).mpr fun s hs ↦ ?_).1
      have heq_st := hopt.isAdmissible.eq_add_intervalIntegral hF (by linarith [hs.1] : 0 ≤ s + t)
      have heq_t := hopt.isAdmissible.eq_add_intervalIntegral hF ht_pos.le
      have hc0 : ContinuousOn kstar (Icc 0 (T + t)) := by
        simpa only [uIcc_of_le (by linarith : 0 ≤ T + t)] using
          (hopt.isAdmissible.k_ac (by linarith : 0 < T + t)).continuousOn
      have hg_int : IntegrableOn (fun r ↦ f (kstar r) - cstar r) (Icc 0 (T + t)) :=
        ((hF.continuousOn.comp hc0 fun r hr ↦ hopt.isAdmissible.k_nonneg hr.1).integrableOn_Icc).sub
          (hopt.isAdmissible.c_locallyIntegrableOn.integrableOn_compact_subset
            Icc_subset_Ici_self isCompact_Icc)
      have hi_0t : IntervalIntegrable (fun r ↦ f (kstar r) - cstar r) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht_pos.le).mpr
          (hg_int.mono_set (Icc_subset_Icc_right (by linarith)))
      have hi_tst : IntervalIntegrable (fun r ↦ f (kstar r) - cstar r) volume t (s + t) :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hs.1])).mpr
          (hg_int.mono_set (Icc_subset_Icc ht_pos.le (by linarith [hs.2])))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_0t hi_tst] at heq_st
      have hshift : (∫ r in (0 : ℝ)..s, (f (kplus r) - cplus r)) =
          ∫ r in t..(s + t), (f (kstar r) - cstar r) := by
        simpa [zero_add] using intervalIntegral.integral_comp_add_right
          (fun r ↦ f (kstar r) - cstar r) t (a := 0) (b := s)
      dsimp [kplus]; rw [zero_add, hshift]; linarith
    exact isAdmissible_iff.mpr ⟨fun s hs ↦ hopt.isAdmissible.k_nonneg (by linarith),
      fun s hs ↦ hopt.isAdmissible.c_nonneg (by linarith), hac_plus, hcplus_loc,
      integralDefined_iff.mpr
        ⟨hopt.isAdmissible.integralDefined.measurable.comp (measurable_id.add_const t),
          Or.inl hfin_plus.1⟩,
      hae_d, by simp [kplus]⟩
  set w_plus : ℝ :=
    (posDiscountedIntegral ρ u cplus).toReal - (negDiscountedIntegral ρ u cplus).toReal
  have hplus_val_eq : discountedUtility ρ u cplus = (w_plus : EReal) := by
    rw [discountedUtility_def, ← EReal.coe_ennreal_toReal hfin_plus.1.ne,
      ← EReal.coe_ennreal_toReal hfin_plus.2.ne]; rfl
  obtain ⟨hint_ioi, hae_fin⟩ := integrableOn_discounted_toReal_of_finite_parts
    hopt.isAdmissible.integralDefined.measurable hfin₀.1 hfin₀.2
  have hc_int_t :
      IntervalIntegrable (fun s ↦ Real.exp (-ρ * s) * (u (cstar s)).toReal) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht_pos.le).mpr
      (hint_ioi.mono_set Ioc_subset_Ioi_self)
  have hconcat_eq : concatFun cstar cplus t = cstar := by
    ext s; rcases le_or_gt s t with hst | hts
    · exact concatFun_of_le cstar cplus hst
    · rw [concatFun_of_gt cstar cplus hts]; simp [cplus, sub_add_cancel]
  have hae_fin_ioc : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) t), ⊥ < u (cstar s) ∧ u (cstar s) < ⊤ :=
    ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hae_fin
  have hsplit_cstar : discountedUtility ρ u cstar =
      ((∫ s in (0 : ℝ)..t, Real.exp (-ρ * s) * (u (cstar s)).toReal : ℝ) : EReal) +
        ((Real.exp (-ρ * t) : ℝ) : EReal) * (w_plus : EReal) := by
    have h0 := concat_discountedUtility_eq hopt.isAdmissible.integralDefined.measurable
      hplus_adm.integralDefined.measurable ht_pos hae_fin_ioc hc_int_t hfin_plus
    rwa [hconcat_eq, hplus_val_eq] at h0
  have hplus_opt : IsOptimalSolution ρ u f (kstar t) kplus cplus := by
    rw [isOptimalSolution_iff]
    refine ⟨hplus_adm, ⟨w_plus, hplus_val_eq⟩, fun k₂ c₂ hadm₂ ↦ ?_⟩
    by_contra hnot_le; push Not at hnot_le
    rw [hplus_val_eq] at hnot_le
    have hnot_top₂ : discountedUtility ρ u c₂ < ⊤ := by
      by_contra htop₂; rw [not_lt, top_le_iff] at htop₂
      have hpos₂ : posDiscountedIntegral ρ u c₂ = ⊤ := by
        rw [discountedUtility_def] at htop₂
        by_contra hp₂
        rw [← ne_eq, ← lt_top_iff_ne_top] at hp₂
        by_cases hn₂ : negDiscountedIntegral ρ u c₂ = ⊤
        · rw [hn₂, ← EReal.coe_ennreal_toReal hp₂.ne] at htop₂; simp at htop₂
        · rw [← EReal.coe_ennreal_toReal hp₂.ne, ← EReal.coe_ennreal_toReal hn₂,
            ← EReal.coe_sub] at htop₂
          exact EReal.coe_ne_top _ htop₂
      have hn₂_lt : negDiscountedIntegral ρ u c₂ < ⊤ := by
        rcases hadm₂.integralDefined.pos_or_neg_lt_top with hp | hn
        · exact absurd hpos₂ hp.ne
        · exact hn
      have hm_cat := measurable_u_concatFun
        hopt.isAdmissible.integralDefined.measurable hadm₂.integralDefined.measurable t
      obtain ⟨hp_sp, hn_sp⟩ := integral_discounted_concat_split
        hopt.isAdmissible.integralDefined.measurable hadm₂.integralDefined.measurable ht_pos.le
      have hn_cat_lt : negDiscountedIntegral ρ u (concatFun cstar c₂ t) < ⊤ := by
        rw [hn_sp]
        exact ENNReal.add_lt_top.mpr
          ⟨(lintegral_mono_set Ioc_subset_Ioi_self).trans_lt hfin₀.2,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn₂_lt⟩
      have hp_cat_top : posDiscountedIntegral ρ u (concatFun cstar c₂ t) = ⊤ := by
        rw [hp_sp, hpos₂, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hexp_pos).ne', add_top]
      have hadm_cat := isAdmissible_concat_of_integralDefined hF hopt.isAdmissible ht_pos hadm₂
        (integralDefined_iff.mpr ⟨hm_cat, Or.inr hn_cat_lt⟩)
      have hle_cat := hopt.le hadm_cat
      rw [hv₀, discountedUtility_def, hp_cat_top, ← EReal.coe_ennreal_toReal hn_cat_lt.ne]
        at hle_cat
      simp at hle_cat
    have hfin₂ := finite_parts_of_bounds hadm₂.integralDefined
      ((EReal.bot_lt_coe _).trans hnot_le) hnot_top₂
    have hle_opt := hopt.le (hopt.isAdmissible.concat hF ht_pos hadm₂ hfin₂)
    rw [concat_discountedUtility_eq hopt.isAdmissible.integralDefined.measurable
      hadm₂.integralDefined.measurable ht_pos hae_fin_ioc hc_int_t hfin₂, hsplit_cstar] at hle_opt
    set w₂ : ℝ := (posDiscountedIntegral ρ u c₂).toReal - (negDiscountedIntegral ρ u c₂).toReal
    have h2_eq : discountedUtility ρ u c₂ = (w₂ : EReal) := by
      rw [discountedUtility_def, ← EReal.coe_ennreal_toReal hfin₂.1.ne,
        ← EReal.coe_ennreal_toReal hfin₂.2.ne]; rfl
    rw [h2_eq] at hnot_le hle_opt; norm_cast at hnot_le hle_opt; nlinarith
  refine ⟨hplus_opt, hc_int_t, ?_⟩
  rw [valueFunctionReal_def, hopt.valueFunction_eq.1, hsplit_cstar,
    valueFunctionReal_def, hplus_opt.valueFunction_eq.1, hplus_val_eq]
  norm_cast

end ConcatAndBellman

section ValueConcavity

private lemma continuous_max_zero_comp {k : ℝ → ℝ}
    (hk_c : ∀ T > 0, ContinuousOn k (Icc 0 T)) :
    Continuous (fun t : ℝ ↦ k (max 0 t)) := by
  rw [continuous_iff_continuousAt]; intro t
  let T : ℝ := max 0 t + 1
  have hT_pos : 0 < T := by dsimp [T]; linarith [le_max_left (0 : ℝ) t]
  have htT : t < T := by dsimp [T]; linarith [le_max_right (0 : ℝ) t]
  exact ((hk_c T hT_pos).comp (continuous_const.max continuous_id).continuousOn
    fun s hs ↦ ⟨le_max_left 0 s, max_le hT_pos.le (mem_Iio.mp hs).le⟩).continuousAt
      (Iio_mem_nhds htT)

/-- **Concavity of the value function (Appendix Subsection B.2).**
Under Assumptions U and F, whenever `valueFunction` is finite on `(0, ∞)`, `valueFunctionReal` is
concave on `(0, ∞)`. -/
theorem valueFunctionReal_concaveOn {ρ : ℝ} {u : ℝ → EReal} {f : ℝ → ℝ}
    (hU : AssumptionU u) (hF : AssumptionF f)
    (hfin : ∀ x > 0, ∃ v : ℝ, valueFunction ρ u f x = (v : EReal)) :
    ConcaveOn ℝ (Ioi 0) (valueFunctionReal ρ u f) := by
  refine ⟨convex_Ioi 0, fun k₀ hk₀ k₁ hk₁ a b ha hb hab ↦ ?_⟩
  have hk₀_pos : 0 < k₀ := mem_Ioi.mp hk₀
  have hk₁_pos : 0 < k₁ := mem_Ioi.mp hk₁
  have hks_pos : 0 < a * k₀ + b * k₁ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hk₁_pos
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hk₀_pos) (mul_nonneg hb hk₁_pos.le)
  obtain ⟨v₀, hv₀⟩ := hfin k₀ hk₀_pos
  obtain ⟨v₁, hv₁⟩ := hfin k₁ hk₁_pos
  obtain ⟨vs, hvs⟩ := hfin (a * k₀ + b * k₁) hks_pos
  simp only [smul_eq_mul, valueFunctionReal_def, hv₀, hv₁, hvs, EReal.toReal_coe]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k_0, c_0, hadm₀, hgt₀⟩ := exists_isAdmissible_gt_of_lt_valueFunction
    (a := ((v₀ - ε / 2 : ℝ) : EReal)) (by rw [hv₀, EReal.coe_lt_coe_iff]; linarith)
  obtain ⟨k_1, c_1, hadm₁, hgt₁⟩ := exists_isAdmissible_gt_of_lt_valueFunction
    (a := ((v₁ - ε / 2 : ℝ) : EReal)) (by rw [hv₁, EReal.coe_lt_coe_iff]; linarith)
  have hle₀ : discountedUtility ρ u c_0 ≤ (v₀ : EReal) :=
    hv₀ ▸ le_valueFunction_of_isAdmissible hadm₀
  have hle₁ : discountedUtility ρ u c_1 ≤ (v₁ : EReal) :=
    hv₁ ▸ le_valueFunction_of_isAdmissible hadm₁
  obtain ⟨hp₀, hn₀⟩ := finite_parts_of_bounds hadm₀.integralDefined
    ((EReal.bot_lt_coe _).trans hgt₀) (hle₀.trans_lt (EReal.coe_lt_top v₀))
  obtain ⟨hp₁, hn₁⟩ := finite_parts_of_bounds hadm₁.integralDefined
    ((EReal.bot_lt_coe _).trans hgt₁) (hle₁.trans_lt (EReal.coe_lt_top v₁))
  -- Replace `c_0, c_1` on `[0, ∞)` by Borel-measurable nonnegative versions a.e. equal on `[0, ∞)`.
  obtain ⟨c₀_m, hc₀_meas, hc₀_nn_all, hc₀_ae⟩ :=
    hadm₀.c_locallyIntegrableOn.aestronglyMeasurable.aemeasurable.exists_measurable_nonneg
      ((ae_restrict_iff' measurableSet_Ici).mpr
        (Eventually.of_forall fun t ht ↦ hadm₀.c_nonneg (mem_Ici.mp ht)))
  obtain ⟨c₁_m, hc₁_meas, hc₁_nn_all, hc₁_ae⟩ :=
    hadm₁.c_locallyIntegrableOn.aestronglyMeasurable.aemeasurable.exists_measurable_nonneg
      ((ae_restrict_iff' measurableSet_Ici).mpr
        (Eventually.of_forall fun t ht ↦ hadm₁.c_nonneg (mem_Ici.mp ht)))
  let ks (t : ℝ) : ℝ := a * k_0 t + b * k_1 t
  let cs (t : ℝ) : ℝ :=
    max 0 (a * c₀_m t + b * c₁_m t +
      (f (ks (max 0 t)) - (a * f (k_0 (max 0 t)) + b * f (k_1 (max 0 t)))))
  have hks_nn : ∀ t ≥ 0, 0 ≤ ks t := fun t ht ↦
    add_nonneg (mul_nonneg ha (hadm₀.k_nonneg ht)) (mul_nonneg hb (hadm₁.k_nonneg ht))
  have hcs_nn : ∀ t ≥ 0, 0 ≤ cs t := fun _ _ ↦ le_max_left 0 _
  have hcs_ge_m : ∀ t ≥ 0, a * c₀_m t + b * c₁_m t ≤ cs t := fun t ht ↦ by
    have hf_conc := hF.concaveOn.2 (hadm₀.k_nonneg ht) (hadm₁.k_nonneg ht) ha hb hab
    simp only [smul_eq_mul] at hf_conc
    refine le_trans ?_ (le_max_right 0 _)
    simp only [max_eq_right ht, ks]; linarith
  have hk0_cont : ∀ T > 0, ContinuousOn k_0 (Icc 0 T) := fun T hT ↦ by
    simpa only [uIcc_of_le hT.le] using (hadm₀.k_ac hT).continuousOn
  have hk1_cont : ∀ T > 0, ContinuousOn k_1 (Icc 0 T) := fun T hT ↦ by
    simpa only [uIcc_of_le hT.le] using (hadm₁.k_ac hT).continuousOn
  have hks_cont : ∀ T > 0, ContinuousOn ks (Icc 0 T) := fun T hT ↦
    (continuousOn_const.mul (hk0_cont T hT)).add (continuousOn_const.mul (hk1_cont T hT))
  have hdelta_cont : Continuous (fun t : ℝ ↦
      f (ks (max 0 t)) - (a * f (k_0 (max 0 t)) + b * f (k_1 (max 0 t)))) :=
    (hF.continuousOn.comp_continuous (continuous_max_zero_comp hks_cont)
      fun t ↦ hks_nn _ (le_max_left 0 t)).sub
      ((continuous_const.mul (hF.continuousOn.comp_continuous (continuous_max_zero_comp hk0_cont)
        fun t ↦ hadm₀.k_nonneg (le_max_left 0 t))).add
        (continuous_const.mul (hF.continuousOn.comp_continuous (continuous_max_zero_comp hk1_cont)
          fun t ↦ hadm₁.k_nonneg (le_max_left 0 t))))
  have hcs_ae_eq : cs =ᵐ[volume.restrict (Ici 0)]
      ((a • c_0 + b • c_1) + fun t ↦
        f (ks (max 0 t)) - (a * f (k_0 (max 0 t)) + b * f (k_1 (max 0 t)))) := by
    filter_upwards [hc₀_ae, hc₁_ae, ae_restrict_mem measurableSet_Ici] with t ht0 ht1 ht
    have ht_nn : 0 ≤ t := mem_Ici.mp ht
    have hf_conc := hF.concaveOn.2 (hadm₀.k_nonneg ht_nn) (hadm₁.k_nonneg ht_nn) ha hb hab
    simp only [smul_eq_mul] at hf_conc
    have hraw_nn : 0 ≤ a * c₀_m t + b * c₁_m t +
        (f (ks (max 0 t)) - (a * f (k_0 (max 0 t)) + b * f (k_1 (max 0 t)))) := by
      have h0 : 0 ≤ c₀_m t := hc₀_nn_all t
      have h1 : 0 ≤ c₁_m t := hc₁_nn_all t
      simp only [max_eq_right ht_nn, ks]
      nlinarith
    dsimp [cs]
    rw [max_eq_right hraw_nn, ← ht0, ← ht1]
  have hcs_loc : LocallyIntegrableOn cs (Ici 0) :=
    (((hadm₀.c_locallyIntegrableOn.smul a).add (hadm₁.c_locallyIntegrableOn.smul b)).add
      (hdelta_cont.continuousOn.locallyIntegrableOn measurableSet_Ici)).congr hcs_ae_eq.symm
  have hks_ac_deriv : ∀ T > 0,
      AbsolutelyContinuousOnInterval ks 0 T ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt ks (f (ks t) - cs t) t := fun T hT ↦ by
    have hdiff_int : IntegrableOn (fun t ↦ f (ks t) - cs t) (Icc 0 T) :=
      ((hF.continuousOn.comp (hks_cont T hT) fun t ht ↦ hks_nn t ht.1).integrableOn_Icc).sub
        (hcs_loc.integrableOn_compact_subset Icc_subset_Ici_self isCompact_Icc)
    refine (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT.le hdiff_int).mpr fun t ht ↦ ?_
    have hi0 : IntervalIntegrable (fun r ↦ f (k_0 r) - c_0 r) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((((hF.continuousOn.comp (hk0_cont T hT) fun r hr ↦
          hadm₀.k_nonneg hr.1).integrableOn_Icc).sub
          (hadm₀.c_locallyIntegrableOn.integrableOn_compact_subset
            Icc_subset_Ici_self isCompact_Icc)).mono_set (Icc_subset_Icc_right ht.2))
    have hi1 : IntervalIntegrable (fun r ↦ f (k_1 r) - c_1 r) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((((hF.continuousOn.comp (hk1_cont T hT) fun r hr ↦
          hadm₁.k_nonneg hr.1).integrableOn_Icc).sub
          (hadm₁.c_locallyIntegrableOn.integrableOn_compact_subset
            Icc_subset_Ici_self isCompact_Icc)).mono_set (Icc_subset_Icc_right ht.2))
    have hcongr : (∫ r in (0 : ℝ)..t, (f (ks r) - cs r)) =
        a * (∫ r in (0 : ℝ)..t, (f (k_0 r) - c_0 r)) +
          b * (∫ r in (0 : ℝ)..t, (f (k_1 r) - c_1 r)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi0.const_mul a) (hi1.const_mul b)]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_icc : cs =ᵐ[volume.restrict (Ioc 0 t)]
          ((a • c_0 + b • c_1) + fun r ↦
            f (ks (max 0 r)) - (a * f (k_0 (max 0 r)) + b * f (k_1 (max 0 r)))) :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self) le_rfl)
          hcs_ae_eq
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_icc
      filter_upwards [hae_icc] with r hr_eq hr
      rw [uIoc_of_le ht.1] at hr
      rw [hr_eq hr]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, max_eq_right hr.1.le, ks]
      ring
    dsimp [ks]
    rw [hadm₀.apply_zero, hadm₁.apply_zero, hadm₀.eq_add_intervalIntegral hF ht.1,
      hadm₁.eq_add_intervalIntegral hF ht.1, hcongr]; ring
  have hcs_meas : Measurable cs :=
    measurable_const.max (((measurable_const.mul hc₀_meas).add (measurable_const.mul hc₁_meas)).add
      hdelta_cont.measurable)
  have hmeas_cs : Measurable (fun t ↦ u (cs t)) := by
    have hu_cont_cl : Continuous (fun x : ℝ ↦ u (max 0 x)) :=
      hU.continuousOn.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
    have heq_cl : (fun t ↦ u (cs t)) = fun t ↦ u (max 0 (cs t)) := by
      ext t; rw [max_eq_right (le_max_left 0 _)]
    rw [heq_cl]; exact hu_cont_cl.measurable.comp hcs_meas
  have hu_cs_ge : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      (a : EReal) * u (c_0 t) + (b : EReal) * u (c_1 t) ≤ u (cs t) := by
    have hae0_eq : c_0 =ᵐ[volume.restrict (Ioi (0 : ℝ))] c₀_m :=
      ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hc₀_ae
    have hae1_eq : c_1 =ᵐ[volume.restrict (Ioi (0 : ℝ))] c₁_m :=
      ae_mono (Measure.restrict_mono Ioi_subset_Ici_self le_rfl) hc₁_ae
    filter_upwards [hae0_eq, hae1_eq, ae_restrict_mem measurableSet_Ioi] with t ht0 ht1 ht_pos
    rw [ht0, ht1]
    exact (hU.ereal_concave (hc₀_nn_all t) (hc₁_nn_all t) ha hb hab).trans
      (hU.monotoneOn (add_nonneg (mul_nonneg ha (hc₀_nn_all t)) (mul_nonneg hb (hc₁_nn_all t)))
        (hcs_nn t ht_pos.le) (hcs_ge_m t ht_pos.le))
  obtain ⟨hint0, hae0⟩ := integrableOn_discounted_toReal_of_finite_parts
    hadm₀.integralDefined.measurable hp₀ hn₀
  obtain ⟨hint1, hae1⟩ := integrableOn_discounted_toReal_of_finite_parts
    hadm₁.integralDefined.measurable hp₁ hn₁
  have hneg_cs_lt : negDiscountedIntegral ρ u cs < ⊤ := by
    have hm_exp : Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-ρ * t))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (measurable_const.mul measurable_id))
    have hm0 : Measurable (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c_0 t)).toENNReal) :=
      hm_exp.mul (measurable_ereal_neg_toENNReal.comp hadm₀.integralDefined.measurable)
    have hm1 : Measurable (fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c_1 t)).toENNReal) :=
      hm_exp.mul (measurable_ereal_neg_toENNReal.comp hadm₁.integralDefined.measurable)
    calc negDiscountedIntegral ρ u cs
        ≤ ∫⁻ t in Ioi (0 : ℝ),
            (ENNReal.ofReal a *
              (ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c_0 t)).toENNReal) +
              ENNReal.ofReal b *
                (ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c_1 t)).toENNReal)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae0, hae1, hu_cs_ge, ae_restrict_mem measurableSet_Ioi] with t
            ⟨hb0, ht0⟩ ⟨hb1, ht1⟩ hug ht_pos
          have ht_cs := hU.lt_top (hcs_nn t ht_pos.le)
          cases huc0 : u (c_0 t) with
          | bot => rw [huc0] at hb0; simp at hb0
          | top => rw [huc0] at ht0; simp at ht0
          | coe r0 =>
            cases huc1 : u (c_1 t) with
            | bot => rw [huc1] at hb1; simp at hb1
            | top => rw [huc1] at ht1; simp at ht1
            | coe r1 =>
              rw [huc0, huc1, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hug
              cases hucs : u (cs t) with
              | top => rw [hucs] at ht_cs; simp at ht_cs
              | bot =>
                rw [hucs] at hug
                exact absurd hug (not_le_of_gt (EReal.bot_lt_coe _))
              | coe rs =>
                rw [hucs, EReal.coe_le_coe_iff] at hug
                rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_neg,
                  EReal.real_coe_toENNReal, EReal.real_coe_toENNReal, EReal.real_coe_toENNReal]
                have hle_neg : -rs ≤ a * max (-r0) 0 + b * max (-r1) 0 := by
                  nlinarith [le_max_left (-r0) 0, le_max_left (-r1) 0]
                have hof : ENNReal.ofReal (-rs) ≤
                    ENNReal.ofReal a * ENNReal.ofReal (-r0) +
                      ENNReal.ofReal b * ENNReal.ofReal (-r1) := by
                  calc ENNReal.ofReal (-rs)
                      ≤ ENNReal.ofReal (a * max (-r0) 0 + b * max (-r1) 0) :=
                        ENNReal.ofReal_le_ofReal hle_neg
                    _ = ENNReal.ofReal a * ENNReal.ofReal (-r0) +
                          ENNReal.ofReal b * ENNReal.ofReal (-r1) := by
                        rw [ENNReal.ofReal_add (mul_nonneg ha (le_max_right _ _))
                          (mul_nonneg hb (le_max_right _ _)),
                          ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]; simp [ENNReal.ofReal_max]
                calc ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (-rs)
                    ≤ ENNReal.ofReal (Real.exp (-ρ * t)) *
                        (ENNReal.ofReal a * ENNReal.ofReal (-r0) +
                          ENNReal.ofReal b * ENNReal.ofReal (-r1)) :=
                      mul_le_mul_right hof _
                  _ = ENNReal.ofReal a *
                        (ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (-r0)) +
                      ENNReal.ofReal b *
                        (ENNReal.ofReal (Real.exp (-ρ * t)) * ENNReal.ofReal (-r1)) := by ring
      _ = ENNReal.ofReal a * negDiscountedIntegral ρ u c_0 +
            ENNReal.ofReal b * negDiscountedIntegral ρ u c_1 := by
          rw [lintegral_add_left
            (f := fun t ↦ ENNReal.ofReal a *
              (ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c_0 t)).toENNReal))
            (measurable_const.mul hm0),
            lintegral_const_mul (ENNReal.ofReal a)
              (f := fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c_0 t)).toENNReal) hm0,
            lintegral_const_mul (ENNReal.ofReal b)
              (f := fun t ↦ ENNReal.ofReal (Real.exp (-ρ * t)) * (-u (c_1 t)).toENNReal) hm1]
          rfl
      _ < ⊤ := ENNReal.add_lt_top.mpr
          ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn₀,
            ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn₁⟩
  have hae_ioi : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt ks (f (ks t) - cs t) t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_all_iff.mpr fun n : ℕ ↦ (ae_restrict_iff' measurableSet_Icc).mp
      (hks_ac_deriv ((n + 1 : ℕ) : ℝ) (by positivity)).2] with t hall ht
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact hall n ⟨ht.le, by push_cast; linarith⟩
  have hadm_s : IsAdmissible ρ u f (a * k₀ + b * k₁) ks cs :=
    isAdmissible_iff.mpr ⟨hks_nn, hcs_nn, fun T hT ↦ (hks_ac_deriv T hT).1, hcs_loc,
      integralDefined_iff.mpr ⟨hmeas_cs, Or.inr hneg_cs_lt⟩, hae_ioi,
      by dsimp [ks]; rw [hadm₀.apply_zero, hadm₁.apply_zero]⟩
  have hle_s : discountedUtility ρ u cs ≤ (vs : EReal) :=
    hvs ▸ le_valueFunction_of_isAdmissible hadm_s
  have hp_cs_lt : posDiscountedIntegral ρ u cs < ⊤ := by
    rw [discountedUtility_def] at hle_s; by_contra hpt; rw [not_lt, top_le_iff] at hpt
    rw [hpt, ← EReal.coe_ennreal_toReal hneg_cs_lt.ne] at hle_s; simp at hle_s
  obtain ⟨hints, haes⟩ :=
    integrableOn_discounted_toReal_of_finite_parts hmeas_cs hp_cs_lt hneg_cs_lt
  rw [discountedUtility_eq_integral_of_integrableOn hadm₀.integralDefined.measurable hp₀ hn₀]
    at hgt₀
  rw [discountedUtility_eq_integral_of_integrableOn hadm₁.integralDefined.measurable hp₁ hn₁]
    at hgt₁
  rw [discountedUtility_eq_integral_of_integrableOn hmeas_cs hp_cs_lt hneg_cs_lt] at hle_s
  norm_cast at hgt₀ hgt₁ hle_s
  have hint_ge : a * (∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (u (c_0 t)).toReal) +
      b * (∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (u (c_1 t)).toReal) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * (u (cs t)).toReal := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint0.const_mul a) (hint1.const_mul b)]
    refine integral_mono_ae ((hint0.const_mul a).add (hint1.const_mul b)) hints ?_
    filter_upwards [hae0, hae1, haes, hu_cs_ge] with t ⟨hb0, ht0⟩ ⟨hb1, ht1⟩ ⟨hbs, hts⟩ hug
    cases huc0 : u (c_0 t) with
    | bot => rw [huc0] at hb0; simp at hb0
    | top => rw [huc0] at ht0; simp at ht0
    | coe r0 =>
      cases huc1 : u (c_1 t) with
      | bot => rw [huc1] at hb1; simp at hb1
      | top => rw [huc1] at ht1; simp at ht1
      | coe r1 =>
        cases hucs : u (cs t) with
        | bot => rw [hucs] at hbs; simp at hbs
        | top => rw [hucs] at hts; simp at hts
        | coe rs =>
          rw [huc0, huc1, hucs, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
            EReal.coe_le_coe_iff] at hug
          simp only [EReal.toReal_coe]
          nlinarith [Real.exp_nonneg (-ρ * t)]
  nlinarith

end ValueConcavity


end Papers.arxiv_2203_10595
