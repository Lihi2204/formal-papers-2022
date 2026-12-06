module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ruzhansky, Anjali Shriwastawa,
   Bankteshwar Tiwari, "Hardy inequalities on metric measure spaces, IV: The case $p=1$",
   arXiv:2212.07236 (v1), https://arxiv.org/abs/2212.07236, DOI:
   https://doi.org/10.1515/forum-2023-0319. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Integral.PolarHardy.Basic
public import PaperLib.MeasureTheory.Integral.PolarHardy.Bradley
public import PaperLib.MeasureTheory.Integral.PolarHardy.CartanHadamard
public import PaperLib.MeasureTheory.Integral.PolarHardy.Endpoint
public import PaperLib.MeasureTheory.Integral.PolarHardy.HomogeneousGroup
public import PaperLib.MeasureTheory.Integral.PolarHardy.Witnesses
public import PaperLib.MeasureTheory.Integral.TwoWeightHardy.Bradley

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Hardy Inequalities on Metric Measure Spaces for $p = 1$ (Sections 1, 2, and 3.1)

Formalizes Sections 1, 2, and 3.1 of Ruzhansky, Shriwastawa, and Tiwari (`arXiv:2212.07236v1`,
compiled lines 1–346): classical $L^p$ Hardy inequality on $(b, \infty)$ (`classical_hardy_*`),
polar decomposition formula (`polar_lintegral_formula`), $1 < p \le q$ characterization
(`theorem1_1_*`), $p = 1$ announcement (`theorem1_2_announcement`), polar decomposition examples
on $\mathbb{R}^n$, homogeneous Lie groups $\mathbb{G}$, hyperbolic space $\mathbb{H}^n$, and
Cartan–Hadamard manifolds, plus Theorems 3.1 and 3.2 (`theorem3_1_*`, `theorem3_2_*`) and a
unit-constant Euclidean witness (`euclidean_endpoint_witness_unit_const`).
-/
public section
namespace Papers.arxiv_2212_07236

open Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module Set
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Real Topology

/-! ### Section 1: Classical Hardy Inequality, Polar Formula, and Overview -/

section ClassicalHardy

private lemma lintegral_Ioi_rpow_neg_eq {p t : ℝ} (hp : 1 < p) (ht : 0 < t) :
    ∫⁻ s in Ioi t, ENNReal.ofReal (s ^ (-p)) =
      ENNReal.ofReal (t ^ (1 - p) / (p - 1)) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-p)) (Ioi t) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ht
  have hnn : ∀ᵐ s ∂volume.restrict (Ioi t), 0 ≤ s ^ (-p) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ Real.rpow_nonneg (ht.trans hs).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt (by linarith) ht]
  congr 1
  have hneg : -p + 1 = -(p - 1) := by ring
  rw [hneg, div_neg, neg_div, neg_neg, show -(p - 1) = 1 - p by ring]

private lemma classical_hardy_bradleyConst_le {p b : ℝ} (hp : 1 < p) :
    hardyBradleyConst p p ((Ioi b).indicator fun t ↦ ENNReal.ofReal (t ^ (-p)))
        (fun _ ↦ 1) ≤ ENNReal.ofReal ((p - 1) ^ (-(1 / p))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1p_eq : 1 - 1 / p = (p - 1) / p := by field_simp [hp0.ne']
  rw [hardyBradleyConst_le_iff]
  intro t ht
  have hIoo : (∫⁻ _ in Ioo 0 t, (1 : ℝ≥0∞)) ^ (1 - 1 / p) =
      ENNReal.ofReal (t ^ ((p - 1) / p)) := by
    rw [setLIntegral_one, Real.volume_Ioo, sub_zero, h1p_eq, ENNReal.ofReal_rpow_of_pos ht]
  have hIoi : (∫⁻ s in Ioi t, (Ioi b).indicator (fun r ↦ ENNReal.ofReal (r ^ (-p))) s) ^ (1 / p) ≤
      ENNReal.ofReal ((max t b) ^ ((1 - p) / p) * (p - 1) ^ (-(1 / p))) := by
    have hmax_pos : 0 < max t b := lt_of_lt_of_le ht (le_max_left t b)
    have hset : Ioi b ∩ Ioi t = Ioi (max t b) := by
      ext s; simp [max_lt_iff, and_comm]
    rw [setLIntegral_indicator measurableSet_Ioi, hset, lintegral_Ioi_rpow_neg_eq hp hmax_pos,
      ENNReal.ofReal_rpow_of_pos (div_pos (Real.rpow_pos_of_pos hmax_pos _) hp1)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [Real.div_rpow (Real.rpow_nonneg hmax_pos.le _) hp1.le, ← Real.rpow_mul hmax_pos.le,
      div_eq_mul_inv, ← Real.rpow_neg hp1.le]
    congr 2; ring
  simp only [dualPowerWeightENNReal_def, ENNReal.one_rpow]
  rw [hIoo]
  refine (mul_le_mul_left hIoi _).trans ?_
  have hmax_pos : 0 < max t b := lt_of_lt_of_le ht (le_max_left t b)
  rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hmax_pos.le _)
    (Real.rpow_nonneg hp1.le _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpow_le : (max t b) ^ ((1 - p) / p) ≤ t ^ ((1 - p) / p) := by
    rw [show (1 - p) / p = -((p - 1) / p) by ring, Real.rpow_neg hmax_pos.le,
      Real.rpow_neg ht.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos ht _)
      (Real.rpow_le_rpow ht.le (le_max_left t b) ((div_pos hp1 hp0).le))
  calc (max t b) ^ ((1 - p) / p) * (p - 1) ^ (-(1 / p)) * t ^ ((p - 1) / p)
      ≤ t ^ ((1 - p) / p) * (p - 1) ^ (-(1 / p)) * t ^ ((p - 1) / p) := by gcongr
    _ = (t ^ ((1 - p) / p) * t ^ ((p - 1) / p)) * (p - 1) ^ (-(1 / p)) := by ring
    _ = (p - 1) ^ (-(1 / p)) := by
        rw [← Real.rpow_add ht, show (1 - p) / p + (p - 1) / p = 0 by ring, Real.rpow_zero,
          one_mul]

/-- **Classical $L^p$ Hardy inequality on $(b, \infty)$** (Eq. (1.1), `main.tex:111-114`, `ℝ≥0∞`
form): for $p > 1$, $b > 0$, and measurable $f : \mathbb{R} \to [0, \infty]$,
$$\int_b^\infty \left(\frac{\int_b^x f(t)\,dt}{x}\right)^p dx \le
  \left(\frac{p}{p-1}\right)^p \int_b^\infty f(x)^p\,dx.$$ -/
theorem classical_hardy_lintegral {p b : ℝ} (hp : 1 < p) (hb : 0 < b)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (Ioi b))) :
    ∫⁻ x in Ioi b, ((∫⁻ t in Ioo b x, f t) / ENNReal.ofReal x) ^ p ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p) * ∫⁻ x in Ioi b, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let g : ℝ → ℝ≥0∞ := (Ioi b).indicator (hf.mk f)
  let h : ℝ → ℝ≥0∞ := (Ioi b).indicator fun t ↦ ENNReal.ofReal (t ^ (-p))
  have hg_m : Measurable g := hf.measurable_mk.indicator measurableSet_Ioi
  have hh_m : Measurable h :=
    (ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)).indicator measurableSet_Ioi
  have hB : hardyBradleyConst p p h (fun _ ↦ 1) < ⊤ :=
    (classical_hardy_bradleyConst_le hp).trans_lt ENNReal.ofReal_lt_top
  have hfg_rpow : ∫⁻ s in Ioi (0 : ℝ), g s ^ p * (1 : ℝ≥0∞) = ∫⁻ x in Ioi b, f x ^ p := by
    have h1 : ∀ s : ℝ, g s ^ p * (1 : ℝ≥0∞) =
        (Ioi b).indicator (fun r ↦ hf.mk f r ^ p) s := by
      intro s
      by_cases hs : s ∈ Ioi b
      · simp [g, hs]
      · simp [g, hs, ENNReal.zero_rpow_of_pos hp0]
    simp_rw [h1]
    rw [setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hb.le]
    exact lintegral_congr_ae (hf.ae_eq_mk.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
  have hLHS_eq : ∫⁻ x in Ioi b, ((∫⁻ t in Ioo b x, f t) / ENNReal.ofReal x) ^ p =
      ∫⁻ t in Ioi (0 : ℝ), eHardyOp g t ^ p * h t := by
    have h2 : ∀ t : ℝ, eHardyOp g t ^ p * h t =
        (Ioi b).indicator (fun x ↦ ((∫⁻ s in Ioo b x, f s) / ENNReal.ofReal x) ^ p) t := by
      intro t
      by_cases ht : t ∈ Ioi b
      · have hbt : 0 < t := hb.trans ht
        have heq_in : eHardyOp g t = ∫⁻ s in Ioo b t, f s := by
          rw [eHardyOp_def]
          have hsub : ∫⁻ s in Ioo 0 t, g s = ∫⁻ s in Ioo b t, f s := by
            dsimp only [g]
            rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
            have hinter : Ioi b ∩ Ioo 0 t = Ioo b t := by
              ext s; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; constructor
              · rintro ⟨hbs, _, hst⟩; exact ⟨hbs, hst⟩
              · rintro ⟨hbs, hst⟩; exact ⟨hbs, hb.trans hbs, hst⟩
            rw [hinter]
            exact lintegral_congr_ae (Filter.EventuallyEq.symm
              (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf.ae_eq_mk))
          exact hsub
        rw [Set.indicator_of_mem ht, heq_in]
        simp only [h, Set.indicator_of_mem ht, div_eq_mul_inv,
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
        congr 1
        rw [← ENNReal.ofReal_inv_of_pos hbt, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hbt),
          Real.inv_rpow hbt.le, Real.rpow_neg hbt.le]
      · simp [h, ht]
    simp_rw [h2]
    rw [setLIntegral_indicator measurableSet_Ioi, Ioi_inter_Ioi, max_eq_left hb.le]
  rcases eq_or_ne (∫⁻ x in Ioi b, f x ^ p) ⊤ with htop | hfin
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (div_pos hp0 hp1) _)).ne']
    exact le_top
  · have hmain := lintegral_eHardyOp_rpow_mul_le hp le_rfl hh_m.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞))) hg_m.aemeasurable hB
      (by rw [hfg_rpow]; exact lt_top_iff_ne_top.mpr hfin)
    rw [← hLHS_eq, hfg_rpow, one_div, ENNReal.rpow_inv_le_iff hp0] at hmain
    refine hmain.trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
    refine mul_le_mul_left ?_ _
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow (classical_hardy_bradleyConst_le hp) hp0.le)
      _).trans ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos (by positivity)]
    refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) hp0.le
    have h1p_eq : 1 - p⁻¹ = (p - 1) / p := by field_simp [hp0.ne']
    rw [h1p_eq, Real.div_rpow hp0.le hp1.le, div_eq_mul_inv, ← Real.rpow_neg hp1.le]
    calc p ^ p⁻¹ * (p ^ ((p - 1) / p) * (p - 1) ^ (-((p - 1) / p))) * (p - 1) ^ (-(1 / p))
        = (p ^ p⁻¹ * p ^ ((p - 1) / p)) *
            ((p - 1) ^ (-((p - 1) / p)) * (p - 1) ^ (-(1 / p))) := by ring
      _ = p ^ (p⁻¹ + (p - 1) / p) * (p - 1) ^ (-((p - 1) / p) + -(1 / p)) := by
            rw [← Real.rpow_add hp0, ← Real.rpow_add hp1]
      _ = p * (p - 1)⁻¹ := by
            rw [show p⁻¹ + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
              show -((p - 1) / p) + -(1 / p) = -1 by field_simp [hp0.ne']; ring,
              Real.rpow_one, Real.rpow_neg_one]

private lemma integrableOn_Ioo_of_integrableOn_Ioi_rpow {p b x : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hf : AEMeasurable f (volume.restrict (Ioi b)))
    (hf0 : ∀ᵐ t ∂volume.restrict (Ioi b), 0 ≤ f t)
    (hfp : IntegrableOn (fun t ↦ f t ^ p) (Ioi b)) :
    IntegrableOn f (Ioo b x) := by
  have hf_sub : ∀ᵐ t ∂volume.restrict (Ioo b x), 0 ≤ f t :=
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf0
  have h1 : IntegrableOn (fun t ↦ f t ^ p) (Ioo b x) := hfp.mono_set Ioo_subset_Ioi_self
  have hdom : IntegrableOn (fun t ↦ 1 + f t ^ p) (Ioo b x) :=
    (integrableOn_const (by simp)).add h1
  refine hdom.mono'
    (hf.mono_measure (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl)).aestronglyMeasurable ?_
  filter_upwards [hf_sub] with t ht
  rw [Real.norm_of_nonneg ht]
  rcases le_total (f t) 1 with hle1 | hgt1
  · linarith [Real.rpow_nonneg ht p]
  · have hle_p : f t ≤ f t ^ p := by
      calc f t = f t ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ f t ^ p := Real.rpow_le_rpow_of_exponent_le hgt1 hp.le
    linarith

/-- **Classical $L^p$ Hardy inequality on $(b, \infty)$** (Eq. (1.1), `main.tex:111-114`, real
Bochner form): for $p > 1$, $b > 0$, and measurable $f : \mathbb{R} \to \mathbb{R}$ with $f \ge 0$
a.e. on $(b, \infty)$ and $f^p \in L^1(b, \infty)$,
$$\int_b^\infty \left(\frac{\int_b^x f(t)\,dt}{x}\right)^p dx \le
  \left(\frac{p}{p-1}\right)^p \int_b^\infty f(x)^p\,dx.$$ -/
theorem classical_hardy_integral {p b : ℝ} (hp : 1 < p) (hb : 0 < b)
    {f : ℝ → ℝ} (hf : AEMeasurable f (volume.restrict (Ioi b)))
    (hf0 : ∀ᵐ x ∂volume.restrict (Ioi b), 0 ≤ f x)
    (hfp : IntegrableOn (fun x ↦ f x ^ p) (Ioi b)) :
    IntegrableOn (fun x ↦ ((∫ t in Ioo b x, f t) / x) ^ p) (Ioi b) ∧
      ∫ x in Ioi b, ((∫ t in Ioo b x, f t) / x) ^ p ≤
        (p / (p - 1)) ^ p * ∫ x in Ioi b, f x ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hlint := classical_hardy_lintegral hp hb hf.ennreal_ofReal
  have hRHS_eq : ∫⁻ x in Ioi b, ENNReal.ofReal (f x) ^ p =
      ENNReal.ofReal (∫ x in Ioi b, f x ^ p) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfp
      (hf0.mono fun _ hx ↦ Real.rpow_nonneg hx _)]
    exact lintegral_congr_ae (hf0.mono fun x hx ↦ by
      dsimp only; rw [ENNReal.ofReal_rpow_of_nonneg hx hp0.le])
  have hLHS_congr : ∫⁻ x in Ioi b, ENNReal.ofReal (((∫ t in Ioo b x, f t) / x) ^ p) =
      ∫⁻ x in Ioi b, ((∫⁻ t in Ioo b x, ENNReal.ofReal (f t)) / ENNReal.ofReal x) ^ p := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 < x := hb.trans hx
    have hf_sub : ∀ᵐ t ∂volume.restrict (Ioo b x), 0 ≤ f t :=
      ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf0
    have hint_f : IntegrableOn f (Ioo b x) :=
      integrableOn_Ioo_of_integrableOn_Ioi_rpow hp hf hf0 hfp
    have hinner_nn : 0 ≤ ∫ t in Ioo b x, f t := setIntegral_nonneg_ae measurableSet_Ioo
      ((ae_restrict_iff' measurableSet_Ioo).mp hf_sub)
    rw [← ENNReal.ofReal_rpow_of_nonneg (div_nonneg hinner_nn hx0.le) hp0.le,
      ENNReal.ofReal_div_of_pos hx0, ofReal_integral_eq_lintegral_ofReal hint_f hf_sub]
  have hint_lhs : IntegrableOn (fun x ↦ ((∫ t in Ioo b x, f t) / x) ^ p) (Ioi b) := by
    have hm : AEMeasurable (fun x ↦ ((∫ t in Ioo b x, f t) / x) ^ p)
        (volume.restrict (Ioi b)) := by
      let g₀ : ℝ → ℝ := (Ioi b).indicator f
      have hg₀_int : ∀ x y : ℝ, IntervalIntegrable g₀ volume x y := by
        have h_le : ∀ u v : ℝ, u ≤ v → IntervalIntegrable g₀ volume u v := by
          intro u v huv
          rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
          have hsub : Ioi b ∩ Ioc u v ⊆ Ioo b (max v b + 1) := by
            intro t ⟨ht1, ht2⟩
            exact ⟨ht1, lt_of_le_of_lt (ht2.2.trans (le_max_left _ _)) (lt_add_one _)⟩
          have h_ind : IntegrableOn f (Ioi b) (volume.restrict (Ioc u v)) := by
            rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi]
            exact (integrableOn_Ioo_of_integrableOn_Ioi_rpow hp hf hf0 hfp).mono_set hsub
          exact h_ind.integrable_indicator measurableSet_Ioi
        intro x y
        rcases le_total x y with hxy | hyx
        · exact h_le x y hxy
        · exact (h_le y x hyx).symm
      have hcont : Continuous (fun x : ℝ ↦ ∫ t in b..x, g₀ t) :=
        intervalIntegral.continuous_primitive (a := b) hg₀_int
      have hcongr : ∀ᵐ x ∂volume.restrict (Ioi b),
          ((∫ t in Ioo b x, f t) / x) ^ p = ((∫ t in b..x, g₀ t) / x) ^ p := by
        refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
        have hbx : b ≤ x := hx.le
        have hint_eq : ∫ t in b..x, g₀ t = ∫ t in Ioo b x, f t := by
          rw [intervalIntegral.integral_of_le hbx, integral_Ioc_eq_integral_Ioo]
          dsimp only [g₀]
          rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
            inter_eq_right.mpr Ioo_subset_Ioi_self]
        rw [hint_eq]
      exact (((hcont.measurable.div measurable_id).pow_const p).aemeasurable).congr
        (Filter.EventuallyEq.symm hcongr)
    have hnn : ∀ᵐ x ∂volume.restrict (Ioi b), 0 ≤ ((∫ t in Ioo b x, f t) / x) ^ p := by
      refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_
      have hf_sub : ∀ᵐ t ∂volume.restrict (Ioo b x), 0 ≤ f t :=
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf0
      exact Real.rpow_nonneg (div_nonneg (setIntegral_nonneg_ae measurableSet_Ioo
        ((ae_restrict_iff' measurableSet_Ioo).mp hf_sub)) (hb.trans hx).le) _
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, show ∫⁻ x in Ioi b, ‖((∫ t in Ioo b x, f t) / x) ^ p‖ₑ =
        ∫⁻ x in Ioi b, ENNReal.ofReal (((∫ t in Ioo b x, f t) / x) ^ p) from
      lintegral_congr_ae (hnn.mono fun _ hx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal hx]),
      hLHS_congr]
    refine hlint.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    rw [hRHS_eq]; exact ENNReal.ofReal_lt_top
  refine ⟨hint_lhs, ?_⟩
  have hnn_lhs : 0 ≤ ∫ x in Ioi b, ((∫ t in Ioo b x, f t) / x) ^ p :=
    setIntegral_nonneg_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp <|
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ Real.rpow_nonneg (div_nonneg
        (setIntegral_nonneg_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
          (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf0))) (hb.trans hx).le) _)
  have hnn_rhs : 0 ≤ ∫ x in Ioi b, f x ^ p :=
    setIntegral_nonneg_ae measurableSet_Ioi ((ae_restrict_iff' measurableSet_Ioi).mp <|
      hf0.mono fun _ hx ↦ Real.rpow_nonneg hx _)
  rw [hRHS_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_pos hp0 hp1).le _),
    ← hLHS_congr, ← ofReal_integral_eq_lintegral_ofReal hint_lhs
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ Real.rpow_nonneg (div_nonneg
        (setIntegral_nonneg_ae measurableSet_Ioo ((ae_restrict_iff' measurableSet_Ioo).mp
          (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hf0))) (hb.trans hx).le) _)]
    at hlint
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (div_pos hp0 hp1).le _)
    hnn_rhs)).mp hlint

end ClassicalHardy

section Section1Polar

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {a : X}

/-- **Polar decomposition on metric measure spaces** (Eqs. (1.2), (2.1),
`main.tex:118-120, 172-174`): for any metric measure space `(X, d, μ)` equipped with a polar
decomposition `P : PolarDecomposition μ a` at `a : X` and any measurable `f : X → ℝ≥0∞`,
$$\int_{\mathbb{X}} f(x)\,d\mu(x) =
  \int_0^\infty \int_{\Sigma_r} f(y)\,\lambda(r, y)\,d\omega_r(y)\,dr.$$ -/
theorem polar_lintegral_formula (P : PolarDecomposition μ a) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ y, f y * P.jacobian r y ∂P.sphereMeasure r :=
  P.lintegral_eq_polar hf

/-- **Theorem 1.1** (Eq. (1.3), `main.tex:122-139`, citing Ruzhansky–Verma `[RV]`, `ℝ≥0∞` form):
for $1 < p \le q < \infty$ on a metric measure space `(X, d, μ)` with a polar decomposition `P` at
`a`, and a.e. measurable weights `u, v : X → ℝ≥0∞`, the two-weight $L^p \to L^q$ radial Hardy
inequality holds for all a.e. measurable `f : X → ℝ≥0∞` if and only if
$$\sup_{x \ne a} U(x)^{1/q} V(x)^{1/p'} < \infty.$$ -/
theorem theorem1_1_lintegral_iff (P : PolarDecomposition μ a) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℝ≥0∞, AEMeasurable f μ →
      (∫⁻ x, (∫⁻ z in Metric.closedBall a (dist x a), f z ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, f x ^ p * v x ∂μ) ^ (1 / p)) ↔
      (⨆ x : {x : X // 0 < dist x a},
        (∫⁻ y in (Metric.closedBall a (dist x.1 a))ᶜ, u y ∂μ) ^ (1 / q) *
          (∫⁻ y in Metric.closedBall a (dist x.1 a),
            (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p)) < ⊤ := by
  have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  have hball (r : ℝ) : Metric.closedBall a r = {z : X | dist z a ≤ r} := by
    ext z; simp [Metric.mem_closedBall]
  have hcompl (r : ℝ) : (Metric.closedBall a r)ᶜ = {y : X | r < dist y a} := by
    ext y; exact not_le (a := dist y a) (b := r)
  simp_rw [hcompl, hball]
  rw [iSup_radialHardyBradley_eq P hp hq0 hu v]
  exact exists_radialHardyOp_bound_iff_of_one_lt P hp hpq hu hv

/-- **Theorem 1.1** (Eq. (1.3), `main.tex:122-139`, complex-valued `f : X → ℂ` form):
for $1 < p \le q < \infty$ on a metric measure space `(X, d, μ)` with a polar decomposition `P` at
`a`, and a.e. measurable weights `u, v : X → ℝ≥0∞`, the two-weight $L^p \to L^q$ radial Hardy
inequality holds for all measurable `f : X → ℂ` if and only if
$$\sup_{x \ne a} U(x)^{1/q} V(x)^{1/p'} < \infty.$$ -/
theorem theorem1_1_complex_iff (P : PolarDecomposition μ a) {p q : ℝ} (hp : 1 < p) (hpq : p ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in Metric.closedBall a (dist x a), ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * (∫⁻ x, ‖f x‖ₑ ^ p * v x ∂μ) ^ (1 / p)) ↔
      (⨆ x : {x : X // 0 < dist x a},
        (∫⁻ y in (Metric.closedBall a (dist x.1 a))ᶜ, u y ∂μ) ^ (1 / q) *
          (∫⁻ y in Metric.closedBall a (dist x.1 a),
            (v y) ^ (-(1 / (p - 1))) ∂μ) ^ (1 - 1 / p)) < ⊤ := by
  have hq0 := zero_lt_one.trans (hp.trans_le hpq)
  have hball (r : ℝ) : Metric.closedBall a r = {z : X | dist z a ≤ r} := by
    ext z; simp [Metric.mem_closedBall]
  have hcompl (r : ℝ) : (Metric.closedBall a r)ᶜ = {y : X | r < dist y a} := by
    ext y; exact not_le (a := dist y a) (b := r)
  simp_rw [hcompl, hball]
  rw [iSup_radialHardyBradley_eq P hp hq0 hu v]
  constructor
  · rintro ⟨C, hC, hbound⟩
    rw [← exists_complex_radialHardy_bound_iff_of_one_lt P hp hpq hu hv]
    refine ⟨C, hC, fun f hf ↦ le_trans ?_ (hbound f hf)⟩
    gcongr with x
    exact eNorm_integral_le_lintegral_eNorm _
  · intro hB
    obtain ⟨C, hC, hbound⟩ := (exists_radialHardyOp_bound_iff_of_one_lt P hp hpq hu hv).mpr hB
    refine ⟨C, hC, fun f hf ↦ ?_⟩
    simpa only [radialHardyOp_def] using hbound (fun z ↦ ‖f z‖ₑ) hf.eNorm.aemeasurable

/-- **Theorem 1.2** (Eqs. (1.5)–(1.6), `main.tex:144-154`, introduction announcement of the $p = 1$
theorem): for $1 \le q < \infty$ on a metric measure space `(X, d, μ)` with polar decomposition `P`
at `a`, and a.e. measurable weights `u, v : X → ℝ≥0∞` with `v < ⊤` a.e., the $p = 1$ radial Hardy
inequality holds for all measurable `f : X → ℂ` if and only if
$$A := \sup_{R > 0} \left(\int_{\mathbb{X} \setminus \mathbb{B}(a, R)} u(y)\,dy\right)^{1/q}
  \left(\mathrm{ess\,sup}_{y \in \mathbb{B}(a, R)} v^{-1}(y)\right) < \infty.$$ -/
theorem theorem1_2_announcement (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in Metric.closedBall a (dist x a), ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) ↔
      radialHardyEndpointConst μ (fun x ↦ dist x a) q u v < ⊤ := by
  have hball (r : ℝ) : Metric.closedBall a r = {z : X | dist z a ≤ r} := by
    ext z; simp [Metric.mem_closedBall]
  simp_rw [hball]
  constructor
  · rintro ⟨C, hC, hbound⟩
    rw [← exists_complex_radialHardy_bound_iff P hq hu hv hv_lt]
    refine ⟨C, hC, fun f hf ↦ le_trans ?_ (hbound f hf)⟩
    gcongr with x
    exact eNorm_integral_le_lintegral_eNorm _
  · intro hA
    obtain ⟨C, hC, hbound⟩ := (exists_radialHardyOp_bound_iff P hq hu hv hv_lt).mpr hA
    refine ⟨C, hC, fun f hf ↦ ?_⟩
    simpa only [radialHardyOp_def] using hbound (fun z ↦ ‖f z‖ₑ) hf.eNorm.aemeasurable

end Section1Polar

/-! ### Section 2: The Four Canonical Polar Decomposition Examples -/

section PolarExamples

/-- **Section 2(i) — Euclidean space $\mathbb{R}^n$ ($n \ge 1$):** canonical polar decomposition of
Lebesgue volume on `EuclideanSpace ℝ (Fin n)` at `a` with radial weight
$r^{n-1} |\mathbb{S}^{n-1}|$. -/
theorem euclidean_polar_example {n : ℕ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ∃ P : PolarDecomposition (volume : Measure (EuclideanSpace ℝ (Fin n))) a,
      P.radialWeight r =
        ENNReal.ofReal (r ^ (n - 1)) *
          (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere Set.univ := by
  have : NeZero n := ⟨hn.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  refine ⟨addHaarPolarDecomposition volume a, ?_⟩
  rw [addHaarPolarDecomposition_radialWeight, finrank_euclideanSpace_fin]

/-- **Section 2(ii) — Homogeneous Lie groups $\mathbb{G}$:** for any nontrivial homogeneous Lie
group $\mathbb{G}$ of homogeneous dimension $Q > 0$ equipped with an arbitrary continuous
homogeneous quasi-norm $N$, `quasiNormPolarDecomposition hN` provides a polar decomposition of
Haar measure with radial weight $r^{Q-1} |\mathfrak{S}|$. -/
theorem homogeneous_group_polar_example {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [HomogeneousGroup G] [Nontrivial G]
    {N : G → ℝ} (hN : HomogeneousGroup.IsHomogQuasiNorm N) (r : ℝ) :
    (quasiNormPolarDecomposition hN).radialWeight r =
      ENNReal.ofReal (r ^ (HomogeneousGroup.homDim G - 1)) *
        HomogeneousGroup.quasiSphereMeasure hN Set.univ :=
  quasiNormPolarDecomposition_radialWeight hN r

/-- **Section 2(iii) — Hyperbolic space $\mathbb{H}^n$ ($n = m + 1 \ge 1$):** `HypSpace m` is a
Cartan–Hadamard manifold of constant sectional curvature $-1$ and possesses a polar decomposition
at every point $a \in \mathbb{H}^n$ with radial weight $(\sinh r)^{n-1} |\mathbb{S}^{n-1}|$. -/
theorem hyperbolic_space_polar_example (m : ℕ) :
    let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
      TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
    ∀ (a : TauCeti.Mostow.HypSpace m) {r : ℝ}, 0 < r →
      ∃ P : PolarDecomposition (TauCeti.riemannianVolume (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)) a,
        P.radialWeight r =
          (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ *
            ENNReal.ofReal (Real.sinh r ^ m) := by
  dsimp only
  intro a r hr
  let _ : MetricSpace (TauCeti.Mostow.HypSpace m) :=
    TauCeti.MetricSpace.ofRiemannianMetric (𝓡 (m + 1)) (TauCeti.Mostow.HypSpace m)
  obtain ⟨_, hK, _⟩ := TauCeti.Manifold.isCartanHadamard_hypSpace m
  have hdim : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [finrank_euclideanSpace_fin]; omega
  refine ⟨cartanHadamardPolarDecomposition (I := 𝓡 (m + 1)) hdim a, ?_⟩
  rw [cartanHadamardPolarDecomposition_radialWeight_of_hasConstantSectionalCurvature
    (I := 𝓡 (m + 1)) hdim zero_le_one hK a hr, finrank_euclideanSpace_fin]
  simp only [Nat.add_sub_cancel, TauCeti.Manifold.modelSine_of_neg (neg_lt_zero.mpr zero_lt_one),
    neg_neg, Real.sqrt_one, one_mul, div_one]

/-- **Section 2(iv) — Cartan–Hadamard manifolds $(M, g)$ of dimension $n \ge 1$:** every complete,
simply connected Riemannian manifold of nonpositive sectional curvature admits a global polar
decomposition at every $a \in M$ via $\exp_a : T_a M \to M$, with radial weight
$\int_{\mathbb{S}^{n-1}} J(\rho, \omega)\rho^{n-1}\,d\omega$. -/
theorem cartan_hadamard_polar_example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [TauCeti.Manifold.IsCartanHadamard I M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    (hdim : 1 ≤ Module.finrank ℝ E) (a : M) {r : ℝ} (hr : 0 < r) :
    (cartanHadamardPolarDecomposition (I := I) hdim a).radialWeight r =
      ∫⁻ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1,
        ENNReal.ofReal
          (TauCeti.Manifold.expJacobianDensity I M a r
              (TauCeti.Manifold.tangentEquivEuclidean (I := I) a θ) *
            r ^ (Module.finrank ℝ E - 1))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).toSphere :=
  cartanHadamardPolarDecomposition_radialWeight hdim a hr

end PolarExamples

/-! ### Section 3.1: Endpoint $p = 1$ Radial Hardy & Conjugate Radial Hardy Inequalities -/

section Section3_1

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {a : X}

omit [PseudoMetricSpace X] in
private lemma aemeasurable_setLIntegral_rel [SigmaFinite μ]
    {R : X → X → Prop} (hRm : MeasurableSet {p : X × X | R p.1 p.2})
    {g : X → ℝ≥0∞} (hg : AEMeasurable g μ) :
    AEMeasurable (fun x ↦ ∫⁻ z in {z : X | R x z}, g z ∂μ) μ := by
  let g₀ := hg.mk g
  have hmeas_prod : Measurable (fun p : X × X ↦
      ({p : X × X | R p.1 p.2}.indicator (fun q ↦ g₀ q.2) p)) :=
    (hg.measurable_mk.comp measurable_snd).indicator hRm
  have hmeas_int : Measurable (fun x ↦ ∫⁻ z,
      ({p : X × X | R p.1 p.2}.indicator (fun q ↦ g₀ q.2) (x, z)) ∂μ) :=
    hmeas_prod.lintegral_prod_right'
  have heq : (fun x ↦ ∫⁻ z in {z : X | R x z}, g z ∂μ) =
      fun x ↦ ∫⁻ z, ({p : X × X | R p.1 p.2}.indicator (fun q ↦ g₀ q.2) (x, z)) ∂μ := by
    ext x
    rw [lintegral_congr_ae (ae_restrict_of_ae hg.ae_eq_mk)]
    have hx_meas : MeasurableSet {z : X | R x z} :=
      hRm.preimage (measurable_const.prodMk measurable_id)
    rw [← lintegral_indicator hx_meas]
    refine lintegral_congr fun z ↦ ?_
    by_cases hxz : R x z
    · rw [Set.indicator_of_mem hxz, Set.indicator_of_mem (a := (x, z)) hxz]
    · rw [Set.indicator_of_notMem hxz, Set.indicator_of_notMem (a := (x, z)) hxz]
  rw [heq]
  exact hmeas_int.aemeasurable

omit [PseudoMetricSpace X] in
private lemma setIntegral_norm_eq_lintegral_eNorm_toReal {f : X → ℂ} (hf : AEMeasurable f μ)
    {S : Set X} :
    ∫ z in S, ‖f z‖ ∂μ = (∫⁻ z in S, ‖f z‖ₑ ∂μ).toReal :=
  integral_norm_eq_lintegral_eNorm (hf.mono_measure Measure.restrict_le_self).aestronglyMeasurable

/-- **Theorem 3.1** (Eqs. (3.1)–(3.2), `main.tex:258-269`, `ℝ≥0∞` characterization):
for $1 \le q < \infty$ on a metric measure space `(X, d, μ)` with polar decomposition `P` at `a`,
and a.e. measurable weights `u, v : X → ℝ≥0∞` with `v < ⊤` a.e., the $p = 1$ radial Hardy
inequality holds for all a.e. measurable `f : X → ℝ≥0∞` if and only if
$$A := \sup_{R > 0} \left(\int_{\mathbb{X} \setminus \mathbb{B}(a, R)} u(y)\,dy\right)^{1/q}
  \left(\mathrm{ess\,sup}_{y \in \mathbb{B}(a, R)} v^{-1}(y)\right) < \infty.$$ -/
theorem theorem3_1_lintegral_iff (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℝ≥0∞, AEMeasurable f μ →
      (∫⁻ x, (∫⁻ z in Metric.closedBall a (dist x a), f z ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, f x * v x ∂μ) ↔
      radialHardyEndpointConst μ (fun x ↦ dist x a) q u v < ⊤ := by
  have hball (r : ℝ) : Metric.closedBall a r = {z : X | dist z a ≤ r} := by
    ext z; simp [Metric.mem_closedBall]
  simp_rw [hball]
  exact exists_radialHardyOp_bound_iff P hq hu hv hv_lt

/-- **Theorem 3.1** (Eqs. (3.1)–(3.2), `main.tex:258-269`, complex `f : X → ℂ` characterization):
for $1 \le q < \infty$ and a.e. measurable weights `u, v` with `v < ⊤` a.e., the complex $p = 1$
radial Hardy inequality holds for all measurable `f : X → ℂ` if and only if
`radialHardyEndpointConst μ (fun x ↦ dist x a) q u v < ⊤`. -/
theorem theorem3_1_complex_iff (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in Metric.closedBall a (dist x a), ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) ↔
      radialHardyEndpointConst μ (fun x ↦ dist x a) q u v < ⊤ :=
  theorem1_2_announcement P hq hu hv hv_lt

/-- **Theorem 3.1, sharp best constant** (`ℝ≥0∞` form): when `0 < v < ⊤` a.e., the sharp best
constant $C$ in the $p = 1$ radial Hardy inequality is $C = A$ (`IsLeast`). -/
theorem theorem3_1_bestConstant (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, (∫⁻ z in Metric.closedBall a (dist x a), f z ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, f x * v x ∂μ}
      (radialHardyEndpointConst μ (fun x ↦ dist x a) q u v) := by
  have hball (r : ℝ) : Metric.closedBall a r = {z : X | dist z a ≤ r} := by
    ext z; simp [Metric.mem_closedBall]
  simp_rw [hball]
  exact isLeast_radialHardyEndpointConst P hq hu hv hv_pos hv_lt

/-- **Theorem 3.1, sharp best constant** (complex `f : X → ℂ` form): when `0 < v < ⊤` a.e., the
sharp best constant $C$ in Eq. (3.1) is $C = A$ (`IsLeast`). -/
theorem theorem3_1_bestConstant_complex (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in Metric.closedBall a (dist x a), ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ}
      (radialHardyEndpointConst μ (fun x ↦ dist x a) q u v) := by
  have hball (r : ℝ) : Metric.closedBall a r = {z : X | dist z a ≤ r} := by
    ext z; simp [Metric.mem_closedBall]
  have hleast_lin := isLeast_radialHardyEndpointConst P hq hu hv hv_pos hv_lt
  have hleast_out := isLeast_radialHardyEndpointConst_complex P hq hu hv hv_pos hv_lt
  refine ⟨fun f hf ↦ ?_, fun C hC ↦ hleast_out.2 fun f hf ↦ le_trans ?_ (hC f hf)⟩
  · simpa only [radialHardyOp_def, ← hball] using hleast_lin.1 (fun z ↦ ‖f z‖ₑ) hf.eNorm
  · gcongr with x
    rw [← hball (dist x a)]
    exact eNorm_integral_le_lintegral_eNorm _

/-- **Theorem 3.1, Bochner `∫` form** for complex-valued functions `f : X → ℂ` and nonnegative
real weights `u, v : X → ℝ`: when $A < \infty$ and
$\int_{\mathbb{X}} \|f(x)\| v(x)\,d\mu < \infty$,
$$\left(\int_{\mathbb{X}}
  \left(\int_{\mathbb{B}(a, |x|_a)} \|f(z)\|\,dz\right)^q u(x)\,dx\right)^{1/q}
  \le A \int_{\mathbb{X}} \|f(x)\| v(x)\,dx.$$ -/
theorem theorem3_1_bochner (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ} (hu : AEMeasurable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hA : radialHardyEndpointConst μ (fun x ↦ dist x a) q
      (fun x ↦ ENNReal.ofReal (u x)) (fun x ↦ ENNReal.ofReal (v x)) < ⊤)
    {f : X → ℂ} (hf : AEMeasurable f μ)
    (hfv : Integrable (fun x ↦ ‖f x‖ * v x) μ) :
    Integrable (fun x ↦ (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q * u x) μ ∧
      (∫ x, (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        (radialHardyEndpointConst μ (fun x ↦ dist x a) q
          (fun x ↦ ENNReal.ofReal (u x)) (fun x ↦ ENNReal.ofReal (v x))).toReal *
          ∫ x, ‖f x‖ * v x ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have : SigmaFinite μ := P.sigmaFinite
  set A := radialHardyEndpointConst μ (fun x ↦ dist x a) q
    (fun x ↦ ENNReal.ofReal (u x)) (fun x ↦ ENNReal.ofReal (v x))
  have hfv_enn : ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (v x) ∂μ =
      ENNReal.ofReal (∫ x, ‖f x‖ * v x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfv
      (hv0.mono fun _ hx ↦ mul_nonneg (norm_nonneg _) hx)]
    exact lintegral_congr_ae (hv0.mono fun x _ ↦ by
      dsimp only; rw [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)])
  have hmain := lintegral_radialHardyOp_rpow_mul_le P hq hu.ennreal_ofReal hf.eNorm hA.ne
    (by rw [hfv_enn]; exact ENNReal.ofReal_lt_top)
  have hball (x : X) : Metric.closedBall a (dist x a) = {z : X | dist z a ≤ dist x a} := by
    ext z; simp [Metric.mem_closedBall]
  have hinner_nn (x : X) : 0 ≤ ∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hinner_le (x : X) :
      ENNReal.ofReal (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ≤
        radialHardyOp μ (fun y ↦ dist y a) (fun z ↦ ‖f z‖ₑ) x := by
    rw [setIntegral_norm_eq_lintegral_eNorm_toReal hf, hball x, radialHardyOp_def]
    exact ENNReal.ofReal_toReal_le
  have hbound : (∫⁻ x, ENNReal.ofReal (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q *
      ENNReal.ofReal (u x) ∂μ) ^ (1 / q) ≤ A * ENNReal.ofReal (∫ x, ‖f x‖ * v x ∂μ) := by
    rw [← hfv_enn]
    refine le_trans ?_ hmain
    gcongr with x
    exact hinner_le x
  have hmeas_H : AEMeasurable
      (fun x ↦ (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q * u x) μ := by
    have hRm : MeasurableSet {p : X × X | dist p.2 a ≤ dist p.1 a} :=
      measurableSet_le (P.measurable_radius.comp measurable_snd)
        (P.measurable_radius.comp measurable_fst)
    have hm_int : AEMeasurable
        (fun x ↦ ∫⁻ z in {z : X | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ) μ :=
      aemeasurable_setLIntegral_rel hRm hf.eNorm
    have hfun_eq (x : X) : ∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ =
        (∫⁻ z in {z : X | dist z a ≤ dist x a}, ‖f z‖ₑ ∂μ).toReal := by
      rw [setIntegral_norm_eq_lintegral_eNorm_toReal hf, hball x]
    simp_rw [hfun_eq]
    exact ((hm_int.ennreal_toReal.pow_const q).mul hu)
  have hint : Integrable
      (fun x ↦ (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q * u x) μ := by
    refine ⟨hmeas_H.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      show ∫⁻ x, ‖(∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q * u x‖ₑ ∂μ =
        ∫⁻ x, ENNReal.ofReal (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q *
          ENNReal.ofReal (u x) ∂μ from
      lintegral_congr_ae (hu0.mono fun x hx ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (hinner_nn x) _) hx),
          ENNReal.ofReal_mul (Real.rpow_nonneg (hinner_nn x) _),
          ENNReal.ofReal_rpow_of_nonneg (hinner_nn x) hq0.le])]
    exact lt_top_iff_ne_top.mpr <| (ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hq0)).not.mp
      (hbound.trans_lt (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top)).ne
  refine ⟨hint, ?_⟩
  have hLHS_nn : 0 ≤ ∫ x, (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q * u x ∂μ :=
    integral_nonneg_of_ae (hu0.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hinner_nn x) _) hx)
  have hRHS_nn : 0 ≤ ∫ x, ‖f x‖ * v x ∂μ :=
    integral_nonneg_of_ae (hv0.mono fun _ hx ↦ mul_nonneg (norm_nonneg _) hx)
  have hLHS_eq : ∫⁻ x, ENNReal.ofReal (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q *
      ENNReal.ofReal (u x) ∂μ =
      ENNReal.ofReal (∫ x, (∫ z in Metric.closedBall a (dist x a), ‖f z‖ ∂μ) ^ q * u x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (hu0.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hinner_nn x) _) hx)]
    exact lintegral_congr_ae (hu0.mono fun x _ ↦ by
      dsimp only
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hinner_nn x) _),
        ENNReal.ofReal_rpow_of_nonneg (hinner_nn x) hq0.le])
  rw [hLHS_eq, ENNReal.ofReal_rpow_of_nonneg hLHS_nn (one_div_pos.mpr hq0).le,
    ← ENNReal.ofReal_toReal hA.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hRHS_nn)).mp hbound

/-- **Non-degenerate concrete Euclidean witness (`A = 1`):** on `EuclideanSpace ℝ (Fin d)`
(`d ≥ 1`) with normalized power weight $u(x) = |\mathbb{S}^{d-1}|^{-1} \|x\|^{-(d+1)}$ and
$v(x) = \|x\|^{-1/q}$, the sharp endpoint Hardy constant equals $A = 1$ and the sharp radial
Hardy inequality holds for all $1 \le q < \infty$. -/
theorem euclidean_endpoint_witness_unit_const {d : ℕ} (hd : 0 < d) {q : ℝ} (hq : 1 ≤ q) :
    let ω_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ
    radialHardyEndpointConst (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ dist x (0 : EuclideanSpace ℝ (Fin d))) q
        (fun x ↦ ω_d⁻¹ * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
        (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(1 / q)))) = 1 ∧
      ∀ f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞, AEMeasurable f volume →
        (∫⁻ x, (∫⁻ z in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
            (dist x (0 : EuclideanSpace ℝ (Fin d))), f z) ^ q *
            (ω_d⁻¹ * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))) ^ (1 / q) ≤
          ∫⁻ x, f x * ENNReal.ofReal (‖x‖ ^ (-(1 / q))) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have : NeZero d := ⟨hd.ne'⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  let ω_d := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere Set.univ
  have hω_pos : 0 < ω_d := by
    dsimp only [ω_d]
    rw [Measure.toSphere_apply_univ]
    exact (ENNReal.mul_pos (Nat.cast_ne_zero.mpr (by rw [finrank_euclideanSpace_fin]; omega))
      (Metric.isOpen_ball.measure_pos _
        (Metric.nonempty_ball.mpr zero_lt_one)).ne').bot_lt
  have hω_ne_top : ω_d ≠ ⊤ := measure_lt_top _ _ |>.ne
  have hconst_unnorm := euclidean_radialHardyEndpointConst_rpow hd hq
  have hconst : radialHardyEndpointConst (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun x ↦ dist x (0 : EuclideanSpace ℝ (Fin d))) q
      (fun x ↦ ω_d⁻¹ * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
      (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(1 / q)))) = 1 := by
    have hfactor : radialHardyEndpointConst (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun x ↦ dist x (0 : EuclideanSpace ℝ (Fin d))) q
        (fun x ↦ ω_d⁻¹ * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
        (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(1 / q)))) =
        (ω_d⁻¹) ^ (1 / q) *
          radialHardyEndpointConst (volume : Measure (EuclideanSpace ℝ (Fin d)))
            (fun x ↦ dist x (0 : EuclideanSpace ℝ (Fin d))) q
            (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
            (fun x ↦ ENNReal.ofReal (‖x‖ ^ (-(1 / q)))) := by
      simp_rw [radialHardyEndpointConst_def]
      rw [ENNReal.mul_iSup]
      refine iSup_congr fun ⟨R, _⟩ ↦ ?_
      rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hω_pos.ne'),
        ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le, mul_assoc]
    rw [hfactor, hconst_unnorm, ← ENNReal.mul_rpow_of_nonneg _ _ (one_div_pos.mpr hq0).le,
      ENNReal.inv_mul_cancel hω_pos.ne' hω_ne_top, ENNReal.one_rpow]
  refine ⟨hconst, fun f hf ↦ ?_⟩
  have hball (x : EuclideanSpace ℝ (Fin d)) :
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (dist x (0 : EuclideanSpace ℝ (Fin d))) =
        {z : EuclideanSpace ℝ (Fin d) | dist z (0 : EuclideanSpace ℝ (Fin d)) ≤
          dist x (0 : EuclideanSpace ℝ (Fin d))} := by
    ext z; simp [Metric.mem_closedBall]
  simp_rw [hball]
  have hu_m : AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ω_d⁻¹ * ENNReal.ofReal (‖x‖ ^ (-((d : ℝ) + 1))))
      volume :=
    ((ENNReal.measurable_ofReal.comp
      (continuous_norm.measurable.pow_const _)).const_mul _).aemeasurable
  have hmain := lintegral_radialHardyOp_rpow_mul_le_of_ae_lt_top (euclideanPolarDecomposition hd 0)
    hq hu_m hf (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
    (by rw [hconst]; exact ENNReal.one_ne_top)
  rwa [hconst, one_mul] at hmain

/-- **Theorem 3.2** (Eqs. (3.12)–(3.13), `main.tex:331-342`, conjugate $p = 1$ radial Hardy
inequality, `ℝ≥0∞` characterization, proof supplied in full): for $1 \le q < \infty$ on a metric
measure space `(X, d, μ)` with polar decomposition `P` at `a`, and a.e. measurable weights
`u, v : X → ℝ≥0∞` with `v < ⊤` a.e., the conjugate $p = 1$ radial Hardy inequality holds for all
a.e. measurable `f : X → ℝ≥0∞` if and only if
$$A^* := \sup_{R > 0} \left(\int_{\mathbb{B}(a, R)} u(y)\,dy\right)^{1/q}
  \left(\mathrm{ess\,sup}_{y \in \mathbb{X} \setminus \mathbb{B}(a, R)}
    v^{-1}(y)\right) < \infty.$$ -/
theorem theorem3_2_lintegral_iff (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℝ≥0∞, AEMeasurable f μ →
      (∫⁻ x, (∫⁻ z in (Metric.closedBall a (dist x a))ᶜ, f z ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, f x * v x ∂μ) ↔
      radialConjHardyEndpointConst μ (fun x ↦ dist x a) q u v < ⊤ := by
  have hcompl (r : ℝ) : (Metric.closedBall a r)ᶜ = {z : X | r < dist z a} := by
    ext z; exact not_le (a := dist z a) (b := r)
  simp_rw [hcompl]
  exact exists_radialConjHardyOp_bound_iff P hq hu hv hv_lt

/-- **Theorem 3.2** (Eqs. (3.12)–(3.13), `main.tex:331-342`, complex `f : X → ℂ` characterization):
for $1 \le q < \infty$ and a.e. measurable weights `u, v` with `v < ⊤` a.e., the complex conjugate
$p = 1$ radial Hardy inequality holds for all measurable `f : X → ℂ` if and only if
`radialConjHardyEndpointConst μ (fun x ↦ dist x a) q u v < ⊤`. -/
theorem theorem3_2_complex_iff (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ) ↔
      radialConjHardyEndpointConst μ (fun x ↦ dist x a) q u v < ⊤ := by
  have hcompl (r : ℝ) : (Metric.closedBall a r)ᶜ = {z : X | r < dist z a} := by
    ext z; exact not_le (a := dist z a) (b := r)
  simp_rw [hcompl]
  constructor
  · rintro ⟨C, hC, hbound⟩
    rw [← exists_complex_radialConjHardy_bound_iff P hq hu hv hv_lt]
    refine ⟨C, hC, fun f hf ↦ le_trans ?_ (hbound f hf)⟩
    gcongr with x
    exact eNorm_integral_le_lintegral_eNorm _
  · intro hA
    obtain ⟨C, hC, hbound⟩ := (exists_radialConjHardyOp_bound_iff P hq hu hv hv_lt).mpr hA
    refine ⟨C, hC, fun f hf ↦ ?_⟩
    simpa only [radialConjHardyOp_def] using hbound (fun z ↦ ‖f z‖ₑ) hf.eNorm.aemeasurable

/-- **Theorem 3.2, sharp best constant** (`ℝ≥0∞` form): when `0 < v < ⊤` a.e., the sharp best
constant $C$ in the conjugate $p = 1$ radial Hardy inequality is $C = A^*$ (`IsLeast`). -/
theorem theorem3_2_bestConstant (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℝ≥0∞, Measurable f →
      (∫⁻ x, (∫⁻ z in (Metric.closedBall a (dist x a))ᶜ, f z ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, f x * v x ∂μ}
      (radialConjHardyEndpointConst μ (fun x ↦ dist x a) q u v) := by
  have hcompl (r : ℝ) : (Metric.closedBall a r)ᶜ = {z : X | r < dist z a} := by
    ext z; exact not_le (a := dist z a) (b := r)
  simp_rw [hcompl]
  exact isLeast_radialConjHardyEndpointConst P hq hu hv hv_pos hv_lt

/-- **Theorem 3.2, sharp best constant** (complex `f : X → ℂ` form): when `0 < v < ⊤` a.e., the
sharp best constant $C$ in Eq. (3.12) is $C = A^*$ (`IsLeast`). -/
theorem theorem3_2_bestConstant_complex (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ≥0∞} (hu : AEMeasurable u μ) (hv : AEMeasurable v μ)
    (hv_pos : ∀ᵐ x ∂μ, 0 < v x) (hv_lt : ∀ᵐ x ∂μ, v x < ⊤) :
    IsLeast {C : ℝ≥0∞ | ∀ f : X → ℂ, Measurable f →
      (∫⁻ x, (∫⁻ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ₑ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        C * ∫⁻ x, ‖f x‖ₑ * v x ∂μ}
      (radialConjHardyEndpointConst μ (fun x ↦ dist x a) q u v) := by
  have hcompl (r : ℝ) : (Metric.closedBall a r)ᶜ = {z : X | r < dist z a} := by
    ext z; exact not_le (a := dist z a) (b := r)
  have hleast_lin := isLeast_radialConjHardyEndpointConst P hq hu hv hv_pos hv_lt
  have hleast_out := isLeast_radialConjHardyEndpointConst_complex P hq hu hv hv_pos hv_lt
  refine ⟨fun f hf ↦ ?_, fun C hC ↦ hleast_out.2 fun f hf ↦ le_trans ?_ (hC f hf)⟩
  · simpa only [radialConjHardyOp_def, ← hcompl] using hleast_lin.1 (fun z ↦ ‖f z‖ₑ) hf.eNorm
  · gcongr with x
    rw [← hcompl (dist x a)]
    exact eNorm_integral_le_lintegral_eNorm _

/-- **Theorem 3.2, Bochner `∫` form** for complex-valued functions `f : X → ℂ` and nonnegative
real weights `u, v : X → ℝ`: when $A^* < \infty$ and
$\int_{\mathbb{X}} \|f(x)\| v(x)\,d\mu < \infty$,
$$\left(\int_{\mathbb{X}}
  \left(\int_{\mathbb{X} \setminus \mathbb{B}(a, |x|_a)} \|f(z)\|\,dz\right)^q u(x)\,dx\right)^{1/q}
  \le A^* \int_{\mathbb{X}} \|f(x)\| v(x)\,dx.$$ -/
theorem theorem3_2_bochner (P : PolarDecomposition μ a) {q : ℝ} (hq : 1 ≤ q)
    {u v : X → ℝ} (hu : AEMeasurable u μ) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x)
    (hv0 : ∀ᵐ x ∂μ, 0 ≤ v x)
    (hA : radialConjHardyEndpointConst μ (fun x ↦ dist x a) q
      (fun x ↦ ENNReal.ofReal (u x)) (fun x ↦ ENNReal.ofReal (v x)) < ⊤)
    {f : X → ℂ} (hf : AEMeasurable f μ)
    (hfv : Integrable (fun x ↦ ‖f x‖ * v x) μ) :
    Integrable (fun x ↦ (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q * u x) μ ∧
      (∫ x, (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q * u x ∂μ) ^ (1 / q) ≤
        (radialConjHardyEndpointConst μ (fun x ↦ dist x a) q
          (fun x ↦ ENNReal.ofReal (u x)) (fun x ↦ ENNReal.ofReal (v x))).toReal *
          ∫ x, ‖f x‖ * v x ∂μ := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have : SigmaFinite μ := P.sigmaFinite
  set A := radialConjHardyEndpointConst μ (fun x ↦ dist x a) q
    (fun x ↦ ENNReal.ofReal (u x)) (fun x ↦ ENNReal.ofReal (v x))
  have hfv_enn : ∫⁻ x, ‖f x‖ₑ * ENNReal.ofReal (v x) ∂μ =
      ENNReal.ofReal (∫ x, ‖f x‖ * v x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hfv
      (hv0.mono fun _ hx ↦ mul_nonneg (norm_nonneg _) hx)]
    exact lintegral_congr_ae (hv0.mono fun x _ ↦ by
      dsimp only; rw [← ofReal_norm, ENNReal.ofReal_mul (norm_nonneg _)])
  have hmain := lintegral_radialConjHardyOp_rpow_mul_le P hq hu.ennreal_ofReal hf.eNorm hA.ne
    (by rw [hfv_enn]; exact ENNReal.ofReal_lt_top)
  have hcompl (x : X) : (Metric.closedBall a (dist x a))ᶜ = {z : X | dist x a < dist z a} := by
    ext z; exact not_le (a := dist z a) (b := dist x a)
  have hinner_nn (x : X) : 0 ≤ ∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ :=
    integral_nonneg fun _ ↦ norm_nonneg _
  have hinner_le (x : X) :
      ENNReal.ofReal (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ≤
        radialConjHardyOp μ (fun y ↦ dist y a) (fun z ↦ ‖f z‖ₑ) x := by
    rw [setIntegral_norm_eq_lintegral_eNorm_toReal hf, hcompl x, radialConjHardyOp_def]
    exact ENNReal.ofReal_toReal_le
  have hbound : (∫⁻ x,
      ENNReal.ofReal (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q *
        ENNReal.ofReal (u x) ∂μ) ^ (1 / q) ≤
      A * ENNReal.ofReal (∫ x, ‖f x‖ * v x ∂μ) := by
    rw [← hfv_enn]
    refine le_trans ?_ hmain
    gcongr with x
    exact hinner_le x
  have hmeas_H : AEMeasurable
      (fun x ↦ (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q * u x) μ := by
    have hRm : MeasurableSet {p : X × X | dist p.1 a < dist p.2 a} :=
      measurableSet_lt (P.measurable_radius.comp measurable_fst)
        (P.measurable_radius.comp measurable_snd)
    have hm_int : AEMeasurable
        (fun x ↦ ∫⁻ z in {z : X | dist x a < dist z a}, ‖f z‖ₑ ∂μ) μ :=
      aemeasurable_setLIntegral_rel hRm hf.eNorm
    have hfun_eq (x : X) : ∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ =
        (∫⁻ z in {z : X | dist x a < dist z a}, ‖f z‖ₑ ∂μ).toReal := by
      rw [setIntegral_norm_eq_lintegral_eNorm_toReal hf, hcompl x]
    simp_rw [hfun_eq]
    exact ((hm_int.ennreal_toReal.pow_const q).mul hu)
  have hint : Integrable
      (fun x ↦ (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q * u x) μ := by
    refine ⟨hmeas_H.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      show ∫⁻ x, ‖(∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q * u x‖ₑ ∂μ =
        ∫⁻ x, ENNReal.ofReal (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q *
          ENNReal.ofReal (u x) ∂μ from
      lintegral_congr_ae (hu0.mono fun x hx ↦ by
        dsimp only
        rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg (hinner_nn x) _) hx),
          ENNReal.ofReal_mul (Real.rpow_nonneg (hinner_nn x) _),
          ENNReal.ofReal_rpow_of_nonneg (hinner_nn x) hq0.le])]
    exact lt_top_iff_ne_top.mpr <| (ENNReal.rpow_eq_top_iff_of_pos (one_div_pos.mpr hq0)).not.mp
      (hbound.trans_lt (ENNReal.mul_lt_top hA ENNReal.ofReal_lt_top)).ne
  refine ⟨hint, ?_⟩
  have hLHS_nn :
      0 ≤ ∫ x, (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q * u x ∂μ :=
    integral_nonneg_of_ae (hu0.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hinner_nn x) _) hx)
  have hRHS_nn : 0 ≤ ∫ x, ‖f x‖ * v x ∂μ :=
    integral_nonneg_of_ae (hv0.mono fun _ hx ↦ mul_nonneg (norm_nonneg _) hx)
  have hLHS_eq : ∫⁻ x,
      ENNReal.ofReal (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q *
        ENNReal.ofReal (u x) ∂μ =
      ENNReal.ofReal
        (∫ x, (∫ z in (Metric.closedBall a (dist x a))ᶜ, ‖f z‖ ∂μ) ^ q * u x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (hu0.mono fun x hx ↦ mul_nonneg (Real.rpow_nonneg (hinner_nn x) _) hx)]
    exact lintegral_congr_ae (hu0.mono fun x _ ↦ by
      dsimp only
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hinner_nn x) _),
        ENNReal.ofReal_rpow_of_nonneg (hinner_nn x) hq0.le])
  rw [hLHS_eq, ENNReal.ofReal_rpow_of_nonneg hLHS_nn (one_div_pos.mpr hq0).le,
    ← ENNReal.ofReal_toReal hA.ne, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hbound
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hRHS_nn)).mp hbound

end Section3_1

end Papers.arxiv_2212_07236
