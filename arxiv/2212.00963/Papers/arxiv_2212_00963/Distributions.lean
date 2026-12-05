module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Makiko Sasada, Ryosuke Uozumi, "Yang-Baxter
   maps and independence preserving property", arXiv:2212.00963,
   https://arxiv.org/abs/2212.00963, DOI: https://doi.org/10.1214/24-ejp1107. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00963.Maps
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.BetaPrime.Basic
public import PaperLib.Probability.Distributions.GeneralizedInverseGaussian

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Probability Distributions and Transformation Laws

This module formalizes the five-parameter Generalized Beta Prime (`\mathrm{Be}'`), Type-2 Kummer
(`\mathrm{K}`), and five-parameter Generalized Inverse Gaussian (`\mathrm{GIG}`) distribution
families on `(0, \infty)`, along with their classical specializations `\mathrm{Be}'_\delta`,
`\mathrm{K}^{(2)}`, `\mathrm{Be}'`, `\mathrm{Ga}`, and `\mathrm{GIG}`, including singular
boundary parameters `p = 0` and `q = 0`.

## Main results

* Exact necessary-and-sufficient integrability conditions on `(0, \infty)` for all five kernels,
  including singular boundary cases (`p = 0` or `q = 0`).
* Probability measure instances, finiteness, null singletons, and almost-sure positivity.
* Classical identifications (`subsec:notation`) and pushforward of `ProbabilityTheory.betaMeasure`
  under `oddsMap`.
* Scaling (`scaleMap`) and inversion (`invMap`) laws (`lem:trans`) for all `0 \le p, q`, plus
  parameter scale-invariance for Kummer and GIG families.

## Source correspondence

* Sasada & Uozumi (`arXiv:2212.00963`, `Yang-Baxter_submit_ver2.tex`):
  * Probability distribution definitions and special cases (`subsec:notation`, L155--190).
  * Transformation properties under `I` and `\theta_\alpha` (`lem:trans`, L448--463).
  * Parameter rescaling in `K` (L497).
-/

public section

namespace Papers.arxiv_2212_00963

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

/-! ### Private integrability, normalization, and change-of-variables helpers -/

private lemma rpow_bounds_of_mem_Icc {t u v e : ℝ} (hu : 0 < u) (hut : u ≤ t) (htv : t ≤ v) :
    min (u ^ e) (v ^ e) ≤ t ^ e ∧ t ^ e ≤ max (u ^ e) (v ^ e) := by
  have ht : 0 < t := hu.trans_le hut
  rcases le_or_gt 0 e with he | he
  · exact ⟨(min_le_left _ _).trans (Real.rpow_le_rpow hu.le hut he),
      (Real.rpow_le_rpow ht.le htv he).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (Real.rpow_le_rpow_of_nonpos ht htv he.le),
      (Real.rpow_le_rpow_of_nonpos hu hut he.le).trans (le_max_left _ _)⟩

private lemma min_rpow_pos {u v e : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < min (u ^ e) (v ^ e) :=
  lt_min (Real.rpow_pos_of_pos hu e) (Real.rpow_pos_of_pos hv e)

private lemma integrableOn_iff_of_bounds {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {c₁ : ℝ} (c₂ : ℝ) (hc₁ : 0 < c₁)
    (hfg : ∀ x ∈ s, 0 ≤ g x ∧ c₁ * g x ≤ f x ∧ f x ≤ c₂ * g x) :
    IntegrableOn f s ↔ IntegrableOn g s := by
  refine ⟨fun hfint ↦ (hfint.const_mul c₁⁻¹).mono' hg.aestronglyMeasurable ?_,
      fun hgint ↦ (hgint.const_mul c₂).mono' hf.aestronglyMeasurable ?_⟩ <;>
  · filter_upwards [ae_restrict_mem hs] with x hx
    obtain ⟨hg0, hlow, hhigh⟩ := hfg x hx
    first
    | (rw [Real.norm_of_nonneg hg0]; exact (le_inv_mul_iff₀ hc₁).mpr hlow)
    | (rw [Real.norm_of_nonneg ((mul_nonneg hc₁.le hg0).trans hlow)]; exact hhigh)

private lemma integrableOn_Ioi_iff_Ioo_Ioi {f : ℝ → ℝ} :
    IntegrableOn f (Ioi 0) ↔ IntegrableOn f (Ioo 0 1) ∧ IntegrableOn f (Ioi 1) := by
  rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]

private lemma inv_image_Ioi_one : Inv.inv '' Ioi (1 : ℝ) = Ioo 0 1 := by
  ext x; simp only [mem_image, mem_Ioi, mem_Ioo]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨inv_pos.mpr (zero_lt_one.trans hy), inv_lt_one_of_one_lt₀ hy⟩,
    fun hx ↦ ⟨x⁻¹, (one_lt_inv₀ hx.1).mpr hx.2, inv_inv x⟩⟩

private lemma inv_image_Ioo_zero_one : Inv.inv '' Ioo (0 : ℝ) 1 = Ioi 1 := by
  rw [← inv_image_Ioi_one, Set.image_image]; ext x; simp

private lemma inv_image_Ioi_zero : Inv.inv '' Ioi (0 : ℝ) = Ioi 0 := by
  ext x; simp [Set.image_inv_eq_inv]

private lemma scaleMap_image_Ioi {α : ℝ} (hα : 0 < α) : scaleMap α '' Ioi 0 = Ioi 0 := by
  ext x; simp only [mem_image, mem_Ioi, scaleMap_apply]
  exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ mul_pos hα ht,
    fun hx ↦ ⟨x / α, div_pos hx hα, mul_div_cancel₀ x hα.ne'⟩⟩

private lemma integrableOn_Ioo_rpow_iff (r : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ r) (Ioo 0 1) ↔ -1 < r := by
  rw [← inv_image_Ioi_one, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun x (hx : 1 < x) ↦ (hasDerivAt_inv (zero_lt_one.trans hx).ne').hasDerivWithinAt)
    inv_injective.injOn]
  have heq : EqOn (fun x : ℝ ↦ |-(x ^ 2)⁻¹| • (x⁻¹) ^ r) (fun x : ℝ ↦ x ^ (-r - 2)) (Ioi 1) := by
    intro x (hx : 1 < x); have hx0 : 0 < x := zero_lt_one.trans hx
    dsimp only; rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx0)),
      ← Real.rpow_natCast x 2, ← Real.rpow_neg hx0.le, Real.inv_rpow hx0.le,
      ← Real.rpow_neg hx0.le, ← Real.rpow_add hx0]
    congr 1; norm_num; ring
  rw [integrableOn_congr_fun heq measurableSet_Ioi, integrableOn_Ioi_rpow_iff zero_lt_one]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma integrableOn_Ioo_rpow_mul_one_add_inv_iff {F : ℝ → ℝ} (hFm : Measurable F)
    {c₁ c₂ lam b q : ℝ} (hc₁ : 0 < c₁) (hF : ∀ x ∈ Ioo (0 : ℝ) 1, c₁ ≤ F x ∧ F x ≤ c₂)
    (hq : 0 ≤ q) :
    IntegrableOn (fun x : ℝ ↦
        F x * (x ^ (lam - 1) * (1 + q * x⁻¹) ^ (-b + lam / 2))) (Ioo 0 1) ↔
      (0 < q ∧ -b < lam / 2) ∨ (q = 0 ∧ 0 < lam) := by
  have hM : Measurable fun x : ℝ ↦
      F x * (x ^ (lam - 1) * (1 + q * x⁻¹) ^ (-b + lam / 2)) := by fun_prop
  rcases hq.eq_or_lt with rfl | hqpos
  · have hiff : IntegrableOn (fun x : ℝ ↦
        F x * (x ^ (lam - 1) * (1 + 0 * x⁻¹) ^ (-b + lam / 2))) (Ioo 0 1) ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (lam - 1)) (Ioo 0 1) := by
      refine integrableOn_iff_of_bounds measurableSet_Ioo hM (by fun_prop) c₂ hc₁ fun x hx ↦ ?_
      obtain ⟨hl, hh⟩ := hF x hx; have hpow0 : 0 ≤ x ^ (lam - 1) := Real.rpow_nonneg hx.1.le _
      rw [zero_mul, add_zero, Real.one_rpow, mul_one]
      exact ⟨hpow0, mul_le_mul_of_nonneg_right hl hpow0, mul_le_mul_of_nonneg_right hh hpow0⟩
    rw [hiff, integrableOn_Ioo_rpow_iff]
    refine ⟨fun h ↦ Or.inr ⟨rfl, by linarith⟩, ?_⟩
    rintro (⟨hq0, _⟩ | ⟨_, h⟩); · exact absurd hq0 (lt_irrefl 0)
    · linarith
  · set eq := -b + lam / 2
    set d₁ := min (q ^ eq) ((q + 1) ^ eq); set d₂ := max (q ^ eq) ((q + 1) ^ eq)
    have hd₁ : 0 < d₁ := min_rpow_pos hqpos (by linarith)
    have hiff : IntegrableOn (fun x : ℝ ↦
        F x * (x ^ (lam - 1) * (1 + q * x⁻¹) ^ eq)) (Ioo 0 1) ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (b + lam / 2 - 1)) (Ioo 0 1) := by
      refine integrableOn_iff_of_bounds measurableSet_Ioo hM (by fun_prop) (c₂ * d₂)
        (mul_pos hc₁ hd₁) fun x hx ↦ ?_
      have hx0 : 0 < x := hx.1; obtain ⟨hl1, hh1⟩ := hF x hx
      obtain ⟨hl2, hh2⟩ := rpow_bounds_of_mem_Icc (e := eq) hqpos (show q ≤ x + q by linarith)
        (show x + q ≤ q + 1 by linarith [hx.2])
      have hsplit : (1 + q * x⁻¹) ^ eq = x ^ (-eq) * (x + q) ^ eq := by
        rw [show 1 + q * x⁻¹ = (x + q) / x by field_simp [hx0.ne'],
          Real.div_rpow (by positivity) hx0.le, div_eq_mul_inv, ← Real.rpow_neg hx0.le, mul_comm]
      have hpow_eq : x ^ (lam - 1) * x ^ (-eq) = x ^ (b + lam / 2 - 1) := by
        rw [← Real.rpow_add hx0]; congr 1; simp only [eq]; ring
      rw [hsplit, show F x * (x ^ (lam - 1) * (x ^ (-eq) * (x + q) ^ eq)) =
        (F x * (x + q) ^ eq) * (x ^ (lam - 1) * x ^ (-eq)) by ring, hpow_eq]
      have hpow0 : 0 ≤ x ^ (b + lam / 2 - 1) := Real.rpow_nonneg hx0.le _
      exact ⟨hpow0,
        mul_le_mul_of_nonneg_right (mul_le_mul hl1 hl2 hd₁.le (hc₁.le.trans hl1)) hpow0,
        mul_le_mul_of_nonneg_right (mul_le_mul hh1 hh2 (Real.rpow_pos_of_pos (by linarith) _).le
          (hc₁.le.trans (hl1.trans hh1))) hpow0⟩
    rw [hiff, integrableOn_Ioo_rpow_iff]
    refine ⟨fun h ↦ Or.inl ⟨hqpos, by linarith⟩, ?_⟩
    rintro (⟨_, h⟩ | ⟨hq0, _⟩); · linarith
    · exact absurd hq0 hqpos.ne'

private lemma integrableOn_Ioi_one_rpow_mul_exp_neg {lam c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ (lam - 1) * Real.exp (-(c * x))) (Ioi 1) := by
  rcases lt_or_ge 0 lam with hlam | hlam
  · simpa only [Real.rpow_one, neg_mul] using (integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ))
      (s := lam - 1) (b := c) (by linarith) one_pos hc).mono_set (Ioi_subset_Ioi zero_le_one)
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 1).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 1 < x)
    rw [Real.norm_of_nonneg (by positivity), neg_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos hx.le (by linarith)) (Real.exp_pos _).le

private lemma setIntegral_Ioi_pos {K : ℝ → ℝ} (hKint : IntegrableOn K (Ioi 0))
    (hKpos : ∀ x, 0 < x → 0 < K x) : 0 < ∫ x in Ioi (0 : ℝ), K x := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx; exact (hKpos x hx).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hKint]
  exact lt_of_lt_of_le (by simp)
    (measure_mono (fun x hx ↦ ⟨(hKpos x hx).ne', hx⟩ : Ioi 0 ⊆ Function.support K ∩ Ioi 0))

private def normPDFReal (valid : Prop) (K : ℝ → ℝ) (x : ℝ) : ℝ :=
  ({y : ℝ | (valid ∧ IntegrableOn K (Ioi 0)) ∧ 0 < y}.indicator
    fun y ↦ K y / ∫ t in Ioi (0 : ℝ), K t) x
private def normPDF (valid : Prop) (K : ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (normPDFReal valid K x)
private def normMeasure (valid : Prop) (K : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (normPDF valid K)

private lemma normPDFReal_def_eq (valid : Prop) (K : ℝ → ℝ) : normPDFReal valid K =
    {y : ℝ | (valid ∧ IntegrableOn K (Ioi 0)) ∧ 0 < y}.indicator
      fun y ↦ K y / ∫ t in Ioi (0 : ℝ), K t := rfl
private lemma normPDFReal_of_pos {valid : Prop} {K : ℝ → ℝ} (hv : valid)
    (hint : IntegrableOn K (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    normPDFReal valid K x = K x / ∫ t in Ioi (0 : ℝ), K t := by
  unfold normPDFReal; rw [Set.indicator_of_mem]; exact ⟨⟨hv, hint⟩, hx⟩
private lemma normPDFReal_of_nonpos (valid : Prop) (K : ℝ → ℝ) {x : ℝ} (hx : x ≤ 0) :
    normPDFReal valid K x = 0 := by
  unfold normPDFReal; rw [Set.indicator_of_notMem]; exact fun h ↦ (not_lt.mpr hx) h.2
private lemma normPDFReal_of_not_valid {valid : Prop} {K : ℝ → ℝ}
    (h : ¬ (valid ∧ IntegrableOn K (Ioi 0))) (x : ℝ) : normPDFReal valid K x = 0 := by
  unfold normPDFReal; rw [Set.indicator_of_notMem]; exact fun hx ↦ h hx.1
private lemma normPDFReal_nonneg (valid : Prop) (K : ℝ → ℝ)
    (hKpos : valid → ∀ x, 0 < x → 0 < K x) (x : ℝ) : 0 ≤ normPDFReal valid K x := by
  unfold normPDFReal; apply Set.indicator_nonneg; intro y hy
  exact div_nonneg (hKpos hy.1.1 y hy.2).le (setIntegral_Ioi_pos hy.1.2 (hKpos hy.1.1)).le
private lemma normPDFReal_measurable (valid : Prop) (K : ℝ → ℝ) (hKm : Measurable K) :
    Measurable (normPDFReal valid K) := by
  classical
  unfold normPDFReal; by_cases h : valid ∧ IntegrableOn K (Ioi 0)
  · have hs : {y : ℝ | (valid ∧ IntegrableOn K (Ioi 0)) ∧ 0 < y} = Ioi 0 := by ext y; simp [h]
    rw [hs]; exact (hKm.div_const _).indicator measurableSet_Ioi
  · have hs : {y : ℝ | (valid ∧ IntegrableOn K (Ioi 0)) ∧ 0 < y} = ∅ := by ext y; simp [h]
    rw [hs, Set.indicator_empty]; exact measurable_const
private lemma normPDFReal_integrable (valid : Prop) (K : ℝ → ℝ) :
    Integrable (normPDFReal valid K) := by
  classical
  unfold normPDFReal; by_cases h : valid ∧ IntegrableOn K (Ioi 0)
  · have hs : {y : ℝ | (valid ∧ IntegrableOn K (Ioi 0)) ∧ 0 < y} = Ioi 0 := by ext y; simp [h]
    rw [hs, integrable_indicator_iff measurableSet_Ioi]; exact h.2.div_const _
  · have hs : {y : ℝ | (valid ∧ IntegrableOn K (Ioi 0)) ∧ 0 < y} = ∅ := by ext y; simp [h]
    rw [hs, Set.indicator_empty]; exact integrable_zero _ _ _
private lemma normPDFReal_integral_eq_one {valid : Prop} {K : ℝ → ℝ}
    (hKpos : valid → ∀ x, 0 < x → 0 < K x) (hv : valid) (hint : IntegrableOn K (Ioi 0)) :
    ∫ x, normPDFReal valid K x = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x (hx : x ∉ Ioi (0 : ℝ)) ↦ normPDFReal_of_nonpos valid K (not_lt.mp hx)),
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ normPDFReal_of_pos hv hint hx,
    integral_div, div_self (setIntegral_Ioi_pos hint (hKpos hv)).ne']
private lemma normMeasure_isFinite (valid : Prop) (K : ℝ → ℝ) :
    IsFiniteMeasure (normMeasure valid K) := by
  unfold normMeasure normPDF
  exact isFiniteMeasure_withDensity_ofReal (normPDFReal_integrable valid K).hasFiniteIntegral
private lemma normMeasure_nullSingleton (valid : Prop) (K : ℝ → ℝ) :
    NullSingletonClass (normMeasure valid K) := by unfold normMeasure; infer_instance
private lemma normMeasure_ae_mem_Ioi (valid : Prop) (K : ℝ → ℝ) :
    ∀ᵐ x ∂normMeasure valid K, x ∈ Ioi 0 := by
  have hset : {x : ℝ | ¬ x ∈ Ioi (0 : ℝ)} = Iic 0 := by ext x; simp
  unfold normMeasure normPDF
  rw [ae_iff, hset, withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      rw [normPDFReal_of_nonpos valid K hx, ENNReal.ofReal_zero], lintegral_zero]
private lemma normMeasure_eq_restrict_Ioi (valid : Prop) (K : ℝ → ℝ) :
    normMeasure valid K = (volume.restrict (Ioi 0)).withDensity (normPDF valid K) := by
  have hae := normMeasure_ae_mem_Ioi valid K; unfold normMeasure at hae ⊢
  rw [← restrict_withDensity measurableSet_Ioi, Measure.restrict_eq_self_of_ae_mem hae]
private lemma normMeasure_of_not_valid {valid : Prop} {K : ℝ → ℝ}
    (h : ¬ (valid ∧ IntegrableOn K (Ioi 0))) : normMeasure valid K = 0 := by
  unfold normMeasure normPDF
  rw [show (fun x ↦ ENNReal.ofReal (normPDFReal valid K x)) = 0 from funext fun x ↦ by
    rw [normPDFReal_of_not_valid h x, ENNReal.ofReal_zero]; rfl, withDensity_zero]
private lemma normMeasure_isProb_iff (valid : Prop) (K : ℝ → ℝ)
    (hKpos : valid → ∀ x, 0 < x → 0 < K x) :
    IsProbabilityMeasure (normMeasure valid K) ↔ valid ∧ IntegrableOn K (Ioi 0) := by
  unfold normMeasure normPDF
  refine ⟨fun hprob ↦ ?_, fun ⟨hv, hint⟩ ↦ ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (normPDFReal_integrable valid K)
        (ae_of_all _ (normPDFReal_nonneg valid K hKpos)),
      normPDFReal_integral_eq_one hKpos hv hint, ENNReal.ofReal_one]⟩⟩
  by_contra hnot
  have hu := hprob.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ, show (fun x ↦ ENNReal.ofReal (normPDFReal valid K x))
      = fun _ ↦ 0 from funext fun x ↦ by rw [normPDFReal_of_not_valid hnot x, ENNReal.ofReal_zero],
    lintegral_zero] at hu
  exact zero_ne_one hu

private lemma normMeasure_eq_of_kernel_eq {v₁ v₂ : Prop} {K₁ K₂ : ℝ → ℝ}
    (hv : v₁ ↔ v₂) (hK : ∀ x, 0 < x → K₁ x = K₂ x) :
    normMeasure v₁ K₁ = normMeasure v₂ K₂ := by
  classical
  have hint : IntegrableOn K₁ (Ioi 0) ↔ IntegrableOn K₂ (Ioi 0) :=
    integrableOn_congr_fun hK measurableSet_Ioi
  have hI : ∫ t in Ioi (0 : ℝ), K₁ t = ∫ t in Ioi (0 : ℝ), K₂ t :=
    setIntegral_congr_fun measurableSet_Ioi hK
  have hρ : normPDFReal v₁ K₁ = normPDFReal v₂ K₂ := funext fun x ↦ by
    by_cases hx : 0 < x
    · by_cases h1 : v₁ ∧ IntegrableOn K₁ (Ioi 0)
      · have h2 : v₂ ∧ IntegrableOn K₂ (Ioi 0) := ⟨hv.mp h1.1, hint.mp h1.2⟩
        rw [normPDFReal_of_pos h1.1 h1.2 hx, normPDFReal_of_pos h2.1 h2.2 hx, hK x hx, hI]
      · have h2 : ¬ (v₂ ∧ IntegrableOn K₂ (Ioi 0)) := fun h ↦ h1 ⟨hv.mpr h.1, hint.mpr h.2⟩
        rw [normPDFReal_of_not_valid h1 x, normPDFReal_of_not_valid h2 x]
    · rw [normPDFReal_of_nonpos v₁ K₁ (not_lt.mp hx), normPDFReal_of_nonpos v₂ K₂ (not_lt.mp hx)]
  unfold normMeasure normPDF; rw [hρ]

private lemma normMeasure_eq_of_kernel_eq_const_mul {valid : Prop} {K g : ℝ → ℝ} {C : ℝ}
    (hC : 0 < C) (hv : valid) (hg_neg : ∀ x < 0, g x = 0) (hg_int : Integrable g)
    (hg_one : ∫ x, g x = 1) (hK : ∀ x, 0 < x → K x = C * g x) :
    normMeasure valid K = volume.withDensity (fun x ↦ ENNReal.ofReal (g x)) := by
  have hint : IntegrableOn K (Ioi 0) := IntegrableOn.congr_fun
    (hg_int.integrableOn.const_mul C) (fun x hx ↦ (hK x hx).symm) measurableSet_Ioi
  have hgIoi : ∫ x in Ioi (0 : ℝ), g x = 1 := by
    rw [← integral_Ici_eq_integral_Ioi,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hg_neg x (not_le.mp hx), hg_one]
  have hKI : ∫ t in Ioi (0 : ℝ), K t = C := by
    rw [setIntegral_congr_fun measurableSet_Ioi hK, integral_const_mul, hgIoi, mul_one]
  unfold normMeasure normPDF; refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx0
  rcases lt_or_gt_of_ne hx0 with hx | hx
  · rw [normPDFReal_of_nonpos valid K hx.le, hg_neg x hx]
  · rw [normPDFReal_of_pos hv hint hx, hK x hx, hKI, mul_div_cancel_left₀ _ hC.ne']

private lemma normMeasure_map_Ioi {v₁ v₂ : Prop} {K₁ K₂ : ℝ → ℝ} {φ φ' : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c) (hKpos₁ : v₁ → ∀ x, 0 < x → 0 < K₁ x) (hv : v₁ ↔ v₂)
    (hφ' : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (φ' x) (Ioi 0) x)
    (hinj : InjOn φ (Ioi 0)) (himg : φ '' Ioi 0 = Ioi 0) (hφpos : ∀ x, 0 < x → 0 < φ x)
    (hK : ∀ x, 0 < x → |φ' x| * K₂ (φ x) = c * K₁ x) :
    (normMeasure v₁ K₁).map φ = normMeasure v₂ K₂ := by
  classical
  have hint_eq : IntegrableOn K₁ (Ioi 0) ↔ IntegrableOn K₂ (Ioi 0) := by
    have h1 : IntegrableOn K₁ (Ioi 0) ↔ IntegrableOn (fun x ↦ |φ' x| • K₂ (φ x)) (Ioi 0) := by
      have heq : EqOn (fun x ↦ |φ' x| • K₂ (φ x)) (fun x ↦ c * K₁ x) (Ioi 0) :=
        fun x hx ↦ by dsimp only; rw [smul_eq_mul, hK x hx]
      rw [integrableOn_congr_fun heq measurableSet_Ioi]
      exact ⟨fun h ↦ h.const_mul c, fun h ↦ IntegrableOn.congr_fun (h.const_mul c⁻¹)
        (fun x _ ↦ by simp [inv_mul_cancel_left₀ hc.ne']) measurableSet_Ioi⟩
    rw [h1]; conv_rhs => rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi hφ' hinj]
  have hI : ∫ t in Ioi (0 : ℝ), K₂ t = c * ∫ x in Ioi (0 : ℝ), K₁ x := by
    conv_lhs => rw [← himg]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hφ' hinj,
      setIntegral_congr_fun measurableSet_Ioi
        (fun x hx ↦ show |φ' x| • K₂ (φ x) = c * K₁ x by rw [smul_eq_mul, hK x hx]),
      integral_const_mul]
  have hweight : normPDF v₁ K₁ =ᵐ[volume.restrict (Ioi 0)]
      fun x ↦ ENNReal.ofReal |φ' x| * normPDF v₂ K₂ (φ x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
    unfold normPDF; rw [← ENNReal.ofReal_mul (abs_nonneg _)]; congr 1
    by_cases hvalid : v₁ ∧ IntegrableOn K₁ (Ioi 0)
    · have hI₁ : 0 < ∫ t in Ioi (0 : ℝ), K₁ t := setIntegral_Ioi_pos hvalid.2 (hKpos₁ hvalid.1)
      rw [normPDFReal_of_pos hvalid.1 hvalid.2 hx,
        normPDFReal_of_pos (hv.mp hvalid.1) (hint_eq.mp hvalid.2) (hφpos x hx),
        hI, mul_div_assoc', hK x hx]
      field_simp [hc.ne', hI₁.ne']
    · have hnot₂ : ¬ (v₂ ∧ IntegrableOn K₂ (Ioi 0)) := fun h ↦ hvalid ⟨hv.mpr h.1, hint_eq.mpr h.2⟩
      rw [normPDFReal_of_not_valid hvalid x, normPDFReal_of_not_valid hnot₂ _, mul_zero]
  rw [normMeasure_eq_restrict_Ioi v₁ K₁, normMeasure_eq_restrict_Ioi v₂ K₂]
  rw [withDensity_congr_ae hweight, TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    measurableSet_Ioi hφ' hinj (f := normPDF v₂ K₂), himg]

private lemma normMeasure_map_scaleMap {v₁ v₂ : Prop} {K₁ K₂ : ℝ → ℝ} {α d : ℝ} (hα : 0 < α)
    (hd : 0 < d) (hKpos₁ : v₁ → ∀ x, 0 < x → 0 < K₁ x) (hv : v₁ ↔ v₂)
    (hK : ∀ x, 0 < x → K₂ (α * x) = d * K₁ x) :
    (normMeasure v₁ K₁).map (scaleMap α) = normMeasure v₂ K₂ :=
  normMeasure_map_Ioi (mul_pos hα hd) hKpos₁ hv
    (fun x _ ↦ by simpa [scaleMap_def] using ((hasDerivAt_id' x).const_mul α).hasDerivWithinAt)
    (fun _ _ _ _ h ↦ mul_left_cancel₀ hα.ne' (by simpa [scaleMap_apply] using h))
    (scaleMap_image_Ioi hα) (fun _ hx ↦ by simpa [scaleMap_apply] using mul_pos hα hx)
    fun x hx ↦ by rw [abs_of_pos hα, scaleMap_apply, hK x hx, mul_assoc]

private lemma normMeasure_map_invMap {v₁ v₂ : Prop} {K₁ K₂ : ℝ → ℝ}
    (hKpos₁ : v₁ → ∀ x, 0 < x → 0 < K₁ x) (hv : v₁ ↔ v₂)
    (hK : ∀ x, 0 < x → (x ^ 2)⁻¹ * K₂ x⁻¹ = K₁ x) :
    (normMeasure v₁ K₁).map invMap = normMeasure v₂ K₂ :=
  normMeasure_map_Ioi one_pos hKpos₁ hv
    (fun x hx ↦ by simpa [invMap_def] using (hasDerivAt_inv hx.ne').hasDerivWithinAt)
    (fun _ _ _ _ h ↦ inv_injective (by simpa [invMap_apply] using h))
    (by simpa [invMap_def] using inv_image_Ioi_zero)
    (fun _ hx ↦ by simpa [invMap_apply] using inv_pos.mpr hx)
    fun x hx ↦ by
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx)), invMap_apply, hK x hx, one_mul]

private lemma integrable_and_integral_one_of_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {g : ℝ → ℝ} (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (g x))
    (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) : Integrable g ∧ ∫ x, g x = 1 := by
  refine ⟨TauCeti.Probability.integrable_of_eq_withDensity
    hμ hgm.aemeasurable (ae_of_all _ hg0), ?_⟩
  have h := TauCeti.Probability.integral_withDensity_ofReal (μ := volume)
    hgm.aemeasurable (ae_of_all _ hg0) (fun _ ↦ (1 : ℝ))
  rw [← hμ] at h; simpa using h.symm

private lemma normMeasure_eq_betaPrimeMeasure {valid : Prop} {K : ℝ → ℝ} {a' b' : ℝ}
    (hiff : (valid ∧ IntegrableOn K (Ioi 0)) ↔ 0 < a' ∧ 0 < b')
    (hK : 0 < a' → 0 < b' → ∀ x, 0 < x →
      K x = beta a' b' * TauCeti.Probability.betaPrimePDFReal a' b' x) :
    normMeasure valid K = TauCeti.Probability.betaPrimeMeasure a' b' := by
  by_cases h : 0 < a' ∧ 0 < b'
  · obtain ⟨ha, hb⟩ := h
    let _ := TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure ha hb
    have hμ : TauCeti.Probability.betaPrimeMeasure a' b' =
        volume.withDensity
          fun x ↦ ENNReal.ofReal (TauCeti.Probability.betaPrimePDFReal a' b' x) := by
      rw [TauCeti.Probability.betaPrimeMeasure_eq_withDensity]
      congr 1; exact funext (TauCeti.Probability.betaPrimePDF_eq_ofReal a' b')
    obtain ⟨hint, h1⟩ := integrable_and_integral_one_of_withDensity hμ
      (TauCeti.Probability.measurable_betaPrimePDFReal a' b')
      (TauCeti.Probability.betaPrimePDFReal_nonneg a' b')
    rw [hμ]
    exact normMeasure_eq_of_kernel_eq_const_mul (beta_pos ha hb) (hiff.mpr ⟨ha, hb⟩).1
      (fun x hx ↦ TauCeti.Probability.betaPrimePDFReal_of_nonpos hx.le _ _) hint h1 (hK ha hb)
  · rw [normMeasure_of_not_valid (mt hiff.mp h), TauCeti.Probability.betaPrimeMeasure_of_not_pos h]

/-! ### Generalized Beta Prime distribution `\mathrm{Be}'(\lambda, a, b; p, q)` -/

/-- Unnormalized density kernel of `\mathrm{Be}'(\lambda, a, b; p, q)` on `(0, \infty)`. -/
def genBetaPrimeKernel (lam a b p q x : ℝ) : ℝ :=
  if 0 < x then
    x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) * (1 + q * x⁻¹) ^ (-b + lam / 2)
  else 0
theorem genBetaPrimeKernel_def (lam a b p q : ℝ) : genBetaPrimeKernel lam a b p q = fun x ↦
    if 0 < x then x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) * (1 + q * x⁻¹) ^ (-b + lam / 2)
    else 0 := by rfl
@[simp] theorem genBetaPrimeKernel_of_pos (lam a b p q : ℝ) {x : ℝ} (hx : 0 < x) :
    genBetaPrimeKernel lam a b p q x =
      x ^ (lam - 1) * (1 + p * x) ^ (-a - lam / 2) * (1 + q * x⁻¹) ^ (-b + lam / 2) := by
  unfold genBetaPrimeKernel; exact ite_eq_left hx
@[simp] theorem genBetaPrimeKernel_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    genBetaPrimeKernel lam a b p q x = 0 := by
  unfold genBetaPrimeKernel; exact ite_eq_right (not_lt.mpr hx)
theorem genBetaPrimeKernel_pos (lam a b : ℝ) {p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hx : 0 < x) :
    0 < genBetaPrimeKernel lam a b p q x := by
  rw [genBetaPrimeKernel_of_pos lam a b p q hx]
  have h1 : 0 < 1 + p * x := by positivity
  have h2 : 0 < 1 + q * x⁻¹ := by positivity
  positivity
@[fun_prop] theorem measurable_genBetaPrimeKernel (lam a b p q : ℝ) :
    Measurable (genBetaPrimeKernel lam a b p q) := by
  rw [genBetaPrimeKernel_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

private lemma abs_inv_deriv_mul_genBetaPrimeKernel (lam a b p q : ℝ) {x : ℝ} (hx : 0 < x) :
    (x ^ 2)⁻¹ * genBetaPrimeKernel (-lam) b a q p x⁻¹ = genBetaPrimeKernel lam a b p q x := by
  rw [genBetaPrimeKernel_of_pos (-lam) b a q p (inv_pos.mpr hx),
    genBetaPrimeKernel_of_pos lam a b p q hx, inv_inv]
  have hpow : (x ^ 2)⁻¹ * (x⁻¹) ^ (-lam - 1) = x ^ (lam - 1) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, Real.inv_rpow hx.le,
      ← Real.rpow_neg hx.le, ← Real.rpow_add hx]; congr 1; norm_num; ring
  rw [show -a + (-lam) / 2 = -a - lam / 2 by ring, show -b - (-lam) / 2 = -b + lam / 2 by ring]
  linear_combination (1 + q * x⁻¹) ^ (-b + lam / 2) * (1 + p * x) ^ (-a - lam / 2) * hpow

private lemma integrableOn_genBetaPrimeKernel_Ioo_iff (lam a b : ℝ) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioo 0 1) ↔
      (0 < q ∧ -b < lam / 2) ∨ (q = 0 ∧ 0 < lam) := by
  set ep := -a - lam / 2
  have heq : EqOn (genBetaPrimeKernel lam a b p q)
      (fun x ↦ (1 + p * x) ^ ep * (x ^ (lam - 1) * (1 + q * x⁻¹) ^ (-b + lam / 2))) (Ioo 0 1) :=
    fun x hx ↦ by rw [genBetaPrimeKernel_of_pos lam a b p q hx.1]; ring
  rw [integrableOn_congr_fun heq measurableSet_Ioo]
  exact integrableOn_Ioo_rpow_mul_one_add_inv_iff (by fun_prop)
    (min_rpow_pos (v := 1 + p) (e := ep) zero_lt_one (by linarith))
    (fun x hx ↦ rpow_bounds_of_mem_Icc zero_lt_one (by nlinarith [hx.1]) (by nlinarith [hx.2]))
    hq

/-- Sharp integrability condition for `genBetaPrimeKernel` on `(0, \infty)` when `0 \le p, q`. -/
theorem integrableOn_genBetaPrimeKernel_Ioi_iff (lam a b : ℝ) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 0) ↔
      (0 < p ∧ 0 < q ∧ -b < lam / 2 ∧ lam / 2 < a) ∨
        (0 < p ∧ q = 0 ∧ 0 < lam ∧ lam / 2 < a) ∨
        (p = 0 ∧ 0 < q ∧ -b < lam / 2 ∧ lam < 0) := by
  have hIoi1 : IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 1) ↔
      IntegrableOn (genBetaPrimeKernel (-lam) b a q p) (Ioo 0 1) := by
    rw [← inv_image_Ioo_zero_one, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioo (fun x hx ↦ (hasDerivAt_inv hx.1.ne').hasDerivWithinAt)
      inv_injective.injOn]
    refine integrableOn_congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
    rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx.1)),
      ← abs_inv_deriv_mul_genBetaPrimeKernel (-lam) b a q p hx.1, neg_neg]
  rw [integrableOn_Ioi_iff_Ioo_Ioi, hIoi1, integrableOn_genBetaPrimeKernel_Ioo_iff lam a b hp hq,
    integrableOn_genBetaPrimeKernel_Ioo_iff (-lam) b a hq hp]
  constructor
  · rintro ⟨(⟨hq0, h1⟩ | ⟨rfl, h1⟩), (⟨hp0, h2⟩ | ⟨rfl, h2⟩)⟩
    · exact Or.inl ⟨hp0, hq0, h1, by linarith⟩
    · exact Or.inr (Or.inr ⟨rfl, hq0, h1, by linarith⟩)
    · exact Or.inr (Or.inl ⟨hp0, rfl, h1, by linarith⟩)
    · linarith
  · rintro (⟨hp0, hq0, h1, h2⟩ | ⟨hp0, rfl, h1, h2⟩ | ⟨rfl, hq0, h1, h2⟩)
    · exact ⟨Or.inl ⟨hq0, h1⟩, Or.inl ⟨hp0, by linarith⟩⟩
    · exact ⟨Or.inr ⟨rfl, h1⟩, Or.inl ⟨hp0, by linarith⟩⟩
    · exact ⟨Or.inl ⟨hq0, h1⟩, Or.inr ⟨rfl, by linarith⟩⟩

/-- Real-valued PDF of `\mathrm{Be}'(\lambda, a, b; p, q)`. -/
def genBetaPrimePDFReal (lam a b p q x : ℝ) : ℝ :=
  normPDFReal (0 ≤ p ∧ 0 ≤ q) (genBetaPrimeKernel lam a b p q) x
theorem genBetaPrimePDFReal_def (lam a b p q : ℝ) : genBetaPrimePDFReal lam a b p q =
    {x : ℝ | ((0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 0)) ∧
      0 < x}.indicator
      fun x ↦ genBetaPrimeKernel lam a b p q x /
        ∫ t in Ioi (0 : ℝ), genBetaPrimeKernel lam a b p q t := by
  unfold genBetaPrimePDFReal; exact normPDFReal_def_eq _ _
@[simp] theorem genBetaPrimePDFReal_of_pos {lam a b p q x : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hint : IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 0)) (hx : 0 < x) :
    genBetaPrimePDFReal lam a b p q x =
      genBetaPrimeKernel lam a b p q x / ∫ t in Ioi (0 : ℝ), genBetaPrimeKernel lam a b p q t := by
  unfold genBetaPrimePDFReal; exact normPDFReal_of_pos ⟨hp, hq⟩ hint hx
@[simp] theorem genBetaPrimePDFReal_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    genBetaPrimePDFReal lam a b p q x = 0 := by
  unfold genBetaPrimePDFReal; exact normPDFReal_of_nonpos _ _ hx
@[simp] theorem genBetaPrimePDFReal_of_not_valid {lam a b p q : ℝ}
    (h : ¬ ((0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 0))) (x : ℝ) :
    genBetaPrimePDFReal lam a b p q x = 0 := by
  unfold genBetaPrimePDFReal; exact normPDFReal_of_not_valid h x
theorem genBetaPrimePDFReal_nonneg (lam a b p q x : ℝ) : 0 ≤ genBetaPrimePDFReal lam a b p q x := by
  unfold genBetaPrimePDFReal
  exact normPDFReal_nonneg _ _ (fun ⟨hp, hq⟩ _ hx ↦ genBetaPrimeKernel_pos lam a b hp hq hx) x
@[fun_prop] theorem measurable_genBetaPrimePDFReal (lam a b p q : ℝ) :
    Measurable (genBetaPrimePDFReal lam a b p q) := by
  unfold genBetaPrimePDFReal
  exact normPDFReal_measurable _ _ (measurable_genBetaPrimeKernel _ _ _ _ _)
theorem integrable_genBetaPrimePDFReal (lam a b p q : ℝ) :
    Integrable (genBetaPrimePDFReal lam a b p q) := by
  unfold genBetaPrimePDFReal; exact normPDFReal_integrable _ _
theorem integral_genBetaPrimePDFReal_eq_one {lam a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hint : IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 0)) :
    ∫ x, genBetaPrimePDFReal lam a b p q x = 1 := by
  unfold genBetaPrimePDFReal
  exact normPDFReal_integral_eq_one (fun ⟨hp, hq⟩ _ hx ↦ genBetaPrimeKernel_pos lam a b hp hq hx)
    ⟨hp, hq⟩ hint

/-- `ℝ≥0∞`-valued density of `\mathrm{Be}'(\lambda, a, b; p, q)`. -/
def genBetaPrimePDF (lam a b p q x : ℝ) : ℝ≥0∞ :=
  normPDF (0 ≤ p ∧ 0 ≤ q) (genBetaPrimeKernel lam a b p q) x
theorem genBetaPrimePDF_eq_ofReal (lam a b p q x : ℝ) :
    genBetaPrimePDF lam a b p q x = ENNReal.ofReal (genBetaPrimePDFReal lam a b p q x) := by rfl
@[simp] theorem toReal_genBetaPrimePDF (lam a b p q x : ℝ) :
    (genBetaPrimePDF lam a b p q x).toReal = genBetaPrimePDFReal lam a b p q x := by
  rw [genBetaPrimePDF_eq_ofReal, ENNReal.toReal_ofReal (genBetaPrimePDFReal_nonneg lam a b p q x)]
@[fun_prop] theorem measurable_genBetaPrimePDF (lam a b p q : ℝ) :
    Measurable (genBetaPrimePDF lam a b p q) := by
  unfold genBetaPrimePDF normPDF; exact (measurable_genBetaPrimePDFReal lam a b p q).ennreal_ofReal

/-- Generalized Beta Prime probability measure `\mathrm{Be}'(\lambda, a, b; p, q)` on `ℝ`. -/
def genBetaPrimeMeasure (lam a b p q : ℝ) : Measure ℝ :=
  normMeasure (0 ≤ p ∧ 0 ≤ q) (genBetaPrimeKernel lam a b p q)
theorem genBetaPrimeMeasure_eq_withDensity (lam a b p q : ℝ) :
    genBetaPrimeMeasure lam a b p q = volume.withDensity (genBetaPrimePDF lam a b p q) := by rfl
theorem genBetaPrimeMeasure_eq_withDensity_restrict_Ioi (lam a b p q : ℝ) :
    genBetaPrimeMeasure lam a b p q =
      (volume.restrict (Ioi 0)).withDensity (genBetaPrimePDF lam a b p q) := by
  unfold genBetaPrimeMeasure; exact normMeasure_eq_restrict_Ioi _ _
@[simp] theorem genBetaPrimeMeasure_of_not_valid {lam a b p q : ℝ}
    (h : ¬ ((0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 0))) :
    genBetaPrimeMeasure lam a b p q = 0 := by
  unfold genBetaPrimeMeasure; exact normMeasure_of_not_valid h
instance (lam a b p q : ℝ) : IsFiniteMeasure (genBetaPrimeMeasure lam a b p q) := by
  unfold genBetaPrimeMeasure; exact normMeasure_isFinite _ _
instance (lam a b p q : ℝ) : NullSingletonClass (genBetaPrimeMeasure lam a b p q) := by
  unfold genBetaPrimeMeasure; exact normMeasure_nullSingleton _ _
theorem ae_mem_Ioi_genBetaPrimeMeasure (lam a b p q : ℝ) :
    ∀ᵐ x ∂genBetaPrimeMeasure lam a b p q, x ∈ Ioi 0 := by
  unfold genBetaPrimeMeasure; exact normMeasure_ae_mem_Ioi _ _
theorem isProbabilityMeasure_genBetaPrimeMeasure {lam a b p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hint : IntegrableOn (genBetaPrimeKernel lam a b p q) (Ioi 0)) :
    IsProbabilityMeasure (genBetaPrimeMeasure lam a b p q) := by
  unfold genBetaPrimeMeasure
  exact (normMeasure_isProb_iff _ _ fun ⟨hp, hq⟩ _ hx ↦
    genBetaPrimeKernel_pos lam a b hp hq hx).mpr ⟨⟨hp, hq⟩, hint⟩
@[simp] theorem isProbabilityMeasure_genBetaPrimeMeasure_iff (lam a b p q : ℝ) :
    IsProbabilityMeasure (genBetaPrimeMeasure lam a b p q) ↔
      (0 < p ∧ 0 < q ∧ -b < lam / 2 ∧ lam / 2 < a) ∨
        (0 < p ∧ q = 0 ∧ 0 < lam ∧ lam / 2 < a) ∨
        (p = 0 ∧ 0 < q ∧ -b < lam / 2 ∧ lam < 0) := by
  unfold genBetaPrimeMeasure
  rw [normMeasure_isProb_iff _ _ fun ⟨hp, hq⟩ _ hx ↦ genBetaPrimeKernel_pos lam a b hp hq hx]
  refine ⟨fun ⟨⟨hp, hq⟩, hint⟩ ↦ (integrableOn_genBetaPrimeKernel_Ioi_iff lam a b hp hq).mp hint,
    fun h ↦ ?_⟩
  have hpq : 0 ≤ p ∧ 0 ≤ q := by
    rcases h with ⟨hp, hq, _⟩ | ⟨hp, rfl, _⟩ | ⟨rfl, hq, _⟩ <;> exact ⟨by linarith, by linarith⟩
  exact ⟨hpq, (integrableOn_genBetaPrimeKernel_Ioi_iff lam a b hpq.1 hpq.2).mpr h⟩

/-! ### Kummer Type 2 distribution `\mathrm{K}(\lambda, a, b; p, q)` -/

/-- Unnormalized density kernel of `\mathrm{K}(\lambda, a, b; p, q)` on `(0, \infty)`. -/
def kummerKernel (lam a b p q x : ℝ) : ℝ :=
  if 0 < x then x ^ (lam - 1) * Real.exp (-a * p * x) * (1 + q * x⁻¹) ^ (-b + lam / 2) else 0
theorem kummerKernel_def (lam a b p q : ℝ) : kummerKernel lam a b p q = fun x ↦
    if 0 < x then x ^ (lam - 1) * Real.exp (-a * p * x) * (1 + q * x⁻¹) ^ (-b + lam / 2)
    else 0 := by rfl
@[simp] theorem kummerKernel_of_pos (lam a b p q : ℝ) {x : ℝ} (hx : 0 < x) :
    kummerKernel lam a b p q x =
      x ^ (lam - 1) * Real.exp (-a * p * x) * (1 + q * x⁻¹) ^ (-b + lam / 2) := by
  unfold kummerKernel; exact ite_eq_left hx
@[simp] theorem kummerKernel_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kummerKernel lam a b p q x = 0 := by unfold kummerKernel; exact ite_eq_right (not_lt.mpr hx)
theorem kummerKernel_pos (lam a b p : ℝ) {q x : ℝ} (hq : 0 ≤ q) (hx : 0 < x) :
    0 < kummerKernel lam a b p q x := by
  rw [kummerKernel_of_pos lam a b p q hx]
  have h1 : 0 < 1 + q * x⁻¹ := by positivity
  positivity
@[fun_prop] theorem measurable_kummerKernel (lam a b p q : ℝ) :
    Measurable (kummerKernel lam a b p q) := by
  rw [kummerKernel_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

/-- Sharp integrability condition for `kummerKernel` on `(0, \infty)` when `0 < a`, `0 \le p, q`. -/
theorem integrableOn_kummerKernel_Ioi_iff (lam a b : ℝ) (ha : 0 < a) {p q : ℝ} (hp : 0 ≤ p)
    (hq : 0 ≤ q) :
    IntegrableOn (kummerKernel lam a b p q) (Ioi 0) ↔
      (0 < p ∧ 0 < q ∧ -b < lam / 2) ∨
        (0 < p ∧ q = 0 ∧ 0 < lam) ∨
        (p = 0 ∧ 0 < q ∧ -b < lam / 2 ∧ lam < 0) := by
  have hIoo : IntegrableOn (kummerKernel lam a b p q) (Ioo 0 1) ↔
      (0 < q ∧ -b < lam / 2) ∨ (q = 0 ∧ 0 < lam) := by
    have heq : EqOn (kummerKernel lam a b p q)
        (fun x ↦ Real.exp (-a * p * x) * (x ^ (lam - 1) * (1 + q * x⁻¹) ^ (-b + lam / 2)))
        (Ioo 0 1) := fun x hx ↦ by rw [kummerKernel_of_pos lam a b p q hx.1]; ring
    rw [integrableOn_congr_fun heq measurableSet_Ioo]
    exact integrableOn_Ioo_rpow_mul_one_add_inv_iff (by fun_prop) (c₁ := Real.exp (-(a * p)))
      (c₂ := 1) (Real.exp_pos _)
      (fun x hx ↦ ⟨Real.exp_le_exp.mpr (by nlinarith [hx.2, mul_nonneg ha.le hp]),
        Real.exp_le_one_iff.mpr (by nlinarith [hx.1, mul_nonneg ha.le hp])⟩) hq
  have hIoi1 : IntegrableOn (kummerKernel lam a b p q) (Ioi 1) ↔ 0 < p ∨ (p = 0 ∧ lam < 0) := by
    set eq := -b + lam / 2
    have hiff : IntegrableOn (kummerKernel lam a b p q) (Ioi 1) ↔
        IntegrableOn (fun x : ℝ ↦ x ^ (lam - 1) * Real.exp (-(a * p * x))) (Ioi 1) := by
      refine integrableOn_iff_of_bounds measurableSet_Ioi (measurable_kummerKernel _ _ _ _ _)
        (by fun_prop) (max ((1 : ℝ) ^ eq) ((1 + q) ^ eq))
        (min_rpow_pos (v := 1 + q) (e := eq) zero_lt_one (by linarith)) fun x (hx : 1 < x) ↦ ?_
      have hx0 : 0 < x := zero_lt_one.trans hx
      obtain ⟨hl, hh⟩ := rpow_bounds_of_mem_Icc (e := eq) zero_lt_one
        (le_add_of_nonneg_right (by positivity))
        (show 1 + q * x⁻¹ ≤ 1 + q by nlinarith [hq, inv_le_one_of_one_le₀ hx.le])
      rw [kummerKernel_of_pos lam a b p q hx0, show -a * p * x = -(a * p * x) by ring]
      have h0 : 0 ≤ x ^ (lam - 1) * Real.exp (-(a * p * x)) := by positivity
      exact ⟨h0, (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hl h0),
        (mul_le_mul_of_nonneg_left hh h0).trans_eq (mul_comm _ _)⟩
    rw [hiff]; rcases hp.eq_or_lt with rfl | hppos
    · simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, mul_one,
        integrableOn_Ioi_rpow_iff zero_lt_one]
      refine ⟨fun h ↦ Or.inr ⟨trivial, by linarith⟩, ?_⟩
      rintro (h | ⟨_, h⟩); · exact absurd h (lt_irrefl 0)
      · linarith
    · exact iff_of_true (integrableOn_Ioi_one_rpow_mul_exp_neg (mul_pos ha hppos)) (Or.inl hppos)
  rw [integrableOn_Ioi_iff_Ioo_Ioi, hIoo, hIoi1]
  constructor
  · rintro ⟨(⟨hq0, h1⟩ | ⟨rfl, h1⟩), (hp0 | ⟨rfl, h2⟩)⟩
    · exact Or.inl ⟨hp0, hq0, h1⟩
    · exact Or.inr (Or.inr ⟨rfl, hq0, h1, h2⟩)
    · exact Or.inr (Or.inl ⟨hp0, rfl, h1⟩)
    · exact False.elim (lt_asymm h1 h2)
  · rintro (⟨hp0, hq0, h1⟩ | ⟨hp0, rfl, h1⟩ | ⟨rfl, hq0, h1, h2⟩)
    · exact ⟨Or.inl ⟨hq0, h1⟩, Or.inl hp0⟩
    · exact ⟨Or.inr ⟨rfl, h1⟩, Or.inl hp0⟩
    · exact ⟨Or.inl ⟨hq0, h1⟩, Or.inr ⟨rfl, h2⟩⟩

/-- Real-valued PDF of `\mathrm{K}(\lambda, a, b; p, q)`. -/
def kummerPDFReal (lam a b p q x : ℝ) : ℝ :=
  normPDFReal (0 < a ∧ 0 ≤ p ∧ 0 ≤ q) (kummerKernel lam a b p q) x
theorem kummerPDFReal_def (lam a b p q : ℝ) : kummerPDFReal lam a b p q =
    {x : ℝ | ((0 < a ∧ 0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (kummerKernel lam a b p q) (Ioi 0)) ∧
      0 < x}.indicator
      fun x ↦ kummerKernel lam a b p q x / ∫ t in Ioi (0 : ℝ), kummerKernel lam a b p q t := by
  unfold kummerPDFReal; exact normPDFReal_def_eq _ _
@[simp] theorem kummerPDFReal_of_pos {lam a b p q x : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hint : IntegrableOn (kummerKernel lam a b p q) (Ioi 0)) (hx : 0 < x) :
    kummerPDFReal lam a b p q x =
      kummerKernel lam a b p q x / ∫ t in Ioi (0 : ℝ), kummerKernel lam a b p q t := by
  unfold kummerPDFReal; exact normPDFReal_of_pos ⟨ha, hp, hq⟩ hint hx
@[simp] theorem kummerPDFReal_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kummerPDFReal lam a b p q x = 0 := by unfold kummerPDFReal; exact normPDFReal_of_nonpos _ _ hx
@[simp] theorem kummerPDFReal_of_not_valid {lam a b p q : ℝ}
    (h : ¬ ((0 < a ∧ 0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (kummerKernel lam a b p q) (Ioi 0))) (x : ℝ) :
    kummerPDFReal lam a b p q x = 0 := by unfold kummerPDFReal; exact normPDFReal_of_not_valid h x
theorem kummerPDFReal_nonneg (lam a b p q x : ℝ) : 0 ≤ kummerPDFReal lam a b p q x := by
  unfold kummerPDFReal
  exact normPDFReal_nonneg _ _ (fun ⟨_, _, hq⟩ _ hx ↦ kummerKernel_pos lam a b p hq hx) x
@[fun_prop] theorem measurable_kummerPDFReal (lam a b p q : ℝ) :
    Measurable (kummerPDFReal lam a b p q) := by
  unfold kummerPDFReal; exact normPDFReal_measurable _ _ (measurable_kummerKernel lam a b p q)
theorem integrable_kummerPDFReal (lam a b p q : ℝ) : Integrable (kummerPDFReal lam a b p q) := by
  unfold kummerPDFReal; exact normPDFReal_integrable _ _
theorem integral_kummerPDFReal_eq_one {lam a b p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hint : IntegrableOn (kummerKernel lam a b p q) (Ioi 0)) :
    ∫ x, kummerPDFReal lam a b p q x = 1 := by
  unfold kummerPDFReal
  exact normPDFReal_integral_eq_one (fun ⟨_, _, hq⟩ _ hx ↦ kummerKernel_pos lam a b p hq hx)
    ⟨ha, hp, hq⟩ hint

/-- `ℝ≥0∞`-valued density of `\mathrm{K}(\lambda, a, b; p, q)`. -/
def kummerPDF (lam a b p q x : ℝ) : ℝ≥0∞ :=
  normPDF (0 < a ∧ 0 ≤ p ∧ 0 ≤ q) (kummerKernel lam a b p q) x
theorem kummerPDF_eq_ofReal (lam a b p q x : ℝ) :
    kummerPDF lam a b p q x = ENNReal.ofReal (kummerPDFReal lam a b p q x) := by rfl
@[simp] theorem toReal_kummerPDF (lam a b p q x : ℝ) :
    (kummerPDF lam a b p q x).toReal = kummerPDFReal lam a b p q x := by
  rw [kummerPDF_eq_ofReal, ENNReal.toReal_ofReal (kummerPDFReal_nonneg lam a b p q x)]
@[fun_prop] theorem measurable_kummerPDF (lam a b p q : ℝ) :
    Measurable (kummerPDF lam a b p q) := by
  unfold kummerPDF normPDF; exact (measurable_kummerPDFReal lam a b p q).ennreal_ofReal

/-- Type-2 Kummer probability measure `\mathrm{K}(\lambda, a, b; p, q)` on `ℝ`. -/
def kummerMeasure (lam a b p q : ℝ) : Measure ℝ :=
  normMeasure (0 < a ∧ 0 ≤ p ∧ 0 ≤ q) (kummerKernel lam a b p q)
theorem kummerMeasure_eq_withDensity (lam a b p q : ℝ) :
    kummerMeasure lam a b p q = volume.withDensity (kummerPDF lam a b p q) := by rfl
theorem kummerMeasure_eq_withDensity_restrict_Ioi (lam a b p q : ℝ) :
    kummerMeasure lam a b p q = (volume.restrict (Ioi 0)).withDensity (kummerPDF lam a b p q) := by
  unfold kummerMeasure; exact normMeasure_eq_restrict_Ioi _ _
@[simp] theorem kummerMeasure_of_not_valid {lam a b p q : ℝ}
    (h : ¬ ((0 < a ∧ 0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (kummerKernel lam a b p q) (Ioi 0))) :
    kummerMeasure lam a b p q = 0 := by unfold kummerMeasure; exact normMeasure_of_not_valid h
instance (lam a b p q : ℝ) : IsFiniteMeasure (kummerMeasure lam a b p q) := by
  unfold kummerMeasure; exact normMeasure_isFinite _ _
instance (lam a b p q : ℝ) : NullSingletonClass (kummerMeasure lam a b p q) := by
  unfold kummerMeasure; exact normMeasure_nullSingleton _ _
theorem ae_mem_Ioi_kummerMeasure (lam a b p q : ℝ) :
    ∀ᵐ x ∂kummerMeasure lam a b p q, x ∈ Ioi 0 := by
  unfold kummerMeasure; exact normMeasure_ae_mem_Ioi _ _
theorem isProbabilityMeasure_kummerMeasure {lam a b p q : ℝ} (ha : 0 < a) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hint : IntegrableOn (kummerKernel lam a b p q) (Ioi 0)) :
    IsProbabilityMeasure (kummerMeasure lam a b p q) := by
  unfold kummerMeasure
  exact (normMeasure_isProb_iff _ _ fun ⟨_, _, hq⟩ _ hx ↦
    kummerKernel_pos lam a b p hq hx).mpr ⟨⟨ha, hp, hq⟩, hint⟩
@[simp] theorem isProbabilityMeasure_kummerMeasure_iff (lam a b p q : ℝ) :
    IsProbabilityMeasure (kummerMeasure lam a b p q) ↔
      0 < a ∧ ((0 < p ∧ 0 < q ∧ -b < lam / 2) ∨ (0 < p ∧ q = 0 ∧ 0 < lam) ∨
        (p = 0 ∧ 0 < q ∧ -b < lam / 2 ∧ lam < 0)) := by
  unfold kummerMeasure
  rw [normMeasure_isProb_iff _ _ fun ⟨_, _, hq⟩ _ hx ↦ kummerKernel_pos lam a b p hq hx]
  refine ⟨fun ⟨⟨ha, hp, hq⟩, hint⟩ ↦
      ⟨ha, (integrableOn_kummerKernel_Ioi_iff lam a b ha hp hq).mp hint⟩,
    fun ⟨ha, h⟩ ↦ ?_⟩
  have hpq : 0 ≤ p ∧ 0 ≤ q := by
    rcases h with ⟨hp, hq, _⟩ | ⟨hp, rfl, _⟩ | ⟨rfl, hq, _⟩ <;> exact ⟨by linarith, by linarith⟩
  exact ⟨⟨ha, hpq.1, hpq.2⟩, (integrableOn_kummerKernel_Ioi_iff lam a b ha hpq.1 hpq.2).mpr h⟩

/-! ### Five-parameter GIG distribution `\mathrm{GIG}(\lambda, a, b; p, q)` -/

/-- Unnormalized density kernel of `\mathrm{GIG}(\lambda, a, b; p, q)`, aligned with
`ProbabilityTheory.gigKernel lam (2 * a * p) (2 * b * q)`. -/
def gig5Kernel (lam a b p q x : ℝ) : ℝ :=
  ProbabilityTheory.gigKernel lam (2 * a * p) (2 * b * q) x
theorem gig5Kernel_def (lam a b p q : ℝ) :
    gig5Kernel lam a b p q = ProbabilityTheory.gigKernel lam (2 * a * p) (2 * b * q) := by rfl
theorem gig5Kernel_apply (lam a b p q x : ℝ) :
    gig5Kernel lam a b p q x = ProbabilityTheory.gigKernel lam (2 * a * p) (2 * b * q) x := by rfl
@[simp] theorem gig5Kernel_of_pos (lam a b p q : ℝ) {x : ℝ} (hx : 0 < x) :
    gig5Kernel lam a b p q x = x ^ (lam - 1) * Real.exp (-a * p * x - b * q * x⁻¹) := by
  rw [gig5Kernel_apply, ProbabilityTheory.gigKernel_of_pos lam (2 * a * p) (2 * b * q) hx]
  congr 2; ring
@[simp] theorem gig5Kernel_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gig5Kernel lam a b p q x = 0 := by
  rw [gig5Kernel_apply, ProbabilityTheory.gigKernel_of_nonpos lam (2 * a * p) (2 * b * q) hx]
theorem gig5Kernel_pos (lam a b p q : ℝ) {x : ℝ} (hx : 0 < x) : 0 < gig5Kernel lam a b p q x :=
  ProbabilityTheory.gigKernel_pos lam (2 * a * p) (2 * b * q) hx
@[fun_prop] theorem measurable_gig5Kernel (lam a b p q : ℝ) :
    Measurable (gig5Kernel lam a b p q) := by
  rw [gig5Kernel_def]; exact ProbabilityTheory.measurable_gigKernel lam (2 * a * p) (2 * b * q)

/-- Sharp integrability condition for `gig5Kernel` on `(0, \infty)`. -/
theorem integrableOn_gig5Kernel_Ioi_iff (lam a b p q : ℝ) :
    IntegrableOn (gig5Kernel lam a b p q) (Ioi 0) ↔
      (0 < a * p ∧ 0 < b * q) ∨ (a * p = 0 ∧ 0 < b * q ∧ lam < 0) ∨
        (0 < a * p ∧ b * q = 0 ∧ 0 < lam) := by
  rw [gig5Kernel_def, ProbabilityTheory.integrableOn_gigKernel_Ioi_iff]
  simp only [mul_assoc, mul_pos_iff_of_pos_left (two_pos : (0 : ℝ) < 2),
    mul_eq_zero, two_ne_zero, false_or]

/-- Real-valued PDF of `\mathrm{GIG}(\lambda, a, b; p, q)`. -/
def gig5PDFReal (lam a b p q x : ℝ) : ℝ :=
  normPDFReal (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ q) (gig5Kernel lam a b p q) x
theorem gig5PDFReal_def (lam a b p q : ℝ) : gig5PDFReal lam a b p q =
    {x : ℝ | ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ q) ∧
      IntegrableOn (gig5Kernel lam a b p q) (Ioi 0)) ∧ 0 < x}.indicator
      fun x ↦ gig5Kernel lam a b p q x / ∫ t in Ioi (0 : ℝ), gig5Kernel lam a b p q t := by
  unfold gig5PDFReal; exact normPDFReal_def_eq _ _
@[simp] theorem gig5PDFReal_of_pos {lam a b p q x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hint : IntegrableOn (gig5Kernel lam a b p q) (Ioi 0)) (hx : 0 < x) :
    gig5PDFReal lam a b p q x =
      gig5Kernel lam a b p q x / ∫ t in Ioi (0 : ℝ), gig5Kernel lam a b p q t := by
  unfold gig5PDFReal; exact normPDFReal_of_pos ⟨ha, hb, hp, hq⟩ hint hx
@[simp] theorem gig5PDFReal_of_nonpos (lam a b p q : ℝ) {x : ℝ} (hx : x ≤ 0) :
    gig5PDFReal lam a b p q x = 0 := by unfold gig5PDFReal; exact normPDFReal_of_nonpos _ _ hx
@[simp] theorem gig5PDFReal_of_not_valid {lam a b p q : ℝ}
    (h : ¬ ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (gig5Kernel lam a b p q) (Ioi 0)))
    (x : ℝ) : gig5PDFReal lam a b p q x = 0 := by
  unfold gig5PDFReal; exact normPDFReal_of_not_valid h x
theorem gig5PDFReal_nonneg (lam a b p q x : ℝ) : 0 ≤ gig5PDFReal lam a b p q x := by
  unfold gig5PDFReal; exact normPDFReal_nonneg _ _ (fun _ _ hx ↦ gig5Kernel_pos _ _ _ _ _ hx) x
@[fun_prop] theorem measurable_gig5PDFReal (lam a b p q : ℝ) :
    Measurable (gig5PDFReal lam a b p q) := by
  unfold gig5PDFReal; exact normPDFReal_measurable _ _ (measurable_gig5Kernel lam a b p q)
theorem integrable_gig5PDFReal (lam a b p q : ℝ) : Integrable (gig5PDFReal lam a b p q) := by
  unfold gig5PDFReal; exact normPDFReal_integrable _ _
theorem integral_gig5PDFReal_eq_one {lam a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hint : IntegrableOn (gig5Kernel lam a b p q) (Ioi 0)) :
    ∫ x, gig5PDFReal lam a b p q x = 1 := by
  unfold gig5PDFReal
  exact normPDFReal_integral_eq_one (fun _ _ hx ↦ gig5Kernel_pos _ _ _ _ _ hx) ⟨ha, hb, hp, hq⟩ hint

/-- `ℝ≥0∞`-valued density of `\mathrm{GIG}(\lambda, a, b; p, q)`. -/
def gig5PDF (lam a b p q x : ℝ) : ℝ≥0∞ :=
  normPDF (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ q) (gig5Kernel lam a b p q) x
theorem gig5PDF_eq_ofReal (lam a b p q x : ℝ) :
    gig5PDF lam a b p q x = ENNReal.ofReal (gig5PDFReal lam a b p q x) := by rfl
@[simp] theorem toReal_gig5PDF (lam a b p q x : ℝ) :
    (gig5PDF lam a b p q x).toReal = gig5PDFReal lam a b p q x := by
  rw [gig5PDF_eq_ofReal, ENNReal.toReal_ofReal (gig5PDFReal_nonneg lam a b p q x)]
@[fun_prop] theorem measurable_gig5PDF (lam a b p q : ℝ) : Measurable (gig5PDF lam a b p q) := by
  unfold gig5PDF normPDF; exact (measurable_gig5PDFReal lam a b p q).ennreal_ofReal

/-- Five-parameter GIG probability measure `\mathrm{GIG}(\lambda, a, b; p, q)` on `ℝ`. -/
def gig5Measure (lam a b p q : ℝ) : Measure ℝ :=
  normMeasure (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ q) (gig5Kernel lam a b p q)
theorem gig5Measure_eq_withDensity (lam a b p q : ℝ) :
    gig5Measure lam a b p q = volume.withDensity (gig5PDF lam a b p q) := by rfl
theorem gig5Measure_eq_withDensity_restrict_Ioi (lam a b p q : ℝ) :
    gig5Measure lam a b p q = (volume.restrict (Ioi 0)).withDensity (gig5PDF lam a b p q) := by
  unfold gig5Measure; exact normMeasure_eq_restrict_Ioi _ _
@[simp] theorem gig5Measure_of_not_valid {lam a b p q : ℝ}
    (h : ¬ ((0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ q) ∧ IntegrableOn (gig5Kernel lam a b p q) (Ioi 0))) :
    gig5Measure lam a b p q = 0 := by unfold gig5Measure; exact normMeasure_of_not_valid h
instance (lam a b p q : ℝ) : IsFiniteMeasure (gig5Measure lam a b p q) := by
  unfold gig5Measure; exact normMeasure_isFinite _ _
instance (lam a b p q : ℝ) : NullSingletonClass (gig5Measure lam a b p q) := by
  unfold gig5Measure; exact normMeasure_nullSingleton _ _
theorem ae_mem_Ioi_gig5Measure (lam a b p q : ℝ) : ∀ᵐ x ∂gig5Measure lam a b p q, x ∈ Ioi 0 := by
  unfold gig5Measure; exact normMeasure_ae_mem_Ioi _ _
theorem isProbabilityMeasure_gig5Measure {lam a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hint : IntegrableOn (gig5Kernel lam a b p q) (Ioi 0)) :
    IsProbabilityMeasure (gig5Measure lam a b p q) := by
  unfold gig5Measure
  exact (normMeasure_isProb_iff _ _ fun _ _ hx ↦ gig5Kernel_pos _ _ _ _ _ hx).mpr
    ⟨⟨ha, hb, hp, hq⟩, hint⟩
@[simp] theorem isProbabilityMeasure_gig5Measure_iff (lam a b p q : ℝ) :
    IsProbabilityMeasure (gig5Measure lam a b p q) ↔
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ p ∧ 0 ≤ q ∧ ((0 < a * p ∧ 0 < b * q) ∨
        (a * p = 0 ∧ 0 < b * q ∧ lam < 0) ∨ (0 < a * p ∧ b * q = 0 ∧ 0 < lam)) := by
  unfold gig5Measure
  rw [normMeasure_isProb_iff _ _ fun _ _ hx ↦ gig5Kernel_pos _ _ _ _ _ hx,
    integrableOn_gig5Kernel_Ioi_iff]; simp only [and_assoc]

/-- Three-parameter paper GIG measure `\mathrm{GIG}(\lambda, a, b) = \mathrm{GIG}(\lambda, a, b;
1, 1)` on `ℝ`. -/
def gigPaperMeasure (lam a b : ℝ) : Measure ℝ := gig5Measure lam a b 1 1
theorem gigPaperMeasure_def (lam a b : ℝ) :
    gigPaperMeasure lam a b = gig5Measure lam a b 1 1 := by rfl
instance (lam a b : ℝ) : IsFiniteMeasure (gigPaperMeasure lam a b) := by
  rw [gigPaperMeasure_def]; infer_instance
instance (lam a b : ℝ) : NullSingletonClass (gigPaperMeasure lam a b) := by
  rw [gigPaperMeasure_def]; infer_instance
@[simp] theorem isProbabilityMeasure_gigPaperMeasure_iff (lam a b : ℝ) :
    IsProbabilityMeasure (gigPaperMeasure lam a b) ↔
      0 ≤ a ∧ 0 ≤ b ∧ ((0 < a ∧ 0 < b) ∨ (a = 0 ∧ 0 < b ∧ lam < 0) ∨
        (0 < a ∧ b = 0 ∧ 0 < lam)) := by
  rw [gigPaperMeasure_def, isProbabilityMeasure_gig5Measure_iff]
  simp only [mul_one, zero_le_one, true_and]

theorem gig5Measure_eq_gigMeasure {lam a b p q : ℝ} (ha : 0 < a) (hb : 0 < b) (hp : 0 < p)
    (hq : 0 < q) :
    gig5Measure lam a b p q = ProbabilityTheory.gigMeasure lam (2 * a * p) (2 * b * q) := by
  have hap : 0 < 2 * a * p := by positivity
  have hbq : 0 < 2 * b * q := by positivity
  unfold gig5Measure
  rw [ProbabilityTheory.gigMeasure_eq_withDensity,
    show ProbabilityTheory.gigPDF lam (2 * a * p) (2 * b * q) =
        fun x ↦ ENNReal.ofReal (ProbabilityTheory.gigPDFReal lam (2 * a * p) (2 * b * q) x) from
      funext (ProbabilityTheory.gigPDF_eq_ofReal lam (2 * a * p) (2 * b * q))]
  refine normMeasure_eq_of_kernel_eq_const_mul (ProbabilityTheory.gigNormConst_pos lam hap hbq)
    ⟨ha.le, hb.le, hp.le, hq.le⟩
    (fun x hx ↦ ProbabilityTheory.gigPDFReal_of_nonpos lam (2 * a * p) (2 * b * q) hx.le)
    (ProbabilityTheory.integrable_gigPDFReal lam (2 * a * p) (2 * b * q))
    (ProbabilityTheory.integral_gigPDFReal_eq_one lam hap hbq) fun x hx ↦ ?_
  rw [gig5Kernel_apply, ProbabilityTheory.gigPDFReal_eq_div_of_pos lam hap hbq hx]
  field_simp [(ProbabilityTheory.gigNormConst_pos lam hap hbq).ne']

theorem gigPaperMeasure_eq_gigMeasure {lam a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    gigPaperMeasure lam a b = ProbabilityTheory.gigMeasure lam (2 * a) (2 * b) := by
  rw [gigPaperMeasure_def]
  simpa only [mul_one] using gig5Measure_eq_gigMeasure ha hb zero_lt_one zero_lt_one

theorem gig5Measure_eq_gigPaperMeasure {lam a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    gig5Measure lam a b p q = gigPaperMeasure lam (a * p) (b * q) := by
  rw [gigPaperMeasure_def]; unfold gig5Measure
  exact normMeasure_eq_of_kernel_eq
    ⟨fun _ ↦ ⟨mul_nonneg ha hp, mul_nonneg hb hq, zero_le_one, zero_le_one⟩,
      fun _ ↦ ⟨ha, hb, hp, hq⟩⟩ fun x hx ↦ by simp [hx]

/-! ### Generalized Beta Prime distribution `\mathrm{Be}'_\delta(a, b, c)` -/

/-- Unnormalized density kernel of `\mathrm{Be}'_\delta(a, b, c)` on `(0, \infty)`. -/
def betaPrimeDeltaKernel (a b c delta x : ℝ) : ℝ :=
  if 0 < x then x ^ (a - 1) * (1 + x) ^ (-a - b) * ((1 + delta * x) / (1 + x)) ^ c else 0
theorem betaPrimeDeltaKernel_def (a b c delta : ℝ) : betaPrimeDeltaKernel a b c delta = fun x ↦
    if 0 < x then x ^ (a - 1) * (1 + x) ^ (-a - b) * ((1 + delta * x) / (1 + x)) ^ c
    else 0 := by rfl
@[simp] theorem betaPrimeDeltaKernel_of_pos (a b c delta : ℝ) {x : ℝ} (hx : 0 < x) :
    betaPrimeDeltaKernel a b c delta x =
      x ^ (a - 1) * (1 + x) ^ (-a - b) * ((1 + delta * x) / (1 + x)) ^ c := by
  unfold betaPrimeDeltaKernel; exact ite_eq_left hx
@[simp] theorem betaPrimeDeltaKernel_of_nonpos (a b c delta : ℝ) {x : ℝ} (hx : x ≤ 0) :
    betaPrimeDeltaKernel a b c delta x = 0 := by
  unfold betaPrimeDeltaKernel; exact ite_eq_right (not_lt.mpr hx)
theorem betaPrimeDeltaKernel_pos (a b c : ℝ) {delta x : ℝ} (hd : 0 ≤ delta) (hx : 0 < x) :
    0 < betaPrimeDeltaKernel a b c delta x := by
  rw [betaPrimeDeltaKernel_of_pos a b c delta hx]
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 + delta * x := by positivity
  positivity
@[fun_prop] theorem measurable_betaPrimeDeltaKernel (a b c delta : ℝ) :
    Measurable (betaPrimeDeltaKernel a b c delta) := by
  rw [betaPrimeDeltaKernel_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

private lemma genBetaPrimeKernel_eq_betaPrimeDeltaKernel (lam a b : ℝ) {delta x : ℝ}
    (hd : 0 ≤ delta) (hx : 0 < x) :
    genBetaPrimeKernel lam a b delta 1 x =
      betaPrimeDeltaKernel (b + lam / 2) (a - lam / 2) (-a - lam / 2) delta x := by
  rw [genBetaPrimeKernel_of_pos lam a b delta 1 hx,
    betaPrimeDeltaKernel_of_pos (b + lam / 2) (a - lam / 2) (-a - lam / 2) delta hx]
  have h1x : 0 < 1 + x := by linarith
  have h1dx : 0 < 1 + delta * x := by positivity
  have hq : (1 + 1 * x⁻¹) ^ (-b + lam / 2) = (1 + x) ^ (-b + lam / 2) * x ^ (b - lam / 2) := by
    rw [one_mul, show 1 + x⁻¹ = (1 + x) / x by field_simp [hx.ne']; ring,
      Real.div_rpow h1x.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le]
    congr 2; ring
  have hcd : ((1 + delta * x) / (1 + x)) ^ (-a - lam / 2) =
      (1 + delta * x) ^ (-a - lam / 2) * (1 + x) ^ (a + lam / 2) := by
    rw [Real.div_rpow h1dx.le h1x.le, div_eq_mul_inv, ← Real.rpow_neg h1x.le]; congr 2; ring
  have hxp : x ^ (lam - 1) * x ^ (b - lam / 2) = x ^ (b + lam / 2 - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have h1xp : (1 + x) ^ (-(b + lam / 2) - (a - lam / 2)) * (1 + x) ^ (a + lam / 2) =
      (1 + x) ^ (-b + lam / 2) := by rw [← Real.rpow_add h1x]; congr 1; ring
  rw [hq, hcd]
  linear_combination (1 + x) ^ (-b + lam / 2) * (1 + delta * x) ^ (-a - lam / 2) * hxp -
    x ^ (b + lam / 2 - 1) * (1 + delta * x) ^ (-a - lam / 2) * h1xp

/-- Sharp integrability condition for `betaPrimeDeltaKernel` on `(0, \infty)` when `0 < \delta`. -/
theorem integrableOn_betaPrimeDeltaKernel_Ioi_iff (a b c : ℝ) {delta : ℝ} (hd : 0 < delta) :
    IntegrableOn (betaPrimeDeltaKernel a b c delta) (Ioi 0) ↔ 0 < a ∧ 0 < b := by
  set u := min (1 : ℝ) delta; set v := max (1 : ℝ) delta
  have hu : 0 < u := lt_min zero_lt_one hd
  have hiff : IntegrableOn (betaPrimeDeltaKernel a b c delta) (Ioi 0) ↔
      IntegrableOn (betaPrimeDeltaKernel a b 0 1) (Ioi 0) := by
    refine integrableOn_iff_of_bounds measurableSet_Ioi (measurable_betaPrimeDeltaKernel _ _ _ _)
      (measurable_betaPrimeDeltaKernel _ _ _ _) (max (u ^ c) (v ^ c))
      (min_rpow_pos (v := v) (e := c) hu (hu.trans_le min_le_max)) fun x (hx : 0 < x) ↦ ?_
    have h1x : 0 < 1 + x := by linarith
    obtain ⟨hl, hh⟩ := rpow_bounds_of_mem_Icc (t := (1 + delta * x) / (1 + x)) (v := v) (e := c) hu
      ((le_div_iff₀ h1x).mpr (by nlinarith [min_le_left (1 : ℝ) delta, min_le_right (1 : ℝ) delta]))
      ((div_le_iff₀ h1x).mpr (by nlinarith [le_max_left (1 : ℝ) delta, le_max_right (1 : ℝ) delta]))
    rw [betaPrimeDeltaKernel_of_pos a b c delta hx, betaPrimeDeltaKernel_of_pos a b 0 1 hx,
      Real.rpow_zero, mul_one]
    have h0 : 0 ≤ x ^ (a - 1) * (1 + x) ^ (-a - b) := by positivity
    exact ⟨h0, (mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left hl h0),
      (mul_le_mul_of_nonneg_left hh h0).trans_eq (mul_comm _ _)⟩
  have hbase : IntegrableOn (betaPrimeDeltaKernel a b 0 1) (Ioi 0) ↔
      IntegrableOn (genBetaPrimeKernel (-b) (b / 2) (a + b / 2) 1 1) (Ioi 0) :=
    integrableOn_congr_fun (fun x hx ↦ by
      rw [genBetaPrimeKernel_eq_betaPrimeDeltaKernel (-b) (b / 2) (a + b / 2) zero_le_one hx,
        show a + b / 2 + (-b) / 2 = a by ring, show b / 2 - (-b) / 2 = b by ring,
        show -(b / 2) - (-b) / 2 = 0 by ring]) measurableSet_Ioi
  rw [hiff, hbase, integrableOn_genBetaPrimeKernel_Ioi_iff (-b) (b / 2) (a + b / 2)
    zero_le_one zero_le_one]
  refine ⟨?_, fun ⟨ha, hb⟩ ↦ Or.inl ⟨zero_lt_one, zero_lt_one, by linarith, by linarith⟩⟩
  rintro (⟨_, _, h1, h2⟩ | ⟨_, hq0, _⟩ | ⟨hp0, _⟩)
  · exact ⟨by linarith, by linarith⟩
  · exact absurd hq0 one_ne_zero
  · exact absurd hp0 one_ne_zero

/-- Real-valued PDF of `\mathrm{Be}'_\delta(a, b, c)`. -/
def betaPrimeDeltaPDFReal (a b c delta x : ℝ) : ℝ :=
  normPDFReal (0 < delta) (betaPrimeDeltaKernel a b c delta) x
theorem betaPrimeDeltaPDFReal_def (a b c delta : ℝ) : betaPrimeDeltaPDFReal a b c delta =
    {x : ℝ | (0 < delta ∧ IntegrableOn (betaPrimeDeltaKernel a b c delta) (Ioi 0)) ∧
      0 < x}.indicator
      fun x ↦ betaPrimeDeltaKernel a b c delta x /
        ∫ t in Ioi (0 : ℝ), betaPrimeDeltaKernel a b c delta t := by
  unfold betaPrimeDeltaPDFReal; exact normPDFReal_def_eq _ _
@[simp] theorem betaPrimeDeltaPDFReal_of_pos {a b c delta x : ℝ} (hd : 0 < delta)
    (hint : IntegrableOn (betaPrimeDeltaKernel a b c delta) (Ioi 0)) (hx : 0 < x) :
    betaPrimeDeltaPDFReal a b c delta x =
      betaPrimeDeltaKernel a b c delta x /
        ∫ t in Ioi (0 : ℝ), betaPrimeDeltaKernel a b c delta t := by
  unfold betaPrimeDeltaPDFReal; exact normPDFReal_of_pos hd hint hx
@[simp] theorem betaPrimeDeltaPDFReal_of_nonpos (a b c delta : ℝ) {x : ℝ} (hx : x ≤ 0) :
    betaPrimeDeltaPDFReal a b c delta x = 0 := by
  unfold betaPrimeDeltaPDFReal; exact normPDFReal_of_nonpos _ _ hx
@[simp] theorem betaPrimeDeltaPDFReal_of_not_valid {a b c delta : ℝ}
    (h : ¬ (0 < delta ∧ IntegrableOn (betaPrimeDeltaKernel a b c delta) (Ioi 0))) (x : ℝ) :
    betaPrimeDeltaPDFReal a b c delta x = 0 := by
  unfold betaPrimeDeltaPDFReal; exact normPDFReal_of_not_valid h x
theorem betaPrimeDeltaPDFReal_nonneg (a b c delta x : ℝ) :
    0 ≤ betaPrimeDeltaPDFReal a b c delta x := by
  unfold betaPrimeDeltaPDFReal
  exact normPDFReal_nonneg _ _ (fun hd _ hx ↦ betaPrimeDeltaKernel_pos a b c hd.le hx) x
@[fun_prop] theorem measurable_betaPrimeDeltaPDFReal (a b c delta : ℝ) :
    Measurable (betaPrimeDeltaPDFReal a b c delta) := by
  unfold betaPrimeDeltaPDFReal
  exact normPDFReal_measurable _ _ (measurable_betaPrimeDeltaKernel a b c delta)
theorem integrable_betaPrimeDeltaPDFReal (a b c delta : ℝ) :
    Integrable (betaPrimeDeltaPDFReal a b c delta) := by
  unfold betaPrimeDeltaPDFReal; exact normPDFReal_integrable _ _
theorem integral_betaPrimeDeltaPDFReal_eq_one {a b c delta : ℝ} (hd : 0 < delta)
    (hint : IntegrableOn (betaPrimeDeltaKernel a b c delta) (Ioi 0)) :
    ∫ x, betaPrimeDeltaPDFReal a b c delta x = 1 := by
  unfold betaPrimeDeltaPDFReal
  exact normPDFReal_integral_eq_one (fun hd _ hx ↦ betaPrimeDeltaKernel_pos a b c hd.le hx) hd hint

/-- `ℝ≥0∞`-valued density of `\mathrm{Be}'_\delta(a, b, c)`. -/
def betaPrimeDeltaPDF (a b c delta x : ℝ) : ℝ≥0∞ :=
  normPDF (0 < delta) (betaPrimeDeltaKernel a b c delta) x
theorem betaPrimeDeltaPDF_eq_ofReal (a b c delta x : ℝ) :
    betaPrimeDeltaPDF a b c delta x = ENNReal.ofReal (betaPrimeDeltaPDFReal a b c delta x) := by rfl
@[simp] theorem toReal_betaPrimeDeltaPDF (a b c delta x : ℝ) :
    (betaPrimeDeltaPDF a b c delta x).toReal = betaPrimeDeltaPDFReal a b c delta x := by
  rw [betaPrimeDeltaPDF_eq_ofReal,
    ENNReal.toReal_ofReal (betaPrimeDeltaPDFReal_nonneg a b c delta x)]
@[fun_prop] theorem measurable_betaPrimeDeltaPDF (a b c delta : ℝ) :
    Measurable (betaPrimeDeltaPDF a b c delta) := by
  unfold betaPrimeDeltaPDF normPDF
  exact (measurable_betaPrimeDeltaPDFReal a b c delta).ennreal_ofReal

/-- Generalized Beta Prime probability measure `\mathrm{Be}'_\delta(a, b, c)` on `ℝ`. -/
def betaPrimeDeltaMeasure (a b c delta : ℝ) : Measure ℝ :=
  normMeasure (0 < delta) (betaPrimeDeltaKernel a b c delta)
theorem betaPrimeDeltaMeasure_eq_withDensity (a b c delta : ℝ) :
    betaPrimeDeltaMeasure a b c delta =
      volume.withDensity (betaPrimeDeltaPDF a b c delta) := by rfl
theorem betaPrimeDeltaMeasure_eq_withDensity_restrict_Ioi (a b c delta : ℝ) :
    betaPrimeDeltaMeasure a b c delta =
      (volume.restrict (Ioi 0)).withDensity (betaPrimeDeltaPDF a b c delta) := by
  unfold betaPrimeDeltaMeasure; exact normMeasure_eq_restrict_Ioi _ _
@[simp] theorem betaPrimeDeltaMeasure_of_not_valid {a b c delta : ℝ}
    (h : ¬ (0 < delta ∧ IntegrableOn (betaPrimeDeltaKernel a b c delta) (Ioi 0))) :
    betaPrimeDeltaMeasure a b c delta = 0 := by
  unfold betaPrimeDeltaMeasure; exact normMeasure_of_not_valid h
instance (a b c delta : ℝ) : IsFiniteMeasure (betaPrimeDeltaMeasure a b c delta) := by
  unfold betaPrimeDeltaMeasure; exact normMeasure_isFinite _ _
instance (a b c delta : ℝ) : NullSingletonClass (betaPrimeDeltaMeasure a b c delta) := by
  unfold betaPrimeDeltaMeasure; exact normMeasure_nullSingleton _ _
theorem ae_mem_Ioi_betaPrimeDeltaMeasure (a b c delta : ℝ) :
    ∀ᵐ x ∂betaPrimeDeltaMeasure a b c delta, x ∈ Ioi 0 := by
  unfold betaPrimeDeltaMeasure; exact normMeasure_ae_mem_Ioi _ _
theorem isProbabilityMeasure_betaPrimeDeltaMeasure {a b c delta : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd : 0 < delta) : IsProbabilityMeasure (betaPrimeDeltaMeasure a b c delta) := by
  unfold betaPrimeDeltaMeasure
  exact (normMeasure_isProb_iff _ _ fun hd _ hx ↦ betaPrimeDeltaKernel_pos a b c hd.le hx).mpr
    ⟨hd, (integrableOn_betaPrimeDeltaKernel_Ioi_iff a b c hd).mpr ⟨ha, hb⟩⟩
@[simp] theorem isProbabilityMeasure_betaPrimeDeltaMeasure_iff (a b c delta : ℝ) :
    IsProbabilityMeasure (betaPrimeDeltaMeasure a b c delta) ↔ 0 < delta ∧ 0 < a ∧ 0 < b := by
  unfold betaPrimeDeltaMeasure
  rw [normMeasure_isProb_iff _ _ fun hd _ hx ↦ betaPrimeDeltaKernel_pos a b c hd.le hx]
  exact ⟨fun ⟨hd, hint⟩ ↦ ⟨hd, (integrableOn_betaPrimeDeltaKernel_Ioi_iff a b c hd).mp hint⟩,
    fun ⟨hd, ha, hb⟩ ↦ ⟨hd, (integrableOn_betaPrimeDeltaKernel_Ioi_iff a b c hd).mpr ⟨ha, hb⟩⟩⟩

/-! ### Classical Type-2 Kummer distribution `\mathrm{K}^{(2)}(a, b, c)` -/

/-- Unnormalized density kernel of `\mathrm{K}^{(2)}(a, b, c)` on `(0, \infty)`. -/
def kummerTypeTwoKernel (a b c x : ℝ) : ℝ :=
  if 0 < x then x ^ (a - 1) * (1 + x) ^ (-a - b) * Real.exp (-c * x) else 0
theorem kummerTypeTwoKernel_def (a b c : ℝ) : kummerTypeTwoKernel a b c = fun x ↦
    if 0 < x then x ^ (a - 1) * (1 + x) ^ (-a - b) * Real.exp (-c * x) else 0 := by rfl
@[simp] theorem kummerTypeTwoKernel_of_pos (a b c : ℝ) {x : ℝ} (hx : 0 < x) :
    kummerTypeTwoKernel a b c x = x ^ (a - 1) * (1 + x) ^ (-a - b) * Real.exp (-c * x) := by
  unfold kummerTypeTwoKernel; exact ite_eq_left hx
@[simp] theorem kummerTypeTwoKernel_of_nonpos (a b c : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kummerTypeTwoKernel a b c x = 0 := by
  unfold kummerTypeTwoKernel; exact ite_eq_right (not_lt.mpr hx)
theorem kummerTypeTwoKernel_pos (a b c : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < kummerTypeTwoKernel a b c x := by
  rw [kummerTypeTwoKernel_of_pos a b c hx]
  have h1 : 0 < 1 + x := by linarith
  positivity
@[fun_prop] theorem measurable_kummerTypeTwoKernel (a b c : ℝ) :
    Measurable (kummerTypeTwoKernel a b c) := by
  rw [kummerTypeTwoKernel_def]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (by fun_prop) measurable_const

private lemma kummerKernel_eq_kummerTypeTwoKernel (lam a b p : ℝ) {x : ℝ} (hx : 0 < x) :
    kummerKernel lam a b p 1 x = kummerTypeTwoKernel (b + lam / 2) (-lam) (a * p) x := by
  rw [kummerKernel_of_pos lam a b p 1 hx,
    kummerTypeTwoKernel_of_pos (b + lam / 2) (-lam) (a * p) hx]
  have h1x : 0 < 1 + x := by linarith
  have hq : (1 + 1 * x⁻¹) ^ (-b + lam / 2) = (1 + x) ^ (-b + lam / 2) * x ^ (b - lam / 2) := by
    rw [one_mul, show 1 + x⁻¹ = (1 + x) / x by field_simp [hx.ne']; ring,
      Real.div_rpow h1x.le hx.le, div_eq_mul_inv, ← Real.rpow_neg hx.le]; congr 2; ring
  have hxp : x ^ (lam - 1) * x ^ (b - lam / 2) = x ^ (b + lam / 2 - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [hq, show -(b + lam / 2) - -lam = -b + lam / 2 by ring, show -(a * p) * x = -a * p * x by ring]
  linear_combination (1 + x) ^ (-b + lam / 2) * Real.exp (-a * p * x) * hxp

private lemma not_integrableOn_kummerTypeTwoKernel_of_neg {a b c : ℝ} (hc : c < 0) :
    ¬ IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0) := by
  intro hint; set d := -c; have hd : 0 < d := neg_pos.mpr hc
  set e := -a - b; set C₀ := min (1 : ℝ) ((2 : ℝ) ^ e); set r := -(b + 1)
  have hC₀ : 0 < C₀ := lt_min zero_lt_one (Real.rpow_pos_of_pos two_pos e)
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((_root_.tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (-r) d hd).eventually (eventually_le_nhds zero_lt_one))
  set M := max (1 : ℝ) R
  have hconst : IntegrableOn (fun _ : ℝ ↦ C₀) (Ioi M) := by
    refine (hint.mono_set (Ioi_subset_Ioi
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 R)).le)).mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : M < x)
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left 1 R) hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hlow : C₀ * x ^ e ≤ (1 + x) ^ e := by
      rcases le_or_gt 0 e with he | he
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
          (by simpa only [one_mul] using Real.rpow_le_rpow hx0.le (by linarith) he)
      · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans
          (by rw [← Real.mul_rpow zero_le_two hx0.le]
              exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) he.le)
    have hexp : 1 ≤ x ^ r * Real.exp (d * x) := by
      have h1 := (one_le_inv₀ (by positivity : 0 < x ^ (-r) * Real.exp (-(d * x)))).mpr
        (by simpa [neg_mul] using hR x (le_trans (le_max_right 1 R) hx.le))
      rwa [mul_inv, Real.exp_neg, inv_inv, ← Real.rpow_neg hx0.le, neg_neg] at h1
    have hmul : x ^ (a - 1) * x ^ e = x ^ r := by
      rw [← Real.rpow_add hx0]; congr 1; simp only [e, r]; ring
    rw [Real.norm_of_nonneg hC₀.le, kummerTypeTwoKernel_of_pos a b c hx0,
      show -c * x = d * x by simp only [d]]
    calc C₀ ≤ C₀ * (x ^ r * Real.exp (d * x)) := le_mul_of_one_le_right hC₀.le hexp
      _ = x ^ (a - 1) * (C₀ * x ^ e) * Real.exp (d * x) := by rw [← hmul]; ring
      _ ≤ x ^ (a - 1) * (1 + x) ^ e * Real.exp (d * x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlow (by positivity))
          (Real.exp_pos _).le
  simpa using ((integrableOn_const_iff).mp hconst).resolve_left (by simp [hC₀.ne'])

/-- Sharp integrability condition for `kummerTypeTwoKernel` on `(0, \infty)`. -/
theorem integrableOn_kummerTypeTwoKernel_Ioi_iff (a b c : ℝ) :
    IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0) ↔
      (0 < a ∧ 0 < c) ∨ (0 < a ∧ 0 < b ∧ c = 0) := by
  have heq : EqOn (kummerTypeTwoKernel a b c) (kummerKernel (-b) 1 (a + b / 2) c 1) (Ioi 0) :=
    fun x hx ↦ by
      rw [kummerKernel_eq_kummerTypeTwoKernel (-b) 1 (a + b / 2) c hx,
        show a + b / 2 + (-b) / 2 = a by ring, neg_neg, one_mul]
  constructor
  · intro hint
    have hc0 : 0 ≤ c :=
      not_lt.mp fun hc ↦ not_integrableOn_kummerTypeTwoKernel_of_neg hc hint
    rw [integrableOn_congr_fun heq measurableSet_Ioi,
      integrableOn_kummerKernel_Ioi_iff (-b) 1 (a + b / 2) zero_lt_one hc0 zero_le_one] at hint
    rcases hint with ⟨hcpos, _, h⟩ | ⟨_, h1, _⟩ | ⟨rfl, _, h1, h2⟩
    · exact Or.inl ⟨by linarith, hcpos⟩
    · exact absurd h1 one_ne_zero
    · exact Or.inr ⟨by linarith, by linarith, rfl⟩
  · rintro (⟨ha, hc⟩ | ⟨ha, hb, rfl⟩)
    · rw [integrableOn_congr_fun heq measurableSet_Ioi,
        integrableOn_kummerKernel_Ioi_iff (-b) 1 (a + b / 2) zero_lt_one hc.le zero_le_one]
      exact Or.inl ⟨hc, zero_lt_one, by linarith⟩
    · rw [integrableOn_congr_fun heq measurableSet_Ioi,
        integrableOn_kummerKernel_Ioi_iff (-b) 1 (a + b / 2) zero_lt_one le_rfl zero_le_one]
      exact Or.inr (Or.inr ⟨rfl, zero_lt_one, by linarith, by linarith⟩)

theorem integrableOn_kummerTypeTwoKernel_Ioi {a c : ℝ} (b : ℝ) (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0) :=
  (integrableOn_kummerTypeTwoKernel_Ioi_iff a b c).mpr (Or.inl ⟨ha, hc⟩)

/-- Real-valued PDF of `\mathrm{K}^{(2)}(a, b, c)`. -/
def kummerTypeTwoPDFReal (a b c x : ℝ) : ℝ :=
  normPDFReal True (kummerTypeTwoKernel a b c) x
theorem kummerTypeTwoPDFReal_def (a b c : ℝ) : kummerTypeTwoPDFReal a b c =
    {x : ℝ | IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0) ∧ 0 < x}.indicator
      fun x ↦ kummerTypeTwoKernel a b c x /
        ∫ t in Ioi (0 : ℝ), kummerTypeTwoKernel a b c t := by
  unfold kummerTypeTwoPDFReal; rw [normPDFReal_def_eq]; simp only [true_and]
@[simp] theorem kummerTypeTwoPDFReal_of_pos {a b c x : ℝ}
    (hint : IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0)) (hx : 0 < x) :
    kummerTypeTwoPDFReal a b c x =
      kummerTypeTwoKernel a b c x / ∫ t in Ioi (0 : ℝ), kummerTypeTwoKernel a b c t := by
  unfold kummerTypeTwoPDFReal; exact normPDFReal_of_pos trivial hint hx
@[simp] theorem kummerTypeTwoPDFReal_of_nonpos (a b c : ℝ) {x : ℝ} (hx : x ≤ 0) :
    kummerTypeTwoPDFReal a b c x = 0 := by
  unfold kummerTypeTwoPDFReal; exact normPDFReal_of_nonpos _ _ hx
@[simp] theorem kummerTypeTwoPDFReal_of_not_valid {a b c : ℝ}
    (h : ¬ IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0)) (x : ℝ) :
    kummerTypeTwoPDFReal a b c x = 0 := by
  unfold kummerTypeTwoPDFReal; exact normPDFReal_of_not_valid (fun h' ↦ h h'.2) x
theorem kummerTypeTwoPDFReal_nonneg (a b c x : ℝ) : 0 ≤ kummerTypeTwoPDFReal a b c x := by
  unfold kummerTypeTwoPDFReal
  exact normPDFReal_nonneg _ _ (fun _ _ hx ↦ kummerTypeTwoKernel_pos a b c hx) x
@[fun_prop] theorem measurable_kummerTypeTwoPDFReal (a b c : ℝ) :
    Measurable (kummerTypeTwoPDFReal a b c) := by
  unfold kummerTypeTwoPDFReal
  exact normPDFReal_measurable _ _ (measurable_kummerTypeTwoKernel a b c)
theorem integrable_kummerTypeTwoPDFReal (a b c : ℝ) : Integrable (kummerTypeTwoPDFReal a b c) := by
  unfold kummerTypeTwoPDFReal; exact normPDFReal_integrable _ _
theorem integral_kummerTypeTwoPDFReal_eq_one {a b c : ℝ}
    (hint : IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0)) :
    ∫ x, kummerTypeTwoPDFReal a b c x = 1 := by
  unfold kummerTypeTwoPDFReal
  exact normPDFReal_integral_eq_one (fun _ _ hx ↦ kummerTypeTwoKernel_pos a b c hx) trivial hint

/-- `ℝ≥0∞`-valued density of `\mathrm{K}^{(2)}(a, b, c)`. -/
def kummerTypeTwoPDF (a b c x : ℝ) : ℝ≥0∞ := normPDF True (kummerTypeTwoKernel a b c) x
theorem kummerTypeTwoPDF_eq_ofReal (a b c x : ℝ) :
    kummerTypeTwoPDF a b c x = ENNReal.ofReal (kummerTypeTwoPDFReal a b c x) := by rfl
@[simp] theorem toReal_kummerTypeTwoPDF (a b c x : ℝ) :
    (kummerTypeTwoPDF a b c x).toReal = kummerTypeTwoPDFReal a b c x := by
  rw [kummerTypeTwoPDF_eq_ofReal, ENNReal.toReal_ofReal (kummerTypeTwoPDFReal_nonneg a b c x)]
@[fun_prop] theorem measurable_kummerTypeTwoPDF (a b c : ℝ) :
    Measurable (kummerTypeTwoPDF a b c) := by
  unfold kummerTypeTwoPDF normPDF; exact (measurable_kummerTypeTwoPDFReal a b c).ennreal_ofReal

/-- Classical Type-2 Kummer probability measure `\mathrm{K}^{(2)}(a, b, c)` on `ℝ`. -/
def kummerTypeTwoMeasure (a b c : ℝ) : Measure ℝ := normMeasure True (kummerTypeTwoKernel a b c)
theorem kummerTypeTwoMeasure_eq_withDensity (a b c : ℝ) :
    kummerTypeTwoMeasure a b c = volume.withDensity (kummerTypeTwoPDF a b c) := by rfl
theorem kummerTypeTwoMeasure_eq_withDensity_restrict_Ioi (a b c : ℝ) :
    kummerTypeTwoMeasure a b c =
      (volume.restrict (Ioi 0)).withDensity (kummerTypeTwoPDF a b c) := by
  unfold kummerTypeTwoMeasure; exact normMeasure_eq_restrict_Ioi _ _
@[simp] theorem kummerTypeTwoMeasure_of_not_valid {a b c : ℝ}
    (h : ¬ IntegrableOn (kummerTypeTwoKernel a b c) (Ioi 0)) :
    kummerTypeTwoMeasure a b c = 0 := by
  unfold kummerTypeTwoMeasure; exact normMeasure_of_not_valid (fun h' ↦ h h'.2)
instance (a b c : ℝ) : IsFiniteMeasure (kummerTypeTwoMeasure a b c) := by
  unfold kummerTypeTwoMeasure; exact normMeasure_isFinite _ _
instance (a b c : ℝ) : NullSingletonClass (kummerTypeTwoMeasure a b c) := by
  unfold kummerTypeTwoMeasure; exact normMeasure_nullSingleton _ _
theorem ae_mem_Ioi_kummerTypeTwoMeasure (a b c : ℝ) :
    ∀ᵐ x ∂kummerTypeTwoMeasure a b c, x ∈ Ioi 0 := by
  unfold kummerTypeTwoMeasure; exact normMeasure_ae_mem_Ioi _ _
theorem isProbabilityMeasure_kummerTypeTwoMeasure {a c : ℝ} (b : ℝ) (ha : 0 < a) (hc : 0 < c) :
    IsProbabilityMeasure (kummerTypeTwoMeasure a b c) := by
  unfold kummerTypeTwoMeasure
  exact (normMeasure_isProb_iff _ _ fun _ _ hx ↦ kummerTypeTwoKernel_pos a b c hx).mpr
    ⟨trivial, integrableOn_kummerTypeTwoKernel_Ioi b ha hc⟩
@[simp] theorem isProbabilityMeasure_kummerTypeTwoMeasure_iff (a b c : ℝ) :
    IsProbabilityMeasure (kummerTypeTwoMeasure a b c) ↔
      (0 < a ∧ 0 < c) ∨ (0 < a ∧ 0 < b ∧ c = 0) := by
  unfold kummerTypeTwoMeasure
  rw [normMeasure_isProb_iff _ _ fun _ _ hx ↦ kummerTypeTwoKernel_pos a b c hx,
    true_and, integrableOn_kummerTypeTwoKernel_Ioi_iff]

/-! ### Special-case identifications (`subsec:notation`) -/

theorem genBetaPrimeMeasure_eq_betaPrimeDeltaMeasure {lam a b delta : ℝ} (hd : 0 < delta) :
    genBetaPrimeMeasure lam a b delta 1 =
      betaPrimeDeltaMeasure (b + lam / 2) (a - lam / 2) (-a - lam / 2) delta := by
  unfold genBetaPrimeMeasure betaPrimeDeltaMeasure
  exact normMeasure_eq_of_kernel_eq ⟨fun _ ↦ hd, fun _ ↦ ⟨hd.le, zero_le_one⟩⟩
    fun x hx ↦ genBetaPrimeKernel_eq_betaPrimeDeltaKernel lam a b hd.le hx

theorem genBetaPrimeMeasure_one_zero (lam a b : ℝ) :
    genBetaPrimeMeasure lam a b 1 0 = TauCeti.Probability.betaPrimeMeasure lam (a - lam / 2) := by
  unfold genBetaPrimeMeasure
  refine normMeasure_eq_betaPrimeMeasure ?_ fun hlam ha x hx ↦ ?_
  · rw [integrableOn_genBetaPrimeKernel_Ioi_iff lam a b zero_le_one le_rfl]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨⟨zero_le_one, le_rfl⟩,
      Or.inr (Or.inl ⟨zero_lt_one, rfl, h1, sub_pos.mp h2⟩)⟩⟩
    rcases h with ⟨_, h0, _⟩ | ⟨_, _, h1, h2⟩ | ⟨h0, _⟩
    · exact absurd h0 (lt_irrefl 0)
    · exact ⟨h1, sub_pos.mpr h2⟩
    · exact absurd h0 one_ne_zero
  · rw [genBetaPrimeKernel_of_pos lam a b 1 0 hx, one_mul, zero_mul, add_zero, Real.one_rpow,
      mul_one, TauCeti.Probability.betaPrimePDFReal_of_pos hlam ha hx,
      show -lam - (a - lam / 2) = -a - lam / 2 by ring,
      mul_div_cancel₀ _ (beta_pos hlam ha).ne']

theorem genBetaPrimeMeasure_zero_one (lam a b : ℝ) :
    genBetaPrimeMeasure lam a b 0 1 =
      TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam) := by
  unfold genBetaPrimeMeasure
  refine normMeasure_eq_betaPrimeMeasure ?_ fun ha hb x hx ↦ ?_
  · rw [integrableOn_genBetaPrimeKernel_Ioi_iff lam a b le_rfl zero_le_one]
    refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨⟨le_rfl, zero_le_one⟩,
      Or.inr (Or.inr ⟨rfl, zero_lt_one, by linarith, by linarith⟩)⟩⟩
    rcases h with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h1, h2⟩
    · exact absurd h0 (lt_irrefl 0)
    · exact absurd h0 (lt_irrefl 0)
    · exact ⟨by linarith, by linarith⟩
  · have h1x : 0 < 1 + x := by linarith
    rw [genBetaPrimeKernel_of_pos lam a b 0 1 hx, zero_mul, add_zero, Real.one_rpow, mul_one,
      one_mul, TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hx,
      show 1 + x⁻¹ = (1 + x) / x by field_simp [hx.ne']; ring, Real.div_rpow h1x.le hx.le,
      div_eq_mul_inv, ← Real.rpow_neg hx.le, mul_comm ((1 + x) ^ (-b + lam / 2)),
      ← mul_assoc, ← Real.rpow_add hx,
      show lam - 1 + -(-b + lam / 2) = b + lam / 2 - 1 by ring,
      show -b + lam / 2 = -(b + lam / 2) - -lam by ring,
      mul_div_cancel₀ _ (beta_pos ha hb).ne']

theorem kummerMeasure_zero_one {lam a b : ℝ} (ha : 0 < a) :
    kummerMeasure lam a b 0 1 = TauCeti.Probability.betaPrimeMeasure (b + lam / 2) (-lam) := by
  rw [← genBetaPrimeMeasure_zero_one lam a b]
  unfold kummerMeasure genBetaPrimeMeasure
  exact normMeasure_eq_of_kernel_eq
    ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨ha, le_rfl, zero_le_one⟩⟩ fun x hx ↦ by simp [hx]

theorem betaPrimeDeltaMeasure_one (a b c : ℝ) :
    betaPrimeDeltaMeasure a b c 1 = TauCeti.Probability.betaPrimeMeasure a b := by
  unfold betaPrimeDeltaMeasure
  refine normMeasure_eq_betaPrimeMeasure ?_ fun ha hb x hx ↦ ?_
  · rw [integrableOn_betaPrimeDeltaKernel_Ioi_iff a b c zero_lt_one]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨zero_lt_one, h⟩⟩
  · have h1x : 0 < 1 + x := by linarith
    rw [betaPrimeDeltaKernel_of_pos a b c 1 hx, one_mul, div_self h1x.ne', Real.one_rpow,
      mul_one, TauCeti.Probability.betaPrimePDFReal_of_pos ha hb hx,
      mul_div_cancel₀ _ (beta_pos ha hb).ne']

theorem kummerMeasure_eq_kummerTypeTwoMeasure {lam a b p : ℝ} (ha : 0 < a) (hp : 0 ≤ p) :
    kummerMeasure lam a b p 1 = kummerTypeTwoMeasure (b + lam / 2) (-lam) (a * p) := by
  unfold kummerMeasure kummerTypeTwoMeasure
  exact normMeasure_eq_of_kernel_eq ⟨fun _ ↦ trivial, fun _ ↦ ⟨ha, hp, zero_le_one⟩⟩
    fun x hx ↦ kummerKernel_eq_kummerTypeTwoKernel lam a b p hx

theorem kummerMeasure_p_zero {lam a : ℝ} (b : ℝ) {p : ℝ} (hlam : 0 < lam) (ha : 0 < a)
    (hp : 0 < p) : kummerMeasure lam a b p 0 = ProbabilityTheory.gammaMeasure lam (a * p) := by
  have hr : 0 < a * p := mul_pos ha hp
  have h1 : ∫ x, ProbabilityTheory.gammaPDFReal lam (a * p) x = 1 := by
    let _ := ProbabilityTheory.isProbabilityMeasure_gammaMeasure hlam hr
    simpa using (TauCeti.Probability.integral_gammaMeasure_eq hlam hr (fun _ ↦ (1 : ℝ))).symm
  unfold kummerMeasure
  rw [ProbabilityTheory.gammaMeasure,
    show ProbabilityTheory.gammaPDF lam (a * p) =
      fun x ↦ ENNReal.ofReal (ProbabilityTheory.gammaPDFReal lam (a * p) x) from rfl]
  refine normMeasure_eq_of_kernel_eq_const_mul
    (div_pos (Real.Gamma_pos_of_pos hlam) (Real.rpow_pos_of_pos hr lam)) ⟨ha, hp.le, le_rfl⟩
    (fun x hx ↦ by rw [ProbabilityTheory.gammaPDFReal, ite_eq_right hx.not_ge])
    (TauCeti.Probability.integrable_gammaPDFReal hlam hr) h1 fun x hx ↦ ?_
  rw [kummerKernel_of_pos lam a b p 0 hx, zero_mul, add_zero, Real.one_rpow, mul_one,
    TauCeti.Probability.gammaPDFReal_of_nonneg hx.le, show -a * p * x = -(a * p * x) by ring]
  field_simp [(Real.rpow_pos_of_pos hr lam).ne', (Real.Gamma_pos_of_pos hlam).ne']

theorem gig5Measure_p_zero {lam a b p : ℝ} (hlam : 0 < lam) (ha : 0 < a) (hb : 0 ≤ b)
    (hp : 0 < p) : gig5Measure lam a b p 0 = ProbabilityTheory.gammaMeasure lam (a * p) := by
  rw [← kummerMeasure_p_zero b hlam ha hp]; unfold gig5Measure kummerMeasure
  exact normMeasure_eq_of_kernel_eq
    ⟨fun _ ↦ ⟨ha, hp.le, le_rfl⟩, fun _ ↦ ⟨ha.le, hb, hp.le, le_rfl⟩⟩ fun x hx ↦ by simp [hx]

theorem gig5Measure_zero_q {lam a b q : ℝ} (hlam : lam < 0) (ha : 0 ≤ a) (hb : 0 < b)
    (hq : 0 < q) :
    gig5Measure lam a b 0 q = TauCeti.Probability.inverseGammaMeasure (-lam) (b * q) := by
  have ha' : 0 < -lam := neg_pos.mpr hlam; have hr : 0 < b * q := mul_pos hb hq
  let _ := TauCeti.Probability.isProbabilityMeasure_inverseGammaMeasure ha' hr
  have hμ : TauCeti.Probability.inverseGammaMeasure (-lam) (b * q) = volume.withDensity
      fun x ↦ ENNReal.ofReal (TauCeti.Probability.inverseGammaPDFReal (-lam) (b * q) x) := by
    rw [TauCeti.Probability.inverseGammaMeasure_eq_withDensity]
    congr 1; exact funext (TauCeti.Probability.inverseGammaPDF_eq_ofReal (-lam) (b * q))
  obtain ⟨hint, h1⟩ := integrable_and_integral_one_of_withDensity hμ
    (TauCeti.Probability.measurable_inverseGammaPDFReal (-lam) (b * q))
    (TauCeti.Probability.inverseGammaPDFReal_nonneg (-lam) (b * q))
  unfold gig5Measure; rw [hμ]
  refine normMeasure_eq_of_kernel_eq_const_mul
    (div_pos (Real.Gamma_pos_of_pos ha') (Real.rpow_pos_of_pos hr (-lam)))
    ⟨ha, hb.le, le_rfl, hq.le⟩
    (fun x hx ↦ TauCeti.Probability.inverseGammaPDFReal_of_nonpos hx.le _ _) hint h1 fun x hx ↦ ?_
  rw [gig5Kernel_of_pos lam a b 0 q hx, TauCeti.Probability.inverseGammaPDFReal_of_pos ha' hr hx,
    mul_zero, zero_mul, zero_sub, show -(-lam) - 1 = lam - 1 by ring,
    show -(b * q) / x = -(b * q * x⁻¹) by ring]
  field_simp [(Real.rpow_pos_of_pos hr (-lam)).ne', (Real.Gamma_pos_of_pos ha').ne']

theorem betaPrimeMeasure_eq_map_oddsMap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (ProbabilityTheory.betaMeasure a b).map oddsMap = TauCeti.Probability.betaPrimeMeasure a b := by
  rw [TauCeti.Probability.betaPrimeMeasure_eq_map ha hb]
  congr 1; ext u; rw [TauCeti.Probability.fisherSnedecorMap_def, oddsMap_apply]; norm_num

/-! ### Scaling, inversion (`lem:trans`), and parameter scale invariance -/

theorem map_scaleMap_genBetaPrimeMeasure (lam a b p q : ℝ) {α : ℝ} (hα : 0 < α) :
    (genBetaPrimeMeasure lam a b p q).map (scaleMap α) =
      genBetaPrimeMeasure lam a b (p / α) (α * q) := by
  unfold genBetaPrimeMeasure
  refine normMeasure_map_scaleMap hα (Real.rpow_pos_of_pos hα (lam - 1))
    (fun h _ hx ↦ genBetaPrimeKernel_pos lam a b h.1 h.2 hx)
    ⟨fun ⟨hp, hq⟩ ↦ ⟨div_nonneg hp hα.le, mul_nonneg hα.le hq⟩,
      fun ⟨hp, hq⟩ ↦ ⟨by simpa using (le_div_iff₀ hα).mp hp, nonneg_of_mul_nonneg_right hq hα⟩⟩
    fun x hx ↦ ?_
  rw [genBetaPrimeKernel_of_pos lam a b (p / α) (α * q) (mul_pos hα hx),
    genBetaPrimeKernel_of_pos lam a b p q hx, Real.mul_rpow hα.le hx.le,
    show (p / α) * (α * x) = p * x by field_simp [hα.ne'],
    show (α * q) * (α * x)⁻¹ = q * x⁻¹ by field_simp [hα.ne', hx.ne']]; ring

theorem map_invMap_genBetaPrimeMeasure (lam a b p q : ℝ) :
    (genBetaPrimeMeasure lam a b p q).map invMap = genBetaPrimeMeasure (-lam) b a q p := by
  unfold genBetaPrimeMeasure
  exact normMeasure_map_invMap (fun h _ hx ↦ genBetaPrimeKernel_pos lam a b h.1 h.2 hx)
    ⟨fun ⟨hp, hq⟩ ↦ ⟨hq, hp⟩, fun ⟨hq, hp⟩ ↦ ⟨hp, hq⟩⟩
    fun x hx ↦ abs_inv_deriv_mul_genBetaPrimeKernel lam a b p q hx

theorem map_scaleMap_kummerMeasure (lam a b p q : ℝ) {α : ℝ} (hα : 0 < α) :
    (kummerMeasure lam a b p q).map (scaleMap α) = kummerMeasure lam a b (p / α) (α * q) := by
  unfold kummerMeasure
  refine normMeasure_map_scaleMap hα (Real.rpow_pos_of_pos hα (lam - 1))
    (fun h _ hx ↦ kummerKernel_pos lam a b p h.2.2 hx)
    ⟨fun ⟨ha, hp, hq⟩ ↦ ⟨ha, div_nonneg hp hα.le, mul_nonneg hα.le hq⟩,
      fun ⟨ha, hp, hq⟩ ↦ ⟨ha, by simpa using (le_div_iff₀ hα).mp hp,
        nonneg_of_mul_nonneg_right hq hα⟩⟩ fun x hx ↦ ?_
  rw [kummerKernel_of_pos lam a b (p / α) (α * q) (mul_pos hα hx),
    kummerKernel_of_pos lam a b p q hx, Real.mul_rpow hα.le hx.le,
    show -a * (p / α) * (α * x) = -a * p * x by field_simp [hα.ne'],
    show (α * q) * (α * x)⁻¹ = q * x⁻¹ by field_simp [hα.ne', hx.ne']]; ring

theorem map_scaleMap_gig5Measure (lam a b p q : ℝ) {α : ℝ} (hα : 0 < α) :
    (gig5Measure lam a b p q).map (scaleMap α) = gig5Measure lam a b (p / α) (α * q) := by
  unfold gig5Measure
  refine normMeasure_map_scaleMap hα (Real.rpow_pos_of_pos hα (lam - 1))
    (fun _ _ hx ↦ gig5Kernel_pos _ _ _ _ _ hx)
    ⟨fun ⟨ha, hb, hp, hq⟩ ↦ ⟨ha, hb, div_nonneg hp hα.le, mul_nonneg hα.le hq⟩,
      fun ⟨ha, hb, hp, hq⟩ ↦ ⟨ha, hb, by simpa using (le_div_iff₀ hα).mp hp,
        nonneg_of_mul_nonneg_right hq hα⟩⟩ fun x hx ↦ ?_
  rw [gig5Kernel_of_pos lam a b (p / α) (α * q) (mul_pos hα hx),
    gig5Kernel_of_pos lam a b p q hx, Real.mul_rpow hα.le hx.le,
    show -a * (p / α) * (α * x) - b * (α * q) * (α * x)⁻¹ = -a * p * x - b * q * x⁻¹ by
      field_simp [hα.ne', hx.ne']]; ring

theorem map_invMap_gig5Measure (lam a b p q : ℝ) :
    (gig5Measure lam a b p q).map invMap = gig5Measure (-lam) b a q p := by
  unfold gig5Measure
  refine normMeasure_map_invMap (fun _ _ hx ↦ gig5Kernel_pos _ _ _ _ _ hx)
    ⟨fun ⟨ha, hb, hp, hq⟩ ↦ ⟨hb, ha, hq, hp⟩, fun ⟨hb, ha, hq, hp⟩ ↦ ⟨ha, hb, hp, hq⟩⟩
    fun x hx ↦ ?_
  rw [gig5Kernel_of_pos (-lam) b a q p (inv_pos.mpr hx), gig5Kernel_of_pos lam a b p q hx,
    inv_inv, ← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, Real.inv_rpow hx.le,
    ← Real.rpow_neg hx.le, ← mul_assoc, ← Real.rpow_add hx]
  congr 1; · congr 1; norm_num; ring
  · congr 1; ring

theorem kummerMeasure_mul_left (lam a b p q : ℝ) {c : ℝ} (hc : 0 < c) :
    kummerMeasure lam (a * c) b (p / c) q = kummerMeasure lam a b p q := by
  unfold kummerMeasure
  refine normMeasure_eq_of_kernel_eq
    ⟨fun ⟨hac, hp, hq⟩ ↦ ⟨(mul_pos_iff_of_pos_right hc).mp hac,
        by simpa using (le_div_iff₀ hc).mp hp, hq⟩,
      fun ⟨ha, hp, hq⟩ ↦ ⟨mul_pos ha hc, div_nonneg hp hc.le, hq⟩⟩ fun x hx ↦ ?_
  rw [kummerKernel_of_pos lam (a * c) b (p / c) q hx, kummerKernel_of_pos lam a b p q hx,
    show -(a * c) * (p / c) * x = -a * p * x by field_simp [hc.ne']]

theorem gig5Measure_mul_left (lam a b p q : ℝ) {c : ℝ} (hc : 0 < c) :
    gig5Measure lam (a * c) b (p / c) q = gig5Measure lam a b p q := by
  unfold gig5Measure
  refine normMeasure_eq_of_kernel_eq
    ⟨fun ⟨hac, hb, hp, hq⟩ ↦ ⟨nonneg_of_mul_nonneg_left hac hc, hb,
        by simpa using (le_div_iff₀ hc).mp hp, hq⟩,
      fun ⟨ha, hb, hp, hq⟩ ↦ ⟨mul_nonneg ha hc.le, hb, div_nonneg hp hc.le, hq⟩⟩ fun x hx ↦ ?_
  rw [gig5Kernel_of_pos lam (a * c) b (p / c) q hx, gig5Kernel_of_pos lam a b p q hx,
    show -(a * c) * (p / c) * x - b * q * x⁻¹ = -a * p * x - b * q * x⁻¹ by field_simp [hc.ne']]

theorem gig5Measure_mul_right (lam a b p q : ℝ) {c : ℝ} (hc : 0 < c) :
    gig5Measure lam a (b * c) p (q / c) = gig5Measure lam a b p q := by
  unfold gig5Measure
  refine normMeasure_eq_of_kernel_eq
    ⟨fun ⟨ha, hbc, hp, hq⟩ ↦ ⟨ha, nonneg_of_mul_nonneg_left hbc hc, hp,
        by simpa using (le_div_iff₀ hc).mp hq⟩,
      fun ⟨ha, hb, hp, hq⟩ ↦ ⟨ha, mul_nonneg hb hc.le, hp, div_nonneg hq hc.le⟩⟩ fun x hx ↦ ?_
  rw [gig5Kernel_of_pos lam a (b * c) p (q / c) hx, gig5Kernel_of_pos lam a b p q hx,
    show -a * p * x - (b * c) * (q / c) * x⁻¹ = -a * p * x - b * q * x⁻¹ by field_simp [hc.ne']]

end

end Papers.arxiv_2212_00963
