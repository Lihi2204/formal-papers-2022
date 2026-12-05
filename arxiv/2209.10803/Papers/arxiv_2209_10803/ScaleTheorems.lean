module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naresh Garg, Neeraj Misra, "A unified study
   for estimation of order restricted location/scale parameters under the generalized Pitman
   nearness criterion", arXiv:2209.10803, https://arxiv.org/abs/2209.10803. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_10803.ScaleModel
import TauCeti.Probability.Density

/-!
# Shrinkage Theorems, Corollaries, and Monotone Ratio Lemmas for Scale Parameters

Formalization of Sections 4.1 and 4.2 in Garg and Misra (`arXiv:2209.10803`): improved scale
equivariant shrinkage estimators for `θ₁` and `θ₂` under `GPN`, intermediate-estimator
corollaries, dominance over `PNSEE`, and monotone-ratio median comparisons (`Paper4.tex`
L740–783, L945–968; see `README.md#formalization-notes`).
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2209_10803

section ReciprocalClamp
/-- The order-restricted bivariate scale parameter space is nonempty. -/
theorem orderedScaleSet_nonempty : orderedScaleSet.Nonempty := ⟨(1, 1), by simp⟩
/-- Extended-real reciprocal clamping of `ψ` to `[1 / u(t), 1 / l(t)]` (`l(t) ≤ 0` disables the
upper bound `+∞`; `u(t) = ⊤` disables the lower bound `0`). -/
def scaleInvClamp (l : ℝ → ℝ) (u : ℝ → EReal) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  let hi := if 0 < l t then min (ψ t) (1 / l t) else ψ t
  if u t = ⊤ then hi else max (1 / (u t).toReal) hi
/-- Function-level unfolding lemma for `scaleInvClamp`. -/
theorem scaleInvClamp_def (l : ℝ → ℝ) (u : ℝ → EReal) (ψ : ℝ → ℝ) : scaleInvClamp l u ψ =
    fun t ↦ let hi := if 0 < l t then min (ψ t) (1 / l t) else ψ t
      if u t = ⊤ then hi else max (1 / (u t).toReal) hi := by rfl
/-- Simplification of `scaleInvClamp` for positive `l t` and finite `u t`. -/
theorem scaleInvClamp_of_pos_of_ne_top {l : ℝ → ℝ} {u : ℝ → EReal} {ψ : ℝ → ℝ} {t : ℝ}
    (hl : 0 < l t) (hu : u t ≠ ⊤) : scaleInvClamp l u ψ t = max (1 / (u t).toReal)
      (min (ψ t) (1 / l t)) := by simp [scaleInvClamp, hl, hu]
/-- Simplification of `scaleInvClamp` for positive `l t` and real-valued `u`. -/
theorem scaleInvClamp_of_pos_of_coe {l u₀ ψ : ℝ → ℝ} {t : ℝ} (hl : 0 < l t) :
    scaleInvClamp l (fun x ↦ (u₀ x : EReal)) ψ t = max (1 / u₀ t) (min (ψ t) (1 / l t)) := by
  simp [scaleInvClamp, hl, EReal.coe_ne_top]
/-- Simplification of `scaleInvClamp` when `l t ≤ 0` and `u t` is finite. -/
theorem scaleInvClamp_of_nonpos_of_ne_top {l : ℝ → ℝ} {u : ℝ → EReal} {ψ : ℝ → ℝ} {t : ℝ}
    (hl : l t ≤ 0) (hu : u t ≠ ⊤) : scaleInvClamp l u ψ t = max (1 / (u t).toReal) (ψ t) := by
  simp [scaleInvClamp, not_lt.2 hl, hu]
/-- Simplification of `scaleInvClamp` for `l = 0` and real-valued `u`. -/
@[simp] theorem scaleInvClamp_zero_coe (u₀ ψ : ℝ → ℝ) (t : ℝ) :
    scaleInvClamp (fun _ ↦ 0) (fun x ↦ (u₀ x : EReal)) ψ t = max (1 / u₀ t) (ψ t) :=
  scaleInvClamp_of_nonpos_of_ne_top le_rfl (EReal.coe_ne_top _)
/-- Simplification of `scaleInvClamp` for positive `l t` and `u t = ⊤`. -/
theorem scaleInvClamp_of_pos_of_top {l : ℝ → ℝ} {u : ℝ → EReal} {ψ : ℝ → ℝ} {t : ℝ} (hl : 0 < l t)
    (hu : u t = ⊤) : scaleInvClamp l u ψ t = min (ψ t) (1 / l t) := by simp [scaleInvClamp, hl, hu]
/-- Simplification of `scaleInvClamp` when `l t ≤ 0` and `u t = ⊤`. -/
theorem scaleInvClamp_of_nonpos_of_top {l : ℝ → ℝ} {u : ℝ → EReal} {ψ : ℝ → ℝ} {t : ℝ}
    (hl : l t ≤ 0) (hu : u t = ⊤) : scaleInvClamp l u ψ t = ψ t := by
  simp [scaleInvClamp, not_lt.2 hl, hu]
/-- Simplification of `scaleInvClamp` when `l = 0` and `u = ⊤`. -/
@[simp] theorem scaleInvClamp_zero_top (ψ : ℝ → ℝ) (t : ℝ) :
    scaleInvClamp (fun _ ↦ 0) (fun _ ↦ ⊤) ψ t = ψ t := scaleInvClamp_of_nonpos_of_top le_rfl rfl
/-- Positivity of `scaleInvClamp` whenever `ψ` is positive. -/
theorem scaleInvClamp_pos {l : ℝ → ℝ} {u : ℝ → EReal} {ψ : ℝ → ℝ} {t : ℝ} (hψ : 0 < ψ t) :
    0 < scaleInvClamp l u ψ t := by
  rw [scaleInvClamp_def]; dsimp only
  by_cases hut : u t = ⊤ <;> by_cases hl : 0 < l t <;> simp only [hut, hl, ↓reduceIte]
  exacts [lt_min hψ (one_div_pos.2 hl), hψ,
    (lt_min hψ (one_div_pos.2 hl)).trans_le (le_max_right _ _), hψ.trans_le (le_max_right _ _)]
/-- Measurability of `scaleInvClamp` when `l`, `u`, and `ψ` are measurable. -/
theorem measurable_scaleInvClamp {l : ℝ → ℝ} {u : ℝ → EReal} {ψ : ℝ → ℝ} (hl : Measurable l)
    (hu : Measurable u) (hψ : Measurable ψ) : Measurable (scaleInvClamp l u ψ) :=
  let h := Measurable.ite (measurableSet_lt measurable_const hl)
    (hψ.min (measurable_const.div hl)) hψ
  Measurable.ite (hu (measurableSet_singleton ⊤)) h ((measurable_const.div hu.ereal_toReal).max h)
end ReciprocalClamp

section CoreHelpers
private lemma mDiv {g : ℝ → ℝ} (hg : Measurable g) : Measurable fun t ↦ 1 / g t :=
  measurable_const.div hg
private lemma pr_le {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) {θ : ℝ × ℝ}
    (hθ : 0 < θ.1 ∧ 0 < θ.2) {P Q : ℝ → Prop} (hP : MeasurableSet {t | P t})
    (hQ : MeasurableSet {t | Q t}) (h : ∀ t > 0, 0 < scaleDiffPDF f (θ.2 / θ.1) t → P t → Q t) :
    (bivariateScaleMeasure f θ).real {p | P (p.2 / p.1)} ≤
      (bivariateScaleMeasure f θ).real {p | Q (p.2 / p.1)} := by
  have hi {R : ℝ → Prop} (hR : MeasurableSet {t | R t}) : Integrable ((Ioi 0 ∩ {t | R t}).indicator
      (scaleDiffPDF f (θ.2 / θ.1))) := (integrable_indicator_iff (measurableSet_Ioi.inter hR)).2
    ((integrableOn_scaleDiffPDF hf (div_pos hθ.2 hθ.1)).mono_set inter_subset_left)
  erw [bivariateScale_ratio_measureReal_eq hf hθ hP, bivariateScale_ratio_measureReal_eq hf hθ hQ]
  rw [← integral_indicator (measurableSet_Ioi.inter hP), ← integral_indicator
    (measurableSet_Ioi.inter hQ)]; refine integral_mono (hi hP) (hi hQ) fun t ↦ ?_
  classical rw [indicator_apply, indicator_apply]; split_ifs with hp hq; exacts [le_rfl,
    not_lt.1 fun hd ↦ hq ⟨hp.1, h t hp.1 hd hp.2⟩, scaleDiffPDF_nonneg hf.nonneg _ _, le_rfl]
private lemma pr_lt {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) {P Q : ℝ → Prop}
    (hP : MeasurableSet {t | P t}) (hQ : MeasurableSet {t | Q t}) {θ : ℝ × ℝ}
    (hθ : θ ∈ orderedScaleSet) (himp : ∀ t > 0, 0 < scaleDiffPDF f (θ.2 / θ.1) t → P t → Q t)
    (hq : (bivariateScaleMeasure f θ).real {p | Q (p.2 / p.1)} < 1) : (bivariateScaleMeasure f
    θ).real {p | P (p.2 / p.1)} < 1 := let h := mem_orderedScaleSet_iff.1 hθ; (pr_le hf ⟨h.1,
  h.1.trans_le h.2⟩ hP hQ himp).trans_lt hq
private lemma pr_ne_pos {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) {θ : ℝ × ℝ}
    (hθ : θ ∈ orderedScaleSet) {P : ℝ → Prop} (hP : MeasurableSet {t | P t}) {ξ ψ : ℝ → ℝ}
    (hξ : Measurable ξ) (hψ : Measurable ψ) (himpl : ∀ t > 0, 0 < scaleDiffPDF f (θ.2 / θ.1) t →
      ξ t = ψ t → P t) (hlt : (bivariateScaleMeasure f θ).real {p | P (p.2 / p.1)} < 1) :
    0 < (bivariateScaleMeasure f θ).real {p | ξ (p.2 / p.1) ≠ ψ (p.2 / p.1)} := by
  have h0 : 0 < θ.1 ∧ 0 < θ.2 := let h := mem_orderedScaleSet_iff.1 hθ; ⟨h.1, h.1.trans_le h.2⟩
  have := isProbabilityMeasure_bivariateScaleMeasure hf h0
  exact ((sub_pos.2 hlt).trans_eq (probReal_compl_eq_one_sub (s := {p : ℝ × ℝ | P (p.2 / p.1)})
    (hP.preimage (measurable_snd.div measurable_fst))).symm).trans_le (pr_le hf h0 hP.compl
    (measurableSet_eq_fun hξ hψ).compl fun t ht hd hnot heq ↦ hnot (himpl t ht hd heq))
private lemma scGpn_btw {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ0 : μ (Iic 0) = 0) {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {l : ℝ} {u : EReal} {ξ ψ : ℝ}
    (hξ : 0 < ξ) (hψ : 0 < ψ) (hlm : l ≤ μ.quantile (1 / 2)) (hmu : (μ.quantile (1 / 2) : EReal) ≤
      u) (hbtw : ξ = ψ ∨ (u ≠ ⊤ ∧ ψ < ξ ∧ ξ ≤ 1 / u.toReal) ∨ (0 < l ∧ 1 / l ≤ ξ ∧ ξ < ψ)) :
    1 / 2 ≤ scaleCondGPN μ W ξ ψ ∧ (ContinuousAt W 1 → HasStrictMedianNeighborhood μ
      (μ.quantile (1 / 2)) → ξ ≠ ψ → 1 / 2 < scaleCondGPN μ W ξ ψ) := by
  have hm := quantile_half_pos_of_measure_Iic_zero hμ0; rcases hbtw with rfl | h
  · exact ⟨by rw [scaleCondGPN_self], fun _ _ hne ↦ absurd rfl hne⟩
  · suffices hc : (0 < ψ⁻¹ ∧ ψ⁻¹ < ξ⁻¹ ∧ ξ⁻¹ ≤ μ.quantile (1 / 2)) ∨ (μ.quantile (1 / 2) ≤ ξ⁻¹ ∧
        ξ⁻¹ < ψ⁻¹) from
      ⟨half_le_scaleCondGPN hμ0 hW hc, fun hw hd _ ↦ half_lt_scaleCondGPN hμ0 hd hW hc (.inl hw)⟩
    rcases h with ⟨hut, hψξ, hξu⟩ | ⟨hlp, hlξ, hξψ⟩
    · have hr : μ.quantile (1 / 2) ≤ u.toReal := by rwa [← EReal.coe_le_coe_iff,
        EReal.coe_toReal hut (EReal.bot_lt_coe _ |>.trans_le hmu).ne']
      exact .inr ⟨hr.trans ((le_inv_comm₀ hξ (hm.trans_le hr)).1 (one_div u.toReal ▸ hξu)),
        inv_strictAnti₀ hψ hψξ⟩
    · exact .inl ⟨inv_pos.2 hψ, inv_strictAnti₀ hξ hξψ,
        ((inv_le_comm₀ hlp hξ).1 (one_div l ▸ hlξ)).trans hlm⟩
private lemma scInt_half {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) {F : ℝ → ℝ} {lam : ℝ}
    (hlam0 : 0 < lam) (hint : IntegrableOn (fun t ↦ F t * scaleDiffPDF f lam t) (Ioi 0)) (hge :
      ∀ t > 0, 0 < scaleDiffPDF f lam t → 1 / 2 ≤ F t) :
    (1 / 2 : ℝ) ≤ ∫ t in Ioi 0, F t * scaleDiffPDF f lam t := by
  rw [show (1 / 2 : ℝ) = ∫ t in Ioi (0 : ℝ), (1 / 2 : ℝ) * scaleDiffPDF f lam t by
    rw [integral_const_mul, integral_scaleDiffPDF_eq_one hf hlam0, mul_one]]
  refine setIntegral_mono_on ((integrableOn_scaleDiffPDF hf hlam0).const_mul (1 / 2)) hint
    measurableSet_Ioi fun t ht ↦ (lt_or_ge 0 (scaleDiffPDF f lam t)).elim (fun hd ↦
      mul_le_mul_of_nonneg_right (hge t ht hd) hd.le) fun hd ↦ by simp [le_antisymm hd
      (scaleDiffPDF_nonneg hf.nonneg _ _)]
private lemma clamp_btw {l : ℝ → ℝ} {u : ℝ → EReal} {ψ : ℝ → ℝ} {t m : ℝ} (hlm : l t ≤ m)
    (hmu : (m : EReal) ≤ u t) : scaleInvClamp l u ψ t = ψ t ∨ (u t ≠ ⊤ ∧ ψ t < scaleInvClamp
      l u ψ t ∧ scaleInvClamp l u ψ t ≤ 1 / (u t).toReal) ∨ (0 < l t ∧ 1 / l t ≤ scaleInvClamp
      l u ψ t ∧ scaleInvClamp l u ψ t < ψ t) := by
  by_cases hut : u t = ⊤ <;> by_cases hl : 0 < l t
  · rw [scaleInvClamp_of_pos_of_top hl hut]; rcases le_or_gt (ψ t) (1 / l t) with h | h
    exacts [.inl (min_eq_left h), .inr (.inr (by rw [min_eq_right h.le]; exact ⟨hl, le_rfl, h⟩))]
  · exact .inl (scaleInvClamp_of_nonpos_of_top (not_lt.1 hl) hut)
  · have hmr : m ≤ (u t).toReal := by rwa [← EReal.coe_le_coe_iff,
      EReal.coe_toReal hut (EReal.bot_lt_coe _ |>.trans_le hmu).ne']
    have hinv := one_div_le_one_div_of_le hl (hlm.trans hmr)
    rw [scaleInvClamp_of_pos_of_ne_top hl hut]; rcases lt_or_ge (ψ t) (1 / (u t).toReal) with h | h
    · rw [min_eq_left (h.le.trans hinv), max_eq_left h.le]; exact .inr (.inl ⟨hut, h, le_rfl⟩)
    · rcases lt_or_ge (1 / l t) (ψ t) with hgt | hle
      · rw [min_eq_right hgt.le, max_eq_right hinv]; exact .inr (.inr ⟨hl, le_rfl, hgt⟩)
      · rw [min_eq_left hle, max_eq_right h]; exact .inl rfl
  · rw [scaleInvClamp_of_nonpos_of_ne_top (not_lt.1 hl) hut]
    rcases lt_or_ge (ψ t) (1 / (u t).toReal) with hlt | hge
    exacts [.inr (.inl (by rw [max_eq_left hlt.le]; exact ⟨hut, hlt, le_rfl⟩)), .inl
      (max_eq_right hge)]
private abbrev scMeas (f : ℝ × ℝ → ℝ) (b) := cond b (scaleCondMeasure2 f) (scaleCondMeasure1 f)
private abbrev scMed (f : ℝ × ℝ → ℝ) (b) := cond b (scaleCondMedian2 f) (scaleCondMedian1 f)
private abbrev scLoss (W : ℝ → ℝ) (b : Bool) (θ : ℝ × ℝ) (a : ℝ) := W (a / cond b θ.2 θ.1)
private abbrev scEst (b : Bool) (φ : ℝ → ℝ) (p : ℝ × ℝ) := φ (p.2 / p.1) * cond b p.2 p.1
private lemma scProb {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) (lam t : ℝ)
    (hd : 0 < scaleDiffPDF f lam t) : IsProbabilityMeasure (scMeas f b lam t) :=
  Bool.casesOn b (isProbabilityMeasure_scaleCondMeasure1 hf.nonneg hd)
    (isProbabilityMeasure_scaleCondMeasure2 hf.nonneg hd)
private lemma scNS (f : ℝ × ℝ → ℝ) (b) (lam t : ℝ) : NullSingletonClass (scMeas f b lam t) :=
  Bool.casesOn b (instNullSingletonClassScaleCondMeasure1 f lam t)
    (instNullSingletonClassScaleCondMeasure2 f lam t)
private lemma scIic (f : ℝ × ℝ → ℝ) (b) (lam t : ℝ) : scMeas f b lam t (Iic 0) = 0 :=
  Bool.casesOn b (scaleCondMeasure1_Iic_zero f lam t) (scaleCondMeasure2_Iic_zero f lam t)
private lemma scMed_def (f : ℝ × ℝ → ℝ) (b) (lam t : ℝ) : scMed f b lam t =
    (scMeas f b lam t).quantile (1 / 2) :=
  Bool.casesOn b (scaleCondMedian1_def f lam t) (scaleCondMedian2_def f lam t)
private lemma scPos {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {lam t : ℝ}
    (hd : 0 < scaleDiffPDF f lam t) : 0 < scMed f b lam t :=
  Bool.casesOn b (scaleCondMedian1_pos hf.nonneg hd) (scaleCondMedian2_pos hf.nonneg hd)
private lemma scEq {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {W ξ ψ : ℝ → ℝ}
    (hW : IsGeneralScaleLoss W) (hξp : ∀ t > 0, 0 < ξ t) (hψp : ∀ t > 0, 0 < ψ t) (hξ :
      Measurable ξ) (hψ : Measurable ψ) {θ : ℝ × ℝ} (hθ : 0 < θ.1 ∧ 0 < θ.2) : genPitmanNearness
      (bivariateScaleMeasure f) (scLoss W b) (scEst b ξ) (scEst b ψ) θ = ∫ t in Ioi 0,
      scaleCondGPN (scMeas f b (θ.2 / θ.1) t) W (ξ t) (ψ t) * scaleDiffPDF f (θ.2 / θ.1) t :=
  Bool.casesOn b (genPitmanNearness_scale_first_eq_integral hf hW hξp hψp hξ hψ hθ)
    (genPitmanNearness_scale_second_eq_integral hf hW hξp hψp hξ hψ hθ)
private lemma scInt {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {lam : ℝ} (hlam : 0 < lam)
    {W ξ ψ : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hξp : ∀ t > 0, 0 < ξ t) (hψp : ∀ t > 0, 0 < ψ t)
    (hξ : Measurable ξ) (hψ : Measurable ψ) : IntegrableOn (fun t ↦ scaleCondGPN
      (scMeas f b lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t) (Ioi 0) := Bool.casesOn b
  (integrableOn_scaleCondGPN_mul_scaleDiffPDF1 hf hlam hW hξp hψp hξ hψ)
  (integrableOn_scaleCondGPN_mul_scaleDiffPDF2 hf hlam hW hξp hψp hξ hψ)
private lemma scGeHalf {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {W ψ l : ℝ → ℝ}
    {u : ℝ → EReal} (hW : IsGeneralScaleLoss W) (hψp : ∀ t > 0, 0 < ψ t) (hψ : Measurable ψ)
    (hl : Measurable l) (hu : Measurable u) (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      l t ≤ scMed f b lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      (scMed f b lam t : EReal) ≤ u t) {θ : ℝ × ℝ} (hθ : θ ∈ orderedScaleSet) : (1 / 2 : ℝ) ≤
      genPitmanNearness (bivariateScaleMeasure f) (scLoss W b) (scEst b (scaleInvClamp l u ψ))
      (scEst b ψ) θ := by
  have hθ' := mem_orderedScaleSet_iff.1 hθ; have hlam1 := (one_le_div hθ'.1).2 hθ'.2
  have hξp := fun t ht ↦ scaleInvClamp_pos (l := l) (u := u) (hψp t ht)
  have hξm := measurable_scaleInvClamp hl hu hψ; rw [scEq hf b hW hξp hψp hξm hψ ⟨hθ'.1,
    hθ'.1.trans_le hθ'.2⟩]; refine scInt_half hf (zero_lt_one.trans_le hlam1) (scInt hf b
    (zero_lt_one.trans_le hlam1) hW hξp hψp hξm hψ) fun t ht hd ↦ ?_
  have := scProb hf b (θ.2 / θ.1) t hd; have := scNS f b (θ.2 / θ.1) t
  exact (scGpn_btw (scIic f b _ t) hW (hξp t ht) (hψp t ht) (scMed_def f b _ t ▸ hlm _ hlam1 t ht
    hd) (scMed_def f b _ t ▸ hmu _ hlam1 t ht hd) (clamp_btw (hlm _ hlam1 t ht hd)
    (hmu _ hlam1 t ht hd))).1
private lemma scGtHalf {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {W ξ ψ l : ℝ → ℝ}
    {u : ℝ → EReal} (hW : IsGeneralScaleLoss W) (hW_cont : ContinuousAt W 1) (hξp : ∀ t > 0,
      0 < ξ t) (hψp : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hlm : ∀ lam ≥ 1,
      ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤ scMed f b lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → (scMed f b lam t : EReal) ≤ u t) (hmed : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → HasStrictMedianNeighborhood (scMeas f b lam t) (scMed f b lam t))
    (hbtw : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → ξ t = ψ t ∨ (u t ≠ ⊤ ∧ ψ t <
      ξ t ∧ ξ t ≤ 1 / (u t).toReal) ∨ (0 < l t ∧ 1 / l t ≤ ξ t ∧ ξ t < ψ t)) (hne : ∀ θ ∈
      orderedScaleSet, 0 < (bivariateScaleMeasure f θ).real {p | ξ (p.2 / p.1) ≠ ψ (p.2 / p.1)}) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (scLoss W b) orderedScaleSet
      (scEst b ξ) (scEst b ψ) := by
  rw [isGenPitmanNearerEverywhere_iff]; intro θ hθ; have hθ' := mem_orderedScaleSet_iff.1 hθ
  have hθ2 := hθ'.1.trans_le hθ'.2; let lam := θ.2 / θ.1; have hlam1 := (one_le_div hθ'.1).2 hθ'.2
  have hlam0 := div_pos hθ2 hθ'.1; have hS : MeasurableSet {t | ξ t ≠ ψ t} :=
    (measurableSet_eq_fun hξ hψ).compl
  have hne' := hne θ hθ; erw [bivariateScale_ratio_measureReal_eq hf ⟨hθ'.1, hθ2⟩ hS] at hne'
  rw [scEq hf b hW hξp hψp hξ hψ ⟨hθ'.1, hθ2⟩]
  have hq : ∀ t > 0, 0 < scaleDiffPDF f lam t → 1 / 2 ≤ scaleCondGPN (scMeas f b lam t) W (ξ t)
      (ψ t) ∧ (ξ t ≠ ψ t → 1 / 2 < scaleCondGPN (scMeas f b lam t) W (ξ t) (ψ t)) :=
    fun t ht hd ↦ by
      have := scProb hf b lam t hd; have := scNS f b lam t
      have h := scGpn_btw (scIic f b lam t) hW (hξp t ht) (hψp t ht) (scMed_def f b lam t ▸ hlm _
        hlam1 t ht hd) (scMed_def f b lam t ▸ hmu _ hlam1 t ht hd) (hbtw _ hlam1 t ht hd)
      exact ⟨h.1, h.2 hW_cont (scMed_def f b lam t ▸ hmed _ hlam1 t ht hd)⟩
  have hint := scInt hf b hlam0 hW hξp hψp hξ hψ
  have hi2 := (integrableOn_scaleDiffPDF hf hlam0).const_mul (1 / 2 : ℝ); by_contra hnot
  have hae := (integral_eq_zero_iff_of_nonneg_ae ((ae_restrict_mem measurableSet_Ioi).mono
    fun t ht ↦ (lt_or_ge 0 (scaleDiffPDF f lam t)).elim (fun hd ↦ sub_nonneg.2
      (mul_le_mul_of_nonneg_right (hq t ht hd).1 hd.le)) (fun hd ↦ by simp [le_antisymm hd
      (scaleDiffPDF_nonneg hf.nonneg _ _)])) (hint.sub hi2 : IntegrableOn (fun t ↦ scaleCondGPN
      (scMeas f b lam t) W (ξ t) (ψ t) * scaleDiffPDF f lam t - 1 / 2 * scaleDiffPDF f lam t)
      (Ioi 0))).1 (by rw [integral_sub hint hi2, integral_const_mul,
    integral_scaleDiffPDF_eq_one hf hlam0, mul_one]; linarith [scInt_half hf hlam0 hint fun t ht
    hd ↦ (hq t ht hd).1])
  have hae0 : scaleDiffPDF f lam =ᵐ[volume.restrict (Ioi 0 ∩ {t | ξ t ≠ ψ t})] 0 := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.inter hS),
      ae_restrict_of_ae_restrict_of_subset inter_subset_left hae] with t ht hdt
    by_contra h0; have hd := lt_of_le_of_ne (scaleDiffPDF_nonneg hf.nonneg _ _) (Ne.symm h0)
    dsimp only [Pi.zero_apply] at hdt; linarith [mul_lt_mul_of_pos_right ((hq t ht.1 hd).2
      ht.2) hd]
  rw [integral_congr_ae hae0] at hne'; simp at hne'
private lemma eCoe {a b : ℝ} (h : a ≤ b) : (a : EReal) ≤ b := EReal.coe_le_coe_iff.2 h
private lemma eTop (x : ℝ) : (x : EReal) ≠ ⊤ := EReal.coe_ne_top x
private lemma scShrink {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {W ψ l u : ℝ → ℝ}
    (hW : IsGeneralScaleLoss W) (hW_cont : ContinuousAt W 1) (hψp : ∀ t > 0, 0 < ψ t) (hlp :
      ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u) (hlm :
      ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤ scMed f b lam t) (hmu : ∀ lam ≥ 1,
      ∀ t > 0, 0 < scaleDiffPDF f lam t → scMed f b lam t ≤ u t) (hmed : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → HasStrictMedianNeighborhood (scMeas f b lam t) (scMed f b lam t))
    (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤
      ψ (p.2 / p.1) ∧ ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) : IsGenPitmanNearerEverywhere
      (bivariateScaleMeasure f) (scLoss W b) orderedScaleSet (scEst b fun t ↦ max (1 / u t)
      (min (ψ t) (1 / l t))) (scEst b ψ) :=
  have hξ : Measurable fun t ↦ max (1 / u t) (min (ψ t) (1 / l t)) :=
    (mDiv hu).max (hψ.min (mDiv hl))
  scGtHalf hf b hW hW_cont (fun t ht ↦ (lt_min (hψp t ht) (one_div_pos.2 (hlp t ht))).trans_le
    (le_max_right _ _)) hψp hξ hψ hlm (fun _ h _ ht hd ↦ eCoe (hmu _ h _ ht hd)) hmed
    (fun lam hlam t ht hd ↦ scaleInvClamp_of_pos_of_coe (hlp t ht) (ψ := ψ) ▸ clamp_btw
      (hlm lam hlam t ht hd) (eCoe (hmu lam hlam t ht hd))) fun θ hθ ↦
    let hθ' := mem_orderedScaleSet_iff.1 hθ
    pr_ne_pos hf hθ ((measurableSet_le (mDiv hu) hψ).inter (measurableSet_le hψ (mDiv hl))) hξ hψ
      (fun t ht hd heq ↦ ⟨(le_max_left _ _).trans_eq heq, heq.symm.trans_le <| max_le
        (one_div_le_one_div_of_le (hlp t ht) ((hlm _ ((one_le_div hθ'.1).2 hθ'.2) t ht hd).trans
          (hmu _ ((one_le_div hθ'.1).2 hθ'.2) t ht hd))) (min_le_right _ _)⟩) (hp θ hθ)
private lemma scCorGen {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {W ξ ψ l : ℝ → ℝ}
    {u : ℝ → EReal} (hW : IsGeneralScaleLoss W) (hW_cont : ContinuousAt W 1) (hξp : ∀ t > 0,
      0 < ξ t) (hψp : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hlm : ∀ lam ≥ 1,
      ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤ scMed f b lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → (scMed f b lam t : EReal) ≤ u t) (hmed : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → HasStrictMedianNeighborhood (scMeas f b lam t) (scMed f b lam t))
    (hlt : ∀ t > 0, u t ≠ ⊤ → ψ t < 1 / (u t).toReal → ψ t < ξ t ∧ ξ t ≤ 1 / (u t).toReal) (hgt :
      ∀ t > 0, 0 < l t → 1 / l t < ψ t → 1 / l t ≤ ξ t ∧ ξ t < ψ t) (heq : ∀ t > 0, (u t ≠ ⊤ →
      1 / (u t).toReal ≤ ψ t) → (0 < l t → ψ t ≤ 1 / l t) → ξ t = ψ t) {S : ℝ → Prop} (hS :
      MeasurableSet {t | S t}) (hS_inv : ∀ t > 0, (u t ≠ ⊤ → 1 / (u t).toReal ≤ ψ t) → (0 < l t →
      ψ t ≤ 1 / l t) → S t) (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | S
      (p.2 / p.1)} < 1) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (scLoss W b)
      orderedScaleSet (scEst b ξ) (scEst b ψ) :=
  scGtHalf hf b hW hW_cont hξp hψp hξ hψ hlm hmu hmed (fun _ _ t ht _ ↦ by
    by_cases hu : u t ≠ ⊤ ∧ ψ t < 1 / (u t).toReal
    · exact .inr (.inl ⟨hu.1, hlt t ht hu.1 hu.2⟩)
    · by_cases hl : 0 < l t ∧ 1 / l t < ψ t
      exacts [.inr (.inr ⟨hl.1, hgt t ht hl.1 hl.2⟩), .inl (heq t ht
        (fun h ↦ not_lt.1 fun h1 ↦ hu ⟨h, h1⟩) (fun h ↦ not_lt.1 fun h2 ↦ hl ⟨h, h2⟩))])
    fun θ hθ ↦ pr_ne_pos hf hθ hS hξ hψ (fun t ht _ heq' ↦ hS_inv t ht
      (fun hu ↦ not_lt.1 fun h1 ↦ (hlt t ht hu h1).1.ne heq'.symm)
      (fun hl ↦ not_lt.1 fun h2 ↦ (hgt t ht hl h2).2.ne heq')) (hp θ hθ)
private lemma prInvBtw {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {l u : ℝ → ℝ} (hlp : ∀ t > 0, 0 < l t) (hl : Measurable l) (hu : Measurable u)
    (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → scMed f b lam t ≤ u t)
    {θ : ℝ × ℝ} (hθ : θ ∈ orderedScaleSet)
    (hp : (bivariateScaleMeasure f θ).real {p | l (p.2 / p.1) ≤ m₀ ∧ m₀ ≤ u (p.2 / p.1)} < 1) :
    (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤ 1 / m₀ ∧
      1 / m₀ ≤ 1 / l (p.2 / p.1)} < 1 := let h := mem_orderedScaleSet_iff.1 hθ
  pr_lt hf ((measurableSet_le (mDiv hu) measurable_const).inter (measurableSet_le measurable_const
    (mDiv hl))) ((measurableSet_le hl measurable_const).inter (measurableSet_le measurable_const
    hu)) hθ (fun t ht hd ⟨h1, h2⟩ ↦ ⟨(one_div_le_one_div hm₀ (hlp t ht)).1 h2, (one_div_le_one_div
    ((scPos hf b hd).trans_le (hmu _ ((one_le_div h.1).2 h.2) t ht hd)) hm₀).1 h1⟩) hp
private lemma prInvHi {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {u : ℝ → ℝ} (hu : Measurable u) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      scMed f b lam t ≤ u t) {θ : ℝ × ℝ} (hθ : θ ∈ orderedScaleSet) (hp : (bivariateScaleMeasure
      f θ).real {p | m₀ ≤ u (p.2 / p.1)} < 1) : (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 /
      p.1) ≤ 1 / m₀} < 1 := let h := mem_orderedScaleSet_iff.1 hθ
  pr_lt hf (measurableSet_le (mDiv hu) measurable_const) (measurableSet_le measurable_const hu) hθ
    (fun t ht hd h1 ↦ (one_div_le_one_div ((scPos hf b hd).trans_le (hmu _ ((one_le_div h.1).2 h.2)
      t ht hd)) hm₀).1 h1) hp
private lemma prInvLo {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) {m₀ : ℝ} (hm₀ : 0 < m₀)
    {l : ℝ → ℝ} (hlp : ∀ t > 0, 0 < l t) (hl : Measurable l) {θ : ℝ × ℝ} (hθ : θ ∈ orderedScaleSet)
    (hp : (bivariateScaleMeasure f θ).real {p | l (p.2 / p.1) ≤ m₀} < 1) : (bivariateScaleMeasure
      f θ).real {p | 1 / m₀ ≤ 1 / l (p.2 / p.1)} < 1 := pr_lt hf (measurableSet_le measurable_const
  (mDiv hl)) (measurableSet_le hl measurable_const) hθ (fun t ht _ h1 ↦ (one_div_le_one_div hm₀
  (hlp t ht)).1 h1) hp
private abbrev scPt (b : Bool) (lam t s : ℝ) : ℝ × ℝ := cond b (lam * s / t, s) (s, s * t / lam)
private abbrev scPt1 (b : Bool) (t s : ℝ) : ℝ × ℝ := cond b (s / t, s) (s, s * t)
private lemma scCross {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {lam₁ lam₂ t : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (ht : 0 < t) (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 :
      0 < scaleDiffPDF f lam₂ t) (hr : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f (scPt b lam₂ t x) * f (scPt
      b lam₁ t y) ≤ f (scPt b lam₂ t y) * f (scPt b lam₁ t x)) : scMed f b lam₁ t ≤ scMed f b lam₂
      t := by
  let g : ℝ → ℝ → ℝ := fun lam ↦ cond b (scaleCondPDF2 f lam t) (scaleCondPDF1 f lam t)
  have hp : ∀ lam, (scMeas f b lam t = volume.withDensity fun s ↦ ENNReal.ofReal (g lam s)) ∧
      Measurable (g lam) ∧ ∀ s, 0 ≤ g lam s := fun _ ↦ by
    cases b <;> [exact ⟨scaleCondMeasure1_def _ _ _, measurable_scaleCondPDF1 hf.measurable _ _,
      scaleCondPDF1_nonneg hf.nonneg _ _⟩; exact ⟨scaleCondMeasure2_def _ _ _,
      measurable_scaleCondPDF2 hf.measurable _ _, scaleCondPDF2_nonneg hf.nonneg _ _⟩]
  have hi : ∀ {lam}, 0 < scaleDiffPDF f lam t → Integrable (g lam) ∧ ∫ s, g lam s = 1 :=
    fun {lam} hlam ↦ by
      have := scProb hf b lam t hlam; let hm := (hp lam).2.1.aemeasurable (μ := volume)
      let hn := ae_of_all (volume : Measure ℝ) (hp lam).2.2
      have h := TauCeti.Probability.integral_withDensity_ofReal (μ := volume) hm hn
        (fun _ ↦ (1 : ℝ))
      rw [← (hp lam).1] at h; simp only [smul_eq_mul, mul_one, integral_const, measureReal_def,
        measure_univ, ENNReal.toReal_one] at h
      exact ⟨TauCeti.Probability.integrable_of_eq_withDensity (hp lam).1 hm hn, h.symm⟩
  obtain ⟨hi₁, ho₁⟩ := hi h1; obtain ⟨hi₂, ho₂⟩ := hi h2
  let c (lam : ℝ) := cond b (lam / t ^ 2) (1 / lam)
  have hc : ∀ {lam s}, 0 < lam → 0 < s → g lam s = (c lam * s) * f (scPt b lam t s) /
      scaleDiffPDF f lam t := fun {lam s} hl hs ↦ by cases b <;> simp only [g, c, scPt,
    Bool.cond_false, Bool.cond_true] <;> [rw [scaleCondPDF1_of_pos hs ht hl];
    rw [scaleCondPDF2_of_pos hs ht hl]] <;> ring
  rw [scMed_def, scMed_def, (hp lam₁).1, (hp lam₂).1]
  refine quantile_le_quantile_of_crossMul (hp lam₁).2.2 (hp lam₂).2.2 hi₁ hi₂ ho₁ ho₂ fun x y hxy ↦
    ?_
  by_cases hx : 0 < x
  · have hy := hx.trans_le hxy; rw [hc hlam₂ hx, hc hlam₁ hy, hc hlam₂ hy, hc hlam₁ hx]
    have hu : 0 ≤ c lam₂ * c lam₁ * (x * y) / (scaleDiffPDF f lam₂ t * scaleDiffPDF f lam₁ t) :=
      div_nonneg (mul_nonneg (by cases b <;> simp only [c, Bool.cond_false, Bool.cond_true] <;>
        positivity) (mul_pos hx hy).le) (mul_pos h2 h1).le
    convert mul_le_mul_of_nonneg_left (hr hx hxy) hu using 1 <;> ring
  · have hz : ∀ l, g l x = 0 := fun l ↦ by cases b <;> simp [g, scaleCondPDF1_def,
      scaleCondPDF2_def, hx]
    simp [hz]
private lemma scPt_pos {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) {lam t s : ℝ}
    (h : f (scPt b lam t s) ≠ 0) : 0 < s := by_contra fun hn ↦
  h (hf.eq_zero_of_notMem _ fun hm ↦ hn (by cases b <;> [exact hm.1; exact hm.2]))
private lemma scPt_s1 (b) {lam₁ lam₂ t z : ℝ} (h01 : lam₁ ≠ 0) : scPt b (lam₂ / lam₁) (t / lam₁)
    z = scPt b lam₂ t z := by
  cases b <;> simp only [scPt, Bool.cond_false, Bool.cond_true, Prod.mk.injEq, true_and, and_true]
  exacts [by rw [← mul_div_assoc, div_div_div_cancel_right₀ h01],
    by rw [div_mul_eq_mul_div, div_div_div_cancel_right₀ h01]]
private lemma scPt_s2 (b) (lam₁ t z : ℝ) : scPt b 1 (t / lam₁) z = scPt b lam₁ t z := by
  cases b <;> simp only [scPt, Bool.cond_false, Bool.cond_true, div_one, one_mul, Prod.mk.injEq,
    true_and, and_true]
  exacts [by rw [mul_div_assoc], by rw [div_div_eq_mul_div, mul_comm]]
private lemma scPt_one (b) (t s : ℝ) : scPt b 1 t s = scPt1 b t s := by
  cases b <;> simp [scPt, scPt1]
private lemma scRatioCross {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f) (b) (g : ℝ → ℝ)
    (hg : ∀ {lam t a}, f (scPt b lam t (g a)) ≠ 0 → 0 < a) (hr : ∀ lam ≥ 1, ∀ t > 0, ∀ x y : ℝ,
      0 < x → x ≤ y → (f (scPt b lam t (g x)) ≠ 0 ∨ f (scPt1 b t (g x)) ≠ 0) → (f (scPt b lam t
        (g y)) ≠ 0 ∨ f (scPt1 b t (g y)) ≠ 0) → ENNReal.ofReal (f (scPt b lam t (g x))) /
      ENNReal.ofReal (f (scPt1 b t (g x))) ≤ ENNReal.ofReal (f (scPt b lam t (g y))) /
      ENNReal.ofReal (f (scPt1 b t (g y)))) {lam₁ lam₂ t : ℝ} (h01 : 0 < lam₁) (hlam₁₂ : lam₁ ≤
      lam₂) (ht : 0 < t) {x y : ℝ} (hxy : x ≤ y) : f (scPt b lam₂ t (g x)) * f (scPt b lam₁ t
      (g y)) ≤ f (scPt b lam₂ t (g y)) * f (scPt b lam₁ t (g x)) := by
  simp only [← scPt_one] at hr; have hc := (extendedRatioMono_iff_crossMul (fun _ ↦ hf.nonneg _)
    (fun _ ↦ hf.nonneg _)).1 (fun a c hac ha hc' ↦ hr _ ((one_le_div h01).2 hlam₁₂) _
    (div_pos ht h01) a c (ha.elim hg hg) hac ha hc') hxy
  simpa only [scPt_s1 b h01.ne', scPt_s2 b lam₁ t] using hc
end CoreHelpers

section Section4_1
variable {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
include hf

/-- Non-strict `1 / 2 ≤ GPN` lower bound for `scaleInvClamp`-shrunk estimators of `θ₁`. -/
theorem scale_first_shrinkage_gpn_ge_half {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {ψ l : ℝ → ℝ}
    {u : ℝ → EReal} (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ : Measurable ψ) (hl : Measurable l)
    (hu : Measurable u) (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤
      scaleCondMedian1 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      (scaleCondMedian1 f lam t : EReal) ≤ u t) : ∀ θ ∈ orderedScaleSet, (1 / 2 : ℝ) ≤
      genPitmanNearness (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1))
        (fun p ↦ scaleInvClamp l u ψ (p.2 / p.1) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) θ :=
  fun _ hθ ↦ scGeHalf hf false hW hψ_pos hψ hl hu hlm hmu hθ

section
variable {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hW_cont : ContinuousAt W 1)
  (hmed : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
    HasStrictMedianNeighborhood (scaleCondMeasure1 f lam t) (scaleCondMedian1 f lam t))
include hW hW_cont hmed

/-- Flexible intermediate-estimator `IsGenPitmanNearerEverywhere` domination for `θ₁`. -/
theorem scale_first_cor_of_between {ξ ψ l : ℝ → ℝ} {u : ℝ → EReal} (hξ_pos : ∀ t > 0, 0 < ξ t)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian1 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → (scaleCondMedian1 f lam t : EReal) ≤ u t) (hbtw : ∀ t > 0, ξ t =
      ψ t ∨ (u t ≠ ⊤ ∧ ψ t < ξ t ∧ ξ t ≤ 1 / (u t).toReal) ∨ (0 < l t ∧ 1 / l t ≤ ξ t ∧ ξ t <
      ψ t)) (hne : ∀ θ ∈ orderedScaleSet, 0 < (bivariateScaleMeasure f θ).real {p | ξ (p.2 /
      p.1) ≠ ψ (p.2 / p.1)}) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦
      W (a / θ.1)) orderedScaleSet (fun p ↦ ξ (p.2 / p.1) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  scGtHalf hf false hW hW_cont hξ_pos hψ_pos hξ hψ hlm hmu hmed (fun _ _ t ht _ ↦ hbtw t ht) hne
/-- Strict GPN shrinkage domination for `θ₁` with finite positive bounds `l, u`. -/
theorem scale_first_shrinkage {ψ l u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u)
    (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian1 f lam t)
    (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤
      ψ (p.2 / p.1) ∧ ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) : IsGenPitmanNearerEverywhere
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet (fun p ↦ max
        (1 / u (p.2 / p.1)) (min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1))) * p.1)
      (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  scShrink hf false hW hW_cont hψ_pos hl_pos hψ hl hu hlm hmu hmed hp
/-- `IsGenPitmanNearer` form of `scale_first_shrinkage`. -/
theorem scale_first_shrinkage_nearer {ψ l u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u)
    (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian1 f lam t)
    (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤
      ψ (p.2 / p.1) ∧ ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) : IsGenPitmanNearer
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet (fun p ↦ max
        (1 / u (p.2 / p.1)) (min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1))) * p.1)
      (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  (scale_first_shrinkage hf hW hW_cont hmed hψ_pos hl_pos hψ hl hu hlm hmu hp
    ).to_isGenPitmanNearer orderedScaleSet_nonempty
/-- Finite-bound intermediate-estimator GPN domination for `θ₁`. -/
theorem scale_first_cor {ξ ψ l u : ℝ → ℝ} (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hl : Measurable l)
    (hu : Measurable u) (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤
      scaleCondMedian1 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      scaleCondMedian1 f lam t ≤ u t) (hlt : ∀ t > 0, ψ t < 1 / u t → ψ t < ξ t ∧ ξ t ≤ 1 / u t)
    (hgt : ∀ t > 0, 1 / l t < ψ t → 1 / l t ≤ ξ t ∧ ξ t < ψ t) (heq : ∀ t > 0, 1 / u t ≤ ψ t →
      ψ t ≤ 1 / l t → ξ t = ψ t) (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real
      {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1) ∧ ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ ξ (p.2 / p.1) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  scCorGen hf false hW hW_cont hξ_pos hψ_pos hξ hψ hlm (fun _ l _ t d ↦ eCoe (hmu _ l _ t d))
    hmed (fun t ht _ ↦ hlt t ht) (fun t ht _ ↦ hgt t ht) (fun t ht a b ↦ heq t ht (a (eTop _))
    (b (hl_pos t ht))) ((measurableSet_le (mDiv hu) hψ).inter (measurableSet_le hψ (mDiv hl)))
    (fun t ht a b ↦ ⟨a (eTop _), b (hl_pos t ht)⟩) hp
/-- Upper-bound (`l = 0`) intermediate-estimator GPN domination for `θ₁`. -/
theorem scale_first_cor_upper {ξ ψ u : ℝ → ℝ} (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0,
    0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hu : Measurable u) (hmu : ∀ lam ≥ 1,
      ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian1 f lam t ≤ u t) (hlt : ∀ t > 0, ψ t <
      1 / u t → ψ t < ξ t ∧ ξ t ≤ 1 / u t) (hge : ∀ t > 0, 1 / u t ≤ ψ t → ξ t = ψ t) (hp : ∀ θ ∈
      orderedScaleSet, (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1)} <
      1) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1))
      orderedScaleSet (fun p ↦ ξ (p.2 / p.1) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  scCorGen hf false hW hW_cont hξ_pos hψ_pos hξ hψ (l := fun _ ↦ 0) (fun _ _ _ _ hd ↦
    (scPos hf false hd).le) (fun _ l _ t d ↦ eCoe (hmu _ l _ t d)) hmed (fun t ht _ ↦ hlt t ht)
    (fun _ _ h ↦ absurd h (lt_irrefl 0)) (fun t ht a _ ↦ hge t ht (a (eTop _))) (measurableSet_le
    (mDiv hu) hψ) (fun _ _ a _ ↦ a (eTop _)) hp
/-- Lower-bound (`u = ⊤`) intermediate-estimator GPN domination for `θ₁`. -/
theorem scale_first_cor_lower {ξ ψ l : ℝ → ℝ} (hξ_pos : ∀ t > 0, 0 < ξ t)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hl_pos : ∀ t > 0, 0 < l t) (hξ : Measurable ξ)
    (hψ : Measurable ψ) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      l t ≤ scaleCondMedian1 f lam t) (hgt : ∀ t > 0, 1 / l t < ψ t → 1 / l t ≤ ξ t ∧ ξ t < ψ t)
    (hle : ∀ t > 0, ψ t ≤ 1 / l t → ξ t = ψ t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ ξ (p.2 / p.1) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  scCorGen hf false hW hW_cont hξ_pos hψ_pos hξ hψ (u := fun _ ↦ ⊤) hlm (fun _ _ _ _ _ ↦ le_top)
    hmed (fun _ _ h ↦ absurd rfl h) (fun t ht _ ↦ hgt t ht) (fun t ht _ b ↦ hle t ht
    (b (hl_pos t ht))) (measurableSet_le hψ (mDiv hl)) (fun _ ht _ b ↦ b (hl_pos _ ht)) hp
/-- Strict GPN shrinkage domination for `θ₁` with upper bound `u` (`l = 0`). -/
theorem scale_first_shrinkage_upper {ψ u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ : Measurable ψ)
    (hu : Measurable u) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      scaleCondMedian1 f lam t ≤ u t) (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real
      {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1)} < 1) : IsGenPitmanNearerEverywhere
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ max (1 / u (p.2 / p.1)) (ψ (p.2 / p.1)) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  scale_first_cor_upper hf hW hW_cont hmed (fun t ht ↦ (hψ_pos t ht).trans_le (le_max_right _ _))
    hψ_pos ((mDiv hu).max hψ) hψ hu hmu (fun _ _ h ↦ ⟨h.trans_le (le_max_left _ _),
      max_le le_rfl h.le⟩) (fun _ _ h ↦ max_eq_right h) hp
/-- `IsGenPitmanNearer` form of `scale_first_shrinkage_upper`. -/
theorem scale_first_shrinkage_upper_nearer {ψ u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ : Measurable ψ) (hu : Measurable u) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      scaleCondMedian1 f lam t ≤ u t) (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real
      {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1)} < 1) : IsGenPitmanNearer
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ max (1 / u (p.2 / p.1)) (ψ (p.2 / p.1)) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  (scale_first_shrinkage_upper hf hW hW_cont hmed hψ_pos hψ hu hmu hp
    ).to_isGenPitmanNearer orderedScaleSet_nonempty
/-- Strict GPN shrinkage domination for `θ₁` with positive lower bound `l` (`u = ⊤`). -/
theorem scale_first_shrinkage_lower {ψ l : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian1 f lam t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1)) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  scale_first_cor_lower hf hW hW_cont hmed (fun t ht ↦ lt_min (hψ_pos t ht) (one_div_pos.2
    (hl_pos t ht))) hψ_pos hl_pos (hψ.min (mDiv hl)) hψ hl hlm (fun _ _ h ↦ ⟨le_min h.le le_rfl,
    (min_le_right _ _).trans_lt h⟩) (fun _ _ h ↦ min_eq_left h) hp
/-- `IsGenPitmanNearer` form of `scale_first_shrinkage_lower`. -/
theorem scale_first_shrinkage_lower_nearer {ψ l : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian1 f lam t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearer (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1)) * p.1) (fun p ↦ ψ (p.2 / p.1) * p.1) :=
  (scale_first_shrinkage_lower hf hW hW_cont hmed hψ_pos hl_pos hψ hl hlm hp
    ).to_isGenPitmanNearer orderedScaleSet_nonempty
/-- Shrinkage improvement over `X₁ / m₀₁` (in particular, `PNSEE`) under finite bounds. -/
theorem scale_first_pnsee_nearer {m₀₁ : ℝ} (hm₀₁ : 0 < m₀₁) {l u : ℝ → ℝ} (hl_pos : ∀ t > 0,
    0 < l t) (hl : Measurable l) (hu : Measurable u) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian1 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → scaleCondMedian1 f lam t ≤ u t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | l (p.2 / p.1) ≤ m₀₁ ∧ m₀₁ ≤ u (p.2 / p.1)} < 1) :
    IsGenPitmanNearer (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet (fun p ↦
      max (1 / u (p.2 / p.1)) (min (1 / m₀₁) (1 / l (p.2 / p.1))) * p.1) (fun p ↦ p.1 / m₀₁) := by
  simpa only [one_div_mul_eq_div] using scale_first_shrinkage_nearer hf hW hW_cont hmed
    (fun _ _ ↦ one_div_pos.2 hm₀₁) hl_pos measurable_const hl hu hlm hmu fun θ hθ ↦
    prInvBtw hf false hm₀₁ hl_pos hl hu hmu hθ (hp θ hθ)
/-- Upper-bound (`l = 0`) shrinkage improvement over `X₁ / m₀₁`. -/
theorem scale_first_pnsee_nearer_upper {m₀₁ : ℝ} (hm₀₁ : 0 < m₀₁) {u : ℝ → ℝ} (hu : Measurable u)
    (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian1 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | m₀₁ ≤ u (p.2 / p.1)} < 1) :
    IsGenPitmanNearer (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ max (1 / u (p.2 / p.1)) (1 / m₀₁) * p.1) (fun p ↦ p.1 / m₀₁) := by
  simpa only [one_div_mul_eq_div] using scale_first_shrinkage_upper_nearer hf hW hW_cont hmed
    (fun _ _ ↦ one_div_pos.2 hm₀₁) measurable_const hu hmu fun θ hθ ↦
    prInvHi hf false hm₀₁ hu hmu hθ (hp θ hθ)
/-- Lower-bound (`u = ⊤`) shrinkage improvement over `X₁ / m₀₁`. -/
theorem scale_first_pnsee_nearer_lower {m₀₁ : ℝ} (hm₀₁ : 0 < m₀₁) {l : ℝ → ℝ}
    (hl_pos : ∀ t > 0, 0 < l t) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian1 f lam t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | l (p.2 / p.1) ≤ m₀₁} < 1) : IsGenPitmanNearer
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.1)) orderedScaleSet
      (fun p ↦ min (1 / m₀₁) (1 / l (p.2 / p.1)) * p.1) (fun p ↦ p.1 / m₀₁) := by
  simpa only [one_div_mul_eq_div] using scale_first_shrinkage_lower_nearer hf hW hW_cont hmed
    (fun _ _ ↦ one_div_pos.2 hm₀₁) hl_pos measurable_const hl hlm fun θ hθ ↦
    prInvLo hf hm₀₁ hl_pos hl hθ (hp θ hθ)
end

/-- Cross-multiplied monotone likelihood-ratio comparison for `scaleCondMedian1`. -/
theorem scaleCondMedian1_monotone_of_crossMul {lam₁ lam₂ t : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (ht : 0 < t) (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f
      lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f (x, x * t / lam₂) * f (y, y * t / lam₁) ≤
      f (y, y * t / lam₂) * f (x, x * t / lam₁)) :
    scaleCondMedian1 f lam₁ t ≤ scaleCondMedian1 f lam₂ t :=
  scCross hf false hlam₁ hlam₂ ht h1 h2 hratio
/-- Cross-multiplied antitone likelihood-ratio comparison for `scaleCondMedian1`. -/
theorem scaleCondMedian1_antitone_of_crossMul {lam₁ lam₂ t : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (ht : 0 < t) (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f
      lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f (y, y * t / lam₂) * f (x, x * t / lam₁) ≤
      f (x, x * t / lam₂) * f (y, y * t / lam₁)) :
    scaleCondMedian1 f lam₂ t ≤ scaleCondMedian1 f lam₁ t :=
  scCross hf false hlam₂ hlam₁ ht h2 h1 fun _ _ hx hxy ↦ by
    simp only [scPt, Bool.cond_false]; linarith [hratio hx hxy]
/-- Literal monotone likelihood-ratio comparison for `scaleCondMedian1` off `0 / 0` points. -/
theorem scaleCondMedian1_monotone_of_ratio (hratio : ∀ ⦃lam : ℝ⦄, 1 ≤ lam → ∀ ⦃t : ℝ⦄, 0 < t →
      ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → (f (x, x * t / lam) ≠ 0 ∨ f (x, x * t) ≠ 0) →
      (f (y, y * t / lam) ≠ 0 ∨ f (y, y * t) ≠ 0) → ENNReal.ofReal (f (x, x * t / lam)) /
      ENNReal.ofReal (f (x, x * t)) ≤ ENNReal.ofReal (f (y, y * t / lam)) / ENNReal.ofReal
      (f (y, y * t))) {lam₁ lam₂ t : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (ht : 0 < t)
    (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f lam₂ t) :
    scaleCondMedian1 f lam₁ t ≤ scaleCondMedian1 f lam₂ t :=
  let h01 := zero_lt_one.trans_le hlam₁
  scCross hf false h01 (h01.trans_le hlam₁₂) ht h1 h2 fun _ _ _ hxy ↦ scRatioCross hf false id
    (scPt_pos hf false) (fun _ hl _ ht _ _ hx ↦ hratio hl ht hx) h01 hlam₁₂ ht hxy
/-- Literal antitone likelihood-ratio comparison for `scaleCondMedian1` off `0 / 0` points. -/
theorem scaleCondMedian1_antitone_of_ratio (hratio : ∀ ⦃lam : ℝ⦄, 1 ≤ lam → ∀ ⦃t : ℝ⦄, 0 < t →
      ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → (f (x, x * t / lam) ≠ 0 ∨ f (x, x * t) ≠ 0) →
      (f (y, y * t / lam) ≠ 0 ∨ f (y, y * t) ≠ 0) → ENNReal.ofReal (f (y, y * t / lam)) /
      ENNReal.ofReal (f (y, y * t)) ≤ ENNReal.ofReal (f (x, x * t / lam)) / ENNReal.ofReal
      (f (x, x * t))) {lam₁ lam₂ t : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (ht : 0 < t)
    (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f lam₂ t) :
    scaleCondMedian1 f lam₂ t ≤ scaleCondMedian1 f lam₁ t :=
  let h01 := zero_lt_one.trans_le hlam₁
  scCross hf false (h01.trans_le hlam₁₂) h01 ht h2 h1 fun _ _ hx hxy ↦ by
    simpa only [mul_comm, one_div_one_div] using scRatioCross hf false (1 / ·)
      (fun h ↦ one_div_pos.1 (scPt_pos hf false h)) (fun _ hl _ ht _ _ ha hab h1' h2' ↦
        hratio hl ht (one_div_pos.2 (ha.trans_le hab)) (one_div_le_one_div_of_le ha hab) h2' h1')
      h01 hlam₁₂ ht (one_div_le_one_div_of_le hx hxy)
end Section4_1

section Section4_2
variable {f : ℝ × ℝ → ℝ} (hf : IsBivariatePosDensity f)
include hf

/-- Non-strict `1 / 2 ≤ GPN` lower bound for `scaleInvClamp`-shrunk estimators of `θ₂`. -/
theorem scale_second_shrinkage_gpn_ge_half {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) {ψ l : ℝ → ℝ}
    {u : ℝ → EReal} (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ : Measurable ψ) (hl : Measurable l)
    (hu : Measurable u) (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤
      scaleCondMedian2 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      (scaleCondMedian2 f lam t : EReal) ≤ u t) : ∀ θ ∈ orderedScaleSet, (1 / 2 : ℝ) ≤
      genPitmanNearness (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2))
        (fun p ↦ scaleInvClamp l u ψ (p.2 / p.1) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) θ :=
  fun _ hθ ↦ scGeHalf hf true hW hψ_pos hψ hl hu hlm hmu hθ

section
variable {W : ℝ → ℝ} (hW : IsGeneralScaleLoss W) (hW_cont : ContinuousAt W 1)
  (hmed : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
    HasStrictMedianNeighborhood (scaleCondMeasure2 f lam t) (scaleCondMedian2 f lam t))
include hW hW_cont hmed

/-- Flexible intermediate-estimator `IsGenPitmanNearerEverywhere` domination for `θ₂`. -/
theorem scale_second_cor_of_between {ξ ψ l : ℝ → ℝ} {u : ℝ → EReal} (hξ_pos : ∀ t > 0, 0 < ξ t)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian2 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → (scaleCondMedian2 f lam t : EReal) ≤ u t) (hbtw : ∀ t > 0, ξ t =
      ψ t ∨ (u t ≠ ⊤ ∧ ψ t < ξ t ∧ ξ t ≤ 1 / (u t).toReal) ∨ (0 < l t ∧ 1 / l t ≤ ξ t ∧ ξ t <
      ψ t)) (hne : ∀ θ ∈ orderedScaleSet, 0 < (bivariateScaleMeasure f θ).real {p | ξ (p.2 /
      p.1) ≠ ψ (p.2 / p.1)}) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦
      W (a / θ.2)) orderedScaleSet (fun p ↦ ξ (p.2 / p.1) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  scGtHalf hf true hW hW_cont hξ_pos hψ_pos hξ hψ hlm hmu hmed (fun _ _ t ht _ ↦ hbtw t ht) hne
/-- Strict GPN shrinkage domination for `θ₂` with finite positive bounds `l, u`. -/
theorem scale_second_shrinkage {ψ l u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u)
    (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian2 f lam t)
    (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤
      ψ (p.2 / p.1) ∧ ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) : IsGenPitmanNearerEverywhere
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet (fun p ↦ max
        (1 / u (p.2 / p.1)) (min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1))) * p.2)
      (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  scShrink hf true hW hW_cont hψ_pos hl_pos hψ hl hu hlm hmu hmed hp
/-- `IsGenPitmanNearer` form of `scale_second_shrinkage`. -/
theorem scale_second_shrinkage_nearer {ψ l u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hu : Measurable u)
    (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian2 f lam t)
    (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤
      ψ (p.2 / p.1) ∧ ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) : IsGenPitmanNearer
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet (fun p ↦ max
        (1 / u (p.2 / p.1)) (min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1))) * p.2)
      (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  (scale_second_shrinkage hf hW hW_cont hmed hψ_pos hl_pos hψ hl hu hlm hmu hp
    ).to_isGenPitmanNearer orderedScaleSet_nonempty
/-- Finite-bound intermediate-estimator GPN domination for `θ₂`. -/
theorem scale_second_cor {ξ ψ l u : ℝ → ℝ} (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hl : Measurable l)
    (hu : Measurable u) (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → l t ≤
      scaleCondMedian2 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      scaleCondMedian2 f lam t ≤ u t) (hlt : ∀ t > 0, ψ t < 1 / u t → ψ t < ξ t ∧ ξ t ≤ 1 / u t)
    (hgt : ∀ t > 0, 1 / l t < ψ t → 1 / l t ≤ ξ t ∧ ξ t < ψ t) (heq : ∀ t > 0, 1 / u t ≤ ψ t →
      ψ t ≤ 1 / l t → ξ t = ψ t) (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real
      {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1) ∧ ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ ξ (p.2 / p.1) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  scCorGen hf true hW hW_cont hξ_pos hψ_pos hξ hψ hlm (fun _ l _ t d ↦ eCoe (hmu _ l _ t d))
    hmed (fun t ht _ ↦ hlt t ht) (fun t ht _ ↦ hgt t ht) (fun t ht a b ↦ heq t ht (a (eTop _))
    (b (hl_pos t ht))) ((measurableSet_le (mDiv hu) hψ).inter (measurableSet_le hψ (mDiv hl)))
    (fun t ht a b ↦ ⟨a (eTop _), b (hl_pos t ht)⟩) hp
/-- Upper-bound (`l = 0`) intermediate-estimator GPN domination for `θ₂`. -/
theorem scale_second_cor_upper {ξ ψ u : ℝ → ℝ} (hξ_pos : ∀ t > 0, 0 < ξ t) (hψ_pos : ∀ t > 0,
    0 < ψ t) (hξ : Measurable ξ) (hψ : Measurable ψ) (hu : Measurable u) (hmu : ∀ lam ≥ 1,
      ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian2 f lam t ≤ u t) (hlt : ∀ t > 0, ψ t <
      1 / u t → ψ t < ξ t ∧ ξ t ≤ 1 / u t) (hge : ∀ t > 0, 1 / u t ≤ ψ t → ξ t = ψ t) (hp : ∀ θ ∈
      orderedScaleSet, (bivariateScaleMeasure f θ).real {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1)} <
      1) : IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2))
      orderedScaleSet (fun p ↦ ξ (p.2 / p.1) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  scCorGen hf true hW hW_cont hξ_pos hψ_pos hξ hψ (l := fun _ ↦ 0) (fun _ _ _ _ hd ↦
    (scPos hf true hd).le) (fun _ l _ t d ↦ eCoe (hmu _ l _ t d)) hmed (fun t ht _ ↦ hlt t ht)
    (fun _ _ h ↦ absurd h (lt_irrefl 0)) (fun t ht a _ ↦ hge t ht (a (eTop _))) (measurableSet_le
    (mDiv hu) hψ) (fun _ _ a _ ↦ a (eTop _)) hp
/-- Lower-bound (`u = ⊤`) intermediate-estimator GPN domination for `θ₂`. -/
theorem scale_second_cor_lower {ξ ψ l : ℝ → ℝ} (hξ_pos : ∀ t > 0, 0 < ξ t)
    (hψ_pos : ∀ t > 0, 0 < ψ t) (hl_pos : ∀ t > 0, 0 < l t) (hξ : Measurable ξ)
    (hψ : Measurable ψ) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      l t ≤ scaleCondMedian2 f lam t) (hgt : ∀ t > 0, 1 / l t < ψ t → 1 / l t ≤ ξ t ∧ ξ t < ψ t)
    (hle : ∀ t > 0, ψ t ≤ 1 / l t → ξ t = ψ t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ ξ (p.2 / p.1) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  scCorGen hf true hW hW_cont hξ_pos hψ_pos hξ hψ (u := fun _ ↦ ⊤) hlm (fun _ _ _ _ _ ↦ le_top)
    hmed (fun _ _ h ↦ absurd rfl h) (fun t ht _ ↦ hgt t ht) (fun t ht _ b ↦ hle t ht
    (b (hl_pos t ht))) (measurableSet_le hψ (mDiv hl)) (fun _ ht _ b ↦ b (hl_pos _ ht)) hp
/-- Strict GPN shrinkage domination for `θ₂` with upper bound `u` (`l = 0`). -/
theorem scale_second_shrinkage_upper {ψ u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t) (hψ : Measurable ψ)
    (hu : Measurable u) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      scaleCondMedian2 f lam t ≤ u t) (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real
      {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1)} < 1) : IsGenPitmanNearerEverywhere
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ max (1 / u (p.2 / p.1)) (ψ (p.2 / p.1)) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  scale_second_cor_upper hf hW hW_cont hmed (fun t ht ↦ (hψ_pos t ht).trans_le (le_max_right _ _))
    hψ_pos ((mDiv hu).max hψ) hψ hu hmu (fun _ _ h ↦ ⟨h.trans_le (le_max_left _ _),
      max_le le_rfl h.le⟩) (fun _ _ h ↦ max_eq_right h) hp
/-- `IsGenPitmanNearer` form of `scale_second_shrinkage_upper`. -/
theorem scale_second_shrinkage_upper_nearer {ψ u : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hψ : Measurable ψ) (hu : Measurable u) (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t →
      scaleCondMedian2 f lam t ≤ u t) (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real
      {p | 1 / u (p.2 / p.1) ≤ ψ (p.2 / p.1)} < 1) : IsGenPitmanNearer
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ max (1 / u (p.2 / p.1)) (ψ (p.2 / p.1)) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  (scale_second_shrinkage_upper hf hW hW_cont hmed hψ_pos hψ hu hmu hp
    ).to_isGenPitmanNearer orderedScaleSet_nonempty
/-- Strict GPN shrinkage domination for `θ₂` with positive lower bound `l` (`u = ⊤`). -/
theorem scale_second_shrinkage_lower {ψ l : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian2 f lam t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearerEverywhere (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1)) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  scale_second_cor_lower hf hW hW_cont hmed (fun t ht ↦ lt_min (hψ_pos t ht) (one_div_pos.2
    (hl_pos t ht))) hψ_pos hl_pos (hψ.min (mDiv hl)) hψ hl hlm (fun _ _ h ↦ ⟨le_min h.le le_rfl,
    (min_le_right _ _).trans_lt h⟩) (fun _ _ h ↦ min_eq_left h) hp
/-- `IsGenPitmanNearer` form of `scale_second_shrinkage_lower`. -/
theorem scale_second_shrinkage_lower_nearer {ψ l : ℝ → ℝ} (hψ_pos : ∀ t > 0, 0 < ψ t)
    (hl_pos : ∀ t > 0, 0 < l t) (hψ : Measurable ψ) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian2 f lam t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | ψ (p.2 / p.1) ≤ 1 / l (p.2 / p.1)} < 1) :
    IsGenPitmanNearer (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ min (ψ (p.2 / p.1)) (1 / l (p.2 / p.1)) * p.2) (fun p ↦ ψ (p.2 / p.1) * p.2) :=
  (scale_second_shrinkage_lower hf hW hW_cont hmed hψ_pos hl_pos hψ hl hlm hp
    ).to_isGenPitmanNearer orderedScaleSet_nonempty
/-- Shrinkage improvement over `X₂ / m₀₂` (in particular, `PNSEE`) under finite bounds. -/
theorem scale_second_pnsee_nearer {m₀₂ : ℝ} (hm₀₂ : 0 < m₀₂) {l u : ℝ → ℝ} (hl_pos : ∀ t > 0,
    0 < l t) (hl : Measurable l) (hu : Measurable u) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian2 f lam t) (hmu : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → scaleCondMedian2 f lam t ≤ u t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | l (p.2 / p.1) ≤ m₀₂ ∧ m₀₂ ≤ u (p.2 / p.1)} < 1) :
    IsGenPitmanNearer (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet (fun p ↦
      max (1 / u (p.2 / p.1)) (min (1 / m₀₂) (1 / l (p.2 / p.1))) * p.2) (fun p ↦ p.2 / m₀₂) := by
  simpa only [one_div_mul_eq_div] using scale_second_shrinkage_nearer hf hW hW_cont hmed
    (fun _ _ ↦ one_div_pos.2 hm₀₂) hl_pos measurable_const hl hu hlm hmu fun θ hθ ↦
    prInvBtw hf true hm₀₂ hl_pos hl hu hmu hθ (hp θ hθ)
/-- Upper-bound (`l = 0`) shrinkage improvement over `X₂ / m₀₂`. -/
theorem scale_second_pnsee_nearer_upper {m₀₂ : ℝ} (hm₀₂ : 0 < m₀₂) {u : ℝ → ℝ} (hu : Measurable u)
    (hmu : ∀ lam ≥ 1, ∀ t > 0, 0 < scaleDiffPDF f lam t → scaleCondMedian2 f lam t ≤ u t)
    (hp : ∀ θ ∈ orderedScaleSet, (bivariateScaleMeasure f θ).real {p | m₀₂ ≤ u (p.2 / p.1)} < 1) :
    IsGenPitmanNearer (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ max (1 / u (p.2 / p.1)) (1 / m₀₂) * p.2) (fun p ↦ p.2 / m₀₂) := by
  simpa only [one_div_mul_eq_div] using scale_second_shrinkage_upper_nearer hf hW hW_cont hmed
    (fun _ _ ↦ one_div_pos.2 hm₀₂) measurable_const hu hmu fun θ hθ ↦
    prInvHi hf true hm₀₂ hu hmu hθ (hp θ hθ)
/-- Lower-bound (`u = ⊤`) shrinkage improvement over `X₂ / m₀₂`. -/
theorem scale_second_pnsee_nearer_lower {m₀₂ : ℝ} (hm₀₂ : 0 < m₀₂) {l : ℝ → ℝ}
    (hl_pos : ∀ t > 0, 0 < l t) (hl : Measurable l) (hlm : ∀ lam ≥ 1, ∀ t > 0,
      0 < scaleDiffPDF f lam t → l t ≤ scaleCondMedian2 f lam t) (hp : ∀ θ ∈ orderedScaleSet,
      (bivariateScaleMeasure f θ).real {p | l (p.2 / p.1) ≤ m₀₂} < 1) : IsGenPitmanNearer
      (bivariateScaleMeasure f) (fun θ a ↦ W (a / θ.2)) orderedScaleSet
      (fun p ↦ min (1 / m₀₂) (1 / l (p.2 / p.1)) * p.2) (fun p ↦ p.2 / m₀₂) := by
  simpa only [one_div_mul_eq_div] using scale_second_shrinkage_lower_nearer hf hW hW_cont hmed
    (fun _ _ ↦ one_div_pos.2 hm₀₂) hl_pos measurable_const hl hlm fun θ hθ ↦
    prInvLo hf hm₀₂ hl_pos hl hθ (hp θ hθ)
end

/-- Cross-multiplied monotone likelihood-ratio comparison for `scaleCondMedian2`. -/
theorem scaleCondMedian2_monotone_of_crossMul {lam₁ lam₂ t : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (ht : 0 < t) (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f
      lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f (lam₂ * x / t, x) * f (lam₁ * y / t, y) ≤
      f (lam₂ * y / t, y) * f (lam₁ * x / t, x)) :
    scaleCondMedian2 f lam₁ t ≤ scaleCondMedian2 f lam₂ t :=
  scCross hf true hlam₁ hlam₂ ht h1 h2 hratio
/-- Cross-multiplied antitone likelihood-ratio comparison for `scaleCondMedian2`. -/
theorem scaleCondMedian2_antitone_of_crossMul {lam₁ lam₂ t : ℝ} (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (ht : 0 < t) (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f
      lam₂ t) (hratio : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → f (lam₂ * y / t, y) * f (lam₁ * x / t, x) ≤
      f (lam₂ * x / t, x) * f (lam₁ * y / t, y)) :
    scaleCondMedian2 f lam₂ t ≤ scaleCondMedian2 f lam₁ t :=
  scCross hf true hlam₂ hlam₁ ht h2 h1 fun _ _ hx hxy ↦ by
    simp only [scPt, Bool.cond_true]; linarith [hratio hx hxy]
/-- Literal monotone likelihood-ratio comparison for `scaleCondMedian2` off `0 / 0` points. -/
theorem scaleCondMedian2_monotone_of_ratio (hratio : ∀ ⦃lam : ℝ⦄, 1 ≤ lam → ∀ ⦃t : ℝ⦄, 0 < t →
      ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → (f (lam * x / t, x) ≠ 0 ∨ f (x / t, x) ≠ 0) →
      (f (lam * y / t, y) ≠ 0 ∨ f (y / t, y) ≠ 0) → ENNReal.ofReal (f (lam * x / t, x)) /
      ENNReal.ofReal (f (x / t, x)) ≤ ENNReal.ofReal (f (lam * y / t, y)) / ENNReal.ofReal
      (f (y / t, y))) {lam₁ lam₂ t : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (ht : 0 < t)
    (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f lam₂ t) :
    scaleCondMedian2 f lam₁ t ≤ scaleCondMedian2 f lam₂ t :=
  let h01 := zero_lt_one.trans_le hlam₁
  scCross hf true h01 (h01.trans_le hlam₁₂) ht h1 h2 fun _ _ _ hxy ↦ scRatioCross hf true id
    (scPt_pos hf true) (fun _ hl _ ht _ _ hx ↦ hratio hl ht hx) h01 hlam₁₂ ht hxy
/-- Literal antitone likelihood-ratio comparison for `scaleCondMedian2` off `0 / 0` points. -/
theorem scaleCondMedian2_antitone_of_ratio (hratio : ∀ ⦃lam : ℝ⦄, 1 ≤ lam → ∀ ⦃t : ℝ⦄, 0 < t →
      ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → (f (lam * x / t, x) ≠ 0 ∨ f (x / t, x) ≠ 0) →
      (f (lam * y / t, y) ≠ 0 ∨ f (y / t, y) ≠ 0) → ENNReal.ofReal (f (lam * y / t, y)) /
      ENNReal.ofReal (f (y / t, y)) ≤ ENNReal.ofReal (f (lam * x / t, x)) / ENNReal.ofReal
      (f (x / t, x))) {lam₁ lam₂ t : ℝ} (hlam₁ : 1 ≤ lam₁) (hlam₁₂ : lam₁ ≤ lam₂) (ht : 0 < t)
    (h1 : 0 < scaleDiffPDF f lam₁ t) (h2 : 0 < scaleDiffPDF f lam₂ t) :
    scaleCondMedian2 f lam₂ t ≤ scaleCondMedian2 f lam₁ t :=
  let h01 := zero_lt_one.trans_le hlam₁
  scCross hf true (h01.trans_le hlam₁₂) h01 ht h2 h1 fun _ _ hx hxy ↦ by
    simpa only [mul_comm, one_div_one_div] using scRatioCross hf true (1 / ·)
      (fun h ↦ one_div_pos.1 (scPt_pos hf true h)) (fun _ hl _ ht _ _ ha hab h1' h2' ↦
        hratio hl ht (one_div_pos.2 (ha.trans_le hab)) (one_div_le_one_div_of_le ha hab) h2' h1')
      h01 hlam₁₂ ht (one_div_le_one_div_of_le hx hxy)
end Section4_2
end Papers.arxiv_2209_10803
