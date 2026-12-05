module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07694.Equivalence
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Existence

/-!
# Expected Shortfall, Partial Multi-Marginal Optimal Transport, and Existence of Optimizers

This module formalizes Remarks 14 and 19 and Corollary 20 of Ennaji–Mérigot–Nenna–Pass, proving
the equivalence between Expected Shortfall maximization, multi-marginal partial optimal transport,
and $(d + 1)$-marginal optimal transport, together with the existence of optimal worst-case
couplings for bounded-above upper-semicontinuous outputs on Polish spaces in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2211.07694».esSpectrum`: the Expected Shortfall spectral function
  `t ↦ if 1 - m₀ ≤ t ∧ t ≤ 1 then m₀⁻¹ else 0`.
* `Papers.«arxiv-2211.07694».spectralMeasure_esSpectrum`: exact formula
  `spectralMeasure (esSpectrum m₀) = (1 - m₀) • δ₀ + m₀ • δ_{m₀⁻¹}`.
* `Papers.«arxiv-2211.07694».multiOTSupValue_esSpectrum_eq_partialOT` and
  `Papers.«arxiv-2211.07694».maxSpectralRisk_esSpectrum_eq_partialOT`: equivalence between
  Expected Shortfall maximization, $(d + 1)$-marginal optimal transport, and multi-marginal
  partial optimal transport.
* `Papers.«arxiv-2211.07694».exists_isMultiCoupling_isMinOn_shiftedQuantileRisk`: existence of a
  minimizer for the lower-semicontinuous shifted `(d + 1)`-marginal transport cost
  `x ↦ ENNReal.ofReal (x 0) * ENNReal.ofReal (M - b (tailCoords x))`.
* `Papers.«arxiv-2211.07694».exists_isOptimalRiskCoupling`: existence of an optimal worst-case
  risk coupling for bounded-above upper-semicontinuous outputs on Polish spaces (Corollary 20).

## Source correspondence

* Subsection 2.1 (`\label{rem:: expected shortfall -partial transport}`):
  `esSpectrum`, `spectralRiskMeasure_esSpectrum_eq_expectedShortfall`, `spectralMeasure_esSpectrum`.
* Section 3 (`\label{rem: partial transport is multi-marginal transport}`, Corollary 20):
  `isPartialMultiCoupling_tailMarginal_restrict`,
  `exists_isMultiCoupling_of_isPartialMultiCoupling`,
  `multiOTSupValue_esSpectrum_eq_partialOT`,
  `maxSpectralRisk_esSpectrum_eq_partialOT`,
  `exists_isMultiCoupling_isMinOn_shiftedQuantileRisk`,
  `exists_isOptimalRiskCoupling`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2211_07694

open scoped FinCases

/-! ### 1. Expected Shortfall and multi-marginal partial optimal transport (Remarks 14 & 19) -/

/-- The Expected Shortfall spectral weight `α_{m₀}(t) = m₀⁻¹ · 1_{[1 - m₀, 1]}(t)` at tail mass
`m₀ ∈ (0, 1]`. -/
def esSpectrum (m₀ t : ℝ) : ℝ :=
  if 1 - m₀ ≤ t ∧ t ≤ 1 then m₀⁻¹ else 0

lemma esSpectrum_def (m₀ : ℝ) :
    esSpectrum m₀ = fun t ↦ if 1 - m₀ ≤ t ∧ t ≤ 1 then m₀⁻¹ else 0 := by
  ext t; unfold esSpectrum; rfl

@[simp, grind =]
lemma esSpectrum_apply (m₀ t : ℝ) :
    esSpectrum m₀ t = if 1 - m₀ ≤ t ∧ t ≤ 1 then m₀⁻¹ else 0 := by
  unfold esSpectrum; rfl

/-- `esSpectrum m₀` coincides with `ProbabilityTheory.cvarSpectrum (1 - m₀)`. -/
theorem esSpectrum_eq_cvarSpectrum (m₀ : ℝ) :
    esSpectrum m₀ = ProbabilityTheory.cvarSpectrum (1 - m₀) := by
  ext t
  simp [esSpectrum_apply, ProbabilityTheory.cvarSpectrum_apply]

/-- For `m₀ ∈ (0, 1]`, `esSpectrum m₀` is a normalized bounded spectral function. -/
theorem isNormalizedBoundedSpectrum_esSpectrum {m₀ : ℝ} (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1) :
    IsNormalizedBoundedSpectrum (esSpectrum m₀) := by
  have h1 : 1 - m₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hm₀.2, sub_lt_self 1 hm₀.1⟩
  have hrs := ProbabilityTheory.isRiskSpectrum_cvarSpectrum h1
  rw [← esSpectrum_eq_cvarSpectrum, ProbabilityTheory.isRiskSpectrum_iff] at hrs
  refine isNormalizedBoundedSpectrum_iff.mpr ⟨isBoundedSpectralFunction_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · intro m hm
    by_cases hcond : 1 - m₀ ≤ m ∧ m ≤ 1
    · rw [esSpectrum_apply, ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
      exact inv_nonneg.mpr hm₀.1.le
    · rw [esSpectrum_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  · intro m₁ hm₁ m₂ hm₂ hle
    by_cases hc₁ : 1 - m₀ ≤ m₁ ∧ m₁ ≤ 1
    · have hc₂ : 1 - m₀ ≤ m₂ ∧ m₂ ≤ 1 := ⟨hc₁.1.trans hle, hm₂.2⟩
      rw [esSpectrum_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc₁ h,
        esSpectrum_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc₂ h]
    · rw [esSpectrum_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hc₁]
      by_cases hc₂ : 1 - m₀ ≤ m₂ ∧ m₂ ≤ 1
      · rw [esSpectrum_apply, ite_eq_left_iff.mpr fun h ↦ absurd hc₂ h]
        exact inv_nonneg.mpr hm₀.1.le
      · rw [esSpectrum_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hc₂]
  · exact hrs.2.2

/-- For `m₀ ∈ (0, 1]`, `esSpectrum m₀` is a bounded spectral function. -/
theorem isBoundedSpectralFunction_esSpectrum {m₀ : ℝ} (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1) :
    IsBoundedSpectralFunction (esSpectrum m₀) :=
  (isNormalizedBoundedSpectrum_iff.mp (isNormalizedBoundedSpectrum_esSpectrum hm₀)).1

/-- For `m₀ ∈ (0, 1]`, `ProbabilityTheory.spectralRiskMeasure (esSpectrum m₀) ν` equals
`ProbabilityTheory.expectedShortfall ν (1 - m₀)`. -/
theorem spectralRiskMeasure_esSpectrum_eq_expectedShortfall {m₀ : ℝ}
    (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1) (ν : Measure ℝ) :
    ProbabilityTheory.spectralRiskMeasure (esSpectrum m₀) ν =
      ProbabilityTheory.expectedShortfall ν (1 - m₀) := by
  have h1 : 1 - m₀ ∈ Set.Ico (0 : ℝ) 1 := ⟨sub_nonneg.mpr hm₀.2, sub_lt_self 1 hm₀.1⟩
  rw [esSpectrum_eq_cvarSpectrum,
    ProbabilityTheory.spectralRiskMeasure_cvarSpectrum_eq_expectedShortfall h1]

/-- For `m₀ ∈ (0, 1]`, the spectral measure of `esSpectrum m₀` is the two-atom measure
`(1 - m₀) δ₀ + m₀ δ_{m₀⁻¹}`. -/
theorem spectralMeasure_esSpectrum {m₀ : ℝ} (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1) :
    spectralMeasure (esSpectrum m₀) =
      ENNReal.ofReal (1 - m₀) • Measure.dirac 0 + ENNReal.ofReal m₀ • Measure.dirac m₀⁻¹ := by
  have hes_ind : esSpectrum m₀ = (Set.Icc (1 - m₀) 1).indicator (fun _ ↦ m₀⁻¹) := by
    ext t; simp [esSpectrum_apply, Set.indicator_apply, Set.mem_Icc]
  have hes_meas : Measurable (esSpectrum m₀) :=
    hes_ind ▸ measurable_const.indicator measurableSet_Icc
  ext s hs
  rw [spectralMeasure_def, Measure.map_apply hes_meas hs,
    Measure.restrict_apply (hs.preimage hes_meas), add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  let A : Set ℝ := Set.Ioo 0 (1 - m₀)
  let B : Set ℝ := Set.Ico (1 - m₀) 1 ∩ Set.Ioo 0 1
  have hAB_disj : Disjoint ((esSpectrum m₀ ⁻¹' s) ∩ A) ((esSpectrum m₀ ⁻¹' s) ∩ B) :=
    Set.disjoint_left.mpr fun t htA htB ↦ htA.2.2.not_ge htB.2.1.1
  have hAB_union : (esSpectrum m₀ ⁻¹' s) ∩ Set.Ioo (0 : ℝ) 1 =
      ((esSpectrum m₀ ⁻¹' s) ∩ A) ∪ ((esSpectrum m₀ ⁻¹' s) ∩ B) := by
    ext t
    simp only [A, B, Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
    constructor
    · rintro ⟨hts, ht0, ht1⟩
      rcases lt_or_ge t (1 - m₀) with ht | ht
      · exact Or.inl ⟨hts, ht0, ht⟩
      · exact Or.inr ⟨hts, ⟨ht, ht1⟩, ht0, ht1⟩
    · rintro (⟨hts, ht0, ht⟩ | ⟨hts, _, ht0, ht1⟩)
      · exact ⟨hts, ht0, ht.trans_le (by linarith [hm₀.1])⟩
      · exact ⟨hts, ht0, ht1⟩
  have hB_vol : volume B = ENNReal.ofReal m₀ := by
    rcases hm₀.2.eq_or_lt with rfl | hlt
    · have hB_eq : B = Set.Ioo (0 : ℝ) 1 := by
        ext t; simp only [B, sub_self, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1.le, h.2⟩, h⟩⟩
      rw [hB_eq, Real.volume_Ioo, sub_zero]
    · have hB_eq : B = Set.Ico (1 - m₀) 1 := by
        ext t; simp only [B, Set.mem_inter_iff, Set.mem_Ico, Set.mem_Ioo]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨by linarith [h.1], h.2⟩⟩⟩
      rw [hB_eq, Real.volume_Ico, sub_sub_cancel]
  have hA_val : volume ((esSpectrum m₀ ⁻¹' s) ∩ A) =
      ENNReal.ofReal (1 - m₀) * s.indicator 1 0 := by
    by_cases h0 : (0 : ℝ) ∈ s
    · have heq : (esSpectrum m₀ ⁻¹' s) ∩ A = A :=
        Set.inter_eq_right.mpr fun t ht ↦ by
          change esSpectrum m₀ t ∈ s
          rw [esSpectrum_apply]
          have hneg : ¬ (1 - m₀ ≤ t ∧ t ≤ 1) := fun hc ↦ ht.2.not_ge hc.1
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hneg]
          exact h0
      rw [heq, Real.volume_Ioo, sub_zero, Set.indicator_of_mem h0, Pi.one_apply, mul_one]
    · have heq : (esSpectrum m₀ ⁻¹' s) ∩ A = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t ⟨hts, ht⟩ ↦ by
          change esSpectrum m₀ t ∈ s at hts
          rw [esSpectrum_apply] at hts
          have hneg : ¬ (1 - m₀ ≤ t ∧ t ≤ 1) := fun hc ↦ ht.2.not_ge hc.1
          rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hneg] at hts
          exact h0 hts
      rw [heq, measure_empty, Set.indicator_of_notMem h0, mul_zero]
  have hB_val : volume ((esSpectrum m₀ ⁻¹' s) ∩ B) =
      ENNReal.ofReal m₀ * s.indicator 1 m₀⁻¹ := by
    by_cases hm : m₀⁻¹ ∈ s
    · have heq : (esSpectrum m₀ ⁻¹' s) ∩ B = B :=
        Set.inter_eq_right.mpr fun t ht ↦ by
          change esSpectrum m₀ t ∈ s
          rw [esSpectrum_apply]
          have hpos : 1 - m₀ ≤ t ∧ t ≤ 1 := ⟨ht.1.1, ht.1.2.le⟩
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hpos hc]
          exact hm
      rw [heq, hB_vol, Set.indicator_of_mem hm, Pi.one_apply, mul_one]
    · have heq : (esSpectrum m₀ ⁻¹' s) ∩ B = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t ⟨hts, ht⟩ ↦ by
          change esSpectrum m₀ t ∈ s at hts
          rw [esSpectrum_apply] at hts
          have hpos : 1 - m₀ ≤ t ∧ t ≤ 1 := ⟨ht.1.1, ht.1.2.le⟩
          rw [ite_eq_left_iff.mpr fun hc ↦ absurd hpos hc] at hts
          exact hm hts
      rw [heq, measure_empty, Set.indicator_of_notMem hm, mul_zero]
  rw [hAB_union, measure_union hAB_disj
      ((hs.preimage hes_meas).inter (measurableSet_Ico.inter measurableSet_Ioo)),
    hA_val, hB_val]

/-- **Partial transport reduction (`π ↦ γ_part`)**: for `m₀ ∈ (0, 1]` and any `(d + 1)`-marginal
coupling `π` of `augMarginals (esSpectrum m₀) μ`, restricting `π` to `{x | x 0 = m₀⁻¹}` and
projecting onto the `d` state coordinates yields a partial coupling of mass `m₀` with scaled
integral equal to `∫ effectiveSurplus b ∂π`. -/
theorem isPartialMultiCoupling_tailMarginal_restrict {d : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {m₀ : ℝ} (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b) {μ : ∀ j, Measure (X j)}
    {π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π (augMarginals (esSpectrum m₀) μ))
    (hb_int : Integrable b (tailMarginal π)) :
    let S := {x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i | x 0 = m₀⁻¹}
    IsPartialMultiCoupling m₀ μ (tailMarginal (π.restrict S) : Measure (∀ j, X j)) ∧
      Integrable b (tailMarginal (π.restrict S) : Measure (∀ j, X j)) ∧
      ∫ x, effectiveSurplus b x ∂π =
        m₀⁻¹ * ∫ z, b z ∂(tailMarginal (π.restrict S) : Measure (∀ j, X j)) := by
  intro S
  have hS_eq : S = headCoord ⁻¹' {m₀⁻¹} := by
    ext x
    simp only [S, Set.mem_ofPred_eq]
    rfl
  have hS_meas : MeasurableSet S := hS_eq ▸ measurable_headCoord (measurableSet_singleton m₀⁻¹)
  have hmap0 : π.map headCoord = spectralMeasure (esSpectrum m₀) := by
    rw [headCoord_eq_eval]
    exact (hπ.marginal_eq 0).trans (augMarginals_zero (esSpectrum m₀) μ)
  have hπS : π S = ENNReal.ofReal m₀ := by
    rw [hS_eq, ← Measure.map_apply measurable_headCoord (measurableSet_singleton m₀⁻¹), hmap0,
      spectralMeasure_esSpectrum hm₀, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton m₀⁻¹),
      Measure.dirac_apply' _ (measurableSet_singleton m₀⁻¹)]
    have h0ne : (0 : ℝ) ∉ ({m₀⁻¹} : Set ℝ) := by
      simp only [Set.mem_singleton_iff, ne_comm]
      exact inv_ne_zero hm₀.1.ne'
    rw [Set.indicator_of_notMem h0ne, Set.indicator_of_mem (Set.mem_singleton m₀⁻¹),
      Pi.one_apply, mul_zero, zero_add, mul_one]
  let γ_p : Measure (∀ j, X j) := tailMarginal (π.restrict S)
  have hγ_le : γ_p ≤ (tailMarginal π : Measure (∀ j, X j)) := by
    change (tailMarginal (π.restrict S) : Measure (∀ j, X j)) ≤
      (tailMarginal π : Measure (∀ j, X j))
    rw [tailMarginal_eq_map, tailMarginal_eq_map]
    exact Measure.map_mono Measure.restrict_le_self measurable_tailCoords
  have hpart : IsPartialMultiCoupling m₀ μ γ_p := by
    refine isPartialMultiCoupling_iff.mpr ⟨?_, fun j ↦ ?_⟩
    · dsimp [γ_p]
      rw [tailMarginal_eq_map, Measure.map_apply measurable_tailCoords MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ, hπS]
    · have hj : γ_p.map (Function.eval j) ≤
          (tailMarginal π : Measure (∀ j, X j)).map (Function.eval j) :=
        Measure.map_mono hγ_le (measurable_pi_apply j)
      exact hj.trans_eq ((isMultiCoupling_tailMarginal_aug hπ).marginal_eq j)
  have hb_part : Integrable b γ_p := hb_int.mono_measure hγ_le
  have hae_two : ∀ᵐ x ∂π, headCoord x = 0 ∨ headCoord x = m₀⁻¹ := by
    have h0_ae : ∀ᵐ r ∂(spectralMeasure (esSpectrum m₀)), r ∈ ({0, m₀⁻¹} : Set ℝ) := by
      rw [ae_iff, spectralMeasure_esSpectrum hm₀]
      have h1 : (0 : ℝ) ∉ ({0, m₀⁻¹} : Set ℝ)ᶜ := fun h ↦ h (Or.inl rfl)
      have h2 : m₀⁻¹ ∉ ({0, m₀⁻¹} : Set ℝ)ᶜ := fun h ↦ h (Or.inr rfl)
      have hset : MeasurableSet ({0, m₀⁻¹} : Set ℝ)ᶜ :=
        ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton m₀⁻¹)).compl
      change (ENNReal.ofReal (1 - m₀) • Measure.dirac (0 : ℝ) +
          ENNReal.ofReal m₀ • Measure.dirac m₀⁻¹) ({0, m₀⁻¹} : Set ℝ)ᶜ = 0
      rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hset, Measure.dirac_apply' _ hset,
        Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, mul_zero, add_zero]
    have hmp : MeasurePreserving headCoord π (spectralMeasure (esSpectrum m₀)) :=
      ⟨measurable_headCoord, hmap0⟩
    exact hmp.quasiMeasurePreserving.ae h0_ae
  have hae_ind : effectiveSurplus b =ᵐ[π] S.indicator (fun x ↦ m₀⁻¹ * b (tailCoords x)) := by
    filter_upwards [hae_two] with x hx
    rw [effectiveSurplus_eq_mul]
    rcases hx with hx0 | hxm
    · by_cases hxS : x ∈ S
      · have hxm' : headCoord x = m₀⁻¹ := by
          rw [hS_eq, Set.mem_preimage, Set.mem_singleton_iff] at hxS; exact hxS
        exact absurd (hx0.symm.trans hxm') (inv_ne_zero hm₀.1.ne').symm
      · rw [Set.indicator_of_notMem hxS]
        change headCoord x * b (tailCoords x) = 0
        rw [hx0, zero_mul]
    · have hxS : x ∈ S := by
        rw [hS_eq, Set.mem_preimage, Set.mem_singleton_iff]; exact hxm
      rw [Set.indicator_of_mem hxS]
      change headCoord x * b (tailCoords x) = m₀⁻¹ * b (tailCoords x)
      rw [hxm]
  have hint_val : ∫ x, effectiveSurplus b x ∂π = m₀⁻¹ * ∫ z, b z ∂γ_p := by
    rw [integral_congr_ae hae_ind, integral_indicator hS_meas, integral_const_mul]
    congr 1
    change ∫ x, b (tailCoords x) ∂(π.restrict S) = ∫ z, b z ∂γ_p
    dsimp [γ_p]
    rw [tailMarginal_eq_map]
    exact (integral_map measurable_tailCoords.aemeasurable hb.aestronglyMeasurable).symm
  exact ⟨hpart, hb_part, hint_val⟩

/-- **Partial transport lifting (`γ_part ↦ π`)**: for `m₀ ∈ (0, 1]`, probability marginals `μ`,
measurable `b`, and any partial multi-marginal coupling `γ_part` of mass `m₀` with
`Integrable b γ_part`, there exists a `(d + 1)`-marginal coupling `π` of
`augMarginals (esSpectrum m₀) μ` with `Integrable (effectiveSurplus b) π` and
`∫ x, effectiveSurplus b x ∂π = m₀⁻¹ * ∫ z, b z ∂γ_part`. -/
theorem exists_isMultiCoupling_of_isPartialMultiCoupling {d : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {m₀ : ℝ} (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    {γ_part : Measure (∀ j, X j)} (hpart : IsPartialMultiCoupling m₀ μ γ_part)
    (hb_part : Integrable b γ_part) :
    ∃ π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i),
      TauCeti.Measure.IsMultiCoupling π (augMarginals (esSpectrum m₀) μ) ∧
      Integrable (effectiveSurplus b) π ∧
      ∫ x, effectiveSurplus b x ∂π = m₀⁻¹ * ∫ z, b z ∂γ_part := by
  have hm0_le : 0 ≤ m₀ := hm₀.1.le
  obtain ⟨hmass, hdom⟩ := isPartialMultiCoupling_iff.mp hpart
  let emb : ℝ → (∀ j, X j) → ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i :=
    fun c z ↦ Fin.cons (α := Fin.cases (motive := fun _ ↦ Type) ℝ X) c z
  have hemb : ∀ c : ℝ, Measurable (emb c) := fun c ↦
    Measurable.of_eval fun i ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i
  have hsurp_meas : Measurable (effectiveSurplus b) := by
    rw [effectiveSurplus_eq_mul]; exact measurable_headCoord.mul (hb.comp measurable_tailCoords)
  rcases hm₀.2.eq_or_lt with rfl | hm₀_lt
  · let π := γ_part.map (emb 1)
    have hfull : ∀ j : Fin d, γ_part.map (Function.eval j) = μ j := by
      intro j
      let νj := γ_part.map (Function.eval j)
      have _ : IsFiniteMeasure νj := isFiniteMeasure_of_le (μ j) (hdom j)
      have huniv : (μ j - νj) Set.univ = 0 := by
        rw [Measure.sub_apply MeasurableSet.univ (hdom j), measure_univ,
          Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ,
          hmass, ENNReal.ofReal_one, tsub_self]
      have hzero : μ j - νj = 0 := Measure.measure_univ_eq_zero.mp huniv
      have hcancel := Measure.sub_add_cancel_of_le (hdom j)
      rw [hzero, zero_add] at hcancel
      exact hcancel
    have hmulti : TauCeti.Measure.IsMultiCoupling π (augMarginals (esSpectrum 1) μ) := by
      constructor; intro i; refine Fin.cases ?_ ?_ i
      · rw [augMarginals_zero, spectralMeasure_esSpectrum hm₀, sub_self, ENNReal.ofReal_zero,
          ENNReal.ofReal_one, zero_smul, zero_add, one_smul, inv_one]
        have h1 : π.map headCoord = Measure.dirac 1 := by
          dsimp [π]
          rw [Measure.map_map measurable_headCoord (hemb 1)]
          ext s hs
          rw [Measure.map_apply (measurable_headCoord.comp (hemb 1)) hs, Measure.dirac_apply' _ hs]
          by_cases h1s : (1 : ℝ) ∈ s
          · have hpre : ((headCoord ∘ emb 1) ⁻¹' s) = Set.univ :=
              Set.eq_univ_of_forall fun z ↦ by
                change headCoord (emb 1 z) ∈ s; rw [headCoord_finCons]; exact h1s
            rw [hpre, hmass, ENNReal.ofReal_one, Set.indicator_of_mem h1s, Pi.one_apply]
          · have hpre : ((headCoord ∘ emb 1) ⁻¹' s) = ∅ :=
              Set.eq_empty_of_forall_notMem fun z hz ↦ by
                change headCoord (emb 1 z) ∈ s at hz; rw [headCoord_finCons] at hz; exact h1s hz
            rw [hpre, measure_empty, Set.indicator_of_notMem h1s]
        rwa [← headCoord_eq_eval]
      · intro j
        rw [augMarginals_succ]
        have hj : π.map (fun x ↦ tailCoords x j) = μ j := by
          dsimp [π]
          have hproj : Measurable (fun x : ∀ i : Fin (d + 1), Fin.cases ℝ X i ↦ tailCoords x j) :=
            (measurable_pi_apply j).comp measurable_tailCoords
          have hcomp : (fun x ↦ tailCoords x j) ∘ emb 1 = Function.eval j := by
            ext z; change tailCoords (emb 1 z) j = z j; rw [tailCoords_finCons]
          rw [Measure.map_map hproj (hemb 1), hcomp]
          exact hfull j
        rwa [← tailCoords_eq_eval j]
    have hint : Integrable (effectiveSurplus b) π := by
      refine (integrable_map_measure hsurp_meas.aestronglyMeasurable (hemb 1).aemeasurable).mpr ?_
      have hcomp : (fun z ↦ effectiveSurplus b (emb 1 z)) = fun z ↦ (1 : ℝ)⁻¹ * b z := by
        ext z; rw [effectiveSurplus_eq_mul]
        change headCoord (emb 1 z) * b (tailCoords (emb 1 z)) = (1 : ℝ)⁻¹ * b z
        rw [headCoord_finCons, tailCoords_finCons, inv_one]
      change Integrable (fun z ↦ effectiveSurplus b (emb 1 z)) γ_part
      rw [hcomp]
      exact hb_part.const_mul (1 : ℝ)⁻¹
    have hval : ∫ x, effectiveSurplus b x ∂π = (1 : ℝ)⁻¹ * ∫ z, b z ∂γ_part := by
      rw [integral_map (hemb 1).aemeasurable hsurp_meas.aestronglyMeasurable, ← integral_const_mul]
      congr 1; ext z
      rw [effectiveSurplus_eq_mul]
      change headCoord (emb 1 z) * b (tailCoords (emb 1 z)) = (1 : ℝ)⁻¹ * b z
      rw [headCoord_finCons, tailCoords_finCons, inv_one]
    exact ⟨π, hmulti, hint, hval⟩
  · let w : ℝ≥0∞ := ENNReal.ofReal (1 - m₀)
    have hw_pos : 0 < w := ENNReal.ofReal_pos.mpr (sub_pos.mpr hm₀_lt)
    have hw_top : w ≠ ⊤ := ENNReal.ofReal_ne_top
    have hw_sum : w + ENNReal.ofReal m₀ = 1 := by
      dsimp [w]
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr hm₀_lt.le) hm0_le, sub_add_cancel,
        ENNReal.ofReal_one]
    let ν : ∀ j : Fin d, Measure (X j) := fun j ↦ w⁻¹ • (μ j - γ_part.map (Function.eval j))
    have hν_prob : ∀ j : Fin d, IsProbabilityMeasure (ν j) := by
      intro j
      let γj := γ_part.map (Function.eval j)
      have _ : IsFiniteMeasure γj := isFiniteMeasure_of_le (μ j) (hdom j)
      have hdiff_univ : (μ j - γj) Set.univ = w := by
        rw [Measure.sub_apply MeasurableSet.univ (hdom j), measure_univ,
          Measure.map_apply (measurable_pi_apply j) MeasurableSet.univ, Set.preimage_univ,
          hmass, ← hw_sum, ENNReal.add_sub_cancel_right ENNReal.ofReal_ne_top]
      exact ⟨by simp [ν, γj, hdiff_univ, ENNReal.inv_mul_cancel hw_pos.ne' hw_top]⟩
    let ρ : Measure (∀ j, X j) := w • Measure.pi ν
    let π := γ_part.map (emb m₀⁻¹) + ρ.map (emb 0)
    have hmulti : TauCeti.Measure.IsMultiCoupling π (augMarginals (esSpectrum m₀) μ) := by
      constructor; intro i; refine Fin.cases ?_ ?_ i
      · have h0 : π.map headCoord = spectralMeasure (esSpectrum m₀) := by
          have hspec : spectralMeasure (esSpectrum m₀) =
              ENNReal.ofReal m₀ • Measure.dirac m₀⁻¹ + w • Measure.dirac 0 := by
            rw [spectralMeasure_esSpectrum hm₀, add_comm]
          rw [hspec]
          dsimp [π]
          rw [Measure.map_add _ _ measurable_headCoord,
            Measure.map_map measurable_headCoord (hemb m₀⁻¹),
            Measure.map_map measurable_headCoord (hemb 0)]
          congr 1
          · ext s hs
            rw [Measure.map_apply (measurable_headCoord.comp (hemb m₀⁻¹)) hs, smul_apply,
              smul_eq_mul, Measure.dirac_apply' _ hs]
            by_cases hm : m₀⁻¹ ∈ s
            · have hpre : ((headCoord ∘ emb m₀⁻¹) ⁻¹' s) = Set.univ :=
                Set.eq_univ_of_forall fun z ↦ by
                  change headCoord (emb m₀⁻¹ z) ∈ s; rw [headCoord_finCons]; exact hm
              rw [hpre, hmass, Set.indicator_of_mem hm, Pi.one_apply, mul_one]
            · have hpre : ((headCoord ∘ emb m₀⁻¹) ⁻¹' s) = ∅ :=
                Set.eq_empty_of_forall_notMem fun z hz ↦ by
                  change headCoord (emb m₀⁻¹ z) ∈ s at hz; rw [headCoord_finCons] at hz
                  exact hm hz
              rw [hpre, measure_empty, Set.indicator_of_notMem hm, mul_zero]
          · ext s hs
            dsimp [ρ]
            rw [Measure.map_apply (measurable_headCoord.comp (hemb 0)) hs, smul_apply, smul_apply,
              smul_eq_mul, smul_eq_mul, Measure.dirac_apply' _ hs]
            by_cases h0s : (0 : ℝ) ∈ s
            · have hpre : ((headCoord ∘ emb 0) ⁻¹' s) = Set.univ :=
                Set.eq_univ_of_forall fun z ↦ by
                  change headCoord (emb 0 z) ∈ s; rw [headCoord_finCons]; exact h0s
              rw [hpre, measure_univ, Set.indicator_of_mem h0s, Pi.one_apply, mul_one]
            · have hpre : ((headCoord ∘ emb 0) ⁻¹' s) = ∅ :=
                Set.eq_empty_of_forall_notMem fun z hz ↦ by
                  change headCoord (emb 0 z) ∈ s at hz; rw [headCoord_finCons] at hz
                  exact h0s hz
              rw [hpre, measure_empty, Set.indicator_of_notMem h0s, mul_zero]
        rw [augMarginals_zero]
        rwa [← headCoord_eq_eval]
      · intro j
        have hj : π.map (fun x ↦ tailCoords x j) = μ j := by
          dsimp [π]
          have hproj : Measurable (fun x : ∀ i : Fin (d + 1), Fin.cases ℝ X i ↦ tailCoords x j) :=
            (measurable_pi_apply j).comp measurable_tailCoords
          rw [Measure.map_add _ _ hproj, Measure.map_map hproj (hemb m₀⁻¹),
            Measure.map_map hproj (hemb 0)]
          have hρj : ρ.map (Function.eval j) = μ j - γ_part.map (Function.eval j) := by
            dsimp [ρ]
            rw [Measure.map_smul _ (measurable_pi_apply j).aemeasurable,
              (TauCeti.Measure.isMultiCoupling_pi ν).marginal_eq j]
            dsimp [ν]
            rw [smul_smul, ENNReal.mul_inv_cancel hw_pos.ne' hw_top, one_smul]
          have h1 : (fun x ↦ tailCoords x j) ∘ emb m₀⁻¹ = Function.eval j := by
            ext z; change tailCoords (emb m₀⁻¹ z) j = z j; rw [tailCoords_finCons]
          have h2 : (fun x ↦ tailCoords x j) ∘ emb 0 = Function.eval j := by
            ext z; change tailCoords (emb 0 z) j = z j; rw [tailCoords_finCons]
          rw [h1, h2, hρj, add_comm]
          have _ : IsFiniteMeasure (γ_part.map (Function.eval j)) :=
            isFiniteMeasure_of_le (μ j) (hdom j)
          exact Measure.sub_add_cancel_of_le (hdom j)
        rw [augMarginals_succ]
        rwa [← tailCoords_eq_eval j]
    have hint1 : Integrable (effectiveSurplus b) (γ_part.map (emb m₀⁻¹)) := by
      refine (integrable_map_measure hsurp_meas.aestronglyMeasurable
        (hemb m₀⁻¹).aemeasurable).mpr ?_
      change Integrable (fun z ↦ effectiveSurplus b (emb m₀⁻¹ z)) γ_part
      have hfn : (fun z ↦ effectiveSurplus b (emb m₀⁻¹ z)) = fun z ↦ m₀⁻¹ * b z := by
        ext z; rw [effectiveSurplus_eq_mul]
        change headCoord (emb m₀⁻¹ z) * b (tailCoords (emb m₀⁻¹ z)) = _
        rw [headCoord_finCons, tailCoords_finCons]
      rw [hfn]; exact hb_part.const_mul m₀⁻¹
    have hint2 : Integrable (effectiveSurplus b) (ρ.map (emb 0)) := by
      refine (integrable_map_measure hsurp_meas.aestronglyMeasurable
        (hemb 0).aemeasurable).mpr ?_
      change Integrable (fun z ↦ effectiveSurplus b (emb 0 z)) ρ
      have hfn : (fun z ↦ effectiveSurplus b (emb 0 z)) = 0 := by
        ext z; rw [effectiveSurplus_eq_mul]
        change headCoord (emb 0 z) * b (tailCoords (emb 0 z)) = 0
        rw [headCoord_finCons, zero_mul]
      rw [hfn]; exact integrable_zero _ _ ρ
    have hval : ∫ x, effectiveSurplus b x ∂π = m₀⁻¹ * ∫ z, b z ∂γ_part := by
      rw [integral_add_measure hint1 hint2,
        integral_map (hemb m₀⁻¹).aemeasurable hsurp_meas.aestronglyMeasurable,
        integral_map (hemb 0).aemeasurable hsurp_meas.aestronglyMeasurable]
      have h0_int : ∫ z, effectiveSurplus b (emb 0 z) ∂ρ = 0 := by
        have hfn : (fun z ↦ effectiveSurplus b (emb 0 z)) = 0 := by
          ext z; rw [effectiveSurplus_eq_mul]
          change headCoord (emb 0 z) * b (tailCoords (emb 0 z)) = 0
          rw [headCoord_finCons, zero_mul]
        rw [hfn]
        exact integral_zero (∀ j, X j) ℝ
      rw [h0_int, add_zero, ← integral_const_mul]
      congr 1; ext z
      rw [effectiveSurplus_eq_mul]
      change headCoord (emb m₀⁻¹ z) * b (tailCoords (emb m₀⁻¹ z)) = m₀⁻¹ * b z
      rw [headCoord_finCons, tailCoords_finCons]
    exact ⟨π, hmulti, hint1.add_measure hint2, hval⟩

/-- **Equivalence between `(d + 1)`-marginal optimal transport for `esSpectrum m₀` and
multi-marginal partial optimal transport**: for `m₀ ∈ (0, 1]`, probability marginals `μ`,
measurable `b`, and integrability of `b` against all couplings of `μ`,
`multiOTSupValue (augMarginals (esSpectrum m₀) μ) (effectiveSurplus b)` equals the supremum of
`m₀⁻¹ * ∫ z, b z ∂γ` over partial multi-marginal couplings `γ` of mass `m₀`. -/
theorem multiOTSupValue_esSpectrum_eq_partialOT {d : ℕ} {X : Fin d → Type}
    [∀ j, MeasurableSpace (X j)] {m₀ : ℝ} (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1)
    {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    (hb_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ') :
    multiOTSupValue (augMarginals (esSpectrum m₀) μ) (effectiveSurplus b) =
      sSup ((fun γ ↦ m₀⁻¹ * ∫ z, b z ∂γ) ''
        {γ | IsPartialMultiCoupling m₀ μ γ ∧ Integrable b γ}) := by
  rw [multiOTSupValue_apply]
  refine csSup_eq_of_subset_forall_le ?_ ?_ ?_
  · let γ₀ : Measure (∀ j, X j) := ENNReal.ofReal m₀ • Measure.pi μ
    have hpart₀ : IsPartialMultiCoupling m₀ μ γ₀ := by
      refine isPartialMultiCoupling_iff.mpr ⟨by simp [γ₀], fun j ↦ ?_⟩
      dsimp [γ₀]
      rw [Measure.map_smul _ (measurable_pi_apply j).aemeasurable,
        (TauCeti.Measure.isMultiCoupling_pi μ).marginal_eq j]
      refine Measure.le_iff.mpr fun s _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
      calc ENNReal.ofReal m₀ * μ j s ≤ 1 * μ j s :=
            mul_le_mul_left (ENNReal.ofReal_le_one.mpr hm₀.2) (μ j s)
        _ = μ j s := one_mul _
    exact ⟨_, ⟨γ₀, ⟨hpart₀, (hb_int _ (TauCeti.Measure.isMultiCoupling_pi μ)).smul_measure
      ENNReal.ofReal_ne_top⟩, rfl⟩⟩
  · rintro _ ⟨γ_p, ⟨hpart, hb_p⟩, rfl⟩
    obtain ⟨π, hπ, hint, hval⟩ :=
      exists_isMultiCoupling_of_isPartialMultiCoupling hm₀ hb hpart hb_p
    exact ⟨π, ⟨hπ, hint⟩, hval⟩
  · rintro _ ⟨π, ⟨hπ, _⟩, rfl⟩
    have hb_tail : Integrable b (tailMarginal π : Measure (∀ j, X j)) :=
      hb_int _ (isMultiCoupling_tailMarginal_aug hπ)
    obtain ⟨hpart, hb_p, hval⟩ :=
      isPartialMultiCoupling_tailMarginal_restrict hm₀ hb hπ hb_tail
    exact ⟨_, ⟨_, ⟨hpart, hb_p⟩, rfl⟩, hval.le⟩

/-- **Equivalence between Expected Shortfall maximization and multi-marginal partial optimal
transport**: on Polish Borel spaces `X j` (`d ≥ 1`) with `m₀ ∈ (0, 1]`, probability marginals `μ`,
measurable `b`, and integrability of `b` against all couplings of `μ`,
`maxSpectralRisk (esSpectrum m₀) b μ` equals the multi-marginal partial optimal transport value
`sSup ((fun γ ↦ m₀⁻¹ * ∫ z, b z ∂γ) '' {γ | IsPartialMultiCoupling m₀ μ γ ∧ Integrable b γ})`. -/
theorem maxSpectralRisk_esSpectrum_eq_partialOT {d : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {m₀ : ℝ} (hm₀ : m₀ ∈ Set.Ioc (0 : ℝ) 1) {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    (hb_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ') :
    maxSpectralRisk (esSpectrum m₀) b μ =
      sSup ((fun γ ↦ m₀⁻¹ * ∫ z, b z ∂γ) ''
        {γ | IsPartialMultiCoupling m₀ μ γ ∧ Integrable b γ}) := by
  rw [← multiOTSupValue_eq_maxSpectralRisk (isBoundedSpectralFunction_esSpectrum hm₀) hb hb_int,
    multiOTSupValue_esSpectrum_eq_partialOT hm₀ hb hb_int]

/-! ### 2. Existence of optimizers on Polish spaces (Corollary 20) -/

private lemma lowerSemicontinuous_ennreal_ofReal_mul {Y : Type*} [TopologicalSpace Y]
    {u g : Y → ℝ} (hu : Continuous u) (hg : UpperSemicontinuous g) (M : ℝ) :
    LowerSemicontinuous (fun y ↦ ENNReal.ofReal (u y) * ENNReal.ofReal (M - g y)) := by
  intro y₀ r hr
  dsimp only at hr ⊢
  have hr_top : r ≠ ⊤ := (hr.trans_le (ENNReal.mul_lt_top
    ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).le).ne
  have hu_pos : 0 < u y₀ := by
    by_contra! hle
    simp [ENNReal.ofReal_of_nonpos hle] at hr
  have hg_pos : 0 < M - g y₀ := by
    by_contra! hle
    simp [ENNReal.ofReal_of_nonpos hle] at hr
  rw [← ENNReal.ofReal_mul hu_pos.le, ← ENNReal.ofReal_toReal hr_top] at hr
  change ENNReal.ofReal r.toReal < ENNReal.ofReal (u y₀ * (M - g y₀)) at hr
  rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hu_pos hg_pos)] at hr
  have hdiv1 : max 0 (r.toReal / u y₀) < M - g y₀ :=
    max_lt hg_pos ((div_lt_iff₀' hu_pos).mpr hr)
  obtain ⟨c, hmc, hcg⟩ := exists_between hdiv1
  have hc_pos : 0 < c := (le_max_left _ _).trans_lt hmc
  have hrc : r.toReal < u y₀ * c := (div_lt_iff₀' hu_pos).mp ((le_max_right _ _).trans_lt hmc)
  have hdiv2 : max 0 (r.toReal / c) < u y₀ :=
    max_lt hu_pos ((div_lt_iff₀ hc_pos).mpr hrc)
  obtain ⟨d, hmd, hdu⟩ := exists_between hdiv2
  have hd_pos : 0 < d := (le_max_left _ _).trans_lt hmd
  have hrdc : r.toReal < d * c := (div_lt_iff₀ hc_pos).mp ((le_max_right _ _).trans_lt hmd)
  have hev_u : ∀ᶠ y in 𝓝 y₀, d < u y := hu.tendsto y₀ (Ioi_mem_nhds hdu)
  have hev_g : ∀ᶠ y in 𝓝 y₀, g y < M - c := hg y₀ (M - c) (by linarith)
  filter_upwards [hev_u, hev_g] with y hyu hyg
  have hyM : c < M - g y := by linarith
  rw [← ENNReal.ofReal_mul (hd_pos.trans hyu).le, ← ENNReal.ofReal_toReal hr_top]
  change ENNReal.ofReal r.toReal < ENNReal.ofReal (u y * (M - g y))
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (hd_pos.trans hyu) (hc_pos.trans hyM))).mpr
    (hrdc.trans (mul_lt_mul'' hyu hyM hd_pos.le hc_pos.le))

/-- **Existence of an optimal `(d + 1)`-marginal transport plan for shifted bounded-above
upper-semicontinuous costs**: on Polish Borel spaces `X j`, for a bounded spectral function `α`
and an upper-semicontinuous output `b`, the nonnegative lower-semicontinuous cost
`c x = ENNReal.ofReal (x 0) * ENNReal.ofReal (M - b (tailCoords x))` attains its minimum over
`IsMultiCoupling · (augMarginals α μ)`. -/
theorem exists_isMultiCoupling_isMinOn_shiftedQuantileRisk {d : ℕ}
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) {b : (∀ j, X j) → ℝ}
    (hb : UpperSemicontinuous b) (M : ℝ)
    {μ : ∀ j, Measure (X j)} [hμ : ∀ j, IsProbabilityMeasure (μ j)] :
    ∃ π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i),
      TauCeti.Measure.IsMultiCoupling π (augMarginals α μ) ∧
      IsMinOn
        (fun π' ↦ ∫⁻ x, ENNReal.ofReal (headCoord x) * ENNReal.ofReal (M - b (tailCoords x)) ∂π')
        {π' | TauCeti.Measure.IsMultiCoupling π' (augMarginals α μ)} π := by
  let Y := ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i
  let c : Y → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (headCoord x) * ENNReal.ofReal (M - b (tailCoords x))
  have _ : ∀ i, IsProbabilityMeasure (augMarginals α μ i) := fun i ↦
    Fin.cases (motive := fun k ↦ IsProbabilityMeasure (augMarginals α μ k))
      (by rw [augMarginals_zero]; exact isProbabilityMeasure_spectralMeasure hα)
      (fun j ↦ by rw [augMarginals_succ]; exact hμ j) i
  have htight : ∀ i, IsTightMeasureSet {augMarginals α μ i} :=
    fun i ↦ MeasureTheory.isTightMeasureSet_singleton
  have hc : LowerSemicontinuous c :=
    lowerSemicontinuous_ennreal_ofReal_mul continuous_headCoord
      (hb.comp continuous_tailCoords) M
  exact TauCeti.exists_isMultiCoupling_isMinOn_lintegral htight hc

/-- **Existence of worst-case spectral risk couplings (Corollary 20)**: on Polish Borel spaces
`X j` (`d ≥ 1`), for a bounded spectral function `α`, probability marginals `μ`, and an
upper-semicontinuous output `b` bounded above by `M` whose integral is finite under every coupling
of `μ`, there exists an optimal risk coupling `γ` maximizing
`γ' ↦ ProbabilityTheory.spectralRiskMeasure α (γ'.map b)` among all couplings of `μ`, together
with a corresponding optimal `(d + 1)`-marginal transport plan `π` with `tailMarginal π = γ`. -/
theorem exists_isOptimalRiskCoupling {d : ℕ} [NeZero d]
    {X : Fin d → Type} [∀ j, TopologicalSpace (X j)] [∀ j, PolishSpace (X j)]
    [∀ j, MeasurableSpace (X j)] [∀ j, BorelSpace (X j)]
    {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) {b : (∀ j, X j) → ℝ}
    (hb : UpperSemicontinuous b) {M : ℝ} (hM : ∀ z, b z ≤ M)
    {μ : ∀ j, Measure (X j)} [∀ j, IsProbabilityMeasure (μ j)]
    (hb_int : ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ') :
    ∃ π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i),
      IsOptimalMultiPlan (augMarginals α μ) (effectiveSurplus b) π ∧
      IsOptimalRiskCoupling α b μ (tailMarginal π) := by
  obtain ⟨π, hπ, hmin⟩ := exists_isMultiCoupling_isMinOn_shiftedQuantileRisk hα hb M (μ := μ)
  let c : (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (headCoord x) * ENNReal.ofReal (M - b (tailCoords x))
  have h0_le : 0 ≤ α 0 := (isBoundedSpectralFunction_iff.mp hα).1 0 ⟨le_rfl, zero_le_one⟩
  have hspec_ae : ∀ᵐ r ∂(spectralMeasure α), 0 ≤ r ∧ r ≤ α 1 := by
    rw [spectralMeasure_def]
    refine (ae_map_iff hα.aemeasurable_restrict_Ioo
      (measurableSet_Ici.inter measurableSet_Iic)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with m hm
    have hmem := hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm)
    exact ⟨h0_le.trans hmem.1, hmem.2⟩
  have hlink : ∀ {ρ : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)},
      TauCeti.Measure.IsMultiCoupling ρ (augMarginals α μ) →
      (∫⁻ x, c x ∂ρ ≠ ⊤ ∧
        (∫⁻ x, c x ∂ρ).toReal = M * (∫ r, r ∂(spectralMeasure α)) -
          ∫ x, effectiveSurplus b x ∂ρ) := by
    intro ρ hρ
    have hprob0 : IsProbabilityMeasure (augMarginals α μ 0) := by
      rw [augMarginals_zero]; exact isProbabilityMeasure_spectralMeasure hα
    have _ : IsProbabilityMeasure ρ := hρ.isProbabilityMeasure 0
    have hγρ : TauCeti.Measure.IsMultiCoupling (tailMarginal ρ : Measure (∀ j, X j)) μ :=
      isMultiCoupling_tailMarginal_aug hρ
    have hb_ρ : Integrable b (tailMarginal ρ : Measure (∀ j, X j)) := hb_int _ hγρ
    have hsurp_ρ : Integrable (effectiveSurplus b) ρ :=
      integrable_effectiveSurplus hα hb.measurable hρ hb_ρ
    have hmap0 : ρ.map headCoord = spectralMeasure α := by
      rw [headCoord_eq_eval]
      exact (hρ.marginal_eq 0).trans (augMarginals_zero α μ)
    have hhead_int : Integrable (headCoord (X := X)) ρ := by
      have hid0 : Integrable id (spectralMeasure α) := by
        rw [spectralMeasure_def]
        exact Integrable.of_mem_Icc (α 0) (α 1) measurable_id.aemeasurable
          ((ae_map_iff hα.aemeasurable_restrict_Ioo measurableSet_Icc).mpr
            ((ae_restrict_mem measurableSet_Ioo).mono fun m hm ↦
              hα.mem_Icc_of_mem_Icc (Set.Ioo_subset_Icc_self hm)))
      exact (integrable_map_measure aestronglyMeasurable_id
        measurable_headCoord.aemeasurable).mp (hmap0 ▸ hid0)
    have hdiff_int : Integrable (fun x ↦ headCoord x * M - effectiveSurplus b x) ρ :=
      (hhead_int.mul_const M).sub hsurp_ρ
    have hae_nn : ∀ᵐ x ∂ρ, 0 ≤ headCoord x * M - effectiveSurplus b x := by
      have hmp : MeasurePreserving headCoord ρ (spectralMeasure α) := ⟨measurable_headCoord, hmap0⟩
      filter_upwards [hmp.quasiMeasurePreserving.ae hspec_ae] with x hx
      rw [effectiveSurplus_eq_mul, ← mul_sub]
      exact mul_nonneg hx.1 (sub_nonneg.mpr (hM (tailCoords x)))
    have hae_c : (fun x ↦ ENNReal.ofReal (headCoord x * M - effectiveSurplus b x)) =ᵐ[ρ] c := by
      have hmp : MeasurePreserving headCoord ρ (spectralMeasure α) := ⟨measurable_headCoord, hmap0⟩
      filter_upwards [hmp.quasiMeasurePreserving.ae hspec_ae] with x hx
      dsimp only [c]
      rw [effectiveSurplus_eq_mul, ← mul_sub, ENNReal.ofReal_mul hx.1]
    have hlint_eq : ∫⁻ x, c x ∂ρ =
        ∫⁻ x, ENNReal.ofReal (headCoord x * M - effectiveSurplus b x) ∂ρ :=
      (lintegral_congr_ae hae_c).symm
    have hfin_ofReal : ∫⁻ x, ENNReal.ofReal (headCoord x * M - effectiveSurplus b x) ∂ρ ≠ ⊤ :=
      (hasFiniteIntegral_iff_ofReal hae_nn).mp hdiff_int.hasFiniteIntegral |>.ne
    have hfin : ∫⁻ x, c x ∂ρ ≠ ⊤ := hlint_eq ▸ hfin_ofReal
    have htoReal : (∫⁻ x, c x ∂ρ).toReal =
        M * (∫ r, r ∂(spectralMeasure α)) - ∫ x, effectiveSurplus b x ∂ρ := by
      have hhead_map : ∫ a, headCoord a ∂ρ = ∫ r, r ∂(spectralMeasure α) := by
        rw [← hmap0]
        exact (integral_map (f := id) measurable_headCoord.aemeasurable
          aestronglyMeasurable_id).symm
      rw [hlint_eq, ← integral_eq_lintegral_of_nonneg_ae hae_nn hdiff_int.aestronglyMeasurable,
        integral_sub (hhead_int.mul_const M) hsurp_ρ, integral_mul_const M (headCoord (X := X)),
        mul_comm _ M, hhead_map]
    exact ⟨hfin, htoReal⟩
  have hopt : IsOptimalMultiPlan (augMarginals α μ) (effectiveSurplus b) π := by
    have hγπ : TauCeti.Measure.IsMultiCoupling (tailMarginal π : Measure (∀ j, X j)) μ :=
      isMultiCoupling_tailMarginal_aug hπ
    have hsurp_π : Integrable (effectiveSurplus b) π :=
      integrable_effectiveSurplus hα hb.measurable hπ (hb_int _ hγπ)
    refine isOptimalMultiPlan_iff.mpr ⟨hπ, hsurp_π, fun π' hπ' _ ↦ ?_⟩
    obtain ⟨_, hval_π⟩ := hlink hπ
    obtain ⟨hfin_π', hval_π'⟩ := hlink hπ'
    have hle_lint : ∫⁻ x, c x ∂π ≤ ∫⁻ x, c x ∂π' := hmin hπ'
    have hle_real : (∫⁻ x, c x ∂π).toReal ≤ (∫⁻ x, c x ∂π').toReal :=
      ENNReal.toReal_mono hfin_π' hle_lint
    rw [hval_π, hval_π'] at hle_real
    linarith
  exact ⟨π, hopt, ((isOptimalMultiPlan_iff_isOptimalRiskCoupling_and_monotone hα hb.measurable
    hb_int).mp hopt).2.1⟩

end Papers.arxiv_2211_07694
