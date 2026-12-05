module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul N. Patrone, Prajakta Bedekar, Nora
   Pisanic, Yukari C. Manabe, David L. Thomas, Christopher D. Heaney, Anthony J. Kearsley,
   "Optimal Decision Theory for Diagnostic Testing: Minimizing Indeterminate Classes with
   Applications to Saliva-Based SARS-CoV-2 Antibody Assays", arXiv:2202.00494 (v1),
   https://arxiv.org/abs/2202.00494. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00494.Defs
public import Papers.arxiv_2202_00494.BinaryOptimality
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bathtub Threshold Existence and Optimality (Lemma 1)

Formalizes the threshold equation, existence of the optimal bathtub threshold
$(Z_0, \mathcal{C})$, and Lemma 1 establishing global optimality of the bathtub hold-out
construction.

## Main declarations

- `isAtomless_mixtureMeasure`: atomlessness of the prevalence-weighted mixture measure $\mu_Q$.
- `thresholdNumerator_mono`, `thresholdNumerator_half_neg`, `thresholdNumerator_at_target_pos`,
  `thresholdNumerator_tendsto_left`, `thresholdNumeratorRight`, `thresholdNumeratorRight_def`,
  `thresholdNumerator_tendsto_right`, `thresholdNumerator_jump_eq`: monotonicity, boundary signs,
  one-sided limits, and jump identity for the threshold numerator functional.
- `exists_bathtubThreshold`: existence of $(Z_0, \mathcal{C})$ satisfying the target-accuracy
  constraint via Sierpiński's continuum-range theorem.
- `lemma1_bathtub_optimal`, `exists_optimal_bathtub_domains`,
  `lemma1_bathtub_optimal_of_nullSingleton`, `bathtub_holdoutMass_strict_lt`: Lemma 1 global
  optimality and strict suboptimality characterization.

## Source correspondence

Formalizes Section 3 (, Eqs. `\eqref{eq:optindeterminate}`–`\eqref{eq:zdef}`)
and Appendix A (, Lemma 1 and Eqs.
`\eqref{eq:lookconstraint}`–`\eqref{eq:probinequality}`) of
`antibody_holdout_4_01.tex` (`arXiv:2202.00494v1`).

## Formalization notes

See `README.md#formalization-notes` for proof-text discrepancies analyzed separately; the proofs
here avoid the proof-text issues in Appendix A by working directly with `thresholdNumerator` and
the excess-accuracy decomposition.
-/

public section

open InformationTheory MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2202_00494

section AtomlessMixture

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isAtomless_add_of_finite {μ₁ μ₂ : Measure Ω}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsAtomless μ₁] [IsAtomless μ₂] :
    IsAtomless (μ₁ + μ₂) where
  exists_lt_lt A hA hpos := by
    rw [add_apply] at hpos
    rcases eq_zero_or_pos (μ₁ A) with h1 | h1pos
    · obtain ⟨B, hB, hBA, hBpos, hBlt⟩ :=
        IsAtomless.exists_lt_lt (μ := μ₂) hA (by rwa [h1, zero_add] at hpos)
      refine ⟨B, hB, hBA, lt_of_lt_of_le hBpos (by rw [add_apply]; exact le_add_self), ?_⟩
      rw [add_apply, add_apply]
      calc μ₁ B + μ₂ B ≤ μ₁ A + μ₂ B := by gcongr
        _ < μ₁ A + μ₂ A := ENNReal.add_lt_add_left (measure_ne_top μ₁ A) hBlt
    · obtain ⟨B, hB, hBA, hBpos, hBlt⟩ := IsAtomless.exists_lt_lt (μ := μ₁) hA h1pos
      refine ⟨B, hB, hBA, lt_of_lt_of_le hBpos (by rw [add_apply]; exact le_self_add), ?_⟩
      rw [add_apply, add_apply]
      calc μ₁ B + μ₂ B ≤ μ₁ B + μ₂ A := by gcongr
        _ < μ₁ A + μ₂ A := ENNReal.add_lt_add_right (measure_ne_top μ₂ A) hBlt

/-- If $\mu_P$ and $\mu_N$ are atomless, then the prevalence-weighted mixture measure
$\mu_Q = p\mu_P + (1-p)\mu_N$ is also atomless. -/
theorem isAtomless_mixtureMeasure {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [IsAtomless (posMeasure μ P)] [IsAtomless (negMeasure μ N)] :
    IsAtomless (mixtureMeasure μ P N p) := by
  have := isProbabilityMeasure_posMeasure hP
  have := isProbabilityMeasure_negMeasure hN
  have : IsFiniteMeasure (ENNReal.ofReal p • posMeasure μ P) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsFiniteMeasure (ENNReal.ofReal (1 - p) • negMeasure μ N) := ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have : IsAtomless (ENNReal.ofReal p • posMeasure μ P) := IsAtomless.smul ENNReal.ofReal_ne_top
  have : IsAtomless (ENNReal.ofReal (1 - p) • negMeasure μ N) :=
    IsAtomless.smul ENNReal.ofReal_ne_top
  rw [mixtureMeasure_eq_add_smul hP.aemeasurable hN.aemeasurable hP.ae_nonneg hN.ae_nonneg
    hp0 hp1]
  exact isAtomless_add_of_finite

end AtomlessMixture

section PointwiseHelpers

variable {Ω : Type*}

private lemma localAccuracy_nonneg_at {P N : Ω → ℝ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (DP DN : Set Ω) {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) :
    0 ≤ localAccuracy P N p DP DN r := by
  have hQ : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  by_cases hrP : r ∈ DP
  · rw [localAccuracy_apply_pos hrP]
    exact div_nonneg (mul_nonneg hp0 hPr) hQ
  · by_cases hrN : r ∈ DN
    · rw [localAccuracy_apply_neg hrP hrN]
      exact div_nonneg (mul_nonneg (sub_nonneg.mpr hp1) hNr) hQ
    · rw [localAccuracy_apply_else hrP hrN]

private lemma localAccuracy_le_optLocalAccuracy_at {P N : Ω → ℝ} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (DP DN : Set Ω) {r : Ω} (hPr : 0 ≤ P r) (hNr : 0 ≤ N r) :
    localAccuracy P N p DP DN r ≤ optLocalAccuracy P N p r := by
  have hQ : 0 ≤ mixtureDensity P N p r := by
    rw [mixtureDensity_apply]
    exact add_nonneg (mul_nonneg hp0 hPr) (mul_nonneg (sub_nonneg.mpr hp1) hNr)
  rw [optLocalAccuracy_apply]
  by_cases hrP : r ∈ DP
  · rw [localAccuracy_apply_pos hrP]
    exact div_le_div_of_nonneg_right (le_max_left _ _) hQ
  · by_cases hrN : r ∈ DN
    · rw [localAccuracy_apply_neg hrP hrN]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hQ
    · rw [localAccuracy_apply_else hrP hrN]
      exact div_nonneg (le_max_of_le_left (mul_nonneg hp0 hPr)) hQ

end PointwiseHelpers

section ThresholdNumerator

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_optLocalAccuracy_mul {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Integrable (fun r ↦ optLocalAccuracy P N p r * mixtureDensity P N p r) μ := by
  refine integrableOn_univ.mp (setIntegral_mul_mixtureDensity hP hN hp0 hp1
    (aemeasurable_optLocalAccuracy hP.aemeasurable hN.aemeasurable p) ⟨1, ?_⟩ univ)
  filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
    optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma integrable_thresholdIntegrand {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : ℝ) :
    Integrable (fun r ↦ (optLocalAccuracy P N p r - X) * mixtureDensity P N p r) μ := by
  refine integrableOn_univ.mp (setIntegral_mul_mixtureDensity hP hN hp0 hp1
    ((aemeasurable_optLocalAccuracy hP.aemeasurable hN.aemeasurable p).sub aemeasurable_const)
    ⟨1 + |X|, ?_⟩ univ)
  filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
    optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith)

private lemma setIntegral_optLocal_sub_const_mul {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (c : ℝ) (A : Set Ω) :
    (∫ r in A, (optLocalAccuracy P N p r - c) * mixtureDensity P N p r ∂μ) =
      (∫ r in A, optLocalAccuracy P N p r * mixtureDensity P N p r ∂μ) -
        c * ∫ r in A, mixtureDensity P N p r ∂μ := by
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  rw [show (fun r ↦ (optLocalAccuracy P N p r - c) * mixtureDensity P N p r) =
      fun r ↦ optLocalAccuracy P N p r * mixtureDensity P N p r -
        c * mixtureDensity P N p r from funext fun _ ↦ by ring,
    integral_sub (integrable_optLocalAccuracy_mul hP hN hp0 hp1).integrableOn
      (hQ.integrable.integrableOn.const_mul c), integral_const_mul]

private lemma setIntegral_split_sdiff_inter {μ : Measure Ω} {g : Ω → ℝ} (hg : Integrable g μ)
    {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫ r in A, g r ∂μ) = (∫ r in A \ B, g r ∂μ) + ∫ r in A ∩ B, g r ∂μ := by
  have hdisj : Disjoint (A \ B) (A ∩ B) :=
    disjoint_sdiff_self_left.mono_right inter_subset_right
  have hu := setIntegral_union hdisj (hA.inter hB) hg.integrableOn hg.integrableOn
  rwa [sdiff_union_inter] at hu

private lemma setIntegral_mul_mixtureDensity_pos {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {g : Ω → ℝ} (hg_meas : AEMeasurable g μ) (hg_bdd : ∃ C, ∀ᵐ r ∂μ, |g r| ≤ C)
    {A : Set Ω} (hA : MeasurableSet A) (hA_pos : 0 < mixtureMeasure μ P N p A)
    (hg_pos : ∀ r ∈ A, 0 < g r) :
    0 < ∫ r in A, g r * mixtureDensity P N p r ∂μ := by
  have hint := setIntegral_mul_mixtureDensity hP hN hp0 hp1 hg_meas hg_bdd A
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hnn : 0 ≤ᵐ[μ.restrict A] fun r ↦ g r * mixtureDensity P N p r := by
    filter_upwards [ae_restrict_mem hA, ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    exact mul_nonneg (hg_pos r hr).le hQr
  have h_ge : 0 ≤ ∫ r in A, g r * mixtureDensity P N p r ∂μ := integral_nonneg_of_ae hnn
  refine lt_of_le_of_ne h_ge fun heq ↦ ?_
  have h_ae : (fun r ↦ g r * mixtureDensity P N p r) =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq.symm
  have hQ0 : ∀ᵐ r ∂μ.restrict A, mixtureDensity P N p r = 0 := by
    filter_upwards [h_ae, ae_restrict_mem hA] with r hr hrm
    exact (mul_eq_zero.mp hr).resolve_left (hg_pos r hrm).ne'
  have h_zero : mixtureMeasure μ P N p A = 0 := by
    rw [mixtureMeasure_def, withDensity_apply _ hA]
    have h0 : (fun r ↦ ENNReal.ofReal (mixtureDensity P N p r)) =ᵐ[μ.restrict A] 0 := by
      filter_upwards [hQ0] with r hr
      simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero]
      exact hr.le
    rw [lintegral_congr_ae h0]; simp
  exact hA_pos.ne' h_zero

/-- For thresholds $\zeta_1 \le \zeta_2 \le X$, `thresholdNumerator` is monotone nondecreasing. -/
theorem thresholdNumerator_mono {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {zeta1 zeta2 : ℝ} (h12 : zeta1 ≤ zeta2) (h2X : zeta2 ≤ X) :
    thresholdNumerator μ P N p X zeta1 ≤ thresholdNumerator μ P N p X zeta2 := by
  have hint := integrable_thresholdIntegrand hP hN hp0 hp1 X
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hZ := measurable_optLocalAccuracy hPm hNm p
  let d : Set Ω := {r | zeta1 ≤ optLocalAccuracy P N p r ∧ optLocalAccuracy P N p r < zeta2}
  have hd_meas : MeasurableSet d :=
    (measurableSet_le measurable_const hZ).inter (measurableSet_lt hZ measurable_const)
  have h_eq : {r | zeta1 ≤ optLocalAccuracy P N p r} =
      {r | zeta2 ≤ optLocalAccuracy P N p r} ∪ d := by
    ext r; simp only [d, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ (le_or_gt zeta2 _).imp id fun h2 ↦ ⟨h, h2⟩, fun h ↦ h.elim h12.trans And.left⟩
  have h_disj : Disjoint {r | zeta2 ≤ optLocalAccuracy P N p r} d :=
    disjoint_left.mpr fun _ hr2 hrd ↦ not_le_of_gt hrd.2 hr2
  have h_split := setIntegral_union h_disj hd_meas hint.integrableOn hint.integrableOn
  have h_nonpos : (∫ r in d, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem hd_meas, ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hr.2.le.trans h2X)) hQr
  rw [thresholdNumerator_def, thresholdNumerator_def, h_eq, h_split]
  linarith

/-- At $\zeta = 1/2$, `thresholdNumerator` is strictly negative whenever optimal unconstrained
binary classification has average accuracy strictly below $X$. -/
theorem thresholdNumerator_half_neg {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) {X : ℝ}
    (hX : avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) < X) :
    thresholdNumerator μ P N p X (1 / 2) < 0 := by
  have hint := integrable_thresholdIntegrand hP hN hp0 hp1 X
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hs : MeasurableSet {r | (1 / 2 : ℝ) ≤ optLocalAccuracy P N p r} :=
    measurableSet_le measurable_const (measurable_optLocalAccuracy hPm hNm p)
  have h_compl : (∫ r in {r | (1 / 2 : ℝ) ≤ optLocalAccuracy P N p r}ᶜ,
      (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem hs.compl, ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    rcases eq_or_lt_of_le hQr with h0 | hpos
    · rw [← h0, mul_zero]; rfl
    · exact (hr (optLocalAccuracy_ge_half hpos)).elim
  have h_full : thresholdNumerator μ P N p X (1 / 2) =
      ∫ r in univ, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := by
    rw [thresholdNumerator_def, setIntegral_univ]
    linarith [integral_add_compl hs hint]
  rw [h_full, setIntegral_optLocal_sub_const_mul hP hN hp0 hp1 X univ, setIntegral_univ,
    setIntegral_univ, ← optBinary_avgAccuracy_eq_integral hP hN hPm hNm hp0 hp1 hsplit,
    hQ.integral_eq_one, mul_one]
  linarith

private lemma thresholdNumerator_eq_level_add_gt {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X zeta : ℝ) :
    thresholdNumerator μ P N p X zeta =
      (∫ r in thresholdLevelSet P N p zeta,
        (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) +
        ∫ r in {r | zeta < optLocalAccuracy P N p r},
          (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := by
  have hint := integrable_thresholdIntegrand hP hN hp0 hp1 X
  have hR : MeasurableSet {r | zeta < optLocalAccuracy P N p r} :=
    measurableSet_lt measurable_const (measurable_optLocalAccuracy hPm hNm p)
  have h_eq : {r | zeta ≤ optLocalAccuracy P N p r} =
      thresholdLevelSet P N p zeta ∪ {r | zeta < optLocalAccuracy P N p r} := by
    ext r; simp only [mem_ofPred_eq, mem_union, mem_thresholdLevelSet_iff]
    exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
  have h_disj : Disjoint (thresholdLevelSet P N p zeta) {r | zeta < optLocalAccuracy P N p r} :=
    disjoint_left.mpr fun _ hr1 hr2 ↦
      ne_of_lt (mem_ofPred_eq.mp hr2) (mem_thresholdLevelSet_iff.mp hr1).symm
  rw [thresholdNumerator_def, h_eq]
  exact setIntegral_union h_disj hR hint.integrableOn hint.integrableOn

/-- At $\zeta = X$, `thresholdNumerator` is strictly positive whenever $\{Z^\star > X\}$ has
positive $\mu_Q$-measure. -/
theorem thresholdNumerator_at_target_pos {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p X : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hX_pos : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r}) :
    0 < thresholdNumerator μ P N p X X := by
  have hZ := measurable_optLocalAccuracy hPm hNm p
  have h_bdd : ∃ C, ∀ᵐ r ∂μ, |optLocalAccuracy P N p r - X| ≤ C := by
    refine ⟨1 + |X|, ?_⟩
    filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith)
  have h_pos := setIntegral_mul_mixtureDensity_pos hP hN hp0 hp1
    (hZ.sub measurable_const).aemeasurable h_bdd
    (measurableSet_lt measurable_const hZ) hX_pos fun _ hr ↦ sub_pos.mpr hr
  have h_zero : (∫ r in thresholdLevelSet P N p X,
      (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ by
      rw [mem_thresholdLevelSet_iff.mp hr, sub_self, zero_mul]
  rw [thresholdNumerator_eq_level_add_gt hP hN hPm hNm hp0 hp1 X X, h_zero, zero_add]
  exact h_pos

private lemma thresholdNumerator_tendsto_set {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X : ℝ) {a : ℕ → ℝ} {S : Set Ω} (hS : MeasurableSet S)
    (h_pt : ∀ r : Ω, Tendsto
      (fun n : ℕ ↦ {r | a n ≤ optLocalAccuracy P N p r}.indicator
        (fun x ↦ (optLocalAccuracy P N p x - X) * mixtureDensity P N p x) r)
      atTop (𝓝 (S.indicator
        (fun x ↦ (optLocalAccuracy P N p x - X) * mixtureDensity P N p x) r))) :
    Tendsto (fun n : ℕ ↦ thresholdNumerator μ P N p X (a n)) atTop
      (𝓝 (∫ r in S, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ)) := by
  have hint := integrable_thresholdIntegrand hP hN hp0 hp1 X
  have hZ := measurable_optLocalAccuracy hPm hNm p
  have hf_meas : Measurable (fun r ↦ (optLocalAccuracy P N p r - X) * mixtureDensity P N p r) :=
    (hZ.sub measurable_const).mul (measurable_mixtureDensity hPm hNm p)
  let f : Ω → ℝ := fun r ↦ (optLocalAccuracy P N p r - X) * mixtureDensity P N p r
  have h_tend := tendsto_integral_of_dominated_convergence (fun r ↦ ‖f r‖)
    (fun n ↦ (hf_meas.indicator (measurableSet_le measurable_const hZ)).aestronglyMeasurable)
    hint.norm (fun n ↦ ae_of_all _ fun r ↦ by
      by_cases hr : r ∈ {r | a n ≤ optLocalAccuracy P N p r}
      · rw [indicator_of_mem hr]
      · rw [indicator_of_notMem hr, norm_zero]; exact norm_nonneg _)
    (ae_of_all _ h_pt)
  have h_lhs : (fun n : ℕ ↦ ∫ r, {r | a n ≤ optLocalAccuracy P N p r}.indicator f r ∂μ) =
      (fun n : ℕ ↦ thresholdNumerator μ P N p X (a n)) := by
    ext n; rw [thresholdNumerator_def]
    exact integral_indicator (measurableSet_le measurable_const hZ)
  rwa [h_lhs, integral_indicator hS] at h_tend

/-- Left continuity of `thresholdNumerator` at every threshold $\zeta \in \mathbb{R}$. -/
theorem thresholdNumerator_tendsto_left {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X zeta : ℝ) :
    Tendsto (fun n : ℕ ↦ thresholdNumerator μ P N p X (zeta - 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (thresholdNumerator μ P N p X zeta)) := by
  rw [thresholdNumerator_def]
  refine thresholdNumerator_tendsto_set hP hN hPm hNm hp0 hp1 X
    (measurableSet_le measurable_const (measurable_optLocalAccuracy hPm hNm p)) fun r ↦ ?_
  rcases le_or_gt zeta (optLocalAccuracy P N p r) with hge | hlt
  · rw [indicator_of_mem (hge : r ∈ {r | zeta ≤ optLocalAccuracy P N p r})]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hmem : zeta - 1 / ((n : ℝ) + 1) ≤ optLocalAccuracy P N p r := by linarith
    symm; exact indicator_of_mem hmem _
  · rw [indicator_of_notMem (hlt.not_ge : r ∉ {r | zeta ≤ optLocalAccuracy P N p r})]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (sub_pos.mpr hlt))] with n hn
    symm; exact indicator_of_notMem (fun (h : zeta - 1 / ((n : ℝ) + 1) ≤ _) ↦ by linarith) _

/-- Right-limit threshold numerator functional
$F(\zeta^+) = \int_{\{\mathbf{r} : Z^\star(\mathbf{r}) > \zeta\}}
[Z^\star(\mathbf{r}) - X] Q(\mathbf{r})\,d\mu$. -/
noncomputable def thresholdNumeratorRight (μ : Measure Ω) (P N : Ω → ℝ)
    (p X zeta : ℝ) : ℝ :=
  ∫ r in {r | zeta < optLocalAccuracy P N p r},
    (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ

lemma thresholdNumeratorRight_def (μ : Measure Ω) (P N : Ω → ℝ) (p X zeta : ℝ) :
    thresholdNumeratorRight μ P N p X zeta =
      ∫ r in {r | zeta < optLocalAccuracy P N p r},
        (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := (rfl)

/-- Right limit of `thresholdNumerator` at every threshold $\zeta \in \mathbb{R}$. -/
theorem thresholdNumerator_tendsto_right {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X zeta : ℝ) :
    Tendsto (fun n : ℕ ↦ thresholdNumerator μ P N p X (zeta + 1 / ((n : ℝ) + 1)))
      atTop (𝓝 (thresholdNumeratorRight μ P N p X zeta)) := by
  rw [thresholdNumeratorRight_def]
  refine thresholdNumerator_tendsto_set hP hN hPm hNm hp0 hp1 X
    (measurableSet_lt measurable_const (measurable_optLocalAccuracy hPm hNm p)) fun r ↦ ?_
  rcases lt_or_ge zeta (optLocalAccuracy P N p r) with hlt | hle
  · rw [indicator_of_mem (hlt : r ∈ {r | zeta < optLocalAccuracy P N p r})]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (sub_pos.mpr hlt))] with n hn
    have hmem : zeta + 1 / ((n : ℝ) + 1) ≤ optLocalAccuracy P N p r := by linarith
    symm; exact indicator_of_mem hmem _
  · rw [indicator_of_notMem (hle.not_gt : r ∉ {r | zeta < optLocalAccuracy P N p r})]
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    symm; exact indicator_of_notMem (fun (h : zeta + 1 / ((n : ℝ) + 1) ≤ _) ↦ by linarith) _

/-- Exact jump formula relating `thresholdNumerator` and `thresholdNumeratorRight` across the
level set $\mathcal{S}(\zeta) = \{Z^\star = \zeta\}$. -/
theorem thresholdNumerator_jump_eq {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (X zeta : ℝ) :
    thresholdNumeratorRight μ P N p X zeta - thresholdNumerator μ P N p X zeta =
      (X - zeta) * (mixtureMeasure μ P N p).real (thresholdLevelSet P N p zeta) := by
  have hS := measurableSet_thresholdLevelSet hPm hNm p zeta
  have h_split := thresholdNumerator_eq_level_add_gt hP hN hPm hNm hp0 hp1 X zeta
  rw [← thresholdNumeratorRight_def] at h_split
  have h_lvl : (∫ r in thresholdLevelSet P N p zeta,
      (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) =
      (zeta - X) * (mixtureMeasure μ P N p).real (thresholdLevelSet P N p zeta) := by
    rw [mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hS, ← integral_const_mul]
    exact setIntegral_congr_fun hS fun r hr ↦ by rw [mem_thresholdLevelSet_iff.mp hr]
  linarith

end ThresholdNumerator

section BathtubExistenceAndOptimality

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma bathtub_classified_sdiff_eq {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) (z0 : ℝ) (C : Set Ω) :
    bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C =
      {r | z0 ≤ optLocalAccuracy P N p r} \ C := by
  rw [bathtub_classified_union_eq z0 C hsplit]
  ext r
  simp only [mem_compl_iff, mem_bathtubHoldout_iff, Set.mem_sdiff, mem_ofPred_eq, not_or, not_lt]

private lemma le_optLocalAccuracy_of_mem_bathtub {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) {z0 : ℝ} {C : Set Ω} {r : Ω}
    (hr : r ∈ bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C) :
    z0 ≤ optLocalAccuracy P N p r := by
  rw [bathtub_classified_sdiff_eq hsplit z0 C] at hr
  exact hr.1

private lemma optLocalAccuracy_le_of_notMem_bathtub {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) {z0 : ℝ} {C : Set Ω}
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) {r : Ω}
    (hr : r ∉ bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C) :
    optLocalAccuracy P N p r ≤ z0 := by
  rw [bathtub_classified_union_eq z0 C hsplit, mem_compl_iff, not_not,
    mem_bathtubHoldout_iff] at hr
  exact hr.elim le_of_lt fun hrC ↦ (mem_thresholdLevelSet_iff.mp (hC_sub hrC)).le

private lemma localAccuracy_bathtub_eq {P N : Ω → ℝ} {p : ℝ} {Zp Zn : Set Ω}
    (hsplit : IsBinaryTieSplit P N p Zp Zn) (z0 : ℝ) (C : Set Ω) {r : Ω}
    (hr : r ∈ bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C) :
    localAccuracy P N p (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) r =
      optLocalAccuracy P N p r := by
  rw [← localAccuracy_optBinary_eq hsplit r]
  rcases hr with hrP | hrN
  · exact (localAccuracy_apply_pos hrP).trans
      (localAccuracy_apply_pos (mem_bathtubPos_iff.mp hrP).1).symm
  · have hrN_bin : r ∈ optBinaryNeg P N p Zn := (mem_bathtubNeg_iff.mp hrN).1
    have hrP_not_bin : r ∉ optBinaryPos P N p Zp :=
      (disjoint_optBinary hsplit).notMem_of_mem_right hrN_bin
    have hrP_not : r ∉ bathtubPos P N p Zp z0 C := fun h ↦ hrP_not_bin (mem_bathtubPos_iff.mp h).1
    exact (localAccuracy_apply_neg hrP_not hrN).trans
      (localAccuracy_apply_neg hrP_not_bin hrN_bin).symm

private lemma bathtub_meetsAccuracyTarget_iff {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) (X z0 : ℝ) {C : Set Ω}
    (hC_meas : MeasurableSet C) :
    MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) ↔
      (∫ r in bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C,
        (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) = 0 := by
  have hdom := isClassificationDomains_bathtub hP hN hPm hNm hsplit z0 hC_meas
  have h_inter := hdom.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable
    hP.ae_nonneg hN.ae_nonneg hp0 hp1
  have h_acc := integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1
    hdom.measurable_pos hdom.measurable_neg h_inter
  have h_congr := setIntegral_congr_fun (μ := μ) (hdom.measurable_pos.union hdom.measurable_neg)
    fun r hr ↦ show localAccuracy P N p (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) r *
        mixtureDensity P N p r = optLocalAccuracy P N p r * mixtureDensity P N p r by
      rw [localAccuracy_bathtub_eq hsplit z0 C hr]
  rw [meetsAccuracyTarget_iff, ← h_acc, h_congr,
    setIntegral_optLocal_sub_const_mul hP hN hp0 hp1 X _, sub_eq_zero]

/-- Existence of the bathtub threshold $(Z_0, \mathcal{C})$ satisfying the target-accuracy
constraint `\eqref{eq:constraint}` and Eq. `\eqref{eq:zdef}`. -/
theorem exists_bathtubThreshold {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [IsAtomless (posMeasure μ P)] [IsAtomless (negMeasure μ N)]
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) {X : ℝ}
    (hX_lt : avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) < X)
    (hX_pos : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r}) :
    ∃ z0 ∈ Ico (1 / 2 : ℝ) X, ∃ C ⊆ thresholdLevelSet P N p z0, MeasurableSet C ∧
      (0 < ∫ r in bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C,
        mixtureDensity P N p r ∂μ) ∧
      MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) ∧
      avgAccuracy μ P N p (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) = X := by
  have h_half_lt_X : (1 / 2 : ℝ) < X :=
    lt_of_le_of_lt (optBinary_avgAccuracy_ge_half hP hN hPm hNm hp0 hp1 hsplit) hX_lt
  let S : Set ℝ := {zeta ∈ Icc (1 / 2 : ℝ) X | thresholdNumerator μ P N p X zeta < 0}
  have h_half_mem : (1 / 2 : ℝ) ∈ S := ⟨⟨le_rfl, h_half_lt_X.le⟩,
    thresholdNumerator_half_neg hP hN hPm hNm hp0 hp1 hsplit hX_lt⟩
  have hS_ne : S.Nonempty := ⟨1 / 2, h_half_mem⟩
  have hS_bdd : BddAbove S := ⟨X, fun _ h ↦ h.1.2⟩
  let z0 : ℝ := sSup S
  have hz0_ge : 1 / 2 ≤ z0 := le_csSup hS_bdd h_half_mem
  have hz0_le : z0 ≤ X := csSup_le hS_ne fun _ h ↦ h.1.2
  have hz0_num_le : thresholdNumerator μ P N p X z0 ≤ 0 := by
    refine le_of_tendsto (thresholdNumerator_tendsto_left hP hN hPm hNm hp0 hp1 X z0)
      (Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨zeta, hzeta_mem, hlt_zeta⟩ := exists_lt_of_lt_csSup hS_ne (sub_lt_self z0 hpos)
    exact (thresholdNumerator_mono hP hN hPm hNm hp0 hp1 hlt_zeta.le hzeta_mem.1.2).trans
      hzeta_mem.2.le
  have hz0_lt_X : z0 < X := lt_of_le_of_ne hz0_le fun heq ↦ by
    have hpos := thresholdNumerator_at_target_pos hP hN hPm hNm hp0 hp1 hX_pos
    rw [heq] at hz0_num_le; linarith
  have hz0_right_nonneg : 0 ≤ thresholdNumeratorRight μ P N p X z0 := by
    refine ge_of_tendsto (thresholdNumerator_tendsto_right hP hN hPm hNm hp0 hp1 X z0) ?_
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds (sub_pos.mpr hz0_lt_X))] with n hn
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    by_contra hneg; push Not at hneg
    linarith [le_csSup hS_bdd (⟨⟨by linarith, by linarith⟩, hneg⟩ :
      z0 + 1 / ((n : ℝ) + 1) ∈ S)]
  let m : ℝ := -thresholdNumerator μ P N p X z0 / (X - z0)
  have hXz0 : 0 < X - z0 := sub_pos.mpr hz0_lt_X
  have hm_nn : 0 ≤ m := div_nonneg (neg_nonneg.mpr hz0_num_le) hXz0.le
  have h_jump := thresholdNumerator_jump_eq hP hN hPm hNm hp0 hp1 X z0
  have hm_le : m ≤ (mixtureMeasure μ P N p).real (thresholdLevelSet P N p z0) := by
    rw [div_le_iff₀ hXz0]; nlinarith
  have := isProbabilityMeasure_mixtureMeasure hP hN hp0 hp1
  have := isAtomless_mixtureMeasure hP hN hp0 hp1
  have hm_enn : ENNReal.ofReal m ≤ mixtureMeasure μ P N p (thresholdLevelSet P N p z0) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (mixtureMeasure μ P N p) _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hm_le
  obtain ⟨C, hC_meas, hC_sub, hC_eq⟩ := IsAtomless.exists_subset_measure_eq
    (measurableSet_thresholdLevelSet hPm hNm p z0) hm_enn
  let DPstar := bathtubPos P N p Zp z0 C
  let DNstar := bathtubNeg P N p Zn z0 C
  have hDstar_eq : DPstar ∪ DNstar = {r | z0 ≤ optLocalAccuracy P N p r} \ C :=
    bathtub_classified_sdiff_eq hsplit z0 C
  have hdom := isClassificationDomains_bathtub hP hN hPm hNm hsplit z0 hC_meas
  have h_sub_pos : {r | X < optLocalAccuracy P N p r} ⊆ DPstar ∪ DNstar := fun r hr ↦ by
    rw [hDstar_eq, Set.mem_sdiff, mem_ofPred_eq]
    refine ⟨hz0_lt_X.le.trans hr.le, fun hrC ↦ ?_⟩
    linarith [mem_thresholdLevelSet_iff.mp (hC_sub hrC), mem_ofPred_eq.mp hr]
  have h_mass_pos : 0 < ∫ r in DPstar ∪ DNstar, mixtureDensity P N p r ∂μ := by
    rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1
        (hdom.measurable_pos.union hdom.measurable_neg), measureReal_def]
    exact ENNReal.toReal_pos (hX_pos.trans_le (measure_mono h_sub_pos)).ne' (measure_ne_top _ _)
  have h_C_int : (∫ r in C, mixtureDensity P N p r ∂μ) = m := by
    rw [← mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 hC_meas, measureReal_def, hC_eq,
      ENNReal.toReal_ofReal hm_nn]
  have h_C_num : (∫ r in C, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) =
      thresholdNumerator μ P N p X z0 := by
    have h_congr : (∫ r in C, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) =
        (z0 - X) * ∫ r in C, mixtureDensity P N p r ∂μ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun hC_meas fun r hr ↦ by
        rw [mem_thresholdLevelSet_iff.mp (hC_sub hr)]
    rw [h_congr, h_C_int]; dsimp only [m]; field_simp [hXz0.ne']; ring
  have h_split_num : thresholdNumerator μ P N p X z0 =
      (∫ r in DPstar ∪ DNstar, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ) +
        ∫ r in C, (optLocalAccuracy P N p r - X) * mixtureDensity P N p r ∂μ := by
    have hint := integrable_thresholdIntegrand hP hN hp0 hp1 X
    have h_union : (DPstar ∪ DNstar) ∪ C = {r | z0 ≤ optLocalAccuracy P N p r} := by
      rw [hDstar_eq, sdiff_union_of_subset]
      exact fun r hrC ↦ (mem_thresholdLevelSet_iff.mp (hC_sub hrC)).ge
    rw [thresholdNumerator_def, ← h_union]
    exact setIntegral_union (hDstar_eq ▸ disjoint_sdiff_self_left) hC_meas
      hint.integrableOn hint.integrableOn
  have h_target : MeetsAccuracyTarget μ P N p X DPstar DNstar :=
    (bathtub_meetsAccuracyTarget_iff hP hN hPm hNm hp0 hp1 hsplit X z0 hC_meas).mpr (by linarith)
  have h_inter := hdom.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable
    hP.ae_nonneg hN.ae_nonneg hp0 hp1
  exact ⟨z0, ⟨hz0_ge, hz0_lt_X⟩, C, hC_sub, hC_meas, h_mass_pos, h_target,
    (meetsAccuracyTarget_iff_avgAccuracy_eq hP hN hp0 hp1
      hdom.measurable_pos hdom.measurable_neg h_inter h_mass_pos).mp h_target⟩

private lemma holdoutMass_diff_decomp {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn)
    {X z0 : ℝ} {C : Set Ω} (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_target_star :
      MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C))
    {DP DN Dh : Set Ω} (hdom : IsClassificationDomains μ P N DP DN Dh)
    (h_target : MeetsAccuracyTarget μ P N p X DP DN) :
    (X - z0) * (holdoutMass μ P N p Dh - holdoutMass μ P N p (bathtubHoldout P N p z0 C)) =
      (∫ r in (bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C) \ (DP ∪ DN),
        (optLocalAccuracy P N p r - z0) * mixtureDensity P N p r ∂μ) +
      (∫ r in (DP ∪ DN) \ (bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C),
        (z0 - optLocalAccuracy P N p r) * mixtureDensity P N p r ∂μ) +
      (∫ r in DP ∪ DN,
        (optLocalAccuracy P N p r - localAccuracy P N p DP DN r) *
          mixtureDensity P N p r ∂μ) ∧
    0 ≤ (∫ r in (bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C) \ (DP ∪ DN),
      (optLocalAccuracy P N p r - z0) * mixtureDensity P N p r ∂μ) ∧
    0 ≤ (∫ r in (DP ∪ DN) \ (bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C),
      (z0 - optLocalAccuracy P N p r) * mixtureDensity P N p r ∂μ) ∧
    0 ≤ (∫ r in DP ∪ DN,
      (optLocalAccuracy P N p r - localAccuracy P N p DP DN r) *
        mixtureDensity P N p r ∂μ) := by
  let Dstar := bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C
  let D := DP ∪ DN
  have hQ := isProbDensity_mixtureDensity hP hN hp0 hp1
  have hdom_star := isClassificationDomains_bathtub hP hN hPm hNm hsplit z0 hC_meas
  have hDstar_meas := hdom_star.measurable_pos.union hdom_star.measurable_neg
  have hD_meas := hdom.measurable_pos.union hdom.measurable_neg
  have h_hold : holdoutMass μ P N p Dh - holdoutMass μ P N p (bathtubHoldout P N p z0 C) =
      (∫ r in Dstar, mixtureDensity P N p r ∂μ) - ∫ r in D, mixtureDensity P N p r ∂μ := by
    rw [holdoutMass_eq_one_sub hP hN hp0 hp1 hdom,
      holdoutMass_eq_one_sub hP hN hp0 hp1 hdom_star]; ring
  have hint_g := integrable_thresholdIntegrand hP hN hp0 hp1 z0
  have h_split_Dstar := setIntegral_split_sdiff_inter hint_g hDstar_meas hD_meas
  have h_split_D := setIntegral_split_sdiff_inter hint_g hD_meas hDstar_meas
  rw [inter_comm D Dstar] at h_split_D
  have h_neg_D :
      -(∫ r in D \ Dstar, (optLocalAccuracy P N p r - z0) * mixtureDensity P N p r ∂μ) =
        ∫ r in D \ Dstar, (z0 - optLocalAccuracy P N p r) * mixtureDensity P N p r ∂μ := by
    rw [← integral_neg]; exact setIntegral_congr_fun (hD_meas.diff hDstar_meas) fun _ _ ↦ by ring
  have hZ_int := integrable_optLocalAccuracy_mul hP hN hp0 hp1
  have hloc_int :
      IntegrableOn (fun r ↦ localAccuracy P N p DP DN r * mixtureDensity P N p r) D μ := by
    refine setIntegral_mul_mixtureDensity hP hN hp0 hp1
      (aemeasurable_localAccuracy hP.aemeasurable hN.aemeasurable p
        hdom.measurable_pos hdom.measurable_neg) ⟨1, ?_⟩ D
    filter_upwards [hP.ae_nonneg, hN.ae_nonneg,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r hrP hrN h1
    exact abs_le.mpr
      ⟨by linarith [localAccuracy_nonneg_at hp0 hp1 DP DN hrP hrN],
       (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN).trans h1⟩
  have h_Dstar_zero := (bathtub_meetsAccuracyTarget_iff hP hN hPm hNm hp0 hp1 hsplit X z0
    hC_meas).mp h_target_star
  have h_Dstar_X := setIntegral_optLocal_sub_const_mul hP hN hp0 hp1 X Dstar
  have h_Dstar_z0 := setIntegral_optLocal_sub_const_mul hP hN hp0 hp1 z0 Dstar
  have h_D_z0 := setIntegral_optLocal_sub_const_mul hP hN hp0 hp1 z0 D
  have h_inter := hdom.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable
    hP.ae_nonneg hN.ae_nonneg hp0 hp1
  have h_D_loc : (∫ r in D, localAccuracy P N p DP DN r * mixtureDensity P N p r ∂μ) =
      X * ∫ r in D, mixtureDensity P N p r ∂μ := by
    rw [integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1
      hdom.measurable_pos hdom.measurable_neg h_inter]
    exact meetsAccuracyTarget_iff.mp h_target
  have h_D_diff : (∫ r in D, (optLocalAccuracy P N p r - localAccuracy P N p DP DN r) *
        mixtureDensity P N p r ∂μ) =
      (∫ r in D, optLocalAccuracy P N p r * mixtureDensity P N p r ∂μ) -
        X * ∫ r in D, mixtureDensity P N p r ∂μ := by
    rw [show (fun r ↦ (optLocalAccuracy P N p r - localAccuracy P N p DP DN r) *
          mixtureDensity P N p r) =
        fun r ↦ optLocalAccuracy P N p r * mixtureDensity P N p r -
          localAccuracy P N p DP DN r * mixtureDensity P N p r from funext fun _ ↦ by ring,
      integral_sub hZ_int.integrableOn hloc_int, h_D_loc]
  have h_lhs : (X - z0) * ((∫ r in Dstar, mixtureDensity P N p r ∂μ) -
        ∫ r in D, mixtureDensity P N p r ∂μ) =
      (X * ∫ r in Dstar, mixtureDensity P N p r ∂μ -
        z0 * ∫ r in Dstar, mixtureDensity P N p r ∂μ) -
      (X * ∫ r in D, mixtureDensity P N p r ∂μ -
        z0 * ∫ r in D, mixtureDensity P N p r ∂μ) := by ring
  refine ⟨by rw [h_hold, h_lhs]; linarith, ?_, ?_, ?_⟩
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (hDstar_meas.diff hD_meas),
      ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    exact mul_nonneg (sub_nonneg.mpr (le_optLocalAccuracy_of_mem_bathtub hsplit hr.1)) hQr
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem (hD_meas.diff hDstar_meas),
      ae_restrict_of_ae hQ.ae_nonneg] with r hr hQr
    exact mul_nonneg (sub_nonneg.mpr (optLocalAccuracy_le_of_notMem_bathtub hsplit hC_sub hr.2)) hQr
  · refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_of_ae hP.ae_nonneg, ae_restrict_of_ae hN.ae_nonneg,
      ae_restrict_of_ae hQ.ae_nonneg] with r hrP hrN hQr
    exact mul_nonneg (sub_nonneg.mpr (localAccuracy_le_optLocalAccuracy_at hp0 hp1 DP DN hrP hrN))
      hQr

/-- **Lemma 1** (Appendix A, ): the bathtub domains
`(bathtubPos, bathtubNeg, bathtubHoldout)` minimize `holdoutMass` among all valid classification
domains satisfying the target accuracy constraint `MeetsAccuracyTarget`. -/
theorem lemma1_bathtub_optimal {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn)
    {X z0 : ℝ} (hz0 : z0 < X) {C : Set Ω}
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_target_star :
      MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C))
    {DP DN Dh : Set Ω} (hdom : IsClassificationDomains μ P N DP DN Dh)
    (h_target : MeetsAccuracyTarget μ P N p X DP DN) :
    holdoutMass μ P N p (bathtubHoldout P N p z0 C) ≤ holdoutMass μ P N p Dh := by
  obtain ⟨h_id, hT1, hT2, hT3⟩ :=
    holdoutMass_diff_decomp hP hN hPm hNm hp0 hp1 hsplit hC_sub hC_meas h_target_star hdom h_target
  have h_diff := nonneg_of_mul_nonneg_right (by linarith :
    0 ≤ (X - z0) * (holdoutMass μ P N p Dh - holdoutMass μ P N p (bathtubHoldout P N p z0 C)))
    (sub_pos.mpr hz0)
  linarith

/-- Bundled existence and optimality of the bathtub domains under atomless $\mu_P$ and $\mu_N$.
-/
theorem exists_optimal_bathtub_domains {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [IsAtomless (posMeasure μ P)] [IsAtomless (negMeasure μ N)]
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) {X : ℝ}
    (hX_lt : avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) < X)
    (hX_pos : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r}) :
    ∃ z0 ∈ Ico (1 / 2 : ℝ) X, ∃ C ⊆ thresholdLevelSet P N p z0, MeasurableSet C ∧
      IsClassificationDomains μ P N
        (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) (bathtubHoldout P N p z0 C) ∧
      MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) ∧
      avgAccuracy μ P N p (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) = X ∧
      ∀ DP DN Dh, IsClassificationDomains μ P N DP DN Dh →
        MeetsAccuracyTarget μ P N p X DP DN →
        holdoutMass μ P N p (bathtubHoldout P N p z0 C) ≤ holdoutMass μ P N p Dh := by
  obtain ⟨z0, hz0, C, hC_sub, hC_meas, _, h_target, h_avg⟩ :=
    exists_bathtubThreshold hP hN hPm hNm hp0 hp1 hsplit hX_lt hX_pos
  exact ⟨z0, hz0, C, hC_sub, hC_meas,
    isClassificationDomains_bathtub hP hN hPm hNm hsplit z0 hC_meas, h_target, h_avg,
    fun DP DN Dh hdom ht ↦
      lemma1_bathtub_optimal hP hN hPm hNm hp0 hp1 hsplit hz0.2 hC_sub hC_meas h_target hdom ht⟩

/-- **Lemma 1** (Appendix A, ) on a standard Borel space under the paper's
null-singleton hypothesis: if every point has measure zero under $\mu_P$ and $\mu_N$, optimal
bathtub domains exist and minimize `holdoutMass`. -/
theorem lemma1_bathtub_optimal_of_nullSingleton [StandardBorelSpace Ω]
    {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    [NullSingletonClass (posMeasure μ P)] [NullSingletonClass (negMeasure μ N)]
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn) {X : ℝ}
    (hX_lt : avgAccuracy μ P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p Zn) < X)
    (hX_pos : 0 < mixtureMeasure μ P N p {r | X < optLocalAccuracy P N p r}) :
    ∃ z0 ∈ Ico (1 / 2 : ℝ) X, ∃ C ⊆ thresholdLevelSet P N p z0, MeasurableSet C ∧
      IsClassificationDomains μ P N
        (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) (bathtubHoldout P N p z0 C) ∧
      MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) ∧
      avgAccuracy μ P N p (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C) = X ∧
      ∀ DP DN Dh, IsClassificationDomains μ P N DP DN Dh →
        MeetsAccuracyTarget μ P N p X DP DN →
        holdoutMass μ P N p (bathtubHoldout P N p z0 C) ≤ holdoutMass μ P N p Dh := by
  have := isProbabilityMeasure_posMeasure hP
  have := isProbabilityMeasure_negMeasure hN
  have : IsAtomless (posMeasure μ P) := isAtomless_iff_nullSingletonClass.mpr inferInstance
  have : IsAtomless (negMeasure μ N) := isAtomless_iff_nullSingletonClass.mpr inferInstance
  exact exists_optimal_bathtub_domains hP hN hPm hNm hp0 hp1 hsplit hX_lt hX_pos

private lemma setIntegral_sdiff_of_eq_zero {μ : Measure Ω} {g : Ω → ℝ} (hg_int : Integrable g μ)
    {A S : Set Ω} (hA : MeasurableSet A) (hS : MeasurableSet S)
    (hg_zero : ∀ r ∈ S, g r = 0) :
    (∫ r in A, g r ∂μ) = ∫ r in A \ S, g r ∂μ := by
  have hu := setIntegral_split_sdiff_inter hg_int hA hS
  have h0 : (∫ r in A ∩ S, g r ∂μ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ hg_zero r hr.2
  linarith

/-- Strict hold-out optimality: any feasible scheme `(DP, DN, Dh)` either losing positive
local-accuracy mass on `DP ∪ DN` or differing from the bathtub classified region off the
threshold level set $\{Z^\star = z_0\}$ incurs strictly larger `holdoutMass`. -/
theorem bathtub_holdoutMass_strict_lt {μ : Measure Ω} {P N : Ω → ℝ}
    (hP : IsProbDensity μ P) (hN : IsProbDensity μ N)
    (hPm : Measurable P) (hNm : Measurable N) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {Zp Zn : Set Ω} (hsplit : IsBinaryTieSplit P N p Zp Zn)
    {X z0 : ℝ} (hz0 : z0 < X) {C : Set Ω}
    (hC_sub : C ⊆ thresholdLevelSet P N p z0) (hC_meas : MeasurableSet C)
    (h_target_star :
      MeetsAccuracyTarget μ P N p X (bathtubPos P N p Zp z0 C) (bathtubNeg P N p Zn z0 C))
    {DP DN Dh : Set Ω} (hdom : IsClassificationDomains μ P N DP DN Dh)
    (h_target : MeetsAccuracyTarget μ P N p X DP DN)
    (h_strict :
      (0 < ∫ r in DP ∪ DN,
        (optLocalAccuracy P N p r - localAccuracy P N p DP DN r) * mixtureDensity P N p r ∂μ) ∨
      0 < mixtureMeasure μ P N p
        (symmDiff (DP ∪ DN) (bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C) \
          thresholdLevelSet P N p z0)) :
    holdoutMass μ P N p (bathtubHoldout P N p z0 C) < holdoutMass μ P N p Dh := by
  let Dstar := bathtubPos P N p Zp z0 C ∪ bathtubNeg P N p Zn z0 C
  let D := DP ∪ DN
  let S := thresholdLevelSet P N p z0
  have hZ := measurable_optLocalAccuracy hPm hNm p
  have hS := measurableSet_thresholdLevelSet hPm hNm p z0
  have hdom_star := isClassificationDomains_bathtub hP hN hPm hNm hsplit z0 hC_meas
  have hDstar_meas := hdom_star.measurable_pos.union hdom_star.measurable_neg
  have hD_meas := hdom.measurable_pos.union hdom.measurable_neg
  obtain ⟨h_id, hT1, hT2, hT3⟩ :=
    holdoutMass_diff_decomp hP hN hPm hNm hp0 hp1 hsplit hC_sub hC_meas h_target_star hdom h_target
  have h_bdd : ∃ C, ∀ᵐ r ∂μ, |optLocalAccuracy P N p r - z0| ≤ C := by
    refine ⟨1 + |z0|, ?_⟩
    filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith)
  have h_bdd_neg : ∃ C, ∀ᵐ r ∂μ, |z0 - optLocalAccuracy P N p r| ≤ C := by
    obtain ⟨C, hC⟩ := h_bdd
    exact ⟨C, hC.mono fun r hr ↦ by rwa [abs_sub_comm]⟩
  have h_sum_pos : 0 <
      (∫ r in Dstar \ D, (optLocalAccuracy P N p r - z0) * mixtureDensity P N p r ∂μ) +
      (∫ r in D \ Dstar, (z0 - optLocalAccuracy P N p r) * mixtureDensity P N p r ∂μ) +
      (∫ r in D, (optLocalAccuracy P N p r - localAccuracy P N p DP DN r) *
        mixtureDensity P N p r ∂μ) := by
    rcases h_strict with h_acc_pos | h_symm_pos
    · exact add_pos_of_nonneg_of_pos (add_nonneg hT1 hT2) h_acc_pos
    · have h_le_sum : mixtureMeasure μ P N p (symmDiff D Dstar \ S) ≤
          mixtureMeasure μ P N p ((D \ Dstar) \ S) +
            mixtureMeasure μ P N p ((Dstar \ D) \ S) :=
        (by rw [symmDiff_def, union_sdiff_distrib] :
          symmDiff D Dstar \ S = ((D \ Dstar) \ S) ∪ ((Dstar \ D) \ S)) ▸ measure_union_le _ _
      have h_or : 0 < mixtureMeasure μ P N p ((Dstar \ D) \ S) ∨
          0 < mixtureMeasure μ P N p ((D \ Dstar) \ S) := by
        by_contra h_none; push Not at h_none
        rw [nonpos_iff_eq_zero.mp h_none.1, nonpos_iff_eq_zero.mp h_none.2, add_zero] at h_le_sum
        exact h_symm_pos.not_ge h_le_sum
      have hint_g := integrable_thresholdIntegrand hP hN hp0 hp1 z0
      rcases h_or with h_pos1 | h_pos2
      · have h_sub_pos : 0 < ∫ r in (Dstar \ D) \ S,
            (optLocalAccuracy P N p r - z0) * mixtureDensity P N p r ∂μ :=
          setIntegral_mul_mixtureDensity_pos hP hN hp0 hp1 (hZ.sub measurable_const).aemeasurable
            h_bdd ((hDstar_meas.diff hD_meas).diff hS) h_pos1 fun r hr ↦ sub_pos.mpr
            (lt_of_le_of_ne (le_optLocalAccuracy_of_mem_bathtub hsplit hr.1.1)
              fun heq ↦ hr.2 (mem_thresholdLevelSet_iff.mpr heq.symm))
        have h_T1_eq := setIntegral_sdiff_of_eq_zero hint_g (hDstar_meas.diff hD_meas) hS
          fun r hr ↦ by rw [mem_thresholdLevelSet_iff.mp hr, sub_self, zero_mul]
        linarith
      · have h_sub_pos : 0 < ∫ r in (D \ Dstar) \ S,
            (z0 - optLocalAccuracy P N p r) * mixtureDensity P N p r ∂μ :=
          setIntegral_mul_mixtureDensity_pos hP hN hp0 hp1 (measurable_const.sub hZ).aemeasurable
            h_bdd_neg ((hD_meas.diff hDstar_meas).diff hS) h_pos2 fun r hr ↦ sub_pos.mpr
            (lt_of_le_of_ne (optLocalAccuracy_le_of_notMem_bathtub hsplit hC_sub hr.1.2)
              fun heq ↦ hr.2 (mem_thresholdLevelSet_iff.mpr heq))
        have hint_neg : Integrable
            (fun r ↦ (z0 - optLocalAccuracy P N p r) * mixtureDensity P N p r) μ :=
          hint_g.neg.congr (ae_of_all _ fun r ↦ by
            change -((optLocalAccuracy P N p r - z0) * mixtureDensity P N p r) = _; ring)
        have h_T2_eq := setIntegral_sdiff_of_eq_zero hint_neg (hD_meas.diff hDstar_meas) hS
          fun r hr ↦ by rw [mem_thresholdLevelSet_iff.mp hr, sub_self, zero_mul]
        linarith
  have h_diff := pos_of_mul_pos_right (h_id ▸ h_sum_pos) (sub_pos.mpr hz0).le
  linarith

end BathtubExistenceAndOptimality

end Papers.arxiv_2202_00494
