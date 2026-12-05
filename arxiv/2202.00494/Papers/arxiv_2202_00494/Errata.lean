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
public import Papers.arxiv_2202_00494.BathtubOptimality
public import Papers.arxiv_2202_00494.BisectionAndSwap
public import PaperLib.MeasureTheory.Measure.Atomless

/-!
# Counterexamples and Repairs for Statement Discrepancies in `arXiv:2202.00494v1`

Provides concrete atomless probability-density counterexamples on `(ℝ, volume)` (satisfying all
standing hypotheses of Lemma 1, including `NullSingletonClass` and `IsAtomless`) for three
discrepancies in the compiled source `antibody_holdout_4_01.tex`:

1. **Non-uniqueness of `Z₀(X)` on spectral gaps** (Appendix A, line 476): when `Z*` omits an open
   interval across which the balance integral vanishes, every `ζ` in that gap is a continuous zero
   of `thresholdBalance`.
2. **Literal union vs. set difference in Case (II)** (Appendix A, Eq. (478)): since
   `𝒮 = {Z* = Z₀}` is already contained in `D_P(Z₀) ∪ D_N(Z₀)`, taking `∪ C` leaves the domain
   unchanged and keeps `Î_∪(C)` strictly negative (`-1/30`) for all `C ⊆ 𝒮`; the intended
   difference `\ C` attains zero at `C₀ = [1/4, 1/2)`.
3. **Unnormalized vs. normalized bisection stopping residual** (Section 3, line 232): checking
   `|thresholdNumerator| ≤ ε_X` at `ζ₀ = 3/4` stops immediately with `1/80 ≤ 1/25`, even though
   `|ℒ - X| = 1/10 > 1/25`. The normalized `thresholdBalance` repairs this
   (`avgAccuracy_sub_abs_le_of_thresholdBalance`).

## Main declarations

- `erratum_nonunique_threshold`
- `erratum_appendixA_union_C`
- `erratum_bisection_unnormalized_residual`

## Source correspondence

Section 3 (line 232) and Appendix A (lines 476–478) of `antibody_holdout_4_01.tex`
(`arXiv:2202.00494v1`); see `README.md#formalization-notes`.

## Formalization notes

All three theorems above formally document and witness the corresponding source discrepancies
and sharp repairs.
-/

public section

open InformationTheory MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_00494

section ThreeStepHelpers

private noncomputable def threeStep (a b c₁ c₂ c₃ : ℝ) (r : ℝ) : ℝ :=
  (Ico 0 a).indicator (fun _ ↦ c₁) r +
    (Ico a b).indicator (fun _ ↦ c₂) r +
    (Ico b 1).indicator (fun _ ↦ c₃) r

private lemma r_cases_three {a b : ℝ} (_ha0 : 0 ≤ a) (_hab : a ≤ b) (_hb1 : b ≤ 1) (r : ℝ) :
    r ∈ Ico 0 a ∨ r ∈ Ico a b ∨ r ∈ Ico b 1 ∨ r ∉ Ico 0 1 := by
  by_cases hr : r ∈ Ico 0 1
  · rcases lt_or_ge r a with h1 | h1
    · exact Or.inl ⟨hr.1, h1⟩
    · rcases lt_or_ge r b with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h2, hr.2⟩))
  · exact Or.inr (Or.inr (Or.inr hr))

private lemma measurable_threeStep (a b c₁ c₂ c₃ : ℝ) : Measurable (threeStep a b c₁ c₂ c₃) :=
  ((measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.indicator measurableSet_Ico)

private lemma threeStep_nonneg {a b c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (r : ℝ) : 0 ≤ threeStep a b c₁ c₂ c₃ r :=
  add_nonneg (add_nonneg (indicator_nonneg (fun _ _ ↦ h₁) r)
    (indicator_nonneg (fun _ _ ↦ h₂) r)) (indicator_nonneg (fun _ _ ↦ h₃) r)

private lemma integrable_threeStep (a b c₁ c₂ c₃ : ℝ) :
    Integrable (threeStep a b c₁ c₂ c₃) volume := by
  have hi (u v c : ℝ) : Integrable ((Ico u v).indicator (fun _ : ℝ ↦ c)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
  exact ((hi 0 a c₁).add (hi a b c₂)).add (hi b 1 c₃)

private lemma threeStep_eq_Ico₁ {a b c₁ c₂ c₃ r : ℝ} (hab : a ≤ b) (hr : r ∈ Ico 0 a) :
    threeStep a b c₁ c₂ c₃ r = c₁ := by
  have h2 : r ∉ Ico a b := fun h ↦ not_le_of_gt hr.2 h.1
  have h3 : r ∉ Ico b 1 := fun h ↦ not_le_of_gt hr.2 (hab.trans h.1)
  rw [threeStep, indicator_of_mem hr, indicator_of_notMem h2, indicator_of_notMem h3,
    add_zero, add_zero]

private lemma threeStep_eq_Ico₂ {a b c₁ c₂ c₃ r : ℝ} (hr : r ∈ Ico a b) :
    threeStep a b c₁ c₂ c₃ r = c₂ := by
  have h1 : r ∉ Ico 0 a := fun h ↦ not_le_of_gt h.2 hr.1
  have h3 : r ∉ Ico b 1 := fun h ↦ not_le_of_gt hr.2 h.1
  rw [threeStep, indicator_of_notMem h1, indicator_of_mem hr, indicator_of_notMem h3,
    zero_add, add_zero]

private lemma threeStep_eq_Ico₃ {a b c₁ c₂ c₃ r : ℝ} (hab : a ≤ b) (hr : r ∈ Ico b 1) :
    threeStep a b c₁ c₂ c₃ r = c₃ := by
  have h1 : r ∉ Ico 0 a := fun h ↦ not_le_of_gt h.2 (hab.trans hr.1)
  have h2 : r ∉ Ico a b := fun h ↦ not_le_of_gt h.2 hr.1
  rw [threeStep, indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_mem hr,
    zero_add, zero_add]

private lemma threeStep_eq_zero {a b c₁ c₂ c₃ r : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (hr : r ∉ Ico 0 1) : threeStep a b c₁ c₂ c₃ r = 0 := by
  have h1 : r ∉ Ico 0 a := fun h ↦ hr ⟨h.1, h.2.trans_le (hab.trans hb1)⟩
  have h2 : r ∉ Ico a b := fun h ↦ hr ⟨ha0.trans h.1, h.2.trans_le hb1⟩
  have h3 : r ∉ Ico b 1 := fun h ↦ hr ⟨(ha0.trans hab).trans h.1, h.2⟩
  rw [threeStep, indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_notMem h3,
    add_zero, add_zero]

private lemma integral_threeStep {a b c₁ c₂ c₃ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    (∫ r, threeStep a b c₁ c₂ c₃ r) = a * c₁ + (b - a) * c₂ + (1 - b) * c₃ := by
  have hi (u v c : ℝ) (huv : u ≤ v) :
      (∫ r, (Ico u v).indicator (fun _ ↦ c) r) = (v - u) * c := by
    rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, measureReal_def,
      Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]
  have hj (u v c : ℝ) : Integrable ((Ico u v).indicator (fun _ : ℝ ↦ c)) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const
      (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne))
  have hj12 : Integrable (fun r ↦ (Ico 0 a).indicator (fun _ : ℝ ↦ c₁) r +
      (Ico a b).indicator (fun _ : ℝ ↦ c₂) r) volume := (hj 0 a c₁).add (hj a b c₂)
  unfold threeStep
  rw [integral_add hj12 (hj b 1 c₃),
    integral_add (hj 0 a c₁) (hj a b c₂), hi 0 a c₁ ha0, hi a b c₂ hab, hi b 1 c₃ hb1]
  ring

private lemma isProbDensity_threeStep {a b c₁ c₂ c₃ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hsum : a * c₁ + (b - a) * c₂ + (1 - b) * c₃ = 1) :
    IsProbDensity volume (threeStep a b c₁ c₂ c₃) :=
  isProbDensity_iff.mpr ⟨(measurable_threeStep a b c₁ c₂ c₃).aemeasurable,
    ae_of_all _ (threeStep_nonneg h₁ h₂ h₃),
    integrable_threeStep a b c₁ c₂ c₃, (integral_threeStep ha0 hab hb1).trans hsum⟩

private lemma setIntegral_Ico_const {u v c : ℝ} (huv : u ≤ v) :
    (∫ _ in Ico u v, c) = (v - u) * c := by
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr huv)]

private lemma setIntegral_Ico_eq_const {f : ℝ → ℝ} {u v c : ℝ} (huv : u ≤ v)
    (hf : ∀ r ∈ Ico u v, f r = c) : (∫ r in Ico u v, f r) = (v - u) * c := by
  rw [setIntegral_congr_fun measurableSet_Ico hf, setIntegral_Ico_const huv]

private lemma setIntegral_three_pieces {f : ℝ → ℝ} (hf : Integrable f volume)
    {a b v₁ v₂ v₃ : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (h₁ : ∀ r ∈ Ico 0 a, f r = v₁) (h₂ : ∀ r ∈ Ico a b, f r = v₂)
    (h₃ : ∀ r ∈ Ico b 1, f r = v₃) (h₀ : ∀ r ∉ Ico 0 1, f r = 0) :
    (∫ r, f r) = a * v₁ + (b - a) * v₂ + (1 - b) * v₃ := by
  have hu : Ico (0 : ℝ) 1 = Ico 0 a ∪ Ico a b ∪ Ico b 1 := by
    ext r; simp only [mem_union, mem_Ico]
    exact ⟨fun ⟨h0, h1⟩ ↦ (lt_or_ge r a).elim (fun ha ↦ Or.inl (Or.inl ⟨h0, ha⟩))
        fun ha ↦ (lt_or_ge r b).elim (fun hb ↦ Or.inl (Or.inr ⟨ha, hb⟩))
          fun hb ↦ Or.inr ⟨hb, h1⟩,
      fun h ↦ h.elim (fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.trans_le (hab.trans hb1)⟩)
          fun h ↦ ⟨ha0.trans h.1, h.2.trans_le hb1⟩)
        fun h ↦ ⟨(ha0.trans hab).trans h.1, h.2⟩⟩
  have hd1 : Disjoint (Ico 0 a) (Ico a b) := disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  have hd2 : Disjoint (Ico 0 a ∪ Ico a b) (Ico b 1) :=
    disjoint_left.mpr fun _ h12 h3 ↦ h12.elim (fun h ↦ not_le_of_gt h.2 (hab.trans h3.1))
      (fun h ↦ not_le_of_gt h.2 h3.1)
  have hc : (∫ r in (Ico (0 : ℝ) 1)ᶜ, f r) = 0 := setIntegral_eq_zero_of_forall_eq_zero h₀
  have hsplit := integral_add_compl measurableSet_Ico hf (s := Ico (0 : ℝ) 1)
  rw [hc, add_zero, hu, setIntegral_union hd2 measurableSet_Ico hf.integrableOn hf.integrableOn,
    setIntegral_union hd1 measurableSet_Ico hf.integrableOn hf.integrableOn,
    setIntegral_Ico_eq_const ha0 h₁, setIntegral_Ico_eq_const hab h₂,
    setIntegral_Ico_eq_const hb1 h₃] at hsplit
  linarith

private lemma nullSingletonClass_posMeasure_volume (P : ℝ → ℝ) :
    NullSingletonClass (posMeasure volume P) := by
  rw [posMeasure_def]
  exact ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

private lemma nullSingletonClass_negMeasure_volume (N : ℝ → ℝ) :
    NullSingletonClass (negMeasure volume N) := by
  rw [negMeasure_def]
  exact ⟨fun x ↦ withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩

private lemma integrable_optAccuracy_sub_vol {P N : ℝ → ℝ}
    (hP : IsProbDensity volume P) (hN : IsProbDensity volume N) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (X : ℝ) :
    Integrable (fun r ↦ (optLocalAccuracy P N p r - X) * mixtureDensity P N p r) volume := by
  refine integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
    ((aemeasurable_optLocalAccuracy hP.aemeasurable hN.aemeasurable p).sub aemeasurable_const)
    ⟨1 + |X|, ?_⟩ univ
  filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
    optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
  exact (abs_sub _ _).trans (by rw [abs_of_nonneg h0]; linarith)

end ThreeStepHelpers

section SharedTwoGapModel

/-- Three-step positive-class density on $[0, 1)$ used for Appendix A errata counterexamples. -/
noncomputable def twoGapPos : ℝ → ℝ := threeStep (1 / 4) (3 / 4) (9 / 5) (3 / 5) 1

/-- Three-step negative-class density on $[0, 1)$ used for Appendix A errata counterexamples. -/
noncomputable def twoGapNeg : ℝ → ℝ := threeStep (1 / 4) (3 / 4) (1 / 5) (7 / 5) 1

private lemma isProbDensity_twoGapPos : IsProbDensity volume twoGapPos :=
  isProbDensity_threeStep (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma isProbDensity_twoGapNeg : IsProbDensity volume twoGapNeg :=
  isProbDensity_threeStep (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma twoGap_values (r : ℝ) :
    (r ∈ Ico (0 : ℝ) (1 / 4) →
      mixtureDensity twoGapPos twoGapNeg (1 / 2) r = 1 ∧
      optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r = 9 / 10) ∧
    (r ∈ Ico (1 / 4 : ℝ) (3 / 4) →
      mixtureDensity twoGapPos twoGapNeg (1 / 2) r = 1 ∧
      optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r = 7 / 10) ∧
    (r ∈ Ico (3 / 4 : ℝ) 1 →
      mixtureDensity twoGapPos twoGapNeg (1 / 2) r = 1 ∧
      optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r = 1 / 2) ∧
    (r ∉ Ico (0 : ℝ) 1 →
      mixtureDensity twoGapPos twoGapNeg (1 / 2) r = 0 ∧
      optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r = 0) := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have hP := threeStep_eq_Ico₁ (a := 1/4) (b := 3/4) (c₁ := 9/5) (c₂ := 3/5) (c₃ := 1)
      (by norm_num) hr
    have hN := threeStep_eq_Ico₁ (a := 1/4) (b := 3/4) (c₁ := 1/5) (c₂ := 7/5) (c₃ := 1)
      (by norm_num) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r = 1 ∧
      max ((1 / 2 : ℝ) * twoGapPos r) ((1 - 1 / 2) * twoGapNeg r) /
        ((1 / 2) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r) = 9 / 10
    dsimp only [twoGapPos, twoGapNeg]
    rw [hP, hN]; norm_num
  · have hP := threeStep_eq_Ico₂ (a := 1/4) (b := 3/4) (c₁ := 9/5) (c₂ := 3/5) (c₃ := 1) hr
    have hN := threeStep_eq_Ico₂ (a := 1/4) (b := 3/4) (c₁ := 1/5) (c₂ := 7/5) (c₃ := 1) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r = 1 ∧
      max ((1 / 2 : ℝ) * twoGapPos r) ((1 - 1 / 2) * twoGapNeg r) /
        ((1 / 2) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r) = 7 / 10
    dsimp only [twoGapPos, twoGapNeg]
    rw [hP, hN]; norm_num
  · have hP := threeStep_eq_Ico₃ (a := 1/4) (b := 3/4) (c₁ := 9/5) (c₂ := 3/5) (c₃ := 1)
      (by norm_num) hr
    have hN := threeStep_eq_Ico₃ (a := 1/4) (b := 3/4) (c₁ := 1/5) (c₂ := 7/5) (c₃ := 1)
      (by norm_num) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r = 1 ∧
      max ((1 / 2 : ℝ) * twoGapPos r) ((1 - 1 / 2) * twoGapNeg r) /
        ((1 / 2) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r) = 1 / 2
    dsimp only [twoGapPos, twoGapNeg]
    rw [hP, hN]; norm_num
  · have hP := threeStep_eq_zero (a := 1/4) (b := 3/4) (c₁ := 9/5) (c₂ := 3/5) (c₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) hr
    have hN := threeStep_eq_zero (a := 1/4) (b := 3/4) (c₁ := 1/5) (c₂ := 7/5) (c₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r = 0 ∧
      max ((1 / 2 : ℝ) * twoGapPos r) ((1 - 1 / 2) * twoGapNeg r) /
        ((1 / 2) * twoGapPos r + (1 - 1 / 2) * twoGapNeg r) = 0
    dsimp only [twoGapPos, twoGapNeg]
    rw [hP, hN]; norm_num

private lemma twoGap_avgAccuracy :
    let Zp := tieLocus twoGapPos twoGapNeg (1 / 2)
    avgAccuracy volume twoGapPos twoGapNeg (1 / 2)
      (optBinaryPos twoGapPos twoGapNeg (1 / 2) Zp) (optBinaryNeg twoGapPos twoGapNeg (1 / 2) ∅) =
      7 / 10 := by
  intro Zp
  have hP := isProbDensity_twoGapPos; have hN := isProbDensity_twoGapNeg
  have hPm : Measurable twoGapPos := measurable_threeStep _ _ _ _ _
  have hNm : Measurable twoGapNeg := measurable_threeStep _ _ _ _ _
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hsplit : IsBinaryTieSplit twoGapPos twoGapNeg (1 / 2) Zp ∅ :=
    isBinaryTieSplit_tieLocus_empty _ _ _ hPm hNm
  rw [optBinary_avgAccuracy_eq_integral hP hN hPm hNm hp0 hp1 hsplit]
  have hint : Integrable (fun r ↦ optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r *
      mixtureDensity twoGapPos twoGapNeg (1 / 2) r) volume := by
    refine integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
      (aemeasurable_optLocalAccuracy hP.aemeasurable hN.aemeasurable _) ⟨1, ?_⟩ univ
    filter_upwards [optLocalAccuracy_ae_nonneg hP.ae_nonneg hN.ae_nonneg hp0 hp1,
      optLocalAccuracy_ae_le_one hP.ae_nonneg hN.ae_nonneg hp0 hp1] with r h0 h1
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hcalc := setIntegral_three_pieces hint (a := 1 / 4) (b := 3 / 4) (v₁ := 9 / 10)
    (v₂ := 7 / 10) (v₃ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (fun r hr ↦ by rw [(twoGap_values r).1 hr |>.2, (twoGap_values r).1 hr |>.1, mul_one])
    (fun r hr ↦ by rw [(twoGap_values r).2.1 hr |>.2, (twoGap_values r).2.1 hr |>.1, mul_one])
    (fun r hr ↦ by rw [(twoGap_values r).2.2.1 hr |>.2, (twoGap_values r).2.2.1 hr |>.1, mul_one])
    (fun r hr ↦ by rw [(twoGap_values r).2.2.2 hr |>.2, (twoGap_values r).2.2.2 hr |>.1, mul_zero])
  linarith

private lemma twoGap_above_set_eq {X : ℝ} (hX1 : 7 / 10 ≤ X) (hX2 : X < 9 / 10) :
    {r | X < optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r} = Ico 0 (1 / 4) := by
  ext r; simp only [mem_ofPred_eq]
  rcases r_cases_three (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) r with
    h1 | h2 | h3 | h0
  · rw [(twoGap_values r).1 h1 |>.2]; exact iff_of_true hX2 h1
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) := fun h ↦ not_le_of_gt h.2 h2.1
    rw [(twoGap_values r).2.1 h2 |>.2]; exact iff_of_false (by linarith) hn
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) := fun h ↦ not_le_of_gt h.2 (by linarith [h3.1])
    rw [(twoGap_values r).2.2.1 h3 |>.2]; exact iff_of_false (by linarith) hn
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) := fun h ↦ h0 ⟨h.1, h.2.trans (by norm_num)⟩
    rw [(twoGap_values r).2.2.2 h0 |>.2]; exact iff_of_false (by linarith) hn

private lemma twoGap_above_pos {X : ℝ} (hX1 : 7 / 10 ≤ X) (hX2 : X < 9 / 10) :
    0 < mixtureMeasure volume twoGapPos twoGapNeg (1 / 2)
      {r | X < optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r} := by
  have hP := isProbDensity_twoGapPos; have hN := isProbDensity_twoGapNeg
  have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  rw [twoGap_above_set_eq hX1 hX2]
  have h_real : (mixtureMeasure volume twoGapPos twoGapNeg (1 / 2)).real (Ico 0 (1 / 4)) =
      1 / 4 := by
    rw [mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 measurableSet_Ico,
      setIntegral_Ico_eq_const (by norm_num) fun r hr ↦ (twoGap_values r).1 hr |>.1]
    norm_num
  rw [pos_iff_ne_zero]; intro h0
  rw [measureReal_def, h0, ENNReal.toReal_zero] at h_real; norm_num at h_real

private lemma twoGap_levelSet_ge_eq {ζ : ℝ} (hζ1 : 1 / 2 < ζ) (hζ2 : ζ ≤ 7 / 10) :
    {r | ζ ≤ optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r} =
      Ico 0 (1 / 4) ∪ Ico (1 / 4) (3 / 4) := by
  ext r; simp only [mem_ofPred_eq, mem_union]
  rcases r_cases_three (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) r with
    h1 | h2 | h3 | h0
  · rw [(twoGap_values r).1 h1 |>.2]
    exact iff_of_true (hζ2.trans (by norm_num)) (Or.inl h1)
  · rw [(twoGap_values r).2.1 h2 |>.2]
    exact iff_of_true hζ2 (Or.inr h2)
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) ∪ Ico (1 / 4) (3 / 4) := by
      rintro (h | h) <;> linarith [h.2, h3.1]
    rw [(twoGap_values r).2.2.1 h3 |>.2]; exact iff_of_false (by linarith) hn
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) ∪ Ico (1 / 4) (3 / 4) := by
      rintro (h | h) <;> exact h0 ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [(twoGap_values r).2.2.2 h0 |>.2]; exact iff_of_false (by linarith) hn

private lemma twoGap_levelSet_gt_eq {ζ : ℝ} (hζ1 : 7 / 10 < ζ) (hζ2 : ζ ≤ 9 / 10) :
    {r | ζ ≤ optLocalAccuracy twoGapPos twoGapNeg (1 / 2) r} = Ico 0 (1 / 4) := by
  ext r; simp only [mem_ofPred_eq]
  rcases r_cases_three (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) r with
    h1 | h2 | h3 | h0
  · rw [(twoGap_values r).1 h1 |>.2]; exact iff_of_true hζ2 h1
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) := fun h ↦ not_le_of_gt h.2 h2.1
    rw [(twoGap_values r).2.1 h2 |>.2]; exact iff_of_false (by linarith) hn
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) := fun h ↦ not_le_of_gt h.2 (by linarith [h3.1])
    rw [(twoGap_values r).2.2.1 h3 |>.2]; exact iff_of_false (by linarith) hn
  · have hn : r ∉ Ico (0 : ℝ) (1 / 4) := fun h ↦ h0 ⟨h.1, h.2.trans (by norm_num)⟩
    rw [(twoGap_values r).2.2.2 h0 |>.2]; exact iff_of_false (by linarith) hn

end SharedTwoGapModel

/-- Joint standing hypotheses of Lemma 1 (`lemma1_bathtub_optimal_of_nullSingleton`) on
`(ℝ, volume)` for densities `P, N`, prevalence `p`, tie split `(tieLocus P N p, ∅)`, and target
accuracy `X`. -/
def Lemma1StandingVol (P N : ℝ → ℝ) (p X : ℝ) : Prop :=
  IsProbDensity volume P ∧ IsProbDensity volume N ∧
  Measurable P ∧ Measurable N ∧
  NullSingletonClass (posMeasure volume P) ∧ NullSingletonClass (negMeasure volume N) ∧
  IsAtomless (posMeasure volume P) ∧ IsAtomless (negMeasure volume N) ∧
  IsBinaryTieSplit P N p (tieLocus P N p) ∅ ∧
  avgAccuracy volume P N p (optBinaryPos P N p (tieLocus P N p)) (optBinaryNeg P N p ∅) < X ∧
  0 < mixtureMeasure volume P N p {r | X < optLocalAccuracy P N p r}

/-- Characterization of `Lemma1StandingVol` as explicit standing hypotheses. -/
lemma lemma1StandingVol_iff (P N : ℝ → ℝ) (p X : ℝ) :
    Lemma1StandingVol P N p X ↔
      IsProbDensity volume P ∧ IsProbDensity volume N ∧
      Measurable P ∧ Measurable N ∧
      NullSingletonClass (posMeasure volume P) ∧ NullSingletonClass (negMeasure volume N) ∧
      IsAtomless (posMeasure volume P) ∧ IsAtomless (negMeasure volume N) ∧
      IsBinaryTieSplit P N p (tieLocus P N p) ∅ ∧
      avgAccuracy volume P N p (optBinaryPos P N p (tieLocus P N p)) (optBinaryNeg P N p ∅) < X ∧
      0 < mixtureMeasure volume P N p {r | X < optLocalAccuracy P N p r} := Iff.rfl

private lemma lemma1StandingVol_of {P N : ℝ → ℝ} (hP : IsProbDensity volume P)
    (hN : IsProbDensity volume N) (hPm : Measurable P) (hNm : Measurable N) {p X : ℝ}
    (havg : avgAccuracy volume P N p (optBinaryPos P N p (tieLocus P N p))
      (optBinaryNeg P N p ∅) < X)
    (habove : 0 < mixtureMeasure volume P N p {r | X < optLocalAccuracy P N p r}) :
    Lemma1StandingVol P N p X := by
  have hP_null := nullSingletonClass_posMeasure_volume P
  have hN_null := nullSingletonClass_negMeasure_volume N
  have := isProbabilityMeasure_posMeasure hP
  have := isProbabilityMeasure_negMeasure hN
  exact ⟨hP, hN, hPm, hNm, hP_null, hN_null, isAtomless_iff_nullSingletonClass.mpr hP_null,
    isAtomless_iff_nullSingletonClass.mpr hN_null,
    isBinaryTieSplit_tieLocus_empty _ _ _ hPm hNm, havg, habove⟩

section ErrataTheorems

/-- **Erratum 1 (Appendix A, line 476 — Non-uniqueness of $Z_0(X)$ on spectral gaps)**:
Under all standing hypotheses of Lemma 1 (atomless probability densities on $\mathbb{R}$,
$\mathcal{L}[D_P^\star, D_N^\star] < X$, and $\mu_Q(\{Z^\star > X\}) > 0$), when $Z^\star$ has
a spectral gap $(1/2, 7/10)$ across which the balance integral vanishes, every threshold
$\zeta \in (1/2, 7/10)$ satisfies Case (I): `ContinuousAt (thresholdBalance ...) ζ` and
`thresholdBalance ... ζ = 0`, refuting the claimed uniqueness of $Z_0(X)$. -/
theorem erratum_nonunique_threshold :
    let P := twoGapPos
    let N := twoGapNeg
    let p : ℝ := 1 / 2
    let X : ℝ := 23 / 30
    Lemma1StandingVol P N p X ∧
    ∀ ζ ∈ Ioo (1 / 2 : ℝ) (7 / 10),
      ContinuousAt (thresholdBalance volume P N p X) ζ ∧
      thresholdBalance volume P N p X ζ = 0 := by
  intro P N p X
  have hP := isProbDensity_twoGapPos; have hN := isProbDensity_twoGapNeg
  have hPm : Measurable P := measurable_threeStep _ _ _ _ _
  have hNm : Measurable N := measurable_threeStep _ _ _ _ _
  have hp0 : (0 : ℝ) ≤ p := by norm_num
  have hp1 : p ≤ 1 := by norm_num
  have havg : avgAccuracy volume P N p (optBinaryPos P N p (tieLocus P N p))
      (optBinaryNeg P N p ∅) < X := by
    rw [twoGap_avgAccuracy]; norm_num
  have habove := twoGap_above_pos (X := X) (by norm_num) (by norm_num)
  have h_bal_zero : ∀ η ∈ Ioo (1 / 2 : ℝ) (7 / 10), thresholdBalance volume P N p X η = 0 := by
    intro η hη
    rw [thresholdBalance_def, thresholdNumerator_def, twoGap_levelSet_ge_eq hη.1 hη.2.le]
    have hdisj : Disjoint (Ico (0 : ℝ) (1 / 4)) (Ico (1 / 4) (3 / 4)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
    have hint := integrable_optAccuracy_sub_vol hP hN hp0 hp1 X
    rw [setIntegral_union hdisj measurableSet_Ico hint.integrableOn hint.integrableOn,
      setIntegral_Ico_eq_const (c := 2 / 15) (by norm_num) (fun r hr ↦ by
        rw [(twoGap_values r).1 hr |>.2, (twoGap_values r).1 hr |>.1]; dsimp only [X]; norm_num),
      setIntegral_Ico_eq_const (c := -1 / 15) (by norm_num) (fun r hr ↦ by
        rw [(twoGap_values r).2.1 hr |>.2, (twoGap_values r).2.1 hr |>.1]
        dsimp only [X]; norm_num)]
    norm_num
  refine ⟨lemma1StandingVol_of hP hN hPm hNm havg habove, fun ζ hζ ↦ ⟨?_, ?_⟩⟩
  · exact (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) ζ).congr
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hζ) fun η hη ↦ (h_bal_zero η hη).symm)
  · exact h_bal_zero ζ hζ

/-- **Erratum 2 (Appendix A, Eq. (478) — Literal union `\cup C` vs. set difference `\setminus C`)**:
Under all standing hypotheses of Lemma 1 in Case (II) ($Z_0 = 7/10$, $I(Z_0) = -1/30 < 0$,
$I(Z_0 + \epsilon) = 1/10 > 0$ for $0 < \epsilon \le 1/5$, and $\mu_Q(\mathcal{S}) = 1/2 > 0$),
the literal union functional $\hat{I}_{\cup}(C)$ of Eq. (478) integrates over
$(\mathcal{D}_P(Z_0) \cup \mathcal{D}_N(Z_0)) \cup C = \mathcal{D}_P(Z_0) \cup \mathcal{D}_N(Z_0)$
and hence stays strictly constant at $-1/30$ with **no** zero $C \subseteq \mathcal{S}$. The
repaired set-difference construction (`\ C`) vanishes at $C_0 = [1/4, 1/2) \subseteq \mathcal{S}$
and achieves `MeetsAccuracyTarget`. -/
theorem erratum_appendixA_union_C :
    let P := twoGapPos
    let N := twoGapNeg
    let p : ℝ := 1 / 2
    let X : ℝ := 4 / 5
    let z0 : ℝ := 7 / 10
    let Zp := tieLocus P N p
    let C0 : Set ℝ := Ico (1 / 4) (1 / 2)
    Lemma1StandingVol P N p X ∧
    thresholdBalance volume P N p X z0 = -1 / 30 ∧
    (∀ ε ∈ Ioc (0 : ℝ) (1 / 5), thresholdBalance volume P N p X (z0 + ε) = 1 / 10) ∧
    (mixtureMeasure volume P N p).real (thresholdLevelSet P N p z0) = 1 / 2 ∧
    (∀ C ⊆ thresholdLevelSet P N p z0,
      ((∫ r in (bathtubPos P N p Zp z0 ∅ ∪ bathtubNeg P N p ∅ z0 ∅) ∪ C,
          (optLocalAccuracy P N p r - X) * mixtureDensity P N p r) /
        ∫ r in (bathtubPos P N p Zp z0 ∅ ∪ bathtubNeg P N p ∅ z0 ∅) ∪ C,
          mixtureDensity P N p r) = -1 / 30) ∧
    C0 ⊆ thresholdLevelSet P N p z0 ∧ MeasurableSet C0 ∧
    MeetsAccuracyTarget volume P N p X (bathtubPos P N p Zp z0 C0)
      (bathtubNeg P N p ∅ z0 C0) := by
  intro P N p X z0 Zp C0
  have hP := isProbDensity_twoGapPos; have hN := isProbDensity_twoGapNeg
  have hPm : Measurable P := measurable_threeStep _ _ _ _ _
  have hNm : Measurable N := measurable_threeStep _ _ _ _ _
  have hP_nn : ∀ r, 0 ≤ P r := threeStep_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hN_nn : ∀ r, 0 ≤ N r := threeStep_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hQ := isProbDensity_mixtureDensity hP hN (by norm_num : (0 : ℝ) ≤ p) (by norm_num)
  have hp0 : (0 : ℝ) ≤ p := by norm_num
  have hp1 : p ≤ 1 := by norm_num
  have hsplit : IsBinaryTieSplit P N p Zp ∅ :=
    isBinaryTieSplit_tieLocus_empty _ _ _ hPm hNm
  have havg : avgAccuracy volume P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p ∅) < X := by
    rw [twoGap_avgAccuracy]; norm_num
  have habove := twoGap_above_pos (X := X) (by norm_num) (by norm_num)
  have hdisj : Disjoint (Ico (0 : ℝ) (1 / 4)) (Ico (1 / 4) (3 / 4)) :=
    disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2.1
  have hint := integrable_optAccuracy_sub_vol hP hN hp0 hp1 X
  have hz0_bal : thresholdBalance volume P N p X z0 = -1 / 30 := by
    rw [thresholdBalance_def, thresholdNumerator_def,
      twoGap_levelSet_ge_eq (ζ := z0) (by norm_num) le_rfl,
      setIntegral_union hdisj measurableSet_Ico hint.integrableOn hint.integrableOn,
      setIntegral_union hdisj measurableSet_Ico hQ.integrable.integrableOn
        hQ.integrable.integrableOn,
      setIntegral_Ico_eq_const (c := 1 / 10) (by norm_num) (fun r hr ↦ by
        rw [(twoGap_values r).1 hr |>.2, (twoGap_values r).1 hr |>.1]; dsimp only [X]; norm_num),
      setIntegral_Ico_eq_const (c := -1 / 10) (by norm_num) (fun r hr ↦ by
        rw [(twoGap_values r).2.1 hr |>.2, (twoGap_values r).2.1 hr |>.1]
        dsimp only [X]; norm_num),
      setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ (twoGap_values r).1 hr |>.1),
      setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ (twoGap_values r).2.1 hr |>.1)]
    norm_num
  have heps_bal : ∀ ε ∈ Ioc (0 : ℝ) (1 / 5), thresholdBalance volume P N p X (z0 + ε) = 1 / 10 := by
    intro ε hε
    rw [thresholdBalance_def, thresholdNumerator_def,
      twoGap_levelSet_gt_eq (ζ := z0 + ε) (by linarith [hε.1]) (by linarith [hε.2]),
      setIntegral_Ico_eq_const (c := 1 / 10) (by norm_num) (fun r hr ↦ by
        rw [(twoGap_values r).1 hr |>.2, (twoGap_values r).1 hr |>.1]; dsimp only [X]; norm_num),
      setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ (twoGap_values r).1 hr |>.1)]
    norm_num
  have hS_eq : thresholdLevelSet P N p z0 = Ico (1 / 4) (3 / 4) := by
    ext r; rw [mem_thresholdLevelSet_iff]
    rcases r_cases_three (a := 1 / 4) (b := 3 / 4) (by norm_num) (by norm_num) (by norm_num) r with
      h1 | h2 | h3 | h0
    · rw [(twoGap_values r).1 h1 |>.2]
      exact iff_of_false (by dsimp only [z0]; norm_num) (fun h ↦ not_le_of_gt h1.2 h.1)
    · rw [(twoGap_values r).2.1 h2 |>.2]; exact iff_of_true rfl h2
    · rw [(twoGap_values r).2.2.1 h3 |>.2]
      exact iff_of_false (by dsimp only [z0]; norm_num) (fun h ↦ not_le_of_gt h.2 h3.1)
    · rw [(twoGap_values r).2.2.2 h0 |>.2]
      exact iff_of_false (by dsimp only [z0]; norm_num)
        (fun h ↦ h0 ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hS_mass : (mixtureMeasure volume P N p).real (thresholdLevelSet P N p z0) = 1 / 2 := by
    rw [hS_eq, mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 measurableSet_Ico,
      setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ (twoGap_values r).2.1 hr |>.1)]
    norm_num
  have h_union_eq : ∀ C ⊆ thresholdLevelSet P N p z0,
      ((∫ r in (bathtubPos P N p Zp z0 ∅ ∪ bathtubNeg P N p ∅ z0 ∅) ∪ C,
          (optLocalAccuracy P N p r - X) * mixtureDensity P N p r) /
        ∫ r in (bathtubPos P N p Zp z0 ∅ ∪ bathtubNeg P N p ∅ z0 ∅) ∪ C,
          mixtureDensity P N p r) = -1 / 30 := by
    intro C hC
    have hD_eq : bathtubPos P N p Zp z0 ∅ ∪ bathtubNeg P N p ∅ z0 ∅ =
        {r | z0 ≤ optLocalAccuracy P N p r} := by
      rw [bathtub_classified_union_eq z0 ∅ hsplit]
      ext r; simp [mem_bathtubHoldout_iff]
    have hC_sub_D : C ⊆ bathtubPos P N p Zp z0 ∅ ∪ bathtubNeg P N p ∅ z0 ∅ := fun r hr ↦ by
      rw [hD_eq]; exact (mem_thresholdLevelSet_iff.mp (hC hr)).ge
    rw [union_eq_left.mpr hC_sub_D, hD_eq, ← thresholdNumerator_def, ← thresholdBalance_def,
      hz0_bal]
  have hC0_sub : C0 ⊆ thresholdLevelSet P N p z0 := by
    rw [hS_eq]; intro r hr; exact ⟨hr.1, hr.2.trans (by norm_num)⟩
  have hC0_m : MeasurableSet C0 := measurableSet_Ico
  have h_target : MeetsAccuracyTarget volume P N p X (bathtubPos P N p Zp z0 C0)
      (bathtubNeg P N p ∅ z0 C0) := by
    have hdom := isClassificationDomains_bathtub hP hN hPm hNm hsplit z0 hC0_m
    have h_inter := hdom.mixtureMeasure_inter_pos_neg hP.aemeasurable hN.aemeasurable
      hP.ae_nonneg hN.ae_nonneg hp0 hp1
    have h_u : bathtubPos P N p Zp z0 C0 ∪ bathtubNeg P N p ∅ z0 C0 =
        Ico (0 : ℝ) (1 / 4) ∪ Ico (1 / 2) (3 / 4) := by
      rw [bathtub_classified_union_eq z0 C0 hsplit]
      have h_ge : {r | z0 ≤ optLocalAccuracy P N p r} = Ico 0 (1 / 4) ∪ Ico (1 / 4) (3 / 4) :=
        twoGap_levelSet_ge_eq (ζ := z0) (by norm_num) le_rfl
      ext r; simp only [mem_compl_iff, mem_bathtubHoldout_iff, not_or, not_lt, mem_union]
      have hmem : z0 ≤ optLocalAccuracy P N p r ↔
          r ∈ Ico (0 : ℝ) (1 / 4) ∨ r ∈ Ico (1 / 4) (3 / 4) := by
        simpa [mem_union] using Set.ext_iff.mp h_ge r
      rw [hmem]
      refine ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun h ↦ Or.inr ⟨?_, h.2⟩,
        fun h ↦ h.elim (fun h ↦ ⟨Or.inl h, fun hc ↦ by linarith [h.2, hc.1]⟩)
          fun h ↦ ⟨Or.inr ⟨by linarith [h.1], h.2⟩, fun hc ↦ by linarith [h.1, hc.2]⟩⟩
      by_contra hlt; exact h2 ⟨h.1, not_le.mp hlt⟩
    have h_acc := integral_localAccuracy_mul_mixtureDensity hP hN hp0 hp1
      hdom.measurable_pos hdom.measurable_neg h_inter
    have hdisj2 : Disjoint (Ico (0 : ℝ) (1 / 4)) (Ico (1 / 2) (3 / 4)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 (by linarith [h2.1])
    have hint_loc : Integrable (fun r ↦
        localAccuracy P N p (bathtubPos P N p Zp z0 C0) (bathtubNeg P N p ∅ z0 C0) r *
          mixtureDensity P N p r) volume := by
      refine integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
        (measurable_localAccuracy hPm hNm p
          hdom.measurable_pos hdom.measurable_neg).aemeasurable
        ⟨1, ae_of_all _ fun r ↦ abs_le.mpr ⟨?_, ?_⟩⟩ univ
      · have hQ_nn := mixtureDensity_nonneg hP_nn hN_nn hp0 hp1 r
        have h_nn : 0 ≤ localAccuracy P N p (bathtubPos P N p Zp z0 C0)
            (bathtubNeg P N p ∅ z0 C0) r := by
          by_cases h1 : r ∈ bathtubPos P N p Zp z0 C0
          · rw [localAccuracy_apply_pos h1]; exact div_nonneg (mul_nonneg hp0 (hP_nn r)) hQ_nn
          · by_cases h2 : r ∈ bathtubNeg P N p ∅ z0 C0
            · rw [localAccuracy_apply_neg h1 h2]; exact div_nonneg
                (mul_nonneg (sub_nonneg.mpr hp1) (hN_nn r)) hQ_nn
            · rw [localAccuracy_apply_else h1 h2]
        linarith
      · exact (localAccuracy_le_optLocalAccuracy hP_nn hN_nn hp0 hp1 _ _ r).trans
          (optLocalAccuracy_le_one hP_nn hN_nn hp0 hp1 r)
    have h_loc_eq : ∀ r ∈ bathtubPos P N p Zp z0 C0 ∪ bathtubNeg P N p ∅ z0 C0,
        localAccuracy P N p (bathtubPos P N p Zp z0 C0) (bathtubNeg P N p ∅ z0 C0) r =
          optLocalAccuracy P N p r := fun r hr ↦ by
      rw [← localAccuracy_optBinary_eq hsplit r]
      rcases hr with h1 | h2
      · rw [localAccuracy_apply_pos h1, localAccuracy_apply_pos (mem_bathtubPos_iff.mp h1).1]
      · have h2b := (mem_bathtubNeg_iff.mp h2).1
        have h1n : r ∉ optBinaryPos P N p Zp := (disjoint_optBinary hsplit).notMem_of_mem_right h2b
        have h1b : r ∉ bathtubPos P N p Zp z0 C0 := fun h ↦ h1n (mem_bathtubPos_iff.mp h).1
        rw [localAccuracy_apply_neg h1b h2, localAccuracy_apply_neg h1n h2b]
    rw [meetsAccuracyTarget_iff, ← h_acc, h_u,
      setIntegral_union hdisj2 measurableSet_Ico hint_loc.integrableOn hint_loc.integrableOn,
      setIntegral_union hdisj2 measurableSet_Ico hQ.integrable.integrableOn
        hQ.integrable.integrableOn]
    have hlhs : (∫ r in Ico (0 : ℝ) (1 / 4),
          localAccuracy P N p (bathtubPos P N p Zp z0 C0) (bathtubNeg P N p ∅ z0 C0) r *
            mixtureDensity P N p r) +
        (∫ r in Ico (1 / 2) (3 / 4),
          localAccuracy P N p (bathtubPos P N p Zp z0 C0) (bathtubNeg P N p ∅ z0 C0) r *
            mixtureDensity P N p r) = 2 / 5 := by
      have hsub1 : ∀ r ∈ Ico (0 : ℝ) (1 / 4),
          r ∈ bathtubPos P N p Zp z0 C0 ∪ bathtubNeg P N p ∅ z0 C0 := fun r hr ↦ by
        rw [h_u]; exact Or.inl hr
      have hsub2 : ∀ r ∈ Ico (1 / 2) (3 / 4),
          r ∈ bathtubPos P N p Zp z0 C0 ∪ bathtubNeg P N p ∅ z0 C0 := fun r hr ↦ by
        rw [h_u]; exact Or.inr hr
      rw [setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ by
          rw [h_loc_eq r (hsub1 r hr), (twoGap_values r).1 hr |>.2, (twoGap_values r).1 hr |>.1,
            mul_one]),
        setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ by
          have hr' : r ∈ Ico (1 / 4 : ℝ) (3 / 4) := ⟨by linarith [hr.1], hr.2⟩
          rw [h_loc_eq r (hsub2 r hr), (twoGap_values r).2.1 hr' |>.2,
            (twoGap_values r).2.1 hr' |>.1, mul_one])]
      norm_num
    have hrhs : (∫ r in Ico (0 : ℝ) (1 / 4), mixtureDensity P N p r) +
        (∫ r in Ico (1 / 2) (3 / 4), mixtureDensity P N p r) = 1 / 2 := by
      rw [setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ (twoGap_values r).1 hr |>.1),
        setIntegral_Ico_eq_const (by norm_num) (fun r hr ↦ (twoGap_values r).2.1
          ⟨by linarith [hr.1], hr.2⟩ |>.1)]
      norm_num
    dsimp only [X]; linarith
  exact ⟨lemma1StandingVol_of hP hN hPm hNm havg habove, hz0_bal, heps_bal,
    hS_mass, h_union_eq, hC0_sub, hC0_m, h_target⟩

end ErrataTheorems

section BisectionErratum

/-- Three-step positive-class density on $[0, 1)$ used for the Section 3 bisection erratum. -/
noncomputable def bisectGapPos : ℝ → ℝ := threeStep (1 / 16) (1 / 8) (9 / 5) (1 / 5) 1

/-- Three-step negative-class density on $[0, 1)$ used for the Section 3 bisection erratum. -/
noncomputable def bisectGapNeg : ℝ → ℝ := threeStep (1 / 16) (1 / 8) (1 / 5) (9 / 5) 1

private lemma isProbDensity_bisectGapPos : IsProbDensity volume bisectGapPos :=
  isProbDensity_threeStep (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma isProbDensity_bisectGapNeg : IsProbDensity volume bisectGapNeg :=
  isProbDensity_threeStep (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma bisectGap_values (r : ℝ) :
    (r ∈ Ico (0 : ℝ) (1 / 16) →
      mixtureDensity bisectGapPos bisectGapNeg (1 / 2) r = 1 ∧
      optLocalAccuracy bisectGapPos bisectGapNeg (1 / 2) r = 9 / 10) ∧
    (r ∈ Ico (1 / 16 : ℝ) (1 / 8) →
      mixtureDensity bisectGapPos bisectGapNeg (1 / 2) r = 1 ∧
      optLocalAccuracy bisectGapPos bisectGapNeg (1 / 2) r = 9 / 10) ∧
    (r ∈ Ico (1 / 8 : ℝ) 1 →
      mixtureDensity bisectGapPos bisectGapNeg (1 / 2) r = 1 ∧
      optLocalAccuracy bisectGapPos bisectGapNeg (1 / 2) r = 1 / 2) ∧
    (r ∉ Ico (0 : ℝ) 1 →
      mixtureDensity bisectGapPos bisectGapNeg (1 / 2) r = 0 ∧
      optLocalAccuracy bisectGapPos bisectGapNeg (1 / 2) r = 0) := by
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_, fun hr ↦ ?_⟩
  · have hP := threeStep_eq_Ico₁ (a := 1/16) (b := 1/8) (c₁ := 9/5) (c₂ := 1/5) (c₃ := 1)
      (by norm_num) hr
    have hN := threeStep_eq_Ico₁ (a := 1/16) (b := 1/8) (c₁ := 1/5) (c₂ := 9/5) (c₃ := 1)
      (by norm_num) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r = 1 ∧
      max ((1 / 2 : ℝ) * bisectGapPos r) ((1 - 1 / 2) * bisectGapNeg r) /
        ((1 / 2) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r) = 9 / 10
    dsimp only [bisectGapPos, bisectGapNeg]
    rw [hP, hN]; norm_num
  · have hP := threeStep_eq_Ico₂ (a := 1/16) (b := 1/8) (c₁ := 9/5) (c₂ := 1/5) (c₃ := 1) hr
    have hN := threeStep_eq_Ico₂ (a := 1/16) (b := 1/8) (c₁ := 1/5) (c₂ := 9/5) (c₃ := 1) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r = 1 ∧
      max ((1 / 2 : ℝ) * bisectGapPos r) ((1 - 1 / 2) * bisectGapNeg r) /
        ((1 / 2) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r) = 9 / 10
    dsimp only [bisectGapPos, bisectGapNeg]
    rw [hP, hN]; norm_num
  · have hP := threeStep_eq_Ico₃ (a := 1/16) (b := 1/8) (c₁ := 9/5) (c₂ := 1/5) (c₃ := 1)
      (by norm_num) hr
    have hN := threeStep_eq_Ico₃ (a := 1/16) (b := 1/8) (c₁ := 1/5) (c₂ := 9/5) (c₃ := 1)
      (by norm_num) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r = 1 ∧
      max ((1 / 2 : ℝ) * bisectGapPos r) ((1 - 1 / 2) * bisectGapNeg r) /
        ((1 / 2) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r) = 1 / 2
    dsimp only [bisectGapPos, bisectGapNeg]
    rw [hP, hN]; norm_num
  · have hP := threeStep_eq_zero (a := 1/16) (b := 1/8) (c₁ := 9/5) (c₂ := 1/5) (c₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) hr
    have hN := threeStep_eq_zero (a := 1/16) (b := 1/8) (c₁ := 1/5) (c₂ := 9/5) (c₃ := 1)
      (by norm_num) (by norm_num) (by norm_num) hr
    rw [mixtureDensity_apply, optLocalAccuracy_apply, mixtureDensity_apply]
    change (1 / 2 : ℝ) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r = 0 ∧
      max ((1 / 2 : ℝ) * bisectGapPos r) ((1 - 1 / 2) * bisectGapNeg r) /
        ((1 / 2) * bisectGapPos r + (1 - 1 / 2) * bisectGapNeg r) = 0
    dsimp only [bisectGapPos, bisectGapNeg]
    rw [hP, hN]; norm_num

/-- **Erratum 3 (Section 3, line 232 — Unnormalized vs. normalized bisection residual)**:
Under all standing hypotheses of Lemma 1 ($p = 1/2$, $X = 4/5$, $\epsilon_X = 1/25$, and initial
bisection iterate $\zeta_0 = 3/4$), the unnormalized LHS of Eq. `\eqref{eq:zdef}`
(`thresholdNumerator`) satisfies $|\mathcal{I}_0| = 1/80 \le \epsilon_X$, yet
$|\mathcal{L}[\mathcal{D}_P(\zeta_0), \mathcal{D}_N(\zeta_0)] - X| = 1/10 > \epsilon_X$,
refuting the stopping-error bound asserted on line 232 for the unnormalized residual. Using the
normalized `thresholdBalance` repairs the bound (`avgAccuracy_sub_abs_le_of_thresholdBalance`). -/
theorem erratum_bisection_unnormalized_residual :
    let P := bisectGapPos
    let N := bisectGapNeg
    let p : ℝ := 1 / 2
    let X : ℝ := 4 / 5
    let εX : ℝ := 1 / 25
    let ζ : ℝ := bisectIterate (thresholdNumerator volume P N p X) 0
    let Zp := tieLocus P N p
    Lemma1StandingVol P N p X ∧
    ζ = 3 / 4 ∧
    |thresholdNumerator volume P N p X ζ| = 1 / 80 ∧
    |thresholdNumerator volume P N p X ζ| ≤ εX ∧
    |avgAccuracy volume P N p (bathtubPos P N p Zp ζ ∅) (bathtubNeg P N p ∅ ζ ∅) - X| = 1 / 10 ∧
    εX < |avgAccuracy volume P N p (bathtubPos P N p Zp ζ ∅) (bathtubNeg P N p ∅ ζ ∅) - X| ∧
    |thresholdBalance volume P N p X ζ| = 1 / 10 := by
  intro P N p X εX ζ Zp
  have hP := isProbDensity_bisectGapPos; have hN := isProbDensity_bisectGapNeg
  have hPm : Measurable P := measurable_threeStep _ _ _ _ _
  have hNm : Measurable N := measurable_threeStep _ _ _ _ _
  have hP_nn : ∀ r, 0 ≤ P r := threeStep_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hN_nn : ∀ r, 0 ≤ N r := threeStep_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hQ := isProbDensity_mixtureDensity hP hN (by norm_num : (0 : ℝ) ≤ p) (by norm_num)
  have hp0 : (0 : ℝ) ≤ p := by norm_num
  have hp1 : p ≤ 1 := by norm_num
  have hsplit : IsBinaryTieSplit P N p Zp ∅ :=
    isBinaryTieSplit_tieLocus_empty _ _ _ hPm hNm
  have hζ_val : ζ = 3 / 4 := bisectIterate_zero _
  have h_gt_eq : ∀ η ∈ Ioc (1 / 2 : ℝ) (9 / 10),
      {r | η ≤ optLocalAccuracy P N p r} = Ico 0 (1 / 8) := by
    intro η hη; ext r; simp only [mem_ofPred_eq]
    rcases r_cases_three (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num) r with
      h1 | h2 | h3 | h0
    · rw [(bisectGap_values r).1 h1 |>.2]
      exact iff_of_true hη.2 ⟨h1.1, h1.2.trans (by norm_num)⟩
    · rw [(bisectGap_values r).2.1 h2 |>.2]
      exact iff_of_true hη.2 ⟨by linarith [h2.1], h2.2⟩
    · have hn : r ∉ Ico (0 : ℝ) (1 / 8) := fun h ↦ not_le_of_gt h.2 h3.1
      rw [(bisectGap_values r).2.2.1 h3 |>.2]; exact iff_of_false (by linarith [hη.1]) hn
    · have hn : r ∉ Ico (0 : ℝ) (1 / 8) := fun h ↦ h0 ⟨h.1, h.2.trans (by norm_num)⟩
      rw [(bisectGap_values r).2.2.2 h0 |>.2]; exact iff_of_false (by linarith [hη.1]) hn
  have h_above_eq : {r | X < optLocalAccuracy P N p r} = Ico 0 (1 / 8) := by
    ext r; simp only [mem_ofPred_eq]
    rcases r_cases_three (a := 1 / 16) (b := 1 / 8) (by norm_num) (by norm_num) (by norm_num) r with
      h1 | h2 | h3 | h0
    · rw [(bisectGap_values r).1 h1 |>.2]
      exact iff_of_true (by dsimp only [X]; norm_num) ⟨h1.1, h1.2.trans (by norm_num)⟩
    · rw [(bisectGap_values r).2.1 h2 |>.2]
      exact iff_of_true (by dsimp only [X]; norm_num) ⟨by linarith [h2.1], h2.2⟩
    · have hn : r ∉ Ico (0 : ℝ) (1 / 8) := fun h ↦ not_le_of_gt h.2 h3.1
      rw [(bisectGap_values r).2.2.1 h3 |>.2]; exact iff_of_false (by dsimp only [X]; norm_num) hn
    · have hn : r ∉ Ico (0 : ℝ) (1 / 8) := fun h ↦ h0 ⟨h.1, h.2.trans (by norm_num)⟩
      rw [(bisectGap_values r).2.2.2 h0 |>.2]; exact iff_of_false (by dsimp only [X]; norm_num) hn
  have h_ico_val : ∀ r ∈ Ico (0 : ℝ) (1 / 8),
      mixtureDensity P N p r = 1 ∧ optLocalAccuracy P N p r = 9 / 10 := fun r hr ↦
    (lt_or_ge r (1 / 16)).elim (fun h ↦ (bisectGap_values r).1 ⟨hr.1, h⟩)
      fun h ↦ (bisectGap_values r).2.1 ⟨h, hr.2⟩
  have h_avg : avgAccuracy volume P N p (optBinaryPos P N p Zp) (optBinaryNeg P N p ∅) < X := by
    rw [optBinary_avgAccuracy_eq_integral hP hN hPm hNm hp0 hp1 hsplit]
    have hint : Integrable (fun r ↦ optLocalAccuracy P N p r * mixtureDensity P N p r) volume :=
      integrableOn_univ.mp <| setIntegral_mul_mixtureDensity hP hN hp0 hp1
        (measurable_optLocalAccuracy hPm hNm _).aemeasurable
        ⟨1, ae_of_all _ fun r ↦ abs_le.mpr
          ⟨by linarith [optLocalAccuracy_nonneg hP_nn hN_nn hp0 hp1 r],
           optLocalAccuracy_le_one hP_nn hN_nn hp0 hp1 r⟩⟩ univ
    have hcalc := setIntegral_three_pieces hint (a := 1 / 16) (b := 1 / 8) (v₁ := 9 / 10)
      (v₂ := 9 / 10) (v₃ := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
      (fun r hr ↦ by rw [(bisectGap_values r).1 hr |>.2, (bisectGap_values r).1 hr |>.1, mul_one])
      (fun r hr ↦ by rw [(bisectGap_values r).2.1 hr |>.2, (bisectGap_values r).2.1 hr |>.1,
        mul_one])
      (fun r hr ↦ by rw [(bisectGap_values r).2.2.1 hr |>.2, (bisectGap_values r).2.2.1 hr |>.1,
        mul_one])
      (fun r hr ↦ by rw [(bisectGap_values r).2.2.2 hr |>.2, (bisectGap_values r).2.2.2 hr |>.1,
        mul_zero])
    dsimp only [X]; linarith
  have h_above_pos : 0 < mixtureMeasure volume P N p {r | X < optLocalAccuracy P N p r} := by
    rw [h_above_eq]
    have h_real : (mixtureMeasure volume P N p).real (Ico 0 (1 / 8)) = 1 / 8 := by
      rw [mixtureMeasure_real_eq_setIntegral hP hN hp0 hp1 measurableSet_Ico,
        setIntegral_Ico_eq_const (by norm_num) fun r hr ↦ (h_ico_val r hr).1]
      norm_num
    rw [pos_iff_ne_zero]; intro h0
    rw [measureReal_def, h0, ENNReal.toReal_zero] at h_real; norm_num at h_real
  have h_set_eq : {r | ζ ≤ optLocalAccuracy P N p r} = Ico 0 (1 / 8) := by
    rw [hζ_val]; exact h_gt_eq (3 / 4) (by norm_num)
  have h_mass : (∫ r in {r | ζ ≤ optLocalAccuracy P N p r}, mixtureDensity P N p r) = 1 / 8 := by
    rw [h_set_eq, setIntegral_Ico_eq_const (by norm_num) fun r hr ↦ (h_ico_val r hr).1]
    norm_num
  have h_num : thresholdNumerator volume P N p X ζ = 1 / 80 := by
    rw [thresholdNumerator_def, h_set_eq, setIntegral_Ico_eq_const (c := 1 / 10) (by norm_num)
      fun r hr ↦ by rw [(h_ico_val r hr).2, (h_ico_val r hr).1]; dsimp only [X]; norm_num]
    norm_num
  have h_bal : thresholdBalance volume P N p X ζ = 1 / 10 := by
    rw [thresholdBalance_def, h_num, h_mass]; norm_num
  have h_acc_eq : avgAccuracy volume P N p (bathtubPos P N p Zp ζ ∅)
      (bathtubNeg P N p ∅ ζ ∅) - X = 1 / 10 := by
    rw [← thresholdBalance_eq_avgAccuracy_sub hP hN hPm hNm hp0 hp1 hsplit
      (by rw [h_mass]; norm_num), h_bal]
  exact ⟨lemma1StandingVol_of hP hN hPm hNm h_avg h_above_pos, hζ_val,
    by rw [h_num]; norm_num, by rw [h_num]; dsimp only [εX]; norm_num,
    by rw [h_acc_eq]; norm_num, by rw [h_acc_eq]; dsimp only [εX]; norm_num,
    by rw [h_bal]; norm_num⟩

end BisectionErratum

end Papers.arxiv_2202_00494
