module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Dustin, Bertrand Clarke, "Testing for
   the Important Components of Posterior Predictive Variance", arXiv:2209.00636 (v1),
   https://arxiv.org/abs/2209.00636. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Resampling.Bootstrap
public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2209_00636.VarianceDecomposition

/-!
# Two-Stage Bootstrap Variance-Proportion Testing and Coverage-Constrained Model Selection

Formalization of the nonparametric bootstrap hypothesis-testing procedure for posterior predictive
variance proportions (Section 2, Subsection 3.3, and Sections 4–5) and empirical
coverage-constrained minimum-variance model-list selection (Section 2 and Section 6) of Dean Dustin
and Bertrand Clarke, *Testing for the Important Components of Posterior Predictive Variance*
(`arXiv:2209.00636v1`, `siuro_article.tex`), proved under standard Lean axioms on canonical
`Mathlib` and `PaperLib` carriers.

## Main declarations

* `Papers.arxiv_2209_00636.varianceRatioNull`, `Papers.arxiv_2209_00636.varianceRatioAlt`,
  `Papers.arxiv_2209_00636.varianceRatioAlt_iff_not_null`,
  `Papers.arxiv_2209_00636.ae_eq_zero_of_forall_pos_varianceRatioAlt`,
  `Papers.arxiv_2209_00636.condExp_eq_of_forall_pos_varianceRatioAlt`: variance-proportion
  hypotheses `H₀ : E[Z] ≥ τ` vs. `H₁ : E[Z] < τ` and a.s. vanishing of between-factor variance.
* `Papers.arxiv_2209_00636.sampleStdErr`, `Papers.arxiv_2209_00636.bootstrapTStat`,
  `Papers.arxiv_2209_00636.sampleStdErr_pos_iff`,
  `Papers.arxiv_2209_00636.strictAnti_bootstrapTStat`: sample standard error and first-stage
  bootstrap `t`-statistic `t = (z̄ - τ) / SE(z̄)`.
* `Papers.arxiv_2209_00636.literalShiftedResample`,
  `Papers.arxiv_2209_00636.literalBootstrapTStat`, `Papers.arxiv_2209_00636.estimatedASL`,
  `Papers.arxiv_2209_00636.literalBootstrapTStat_eq_zero`,
  `Papers.arxiv_2209_00636.estimatedASL_literalBootstrapTStat`: literal resample-mean centering
  and its collapse to `t̃_j = 0` and `{0, 1}`-valued ASL.
* `Papers.arxiv_2209_00636.nullShiftedResample`,
  `Papers.arxiv_2209_00636.repairedBootstrapTStat`,
  `Papers.arxiv_2209_00636.exactBootstrapASL`,
  `Papers.arxiv_2209_00636.estimatedRepairedASL`,
  `Papers.arxiv_2209_00636.repairedBootstrapTStat_eq`,
  `Papers.arxiv_2209_00636.integral_sampleMean_nullShiftedResample_bootstrapSampleLaw`,
  `Papers.arxiv_2209_00636.antitone_exactBootstrapASL`,
  `Papers.arxiv_2209_00636.exactBootstrapASL_fin_three_witness`: repaired Efron–Tibshirani
  null-shifted bootstrap, null-mean calibration, pivotal form, conditioning on non-degenerate
  resamples (`0 < sampleStdErr z'`), antitonicity, and `Fin 3` witness (`1 / 3`).
* `Papers.arxiv_2209_00636.empiricalCoverage`,
  `Papers.arxiv_2209_00636.isDeltaAdmissibleCoverage`,
  `Papers.arxiv_2209_00636.exists_minVarianceAdmissibleModelList`: empirical prediction-interval
  coverage and existence of variance-minimizing `δ`-admissible candidate model lists.

## Source correspondence

* `siuro_article.tex` Section 2, Subsection 3.3, Section 4, and Section 5: Section 1 below
  (Subsection 3.3 omits `E` inside `Var_{V₁} E(Y_{n+1} | D_n, V₁)` in two hypothesis displays,
  written in full in Section 2 and later in Subsection 3.3).
* `siuro_article.tex` Subsection 3.3, Table 4, and Table 7: Sections 2 and 3 below (see
  `README.md#formalization-notes` for the second-stage bootstrap centering note).
* `siuro_article.tex` Section 2 and Section 6: Section 4 below.
-/

public section

namespace Papers.arxiv_2209_00636

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal BigOperators

/-! ### 1. Variance-Proportion Hypotheses and Vanishing Criteria -/

section VarianceRatioHypotheses

section FixedSpace
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Null hypothesis `H₀ : E[Z] ≥ τ` on expected variance proportion (`siuro_article.tex` L1033). -/
def varianceRatioNull (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) : Prop := τ ≤ ∫ ω, Z ω ∂P
/-- Unfolding formula for `varianceRatioNull`. -/
theorem varianceRatioNull_def (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) :
    varianceRatioNull P Z τ = (τ ≤ ∫ ω, Z ω ∂P) := by rfl
/-- Logical characterization of `varianceRatioNull`. -/
@[simp, grind =]
theorem varianceRatioNull_iff (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) :
    varianceRatioNull P Z τ ↔ τ ≤ ∫ ω, Z ω ∂P := Iff.rfl

/-- Alternative hypothesis `H₁ : E[Z] < τ` (`siuro_article.tex` L373, L1036). -/
def varianceRatioAlt (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) : Prop := ∫ ω, Z ω ∂P < τ
/-- Unfolding formula for `varianceRatioAlt`. -/
theorem varianceRatioAlt_def (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) :
    varianceRatioAlt P Z τ = (∫ ω, Z ω ∂P < τ) := by rfl
/-- Logical characterization of `varianceRatioAlt`. -/
@[simp, grind =]
theorem varianceRatioAlt_iff (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) :
    varianceRatioAlt P Z τ ↔ ∫ ω, Z ω ∂P < τ := Iff.rfl

/-- Exact dichotomy between `varianceRatioAlt` and negation of `varianceRatioNull`. -/
theorem varianceRatioAlt_iff_not_null (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) :
    varianceRatioAlt P Z τ ↔ ¬ varianceRatioNull P Z τ := not_le.symm

/-- Mutual exclusivity of `varianceRatioNull` and `varianceRatioAlt` at every threshold `τ`. -/
theorem not_varianceRatioNull_and_alt (P : Measure Ω) (Z : Ω → ℝ) (τ : ℝ) :
    ¬ (varianceRatioNull P Z τ ∧ varianceRatioAlt P Z τ) := fun ⟨h0, h1⟩ ↦ not_lt_of_ge h0 h1

/-- `varianceRatioNull P Z` is antitone in the threshold `τ`. -/
theorem antitone_varianceRatioNull (P : Measure Ω) (Z : Ω → ℝ) :
    Antitone (varianceRatioNull P Z) := fun _ _ hτ h0 ↦ le_trans hτ h0

/-- `varianceRatioAlt P Z` is monotone in the threshold `τ`. -/
theorem monotone_varianceRatioAlt (P : Measure Ω) (Z : Ω → ℝ) :
    Monotone (varianceRatioAlt P Z) := fun _ _ hτ h1 ↦ lt_of_lt_of_le h1 hτ

/-- If `0 ≤ᵐ[P] Z`, `Integrable Z P`, and `varianceRatioAlt P Z τ` holds for every `τ > 0`, then
`∫ ω, Z ω ∂P = 0` and `Z =ᵐ[P] 0` (`siuro_article.tex` L1081–1084). -/
theorem ae_eq_zero_of_forall_pos_varianceRatioAlt {P : Measure Ω} {Z : Ω → ℝ}
    (hZ_nonneg : 0 ≤ᵐ[P] Z) (hZ_int : Integrable Z P)
    (halt : ∀ τ : ℝ, 0 < τ → varianceRatioAlt P Z τ) :
    ∫ ω, Z ω ∂P = 0 ∧ Z =ᵐ[P] 0 := by
  have hint0 : ∫ ω, Z ω ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hZ_nonneg)
    by_contra hpos; exact lt_irrefl _ (halt _ (not_le.mp hpos))
  exact ⟨hint0, (integral_eq_zero_iff_of_nonneg_ae hZ_nonneg hZ_int).mp hint0⟩

end FixedSpace

/-- **P-ANOVA factor-elimination implication** (`siuro_article.tex` L1081–1084): when total
predictive variance given `mD` is a.s. positive and `varianceRatioAlt` holds at every `τ > 0` for
`Z(ω) = Var[μ[Y | mD ⊔ mV]; μ | mD](ω) / Var[Y; μ | mD](ω)`, between-factor variance vanishes a.s.
and `μ[Y | mD ⊔ mV] =ᵐ[μ] μ[Y | mD]`. -/
theorem condExp_eq_of_forall_pos_varianceRatioAlt {Ω : Type*} {mD mV : MeasurableSpace Ω}
    [m₀ : MeasurableSpace Ω] (hmD : mD ≤ m₀) (hmV : mV ≤ m₀) {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : MemLp Y 2 μ)
    (hvar_pos : ∀ᵐ ω ∂μ, 0 < Var[Y; μ | mD] ω)
    (halt : ∀ τ : ℝ, 0 < τ →
      varianceRatioAlt μ (fun ω ↦ Var[μ[Y | mD ⊔ mV]; μ | mD] ω / Var[Y; μ | mD] ω) τ) :
    Var[μ[Y | mD ⊔ mV]; μ | mD] =ᵐ[μ] 0 ∧
      μ[Y | mD ⊔ mV] =ᵐ[μ] μ[Y | mD] ∧
      Var[Y; μ | mD] =ᵐ[μ] μ[Var[Y; μ | mD ⊔ mV] | mD] := by
  let Z : Ω → ℝ := fun ω ↦ Var[μ[Y | mD ⊔ mV]; μ | mD] ω / Var[Y; μ | mD] ω
  have hltv := lawTotalVariance_cond hmD hmV hY
  have hA := component_condExp_condVar_nonneg (μ := μ) (m₁ := mD) (m₂ := mD ⊔ mV) Y
  have hB := component_condVar_condExp_nonneg (μ := μ) (m₁ := mD) (m₂ := mD ⊔ mV) Y
  have hZ_Icc : ∀ᵐ ω ∂μ, Z ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hltv, hA, hB, hvar_pos] with ω hsum hAω hBω hVω
    exact varianceProportion_mem_Icc hBω hAω hVω (by simpa [Pi.add_apply, add_comm] using hsum)
  have hZ_sm : StronglyMeasurable Z :=
    ((stronglyMeasurable_condVar (m := mD) (X := μ[Y | mD ⊔ mV]) (μ := μ)).mono hmD).div
      ((stronglyMeasurable_condVar (m := mD) (X := Y) (μ := μ)).mono hmD)
  have hZ_int : Integrable Z μ := by
    refine (integrable_const (1 : ℝ)).mono' hZ_sm.aestronglyMeasurable ?_
    filter_upwards [hZ_Icc] with ω hω using (Real.norm_of_nonneg hω.1).trans_le hω.2
  have hZ_zero : Z =ᵐ[μ] 0 :=
    (ae_eq_zero_of_forall_pos_varianceRatioAlt (hZ_Icc.mono fun _ h ↦ h.1) hZ_int halt).2
  have hB_zero : Var[μ[Y | mD ⊔ mV]; μ | mD] =ᵐ[μ] 0 := by
    filter_upwards [hZ_zero, hvar_pos] with ω hZω hVω
    exact (div_eq_zero_iff.mp hZω).resolve_right hVω.ne'
  have hcond_eq : μ[Y | mD ⊔ mV] =ᵐ[μ] μ[Y | mD] :=
    ((condVar_ae_eq_zero_iff hmD (hY.condExp one_le_two)).mp hB_zero).trans
      (condExp_condExp_of_le le_sup_left (sup_le hmD hmV))
  have hvar_eq : Var[Y; μ | mD] =ᵐ[μ] μ[Var[Y; μ | mD ⊔ mV] | mD] := by
    filter_upwards [hltv, hB_zero] with ω hsum hBω
    simp only [Pi.add_apply, Pi.zero_apply] at hsum hBω; linarith
  exact ⟨hB_zero, hcond_eq, hvar_eq⟩

end VarianceRatioHypotheses

/-! ### 2. Sample Standard Error and First-Stage Bootstrap `t`-Statistic -/

section SampleStdErrAndTStat

variable {ι : Type*} [Fintype ι]

/-- Unbiased sample standard error of the mean `SE(z̄) = √(∑_b (z_b - z̄)² / (B (B - 1)))` for
`z : ι → ℝ` (`siuro_article.tex` L1051–1055). -/
def sampleStdErr (z : ι → ℝ) : ℝ :=
  √(sampleSumSqDev z / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)))
/-- Unfolding formula for `sampleStdErr`. -/
theorem sampleStdErr_def (z : ι → ℝ) :
    sampleStdErr z =
      √(sampleSumSqDev z / ((Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1))) := by rfl

/-- `sampleStdErr` is nonnegative on every finite sample. -/
theorem sampleStdErr_nonneg (z : ι → ℝ) : 0 ≤ sampleStdErr z := Real.sqrt_nonneg _

/-- Positive `sampleStdErr z` implies `2 ≤ Fintype.card ι`. -/
theorem two_le_card_of_sampleStdErr_pos {z : ι → ℝ} (hz : 0 < sampleStdErr z) :
    2 ≤ Fintype.card ι := by
  by_contra hlt
  have hle : Fintype.card ι = 0 ∨ Fintype.card ι = 1 := by omega
  rw [sampleStdErr_def] at hz
  rcases hle with h0 | h1
  · simp [h0] at hz
  · simp [h1] at hz

/-- For `2 ≤ Fintype.card ι`, `sampleStdErr z = 0` iff all coordinates of `z` coincide. -/
theorem sampleStdErr_eq_zero_iff (hcard : 2 ≤ Fintype.card ι) (z : ι → ℝ) :
    sampleStdErr z = 0 ↔ ∀ i j, z i = z j := by
  have hn : (2 : ℝ) ≤ Fintype.card ι := Nat.ofNat_le_cast.mpr hcard
  have hden : 0 < (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) :=
    mul_pos (by linarith) (by linarith)
  rw [sampleStdErr_def, Real.sqrt_eq_zero (div_nonneg (sampleSumSqDev_nonneg z) hden.le),
    div_eq_zero_iff, or_iff_left hden.ne', sampleSumSqDev_eq_zero_iff_eq]

/-- For `2 ≤ Fintype.card ι`, `0 < sampleStdErr z` iff `z` takes at least two distinct values. -/
theorem sampleStdErr_pos_iff (hcard : 2 ≤ Fintype.card ι) (z : ι → ℝ) :
    0 < sampleStdErr z ↔ ∃ i j, z i ≠ z j := by
  have h := not_congr (sampleStdErr_eq_zero_iff hcard z)
  push Not at h
  exact ⟨fun hp ↦ h.mp hp.ne', fun hne ↦ lt_of_le_of_ne (sampleStdErr_nonneg z) (h.mpr hne).symm⟩

/-- Shift invariance of `sampleStdErr` under adding a constant. -/
@[simp]
theorem sampleStdErr_add_const (z : ι → ℝ) (c : ℝ) :
    sampleStdErr (fun b ↦ z b + c) = sampleStdErr z := by
  rw [sampleStdErr_def, sampleSumSqDev_add_const, ← sampleStdErr_def]

/-- Shift invariance of `sampleStdErr` under subtracting a constant. -/
@[simp]
theorem sampleStdErr_sub_const (z : ι → ℝ) (c : ℝ) :
    sampleStdErr (fun b ↦ z b - c) = sampleStdErr z := by
  simpa only [sub_eq_add_neg] using sampleStdErr_add_const z (-c)

/-- Positive homogeneity of `sampleStdErr` under scalar multiplication. -/
theorem sampleStdErr_const_mul (c : ℝ) (z : ι → ℝ) :
    sampleStdErr (fun b ↦ c * z b) = |c| * sampleStdErr z := by
  rw [sampleStdErr_def, sampleSumSqDev_const_mul, mul_div_assoc, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, ← sampleStdErr_def]

/-- First-stage bootstrap `t`-statistic `t = (z̄ - τ) / SE(z̄)` (`siuro_article.tex` L1054). -/
def bootstrapTStat (z : ι → ℝ) (τ : ℝ) : ℝ := (sampleMean z - τ) / sampleStdErr z
/-- Unfolding formula for `bootstrapTStat`. -/
theorem bootstrapTStat_def (z : ι → ℝ) (τ : ℝ) :
    bootstrapTStat z τ = (sampleMean z - τ) / sampleStdErr z := by rfl

/-- Sign characterization: when `0 < sampleStdErr z`, `0 ≤ bootstrapTStat z τ ↔ τ ≤ sampleMean z`.
-/
theorem bootstrapTStat_nonneg_iff {z : ι → ℝ} (hse : 0 < sampleStdErr z) (τ : ℝ) :
    0 ≤ bootstrapTStat z τ ↔ τ ≤ sampleMean z := by
  rw [bootstrapTStat_def, le_div_iff₀ hse, zero_mul, sub_nonneg]

/-- When `0 < sampleStdErr z`, `bootstrapTStat z` is strictly antitone in `τ`. -/
theorem strictAnti_bootstrapTStat {z : ι → ℝ} (hse : 0 < sampleStdErr z) :
    StrictAnti (bootstrapTStat z) :=
  fun _ _ hτ ↦ div_lt_div_of_pos_right (sub_lt_sub_left hτ _) hse

/-- When `0 < sampleStdErr z`, `bootstrapTStat z` is antitone in `τ`. -/
theorem antitone_bootstrapTStat {z : ι → ℝ} (hse : 0 < sampleStdErr z) :
    Antitone (bootstrapTStat z) := (strictAnti_bootstrapTStat hse).antitone

end SampleStdErrAndTStat

/-! ### 3. Literal Resample-Mean Centering vs. Repaired Null-Shifted Bootstrap -/

section SecondStageBootstrap

private lemma indicator_avg_mem_Icc {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    ((∑ i : ι, if p i then (1 : ℝ) else 0) / (Fintype.card ι : ℝ)) ∈ Set.Icc 0 1 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
    have h0 : 0 ≤ ∑ i : ι, if p i then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have h1 : (∑ i : ι, if p i then (1 : ℝ) else 0) ≤ Fintype.card ι := by
      calc (∑ i : ι, if p i then (1 : ℝ) else 0)
          ≤ ∑ _ : ι, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = Fintype.card ι := by simp
    exact ⟨div_nonneg h0 hpos.le, (div_le_one hpos).mpr h1⟩

/-- Literal second-stage shifted resample `z̃'_b = z'_b - (z̄' - τ)` (`siuro_article.tex` L1068). -/
def literalShiftedResample {ι : Type*} [Fintype ι] (z' : ι → ℝ) (τ : ℝ) : ι → ℝ :=
  fun b ↦ z' b - (sampleMean z' - τ)
/-- Unfolding formula for `literalShiftedResample`. -/
theorem literalShiftedResample_def {ι : Type*} [Fintype ι] (z' : ι → ℝ) (τ : ℝ) :
    literalShiftedResample z' τ = fun b ↦ z' b - (sampleMean z' - τ) := by rfl
/-- Coordinatewise evaluation of `literalShiftedResample`. -/
@[simp, grind =]
theorem literalShiftedResample_apply {ι : Type*} [Fintype ι] (z' : ι → ℝ) (τ : ℝ) (b : ι) :
    literalShiftedResample z' τ b = z' b - (sampleMean z' - τ) := by rfl

/-- Every nonempty `literalShiftedResample z' τ` has deterministic sample mean `τ` (L1071–1072). -/
theorem sampleMean_literalShiftedResample {ι : Type*} [Fintype ι] [Nonempty ι] (z' : ι → ℝ)
    (τ : ℝ) : sampleMean (literalShiftedResample z' τ) = τ := by
  have heq : literalShiftedResample z' τ = fun b ↦ z' b + (τ - sampleMean z') := by
    ext b; simp only [literalShiftedResample_apply]; ring
  rw [heq, sampleMean_add_const]; ring

/-- `literalShiftedResample` preserves the resample standard error `sampleStdErr z'`. -/
@[simp]
theorem sampleStdErr_literalShiftedResample {ι : Type*} [Fintype ι] (z' : ι → ℝ) (τ : ℝ) :
    sampleStdErr (literalShiftedResample z' τ) = sampleStdErr z' :=
  sampleStdErr_sub_const z' (sampleMean z' - τ)

/-- Literal second-stage bootstrap `t`-statistic `t̃_j` (`siuro_article.tex` L1074). -/
def literalBootstrapTStat {ι : Type*} [Fintype ι] (z' : ι → ℝ) (τ : ℝ) : ℝ :=
  bootstrapTStat (literalShiftedResample z' τ) τ
/-- Unfolding formula for `literalBootstrapTStat`. -/
theorem literalBootstrapTStat_def {ι : Type*} [Fintype ι] (z' : ι → ℝ) (τ : ℝ) :
    literalBootstrapTStat z' τ = bootstrapTStat (literalShiftedResample z' τ) τ := by rfl

/-- **Degeneracy of literal resample-mean centering**: `literalBootstrapTStat z' τ = 0` identically
for every nonempty resample `z'` and every `τ` (`siuro_article.tex` L1068–1075). -/
@[simp]
theorem literalBootstrapTStat_eq_zero {ι : Type*} [Fintype ι] [Nonempty ι] (z' : ι → ℝ) (τ : ℝ) :
    literalBootstrapTStat z' τ = 0 := by
  rw [literalBootstrapTStat_def, bootstrapTStat_def, sampleMean_literalShiftedResample, sub_self,
    zero_div]

/-- Monte Carlo achieved significance level `J⁻¹ ∑_j I(tBoot_j ≤ tObs)` (`siuro_article.tex` L1079).
-/
def estimatedASL {κ : Type*} [Fintype κ] (tBoot : κ → ℝ) (tObs : ℝ) : ℝ :=
  (∑ j : κ, if tBoot j ≤ tObs then (1 : ℝ) else 0) / (Fintype.card κ : ℝ)
/-- Unfolding formula for `estimatedASL`. -/
theorem estimatedASL_def {κ : Type*} [Fintype κ] (tBoot : κ → ℝ) (tObs : ℝ) :
    estimatedASL tBoot tObs =
      (∑ j : κ, if tBoot j ≤ tObs then (1 : ℝ) else 0) / (Fintype.card κ : ℝ) := by rfl

/-- `estimatedASL` always lies in `[0, 1]`. -/
theorem estimatedASL_mem_Icc {κ : Type*} [Fintype κ] (tBoot : κ → ℝ) (tObs : ℝ) :
    estimatedASL tBoot tObs ∈ Set.Icc 0 1 := indicator_avg_mem_Icc _

/-- `estimatedASL tBoot` is monotone in the observed statistic `tObs`. -/
theorem monotone_estimatedASL {κ : Type*} [Fintype κ] (tBoot : κ → ℝ) :
    Monotone (estimatedASL tBoot) := by
  intro t₁ t₂ ht
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans ht) h2
  · exact zero_le_one
  · exact le_rfl

/-- **Collapse of literal `estimatedASL`**: under `literalBootstrapTStat`, `estimatedASL` equals
`if 0 ≤ tObs then 1 else 0`. -/
theorem estimatedASL_literalBootstrapTStat {ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nonempty κ] (z' : κ → ι → ℝ) (τ tObs : ℝ) :
    estimatedASL (fun j ↦ literalBootstrapTStat (z' j) τ) tObs =
      if 0 ≤ tObs then 1 else 0 := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [estimatedASL_def]
  simp only [literalBootstrapTStat_eq_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  split_ifs <;> simp [hne]

/-- Under `literalBootstrapTStat`, `estimatedASL` never equals any `p ∈ (0, 1)` (such as `0.0095`,
`0.014`, `0.16`, or `0.03` in Sections 2, 4.3, and 5). -/
theorem estimatedASL_literalBootstrapTStat_ne_of_mem_Ioo {ι κ : Type*} [Fintype ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] (z' : κ → ι → ℝ) (τ tObs : ℝ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    estimatedASL (fun j ↦ literalBootstrapTStat (z' j) τ) tObs ≠ p := by
  rw [estimatedASL_literalBootstrapTStat]; split_ifs
  · exact hp.2.ne'
  · exact hp.1.ne

/-- **Repaired Efron–Tibshirani null-shifted resample** `z̃'_b = z'_b - (z̄ - τ)`, translating by
the first-stage bootstrap sample mean `sampleMean z`. -/
def nullShiftedResample {κ ι : Type*} [Fintype κ] (z : κ → ℝ) (z' : ι → ℝ) (τ : ℝ) : ι → ℝ :=
  fun b ↦ z' b - (sampleMean z - τ)
/-- Unfolding formula for `nullShiftedResample`. -/
theorem nullShiftedResample_def {κ ι : Type*} [Fintype κ] (z : κ → ℝ) (z' : ι → ℝ) (τ : ℝ) :
    nullShiftedResample z z' τ = fun b ↦ z' b - (sampleMean z - τ) := by rfl
/-- Coordinatewise evaluation of `nullShiftedResample`. -/
@[simp, grind =]
theorem nullShiftedResample_apply {κ ι : Type*} [Fintype κ] (z : κ → ℝ) (z' : ι → ℝ) (τ : ℝ)
    (b : ι) : nullShiftedResample z z' τ b = z' b - (sampleMean z - τ) := by rfl

/-- Sample mean of `nullShiftedResample z z' τ` equals `sampleMean z' - sampleMean z + τ`. -/
theorem sampleMean_nullShiftedResample {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    (z : κ → ℝ) (z' : ι → ℝ) (τ : ℝ) :
    sampleMean (nullShiftedResample z z' τ) = sampleMean z' - sampleMean z + τ := by
  have heq : nullShiftedResample z z' τ = fun b ↦ z' b + (τ - sampleMean z) := by
    ext b; simp only [nullShiftedResample_apply]; ring
  rw [heq, sampleMean_add_const]; ring

/-- `nullShiftedResample` preserves the resample standard error `sampleStdErr z'`. -/
@[simp]
theorem sampleStdErr_nullShiftedResample {κ ι : Type*} [Fintype κ] [Fintype ι] (z : κ → ℝ)
    (z' : ι → ℝ) (τ : ℝ) : sampleStdErr (nullShiftedResample z z' τ) = sampleStdErr z' :=
  sampleStdErr_sub_const z' (sampleMean z - τ)

private lemma inv_card_sum_nullShift {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ) (τ : ℝ) :
    ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ k : κ, (z k - (sampleMean z - τ)) = τ := by
  have hsum : (∑ k : κ, (z k - (sampleMean z - τ))) = ∑ k : κ, (z k + (τ - sampleMean z)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum, ← div_eq_inv_mul, ← sampleMean_apply, sampleMean_add_const]; ring

/-- **Null-mean calibration under `bootstrapSampleLaw`**: the conditional bootstrap expectation of
`sampleMean (nullShiftedResample z z' τ)` equals `τ` (`siuro_article.tex` L1071–1072). -/
theorem integral_sampleMean_nullShiftedResample_bootstrapSampleLaw (ι : Type*) [Fintype ι]
    [Nonempty ι] {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ) (τ : ℝ) :
    ∫ z', sampleMean (nullShiftedResample z z' τ) ∂bootstrapSampleLaw ι z = τ := by
  let g : ℝ → ℝ := fun u ↦ u - (sampleMean z - τ)
  have hlhs : (fun y : ι → ℝ ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i)) =
      fun z' : ι → ℝ ↦ sampleMean (nullShiftedResample z z' τ) := by
    ext z'; simp [g, sampleMean_apply, div_eq_inv_mul]
  rw [← hlhs,
    integral_sampleMean_bootstrapSampleLaw (ι := ι) (g := g) (measurable_id.sub_const _) z]
  exact inv_card_sum_nullShift z τ

/-- Conditional bootstrap variance of `sampleMean (nullShiftedResample z z' τ)` under
`bootstrapSampleLaw ι z` equals `sampleSumSqDev z / (|ι| · |κ|)`. -/
theorem variance_sampleMean_nullShiftedResample_bootstrapSampleLaw (ι : Type*) [Fintype ι]
    [Nonempty ι] {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ) (τ : ℝ) :
    Var[fun z' ↦ sampleMean (nullShiftedResample z z' τ); bootstrapSampleLaw ι z] =
      sampleSumSqDev z / ((Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
  let g : ℝ → ℝ := fun u ↦ u - (sampleMean z - τ)
  have hlhs : (fun y : ι → ℝ ↦ ((Fintype.card ι : ℕ) : ℝ)⁻¹ * ∑ i : ι, g (y i)) =
      fun z' : ι → ℝ ↦ sampleMean (nullShiftedResample z z' τ) := by
    ext z'; simp [g, sampleMean_apply, div_eq_inv_mul]
  have hsq : (∑ k : κ, (g (z k) - τ) ^ 2) = sampleSumSqDev z := by
    rw [sampleSumSqDev_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g]; ring
  rw [← hlhs,
    variance_sampleMean_bootstrapSampleLaw (ι := ι) (g := g) (measurable_id.sub_const _) z,
    inv_card_sum_nullShift z τ, hsq, inv_mul_eq_div]

/-- Repaired second-stage bootstrap `t`-statistic evaluated on `nullShiftedResample z z' τ`. -/
def repairedBootstrapTStat {κ ι : Type*} [Fintype κ] [Fintype ι] (z : κ → ℝ) (z' : ι → ℝ)
    (τ : ℝ) : ℝ :=
  bootstrapTStat (nullShiftedResample z z' τ) τ
/-- Unfolding formula for `repairedBootstrapTStat`. -/
theorem repairedBootstrapTStat_def {κ ι : Type*} [Fintype κ] [Fintype ι] (z : κ → ℝ) (z' : ι → ℝ)
    (τ : ℝ) : repairedBootstrapTStat z z' τ = bootstrapTStat (nullShiftedResample z z' τ) τ := by
  rfl

private lemma measurable_sampleStdErr {ι : Type*} [Fintype ι] :
    Measurable (sampleStdErr : (ι → ℝ) → ℝ) := by
  unfold sampleStdErr; exact (measurable_sampleSumSqDev.div_const _).sqrt

private lemma measurable_repairedBootstrapTStat {κ ι : Type*} [Fintype κ] [Fintype ι] (z : κ → ℝ)
    (τ : ℝ) : Measurable (fun z' : ι → ℝ ↦ repairedBootstrapTStat z z' τ) := by
  unfold repairedBootstrapTStat bootstrapTStat nullShiftedResample
  have hm : Measurable (sampleMean : (ι → ℝ) → ℝ) := by rw [sampleMean_def]; fun_prop
  have hshift : Measurable (fun z' : ι → ℝ ↦ fun b : ι ↦ z' b - (sampleMean z - τ)) := by fun_prop
  exact ((hm.comp hshift).sub_const τ).div (measurable_sampleStdErr.comp hshift)

/-- **Pivotal identity**: for nonempty `ι`, `repairedBootstrapTStat z z' τ` equals
`(sampleMean z' - sampleMean z) / sampleStdErr z'`, independent of `τ`. -/
theorem repairedBootstrapTStat_eq {κ ι : Type*} [Fintype κ] [Fintype ι] [Nonempty ι] (z : κ → ℝ)
    (z' : ι → ℝ) (τ : ℝ) :
    repairedBootstrapTStat z z' τ = (sampleMean z' - sampleMean z) / sampleStdErr z' := by
  rw [repairedBootstrapTStat_def, bootstrapTStat_def, sampleMean_nullShiftedResample,
    sampleStdErr_nullShiftedResample]
  congr 1; ring

/-- Cleared-denominator characterization on non-degenerate samples (`0 < sampleStdErr z` and
`0 < sampleStdErr z'`). -/
theorem repairedBootstrapTStat_le_bootstrapTStat_iff {κ ι : Type*} [Fintype κ] [Fintype ι]
    [Nonempty ι] {z : κ → ℝ} {z' : ι → ℝ} (hz : 0 < sampleStdErr z) (hz' : 0 < sampleStdErr z')
    (τ : ℝ) : repairedBootstrapTStat z z' τ ≤ bootstrapTStat z τ ↔
      (sampleMean z' - sampleMean z) * sampleStdErr z ≤ (sampleMean z - τ) * sampleStdErr z' := by
  rw [repairedBootstrapTStat_eq, bootstrapTStat_def, div_le_div_iff₀ hz' hz]

private lemma bootstrapSampleLaw_real_eq_sum_div (ι : Type*) [Fintype ι] [DecidableEq ι]
    {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ) {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    (p : (ι → ℝ) → Prop) [DecidablePred p] (hp : ∀ z', z' ∈ s ↔ p z') :
    (bootstrapSampleLaw ι z).real s =
      (∑ k : ι → κ, if p (fun i ↦ z (k i)) then (1 : ℝ) else 0) /
        ((Fintype.card κ : ℝ) ^ Fintype.card ι) := by
  have hsm : StronglyMeasurable (s.indicator (1 : (ι → ℝ) → ℝ)) :=
    stronglyMeasurable_const.indicator hs
  rw [← integral_indicator_one hs,
    integral_bootstrapSampleLaw (F := s.indicator (1 : (ι → ℝ) → ℝ)) hsm z, smul_eq_mul,
    inv_mul_eq_div]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hk : p (fun i ↦ z (k i))
  · have hmem : (fun i ↦ z (k i)) ∈ s := (hp _).mpr hk; simp [hk, hmem]
  · have hnmem : (fun i ↦ z (k i)) ∉ s := fun hm ↦ hk ((hp _).mp hm); simp [hk, hnmem]

/-- When `2 ≤ Fintype.card ι` and `0 < sampleStdErr z`, at least one selection map `k : ι → κ`
produces a non-degenerate resample with `0 < sampleStdErr (fun i ↦ z (k i))`. -/
theorem sum_sampleStdErr_pos_pos (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {κ : Type*} [Fintype κ] {z : κ → ℝ} (hz : 0 < sampleStdErr z) :
    0 < ∑ k : ι → κ, if 0 < sampleStdErr (fun i ↦ z (k i)) then (1 : ℝ) else 0 := by
  have hκ : 2 ≤ Fintype.card κ := two_le_card_of_sampleStdErr_pos hz
  obtain ⟨k₀, k₁, hk_ne⟩ := (sampleStdErr_pos_iff hκ z).mp hz
  obtain ⟨i₀, i₁, hi_ne⟩ := Fintype.one_lt_card_iff.mp (lt_of_lt_of_le one_lt_two hι)
  let k_wit : ι → κ := fun i ↦ if i = i₀ then k₀ else k₁
  have hwit : 0 < sampleStdErr (fun i ↦ z (k_wit i)) := (sampleStdErr_pos_iff hι _).mpr
    ⟨i₀, i₁, by simp [k_wit, hi_ne.symm, hk_ne]⟩
  refine lt_of_lt_of_le zero_lt_one ?_
  have hle := Finset.single_le_sum (f := fun k : ι → κ ↦
      if 0 < sampleStdErr (fun i ↦ z (k i)) then (1 : ℝ) else 0)
    (fun k _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ k_wit)
  simpa [hwit] using hle

/-- Under `2 ≤ Fintype.card ι` and `0 < sampleStdErr z`, non-degenerate resamples have strictly
positive probability under `bootstrapSampleLaw ι z`. -/
theorem bootstrapSampleLaw_real_pos_sampleStdErr (ι : Type*) [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {κ : Type*} [Fintype κ] [Nonempty κ] {z : κ → ℝ} (hz : 0 < sampleStdErr z) :
    0 < (bootstrapSampleLaw ι z).real {z' : ι → ℝ | 0 < sampleStdErr z'} := by
  classical
  have hs : MeasurableSet {z' : ι → ℝ | 0 < sampleStdErr z'} :=
    measurableSet_Ioi.preimage measurable_sampleStdErr
  rw [bootstrapSampleLaw_real_eq_sum_div ι z hs (fun z' ↦ 0 < sampleStdErr z') (fun _ ↦ Iff.rfl)]
  exact div_pos (sum_sampleStdErr_pos_pos ι hι hz)
    (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) _)

/-- Under `2 ≤ Fintype.card ι` and `0 < sampleStdErr z`, `bootstrapSampleLaw ι z` conditioned on
`{z' | 0 < sampleStdErr z'}` is a probability measure. -/
theorem isProbabilityMeasure_cond_sampleStdErr_pos (ι : Type*) [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {κ : Type*} [Fintype κ] [Nonempty κ] {z : κ → ℝ}
    (hz : 0 < sampleStdErr z) :
    IsProbabilityMeasure ((bootstrapSampleLaw ι z)[|{z' : ι → ℝ | 0 < sampleStdErr z'}]) := by
  refine ProbabilityTheory.cond_isProbabilityMeasure fun h0 ↦ ?_
  have hpos := bootstrapSampleLaw_real_pos_sampleStdErr ι hι hz
  simp [measureReal_def, h0] at hpos

/-- Exact studentized achieved significance level under `ProbabilityTheory.bootstrapSampleLaw`
conditioned on non-degenerate resamples `{z' | 0 < sampleStdErr z'}` (`siuro_article.tex`
L1074–1080). -/
def exactBootstrapASL (ι : Type*) [Fintype ι] {κ : Type*} [Fintype κ] [Nonempty κ] (z : κ → ℝ)
    (τ : ℝ) : ℝ :=
  ((bootstrapSampleLaw ι z)[|{z' : ι → ℝ | 0 < sampleStdErr z'}]).real
    {z' | repairedBootstrapTStat z z' τ ≤ bootstrapTStat z τ}
/-- Unfolding formula for `exactBootstrapASL`. -/
theorem exactBootstrapASL_def (ι : Type*) [Fintype ι] {κ : Type*} [Fintype κ] [Nonempty κ]
    (z : κ → ℝ) (τ : ℝ) :
    exactBootstrapASL ι z τ =
      ((bootstrapSampleLaw ι z)[|{z' : ι → ℝ | 0 < sampleStdErr z'}]).real
        {z' | repairedBootstrapTStat z z' τ ≤ bootstrapTStat z τ} := by rfl

/-- Cumulative distribution form of `exactBootstrapASL` under the conditioned resample law. -/
theorem exactBootstrapASL_eq_cond_map (ι : Type*) [Fintype ι] {κ : Type*} [Fintype κ]
    [Nonempty κ] (z : κ → ℝ) (τ : ℝ) :
    exactBootstrapASL ι z τ =
      (((bootstrapSampleLaw ι z)[|{z' : ι → ℝ | 0 < sampleStdErr z'}]).map
        (fun z' ↦ repairedBootstrapTStat z z' τ)).real (Set.Iic (bootstrapTStat z τ)) := by
  rw [exactBootstrapASL_def, measureReal_def, measureReal_def,
    Measure.map_apply (measurable_repairedBootstrapTStat z τ) measurableSet_Iic]
  rfl

/-- Exact finite-ratio representation of `exactBootstrapASL` over non-degenerate selection maps
`k : ι → κ` (`0 < sampleStdErr (z ∘ k)`), avoiding any zero-denominator evaluation. -/
theorem exactBootstrapASL_eq_sum_div (ι : Type*) [Fintype ι] [DecidableEq ι]
    (hι : 2 ≤ Fintype.card ι) {κ : Type*} [Fintype κ] [Nonempty κ] {z : κ → ℝ}
    (hz : 0 < sampleStdErr z) (τ : ℝ) :
    exactBootstrapASL ι z τ =
      (∑ k : ι → κ,
        if 0 < sampleStdErr (fun i ↦ z (k i)) ∧
            repairedBootstrapTStat z (fun i ↦ z (k i)) τ ≤ bootstrapTStat z τ
          then (1 : ℝ) else 0) /
      (∑ k : ι → κ, if 0 < sampleStdErr (fun i ↦ z (k i)) then (1 : ℝ) else 0) := by
  let μ : Measure (ι → ℝ) := bootstrapSampleLaw ι z
  let A : Set (ι → ℝ) := {z' | 0 < sampleStdErr z'}
  let B : Set (ι → ℝ) := {z' | repairedBootstrapTStat z z' τ ≤ bootstrapTStat z τ}
  have hA : MeasurableSet A := measurableSet_Ioi.preimage measurable_sampleStdErr
  have hB : MeasurableSet B := measurableSet_Iic.preimage (measurable_repairedBootstrapTStat z τ)
  have hpow_ne : ((Fintype.card κ : ℝ) ^ Fintype.card ι) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hden_ne : (∑ k : ι → κ, if 0 < sampleStdErr (fun i ↦ z (k i)) then (1 : ℝ) else 0) ≠ 0 :=
    (sum_sampleStdErr_pos_pos ι hι hz).ne'
  rw [exactBootstrapASL_def, measureReal_def, ProbabilityTheory.cond_apply hA μ B,
    ENNReal.toReal_mul, ENNReal.toReal_inv, inv_mul_eq_div, ← measureReal_def, ← measureReal_def,
    bootstrapSampleLaw_real_eq_sum_div ι z (hA.inter hB)
      (fun z' ↦ 0 < sampleStdErr z' ∧ repairedBootstrapTStat z z' τ ≤ bootstrapTStat z τ)
      (fun _ ↦ Iff.rfl),
    bootstrapSampleLaw_real_eq_sum_div ι z hA (fun z' ↦ 0 < sampleStdErr z') (fun _ ↦ Iff.rfl)]
  field_simp

/-- Monte Carlo `J`-resample achieved significance level for the repaired bootstrap `t`-test. -/
def estimatedRepairedASL {κ ι γ : Type*} [Fintype κ] [Fintype ι] [Fintype γ] (z : κ → ℝ)
    (z' : γ → ι → ℝ) (τ : ℝ) : ℝ :=
  estimatedASL (fun j ↦ repairedBootstrapTStat z (z' j) τ) (bootstrapTStat z τ)
/-- Unfolding formula for `estimatedRepairedASL`. -/
theorem estimatedRepairedASL_def {κ ι γ : Type*} [Fintype κ] [Fintype ι] [Fintype γ] (z : κ → ℝ)
    (z' : γ → ι → ℝ) (τ : ℝ) :
    estimatedRepairedASL z z' τ =
      estimatedASL (fun j ↦ repairedBootstrapTStat z (z' j) τ) (bootstrapTStat z τ) := by rfl

/-- Under `2 ≤ Fintype.card ι` and `0 < sampleStdErr z`, `exactBootstrapASL` lies in `[0, 1]`. -/
theorem exactBootstrapASL_mem_Icc (ι : Type*) [Fintype ι] (hι : 2 ≤ Fintype.card ι) {κ : Type*}
    [Fintype κ] [Nonempty κ] {z : κ → ℝ} (hz : 0 < sampleStdErr z) (τ : ℝ) :
    exactBootstrapASL ι z τ ∈ Set.Icc 0 1 := by
  let _ := isProbabilityMeasure_cond_sampleStdErr_pos ι hι hz
  rw [exactBootstrapASL_def]
  exact ⟨measureReal_nonneg,
    (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ⟩

/-- `estimatedRepairedASL` always lies in `[0, 1]`. -/
theorem estimatedRepairedASL_mem_Icc {κ ι γ : Type*} [Fintype κ] [Fintype ι] [Fintype γ]
    (z : κ → ℝ) (z' : γ → ι → ℝ) (τ : ℝ) : estimatedRepairedASL z z' τ ∈ Set.Icc 0 1 :=
  estimatedASL_mem_Icc _ _

/-- **Antitonicity of `exactBootstrapASL` in `τ`** under `2 ≤ Fintype.card ι` and
`0 < sampleStdErr z` (matching Tables 4 and 7 of `siuro_article.tex`). -/
theorem antitone_exactBootstrapASL (ι : Type*) [Fintype ι] (hι : 2 ≤ Fintype.card ι) {κ : Type*}
    [Fintype κ] [Nonempty κ] {z : κ → ℝ} (hz : 0 < sampleStdErr z) :
    Antitone (exactBootstrapASL ι z) := by
  let _ : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_lt_of_le zero_lt_two hι)
  let _ := isProbabilityMeasure_cond_sampleStdErr_pos ι hι hz
  intro τ₁ τ₂ hτ
  refine measureReal_mono (fun z' hz' ↦ ?_) (measure_ne_top _ _)
  change repairedBootstrapTStat z z' τ₂ ≤ bootstrapTStat z τ₂ at hz'
  change repairedBootstrapTStat z z' τ₁ ≤ bootstrapTStat z τ₁
  rw [repairedBootstrapTStat_eq] at hz' ⊢
  exact hz'.trans (antitone_bootstrapTStat hz hτ)

/-- **Antitonicity of `estimatedRepairedASL` in `τ`** for non-degenerate first-stage sample `z`
(`0 < sampleStdErr z`) and non-degenerate Monte Carlo resamples `z' j`
(`∀ j, 0 < sampleStdErr (z' j)`). -/
theorem antitone_estimatedRepairedASL {κ ι γ : Type*} [Fintype κ] [Fintype ι] [Nonempty ι]
    [Fintype γ] {z : κ → ℝ} (hz : 0 < sampleStdErr z) {z' : γ → ι → ℝ}
    (hz' : ∀ j, 0 < sampleStdErr (z' j)) : Antitone (estimatedRepairedASL z z') := by
  intro τ₁ τ₂ hτ
  rw [estimatedRepairedASL_def, estimatedRepairedASL_def, estimatedASL_def, estimatedASL_def]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (Nat.cast_nonneg _)
  have hj₂ := repairedBootstrapTStat_le_bootstrapTStat_iff hz (hz' j) τ₂
  have hj₁ := repairedBootstrapTStat_le_bootstrapTStat_iff hz (hz' j) τ₁
  have hstep : (sampleMean z - τ₂) * sampleStdErr (z' j) ≤
      (sampleMean z - τ₁) * sampleStdErr (z' j) :=
    mul_le_mul_of_nonneg_right (sub_le_sub_left hτ _) (hz' j).le
  split_ifs with h2 h1
  · exact le_rfl
  · exact absurd (hj₁.mpr ((hj₂.mp h2).trans hstep)) h1
  · exact zero_le_one
  · exact le_rfl

private def finThreePiEquiv : (Fin 3 × Fin 3 × Fin 3) ≃ (Fin 3 → Fin 3) where
  toFun p := ![p.1, p.2.1, p.2.2]
  invFun k := (k 0, k 1, k 2)
  left_inv _ := rfl
  right_inv k := by ext i; fin_cases i <;> rfl

private lemma finThreePiEquiv_mk (a b c : Fin 3) :
    finThreePiEquiv (a, (b, c)) = ![a, b, c] := rfl

/-- Concrete `Fin 3` witness: on `z = ![0, 3/10, 3/10]` at `τ = 1/4`, `exactBootstrapASL`
conditioned on non-degenerate resamples equals `6 / 18 = 1 / 3 ∈ (0, 1)`, contrasting with the
`{0, 1}` collapse of `literalBootstrapTStat`. -/
theorem exactBootstrapASL_fin_three_witness :
    exactBootstrapASL (Fin 3) (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) (1 / 4) = 1 / 3 := by
  set z : Fin 3 → ℝ := ![0, 3 / 10, 3 / 10]
  have hι : 2 ≤ Fintype.card (Fin 3) := by decide
  have hsqrt100 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hz_mean : sampleMean z = 1 / 5 := by
    simp only [z, sampleMean_apply, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have hz_se : sampleStdErr z = 1 / 10 := by
    simp only [sampleStdErr_def, sampleSumSqDev_apply, hz_mean, z, Fintype.card_fin,
      Nat.cast_ofNat, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]; norm_num [hsqrt100]
  have hz_pos : 0 < sampleStdErr z := by rw [hz_se]; norm_num
  have hz_t : bootstrapTStat z (1 / 4) = -1 / 2 := by
    rw [bootstrapTStat_def, hz_mean, hz_se]; norm_num
  have hvec : ∀ a b c : Fin 3, (fun i : Fin 3 ↦ z (![a, b, c] i)) = ![z a, z b, z c] := by
    intro a b c; ext i; fin_cases i <;> rfl
  rw [exactBootstrapASL_eq_sum_div (Fin 3) hι hz_pos (1 / 4), hz_t, ← finThreePiEquiv.sum_comp,
    ← finThreePiEquiv.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, finThreePiEquiv_mk, hvec, repairedBootstrapTStat_eq, hz_mean,
    Fin.sum_univ_three]
  simp only [z, sampleMean_apply, sampleStdErr_def, sampleSumSqDev_apply, Fintype.card_fin,
    Nat.cast_ofNat, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  norm_num [hsqrt100]

/-- `exactBootstrapASL` attains a strictly interior value in `(0, 1)` on `Fin 3`. -/
theorem exactBootstrapASL_fin_three_mem_Ioo :
    exactBootstrapASL (Fin 3) (![0, 3 / 10, 3 / 10] : Fin 3 → ℝ) (1 / 4) ∈ Set.Ioo 0 1 := by
  rw [exactBootstrapASL_fin_three_witness]; constructor <;> norm_num

end SecondStageBootstrap

/-! ### 4. Empirical Coverage and `δ`-Admissible Minimum-Variance Model-List Selection -/

section EmpiricalCoverageAndSelection

/-- Empirical coverage proportion `g⁻¹ ∑_{i=1}^g I(yNew_i ∈ PI_i)` (`siuro_article.tex` L442,
L1649). -/
def empiricalCoverage {ι : Type*} [Fintype ι] (yNew : ι → ℝ) (PI : ι → Set ℝ) : ℝ :=
  (∑ i : ι, @ite ℝ (yNew i ∈ PI i) (Classical.propDecidable _) 1 0) / (Fintype.card ι : ℝ)
/-- Unfolding formula for `empiricalCoverage`. -/
theorem empiricalCoverage_def {ι : Type*} [Fintype ι] (yNew : ι → ℝ) (PI : ι → Set ℝ) :
    empiricalCoverage yNew PI =
      (∑ i : ι, @ite ℝ (yNew i ∈ PI i) (Classical.propDecidable _) 1 0) /
        (Fintype.card ι : ℝ) := by rfl

/-- `empiricalCoverage` always lies in `[0, 1]`. -/
theorem empiricalCoverage_mem_Icc {ι : Type*} [Fintype ι] (yNew : ι → ℝ) (PI : ι → Set ℝ) :
    empiricalCoverage yNew PI ∈ Set.Icc 0 1 := by
  classical exact indicator_avg_mem_Icc _

/-- On nonempty `ι`, `empiricalCoverage yNew PI = 1` iff `yNew i ∈ PI i` for all `i`. -/
theorem empiricalCoverage_eq_one_iff {ι : Type*} [Fintype ι] [Nonempty ι] (yNew : ι → ℝ)
    (PI : ι → Set ℝ) : empiricalCoverage yNew PI = 1 ↔ ∀ i, yNew i ∈ PI i := by
  classical
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [empiricalCoverage_def, div_eq_iff hpos.ne', one_mul]
  refine ⟨fun hsum i ↦ ?_, fun hall ↦ by simp [hall]⟩
  by_contra hmem
  have hlt : (∑ j : ι, if yNew j ∈ PI j then (1 : ℝ) else 0) < ∑ _ : ι, (1 : ℝ) :=
    Finset.sum_lt_sum (fun j _ ↦ by split_ifs <;> norm_num)
      ⟨i, Finset.mem_univ i, by simp [hmem]⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt; linarith

/-- `empiricalCoverage yNew PI = 0` iff no outcome belongs to its prediction interval. -/
theorem empiricalCoverage_eq_zero_iff {ι : Type*} [Fintype ι] (yNew : ι → ℝ) (PI : ι → Set ℝ) :
    empiricalCoverage yNew PI = 0 ↔ ∀ i, yNew i ∉ PI i := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [empiricalCoverage_def]
  · have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [empiricalCoverage_def, div_eq_zero_iff, or_iff_left hne,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by split_ifs <;> norm_num)]
    simp

/-- Pointwise interval inclusion `PI₁ i ⊆ PI₂ i` monotonically increases `empiricalCoverage`. -/
theorem empiricalCoverage_mono {ι : Type*} [Fintype ι] (yNew : ι → ℝ) {PI₁ PI₂ : ι → Set ℝ}
    (hsub : ∀ i, PI₁ i ⊆ PI₂ i) : empiricalCoverage yNew PI₁ ≤ empiricalCoverage yNew PI₂ := by
  classical
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ ?_) (Nat.cast_nonneg _)
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (hsub i h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- Increasing half-widths `width₁ i ≤ width₂ i` of `predictiveInterval`s monotonically increases
`empiricalCoverage`. -/
theorem empiricalCoverage_predictiveInterval_mono {ι : Type*} [Fintype ι] (yNew loc : ι → ℝ)
    {width₁ width₂ : ι → ℝ} (hw : ∀ i, width₁ i ≤ width₂ i) :
    empiricalCoverage yNew (fun i ↦ predictiveInterval (loc i) (width₁ i)) ≤
      empiricalCoverage yNew (fun i ↦ predictiveInterval (loc i) (width₂ i)) := by
  refine empiricalCoverage_mono yNew fun i y hy ↦ ?_
  rw [mem_predictiveInterval_iff_abs_sub_le] at hy ⊢; exact hy.trans (hw i)

/-- Enlarging predictive variances `v₁ i ≤ v₂ i` at multiplier `0 ≤ c` (`\eqref{PIalpha}`)
monotonically increases `empiricalCoverage`. -/
theorem empiricalCoverage_predictiveInterval_sqrt_mono {ι : Type*} [Fintype ι] (yNew loc : ι → ℝ)
    {c : ℝ} (hc : 0 ≤ c) {v₁ v₂ : ι → ℝ} (hv : ∀ i, v₁ i ≤ v₂ i) :
    empiricalCoverage yNew (fun i ↦ predictiveInterval (loc i) (c * √(v₁ i))) ≤
      empiricalCoverage yNew (fun i ↦ predictiveInterval (loc i) (c * √(v₂ i))) :=
  empiricalCoverage_predictiveInterval_mono yNew loc fun i ↦
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hv i)) hc

/-- Coverage admissibility `cov ∈ (1 - α - δ, 1 - α + δ)` (`siuro_article.tex` L1654). -/
def isDeltaAdmissibleCoverage (cov α δ : ℝ) : Prop := cov ∈ Set.Ioo (1 - α - δ) (1 - α + δ)
/-- Unfolding formula for `isDeltaAdmissibleCoverage`. -/
theorem isDeltaAdmissibleCoverage_def (cov α δ : ℝ) :
    isDeltaAdmissibleCoverage cov α δ = (cov ∈ Set.Ioo (1 - α - δ) (1 - α + δ)) := by rfl
/-- Interval-inequality characterization of `isDeltaAdmissibleCoverage`. -/
@[simp, grind =]
theorem isDeltaAdmissibleCoverage_iff (cov α δ : ℝ) :
    isDeltaAdmissibleCoverage cov α δ ↔ 1 - α - δ < cov ∧ cov < 1 - α + δ := Iff.rfl

/-- Absolute-deviation characterization `|cov - (1 - α)| < δ` of `isDeltaAdmissibleCoverage`. -/
theorem isDeltaAdmissibleCoverage_iff_abs_sub_lt (cov α δ : ℝ) :
    isDeltaAdmissibleCoverage cov α δ ↔ |cov - (1 - α)| < δ := by
  rw [isDeltaAdmissibleCoverage_iff, abs_sub_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Existence of a minimum-variance `δ`-admissible model list** (`siuro_article.tex` L1654):
among any finite candidate collection `M` containing at least one `δ`-admissible coverage
candidate, there exists `mHat : M` minimizing `predVar` over all `δ`-admissible candidates. -/
theorem exists_minVarianceAdmissibleModelList {M : Type*} [Finite M] (cov predVar : M → ℝ)
    (α δ : ℝ) (hadm : ∃ m : M, isDeltaAdmissibleCoverage (cov m) α δ) :
    ∃ mHat : M, isDeltaAdmissibleCoverage (cov mHat) α δ ∧
      ∀ m : M, isDeltaAdmissibleCoverage (cov m) α δ → predVar mHat ≤ predVar m := by
  classical
  cases nonempty_fintype M
  let S : Finset M := Finset.univ.filter fun m ↦ isDeltaAdmissibleCoverage (cov m) α δ
  rcases hadm with ⟨m₀, hm₀⟩
  obtain ⟨mHat, hmHat, hmin⟩ :=
    Finset.exists_min_image S predVar ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, hm₀⟩⟩
  exact ⟨mHat, (Finset.mem_filter.mp hmHat).2,
    fun m hm ↦ hmin m (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm⟩)⟩

/-- Concrete `Fin 3` witness modeled on Table 1 (`\label{simexample}`, L459–508): candidate `0`
(ALASSO: `cov = 0.12`, `predVar = 0.99`) has strictly smallest variance but fails `(α = 0.05,
δ = 0.04)` coverage admissibility, while candidate `1` (LASSO: `cov = 0.98`, `predVar = 1.02`) is
the `δ`-admissible variance minimizer over candidate `2` (EN: `cov = 0.94`, `predVar = 6.73`). -/
theorem exists_strict_minVarianceAdmissible_witness :
    let cov : Fin 3 → ℝ := ![12 / 100, 98 / 100, 94 / 100]
    let predVar : Fin 3 → ℝ := ![99 / 100, 102 / 100, 673 / 100]
    predVar 0 < predVar 1 ∧
      ¬ isDeltaAdmissibleCoverage (cov 0) (5 / 100) (4 / 100) ∧
      isDeltaAdmissibleCoverage (cov 1) (5 / 100) (4 / 100) ∧
      ∀ m : Fin 3, isDeltaAdmissibleCoverage (cov m) (5 / 100) (4 / 100) →
        predVar 1 ≤ predVar m := by
  dsimp only
  refine ⟨by norm_num, by simp; norm_num, by simp; norm_num, fun m hm ↦ ?_⟩
  fin_cases m
  · rw [isDeltaAdmissibleCoverage_iff] at hm; norm_num at hm
  · exact le_rfl
  · norm_num

end EmpiricalCoverageAndSelection

end

end Papers.arxiv_2209_00636
