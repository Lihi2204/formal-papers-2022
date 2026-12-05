module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard C. Bradley, "On some possible
   combinations of mixing rates for strictly stationary, reversible Markov chains",
   arXiv:2210.00355, https://arxiv.org/abs/2210.00355. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00355.Dependence.Foundations
public import PaperLib.Statistics.TimeSeries.MixingCovariance
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Real

/-!
# Maximal Correlation ($\rho$-Dependence) and Process Mixing Coefficients

This module develops the full API for the maximal correlation coefficient `rhoDep` (including
centered-$L^2$ and conditional-expectation characterizations, `4 * alphaDep ≤ rhoDep ≤ 1`,
independence characterization, and pushforward invariance) and defines the lag-$n$ process mixing
coefficients `alphaMixingCoeff`, `betaMixingCoeff`, `rhoMixingCoeff` and mixing conditions
`IsStrongMixing`, `IsAbsolutelyRegular`, `IsRhoMixing` for strictly stationary sequences,
proved under standard Lean axioms.

## Main declarations

- `rhoDep_nonneg`, `rhoDep_comm`, `rhoDep_mono`, `rhoDep_le_one`, `rhoDep_comap`: basic
  properties and pushforward invariance of `rhoDep`.
- `rhoDep_eq_sSup_bilinear`, `rhoDep_eq_sSup_centered`, `rhoDep_eq_sSup_condExp`,
  `abs_cov_le_rhoDep_mul_sqrt_var`, `eLpNorm_condExp_le_rhoDep_mul`: centered-$L^2$ and
  conditional-expectation formulations of maximal correlation.
- `four_mul_alphaDep_le_rhoDep`, `indep_iff_rhoDep_eq_zero`: universal comparison with `alphaDep`
  and independence characterization.
- `alphaMixingCoeff`, `betaMixingCoeff`, `rhoMixingCoeff`: lag-$n$ mixing coefficients.
- `IsStrictlyStationary.alphaMixingCoeff_eq`, `IsStrictlyStationary.betaMixingCoeff_eq`,
  `IsStrictlyStationary.rhoMixingCoeff_eq`: shift invariance under strict stationarity.
- `IsStrongMixing`, `IsAbsolutelyRegular`, `IsRhoMixing`, `IsAbsolutelyRegular.isStrongMixing`,
  `IsRhoMixing.isStrongMixing`: mixing conditions and implications.

## Source correspondence

Corresponds to `main.tex`:

- Setting 1.1 Part 2: `rhoDep` API,
  `four_mul_alphaDep_le_rhoDep`, `rhoDep_le_one`, `indep_iff_rhoDep_eq_zero`.
- Setting 1.1 Part 3 (, –):
  `alphaMixingCoeff`, `betaMixingCoeff`, `rhoMixingCoeff`, `IsStrongMixing`,
  `IsAbsolutelyRegular`, `IsRhoMixing`.
- Setting 1.1 Part 4: `rhoDep_eq_sSup_condExp`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace Papers.arxiv_2210_00355

/-! ### 1. Maximal Correlation (`rhoDep`) API -/

section RhoDepAPI

/-- The defining set of `rhoDep` is nonempty (witnessed by `Y = 0, Z = 0`). -/
lemma nonempty_rhoDep_set {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
      MemLp Y 2 P ∧ MemLp Z 2 P ∧ r = |ProbabilityTheory.pearsonCorr Y Z P|}.Nonempty :=
  ⟨0, 0, 0, measurable_const, measurable_const, MemLp.zero, MemLp.zero, by simp⟩

/-- Under a finite measure `P`, the defining set of `rhoDep` is bounded above by `1`. -/
lemma bddAbove_rhoDep_set {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] :
    BddAbove {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
      MemLp Y 2 P ∧ MemLp Z 2 P ∧ r = |ProbabilityTheory.pearsonCorr Y Z P|} :=
  ⟨1, fun _ ⟨_, _, _, _, hY, hZ, hr⟩ ↦
    hr ▸ ProbabilityTheory.abs_pearsonCorr_le_one hY hZ⟩

/-- Pointwise upper bound on `|pearsonCorr Y Z P|` by `rhoDep mA mB P`. -/
lemma le_rhoDep {Ω : Type*} {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {Y Z : Ω → ℝ}
    (hYm : Measurable[mA] Y) (hZm : Measurable[mB] Z)
    (hYL2 : MemLp Y 2 P) (hZL2 : MemLp Z 2 P) :
    |ProbabilityTheory.pearsonCorr Y Z P| ≤ rhoDep mA mB P :=
  le_csSup (bddAbove_rhoDep_set mA mB P) ⟨Y, Z, hYm, hZm, hYL2, hZL2, rfl⟩

/-- Least-upper-bound characterization of `rhoDep mA mB P ≤ c`. -/
lemma rhoDep_le_iff {Ω : Type*} {mA mB : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {c : ℝ} :
    rhoDep mA mB P ≤ c ↔
      ∀ Y Z : Ω → ℝ, Measurable[mA] Y → Measurable[mB] Z →
        MemLp Y 2 P → MemLp Z 2 P → |ProbabilityTheory.pearsonCorr Y Z P| ≤ c := by
  rw [rhoDep_def, csSup_le_iff (bddAbove_rhoDep_set mA mB P) (nonempty_rhoDep_set mA mB P)]
  exact ⟨fun h Y Z hYm hZm hYL2 hZL2 ↦ h _ ⟨Y, Z, hYm, hZm, hYL2, hZL2, rfl⟩,
    fun h _ ⟨Y, Z, hYm, hZm, hYL2, hZL2, hr⟩ ↦ hr ▸ h Y Z hYm hZm hYL2 hZL2⟩

/-- Nonnegativity of `rhoDep`. -/
theorem rhoDep_nonneg {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    0 ≤ rhoDep mA mB P :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Symmetry of `rhoDep`. -/
theorem rhoDep_comm {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    rhoDep mA mB P = rhoDep mB mA P := by
  rw [rhoDep_def, rhoDep_def]
  congr 1; ext r
  constructor <;> rintro ⟨Y, Z, hYm, hZm, hYL2, hZL2, rfl⟩ <;>
    exact ⟨Z, Y, hZm, hYm, hZL2, hYL2, by rw [ProbabilityTheory.pearsonCorr_comm]⟩

/-- Monotonicity of `rhoDep` under refining $\sigma$-algebras. -/
theorem rhoDep_mono {Ω : Type*} {mA₁ mA₂ mB₁ mB₂ : MeasurableSpace Ω} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hA : mA₁ ≤ mA₂) (hB : mB₁ ≤ mB₂) :
    rhoDep mA₁ mB₁ P ≤ rhoDep mA₂ mB₂ P := by
  rw [rhoDep_le_iff]
  intro Y Z hYm hZm hYL2 hZL2
  exact le_rhoDep (hYm.mono hA le_rfl) (hZm.mono hB le_rfl) hYL2 hZL2

/-- Universal upper bound `rhoDep mA mB P ≤ 1` under any finite measure. -/
theorem rhoDep_le_one {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] :
    rhoDep mA mB P ≤ 1 :=
  rhoDep_le_iff.mpr fun _ _ _ _ hYL2 hZL2 ↦ ProbabilityTheory.abs_pearsonCorr_le_one hYL2 hZL2

/-- Vanishing of `rhoDep` under the zero measure. -/
@[simp, grind =]
lemma rhoDep_zero_measure {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω] :
    rhoDep mA mB (0 : Measure Ω) = 0 := by
  have hS :
      {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
        MemLp Y 2 (0 : Measure Ω) ∧ MemLp Z 2 (0 : Measure Ω) ∧
        r = |ProbabilityTheory.pearsonCorr Y Z (0 : Measure Ω)|} = {0} := by
    ext r
    simp only [ProbabilityTheory.pearsonCorr_zero_measure, abs_zero, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, _, _, _, _, hr⟩ ↦ hr,
      fun hr ↦ ⟨0, 0, measurable_const, measurable_const, MemLp.zero, MemLp.zero, hr⟩⟩
  rw [rhoDep_def, hS, csSup_singleton]

private lemma eq_const_of_measurable_bot {Ω E : Type*} [Nonempty Ω] [MeasurableSpace E]
    [MeasurableSingletonClass E] {f : Ω → E} (hf : Measurable[⊥] f) :
    ∃ c : E, f = fun _ ↦ c := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  refine ⟨f ω₀, funext fun ω ↦ ?_⟩
  have hmeas : MeasurableSet[⊥] (f ⁻¹' {f ω₀}) := hf (measurableSet_singleton (f ω₀))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hmeas with h0 | huniv
  · exact False.elim (by
      have : ω₀ ∈ f ⁻¹' {f ω₀} := Set.mem_singleton (f ω₀)
      rw [h0] at this
      exact this)
  · have : ω ∈ f ⁻¹' {f ω₀} := by rw [huniv]; exact Set.mem_univ ω
    exact Set.mem_singleton_iff.mp this

/-- Vanishing of `rhoDep ⊥ mB P` on a probability space. -/
@[simp, grind =]
lemma rhoDep_bot_left {Ω : Type*} (mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    rhoDep ⊥ mB P = 0 := by
  refine le_antisymm ?_ (rhoDep_nonneg ⊥ mB P)
  rw [rhoDep_le_iff]
  intro Y Z hYm _ _ _
  by_cases hne : Nonempty Ω
  · obtain ⟨c, rfl⟩ := eq_const_of_measurable_bot hYm
    simp
  · have hY0 : Y = 0 := funext fun ω ↦ False.elim (hne ⟨ω⟩)
    simp [hY0]

/-- Vanishing of `rhoDep mA ⊥ P` on a probability space. -/
@[simp, grind =]
lemma rhoDep_bot_right {Ω : Type*} (mA : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    rhoDep mA ⊥ P = 0 := by
  rw [rhoDep_comm]
  exact rhoDep_bot_left mA P

/-- Covariance Cauchy–Schwarz bound with `rhoDep` factor:
`|cov[Y, Z; P]| ≤ rhoDep mA mB P * √Var[Y; P] * √Var[Z; P]`. -/
theorem abs_cov_le_rhoDep_mul_sqrt_var {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {Y Z : Ω → ℝ}
    (hYm : Measurable[mA] Y) (hZm : Measurable[mB] Z)
    (hYL2 : MemLp Y 2 P) (hZL2 : MemLp Z 2 P) :
    |cov[Y, Z; P]| ≤ rhoDep mA mB P * √Var[Y; P] * √Var[Z; P] := by
  set d := √Var[Y; P] * √Var[Z; P]
  have hd_nonneg : 0 ≤ d := by positivity
  by_cases hd : d = 0
  · have hcs := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hYL2 hZL2
    change |cov[Y, Z; P]| ≤ d at hcs
    rw [hd, abs_nonpos_iff] at hcs
    rw [hcs, abs_zero, mul_assoc]
    exact mul_nonneg (rhoDep_nonneg mA mB P) hd_nonneg
  · have hd_pos : 0 < d := hd_nonneg.lt_of_ne' hd
    have hcorr : |ProbabilityTheory.pearsonCorr Y Z P| ≤ rhoDep mA mB P :=
      le_rhoDep hYm hZm hYL2 hZL2
    rw [ProbabilityTheory.pearsonCorr_def, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos] at hcorr
    simpa [d, mul_assoc] using hcorr

/-- Bilinear covariance-ratio characterization of `rhoDep`. -/
theorem rhoDep_eq_sSup_bilinear {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) :
    rhoDep mA mB P =
      sSup {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
        MemLp Y 2 P ∧ MemLp Z 2 P ∧
        r = |cov[Y, Z; P]| / (√Var[Y; P] * √Var[Z; P])} := by
  rw [rhoDep_def]
  congr 1; ext r
  refine exists_congr fun Y ↦ exists_congr fun Z ↦ ?_
  have hden : 0 ≤ √Var[Y; P] * √Var[Z; P] := by positivity
  simp only [ProbabilityTheory.pearsonCorr_def, abs_div, abs_of_nonneg hden]

private lemma eLpNorm_two_toReal_eq_sqrt_integral_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hYL2 : MemLp Y 2 P) :
    (eLpNorm Y 2 P).toReal = √(∫ ω, Y ω ^ 2 ∂P) := by
  have h1 : (eLpNorm Y 2 P).toReal = lpNorm Y 2 P := toReal_eLpNorm
  have h2 := lpNorm_eq_integral_norm_rpow_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hYL2.aestronglyMeasurable
  have hnorm : (fun ω ↦ ‖Y ω‖ ^ (2 : ℝ≥0∞).toReal) = fun ω ↦ Y ω ^ 2 := by
    ext ω
    simp [Real.norm_eq_abs, sq_abs]
  rw [h1, h2, hnorm, ENNReal.toReal_ofNat, Real.sqrt_eq_rpow]
  norm_num

private lemma eLpNorm_two_toReal_eq_sqrt_var {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : Ω → ℝ} (hYL2 : MemLp Y 2 P) (hY0 : ∫ ω, Y ω ∂P = 0) :
    (eLpNorm Y 2 P).toReal = √Var[Y; P] := by
  rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hYL2,
    ProbabilityTheory.variance_of_integral_eq_zero hYL2.aemeasurable hY0]

/-- Centered-$L^2$ characterization of `rhoDep` on a probability space: restricting to mean-zero
square-integrable random variables gives the exact supremum `|∫ Y * Z| / (‖Y‖₂ * ‖Z‖₂)`. -/
theorem rhoDep_eq_sSup_centered {Ω : Type*} (mA mB : MeasurableSpace Ω) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] :
    rhoDep mA mB P =
      sSup {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
        MemLp Y 2 P ∧ MemLp Z 2 P ∧ ∫ ω, Y ω ∂P = 0 ∧ ∫ ω, Z ω ∂P = 0 ∧
        r = |∫ ω, Y ω * Z ω ∂P| / ((eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal)} := by
  let S := {r : ℝ | ∃ Y Z : Ω → ℝ, Measurable[mA] Y ∧ Measurable[mB] Z ∧
    MemLp Y 2 P ∧ MemLp Z 2 P ∧ ∫ ω, Y ω ∂P = 0 ∧ ∫ ω, Z ω ∂P = 0 ∧
    r = |∫ ω, Y ω * Z ω ∂P| / ((eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal)}
  have hS_ne : S.Nonempty :=
    ⟨0, 0, 0, measurable_const, measurable_const, MemLp.zero, MemLp.zero, by simp, by simp,
      by simp⟩
  have hle_rho : ∀ r ∈ S, r ≤ rhoDep mA mB P := by
    rintro _ ⟨Y, Z, hYm, hZm, hYL2, hZL2, hY0, hZ0, rfl⟩
    have hcov : cov[Y, Z; P] = ∫ ω, Y ω * Z ω ∂P := by
      rw [ProbabilityTheory.covariance_eq_sub hYL2 hZL2, hY0, hZ0]; simp
    have hnormY := eLpNorm_two_toReal_eq_sqrt_var hYL2 hY0
    have hnormZ := eLpNorm_two_toReal_eq_sqrt_var hZL2 hZ0
    rw [hnormY, hnormZ, ← hcov]
    have hcorr := le_rhoDep hYm hZm hYL2 hZL2
    have hden : 0 ≤ √Var[Y; P] * √Var[Z; P] := by positivity
    rwa [ProbabilityTheory.pearsonCorr_def, abs_div, abs_of_nonneg hden] at hcorr
  have hS_bdd : BddAbove S := ⟨rhoDep mA mB P, hle_rho⟩
  refine le_antisymm ?_ (csSup_le hS_ne hle_rho)
  rw [rhoDep_le_iff]
  intro Y Z hYm hZm hYL2 hZL2
  let Y₀ : Ω → ℝ := fun ω ↦ Y ω - ∫ ω', Y ω' ∂P
  let Z₀ : Ω → ℝ := fun ω ↦ Z ω - ∫ ω', Z ω' ∂P
  have hY₀m : Measurable[mA] Y₀ := hYm.sub measurable_const
  have hZ₀m : Measurable[mB] Z₀ := hZm.sub measurable_const
  have hY₀L2 : MemLp Y₀ 2 P := hYL2.sub (memLp_const _)
  have hZ₀L2 : MemLp Z₀ 2 P := hZL2.sub (memLp_const _)
  have hY₀_int : ∫ ω, Y₀ ω ∂P = 0 := by
    rw [integral_sub (hYL2.integrable one_le_two) (integrable_const _)]
    simp [integral_const, probReal_univ]
  have hZ₀_int : ∫ ω, Z₀ ω ∂P = 0 := by
    rw [integral_sub (hZL2.integrable one_le_two) (integrable_const _)]
    simp [integral_const, probReal_univ]
  have hcorr_eq : ProbabilityTheory.pearsonCorr Y Z P = ProbabilityTheory.pearsonCorr Y₀ Z₀ P := by
    rw [ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def,
      ProbabilityTheory.covariance_sub_const_left (hYL2.integrable one_le_two),
      ProbabilityTheory.covariance_sub_const_right (hZL2.integrable one_le_two),
      ProbabilityTheory.variance_sub_const hYL2.aestronglyMeasurable,
      ProbabilityTheory.variance_sub_const hZL2.aestronglyMeasurable]
  have hcov : cov[Y₀, Z₀; P] = ∫ ω, Y₀ ω * Z₀ ω ∂P := by
    rw [ProbabilityTheory.covariance_eq_sub hY₀L2 hZ₀L2, hY₀_int, hZ₀_int]; simp
  have hden : 0 ≤ (eLpNorm Y₀ 2 P).toReal * (eLpNorm Z₀ 2 P).toReal := by positivity
  rw [hcorr_eq, ProbabilityTheory.pearsonCorr_def, hcov,
    ← eLpNorm_two_toReal_eq_sqrt_var hY₀L2 hY₀_int,
    ← eLpNorm_two_toReal_eq_sqrt_var hZ₀L2 hZ₀_int, abs_div, abs_of_nonneg hden]
  exact le_csSup hS_bdd ⟨Y₀, Z₀, hY₀m, hZ₀m, hY₀L2, hZ₀L2, hY₀_int, hZ₀_int, rfl⟩

/-- Centered-$L^2$ inner-product bound by `rhoDep`: when `∫ Y = 0` and `∫ Z = 0`,
`|∫ ω, Y ω * Z ω ∂P| ≤ rhoDep mA mB P * (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal`. -/
theorem abs_integral_mul_le_rhoDep_mul_eLpNorm {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y Z : Ω → ℝ}
    (hYm : Measurable[mA] Y) (hZm : Measurable[mB] Z)
    (hYL2 : MemLp Y 2 P) (hZL2 : MemLp Z 2 P)
    (hY0 : ∫ ω, Y ω ∂P = 0) (hZ0 : ∫ ω, Z ω ∂P = 0) :
    |∫ ω, Y ω * Z ω ∂P| ≤ rhoDep mA mB P * (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal := by
  have hcov : cov[Y, Z; P] = ∫ ω, Y ω * Z ω ∂P := by
    rw [ProbabilityTheory.covariance_eq_sub hYL2 hZL2, hY0, hZ0]; simp
  rw [← hcov, eLpNorm_two_toReal_eq_sqrt_var hYL2 hY0,
    eLpNorm_two_toReal_eq_sqrt_var hZL2 hZ0]
  exact abs_cov_le_rhoDep_mul_sqrt_var hYm hZm hYL2 hZL2

/-- Conditional-expectation characterization of `rhoDep` (Setting 1.1 Part 4): for `mB ≤ mΩ`
on a probability space,
`rhoDep mA mB P = sSup {‖P[Y | mB]‖₂ / ‖Y‖₂ : Y ∈ L²(mA), E[Y] = 0}`. -/
theorem rhoDep_eq_sSup_condExp {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hmB : mB ≤ mΩ) :
    rhoDep mA mB P =
      sSup {r : ℝ | ∃ Y : Ω → ℝ, Measurable[mA] Y ∧ MemLp Y 2 P ∧
        ∫ ω, Y ω ∂P = 0 ∧
        r = (eLpNorm (P[Y | mB]) 2 P).toReal / (eLpNorm Y 2 P).toReal} := by
  let S := {r : ℝ | ∃ Y : Ω → ℝ, Measurable[mA] Y ∧ MemLp Y 2 P ∧
    ∫ ω, Y ω ∂P = 0 ∧
    r = (eLpNorm (P[Y | mB]) 2 P).toReal / (eLpNorm Y 2 P).toReal}
  have hS_ne : S.Nonempty := ⟨0, 0, measurable_const, MemLp.zero, by simp, by simp⟩
  have hle_rho : ∀ r ∈ S, r ≤ rhoDep mA mB P := by
    rintro _ ⟨Y, hYm, hYL2, hY0, rfl⟩
    let Z : Ω → ℝ := P[Y | mB]
    have hZ_sm : StronglyMeasurable[mB] Z := stronglyMeasurable_condExp
    have hZm : Measurable[mB] Z := hZ_sm.measurable
    have hZL2 : MemLp Z 2 P := hYL2.condExp one_le_two
    have hZ0 : ∫ ω, Z ω ∂P = 0 := (integral_condExp hmB).trans hY0
    have hpull : P[Y * Z | mB] =ᵐ[P] Z * Z :=
      condExp_mul_of_stronglyMeasurable_right hZ_sm (hYL2.integrable_mul hZL2)
        (hYL2.integrable one_le_two)
    have hint_mul : ∫ ω, Y ω * Z ω ∂P = (eLpNorm Z 2 P).toReal ^ 2 := by
      calc
        ∫ ω, Y ω * Z ω ∂P = ∫ ω, P[Y * Z | mB] ω ∂P := (integral_condExp hmB).symm
        _ = ∫ ω, Z ω ^ 2 ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [hpull] with ω hω
          simpa [Pi.mul_apply, sq] using hω
        _ = (eLpNorm Z 2 P).toReal ^ 2 := by
          rw [eLpNorm_two_toReal_eq_sqrt_integral_sq hZL2,
            Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]
    have hbound := abs_integral_mul_le_rhoDep_mul_eLpNorm hYm hZm hYL2 hZL2 hY0 hZ0
    rw [hint_mul, abs_of_nonneg (sq_nonneg _)] at hbound
    by_cases hZnorm : (eLpNorm Z 2 P).toReal = 0
    · simp only [Z] at hZnorm
      rw [hZnorm, zero_div]
      exact rhoDep_nonneg mA mB P
    · have hZpos : 0 < (eLpNorm Z 2 P).toReal :=
        ENNReal.toReal_nonneg.lt_of_ne' hZnorm
      by_cases hYnorm : (eLpNorm Y 2 P).toReal = 0
      · have hnorm_le := ENNReal.toReal_mono (hYL2.eLpNorm_ne_top)
          (eLpNorm_condExp_le_eLpNorm (m := mB) Y (p := 2) one_le_two)
        have : (eLpNorm Z 2 P).toReal ≤ 0 := hnorm_le.trans hYnorm.le
        exact False.elim (not_le_of_gt hZpos this)
      · have hYpos : 0 < (eLpNorm Y 2 P).toReal :=
          ENNReal.toReal_nonneg.lt_of_ne' hYnorm
        rw [div_le_iff₀ hYpos]
        have hsq : (eLpNorm Z 2 P).toReal * (eLpNorm Z 2 P).toReal ≤
            (rhoDep mA mB P * (eLpNorm Y 2 P).toReal) * (eLpNorm Z 2 P).toReal := by
          linarith [sq ((eLpNorm Z 2 P).toReal)]
        exact le_of_mul_le_mul_right hsq hZpos
  have hS_bdd : BddAbove S := ⟨rhoDep mA mB P, hle_rho⟩
  refine le_antisymm ?_ (csSup_le hS_ne hle_rho)
  rw [rhoDep_eq_sSup_centered]
  refine csSup_le ⟨0, 0, 0, measurable_const, measurable_const, MemLp.zero, MemLp.zero,
    by simp, by simp, by simp⟩ ?_
  rintro _ ⟨Y, Z, hYm, hZm, hYL2, hZL2, hY0, hZ0, rfl⟩
  let W : Ω → ℝ := P[Y | mB]
  have hZ_sm : StronglyMeasurable[mB] Z := hZm.stronglyMeasurable
  have hWL2 : MemLp W 2 P := hYL2.condExp one_le_two
  have hW0 : ∫ ω, W ω ∂P = 0 := (integral_condExp hmB).trans hY0
  have hpull : P[Y * Z | mB] =ᵐ[P] W * Z :=
    condExp_mul_of_stronglyMeasurable_right hZ_sm (hYL2.integrable_mul hZL2)
      (hYL2.integrable one_le_two)
  have hint_eq : ∫ ω, Y ω * Z ω ∂P = cov[W, Z; P] := by
    calc
      ∫ ω, Y ω * Z ω ∂P = ∫ ω, P[Y * Z | mB] ω ∂P := (integral_condExp hmB).symm
      _ = ∫ ω, W ω * Z ω ∂P := integral_congr_ae hpull
      _ = cov[W, Z; P] := by
        rw [ProbabilityTheory.covariance_eq_sub hWL2 hZL2, hW0, hZ0]; simp
  have hcs := ProbabilityTheory.abs_covariance_le_sqrt_variance_mul hWL2 hZL2
  rw [← hint_eq, ← eLpNorm_two_toReal_eq_sqrt_var hWL2 hW0,
    ← eLpNorm_two_toReal_eq_sqrt_var hZL2 hZ0] at hcs
  by_cases hYnorm : (eLpNorm Y 2 P).toReal = 0
  · have hZnorm_or : (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal = 0 := by simp [hYnorm]
    rw [hZnorm_or, div_zero]
    exact le_csSup hS_bdd ⟨0, measurable_const, MemLp.zero, by simp, by simp⟩
  · by_cases hZnorm : (eLpNorm Z 2 P).toReal = 0
    · have hZnorm_or : (eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal = 0 := by simp [hZnorm]
      rw [hZnorm_or, div_zero]
      exact le_csSup hS_bdd ⟨0, measurable_const, MemLp.zero, by simp, by simp⟩
    · have hYpos : 0 < (eLpNorm Y 2 P).toReal := ENNReal.toReal_nonneg.lt_of_ne' hYnorm
      have hZpos : 0 < (eLpNorm Z 2 P).toReal := ENNReal.toReal_nonneg.lt_of_ne' hZnorm
      have hle_div : |∫ ω, Y ω * Z ω ∂P| / ((eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal) ≤
          (eLpNorm W 2 P).toReal / (eLpNorm Y 2 P).toReal := by
        rw [div_le_div_iff₀ (mul_pos hYpos hZpos) hYpos]
        calc
          |∫ ω, Y ω * Z ω ∂P| * (eLpNorm Y 2 P).toReal
              ≤ ((eLpNorm W 2 P).toReal * (eLpNorm Z 2 P).toReal) * (eLpNorm Y 2 P).toReal :=
                mul_le_mul_of_nonneg_right hcs hYpos.le
          _ = (eLpNorm W 2 P).toReal * ((eLpNorm Y 2 P).toReal * (eLpNorm Z 2 P).toReal) := by
                ring
      exact hle_div.trans (le_csSup hS_bdd ⟨Y, hYm, hYL2, hY0, rfl⟩)

/-- Conditional-expectation contraction bound: if `Y` is `mA`-measurable, square-integrable,
and centered (`∫ Y = 0`), then `‖P[Y | mB]‖₂ ≤ rhoDep mA mB P * ‖Y‖₂`. -/
theorem eLpNorm_condExp_le_rhoDep_mul {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hmB : mB ≤ mΩ)
    {Y : Ω → ℝ} (hYm : Measurable[mA] Y) (hYL2 : MemLp Y 2 P)
    (hY0 : ∫ ω, Y ω ∂P = 0) :
    (eLpNorm (P[Y | mB]) 2 P).toReal ≤ rhoDep mA mB P * (eLpNorm Y 2 P).toReal := by
  by_cases hYnorm : (eLpNorm Y 2 P).toReal = 0
  · have hnorm_le := ENNReal.toReal_mono (hYL2.eLpNorm_ne_top)
      (eLpNorm_condExp_le_eLpNorm (m := mB) Y (p := 2) one_le_two)
    have hZ0 : (eLpNorm (P[Y | mB]) 2 P).toReal ≤ 0 := hnorm_le.trans hYnorm.le
    rw [hYnorm, mul_zero]
    exact hZ0
  · have hYpos : 0 < (eLpNorm Y 2 P).toReal := ENNReal.toReal_nonneg.lt_of_ne' hYnorm
    rw [← div_le_iff₀ hYpos, rhoDep_eq_sSup_condExp hmB]
    refine le_csSup ⟨1, ?_⟩ ⟨Y, hYm, hYL2, hY0, rfl⟩
    rintro _ ⟨U, _, hUL2, _, rfl⟩
    by_cases hUnorm : (eLpNorm U 2 P).toReal = 0
    · simp [hUnorm]
    · have hUpos : 0 < (eLpNorm U 2 P).toReal := ENNReal.toReal_nonneg.lt_of_ne' hUnorm
      rw [div_le_one hUpos]
      exact ENNReal.toReal_mono hUL2.eLpNorm_ne_top
        (eLpNorm_condExp_le_eLpNorm (m := mB) U (p := 2) one_le_two)

/-- Quantitative comparison `4 * alphaDep mA mB P ≤ rhoDep mA mB P` on a probability space
(equation (1.5)). -/
theorem four_mul_alphaDep_le_rhoDep {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    4 * alphaDep mA mB P ≤ rhoDep mA mB P := by
  suffices h : alphaDep mA mB P ≤ rhoDep mA mB P / 4 by linarith
  rw [alphaDep_le_iff]
  intro A B hA hB
  let Y : Ω → ℝ := A.indicator (fun _ ↦ 1)
  let Z : Ω → ℝ := B.indicator (fun _ ↦ 1)
  have hAm := hmA A hA
  have hBm := hmB B hB
  have hYm : Measurable[mA] Y := measurable_const.indicator hA
  have hZm : Measurable[mB] Z := measurable_const.indicator hB
  have hY_meas : Measurable Y := measurable_const.indicator hAm
  have hZ_meas : Measurable Z := measurable_const.indicator hBm
  have hYL2 : MemLp Y 2 P :=
    MemLp.of_bound hY_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      by_cases hω : ω ∈ A <;> simp [Y, hω])
  have hZL2 : MemLp Z 2 P :=
    MemLp.of_bound hZ_meas.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ by
      by_cases hω : ω ∈ B <;> simp [Z, hω])
  have hYZ : Y * Z = (A ∩ B).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω; dsimp [Y, Z, Set.indicator]
    by_cases h1 : ω ∈ A <;> by_cases h2 : ω ∈ B <;> simp [h1, h2]
  have hY2 : Y ^ 2 = Y := by
    ext ω; dsimp [Y, Set.indicator]; by_cases h1 : ω ∈ A <;> simp [h1]
  have hZ2 : Z ^ 2 = Z := by
    ext ω; dsimp [Z, Set.indicator]; by_cases h2 : ω ∈ B <;> simp [h2]
  have hEY : ∫ ω, Y ω ∂P = P.real A := integral_indicator_one hAm
  have hEZ : ∫ ω, Z ω ∂P = P.real B := integral_indicator_one hBm
  have hEYZ : ∫ ω, (Y * Z) ω ∂P = P.real (A ∩ B) := by
    rw [hYZ]; exact integral_indicator_one (hAm.inter hBm)
  have hcov : cov[Y, Z; P] = P.real (A ∩ B) - P.real A * P.real B := by
    rw [ProbabilityTheory.covariance_eq_sub hYL2 hZL2, hEYZ, hEY, hEZ]
  have hVY : Var[Y; P] = P.real A * (1 - P.real A) := by
    rw [ProbabilityTheory.variance_eq_sub hYL2, hY2, hEY]
    ring
  have hVZ : Var[Z; P] = P.real B * (1 - P.real B) := by
    rw [ProbabilityTheory.variance_eq_sub hZL2, hZ2, hEZ]
    ring
  have hVY_le : Var[Y; P] ≤ 1 / 4 := by
    rw [hVY]; nlinarith [sq_nonneg (P.real A - 1 / 2)]
  have hVZ_le : Var[Z; P] ≤ 1 / 4 := by
    rw [hVZ]; nlinarith [sq_nonneg (P.real B - 1 / 2)]
  have hsVY_le : √Var[Y; P] ≤ 1 / 2 := by
    calc
      √Var[Y; P] ≤ √(1 / 4 : ℝ) := Real.sqrt_le_sqrt hVY_le
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsVZ_le : √Var[Z; P] ≤ 1 / 2 := by
    calc
      √Var[Z; P] ≤ √(1 / 4 : ℝ) := Real.sqrt_le_sqrt hVZ_le
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hcs := abs_cov_le_rhoDep_mul_sqrt_var hYm hZm hYL2 hZL2
  rw [hcov] at hcs
  have hprod : √Var[Y; P] * √Var[Z; P] ≤ 1 / 4 := by
    calc
      √Var[Y; P] * √Var[Z; P] ≤ (1 / 2) * (1 / 2) :=
        mul_le_mul hsVY_le hsVZ_le (Real.sqrt_nonneg _) (by norm_num)
      _ = 1 / 4 := by norm_num
  calc
    |P.real (A ∩ B) - P.real A * P.real B|
        ≤ rhoDep mA mB P * √Var[Y; P] * √Var[Z; P] := hcs
    _ = rhoDep mA mB P * (√Var[Y; P] * √Var[Z; P]) := by ring
    _ ≤ rhoDep mA mB P * (1 / 4) :=
      mul_le_mul_of_nonneg_left hprod (rhoDep_nonneg mA mB P)
    _ = rhoDep mA mB P / 4 := by ring

/-- Independence equivalence for `rhoDep`. -/
theorem indep_iff_rhoDep_eq_zero {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) :
    ProbabilityTheory.Indep mA mB P ↔ rhoDep mA mB P = 0 := by
  constructor
  · intro hindep
    refine le_antisymm ?_ (rhoDep_nonneg mA mB P)
    rw [rhoDep_le_iff]
    intro Y Z hYm hZm hYL2 hZL2
    have hY_meas : Measurable Y := hYm.mono hmA le_rfl
    have hZ_meas : Measurable Z := hZm.mono hmB le_rfl
    have hYZ_indep : Y ⟂ᵢ[P] Z := by
      rw [ProbabilityTheory.IndepFun_iff_Indep]
      exact ProbabilityTheory.indep_of_indep_of_le hindep hYm.comap_le hZm.comap_le
    rw [hYZ_indep.pearsonCorr_eq_zero hYL2 hZL2, abs_zero]
  · intro h0
    rw [indep_iff_alphaDep_eq_zero]
    have h1 := alphaDep_nonneg mA mB P
    have h2 := four_mul_alphaDep_le_rhoDep (P := P) hmA hmB
    linarith

/-- Strict positivity of `rhoDep` when `mA` and `mB` are not independent. -/
theorem rhoDep_pos_of_not_indep {Ω : Type*} {mA mB : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) (h : ¬ ProbabilityTheory.Indep mA mB P) :
    0 < rhoDep mA mB P :=
  (rhoDep_nonneg mA mB P).lt_of_ne' (mt (indep_iff_rhoDep_eq_zero hmA hmB).mpr h)

/-- Pushforward invariance of `rhoDep` along a measurable map. -/
theorem rhoDep_comap {Ω Ω' : Type*} {mA' mB' : MeasurableSpace Ω'}
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω'] {P : Measure Ω}
    (hmA' : mA' ≤ mΩ') (hmB' : mB' ≤ mΩ')
    {φ : Ω → Ω'} (hφ : Measurable φ) [IsFiniteMeasure P] :
    rhoDep (mA'.comap φ) (mB'.comap φ) P = rhoDep mA' mB' (P.map φ) := by
  refine le_antisymm ?_ ?_
  · rw [rhoDep_le_iff]
    intro Y Z hYm hZm hYL2 hZL2
    obtain ⟨Y', hY'm, rfl⟩ := Measurable.exists_eq_measurable_comp (mY := mA') hYm
    obtain ⟨Z', hZ'm, rfl⟩ := Measurable.exists_eq_measurable_comp (mY := mB') hZm
    have hY'mΩ : Measurable Y' := hY'm.mono hmA' le_rfl
    have hZ'mΩ : Measurable Z' := hZ'm.mono hmB' le_rfl
    have hY'L2 : MemLp Y' 2 (P.map φ) :=
      (memLp_map_measure_iff hY'mΩ.aestronglyMeasurable hφ.aemeasurable).mpr hYL2
    have hZ'L2 : MemLp Z' 2 (P.map φ) :=
      (memLp_map_measure_iff hZ'mΩ.aestronglyMeasurable hφ.aemeasurable).mpr hZL2
    have hcorr : ProbabilityTheory.pearsonCorr (Y' ∘ φ) (Z' ∘ φ) P =
        ProbabilityTheory.pearsonCorr Y' Z' (P.map φ) := by
      rw [ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def,
        ProbabilityTheory.covariance_map hY'mΩ.aestronglyMeasurable hZ'mΩ.aestronglyMeasurable
          hφ.aemeasurable,
        ProbabilityTheory.variance_map hY'mΩ.aemeasurable hφ.aemeasurable,
        ProbabilityTheory.variance_map hZ'mΩ.aemeasurable hφ.aemeasurable]
    rw [hcorr]
    exact le_rhoDep hY'm hZ'm hY'L2 hZ'L2
  · rw [rhoDep_le_iff]
    intro Y' Z' hY'm hZ'm hY'L2 hZ'L2
    have hY'mΩ : Measurable Y' := hY'm.mono hmA' le_rfl
    have hZ'mΩ : Measurable Z' := hZ'm.mono hmB' le_rfl
    have hYL2 : MemLp (Y' ∘ φ) 2 P := hY'L2.comp_of_map hφ.aemeasurable
    have hZL2 : MemLp (Z' ∘ φ) 2 P := hZ'L2.comp_of_map hφ.aemeasurable
    have hYm : Measurable[mA'.comap φ] (Y' ∘ φ) := hY'm.comp (comap_measurable φ)
    have hZm : Measurable[mB'.comap φ] (Z' ∘ φ) := hZ'm.comp (comap_measurable φ)
    have hcorr : ProbabilityTheory.pearsonCorr Y' Z' (P.map φ) =
        ProbabilityTheory.pearsonCorr (Y' ∘ φ) (Z' ∘ φ) P := by
      rw [ProbabilityTheory.pearsonCorr_def, ProbabilityTheory.pearsonCorr_def,
        ProbabilityTheory.covariance_map hY'mΩ.aestronglyMeasurable hZ'mΩ.aestronglyMeasurable
          hφ.aemeasurable,
        ProbabilityTheory.variance_map hY'mΩ.aemeasurable hφ.aemeasurable,
        ProbabilityTheory.variance_map hZ'mΩ.aemeasurable hφ.aemeasurable]
    rw [hcorr]
    exact le_rhoDep hYm hZm hYL2 hZL2

/-- Invariance of `rhoDep` under a measurable equivalence. -/
theorem rhoDep_map_equiv {Ω Ω' : Type*} (mA mB : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [mΩ' : MeasurableSpace Ω']
    {P : Measure Ω} (e : Ω ≃ᵐ Ω') (hmA : mA ≤ mΩ) (hmB : mB ≤ mΩ) [IsFiniteMeasure P] :
    rhoDep (mA.comap e.symm) (mB.comap e.symm) (P.map e) = rhoDep mA mB P := by
  have hmA' : mA.comap e.symm ≤ mΩ' := fun s ⟨t, ht, hs⟩ ↦ by
    rw [← hs]; exact e.symm.measurable (hmA t ht)
  have hmB' : mB.comap e.symm ≤ mΩ' := fun s ⟨t, ht, hs⟩ ↦ by
    rw [← hs]; exact e.symm.measurable (hmB t ht)
  rw [← rhoDep_comap hmA' hmB' e.measurable, MeasurableSpace.comap_comp,
    MeasurableSpace.comap_comp]
  have hcomp : ((e.symm : Ω' → Ω) ∘ (e : Ω → Ω')) = id := by ext ω; simp
  rw [hcomp, MeasurableSpace.comap_id, MeasurableSpace.comap_id]

end RhoDepAPI

/-! ### 2. Process Mixing Coefficients and Mixing Conditions -/

section ProcessMixing

/-- Lag-`n` strong mixing coefficient $\alpha_X(n) = \alpha(\mathcal{F}_{-\infty}^0,
\mathcal{F}_n^\infty)$ for a process `X : ℤ → Ω → E` under `P`. -/
noncomputable def alphaMixingCoeff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) : ℝ :=
  alphaDep (pastSigma X 0) (futureSigma X (n : ℤ)) P

/-- Definitional unfolding of `alphaMixingCoeff`. -/
lemma alphaMixingCoeff_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) :
    alphaMixingCoeff X P n = alphaDep (pastSigma X 0) (futureSigma X (n : ℤ)) P :=
  rfl

/-- Lag-`n` absolute regularity coefficient $\beta_X(n) = \beta(\mathcal{F}_{-\infty}^0,
\mathcal{F}_n^\infty)$ for a process `X : ℤ → Ω → E` under `P`. -/
noncomputable def betaMixingCoeff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) : ℝ :=
  betaDep (pastSigma X 0) (futureSigma X (n : ℤ)) P

/-- Definitional unfolding of `betaMixingCoeff`. -/
lemma betaMixingCoeff_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) :
    betaMixingCoeff X P n = betaDep (pastSigma X 0) (futureSigma X (n : ℤ)) P :=
  rfl

/-- Lag-`n` $\rho$-mixing coefficient $\rho_X(n) = \rho(\mathcal{F}_{-\infty}^0,
\mathcal{F}_n^\infty)$ for a process `X : ℤ → Ω → E` under `P`. -/
noncomputable def rhoMixingCoeff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) : ℝ :=
  rhoDep (pastSigma X 0) (futureSigma X (n : ℤ)) P

/-- Definitional unfolding of `rhoMixingCoeff`. -/
lemma rhoMixingCoeff_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) :
    rhoMixingCoeff X P n = rhoDep (pastSigma X 0) (futureSigma X (n : ℤ)) P :=
  rfl

@[instance_reducible]
private def coordPast (E : Type*) [MeasurableSpace E] (t : ℤ) : MeasurableSpace (ℤ → E) :=
  ⨆ (k : ℤ) (_ : k ≤ t), MeasurableSpace.comap (fun x : ℤ → E ↦ x k) inferInstance

@[instance_reducible]
private def coordFuture (E : Type*) [MeasurableSpace E] (t : ℤ) : MeasurableSpace (ℤ → E) :=
  ⨆ (k : ℤ) (_ : t ≤ k), MeasurableSpace.comap (fun x : ℤ → E ↦ x k) inferInstance

private lemma coordPast_le (E : Type*) [MeasurableSpace E] (t : ℤ) :
    coordPast E t ≤ MeasurableSpace.pi :=
  iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private lemma coordFuture_le (E : Type*) [MeasurableSpace E] (t : ℤ) :
    coordFuture E t ≤ MeasurableSpace.pi :=
  iSup₂_le fun k _ ↦ (measurable_pi_apply k).comap_le

private lemma pastSigma_eq_comap_traj {Ω E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω → E) (t : ℤ) :
    pastSigma X t = (coordPast E t).comap (fun ω k ↦ X k ω) := by
  rw [pastSigma_eq_iSup]
  dsimp [coordPast]
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

private lemma futureSigma_eq_comap_traj {Ω E : Type*} [MeasurableSpace E]
    (X : ℤ → Ω → E) (t : ℤ) :
    futureSigma X t = (coordFuture E t).comap (fun ω k ↦ X k ω) := by
  rw [futureSigma_eq_iSup]
  dsimp [coordFuture]
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

private lemma coordPast_comap_shift {E : Type*} [MeasurableSpace E] (t s : ℤ) :
    (coordPast E t).comap (fun (x : ℤ → E) (k : ℤ) ↦ x (k + s)) = coordPast E (t + s) := by
  dsimp [coordPast]
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun k hk ↦ ?_)
  · exact le_iSup₂ (f := fun m (_ : m ≤ t + s) ↦
      MeasurableSpace.comap (fun x : ℤ → E ↦ x m) inferInstance) (k + s) (by omega)
  · have heq : (fun x : ℤ → E ↦ x k) = (fun x : ℤ → E ↦ x ((k - s) + s)) := by
      ext x; simp
    rw [heq]
    exact le_iSup₂ (f := fun m (_ : m ≤ t) ↦
      MeasurableSpace.comap (fun x : ℤ → E ↦ x (m + s)) inferInstance) (k - s) (by omega)

private lemma coordFuture_comap_shift {E : Type*} [MeasurableSpace E] (t s : ℤ) :
    (coordFuture E t).comap (fun (x : ℤ → E) (k : ℤ) ↦ x (k + s)) = coordFuture E (t + s) := by
  dsimp [coordFuture]
  simp_rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine le_antisymm (iSup₂_le fun k hk ↦ ?_) (iSup₂_le fun k hk ↦ ?_)
  · exact le_iSup₂ (f := fun m (_ : t + s ≤ m) ↦
      MeasurableSpace.comap (fun x : ℤ → E ↦ x m) inferInstance) (k + s) (by omega)
  · have heq : (fun x : ℤ → E ↦ x k) = (fun x : ℤ → E ↦ x ((k - s) + s)) := by
      ext x; simp
    rw [heq]
    exact le_iSup₂ (f := fun m (_ : t ≤ m) ↦
      MeasurableSpace.comap (fun x : ℤ → E ↦ x (m + s)) inferInstance) (k - s) (by omega)

/-- Shift invariance of `alphaMixingCoeff` under strict stationarity:
$\alpha(\mathcal{F}_{-\infty}^j, \mathcal{F}_{j+n}^\infty) = \alpha_X(n)$ for every `j : ℤ`. -/
theorem IsStrictlyStationary.alphaMixingCoeff_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsStrictlyStationary X P) (j : ℤ) (n : ℕ) :
    alphaDep (pastSigma X j) (futureSigma X (j + (n : ℤ))) P = alphaMixingCoeff X P n := by
  have htraj : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX.1
  have hshift_m : Measurable (fun (x : ℤ → E) (k : ℤ) ↦ x (k + j)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + j)
  have hcomap := alphaDep_comap (coordPast_le E 0) (coordFuture_le E n) hshift_m
    (P := P.map (fun ω k ↦ X k ω))
  rw [(hX.2 j).map_eq] at hcomap
  calc
    alphaDep (pastSigma X j) (futureSigma X (j + (n : ℤ))) P
        = alphaDep (coordPast E (0 + j)) (coordFuture E ((n : ℤ) + j))
            (P.map fun ω k ↦ X k ω) := by
          rw [pastSigma_eq_comap_traj, futureSigma_eq_comap_traj,
            alphaDep_comap (coordPast_le E j) (coordFuture_le E (j + n)) htraj,
            zero_add, add_comm (n : ℤ) j]
    _ = alphaDep ((coordPast E 0).comap fun x k ↦ x (k + j))
            ((coordFuture E n).comap fun x k ↦ x (k + j)) (P.map fun ω k ↦ X k ω) := by
          rw [coordPast_comap_shift, coordFuture_comap_shift]
    _ = alphaDep (coordPast E 0) (coordFuture E n) (P.map fun ω k ↦ X k ω) := hcomap
    _ = alphaMixingCoeff X P n := by
          rw [alphaMixingCoeff_def, pastSigma_eq_comap_traj, futureSigma_eq_comap_traj,
            alphaDep_comap (coordPast_le E 0) (coordFuture_le E n) htraj]

/-- Shift invariance of `betaMixingCoeff` under strict stationarity:
$\beta(\mathcal{F}_{-\infty}^j, \mathcal{F}_{j+n}^\infty) = \beta_X(n)$ for every `j : ℤ`. -/
theorem IsStrictlyStationary.betaMixingCoeff_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsStrictlyStationary X P) (j : ℤ) (n : ℕ) :
    betaDep (pastSigma X j) (futureSigma X (j + (n : ℤ))) P = betaMixingCoeff X P n := by
  have htraj : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX.1
  have hshift_m : Measurable (fun (x : ℤ → E) (k : ℤ) ↦ x (k + j)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + j)
  have hcomap := betaDep_comap (coordPast_le E 0) (coordFuture_le E n) hshift_m
    (P := P.map (fun ω k ↦ X k ω))
  rw [(hX.2 j).map_eq] at hcomap
  calc
    betaDep (pastSigma X j) (futureSigma X (j + (n : ℤ))) P
        = betaDep (coordPast E (0 + j)) (coordFuture E ((n : ℤ) + j))
            (P.map fun ω k ↦ X k ω) := by
          rw [pastSigma_eq_comap_traj, futureSigma_eq_comap_traj,
            betaDep_comap (coordPast_le E j) (coordFuture_le E (j + n)) htraj,
            zero_add, add_comm (n : ℤ) j]
    _ = betaDep ((coordPast E 0).comap fun x k ↦ x (k + j))
            ((coordFuture E n).comap fun x k ↦ x (k + j)) (P.map fun ω k ↦ X k ω) := by
          rw [coordPast_comap_shift, coordFuture_comap_shift]
    _ = betaDep (coordPast E 0) (coordFuture E n) (P.map fun ω k ↦ X k ω) := hcomap
    _ = betaMixingCoeff X P n := by
          rw [betaMixingCoeff_def, pastSigma_eq_comap_traj, futureSigma_eq_comap_traj,
            betaDep_comap (coordPast_le E 0) (coordFuture_le E n) htraj]

/-- Shift invariance of `rhoMixingCoeff` under strict stationarity:
$\rho(\mathcal{F}_{-\infty}^j, \mathcal{F}_{j+n}^\infty) = \rho_X(n)$ for every `j : ℤ`. -/
theorem IsStrictlyStationary.rhoMixingCoeff_eq {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : IsStrictlyStationary X P) (j : ℤ) (n : ℕ) :
    rhoDep (pastSigma X j) (futureSigma X (j + (n : ℤ))) P = rhoMixingCoeff X P n := by
  have htraj : Measurable (fun ω k ↦ X k ω) := Measurable.of_eval hX.1
  have hshift_m : Measurable (fun (x : ℤ → E) (k : ℤ) ↦ x (k + j)) :=
    Measurable.of_eval fun k ↦ measurable_pi_apply (k + j)
  have hcomap := rhoDep_comap (coordPast_le E 0) (coordFuture_le E n) hshift_m
    (P := P.map (fun ω k ↦ X k ω))
  rw [(hX.2 j).map_eq] at hcomap
  calc
    rhoDep (pastSigma X j) (futureSigma X (j + (n : ℤ))) P
        = rhoDep (coordPast E (0 + j)) (coordFuture E ((n : ℤ) + j))
            (P.map fun ω k ↦ X k ω) := by
          rw [pastSigma_eq_comap_traj, futureSigma_eq_comap_traj,
            rhoDep_comap (coordPast_le E j) (coordFuture_le E (j + n)) htraj,
            zero_add, add_comm (n : ℤ) j]
    _ = rhoDep ((coordPast E 0).comap fun x k ↦ x (k + j))
            ((coordFuture E n).comap fun x k ↦ x (k + j)) (P.map fun ω k ↦ X k ω) := by
          rw [coordPast_comap_shift, coordFuture_comap_shift]
    _ = rhoDep (coordPast E 0) (coordFuture E n) (P.map fun ω k ↦ X k ω) := hcomap
    _ = rhoMixingCoeff X P n := by
          rw [rhoMixingCoeff_def, pastSigma_eq_comap_traj, futureSigma_eq_comap_traj,
            rhoDep_comap (coordPast_le E 0) (coordFuture_le E n) htraj]

/-- Under strict stationarity, `alphaMixingCoeff X P n` coincides with
`ProbabilityTheory.processAlphaMixing X P n`. -/
theorem IsStrictlyStationary.alphaMixingCoeff_eq_processAlphaMixing {Ω E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] (hX : IsStrictlyStationary X P) (n : ℕ) :
    alphaMixingCoeff X P n = ProbabilityTheory.processAlphaMixing X P n := by
  refine le_antisymm ?_ ?_
  · rw [alphaMixingCoeff_def, alphaDep_def]
    simpa only [zero_add] using ProbabilityTheory.alphaMixing_pastSigma_futureSigma_le X P 0 n
  · rw [ProbabilityTheory.processAlphaMixing_le_iff]
    intro t
    exact (hX.alphaMixingCoeff_eq t n).le

/-- Nonnegativity of `alphaMixingCoeff`. -/
theorem alphaMixingCoeff_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) :
    0 ≤ alphaMixingCoeff X P n :=
  alphaDep_nonneg _ _ _

/-- Nonnegativity of `betaMixingCoeff`. -/
theorem betaMixingCoeff_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) :
    0 ≤ betaMixingCoeff X P n :=
  betaDep_nonneg _ _ _

/-- Nonnegativity of `rhoMixingCoeff`. -/
theorem rhoMixingCoeff_nonneg {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) (n : ℕ) :
    0 ≤ rhoMixingCoeff X P n :=
  rhoDep_nonneg _ _ _

/-- `alphaMixingCoeff X P` is antitone in the lag `n`. -/
theorem alphaMixingCoeff_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) [IsFiniteMeasure P] :
    Antitone (alphaMixingCoeff X P) := fun _ _ hk ↦
  alphaDep_mono le_rfl (ProbabilityTheory.futureSigma_anti X (Int.ofNat_le.mpr hk))

/-- `betaMixingCoeff X P` is antitone in the lag `n` for a measurable process. -/
theorem betaMixingCoeff_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ k : ℤ, Measurable (X k)) :
    Antitone (betaMixingCoeff X P) := fun _ _ hk ↦
  betaDep_mono (ProbabilityTheory.pastSigma_le hX 0)
    (ProbabilityTheory.futureSigma_le hX _) le_rfl
    (ProbabilityTheory.futureSigma_anti X (Int.ofNat_le.mpr hk))

/-- `rhoMixingCoeff X P` is antitone in the lag `n`. -/
theorem rhoMixingCoeff_anti {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) [IsFiniteMeasure P] :
    Antitone (rhoMixingCoeff X P) := fun _ _ hk ↦
  rhoDep_mono le_rfl (ProbabilityTheory.futureSigma_anti X (Int.ofNat_le.mpr hk))

/-- Quantitative comparison `2 * alphaMixingCoeff X P n ≤ betaMixingCoeff X P n` (equation
(1.9)). -/
theorem two_mul_alphaMixingCoeff_le_betaMixingCoeff {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k : ℤ, Measurable (X k)) (n : ℕ) :
    2 * alphaMixingCoeff X P n ≤ betaMixingCoeff X P n :=
  two_mul_alphaDep_le_betaDep (ProbabilityTheory.pastSigma_le hX 0)
    (ProbabilityTheory.futureSigma_le hX n)

/-- Universal upper bound `betaMixingCoeff X P n ≤ 1` for a measurable process (equation
(1.9)). -/
theorem betaMixingCoeff_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k : ℤ, Measurable (X k)) (n : ℕ) :
    betaMixingCoeff X P n ≤ 1 :=
  betaDep_le_one (ProbabilityTheory.pastSigma_le hX 0)
    (ProbabilityTheory.futureSigma_le hX n)

/-- Quantitative comparison `4 * alphaMixingCoeff X P n ≤ rhoMixingCoeff X P n` (equation
(1.10)). -/
theorem four_mul_alphaMixingCoeff_le_rhoMixingCoeff {Ω E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k : ℤ, Measurable (X k)) (n : ℕ) :
    4 * alphaMixingCoeff X P n ≤ rhoMixingCoeff X P n :=
  four_mul_alphaDep_le_rhoDep (ProbabilityTheory.pastSigma_le hX 0)
    (ProbabilityTheory.futureSigma_le hX n)

/-- Universal upper bound `rhoMixingCoeff X P n ≤ 1` (equation (1.10)). -/
theorem rhoMixingCoeff_le_one {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) [IsFiniteMeasure P] (n : ℕ) :
    rhoMixingCoeff X P n ≤ 1 :=
  rhoDep_le_one _ _ P

/-- Universal upper bound `alphaMixingCoeff X P n ≤ 1 / 4` for a measurable process. -/
theorem alphaMixingCoeff_le_quarter {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k : ℤ, Measurable (X k)) (n : ℕ) :
    alphaMixingCoeff X P n ≤ 1 / 4 :=
  alphaDep_le_quarter (ProbabilityTheory.pastSigma_le hX 0)

/-- Strong mixing ($\alpha$-mixing) condition: `alphaMixingCoeff X P n → 0` as `n → ∞`. -/
def IsStrongMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  Filter.Tendsto (alphaMixingCoeff X P) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsStrongMixing`. -/
lemma isStrongMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) :
    IsStrongMixing X P ↔ Filter.Tendsto (alphaMixingCoeff X P) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Characterization of `IsStrongMixing`. -/
lemma isStrongMixing_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsStrongMixing X P ↔ Filter.Tendsto (alphaMixingCoeff X P) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Absolute regularity ($\beta$-mixing) condition: `betaMixingCoeff X P n → 0` as
`n → ∞`. -/
def IsAbsolutelyRegular {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  Filter.Tendsto (betaMixingCoeff X P) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAbsolutelyRegular`. -/
lemma isAbsolutelyRegular_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) :
    IsAbsolutelyRegular X P ↔ Filter.Tendsto (betaMixingCoeff X P) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Characterization of `IsAbsolutelyRegular`. -/
lemma isAbsolutelyRegular_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsAbsolutelyRegular X P ↔ Filter.Tendsto (betaMixingCoeff X P) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- $\rho$-mixing condition: `rhoMixingCoeff X P n → 0` as `n → ∞`. -/
def IsRhoMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) : Prop :=
  Filter.Tendsto (rhoMixingCoeff X P) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsRhoMixing`. -/
lemma isRhoMixing_def {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (X : ℤ → Ω → E) (P : Measure Ω) :
    IsRhoMixing X P ↔ Filter.Tendsto (rhoMixingCoeff X P) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Characterization of `IsRhoMixing`. -/
lemma isRhoMixing_iff {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} :
    IsRhoMixing X P ↔ Filter.Tendsto (rhoMixingCoeff X P) Filter.atTop (nhds 0) :=
  Iff.rfl

/-- Absolute regularity implies strong mixing for a measurable process on a probability space. -/
theorem IsAbsolutelyRegular.isStrongMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k : ℤ, Measurable (X k)) (hbeta : IsAbsolutelyRegular X P) :
    IsStrongMixing X P := by
  have hlim :
      Filter.Tendsto (fun n ↦ (1 / 2 : ℝ) * betaMixingCoeff X P n) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hbeta
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ alphaMixingCoeff_nonneg X P n) (fun n ↦ ?_)
  have h2 := two_mul_alphaMixingCoeff_le_betaMixingCoeff (P := P) hX n
  linarith

/-- $\rho$-mixing implies strong mixing for a measurable process on a probability space. -/
theorem IsRhoMixing.isStrongMixing {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {X : ℤ → Ω → E} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ k : ℤ, Measurable (X k)) (hrho : IsRhoMixing X P) :
    IsStrongMixing X P := by
  have hlim :
      Filter.Tendsto (fun n ↦ (1 / 4 : ℝ) * rhoMixingCoeff X P n) Filter.atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul hrho
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun n ↦ alphaMixingCoeff_nonneg X P n) (fun n ↦ ?_)
  have h4 := four_mul_alphaMixingCoeff_le_rhoMixingCoeff (P := P) hX n
  linarith

end ProcessMixing

end Papers.arxiv_2210_00355
