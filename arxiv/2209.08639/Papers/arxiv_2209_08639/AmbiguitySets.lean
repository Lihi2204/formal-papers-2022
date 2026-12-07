module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Pinson, "Distributionally Robust
   Trading Strategies for Renewable Energy Producers", arXiv:2209.08639 (v3),
   https://arxiv.org/abs/2209.08639. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.Basic

/-!
# Ambiguity Sets for Distributionally Robust Bernoulli Newsvendor Problems

This module formalizes the ambiguity sets and worst-case cumulative distribution constructions for
the distributionally robust Bernoulli newsvendor problems:

1. **First-order stochastic dominance (FSD) ambiguity set for `F_ω`**: `fsdAmbiguitySet μ_lo μ_hi`,
   comprising Borel probability measures supported on `[0, 1]` whose cumulative distribution
   functions lie pointwise between `cdf μ_lo` and `cdf μ_hi`, together with quantile ordering,
   unit-interval support consequences (`cdf`, integrability of `id`, and expectation bounds in
   `[0, 1]`), and the piecewise worst-case distribution `worstCaseCdf` / `worstCaseStieltjes` /
   `worstCaseMeasure`.
2. **Uniform and level-adjusted ambiguity sets for `F_s`**: interval ambiguity balls
   `uniformTauBall τHat ε` and `levelAdjustedTauBall τHat ε θ` around an estimated success
   probability `τHat` with radius `ε` and shape parameter `θ ∈ [0, 1)`, including inclusion in
   `[0, 1]`, monotonicity in `ε`, containment of the level-adjusted ball inside the uniform ball,
   zero-radius collapse, and large-radius saturation to `[0, 1]`.

## Main declarations

* `Papers.arxiv_2209_08639.fsdAmbiguitySet`: FSD-ambiguity set of probability measures supported
  on `[0, 1]` bounded in cumulative distribution function between `μ_lo` and `μ_hi`.
* `Papers.arxiv_2209_08639.quantile_le_of_mem_fsdAmbiguitySet`: reversed quantile bounds for
  measures in an FSD-ambiguity set.
* `Papers.arxiv_2209_08639.integrable_id_of_support_Icc`,
  `Papers.arxiv_2209_08639.cdf_eq_zero_of_support_Icc`,
  `Papers.arxiv_2209_08639.cdf_eq_one_of_support_Icc`,
  `Papers.arxiv_2209_08639.integral_id_mem_Icc_of_support_Icc`: unit-interval support properties
  for probability measures on `ℝ`.
* `Papers.arxiv_2209_08639.worstCaseCdf`, `Papers.arxiv_2209_08639.isCdf_worstCaseCdf`,
  `Papers.arxiv_2209_08639.worstCaseStieltjes`, `Papers.arxiv_2209_08639.worstCaseMeasure`,
  `Papers.arxiv_2209_08639.worstCaseMeasure_mem_fsdAmbiguitySet`: worst-case distribution
  achieving the piecewise profile between `cdf μ_lo`, `τ`, and `cdf μ_hi`, together with
  left-limit and CDF sandwiching across `[μ_hi.quantile τ, μ_lo.quantile τ]`.
* `Papers.arxiv_2209_08639.uniformTauLower`, `Papers.arxiv_2209_08639.uniformTauUpper`,
  `Papers.arxiv_2209_08639.uniformTauBall`: uniform interval ambiguity set for the Bernoulli
  success probability.
* `Papers.arxiv_2209_08639.levelAdjustedRadius`,
  `Papers.arxiv_2209_08639.levelAdjustedTauLower`,
  `Papers.arxiv_2209_08639.levelAdjustedTauUpper`,
  `Papers.arxiv_2209_08639.levelAdjustedTauBall`: level-adjusted interval ambiguity set with
  shape parameter `θ`.

## Source correspondence

* Section 3.1 (FSD-ambiguity set for `\hat{F}_\omega` and Remark 2) of `arXiv:2209.08639`
  (`main.tex`, lines 321–363 and 386–395):
  `Papers.arxiv_2209_08639.fsdAmbiguitySet`,
  `Papers.arxiv_2209_08639.quantile_le_of_mem_fsdAmbiguitySet`,
  `Papers.arxiv_2209_08639.worstCaseCdf`, `Papers.arxiv_2209_08639.worstCaseMeasure`,
  `Papers.arxiv_2209_08639.worstCaseMeasure_mem_fsdAmbiguitySet`,
  `Papers.arxiv_2209_08639.worstCaseCdf_eq_hi_of_lt_quantile`,
  `Papers.arxiv_2209_08639.worstCaseCdf_eq_tau_of_mem_Ico`,
  `Papers.arxiv_2209_08639.worstCaseCdf_eq_lo_of_quantile_le`,
  `Papers.arxiv_2209_08639.measureReal_Iio_worstCaseMeasure_le`,
  `Papers.arxiv_2209_08639.le_cdf_worstCaseMeasure`.
* Section 3.2 (uniform and level-adjusted ambiguity sets for `\hat{F}_s`) of `arXiv:2209.08639`
  (`main.tex`, lines 414–438):
  `Papers.arxiv_2209_08639.uniformTauLower`, `Papers.arxiv_2209_08639.uniformTauUpper`,
  `Papers.arxiv_2209_08639.uniformTauBall`, `Papers.arxiv_2209_08639.levelAdjustedRadius`,
  `Papers.arxiv_2209_08639.levelAdjustedTauLower`,
  `Papers.arxiv_2209_08639.levelAdjustedTauUpper`,
  `Papers.arxiv_2209_08639.levelAdjustedTauBall`.
-/

public section

namespace Papers.arxiv_2209_08639

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

/-! ### Support on the unit interval `[0, 1]` -/

section UnitIntervalSupport

variable {μ : Measure ℝ}

/-- If a Borel probability measure `μ` on `ℝ` is supported on `[0, 1]`, then `μ`-almost every
point lies in `[0, 1]`. -/
theorem ae_mem_Icc_of_support_Icc (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∀ᵐ ω ∂μ, ω ∈ Set.Icc (0 : ℝ) 1 :=
  ae_iff.mpr hsupp

/-- If a Borel probability measure `μ` on `ℝ` is supported on `[0, 1]`, then its cumulative
distribution function vanishes at every `x < 0`. -/
theorem cdf_eq_zero_of_support_Icc [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {x : ℝ} (hx : x < 0) :
    ProbabilityTheory.cdf μ x = 0 :=
  Measure.cdf_eq_zero_of_ae_lt μ
    ((ae_mem_Icc_of_support_Icc hsupp).mono fun _ hω ↦ hx.trans_le hω.1)

/-- If a Borel probability measure `μ` on `ℝ` is supported on `[0, 1]`, then its cumulative
distribution function equals `1` at every `x ≥ 1`. -/
theorem cdf_eq_one_of_support_Icc [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) {x : ℝ} (hx : 1 ≤ x) :
    ProbabilityTheory.cdf μ x = 1 :=
  Measure.cdf_eq_one_of_ae_le μ
    ((ae_mem_Icc_of_support_Icc hsupp).mono fun _ hω ↦ hω.2.trans hx)

/-- A Borel probability measure `μ` on `ℝ` gives zero mass to `[0, 1]ᶜ` if and only if its
cumulative distribution function vanishes on `(-∞, 0)` and equals `1` at `1`. -/
theorem support_Icc_iff_cdf [IsProbabilityMeasure μ] :
    μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ↔
      (∀ x < 0, ProbabilityTheory.cdf μ x = 0) ∧ ProbabilityTheory.cdf μ 1 = 1 := by
  constructor
  · intro hsupp
    exact ⟨fun _ hx ↦ cdf_eq_zero_of_support_Icc hsupp hx,
      cdf_eq_one_of_support_Icc hsupp le_rfl⟩
  · rintro ⟨h0, h1⟩
    have hIio : μ (Set.Iio (0 : ℝ)) = 0 := by
      have hreal : μ.real (Set.Iio (0 : ℝ)) = 0 :=
        le_antisymm
          ((Measure.measureReal_Iio_le_iff_forall_cdf_le μ).mpr fun y hy ↦ (h0 y hy).le)
          measureReal_nonneg
      exact (measureReal_eq_zero_iff (μ := μ) (s := Set.Iio (0 : ℝ))).mp hreal
    have hIoi : μ (Set.Ioi (1 : ℝ)) = 0 := by
      have hreal : μ.real (Set.Ioi (1 : ℝ)) = 0 := by
        rw [Measure.measureReal_Ioi_eq_one_sub_cdf, h1, sub_self]
      exact (measureReal_eq_zero_iff (μ := μ) (s := Set.Ioi (1 : ℝ))).mp hreal
    have hcompl : (Set.Icc (0 : ℝ) 1)ᶜ = Set.Iio 0 ∪ Set.Ioi 1 := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]
    rw [hcompl]
    exact measure_union_null hIio hIoi

/-- Every Borel probability measure on `ℝ` supported on `[0, 1]` integrates the identity map. -/
theorem integrable_id_of_support_Icc [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    Integrable id μ := by
  refine Integrable.of_bound (continuous_id.aestronglyMeasurable) 1 ?_
  filter_upwards [ae_mem_Icc_of_support_Icc hsupp] with ω hω
  rw [id_eq, Real.norm_of_nonneg hω.1]
  exact hω.2

/-- Every Borel probability measure on `ℝ` supported on `[0, 1]` has mean in `[0, 1]`. -/
theorem integral_id_mem_Icc_of_support_Icc [IsProbabilityMeasure μ]
    (hsupp : μ (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    (∫ ω, ω ∂μ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hint : Integrable (fun ω : ℝ ↦ ω) μ := integrable_id_of_support_Icc hsupp
  constructor
  · exact integral_nonneg_of_ae ((ae_mem_Icc_of_support_Icc hsupp).mono fun _ hω ↦ hω.1)
  · calc
      ∫ ω, ω ∂μ ≤ ∫ _ : ℝ, (1 : ℝ) ∂μ :=
        integral_mono_ae hint (integrable_const 1)
          ((ae_mem_Icc_of_support_Icc hsupp).mono fun _ hω ↦ hω.2)
      _ = 1 := by simp

end UnitIntervalSupport

/-! ### First-order stochastic dominance (FSD) ambiguity set for `F_ω` -/

section FsdAmbiguitySet

/-- First-order stochastic dominance (FSD) ambiguity set defined by lower and upper bounding
measures `μ_lo` and `μ_hi`: the set of Borel probability measures on `ℝ` supported on `[0, 1]`
whose cumulative distribution functions lie pointwise between `cdf μ_lo` and `cdf μ_hi`. -/
def fsdAmbiguitySet (μ_lo μ_hi : Measure ℝ) : Set (Measure ℝ) :=
  {μ | IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
    ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ x ∧
      ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf μ_hi x}

/-- Set-level unfolding of `Papers.arxiv_2209_08639.fsdAmbiguitySet`. -/
theorem fsdAmbiguitySet_def (μ_lo μ_hi : Measure ℝ) :
    fsdAmbiguitySet μ_lo μ_hi =
      {μ | IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ x ∧
          ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf μ_hi x} :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2209_08639.fsdAmbiguitySet`. -/
@[simp, grind =]
theorem mem_fsdAmbiguitySet_iff {μ_lo μ_hi μ : Measure ℝ} :
    μ ∈ fsdAmbiguitySet μ_lo μ_hi ↔
      IsProbabilityMeasure μ ∧ μ (Set.Icc (0 : ℝ) 1)ᶜ = 0 ∧
        ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ x ∧
          ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf μ_hi x :=
  Iff.rfl

/-- The lower-CDF bounding distribution `μ_lo` belongs to `fsdAmbiguitySet μ_lo μ_hi` whenever it
is a probability measure supported on `[0, 1]` with `cdf μ_lo ≤ cdf μ_hi`. -/
theorem left_mem_fsdAmbiguitySet {μ_lo μ_hi : Measure ℝ} [IsProbabilityMeasure μ_lo]
    (hsupp : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x) :
    μ_lo ∈ fsdAmbiguitySet μ_lo μ_hi :=
  ⟨inferInstance, hsupp, fun x ↦ ⟨le_rfl, hle x⟩⟩

/-- The upper-CDF bounding distribution `μ_hi` belongs to `fsdAmbiguitySet μ_lo μ_hi` whenever it
is a probability measure supported on `[0, 1]` with `cdf μ_lo ≤ cdf μ_hi`. -/
theorem right_mem_fsdAmbiguitySet {μ_lo μ_hi : Measure ℝ} [IsProbabilityMeasure μ_hi]
    (hsupp : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x) :
    μ_hi ∈ fsdAmbiguitySet μ_lo μ_hi :=
  ⟨inferInstance, hsupp, fun x ↦ ⟨hle x, le_rfl⟩⟩

/-- Every measure `μ` in `fsdAmbiguitySet μ_lo μ_hi` has interior quantiles bounded between
`μ_hi.quantile τ` and `μ_lo.quantile τ`. -/
theorem quantile_le_of_mem_fsdAmbiguitySet {μ_lo μ_hi μ : Measure ℝ}
    (hμ : μ ∈ fsdAmbiguitySet μ_lo μ_hi) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) :
    μ_hi.quantile τ ≤ μ.quantile τ ∧ μ.quantile τ ≤ μ_lo.quantile τ := by
  obtain ⟨_, _, hcdf⟩ := (mem_fsdAmbiguitySet_iff).mp hμ
  exact ⟨(Measure.cdf_le_iff_quantile_le μ_hi μ).mp (fun x ↦ (hcdf x).2) τ hτ.1 hτ.2,
    (Measure.cdf_le_iff_quantile_le μ μ_lo).mp (fun x ↦ (hcdf x).1) τ hτ.1 hτ.2⟩

end FsdAmbiguitySet

/-! ### Worst-case cumulative distribution function and measure -/

section WorstCase

/-- Worst-case cumulative distribution profile `x ↦ min (max (F_lo x) τ) (F_hi x)` associated with
the FSD-ambiguity set `[F_lo, F_hi]` at target level `τ`. -/
def worstCaseCdf (F_lo F_hi : ℝ → ℝ) (τ x : ℝ) : ℝ :=
  min (max (F_lo x) τ) (F_hi x)

/-- Function-level unfolding of `Papers.arxiv_2209_08639.worstCaseCdf`. -/
theorem worstCaseCdf_def (F_lo F_hi : ℝ → ℝ) (τ : ℝ) :
    worstCaseCdf F_lo F_hi τ = fun x ↦ min (max (F_lo x) τ) (F_hi x) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.worstCaseCdf`. -/
@[simp, grind =]
theorem worstCaseCdf_apply (F_lo F_hi : ℝ → ℝ) (τ x : ℝ) :
    worstCaseCdf F_lo F_hi τ x = min (max (F_lo x) τ) (F_hi x) :=
  (rfl)

/-- Whenever `F_lo x ≤ F_hi x`, `worstCaseCdf F_lo F_hi τ x` lies between `F_lo x` and `F_hi x`. -/
theorem worstCaseCdf_mem_Icc {F_lo F_hi : ℝ → ℝ} {τ x : ℝ} (hle : F_lo x ≤ F_hi x) :
    F_lo x ≤ worstCaseCdf F_lo F_hi τ x ∧ worstCaseCdf F_lo F_hi τ x ≤ F_hi x := by
  rw [worstCaseCdf_apply]
  exact ⟨le_min (le_max_left _ _) hle, min_le_right _ _⟩

/-- If `F_lo` and `F_hi` are cumulative distribution functions and `τ ∈ [0, 1]`, then
`worstCaseCdf F_lo F_hi τ` is a cumulative distribution function. -/
theorem isCdf_worstCaseCdf {F_lo F_hi : ℝ → ℝ} (hlo : ProbabilityTheory.IsCdf F_lo)
    (hhi : ProbabilityTheory.IsCdf F_hi) {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.IsCdf (worstCaseCdf F_lo F_hi τ) where
  monotone := fun _ _ hxy ↦
    min_le_min (max_le_max (hlo.monotone hxy) le_rfl) (hhi.monotone hxy)
  continuousWithinAt_Ici := fun x ↦
    ((hlo.continuousWithinAt_Ici x).max continuousWithinAt_const).min
      (hhi.continuousWithinAt_Ici x)
  tendsto_atBot := by
    have hlim : min (max (0 : ℝ) τ) 0 = 0 := by
      rw [max_eq_right hτ.1, min_eq_right hτ.1]
    simpa [worstCaseCdf_def, hlim] using
      (hlo.tendsto_atBot.max tendsto_const_nhds).min hhi.tendsto_atBot
  tendsto_atTop := by
    have hlim : min (max (1 : ℝ) τ) 1 = 1 := by
      rw [max_eq_left hτ.2, min_self]
    simpa [worstCaseCdf_def, hlim] using
      (hlo.tendsto_atTop.max tendsto_const_nhds).min hhi.tendsto_atTop

/-- Canonical `StieltjesFunction ℝ` implementing the worst-case cumulative distribution profile
`x ↦ min (max (cdf μ_lo x) τ) (cdf μ_hi x)`. -/
noncomputable def worstCaseStieltjes (μ_lo μ_hi : Measure ℝ) (τ : ℝ) : StieltjesFunction ℝ where
  toFun := worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ
  mono' := fun _ _ hxy ↦
    min_le_min (max_le_max (monotone_cdf μ_lo hxy) le_rfl) (monotone_cdf μ_hi hxy)
  right_continuous' := fun x ↦
    (((ProbabilityTheory.cdf μ_lo).right_continuous x).max continuousWithinAt_const).min
      ((ProbabilityTheory.cdf μ_hi).right_continuous x)

/-- Pointwise evaluation of `Papers.arxiv_2209_08639.worstCaseStieltjes`. -/
@[simp, grind =]
theorem worstCaseStieltjes_apply (μ_lo μ_hi : Measure ℝ) (τ x : ℝ) :
    worstCaseStieltjes μ_lo μ_hi τ x =
      worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ x :=
  (rfl)

/-- Lebesgue–Stieltjes Borel measure on `ℝ` associated with
`Papers.arxiv_2209_08639.worstCaseStieltjes`. -/
noncomputable def worstCaseMeasure (μ_lo μ_hi : Measure ℝ) (τ : ℝ) : Measure ℝ :=
  (worstCaseStieltjes μ_lo μ_hi τ).measure

/-- Structural unfolding of `Papers.arxiv_2209_08639.worstCaseMeasure`. -/
theorem worstCaseMeasure_def (μ_lo μ_hi : Measure ℝ) (τ : ℝ) :
    worstCaseMeasure μ_lo μ_hi τ = (worstCaseStieltjes μ_lo μ_hi τ).measure :=
  (rfl)

/-- For any `τ ∈ [0, 1]`, `worstCaseMeasure μ_lo μ_hi τ` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_worstCaseMeasure (μ_lo μ_hi : Measure ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (worstCaseMeasure μ_lo μ_hi τ) := by
  have hcdf : ProbabilityTheory.IsCdf
      (worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ) :=
    isCdf_worstCaseCdf (isCdf_cdf μ_lo) (isCdf_cdf μ_hi) hτ
  have hst : worstCaseStieltjes μ_lo μ_hi τ = hcdf.toStieltjesFunction := by
    ext x
    rw [worstCaseStieltjes_apply, hcdf.coe_toStieltjesFunction]
  rw [worstCaseMeasure_def, hst]
  exact hcdf.isProbabilityMeasure_measure

/-- For any `τ ∈ [0, 1]`, the cumulative distribution function of `worstCaseMeasure μ_lo μ_hi τ`
equals `worstCaseCdf (cdf μ_lo) (cdf μ_hi) τ`. -/
theorem cdf_worstCaseMeasure (μ_lo μ_hi : Measure ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    ProbabilityTheory.cdf (worstCaseMeasure μ_lo μ_hi τ) x =
      worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ x := by
  have hcdf : ProbabilityTheory.IsCdf
      (worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ) :=
    isCdf_worstCaseCdf (isCdf_cdf μ_lo) (isCdf_cdf μ_hi) hτ
  have hst : worstCaseStieltjes μ_lo μ_hi τ = hcdf.toStieltjesFunction := by
    ext z
    rw [worstCaseStieltjes_apply, hcdf.coe_toStieltjesFunction]
  rw [worstCaseMeasure_def, hst]
  exact congr_fun hcdf.cdf_measure x

/-- The worst-case distribution `worstCaseMeasure μ_lo μ_hi τ` lies in `fsdAmbiguitySet μ_lo μ_hi`
whenever `μ_lo` and `μ_hi` are probability measures supported on `[0, 1]` with
`cdf μ_lo ≤ cdf μ_hi` and `τ ∈ [0, 1]`. -/
theorem worstCaseMeasure_mem_fsdAmbiguitySet {μ_lo μ_hi : Measure ℝ}
    [IsProbabilityMeasure μ_lo] [IsProbabilityMeasure μ_hi]
    (hsupp_lo : μ_lo (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hsupp_hi : μ_hi (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (hle : ∀ x, ProbabilityTheory.cdf μ_lo x ≤ ProbabilityTheory.cdf μ_hi x)
    {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    worstCaseMeasure μ_lo μ_hi τ ∈ fsdAmbiguitySet μ_lo μ_hi := by
  have hprob : IsProbabilityMeasure (worstCaseMeasure μ_lo μ_hi τ) :=
    isProbabilityMeasure_worstCaseMeasure μ_lo μ_hi hτ
  have hbounds : ∀ x, ProbabilityTheory.cdf μ_lo x ≤
      ProbabilityTheory.cdf (worstCaseMeasure μ_lo μ_hi τ) x ∧
      ProbabilityTheory.cdf (worstCaseMeasure μ_lo μ_hi τ) x ≤
      ProbabilityTheory.cdf μ_hi x := by
    intro x
    rw [cdf_worstCaseMeasure μ_lo μ_hi hτ x]
    exact worstCaseCdf_mem_Icc (hle x)
  have hsupp : worstCaseMeasure μ_lo μ_hi τ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [support_Icc_iff_cdf]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · exact le_antisymm
        ((hbounds x).2.trans_eq (cdf_eq_zero_of_support_Icc hsupp_hi hx))
        (cdf_nonneg _ x)
    · exact le_antisymm
        (cdf_le_one _ 1)
        ((cdf_eq_one_of_support_Icc hsupp_lo le_rfl).symm.trans_le (hbounds 1).1)
  exact ⟨hprob, hsupp, hbounds⟩

/-- Below the upper-CDF quantile `μ_hi.quantile τ`, the worst-case CDF agrees with `cdf μ_hi`. -/
theorem worstCaseCdf_eq_hi_of_lt_quantile {μ_lo μ_hi : Measure ℝ} {τ x : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hx : x < μ_hi.quantile τ) :
    worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ x =
      ProbabilityTheory.cdf μ_hi x := by
  have hlt : ProbabilityTheory.cdf μ_hi x < τ := (Measure.lt_quantile_iff μ_hi hτ.1 hτ.2).mp hx
  rw [worstCaseCdf_apply]
  exact min_eq_right (hlt.le.trans (le_max_right _ _))

/-- On the half-open interval `[μ_hi.quantile τ, μ_lo.quantile τ)`, the worst-case CDF is constant
and equal to `τ`. -/
theorem worstCaseCdf_eq_tau_of_mem_Ico {μ_lo μ_hi : Measure ℝ} {τ x : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hx_lo : μ_hi.quantile τ ≤ x) (hx_hi : x < μ_lo.quantile τ) :
    worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ x = τ := by
  have h1 : τ ≤ ProbabilityTheory.cdf μ_hi x := (Measure.quantile_le_iff μ_hi hτ.1 hτ.2).mp hx_lo
  have h2 : ProbabilityTheory.cdf μ_lo x < τ := (Measure.lt_quantile_iff μ_lo hτ.1 hτ.2).mp hx_hi
  rw [worstCaseCdf_apply, max_eq_right h2.le, min_eq_left h1]

/-- At or above the lower-CDF quantile `μ_lo.quantile τ`, the worst-case CDF agrees with
`cdf μ_lo` whenever `cdf μ_lo ≤ cdf μ_hi`. -/
theorem worstCaseCdf_eq_lo_of_quantile_le {μ_lo μ_hi : Measure ℝ} {τ x : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1)
    (hle : ∀ z, ProbabilityTheory.cdf μ_lo z ≤ ProbabilityTheory.cdf μ_hi z)
    (hx : μ_lo.quantile τ ≤ x) :
    worstCaseCdf (ProbabilityTheory.cdf μ_lo) (ProbabilityTheory.cdf μ_hi) τ x =
      ProbabilityTheory.cdf μ_lo x := by
  have h1 : τ ≤ ProbabilityTheory.cdf μ_lo x := (Measure.quantile_le_iff μ_lo hτ.1 hτ.2).mp hx
  rw [worstCaseCdf_apply, max_eq_left h1, min_eq_left (hle x)]

/-- For any `y ≤ μ_lo.quantile τ`, the left-tail probability `(worstCaseMeasure μ_lo μ_hi τ).real
(Iio y)` does not exceed `τ`. -/
theorem measureReal_Iio_worstCaseMeasure_le {μ_lo μ_hi : Measure ℝ} {τ y : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hy : y ≤ μ_lo.quantile τ) :
    (worstCaseMeasure μ_lo μ_hi τ).real (Set.Iio y) ≤ τ := by
  have : IsProbabilityMeasure (worstCaseMeasure μ_lo μ_hi τ) :=
    isProbabilityMeasure_worstCaseMeasure μ_lo μ_hi ⟨hτ.1.le, hτ.2.le⟩
  rw [Measure.measureReal_Iio_le_iff_forall_cdf_le]
  intro x hx
  rw [cdf_worstCaseMeasure μ_lo μ_hi ⟨hτ.1.le, hτ.2.le⟩ x, worstCaseCdf_apply]
  have hlt : ProbabilityTheory.cdf μ_lo x < τ :=
    (Measure.lt_quantile_iff μ_lo hτ.1 hτ.2).mp (hx.trans_le hy)
  exact (min_le_left _ _).trans (max_le hlt.le le_rfl)

/-- For any `y ≥ μ_hi.quantile τ`, the worst-case cumulative distribution function satisfies
`τ ≤ cdf (worstCaseMeasure μ_lo μ_hi τ) y`. -/
theorem le_cdf_worstCaseMeasure {μ_lo μ_hi : Measure ℝ} {τ y : ℝ}
    (hτ : τ ∈ Set.Ioo (0 : ℝ) 1) (hy : μ_hi.quantile τ ≤ y) :
    τ ≤ ProbabilityTheory.cdf (worstCaseMeasure μ_lo μ_hi τ) y := by
  rw [cdf_worstCaseMeasure μ_lo μ_hi ⟨hτ.1.le, hτ.2.le⟩ y, worstCaseCdf_apply]
  have hhi : τ ≤ ProbabilityTheory.cdf μ_hi y := (Measure.quantile_le_iff μ_hi hτ.1 hτ.2).mp hy
  exact le_min (le_max_right _ _) hhi

end WorstCase

/-! ### Uniform and level-adjusted ambiguity sets for `F_s` -/

section BernoulliAmbiguitySets

/-- Lower endpoint `max (τHat - ε) 0` of the uniform ambiguity ball for the Bernoulli success
probability around `τHat` with radius `ε`. -/
def uniformTauLower (τHat ε : ℝ) : ℝ :=
  max (τHat - ε) 0

/-- Upper endpoint `min (τHat + ε) 1` of the uniform ambiguity ball for the Bernoulli success
probability around `τHat` with radius `ε`. -/
def uniformTauUpper (τHat ε : ℝ) : ℝ :=
  min (τHat + ε) 1

/-- Uniform ambiguity set `[max (τHat - ε) 0, min (τHat + ε) 1]` for the Bernoulli success
probability around `τHat` with radius `ε`. -/
def uniformTauBall (τHat ε : ℝ) : Set ℝ :=
  Set.Icc (uniformTauLower τHat ε) (uniformTauUpper τHat ε)

/-- Level-adjusted radius `ε * (1 - 4 * θ * τHat * (1 - τHat))` shrinking the ambiguity interval
near `τHat = 1 / 2` according to the shape parameter `θ ∈ [0, 1)`. -/
def levelAdjustedRadius (τHat ε θ : ℝ) : ℝ :=
  ε * (1 - 4 * θ * τHat * (1 - τHat))

/-- Lower endpoint `max (τHat - levelAdjustedRadius τHat ε θ) 0` of the level-adjusted ambiguity
ball around `τHat`. -/
def levelAdjustedTauLower (τHat ε θ : ℝ) : ℝ :=
  max (τHat - levelAdjustedRadius τHat ε θ) 0

/-- Upper endpoint `min (τHat + levelAdjustedRadius τHat ε θ) 1` of the level-adjusted ambiguity
ball around `τHat`. -/
def levelAdjustedTauUpper (τHat ε θ : ℝ) : ℝ :=
  min (τHat + levelAdjustedRadius τHat ε θ) 1

/-- Level-adjusted ambiguity set `[levelAdjustedTauLower τHat ε θ, levelAdjustedTauUpper τHat ε θ]`
for the Bernoulli success probability around `τHat`. -/
def levelAdjustedTauBall (τHat ε θ : ℝ) : Set ℝ :=
  Set.Icc (levelAdjustedTauLower τHat ε θ) (levelAdjustedTauUpper τHat ε θ)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.uniformTauLower`. -/
theorem uniformTauLower_def (τHat ε : ℝ) :
    uniformTauLower τHat ε = max (τHat - ε) 0 :=
  (rfl)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.uniformTauUpper`. -/
theorem uniformTauUpper_def (τHat ε : ℝ) :
    uniformTauUpper τHat ε = min (τHat + ε) 1 :=
  (rfl)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.uniformTauBall`. -/
theorem uniformTauBall_def (τHat ε : ℝ) :
    uniformTauBall τHat ε = Set.Icc (uniformTauLower τHat ε) (uniformTauUpper τHat ε) :=
  (rfl)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.levelAdjustedRadius`. -/
theorem levelAdjustedRadius_def (τHat ε θ : ℝ) :
    levelAdjustedRadius τHat ε θ = ε * (1 - 4 * θ * τHat * (1 - τHat)) :=
  (rfl)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.levelAdjustedTauLower`. -/
theorem levelAdjustedTauLower_def (τHat ε θ : ℝ) :
    levelAdjustedTauLower τHat ε θ = max (τHat - levelAdjustedRadius τHat ε θ) 0 :=
  (rfl)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.levelAdjustedTauUpper`. -/
theorem levelAdjustedTauUpper_def (τHat ε θ : ℝ) :
    levelAdjustedTauUpper τHat ε θ = min (τHat + levelAdjustedRadius τHat ε θ) 1 :=
  (rfl)

/-- Definitional unfolding of `Papers.arxiv_2209_08639.levelAdjustedTauBall`. -/
theorem levelAdjustedTauBall_def (τHat ε θ : ℝ) :
    levelAdjustedTauBall τHat ε θ =
      Set.Icc (levelAdjustedTauLower τHat ε θ) (levelAdjustedTauUpper τHat ε θ) :=
  (rfl)

/-- Membership characterization for `Papers.arxiv_2209_08639.uniformTauBall`. -/
@[simp, grind =]
theorem mem_uniformTauBall_iff {τHat ε τ : ℝ} :
    τ ∈ uniformTauBall τHat ε ↔ uniformTauLower τHat ε ≤ τ ∧ τ ≤ uniformTauUpper τHat ε :=
  Iff.rfl

/-- Membership characterization for `Papers.arxiv_2209_08639.levelAdjustedTauBall`. -/
@[simp, grind =]
theorem mem_levelAdjustedTauBall_iff {τHat ε θ τ : ℝ} :
    τ ∈ levelAdjustedTauBall τHat ε θ ↔
      levelAdjustedTauLower τHat ε θ ≤ τ ∧ τ ≤ levelAdjustedTauUpper τHat ε θ :=
  Iff.rfl

/-- The level-adjusted lower endpoint equals the uniform lower endpoint at the level-adjusted
radius. -/
theorem levelAdjustedTauLower_eq_uniformTauLower (τHat ε θ : ℝ) :
    levelAdjustedTauLower τHat ε θ = uniformTauLower τHat (levelAdjustedRadius τHat ε θ) :=
  (rfl)

/-- The level-adjusted upper endpoint equals the uniform upper endpoint at the level-adjusted
radius. -/
theorem levelAdjustedTauUpper_eq_uniformTauUpper (τHat ε θ : ℝ) :
    levelAdjustedTauUpper τHat ε θ = uniformTauUpper τHat (levelAdjustedRadius τHat ε θ) :=
  (rfl)

/-- The level-adjusted ball equals the uniform ball at the level-adjusted radius. -/
theorem levelAdjustedTauBall_eq_uniformTauBall (τHat ε θ : ℝ) :
    levelAdjustedTauBall τHat ε θ = uniformTauBall τHat (levelAdjustedRadius τHat ε θ) :=
  (rfl)

/-- At `θ = 0`, the level-adjusted radius collapses to the uniform radius `ε`. -/
@[simp]
theorem levelAdjustedRadius_zero_theta (τHat ε : ℝ) :
    levelAdjustedRadius τHat ε 0 = ε := by
  rw [levelAdjustedRadius_def]
  ring

/-- At `ε = 0`, the level-adjusted radius is `0`. -/
@[simp]
theorem levelAdjustedRadius_zero_eps (τHat θ : ℝ) :
    levelAdjustedRadius τHat 0 θ = 0 := by
  rw [levelAdjustedRadius_def, zero_mul]

/-- The level-adjusted radius is symmetric under reflection `τHat ↦ 1 - τHat`. -/
theorem levelAdjustedRadius_one_sub (τHat ε θ : ℝ) :
    levelAdjustedRadius (1 - τHat) ε θ = levelAdjustedRadius τHat ε θ := by
  rw [levelAdjustedRadius_def, levelAdjustedRadius_def]
  ring

/-- At `τHat = 1 / 2`, the level-adjusted radius attains `ε * (1 - θ)`. -/
theorem levelAdjustedRadius_half (ε θ : ℝ) :
    levelAdjustedRadius (1 / 2) ε θ = ε * (1 - θ) := by
  rw [levelAdjustedRadius_def]
  ring

/-- For any `τHat : ℝ`, `ε ≥ 0`, and `θ ≥ 0`, the level-adjusted radius is minimized at
`τHat = 1 / 2`, giving `ε * (1 - θ) ≤ levelAdjustedRadius τHat ε θ`. -/
theorem ge_levelAdjustedRadius_mul_one_sub {τHat ε θ : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ) :
    ε * (1 - θ) ≤ levelAdjustedRadius τHat ε θ := by
  rw [levelAdjustedRadius_def]
  have hsq : 0 ≤ (2 * τHat - 1) ^ 2 := sq_nonneg _
  have h4 : 4 * τHat * (1 - τHat) ≤ 1 := by nlinarith
  have hfac : 1 - θ ≤ 1 - 4 * θ * τHat * (1 - τHat) := by nlinarith
  exact mul_le_mul_of_nonneg_left hfac hε

/-- For `ε ≥ 0` and `θ ≥ 0`, `levelAdjustedRadius (1 / 2) ε θ ≤ levelAdjustedRadius τHat ε θ`. -/
theorem levelAdjustedRadius_half_le {τHat ε θ : ℝ} (hε : 0 ≤ ε) (hθ : 0 ≤ θ) :
    levelAdjustedRadius (1 / 2) ε θ ≤ levelAdjustedRadius τHat ε θ := by
  rw [levelAdjustedRadius_half]
  exact ge_levelAdjustedRadius_mul_one_sub hε hθ

/-- For any `τHat : ℝ`, `ε ≥ 0`, and `θ ∈ [0, 1]`, the level-adjusted radius is nonnegative. -/
theorem levelAdjustedRadius_nonneg {τHat ε θ : ℝ} (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    0 ≤ levelAdjustedRadius τHat ε θ :=
  (mul_nonneg hε (sub_nonneg.mpr hθ1)).trans (ge_levelAdjustedRadius_mul_one_sub hε hθ0)

/-- For `0 < ε` and `θ ∈ [0, 1)`, the level-adjusted radius is strictly positive. -/
theorem levelAdjustedRadius_pos {τHat ε θ : ℝ} (hε : 0 < ε) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    0 < levelAdjustedRadius τHat ε θ :=
  (mul_pos hε (sub_pos.mpr hθ1)).trans_le (ge_levelAdjustedRadius_mul_one_sub hε.le hθ0)

/-- For `τHat ∈ [0, 1]`, `ε ≥ 0`, and `θ ≥ 0`, the level-adjusted radius is at most `ε`. -/
theorem levelAdjustedRadius_le {τHat ε θ : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) :
    levelAdjustedRadius τHat ε θ ≤ ε := by
  rw [levelAdjustedRadius_def]
  have hprod : 0 ≤ 4 * θ * τHat * (1 - τHat) := by
    have h0 : 0 ≤ τHat := hτ.1
    have h1 : 0 ≤ 1 - τHat := sub_nonneg.mpr hτ.2
    positivity
  nlinarith

/-- The uniform ambiguity ball is always contained in `[0, 1]`. -/
theorem uniformTauBall_subset_Icc (τHat ε : ℝ) :
    uniformTauBall τHat ε ⊆ Set.Icc (0 : ℝ) 1 := by
  intro τ hτ
  exact ⟨(le_max_right _ _).trans hτ.1, hτ.2.trans (min_le_right _ _)⟩

/-- The level-adjusted ambiguity ball is always contained in `[0, 1]`. -/
theorem levelAdjustedTauBall_subset_Icc (τHat ε θ : ℝ) :
    levelAdjustedTauBall τHat ε θ ⊆ Set.Icc (0 : ℝ) 1 :=
  uniformTauBall_subset_Icc τHat (levelAdjustedRadius τHat ε θ)

/-- For `τHat ∈ [0, 1]` and `0 ≤ ε`, the center `τHat` lies in `uniformTauBall τHat ε`. -/
theorem mem_uniformTauBall_self {τHat ε : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) :
    τHat ∈ uniformTauBall τHat ε := by
  rw [mem_uniformTauBall_iff, uniformTauLower_def, uniformTauUpper_def]
  exact ⟨max_le (by linarith) hτ.1, le_min (by linarith) hτ.2⟩

/-- For `τHat ∈ [0, 1]`, `0 ≤ ε`, and `θ ∈ [0, 1]`, the center `τHat` lies in
`levelAdjustedTauBall τHat ε θ`. -/
theorem mem_levelAdjustedTauBall_self {τHat ε θ : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    τHat ∈ levelAdjustedTauBall τHat ε θ :=
  mem_uniformTauBall_self hτ (levelAdjustedRadius_nonneg hε hθ0 hθ1)

/-- For `τHat ∈ [0, 1]` and `0 ≤ ε`, `uniformTauLower τHat ε ≤ uniformTauUpper τHat ε`. -/
theorem uniformTauLower_le_uniformTauUpper {τHat ε : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) :
    uniformTauLower τHat ε ≤ uniformTauUpper τHat ε :=
  (mem_uniformTauBall_self hτ hε).1.trans (mem_uniformTauBall_self hτ hε).2

/-- For `τHat ∈ [0, 1]`, `0 ≤ ε`, and `θ ∈ [0, 1]`,
`levelAdjustedTauLower τHat ε θ ≤ levelAdjustedTauUpper τHat ε θ`. -/
theorem levelAdjustedTauLower_le_levelAdjustedTauUpper {τHat ε θ : ℝ}
    (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    levelAdjustedTauLower τHat ε θ ≤ levelAdjustedTauUpper τHat ε θ :=
  uniformTauLower_le_uniformTauUpper hτ (levelAdjustedRadius_nonneg hε hθ0 hθ1)

/-- The uniform ambiguity ball is monotone in the radius `ε`. -/
theorem uniformTauBall_mono {τHat ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    uniformTauBall τHat ε₁ ⊆ uniformTauBall τHat ε₂ := by
  intro τ hτ
  rw [mem_uniformTauBall_iff, uniformTauLower_def, uniformTauUpper_def] at hτ ⊢
  exact ⟨(max_le_max (by linarith) le_rfl).trans hτ.1,
    hτ.2.trans (min_le_min (by linarith) le_rfl)⟩

/-- The level-adjusted ambiguity ball is monotone in the radius `ε` for `θ ∈ [0, 1]`. -/
theorem levelAdjustedTauBall_mono {τHat ε₁ ε₂ θ : ℝ} (hε : ε₁ ≤ ε₂)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    levelAdjustedTauBall τHat ε₁ θ ⊆ levelAdjustedTauBall τHat ε₂ θ := by
  have hfac : 0 ≤ 1 - 4 * θ * τHat * (1 - τHat) := by
    have hsq : 0 ≤ (2 * τHat - 1) ^ 2 := sq_nonneg _
    nlinarith
  exact uniformTauBall_mono (mul_le_mul_of_nonneg_right hε hfac)

/-- For `τHat ∈ [0, 1]`, `0 ≤ ε`, and `0 ≤ θ`, the level-adjusted ball is contained in the uniform
ball of the same radius `ε`. -/
theorem levelAdjustedTauBall_subset_uniformTauBall {τHat ε θ : ℝ}
    (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) :
    levelAdjustedTauBall τHat ε θ ⊆ uniformTauBall τHat ε :=
  uniformTauBall_mono (levelAdjustedRadius_le hτ hε hθ)

/-- At `ε = 0`, the uniform ambiguity ball around `τHat ∈ [0, 1]` collapses to `{τHat}`. -/
@[simp]
theorem uniformTauBall_zero {τHat : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) :
    uniformTauBall τHat 0 = {τHat} := by
  rw [uniformTauBall_def, uniformTauLower_def, uniformTauUpper_def, sub_zero, add_zero,
    max_eq_left hτ.1, min_eq_left hτ.2, Set.Icc_self]

/-- At `ε = 0`, the level-adjusted ambiguity ball around `τHat ∈ [0, 1]` collapses to `{τHat}`. -/
@[simp]
theorem levelAdjustedTauBall_zero {τHat θ : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1) :
    levelAdjustedTauBall τHat 0 θ = {τHat} := by
  rw [levelAdjustedTauBall_eq_uniformTauBall, levelAdjustedRadius_zero_eps, uniformTauBall_zero hτ]

/-- For `max τHat (1 - τHat) ≤ ε`, the uniform ambiguity ball saturates to the full unit interval
`[0, 1]`. -/
theorem uniformTauBall_eq_Icc_of_le {τHat ε : ℝ} (hε : max τHat (1 - τHat) ≤ ε) :
    uniformTauBall τHat ε = Set.Icc (0 : ℝ) 1 := by
  have h1 : τHat ≤ ε := (le_max_left _ _).trans hε
  have h2 : 1 - τHat ≤ ε := (le_max_right _ _).trans hε
  rw [uniformTauBall_def, uniformTauLower_def, uniformTauUpper_def,
    max_eq_right (by linarith), min_eq_right (by linarith)]

/-- For `θ ∈ [0, 1)`, `τHat ∈ [0, 1]`, and `1 / (1 - θ) ≤ ε`, the level-adjusted ambiguity ball
saturates to the full unit interval `[0, 1]`. -/
theorem levelAdjustedTauBall_eq_Icc_of_le {τHat ε θ : ℝ} (hτ : τHat ∈ Set.Icc (0 : ℝ) 1)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hε : 1 / (1 - θ) ≤ ε) :
    levelAdjustedTauBall τHat ε θ = Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hε0 : 0 ≤ ε := (div_pos zero_lt_one hpos).le.trans hε
  have h1 : (1 : ℝ) ≤ ε * (1 - θ) := by
    have := mul_le_mul_of_nonneg_right hε hpos.le
    rwa [div_mul_cancel₀ 1 hpos.ne'] at this
  have hrad : (1 : ℝ) ≤ levelAdjustedRadius τHat ε θ :=
    h1.trans (ge_levelAdjustedRadius_mul_one_sub hε0 hθ0)
  have hmax : max τHat (1 - τHat) ≤ 1 := max_le hτ.2 (by linarith [hτ.1])
  rw [levelAdjustedTauBall_eq_uniformTauBall]
  exact uniformTauBall_eq_Icc_of_le (hmax.trans hrad)

end BernoulliAmbiguitySets

end Papers.arxiv_2209_08639
