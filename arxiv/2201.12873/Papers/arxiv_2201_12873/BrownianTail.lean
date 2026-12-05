module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexey Piunovskiy and Bakhti Vasiev,
"Modelling Ethnogenesis", arXiv:2201.12873 (v1), https://arxiv.org/abs/2201.12873.
Original paper copyright (c) 2022 Alexey Piunovskiy and Bakhti Vasiev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of the
license; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.BrownianMotion.ReflectionHitting.ReflectionLaw

import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Two-Sided Brownian Running Supremum/Infimum and Oscillation Tail Bounds

Formalization of Appendix Lemma `la2` and the Brownian oscillation tail bound from Section 4
(Step 2 of the strong existence proof) of Piunovskiy and Vasiev (`arXiv:2201.12873v1`):

1. **Running minimum and reflection duality**: `processRunningMin X T ω` on `[0, T]`, compact
   attainment, measurability, and the reflection identity
   `processRunningMin X T ω = -processRunningMax (fun t ω ↦ -X t ω) T ω` for continuous paths.
2. **Sign-symmetry of filtered pre-Brownian motion**: `IsFilteredPreBrownianReal.neg` showing that
   `fun t ω ↦ -W t ω` is again a filtered pre-Brownian motion relative to `ℱ`, yielding
   `P {ω | processRunningMin W T ω ≤ -a} = 2 * P {ω | a ≤ W T ω}`.
3. **Two-sided running supremum/infimum Gaussian tail bound (Lemma `la2`)**: for `a, τ > 0`,
   `P {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a}` is bounded by
   `ENNReal.ofReal ((4 / Real.sqrt (2 * Real.pi)) *
     ∫ y in Set.Ici (a / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2))`.
4. **Oscillation tail bound and `< 1 / 3` threshold**: pathwise reduction from
   `2 * a ≤ W t₂ ω - W t₁ ω` (`t₁, t₂ ∈ [0, τ]`) to the two-sided running supremum/infimum event,
   the Gaussian tail bound for
   `P {ω | ∃ t₁ ∈ Set.Icc 0 τ, ∃ t₂ ∈ Set.Icc 0 τ, k / σ ≤ W t₂ ω - W t₁ ω}`,
   convergence of the Gaussian upper bound to `0` as `k → ∞`, and existence of `k₀ > 0` such that
   the oscillation probability is `< 1 / 3` for all `k ≥ k₀`.

## Main declarations

* `Papers.arxiv_2201_12873.processRunningMin`,
  `Papers.arxiv_2201_12873.processRunningMin_def`,
  `Papers.arxiv_2201_12873.processRunningMin_zero`,
  `Papers.arxiv_2201_12873.processRunningMin_eq_neg_processRunningMax_neg`,
  `Papers.arxiv_2201_12873.measurable_processRunningMin`.
* `Papers.arxiv_2201_12873.IsFilteredPreBrownianReal.neg`,
  `Papers.arxiv_2201_12873.measure_processRunningMin_le_eq_two_mul`.
* `Papers.arxiv_2201_12873.brownian_twoSided_sup_inf_tail_le_four_mul`,
  `Papers.arxiv_2201_12873.brownian_twoSided_sup_inf_tail_le`.
* `Papers.arxiv_2201_12873.two_mul_le_sub_implies_runningMax_or_runningMin`,
  `Papers.arxiv_2201_12873.brownian_oscillation_tail_le`,
  `Papers.arxiv_2201_12873.tendsto_brownian_oscillation_tail_bound_atTop`,
  `Papers.arxiv_2201_12873.exists_brownian_oscillation_tail_lt_one_third`.

## Source correspondence

* `Gumilev9.tex` (`arXiv:2201.12873v1`):
  * Appendix Lemma `la2` and equation `(ea1)` (lines 672–685): `processRunningMin`,
    `processRunningMin_eq_neg_processRunningMax_neg`, `IsFilteredPreBrownianReal.neg`,
    `measure_processRunningMin_le_eq_two_mul`, `brownian_twoSided_sup_inf_tail_le_four_mul`,
    `brownian_twoSided_sup_inf_tail_le`.
  * Oscillation tail estimate in Step 2 of the strong existence proof (lines 637–644):
    `two_mul_le_runningMax_sub_runningMin_implies`,
    `two_mul_le_sub_implies_runningMax_or_runningMin`, `brownian_oscillation_tail_le`,
    `tendsto_brownian_oscillation_tail_bound_atTop`,
    `exists_brownian_oscillation_tail_lt_one_third`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2201_12873

/-! ### 1. Pathwise Running Minimum and Reflection Duality -/

section RunningMin

variable {Ω : Type*}

/-- **Running minimum** `m^X_T(ω) = sInf ((fun t ↦ X t ω) '' Icc 0 T)` of a real process `X` up to
horizon `T : ℝ≥0`. -/
@[expose] def processRunningMin (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) : ℝ :=
  sInf ((fun t ↦ X t ω) '' Icc 0 T)

/-- Definitional unfolding of `processRunningMin`. -/
theorem processRunningMin_def (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    processRunningMin X T ω = sInf ((fun t ↦ X t ω) '' Icc 0 T) := rfl

/-- At horizon `T = 0`, `processRunningMin X 0 ω` equals `X 0 ω`. -/
@[simp, grind =]
theorem processRunningMin_zero (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    processRunningMin X 0 ω = X 0 ω := by
  simp [processRunningMin_def]

/-- On a continuous path, `processRunningMin X T ω` is attained at some time `t ∈ Icc 0 T`. -/
theorem exists_mem_Icc_eq_processRunningMin {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) :
    ∃ t ∈ Icc 0 T, X t ω = processRunningMin X T ω := by
  have hK : IsCompact ((fun t ↦ X t ω) '' Icc 0 T) :=
    isCompact_Icc.image_of_continuousOn hcont.continuousOn
  have hne : ((fun t ↦ X t ω) '' Icc 0 T).Nonempty :=
    (nonempty_Icc.mpr (bot_le : (0 : ℝ≥0) ≤ T)).image _
  exact hK.sInf_mem hne

/-- Pointwise bound `processRunningMin X T ω ≤ X t ω` for `t ∈ Icc 0 T` on a continuous path. -/
theorem processRunningMin_le_of_mem_Icc {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) {t T : ℝ≥0} (ht : t ∈ Icc 0 T) :
    processRunningMin X T ω ≤ X t ω :=
  csInf_le (isCompact_Icc.image_of_continuousOn hcont.continuousOn).bddBelow ⟨t, ht, rfl⟩

/-- Lower-bound characterization `a ≤ processRunningMin X T ω ↔ ∀ t ∈ Icc 0 T, a ≤ X t ω` on a
continuous path. -/
theorem le_processRunningMin_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (a : ℝ) :
    a ≤ processRunningMin X T ω ↔ ∀ t ∈ Icc 0 T, a ≤ X t ω := by
  refine ⟨fun h t ht ↦ h.trans (processRunningMin_le_of_mem_Icc hcont ht), fun h ↦ ?_⟩
  obtain ⟨t, ht, heq⟩ := exists_mem_Icc_eq_processRunningMin hcont T
  exact heq ▸ h t ht

/-- A continuous path starting at `0` has nonpositive running minimum on `[0, T]`. -/
theorem processRunningMin_nonpos_of_zero {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (h0 : X 0 ω = 0) (T : ℝ≥0) :
    processRunningMin X T ω ≤ 0 :=
  h0 ▸ processRunningMin_le_of_mem_Icc hcont ⟨le_rfl, T.2⟩

/-- **Reflection duality between running minimum and running maximum**: on a continuous path,
`processRunningMin X T ω = -processRunningMax (fun t ω ↦ -X t ω) T ω`. -/
theorem processRunningMin_eq_neg_processRunningMax_neg {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) :
    processRunningMin X T ω = -processRunningMax (fun t ω ↦ -X t ω) T ω := by
  apply le_antisymm
  · rw [le_neg, processRunningMax_le_iff hcont.neg]
    intro t ht
    rw [neg_le_neg_iff]
    exact processRunningMin_le_of_mem_Icc hcont ht
  · rw [le_processRunningMin_iff hcont]
    intro t ht
    rw [neg_le]
    exact le_processRunningMax_of_mem_Icc (X := fun t ω ↦ -X t ω) hcont.neg ht

/-- Dual reflection identity expressing `processRunningMax` via `processRunningMin` of `-X`. -/
theorem processRunningMax_eq_neg_processRunningMin_neg {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) :
    processRunningMax X T ω = -processRunningMin (fun t ω ↦ -X t ω) T ω := by
  rw [processRunningMin_eq_neg_processRunningMax_neg hcont.neg T]
  simp [neg_neg]

/-- Equivalence `processRunningMin X T ω ≤ -a ↔ a ≤ processRunningMax (fun t ω ↦ -X t ω) T ω`
on a continuous path. -/
theorem processRunningMin_le_neg_iff {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) (T : ℝ≥0) (a : ℝ) :
    processRunningMin X T ω ≤ -a ↔ a ≤ processRunningMax (fun t ω ↦ -X t ω) T ω := by
  rw [processRunningMin_eq_neg_processRunningMax_neg hcont T, neg_le_neg_iff]

/-- `processRunningMin X T` is Borel measurable whenever each `X t` is measurable and paths are
everywhere continuous. -/
@[fun_prop]
theorem measurable_processRunningMin {mΩ : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ}
    (hmeas : ∀ t, Measurable (X t)) (hcont : ∀ ω, Continuous (X · ω)) (T : ℝ≥0) :
    Measurable (processRunningMin X T) := by
  have heq : processRunningMin X T = fun ω ↦ -processRunningMax (fun t ω ↦ -X t ω) T ω := by
    ext ω
    exact processRunningMin_eq_neg_processRunningMax_neg (hcont ω) T
  rw [heq]
  exact (measurable_processRunningMax (fun t ↦ (hmeas t).neg) (fun ω ↦ (hcont ω).neg) T).neg

/-- If the path oscillation `processRunningMax X τ ω - processRunningMin X τ ω` is at least `2 * a`,
then either the running maximum reaches `a` or the running minimum reaches `-a`
(`Gumilev9.tex`, lines 639–641). -/
theorem two_mul_le_runningMax_sub_runningMin_implies {X : ℝ≥0 → Ω → ℝ} {τ : ℝ≥0} {a : ℝ} {ω : Ω}
    (hosc : 2 * a ≤ processRunningMax X τ ω - processRunningMin X τ ω) :
    a ≤ processRunningMax X τ ω ∨ processRunningMin X τ ω ≤ -a := by
  by_contra h
  push Not at h
  linarith

/-- If `t₁, t₂ ∈ Icc 0 τ` satisfy `2 * a ≤ X t₂ ω - X t₁ ω` on a continuous path, then either
`a ≤ processRunningMax X τ ω` or `processRunningMin X τ ω ≤ -a` (`Gumilev9.tex`, lines 637–641). -/
theorem two_mul_le_sub_implies_runningMax_or_runningMin {X : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (X · ω)) {τ t₁ t₂ : ℝ≥0} (ht₁ : t₁ ∈ Icc 0 τ) (ht₂ : t₂ ∈ Icc 0 τ)
    {a : ℝ} (hdiff : 2 * a ≤ X t₂ ω - X t₁ ω) :
    a ≤ processRunningMax X τ ω ∨ processRunningMin X τ ω ≤ -a := by
  have hmax : X t₂ ω ≤ processRunningMax X τ ω := le_processRunningMax_of_mem_Icc hcont ht₂
  have hmin : processRunningMin X τ ω ≤ X t₁ ω := processRunningMin_le_of_mem_Icc hcont ht₁
  exact two_mul_le_runningMax_sub_runningMin_implies (by linarith)

end RunningMin

/-! ### 2. Sign-Symmetry of Filtered Pre-Brownian Motion -/

section BrownianSymmetry

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Sign-symmetry of filtered pre-Brownian motion**: if `W` is a pre-Brownian motion relative
to `ℱ` under `P`, then so is `fun t ω ↦ -W t ω`. -/
theorem IsFilteredPreBrownianReal.neg (hW : IsFilteredPreBrownianReal ℱ W P) :
    IsFilteredPreBrownianReal ℱ (fun t ω ↦ -W t ω) P := by
  refine Adapted.isFilteredPreBrownianReal (fun t ↦ (hW.adapted t).neg) ?_ ?_ ?_
  · filter_upwards [hW.eval_zero_ae_eq_zero] with ω hω
    simp [hω]
  · intro s t hst
    have hneg := gaussianReal_neg (hW.hasLaw_sub_of_le hst)
    rw [neg_zero] at hneg
    have hsub : (fun ω ↦ -W t ω) - (fun ω ↦ -W s ω) = -(W t - W s) := by
      ext ω
      simp [sub_eq_add_neg, add_comm]
    rw [hsub]
    exact hneg
  · intro s t hst
    have hsub : (fun ω ↦ -W t ω) - (fun ω ↦ -W s ω) = -(W t - W s) := by
      ext ω
      simp [sub_eq_add_neg, add_comm]
    rw [hsub]
    have hcomap : MeasurableSpace.comap (-(W t - W s)) inferInstance =
        MeasurableSpace.comap (W t - W s) inferInstance := by
      refine le_antisymm ?_ ?_
      · exact Measurable.comap_le (measurable_neg.comp (comap_measurable _))
      · have hinv : (fun ω ↦ -((-(W t - W s)) ω)) = W t - W s := by
          ext ω
          simp
        nth_rw 1 [← hinv]
        exact Measurable.comap_le (measurable_neg.comp (comap_measurable (-(W t - W s))))
    rw [hcomap]
    exact hW.indep_sub hst

/-- **Reflection identity for the Brownian running minimum**: for `0 < T` and `0 ≤ a`,
`P {ω | processRunningMin W T ω ≤ -a} = 2 * P {ω | a ≤ W T ω}`. -/
theorem measure_processRunningMin_le_eq_two_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {T : ℝ≥0} (hT : 0 < T) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | processRunningMin W T ω ≤ -a} = 2 * P {ω | a ≤ W T ω} := by
  have hset : {ω | processRunningMin W T ω ≤ -a} =
      {ω | a ≤ processRunningMax (fun t ω ↦ -W t ω) T ω} := by
    ext ω
    exact processRunningMin_le_neg_iff (hcont ω) T a
  rw [hset, (IsFilteredPreBrownianReal.neg hW).measure_le_processRunningMax_eq_two_mul
    (fun ω ↦ (hcont ω).neg) (fun ω ↦ neg_eq_zero.mpr (h0 ω)) hT ha]
  have hneg_law : HasLaw (-W T) (gaussianReal 0 T) P := by
    simpa [neg_zero] using gaussianReal_neg (hW.hasLaw_eval T)
  have h1 : P {ω | a ≤ (-W T) ω} = (gaussianReal 0 T) (Ici a) :=
    hneg_law.measure_eq measurableSet_Ici
  have h2 : P {ω | a ≤ W T ω} = (gaussianReal 0 T) (Ici a) :=
    (hW.hasLaw_eval T).measure_eq measurableSet_Ici
  have hset2 : {ω | a ≤ -W T ω} = {ω | a ≤ (-W T) ω} := rfl
  rw [hset2, h1, h2]

end BrownianSymmetry

/-! ### 3. Two-Sided Running Supremum/Infimum Gaussian Tail Bound (Appendix Lemma `la2`) -/

section TwoSidedTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- Union-bound and reflection intermediate inequality (`Gumilev9.tex`, equation `(ea1)` and
lines 679–682): for `0 < τ` and `0 ≤ a`,
`P {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a} ≤ 4 * P {ω | a ≤ W τ ω}`. -/
theorem brownian_twoSided_sup_inf_tail_le_four_mul (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {τ : ℝ≥0} (hτ : 0 < τ) {a : ℝ} (ha : 0 ≤ a) :
    P {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a} ≤
      4 * P {ω | a ≤ W τ ω} := by
  have hunion : {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a} =
      {ω | a ≤ processRunningMax W τ ω} ∪ {ω | processRunningMin W τ ω ≤ -a} := rfl
  calc P {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a}
      ≤ P {ω | a ≤ processRunningMax W τ ω} + P {ω | processRunningMin W τ ω ≤ -a} := by
        rw [hunion]
        exact measure_union_le _ _
    _ = 2 * P {ω | a ≤ W τ ω} + 2 * P {ω | a ≤ W τ ω} := by
        rw [hW.measure_le_processRunningMax_eq_two_mul hcont h0 hτ ha,
          measure_processRunningMin_le_eq_two_mul hW hcont h0 hτ ha]
    _ = 4 * P {ω | a ≤ W τ ω} := by
        rw [← add_mul]
        norm_num

/-- Gaussian upper tail in terms of the complementary error function `TauCeti.Real.erfc`. -/
private lemma gaussianReal_tail_eq_erfc {τ : ℝ≥0} (hτ : 0 < τ) (a : ℝ) :
    (gaussianReal 0 τ).real (Ioi a) = TauCeti.Real.erfc (a / √(2 * (τ : ℝ))) / 2 := by
  simpa using measureReal_Ioi_gaussianReal 0 hτ.ne' a

/-- Gaussian upper tail written as the rescaled standard normal integral
`(√(2 * π))⁻¹ * ∫ y in Ici (a / √τ), exp (-y ^ 2 / 2)`. -/
private lemma gaussianReal_tail_eq_integral {τ : ℝ≥0} (hτ : 0 < τ) (a : ℝ) :
    (gaussianReal 0 τ).real (Ioi a) =
      (Real.sqrt (2 * Real.pi))⁻¹ *
        ∫ y in Set.Ici (a / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2) := by
  rw [measureReal_Ioi_gaussianReal_eq_cdf 0 hτ.ne' a]
  have harg : (0 - a) / Real.sqrt (τ : ℝ) =
      (0 - a / Real.sqrt (τ : ℝ)) / Real.sqrt ((1 : ℝ≥0) : ℝ) := by
    simp [neg_div]
  rw [harg, ← integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero (a / Real.sqrt (τ : ℝ)),
    ← setIntegral_congr_set Ioi_ae_eq_Ici.symm]
  simp_rw [gaussianPDFReal_zero_one, neg_div]
  rw [integral_const_mul]

/-- **Appendix Lemma `la2`** (`Gumilev9.tex`, lines 672–675): for a continuous filtered
pre-Brownian motion `W` with `W 0 = 0` and `a, τ > 0`,
`P {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a}` is at most
`ENNReal.ofReal ((4 / Real.sqrt (2 * Real.pi)) *
  ∫ y in Set.Ici (a / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2))`. -/
theorem brownian_twoSided_sup_inf_tail_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {a : ℝ} (ha : 0 < a) {τ : ℝ≥0} (hτ : 0 < τ) :
    P {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a} ≤
      ENNReal.ofReal ((4 / Real.sqrt (2 * Real.pi)) *
        ∫ y in Set.Ici (a / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2)) := by
  have := nullSingletonClass_gaussianReal (μ := 0) hτ.ne'
  have hW_eq : P {ω | a ≤ W τ ω} = (gaussianReal 0 τ) (Ici a) :=
    (hW.hasLaw_eval τ).measure_eq measurableSet_Ici
  calc P {ω | a ≤ processRunningMax W τ ω ∨ processRunningMin W τ ω ≤ -a}
      ≤ 4 * P {ω | a ≤ W τ ω} :=
        brownian_twoSided_sup_inf_tail_le_four_mul hW hcont h0 hτ ha.le
    _ = 4 * (gaussianReal 0 τ) (Ici a) := by
        rw [hW_eq]
    _ = 4 * (gaussianReal 0 τ) (Ioi a) := by
        rw [measure_congr Ioi_ae_eq_Ici.symm]
    _ = ENNReal.ofReal (4 * (gaussianReal 0 τ).real (Ioi a)) := by
        rw [← ofReal_measureReal, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    _ = ENNReal.ofReal ((4 / Real.sqrt (2 * Real.pi)) *
          ∫ y in Set.Ici (a / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2)) := by
        rw [gaussianReal_tail_eq_integral hτ a, ← mul_assoc]
        ring_nf

end TwoSidedTail

/-! ### 4. Brownian Oscillation Tail Bound and `< 1 / 3` Threshold -/

section OscillationTail

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Brownian oscillation tail bound** (`Gumilev9.tex`, lines 639–643): for `k, σ > 0` and
`τ > 0`, the probability that `W` has an increment `W t₂ - W t₁ ≥ k / σ` over `[0, τ]` is bounded
by the two-sided Gaussian tail with threshold `a = k / (2 * σ)`. -/
theorem brownian_oscillation_tail_le (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0)
    {σ : ℝ} (hσ : 0 < σ) {τ : ℝ≥0} (hτ : 0 < τ) {k : ℝ} (hk : 0 < k) :
    P {ω | ∃ t₁ ∈ Set.Icc 0 τ, ∃ t₂ ∈ Set.Icc 0 τ, k / σ ≤ W t₂ ω - W t₁ ω} ≤
      ENNReal.ofReal ((4 / Real.sqrt (2 * Real.pi)) *
        ∫ y in Set.Ici (k / (2 * σ) / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2)) := by
  have ha : 0 < k / (2 * σ) := div_pos hk (mul_pos two_pos hσ)
  have hsub : {ω | ∃ t₁ ∈ Set.Icc 0 τ, ∃ t₂ ∈ Set.Icc 0 τ, k / σ ≤ W t₂ ω - W t₁ ω} ⊆
      {ω | k / (2 * σ) ≤ processRunningMax W τ ω ∨
        processRunningMin W τ ω ≤ -(k / (2 * σ))} := by
    rintro ω ⟨t₁, ht₁, t₂, ht₂, hdiff⟩
    have hdiff' : 2 * (k / (2 * σ)) ≤ W t₂ ω - W t₁ ω := by
      have heq : 2 * (k / (2 * σ)) = k / σ := by
        field_simp [hσ.ne']
      rwa [heq]
    exact two_mul_le_sub_implies_runningMax_or_runningMin (hcont ω) ht₁ ht₂ hdiff'
  exact (measure_mono hsub).trans (brownian_twoSided_sup_inf_tail_le hW hcont h0 ha hτ)

/-- As `k → ∞`, the Gaussian upper bound for the Brownian oscillation tail tends to `0`
(`Gumilev9.tex`, line 644). -/
theorem tendsto_brownian_oscillation_tail_bound_atTop
    {σ : ℝ} (hσ : 0 < σ) {τ : ℝ≥0} (hτ : 0 < τ) :
    Tendsto (fun k : ℝ ↦ (4 / Real.sqrt (2 * Real.pi)) *
      ∫ y in Set.Ici (k / (2 * σ) / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2))
      atTop (𝓝 0) := by
  have hscale_pos : 0 < 2 * σ * Real.sqrt (τ : ℝ) * Real.sqrt 2 := by
    have _hτ_pos : 0 < (τ : ℝ) := NNReal.coe_pos.mpr hτ
    positivity
  have harg_tendsto : Tendsto (fun k : ℝ ↦ k / (2 * σ * Real.sqrt (τ : ℝ) * Real.sqrt 2))
      atTop atTop :=
    tendsto_id.atTop_div_const hscale_pos
  have herfc_tendsto :
      Tendsto (fun k : ℝ ↦ 2 * TauCeti.Real.erfc (k / (2 * σ * Real.sqrt (τ : ℝ) * Real.sqrt 2)))
        atTop (𝓝 0) := by
    simpa using (TauCeti.Real.tendsto_erfc_atTop.comp harg_tendsto).const_mul 2
  refine herfc_tendsto.congr fun k ↦ ?_
  have h1 := gaussianReal_tail_eq_integral (one_pos : (0 : ℝ≥0) < 1)
    (k / (2 * σ) / Real.sqrt (τ : ℝ))
  have h2 := gaussianReal_tail_eq_erfc (one_pos : (0 : ℝ≥0) < 1)
    (k / (2 * σ) / Real.sqrt (τ : ℝ))
  simp only [NNReal.coe_one, mul_one, Real.sqrt_one, div_one] at h1 h2
  have hdiv : k / (2 * σ) / Real.sqrt (τ : ℝ) / Real.sqrt 2 =
      k / (2 * σ * Real.sqrt (τ : ℝ) * Real.sqrt 2) := by
    rw [div_div, div_div]; ring
  calc 2 * TauCeti.Real.erfc (k / (2 * σ * Real.sqrt (τ : ℝ) * Real.sqrt 2))
      = 4 * (TauCeti.Real.erfc (k / (2 * σ) / Real.sqrt (τ : ℝ) / Real.sqrt 2) / 2) := by
        rw [hdiv]
        ring
    _ = 4 * ((Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ y in Set.Ici (k / (2 * σ) / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2)) := by
        rw [← h2, h1]
    _ = (4 / Real.sqrt (2 * Real.pi)) *
          ∫ y in Set.Ici (k / (2 * σ) / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2) := by
        ring_nf

/-- **Existence of a threshold `k₀ > 0` with oscillation tail `< 1 / 3`** (`Gumilev9.tex`,
lines 640–644): for fixed `σ > 0` and `τ > 0`, there exists `k₀ > 0` such that for all `k ≥ k₀`,
`P {ω | ∃ t₁ ∈ Set.Icc 0 τ, ∃ t₂ ∈ Set.Icc 0 τ, k / σ ≤ W t₂ ω - W t₁ ω} < 1 / 3`. -/
theorem exists_brownian_oscillation_tail_lt_one_third
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (h0 : ∀ ω, W 0 ω = 0) {σ : ℝ} (hσ : 0 < σ) {τ : ℝ≥0} (hτ : 0 < τ) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∀ k : ℝ, k₀ ≤ k →
      P {ω | ∃ t₁ ∈ Set.Icc 0 τ, ∃ t₂ ∈ Set.Icc 0 τ, k / σ ≤ W t₂ ω - W t₁ ω} < 1 / 3 := by
  have hev := (tendsto_order.mp (tendsto_brownian_oscillation_tail_bound_atTop hσ hτ)).2
    (1 / 3 : ℝ) (by norm_num)
  rw [eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨max K 1, lt_of_lt_of_le zero_lt_one (le_max_right K 1), fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right K 1)) hk
  have hK_le : K ≤ k := le_trans (le_max_left K 1) hk
  have hlt_real : (4 / Real.sqrt (2 * Real.pi)) *
      ∫ y in Set.Ici (k / (2 * σ) / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2) < 1 / 3 :=
    hK k hK_le
  have hthird : ENNReal.ofReal (1 / 3 : ℝ) = (1 / 3 : ℝ≥0∞) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  calc P {ω | ∃ t₁ ∈ Set.Icc 0 τ, ∃ t₂ ∈ Set.Icc 0 τ, k / σ ≤ W t₂ ω - W t₁ ω}
      ≤ ENNReal.ofReal ((4 / Real.sqrt (2 * Real.pi)) *
          ∫ y in Set.Ici (k / (2 * σ) / Real.sqrt (τ : ℝ)), Real.exp (-y ^ 2 / 2)) :=
        brownian_oscillation_tail_le hW hcont h0 hσ hτ hk_pos
    _ < ENNReal.ofReal (1 / 3 : ℝ) :=
        ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity) |>.mpr hlt_real
    _ = 1 / 3 := hthird

end OscillationTail

end Papers.arxiv_2201_12873
