module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Jurečková, Jan Kalina, Jan Večeř,
   "Estimation of Expected Shortfall under Various Experimental Conditions", arXiv:2212.12419
   (v1), https://arxiv.org/abs/2212.12419. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_12419.Defs
public import PaperLib.Probability.Cdf.Distortion
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.ExtremeValue.MeanResidualLife
public import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Choquet Expected Shortfall and Distortion Capacities (Section 2)

This module formalizes Section 2 of Jurečková, Kalina, and Večeř (`arXiv:2212.12419v1`):

* `isMonotoneCapacity_comp_measureReal`, `isPseudoCapacity_comp_measureReal`, and
  `isPseudoCapacity_shortfallDistortion_measureReal`: arbitrary distortions define monotone
  capacities, while concave probability distortions applied to a probability measure define
  pseudo-capacities (equation (2.1) `\label{capacity}`).
* `choquetExpectation_of_distorted_tail` and
  `choquetExpectation_comp_measureReal_eq_choquetDistortedLoss`: bridge from the Choquet
  expectation (equation (2.2) `\label{choquet}`) to the distorted Choquet expected loss
  (equation (2.3) `\label{choquet1}`) for non-atomic and arbitrary Borel laws.
* Coherence of distorted Choquet expected loss (`main.tex` line 133): monotonicity, cash
  translation, and positive homogeneity hold for every `IsDistortionFun Φ`, whereas submodularity
  (`IsPseudoCapacity`) and subadditivity / coherence (`IsCoherentRiskMeasure`) require concavity
  (`isCoherentRiskMeasure_choquetExpectation_bcf`,
  `isCoherentRiskMeasure_choquetExpectation_shortfallDistortion`, and counterexample
  `sq_comp_uniformMeasure_not_isPseudoCapacity_and_not_isCoherentRiskMeasure` on
  `Φ t = t ^ 2` and `uniformMeasure 0 1`).
* `setIntegral_shortfallDistortion_Ioi_eq_expectedShortfall`,
  `choquetDistortedLoss_shortfallDistortion_eq_expectedShortfall`, and
  `choquetDistortedLoss_shortfallDistortion_eq_inv_mul_setIntegral_genInvCdf`: exact equivalence
  with `ProbabilityTheory.expectedShortfall μ α` and `(1 - α)⁻¹ ∫_α^1 F⁻¹(t) dt` (equation (2.5)
  `\label{shortfall}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2212_12419

section Section2

/-- For `α < 1`, `shortfallDistortion α` is globally continuous on `ℝ`. -/
theorem continuous_shortfallDistortion {α : ℝ} (hα : α < 1) :
    Continuous (shortfallDistortion α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have heq : shortfallDistortion α = fun t ↦ max 0 (min (t / (1 - α)) 1) := by
    ext t
    rcases le_or_gt t 0 with ht | ht
    · rw [shortfallDistortion_of_nonpos α ht]
      have hdiv : t / (1 - α) ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht h1α.le
      rw [min_eq_left (hdiv.trans zero_le_one), max_eq_left hdiv]
    · rw [shortfallDistortion_eq_min hα ht.le,
        max_eq_right (le_min (div_nonneg ht.le h1α.le) zero_le_one)]
  rw [heq]
  exact continuous_const.max ((continuous_id.div_const (1 - α)).min continuous_const)

/-- For `α < 1`, `shortfallDistortion α` is globally monotone nondecreasing on `ℝ`. -/
theorem monotone_shortfallDistortion {α : ℝ} (hα : α < 1) :
    Monotone (shortfallDistortion α) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  intro x y hxy
  rcases le_or_gt x 0 with hx | hx
  · rw [shortfallDistortion_of_nonpos α hx]
    rcases le_or_gt y 0 with hy | hy
    · rw [shortfallDistortion_of_nonpos α hy]
    · rw [shortfallDistortion_eq_min hα hy.le]
      exact le_min (div_nonneg hy.le h1α.le) zero_le_one
  · rw [shortfallDistortion_eq_min hα hx.le, shortfallDistortion_eq_min hα (hx.le.trans hxy)]
    exact min_le_min_right 1 (div_le_div_of_nonneg_right hxy h1α.le)

/-- For `α ∈ [0, 1)`, `shortfallDistortion α` is a univariate probability distortion function on
`[0, 1]` (`ProbabilityTheory.IsDistortionFun`). -/
theorem isDistortionFun_shortfallDistortion {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsDistortionFun (shortfallDistortion α) where
  continuousOn := (continuous_shortfallDistortion hα.2).continuousOn
  monotoneOn := (monotone_shortfallDistortion hα.2).monotoneOn _
  map_zero := shortfallDistortion_zero α
  map_one := shortfallDistortion_one hα.1 hα.2

/-- For `α < 1`, `shortfallDistortion α` is concave on `[0, ∞)`. -/
theorem concaveOn_Ici_shortfallDistortion {α : ℝ} (hα : α < 1) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (shortfallDistortion α) := by
  refine ⟨convex_Ici 0, fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [shortfallDistortion_eq_min hα hx, shortfallDistortion_eq_min hα hy,
    shortfallDistortion_eq_min hα (add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy))]
  refine le_min ?_ ?_
  · calc
      a * min (x / (1 - α)) 1 + b * min (y / (1 - α)) 1 ≤
          a * (x / (1 - α)) + b * (y / (1 - α)) :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hb)
      _ = (a * x + b * y) / (1 - α) := by ring
  · calc
      a * min (x / (1 - α)) 1 + b * min (y / (1 - α)) 1 ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) ha)
          (mul_le_mul_of_nonneg_left (min_le_right _ _) hb)
      _ = 1 := by linarith

/-- For `α < 1`, `shortfallDistortion α` is concave on `[0, 1]`, guaranteeing coherence of the
associated Choquet risk functional. -/
theorem concaveOn_shortfallDistortion {α : ℝ} (hα : α < 1) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (shortfallDistortion α) :=
  (concaveOn_Ici_shortfallDistortion hα).subset (fun _ ht ↦ ht.1) (convex_Icc 0 1)

private lemma concave_submodular_Icc {Φ : ℝ → ℝ} (hconc : ConcaveOn ℝ (Set.Icc 0 1) Φ)
    {x y z w : ℝ} (hz0 : 0 ≤ z) (hw1 : w ≤ 1) (hxz : z ≤ x) (hyz : z ≤ y)
    (hsum : w + z = x + y) :
    Φ w + Φ z ≤ Φ x + Φ y := by
  have hzw : z ≤ w := by linarith
  by_cases hEq : z = w
  · have hx : x = z := by linarith
    have hy : y = z := by linarith
    rw [← hEq, hx, hy]
  · have hpos : 0 < w - z := sub_pos.mpr (lt_of_le_of_ne hzw hEq)
    have hne : w - z ≠ 0 := hpos.ne'
    let t := (x - z) / (w - z)
    let s := (y - z) / (w - z)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxz) hpos.le
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hyz) hpos.le
    have hts : t + s = 1 := by simp only [t, s]; field_simp [hne]; linarith
    have hw_mem : w ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0.trans hzw, hw1⟩
    have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0, hzw.trans hw1⟩
    have h1 := hconc.2 hw_mem hz_mem ht0 hs0 hts
    have h2 := hconc.2 hw_mem hz_mem hs0 ht0 (by rw [add_comm]; exact hts)
    have hx_comb : t * w + s * z = x := by simp only [t, s]; field_simp [hne]; nlinarith
    have hy_comb : s * w + t * z = y := by simp only [t, s]; field_simp [hne]; nlinarith
    simp only [smul_eq_mul] at h1 h2
    rw [hx_comb] at h1
    rw [hy_comb] at h2
    have hadd := add_le_add h1 h2
    have hcoef : t * Φ w + s * Φ z + (s * Φ w + t * Φ z) = (t + s) * (Φ w + Φ z) := by ring
    rw [hcoef, hts, one_mul] at hadd
    exact hadd

/-- Any distortion function `Φ` (`IsDistortionFun Φ`) applied to a probability measure `P` defines
a normalized monotone capacity `A ↦ Φ (P.real A)` (without requiring concavity). -/
theorem isMonotoneCapacity_comp_measureReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Φ : ℝ → ℝ} (hdist : IsDistortionFun Φ) :
    IsMonotoneCapacity (fun A ↦ Φ (P.real A)) := by
  have hP := isPseudoCapacity_measureReal P
  rw [isMonotoneCapacity_iff]
  exact ⟨by rw [measureReal_empty, hdist.map_zero],
    fun A B hA hB hAB ↦ hdist.monotoneOn (hP.mem_Icc hA) (hP.mem_Icc hB) (hP.mono hA hB hAB)⟩

/-- Every concave distortion `Φ` (`IsDistortionFun Φ` and `ConcaveOn ℝ (Set.Icc 0 1) Φ`) applied
to a probability measure `P` defines a pseudo-capacity `A ↦ Φ (P.real A)` (equation (2.1)
`\label{capacity}`). -/
theorem isPseudoCapacity_comp_measureReal {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Φ : ℝ → ℝ} (hdist : IsDistortionFun Φ)
    (hconc : ConcaveOn ℝ (Set.Icc 0 1) Φ) :
    IsPseudoCapacity (fun A ↦ Φ (P.real A)) := by
  have hP := isPseudoCapacity_measureReal P
  have hm := isMonotoneCapacity_comp_measureReal P hdist
  refine ⟨hm.map_empty,
    by rw [probReal_univ, hdist.map_one],
    fun A B hA hB hAB ↦ hm.mono hA hB hAB,
    fun A hA hmono ↦ ?_,
    fun A hA hanti hne ↦ ?_,
    fun A B hA hB ↦ ?_⟩
  · have hmem : ∀ n, P.real (A n) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ hP.mem_Icc (hA n)
    have hlim_mem : P.real (⋃ n, A n) ∈ Set.Icc (0 : ℝ) 1 :=
      hP.mem_Icc (MeasurableSet.iUnion hA)
    exact ((hdist.continuousOn.continuousWithinAt hlim_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hP.tendsto_iUnion hA hmono)
        (Eventually.of_forall hmem)))
  · have hmem : ∀ n, P.real (A n) ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ hP.mem_Icc (hA n)
    have hlim_mem : P.real (⋂ n, A n) ∈ Set.Icc (0 : ℝ) 1 :=
      hP.mem_Icc (MeasurableSet.iInter hA)
    exact ((hdist.continuousOn.continuousWithinAt hlim_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hP.tendsto_iInter_of_nonempty hA hanti hne) (Eventually.of_forall hmem)))
  · exact concave_submodular_Icc hconc
      (measureReal_nonneg (μ := P) (s := A ∩ B))
      ((measureReal_mono (subset_univ _) (measure_ne_top P _)).trans_eq probReal_univ)
      (measureReal_mono inter_subset_left (measure_ne_top P _))
      (measureReal_mono inter_subset_right (measure_ne_top P _))
      (measureReal_union_add_inter hB (measure_ne_top P _) (measure_ne_top P _))

/-- For `α ∈ [0, 1)`, `A ↦ shortfallDistortion α (P.real A)` is a pseudo-capacity on `(Ω, P)`
(equations (2.1) `\label{capacity}` and (2.4) `\label{choquet3}`). -/
theorem isPseudoCapacity_shortfallDistortion_measureReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Set.Ico (0 : ℝ) 1) :
    IsPseudoCapacity (fun A ↦ shortfallDistortion α (P.real A)) :=
  isPseudoCapacity_comp_measureReal P (isDistortionFun_shortfallDistortion hα)
    (concaveOn_shortfallDistortion hα.2)

private lemma measureReal_ge_eq_one_sub_cdf_of_singleton_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {x : ℝ}
    (hx : (P.map X) {x} = 0) :
    P.real {ω | x ≤ X ω} = 1 - cdf (P.map X) x := by
  have hgt_compl : {ω : Ω | x < X ω} = (X ⁻¹' Set.Iic x)ᶜ := by
    ext ω; simp [not_le]
  have hnull_Iic : NullMeasurableSet (X ⁻¹' Set.Iic x) P :=
    hX.nullMeasurable measurableSet_Iic
  have hgt_meas : P.real {ω | x < X ω} = 1 - cdf (P.map X) x := by
    rw [hgt_compl, probReal_compl_eq_one_sub₀ hnull_Iic, Measure.cdf_map P X hX x]
  have hunion : {ω : Ω | x ≤ X ω} = {ω : Ω | x < X ω} ∪ X ⁻¹' ({x} : Set ℝ) := by
    ext ω; simp [le_iff_lt_or_eq, eq_comm]
  have hzero : P (X ⁻¹' ({x} : Set ℝ)) = 0 := by
    rw [← Measure.map_apply_of_aemeasurable hX (measurableSet_singleton x), hx]
  have hle_meas : P {ω | x ≤ X ω} = P {ω | x < X ω} := by
    rw [hunion]
    refine le_antisymm ?_ (measure_mono subset_union_left)
    exact (measure_union_le _ _).trans (by rw [hzero, add_zero])
  rw [measureReal_def, hle_meas, ← measureReal_def, hgt_meas]

/-- **Equations (2.2)–(2.3) (`\label{choquet}`–`\label{choquet1}`, non-atomic law)**:
for a random variable `X` and a capacity `w` satisfying `w {ω | x < X ω} = Φ (1 - F x)` and
`w {ω | x ≤ X ω} = w {ω | x < X ω}`, `choquetExpectation w X` equals
`choquetDistortedLoss Φ F`. -/
theorem choquetExpectation_of_distorted_tail {Ω : Type*}
    {w : Set Ω → ℝ} {X : Ω → ℝ} {Φ F : ℝ → ℝ}
    (h1 : ∀ x, w {ω | x < X ω} = Φ (1 - F x))
    (h2 : ∀ x, w {ω | x ≤ X ω} = w {ω | x < X ω}) :
    choquetExpectation w X = choquetDistortedLoss Φ F :=
  choquetExpectation_eq_choquetDistortedLoss (ae_of_all _ fun x ↦ (h2 x).trans (h1 x))

/-- **Equations (2.2)–(2.3) (`\label{choquet}`–`\label{choquet1}`, distorted probability measure)**:
for any probability space `(Ω, P)`, any `AEMeasurable` random variable `X : Ω → ℝ`, and any
distortion function `Φ : ℝ → ℝ`, `choquetExpectation (fun A ↦ Φ (P.real A)) X` equals
`choquetDistortedLoss Φ (cdf (P.map X))` (using countable discontinuity of the CDF). -/
theorem choquetExpectation_comp_measureReal_eq_choquetDistortedLoss {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (Φ : ℝ → ℝ) :
    choquetExpectation (fun A ↦ Φ (P.real A)) X = choquetDistortedLoss Φ (cdf (P.map X)) := by
  refine choquetExpectation_eq_choquetDistortedLoss ?_
  have hcount : Set.Countable {x : ℝ | ¬ ContinuousAt (cdf (P.map X)) x} :=
    (monotone_cdf (P.map X)).countable_not_continuousAt
  have hae : ∀ᵐ x : ℝ, ContinuousAt (cdf (P.map X)) x := by
    rw [ae_iff]
    exact hcount.measure_zero volume
  filter_upwards [hae] with x hx
  have hsing : (P.map X) {x} = 0 := (Measure.continuousAt_cdf_iff (P.map X) x).mp hx
  rw [measureReal_ge_eq_one_sub_cdf_of_singleton_eq_zero hX hsing]

/-- Non-atomic special case of `choquetExpectation_comp_measureReal_eq_choquetDistortedLoss`:
when `[NullSingletonClass (P.map X)]`, `Φ (P.real {ω | x ≤ X ω}) = Φ (1 - cdf (P.map X) x)`
holds everywhere on `ℝ`. -/
theorem comp_measureReal_ge_eq_distorted_survival {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    [NullSingletonClass (P.map X)] (Φ : ℝ → ℝ) (x : ℝ) :
    Φ (P.real {ω | x ≤ X ω}) = Φ (1 - cdf (P.map X) x) := by
  rw [measureReal_ge_eq_one_sub_cdf_of_singleton_eq_zero hX (measure_singleton x)]

section Coherence

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Monotonicity of distorted Choquet expectation for any distortion function `Φ`
(`main.tex` line 133). -/
theorem choquetExpectation_comp_measureReal_mono (P : Measure Ω) [IsProbabilityMeasure P]
    {Φ : ℝ → ℝ} (hdist : IsDistortionFun Φ)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXb : ∃ M, ∀ ω, |X ω| ≤ M) (hYb : ∃ M, ∀ ω, |Y ω| ≤ M) (hXY : X ≤ Y) :
    choquetExpectation (fun A ↦ Φ (P.real A)) X ≤
      choquetExpectation (fun A ↦ Φ (P.real A)) Y := by
  have hm := isMonotoneCapacity_comp_measureReal P hdist
  rw [choquetExpectation_eq_choquetIntegral (by rw [probReal_univ, hdist.map_one]),
    choquetExpectation_eq_choquetIntegral (by rw [probReal_univ, hdist.map_one])]
  exact choquetIntegral_mono hm hX hY hXb hYb hXY

/-- Cash-translation equivariance of distorted Choquet expectation for any distortion function `Φ`
(`main.tex` line 133). -/
theorem choquetExpectation_comp_measureReal_add_const (P : Measure Ω) [IsProbabilityMeasure P]
    {Φ : ℝ → ℝ} (hdist : IsDistortionFun Φ)
    {X : Ω → ℝ} (hX : Measurable X) (hXb : ∃ M, ∀ ω, |X ω| ≤ M) (c : ℝ) :
    choquetExpectation (fun A ↦ Φ (P.real A)) (fun ω ↦ X ω + c) =
      choquetExpectation (fun A ↦ Φ (P.real A)) X + c := by
  have hm := isMonotoneCapacity_comp_measureReal P hdist
  have huniv : Φ (P.real (Set.univ : Set Ω)) = 1 := by rw [probReal_univ, hdist.map_one]
  rw [choquetExpectation_eq_choquetIntegral huniv,
    choquetExpectation_eq_choquetIntegral huniv,
    choquetIntegral_add_const hm hX hXb c, huniv, mul_one]

/-- Positive homogeneity of distorted Choquet expectation for any distortion function `Φ`
(`main.tex` line 133). -/
theorem choquetExpectation_comp_measureReal_smul_of_nonneg (P : Measure Ω)
    [IsProbabilityMeasure P] {Φ : ℝ → ℝ} (hdist : IsDistortionFun Φ)
    {X : Ω → ℝ} (hX : Measurable X)
    (hXb : ∃ M, ∀ ω, |X ω| ≤ M) {c : ℝ} (hc : 0 ≤ c) :
    choquetExpectation (fun A ↦ Φ (P.real A)) (fun ω ↦ c * X ω) =
      c * choquetExpectation (fun A ↦ Φ (P.real A)) X := by
  have hm := isMonotoneCapacity_comp_measureReal P hdist
  have huniv : Φ (P.real (Set.univ : Set Ω)) = 1 := by rw [probReal_univ, hdist.map_one]
  rw [choquetExpectation_eq_choquetIntegral huniv,
    choquetExpectation_eq_choquetIntegral huniv,
    choquetIntegral_smul_of_nonneg hm hX hXb hc]

/-- Subadditivity of distorted Choquet expectation for any concave distortion `Φ`
(`main.tex` line 133). -/
theorem choquetExpectation_comp_measureReal_add_le (P : Measure Ω) [IsProbabilityMeasure P]
    {Φ : ℝ → ℝ} (hdist : IsDistortionFun Φ) (hconc : ConcaveOn ℝ (Set.Icc 0 1) Φ)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hXb : ∃ M, ∀ ω, |X ω| ≤ M) (hYb : ∃ M, ∀ ω, |Y ω| ≤ M) :
    choquetExpectation (fun A ↦ Φ (P.real A)) (X + Y) ≤
      choquetExpectation (fun A ↦ Φ (P.real A)) X +
        choquetExpectation (fun A ↦ Φ (P.real A)) Y := by
  have hcap := (isPseudoCapacity_comp_measureReal P hdist hconc).isSubmodularCapacity
  have huniv : Φ (P.real (Set.univ : Set Ω)) = 1 := by rw [probReal_univ, hdist.map_one]
  rw [choquetExpectation_eq_choquetIntegral huniv,
    choquetExpectation_eq_choquetIntegral huniv,
    choquetExpectation_eq_choquetIntegral huniv]
  exact choquetIntegral_add_le hcap hX hY hXb hYb

/-- Bundled coherence (`ProbabilityTheory.IsCoherentRiskMeasure`) on bounded continuous
random variables `Ω →ᵇ ℝ` for the Choquet expected loss of any concave probability distortion
`Φ` (`main.tex` line 133). -/
theorem isCoherentRiskMeasure_choquetExpectation_bcf [TopologicalSpace Ω]
    [OpensMeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {Φ : ℝ → ℝ} (hdist : IsDistortionFun Φ) (hconc : ConcaveOn ℝ (Set.Icc 0 1) Φ) :
    IsCoherentRiskMeasure (1 : BoundedContinuousFunction Ω ℝ)
      (fun f : BoundedContinuousFunction Ω ℝ ↦
        choquetExpectation (fun A ↦ Φ (P.real A)) f) := by
  have hbdd : ∀ f : BoundedContinuousFunction Ω ℝ, ∃ M, ∀ ω, |f ω| ≤ M := fun f ↦
    ⟨‖f‖, fun ω ↦ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm ω⟩
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun f g hfg ↦ choquetExpectation_comp_measureReal_mono P hdist
      f.continuous.measurable g.continuous.measurable (hbdd f) (hbdd g) hfg, fun f c ↦ ?_⟩,
    fun c hc f ↦ ?_, fun f g ↦ ?_⟩
  · have hcoe : (⇑(f + c • (1 : BoundedContinuousFunction Ω ℝ))) = fun ω ↦ f ω + c := by
      ext ω; simp
    rw [hcoe]
    exact choquetExpectation_comp_measureReal_add_const P hdist
      f.continuous.measurable (hbdd f) c
  · have hcoe : (⇑(c • f)) = fun ω ↦ c * f ω := by ext ω; simp
    rw [hcoe]
    exact choquetExpectation_comp_measureReal_smul_of_nonneg P hdist
      f.continuous.measurable (hbdd f) hc
  · have hcoe : (⇑(f + g)) = (⇑f : Ω → ℝ) + (⇑g : Ω → ℝ) := rfl
    rw [hcoe]
    exact choquetExpectation_comp_measureReal_add_le P hdist hconc
      f.continuous.measurable g.continuous.measurable (hbdd f) (hbdd g)

private lemma setIntegral_Ioi_zero_eq_Ioo_one {φ : ℝ → ℝ} {ψ : ℝ → ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 1))
    (hIoo : ∀ t ∈ Set.Ioo (0 : ℝ) 1, φ t = ψ t)
    (hIoi : ∀ t ∈ Set.Ioi (1 : ℝ), φ t = 0) :
    ∫ t in Set.Ioi (0 : ℝ), φ t = ∫ t in (0 : ℝ)..1, ψ t := by
  have hIoc : ∫ t in Set.Ioc (0 : ℝ) 1, φ t = ∫ t in (0 : ℝ)..1, ψ t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    rw [integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo hIoo
  have hint_Ioc : IntegrableOn φ (Set.Ioc (0 : ℝ) 1) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (hψ.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun t ht ↦ (hIoo t ht).symm) measurableSet_Ioo
  have hint_Ioi : IntegrableOn φ (Set.Ioi (1 : ℝ)) :=
    integrableOn_zero.congr_fun (fun t ht ↦ (hIoi t ht).symm) measurableSet_Ioi
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 :=
    (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi,
    setIntegral_eq_zero_of_forall_eq_zero hIoi, add_zero, hIoc]

/-- **Necessity of concavity (`main.tex` line 133)**: without concavity, a distortion function
`Φ` (`IsDistortionFun Φ`, here `Φ t = t ^ 2`) on a non-atomic probability law
(`P = uniformMeasure 0 1`) fails both pseudo-capacity submodularity (2.1)(e) and Artzner coherence
(subadditivity) on `BoundedContinuousFunction ℝ ℝ`. -/
theorem sq_comp_uniformMeasure_not_isPseudoCapacity_and_not_isCoherentRiskMeasure :
    let P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
    let Φ : ℝ → ℝ := fun t ↦ t ^ 2
    let w : Set ℝ → ℝ := fun A ↦ Φ (P.real A)
    IsProbabilityMeasure P ∧ NullSingletonClass P ∧ IsDistortionFun Φ ∧
      ¬ IsPseudoCapacity w ∧
      ¬ IsCoherentRiskMeasure (1 : BoundedContinuousFunction ℝ ℝ)
          (fun f ↦ choquetExpectation w f) := by
  dsimp only
  set P : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  set Φ : ℝ → ℝ := fun t ↦ t ^ 2
  set w : Set ℝ → ℝ := fun A ↦ Φ (P.real A)
  have hnull : NullSingletonClass P := ⟨fun x ↦ by
    rw [TauCeti.Probability.uniformMeasure_apply]
    exact mul_eq_zero_of_right _
      (measure_mono_null Set.inter_subset_left (measure_singleton (μ := volume) x))⟩
  have hdist : IsDistortionFun Φ := isDistortionFun_pow (by decide : (2 : ℕ) ≠ 0)
  have hP_real : ∀ {s : Set ℝ}, P.real s = (volume (s ∩ Set.Ioc 0 1)).toReal := fun {s} ↦ by
    rw [Measure.real, TauCeti.Probability.uniformMeasure_apply]
    simp only [sub_zero, ENNReal.ofReal_one, inv_one, one_mul]
  have hnot_cap : ¬ IsPseudoCapacity w := by
    intro hw
    set A : Set ℝ := Set.Icc 0 (1 / 2)
    set B : Set ℝ := Set.Icc (1 / 2) 1
    have hAB_union : A ∪ B = Set.Icc (0 : ℝ) 1 := by
      ext x; simp only [A, B, mem_union, mem_Icc]; constructor
      · rintro (h | h) <;> exact ⟨by linarith, by linarith⟩
      · intro h
        rcases le_total x (1 / 2) with hx | hx <;> [exact Or.inl ⟨h.1, hx⟩; exact Or.inr ⟨hx, h.2⟩]
    have hAB_inter : A ∩ B = ({1 / 2} : Set ℝ) := by
      ext x; simp only [A, B, mem_inter_iff, mem_Icc, mem_singleton_iff]
      exact ⟨fun h ↦ le_antisymm h.1.2 h.2.1, fun h ↦ by subst h; norm_num⟩
    have hwU : P.real (A ∪ B) = 1 := by
      rw [hAB_union, hP_real, Set.inter_eq_right.mpr Set.Ioc_subset_Icc_self, Real.volume_Ioc]
      norm_num
    have hwI : P.real (A ∩ B) = 0 := by
      rw [hAB_inter, hP_real,
        measure_mono_null Set.inter_subset_left (measure_singleton (μ := volume) _)]
      simp
    have hwA : P.real A = 1 / 2 := by
      have hinter : A ∩ Set.Ioc 0 1 = Set.Ioc 0 (1 / 2) := by
        ext x; simp only [A, mem_inter_iff, mem_Icc, mem_Ioc]
        exact ⟨fun h ↦ ⟨h.2.1, h.1.2⟩, fun h ↦ ⟨⟨h.1.le, h.2⟩, ⟨h.1, by linarith⟩⟩⟩
      rw [hP_real, hinter, Real.volume_Ioc]
      norm_num
    have hwB : P.real B = 1 / 2 := by
      have hinter : B ∩ Set.Ioc 0 1 = Set.Icc (1 / 2) 1 := by
        ext x; simp only [B, mem_inter_iff, mem_Icc, mem_Ioc]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, ⟨by linarith, h.2⟩⟩⟩
      rw [hP_real, hinter, Real.volume_Icc]
      norm_num
    have hsub := hw.union_add_inter_le (A := A) (B := B) measurableSet_Icc measurableSet_Icc
    dsimp only [w, Φ] at hsub
    rw [hwU, hwI, hwA, hwB] at hsub
    norm_num at hsub
  have hnot_coh :
      ¬ IsCoherentRiskMeasure (1 : BoundedContinuousFunction ℝ ℝ)
          (fun f ↦ choquetExpectation w f) := by
    intro hcoh
    let f₀ : ℝ → ℝ := fun x ↦ max 0 (min 1 (1 - 2 * x))
    let g₀ : ℝ → ℝ := fun x ↦ max 0 (min 1 (2 * x - 1))
    have hf₀_bounds : ∀ x, 0 ≤ f₀ x ∧ f₀ x ≤ 1 := fun x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hg₀_bounds : ∀ x, 0 ≤ g₀ x ∧ g₀ x ≤ 1 := fun x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    let f : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      f₀ (by fun_prop) 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hf₀_bounds x).1], (hf₀_bounds x).2⟩
    let g : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      g₀ (by fun_prop) 1 fun x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(hg₀_bounds x).1], (hg₀_bounds x).2⟩
    have hw_univ : w Set.univ = 1 := by
      rw [show w Set.univ = Φ (P.real Set.univ) from rfl, probReal_univ, hdist.map_one]
    have hf_val : choquetExpectation w f = 1 / 12 := by
      rw [choquetExpectation_of_nonneg hw_univ (X := (f : ℝ → ℝ)) (fun x ↦ (hf₀_bounds x).1)]
      have heq : ∫ t in Set.Ioi (0 : ℝ), w {x | t ≤ f x} =
          ∫ t in (0 : ℝ)..1, ((1 - t) / 2) ^ 2 := by
        refine setIntegral_Ioi_zero_eq_Ioo_one (by fun_prop) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have hset : {x : ℝ | t ≤ f x} = Set.Iic ((1 - t) / 2) := by
            ext x; simp only [mem_ofPred_eq, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
              f, f₀, le_max_iff, le_min_iff, mem_Iic]
            constructor
            · rintro (ht0 | ⟨_, htx⟩)
              · exact absurd ht0 ht.1.not_ge
              · linarith
            · intro hx; exact Or.inr ⟨ht.2.le, by linarith⟩
          have hinter : Set.Iic ((1 - t) / 2) ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 ((1 - t) / 2) := by
            ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
            exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, ⟨h.1, by linarith [ht.1]⟩⟩⟩
          dsimp only [w, Φ]
          rw [hset, hP_real, hinter, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (by linarith [ht.2])]
        · have hset : {x : ℝ | t ≤ f x} = ∅ := by
            ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact (hf₀_bounds x).2.trans_lt ht
          dsimp only [w, Φ]; rw [hset, measureReal_empty]; norm_num
      rw [heq]
      have hsub : ∫ t in (0 : ℝ)..1, ((1 - t) / 2) ^ 2 =
          (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ by ring
      have hint_u : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = (1 / 3 : ℝ) := by
        rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) 1]
        norm_num
      rw [hsub, hint_u]; norm_num
    have hg_val : choquetExpectation w g = 1 / 12 := by
      rw [choquetExpectation_of_nonneg hw_univ (X := (g : ℝ → ℝ)) (fun x ↦ (hg₀_bounds x).1)]
      have heq : ∫ t in Set.Ioi (0 : ℝ), w {x | t ≤ g x} =
          ∫ t in (0 : ℝ)..1, ((1 - t) / 2) ^ 2 := by
        refine setIntegral_Ioi_zero_eq_Ioo_one (by fun_prop) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have hset : {x : ℝ | t ≤ g x} = Set.Ici ((1 + t) / 2) := by
            ext x; simp only [mem_ofPred_eq, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
              g, g₀, le_max_iff, le_min_iff, mem_Ici]
            constructor
            · rintro (ht0 | ⟨_, htx⟩)
              · exact absurd ht0 ht.1.not_ge
              · linarith
            · intro hx; exact Or.inr ⟨ht.2.le, by linarith⟩
          have hinter : Set.Ici ((1 + t) / 2) ∩ Set.Ioc (0 : ℝ) 1 = Set.Icc ((1 + t) / 2) 1 := by
            ext x; simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
            exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨by linarith [ht.1], h.2⟩⟩⟩
          dsimp only [w, Φ]
          rw [hset, hP_real, hinter, Real.volume_Icc,
            ENNReal.toReal_ofReal (by linarith [ht.2]),
            show 1 - (1 + t) / 2 = (1 - t) / 2 by ring]
        · have hset : {x : ℝ | t ≤ g x} = ∅ := by
            ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact (hg₀_bounds x).2.trans_lt ht
          dsimp only [w, Φ]; rw [hset, measureReal_empty]; norm_num
      rw [heq]
      have hsub : ∫ t in (0 : ℝ)..1, ((1 - t) / 2) ^ 2 =
          (1 / 4 : ℝ) * ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun t _ ↦ by ring
      have hint_u : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = (1 / 3 : ℝ) := by
        rw [intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) 1]
        norm_num
      rw [hsub, hint_u]; norm_num
    have hfg_bounds : ∀ x, 0 ≤ (f + g) x ∧ (f + g) x ≤ 1 := fun x ↦ by
      change 0 ≤ f₀ x + g₀ x ∧ f₀ x + g₀ x ≤ 1
      refine ⟨add_nonneg (hf₀_bounds x).1 (hg₀_bounds x).1, ?_⟩
      rcases le_total x (1 / 2) with hx | hx
      · have hg0 : g₀ x = 0 := by
          dsimp [g₀]; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
        linarith [(hf₀_bounds x).2]
      · have hf0 : f₀ x = 0 := by
          dsimp [f₀]; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
        linarith [(hg₀_bounds x).2]
    have hfg_val : choquetExpectation w ⇑(f + g) = 1 / 3 := by
      rw [choquetExpectation_of_nonneg hw_univ (X := ⇑(f + g)) (fun x ↦ (hfg_bounds x).1)]
      have heq : ∫ t in Set.Ioi (0 : ℝ), w {x | t ≤ (f + g) x} =
          ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 := by
        refine setIntegral_Ioi_zero_eq_Ioo_one (by fun_prop) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · have hinter : {x : ℝ | t ≤ (f + g) x} ∩ Set.Ioc (0 : ℝ) 1 =
              Set.Ioc 0 ((1 - t) / 2) ∪ Set.Icc ((1 + t) / 2) 1 := by
            ext x; simp only [mem_inter_iff, mem_ofPred_eq, FunLike.coe_add,
              Pi.add_apply, BoundedContinuousFunction.coe_ofNormedAddCommGroup, f, g,
              mem_union, mem_Ioc, mem_Icc]
            constructor
            · rintro ⟨htfg, hx⟩
              rcases le_or_gt x (1 / 2) with hhalf | hhalf
              · have hg0 : g₀ x = 0 := by
                  dsimp [g₀]; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
                rw [hg0, add_zero] at htfg
                dsimp [f₀] at htfg
                rcases le_max_iff.mp htfg with ht0 | hmin
                · exact absurd ht0 ht.1.not_ge
                · exact Or.inl ⟨hx.1, by linarith [(le_min_iff.mp hmin).2]⟩
              · have hf0 : f₀ x = 0 := by
                  dsimp [f₀]; rw [max_eq_left (le_trans (min_le_right _ _) (by linarith))]
                rw [hf0, zero_add] at htfg
                dsimp [g₀] at htfg
                rcases le_max_iff.mp htfg with ht0 | hmin
                · exact absurd ht0 ht.1.not_ge
                · exact Or.inr ⟨by linarith [(le_min_iff.mp hmin).2], hx.2⟩
            · rintro (hx | hx)
              · have h1 : t ≤ f₀ x := by
                  dsimp [f₀]; exact le_max_of_le_right (le_min ht.2.le (by linarith))
                exact ⟨by linarith [(hg₀_bounds x).1], ⟨hx.1, by linarith [ht.1]⟩⟩
              · have h2 : t ≤ g₀ x := by
                  dsimp [g₀]; exact le_max_of_le_right (le_min ht.2.le (by linarith))
                exact ⟨by linarith [(hf₀_bounds x).1], ⟨by linarith [ht.1], hx.2⟩⟩
          have hdisj : Disjoint (Set.Ioc (0 : ℝ) ((1 - t) / 2)) (Set.Icc ((1 + t) / 2) 1) :=
            Set.disjoint_left.mpr fun x h₁ h₂ ↦ by linarith [h₁.2, h₂.1, ht.1]
          dsimp only [w, Φ]
          rw [hP_real, hinter, measure_union hdisj measurableSet_Icc, Real.volume_Ioc,
            Real.volume_Icc, sub_zero, ENNReal.toReal_add ENNReal.ofReal_ne_top
              ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by linarith [ht.2]),
            ENNReal.toReal_ofReal (by linarith [ht.2])]
          ring
        · have hset : {x : ℝ | t ≤ (f + g) x} = ∅ := by
            ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact (hfg_bounds x).2.trans_lt ht
          dsimp only [w, Φ]; rw [hset, measureReal_empty]; norm_num
      rw [heq, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ 2) 1]
      norm_num
    have hadd_le := hcoh.map_add_le f g
    rw [hf_val, hg_val, hfg_val] at hadd_le
    norm_num at hadd_le
  exact ⟨inferInstance, hnull, hdist, hnot_cap, hnot_coh⟩

end Coherence

/-- Pointwise evaluation of `shortfallDistortion α (1 - cdf μ x)` above the quantile threshold
`μ.quantile α ≤ x`: it equals `(1 - α)⁻¹ * survivalFun μ x`. -/
theorem shortfallDistortion_one_sub_cdf_of_quantile_le (μ : Measure ℝ)
    {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : μ.quantile α ≤ x) :
    shortfallDistortion α (1 - cdf μ x) = (1 - α)⁻¹ * survivalFun μ x := by
  have hcdf : α ≤ cdf μ x := (μ.quantile_le_iff hα.1 hα.2).mp hx
  rw [shortfallDistortion_of_mem_Icc hα.2 (sub_nonneg.mpr (cdf_le_one μ x))
    (sub_le_sub_left hcdf 1), survivalFun_def, div_eq_inv_mul]

/-- Pointwise evaluation of `shortfallDistortion α (1 - cdf μ x)` strictly below the quantile
threshold `x < μ.quantile α`: it equals `1`. -/
theorem shortfallDistortion_one_sub_cdf_of_lt_quantile (μ : Measure ℝ)
    {α x : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hx : x < μ.quantile α) :
    shortfallDistortion α (1 - cdf μ x) = 1 := by
  have hcdf : cdf μ x < α := (μ.lt_quantile_iff hα.1 hα.2).mp hx
  exact shortfallDistortion_of_le hα.2 (sub_le_sub_left hcdf.le 1)

private lemma setIntegral_shortfallDistortion_Ioc_quantile (μ : Measure ℝ)
    {α a : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ha : a ≤ μ.quantile α) :
    ∫ x in Set.Ioc a (μ.quantile α), shortfallDistortion α (1 - cdf μ x) =
      μ.quantile α - a := by
  rw [integral_Ioc_eq_integral_Ioo]
  have hcongr : ∫ x in Set.Ioo a (μ.quantile α), shortfallDistortion α (1 - cdf μ x) =
      ∫ _ in Set.Ioo a (μ.quantile α), (1 : ℝ) :=
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      shortfallDistortion_one_sub_cdf_of_lt_quantile μ hα hx.2
  rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha), smul_eq_mul, mul_one]

private lemma integrableOn_shortfallDistortion_Ioi_quantile {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x ↦ shortfallDistortion α (1 - cdf μ x)) (Set.Ioi (μ.quantile α)) := by
  have hsurv : IntegrableOn (fun x ↦ (1 - α)⁻¹ * survivalFun μ x) (Set.Ioi (μ.quantile α)) :=
    (integrableOn_survivalFun_Ioi_of_max (hμ.sup (integrable_zero _ _ _))
      (μ.quantile α)).const_mul (1 - α)⁻¹
  exact hsurv.congr_fun (fun x hx ↦
    (shortfallDistortion_one_sub_cdf_of_quantile_le μ hα (mem_Ioi.mp hx).le).symm)
    measurableSet_Ioi

private lemma setIntegral_shortfallDistortion_Ioi_quantile (μ : Measure ℝ)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x in Set.Ioi (μ.quantile α), shortfallDistortion α (1 - cdf μ x) =
      (1 - α)⁻¹ * ∫ x in Set.Ioi (μ.quantile α), survivalFun μ x := by
  rw [← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦
    shortfallDistortion_one_sub_cdf_of_quantile_le μ hα (mem_Ioi.mp hx).le

/-- Tonelli–Rockafellar–Uryasev bridge for the quantile tail survival integral: for any probability
measure `μ` on `ℝ` with `Integrable id μ` and `α ∈ (0, 1)`,
`μ.quantile α + (1 - α)⁻¹ * ∫ x in Ioi (μ.quantile α), survivalFun μ x = expectedShortfall μ α`. -/
theorem quantile_add_inv_mul_setIntegral_survivalFun_eq_expectedShortfall {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    μ.quantile α + (1 - α)⁻¹ * (∫ x in Set.Ioi (μ.quantile α), survivalFun μ x) =
      expectedShortfall μ α := by
  have hmax : Integrable (fun x : ℝ ↦ max x 0) μ := hμ.sup (integrable_zero _ _ _)
  rw [integral_survivalFun_Ioi_eq_setIntegral_sub_of_max hmax (μ.quantile α)]
  have hsub : (∫ x in Set.Ioi (μ.quantile α), (x - μ.quantile α) ∂μ) =
      ∫ x, max (x - μ.quantile α) 0 ∂μ := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    by_cases hx : x ∈ Set.Ioi (μ.quantile α)
    · rw [indicator_of_mem hx]
      exact (max_eq_left (sub_nonneg.mpr (mem_Ioi.mp hx).le)).symm
    · rw [indicator_of_notMem hx]
      exact (max_eq_right (sub_nonpos.mpr (not_lt.mp hx))).symm
  rw [hsub, ← valueAtRisk_apply, ← rockafellarUryasevObj_apply,
    rockafellarUryasevObj_valueAtRisk hμ hα]

/-- **Equation (2.5) (`\label{shortfall}`, nonnegative quantile case)**: when `0 ≤ μ.quantile α`
(in particular whenever `X ≥ 0`), the Choquet integral on `(0, ∞)` with `shortfallDistortion α`
equals `expectedShortfall μ α = (1 - α)⁻¹ * ∫ u in Ioo α 1, μ.quantile u`. -/
theorem setIntegral_shortfallDistortion_Ioi_eq_expectedShortfall {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hq : 0 ≤ μ.quantile α) :
    ∫ x in Set.Ioi (0 : ℝ), shortfallDistortion α (1 - cdf μ x) = expectedShortfall μ α := by
  set q := μ.quantile α
  have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 q ∪ Set.Ioi q := (Ioc_union_Ioi_eq_Ioi hq).symm
  have hdisj : Disjoint (Set.Ioc 0 q) (Set.Ioi q) :=
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂
  have hint₁ : IntegrableOn (fun x ↦ shortfallDistortion α (1 - cdf μ x)) (Set.Ioc 0 q) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun
      (fun x hx ↦ (shortfallDistortion_one_sub_cdf_of_lt_quantile μ hα hx.2).symm)
      measurableSet_Ioo
  have hint₂ := integrableOn_shortfallDistortion_Ioi_quantile hμ hα
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint₁ hint₂,
    setIntegral_shortfallDistortion_Ioc_quantile μ hα hq, sub_zero,
    setIntegral_shortfallDistortion_Ioi_quantile μ hα,
    quantile_add_inv_mul_setIntegral_survivalFun_eq_expectedShortfall hμ hα]

/-- **Equation (2.5) (`\label{shortfall}`, general real loss)**: for any Borel probability measure
`μ` on `ℝ` with `Integrable id μ` and any confidence level `α ∈ (0, 1)`, the Choquet distorted loss
`choquetDistortedLoss (shortfallDistortion α) (cdf μ)` equals `expectedShortfall μ α`. -/
theorem choquetDistortedLoss_shortfallDistortion_eq_expectedShortfall {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hμ : Integrable id μ) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    choquetDistortedLoss (shortfallDistortion α) (cdf μ) = expectedShortfall μ α := by
  set q := μ.quantile α
  rcases le_or_gt 0 q with hq | hq
  · rw [choquetDistortedLoss_def, setIntegral_shortfallDistortion_Ioi_eq_expectedShortfall hμ hα hq]
    have hIic : ∫ x in Set.Iic (0 : ℝ), (shortfallDistortion α (1 - cdf μ x) - 1) = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x (hx : x < 0) ↦ by
        rw [shortfallDistortion_one_sub_cdf_of_lt_quantile μ hα (hx.trans_le hq), sub_self]
    rw [hIic, add_zero]
  · rw [choquetDistortedLoss_def]
    have hmax : Integrable (fun x : ℝ ↦ max x 0) μ := hμ.sup (integrable_zero _ _ _)
    have hsurv_q : IntegrableOn (survivalFun μ) (Set.Ioi q) :=
      integrableOn_survivalFun_Ioi_of_max hmax q
    have hIoi : ∫ x in Set.Ioi (0 : ℝ), shortfallDistortion α (1 - cdf μ x) =
        (1 - α)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), survivalFun μ x := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦
        shortfallDistortion_one_sub_cdf_of_quantile_le μ hα (hq.trans hx).le
    have hunion_Iic : Set.Iic (0 : ℝ) = Set.Iic q ∪ Set.Ioc q 0 := (Iic_union_Ioc_eq_Iic hq.le).symm
    have hdisj_Iic : Disjoint (Set.Iic q) (Set.Ioc q 0) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.not_gt hx₂.1
    have hIic_q_zero : ∀ x ∈ Set.Iio q, shortfallDistortion α (1 - cdf μ x) - 1 = 0 := fun x hx ↦ by
      rw [shortfallDistortion_one_sub_cdf_of_lt_quantile μ hα hx, sub_self]
    have hint_Iic_q :
        IntegrableOn (fun x ↦ shortfallDistortion α (1 - cdf μ x) - 1) (Set.Iic q) := by
      rw [integrableOn_Iic_iff_integrableOn_Iio]
      exact (integrableOn_zero).congr_fun (fun x hx ↦ (hIic_q_zero x hx).symm) measurableSet_Iio
    have hsurv_Ioc : IntegrableOn (survivalFun μ) (Set.Ioc q 0) :=
      hsurv_q.mono_set (Ioc_subset_Ioi_self)
    have hint_Ioc :
        IntegrableOn (fun x ↦ shortfallDistortion α (1 - cdf μ x) - 1) (Set.Ioc q 0) := by
      have h1 : IntegrableOn (fun x ↦ (1 - α)⁻¹ * survivalFun μ x - 1) (Set.Ioc q 0) :=
        (hsurv_Ioc.const_mul (1 - α)⁻¹).sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
      exact h1.congr_fun (fun x hx ↦ by
        rw [shortfallDistortion_one_sub_cdf_of_quantile_le μ hα hx.1.le]) measurableSet_Ioc
    rw [hunion_Iic, setIntegral_union hdisj_Iic measurableSet_Ioc hint_Iic_q hint_Ioc]
    have hint_Iic_q_eq : ∫ x in Set.Iic q, (shortfallDistortion α (1 - cdf μ x) - 1) = 0 := by
      rw [integral_Iic_eq_integral_Iio]
      exact setIntegral_eq_zero_of_forall_eq_zero hIic_q_zero
    have hint_Ioc_eq : ∫ x in Set.Ioc q 0, (shortfallDistortion α (1 - cdf μ x) - 1) =
        ((1 - α)⁻¹ * ∫ x in Set.Ioc q 0, survivalFun μ x) + q := by
      have hcongr : ∫ x in Set.Ioc q 0, (shortfallDistortion α (1 - cdf μ x) - 1) =
          ∫ x in Set.Ioc q 0, ((1 - α)⁻¹ * survivalFun μ x - 1) :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          rw [shortfallDistortion_one_sub_cdf_of_quantile_le μ hα hx.1.le]
      rw [hcongr, integral_sub (hsurv_Ioc.const_mul (1 - α)⁻¹)
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)), integral_const_mul, setIntegral_const,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hq.le), smul_eq_mul,
        mul_one]
      ring
    have hunion_Ioi : Set.Ioi q = Set.Ioc q 0 ∪ Set.Ioi 0 := (Ioc_union_Ioi_eq_Ioi hq.le).symm
    have hdisj_Ioi : Disjoint (Set.Ioc q 0) (Set.Ioi 0) :=
      Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hx₁.2.not_gt hx₂
    have hsurv_split : ∫ x in Set.Ioi q, survivalFun μ x =
        (∫ x in Set.Ioc q 0, survivalFun μ x) + ∫ x in Set.Ioi (0 : ℝ), survivalFun μ x := by
      rw [hunion_Ioi, setIntegral_union hdisj_Ioi measurableSet_Ioi hsurv_Ioc
        (hsurv_q.mono_set (Ioi_subset_Ioi hq.le))]
    rw [hIoi, hint_Iic_q_eq, zero_add, hint_Ioc_eq,
      ← quantile_add_inv_mul_setIntegral_survivalFun_eq_expectedShortfall hμ hα, hsurv_split]
    ring

/-- Random-variable form of equation (2.5): for any `X ∈ L¹(P)` and
`α ∈ (0, 1)`, `choquetExpectation (fun A ↦ shortfallDistortion α (P.real A)) X` equals
`rvExpectedShortfall P α X`. -/
theorem choquetExpectation_shortfallDistortion_eq_rvExpectedShortfall {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : Integrable X P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    choquetExpectation (fun A ↦ shortfallDistortion α (P.real A)) X =
      rvExpectedShortfall P α X := by
  let _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have hid : Integrable id (P.map X) :=
    (integrable_map_measure aestronglyMeasurable_id hX.aemeasurable).mpr hX
  rw [choquetExpectation_comp_measureReal_eq_choquetDistortedLoss P hX.aemeasurable,
    choquetDistortedLoss_shortfallDistortion_eq_expectedShortfall hid hα, rvExpectedShortfall_apply]

/-- `L¹(P)` coherence of Expected Shortfall represented as a Choquet distorted expectation
(`main.tex` lines 133 and 144). -/
theorem isCoherentRiskMeasure_choquetExpectation_shortfallDistortion {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsCoherentRiskMeasure (Lp.const 1 P (1 : ℝ))
      (fun f : Lp ℝ 1 P ↦
        choquetExpectation (fun A ↦ shortfallDistortion α (P.real A)) f) := by
  have heq : (fun f : Lp ℝ 1 P ↦
      choquetExpectation (fun A ↦ shortfallDistortion α (P.real A)) f) =
      l1ExpectedShortfall P α := by
    ext f
    exact (choquetExpectation_shortfallDistortion_eq_rvExpectedShortfall
      (L1.integrable_coeFn f) hα).trans (l1ExpectedShortfall_apply P α f).symm
  rw [heq]
  exact isCoherentRiskMeasure_l1ExpectedShortfall hα

/-- Functional CDF form of equation (2.5): for any `[IsCdf F]` whose
Lebesgue–Stieltjes law has integrable identity (`Integrable id hF.toStieltjesFunction.measure`)
and any `α ∈ (0, 1)`, `choquetDistortedLoss (shortfallDistortion α) F` equals
`(1 - α)⁻¹ * ∫ t in Set.Ioo α 1, genInvCdf F t`. -/
theorem choquetDistortedLoss_shortfallDistortion_eq_inv_mul_setIntegral_genInvCdf
    {F : ℝ → ℝ} (hF : IsCdf F) (hFint : Integrable id hF.toStieltjesFunction.measure)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    choquetDistortedLoss (shortfallDistortion α) F =
      (1 - α)⁻¹ * ∫ t in Set.Ioo α 1, genInvCdf F t := by
  let _ : IsProbabilityMeasure hF.toStieltjesFunction.measure :=
    hF.isProbabilityMeasure_measure
  have h := choquetDistortedLoss_shortfallDistortion_eq_expectedShortfall hFint hα
  rw [hF.cdf_measure] at h
  rw [h, expectedShortfall_apply]
  simp_rw [hF.quantile_measure]

end Section2

end Papers.arxiv_2212_12419
