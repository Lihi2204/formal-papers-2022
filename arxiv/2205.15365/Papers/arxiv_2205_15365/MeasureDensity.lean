module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milan Paštéka, "Metrics on N and the
   distribution of sequences", arXiv:2205.15365, https://arxiv.org/abs/2205.15365. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.SetAlgebra
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Completion
public import Papers.arxiv_2205_15365.AsymptoticDensity
public import Papers.arxiv_2205_15365.Distribution
public import Papers.arxiv_2205_15365.MetricSpaceUD

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Data.Rat.Denumerable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Probability.Cdf

/-!
# Measure Density and Continuous Extension of Sequences

Formalization of Section 3 (lines 369–579) of Milan Paštéka,
*Metrics on $\mathbb{N}$ and the distribution of sequences* (`arXiv:2205.15365v1`), under standard
Lean axioms.

## Main declarations

- `MeasureDensitySpace`, `measureOuterDensity`, `measureDensityMeasurable`, `measureDensity`:
  compact metric space `M` with Borel probability measure `P` and dense embedding `ℕ+ → M`,
  outer measure density $\nu^*(S) = P(\overline{\iota(S)})$, and $\nu^*$-measurable sets.
- `mem_measureDensityMeasurable_iff_measure_inter_eq_zero`,
  `mem_measureDensityMeasurable_iff_isPContinuitySet_closure`,
  `exists_isPContinuitySet_closure_not_mem_measureDensityMeasurable`:
  characterization of $\mathcal{D}_\nu$, repaired Point 12 (labeled `measrpcont`), and
  counterexample.
- `isSetAlgebra_measureDensityMeasurable`, `isDensityOn_measureDensityMeasurable`: Point 11.
- `IsSeqUniformlyContinuous`, `seqExt`: continuous extension $\tilde{v} : M \to \mathbb{R}$ and API.
- `HasWeakMeasureDistFun`, `HasMeasureDistFun`,
  `measureDensityMeasurable_preimage_Iio_of_continuousAt`,
  `hasWeakMeasureDistFun_of_isSeqUniformlyContinuous`,
  `measureOuterDensity_preimage_Iio_eq_measure_seqExt_le_of_continuousAt`:
  Theorem 3 (labeled `pcont0`) and Points 13–14 (labeled `pcont1`–`nucont`).
- `continuous_measureDistFun_iff_continuous_cdf_seqExt`,
  `continuous_measureDistFun_iff_measure_seqExt_eq_zero`,
  `measureReal_seqExt_mem_Ioo_eq_sub`, `map_seqExt_eq_stieltjes`,
  `stieltjes_measure_absolutelyContinuous`,
  `continuous_measureDistFun_comp_of_absolutelyContinuous`:
  Theorems 4–6, Point 15 (labeled `borelset`), and Point 16 (labeled `abscont`).
- `AreMeasureIndependent`, `iIndepFun_seqExt_of_areMeasureIndependent`:
  the measure-independence equation (labeled `nindependence`) and Point 17.

## Source correspondence (`main.tex`, Section 3, lines 369–579)

- Measure density equation (labeled `measuredensity`), Point 11: `measureOuterDensity`,
  `measureDensityMeasurable`, `isSetAlgebra_measureDensityMeasurable`,
  `isDensityOn_measureDensityMeasurable`.
- Point 12 (labeled `measrpcont`): `mem_measureDensityMeasurable_iff_measure_inter_eq_zero`,
  `isPContinuitySet_closure_of_mem_measureDensityMeasurable`,
  `mem_measureDensityMeasurable_iff_isPContinuitySet_closure`,
  `exists_isPContinuitySet_closure_not_mem_measureDensityMeasurable`.
- Extension and outer-density inequalities (labeled `exttorv`–`stvrtanerovnost`): `seqExt`,
  `closure_preimage_Iio_subset`, `measureOuterDensity_preimage_Iio_le`,
  `preimage_Iic_subset_closure_preimage_Iio`, `measure_seqExt_le_le_measureOuterDensity_Iio`,
  `closure_preimage_Ici_subset`, `measureOuterDensity_preimage_Ici_le`,
  `preimage_Ici_subset_closure_preimage_Ioi`, `measure_seqExt_ge_le_measureOuterDensity_Ioi`.
- Theorem 3 (labeled `pcont0`), Points 13–14 (labeled `pcont1`–`nucont`):
  `measureDensityMeasurable_preimage_Iio_of_continuousAt`,
  `hasWeakMeasureDistFun_of_isSeqUniformlyContinuous`,
  `measureOuterDensity_preimage_Iio_eq_measure_seqExt_le_of_continuousAt`.
- Theorems 4–6, Point 15 (labeled `borelset`):
  `continuous_measureDistFun_iff_continuous_cdf_seqExt`,
  `continuous_measureDistFun_iff_measure_seqExt_eq_zero`,
  `measureReal_seqExt_mem_Ioo_eq_sub`, `map_seqExt_eq_stieltjes`,
  `measure_seqExt_preimage_eq_stieltjes`.
- Point 16 (labeled `abscont`): `stieltjes_measure_absolutelyContinuous`,
  `continuous_measureDistFun_comp_of_absolutelyContinuous`.
- Measure-independence equation (labeled `nindependence`), Point 17: `AreMeasureIndependent`,
  `iIndepFun_seqExt_of_areMeasureIndependent`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Topology Uniformity

namespace Papers.arxiv_2205_15365

/-! ### Measure Density on a Compact Metric Space Containing `ℕ+` -/

/-- A compact metric space `M` with a Borel probability measure `P` and a dense embedding of `ℕ+`
into `M` (equivalently, `M` is the completion of `(ℕ+, d)` for a totally bounded metric `d`). -/
structure MeasureDensitySpace (M : Type*) [MetricSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] where
  /-- Borel probability measure on `M`. -/
  P : Measure M
  [isProb : IsProbabilityMeasure P]
  /-- Dense embedding of `ℕ+` into `M`. -/
  emb : ℕ+ → M
  denseRange_emb : DenseRange emb

attribute [local instance] MeasureDensitySpace.isProb

section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- The outer measure density $\nu^*(S) = P(\overline{\iota(S)})$. -/
def measureOuterDensity (X : MeasureDensitySpace M) (S : Set ℕ+) : ℝ :=
  X.P.real (closure (X.emb '' S))

lemma measureOuterDensity_def (X : MeasureDensitySpace M) (S : Set ℕ+) :
    measureOuterDensity X S = X.P.real (closure (X.emb '' S)) := rfl

lemma measureOuterDensity_nonneg (X : MeasureDensitySpace M) (S : Set ℕ+) :
    0 ≤ measureOuterDensity X S := MeasureTheory.measureReal_nonneg

lemma measureOuterDensity_le_one (X : MeasureDensitySpace M) (S : Set ℕ+) :
    measureOuterDensity X S ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans (by simp)

lemma measureOuterDensity_mono (X : MeasureDensitySpace M) {S₁ S₂ : Set ℕ+} (h : S₁ ⊆ S₂) :
    measureOuterDensity X S₁ ≤ measureOuterDensity X S₂ :=
  measureReal_mono (closure_mono (Set.image_mono h))

@[simp] lemma measureOuterDensity_empty (X : MeasureDensitySpace M) :
    measureOuterDensity X ∅ = 0 := by simp [measureOuterDensity_def]

@[simp] lemma measureOuterDensity_univ (X : MeasureDensitySpace M) :
    measureOuterDensity X Set.univ = 1 := by
  rw [measureOuterDensity_def, Set.image_univ, X.denseRange_emb.closure_range]; simp

lemma measureOuterDensity_union_le (X : MeasureDensitySpace M) (S₁ S₂ : Set ℕ+) :
    measureOuterDensity X (S₁ ∪ S₂) ≤
      measureOuterDensity X S₁ + measureOuterDensity X S₂ := by
  rw [measureOuterDensity_def, Set.image_union, closure_union]; exact measureReal_union_le _ _

/-- The system $\mathcal{D}_\nu = \{S \subseteq \mathbb{N}^+ \mid \nu^*(S) + \nu^*(S^c) = 1\}$
of $\nu^*$-measurable sets. -/
def measureDensityMeasurable (X : MeasureDensitySpace M) : Set (Set ℕ+) :=
  {S : Set ℕ+ | measureOuterDensity X S + measureOuterDensity X Sᶜ = 1}

/-- The measure density $\nu(S) = \nu^*(S)$ on $\mathcal{D}_\nu$. -/
def measureDensity (X : MeasureDensitySpace M) (S : Set ℕ+) : ℝ := measureOuterDensity X S

lemma measureDensity_def (X : MeasureDensitySpace M) (S : Set ℕ+) :
    measureDensity X S = measureOuterDensity X S := rfl

lemma mem_measureDensityMeasurable_iff (X : MeasureDensitySpace M) (S : Set ℕ+) :
    S ∈ measureDensityMeasurable X ↔
      measureOuterDensity X S + measureOuterDensity X Sᶜ = 1 := Iff.rfl

/-- A subset `S ⊆ ℕ+` is $\nu^*$-measurable iff $\nu^*(S) + \nu^*(S^c) \le 1$. -/
lemma mem_measureDensityMeasurable_iff_add_le_one (X : MeasureDensitySpace M) (S : Set ℕ+) :
    S ∈ measureDensityMeasurable X ↔
      measureOuterDensity X S + measureOuterDensity X Sᶜ ≤ 1 := by
  refine ⟨le_of_eq, fun hle ↦ le_antisymm hle ?_⟩
  calc (1 : ℝ) = measureOuterDensity X Set.univ := (measureOuterDensity_univ X).symm
    _ = measureOuterDensity X (S ∪ Sᶜ) := by rw [Set.union_compl_self]
    _ ≤ measureOuterDensity X S + measureOuterDensity X Sᶜ :=
      measureOuterDensity_union_le X S Sᶜ

private lemma closure_image_union_compl (X : MeasureDensitySpace M) (S : Set ℕ+) :
    closure (X.emb '' S) ∪ closure (X.emb '' Sᶜ) = Set.univ := by
  rw [← closure_union, ← Set.image_union, Set.union_compl_self, Set.image_univ]
  exact X.denseRange_emb.closure_range

/-- A subset `S ⊆ ℕ+` is $\nu^*$-measurable iff the closures of `X.emb '' S` and
`X.emb '' Sᶜ` intersect in a `P`-null set. -/
theorem mem_measureDensityMeasurable_iff_measure_inter_eq_zero (X : MeasureDensitySpace M)
    (S : Set ℕ+) :
    S ∈ measureDensityMeasurable X ↔
      X.P (closure (X.emb '' S) ∩ closure (X.emb '' Sᶜ)) = 0 := by
  have hinc : X.P.real (closure (X.emb '' S) ∪ closure (X.emb '' Sᶜ)) +
      X.P.real (closure (X.emb '' S) ∩ closure (X.emb '' Sᶜ)) =
      X.P.real (closure (X.emb '' S)) + X.P.real (closure (X.emb '' Sᶜ)) :=
    measureReal_union_add_inter isClosed_closure.measurableSet
  rw [closure_image_union_compl X S, probReal_univ] at hinc
  rw [mem_measureDensityMeasurable_iff, measureOuterDensity_def, measureOuterDensity_def]
  refine ⟨fun hsum ↦ (measureReal_eq_zero_iff).mp (by linarith), fun hzero ↦ ?_⟩
  have hreal : X.P.real (closure (X.emb '' S) ∩ closure (X.emb '' Sᶜ)) = 0 := by
    simp [Measure.real, hzero]
  linarith

private lemma frontier_closure_image_subset (X : MeasureDensitySpace M) (S : Set ℕ+) :
    frontier (closure (X.emb '' S)) ⊆ closure (X.emb '' S) ∩ closure (X.emb '' Sᶜ) := by
  intro y hy
  rw [frontier, closure_closure] at hy
  refine ⟨hy.1, ?_⟩
  by_contra hnot
  have hsub : (closure (X.emb '' Sᶜ))ᶜ ⊆ closure (X.emb '' S) := fun z hz ↦
    (closure_image_union_compl X S ▸ Set.mem_univ z).resolve_right hz
  exact hy.2 (interior_maximal hsub isClosed_closure.isOpen_compl hnot)

/-- Every $\nu^*$-measurable set has a $P$-continuity closure. -/
theorem isPContinuitySet_closure_of_mem_measureDensityMeasurable (X : MeasureDensitySpace M)
    {S : Set ℕ+} (hS : S ∈ measureDensityMeasurable X) :
    IsPContinuitySet X.P (closure (X.emb '' S)) := by
  refine ⟨isClosed_closure.measurableSet, ?_⟩
  rw [mem_measureDensityMeasurable_iff_measure_inter_eq_zero] at hS
  exact measure_mono_null (frontier_closure_image_subset X S) hS

/-- Repaired closure characterization: when
`interior (closure (X.emb '' S)) ∩ closure (X.emb '' Sᶜ)` is `P`-null, `S` is
$\nu^*$-measurable iff `closure (X.emb '' S)` is a $P$-continuity set. -/
theorem mem_measureDensityMeasurable_iff_isPContinuitySet_closure (X : MeasureDensitySpace M)
    {S : Set ℕ+}
    (hdisj : X.P (interior (closure (X.emb '' S)) ∩ closure (X.emb '' Sᶜ)) = 0) :
    S ∈ measureDensityMeasurable X ↔ IsPContinuitySet X.P (closure (X.emb '' S)) := by
  refine ⟨isPContinuitySet_closure_of_mem_measureDensityMeasurable X, fun hpc ↦ ?_⟩
  rw [mem_measureDensityMeasurable_iff_measure_inter_eq_zero]
  have hsub : closure (X.emb '' S) ∩ closure (X.emb '' Sᶜ) ⊆
      (interior (closure (X.emb '' S)) ∩ closure (X.emb '' Sᶜ)) ∪
        frontier (closure (X.emb '' S)) := by
    rintro y ⟨hy1, hy2⟩
    by_cases hint : y ∈ interior (closure (X.emb '' S))
    · exact Or.inl ⟨hint, hy2⟩
    · exact Or.inr ⟨by simpa [closure_closure] using hy1, hint⟩
  exact measure_mono_null hsub (measure_union_null hdisj hpc.2)

/-- Corollary of the repaired closure characterization: if `X.emb ⁻¹' closure (X.emb '' S) = S`,
then `S` is $\nu^*$-measurable iff `closure (X.emb '' S)` is a $P$-continuity set. -/
theorem mem_measureDensityMeasurable_iff_isPContinuitySet_closure_of_preimage_closure
    (X : MeasureDensitySpace M) {S : Set ℕ+} (hpre : X.emb ⁻¹' closure (X.emb '' S) = S) :
    S ∈ measureDensityMeasurable X ↔ IsPContinuitySet X.P (closure (X.emb '' S)) := by
  refine mem_measureDensityMeasurable_iff_isPContinuitySet_closure X ?_
  have hdisj : Disjoint (interior (closure (X.emb '' S))) (X.emb '' Sᶜ) := by
    rw [Set.disjoint_left]
    rintro _ hz ⟨n, hn, rfl⟩
    have hmem : X.emb n ∈ closure (X.emb '' S) := interior_subset hz
    change n ∈ X.emb ⁻¹' closure (X.emb '' S) at hmem
    exact hn (hpre ▸ hmem)
  have hemp : interior (closure (X.emb '' S)) ∩ closure (X.emb '' Sᶜ) = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (hdisj.closure_right isOpen_interior)
  rw [hemp, measure_empty]

private lemma fract_add_sqrt_two_ne_rat (r₁ r₂ : ℚ) :
    Int.fract ((r₁ : ℝ) + Real.sqrt 2) ≠ (r₂ : ℝ) := by
  intro h
  set k := ⌊(r₁ : ℝ) + Real.sqrt 2⌋
  have hrat : Real.sqrt 2 = ((r₂ - r₁ + k : ℚ) : ℝ) := by
    have hf : Int.fract ((r₁ : ℝ) + Real.sqrt 2) = (r₁ : ℝ) + Real.sqrt 2 - k := rfl
    push_cast; linarith
  exact irrational_sqrt_two ⟨r₂ - r₁ + k, hrat.symm⟩

private lemma exists_fract_add_sqrt_two_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) :
    ∃ r : ℚ, 0 < r ∧ r < 1 ∧ Int.fract ((r : ℝ) + Real.sqrt 2) ∈ Set.Ioo a b := by
  obtain ⟨y, hya, hyb⟩ := exists_rat_btwn hab
  set t : ℝ := Int.fract ((y : ℝ) - Real.sqrt 2)
  have ht_pos : 0 < t := lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ by
    obtain ⟨k, hk⟩ := (Int.fract_eq_zero_iff).mp h0.symm
    exact irrational_sqrt_two ⟨y - k, by push_cast; linarith⟩
  set δ : ℝ := min (min t (1 - t)) (min ((y : ℝ) - a) (b - (y : ℝ)))
  have hδ : 0 < δ := lt_min (lt_min ht_pos (sub_pos.mpr (Int.fract_lt_one _)))
    (lt_min (sub_pos.mpr hya) (sub_pos.mpr hyb))
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right t hδ)
  have h1t : δ ≤ 1 - t := (min_le_left _ _).trans (min_le_right _ _)
  have hby : δ ≤ b - (y : ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hval : Int.fract ((r : ℝ) + Real.sqrt 2) = (y : ℝ) + ((r : ℝ) - t) := by
    have ht_def : t = (y : ℝ) - Real.sqrt 2 - ⌊(y : ℝ) - Real.sqrt 2⌋ := rfl
    have hsum : (r : ℝ) + Real.sqrt 2 =
        ((y : ℝ) + ((r : ℝ) - t)) - (⌊(y : ℝ) - Real.sqrt 2⌋ : ℤ) := by linarith
    rw [hsum, Int.fract_sub_intCast, Int.fract_eq_self.mpr ⟨by linarith [ha, hya, hr1],
      by linarith [hb]⟩]
  refine ⟨r, by exact_mod_cast (ht_pos.trans hr1), by exact_mod_cast (by linarith : (r : ℝ) < 1),
    ?_⟩
  rw [hval]
  exact ⟨by linarith [hya, hr1], by linarith⟩

/-- Counterexample showing that the converse of the closure-continuity criterion fails in general:
there exists a `MeasureDensitySpace` on `unitInterval` with an injective dense sequence and a
subset `S ⊆ ℕ+` whose closure is a `P`-continuity set, yet `S ∉ measureDensityMeasurable X`. -/
theorem exists_isPContinuitySet_closure_not_mem_measureDensityMeasurable :
    ∃ (X : MeasureDensitySpace unitInterval) (S : Set ℕ+),
      Function.Injective X.emb ∧
      IsPContinuitySet X.P (closure (X.emb '' S)) ∧
      S ∉ measureDensityMeasurable X := by
  let Q01 := {r : ℚ // 0 < r ∧ r < 1}
  have : Infinite Q01 := Infinite.of_injective
    (fun n : ℕ ↦ ⟨1 / ((n : ℚ) + 2), by positivity, by rw [div_lt_one (by positivity)]; linarith⟩)
    fun m n hmn ↦ by
      have hval := congrArg (fun x : Q01 ↦ (x.1 : ℚ)) hmn
      have hmn' : (m : ℚ) + 2 = (n : ℚ) + 2 := by simpa [one_div] using congrArg Inv.inv hval
      exact_mod_cast (by linarith : (m : ℚ) = n)
  let qEquiv : ℕ ≃ Q01 := (Denumerable.ofEncodableOfInfinite Q01).eqv.symm
  let e : ℕ+ ≃ Q01 ⊕ Q01 :=
    Equiv.pnatEquivNat.trans (Equiv.natSumNatEquivNat.symm.trans (Equiv.sumCongr qEquiv qEquiv))
  let toI : ℕ+ → unitInterval := fun n ↦
    match e n with
    | Sum.inl r => ⟨(r.1 : ℝ), le_of_lt (by exact_mod_cast r.2.1),
        le_of_lt (by exact_mod_cast r.2.2)⟩
    | Sum.inr r => ⟨Int.fract ((r.1 : ℝ) + Real.sqrt 2),
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hinj : Function.Injective toI := by
    intro m n hmn
    apply e.injective
    have hval := congrArg Subtype.val hmn
    cases hm : e m with
    | inl r₁ =>
      cases hn : e n with
      | inl r₂ =>
        simp only [toI, hm, hn] at hval
        exact congrArg Sum.inl (Subtype.ext (by exact_mod_cast hval))
      | inr r₂ =>
        simp only [toI, hm, hn] at hval
        exact absurd hval.symm (fract_add_sqrt_two_ne_rat r₂.1 r₁.1)
    | inr r₁ =>
      cases hn : e n with
      | inl r₂ =>
        simp only [toI, hm, hn] at hval
        exact absurd hval (fract_add_sqrt_two_ne_rat r₁.1 r₂.1)
      | inr r₂ =>
        simp only [toI, hm, hn] at hval
        set d : ℤ := ⌊(r₁.1 : ℝ) + Real.sqrt 2⌋ - ⌊(r₂.1 : ℝ) + Real.sqrt 2⌋
        have hf₁ : Int.fract ((r₁.1 : ℝ) + Real.sqrt 2) =
            (r₁.1 : ℝ) + Real.sqrt 2 - ⌊(r₁.1 : ℝ) + Real.sqrt 2⌋ := rfl
        have hf₂ : Int.fract ((r₂.1 : ℝ) + Real.sqrt 2) =
            (r₂.1 : ℝ) + Real.sqrt 2 - ⌊(r₂.1 : ℝ) + Real.sqrt 2⌋ := rfl
        have hq : r₁.1 - r₂.1 = (d : ℚ) := by
          have : ((r₁.1 - r₂.1 : ℚ) : ℝ) = (d : ℝ) := by
            push_cast [d]; linarith [hf₁, hf₂, hval]
          exact_mod_cast this
        have hlt1 : |(d : ℤ)| < 1 := by
          have : |(r₁.1 - r₂.1 : ℚ)| < 1 := abs_lt.mpr
            ⟨by linarith [r₁.2.1, r₂.2.2], by linarith [r₁.2.2, r₂.2.1]⟩
          exact_mod_cast (hq ▸ this : |(d : ℚ)| < 1)
        rw [abs_lt] at hlt1
        have hd0 : d = 0 := by omega
        rw [hd0, Int.cast_zero, sub_eq_zero] at hq
        exact congrArg Sum.inr (Subtype.ext hq)
  let S : Set ℕ+ := {n | ∃ r, e n = Sum.inl r}
  have hS_dense : Dense (toI '' S) := by
    rw [Metric.dense_iff]
    intro x r hr
    have hlo : max (0 : ℝ) (x.1 - r) < min (1 : ℝ) (x.1 + r) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith [x.2.2, hr]⟩, ⟨by linarith [x.2.1, hr], by linarith⟩⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlo
    let r₀ : Q01 := ⟨q, by exact_mod_cast (le_max_left 0 _).trans_lt hq1,
      by exact_mod_cast hq2.trans_le (min_le_left 1 _)⟩
    let n : ℕ+ := e.symm (Sum.inl r₀)
    refine ⟨toI n, ?_, ⟨n, ⟨r₀, e.apply_symm_apply _⟩, rfl⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hval : (toI n : ℝ) = q := by simp [toI, n, e.apply_symm_apply, r₀]
    rw [hval]
    exact ⟨by linarith [(le_max_right (0 : ℝ) (x.1 - r)).trans_lt hq1],
      by linarith [hq2.trans_le (min_le_right (1 : ℝ) (x.1 + r))]⟩
  have hSc_dense : Dense (toI '' Sᶜ) := by
    rw [Metric.dense_iff]
    intro x r hr
    have hab : max (0 : ℝ) (x.1 - r) < min (1 : ℝ) (x.1 + r) := by
      simp only [lt_min_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith [x.2.2, hr]⟩, ⟨by linarith [x.2.1, hr], by linarith⟩⟩
    obtain ⟨q, hq0, hq1, hmem⟩ :=
      exists_fract_add_sqrt_two_mem_Ioo (le_max_left _ _) hab (min_le_left _ _)
    let r₀ : Q01 := ⟨q, hq0, hq1⟩
    let n : ℕ+ := e.symm (Sum.inr r₀)
    have hn_mem : n ∈ Sᶜ := fun ⟨_, hr'⟩ ↦ by cases hr'.symm.trans (e.apply_symm_apply (Sum.inr r₀))
    refine ⟨toI n, ?_, ⟨n, hn_mem, rfl⟩⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    have hval : (toI n : ℝ) = Int.fract ((q : ℝ) + Real.sqrt 2) := by
      simp [toI, n, e.apply_symm_apply, r₀]
    rw [hval]
    exact ⟨by linarith [hmem.1, le_max_right (0 : ℝ) (x.1 - r)],
      by linarith [hmem.2, min_le_right (1 : ℝ) (x.1 + r)]⟩
  let P : Measure unitInterval := Measure.comap Subtype.val volume
  have : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    have hm := MeasurableEmbedding.subtype_coe (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    rw [hm.comap_apply, Set.image_univ, Subtype.range_coe_subtype]
    change volume (Set.Icc (0 : ℝ) 1) = 1
    simp
  let X : MeasureDensitySpace unitInterval := {
    P := P
    emb := toI
    denseRange_emb := hS_dense.mono (Set.image_subset_range _ _) }
  refine ⟨X, S, hinj, ?_, ?_⟩
  · change IsPContinuitySet X.P (closure (toI '' S))
    rw [hS_dense.closure_eq]
    exact ⟨MeasurableSet.univ, by simp [frontier_univ]⟩
  · rw [mem_measureDensityMeasurable_iff, measureOuterDensity_def, measureOuterDensity_def]
    change X.P.real (closure (toI '' S)) + X.P.real (closure (toI '' Sᶜ)) ≠ 1
    rw [hS_dense.closure_eq, hSc_dense.closure_eq, probReal_univ]
    norm_num

/-! ### Algebra and Density Properties -/

/-- The collection $\mathcal{D}_\nu$ of $\nu^*$-measurable subsets of `ℕ+` is an algebra of sets. -/
theorem isSetAlgebra_measureDensityMeasurable (X : MeasureDensitySpace M) :
    IsSetAlgebra (measureDensityMeasurable X) where
  empty_mem := by
    rw [mem_measureDensityMeasurable_iff_measure_inter_eq_zero, Set.image_empty, closure_empty,
      Set.empty_inter, measure_empty]
  compl_mem := by
    intro S hS
    rw [mem_measureDensityMeasurable_iff_measure_inter_eq_zero] at hS ⊢
    rwa [compl_compl, inter_comm]
  union_mem := by
    intro A B hA hB
    rw [mem_measureDensityMeasurable_iff_measure_inter_eq_zero] at hA hB ⊢
    have hsub : closure (X.emb '' (A ∪ B)) ∩ closure (X.emb '' (A ∪ B)ᶜ) ⊆
        (closure (X.emb '' A) ∩ closure (X.emb '' Aᶜ)) ∪
          (closure (X.emb '' B) ∩ closure (X.emb '' Bᶜ)) := by
      rw [Set.image_union, closure_union]
      intro y ⟨hy1, hy2⟩
      exact hy1.elim
        (fun hyA ↦ Or.inl ⟨hyA,
          closure_mono (Set.image_mono (Set.compl_subset_compl.mpr Set.subset_union_left)) hy2⟩)
        (fun hyB ↦ Or.inr ⟨hyB,
          closure_mono (Set.image_mono (Set.compl_subset_compl.mpr Set.subset_union_right)) hy2⟩)
    exact measure_mono_null hsub (measure_union_null hA hB)

/-- The collection $\mathcal{D}_\nu$ is a q-algebra. -/
theorem isQAlgebra_measureDensityMeasurable (X : MeasureDensitySpace M) :
    IsQAlgebra (measureDensityMeasurable X) where
  univ_mem := (isSetAlgebra_measureDensityMeasurable X).univ_mem
  compl_mem := (isSetAlgebra_measureDensityMeasurable X).compl_mem
  union_mem_of_disjoint := fun _ _ h₁ h₂ _ ↦
    (isSetAlgebra_measureDensityMeasurable X).union_mem h₁ h₂

/-- `measureDensity X` is a density on `measureDensityMeasurable X`. -/
theorem isDensityOn_measureDensityMeasurable (X : MeasureDensitySpace M) :
    IsDensityOn (measureDensityMeasurable X) (measureDensity X) where
  isQAlgebra := isQAlgebra_measureDensityMeasurable X
  apply_univ := measureOuterDensity_univ X
  apply_nonneg _ _ := measureOuterDensity_nonneg X _
  apply_union_of_disjoint := by
    intro S₁ S₂ h₁ h₂ hdisj
    rw [measureDensity_def, measureOuterDensity_def, Set.image_union, closure_union,
      measureDensity_def, measureOuterDensity_def, measureDensity_def, measureOuterDensity_def]
    have hinc : X.P.real (closure (X.emb '' S₁) ∪ closure (X.emb '' S₂)) +
        X.P.real (closure (X.emb '' S₁) ∩ closure (X.emb '' S₂)) =
        X.P.real (closure (X.emb '' S₁)) + X.P.real (closure (X.emb '' S₂)) :=
      measureReal_union_add_inter isClosed_closure.measurableSet
    have hsub : closure (X.emb '' S₁) ∩ closure (X.emb '' S₂) ⊆
        closure (X.emb '' S₁) ∩ closure (X.emb '' S₁ᶜ) :=
      inter_subset_inter_right _ (closure_mono (Set.image_mono (Set.disjoint_right.mp hdisj)))
    rw [mem_measureDensityMeasurable_iff_measure_inter_eq_zero] at h₁
    have hinter0 : X.P.real (closure (X.emb '' S₁) ∩ closure (X.emb '' S₂)) = 0 := by
      simp [Measure.real, measure_mono_null hsub h₁]
    linarith
  mem_iff_approx := by
    intro S
    refine ⟨fun hS ε hε ↦ ⟨S, hS, S, hS, Subset.rfl, Subset.rfl, by simpa using hε⟩,
      fun happrox ↦ ?_⟩
    rw [mem_measureDensityMeasurable_iff_add_le_one]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨S₁, hS₁, S₂, hS₂, hsub₁, hsub₂, hdiff⟩ := happrox ε hε
    have h1 : measureOuterDensity X S ≤ measureDensity X S₂ := measureOuterDensity_mono X hsub₂
    have h2 : measureOuterDensity X Sᶜ ≤ measureOuterDensity X S₁ᶜ :=
      measureOuterDensity_mono X (Set.compl_subset_compl.mpr hsub₁)
    have hS₁c : measureOuterDensity X S₁ᶜ = 1 - measureDensity X S₁ := by
      have hsum : measureOuterDensity X S₁ + measureOuterDensity X S₁ᶜ = 1 := hS₁
      linarith [measureDensity_def X S₁]
    linarith

@[simp]
lemma measureDensity_empty (X : MeasureDensitySpace M) : measureDensity X ∅ = 0 :=
  measureOuterDensity_empty X

@[simp]
lemma measureDensity_univ (X : MeasureDensitySpace M) : measureDensity X Set.univ = 1 :=
  measureOuterDensity_univ X

lemma measureDensity_nonneg (X : MeasureDensitySpace M) (S : Set ℕ+) :
    0 ≤ measureDensity X S := measureOuterDensity_nonneg X S

lemma measureDensity_le_one (X : MeasureDensitySpace M) (S : Set ℕ+) :
    measureDensity X S ≤ 1 := measureOuterDensity_le_one X S

lemma measureDensity_mono (X : MeasureDensitySpace M) {S₁ S₂ : Set ℕ+} (h : S₁ ⊆ S₂) :
    measureDensity X S₁ ≤ measureDensity X S₂ := measureOuterDensity_mono X h

lemma measureDensity_compl (X : MeasureDensitySpace M) {S : Set ℕ+}
    (hS : S ∈ measureDensityMeasurable X) :
    measureDensity X Sᶜ = 1 - measureDensity X S := by
  have hsum : measureOuterDensity X S + measureOuterDensity X Sᶜ = 1 := hS
  rw [measureDensity_def, measureDensity_def]; linarith

lemma measureDensity_sdiff_of_subset (X : MeasureDensitySpace M) {A B : Set ℕ+}
    (hA : A ∈ measureDensityMeasurable X) (hB : B ∈ measureDensityMeasurable X) (hAB : A ⊆ B) :
    measureDensity X (B \ A) = measureDensity X B - measureDensity X A := by
  have hmem := (isSetAlgebra_measureDensityMeasurable X).sdiff_mem hB hA
  have hdisj : Disjoint A (B \ A) := Set.disjoint_left.mpr fun _ hx hxs ↦ hxs.2 hx
  have hadd := (isDensityOn_measureDensityMeasurable X).apply_union_of_disjoint hA hmem hdisj
  rw [Set.union_sdiff_cancel hAB] at hadd
  linarith

lemma measureDensityMeasurable_iInter (X : MeasureDensitySpace M) {k : ℕ}
    {S : Fin k → Set ℕ+} (hS : ∀ i, S i ∈ measureDensityMeasurable X) :
    (⋂ i, S i) ∈ measureDensityMeasurable X := by
  simpa using (isSetAlgebra_measureDensityMeasurable X).biInter_mem Finset.univ (fun i _ ↦ hS i)

lemma measureDensity_biUnion_of_pairwiseDisjoint (X : MeasureDensitySpace M) {ι : Type*}
    (J : Finset ι) {S : ι → Set ℕ+} (hS : ∀ i ∈ J, S i ∈ measureDensityMeasurable X)
    (hdisj : (J : Set ι).PairwiseDisjoint S) :
    (⋃ i ∈ J, S i) ∈ measureDensityMeasurable X ∧
      measureDensity X (⋃ i ∈ J, S i) = ∑ i ∈ J, measureDensity X (S i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [(isSetAlgebra_measureDensityMeasurable X).empty_mem]
  | @insert i J hiJ ih =>
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert] at hdisj
    have ih' := ih (fun j hj ↦ hS j (Finset.mem_insert_of_mem hj)) hdisj.1
    have hi_mem := hS i (Finset.mem_insert_self i J)
    have hdisj_i : Disjoint (S i) (⋃ j ∈ J, S j) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hdisj.2 j hj fun heq ↦ hiJ (heq ▸ hj)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hiJ]
    exact ⟨(isSetAlgebra_measureDensityMeasurable X).union_mem hi_mem ih'.1, by
      rw [(isDensityOn_measureDensityMeasurable X).apply_union_of_disjoint hi_mem ih'.1 hdisj_i,
        ih'.2]⟩

end

/-! ### Uniformly Continuous Sequences and Their Continuous Extensions -/

/-- A real sequence `v : ℕ+ → ℝ` is uniformly continuous with respect to the metric pulled back
along `emb : ℕ+ → M` if `dist (emb m) (emb n) < δ` forces `|v m - v n| < ε`. -/
def IsSeqUniformlyContinuous {M : Type*} [PseudoMetricSpace M] (emb : ℕ+ → M)
    (v : ℕ+ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ m n : ℕ+, dist (emb m) (emb n) < δ → |v m - v n| < ε

section

variable {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- Continuous extension $\tilde{v} : M \to \mathbb{R}$ of a sequence `v : ℕ+ → ℝ` along
`X.denseRange_emb` via `Dense.extend`. -/
def seqExt (X : MeasureDensitySpace M) (v : ℕ+ → ℝ) : M → ℝ :=
  Dense.extend X.denseRange_emb fun y : Set.range X.emb ↦ v y.2.choose

private lemma seqExt_fun_eq_of_emb_eq (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) (y : Set.range X.emb) {m : ℕ+}
    (hm : X.emb m = y.1) : v y.2.choose = v m := by
  have hdist : dist (X.emb y.2.choose) (X.emb m) = 0 := by
    rw [y.2.choose_spec.trans hm.symm, dist_self]
  by_contra hne
  obtain ⟨δ, hδ, h⟩ := hv (|v y.2.choose - v m|) (abs_pos.mpr (sub_ne_zero.mpr hne))
  exact absurd (h _ _ (by rwa [hdist])) (lt_irrefl _)

private lemma uniformContinuous_range_fun (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) :
    UniformContinuous (fun y : Set.range X.emb ↦ v y.2.choose) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hv ε hε
  refine ⟨δ, hδ, fun y₁ y₂ hy ↦ ?_⟩
  have hd : dist (X.emb y₁.2.choose) (X.emb y₂.2.choose) < δ := by
    rwa [y₁.2.choose_spec, y₂.2.choose_spec]
  exact Real.dist_eq _ _ ▸ h _ _ hd

/-- The extension `seqExt X v` agrees with `v` on `X.emb`. -/
theorem seqExt_apply_emb (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) (n : ℕ+) :
    seqExt X v (X.emb n) = v n := by
  let y : Set.range X.emb := ⟨X.emb n, ⟨n, rfl⟩⟩
  change Dense.extend X.denseRange_emb (fun z : Set.range X.emb ↦ v z.2.choose) y.1 = v n
  rw [Dense.extend_of_ind X.denseRange_emb (uniformContinuous_range_fun X hv) y]
  exact seqExt_fun_eq_of_emb_eq X hv y rfl

/-- The extension `seqExt X v` is uniformly continuous on `M`. -/
theorem uniformContinuous_seqExt (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) :
    UniformContinuous (seqExt X v) :=
  Dense.uniformContinuous_extend X.denseRange_emb (uniformContinuous_range_fun X hv)

/-- The extension `seqExt X v` is continuous on `M`. -/
theorem continuous_seqExt (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) :
    Continuous (seqExt X v) :=
  (uniformContinuous_seqExt X hv).continuous

/-- The extension `seqExt X v` is Borel measurable on `M`. -/
theorem measurable_seqExt (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) :
    Measurable (seqExt X v) :=
  (continuous_seqExt X hv).measurable

/-- Any continuous function `g : M → ℝ` satisfying `g (X.emb n) = v n` for all `n` coincides with
`seqExt X v`. -/
theorem seqExt_eq_of_continuous (X : MeasureDensitySpace M) {v : ℕ+ → ℝ} {g : M → ℝ}
    (hg : Continuous g) (hvg : ∀ n : ℕ+, g (X.emb n) = v n) :
    seqExt X v = g :=
  Dense.extend_unique X.denseRange_emb (fun y ↦ by
    have hy := hvg y.2.choose
    rwa [y.2.choose_spec] at hy) hg

/-- Any sequence `v` of the form `n ↦ g (X.emb n)` with `g : M → ℝ` continuous on compact `M` is
uniformly continuous along `X.emb`. -/
theorem isSeqUniformlyContinuous_of_continuous (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    {g : M → ℝ} (hg : Continuous g) (hvg : ∀ n : ℕ+, g (X.emb n) = v n) :
    IsSeqUniformlyContinuous X.emb v := by
  have huc := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg)
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := huc ε hε
  refine ⟨δ, hδ, fun m n hmn ↦ ?_⟩
  rw [← hvg m, ← hvg n]
  exact Real.dist_eq _ _ ▸ h hmn

/-- Every sequence uniformly continuous along `X.emb` has bounded range. -/
theorem bddRange_of_isSeqUniformlyContinuous (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) :
    BddBelow (Set.range v) ∧ BddAbove (Set.range v) := by
  have hcomp : IsCompact (Set.range (seqExt X v)) := by
    simpa only [Set.image_univ] using isCompact_univ.image (continuous_seqExt X hv)
  have hsub : Set.range v ⊆ Set.range (seqExt X v) := by
    rintro _ ⟨n, rfl⟩; exact ⟨X.emb n, seqExt_apply_emb X hv n⟩
  exact ⟨hcomp.bddBelow.mono hsub, hcomp.bddAbove.mono hsub⟩

/-- If `v n ∈ [a, b]` for all `n` and `v` is uniformly continuous along `X.emb`, then
`seqExt X v y ∈ [a, b]` for all `y : M`. -/
theorem seqExt_mem_Icc (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {a b : ℝ} (hab : ∀ n, v n ∈ Set.Icc a b) (y : M) :
    seqExt X v y ∈ Set.Icc a b := by
  have hsub : closure (Set.range X.emb) ⊆ (seqExt X v) ⁻¹' Set.Icc a b :=
    closure_minimal (fun _ ⟨n, hn⟩ ↦ by
      rw [← hn, Set.mem_preimage, seqExt_apply_emb X hv n]; exact hab n)
      (isClosed_Icc.preimage (continuous_seqExt X hv))
  rw [X.denseRange_emb.closure_range] at hsub
  exact hsub (Set.mem_univ y)

theorem isSeqUniformlyContinuous_add (X : MeasureDensitySpace M) {u v : ℕ+ → ℝ}
    (hu : IsSeqUniformlyContinuous X.emb u) (hv : IsSeqUniformlyContinuous X.emb v) :
    IsSeqUniformlyContinuous X.emb (fun n ↦ u n + v n) :=
  isSeqUniformlyContinuous_of_continuous X (g := fun x ↦ seqExt X u x + seqExt X v x)
    ((continuous_seqExt X hu).add (continuous_seqExt X hv)) fun n ↦ by
      rw [seqExt_apply_emb X hu n, seqExt_apply_emb X hv n]

theorem seqExt_add (X : MeasureDensitySpace M) {u v : ℕ+ → ℝ}
    (hu : IsSeqUniformlyContinuous X.emb u) (hv : IsSeqUniformlyContinuous X.emb v) :
    seqExt X (fun n ↦ u n + v n) = fun x ↦ seqExt X u x + seqExt X v x :=
  seqExt_eq_of_continuous X ((continuous_seqExt X hu).add (continuous_seqExt X hv)) fun n ↦ by
    rw [seqExt_apply_emb X hu n, seqExt_apply_emb X hv n]

theorem isSeqUniformlyContinuous_sub (X : MeasureDensitySpace M) {u v : ℕ+ → ℝ}
    (hu : IsSeqUniformlyContinuous X.emb u) (hv : IsSeqUniformlyContinuous X.emb v) :
    IsSeqUniformlyContinuous X.emb (fun n ↦ u n - v n) :=
  isSeqUniformlyContinuous_of_continuous X (g := fun x ↦ seqExt X u x - seqExt X v x)
    ((continuous_seqExt X hu).sub (continuous_seqExt X hv)) fun n ↦ by
      rw [seqExt_apply_emb X hu n, seqExt_apply_emb X hv n]

theorem seqExt_sub (X : MeasureDensitySpace M) {u v : ℕ+ → ℝ}
    (hu : IsSeqUniformlyContinuous X.emb u) (hv : IsSeqUniformlyContinuous X.emb v) :
    seqExt X (fun n ↦ u n - v n) = fun x ↦ seqExt X u x - seqExt X v x :=
  seqExt_eq_of_continuous X ((continuous_seqExt X hu).sub (continuous_seqExt X hv)) fun n ↦ by
    rw [seqExt_apply_emb X hu n, seqExt_apply_emb X hv n]

theorem isSeqUniformlyContinuous_const_mul (X : MeasureDensitySpace M) (c : ℝ) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) :
    IsSeqUniformlyContinuous X.emb (fun n ↦ c * v n) :=
  isSeqUniformlyContinuous_of_continuous X (g := fun x ↦ c * seqExt X v x)
    (continuous_const.mul (continuous_seqExt X hv)) fun n ↦ by rw [seqExt_apply_emb X hv n]

theorem seqExt_const_mul (X : MeasureDensitySpace M) (c : ℝ) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) :
    seqExt X (fun n ↦ c * v n) = fun x ↦ c * seqExt X v x :=
  seqExt_eq_of_continuous X (continuous_const.mul (continuous_seqExt X hv)) fun n ↦ by
    rw [seqExt_apply_emb X hv n]

theorem isSeqUniformlyContinuous_mul (X : MeasureDensitySpace M) {u v : ℕ+ → ℝ}
    (hu : IsSeqUniformlyContinuous X.emb u) (hv : IsSeqUniformlyContinuous X.emb v) :
    IsSeqUniformlyContinuous X.emb (fun n ↦ u n * v n) :=
  isSeqUniformlyContinuous_of_continuous X (g := fun x ↦ seqExt X u x * seqExt X v x)
    ((continuous_seqExt X hu).mul (continuous_seqExt X hv)) fun n ↦ by
      rw [seqExt_apply_emb X hu n, seqExt_apply_emb X hv n]

theorem seqExt_mul (X : MeasureDensitySpace M) {u v : ℕ+ → ℝ}
    (hu : IsSeqUniformlyContinuous X.emb u) (hv : IsSeqUniformlyContinuous X.emb v) :
    seqExt X (fun n ↦ u n * v n) = fun x ↦ seqExt X u x * seqExt X v x :=
  seqExt_eq_of_continuous X ((continuous_seqExt X hu).mul (continuous_seqExt X hv)) fun n ↦ by
    rw [seqExt_apply_emb X hu n, seqExt_apply_emb X hv n]

theorem isSeqUniformlyContinuous_comp (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {f : ℝ → ℝ} (hf : Continuous f) :
    IsSeqUniformlyContinuous X.emb (fun n ↦ f (v n)) :=
  isSeqUniformlyContinuous_of_continuous X (g := fun x ↦ f (seqExt X v x))
    (hf.comp (continuous_seqExt X hv)) fun n ↦ by rw [seqExt_apply_emb X hv n]

theorem seqExt_comp (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {f : ℝ → ℝ} (hf : Continuous f) :
    seqExt X (fun n ↦ f (v n)) = fun x ↦ f (seqExt X v x) :=
  seqExt_eq_of_continuous X (hf.comp (continuous_seqExt X hv)) fun n ↦ by
    rw [seqExt_apply_emb X hv n]

/-! ### Closure Inclusions and Outer Density Inequalities -/

theorem closure_preimage_Iio_subset (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) (x : ℝ) :
    closure (X.emb '' (v ⁻¹' Set.Iio x)) ⊆ seqExt X v ⁻¹' Set.Iic x := by
  refine closure_minimal ?_ (isClosed_Iic.preimage (continuous_seqExt X hv))
  rintro _ ⟨n, hn, rfl⟩
  rw [Set.mem_preimage, Set.mem_Iic, seqExt_apply_emb X hv n]
  exact hn.le

theorem measureOuterDensity_preimage_Iio_le (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) (x : ℝ) :
    measureOuterDensity X (v ⁻¹' Set.Iio x) ≤ X.P.real (seqExt X v ⁻¹' Set.Iic x) :=
  measureReal_mono (closure_preimage_Iio_subset X hv x)

theorem preimage_Iic_subset_closure_preimage_Iio (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {x x' : ℝ} (hxx' : x < x') :
    seqExt X v ⁻¹' Set.Iic x ⊆ closure (X.emb '' (v ⁻¹' Set.Iio x')) := by
  intro y hy
  rw [mem_closure_iff]
  intro U hU hyU
  have hV : IsOpen (U ∩ seqExt X v ⁻¹' Set.Iio x') :=
    hU.inter (isOpen_Iio.preimage (continuous_seqExt X hv))
  obtain ⟨_, ⟨hzU, hzlt⟩, n, rfl⟩ :=
    X.denseRange_emb.inter_open_nonempty _ hV ⟨y, hyU, hy.trans_lt hxx'⟩
  refine ⟨X.emb n, hzU, n, ?_, rfl⟩
  rw [Set.mem_preimage, Set.mem_Iio, ← seqExt_apply_emb X hv n]
  exact hzlt

theorem measure_seqExt_le_le_measureOuterDensity_Iio (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {x x' : ℝ} (hxx' : x < x') :
    X.P.real (seqExt X v ⁻¹' Set.Iic x) ≤ measureOuterDensity X (v ⁻¹' Set.Iio x') :=
  measureReal_mono (preimage_Iic_subset_closure_preimage_Iio X hv hxx')

theorem closure_preimage_Ici_subset (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) (x : ℝ) :
    closure (X.emb '' (v ⁻¹' Set.Ici x)) ⊆ seqExt X v ⁻¹' Set.Ici x := by
  refine closure_minimal ?_ (isClosed_Ici.preimage (continuous_seqExt X hv))
  rintro _ ⟨n, hn, rfl⟩
  rw [Set.mem_preimage, Set.mem_Ici, seqExt_apply_emb X hv n]
  exact hn

theorem measureOuterDensity_preimage_Ici_le (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) (x : ℝ) :
    measureOuterDensity X (v ⁻¹' Set.Ici x) ≤ X.P.real (seqExt X v ⁻¹' Set.Ici x) :=
  measureReal_mono (closure_preimage_Ici_subset X hv x)

theorem preimage_Ici_subset_closure_preimage_Ioi (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {x'' x : ℝ} (hxx : x'' < x) :
    seqExt X v ⁻¹' Set.Ici x ⊆ closure (X.emb '' (v ⁻¹' Set.Ioi x'')) := by
  intro y hy
  rw [mem_closure_iff]
  intro U hU hyU
  have hV : IsOpen (U ∩ seqExt X v ⁻¹' Set.Ioi x'') :=
    hU.inter (isOpen_Ioi.preimage (continuous_seqExt X hv))
  obtain ⟨_, ⟨hzU, hzgt⟩, n, rfl⟩ :=
    X.denseRange_emb.inter_open_nonempty _ hV ⟨y, hyU, hxx.trans_le hy⟩
  refine ⟨X.emb n, hzU, n, ?_, rfl⟩
  rw [Set.mem_preimage, Set.mem_Ioi, ← seqExt_apply_emb X hv n]
  exact hzgt

theorem measure_seqExt_ge_le_measureOuterDensity_Ioi (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {x'' x : ℝ} (hxx : x'' < x) :
    X.P.real (seqExt X v ⁻¹' Set.Ici x) ≤ measureOuterDensity X (v ⁻¹' Set.Ioi x'') :=
  measureReal_mono (preimage_Ici_subset_closure_preimage_Ioi X hv hxx)

/-! ### Measure Distribution Functions and Continuity -/

/-- A sequence `v : ℕ+ → ℝ` has weak $\nu$-distribution function `G` if `G` is monotone and at
every continuity point `x` of `G`, `v ⁻¹' Set.Iio x ∈ measureDensityMeasurable X` with measure
density `G x`. -/
def HasWeakMeasureDistFun (X : MeasureDensitySpace M) (v : ℕ+ → ℝ) (G : ℝ → ℝ) : Prop :=
  Monotone G ∧ ∀ x : ℝ, ContinuousAt G x →
    v ⁻¹' Set.Iio x ∈ measureDensityMeasurable X ∧
      measureDensity X (v ⁻¹' Set.Iio x) = G x

/-- A sequence `v : ℕ+ → ℝ` has $\nu$-distribution function `F` if `v ⁻¹' Set.Iio x` is
$\nu^*$-measurable with measure density `F x` for every `x : ℝ`. -/
def HasMeasureDistFun (X : MeasureDensitySpace M) (v : ℕ+ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, v ⁻¹' Set.Iio x ∈ measureDensityMeasurable X ∧
    measureDensity X (v ⁻¹' Set.Iio x) = F x

lemma HasMeasureDistFun.monotone {X : MeasureDensitySpace M} {v : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF : HasMeasureDistFun X v F) : Monotone F := fun x y hxy ↦ by
  rw [← (hF x).2, ← (hF y).2]
  exact measureDensity_mono X fun _ hn ↦ lt_of_lt_of_le hn hxy

lemma HasMeasureDistFun.nonneg {X : MeasureDensitySpace M} {v : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF : HasMeasureDistFun X v F) (x : ℝ) : 0 ≤ F x :=
  (hF x).2 ▸ measureDensity_nonneg X _

lemma HasMeasureDistFun.le_one {X : MeasureDensitySpace M} {v : ℕ+ → ℝ} {F : ℝ → ℝ}
    (hF : HasMeasureDistFun X v F) (x : ℝ) : F x ≤ 1 :=
  (hF x).2 ▸ measureDensity_le_one X _

lemma HasMeasureDistFun.hasWeakMeasureDistFun {X : MeasureDensitySpace M} {v : ℕ+ → ℝ}
    {F : ℝ → ℝ} (hF : HasMeasureDistFun X v F) : HasWeakMeasureDistFun X v F :=
  ⟨hF.monotone, fun x _ ↦ hF x⟩

private lemma measureReal_seqExt_Iic_eq_Iio_of_continuousAt (X : MeasureDensitySpace M)
    {v : ℕ+ → ℝ} (_hv : IsSeqUniformlyContinuous X.emb v) {x : ℝ}
    (hx : ContinuousAt (fun t ↦ X.P.real (seqExt X v ⁻¹' Set.Iio t)) x) :
    X.P.real (seqExt X v ⁻¹' Set.Iic x) = X.P.real (seqExt X v ⁻¹' Set.Iio x) := by
  refine le_antisymm ?_ (measureReal_mono (Set.preimage_mono Set.Iio_subset_Iic_self))
  refine ge_of_tendsto (hx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Set.Ioi x)
  exact measureReal_mono (Set.preimage_mono (fun _ hy ↦ lt_of_le_of_lt hy ht))

/-- At every continuity point `x` of the distribution function `t ↦ X.P.real (seqExt X v ⁻¹' Iio t)`
of `seqExt X v`, the set `v ⁻¹' Set.Iio x` is $\nu^*$-measurable with measure density equal to that
distribution function. -/
theorem measureDensityMeasurable_preimage_Iio_of_continuousAt (X : MeasureDensitySpace M)
    {v : ℕ+ → ℝ} (hv : IsSeqUniformlyContinuous X.emb v) {x : ℝ}
    (hx : ContinuousAt (fun t ↦ X.P.real (seqExt X v ⁻¹' Set.Iio t)) x) :
    v ⁻¹' Set.Iio x ∈ measureDensityMeasurable X ∧
      measureDensity X (v ⁻¹' Set.Iio x) = X.P.real (seqExt X v ⁻¹' Set.Iio x) := by
  set F : ℝ → ℝ := fun t ↦ X.P.real (seqExt X v ⁻¹' Set.Iio t)
  have h1 : measureOuterDensity X (v ⁻¹' Set.Iio x) ≤ F x :=
    (measureOuterDensity_preimage_Iio_le X hv x).trans_eq
      (measureReal_seqExt_Iic_eq_Iio_of_continuousAt X hv hx)
  have h2 : measureOuterDensity X (v ⁻¹' Set.Iio x)ᶜ ≤ 1 - F x := by
    have hcompl_pre : (v ⁻¹' Set.Iio x)ᶜ = v ⁻¹' Set.Ici x := by ext n; simp
    have hset : seqExt X v ⁻¹' Set.Ici x = (seqExt X v ⁻¹' Set.Iio x)ᶜ := by ext y; simp
    rw [hcompl_pre]
    refine (measureOuterDensity_preimage_Ici_le X hv x).trans_eq ?_
    rw [hset, probReal_compl_eq_one_sub ((measurable_seqExt X hv) measurableSet_Iio)]
  have hmem : v ⁻¹' Set.Iio x ∈ measureDensityMeasurable X :=
    (mem_measureDensityMeasurable_iff_add_le_one X _).mpr (by linarith)
  have hsum : measureOuterDensity X (v ⁻¹' Set.Iio x) +
      measureOuterDensity X (v ⁻¹' Set.Iio x)ᶜ = 1 := hmem
  exact ⟨hmem, by rw [measureDensity_def]; linarith⟩

/-- Every sequence uniformly continuous along `X.emb` has a weak $\nu$-distribution function, given
by the distribution function of `seqExt X v`. -/
theorem hasWeakMeasureDistFun_of_isSeqUniformlyContinuous (X : MeasureDensitySpace M)
    {v : ℕ+ → ℝ} (hv : IsSeqUniformlyContinuous X.emb v) :
    HasWeakMeasureDistFun X v (fun x ↦ X.P.real (seqExt X v ⁻¹' Set.Iio x)) :=
  ⟨fun _ _ hxy ↦ measureReal_mono (Set.preimage_mono (Set.Iio_subset_Iio hxy)),
    fun _ hx ↦ measureDensityMeasurable_preimage_Iio_of_continuousAt X hv hx⟩

/-- At every continuity point `x` of `t ↦ measureOuterDensity X (v ⁻¹' Set.Iio t)`, we have
`measureOuterDensity X (v ⁻¹' Set.Iio x) = X.P.real (seqExt X v ⁻¹' Set.Iic x)`. -/
theorem measureOuterDensity_preimage_Iio_eq_measure_seqExt_le_of_continuousAt
    (X : MeasureDensitySpace M) {v : ℕ+ → ℝ} (hv : IsSeqUniformlyContinuous X.emb v) {x : ℝ}
    (hx : ContinuousAt (fun t ↦ measureOuterDensity X (v ⁻¹' Set.Iio t)) x) :
    measureOuterDensity X (v ⁻¹' Set.Iio x) = X.P.real (seqExt X v ⁻¹' Set.Iic x) := by
  refine le_antisymm (measureOuterDensity_preimage_Iio_le X hv x) ?_
  refine ge_of_tendsto (hx.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x))) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Set.Ioi x)
  exact measure_seqExt_le_le_measureOuterDensity_Iio X hv ht

/-- If a uniformly continuous sequence has a continuous $\nu$-distribution function `F`, then `F`
coincides with the distribution function of `seqExt X v`. -/
theorem eq_cdf_seqExt_of_continuous_measureDistFun (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) (x : ℝ) :
    F x = X.P.real (seqExt X v ⁻¹' Set.Iio x) := by
  have hF_eq : (fun t ↦ measureOuterDensity X (v ⁻¹' Set.Iio t)) = F := funext fun t ↦ (hF t).2
  have hAt (t : ℝ) : F t = X.P.real (seqExt X v ⁻¹' Set.Iic t) := by
    rw [← (hF t).2, measureDensity_def]
    exact measureOuterDensity_preimage_Iio_eq_measure_seqExt_le_of_continuousAt X hv
      (hF_eq ▸ hF_cont.continuousAt)
  have hge : F x ≤ X.P.real (seqExt X v ⁻¹' Set.Iio x) := by
    refine le_of_tendsto (hF_cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Iio x))) ?_
    filter_upwards [self_mem_nhdsWithin] with t (htx : t ∈ Set.Iio x)
    rw [hAt t]
    exact measureReal_mono (Set.preimage_mono (fun _ hy ↦ lt_of_le_of_lt hy htx))
  exact le_antisymm hge (hAt x ▸ measureReal_mono (Set.preimage_mono Set.Iio_subset_Iic_self))

/-- A uniformly continuous sequence has a continuous $\nu$-distribution function if and only if the
distribution function of `seqExt X v` is continuous. -/
theorem continuous_measureDistFun_iff_continuous_cdf_seqExt (X : MeasureDensitySpace M)
    {v : ℕ+ → ℝ} (hv : IsSeqUniformlyContinuous X.emb v) :
    Continuous (fun x ↦ X.P.real (seqExt X v ⁻¹' Set.Iio x)) ↔
      ∃ F : ℝ → ℝ, Continuous F ∧ HasMeasureDistFun X v F := by
  constructor
  · intro hcont
    exact ⟨_, hcont, fun x ↦ measureDensityMeasurable_preimage_Iio_of_continuousAt X hv
      hcont.continuousAt⟩
  · rintro ⟨F, hF_cont, hF⟩
    have heq : (fun x ↦ X.P.real (seqExt X v ⁻¹' Set.Iio x)) = F :=
      funext fun x ↦ (eq_cdf_seqExt_of_continuous_measureDistFun X hv hF_cont hF x).symm
    rwa [heq]

/-- A uniformly continuous sequence has a continuous $\nu$-distribution function if and only if the
random variable `seqExt X v` has no atoms. -/
theorem continuous_measureDistFun_iff_measure_seqExt_eq_zero (X : MeasureDensitySpace M)
    {v : ℕ+ → ℝ} (hv : IsSeqUniformlyContinuous X.emb v) :
    (∃ F : ℝ → ℝ, Continuous F ∧ HasMeasureDistFun X v F) ↔
      ∀ x : ℝ, X.P (seqExt X v ⁻¹' {x}) = 0 := by
  rw [← continuous_measureDistFun_iff_continuous_cdf_seqExt X hv]
  constructor
  · intro hcont x
    have hIic := measureReal_seqExt_Iic_eq_Iio_of_continuousAt X hv (hcont.continuousAt (x := x))
    have hsdiff : seqExt X v ⁻¹' {x} =
        seqExt X v ⁻¹' Set.Iic x \ seqExt X v ⁻¹' Set.Iio x := by
      ext y; simp [le_antisymm_iff]
    have hreal : X.P.real (seqExt X v ⁻¹' {x}) = 0 := by
      rw [hsdiff, measureReal_sdiff (Set.preimage_mono Set.Iio_subset_Iic_self)
        ((measurable_seqExt X hv) measurableSet_Iio), hIic, sub_self]
    exact (measureReal_eq_zero_iff).mp hreal
  · intro hzero
    let μ := X.P.map (seqExt X v)
    have : NullSingletonClass μ := ⟨fun x ↦ by
      rw [Measure.map_apply (measurable_seqExt X hv) (measurableSet_singleton x)]
      exact hzero x⟩
    have heq : (fun x ↦ X.P.real (seqExt X v ⁻¹' Set.Iio x)) = ProbabilityTheory.cdf μ := by
      ext x
      rw [ProbabilityTheory.cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic (μ := μ)),
        map_measureReal_apply (measurable_seqExt X hv) measurableSet_Iio]
    rw [heq]
    exact Measure.continuous_cdf_of_noAtoms μ

private lemma measureReal_seqExt_singleton_eq_zero (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) (x : ℝ) :
    X.P.real (seqExt X v ⁻¹' {x}) = 0 := by
  simp [Measure.real, (continuous_measureDistFun_iff_measure_seqExt_eq_zero X hv).mp
    ⟨F, hF_cont, hF⟩ x]

theorem measureReal_seqExt_mem_Ico_eq_sub (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) {a b : ℝ} (hab : a ≤ b) :
    X.P.real (seqExt X v ⁻¹' Set.Ico a b) = F b - F a := by
  have hpre : seqExt X v ⁻¹' Set.Ico a b =
      seqExt X v ⁻¹' Set.Iio b \ seqExt X v ⁻¹' Set.Iio a := by ext y; simp [and_comm]
  rw [hpre, measureReal_sdiff (Set.preimage_mono (Set.Iio_subset_Iio hab))
      ((measurable_seqExt X hv) measurableSet_Iio),
    ← eq_cdf_seqExt_of_continuous_measureDistFun X hv hF_cont hF a,
    ← eq_cdf_seqExt_of_continuous_measureDistFun X hv hF_cont hF b]

theorem measureReal_seqExt_mem_Ioo_eq_sub (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) {a b : ℝ} (hab : a ≤ b) :
    X.P.real (seqExt X v ⁻¹' Set.Ioo a b) = F b - F a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpre : seqExt X v ⁻¹' Set.Ioo a b =
      seqExt X v ⁻¹' Set.Ico a b \ seqExt X v ⁻¹' {a} := by
    ext y; simp only [mem_preimage, mem_Ioo, Set.mem_sdiff, mem_Ico, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1.lt_of_ne' hne, h2⟩⟩
  rw [hpre, measureReal_sdiff_null (measureReal_seqExt_singleton_eq_zero X hv hF_cont hF a),
    measureReal_seqExt_mem_Ico_eq_sub X hv hF_cont hF hab]

theorem measureReal_seqExt_mem_Ioc_eq_sub (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) {a b : ℝ} (hab : a ≤ b) :
    X.P.real (seqExt X v ⁻¹' Set.Ioc a b) = F b - F a := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hpre : seqExt X v ⁻¹' Set.Ioo a b =
      seqExt X v ⁻¹' Set.Ioc a b \ seqExt X v ⁻¹' {b} := by
    ext y; simp only [mem_preimage, mem_Ioo, Set.mem_sdiff, mem_Ioc, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.le⟩, h2.ne⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1, h2.lt_of_ne hne⟩⟩
  rw [← measureReal_seqExt_mem_Ioo_eq_sub X hv hF_cont hF hab, hpre,
    measureReal_sdiff_null (measureReal_seqExt_singleton_eq_zero X hv hF_cont hF b)]

theorem measureReal_seqExt_mem_Icc_eq_sub (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) {a b : ℝ} (hab : a ≤ b) :
    X.P.real (seqExt X v ⁻¹' Set.Icc a b) = F b - F a := by
  have hpre : seqExt X v ⁻¹' Set.Ioc a b =
      seqExt X v ⁻¹' Set.Icc a b \ seqExt X v ⁻¹' {a} := by
    ext y; simp only [mem_preimage, mem_Ioc, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1.le, h2⟩, h1.ne'⟩, fun ⟨⟨h1, h2⟩, hne⟩ ↦ ⟨h1.lt_of_ne' hne, h2⟩⟩
  rw [← measureReal_seqExt_mem_Ioc_eq_sub X hv hF_cont hF hab, hpre,
    measureReal_sdiff_null (measureReal_seqExt_singleton_eq_zero X hv hF_cont hF a)]

/-- The pushforward of `X.P` along `seqExt X v` equals the Stieltjes measure of the continuous
$\nu$-distribution function `F`. -/
theorem map_seqExt_eq_stieltjes (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) :
    X.P.map (seqExt X v) = (toStieltjesFun F hF.monotone hF_cont).measure := by
  refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
  rw [Measure.map_apply (measurable_seqExt X hv) measurableSet_Ioc,
    StieltjesFunction.measure_Ioc, toStieltjesFun_apply, toStieltjesFun_apply,
    ← measureReal_seqExt_mem_Ioc_eq_sub X hv hF_cont hF hab.le,
    Measure.real, ENNReal.ofReal_toReal (measure_ne_top X.P _)]

/-- Pointwise Borel-set form: for every measurable set `S : Set ℝ`,
`X.P (seqExt X v ⁻¹' S) = (toStieltjesFun F hF.monotone hF_cont).measure S`. -/
theorem measure_seqExt_preimage_eq_stieltjes (X : MeasureDensitySpace M) {v : ℕ+ → ℝ}
    (hv : IsSeqUniformlyContinuous X.emb v) {F : ℝ → ℝ} (hF_cont : Continuous F)
    (hF : HasMeasureDistFun X v F) {S : Set ℝ} (hS : MeasurableSet S) :
    X.P (seqExt X v ⁻¹' S) = (toStieltjesFun F hF.monotone hF_cont).measure S := by
  rw [← Measure.map_apply (measurable_seqExt X hv) hS, map_seqExt_eq_stieltjes X hv hF_cont hF]

/-! ### Absolute Continuity and Image Sequences -/

private lemma clamp_uIoc_subset {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    uIoc (max a (min x b)) (max a (min y b)) ⊆ uIoc x y := by
  let clamp : ℝ → ℝ := fun t ↦ max a (min t b)
  change uIoc (clamp x) (clamp y) ⊆ uIoc x y
  have hclamp_mono : Monotone clamp := fun _ _ h ↦ max_le_max_left _ (min_le_min_right _ h)
  wlog hxy : x ≤ y generalizing x y
  · rw [uIoc_comm (clamp x) (clamp y), uIoc_comm x y]; exact this y x (le_of_not_ge hxy)
  rw [uIoc_of_le (hclamp_mono hxy), uIoc_of_le hxy]
  intro z ⟨hz1, hz2⟩
  have haz : a < z := (le_max_left a _).trans_lt hz1
  have hzb : z ≤ b := hz2.trans (max_le hab (min_le_right _ _))
  have hclamp_z : clamp z = z := by simp [clamp, min_eq_left hzb, max_eq_right haz.le]
  refine ⟨?_, ((le_max_iff.mp hz2).resolve_left (not_le_of_gt haz)).trans (min_le_left _ _)⟩
  by_contra hzx
  have hcx := hclamp_mono (le_of_not_gt hzx)
  rw [hclamp_z] at hcx
  exact (hz1.trans_le hcx).false

/-- A function `F : ℝ → ℝ` that is constant on `(-∞, a]` and `[b, ∞)` (`a ≤ b`) is absolutely
continuous on every compact interval if and only if it is absolutely continuous on `[a, b]`. -/
theorem forall_absolutelyContinuousOnInterval_iff_Icc {a b : ℝ} (hab : a ≤ b) {F : ℝ → ℝ}
    (hF_le : ∀ x ≤ a, F x = 0) (hF_ge : ∀ x ≥ b, F x = 1) :
    (∀ c d : ℝ, AbsolutelyContinuousOnInterval F c d) ↔
      AbsolutelyContinuousOnInterval F a b := by
  refine ⟨fun h ↦ h a b, fun hF_ab c d ↦ ?_⟩
  rw [absolutelyContinuousOnInterval_iff] at hF_ab ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hF_ab ε hε
  refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  let clamp : ℝ → ℝ := fun t ↦ max a (min t b)
  have hF_clamp (t : ℝ) : F (clamp t) = F t := by
    rcases le_total t a with hta | hat
    · simp [clamp, max_eq_left ((min_le_left t b).trans hta), hF_le _ hta, hF_le a le_rfl]
    · rcases le_total t b with htb | hbt
      · simp [clamp, min_eq_left htb, max_eq_right hat]
      · simp [clamp, min_eq_right hbt, max_eq_right hab, hF_ge _ hbt, hF_ge b le_rfl]
  have hclamp_mem (t : ℝ) : clamp t ∈ uIcc a b :=
    uIcc_of_le hab ▸ ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  have hclamp_dist (x y : ℝ) : dist (clamp x) (clamp y) ≤ dist x y := by
    have h1 : dist (min x b) (min y b) ≤ dist x y := by
      simpa using (LipschitzWith.id.min (LipschitzWith.const b)).dist_le_mul x y
    have h2 : dist (max a (min x b)) (max a (min y b)) ≤ dist (min x b) (min y b) := by
      simpa using ((LipschitzWith.const a).max LipschitzWith.id).dist_le_mul (min x b) (min y b)
    exact h2.trans h1
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (clamp (E.2 i).1, clamp (E.2 i).2))
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin a b :=
    ⟨fun i _ ↦ ⟨hclamp_mem _, hclamp_mem _⟩, fun i hi j hj hij ↦
      (hE.2 hi hj hij).mono (clamp_uIoc_subset hab _ _) (clamp_uIoc_subset hab _ _)⟩
  have hlen' : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 < δ :=
    lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ hclamp_dist _ _) hlen
  simpa only [E', hF_clamp] using h E' hE' hlen'

/-- If `F : ℝ → ℝ` is monotone, continuous, and absolutely continuous on every compact interval,
then its Stieltjes measure `(toStieltjesFun F hF_mono hF_cont).measure` is absolutely continuous
with respect to Lebesgue measure. -/
theorem stieltjes_measure_absolutelyContinuous {F : ℝ → ℝ}
    (hF_mono : Monotone F) (hF_cont : Continuous F)
    (hF_ac : ∀ a b : ℝ, AbsolutelyContinuousOnInterval F a b) :
    (toStieltjesFun F hF_mono hF_cont).measure ≪ volume := by
  have h_eq : (toStieltjesFun F hF_mono hF_cont).measure =
      volume.withDensity fun t ↦ ENNReal.ofReal (deriv F t) := by
    refine Measure.ext_of_Ioc _ _ fun a b hab ↦ ?_
    rw [StieltjesFunction.measure_Ioc, toStieltjesFun_apply, toStieltjesFun_apply,
      withDensity_apply _ measurableSet_Ioc]
    have hint : IntegrableOn (deriv F) (Set.Ioc a b) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
        (hF_ac a b).intervalIntegrable_deriv
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a b)] deriv F :=
      ae_of_all _ fun _ ↦ hF_mono.deriv_nonneg
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hab.le, (hF_ac a b).integral_deriv_eq_sub]
  rw [h_eq]
  exact withDensity_absolutelyContinuous _ _

private lemma measureDensity_fin_iUnion_Ioc_of_hasMeasureDistFun (X : MeasureDensitySpace M)
    {v : ℕ+ → ℝ} {F : ℝ → ℝ} (hF : HasMeasureDistFun X v F) (hF_cont : Continuous F)
    (J : Finset (ℝ × ℝ)) (hJ : ∀ p ∈ J, p.1 ≤ p.2) :
    v ⁻¹' (⋃ p ∈ J, Set.Ioc p.1 p.2) ∈ measureDensityMeasurable X ∧
      measureDensity X (v ⁻¹' (⋃ p ∈ J, Set.Ioc p.1 p.2)) =
        (toStieltjesFun F hF.monotone hF_cont).measure.real (⋃ p ∈ J, Set.Ioc p.1 p.2) := by
  classical
  let μ := (toStieltjesFun F hF.monotone hF_cont).measure
  have hIic_mem (c : ℝ) :
      v ⁻¹' Set.Iic c ∈ measureDensityMeasurable X ∧ measureDensity X (v ⁻¹' Set.Iic c) = F c := by
    have hdist (δ : ℝ) (hδ : 0 < δ) : dist (c + δ / 2) c < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
    have hmem : v ⁻¹' Set.Iic c ∈ measureDensityMeasurable X := by
      rw [(isDensityOn_measureDensityMeasurable X).mem_iff_approx]
      intro ε hε
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := c)) ε hε
      refine ⟨v ⁻¹' Set.Iio c, (hF c).1, v ⁻¹' Set.Iio (c + δ / 2), (hF (c + δ / 2)).1,
        Set.preimage_mono Set.Iio_subset_Iic_self,
        Set.preimage_mono fun t (ht : t ≤ c) ↦ lt_of_le_of_lt ht (by linarith), ?_⟩
      rw [(hF (c + δ / 2)).2, (hF c).2]
      have hfdist := @hcont (c + δ / 2) (hdist δ hδ)
      rw [Real.dist_eq] at hfdist
      exact (le_abs_self _).trans_lt hfdist
    have hge : F c ≤ measureDensity X (v ⁻¹' Set.Iic c) :=
      (hF c).2 ▸ measureDensity_mono X (Set.preimage_mono Set.Iio_subset_Iic_self)
    have hle : measureDensity X (v ⁻¹' Set.Iic c) ≤ F c := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hF_cont.continuousAt (x := c)) ε hε
      have h1 : measureDensity X (v ⁻¹' Set.Iic c) ≤ F (c + δ / 2) :=
        (hF (c + δ / 2)).2 ▸ measureDensity_mono X (Set.preimage_mono fun t (ht : t ≤ c) ↦
          lt_of_le_of_lt ht (by linarith))
      have hfdist := @hcont (c + δ / 2) (hdist δ hδ)
      rw [Real.dist_eq] at hfdist
      linarith [(le_abs_self (F (c + δ / 2) - F c)).trans hfdist.le]
    exact ⟨hmem, le_antisymm hle hge⟩
  have hIoc_mem {c d : ℝ} (hcd : c ≤ d) :
      v ⁻¹' Set.Ioc c d ∈ measureDensityMeasurable X ∧
        measureDensity X (v ⁻¹' Set.Ioc c d) = μ.real (Set.Ioc c d) := by
    have hpre : v ⁻¹' Set.Ioc c d = v ⁻¹' Set.Iic d \ v ⁻¹' Set.Iic c := by ext n; simp [and_comm]
    rw [hpre]
    refine ⟨(isSetAlgebra_measureDensityMeasurable X).sdiff_mem (hIic_mem d).1 (hIic_mem c).1, ?_⟩
    rw [measureDensity_sdiff_of_subset X (hIic_mem c).1 (hIic_mem d).1
        (Set.preimage_mono (Set.Iic_subset_Iic.mpr hcd)), (hIic_mem d).2, (hIic_mem c).2,
      Measure.real, StieltjesFunction.measure_Ioc, toStieltjesFun_apply, toStieltjesFun_apply,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (hF.monotone hcd))]
  let C : Set (Set ℝ) := {s : Set ℝ | ∃ u w : ℝ, u ≤ w ∧ s = Set.Ioc u w}
  have hC : IsSetSemiring C := IsSetSemiring.Ioc
  let B : Set ℝ := ⋃ p ∈ J, Set.Ioc p.1 p.2
  have hB_sup : B ∈ supClosure C := by
    rw [show B = (J.image (fun p ↦ Set.Ioc p.1 p.2)).sup id by simp [B, Finset.sup_image]]
    refine hC.isSetRing_supClosure.finsetSup_mem fun s hs ↦ ?_
    rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    exact subset_supClosure ⟨p.1, p.2, hJ p hp, rfl⟩
  obtain ⟨P, hP⟩ := hC.mem_supClosure_iff.mp hB_sup
  have hP_eq : ⋃ s ∈ P.parts, s = B := by simpa [Finset.sup_id_set_eq_sUnion] using P.sup_parts
  have hP_pre : v ⁻¹' B = ⋃ s ∈ P.parts, v ⁻¹' s :=
    (congrArg (v ⁻¹' ·) hP_eq.symm).trans (by ext n; simp)
  have hP_meas : ∀ s ∈ P.parts, v ⁻¹' s ∈ measureDensityMeasurable X ∧
      measureDensity X (v ⁻¹' s) = μ.real s := fun s hs ↦ by
    rcases hP hs with ⟨u, w, huw, rfl⟩; exact hIoc_mem huw
  have hdens := measureDensity_biUnion_of_pairwiseDisjoint X P.parts
    (fun s hs ↦ (hP_meas s hs).1)
    (fun s₁ hs₁ s₂ hs₂ hne ↦ (P.supIndep.pairwiseDisjoint hs₁ hs₂ hne).preimage v)
  rw [← hP_pre] at hdens
  refine ⟨hdens.1, hdens.2.trans ?_⟩
  have hμB : μ.real B = ∑ s ∈ P.parts, μ.real s := by
    conv_lhs => rw [← hP_eq]
    refine measureReal_biUnion_finset P.supIndep.pairwiseDisjoint
      (fun s hs ↦ by rcases hP hs with ⟨u, w, _, rfl⟩; exact measurableSet_Ioc)
      (fun s hs ↦ by rcases hP hs with ⟨u, w, _, rfl⟩; exact measure_Ioc_lt_top.ne)
  exact hμB ▸ Finset.sum_congr rfl fun s hs ↦ (hP_meas s hs).2

/-- Image of a sequence with an absolutely continuous $\nu$-distribution function under a
continuous map with Lebesgue-null fibers has a continuous $\nu$-distribution function. -/
theorem continuous_measureDistFun_comp_of_absolutelyContinuous (X : MeasureDensitySpace M)
    {a b : ℝ} (hab : a < b) {v : ℕ+ → ℝ} (hv : ∀ n, v n ∈ Set.Icc a b)
    {F : ℝ → ℝ} (hF : HasMeasureDistFun X v F) (hF_cont : Continuous F)
    (hF_ac : AbsolutelyContinuousOnInterval F a b) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b)) (hf_maps : Set.MapsTo f (Set.Icc a b) (Set.Icc a b))
    (hf_null : ∀ x ∈ Set.Icc a b, volume (Set.Icc a b ∩ f ⁻¹' {x}) = 0) :
    ∃ G : ℝ → ℝ, Continuous G ∧ HasMeasureDistFun X (fun n ↦ f (v n)) G := by
  have hF_mono : Monotone F := hF.monotone
  have hF_le : ∀ x ≤ a, F x = 0 := fun x hx ↦ by
    have hpre : v ⁻¹' Set.Iio x = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun n (hn : v n < x) ↦ (hx.trans (hv n).1).not_gt hn
    rw [← (hF x).2, hpre, measureDensity_empty]
  have hF_ge : ∀ x ≥ b, F x = 1 := fun x hx ↦ by
    rcases lt_or_eq_of_le hx with hbx | rfl
    · have hpre : v ⁻¹' Set.Iio x = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun n ↦ (hv n).2.trans_lt hbx
      rw [← (hF x).2, hpre, measureDensity_univ]
    · refine tendsto_nhds_unique
        (hF_cont.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi b)))
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ∈ Set.Ioi b)
      have hpre : v ⁻¹' Set.Iio t = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun n ↦ (hv n).2.trans_lt ht
      rw [← (hF t).2, hpre, measureDensity_univ]
  have hF_ac_all := (forall_absolutelyContinuousOnInterval_iff_Icc hab.le hF_le hF_ge).mpr hF_ac
  let μ : Measure ℝ := (toStieltjesFun F hF_mono hF_cont).measure
  have hμ_ac : μ ≪ volume := stieltjes_measure_absolutelyContinuous hF_mono hF_cont hF_ac_all
  have hbot : Tendsto (toStieltjesFun F hF_mono hF_cont) atBot (𝓝 0) :=
    tendsto_const_nhds.congr' (eventually_atBot.mpr ⟨a, fun x hx ↦ (hF_le x hx).symm⟩)
  have htop : Tendsto (toStieltjesFun F hF_mono hF_cont) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨b, fun x hx ↦ (hF_ge x hx).symm⟩)
  have : IsProbabilityMeasure μ := (toStieltjesFun F hF_mono hF_cont).isProbabilityMeasure hbot htop
  have : NullSingletonClass μ := ⟨fun x ↦ hμ_ac (measure_singleton x)⟩
  have hμ_Icc : μ (Set.Icc a b)ᶜ = 0 := by
    have hIio : μ (Set.Iio a) = 0 := by
      rw [StieltjesFunction.measure_Iio _ hbot a, show (⇑(toStieltjesFun F hF_mono hF_cont)) = F
        from rfl, hF_cont.continuousAt.continuousWithinAt.leftLim_eq, hF_le a le_rfl, sub_zero,
        ENNReal.ofReal_zero]
    have hIoi : μ (Set.Ioi b) = 0 := by
      rw [StieltjesFunction.measure_Ioi _ htop b, toStieltjesFun_apply, hF_ge b le_rfl, sub_self,
        ENNReal.ofReal_zero]
    rw [show (Set.Icc a b)ᶜ = Set.Iio a ∪ Set.Ioi b by
      ext x; simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_and_or, not_le]]
    exact measure_union_null hIio hIoi
  let f_ext : ℝ → ℝ := Set.IccExtend hab.le fun t : Set.Icc a b ↦ f t.1
  have hf_ext_cont : Continuous f_ext :=
    (hf_cont.comp_continuous continuous_subtype_val fun t ↦ t.2).Icc_extend'
  have hf_ext_eq (t : ℝ) (ht : t ∈ Set.Icc a b) : f_ext t = f t := Set.IccExtend_of_mem _ _ ht
  have hpre_eq (s : Set ℝ) : Set.Icc a b ∩ f_ext ⁻¹' s = Set.Icc a b ∩ f ⁻¹' s :=
    Set.ext fun t ↦ and_congr_right fun ht ↦ by simp only [Set.mem_preimage, hf_ext_eq t ht]
  have hfiber_null (x : ℝ) : μ (Set.Icc a b ∩ f ⁻¹' {x}) = 0 := by
    by_cases hx : x ∈ Set.Icc a b
    · exact hμ_ac (hf_null x hx)
    · have hemp : Set.Icc a b ∩ f ⁻¹' {x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun t ⟨ht, hft⟩ ↦ hx (hft ▸ hf_maps ht)
      rw [hemp, measure_empty]
  let ν_f : Measure ℝ := μ.map f_ext
  have : NullSingletonClass ν_f := ⟨fun x ↦ by
    rw [Measure.map_apply hf_ext_cont.measurable (measurableSet_singleton x)]
    have heq : Set.Icc a b ∩ f_ext ⁻¹' {x} =ᵐ[μ] f_ext ⁻¹' {x} :=
      (ae_iff.mpr hμ_Icc).mono fun t ht ↦ by simp [ht]
    rw [← measure_congr heq, hpre_eq {x}]
    exact hfiber_null x⟩
  let G : ℝ → ℝ := ProbabilityTheory.cdf ν_f
  refine ⟨G, Measure.continuous_cdf_of_noAtoms ν_f, fun x ↦ ?_⟩
  let T : Set ℝ := Set.Icc a b ∩ f_ext ⁻¹' Set.Iio x
  have hG_eq : G x = μ.real T := by
    dsimp only [G]
    rw [ProbabilityTheory.cdf_eq_real, ← measureReal_congr (Iio_ae_eq_Iic (μ := ν_f)),
      map_measureReal_apply hf_ext_cont.measurable measurableSet_Iio]
    exact measureReal_congr ((ae_iff.mpr hμ_Icc).mono fun t ht ↦ by simp [T, ht])
  have hS_eq : (fun n ↦ f (v n)) ⁻¹' Set.Iio x = v ⁻¹' T := by
    rw [show T = Set.Icc a b ∩ f ⁻¹' Set.Iio x from hpre_eq (Set.Iio x)]
    ext n; simp [hv n]
  rw [hS_eq, hG_eq]
  have happrox : ∀ ε > 0, ∃ S₁ ∈ measureDensityMeasurable X,
      ∃ S₂ ∈ measureDensityMeasurable X, S₁ ⊆ v ⁻¹' T ∧ v ⁻¹' T ⊆ S₂ ∧
        measureDensity X S₂ - measureDensity X S₁ < ε ∧
        μ.real T - ε / 2 < measureDensity X S₁ ∧ measureDensity X S₂ < μ.real T + ε / 2 := by
    intro ε hε
    classical
    let U : Set ℝ := Set.Ioo a b ∩ f_ext ⁻¹' Set.Iio x
    have hU_open : IsOpen U := isOpen_Ioo.inter (isOpen_Iio.preimage hf_ext_cont)
    have hU_sub : U ⊆ T := Set.inter_subset_inter_left _ Set.Ioo_subset_Icc_self
    have hμU : μ.real U = μ.real T := by
      have hTU_sub : T \ U ⊆ ({a} ∪ {b} : Set ℝ) := fun t ⟨⟨ht, hfx⟩, htU⟩ ↦ by
        rcases ht.1.eq_or_lt with rfl | hat
        · exact Or.inl rfl
        · rcases ht.2.eq_or_lt with rfl | htb
          · exact Or.inr rfl
          · exact absurd ⟨⟨hat, htb⟩, hfx⟩ htU
      have hnull : μ.real (T \ U) = 0 := measureReal_mono_null hTU_sub
        (measureReal_union_null (s₁ := {a}) (s₂ := {b}) (by simp [Measure.real])
          (by simp [Measure.real]))
      have heq := measureReal_inter_add_sdiff (μ := μ) (s := T) (t := U) hU_open.measurableSet
      rwa [Set.inter_eq_right.mpr hU_sub, hnull, add_zero] at heq
    let Q : Set (ℚ × ℚ) := {p | (p.1 : ℝ) ≤ p.2 ∧ Set.Ioc (p.1 : ℝ) p.2 ⊆ U}
    have hU_cov : U = ⋃ p ∈ Q, Set.Ioc (p.1 : ℝ) p.2 := by
      refine Subset.antisymm (fun t ht ↦ ?_) (Set.iUnion₂_subset fun _ hp ↦ hp.2)
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open t ht
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self t (half_pos hr))
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (lt_add_of_pos_right t (half_pos hr))
      have hIoc_sub : Set.Ioc (q₁ : ℝ) q₂ ⊆ U := fun y hy ↦ hball (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hy.1, hq₁_lo], by linarith [hy.2, hq₂_hi]⟩)
      exact Set.mem_iUnion₂.mpr ⟨(q₁, q₂), ⟨(hq₁_hi.trans hq₂_lo).le, hIoc_sub⟩,
        hq₁_hi, hq₂_lo.le⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
    let A : ℕ → Set ℝ := fun n ↦ if e n ∈ Q then Set.Ioc ((e n).1 : ℝ) (e n).2 else ∅
    have hU_seq : U = ⋃ n : ℕ, A n := by
      rw [hU_cov]
      refine Subset.antisymm (Set.iUnion₂_subset fun p hp ↦ ?_) (Set.iUnion_subset fun n ↦ ?_)
      · obtain ⟨n, rfl⟩ := he p; exact Set.subset_iUnion_of_subset n (by simp [A, hp])
      · by_cases hn : e n ∈ Q
        · simp only [A, hn, ↓reduceIte]
          exact Set.subset_iUnion₂ (s := fun p _ ↦ Set.Ioc (p.1 : ℝ) p.2) (e n) hn
        · simp [A, hn]
    have htend : Tendsto (fun N ↦ μ.real (Set.accumulate A N)) atTop (𝓝 (μ.real U)) := by
      have hm := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ n, A n))).comp
        (tendsto_measure_iUnion_accumulate (μ := μ) (s := A))
      rw [← hU_seq] at hm
      simpa only [Function.comp_def, ← measureReal_def] using hm
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp htend).1 (μ.real T - ε / 2)
      (by linarith [hμU]))
    let J₁ : Finset (ℝ × ℝ) := ((Finset.range (N + 1)).filter (fun n ↦ e n ∈ Q)).image
      (fun n ↦ (((e n).1 : ℝ), ((e n).2 : ℝ)))
    let B₁ : Set ℝ := ⋃ p ∈ J₁, Set.Ioc p.1 p.2
    have hJ₁_le : ∀ p ∈ J₁, p.1 ≤ p.2 := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨n, hn, rfl⟩; exact (Finset.mem_filter.mp hn).2.1
    have hB₁_eq : B₁ = Set.accumulate A N := by
      ext y
      simp only [B₁, J₁, Set.mem_iUnion, Finset.mem_image, Finset.mem_filter,
        Finset.mem_range, exists_prop, Set.mem_accumulate, Nat.lt_succ_iff]
      constructor
      · rintro ⟨_, ⟨n, ⟨hn, hne⟩, rfl⟩, hy⟩; exact ⟨n, hn, by simpa [A, hne] using hy⟩
      · rintro ⟨n, hn, hy⟩
        by_cases hne : e n ∈ Q
        · exact ⟨_, ⟨n, ⟨hn, hne⟩, rfl⟩, by simpa [A, hne] using hy⟩
        · simp [A, hne] at hy
    have hB₁_sub : B₁ ⊆ T := by
      refine Subset.trans ?_ hU_sub
      rw [hB₁_eq]
      intro y hy
      rcases Set.mem_accumulate.mp hy with ⟨n, _, hy⟩
      by_cases hne : e n ∈ Q
      · simp only [A, hne, ↓reduceIte] at hy; exact hne.2 hy
      · simp [A, hne] at hy
    have hB₁_mem := measureDensity_fin_iUnion_Ioc_of_hasMeasureDistFun X hF hF_cont J₁ hJ₁_le
    have hB₁_gt : μ.real T - ε / 2 < measureDensity X (v ⁻¹' B₁) := by
      change μ.real T - ε / 2 < measureDensity X (v ⁻¹' ⋃ p ∈ J₁, Set.Ioc p.1 p.2)
      rw [hB₁_mem.2]; change μ.real T - ε / 2 < μ.real B₁; rw [hB₁_eq]; exact hN N le_rfl
    let K : Set ℝ := Set.Icc a b ∩ f_ext ⁻¹' Set.Iic x
    have hK_compact : IsCompact K := isCompact_Icc.inter_right (isClosed_Iic.preimage hf_ext_cont)
    have hTK_sub : T ⊆ K :=
      Set.inter_subset_inter_right _ (Set.preimage_mono Set.Iio_subset_Iic_self)
    have hμK : μ.real K = μ.real T := by
      have hKT_sub : K \ T = Set.Icc a b ∩ f ⁻¹' {x} := by
        rw [← hpre_eq {x}]
        ext t; simp only [K, T, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic,
          Set.mem_Iio, Set.mem_singleton_iff]
        exact ⟨fun ⟨⟨ht, hle⟩, hnot⟩ ↦ ⟨ht, le_antisymm hle (not_lt.mp fun h ↦ hnot ⟨ht, h⟩)⟩,
          fun ⟨ht, heq⟩ ↦ ⟨⟨ht, heq.le⟩, fun ⟨_, hlt⟩ ↦ hlt.ne heq⟩⟩
      have hnull : μ.real (K \ T) = 0 := by rw [hKT_sub]; simp [Measure.real, hfiber_null x]
      have hT_meas : MeasurableSet T :=
        measurableSet_Icc.inter (hf_ext_cont.measurable measurableSet_Iio)
      have heq := measureReal_inter_add_sdiff (μ := μ) (s := K) (t := T) hT_meas
      rw [Set.inter_eq_right.mpr hTK_sub, hnull, add_zero] at heq; exact heq.symm
    obtain ⟨V, hKV, hV_open, hμV⟩ := K.exists_isOpen_lt_add (measure_ne_top μ K)
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
    have hV_real : μ.real V < μ.real T + ε / 2 := by
      rw [← hμK]
      have hadd := ENNReal.toReal_strict_mono
        (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ K, ENNReal.ofReal_ne_top⟩) hμV
      rwa [ENNReal.toReal_add (measure_ne_top μ K) ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (half_pos hε).le] at hadd
    choose r hr hball using fun t : K ↦ Metric.isOpen_iff.mp hV_open t.1 (hKV t.2)
    let U_cov : K → Set ℝ := fun t ↦ Set.Ioo (t.1 - r t / 2) (t.1 + r t / 2)
    obtain ⟨s, hs⟩ := hK_compact.elim_finite_subcover U_cov (fun _ ↦ isOpen_Ioo) fun t ht ↦
      Set.mem_iUnion.mpr ⟨⟨t, ht⟩, by simp [U_cov, hr ⟨t, ht⟩]⟩
    let J₂ : Finset (ℝ × ℝ) := s.image fun t ↦ (t.1 - r t / 2, t.1 + r t / 2)
    let B₂ : Set ℝ := ⋃ p ∈ J₂, Set.Ioc p.1 p.2
    have hJ₂_le : ∀ p ∈ J₂, p.1 ≤ p.2 := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩; linarith [hr t]
    have hKB₂ : K ⊆ B₂ := fun y hy ↦ by
      obtain ⟨t, hts, hyU⟩ := Set.mem_iUnion₂.mp (hs hy)
      exact Set.mem_biUnion (Finset.mem_image_of_mem _ hts) ⟨hyU.1, hyU.2.le⟩
    have hB₂V : B₂ ⊆ V := Set.iUnion₂_subset fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
      intro y hy; refine hball t ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1, hr t], by linarith [hy.2, hr t]⟩
    have hB₂_mem := measureDensity_fin_iUnion_Ioc_of_hasMeasureDistFun X hF hF_cont J₂ hJ₂_le
    have hB₂_lt : measureDensity X (v ⁻¹' B₂) < μ.real T + ε / 2 := by
      change measureDensity X (v ⁻¹' ⋃ p ∈ J₂, Set.Ioc p.1 p.2) < μ.real T + ε / 2
      rw [hB₂_mem.2]; exact (measureReal_mono hB₂V).trans_lt hV_real
    refine ⟨v ⁻¹' B₁, hB₁_mem.1, v ⁻¹' B₂, hB₂_mem.1, Set.preimage_mono hB₁_sub,
      Set.preimage_mono (hTK_sub.trans hKB₂), by linarith, hB₁_gt, hB₂_lt⟩
  have hmem : v ⁻¹' T ∈ measureDensityMeasurable X := by
    rw [(isDensityOn_measureDensityMeasurable X).mem_iff_approx]
    intro ε hε
    obtain ⟨S₁, h1, S₂, h2, hsub1, hsub2, hdiff, _, _⟩ := happrox ε hε
    exact ⟨S₁, h1, S₂, h2, hsub1, hsub2, hdiff⟩
  refine ⟨hmem, le_antisymm ?_ ?_⟩
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, _, S₂, _, _, hsub2, _, _, hlt⟩ := happrox ε hε
    linarith [measureDensity_mono X hsub2]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨S₁, _, _, _, hsub1, _, _, hgt, _⟩ := happrox ε hε
    linarith [measureDensity_mono X hsub1]

/-! ### Measure Independence and Independent Extensions -/

/-- A family of sequences `v : Fin k → ℕ+ → ℝ` is $\nu$-independent if the $\nu$-measure of every
finite box intersection factors as the product of the marginal $\nu$-measures. -/
def AreMeasureIndependent {k : ℕ} (X : MeasureDensitySpace M) (v : Fin k → ℕ+ → ℝ) : Prop :=
  ∀ x : Fin k → ℝ,
    measureDensity X (⋂ i, (v i) ⁻¹' Set.Iio (x i)) =
      ∏ i, measureDensity X ((v i) ⁻¹' Set.Iio (x i))

/-- Point 17: If uniformly continuous sequences `v : Fin k → ℕ+ → ℝ` have continuous
$\nu$-distribution functions and are $\nu$-independent, then their continuous extensions
`seqExt X (v i)` are independent random variables on `(M, X.P)`. -/
theorem iIndepFun_seqExt_of_areMeasureIndependent {k : ℕ} (X : MeasureDensitySpace M)
    {v : Fin k → ℕ+ → ℝ} (hv : ∀ i, IsSeqUniformlyContinuous X.emb (v i))
    {F : Fin k → ℝ → ℝ} (hF : ∀ i, HasMeasureDistFun X (v i) (F i))
    (hF_cont : ∀ i, Continuous (F i)) (hind : AreMeasureIndependent X v) :
    iIndepFun (fun i x ↦ seqExt X (v i) x) X.P := by
  let π : Fin k → Set (Set M) := fun i ↦ {s : Set M | ∃ x : ℝ, s = seqExt X (v i) ⁻¹' Set.Iio x}
  have hpi : ∀ i, IsPiSystem (π i) := fun i _ ⟨x₁, hx₁⟩ _ ⟨x₂, hx₂⟩ _ ↦ by
    subst hx₁ hx₂; exact ⟨min x₁ x₂, by ext y; simp [lt_min_iff]⟩
  let m : Fin k → MeasurableSpace M :=
    fun i ↦ MeasurableSpace.comap (seqExt X (v i)) (inferInstance : MeasurableSpace ℝ)
  have hle : ∀ i, m i ≤ (inferInstance : MeasurableSpace M) :=
    fun i ↦ (measurable_seqExt X (hv i)).comap_le
  have hgen : ∀ i, m i = MeasurableSpace.generateFrom (π i) := fun i ↦ by
    dsimp only [m]
    rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iio ℝ,
      MeasurableSpace.comap_generateFrom]
    congr 1; ext s
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, π, Set.mem_ofPred_eq]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩
  have h_all : ∀ x : Fin k → ℝ,
      X.P (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) =
        ∏ i : Fin k, X.P (seqExt X (v i) ⁻¹' Set.Iio (x i)) := fun x ↦ by
    have hreal : X.P.real (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) =
        ∏ i : Fin k, F i (x i) := by
      have h_upper : X.P.real (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) ≤
          ∏ i : Fin k, F i (x i) := by
        have hsub : (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) ⊆
            closure (X.emb '' ⋂ i : Fin k, (v i) ⁻¹' Set.Iio (x i)) := by
          intro y hy; rw [mem_closure_iff]; intro U hU hyU
          have hV : IsOpen (U ∩ ⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) := hU.inter
            (isOpen_iInter_of_finite fun i ↦ isOpen_Iio.preimage (continuous_seqExt X (hv i)))
          obtain ⟨_, ⟨hzU, hzint⟩, n, rfl⟩ :=
            X.denseRange_emb.inter_open_nonempty _ hV ⟨y, hyU, hy⟩
          refine ⟨X.emb n, hzU, n, Set.mem_iInter.mpr fun i ↦ ?_, rfl⟩
          rw [Set.mem_preimage, Set.mem_Iio, ← seqExt_apply_emb X (hv i) n]
          exact Set.mem_iInter.mp hzint i
        calc X.P.real (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i))
            ≤ measureOuterDensity X (⋂ i : Fin k, (v i) ⁻¹' Set.Iio (x i)) :=
              measureReal_mono hsub
          _ = ∏ i : Fin k, measureDensity X ((v i) ⁻¹' Set.Iio (x i)) := hind x
          _ = ∏ i : Fin k, F i (x i) := Finset.prod_congr rfl fun i _ ↦ (hF i (x i)).2
      have h_lower_eps : ∀ ε > 0, ∏ i : Fin k, F i (x i - ε) ≤
          X.P.real (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) := fun ε hε ↦ by
        have hsub1 : closure (X.emb '' ⋂ i : Fin k, (v i) ⁻¹' Set.Iio (x i - ε)) ⊆
            ⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iic (x i - ε) :=
          closure_minimal (fun _ ⟨n, hn, hmn⟩ ↦ hmn ▸ Set.mem_iInter.mpr fun i ↦ by
            rw [Set.mem_preimage, Set.mem_Iic, seqExt_apply_emb X (hv i) n]
            exact (Set.mem_iInter.mp hn i).le)
            (isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_seqExt X (hv i)))
        have hsub : closure (X.emb '' ⋂ i : Fin k, (v i) ⁻¹' Set.Iio (x i - ε)) ⊆
            ⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i) :=
          hsub1.trans (Set.iInter_mono fun i _ hy ↦ hy.trans_lt (sub_lt_self _ hε))
        calc ∏ i : Fin k, F i (x i - ε)
            = ∏ i : Fin k, measureDensity X ((v i) ⁻¹' Set.Iio (x i - ε)) :=
              Finset.prod_congr rfl fun i _ ↦ ((hF i (x i - ε)).2).symm
          _ = measureOuterDensity X (⋂ i : Fin k, (v i) ⁻¹' Set.Iio (x i - ε)) := (hind _).symm
          _ ≤ X.P.real (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) := measureReal_mono hsub
      have ht_prod : Tendsto (fun ε : ℝ ↦ ∏ i : Fin k, F i (x i - ε)) (𝓝[>] 0)
          (𝓝 (∏ i : Fin k, F i (x i))) := by
        refine tendsto_finsetProd Finset.univ fun i _ ↦ ?_
        have hsub_lim : Tendsto (fun ε : ℝ ↦ x i - ε) (𝓝[>] (0 : ℝ)) (𝓝 (x i)) := by
          simpa using ((continuous_sub_left (x i)).continuousAt (x := (0 : ℝ))).tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        exact (hF_cont i).continuousAt.tendsto.comp hsub_lim
      have h_lower : ∏ i : Fin k, F i (x i) ≤
          X.P.real (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) :=
        le_of_tendsto ht_prod <| by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ∈ Set.Ioi (0 : ℝ))
          exact h_lower_eps ε hε
      exact le_antisymm h_upper h_lower
    have hprod_real : X.P.real (⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i)) =
        ∏ i : Fin k, X.P.real (seqExt X (v i) ⁻¹' Set.Iio (x i)) := by
      rw [hreal]
      exact Finset.prod_congr rfl fun i _ ↦
        eq_cdf_seqExt_of_continuous_measureDistFun X (hv i) (hF_cont i) (hF i) (x i)
    rw [← ENNReal.ofReal_toReal (measure_ne_top X.P _), ← Measure.real, hprod_real,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ MeasureTheory.measureReal_nonneg)]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top X.P _)]
  have h_ind : iIndepSets π X.P := by
    rw [iIndepSets_iff]
    intro s f hf
    classical
    have h_bdd : ∀ i : Fin k, ∃ R : ℝ, ∀ y : M, seqExt X (v i) y < R := fun i ↦ by
      obtain ⟨_, ⟨B, hB⟩⟩ := bddRange_of_isSeqUniformlyContinuous X (hv i)
      have hsub : closure (Set.range X.emb) ⊆ seqExt X (v i) ⁻¹' Set.Iic B :=
        closure_minimal (fun _ ⟨n, hn⟩ ↦ by
          rw [← hn, Set.mem_preimage, seqExt_apply_emb X (hv i) n]; exact hB ⟨n, rfl⟩)
          (isClosed_Iic.preimage (continuous_seqExt X (hv i)))
      rw [X.denseRange_emb.closure_range] at hsub
      exact ⟨B + 1, fun y ↦ (hsub (Set.mem_univ y)).trans_lt (lt_add_one B)⟩
    let x : Fin k → ℝ := fun i ↦ if hi : i ∈ s then (hf i hi).choose else (h_bdd i).choose
    have hfx : ∀ i ∈ s, f i = seqExt X (v i) ⁻¹' Set.Iio (x i) := fun i hi ↦ by
      simp only [x, dite_eq_left hi]; exact (hf i hi).choose_spec
    have huniv : ∀ i ∉ s, seqExt X (v i) ⁻¹' Set.Iio (x i) = Set.univ := fun i hi ↦ by
      ext y; simp only [x, dite_eq_right hi, Set.mem_preimage, Set.mem_Iio, Set.mem_univ, iff_true]
      exact (h_bdd i).choose_spec y
    have h_inter_eq : (⋂ i ∈ s, f i) = ⋂ i : Fin k, seqExt X (v i) ⁻¹' Set.Iio (x i) := by
      ext y; simp only [Set.mem_iInter]
      exact ⟨fun hy i ↦ if hi : i ∈ s then hfx i hi ▸ hy i hi else huniv i hi ▸ trivial,
        fun hy i hi ↦ (hfx i hi).symm ▸ hy i⟩
    have h_prod_eq : ∏ i ∈ s, X.P (f i) = ∏ i : Fin k, X.P (seqExt X (v i) ⁻¹' Set.Iio (x i)) :=
      (Finset.prod_congr rfl fun i hi ↦ by rw [hfx i hi]).trans
        (Finset.prod_subset (Finset.subset_univ s) fun i _ hi ↦ by rw [huniv i hi, measure_univ])
    rw [h_inter_eq, h_prod_eq]; exact h_all x
  exact iIndepSets.iIndep hle π hpi hgen h_ind

end
end Papers.arxiv_2205_15365
