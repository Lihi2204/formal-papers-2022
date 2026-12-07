module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aaron Ferber, Taoan Huang, Daochen Zha,
   Martin Schubert, Benoit Steiner, Bistra Dilkina, Yuandong Tian, "SurCo: Learning Linear
   Surrogates For Combinatorial Nonlinear Optimization Problems", arXiv:2210.12547 (v2),
   https://arxiv.org/abs/2210.12547. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
# Covering Complexity and 1-Nearest-Neighbor Generalization Bounds

This module formalizes Section 4.1 and the first two
proofs of Appendix A in Ferber et al., *SurCo: Learning Linear Surrogates For Combinatorial
Nonlinear Optimization Problems* (`arXiv:2210.12547v2`).

## Main declarations

- `IsDeltaCover`: `δ`-cover of `Y ⊆ EuclideanSpace ℝ (Fin d)` by a finite sample
  `{(yᵢ, φᵢ)}_{i=1}^N`, with equivalence `isDeltaCover_iff_metricIsCover` to Mathlib's
  `Metric.IsCover`.
- `IsOneNearestNeighbor`, `oneNearestNeighborRegressor`: 1-nearest-neighbor regressor on a finite
  dataset in `EuclideanSpace ℝ (Fin d)`.
- `oneNearestNeighbor_accuracy_of_isDeltaCover`, `oneNearestNeighborRegressor_accuracy`:
  sufficient condition for `ε`-prediction accuracy, showing
  that an `(ε / L)`-cover yields `‖φ̂(y) - φ(y)‖ ≤ ε` for all `y ∈ Y`.
- `unitBallVolume`, `sampleComplexityLowerBound`,
  `card_ge_sampleComplexityLowerBound_of_isDeltaCover`,
  `coveringNumber_ge_sampleComplexityLowerBound`: volume lower bound
  `N ≥ (vol(Y) / vol₀) * (L / ε)^d` for `(ε / L)`-covers of compact regions `Y ⊆ ℝᵈ`.

## Source correspondence

- Section 4.1 Definition (`04_theoretical_understandings.tex:30-32`, `δ`-cover):
  `IsDeltaCover`, `isDeltaCover_def`, `isDeltaCover_iff_metricIsCover`.
- Section 4.1 Lemma 1 & Appendix A (`04_theoretical_understandings.tex:36-39`,
  `00_main.tex:296-306`, ):
  `IsOneNearestNeighbor`, `oneNearestNeighborRegressor`,
  `isOneNearestNeighbor_oneNearestNeighborRegressor`, `oneNearestNeighbor_accuracy_of_isDeltaCover`,
  `oneNearestNeighborRegressor_accuracy`.
- Section 4.1 Lemma 2 & Appendix A (`04_theoretical_understandings.tex:41-43`,
  `00_main.tex:308-315`, lower bound of sample complexity for `ε / L`-cover):
  `unitBallVolume`, `unitBallVolume_pos`, `volume_closedBall_euclidean`,
  `sampleComplexityLowerBound`, `card_ge_sampleComplexityLowerBound_of_isDeltaCover`,
  `coveringNumber_ge_sampleComplexityLowerBound`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2210_12547

open MeasureTheory Metric Set
open scoped NNReal ENNReal

section DeltaCoverAndNearestNeighbor

/-- A finite dataset `(yData, ·)` of size `N` in `EuclideanSpace ℝ (Fin d)` `δ`-covers a subset
`Y` if for every `y ∈ Y` there exists `i : Fin N` such that `‖y - yData i‖ ≤ δ`. -/
def IsDeltaCover {d N : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (yData : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) : Prop :=
  ∀ y ∈ Y, ∃ i : Fin N, ‖y - yData i‖ ≤ δ

/-- Unfolding lemma for `IsDeltaCover`. -/
lemma isDeltaCover_def {d N : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (yData : Fin N → EuclideanSpace ℝ (Fin d)) (δ : ℝ) :
    IsDeltaCover Y yData δ ↔ ∀ y ∈ Y, ∃ i : Fin N, ‖y - yData i‖ ≤ δ :=
  Iff.rfl

/-- For `δ ≥ 0`, `IsDeltaCover Y yData δ` is equivalent to Mathlib's `Metric.IsCover` for
the range of `yData` with radius `Real.toNNReal δ`. -/
lemma isDeltaCover_iff_metricIsCover {d N : ℕ} (Y : Set (EuclideanSpace ℝ (Fin d)))
    (yData : Fin N → EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsDeltaCover Y yData δ ↔ Metric.IsCover (Real.toNNReal δ) Y (Set.range yData) := by
  rw [Metric.isCover_iff_subset_iUnion_closedBall]
  simp only [IsDeltaCover, Set.subset_def, Set.mem_iUnion, Set.mem_range,
    Metric.mem_closedBall, dist_eq_norm, Real.coe_toNNReal δ hδ]
  constructor
  · intro h y hy
    obtain ⟨i, hi⟩ := h y hy
    exact ⟨yData i, ⟨i, rfl⟩, hi⟩
  · intro h y hy
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h y hy
    exact ⟨i, hi⟩

/-- Predicate characterizing a 1-nearest-neighbor regressor `phiHat` on a dataset
`{(yData i, phiData i)}_{i : Fin N}`: for every query point `y`, whenever `N > 0`, `phiHat y`
equals `phiData i₀` for some index `i₀` minimizing `‖y - yData j‖`. -/
def IsOneNearestNeighbor {d m N : ℕ} (yData : Fin N → EuclideanSpace ℝ (Fin d))
    (phiData : Fin N → EuclideanSpace ℝ (Fin m))
    (phiHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ y : EuclideanSpace ℝ (Fin d), Nonempty (Fin N) →
    ∃ i₀ : Fin N, phiHat y = phiData i₀ ∧ ∀ j : Fin N, ‖y - yData i₀‖ ≤ ‖y - yData j‖

@[simp]
lemma isOneNearestNeighbor_iff {d m N : ℕ} (yData : Fin N → EuclideanSpace ℝ (Fin d))
    (phiData : Fin N → EuclideanSpace ℝ (Fin m))
    (phiHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    IsOneNearestNeighbor yData phiData phiHat ↔
      ∀ y : EuclideanSpace ℝ (Fin d), Nonempty (Fin N) →
        ∃ i₀ : Fin N, phiHat y = phiData i₀ ∧ ∀ j : Fin N, ‖y - yData i₀‖ ≤ ‖y - yData j‖ :=
  Iff.rfl

private noncomputable def nearestNeighborIndex {d N : ℕ} [NeZero N]
    (yData : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) : Fin N :=
  Classical.choose <|
    Finset.univ.exists_min_image (fun i : Fin N ↦ ‖y - yData i‖) Finset.univ_nonempty

private lemma nearestNeighborIndex_spec {d N : ℕ} [NeZero N]
    (yData : Fin N → EuclideanSpace ℝ (Fin d)) (y : EuclideanSpace ℝ (Fin d)) :
    ∀ j : Fin N, ‖y - yData (nearestNeighborIndex yData y)‖ ≤ ‖y - yData j‖ := by
  have h := Classical.choose_spec <|
    Finset.univ.exists_min_image (fun i : Fin N ↦ ‖y - yData i‖) Finset.univ_nonempty
  exact fun j ↦ h.2 j (Finset.mem_univ j)

/-- Concrete 1-nearest-neighbor regressor constructed from a nonempty finite dataset
`{(yData i, phiData i)}_{i : Fin N}`. -/
noncomputable def oneNearestNeighborRegressor {d m N : ℕ} [NeZero N]
    (yData : Fin N → EuclideanSpace ℝ (Fin d))
    (phiData : Fin N → EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m) :=
  phiData (nearestNeighborIndex yData y)

/-- `oneNearestNeighborRegressor` satisfies `IsOneNearestNeighbor`. -/
theorem isOneNearestNeighbor_oneNearestNeighborRegressor {d m N : ℕ} [NeZero N]
    (yData : Fin N → EuclideanSpace ℝ (Fin d))
    (phiData : Fin N → EuclideanSpace ℝ (Fin m)) :
    IsOneNearestNeighbor yData phiData (oneNearestNeighborRegressor yData phiData) :=
  fun y _ ↦ ⟨nearestNeighborIndex yData y, rfl, nearestNeighborIndex_spec yData y⟩

/-- Sufficient condition for `ε`-prediction accuracy: if `φ` is `L`-Lipschitz on `Y`, every
training point `yData i` lies in `Y`, and `yData` `(ε / L)`-covers `Y`, then any
1-nearest-neighbor regressor `phiHat` fitted on `{(yData i, φ (yData i))}` satisfies
`‖phiHat y - φ y‖ ≤ ε` for every `y ∈ Y`. -/
theorem oneNearestNeighbor_accuracy_of_isDeltaCover {d m N : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {yData : Fin N → EuclideanSpace ℝ (Fin d)} (hyData : ∀ i, yData i ∈ Y)
    {L : ℝ≥0} (hL : 0 < L) (hLip : LipschitzOnWith L φ Y)
    {ε : ℝ} (hcov : IsDeltaCover Y yData (ε / (L : ℝ)))
    {phiHat : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    (hnn : IsOneNearestNeighbor yData (φ ∘ yData) phiHat) :
    ∀ y ∈ Y, ‖phiHat y - φ y‖ ≤ ε := by
  intro y hy
  obtain ⟨i, hi⟩ := hcov y hy
  obtain ⟨i₀, hval, hmin⟩ := hnn y ⟨i⟩
  have hdist : ‖y - yData i₀‖ ≤ ε / (L : ℝ) := (hmin i).trans hi
  have hlip_bound : ‖φ (yData i₀) - φ y‖ ≤ (L : ℝ) * ‖yData i₀ - y‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul (yData i₀) (hyData i₀) y hy
  have hL_pos : (0 : ℝ) < (L : ℝ) := NNReal.coe_pos.mpr hL
  rw [hval]
  calc ‖φ (yData i₀) - φ y‖
      ≤ (L : ℝ) * ‖yData i₀ - y‖ := hlip_bound
    _ = (L : ℝ) * ‖y - yData i₀‖ := by rw [norm_sub_rev]
    _ ≤ (L : ℝ) * (ε / (L : ℝ)) := mul_le_mul_of_nonneg_left hdist hL_pos.le
    _ = ε := mul_div_cancel₀ ε hL_pos.ne'

/-- Corollary for `oneNearestNeighborRegressor` under an `(ε / L)`-cover. -/
theorem oneNearestNeighborRegressor_accuracy {d m N : ℕ} [NeZero N]
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)}
    {Y : Set (EuclideanSpace ℝ (Fin d))}
    {yData : Fin N → EuclideanSpace ℝ (Fin d)} (hyData : ∀ i, yData i ∈ Y)
    {L : ℝ≥0} (hL : 0 < L) (hLip : LipschitzOnWith L φ Y)
    {ε : ℝ} (hcov : IsDeltaCover Y yData (ε / (L : ℝ))) :
    ∀ y ∈ Y, ‖oneNearestNeighborRegressor yData (φ ∘ yData) y - φ y‖ ≤ ε :=
  oneNearestNeighbor_accuracy_of_isDeltaCover hyData hL hLip hcov
    (isOneNearestNeighbor_oneNearestNeighborRegressor yData (φ ∘ yData))

end DeltaCoverAndNearestNeighbor

section SampleComplexityLowerBound

/-- Volume `vol₀` of the closed unit ball in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal

/-- Closed-form value of `unitBallVolume d` via `InnerProductSpace.volume_closedBall`. -/
lemma unitBallVolume_eq (d : ℕ) :
    unitBallVolume d = √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
  unfold unitBallVolume
  by_cases hd : d = 0
  · subst hd
    have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    have hprob : ∀ i : Fin 0, IsProbabilityMeasure (MeasureTheory.volume : Measure ℝ) :=
      fun i ↦ Fin.elim0 i
    have huniv : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet]
      exact @IsProbabilityMeasure.measure_univ _ _ _ inferInstance
    rw [hball, huniv]
    simp
  · have : NeZero d := ⟨hd⟩
    rw [InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin,
      ENNReal.ofReal_one, one_pow, one_mul]
    refine ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) ?_)
    exact (Real.Gamma_pos_of_pos (by positivity)).le

/-- The unit ball volume `vol₀` in `EuclideanSpace ℝ (Fin d)` is strictly positive for all `d`. -/
theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  rw [unitBallVolume_eq]
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgamma : 0 < Real.Gamma ((d : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  positivity

/-- Volume scaling for closed balls in `EuclideanSpace ℝ (Fin d)`: for `0 ≤ r`,
`volume (closedBall x r) = ENNReal.ofReal (r ^ d * unitBallVolume d)`. -/
theorem volume_closedBall_euclidean (d : ℕ) (x : EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.volume (Metric.closedBall x r) =
      ENNReal.ofReal (r ^ d * unitBallVolume d) := by
  by_cases hd : d = 0
  · subst hd
    have hball : Metric.closedBall x r = Set.univ := by
      ext y
      simp [Subsingleton.elim y x, hr]
    have hprob : ∀ i : Fin 0, IsProbabilityMeasure (MeasureTheory.volume : Measure ℝ) :=
      fun i ↦ Fin.elim0 i
    have huniv : MeasureTheory.volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet]
      exact @IsProbabilityMeasure.measure_univ _ _ _ inferInstance
    rw [hball, huniv, unitBallVolume_eq]
    simp
  · have : NeZero d := ⟨hd⟩
    rw [InnerProductSpace.volume_closedBall, finrank_euclideanSpace_fin, unitBallVolume_eq,
      ← ENNReal.ofReal_pow hr d, ← ENNReal.ofReal_mul (pow_nonneg hr d)]

/-- Sample complexity lower bound `N₀(ε) := (vol(Y) / vol₀) * (L / ε)^d` for `(ε / L)`-covers. -/
noncomputable def sampleComplexityLowerBound (d : ℕ) (volY L ε : ℝ) : ℝ :=
  (volY / unitBallVolume d) * (L / ε) ^ d

/-- Unfolding lemma for `sampleComplexityLowerBound`. -/
lemma sampleComplexityLowerBound_def (d : ℕ) (volY L ε : ℝ) :
    sampleComplexityLowerBound d volY L ε = (volY / unitBallVolume d) * (L / ε) ^ d := by
  unfold sampleComplexityLowerBound
  rfl

/-- Lower bound of sample complexity for an `(ε / L)`-cover: if `Y ⊆ ℝᵈ` is compact and a dataset
of size `N` `(ε / L)`-covers `Y` (with `L > 0` and `ε > 0`), then
`N ≥ (vol(Y) / vol₀) * (L / ε)^d`. -/
theorem card_ge_sampleComplexityLowerBound_of_isDeltaCover {d N : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {yData : Fin N → EuclideanSpace ℝ (Fin d)}
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hcov : IsDeltaCover Y yData (ε / L)) :
    sampleComplexityLowerBound d
      (MeasureTheory.volume (Y : Set (EuclideanSpace ℝ (Fin d)))).toReal L ε ≤ (N : ℝ) := by
  classical
  let C : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image yData
  have hsub : Y ⊆ ⋃ x ∈ C, Metric.closedBall x (ε / L) := by
    intro y hy
    obtain ⟨i, hi⟩ := hcov y hy
    refine Set.mem_iUnion₂.mpr ⟨yData i, Finset.mem_image_of_mem yData (Finset.mem_univ i), ?_⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hi
  have hr : 0 ≤ ε / L := div_nonneg hε.le hL.le
  have hvol_le : MeasureTheory.volume Y ≤
      (C.card : ℝ≥0∞) * ENNReal.ofReal ((ε / L) ^ d * unitBallVolume d) := by
    calc MeasureTheory.volume Y
        ≤ MeasureTheory.volume (⋃ x ∈ C, Metric.closedBall x (ε / L)) := measure_mono hsub
      _ ≤ ∑ x ∈ C, MeasureTheory.volume (Metric.closedBall x (ε / L)) :=
          measure_biUnion_finset_le C (fun x ↦ Metric.closedBall x (ε / L))
      _ = ∑ _x ∈ C, ENNReal.ofReal ((ε / L) ^ d * unitBallVolume d) := by
          refine Finset.sum_congr rfl fun x _ ↦ volume_closedBall_euclidean d x hr
      _ = (C.card : ℝ≥0∞) * ENNReal.ofReal ((ε / L) ^ d * unitBallVolume d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hY_ne_top : MeasureTheory.volume Y ≠ ⊤ := hY.measure_lt_top.ne
  have hball_ne_top : ENNReal.ofReal ((ε / L) ^ d * unitBallVolume d) ≠ ⊤ :=
    ENNReal.ofReal_ne_top
  have hreal_le : (MeasureTheory.volume Y).toReal ≤
      (C.card : ℝ) * ((ε / L) ^ d * unitBallVolume d) := by
    have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top C.card) hball_ne_top)
      hvol_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hr d) (unitBallVolume_pos d).le)] at h1
    exact h1
  have hC_le_N : (C.card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Finset.card_image_le.trans_eq (Fintype.card_fin N))
  have hscale_pos : 0 < (ε / L) ^ d * unitBallVolume d :=
    mul_pos (pow_pos (div_pos hε hL) d) (unitBallVolume_pos d)
  have hreal_le_N : (MeasureTheory.volume Y).toReal ≤
      (N : ℝ) * ((ε / L) ^ d * unitBallVolume d) :=
    hreal_le.trans (mul_le_mul_of_nonneg_right hC_le_N hscale_pos.le)
  rw [sampleComplexityLowerBound_def]
  have hvol0_pos : 0 < unitBallVolume d := unitBallVolume_pos d
  have hdiv : (MeasureTheory.volume Y).toReal / ((ε / L) ^ d * unitBallVolume d) ≤ (N : ℝ) :=
    (div_le_iff₀ hscale_pos).mpr hreal_le_N
  have halg : ((MeasureTheory.volume Y).toReal / unitBallVolume d) * (L / ε) ^ d =
      (MeasureTheory.volume Y).toReal / ((ε / L) ^ d * unitBallVolume d) := by
    rw [div_pow, div_pow]
    field_simp
  linarith

/-- Covering-number form of the sample complexity lower bound: for any compact `Y ⊆ ℝᵈ` and
`L > 0, ε > 0`, `N₀(ε) ≤ Metric.coveringNumber (Real.toNNReal (ε / L)) Y`. -/
theorem coveringNumber_ge_sampleComplexityLowerBound {d : ℕ}
    {Y : Set (EuclideanSpace ℝ (Fin d))} (hY : IsCompact Y)
    {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    ENNReal.ofReal (sampleComplexityLowerBound d
      (MeasureTheory.volume (Y : Set (EuclideanSpace ℝ (Fin d)))).toReal L ε) ≤
      (Metric.coveringNumber (Real.toNNReal (ε / L)) Y : ℝ≥0∞) := by
  let δ : ℝ≥0 := Real.toNNReal (ε / L)
  let M : ℕ∞ := Metric.coveringNumber δ Y
  by_cases hM_top : M = ⊤
  · change ENNReal.ofReal _ ≤ (M : ℝ≥0∞)
    rw [hM_top]
    simp
  · obtain ⟨C, _, hCcov, hCM⟩ :
        ∃ C : Set (EuclideanSpace ℝ (Fin d)), C ⊆ Y ∧ Metric.IsCover δ Y C ∧ C.encard ≤ M := by
      by_contra h_none
      push Not at h_none
      have hle : M + 1 ≤ M := by
        change M + 1 ≤ Metric.coveringNumber δ Y
        rw [Metric.coveringNumber]
        refine le_iInf fun C ↦ le_iInf fun hCY ↦ le_iInf fun hCcov ↦ ?_
        exact Order.add_one_le_of_lt (h_none C hCY hCcov)
      generalize hM_eq : M = m at hM_top hle
      rcases m with _ | n
      · exact hM_top rfl
      · change (n : ℕ∞) + 1 ≤ (n : ℕ∞) at hle
        norm_cast at hle
        omega
    have hCfin : C.Finite :=
      Set.encard_lt_top_iff.mp (lt_of_le_of_lt hCM (lt_top_iff_ne_top.mpr hM_top))
    let yData : Fin hCfin.toFinset.card → EuclideanSpace ℝ (Fin d) :=
      fun i ↦ (hCfin.toFinset.equivFin.symm i).1
    have hdelta : IsDeltaCover Y yData (ε / L) := by
      rw [isDeltaCover_iff_metricIsCover Y yData (div_nonneg hε.le hL.le)]
      have hrange : Set.range yData = C := by
        ext x
        simp only [Set.mem_range, yData]
        constructor
        · rintro ⟨i, rfl⟩
          exact hCfin.mem_toFinset.mp (hCfin.toFinset.equivFin.symm i).2
        · intro hx
          refine ⟨hCfin.toFinset.equivFin ⟨x, hCfin.mem_toFinset.mpr hx⟩, ?_⟩
          simp
      rwa [hrange]
    have hcard := card_ge_sampleComplexityLowerBound_of_isDeltaCover hY hL hε hdelta
    have hcard_enat : ENNReal.ofReal (sampleComplexityLowerBound d
        (MeasureTheory.volume (Y : Set (EuclideanSpace ℝ (Fin d)))).toReal L ε) ≤
        ((hCfin.toFinset.card : ℕ∞) : ℝ≥0∞) := by
      simpa [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hcard
    have hC_enat : (hCfin.toFinset.card : ℕ∞) ≤ M := by
      simpa [hCfin.encard_eq_coe_toFinset_card] using hCM
    exact hcard_enat.trans (ENat.toENNReal_le.mpr hC_enat)

end SampleComplexityLowerBound

end Papers.arxiv_2210_12547
