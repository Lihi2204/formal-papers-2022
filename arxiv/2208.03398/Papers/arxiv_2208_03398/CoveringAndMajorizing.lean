module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shih-Yu Chang, "Geometric Approach For
   Majorizing Measures", arXiv:2208.03398, https://arxiv.org/abs/2208.03398. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03398.Defs
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import PaperLib.Probability.GenericChaining.GammaAlpha
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Covering Number Volume Bounds and Majorizing Measures in `ℝ^n`

This module formalizes Sections 3 and 4 of Shih-Yu Chang,
*Geometric Approach For Majorizing Measures* (`arXiv:2208.03398`,
`GeometricApproach_GC_v2.tex`), using only standard Lean axioms.

## Main declarations

- `eq12_covering_volume_lower` and `eq12_covering_volume_upper`: Euclidean volume lower and
  internal-ball-guarded upper covering bounds.
- `coveringNumber_convexHull_le_volRatio_mul`,
  `externalCoveringNumber_convexHull_le_volRatio_mul`, and
  `coveringNumber_convexHull_le_volRatio_mul_coveringNumber`: unconditional convex-homothety
  bounds relating the covering numbers of `conv(T)` and `T` via `volRatio T * 3 ^ n` for every
  `ε > 0`.
- `lemma4_coveringNumber_polyhedra` and `lemma5_coveringNumber_general`: covering-number bounds for
  polyhedral and Minkowski-average compact sets.
- `exists_const_gammaAlpha_convexHull_le`, `theorem2_majorizing_measures_polyhedra`,
  `theorem3_majorizing_measures_general`, and `reverse_dudley_counterexample`: finite-dimensional
  generic chaining inequality `γ_α(conv(T)) ≤ L * γ_α(T)` for all bounded `T ⊆ ℝ^n`, together
  with the counterexample showing that the reverse Dudley inequality fails in general.

## Source correspondence

- `\label{eq:CoveringAndPacking2016}` (`GeometricApproach_GC_v2.tex:337-342`):
  `eq12_covering_volume_lower` and `eq12_covering_volume_upper`.
- `\label{lma:Th convering num upper bound poly}` (`GeometricApproach_GC_v2.tex:346-372`):
  `lemma4_coveringNumber_polyhedra` (generalized unconditionally by
  `coveringNumber_convexHull_le_volRatio_mul`).
- `\label{lma:Th convering num upper bound gen}` (`GeometricApproach_GC_v2.tex:374-400`):
  `lemma5_coveringNumber_general`.
- `\label{thm:eq 2.130 in talagrand2021upper Book Poly}` (`GeometricApproach_GC_v2.tex:411-436`):
  `theorem2_majorizing_measures_polyhedra` (via `exists_const_gammaAlpha_convexHull_le`).
- `\label{thm:eq 2.130 in talagrand2021upper Book Gen}` (`GeometricApproach_GC_v2.tex:440-465`):
  `theorem3_majorizing_measures_general` (via `exists_const_gammaAlpha_convexHull_le`).

## Mathematical notes

In Section 3 (`GeometricApproach_GC_v2.tex:363, 391`), the proofs of Lemmas 4 and 5 invoke the
inner-ball upper bound of Eq. (17) on `conv(T)` without checking `ε B ⊂ conv(T)`; here
`coveringNumber_convexHull_le_volRatio_mul` establishes the lemma statements unconditionally for all
`ε > 0`. In Section 4 (`GeometricApproach_GC_v2.tex:427-435, 456-464`), the proofs of Theorems 2
and 3 rely on an invalid reverse Dudley inequality (`reverse_dudley_counterexample`) and an
untruncated `(0, ∞)` integral; the theorem statements themselves hold unconditionally in `ℝ^n` and
are proved directly via dyadic Euclidean grid covers. See `README.md#formalization-notes`.
-/

open scoped Pointwise NNReal ENNReal
open MeasureTheory Metric Set

namespace Papers.arxiv_2208_03398

public section

/-! ### Private volume, covering, and grid helpers -/

private lemma volume_unitClosedBall_pos (n : ℕ) :
    0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  refine volume_real_pos_of_interior_nonempty (isCompact_closedBall 0 1) ?_
  exact ⟨0, mem_interior.mpr ⟨ball 0 1, ball_subset_closedBall, isOpen_ball,
    mem_ball_self zero_lt_one⟩⟩

private lemma closedBall_zero_eq_smul {n : ℕ} {r : ℝ} (hr : 0 < r) :
    closedBall (0 : EuclideanSpace ℝ (Fin n)) r =
      r • closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
  ext x
  simp only [mem_closedBall_zero_iff, mem_smul_set_iff_inv_smul_mem₀ hr.ne',
    norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr, mul_one]

private lemma volume_closedBall_eq {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    volume (closedBall c r) =
      ENNReal.ofReal (r ^ n) * volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [Measure.addHaar_closedBall_center volume c r, closedBall_zero_eq_smul hr,
    Measure.addHaar_smul_of_nonneg volume hr.le, finrank_euclideanSpace_fin]

private lemma volume_affine_homothety {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hc : 0 ≤ c) (s : Set (EuclideanSpace ℝ (Fin n))) :
    volume ((fun a ↦ v + c • a) '' s) = ENNReal.ofReal (c ^ n) * volume s := by
  have himg : (fun a ↦ v + c • a) '' s = (fun w ↦ (-v) + w) ⁻¹' (c • s) := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      simp [neg_add_cancel_left]
    · rintro ⟨a, ha, hax⟩
      refine ⟨a, ha, ?_⟩
      have h1 := congrArg (fun u ↦ v + u) hax
      dsimp only at h1
      simpa [add_neg_cancel_left] using h1
  rw [himg, measure_preimage_add volume (-v) (c • s),
    Measure.addHaar_smul_of_nonneg volume hc, finrank_euclideanSpace_fin]

private lemma coveringNumber_ne_top_of_isCompact {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε A ≠ ⊤ := by
  rcases Metric.exists_finite_isCover_of_isCompact hε.ne' hA with ⟨N, hNA, hNfin, hNcov⟩
  have hle : Metric.coveringNumber ε A ≤ N.encard := hNcov.coveringNumber_le_encard hNA
  exact ne_top_of_le_ne_top hNfin.encard_lt_top.ne hle

private lemma externalCoveringNumber_ne_top_of_isCompact {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.externalCoveringNumber ε A ≠ ⊤ :=
  ne_top_of_le_ne_top (coveringNumber_ne_top_of_isCompact hA hε)
    (Metric.externalCoveringNumber_le_coveringNumber ε A)

private lemma packingNumber_ne_top_of_isCompact {n : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsCompact A) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε A ≠ ⊤ := by
  have hhalf : 0 < ε / 2 := half_pos hε
  have hle : Metric.packingNumber ε A ≤ Metric.externalCoveringNumber (ε / 2) A := by
    have hmul : 2 * (ε / 2) = ε := by
      ext
      push_cast
      ring
    simpa [hmul] using Metric.packingNumber_two_mul_le_externalCoveringNumber (ε / 2) A
  exact ne_top_of_le_ne_top (externalCoveringNumber_ne_top_of_isCompact hA hhalf) hle

private lemma exists_set_encard_eq_externalCoveringNumber {X : Type*} [PseudoEMetricSpace X]
    {ε : ℝ≥0} {A : Set X} (h : Metric.externalCoveringNumber ε A ≠ ⊤) :
    ∃ C : Set X, C.Finite ∧ Metric.IsCover ε A C ∧
      C.encard = Metric.externalCoveringNumber ε A := by
  set m : ℕ := (Metric.externalCoveringNumber ε A).toNat
  have hm : (m : ℕ∞) = Metric.externalCoveringNumber ε A := ENat.natCast_toNat h
  by_contra hnone
  push Not at hnone
  have hge : ∀ C : Set X, Metric.IsCover ε A C → ((m + 1 : ℕ) : ℕ∞) ≤ C.encard := by
    intro C hC
    have hle_m : (m : ℕ∞) ≤ C.encard := hm.symm ▸ hC.externalCoveringNumber_le_encard
    by_contra hlt
    have hlt' : C.encard < ((m + 1 : ℕ) : ℕ∞) := not_le.mp hlt
    have hle' : C.encard ≤ (m : ℕ∞) := Order.le_of_lt_add_one hlt'
    have heq : C.encard = (m : ℕ∞) := le_antisymm hle' hle_m
    have hfin : C.Finite := Set.finite_of_encard_le_coe hle'
    exact hnone C hfin hC (heq.trans hm)
  have hinf : ((m + 1 : ℕ) : ℕ∞) ≤ Metric.externalCoveringNumber ε A := by
    rw [Metric.externalCoveringNumber]
    exact le_iInf fun C ↦ le_iInf fun hC ↦ hge C hC
  rw [← hm] at hinf
  exact absurd (ENat.natCast_le_natCast.mp hinf) (by omega)

/-! ### Section 3: Background volume covering bounds -/

/-- Volume lower bound for the external covering number of a compact set in `ℝ^n`. -/
theorem eq12_covering_volume_lower {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsCompact A) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.externalCoveringNumber ε A ≠ ⊤ ∧
      ((1 / (ε : ℝ)) ^ n) *
        (volume.real A / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
        ((Metric.externalCoveringNumber ε A).toNat : ℝ) := by
  have hne : Metric.externalCoveringNumber ε A ≠ ⊤ :=
    externalCoveringNumber_ne_top_of_isCompact hA hε
  refine ⟨hne, ?_⟩
  rcases exists_set_encard_eq_externalCoveringNumber hne with ⟨C, hCfin, hCcov, hCcard⟩
  have hsub : A ⊆ ⋃ y ∈ hCfin.toFinset, closedBall y (ε : ℝ) := by
    intro x hx
    have hx' : x ∈ ⋃ y ∈ C, closedBall y (ε : ℝ) :=
      (Metric.isCover_iff_subset_iUnion_closedBall.mp hCcov) hx
    rcases mem_iUnion₂.mp hx' with ⟨y, hyC, hxy⟩
    exact mem_iUnion₂.mpr ⟨y, hCfin.mem_toFinset.mpr hyC, hxy⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hvol_le : volume A ≤
      (hCfin.toFinset.card : ℝ≥0∞) *
        (ENNReal.ofReal ((ε : ℝ) ^ n) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    calc
      volume A ≤ volume (⋃ y ∈ hCfin.toFinset, closedBall y (ε : ℝ)) := measure_mono hsub
      _ ≤ ∑ y ∈ hCfin.toFinset, volume (closedBall y (ε : ℝ)) :=
        measure_biUnion_finset_le hCfin.toFinset _
      _ = ∑ _y ∈ hCfin.toFinset,
          (ENNReal.ofReal ((ε : ℝ) ^ n) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
        refine Finset.sum_congr rfl fun y _ ↦ volume_closedBall_eq y hε_pos
      _ = (hCfin.toFinset.card : ℝ≥0∞) *
          (ENNReal.ofReal ((ε : ℝ) ^ n) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
  have hball_ne_top : volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  have hrhs_ne_top :
      (hCfin.toFinset.card : ℝ≥0∞) *
        (ENNReal.ofReal ((ε : ℝ) ^ n) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ≠ ⊤ := by
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hball_ne_top)
  have hreal : volume.real A ≤
      (hCfin.toFinset.card : ℝ) *
        ((ε : ℝ) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have htr := ENNReal.toReal_mono hrhs_ne_top hvol_le
    simpa [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ (ε : ℝ) ^ n)] using htr
  have hcard_eq : hCfin.toFinset.card = (Metric.externalCoveringNumber ε A).toNat := by
    have h1 : (hCfin.toFinset.card : ℕ∞) = Metric.externalCoveringNumber ε A := by
      rw [← hCcard, hCfin.encard_eq_coe_toFinset_card]
    simpa using congrArg ENat.toNat h1
  rw [hcard_eq] at hreal
  have hBpos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    volume_unitClosedBall_pos n
  have hdenom : 0 < (ε : ℝ) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    mul_pos (pow_pos hε_pos n) hBpos
  have hdiv : volume.real A /
      ((ε : ℝ) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
      ((Metric.externalCoveringNumber ε A).toNat : ℝ) :=
    (div_le_iff₀ hdenom).mpr hreal
  have heq : ((1 / (ε : ℝ)) ^ n) *
      (volume.real A / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) =
      volume.real A /
        ((ε : ℝ) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    rw [one_div_pow]
    ring
  rwa [heq]

/-- Volume upper bound for the internal covering number of a compact convex set containing a
closed ball of radius `ε`. -/
theorem eq12_covering_volume_upper {n : ℕ} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA_comp : IsCompact A) (hA_conv : Convex ℝ A) {ε : ℝ≥0} (hε : 0 < ε)
    (hball : ∃ x₀ : EuclideanSpace ℝ (Fin n), closedBall x₀ (ε : ℝ) ⊆ A) :
    ((Metric.coveringNumber ε A).toNat : ℝ) ≤
      ((3 / (ε : ℝ)) ^ n) *
        (volume.real A / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  rcases hball with ⟨x₀, hx₀⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  have hpack_ne : Metric.packingNumber ε A ≠ ⊤ := packingNumber_ne_top_of_isCompact hA_comp hε
  set P : Set (EuclideanSpace ℝ (Fin n)) := Metric.maximalSeparatedSet ε A
  have hP_sub : P ⊆ A := Metric.maximalSeparatedSet_subset
  have hP_sep : Metric.IsSeparated ε P := Metric.isSeparated_maximalSeparatedSet
  have hP_card : P.encard = Metric.packingNumber ε A :=
    Metric.encard_maximalSeparatedSet hpack_ne
  have hP_fin : P.Finite := Set.finite_of_encard_le_coe
    (show P.encard ≤ ((Metric.packingNumber ε A).toNat : ℕ∞) by
      rw [hP_card, ENat.natCast_toNat hpack_ne])
  have hcov_le_P : (Metric.coveringNumber ε A).toNat ≤ hP_fin.toFinset.card := by
    have h1 : Metric.coveringNumber ε A ≤ (hP_fin.toFinset.card : ℕ∞) := by
      rw [← hP_fin.encard_eq_coe_toFinset_card, hP_card]
      exact Metric.coveringNumber_le_packingNumber ε A
    simpa using ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ (x₀ - ((3 : ℝ) / 2) • x₀) + ((3 : ℝ) / 2) • y
  have hdisj : (hP_fin.toFinset : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint
      (fun z ↦ closedBall z ((ε : ℝ) / 2)) := by
    intro z₁ hz₁ z₂ hz₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    have hz₁P : z₁ ∈ P := hP_fin.mem_toFinset.mp hz₁
    have hz₂P : z₂ ∈ P := hP_fin.mem_toFinset.mp hz₂
    have hsep : (ε : ℝ≥0∞) < edist z₁ z₂ := hP_sep hz₁P hz₂P hne
    have hdist_le : dist z₁ z₂ ≤ (ε : ℝ) := by
      have h1 : dist z₁ w ≤ (ε : ℝ) / 2 := by
        simpa [dist_comm] using mem_closedBall.mp hw₁
      have h2 : dist w z₂ ≤ (ε : ℝ) / 2 := mem_closedBall.mp hw₂
      linarith [dist_triangle z₁ w z₂]
    have hed : edist z₁ z₂ ≤ (ε : ℝ≥0∞) := by
      rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hdist_le
    exact not_le_of_gt hsep hed
  have hunion_sub : (⋃ z ∈ hP_fin.toFinset, closedBall z ((ε : ℝ) / 2)) ⊆ f '' A := by
    intro w hw
    rcases mem_iUnion₂.mp hw with ⟨z, hz, hwz⟩
    have hzA : z ∈ A := hP_sub (hP_fin.mem_toFinset.mp hz)
    have hnorm_wz : ‖w - z‖ ≤ (ε : ℝ) / 2 := by
      simpa [mem_closedBall, dist_eq_norm] using hwz
    have hball_mem : x₀ + (2 : ℝ) • (w - z) ∈ A := by
      apply hx₀
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
      linarith
    have hyA : ((2 : ℝ) / 3) • z + ((1 : ℝ) / 3) • (x₀ + (2 : ℝ) • (w - z)) ∈ A :=
      hA_conv hzA hball_mem (by positivity) (by positivity) (by norm_num)
    refine ⟨((2 : ℝ) / 3) • z + ((1 : ℝ) / 3) • (x₀ + (2 : ℝ) • (w - z)), hyA, ?_⟩
    dsimp only [f]
    module
  have hvol_le :
      (hP_fin.toFinset.card : ℝ≥0∞) *
        (ENNReal.ofReal (((ε : ℝ) / 2) ^ n) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
        ENNReal.ofReal (((3 : ℝ) / 2) ^ n) * volume A := by
    calc
      (hP_fin.toFinset.card : ℝ≥0∞) *
          (ENNReal.ofReal (((ε : ℝ) / 2) ^ n) *
            volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
          = ∑ _z ∈ hP_fin.toFinset,
              (ENNReal.ofReal (((ε : ℝ) / 2) ^ n) *
                volume (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ z ∈ hP_fin.toFinset, volume (closedBall z ((ε : ℝ) / 2)) := by
            refine Finset.sum_congr rfl fun z _ ↦ (volume_closedBall_eq z (half_pos hε_pos)).symm
      _ = volume (⋃ z ∈ hP_fin.toFinset, closedBall z ((ε : ℝ) / 2)) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ isClosed_closedBall.measurableSet).symm
      _ ≤ volume (f '' A) := measure_mono hunion_sub
      _ = ENNReal.ofReal (((3 : ℝ) / 2) ^ n) * volume A :=
            volume_affine_homothety (x₀ - ((3 : ℝ) / 2) • x₀) (by positivity) A
  have hrhs_ne_top : ENNReal.ofReal (((3 : ℝ) / 2) ^ n) * volume A ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hA_comp.measure_lt_top.ne
  have hreal :
      (hP_fin.toFinset.card : ℝ) *
        (((ε : ℝ) / 2) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) ≤
        ((3 : ℝ) / 2) ^ n * volume.real A := by
    have htr := ENNReal.toReal_mono hrhs_ne_top hvol_le
    simpa [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ((ε : ℝ) / 2) ^ n),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ ((3 : ℝ) / 2) ^ n)] using htr
  have hBpos : 0 < volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    volume_unitClosedBall_pos n
  have hdenom : 0 < ((ε : ℝ) / 2) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    mul_pos (pow_pos (half_pos hε_pos) n) hBpos
  have hP_le : (hP_fin.toFinset.card : ℝ) ≤
      ((3 / (ε : ℝ)) ^ n) *
        (volume.real A / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
    have hdiv := (le_div_iff₀ hdenom).mpr hreal
    have heq : (((3 : ℝ) / 2) ^ n * volume.real A) /
        (((ε : ℝ) / 2) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) =
        ((3 / (ε : ℝ)) ^ n) *
          (volume.real A / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
      have hpow : ((3 : ℝ) / 2) ^ n / ((ε : ℝ) / 2) ^ n = (3 / (ε : ℝ)) ^ n := by
        rw [← div_pow]
        congr 1
        field_simp [hε_pos.ne']
      calc
        (((3 : ℝ) / 2) ^ n * volume.real A) /
            (((ε : ℝ) / 2) ^ n * volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
            = (((3 : ℝ) / 2) ^ n / ((ε : ℝ) / 2) ^ n) *
                (volume.real A / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
              ring
        _ = ((3 / (ε : ℝ)) ^ n) *
              (volume.real A / volume.real (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
              rw [hpow]
    rwa [heq] at hdiv
  exact (Nat.cast_le.mpr hcov_le_P).trans hP_le

/-! ### Section 3: Unconditional convex-homothety covering bound and Lemmas 4 & 5 -/

/-- Unconditional convex-homothety covering bound: for every compact `T ⊆ ℝ^n` with nonempty
interior and every `ε > 0`, the internal `ε`-covering number of `conv(T)` is at most
`volRatio T * 3^n` times the external `ε`-covering number of `T`. -/
theorem coveringNumber_convexHull_le_volRatio_mul {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_comp : IsCompact T)
    (hT_int : (interior T).Nonempty) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.externalCoveringNumber ε T ≠ ⊤ ∧
      Metric.coveringNumber ε T ≠ ⊤ ∧
      Metric.coveringNumber ε (convexHull ℝ T) ≠ ⊤ ∧
      ((Metric.coveringNumber ε (convexHull ℝ T)).toNat : ℝ) ≤
        volRatio T * (3 : ℝ) ^ n * ((Metric.externalCoveringNumber ε T).toNat : ℝ) := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := convexHull ℝ T
  have hK_comp : IsCompact K := isCompact_convexHull_euclidean hT_comp
  have hK_conv : Convex ℝ K := convex_convexHull ℝ T
  have hT_ext_ne : Metric.externalCoveringNumber ε T ≠ ⊤ :=
    externalCoveringNumber_ne_top_of_isCompact hT_comp hε
  have hT_cov_ne : Metric.coveringNumber ε T ≠ ⊤ :=
    coveringNumber_ne_top_of_isCompact hT_comp hε
  have hK_cov_ne : Metric.coveringNumber ε K ≠ ⊤ :=
    coveringNumber_ne_top_of_isCompact hK_comp hε
  refine ⟨hT_ext_ne, hT_cov_ne, hK_cov_ne, ?_⟩
  have hpack_ne : Metric.packingNumber ε K ≠ ⊤ := packingNumber_ne_top_of_isCompact hK_comp hε
  set P : Set (EuclideanSpace ℝ (Fin n)) := Metric.maximalSeparatedSet ε K
  have hP_sub : P ⊆ K := Metric.maximalSeparatedSet_subset
  have hP_sep : Metric.IsSeparated ε P := Metric.isSeparated_maximalSeparatedSet
  have hP_card : P.encard = Metric.packingNumber ε K :=
    Metric.encard_maximalSeparatedSet hpack_ne
  have hP_fin : P.Finite := Set.finite_of_encard_le_coe
    (show P.encard ≤ ((Metric.packingNumber ε K).toNat : ℕ∞) by
      rw [hP_card, ENat.natCast_toNat hpack_ne])
  have hcov_le_P : (Metric.coveringNumber ε K).toNat ≤ hP_fin.toFinset.card := by
    have h1 : Metric.coveringNumber ε K ≤ (hP_fin.toFinset.card : ℕ∞) := by
      rw [← hP_fin.encard_eq_coe_toFinset_card, hP_card]
      exact Metric.coveringNumber_le_packingNumber ε K
    simpa using ENat.toNat_le_toNat h1 (ENat.natCast_ne_top _)
  -- Step 1: For any `y`, bound `P.card * volume.real (K ∩ closedBall y ε) ≤ 3^n * volume.real K`.
  have hlocal : ∀ y : EuclideanSpace ℝ (Fin n),
      (hP_fin.toFinset.card : ℝ) * volume.real (K ∩ closedBall y (ε : ℝ)) ≤
        (3 : ℝ) ^ n * volume.real K := by
    intro y
    set Ay : Set (EuclideanSpace ℝ (Fin n)) := K ∩ closedBall y (ε : ℝ)
    have hAy_comp : IsCompact Ay := hK_comp.inter_right isClosed_closedBall
    let S : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n)) :=
      fun z ↦ (fun a ↦ ((2 : ℝ) / 3) • z + ((1 : ℝ) / 3) • a) '' Ay
    have hS_sub : ∀ z ∈ hP_fin.toFinset, S z ⊆ K := by
      intro z hz x hx
      rcases hx with ⟨a, ha, rfl⟩
      exact hK_conv (hP_sub (hP_fin.mem_toFinset.mp hz)) ha.1
        (by positivity) (by positivity) (by norm_num)
    have hS_meas : ∀ z ∈ hP_fin.toFinset, MeasurableSet (S z) := by
      intro z _
      have hcont : Continuous (fun a : EuclideanSpace ℝ (Fin n) ↦
          ((2 : ℝ) / 3) • z + ((1 : ℝ) / 3) • a) :=
        continuous_const.add (continuous_id.const_smul ((1 : ℝ) / 3))
      exact (hAy_comp.image hcont).isClosed.measurableSet
    have hS_disj : (hP_fin.toFinset : Set (EuclideanSpace ℝ (Fin n))).PairwiseDisjoint S := by
      intro z₁ hz₁ z₂ hz₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
      dsimp only at hba
      have hz₁P : z₁ ∈ P := hP_fin.mem_toFinset.mp hz₁
      have hz₂P : z₂ ∈ P := hP_fin.mem_toFinset.mp hz₂
      have hsep : (ε : ℝ≥0∞) < edist z₁ z₂ := hP_sep hz₁P hz₂P hne
      have hdiff : z₁ - z₂ = ((1 : ℝ) / 2) • (b - a) := by
        have hlin : ((2 : ℝ) / 3) • (z₁ - z₂) = ((1 : ℝ) / 3) • (b - a) := by
          rw [smul_sub, smul_sub]
          calc
            ((2 : ℝ) / 3) • z₁ - ((2 : ℝ) / 3) • z₂
                = (((2 : ℝ) / 3) • z₁ + ((1 : ℝ) / 3) • a) - ((2 : ℝ) / 3) • z₂ -
                    ((1 : ℝ) / 3) • a := by abel
            _ = (((2 : ℝ) / 3) • z₂ + ((1 : ℝ) / 3) • b) - ((2 : ℝ) / 3) • z₂ -
                    ((1 : ℝ) / 3) • a := by rw [← hba]
            _ = ((1 : ℝ) / 3) • b - ((1 : ℝ) / 3) • a := by abel
        calc
          z₁ - z₂ = ((3 : ℝ) / 2) • (((2 : ℝ) / 3) • (z₁ - z₂)) := by
            rw [smul_smul]; norm_num
          _ = ((3 : ℝ) / 2) • (((1 : ℝ) / 3) • (b - a)) := by rw [hlin]
          _ = ((1 : ℝ) / 2) • (b - a) := by rw [smul_smul]; norm_num
      have hdist_le : dist z₁ z₂ ≤ (ε : ℝ) := by
        have h1 : dist b y ≤ (ε : ℝ) := mem_closedBall.mp hb.2
        have h2 : dist y a ≤ (ε : ℝ) := by simpa [dist_comm] using mem_closedBall.mp ha.2
        have hba_le : dist b a ≤ (ε : ℝ) + (ε : ℝ) := (dist_triangle b y a).trans (add_le_add h1 h2)
        rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          ← dist_eq_norm]
        linarith
      have hed : edist z₁ z₂ ≤ (ε : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hdist_le
      exact not_le_of_gt hsep hed
    have hvol_le :
        (hP_fin.toFinset.card : ℝ≥0∞) * (ENNReal.ofReal (((1 : ℝ) / 3) ^ n) * volume Ay) ≤
          volume K := by
      calc
        (hP_fin.toFinset.card : ℝ≥0∞) * (ENNReal.ofReal (((1 : ℝ) / 3) ^ n) * volume Ay)
            = ∑ _z ∈ hP_fin.toFinset, (ENNReal.ofReal (((1 : ℝ) / 3) ^ n) * volume Ay) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ z ∈ hP_fin.toFinset, volume (S z) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              exact (volume_affine_homothety (((2 : ℝ) / 3) • z) (by positivity) Ay).symm
        _ = volume (⋃ z ∈ hP_fin.toFinset, S z) :=
              (measure_biUnion_finset hS_disj hS_meas).symm
        _ ≤ volume K := measure_mono (iUnion₂_subset hS_sub)
    have hreal : (hP_fin.toFinset.card : ℝ) * (((1 : ℝ) / 3) ^ n * volume.real Ay) ≤
        volume.real K := by
      have htr := ENNReal.toReal_mono hK_comp.measure_lt_top.ne hvol_le
      simpa [Measure.real, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (by positivity : 0 ≤ ((1 : ℝ) / 3) ^ n)] using htr
    have hmul := mul_le_mul_of_nonneg_left hreal (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n)
    have hcancel :
        (3 : ℝ) ^ n *
          ((hP_fin.toFinset.card : ℝ) * (((1 : ℝ) / 3) ^ n * volume.real Ay)) =
          (hP_fin.toFinset.card : ℝ) * volume.real Ay := by
      have h3 : (3 : ℝ) ^ n * ((1 : ℝ) / 3) ^ n = 1 := by
        rw [← mul_pow]
        norm_num
      calc
        (3 : ℝ) ^ n * ((hP_fin.toFinset.card : ℝ) * (((1 : ℝ) / 3) ^ n * volume.real Ay))
            = (hP_fin.toFinset.card : ℝ) *
                (((3 : ℝ) ^ n * ((1 : ℝ) / 3) ^ n) * volume.real Ay) := by ring
        _ = (hP_fin.toFinset.card : ℝ) * volume.real Ay := by rw [h3, one_mul]
    linarith
  -- Step 2: Sum over a minimal finite external `ε`-cover `C` of `T`.
  rcases exists_set_encard_eq_externalCoveringNumber hT_ext_ne with ⟨C, hCfin, hCcov, hCcard⟩
  have hT_sub : T ⊆ ⋃ y ∈ hCfin.toFinset, (K ∩ closedBall y (ε : ℝ)) := by
    intro x hx
    have hx' : x ∈ ⋃ y ∈ C, closedBall y (ε : ℝ) :=
      (Metric.isCover_iff_subset_iUnion_closedBall.mp hCcov) hx
    rcases mem_iUnion₂.mp hx' with ⟨y, hyC, hxy⟩
    exact mem_iUnion₂.mpr ⟨y, hCfin.mem_toFinset.mpr hyC, subset_convexHull ℝ T hx, hxy⟩
  have hvolT_le : volume T ≤ ∑ y ∈ hCfin.toFinset, volume (K ∩ closedBall y (ε : ℝ)) :=
    (measure_mono hT_sub).trans (measure_biUnion_finset_le hCfin.toFinset _)
  have hsum_ne_top : (∑ y ∈ hCfin.toFinset, volume (K ∩ closedBall y (ε : ℝ))) ≠ ⊤ := by
    refine ne_of_lt (ENNReal.sum_lt_top.mpr fun y _ ↦ ?_)
    exact (measure_mono inter_subset_left).trans_lt hK_comp.measure_lt_top
  have hvolT_real : volume.real T ≤
      ∑ y ∈ hCfin.toFinset, volume.real (K ∩ closedBall y (ε : ℝ)) := by
    have htr := ENNReal.toReal_mono hsum_ne_top hvolT_le
    rw [ENNReal.toReal_sum (fun y _ ↦
      ((measure_mono inter_subset_left).trans_lt hK_comp.measure_lt_top).ne)] at htr
    simpa [Measure.real] using htr
  have hprod_le :
      (hP_fin.toFinset.card : ℝ) * volume.real T ≤
        (hCfin.toFinset.card : ℝ) * ((3 : ℝ) ^ n * volume.real K) := by
    calc
      (hP_fin.toFinset.card : ℝ) * volume.real T
          ≤ (hP_fin.toFinset.card : ℝ) *
              ∑ y ∈ hCfin.toFinset, volume.real (K ∩ closedBall y (ε : ℝ)) :=
            mul_le_mul_of_nonneg_left hvolT_real (Nat.cast_nonneg _)
      _ = ∑ y ∈ hCfin.toFinset,
            (hP_fin.toFinset.card : ℝ) * volume.real (K ∩ closedBall y (ε : ℝ)) := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _y ∈ hCfin.toFinset, ((3 : ℝ) ^ n * volume.real K) :=
            Finset.sum_le_sum fun y _ ↦ hlocal y
      _ = (hCfin.toFinset.card : ℝ) * ((3 : ℝ) ^ n * volume.real K) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hCcard_eq : hCfin.toFinset.card = (Metric.externalCoveringNumber ε T).toNat := by
    have h1 : (hCfin.toFinset.card : ℕ∞) = Metric.externalCoveringNumber ε T := by
      rw [← hCcard, hCfin.encard_eq_coe_toFinset_card]
    simpa using congrArg ENat.toNat h1
  rw [hCcard_eq] at hprod_le
  have hvolT_pos : 0 < volume.real T := volume_real_pos_of_interior_nonempty hT_comp hT_int
  have hP_bound : (hP_fin.toFinset.card : ℝ) ≤
      volRatio T * (3 : ℝ) ^ n * ((Metric.externalCoveringNumber ε T).toNat : ℝ) := by
    have hdiv := (le_div_iff₀ hvolT_pos).mpr hprod_le
    rw [volRatio_def]
    have heq : ((Metric.externalCoveringNumber ε T).toNat : ℝ) * ((3 : ℝ) ^ n * volume.real K) /
        volume.real T =
        (volume.real K / volume.real T) * (3 : ℝ) ^ n *
          ((Metric.externalCoveringNumber ε T).toNat : ℝ) := by
      ring
    rwa [heq] at hdiv
  exact (Nat.cast_le.mpr hcov_le_P).trans hP_bound

/-- External-to-external covering-number bound for the convex hull of a compact set with nonempty
interior. -/
theorem externalCoveringNumber_convexHull_le_volRatio_mul {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_comp : IsCompact T)
    (hT_int : (interior T).Nonempty) {ε : ℝ≥0} (hε : 0 < ε) :
    ((Metric.externalCoveringNumber ε (convexHull ℝ T)).toNat : ℝ) ≤
      volRatio T * (3 : ℝ) ^ n * ((Metric.externalCoveringNumber ε T).toNat : ℝ) := by
  obtain ⟨_, _, hK_ne, hbound⟩ := coveringNumber_convexHull_le_volRatio_mul hT_comp hT_int hε
  have hle : (Metric.externalCoveringNumber ε (convexHull ℝ T)).toNat ≤
      (Metric.coveringNumber ε (convexHull ℝ T)).toNat :=
    ENat.toNat_le_toNat (Metric.externalCoveringNumber_le_coveringNumber ε _) hK_ne
  exact (Nat.cast_le.mpr hle).trans hbound

/-- Internal-to-internal covering-number bound for the convex hull of a compact set with nonempty
interior. -/
theorem coveringNumber_convexHull_le_volRatio_mul_coveringNumber {n : ℕ}
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_comp : IsCompact T)
    (hT_int : (interior T).Nonempty) {ε : ℝ≥0} (hε : 0 < ε) :
    ((Metric.coveringNumber ε (convexHull ℝ T)).toNat : ℝ) ≤
      volRatio T * (3 : ℝ) ^ n * ((Metric.coveringNumber ε T).toNat : ℝ) := by
  obtain ⟨_, hT_cov_ne, _, hbound⟩ := coveringNumber_convexHull_le_volRatio_mul hT_comp hT_int hε
  have hle : (Metric.externalCoveringNumber ε T).toNat ≤ (Metric.coveringNumber ε T).toNat :=
    ENat.toNat_le_toNat (Metric.externalCoveringNumber_le_coveringNumber ε T) hT_cov_ne
  have hvr_nonneg : 0 ≤ volRatio T * (3 : ℝ) ^ n := by
    rw [volRatio_def]
    positivity
  exact hbound.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hvr_nonneg)

/-- Covering-number bound for the convex hull of a compact connected polyhedron with nonempty
interior (both internal and external covering numbers). -/
theorem lemma4_coveringNumber_polyhedra {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_poly : IsCompactPolyhedron T) (_hT_conn : IsConnected T)
    (hT_int : (interior T).Nonempty) {ε : ℝ≥0} (hε : 0 < ε) :
    ((Metric.coveringNumber ε (convexHull ℝ T)).toNat : ℝ) ≤
        volRatio T * (3 : ℝ) ^ n * ((Metric.coveringNumber ε T).toNat : ℝ) ∧
      ((Metric.externalCoveringNumber ε (convexHull ℝ T)).toNat : ℝ) ≤
        volRatio T * (3 : ℝ) ^ n * ((Metric.externalCoveringNumber ε T).toNat : ℝ) :=
  ⟨coveringNumber_convexHull_le_volRatio_mul_coveringNumber hT_poly.isCompact hT_int hε,
    externalCoveringNumber_convexHull_le_volRatio_mul hT_poly.isCompact hT_int hε⟩

/-- Covering-number bound for the convex hull of a compact set with nonempty interior whose
finite Minkowski average equals its convex hull (both internal and external covering numbers). -/
theorem lemma5_coveringNumber_general {n : ℕ} {T : Set (EuclideanSpace ℝ (Fin n))}
    (hT_comp : IsCompact T) (hT_int : (interior T).Nonempty)
    (_hT_avg : ∃ k : ℕ, 1 ≤ k ∧ minkowskiAvg T k = convexHull ℝ T)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ((Metric.coveringNumber ε (convexHull ℝ T)).toNat : ℝ) ≤
        volRatio T * (3 : ℝ) ^ n * ((Metric.coveringNumber ε T).toNat : ℝ) ∧
      ((Metric.externalCoveringNumber ε (convexHull ℝ T)).toNat : ℝ) ≤
        volRatio T * (3 : ℝ) ^ n * ((Metric.externalCoveringNumber ε T).toNat : ℝ) :=
  ⟨coveringNumber_convexHull_le_volRatio_mul_coveringNumber hT_comp hT_int hε,
    externalCoveringNumber_convexHull_le_volRatio_mul hT_comp hT_int hε⟩

/-! ### Section 4: Finite-dimensional generic chaining bounds and Theorems 2 & 3 -/

private lemma sq_le_two_pow_of_ge_four : ∀ k : ℕ, 4 ≤ k → k * k ≤ 2 ^ k
  | 4, _ => by norm_num
  | k + 1, hk => by
    have hk4 : 4 ≤ k ∨ k = 3 := by omega
    rcases hk4 with h4 | rfl
    · have ih := sq_le_two_pow_of_ge_four k h4
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
      rw [hpow]
      nlinarith
    · norm_num

private lemma summable_grid_weights {n : ℕ} (hn : 1 ≤ n) (α : ℝ) :
    Summable (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / α) / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)) := by
  obtain ⟨A, hA⟩ := exists_nat_gt (1 / α)
  set M : ℕ := n * (A + 1) + n
  set K₀ : ℕ := max 4 M
  have hgeom : Summable (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ k) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_norm_bounded_eventually_nat hgeom ?_
  filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
  have hk4 : 4 ≤ k := (le_max_left 4 M).trans hk
  have hkM : M ≤ k := (le_max_right 4 M).trans hk
  have hlin : n * ((A + 1) * k) ≤ 2 ^ k := by
    have h1 : n * ((A + 1) * k) ≤ M * k := by
      dsimp only [M]
      nlinarith
    have h2 : M * k ≤ k * k := Nat.mul_le_mul_right k hkM
    exact h1.trans (h2.trans (sq_le_two_pow_of_ge_four k hk4))
  have hdiv : (A + 1) * k ≤ 2 ^ k / n :=
    (Nat.le_div_iff_mul_le hn).mpr (by simpa [Nat.mul_comm] using hlin)
  have hnum : (2 : ℝ) ^ ((k : ℝ) / α) ≤ (2 : ℝ) ^ (A * k) := by
    have hexp : (k : ℝ) / α ≤ ((A * k : ℕ) : ℝ) := by
      push_cast
      rw [div_eq_mul_inv, mul_comm (A : ℝ) (k : ℝ)]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hA.le) (Nat.cast_nonneg k)
    calc
      (2 : ℝ) ^ ((k : ℝ) / α) ≤ (2 : ℝ) ^ (((A * k : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hexp
      _ = (2 : ℝ) ^ (A * k) := Real.rpow_natCast 2 (A * k)
  have hden : (2 : ℝ) ^ ((A + 1) * k) ≤ ((2 ^ (2 ^ k / n) : ℕ) : ℝ) := by
    push_cast
    exact pow_le_pow_right₀ one_le_two hdiv
  have hpos_term : 0 ≤ (2 : ℝ) ^ ((k : ℝ) / α) / ((2 ^ (2 ^ k / n) : ℕ) : ℝ) := by
    positivity
  rw [Real.norm_of_nonneg hpos_term]
  calc
    (2 : ℝ) ^ ((k : ℝ) / α) / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)
        ≤ (2 : ℝ) ^ (A * k) / (2 : ℝ) ^ ((A + 1) * k) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = ((1 : ℝ) / 2) ^ k := by
          have hexp : (A + 1) * k = A * k + k := by ring
          rw [hexp, pow_add, one_div_pow]
          field_simp

private lemma exists_grid_coord {D : ℝ} (hD : 0 < D) {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht : |t| ≤ D) :
    ∃ j : Fin m, |t - (-D + (2 * (j : ℝ) + 1) * D / (m : ℝ))| ≤ D / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ht_bounds : -D ≤ t ∧ t ≤ D := abs_le.mp ht
  set u : ℝ := (t + D) / (2 * D) * (m : ℝ)
  have hu_nonneg : 0 ≤ u := by
    dsimp only [u]
    exact mul_nonneg (div_nonneg (by linarith) (by positivity)) hm_pos.le
  have hu_le : u ≤ (m : ℝ) := by
    dsimp only [u]
    have hfrac : (t + D) / (2 * D) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    nlinarith
  by_cases hlt : ⌊u⌋₊ < m
  · refine ⟨⟨⌊u⌋₊, hlt⟩, ?_⟩
    have hlo : (⌊u⌋₊ : ℝ) ≤ u := Nat.floor_le hu_nonneg
    have hhi : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
    have hlo' : 2 * (⌊u⌋₊ : ℝ) * D / (m : ℝ) ≤ t + D := by
      have h1 : (⌊u⌋₊ : ℝ) * (2 * D) ≤ (t + D) * (m : ℝ) := by
        have := mul_le_mul_of_nonneg_right hlo (by positivity : 0 ≤ 2 * D)
        dsimp only [u] at this
        have hEq : (t + D) / (2 * D) * (m : ℝ) * (2 * D) = (t + D) * (m : ℝ) := by
          field_simp [hD.ne']
        linarith
      rw [div_le_iff₀ hm_pos]
      linarith
    have hhi' : t + D ≤ 2 * ((⌊u⌋₊ : ℝ) + 1) * D / (m : ℝ) := by
      have h1 : (t + D) * (m : ℝ) ≤ ((⌊u⌋₊ : ℝ) + 1) * (2 * D) := by
        have := mul_le_mul_of_nonneg_right hhi.le (by positivity : 0 ≤ 2 * D)
        dsimp only [u] at this
        have hEq : (t + D) / (2 * D) * (m : ℝ) * (2 * D) = (t + D) * (m : ℝ) := by
          field_simp [hD.ne']
        linarith
      rw [le_div_iff₀ hm_pos]
      linarith
    rw [abs_le]
    have hstep1 : 2 * (⌊u⌋₊ : ℝ) * D / (m : ℝ) =
        (2 * (⌊u⌋₊ : ℝ) + 1) * D / (m : ℝ) - D / (m : ℝ) := by ring
    have hstep2 : 2 * ((⌊u⌋₊ : ℝ) + 1) * D / (m : ℝ) =
        (2 * (⌊u⌋₊ : ℝ) + 1) * D / (m : ℝ) + D / (m : ℝ) := by ring
    constructor <;> linarith
  · have hm_le : m ≤ ⌊u⌋₊ := not_lt.mp hlt
    have hu_eq : u = (m : ℝ) := le_antisymm hu_le
      ((Nat.cast_le.mpr hm_le).trans (Nat.floor_le hu_nonneg))
    have ht_eq : t = D := by
      have h1 : (t + D) / (2 * D) * (m : ℝ) = (m : ℝ) := hu_eq
      have h2 : (t + D) / (2 * D) = 1 := mul_right_cancel₀ hm_pos.ne' (by simpa using h1)
      have h3 : t + D = 2 * D := (div_eq_one_iff_eq (by positivity : 2 * D ≠ 0)).mp h2
      linarith
    refine ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, ?_⟩
    rw [ht_eq, Nat.cast_sub hm, Nat.cast_one]
    have hdiff : D - (-D + (2 * ((m : ℝ) - 1) + 1) * D / (m : ℝ)) = D / (m : ℝ) := by
      field_simp [hm_pos.ne']
      ring
    rw [hdiff, abs_of_pos (div_pos hD hm_pos)]

private lemma hasExternalQuasiCover_closedBall_grid {n : ℕ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {D : ℝ} (hD : 0 < D) {m : ℕ} (hm : 1 ≤ m) :
    ProbabilityTheory.HasExternalQuasiCover (closedBall x₀ D) dist (m ^ n)
      (Real.sqrt (n : ℝ) * D / (m : ℝ)) := by
  let gridPt : (Fin n → Fin m) → EuclideanSpace ℝ (Fin n) :=
    fun f ↦ WithLp.toLp 2 fun i : Fin n ↦
      x₀ i + (-D + (2 * ((f i : ℕ) : ℝ) + 1) * D / (m : ℝ))
  refine ⟨Finset.univ.image gridPt, ?_, ?_⟩
  · calc
      (Finset.univ.image gridPt).card ≤ (Finset.univ : Finset (Fin n → Fin m)).card :=
        Finset.card_image_le
      _ = m ^ n := by simp [Fintype.card_pi]
  · intro x hx
    have hcoord : ∀ i : Fin n, ∃ j : Fin m,
        |(x i - x₀ i) - (-D + (2 * (j : ℝ) + 1) * D / (m : ℝ))| ≤ D / (m : ℝ) := by
      intro i
      have hxi : |x i - x₀ i| ≤ D := by
        have h1 : ‖x i - x₀ i‖ ≤ ‖x - x₀‖ := PiLp.norm_apply_le (x - x₀) i
        have h2 : ‖x - x₀‖ ≤ D := by simpa [mem_closedBall, dist_eq_norm] using hx
        simpa [Real.norm_eq_abs] using h1.trans h2
      exact exists_grid_coord hD hm hxi
    choose f hf using hcoord
    refine ⟨gridPt f, Finset.mem_image_of_mem gridPt (Finset.mem_univ f), ?_⟩
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    have hsum_le : ∑ i : Fin n, ‖(x - gridPt f) i‖ ^ 2 ≤ (n : ℝ) * (D / (m : ℝ)) ^ 2 := by
      calc
        ∑ i : Fin n, ‖(x - gridPt f) i‖ ^ 2
            ≤ ∑ _i : Fin n, (D / (m : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hsub : (x - gridPt f) i =
                  (x i - x₀ i) - (-D + (2 * ((f i : ℕ) : ℝ) + 1) * D / (m : ℝ)) := by
                change x i - (x₀ i + (-D + (2 * ((f i : ℕ) : ℝ) + 1) * D / (m : ℝ))) = _
                ring
              rw [hsub, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
        _ = (n : ℝ) * (D / (m : ℝ)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    calc
      Real.sqrt (∑ i : Fin n, ‖(x - gridPt f) i‖ ^ 2)
          ≤ Real.sqrt ((n : ℝ) * (D / (m : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = Real.sqrt (n : ℝ) * Real.sqrt ((D / (m : ℝ)) ^ 2) :=
            Real.sqrt_mul (Nat.cast_nonneg n) _
      _ = Real.sqrt (n : ℝ) * (D / (m : ℝ)) := by
            rw [Real.sqrt_sq (div_nonneg hD.le hm_pos.le)]
      _ = Real.sqrt (n : ℝ) * D / (m : ℝ) := by ring

/-- Core finite-dimensional generic chaining theorem: for every dimension `n : ℕ` and exponent
`α > 0`, there is a constant `L > 0` depending only on `n` and `α` such that every bounded set
`T ⊆ ℝ^n` satisfies `γ_α(conv(T)) ≤ L * γ_α(T)` (in both `ℝ≥0∞` and `ℝ`), with finite
`ennrealGammaAlpha` on `conv(T)`. -/
theorem exists_const_gammaAlpha_convexHull_le (n : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ L : ℝ, 0 < L ∧
      ∀ T : Set (EuclideanSpace ℝ (Fin n)), Bornology.IsBounded T →
        ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T) ≤
            ENNReal.ofReal L * ProbabilityTheory.ennrealGammaAlpha dist α T ∧
          ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T) ≠ ⊤ ∧
          ProbabilityTheory.gammaAlpha dist α (convexHull ℝ T) ≤
            L * ProbabilityTheory.gammaAlpha dist α T := by
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, zero_lt_one, fun T _ ↦ ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [convexHull_empty, ProbabilityTheory.ennrealGammaAlpha_empty,
        ProbabilityTheory.gammaAlpha_empty]
    · have hT_eq : T = {x₀} := by
        ext y
        constructor
        · intro _
          exact Set.mem_singleton_iff.mpr (Subsingleton.elim y x₀)
        · rintro rfl
          exact hx₀
      rw [hT_eq, convexHull_singleton,
        ProbabilityTheory.ennrealGammaAlpha_singleton (le_of_eq (dist_self x₀)),
        ProbabilityTheory.gammaAlpha_singleton (le_of_eq (dist_self x₀))]
      simp
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    set S : ℝ := ∑' k : ℕ, (2 : ℝ) ^ ((k : ℝ) / α) / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)
    have hsum : Summable (fun k : ℕ ↦ (2 : ℝ) ^ ((k : ℝ) / α) / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)) :=
      summable_grid_weights hn α
    have hS_nonneg : 0 ≤ S := tsum_nonneg fun k ↦ by positivity
    have h2α : (1 : ℝ) < (2 : ℝ) ^ (1 / α) := Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα)
    set L : ℝ := 2 + 2 * (2 : ℝ) ^ (1 / α) * Real.sqrt (n : ℝ) * S
    have hL_pos : 0 < L := by
      dsimp only [L]
      have hterm : 0 ≤ 2 * (2 : ℝ) ^ (1 / α) * Real.sqrt (n : ℝ) * S :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (zero_lt_one.trans h2α).le)
          (Real.sqrt_nonneg _)) hS_nonneg
      linarith
    refine ⟨L, hL_pos, fun T hT_bdd ↦ ?_⟩
    rcases T.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp [convexHull_empty, ProbabilityTheory.ennrealGammaAlpha_empty,
        ProbabilityTheory.gammaAlpha_empty]
    · set D : ℝ := Metric.diam T
      have hD_nonneg : 0 ≤ D := Metric.diam_nonneg
      rcases hD_nonneg.eq_or_lt with hD0 | hD_pos
      · have hT_eq : T = {x₀} := by
          ext y
          constructor
          · intro hy
            have hdist : dist y x₀ ≤ 0 := by
              simpa [D, ← hD0] using Metric.dist_le_diam_of_mem hT_bdd hy hx₀
            exact dist_le_zero.mp hdist
          · rintro rfl
            exact hx₀
        rw [hT_eq, convexHull_singleton,
          ProbabilityTheory.ennrealGammaAlpha_singleton (le_of_eq (dist_self x₀)),
          ProbabilityTheory.gammaAlpha_singleton (le_of_eq (dist_self x₀))]
        simp
      · have hT_sub_ball : T ⊆ closedBall x₀ D := by
          intro x hx
          rw [mem_closedBall]
          exact Metric.dist_le_diam_of_mem hT_bdd hx hx₀
        have hK_sub_ball : convexHull ℝ T ⊆ closedBall x₀ D :=
          convexHull_min hT_sub_ball (convex_closedBall x₀ D)
        have hcov : ∀ k : ℕ, ProbabilityTheory.HasExternalQuasiCover (convexHull ℝ T) dist
            (2 ^ (2 ^ k)) (Real.sqrt (n : ℝ) * D / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)) := by
          intro k
          have hm1 : 1 ≤ 2 ^ (2 ^ k / n) := Nat.one_le_two_pow
          have hgrid := hasExternalQuasiCover_closedBall_grid x₀ hD_pos hm1
          have hcard : (2 ^ (2 ^ k / n)) ^ n ≤ 2 ^ (2 ^ k) := by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self (2 ^ k) n)
          have hgrid' := hgrid.mono_card hcard
          rw [ProbabilityTheory.hasExternalQuasiCover_iff] at hgrid' ⊢
          rcases hgrid' with ⟨F, hFcard, hFcov⟩
          exact ⟨F, hFcard, fun x hx ↦ hFcov x (hK_sub_ball hx)⟩
        have hgc := ProbabilityTheory.IsPseudoQuasiMetric.ennrealGammaAlpha_le_of_externalCovers
          (ProbabilityTheory.isPseudoQuasiMetric_dist) α hcov
        have hdiam_K : ProbabilityTheory.quasiEDiam dist (convexHull ℝ T) ≤
            ENNReal.ofReal 2 * ENNReal.ofReal D := by
          rw [← ENNReal.ofReal_mul (by norm_num), ProbabilityTheory.quasiEDiam_le_iff]
          intro x hx y hy
          have hx' : dist x x₀ ≤ D := mem_closedBall.mp (hK_sub_ball hx)
          have hy' : dist x₀ y ≤ D := by simpa [dist_comm] using mem_closedBall.mp (hK_sub_ball hy)
          exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle x x₀ y])
        have htsum_eq :
            (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α)) *
                ENNReal.ofReal (Real.sqrt (n : ℝ) * D / ((2 ^ (2 ^ k / n) : ℕ) : ℝ))) =
              ENNReal.ofReal (Real.sqrt (n : ℝ) * S) * ENNReal.ofReal D := by
          have hterm : ∀ k : ℕ,
              ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α)) *
                ENNReal.ofReal (Real.sqrt (n : ℝ) * D / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)) =
                (ENNReal.ofReal (Real.sqrt (n : ℝ)) * ENNReal.ofReal D) *
                  ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α) / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)) := by
            intro k
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
          simp_rw [hterm, ENNReal.tsum_mul_left]
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hsum]
          rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
          ring
        have hbound_D : ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T) ≤
            ENNReal.ofReal L * ENNReal.ofReal D := by
          calc
            ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T)
                ≤ ProbabilityTheory.quasiEDiam dist (convexHull ℝ T) +
                    ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / α) * 1) *
                      ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ ((k : ℝ) / α)) *
                        ENNReal.ofReal (Real.sqrt (n : ℝ) * D / ((2 ^ (2 ^ k / n) : ℕ) : ℝ)) := hgc
            _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal D +
                  ENNReal.ofReal (2 * (2 : ℝ) ^ (1 / α) * 1) *
                    (ENNReal.ofReal (Real.sqrt (n : ℝ) * S) * ENNReal.ofReal D) := by
                  rw [htsum_eq]
                  exact add_le_add hdiam_K le_rfl
            _ = ENNReal.ofReal L * ENNReal.ofReal D := by
                  rw [mul_one, ← mul_assoc,
                    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (2 : ℝ) ^ (1 / α)),
                    ← add_mul, ← ENNReal.ofReal_add (by norm_num) (by positivity)]
                  congr 2
                  dsimp only [L]
                  ring
        have hD_le_gammaT : ENNReal.ofReal D ≤ ProbabilityTheory.ennrealGammaAlpha dist α T := by
          have hed_ne : Metric.ediam T ≠ ⊤ := Metric.isBounded_iff_ediam_ne_top.mp hT_bdd
          have hD_eq : ENNReal.ofReal D = Metric.ediam T := by
            dsimp only [D]
            rw [Metric.diam, ENNReal.ofReal_toReal hed_ne]
          rw [hD_eq, ← ProbabilityTheory.quasiEDiam_dist_eq]
          exact ProbabilityTheory.quasiEDiam_le_ennrealGammaAlpha dist α T
        have hgammaK_ne_top :
            ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T) ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
            hbound_D
        have hgammaT_ne_top : ProbabilityTheory.ennrealGammaAlpha dist α T ≠ ⊤ :=
          ne_top_of_le_ne_top hgammaK_ne_top
            (ProbabilityTheory.ennrealGammaAlpha_mono (subset_convexHull ℝ T) dist α)
        have henn_bound : ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T) ≤
            ENNReal.ofReal L * ProbabilityTheory.ennrealGammaAlpha dist α T :=
          hbound_D.trans (mul_le_mul' le_rfl hD_le_gammaT)
        have hreal_bound : ProbabilityTheory.gammaAlpha dist α (convexHull ℝ T) ≤
            L * ProbabilityTheory.gammaAlpha dist α T := by
          rw [ProbabilityTheory.gammaAlpha_def, ProbabilityTheory.gammaAlpha_def]
          have htr := ENNReal.toReal_mono
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgammaT_ne_top) henn_bound
          simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL_pos.le] using htr
        exact ⟨henn_bound, hgammaK_ne_top, hreal_bound⟩

/-- Majorizing-measure convex-hull inequality for compact connected polyhedra in `ℝ^n` with
nonempty interior. -/
theorem theorem2_majorizing_measures_polyhedra {n : ℕ} {α : ℝ} (hα : 0 < α)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_poly : IsCompactPolyhedron T)
    (_hT_conn : IsConnected T) (_hT_int : (interior T).Nonempty) :
    ∃ L_poly : ℝ, 0 < L_poly ∧
      ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T) ≤
          ENNReal.ofReal L_poly * ProbabilityTheory.ennrealGammaAlpha dist α T ∧
        ProbabilityTheory.gammaAlpha dist α (convexHull ℝ T) ≤
          L_poly * ProbabilityTheory.gammaAlpha dist α T := by
  obtain ⟨L, hL_pos, hL⟩ := exists_const_gammaAlpha_convexHull_le n hα
  obtain ⟨henn, _, hreal⟩ := hL T hT_poly.isCompact.isBounded
  exact ⟨L, hL_pos, henn, hreal⟩

/-- Majorizing-measure convex-hull inequality for compact subsets of `ℝ^n` with nonempty interior
whose finite Minkowski average equals their convex hull. -/
theorem theorem3_majorizing_measures_general {n : ℕ} {α : ℝ} (hα : 0 < α)
    {T : Set (EuclideanSpace ℝ (Fin n))} (hT_comp : IsCompact T)
    (_hT_int : (interior T).Nonempty)
    (_hT_avg : ∃ k : ℕ, 1 ≤ k ∧ minkowskiAvg T k = convexHull ℝ T) :
    ∃ L_gen : ℝ, 0 < L_gen ∧
      ProbabilityTheory.ennrealGammaAlpha dist α (convexHull ℝ T) ≤
          ENNReal.ofReal L_gen * ProbabilityTheory.ennrealGammaAlpha dist α T ∧
        ProbabilityTheory.gammaAlpha dist α (convexHull ℝ T) ≤
          L_gen * ProbabilityTheory.gammaAlpha dist α T := by
  obtain ⟨L, hL_pos, hL⟩ := exists_const_gammaAlpha_convexHull_le n hα
  obtain ⟨henn, _, hreal⟩ := hL T hT_comp.isBounded
  exact ⟨L, hL_pos, henn, hreal⟩

/-- Counterexample to the reverse Dudley inequality: for every `α > 0` and every `C : ℝ`, there is
a finite metric space whose metric-entropy integral strictly exceeds `C * γ_α`. -/
theorem reverse_dudley_counterexample {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Fintype X),
      ENNReal.ofReal C * ProbabilityTheory.ennrealGammaAlpha (dist : X → X → ℝ) α
          (Set.univ : Set X) <
        ∫⁻ ε in Set.Ioi (0 : ℝ),
          ProbabilityTheory.metricEntropyIntegrand (Set.univ : Set X) α ε :=
  ProbabilityTheory.not_lintegral_metricEntropy_le_const_mul_gammaAlpha hα C

end

end Papers.arxiv_2208_03398
