module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rayanne A. Luke, Anthony J. Kearsley, Paul
   N. Patrone, "Optimal classification and generalized prevalence estimates for diagnostic
   settings with more than two classes", arXiv:2210.02366 (v1),
   https://arxiv.org/abs/2210.02366v1, DOI: https://doi.org/10.1016/j.mbs.2023.108982. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02366.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Optimal Multiclass Classification, Local Accuracy, and Binary Class-Lumping

Formalizes the Bayes-optimal classification partition with deterministic tie-breaking, the
classification loss decomposition and optimality theorem (Appendix A, Lemma 1), local accuracy
bounds and multipoint characterization, and binary class-lumping projections.

## Main declarations

- `tiePartitionSet_last_eq_empty`, `disjoint_tiePartitionSet`, `iUnion_tiePartitionSet_eq`:
  properties of the deterministic tie-breaking partition `{Z_{\mathscr{E}_k}}`.
- `isMeasurablePartition_optimalDomain`, `isAdmissiblePartition_optimalDomain`,
  `isAdmissiblePartition_strictOptimalDomain`: measurability and admissibility of optimal
  classification partitions.
- `classificationLoss_eq_one_sub`, `classificationLoss_diff_eq_cross_integrals`,
  `optimalDomain_minimizes_loss`, `strictOptimalDomain_minimizes_loss`,
  `classificationLoss_eq_optimal_of_maximal`, `classificationLoss_eq_optimal_of_tieBreaking`: loss
  decomposition, minimality, and tie-breaking invariance of optimal classification domains
  (Section 3.2 and Appendix A, Lemma 1).
- `classificationLoss_eq_zero_of_separated`: zero loss for perfectly separated domains.
- `one_div_le_optimalLocalAccuracy`, `optimalLocalAccuracy_le_one`,
  `optimalLocalAccuracy_eq_one_iff`, `optimalLocalAccuracy_eq_inv_iff_isMultipoint`:
  bounds and extremal characterizations of optimal local accuracy `Z^\star(r)`.
- `lumpedPrevalence1`, `lumpedPrevalence2`, `lumpedDensity1`, `lumpedDensity2`,
  `lumpedPrevalence_add_eq_one`, `mixtureDensity_eq_lumped`, `integral_lumpedDensity1_eq_one`,
  `integral_lumpedDensity2_eq_one`, `isPrevalence_lumped`, `isClassDensityFamily_lumped`,
  `lumpedPosterior1_eq_sum`, `lumpedPosterior2_eq_sum`: binary reduction by combining class
  subsets.

## Source correspondence

- `Multiclass_paper_arXiv.tex`, Section 3.2 (lines 263–308),
  Section 5.1 (line 557), Section 5.2 (lines 580–610), and Appendix A Lemma 1 (lines 651–753).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_02366

open MeasureTheory

section TieBreakingAndAdmissibility

/-- For `n = m + 1`, the final tie-breaking set `Z_{\mathscr{E}_{m+1}}` is empty because any tie
at `Fin.last m` already occurs at an earlier index `k < Fin.last m`. -/
theorem tiePartitionSet_last_eq_empty {Ω : Type*} {m : ℕ} (q : Fin (m + 1) → ℝ)
    (P : Fin (m + 1) → Ω → ℝ) :
    tiePartitionSet q P (Fin.last m) = ∅ := by
  ext r
  simp only [mem_tiePartitionSet_iff, mem_tieBoundarySet_iff, Set.mem_empty_iff_false,
    iff_false, not_and, not_forall, not_not]
  rintro ⟨k, hkne, hkeq, hkmax⟩
  refine ⟨k, Fin.lt_last_iff_ne_last.mpr hkne, Fin.last m, hkne.symm, hkeq.symm, ?_⟩
  intro i
  linarith [hkmax i]

/-- Distinct deterministic tie-breaking sets `Z_{\mathscr{E}_j}` and `Z_{\mathscr{E}_k}` are
disjoint. -/
theorem disjoint_tiePartitionSet {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    {j k : Fin n} (hjk : j ≠ k) :
    Disjoint (tiePartitionSet q P j) (tiePartitionSet q P k) := by
  rw [Set.disjoint_left]
  intro r hrj hrk
  rw [mem_tiePartitionSet_iff] at hrj hrk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact hrk.2 j hlt hrj.1
  · exact hrj.2 k hgt hrk.1

/-- The deterministic tie-breaking sets `{Z_{\mathscr{E}_k}}` cover the union of all tie boundary
sets `⋃ k, \mathscr{E}_k`. -/
theorem iUnion_tiePartitionSet_eq {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) :
    (⋃ k, tiePartitionSet q P k) = ⋃ k, tieBoundarySet q P k := by
  classical
  ext r
  simp only [Set.mem_iUnion, mem_tiePartitionSet_iff]
  constructor
  · rintro ⟨k, hk, _⟩
    exact ⟨k, hk⟩
  · intro hex
    let S : Finset (Fin n) := Finset.univ.filter (fun k ↦ r ∈ tieBoundarySet q P k)
    have hS : S.Nonempty := by
      rcases hex with ⟨k, hk⟩
      exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
    refine ⟨S.min' hS, ?_, ?_⟩
    · exact (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    · intro j hj hmem
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hmem⟩
      exact not_lt_of_ge (Finset.min'_le S j hjS) hj

/-- Every point `r ∈ strictOptimalDomain q P j` maximizes `q i * P i r` over all `i`. -/
theorem le_of_mem_strictOptimalDomain {Ω : Type*} {n : ℕ} {q : Fin n → ℝ}
    {P : Fin n → Ω → ℝ} {j : Fin n} {r : Ω} (hr : r ∈ strictOptimalDomain q P j) (i : Fin n) :
    q i * P i r ≤ q j * P j r := by
  by_cases hij : i = j
  · subst hij; exact le_rfl
  · rw [mem_strictOptimalDomain_iff] at hr
    exact le_of_lt (hr i hij)

/-- Every point `r ∈ optimalDomain q P j` maximizes `q i * P i r` over all `i`. -/
theorem le_of_mem_optimalDomain {Ω : Type*} {n : ℕ} {q : Fin n → ℝ}
    {P : Fin n → Ω → ℝ} {j : Fin n} {r : Ω} (hr : r ∈ optimalDomain q P j) (i : Fin n) :
    q i * P i r ≤ q j * P j r := by
  rw [mem_optimalDomain_iff] at hr
  rcases hr with hstrict | htie
  · exact le_of_mem_strictOptimalDomain hstrict i
  · rw [mem_tiePartitionSet_iff, mem_tieBoundarySet_iff] at htie
    rcases htie.1 with ⟨_, _, _, hmax⟩
    exact hmax i

private lemma measurableSet_strictOptimalDomain {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (hP : ∀ j, Measurable (P j)) (j : Fin n) :
    MeasurableSet (strictOptimalDomain q P j) := by
  have heq : strictOptimalDomain q P j =
      ⋂ (k : Fin n) (_ : k ≠ j), {r : Ω | q k * P k r < q j * P j r} := by
    ext r
    simp [mem_strictOptimalDomain_iff]
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact measurableSet_lt (measurable_const.mul (hP k)) (measurable_const.mul (hP j))

private lemma measurableSet_tieBoundarySet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (hP : ∀ j, Measurable (P j)) (j : Fin n) :
    MeasurableSet (tieBoundarySet q P j) := by
  rw [tieBoundarySet_def]
  refine MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ ↦ ?_
  have heq : {r : Ω | q k * P k r = q j * P j r ∧ ∀ i, q i * P i r ≤ q j * P j r} =
      {r : Ω | q k * P k r = q j * P j r} ∩
        ⋂ i, {r : Ω | q i * P i r ≤ q j * P j r} := by
    ext r
    simp
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact measurableSet_eq_fun (measurable_const.mul (hP k)) (measurable_const.mul (hP j))
  · exact MeasurableSet.iInter fun i ↦
      measurableSet_le (measurable_const.mul (hP i)) (measurable_const.mul (hP j))

private lemma measurableSet_tiePartitionSet {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (hP : ∀ j, Measurable (P j)) (k : Fin n) :
    MeasurableSet (tiePartitionSet q P k) := by
  rw [tiePartitionSet_def]
  refine (measurableSet_tieBoundarySet q P hP k).diff ?_
  exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_tieBoundarySet q P hP j

private lemma disjoint_strictOptimalDomain_tieBoundarySet {Ω : Type*} {n : ℕ}
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (i j : Fin n) :
    Disjoint (strictOptimalDomain q P i) (tieBoundarySet q P j) := by
  rw [Set.disjoint_left]
  intro r hri hrj
  rw [mem_strictOptimalDomain_iff] at hri
  rw [mem_tieBoundarySet_iff] at hrj
  rcases hrj with ⟨k, hkj, hkeq, hkmax⟩
  by_cases hji : j = i
  · subst hji
    linarith [hri k hkj]
  · have h1 : q j * P j r < q i * P i r := hri j hji
    have h2 : q i * P i r ≤ q j * P j r := hkmax i
    linarith

private lemma disjoint_optimalDomain {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    {i j : Fin n} (hij : i ≠ j) :
    Disjoint (optimalDomain q P i) (optimalDomain q P j) := by
  rw [optimalDomain_def, optimalDomain_def, Set.disjoint_union_left]
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_union_right]
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_left]
      intro r hri hrj
      rw [mem_strictOptimalDomain_iff] at hri hrj
      linarith [hri j hij.symm, hrj i hij]
    · exact (disjoint_strictOptimalDomain_tieBoundarySet q P i j).mono_right
        (fun r hr ↦ (mem_tiePartitionSet_iff q P j r).mp hr |>.1)
  · rw [Set.disjoint_union_right]
    refine ⟨?_, disjoint_tiePartitionSet q P hij⟩
    exact (disjoint_strictOptimalDomain_tieBoundarySet q P j i).symm.mono_left
      (fun r hr ↦ (mem_tiePartitionSet_iff q P i r).mp hr |>.1)

private lemma iUnion_optimalDomain_eq_univ {Ω : Type*} {n : ℕ} (hn : 0 < n)
    (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) :
    (⋃ j, optimalDomain q P j) = Set.univ := by
  ext r
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have huniv : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  obtain ⟨j₀, _, hj₀max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ q i * P i r) huniv
  by_cases hstrict : ∀ k ≠ j₀, q k * P k r < q j₀ * P j₀ r
  · refine ⟨j₀, ?_⟩
    rw [mem_optimalDomain_iff, mem_strictOptimalDomain_iff]
    exact Or.inl hstrict
  · push Not at hstrict
    rcases hstrict with ⟨k, hkj₀, hle⟩
    have heq : q k * P k r = q j₀ * P j₀ r :=
      le_antisymm (hj₀max k (Finset.mem_univ k)) hle
    have hmem_tie : r ∈ ⋃ j, tieBoundarySet q P j := by
      refine Set.mem_iUnion.mpr ⟨j₀, ?_⟩
      rw [mem_tieBoundarySet_iff]
      exact ⟨k, hkj₀, heq, fun i ↦ hj₀max i (Finset.mem_univ i)⟩
    rw [← iUnion_tiePartitionSet_eq] at hmem_tie
    rcases Set.mem_iUnion.mp hmem_tie with ⟨m, hm⟩
    exact ⟨m, (mem_optimalDomain_iff q P m r).mpr (Or.inr hm)⟩

/-- With tie-breaking, `{D_j^\star}` forms a strict measurable partition of `Ω` for any `n > 0`
and measurable densities `P_j`, even when tie sets have positive measure. -/
theorem isMeasurablePartition_optimalDomain {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (hn : 0 < n) (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (hP : ∀ j, Measurable (P j)) :
    IsMeasurablePartition (optimalDomain q P) := by
  rw [isMeasurablePartition_def]
  refine ⟨fun j ↦ ?_, fun _ _ hij ↦ disjoint_optimalDomain q P hij,
    iUnion_optimalDomain_eq_univ hn q P⟩
  rw [optimalDomain_def]
  exact (measurableSet_strictOptimalDomain q P hP j).union
    (measurableSet_tiePartitionSet q P hP j)

/-- The tie-broken optimal domains `{D_j^\star}` always form an admissible partition with respect
to any class density family. -/
theorem isAdmissiblePartition_optimalDomain {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ) (hP : IsClassDensityFamily μ P) :
    IsAdmissiblePartition μ P (optimalDomain q P) := by
  rw [isAdmissiblePartition_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  · have hpart := isMeasurablePartition_optimalDomain hn q P hP.measurable
    refine ⟨hpart.measurableSet, fun j ↦ ?_, fun j k hjk ℓ ↦ ?_⟩
    · rw [classMeasure_apply, hpart.iUnion_eq_univ, setIntegral_univ]
      exact hP.integral_eq_one j
    · rw [classMeasure_apply, (hpart.disjoint hjk).inter_eq, setIntegral_empty]

private lemma classMeasure_mono_of_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P) (ℓ : Fin n)
    {A B : Set Ω} (hAB : A ⊆ B) :
    classMeasure μ P ℓ A ≤ classMeasure μ P ℓ B := by
  rw [classMeasure_apply, classMeasure_apply]
  exact setIntegral_mono_set (hP.integrable ℓ).integrableOn
    (Filter.Eventually.of_forall (hP.nonneg ℓ)) (Filter.Eventually.of_forall hAB)

private lemma classMeasure_nonneg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P) (ℓ : Fin n) (A : Set Ω) :
    0 ≤ classMeasure μ P ℓ A := by
  rw [classMeasure_apply]
  exact integral_nonneg (hP.nonneg ℓ)

private lemma classMeasure_iUnion_tieBoundary_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    (hP : IsClassDensityFamily μ P)
    (htie : ∀ j ℓ, classMeasure μ P ℓ (tieBoundarySet q P j) = 0) (ℓ : Fin n) :
    classMeasure μ P ℓ (⋃ j, tieBoundarySet q P j) = 0 := by
  have hmeas : ∀ j, MeasurableSet (tieBoundarySet q P j) :=
    measurableSet_tieBoundarySet q P hP.measurable
  have hle : classMeasure μ P ℓ (⋃ j, tieBoundarySet q P j) ≤
      ∑ j : Fin n, classMeasure μ P ℓ (tieBoundarySet q P j) := by
    rw [classMeasure_apply, ← integral_indicator (MeasurableSet.iUnion hmeas)]
    have hsum_eq : ∑ j : Fin n, classMeasure μ P ℓ (tieBoundarySet q P j) =
        ∫ r, ∑ j : Fin n, (tieBoundarySet q P j).indicator (P ℓ) r ∂μ := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ (hP.integrable ℓ).indicator (hmeas j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [classMeasure_apply, ← integral_indicator (hmeas j)]
    rw [hsum_eq]
    refine integral_mono ((hP.integrable ℓ).indicator (MeasurableSet.iUnion hmeas)) ?_ ?_
    · exact integrable_finsetSum _ fun j _ ↦ (hP.integrable ℓ).indicator (hmeas j)
    · intro r
      by_cases hr : r ∈ ⋃ j, tieBoundarySet q P j
      · rw [Set.indicator_of_mem hr]
        rcases Set.mem_iUnion.mp hr with ⟨j₀, hj₀⟩
        calc
          P ℓ r = (tieBoundarySet q P j₀).indicator (P ℓ) r :=
            (Set.indicator_of_mem hj₀ (P ℓ)).symm
          _ ≤ ∑ j : Fin n, (tieBoundarySet q P j).indicator (P ℓ) r :=
            Finset.single_le_sum
              (fun j _ ↦ Set.indicator_nonneg (fun x _ ↦ hP.nonneg ℓ x) r)
              (Finset.mem_univ j₀)
      · rw [Set.indicator_of_notMem hr]
        exact Finset.sum_nonneg fun j _ ↦ Set.indicator_nonneg (fun x _ ↦ hP.nonneg ℓ x) r
  have hzero : ∑ j : Fin n, classMeasure μ P ℓ (tieBoundarySet q P j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ htie j ℓ
  exact le_antisymm (hle.trans_eq hzero) (classMeasure_nonneg hP ℓ _)

/-- When every tie boundary set `\mathscr{E}_j` has measure zero under every class measure `μ_ℓ`,
the strict optimal domains `{D_j^\star}` form an admissible partition. -/
theorem isAdmissiblePartition_strictOptimalDomain {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (hP : IsClassDensityFamily μ P)
    (htie : ∀ j ℓ, classMeasure μ P ℓ (tieBoundarySet q P j) = 0) :
    IsAdmissiblePartition μ P (strictOptimalDomain q P) := by
  rw [isAdmissiblePartition_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  · have hmeas : ∀ j, MeasurableSet (strictOptimalDomain q P j) :=
      measurableSet_strictOptimalDomain q P hP.measurable
    refine ⟨hmeas, fun j ↦ ?_, fun j k hjk ℓ ↦ ?_⟩
    · have huniv := iUnion_optimalDomain_eq_univ hn q P
      have hsub : (⋃ k, strictOptimalDomain q P k)ᶜ ⊆ ⋃ k, tieBoundarySet q P k := by
        intro r hr
        have hr_univ : r ∈ ⋃ k, optimalDomain q P k := by rw [huniv]; trivial
        rcases Set.mem_iUnion.mp hr_univ with ⟨k, hk⟩
        rw [mem_optimalDomain_iff] at hk
        rcases hk with hstrict | hpart
        · exact False.elim (hr (Set.mem_iUnion.mpr ⟨k, hstrict⟩))
        · exact Set.mem_iUnion.mpr ⟨k, (mem_tiePartitionSet_iff q P k r).mp hpart |>.1⟩
      have hcompl_zero : classMeasure μ P j (⋃ k, strictOptimalDomain q P k)ᶜ = 0 :=
        le_antisymm
          ((classMeasure_mono_of_nonneg hP j hsub).trans_eq
            (classMeasure_iUnion_tieBoundary_eq_zero hP htie j))
          (classMeasure_nonneg hP j _)
      have hadd := integral_add_compl (MeasurableSet.iUnion hmeas) (hP.integrable j)
      rw [classMeasure_apply] at hcompl_zero ⊢
      linarith [hP.integral_eq_one j]
    · have hdisj : Disjoint (strictOptimalDomain q P j) (strictOptimalDomain q P k) := by
        rw [Set.disjoint_left]
        intro r hrj hrk
        rw [mem_strictOptimalDomain_iff] at hrj hrk
        linarith [hrj k hjk.symm, hrk j hjk]
      rw [classMeasure_apply, hdisj.inter_eq, setIntegral_empty]

end TieBreakingAndAdmissibility

section ClassificationLossAndOptimality

/-- For any prevalence vector `q`, class density family `P`, and admissible partition `D`, the
classification loss satisfies `\mathscr{L}(D) = 1 - ∑_j ∫_{D_j} q_j P_j(r) dμ`. -/
theorem classificationLoss_eq_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {D : Fin n → Set Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD : IsAdmissiblePartition μ P D) :
    classificationLoss μ q P D = 1 - ∑ j, ∫ r in D j, q j * P j r ∂μ := by
  rw [classificationLoss_def]
  have hterm : ∀ j, q j * ∫ r in (D j)ᶜ, P j r ∂μ = q j - ∫ r in D j, q j * P j r ∂μ := by
    intro j
    have hadd := integral_add_compl (hD.measurableSet j) (hP.integrable j)
    rw [hP.integral_eq_one j] at hadd
    rw [integral_const_mul]
    calc
      q j * ∫ r in (D j)ᶜ, P j r ∂μ = q j * (1 - ∫ r in D j, P j r ∂μ) := by
        congr 1; linarith
      _ = q j - q j * ∫ r in D j, P j r ∂μ := by ring
  simp_rw [hterm, Finset.sum_sub_distrib, hq.sum_eq_one]

private lemma setIntegral_eq_sum_inter_of_admissible {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    {D : Fin n → Set Ω} (hD : IsAdmissiblePartition μ P D) (j : Fin n)
    {A : Set Ω} (hA : MeasurableSet A) :
    ∫ r in A, P j r ∂μ = ∑ k, ∫ r in D k ∩ A, P j r ∂μ := by
  let U : Set Ω := ⋃ k, D k
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hD.measurableSet
  have hU_compl_zero : ∫ r in Uᶜ, P j r ∂μ = 0 := by
    have hadd := integral_add_compl hU_meas (hP.integrable j)
    have hU_one : ∫ r in U, P j r ∂μ = 1 := hD.classMeasure_iUnion_eq_one j
    linarith [hP.integral_eq_one j]
  have hdiff_zero : ∫ r in A \ U, P j r ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg (hP.nonneg j))
    calc
      ∫ r in A \ U, P j r ∂μ ≤ ∫ r in Uᶜ, P j r ∂μ :=
        setIntegral_mono_set (hP.integrable j).integrableOn
          (Filter.Eventually.of_forall (hP.nonneg j))
          (Filter.Eventually.of_forall fun r hr ↦ hr.2)
      _ = 0 := hU_compl_zero
  have hA_split : ∫ r in A, P j r ∂μ = ∫ r in A ∩ U, P j r ∂μ := by
    have hunion : (A ∩ U) ∪ (A \ U) = A := Set.inter_union_sdiff A U
    have hdisj : Disjoint (A ∩ U) (A \ U) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    have hsum := setIntegral_union hdisj (hA.diff hU_meas) (hP.integrable j).integrableOn
      (hP.integrable j).integrableOn
    rw [hunion] at hsum
    linarith
  have hAU_eq : A ∩ U = ⋃ k, (D k ∩ A) := by
    ext r
    simp [U, and_comm]
  rw [hA_split, hAU_eq]
  have hfin : ∀ (S : Finset (Fin n)),
      ∫ r in ⋃ k ∈ S, (D k ∩ A), P j r ∂μ = ∑ k ∈ S, ∫ r in D k ∩ A, P j r ∂μ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have hbi : (⋃ k ∈ insert a S, (D k ∩ A)) = (D a ∩ A) ∪ ⋃ k ∈ S, (D k ∩ A) := by
        ext r; simp
      rw [hbi, Finset.sum_insert ha]
      set X : Set Ω := D a ∩ A
      set Y : Set Ω := ⋃ k ∈ S, (D k ∩ A)
      have hX_meas : MeasurableSet X := (hD.measurableSet a).inter hA
      have hY_meas : MeasurableSet Y :=
        MeasurableSet.biUnion S.countable_toSet fun k _ ↦ (hD.measurableSet k).inter hA
      have hXY_zero : ∫ r in X ∩ Y, P j r ∂μ = 0 := by
        have hsub : X ∩ Y ⊆ ⋃ k ∈ S, (D a ∩ D k) := by
          intro r hr
          rcases hr with ⟨⟨hra, _⟩, hrY⟩
          simp only [Y, Set.mem_iUnion, exists_prop] at hrY
          rcases hrY with ⟨k, hkS, hrk, _⟩
          exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hkS, hra, hrk⟩⟩
        refine le_antisymm ?_ (integral_nonneg (hP.nonneg j))
        have hmono : ∫ r in X ∩ Y, P j r ∂μ ≤ ∫ r in ⋃ k ∈ S, (D a ∩ D k), P j r ∂μ :=
          setIntegral_mono_set (hP.integrable j).integrableOn
            (Filter.Eventually.of_forall (hP.nonneg j))
            (Filter.Eventually.of_forall hsub)
        have hbi_le : ∫ r in ⋃ k ∈ S, (D a ∩ D k), P j r ∂μ ≤
            ∑ k ∈ S, ∫ r in D a ∩ D k, P j r ∂μ := by
          have hmeas_inter : ∀ k, MeasurableSet (D a ∩ D k) := fun k ↦
            (hD.measurableSet a).inter (hD.measurableSet k)
          rw [← integral_indicator (s := ⋃ k ∈ S, (D a ∩ D k))
            (MeasurableSet.biUnion S.countable_toSet fun k _ ↦ hmeas_inter k)]
          have hsum_ind : ∑ k ∈ S, ∫ r in D a ∩ D k, P j r ∂μ =
              ∫ r, ∑ k ∈ S, (D a ∩ D k).indicator (P j) r ∂μ := by
            rw [integral_finsetSum S fun k _ ↦ (hP.integrable j).indicator (hmeas_inter k)]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [← integral_indicator (hmeas_inter k)]
          rw [hsum_ind]
          refine integral_mono
            ((hP.integrable j).indicator
              (MeasurableSet.biUnion S.countable_toSet fun k _ ↦ hmeas_inter k))
            (integrable_finsetSum S fun k _ ↦ (hP.integrable j).indicator (hmeas_inter k))
            fun r ↦ ?_
          by_cases hr : r ∈ ⋃ k ∈ S, (D a ∩ D k)
          · rw [Set.indicator_of_mem hr]
            simp only [Set.mem_iUnion, exists_prop] at hr
            rcases hr with ⟨k₀, hk₀S, hrk₀⟩
            calc
              P j r = (D a ∩ D k₀).indicator (P j) r :=
                (Set.indicator_of_mem hrk₀ (P j)).symm
              _ ≤ ∑ k ∈ S, (D a ∩ D k).indicator (P j) r :=
                Finset.single_le_sum (f := fun k ↦ (D a ∩ D k).indicator (P j) r)
                  (fun k _ ↦ Set.indicator_nonneg (fun x _ ↦ hP.nonneg j x) r) hk₀S
          · rw [Set.indicator_of_notMem hr]
            exact Finset.sum_nonneg fun k _ ↦ Set.indicator_nonneg (fun x _ ↦ hP.nonneg j x) r
        have hsum_zero : ∑ k ∈ S, ∫ r in D a ∩ D k, P j r ∂μ = 0 := by
          refine Finset.sum_eq_zero fun k hkS ↦ ?_
          have hak : a ≠ k := fun h ↦ ha (h ▸ hkS)
          exact hD.classMeasure_inter_eq_zero hak j
        linarith
      have h1 : ∫ r in X ∪ Y, P j r ∂μ = ∫ r in X, P j r ∂μ + ∫ r in Y \ X, P j r ∂μ := by
        rw [← Set.union_sdiff_self]
        have hdj : Disjoint X (Y \ X) := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1
        exact setIntegral_union hdj (hY_meas.diff hX_meas)
          (hP.integrable j).integrableOn (hP.integrable j).integrableOn
      have h2 : ∫ r in Y, P j r ∂μ = ∫ r in Y \ X, P j r ∂μ + ∫ r in X ∩ Y, P j r ∂μ := by
        have hun : (Y \ X) ∪ (X ∩ Y) = Y := by
          rw [Set.inter_comm]; exact Set.sdiff_union_inter Y X
        have hdj : Disjoint (Y \ X) (X ∩ Y) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
        have h := setIntegral_union hdj (hX_meas.inter hY_meas)
          (hP.integrable j).integrableOn (hP.integrable j).integrableOn
        rw [hun] at h
        exact h
      linarith
  have huniv_eq : (⋃ k, (D k ∩ A)) = ⋃ k ∈ (Finset.univ : Finset (Fin n)), (D k ∩ A) := by
    ext r; simp
  rw [huniv_eq, hfin Finset.univ]

/-- Appendix A difference identity `\Delta \mathscr{L}`: for any two admissible partitions
`Dstar` and `Dhat`, the difference in classification loss equals the double sum of cross-region
integrals of `q_j P_j(r) - q_k P_k(r)`. -/
theorem classificationLoss_diff_eq_cross_integrals {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ}
    {Dstar Dhat : Fin n → Set Ω} (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hDstar : IsAdmissiblePartition μ P Dstar) (hDhat : IsAdmissiblePartition μ P Dhat) :
    classificationLoss μ q P Dhat - classificationLoss μ q P Dstar =
      ∑ j, ∑ k, ∫ r in Dhat k ∩ Dstar j, (q j * P j r - q k * P k r) ∂μ := by
  rw [classificationLoss_eq_one_sub hq hP hDhat, classificationLoss_eq_one_sub hq hP hDstar]
  have hstar : ∀ j, ∫ r in Dstar j, q j * P j r ∂μ =
      ∑ k, ∫ r in Dhat k ∩ Dstar j, q j * P j r ∂μ := by
    intro j
    rw [integral_const_mul,
      setIntegral_eq_sum_inter_of_admissible hP hDhat j (hDstar.measurableSet j),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
  have hhat : ∀ k, ∫ r in Dhat k, q k * P k r ∂μ =
      ∑ j, ∫ r in Dhat k ∩ Dstar j, q k * P k r ∂μ := by
    intro k
    rw [integral_const_mul,
      setIntegral_eq_sum_inter_of_admissible hP hDstar k (hDhat.measurableSet k),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Set.inter_comm, integral_const_mul]
  simp_rw [hstar, hhat]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j ↦ ∫ r in Dhat k ∩ Dstar j, q k * P k r ∂μ)]
  have hsub_outer :
      (1 - ∑ j, ∑ k, ∫ r in Dhat k ∩ Dstar j, q k * P k r ∂μ) -
        (1 - ∑ j, ∑ k, ∫ r in Dhat k ∩ Dstar j, q j * P j r ∂μ) =
      ∑ j, ∑ k, (∫ r in Dhat k ∩ Dstar j, q j * P j r ∂μ -
        ∫ r in Dhat k ∩ Dstar j, q k * P k r ∂μ) := by
    simp_rw [Finset.sum_sub_distrib]
    ring
  rw [hsub_outer]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← integral_sub ((hP.integrable j).const_mul (q j)).integrableOn
    ((hP.integrable k).const_mul (q k)).integrableOn]

private lemma minimizes_loss_of_maximal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {Dstar Dhat : Fin n → Set Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hDstar : IsAdmissiblePartition μ P Dstar) (hDhat : IsAdmissiblePartition μ P Dhat)
    (hmax : ∀ j r, r ∈ Dstar j → ∀ k, q k * P k r ≤ q j * P j r) :
    classificationLoss μ q P Dstar ≤ classificationLoss μ q P Dhat := by
  have hdiff := classificationLoss_diff_eq_cross_integrals hq hP hDstar hDhat
  have hnonneg : 0 ≤ ∑ j, ∑ k, ∫ r in Dhat k ∩ Dstar j, (q j * P j r - q k * P k r) ∂μ := by
    refine Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_
    refine setIntegral_nonneg ((hDhat.measurableSet k).inter (hDstar.measurableSet j)) fun r hr ↦ ?_
    exact sub_nonneg.mpr (hmax j r hr.2 k)
  linarith

/-- Unconditional Bayes optimality (Section 3.2): the tie-broken optimal domains `{D_j^\star}`
minimize classification loss over all admissible partitions, with no measure-zero assumption on
tie boundary sets. -/
theorem optimalDomain_minimizes_loss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {Dhat : Fin n → Set Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hDhat : IsAdmissiblePartition μ P Dhat) :
    classificationLoss μ q P (optimalDomain q P) ≤ classificationLoss μ q P Dhat :=
  minimizes_loss_of_maximal hq hP (isAdmissiblePartition_optimalDomain q P hP) hDhat
    (fun _ _ hr i ↦ le_of_mem_optimalDomain hr i)

/-- Appendix A, Lemma 1: when every tie boundary set `\mathscr{E}_j` has measure zero under
every class measure `μ_ℓ`, the strict optimal domains `{D_j^\star}` minimize classification loss
over all admissible partitions. -/
theorem strictOptimalDomain_minimizes_loss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {Dhat : Fin n → Set Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (htie : ∀ j ℓ, classMeasure μ P ℓ (tieBoundarySet q P j) = 0)
    (hDhat : IsAdmissiblePartition μ P Dhat) :
    classificationLoss μ q P (strictOptimalDomain q P) ≤ classificationLoss μ q P Dhat :=
  minimizes_loss_of_maximal hq hP (isAdmissiblePartition_strictOptimalDomain q P hP htie) hDhat
    (fun _ _ hr i ↦ le_of_mem_strictOptimalDomain hr i)

/-- Section 3.2: any admissible partition `D'` whose domains assign each point `r ∈ D'_j` to a
class `j` maximizing `q_k P_k(r)` achieves the same classification loss as `optimalDomain q P`. -/
theorem classificationLoss_eq_optimal_of_maximal {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {D' : Fin n → Set Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD' : IsAdmissiblePartition μ P D')
    (hmax : ∀ j r, r ∈ D' j → ∀ k, q k * P k r ≤ q j * P j r) :
    classificationLoss μ q P D' = classificationLoss μ q P (optimalDomain q P) :=
  le_antisymm
    (minimizes_loss_of_maximal hq hP hD' (isAdmissiblePartition_optimalDomain q P hP) hmax)
    (optimalDomain_minimizes_loss hq hP hD')

/-- Section 3.2 (tie-breaking invariance): any admissible partition `D'` obtained by arbitrary
tie-breaking on the tie boundary sets `\mathscr{E}_j` (`D'_j ⊆ strictOptimalDomain q P j ∪
tieBoundarySet q P j`) has the same classification loss `\mathscr{L}` as `optimalDomain q P`. -/
theorem classificationLoss_eq_optimal_of_tieBreaking {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {D' : Fin n → Set Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD' : IsAdmissiblePartition μ P D')
    (hsub : ∀ j, D' j ⊆ strictOptimalDomain q P j ∪ tieBoundarySet q P j) :
    classificationLoss μ q P D' = classificationLoss μ q P (optimalDomain q P) := by
  refine classificationLoss_eq_optimal_of_maximal hq hP hD' fun j r hr k ↦ ?_
  rcases hsub j hr with hstrict | htie
  · exact le_of_mem_strictOptimalDomain hstrict k
  · rw [mem_tieBoundarySet_iff] at htie
    rcases htie with ⟨_, _, _, hk⟩
    exact hk k

/-- Section 5.1: if each class `j` has diagonal probability `P_{j,j} = 1` on its assigned
measurable domain `D_j`, the classification loss vanishes. -/
theorem classificationLoss_eq_zero_of_separated {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {D : Fin n → Set Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hD_meas : ∀ j, MeasurableSet (D j))
    (hD_diag : ∀ j, domainClassMatrix μ P D j j = 1) :
    classificationLoss μ q P D = 0 := by
  have hterm : ∀ j, q j * ∫ r in (D j)ᶜ, P j r ∂μ = q j * (1 - domainClassMatrix μ P D j j) := by
    intro j
    have hadd := integral_add_compl (hD_meas j) (hP.integrable j)
    rw [hP.integral_eq_one j] at hadd
    rw [domainClassMatrix_apply]
    congr 1
    linarith
  calc
    classificationLoss μ q P D = ∑ j, q j * ∫ r in (D j)ᶜ, P j r ∂μ :=
      classificationLoss_def μ q P D
    _ = ∑ j, q j * (1 - domainClassMatrix μ P D j j) :=
      Finset.sum_congr rfl fun j _ ↦ hterm j
    _ = (∑ j, q j) - ∑ j, q j * domainClassMatrix μ P D j j := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib]
    _ = 1 - ∑ j, q j * 1 := by
      rw [hq.sum_eq_one]
      simp_rw [hD_diag]
    _ = 0 := by
      simp [hq.sum_eq_one]

end ClassificationLossAndOptimality

section LocalAccuracyAndLumping

/-- Section 5.2 lower bound: the optimal local accuracy satisfies `1 / n ≤ Z^\star(r)` whenever
`Q(r) > 0`. -/
theorem one_div_le_optimalLocalAccuracy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {r : Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hr : 0 < mixtureDensity q P r) :
    1 / (n : ℝ) ≤ localAccuracy q P (optimalDomain q P) r := by
  have hpart := isMeasurablePartition_optimalDomain hn q P hP.measurable
  have hr_univ : r ∈ ⋃ k, optimalDomain q P k := by rw [hpart.iUnion_eq_univ]; trivial
  rcases Set.mem_iUnion.mp hr_univ with ⟨k, hrk⟩
  rw [localAccuracy_eq_of_mem q P (fun _ _ hij ↦ hpart.disjoint hij) hrk]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_le_div_iff₀ hn_pos hr, one_mul, mixtureDensity_apply]
  have hsum : ∑ j : Fin n, q j * P j r ≤ ∑ _j : Fin n, q k * P k r :=
    Finset.sum_le_sum fun j _ ↦ le_of_mem_optimalDomain hrk j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hk_nonneg : 0 ≤ q k * P k r := mul_nonneg (hq.nonneg k) (hP.nonneg k r)
  linarith

/-- Section 5.2 upper bound: the optimal local accuracy satisfies `Z^\star(r) ≤ 1` whenever
`Q(r) > 0`. -/
theorem optimalLocalAccuracy_le_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {r : Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hr : 0 < mixtureDensity q P r) :
    localAccuracy q P (optimalDomain q P) r ≤ 1 := by
  have hpart := isMeasurablePartition_optimalDomain hn q P hP.measurable
  have hr_univ : r ∈ ⋃ k, optimalDomain q P k := by rw [hpart.iUnion_eq_univ]; trivial
  rcases Set.mem_iUnion.mp hr_univ with ⟨k, hrk⟩
  rw [localAccuracy_eq_of_mem q P (fun _ _ hij ↦ hpart.disjoint hij) hrk,
    div_le_one hr, mixtureDensity_apply]
  exact Finset.single_le_sum
    (fun j _ ↦ mul_nonneg (hq.nonneg j) (hP.nonneg j r)) (Finset.mem_univ k)

/-- Section 5.2 upper-extremum characterization: for `r ∈ D_k^\star` with `Q(r) > 0`,
`Z^\star(r) = 1` if and only if all competing weighted densities `q_j P_j(r)` (`j ≠ k`) vanish. -/
theorem optimalLocalAccuracy_eq_one_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {k : Fin n} {r : Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hrk : r ∈ optimalDomain q P k) (hr : 0 < mixtureDensity q P r) :
    localAccuracy q P (optimalDomain q P) r = 1 ↔ ∀ j, j ≠ k → q j * P j r = 0 := by
  rw [localAccuracy_eq_of_mem q P (fun _ _ hij ↦ disjoint_optimalDomain q P hij) hrk,
    div_eq_one_iff_eq (ne_of_gt hr), mixtureDensity_apply]
  have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ q j * P j r) (Finset.mem_univ k)
  have hsum_iff : q k * P k r = ∑ j, q j * P j r ↔
      ∑ j ∈ Finset.univ.erase k, q j * P j r = 0 := by
    constructor
    · intro h; linarith
    · intro h; linarith
  rw [hsum_iff, Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hq.nonneg j) (hP.nonneg j r))]
  simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true]

/-- Section 5.2 lower-extremum characterization: for `Q(r) > 0`, the optimal local accuracy
attains its lower bound `Z^\star(r) = 1 / n` if and only if `r` is a multipoint. -/
theorem optimalLocalAccuracy_eq_inv_iff_isMultipoint {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} (hn : 0 < n) {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} {r : Ω}
    (hq : IsPrevalence q) (hP : IsClassDensityFamily μ P)
    (hr : 0 < mixtureDensity q P r) :
    localAccuracy q P (optimalDomain q P) r = 1 / (n : ℝ) ↔ IsMultipoint q P r := by
  have hpart := isMeasurablePartition_optimalDomain hn q P hP.measurable
  have hr_univ : r ∈ ⋃ m, optimalDomain q P m := by rw [hpart.iUnion_eq_univ]; trivial
  rcases Set.mem_iUnion.mp hr_univ with ⟨m, hrm⟩
  rw [localAccuracy_eq_of_mem q P (fun _ _ hij ↦ hpart.disjoint hij) hrm]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [div_eq_div_iff (ne_of_gt hr) (ne_of_gt hn_pos), one_mul, mixtureDensity_apply,
    isMultipoint_iff]
  have hm_nonneg : 0 ≤ q m * P m r := mul_nonneg (hq.nonneg m) (hP.nonneg m r)
  have hdiff : ∑ j : Fin n, (q m * P m r - q j * P j r) =
      (n : ℝ) * (q m * P m r) - ∑ j : Fin n, q j * P j r := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  constructor
  · intro heq
    have hzero : ∑ j : Fin n, (q m * P m r - q j * P j r) = 0 := by linarith
    have hall : ∀ j : Fin n, q m * P m r - q j * P j r = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ ↦ sub_nonneg.mpr (le_of_mem_optimalDomain hrm j))] at hzero
      exact fun j ↦ hzero j (Finset.mem_univ j)
    intro i j
    have hi : q i * P i r = q m * P m r := by linarith [hall i]
    have hj : q j * P j r = q m * P m r := by linarith [hall j]
    exact hi.trans hj.symm
  · intro hmp
    have hsum : ∑ j : Fin n, q j * P j r = ∑ _j : Fin n, q m * P m r :=
      Finset.sum_congr rfl fun j _ ↦ hmp j m
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith [hm_nonneg]

/-- Lumped prevalence `\tilde{q}_1 = \sum_{j \in S} q_j` for a subset `S` of classes. -/
@[expose] def lumpedPrevalence1 {n : ℕ} (q : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ S, q j

lemma lumpedPrevalence1_def {n : ℕ} (q : Fin n → ℝ) (S : Finset (Fin n)) :
    lumpedPrevalence1 q S = ∑ j ∈ S, q j :=
  rfl

/-- Complementary lumped prevalence `\tilde{q}_2 = \sum_{j \notin S} q_j`. -/
@[expose] def lumpedPrevalence2 {n : ℕ} (q : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  ∑ j ∈ Finset.univ \ S, q j

lemma lumpedPrevalence2_def {n : ℕ} (q : Fin n → ℝ) (S : Finset (Fin n)) :
    lumpedPrevalence2 q S = ∑ j ∈ Finset.univ \ S, q j :=
  rfl

/-- Lumped class probability density `\tilde{P}_1(r) = \tilde{q}_1^{-1} \sum_{j \in S} q_j P_j(r)`.
-/
@[expose] noncomputable def lumpedDensity1 {Ω : Type*} {n : ℕ} (q : Fin n → ℝ)
    (P : Fin n → Ω → ℝ) (S : Finset (Fin n)) (r : Ω) : ℝ :=
  (lumpedPrevalence1 q S)⁻¹ * ∑ j ∈ S, q j * P j r

lemma lumpedDensity1_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (S : Finset (Fin n)) :
    lumpedDensity1 q P S = fun r ↦ (lumpedPrevalence1 q S)⁻¹ * ∑ j ∈ S, q j * P j r :=
  rfl

@[simp]
lemma lumpedDensity1_apply {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (S : Finset (Fin n)) (r : Ω) :
    lumpedDensity1 q P S r = (lumpedPrevalence1 q S)⁻¹ * ∑ j ∈ S, q j * P j r :=
  rfl

/-- Complementary lumped class probability density
`\tilde{P}_2(r) = \tilde{q}_2^{-1} \sum_{j \notin S} q_j P_j(r)`. -/
@[expose] noncomputable def lumpedDensity2 {Ω : Type*} {n : ℕ} (q : Fin n → ℝ)
    (P : Fin n → Ω → ℝ) (S : Finset (Fin n)) (r : Ω) : ℝ :=
  (lumpedPrevalence2 q S)⁻¹ * ∑ j ∈ Finset.univ \ S, q j * P j r

lemma lumpedDensity2_def {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (S : Finset (Fin n)) :
    lumpedDensity2 q P S =
      fun r ↦ (lumpedPrevalence2 q S)⁻¹ * ∑ j ∈ Finset.univ \ S, q j * P j r :=
  rfl

@[simp]
lemma lumpedDensity2_apply {Ω : Type*} {n : ℕ} (q : Fin n → ℝ) (P : Fin n → Ω → ℝ)
    (S : Finset (Fin n)) (r : Ω) :
    lumpedDensity2 q P S r =
      (lumpedPrevalence2 q S)⁻¹ * ∑ j ∈ Finset.univ \ S, q j * P j r :=
  rfl

/-- The two lumped prevalences `\tilde{q}_1` and `\tilde{q}_2` sum to `1`. -/
theorem lumpedPrevalence_add_eq_one {n : ℕ} {q : Fin n → ℝ} (hq : IsPrevalence q)
    (S : Finset (Fin n)) :
    lumpedPrevalence1 q S + lumpedPrevalence2 q S = 1 := by
  rw [lumpedPrevalence1_def, lumpedPrevalence2_def, add_comm,
    Finset.sum_sdiff (Finset.subset_univ S), hq.sum_eq_one]

/-- Binary class-lumping decomposition (Eq. 20): the unconditional mixture density `Q(r)` decomposes
as `\tilde{q}_1 \tilde{P}_1(r) + \tilde{q}_2 \tilde{P}_2(r)`. -/
theorem mixtureDensity_eq_lumped {Ω : Type*} {n : ℕ} {q : Fin n → ℝ}
    (P : Fin n → Ω → ℝ) (S : Finset (Fin n))
    (h1 : 0 < lumpedPrevalence1 q S) (h2 : 0 < lumpedPrevalence2 q S) (r : Ω) :
    mixtureDensity q P r =
      lumpedPrevalence1 q S * lumpedDensity1 q P S r +
        lumpedPrevalence2 q S * lumpedDensity2 q P S r := by
  rw [lumpedDensity1_apply, lumpedDensity2_apply,
    mul_inv_cancel_left₀ (ne_of_gt h1), mul_inv_cancel_left₀ (ne_of_gt h2),
    add_comm, Finset.sum_sdiff (Finset.subset_univ S), mixtureDensity_apply]

/-- The first lumped density `\tilde{P}_1` integrates to `1` over `Ω`. -/
theorem integral_lumpedDensity1_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    (S : Finset (Fin n)) (h1 : 0 < lumpedPrevalence1 q S) :
    ∫ r, lumpedDensity1 q P S r ∂μ = 1 := by
  simp_rw [lumpedDensity1_apply]
  rw [integral_const_mul,
    integral_finsetSum S fun j _ ↦ (hP.integrable j).const_mul (q j)]
  simp_rw [integral_const_mul, hP.integral_eq_one, mul_one]
  rw [← lumpedPrevalence1_def, inv_mul_cancel₀ (ne_of_gt h1)]

/-- The complementary lumped density `\tilde{P}_2` integrates to `1` over `Ω`. -/
theorem integral_lumpedDensity2_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} (hP : IsClassDensityFamily μ P)
    (S : Finset (Fin n)) (h2 : 0 < lumpedPrevalence2 q S) :
    ∫ r, lumpedDensity2 q P S r ∂μ = 1 := by
  simp_rw [lumpedDensity2_apply]
  rw [integral_const_mul,
    integral_finsetSum (Finset.univ \ S) fun j _ ↦ (hP.integrable j).const_mul (q j)]
  simp_rw [integral_const_mul, hP.integral_eq_one, mul_one]
  rw [← lumpedPrevalence2_def, inv_mul_cancel₀ (ne_of_gt h2)]

/-- The binary lumped prevalence vector `![\tilde{q}_1, \tilde{q}_2]` lies in the probability
simplex. -/
theorem isPrevalence_lumped {n : ℕ} {q : Fin n → ℝ} (hq : IsPrevalence q)
    (S : Finset (Fin n)) :
    IsPrevalence ![lumpedPrevalence1 q S, lumpedPrevalence2 q S] := by
  rw [isPrevalence_def, Fin.forall_fin_two, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_⟩, lumpedPrevalence_add_eq_one hq S⟩
  · exact Finset.sum_nonneg fun j _ ↦ hq.nonneg j
  · exact Finset.sum_nonneg fun j _ ↦ hq.nonneg j

/-- When both lumped prevalences `\tilde{q}_1` and `\tilde{q}_2` are positive, the binary lumped
densities `![\tilde{P}_1, \tilde{P}_2]` form a valid class density family on `(Ω, μ)`. -/
theorem isClassDensityFamily_lumped {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {q : Fin n → ℝ} {P : Fin n → Ω → ℝ} (hq : IsPrevalence q)
    (hP : IsClassDensityFamily μ P) (S : Finset (Fin n))
    (h1 : 0 < lumpedPrevalence1 q S) (h2 : 0 < lumpedPrevalence2 q S) :
    IsClassDensityFamily μ ![lumpedDensity1 q P S, lumpedDensity2 q P S] := by
  rw [isClassDensityFamily_def, Fin.forall_fin_two, Fin.forall_fin_two,
    Fin.forall_fin_two, Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [lumpedDensity1_def]
    exact measurable_const.mul
      (Finset.measurable_sum S fun j _ ↦ measurable_const.mul (hP.measurable j))
  · rw [lumpedDensity2_def]
    exact measurable_const.mul
      (Finset.measurable_sum (Finset.univ \ S) fun j _ ↦ measurable_const.mul (hP.measurable j))
  · intro r
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt h1))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq.nonneg j) (hP.nonneg j r))
  · intro r
    exact mul_nonneg (inv_nonneg.mpr (le_of_lt h2))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hq.nonneg j) (hP.nonneg j r))
  · rw [lumpedDensity1_def]
    exact (integrable_finsetSum S fun j _ ↦ (hP.integrable j).const_mul (q j)).const_mul _
  · rw [lumpedDensity2_def]
    exact (integrable_finsetSum (Finset.univ \ S)
      fun j _ ↦ (hP.integrable j).const_mul (q j)).const_mul _
  · exact integral_lumpedDensity1_eq_one hP S h1
  · exact integral_lumpedDensity2_eq_one hP S h2

/-- Pointwise posterior class probability (local accuracy) for the first lumped super-class `S`
equals the sum of individual class posterior probabilities over `j ∈ S`. -/
theorem lumpedPosterior1_eq_sum {Ω : Type*} {n : ℕ} {q : Fin n → ℝ} (P : Fin n → Ω → ℝ)
    (S : Finset (Fin n)) (h1 : 0 < lumpedPrevalence1 q S) (r : Ω) :
    (lumpedPrevalence1 q S * lumpedDensity1 q P S r) / mixtureDensity q P r =
      ∑ j ∈ S, (q j * P j r) / mixtureDensity q P r := by
  rw [lumpedDensity1_apply, mul_inv_cancel_left₀ (ne_of_gt h1), Finset.sum_div]

/-- Pointwise posterior class probability (local accuracy) for the complementary lumped
super-class `Finset.univ \ S` equals the sum of individual class posterior probabilities over
`j ∉ S`. -/
theorem lumpedPosterior2_eq_sum {Ω : Type*} {n : ℕ} {q : Fin n → ℝ} (P : Fin n → Ω → ℝ)
    (S : Finset (Fin n)) (h2 : 0 < lumpedPrevalence2 q S) (r : Ω) :
    (lumpedPrevalence2 q S * lumpedDensity2 q P S r) / mixtureDensity q P r =
      ∑ j ∈ Finset.univ \ S, (q j * P j r) / mixtureDensity q P r := by
  rw [lumpedDensity2_apply, mul_inv_cancel_left₀ (ne_of_gt h2), Finset.sum_div]

end LocalAccuracyAndLumping

end Papers.arxiv_2210_02366
