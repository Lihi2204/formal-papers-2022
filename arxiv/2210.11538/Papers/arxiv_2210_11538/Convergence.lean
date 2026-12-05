module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshvardhan, Avishek Ghosh, and Arya
   Mazumdar, "An Improved Algorithm for Clustered Federated Learning", arXiv:2210.11538 (v1),
   https://arxiv.org/abs/2210.11538v1. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_11538.InitProb
public import Papers.arxiv_2210_11538.Refine

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
# Volumetric Single-Step `REFINE()` and One-Step `SR-FCA` Convergence Bounds

Non-asymptotic volumetric probabilistic guarantees for cluster-level trimmed-mean gradient descent
and single-step `REFINE()` recovery ("An Improved Algorithm for Clustered Federated Learning",
`arXiv:2210.11538v1`, Section 4 and Appendix D):

1. **Good proxy clusterings (`IsGoodProxyClustering`)**: every nonempty true cluster has a
   strict-majority proxy in `activeClusters 𝒞`, every active proxy has `< α` impurity fraction,
   exact `EquivOptClustering` implies `IsGoodProxyClustering`, label extraction produces clean
   majority subsets `R_good a`, and `ONE_SHOT` fails `IsGoodProxyClustering` with probability at
   most `exp (-c_min^2 / (128 m)) + exp (-α^2 t^2 / (32 m))`.
2. **Volumetric cluster iterate tail (`lem:cluster_conv`)**:
   `measureReal_trimmedMeanGD_sub_clusterMinimizer_ge_le` combining `Concentration.lean`'s
   `measureReal_clusterNetBadEvent_le` and `norm_trimmedMeanGD_sub_clusterMinimizer_le`.
3. **Fixed-clustering one-step `refineStep` recovery (`lem:merge_error`, `lem:recluster`,
   `thm:refine`)**: null-measurable proxy bad union event `refineProxyBadEvent` and volumetric
   failure bounds under `IsGoodProxyClustering` (`measureReal_refineStep_of_goodProxy_le`,
   `measureReal_refineStep_of_goodProxy_size_ge_le`) and under exact `EquivOptClustering`
   (`measureReal_refineStep_of_equivOpt_le`, `measureReal_refineStep_of_equivOpt_cmin_le`).
4. **One-step resampled and non-resampled `SR-FCA` recovery**:
   - `measureReal_not_equivOptClustering_srFcaResampled_one_le` on
     `Measure.pi (fun _ : Fin 2 ↦ globalMeasure 𝒟 n)` via finite disjoint partitioning of
     `oneShotCluster` realizations without an exponential union bound over `𝒞₀`.
   - `measureReal_not_equivOptClustering_srFca_one_le` on single-batch `globalMeasure 𝒟 n`
     via uniform pointwise `nodeNetBadEvent` control at `r_cl = s_cl`.

## Main declarations

* `Papers.arxiv_2210_11538.IsGoodProxyClustering`,
  `Papers.arxiv_2210_11538.isGoodProxyClustering_of_equivOptClustering`,
  `Papers.arxiv_2210_11538.exists_label_of_isGoodProxyClustering`,
  `Papers.arxiv_2210_11538.measureReal_not_isGoodProxyClustering_oneShot_le`.
* `Papers.arxiv_2210_11538.measureReal_trimmedMeanGD_sub_clusterMinimizer_ge_le`.
* `Papers.arxiv_2210_11538.refineProxyBadEvent`,
  `Papers.arxiv_2210_11538.nullMeasurableSet_refineProxyBadEvent`,
  `Papers.arxiv_2210_11538.measureReal_refineProxyBadEvent_le`,
  `Papers.arxiv_2210_11538.measureReal_refineStep_of_goodProxy_le`,
  `Papers.arxiv_2210_11538.measureReal_refineStep_of_goodProxy_size_ge_le`,
  `Papers.arxiv_2210_11538.measureReal_refineStep_of_equivOpt_le`,
  `Papers.arxiv_2210_11538.measureReal_refineStep_of_equivOpt_cmin_le`.
* `Papers.arxiv_2210_11538.measureReal_not_equivOptClustering_srFcaResampled_one_le`,
  `Papers.arxiv_2210_11538.measureReal_not_equivOptClustering_srFca_one_le`.

## Source correspondence

* `proof.tex`: Appendix D.
* `theoretical_results.tex`: Section `\label{sec:theory}`
  (Theorem `\label{thm:refine}`).

## Formalization Notes

* The paper's stated linear-exponent / missing-`α` / missing-`H_grad` forms of
  `\label{lem:cluster_conv}`, and
  `\label{thm:refine}` are refuted in `Papers/arxiv_2210_11538/ErrataConvergence.lean` and
  `Papers/arxiv_2210_11538/ErrataMultiStep.lean` (see `Papers/arxiv_2210_11538/README.md`).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal

namespace Papers.arxiv_2210_11538

/-! ### 1. Good Proxy Clusterings and `ONE_SHOT` Survival -/

section GoodProxyClustering

/-- A clustering `𝒞 : Fin m → Option (Fin m)` is an `α`-good proxy for `CStar : Fin m → Fin C`
if every nonempty true cluster `c` has a strict-majority representative in `activeClusters 𝒞`
and every active cluster in `𝒞` has a strict-majority cluster label `cMax` with strictly less
than an `α` fraction of impure clients. -/
@[expose] def IsGoodProxyClustering {m C : ℕ} (𝒞 : Fin m → Option (Fin m))
    (CStar : Fin m → Fin C) (α : ℝ) : Prop :=
  (∀ c : Fin C, (clusterNodes CStar c).Nonempty →
    ∃ a ∈ activeClusters 𝒞, IsClusterLabel 𝒞 CStar (some a) c) ∧
  (∀ a ∈ activeClusters 𝒞,
    ∃ cMax : Fin C, IsClusterLabel 𝒞 CStar (some a) cMax ∧
      (((clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
        α * ((clusterNodes 𝒞 (some a)).card : ℝ))

/-- Definitional unfolding of `IsGoodProxyClustering`. -/
theorem isGoodProxyClustering_def {m C : ℕ} (𝒞 : Fin m → Option (Fin m))
    (CStar : Fin m → Fin C) (α : ℝ) :
    IsGoodProxyClustering 𝒞 CStar α =
      ((∀ c : Fin C, (clusterNodes CStar c).Nonempty →
        ∃ a ∈ activeClusters 𝒞, IsClusterLabel 𝒞 CStar (some a) c) ∧
      (∀ a ∈ activeClusters 𝒞,
        ∃ cMax : Fin C, IsClusterLabel 𝒞 CStar (some a) cMax ∧
          (((clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
            α * ((clusterNodes 𝒞 (some a)).card : ℝ))) := rfl

/-- Characterization of `IsGoodProxyClustering`. -/
theorem isGoodProxyClustering_iff {m C : ℕ} {𝒞 : Fin m → Option (Fin m)}
    {CStar : Fin m → Fin C} {α : ℝ} :
    IsGoodProxyClustering 𝒞 CStar α ↔
      (∀ c : Fin C, (clusterNodes CStar c).Nonempty →
        ∃ a ∈ activeClusters 𝒞, IsClusterLabel 𝒞 CStar (some a) c) ∧
      (∀ a ∈ activeClusters 𝒞,
        ∃ cMax : Fin C, IsClusterLabel 𝒞 CStar (some a) cMax ∧
          (((clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
            α * ((clusterNodes 𝒞 (some a)).card : ℝ)) := Iff.rfl

/-- Exact recovery `EquivOptClustering 𝒞 CStar` gives an `α`-good proxy clustering for any
`α > 0`. -/
theorem isGoodProxyClustering_of_equivOptClustering {m C : ℕ}
    {𝒞 : Fin m → Option (Fin m)} {CStar : Fin m → Fin C} {α : ℝ} (hα : 0 < α)
    (h𝒞 : EquivOptClustering 𝒞 CStar) :
    IsGoodProxyClustering 𝒞 CStar α := by
  rw [equivOptClustering_iff] at h𝒞
  rw [isGoodProxyClustering_iff]
  constructor
  · intro c ⟨i, hi⟩
    have hi_c : CStar i = c := mem_clusterNodes_iff.mp hi
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp (h𝒞.1 i)
    refine ⟨a, mem_activeClusters_iff.mpr ⟨i, ha⟩, ?_⟩
    rw [isClusterLabel_iff]
    have hfilt : (clusterNodes 𝒞 (some a)).filter (fun j ↦ CStar j = c) =
        clusterNodes 𝒞 (some a) := by
      rw [Finset.filter_eq_self]
      intro j hj
      exact ((h𝒞.2 j i).mp ((mem_clusterNodes_iff.mp hj).trans ha.symm)).trans hi_c
    have hpos : 0 < (clusterNodes 𝒞 (some a)).card :=
      Finset.card_pos.mpr ⟨i, mem_clusterNodes_iff.mpr ha⟩
    rw [hfilt]
    omega
  · intro a ha
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    refine ⟨CStar i, ?_, ?_⟩
    · rw [isClusterLabel_iff]
      have hfilt : (clusterNodes 𝒞 (some a)).filter (fun j ↦ CStar j = CStar i) =
          clusterNodes 𝒞 (some a) := by
        rw [Finset.filter_eq_self]
        intro j hj
        exact (h𝒞.2 j i).mp ((mem_clusterNodes_iff.mp hj).trans hi.symm)
      have hpos : 0 < (clusterNodes 𝒞 (some a)).card :=
        Finset.card_pos.mpr ⟨i, mem_clusterNodes_iff.mpr hi⟩
      rw [hfilt]
      omega
    · have hfilt : (clusterNodes 𝒞 (some a)).filter (fun j ↦ CStar j ≠ CStar i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro j hj hne
        exact hne ((h𝒞.2 j i).mp ((mem_clusterNodes_iff.mp hj).trans hi.symm))
      have hpos : (0 : ℝ) < ((clusterNodes 𝒞 (some a)).card : ℝ) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, mem_clusterNodes_iff.mpr hi⟩)
      rw [hfilt, Finset.card_empty, Nat.cast_zero]
      exact mul_pos hα hpos

/-- Extracts a cluster-labeling map `label : Fin m → Fin C` from `IsGoodProxyClustering 𝒞 CStar α`
such that `R_good a := (clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i = label a)` is a
nonempty majority subset with at most `α` fraction of outsiders, `CStar` is nonempty on `label a`,
and `label` surjects `activeClusters 𝒞` onto all nonempty ground-truth clusters. -/
theorem exists_label_of_isGoodProxyClustering {m C : ℕ} {𝒞 : Fin m → Option (Fin m)}
    {CStar : Fin m → Fin C} {α : ℝ} (h𝒞 : IsGoodProxyClustering 𝒞 CStar α) :
    ∃ label : Fin m → Fin C,
      (∀ c : Fin C, (clusterNodes CStar c).Nonempty →
        ∃ a ∈ activeClusters 𝒞, label a = c) ∧
      (∀ a ∈ activeClusters 𝒞,
        let R_good := (clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i = label a)
        R_good ⊆ clusterNodes 𝒞 (some a) ∧
        R_good.Nonempty ∧
        ((clusterNodes 𝒞 (some a) \ R_good).card : ℝ) ≤
          α * ((clusterNodes 𝒞 (some a)).card : ℝ) ∧
        (clusterNodes CStar (label a)).Nonempty) := by
  classical
  rw [isGoodProxyClustering_iff] at h𝒞
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨Fin.elim0, fun _ ⟨i, _⟩ ↦ Fin.elim0 i, fun a _ ↦ Fin.elim0 a⟩
  · let label : Fin m → Fin C := fun a ↦
      if ha : a ∈ activeClusters 𝒞 then (h𝒞.2 a ha).choose else CStar ⟨0, hm⟩
    have hlabel_spec : ∀ (a : Fin m) (ha : a ∈ activeClusters 𝒞),
        IsClusterLabel 𝒞 CStar (some a) (label a) ∧
        (((clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i ≠ label a)).card : ℝ) <
          α * ((clusterNodes 𝒞 (some a)).card : ℝ) := by
      intro a ha
      have hlbl_eq : label a = (h𝒞.2 a ha).choose := by
        dsimp only [label]
        split_ifs
        rfl
      simpa only [← hlbl_eq] using (h𝒞.2 a ha).choose_spec
    refine ⟨label, fun c hc ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨a, ha_act, ha_lbl⟩ := h𝒞.1 c hc
      exact ⟨a, ha_act, isClusterLabel_unique (hlabel_spec a ha_act).1 ha_lbl⟩
    · obtain ⟨hlbl, himp⟩ := hlabel_spec a ha
      let R_good := (clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i = label a)
      have hcard_pos : 0 < (clusterNodes 𝒞 (some a)).card := by
        rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
        exact Finset.card_pos.mpr ⟨i, mem_clusterNodes_iff.mpr hi⟩
      rw [isClusterLabel_iff] at hlbl
      have hlt : (clusterNodes 𝒞 (some a)).card < 2 * R_good.card := hlbl
      have hRne : R_good.Nonempty := Finset.card_pos.mp (by omega)
      have hsdiff : clusterNodes 𝒞 (some a) \ R_good =
          (clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i ≠ label a) := by
        ext i
        simp only [R_good, Finset.mem_sdiff, Finset.mem_filter]
        tauto
      obtain ⟨i₀, hi₀⟩ := hRne
      have hi₀_true : i₀ ∈ clusterNodes CStar (label a) :=
        mem_clusterNodes_iff.mpr (Finset.mem_filter.mp hi₀).2
      refine ⟨Finset.filter_subset _ _, ⟨i₀, hi₀⟩, ?_, ⟨i₀, hi₀_true⟩⟩
      rw [hsdiff]
      exact himp.le

/-- Non-asymptotic volumetric guarantee that `oneShotCluster` fails `IsGoodProxyClustering` with
probability at most `exp (-c_min^2 / (128 m)) + exp (-α^2 t^2 / (32 m))`. -/
theorem measureReal_not_isGoodProxyClustering_oneShot_le {d m C : ℕ} [NeZero d] [NeZero m]
    [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α η δ r : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hα0 : 0 < α) (hα1 : α < 1 / 2) {t : ℕ}
    (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ : 0 < δ) (hr : 0 ≤ r)
    (hmargin : Real.sqrt d * r + 2 * L * δ <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 -
        (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ))) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ¬ IsGoodProxyClustering
          (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar α} ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) := by
  let E_miss : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    {samp | ∃ c : Fin C, ¬ ∃ a ∈ activeClusters
        (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
      IsClusterLabel
        (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar (some a) c}
  let E_imp : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    {samp | ∃ a ∈ activeClusters
        (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)),
      ¬ ∃ cMax : Fin C,
        IsClusterLabel
          (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar (some a) cMax ∧
        (((clusterNodes
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
            (some a)).filter (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
          α * ((clusterNodes
            (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀))
            (some a)).card : ℝ)}
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ¬ IsGoodProxyClustering
          (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar α} ⊆
      E_miss ∪ E_imp := by
    intro samp hsamp
    by_contra hnone
    simp only [Set.mem_union, not_or] at hnone
    apply hsamp
    rw [isGoodProxyClustering_iff]
    refine ⟨fun c _ ↦ ?_, fun a ha ↦ ?_⟩
    · by_contra hc
      exact hnone.1 ⟨c, hc⟩
    · by_contra ha_bad
      exact hnone.2 ⟨a, ha, ha_bad⟩
  have hmono := measureReal_mono hsub (measure_ne_top (globalMeasure 𝒟 n) _)
  have hunion := measureReal_union_le E_miss E_imp (μ := globalMeasure 𝒟 n)
  have h1 := measureReal_missing_clusterLabel_oneShot_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos
    hLhat hclust ht_le hη0 hηL hw₀ T hδ hr hmargin hq_survive
  have h2 := measureReal_impurity_ge_oneShot_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat hclust
    hα0 hα1 t hη0 hηL hw₀ T hδ hr hmargin hq_imp
  linarith

end GoodProxyClustering

/-! ### 2. Volumetric Cluster Iterate Tail (`lem:cluster_conv`) -/

section ClusterIterateVolumetric

/-- Corrected volumetric tail bound for `trimmedMeanGD` (`lem:cluster_conv`): for a fixed cluster
subset `S` with good subset `R_good ⊆ S` having at most `α ≤ β < 1/2` fraction of impurities and
intra-cluster population gradient heterogeneity `H_grad`, `trimmedMeanGD` deviates from
`clusterMinimizer f 𝒟 𝒲 CStar c'` by more than `δ_cluster` with probability at most
`2 d (1 + 2 D / δ)^d (exp (-(1 - α) |S| n_min r^2 / (2 L̂^2)) + |S| exp (-n_min s^2 / (2 L̂^2)))`.
-/
theorem measureReal_trimmedMeanGD_sub_clusterMinimizer_ge_le {d m C : ℕ} [NeZero d] [NeZero m]
    {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ β η H_grad α r s : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) (hδ : 0 < δ) (hH : 0 ≤ H_grad) (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hαβ : α ≤ β) (hβ1 : β < 1 / 2) (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (CStar : Fin m → Fin C) (c' : Fin C)
    (hc' : (clusterNodes CStar c').Nonempty) (S R_good : Finset (Fin m)) (hRsub : R_good ⊆ S)
    (hRne : R_good.Nonempty) (hbad : ((S \ R_good).card : ℝ) ≤ α * (S.card : ℝ))
    (hhet : ∀ w ∈ 𝒲, ∀ i ∈ R_good, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar c' w) k| ≤ H_grad)
    (T : ℕ) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        (1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r + 3 * β * s) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ + H_grad))) <
          ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ S -
            clusterMinimizer f 𝒟 𝒲 CStar c'‖} ≤
      2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        (Real.exp (-(1 - α) * (S.card : ℝ) * (minSampleSize n : ℝ) * r ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (S.card : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) := by
  classical
  obtain ⟨N, hNW, _, hNcov, hNcard⟩ := exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ
  have hS : S.Nonempty := hRne.mono hRsub
  have hα0 : 0 ≤ α := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hbad)
    (Nat.cast_pos.mpr hS.card_pos)
  have hβ0 : 0 ≤ β := hα0.trans hαβ
  have hbad_β : ((S \ R_good).card : ℝ) ≤ β * (S.card : ℝ) :=
    hbad.trans (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _))
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        (1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r + 3 * β * s) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ + H_grad))) <
          ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ S -
            clusterMinimizer f 𝒟 𝒲 CStar c'‖} ⊆
      clusterNetBadEvent gradF 𝒟 n R_good N r s := by
    intro samp hsamp
    by_contra hgood
    have hnorm := norm_trimmedMeanGD_sub_clusterMinimizer_le hreg 𝒟 hf_meas hf_int h𝒲
      hδ.le hH hr hs hβ0 hβ1 hη0 hηL hw₀ CStar c' hc' S R_good hS hRsub hRne hbad_β hhet n
      hNcov hgood T
    simp only [Set.mem_ofPred_eq] at hsamp
    linarith
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_clusterNetBadEvent_le hreg 𝒟 hf_meas h𝒲 n hn_pos (minSampleSize_le n) hLhat
      hRsub hRne hbad hNW hδ hNcard hr hs)

end ClusterIterateVolumetric

/-! ### 3. Fixed-Proxy Volumetric One-Step `refineStep` Recovery -/

section FixedProxyRefine

/-- Null-measurable bad union event on `globalMeasure 𝒟 n` for one step of `refineStep`: either
some active proxy `a ∈ active` fails `clusterNetBadEvent ... (R_good a) N_cl r_cl s_cl` or some
client `i : Fin m` fails `nodeNetBadEvent ... N_node r_node`. -/
@[expose] def refineProxyBadEvent {d m : ℕ} {ι 𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ)
    (active : Finset ι) (R_good : ι → Finset (Fin m))
    (N_cl N_node : Finset (EuclideanSpace ℝ (Fin d)))
    (r_cl s_cl r_node : ℝ) : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
  (⋃ a ∈ active, clusterNetBadEvent gradF 𝒟 n (R_good a) N_cl r_cl s_cl) ∪
    (⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N_node r_node)

/-- Definitional unfolding of `refineProxyBadEvent`. -/
theorem refineProxyBadEvent_def {d m : ℕ} {ι 𝒵 : Type*} [MeasurableSpace 𝒵]
    (gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d))
    (𝒟 : Fin m → Measure 𝒵) (n : Fin m → ℕ)
    (active : Finset ι) (R_good : ι → Finset (Fin m))
    (N_cl N_node : Finset (EuclideanSpace ℝ (Fin d))) (r_cl s_cl r_node : ℝ) :
    refineProxyBadEvent gradF 𝒟 n active R_good N_cl N_node r_cl s_cl r_node =
      (⋃ a ∈ active, clusterNetBadEvent gradF 𝒟 n (R_good a) N_cl r_cl s_cl) ∪
        (⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N_node r_node) := rfl

/-- Membership characterization for `refineProxyBadEvent`. -/
theorem mem_refineProxyBadEvent_iff {d m : ℕ} {ι 𝒵 : Type*} [MeasurableSpace 𝒵]
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {𝒟 : Fin m → Measure 𝒵} {n : Fin m → ℕ}
    {active : Finset ι} {R_good : ι → Finset (Fin m)}
    {N_cl N_node : Finset (EuclideanSpace ℝ (Fin d))} {r_cl s_cl r_node : ℝ}
    {samp : (i : Fin m) → Fin (n i) → 𝒵} :
    samp ∈ refineProxyBadEvent gradF 𝒟 n active R_good N_cl N_node r_cl s_cl r_node ↔
      (∃ a ∈ active, samp ∈ clusterNetBadEvent gradF 𝒟 n (R_good a) N_cl r_cl s_cl) ∨
        (∃ i : Fin m, samp i ∈ nodeNetBadEvent gradF 𝒟 n i N_node r_node) := by
  simp [refineProxyBadEvent_def]

/-- `refineProxyBadEvent` is `NullMeasurableSet` under `globalMeasure 𝒟 n`. -/
theorem nullMeasurableSet_refineProxyBadEvent {d m : ℕ} {ι 𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (active : Finset ι) (R_good : ι → Finset (Fin m))
    (N_cl N_node : Finset (EuclideanSpace ℝ (Fin d))) (r_cl s_cl r_node : ℝ) :
    NullMeasurableSet
      (refineProxyBadEvent gradF 𝒟 n active R_good N_cl N_node r_cl s_cl r_node)
      (globalMeasure 𝒟 n) := by
  rw [refineProxyBadEvent_def]
  refine NullMeasurableSet.union ?_ ?_
  · exact NullMeasurableSet.biUnion active.countable_toSet fun a _ ↦
      nullMeasurableSet_clusterNetBadEvent hreg 𝒟 hf_meas n (R_good a) N_cl r_cl s_cl
  · refine NullMeasurableSet.iUnion fun i ↦ ?_
    have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
    rw [globalMeasure_def]
    exact (nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N_node r_node).preimage
      hmp.quasiMeasurePreserving

private lemma sum_card_disjoint_le {ι : Type*} {m : ℕ} (active : Finset ι)
    (S : ι → Finset (Fin m))
    (hdisj : ∀ a ∈ active, ∀ b ∈ active, a ≠ b → Disjoint (S a) (S b)) :
    ∑ a ∈ active, (S a).card ≤ m := by
  classical
  have hcard : ∑ a ∈ active, (S a).card = (active.biUnion S).card :=
    (Finset.card_biUnion fun a ha b hb hab ↦ hdisj a ha b hb hab).symm
  rw [hcard]
  exact (Finset.card_le_univ _).trans_eq (Finset.card_fin m)

private lemma activeClusters_pairwiseDisjoint {m : ℕ} (𝒞 : Fin m → Option (Fin m)) :
    ∀ a ∈ activeClusters 𝒞, ∀ b ∈ activeClusters 𝒞, a ≠ b →
      Disjoint (clusterNodes 𝒞 (some a)) (clusterNodes 𝒞 (some b)) := by
  intro a _ b _ hab
  rw [Finset.disjoint_left]
  intro i hia hib
  exact hab (Option.some.inj
    ((mem_clusterNodes_iff.mp hia).symm.trans (mem_clusterNodes_iff.mp hib)))

private lemma clusterNodes_true_pairwiseDisjoint {m C : ℕ} (CStar : Fin m → Fin C) :
    ∀ c₁ ∈ (Finset.univ : Finset (Fin C)), ∀ c₂ ∈ (Finset.univ : Finset (Fin C)),
      c₁ ≠ c₂ → Disjoint (clusterNodes CStar c₁) (clusterNodes CStar c₂) := by
  intro c₁ _ c₂ _ hne
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  exact hne ((mem_clusterNodes_iff.mp hi₁).symm.trans (mem_clusterNodes_iff.mp hi₂))

private lemma measureReal_iUnion_nodeNetBadEvent_le {d m : ℕ} [NeZero m] {𝒵 : Type*}
    [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))} {μ L D δ : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n) (hLhat : 0 < euclidLipNorm Lcoord)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hNW : (N : Set _) ⊆ 𝒲)
    (hNcard : (N.card : ℝ) ≤ (1 + 2 * D / δ) ^ d) {r : ℝ} (hr : 0 ≤ r) :
    (globalMeasure 𝒟 n).real
        (⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r) ≤
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  let p_node : ℝ := 2 * (d : ℝ) * (1 + 2 * D / δ) ^ d *
    Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  calc
    (globalMeasure 𝒟 n).real
        (⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r)
      ≤ ∑ i : Fin m, (globalMeasure 𝒟 n).real
          (Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N r) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ i : Fin m, (clientMeasure 𝒟 n i).real (nodeNetBadEvent gradF 𝒟 n i N r) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hmp := measurePreserving_eval (fun i' : Fin m ↦ clientMeasure 𝒟 n i') i
        rw [globalMeasure_def, Measure.real, Measure.real,
          hmp.measure_preimage (nullMeasurableSet_nodeNetBadEvent hreg 𝒟 hf_meas n i N r)]
    _ ≤ ∑ _i : Fin m, p_node := Finset.sum_le_sum fun i _ ↦
        measureReal_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos (minSampleSize_le n) hLhat i
          hNW hNcard hr
    _ = 2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * r ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, p_node]
        ring

private lemma sum_exp_neg_card_le {ι : Type*} (s : Finset ι) (size : ι → ℕ)
    {t : ℕ} (ht : ∀ a ∈ s, t ≤ size a) {M : ℝ} (hM : (s.card : ℝ) ≤ M)
    (c n_min r2 B : ℝ) (hc : 0 ≤ c) (hn : 0 ≤ n_min) (hr : 0 ≤ r2) (hB : 0 < B) :
    ∑ a ∈ s, Real.exp (-c * (size a : ℝ) * n_min * r2 / B) ≤
      M * Real.exp (-c * (t : ℝ) * n_min * r2 / B) := by
  have hterm : ∀ a ∈ s, Real.exp (-c * (size a : ℝ) * n_min * r2 / B) ≤
      Real.exp (-c * (t : ℝ) * n_min * r2 / B) := fun a ha ↦ by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hB.le)
    have hcard : (t : ℝ) ≤ (size a : ℝ) := Nat.cast_le.mpr (ht a ha)
    have hfac : 0 ≤ c * n_min * r2 := mul_nonneg (mul_nonneg hc hn) hr
    have hmul : (t : ℝ) * (c * n_min * r2) ≤ (size a : ℝ) * (c * n_min * r2) :=
      mul_le_mul_of_nonneg_right hcard hfac
    linarith
  calc
    ∑ a ∈ s, Real.exp (-c * (size a : ℝ) * n_min * r2 / B)
      ≤ ∑ _a ∈ s, Real.exp (-c * (t : ℝ) * n_min * r2 / B) := Finset.sum_le_sum hterm
    _ = (s.card : ℝ) * Real.exp (-c * (t : ℝ) * n_min * r2 / B) := by simp
    _ ≤ M * Real.exp (-c * (t : ℝ) * n_min * r2 / B) :=
        mul_le_mul_of_nonneg_right hM (Real.exp_pos _).le

/-- Volumetric measure bound for `refineProxyBadEvent` over pairwise disjoint clusters `S a`
containing `R_good a` with impurity fraction at most `α`. -/
theorem measureReal_refineProxyBadEvent_le {d m : ℕ} [NeZero m] {ι 𝒵 : Type*}
    [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node α r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) (active : Finset ι) (S R_good : ι → Finset (Fin m))
    (hdisj : ∀ a ∈ active, ∀ b ∈ active, a ≠ b → Disjoint (S a) (S b))
    (hRsub : ∀ a ∈ active, R_good a ⊆ S a) (hRne : ∀ a ∈ active, (R_good a).Nonempty)
    (hbad : ∀ a ∈ active, ((S a \ R_good a).card : ℝ) ≤ α * ((S a).card : ℝ))
    {N_cl N_node : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_clW : (N_cl : Set _) ⊆ 𝒲) (hN_nodeW : (N_node : Set _) ⊆ 𝒲) (hδ_cl : 0 < δ_cl)
    (hN_cl_card : (N_cl.card : ℝ) ≤ (1 + 2 * D / δ_cl) ^ d)
    (hN_node_card : (N_node.card : ℝ) ≤ (1 + 2 * D / δ_node) ^ d)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node) :
    (globalMeasure 𝒟 n).real
        (refineProxyBadEvent gradF 𝒟 n active R_good N_cl N_node r_cl s_cl r_node) ≤
      2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        (∑ a ∈ active,
          Real.exp (-(1 - α) * ((S a).card : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  rw [refineProxyBadEvent_def]
  have hn_le := minSampleSize_le n
  have hunion := measureReal_union_le
    (⋃ a ∈ active, clusterNetBadEvent gradF 𝒟 n (R_good a) N_cl r_cl s_cl)
    (⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N_node r_node)
    (μ := globalMeasure 𝒟 n)
  let K_cl : ℝ := 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d
  have hK_cl_nn : 0 ≤ K_cl := by
    have hD_nn : 0 ≤ 1 + 2 * D / δ_cl :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ_cl.le)
    positivity
  let e_s : ℝ := Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  have hcl_bound :
      (globalMeasure 𝒟 n).real
        (⋃ a ∈ active, clusterNetBadEvent gradF 𝒟 n (R_good a) N_cl r_cl s_cl) ≤
      K_cl * (∑ a ∈ active,
          Real.exp (-(1 - α) * ((S a).card : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) + (m : ℝ) * e_s) := by
    calc
      (globalMeasure 𝒟 n).real
          (⋃ a ∈ active, clusterNetBadEvent gradF 𝒟 n (R_good a) N_cl r_cl s_cl)
        ≤ ∑ a ∈ active, (globalMeasure 𝒟 n).real
            (clusterNetBadEvent gradF 𝒟 n (R_good a) N_cl r_cl s_cl) :=
          measureReal_biUnion_finset_le active _
      _ ≤ ∑ a ∈ active,
            K_cl * (Real.exp (-(1 - α) * ((S a).card : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2)) + ((S a).card : ℝ) * e_s) :=
          Finset.sum_le_sum fun a ha ↦ measureReal_clusterNetBadEvent_le hreg 𝒟 hf_meas h𝒲 n
            hn_pos hn_le hLhat (hRsub a ha) (hRne a ha) (hbad a ha) hN_clW hδ_cl hN_cl_card
            hr_cl hs_cl
      _ = K_cl * (∑ a ∈ active,
            Real.exp (-(1 - α) * ((S a).card : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2)) + (∑ a ∈ active, ((S a).card : ℝ)) * e_s) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      _ ≤ K_cl * (∑ a ∈ active,
            Real.exp (-(1 - α) * ((S a).card : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2)) + (m : ℝ) * e_s) := by
          refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hK_cl_nn
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast sum_card_disjoint_le active S hdisj
  have hnode_bound := measureReal_iUnion_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hLhat
    hN_nodeW hN_node_card hr_node
  linarith

/-- Deterministic recovery on the complement of `refineProxyBadEvent` for a labeled proxy
clustering `𝒞`. -/
theorem refineStep_recovers_of_notMem_refineProxyBadEvent {d m C : ℕ} [NeZero d] [NeZero m]
    [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node ε₁ ε₂ thresh β η H_grad r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    {𝒞 : Fin m → Option (Fin m)} {label : Fin m → Fin C} {R_good : Fin m → Finset (Fin m)}
    (hsurj : ∀ c : Fin C, (clusterNodes CStar c).Nonempty →
      ∃ a ∈ activeClusters 𝒞, label a = c)
    (hRsub : ∀ a ∈ activeClusters 𝒞, R_good a ⊆ clusterNodes 𝒞 (some a))
    (hRne : ∀ a ∈ activeClusters 𝒞, (R_good a).Nonempty)
    (hRlbl : ∀ a ∈ activeClusters 𝒞, ∀ i ∈ R_good a, CStar i = label a)
    (hbad : ∀ a ∈ activeClusters 𝒞,
      ((clusterNodes 𝒞 (some a) \ R_good a).card : ℝ) ≤
        β * ((clusterNodes 𝒞 (some a)).card : ℝ))
    (hact_ne : ∀ a ∈ activeClusters 𝒞, (clusterNodes CStar (label a)).Nonempty)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) {t : ℕ} (ht : t ≤ minClusterSize CStar)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_cl : 0 ≤ δ_cl) (hδ_node : 0 ≤ δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    {N_cl N_node : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_cl_cov : ∀ w ∈ 𝒲, ∃ v ∈ N_cl, ‖w - v‖ ≤ δ_cl)
    (hN_node_cov : ∀ w ∈ 𝒲, ∃ v ∈ N_node, ‖w - v‖ ≤ δ_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2)
    {samp : (i : Fin m) → Fin (n i) → 𝒵}
    (hsamp : samp ∉ refineProxyBadEvent gradF 𝒟 n (activeClusters 𝒞) R_good
      N_cl N_node r_cl s_cl r_node) :
    let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
      β η thresh t T w₀ 𝒞
    EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
          (1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))) := by
  rw [mem_refineProxyBadEvent_iff, not_or] at hsamp
  have hω : ∀ a ∈ activeClusters 𝒞,
      ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes 𝒞 (some a)) -
        clusterMinimizer f 𝒟 𝒲 CStar (label a)‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))) := fun a ha ↦ by
    refine norm_trimmedMeanGD_sub_clusterMinimizer_le hreg 𝒟 hf_meas hf_int h𝒲
      hδ_cl hH hr_cl hs_cl hβ0 hβ1 hη0 hηL hw₀ CStar (label a) (hact_ne a ha)
      (clusterNodes 𝒞 (some a)) (R_good a) ((hRne a ha).mono (hRsub a ha))
      (hRsub a ha) (hRne a ha) (hbad a ha) ?_ n hN_cl_cov (fun hbad_a ↦ hsamp.1 ⟨a, ha, hbad_a⟩) T
    intro w hw i hi k
    rw [← hRlbl a ha i hi]
    exact hhet w hw i k
  have hnode : ∀ i : Fin m,
      ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node) := fun i ↦
    norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent hreg 𝒟 hf_meas hf_int h𝒲
      hδ_node hr_node hη0 hηL hw₀ n i hN_node_cov (fun hbad_i ↦ hsamp.2 ⟨i, hbad_i⟩) T
  exact refineStep_recovers_of_proxies hclust (Real.sqrt_nonneg _) hsurj hact_ne
    (fun i ↦ norm_clusterMinimizer_sub_nodeMinimizer_le hreg 𝒟 hf_meas hf_int h𝒲 hclust i)
    hω hnode (fun c _ ↦ ht.trans (minClusterSize_le CStar c)) hgap_recluster hgap_merge

/-- Deterministic recovery on the complement of the `CStar`-indexed `refineProxyBadEvent` when
`EquivOptClustering 𝒞 CStar` already holds. -/
theorem refineStep_of_equivOpt_recovers_of_notMem_refineProxyBadEvent {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node ε₁ ε₂ thresh β η H_grad r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    {𝒞 : Fin m → Option (Fin m)} (h𝒞 : EquivOptClustering 𝒞 CStar)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) {t : ℕ} (ht : t ≤ minClusterSize CStar)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_cl : 0 ≤ δ_cl) (hδ_node : 0 ≤ δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    {N_cl N_node : Finset (EuclideanSpace ℝ (Fin d))}
    (hN_cl_cov : ∀ w ∈ 𝒲, ∃ v ∈ N_cl, ‖w - v‖ ≤ δ_cl)
    (hN_node_cov : ∀ w ∈ 𝒲, ∃ v ∈ N_node, ‖w - v‖ ≤ δ_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2)
    {samp : (i : Fin m) → Fin (n i) → 𝒵}
    (hsamp : samp ∉ refineProxyBadEvent gradF 𝒟 n
      (Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty))
      (fun c ↦ clusterNodes CStar c) N_cl N_node r_cl s_cl r_node) :
    let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
      β η thresh t T w₀ 𝒞
    EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
          (1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))) := by
  rw [mem_refineProxyBadEvent_iff, not_or] at hsamp
  have hω : ∀ c : Fin C, (clusterNodes CStar c).Nonempty →
      ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes CStar c) -
        clusterMinimizer f 𝒟 𝒲 CStar c‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))) := fun c hc ↦ by
    have hbad_zero : ((clusterNodes CStar c \ clusterNodes CStar c).card : ℝ) ≤
        β * ((clusterNodes CStar c).card : ℝ) := by
      simp [mul_nonneg hβ0 (Nat.cast_nonneg _)]
    refine norm_trimmedMeanGD_sub_clusterMinimizer_le hreg 𝒟 hf_meas hf_int h𝒲
      hδ_cl hH hr_cl hs_cl hβ0 hβ1 hη0 hηL hw₀ CStar c hc
      (clusterNodes CStar c) (clusterNodes CStar c) hc Finset.Subset.rfl hc hbad_zero ?_ n
      hN_cl_cov (fun hbad_c ↦ hsamp.1 ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, hbad_c⟩)
      T
    intro w hw i hi k
    rw [← mem_clusterNodes_iff.mp hi]
    exact hhet w hw i k
  have hnode : ∀ i : Fin m,
      ‖localTrainGD 𝒲 gradF n samp η T w₀ i - nodeMinimizer f 𝒟 𝒲 i‖ ≤
      (1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node) := fun i ↦
    norm_localTrainGD_sub_le_of_notMem_nodeNetBadEvent hreg 𝒟 hf_meas hf_int h𝒲
      hδ_node hr_node hη0 hηL hw₀ n i hN_node_cov (fun hbad_i ↦ hsamp.2 ⟨i, hbad_i⟩) T
  exact refineStep_preserves_equivOptClustering hclust (Real.sqrt_nonneg _) h𝒞
    (fun i ↦ norm_clusterMinimizer_sub_nodeMinimizer_le hreg 𝒟 hf_meas hf_int h𝒲 hclust i)
    hω hnode (fun c _ ↦ ht.trans (minClusterSize_le CStar c)) hgap_recluster hgap_merge

/-- Fixed-proxy volumetric 1-step `refineStep` recovery (`lem:merge_error`, `lem:recluster`,
`thm:refine` on a fixed `IsGoodProxyClustering 𝒞 CStar α`). -/
theorem measureReal_refineStep_of_goodProxy_le {d m C : ℕ} [NeZero d] [NeZero m] [NeZero C]
    {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node ε₁ ε₂ thresh α β η H_grad r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    {𝒞 : Fin m → Option (Fin m)} (h𝒞 : IsGoodProxyClustering 𝒞 CStar α)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2) {t : ℕ} (ht : t ≤ minClusterSize CStar)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
          β η thresh t T w₀ 𝒞
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        (∑ a ∈ activeClusters 𝒞,
          Real.exp (-(1 - α) * ((clusterNodes 𝒞 (some a)).card : ℝ) *
            (minSampleSize n : ℝ) * r_cl ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  classical
  obtain ⟨label, hsurj, hgood⟩ := exists_label_of_isGoodProxyClustering h𝒞
  obtain ⟨N_cl, hN_clW, _, hN_cl_cov, hN_cl_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_cl
  obtain ⟨N_node, hN_nodeW, _, hN_node_cov, hN_node_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_node
  let R_good : Fin m → Finset (Fin m) := fun a ↦
    (clusterNodes 𝒞 (some a)).filter (fun i ↦ CStar i = label a)
  have hβ0 : 0 ≤ β := hα0.le.trans hαβ
  have hRsub : ∀ a ∈ activeClusters 𝒞, R_good a ⊆ clusterNodes 𝒞 (some a) :=
    fun a ha ↦ (hgood a ha).1
  have hRne : ∀ a ∈ activeClusters 𝒞, (R_good a).Nonempty := fun a ha ↦ (hgood a ha).2.1
  have hbad_α : ∀ a ∈ activeClusters 𝒞,
      ((clusterNodes 𝒞 (some a) \ R_good a).card : ℝ) ≤
        α * ((clusterNodes 𝒞 (some a)).card : ℝ) := fun a ha ↦ (hgood a ha).2.2.1
  have hbad_β : ∀ a ∈ activeClusters 𝒞,
      ((clusterNodes 𝒞 (some a) \ R_good a).card : ℝ) ≤
        β * ((clusterNodes 𝒞 (some a)).card : ℝ) := fun a ha ↦
    (hbad_α a ha).trans (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _))
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
          β η thresh t T w₀ 𝒞
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ⊆
      refineProxyBadEvent gradF 𝒟 n (activeClusters 𝒞) R_good N_cl N_node r_cl s_cl r_node := by
    intro samp hsamp
    by_contra hnot
    exact hsamp (refineStep_recovers_of_notMem_refineProxyBadEvent hreg 𝒟 hf_meas hf_int h𝒲 n
      hclust hhet hsurj hRsub hRne (fun a _ i hi ↦ (Finset.mem_filter.mp hi).2) hbad_β
      (fun a ha ↦ (hgood a ha).2.2.2) hβ0 hβ1 ht hη0 hηL hw₀ T hδ_cl.le hδ_node.le hH
      hr_cl hs_cl hr_node hN_cl_cov hN_node_cov hgap_recluster hgap_merge hnot)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
  exact measureReal_refineProxyBadEvent_le hreg 𝒟 hf_meas h𝒲 n hn_pos hLhat
    (activeClusters 𝒞) (fun a ↦ clusterNodes 𝒞 (some a)) R_good
    (activeClusters_pairwiseDisjoint 𝒞) hRsub hRne hbad_α hN_clW hN_nodeW
    hδ_cl hN_cl_card hN_node_card hr_cl hs_cl hr_node

/-- Size-bounded `(m / t)` corollary of `measureReal_refineStep_of_goodProxy_le` when every active
proxy cluster of `𝒞` has size at least `t > 0`. -/
theorem measureReal_refineStep_of_goodProxy_size_ge_le {d m C : ℕ} [NeZero d] [NeZero m]
    [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node ε₁ ε₂ thresh α β η H_grad r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    {𝒞 : Fin m → Option (Fin m)} (h𝒞 : IsGoodProxyClustering 𝒞 CStar α)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_pos : 0 < t) (ht : t ≤ minClusterSize CStar)
    (ht_act : ∀ a ∈ activeClusters 𝒞, t ≤ (clusterNodes 𝒞 (some a)).card)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
          β η thresh t T w₀ 𝒞
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        (((m : ℝ) / (t : ℝ)) *
          Real.exp (-(1 - α) * (t : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  have hbase := measureReal_refineStep_of_goodProxy_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat
    hclust hhet h𝒞 hα0 hαβ hβ1 ht hη0 hηL hw₀ T hδ_cl hδ_node hH hr_cl hs_cl hr_node
    hgap_recluster hgap_merge
  refine hbase.trans ?_
  have h1a : 0 ≤ 1 - α := by linarith
  have hD_nn : 0 ≤ 1 + 2 * D / δ_cl :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ_cl.le)
  have hK_nn : 0 ≤ 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d := by positivity
  have hcard_act : ((activeClusters 𝒞).card : ℝ) ≤ (m : ℝ) / (t : ℝ) := by
    rw [le_div_iff₀ (Nat.cast_pos.mpr ht_pos)]
    have hnat : (activeClusters 𝒞).card * t ≤ m := calc
      (activeClusters 𝒞).card * t
        = ∑ _a ∈ activeClusters 𝒞, t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ a ∈ activeClusters 𝒞, (clusterNodes 𝒞 (some a)).card :=
          Finset.sum_le_sum fun a ha ↦ ht_act a ha
      _ ≤ m := sum_card_disjoint_le (activeClusters 𝒞) (fun a ↦ clusterNodes 𝒞 (some a))
          (activeClusters_pairwiseDisjoint 𝒞)
    exact_mod_cast hnat
  have hsum_le := sum_exp_neg_card_le (activeClusters 𝒞)
    (fun a ↦ (clusterNodes 𝒞 (some a)).card) ht_act hcard_act
    (1 - α) (minSampleSize n : ℝ) (r_cl ^ 2) (2 * euclidLipNorm Lcoord ^ 2)
    h1a (Nat.cast_nonneg _) (sq_nonneg _) (by positivity)
  gcongr

/-- Fixed-clustering volumetric 1-step `refineStep` preservation when `EquivOptClustering 𝒞 CStar`
already holds (`α = 0`), summed over nonempty true clusters `c : Fin C`. -/
theorem measureReal_refineStep_of_equivOpt_le {d m C : ℕ} [NeZero d] [NeZero m] [NeZero C]
    {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node ε₁ ε₂ thresh β η H_grad r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    {𝒞 : Fin m → Option (Fin m)} (h𝒞 : EquivOptClustering 𝒞 CStar)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) {t : ℕ} (ht : t ≤ minClusterSize CStar)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
          β η thresh t T w₀ 𝒞
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        (∑ c ∈ Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty),
          Real.exp (-((clusterNodes CStar c).card : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  classical
  obtain ⟨N_cl, hN_clW, _, hN_cl_cov, hN_cl_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_cl
  obtain ⟨N_node, hN_nodeW, _, hN_node_cov, hN_node_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_node
  let activeC : Finset (Fin C) :=
    Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty)
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
          β η thresh t T w₀ 𝒞
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ⊆
      refineProxyBadEvent gradF 𝒟 n activeC (fun c ↦ clusterNodes CStar c)
        N_cl N_node r_cl s_cl r_node := by
    intro samp hsamp
    by_contra hnot
    exact hsamp (refineStep_of_equivOpt_recovers_of_notMem_refineProxyBadEvent hreg 𝒟 hf_meas
      hf_int h𝒲 n hclust hhet h𝒞 hβ0 hβ1 ht hη0 hηL hw₀ T hδ_cl.le hδ_node.le hH
      hr_cl hs_cl hr_node hN_cl_cov hN_node_cov hgap_recluster hgap_merge hnot)
  have hbad0 : ∀ c ∈ activeC,
      ((clusterNodes CStar c \ clusterNodes CStar c).card : ℝ) ≤
        0 * ((clusterNodes CStar c).card : ℝ) := fun c _ ↦ by simp
  have hmeas := measureReal_refineProxyBadEvent_le hreg 𝒟 hf_meas h𝒲 n hn_pos hLhat
    activeC (fun c ↦ clusterNodes CStar c) (fun c ↦ clusterNodes CStar c)
    (fun c₁ _ c₂ _ hne ↦ clusterNodes_true_pairwiseDisjoint CStar c₁ (Finset.mem_univ _)
      c₂ (Finset.mem_univ _) hne)
    (fun _ _ ↦ Finset.Subset.rfl) (fun c hc ↦ (Finset.mem_filter.mp hc).2) hbad0
    hN_clW hN_nodeW hδ_cl hN_cl_card hN_node_card hr_cl hs_cl hr_node
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (hmeas.trans_eq ?_)
  dsimp only [activeC]
  simp only [sub_zero, neg_mul, one_mul]

/-- `C * exp (-c_min * ...)` corollary of `measureReal_refineStep_of_equivOpt_le` using
`minClusterSize CStar ≤ (clusterNodes CStar c).card`. -/
theorem measureReal_refineStep_of_equivOpt_cmin_le {d m C : ℕ} [NeZero d] [NeZero m] [NeZero C]
    {𝒵 : Type*} [MeasurableSpace 𝒵] {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D δ_cl δ_node ε₁ ε₂ thresh β η H_grad r_cl s_cl r_node : ℝ} {Lcoord : Fin d → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    {𝒞 : Fin m → Option (Fin m)} (h𝒞 : EquivOptClustering 𝒞 CStar)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1 / 2) {t : ℕ} (ht : t ≤ minClusterSize CStar)
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
          β η thresh t T w₀ 𝒞
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
        ((C : ℝ) *
          Real.exp (-(minClusterSize CStar : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2)) +
          (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
            (2 * euclidLipNorm Lcoord ^ 2))) +
      2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  have hbase := measureReal_refineStep_of_equivOpt_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat
    hclust hhet h𝒞 hβ0 hβ1 ht hη0 hηL hw₀ T hδ_cl hδ_node hH hr_cl hs_cl hr_node
    hgap_recluster hgap_merge
  refine hbase.trans ?_
  have hD_nn : 0 ≤ 1 + 2 * D / δ_cl :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ_cl.le)
  have hK_nn : 0 ≤ 2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d := by positivity
  let activeC := Finset.univ.filter (fun c : Fin C ↦ (clusterNodes CStar c).Nonempty)
  have hcard_le : (activeC.card : ℝ) ≤ (C : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_fin C)
  have hsum_le :
      ∑ c ∈ activeC, Real.exp (-((clusterNodes CStar c).card : ℝ) * (minSampleSize n : ℝ) *
        r_cl ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (C : ℝ) * Real.exp (-(minClusterSize CStar : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
        (2 * euclidLipNorm Lcoord ^ 2)) := by
    simpa [neg_mul, one_mul] using sum_exp_neg_card_le activeC
      (fun c ↦ (clusterNodes CStar c).card) (fun c _ ↦ minClusterSize_le CStar c) hcard_le
      1 (minSampleSize n : ℝ) (r_cl ^ 2) (2 * euclidLipNorm Lcoord ^ 2)
      zero_le_one (Nat.cast_nonneg _) (sq_nonneg _) (by positivity)
  gcongr

end FixedProxyRefine

/-! ### 4. One-Step Resampled and Non-Resampled `SR-FCA` Theorems -/

section OneStepSRFca

/-- One-step resampled `SR-FCA` guarantee (`thm:refine` at `R = 1` on
`Measure.pi (fun _ : Fin 2 ↦ globalMeasure 𝒟 n)`): via finite disjoint partitioning of
`oneShotCluster` realizations, avoids any exponential union bound over `𝒞₀`. -/
theorem measureReal_not_equivOptClustering_srFcaResampled_one_le {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl r_cl s_cl δ_node r_node : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_init : 0 < δ_init) (hr_init : 0 ≤ r_init)
    (hmargin_init : Real.sqrt d * r_init + 2 * L * δ_init <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ)))
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hr_cl : 0 ≤ r_cl) (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (Measure.pi fun _ : Fin 2 ↦ globalMeasure 𝒟 n).real
      {samps : Fin 2 → (i : Fin m) → Fin (n i) → 𝒵 |
        let res := srFcaResampled 𝒲 gradF n β η thresh t T 1 w₀ samps
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) +
        (2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
          (((m : ℝ) / (t : ℝ)) *
            Real.exp (-(1 - α) * (t : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2)) +
            (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
              (2 * euclidLipNorm Lcoord ^ 2))) +
          2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
            Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))) := by
  classical
  have ht_pos : 0 < t := by
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
    have hpow_pos : 0 < (1 + 2 * D / δ_init) ^ d := by
      have : 1 ≤ 1 + 2 * D / δ_init := le_add_of_nonneg_right
        (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ_init.le)
      exact pow_pos (by linarith) d
    have hlhs_pos : 0 < 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
        Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) :=
      mul_pos (mul_pos (mul_pos two_pos hd_pos) hpow_pos) (Real.exp_pos _)
    have hrhs_pos : 0 < α * (t : ℝ) / (8 * (m : ℝ)) := hlhs_pos.trans_le hq_imp
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
    exact_mod_cast (mul_pos_iff_of_pos_left hα0).mp
      ((div_pos_iff_of_pos_right (by positivity)).mp hrhs_pos)
  have ht_min : t ≤ minClusterSize CStar := by
    exact_mod_cast ht_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
  have hα1 : α < 1 / 2 := hαβ.trans_lt hβ1
  let Ω₁ := (i : Fin m) → Fin (n i) → 𝒵
  let μ₁ : Measure Ω₁ := globalMeasure 𝒟 n
  let init𝒞 : Ω₁ → (Fin m → Option (Fin m)) := fun s₀ ↦
    oneShotCluster thresh t (localTrainGD 𝒲 gradF n s₀ η T w₀)
  let GoodResult : (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) → Prop :=
    fun res ↦ EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
          (1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((r_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))
  let Good𝒞 : Finset (Fin m → Option (Fin m)) := Finset.univ.filter fun 𝒞 ↦
    IsGoodProxyClustering 𝒞 CStar α ∧ ∀ a ∈ activeClusters 𝒞, t ≤ (clusterNodes 𝒞 (some a)).card
  let BadInit : Set Ω₁ := {s₀ : Ω₁ | ¬ IsGoodProxyClustering (init𝒞 s₀) CStar α}
  let A : (Fin m → Option (Fin m)) → Set Ω₁ := fun 𝒞 ↦ {s₀ : Ω₁ | init𝒞 s₀ = 𝒞}
  let BadStep : (Fin m → Option (Fin m)) → Set Ω₁ := fun 𝒞 ↦
    {s₁ : Ω₁ | ¬ GoodResult (refineStep 𝒲 gradF n s₁
      (localTrainGD 𝒲 gradF n s₁ η T w₀) β η thresh t T w₀ 𝒞)}
  let q_proxy : ℝ :=
    2 * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
      (((m : ℝ) / (t : ℝ)) *
        Real.exp (-(1 - α) * (t : ℝ) * (minSampleSize n : ℝ) * r_cl ^ 2 /
          (2 * euclidLipNorm Lcoord ^ 2)) +
        (m : ℝ) * Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 /
          (2 * euclidLipNorm Lcoord ^ 2))) +
    2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2))
  have hq_proxy_nn : 0 ≤ q_proxy := by
    have hD1 : 0 ≤ 1 + 2 * D / δ_cl :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ_cl.le)
    have hD2 : 0 ≤ 1 + 2 * D / δ_node :=
      add_nonneg zero_le_one (div_nonneg (mul_nonneg zero_le_two h𝒲.2.2.2.1) hδ_node.le)
    positivity
  have hBadStep_le : ∀ 𝒞 ∈ Good𝒞, μ₁.real (BadStep 𝒞) ≤ q_proxy := fun 𝒞 h𝒞 ↦ by
    rcases Finset.mem_filter.mp h𝒞 with ⟨_, hgood, hcard⟩
    exact measureReal_refineStep_of_goodProxy_size_ge_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos
      hLhat hclust hhet hgood hα0 hαβ hβ1 ht_pos ht_min hcard hη0 hηL hw₀ T
      hδ_cl hδ_node hH hr_cl hs_cl hr_node hgap_recluster hgap_merge
  have hBadInit_le : μ₁.real BadInit ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) :=
    measureReal_not_isGoodProxyClustering_oneShot_le hreg 𝒟 hf_meas hf_int h𝒲 n hn_pos hLhat
      hclust hα0 hα1 ht_le hη0 hηL hw₀ T hδ_init hr_init hmargin_init hq_survive hq_imp
  let Target : Set (Ω₁ × Ω₁) :=
    (BadInit ×ˢ Set.univ) ∪ (⋃ 𝒞 ∈ Good𝒞, A 𝒞 ×ˢ BadStep 𝒞)
  let e : (Fin 2 → Ω₁) ≃ᵐ Ω₁ × Ω₁ := MeasurableEquiv.finTwoArrow
  have hFail_sub :
      {samps : Fin 2 → Ω₁ | ¬ GoodResult (srFcaResampled 𝒲 gradF n β η thresh t T 1 w₀ samps)} ⊆
      e ⁻¹' toMeasurable (μ₁.prod μ₁) Target := by
    intro samps hsamps
    refine subset_toMeasurable (μ₁.prod μ₁) Target ?_
    have hstep_eq : srFcaResampled 𝒲 gradF n β η thresh t T 1 w₀ samps =
        refineStep 𝒲 gradF n (samps 1) (localTrainGD 𝒲 gradF n (samps 1) η T w₀)
          β η thresh t T w₀ (init𝒞 (samps 0)) := by
      rw [srFcaResampled_succ (R := 0), srFcaResampled_zero]
      rfl
    change ¬ GoodResult (srFcaResampled 𝒲 gradF n β η thresh t T 1 w₀ samps) at hsamps
    rw [hstep_eq] at hsamps
    simp only [e, MeasurableEquiv.finTwoArrow_apply, Target, Set.mem_union,
      Set.mem_prod, Set.mem_univ, and_true, Set.mem_iUnion, exists_prop]
    by_cases h0 : samps 0 ∈ BadInit
    · exact Or.inl h0
    · refine Or.inr ⟨init𝒞 (samps 0), ?_, rfl, hsamps⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mp h0,
          fun a ha ↦ oneShotCluster_card_ge_of_mem_activeClusters ha⟩
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ μ₁) (μ₁.prod μ₁) :=
    measurePreserving_finTwoArrow μ₁
  have hA_sum_enn : ∑ 𝒞 ∈ Good𝒞, μ₁ (A 𝒞) ≤ 1 := by
    let f_part : (Fin m → Option (Fin m)) → Set Ω₁ := fun 𝒞 ↦ if 𝒞 ∈ Good𝒞 then A 𝒞 else ∅
    have hdisj : Pairwise (fun 𝒞₁ 𝒞₂ ↦ AEDisjoint μ₁ (f_part 𝒞₁) (f_part 𝒞₂)) := by
      intro 𝒞₁ 𝒞₂ hne
      apply Disjoint.aedisjoint
      rw [Set.disjoint_left]
      intro s₀ h1 h2
      dsimp only [f_part] at h1 h2
      split_ifs at h1 h2 <;> first | exact hne (h1.symm.trans h2) | exact h1 | exact h2
    have hnull : ∀ 𝒞, NullMeasurableSet (f_part 𝒞) μ₁ := fun 𝒞 ↦ by
      dsimp only [f_part]
      split_ifs
      · exact nullMeasurableSet_oneShotCluster_preimage hreg 𝒟 hf_meas n thresh t w₀ T (· = 𝒞)
      · exact nullMeasurableSet_empty
    have hsum_eq : ∑ 𝒞 ∈ Good𝒞, μ₁ (A 𝒞) = μ₁ (⋃ 𝒞, f_part 𝒞) := by
      rw [measure_iUnion₀ hdisj hnull, tsum_fintype]
      calc
        ∑ 𝒞 ∈ Good𝒞, μ₁ (A 𝒞)
          = ∑ 𝒞 : Fin m → Option (Fin m), if 𝒞 ∈ Good𝒞 then μ₁ (A 𝒞) else 0 := by
            rw [Finset.sum_ite_mem, Finset.univ_inter]
        _ = ∑ 𝒞 : Fin m → Option (Fin m), μ₁ (f_part 𝒞) := by
            refine Finset.sum_congr rfl fun 𝒞 _ ↦ ?_
            dsimp only [f_part]
            split_ifs <;> simp
    rw [hsum_eq]
    exact (measure_mono (Set.subset_univ _)).trans measure_univ.le
  have hA_sum_real : ∑ 𝒞 ∈ Good𝒞, μ₁.real (A 𝒞) ≤ 1 := by
    have hto : ∑ 𝒞 ∈ Good𝒞, μ₁.real (A 𝒞) = (∑ 𝒞 ∈ Good𝒞, μ₁ (A 𝒞)).toReal := by
      simp only [Measure.real]
      exact (ENNReal.toReal_sum fun 𝒞 _ ↦ measure_ne_top _ _).symm
    rw [hto]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hA_sum_enn)
  have hTarget_le : (μ₁.prod μ₁).real Target ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) + q_proxy := by
    have h1 : (μ₁.prod μ₁).real (BadInit ×ˢ Set.univ) = μ₁.real BadInit := by
      simp [Measure.real, Measure.prod_prod]
    have h2 : (μ₁.prod μ₁).real (⋃ 𝒞 ∈ Good𝒞, A 𝒞 ×ˢ BadStep 𝒞) ≤ q_proxy := calc
      (μ₁.prod μ₁).real (⋃ 𝒞 ∈ Good𝒞, A 𝒞 ×ˢ BadStep 𝒞)
        ≤ ∑ 𝒞 ∈ Good𝒞, (μ₁.prod μ₁).real (A 𝒞 ×ˢ BadStep 𝒞) :=
          measureReal_biUnion_finset_le Good𝒞 _
      _ = ∑ 𝒞 ∈ Good𝒞, μ₁.real (A 𝒞) * μ₁.real (BadStep 𝒞) :=
          Finset.sum_congr rfl fun 𝒞 _ ↦ by
            simp [Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      _ ≤ ∑ 𝒞 ∈ Good𝒞, μ₁.real (A 𝒞) * q_proxy :=
          Finset.sum_le_sum fun 𝒞 h𝒞 ↦
            mul_le_mul_of_nonneg_left (hBadStep_le 𝒞 h𝒞) measureReal_nonneg
      _ = (∑ 𝒞 ∈ Good𝒞, μ₁.real (A 𝒞)) * q_proxy := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * q_proxy := mul_le_mul_of_nonneg_right hA_sum_real hq_proxy_nn
      _ = q_proxy := one_mul _
    calc
      (μ₁.prod μ₁).real Target
        ≤ (μ₁.prod μ₁).real (BadInit ×ˢ Set.univ) +
            (μ₁.prod μ₁).real (⋃ 𝒞 ∈ Good𝒞, A 𝒞 ×ˢ BadStep 𝒞) :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
            Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) + q_proxy := by
          linarith [h1, hBadInit_le, h2]
  calc
    (Measure.pi fun _ : Fin 2 ↦ μ₁).real
        {samps : Fin 2 → Ω₁ |
          ¬ GoodResult (srFcaResampled 𝒲 gradF n β η thresh t T 1 w₀ samps)}
      ≤ (Measure.pi fun _ : Fin 2 ↦ μ₁).real (e ⁻¹' toMeasurable (μ₁.prod μ₁) Target) :=
        measureReal_mono hFail_sub (measure_ne_top _ _)
    _ = (μ₁.prod μ₁).real (toMeasurable (μ₁.prod μ₁) Target) := by
        rw [Measure.real, Measure.real,
          hmp.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet]
    _ = (μ₁.prod μ₁).real Target := by
        rw [Measure.real, Measure.real, measure_toMeasurable]
    _ ≤ Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
          Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) + q_proxy := hTarget_le

/-- One-step non-resampled `SR-FCA` guarantee (`srFca` at `R = 1` on single-batch
`globalMeasure 𝒟 n`): controlling `nodeNetBadEvent ... N_cl s_cl` uniformly across all `m` clients
yields both pointwise `< s_cl` and `R_a`-mean `< s_cl` simultaneously for every realization of
`𝒞₀`, avoiding any union bound over `𝒞₀`. -/
theorem measureReal_not_equivOptClustering_srFca_one_le {d m C : ℕ}
    [NeZero d] [NeZero m] [NeZero C] {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {μ L D ε₁ ε₂ thresh α β η H_grad δ_init r_init δ_cl s_cl δ_node r_node : ℝ}
    {Lcoord : Fin d → ℝ} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    (hreg : IsRegularSampleLoss 𝒲 μ L Lcoord f gradF)
    (𝒟 : Fin m → Measure 𝒵) [∀ i, IsProbabilityMeasure (𝒟 i)]
    (hf_meas : ∀ i w, AEStronglyMeasurable (f w) (𝒟 i))
    (hf_int : ∀ i, ∃ w₀ ∈ 𝒲, Integrable (f w₀) (𝒟 i))
    (h𝒲 : IsBoundedClosedConvex 𝒲 D) (n : Fin m → ℕ) (hn_pos : 0 < minSampleSize n)
    (hLhat : 0 < euclidLipNorm Lcoord) {CStar : Fin m → Fin C}
    (hclust : IsClusteringStructure (nodeMinimizer f 𝒟 𝒲) CStar ε₁ ε₂)
    (hhet : ∀ w ∈ 𝒲, ∀ i : Fin m, ∀ k : Fin d,
      |coord (popGrad gradF 𝒟 i w - clusterPopGrad gradF 𝒟 CStar (CStar i) w) k| ≤ H_grad)
    (hα0 : 0 < α) (hαβ : α ≤ β) (hβ1 : β < 1 / 2)
    {t : ℕ} (ht_le : (t : ℝ) ≤ (5 / 8 : ℝ) * (minClusterSize CStar : ℝ))
    (hη0 : 0 ≤ η) (hηL : η ≤ 1 / L) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ 𝒲) (T : ℕ)
    (hδ_init : 0 < δ_init) (hr_init : 0 ≤ r_init)
    (hmargin_init : Real.sqrt d * r_init + 2 * L * δ_init <
      (μ / 2) * (min (thresh - ε₁) (ε₂ - thresh) / 2 - (1 - μ * η) ^ ((T : ℝ) / 2) * D))
    (hq_survive : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      (minClusterSize CStar : ℝ) / (16 * (m : ℝ)))
    (hq_imp : 2 * (d : ℝ) * (1 + 2 * D / δ_init) ^ d *
      Real.exp (-(minSampleSize n : ℝ) * r_init ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) ≤
      α * (t : ℝ) / (8 * (m : ℝ)))
    (hδ_cl : 0 < δ_cl) (hδ_node : 0 < δ_node) (hH : 0 ≤ H_grad)
    (hs_cl : 0 ≤ s_cl) (hr_node : 0 ≤ r_node)
    (hgap_recluster : 2 *
      (((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * r_node + 2 * L * δ_node)) +
        Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
        ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
          (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
            ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))) < ε₂)
    (hgap_merge : Real.sqrt (2 * euclidLipNorm Lcoord * ε₁ / μ) +
      ((1 - μ * η) ^ ((T : ℝ) / 2) * D +
        (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
          ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))) <
      min (thresh - ε₁) (ε₂ - thresh) / 2) :
    (globalMeasure 𝒟 n).real
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        let res := srFca 𝒲 gradF n samp β η thresh t T 1 w₀
        ¬ (EquivOptClustering res.1 CStar ∧
            ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
              ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
                (1 - μ * η) ^ ((T : ℝ) / 2) * D +
                  (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
                    ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad))))} ≤
      Real.exp (-(minClusterSize CStar : ℝ) ^ 2 / (128 * (m : ℝ))) +
        Real.exp (-α ^ 2 * (t : ℝ) ^ 2 / (32 * (m : ℝ))) +
        2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_cl) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * s_cl ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) +
        2 * (m : ℝ) * (d : ℝ) * (1 + 2 * D / δ_node) ^ d *
          Real.exp (-(minSampleSize n : ℝ) * r_node ^ 2 / (2 * euclidLipNorm Lcoord ^ 2)) := by
  classical
  have ht_min : t ≤ minClusterSize CStar := by
    exact_mod_cast ht_le.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
  have hα1 : α < 1 / 2 := hαβ.trans_lt hβ1
  have hβ0 : 0 ≤ β := hα0.le.trans hαβ
  obtain ⟨N_cl, hN_clW, _, hN_cl_cov, hN_cl_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_cl
  obtain ⟨N_node, hN_nodeW, _, hN_node_cov, hN_node_card⟩ :=
    exists_finset_isCover_of_isBoundedClosedConvex h𝒲 hδ_node
  let GoodResult : (Fin m → Option (Fin m)) × (Fin m → EuclideanSpace ℝ (Fin d)) → Prop :=
    fun res ↦ EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - clusterMinimizer f 𝒟 𝒲 CStar (CStar i)‖ ≤
          (1 - μ * η) ^ ((T : ℝ) / 2) * D +
            (2 / μ) * (Real.sqrt d * ((s_cl + 3 * β * s_cl) / (1 - 2 * β) +
              ((1 + 3 * β) / (1 - 2 * β)) * (2 * L * δ_cl + H_grad)))
  let E_init : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    {samp | ¬ IsGoodProxyClustering
      (oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)) CStar α}
  let E_cl : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    ⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N_cl s_cl
  let E_node : Set ((i : Fin m) → Fin (n i) → 𝒵) :=
    ⋃ i : Fin m, Function.eval i ⁻¹' nodeNetBadEvent gradF 𝒟 n i N_node r_node
  have hsub :
      {samp : (i : Fin m) → Fin (n i) → 𝒵 |
        ¬ GoodResult (srFca 𝒲 gradF n samp β η thresh t T 1 w₀)} ⊆ E_init ∪ (E_cl ∪ E_node) := by
    intro samp hsamp
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_preimage, not_or, not_exists, E_init,
      E_cl, E_node, Set.mem_ofPred_eq, not_not] at hnot
    rcases hnot with ⟨hgood, hcl_good, hnode_good⟩
    let 𝒞₀ := oneShotCluster thresh t (localTrainGD 𝒲 gradF n samp η T w₀)
    obtain ⟨label, hsurj, hgood_lbl⟩ := exists_label_of_isGoodProxyClustering hgood
    let R_good : Fin m → Finset (Fin m) := fun a ↦
      (clusterNodes 𝒞₀ (some a)).filter (fun i ↦ CStar i = label a)
    have hcl_net_ok : samp ∉ refineProxyBadEvent gradF 𝒟 n (activeClusters 𝒞₀) R_good
        N_cl N_node s_cl s_cl r_node := by
      rw [mem_refineProxyBadEvent_iff, not_or]
      refine ⟨?_, fun ⟨i, hi⟩ ↦ hnode_good i hi⟩
      rintro ⟨a, ha, hbad_a⟩
      rw [clusterNetBadEvent_def] at hbad_a
      rcases hbad_a with ⟨v, hvN, k, hmean⟩ | ⟨i, _, hi_bad⟩
      · have hRne : (R_good a).Nonempty := (hgood_lbl a ha).2.1
        have hR_pos : (0 : ℝ) < ((R_good a).card : ℝ) := Nat.cast_pos.mpr hRne.card_pos
        have hpt : ∀ i ∈ R_good a,
            |coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| < s_cl := fun i _ ↦ by
          by_contra hge
          exact hcl_good i ⟨v, hvN, k, le_of_not_gt hge⟩
        have hsum_lt := Finset.sum_lt_sum_of_nonempty hRne fun i hi ↦ hpt i hi
        have havg_lt :
            |(1 / ((R_good a).card : ℝ)) *
              ∑ i ∈ R_good a, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| <
              s_cl := by
          rw [abs_mul, abs_of_pos (one_div_pos.mpr hR_pos)]
          calc
            (1 / ((R_good a).card : ℝ)) *
                |∑ i ∈ R_good a, coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k|
              ≤ (1 / ((R_good a).card : ℝ)) *
                  ∑ i ∈ R_good a, |coord (empGrad gradF n samp i v - popGrad gradF 𝒟 i v) k| :=
                mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
            _ < (1 / ((R_good a).card : ℝ)) * ∑ _i ∈ R_good a, s_cl :=
                mul_lt_mul_of_pos_left hsum_lt (one_div_pos.mpr hR_pos)
            _ = s_cl := by simp only [Finset.sum_const, nsmul_eq_mul]; field_simp [hR_pos.ne']
        linarith
      · exact hcl_good i hi_bad
    have hrec := refineStep_recovers_of_notMem_refineProxyBadEvent hreg 𝒟 hf_meas hf_int h𝒲 n
      hclust hhet hsurj (fun a ha ↦ (hgood_lbl a ha).1) (fun a ha ↦ (hgood_lbl a ha).2.1)
      (fun a _ i hi ↦ (Finset.mem_filter.mp hi).2)
      (fun a ha ↦ ((hgood_lbl a ha).2.2.1).trans
        (mul_le_mul_of_nonneg_right hαβ (Nat.cast_nonneg _)))
      (fun a ha ↦ (hgood_lbl a ha).2.2.2) hβ0 hβ1 ht_min hη0 hηL hw₀ T
      hδ_cl.le hδ_node.le hH hs_cl hs_cl hr_node hN_cl_cov hN_node_cov
      hgap_recluster hgap_merge hcl_net_ok
    have hsr_eq : srFca 𝒲 gradF n samp β η thresh t T 1 w₀ =
        refineStep 𝒲 gradF n samp (localTrainGD 𝒲 gradF n samp η T w₀)
          β η thresh t T w₀ 𝒞₀ := by
      rw [srFca_def]
      rfl
    change ¬ GoodResult (srFca 𝒲 gradF n samp β η thresh t T 1 w₀) at hsamp
    rw [hsr_eq] at hsamp
    exact hsamp hrec
  have hE_init := measureReal_not_isGoodProxyClustering_oneShot_le hreg 𝒟 hf_meas hf_int h𝒲 n
    hn_pos hLhat hclust hα0 hα1 ht_le hη0 hηL hw₀ T hδ_init hr_init hmargin_init hq_survive hq_imp
  have hE_cl := measureReal_iUnion_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hLhat
    hN_clW hN_cl_card hs_cl
  have hE_node := measureReal_iUnion_nodeNetBadEvent_le hreg 𝒟 hf_meas n hn_pos hLhat
    hN_nodeW hN_node_card hr_node
  have hmono := measureReal_mono hsub (measure_ne_top (globalMeasure 𝒟 n) _)
  have hu1 := measureReal_union_le E_init (E_cl ∪ E_node) (μ := globalMeasure 𝒟 n)
  have hu2 := measureReal_union_le E_cl E_node (μ := globalMeasure 𝒟 n)
  linarith

end OneStepSRFca

end Papers.arxiv_2210_11538

end
