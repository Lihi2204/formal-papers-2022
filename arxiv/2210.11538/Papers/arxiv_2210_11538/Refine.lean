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

public import Papers.arxiv_2210_11538.Clustering

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Deterministic `RECLUSTER`, `MERGE`, and `REFINE` Fixed-Point Stability

Deterministic geometric recovery and stability guarantees for the cluster refinement subroutines
of `SR-FCA` ("An Improved Algorithm for Clustered Federated Learning", `arXiv:2210.11538v1`):

1. **`recluster_assigns_true_cluster`**: when every nonempty ground-truth cluster has an active
   proxy in `active` under `label`, cluster estimates satisfy `‖ω a - ωStar (label a)‖ ≤ δ_cluster`,
   `‖ωStar (CStar i) - wStar i‖ ≤ B`, local models satisfy `‖wLocal i - wStar i‖ ≤ δ_node`, and
   `2 * (δ_node + B + δ_cluster) < ε₂`, `RECLUSTER` assigns every client `i` to an active cluster
   whose label equals `CStar i`.
2. **`mergeClusters_recovers_of_recluster`**: when `𝒞'` assigns every client to a correctly labeled
   active cluster and `B + δ_cluster < min (thresh - ε₁) (ε₂ - thresh) / 2` with `t ≤ c_min`,
   `MERGE` outputs an `EquivOptClustering` recovering `CStar` and merged models within `δ_cluster`
   of `ωStar (CStar i)`.
3. **`refineStep_recovers_of_proxies` & `refineStep_preserves_equivOptClustering`**: combined
   one-step `REFINE` recovery from proxy clusters and fixed-point stability once
   `EquivOptClustering` is achieved.

## Main declarations

* `Papers.arxiv_2210_11538.recluster_assigns_true_cluster`,
  `Papers.arxiv_2210_11538.mergeClusters_recovers_of_recluster`,
  `Papers.arxiv_2210_11538.refineStep_recovers_of_proxies`,
  `Papers.arxiv_2210_11538.refineStep_preserves_equivOptClustering`.

## Source correspondence

* `proof.tex`: Appendix D.3 and
  Appendix D.4.

## Formalization Notes

None in the deterministic guarantees proved here; probabilistic and multi-step `REFINE()`
discrepancies are documented in `Concentration.lean`, `Errata.lean`, `ErrataMultiStep.lean`, and
`ErrataConvergenceThm.lean`.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2210_11538

section ReclusterAndMerge

/-- Deterministic `RECLUSTER()` guarantee (`lem:recluster` core): if every nonempty true cluster has
a proxy in `active` under `label`, cluster centers satisfy `‖ω a - ωStar (label a)‖ ≤ δ_cluster`,
`‖ωStar (CStar i) - wStar i‖ ≤ B`, `‖wLocal i - wStar i‖ ≤ δ_node`, and
`2 * (δ_node + B + δ_cluster) < ε₂`, then `recluster` maps every client `i` to some active cluster
whose label equals `CStar i`. -/
theorem recluster_assigns_true_cluster {d m C : ℕ} [NeZero m]
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ B δ_cluster δ_node : ℝ}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    {active : Finset (Fin m)} {label : Fin m → Fin C}
    {ω : Fin m → EuclideanSpace ℝ (Fin d)} {ωStar : Fin C → EuclideanSpace ℝ (Fin d)}
    (hsurj : ∀ c : Fin C, (clusterNodes CStar c).Nonempty → ∃ a ∈ active, label a = c)
    (hact_ne : ∀ a ∈ active, (clusterNodes CStar (label a)).Nonempty)
    (hωStar : ∀ i : Fin m, ‖ωStar (CStar i) - wStar i‖ ≤ B)
    (hω : ∀ a ∈ active, ‖ω a - ωStar (label a)‖ ≤ δ_cluster)
    (hnode : ∀ i : Fin m, ‖wLocal i - wStar i‖ ≤ δ_node)
    (hgap : 2 * (δ_node + B + δ_cluster) < ε₂) (i : Fin m) :
    ∃ a ∈ active, recluster active ω wLocal i = some a ∧ label a = CStar i := by
  obtain ⟨a₀, ha₀_act, ha₀_lbl⟩ := hsurj (CStar i) ⟨i, mem_clusterNodes_iff.mpr rfl⟩
  have hact_nonempty : active.Nonempty := ⟨a₀, ha₀_act⟩
  let a := nearestCluster active ω (wLocal i)
  have ha_mem : a ∈ active := nearestCluster_mem hact_nonempty ω (wLocal i)
  have ha_le : ‖wLocal i - ω a‖ ≤ ‖wLocal i - ω a₀‖ :=
    nearestCluster_le hact_nonempty ω (wLocal i) ha₀_act
  have hgood_dist : ‖wLocal i - ω a₀‖ ≤ δ_node + B + δ_cluster := by
    have htri : ‖wLocal i - ω a₀‖ ≤
        ‖wLocal i - wStar i‖ + ‖wStar i - ωStar (CStar i)‖ +
          ‖ωStar (label a₀) - ω a₀‖ := by
      calc
        ‖wLocal i - ω a₀‖
          = ‖(wLocal i - wStar i) + (wStar i - ωStar (CStar i)) +
              (ωStar (label a₀) - ω a₀)‖ := by
            rw [ha₀_lbl]; congr 1; abel
        _ ≤ ‖(wLocal i - wStar i) + (wStar i - ωStar (CStar i))‖ +
              ‖ωStar (label a₀) - ω a₀‖ := norm_add_le _ _
        _ ≤ ‖wLocal i - wStar i‖ + ‖wStar i - ωStar (CStar i)‖ +
              ‖ωStar (label a₀) - ω a₀‖ := by
            linarith [norm_add_le (wLocal i - wStar i) (wStar i - ωStar (CStar i))]
    have h1 := hnode i
    have h2 : ‖wStar i - ωStar (CStar i)‖ ≤ B := by rw [norm_sub_rev]; exact hωStar i
    have h3 : ‖ωStar (label a₀) - ω a₀‖ ≤ δ_cluster := by
      rw [norm_sub_rev]; exact hω a₀ ha₀_act
    linarith
  have ha_lbl : label a = CStar i := by
    by_contra hdiff
    obtain ⟨j, hj⟩ := hact_ne a ha_mem
    have hj_lbl : CStar j = label a := mem_clusterNodes_iff.mp hj
    have hij_diff : CStar i ≠ CStar j := by rw [hj_lbl]; exact Ne.symm hdiff
    have hsep : ε₂ ≤ ‖wStar i - wStar j‖ := hclust.2.2.2 i j hij_diff
    have hbad_dist : ε₂ - (δ_node + B + δ_cluster) ≤ ‖wLocal i - ω a‖ := by
      have htri : ‖wStar i - wStar j‖ ≤
          ‖wLocal i - ω a‖ + ‖wLocal i - wStar i‖ + ‖ωStar (CStar j) - wStar j‖ +
            ‖ω a - ωStar (label a)‖ := by
        calc
          ‖wStar i - wStar j‖
            = ‖(wLocal i - ω a) - (wLocal i - wStar i) +
                (ω a - ωStar (label a)) + (ωStar (CStar j) - wStar j)‖ := by
              rw [hj_lbl]; congr 1; abel
          _ ≤ ‖(wLocal i - ω a) - (wLocal i - wStar i) + (ω a - ωStar (label a))‖ +
                ‖ωStar (CStar j) - wStar j‖ := norm_add_le _ _
          _ ≤ ‖(wLocal i - ω a) - (wLocal i - wStar i)‖ + ‖ω a - ωStar (label a)‖ +
                ‖ωStar (CStar j) - wStar j‖ := by
              linarith [norm_add_le ((wLocal i - ω a) - (wLocal i - wStar i))
                (ω a - ωStar (label a))]
          _ ≤ ‖wLocal i - ω a‖ + ‖wLocal i - wStar i‖ + ‖ω a - ωStar (label a)‖ +
                ‖ωStar (CStar j) - wStar j‖ := by
              linarith [norm_sub_le (wLocal i - ω a) (wLocal i - wStar i)]
          _ = ‖wLocal i - ω a‖ + ‖wLocal i - wStar i‖ + ‖ωStar (CStar j) - wStar j‖ +
                ‖ω a - ωStar (label a)‖ := by ring
      linarith [hnode i, hωStar j, hω a ha_mem]
    linarith
  refine ⟨a, ha_mem, ?_, ha_lbl⟩
  simp only [recluster_def, hact_nonempty, ↓reduceIte]
  rfl

/-- Deterministic `MERGE()` guarantee (`lem:merge_error` core): if `𝒞'` assigns every client `i`
to an active cluster `some a` with `label a = CStar i`, every active center satisfies
`‖ω a - ωStar (label a)‖ ≤ δ_cluster` with `B + δ_cluster < min (thresh - ε₁) (ε₂ - thresh) / 2`,
and `t` is at most the size of every nonempty true cluster, then `(mergeClusters 𝒞' ω thresh t).1`
recovers `CStar` (`EquivOptClustering`) and its merged models satisfy
`‖ω_out r - ωStar (CStar i)‖ ≤ δ_cluster`. -/
theorem mergeClusters_recovers_of_recluster {d m C : ℕ}
    {wStar : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh B δ_cluster : ℝ} {t : ℕ}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (hB : 0 ≤ B)
    {𝒞' : Fin m → Option (Fin m)} {label : Fin m → Fin C}
    {ω : Fin m → EuclideanSpace ℝ (Fin d)} {ωStar : Fin C → EuclideanSpace ℝ (Fin d)}
    (h𝒞' : ∀ i : Fin m, ∃ a : Fin m, 𝒞' i = some a ∧ label a = CStar i)
    (hωStar : ∀ i : Fin m, ‖ωStar (CStar i) - wStar i‖ ≤ B)
    (hω : ∀ a ∈ activeClusters 𝒞', ‖ω a - ωStar (label a)‖ ≤ δ_cluster)
    (ht_size : ∀ c : Fin C, (clusterNodes CStar c).Nonempty → t ≤ (clusterNodes CStar c).card)
    (hgap : B + δ_cluster < min (thresh - ε₁) (ε₂ - thresh) / 2) :
    let res := mergeClusters 𝒞' ω thresh t
    EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - ωStar (CStar i)‖ ≤ δ_cluster := by
  let active := activeClusters 𝒞'
  let adj : active → active → Prop :=
    fun u v ↦ thresholdAdj thresh (fun x : active ↦ ω x.1) u v
  let P := @optCorrCluster active _ _ adj (Classical.decRel _)
  let groupOf : active → Finset (Fin m) :=
    fun u ↦ (Finset.univ.filter (fun v : active ↦ P v = P u)).image Subtype.val
  let mergedClients : active → Finset (Fin m) :=
    fun u ↦ (groupOf u).biUnion (fun c ↦ clusterNodes 𝒞' (some c))
  let repOf : active → Fin m :=
    fun u ↦ (groupOf u).min' ⟨u.1, Finset.mem_image.mpr ⟨u, by simp, rfl⟩⟩
  have hact_client : ∀ u : active, ∃ i : Fin m, 𝒞' i = some u.1 ∧ label u.1 = CStar i := by
    intro u
    obtain ⟨i, hi⟩ := mem_activeClusters_iff.mp u.2
    obtain ⟨a, ha, hla⟩ := h𝒞' i
    rw [hi] at ha
    cases Option.some.inj ha
    exact ⟨i, hi, hla⟩
  have hmatch : ∀ u v : active, u ≠ v → (label u.1 = label v.1 ↔ adj u v) := by
    intro u v huv
    constructor
    · intro hsame
      refine ⟨huv, ?_⟩
      have htri : ‖ω u.1 - ω v.1‖ ≤
          ‖ω u.1 - ωStar (label u.1)‖ + ‖ωStar (label v.1) - ω v.1‖ := by
        calc
          ‖ω u.1 - ω v.1‖ = ‖(ω u.1 - ωStar (label u.1)) + (ωStar (label v.1) - ω v.1)‖ := by
            rw [hsame]; congr 1; abel
          _ ≤ ‖ω u.1 - ωStar (label u.1)‖ + ‖ωStar (label v.1) - ω v.1‖ := norm_add_le _ _
      have hu := hω u.1 u.2
      have hv : ‖ωStar (label v.1) - ω v.1‖ ≤ δ_cluster := by rw [norm_sub_rev]; exact hω v.1 v.2
      have hmin1 : min (thresh - ε₁) (ε₂ - thresh) / 2 ≤ (thresh - ε₁) / 2 :=
        div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
      have hε1 : 0 ≤ ε₁ := hclust.1
      linarith
    · intro hadj
      by_contra hdiff
      obtain ⟨i, _, hi_lbl⟩ := hact_client u
      obtain ⟨j, _, hj_lbl⟩ := hact_client v
      have hij_diff : CStar i ≠ CStar j := by rw [← hi_lbl, ← hj_lbl]; exact hdiff
      have hsep : ε₂ ≤ ‖wStar i - wStar j‖ := hclust.2.2.2 i j hij_diff
      have htri : ‖wStar i - wStar j‖ ≤
          ‖ω u.1 - ω v.1‖ + ‖ω u.1 - ωStar (label u.1)‖ + ‖ωStar (CStar i) - wStar i‖ +
            ‖ω v.1 - ωStar (label v.1)‖ + ‖ωStar (CStar j) - wStar j‖ := by
        calc
          ‖wStar i - wStar j‖
            = ‖(ω u.1 - ω v.1) - (ω u.1 - ωStar (label u.1)) - (ωStar (CStar i) - wStar i) +
                (ω v.1 - ωStar (label v.1)) + (ωStar (CStar j) - wStar j)‖ := by
              rw [hi_lbl, hj_lbl]; congr 1; abel
          _ ≤ ‖(ω u.1 - ω v.1) - (ω u.1 - ωStar (label u.1)) - (ωStar (CStar i) - wStar i) +
                (ω v.1 - ωStar (label v.1))‖ + ‖ωStar (CStar j) - wStar j‖ := norm_add_le _ _
          _ ≤ ‖(ω u.1 - ω v.1) - (ω u.1 - ωStar (label u.1)) - (ωStar (CStar i) - wStar i)‖ +
                ‖ω v.1 - ωStar (label v.1)‖ + ‖ωStar (CStar j) - wStar j‖ := by
              linarith [norm_add_le
                ((ω u.1 - ω v.1) - (ω u.1 - ωStar (label u.1)) - (ωStar (CStar i) - wStar i))
                (ω v.1 - ωStar (label v.1))]
          _ ≤ ‖(ω u.1 - ω v.1) - (ω u.1 - ωStar (label u.1))‖ +
                ‖ωStar (CStar i) - wStar i‖ + ‖ω v.1 - ωStar (label v.1)‖ +
                ‖ωStar (CStar j) - wStar j‖ := by
              linarith [norm_sub_le ((ω u.1 - ω v.1) - (ω u.1 - ωStar (label u.1)))
                (ωStar (CStar i) - wStar i)]
          _ ≤ ‖ω u.1 - ω v.1‖ + ‖ω u.1 - ωStar (label u.1)‖ + ‖ωStar (CStar i) - wStar i‖ +
                ‖ω v.1 - ωStar (label v.1)‖ + ‖ωStar (CStar j) - wStar j‖ := by
              linarith [norm_sub_le (ω u.1 - ω v.1) (ω u.1 - ωStar (label u.1))]
      have hmin2 : min (thresh - ε₁) (ε₂ - thresh) / 2 ≤ (ε₂ - thresh) / 2 :=
        div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
      have hadj_norm : ‖ω u.1 - ω v.1‖ ≤ thresh := hadj.2
      linarith [hω u.1 u.2, hω v.1 v.2, hωStar i, hωStar j]
  have hP := (@optCorrCluster_eq_of_zero_cost active (Fin C) _ _ adj (Classical.decRel _)
    (fun u : active ↦ label u.1) hmatch).1
  have hgroup : ∀ u : active, groupOf u = active.filter (fun c ↦ label c = label u.1) := by
    intro u
    ext c
    simp only [groupOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (hP v u).mp hv⟩
    · rintro ⟨hc, hlbl⟩
      exact ⟨⟨c, hc⟩, (hP ⟨c, hc⟩ u).mpr hlbl, rfl⟩
  have hmerged : ∀ u : active, mergedClients u = clusterNodes CStar (label u.1) := by
    intro u
    ext i
    simp only [mergedClients, Finset.mem_biUnion, mem_clusterNodes_iff]
    constructor
    · rintro ⟨c, hc, hic⟩
      rw [hgroup u] at hc
      have hc_lbl := (Finset.mem_filter.mp hc).2
      obtain ⟨a, ha, hla⟩ := h𝒞' i
      rw [hic] at ha
      cases Option.some.inj ha
      exact hla.symm.trans hc_lbl
    · intro hi_lbl
      obtain ⟨a, ha, hla⟩ := h𝒞' i
      have ha_act : a ∈ active := mem_activeClusters_iff.mpr ⟨i, ha⟩
      refine ⟨a, ?_, ha⟩
      rw [hgroup u]
      exact Finset.mem_filter.mpr ⟨ha_act, hla.trans hi_lbl⟩
  have hrep_iff : ∀ u v : active, repOf u = repOf v ↔ label u.1 = label v.1 := by
    intro u v
    constructor
    · intro hrep
      have hru : repOf u ∈ groupOf u := Finset.min'_mem _ _
      have hrv : repOf v ∈ groupOf v := Finset.min'_mem _ _
      rw [hrep] at hru
      rw [hgroup u] at hru
      have h1 : label (repOf v) = label u.1 := (Finset.mem_filter.mp hru).2
      rw [hgroup v] at hrv
      have h2 : label (repOf v) = label v.1 := (Finset.mem_filter.mp hrv).2
      exact h1.symm.trans h2
    · intro hsame
      have hg : groupOf u = groupOf v := by simp only [hgroup, hsame]
      dsimp only [repOf]
      simp_rw [hg]
  have hres : ∀ i : Fin m, ∃ u : active,
      (mergeClusters 𝒞' ω thresh t).1 i = some (repOf u) ∧ label u.1 = CStar i := by
    intro i
    obtain ⟨a, ha, hla⟩ := h𝒞' i
    have ha_act : a ∈ active := mem_activeClusters_iff.mpr ⟨i, ha⟩
    let u : active := ⟨a, ha_act⟩
    have hcard : t ≤ (mergedClients u).card := by
      rw [hmerged u, hla]
      exact ht_size (CStar i) ⟨i, mem_clusterNodes_iff.mpr rfl⟩
    refine ⟨u, ?_, hla⟩
    change (match 𝒞' i with
      | none => none
      | some c =>
        if hc : c ∈ active then
          if t ≤ (mergedClients ⟨c, hc⟩).card then some (repOf ⟨c, hc⟩) else none
        else none) = some (repOf u)
    rw [ha]
    dsimp only
    split_ifs
    rfl
  refine ⟨⟨fun i ↦ ?_, fun i j ↦ ?_⟩, fun i ↦ ?_⟩
  · obtain ⟨u, hu, _⟩ := hres i
    rw [hu]
    exact Option.some_ne_none _
  · obtain ⟨u, hu, hlu⟩ := hres i
    obtain ⟨v, hv, hlv⟩ := hres j
    rw [hu, hv, Option.some.injEq, hrep_iff u v, hlu, hlv]
  · obtain ⟨u, hu, hlu⟩ := hres i
    refine ⟨repOf u, hu, ?_⟩
    change ‖(if h : ∃ v : active, repOf v = repOf u then
        let G := groupOf (Classical.choose h)
        (1 / (G.card : ℝ)) • ∑ c ∈ G, ω c
      else 0) - ωStar (CStar i)‖ ≤ δ_cluster
    split_ifs with hex
    swap
    · exact absurd ⟨u, rfl⟩ hex
    let v₀ : active := Classical.choose hex
    have hv₀_spec : repOf v₀ = repOf u := Classical.choose_spec hex
    have hv₀_lbl : label v₀.1 = CStar i := by
      rw [← hlu]
      exact (hrep_iff v₀ u).mp hv₀_spec
    let G := groupOf v₀
    have hG_ne : G.Nonempty := ⟨v₀.1, Finset.mem_image.mpr ⟨v₀, by simp, rfl⟩⟩
    have hG_pos : (0 : ℝ) < (G.card : ℝ) := Nat.cast_pos.mpr hG_ne.card_pos
    have hG_sub : ∀ c ∈ G, ‖ω c - ωStar (CStar i)‖ ≤ δ_cluster := by
      intro c hc
      dsimp only [G] at hc
      rw [hgroup v₀] at hc
      rcases Finset.mem_filter.mp hc with ⟨hc_act, hc_lbl⟩
      rw [← hv₀_lbl, ← hc_lbl]
      exact hω c hc_act
    have hsub_eq : (1 / (G.card : ℝ)) • ∑ c ∈ G, ω c - ωStar (CStar i) =
        (1 / (G.card : ℝ)) • ∑ c ∈ G, (ω c - ωStar (CStar i)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ G.card (ωStar (CStar i)), smul_smul, one_div,
        inv_mul_cancel₀ hG_pos.ne', one_smul]
    change ‖(1 / (G.card : ℝ)) • ∑ c ∈ G, ω c - ωStar (CStar i)‖ ≤ δ_cluster
    rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc
      (1 / (G.card : ℝ)) * ‖∑ c ∈ G, (ω c - ωStar (CStar i))‖
        ≤ (1 / (G.card : ℝ)) * ∑ c ∈ G, ‖ω c - ωStar (CStar i)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1 / (G.card : ℝ)) * ∑ _c ∈ G, δ_cluster :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hG_sub) (by positivity)
      _ = (1 / (G.card : ℝ)) * ((G.card : ℝ) * δ_cluster) := by simp
      _ = δ_cluster := by field_simp [hG_pos.ne']

/-- Combined one-step deterministic `refineStep` guarantee: if `𝒞` supplies a labeled proxy
cluster for every nonempty ground-truth cluster, `trimmedMeanGD` approximates every active
cluster's `ωStar (label a)` within `δ_cluster`, `wLocal` approximates `wStar` within `δ_node`, and
the separation margins hold, then `refineStep` outputs an `EquivOptClustering` recovering `CStar`
and cluster models within `δ_cluster` of `ωStar (CStar i)`. -/
theorem refineStep_recovers_of_proxies {d m C : ℕ} [NeZero m]
    {𝒵 : Type*} {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {n : Fin m → ℕ} {samp : (i : Fin m) → Fin (n i) → 𝒵}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh β η B δ_cluster δ_node : ℝ} {t T : ℕ}
    {w₀ : EuclideanSpace ℝ (Fin d)}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (hB : 0 ≤ B)
    {𝒞 : Fin m → Option (Fin m)} {label : Fin m → Fin C}
    {ωStar : Fin C → EuclideanSpace ℝ (Fin d)}
    (hsurj : ∀ c : Fin C, (clusterNodes CStar c).Nonempty →
      ∃ a ∈ activeClusters 𝒞, label a = c)
    (hact_ne : ∀ a ∈ activeClusters 𝒞, (clusterNodes CStar (label a)).Nonempty)
    (hωStar : ∀ i : Fin m, ‖ωStar (CStar i) - wStar i‖ ≤ B)
    (hω : ∀ a ∈ activeClusters 𝒞,
      ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes 𝒞 (some a)) - ωStar (label a)‖ ≤
        δ_cluster)
    (hnode : ∀ i : Fin m, ‖wLocal i - wStar i‖ ≤ δ_node)
    (ht_size : ∀ c : Fin C, (clusterNodes CStar c).Nonempty → t ≤ (clusterNodes CStar c).card)
    (hgap_recluster : 2 * (δ_node + B + δ_cluster) < ε₂)
    (hgap_merge : B + δ_cluster < min (thresh - ε₁) (ε₂ - thresh) / 2) :
    let res := refineStep 𝒲 gradF n samp wLocal β η thresh t T w₀ 𝒞
    EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - ωStar (CStar i)‖ ≤ δ_cluster := by
  classical
  let active := activeClusters 𝒞
  let ω : Fin m → EuclideanSpace ℝ (Fin d) :=
    fun c ↦ trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes 𝒞 (some c))
  let 𝒞' := recluster active ω wLocal
  have hrecl : ∀ i : Fin m, ∃ a : Fin m, 𝒞' i = some a ∧ label a = CStar i := by
    intro i
    obtain ⟨a, _, ha_eq, ha_lbl⟩ := recluster_assigns_true_cluster hclust hsurj hact_ne
      hωStar hω hnode hgap_recluster i
    exact ⟨a, ha_eq, ha_lbl⟩
  have hω' : ∀ a ∈ activeClusters 𝒞', ‖ω a - ωStar (label a)‖ ≤ δ_cluster := by
    intro a ha
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    obtain ⟨a', _, ha'_eq, _⟩ := recluster_assigns_true_cluster hclust hsurj hact_ne
      hωStar hω hnode hgap_recluster i
    change 𝒞' i = some a' at ha'_eq
    rw [hi] at ha'_eq
    have ha_eq : a' = a := (Option.some.inj ha'_eq).symm
    subst ha_eq
    exact hω a' ‹a' ∈ active›
  have hmerge := mergeClusters_recovers_of_recluster hclust hB hrecl hωStar hω' ht_size hgap_merge
  rw [refineStep_def]
  exact hmerge

/-- Fixed-point stability of `refineStep`: once `EquivOptClustering 𝒞 CStar` already holds, any
subsequent `refineStep` whose `trimmedMeanGD` estimates on the true clusters `clusterNodes CStar c`
and `wLocal` satisfy the separation margins preserves `EquivOptClustering`. -/
theorem refineStep_preserves_equivOptClustering {d m C : ℕ} [NeZero m]
    {𝒵 : Type*} {𝒲 : Set (EuclideanSpace ℝ (Fin d))}
    {gradF : EuclideanSpace ℝ (Fin d) → 𝒵 → EuclideanSpace ℝ (Fin d)}
    {n : Fin m → ℕ} {samp : (i : Fin m) → Fin (n i) → 𝒵}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh β η B δ_cluster δ_node : ℝ} {t T : ℕ}
    {w₀ : EuclideanSpace ℝ (Fin d)}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (hB : 0 ≤ B)
    {𝒞 : Fin m → Option (Fin m)} (h𝒞 : EquivOptClustering 𝒞 CStar)
    {ωStar : Fin C → EuclideanSpace ℝ (Fin d)}
    (hωStar : ∀ i : Fin m, ‖ωStar (CStar i) - wStar i‖ ≤ B)
    (hω : ∀ c : Fin C, (clusterNodes CStar c).Nonempty →
      ‖trimmedMeanGD 𝒲 gradF n samp β η T w₀ (clusterNodes CStar c) - ωStar c‖ ≤ δ_cluster)
    (hnode : ∀ i : Fin m, ‖wLocal i - wStar i‖ ≤ δ_node)
    (ht_size : ∀ c : Fin C, (clusterNodes CStar c).Nonempty → t ≤ (clusterNodes CStar c).card)
    (hgap_recluster : 2 * (δ_node + B + δ_cluster) < ε₂)
    (hgap_merge : B + δ_cluster < min (thresh - ε₁) (ε₂ - thresh) / 2) :
    let res := refineStep 𝒲 gradF n samp wLocal β η thresh t T w₀ 𝒞
    EquivOptClustering res.1 CStar ∧
      ∀ i : Fin m, ∃ rep : Fin m, res.1 i = some rep ∧
        ‖res.2 rep - ωStar (CStar i)‖ ≤ δ_cluster := by
  classical
  have h𝒞_some : ∀ i : Fin m, ∃ a : Fin m, 𝒞 i = some a := fun i ↦
    Option.ne_none_iff_exists'.mp (h𝒞.1 i)
  let label : Fin m → Fin C := fun a ↦
    if h : ∃ i : Fin m, 𝒞 i = some a then CStar h.choose else CStar ⟨0, NeZero.pos m⟩
  have hlabel_eq : ∀ {i a : Fin m}, 𝒞 i = some a → label a = CStar i := by
    intro i a hi
    have hex : ∃ j : Fin m, 𝒞 j = some a := ⟨i, hi⟩
    simp only [label, hex, ↓reduceDIte]
    have hchoose := hex.choose_spec
    exact (h𝒞.2 hex.choose i).mp (hchoose.trans hi.symm)
  have hnodes_eq : ∀ a ∈ activeClusters 𝒞,
      clusterNodes 𝒞 (some a) = clusterNodes CStar (label a) := by
    intro a ha
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    ext j
    simp only [mem_clusterNodes_iff, hlabel_eq hi, ← hi]
    exact h𝒞.2 j i
  refine refineStep_recovers_of_proxies hclust hB (label := label) ?_ ?_ hωStar ?_ hnode ht_size
    hgap_recluster hgap_merge
  · intro c ⟨i, hi⟩
    obtain ⟨a, ha⟩ := h𝒞_some i
    refine ⟨a, mem_activeClusters_iff.mpr ⟨i, ha⟩, ?_⟩
    rw [hlabel_eq ha]
    exact mem_clusterNodes_iff.mp hi
  · intro a ha
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    refine ⟨i, mem_clusterNodes_iff.mpr ?_⟩
    exact (hlabel_eq hi).symm
  · intro a ha
    rw [hnodes_eq a ha]
    refine hω (label a) ?_
    rcases mem_activeClusters_iff.mp ha with ⟨i, hi⟩
    exact ⟨i, mem_clusterNodes_iff.mpr (hlabel_eq hi).symm⟩

end ReclusterAndMerge

end Papers.arxiv_2210_11538

end
