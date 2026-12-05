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

public import Papers.arxiv_2210_11538.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Deterministic Correlation Clustering and `ONE_SHOT` Guarantees

Deterministic combinatorial and geometric guarantees for correlation clustering and the
`ONE_SHOT` subroutine of `SR-FCA` ("An Improved Algorithm for Clustered Federated Learning",
`arXiv:2210.11538v1`):

1. **Optimal correlation clustering & zero-cost exact recovery**: existence and optimality of
   `optCorrCluster`, zero-cost equivalence `corrClusterCost_eq_zero_iff`, and exact recovery
   `optCorrCluster_eq_of_zero_cost`.
2. **`ONE_SHOT` exact recovery & deterministic robustness**: exact recovery
   `oneShotCluster_equivOptClustering` when local estimates are within `Δ_λ / 2`, plus
   cost-swap combinatorial lemmas showing that when the set of bad clients `Bad` satisfies
   `8 * |Bad| < S_c` and `t + 3 * |Bad| ≤ S_c` then `oneShotCluster` preserves cluster label
   `c`, and when `4 * |Bad| < α * t` (`0 < α < 1/2`) then every surviving cluster in
   `oneShotCluster` has a strict-majority cluster label and strictly `< α` fraction of impurities.

## Main declarations

* `Papers.arxiv_2210_11538.optCorrCluster_spec`,
  `Papers.arxiv_2210_11538.corrClusterCost_eq_zero_iff`,
  `Papers.arxiv_2210_11538.optCorrCluster_eq_of_zero_cost`.
* `Papers.arxiv_2210_11538.oneShotCluster_clusterNodes_eq`,
  `Papers.arxiv_2210_11538.oneShotCluster_card_ge_of_mem_activeClusters`,
  `Papers.arxiv_2210_11538.oneShotCluster_equivOptClustering`,
  `Papers.arxiv_2210_11538.exists_isClusterLabel_oneShotCluster_of_bad_lt`,
  `Papers.arxiv_2210_11538.impurity_lt_of_oneShotCluster_of_bad_lt`.

## Source correspondence

* `proof.tex`: Appendix C and
  Appendix D.2.

## Formalization Notes

None in the deterministic bounds proved here; probabilistic concentration bounds and statement
discrepancies appear in `Concentration.lean`, `InitProb.lean`, `Errata.lean`, and
`ErrataMultiStep.lean`.
-/

@[expose] public section

noncomputable section

open Finset

namespace Papers.arxiv_2210_11538

/-! ### 1. Optimal Correlation Clustering and Zero-Cost Exact Recovery -/

section CorrelationClustering

/-- Optimal correlation clustering always exists on any finite vertex type `V`. -/
theorem exists_isOptimalCorrClustering {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    ∃ P : V → V, IsOptimalCorrClustering adj P := by
  classical
  have hne : (Finset.univ : Finset (V → V)).Nonempty := ⟨id, Finset.mem_univ _⟩
  obtain ⟨P, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (V → V))
    (corrClusterCost adj) hne
  exact ⟨P, fun Q ↦ hmin Q (Finset.mem_univ Q)⟩

/-- `optCorrCluster adj` minimizes `corrClusterCost adj`. -/
theorem optCorrCluster_spec {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] :
    IsOptimalCorrClustering adj (optCorrCluster adj) := by
  rw [optCorrCluster_def]
  exact Classical.epsilon_spec (exists_isOptimalCorrClustering adj)

/-- Characterization of zero disagreement cost for correlation clustering. -/
theorem corrClusterCost_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (P : V → V) :
    corrClusterCost adj P = 0 ↔ ∀ u v : V, u ≠ v → (P u = P v ↔ adj u v) := by
  rw [corrClusterCost_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h u v huv
    have hp := h (Finset.mem_univ (u, v))
    simp only [not_and] at hp
    have hneg := hp huv
    tauto
  · intro h ⟨u, v⟩ _
    simp only [not_and]
    intro huv
    have heq := h u v huv
    tauto

/-- Any clustering `Q : V → α` matching `adj` off the diagonal induces a `V → V` representative
partition with zero correlation clustering cost. -/
theorem exists_corrClusterCost_eq_zero {V α : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] {Q : V → α}
    (hQ : ∀ u v : V, u ≠ v → (Q u = Q v ↔ adj u v)) :
    ∃ P : V → V, corrClusterCost adj P = 0 ∧ ∀ u v : V, P u = P v ↔ Q u = Q v := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNE
  · exact ⟨id, (corrClusterCost_eq_zero_iff adj id).mpr fun u ↦ hEmpty.elim u,
      fun u ↦ hEmpty.elim u⟩
  · let P : V → V := fun u ↦ Classical.epsilon (fun x : V ↦ Q x = Q u)
    have hQP : ∀ u : V, Q (P u) = Q u := fun u ↦
      Classical.epsilon_spec (p := fun x : V ↦ Q x = Q u) ⟨u, rfl⟩
    have hPQ : ∀ u v : V, P u = P v ↔ Q u = Q v := by
      intro u v
      constructor
      · intro h
        rw [← hQP u, ← hQP v, h]
      · intro h
        have hpred : (fun x : V ↦ Q x = Q u) = (fun x : V ↦ Q x = Q v) := by
          ext x
          simp [h]
        dsimp only [P]
        rw [hpred]
    refine ⟨P, (corrClusterCost_eq_zero_iff adj P).mpr fun u v huv ↦ ?_, hPQ⟩
    exact (hPQ u v).trans (hQ u v huv)

/-- Whenever `Q` agrees with `adj` on distinct pairs, `optCorrCluster adj` attains zero cost and
induces the exact same equivalence relation on `V` as `Q`. -/
theorem optCorrCluster_eq_of_zero_cost {V α : Type*} [Fintype V] [DecidableEq V]
    {adj : V → V → Prop} [DecidableRel adj] {Q : V → α}
    (hQ : ∀ u v : V, u ≠ v → (Q u = Q v ↔ adj u v)) :
    (∀ u v : V, optCorrCluster adj u = optCorrCluster adj v ↔ Q u = Q v) ∧
      corrClusterCost adj (optCorrCluster adj) = 0 := by
  obtain ⟨P, hP0, _⟩ := exists_corrClusterCost_eq_zero hQ
  have hle : corrClusterCost adj (optCorrCluster adj) ≤ corrClusterCost adj P :=
    optCorrCluster_spec adj P
  have hzero : corrClusterCost adj (optCorrCluster adj) = 0 := by omega
  have hiff := (corrClusterCost_eq_zero_iff adj (optCorrCluster adj)).mp hzero
  refine ⟨fun u v ↦ ?_, hzero⟩
  rcases eq_or_ne u v with rfl | huv
  · simp
  · exact (hiff u v huv).trans (hQ u v huv).symm

private lemma corrClusterCost_filter_le_of_eq_on {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] {P Q : V → V}
    (hopt : IsOptimalCorrClustering adj P) (Keep : V × V → Prop) [DecidablePred Keep]
    (hkeep : ∀ p : V × V, Keep p → (P p.1 = P p.2 ↔ Q p.1 = Q p.2)) :
    (Finset.univ.filter fun p : V × V ↦
        ¬ Keep p ∧ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ adj p.1 p.2)).card ≤
      (Finset.univ.filter fun p : V × V ↦
        ¬ Keep p ∧ p.1 ≠ p.2 ∧ ((Q p.1 = Q p.2) ↔ ¬ adj p.1 p.2)).card := by
  classical
  have hsplit : ∀ R : V → V, corrClusterCost adj R =
      (Finset.univ.filter fun p : V × V ↦
          Keep p ∧ p.1 ≠ p.2 ∧ ((R p.1 = R p.2) ↔ ¬ adj p.1 p.2)).card +
        (Finset.univ.filter fun p : V × V ↦
          ¬ Keep p ∧ p.1 ≠ p.2 ∧ ((R p.1 = R p.2) ↔ ¬ adj p.1 p.2)).card := by
    intro R
    rw [corrClusterCost_def,
      ← Finset.card_filter_add_card_filter_not
        (s := Finset.univ.filter fun p : V × V ↦ p.1 ≠ p.2 ∧ ((R p.1 = R p.2) ↔ ¬ adj p.1 p.2))
        Keep]
    congr 1 <;> refine congrArg Finset.card (Finset.ext fun p ↦ ?_) <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] <;> tauto
  have hkeep_eq :
      (Finset.univ.filter fun p : V × V ↦
          Keep p ∧ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ adj p.1 p.2)).card =
        (Finset.univ.filter fun p : V × V ↦
          Keep p ∧ p.1 ≠ p.2 ∧ ((Q p.1 = Q p.2) ↔ ¬ adj p.1 p.2)).card := by
    refine congrArg Finset.card (Finset.ext fun p ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨hk, hne, hiff⟩ <;> refine ⟨hk, hne, ?_⟩
    · exact (hkeep p hk).symm.trans hiff
    · exact (hkeep p hk).trans hiff
  have hcost : corrClusterCost adj P ≤ corrClusterCost adj Q := hopt Q
  rw [hsplit P, hsplit Q, hkeep_eq] at hcost
  omega

end CorrelationClustering

/-! ### 2. `ONE_SHOT` Exact Recovery and Deterministic Robustness Bounds -/

section OneShotClustering

/-- On any active cluster `a` surviving `t ≤ |clusterNodes P a|`, `clusterNodes (oneShotCluster)`
equals `clusterNodes P a`. -/
theorem oneShotCluster_clusterNodes_eq {d m : ℕ} (thresh : ℝ) (t : ℕ)
    (wLocal : Fin m → EuclideanSpace ℝ (Fin d)) {a : Fin m}
    (ha : t ≤ (clusterNodes
      (@optCorrCluster (Fin m) _ _ (thresholdAdj thresh wLocal) (Classical.decRel _)) a).card) :
    clusterNodes (oneShotCluster thresh t wLocal) (some a) =
      clusterNodes
        (@optCorrCluster (Fin m) _ _ (thresholdAdj thresh wLocal) (Classical.decRel _)) a := by
  ext i
  rw [mem_clusterNodes_iff, mem_clusterNodes_iff, oneShotCluster_def]
  dsimp only
  constructor
  · intro hi
    split_ifs at hi with ht
    exact Option.some.inj hi
  · intro hia
    rw [hia]
    simp [ha]

/-- Every active cluster `c ∈ activeClusters (oneShotCluster thresh t wLocal)` has size at least
`t`. -/
theorem oneShotCluster_card_ge_of_mem_activeClusters {d m : ℕ} {thresh : ℝ} {t : ℕ}
    {wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {c : Fin m}
    (hc : c ∈ activeClusters (oneShotCluster thresh t wLocal)) :
    t ≤ (clusterNodes (oneShotCluster thresh t wLocal) (some c)).card := by
  rcases mem_activeClusters_iff.mp hc with ⟨i, hi⟩
  rw [oneShotCluster_def] at hi
  dsimp only at hi
  split_ifs at hi with ht
  have hEq : @optCorrCluster (Fin m) _ _ (thresholdAdj thresh wLocal) (Classical.decRel _) i = c :=
    Option.some.inj hi
  rw [hEq] at ht
  rwa [oneShotCluster_clusterNodes_eq thresh t wLocal ht]

private lemma thresholdAdj_good_same {d m C : ℕ}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh : ℝ} (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    {i j : Fin m} (hij : i ≠ j) (hsame : CStar i = CStar j)
    (hi : ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2)
    (hj : ‖wLocal j - wStar j‖ < min (thresh - ε₁) (ε₂ - thresh) / 2) :
    thresholdAdj thresh wLocal i j := by
  refine ⟨hij, ?_⟩
  have hws : ‖wStar i - wStar j‖ ≤ ε₁ := hclust.2.2.1 i j hsame
  have htri : ‖wLocal i - wLocal j‖ ≤
      ‖wLocal i - wStar i‖ + ‖wStar i - wStar j‖ + ‖wLocal j - wStar j‖ := by
    calc
      ‖wLocal i - wLocal j‖
        = ‖(wLocal i - wStar i) + (wStar i - wStar j) - (wLocal j - wStar j)‖ := by
          congr 1; abel
      _ ≤ ‖(wLocal i - wStar i) + (wStar i - wStar j)‖ + ‖wLocal j - wStar j‖ :=
          norm_sub_le _ _
      _ ≤ ‖wLocal i - wStar i‖ + ‖wStar i - wStar j‖ + ‖wLocal j - wStar j‖ := by
          linarith [norm_add_le (wLocal i - wStar i) (wStar i - wStar j)]
  have hmin1 : min (thresh - ε₁) (ε₂ - thresh) / 2 ≤ (thresh - ε₁) / 2 :=
    div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
  linarith

private lemma not_thresholdAdj_good_diff {d m C : ℕ}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh : ℝ} (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    {i j : Fin m} (hdiff : CStar i ≠ CStar j)
    (hi : ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2)
    (hj : ‖wLocal j - wStar j‖ < min (thresh - ε₁) (ε₂ - thresh) / 2) :
    ¬ thresholdAdj thresh wLocal i j := by
  intro hadj
  have hws : ε₂ ≤ ‖wStar i - wStar j‖ := hclust.2.2.2 i j hdiff
  have htri : ‖wStar i - wStar j‖ ≤
      ‖wLocal i - wLocal j‖ + ‖wLocal i - wStar i‖ + ‖wLocal j - wStar j‖ := by
    calc
      ‖wStar i - wStar j‖
        = ‖(wLocal i - wLocal j) - (wLocal i - wStar i) + (wLocal j - wStar j)‖ := by
          congr 1; abel
      _ ≤ ‖(wLocal i - wLocal j) - (wLocal i - wStar i)‖ + ‖wLocal j - wStar j‖ :=
          norm_add_le _ _
      _ ≤ ‖wLocal i - wLocal j‖ + ‖wLocal i - wStar i‖ + ‖wLocal j - wStar j‖ := by
          linarith [norm_sub_le (wLocal i - wLocal j) (wLocal i - wStar i)]
  have hmin2 : min (thresh - ε₁) (ε₂ - thresh) / 2 ≤ (ε₂ - thresh) / 2 :=
    div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
  have hadj_norm : ‖wLocal i - wLocal j‖ ≤ thresh := hadj.2
  linarith

/-- Exact recovery by `oneShotCluster`: when every client's local model is within
`min (thresh - ε₁) (ε₂ - thresh) / 2` of `wStar i` and `t` is at most the size of every nonempty
ground-truth cluster, `oneShotCluster` recovers `CStar` exactly. -/
theorem oneShotCluster_equivOptClustering_of_close {d m C : ℕ}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh : ℝ} {t : ℕ}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (ht_size : ∀ c : Fin C, (clusterNodes CStar c).Nonempty → t ≤ (clusterNodes CStar c).card)
    (hclose : ∀ i : Fin m, ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2) :
    EquivOptClustering (oneShotCluster thresh t wLocal) CStar := by
  let adj : Fin m → Fin m → Prop := thresholdAdj thresh wLocal
  have hmatch : ∀ i j : Fin m, i ≠ j → (CStar i = CStar j ↔ adj i j) := by
    intro i j hij
    constructor
    · intro hsame
      exact thresholdAdj_good_same hclust hij hsame (hclose i) (hclose j)
    · intro hadj
      by_contra hdiff
      exact not_thresholdAdj_good_diff hclust hdiff (hclose i) (hclose j) hadj
  have hP := (@optCorrCluster_eq_of_zero_cost (Fin m) (Fin C) _ _ adj (Classical.decRel _)
    CStar hmatch).1
  have hnodes : ∀ i : Fin m,
      clusterNodes (@optCorrCluster (Fin m) _ _ adj (Classical.decRel _))
        (@optCorrCluster (Fin m) _ _ adj (Classical.decRel _) i) =
          clusterNodes CStar (CStar i) := by
    intro i
    ext j
    simp only [mem_clusterNodes_iff]
    exact hP j i
  have hsome : ∀ i : Fin m, oneShotCluster thresh t wLocal i =
      some (@optCorrCluster (Fin m) _ _ adj (Classical.decRel _) i) := by
    intro i
    rw [oneShotCluster_def]
    dsimp only
    have hcard : t ≤ (clusterNodes CStar (CStar i)).card :=
      ht_size (CStar i) ⟨i, mem_clusterNodes_iff.mpr rfl⟩
    have hcard' : t ≤ (clusterNodes
        (@optCorrCluster (Fin m) _ _ (thresholdAdj thresh wLocal) (Classical.decRel _))
        (@optCorrCluster (Fin m) _ _ (thresholdAdj thresh wLocal)
          (Classical.decRel _) i)).card := by
      change t ≤ (clusterNodes (@optCorrCluster (Fin m) _ _ adj (Classical.decRel _))
        (@optCorrCluster (Fin m) _ _ adj (Classical.decRel _) i)).card
      simpa only [hnodes i] using hcard
    split_ifs
    rfl
  refine ⟨fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [hsome i]
    exact Option.some_ne_none _
  · rw [hsome i, hsome j, Option.some.injEq]
    exact hP i j

/-- Specialization of `oneShotCluster_equivOptClustering_of_close` using
`t ≤ minClusterSize CStar`. -/
theorem oneShotCluster_equivOptClustering {d m C : ℕ} [NeZero C]
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh : ℝ} {t : ℕ}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (ht_size : t ≤ minClusterSize CStar)
    (hclose : ∀ i : Fin m, ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2) :
    EquivOptClustering (oneShotCluster thresh t wLocal) CStar :=
  oneShotCluster_equivOptClustering_of_close hclust
    (fun c _ ↦ ht_size.trans (minClusterSize_le CStar c)) hclose

private theorem pull_good_subset_bound {d m C : ℕ}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh : ℝ} (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (c : Fin C) (Bad : Finset (Fin m))
    (hBad : ∀ i : Fin m, i ∉ Bad →
      ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2)
    (hHne : (clusterNodes CStar c \ Bad).Nonempty)
    {P : Fin m → Fin m}
    (hopt : @IsOptimalCorrClustering (Fin m) _ _ (thresholdAdj thresh wLocal)
      (Classical.decRel _) P) :
    ∃ a₀ : Fin m,
      (clusterNodes CStar c \ Bad).card -
        (clusterNodes P a₀ ∩ (clusterNodes CStar c \ Bad)).card ≤ 2 * Bad.card := by
  classical
  let H : Finset (Fin m) := clusterNodes CStar c \ Bad
  have hH_pos : 0 < H.card := hHne.card_pos
  obtain ⟨iH, _⟩ := hHne
  have hm_ne : Nonempty (Fin m) := ⟨iH⟩
  have h_univ_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨iH, Finset.mem_univ _⟩
  have hex_max : ∃ a₀ ∈ Finset.univ, ∀ a ∈ Finset.univ,
      (clusterNodes P a ∩ H).card ≤ (clusterNodes P a₀ ∩ H).card :=
    Finset.exists_max_image Finset.univ (fun a ↦ (clusterNodes P a ∩ H).card)
      ⟨iH, Finset.mem_univ _⟩
  obtain ⟨a₀, _, ha₀_max⟩ := hex_max
  have hcomp_lt : ((Finset.univ \ H).image P).card < (Finset.univ : Finset (Fin m)).card := by
    calc
      ((Finset.univ \ H).image P).card ≤ (Finset.univ \ H).card := Finset.card_image_le
      _ = (Finset.univ : Finset (Fin m)).card - H.card :=
          Finset.card_sdiff_of_subset (Finset.subset_univ H)
      _ < (Finset.univ : Finset (Fin m)).card :=
          Nat.sub_lt h_univ_ne.card_pos hH_pos
  have hfresh_ne : (Finset.univ \ (Finset.univ \ H).image P).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (Finset.univ : Finset (Fin m)) ⊆ (Finset.univ \ H).image P :=
      Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨fresh, hfresh_mem⟩ := hfresh_ne
  have hfresh : fresh ∉ (Finset.univ \ H).image P := (Finset.mem_sdiff.mp hfresh_mem).2
  let Q : Fin m → Fin m := fun u ↦ if u ∈ H then fresh else P u
  let Keep : Fin m × Fin m → Prop := fun p ↦ (p.1 ∈ H ↔ p.2 ∈ H) ∧ (p.1 ∈ H → P p.1 = P p.2)
  have hkeep : ∀ p : Fin m × Fin m, Keep p → (P p.1 = P p.2 ↔ Q p.1 = Q p.2) := by
    intro ⟨u, v⟩ ⟨huvH, hsameH⟩
    by_cases hu : u ∈ H
    · have hv : v ∈ H := huvH.mp hu
      simp [Q, hu, hv, hsameH hu]
    · have hv : v ∉ H := fun h ↦ hu (huvH.mpr h)
      simp [Q, hu, hv]
  have hle := @corrClusterCost_filter_le_of_eq_on (Fin m) _ _ (thresholdAdj thresh wLocal)
    (Classical.decRel _) P Q hopt Keep (Classical.decPred _) hkeep
  let LhsSet : Finset (Fin m × Fin m) :=
    H.biUnion fun u ↦ (H.filter fun v ↦ P u ≠ P v).image fun v ↦ (u, v)
  have hLhs_sub : LhsSet ⊆ Finset.univ.filter fun p : Fin m × Fin m ↦
      ¬ Keep p ∧ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2) := by
    intro ⟨u, v⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨u', hu', hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨v', hv', hpair⟩
    rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    have hv'_H : v' ∈ H := (Finset.mem_filter.mp hv').1
    have hp_ne : P u' ≠ P v' := (Finset.mem_filter.mp hv').2
    have hne : u' ≠ v' := fun h ↦ hp_ne (congrArg P h)
    have hu'_good : u' ∉ Bad := (Finset.mem_sdiff.mp hu').2
    have hv'_good : v' ∉ Bad := (Finset.mem_sdiff.mp hv'_H).2
    have hu'_c : CStar u' = c := mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp hu').1
    have hv'_c : CStar v' = c := mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp hv'_H).1
    have hadj : thresholdAdj thresh wLocal u' v' :=
      thresholdAdj_good_same hclust hne (hu'_c.trans hv'_c.symm)
        (hBad u' hu'_good) (hBad v' hv'_good)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hne, ?_⟩
    · intro ⟨_, hPeq⟩
      exact hp_ne (hPeq hu')
    · simp only [hp_ne, false_iff, not_not]
      exact hadj
  have hLhs_card : H.card * (H.card - (clusterNodes P a₀ ∩ H).card) ≤ LhsSet.card := by
    rw [Finset.card_biUnion]
    · calc
        H.card * (H.card - (clusterNodes P a₀ ∩ H).card)
          = ∑ _u ∈ H, (H.card - (clusterNodes P a₀ ∩ H).card) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ H, (H.filter fun v ↦ P u ≠ P v).card := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have hpart : (H.filter fun v ↦ P u = P v).card +
                (H.filter fun v ↦ P u ≠ P v).card = H.card :=
              Finset.card_filter_add_card_filter_not (s := H) (fun v ↦ P u = P v)
            have hsub : H.filter (fun v ↦ P u = P v) ⊆ clusterNodes P (P u) ∩ H := by
              intro v hv
              rcases Finset.mem_filter.mp hv with ⟨hvH, huv⟩
              exact Finset.mem_inter.mpr ⟨mem_clusterNodes_iff.mpr huv.symm, hvH⟩
            have hle1 : (H.filter fun v ↦ P u = P v).card ≤ (clusterNodes P (P u) ∩ H).card :=
              Finset.card_le_card hsub
            have hle2 : (clusterNodes P (P u) ∩ H).card ≤ (clusterNodes P a₀ ∩ H).card :=
              ha₀_max (P u) (Finset.mem_univ _)
            omega
        _ = ∑ u ∈ H, ((H.filter fun v ↦ P u ≠ P v).image fun v ↦ (u, v)).card := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.card_image_of_injective _ fun v₁ v₂ h ↦ (Prod.ext_iff.mp h).2]
    · intro u₁ _ u₂ _ hu
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, h2⟩
      exact hu (Prod.ext_iff.mp h2).1.symm
  let RhsSet : Finset (Fin m × Fin m) := (H ×ˢ Bad) ∪ (Bad ×ˢ H)
  have hRhs_sub : (Finset.univ.filter fun p : Fin m × Fin m ↦
      ¬ Keep p ∧ p.1 ≠ p.2 ∧ ((Q p.1 = Q p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2)) ⊆
      RhsSet := by
    intro ⟨u, v⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, hnKeep, hne, hiff⟩
    by_cases hcross : (u ∈ H ∧ v ∉ H) ∨ (v ∈ H ∧ u ∉ H)
    · rcases hcross with ⟨huH, hvH⟩ | ⟨hvH, huH⟩
      · have hQne : Q u ≠ Q v := by
          simp only [Q, huH, hvH, ↓reduceIte]
          intro heq
          exact hfresh (Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvH⟩,
            heq.symm⟩)
        have hadj : thresholdAdj thresh wLocal u v := by
          by_contra hna
          exact hQne (hiff.mpr hna)
        have hu_good : u ∉ Bad := (Finset.mem_sdiff.mp huH).2
        have hv_bad : v ∈ Bad := by
          by_contra hv_good
          by_cases hv_c : CStar v = c
          · exact hvH (Finset.mem_sdiff.mpr ⟨mem_clusterNodes_iff.mpr hv_c, hv_good⟩)
          · have hu_c : CStar u = c := mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp huH).1
            exact not_thresholdAdj_good_diff hclust (by rw [hu_c]; exact Ne.symm hv_c)
              (hBad u hu_good) (hBad v hv_good) hadj
        exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨huH, hv_bad⟩)
      · have hQne : Q u ≠ Q v := by
          simp only [Q, huH, hvH, ↓reduceIte]
          intro heq
          exact hfresh (Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huH⟩,
            heq⟩)
        have hadj : thresholdAdj thresh wLocal u v := by
          by_contra hna
          exact hQne (hiff.mpr hna)
        have hv_good : v ∉ Bad := (Finset.mem_sdiff.mp hvH).2
        have hu_bad : u ∈ Bad := by
          by_contra hu_good
          by_cases hu_c : CStar u = c
          · exact huH (Finset.mem_sdiff.mpr ⟨mem_clusterNodes_iff.mpr hu_c, hu_good⟩)
          · have hv_c : CStar v = c := mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp hvH).1
            exact not_thresholdAdj_good_diff hclust (by rw [hv_c]; exact hu_c)
              (hBad u hu_good) (hBad v hv_good) hadj
        exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hu_bad, hvH⟩)
    · exfalso
      simp only [not_or, not_and, not_not] at hcross
      apply hnKeep
      have hsame : u ∈ H ↔ v ∈ H := ⟨hcross.1, hcross.2⟩
      refine ⟨hsame, fun huH ↦ ?_⟩
      have hvH : v ∈ H := hsame.mp huH
      have hQeq : Q u = Q v := by simp [Q, huH, hvH]
      have hadj : thresholdAdj thresh wLocal u v :=
        thresholdAdj_good_same hclust hne
          ((mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp huH).1).trans
            (mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp hvH).1).symm)
          (hBad u (Finset.mem_sdiff.mp huH).2) (hBad v (Finset.mem_sdiff.mp hvH).2)
      exact absurd hadj (hiff.mp hQeq)
  have hRhs_card : RhsSet.card ≤ 2 * H.card * Bad.card := by
    calc
      RhsSet.card ≤ (H ×ˢ Bad).card + (Bad ×ˢ H).card := Finset.card_union_le _ _
      _ = H.card * Bad.card + Bad.card * H.card := by simp [Finset.card_product]
      _ = 2 * H.card * Bad.card := by ring
  have hmul_le : H.card * (H.card - (clusterNodes P a₀ ∩ H).card) ≤ H.card * (2 * Bad.card) := by
    calc
      H.card * (H.card - (clusterNodes P a₀ ∩ H).card)
        ≤ LhsSet.card := hLhs_card
      _ ≤ (Finset.univ.filter fun p : Fin m × Fin m ↦
          ¬ Keep p ∧ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2)).card :=
          Finset.card_le_card hLhs_sub
      _ ≤ (Finset.univ.filter fun p : Fin m × Fin m ↦
          ¬ Keep p ∧ p.1 ≠ p.2 ∧ ((Q p.1 = Q p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2)).card :=
          by convert hle
      _ ≤ RhsSet.card := Finset.card_le_card hRhs_sub
      _ ≤ 2 * H.card * Bad.card := hRhs_card
      _ = H.card * (2 * Bad.card) := by ring
  exact ⟨a₀, Nat.le_of_mul_le_mul_left hmul_le hH_pos⟩

private theorem split_cluster_binary_bound {m : ℕ}
    (adj : Fin m → Fin m → Prop) [DecidableRel adj] {P : Fin m → Fin m}
    (hopt : IsOptimalCorrClustering adj P) {a : Fin m} {B : Finset (Fin m)}
    (hBsub : B ⊆ clusterNodes P a) :
    (Finset.univ.filter fun p : Fin m × Fin m ↦
        ((p.1 ∈ B ∧ p.2 ∈ clusterNodes P a \ B) ∨
          (p.2 ∈ B ∧ p.1 ∈ clusterNodes P a \ B)) ∧ ¬ adj p.1 p.2).card ≤
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        ((p.1 ∈ B ∧ p.2 ∈ clusterNodes P a \ B) ∨
          (p.2 ∈ B ∧ p.1 ∈ clusterNodes P a \ B)) ∧ adj p.1 p.2).card := by
  classical
  let A : Finset (Fin m) := clusterNodes P a
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp
  rcases (A \ B).eq_empty_or_nonempty with hAe | hAne
  · simp [A, hAe]
  have hAcard : 2 ≤ A.card := by
    have hunion : B ∪ (A \ B) ⊆ A := Finset.union_subset hBsub Finset.sdiff_subset
    have hdisj : Disjoint B (A \ B) :=
      Finset.disjoint_left.mpr fun _ hxB hxAB ↦ (Finset.mem_sdiff.mp hxAB).2 hxB
    have := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj] at this
    have h1 := hBne.card_pos
    have h2 := hAne.card_pos
    omega
  have hex_unused : 1 < (Finset.univ \ (Finset.univ \ A).image P).card := by
    have h1 : ((Finset.univ \ A).image P).card ≤ (Finset.univ \ A).card := Finset.card_image_le
    have h2 : (Finset.univ \ A).card = (Finset.univ : Finset (Fin m)).card - A.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ A)
    have h3 : (Finset.univ \ (Finset.univ \ A).image P).card =
        (Finset.univ : Finset (Fin m)).card - ((Finset.univ \ A).image P).card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ _)
    have h4 : A.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ A
    omega
  obtain ⟨l₁, hl₁, l₂, hl₂, hlne⟩ := Finset.one_lt_card.mp hex_unused
  have hl₁_notin : l₁ ∉ (Finset.univ \ A).image P := (Finset.mem_sdiff.mp hl₁).2
  have hl₂_notin : l₂ ∉ (Finset.univ \ A).image P := (Finset.mem_sdiff.mp hl₂).2
  let Q : Fin m → Fin m := fun u ↦ if u ∈ B then l₁ else if u ∈ A then l₂ else P u
  let Cross : Fin m × Fin m → Prop := fun p ↦
    (p.1 ∈ B ∧ p.2 ∈ A \ B) ∨ (p.2 ∈ B ∧ p.1 ∈ A \ B)
  have hkeep : ∀ p : Fin m × Fin m, ¬ Cross p → (P p.1 = P p.2 ↔ Q p.1 = Q p.2) := by
    intro ⟨u, v⟩ hnc
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · have huP : P u = a := mem_clusterNodes_iff.mp huA
      have hvP : P v = a := mem_clusterNodes_iff.mp hvA
      have hPQ : P u = P v := huP.trans hvP.symm
      by_cases huB : u ∈ B <;> by_cases hvB : v ∈ B
      · simp [Q, huB, hvB, hPQ]
      · exfalso
        exact hnc (Or.inl ⟨huB, Finset.mem_sdiff.mpr ⟨hvA, hvB⟩⟩)
      · exfalso
        exact hnc (Or.inr ⟨hvB, Finset.mem_sdiff.mpr ⟨huA, huB⟩⟩)
      · simp [Q, huA, hvA, huB, hvB, hPQ]
    · have hvP_in : P v ∈ (Finset.univ \ A).image P :=
        Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩, rfl⟩
      have hPne : P u ≠ P v := by
        rw [mem_clusterNodes_iff.mp huA]
        intro heq
        exact hvA (mem_clusterNodes_iff.mpr heq.symm)
      have hQne : Q u ≠ Q v := by
        by_cases huB : u ∈ B
        · simp only [Q, huB, hvA, show v ∉ B from fun h ↦ hvA (hBsub h), ↓reduceIte]
          intro heq
          exact hl₁_notin (heq ▸ hvP_in)
        · simp only [Q, huB, huA, hvA, show v ∉ B from fun h ↦ hvA (hBsub h), ↓reduceIte]
          intro heq
          exact hl₂_notin (heq ▸ hvP_in)
      simp [hPne, hQne]
    · have huP_in : P u ∈ (Finset.univ \ A).image P :=
        Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huA⟩, rfl⟩
      have hPne : P u ≠ P v := by
        rw [mem_clusterNodes_iff.mp hvA]
        intro heq
        exact huA (mem_clusterNodes_iff.mpr heq)
      have hQne : Q u ≠ Q v := by
        by_cases hvB : v ∈ B
        · simp only [Q, hvB, huA, show u ∉ B from fun h ↦ huA (hBsub h), ↓reduceIte]
          intro heq
          exact hl₁_notin (heq.symm ▸ huP_in)
        · simp only [Q, hvB, huA, hvA, show u ∉ B from fun h ↦ huA (hBsub h), ↓reduceIte]
          intro heq
          exact hl₂_notin (heq.symm ▸ huP_in)
      simp [hPne, hQne]
    · simp [Q, huA, hvA, show u ∉ B from fun h ↦ huA (hBsub h),
        show v ∉ B from fun h ↦ hvA (hBsub h)]
  have hle := corrClusterCost_filter_le_of_eq_on adj hopt (fun p ↦ ¬ Cross p) hkeep
  have hL_eq : (Finset.univ.filter fun p : Fin m × Fin m ↦
      ¬ ¬ Cross p ∧ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ adj p.1 p.2)) =
      Finset.univ.filter fun p : Fin m × Fin m ↦ Cross p ∧ ¬ adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    constructor
    · rintro ⟨hc, _, hiff⟩
      have hPeq : P u = P v := by
        rcases hc with ⟨huB, hvAB⟩ | ⟨hvB, huAB⟩
        · exact (mem_clusterNodes_iff.mp (hBsub huB)).trans
            (mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp hvAB).1).symm
        · exact (mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp huAB).1).trans
            (mem_clusterNodes_iff.mp (hBsub hvB)).symm
      exact ⟨hc, hiff.mp hPeq⟩
    · rintro ⟨hc, hna⟩
      have hne : u ≠ v := by
        rcases hc with ⟨huB, hvAB⟩ | ⟨hvB, huAB⟩
        · rintro rfl; exact (Finset.mem_sdiff.mp hvAB).2 huB
        · rintro rfl; exact (Finset.mem_sdiff.mp huAB).2 hvB
      have hPeq : P u = P v := by
        rcases hc with ⟨huB, hvAB⟩ | ⟨hvB, huAB⟩
        · exact (mem_clusterNodes_iff.mp (hBsub huB)).trans
            (mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp hvAB).1).symm
        · exact (mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp huAB).1).trans
            (mem_clusterNodes_iff.mp (hBsub hvB)).symm
      exact ⟨hc, hne, by simp [hPeq, hna]⟩
  have hR_eq : (Finset.univ.filter fun p : Fin m × Fin m ↦
      ¬ ¬ Cross p ∧ p.1 ≠ p.2 ∧ ((Q p.1 = Q p.2) ↔ ¬ adj p.1 p.2)) =
      Finset.univ.filter fun p : Fin m × Fin m ↦ Cross p ∧ adj p.1 p.2 := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
    constructor
    · rintro ⟨hc, _, hiff⟩
      have hQne : Q u ≠ Q v := by
        rcases hc with ⟨huB, hvAB⟩ | ⟨hvB, huAB⟩
        · simp [Q, huB, (Finset.mem_sdiff.mp hvAB).1, (Finset.mem_sdiff.mp hvAB).2, hlne]
        · simp [Q, hvB, (Finset.mem_sdiff.mp huAB).1, (Finset.mem_sdiff.mp huAB).2, hlne.symm]
      refine ⟨hc, ?_⟩
      by_contra hna
      exact hQne (hiff.mpr hna)
    · rintro ⟨hc, ha⟩
      have hne : u ≠ v := by
        rcases hc with ⟨huB, hvAB⟩ | ⟨hvB, huAB⟩
        · rintro rfl; exact (Finset.mem_sdiff.mp hvAB).2 huB
        · rintro rfl; exact (Finset.mem_sdiff.mp huAB).2 hvB
      have hQne : Q u ≠ Q v := by
        rcases hc with ⟨huB, hvAB⟩ | ⟨hvB, huAB⟩
        · simp [Q, huB, (Finset.mem_sdiff.mp hvAB).1, (Finset.mem_sdiff.mp hvAB).2, hlne]
        · simp [Q, hvB, (Finset.mem_sdiff.mp huAB).1, (Finset.mem_sdiff.mp huAB).2, hlne.symm]
      exact ⟨hc, hne, by simp [hQne, ha]⟩
  rw [hL_eq, hR_eq] at hle
  exact hle

/-- Deterministic cluster-label recovery (`lem:cluster_recover` deterministic core): if `Bad` is
the set of clients violating `‖wLocal i - wStar i‖ < Δ_λ / 2`, and cluster `c` has size `S_c`
with `8 * |Bad| < S_c` and `t + 3 * |Bad| ≤ S_c`, then `oneShotCluster` contains an active
cluster whose strict-majority cluster label is `c`. -/
theorem exists_isClusterLabel_oneShotCluster_of_bad_lt {d m C : ℕ}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh : ℝ} {t : ℕ}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (c : Fin C) (Bad : Finset (Fin m))
    (hBad : ∀ i : Fin m, i ∉ Bad →
      ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2)
    (hbad_lt : 8 * Bad.card < (clusterNodes CStar c).card)
    (ht_le : t + 3 * Bad.card ≤ (clusterNodes CStar c).card) :
    ∃ a ∈ activeClusters (oneShotCluster thresh t wLocal),
      IsClusterLabel (oneShotCluster thresh t wLocal) CStar (some a) c := by
  classical
  let adj : Fin m → Fin m → Prop := thresholdAdj thresh wLocal
  let P : Fin m → Fin m := @optCorrCluster (Fin m) _ _ adj (Classical.decRel _)
  let H : Finset (Fin m) := clusterNodes CStar c \ Bad
  have hH_card : (clusterNodes CStar c).card - Bad.card ≤ H.card := by
    have h1 : (clusterNodes CStar c ∩ Bad).card ≤ Bad.card :=
      Finset.card_le_card Finset.inter_subset_right
    have h2 : H.card + (clusterNodes CStar c ∩ Bad).card = (clusterNodes CStar c).card :=
      Finset.card_sdiff_add_card_inter (clusterNodes CStar c) Bad
    omega
  have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
  have hopt : @IsOptimalCorrClustering (Fin m) _ _ adj (Classical.decRel _) P :=
    optCorrCluster_spec adj
  obtain ⟨a, ha_le⟩ := pull_good_subset_bound hclust c Bad hBad hHne hopt
  let A : Finset (Fin m) := clusterNodes P a
  let B : Finset (Fin m) := A ∩ clusterNodes CStar c
  let B_good : Finset (Fin m) := A ∩ H
  let B_bad : Finset (Fin m) := B ∩ Bad
  let C_good : Finset (Fin m) := (A \ B) \ Bad
  let C_bad : Finset (Fin m) := (A \ B) ∩ Bad
  have hBg_le_B : B_good.card ≤ B.card :=
    Finset.card_le_card (Finset.inter_subset_inter_left Finset.sdiff_subset)
  change H.card - B_good.card ≤ 2 * Bad.card at ha_le
  have hh1 : (clusterNodes CStar c).card ≤ B_good.card + 3 * Bad.card := by omega
  have htA : t ≤ A.card := by
    have : B.card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    omega
  have hsplit := @split_cluster_binary_bound m adj (Classical.decRel _) P hopt a B
    Finset.inter_subset_left
  let Lset : Finset (Fin m × Fin m) := (B_good ×ˢ C_good) ∪ (C_good ×ˢ B_good)
  have hL_disj : Disjoint (B_good ×ˢ C_good) (C_good ×ˢ B_good) := by
    rw [Finset.disjoint_left]
    intro ⟨u, v⟩ h1 h2
    have huB : u ∈ B :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_product.mp h1).1).1,
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_product.mp h1).1).2).1⟩
    have huAB : u ∈ A \ B := (Finset.mem_sdiff.mp (Finset.mem_product.mp h2).1).1
    exact (Finset.mem_sdiff.mp huAB).2 huB
  have hL_sub : Lset ⊆ Finset.univ.filter fun p : Fin m × Fin m ↦
      ((p.1 ∈ B ∧ p.2 ∈ A \ B) ∨ (p.2 ∈ B ∧ p.1 ∈ A \ B)) ∧ ¬ adj p.1 p.2 := by
    intro ⟨u, v⟩ hp
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
      have huA : u ∈ A := (Finset.mem_inter.mp hu).1
      have huH : u ∈ H := (Finset.mem_inter.mp hu).2
      have huB : u ∈ B := Finset.mem_inter.mpr ⟨huA, (Finset.mem_sdiff.mp huH).1⟩
      have hvAB : v ∈ A \ B := (Finset.mem_sdiff.mp hv).1
      have hu_good : u ∉ Bad := (Finset.mem_sdiff.mp huH).2
      have hv_good : v ∉ Bad := (Finset.mem_sdiff.mp hv).2
      have hdiff : CStar u ≠ CStar v := by
        rw [mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp huH).1]
        intro hveq
        exact (Finset.mem_sdiff.mp hvAB).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hvAB).1,
            mem_clusterNodes_iff.mpr hveq.symm⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨huB, hvAB⟩,
        not_thresholdAdj_good_diff hclust hdiff (hBad u hu_good) (hBad v hv_good)⟩
    · rcases Finset.mem_product.mp hp with ⟨hu, hv⟩
      have hvA : v ∈ A := (Finset.mem_inter.mp hv).1
      have hvH : v ∈ H := (Finset.mem_inter.mp hv).2
      have hvB : v ∈ B := Finset.mem_inter.mpr ⟨hvA, (Finset.mem_sdiff.mp hvH).1⟩
      have huAB : u ∈ A \ B := (Finset.mem_sdiff.mp hu).1
      have hv_good : v ∉ Bad := (Finset.mem_sdiff.mp hvH).2
      have hu_good : u ∉ Bad := (Finset.mem_sdiff.mp hu).2
      have hdiff : CStar u ≠ CStar v := by
        rw [mem_clusterNodes_iff.mp (Finset.mem_sdiff.mp hvH).1]
        intro hueq
        exact (Finset.mem_sdiff.mp huAB).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp huAB).1, mem_clusterNodes_iff.mpr hueq⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hvB, huAB⟩,
        not_thresholdAdj_good_diff hclust hdiff (hBad u hu_good) (hBad v hv_good)⟩
  have hL_card : 2 * (B_good.card * C_good.card) ≤ Lset.card := by
    rw [Finset.card_union_of_disjoint hL_disj, Finset.card_product, Finset.card_product]
    ring_nf
    exact le_rfl
  let Rset : Finset (Fin m × Fin m) :=
    ((B_bad ×ˢ (A \ B)) ∪ (B ×ˢ C_bad)) ∪ (((A \ B) ×ˢ B_bad) ∪ (C_bad ×ˢ B))
  have hR_sub : (Finset.univ.filter fun p : Fin m × Fin m ↦
      ((p.1 ∈ B ∧ p.2 ∈ A \ B) ∨ (p.2 ∈ B ∧ p.1 ∈ A \ B)) ∧ adj p.1 p.2) ⊆ Rset := by
    intro ⟨u, v⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, hcross, hadj⟩
    rcases hcross with ⟨huB, hvAB⟩ | ⟨hvB, huAB⟩
    · have hdiff : CStar u ≠ CStar v := by
        rw [mem_clusterNodes_iff.mp (Finset.mem_inter.mp huB).2]
        intro hveq
        exact (Finset.mem_sdiff.mp hvAB).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hvAB).1,
            mem_clusterNodes_iff.mpr hveq.symm⟩)
      by_cases hu_bad : u ∈ Bad
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨huB, hu_bad⟩, hvAB⟩))
      · have hv_bad : v ∈ Bad := by
          by_contra hv_good
          exact not_thresholdAdj_good_diff hclust hdiff (hBad u hu_bad) (hBad v hv_good) hadj
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨huB, Finset.mem_inter.mpr ⟨hvAB, hv_bad⟩⟩))
    · have hdiff : CStar u ≠ CStar v := by
        rw [mem_clusterNodes_iff.mp (Finset.mem_inter.mp hvB).2]
        intro hueq
        exact (Finset.mem_sdiff.mp huAB).2
          (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp huAB).1, mem_clusterNodes_iff.mpr hueq⟩)
      by_cases hv_bad : v ∈ Bad
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨huAB, Finset.mem_inter.mpr ⟨hvB, hv_bad⟩⟩))
      · have hu_bad : u ∈ Bad := by
          by_contra hu_good
          exact not_thresholdAdj_good_diff hclust hdiff (hBad u hu_good) (hBad v hv_bad) hadj
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨huAB, hu_bad⟩, hvB⟩))
  have hR_card : Rset.card ≤ 2 * (B_bad.card * (A \ B).card + B.card * C_bad.card) := by
    calc
      Rset.card
        ≤ ((B_bad ×ˢ (A \ B)) ∪ (B ×ˢ C_bad)).card +
            (((A \ B) ×ˢ B_bad) ∪ (C_bad ×ˢ B)).card := Finset.card_union_le _ _
      _ ≤ ((B_bad ×ˢ (A \ B)).card + (B ×ˢ C_bad).card) +
            (((A \ B) ×ˢ B_bad).card + (C_bad ×ˢ B).card) :=
          add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
      _ = 2 * (B_bad.card * (A \ B).card + B.card * C_bad.card) := by
          simp only [Finset.card_product]
          ring
  have hmul : B_good.card * C_good.card ≤ B_bad.card * (A \ B).card + B.card * C_bad.card := by
    have hcomb := hL_card.trans ((Finset.card_le_card hL_sub).trans
      (hsplit.trans ((Finset.card_le_card hR_sub).trans hR_card)))
    omega
  have hB_part : B.card = B_good.card + B_bad.card := by
    have h1 : B_good = B \ Bad := by
      ext x
      simp only [B_good, H, B, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    rw [h1]
    exact (Finset.card_sdiff_add_card_inter B Bad).symm
  have hC_part : (A \ B).card = C_good.card + C_bad.card :=
    (Finset.card_sdiff_add_card_inter (A \ B) Bad).symm
  have hb_disj : Disjoint B_bad C_bad := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 (Finset.mem_inter.mp h1).1
  have hb_sum : B_bad.card + C_bad.card ≤ Bad.card := by
    rw [← Finset.card_union_of_disjoint hb_disj]
    exact Finset.card_le_card
      (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  have hB_le_S : B.card ≤ (clusterNodes CStar c).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hCg_bound : C_good.card ≤ 3 * C_bad.card := by
    have hdiff_pos : 0 < B_good.card - B_bad.card := by omega
    have h3_lt : B.card + B_bad.card < 3 * (B_good.card - B_bad.card) := by omega
    have hmain :
        (B_good.card - B_bad.card) * C_good.card ≤ (B.card + B_bad.card) * C_bad.card := by
      rw [hC_part] at hmul
      have hsub_add : B_bad.card ≤ B_good.card := by omega
      have hmul_sub : (B_good.card - B_bad.card) * C_good.card + B_bad.card * C_good.card =
          B_good.card * C_good.card := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hsub_add]
      have hrhs : B_bad.card * (C_good.card + C_bad.card) + B.card * C_bad.card =
          B_bad.card * C_good.card + (B.card + B_bad.card) * C_bad.card := by ring
      linarith
    have hfin : (B_good.card - B_bad.card) * C_good.card ≤
        (B_good.card - B_bad.card) * (3 * C_bad.card) := by
      calc
        (B_good.card - B_bad.card) * C_good.card ≤ (B.card + B_bad.card) * C_bad.card := hmain
        _ ≤ (3 * (B_good.card - B_bad.card)) * C_bad.card :=
            Nat.mul_le_mul_right _ h3_lt.le
        _ = (B_good.card - B_bad.card) * (3 * C_bad.card) := by ring
    exact Nat.le_of_mul_le_mul_left hfin hdiff_pos
  have hC_lt_B : (A \ B).card < B.card := by omega
  have hA_eq : A.card = B.card + (A \ B).card := by
    rw [← Finset.card_sdiff_add_card_inter A B]
    have : A ∩ B = B := Finset.inter_eq_right.mpr Finset.inter_subset_left
    rw [this]
    ring
  have honeshot_eq : clusterNodes (oneShotCluster thresh t wLocal) (some a) = A :=
    oneShotCluster_clusterNodes_eq thresh t wLocal htA
  have ha_mem : a ∈ activeClusters (oneShotCluster thresh t wLocal) := by
    rw [mem_activeClusters_iff]
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hBne
    have hi₀A : i₀ ∈ A := (Finset.mem_inter.mp hi₀).1
    refine ⟨i₀, ?_⟩
    have : i₀ ∈ clusterNodes (oneShotCluster thresh t wLocal) (some a) := by
      rwa [honeshot_eq]
    exact mem_clusterNodes_iff.mp this
  refine ⟨a, ha_mem, ?_⟩
  rw [isClusterLabel_iff, honeshot_eq]
  have hfilt : A.filter (fun i ↦ CStar i = c) = B := by
    ext i
    simp only [Finset.mem_filter, B, Finset.mem_inter, mem_clusterNodes_iff]
  rw [hfilt]
  omega

private theorem split_cluster_multi_bound {d m C : ℕ}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh : ℝ} (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (Bad : Finset (Fin m))
    (hBad : ∀ i : Fin m, i ∉ Bad →
      ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2)
    {P : Fin m → Fin m}
    (hopt : @IsOptimalCorrClustering (Fin m) _ _ (thresholdAdj thresh wLocal)
      (Classical.decRel _) P)
    (a : Fin m) :
    let A := clusterNodes P a
    let G := A \ Bad
    ∀ cMax : Fin C,
      (∀ c : Fin C, (G.filter fun i ↦ CStar i = c).card ≤
        (G.filter fun i ↦ CStar i = cMax).card) →
      G.card * (G.card - (G.filter fun i ↦ CStar i = cMax).card) ≤
        2 * A.card * (A ∩ Bad).card := by
  classical
  intro A G cMax hcMax
  rcases G.eq_empty_or_nonempty with hGe | hGne
  · simp [hGe]
  obtain ⟨iA₀, hiA₀⟩ := hGne
  have hm_pos : 0 < m := Fin.pos iA₀
  let activeC : Finset (Fin C) :=
    Finset.univ.filter fun c : Fin C ↦ (A ∩ clusterNodes CStar c).Nonempty
  have hact_le_A : activeC.card ≤ A.card := by
    let rep : Fin C → Fin m := fun c ↦
      if hc : (A ∩ clusterNodes CStar c).Nonempty then hc.choose else ⟨0, hm_pos⟩
    have hinj : Set.InjOn rep activeC := by
      intro c₁ hc₁ c₂ hc₂ heq
      have hn₁ : (A ∩ clusterNodes CStar c₁).Nonempty := (Finset.mem_filter.mp hc₁).2
      have hn₂ : (A ∩ clusterNodes CStar c₂).Nonempty := (Finset.mem_filter.mp hc₂).2
      have h1 : rep c₁ ∈ A ∩ clusterNodes CStar c₁ := by
        simpa [rep, hn₁] using hn₁.choose_spec
      have h2 : rep c₂ ∈ A ∩ clusterNodes CStar c₂ := by
        simpa [rep, hn₂] using hn₂.choose_spec
      rw [heq] at h1
      exact (mem_clusterNodes_iff.mp (Finset.mem_inter.mp h1).2).symm.trans
        (mem_clusterNodes_iff.mp (Finset.mem_inter.mp h2).2)
    have himg : activeC.image rep ⊆ A := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨c, hc, rfl⟩
      have hn : (A ∩ clusterNodes CStar c).Nonempty := (Finset.mem_filter.mp hc).2
      have h1 : rep c ∈ A ∩ clusterNodes CStar c := by simpa [rep, hn] using hn.choose_spec
      exact (Finset.mem_inter.mp h1).1
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card himg
  let U : Finset (Fin m) := Finset.univ \ (Finset.univ \ A).image P
  have hA_le_U : A.card ≤ U.card := by
    have h1 : ((Finset.univ \ A).image P).card ≤ (Finset.univ \ A).card := Finset.card_image_le
    have h2 : (Finset.univ \ A).card = (Finset.univ : Finset (Fin m)).card - A.card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ A)
    have h3 : U.card = (Finset.univ : Finset (Fin m)).card - ((Finset.univ \ A).image P).card :=
      Finset.card_sdiff_of_subset (Finset.subset_univ _)
    have h4 : A.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_univ A
    omega
  have hle_U : activeC.card ≤ U.card := hact_le_A.trans hA_le_U
  let eC := activeC.equivFin
  let eU := U.equivFin
  let lbl : Fin C → Fin m := fun c ↦
    if hc : c ∈ activeC then (eU.symm (Fin.castLE hle_U (eC ⟨c, hc⟩))).1 else a
  have hlbl_mem : ∀ c ∈ activeC, lbl c ∈ U := by
    intro c hc
    simp only [lbl, hc, ↓reduceDIte]
    exact (eU.symm (Fin.castLE hle_U (eC ⟨c, hc⟩))).2
  have hlbl_inj : ∀ c₁ ∈ activeC, ∀ c₂ ∈ activeC, lbl c₁ = lbl c₂ → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [lbl, hc₁, hc₂, ↓reduceDIte] at heq
    have hsub : eU.symm (Fin.castLE hle_U (eC ⟨c₁, hc₁⟩)) =
        eU.symm (Fin.castLE hle_U (eC ⟨c₂, hc₂⟩)) := Subtype.ext heq
    have hcast := eU.symm.injective hsub
    have hfin : eC ⟨c₁, hc₁⟩ = eC ⟨c₂, hc₂⟩ := Fin.castLE_injective hle_U hcast
    exact congrArg Subtype.val (eC.injective hfin)
  let Q : Fin m → Fin m := fun u ↦ if u ∈ A then lbl (CStar u) else P u
  let Cross : Fin m × Fin m → Prop := fun p ↦ p.1 ∈ A ∧ p.2 ∈ A ∧ CStar p.1 ≠ CStar p.2
  have hkeep : ∀ p : Fin m × Fin m, ¬ Cross p → (P p.1 = P p.2 ↔ Q p.1 = Q p.2) := by
    intro ⟨u, v⟩ hnc
    by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A
    · have hCsame : CStar u = CStar v := by
        by_contra hne
        exact hnc ⟨huA, hvA, hne⟩
      have hPeq : P u = P v :=
        (mem_clusterNodes_iff.mp huA).trans (mem_clusterNodes_iff.mp hvA).symm
      simp [Q, huA, hvA, hCsame, hPeq]
    · have hu_act : CStar u ∈ activeC := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨u, Finset.mem_inter.mpr ⟨huA, mem_clusterNodes_iff.mpr rfl⟩⟩⟩
      have hu_U : lbl (CStar u) ∉ (Finset.univ \ A).image P :=
        (Finset.mem_sdiff.mp (hlbl_mem _ hu_act)).2
      have hvP_in : P v ∈ (Finset.univ \ A).image P :=
        Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvA⟩, rfl⟩
      have hPne : P u ≠ P v := by
        rw [mem_clusterNodes_iff.mp huA]
        intro heq
        exact hvA (mem_clusterNodes_iff.mpr heq.symm)
      have hQne : Q u ≠ Q v := by
        simp only [Q, huA, hvA, ↓reduceIte]
        intro heq
        exact hu_U (heq ▸ hvP_in)
      simp [hPne, hQne]
    · have hv_act : CStar v ∈ activeC := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨v, Finset.mem_inter.mpr ⟨hvA, mem_clusterNodes_iff.mpr rfl⟩⟩⟩
      have hv_U : lbl (CStar v) ∉ (Finset.univ \ A).image P :=
        (Finset.mem_sdiff.mp (hlbl_mem _ hv_act)).2
      have huP_in : P u ∈ (Finset.univ \ A).image P :=
        Finset.mem_image.mpr ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huA⟩, rfl⟩
      have hPne : P u ≠ P v := by
        rw [mem_clusterNodes_iff.mp hvA]
        intro heq
        exact huA (mem_clusterNodes_iff.mpr heq)
      have hQne : Q u ≠ Q v := by
        simp only [Q, huA, hvA, ↓reduceIte]
        intro heq
        exact hv_U (heq.symm ▸ huP_in)
      simp [hPne, hQne]
    · simp [Q, huA, hvA]
  have hle := @corrClusterCost_filter_le_of_eq_on (Fin m) _ _ (thresholdAdj thresh wLocal)
    (Classical.decRel _) P Q hopt (fun p ↦ ¬ Cross p) (Classical.decPred _) hkeep
  let Lset : Finset (Fin m × Fin m) :=
    G.biUnion fun u ↦ (G.filter fun v ↦ CStar u ≠ CStar v).image fun v ↦ (u, v)
  have hL_sub : Lset ⊆ Finset.univ.filter fun p : Fin m × Fin m ↦
      ¬ ¬ Cross p ∧ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2) := by
    intro ⟨u, v⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨u', hu', hp'⟩
    rcases Finset.mem_image.mp hp' with ⟨v', hv', hpair⟩
    rcases Prod.ext_iff.mp hpair with ⟨rfl, rfl⟩
    have hv'_G : v' ∈ G := (Finset.mem_filter.mp hv').1
    have hdiff : CStar u' ≠ CStar v' := (Finset.mem_filter.mp hv').2
    have hne : u' ≠ v' := fun h ↦ hdiff (congrArg CStar h)
    have hu'A : u' ∈ A := (Finset.mem_sdiff.mp hu').1
    have hv'A : v' ∈ A := (Finset.mem_sdiff.mp hv'_G).1
    have hu'_good : u' ∉ Bad := (Finset.mem_sdiff.mp hu').2
    have hv'_good : v' ∉ Bad := (Finset.mem_sdiff.mp hv'_G).2
    have hPeq : P u' = P v' :=
      (mem_clusterNodes_iff.mp hu'A).trans (mem_clusterNodes_iff.mp hv'A).symm
    have hna : ¬ thresholdAdj thresh wLocal u' v' :=
      not_thresholdAdj_good_diff hclust hdiff (hBad u' hu'_good) (hBad v' hv'_good)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_not.mpr ⟨hu'A, hv'A, hdiff⟩, hne,
      by simp only [hPeq, true_iff]; exact hna⟩
  have hL_card : G.card * (G.card - (G.filter fun i ↦ CStar i = cMax).card) ≤ Lset.card := by
    rw [Finset.card_biUnion]
    · calc
        G.card * (G.card - (G.filter fun i ↦ CStar i = cMax).card)
          = ∑ _u ∈ G, (G.card - (G.filter fun i ↦ CStar i = cMax).card) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ u ∈ G, (G.filter fun v ↦ CStar u ≠ CStar v).card := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            have hpart : (G.filter fun v ↦ CStar u = CStar v).card +
                (G.filter fun v ↦ CStar u ≠ CStar v).card = G.card :=
              Finset.card_filter_add_card_filter_not (s := G) (fun v ↦ CStar u = CStar v)
            have heq_f : (G.filter fun v ↦ CStar u = CStar v) =
                (G.filter fun v ↦ CStar v = CStar u) := by
              ext v
              simp only [Finset.mem_filter, eq_comm]
            have hle_cMax := heq_f ▸ hcMax (CStar u)
            omega
        _ = ∑ u ∈ G, ((G.filter fun v ↦ CStar u ≠ CStar v).image fun v ↦ (u, v)).card := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.card_image_of_injective _ fun v₁ v₂ h ↦ (Prod.ext_iff.mp h).2]
    · intro u₁ _ u₂ _ hu
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, h2⟩
      exact hu (Prod.ext_iff.mp h2).1.symm
  let Rset : Finset (Fin m × Fin m) := ((A ∩ Bad) ×ˢ A) ∪ (A ×ˢ (A ∩ Bad))
  have hR_sub : (Finset.univ.filter fun p : Fin m × Fin m ↦
      ¬ ¬ Cross p ∧ p.1 ≠ p.2 ∧ ((Q p.1 = Q p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2)) ⊆
      Rset := by
    intro ⟨u, v⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨_, hcross, _, hiff⟩
    rcases not_not.mp hcross with ⟨huA, hvA, hdiff⟩
    have hu_act : CStar u ∈ activeC := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨u, Finset.mem_inter.mpr ⟨huA, mem_clusterNodes_iff.mpr rfl⟩⟩⟩
    have hv_act : CStar v ∈ activeC := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v, Finset.mem_inter.mpr ⟨hvA, mem_clusterNodes_iff.mpr rfl⟩⟩⟩
    have hQne : Q u ≠ Q v := by
      simp only [Q, huA, hvA, ↓reduceIte]
      intro heq
      exact hdiff (hlbl_inj _ hu_act _ hv_act heq)
    have hadj : thresholdAdj thresh wLocal u v := by
      by_contra hna
      exact hQne (hiff.mpr hna)
    by_cases hu_bad : u ∈ Bad
    · exact Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨huA, hu_bad⟩, hvA⟩)
    · have hv_bad : v ∈ Bad := by
        by_contra hv_good
        exact not_thresholdAdj_good_diff hclust hdiff (hBad u hu_bad) (hBad v hv_good) hadj
      exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨huA, Finset.mem_inter.mpr ⟨hvA, hv_bad⟩⟩)
  have hR_card : Rset.card ≤ 2 * A.card * (A ∩ Bad).card := by
    calc
      Rset.card ≤ ((A ∩ Bad) ×ˢ A).card + (A ×ˢ (A ∩ Bad)).card := Finset.card_union_le _ _
      _ = (A ∩ Bad).card * A.card + A.card * (A ∩ Bad).card := by simp [Finset.card_product]
      _ = 2 * A.card * (A ∩ Bad).card := by ring
  have hle' :
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        ¬ ¬ Cross p ∧ p.1 ≠ p.2 ∧ ((P p.1 = P p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2)).card ≤
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        ¬ ¬ Cross p ∧ p.1 ≠ p.2 ∧
          ((Q p.1 = Q p.2) ↔ ¬ thresholdAdj thresh wLocal p.1 p.2)).card := by
    convert hle
  exact hL_card.trans ((Finset.card_le_card hL_sub).trans
    (hle'.trans ((Finset.card_le_card hR_sub).trans hR_card)))

/-- Deterministic impurity bound (`lem:alpha_fraction` deterministic core): if `Bad` is the set of
clients violating `‖wLocal i - wStar i‖ < Δ_λ / 2`, `0 < α < 1/2`, and `4 * |Bad| < α * t`, then
every active cluster `a ∈ activeClusters (oneShotCluster thresh t wLocal)` admits a strict-majority
cluster label `cMax : Fin C` with strictly fewer than `α` fraction of impurities. -/
theorem impurity_lt_of_oneShotCluster_of_bad_lt {d m C : ℕ}
    {wStar wLocal : Fin m → EuclideanSpace ℝ (Fin d)} {CStar : Fin m → Fin C}
    {ε₁ ε₂ thresh α : ℝ} {t : ℕ}
    (hclust : IsClusteringStructure wStar CStar ε₁ ε₂)
    (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (Bad : Finset (Fin m))
    (hBad : ∀ i : Fin m, i ∉ Bad →
      ‖wLocal i - wStar i‖ < min (thresh - ε₁) (ε₂ - thresh) / 2)
    (hbad_lt : 4 * (Bad.card : ℝ) < α * (t : ℝ))
    {a : Fin m} (ha : a ∈ activeClusters (oneShotCluster thresh t wLocal)) :
    ∃ cMax : Fin C,
      IsClusterLabel (oneShotCluster thresh t wLocal) CStar (some a) cMax ∧
        (((clusterNodes (oneShotCluster thresh t wLocal) (some a)).filter
          (fun i ↦ CStar i ≠ cMax)).card : ℝ) <
          α * ((clusterNodes (oneShotCluster thresh t wLocal) (some a)).card : ℝ) := by
  classical
  let adj : Fin m → Fin m → Prop := thresholdAdj thresh wLocal
  let P : Fin m → Fin m := @optCorrCluster (Fin m) _ _ adj (Classical.decRel _)
  have htA' := oneShotCluster_card_ge_of_mem_activeClusters ha
  rcases mem_activeClusters_iff.mp ha with ⟨i₀, hi₀⟩
  have ha_eq : clusterNodes (oneShotCluster thresh t wLocal) (some a) = clusterNodes P a := by
    rw [oneShotCluster_def] at hi₀
    dsimp only at hi₀
    split_ifs at hi₀ with htc
    have hPi : P i₀ = a := Option.some.inj hi₀
    change t ≤ (clusterNodes P (P i₀)).card at htc
    rw [hPi] at htc
    exact oneShotCluster_clusterNodes_eq thresh t wLocal htc
  rw [ha_eq] at htA' ⊢
  let A : Finset (Fin m) := clusterNodes P a
  let G : Finset (Fin m) := A \ Bad
  have hA_pos : 0 < A.card := by
    refine Finset.card_pos.mpr ⟨i₀, mem_clusterNodes_iff.mpr ?_⟩
    exact mem_clusterNodes_iff.mp (by rw [← ha_eq]; exact mem_clusterNodes_iff.mpr hi₀)
  have hC_ne : (Finset.univ : Finset (Fin C)).Nonempty := ⟨CStar i₀, Finset.mem_univ _⟩
  obtain ⟨cMax, _, hcMax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin C))
    (fun c ↦ (G.filter fun i ↦ CStar i = c).card) hC_ne
  have hmulti := split_cluster_multi_bound hclust Bad hBad (optCorrCluster_spec adj) a cMax
    fun c ↦ hcMax c (Finset.mem_univ c)
  change G.card * (G.card - (G.filter fun i ↦ CStar i = cMax).card) ≤
    2 * A.card * (A ∩ Bad).card at hmulti
  have hAbad_le : (A ∩ Bad).card ≤ Bad.card := Finset.card_le_card Finset.inter_subset_right
  have hA_part : A.card = G.card + (A ∩ Bad).card :=
    (Finset.card_sdiff_add_card_inter A Bad).symm
  have hAbad_real : 4 * ((A ∩ Bad).card : ℝ) < α * (A.card : ℝ) := by
    have h1 : (A ∩ Bad).card ≤ Bad.card := hAbad_le
    have h2 : (t : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast htA'
    have h3 : α * (t : ℝ) ≤ α * (A.card : ℝ) := mul_le_mul_of_nonneg_left h2 hα0.le
    have h4 : (4 : ℝ) * ((A ∩ Bad).card : ℝ) ≤ 4 * (Bad.card : ℝ) := by
      gcongr
    linarith
  have h8 : 8 * (A ∩ Bad).card < A.card := by
    have : (8 : ℝ) * ((A ∩ Bad).card : ℝ) < 2 * α * (A.card : ℝ) := by linarith
    have hA_real : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
    have h2α : 2 * α * (A.card : ℝ) < 1 * (A.card : ℝ) := by nlinarith
    have : ((8 * (A ∩ Bad).card : ℕ) : ℝ) < ((A.card : ℕ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  have h7G : 7 * A.card < 8 * G.card := by omega
  have hG_ne_bound :
      7 * (G.card - (G.filter fun i ↦ CStar i = cMax).card) ≤ 16 * (A ∩ Bad).card := by
    have h1 : 7 * A.card * (G.card - (G.filter fun i ↦ CStar i = cMax).card) ≤
        8 * G.card * (G.card - (G.filter fun i ↦ CStar i = cMax).card) := by
      exact Nat.mul_le_mul_right _ h7G.le
    have h2 : 8 * G.card * (G.card - (G.filter fun i ↦ CStar i = cMax).card) ≤
        8 * (2 * A.card * (A ∩ Bad).card) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 8 hmulti
    have h3 : A.card * (7 * (G.card - (G.filter fun i ↦ CStar i = cMax).card)) ≤
        A.card * (16 * (A ∩ Bad).card) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h3 hA_pos
  have himp_split : (A.filter fun i ↦ CStar i ≠ cMax).card ≤
      (G.filter fun i ↦ CStar i ≠ cMax).card + (A ∩ Bad).card := by
    have hsub : A.filter (fun i ↦ CStar i ≠ cMax) ⊆
        (G.filter fun i ↦ CStar i ≠ cMax) ∪ (A ∩ Bad) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hiA, hne⟩
      by_cases hiB : i ∈ Bad
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hiA, hiB⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hiA, hiB⟩, hne⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hG_part : (G.filter fun i ↦ CStar i = cMax).card +
      (G.filter fun i ↦ CStar i ≠ cMax).card = G.card :=
    Finset.card_filter_add_card_filter_not (s := G) (fun i ↦ CStar i = cMax)
  have h7imp : 7 * (A.filter fun i ↦ CStar i ≠ cMax).card ≤ 23 * (A ∩ Bad).card := by omega
  have himp_real : ((A.filter fun i ↦ CStar i ≠ cMax).card : ℝ) < α * (A.card : ℝ) := by
    have h7r : (7 : ℝ) * ((A.filter fun i ↦ CStar i ≠ cMax).card : ℝ) ≤
        23 * ((A ∩ Bad).card : ℝ) := by
      exact_mod_cast h7imp
    have h23 : (23 : ℝ) * ((A ∩ Bad).card : ℝ) < (23 / 4 : ℝ) * (α * (A.card : ℝ)) := by
      nlinarith
    have hA_real : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA_pos
    have h23_28 : (23 / 4 : ℝ) * (α * (A.card : ℝ)) < 7 * (α * (A.card : ℝ)) := by nlinarith
    linarith
  have hA_eq : (A.filter fun i ↦ CStar i = cMax).card +
      (A.filter fun i ↦ CStar i ≠ cMax).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun i ↦ CStar i = cMax)
  have hmaj : A.card < 2 * (A.filter fun i ↦ CStar i = cMax).card := by
    have himp_half : ((A.filter fun i ↦ CStar i ≠ cMax).card : ℝ) < (1 / 2 : ℝ) * (A.card : ℝ) := by
      have : α * (A.card : ℝ) < (1 / 2 : ℝ) * (A.card : ℝ) := by
        exact mul_lt_mul_of_pos_right hα1 (Nat.cast_pos.mpr hA_pos)
      linarith
    have himp_nat : 2 * (A.filter fun i ↦ CStar i ≠ cMax).card < A.card := by
      have : ((2 * (A.filter fun i ↦ CStar i ≠ cMax).card : ℕ) : ℝ) < ((A.card : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    omega
  refine ⟨cMax, ?_, himp_real⟩
  rw [isClusterLabel_iff, ha_eq]
  exact hmaj

end OneShotClustering

end Papers.arxiv_2210_11538

end
