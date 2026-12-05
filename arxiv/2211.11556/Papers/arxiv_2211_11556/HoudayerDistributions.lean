module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11556.HoudayerClusters
public import PaperLib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Tactic.FinCases

/-!
# Generalized Houdayer Distributions, Subset-Sum DP, and Hamming-Distance Normalization

Formalization of the generalized Houdayer cluster-selection distributions (original Eq. (5),
uniform cluster combination Eq. (6), and uniform Hamming distance Eq. (7) with its Remark B.1
normalization repair and Remark B.2 complement symmetry), pushforward transition probabilities,
and Appendix B subset-sum dynamic programming algorithm from `arXiv:2211.11556v1`, proved in Lean
under standard Lean axioms.

## Main declarations
- **Cluster flip counts & Hamming slices**: `clusterFlipCount`, `clusterFlipCount_add_sdiff`,
  `hammingDistance_houdayerMove_fst_eq_clusterFlipCount`, `flipsBucket`, `mem_flipsBucket_iff`,
  `flipsBucket_compl_equiv`, `card_flipsBucket_sub`, `achievableFlips`, `mem_achievableFlips_iff`,
  `zero_mem_achievableFlips`, `achievableFlips_nonempty`, `clusterFlipCount_mem_achievableFlips`,
  `clusterFlipCount_mem_achievableFlips_iff`.
- **Original Houdayer distribution (Eq. (5))**: `origDist`, `origDist_singleton`,
  `origDist_eq_zero_of_card_ne_one`, `origDist_nonneg`, `sum_powerset_origDist_eq_one`,
  `isProbDist_origDist`, `origTransitionProb`, `origTransitionProb_move_singleton`,
  `origTransitionProb_self_eq_zero`, `sum_origTransitionProb_eq_one`.
- **UCC distribution (Eq. (6))**: `uccDist`, `uccDist_nonneg`, `sum_powerset_uccDist_eq_one`,
  `isProbDist_uccDist`, `uccTransitionProb`, `uccTransitionProb_apply`,
  `sum_uccTransitionProb_eq_one`.
- **UHD distribution (Eq. (7), Remark B.1 & B.2)**: `uhdDistLiteral`,
  `erratum_uhd_eq7_not_prob_dist`, `uhdDist`, `uhdDist_nonneg`, `sum_flipsBucket_uhdDist_eq`,
  `sum_powerset_uhdDist_eq_one`, `isProbDist_uhdDist`,
  `uhdDist_eq_uhdDistLiteral_of_achievableFlips_eq_range`, `uhdDist_sdiff`.
- **Appendix B subset-sum DP & Fig. 9 witness**: `dpCount`, `dpEntry`, `dpEntry_succ_row`,
  `dpCount_eq_length_sublists_filter`, `dpCount_map_card_eq_card_flipsBucket`, `dpCount_symm`,
  `dpTableWork`, `dpClusterWork`, `dpClusterWork_le_sq`, `dpTracebackFrom`, `dpTraceback`,
  `dpTraceback_sublist`, `dpTraceback_sum`, `dpTracebackPath`, `dpTracebackPath_length`,
  `fig9_dpTable_and_traceback`, `witnessGraph6`, `witnessGraph6_properties`.

## Source correspondence
In `houdayer_moves/generalized_houdayer_move.tex` (Section 4.1–4.2,
`arXiv:2211.11556v1`):
- Eq. (5) `\label{equation:original_houdayer_distribution}`: `origDist`, `origDist_singleton`,
  `sum_powerset_origDist_eq_one`, `isProbDist_origDist`, `origTransitionProb`,
  `origTransitionProb_move_singleton`, `origTransitionProb_self_eq_zero`,
  `sum_origTransitionProb_eq_one`.
- Eq. (6) `\label{equation:extended_houdayer_distribution}`: `uccDist`,
  `sum_powerset_uccDist_eq_one`, `isProbDist_uccDist`, `uccTransitionProb`,
  `uccTransitionProb_apply`.
- Eq. (7) `\label{equation:uhd_distribution}`: `uhdDistLiteral`, `erratum_uhd_eq7_not_prob_dist`,
  `uhdDist`, `sum_flipsBucket_uhdDist_eq`, `sum_powerset_uhdDist_eq_one`, `isProbDist_uhdDist`,
  `uhdDist_eq_uhdDistLiteral_of_achievableFlips_eq_range`.
- Section 4.2 complexity $O(|V|^2)$: `dpClusterWork`, `dpClusterWork_le_sq`.

In `tail/appendix.tex` (`\label{appendix:optimal_mcmc_houdayer}`,
and `\label{fig:table_optimal_mcmc_move}` / `images/cropped_table.pdf`):
- DP table $A_{i,j}$ and Remark B.1 ($J$): `dpCount`, `dpEntry`, `dpEntry_succ_row`,
  `dpCount_eq_length_sublists_filter`, `dpCount_map_card_eq_card_flipsBucket`, `dpTableWork`,
  `achievableFlips`, `uhdDist`.
- Remark B.2 (complement symmetry): `flipsBucket_compl_equiv`, `card_flipsBucket_sub`,
  `uhdDist_sdiff`, `dpCount_symm`.
- Traceback ($O(k)$ steps) & Fig. 9 example: `dpTraceback`, `dpTraceback_sublist`,
  `dpTraceback_sum`, `dpTracebackPath`, `dpTracebackPath_length`, `fig9_dpTable_and_traceback`,
  `witnessGraph6`, `witnessGraph6_properties`.

Here `uhdDist` normalizes by `(achievableFlips C).card` (`|J|`, following Remark B.1) rather
than `l + 1`, yielding a valid probability distribution (`sum_powerset_uhdDist_eq_one`,
`isProbDist_uhdDist`) that agrees with `uhdDistLiteral` whenever all $i \le l$ are achievable
(`uhdDist_eq_uhdDistLiteral_of_achievableFlips_eq_range`); see `README.md ## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_11556

open Finset SimpleGraph ProbabilityTheory

/-! ### Cluster flip counts and Hamming-flip slices -/

section ClusterFlipsAndBuckets

/-- Total number of sites covered by a finite collection of clusters `T`, i.e.
$\sum_{C \in T} |C|$. -/
def clusterFlipCount {V : Type*} (T : Finset (Finset V)) : ℕ :=
  ∑ C ∈ T, C.card

/-- Definitional unfolding of `clusterFlipCount`. -/
theorem clusterFlipCount_def {V : Type*} (T : Finset (Finset V)) :
    clusterFlipCount T = ∑ C ∈ T, C.card := rfl

/-- The empty collection covers zero sites. -/
@[simp, grind =] theorem clusterFlipCount_empty {V : Type*} :
    clusterFlipCount (∅ : Finset (Finset V)) = 0 := by simp [clusterFlipCount_def]

/-- A singleton collection `{C}` covers `C.card` sites. -/
@[simp, grind =] theorem clusterFlipCount_singleton {V : Type*} (C : Finset V) :
    clusterFlipCount ({C} : Finset (Finset V)) = C.card := by simp [clusterFlipCount_def]

/-- Inserting a fresh cluster `C ∉ T` adds `C.card` to `clusterFlipCount`. -/
theorem clusterFlipCount_insert {V : Type*} [DecidableEq V] {C : Finset V}
    {T : Finset (Finset V)} (hC : C ∉ T) :
    clusterFlipCount (insert C T) = C.card + clusterFlipCount T := by
  simp only [clusterFlipCount_def, Finset.sum_insert hC]

/-- Monotonicity of `clusterFlipCount` under subset inclusion. -/
theorem clusterFlipCount_le_of_subset {V : Type*} {T S : Finset (Finset V)} (hTS : T ⊆ S) :
    clusterFlipCount T ≤ clusterFlipCount S :=
  Finset.sum_le_sum_of_subset hTS

/-- Partitioning `C` into `T` and `C \ T` splits `clusterFlipCount C` additively. -/
theorem clusterFlipCount_add_sdiff {V : Type*} [DecidableEq V] {T C : Finset (Finset V)}
    (hT : T ⊆ C) :
    clusterFlipCount T + clusterFlipCount (C \ T) = clusterFlipCount C := by
  simp only [clusterFlipCount_def]; rw [add_comm]; exact Finset.sum_sdiff hT

/-- For any `T ⊆ houdayerClusters G p`, `clusterFlipCount T = (T.biUnion id).card`. -/
theorem clusterFlipCount_eq_card_biUnion {V α : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : (V → α) × (V → α)} {T : Finset (Finset V)}
    (hT : T ⊆ houdayerClusters G p) :
    clusterFlipCount T = (T.biUnion id).card := by
  have hdisj : (T : Set (Finset V)).PairwiseDisjoint id := fun _ h₁ _ h₂ hne ↦
    disjoint_of_mem_houdayerClusters (hT h₁) (hT h₂) hne
  rw [Finset.card_biUnion hdisj, clusterFlipCount_def]; rfl

/-- For `T ⊆ houdayerClusters G p`, the Hamming distance between `p.1` and `(houdayerMove p T).1`
equals `clusterFlipCount T`. -/
theorem hammingDistance_houdayerMove_fst_eq_clusterFlipCount {V α : Type*} [Fintype V]
    [DecidableEq α] {G : SimpleGraph V} {p : (V → α) × (V → α)}
    {T : Finset (Finset V)} (hT : T ⊆ houdayerClusters G p) :
    hammingDistance p.1 (houdayerMove p T).1 = clusterFlipCount T := by
  classical
  rw [hammingDistance_def, clusterFlipCount_eq_card_biUnion hT]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, houdayerMove_fst_apply]
  constructor
  · intro hne; by_contra hi; simp only [hi, ↓reduceIte, ne_self_iff_false] at hne
  · intro hi; simp only [hi, ↓reduceIte]
    obtain ⟨C, hCT, hiC⟩ := Finset.mem_biUnion.mp hi
    exact ne_of_mem_houdayerClusters (hT hCT) hiC

/-- Slice $\mathcal{S}_i = \{T \subseteq \mathcal{C} : \sum_{C \in T} |C| = i\}$ of cluster
combinations covering exactly `i` sites. -/
def flipsBucket {V : Type*} (C : Finset (Finset V)) (i : ℕ) : Finset (Finset (Finset V)) :=
  C.powerset.filter (fun T ↦ clusterFlipCount T = i)

/-- Definitional unfolding of `flipsBucket`. -/
theorem flipsBucket_def {V : Type*} (C : Finset (Finset V)) (i : ℕ) :
    flipsBucket C i = C.powerset.filter (fun T ↦ clusterFlipCount T = i) := rfl

/-- Membership characterization for `flipsBucket C i`. -/
@[simp, grind =] theorem mem_flipsBucket_iff {V : Type*} (C : Finset (Finset V)) (i : ℕ)
    (T : Finset (Finset V)) :
    T ∈ flipsBucket C i ↔ T ⊆ C ∧ clusterFlipCount T = i := by
  simp [flipsBucket_def]

/-- For `i > clusterFlipCount C`, the slice `flipsBucket C i` is empty. -/
theorem flipsBucket_eq_empty_of_gt {V : Type*} {C : Finset (Finset V)} {i : ℕ}
    (hi : clusterFlipCount C < i) : flipsBucket C i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro T hT
  obtain ⟨hTC, hsum⟩ := (mem_flipsBucket_iff C i T).mp hT
  have hle := clusterFlipCount_le_of_subset hTC; omega

/-- The empty combination `∅` always belongs to `flipsBucket C 0`. -/
theorem empty_mem_flipsBucket_zero {V : Type*} (C : Finset (Finset V)) :
    ∅ ∈ flipsBucket C 0 :=
  (mem_flipsBucket_iff C 0 ∅).mpr ⟨Finset.empty_subset C, clusterFlipCount_empty⟩

/-- The slice `flipsBucket C 0` is always nonempty. -/
theorem flipsBucket_zero_nonempty {V : Type*} (C : Finset (Finset V)) :
    (flipsBucket C 0).Nonempty := ⟨∅, empty_mem_flipsBucket_zero C⟩

/-- The full collection `C` always belongs to `flipsBucket C (clusterFlipCount C)`. -/
theorem self_mem_flipsBucket {V : Type*} (C : Finset (Finset V)) :
    C ∈ flipsBucket C (clusterFlipCount C) :=
  (mem_flipsBucket_iff C (clusterFlipCount C) C).mpr ⟨Subset.rfl, rfl⟩

/-- If `T ⊆ C`, then `flipsBucket C (clusterFlipCount T)` has positive cardinality. -/
theorem card_flipsBucket_pos_of_subset {V : Type*} {C T : Finset (Finset V)} (hT : T ⊆ C) :
    0 < (flipsBucket C (clusterFlipCount T)).card :=
  Finset.card_pos.mpr ⟨T, (mem_flipsBucket_iff C _ T).mpr ⟨hT, rfl⟩⟩

/-- Distinct flip counts give pairwise disjoint slices `flipsBucket C i`. -/
theorem pairwiseDisjoint_flipsBucket {V : Type*} (C : Finset (Finset V)) :
    (Set.univ : Set ℕ).PairwiseDisjoint (flipsBucket C) := by
  intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro T hTi hTj; rw [mem_flipsBucket_iff] at hTi hTj; exact hij (hTi.2.symm.trans hTj.2)

/-- The slices `flipsBucket C i` for `i ≤ clusterFlipCount C` partition `C.powerset`. -/
theorem biUnion_range_flipsBucket_eq_powerset {V : Type*} [DecidableEq V]
    (C : Finset (Finset V)) :
    (Finset.range (clusterFlipCount C + 1)).biUnion (flipsBucket C) = C.powerset := by
  ext T; simp only [Finset.mem_biUnion, Finset.mem_range, mem_flipsBucket_iff, Finset.mem_powerset]
  exact ⟨fun ⟨_, _, hTC, _⟩ ↦ hTC,
    fun hTC ↦ ⟨clusterFlipCount T, Nat.lt_succ_of_le (clusterFlipCount_le_of_subset hTC), hTC, rfl⟩⟩

/-- Complement bijection $T \mapsto \mathcal{C} \setminus T$ between $\mathcal{S}_i$ and
$\mathcal{S}_{l - i}$ for $0 \le i \le l = \sum_{D \in \mathcal{C}} |D|$. -/
def flipsBucket_compl_equiv {V : Type*} [DecidableEq V] (C : Finset (Finset V)) {i : ℕ}
    (hi : i ≤ clusterFlipCount C) :
    flipsBucket C i ≃ flipsBucket C (clusterFlipCount C - i) where
  toFun T := ⟨C \ T.1, by
    obtain ⟨hTC, hTi⟩ := (mem_flipsBucket_iff C i T.1).mp T.2
    have hadd := clusterFlipCount_add_sdiff hTC
    exact (mem_flipsBucket_iff C (clusterFlipCount C - i) (C \ T.1)).mpr
      ⟨Finset.sdiff_subset, by omega⟩⟩
  invFun U := ⟨C \ U.1, by
    obtain ⟨hUC, hUi⟩ := (mem_flipsBucket_iff C (clusterFlipCount C - i) U.1).mp U.2
    have hadd := clusterFlipCount_add_sdiff hUC
    exact (mem_flipsBucket_iff C i (C \ U.1)).mpr ⟨Finset.sdiff_subset, by omega⟩⟩
  left_inv T := Subtype.ext (Finset.sdiff_sdiff_eq_self ((mem_flipsBucket_iff C i T.1).mp T.2).1)
  right_inv U := Subtype.ext
    (Finset.sdiff_sdiff_eq_self ((mem_flipsBucket_iff C (clusterFlipCount C - i) U.1).mp U.2).1)

/-- Forward evaluation of `flipsBucket_compl_equiv` on the underlying finset. -/
@[simp, grind =] theorem flipsBucket_compl_equiv_apply {V : Type*} [DecidableEq V]
    (C : Finset (Finset V)) {i : ℕ} (hi : i ≤ clusterFlipCount C) (T : flipsBucket C i) :
    (flipsBucket_compl_equiv C hi T : Finset (Finset V)) = C \ T.1 := rfl

/-- Inverse evaluation of `flipsBucket_compl_equiv` on the underlying finset. -/
@[simp, grind =] theorem flipsBucket_compl_equiv_symm_apply {V : Type*} [DecidableEq V]
    (C : Finset (Finset V)) {i : ℕ} (hi : i ≤ clusterFlipCount C)
    (U : flipsBucket C (clusterFlipCount C - i)) :
    ((flipsBucket_compl_equiv C hi).symm U : Finset (Finset V)) = C \ U.1 := rfl

/-- Cardinality symmetry of flip-count slices: $|\mathcal{S}_{l - i}| = |\mathcal{S}_i|$ for
$i \le l$. -/
theorem card_flipsBucket_sub {V : Type*} (C : Finset (Finset V)) {i : ℕ}
    (hi : i ≤ clusterFlipCount C) :
    (flipsBucket C (clusterFlipCount C - i)).card = (flipsBucket C i).card := by
  classical
  simpa only [Fintype.card_coe] using (Fintype.card_congr (flipsBucket_compl_equiv C hi)).symm

/-- Inductive cardinality recurrence for inserting a fresh cluster `D ∉ C` into `flipsBucket`. -/
theorem card_flipsBucket_insert {V : Type*} [DecidableEq V] {D : Finset V}
    {C : Finset (Finset V)} (hD : D ∉ C) (j : ℕ) :
    (flipsBucket (insert D C) j).card =
      (flipsBucket C j).card + (if D.card ≤ j then (flipsBucket C (j - D.card)).card else 0) := by
  let S₀ : Finset (Finset (Finset V)) := flipsBucket C j
  let S₁ : Finset (Finset (Finset V)) :=
    if D.card ≤ j then (flipsBucket C (j - D.card)).image (insert D) else ∅
  have hpart : flipsBucket (insert D C) j = S₀ ∪ S₁ := by
    ext T; simp only [mem_flipsBucket_iff, Finset.mem_union, S₀, S₁]; constructor
    · rintro ⟨hTC, hsum⟩
      by_cases hDT : D ∈ T
      · right
        have hsub : T.erase D ⊆ C := fun X hX ↦
          (Finset.mem_insert.mp (hTC (Finset.mem_of_mem_erase hX))).elim
            (fun hXD ↦ absurd (hXD ▸ hX) (Finset.notMem_erase D T)) id
        have hsum_ins : D.card + clusterFlipCount (T.erase D) = j := by
          rw [← clusterFlipCount_insert (Finset.notMem_erase D T), Finset.insert_erase hDT, hsum]
        have hle : D.card ≤ j := by omega
        simp only [hle, ↓reduceIte, Finset.mem_image, mem_flipsBucket_iff]
        exact ⟨T.erase D, ⟨hsub, by omega⟩, Finset.insert_erase hDT⟩
      · left
        exact ⟨fun X hX ↦ (Finset.mem_insert.mp (hTC hX)).elim
          (fun hXD ↦ absurd (hXD ▸ hX) hDT) id, hsum⟩
    · rintro (⟨hTC, hsum⟩ | hmem)
      · exact ⟨hTC.trans (Finset.subset_insert D C), hsum⟩
      · split_ifs at hmem with hle
        · rcases Finset.mem_image.mp hmem with ⟨U, hU, rfl⟩
          rw [mem_flipsBucket_iff] at hU
          have hDU : D ∉ U := fun h ↦ hD (hU.1 h)
          refine ⟨Finset.insert_subset_insert D hU.1, ?_⟩
          rw [clusterFlipCount_insert hDU, hU.2]; omega
        · simp at hmem
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]; intro T hT₀ hT₁
    rw [mem_flipsBucket_iff] at hT₀; dsimp only [S₁] at hT₁
    split_ifs at hT₁ with hle
    · rcases Finset.mem_image.mp hT₁ with ⟨U, _, rfl⟩
      exact hD (hT₀.1 (Finset.mem_insert_self D U))
    · simp at hT₁
  have hcard₁ : S₁.card = if D.card ≤ j then (flipsBucket C (j - D.card)).card else 0 := by
    dsimp only [S₁]; split_ifs with hle
    · refine Finset.card_image_of_injOn fun U₁ hU₁ U₂ hU₂ heq ↦ ?_
      have hDU₁ : D ∉ U₁ := fun h ↦ hD (((mem_flipsBucket_iff C _ U₁).mp hU₁).1 h)
      have hDU₂ : D ∉ U₂ := fun h ↦ hD (((mem_flipsBucket_iff C _ U₂).mp hU₂).1 h)
      simpa [Finset.erase_insert hDU₁, Finset.erase_insert hDU₂] using
        congrArg (fun S ↦ S.erase D) heq
    · rfl
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard₁]

/-- Set of achievable flip counts $J = \{i \in \{0, \dots, l\} : \mathcal{S}_i \neq \emptyset\}$
from Remark B.1. -/
def achievableFlips {V : Type*} (C : Finset (Finset V)) : Finset ℕ :=
  (Finset.range (clusterFlipCount C + 1)).filter (fun i ↦ (flipsBucket C i).Nonempty)

/-- Definitional unfolding of `achievableFlips`. -/
theorem achievableFlips_def {V : Type*} (C : Finset (Finset V)) :
    achievableFlips C =
      (Finset.range (clusterFlipCount C + 1)).filter (fun i ↦ (flipsBucket C i).Nonempty) := rfl

/-- Membership in `achievableFlips C` holds iff `flipsBucket C i` is nonempty. -/
@[simp, grind =] theorem mem_achievableFlips_iff_nonempty {V : Type*} (C : Finset (Finset V))
    (i : ℕ) : i ∈ achievableFlips C ↔ (flipsBucket C i).Nonempty := by
  simp only [achievableFlips_def, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨T, hT⟩
  exact Nat.lt_succ_of_le (((mem_flipsBucket_iff C i T).mp hT).2.symm.trans_le
    (clusterFlipCount_le_of_subset ((mem_flipsBucket_iff C i T).mp hT).1))

/-- Membership in `achievableFlips C` holds iff there exists `T ⊆ C` with
`clusterFlipCount T = i`. -/
theorem mem_achievableFlips_iff {V : Type*} (C : Finset (Finset V)) (i : ℕ) :
    i ∈ achievableFlips C ↔ ∃ T ⊆ C, clusterFlipCount T = i := by
  rw [mem_achievableFlips_iff_nonempty]
  exact ⟨fun ⟨T, hT⟩ ↦ ⟨T, (mem_flipsBucket_iff C i T).mp hT⟩,
    fun ⟨T, hT⟩ ↦ ⟨T, (mem_flipsBucket_iff C i T).mpr hT⟩⟩

/-- Zero is always an achievable flip count. -/
theorem zero_mem_achievableFlips {V : Type*} (C : Finset (Finset V)) :
    0 ∈ achievableFlips C :=
  (mem_achievableFlips_iff_nonempty C 0).mpr (flipsBucket_zero_nonempty C)

/-- `achievableFlips C` is always nonempty. -/
theorem achievableFlips_nonempty {V : Type*} (C : Finset (Finset V)) :
    (achievableFlips C).Nonempty := ⟨0, zero_mem_achievableFlips C⟩

/-- If `T ⊆ C`, then `clusterFlipCount T` belongs to `achievableFlips C`. -/
theorem clusterFlipCount_mem_achievableFlips {V : Type*} {C T : Finset (Finset V)} (hT : T ⊆ C) :
    clusterFlipCount T ∈ achievableFlips C :=
  (mem_achievableFlips_iff C _).mpr ⟨T, hT, rfl⟩

/-- `clusterFlipCount T ∈ achievableFlips C` iff some subset `S ⊆ C` has the same flip count as
`T`. -/
theorem clusterFlipCount_mem_achievableFlips_iff {V : Type*} (C T : Finset (Finset V)) :
    clusterFlipCount T ∈ achievableFlips C ↔ ∃ S ⊆ C, clusterFlipCount S = clusterFlipCount T :=
  mem_achievableFlips_iff C (clusterFlipCount T)

/-- Complement symmetry on `achievableFlips`: if `i ∈ achievableFlips C`, then
`clusterFlipCount C - i ∈ achievableFlips C`. -/
theorem sub_mem_achievableFlips_of_mem {V : Type*} {C : Finset (Finset V)} {i : ℕ}
    (hi : i ∈ achievableFlips C) : clusterFlipCount C - i ∈ achievableFlips C := by
  classical
  have hi_le : i ≤ clusterFlipCount C := by
    rw [achievableFlips_def, Finset.mem_filter, Finset.mem_range] at hi; omega
  rw [mem_achievableFlips_iff_nonempty, ← Finset.card_pos, card_flipsBucket_sub C hi_le,
    Finset.card_pos]
  exact (mem_achievableFlips_iff_nonempty C i).mp hi

/-- Partitioning `C.powerset` over `achievableFlips C`. -/
theorem biUnion_achievableFlips_flipsBucket_eq_powerset {V : Type*} [DecidableEq V]
    (C : Finset (Finset V)) :
    (achievableFlips C).biUnion (flipsBucket C) = C.powerset := by
  ext T
  simp only [Finset.mem_biUnion, mem_achievableFlips_iff_nonempty, mem_flipsBucket_iff,
    Finset.mem_powerset]
  exact ⟨fun ⟨_, _, hTC, _⟩ ↦ hTC,
    fun hTC ↦ ⟨clusterFlipCount T, ⟨T, (mem_flipsBucket_iff C _ T).mpr ⟨hTC, rfl⟩⟩, hTC, rfl⟩⟩

end ClusterFlipsAndBuckets

/-! ### Eq. (5): Original Houdayer distribution and pushforward transition probabilities -/

section OriginalHoudayerDistribution

/-- Original Houdayer distribution Eq. (5) over cluster combinations `T`: supported on
`T ∈ (houdayerClusters G p).powerset` with `T.card = 1`, where it equals
`clusterFlipCount T / ∑ S ∈ (houdayerClusters G p).powerset with S.card = 1, clusterFlipCount S`. -/
noncomputable def origDist {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  if T ∈ (houdayerClusters G p).powerset ∧ T.card = 1 then
    (clusterFlipCount T : ℝ) /
      ((∑ S ∈ (houdayerClusters G p).powerset.filter (fun S ↦ S.card = 1),
        clusterFlipCount S : ℕ) : ℝ)
  else 0

/-- Definitional unfolding of `origDist`. -/
theorem origDist_def {V α : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) :
    origDist G p T =
      if T ∈ (houdayerClusters G p).powerset ∧ T.card = 1 then
        (clusterFlipCount T : ℝ) /
          ((∑ S ∈ (houdayerClusters G p).powerset.filter (fun S ↦ S.card = 1),
            clusterFlipCount S : ℕ) : ℝ)
      else 0 := by
  classical
  dsimp only [origDist]
  exact congrArg (fun inst ↦ @ite ℝ (T ∈ (houdayerClusters G p).powerset ∧ T.card = 1) inst _ 0)
    (Subsingleton.elim _ _)

/-- Evaluation of `origDist` when `T ∈ (houdayerClusters G p).powerset` and `T.card = 1`. -/
@[simp, grind =] theorem origDist_apply_of_mem {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ∈ (houdayerClusters G p).powerset) (hcard : T.card = 1) :
    origDist G p T =
      (clusterFlipCount T : ℝ) /
        ((∑ S ∈ (houdayerClusters G p).powerset.filter (fun S ↦ S.card = 1),
          clusterFlipCount S : ℕ) : ℝ) := by
  classical rw [origDist_def]; simp [hT, hcard]

/-- `origDist` vanishes whenever `T.card ≠ 1`. -/
theorem origDist_eq_zero_of_card_ne_one {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {T : Finset (Finset V)} (hcard : T.card ≠ 1) :
    origDist G p T = 0 := by
  classical rw [origDist_def]; simp [hcard]

/-- `origDist` vanishes outside `(houdayerClusters G p).powerset`. -/
theorem origDist_eq_zero_of_notMem {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ∉ (houdayerClusters G p).powerset) : origDist G p T = 0 := by
  classical rw [origDist_def]; simp [hT]

private lemma filter_powerset_card_one {V : Type*} [DecidableEq V] (C : Finset (Finset V)) :
    C.powerset.filter (fun S ↦ S.card = 1) = C.image (fun D ↦ ({D} : Finset (Finset V))) := by
  ext S; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]; constructor
  · rintro ⟨hS, hcard⟩; obtain ⟨D, rfl⟩ := Finset.card_eq_one.mp hcard
    exact ⟨D, hS (Finset.mem_singleton_self D), rfl⟩
  · rintro ⟨D, hD, rfl⟩; exact ⟨Finset.singleton_subset_iff.mpr hD, Finset.card_singleton D⟩

private lemma sum_filter_card_one_clusterFlipCount {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    ∑ S ∈ (houdayerClusters G p).powerset.filter (fun S ↦ S.card = 1), clusterFlipCount S =
      ∑ C ∈ houdayerClusters G p, C.card := by
  classical
  rw [filter_powerset_card_one, Finset.sum_image (fun C₁ _ C₂ _ h ↦ Finset.singleton_injective h)]
  exact Finset.sum_congr rfl fun C _ ↦ clusterFlipCount_singleton C

/-- On any singleton `{C}` with `C ∈ houdayerClusters G p`, `origDist G p {C}` coincides with
`origClusterSelectProb G p C`. -/
theorem origDist_singleton {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {C : Finset V} (hC : C ∈ houdayerClusters G p) :
    origDist G p {C} = origClusterSelectProb G p C := by
  rw [origDist_apply_of_mem G p (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hC))
      (Finset.card_singleton C),
    clusterFlipCount_singleton, sum_filter_card_one_clusterFlipCount,
    origClusterSelectProb_apply]

/-- Every value of `origDist G p T` is nonnegative. -/
theorem origDist_nonneg {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) : 0 ≤ origDist G p T := by
  classical rw [origDist_def]; split_ifs <;> positivity

/-- Whenever `p.1 ≠ p.2`, the weights `origDist G p T` sum to `1` over
`(houdayerClusters G p).powerset`. -/
theorem sum_powerset_origDist_eq_one {V α : Type*} [Fintype V] (G : SimpleGraph V)
    {p : (V → α) × (V → α)} (hp : p.1 ≠ p.2) :
    ∑ T ∈ (houdayerClusters G p).powerset, origDist G p T = 1 := by
  classical
  have hsplit : ∑ T ∈ (houdayerClusters G p).powerset, origDist G p T =
      ∑ T ∈ (houdayerClusters G p).powerset.filter (fun S ↦ S.card = 1), origDist G p T := by
    rw [← Finset.sum_filter_add_sum_filter_not ((houdayerClusters G p).powerset)
      (fun S ↦ S.card = 1)]
    have hzero : ∑ T ∈ (houdayerClusters G p).powerset.filter (fun S ↦ ¬ S.card = 1),
        origDist G p T = 0 :=
      Finset.sum_eq_zero fun T hT ↦ origDist_eq_zero_of_card_ne_one G p (Finset.mem_filter.mp hT).2
    rw [hzero, add_zero]
  rw [hsplit, filter_powerset_card_one,
    Finset.sum_image (fun C₁ _ C₂ _ h ↦ Finset.singleton_injective h),
    Finset.sum_congr rfl fun C hC ↦ origDist_singleton G p hC]
  exact sum_origClusterSelectProb_eq_one G hp

/-- Whenever `p.1 ≠ p.2`, `origDist G p` is a probability distribution on
`{T : Finset (Finset V) // T ∈ (houdayerClusters G p).powerset}`. -/
theorem isProbDist_origDist {V α : Type*} [Fintype V] (G : SimpleGraph V)
    {p : (V → α) × (V → α)} (hp : p.1 ≠ p.2) :
    ProbabilityTheory.IsProbDist
      (fun T : {T : Finset (Finset V) // T ∈ (houdayerClusters G p).powerset} ↦
        origDist G p T.1) :=
  isProbDist_iff.mpr ⟨fun T ↦ origDist_nonneg G p T.1, by
    rw [Finset.sum_coe_sort ((houdayerClusters G p).powerset) (origDist G p)]
    exact sum_powerset_origDist_eq_one G hp⟩

/-- Pushforward transition probability from `p` to `q` induced by `origDist G p` via
`houdayerMove p`. -/
noncomputable def origTransitionProb {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p q : (V → α) × (V → α)) : ℝ :=
  let _ : DecidableEq ((V → α) × (V → α)) := Classical.decEq _
  ∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ houdayerMove p T = q), origDist G p T

/-- Definitional unfolding of `origTransitionProb`. -/
theorem origTransitionProb_def {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq ((V → α) × (V → α))] (p q : (V → α) × (V → α)) :
    origTransitionProb G p q =
      ∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ houdayerMove p T = q),
        origDist G p T := by
  classical
  dsimp only [origTransitionProb]; congr 1
  exact congrArg (fun inst ↦ @Finset.filter _ (fun T ↦ houdayerMove p T = q) inst _)
    (Subsingleton.elim _ _)

/-- Every pushforward transition weight `origTransitionProb G p q` is nonnegative. -/
theorem origTransitionProb_nonneg {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p q : (V → α) × (V → α)) : 0 ≤ origTransitionProb G p q := by
  classical rw [origTransitionProb_def]; exact Finset.sum_nonneg fun T _ ↦ origDist_nonneg G p T

/-- For any `T ∈ (houdayerClusters G p).powerset`, `origTransitionProb G p (houdayerMove p T)`
equals `origDist G p T`. -/
theorem origTransitionProb_move_of_mem {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ∈ (houdayerClusters G p).powerset) :
    origTransitionProb G p (houdayerMove p T) = origDist G p T := by
  classical
  rw [origTransitionProb_def]
  have hfilt : (houdayerClusters G p).powerset.filter
      (fun S ↦ houdayerMove p S = houdayerMove p T) = {T} := by
    ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hS, heq⟩ ↦ houdayerMove_injOn_powerset G p hS hT heq,
      fun hST ↦ by subst hST; exact ⟨hT, rfl⟩⟩
  rw [hfilt, Finset.sum_singleton]

/-- Pushing `origDist` forward to a single-cluster move `houdayerMove p {C}` recovers
`origClusterSelectProb G p C`. -/
theorem origTransitionProb_move_singleton {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {C : Finset V} (hC : C ∈ houdayerClusters G p) :
    origTransitionProb G p (houdayerMove p {C}) = origClusterSelectProb G p C := by
  rw [origTransitionProb_move_of_mem G p
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hC)),
    origDist_singleton G p hC]

/-- The original Houdayer move assigns zero transition probability to staying at `p`. -/
theorem origTransitionProb_self_eq_zero {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) : origTransitionProb G p p = 0 := by
  nth_rw 2 [← houdayerMove_empty p]
  rw [origTransitionProb_move_of_mem G p (Finset.empty_mem_powerset _)]
  exact origDist_eq_zero_of_card_ne_one G p (by simp)

/-- Whenever `p.1 ≠ p.2`, the pushforward transition probabilities `origTransitionProb G p q` sum
to `1` over `origReachablePairs G p`. -/
theorem sum_origTransitionProb_eq_one {V α : Type*} [Fintype V] (G : SimpleGraph V)
    {p : (V → α) × (V → α)} (hp : p.1 ≠ p.2) :
    ∑ q ∈ origReachablePairs G p, origTransitionProb G p q = 1 := by
  classical
  have hp_notMem : p ∉ (houdayerClusters G p).image (fun C ↦ houdayerMove p {C}) := by
    rw [Finset.mem_image]; rintro ⟨C, hC, heq⟩
    exact Finset.singleton_ne_empty C (houdayerMove_injOn_powerset G p
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hC))
      (Finset.empty_mem_powerset _) (heq.trans (houdayerMove_empty p).symm))
  have hinj : Set.InjOn (fun C ↦ houdayerMove p {C}) (houdayerClusters G p) := by
    intro C₁ hC₁ C₂ hC₂ heq
    exact Finset.singleton_injective (houdayerMove_injOn_powerset G p
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hC₁))
      (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hC₂)) heq)
  rw [origReachablePairs_def, Finset.sum_insert hp_notMem, origTransitionProb_self_eq_zero,
    zero_add, Finset.sum_image hinj,
    Finset.sum_congr rfl fun C hC ↦ origTransitionProb_move_singleton G p hC]
  exact sum_origClusterSelectProb_eq_one G hp

end OriginalHoudayerDistribution

/-! ### Eq. (6): Uniform Cluster Combination (UCC) distribution -/

section UCCDistribution

/-- Uniform Cluster Combination (UCC) distribution Eq. (6): assigns probability
`1 / 2 ^ (houdayerClusters G p).card` to every `T ∈ (houdayerClusters G p).powerset` and `0`
otherwise. -/
noncomputable def uccDist {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  if T ∈ (houdayerClusters G p).powerset then (1 : ℝ) / (2 : ℝ) ^ (houdayerClusters G p).card
  else 0

/-- Definitional unfolding of `uccDist`. -/
theorem uccDist_def {V α : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) :
    uccDist G p T =
      if T ∈ (houdayerClusters G p).powerset then
        (1 : ℝ) / (2 : ℝ) ^ (houdayerClusters G p).card
      else 0 := by
  classical
  dsimp only [uccDist]
  exact congrArg (fun inst ↦ @ite ℝ (T ∈ (houdayerClusters G p).powerset) inst _ 0)
    (Subsingleton.elim _ _)

/-- Evaluation of `uccDist` for `T ∈ (houdayerClusters G p).powerset`. -/
@[simp, grind =] theorem uccDist_apply_of_mem {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ∈ (houdayerClusters G p).powerset) :
    uccDist G p T = (1 : ℝ) / (2 : ℝ) ^ (houdayerClusters G p).card := by
  classical simp [uccDist_def, hT]

/-- `uccDist` vanishes outside `(houdayerClusters G p).powerset`. -/
@[simp, grind =] theorem uccDist_apply_of_notMem {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) {T : Finset (Finset V)}
    (hT : T ∉ (houdayerClusters G p).powerset) : uccDist G p T = 0 := by
  classical simp [uccDist_def, hT]

/-- Every value of `uccDist G p T` is nonnegative. -/
theorem uccDist_nonneg {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) (T : Finset (Finset V)) : 0 ≤ uccDist G p T := by
  classical rw [uccDist_def]; split_ifs <;> positivity

/-- Unconditionally, the UCC weights sum to `1` over `(houdayerClusters G p).powerset`. -/
theorem sum_powerset_uccDist_eq_one {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) :
    ∑ T ∈ (houdayerClusters G p).powerset, uccDist G p T = 1 := by
  rw [Finset.sum_congr rfl fun T hT ↦ uccDist_apply_of_mem G p hT, Finset.sum_const,
    Finset.card_powerset, nsmul_eq_mul]
  push_cast
  exact mul_one_div_cancel (pow_ne_zero _ (by norm_num))

/-- Unconditionally, `uccDist G p` is a probability distribution on
`{T : Finset (Finset V) // T ∈ (houdayerClusters G p).powerset}`. -/
theorem isProbDist_uccDist {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) :
    ProbabilityTheory.IsProbDist
      (fun T : {T : Finset (Finset V) // T ∈ (houdayerClusters G p).powerset} ↦
        uccDist G p T.1) :=
  isProbDist_iff.mpr ⟨fun T ↦ uccDist_nonneg G p T.1, by
    rw [Finset.sum_coe_sort ((houdayerClusters G p).powerset) (uccDist G p)]
    exact sum_powerset_uccDist_eq_one G p⟩

/-- Pushforward transition probability from `p` to `q` induced by `uccDist G p` via
`houdayerMove p`. -/
noncomputable def uccTransitionProb {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p q : (V → α) × (V → α)) : ℝ :=
  let _ : DecidableEq ((V → α) × (V → α)) := Classical.decEq _
  ∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ houdayerMove p T = q), uccDist G p T

/-- Definitional unfolding of `uccTransitionProb`. -/
theorem uccTransitionProb_def {V α : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableEq ((V → α) × (V → α))] (p q : (V → α) × (V → α)) :
    uccTransitionProb G p q =
      ∑ T ∈ (houdayerClusters G p).powerset.filter (fun T ↦ houdayerMove p T = q),
        uccDist G p T := by
  classical
  dsimp only [uccTransitionProb]; congr 1
  exact congrArg (fun inst ↦ @Finset.filter _ (fun T ↦ houdayerMove p T = q) inst _)
    (Subsingleton.elim _ _)

/-- Every pushforward transition weight `uccTransitionProb G p q` is nonnegative. -/
theorem uccTransitionProb_nonneg {V α : Type*} [Fintype V] (G : SimpleGraph V)
    (p q : (V → α) × (V → α)) : 0 ≤ uccTransitionProb G p q := by
  classical rw [uccTransitionProb_def]; exact Finset.sum_nonneg fun T _ ↦ uccDist_nonneg G p T

/-- The UCC pushforward transition probability is uniform equal to
`1 / 2 ^ (houdayerClusters G p).card` over `(houdayerClusters G p).powerset.image (houdayerMove p)`,
and `0` outside it. -/
theorem uccTransitionProb_apply {V α : Type*} [Fintype V]
    [DecidableEq ((V → α) × (V → α))] (G : SimpleGraph V) (p q : (V → α) × (V → α)) :
    uccTransitionProb G p q =
      if q ∈ (houdayerClusters G p).powerset.image (houdayerMove p) then
        (1 : ℝ) / (2 : ℝ) ^ (houdayerClusters G p).card
      else 0 := by
  rw [uccTransitionProb_def]
  by_cases hq : q ∈ (houdayerClusters G p).powerset.image (houdayerMove p)
  · simp only [hq, ↓reduceIte]
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hq
    have hfilt : (houdayerClusters G p).powerset.filter
        (fun S ↦ houdayerMove p S = houdayerMove p T) = {T} := by
      ext S; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun ⟨hS, heq⟩ ↦ houdayerMove_injOn_powerset G p hS hT heq,
        fun hST ↦ by subst hST; exact ⟨hT, rfl⟩⟩
    rw [hfilt, Finset.sum_singleton, uccDist_apply_of_mem G p hT]
  · simp only [hq, ↓reduceIte]
    have hfilt : (houdayerClusters G p).powerset.filter (fun S ↦ houdayerMove p S = q) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro S hS; rw [Finset.mem_filter] at hS
      exact hq (Finset.mem_image.mpr ⟨S, hS.1, hS.2⟩)
    rw [hfilt, Finset.sum_empty]

/-- Sum of `uccTransitionProb G p q` over `(houdayerClusters G p).powerset.image (houdayerMove p)`
equals `1`. -/
theorem sum_uccTransitionProb_eq_one {V α : Type*} [Fintype V]
    [DecidableEq ((V → α) × (V → α))] (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    ∑ q ∈ (houdayerClusters G p).powerset.image (houdayerMove p), uccTransitionProb G p q = 1 := by
  have hsum : ∑ q ∈ (houdayerClusters G p).powerset.image (houdayerMove p),
      uccTransitionProb G p q =
      ∑ _q ∈ (houdayerClusters G p).powerset.image (houdayerMove p),
        (1 : ℝ) / (2 : ℝ) ^ (houdayerClusters G p).card :=
    Finset.sum_congr rfl fun q hq ↦ by simp only [uccTransitionProb_apply, hq, ↓reduceIte]
  rw [hsum, Finset.sum_const, card_image_powerset_houdayerMove, nsmul_eq_mul]
  push_cast
  exact mul_one_div_cancel (pow_ne_zero _ (by norm_num))

/-- `uccTransitionProb G p` restricts to a probability distribution on reachable pairs
`{q // q ∈ (houdayerClusters G p).powerset.image (houdayerMove p)}`. -/
theorem isProbDist_uccTransitionProb_image {V α : Type*} [Fintype V]
    [DecidableEq ((V → α) × (V → α))] (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    ProbabilityTheory.IsProbDist
      (fun q : {q : (V → α) × (V → α) //
          q ∈ (houdayerClusters G p).powerset.image (houdayerMove p)} ↦
        uccTransitionProb G p q.1) :=
  isProbDist_iff.mpr ⟨fun q ↦ uccTransitionProb_nonneg G p q.1, by
    rw [Finset.sum_coe_sort ((houdayerClusters G p).powerset.image (houdayerMove p))
      (uccTransitionProb G p)]
    exact sum_uccTransitionProb_eq_one G p⟩

end UCCDistribution

/-! ### Eq. (7): Literal UHD formula, erratum counterexample, and Remark B.1/B.2 repair -/

section UHDDistributionAndErratum

/-- Literal Eq. (7) UHD expression:
`1 / ((clusterFlipCount C + 1) * (flipsBucket C (clusterFlipCount T)).card)` for
`T ∈ C.powerset` and `0` otherwise. -/
noncomputable def uhdDistLiteral {V : Type*} (C : Finset (Finset V))
    (T : Finset (Finset V)) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  if T ∈ C.powerset then
    1 / (((clusterFlipCount C + 1 : ℕ) : ℝ) *
      ((flipsBucket C (clusterFlipCount T)).card : ℝ))
  else 0

/-- Definitional unfolding of `uhdDistLiteral`. -/
theorem uhdDistLiteral_def {V : Type*} [DecidableEq V] (C T : Finset (Finset V)) :
    uhdDistLiteral C T =
      if T ∈ C.powerset then
        1 / (((clusterFlipCount C + 1 : ℕ) : ℝ) *
          ((flipsBucket C (clusterFlipCount T)).card : ℝ))
      else 0 := by
  classical
  dsimp only [uhdDistLiteral]
  exact congrArg (fun inst ↦ @ite ℝ (T ∈ C.powerset) inst _ 0) (Subsingleton.elim _ _)

/-- Evaluation of `uhdDistLiteral` for `T ∈ C.powerset`. -/
@[simp, grind =] theorem uhdDistLiteral_apply_of_mem {V : Type*} {C T : Finset (Finset V)}
    (hT : T ∈ C.powerset) :
    uhdDistLiteral C T =
      1 / (((clusterFlipCount C + 1 : ℕ) : ℝ) *
        ((flipsBucket C (clusterFlipCount T)).card : ℝ)) := by
  classical simp [uhdDistLiteral_def, hT]

/-- `uhdDistLiteral` vanishes outside `C.powerset`. -/
@[simp, grind =] theorem uhdDistLiteral_apply_of_notMem {V : Type*} {C T : Finset (Finset V)}
    (hT : T ∉ C.powerset) : uhdDistLiteral C T = 0 := by
  classical simp [uhdDistLiteral_def, hT]

/-- Every value of `uhdDistLiteral C T` is nonnegative. -/
theorem uhdDistLiteral_nonneg {V : Type*} (C T : Finset (Finset V)) :
    0 ≤ uhdDistLiteral C T := by
  classical rw [uhdDistLiteral_def]; split_ifs <;> positivity

/-- **Erratum counterexample for literal Eq. (7)**: on `completeGraph (Fin 2)` with
`p := (fun _ ↦ true, fun _ ↦ false)`, `houdayerClusters G p = {{0, 1}}`, total flip count
`l = 2`, slice `flipsBucket (houdayerClusters G p) 1 = ∅`, and the literal Eq. (7) weights sum to
`2 / 3 ≠ 1`, so they do not form a probability distribution on
`{T // T ∈ (houdayerClusters G p).powerset}`. -/
theorem erratum_uhd_eq7_not_prob_dist :
    let G : SimpleGraph (Fin 2) := completeGraph (Fin 2)
    let p : (Fin 2 → Bool) × (Fin 2 → Bool) := (fun _ ↦ true, fun _ ↦ false)
    houdayerClusters G p = {{0, 1}} ∧
      clusterFlipCount (houdayerClusters G p) = 2 ∧
      flipsBucket (houdayerClusters G p) 1 = ∅ ∧
      ∑ T ∈ (houdayerClusters G p).powerset, uhdDistLiteral (houdayerClusters G p) T = 2 / 3 ∧
      ¬ ProbabilityTheory.IsProbDist
          (fun T : {T : Finset (Finset (Fin 2)) // T ∈ (houdayerClusters G p).powerset} ↦
            uhdDistLiteral (houdayerClusters G p) T.1) := by
  classical
  intro G p
  have hp_ne : p.1 ≠ p.2 := fun h ↦ by have h0 := congrFun h 0; simp [p] at h0
  obtain ⟨C₀, hC₀⟩ := Finset.card_eq_one.mp ((card_houdayerClusters_top_eq_one p).mpr hp_ne)
  change houdayerClusters G p = {C₀} at hC₀
  have hC₀_eq : C₀ = {0, 1} := by
    ext i
    have hi : i ∈ (houdayerClusters G p).biUnion id :=
      (mem_biUnion_houdayerClusters_iff G p i).mpr (by simp [p])
    rw [hC₀] at hi
    simp only [Finset.mem_biUnion, Finset.mem_singleton, id_eq] at hi
    rcases hi with ⟨D, rfl, hD⟩
    fin_cases i <;> simp_all
  have hcl : houdayerClusters G p = {{0, 1}} := by rw [hC₀, hC₀_eq]
  have hflip : clusterFlipCount (houdayerClusters G p) = 2 := by rw [hcl]; decide
  have hbucket1 : flipsBucket (houdayerClusters G p) 1 = ∅ := by rw [hcl]; decide
  have hpow : (houdayerClusters G p).powerset = {∅, {{0, 1}}} := by
    rw [hcl]; ext T
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton,
      Finset.subset_singleton_iff]
  have hb0 :
      (flipsBucket ({{0, 1}} : Finset (Finset (Fin 2)))
        (clusterFlipCount (∅ : Finset (Finset (Fin 2))))).card = 1 := by decide
  have hb2 :
      (flipsBucket ({{0, 1}} : Finset (Finset (Fin 2)))
        (clusterFlipCount ({{0, 1}} : Finset (Finset (Fin 2))))).card = 1 := by decide
  have hsum_eq :
      ∑ T ∈ (houdayerClusters G p).powerset, uhdDistLiteral (houdayerClusters G p) T = 2 / 3 := by
    rw [hpow, Finset.sum_pair (by simp),
      uhdDistLiteral_apply_of_mem (Finset.mem_powerset.mpr (Finset.empty_subset _)),
      uhdDistLiteral_apply_of_mem (Finset.mem_powerset.mpr (by rw [hcl])),
      hflip, hcl, hb0, hb2]
    norm_num
  refine ⟨hcl, hflip, hbucket1, hsum_eq, fun hprob ↦ ?_⟩
  have h1 := hprob.sum_eq_one
  rw [Finset.sum_coe_sort ((houdayerClusters G p).powerset)
    (uhdDistLiteral (houdayerClusters G p)), hsum_eq] at h1
  norm_num at h1

/-- Repaired Remark B.1 UHD distribution:
`1 / ((achievableFlips C).card * (flipsBucket C (clusterFlipCount T)).card)` for
`T ∈ C.powerset` and `0` otherwise. -/
noncomputable def uhdDist {V : Type*} (C T : Finset (Finset V)) : ℝ :=
  let _ : DecidableEq V := Classical.decEq V
  if T ∈ C.powerset then
    1 / (((achievableFlips C).card : ℝ) *
      ((flipsBucket C (clusterFlipCount T)).card : ℝ))
  else 0

/-- Definitional unfolding of `uhdDist`. -/
theorem uhdDist_def {V : Type*} [DecidableEq V] (C T : Finset (Finset V)) :
    uhdDist C T =
      if T ∈ C.powerset then
        1 / (((achievableFlips C).card : ℝ) *
          ((flipsBucket C (clusterFlipCount T)).card : ℝ))
      else 0 := by
  classical
  dsimp only [uhdDist]
  exact congrArg (fun inst ↦ @ite ℝ (T ∈ C.powerset) inst _ 0) (Subsingleton.elim _ _)

/-- Evaluation of `uhdDist` for `T ∈ C.powerset`. -/
@[simp, grind =] theorem uhdDist_apply_of_mem {V : Type*} {C T : Finset (Finset V)}
    (hT : T ∈ C.powerset) :
    uhdDist C T =
      1 / (((achievableFlips C).card : ℝ) *
        ((flipsBucket C (clusterFlipCount T)).card : ℝ)) := by
  classical simp [uhdDist_def, hT]

/-- `uhdDist` vanishes outside `C.powerset`. -/
@[simp, grind =] theorem uhdDist_apply_of_notMem {V : Type*} {C T : Finset (Finset V)}
    (hT : T ∉ C.powerset) : uhdDist C T = 0 := by
  classical simp [uhdDist_def, hT]

/-- Every value of `uhdDist C T` is nonnegative. -/
theorem uhdDist_nonneg {V : Type*} (C T : Finset (Finset V)) : 0 ≤ uhdDist C T := by
  classical rw [uhdDist_def]; split_ifs <;> positivity

/-- **Uniform flip-count marginal**: for every achievable flip count `i ∈ achievableFlips C`,
the total `uhdDist C` probability over slice `flipsBucket C i` equals
`1 / (achievableFlips C).card`. -/
theorem sum_flipsBucket_uhdDist_eq {V : Type*} (C : Finset (Finset V)) {i : ℕ}
    (hi : i ∈ achievableFlips C) :
    ∑ T ∈ flipsBucket C i, uhdDist C T = 1 / ((achievableFlips C).card : ℝ) := by
  have hterm : ∀ T ∈ flipsBucket C i,
      uhdDist C T = 1 / (((achievableFlips C).card : ℝ) * ((flipsBucket C i).card : ℝ)) := by
    intro T hT; obtain ⟨hTC, hsum⟩ := (mem_flipsBucket_iff C i T).mp hT
    rw [uhdDist_apply_of_mem (Finset.mem_powerset.mpr hTC), hsum]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hne : ((flipsBucket C i).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ((mem_achievableFlips_iff_nonempty C i).mp hi)).ne'
  field_simp

/-- Unconditionally for every finite cluster family `C`, the weights `uhdDist C T` sum to `1`
over `C.powerset`. -/
theorem sum_powerset_uhdDist_eq_one {V : Type*} (C : Finset (Finset V)) :
    ∑ T ∈ C.powerset, uhdDist C T = 1 := by
  classical
  rw [← biUnion_achievableFlips_flipsBucket_eq_powerset C,
    Finset.sum_biUnion (fun i _ j _ hij ↦
      pairwiseDisjoint_flipsBucket C (Set.mem_univ i) (Set.mem_univ j) hij),
    Finset.sum_congr rfl fun i hi ↦ sum_flipsBucket_uhdDist_eq C hi, Finset.sum_const, nsmul_eq_mul]
  have hne : ((achievableFlips C).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (achievableFlips_nonempty C)).ne'
  exact mul_one_div_cancel hne

/-- Unconditionally for every finite cluster family `C`, `uhdDist C` is a probability
distribution on `{T : Finset (Finset V) // T ∈ C.powerset}`. -/
theorem isProbDist_uhdDist {V : Type*} (C : Finset (Finset V)) :
    ProbabilityTheory.IsProbDist
      (fun T : {T : Finset (Finset V) // T ∈ C.powerset} ↦ uhdDist C T.1) :=
  isProbDist_iff.mpr ⟨fun T ↦ uhdDist_nonneg C T.1, by
    rw [Finset.sum_coe_sort C.powerset (uhdDist C)]
    exact sum_powerset_uhdDist_eq_one C⟩

/-- Whenever every flip count `0 ≤ i ≤ clusterFlipCount C` is achievable, `uhdDist C` agrees
pointwise with the literal Eq. (7) expression `uhdDistLiteral C`. -/
theorem uhdDist_eq_uhdDistLiteral_of_achievableFlips_eq_range {V : Type*}
    {C : Finset (Finset V)} (hC : achievableFlips C = Finset.range (clusterFlipCount C + 1))
    (T : Finset (Finset V)) :
    uhdDist C T = uhdDistLiteral C T := by
  classical
  rw [uhdDist_def, uhdDistLiteral_def]
  by_cases hT : T ∈ C.powerset <;> simp only [hT, ↓reduceIte, hC, Finset.card_range]

/-- **Complement symmetry (Remark B.2)**: for `T ∈ C.powerset`, `uhdDist C (C \ T) = uhdDist C T`.
-/
theorem uhdDist_sdiff {V : Type*} [DecidableEq V] {C T : Finset (Finset V)}
    (hT : T ∈ C.powerset) : uhdDist C (C \ T) = uhdDist C T := by
  have hTC : T ⊆ C := Finset.mem_powerset.mp hT
  rw [uhdDist_apply_of_mem (Finset.mem_powerset.mpr Finset.sdiff_subset), uhdDist_apply_of_mem hT]
  have hadd := clusterFlipCount_add_sdiff hTC
  have hle : clusterFlipCount T ≤ clusterFlipCount C := by omega
  have hsub : clusterFlipCount (C \ T) = clusterFlipCount C - clusterFlipCount T := by omega
  rw [hsub, card_flipsBucket_sub C hle]

end UHDDistributionAndErratum

/-! ### Appendix B Subset-Sum Dynamic Programming, Complexity, Traceback, and Fig. 9 Witness -/

section SubsetSumDPAndWitnesses

/-- Top-down subset-sum count: number of sublists of `ws` whose entries sum to `j`. -/
def dpCount : List ℕ → ℕ → ℕ
  | [], j => if j = 0 then 1 else 0
  | w :: ws, j => dpCount ws j + (if w ≤ j then dpCount ws (j - w) else 0)

/-- Evaluation of `dpCount` on the empty list. -/
@[simp, grind =] theorem dpCount_nil (j : ℕ) :
    dpCount [] j = if j = 0 then 1 else 0 := rfl

/-- Evaluation of `dpCount` on `w :: ws`. -/
@[simp, grind =] theorem dpCount_cons (w : ℕ) (ws : List ℕ) (j : ℕ) :
    dpCount (w :: ws) j = dpCount ws j + (if w ≤ j then dpCount ws (j - w) else 0) := rfl

/-- `dpCount ws j` vanishes whenever `ws.sum < j`. -/
theorem dpCount_eq_zero_of_sum_lt : ∀ (ws : List ℕ) {j : ℕ}, ws.sum < j → dpCount ws j = 0
  | [], j, hj => by simp at hj; simp [hj.ne']
  | w :: ws, j, hj => by
    simp only [List.sum_cons] at hj
    rw [dpCount_cons, dpCount_eq_zero_of_sum_lt ws (by omega)]
    split_ifs with hle
    · rw [dpCount_eq_zero_of_sum_lt ws (by omega)]
    · rfl

/-- Appending an element `w` at the end of `ws` updates `dpCount` by the subset-sum recurrence. -/
theorem dpCount_append_singleton : ∀ (ws : List ℕ) (w j : ℕ),
    dpCount (ws ++ [w]) j = dpCount ws j + (if w ≤ j then dpCount ws (j - w) else 0)
  | [], w, j => by simp
  | u :: ws, w, j => by
    rw [List.cons_append, dpCount_cons, dpCount_append_singleton ws w j, dpCount_cons]
    by_cases huj : u ≤ j <;> by_cases hwj : w ≤ j
    · simp only [huj, hwj, ↓reduceIte, dpCount_append_singleton ws w (j - u), dpCount_cons]
      by_cases huw : u + w ≤ j
      · have h1 : w ≤ j - u := by omega
        have h2 : u ≤ j - w := by omega
        have hsub : j - u - w = j - w - u := by omega
        simp only [h1, h2, hsub, ↓reduceIte]; omega
      · have h1 : ¬ w ≤ j - u := by omega
        have h2 : ¬ u ≤ j - w := by omega
        simp only [h1, h2, ↓reduceIte]; omega
    · simp only [huj, hwj, ↓reduceIte, dpCount_append_singleton ws w (j - u)]
      have h1 : ¬ w ≤ j - u := by omega
      simp only [h1, ↓reduceIte]; omega
    · simp only [huj, hwj, ↓reduceIte, dpCount_cons]
      have h2 : ¬ u ≤ j - w := by omega
      simp only [h2, ↓reduceIte]; omega
    · simp only [huj, hwj, ↓reduceIte]

/-- Dynamic programming table entry $A_{i, j}$ (`dpCount (ws.take i) j`) for prefix length `i`
and target flip count `j`. -/
def dpEntry (ws : List ℕ) (i j : ℕ) : ℕ :=
  dpCount (ws.take i) j

/-- Definitional unfolding of `dpEntry`. -/
theorem dpEntry_def (ws : List ℕ) (i j : ℕ) :
    dpEntry ws i j = dpCount (ws.take i) j := rfl

/-- Row `0` of the DP table (`\emptyset` prefix). -/
@[simp, grind =] theorem dpEntry_zero (ws : List ℕ) (j : ℕ) :
    dpEntry ws 0 j = if j = 0 then 1 else 0 := by simp [dpEntry_def]

private theorem take_succ_of_lt : ∀ (ws : List ℕ) {i : ℕ} (hi : i < ws.length),
    ws.take (i + 1) = ws.take i ++ [ws[i]'hi]
  | [], i, hi => by simp at hi
  | w :: ws, 0, _ => rfl
  | w :: ws, i + 1, hi => by
    have hi' : i < ws.length := by simpa using hi
    change w :: ws.take (i + 1) = w :: (ws.take i ++ [ws[i]'hi'])
    rw [take_succ_of_lt ws hi']

/-- Bottom-up row recurrence for `dpEntry` at `i < ws.length`. -/
theorem dpEntry_succ_row (ws : List ℕ) {i : ℕ} (hi : i < ws.length) (j : ℕ) :
    dpEntry ws (i + 1) j =
      dpEntry ws i j + (if ws[i] ≤ j then dpEntry ws i (j - ws[i]) else 0) := by
  rw [dpEntry_def, take_succ_of_lt ws hi, dpCount_append_singleton, dpEntry_def, dpEntry_def]

private lemma length_filter_bind_pair {α : Type*} (p : α → Bool) (f : α → α) :
    ∀ L : List α,
      ((do let x ← L; [x, f x]).filter p).length =
        (L.filter p).length + (L.filter (fun x ↦ p (f x))).length
  | [] => rfl
  | x :: xs => by
    change (([x, f x] ++ (do let y ← xs; [y, f y])).filter p).length = _
    rw [List.filter_append, List.length_append, length_filter_bind_pair p f xs]
    simp only [List.filter_cons, List.filter_nil]
    cases p x <;> cases p (f x) <;> simp <;> omega

/-- Exact sublist interpretation: `dpCount ws j` equals the number of sublists of `ws` summing
to `j`. -/
theorem dpCount_eq_length_sublists_filter : ∀ (ws : List ℕ) (j : ℕ),
    dpCount ws j = (ws.sublists.filter (fun S ↦ S.sum = j)).length
  | [], j => by
    rw [dpCount_nil]
    by_cases hj : j = 0 <;> simp [hj, eq_comm]
  | w :: ws, j => by
    rw [dpCount_cons, dpCount_eq_length_sublists_filter ws j, List.sublists_cons,
      length_filter_bind_pair (fun S ↦ decide (S.sum = j)) (w :: ·) ws.sublists]
    congr 1
    by_cases hwj : w ≤ j
    · simp only [hwj, ↓reduceIte, dpCount_eq_length_sublists_filter ws (j - w)]
      congr 1; refine List.filter_congr fun S _ ↦ ?_
      simp only [List.sum_cons]
      exact decide_eq_decide.mpr (by omega)
    · simp only [hwj, ↓reduceIte]
      have hnil : List.filter (fun S ↦ decide ((w :: S).sum = j)) ws.sublists = [] :=
        List.filter_eq_nil_iff.mpr fun S _ h ↦ by
          have hsum := of_decide_eq_true h
          rw [List.sum_cons] at hsum
          omega
      rw [hnil, List.length_nil]

/-- Cluster-bucket correspondence: for any duplicate-free list `L : List (Finset V)`,
`dpCount (L.map Finset.card) j = (flipsBucket L.toFinset j).card`. -/
theorem dpCount_map_card_eq_card_flipsBucket {V : Type*} [DecidableEq V] :
    ∀ (L : List (Finset V)), L.Nodup → ∀ j : ℕ,
      dpCount (L.map Finset.card) j = (flipsBucket L.toFinset j).card
  | [], _, j => by
    rw [List.map_nil, dpCount_nil, List.toFinset_nil]
    by_cases hj : j = 0
    · subst hj
      have heq : flipsBucket (∅ : Finset (Finset V)) 0 = {∅} := by
        ext T; simp only [mem_flipsBucket_iff, Finset.subset_empty, Finset.mem_singleton]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, by simp [h]⟩⟩
      simp [heq]
    · have heq : flipsBucket (∅ : Finset (Finset V)) j = ∅ := by
        ext T; simp only [mem_flipsBucket_iff, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl; simpa [hj] using Ne.symm hj
      simp [hj, heq]
  | C :: L, hnodup, j => by
    obtain ⟨hCL, hL⟩ := List.nodup_cons.mp hnodup
    have hC_notMem : C ∉ L.toFinset := by simpa using hCL
    rw [List.map_cons, dpCount_cons, List.toFinset_cons, card_flipsBucket_insert hC_notMem j,
      dpCount_map_card_eq_card_flipsBucket L hL j]
    split_ifs with hle
    · rw [dpCount_map_card_eq_card_flipsBucket L hL (j - C.card)]
    · rfl

/-- When `L.Nodup` and `L.toFinset = houdayerClusters G p`, the last DP row equals
`(flipsBucket (houdayerClusters G p) j).card`. -/
theorem dpEntry_clusters_eq_card_flipsBucket {V α : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {p : (V → α) × (V → α)} {L : List (Finset V)} (hL : L.Nodup)
    (hset : L.toFinset = houdayerClusters G p) (j : ℕ) :
    dpEntry (L.map Finset.card) L.length j = (flipsBucket (houdayerClusters G p) j).card := by
  rw [dpEntry_def, ← List.length_map (f := Finset.card), List.take_length,
    dpCount_map_card_eq_card_flipsBucket L hL j, hset]

/-- Symmetry of the DP counts (Remark B.2): `dpCount ws (ws.sum - j) = dpCount ws j` for all
`j ≤ ws.sum`. -/
theorem dpCount_symm : ∀ (ws : List ℕ) {j : ℕ}, j ≤ ws.sum → dpCount ws (ws.sum - j) = dpCount ws j
  | [], j, hj => by
    simp only [List.sum_nil] at hj ⊢
    have hj0 : j = 0 := by omega
    subst hj0
    rfl
  | w :: ws, j, hj => by
    simp only [List.sum_cons] at hj
    rw [List.sum_cons, dpCount_cons, dpCount_cons]
    by_cases hwj : w ≤ j <;> by_cases hjs : j ≤ ws.sum
    · have h1 : w ≤ w + ws.sum - j := by omega
      have hsub2 : w + ws.sum - j - w = ws.sum - j := by omega
      have hsub1 : w + ws.sum - j = ws.sum - (j - w) := by omega
      simp only [hwj, h1, ↓reduceIte]
      rw [hsub2, hsub1, dpCount_symm ws (by omega), dpCount_symm ws hjs, add_comm]
    · have h1 : ¬ w ≤ w + ws.sum - j := by omega
      have hsub1 : w + ws.sum - j = ws.sum - (j - w) := by omega
      have hz : dpCount ws j = 0 := dpCount_eq_zero_of_sum_lt ws (by omega)
      simp only [hwj, h1, ↓reduceIte]
      rw [hsub1, dpCount_symm ws (by omega), hz, zero_add, add_zero]
    · have h1 : w ≤ w + ws.sum - j := by omega
      have hsub2 : w + ws.sum - j - w = ws.sum - j := by omega
      have hz : dpCount ws (w + ws.sum - j) = 0 := dpCount_eq_zero_of_sum_lt ws (by omega)
      simp only [hwj, h1, ↓reduceIte]
      rw [hsub2, hz, dpCount_symm ws hjs, zero_add, add_zero]
    · have h1 : ¬ w ≤ w + ws.sum - j := by omega
      have hz1 : dpCount ws (w + ws.sum - j) = 0 := dpCount_eq_zero_of_sum_lt ws (by omega)
      have hz2 : dpCount ws j = 0 := dpCount_eq_zero_of_sum_lt ws (by omega)
      simp only [hwj, h1, ↓reduceIte, hz1, hz2]

/-- Number of DP table cells `(ws.length + 1) * (ws.sum + 1)` corresponding to $O(kl)$. -/
def dpTableWork (ws : List ℕ) : ℕ :=
  (ws.length + 1) * (ws.sum + 1)

/-- Definitional unfolding of `dpTableWork`. -/
theorem dpTableWork_def (ws : List ℕ) :
    dpTableWork ws = (ws.length + 1) * (ws.sum + 1) := rfl

/-- `dpTableWork ws` equals the cardinality of the index grid
`Finset.range (ws.length + 1) ×ˢ Finset.range (ws.sum + 1)`. -/
theorem card_dpTable_eq_dpTableWork (ws : List ℕ) :
    (Finset.range (ws.length + 1) ×ˢ Finset.range (ws.sum + 1)).card = dpTableWork ws := by
  rw [Finset.card_product, Finset.card_range, Finset.card_range, dpTableWork_def]

/-- DP table size `(|𝒞| + 1) * (l + 1)` for the Houdayer clusters of `(G, p)`. -/
noncomputable def dpClusterWork (V : Type*) {α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) : ℕ :=
  ((houdayerClusters G p).card + 1) * (clusterFlipCount (houdayerClusters G p) + 1)

/-- Definitional unfolding of `dpClusterWork`. -/
theorem dpClusterWork_def (V : Type*) {α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) :
    dpClusterWork V G p =
      ((houdayerClusters G p).card + 1) * (clusterFlipCount (houdayerClusters G p) + 1) := rfl

/-- Total sites covered by `houdayerClusters G p` is at most `Fintype.card V`. -/
theorem clusterFlipCount_houdayerClusters_le_card {V α : Type*} [Fintype V]
    (G : SimpleGraph V) (p : (V → α) × (V → α)) :
    clusterFlipCount (houdayerClusters G p) ≤ Fintype.card V := by
  classical rw [clusterFlipCount_eq_card_biUnion Subset.rfl]; exact Finset.card_le_univ _

/-- Quadratic worst-case bound `dpClusterWork V G p ≤ (Fintype.card V + 1)^2` matching $O(|V|^2)$.
-/
theorem dpClusterWork_le_sq (V : Type*) {α : Type*} [Fintype V] (G : SimpleGraph V)
    (p : (V → α) × (V → α)) :
    dpClusterWork V G p ≤ (Fintype.card V + 1) ^ 2 := by
  rw [dpClusterWork_def, sq]
  exact Nat.mul_le_mul (Nat.add_le_add_right (card_houdayerClusters_le_card G p) 1)
    (Nat.add_le_add_right (clusterFlipCount_houdayerClusters_le_card G p) 1)

/-- Bottom-up traceback helper from row `i` and target sum `j` in the DP table of `ws`, taking
`i` steps. Prefers the upward step (`dpEntry ws i j > 0`) when available, otherwise takes the
diagonal step subtracting `ws[i]`. -/
def dpTracebackFrom (ws : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | i + 1, j =>
    let w := ws[i]?.getD 0
    if 0 < dpEntry ws i j then dpTracebackFrom ws i j
    else if w ≤ j then dpTracebackFrom ws i (j - w) ++ [w]
    else dpTracebackFrom ws i j

/-- Constructive DP traceback taking `ws.length` steps from `(ws.length, j)` to recover a
sublist of `ws` summing to `j`. -/
def dpTraceback (ws : List ℕ) (j : ℕ) : List ℕ :=
  dpTracebackFrom ws ws.length j

/-- Definitional unfolding of `dpTraceback`. -/
theorem dpTraceback_def (ws : List ℕ) (j : ℕ) :
    dpTraceback ws j = dpTracebackFrom ws ws.length j := rfl

/-- For every `i ≤ ws.length` and `j : ℕ`, `dpTracebackFrom ws i j` is a sublist of `ws.take i`.
-/
theorem dpTracebackFrom_sublist_take (ws : List ℕ) :
    ∀ (i : ℕ), i ≤ ws.length → ∀ j : ℕ, List.Sublist (dpTracebackFrom ws i j) (ws.take i)
  | 0, _, _ => by simp [dpTracebackFrom]
  | i + 1, hi, j => by
    have hilt : i < ws.length := hi
    have htake : ws.take (i + 1) = ws.take i ++ [ws[i]] := take_succ_of_lt ws hilt
    have hw : ws[i]?.getD 0 = ws[i] := by simp [List.getElem?_eq_getElem hilt]
    rw [htake, dpTracebackFrom, hw]
    split_ifs
    · exact (dpTracebackFrom_sublist_take ws i (by omega) j).trans (List.sublist_append_left _ _)
    · exact List.Sublist.append (dpTracebackFrom_sublist_take ws i (by omega) _)
        (List.Sublist.refl [ws[i]])
    · exact (dpTracebackFrom_sublist_take ws i (by omega) j).trans (List.sublist_append_left _ _)

/-- Unconditionally, `dpTraceback ws j` is a sublist of `ws`. -/
theorem dpTraceback_sublist (ws : List ℕ) (j : ℕ) : List.Sublist (dpTraceback ws j) ws := by
  simpa only [dpTraceback_def, List.take_length] using
    dpTracebackFrom_sublist_take ws ws.length le_rfl j

/-- Correctness of `dpTracebackFrom`: whenever `i ≤ ws.length` and `0 < dpEntry ws i j`, the
returned sublist sums to `j`. -/
theorem dpTracebackFrom_sum (ws : List ℕ) :
    ∀ (i : ℕ), i ≤ ws.length → ∀ j : ℕ, 0 < dpEntry ws i j → (dpTracebackFrom ws i j).sum = j
  | 0, _, j, hj => by
    rw [dpEntry_zero] at hj; split_ifs at hj with h0 <;> simp_all [dpTracebackFrom]
  | i + 1, hi, j, hj => by
    have hilt : i < ws.length := hi
    have hrec := dpEntry_succ_row ws hilt j
    have hw : ws[i]?.getD 0 = ws[i] := by simp [List.getElem?_eq_getElem hilt]
    rw [dpTracebackFrom, hw]
    split_ifs with hup hle
    · exact dpTracebackFrom_sum ws i (by omega) j hup
    · have hpos : 0 < dpEntry ws i (j - ws[i]) := by
        rw [hrec] at hj; simp only [hle, ↓reduceIte] at hj; omega
      rw [List.sum_append, List.sum_singleton, dpTracebackFrom_sum ws i (by omega) (j - ws[i]) hpos]
      omega
    · exfalso; rw [hrec] at hj; simp only [hle, ↓reduceIte, add_zero] at hj; exact hup hj

/-- **Traceback correctness**: whenever `0 < dpCount ws j`, `dpTraceback ws j` returns a sublist
`S` of `ws` with `S.sum = j`. -/
theorem dpTraceback_sum {ws : List ℕ} {j : ℕ} (hj : 0 < dpCount ws j) :
    (dpTraceback ws j).sum = j := by
  rw [dpTraceback_def]
  exact dpTracebackFrom_sum ws ws.length le_rfl j
    (by simpa only [dpEntry_def, List.take_length] using hj)

/-- Explicit sequence of `(i, j)` DP table coordinates visited during `dpTracebackFrom ws i j`. -/
def dpTracebackPath (ws : List ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, j => [(0, j)]
  | i + 1, j =>
    let w := ws[i]?.getD 0
    (i + 1, j) ::
      if 0 < dpEntry ws i j then dpTracebackPath ws i j
      else if w ≤ j then dpTracebackPath ws i (j - w)
      else dpTracebackPath ws i j

/-- `dpTracebackPath ws i j` visits `i + 1` coordinates (i.e. `i` table steps, `ws.length` steps
at `i = ws.length`). -/
theorem dpTracebackPath_length (ws : List ℕ) :
    ∀ i j : ℕ, (dpTracebackPath ws i j).length = i + 1
  | 0, _ => rfl
  | i + 1, j => by rw [dpTracebackPath]; split_ifs <;> simp [dpTracebackPath_length ws i]

/-- **Fig. 9 (`images/cropped_table.pdf`) verification**: for `ws = [1, 2, 3]`, all four DP rows,
`dpCount [1, 2, 3] 3 = 2`, the exact two sublists summing to `3`, and the traceback path
`[(3, 3), (2, 3), (1, 1), (0, 0)]` reconstructing `[1, 2]` in `3` steps. -/
theorem fig9_dpTable_and_traceback :
    let ws : List ℕ := [1, 2, 3]
    (List.range 7).map (dpEntry ws 0) = [1, 0, 0, 0, 0, 0, 0] ∧
      (List.range 7).map (dpEntry ws 1) = [1, 1, 0, 0, 0, 0, 0] ∧
      (List.range 7).map (dpEntry ws 2) = [1, 1, 1, 1, 0, 0, 0] ∧
      (List.range 7).map (dpEntry ws 3) = [1, 1, 1, 2, 1, 1, 1] ∧
      dpCount ws 3 = 2 ∧
      ws.sublists.filter (fun S ↦ S.sum = 3) = [[1, 2], [3]] ∧
      dpTraceback ws 3 = [1, 2] ∧
      dpTracebackPath ws ws.length 3 = [(3, 3), (2, 3), (1, 1), (0, 0)] := by decide

/-- Genuine 6-vertex graph $K_1 \sqcup P_2 \sqcup P_3$ on `Fin 6` with components `{0}`,
`{1, 2}`, and `{3, 4, 5}`. -/
def witnessGraph6 : SimpleGraph (Fin 6) where
  Adj i j :=
    (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨
    (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨
    (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> simp [h]⟩
  loopless := ⟨fun _ h ↦ by rcases h with h | h | h | h | h | h <;> omega⟩

private lemma witnessGraph6_comp12_subset :
    let p : (Fin 6 → Bool) × (Fin 6 → Bool) := (fun _ ↦ true, fun _ ↦ false)
    ∀ {a b : Fin 6}, (disagreeGraph witnessGraph6 p).Walk a b →
      (a = 1 ∨ a = 2) → (b = 1 ∨ b = 2) := by
  intro p a b w
  have hs : ∀ u v : Fin 6, (disagreeGraph witnessGraph6 p).Adj u v →
      (u = 1 ∨ u = 2) → (v = 1 ∨ v = 2) := fun u v h hu ↦ by
    rw [disagreeGraph_adj] at h
    rcases hu with rfl | rfl <;> fin_cases v <;> simp_all [witnessGraph6]
  induction w with
  | nil => exact id
  | cons hadj _ ih => intro ha; exact ih (hs _ _ hadj ha)

private lemma witnessGraph6_comp345_subset :
    let p : (Fin 6 → Bool) × (Fin 6 → Bool) := (fun _ ↦ true, fun _ ↦ false)
    ∀ {a b : Fin 6}, (disagreeGraph witnessGraph6 p).Walk a b →
      (a = 3 ∨ a = 4 ∨ a = 5) → (b = 3 ∨ b = 4 ∨ b = 5) := by
  intro p a b w
  have hs : ∀ u v : Fin 6, (disagreeGraph witnessGraph6 p).Adj u v →
      (u = 3 ∨ u = 4 ∨ u = 5) → (v = 3 ∨ v = 4 ∨ v = 5) := fun u v h hu ↦ by
    rw [disagreeGraph_adj] at h
    rcases hu with rfl | rfl | rfl <;> fin_cases v <;> simp_all [witnessGraph6]
  induction w with
  | nil => exact id
  | cons hadj _ ih => intro ha; exact ih (hs _ _ hadj ha)

/-- **Genuine 6-vertex graph witness**: on `witnessGraph6` with
`p := (fun _ ↦ true, fun _ ↦ false)`, the Houdayer clusters are `{{0}, {1, 2}, {3, 4, 5}}` (sizes
`1, 2, 3`), every flip count `0 ≤ i ≤ 6` is achievable (`achievableFlips = Finset.range 7`),
`uhdDist` and `uhdDistLiteral` coincide as probability distributions, concrete weights for
`origDist`, `uccDist`, and `uhdDist` match `1/3`, `1/8`, and `1/14`, `flipsBucket` at `3` equals
`{{{0}, {1, 2}}, {{3, 4, 5}}}`, and `dpClusterWork = 28 ≤ 49`. -/
theorem witnessGraph6_properties :
    let p : (Fin 6 → Bool) × (Fin 6 → Bool) := (fun _ ↦ true, fun _ ↦ false)
    let C₁ : Finset (Fin 6) := {0}
    let C₂ : Finset (Fin 6) := {1, 2}
    let C₃ : Finset (Fin 6) := {3, 4, 5}
    let C := houdayerClusters witnessGraph6 p
    C = {C₁, C₂, C₃} ∧
      clusterFlipCount C = 6 ∧
      achievableFlips C = Finset.range 7 ∧
      ProbabilityTheory.IsProbDist (fun T : {T : Finset (Finset (Fin 6)) // T ∈ C.powerset} ↦
        uhdDist C T.1) ∧
      ProbabilityTheory.IsProbDist (fun T : {T : Finset (Finset (Fin 6)) // T ∈ C.powerset} ↦
        uhdDistLiteral C T.1) ∧
      (∀ T, uhdDist C T = uhdDistLiteral C T) ∧
      origDist witnessGraph6 p {C₂} = 1 / 3 ∧
      uccDist witnessGraph6 p {C₁, C₂} = 1 / 8 ∧
      uhdDist C {C₁, C₂} = 1 / 14 ∧
      flipsBucket C 3 = {{C₁, C₂}, {C₃}} ∧
      dpClusterWork (Fin 6) witnessGraph6 p = 28 ∧
      dpClusterWork (Fin 6) witnessGraph6 p ≤ (Fintype.card (Fin 6) + 1) ^ 2 := by
  classical
  intro p C₁ C₂ C₃ C
  have hC₁ : C₁ ∈ C :=
    (mem_houdayerClusters_iff_component witnessGraph6 p C₁).mpr
      ⟨(disagreeGraph witnessGraph6 p).connectedComponentMk 0, ⟨0, rfl, by decide⟩, by
        ext x
        simp only [Finset.mem_coe, Finset.mem_singleton, ConnectedComponent.mem_supp_iff,
          ConnectedComponent.eq, C₁]
        refine ⟨fun hx ↦ hx ▸ Reachable.rfl, fun hr ↦ ?_⟩
        obtain ⟨w⟩ := hr.symm
        cases w with
        | nil => rfl
        | @cons _ y _ hadj _ =>
          rw [disagreeGraph_adj] at hadj; fin_cases y <;> simp_all [witnessGraph6]⟩
  have hC₂ : C₂ ∈ C :=
    (mem_houdayerClusters_iff_component witnessGraph6 p C₂).mpr
      ⟨(disagreeGraph witnessGraph6 p).connectedComponentMk 1, ⟨1, rfl, by decide⟩, by
        ext x
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, C₂]
        refine ⟨fun hx ↦ ?_, fun ⟨w⟩ ↦ witnessGraph6_comp12_subset w.reverse (Or.inl rfl)⟩
        rcases hx with rfl | rfl
        · exact Reachable.rfl
        · exact (show (disagreeGraph witnessGraph6 p).Adj 2 1 by
            rw [disagreeGraph_adj]
            exact ⟨by simp [witnessGraph6], by decide, by decide⟩).reachable⟩
  have hC₃ : C₃ ∈ C :=
    (mem_houdayerClusters_iff_component witnessGraph6 p C₃).mpr
      ⟨(disagreeGraph witnessGraph6 p).connectedComponentMk 3, ⟨3, rfl, by decide⟩, by
        ext x
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, C₃]
        refine ⟨fun hx ↦ ?_, fun ⟨w⟩ ↦ witnessGraph6_comp345_subset w.reverse (Or.inl rfl)⟩
        have hadj34 : (disagreeGraph witnessGraph6 p).Adj 3 4 := by
          rw [disagreeGraph_adj]; exact ⟨by simp [witnessGraph6], by decide, by decide⟩
        have hadj45 : (disagreeGraph witnessGraph6 p).Adj 4 5 := by
          rw [disagreeGraph_adj]; exact ⟨by simp [witnessGraph6], by decide, by decide⟩
        rcases hx with rfl | rfl | rfl
        · exact Reachable.rfl
        · exact hadj34.symm.reachable
        · exact (hadj34.reachable.trans hadj45.reachable).symm⟩
  have hclusters : C = {C₁, C₂, C₃} := by
    ext D; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hD ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
    obtain ⟨v, hv⟩ := mem_houdayerClusters_nonempty hD
    have hdj := fun {E} (hE : E ∈ C) (hvE : v ∈ E) ↦ not_not.mp fun hne ↦
      Finset.disjoint_left.mp (disjoint_of_mem_houdayerClusters hD hE hne) hv hvE
    fin_cases v
    · exact Or.inl (hdj hC₁ (by simp [C₁]))
    · exact Or.inr (Or.inl (hdj hC₂ (by simp [C₂])))
    · exact Or.inr (Or.inl (hdj hC₂ (by simp [C₂])))
    · exact Or.inr (Or.inr (hdj hC₃ (by simp [C₃])))
    · exact Or.inr (Or.inr (hdj hC₃ (by simp [C₃])))
    · exact Or.inr (Or.inr (hdj hC₃ (by simp [C₃])))
  have hflip : clusterFlipCount C = 6 := by rw [hclusters]; decide
  have hach : achievableFlips C = Finset.range 7 := by
    rw [achievableFlips_def, hflip]; ext i
    simp only [Finset.mem_filter, Finset.mem_range, and_iff_left_iff_imp]; intro hi
    have hsub : ∀ T, T ⊆ C → clusterFlipCount T = i → (flipsBucket C i).Nonempty :=
      fun T hT hs ↦ ⟨T, (mem_flipsBucket_iff C i T).mpr ⟨hT, hs⟩⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact flipsBucket_zero_nonempty C
    · exact hsub {C₁} (Finset.singleton_subset_iff.mpr hC₁) (by decide)
    · exact hsub {C₂} (Finset.singleton_subset_iff.mpr hC₂) (by decide)
    · exact hsub {C₃} (Finset.singleton_subset_iff.mpr hC₃) (by decide)
    · exact hsub {C₁, C₃} (Finset.insert_subset hC₁ (Finset.singleton_subset_iff.mpr hC₃))
        (by dsimp only [C₁, C₃]; decide)
    · exact hsub {C₂, C₃} (Finset.insert_subset hC₂ (Finset.singleton_subset_iff.mpr hC₃))
        (by dsimp only [C₂, C₃]; decide)
    · exact hsub C Subset.rfl hflip
  have hprob := isProbDist_uhdDist C
  have hcoinc : ∀ T, uhdDist C T = uhdDistLiteral C T :=
    uhdDist_eq_uhdDistLiteral_of_achievableFlips_eq_range (hach.trans (by rw [hflip]))
  have hprob_lit :
      ProbabilityTheory.IsProbDist (fun T : {T : Finset (Finset (Fin 6)) // T ∈ C.powerset} ↦
        uhdDistLiteral C T.1) := by
    simpa only [← hcoinc] using hprob
  have horig : origDist witnessGraph6 p {C₂} = 1 / 3 := by
    rw [origDist_singleton witnessGraph6 p hC₂, origClusterSelectProb_apply]
    change (C₂.card : ℝ) / ((clusterFlipCount C : ℕ) : ℝ) = 1 / 3
    rw [hflip]; norm_num [C₂]
  have hucc : uccDist witnessGraph6 p {C₁, C₂} = 1 / 8 := by
    rw [uccDist_apply_of_mem witnessGraph6 p (Finset.mem_powerset.mpr
      (Finset.insert_subset hC₁ (Finset.singleton_subset_iff.mpr hC₂)))]
    change (1 : ℝ) / (2 : ℝ) ^ C.card = 1 / 8
    rw [hclusters, show ({C₁, C₂, C₃} : Finset (Finset (Fin 6))).card = 3 by decide]
    norm_num
  have hbuck3 : flipsBucket C 3 = {{C₁, C₂}, {C₃}} := by rw [hclusters]; decide
  have hcf12 : clusterFlipCount {C₁, C₂} = 3 := by dsimp only [C₁, C₂]; decide
  have hcard3 : (flipsBucket C (clusterFlipCount {C₁, C₂})).card = 2 := by
    rw [hcf12, hbuck3]; dsimp only [C₁, C₂, C₃]; decide
  have huhd12 : uhdDist C {C₁, C₂} = 1 / 14 := by
    rw [uhdDist_apply_of_mem (Finset.mem_powerset.mpr
      (Finset.insert_subset hC₁ (Finset.singleton_subset_iff.mpr hC₂))), hach, Finset.card_range,
      hcard3]
    norm_num
  have hwork : dpClusterWork (Fin 6) witnessGraph6 p = 28 := by
    change (C.card + 1) * (clusterFlipCount C + 1) = 28
    rw [hflip, hclusters]; decide
  exact ⟨hclusters, hflip, hach, hprob, hprob_lit, hcoinc, horig, hucc, huhd12, hbuck3, hwork,
    dpClusterWork_le_sq (Fin 6) witnessGraph6 p⟩

end SubsetSumDPAndWitnesses

end Papers.arxiv_2211_11556
