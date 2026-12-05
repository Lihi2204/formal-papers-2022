module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quan-Lin Li, Yan-Xia Chang, Chi Zhang,
   "Tree Representation, Growth Rate of Blockchain and Reward Allocation in Ethereum with
   Multiple Mining Pools", arXiv:2201.10087 (v1), https://arxiv.org/abs/2201.10087. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10087.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-!
# Examples and Fork-Position Structure for the Multi-Pool Tree Representation

This module formalizes Section 3 of Quan-Lin Li, Yan-Xia Chang, and Chi Zhang,
*"Tree Representation, Growth Rate of Blockchain and Reward Allocation in Ethereum with
Multiple Mining Pools"* (`arXiv:2201.10087v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.10087».ReachableBranchTree.exists_forked_forkPos_le_one`: in any reachable
  round tree with at least one forked dishonest sub-chain, some forked dishonest pool has fork
  position at most `1`.
- `Papers.«arxiv-2201.10087».forkPos_eq_zero_or_one_of_isFirstForked`: Theorem 1(a), showing that
  any first-forked dishonest sub-chain in a reachable round tree forks at `k_i = 0` or `k_i = 1`.
- `Papers.«arxiv-2201.10087».exists_firstForked_lt_of_not_isFirstForked`,
  `Papers.«arxiv-2201.10087».one_le_forkPos_of_firstForked_eq_zero`,
  `Papers.«arxiv-2201.10087».two_le_forkPos_of_firstForked_eq_one`,
  `Papers.«arxiv-2201.10087».one_le_forkPos_of_not_isFirstForked`: Theorem 1(b) and its two
  proof subcases `(i)` (`k_j = 0 → 1 ≤ k_i`) and `(ii)` (`k_j = 1 → 2 ≤ k_i`).
- Exact `↔` characterizations of `HonestTerminates` and explicit `ReachableBranchTree` witnesses
  for all four three-pool (`m = 2`) tree classes when the honest mining pool sets up the main
  chain.
- Exact `↔` characterizations of `DishonestCanTerminate` and explicit `ReachableBranchTree`
  witnesses for all four three-pool (`m = 2`) tree classes when a dishonest mining pool sets up
  the main chain.

## Source correspondence

- `LiC-Tree-2022-0130.tex`, `\label{Sec-3:example}` (lines 476–671): Theorem 1 (lines 490–531),
  Section 3.1 Trees one–four and Figures 3–6 (lines 536–593), and Section 3.2 Trees one–four and
  Figures 7–10 (lines 594–670).

## Formalization notes

In Section 3.1, Tree three (`LiC-Tree-2022-0130.tex`, line 571), for `k_1 = k_2 = 1`, the second
disjunct is printed as `l_2 + 1 = v - 2, 2 ≤ l_1 ≤ v - 2` instead of the symmetric condition
`l_2 + 1 = v - 2, 2 ≤ l_1 + 1 ≤ v - 2` (matching the first disjunct `2 ≤ l_2 + 1 ≤ v - 2`), which
would exclude valid terminating configurations with `l_1 = 1` (such as `v = 5, l_1 = 1, l_2 = 2`);
see `README.md#formalization-notes` and `Papers/arxiv-2201.10087/Errata.lean`.
-/

public section

namespace Papers.arxiv_2201_10087

/-! ### Fork-position bounds in a round of mining competition (`Section 3`, Theorem 1) -/

/-- In any reachable round tree that contains at least one forked dishonest sub-chain (`l_j > 0`),
there exists a forked dishonest pool `j₀` whose fork position satisfies `k_{j₀} ≤ 1`. -/
theorem ReachableBranchTree.exists_forked_forkPos_le_one {m : ℕ} {T : BranchTree m}
    (hT : ReachableBranchTree T) (hex : ∃ j : Fin m, 0 < T.dishonestLen j) :
    ∃ j₀ : Fin m, 0 < T.dishonestLen j₀ ∧ T.forkPos j₀ ≤ 1 := by
  induction hT with
  | init res =>
    rcases hex with ⟨j, hj⟩
    cases res with
    | none => simp at hj
    | some p =>
      rcases p with ⟨i, r⟩
      exact ⟨j, hj, by simp⟩
  | @step S S' a hreach hstep ih =>
    rcases stepBranchTree_eq_some_iff.1 hstep with ⟨hnotTerm, htrans⟩
    cases a with
    | mineHonest =>
      rcases htrans with ⟨_, hfk, hdl⟩
      rcases hex with ⟨j, hj⟩
      rw [hdl] at hj
      rcases ih ⟨j, hj⟩ with ⟨j₀, hj₀_len, hj₀_fk⟩
      exact ⟨j₀, by simpa [hdl] using hj₀_len, by simpa [hfk] using hj₀_fk⟩
    | mineDishonest i k =>
      rcases htrans with ⟨hi0, hk, _, hfk, hdl⟩ | ⟨hi0, _, _, hfk, hdl⟩
      · by_cases hprev : ∃ j : Fin m, 0 < S.dishonestLen j
        · rcases ih hprev with ⟨j₀, hj₀_len, hj₀_fk⟩
          have hj₀_ne : j₀ ≠ i := by
            intro h_eq
            rw [h_eq, hi0] at hj₀_len
            exact Nat.lt_irrefl 0 hj₀_len
          refine ⟨j₀, ?_, ?_⟩
          · rw [hdl, Function.update_of_ne hj₀_ne]
            exact hj₀_len
          · rw [hfk, Function.update_of_ne hj₀_ne]
            exact hj₀_fk
        · have hall : ∀ j : Fin m, S.dishonestLen j = 0 := by
            intro j
            by_contra hne
            exact hprev ⟨j, Nat.pos_of_ne_zero hne⟩
          have hmax : S.maxDishonestSubchainLen = 0 := by
            rw [S.maxDishonestSubchainLen_def]
            apply le_antisymm _ (Nat.zero_le _)
            refine Finset.sup_le fun j _ ↦ ?_
            simp [hall j, S.forkPos_eq_zero_of_dishonestLen_eq_zero j (hall j)]
          have hle2 : S.honestLen ≤ 2 := by
            have hbound := hreach.honestLen_le_maxDishonest_add_two
            omega
          have hne2 : S.honestLen ≠ 2 := by
            intro hv2
            apply hnotTerm
            rw [honestTerminates_iff, hmax, hv2]
          refine ⟨i, ?_, ?_⟩
          · rw [hdl, Function.update_self]
            exact Nat.zero_lt_one
          · rw [hfk, Function.update_self]
            omega
      · rcases ih ⟨i, Nat.pos_of_ne_zero hi0⟩ with ⟨j₀, hj₀_len, hj₀_fk⟩
        refine ⟨j₀, ?_, ?_⟩
        · rw [hdl]
          by_cases hji : j₀ = i
          · subst hji
            rw [Function.update_self]
            omega
          · rw [Function.update_of_ne hji]
            exact hj₀_len
        · rw [hfk]
          exact hj₀_fk

/-- In any reachable round tree, if dishonest pool `i` forms a first-forked sub-chain among all
`m` dishonest pools, then its fork position satisfies `k_i = 0` or `k_i = 1`. -/
theorem forkPos_eq_zero_or_one_of_isFirstForked {m : ℕ} {T : BranchTree m}
    (hT : ReachableBranchTree T) {i : Fin m} (hi : IsFirstForkedSubchain T i) :
    T.forkPos i = 0 ∨ T.forkPos i = 1 := by
  rcases (isFirstForkedSubchain_iff T i).1 hi with ⟨hi_len, hi_min⟩
  by_contra hnot
  rcases hT.exists_forked_forkPos_le_one ⟨i, hi_len⟩ with ⟨j₀, hj₀_len, hj₀_fk⟩
  have hle : T.forkPos i ≤ T.forkPos j₀ := hi_min j₀ hj₀_len
  omega

/-- If dishonest pool `i` has forked (`l_i > 0`) but is not a first-forked sub-chain, then there
exists another dishonest pool `j ≠ i` that is a first-forked sub-chain with strictly smaller fork
position `k_j < k_i`. -/
theorem exists_firstForked_lt_of_not_isFirstForked {m : ℕ} {T : BranchTree m} {i : Fin m}
    (hfork : 0 < T.dishonestLen i) (hnot : ¬ IsFirstForkedSubchain T i) :
    ∃ j : Fin m, j ≠ i ∧ IsFirstForkedSubchain T j ∧ T.forkPos j < T.forkPos i := by
  let forked : Finset (Fin m) := Finset.univ.filter fun q ↦ 0 < T.dishonestLen q
  have hi_mem : i ∈ forked := Finset.mem_filter.2 ⟨Finset.mem_univ i, hfork⟩
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image forked T.forkPos ⟨i, hi_mem⟩
  have hj_len : 0 < T.dishonestLen j := (Finset.mem_filter.1 hj_mem).2
  have hj_first : IsFirstForkedSubchain T j := by
    rw [isFirstForkedSubchain_iff]
    exact ⟨hj_len, fun q hq ↦ hj_min q (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)⟩
  have hji : j ≠ i := by
    intro h_eq
    subst h_eq
    exact hnot hj_first
  have hj_le_i : T.forkPos j ≤ T.forkPos i := hj_min i hi_mem
  have hj_lt_i : T.forkPos j < T.forkPos i := by
    by_contra hge
    apply hnot
    rw [isFirstForkedSubchain_iff]
    refine ⟨hfork, fun q hq ↦ ?_⟩
    have hjq : T.forkPos j ≤ T.forkPos q :=
      hj_min q (Finset.mem_filter.2 ⟨Finset.mem_univ q, hq⟩)
    omega
  exact ⟨j, hji, hj_first, hj_lt_i⟩

/-- If dishonest pool `i` has forked (`l_i > 0`) and is not a first-forked sub-chain, then its
fork position is strictly larger than that of every first-forked dishonest pool `j` (`k_j < k_i`).
-/
theorem lt_forkPos_of_isFirstForked_of_not_isFirstForked {m : ℕ} {T : BranchTree m} {i j : Fin m}
    (hfork : 0 < T.dishonestLen i) (hnot : ¬ IsFirstForkedSubchain T i)
    (hj : IsFirstForkedSubchain T j) :
    T.forkPos j < T.forkPos i := by
  rcases (isFirstForkedSubchain_iff T j).1 hj with ⟨_, hj_min⟩
  have hj_le_i : T.forkPos j ≤ T.forkPos i := hj_min i hfork
  by_contra hge
  apply hnot
  rw [isFirstForkedSubchain_iff]
  refine ⟨hfork, fun q hq ↦ ?_⟩
  have hj_le_q : T.forkPos j ≤ T.forkPos q := hj_min q hq
  omega

/-- First subcase when dishonest pool `i` has forked (`l_i > 0`) and is not a first-forked
sub-chain: if a first-forked dishonest pool `j` forks at `k_j = 0`, then `1 ≤ k_i`. -/
theorem one_le_forkPos_of_firstForked_eq_zero {m : ℕ} {T : BranchTree m} {i j : Fin m}
    (hfork : 0 < T.dishonestLen i) (hnot : ¬ IsFirstForkedSubchain T i)
    (hj : IsFirstForkedSubchain T j) (hkj : T.forkPos j = 0) :
    1 ≤ T.forkPos i := by
  have hlt := lt_forkPos_of_isFirstForked_of_not_isFirstForked hfork hnot hj
  omega

/-- Second subcase when dishonest pool `i` has forked (`l_i > 0`) and is not a first-forked
sub-chain: if a first-forked dishonest pool `j` forks at `k_j = 1`, then `2 ≤ k_i`. -/
theorem two_le_forkPos_of_firstForked_eq_one {m : ℕ} {T : BranchTree m} {i j : Fin m}
    (hfork : 0 < T.dishonestLen i) (hnot : ¬ IsFirstForkedSubchain T i)
    (hj : IsFirstForkedSubchain T j) (hkj : T.forkPos j = 1) :
    2 ≤ T.forkPos i := by
  have hlt := lt_forkPos_of_isFirstForked_of_not_isFirstForked hfork hnot hj
  omega

/-- Two-case fork-position split in a reachable round tree: if dishonest pool `i` has forked
(`l_i > 0`) and is not a first-forked sub-chain, some first-forked pool `j ≠ i` satisfies either
`k_j = 0 ∧ 1 ≤ k_i` or `k_j = 1 ∧ 2 ≤ k_i`. -/
theorem exists_firstForked_cases_of_not_isFirstForked {m : ℕ} {T : BranchTree m}
    (hT : ReachableBranchTree T) {i : Fin m}
    (hfork : 0 < T.dishonestLen i) (hnot : ¬ IsFirstForkedSubchain T i) :
    ∃ j : Fin m, j ≠ i ∧ IsFirstForkedSubchain T j ∧
      ((T.forkPos j = 0 ∧ 1 ≤ T.forkPos i) ∨ (T.forkPos j = 1 ∧ 2 ≤ T.forkPos i)) := by
  obtain ⟨j, hji, hj_first, _⟩ := exists_firstForked_lt_of_not_isFirstForked hfork hnot
  refine ⟨j, hji, hj_first, ?_⟩
  rcases forkPos_eq_zero_or_one_of_isFirstForked hT hj_first with hkj0 | hkj1
  · exact Or.inl ⟨hkj0, one_le_forkPos_of_firstForked_eq_zero hfork hnot hj_first hkj0⟩
  · exact Or.inr ⟨hkj1, two_le_forkPos_of_firstForked_eq_one hfork hnot hj_first hkj1⟩

/-- If dishonest pool `i` has forked (`l_i > 0`) and is not a first-forked sub-chain among the `m`
dishonest pools, then its fork position satisfies `1 ≤ k_i`. -/
theorem one_le_forkPos_of_not_isFirstForked {m : ℕ} {T : BranchTree m} {i : Fin m}
    (hfork : 0 < T.dishonestLen i) (hnot : ¬ IsFirstForkedSubchain T i) :
    1 ≤ T.forkPos i := by
  obtain ⟨j, _, _, hj_lt⟩ := exists_firstForked_lt_of_not_isFirstForked hfork hnot
  omega

/-! ### Internal helpers for three-pool (`m = 2`) trees and reachable witnesses -/

private lemma fin_two_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  rcases i with ⟨val, hlt⟩
  simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
  omega

private lemma maxDishonestSubchainLen_two (T : BranchTree 2) :
    T.maxDishonestSubchainLen =
      max (T.forkPos 0 + T.dishonestLen 0) (T.forkPos 1 + T.dishonestLen 1) := by
  rw [T.maxDishonestSubchainLen_def]
  have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin_two_eq_zero_or_one i
  rw [huniv, Finset.sup_insert, Finset.sup_singleton]

private lemma honestTerminates_two_iff (T : BranchTree 2) :
    HonestTerminates T ↔
      max (T.forkPos 0 + T.dishonestLen 0) (T.forkPos 1 + T.dishonestLen 1) + 2 = T.honestLen := by
  rw [honestTerminates_iff, maxDishonestSubchainLen_two]

private lemma dishonestCanTerminate_zero_two_iff (T : BranchTree 2) :
    DishonestCanTerminate T 0 ↔
      T.honestLen + 2 ≤ T.forkPos 0 + T.dishonestLen 0 ∧
        T.forkPos 1 + T.dishonestLen 1 + 2 ≤ T.forkPos 0 + T.dishonestLen 0 := by
  rw [dishonestCanTerminate_iff]
  refine and_congr_right' ⟨fun h ↦ h 1 (by decide), fun h j hj ↦ ?_⟩
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · exact absurd rfl hj
  · exact h

private lemma dishonestCanTerminate_one_two_iff (T : BranchTree 2) :
    DishonestCanTerminate T 1 ↔
      T.honestLen + 2 ≤ T.forkPos 1 + T.dishonestLen 1 ∧
        T.forkPos 0 + T.dishonestLen 0 + 2 ≤ T.forkPos 1 + T.dishonestLen 1 := by
  rw [dishonestCanTerminate_iff]
  refine and_congr_right' ⟨fun h ↦ h 0 (by decide), fun h j hj ↦ ?_⟩
  rcases fin_two_eq_zero_or_one j with rfl | rfl
  · exact h
  · exact absurd rfl hj

private def mkTree2 (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) : BranchTree 2 where
  honestLen := v
  forkPos i := if i = 0 then k0 else k1
  dishonestLen i := if i = 0 then l0 else l1
  forkPos_le i := by by_cases hi : i = 0 <;> simp [hi, hk0, hk1]
  forkPos_eq_zero_of_dishonestLen_eq_zero i h := by
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at h ⊢; exact hz0 h
    · simp only [hi, ↓reduceIte] at h ⊢; exact hz1 h

@[simp]
private lemma mkTree2_honestLen (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).honestLen = v := rfl

@[simp]
private lemma mkTree2_forkPos_zero (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).forkPos 0 = k0 := by
  simp [mkTree2]

@[simp]
private lemma mkTree2_forkPos_one (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).forkPos 1 = k1 := by
  simp [mkTree2]

@[simp]
private lemma mkTree2_dishonestLen_zero (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).dishonestLen 0 = l0 := by
  simp [mkTree2]

@[simp]
private lemma mkTree2_dishonestLen_one (v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0) :
    (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1).dishonestLen 1 = l1 := by
  simp [mkTree2]

private lemma reachable_mkTree2_empty :
    ReachableBranchTree
      (mkTree2 0 0 0 0 0 (le_refl 0) (le_refl 0) (fun _ ↦ rfl) (fun _ ↦ rfl)) := by
  have heq :
      mkTree2 0 0 0 0 0 (le_refl 0) (le_refl 0) (fun _ ↦ rfl) (fun _ ↦ rfl) =
        BranchTree.empty 2 := by
    ext <;> simp [mkTree2]
  rw [heq]
  exact ReachableBranchTree.empty 2

private lemma reachable_mkTree2_mineHonest {v k0 l0 k1 l1 : ℕ} {hk0 : k0 ≤ v} {hk1 : k1 ≤ v}
    {hz0 : l0 = 0 → k0 = 0} {hz1 : l1 = 0 → k1 = 0}
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hnot : max (k0 + l0) (k1 + l1) + 2 ≠ v) :
    ReachableBranchTree
      (mkTree2 (v + 1) k0 l0 k1 l1 (Nat.le_succ_of_le hk0) (Nat.le_succ_of_le hk1) hz0 hz1) := by
  refine ReachableBranchTree.step .mineHonest hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_two_iff]
    simpa using hnot
  · exact ⟨rfl, rfl, rfl⟩

private lemma reachable_mkTree2_forkZero {v k1 l1 : ℕ} {hk1 : k1 ≤ v} {hz1 : l1 = 0 → k1 = 0}
    (k : ℕ) (hk : k ≤ v)
    (hT : ReachableBranchTree (mkTree2 v 0 0 k1 l1 (Nat.zero_le v) hk1 (fun _ ↦ rfl) hz1))
    (hnot : k1 + l1 + 2 ≠ v) :
    ReachableBranchTree (mkTree2 v k 1 k1 l1 hk hk1 (by intro h; cases h) hz1) := by
  refine ReachableBranchTree.step (.mineDishonest 0 k) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_two_iff]
    simp only [mkTree2_forkPos_zero, mkTree2_dishonestLen_zero, mkTree2_forkPos_one,
      mkTree2_dishonestLen_one, mkTree2_honestLen]
    omega
  · refine Or.inl ⟨by simp, hk, rfl, ?_, ?_⟩
    · funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [mkTree2]
    · funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [mkTree2]

private lemma reachable_mkTree2_extZero {v k0 l0 k1 l1 : ℕ} {hk0 : k0 ≤ v} {hk1 : k1 ≤ v}
    {hz0 : l0 = 0 → k0 = 0} {hz1 : l1 = 0 → k1 = 0} (hl0 : l0 ≠ 0)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hnot : max (k0 + l0) (k1 + l1) + 2 ≠ v) :
    ReachableBranchTree
      (mkTree2 v k0 (l0 + 1) k1 l1 hk0 hk1 (by intro h; omega) hz1) := by
  refine ReachableBranchTree.step (.mineDishonest 0 k0) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_two_iff]
    simpa using hnot
  · refine Or.inr ⟨by simpa using hl0, by simp, rfl, rfl, ?_⟩
    funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [mkTree2]

private lemma reachable_mkTree2_forkOne {v k0 l0 : ℕ} {hk0 : k0 ≤ v} {hz0 : l0 = 0 → k0 = 0}
    (k : ℕ) (hk : k ≤ v)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 0 0 hk0 (Nat.zero_le v) hz0 (fun _ ↦ rfl)))
    (hnot : k0 + l0 + 2 ≠ v) :
    ReachableBranchTree (mkTree2 v k0 l0 k 1 hk0 hk hz0 (by intro h; cases h)) := by
  refine ReachableBranchTree.step (.mineDishonest 1 k) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_two_iff]
    simp only [mkTree2_forkPos_zero, mkTree2_dishonestLen_zero, mkTree2_forkPos_one,
      mkTree2_dishonestLen_one, mkTree2_honestLen]
    omega
  · refine Or.inl ⟨by simp, hk, rfl, ?_, ?_⟩
    · funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [mkTree2]
    · funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [mkTree2]

private lemma reachable_mkTree2_extOne {v k0 l0 k1 l1 : ℕ} {hk0 : k0 ≤ v} {hk1 : k1 ≤ v}
    {hz0 : l0 = 0 → k0 = 0} {hz1 : l1 = 0 → k1 = 0} (hl1 : l1 ≠ 0)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hnot : max (k0 + l0) (k1 + l1) + 2 ≠ v) :
    ReachableBranchTree
      (mkTree2 v k0 l0 k1 (l1 + 1) hk0 hk1 hz0 (by intro h; omega)) := by
  refine ReachableBranchTree.step (.mineDishonest 1 k1) hT (stepBranchTree_eq_some_iff.2 ⟨?_, ?_⟩)
  · rw [honestTerminates_two_iff]
    simpa using hnot
  · refine Or.inr ⟨by simpa using hl1, by simp, rfl, rfl, ?_⟩
    funext j; rcases fin_two_eq_zero_or_one j with rfl | rfl <;> simp [mkTree2]

private lemma reachable_mkTree2_addHonest (d v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1))
    (hle : v + d ≤ max (k0 + l0) (k1 + l1) + 2) :
    ReachableBranchTree (mkTree2 (v + d) k0 l0 k1 l1 (by omega) (by omega) hz0 hz1) := by
  induction d with
  | zero => exact hT
  | succ d ih =>
    have : v.add d = v + d := rfl
    exact reachable_mkTree2_mineHonest (ih (by omega)) (by omega)

private lemma reachable_mkTree2_addZero (d v k0 l0 k1 l1 : ℕ) (hk0 : k0 ≤ v) (hk1 : k1 ≤ v)
    (hz0 : l0 = 0 → k0 = 0) (hz1 : l1 = 0 → k1 = 0)
    (hl0 : l0 ≠ 0) (hv : v ≤ k0 + l0 + 1)
    (hT : ReachableBranchTree (mkTree2 v k0 l0 k1 l1 hk0 hk1 hz0 hz1)) :
    ReachableBranchTree (mkTree2 v k0 (l0 + d) k1 l1 hk0 hk1 (by intro h; omega) hz1) := by
  induction d with
  | zero => exact hT
  | succ d ih =>
    have : l0.add d = l0 + d := rfl
    exact reachable_mkTree2_extZero (by omega) ih (by omega)

private lemma reachable_stem_zero_one :
    ReachableBranchTree
      (mkTree2 1 0 1 1 1 (Nat.zero_le 1) (le_refl 1)
        (by intro h; cases h) (by intro h; cases h)) := by
  have h1 := reachable_mkTree2_forkZero 0 (le_refl 0) reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_mineHonest h1 (by omega)
  exact reachable_mkTree2_forkOne 1 (le_refl 1) h2 (by omega)

private lemma reachable_stem_one_two :
    ReachableBranchTree
      (mkTree2 2 1 1 2 1 (by omega) (le_refl 2)
        (by intro h; cases h) (by intro h; cases h)) := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_mineHonest h2 (by omega)
  exact reachable_mkTree2_forkOne 2 (le_refl 2) h3 (by omega)

/-- In a reachable three-pool (`m = 2`) round tree where the two dishonest pools fork at distinct
positions with `k_1 < k_2`, the fork positions satisfy `(k_1 = 0 ∧ 1 ≤ k_2)` or
`(k_1 = 1 ∧ 2 ≤ k_2)`. -/
theorem forkPos_cases_of_lt_of_reachable {T : BranchTree 2} (hT : ReachableBranchTree T)
    (hklt : T.forkPos 0 < T.forkPos 1) :
    (T.forkPos 0 = 0 ∧ 1 ≤ T.forkPos 1) ∨ (T.forkPos 0 = 1 ∧ 2 ≤ T.forkPos 1) := by
  by_cases hl0 : T.dishonestLen 0 = 0
  · have hk0 : T.forkPos 0 = 0 := T.forkPos_eq_zero_of_dishonestLen_eq_zero 0 hl0
    exact Or.inl ⟨hk0, by omega⟩
  · have hfirst0 : IsFirstForkedSubchain T 0 := by
      rw [isFirstForkedSubchain_iff]
      refine ⟨Nat.pos_of_ne_zero hl0, fun j _ ↦ ?_⟩
      rcases fin_two_eq_zero_or_one j with rfl | rfl <;> omega
    rcases forkPos_eq_zero_or_one_of_isFirstForked hT hfirst0 with hk0 | hk0
    · exact Or.inl ⟨hk0, by omega⟩
    · exact Or.inr ⟨hk0, by omega⟩

/-! ### Section 3.1: The honest mining pool sets up the main chain (`m = 2`, Figures 3–6) -/

/-- First honest-winning tree configuration (`m = 2`): when neither dishonest pool has mined any
block (`l_1 = 0` and `l_2 = 0`), the honest pool terminates the round iff `v = 2`. -/
theorem honestTerminates_treeOne {T : BranchTree 2}
    (hl0 : T.dishonestLen 0 = 0) (hl1 : T.dishonestLen 1 = 0) :
    HonestTerminates T ↔ T.honestLen = 2 := by
  rw [honestTerminates_two_iff, T.forkPos_eq_zero_of_dishonestLen_eq_zero 0 hl0,
    T.forkPos_eq_zero_of_dishonestLen_eq_zero 1 hl1, hl0, hl1]
  omega

/-- Reachable witness for the first honest-winning tree configuration (`l_1 = l_2 = 0`, `v = 2`). -/
theorem exists_reachable_treeOne_honestTerminates :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      T.dishonestLen 0 = 0 ∧ T.dishonestLen 1 = 0 ∧ T.honestLen = 2 ∧ HonestTerminates T := by
  have h := reachable_mkTree2_addHonest 2 0 0 0 0 0 _ _ _ _ reachable_mkTree2_empty (by omega)
  refine ⟨_, h, by simp, by simp, by simp, ?_⟩
  exact (honestTerminates_treeOne (by simp) (by simp)).2 (by simp)

/-- Second honest-winning tree configuration with `k_1 = 0` (`l_2 = 0`): the honest pool
terminates the round iff `l_1 + 2 = v`. -/
theorem honestTerminates_treeTwo_forkZero {T : BranchTree 2}
    (hl1 : T.dishonestLen 1 = 0) (hk0 : T.forkPos 0 = 0) :
    HonestTerminates T ↔ T.dishonestLen 0 + 2 = T.honestLen := by
  rw [honestTerminates_two_iff, T.forkPos_eq_zero_of_dishonestLen_eq_zero 1 hl1, hk0, hl1]
  omega

/-- Subtracted form of the second honest-winning tree configuration when `0 < l_1`, `l_2 = 0`,
and `k_1 = 0`: the honest pool terminates the round iff `l_1 = v - 2` and `3 ≤ v`. -/
theorem honestTerminates_treeTwo_forkZero_sub {T : BranchTree 2}
    (hl0 : 0 < T.dishonestLen 0) (hl1 : T.dishonestLen 1 = 0) (hk0 : T.forkPos 0 = 0) :
    HonestTerminates T ↔ T.dishonestLen 0 = T.honestLen - 2 ∧ 3 ≤ T.honestLen := by
  rw [honestTerminates_treeTwo_forkZero hl1 hk0]
  omega

/-- Second honest-winning tree configuration with `k_1 = 1` (`l_2 = 0`): the honest pool
terminates the round iff `l_1 + 1 + 2 = v`. -/
theorem honestTerminates_treeTwo_forkOne {T : BranchTree 2}
    (hl1 : T.dishonestLen 1 = 0) (hk0 : T.forkPos 0 = 1) :
    HonestTerminates T ↔ T.dishonestLen 0 + 1 + 2 = T.honestLen := by
  rw [honestTerminates_two_iff, T.forkPos_eq_zero_of_dishonestLen_eq_zero 1 hl1, hk0, hl1]
  omega

/-- Subtracted form of the second honest-winning tree configuration when `0 < l_1`, `l_2 = 0`,
and `k_1 = 1`: the honest pool terminates the round iff `l_1 + 1 = v - 2` and `4 ≤ v`. -/
theorem honestTerminates_treeTwo_forkOne_sub {T : BranchTree 2}
    (hl0 : 0 < T.dishonestLen 0) (hl1 : T.dishonestLen 1 = 0) (hk0 : T.forkPos 0 = 1) :
    HonestTerminates T ↔ T.dishonestLen 0 + 1 = T.honestLen - 2 ∧ 4 ≤ T.honestLen := by
  rw [honestTerminates_treeTwo_forkOne hl1 hk0]
  omega

/-- Reachable witness for the second honest-winning tree configuration with `k_1 = 0` (`l_1 = 1`,
`l_2 = 0`, `v = 3`). -/
theorem exists_reachable_treeTwo_forkZero_honestTerminates :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ T.dishonestLen 1 = 0 ∧ T.forkPos 0 = 0 ∧ HonestTerminates T := by
  have h1 := reachable_mkTree2_forkZero 0 (le_refl 0) reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_addHonest 3 0 0 1 0 0 _ _ _ _ h1 (by omega)
  refine ⟨_, h2, by simp, by simp, by simp, ?_⟩
  exact (honestTerminates_treeTwo_forkZero (by simp) (by simp)).2 (by simp)

/-- Reachable witness for the second honest-winning tree configuration with `k_1 = 1` (`l_1 = 1`,
`l_2 = 0`, `v = 4`). -/
theorem exists_reachable_treeTwo_forkOne_honestTerminates :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ T.dishonestLen 1 = 0 ∧ T.forkPos 0 = 1 ∧ HonestTerminates T := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_addHonest 3 1 1 1 0 0 _ _ _ _ h2 (by omega)
  refine ⟨_, h3, by simp, by simp, by simp, ?_⟩
  exact (honestTerminates_treeTwo_forkOne (by simp) (by simp)).2 (by simp)

/-- Third honest-winning tree configuration when both dishonest pools fork at `k_1 = k_2 = 0`
(`0 < l_1` and `0 < l_2`). -/
theorem honestTerminates_treeThree_forkZero {T : BranchTree 2}
    (hl0 : 0 < T.dishonestLen 0) (hl1 : 0 < T.dishonestLen 1)
    (hk0 : T.forkPos 0 = 0) (hk1 : T.forkPos 1 = 0) :
    HonestTerminates T ↔
      (T.dishonestLen 0 + 2 = T.honestLen ∧
          1 ≤ T.dishonestLen 1 ∧ T.dishonestLen 1 + 2 ≤ T.honestLen) ∨
        (T.dishonestLen 1 + 2 = T.honestLen ∧
          1 ≤ T.dishonestLen 0 ∧ T.dishonestLen 0 + 2 ≤ T.honestLen) := by
  rw [honestTerminates_two_iff, hk0, hk1]
  omega

/-- Third honest-winning tree configuration when both dishonest pools fork at `k_1 = k_2 = 1`
(`0 < l_1` and `0 < l_2`), incorporating the symmetric `2 ≤ l_1 + 1` bound in the second
disjunct. -/
theorem honestTerminates_treeThree_forkOne {T : BranchTree 2}
    (hl0 : 0 < T.dishonestLen 0) (hl1 : 0 < T.dishonestLen 1)
    (hk0 : T.forkPos 0 = 1) (hk1 : T.forkPos 1 = 1) :
    HonestTerminates T ↔
      (T.dishonestLen 0 + 1 + 2 = T.honestLen ∧
          2 ≤ T.dishonestLen 1 + 1 ∧ T.dishonestLen 1 + 1 + 2 ≤ T.honestLen) ∨
        (T.dishonestLen 1 + 1 + 2 = T.honestLen ∧
          2 ≤ T.dishonestLen 0 + 1 ∧ T.dishonestLen 0 + 1 + 2 ≤ T.honestLen) := by
  rw [honestTerminates_two_iff, hk0, hk1]
  omega

/-- Reachable witness for the third honest-winning tree configuration with `k_1 = k_2 = 0`
(`l_1 = 1`, `l_2 = 1`, `v = 3`). -/
theorem exists_reachable_treeThree_forkZero_honestTerminates :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧
        T.forkPos 0 = 0 ∧ T.forkPos 1 = 0 ∧ HonestTerminates T := by
  have h1 := reachable_mkTree2_forkZero 0 (le_refl 0) reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkOne 0 (le_refl 0) h1 (by omega)
  have h3 := reachable_mkTree2_addHonest 3 0 0 1 0 1 _ _ _ _ h2 (by omega)
  refine ⟨_, h3, by simp, by simp, by simp, by simp, ?_⟩
  exact (honestTerminates_treeThree_forkZero (by simp) (by simp) (by simp) (by simp)).2
    (Or.inl ⟨by simp, by simp, by simp⟩)

/-- Reachable witness for the third honest-winning tree configuration with `k_1 = k_2 = 1`
(`l_1 = 1`, `l_2 = 2`, `v = 5`). -/
theorem exists_reachable_treeThree_forkOne_honestTerminates :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧
        T.forkPos 0 = 1 ∧ T.forkPos 1 = 1 ∧ HonestTerminates T := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_forkOne 1 (le_refl 1) h2 (by omega)
  have h4 := reachable_mkTree2_extOne (by omega) h3 (by omega)
  have h5 := reachable_mkTree2_addHonest 4 1 1 1 1 2 _ _ _ _ h4 (by omega)
  refine ⟨_, h5, by simp, by simp, by simp, by simp, ?_⟩
  exact (honestTerminates_treeThree_forkOne (by simp) (by simp) (by simp) (by simp)).2
    (Or.inr ⟨by simp, by simp, by simp⟩)

/-- Fourth honest-winning tree configuration when the two dishonest pools fork at distinct
positions with `k_1 = 0` and `1 ≤ k_2` (`0 < l_1` and `0 < l_2`). -/
theorem honestTerminates_treeFour_forkZero {T : BranchTree 2}
    (hl0 : 0 < T.dishonestLen 0) (hl1 : 0 < T.dishonestLen 1)
    (hk0 : T.forkPos 0 = 0) (hk1 : 1 ≤ T.forkPos 1) :
    HonestTerminates T ↔
      (T.dishonestLen 0 + 2 = T.honestLen ∧
          2 ≤ T.dishonestLen 1 + T.forkPos 1 ∧
          T.dishonestLen 1 + T.forkPos 1 + 2 ≤ T.honestLen) ∨
        (T.dishonestLen 1 + T.forkPos 1 + 2 = T.honestLen ∧
          1 ≤ T.dishonestLen 0 ∧ T.dishonestLen 0 + 2 ≤ T.honestLen) := by
  rw [honestTerminates_two_iff, hk0]
  omega

/-- Fourth honest-winning tree configuration when the two dishonest pools fork at distinct
positions with `k_1 = 1` and `2 ≤ k_2` (`0 < l_1` and `0 < l_2`). -/
theorem honestTerminates_treeFour_forkOne {T : BranchTree 2}
    (hl0 : 0 < T.dishonestLen 0) (hl1 : 0 < T.dishonestLen 1)
    (hk0 : T.forkPos 0 = 1) (hk1 : 2 ≤ T.forkPos 1) :
    HonestTerminates T ↔
      (T.dishonestLen 0 + 1 + 2 = T.honestLen ∧
          3 ≤ T.dishonestLen 1 + T.forkPos 1 ∧
          T.dishonestLen 1 + T.forkPos 1 + 2 ≤ T.honestLen) ∨
        (T.dishonestLen 1 + T.forkPos 1 + 2 = T.honestLen ∧
          2 ≤ T.dishonestLen 0 + 1 ∧ T.dishonestLen 0 + 1 + 2 ≤ T.honestLen) := by
  rw [honestTerminates_two_iff, hk0]
  omega

/-- Reachable witness for the fourth honest-winning tree configuration with `k_1 = 0` and
`1 ≤ k_2` (`k_1 = 0`, `l_1 = 1`, `k_2 = 1`, `l_2 = 1`, `v = 4`). -/
theorem exists_reachable_treeFour_forkZero_honestTerminates :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧
        T.forkPos 0 = 0 ∧ 1 ≤ T.forkPos 1 ∧ HonestTerminates T := by
  have h := reachable_mkTree2_addHonest 3 1 0 1 1 1 _ _ _ _ reachable_stem_zero_one (by omega)
  refine ⟨_, h, by simp, by simp, by simp, by simp, ?_⟩
  exact (honestTerminates_treeFour_forkZero (by simp) (by simp) (by simp) (by simp)).2
    (Or.inr ⟨by simp, by simp, by simp⟩)

/-- Reachable witness for the fourth honest-winning tree configuration with `k_1 = 1` and
`2 ≤ k_2` (`k_1 = 1`, `l_1 = 1`, `k_2 = 2`, `l_2 = 1`, `v = 5`). -/
theorem exists_reachable_treeFour_forkOne_honestTerminates :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧
        T.forkPos 0 = 1 ∧ 2 ≤ T.forkPos 1 ∧ HonestTerminates T := by
  have h := reachable_mkTree2_addHonest 3 2 1 1 2 1 _ _ _ _ reachable_stem_one_two (by omega)
  refine ⟨_, h, by simp, by simp, by simp, by simp, ?_⟩
  exact (honestTerminates_treeFour_forkOne (by simp) (by simp) (by simp) (by simp)).2
    (Or.inr ⟨by simp, by simp, by simp⟩)

/-! ### Section 3.2: One dishonest mining pool sets up the main chain (`m = 2`, Figures 7–10) -/

/-- First dishonest-winning tree configuration (`m = 2`): when the second dishonest pool has not
forked (`l_2 = 0`) and the honest pool has mined no blocks after the first dishonest pool's fork
(`v = k_1`), the first dishonest pool can terminate the round iff `2 ≤ l_1`. -/
theorem dishonestCanTerminate_treeOne {T : BranchTree 2}
    (hl1 : T.dishonestLen 1 = 0) (hv : T.honestLen = T.forkPos 0) :
    DishonestCanTerminate T 0 ↔ 2 ≤ T.dishonestLen 0 := by
  rw [dishonestCanTerminate_zero_two_iff, T.forkPos_eq_zero_of_dishonestLen_eq_zero 1 hl1, hl1, hv]
  omega

/-- Reachable witness for the first dishonest-winning tree configuration (`k_1 = 1`, `v = 1`,
`l_1 = 2`, `l_2 = 0`). -/
theorem exists_reachable_treeOne_dishonestCanTerminate :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      T.dishonestLen 1 = 0 ∧ T.honestLen = T.forkPos 0 ∧
        2 ≤ T.dishonestLen 0 ∧ DishonestCanTerminate T 0 := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_extZero (by omega) h2 (by omega)
  refine ⟨_, h3, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_treeOne (by simp) (by simp)).2 (by simp)

/-- Second dishonest-winning tree configuration with `k_1 = 0` (`k_1 + 1 ≤ v` and `l_2 = 0`): the
first dishonest pool can terminate the round iff `v + 2 ≤ l_1` and `1 ≤ v`. -/
theorem dishonestCanTerminate_treeTwo_forkZero {T : BranchTree 2}
    (hv : T.forkPos 0 + 1 ≤ T.honestLen) (hl1 : T.dishonestLen 1 = 0) (hk0 : T.forkPos 0 = 0) :
    DishonestCanTerminate T 0 ↔ T.honestLen + 2 ≤ T.dishonestLen 0 ∧ 1 ≤ T.honestLen := by
  rw [dishonestCanTerminate_zero_two_iff, T.forkPos_eq_zero_of_dishonestLen_eq_zero 1 hl1, hl1, hk0]
  omega

/-- Second dishonest-winning tree configuration with `k_1 = 1` (`k_1 + 1 ≤ v` and `l_2 = 0`): the
first dishonest pool can terminate the round iff `v + 2 ≤ l_1 + 1` and `2 ≤ v`. -/
theorem dishonestCanTerminate_treeTwo_forkOne {T : BranchTree 2}
    (hv : T.forkPos 0 + 1 ≤ T.honestLen) (hl1 : T.dishonestLen 1 = 0) (hk0 : T.forkPos 0 = 1) :
    DishonestCanTerminate T 0 ↔ T.honestLen + 2 ≤ T.dishonestLen 0 + 1 ∧ 2 ≤ T.honestLen := by
  rw [dishonestCanTerminate_zero_two_iff, T.forkPos_eq_zero_of_dishonestLen_eq_zero 1 hl1, hl1, hk0]
  omega

/-- Reachable witness for the second dishonest-winning tree configuration with `k_1 = 0` (`v = 1`,
`l_1 = 3`, `l_2 = 0`). -/
theorem exists_reachable_treeTwo_forkZero_dishonestCanTerminate :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.dishonestLen 1 = 0 ∧ T.forkPos 0 = 0 ∧ DishonestCanTerminate T 0 := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 0 (Nat.zero_le 1) h1 (by omega)
  have h3 := reachable_mkTree2_addZero 2 1 0 1 0 0 _ _ _ _ (by omega) (by omega) h2
  refine ⟨_, h3, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_treeTwo_forkZero (by simp) (by simp) (by simp)).2 ⟨by simp, by simp⟩

/-- Reachable witness for the second dishonest-winning tree configuration with `k_1 = 1` (`v = 2`,
`l_1 = 3`, `l_2 = 0`). -/
theorem exists_reachable_treeTwo_forkOne_dishonestCanTerminate :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.dishonestLen 1 = 0 ∧ T.forkPos 0 = 1 ∧ DishonestCanTerminate T 0 := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_mineHonest h2 (by omega)
  have h4 := reachable_mkTree2_addZero 2 2 1 1 0 0 _ _ _ _ (by omega) (by omega) h3
  refine ⟨_, h4, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_treeTwo_forkOne (by simp) (by simp) (by simp)).2 ⟨by simp, by simp⟩

/-- Third dishonest-winning tree configuration when both dishonest pools fork at `k_1 = k_2 = 0`:
one of the two dishonest pools can terminate the round iff
`max (v + 2) (l_2 + 2) ≤ l_1` or `max (v + 2) (l_1 + 2) ≤ l_2`. -/
theorem dishonestCanTerminate_treeThree_forkZero {T : BranchTree 2}
    (hk0 : T.forkPos 0 = 0) (hk1 : T.forkPos 1 = 0) :
    (DishonestCanTerminate T 0 ∨ DishonestCanTerminate T 1) ↔
      max (T.honestLen + 2) (T.dishonestLen 1 + 2) ≤ T.dishonestLen 0 ∨
        max (T.honestLen + 2) (T.dishonestLen 0 + 2) ≤ T.dishonestLen 1 := by
  rw [dishonestCanTerminate_zero_two_iff, dishonestCanTerminate_one_two_iff, hk0, hk1]
  omega

/-- Third dishonest-winning tree configuration when both dishonest pools fork at `k_1 = k_2 = 1`:
one of the two dishonest pools can terminate the round iff
`max (v + 2) (l_2 + 3) ≤ l_1 + 1` or `max (v + 2) (l_1 + 3) ≤ l_2 + 1`. -/
theorem dishonestCanTerminate_treeThree_forkOne {T : BranchTree 2}
    (hk0 : T.forkPos 0 = 1) (hk1 : T.forkPos 1 = 1) :
    (DishonestCanTerminate T 0 ∨ DishonestCanTerminate T 1) ↔
      max (T.honestLen + 2) (T.dishonestLen 1 + 3) ≤ T.dishonestLen 0 + 1 ∨
        max (T.honestLen + 2) (T.dishonestLen 0 + 3) ≤ T.dishonestLen 1 + 1 := by
  rw [dishonestCanTerminate_zero_two_iff, dishonestCanTerminate_one_two_iff, hk0, hk1]
  omega

/-- Reachable witness for the third dishonest-winning tree configuration with `k_1 = k_2 = 0`
(`v = 1`, `l_1 = 3`, `l_2 = 1`). -/
theorem exists_reachable_treeThree_forkZero_dishonestCanTerminate :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.forkPos 0 = 0 ∧ T.forkPos 1 = 0 ∧
        (DishonestCanTerminate T 0 ∨ DishonestCanTerminate T 1) := by
  have h1 := reachable_mkTree2_forkZero 0 (le_refl 0) reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkOne 0 (le_refl 0) h1 (by omega)
  have h3 := reachable_mkTree2_mineHonest h2 (by omega)
  have h4 := reachable_mkTree2_addZero 2 1 0 1 0 1 _ _ _ _ (by omega) (by omega) h3
  refine ⟨_, h4, by simp, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_treeThree_forkZero (by simp) (by simp)).2 (Or.inl (by simp))

/-- Reachable witness for the third dishonest-winning tree configuration with `k_1 = k_2 = 1`
(`v = 2`, `l_1 = 4`, `l_2 = 1`). -/
theorem exists_reachable_treeThree_forkOne_dishonestCanTerminate :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.forkPos 0 = 1 ∧ T.forkPos 1 = 1 ∧
        (DishonestCanTerminate T 0 ∨ DishonestCanTerminate T 1) := by
  have h1 := reachable_mkTree2_mineHonest reachable_mkTree2_empty (by omega)
  have h2 := reachable_mkTree2_forkZero 1 (le_refl 1) h1 (by omega)
  have h3 := reachable_mkTree2_forkOne 1 (le_refl 1) h2 (by omega)
  have h4 := reachable_mkTree2_mineHonest h3 (by omega)
  have h5 := reachable_mkTree2_addZero 3 2 1 1 1 1 _ _ _ _ (by omega) (by omega) h4
  refine ⟨_, h5, by simp, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_treeThree_forkOne (by simp) (by simp)).2 (Or.inl (by simp))

/-- Fourth dishonest-winning tree configuration with the first dishonest pool winning under
`k_1 = 0`: `DishonestCanTerminate T 0` holds iff `max (v + 2) (l_2 + k_2 + 2) ≤ l_1`. -/
theorem dishonestCanTerminate_zero_treeFour_forkZero {T : BranchTree 2}
    (hk0 : T.forkPos 0 = 0) :
    DishonestCanTerminate T 0 ↔
      max (T.honestLen + 2) (T.dishonestLen 1 + T.forkPos 1 + 2) ≤ T.dishonestLen 0 := by
  rw [dishonestCanTerminate_zero_two_iff, hk0]
  omega

/-- Fourth dishonest-winning tree configuration with the first dishonest pool winning under
`k_1 = 1`: `DishonestCanTerminate T 0` holds iff `max (v + 2) (l_2 + k_2 + 2) ≤ l_1 + 1`. -/
theorem dishonestCanTerminate_zero_treeFour_forkOne {T : BranchTree 2}
    (hk0 : T.forkPos 0 = 1) :
    DishonestCanTerminate T 0 ↔
      max (T.honestLen + 2) (T.dishonestLen 1 + T.forkPos 1 + 2) ≤ T.dishonestLen 0 + 1 := by
  rw [dishonestCanTerminate_zero_two_iff, hk0]
  omega

/-- Full two-case characterization of the first dishonest pool winning in a reachable tree when
`k_1 < k_2`. -/
theorem dishonestCanTerminate_zero_treeFour_of_reachable {T : BranchTree 2}
    (hT : ReachableBranchTree T) (hklt : T.forkPos 0 < T.forkPos 1) :
    DishonestCanTerminate T 0 ↔
      (T.forkPos 0 = 0 ∧ 1 ≤ T.forkPos 1 ∧
          max (T.honestLen + 2) (T.dishonestLen 1 + T.forkPos 1 + 2) ≤ T.dishonestLen 0) ∨
        (T.forkPos 0 = 1 ∧ 2 ≤ T.forkPos 1 ∧
          max (T.honestLen + 2) (T.dishonestLen 1 + T.forkPos 1 + 2) ≤ T.dishonestLen 0 + 1) := by
  rcases forkPos_cases_of_lt_of_reachable hT hklt with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
  · rw [dishonestCanTerminate_zero_treeFour_forkZero hk0]
    omega
  · rw [dishonestCanTerminate_zero_treeFour_forkOne hk0]
    omega

/-- Fourth dishonest-winning tree configuration with the second dishonest pool winning under
`k_1 = 0`: `DishonestCanTerminate T 1` holds iff `max (v + 2) (l_1 + 2) ≤ l_2 + k_2`. -/
theorem dishonestCanTerminate_one_treeFour_forkZero {T : BranchTree 2}
    (hk0 : T.forkPos 0 = 0) :
    DishonestCanTerminate T 1 ↔
      max (T.honestLen + 2) (T.dishonestLen 0 + 2) ≤ T.dishonestLen 1 + T.forkPos 1 := by
  rw [dishonestCanTerminate_one_two_iff, hk0]
  omega

/-- Fourth dishonest-winning tree configuration with the second dishonest pool winning under
`k_1 = 1`: `DishonestCanTerminate T 1` holds iff `max (v + 2) (l_1 + 3) ≤ l_2 + k_2`. -/
theorem dishonestCanTerminate_one_treeFour_forkOne {T : BranchTree 2}
    (hk0 : T.forkPos 0 = 1) :
    DishonestCanTerminate T 1 ↔
      max (T.honestLen + 2) (T.dishonestLen 0 + 3) ≤ T.dishonestLen 1 + T.forkPos 1 := by
  rw [dishonestCanTerminate_one_two_iff, hk0]
  omega

/-- Full two-case characterization of the second dishonest pool winning in a reachable tree when
`k_1 < k_2`. -/
theorem dishonestCanTerminate_one_treeFour_of_reachable {T : BranchTree 2}
    (hT : ReachableBranchTree T) (hklt : T.forkPos 0 < T.forkPos 1) :
    DishonestCanTerminate T 1 ↔
      (T.forkPos 0 = 0 ∧ 1 ≤ T.forkPos 1 ∧
          max (T.honestLen + 2) (T.dishonestLen 0 + 2) ≤ T.dishonestLen 1 + T.forkPos 1) ∨
        (T.forkPos 0 = 1 ∧ 2 ≤ T.forkPos 1 ∧
          max (T.honestLen + 2) (T.dishonestLen 0 + 3) ≤ T.dishonestLen 1 + T.forkPos 1) := by
  rcases forkPos_cases_of_lt_of_reachable hT hklt with ⟨hk0, hk1⟩ | ⟨hk0, hk1⟩
  · rw [dishonestCanTerminate_one_treeFour_forkZero hk0]
    omega
  · rw [dishonestCanTerminate_one_treeFour_forkOne hk0]
    omega

/-- Reachable witness for the fourth dishonest-winning tree configuration where the first
dishonest pool wins with `k_1 = 0` and `1 ≤ k_2` (`v = 1`, `k_1 = 0`, `l_1 = 4`, `k_2 = 1`,
`l_2 = 1`). -/
theorem exists_reachable_treeFour_forkZero_dishonestZero :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.forkPos 0 = 0 ∧ 1 ≤ T.forkPos 1 ∧ DishonestCanTerminate T 0 := by
  have h := reachable_mkTree2_addZero 3 1 0 1 1 1 _ _ _ _ (by omega) (by omega)
    reachable_stem_zero_one
  refine ⟨_, h, by simp, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_zero_treeFour_forkZero (by simp)).2 (by simp)

/-- Reachable witness for the fourth dishonest-winning tree configuration where the first
dishonest pool wins with `k_1 = 1` and `2 ≤ k_2` (`v = 2`, `k_1 = 1`, `l_1 = 4`, `k_2 = 2`,
`l_2 = 1`). -/
theorem exists_reachable_treeFour_forkOne_dishonestZero :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.forkPos 0 = 1 ∧ 2 ≤ T.forkPos 1 ∧ DishonestCanTerminate T 0 := by
  have h := reachable_mkTree2_addZero 3 2 1 1 2 1 _ _ _ _ (by omega) (by omega)
    reachable_stem_one_two
  refine ⟨_, h, by simp, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_zero_treeFour_forkOne (by simp)).2 (by simp)

/-- Reachable witness for the fourth dishonest-winning tree configuration where the second
dishonest pool wins with `k_1 = 0` and `1 ≤ k_2` (`v = 1`, `k_1 = 0`, `l_1 = 1`, `k_2 = 1`,
`l_2 = 2`). -/
theorem exists_reachable_treeFour_forkZero_dishonestOne :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.forkPos 0 = 0 ∧ 1 ≤ T.forkPos 1 ∧ DishonestCanTerminate T 1 := by
  have h := reachable_mkTree2_extOne (by omega) reachable_stem_zero_one (by omega)
  refine ⟨_, h, by simp, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_one_treeFour_forkZero (by simp)).2 (by simp)

/-- Reachable witness for the fourth dishonest-winning tree configuration where the second
dishonest pool wins with `k_1 = 1` and `2 ≤ k_2` (`v = 2`, `k_1 = 1`, `l_1 = 1`, `k_2 = 2`,
`l_2 = 2`). -/
theorem exists_reachable_treeFour_forkOne_dishonestOne :
    ∃ T : BranchTree 2, ReachableBranchTree T ∧
      0 < T.dishonestLen 0 ∧ 0 < T.dishonestLen 1 ∧ T.forkPos 0 + 1 ≤ T.honestLen ∧
        T.forkPos 0 = 1 ∧ 2 ≤ T.forkPos 1 ∧ DishonestCanTerminate T 1 := by
  have h := reachable_mkTree2_extOne (by omega) reachable_stem_one_two (by omega)
  refine ⟨_, h, by simp, by simp, by simp, by simp, by simp, ?_⟩
  exact (dishonestCanTerminate_one_treeFour_forkOne (by simp)).2 (by simp)

end Papers.arxiv_2201_10087
