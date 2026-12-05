module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ching-Lueh Chang, "Deterministic metric
   $1$-median selection with very few queries", arXiv:2201.01436,
   https://arxiv.org/abs/2201.01436, DOI: https://doi.org/10.1016/j.tcs.2024.114720. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Sort.Merge
public import Papers.arxiv_2201_01436.ExpanderMedianCore
public import Papers.arxiv_2201_01436.QueryModel
public import Papers.arxiv_2201_01436.ShearExpanderTransport

import Mathlib.Data.Nat.Log

/-!
# Step-Counted Merge Sort, Linear-Time Core Peeling, and Binary Search in `TimeM`

Step-counted (`Cslib.Algorithms.Lean.TimeM`) algorithmic subroutines for the deterministic
nonadaptive metric $1$-median upper bound (Theorem 6, , Chang 2017) in
Ching-Lueh Chang, *Deterministic metric $1$-median selection with very few queries*
(`arXiv:2201.01436`): `O(L \log L)` comparison merge sort via `Cslib`'s `List.mergeSortM`,
`O(n^2)` exact brute-force $1$-median for bounded instance sizes, linear-time `O(nD)` array-based
`(τ, k)`-core peeling on regular graphs, and binary search over the sorted queried expander edge
weights.

## Main definitions

* `Papers.arxiv_2201_01436.mergeSortTimed`, `Papers.arxiv_2201_01436.exactMedianTimed`:
  `TimeM`-accounted merge sort and brute-force finite $1$-median selector.
* `Papers.arxiv_2201_01436.peelCoreTimed`, `Papers.arxiv_2201_01436.probeCoreTimed`:
  linear-time `O(nD)` array-based `(τ, k)`-core peeling and nonemptiness witness extraction.
* `Papers.arxiv_2201_01436.bsearchCoreTimed`, `Papers.arxiv_2201_01436.expanderSelectTimed`:
  binary search over sorted edge distances and full `O(n D \log(nD))`-step post-processing.

## Main results

* `Papers.arxiv_2201_01436.mergeSortTimed_perm`,
  `Papers.arxiv_2201_01436.mergeSortTimed_pairwise`,
  `Papers.arxiv_2201_01436.time_mergeSortTimed_le`: permutation preservation, sortedness, and
  `L * (Nat.clog 2 L + 1) + 1` time bound for `mergeSortTimed`.
* `Papers.arxiv_2201_01436.probeCoreTimed_time_le`,
  `Papers.arxiv_2201_01436.expanderSelectTimed_time_le`: linear `O(nD)` per-probe and
  `O(n D \log(nD))` total `TimeM` step-count bounds.
-/

public section

namespace Papers.arxiv_2201_01436

open Finset
open Cslib.Algorithms.Lean (TimeM)
open scoped BigOperators

/-! ### 1. Step-counted `List.mergeSortM` in `Cslib.Algorithms.Lean.TimeM` -/

/-- Comparison step in `TimeM ℕ Bool` charging 1 tick per comparison `decide (x ≤ y)`. -/
def cmpLeTimed {α : Type} [LE α] [DecidableLE α] (x y : α) : TimeM ℕ Bool :=
  ⟨decide (x ≤ y), 1⟩

/-- Monadic merge-sort in `Cslib.Algorithms.Lean.TimeM` merging halves via `Cslib`'s `List.mergeM`
and charging 1 tick per comparison. -/
def mergeSortTimed {α : Type} [LE α] [DecidableLE α] : List α → TimeM ℕ (List α)
  | [] => pure []
  | [a] => pure [a]
  | a :: b :: rest => do
    let l := a :: b :: rest
    let mid := (l.length + 1) / 2
    List.mergeM (← mergeSortTimed (l.take mid)) (← mergeSortTimed (l.drop mid)) cmpLeTimed
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- Pure functional reference for `mergeSortTimed`, agreeing with `(mergeSortTimed xs).ret`. -/
def mergeSortPure {α : Type} [LE α] [DecidableLE α] : List α → List α
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    let l := a :: b :: rest
    let mid := (l.length + 1) / 2
    List.merge (mergeSortPure (l.take mid)) (mergeSortPure (l.drop mid)) fun x y ↦ decide (x ≤ y)
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private lemma ret_mergeM_cmpLeTimed {α : Type} [LE α] [DecidableLE α] (xs ys : List α) :
    (List.mergeM xs ys (cmpLeTimed (α := α))).ret =
      List.merge xs ys (fun x y ↦ decide (x ≤ y)) := by
  have h := TimeM.isMonadHom_pure_ret.map_listMergeM xs ys (cmpLeTimed (α := α))
  simpa [cmpLeTimed] using congrArg Id.run h

/-- `mergeSortTimed xs` returns `mergeSortPure xs`. -/
@[simp]
theorem ret_mergeSortTimed {α : Type} [LE α] [DecidableLE α] :
    ∀ xs : List α, (mergeSortTimed xs).ret = mergeSortPure xs
  | [] => by simp [mergeSortTimed, mergeSortPure]
  | [a] => by simp [mergeSortTimed, mergeSortPure]
  | a :: b :: rest => by
    let l := a :: b :: rest
    let mid := (l.length + 1) / 2
    have ih1 := ret_mergeSortTimed (l.take mid)
    have ih2 := ret_mergeSortTimed (l.drop mid)
    unfold mergeSortTimed mergeSortPure
    simp only [TimeM.ret_bind, ret_mergeM_cmpLeTimed, l, mid] at ih1 ih2 ⊢
    rw [ih1, ih2]
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- `mergeSortTimed xs` returns a permutation of `xs`. -/
theorem mergeSortTimed_perm {α : Type} [LE α] [DecidableLE α] :
    ∀ xs : List α, (mergeSortTimed xs).ret.Perm xs
  | [] => by simp [mergeSortPure]
  | [a] => by simp [mergeSortPure]
  | a :: b :: rest => by
    let l := a :: b :: rest
    let mid := (l.length + 1) / 2
    have ih1 := mergeSortTimed_perm (l.take mid)
    have ih2 := mergeSortTimed_perm (l.drop mid)
    rw [ret_mergeSortTimed] at ih1 ih2 ⊢
    unfold mergeSortPure
    exact (List.merge_perm_append _).trans ((ih1.append ih2).trans (by rw [List.take_append_drop]))
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

private lemma pairwise_merge_le {α : Type} [LE α] [DecidableLE α]
    (htrans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c)
    (htotal : ∀ a b : α, a ≤ b ∨ b ≤ a) :
    ∀ (xs ys : List α), xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      (List.merge xs ys fun x y ↦ decide (x ≤ y)).Pairwise (· ≤ ·)
  | [], ys, _, hy => by simpa [← ret_mergeM_cmpLeTimed] using hy
  | x :: xs, [], hx, _ => by simpa [← ret_mergeM_cmpLeTimed] using hx
  | x :: xs, y :: ys, hx, hy => by
    obtain ⟨hxs, hx'⟩ := List.pairwise_cons.mp hx
    obtain ⟨hys, hy'⟩ := List.pairwise_cons.mp hy
    rw [← ret_mergeM_cmpLeTimed, List.cons_mergeM_cons]
    by_cases hxy : x ≤ y
    · simp only [cmpLeTimed, hxy, decide_true, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
        ret_mergeM_cmpLeTimed]
      refine List.pairwise_cons.mpr
        ⟨fun z hz ↦ ?_, pairwise_merge_le htrans htotal xs (y :: ys) hx' hy⟩
      rcases List.mem_append.mp ((List.merge_perm_append _).subset hz) with hzx | hzy
      · exact hxs z hzx
      · rcases List.mem_cons.mp hzy with rfl | hzy'
        · exact hxy
        · exact htrans x y z hxy (hys z hzy')
    · have hyx : y ≤ x := (htotal x y).resolve_left hxy
      simp only [cmpLeTimed, hxy, decide_false, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, ret_mergeM_cmpLeTimed]
      refine List.pairwise_cons.mpr
        ⟨fun z hz ↦ ?_, pairwise_merge_le htrans htotal (x :: xs) ys hx hy'⟩
      rcases List.mem_append.mp ((List.merge_perm_append _).subset hz) with hzx | hzy
      · rcases List.mem_cons.mp hzx with rfl | hzx'
        · exact hyx
        · exact htrans y x z hyx (hxs z hzx')
      · exact hys z hzy

/-- `mergeSortTimed xs` returns a `(· ≤ ·)`-sorted list on any linearly preordered type. -/
theorem mergeSortTimed_pairwise {α : Type} [LE α] [DecidableLE α]
    (htrans : ∀ a b c : α, a ≤ b → b ≤ c → a ≤ c)
    (htotal : ∀ a b : α, a ≤ b ∨ b ≤ a) :
    ∀ xs : List α, (mergeSortTimed xs).ret.Pairwise (· ≤ ·)
  | [] => by simp [mergeSortPure]
  | [a] => by simp [mergeSortPure]
  | a :: b :: rest => by
    let l := a :: b :: rest
    let mid := (l.length + 1) / 2
    have ih1 := mergeSortTimed_pairwise htrans htotal (l.take mid)
    have ih2 := mergeSortTimed_pairwise htrans htotal (l.drop mid)
    rw [ret_mergeSortTimed] at ih1 ih2 ⊢
    unfold mergeSortPure
    exact pairwise_merge_le htrans htotal _ _ ih1 ih2
termination_by l => l.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-- `mergeSortPure xs` preserves list length. -/
@[simp]
theorem length_mergeSortPure {α : Type} [LE α] [DecidableLE α] (xs : List α) :
    (mergeSortPure xs).length = xs.length := by
  rw [← ret_mergeSortTimed]
  exact (mergeSortTimed_perm xs).length_eq

/-- `(mergeSortTimed xs).ret` preserves list length. -/
theorem length_ret_mergeSortTimed {α : Type} [LE α] [DecidableLE α] (xs : List α) :
    (mergeSortTimed xs).ret.length = xs.length :=
  (mergeSortTimed_perm xs).length_eq

private lemma time_mergeM_cmpLeTimed_le {α : Type} [LE α] [DecidableLE α] :
    ∀ (xs ys : List α), (List.mergeM xs ys (cmpLeTimed (α := α))).time ≤ xs.length + ys.length
  | [], ys => by simp
  | x :: xs, [] => by simp
  | x :: xs, y :: ys => by
    rw [List.cons_mergeM_cons]
    have ihx := time_mergeM_cmpLeTimed_le xs (y :: ys)
    have ihy := time_mergeM_cmpLeTimed_le (x :: xs) ys
    simp only [cmpLeTimed, TimeM.time_bind]
    split_ifs <;> simp only [TimeM.time_bind, TimeM.time_pure, List.length_cons] at ihx ihy ⊢ <;>
      omega

/-- `mergeSortTimed xs` incurs at most `xs.length * Nat.clog 2 xs.length` comparison ticks. -/
theorem time_mergeSortTimed_le {α : Type} [LE α] [DecidableLE α] :
    ∀ xs : List α, (mergeSortTimed xs).time ≤ xs.length * Nat.clog 2 xs.length
  | [] => by simp [mergeSortTimed]
  | [a] => by simp [mergeSortTimed]
  | a :: b :: rest => by
    set l := a :: b :: rest
    set mid := (l.length + 1) / 2
    have hlr1 : (l.take mid).length = (l.length + 1) / 2 := by
      simp only [List.length_take, mid, l, List.length_cons]; omega
    have hlr2 : (l.drop mid).length = l.length / 2 := by
      simp only [List.length_drop, mid, l, List.length_cons]; omega
    have ih1 := time_mergeSortTimed_le (l.take mid)
    have ih2 := time_mergeSortTimed_le (l.drop mid)
    have hsum_len : (l.take mid).length + (l.drop mid).length = l.length := by omega
    have hL2 : 2 ≤ l.length := by simp [l]
    have hc_pos : 1 ≤ Nat.clog 2 l.length := Nat.clog_pos (by decide) (by omega)
    have hpow : l.length ≤ 2 ^ Nat.clog 2 l.length := Nat.le_pow_clog (by decide) l.length
    have hhalf_le : (l.length + 1) / 2 ≤ 2 ^ (Nat.clog 2 l.length - 1) := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Nat.clog 2 l.length ≠ 0)
      rw [hc, Nat.pow_succ'] at hpow
      rw [hc, Nat.succ_sub_one]
      omega
    have hc1 : Nat.clog 2 (l.take mid).length ≤ Nat.clog 2 l.length - 1 := by
      rw [hlr1]; exact (Nat.clog_le_iff_le_pow (by decide)).mpr hhalf_le
    have hc2 : Nat.clog 2 (l.drop mid).length ≤ Nat.clog 2 l.length - 1 := by
      rw [hlr2]; exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    have ht1 := ih1.trans (Nat.mul_le_mul_left _ hc1)
    have ht2 := ih2.trans (Nat.mul_le_mul_left _ hc2)
    have htm := time_mergeM_cmpLeTimed_le (mergeSortTimed (l.take mid)).ret
      (mergeSortTimed (l.drop mid)).ret
    rw [length_ret_mergeSortTimed, length_ret_mergeSortTimed, hsum_len] at htm
    have hmul : (l.take mid).length * (Nat.clog 2 l.length - 1) +
        (l.drop mid).length * (Nat.clog 2 l.length - 1) + l.length =
        l.length * Nat.clog 2 l.length := by
      rw [← Nat.add_mul, hsum_len]
      cases hcl : Nat.clog 2 l.length with
      | zero => omega
      | succ c => simp [Nat.mul_succ]
    unfold mergeSortTimed
    simp only [TimeM.time_bind, l, mid] at ht1 ht2 htm hmul ⊢
    omega
termination_by xs => xs.length
decreasing_by
  all_goals simp only [List.length_take, List.length_drop, List.length_cons]; omega

/-! ### 2. Exact `O(n ^ 2)`-time `1`-median routine for the small-`n` regime -/

/-- Row-sum accumulator in `TimeM` charging 1 tick per entry. -/
def rowSumTimed {α : Type} [Add α] [Zero α] (n i : ℕ) (arr : Array α) :
    ℕ → α → TimeM ℕ α
  | 0, acc => pure acc
  | j + 1, acc => do
    TimeM.tick 1
    rowSumTimed n i arr j (acc + arr.getD (i * n + j) 0)

private lemma ret_rowSumTimed_eq_sum {n i : ℕ} (arr : Array ℝ)
    (f : ℕ → ℕ → ℝ) (hf : ∀ j < n, arr.getD (i * n + j) 0 = f i j) :
    ∀ k ≤ n, ∀ acc : ℝ, (rowSumTimed n i arr k acc).ret = acc + ∑ j ∈ range k, f i j
  | 0, _, acc => by simp [rowSumTimed]
  | k + 1, hk, acc => by
    simp only [rowSumTimed, TimeM.ret_bind]
    rw [ret_rowSumTimed_eq_sum arr f hf k (by omega), hf k (by omega), sum_range_succ]
    ring

private lemma time_rowSumTimed {α : Type} [Add α] [Zero α] (n i : ℕ) (arr : Array α)
    (k : ℕ) (acc : α) : (rowSumTimed n i arr k acc).time = k := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    simp only [rowSumTimed, TimeM.time_bind, TimeM.time_tick, ih]
    omega

private lemma ret_rowSumTimed_ratCast (n i : ℕ) (arr : Array ℚ) (k : ℕ) (acc : ℚ) :
    (rowSumTimed n i (arr.map fun q : ℚ ↦ (q : ℝ)) k (acc : ℝ)).ret =
      ((rowSumTimed n i arr k acc).ret : ℝ) := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih =>
    have hget : (arr.map fun q : ℚ ↦ (q : ℝ)).getD (i * n + k) 0 =
        ((arr.getD (i * n + k) 0 : ℚ) : ℝ) := by
      simp only [Array.getD, Array.size_map]
      split_ifs with h <;> simp
    simp only [rowSumTimed, TimeM.ret_bind, hget, ← Rat.cast_add]
    exact ih _

/-- Minimum-cost row scan in `TimeM` charging 1 tick per comparison. -/
def bestRowLoop {α : Type} [Add α] [Zero α] [LE α] [DecidableLE α]
    (n : ℕ) (arr : Array α) : ℕ → ℕ → α → TimeM ℕ ℕ
  | 0, bestIdx, _ => pure bestIdx
  | i + 1, bestIdx, bestCost => do
    let c ← rowSumTimed n i arr n 0
    TimeM.tick 1
    if decide (c ≤ bestCost) then
      bestRowLoop n arr i i c
    else
      bestRowLoop n arr i bestIdx bestCost

/-- Exact `1`-median finder on `n × n` queried distances in `O(n ^ 2)` `TimeM` ticks. -/
def exactMedianTimed {α : Type} [Add α] [Zero α] [LE α] [DecidableLE α]
    (n : ℕ) (ws : List α) : TimeM ℕ ℕ := do
  let arr := ws.toArray
  let c0 ← rowSumTimed n 0 arr n 0
  bestRowLoop n arr n 0 c0

private lemma time_bestRowLoop {α : Type} [Add α] [Zero α] [LE α] [DecidableLE α]
    (n : ℕ) (arr : Array α) (k bestIdx : ℕ) (bestCost : α) :
    (bestRowLoop n arr k bestIdx bestCost).time = k * (n + 1) := by
  induction k generalizing bestIdx bestCost with
  | zero => simp [bestRowLoop]
  | succ k ih =>
    simp only [bestRowLoop, TimeM.time_bind, time_rowSumTimed, TimeM.time_tick]
    split_ifs <;> rw [ih] <;> ring

/-- `exactMedianTimed n ws` executes in `n + n * (n + 1)` ticks. -/
theorem time_exactMedianTimed {α : Type} [Add α] [Zero α] [LE α] [DecidableLE α]
    (n : ℕ) (ws : List α) :
    (exactMedianTimed n ws).time = n + n * (n + 1) := by
  simp [exactMedianTimed, time_rowSumTimed, time_bestRowLoop]

private lemma ret_bestRowLoop_ratCast (n : ℕ) (arr : Array ℚ) (k bestIdx : ℕ) (bestCost : ℚ) :
    (bestRowLoop n (arr.map fun q : ℚ ↦ (q : ℝ)) k bestIdx (bestCost : ℝ)).ret =
      (bestRowLoop n arr k bestIdx bestCost).ret := by
  induction k generalizing bestIdx bestCost with
  | zero => rfl
  | succ k ih =>
    have hc : (rowSumTimed n k (arr.map fun q : ℚ ↦ (q : ℝ)) n 0).ret =
        ((rowSumTimed n k arr n 0).ret : ℝ) := by
      simpa using ret_rowSumTimed_ratCast n k arr n 0
    rw [bestRowLoop, bestRowLoop]
    simp only [TimeM.ret_bind]
    by_cases h : (rowSumTimed n k arr n 0).ret ≤ bestCost
    · simp only [hc, Rat.cast_le, h, decide_true, ↓reduceIte]
      exact ih k (rowSumTimed n k arr n 0).ret
    · simp only [hc, Rat.cast_le, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ih bestIdx bestCost

/-- `exactMedianTimed` produces identical vertex indices on rational distance lists and their
coercions to `ℝ`. -/
theorem ret_exactMedianTimed_ratCast (n : ℕ) (ws : List ℚ) :
    (exactMedianTimed n (ws.map fun q : ℚ ↦ (q : ℝ))).ret = (exactMedianTimed n ws).ret := by
  have harr : (ws.map fun q : ℚ ↦ (q : ℝ)).toArray = ws.toArray.map fun q : ℚ ↦ (q : ℝ) := by
    simp
  have hc0 : (rowSumTimed n 0 (ws.toArray.map fun q : ℚ ↦ (q : ℝ)) n 0).ret =
      ((rowSumTimed n 0 ws.toArray n 0).ret : ℝ) := by
    simpa using ret_rowSumTimed_ratCast n 0 ws.toArray n 0
  simp only [exactMedianTimed, TimeM.ret_bind, harr, hc0, ret_bestRowLoop_ratCast]

/-- All `n * n` index pairs `(i, j)` of `Fin n` in row-major order. -/
def allPairsList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦ (List.finRange n).map fun j ↦ (i, j)

@[simp]
theorem length_allPairsList (n : ℕ) : (allPairsList n).length = n * n := by
  simp [allPairsList, List.length_flatMap]

theorem getElem_allPairsList {n idx : ℕ} (h : idx < (allPairsList n).length) :
    let hn : 0 < n := by
      rw [length_allPairsList] at h; exact Nat.pos_of_ne_zero (by rintro rfl; omega)
    (allPairsList n)[idx] =
      (⟨idx / n, (Nat.div_lt_iff_lt_mul hn).mpr (length_allPairsList n ▸ h)⟩,
       ⟨idx % n, Nat.mod_lt idx hn⟩) := by
  have heq : allPairsList n = List.ofFn fun k : Fin (n * n) ↦
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
      (⟨k.val / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩, ⟨k.val % n, Nat.mod_lt k.val hn⟩) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      rw [length_allPairsList] at hk1
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
      simp only [List.getElem_ofFn]
      have hsplit : k = (k / n) * n + k % n := (Nat.div_add_mod' k n).symm
      have hi : k / n < n := (Nat.div_lt_iff_lt_mul hn).mpr hk1
      have hj : k % n < n := Nat.mod_lt k hn
      have hdecomp : allPairsList n =
          ((List.finRange n).take (k / n)).flatMap (fun i ↦ (List.finRange n).map fun j ↦ (i, j)) ++
          ((List.finRange n).map fun j ↦ ((⟨k / n, hi⟩ : Fin n), j)) ++
          ((List.finRange n).drop (k / n + 1)).flatMap
            (fun i ↦ (List.finRange n).map fun j ↦ (i, j)) := by
        have hfr : List.finRange n = (List.finRange n).take (k / n) ++ [(⟨k / n, hi⟩ : Fin n)] ++
            (List.finRange n).drop (k / n + 1) := by
          have h1 := (List.take_append_drop (k / n) (List.finRange n)).symm
          have hlen : k / n < (List.finRange n).length := by simpa using hi
          rw [List.drop_eq_getElem_cons hlen, List.getElem_finRange, ← List.singleton_append,
            ← List.append_assoc] at h1
          exact h1
        unfold allPairsList
        conv_lhs => arg 2; rw [hfr]
        simp only [List.flatMap_append, List.flatMap_singleton]
      have hlen1 : (((List.finRange n).take (k / n)).flatMap
          (fun i ↦ (List.finRange n).map (i, ·))).length = (k / n) * n := by
        simp [List.length_flatMap, Nat.min_eq_left hi.le]
      have hlen2 : ((List.finRange n).map (fun j : Fin n ↦ ((⟨k / n, hi⟩ : Fin n), j))).length =
          n := by simp
      simp only [hdecomp]
      rw [List.getElem_append_left (by rw [List.length_append, hlen1, hlen2]; omega),
        List.getElem_append_right (by rw [hlen1]; omega)]
      simp [hlen1, show k - k / n * n = k % n by omega]
  simp [heq]

/-- On the exact distance list of `m : MetricSpace (Fin n)` (`n ≥ 1`), `exactMedianTimed` returns
the index of an exact `1`-median (hence a `1`-approximate `1`-median). -/
theorem exactMedianTimed_isOneMedian {n : ℕ} (hn : 1 ≤ n) (m : MetricSpace (Fin n)) :
    let ws := (allPairsList n).map (distOracle (Fin n) m)
    let idx := (exactMedianTimed n ws).ret
    ∃ hlt : idx < n, @IsOneMedian (Fin n) m _ ⟨idx, hlt⟩ := by
  let _ : MetricSpace (Fin n) := m
  set ws := (allPairsList n).map (distOracle (Fin n) m)
  let arr := ws.toArray
  have hcost : ∀ (i : ℕ) (hi : i < n),
      (rowSumTimed n i arr n 0).ret = medianCost (⟨i, hi⟩ : Fin n) := by
    intro i hi
    have hentry : ∀ (j : ℕ) (hj : j < n),
        arr.getD (i * n + j) 0 = dist (⟨i, hi⟩ : Fin n) (⟨j, hj⟩ : Fin n) := by
      intro j hj
      have hlt : i * n + j < n * n := (Nat.add_lt_add_left hj _).trans_le
        ((Nat.succ_mul i n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi))
      have hdiv : (i * n + j) / n = i := by
        rw [Nat.add_comm, Nat.add_mul_div_right j i hn, Nat.div_eq_of_lt hj, Nat.zero_add]
      have hmod : (i * n + j) % n = j := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
      have hget := getElem_allPairsList (n := n) (idx := i * n + j) (by simp [hlt])
      dsimp only at hget
      have hws_lt : i * n + j < arr.size := by simp [arr, ws, hlt]
      have hgd : arr.getD (i * n + j) 0 = arr[i * n + j]'hws_lt := by simp [Array.getD, hws_lt]
      rw [hgd]
      simp only [arr, List.getElem_toArray, ws, List.getElem_map, hget, distOracle_apply]
      exact congrArg₂ dist (Fin.ext hdiv) (Fin.ext hmod)
    rw [ret_rowSumTimed_eq_sum arr
      (fun a b ↦ if ha : a < n then if hb : b < n then dist (⟨a, ha⟩ : Fin n) ⟨b, hb⟩ else 0 else 0)
      (fun j hj ↦ by simp [hi, hj, hentry j hj]) n le_rfl 0, zero_add, medianCost_eq_sum]
    have hrng : (∑ y : Fin n, dist (⟨i, hi⟩ : Fin n) y) =
        ∑ j ∈ range n, if hj : j < n then dist (⟨i, hi⟩ : Fin n) ⟨j, hj⟩ else 0 := by
      refine Finset.sum_bij (fun (y : Fin n) _ ↦ y.val) (fun y _ ↦ mem_range.mpr y.isLt)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, mem_range.mp hj⟩, mem_univ _, rfl⟩)
        fun y _ ↦ by simp [y.isLt]
    rw [hrng]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := mem_range.mp hj
    simp [hi, hjn]
  have hloop : ∀ k ≤ n, ∀ (bIdx : ℕ) (hb : bIdx < n) (bCost : ℝ),
      bCost = medianCost (⟨bIdx, hb⟩ : Fin n) →
      (∀ j, k ≤ j → (hj : j < n) → bCost ≤ medianCost (⟨j, hj⟩ : Fin n)) →
      let out := (bestRowLoop n arr k bIdx bCost).ret
      ∃ ho : out < n, ∀ q : Fin n, medianCost (⟨out, ho⟩ : Fin n) ≤ medianCost q := by
    intro k hk bIdx hb bCost hbc hinv
    induction k generalizing bIdx bCost with
    | zero => exact ⟨hb, fun q ↦ hbc ▸ hinv q.val (Nat.zero_le _) q.isLt⟩
    | succ k ih =>
      have hkn : k < n := by omega
      dsimp only
      rw [bestRowLoop]
      simp only [TimeM.ret_bind, hcost k hkn]
      by_cases hle : medianCost (⟨k, hkn⟩ : Fin n) ≤ bCost
      · simp only [hle, decide_true, ↓reduceIte]
        refine ih (by omega) k hkn (medianCost (⟨k, hkn⟩ : Fin n)) rfl fun j hj hjn ↦ ?_
        rcases eq_or_lt_of_le hj with rfl | hgt
        · exact le_rfl
        · exact hle.trans (hinv j (by omega) hjn)
      · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
        have hgt : bCost < medianCost (⟨k, hkn⟩ : Fin n) := not_le.mp hle
        refine ih (by omega) bIdx hb bCost hbc fun j hj hjn ↦ ?_
        rcases eq_or_lt_of_le hj with rfl | hgt'
        · exact hgt.le
        · exact hinv j (by omega) hjn
  obtain ⟨ho, hall⟩ := hloop n le_rfl 0 hn _ (hcost 0 hn) fun _ hj hjn ↦ absurd hjn (not_lt.mpr hj)
  exact ⟨ho, isOneMedian_iff.mpr hall⟩

/-! ### 3. Linear-time array-based `(τ, k)`-core peeling and binary search in `TimeM` -/

/-- Per-vertex thresholded degree accumulator in `TimeM`. -/
def initDegVertex {α : Type} [LE α] [DecidableLE α]
    (D u : ℕ) (wt : Array α) (τ : α) : ℕ → ℕ → TimeM ℕ ℕ
  | 0, acc => pure acc
  | j + 1, acc => do
    TimeM.tick 1
    let c := if decide (wt.getD (u * D + j) τ ≤ τ) then acc + 1 else acc
    initDegVertex D u wt τ j c

/-- Array initializer for all thresholded vertex degrees in `TimeM`. -/
def initDegAll {α : Type} [LE α] [DecidableLE α]
    (N D : ℕ) (wt : Array α) (τ : α) : ℕ → Array ℕ → TimeM ℕ (Array ℕ)
  | 0, deg => pure deg
  | u + 1, deg => do
    let d ← initDegVertex D u wt τ D 0
    initDegAll N D wt τ u (deg.setIfInBounds u d)

/-- Initial peeling-stack constructor in `TimeM`. -/
def initStackLoop (k : ℕ) (deg : Array ℕ) :
    ℕ → Array Bool → List ℕ → TimeM ℕ (Array Bool × List ℕ)
  | 0, inSt, st => pure (inSt, st)
  | u + 1, inSt, st => do
    TimeM.tick 1
    if deg.getD u 0 < k then
      initStackLoop k deg u (inSt.setIfInBounds u true) (u :: st)
    else
      initStackLoop k deg u inSt st

/-- Incident-dart scanner when peeling a vertex in `TimeM`. -/
def peelScanNeighbors {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k v : ℕ) (wt : Array α) (τ : α) (active : Array Bool) :
    ℕ → Array ℕ → Array Bool → List ℕ → TimeM ℕ (Array ℕ × Array Bool × List ℕ)
  | 0, deg, inSt, st => pure (deg, inSt, st)
  | j + 1, deg, inSt, st => do
    TimeM.tick 1
    let u := nbr v j
    if active.getD u false && decide (wt.getD (v * D + j) τ ≤ τ) then
      let du := deg.getD u 0 - 1
      let deg' := deg.setIfInBounds u du
      if (!inSt.getD u false) && decide (du < k) then
        peelScanNeighbors nbr D k v wt τ active j deg' (inSt.setIfInBounds u true) (u :: st)
      else
        peelScanNeighbors nbr D k v wt τ active j deg' inSt st
    else
      peelScanNeighbors nbr D k v wt τ active j deg inSt st

/-- Stack-driven linear-time `(τ, k)`-core peeling loop in `TimeM`. -/
def peelLoop {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k : ℕ) (wt : Array α) (τ : α) :
    ℕ → Array Bool → Array ℕ → Array Bool → List ℕ → TimeM ℕ (Array Bool)
  | 0, active, _, _, _ => pure active
  | _ + 1, active, _, _, [] => pure active
  | fuel + 1, active, deg, inSt, v :: rest => do
    TimeM.tick 1
    let active' := active.setIfInBounds v false
    let res ← peelScanNeighbors nbr D k v wt τ active' D deg inSt rest
    peelLoop nbr D k wt τ fuel active' res.1 res.2.1 res.2.2

/-- Linear-time `O(N * D)` `(τ, k)`-core peeling returning the indicator array of surviving
vertices. -/
def peelCoreTimed {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt : Array α) (τ : α) : TimeM ℕ (Array Bool) := do
  let deg ← initDegAll N D wt τ N (Array.replicate N 0)
  let initSt ← initStackLoop k deg N (Array.replicate N false) []
  peelLoop nbr D k wt τ N (Array.replicate N true) deg initSt.1 initSt.2

/-- Linear-time core cardinality and witness-vertex scanner in `TimeM`. -/
def countPickLoop (active : Array Bool) : ℕ → ℕ → ℕ → TimeM ℕ (ℕ × ℕ)
  | 0, cnt, pick => pure (cnt, pick)
  | u + 1, cnt, pick => do
    TimeM.tick 1
    if active.getD u false then
      countPickLoop active u (cnt + 1) u
    else
      countPickLoop active u cnt pick

/-- Probe threshold `τ` by peeling its `k`-core and returning `(coreSize, witnessVertex)`. -/
def probeCoreTimed {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt : Array α) (τ : α) : TimeM ℕ (ℕ × ℕ) := do
  let active ← peelCoreTimed nbr N D k wt τ
  countPickLoop active N 0 0

/-- Binary search over sorted edge weights `sorted` for the smallest threshold whose `k`-core has
strict majority `N < 2 * coreSize`. -/
def bsearchCoreTimed {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt sorted : Array α) (dflt : α) :
    ℕ → ℕ → ℕ → TimeM ℕ ℕ
  | 0, _, hi => do
    let res ← probeCoreTimed nbr N D k wt (sorted.getD hi dflt)
    pure res.2
  | fuel + 1, lo, hi => do
    TimeM.tick 1
    if hi ≤ lo then
      let res ← probeCoreTimed nbr N D k wt (sorted.getD hi dflt)
      pure res.2
    else
      let mid := (lo + hi) / 2
      let res ← probeCoreTimed nbr N D k wt (sorted.getD mid dflt)
      if N < 2 * res.1 then
        bsearchCoreTimed nbr N D k wt sorted dflt fuel lo mid
      else
        bsearchCoreTimed nbr N D k wt sorted dflt fuel (mid + 1) hi

/-- Full `O(N * D * log (N * D))`-time post-processing routine for the expander regime. -/
def expanderSelectTimed {α : Type} [LE α] [DecidableLE α]
    (m t : ℕ) (dflt : α) (ws : List α) : TimeM ℕ ℕ := do
  let N := m * m
  let D := 16 ^ t
  let k := 3 * (D / 4)
  let wt := ws.toArray
  let sortedList ← mergeSortTimed ws
  let sorted := sortedList.toArray
  let fuel := Nat.clog 2 sorted.size + 1
  bsearchCoreTimed (shearPowNeighborNat m t) N D k wt sorted dflt fuel 0 sorted.size

/-! #### 3a. Time complexity bounds for `peelCoreTimed` and `expanderSelectTimed` -/

private lemma time_initDegVertex {α : Type} [LE α] [DecidableLE α]
    (D u : ℕ) (wt : Array α) (τ : α) (j acc : ℕ) :
    (initDegVertex D u wt τ j acc).time = j := by
  induction j generalizing acc with
  | zero => rfl
  | succ j ih => simp only [initDegVertex, TimeM.time_bind, TimeM.time_tick, ih]; omega

private lemma time_initDegAll {α : Type} [LE α] [DecidableLE α]
    (N D : ℕ) (wt : Array α) (τ : α) (u : ℕ) (deg : Array ℕ) :
    (initDegAll N D wt τ u deg).time = u * D := by
  induction u generalizing deg with
  | zero => simp [initDegAll]
  | succ u ih =>
    simp only [initDegAll, TimeM.time_bind, time_initDegVertex, ih]
    ring

private lemma time_initStackLoop (k : ℕ) (deg : Array ℕ) (u : ℕ) (inSt : Array Bool) (st : List ℕ) :
    (initStackLoop k deg u inSt st).time = u := by
  induction u generalizing inSt st with
  | zero => rfl
  | succ u ih =>
    simp only [initStackLoop, TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> rw [ih] <;> omega

private lemma time_peelScanNeighbors {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k v : ℕ) (wt : Array α) (τ : α) (active : Array Bool)
    (j : ℕ) (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ) :
    (peelScanNeighbors nbr D k v wt τ active j deg inSt st).time = j := by
  induction j generalizing deg inSt st with
  | zero => rfl
  | succ j ih =>
    simp only [peelScanNeighbors, TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> rw [ih] <;> omega

private lemma time_peelLoop_le {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k : ℕ) (wt : Array α) (τ : α)
    (fuel : ℕ) (active : Array Bool) (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ) :
    (peelLoop nbr D k wt τ fuel active deg inSt st).time ≤ fuel * (D + 1) := by
  induction fuel generalizing active deg inSt st with
  | zero => simp [peelLoop]
  | succ fuel ih =>
    cases st with
    | nil => simp [peelLoop]
    | cons v rest =>
      simp only [peelLoop, TimeM.time_bind, TimeM.time_tick, time_peelScanNeighbors]
      set act' := active.setIfInBounds v false
      set r := (peelScanNeighbors nbr D k v wt τ act' D deg inSt rest).ret
      have h := ih act' r.1 r.2.1 r.2.2
      rw [Nat.succ_mul]
      omega

private lemma time_countPickLoop (active : Array Bool) (u cnt pick : ℕ) :
    (countPickLoop active u cnt pick).time = u := by
  induction u generalizing cnt pick with
  | zero => rfl
  | succ u ih =>
    simp only [countPickLoop, TimeM.time_bind, TimeM.time_tick]
    split_ifs <;> rw [ih] <;> omega

/-- Each `probeCoreTimed` threshold evaluation executes in at most `2 * N * D + 3 * N` ticks. -/
theorem time_probeCoreTimed_le {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt : Array α) (τ : α) :
    (probeCoreTimed nbr N D k wt τ).time ≤ 2 * N * D + 3 * N := by
  simp only [probeCoreTimed, peelCoreTimed, TimeM.time_bind, time_initDegAll, time_initStackLoop,
    time_countPickLoop]
  set deg := (initDegAll N D wt τ N (Array.replicate N 0)).ret
  set initSt := (initStackLoop k deg N (Array.replicate N false) []).ret
  have hp := time_peelLoop_le nbr D k wt τ N (Array.replicate N true) deg initSt.1 initSt.2
  have hmul : N * (D + 1) = N * D + N := Nat.mul_succ N D
  have h2 : 2 * N * D = N * D + N * D := by rw [Nat.two_mul, Nat.add_mul]
  omega

private lemma time_bsearchCoreTimed_le {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt sorted : Array α) (dflt : α) (fuel lo hi : ℕ) :
    (bsearchCoreTimed nbr N D k wt sorted dflt fuel lo hi).time ≤
      (fuel + 1) * (2 * N * D + 3 * N + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [bsearchCoreTimed, TimeM.time_bind, TimeM.time_pure, zero_add, one_mul, add_zero]
    exact (time_probeCoreTimed_le nbr N D k wt _).trans (by omega)
  | succ fuel ih =>
    unfold bsearchCoreTimed
    by_cases h1 : hi ≤ lo
    · simp only [h1, ↓reduceIte, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hp := time_probeCoreTimed_le nbr N D k wt (sorted.getD hi dflt)
      have hstep : 1 * (2 * N * D + 3 * N + 1) ≤ (fuel + 1 + 1) * (2 * N * D + 3 * N + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · simp only [h1, ↓reduceIte, TimeM.time_bind, TimeM.time_tick]
      have hp := time_probeCoreTimed_le nbr N D k wt (sorted.getD ((lo + hi) / 2) dflt)
      have hsucc : (fuel + 1 + 1) * (2 * N * D + 3 * N + 1) =
          (fuel + 1) * (2 * N * D + 3 * N + 1) + (2 * N * D + 3 * N + 1) :=
        Nat.succ_mul _ _
      split_ifs
      · have hr := ih lo ((lo + hi) / 2); omega
      · have hr := ih ((lo + hi) / 2 + 1) hi; omega

/-- On `M = N * D` queried weights (`N = m * m ≥ 1`, `D = 16 ^ t ≥ 1`), `expanderSelectTimed`
executes in at most `7 * M * (Nat.clog 2 M + 2)` ticks. -/
theorem time_expanderSelectTimed_le {α : Type} [LE α] [DecidableLE α]
    (m t : ℕ) (hm : 1 ≤ m) (dflt : α) (ws : List α) (hws : ws.length = m * m * 16 ^ t) :
    (expanderSelectTimed m t dflt ws).time ≤
      7 * (m * m * 16 ^ t) * (Nat.clog 2 (m * m * 16 ^ t) + 2) := by
  set N := m * m
  set D := 16 ^ t
  set M := N * D
  have hD1 : 1 ≤ D := Nat.one_le_pow t 16 (by decide)
  have hN1 : 1 ≤ N := Nat.mul_le_mul hm hm
  have hM1 : 1 ≤ M := Nat.mul_le_mul hN1 hD1
  have hsz : (mergeSortTimed ws).ret.toArray.size = M := by
    rw [List.size_toArray, length_ret_mergeSortTimed, hws]
  have hms : (mergeSortTimed ws).time ≤ M * Nat.clog 2 M := by
    simpa [hws, M, N, D] using time_mergeSortTimed_le ws
  have hbs := time_bsearchCoreTimed_le (shearPowNeighborNat m t) N D (3 * (D / 4))
    ws.toArray (mergeSortTimed ws).ret.toArray dflt (Nat.clog 2 M + 1) 0 M
  have hstep_le : 2 * N * D + 3 * N + 1 ≤ 6 * M := by
    have hND : N ≤ M := le_mul_of_one_le_right (Nat.zero_le N) hD1
    have h2 : 2 * N * D = 2 * M := by dsimp only [M]; ring
    omega
  simp only [expanderSelectTimed, TimeM.time_bind, hsz]
  calc (mergeSortTimed ws).time +
        (bsearchCoreTimed (shearPowNeighborNat m t) N D (3 * (D / 4))
          ws.toArray (mergeSortTimed ws).ret.toArray dflt (Nat.clog 2 M + 1) 0 M).time
      ≤ M * Nat.clog 2 M + (Nat.clog 2 M + 2) * (6 * M) :=
        add_le_add hms (hbs.trans (Nat.mul_le_mul_left _ hstep_le))
    _ ≤ 7 * M * (Nat.clog 2 M + 2) := by nlinarith

theorem ret_rowSumTimed_zero {α : Type} [Add α] [Zero α] (n i : ℕ) (arr : Array α) (acc : α) :
    (rowSumTimed n i arr 0 acc).ret = acc := by rfl

theorem ret_rowSumTimed_succ {α : Type} [Add α] [Zero α] (n i : ℕ) (arr : Array α)
    (j : ℕ) (acc : α) :
    (rowSumTimed n i arr (j + 1) acc).ret =
      (rowSumTimed n i arr j (acc + arr.getD (i * n + j) 0)).ret := by rfl

theorem ret_bestRowLoop_zero {α : Type} [Add α] [Zero α] [LE α] [DecidableLE α]
    (n : ℕ) (arr : Array α) (bIdx : ℕ) (bCost : α) :
    (bestRowLoop n arr 0 bIdx bCost).ret = bIdx := by rfl

theorem ret_bestRowLoop_succ {α : Type} [Add α] [Zero α] [LE α] [DecidableLE α]
    (n : ℕ) (arr : Array α) (i bIdx : ℕ) (bCost : α) :
    (bestRowLoop n arr (i + 1) bIdx bCost).ret =
      let c := (rowSumTimed n i arr n 0).ret
      if decide (c ≤ bCost) then (bestRowLoop n arr i i c).ret
      else (bestRowLoop n arr i bIdx bCost).ret := by
  simp only [bestRowLoop, TimeM.ret_bind]; split_ifs <;> rfl

theorem ret_exactMedianTimed_eq {α : Type} [Add α] [Zero α] [LE α] [DecidableLE α]
    (n : ℕ) (ws : List α) :
    (exactMedianTimed n ws).ret =
      (bestRowLoop n ws.toArray n 0 (rowSumTimed n 0 ws.toArray n 0).ret).ret := by rfl

theorem ret_initDegVertex_zero {α : Type} [LE α] [DecidableLE α]
    (D u : ℕ) (wt : Array α) (τ : α) (acc : ℕ) :
    (initDegVertex D u wt τ 0 acc).ret = acc := by rfl

theorem ret_initDegVertex_succ {α : Type} [LE α] [DecidableLE α]
    (D u : ℕ) (wt : Array α) (τ : α) (j acc : ℕ) :
    (initDegVertex D u wt τ (j + 1) acc).ret =
      (initDegVertex D u wt τ j
        (if decide (wt.getD (u * D + j) τ ≤ τ) then acc + 1 else acc)).ret := by rfl

theorem ret_initDegAll_zero {α : Type} [LE α] [DecidableLE α]
    (N D : ℕ) (wt : Array α) (τ : α) (deg : Array ℕ) :
    (initDegAll N D wt τ 0 deg).ret = deg := by rfl

theorem ret_initDegAll_succ {α : Type} [LE α] [DecidableLE α]
    (N D : ℕ) (wt : Array α) (τ : α) (u : ℕ) (deg : Array ℕ) :
    (initDegAll N D wt τ (u + 1) deg).ret =
      (initDegAll N D wt τ u (deg.setIfInBounds u (initDegVertex D u wt τ D 0).ret)).ret := by rfl

theorem ret_initStackLoop_zero (k : ℕ) (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ) :
    (initStackLoop k deg 0 inSt st).ret = (inSt, st) := by rfl

theorem ret_initStackLoop_succ (k : ℕ) (deg : Array ℕ) (u : ℕ) (inSt : Array Bool) (st : List ℕ) :
    (initStackLoop k deg (u + 1) inSt st).ret =
      if deg.getD u 0 < k then (initStackLoop k deg u (inSt.setIfInBounds u true) (u :: st)).ret
      else (initStackLoop k deg u inSt st).ret := by
  simp only [initStackLoop, TimeM.ret_bind]; split_ifs <;> rfl

theorem ret_peelScanNeighbors_zero {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k v : ℕ) (wt : Array α) (τ : α) (act : Array Bool)
    (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ) :
    (peelScanNeighbors nbr D k v wt τ act 0 deg inSt st).ret = (deg, inSt, st) := by rfl

theorem ret_peelScanNeighbors_succ {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k v : ℕ) (wt : Array α) (τ : α) (act : Array Bool)
    (j : ℕ) (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ) :
    (peelScanNeighbors nbr D k v wt τ act (j + 1) deg inSt st).ret =
      let u := nbr v j
      if act.getD u false && decide (wt.getD (v * D + j) τ ≤ τ) then
        let du := deg.getD u 0 - 1
        let deg' := deg.setIfInBounds u du
        if (!inSt.getD u false) && decide (du < k) then
          (peelScanNeighbors nbr D k v wt τ act j deg' (inSt.setIfInBounds u true) (u :: st)).ret
        else (peelScanNeighbors nbr D k v wt τ act j deg' inSt st).ret
      else (peelScanNeighbors nbr D k v wt τ act j deg inSt st).ret := by
  simp only [peelScanNeighbors, TimeM.ret_bind]; split_ifs <;> rfl

theorem ret_peelLoop_zero {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k : ℕ) (wt : Array α) (τ : α)
    (act : Array Bool) (deg : Array ℕ) (inSt : Array Bool) (st : List ℕ) :
    (peelLoop nbr D k wt τ 0 act deg inSt st).ret = act := by rfl

theorem ret_peelLoop_nil {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k : ℕ) (wt : Array α) (τ : α)
    (fuel : ℕ) (act : Array Bool) (deg : Array ℕ) (inSt : Array Bool) :
    (peelLoop nbr D k wt τ (fuel + 1) act deg inSt []).ret = act := by rfl

theorem ret_peelLoop_cons {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (D k : ℕ) (wt : Array α) (τ : α)
    (fuel : ℕ) (act : Array Bool) (deg : Array ℕ) (inSt : Array Bool) (v : ℕ) (rest : List ℕ) :
    (peelLoop nbr D k wt τ (fuel + 1) act deg inSt (v :: rest)).ret =
      let act' := act.setIfInBounds v false
      let r := (peelScanNeighbors nbr D k v wt τ act' D deg inSt rest).ret
      (peelLoop nbr D k wt τ fuel act' r.1 r.2.1 r.2.2).ret := by rfl

theorem ret_peelCoreTimed_eq {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt : Array α) (τ : α) :
    (peelCoreTimed nbr N D k wt τ).ret =
      let deg := (initDegAll N D wt τ N (Array.replicate N 0)).ret
      let initSt := (initStackLoop k deg N (Array.replicate N false) []).ret
      (peelLoop nbr D k wt τ N (Array.replicate N true) deg initSt.1 initSt.2).ret := by rfl

theorem ret_countPickLoop_zero (act : Array Bool) (cnt pick : ℕ) :
    (countPickLoop act 0 cnt pick).ret = (cnt, pick) := by rfl

theorem ret_countPickLoop_succ (act : Array Bool) (u cnt pick : ℕ) :
    (countPickLoop act (u + 1) cnt pick).ret =
      if act.getD u false then (countPickLoop act u (cnt + 1) u).ret
      else (countPickLoop act u cnt pick).ret := by
  simp only [countPickLoop, TimeM.ret_bind]; split_ifs <;> rfl

theorem ret_probeCoreTimed_eq {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt : Array α) (τ : α) :
    (probeCoreTimed nbr N D k wt τ).ret =
      (countPickLoop (peelCoreTimed nbr N D k wt τ).ret N 0 0).ret := by rfl

theorem ret_bsearchCoreTimed_zero {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt sorted : Array α) (dflt : α) (lo hi : ℕ) :
    (bsearchCoreTimed nbr N D k wt sorted dflt 0 lo hi).ret =
      (probeCoreTimed nbr N D k wt (sorted.getD hi dflt)).ret.2 := by rfl

theorem ret_bsearchCoreTimed_succ {α : Type} [LE α] [DecidableLE α]
    (nbr : ℕ → ℕ → ℕ) (N D k : ℕ) (wt sorted : Array α) (dflt : α) (fuel lo hi : ℕ) :
    (bsearchCoreTimed nbr N D k wt sorted dflt (fuel + 1) lo hi).ret =
      if hi ≤ lo then (probeCoreTimed nbr N D k wt (sorted.getD hi dflt)).ret.2
      else
        let mid := (lo + hi) / 2
        if N < 2 * (probeCoreTimed nbr N D k wt (sorted.getD mid dflt)).ret.1 then
          (bsearchCoreTimed nbr N D k wt sorted dflt fuel lo mid).ret
        else (bsearchCoreTimed nbr N D k wt sorted dflt fuel (mid + 1) hi).ret := by
  rw [bsearchCoreTimed]
  by_cases h : hi ≤ lo
  · simp [h]
  · simp only [h, ↓reduceIte, TimeM.ret_bind]
    split_ifs <;> rfl

theorem ret_expanderSelectTimed_eq {α : Type} [LE α] [DecidableLE α]
    (m t : ℕ) (dflt : α) (ws : List α) :
    (expanderSelectTimed m t dflt ws).ret =
      let sorted := (mergeSortTimed ws).ret.toArray
      (bsearchCoreTimed (shearPowNeighborNat m t) (m * m) (16 ^ t) (3 * (16 ^ t / 4))
        ws.toArray sorted dflt (Nat.clog 2 sorted.size + 1) 0 sorted.size).ret := by rfl

end Papers.arxiv_2201_01436
