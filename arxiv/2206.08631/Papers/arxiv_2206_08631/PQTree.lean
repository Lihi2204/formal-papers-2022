module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Computing Optimal Linear Diagrams", arXiv:2206.08631, https://arxiv.org/abs/2206.08631.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08631.PQTree.DP
public import Papers.arxiv_2206_08631.TourModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 2: Consecutive-Ones Minimization Under PQ-Tree Constraints

This module formalizes Section 4.4, Theorem 2 (`thm:PQtree`, `arXiv:2206.08631`, lines 406–421):
given an `m × n` binary matrix `A` and a valid PQ-tree `T` of maximum degree `d` with
`Π(T) ⊆ Π_n`, the algorithm `pqTreeMinCons1M` computes a permutation `π ∈ Π(T)` minimizing
`cons1Matrix (permuteCols A π)` in time `O(max(m * n ^ 2, 2 ^ d * n ^ 3))`.

Following the paper's proof directly:
1. Append a column of zeros to obtain `A' = appendZeroCol A`.
2. Build the augmented PQ-tree `T' = augmentPQTree T`, i.e.
   `pNode [leaf (Fin.last n), T.map Fin.castSucc]`.
3. Compute the `(n + 1) × (n + 1)` Hamming distance matrix `D` of `A'` in `O(m * n ^ 2)` time
   (`buildHammingDistM`).
4. Run the Burkard–Deineko–Woeginger (1996) PQ-tree TSP solver `pqTreeTSPM D T'` in
   `O(2 ^ d * n ^ 3)` time (`PQTree/DP.lean`).
5. Strip `Fin.last n` (`stripDummyM`) to recover `π ∈ Π(T)`, whose optimality follows from
   Lemma 1 (`tourLength_hamming_eq_two_mul_cons1`) and `PQTree.augmentPQTree_memPerms_iff`.

## Main definitions
- `buildHammingDistM`: explicit `TimeM ℕ` computation of the Hamming distance matrix of `A'`.
- `stripDummyM`: linear-time extraction of the `Fin n` ordering from a tour in `Π(T')`.
- `pqTreeMinCons1ListM`, `pqTreeMinCons1M`: Theorem 2 algorithm returning `π ∈ Π(T)`.

## Main results
- `pqTreeMinCons1M_memPerms`: returned permutation lies in `T.perms`.
- `pqTreeMinCons1M_optimal`: returned permutation minimizes `cons1Matrix (permuteCols A π)` over
  all `π' ∈ T.perms`.
- `pqTreeMinCons1M_time_le`: explicit bound `≤ 1040 * max (m * n ^ 2) (2 ^ T.maxDegree * n ^ 3)`.
- `theorem_pqTree`: complete statement of Theorem 2 (`arXiv:2206.08631`, lines 406–409).
-/

public section

namespace Papers.arxiv_2206_08631

open Cslib.Algorithms.Lean PQTree
open scoped BigOperators

/-! ### Explicit `TimeM ℕ` Hamming distance matrix construction (`O(m * n ^ 2)`) -/

/-- Row-scan accumulator computing the Hamming distance between columns `i` and `j` of `A'`,
charging `1` tick per row comparison. -/
@[expose] def colHammingLoopM {m n : ℕ} (A' : BinaryMatrix m (n + 1)) (i j : Fin (n + 1)) :
    List (Fin m) → ℕ → TimeM ℕ ℕ
  | [], acc => pure acc
  | r :: rest, acc => do
    TimeM.tick 1
    colHammingLoopM A' i j rest (acc + if A' r i ≠ A' r j then 1 else 0)

private theorem colHammingLoopM_time {m n : ℕ} (A' : BinaryMatrix m (n + 1)) (i j : Fin (n + 1))
    (rs : List (Fin m)) (acc : ℕ) :
    (colHammingLoopM A' i j rs acc).time = rs.length := by
  induction rs generalizing acc with
  | nil => rfl
  | cons r rest ih =>
    simp only [colHammingLoopM, TimeM.time_bind, TimeM.time_tick, List.length_cons, ih]
    omega

private theorem colHammingLoopM_ret {m n : ℕ} (A' : BinaryMatrix m (n + 1)) (i j : Fin (n + 1))
    (rs : List (Fin m)) (acc : ℕ) :
    (colHammingLoopM A' i j rs acc).ret =
      acc + (rs.map fun r ↦ if A' r i ≠ A' r j then 1 else 0).sum := by
  induction rs generalizing acc with
  | nil => simp [colHammingLoopM]
  | cons r rest ih =>
    simp only [colHammingLoopM, TimeM.ret_bind, List.map_cons, List.sum_cons, ih]
    omega

/-- Construct the `(n + 1) × (n + 1)` Hamming distance matrix `D` of `appendZeroCol A` in
`TimeM ℕ`, charging `1` tick per row entry comparison plus `1` tick per table write. -/
@[expose] def buildHammingDistM {m n : ℕ} (A : BinaryMatrix m n) :
    TimeM ℕ (Fin (n + 1) → Fin (n + 1) → ℕ) := do
  let A' := appendZeroCol A
  let rows ← tabulateM (List.finRange (n + 1)) fun i ↦
    tabulateM (List.finRange (n + 1)) fun j ↦
      colHammingLoopM A' i j (List.finRange m) 0
  pure fun i j ↦ ((rows i).bind fun r ↦ r j).getD 0

theorem buildHammingDistM_ret {m n : ℕ} (A : BinaryMatrix m n) (i j : Fin (n + 1)) :
    (buildHammingDistM A).ret i j = colHammingDist (appendZeroCol A) i j := by
  unfold buildHammingDistM
  simp only [TimeM.ret_bind, TimeM.ret_pure, tabulateM_ret, List.mem_finRange, ↓reduceIte,
    Option.bind_some, Option.getD_some, colHammingLoopM_ret, zero_add]
  rw [colHammingDist_eq_sum]
  have haux : ∀ k (f : Fin k → ℕ), ((List.finRange k).map f).sum = ∑ r : Fin k, f r := by
    intro k f
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map, Fin.sum_univ_succ]
      exact congrArg (f 0 + ·) (ih (fun r ↦ f r.succ))
  exact haux m (fun r ↦ if appendZeroCol A r i ≠ appendZeroCol A r j then 1 else 0)

theorem buildHammingDistM_time {m n : ℕ} (A : BinaryMatrix m n) :
    (buildHammingDistM A).time = (n + 1) * ((n + 1) * (m + 1) + 1) := by
  unfold buildHammingDistM
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero, tabulateM_time, colHammingLoopM_time,
    List.length_finRange, list_map_const_sum]

/-! ### Linear-time extraction of the `Fin n` column permutation from a tour in `Π(T')` -/

/-- Linear-time accumulator stripping `Fin.last n` from a list over `Fin (n + 1)`. -/
@[expose] def stripDummyLoopM {n : ℕ} : List (Fin (n + 1)) → List (Fin n) → TimeM ℕ (List (Fin n))
  | [], acc => pure acc.reverse
  | x :: rest, acc => do
    TimeM.tick 1
    if h : x.val < n then
      stripDummyLoopM rest (⟨x.val, h⟩ :: acc)
    else
      stripDummyLoopM rest acc

private theorem stripDummyLoopM_time {n : ℕ} (L' : List (Fin (n + 1))) (acc : List (Fin n)) :
    (stripDummyLoopM L' acc).time = L'.length := by
  induction L' generalizing acc with
  | nil => rfl
  | cons x rest ih =>
    simp only [stripDummyLoopM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs <;> simp [ih, Nat.add_comm]

private theorem stripDummyLoopM_ret {n : ℕ} (L' : List (Fin (n + 1))) (acc : List (Fin n)) :
    (stripDummyLoopM L' acc).ret =
      acc.reverse ++ L'.filterMap (fun x ↦ if h : x.val < n then some ⟨x.val, h⟩ else none) := by
  induction L' generalizing acc with
  | nil => simp [stripDummyLoopM]
  | cons x rest ih =>
    simp only [stripDummyLoopM, TimeM.ret_bind]
    split_ifs with h
    · rw [ih, List.reverse_cons, List.filterMap_cons]
      simp [h, List.append_assoc]
    · rw [ih, List.filterMap_cons]
      simp [h]

/-- Remove the appended dummy column `Fin.last n` from a tour `L'` of `Fin (n + 1)` in
`L'.length` ticks, recovering the induced ordering of `Fin n`. -/
@[expose] def stripDummyM {n : ℕ} (L' : List (Fin (n + 1))) : TimeM ℕ (List (Fin n)) :=
  stripDummyLoopM L' []

theorem stripDummyM_time {n : ℕ} (L' : List (Fin (n + 1))) :
    (stripDummyM L').time = L'.length :=
  stripDummyLoopM_time L' []

private theorem filterMap_map_castSucc {n : ℕ} (L₀ : List (Fin n)) :
    (L₀.map Fin.castSucc).filterMap
      (fun x : Fin (n + 1) ↦ if h : x.val < n then some (⟨x.val, h⟩ : Fin n) else none) = L₀ := by
  induction L₀ with
  | nil => rfl
  | cons a rest ih =>
    simp [a.isLt, ih]

theorem stripDummyM_cons_last {n : ℕ} (L₀ : List (Fin n)) :
    (stripDummyM (Fin.last n :: L₀.map Fin.castSucc)).ret = L₀ := by
  rw [stripDummyM, stripDummyLoopM_ret, List.reverse_nil, List.nil_append, List.filterMap_cons]
  simp

theorem stripDummyM_append_last {n : ℕ} (L₀ : List (Fin n)) :
    (stripDummyM (L₀.map Fin.castSucc ++ [Fin.last n])).ret = L₀ := by
  rw [stripDummyM, stripDummyLoopM_ret, List.reverse_nil, List.nil_append, List.filterMap_append,
    filterMap_map_castSucc]
  simp

/-! ### Theorem 2 algorithm (`pqTreeMinCons1ListM` and `pqTreeMinCons1M`) -/

/-- List-output version of Theorem 2 (`arXiv:2206.08631`, Section 4.4, lines 406–421):
appends a zero column, augments `T` to `T'`, constructs the Hamming distance matrix `D`, solves
the PQ-tree TSP instance `(D, T')` via `pqTreeTSPM`, and strips `Fin.last n`. -/
@[expose] def pqTreeMinCons1ListM {m n : ℕ} (A : BinaryMatrix m n) (T : PQTree (Fin n)) :
    TimeM ℕ (List (Fin n)) := do
  let D ← buildHammingDistM A
  let L' ← pqTreeTSPM D T.augmentPQTree
  stripDummyM L'

/-- Convert a list `L : List (Fin n)` that is a permutation of `List.finRange n` into the
corresponding `Equiv.Perm (Fin n)`. -/
@[expose] def listToPerm {n : ℕ} (L : List (Fin n)) (h : L.Perm (List.finRange n)) :
    Equiv.Perm (Fin n) where
  toFun j := L[j.val]'(by rw [h.length_eq, List.length_finRange]; exact j.isLt)
  invFun x :=
    ⟨L.idxOf x, by
      have hmem : x ∈ L := h.mem_iff.2 (List.mem_finRange x)
      have hlt := List.idxOf_lt_length_iff.2 hmem
      rwa [h.length_eq, List.length_finRange] at hlt⟩
  left_inv j := by
    ext
    dsimp
    exact List.Nodup.idxOf_getElem (h.nodup_iff.2 (List.nodup_finRange n)) j.val _
  right_inv x := by
    dsimp
    exact List.getElem_idxOf _

theorem listToPerm_map_finRange {n : ℕ} (L : List (Fin n)) (h : L.Perm (List.finRange n)) :
    (List.finRange n).map (listToPerm L h) = L := by
  apply List.ext_getElem
  · simp [h.length_eq]
  · intro i hi _
    simp [listToPerm]

/-- The list returned by `pqTreeMinCons1ListM A T` belongs to `Π(T)` and is a permutation of
`List.finRange n`. -/
theorem pqTreeMinCons1ListM_mem_and_perm {m n : ℕ} (A : BinaryMatrix m n)
    {T : PQTree (Fin n)} (hT : T.Valid) (hcov : ∀ x : Fin n, x ∈ T.leavesList) :
    let L₀ := (pqTreeMinCons1ListM A T).ret
    MemPerms T L₀ ∧ L₀.Perm (List.finRange n) := by
  have hT' := augmentPQTree_valid hT
  let D := (buildHammingDistM A).ret
  have hmem' := (pqTreeTSPM_memPerms_and_optimal D hT').1
  obtain ⟨L₀, hL₀, hcases⟩ := (augmentPQTree_memPerms_iff T _).1 hmem'
  have hret_eq : (pqTreeMinCons1ListM A T).ret = L₀ := by
    unfold pqTreeMinCons1ListM
    simp only [TimeM.ret_bind]
    rcases hcases with heq | heq
    · rw [heq]; exact stripDummyM_cons_last L₀
    · rw [heq]; exact stripDummyM_append_last L₀
  have hleaves_perm : T.leavesList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hT.2 (List.nodup_finRange n)).2 fun x ↦ by
      simp [hcov x]
  rw [hret_eq]
  exact ⟨hL₀, hL₀.perm_leavesList.trans hleaves_perm⟩

/-- **Theorem 2 algorithm (`thm:PQtree`, `arXiv:2206.08631`, Section 4.4, lines 406–421)**:
returns a column permutation `π : Equiv.Perm (Fin n)` inside `Π(T)` minimizing
`cons1Matrix (permuteCols A π)`, billing all distance-matrix, DP, tour-extraction, and
permutation-table construction steps in `TimeM ℕ`. -/
@[expose] def pqTreeMinCons1M {m n : ℕ} (A : BinaryMatrix m n) (T : PQTree (Fin n))
    (hT : T.Valid) (hcov : ∀ x : Fin n, x ∈ T.leavesList) : TimeM ℕ (Equiv.Perm (Fin n)) := do
  let res := pqTreeMinCons1ListM A T
  TimeM.tick (res.time + n)
  pure (listToPerm res.ret (pqTreeMinCons1ListM_mem_and_perm A hT hcov).2)

private theorem embedTour_map_finRange {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (List.finRange (n + 1)).map (embedTour π) =
      Fin.last n :: ((List.finRange n).map π).map Fin.castSucc := by
  rw [List.finRange_succ, List.map_cons, List.map_map, List.map_map]
  simp [embedTour_zero, embedTour_succ, Function.comp_def]

private theorem cycleCost_eq_two_mul_cons1 {m n : ℕ} (A : BinaryMatrix m n)
    (π : Equiv.Perm (Fin n)) :
    Cslib.Algorithms.Lean.TSP.cycleCost (colHammingDist (appendZeroCol A))
      (Fin.last n :: ((List.finRange n).map π).map Fin.castSucc) =
    2 * cons1Matrix (permuteCols A π) := by
  rw [← embedTour_map_finRange π, ← tourLength_eq_cslib_cycleCost,
    tourLength_hamming_eq_two_mul_cons1, extractPerm_embedTour]

/-- The permutation returned by `pqTreeMinCons1M A T hT hcov` belongs to `T.perms` (`Π(T)`). -/
theorem pqTreeMinCons1M_memPerms {m n : ℕ} (A : BinaryMatrix m n) (T : PQTree (Fin n))
    (hT : T.Valid) (hcov : ∀ x : Fin n, x ∈ T.leavesList) :
    (List.finRange n).map (pqTreeMinCons1M A T hT hcov).ret ∈ T.perms := by
  simp only [pqTreeMinCons1M, TimeM.ret_bind, TimeM.ret_pure, listToPerm_map_finRange]
  exact (pqTreeMinCons1ListM_mem_and_perm A hT hcov).1

/-- **Optimality of Theorem 2 (`thm:PQtree`, `arXiv:2206.08631`, Section 4.4)**:
the permutation returned by `pqTreeMinCons1M A T hT hcov` minimizes `cons1Matrix (permuteCols A π)`
among all permutations `π' ∈ Π(T)`. -/
theorem pqTreeMinCons1M_optimal {m n : ℕ} (A : BinaryMatrix m n) (T : PQTree (Fin n))
    (hT : T.Valid) (hcov : ∀ x : Fin n, x ∈ T.leavesList) (π' : Equiv.Perm (Fin n))
    (hπ' : (List.finRange n).map π' ∈ T.perms) :
    cons1Matrix (permuteCols A (pqTreeMinCons1M A T hT hcov).ret) ≤
      cons1Matrix (permuteCols A π') := by
  have hT' := augmentPQTree_valid hT
  let D := (buildHammingDistM A).ret
  have hD : D = colHammingDist (appendZeroCol A) := by
    funext i j; exact buildHammingDistM_ret A i j
  have hopt := (pqTreeTSPM_memPerms_and_optimal D hT')
  let L' := (pqTreeTSPM D T.augmentPQTree).ret
  obtain ⟨L₀, hL₀, hcases⟩ := (augmentPQTree_memPerms_iff T L').1 hopt.1
  have hret_list : (pqTreeMinCons1ListM A T).ret = L₀ := by
    unfold pqTreeMinCons1ListM
    simp only [TimeM.ret_bind]
    change (stripDummyM L').ret = L₀
    rcases hcases with heq | heq
    · rw [heq]; exact stripDummyM_cons_last L₀
    · rw [heq]; exact stripDummyM_append_last L₀
  let π := (pqTreeMinCons1M A T hT hcov).ret
  have hπ_map : (List.finRange n).map π = L₀ := by
    simp only [π, pqTreeMinCons1M, TimeM.ret_bind, TimeM.ret_pure, listToPerm_map_finRange,
      hret_list]
  have hcost_ret :
      Cslib.Algorithms.Lean.TSP.cycleCost D L' = 2 * cons1Matrix (permuteCols A π) := by
    rw [hD, ← cycleCost_eq_two_mul_cons1 A π, hπ_map]
    rcases hcases with heq | heq
    · rw [heq]
    · rw [heq, Cslib.Algorithms.Lean.TSP.cycleCost_append_comm]; rfl
  have hmem_cand : MemPerms T.augmentPQTree
      (Fin.last n :: ((List.finRange n).map π').map Fin.castSucc) :=
    (augmentPQTree_memPerms_iff T _).2 ⟨(List.finRange n).map π', hπ', Or.inl rfl⟩
  have hle := hopt.2 _ hmem_cand
  rw [hcost_ret, hD, cycleCost_eq_two_mul_cons1 A π'] at hle
  dsimp only [π] at hle
  omega

/-- **Running time bound of Theorem 2 (`thm:PQtree`, `arXiv:2206.08631`, Section 4.4)**:
`(pqTreeMinCons1M A T hT hcov).time ≤ 1040 * max (m * n ^ 2) (2 ^ T.maxDegree * n ^ 3)`. -/
theorem pqTreeMinCons1M_time_le {m n : ℕ} (A : BinaryMatrix m n) (T : PQTree (Fin n))
    (hT : T.Valid) (hcov : ∀ x : Fin n, x ∈ T.leavesList) :
    (pqTreeMinCons1M A T hT hcov).time ≤
      1040 * max (m * n ^ 2) (2 ^ T.maxDegree * n ^ 3) := by
  have hT' := augmentPQTree_valid hT
  have hperm_T' := augmentPQTree_leavesList_perm hT hcov
  have hlen_T' : T.augmentPQTree.leavesList.length = n + 1 := by
    rw [hperm_T'.length_eq, List.length_finRange]
  have hleaves_perm : T.leavesList.Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup hT.2 (List.nodup_finRange n)).2 fun x ↦ by
      simp [hcov x]
  have hn_pos : 1 ≤ n := by
    have h1 := hT.1.leavesList_length_pos
    rw [hleaves_perm.length_eq, List.length_finRange] at h1
    exact h1
  let D := (buildHammingDistM A).ret
  have htime_D := buildHammingDistM_time A
  have htime_tsp := pqTreeTSPM_time_le D hT'
  have hmem_tsp := (pqTreeTSPM_memPerms_and_optimal D hT').1
  have hlen_L' : (pqTreeTSPM D T.augmentPQTree).ret.length = n + 1 := by
    rw [hmem_tsp.perm_leavesList.length_eq, hlen_T']
  have hpow_le := two_pow_augmentPQTree_maxDegree_le T
  have hpow_pos : 1 ≤ 2 ^ T.maxDegree := Nat.one_le_two_pow
  have htot_eq : (pqTreeMinCons1M A T hT hcov).time =
      (buildHammingDistM A).time + (pqTreeTSPM D T.augmentPQTree).time + (n + 1) + n := by
    simp only [pqTreeMinCons1M, pqTreeMinCons1ListM, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero, stripDummyM_time]
    dsimp only [D] at hlen_L' ⊢
    rw [hlen_L']
    omega
  rw [htot_eq, htime_D]
  have h2n : n + 1 ≤ 2 * n := by omega
  have hcube : (n + 1) ^ 3 ≤ 8 * n ^ 3 := by
    calc (n + 1) ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left h2n 3
      _ = 8 * n ^ 3 := by ring
  have hsq : (n + 1) ^ 2 ≤ 4 * n ^ 2 := by
    calc (n + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left h2n 2
      _ = 4 * n ^ 2 := by ring
  have htsp_bound : (pqTreeTSPM D T.augmentPQTree).time ≤ 1024 * (2 ^ T.maxDegree * n ^ 3) := by
    rw [hlen_T'] at htime_tsp
    calc (pqTreeTSPM D T.augmentPQTree).time
      ≤ 32 * 2 ^ T.augmentPQTree.maxDegree * (n + 1) ^ 3 := htime_tsp
      _ ≤ 32 * (4 * 2 ^ T.maxDegree) * (8 * n ^ 3) := by
          gcongr
      _ = 1024 * (2 ^ T.maxDegree * n ^ 3) := by ring
  have hD_bound : (n + 1) * ((n + 1) * (m + 1) + 1) ≤
      4 * (m * n ^ 2) + 6 * (2 ^ T.maxDegree * n ^ 3) := by
    have hlin : n + 1 ≤ 2 * n ^ 2 := by nlinarith
    have hn2_le : n ^ 2 ≤ 2 ^ T.maxDegree * n ^ 3 := by nlinarith
    have hexp : (n + 1) * ((n + 1) * (m + 1) + 1) = (n + 1) ^ 2 * m + (n + 1) ^ 2 + (n + 1) := by
      ring
    nlinarith
  have hlin_bound : (n + 1) + n ≤ 3 * (2 ^ T.maxDegree * n ^ 3) := by nlinarith
  have hm1 : m * n ^ 2 ≤ max (m * n ^ 2) (2 ^ T.maxDegree * n ^ 3) := le_max_left _ _
  have hm2 : 2 ^ T.maxDegree * n ^ 3 ≤ max (m * n ^ 2) (2 ^ T.maxDegree * n ^ 3) := le_max_right _ _
  linarith

/-- **Theorem 2 (`thm:PQtree`, `arXiv:2206.08631`, Section 4.4, lines 406–421)**:
There exists a universal constant `C` (explicitly `C = 1040`) such that for every `m × n` binary
matrix `A` and every valid PQ-tree `T` of maximum degree `d` representing a subset `Π(T) ⊆ Π_n`,
`pqTreeMinCons1M A T hT hcov` computes a permutation `π ∈ Π(T)` minimizing
`cons1Matrix (permuteCols A π)` in time `≤ C * max (m * n ^ 2) (2 ^ d * n ^ 3)`. -/
theorem theorem_pqTree :
    ∃ C : ℕ, ∀ {m n : ℕ} (A : BinaryMatrix m n) (T : PQTree (Fin n))
      (hT : T.Valid) (hcov : ∀ x : Fin n, x ∈ T.leavesList),
      let res := pqTreeMinCons1M A T hT hcov
      (List.finRange n).map res.ret ∈ T.perms ∧
      (∀ π' : Equiv.Perm (Fin n), (List.finRange n).map π' ∈ T.perms →
        cons1Matrix (permuteCols A res.ret) ≤ cons1Matrix (permuteCols A π')) ∧
      res.time ≤ C * max (m * n ^ 2) (2 ^ T.maxDegree * n ^ 3) :=
  ⟨1040, fun A T hT hcov ↦
    ⟨pqTreeMinCons1M_memPerms A T hT hcov,
     pqTreeMinCons1M_optimal A T hT hcov,
     pqTreeMinCons1M_time_le A T hT hcov⟩⟩

end Papers.arxiv_2206_08631
