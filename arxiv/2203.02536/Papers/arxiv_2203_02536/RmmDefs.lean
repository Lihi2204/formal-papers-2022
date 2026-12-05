module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.Framework
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Matrix Multiplication Trace and Section 4 Analytical Formulas

This module defines the exact memory access trace of recursive matrix multiplication (`rmmTrace`)
and the closed-form / recursive formulas from Section 4 of Wesley Smith, Aidan Goldfarb, and
Chen Ding, *Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
(`arXiv:2203.02536`, `main.tex` lines 286–579).

## Main definitions

* `RmmAddr`, `rmmAddLoop`, `rmmCall`, `rmmTrace`: exact depth-first left-to-right RMM access trace
  on `2^k × 2^k` matrices with fresh per-call temporary matrices addressed by recursion-tree path
  (correcting the pseudocode typo `B12 → B21` in `C21` at `main.tex:308`).
* `tempCount`, `tempCountSum`: Definition 2 (`def:tempcount`, `main.tex:323-329`).
* `nodeCount`: Definition 3 (`def:nodecount`, `main.tex:331-337`).
* `rmmDataSize`: total distinct data items `D_N = T_N + 2 N^2` in an `LN` call.
* `dt1`, `dt2`: temporary reuse-distance matrices (Lemmas 2 and 3, `main.tex:349-400`).
* `reuseCountAB`: input reuse count `RC(N, M) = N / (2M)` (Lemma 4, `main.tex:418-424`).
* `fTemp`, `fABPrime`, `fAB`, `rmmF`, `gTemp`, `gABPrime`, `gAB`, `rmmG`: input reuse-distance
  decompositions (Definition 5 and Lemmas 5–8, `main.tex:426-534`).
* `rmmReuseDistMultiset`: Theorem 2 multiset (`thm:rds`, `main.tex:537-548`) over levels
  `l ∈ {1, 2, …, N/2}`.
* `computeRmmRdd` and `alg1Iterations`: Algorithm 1 (`alg:rdd`, `main.tex:552-575`).

## Main results

* `tempCountSum_eq_tempCount`: proves `∑ i ≤ k, 8^(k-i) * (2^i)^2 = (2^k)^2 * (2 * 2^k - 1)`.
* `nodeCount_eq_cube_div`: proves `8^(k-m) = (2^k)^3 / (2^m)^3`.
* `alg1Iterations_eq` and `alg1Iterations_le`: proves Algorithm 1 runs in `O(N^2 log₂ N)` steps.
-/

public section

namespace Papers.arxiv_2203_02536

/-- Memory address accessed during Recursive Matrix Multiplication (RMM):
either an entry of input matrices `A`, `B`, or an entry `(i, j)` of the fresh temporary matrix
allocated at recursion-tree node `path : List (Fin 8)`. -/
inductive RmmAddr where
  /-- Entry `A[i, j]` (0-based) of input matrix `A`. -/
  | A (i j : ℕ)
  /-- Entry `B[i, j]` (0-based) of input matrix `B`. -/
  | B (i j : ℕ)
  /-- Entry `(i, j)` (0-based) of the output temporary matrix allocated at node `path`. -/
  | T (path : List (Fin 8)) (i j : ℕ)
  deriving DecidableEq

/-- Row-major matrix addition trace `C[cr+i, cc+j] = T1[i, j] + T2[i, j]` over `h × h` blocks. -/
@[expose] def rmmAddLoop (p1 p2 pC : List (Fin 8)) (cr cc h : ℕ) : List RmmAddr :=
  (List.range h).flatMap fun i ↦
    (List.range h).flatMap fun j ↦
      [RmmAddr.T p1 i j, RmmAddr.T p2 i j, RmmAddr.T pC (cr + i) (cc + j)]

theorem rmmAddLoop_one (p1 p2 pC : List (Fin 8)) (cr cc : ℕ) :
    rmmAddLoop p1 p2 pC cr cc 1 =
      [RmmAddr.T p1 0 0, RmmAddr.T p2 0 0, RmmAddr.T pC cr cc] := by
  simp [rmmAddLoop]

theorem rmmAddLoop_map (g : RmmAddr → RmmAddr) (p1 p2 pC : List (Fin 8)) (cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).map g =
      (List.range h).flatMap fun i ↦
        (List.range h).flatMap fun j ↦
          [g (RmmAddr.T p1 i j), g (RmmAddr.T p2 i j), g (RmmAddr.T pC (cr + i) (cc + j))] := by
  unfold rmmAddLoop
  simp [List.map_flatMap]

theorem mem_rmmAddLoop {p1 p2 pC : List (Fin 8)} {cr cc h : ℕ} {x : RmmAddr} :
    x ∈ rmmAddLoop p1 p2 pC cr cc h ↔
      ∃ i < h, ∃ j < h,
        x = RmmAddr.T p1 i j ∨ x = RmmAddr.T p2 i j ∨ x = RmmAddr.T pC (cr + i) (cc + j) := by
  simp only [rmmAddLoop, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil,
    or_false]

private theorem flatMap_range_split_rmm {α : Type} (f : ℕ → List α) {h i : ℕ} (hi : i < h) :
    (List.range h).flatMap f =
      (List.range i).flatMap f ++ f i ++
        (List.range (h - i - 1)).flatMap (fun d ↦ f (i + 1 + d)) := by
  have hr : List.range h =
      List.range i ++ i :: (List.range (h - i - 1)).map (fun d ↦ i + 1 + d) := by
    have h1 : h = i + (1 + (h - i - 1)) := by omega
    conv_lhs => rw [h1, List.range_add]
    congr 1
    rw [List.range_add, List.map_append, List.range_one, List.map_singleton, Nat.add_zero,
      List.singleton_append, List.map_map]
    congr 1
    apply List.map_congr_left
    intro d _
    dsimp only [Function.comp_apply]
    omega
  rw [hr, List.flatMap_append, List.flatMap_cons, List.flatMap_map]
  simp [List.append_assoc]

theorem rmmAddLoop_split_at (p1 p2 pC : List (Fin 8)) (cr cc : ℕ) {h i j : ℕ}
    (hi : i < h) (hj : j < h) :
    rmmAddLoop p1 p2 pC cr cc h =
      ((List.range i).flatMap (fun r ↦ (List.range h).flatMap fun c ↦
        [RmmAddr.T p1 r c, RmmAddr.T p2 r c, RmmAddr.T pC (cr + r) (cc + c)]) ++
      (List.range j).flatMap fun c ↦
        [RmmAddr.T p1 i c, RmmAddr.T p2 i c, RmmAddr.T pC (cr + i) (cc + c)]) ++
      [RmmAddr.T p1 i j, RmmAddr.T p2 i j, RmmAddr.T pC (cr + i) (cc + j)] ++
      ((List.range (h - j - 1)).flatMap (fun d ↦
        [RmmAddr.T p1 i (j + 1 + d), RmmAddr.T p2 i (j + 1 + d),
         RmmAddr.T pC (cr + i) (cc + (j + 1 + d))]) ++
      (List.range (h - i - 1)).flatMap fun d ↦
        (List.range h).flatMap fun c ↦
          [RmmAddr.T p1 (i + 1 + d) c, RmmAddr.T p2 (i + 1 + d) c,
           RmmAddr.T pC (cr + (i + 1 + d)) (cc + c)]) := by
  unfold rmmAddLoop
  rw [flatMap_range_split_rmm _ hi, flatMap_range_split_rmm _ hj]
  simp [List.append_assoc]

theorem rmmAddLoop_nodup_of_ne {p1 p2 pC : List (Fin 8)} (h12 : p1 ≠ p2) (h1C : p1 ≠ pC)
    (h2C : p2 ≠ pC) (cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).Nodup := by
  have htriple : ∀ {i₁ j₁ i₂ j₂ : ℕ} {x : RmmAddr},
      (i₁ ≠ i₂ ∨ j₁ ≠ j₂) →
      x ∈ [RmmAddr.T p1 i₁ j₁, RmmAddr.T p2 i₁ j₁, RmmAddr.T pC (cr + i₁) (cc + j₁)] →
      x ∈ [RmmAddr.T p1 i₂ j₂, RmmAddr.T p2 i₂ j₂, RmmAddr.T pC (cr + i₂) (cc + j₂)] →
      False := by
    intro i₁ j₁ i₂ j₂ x hne hx₁ hx₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
    rcases hx₁ with rfl | rfl | rfl <;> rcases hx₂ with h' | h' | h'
    · cases h'; exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · cases h'; exact h12 rfl
    · cases h'; exact h1C rfl
    · cases h'; exact h12 rfl
    · cases h'; exact hne.elim (fun h ↦ h rfl) (fun h ↦ h rfl)
    · cases h'; exact h2C rfl
    · cases h'; exact h1C rfl
    · cases h'; exact h2C rfl
    · simp only [RmmAddr.T.injEq, Nat.add_left_cancel_iff] at h'
      exact hne.elim (fun h ↦ h h'.2.1) (fun h ↦ h h'.2.2)
  unfold rmmAddLoop
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ ?_, ?_⟩
    · simp [List.nodup_cons, h12, h1C, h2C]
    · exact List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hne x hx₁ hx₂ ↦
        htriple (Or.inr hne) hx₁ hx₂
  · exact List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne x hx₁ hx₂ ↦ by
      simp only [List.mem_flatMap] at hx₁ hx₂
      rcases hx₁ with ⟨j₁, _, hx₁⟩
      rcases hx₂ with ⟨j₂, _, hx₂⟩
      exact htriple (Or.inl hne) hx₁ hx₂

/-- Exact depth-first left-to-right memory access trace of an `L(2^k)` RMM call at recursion-tree
node `path`, multiplying `A[ar..ar+2^k, ac..ac+2^k]` by `B[br..br+2^k, bc..bc+2^k]`
(`main.tex:300-310`, fixing the pseudocode typo `B12 → B21` in `C21` at line 308). -/
@[expose] def rmmCall : ℕ → List (Fin 8) → ℕ → ℕ → ℕ → ℕ → List RmmAddr
  | 0, path, ar, ac, br, bc =>
    [RmmAddr.A ar ac, RmmAddr.B br bc, RmmAddr.T path 0 0]
  | k + 1, path, ar, ac, br, bc =>
    let h := 2 ^ k
    let p0 := path ++ [0]; let p1 := path ++ [1]
    let p2 := path ++ [2]; let p3 := path ++ [3]
    let p4 := path ++ [4]; let p5 := path ++ [5]
    let p6 := path ++ [6]; let p7 := path ++ [7]
    rmmCall k p0 ar ac br bc ++
      rmmCall k p1 ar (ac + h) (br + h) bc ++
      rmmAddLoop p0 p1 path 0 0 h ++
    rmmCall k p2 ar ac br (bc + h) ++
      rmmCall k p3 ar (ac + h) (br + h) (bc + h) ++
      rmmAddLoop p2 p3 path 0 h h ++
    rmmCall k p4 (ar + h) ac br bc ++
      rmmCall k p5 (ar + h) (ac + h) (br + h) bc ++
      rmmAddLoop p4 p5 path h 0 h ++
    rmmCall k p6 (ar + h) ac br (bc + h) ++
      rmmCall k p7 (ar + h) (ac + h) (br + h) (bc + h) ++
      rmmAddLoop p6 p7 path h h h

/-- Top-level memory access trace of `2^k × 2^k` recursive matrix multiplication. -/
@[expose] def rmmTrace (k : ℕ) : List RmmAddr :=
  rmmCall k [] 0 0 0 0

theorem rmmCall_zero (path : List (Fin 8)) (ar ac br bc : ℕ) :
    rmmCall 0 path ar ac br bc = [RmmAddr.A ar ac, RmmAddr.B br bc, RmmAddr.T path 0 0] := rfl

theorem rmmCall_succ (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    rmmCall (k + 1) path ar ac br bc =
      rmmCall k (path ++ [0]) ar ac br bc ++
        rmmCall k (path ++ [1]) ar (ac + 2 ^ k) (br + 2 ^ k) bc ++
        rmmAddLoop (path ++ [0]) (path ++ [1]) path 0 0 (2 ^ k) ++
      rmmCall k (path ++ [2]) ar ac br (bc + 2 ^ k) ++
        rmmCall k (path ++ [3]) ar (ac + 2 ^ k) (br + 2 ^ k) (bc + 2 ^ k) ++
        rmmAddLoop (path ++ [2]) (path ++ [3]) path 0 (2 ^ k) (2 ^ k) ++
      rmmCall k (path ++ [4]) (ar + 2 ^ k) ac br bc ++
        rmmCall k (path ++ [5]) (ar + 2 ^ k) (ac + 2 ^ k) (br + 2 ^ k) bc ++
        rmmAddLoop (path ++ [4]) (path ++ [5]) path (2 ^ k) 0 (2 ^ k) ++
      rmmCall k (path ++ [6]) (ar + 2 ^ k) ac br (bc + 2 ^ k) ++
        rmmCall k (path ++ [7]) (ar + 2 ^ k) (ac + 2 ^ k) (br + 2 ^ k) (bc + 2 ^ k) ++
        rmmAddLoop (path ++ [6]) (path ++ [7]) path (2 ^ k) (2 ^ k) (2 ^ k) := rfl

theorem rmmTrace_zero : rmmTrace 0 = [RmmAddr.A 0 0, RmmAddr.B 0 0, RmmAddr.T [] 0 0] := rfl

theorem rmmTrace_succ (k : ℕ) :
    rmmTrace (k + 1) =
      rmmCall k [0] 0 0 0 0 ++
        rmmCall k [1] 0 (2 ^ k) (2 ^ k) 0 ++
        rmmAddLoop [0] [1] [] 0 0 (2 ^ k) ++
      rmmCall k [2] 0 0 0 (2 ^ k) ++
        rmmCall k [3] 0 (2 ^ k) (2 ^ k) (2 ^ k) ++
        rmmAddLoop [2] [3] [] 0 (2 ^ k) (2 ^ k) ++
      rmmCall k [4] (2 ^ k) 0 0 0 ++
        rmmCall k [5] (2 ^ k) (2 ^ k) (2 ^ k) 0 ++
        rmmAddLoop [4] [5] [] (2 ^ k) 0 (2 ^ k) ++
      rmmCall k [6] (2 ^ k) 0 0 (2 ^ k) ++
        rmmCall k [7] (2 ^ k) (2 ^ k) (2 ^ k) (2 ^ k) ++
        rmmAddLoop [6] [7] [] (2 ^ k) (2 ^ k) (2 ^ k) := by
  unfold rmmTrace
  simp only [rmmCall_succ, List.nil_append, Nat.zero_add]

/-! ### Definitions 2 and 3: Temporary Count, Node Count, and Call Data Size -/

/-- **Definition 2 (`def:tempcount`, `main.tex:323-329`)**: closed-form count of temporary scalar
elements allocated in an `LN` call to RMM, `T_N = N^2 * (2 * N - 1)`. -/
@[expose] def tempCount (N : ℕ) : ℕ :=
  N ^ 2 * (2 * N - 1)

/-- Summation form of Definition 2 (`main.tex:327`):
`∑ i = 0..k, 8^(k - i) * (2^i)^2`. -/
def tempCountSum (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (k + 1), 8 ^ (k - i) * (2 ^ i) ^ 2

/-- **Definition 2 identity (`main.tex:327`)**:
`∑_{i=0}^k 8^{k-i} (2^i)^2 = (2^k)^2 (2 · 2^k - 1)`. -/
theorem tempCountSum_eq_tempCount (k : ℕ) :
    tempCountSum k = tempCount (2 ^ k) := by
  induction k with
  | zero => simp [tempCountSum, tempCount]
  | succ k ih =>
    unfold tempCountSum at ih ⊢
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
    have hprev :
        ∑ i ∈ Finset.range (k + 1), 8 ^ (k + 1 - i) * (2 ^ i) ^ 2 =
        8 * ∑ i ∈ Finset.range (k + 1), 8 ^ (k - i) * (2 ^ i) ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hprev, ih]
    unfold tempCount
    have hpow : 1 ≤ 2 * 2 ^ k := by have := @Nat.one_le_two_pow k; omega
    have hpow2 : 1 ≤ 2 * 2 ^ (k + 1) := by have := @Nat.one_le_two_pow (k + 1); omega
    zify [hpow, hpow2]
    ring

/-- Recurrence `T_{2N} = 8 * T_N + (2N)^2` for `N ≥ 1`. -/
theorem tempCount_two_mul {N : ℕ} (hN : 1 ≤ N) :
    tempCount (2 * N) = 8 * tempCount N + (2 * N) ^ 2 := by
  unfold tempCount
  have h1 : 1 ≤ 2 * N := by omega
  have h2 : 1 ≤ 2 * (2 * N) := by omega
  zify [h1, h2]
  ring

theorem tempCount_zero : tempCount 0 = 0 := rfl

theorem tempCount_one : tempCount 1 = 1 := rfl

theorem tempCount_eq_sub {N : ℕ} (hN : 1 ≤ N) : tempCount N = 2 * N ^ 3 - N ^ 2 := by
  unfold tempCount
  have h1 : 1 ≤ 2 * N := by omega
  have h2 : N ^ 2 ≤ 2 * N ^ 3 :=
    calc N ^ 2 = N ^ 2 * 1 := (mul_one _).symm
      _ ≤ N ^ 2 * (2 * N) := Nat.mul_le_mul_left _ h1
      _ = 2 * N ^ 3 := by ring
  zify [h1, h2]; ring

/-- Total number of distinct data items touched in an `LN` call (`D_N = T_N + 2 N^2`,
used implicitly in Lemmas 2 and 3 at `main.tex:371-372, 397-398`). -/
@[expose] def rmmDataSize (N : ℕ) : ℕ :=
  tempCount N + 2 * N ^ 2

theorem rmmDataSize_eq {N : ℕ} (hN : 1 ≤ N) :
    rmmDataSize N = 2 * N ^ 3 + N ^ 2 := by
  unfold rmmDataSize tempCount
  have h1 : 1 ≤ 2 * N := by omega
  zify [h1]
  ring

/-- **Definition 3 (`def:nodecount`, `main.tex:331-337`)**: number of `L(2^m)` nodes in an `L(2^k)`
RMM recursion tree, `#L(2^m) = 8^(k - m)`. -/
@[expose] def nodeCount (k m : ℕ) : ℕ :=
  8 ^ (k - m)

/-- **Definition 3 identity (`main.tex:335`)**:
`8^(k - m) = (2^k)^3 / (2^m)^3` whenever `m ≤ k`. -/
theorem nodeCount_eq_cube_div {k m : ℕ} (hmk : m ≤ k) :
    nodeCount k m = (2 ^ k) ^ 3 / (2 ^ m) ^ 3 := by
  unfold nodeCount
  have h1 : (2 ^ k) ^ 3 = 8 ^ (k - m) * (2 ^ m) ^ 3 := by
    have h8 : (8 : ℕ) = 2 ^ 3 := by norm_num
    rw [h8, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
    congr 1; omega
  have hpos : 0 < (2 ^ m) ^ 3 := by positivity
  rw [h1, Nat.mul_div_cancel _ hpos]

theorem nodeCount_succ_self (k : ℕ) : nodeCount (k + 1) k = 8 := by
  unfold nodeCount; simp

theorem nodeCount_div_two {k m : ℕ} (hmk : m < k) :
    nodeCount k m / 2 = 4 * 8 ^ (k - 1 - m) := by
  unfold nodeCount
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
  have h1 : m + d + 1 - m = d + 1 := by omega
  have h2 : m + d + 1 - 1 - m = d := by omega
  rw [h1, h2, show 8 ^ (d + 1) = 2 * (4 * 8 ^ d) by ring, Nat.mul_div_right _ (by omega)]

theorem nodeCount_succ_left_div_two {k m : ℕ} (hmk : m < k) :
    nodeCount (k + 1) m / 2 = 8 * (nodeCount k m / 2) := by
  rw [nodeCount_div_two (by omega), nodeCount_div_two hmk]
  have h1 : k + 1 - 1 - m = (k - 1 - m) + 1 := by omega
  rw [h1, pow_succ]; ring

/-! ### Lemmas 2 and 3: Temporary Reuse-Distance Matrices `DT_{1,N}` and `DT_{2,N}` -/

/-- Auxiliary parameter `d₁` of Lemma 2 (`main.tex:371`, with balanced parentheses
`2 D_N - (2 T_{N/2} - 2((N/2)^2 - 1))` and `D_N = T_N + 2 N^2`). -/
@[expose] def dt1D1 (N : ℕ) : ℕ :=
  let h := N / 2
  2 * rmmDataSize N - (2 * tempCount h - 2 * (h ^ 2 - 1))

/-- Literal parenthesization of `d₁` from `main.tex:371` (`2 D_N - 2(T_{N/2} - 2((N/2)^2 - 1))`),
recorded solely to state the counterexample at `N = 4` in `## Formalization Notes`. -/
@[expose] def dt1D1Literal (N : ℕ) : ℕ :=
  let h := N / 2
  2 * rmmDataSize N - 2 * (tempCount h - 2 * (h ^ 2 - 1))

/-- Auxiliary parameter `d₂` of Lemma 2 (`main.tex:372`). -/
@[expose] def dt1D2 (N : ℕ) : ℕ :=
  let h := N / 2
  2 * rmmDataSize N - (4 * tempCount h + 2 * h ^ 2 - 2 * (h - 1) - (2 * h ^ 2 - h))

/-- **Lemma 2 (`lemma:temp1`, `main.tex:349-374`)**: exact reuse distance of entry `(i, j)`
(0-based, `i, j < N`) of a first-child temporary matrix `DT_{1,N}` at level `N = 2^m`.
Base case `N = 1` gives `4`. -/
@[expose] def dt1 (N i j : ℕ) : ℕ :=
  if N ≤ 1 then 4
  else
    let h := N / 2
    let d1 := dt1D1 N
    let d2 := dt1D2 N
    let phi := N ^ 3 - N ^ 2 / 2
    let delta := N ^ 3
    if i < h then
      if j < h then d1 - j
      else d2 + (i + 1) * h - h ^ 2 - (j - h)
    else
      if j < h then d1 - phi - j
      else d2 - delta + (i - h + 1) * h - h ^ 2 - (j - h)

/-- Auxiliary parameter `d₃` of Lemma 3 (`main.tex:397`). -/
@[expose] def dt2D3 (N : ℕ) : ℕ :=
  let h := N / 2
  rmmDataSize N - (2 * tempCount h - (2 * h ^ 2 - 1))

/-- Auxiliary parameter `d₄` of Lemma 3 (`main.tex:398`). -/
@[expose] def dt2D4 (N : ℕ) : ℕ :=
  let h := N / 2
  rmmDataSize N - 2 * h ^ 2 - (4 * tempCount h - 2 * h ^ 2 + 2) + (N - h ^ 2) + (h + 1)

/-- **Lemma 3 (`lemma:temp2`, `main.tex:375-400`)**: exact reuse distance of entry `(i, j)`
(0-based, `i, j < N`) of a second-child temporary matrix `DT_{2,N}` at level `N = 2^m`.
Base case `N = 1` gives `2`. -/
@[expose] def dt2 (N i j : ℕ) : ℕ :=
  if N ≤ 1 then 2
  else
    let h := N / 2
    let d3 := dt2D3 N
    let d4 := dt2D4 N
    let gamma := N ^ 3 - N ^ 2
    let omega := N ^ 3 - N ^ 2 / 2
    if i < h then
      if j < h then d3 + N * i
      else d4 + (3 * h) * i
    else
      if j < h then d3 - gamma + N * (i - h)
      else d4 - omega + (3 * h) * (i - h)

/-- Simplified polynomial form of `dt1D1 (2 * h)` for `h ≥ 1`. -/
theorem dt1D1_two_mul {h : ℕ} (hh : 1 ≤ h) :
    dt1D1 (2 * h) = 28 * h ^ 3 + 12 * h ^ 2 - 2 := by
  unfold dt1D1
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by omega)
  rw [hdiv, rmmDataSize_eq (by omega)]
  unfold tempCount
  have h1 : 1 ≤ h ^ 2 := by nlinarith
  have h2 : 1 ≤ 2 * h := by omega
  have h3 : 2 * (h ^ 2 - 1) ≤ 2 * (h ^ 2 * (2 * h - 1)) := by
    have : h ^ 2 - 1 ≤ h ^ 2 * (2 * h - 1) := by
      calc h ^ 2 - 1 ≤ h ^ 2 := Nat.sub_le _ _
        _ = h ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ h ^ 2 * (2 * h - 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have h4 : 2 * (h ^ 2 * (2 * h - 1)) - 2 * (h ^ 2 - 1) ≤ 2 * (2 * (2 * h) ^ 3 + (2 * h) ^ 2) := by
    zify [h1, h2, h3]; nlinarith
  have h5 : 2 ≤ 28 * h ^ 3 + 12 * h ^ 2 := by nlinarith
  zify [h1, h2, h3, h4, h5]
  ring

/-- Simplified polynomial form of `dt1D2 (2 * h)` for `h ≥ 1`. -/
theorem dt1D2_two_mul {h : ℕ} (hh : 1 ≤ h) :
    dt1D2 (2 * h) = 24 * h ^ 3 + 12 * h ^ 2 + h - 2 := by
  unfold dt1D2
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by omega)
  rw [hdiv, rmmDataSize_eq (by omega)]
  unfold tempCount
  have h1 : 1 ≤ 2 * h := by omega
  have h2 : h ≤ 2 * h ^ 2 := by nlinarith
  have h3 : 2 * (h - 1) ≤ 4 * (h ^ 2 * (2 * h - 1)) + 2 * h ^ 2 := by
    zify [hh, h1]; nlinarith
  have h4 : 2 * h ^ 2 - h ≤ 4 * (h ^ 2 * (2 * h - 1)) + 2 * h ^ 2 - 2 * (h - 1) := by
    zify [hh, h1, h2, h3]; nlinarith
  have h5 : 4 * (h ^ 2 * (2 * h - 1)) + 2 * h ^ 2 - 2 * (h - 1) - (2 * h ^ 2 - h) ≤
      2 * (2 * (2 * h) ^ 3 + (2 * h) ^ 2) := by
    zify [hh, h1, h2, h3, h4]; nlinarith
  have h6 : 2 ≤ 24 * h ^ 3 + 12 * h ^ 2 + h := by nlinarith
  zify [hh, h1, h2, h3, h4, h5, h6]
  ring

/-- Simplified polynomial form of `dt2D3 (2 * h)` for `h ≥ 1`. -/
theorem dt2D3_two_mul {h : ℕ} (hh : 1 ≤ h) :
    dt2D3 (2 * h) = 12 * h ^ 3 + 8 * h ^ 2 - 1 := by
  unfold dt2D3
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by omega)
  rw [hdiv, rmmDataSize_eq (by omega)]
  unfold tempCount
  have h1 : 1 ≤ 2 * h := by omega
  have h2 : 1 ≤ 2 * h ^ 2 := by nlinarith
  have h3 : 2 * h ^ 2 - 1 ≤ 2 * (h ^ 2 * (2 * h - 1)) := by zify [h1, h2]; nlinarith
  have h4 : 2 * (h ^ 2 * (2 * h - 1)) - (2 * h ^ 2 - 1) ≤ 2 * (2 * h) ^ 3 + (2 * h) ^ 2 := by
    zify [h1, h2, h3]; nlinarith
  have h5 : 1 ≤ 12 * h ^ 3 + 8 * h ^ 2 := by nlinarith
  zify [h1, h2, h3, h4, h5]
  ring

/-- Simplified polynomial form of `dt2D4 (2 * h)` for `h ≥ 1` (note: in `main.tex:398`,
`-(h^2 - 2h)` in `ℤ` is `+(2h - h^2)` when `h = 1` and `-(h^2 - 2h)` when `h ≥ 2`; we record
the exact `ℤ`-arithmetic simplification `8 h^3 + 7 h^2 + 3 h - 1`). -/
@[expose] def dt2D4Exact (N : ℕ) : ℕ :=
  let h := N / 2
  8 * h ^ 3 + 7 * h ^ 2 + 3 * h - 1

/-- For `h ≥ 2`, `dt2D4Exact (2 * h)` equals the exact `ℤ` expression in `main.tex:398`:
`D_N - 2 h^2 - (4 T_h - 2 h^2 + 2) - (h^2 - 2h) + (h + 1)`. -/
theorem dt2D4Exact_int_eq {h : ℕ} (hh : 1 ≤ h) :
    (dt2D4Exact (2 * h) : ℤ) =
      (rmmDataSize (2 * h) : ℤ) - 2 * (h : ℤ) ^ 2 -
        (4 * (tempCount h : ℤ) - 2 * (h : ℤ) ^ 2 + 2) -
        ((h : ℤ) ^ 2 - (2 * h : ℕ)) + ((h : ℤ) + 1) := by
  unfold dt2D4Exact
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by omega)
  rw [hdiv, rmmDataSize_eq (by omega)]
  unfold tempCount
  have h1 : 1 ≤ 2 * h := by omega
  have h2 : 1 ≤ 8 * h ^ 3 + 7 * h ^ 2 + 3 * h := by nlinarith
  zify [h1, h2]
  ring

/-- Exact `DT_{2,N}` using `dt2D4Exact` (matching the exact `ℤ` expression of `main.tex:398`
without `ℕ`-truncation at `h = 2` where `h^2 > 2h`). -/
@[expose] def dt2Exact (N i j : ℕ) : ℕ :=
  if N ≤ 1 then 2
  else
    let h := N / 2
    let d3 := dt2D3 N
    let d4 := dt2D4Exact N
    let gamma := N ^ 3 - N ^ 2
    let omega := N ^ 3 - N ^ 2 / 2
    if i < h then
      if j < h then d3 + N * i
      else d4 + (3 * h) * i
    else
      if j < h then d3 - gamma + N * (i - h)
      else d4 - omega + (3 * h) * (i - h)

theorem dt1_one (i j : ℕ) : dt1 1 i j = 4 := rfl

theorem dt1_two_mul {h : ℕ} (hh : 1 ≤ h) (i j : ℕ) :
    dt1 (2 * h) i j =
      let d1 := dt1D1 (2 * h)
      let d2 := dt1D2 (2 * h)
      let phi := (2 * h) ^ 3 - (2 * h) ^ 2 / 2
      let delta := (2 * h) ^ 3
      if i < h then
        if j < h then d1 - j
        else d2 + (i + 1) * h - h ^ 2 - (j - h)
      else
        if j < h then d1 - phi - j
        else d2 - delta + (i - h + 1) * h - h ^ 2 - (j - h) := by
  unfold dt1
  have hnot : ¬ (2 * h ≤ 1) := by omega
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by omega)
  simp only [hnot, hdiv, ↓reduceIte]

theorem dt2D4Exact_two_mul (h : ℕ) :
    dt2D4Exact (2 * h) = 8 * h ^ 3 + 7 * h ^ 2 + 3 * h - 1 := by
  unfold dt2D4Exact
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by omega)
  rw [hdiv]

theorem dt2Exact_one (i j : ℕ) : dt2Exact 1 i j = 2 := rfl

theorem dt2Exact_two_mul {h : ℕ} (hh : 1 ≤ h) (i j : ℕ) :
    dt2Exact (2 * h) i j =
      let d3 := dt2D3 (2 * h)
      let d4 := dt2D4Exact (2 * h)
      let gamma := (2 * h) ^ 3 - (2 * h) ^ 2
      let omega := (2 * h) ^ 3 - (2 * h) ^ 2 / 2
      if i < h then
        if j < h then d3 + 2 * h * i
        else d4 + (3 * h) * i
      else
        if j < h then d3 - gamma + 2 * h * (i - h)
        else d4 - omega + (3 * h) * (i - h) := by
  unfold dt2Exact
  have hnot : ¬ (2 * h ≤ 1) := by omega
  have hdiv : 2 * h / 2 = h := Nat.mul_div_right h (by omega)
  simp only [hnot, hdiv, ↓reduceIte]

/-! ### Lemmas 4–8 and Definition 5: Input Matrices `A` and `B` -/

/-- **Lemma 4 (`lemma:abcount`, `main.tex:418-424`)**: number of `LM` reuses of any entry of `A` or
`B` in an `LN` call: `RC(N, M) = N / (2 * M)`. -/
@[expose] def reuseCountAB (N M : ℕ) : ℕ :=
  N / (2 * M)

/-- **Lemma 5 (`lemma:a_temp`, `main.tex:441-449`, repaired)**: exact number of unique temporaries
in an `L(2^k)` reuse interval of `A[i, j]` (0-based `i < 2^k`, `j < 2^(k+1)`).
Note: corrects the coefficient on the `i`-indicator sum from `1` to `2` (`main.tex:446`). -/
@[expose] def fTemp (k i j : ℕ) : ℕ :=
  let N := 2 ^ k
  let base :=
    if k = 0 then tempCount 1 + 2 * 1 ^ 2
    else tempCount N + 2 * N ^ 2 + 8 * tempCount (2 ^ (k - 1)) -
      ∑ r ∈ Finset.range k, 2 * tempCount (2 ^ r)
  let jSum := ∑ r ∈ Finset.range (k + 1),
    if 2 ^ r ≤ (j % (2 * N)) % 2 ^ (r + 1) then 4 ^ r else 0
  let iSum := ∑ r ∈ Finset.range k,
    if 2 ^ r ≤ (i % N) % 2 ^ (r + 1) then 2 * 4 ^ r else 0
  base + jSum + iSum

/-- Literal Lemma 5 formula (`main.tex:446`, with coefficient `1` instead of `2` on the `i`-sum),
recorded solely for the counterexample at `N = 2, i = 2, j = 1` (0-based `i = 1, j = 0`). -/
@[expose] def fTempLiteral (k i j : ℕ) : ℕ :=
  let N := 2 ^ k
  let base :=
    if k = 0 then tempCount 1 + 2 * 1 ^ 2
    else tempCount N + 2 * N ^ 2 + 8 * tempCount (2 ^ (k - 1)) -
      ∑ r ∈ Finset.range k, 2 * tempCount (2 ^ r)
  let jSum := ∑ r ∈ Finset.range (k + 2),
    if 2 ^ r ≤ (j % (2 * N)) % 2 ^ (r + 1) then 4 ^ r else 0
  let iSum := ∑ r ∈ Finset.range (k + 1),
    if 2 ^ r ≤ (i % N) % 2 ^ (r + 1) then 4 ^ r else 0
  base + jSum + iSum

/-- **Lemma 6 auxiliary recursion (`lemma:a_a`, `main.tex:451-486`, repaired)**:
exact `f'_{A,B}(i, j, 2^k)` (0-based `i, j < 2^k`), matching the matrix recurrence at
`main.tex:451-459` (removing the double-counted `+ 4 N^2` and recursing on `f'_{A,B}`). -/
@[expose] def fABPrime : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | 1, i, j =>
    if i = 0 then (if j = 0 then 0 else 1)
    else (if j = 0 then 2 else 1)
  | k + 2, i, j =>
    let h := 2 ^ (k + 1)
    let q := 2 ^ k
    if i < q then
      if j < h then fABPrime (k + 1) i j
      else h ^ 2 + fABPrime (k + 1) i (j - h)
    else if i < h then
      if j < h then h ^ 2 else 2 * h ^ 2
    else if i < h + q then
      if j < h then 2 * h ^ 2 else h ^ 2
    else
      if j < h then h ^ 2 + fABPrime (k + 1) (i - h) j
      else fABPrime (k + 1) (i - h) (j - h)

/-- **Lemma 6 (`lemma:a_a`, `main.tex:461-487`, repaired)**: exact number of unique entries of
`A` and `B` in an `L(2^k)` reuse interval of `A[i, j]` (0-based `i, j < 2^k`). -/
@[expose] def fAB (k i j : ℕ) : ℕ :=
  4 * (2 ^ k) ^ 2 + fABPrime k i j

/-- Literal Lemma 6 formula (`main.tex:466, 472-479`) at `N = 4` (`k = 2`), which double-counts
`4 N^2` inside `f'_{A,B}` and recurses on `f_{A,B}` rather than `f'_{A,B}`. -/
@[expose] def fABLiteralAt4 (i j : ℕ) : ℕ :=
  4 * 4 ^ 2 + (4 * 4 ^ 2 + fAB 1 i j)

/-- **Definition 5 (`def:decomp`, `main.tex:426-432`)** for matrix `A`:
`F(i, j, 2^k) = f_T(i, j, 2^k) + f_{A,B}(i, j % 2^k, 2^k)` (0-based `i < 2^k, j < 2^(k+1)`). -/
@[expose] def rmmF (k i j : ℕ) : ℕ :=
  fTemp k i j + fAB k i (j % 2 ^ k)

/-- **Lemma 7 (`lemma:b_temp`, `main.tex:490-498`)**: exact number of unique temporaries in an
`L(2^k)` reuse interval of `B[i, j]` (0-based `i < 2^(k+1)`, `j < 2^k`). -/
@[expose] def gTemp (k i j : ℕ) : ℕ :=
  let N := 2 ^ k
  let base := 4 * tempCount N + 2 * N ^ 2 - ∑ r ∈ Finset.range k, 4 * tempCount (2 ^ r)
  let iSum := ∑ r ∈ Finset.range (k + 1),
    if 2 ^ r ≤ i % 2 ^ (r + 1) then 4 ^ r else 0
  let jSum := ∑ r ∈ Finset.range (k + 1),
    if 2 ^ r ≤ j % 2 ^ (r + 1) then 4 ^ r else 0
  base + iSum + jSum

/-- **Lemma 8 auxiliary recursion (`lemma:b_a`, `main.tex:500-534`)**:
exact `g'_{A,B}(i, j, 2^k)` (0-based `i, j < 2^(k+1)`), with base case `k = 0` (`N = 1`) equal
to `[[1, 1], [2, 0]]` (`main.tex:530-533`). -/
@[expose] def gABPrime : ℕ → ℕ → ℕ → ℕ
  | 0, i, j =>
    if i = 0 then 1
    else if j = 0 then 2 else 0
  | k + 1, i, j =>
    let N := 2 ^ (k + 1)
    let h := 2 ^ k
    if i < N then
      if j < h then gABPrime k i j
      else if j < N then N ^ 2 / 2
      else if j < N + h then 3 * N ^ 2 / 2
      else N ^ 2 + gABPrime k i (j - N)
    else
      if j < h then N ^ 2 + gABPrime k (i - N) j
      else if j < N then 3 * N ^ 2 / 2
      else if j < N + h then N ^ 2 / 2
      else gABPrime k (i - N) (j - N)

/-- **Lemma 8 (`lemma:b_a`, `main.tex:511-534`)**: exact number of unique entries of `A` and `B`
in an `L(2^k)` reuse interval of `B[i, j]` (0-based `i, j < 2^(k+1)`). -/
@[expose] def gAB (k i j : ℕ) : ℕ :=
  6 * (2 ^ k) ^ 2 + gABPrime k i j

/-- **Definition 5 (`def:decomp`, `main.tex:433-436`)** for matrix `B`:
`G(i, j, 2^k) = g_T(i, j % 2^k, 2^k) + g_{A,B}(i, j, 2^k)` (0-based `i, j < 2^(k+1)`). -/
@[expose] def rmmG (k i j : ℕ) : ℕ :=
  gTemp k i (j % 2 ^ k) + gAB k i j

theorem fTemp_zero (i j : ℕ) : fTemp 0 i j = 3 + if 1 ≤ j % 2 then 1 else 0 := by
  unfold fTemp tempCount
  simp

theorem fTemp_succ_eq (k i j : ℕ) :
    let N := 2 ^ (k + 1)
    fTemp (k + 1) i j =
      (tempCount N + 2 * N ^ 2 + 8 * tempCount (2 ^ k) -
        ∑ r ∈ Finset.range (k + 1), 2 * tempCount (2 ^ r)) +
      (∑ r ∈ Finset.range (k + 2),
        if 2 ^ r ≤ (j % (2 * N)) % 2 ^ (r + 1) then 4 ^ r else 0) +
      (∑ r ∈ Finset.range (k + 1),
        if 2 ^ r ≤ (i % N) % 2 ^ (r + 1) then 2 * 4 ^ r else 0) := by
  unfold fTemp
  simp

theorem fABPrime_zero (i j : ℕ) : fABPrime 0 i j = 0 := rfl

theorem fABPrime_one (i j : ℕ) :
    fABPrime 1 i j =
      if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 2 else 1) := rfl

theorem fABPrime_add_two (k i j : ℕ) :
    let h := 2 ^ (k + 1)
    let q := 2 ^ k
    fABPrime (k + 2) i j =
      if i < q then
        if j < h then fABPrime (k + 1) i j
        else h ^ 2 + fABPrime (k + 1) i (j - h)
      else if i < h then
        if j < h then h ^ 2 else 2 * h ^ 2
      else if i < h + q then
        if j < h then 2 * h ^ 2 else h ^ 2
      else
        if j < h then h ^ 2 + fABPrime (k + 1) (i - h) j
        else fABPrime (k + 1) (i - h) (j - h) := rfl

theorem rmmF_eq_add_fABPrime (k i j : ℕ) :
    rmmF k i j = fTemp k i j + (4 * (2 ^ k) ^ 2 + fABPrime k i (j % 2 ^ k)) := rfl

theorem rmmF_zero (i j : ℕ) : rmmF 0 i j = 7 + if 1 ≤ j % 2 then 1 else 0 := by
  rw [rmmF_eq_add_fABPrime, fTemp_zero, fABPrime_zero]
  omega

theorem gTemp_zero (i j : ℕ) :
    gTemp 0 i j = 6 + (if 1 ≤ i % 2 then 1 else 0) + (if 1 ≤ j % 2 then 1 else 0) := by
  unfold gTemp tempCount
  simp

theorem gTemp_succ_eq (k i j : ℕ) :
    let N := 2 ^ (k + 1)
    gTemp (k + 1) i j =
      (4 * tempCount N + 2 * N ^ 2 - ∑ r ∈ Finset.range (k + 1), 4 * tempCount (2 ^ r)) +
      (∑ r ∈ Finset.range (k + 2), if 2 ^ r ≤ i % 2 ^ (r + 1) then 4 ^ r else 0) +
      (∑ r ∈ Finset.range (k + 2), if 2 ^ r ≤ j % 2 ^ (r + 1) then 4 ^ r else 0) := rfl

theorem gABPrime_zero (i j : ℕ) :
    gABPrime 0 i j = if i = 0 then 1 else if j = 0 then 2 else 0 := rfl

theorem gABPrime_succ (k i j : ℕ) :
    let N := 2 ^ (k + 1)
    let h := 2 ^ k
    gABPrime (k + 1) i j =
      if i < N then
        if j < h then gABPrime k i j
        else if j < N then N ^ 2 / 2
        else if j < N + h then 3 * N ^ 2 / 2
        else N ^ 2 + gABPrime k i (j - N)
      else
        if j < h then N ^ 2 + gABPrime k (i - N) j
        else if j < N then 3 * N ^ 2 / 2
        else if j < N + h then N ^ 2 / 2
        else gABPrime k (i - N) (j - N) := rfl

theorem rmmG_eq_add_gABPrime (k i j : ℕ) :
    rmmG k i j = gTemp k i (j % 2 ^ k) + (6 * (2 ^ k) ^ 2 + gABPrime k i j) := rfl

theorem rmmG_zero (i j : ℕ) :
    rmmG 0 i j = 12 + (if 1 ≤ i % 2 then 1 else 0) + gABPrime 0 i j := by
  rw [rmmG_eq_add_gABPrime, pow_zero, Nat.mod_one, gTemp_zero]
  simp only [Nat.zero_mod, show ¬ (1 ≤ 0) by omega, ↓reduceIte, add_zero, one_pow, mul_one]
  omega

/-! ### Theorem 2 Multiset and Algorithm 1 Histogram -/

/-- Level-`m` contribution to the RMM reuse-distance multiset for `m < k` (where `N = 2^k`,
`l = 2^m`), splitting into first-child temporaries, second-child temporaries, `A` reuses,
and `B` reuses (`main.tex:542-545`). -/
@[expose] def rmmLevelMultiset (k m : ℕ) : Multiset ℕ :=
  let l := 2 ^ m
  let multT := nodeCount k m / 2
  let multA := 2 ^ (3 * (k - m) - 2)
  let multB := 2 ^ (3 * (k - m) - 3)
  let msT1 : Multiset ℕ :=
    ((Finset.range l ×ˢ Finset.range l).val.map fun p ↦ dt1 l p.1 p.2)
  let msT2 : Multiset ℕ :=
    ((Finset.range l ×ˢ Finset.range l).val.map fun p ↦ dt2Exact l p.1 p.2)
  let msA : Multiset ℕ :=
    ((Finset.range l ×ˢ Finset.range (2 * l)).val.map fun p ↦ rmmF m p.1 p.2)
  let msB : Multiset ℕ :=
    ((Finset.range (2 * l) ×ˢ Finset.range (2 * l)).val.map fun p ↦ rmmG m p.1 p.2)
  multT • msT1 + multT • msT2 + multA • msA + multB • msB

/-- **Theorem 2 (`thm:rds`, `main.tex:537-548`, repaired)**: complete symbolic reuse-distance
multiset of `2^k × 2^k` RMM, summed over all reuse levels `l = 2^m` with `m < k`
(i.e. `l ∈ {1, 2, …, N/2}`). -/
@[expose] def rmmReuseDistMultiset (k : ℕ) : Multiset ℕ :=
  ∑ m ∈ Finset.range k, rmmLevelMultiset k m

theorem rmmLevelMultiset_succ_left {k m : ℕ} (hmk : m < k) :
    rmmLevelMultiset (k + 1) m = 8 • rmmLevelMultiset k m := by
  unfold rmmLevelMultiset
  have hT : nodeCount (k + 1) m / 2 = 8 * (nodeCount k m / 2) :=
    nodeCount_succ_left_div_two hmk
  have hA : 2 ^ (3 * (k + 1 - m) - 2) = 8 * 2 ^ (3 * (k - m) - 2) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
    have h1 : 3 * (m + d + 1 + 1 - m) - 2 = 3 + (3 * (m + d + 1 - m) - 2) := by omega
    rw [h1, pow_add]; norm_num
  have hB : 2 ^ (3 * (k + 1 - m) - 3) = 8 * 2 ^ (3 * (k - m) - 3) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
    have h1 : 3 * (m + d + 1 + 1 - m) - 3 = 3 + (3 * (m + d + 1 - m) - 3) := by omega
    rw [h1, pow_add]; norm_num
  simp only [hT, hA, hB, smul_add, mul_smul]

theorem rmmLevelMultiset_succ_self (k : ℕ) :
    let h := 2 ^ k
    rmmLevelMultiset (k + 1) k =
      4 • ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ dt1 h p.1 p.2) +
      4 • ((Finset.range h ×ˢ Finset.range h).val.map fun p ↦ dt2Exact h p.1 p.2) +
      2 • ((Finset.range h ×ˢ Finset.range (2 * h)).val.map fun p ↦ rmmF k p.1 p.2) +
      ((Finset.range (2 * h) ×ˢ Finset.range (2 * h)).val.map fun p ↦ rmmG k p.1 p.2) := by
  unfold rmmLevelMultiset
  have hsub : k + 1 - k = 1 := by omega
  simp only [hsub, nodeCount_succ_self]
  norm_num

theorem rmmLevelMultiset_card (k m : ℕ) :
    let l := 2 ^ m
    (rmmLevelMultiset k m).card =
      2 * (nodeCount k m / 2) * l ^ 2 +
        2 ^ (3 * (k - m) - 2) * (2 * l ^ 2) +
        2 ^ (3 * (k - m) - 3) * (4 * l ^ 2) := by
  unfold rmmLevelMultiset
  simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_map, Finset.card_val,
    Finset.card_product, Finset.card_range]
  ring

/-- Scaling recurrence for `rmmReuseDistMultiset`:
`rmmReuseDistMultiset (k + 1) = 8 • rmmReuseDistMultiset k + rmmLevelMultiset (k + 1) k`. -/
theorem rmmReuseDistMultiset_succ (k : ℕ) :
    rmmReuseDistMultiset (k + 1) = 8 • rmmReuseDistMultiset k + rmmLevelMultiset (k + 1) k := by
  unfold rmmReuseDistMultiset
  rw [Finset.sum_range_succ, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  exact rmmLevelMultiset_succ_left (Finset.mem_range.mp hm)

theorem dmd_rmmLevelMultiset (k m : ℕ) :
    let l := 2 ^ m
    dmd (rmmLevelMultiset k m) =
      ((nodeCount k m / 2 : ℕ) : ℝ) *
        (∑ p ∈ Finset.range l ×ˢ Finset.range l, Real.sqrt (dt1 l p.1 p.2 : ℝ)) +
      ((nodeCount k m / 2 : ℕ) : ℝ) *
        (∑ p ∈ Finset.range l ×ˢ Finset.range l, Real.sqrt (dt2Exact l p.1 p.2 : ℝ)) +
      ((2 ^ (3 * (k - m) - 2) : ℕ) : ℝ) *
        (∑ p ∈ Finset.range l ×ˢ Finset.range (2 * l), Real.sqrt (rmmF m p.1 p.2 : ℝ)) +
      ((2 ^ (3 * (k - m) - 3) : ℕ) : ℝ) *
        (∑ p ∈ Finset.range (2 * l) ×ˢ Finset.range (2 * l), Real.sqrt (rmmG m p.1 p.2 : ℝ)) := by
  unfold rmmLevelMultiset
  simp only [dmd_add, dmd_nsmul, dmd_map_finset]

theorem dmd_rmmReuseDistMultiset (k : ℕ) :
    dmd (rmmReuseDistMultiset k) = ∑ m ∈ Finset.range k, dmd (rmmLevelMultiset k m) := by
  unfold rmmReuseDistMultiset
  have hdmd_sum : ∀ (s : Finset ℕ) (f : ℕ → Multiset ℕ),
      dmd (∑ m ∈ s, f m) = ∑ m ∈ s, dmd (f m) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, dmd_add, ih]
  exact hdmd_sum _ _

/-- Multiplicity check matching Theorem 2 (`main.tex:543-544`):
for `m < k`, `RC(2^k, 2^m) * ((2^k)^2 / (2 * (2^m)^2)) = 2^(3*(k - m) - 2)` and
`RC(2^k, 2^m) * ((2^k)^2 / (4 * (2^m)^2)) = 2^(3*(k - m) - 3)`. -/
theorem rmm_multiplicities_eq {k m : ℕ} (hmk : m < k) :
    reuseCountAB (2 ^ k) (2 ^ m) * ((2 ^ k) ^ 2 / (2 * (2 ^ m) ^ 2)) = 2 ^ (3 * (k - m) - 2) ∧
    reuseCountAB (2 ^ k) (2 ^ m) * ((2 ^ k) ^ 2 / (4 * (2 ^ m) ^ 2)) = 2 ^ (3 * (k - m) - 3) := by
  unfold reuseCountAB
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmk
  have hsub : m + d + 1 - m = d + 1 := by omega
  rw [hsub]
  have h1 : 2 ^ (m + d + 1) / (2 * 2 ^ m) = 2 ^ d := by
    have heq : 2 ^ (m + d + 1) = 2 ^ d * (2 * 2 ^ m) := by
      have : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ]; ring
      rw [this, ← pow_add]; congr 1; omega
    rw [heq, Nat.mul_div_cancel _ (by positivity)]
  have h2 : (2 ^ (m + d + 1)) ^ 2 / (2 * (2 ^ m) ^ 2) = 2 ^ (2 * d + 1) := by
    have heq : (2 ^ (m + d + 1)) ^ 2 = 2 ^ (2 * d + 1) * (2 * (2 ^ m) ^ 2) := by
      calc (2 ^ (m + d + 1)) ^ 2 = 2 ^ (2 * (m + d + 1)) := by rw [← pow_mul]; ring_nf
        _ = 2 ^ (2 * d + 1) * (2 ^ 1 * 2 ^ (2 * m)) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
        _ = 2 ^ (2 * d + 1) * (2 * (2 ^ m) ^ 2) := by rw [pow_one, ← pow_mul]; ring_nf
    rw [heq, Nat.mul_div_cancel _ (by positivity)]
  have h3 : (2 ^ (m + d + 1)) ^ 2 / (4 * (2 ^ m) ^ 2) = 2 ^ (2 * d) := by
    have heq : (2 ^ (m + d + 1)) ^ 2 = 2 ^ (2 * d) * (4 * (2 ^ m) ^ 2) := by
      calc (2 ^ (m + d + 1)) ^ 2 = 2 ^ (2 * (m + d + 1)) := by rw [← pow_mul]; ring_nf
        _ = 2 ^ (2 * d) * (2 ^ 2 * 2 ^ (2 * m)) := by
            rw [← pow_add, ← pow_add]; congr 1; omega
        _ = 2 ^ (2 * d) * (4 * (2 ^ m) ^ 2) := by
            have h4 : (2 : ℕ) ^ 2 = 4 := by norm_num
            rw [h4, ← pow_mul]; ring_nf
    rw [heq, Nat.mul_div_cancel _ (by positivity)]
  rw [h1, h2, h3, ← pow_add, ← pow_add]
  have he1 : d + (2 * d + 1) = 3 * (d + 1) - 2 := by omega
  have he2 : d + 2 * d = 3 * (d + 1) - 3 := by omega
  exact ⟨by rw [he1], by rw [he2]⟩

/-- **Algorithm 1 (`alg:rdd`, `main.tex:552-575`)**: computes the exact reuse-distance histogram
dictionary `RD : ℕ → ℕ` for `2^k × 2^k` RMM by iterating over levels `m < k` and index grids
`{0..l-1}^2 × {1,2}`, `{0..l-1} × {0..2l-1}`, and `{0..2l-1}^2`. -/
def computeRmmRdd (k : ℕ) (rd : ℕ) : ℕ :=
  ∑ m ∈ Finset.range k,
    let l := 2 ^ m
    let multT := nodeCount k m / 2
    let multA := 2 ^ (3 * (k - m) - 2)
    let multB := 2 ^ (3 * (k - m) - 3)
    (∑ p ∈ Finset.range l ×ˢ Finset.range l,
      ((if dt1 l p.1 p.2 = rd then multT else 0) +
       (if dt2Exact l p.1 p.2 = rd then multT else 0))) +
    (∑ p ∈ Finset.range l ×ˢ Finset.range (2 * l),
      if rmmF m p.1 p.2 = rd then multA else 0) +
    (∑ p ∈ Finset.range (2 * l) ×ˢ Finset.range (2 * l),
      if rmmG m p.1 p.2 = rd then multB else 0)

/-- Exact correspondence between Algorithm 1's histogram `computeRmmRdd k rd` and the multiplicity
of `rd` in Theorem 2's multiset `rmmReuseDistMultiset k`. -/
theorem computeRmmRdd_eq_count (k rd : ℕ) :
    computeRmmRdd k rd = (rmmReuseDistMultiset k).count rd := by
  unfold computeRmmRdd rmmReuseDistMultiset
  rw [Multiset.count_sum']
  apply Finset.sum_congr rfl
  intro m _
  unfold rmmLevelMultiset
  simp only [Multiset.count_add, Multiset.count_nsmul, Finset.sum_add_distrib]
  have hcount : ∀ {β : Type} (s : Finset β) (f : β → ℕ) (c : ℕ),
      (∑ p ∈ s, if f p = rd then c else 0) = c * (s.val.map f).count rd := by
    intro β s f c
    rw [Multiset.count_map]
    have hcard : (Multiset.filter (fun a ↦ rd = f a) s.val).card =
        ∑ p ∈ s, if f p = rd then 1 else 0 := by
      rw [← Finset.filter_val, Finset.card_val, Finset.card_filter]
      apply Finset.sum_congr rfl
      intro p _; by_cases h : f p = rd <;> simp [h, Ne.symm]
    rw [hcard, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _; split_ifs <;> ring
  rw [hcount, hcount, hcount, hcount]

/-- Total inner-loop iteration count of Algorithm 1 (`main.tex:557-571`) over levels `m < k`:
`∑_{m=0}^{k-1} (2 * (2^m)^2 + 2 * (2^m)^2 + 4 * (2^m)^2) = ∑_{m=0}^{k-1} 8 * 4^m`. -/
def alg1Iterations (k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range k,
    (2 * (2 ^ m * 2 ^ m) + 2 ^ m * (2 * 2 ^ m) + (2 * 2 ^ m) * (2 * 2 ^ m))

/-- Closed-form iteration count of Algorithm 1: `3 * alg1Iterations k = 8 * ((2^k)^2 - 1)`
(hence `O(N^2)` loop iterations and `O(N^2 log N)` total time with `O(log N)` arithmetic per
step, `main.tex:577`). -/
theorem alg1Iterations_eq (k : ℕ) :
    3 * alg1Iterations k = 8 * ((2 ^ k) ^ 2 - 1) := by
  induction k with
  | zero => simp [alg1Iterations]
  | succ k ih =>
    unfold alg1Iterations at ih ⊢
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    have h1 : 1 ≤ (2 ^ k) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
    have h2 : 1 ≤ (2 ^ (k + 1)) ^ 2 := Nat.one_le_pow 2 _ Nat.one_le_two_pow
    zify [h1, h2]
    ring

/-- Upper bound `alg1Iterations k ≤ 3 * (2^k)^2` (giving `O(N^2 log N)` total runtime with
`O(log N)` dictionary/evaluation cost per iteration, `main.tex:577`). -/
theorem alg1Iterations_le (k : ℕ) : alg1Iterations k ≤ 3 * (2 ^ k) ^ 2 := by
  have h := alg1Iterations_eq k
  omega

/-- Arithmetic check for the literal top-level index `l = N` in Theorem 2 (`main.tex:542-544`):
at `N = 2` (`k = 1`), `#L2 = 1` is odd (so `#L2 / 2 = 1/2 ∉ ℕ`) and `2 / (2 * 2) = 1/2 ∉ ℕ`,
while summing strictly over `l < N` yields `16` finite reuses. -/
theorem theorem2_top_level_arithmetic_discrepancy :
    nodeCount 1 1 = 1 ∧ reuseCountAB 2 2 = 0 ∧ (rmmReuseDistMultiset 1).card = 16 := by
  refine ⟨by decide, by decide, by decide⟩

end Papers.arxiv_2203_02536
