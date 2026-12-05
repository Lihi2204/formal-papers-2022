module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei-Chang Yeh, "Development of a Parallel
   BAT and Its Applications in Binary-state Network Reliability Problems", arXiv:2209.09711,
   https://arxiv.org/abs/2209.09711. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Papers.arxiv_2209_09711.BAT
public import Papers.arxiv_2209_09711.Defs
public import Papers.arxiv_2209_09711.EqualDivision
public import Papers.arxiv_2209_09711.PLSA
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Parallel BAT (PBAT): Correctness, Equivalence, Complexity, and Speedup (`arXiv:2209.09711`, §5)

This module formalizes the Parallel Binary-Addition-Tree Algorithm (PBAT) from Section 5 of
Wei-Chang Yeh, *Development of a Parallel BAT and Its Applications in Binary-state Network
Reliability Problems* (`arXiv:2209.09711`), proving its exactness for directed and undirected
binary-state network reliability, its equivalence to sequential BAT (and specialization at
$\chi = 1$), exact load-balanced per-thread step counts and $O(n 2^m / \chi)$ complexity bounds,
and the theoretical linear speedup and Amdahl's law relations discussed in Section 5.3.

## Main definitions

* `Papers.arxiv_2209_09711.pbatThreadRun`, `Papers.arxiv_2209_09711.pbatThreadVectors`,
  `Papers.arxiv_2209_09711.pbatThreadBatCost`: executable per-thread PBAT STEP 2.1–2.4 & 2.6
  loop generating the $\mu = 2^{m - d}$ vectors of division $i$ and tracking bit examinations.
* `Papers.arxiv_2209_09711.pbatDivisionReliability`, `Papers.arxiv_2209_09711.pbatReliability`:
  per-thread division reliability $R_i$ (STEP 2.5) and aggregated PBAT reliability
  $\sum_{i=1}^\chi R_i$ (STEP 3).
* `Papers.arxiv_2209_09711.pbatUndirectedDivisionReliability`,
  `Papers.arxiv_2209_09711.pbatUndirectedReliability`: undirected PBAT counterpart.
* `Papers.arxiv_2209_09711.pbatThreadWork`, `Papers.arxiv_2209_09711.pbatThreadFullWork`:
  per-thread combined BAT + PLSA work metrics.
* `Papers.arxiv_2209_09711.idealParallelRuntime`, `Papers.arxiv_2209_09711.amdahlRuntime`,
  `Papers.arxiv_2209_09711.utilityRate`: parallel runtime and Amdahl speedup models (§5.3).

## Main results

* `pbatThreadVectors_eq_map_finRange`, `pbatThreadVectors_prefix_invariant`: thread `i` emits
  precisely $X_{i, 1}, \dots, X_{i, \mu}$ in order while keeping the first $d$ prefix bits fixed.
* `pbatReliability_eq_reliability`, `pbatReliability_eq_batReliability`: PBAT computes the exact
  binary-state network reliability $R(G)$ and equals sequential BAT for every $d \le m$.
* `pbatThreadVectors_one_thread`, `pbatReliability_one_thread`: at $\chi = 1$ ($d = 0$), PBAT
  reduces identically to sequential BAT (Section 5.3).
* `pbatUndirectedReliability_eq_reliability`: PBAT computes exact undirected network reliability.
* `pbatThreadBatCost_eq`, `pbatThreadBatCost_le`, `pbatThreadWork_le`, `pbatThreadFullWork_le`:
  exact thread-independent BAT step count $2^{m - d + 1} - (m - d) - 2$ and $O(n 2^m / \chi)$
  per-thread work bound (Section 5.1).
* `idealParallel_ratio`, `amdahl_speedup_lt`, `amdahl_speedup_lt_inv_serial`,
  `amdahl_utilityRate_lt_one`: ideal linear speedup $T_a / T_b = b / a$ and Amdahl's law bounds
  explaining sublinear empirical speedup ratios (Section 5.3).
-/

public section

namespace Papers.arxiv_2209_09711

open Cslib

/-! ### Executable Per-Thread PBAT Procedure (STEP 2.1–2.6, §5.1) -/

/-- Executable STEP 2.3–2.4 & 2.6 loop for a single PBAT thread starting from state vector `X`
with `rem` vectors remaining to visit (halting when `rem = 1`, i.e., $N_\iota = \mu$). Returns
`(visitedVectors, batBitExaminations)`. -/
def pbatThreadLoopAux {m : ℕ} (X : BitString m) : ℕ → List (BitString m) × ℕ
  | 0 => ([], 0)
  | 1 => ([X], 0)
  | rem + 2 =>
    let rest := pbatThreadLoopAux (batBackNext X) (rem + 1)
    (X :: rest.1, batBackStepCost X + rest.2)

/-- Complete PBAT STEP 2.1–2.4 & 2.6 execution for thread/division `i : Fin (2 ^ d)`, starting
from `divStartVector i` (STEP 2.1–2.2) for `2 ^ (m - d)` vectors. -/
def pbatThreadRun {d m : ℕ} (i : Fin (2 ^ d)) : List (BitString m) × ℕ :=
  pbatThreadLoopAux (divStartVector i) (2 ^ (m - d))

/-- Sequence of $\mu = 2^{m - d}$ state vectors visited by PBAT thread `i`. -/
def pbatThreadVectors {d m : ℕ} (i : Fin (2 ^ d)) : List (BitString m) :=
  (pbatThreadRun (m := m) i).1

/-- Total number of backward BAT bit examinations executed by PBAT thread `i`. -/
def pbatThreadBatCost {d m : ℕ} (i : Fin (2 ^ d)) : ℕ :=
  (pbatThreadRun (m := m) i).2

private theorem pbatThreadLoopAux_eq {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    ∀ (rem k : ℕ) (hsum : k + (rem + 1) = 2 ^ (m - d)),
      (pbatThreadLoopAux (divVector h i ⟨k, by omega⟩) (rem + 1)).1 =
        (List.finRange (rem + 1)).map
          (fun j : Fin (rem + 1) ↦ divVector h i ⟨k + j.val, by omega⟩) ∧
      (pbatThreadLoopAux (divVector h i ⟨k, by omega⟩) (rem + 1)).2 =
        ∑ j : Fin rem, batBackStepCost (divVector h i ⟨k + j.val, by omega⟩)
  | 0, k, hsum => by
    rw [pbatThreadLoopAux]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil, Fin.val_zero,
      add_zero, Fin.sum_univ_zero, and_self]
  | rem + 1, k, hsum => by
    have hlt_sub : k + 1 < 2 ^ (m - d) := by omega
    have hlt_full : decBack (divVector h i ⟨k, by omega⟩) + 1 < 2 ^ m := by
      rw [decBack_divVector]
      have hfin := (divIndex h i ⟨k + 1, hlt_sub⟩).isLt
      rw [val_divIndex] at hfin
      omega
    have hnext : batBackNext (divVector h i ⟨k, by omega⟩) =
        divVector h i ⟨k + 1, hlt_sub⟩ := by
      apply decBack_injective
      rw [decBack_batBackNext hlt_full, decBack_divVector, decBack_divVector]
      dsimp only
      omega
    obtain ⟨ih_list, ih_cost⟩ := pbatThreadLoopAux_eq h i rem (k + 1) (by omega)
    rw [pbatThreadLoopAux]
    dsimp only
    rw [hnext, ih_list, ih_cost]
    constructor
    · conv_rhs => rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      refine List.map_congr_left fun j _ ↦ ?_
      simp only [Function.comp_def, Fin.val_succ]
      congr 1
      ext
      dsimp only
      omega
    · conv_rhs => rw [Fin.sum_univ_succ]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      ext
      simp only [Fin.val_succ]
      omega

/-- Exact trace theorem for PBAT STEP 2: thread `i` visits precisely `divVector h i k` for
`k = 0, …, μ - 1` in order. -/
theorem pbatThreadVectors_eq_map_finRange {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    pbatThreadVectors (m := m) i = (List.finRange (2 ^ (m - d))).map (divVector h i) := by
  have hpos : 1 ≤ 2 ^ (m - d) := Nat.one_le_two_pow
  have hsplit : 2 ^ (m - d) = (2 ^ (m - d) - 1) + 1 := by omega
  have hrun := (pbatThreadLoopAux_eq h i (2 ^ (m - d) - 1) 0 (by omega)).1
  rw [divVector_first_eq_divStartVector h i] at hrun
  change (pbatThreadLoopAux (divStartVector i) (2 ^ (m - d))).1 = _
  conv_lhs => rw [hsplit, hrun]
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, ← hsplit]
  · intro j hj₁ hj₂
    simp only [List.length_map, List.length_finRange] at hj₁ hj₂
    simp only [List.getElem_map, List.getElem_finRange, zero_add]
    congr 1

/-- Each PBAT thread visits exactly $\mu = 2^{m - d}$ state vectors. -/
theorem pbatThreadVectors_length {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    (pbatThreadVectors (m := m) i).length = 2 ^ (m - d) := by
  rw [pbatThreadVectors_eq_map_finRange h i, List.length_map, List.length_finRange]

/-- Each PBAT thread visits every vector in its division without repetition. -/
theorem pbatThreadVectors_nodup {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    (pbatThreadVectors (m := m) i).Nodup := by
  rw [pbatThreadVectors_eq_map_finRange h i]
  refine (List.nodup_finRange _).map fun k₁ k₂ hk ↦ ?_
  exact congrArg Prod.snd (divVector_injective h (a₁ := (i, k₁)) (a₂ := (i, k₂)) hk)

/-- The set of vectors visited by thread `i` equals the equal division $B_i = \mathrm{divisionSet}$
(§4.3, §5.1). -/
theorem toFinset_pbatThreadVectors {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    (pbatThreadVectors (m := m) i).toFinset = divisionSet h i := by
  ext X
  rw [List.mem_toFinset, pbatThreadVectors_eq_map_finRange h i, List.mem_map, mem_divisionSet_iff]
  constructor
  · rintro ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, List.mem_finRange k, rfl⟩

/-- Prefix invariance during PBAT thread execution: every vector visited by thread `i` has its
first `d` coordinates equal to $B_i^{(d)}$. -/
theorem pbatThreadVectors_prefix_invariant {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d))
    {X : BitString m} (hX : X ∈ pbatThreadVectors (m := m) i) (l : Fin m) (hl : l.val < d) :
    X l = batBackVector d i.val ⟨l.val, hl⟩ := by
  rw [pbatThreadVectors_eq_map_finRange h i, List.mem_map] at hX
  obtain ⟨k, -, rfl⟩ := hX
  exact divVector_apply_lt h i k l hl

/-! ### PBAT Reliability Algorithm & Main Correctness Theorems (§5.1, §5.3) -/

/-- Reliability contribution $R_i$ computed by thread `i` executing PBAT STEP 2.1–2.6 with PLSA
connectivity verification (STEP 2.5). -/
def pbatDivisionReliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (i : Fin (2 ^ d)) : ℝ :=
  ((pbatThreadVectors (m := m) i).map fun X ↦
    if plsaConnected (N.subgraph X) N.source N.sink then N.stateProb X else 0).sum

/-- Total network reliability $R_{\mathrm{PBAT}}(G) = \sum_{i=1}^\chi R_i$ computed by PBAT
(STEP 0–3, §5.1) using $\chi = 2^d$ threads. -/
def pbatReliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) (d : ℕ) : ℝ :=
  ∑ i : Fin (2 ^ d), pbatDivisionReliability N i

/-- Exact sum characterization of each thread's division reliability $R_i$. -/
theorem pbatDivisionReliability_eq_sum {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    pbatDivisionReliability N i =
      ∑ X ∈ divisionSet h i, if N.IsConnected X then N.stateProb X else 0 := by
  rw [pbatDivisionReliability, ← toFinset_pbatThreadVectors h i,
    List.sum_toFinset _ (pbatThreadVectors_nodup h i)]
  congr 1
  refine List.map_congr_left fun X _ ↦ ?_
  by_cases hX : N.IsConnected X
  · have hplsa : plsaConnected (N.subgraph X) N.source N.sink = true :=
      (plsaConnected_network_iff N X).mpr hX
    simp only [hplsa, hX, ↓reduceIte]
  · have hplsa : plsaConnected (N.subgraph X) N.source N.sink = false := by
      cases hc : plsaConnected (N.subgraph X) N.source N.sink
      · rfl
      · exact False.elim (hX ((plsaConnected_network_iff N X).mp hc))
    simp only [hplsa, hX, Bool.false_eq_true, ↓reduceIte]

/-- **Main Correctness Theorem of PBAT (§5.1)**: for any binary-state network
$G(V, E, \mathbf{D}_b)$ and any thread exponent $d \le m$ ($\chi = 2^d$ threads), PBAT computes
the exact two-terminal network reliability $R(G)$. -/
theorem pbatReliability_eq_reliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (h : d ≤ m) :
    pbatReliability N d = N.reliability := by
  rw [pbatReliability, N.reliability_eq_sum_ite]
  have hsum : ∑ i : Fin (2 ^ d), pbatDivisionReliability N i =
      ∑ i : Fin (2 ^ d), ∑ X ∈ divisionSet h i, if N.IsConnected X then N.stateProb X else 0 :=
    Finset.sum_congr rfl fun i _ ↦ pbatDivisionReliability_eq_sum N h i
  rw [hsum, ← Finset.sum_biUnion ((divisionSet_pairwiseDisjoint h).subset (Set.subset_univ _)),
    biUnion_divisionSet h]

/-- Equivalence between PBAT and sequential BAT for every valid thread count $\chi = 2^d$
($d \le m$). -/
theorem pbatReliability_eq_batReliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (h : d ≤ m) :
    pbatReliability N d = batReliability N := by
  rw [pbatReliability_eq_reliability N h, batReliability_eq_reliability N]

/-- Section 5.3 specialization ($\chi = 1$, i.e., $d = 0$): the single PBAT thread generates the
exact same vector sequence as sequential BAT. -/
theorem pbatThreadVectors_one_thread (m : ℕ) :
    pbatThreadVectors (m := m) (⟨0, by decide⟩ : Fin (2 ^ 0)) = batBackGenerate m := by
  rw [pbatThreadVectors_eq_map_finRange (Nat.zero_le m), batBackGenerate_eq_map_finRange]
  simp only [Nat.sub_zero]
  refine List.map_congr_left fun k _ ↦ ?_
  apply decBack_injective
  rw [decBack_divVector, decBack_decBackInv]
  simp only [zero_mul, zero_add]

/-- Section 5.3 specialization ($\chi = 1$, i.e., $d = 0$): "PBAT = BAT if $\chi = 1$". -/
theorem pbatReliability_one_thread {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) :
    pbatReliability N 0 = batReliability N :=
  pbatReliability_eq_batReliability N (Nat.zero_le m)

/-! ### Undirected PBAT Counterpart (§5.3 Benchmark Networks) -/

/-- Per-thread reliability contribution $R_i$ of PBAT on an undirected binary-state network. -/
def pbatUndirectedDivisionReliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (U : UndirectedBinaryStateNetwork V m) {d : ℕ} (i : Fin (2 ^ d)) : ℝ :=
  ((pbatThreadVectors (m := m) i).map fun X ↦
    if plsaConnected (U.subgraphDigraph X) U.source U.sink then U.stateProb X else 0).sum

/-- Total PBAT reliability on an undirected binary-state network with $\chi = 2^d$ threads. -/
def pbatUndirectedReliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (U : UndirectedBinaryStateNetwork V m) (d : ℕ) : ℝ :=
  ∑ i : Fin (2 ^ d), pbatUndirectedDivisionReliability U i

/-- PBAT computes the exact two-terminal reliability of any undirected binary-state network. -/
theorem pbatUndirectedReliability_eq_reliability {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (U : UndirectedBinaryStateNetwork V m) {d : ℕ} (h : d ≤ m) :
    pbatUndirectedReliability U d = U.reliability := by
  rw [pbatUndirectedReliability, U.reliability_eq_sum_ite]
  have hdiv : ∀ i : Fin (2 ^ d),
      pbatUndirectedDivisionReliability U i =
        ∑ X ∈ divisionSet h i, if U.IsConnected X then U.stateProb X else 0 := by
    intro i
    rw [pbatUndirectedDivisionReliability, ← toFinset_pbatThreadVectors h i,
      List.sum_toFinset _ (pbatThreadVectors_nodup h i)]
    congr 1
    refine List.map_congr_left fun X _ ↦ ?_
    by_cases hX : U.IsConnected X
    · have hplsa : plsaConnected (U.subgraphDigraph X) U.source U.sink = true :=
        (plsaConnected_undirected_iff U X).mpr hX
      simp only [hplsa, hX, ↓reduceIte]
    · have hplsa : plsaConnected (U.subgraphDigraph X) U.source U.sink = false := by
        cases hc : plsaConnected (U.subgraphDigraph X) U.source U.sink
        · rfl
        · exact False.elim (hX ((plsaConnected_undirected_iff U X).mp hc))
      simp only [hplsa, hX, Bool.false_eq_true, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ ↦ hdiv i,
    ← Finset.sum_biUnion ((divisionSet_pairwiseDisjoint h).subset (Set.subset_univ _)),
    biUnion_divisionSet h]

/-! ### Exact Per-Thread Work and $O(n 2^m / \chi)$ Complexity Bounds (§5.1) -/

/-- Exact load-balanced per-thread BAT step count (Section 5.1): every thread `i` executes
precisely $2^{m - d + 1} - (m - d) - 2$ bit examinations, independent of thread index `i`. -/
theorem pbatThreadBatCost_eq {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    pbatThreadBatCost (m := m) i = 2 ^ (m - d + 1) - (m - d) - 2 := by
  have hpos : 1 ≤ 2 ^ (m - d) := Nat.one_le_two_pow
  have hsplit : 2 ^ (m - d) = (2 ^ (m - d) - 1) + 1 := by omega
  have hrun := (pbatThreadLoopAux_eq h i (2 ^ (m - d) - 1) 0 (by omega)).2
  rw [divVector_first_eq_divStartVector h i] at hrun
  change (pbatThreadLoopAux (divStartVector i) (2 ^ (m - d))).2 = _
  rw [hsplit, hrun]
  have hcongr : ∑ j : Fin (2 ^ (m - d) - 1),
      batBackStepCost (divVector h i ⟨0 + j.val, by omega⟩) =
      ∑ j ∈ Finset.range (2 ^ (m - d) - 1),
        batBackStepCost (batBackVector (m - d) j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj_lt : j.val < 2 ^ (m - d) := by omega
    have hcost := batBackStepCost_divVector h i ⟨j.val, hj_lt⟩ (by dsimp only; omega)
    have hfin : (⟨0 + j.val, by omega⟩ : Fin (2 ^ (m - d))) = ⟨j.val, hj_lt⟩ := by
      ext
      simp only [zero_add]
    rw [hfin, hcost]
  rw [hcongr, sum_batBackStepCost_transitions (m - d)]

/-- Per-thread BAT bit examinations are at most $2 \mu = 2 \cdot (2^m / \chi)$. -/
theorem pbatThreadBatCost_le {d m : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    pbatThreadBatCost (m := m) i ≤ 2 * (2 ^ m / 2 ^ d) := by
  rw [pbatThreadBatCost_eq h i, ← two_pow_sub_eq_div h, Nat.pow_succ]
  omega

/-- Combined per-thread PBAT work counting BAT bit examinations plus PLSA layer iterations
(Section 5.1). -/
def pbatThreadWork {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (i : Fin (2 ^ d)) : ℕ :=
  pbatThreadBatCost (m := m) i +
    ((pbatThreadVectors (m := m) i).map fun X ↦
      plsaLayerCount (N.subgraph X) N.source N.sink).sum

/-- Refined per-thread PBAT work counting BAT bit examinations plus PLSA layer iterations and
active-arc inspections. -/
def pbatThreadFullWork {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (i : Fin (2 ^ d)) : ℕ :=
  pbatThreadBatCost (m := m) i +
    ((pbatThreadVectors (m := m) i).map fun X ↦
      plsaLayerCount (N.subgraph X) N.source N.sink + plsaArcChecks N X).sum

/-- Section 5.1 per-thread time-complexity bound $O(n \mu) = O(n 2^m / \chi)$: every thread's
combined BAT + PLSA layer work is at most $(|V| + 2) \cdot (2^m / 2^d)$. -/
theorem pbatThreadWork_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    pbatThreadWork N i ≤ (Fintype.card V + 2) * (2 ^ m / 2 ^ d) := by
  unfold pbatThreadWork
  have hbat := pbatThreadBatCost_le h i
  have hplsa : ((pbatThreadVectors (m := m) i).map fun X ↦
      plsaLayerCount (N.subgraph X) N.source N.sink).sum ≤
      Fintype.card V * (2 ^ m / 2 ^ d) := by
    calc
      ((pbatThreadVectors (m := m) i).map fun X ↦
          plsaLayerCount (N.subgraph X) N.source N.sink).sum
          ≤ ((pbatThreadVectors (m := m) i).map fun _ ↦ Fintype.card V).sum :=
        List.sum_le_sum fun X _ ↦ plsaLayerCount_le_card (N.subgraph X) N.source N.sink
      _ = (pbatThreadVectors (m := m) i).length * Fintype.card V := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      _ = Fintype.card V * (2 ^ m / 2 ^ d) := by
        rw [pbatThreadVectors_length h i, two_pow_sub_eq_div h, Nat.mul_comm]
  calc
    pbatThreadBatCost (m := m) i + ((pbatThreadVectors (m := m) i).map fun X ↦
        plsaLayerCount (N.subgraph X) N.source N.sink).sum
        ≤ 2 * (2 ^ m / 2 ^ d) + Fintype.card V * (2 ^ m / 2 ^ d) := Nat.add_le_add hbat hplsa
    _ = (Fintype.card V + 2) * (2 ^ m / 2 ^ d) := by ring

/-- Refined per-thread complexity bound including arc inspections: at most
$(|V| + m + 2) \cdot (2^m / 2^d)$ operations per thread. -/
theorem pbatThreadFullWork_le {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (N : BinaryStateNetwork V m) {d : ℕ} (h : d ≤ m) (i : Fin (2 ^ d)) :
    pbatThreadFullWork N i ≤ (Fintype.card V + m + 2) * (2 ^ m / 2 ^ d) := by
  unfold pbatThreadFullWork
  have hbat := pbatThreadBatCost_le h i
  have hplsa : ((pbatThreadVectors (m := m) i).map fun X ↦
      plsaLayerCount (N.subgraph X) N.source N.sink + plsaArcChecks N X).sum ≤
      (Fintype.card V + m) * (2 ^ m / 2 ^ d) := by
    calc
      ((pbatThreadVectors (m := m) i).map fun X ↦
          plsaLayerCount (N.subgraph X) N.source N.sink + plsaArcChecks N X).sum
          ≤ ((pbatThreadVectors (m := m) i).map fun _ ↦ Fintype.card V + m).sum :=
        List.sum_le_sum fun X _ ↦ Nat.add_le_add
          (plsaLayerCount_le_card (N.subgraph X) N.source N.sink) (plsaArcChecks_le N X)
      _ = (pbatThreadVectors (m := m) i).length * (Fintype.card V + m) := by
        simp only [List.map_const', List.sum_replicate, smul_eq_mul]
      _ = (Fintype.card V + m) * (2 ^ m / 2 ^ d) := by
        rw [pbatThreadVectors_length h i, two_pow_sub_eq_div h, Nat.mul_comm]
  calc
    pbatThreadBatCost (m := m) i + ((pbatThreadVectors (m := m) i).map fun X ↦
        plsaLayerCount (N.subgraph X) N.source N.sink + plsaArcChecks N X).sum
        ≤ 2 * (2 ^ m / 2 ^ d) + (Fintype.card V + m) * (2 ^ m / 2 ^ d) :=
      Nat.add_le_add hbat hplsa
    _ = (Fintype.card V + m + 2) * (2 ^ m / 2 ^ d) := by ring

/-! ### Theoretical Linear Speedup and Amdahl's Law (§5.3) -/

/-- Ideal linear parallel runtime model $T(\chi) = W / \chi$ (§5.3). -/
noncomputable def idealParallelRuntime (W χ : ℝ) : ℝ :=
  W / χ

/-- Section 5.3 theoretical speedup ratio: under ideal linear parallel scaling,
$T_a / T_b = b / a$. -/
theorem idealParallel_ratio {W a b : ℝ} (hW : W ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    idealParallelRuntime W a / idealParallelRuntime W b = b / a := by
  unfold idealParallelRuntime
  field_simp

/-- Amdahl's law runtime model $T(\chi) = T_1 (s + (1 - s) / \chi)$ with serial fraction $s$
(§5.3). -/
noncomputable def amdahlRuntime (T₁ s χ : ℝ) : ℝ :=
  T₁ * (s + (1 - s) / χ)

/-- Utility rate $(T_a / T_b) / (b / a)$ defined in Section 5.3 (Table 7). -/
noncomputable def utilityRate (Ta Tb a b : ℝ) : ℝ :=
  (Ta / Tb) / (b / a)

/-- Amdahl's law sublinear speedup bound (§5.3): for any positive serial fraction $s \in (0, 1)$
and $\chi > 1$ threads, the speedup $T_1 / T(\chi)$ is strictly less than $\chi$. -/
theorem amdahl_speedup_lt {T₁ s χ : ℝ} (hT : 0 < T₁) (hs0 : 0 < s) (hs1 : s < 1) (hχ : 1 < χ) :
    T₁ / amdahlRuntime T₁ s χ < χ := by
  unfold amdahlRuntime
  have hχ0 : 0 < χ := by linarith
  have hden : 0 < T₁ * (s + (1 - s) / χ) := by
    have : 0 < (1 - s) / χ := div_pos (by linarith) hχ0
    nlinarith
  rw [div_lt_iff₀ hden]
  have hgt : 1 < χ * (s + (1 - s) / χ) := by
    have hmul : χ * (s + (1 - s) / χ) = χ * s + (1 - s) := by
      field_simp
    rw [hmul]
    nlinarith
  nlinarith

/-- Amdahl's law ceiling (§5.3): for any serial fraction $s \in (0, 1)$ and $\chi > 0$, speedup
is strictly bounded above by $1 / s$. -/
theorem amdahl_speedup_lt_inv_serial {T₁ s χ : ℝ} (hT : 0 < T₁) (hs0 : 0 < s) (hs1 : s < 1)
    (hχ : 0 < χ) :
    T₁ / amdahlRuntime T₁ s χ < 1 / s := by
  unfold amdahlRuntime
  have hterm : 0 < (1 - s) / χ := div_pos (by linarith) hχ
  have hden : 0 < T₁ * (s + (1 - s) / χ) := by nlinarith
  rw [div_lt_div_iff₀ hden hs0]
  nlinarith

/-- Amdahl's law utility-rate bound (§5.3, Table 7): whenever $0 < s < 1$ and $0 < a < b$, the
utility rate $(T_a / T_b) / (b / a)$ is strictly less than `1`. -/
theorem amdahl_utilityRate_lt_one {T₁ s a b : ℝ} (hT : 0 < T₁) (hs0 : 0 < s) (hs1 : s < 1)
    (ha : 0 < a) (hab : a < b) :
    utilityRate (amdahlRuntime T₁ s a) (amdahlRuntime T₁ s b) a b < 1 := by
  unfold utilityRate amdahlRuntime
  have hb : 0 < b := lt_trans ha hab
  have hTb : 0 < s + (1 - s) / b := by
    have : 0 < (1 - s) / b := div_pos (by linarith) hb
    linarith
  have hba : 0 < b / a := div_pos hb ha
  have hden : 0 < T₁ * (s + (1 - s) / b) := mul_pos hT hTb
  rw [div_lt_one hba, div_lt_iff₀ hden]
  have hsimp : b / a * (T₁ * (s + (1 - s) / b)) - T₁ * (s + (1 - s) / a) =
      T₁ * s * (b - a) / a := by
    field_simp
    ring
  have hpos : 0 < T₁ * s * (b - a) / a := by
    have h1 : 0 < T₁ * s * (b - a) := by
      have : 0 < b - a := by linarith
      positivity
    exact div_pos h1 ha
  linarith

end Papers.arxiv_2209_09711
