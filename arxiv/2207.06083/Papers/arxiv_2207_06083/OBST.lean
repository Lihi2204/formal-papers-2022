module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerry Lacmou Zeutouo, Vianney Kengne
   Tchendji, Jean Frederic Myoupo, "Four-splitting based coarse-grained multicomputer parallel
   algorithm for the optimal binary search tree problem", arXiv:2207.06083,
   https://arxiv.org/abs/2207.06083, DOI: https://doi.org/10.1080/17445760.2022.2102168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.OptimalBST.Knuth
public import CslibFrontier.Algorithms.WordRAM.OptimalBST
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Optimal binary search tree problem and sequential algorithms

Formalizes Section 2 of Zeutouo, Kengne Tchendji, and Myoupo (`arXiv:2207.06083`), bridging the
paper's expected search cost (Equation (1)) and dynamic-programming table `Tree[i, j]`
(Equation (2)) directly to `Cslib.Algorithms.Lean.OptimalBST` and
`Cslib.Algorithms.WordRAM.OptimalBST`.

## Main definitions

* `Papers.«arxiv-2207.06083».IsOBSTProbDist`: probability-distribution predicate on `n` access
  weights `p₁, …, pₙ` and `n + 1` dummy-key failure weights `q₀, …, qₙ`.
* `Papers.«arxiv-2207.06083».obstWeight`: interval weight `w(i, j)` (abbreviation for
  `Cslib.Algorithms.Lean.OptimalBST.knuthWeight`).
* `Papers.«arxiv-2207.06083».obstCost`: overall search cost `Cost(T)` of Equation (1), counting
  each internal key at `searchVisits k t` and each dummy leaf at `successorVisits g t + 1`.
* `Papers.«arxiv-2207.06083».obstDP`: optimal expected cost `Tree[i, j]` of Equation (2).
* `Papers.«arxiv-2207.06083».godboleAlgorithm`, `Papers.«arxiv-2207.06083».knuthAlgorithm`:
  recalls of Godbole's `O(n³)` and Knuth's `O(n²)` sequential algorithms from `CslibFrontier`.

## Main results

* `Papers.«arxiv-2207.06083».obstCost_eq_treeCost_add`: Equation (1) equals `treeCost` plus
  `∑ g ∈ Icc i j, q g`.
* `Papers.«arxiv-2207.06083».obstDP_eq_optCost_add`: Equation (2) equals `optCost` plus
  `∑ g ∈ Icc i j, q g`.
* `Papers.«arxiv-2207.06083».isLeast_obstDP`: `obstDP p q 0 n` is the minimum of `obstCost` over
  all binary search trees on keys `1, …, n`, attained by `optTree`.
* `Papers.«arxiv-2207.06083».knuth_monotonicity`, `Papers.«arxiv-2207.06083».knuth_optimality`,
  `Papers.«arxiv-2207.06083».knuth_window_sum_le`,
  `Papers.«arxiv-2207.06083».knuth_wordRAM_quadratic`: monotonicity, optimality, quadratic
  telescoping, and Word-RAM quadratic runtime of Knuth's sequential algorithm.
* `Papers.«arxiv-2207.06083».section2_example_costs`: verification of the five BST costs
  (`20, 26, 21, 18, 16`) and optimum (`16`) for keys `⟨a, b, c⟩` with frequencies `3, 1, 7`.
-/

public section

namespace Papers.arxiv_2207_06083

open Finset
open Cslib.Algorithms.Lean.OptimalBST
open Cslib.DataStructure.SearchTree

/-- Valid probability weights for an `n`-key OBST instance (`main.tex:127`): nonnegative access
probabilities `p₁, …, pₙ` and failure probabilities `q₀, …, qₙ` summing to `1`. -/
def IsOBSTProbDist (n : ℕ) (p q : ℕ → ℝ) : Prop :=
  (∀ i ∈ Icc 1 n, 0 ≤ p i) ∧ (∀ i ∈ Icc 0 n, 0 ≤ q i) ∧
    (∑ i ∈ Icc 1 n, p i + ∑ i ∈ Icc 0 n, q i = 1)

/-- Strictly positive probability weights for an `n`-key OBST instance. -/
def IsStrictOBSTProbDist (n : ℕ) (p q : ℕ → ℝ) : Prop :=
  (∀ i ∈ Icc 1 n, 0 < p i) ∧ (∀ i ∈ Icc 0 n, 0 < q i) ∧
    (∑ i ∈ Icc 1 n, p i + ∑ i ∈ Icc 0 n, q i = 1)

/-- Characterization of `IsOBSTProbDist`. -/
theorem isOBSTProbDist_iff {n : ℕ} {p q : ℕ → ℝ} :
    IsOBSTProbDist n p q ↔
      (∀ i ∈ Icc 1 n, 0 ≤ p i) ∧ (∀ i ∈ Icc 0 n, 0 ≤ q i) ∧
        (∑ i ∈ Icc 1 n, p i + ∑ i ∈ Icc 0 n, q i = 1) :=
  Iff.rfl

/-- Characterization of `IsStrictOBSTProbDist`. -/
theorem isStrictOBSTProbDist_iff {n : ℕ} {p q : ℕ → ℝ} :
    IsStrictOBSTProbDist n p q ↔
      (∀ i ∈ Icc 1 n, 0 < p i) ∧ (∀ i ∈ Icc 0 n, 0 < q i) ∧
        (∑ i ∈ Icc 1 n, p i + ∑ i ∈ Icc 0 n, q i = 1) :=
  Iff.rfl

/-- Every strictly positive probability distribution is a valid OBST probability distribution. -/
theorem IsStrictOBSTProbDist.toOBSTProbDist {n : ℕ} {p q : ℕ → ℝ}
    (h : IsStrictOBSTProbDist n p q) : IsOBSTProbDist n p q :=
  ⟨fun i hi ↦ (h.1 i hi).le, fun i hi ↦ (h.2.1 i hi).le, h.2.2⟩

/-- The interval weight `w(i, j) = ∑_{k=i+1}^j p_k + ∑_{g=i}^j q_g` (`main.tex:133`),
directly reusing `Cslib.Algorithms.Lean.OptimalBST.knuthWeight`. -/
abbrev obstWeight {β : Type*} [AddCommMonoid β] (p q : ℕ → β) (i j : ℕ) : β :=
  knuthWeight p q i j

/-- Expansion of `obstWeight p q i j` as the sum of internal-key and dummy-key weights on
`(i, j]` and `[i, j]`. -/
theorem obstWeight_eq_sum {β : Type*} [AddCommMonoid β] (p q : ℕ → β) (i j : ℕ) :
    obstWeight p q i j = ∑ k ∈ Ioc i j, p k + ∑ g ∈ Icc i j, q g := by
  unfold obstWeight knuthWeight
  rfl

/-- Overall search cost `Cost(T)` of Equation (1) (`main.tex:129`) on keys `i + 1, …, j` and dummy
keys `i, …, j`: internal key `k` has depth `searchVisits k t` (`1` at the root) and dummy leaf `g`
has depth `successorVisits g t + 1` (`1` in an empty subtree). -/
def obstCost {β : Type*} [AddCommMonoid β] (p q : ℕ → β) (i j : ℕ) (t : BinaryTree ℕ) : β :=
  ∑ k ∈ Ioc i j, searchVisits k t • p k + ∑ g ∈ Icc i j, (successorVisits g t + 1) • q g

/-- Equation (1) exceeds `Cslib.Algorithms.Lean.OptimalBST.treeCost` by the sum of dummy-key
weights `∑ g ∈ Icc i j, q g`, reflecting that each dummy leaf sits one level below its parent. -/
theorem obstCost_eq_treeCost_add {β : Type*} [AddCommMonoid β] (p q : ℕ → β) {i j : ℕ}
    {t : BinaryTree ℕ} (ht : IsBST i j t) :
    obstCost p q i j t = treeCost (obstWeight p q) i j t + ∑ g ∈ Icc i j, q g := by
  unfold obstCost
  rw [treeCost_knuthWeight p q ht, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  rw [add_nsmul, one_nsmul]

section Recurrence

variable {β : Type*} [AddCommMonoid β] [LinearOrder β]

/-- Fuel-indexed dynamic-programming table `Tree[i, j]` of Equation (2) (`main.tex:135–138`). -/
def obstDPAux (p q : ℕ → β) : ℕ → ℕ → ℕ → β
  | 0, i, _ => q i
  | f + 1, i, j =>
    if h : i < j then
      (Ico i j).inf' (nonempty_Ico.2 h) fun k ↦
        obstDPAux p q f i k + obstDPAux p q f (k + 1) j + obstWeight p q i j
    else q i

/-- The optimal expected search cost `Tree[i, j]` of Equation (2) (`main.tex:135–138`):
`Tree[i, i] = q i` and `Tree[i, j] = min_{i ≤ k < j} (Tree[i, k] + Tree[k + 1, j] + w(i, j))`
for `i < j`. -/
def obstDP (p q : ℕ → β) (i j : ℕ) : β :=
  obstDPAux p q (j - i) i j

/-- Base case of Equation (2): `Tree[i, i] = q i`. -/
@[simp]
theorem obstDP_self (p q : ℕ → β) (i : ℕ) : obstDP p q i i = q i := by
  simp [obstDP, obstDPAux]

omit [LinearOrder β] in
private theorem sum_Icc_split (q : ℕ → β) {i k j : ℕ} (hik : i ≤ k) (hkj : k < j) :
    ∑ g ∈ Icc i k, q g + ∑ g ∈ Icc (k + 1) j, q g = ∑ g ∈ Icc i j, q g := by
  rw [← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc, ← Ico_add_one_right_eq_Icc,
    sum_Ico_consecutive q (by omega) (by omega)]

private theorem obstDPAux_eq_optCostAux_add [IsOrderedAddMonoid β] (p q : ℕ → β) :
    ∀ f i j, j - i ≤ f → i ≤ j →
      obstDPAux p q f i j = optCostAux (obstWeight p q) f i j + ∑ g ∈ Icc i j, q g
  | 0, i, j, hf, hij => by
    obtain rfl : i = j := by omega
    simp [obstDPAux, optCostAux]
  | f + 1, i, j, hf, hij => by
    simp only [obstDPAux, optCostAux]
    split_ifs with h
    · have hIco : (Ico i j).inf' (nonempty_Ico.2 h)
          (fun k ↦ obstDPAux p q f i k + obstDPAux p q f (k + 1) j + obstWeight p q i j) =
          (Ico i j).inf' (nonempty_Ico.2 h)
            (fun k ↦ optCostAux (obstWeight p q) f i k + optCostAux (obstWeight p q) f (k + 1) j +
              (obstWeight p q i j + ∑ g ∈ Icc i j, q g)) := by
        refine inf'_congr _ rfl fun k hk ↦ ?_
        rw [mem_Ico] at hk
        rw [obstDPAux_eq_optCostAux_add p q f i k (by omega) hk.1,
          obstDPAux_eq_optCostAux_add p q f (k + 1) j (by omega) hk.2,
          ← sum_Icc_split q hk.1 hk.2]
        abel
      rw [hIco]
      have hconst : (Ico i j).inf' (nonempty_Ico.2 h)
          (fun k ↦ optCostAux (obstWeight p q) f i k + optCostAux (obstWeight p q) f (k + 1) j +
            (obstWeight p q i j + ∑ g ∈ Icc i j, q g)) =
          (Ico i j).inf' (nonempty_Ico.2 h)
            (fun k ↦ optCostAux (obstWeight p q) f i k + optCostAux (obstWeight p q) f (k + 1) j) +
            (obstWeight p q i j + ∑ g ∈ Icc i j, q g) := by
        apply le_antisymm
        · obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_inf' (nonempty_Ico.2 h)
            (fun k ↦ optCostAux (obstWeight p q) f i k + optCostAux (obstWeight p q) f (k + 1) j)
          rw [hkeq]
          exact inf'_le _ hk
        · refine le_inf' _ _ fun k hk ↦ ?_
          exact add_le_add_left (inf'_le _ hk) _
      rw [hconst]
      have hbij : (Ico i j).inf' (nonempty_Ico.2 h)
          (fun k ↦ optCostAux (obstWeight p q) f i k + optCostAux (obstWeight p q) f (k + 1) j) =
          (Ioc i j).inf' (nonempty_Ioc.2 h)
            (fun k ↦ optCostAux (obstWeight p q) f i (k - 1) + optCostAux (obstWeight p q) f k j) :=
        le_antisymm
          (le_inf' _ _ fun k hk ↦ by
            rw [mem_Ioc] at hk
            have hk' : k - 1 ∈ Ico i j := mem_Ico.2 ⟨by omega, by omega⟩
            have hle := inf'_le
              (fun k ↦ optCostAux (obstWeight p q) f i k + optCostAux (obstWeight p q) f (k + 1) j)
              hk'
            rwa [Nat.sub_add_cancel (by omega)] at hle)
          (le_inf' _ _ fun k hk ↦ by
            rw [mem_Ico] at hk
            have hk' : k + 1 ∈ Ioc i j := mem_Ioc.2 ⟨by omega, hk.2⟩
            have hle := inf'_le
              (fun k ↦ optCostAux (obstWeight p q) f i (k - 1) + optCostAux (obstWeight p q) f k j)
              hk'
            rwa [Nat.add_sub_cancel] at hle)
      rw [hbij]
      abel
    · obtain rfl : i = j := by omega
      simp

/-- Equation (2) equals `Cslib.Algorithms.Lean.OptimalBST.optCost` plus `∑ g ∈ Icc i j, q g`. -/
theorem obstDP_eq_optCost_add [IsOrderedAddMonoid β] (p q : ℕ → β) {i j : ℕ} (hij : i ≤ j) :
    obstDP p q i j = optCost (obstWeight p q) i j + ∑ g ∈ Icc i j, q g :=
  obstDPAux_eq_optCostAux_add p q (j - i) i j le_rfl hij

/-- The recurrence of Equation (2) (`main.tex:137`) holds for all `i < j`. -/
theorem obstDP_eq_inf [IsOrderedAddMonoid β] (p q : ℕ → β) {i j : ℕ} (hij : i < j) :
    obstDP p q i j = (Ico i j).inf' (nonempty_Ico.2 hij) fun k ↦
      obstDP p q i k + obstDP p q (k + 1) j + obstWeight p q i j := by
  have hstep : obstDPAux p q (j - i) i j = obstDPAux p q ((j - i - 1) + 1) i j := by
    congr 1; omega
  rw [obstDP, hstep, obstDPAux, dite_eq_left hij]
  refine inf'_congr _ rfl fun k hk ↦ ?_
  rw [mem_Ico] at hk
  rw [obstDPAux_eq_optCostAux_add p q (j - i - 1) i k (by omega) hk.1,
    obstDPAux_eq_optCostAux_add p q (j - i - 1) (k + 1) j (by omega) hk.2,
    optCostAux_eq_optCost (obstWeight p q) (by omega),
    optCostAux_eq_optCost (obstWeight p q) (by omega),
    ← obstDP_eq_optCost_add p q hk.1, ← obstDP_eq_optCost_add p q hk.2]

/-- Upper bound for every split index `k` with `i ≤ k < j`:
`Tree[i, j] ≤ Tree[i, k] + Tree[k + 1, j] + w(i, j)`. -/
theorem obstDP_le_split [IsOrderedAddMonoid β] (p q : ℕ → β) {i k j : ℕ}
    (hik : i ≤ k) (hkj : k < j) :
    obstDP p q i j ≤ obstDP p q i k + obstDP p q (k + 1) j + obstWeight p q i j := by
  rw [obstDP_eq_inf p q (lt_of_le_of_lt hik hkj)]
  exact inf'_le _ (mem_Ico.2 ⟨hik, hkj⟩)

/-- Exact attainment of the recurrence at `k = optRoot (obstWeight p q) i j - 1`. -/
theorem obstDP_eq_optSplit [IsOrderedAddMonoid β] (p q : ℕ → β) {i j : ℕ} (hij : i < j) :
    obstDP p q i j =
      obstDP p q i (optRoot (obstWeight p q) i j - 1) +
        obstDP p q (optRoot (obstWeight p q) i j) j + obstWeight p q i j := by
  have hmem := mem_Ioc.1 (optRoot_mem (obstWeight p q) hij)
  have hsub : optRoot (obstWeight p q) i j - 1 + 1 = optRoot (obstWeight p q) i j := by omega
  rw [obstDP_eq_optCost_add p q hij.le,
    obstDP_eq_optCost_add p q (by omega : i ≤ optRoot (obstWeight p q) i j - 1),
    obstDP_eq_optCost_add p q hmem.2,
    optCost_eq_optRoot (obstWeight p q) hij, splitCost,
    ← sum_Icc_split q (by omega : i ≤ optRoot (obstWeight p q) i j - 1) (by omega), hsub]
  abel

/-- **Optimality of Equation (2)**: `obstDP p q i j` is the least overall search cost
`obstCost p q i j t` over all binary search trees `t` on keys `i + 1, …, j`, attained by
`optTree (obstWeight p q) i j`. -/
theorem isLeast_obstDP [IsOrderedAddMonoid β] (p q : ℕ → β) {i j : ℕ} (hij : i ≤ j) :
    IsLeast {c | ∃ t, IsBST i j t ∧ obstCost p q i j t = c} (obstDP p q i j) := by
  refine ⟨⟨optTree (obstWeight p q) i j, isBST_optTree (obstWeight p q) hij, ?_⟩, ?_⟩
  · rw [obstCost_eq_treeCost_add p q (isBST_optTree (obstWeight p q) hij),
      treeCost_optTree (obstWeight p q) hij, obstDP_eq_optCost_add p q hij]
  · rintro _ ⟨t, ht, rfl⟩
    rw [obstCost_eq_treeCost_add p q ht, obstDP_eq_optCost_add p q hij]
    exact add_le_add_left (optCost_le_treeCost (obstWeight p q) ht) _

end Recurrence

/-! ### Sequential algorithms (Algorithms 1 & 2, recalled from `CslibFrontier`) -/

/-- Godbole's `O(n³)` sequential DP algorithm (Algorithm 1, `main.tex:143–163`), recalled from
`Cslib.Algorithms.Lean.OptimalBST.plainBST`. -/
abbrev godboleAlgorithm {β : Type*} [AddCommMonoid β] [LinearOrder β]
    (p q : ℕ → β) (n : ℕ) : Solution β :=
  plainBST (obstWeight p q) n

/-- Knuth's `O(n²)` sequential DP algorithm (Algorithm 2, `main.tex:181–201`), recalled from
`Cslib.Algorithms.Lean.OptimalBST.knuthBST`. -/
abbrev knuthAlgorithm {β : Type*} [AddCommMonoid β] [LinearOrder β]
    (p q : ℕ → β) (n : ℕ) : Solution β :=
  knuthBST (obstWeight p q) n

/-- Optimality of Godbole's sequential algorithm (`main.tex:140`). -/
theorem godbole_optimality {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (p q : ℕ → β) (n : ℕ) :
    (godboleAlgorithm p q n).IsOptimal (obstWeight p q) n :=
  isOptimal_plainBST (obstWeight p q) n

/-- Knuth's monotonicity property `Cut[i, j - 1] ≤ Cut[i, j] ≤ Cut[i + 1, j]` (`main.tex:178`),
recalled from `Cslib.Algorithms.Lean.OptimalBST.optRoot_mono`. -/
theorem knuth_monotonicity {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] {p q : ℕ → β} (hp : ∀ k, 0 ≤ p k) (hq : ∀ g, 0 ≤ q g)
    {i j : ℕ} (hij : i + 1 < j) :
    optRoot (obstWeight p q) i (j - 1) ≤ optRoot (obstWeight p q) i j ∧
      optRoot (obstWeight p q) i j ≤ optRoot (obstWeight p q) (i + 1) j :=
  optRoot_mono (quadrangleIneq_knuthWeight p q) (monotoneOnIntervals_knuthWeight hp hq) hij

/-- Optimality of Knuth's sequential algorithm (`main.tex:178`). -/
theorem knuth_optimality {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] {p q : ℕ → β} (hp : ∀ k, 0 ≤ p k) (hq : ∀ g, 0 ≤ q g) (n : ℕ) :
    (knuthAlgorithm p q n).IsOptimal (obstWeight p q) n :=
  knuthBST_knuthWeight hp hq n

/-- Knuth's telescoping bound along diagonal `d + 1` (`≤ 2n` candidate roots per diagonal, yielding
`O(n²)` total sequential time, `main.tex:178`). -/
theorem knuth_window_sum_le {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] {p q : ℕ → β} (hp : ∀ k, 0 ≤ p k) (hq : ∀ g, 0 ≤ q g)
    {n d : ℕ} {T : Table β} (hT : Agrees (obstWeight p q) n d T) :
    ∑ i ∈ range (n + 1 - (d + 1)),
      ((Window.knuth : Window β).hi T i (i + (d + 1)) -
        (Window.knuth : Window β).lo T i (i + (d + 1)) + 1) ≤ 2 * n :=
  sum_knuth_window_le (quadrangleIneq_knuthWeight p q)
    (monotoneOnIntervals_knuthWeight hp hq) hT

/-- Word-RAM `O(n²)` running-time bound for Knuth's sequential algorithm (`main.tex:70, 178`),
recalled from `Cslib.Algorithms.WordRAM.OptimalBST.executes_knuthBST`. -/
theorem knuth_wordRAM_quadratic
    (I : Cslib.Algorithms.WordRAM.OptimalBST.OptimalBSTInstance)
    (hkv : I.IsKnuthValid) (w : ℕ) (hw : I.FitsWidth w) :
    ∃ n, Cslib.WordRAM.Executes w Cslib.Algorithms.WordRAM.OptimalBST.knuthBSTProgram
        (.init I.encode) (knuthBST I.weightFn I.numKeys).cost n ∧
      n ≤ 58 * (I.numKeys + 1) ^ 2 :=
  Cslib.Algorithms.WordRAM.OptimalBST.executes_knuthBST hkv.1 hkv.2 hw

/-! ### Section 2 motivating example (`main.tex:108–125`) -/

/-- Access frequencies `⟨3, 1, 7⟩` for the three sorted keys `⟨a, b, c⟩` (`main.tex:108`). -/
def section2ExampleP : ℕ → ℕ
  | 1 => 3
  | 2 => 1
  | 3 => 7
  | _ => 0

/-- The five binary search trees on keys `1, 2, 3` from Figure 2 (`main.tex:110–116`), ordered to
match items 1–5 of the paper. -/
def section2Tree1 : BinaryTree ℕ := .node 1 .nil (.node 3 (.node 2 .nil .nil) .nil)

/-- Second binary search tree in Figure 2 (`main.tex:112`). -/
def section2Tree2 : BinaryTree ℕ := .node 1 .nil (.node 2 .nil (.node 3 .nil .nil))

/-- Third (balanced) binary search tree in Figure 2 (`main.tex:113`). -/
def section2Tree3 : BinaryTree ℕ := .node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)

/-- Fourth binary search tree in Figure 2 (`main.tex:114`). -/
def section2Tree4 : BinaryTree ℕ := .node 3 (.node 2 (.node 1 .nil .nil) .nil) .nil

/-- Fifth (optimal) binary search tree in Figure 2 (`main.tex:115`). -/
def section2Tree5 : BinaryTree ℕ := .node 3 (.node 1 .nil (.node 2 .nil .nil)) .nil

/-- Verification of the five search costs `(20, 26, 21, 18, 16)` and optimal cost `16` for the
Section 2 example (`main.tex:110–125`). -/
theorem section2_example_costs :
    obstCost section2ExampleP (fun _ ↦ 0) 0 3 section2Tree1 = 20 ∧
      obstCost section2ExampleP (fun _ ↦ 0) 0 3 section2Tree2 = 26 ∧
      obstCost section2ExampleP (fun _ ↦ 0) 0 3 section2Tree3 = 21 ∧
      obstCost section2ExampleP (fun _ ↦ 0) 0 3 section2Tree4 = 18 ∧
      obstCost section2ExampleP (fun _ ↦ 0) 0 3 section2Tree5 = 16 ∧
      obstDP section2ExampleP (fun _ ↦ 0) 0 3 = 16 := by
  decide

end Papers.arxiv_2207_06083
