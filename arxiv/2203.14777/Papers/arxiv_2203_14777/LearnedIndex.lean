module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Amato, Giosue' Lo Bosco, Raffaele
   Giancarlo, "On the Suitability of Neural Networks as Building Blocks for The Design of
   Efficient Learned Indexes", arXiv:2203.14777, https://arxiv.org/abs/2203.14777. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.DataStructure.OrderedSet.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Atomic Learned Indexes, Binary Search, and Reduction Factor (Sections 1.2, 2, 3.3, 4.2)

This module formalizes the Predecessor Search Problem, Atomic Learned Index search intervals,
Branchy Binary Search (**BBS**) and Branch-Free Binary Search (**BFS**), and the empirical
Reduction Factor (**RF**) from Sections 1.2, 2, 3.3, and 4.2 of Amato, Lo Bosco, and Giancarlo
(`arXiv:2203.14777`), reusing `CslibFrontier.Algorithms.Lean.Query.BinarySearch` and
`CslibFrontier.DataStructure.OrderedSet.Basic`, proved unconditionally under standard Lean axioms.

## Main definitions

* `IsPredecessor`: Predecessor Search Problem specification `A[j] ≤ x < A[j + 1]` (`main.tex:76,
  159`).
* `searchInterval` and `intervalLength`: clamped search range `[pred - ε, min n (pred + ε + 1))`
  induced by an atomic CDF predictor (`main.tex:184`).
* `branchyPredSearch`: Branchy Binary Search (**BBS**, `main.tex:343`) built on
  `Cslib.Algorithms.Lean.lowerBound`.
* `branchFreePredSearch`: Branch-Free Binary Search (**BFS**, `main.tex:342-343`) with no early
  exit test inside the search loop.
* `atomicIndexBBS` and `atomicIndexBFS`: Atomic Learned Indexes pairing an atomic predictor with
  **BBS** or **BFS** (`main.tex:164, 347`).
* `queryReductionFactor` and `empiricalReductionFactor`: empirical Reduction Factor (**RF**,
  Section 3.3, `main.tex:280`).

## Main results

* `isPredecessor_iff_greatest`: equivalence between `IsPredecessor` on a strictly sorted table and
  `Cslib.DataStructure.OrderedSet.greatest` on the filtered key set.
* `branchyPredSearch_correct`, `branchyPredSearch_query_count`, `branchFreePredSearch_correct`,
  and `branchFreePredSearch_eq_branchyPredSearch`: correctness, logarithmic query-cost bound via
  `Cslib.Query.countQueries_lowerBoundQ_le`, and exact equivalence of **BBS** and **BFS**.
* `atomicIndex_exact_lookup`, `atomicIndex_predecessor_of_cdfError`, and
  `atomicIndex_predecessor_of_monotone_tableError`: correctness of Atomic Learned Indexes for exact
  table lookups, CDF-bounded queries, and monotone table-bounded predictors (plus the sharp 2-key
  boundary witness `tableError_off_by_one_witness`).
* `empiricalReductionFactor_mem_Icc`, `empiricalReductionFactor_antitone_error`, and
  `empiricalReductionFactor_ge_of_error`: range bounds, error monotonicity, and worst-case lower
  bound for **RF**.
-/

public section

namespace Papers.arxiv_2203_14777

open scoped BigOperators

/-- Predecessor Search Problem specification (`main.tex:76, 159`): index `j` satisfies
`A[j] ≤ x` and, if `j + 1 < n`, `x < A[j + 1]`. -/
def IsPredecessor {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U) (x : U) (j : Fin n) : Prop :=
  A j ≤ x ∧ ∀ h : j.1 + 1 < n, x < A ⟨j.1 + 1, h⟩

/-- On a strictly increasing table, every table entry `A[i]` is its own predecessor. -/
theorem isPredecessor_self_of_strictMono {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : StrictMono A) (i : Fin n) : IsPredecessor A (A i) i :=
  ⟨le_rfl, fun h ↦ hA (show i < ⟨i.1 + 1, h⟩ by simp [Fin.lt_def])⟩

/-- On a monotone table, predecessor indices are unique if `A` is strictly increasing. -/
theorem isPredecessor_unique_of_strictMono {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : StrictMono A) {x : U} {j₁ j₂ : Fin n} (h₁ : IsPredecessor A x j₁)
    (h₂ : IsPredecessor A x j₂) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt' : j₁.1 + 1 ≤ j₂.1 := hlt
    have hsucc : j₁.1 + 1 < n := lt_of_le_of_lt hlt' j₂.2
    have h1 : x < A ⟨j₁.1 + 1, hsucc⟩ := h₁.2 hsucc
    have h2 : A ⟨j₁.1 + 1, hsucc⟩ ≤ A j₂ := hA.monotone (show (⟨j₁.1 + 1, hsucc⟩ : Fin n) ≤ j₂ from
      hlt')
    exact absurd (lt_of_lt_of_le h1 (le_trans h2 h₂.1)) (lt_irrefl x)
  · have hgt' : j₂.1 + 1 ≤ j₁.1 := hgt
    have hsucc : j₂.1 + 1 < n := lt_of_le_of_lt hgt' j₁.2
    have h1 : x < A ⟨j₂.1 + 1, hsucc⟩ := h₂.2 hsucc
    have h2 : A ⟨j₂.1 + 1, hsucc⟩ ≤ A j₁ := hA.monotone (show (⟨j₂.1 + 1, hsucc⟩ : Fin n) ≤ j₁ from
      hgt')
    exact absurd (lt_of_lt_of_le h1 (le_trans h2 h₁.1)) (lt_irrefl x)

/-- On any nonempty table, every query `x ≥ A[0]` admits a predecessor index. -/
theorem exists_isPredecessor {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U)
    (hn : 0 < n) {x : U} (hx : A ⟨0, hn⟩ ≤ x) :
    ∃ j : Fin n, IsPredecessor A x j := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i ↦ A i ≤ x
  have hs : s.Nonempty := ⟨⟨0, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  let j : Fin n := s.max' hs
  have hj_mem : j ∈ s := Finset.max'_mem s hs
  refine ⟨j, (Finset.mem_filter.mp hj_mem).2, fun hsucc ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hmem' : (⟨j.1 + 1, hsucc⟩ : Fin n) ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  have hle_max : (⟨j.1 + 1, hsucc⟩ : Fin n) ≤ j := Finset.le_max' s _ hmem'
  have : j.1 + 1 ≤ j.1 := hle_max
  omega

/-- Bridge to `CslibFrontier.DataStructure.OrderedSet`: on a strictly increasing table `A`,
`IsPredecessor A x j` holds if and only if `A j` is `Cslib.DataStructure.OrderedSet.greatest` of
the table keys `≤ x`. -/
theorem isPredecessor_iff_greatest {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : StrictMono A) (x : U) (j : Fin n) :
    IsPredecessor A x j ↔
      Cslib.DataStructure.OrderedSet.greatest
        ((Finset.univ.image A).filter (· ≤ x)) = some (A j) := by
  classical
  rw [Cslib.DataStructure.OrderedSet.greatest_eq_iff]
  unfold Cslib.DataStructure.OrderedSet.GreatestResult
  constructor
  · intro ⟨hjle, hjgt⟩
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ j), hjle⟩, ?_⟩
    intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hb_img, hbx⟩
    rcases Finset.mem_image.mp hb_img with ⟨k, _, rfl⟩
    by_contra hlt
    push Not at hlt
    have hjk : j < k := hA.lt_iff_lt.mp hlt
    have hsucc : j.1 + 1 < n := lt_of_le_of_lt hjk k.2
    have h1 : x < A ⟨j.1 + 1, hsucc⟩ := hjgt hsucc
    have h2 : A ⟨j.1 + 1, hsucc⟩ ≤ A k := hA.monotone (show (⟨j.1 + 1, hsucc⟩ : Fin n) ≤ k from hjk)
    exact absurd (lt_of_lt_of_le h1 (le_trans h2 hbx)) (lt_irrefl x)
  · intro ⟨hmem, hmax⟩
    refine ⟨(Finset.mem_filter.mp hmem).2, fun hsucc ↦ ?_⟩
    by_contra hle
    push Not at hle
    have hmem' : A ⟨j.1 + 1, hsucc⟩ ∈ (Finset.univ.image A).filter (· ≤ x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem A (Finset.mem_univ _), hle⟩
    have hle' := hmax _ hmem'
    have hlt : A j < A ⟨j.1 + 1, hsucc⟩ := hA (show j < ⟨j.1 + 1, hsucc⟩ by simp [Fin.lt_def])
    exact absurd (lt_of_lt_of_le hlt hle') (lt_irrefl _)

/-- Clamped half-open search interval `[pred - ε, min n (pred + ε + 1))` corresponding to the
predicted interval `I = [F(x) - ε, F(x) + ε]` (`main.tex:184`). -/
def searchInterval (n pred ε : ℕ) : ℕ × ℕ :=
  (pred - ε, min n (pred + ε + 1))

/-- Number of table entries in `searchInterval n pred ε`. -/
def intervalLength (n pred ε : ℕ) : ℕ :=
  (searchInterval n pred ε).2 - (searchInterval n pred ε).1

/-- The clamped search interval length never exceeds the table size `n`. -/
theorem intervalLength_le_n (n pred ε : ℕ) : intervalLength n pred ε ≤ n := by
  unfold intervalLength searchInterval
  omega

/-- The clamped search interval contains at most `2 * ε + 1` indices. -/
theorem intervalLength_le_two_mul_add_one (n pred ε : ℕ) :
    intervalLength n pred ε ≤ 2 * ε + 1 := by
  unfold intervalLength searchInterval
  omega

/-- Increasing the error bound `ε` never shrinks the search interval (`main.tex:280`). -/
@[gcongr]
theorem intervalLength_mono_error (n pred : ℕ) {ε₁ ε₂ : ℕ} (h : ε₁ ≤ ε₂) :
    intervalLength n pred ε₁ ≤ intervalLength n pred ε₂ := by
  unfold intervalLength searchInterval
  omega

/-- If an index `i < n` lies within distance `ε` of `pred`, then `i` lies inside
`searchInterval n pred ε`. -/
theorem mem_searchInterval_of_natAbs_le {n pred ε i : ℕ} (hi : i < n)
    (herr : Int.natAbs ((pred : ℤ) - (i : ℤ)) ≤ ε) :
    (searchInterval n pred ε).1 ≤ i ∧ i < (searchInterval n pred ε).2 := by
  unfold searchInterval
  omega

/-- Boolean monotonicity test `A[m] ≤ x` (returning `false` out of bounds) used to drive binary
search on `[lo, hi)`. -/
def predTest {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U) (x : U) (m : ℕ) : Bool :=
  if hm : m < n then decide (A ⟨m, hm⟩ ≤ x) else false

/-- Branchy Binary Search (**BBS**, `main.tex:343`) on `[lo, hi)` implemented via
`Cslib.Algorithms.Lean.lowerBound`. -/
def branchyPredSearch {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U) (x : U)
    (lo hi : ℕ) : ℕ :=
  Cslib.Algorithms.Lean.lowerBound (predTest A x) lo hi - 1

/-- Correctness of Branchy Binary Search (**BBS**) on any valid interval containing the predecessor
index (`main.tex:164, 343`). -/
theorem branchyPredSearch_correct {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : Monotone A) {x : U} {j : Fin n} (hj : IsPredecessor A x j) {lo hi : ℕ}
    (hlo : lo ≤ j.1) (hhi : j.1 < hi) (hn : hi ≤ n) :
    branchyPredSearch A x lo hi = j.1 := by
  have hmono : ∀ m m', lo ≤ m → m ≤ m' → m' < hi → predTest A x m' = true →
      predTest A x m = true := by
    intro m m' _ hmm' hm' ht'
    have hm'n : m' < n := lt_of_lt_of_le hm' hn
    have hmn : m < n := lt_of_le_of_lt hmm' hm'n
    simp only [predTest, hm'n, hmn, ↓reduceDIte, decide_eq_true_eq] at ht' ⊢
    exact le_trans (hA (show (⟨m, hmn⟩ : Fin n) ≤ ⟨m', hm'n⟩ from hmm')) ht'
  obtain ⟨h1, h2, htrue, hfalse⟩ := Cslib.Algorithms.Lean.lowerBound_spec (predTest A x) hmono
  set k := Cslib.Algorithms.Lean.lowerBound (predTest A x) lo hi
  have hj_true : predTest A x j.1 = true := by
    simp only [predTest, j.2, ↓reduceDIte, decide_eq_true_eq]
    exact hj.1
  have hjk : j.1 < k := by
    by_contra hle
    push Not at hle
    have hkf := hfalse j.1 hle hhi
    rw [hj_true] at hkf
    exact Bool.noConfusion hkf
  have hkj : k ≤ j.1 + 1 := by
    by_contra hgt
    push Not at hgt
    have hsucc_lt_k : j.1 + 1 < k := by omega
    have hsucc_lt_hi : j.1 + 1 < hi := by omega
    have hsucc_lt_n : j.1 + 1 < n := lt_of_lt_of_le hsucc_lt_hi hn
    have hst := htrue (j.1 + 1) (by omega) hsucc_lt_k
    simp only [predTest, hsucc_lt_n, ↓reduceDIte, decide_eq_true_eq] at hst
    exact absurd (lt_of_lt_of_le (hj.2 hsucc_lt_n) hst) (lt_irrefl _)
  have hk_eq : k = j.1 + 1 := by omega
  unfold branchyPredSearch
  omega

/-- Logarithmic query-complexity bound for Branchy Binary Search (**BBS**) on `[lo, hi)` using
`Cslib.Query.lowerBoundQ` and `Cslib.Query.countQueries_lowerBoundQ_le`. -/
theorem branchyPredSearch_query_count {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U)
    (x : U) (lo hi : ℕ) :
    (Cslib.Query.lowerBoundQ lo hi).eval (Cslib.Query.ProbeQuery.oracleOf (predTest A x)) - 1 =
        branchyPredSearch A x lo hi ∧
      (Cslib.Query.lowerBoundQ lo hi).countQueries
          (Cslib.Query.ProbeQuery.oracleOf (predTest A x)) ≤ Nat.log 2 (hi - lo) + 1 := by
  refine ⟨?_, Cslib.Query.countQueries_lowerBoundQ_le _ lo hi⟩
  rw [Cslib.Query.eval_lowerBoundQ]
  rfl

/-- Core branch-free halving loop of Uniform / Branch-Free Binary Search (**BFS**, Khuong–Morin
2017, `main.tex:342-343`): halves the remaining length `len` unconditionally with no early exit
inside the loop. -/
def branchFreeLoop {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U) (x : U)
    (base len : ℕ) : ℕ :=
  if _ : 1 < len then
    let half := len / 2
    let nextBase := if predTest A x (base + half) then base + half else base
    branchFreeLoop A x nextBase (len - half)
  else
    base
termination_by len
decreasing_by omega

/-- Branch-Free Binary Search (**BFS**, `main.tex:343`) on the half-open interval `[lo, hi)`. -/
def branchFreePredSearch {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U) (x : U)
    (lo hi : ℕ) : ℕ :=
  branchFreeLoop A x lo (hi - lo)

private theorem branchFreeLoop_correct {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : Monotone A) {x : U} {j : Fin n} (hj : IsPredecessor A x j) :
    ∀ len base, base ≤ j.1 → j.1 < base + len → base + len ≤ n →
      branchFreeLoop A x base len = j.1 := by
  intro len
  induction len using Nat.strong_induction_on with
  | ind len ih =>
    intro base hbase hjlt hlen
    rw [branchFreeLoop]
    split_ifs with h1
    · dsimp only
      set half := len / 2
      have hhalf_pos : 0 < half := by omega
      have hrem_lt : len - half < len := by omega
      have hmid_lt_n : base + half < n := by omega
      split_ifs with htest
      · simp only [predTest, hmid_lt_n, ↓reduceDIte, decide_eq_true_eq] at htest
        have hmid_le_j : base + half ≤ j.1 := by
          by_contra hgt
          push Not at hgt
          have hsucc_lt_n : j.1 + 1 < n := lt_of_le_of_lt (show j.1 + 1 ≤ base + half by omega)
            hmid_lt_n
          have h1' : x < A ⟨j.1 + 1, hsucc_lt_n⟩ := hj.2 hsucc_lt_n
          have h2' : A ⟨j.1 + 1, hsucc_lt_n⟩ ≤ A ⟨base + half, hmid_lt_n⟩ :=
            hA (show (⟨j.1 + 1, hsucc_lt_n⟩ : Fin n) ≤ ⟨base + half, hmid_lt_n⟩ by
              change j.1 + 1 ≤ base + half; omega)
          exact absurd (lt_of_lt_of_le h1' (le_trans h2' htest)) (lt_irrefl _)
        exact ih (len - half) hrem_lt (base + half) hmid_le_j (by omega) (by omega)
      · simp only [predTest, hmid_lt_n, ↓reduceDIte, decide_eq_true_eq, not_le] at htest
        have hj_lt_mid : j.1 < base + half := by
          by_contra hge
          push Not at hge
          have hle' : A ⟨base + half, hmid_lt_n⟩ ≤ A j :=
            hA (show (⟨base + half, hmid_lt_n⟩ : Fin n) ≤ j from hge)
          exact absurd (lt_of_lt_of_le htest (le_trans hle' hj.1)) (lt_irrefl _)
        exact ih (len - half) hrem_lt base hbase (by omega) (by omega)
    · omega

/-- Correctness of Branch-Free Binary Search (**BFS**) on any valid interval containing the
predecessor index (`main.tex:342-343`). -/
theorem branchFreePredSearch_correct {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : Monotone A) {x : U} {j : Fin n} (hj : IsPredecessor A x j) {lo hi : ℕ}
    (hlo : lo ≤ j.1) (hhi : j.1 < hi) (hn : hi ≤ n) :
    branchFreePredSearch A x lo hi = j.1 := by
  unfold branchFreePredSearch
  exact branchFreeLoop_correct hA hj (hi - lo) lo hlo (by omega) (by omega)

/-- Exact functional equivalence between Branch-Free Binary Search (**BFS**) and Branchy Binary
Search (**BBS**) on every monotone table and valid search interval (`main.tex:342-343`). -/
theorem branchFreePredSearch_eq_branchyPredSearch {n : ℕ} {U : Type*} [LinearOrder U]
    {A : Fin n → U} (hA : Monotone A) {x : U} {j : Fin n} (hj : IsPredecessor A x j)
    {lo hi : ℕ} (hlo : lo ≤ j.1) (hhi : j.1 < hi) (hn : hi ≤ n) :
    branchFreePredSearch A x lo hi = branchyPredSearch A x lo hi := by
  rw [branchFreePredSearch_correct hA hj hlo hhi hn, branchyPredSearch_correct hA hj hlo hhi hn]

/-- Atomic Learned Index using Branchy Binary Search (**BBS**) for the final search stage
(`main.tex:164, 347`). -/
def atomicIndexBBS {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U) (pred : U → ℕ)
    (ε : ℕ) (x : U) : ℕ :=
  let iv := searchInterval n (pred x) ε
  branchyPredSearch A x iv.1 iv.2

/-- Atomic Learned Index using Branch-Free Binary Search (**BFS**) for the final search stage
(`main.tex:164, 347`). -/
def atomicIndexBFS {n : ℕ} {U : Type*} [LinearOrder U] (A : Fin n → U) (pred : U → ℕ)
    (ε : ℕ) (x : U) : ℕ :=
  let iv := searchInterval n (pred x) ε
  branchFreePredSearch A x iv.1 iv.2

/-- Exact lookup correctness for Atomic Learned Indexes (`main.tex:76, 184`): if `A` is strictly
increasing and `pred` has error at most `ε` on every key in `A`, both `atomicIndexBBS` and
`atomicIndexBFS` recover the exact rank `i` for every key `A[i]` in the table. -/
theorem atomicIndex_exact_lookup {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : StrictMono A) {pred : U → ℕ} {ε : ℕ}
    (herr : ∀ i : Fin n, Int.natAbs ((pred (A i) : ℤ) - (i.1 : ℤ)) ≤ ε) (i : Fin n) :
    atomicIndexBBS A pred ε (A i) = i.1 ∧ atomicIndexBFS A pred ε (A i) = i.1 := by
  have hmem := mem_searchInterval_of_natAbs_le i.2 (herr i)
  have hhi : (searchInterval n (pred (A i)) ε).2 ≤ n := by
    unfold searchInterval
    exact Nat.min_le_left _ _
  have hj := isPredecessor_self_of_strictMono hA i
  exact ⟨branchyPredSearch_correct hA.monotone hj hmem.1 hmem.2 hhi,
    branchFreePredSearch_correct hA.monotone hj hmem.1 hmem.2 hhi⟩

/-- Predecessor correctness and query complexity when `pred` approximates the predecessor rank `j`
within `ε` (`main.tex:159, 184`). -/
theorem atomicIndex_predecessor_of_cdfError {n : ℕ} {U : Type*} [LinearOrder U] {A : Fin n → U}
    (hA : Monotone A) {pred : U → ℕ} {ε : ℕ} {x : U} {j : Fin n} (hj : IsPredecessor A x j)
    (herr : Int.natAbs ((pred x : ℤ) - (j.1 : ℤ)) ≤ ε) :
    atomicIndexBBS A pred ε x = j.1 ∧
      atomicIndexBFS A pred ε x = j.1 ∧
      (Cslib.Query.lowerBoundQ (searchInterval n (pred x) ε).1
          (searchInterval n (pred x) ε).2).countQueries
        (Cslib.Query.ProbeQuery.oracleOf (predTest A x)) ≤ Nat.log 2 (2 * ε + 1) + 1 := by
  have hmem := mem_searchInterval_of_natAbs_le j.2 herr
  have hhi : (searchInterval n (pred x) ε).2 ≤ n := by
    unfold searchInterval
    exact Nat.min_le_left _ _
  have hq := (branchyPredSearch_query_count A x (searchInterval n (pred x) ε).1
    (searchInterval n (pred x) ε).2).2
  have hlog : Nat.log 2 ((searchInterval n (pred x) ε).2 - (searchInterval n (pred x) ε).1) ≤
      Nat.log 2 (2 * ε + 1) :=
    Nat.log_mono_right (intervalLength_le_two_mul_add_one n (pred x) ε)
  exact ⟨branchyPredSearch_correct hA hj hmem.1 hmem.2 hhi,
    branchFreePredSearch_correct hA hj hmem.1 hmem.2 hhi,
    le_trans hq (Nat.add_le_add_right hlog 1)⟩

/-- For a monotone predictor `pred` whose error on table keys is at most `ε`, any predecessor query
`x ≥ A[0]` with `x ≤ A[n - 1]` has true predecessor index `j` within `ε + 1` of `pred x` (the `+ 1`
arises when `A[j] < x < A[j + 1]`). -/
theorem atomicIndex_predecessor_of_monotone_tableError {n : ℕ} {U : Type*} [LinearOrder U]
    {A : Fin n → U} (hA : StrictMono A) {pred : U → ℕ} (hpred : Monotone pred) {ε : ℕ}
    (herr : ∀ i : Fin n, Int.natAbs ((pred (A i) : ℤ) - (i.1 : ℤ)) ≤ ε)
    {x : U} {j : Fin n} (hj : IsPredecessor A x j)
    (hx_le : x ≤ A ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt j.2) Nat.zero_lt_one⟩) :
    atomicIndexBBS A pred (ε + 1) x = j.1 ∧ atomicIndexBFS A pred (ε + 1) x = j.1 := by
  have hlow : (j.1 : ℤ) - (ε : ℤ) ≤ (pred x : ℤ) := by
    have h1 : pred (A j) ≤ pred x := hpred hj.1
    have h2 := herr j
    omega
  have hhigh : (pred x : ℤ) ≤ (j.1 : ℤ) + (ε + 1 : ℤ) := by
    by_cases hsucc : j.1 + 1 < n
    · have h1 : pred x ≤ pred (A ⟨j.1 + 1, hsucc⟩) := hpred (hj.2 hsucc).le
      have h2 := herr ⟨j.1 + 1, hsucc⟩
      dsimp only at h2
      omega
    · have hj_val : j.1 = n - 1 := by
        have hjlt := j.2
        omega
      have hj_last : j = ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt j.2) Nat.zero_lt_one⟩ :=
        Fin.ext hj_val
      have h1 : pred x ≤ pred (A j) := by
        rw [hj_last]
        exact hpred hx_le
      have h2 := herr j
      omega
  have hdist : Int.natAbs ((pred x : ℤ) - (j.1 : ℤ)) ≤ ε + 1 := by omega
  have hres := atomicIndex_predecessor_of_cdfError hA.monotone hj hdist
  exact ⟨hres.1, hres.2.1⟩

/-- Sharpness witness for `atomicIndex_predecessor_of_monotone_tableError`: on the sorted 2-key
table `A = [0, 10]` with monotone rounded linear predictor `pred x = (x + 5) / 10`, the table error
is `ε = 0`, yet for the non-member query `x = 9` the true predecessor `j = 0` lies outside
`searchInterval 2 (pred 9) 0 = (1, 2)` and inside `searchInterval 2 (pred 9) 1 = (0, 2)`. -/
theorem tableError_off_by_one_witness :
    let A : Fin 2 → ℕ := fun i ↦ if i.1 = 0 then 0 else 10
    let pred : ℕ → ℕ := fun x ↦ (x + 5) / 10
    StrictMono A ∧ Monotone pred ∧
      (∀ i : Fin 2, Int.natAbs ((pred (A i) : ℤ) - (i.1 : ℤ)) ≤ 0) ∧
      IsPredecessor A 9 ⟨0, by decide⟩ ∧
      ¬ ((searchInterval 2 (pred 9) 0).1 ≤ 0 ∧ 0 < (searchInterval 2 (pred 9) 0).2) ∧
      atomicIndexBBS A pred 1 9 = 0 ∧ atomicIndexBFS A pred 1 9 = 0 := by
  let A : Fin 2 → ℕ := fun i ↦ if i.1 = 0 then 0 else 10
  let pred : ℕ → ℕ := fun x ↦ (x + 5) / 10
  have hA : StrictMono A := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have hpred : Monotone pred := fun a b hab ↦ Nat.div_le_div_right (by omega)
  have herr : ∀ i : Fin 2, Int.natAbs ((pred (A i) : ℤ) - (i.1 : ℤ)) ≤ 0 := by
    intro i
    fin_cases i <;> decide
  have hj : IsPredecessor A 9 ⟨0, by decide⟩ := by
    refine ⟨by decide, fun h ↦ ?_⟩
    have : (⟨1, h⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
    rw [this]
    decide
  have hnot : ¬ ((searchInterval 2 (pred 9) 0).1 ≤ 0 ∧
      0 < (searchInterval 2 (pred 9) 0).2) := by
    simp [searchInterval, pred]
  have hres := atomicIndex_predecessor_of_monotone_tableError hA hpred herr hj (by decide)
  exact ⟨hA, hpred, herr, hj, hnot, hres.1, hres.2⟩

/-- Per-query Reduction Factor (`main.tex:280`): fraction of the table of size `n` eliminated from
the final binary search when the search interval has length `len`. -/
noncomputable def queryReductionFactor (n len : ℕ) : ℝ :=
  1 - (len : ℝ) / (n : ℝ)

/-- Empirical Reduction Factor (**RF**, Section 3.3, `main.tex:280`): average per-query reduction
factor over a batch of `q` queries with search interval lengths `lens`. -/
noncomputable def empiricalReductionFactor {q : ℕ} (n : ℕ) (lens : Fin q → ℕ) : ℝ :=
  (q : ℝ)⁻¹ * ∑ k : Fin q, queryReductionFactor n (lens k)

/-- Every valid interval length `len ≤ n` on a nonempty table yields a reduction factor in
`[0, 1]`. -/
theorem queryReductionFactor_mem_Icc {n len : ℕ} (hn : 0 < n) (hlen : len ≤ n) :
    0 ≤ queryReductionFactor n len ∧ queryReductionFactor n len ≤ 1 := by
  unfold queryReductionFactor
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : (len : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn').mpr (Nat.cast_le.mpr hlen)
  have hnonneg : 0 ≤ (len : ℝ) / (n : ℝ) := by positivity
  constructor <;> linarith

/-- Empirical Reduction Factor lies in `[0, 1]` whenever `n > 0`, `q > 0`, and every search
interval has length at most `n` (`main.tex:280`). -/
theorem empiricalReductionFactor_mem_Icc {q : ℕ} {n : ℕ} (hn : 0 < n) (hq : 0 < q)
    {lens : Fin q → ℕ} (hlens : ∀ k : Fin q, lens k ≤ n) :
    0 ≤ empiricalReductionFactor n lens ∧ empiricalReductionFactor n lens ≤ 1 := by
  unfold empiricalReductionFactor
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have h0 : 0 ≤ ∑ k : Fin q, queryReductionFactor n (lens k) :=
    Finset.sum_nonneg fun k _ ↦ (queryReductionFactor_mem_Icc hn (hlens k)).1
  have h1 : ∑ k : Fin q, queryReductionFactor n (lens k) ≤ (q : ℝ) := by
    calc
      ∑ k : Fin q, queryReductionFactor n (lens k)
        ≤ ∑ _k : Fin q, (1 : ℝ) :=
          Finset.sum_le_sum fun k _ ↦ (queryReductionFactor_mem_Icc hn (hlens k)).2
      _ = (q : ℝ) := by simp
  constructor
  · positivity
  · rw [inv_mul_le_iff₀ hq', mul_one]
    exact h1

/-- Monotonicity of empirical Reduction Factor in prediction error (`main.tex:280`: "Smaller the
error, the smaller the portion of the table in which the final search must be performed"). -/
theorem empiricalReductionFactor_antitone_error {q : ℕ} {U : Type*} (n : ℕ) (pred : U → ℕ)
    (queries : Fin q → U) {ε₁ ε₂ : ℕ} (hε : ε₁ ≤ ε₂) :
    empiricalReductionFactor n (fun k ↦ intervalLength n (pred (queries k)) ε₂) ≤
      empiricalReductionFactor n (fun k ↦ intervalLength n (pred (queries k)) ε₁) := by
  unfold empiricalReductionFactor
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  unfold queryReductionFactor
  have hlen : (intervalLength n (pred (queries k)) ε₁ : ℝ) ≤
      (intervalLength n (pred (queries k)) ε₂ : ℝ) :=
    Nat.cast_le.mpr (intervalLength_mono_error n (pred (queries k)) hε)
  have hdiv : (intervalLength n (pred (queries k)) ε₁ : ℝ) / (n : ℝ) ≤
      (intervalLength n (pred (queries k)) ε₂ : ℝ) / (n : ℝ) :=
    div_le_div_of_nonneg_right hlen (Nat.cast_nonneg n)
  linarith

/-- Worst-case lower bound on the empirical Reduction Factor in terms of error radius `ε` and table
size `n`: `RF ≥ 1 - (2 ε + 1) / n` (`main.tex:184, 280`). -/
theorem empiricalReductionFactor_ge_of_error {q : ℕ} {U : Type*} {n : ℕ} (hq : 0 < q)
    (pred : U → ℕ) (queries : Fin q → U) (ε : ℕ) :
    1 - (2 * ε + 1 : ℝ) / (n : ℝ) ≤
      empiricalReductionFactor n (fun k ↦ intervalLength n (pred (queries k)) ε) := by
  unfold empiricalReductionFactor
  have hq' : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hterm : ∀ k : Fin q,
      1 - (2 * ε + 1 : ℝ) / (n : ℝ) ≤
        queryReductionFactor n (intervalLength n (pred (queries k)) ε) := by
    intro k
    unfold queryReductionFactor
    have hlen : (intervalLength n (pred (queries k)) ε : ℝ) ≤ (2 * ε + 1 : ℝ) := by
      exact_mod_cast intervalLength_le_two_mul_add_one n (pred (queries k)) ε
    have hdiv : (intervalLength n (pred (queries k)) ε : ℝ) / (n : ℝ) ≤
        (2 * ε + 1 : ℝ) / (n : ℝ) :=
      div_le_div_of_nonneg_right hlen (Nat.cast_nonneg n)
    linarith
  have hsum : (q : ℝ) * (1 - (2 * ε + 1 : ℝ) / (n : ℝ)) ≤
      ∑ k : Fin q, queryReductionFactor n (intervalLength n (pred (queries k)) ε) := by
    calc
      (q : ℝ) * (1 - (2 * ε + 1 : ℝ) / (n : ℝ))
        = ∑ _k : Fin q, (1 - (2 * ε + 1 : ℝ) / (n : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin q, queryReductionFactor n (intervalLength n (pred (queries k)) ε) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
  calc
    1 - (2 * ε + 1 : ℝ) / (n : ℝ)
      = (q : ℝ)⁻¹ * ((q : ℝ) * (1 - (2 * ε + 1 : ℝ) / (n : ℝ))) := by
        rw [← mul_assoc, inv_mul_cancel₀ hq'.ne', one_mul]
    _ ≤ (q : ℝ)⁻¹ * ∑ k : Fin q, queryReductionFactor n (intervalLength n (pred (queries k)) ε) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)

end Papers.arxiv_2203_14777
