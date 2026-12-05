module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Foundations for the Modified Trapezoidal Rule

This module formalizes the multi-index sets, multiplicity counting functions, falling-factorial
summation formulas, binomial identities, and level-set enumeration formulas used in the
non-singularity analysis of the $n$-dimensional modified trapezoidal rule.

## Main declarations

- Multi-index norms and grid sets:
  - `l1Norm`
  - `nonnegGrid`
  - `posGrid`
  - `levelSet`
  - `posLevelSet`
  - `nonnegGridZeroCount`
  - `nonnegGridZeroOn`
  - `posLevelCard`
- Multiplicity counting functions and projection bijections:
  - `multCount`
  - `setMultCount`
  - `setMultCount_disjUnion`
  - `nonnegGridZeroOnEquivPosGrid`
- Falling-factorial and binomial identities:
  - `sum_Icc_descFactorial`
  - `sum_Icc_descFactorial_real`
  - `ruiz_alternating_sum`
  - `alternating_choose_mul_choose_mul`
- Level-set and positive-grid counting formulas:
  - `setMultCount_posLevelSet`
  - `posLevelCard_one`
  - `posLevelCard_eq_choose`
  - `posLevelCard_eq_descFactorial`
  - `setMultCount_posGrid`
  - `sum_l1Norm_posGrid`

## Source correspondence

Corresponds to Section 4.1 (`\label{subsection:Non-singularity I}`) and Section 4.2 notation table
(`\label{tab:notations off}`) of Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule for a
Class of Weakly Singular Integrals in $n$ Dimensions* (`arXiv:2208.09753v1`):
- Multiplicity functions: `\label{def:mul_count_1}`, `\label{def:mul_count_2}`, Remark after
  `\label{def:mul_count_2}`.
- Multi-index sets and canonical projection bijections: `\label{tab:notations on}`,
  `\label{tab:notations off}`, Remark after `\label{tab:notations on}`.
- Falling factorial summation: `\label{def:falling factorial}`, `\label{lemma:falling factorial}`.
- Ruiz corollary and algebraic identity: `\label{corollary:Ruiz}`, `\label{lemma:alg_id}`.
- Enumeration lemmas: `\label{lemma:size of Lplus}`, `\label{lemma:formula of N}`, and degree
  identities used in `\label{theorem: E}`.

## Formalization notes

- In the proof of `\label{lemma:alg_id}` (line 669), the substitution cites $j = n - 1$ instead of
  $j = K - 1 = n - k - 1$; the stated identity holds unconditionally for $n \ge 2$ and
  $0 \le k \le n - 2$.
- In `\label{lemma:falling factorial}`, the statement assumes $M > m$, whereas the formula holds
  for all $m \le M$ (including $m = M$ and $m = 0$).
- In `\label{lemma:size of Lplus}`, the identity $\Lambda_{\mathcal{L}^+(n, m)}(j) =
  n \mathcal{N}(n - 1, m - j)$ holds for all $n \ge 1$ and $1 \le j \le m$ (not only $j < m$).
-/

public section

namespace Papers.arxiv_2208_09753

open scoped BigOperators

/-! ### Multi-index norms and grid sets -/

/-- The $\ell^1$ norm of a natural-number multi-index $\xi \in \mathbb{N}_0^n$. -/
def l1Norm {n : ℕ} (ξ : Fin n → ℕ) : ℕ :=
  ∑ i, ξ i

lemma l1Norm_def {n : ℕ} (ξ : Fin n → ℕ) :
    l1Norm ξ = ∑ i, ξ i := by
  rfl

@[simp]
lemma l1Norm_zero (n : ℕ) : l1Norm (0 : Fin n → ℕ) = 0 := by
  simp [l1Norm]

@[simp]
lemma l1Norm_fin_zero (ξ : Fin 0 → ℕ) : l1Norm ξ = 0 := by
  simp [l1Norm]

lemma l1Norm_eq_zero_iff {n : ℕ} {ξ : Fin n → ℕ} :
    l1Norm ξ = 0 ↔ ξ = 0 := by
  simp [l1Norm, Finset.sum_eq_zero_iff, funext_iff]

lemma le_l1Norm {n : ℕ} (ξ : Fin n → ℕ) (i : Fin n) : ξ i ≤ l1Norm ξ :=
  Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The finite box $\{0, \dots, p\}^n$ of multi-indices with each coordinate at most $p$. -/
private def boxGrid (n p : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ : Fin n ↦ Finset.range (p + 1))

private lemma mem_boxGrid {n p : ℕ} {ξ : Fin n → ℕ} :
    ξ ∈ boxGrid n p ↔ ∀ i, ξ i ≤ p := by
  simp [boxGrid]

/-- The non-negative multi-index grid $\mathcal{I}(n, p)$ with parameter $\kappa$: multi-indices
$\xi \in \mathbb{N}_0^n$ with $|\xi|_1 \le p$ and $\xi_i > 0$ for all $i < \kappa$. -/
def nonnegGrid (n κ p : ℕ) : Finset (Fin n → ℕ) :=
  (boxGrid n p).filter fun ξ ↦ l1Norm ξ ≤ p ∧ ∀ i : Fin n, i.val < κ → 0 < ξ i

lemma nonnegGrid_def (n κ p : ℕ) :
    nonnegGrid n κ p =
      (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (p + 1))).filter
        fun ξ ↦ l1Norm ξ ≤ p ∧ ∀ i : Fin n, i.val < κ → 0 < ξ i := by
  rfl

@[simp]
lemma mem_nonnegGrid {n κ p : ℕ} {ξ : Fin n → ℕ} :
    ξ ∈ nonnegGrid n κ p ↔ l1Norm ξ ≤ p ∧ ∀ i : Fin n, i.val < κ → 0 < ξ i := by
  simp only [nonnegGrid, Finset.mem_filter, mem_boxGrid, and_iff_right_iff_imp]
  intro h i
  exact (le_l1Norm ξ i).trans h.1

/-- The positive multi-index grid $\mathcal{I}^+(n, p)$ of multi-indices $\xi \in \mathbb{N}^n$
with all coordinates strictly positive and $|\xi|_1 \le p$. -/
def posGrid (n p : ℕ) : Finset (Fin n → ℕ) :=
  (boxGrid n p).filter fun ξ ↦ (∀ i, 0 < ξ i) ∧ l1Norm ξ ≤ p

lemma posGrid_def (n p : ℕ) :
    posGrid n p =
      (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (p + 1))).filter
        fun ξ ↦ (∀ i, 0 < ξ i) ∧ l1Norm ξ ≤ p := by
  rfl

@[simp]
lemma mem_posGrid {n p : ℕ} {ξ : Fin n → ℕ} :
    ξ ∈ posGrid n p ↔ (∀ i, 0 < ξ i) ∧ l1Norm ξ ≤ p := by
  simp only [posGrid, Finset.mem_filter, mem_boxGrid, and_iff_right_iff_imp]
  intro h i
  exact (le_l1Norm ξ i).trans h.2

/-- The level set $\mathcal{L}(n, p) = \{\xi \in \mathbb{N}_0^n : |\xi|_1 = p\}$. -/
def levelSet (n p : ℕ) : Finset (Fin n → ℕ) :=
  (boxGrid n p).filter fun ξ ↦ l1Norm ξ = p

lemma levelSet_def (n p : ℕ) :
    levelSet n p =
      (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (p + 1))).filter
        fun ξ ↦ l1Norm ξ = p := by
  rfl

@[simp]
lemma mem_levelSet {n p : ℕ} {ξ : Fin n → ℕ} :
    ξ ∈ levelSet n p ↔ l1Norm ξ = p := by
  simp only [levelSet, Finset.mem_filter, mem_boxGrid, and_iff_right_iff_imp]
  intro h i
  exact h ▸ le_l1Norm ξ i

/-- The positive level set $\mathcal{L}^+(n, p) = \{\xi \in \mathbb{N}^n : |\xi|_1 = p\}$. -/
def posLevelSet (n p : ℕ) : Finset (Fin n → ℕ) :=
  (boxGrid n p).filter fun ξ ↦ (∀ i, 0 < ξ i) ∧ l1Norm ξ = p

lemma posLevelSet_def (n p : ℕ) :
    posLevelSet n p =
      (Fintype.piFinset (fun _ : Fin n ↦ Finset.range (p + 1))).filter
        fun ξ ↦ (∀ i, 0 < ξ i) ∧ l1Norm ξ = p := by
  rfl

@[simp]
lemma mem_posLevelSet {n p : ℕ} {ξ : Fin n → ℕ} :
    ξ ∈ posLevelSet n p ↔ (∀ i, 0 < ξ i) ∧ l1Norm ξ = p := by
  simp only [posLevelSet, Finset.mem_filter, mem_boxGrid, and_iff_right_iff_imp]
  intro h i
  exact h.2 ▸ le_l1Norm ξ i

/-- The multiplicity counting function $\lambda(\xi, j)$ counting how many coordinates of $\xi$
equal $j$. -/
def multCount {n : ℕ} (ξ : Fin n → ℕ) (j : ℕ) : ℕ :=
  (Finset.univ.filter fun i ↦ ξ i = j).card

lemma multCount_def {n : ℕ} (ξ : Fin n → ℕ) (j : ℕ) :
    multCount ξ j = (Finset.univ.filter fun i ↦ ξ i = j).card := by
  rfl

lemma multCount_le (n : ℕ) (ξ : Fin n → ℕ) (j : ℕ) : multCount ξ j ≤ n := by
  calc multCount ξ j ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := Fintype.card_fin n

lemma multCount_eq_zero_iff {n : ℕ} {ξ : Fin n → ℕ} {j : ℕ} :
    multCount ξ j = 0 ↔ ∀ i, ξ i ≠ j := by
  simp [multCount, Finset.filter_eq_empty_iff]

lemma multCount_zero_eq_zero_iff {n : ℕ} {ξ : Fin n → ℕ} :
    multCount ξ 0 = 0 ↔ ∀ i, 0 < ξ i := by
  simp [multCount_eq_zero_iff, Nat.pos_iff_ne_zero]

lemma multCount_eq_n_iff {n : ℕ} {ξ : Fin n → ℕ} {j : ℕ} :
    multCount ξ j = n ↔ ∀ i, ξ i = j := by
  rw [multCount]
  have hiff := Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin n)))
    (p := fun i ↦ ξ i = j)
  rw [Finset.card_univ, Fintype.card_fin] at hiff
  simpa using hiff

/-- The aggregate multiplicity counting function $\Lambda_{\mathcal{S}}(j) =
\sum_{\xi \in \mathcal{S}} \lambda(\xi, j)$. -/
def setMultCount {n : ℕ} (S : Finset (Fin n → ℕ)) (j : ℕ) : ℕ :=
  ∑ ξ ∈ S, multCount ξ j

lemma setMultCount_def {n : ℕ} (S : Finset (Fin n → ℕ)) (j : ℕ) :
    setMultCount S j = ∑ ξ ∈ S, multCount ξ j := by
  rfl

@[simp]
lemma setMultCount_empty {n : ℕ} (j : ℕ) :
    setMultCount (∅ : Finset (Fin n → ℕ)) j = 0 := by
  simp [setMultCount]

lemma setMultCount_disjUnion {n : ℕ} (S₁ S₂ : Finset (Fin n → ℕ)) (h : Disjoint S₁ S₂) (j : ℕ) :
    setMultCount (S₁.disjUnion S₂ h) j = setMultCount S₁ j + setMultCount S₂ j := by
  rw [setMultCount, Finset.sum_disjUnion, ← setMultCount, ← setMultCount]

lemma setMultCount_union_of_disjoint {n : ℕ} {S₁ S₂ : Finset (Fin n → ℕ)} (h : Disjoint S₁ S₂)
    (j : ℕ) :
    setMultCount (S₁ ∪ S₂) j = setMultCount S₁ j + setMultCount S₂ j := by
  rw [setMultCount, Finset.sum_union h, ← setMultCount, ← setMultCount]

lemma setMultCount_biUnion {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Finset (Fin n → ℕ))
    (hf : Set.PairwiseDisjoint (s : Set ι) f) (j : ℕ) :
    setMultCount (s.biUnion f) j = ∑ i ∈ s, setMultCount (f i) j := by
  rw [setMultCount, Finset.sum_biUnion hf]
  rfl

/-- The subset $\mathcal{I}(n, p; 0, k)$ of $\mathcal{I}(n, p)$ consisting of multi-indices with
exactly $k$ zero entries. -/
def nonnegGridZeroCount (n κ p k : ℕ) : Finset (Fin n → ℕ) :=
  (nonnegGrid n κ p).filter fun ξ ↦ multCount ξ 0 = k

lemma nonnegGridZeroCount_def (n κ p k : ℕ) :
    nonnegGridZeroCount n κ p k =
      (nonnegGrid n κ p).filter fun ξ ↦ multCount ξ 0 = k := by
  rfl

@[simp]
lemma mem_nonnegGridZeroCount {n κ p k : ℕ} {ξ : Fin n → ℕ} :
    ξ ∈ nonnegGridZeroCount n κ p k ↔ ξ ∈ nonnegGrid n κ p ∧ multCount ξ 0 = k := by
  simp [nonnegGridZeroCount]

/-- The subset $\mathcal{I}_J(n, p; 0, k)$ of $\mathcal{I}(n, p)$ whose zero set is exactly $J$. -/
def nonnegGridZeroOn (n κ p : ℕ) (J : Finset (Fin n)) : Finset (Fin n → ℕ) :=
  (nonnegGrid n κ p).filter fun ξ ↦ (Finset.univ.filter fun i ↦ ξ i = 0) = J

lemma nonnegGridZeroOn_def (n κ p : ℕ) (J : Finset (Fin n)) :
    nonnegGridZeroOn n κ p J =
      (nonnegGrid n κ p).filter fun ξ ↦ (Finset.univ.filter fun i ↦ ξ i = 0) = J := by
  rfl

@[simp]
lemma mem_nonnegGridZeroOn {n κ p : ℕ} {J : Finset (Fin n)} {ξ : Fin n → ℕ} :
    ξ ∈ nonnegGridZeroOn n κ p J ↔
      ξ ∈ nonnegGrid n κ p ∧ ∀ i, ξ i = 0 ↔ i ∈ J := by
  simp [nonnegGridZeroOn, Finset.ext_iff]

lemma nonnegGridZeroCount_zero (n κ p : ℕ) :
    nonnegGridZeroCount n κ p 0 = posGrid n p := by
  ext ξ
  simp only [mem_nonnegGridZeroCount, mem_nonnegGrid, multCount_zero_eq_zero_iff, mem_posGrid]
  constructor
  · rintro ⟨⟨hl, _⟩, hpos⟩
    exact ⟨hpos, hl⟩
  · rintro ⟨hpos, hl⟩
    exact ⟨⟨hl, fun i _ ↦ hpos i⟩, hpos⟩

lemma nonnegGridZeroCount_self (n p : ℕ) :
    nonnegGridZeroCount n 0 p n = {0} := by
  ext ξ
  simp only [mem_nonnegGridZeroCount, mem_nonnegGrid, Nat.not_lt_zero, IsEmpty.forall_iff,
    implies_true, and_true, multCount_eq_n_iff, Finset.mem_singleton, funext_iff, Pi.zero_apply]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    have : ξ = 0 := funext h
    simp [this]

lemma nonnegGridZeroCount_eq_empty_of_gt {n κ p k : ℕ} (hκ : κ ≤ n) (hk : n - κ < k) :
    nonnegGridZeroCount n κ p k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ξ hξ
  rw [mem_nonnegGridZeroCount, mem_nonnegGrid] at hξ
  have hsub : (Finset.univ.filter fun i : Fin n ↦ ξ i = 0) ⊆
      Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hlt
    exact Nat.ne_of_gt (hξ.1.2 i (Nat.lt_of_not_ge hlt)) hi
  have hcard : (Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val).card = n - κ := by
    have hcomp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n ↦ i.val < κ)
    have hlt_card : (Finset.univ.filter fun i : Fin n ↦ i.val < κ).card = κ := by
      have hbij : (Finset.univ.filter fun i : Fin n ↦ i.val < κ).card = (Finset.range κ).card := by
        refine Finset.card_bij (fun (i : Fin n) _ ↦ i.val) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_range.mpr hi
        · intro a _ b _ hab
          exact Fin.ext hab
        · intro b hb
          rw [Finset.mem_range] at hb
          exact ⟨⟨b, lt_of_lt_of_le hb hκ⟩, by simp [hb], rfl⟩
      simpa using hbij
    have hneg : (Finset.univ.filter fun i : Fin n ↦ ¬i.val < κ) =
        Finset.univ.filter fun i : Fin n ↦ κ ≤ i.val := by
      ext i; simp
    rw [hneg, hlt_card, Finset.card_univ, Fintype.card_fin] at hcomp
    omega
  have := (Finset.card_le_card hsub).trans_eq hcard
  rw [← multCount_def, hξ.2] at this
  omega

/-- The cardinality $\mathcal{N}(m, p) = |\mathcal{L}^+(m, p)|$. -/
def posLevelCard (m p : ℕ) : ℕ :=
  (posLevelSet m p).card

lemma posLevelCard_def (m p : ℕ) :
    posLevelCard m p = (posLevelSet m p).card := by
  rfl

@[simp]
lemma posLevelCard_zero (p : ℕ) :
    posLevelCard 0 p = if p = 0 then 1 else 0 := by
  by_cases hp : p = 0
  · subst hp
    have : posLevelSet 0 0 = {0} := by
      ext ξ
      simp [Subsingleton.elim ξ 0]
    simp [posLevelCard, this]
  · have : posLevelSet 0 p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ξ hξ
      rw [mem_posLevelSet] at hξ
      exact hp hξ.2.symm
    simp [posLevelCard, this, hp]

lemma posLevelCard_eq_zero_of_lt {m p : ℕ} (h : p < m) : posLevelCard m p = 0 := by
  rw [posLevelCard, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro ξ hξ
  rw [mem_posLevelSet] at hξ
  have hle : m ≤ l1Norm ξ := by
    calc m = ∑ _i : Fin m, 1 := by simp
      _ ≤ ∑ i : Fin m, ξ i := Finset.sum_le_sum fun i _ ↦ hξ.1 i
      _ = l1Norm ξ := rfl
  omega

lemma posGrid_eq_empty_of_lt {n p : ℕ} (h : p < n) : posGrid n p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro ξ hξ
  rw [mem_posGrid] at hξ
  have hle : n ≤ l1Norm ξ := by
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i : Fin n, ξ i := Finset.sum_le_sum fun i _ ↦ hξ.1 i
      _ = l1Norm ξ := rfl
  omega

lemma coord_le_sub_add_one_of_mem_posGrid {n p : ℕ} {ξ : Fin n → ℕ}
    (hξ : ξ ∈ posGrid n p) (i : Fin n) :
    ξ i ≤ p - n + 1 := by
  rw [mem_posGrid] at hξ
  have hsum : ξ i + (n - 1) ≤ l1Norm ξ := by
    have hrest : n - 1 ≤ ∑ j ∈ Finset.univ.erase i, ξ j := by
      calc n - 1 = (Finset.univ.erase i).card := by simp
        _ = ∑ _j ∈ Finset.univ.erase i, 1 := by simp
        _ ≤ ∑ j ∈ Finset.univ.erase i, ξ j := Finset.sum_le_sum fun j _ ↦ hξ.1 j
    have hsplit : l1Norm ξ = ξ i + ∑ j ∈ Finset.univ.erase i, ξ j := by
      rw [l1Norm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    omega
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  omega

/-! ### Canonical projection bijection for `nonnegGridZeroOn` -/

/-- The canonical order-preserving bijection `Fin (n - J.card) ≃o {i : Fin n // i ∈ Jᶜ}`. -/
private def complOrderIso {n : ℕ} (J : Finset (Fin n)) :
    Fin (n - J.card) ≃o {i : Fin n // i ∈ Jᶜ} :=
  Finset.orderIsoOfFin Jᶜ (by rw [Finset.card_compl, Fintype.card_fin])

/-- The canonical projection bijection
$\mathcal{I}_J(n, p; 0, |J|) \simeq \mathcal{I}^+(n - |J|, p)$ for a zero-index set
$J \subseteq \{i \in \mathrm{Fin}\, n : \kappa \le i\}$. -/
def nonnegGridZeroOnEquivPosGrid {n κ p : ℕ} (J : Finset (Fin n))
    (hJ : ∀ i ∈ J, κ ≤ i.val) :
    {ξ // ξ ∈ nonnegGridZeroOn n κ p J} ≃ {η // η ∈ posGrid (n - J.card) p} where
  toFun ξ :=
    ⟨fun r ↦ ξ.1 (complOrderIso J r).1, by
      rw [mem_posGrid]
      have hξ := mem_nonnegGridZeroOn.mp ξ.2
      refine ⟨fun r ↦ ?_, ?_⟩
      · have hne : (complOrderIso J r).1 ∉ J := Finset.mem_compl.mp (complOrderIso J r).2
        exact Nat.pos_of_ne_zero (mt (hξ.2 _).mp hne)
      · have hsum : l1Norm (fun r ↦ ξ.1 (complOrderIso J r).1) = l1Norm ξ.1 := by
          rw [l1Norm, l1Norm]
          calc ∑ r : Fin (n - J.card), ξ.1 (complOrderIso J r).1
              = ∑ i : {i : Fin n // i ∈ Jᶜ}, ξ.1 i.1 :=
                Equiv.sum_comp (complOrderIso J).toEquiv
                  (fun i : {i : Fin n // i ∈ Jᶜ} ↦ ξ.1 i.1)
            _ = ∑ i ∈ Jᶜ, ξ.1 i := Finset.sum_coe_sort Jᶜ ξ.1
            _ = ∑ i ∈ Finset.univ, ξ.1 i := by
                refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
                have hiJ : i ∈ J := by simpa using hi
                exact (hξ.2 i).mpr hiJ
        rw [hsum]
        exact (mem_nonnegGrid.mp hξ.1).1⟩
  invFun η :=
    ⟨fun i ↦ if hi : i ∈ Jᶜ then η.1 ((complOrderIso J).symm ⟨i, hi⟩) else 0, by
      rw [mem_nonnegGridZeroOn]
      have hη := mem_posGrid.mp η.2
      have hzeros : ∀ i : Fin n,
          (if hi : i ∈ Jᶜ then η.1 ((complOrderIso J).symm ⟨i, hi⟩) else 0) = 0 ↔ i ∈ J := by
        intro i
        split_ifs with hi
        · have hpos := hη.1 ((complOrderIso J).symm ⟨i, hi⟩)
          have hni : i ∉ J := Finset.mem_compl.mp hi
          exact ⟨fun h ↦ False.elim (Nat.ne_of_gt hpos h), fun h ↦ False.elim (hni h)⟩
        · have hiJ : i ∈ J := by simpa using hi
          simp [hiJ]
      refine ⟨?_, hzeros⟩
      rw [mem_nonnegGrid]
      refine ⟨?_, fun i hi ↦ ?_⟩
      · have hsum :
            l1Norm (fun i ↦ if hi : i ∈ Jᶜ then η.1 ((complOrderIso J).symm ⟨i, hi⟩) else 0) =
              l1Norm η.1 := by
          rw [l1Norm, l1Norm]
          calc ∑ i : Fin n, (if hi : i ∈ Jᶜ then η.1 ((complOrderIso J).symm ⟨i, hi⟩) else 0)
              = ∑ i ∈ Jᶜ, (if hi : i ∈ Jᶜ then η.1 ((complOrderIso J).symm ⟨i, hi⟩) else 0) := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
                simp [hi]
            _ = ∑ i : {i : Fin n // i ∈ Jᶜ}, η.1 ((complOrderIso J).symm i) := by
                rw [← Finset.sum_coe_sort Jᶜ]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                simp [i.2]
            _ = ∑ r : Fin (n - J.card), η.1 r :=
                Equiv.sum_comp (complOrderIso J).symm.toEquiv η.1
        rw [hsum]
        exact hη.2
      · have hni : i ∉ J := fun hiJ ↦ Nat.not_le_of_gt hi (hJ i hiJ)
        exact Nat.pos_of_ne_zero (mt (hzeros i).mp hni)⟩
  left_inv ξ := by
    ext i
    have hξ := mem_nonnegGridZeroOn.mp ξ.2
    change (if hi' : i ∈ Jᶜ then ξ.1 (complOrderIso J ((complOrderIso J).symm ⟨i, hi'⟩)).1
      else 0) = ξ.1 i
    split_ifs with hi
    · simp
    · have hiJ : i ∈ J := by simpa using hi
      exact ((hξ.2 i).mpr hiJ).symm
  right_inv η := by
    ext r
    change (if hi : (complOrderIso J r).1 ∈ Jᶜ then
      η.1 ((complOrderIso J).symm ⟨(complOrderIso J r).1, hi⟩) else 0) = η.1 r
    split_ifs with hi
    · simp
    · exact False.elim (hi (complOrderIso J r).2)

lemma nonnegGridZeroOnEquivPosGrid_apply {n κ p : ℕ} (J : Finset (Fin n))
    (hJ : ∀ i ∈ J, κ ≤ i.val) (ξ : {ξ // ξ ∈ nonnegGridZeroOn n κ p J}) (r : Fin (n - J.card)) :
    (nonnegGridZeroOnEquivPosGrid J hJ ξ).1 r =
      ξ.1 (Finset.orderIsoOfFin Jᶜ (by rw [Finset.card_compl, Fintype.card_fin]) r).1 := by
  rfl

lemma prod_pow_nonnegGridZeroOnEquivPosGrid {n κ p : ℕ} (J : Finset (Fin n))
    (hJ : ∀ i ∈ J, κ ≤ i.val)
    (ξ η : {ξ // ξ ∈ nonnegGridZeroOn n κ p J}) :
    ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l) =
      ∏ r : Fin (n - J.card),
        ((nonnegGridZeroOnEquivPosGrid J hJ η).1 r : ℝ) ^
          (2 * (nonnegGridZeroOnEquivPosGrid J hJ ξ).1 r) := by
  have hξ := mem_nonnegGridZeroOn.mp ξ.2
  calc ∏ l : Fin n, (η.1 l : ℝ) ^ (2 * ξ.1 l)
      = ∏ l ∈ Jᶜ, (η.1 l : ℝ) ^ (2 * ξ.1 l) := by
        symm
        refine Finset.prod_subset (Finset.subset_univ _) fun l _ hl ↦ ?_
        have hlJ : l ∈ J := by simpa using hl
        rw [(hξ.2 l).mpr hlJ, Nat.mul_zero, pow_zero]
    _ = ∏ l : {l : Fin n // l ∈ Jᶜ}, (η.1 l.1 : ℝ) ^ (2 * ξ.1 l.1) :=
        (Finset.prod_coe_sort Jᶜ _).symm
    _ = ∏ r : Fin (n - J.card),
          (η.1 (complOrderIso J r).1 : ℝ) ^ (2 * ξ.1 (complOrderIso J r).1) :=
        (Equiv.prod_comp (complOrderIso J).toEquiv _).symm
    _ = ∏ r : Fin (n - J.card),
          ((nonnegGridZeroOnEquivPosGrid J hJ η).1 r : ℝ) ^
            (2 * (nonnegGridZeroOnEquivPosGrid J hJ ξ).1 r) := rfl

/-! ### Falling factorial summation and binomial identities -/

/-- Hockey-stick summation for falling factorials in `ℕ`:
$(m + 1) \sum_{j = m}^M (j)_m = (M + 1)_{m + 1}$ for all $m \le M$. -/
theorem sum_Icc_descFactorial (m M : ℕ) (h : m ≤ M) :
    (m + 1) * ∑ j ∈ Finset.Icc m M, j.descFactorial m = (M + 1).descFactorial (m + 1) := by
  induction M, h using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Nat.succ_descFactorial_succ]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hk), Nat.mul_add, ih]
    have hdiff : (k + 1 + 1).descFactorial (m + 1) =
        (k + 1).descFactorial (m + 1) + (m + 1) * (k + 1).descFactorial m := by
      rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
      calc (k + 1 + 1) * (k + 1).descFactorial m
          = ((k + 1 - m) + (m + 1)) * (k + 1).descFactorial m := by congr 1; omega
        _ = (k + 1 - m) * (k + 1).descFactorial m + (m + 1) * (k + 1).descFactorial m :=
            Nat.add_mul _ _ _
    omega

/-- Falling factorial summation formula in `ℝ`:
$\sum_{j = m}^M (j)_m = \frac{(M + 1)_{m + 1}}{m + 1}$ for all $m \le M$. -/
theorem sum_Icc_descFactorial_real (m M : ℕ) (h : m ≤ M) :
    ∑ j ∈ Finset.Icc m M, (j.descFactorial m : ℝ) =
      ((M + 1).descFactorial (m + 1) : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  have hnat : (((m + 1) * ∑ j ∈ Finset.Icc m M, j.descFactorial m : ℕ) : ℝ) =
      ((M + 1).descFactorial (m + 1) : ℝ) := by
    exact_mod_cast sum_Icc_descFactorial m M h
  push_cast at hnat
  have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [Nat.cast_add, Nat.cast_one, eq_div_iff hm, mul_comm]
  exact hnat

/-- The $n$-th forward difference of any polynomial of degree $d < n$ vanishes identically:
$\sum_{i = 0}^n (-1)^i \binom{n}{i} (x - i)^d = 0$ for all $d < n$. -/
private lemma alternating_choose_sub_pow_eq_zero {n d : ℕ} (hd : d < n) (x : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * (x - i) ^ d = 0 := by
  induction d generalizing n x with
  | zero =>
    have hn : n ≠ 0 := Nat.ne_zero_of_lt hd
    have h0 : ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) = 0 := by
      have := Int.alternating_sum_range_choose_of_ne hn
      exact_mod_cast this
    simpa [pow_zero] using h0
  | succ d ih =>
    cases n with
    | zero => omega
    | succ m =>
      have hdm : d < m := Nat.lt_of_succ_lt_succ hd
      have hsplit :
          ∑ i ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) * (x - i) ^ (d + 1) =
          x * ∑ i ∈ Finset.range (m + 2),
              (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) * (x - i) ^ d -
          ∑ i ∈ Finset.range (m + 2),
              (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) * (i : ℝ) * (x - i) ^ d := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ]
        ring
      rw [hsplit]
      have hterm1 :
          ∑ i ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) * (x - i) ^ d = 0 :=
        ih (Nat.lt_succ_of_lt hdm) x
      have hterm2 :
          ∑ i ∈ Finset.range (m + 2),
            (-1 : ℝ) ^ i * ((m + 1).choose i : ℝ) * (i : ℝ) * (x - i) ^ d = 0 := by
        rw [Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        have hstep :
            ∑ k ∈ Finset.range (m + 1),
              (-1 : ℝ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
                (x - ((k + 1 : ℕ) : ℝ)) ^ d =
            -((m + 1 : ℕ) : ℝ) *
              ∑ k ∈ Finset.range (m + 1),
                (-1 : ℝ) ^ k * (m.choose k : ℝ) * ((x - 1) - (k : ℝ)) ^ d := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hch : (m + 1).choose (k + 1) * (k + 1) = (m + 1) * m.choose k :=
            (Nat.add_one_mul_choose_eq m k).symm
          have hchR : ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
              ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) := by
            exact_mod_cast hch
          have hsub : x - ((k + 1 : ℕ) : ℝ) = (x - 1) - (k : ℝ) := by
            push_cast; ring
          rw [hsub, pow_succ]
          calc (-1 : ℝ) ^ k * (-1) * ((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) *
                  ((x - 1) - (k : ℝ)) ^ d
              = -((-1 : ℝ) ^ k * (((m + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
                  ((x - 1) - (k : ℝ)) ^ d) := by ring
            _ = -((-1 : ℝ) ^ k * (((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ)) *
                  ((x - 1) - (k : ℝ)) ^ d) := by rw [hchR]
            _ = -((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ k * (m.choose k : ℝ) *
                  ((x - 1) - (k : ℝ)) ^ d) := by ring
        rw [hstep, ih hdm (x - 1), mul_zero]
      rw [hterm1, hterm2, mul_zero, sub_zero]

/-- Ruiz's alternating binomial power identity: for all $n \in \mathbb{N}$, $x \in \mathbb{R}$,
and $1 \le j \le n$, $\sum_{i = 0}^n (-1)^i \binom{n}{i} (x - i)^{n - j} = 0$. -/
theorem ruiz_alternating_sum (n j : ℕ) (hj1 : 1 ≤ j) (hjn : j ≤ n) (x : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) * (x - i) ^ (n - j) = 0 :=
  alternating_choose_sub_pow_eq_zero (n := n) (d := n - j) (by omega) x

/-- Alternating binomial identity: for $n \ge 2$ and $0 \le k \le n - 2$,
$\sum_{m = 1}^{n - k} (-1)^m \binom{n}{m} \binom{n - m}{k} m = 0$. -/
theorem alternating_choose_mul_choose_mul (n k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n - 2) :
    ∑ m ∈ Finset.Icc 1 (n - k),
      (-1 : ℝ) ^ m * (n.choose m : ℝ) * ((n - m).choose k : ℝ) * (m : ℝ) = 0 := by
  set K := n - k with hK_def
  have hK2 : 2 ≤ K := by omega
  have hruiz := ruiz_alternating_sum K (K - 1) (by omega) (by omega) 0
  have hKsub : K - (K - 1) = 1 := by omega
  rw [hKsub] at hruiz
  have hsum_eq :
      ∑ m ∈ Finset.Icc 1 K,
        (-1 : ℝ) ^ m * (n.choose m : ℝ) * ((n - m).choose k : ℝ) * (m : ℝ) =
      -(n.choose k : ℝ) *
        ∑ m ∈ Finset.range (K + 1), (-1 : ℝ) ^ m * (K.choose m : ℝ) * (0 - (m : ℝ)) ^ 1 := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, pow_one, mul_zero, add_zero]
    have hIcc : Finset.Icc 1 K = (Finset.range K).image (· + 1) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨m - 1, by omega, by omega⟩
      · rintro ⟨r, hr, rfl⟩
        omega
    rw [hIcc, Finset.sum_image (by intro a _ b _ h; exact Nat.succ.inj h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hch : n.choose (r + 1) * (n - (r + 1)).choose k = n.choose k * K.choose (r + 1) := by
      have h1 := Nat.choose_mul (n := n) (k := r + 1 + k) (s := r + 1) (by omega)
      have h2 := Nat.choose_mul (n := n) (k := r + 1 + k) (s := k) (by omega)
      have heq1 : r + 1 + k - (r + 1) = k := by omega
      have heq2 : r + 1 + k - k = r + 1 := by omega
      have hcomm : (r + 1 + k).choose (r + 1) = (r + 1 + k).choose k := by
        rw [← Nat.choose_symm (by omega : r + 1 ≤ r + 1 + k), heq1]
      rw [heq1] at h1
      rw [heq2, ← hcomm] at h2
      rw [← h1, h2]
    have hchR : (n.choose (r + 1) : ℝ) * ((n - (r + 1)).choose k : ℝ) =
        (n.choose k : ℝ) * (K.choose (r + 1) : ℝ) := by
      exact_mod_cast hch
    calc (-1 : ℝ) ^ (r + 1) * (n.choose (r + 1) : ℝ) * ((n - (r + 1)).choose k : ℝ) *
            ((r + 1 : ℕ) : ℝ)
        = (-1 : ℝ) ^ (r + 1) * ((n.choose (r + 1) : ℝ) * ((n - (r + 1)).choose k : ℝ)) *
            ((r + 1 : ℕ) : ℝ) := by ring
      _ = (-1 : ℝ) ^ (r + 1) * ((n.choose k : ℝ) * (K.choose (r + 1) : ℝ)) *
            ((r + 1 : ℕ) : ℝ) := by rw [hchR]
      _ = -(n.choose k : ℝ) * ((-1 : ℝ) ^ (r + 1) * (K.choose (r + 1) : ℝ) *
            (0 - ((r + 1 : ℕ) : ℝ))) := by ring
  rw [hsum_eq, hruiz, mul_zero]

/-! ### Level-set and positive-grid enumeration formulas -/

/-- Exact multiplicity count on the positive level set: for $n \ge 1$ and $1 \le j \le m$,
$\Lambda_{\mathcal{L}^+(n, m)}(j) = n \mathcal{N}(n - 1, m - j)$. -/
theorem setMultCount_posLevelSet (n m j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) (hjm : j ≤ m) :
    setMultCount (posLevelSet n m) j = n * posLevelCard (n - 1) (m - j) := by
  rw [setMultCount]
  calc ∑ ξ ∈ posLevelSet n m, multCount ξ j
      = ∑ ξ ∈ posLevelSet n m, ∑ i : Fin n, if ξ i = j then 1 else 0 := by
        refine Finset.sum_congr rfl fun ξ _ ↦ ?_
        rw [multCount, Finset.card_filter]
    _ = ∑ i : Fin n, ∑ ξ ∈ posLevelSet n m, if ξ i = j then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, ((posLevelSet n m).filter fun ξ ↦ ξ i = j).card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ _i : Fin n, posLevelCard (n - 1) (m - j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [posLevelCard]
        cases n with
        | zero => omega
        | succ n' =>
          have hsub : n' + 1 - 1 = n' := Nat.add_sub_cancel n' 1
          rw [hsub]
          refine Finset.card_bij (fun ξ _ ↦ fun r : Fin n' ↦ ξ (i.succAbove r)) ?_ ?_ ?_
          · intro ξ hξ
            simp only [Finset.mem_filter, mem_posLevelSet] at hξ
            rw [mem_posLevelSet]
            refine ⟨fun r ↦ hξ.1.1 (i.succAbove r), ?_⟩
            have hsum : l1Norm ξ = ξ i + l1Norm (fun r : Fin n' ↦ ξ (i.succAbove r)) := by
              rw [l1Norm, l1Norm, Fin.sum_univ_succAbove ξ i]
            omega
          · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
            simp only [Finset.mem_filter] at hξ₁ hξ₂
            ext k
            by_cases hki : k = i
            · rw [hki, hξ₁.2, hξ₂.2]
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
              exact congrFun heq r
          · intro η hη
            rw [mem_posLevelSet] at hη
            refine ⟨Fin.insertNth i j η, ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_posLevelSet, Fin.insertNth_apply_same, and_true]
              refine ⟨fun k ↦ ?_, ?_⟩
              · by_cases hki : k = i
                · subst hki; simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hj
                · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hki
                  simpa using hη.1 r
              · rw [l1Norm, Fin.sum_univ_succAbove _ i]
                simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
                have hη_sum : ∑ r : Fin n', η r = m - j := hη.2
                omega
            · ext r
              simp
    _ = n * posLevelCard (n - 1) (m - j) := by
        simp

/-- For $n = 1$, $\mathcal{N}(1, m) = 1$ if $m \ge 1$ and $0$ otherwise. -/
theorem posLevelCard_one (m : ℕ) :
    posLevelCard 1 m = if 1 ≤ m then 1 else 0 := by
  by_cases hm : 1 ≤ m
  · have hset : posLevelSet 1 m = {fun _ ↦ m} := by
      ext ξ
      simp only [mem_posLevelSet, Finset.mem_singleton, funext_iff]
      constructor
      · intro ⟨_, hsum⟩ i
        have hi : i = 0 := Fin.eq_zero i
        subst hi
        simpa [l1Norm] using hsum
      · intro h
        refine ⟨fun i ↦ ?_, ?_⟩
        · rw [h i]; exact hm
        · simp [l1Norm, h 0]
    simp [posLevelCard, hset, hm]
  · simp [hm, posLevelCard_eq_zero_of_lt (by omega : m < 1)]

/-- Stars-and-bars formula for the cardinality of the positive level set: for $n \ge 1$ and
$p \ge 1$, $\mathcal{N}(n, p) = \binom{p - 1}{n - 1}$ if $n \le p$ and $0$ otherwise. -/
theorem posLevelCard_eq_choose (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    posLevelCard n p = if n ≤ p then (p - 1).choose (n - 1) else 0 := by
  induction n generalizing p with
  | zero => omega
  | succ n' ih =>
    cases n' with
    | zero =>
      simp [posLevelCard_one, hp]
    | succ k =>
      by_cases hle : k + 2 ≤ p
      · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hle))]
        have hpart : posLevelSet (k + 2) p =
            (Finset.Icc 1 (p - (k + 1))).biUnion fun l ↦
              (posLevelSet (k + 2) p).filter fun ξ ↦ ξ 0 = l := by
          ext ξ
          simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, mem_posLevelSet]
          constructor
          · intro ⟨hpos, hsum⟩
            refine ⟨ξ 0, ⟨hpos 0, ?_⟩, ⟨hpos, hsum⟩, rfl⟩
            have hrest : k + 1 ≤ ∑ r : Fin (k + 1), ξ r.succ := by
              calc k + 1 = ∑ _r : Fin (k + 1), 1 := by simp
                _ ≤ ∑ r : Fin (k + 1), ξ r.succ := Finset.sum_le_sum fun r _ ↦ hpos r.succ
            rw [l1Norm, Fin.sum_univ_succ] at hsum
            omega
          · rintro ⟨_, _, hξ, _⟩
            exact hξ
        have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (p - (k + 1)) : Set ℕ)
            (fun l ↦ (posLevelSet (k + 2) p).filter fun ξ ↦ ξ 0 = l) := by
          intro a _ b _ hab
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro ξ hξa hξb
          simp only [Finset.mem_filter] at hξa hξb
          exact hab (hξa.2.symm.trans hξb.2)
        have hcard_slice : ∀ l ∈ Finset.Icc 1 (p - (k + 1)),
            ((posLevelSet (k + 2) p).filter fun ξ ↦ ξ 0 = l).card =
              posLevelCard (k + 1) (p - l) := by
          intro l hl
          rw [Finset.mem_Icc] at hl
          rw [posLevelCard]
          refine Finset.card_bij (fun ξ _ ↦ fun r : Fin (k + 1) ↦ ξ r.succ) ?_ ?_ ?_
          · intro ξ hξ
            simp only [Finset.mem_filter, mem_posLevelSet] at hξ
            rw [mem_posLevelSet]
            refine ⟨fun r ↦ hξ.1.1 r.succ, ?_⟩
            have hsum : l1Norm ξ = ξ 0 + l1Norm (fun r : Fin (k + 1) ↦ ξ r.succ) := by
              rw [l1Norm, l1Norm, Fin.sum_univ_succ]
            omega
          · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
            simp only [Finset.mem_filter] at hξ₁ hξ₂
            ext i
            refine Fin.cases ?_ ?_ i
            · rw [hξ₁.2, hξ₂.2]
            · intro r; exact congrFun heq r
          · intro η hη
            rw [mem_posLevelSet] at hη
            refine ⟨Fin.cons l η, ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_posLevelSet, Fin.cons_zero, and_true]
              refine ⟨fun i ↦ Fin.cases (by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one hl.1)
                (fun r ↦ by simpa using hη.1 r) i, ?_⟩
              rw [l1Norm, Fin.sum_univ_succ]
              simp only [Fin.cons_zero, Fin.cons_succ]
              have hη_sum : ∑ r : Fin (k + 1), η r = p - l := hη.2
              omega
            · ext r; simp
        rw [posLevelCard, hpart, Finset.card_biUnion hdisj]
        have hsum1 : ∑ l ∈ Finset.Icc 1 (p - (k + 1)),
              ((posLevelSet (k + 2) p).filter fun ξ ↦ ξ 0 = l).card =
            ∑ l ∈ Finset.Icc 1 (p - (k + 1)), posLevelCard (k + 1) (p - l) :=
          Finset.sum_congr rfl hcard_slice
        rw [hsum1]
        have hsum2 : ∑ l ∈ Finset.Icc 1 (p - (k + 1)), posLevelCard (k + 1) (p - l) =
            ∑ j ∈ Finset.Icc k (p - 2), j.choose k := by
          refine Finset.sum_bij (fun l _ ↦ p - l - 1) ?_ ?_ ?_ ?_
          · intro l hl
            rw [Finset.mem_Icc] at hl ⊢
            omega
          · intro a ha b hb hab
            rw [Finset.mem_Icc] at ha hb
            omega
          · intro j hj
            rw [Finset.mem_Icc] at hj
            exact ⟨p - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro l hl
            rw [Finset.mem_Icc] at hl
            rw [ih (p - l) (by omega) (by omega),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
            simp
        rw [hsum2]
        have hfact : (k + 1).factorial * ∑ j ∈ Finset.Icc k (p - 2), j.choose k =
            (k + 1).factorial * (p - 1).choose (k + 1) := by
          calc (k + 1).factorial * ∑ j ∈ Finset.Icc k (p - 2), j.choose k
              = (k + 1) * (k.factorial * ∑ j ∈ Finset.Icc k (p - 2), j.choose k) := by
                rw [Nat.factorial_succ, mul_assoc]
            _ = (k + 1) * ∑ j ∈ Finset.Icc k (p - 2), j.descFactorial k := by
                rw [Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦
                  (Nat.descFactorial_eq_factorial_mul_choose j k).symm
            _ = ((p - 2) + 1).descFactorial (k + 1) := sum_Icc_descFactorial k (p - 2) (by omega)
            _ = (p - 1).descFactorial (k + 1) := by congr 1; omega
            _ = (k + 1).factorial * (p - 1).choose (k + 1) :=
                Nat.descFactorial_eq_factorial_mul_choose (p - 1) (k + 1)
        exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (k + 1)) hfact
      · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hle h))]
        exact posLevelCard_eq_zero_of_lt (by omega)

/-- Real-valued falling-factorial formula for $\mathcal{N}(n, p)$: for $n \ge 1$ and $p \ge 1$,
$\mathcal{N}(n, p) = \frac{(p - 1)_{n - 1}}{(n - 1)!}$ if $n \le p$ and $0$ otherwise. -/
theorem posLevelCard_eq_descFactorial (n p : ℕ) (hn : 1 ≤ n) (hp : 1 ≤ p) :
    (posLevelCard n p : ℝ) =
      if n ≤ p then (((p - 1).descFactorial (n - 1) : ℕ) : ℝ) / ((n - 1).factorial : ℝ)
      else 0 := by
  rw [posLevelCard_eq_choose n p hn hp]
  split_ifs with h
  · have hpos : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hpos, mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (p - 1) (n - 1)).symm
  · simp

/-- Decomposition of $\mathcal{I}^+(n, p)$ into disjoint positive level sets $\mathcal{L}^+(n, m)$
for $n \le m \le p$. -/
lemma posGrid_eq_biUnion_posLevelSet (n p : ℕ) :
    posGrid n p = (Finset.Icc n p).biUnion (posLevelSet n) := by
  ext ξ
  simp only [mem_posGrid, Finset.mem_biUnion, Finset.mem_Icc, mem_posLevelSet]
  constructor
  · intro ⟨hpos, hle⟩
    have hn : n ≤ l1Norm ξ := by
      calc n = ∑ _i : Fin n, 1 := by simp
        _ ≤ ∑ i : Fin n, ξ i := Finset.sum_le_sum fun i _ ↦ hpos i
        _ = l1Norm ξ := rfl
    exact ⟨l1Norm ξ, ⟨hn, hle⟩, hpos, rfl⟩
  · rintro ⟨m, ⟨_, hm⟩, hpos, rfl⟩
    exact ⟨hpos, hm⟩

lemma pairwiseDisjoint_posLevelSet (n : ℕ) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ) (posLevelSet n) := by
  intro a _ b _ hab
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro ξ ha hb
  rw [mem_posLevelSet] at ha hb
  exact hab (ha.2.symm.trans hb.2)

/-- Exact multiplicity count on the positive grid $\mathcal{I}^+(n, p)$: for $n \ge 2$, $n \le p$,
and $1 \le j \le p - n + 1$, $\Lambda_{\mathcal{I}^+(n, p)}(j) = n \binom{p - j}{n - 1}$. -/
theorem setMultCount_posGrid (n p j : ℕ) (hn : 2 ≤ n) (hp : n ≤ p)
    (hj1 : 1 ≤ j) (hjp : j ≤ p - n + 1) :
    setMultCount (posGrid n p) j = n * (p - j).choose (n - 1) := by
  rw [posGrid_eq_biUnion_posLevelSet,
    setMultCount_biUnion _ _ ((pairwiseDisjoint_posLevelSet n).subset (Set.subset_univ _))]
  have hzero : ∀ m ∈ Finset.Icc n p, m < j + n - 1 → setMultCount (posLevelSet n m) j = 0 := by
    intro m _ hmlt
    rw [setMultCount]
    refine Finset.sum_eq_zero fun ξ hξ ↦ ?_
    rw [mem_posLevelSet] at hξ
    rw [multCount_eq_zero_iff]
    intro i hi
    have hrest : n - 1 ≤ ∑ r ∈ Finset.univ.erase i, ξ r := by
      calc n - 1 = (Finset.univ.erase i).card := by simp
        _ = ∑ _r ∈ Finset.univ.erase i, 1 := by simp
        _ ≤ ∑ r ∈ Finset.univ.erase i, ξ r := Finset.sum_le_sum fun r _ ↦ hξ.1 r
    have hsplit : l1Norm ξ = ξ i + ∑ r ∈ Finset.univ.erase i, ξ r := by
      rw [l1Norm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    omega
  have hsubIcc : Finset.Icc (j + n - 1) p ⊆ Finset.Icc n p :=
    Finset.Icc_subset_Icc (by omega) le_rfl
  rw [← Finset.sum_subset hsubIcc
    (fun m hm hnot ↦ hzero m hm (by
      rw [Finset.mem_Icc] at hm hnot
      omega))]
  have hrewrite :
      ∑ m ∈ Finset.Icc (j + n - 1) p, setMultCount (posLevelSet n m) j =
      n * ∑ r ∈ Finset.Icc (n - 2) (p - j - 1), r.choose (n - 2) := by
    calc ∑ m ∈ Finset.Icc (j + n - 1) p, setMultCount (posLevelSet n m) j
        = ∑ m ∈ Finset.Icc (j + n - 1) p, n * posLevelCard (n - 1) (m - j) := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          rw [Finset.mem_Icc] at hm
          exact setMultCount_posLevelSet n m j (by omega) hj1 (by omega)
      _ = n * ∑ m ∈ Finset.Icc (j + n - 1) p, posLevelCard (n - 1) (m - j) := by
          rw [Finset.mul_sum]
      _ = n * ∑ r ∈ Finset.Icc (n - 2) (p - j - 1), r.choose (n - 2) := by
          congr 1
          refine Finset.sum_bij (fun m _ ↦ m - j - 1) ?_ ?_ ?_ ?_
          · intro m hm
            rw [Finset.mem_Icc] at hm ⊢; omega
          · intro a ha b hb hab
            rw [Finset.mem_Icc] at ha hb; omega
          · intro r hr
            rw [Finset.mem_Icc] at hr
            exact ⟨r + j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm
            rw [Finset.mem_Icc] at hm
            rw [posLevelCard_eq_choose (n - 1) (m - j) (by omega) (by omega),
              ite_eq_left_iff.mpr (fun h ↦ False.elim (h (by omega)))]
            have hsub : n - 1 - 1 = n - 2 := by omega
            rw [hsub]
  rw [hrewrite]
  congr 1
  have hfact : (n - 1).factorial * ∑ r ∈ Finset.Icc (n - 2) (p - j - 1), r.choose (n - 2) =
      (n - 1).factorial * (p - j).choose (n - 1) := by
    have hfac : (n - 1).factorial = (n - 1) * (n - 2).factorial := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, Nat.factorial_succ]
    calc (n - 1).factorial * ∑ r ∈ Finset.Icc (n - 2) (p - j - 1), r.choose (n - 2)
        = (n - 1) * ((n - 2).factorial *
            ∑ r ∈ Finset.Icc (n - 2) (p - j - 1), r.choose (n - 2)) := by
          rw [hfac, mul_assoc]
      _ = (n - 1) * ∑ r ∈ Finset.Icc (n - 2) (p - j - 1), r.descFactorial (n - 2) := by
          rw [Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun r _ ↦
            (Nat.descFactorial_eq_factorial_mul_choose r (n - 2)).symm
      _ = ((p - j - 1) + 1).descFactorial ((n - 2) + 1) := by
          have := sum_Icc_descFactorial (n - 2) (p - j - 1) (by omega)
          have h1 : (n - 2) + 1 = n - 1 := by omega
          simpa [h1] using this
      _ = (p - j).descFactorial (n - 1) := by
          congr 1 <;> omega
      _ = (n - 1).factorial * (p - j).choose (n - 1) :=
          Nat.descFactorial_eq_factorial_mul_choose (p - j) (n - 1)
  exact Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - 1)) hfact

/-- Real falling-factorial form of $\Lambda_{\mathcal{I}^+(n, p)}(j)$ for $n \ge 2$, $n \le p$,
and $1 \le j \le p - n + 1$: $\Lambda_{\mathcal{I}^+(n, p)}(j) = \frac{n}{(n - 1)!}
(p - j)_{n - 1}$. -/
theorem setMultCount_posGrid_real (n p j : ℕ) (hn : 2 ≤ n) (hp : n ≤ p)
    (hj1 : 1 ≤ j) (hjp : j ≤ p - n + 1) :
    (setMultCount (posGrid n p) j : ℝ) =
      (n : ℝ) / ((n - 1).factorial : ℝ) * (((p - j).descFactorial (n - 1) : ℕ) : ℝ) := by
  rw [setMultCount_posGrid n p j hn hp hj1 hjp]
  have hpos : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, eq_div_iff hpos]
  have hnat : n * (p - j).choose (n - 1) * (n - 1).factorial =
      n * (p - j).descFactorial (n - 1) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    ring
  exact_mod_cast hnat

/-- Degree-counting identity on $\mathcal{I}^+(n, p)$:
$\sum_{\xi \in \mathcal{I}^+(n, p)} |\xi|_1 =
\sum_{j = 1}^{p - n + 1} j \Lambda_{\mathcal{I}^+(n, p)}(j)$. -/
theorem sum_l1Norm_posGrid (n p : ℕ) :
    ∑ ξ ∈ posGrid n p, l1Norm ξ =
      ∑ j ∈ Finset.Icc 1 (p - n + 1), j * setMultCount (posGrid n p) j := by
  have hcoord : ∀ ξ ∈ posGrid n p,
      l1Norm ξ = ∑ j ∈ Finset.Icc 1 (p - n + 1), j * multCount ξ j := by
    intro ξ hξ
    have hmem := mem_posGrid.mp hξ
    rw [l1Norm]
    calc ∑ i : Fin n, ξ i
        = ∑ i : Fin n, ∑ j ∈ Finset.Icc 1 (p - n + 1), if ξ i = j then j else 0 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_ite_eq]
          have hi1 : 1 ≤ ξ i := hmem.1 i
          have hi2 : ξ i ≤ p - n + 1 := coord_le_sub_add_one_of_mem_posGrid hξ i
          simp [Finset.mem_Icc, hi1, hi2]
      _ = ∑ j ∈ Finset.Icc 1 (p - n + 1), ∑ i : Fin n, if ξ i = j then j else 0 :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 (p - n + 1), j * multCount ξ j := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [multCount, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
            smul_eq_mul, mul_comm]
  calc ∑ ξ ∈ posGrid n p, l1Norm ξ
      = ∑ ξ ∈ posGrid n p, ∑ j ∈ Finset.Icc 1 (p - n + 1), j * multCount ξ j :=
        Finset.sum_congr rfl hcoord
    _ = ∑ j ∈ Finset.Icc 1 (p - n + 1), ∑ ξ ∈ posGrid n p, j * multCount ξ j :=
        Finset.sum_comm
    _ = ∑ j ∈ Finset.Icc 1 (p - n + 1), j * setMultCount (posGrid n p) j := by
        refine Finset.sum_congr rfl fun j _ ↦ by rw [setMultCount, Finset.mul_sum]

/-- Closed-form sum of $\ell^1$ norms over $\mathcal{I}^+(n, p)$:
$\sum_{\xi \in \mathcal{I}^+(n, p)} |\xi|_1 = \frac{(p + 1)_{n + 1}}{(n + 1) (n - 1)!}$. -/
theorem sum_l1Norm_posGrid_real (n p : ℕ) (hn : 1 ≤ n) (hp : n ≤ p) :
    (∑ ξ ∈ posGrid n p, (l1Norm ξ : ℝ)) =
      (((p + 1).descFactorial (n + 1) : ℕ) : ℝ) / (((n + 1) * (n - 1).factorial : ℕ) : ℝ) := by
  have hnat : (n + 1) * (n - 1).factorial * ∑ ξ ∈ posGrid n p, l1Norm ξ =
      (p + 1).descFactorial (n + 1) := by
    rw [posGrid_eq_biUnion_posLevelSet,
      Finset.sum_biUnion ((pairwiseDisjoint_posLevelSet n).subset (Set.subset_univ _))]
    have hlevel : ∀ k ∈ Finset.Icc n p,
        ∑ ξ ∈ posLevelSet n k, l1Norm ξ = k * posLevelCard n k := by
      intro k _
      calc ∑ ξ ∈ posLevelSet n k, l1Norm ξ
          = ∑ _ξ ∈ posLevelSet n k, k :=
            Finset.sum_congr rfl fun ξ hξ ↦ (mem_posLevelSet.mp hξ).2
        _ = (posLevelSet n k).card * k := by simp
        _ = k * posLevelCard n k := by rw [posLevelCard, mul_comm]
    rw [Finset.sum_congr rfl hlevel]
    calc (n + 1) * (n - 1).factorial * ∑ k ∈ Finset.Icc n p, k * posLevelCard n k
        = (n + 1) * ∑ k ∈ Finset.Icc n p, (n - 1).factorial * (k * posLevelCard n k) := by
          rw [mul_assoc, Finset.mul_sum]
      _ = (n + 1) * ∑ k ∈ Finset.Icc n p, k.descFactorial n := by
          congr 1
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          rw [posLevelCard_eq_choose n k hn (by omega),
            ite_eq_left_iff.mpr (fun h ↦ False.elim (h hk.1))]
          have h1 : (n - 1).factorial * (k * (k - 1).choose (n - 1)) =
              k * ((k - 1).descFactorial (n - 1)) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
          rw [h1]
          have hk1 : k = (k - 1) + 1 := by omega
          have hn1 : n = (n - 1) + 1 := by omega
          conv_rhs => rw [hk1, hn1, Nat.succ_descFactorial_succ]
          rw [← hk1]
      _ = (p + 1).descFactorial (n + 1) := sum_Icc_descFactorial n p hp
  have hpos : (((n + 1) * (n - 1).factorial : ℕ) : ℝ) ≠ 0 := by
    have : 0 < (n + 1) * (n - 1).factorial := Nat.mul_pos (Nat.succ_pos n) (Nat.factorial_pos _)
    exact_mod_cast Nat.ne_of_gt this
  rw [eq_div_iff hpos, mul_comm]
  exact_mod_cast hnat

/-- Shifting every coordinate down by $1$ gives a bijection between $\mathcal{I}^+(n, p)$ and
$\mathcal{I}(n, p - n)$ (with $\kappa = 0$) whenever $n \le p$. -/
def posGridEquivSimplex (n p : ℕ) (hp : n ≤ p) :
    {ξ // ξ ∈ posGrid n p} ≃ {α // α ∈ nonnegGrid n 0 (p - n)} where
  toFun ξ :=
    ⟨fun i ↦ ξ.1 i - 1, by
      rw [mem_nonnegGrid]
      have hξ := mem_posGrid.mp ξ.2
      refine ⟨?_, fun i hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      have hsum : l1Norm (fun i ↦ ξ.1 i - 1) + n = l1Norm ξ.1 := by
        rw [l1Norm, l1Norm]
        calc ∑ i : Fin n, (ξ.1 i - 1) + n
            = ∑ i : Fin n, (ξ.1 i - 1) + ∑ _i : Fin n, 1 := by simp
          _ = ∑ i : Fin n, (ξ.1 i - 1 + 1) := (Finset.sum_add_distrib).symm
          _ = ∑ i : Fin n, ξ.1 i :=
              Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hξ.1 i)
      omega⟩
  invFun α :=
    ⟨fun i ↦ α.1 i + 1, by
      rw [mem_posGrid]
      have hα := mem_nonnegGrid.mp α.2
      refine ⟨fun i ↦ Nat.succ_pos _, ?_⟩
      have hsum : l1Norm (fun i ↦ α.1 i + 1) = l1Norm α.1 + n := by
        rw [l1Norm, l1Norm, Finset.sum_add_distrib]
        simp
      omega⟩
  left_inv ξ := by
    ext i
    exact Nat.sub_add_cancel ((mem_posGrid.mp ξ.2).1 i)
  right_inv α := by
    ext i
    exact Nat.add_sub_cancel (α.1 i) 1

@[simp]
lemma posGridEquivSimplex_apply (n p : ℕ) (hp : n ≤ p) (ξ : {ξ // ξ ∈ posGrid n p}) (i : Fin n) :
    (posGridEquivSimplex n p hp ξ).1 i = ξ.1 i - 1 := by
  rfl

@[simp]
lemma posGridEquivSimplex_symm_apply (n p : ℕ) (hp : n ≤ p)
    (α : {α // α ∈ nonnegGrid n 0 (p - n)}) (i : Fin n) :
    ((posGridEquivSimplex n p hp).symm α).1 i = α.1 i + 1 := by
  rfl

/-- Multiplicity count on the simplex $\mathcal{I}(n, d)$ (with $\kappa = 0$): for $n \ge 1$ and
$k \le d$, the total number of occurrences of $k$ across $\mathcal{I}(n, d)$ equals
$n \cdot |\mathcal{I}(n - 1, d - k)|$. -/
lemma setMultCount_nonnegGrid_zero (n d k : ℕ) (hn : 1 ≤ n) (hk : k ≤ d) :
    setMultCount (nonnegGrid n 0 d) k = n * (nonnegGrid (n - 1) 0 (d - k)).card := by
  rw [setMultCount]
  calc ∑ α ∈ nonnegGrid n 0 d, multCount α k
      = ∑ α ∈ nonnegGrid n 0 d, ∑ i : Fin n, if α i = k then 1 else 0 := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [multCount, Finset.card_filter]
    _ = ∑ i : Fin n, ∑ α ∈ nonnegGrid n 0 d, if α i = k then 1 else 0 := Finset.sum_comm
    _ = ∑ i : Fin n, ((nonnegGrid n 0 d).filter fun α ↦ α i = k).card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.card_filter]
    _ = ∑ _i : Fin n, (nonnegGrid (n - 1) 0 (d - k)).card := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases n with
        | zero => omega
        | succ n' =>
          have hsub : n' + 1 - 1 = n' := Nat.add_sub_cancel n' 1
          rw [hsub]
          refine Finset.card_bij (fun α _ ↦ fun r : Fin n' ↦ α (i.succAbove r)) ?_ ?_ ?_
          · intro α hα
            simp only [Finset.mem_filter, mem_nonnegGrid] at hα
            rw [mem_nonnegGrid]
            refine ⟨?_, fun _ hr ↦ False.elim (Nat.not_lt_zero _ hr)⟩
            have hsum : l1Norm α = α i + l1Norm (fun r : Fin n' ↦ α (i.succAbove r)) := by
              rw [l1Norm, l1Norm, Fin.sum_univ_succAbove α i]
            omega
          · intro α₁ hα₁ α₂ hα₂ heq
            simp only [Finset.mem_filter] at hα₁ hα₂
            ext l
            by_cases hli : l = i
            · rw [hli, hα₁.2, hα₂.2]
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hli
              exact congrFun heq r
          · intro β hβ
            rw [mem_nonnegGrid] at hβ
            refine ⟨Fin.insertNth i k β, ?_, ?_⟩
            · simp only [Finset.mem_filter, mem_nonnegGrid, Fin.insertNth_apply_same, and_true]
              refine ⟨?_, fun _ hr ↦ False.elim (Nat.not_lt_zero _ hr)⟩
              rw [l1Norm, Fin.sum_univ_succAbove _ i]
              simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
              have hβ_sum : ∑ r : Fin n', β r ≤ d - k := hβ.1
              omega
            · ext r; simp
    _ = n * (nonnegGrid (n - 1) 0 (d - k)).card := by simp

/-- Shifting coordinates relates multiplicity counts on $\mathcal{I}^+(n, p)$ and
$\mathcal{I}(n, p - n)$. -/
lemma setMultCount_posGrid_eq_simplex (n p k : ℕ) (hp : n ≤ p) :
    setMultCount (posGrid n p) (k + 1) = setMultCount (nonnegGrid n 0 (p - n)) k := by
  rw [setMultCount, setMultCount]
  refine Finset.sum_bij (fun ξ _ ↦ fun i ↦ ξ i - 1) ?_ ?_ ?_ ?_
  · intro ξ hξ
    exact (posGridEquivSimplex n p hp ⟨ξ, hξ⟩).2
  · intro ξ₁ hξ₁ ξ₂ hξ₂ heq
    ext i
    have h1 := (mem_posGrid.mp hξ₁).1 i
    have h2 := (mem_posGrid.mp hξ₂).1 i
    have hi := congrFun heq i
    omega
  · intro α hα
    refine ⟨fun i ↦ α i + 1, ((posGridEquivSimplex n p hp).symm ⟨α, hα⟩).2, ?_⟩
    ext i; simp
  · intro ξ hξ
    have hξp := (mem_posGrid.mp hξ).1
    rw [multCount, multCount]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hi := hξp i
    omega

/-- Recurrence for simplex multiplicity counts:
$\Lambda_{\mathcal{I}(n + 1, d)}(k) = |\mathcal{I}(n, d - k)| +
\sum_{r = 0}^{d - k} \Lambda_{\mathcal{I}(n, d - r)}(k)$ for $k \le d$. -/
lemma setMultCount_nonnegGrid_succ (n d k : ℕ) (hk : k ≤ d) :
    setMultCount (nonnegGrid (n + 1) 0 d) k =
      (nonnegGrid n 0 (d - k)).card +
        ∑ r ∈ Finset.range (d + 1), setMultCount (nonnegGrid n 0 (d - r)) k := by
  -- Partition `nonnegGrid (n + 1) 0 d` by its last coordinate `r = α (Fin.last n) ∈ range (d + 1)`.
  have hpart : nonnegGrid (n + 1) 0 d =
      (Finset.range (d + 1)).biUnion fun r ↦
        (nonnegGrid (n + 1) 0 d).filter fun α ↦ α (Fin.last n) = r := by
    ext α
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, mem_nonnegGrid]
    constructor
    · intro hα
      refine ⟨α (Fin.last n), Nat.lt_succ_of_le ((le_l1Norm α (Fin.last n)).trans hα.1), hα, rfl⟩
    · rintro ⟨_, _, hα, _⟩
      exact hα
  have hdisj : Set.PairwiseDisjoint (Finset.range (d + 1) : Set ℕ)
      (fun r ↦ (nonnegGrid (n + 1) 0 d).filter fun α ↦ α (Fin.last n) = r) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α ha hb
    simp only [Finset.mem_filter] at ha hb
    exact hab (ha.2.symm.trans hb.2)
  rw [hpart, setMultCount_biUnion _ _ hdisj]
  have hslice : ∀ r ∈ Finset.range (d + 1),
      setMultCount ((nonnegGrid (n + 1) 0 d).filter fun α ↦ α (Fin.last n) = r) k =
        (if r = k then (nonnegGrid n 0 (d - r)).card else 0) +
          setMultCount (nonnegGrid n 0 (d - r)) k := by
    intro r hr
    rw [Finset.mem_range] at hr
    rw [setMultCount, setMultCount]
    have hsplit_mult : ∀ α ∈ (nonnegGrid (n + 1) 0 d).filter (fun α ↦ α (Fin.last n) = r),
        multCount α k = (if r = k then 1 else 0) + multCount (fun i : Fin n ↦ α i.castSucc) k := by
      intro α hα
      simp only [Finset.mem_filter] at hα
      rw [multCount, multCount, Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc,
        hα.2, add_comm]
    rw [Finset.sum_congr rfl hsplit_mult, Finset.sum_add_distrib]
    have hbij_card :
        ((nonnegGrid (n + 1) 0 d).filter fun α ↦ α (Fin.last n) = r).card =
          (nonnegGrid n 0 (d - r)).card := by
      refine Finset.card_bij (fun α _ ↦ fun i : Fin n ↦ α i.castSucc) ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, mem_nonnegGrid] at hα
        rw [mem_nonnegGrid]
        refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
        have hsum : l1Norm α = l1Norm (fun i : Fin n ↦ α i.castSucc) + α (Fin.last n) := by
          rw [l1Norm, l1Norm, Fin.sum_univ_castSucc]
        omega
      · intro α₁ hα₁ α₂ hα₂ heq
        simp only [Finset.mem_filter] at hα₁ hα₂
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [hα₁.2, hα₂.2]
        · intro j; exact congrFun heq j
      · intro β hβ
        rw [mem_nonnegGrid] at hβ
        refine ⟨Fin.snoc β r, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_nonnegGrid, Fin.snoc_last, and_true]
          refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
          rw [l1Norm, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hβ_sum : ∑ i : Fin n, β i ≤ d - r := hβ.1
          omega
        · ext i; simp
    congr 1
    · rw [Finset.sum_const, smul_eq_mul, hbij_card]
      split_ifs <;> simp
    · refine Finset.sum_bij (fun α _ ↦ fun i : Fin n ↦ α i.castSucc) ?_ ?_ ?_ ?_
      · intro α hα
        simp only [Finset.mem_filter, mem_nonnegGrid] at hα
        rw [mem_nonnegGrid]
        refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
        have hsum : l1Norm α = l1Norm (fun i : Fin n ↦ α i.castSucc) + α (Fin.last n) := by
          rw [l1Norm, l1Norm, Fin.sum_univ_castSucc]
        omega
      · intro α₁ hα₁ α₂ hα₂ heq
        simp only [Finset.mem_filter] at hα₁ hα₂
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rw [hα₁.2, hα₂.2]
        · intro j; exact congrFun heq j
      · intro β hβ
        rw [mem_nonnegGrid] at hβ
        refine ⟨Fin.snoc β r, ?_, ?_⟩
        · simp only [Finset.mem_filter, mem_nonnegGrid, Fin.snoc_last, and_true]
          refine ⟨?_, fun _ h0 ↦ False.elim (Nat.not_lt_zero _ h0)⟩
          rw [l1Norm, Fin.sum_univ_castSucc]
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          have hβ_sum : ∑ i : Fin n, β i ≤ d - r := hβ.1
          omega
        · ext i; simp
      · intro α _; rfl
  rw [Finset.sum_congr rfl hslice, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

end Papers.arxiv_2208_09753

end
