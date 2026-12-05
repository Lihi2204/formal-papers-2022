module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Distinct Partitions and
   Some q-Binomial Summation Identities", arXiv:2206.05062 (v1),
   https://arxiv.org/abs/2206.05062. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.QBinomialPartition
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate

/-!
# Partition Counting Functions and Basic Identities (`arXiv:2206.05062v1`)

Defines the partition counting functions $P(n)$, $Q(n)$, $P(n, m)$, $Q(n, m)$, $P(n, m, p)$,
$P^*(n, m, p)$, $Q(n, m, p)$, $Q^*(n, m, p)$, $P_{\mathrm{most}}(n, p)$, and
$Q_{\mathrm{most}}(n, p)$ on canonical `Nat.Partition` carriers, together with their fundamental
recurrence, box-shift, staircase-shift, conjugation, and Gaussian polynomial ($q$-binomial)
coefficient identities.

## Main declarations
- `Papers.«arxiv-2206.05062».partCount`: total partitions $P(n)$ of $n$.
- `Papers.«arxiv-2206.05062».distinctPartCount`: partitions $Q(n)$ of $n$ into distinct parts.
- `Papers.«arxiv-2206.05062».exactPartCount`: partitions $P(n, m)$ of $n$ into $m$ parts.
- `Papers.«arxiv-2206.05062».exactDistinctPartCount`: partitions $Q(n, m)$ into $m$ distinct parts.
- `Papers.«arxiv-2206.05062».boundedExactPartCount`: partitions $P(n, m, p)$ into $m$ parts $\le p$.
- `Papers.«arxiv-2206.05062».boundedAtMostPartCount`: partitions $P^*(n, m, p)$ into $\le m$ parts
  $\le p$.
- `Papers.«arxiv-2206.05062».boundedExactDistinctPartCount`: partitions $Q(n, m, p)$ into $m$
  distinct parts $\le p$.
- `Papers.«arxiv-2206.05062».boundedAtMostDistinctPartCount`: partitions $Q^*(n, m, p)$ into
  $\le m$ distinct parts $\le p$.
- `Papers.«arxiv-2206.05062».maxPartCount`: partitions $P_{\mathrm{most}}(n, p)$ with parts $\le p$.
- `Papers.«arxiv-2206.05062».maxDistinctPartCount`: distinct partitions $Q_{\mathrm{most}}(n, p)$
  with parts $\le p$.
- `Papers.«arxiv-2206.05062».boundedAtMostPartCount_eq_boundedExactPartCount_succ`:
  $P^*(n, m, p) = P(n + m, m, p + 1)$.
- `Papers.«arxiv-2206.05062».boundedExactDistinctPartCount_eq_boundedExactPartCount`:
  $Q(n, m, p) = P(n - m(m-1)/2, m, p + 1 - m)$.
- `Papers.«arxiv-2206.05062».coeff_polyQBinom_eq_boundedAtMostPartCount`:
  $[X^n]\binom{m + p}{m}_X = P^*(n, m, p)$.

## Source correspondence
- `main.tex` (`arXiv:2206.05062v1`): Section 2 (`\label{pnmpsum}`
  Eq. (2.2), Definition 2.1 `\label{gaussdef}` Eq. (2.3), `\label{pstar}` Eq. (2.4),
  `\label{pnmpeq}` Eq. (2.5), `\label{symm}` Eq. (2.6)) and Section 3 (`\label{qnmpeq}` Eq. (3.1),
  Eq. (3.8), Eq. (3.11), and lines 302, 304, 310 for `boundedAtMostPartCount_eq_maxPartCount_of_le`,
  `boundedAtMostDistinctPartCount_eq_maxDistinctPartCount_of_le`, and
  `exactPartCount_add_eq_partCount`).
-/

public section

namespace Papers.arxiv_2206_05062

open Finset QAnalogue

/-! ### Partition Counting Functions -/

/-- Total number $P(n)$ of integer partitions of $n$. -/
noncomputable def partCount (n : ℕ) : ℕ :=
  Fintype.card (Nat.Partition n)

/-- Number $Q(n)$ of integer partitions of $n$ into distinct parts. -/
noncomputable def distinctPartCount (n : ℕ) : ℕ :=
  #(Nat.Partition.distincts n)

/-- Number $P(n, m)$ of integer partitions of $n$ into exactly $m$ parts. -/
noncomputable def exactPartCount (n m : ℕ) : ℕ :=
  #{μ : Nat.Partition n | μ.parts.card = m}

/-- Number $Q(n, m)$ of integer partitions of $n$ into exactly $m$ distinct parts. -/
noncomputable def exactDistinctPartCount (n m : ℕ) : ℕ :=
  #{μ ∈ Nat.Partition.distincts n | μ.parts.card = m}

/-- Number $P(n, m, p)$ of integer partitions of $n$ into exactly $m$ parts, each at most $p$. -/
noncomputable def boundedExactPartCount (n m p : ℕ) : ℕ :=
  #{μ : Nat.Partition n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p}

/-- Number $P^*(n, m, p)$ of integer partitions of $n$ into at most $m$ parts, each at most $p$. -/
noncomputable def boundedAtMostPartCount (n m p : ℕ) : ℕ :=
  #{μ : Nat.Partition n | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p}

/-- Number $Q(n, m, p)$ of integer partitions of $n$ into exactly $m$ distinct parts, each at
most $p$. -/
noncomputable def boundedExactDistinctPartCount (n m p : ℕ) : ℕ :=
  #{μ ∈ Nat.Partition.distincts n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p}

/-- Number $Q^*(n, m, p)$ of integer partitions of $n$ into at most $m$ distinct parts, each at
most $p$. -/
noncomputable def boundedAtMostDistinctPartCount (n m p : ℕ) : ℕ :=
  #{μ ∈ Nat.Partition.distincts n | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p}

/-- Number $P_{\mathrm{most}}(n, p)$ of integer partitions of $n$ with each part at most $p$. -/
noncomputable def maxPartCount (n p : ℕ) : ℕ :=
  #{μ : Nat.Partition n | ∀ x ∈ μ.parts, x ≤ p}

/-- Number $Q_{\mathrm{most}}(n, p)$ of integer partitions of $n$ into distinct parts with each
part at most $p$. -/
noncomputable def maxDistinctPartCount (n p : ℕ) : ℕ :=
  #{μ ∈ Nat.Partition.distincts n | ∀ x ∈ μ.parts, x ≤ p}

theorem partCount_def (n : ℕ) : partCount n = Fintype.card (Nat.Partition n) := by
  unfold partCount; rfl

theorem distinctPartCount_def (n : ℕ) : distinctPartCount n = #(Nat.Partition.distincts n) := by
  unfold distinctPartCount; rfl

theorem exactPartCount_def (n m : ℕ) :
    exactPartCount n m = #{μ : Nat.Partition n | μ.parts.card = m} := by
  unfold exactPartCount; rfl

theorem exactDistinctPartCount_def (n m : ℕ) :
    exactDistinctPartCount n m = #{μ ∈ Nat.Partition.distincts n | μ.parts.card = m} := by
  unfold exactDistinctPartCount; rfl

theorem boundedExactPartCount_def (n m p : ℕ) :
    boundedExactPartCount n m p =
      #{μ : Nat.Partition n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p} := by
  unfold boundedExactPartCount; rfl

theorem boundedAtMostPartCount_def (n m p : ℕ) :
    boundedAtMostPartCount n m p =
      #{μ : Nat.Partition n | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p} := by
  unfold boundedAtMostPartCount; rfl

theorem boundedExactDistinctPartCount_def (n m p : ℕ) :
    boundedExactDistinctPartCount n m p =
      #{μ ∈ Nat.Partition.distincts n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p} := by
  unfold boundedExactDistinctPartCount; rfl

theorem boundedAtMostDistinctPartCount_def (n m p : ℕ) :
    boundedAtMostDistinctPartCount n m p =
      #{μ ∈ Nat.Partition.distincts n | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p} := by
  unfold boundedAtMostDistinctPartCount; rfl

theorem maxPartCount_def (n p : ℕ) :
    maxPartCount n p = #{μ : Nat.Partition n | ∀ x ∈ μ.parts, x ≤ p} := by
  unfold maxPartCount; rfl

theorem maxDistinctPartCount_def (n p : ℕ) :
    maxDistinctPartCount n p = #{μ ∈ Nat.Partition.distincts n | ∀ x ∈ μ.parts, x ≤ p} := by
  unfold maxDistinctPartCount; rfl

/-! ### Basic Boundary and Vanishing Lemmas -/

private lemma card_le_of_partition {n : ℕ} (μ : Nat.Partition n) : μ.parts.card ≤ n := by
  calc
    μ.parts.card = (μ.parts.map fun _ ↦ (1 : ℕ)).sum := by simp
    _ ≤ (μ.parts.map id).sum := Multiset.sum_map_le_sum_map _ _ fun x hx ↦ μ.parts_pos hx
    _ = n := by simp [μ.parts_sum]

private lemma eq_of_perm_of_pairwise_ge :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → l₁.Pairwise (· ≥ ·) → l₂.Pairwise (· ≥ ·) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hperm, _, _ => absurd hperm.length_eq (by simp)
  | _ :: _, [], hperm, _, _ => absurd hperm.length_eq (by simp)
  | a :: s₁, b :: s₂, hperm, hp₁, hp₂ => by
    have ha : a ∈ b :: s₂ := hperm.mem_iff.mp List.mem_cons_self
    have hb : b ∈ a :: s₁ := hperm.mem_iff.mpr List.mem_cons_self
    have hab : b ≥ a := by
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp₂).1 a ha'
    have hba : a ≥ b := by
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact le_rfl
      · exact (List.pairwise_cons.mp hp₁).1 b hb'
    obtain rfl : a = b := le_antisymm hab hba
    congr 1
    exact eq_of_perm_of_pairwise_ge hperm.cons_inv
      (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2

private lemma sort_ge_of_pairwise {l : List ℕ} (hl : l.Pairwise (· ≥ ·)) :
    (l : Multiset ℕ).sort (· ≥ ·) = l :=
  eq_of_perm_of_pairwise_ge (Multiset.coe_eq_coe.mp (Multiset.sort_eq (l : Multiset ℕ) (· ≥ ·)))
    (Multiset.pairwise_sort (l : Multiset ℕ) (· ≥ ·)) hl

@[simp]
theorem partCount_zero : partCount 0 = 1 := by
  rw [partCount_def, Fintype.card_unique]

@[simp]
theorem distinctPartCount_zero : distinctPartCount 0 = 1 := by
  rw [distinctPartCount_def]
  have h : Nat.Partition.distincts 0 = Finset.univ := by
    ext μ; simp [Nat.Partition.distincts, Nat.Partition.partition_zero_parts]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp]
theorem exactPartCount_zero_left (m : ℕ) :
    exactPartCount 0 m = if m = 0 then 1 else 0 := by
  rw [exactPartCount_def]
  split_ifs with hm
  · subst hm
    have h : ({μ : Nat.Partition 0 | μ.parts.card = 0} : Finset (Nat.Partition 0)) =
        Finset.univ := by
      ext μ; simp [Nat.Partition.partition_zero_parts]
    rw [h, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _; simp [Nat.Partition.partition_zero_parts, Ne.symm hm]

@[simp]
theorem boundedExactPartCount_zero_left (m p : ℕ) :
    boundedExactPartCount 0 m p = if m = 0 then 1 else 0 := by
  rw [boundedExactPartCount_def]
  split_ifs with hm
  · subst hm
    have h : ({μ : Nat.Partition 0 | μ.parts.card = 0 ∧ ∀ x ∈ μ.parts, x ≤ p} :
        Finset (Nat.Partition 0)) = Finset.univ := by
      ext μ; simp [Nat.Partition.partition_zero_parts]
    rw [h, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _; simp [Nat.Partition.partition_zero_parts, Ne.symm hm]

@[simp]
theorem boundedAtMostPartCount_zero_left (m p : ℕ) : boundedAtMostPartCount 0 m p = 1 := by
  rw [boundedAtMostPartCount_def]
  have h : ({μ : Nat.Partition 0 | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p} :
      Finset (Nat.Partition 0)) = Finset.univ := by
    ext μ; simp [Nat.Partition.partition_zero_parts]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp]
theorem boundedExactDistinctPartCount_zero_left (m p : ℕ) :
    boundedExactDistinctPartCount 0 m p = if m = 0 then 1 else 0 := by
  rw [boundedExactDistinctPartCount_def]
  split_ifs with hm
  · subst hm
    have h : ({μ ∈ Nat.Partition.distincts 0 | μ.parts.card = 0 ∧ ∀ x ∈ μ.parts, x ≤ p} :
        Finset (Nat.Partition 0)) = Finset.univ := by
      ext μ; simp [Nat.Partition.distincts, Nat.Partition.partition_zero_parts]
    rw [h, Finset.card_univ, Fintype.card_unique]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _; simp [Nat.Partition.partition_zero_parts, Ne.symm hm]

@[simp]
theorem boundedAtMostDistinctPartCount_zero_left (m p : ℕ) :
    boundedAtMostDistinctPartCount 0 m p = 1 := by
  rw [boundedAtMostDistinctPartCount_def]
  have h : ({μ ∈ Nat.Partition.distincts 0 | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p} :
      Finset (Nat.Partition 0)) = Finset.univ := by
    ext μ; simp [Nat.Partition.distincts, Nat.Partition.partition_zero_parts]
  rw [h, Finset.card_univ, Fintype.card_unique]

@[simp]
theorem boundedExactPartCount_zero_mid (n p : ℕ) :
    boundedExactPartCount n 0 p = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hn), boundedExactPartCount_def,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _ h
    have h0 : μ.parts = 0 := Multiset.card_eq_zero.mp h.1
    have hsum := μ.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega

@[simp]
theorem boundedExactDistinctPartCount_zero_mid (n p : ℕ) :
    boundedExactDistinctPartCount n 0 p = if n = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_gt hn),
      boundedExactDistinctPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _ h
    have h0 : μ.parts = 0 := Multiset.card_eq_zero.mp h.1
    have hsum := μ.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega

@[simp]
theorem boundedExactPartCount_zero_right (n m : ℕ) :
    boundedExactPartCount n m 0 = if n = 0 ∧ m = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.ne_of_gt hn), boundedExactPartCount_def,
      Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _ h
    have h0 : μ.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := μ.parts_pos hx; have := h.2 x hx; omega
    have hsum := μ.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega

@[simp]
theorem boundedExactDistinctPartCount_zero_right (n m : ℕ) :
    boundedExactDistinctPartCount n m 0 = if n = 0 ∧ m = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.ne_of_gt hn),
      boundedExactDistinctPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro μ _ h
    have h0 : μ.parts = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have := μ.parts_pos hx; have := h.2 x hx; omega
    have hsum := μ.parts_sum
    rw [h0, Multiset.sum_zero] at hsum
    omega

/-- There are no partitions of $n$ into $m$ parts bounded by $p$ when $n < m$. -/
theorem boundedExactPartCount_eq_zero_of_lt {n m : ℕ} (h : n < m) (p : ℕ) :
    boundedExactPartCount n m p = 0 := by
  rw [boundedExactPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro μ _ hμ
  have := card_le_of_partition μ
  omega

/-- There are no partitions of $n$ into $m$ distinct parts bounded by $p$ when $n < m$. -/
theorem boundedExactDistinctPartCount_eq_zero_of_lt {n m : ℕ} (h : n < m) (p : ℕ) :
    boundedExactDistinctPartCount n m p = 0 := by
  rw [boundedExactDistinctPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro μ _ hμ
  have := card_le_of_partition μ
  omega

/-- There are no partitions of $n$ into $m$ parts when $n < m$. -/
theorem exactPartCount_eq_zero_of_lt {n m : ℕ} (h : n < m) : exactPartCount n m = 0 := by
  rw [exactPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro μ _ hμ
  have := card_le_of_partition μ
  omega

/-- There are no partitions of $n$ into $m$ distinct parts when $n < m$. -/
theorem exactDistinctPartCount_eq_zero_of_lt {n m : ℕ} (h : n < m) :
    exactDistinctPartCount n m = 0 := by
  rw [exactDistinctPartCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro μ _ hμ
  have := card_le_of_partition μ
  omega

/-- When $n \le p$, every part is automatically at most $p$, so $P(n, m, p) = P(n, m)$. -/
theorem boundedExactPartCount_eq_exactPartCount_of_le {n m p : ℕ} (h : n ≤ p) :
    boundedExactPartCount n m p = exactPartCount n m := by
  rw [boundedExactPartCount_def, exactPartCount_def]
  congr 1; ext μ; simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  intro _ x hx
  exact le_trans (Nat.Partition.le_of_mem_parts hx) h

/-- When $n \le p$, every part is automatically at most $p$, so $Q(n, m, p) = Q(n, m)$. -/
theorem boundedExactDistinctPartCount_eq_exactDistinctPartCount_of_le {n m p : ℕ} (h : n ≤ p) :
    boundedExactDistinctPartCount n m p = exactDistinctPartCount n m := by
  rw [boundedExactDistinctPartCount_def, exactDistinctPartCount_def]
  congr 1; ext μ; simp only [mem_filter, and_congr_right_iff, and_iff_left_iff_imp]
  intro _ _ x hx
  exact le_trans (Nat.Partition.le_of_mem_parts hx) h

/-- When $n \le p$, $P_{\mathrm{most}}(n, p) = P(n)$. -/
theorem maxPartCount_eq_partCount_of_le {n p : ℕ} (h : n ≤ p) :
    maxPartCount n p = partCount n := by
  rw [maxPartCount_def, partCount_def]
  have hset : ({μ : Nat.Partition n | ∀ x ∈ μ.parts, x ≤ p} : Finset (Nat.Partition n)) =
      Finset.univ := by
    ext μ; simp only [mem_filter, mem_univ, true_and, iff_true]
    intro x hx; exact le_trans (Nat.Partition.le_of_mem_parts hx) h
  rw [hset, Finset.card_univ]

/-- When $n \le p$, $Q_{\mathrm{most}}(n, p) = Q(n)$. -/
theorem maxDistinctPartCount_eq_distinctPartCount_of_le {n p : ℕ} (h : n ≤ p) :
    maxDistinctPartCount n p = distinctPartCount n := by
  rw [maxDistinctPartCount_def, distinctPartCount_def]
  congr 1; ext μ; simp only [mem_filter, and_iff_left_iff_imp]
  intro _ x hx
  exact le_trans (Nat.Partition.le_of_mem_parts hx) h

/-- When $n \le m$, any partition of $n$ has at most $m$ parts, so
$P^*(n, m, p) = P_{\mathrm{most}}(n, p)$. -/
theorem boundedAtMostPartCount_eq_maxPartCount_of_le {n m p : ℕ} (h : n ≤ m) :
    boundedAtMostPartCount n m p = maxPartCount n p := by
  rw [boundedAtMostPartCount_def, maxPartCount_def]
  congr 1; ext μ; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  exact le_trans (card_le_of_partition μ) h

/-- When $n \le m$, any distinct partition of $n$ has at most $m$ parts, so
$Q^*(n, m, p) = Q_{\mathrm{most}}(n, p)$. -/
theorem boundedAtMostDistinctPartCount_eq_maxDistinctPartCount_of_le {n m p : ℕ} (h : n ≤ m) :
    boundedAtMostDistinctPartCount n m p = maxDistinctPartCount n p := by
  rw [boundedAtMostDistinctPartCount_def, maxDistinctPartCount_def]
  congr 1; ext μ; simp only [mem_filter, and_congr_right_iff, and_iff_right_iff_imp]
  intro _ _
  exact le_trans (card_le_of_partition μ) h

/-! ### Basic Recurrence and Gaussian Polynomial Identities -/

/-- Decomposition of partitions with at most $m$ parts by exact part count:
$P^*(n, m, p) = \sum_{k=0}^m P(n, k, p)$. -/
theorem boundedAtMostPartCount_eq_sum_boundedExactPartCount (n m p : ℕ) :
    boundedAtMostPartCount n m p = ∑ k ∈ Finset.Icc 0 m, boundedExactPartCount n k p := by
  rw [boundedAtMostPartCount_def]
  have hpart : ({μ : Nat.Partition n | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p} :
      Finset (Nat.Partition n)) =
      (Finset.Icc 0 m).biUnion fun k ↦
        ({μ : Nat.Partition n | μ.parts.card = k ∧ ∀ x ∈ μ.parts, x ≤ p} :
          Finset (Nat.Partition n)) := by
    ext μ; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc, zero_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨μ.parts.card, h1, rfl, h2⟩
    · rintro ⟨k, hk, rfl, h2⟩; exact ⟨hk, h2⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro μ hμi hμj
    simp only [mem_filter] at hμi hμj
    exact hij (hμi.2.1.symm.trans hμj.2.1)

/-- Decomposition of distinct partitions with at most $m$ parts by exact part count:
$Q^*(n, m, p) = \sum_{k=0}^m Q(n, k, p)$. -/
theorem boundedAtMostDistinctPartCount_eq_sum_boundedExactDistinctPartCount (n m p : ℕ) :
    boundedAtMostDistinctPartCount n m p =
      ∑ k ∈ Finset.Icc 0 m, boundedExactDistinctPartCount n k p := by
  rw [boundedAtMostDistinctPartCount_def]
  have hpart : ({μ ∈ Nat.Partition.distincts n | μ.parts.card ≤ m ∧ ∀ x ∈ μ.parts, x ≤ p} :
      Finset (Nat.Partition n)) =
      (Finset.Icc 0 m).biUnion fun k ↦
        ({μ ∈ Nat.Partition.distincts n | μ.parts.card = k ∧ ∀ x ∈ μ.parts, x ≤ p} :
          Finset (Nat.Partition n)) := by
    ext μ; simp only [mem_filter, mem_biUnion, mem_Icc, zero_le, true_and]
    constructor
    · rintro ⟨hd, h1, h2⟩; exact ⟨μ.parts.card, h1, hd, rfl, h2⟩
    · rintro ⟨k, hk, hd, rfl, h2⟩; exact ⟨hd, hk, h2⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ rfl
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro μ hμi hμj
    simp only [mem_filter] at hμi hμj
    exact hij (hμi.2.1.symm.trans hμj.2.1)

private lemma qBinom_mul_qPochhammer_eq_qPochhammer_shift {R : Type*} [CommRing R]
    (q : R) (m p : ℕ) :
    qBinom q (m + p) m * qPochhammer q q m = qPochhammer (q ^ (p + 1)) q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have habs : qBinom q (m + p + 1) (m + 1) * qInt q (m + 1) =
        qInt q (m + p + 1) * qBinom q (m + p) m :=
      qBinom_succ_mul_qInt q (m + p) m
    have hexp : q ^ (m + p + 1) = q ^ (p + 1) * q ^ m := by
      rw [← pow_add, show m + p + 1 = p + 1 + m by omega]
    calc
      qBinom q (m + 1 + p) (m + 1) * qPochhammer q q (m + 1)
          = qBinom q (m + p + 1) (m + 1) * (qPochhammer q q m * (1 - q ^ (m + 1))) := by
            rw [show m + 1 + p = m + p + 1 by omega, qPochhammer_succ_right]
            ring
      _ = (qBinom q (m + p + 1) (m + 1) * qInt q (m + 1)) * ((1 - q) * qPochhammer q q m) := by
          rw [← one_sub_mul_qInt]
          ring
      _ = (1 - q) * qInt q (m + p + 1) * (qBinom q (m + p) m * qPochhammer q q m) := by
          rw [habs]
          ring
      _ = (1 - q ^ (m + p + 1)) * qPochhammer (q ^ (p + 1)) q m := by
          rw [one_sub_mul_qInt, ih]
      _ = qPochhammer (q ^ (p + 1)) q (m + 1) := by
          rw [hexp, mul_comm, qPochhammer_succ_right, pow_succ']

/-- Product formula for the Gaussian ($q$-binomial) coefficient
$\binom{m + p}{m}_q = \prod_{j=1}^m \frac{1 - q^{p+j}}{1 - q^j}$ in any field `K`
where $q^j \ne 1$ for $1 \le j \le m$. -/
theorem qBinom_eq_prod_Icc {K : Type*} [Field K] (q : K) (m p : ℕ)
    (hq : ∀ j ∈ Finset.Icc 1 m, q ^ j ≠ 1) :
    qBinom q (m + p) m = ∏ j ∈ Finset.Icc 1 m, (1 - q ^ (p + j)) / (1 - q ^ j) := by
  have hden : (∏ j ∈ Finset.Icc 1 m, (1 - q ^ j)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (Ne.symm (hq j hj))
  rw [Finset.prod_div_distrib, eq_div_iff hden]
  have hpoch_m : ∏ j ∈ Finset.Icc 1 m, (1 - q ^ j) = qPochhammer q q m :=
    (qPochhammer_self_eq_prod_Icc q m).symm
  have hpoch_p : ∏ j ∈ Finset.Icc 1 m, (1 - q ^ (p + j)) =
      ∏ k ∈ Finset.range m, (1 - q ^ (p + 1) * q ^ k) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring_nf
  rw [hpoch_m, hpoch_p, ← qPochhammer_def]
  exact qBinom_mul_qPochhammer_eq_qPochhammer_shift q m p

/-- Generating-polynomial interpretation of the Gaussian coefficient over any semiring `R`:
$[X^n] \binom{m + p}{m}_X = P^*(n, m, p)$. -/
theorem coeff_polyQBinom_eq_boundedAtMostPartCount (R : Type*) [Semiring R] (n m p : ℕ) :
    (polyQBinom R (m + p) m).coeff n = (boundedAtMostPartCount n m p : R) := by
  rw [add_comm m p, coeff_polyQBinom_eq_card_rectPartitions, card_rectPartitions_eq_card_partition,
    boundedAtMostPartCount_def]

/-- Box-shift bijection adding $1$ to each of $m$ parts:
$P^*(n, m, p) = P(n + m, m, p + 1)$. -/
theorem boundedAtMostPartCount_eq_boundedExactPartCount_succ (n m p : ℕ) :
    boundedAtMostPartCount n m p = boundedExactPartCount (n + m) m (p + 1) := by
  rw [boundedAtMostPartCount_def, ← card_rectPartitions_eq_card_partition,
    boundedExactPartCount_def, ← Fintype.card_coe (rectPartitions m p n), ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun lam ↦
        let hlam := mem_rectPartitions_iff.mp lam.2
        have hsum : (↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1) : Multiset ℕ).sum = n + m := by
          rw [Multiset.sum_coe, List.sum_ofFn, Finset.sum_add_distrib, hlam.2.2,
            Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
        have hfilt_ms : (↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1) : Multiset ℕ).filter (· ≠ 0) =
            ↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1) := by
          rw [Multiset.filter_eq_self]
          intro x hx
          simp only [Multiset.mem_coe, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx
          exact Nat.succ_ne_zero _
        ⟨Nat.Partition.ofSums (n + m) (↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1)) hsum,
          ⟨by simp [hfilt_ms],
           fun x hx ↦ by
            simp only [Nat.Partition.ofSums_parts, hfilt_ms, Multiset.mem_coe,
              List.mem_ofFn] at hx
            obtain ⟨i, rfl⟩ := hx
            exact Nat.succ_le_succ (hlam.2.1 i)⟩⟩
      invFun := fun μ ↦
        let D := YoungDiagram.ofPartition μ.1
        ⟨fun i : Fin m ↦ D.rowLen i - 1, mem_rectPartitions_iff.mpr
          ⟨fun _ _ h ↦ Nat.sub_le_sub_right (D.rowLen_anti _ _ h) 1,
           fun i ↦ by
            dsimp only
            rcases Nat.eq_zero_or_pos (D.rowLen i) with h0 | hpos
            · simp [h0]
            · have hcol : (i : ℕ) < D.colLen 0 :=
                YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
              have hmem : D.rowLen i ∈ μ.1.parts := by
                rw [← Multiset.mem_sort (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
                  ← YoungDiagram.get_rowLens (h := by rwa [YoungDiagram.length_rowLens])]
                exact List.getElem_mem (by rwa [YoungDiagram.length_rowLens])
              have hle := μ.2.2 _ hmem
              omega,
           by
            have hcol : D.colLen 0 = m := by rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.2.1
            have hpos : ∀ i : Fin m, 1 ≤ D.rowLen i := fun i ↦
              YoungDiagram.mem_iff_lt_rowLen.mp
                (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [hcol]; exact i.2))
            have hsum_row : ∑ i : Fin m, D.rowLen i = n + m := by
              rw [Fin.sum_univ_eq_sum_range (fun i ↦ D.rowLen i) m,
                ← YoungDiagram.card_eq_sum_range_rowLen D (le_of_eq hcol),
                YoungDiagram.card_ofPartition]
            have hsum_add : (∑ i : Fin m, (D.rowLen i - 1)) + m = n + m := by
              calc
                (∑ i : Fin m, (D.rowLen i - 1)) + m
                    = ∑ i : Fin m, ((D.rowLen i - 1) + 1) := by
                      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
                        mul_one]
                _ = ∑ i : Fin m, D.rowLen i :=
                      Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
                _ = n + m := hsum_row
            dsimp only
            omega⟩⟩
      left_inv := fun lam ↦ by
        ext1; funext i; dsimp only
        have hlam := mem_rectPartitions_iff.mp lam.2
        have hfilt_ms : (↑(List.ofFn fun j : Fin m ↦ lam.1 j + 1) : Multiset ℕ).filter (· ≠ 0) =
            ↑(List.ofFn fun j : Fin m ↦ lam.1 j + 1) := by
          rw [Multiset.filter_eq_self]
          intro x hx
          simp only [Multiset.mem_coe, List.mem_ofFn] at hx
          obtain ⟨j, rfl⟩ := hx
          exact Nat.succ_ne_zero _
        have hpair : (List.ofFn fun j : Fin m ↦ lam.1 j + 1).Pairwise (· ≥ ·) :=
          List.pairwise_ofFn.mpr fun a b hab ↦ Nat.add_le_add_right (hlam.1 (le_of_lt hab)) 1
        rw [YoungDiagram.rowLen_ofPartition]
        simp only [Nat.Partition.ofSums_parts]
        rw [hfilt_ms, sort_ge_of_pairwise hpair]
        simp
      right_inv := fun μ ↦ by
        apply Subtype.ext; apply Nat.Partition.ext; dsimp only
        have hcol : (YoungDiagram.ofPartition μ.1).colLen 0 = m := by
          rw [YoungDiagram.colLen_zero_ofPartition]; exact μ.2.1
        have hpos : ∀ i : Fin m, 1 ≤ (YoungDiagram.ofPartition μ.1).rowLen i := fun i ↦
          YoungDiagram.mem_iff_lt_rowLen.mp
            (YoungDiagram.mem_iff_lt_colLen.mpr (by rw [hcol]; exact i.2))
        have heq_fn : (fun i : Fin m ↦ (YoungDiagram.ofPartition μ.1).rowLen i - 1 + 1) =
            fun i : Fin m ↦ (YoungDiagram.ofPartition μ.1).rowLen i :=
          funext fun i ↦ Nat.sub_add_cancel (hpos i)
        simp only [Nat.Partition.ofSums_parts, heq_fn]
        have hfilt_ms :
            (↑(List.ofFn fun i : Fin m ↦ (YoungDiagram.ofPartition μ.1).rowLen i) :
              Multiset ℕ).filter (· ≠ 0) =
            ↑(List.ofFn fun i : Fin m ↦ (YoungDiagram.ofPartition μ.1).rowLen i) := by
          rw [Multiset.filter_eq_self]
          intro x hx
          simp only [Multiset.mem_coe, List.mem_ofFn] at hx
          obtain ⟨i, rfl⟩ := hx
          exact Nat.ne_of_gt (hpos i)
        rw [hfilt_ms]
        have hlist : List.ofFn (fun i : Fin m ↦ (YoungDiagram.ofPartition μ.1).rowLen i) =
            (YoungDiagram.ofPartition μ.1).rowLens := by
          apply List.ext_getElem
          · simp [μ.2.1]
          · intro idx h1 h2
            simp only [List.getElem_ofFn, YoungDiagram.rowLen_ofPartition,
              YoungDiagram.rowLens_ofPartition_eq_sort_parts]
            exact List.getD_eq_getElem _ _
              (by rwa [YoungDiagram.rowLens_ofPartition_eq_sort_parts] at h2)
        rw [hlist, YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.sort_eq] }

/-- Symmetry of the $q$-binomial coefficient over any semiring `R`:
$\binom{m + p}{m}_q = \binom{m + p}{p}_q$. -/
theorem qBinom_symm {R : Type*} [Semiring R] (q : R) (m p : ℕ) :
    qBinom q (m + p) m = qBinom q (m + p) p := by
  have h := qBinom_sub_self q (Nat.le_add_right m p)
  rw [Nat.add_sub_cancel_left] at h
  exact h.symm

/-! ### Distinct Partition and Conjugation Identities -/

private def distinctBoundedEquivStrictRect {n m p : ℕ} (hmn : m ≤ n) (hp : 1 ≤ p) :
    ↥({μ ∈ Nat.Partition.distincts n | μ.parts.card = m ∧ ∀ x ∈ μ.parts, x ≤ p}) ≃
      strictRectPartitions m (p - 1) (n - m) where
  toFun μ :=
    have hμ := Finset.mem_filter.mp μ.2
    have hnodup_ms : μ.1.parts.Nodup := (Finset.mem_filter.mp hμ.1).2
    have hlen : (μ.1.parts.sort (· ≥ ·)).length = m := by simp [hμ.2.1]
    have hnodup : (μ.1.parts.sort (· ≥ ·)).Nodup :=
      Multiset.coe_nodup.mp (by simpa using hnodup_ms)
    have hpair : (μ.1.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
    have hmem : ∀ i : Fin m, (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) ∈ μ.1.parts := fun i ↦
      (Multiset.mem_sort _).mp (List.getElem_mem (by omega))
    have hpos : ∀ i : Fin m, 1 ≤ (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) := fun i ↦
      μ.1.parts_pos (hmem i)
    ⟨fun i : Fin m ↦ (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) - 1, mem_strictRectPartitions_iff.mpr
      ⟨fun i j hij ↦ by
        dsimp only
        have hge : (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) ≥
            (μ.1.parts.sort (· ≥ ·))[j.1]'(by omega) :=
          (List.pairwise_iff_getElem.mp hpair) i.1 j.1 (by omega) (by omega) hij
        have hne : (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) ≠
            (μ.1.parts.sort (· ≥ ·))[j.1]'(by omega) := fun heq ↦
          Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnodup).mp heq)
        have := hpos j
        omega,
       fun i ↦ by
        dsimp only
        have hle := hμ.2.2 _ (hmem i)
        omega,
       by
        dsimp only
        have hsum_L : ∑ i : Fin m, (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) = n := by
          have hfin : ∑ i : Fin m, (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) =
              ∑ i : Fin (μ.1.parts.sort (· ≥ ·)).length, (μ.1.parts.sort (· ≥ ·))[i.1] := by
            refine Finset.sum_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
          have hms_sum : (↑(μ.1.parts.sort (· ≥ ·)) : Multiset ℕ).sum = n := by
            simpa using μ.1.parts_sum
          rw [hfin, Fin.sum_univ_getElem, ← Multiset.sum_coe, hms_sum]
        have hsum_add : (∑ i : Fin m, ((μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) - 1)) + m = n := by
          calc
            (∑ i : Fin m, ((μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) - 1)) + m
                = ∑ i : Fin m, (((μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) - 1) + 1) := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
                    mul_one]
            _ = ∑ i : Fin m, (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) :=
                  Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hpos i)
            _ = n := hsum_L
        omega⟩⟩
  invFun lam :=
    let hlam := mem_strictRectPartitions_iff.mp lam.2
    have hsum : (↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1) : Multiset ℕ).sum = n := by
      rw [Multiset.sum_coe, List.sum_ofFn, Finset.sum_add_distrib, hlam.2.2,
        Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, Nat.sub_add_cancel hmn]
    have hfilt_ms : (↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1) : Multiset ℕ).filter (· ≠ 0) =
        ↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1) := by
      rw [Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_coe, List.mem_ofFn] at hx
      obtain ⟨i, rfl⟩ := hx
      exact Nat.succ_ne_zero _
    have hnodup : (↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1) : Multiset ℕ).Nodup := by
      rw [Multiset.coe_nodup, List.nodup_ofFn]
      intro i j heq
      exact hlam.1.injective (Nat.succ.inj heq)
    ⟨Nat.Partition.ofSums n (↑(List.ofFn fun i : Fin m ↦ lam.1 i + 1)) hsum,
      Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hfilt_ms] using hnodup⟩,
         ⟨by simp [hfilt_ms],
          fun x hx ↦ by
            simp only [Nat.Partition.ofSums_parts, hfilt_ms, Multiset.mem_coe,
              List.mem_ofFn] at hx
            obtain ⟨i, rfl⟩ := hx
            have hle := hlam.2.1 i
            omega⟩⟩⟩
  left_inv μ := by
    apply Subtype.ext; apply Nat.Partition.ext; dsimp only
    have hμ := Finset.mem_filter.mp μ.2
    have hlen : (μ.1.parts.sort (· ≥ ·)).length = m := by simp [hμ.2.1]
    have hpos : ∀ i : Fin m, 1 ≤ (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) := fun i ↦
      μ.1.parts_pos ((Multiset.mem_sort _).mp (List.getElem_mem (by omega)))
    have hL' : (List.ofFn fun i : Fin m ↦ (μ.1.parts.sort (· ≥ ·))[i.1]'(by omega) - 1 + 1) =
        μ.1.parts.sort (· ≥ ·) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro idx h1 h2
        simp only [List.getElem_ofFn]
        exact Nat.sub_add_cancel (hpos ⟨idx, by omega⟩)
    simp only [Nat.Partition.ofSums_parts, hL']
    have hfilt : (↑(μ.1.parts.sort (· ≥ ·)) : Multiset ℕ).filter (· ≠ 0) =
        ↑(μ.1.parts.sort (· ≥ ·)) := by
      rw [Multiset.filter_eq_self]
      intro x hx
      exact Nat.ne_of_gt (μ.1.parts_pos ((Multiset.mem_sort _).mp hx))
    rw [hfilt, Multiset.sort_eq]
  right_inv lam := by
    ext1; funext i; dsimp only
    have hlam := mem_strictRectPartitions_iff.mp lam.2
    have hfilt_ms : (↑(List.ofFn fun j : Fin m ↦ lam.1 j + 1) : Multiset ℕ).filter (· ≠ 0) =
        ↑(List.ofFn fun j : Fin m ↦ lam.1 j + 1) := by
      rw [Multiset.filter_eq_self]
      intro x hx
      simp only [Multiset.mem_coe, List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact Nat.succ_ne_zero _
    have hpair : (List.ofFn fun j : Fin m ↦ lam.1 j + 1).Pairwise (· ≥ ·) :=
      List.pairwise_ofFn.mpr fun a b hab ↦ Nat.add_le_add_right (hlam.1.antitone (le_of_lt hab)) 1
    simp only [Nat.Partition.ofSums_parts, hfilt_ms, sort_ge_of_pairwise hpair,
      List.getElem_ofFn, Nat.add_sub_cancel]

/-- Staircase-shift bijection relating distinct and unrestricted bounded partitions:
$Q(n, m, p) = P(n - m(m-1)/2, m, p + 1 - m)$. -/
theorem boundedExactDistinctPartCount_eq_boundedExactPartCount (n m p : ℕ) :
    boundedExactDistinctPartCount n m p =
      boundedExactPartCount (n - m * (m - 1) / 2) m (p + 1 - m) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rcases eq_or_ne p 0 with rfl | hp0
    · rw [boundedExactDistinctPartCount_zero_right,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hm0,
        show 0 + 1 - m = 0 by omega, boundedExactPartCount_zero_right,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hm0]
    · by_cases hmn : m ≤ n
      · rw [boundedExactDistinctPartCount_def, ← Fintype.card_coe,
          Fintype.card_congr (distinctBoundedEquivStrictRect hmn (Nat.one_le_iff_ne_zero.mpr hp0)),
          Fintype.card_coe, card_strictRectPartitions_eq_ite]
        have htri_succ : m * (m + 1) / 2 = m * (m - 1) / 2 + m := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          rw [Nat.succ_eq_add_one, Nat.add_sub_cancel]
          have : (k + 1) * (k + 1 + 1) = (k + 1) * k + 2 * (k + 1) := by ring
          omega
        set t := m * (m - 1) / 2
        split_ifs with h
        · have h1 : m - 1 ≤ p - 1 := h.1
          have h2 : t ≤ n - m := h.2
          have hsub1 : n - m - t = n - m * (m + 1) / 2 := by omega
          have hsub2 : p - 1 - (m - 1) = p - m := by omega
          rw [hsub1, hsub2, card_rectPartitions_eq_card_partition, ← boundedAtMostPartCount_def,
            boundedAtMostPartCount_eq_boundedExactPartCount_succ]
          have hadd1 : n - m * (m + 1) / 2 + m = n - t := by omega
          have hadd2 : p - m + 1 = p + 1 - m := by omega
          rw [hadd1, hadd2]
        · rw [not_and_or, not_le, not_le] at h
          rcases h with hlt_p | hlt_n
          · have hpz : p + 1 - m = 0 := by omega
            rw [hpz, boundedExactPartCount_zero_right,
              ite_eq_right_iff.mpr fun h0 ↦ absurd h0.2 hm0]
          · have hlt : n - t < m := by
              have hsub : n - m + m = n := Nat.sub_add_cancel hmn
              omega
            rw [boundedExactPartCount_eq_zero_of_lt hlt]
      · push Not at hmn
        rw [boundedExactDistinctPartCount_eq_zero_of_lt hmn,
          boundedExactPartCount_eq_zero_of_lt (by omega : n - m * (m - 1) / 2 < m)]

private lemma rowLen_zero_le_iff_forall_le {n p : ℕ} (μ : Nat.Partition n) :
    (YoungDiagram.ofPartition μ).rowLen 0 ≤ p ↔ ∀ x ∈ μ.parts, x ≤ p := by
  constructor
  · intro h0 x hx
    have hmem : x ∈ (YoungDiagram.ofPartition μ).rowLens := by
      rw [YoungDiagram.rowLens_ofPartition_eq_sort_parts, Multiset.mem_sort]
      exact hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hmem
    rw [YoungDiagram.get_rowLens]
    exact le_trans ((YoungDiagram.ofPartition μ).rowLen_anti _ _ (Nat.zero_le k)) h0
  · intro hall
    rcases Nat.eq_zero_or_pos ((YoungDiagram.ofPartition μ).rowLen 0) with h0 | hpos
    · omega
    · have hlt : 0 < (YoungDiagram.ofPartition μ).rowLens.length := by
        rw [YoungDiagram.length_rowLens]
        exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hpos)
      have hmem : (YoungDiagram.ofPartition μ).rowLen 0 ∈ μ.parts := by
        rw [← Multiset.mem_sort (· ≥ ·), ← YoungDiagram.rowLens_ofPartition_eq_sort_parts,
          ← YoungDiagram.get_rowLens (h := hlt)]
        exact List.getElem_mem hlt
      exact hall _ hmem

private lemma maxPartCount_eq_boundedAtMostPartCount_swap (n p : ℕ) :
    maxPartCount n p = boundedAtMostPartCount n p n := by
  rw [maxPartCount_def, boundedAtMostPartCount_def, ← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun μ ↦
        ⟨μ.1.conjugate,
          ⟨by
            rw [Nat.Partition.conjugate_parts, Multiset.coe_card, YoungDiagram.length_rowLens,
              YoungDiagram.colLen_transpose]
            exact (rowLen_zero_le_iff_forall_le μ.1).mpr μ.2,
           fun x hx ↦ Nat.Partition.le_of_mem_parts hx⟩⟩
      invFun := fun ν ↦
        ⟨ν.1.conjugate, (rowLen_zero_le_iff_forall_le ν.1.conjugate).mp (by
          have hcard : ν.1.conjugate.conjugate.parts.card ≤ p := by
            rw [Nat.Partition.conjugate_conjugate]; exact ν.2.1
          rwa [Nat.Partition.conjugate_parts, Multiset.coe_card, YoungDiagram.length_rowLens,
            YoungDiagram.colLen_transpose] at hcard)⟩
      left_inv := fun μ ↦ Subtype.ext (Nat.Partition.conjugate_conjugate μ.1)
      right_inv := fun ν ↦ Subtype.ext (Nat.Partition.conjugate_conjugate ν.1) }

/-- Sum-of-parts expression for partitions with largest part at most $p$:
$P_{\mathrm{most}}(n, p) = \sum_{k=0}^n P(n, k, p)$. -/
theorem maxPartCount_eq_sum_boundedExactPartCount (n p : ℕ) :
    maxPartCount n p = ∑ k ∈ Finset.Icc 0 n, boundedExactPartCount n k p := by
  rw [← boundedAtMostPartCount_eq_maxPartCount_of_le le_rfl,
    boundedAtMostPartCount_eq_sum_boundedExactPartCount]

/-- Equality between $P_{\mathrm{most}}(n, p)$ and at-most-$n$-part bounded partitions:
$P_{\mathrm{most}}(n, p) = P^*(n, n, p)$. -/
theorem maxPartCount_eq_boundedAtMostPartCount (n p : ℕ) :
    maxPartCount n p = boundedAtMostPartCount n n p :=
  (boundedAtMostPartCount_eq_maxPartCount_of_le le_rfl).symm

/-- Box-shifted expression for $P_{\mathrm{most}}(n, p)$:
$P_{\mathrm{most}}(n, p) = P(2n, n, p + 1)$. -/
theorem maxPartCount_eq_boundedExactPartCount_succ (n p : ℕ) :
    maxPartCount n p = boundedExactPartCount (2 * n) n (p + 1) := by
  rw [maxPartCount_eq_boundedAtMostPartCount, boundedAtMostPartCount_eq_boundedExactPartCount_succ,
    two_mul]

/-- Ferrers-conjugation identity equating partitions with parts at most $p$ to partitions into
exactly $p$ parts: $P_{\mathrm{most}}(n, p) = P(n + p, p)$. -/
theorem maxPartCount_eq_exactPartCount_add (n p : ℕ) :
    maxPartCount n p = exactPartCount (n + p) p := by
  rw [maxPartCount_eq_boundedAtMostPartCount_swap,
    boundedAtMostPartCount_eq_boundedExactPartCount_succ, boundedExactPartCount_def,
    exactPartCount_def]
  congr 1; ext μ
  simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
  intro hcard x hx
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
  have hscard : s.card = p - 1 := by
    have := congrArg Multiset.card hs
    simp [hcard] at this
    omega
  have hssum : p - 1 ≤ s.sum := by
    calc
      p - 1 = (s.map fun _ ↦ (1 : ℕ)).sum := by simp [hscard]
      _ ≤ (s.map id).sum := Multiset.sum_map_le_sum_map _ _ fun y hy ↦ by
        apply μ.parts_pos
        rw [hs]
        exact Multiset.mem_cons_of_mem hy
      _ = s.sum := by simp
  have hsum := μ.parts_sum
  rw [hs, Multiset.sum_cons] at hsum
  omega

/-- Reduction of $P(n + k, n)$ to $P(k)$ whenever $k \le n$. -/
theorem exactPartCount_add_eq_partCount {n k : ℕ} (hk : k ≤ n) :
    exactPartCount (n + k) n = partCount k := by
  rw [add_comm n k, ← maxPartCount_eq_exactPartCount_add, maxPartCount_eq_partCount_of_le hk]

end Papers.arxiv_2206_05062
