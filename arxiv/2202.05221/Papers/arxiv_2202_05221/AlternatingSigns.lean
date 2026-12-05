module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Filip Gawron and Maciej Ulas,
"Signs behaviour of sums of weighted numbers of partitions", arXiv:2202.05221 (v1),
https://arxiv.org/abs/2202.05221v1. Original paper copyright (c) 2022 Filip Gawron and Maciej Ulas,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_05221.DivisorRecurrence

import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Alternating Sign Behaviour of Weighted Partition Sums

This module formalizes the sufficient conditions ensuring alternating sign behaviour
$(-1)^n S_{A,k}(n) \ge 0$ for all $k, n \in \mathbb{N}$ of the weighted partition moment sums
$S_{A,k}(n) = \sum_{i=0}^n (-1)^i i^k c_A(i, n)$ from *"Signs behaviour of sums of weighted
numbers of partitions"* by Filip Gawron and Maciej Ulas (`arXiv:2202.05221v1`).

Specifically, we establish:
1. Closure of the alternating property $(-1)^n S_{A,k}(n) \ge 0$ under disjoint binary unions,
   finite indexed unions, arbitrary (possibly infinite) pairwise disjoint indexed unions, and
   pairwise disjoint set-system unions (`sUnion`), via the Cauchy convolution of $A$-partition
   polynomials and the iterated Leibniz rule for `Papers.arxiv_2202_05221.eulerDeriv`.
2. Alternating sign behaviour for every set $A$ of odd integers, together with the exact $k = 0$
   identity $S_{A,0}(n) = (-1)^n p_A(n)$ and non-negativity of
   $(-1)^n \delta^{(j)}(p_{A,n}(t))\big|_{t=-1}$.
3. Alternating sign behaviour for dyadic scaling unions
   $B = \bigcup_{j} 2^{p_j} A$ over any set $A$ of odd integers and any strictly increasing finite
   or infinite sequence $(p_j)$ with $p_0 = 0$.
4. Consequences for initial intervals $\{1, \dots, m\}$, all positive integers $\mathbb{N}_+$,
   geometric progressions $\{m^i : i \in \mathbb{N}\}$ when $m \ge 2$ is odd or a power of $2$,
   and binary powers $\{2^i : i \in \mathbb{N}\}$.

## Main declarations

- **Disjoint unions**:
  - `Papers.arxiv_2202_05221.partPoly_union_disjoint`:
    $f_{A_1 \cup A_2, n}(t) = \sum_{i=0}^n f_{A_1, i}(t) f_{A_2, n-i}(t)$ for disjoint $A_1, A_2$.
  - `Papers.arxiv_2202_05221.neg_one_pow_mul_partSignedMoment_union`:
    double-convolution expansion of $(-1)^n S_{A_1 \cup A_2, k}(n)$.
  - `Papers.arxiv_2202_05221.alternating_partSignedMoment_union`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_biUnion`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_iUnion`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_sUnion`:
    preservation of $(-1)^n S_{A,k}(n) \ge 0$ under pairwise disjoint unions.
- **Odd part sets**:
  - `Papers.arxiv_2202_05221.partSignedMoment_zero_of_subset_odd`:
    $S_{A,0}(n) = (-1)^n p_A(n)$ when every element of $A$ is odd.
  - `Papers.arxiv_2202_05221.neg_one_pow_mul_eval_iterate_eulerDeriv_partDivisorPoly_of_subset_odd`:
    $(-1)^n \delta^{(j)}(p_{A,n}(t))\big|_{t=-1} \ge 0$ when every element of $A$ is odd.
  - `Papers.arxiv_2202_05221.alternating_partSignedMoment_of_subset_odd`:
    $(-1)^n S_{A,k}(n) \ge 0$ when every element of $A$ is odd.
- **Dyadic scaling families and concrete part sets**:
  - `Papers.arxiv_2202_05221.alternating_partSignedMoment_two_pow_fin`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_two_pow_nat`:
    $(-1)^n S_{B,k}(n) \ge 0$ for finite and infinite strictly increasing dyadic shifts of odd
    sets with $p_0 = 0$.
  - `Papers.arxiv_2202_05221.alternating_partSignedMoment_Icc`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_pos`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_pow_range`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_two_pow_range`:
    alternating sign behaviour for $\{1, \dots, m\}$, $\mathbb{N}_+$, $\{m^i : i \in \mathbb{N}\}$,
    and $\{2^i : i \in \mathbb{N}\}$.

## Source correspondence

- `arXiv:2202.05221v1`, Section 3 (`\label{sec3}`):
  - Lemma 3.1 (`\label{twosets}`, `main.tex` lines 237--259):
    `Papers.arxiv_2202_05221.partPoly_union_disjoint`,
    `Papers.arxiv_2202_05221.neg_one_pow_mul_partSignedMoment_union`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_union`.
  - Corollary 3.2 (`\label{manysets}`, `main.tex` lines 261--269):
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_biUnion`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_iUnion`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_sUnion`.
  - Lemma 3.3 (`\label{alterlem}`, `main.tex` lines 271--294):
    `Papers.arxiv_2202_05221.partSignedMoment_zero_of_subset_odd`,
    `Papers.arxiv_2202_05221.neg_one_pow_mul_eval_iterate_eulerDeriv_partDivisorPoly_of_subset_odd`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_of_subset_odd`.
  - Theorem 3.4 (`\label{alterthm}`, `main.tex` lines 298--373):
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_two_pow_fin`,
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_two_pow_nat`.
  - Theorem 3.5 (`\label{consecutive}`, `main.tex` lines 378--387):
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_Icc`.
  - Corollary 3.6 (`main.tex` lines 391--400):
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_pos`.
  - Corollary 3.7 (`main.tex` lines 402--411):
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_pow_range`.
  - Remark 3.8 (`main.tex` lines 413--415):
    `Papers.arxiv_2202_05221.alternating_partSignedMoment_two_pow_range`.
-/

@[expose] public section

open Function
open scoped Finset BigOperators PowerSeries

namespace Papers.arxiv_2202_05221

/-! ### 1. Disjoint binary unions of part sets -/

private def joinPartition {i n : ℕ} (hi : i ≤ n) (p₁ : i.Partition)
    (p₂ : (n - i).Partition) : n.Partition where
  parts := p₁.parts + p₂.parts
  parts_pos ha := by
    rcases Multiset.mem_add.mp ha with h₁ | h₂
    · exact p₁.parts_pos h₁
    · exact p₂.parts_pos h₂
  parts_sum := by
    rw [Multiset.sum_add, p₁.parts_sum, p₂.parts_sum, Nat.add_sub_of_le hi]

private lemma filter_joinPartition_parts {A₁ A₂ : Set ℕ} [DecidablePred (· ∈ A₁)]
    (hdisj : Disjoint A₁ A₂) {i n : ℕ} {p₁ : i.Partition} {p₂ : (n - i).Partition}
    (hp₁ : p₁ ∈ restrictedSet A₁ i) (hp₂ : p₂ ∈ restrictedSet A₂ (n - i)) :
    (p₁.parts + p₂.parts).filter (· ∈ A₁) = p₁.parts := by
  rw [Multiset.filter_add,
    Multiset.filter_eq_self.mpr fun a ha ↦ mem_restrictedSet.mp hp₁ a ha,
    Multiset.filter_eq_nil.mpr fun a ha ↦
      Set.disjoint_right.mp hdisj (mem_restrictedSet.mp hp₂ a ha),
    add_zero]

/-- **Cauchy convolution of $A$-partition polynomials over disjoint part sets**: for any semiring
`R` and disjoint sets `A₁, A₂ ⊆ ℕ`,
$f_{A_1 \cup A_2, n}(t) = \sum_{i=0}^n f_{A_1, i}(t) f_{A_2, n-i}(t)$. -/
theorem partPoly_union_disjoint (R : Type*) [Semiring R] {A₁ A₂ : Set ℕ}
    (hdisj : Disjoint A₁ A₂) (n : ℕ) :
    partPoly R (A₁ ∪ A₂) n =
      ∑ i ∈ Finset.range (n + 1), partPoly R A₁ i * partPoly R A₂ (n - i) := by
  classical
  simp_rw [partPoly_eq_sum_restrictedSet, Finset.sum_mul_sum, ← Finset.sum_product', ← pow_add]
  rw [← Finset.sum_sigma (Finset.range (n + 1))
    (fun i ↦ restrictedSet A₁ i ×ˢ restrictedSet A₂ (n - i))
    (fun x ↦ (Polynomial.X : Polynomial R) ^ (x.2.1.parts.card + x.2.2.parts.card))]
  symm
  refine Finset.sum_bij
    (fun x hx ↦
      joinPartition (Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hx).1) x.2.1 x.2.2)
    (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    (fun p hp ↦ ?_)
    (fun x _ ↦ ?_)
  · obtain ⟨_, hp₁, hp₂⟩ :=
      (Finset.mem_sigma.mp hx).imp_right Finset.mem_product.mp
    rw [mem_restrictedSet]
    intro a ha
    rcases Multiset.mem_add.mp ha with h₁ | h₂
    · exact Or.inl (mem_restrictedSet.mp hp₁ a h₁)
    · exact Or.inr (mem_restrictedSet.mp hp₂ a h₂)
  · obtain ⟨hi₁, hp₁₁, hp₁₂⟩ :=
      (Finset.mem_sigma.mp hx₁).imp_right Finset.mem_product.mp
    obtain ⟨hi₂, hp₂₁, hp₂₂⟩ :=
      (Finset.mem_sigma.mp hx₂).imp_right Finset.mem_product.mp
    have hparts : x₁.2.1.parts + x₁.2.2.parts = x₂.2.1.parts + x₂.2.2.parts :=
      congrArg Nat.Partition.parts heq
    have hflt : x₁.2.1.parts = x₂.2.1.parts := by
      have h := congrArg (Multiset.filter (· ∈ A₁)) hparts
      rwa [filter_joinPartition_parts hdisj hp₁₁ hp₁₂,
        filter_joinPartition_parts hdisj hp₂₁ hp₂₂] at h
    have hi_eq : x₁.1 = x₂.1 := by
      rw [← x₁.2.1.parts_sum, ← x₂.2.1.parts_sum, hflt]
    rcases x₁ with ⟨i₁, q₁₁, q₁₂⟩
    rcases x₂ with ⟨i₂, q₂₁, q₂₂⟩
    dsimp only at hi_eq hflt hparts
    subst hi_eq
    have hq₁ : q₁₁ = q₂₁ := Nat.Partition.ext hflt
    subst hq₁
    have hq₂ : q₁₂ = q₂₂ := Nat.Partition.ext (add_left_cancel hparts)
    subst hq₂
    rfl
  · rw [mem_restrictedSet] at hp
    let m₁ : Multiset ℕ := p.parts.filter (· ∈ A₁)
    let m₂ : Multiset ℕ := p.parts.filter (fun a ↦ a ∉ A₁)
    have hadd : m₁ + m₂ = p.parts := Multiset.filter_add_not (· ∈ A₁) p.parts
    let i : ℕ := m₁.sum
    have hsum : i + m₂.sum = n := by
      rw [← Multiset.sum_add, hadd, p.parts_sum]
    have hi : i ≤ n := Nat.le.intro hsum
    let q₁ : i.Partition :=
      { parts := m₁
        parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
        parts_sum := rfl }
    let q₂ : (n - i).Partition :=
      { parts := m₂
        parts_pos := fun ha ↦ p.parts_pos (Multiset.mem_of_mem_filter ha)
        parts_sum := by omega }
    refine ⟨⟨i, (q₁, q₂)⟩, ?_, Nat.Partition.ext hadd⟩
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_restrictedSet,
      mem_restrictedSet]
    refine ⟨Nat.lt_succ_of_le hi, fun a ha ↦ (Multiset.mem_filter.mp ha).2, fun a ha ↦ ?_⟩
    obtain ⟨hap, hna₁⟩ := Multiset.mem_filter.mp ha
    exact (hp a hap).resolve_left hna₁
  · dsimp only [joinPartition]
    rw [Multiset.card_add]

/-- **Bilinear expansion of $(-1)^n S_{A_1 \cup A_2, k}(n)$** for disjoint part sets $A_1, A_2$:
$(-1)^n S_{A_1 \cup A_2, k}(n) = \sum_{i=0}^n \sum_{j=0}^k \binom{k}{j}
((-1)^i S_{A_1, j}(i)) ((-1)^{n-i} S_{A_2, k-j}(n-i))$. -/
theorem neg_one_pow_mul_partSignedMoment_union {A₁ A₂ : Set ℕ} (hdisj : Disjoint A₁ A₂)
    (k n : ℕ) :
    (-1 : ℤ) ^ n * partSignedMoment (A₁ ∪ A₂) k n =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℤ) * ((-1 : ℤ) ^ i * partSignedMoment A₁ j i) *
          ((-1 : ℤ) ^ (n - i) * partSignedMoment A₂ (k - j) (n - i)) := by
  rw [partSignedMoment_eq_eval_iterate_eulerDeriv, partPoly_union_disjoint ℤ hdisj n,
    iterate_eulerDeriv_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [iterate_eulerDeriv_mul, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hn : (-1 : ℤ) ^ n = (-1 : ℤ) ^ i * (-1 : ℤ) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hi)]
  rw [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
    ← partSignedMoment_eq_eval_iterate_eulerDeriv,
    ← partSignedMoment_eq_eval_iterate_eulerDeriv, hn]
  ring

/-- **Closure of alternating sign behaviour under disjoint binary union**: if $A_1$ and $A_2$ are
disjoint sets of natural numbers satisfying $(-1)^n S_{A_1,k}(n) \ge 0$ and
$(-1)^n S_{A_2,k}(n) \ge 0$ for all $k, n \in \mathbb{N}$, then
$(-1)^n S_{A_1 \cup A_2, k}(n) \ge 0$ for all $k, n \in \mathbb{N}$. -/
theorem alternating_partSignedMoment_union {A₁ A₂ : Set ℕ} (hdisj : Disjoint A₁ A₂)
    (h₁ : ∀ k n, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A₁ k n)
    (h₂ : ∀ k n, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment A₂ k n) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (A₁ ∪ A₂) k n := by
  rw [neg_one_pow_mul_partSignedMoment_union hdisj]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (h₁ j i)) (h₂ (k - j) (n - i))

/-! ### 2. Pairwise disjoint finite and infinite unions -/

private lemma alternating_partSignedMoment_empty (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment ∅ k n := by
  rw [partSignedMoment_empty]
  split_ifs with h
  · rw [h.2, pow_zero, mul_one]
    exact zero_le_one
  · rw [mul_zero]

/-- **Closure of alternating sign behaviour under finite pairwise disjoint unions**: for any finite
index set `s` and pairwise disjoint sets `A i` (`i ∈ s`) with
$(-1)^n S_{A_i,k}(n) \ge 0$ for all $k, n \in \mathbb{N}$, the union $\bigcup_{i \in s} A_i$ also
satisfies $(-1)^n S_{\bigcup_{i \in s} A_i, k}(n) \ge 0$. -/
theorem alternating_partSignedMoment_biUnion {ι : Type*} (s : Finset ι) {A : ι → Set ℕ}
    (hdisj : Set.Pairwise (↑s) (Disjoint on A))
    (hA : ∀ i ∈ s, ∀ k n, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment (A i) k n) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (⋃ i ∈ s, A i) k n := by
  classical
  revert k n
  induction s using Finset.induction with
  | empty =>
    intro k n
    simpa using alternating_partSignedMoment_empty k n
  | insert a t ha ih =>
    intro k n
    rw [Finset.set_biUnion_insert]
    have hdisj_at : Disjoint (A a) (⋃ i ∈ t, A i) :=
      Set.disjoint_iUnion₂_right.mpr fun b hb ↦
        hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hb))
          (fun hab ↦ ha (hab ▸ hb))
    have hdisj_t : Set.Pairwise (↑t) (Disjoint on A) :=
      hdisj.mono (Finset.coe_subset.mpr (Finset.subset_insert a t))
    exact alternating_partSignedMoment_union hdisj_at
      (hA a (Finset.mem_insert_self a t))
      (ih hdisj_t fun b hb ↦ hA b (Finset.mem_insert_of_mem hb)) k n

/-- **Closure of alternating sign behaviour under arbitrary pairwise disjoint indexed unions**:
for any (possibly infinite) family of pairwise disjoint subsets `A i ⊆ ℕ` satisfying
$(-1)^n S_{A_i,k}(n) \ge 0$ for all $i, k, n$, the union $\bigcup_i A_i$ satisfies
$(-1)^n S_{\bigcup_i A_i, k}(n) \ge 0$ for all $k, n \in \mathbb{N}$. -/
theorem alternating_partSignedMoment_iUnion {ι : Type*} {A : ι → Set ℕ}
    (hdisj : Pairwise (Disjoint on A))
    (hA : ∀ i k n, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment (A i) k n) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (⋃ i, A i) k n := by
  let I : Set ι := {i : ι | ∃ a ∈ A i, 1 ≤ a ∧ a ≤ n}
  let witness : I → Set.Icc 1 n := fun i ↦
    ⟨i.2.choose, i.2.choose_spec.2⟩
  have hwit_inj : Injective witness := fun i₁ i₂ heq ↦ by
    by_contra hne
    have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
    have ha₁ : i₁.2.choose ∈ A i₁.1 := i₁.2.choose_spec.1
    have ha₂ : i₁.2.choose ∈ A i₂.1 := by
      have hval : i₁.2.choose = i₂.2.choose := congrArg Subtype.val heq
      exact hval ▸ i₂.2.choose_spec.1
    exact Set.disjoint_left.mp (hdisj hne_val) ha₁ ha₂
  have _ : Finite (Set.Icc 1 n) := (Set.finite_Icc 1 n).to_subtype
  have hIfin : I.Finite := Set.finite_coe_iff.mp (Finite.of_injective witness hwit_inj)
  have hcongr : partSignedMoment (⋃ i, A i) k n =
      partSignedMoment (⋃ i ∈ hIfin.toFinset, A i) k n :=
    partSignedMoment_congr_Icc fun m hm1 hmn ↦ by
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      exact ⟨fun ⟨i, hmi⟩ ↦ ⟨i, ⟨m, hmi, hm1, hmn⟩, hmi⟩, fun ⟨i, _, hmi⟩ ↦ ⟨i, hmi⟩⟩
  rw [hcongr]
  exact alternating_partSignedMoment_biUnion hIfin.toFinset
    (hdisj.set_pairwise _) (fun i _ ↦ hA i) k n

/-- **Closure of alternating sign behaviour under pairwise disjoint set-system unions**: for any
pairwise disjoint collection `𝒜 : Set (Set ℕ)` with $(-1)^n S_{B,k}(n) \ge 0$ for every
$B \in \mathcal{A}$ and all $k, n \in \mathbb{N}$, we have
$(-1)^n S_{\bigcup_0 \mathcal{A}, k}(n) \ge 0$. -/
theorem alternating_partSignedMoment_sUnion {𝒜 : Set (Set ℕ)}
    (hdisj : 𝒜.PairwiseDisjoint id)
    (h𝒜 : ∀ B ∈ 𝒜, ∀ k n, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment B k n) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (⋃₀ 𝒜) k n := by
  rw [Set.sUnion_eq_iUnion]
  have hpair : Pairwise (Disjoint on fun B : 𝒜 ↦ B.1) := fun B₁ B₂ hne ↦
    hdisj B₁.2 B₂.2 (Subtype.coe_ne_coe.mpr hne)
  exact alternating_partSignedMoment_iUnion hpair (fun B ↦ h𝒜 B.1 B.2) k n

/-! ### 3. Odd part sets -/

private lemma neg_one_pow_card_eq_neg_one_pow_sum_of_odd {m : Multiset ℕ}
    (hm : ∀ a ∈ m, Odd a) :
    (-1 : ℤ) ^ m.card = (-1 : ℤ) ^ m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, pow_add, pow_one, pow_add,
      ih (fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb)),
      (hm a (Multiset.mem_cons_self a s)).neg_one_pow, mul_comm]

private lemma alternating_partSignedMoment_of_zero_of_partDivisorPoly {B : Set ℕ}
    (h0 : ∀ n, 0 ≤ (-1 : ℤ) ^ n * partSignedMoment B 0 n)
    (hdiv : ∀ j n,
      0 ≤ (-1 : ℤ) ^ n * ((eulerDeriv ℤ)^[j] (partDivisorPoly ℤ B n)).eval (-1))
    (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment B k n := by
  induction k using Nat.strongRecOn generalizing n with
  | ind k ih =>
    rcases k with _ | k
    · exact h0 n
    · rw [partSignedMoment_succ, Finset.mul_sum]
      refine Finset.sum_nonneg fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi
      rw [Finset.mul_sum]
      refine Finset.sum_nonneg fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hn : (-1 : ℤ) ^ n = (-1 : ℤ) ^ i * (-1 : ℤ) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_of_le hi.2]
      have hterm :
          (-1 : ℤ) ^ n * ((k.choose j : ℤ) *
            ((eulerDeriv ℤ)^[j] (partDivisorPoly ℤ B i)).eval (-1) *
            partSignedMoment B (k - j) (n - i)) =
          (k.choose j : ℤ) *
            ((-1 : ℤ) ^ i * ((eulerDeriv ℤ)^[j] (partDivisorPoly ℤ B i)).eval (-1)) *
            ((-1 : ℤ) ^ (n - i) * partSignedMoment B (k - j) (n - i)) := by
        rw [hn]
        ring
      rw [hterm]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hdiv j i))
        (ih (k - j) (by omega) (n - i))

/-- **Exact $k = 0$ evaluation on odd part sets**: if every element of $A$ is odd, then
$S_{A,0}(n) = (-1)^n p_A(n)$ for every $n \in \mathbb{N}$. -/
theorem partSignedMoment_zero_of_subset_odd {A : Set ℕ} (hA : ∀ a ∈ A, Odd a) (n : ℕ) :
    partSignedMoment A 0 n = (-1 : ℤ) ^ n * (partCount A n : ℤ) := by
  rw [partSignedMoment_def, ← sum_partLengthCount A n, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_zero, mul_one]
  rcases eq_or_ne (partLengthCount A i n) 0 with h0 | hne
  · rw [h0, Nat.cast_zero, mul_zero, mul_zero]
  · rw [partLengthCount_def] at hne
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
    obtain ⟨hpA, hcard⟩ := mem_restrictedPartsSet.mp hp
    have hpar : (-1 : ℤ) ^ i = (-1 : ℤ) ^ n :=
      calc (-1 : ℤ) ^ i = (-1 : ℤ) ^ p.parts.card := by rw [hcard]
        _ = (-1 : ℤ) ^ p.parts.sum :=
            neg_one_pow_card_eq_neg_one_pow_sum_of_odd fun a ha ↦ hA a (hpA a ha)
        _ = (-1 : ℤ) ^ n := by rw [p.parts_sum]
    rw [hpar]

/-- **Non-negativity of $(-1)^n \delta^{(j)}(p_{A,n}(t))\big|_{t=-1}$ on odd part sets**: if every
element of $A$ is odd, then $(-1)^n \delta^{(j)}(p_{A,n}(t))\big|_{t=-1} \ge 0$ for all
$j, n \in \mathbb{N}$. -/
theorem neg_one_pow_mul_eval_iterate_eulerDeriv_partDivisorPoly_of_subset_odd
    {A : Set ℕ} (hA : ∀ a ∈ A, Odd a) (j n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * ((eulerDeriv ℤ)^[j] (partDivisorPoly ℤ A n)).eval (-1) := by
  rw [eval_neg_one_iterate_eulerDeriv_partDivisorPoly, Finset.mul_sum]
  refine Finset.sum_nonneg fun a ha ↦ ?_
  obtain ⟨hdvd, _, haA⟩ := mem_divisorsIn.mp ha
  have hn_eq : (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n / a) := by
    conv_lhs => rw [← Nat.mul_div_cancel' hdvd]
    rw [pow_mul, (hA a haA).neg_one_pow]
  have hsq : (-1 : ℤ) ^ (n / a) * (-1 : ℤ) ^ (n / a) = 1 := by
    rw [← mul_pow]
    norm_num
  have hterm : (-1 : ℤ) ^ n * (((n / a : ℕ) : ℤ) ^ j * (-1 : ℤ) ^ (n / a)) =
      ((n / a : ℕ) : ℤ) ^ j := by
    calc (-1 : ℤ) ^ n * (((n / a : ℕ) : ℤ) ^ j * (-1 : ℤ) ^ (n / a))
        = ((-1 : ℤ) ^ (n / a) * (-1 : ℤ) ^ (n / a)) * ((n / a : ℕ) : ℤ) ^ j := by
            rw [hn_eq]
            ring
      _ = ((n / a : ℕ) : ℤ) ^ j := by rw [hsq, one_mul]
  rw [hterm]
  positivity

/-- **Alternating sign behaviour on odd part sets**: if every element of $A$ is odd, then
$(-1)^n S_{A,k}(n) \ge 0$ for all $k, n \in \mathbb{N}$. -/
theorem alternating_partSignedMoment_of_subset_odd {A : Set ℕ} (hA : ∀ a ∈ A, Odd a)
    (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment A k n :=
  alternating_partSignedMoment_of_zero_of_partDivisorPoly
    (fun m ↦ by
      rw [partSignedMoment_zero_of_subset_odd hA, ← mul_assoc, ← mul_pow]
      norm_num)
    (neg_one_pow_mul_eval_iterate_eulerDeriv_partDivisorPoly_of_subset_odd hA) k n

/-! ### 4. Dyadic scaling families over odd part sets -/

private lemma exists_eq_two_pow_mul_odd {n : ℕ} (hn : 0 < n) :
    ∃ v u : ℕ, Odd u ∧ n = 2 ^ v * u := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hodd : Odd n
    · exact ⟨0, n, hodd, by simp⟩
    · obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp hodd
      have hm_pos : 0 < m := by omega
      have hm_lt : m < m + m := by omega
      obtain ⟨v, u, hu, hm_eq⟩ := ih m hm_lt hm_pos
      refine ⟨v + 1, u, hu, ?_⟩
      rw [pow_succ', ← two_mul, hm_eq, mul_assoc]

private lemma le_of_two_pow_mul_odd_eq {r₁ r₂ u₁ u₂ : ℕ} (hu₂ : Odd u₂)
    (heq : 2 ^ r₁ * u₁ = 2 ^ r₂ * u₂) : r₁ ≤ r₂ := by
  by_contra hlt
  have hr : r₂ < r₁ := Nat.lt_of_not_ge hlt
  have hsplit : r₁ = r₂ + (r₁ - r₂ - 1 + 1) := by omega
  have hmul : 2 ^ r₂ * (2 * (2 ^ (r₁ - r₂ - 1) * u₁)) = 2 ^ r₂ * u₂ := by
    calc 2 ^ r₂ * (2 * (2 ^ (r₁ - r₂ - 1) * u₁))
        = 2 ^ (r₂ + (r₁ - r₂ - 1 + 1)) * u₁ := by
            rw [pow_add, pow_succ']
            ring
      _ = 2 ^ r₁ * u₁ := by rw [← hsplit]
      _ = 2 ^ r₂ * u₂ := heq
  have hu₂_eq : 2 * (2 ^ (r₁ - r₂ - 1) * u₁) = u₂ :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hmul
  have heven : Even u₂ := ⟨2 ^ (r₁ - r₂ - 1) * u₁, by omega⟩
  exact (Nat.not_even_iff_odd.mpr hu₂) heven

private lemma eq_of_two_pow_mul_odd_eq {r₁ r₂ u₁ u₂ : ℕ} (hu₁ : Odd u₁) (hu₂ : Odd u₂)
    (heq : 2 ^ r₁ * u₁ = 2 ^ r₂ * u₂) : r₁ = r₂ ∧ u₁ = u₂ := by
  have hr : r₁ = r₂ := le_antisymm
    (le_of_two_pow_mul_odd_eq hu₂ heq)
    (le_of_two_pow_mul_odd_eq hu₁ heq.symm)
  subst hr
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) heq⟩

private lemma one_sub_mul_prod_range_one_add_pow_two_pow {α : Type*} [CommRing α]
    (y : α) (K : ℕ) :
    (1 - y) * ∏ r ∈ Finset.range K, (1 + y ^ (2 ^ r)) = 1 - y ^ (2 ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, pow_succ, pow_mul]
    ring

private lemma coeff_mul_nonneg {F₁ F₂ : ℤ⟦X⟧}
    (h₁ : ∀ n, 0 ≤ PowerSeries.coeff n F₁) (h₂ : ∀ n, 0 ≤ PowerSeries.coeff n F₂) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (F₁ * F₂) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun uv _ ↦ mul_nonneg (h₁ uv.1) (h₂ uv.2)

private lemma coeff_prod_nonneg {ι : Type*} (s : Finset ι) (F : ι → ℤ⟦X⟧)
    (hF : ∀ r ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (F r)) (n : ℕ) :
    0 ≤ PowerSeries.coeff n (∏ r ∈ s, F r) := by
  classical
  revert n
  induction s using Finset.induction with
  | empty =>
    intro n
    rw [Finset.prod_empty, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | insert a t ha ih =>
    intro n
    rw [Finset.prod_insert ha]
    exact coeff_mul_nonneg (hF a (Finset.mem_insert_self a t))
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb)) n

private lemma coeff_one_add_X_pow_nonneg (d n : ℕ) :
    0 ≤ PowerSeries.coeff n (1 + (PowerSeries.X : ℤ⟦X⟧) ^ d) := by
  rw [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  split_ifs <;> norm_num

private lemma two_pow_mul_inj {a m : ℕ} (ha : Odd a) {p : Fin (m + 1) → ℕ}
    (hp : StrictMono p) :
    Injective (fun j : Fin (m + 1) ↦ 2 ^ p j * a) := fun _ _ h ↦
  hp.injective ((eq_of_two_pow_mul_odd_eq ha ha h).1)

private lemma alternating_partSignedMoment_two_pow_fin_zero_singleton {a m : ℕ}
    (ha : Odd a) (p : Fin (m + 1) → ℕ) (hp : StrictMono p) (hp0 : p 0 = 0) (n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n *
      partSignedMoment (Set.range fun j : Fin (m + 1) ↦ 2 ^ p j * a) 0 n := by
  let emb : Fin (m + 1) ↪ ℕ := ⟨fun j ↦ 2 ^ p j * a, two_pow_mul_inj ha hp⟩
  let S : Finset ℕ := Finset.univ.map emb
  have hScoe : (↑S : Set ℕ) = Set.range (fun j : Fin (m + 1) ↦ 2 ^ p j * a) := by
    ext x
    simp [S, emb]
  rw [← hScoe]
  have hSpos : ∀ b ∈ S, 0 < b := fun b hb ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hb
    exact mul_pos (by positivity) ha.pos
  let evalRescale : (Polynomial ℤ)⟦X⟧ →+* ℤ⟦X⟧ :=
    (PowerSeries.rescale (-1 : ℤ)).comp (PowerSeries.map (Polynomial.evalRingHom (-1 : ℤ)))
  let G : ℤ⟦X⟧ := evalRescale (partBivariateSeries ℤ (↑S : Set ℕ))
  have hG_coeff : ∀ k : ℕ,
      PowerSeries.coeff k G = (-1 : ℤ) ^ k * partSignedMoment (↑S : Set ℕ) 0 k := fun k ↦ by
    simp only [G, evalRescale, RingHom.coe_comp, comp_apply, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, Polynomial.coe_evalRingHom, coeff_partBivariateSeries,
      partSignedMoment_zero_left]
  have hrec := congrArg evalRescale (partBivariateSeries_mul_prod_eq_one (R := ℤ) hSpos)
  rw [map_mul, map_one, map_prod] at hrec
  have hfactor : ∀ b : ℕ,
      evalRescale (1 - PowerSeries.C (Polynomial.X : Polynomial ℤ) * PowerSeries.X ^ b) =
        1 + (-PowerSeries.X : ℤ⟦X⟧) ^ b := fun b ↦ by
    simp only [evalRescale, RingHom.coe_comp, comp_apply, map_sub, map_one, map_mul, map_pow,
      PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, PowerSeries.map_X,
      PowerSeries.rescale_neg_one_X]
    rw [map_neg, map_one, map_neg, map_one]
    ring
  simp_rw [hfactor] at hrec
  rw [Finset.prod_map] at hrec
  dsimp only [emb, Function.Embedding.coeFn_mk] at hrec
  let P' : Finset ℕ := (Finset.univ.erase (0 : Fin (m + 1))).map ⟨p, hp.injective⟩
  have hprod_split :
      (∏ j : Fin (m + 1), (1 + (-PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ p j * a))) =
        (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) *
          ∏ r ∈ P', (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ r * a)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin (m + 1)))]
    have h0term : 1 + (-PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ p 0 * a) = 1 - PowerSeries.X ^ a := by
      rw [hp0, pow_zero, one_mul, ha.neg_pow, sub_eq_add_neg]
    have hrest :
        (∏ j ∈ Finset.univ.erase (0 : Fin (m + 1)),
          (1 + (-PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ p j * a))) =
        ∏ r ∈ P', (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ r * a)) := by
      rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj0 : j ≠ 0 := Finset.ne_of_mem_erase hj
      have hpj_pos : 0 < p j := hp0 ▸ hp (Fin.pos_iff_ne_zero.mpr hj0)
      have heven : Even (2 ^ p j * a) := by
        refine Even.mul_right ⟨2 ^ (p j - 1), ?_⟩ a
        conv_lhs => rw [← Nat.sub_add_cancel hpj_pos, pow_succ']
        ring
      rw [Function.Embedding.coeFn_mk, heven.neg_pow]
    rw [h0term, hrest]
  rw [hprod_split] at hrec
  let M : ℕ := p (Fin.last m)
  let T : Finset ℕ := Finset.range (M + 1)
  have hP'T : P' ⊆ T := by
    intro r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hr
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hp.monotone (Fin.le_last j)))
  let C : ℤ⟦X⟧ := ∏ r ∈ T \ P', (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ r * a))
  let B : ℤ⟦X⟧ := (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) *
    ∏ r ∈ P', (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ r * a))
  have hGB : G * B = 1 := hrec
  let D : ℕ := 2 ^ (M + 1) * a
  have hD : D ≠ 0 := (mul_pos (by positivity) ha.pos).ne'
  have hBC : B * C = 1 - (PowerSeries.X : ℤ⟦X⟧) ^ D := by
    calc B * C
        = (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) *
            ((∏ r ∈ T \ P', (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ r * a))) *
              ∏ r ∈ P', (1 + (PowerSeries.X : ℤ⟦X⟧) ^ (2 ^ r * a))) := by
            dsimp only [B, C]
            ring
      _ = (1 - (PowerSeries.X : ℤ⟦X⟧) ^ a) *
            ∏ r ∈ T, (1 + ((PowerSeries.X : ℤ⟦X⟧) ^ a) ^ (2 ^ r)) := by
            rw [Finset.prod_sdiff hP'T]
            congr 1
            refine Finset.prod_congr rfl fun r _ ↦ ?_
            rw [← pow_mul, mul_comm a]
      _ = 1 - ((PowerSeries.X : ℤ⟦X⟧) ^ a) ^ (2 ^ (M + 1)) :=
            one_sub_mul_prod_range_one_add_pow_two_pow _ (M + 1)
      _ = 1 - (PowerSeries.X : ℤ⟦X⟧) ^ D := by
            rw [← pow_mul, mul_comm a]
  let J : ℤ⟦X⟧ := PowerSeries.expand D hD (PowerSeries.mk fun _ ↦ (1 : ℤ))
  have hDJ : (1 - (PowerSeries.X : ℤ⟦X⟧) ^ D) * J = 1 := by
    have h1 := congrArg (PowerSeries.expand D hD)
      (TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (1 : ℤ))
    simp only [one_pow, map_mul, map_sub, map_one, one_mul, PowerSeries.expand_X] at h1
    rw [mul_comm]
    exact h1
  have hG_eq : G = C * J := by
    calc G = G * ((1 - (PowerSeries.X : ℤ⟦X⟧) ^ D) * J) := by rw [hDJ, mul_one]
      _ = (G * B) * (C * J) := by
          rw [← hBC]
          ring
      _ = C * J := by rw [hGB, one_mul]
  rw [← hG_coeff n, hG_eq]
  refine coeff_mul_nonneg
    (coeff_prod_nonneg (T \ P') _ fun r _ k ↦ coeff_one_add_X_pow_nonneg (2 ^ r * a) k)
    (fun k ↦ ?_) n
  rw [PowerSeries.coeff_expand]
  split_ifs
  · rw [PowerSeries.coeff_mk]
    exact zero_le_one
  · exact le_rfl

private lemma eval_iterate_eulerDeriv_partDivisorPoly_two_pow_fin_singleton {a m : ℕ}
    (ha : Odd a) (p : Fin (m + 1) → ℕ) (hp : StrictMono p) (hp0 : p 0 = 0) (i n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n *
      ((eulerDeriv ℤ)^[i]
        (partDivisorPoly ℤ (Set.range fun j : Fin (m + 1) ↦ 2 ^ p j * a) n)).eval (-1) := by
  let emb : Fin (m + 1) ↪ ℕ := ⟨fun j ↦ 2 ^ p j * a, two_pow_mul_inj ha hp⟩
  let S : Finset ℕ := Finset.univ.map emb
  have hScoe : (↑S : Set ℕ) = Set.range (fun j : Fin (m + 1) ↦ 2 ^ p j * a) := by
    ext x
    simp [S, emb]
  rw [← hScoe, eval_neg_one_iterate_eulerDeriv_partDivisorPoly]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [divisorsIn_zero, Finset.sum_empty, mul_zero]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases ha_dvd : a ∣ n
  · by_cases hn_odd : Odd n
    · rw [Finset.mul_sum]
      refine Finset.sum_nonneg fun b hb ↦ ?_
      obtain ⟨hb_dvd, _, _⟩ := mem_divisorsIn.mp hb
      have hqb_odd : Odd (n / b) :=
        (Nat.odd_mul.mp ((Nat.mul_div_cancel' hb_dvd).symm ▸ hn_odd)).2
      rw [hn_odd.neg_one_pow, hqb_odd.neg_one_pow]
      have hsimp : (-1 : ℤ) * (((n / b : ℕ) : ℤ) ^ i * (-1 : ℤ)) = ((n / b : ℕ) : ℤ) ^ i := by
        ring
      rw [hsimp]
      positivity
    · have hn_even : Even n := Nat.not_odd_iff_even.mp hn_odd
      rw [hn_even.neg_one_pow, one_mul]
      obtain ⟨v, u, hu, hn_eq⟩ := exists_eq_two_pow_mul_odd hn_pos
      have hv_pos : 1 ≤ v := by
        by_contra hv0
        have hvz : v = 0 := by omega
        rw [hvz, pow_zero, one_mul] at hn_eq
        exact hn_odd (hn_eq ▸ hu)
      have ha_dvd_u : a ∣ u := by
        have hcop : Nat.Coprime a (2 ^ v) := (Nat.coprime_two_right.mpr ha).pow_right v
        exact hcop.dvd_of_dvd_mul_left (hn_eq ▸ ha_dvd)
      let q : ℕ := u / a
      have hu_eq : a * q = u := Nat.mul_div_cancel' ha_dvd_u
      have hq_odd : Odd q := (Nat.odd_mul.mp (hu_eq.symm ▸ hu)).2
      let J : Finset (Fin (m + 1)) := Finset.univ.filter (fun j ↦ p j ≤ v)
      have hmul_quot : ∀ j : Fin (m + 1), p j ≤ v → n = emb j * (2 ^ (v - p j) * q) := by
        intro j hpv
        dsimp only [emb, Function.Embedding.coeFn_mk]
        calc n = 2 ^ v * u := hn_eq
          _ = 2 ^ (p j + (v - p j)) * (a * q) := by rw [Nat.add_sub_of_le hpv, hu_eq]
          _ = 2 ^ p j * a * (2 ^ (v - p j) * q) := by
              rw [pow_add]
              ring
      have hdiv_eq : divisorsIn (↑S : Set ℕ) n = J.map emb := by
        ext b
        rw [mem_divisorsIn_of_pos hn_pos, Finset.mem_coe, Finset.mem_map, Finset.mem_map]
        constructor
        · rintro ⟨⟨j, _, rfl⟩, hbdvd⟩
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
          by_contra hvlt
          have hvp : v < p j := Nat.lt_of_not_ge hvlt
          have hp_split : p j = v + (p j - v - 1 + 1) := by omega
          have hdvd_mul : 2 ^ v * (2 ^ (p j - v - 1 + 1) * a) ∣ 2 ^ v * u := by
            have hlhs : 2 ^ v * (2 ^ (p j - v - 1 + 1) * a) = emb j := by
              dsimp only [emb, Function.Embedding.coeFn_mk]
              rw [← mul_assoc, ← pow_add, ← hp_split]
            rw [hlhs, ← hn_eq]
            exact hbdvd
          have hdvd_u : 2 ^ (p j - v - 1 + 1) * a ∣ u :=
            Nat.dvd_of_mul_dvd_mul_left (by positivity) hdvd_mul
          have h2dvd : 2 ∣ u := dvd_trans ⟨2 ^ (p j - v - 1) * a, by rw [pow_succ']; ring⟩ hdvd_u
          exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h2dvd)
        · rintro ⟨j, hjJ, rfl⟩
          exact ⟨⟨j, Finset.mem_univ j, rfl⟩, 2 ^ (v - p j) * q,
            hmul_quot j (Finset.mem_filter.mp hjJ).2⟩
      rw [hdiv_eq, Finset.sum_map]
      have hsum_eq :
          (∑ j ∈ J, ((n / emb j : ℕ) : ℤ) ^ i * (-1 : ℤ) ^ (n / emb j)) =
            ∑ j ∈ J, ((2 ^ (v - p j) * q : ℕ) : ℤ) ^ i * (-1 : ℤ) ^ (2 ^ (v - p j) * q) := by
        refine Finset.sum_congr rfl fun j hjJ ↦ ?_
        have hemb_pos : 0 < emb j := mul_pos (by positivity) ha.pos
        have hq_eq : n / emb j = 2 ^ (v - p j) * q := by
          rw [hmul_quot j (Finset.mem_filter.mp hjJ).2, Nat.mul_div_cancel_left _ hemb_pos]
        rw [hq_eq]
      rw [hsum_eq]
      have hterm_lt : ∀ j : Fin (m + 1), p j < v →
          0 ≤ ((2 ^ (v - p j) * q : ℕ) : ℤ) ^ i * (-1 : ℤ) ^ (2 ^ (v - p j) * q) := by
        intro j hpj_lt
        have hd_pos : 0 < v - p j := Nat.sub_pos_of_lt hpj_lt
        have heven_q : Even (2 ^ (v - p j) * q) := by
          refine Even.mul_right ⟨2 ^ (v - p j - 1), ?_⟩ q
          conv_lhs => rw [← Nat.sub_add_cancel hd_pos, pow_succ']
          ring
        rw [heven_q.neg_one_pow, mul_one]
        positivity
      by_cases hex : ∃ j₀ ∈ J, p j₀ = v
      · obtain ⟨j₀, hj₀J, hpj₀⟩ := hex
        have h0J : (0 : Fin (m + 1)) ∈ J :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp0.trans_le (Nat.zero_le v)⟩
        have hj₀_ne : j₀ ≠ 0 := by
          intro h0
          subst h0
          omega
        have hj₀_er : j₀ ∈ J.erase 0 := Finset.mem_erase.mpr ⟨hj₀_ne, hj₀J⟩
        rw [← Finset.add_sum_erase J _ h0J, ← Finset.add_sum_erase (J.erase 0) _ hj₀_er,
          ← add_assoc]
        refine add_nonneg ?_ (Finset.sum_nonneg fun j hj ↦ ?_)
        · have heven_0 : Even (2 ^ v * q) := by
            refine Even.mul_right ⟨2 ^ (v - 1), ?_⟩ q
            conv_lhs => rw [← Nat.sub_add_cancel hv_pos, pow_succ']
            ring
          rw [hp0, Nat.sub_zero, heven_0.neg_one_pow, mul_one,
            hpj₀, Nat.sub_self, pow_zero, one_mul, hq_odd.neg_one_pow]
          have hpair : ((2 ^ v * q : ℕ) : ℤ) ^ i + (q : ℤ) ^ i * (-1 : ℤ) =
              (((2 : ℤ) ^ v) ^ i - 1) * (q : ℤ) ^ i := by
            push_cast
            ring
          rw [hpair]
          have h2pow : (1 : ℤ) ≤ ((2 : ℤ) ^ v) ^ i :=
            one_le_pow₀ (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))
          exact mul_nonneg (sub_nonneg.mpr h2pow) (by positivity)
        · have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
          have hjJ : j ∈ J := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hj)
          have hpj_ne : p j ≠ v := fun hpv ↦ hj_ne (hp.injective (hpv.trans hpj₀.symm))
          exact hterm_lt j (lt_of_le_of_ne (Finset.mem_filter.mp hjJ).2 hpj_ne)
      · push Not at hex
        exact Finset.sum_nonneg fun j hjJ ↦
          hterm_lt j (lt_of_le_of_ne (Finset.mem_filter.mp hjJ).2 (hex j hjJ))
  · have hemp : divisorsIn (↑S : Set ℕ) n = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨hb_dvd, _, hbS⟩ := mem_divisorsIn.mp hb
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hbS)
      exact ha_dvd (dvd_trans (dvd_mul_left a (2 ^ p j)) hb_dvd)
    rw [hemp, Finset.sum_empty, mul_zero]

private lemma alternating_partSignedMoment_two_pow_fin_singleton {a m : ℕ}
    (ha : Odd a) (p : Fin (m + 1) → ℕ) (hp : StrictMono p) (hp0 : p 0 = 0) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n *
      partSignedMoment (Set.range fun j : Fin (m + 1) ↦ 2 ^ p j * a) k n :=
  alternating_partSignedMoment_of_zero_of_partDivisorPoly
    (alternating_partSignedMoment_two_pow_fin_zero_singleton ha p hp hp0)
    (eval_iterate_eulerDeriv_partDivisorPoly_two_pow_fin_singleton ha p hp hp0) k n

/-- **Alternating sign behaviour for finite dyadic scaling unions of odd sets**: for any subset
$A$ of odd natural numbers and any strictly increasing finite sequence
$p : \mathrm{Fin}(m + 1) \to \mathbb{N}$ with $p(0) = 0$, the union
$B = \bigcup_{j=0}^m 2^{p_j} A$ satisfies $(-1)^n S_{B,k}(n) \ge 0$ for all
$k, n \in \mathbb{N}$. -/
theorem alternating_partSignedMoment_two_pow_fin {A : Set ℕ} (hA : ∀ a ∈ A, Odd a)
    {m : ℕ} (p : Fin (m + 1) → ℕ) (hp : StrictMono p) (hp0 : p 0 = 0) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (⋃ j : Fin (m + 1), (fun a ↦ 2 ^ p j * a) '' A) k n := by
  have hunion :
      (⋃ j : Fin (m + 1), (fun a ↦ 2 ^ p j * a) '' A) =
        ⋃ x : A, Set.range (fun j : Fin (m + 1) ↦ 2 ^ p j * x.1) := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range, Subtype.exists]
    exact ⟨fun ⟨j, a, haA, heq⟩ ↦ ⟨a, haA, j, heq⟩, fun ⟨a, haA, j, heq⟩ ↦ ⟨j, a, haA, heq⟩⟩
  rw [hunion]
  have hdisj : Pairwise (Disjoint on fun x : A ↦
      Set.range (fun j : Fin (m + 1) ↦ 2 ^ p j * x.1)) := by
    intro x₁ x₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro b ⟨j₁, rfl⟩ ⟨j₂, h₂⟩
    exact hne (Subtype.ext ((eq_of_two_pow_mul_odd_eq (hA x₂.1 x₂.2) (hA x₁.1 x₁.2) h₂).2.symm))
  exact alternating_partSignedMoment_iUnion hdisj
    (fun x ↦ alternating_partSignedMoment_two_pow_fin_singleton (hA x.1 x.2) p hp hp0) k n

/-- **Alternating sign behaviour for infinite dyadic scaling unions of odd sets**: for any subset
$A$ of odd natural numbers and any strictly increasing sequence $p : \mathbb{N} \to \mathbb{N}$
with $p(0) = 0$, the union $B = \bigcup_{j=0}^\infty 2^{p_j} A$ satisfies
$(-1)^n S_{B,k}(n) \ge 0$ for all $k, n \in \mathbb{N}$. -/
theorem alternating_partSignedMoment_two_pow_nat {A : Set ℕ} (hA : ∀ a ∈ A, Odd a)
    (p : ℕ → ℕ) (hp : StrictMono p) (hp0 : p 0 = 0) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (⋃ j : ℕ, (fun a ↦ 2 ^ p j * a) '' A) k n := by
  let p' : Fin (n + 1) → ℕ := fun j ↦ p j.1
  have hp' : StrictMono p' := fun i j hij ↦ hp hij
  have hcongr :
      partSignedMoment (⋃ j : ℕ, (fun a ↦ 2 ^ p j * a) '' A) k n =
        partSignedMoment (⋃ j : Fin (n + 1), (fun a ↦ 2 ^ p' j * a) '' A) k n :=
    partSignedMoment_congr_Icc fun b _ hbn ↦ by
      simp only [Set.mem_iUnion, Set.mem_image, p']
      refine ⟨?_, fun ⟨j, a, haA, heq⟩ ↦ ⟨j.1, a, haA, heq⟩⟩
      rintro ⟨j, a, haA, rfl⟩
      have hj_lt : j < n + 1 := by
        by_contra hge
        have hjn : n + 1 ≤ j := Nat.not_lt.mp hge
        have hjp : j ≤ p j := hp.id_le j
        have hp2 : p j < 2 ^ p j := Nat.lt_two_pow_self
        have ha_pos : 0 < a := (hA a haA).pos
        have hle_mul : 2 ^ p j ≤ 2 ^ p j * a := Nat.le_mul_of_pos_right _ ha_pos
        omega
      exact ⟨⟨j, hj_lt⟩, a, haA, rfl⟩
  rw [hcongr]
  exact alternating_partSignedMoment_two_pow_fin hA p' hp' hp0 k n

/-! ### 5. Consecutive integers, all positive integers, and power part sets -/

/-- **Alternating sign behaviour for bounded parts $\{1, \dots, m\}$**: for every
$m, k, n \in \mathbb{N}$, $(-1)^n S_{\{1, \dots, m\}, k}(n) \ge 0$. -/
theorem alternating_partSignedMoment_Icc (m k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (Set.Icc 1 m) k n := by
  let U : Set ℕ := {u : ℕ | Odd u ∧ u ≤ m}
  let validExp : U → Finset ℕ := fun u ↦
    (Finset.range (m + 1)).filter (fun r ↦ 2 ^ r * u.1 ≤ m)
  have h0_mem : ∀ u : U, 0 ∈ validExp u := fun u ↦ by
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos m, by rw [pow_zero, one_mul]; exact u.2.2⟩
  let maxExp : U → ℕ := fun u ↦ (validExp u).max' ⟨0, h0_mem u⟩
  have hle_maxExp_iff : ∀ (u : U) (r : ℕ), 2 ^ r * u.1 ≤ m ↔ r ≤ maxExp u := by
    intro u r
    constructor
    · intro hrm
      refine Finset.le_max' (validExp u) r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hrm⟩)
      have hr2 : r < 2 ^ r := Nat.lt_two_pow_self
      have hmul : 2 ^ r ≤ 2 ^ r * u.1 := Nat.le_mul_of_pos_right _ u.2.1.pos
      omega
    · intro hr
      have hmax_mem : maxExp u ∈ validExp u := Finset.max'_mem (validExp u) ⟨0, h0_mem u⟩
      have hmax_le : 2 ^ maxExp u * u.1 ≤ m := (Finset.mem_filter.mp hmax_mem).2
      exact (Nat.mul_le_mul_right u.1 (Nat.pow_le_pow_right (by norm_num) hr)).trans hmax_le
  let chain : U → Set ℕ := fun u ↦
    ⋃ j : Fin (maxExp u + 1), (fun a ↦ 2 ^ j.1 * a) '' ({u.1} : Set ℕ)
  have hIcc_eq : Set.Icc 1 m = ⋃ u : U, chain u := by
    ext x
    simp only [Set.mem_Icc, Set.mem_iUnion, chain, Set.mem_image, Set.mem_singleton_iff,
      exists_eq_left]
    constructor
    · rintro ⟨hx1, hxm⟩
      obtain ⟨r, u, hu_odd, rfl⟩ := exists_eq_two_pow_mul_odd hx1
      have hum : u ≤ m := (Nat.le_mul_of_pos_left u (by positivity : 0 < 2 ^ r)).trans hxm
      let u' : U := ⟨u, hu_odd, hum⟩
      have hr : r ≤ maxExp u' := (hle_maxExp_iff u' r).mp hxm
      exact ⟨u', ⟨r, Nat.lt_succ_of_le hr⟩, rfl⟩
    · rintro ⟨u, j, rfl⟩
      have hpos : 1 ≤ 2 ^ j.1 * u.1 := mul_pos (by positivity) u.2.1.pos
      exact ⟨hpos, (hle_maxExp_iff u j.1).mpr (Nat.lt_succ_iff.mp j.2)⟩
  rw [hIcc_eq]
  have hdisj : Pairwise (Disjoint on chain) := by
    intro u₁ u₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    simp only [chain, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff,
      exists_eq_left] at hx₁ hx₂
    obtain ⟨j₁, rfl⟩ := hx₁
    obtain ⟨j₂, h₂⟩ := hx₂
    exact hne (Subtype.ext ((eq_of_two_pow_mul_odd_eq u₂.2.1 u₁.2.1 h₂).2.symm))
  exact alternating_partSignedMoment_iUnion hdisj
    (fun u ↦ alternating_partSignedMoment_two_pow_fin
      (fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ u.2.1)
      Fin.val (fun _ _ h ↦ h) rfl) k n

/-- **Alternating sign behaviour for unrestricted partitions ($A = \mathbb{N}_+$)**: for all
$k, n \in \mathbb{N}$, $(-1)^n S_{\mathbb{N}_+, k}(n) \ge 0$. -/
theorem alternating_partSignedMoment_pos (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment {a : ℕ | 0 < a} k n := by
  have hpos_eq :
      {a : ℕ | 0 < a} = ⋃ j : ℕ, (fun a ↦ 2 ^ j * a) '' {a : ℕ | Odd a} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_image]
    constructor
    · intro hx
      obtain ⟨j, u, hu, rfl⟩ := exists_eq_two_pow_mul_odd hx
      exact ⟨j, u, hu, rfl⟩
    · rintro ⟨j, u, hu, rfl⟩
      exact mul_pos (by positivity) hu.pos
  rw [hpos_eq]
  exact alternating_partSignedMoment_two_pow_nat (fun _ ha ↦ ha) id strictMono_id rfl k n

/-- **Alternating sign behaviour for geometric-progression part sets $\{m^i : i \in \mathbb{N}\}$**:
if $m \ge 2$ is either odd or a power of $2$, then
$(-1)^n S_{\{m^i : i \in \mathbb{N}\}, k}(n) \ge 0$ for all $k, n \in \mathbb{N}$. -/
theorem alternating_partSignedMoment_pow_range {m : ℕ} (hm : 2 ≤ m)
    (h : Odd m ∨ ∃ s, m = 2 ^ s) (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (Set.range (m ^ ·)) k n := by
  rcases h with hodd | ⟨s, rfl⟩
  · refine alternating_partSignedMoment_of_subset_odd (fun x hx ↦ ?_) k n
    obtain ⟨i, rfl⟩ := hx
    exact hodd.pow
  · have hs : 0 < s := by
      by_contra hs0
      have hsz : s = 0 := by omega
      rw [hsz, pow_zero] at hm
      omega
    have hrange :
        Set.range ((2 ^ s) ^ ·) = ⋃ j : ℕ, (fun a ↦ 2 ^ (j * s) * a) '' ({1} : Set ℕ) := by
      ext x
      simp only [Set.mem_range, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff,
        exists_eq_left, mul_one, ← pow_mul, mul_comm s]
    rw [hrange]
    exact alternating_partSignedMoment_two_pow_nat
      (fun a ha ↦ (Set.mem_singleton_iff.mp ha) ▸ odd_one)
      (fun j ↦ j * s) (fun _ _ hij ↦ Nat.mul_lt_mul_of_pos_right hij hs) (Nat.zero_mul s) k n

/-- **Alternating sign behaviour for binary partitions ($A = \{2^i : i \in \mathbb{N}\}$)**: for all
$k, n \in \mathbb{N}$, $(-1)^n S_{\{2^i : i \in \mathbb{N}\}, k}(n) \ge 0$. -/
theorem alternating_partSignedMoment_two_pow_range (k n : ℕ) :
    0 ≤ (-1 : ℤ) ^ n * partSignedMoment (Set.range (2 ^ ·)) k n :=
  alternating_partSignedMoment_pow_range le_rfl (Or.inr ⟨1, (pow_one 2).symm⟩) k n

end Papers.arxiv_2202_05221
