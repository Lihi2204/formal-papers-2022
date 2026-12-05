module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Patrick White, "Erd\H{o}s' minimum
   overlap problem", arXiv:2201.05704 (v1), https://arxiv.org/abs/2201.05704. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Erdős Minimum Overlap Problem

This module formalizes the discrete formulation of Erdős' minimum overlap problem
(`arXiv:2201.05704v1`) under standard Lean axioms, including balanced partitions of `{1, ..., 2n}`,
shift overlap counts, the fiber-sum identity `∑_{-2n < k < 2n} M_k = n^2`, Erdős' averaging lower
bound `n / 4 < M(n)`, and the middle-interval upper bound `M(n) ≤ (n + 1) / 2` (`M(n) ≤ n / 2` for
even `n`).

## Main declarations

* `Papers.arxiv_2201_05704.IsBalancedPartition`: equal-sized partition of `{1, ..., 2n}`.
* `Papers.arxiv_2201_05704.overlapCount`: number of pairs `(a, b) ∈ A × B` with `a - b = k`.
* `Papers.arxiv_2201_05704.maxOverlapCount`: maximum of `overlapCount A B k` over `-2n < k < 2n`.
* `Papers.arxiv_2201_05704.erdosMinOverlap`: discrete minimum overlap `M(n)`.
* `Papers.arxiv_2201_05704.erdos_min_overlap_gt_quarter`: Erdős' bound `n / 4 < M(n)`.
* `Papers.arxiv_2201_05704.erdos_min_overlap_le_half`: middle-interval bound `M(n) ≤ (n + 1) / 2`.
* `Papers.arxiv_2201_05704.erdos_min_overlap_le_half_of_even`: `M(n) ≤ n / 2` for even `n`.
* `Papers.arxiv_2201_05704.erdosMinOverlap_one`,
  `Papers.arxiv_2201_05704.not_erdos_min_overlap_le_half_one`: exact value `M(1) = 1` and
  counterexample to the unrounded bound `M(n) ≤ n / 2` at `n = 1`.

## Source correspondence

* Section 1 (`minimum_overlap_7.tex`, lines 80–83, `arXiv:2201.05704v1`): discrete minimum overlap
  `M(n)`, Erdős' averaging bound `n / 4 < M(n)`, and middle-interval upper bound `M(n) ≤ n / 2`.

## Formalization Notes

* Section 1 (`minimum_overlap_7.tex`, line 82, `arXiv:2201.05704v1`): taking `A = [n / 2, 3n / 2]`
  is stated to yield `M(n) ≤ n / 2`, which fails for odd `n = 1`
  (`not_erdos_min_overlap_le_half_one`: `M(1) = 1 > 1 / 2`) because integer rounding is needed;
  repaired by `erdos_min_overlap_le_half_nat` (`M(n) ≤ (n + 1) / 2`) and
  `erdos_min_overlap_le_half_of_even` (`M(n) ≤ n / 2` for even `n`).
  See `README.md` (`## Formalization Notes`, Item 1).
-/

public section

namespace Papers.arxiv_2201_05704

/-- A pair `(A, B)` of finite sets of natural numbers is a balanced partition of `{1, ..., 2n}`
if `A` and `B` are disjoint subsets of `Finset.Icc 1 (2 * n)` whose union is `Finset.Icc 1 (2 * n)`
and each has cardinality `n`. -/
def IsBalancedPartition (n : ℕ) (A B : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 (2 * n) ∧ B ⊆ Finset.Icc 1 (2 * n) ∧ Disjoint A B ∧
    A ∪ B = Finset.Icc 1 (2 * n) ∧ A.card = n ∧ B.card = n

theorem isBalancedPartition_def (n : ℕ) (A B : Finset ℕ) :
    IsBalancedPartition n A B ↔
      A ⊆ Finset.Icc 1 (2 * n) ∧ B ⊆ Finset.Icc 1 (2 * n) ∧ Disjoint A B ∧
        A ∪ B = Finset.Icc 1 (2 * n) ∧ A.card = n ∧ B.card = n := by rfl

@[simp, grind =]
theorem isBalancedPartition_iff (n : ℕ) (A B : Finset ℕ) :
    IsBalancedPartition n A B ↔
      A ⊆ Finset.Icc 1 (2 * n) ∧ B ⊆ Finset.Icc 1 (2 * n) ∧ Disjoint A B ∧
        A ∪ B = Finset.Icc 1 (2 * n) ∧ A.card = n ∧ B.card = n := by rfl

/-- Symmetry of balanced partitions of `{1, ..., 2n}`. -/
theorem IsBalancedPartition.symm {n : ℕ} {A B : Finset ℕ} (h : IsBalancedPartition n A B) :
    IsBalancedPartition n B A := by
  rcases h with ⟨hA, hB, hdisj, hunion, hcA, hcB⟩
  exact ⟨hB, hA, hdisj.symm, Finset.union_comm B A ▸ hunion, hcB, hcA⟩

/-- The canonical split `{1, ..., n}` and `{n + 1, ..., 2n}` is a balanced partition. -/
theorem isBalancedPartition_Icc_split (n : ℕ) :
    IsBalancedPartition n (Finset.Icc 1 n) (Finset.Icc (n + 1) (2 * n)) := by
  refine ⟨?_, ?_, ?_, ?_, by simp, by simp; omega⟩
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  · ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

/-- The number of pairs `(a, b) ∈ A × B` satisfying `a - b = k`. -/
def overlapCount (A B : Finset ℕ) (k : ℤ) : ℕ :=
  ((A ×ˢ B).filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card

theorem overlapCount_def (A B : Finset ℕ) (k : ℤ) :
    overlapCount A B k = ((A ×ˢ B).filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k).card := by rfl

@[simp]
theorem overlapCount_empty_left (B : Finset ℕ) (k : ℤ) : overlapCount ∅ B k = 0 := by
  simp [overlapCount]

@[simp]
theorem overlapCount_empty_right (A : Finset ℕ) (k : ℤ) : overlapCount A ∅ k = 0 := by
  simp [overlapCount]

/-- Reversing the roles of `A` and `B` negates the shift index `k` in `overlapCount`. -/
theorem overlapCount_swap (A B : Finset ℕ) (k : ℤ) :
    overlapCount B A (-k) = overlapCount A B k := by
  unfold overlapCount
  refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
  · rintro ⟨b1, a1⟩ _ ⟨b2, a2⟩ _ h; simp only [Prod.mk.injEq] at h; ext <;> simp [h]
  · rintro ⟨a, b⟩ hp; refine ⟨(b, a), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩

/-- Fiber-sum identity: for a balanced partition `(A, B)` of `{1, ..., 2n}`, the overlap counts
over `-2n < k < 2n` sum to `n^2`. -/
theorem sum_overlapCount_eq_sq {n : ℕ} {A B : Finset ℕ} (h : IsBalancedPartition n A B) :
    ∑ k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ), overlapCount A B k = n ^ 2 := by
  rcases h with ⟨hA, hB, _, _, hcA, hcB⟩
  unfold overlapCount
  rw [← Finset.card_biUnion]
  · have hprod : ((Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ)).biUnion
        fun k ↦ (A ×ˢ B).filter fun p ↦ (p.1 : ℤ) - (p.2 : ℤ) = k) = A ×ˢ B := by
      ext ⟨a, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_Ioo, Finset.mem_filter, Finset.mem_product]
      refine ⟨fun ⟨_, _, hp, _⟩ ↦ hp, fun ⟨ha, hb⟩ ↦ ?_⟩
      have ha' := Finset.mem_Icc.mp (hA ha)
      have hb' := Finset.mem_Icc.mp (hB hb)
      exact ⟨(a : ℤ) - (b : ℤ), by omega, ⟨ha, hb⟩, rfl⟩
    rw [hprod, Finset.card_product, hcA, hcB, sq]
  · intro k1 _ k2 _ hk; change Disjoint _ _; rw [Finset.disjoint_left]
    intro p hp1 hp2; simp only [Finset.mem_filter] at hp1 hp2
    exact hk (hp1.2.symm.trans hp2.2)

/-- Maximum overlap count `max_{-2n < k < 2n} M_k` for subsets `A, B`. -/
def maxOverlapCount (n : ℕ) (A B : Finset ℕ) : ℕ :=
  (Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ)).sup fun k ↦ overlapCount A B k

theorem maxOverlapCount_def (n : ℕ) (A B : Finset ℕ) :
    maxOverlapCount n A B =
      (Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ)).sup fun k ↦ overlapCount A B k := by rfl

@[simp]
theorem maxOverlapCount_zero (A B : Finset ℕ) : maxOverlapCount 0 A B = 0 := by
  simp [maxOverlapCount]

/-- Every individual overlap count in `(-2n, 2n)` is bounded by `maxOverlapCount n A B`. -/
theorem overlapCount_le_maxOverlapCount {n : ℕ} {A B : Finset ℕ} {k : ℤ}
    (hk : k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ)) :
    overlapCount A B k ≤ maxOverlapCount n A B :=
  Finset.le_sup (f := fun j ↦ overlapCount A B j) hk

/-- Erdős' discrete minimum overlap `M(n)`, defined as the minimum of `maxOverlapCount n A B`
over all balanced partitions `(A, B)` of `{1, ..., 2n}`. -/
noncomputable def erdosMinOverlap (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ A B : Finset ℕ, IsBalancedPartition n A B ∧ maxOverlapCount n A B = m}

theorem erdosMinOverlap_def (n : ℕ) :
    erdosMinOverlap n =
      sInf {m : ℕ | ∃ A B : Finset ℕ, IsBalancedPartition n A B ∧ maxOverlapCount n A B = m} := by
  rfl

/-- The set of achievable maximum overlap counts for balanced partitions of `{1, ..., 2n}`
is nonempty for every `n : ℕ`. -/
theorem nonempty_maxOverlapCount_set (n : ℕ) :
    {m : ℕ | ∃ A B : Finset ℕ, IsBalancedPartition n A B ∧ maxOverlapCount n A B = m}.Nonempty :=
  ⟨_, _, _, isBalancedPartition_Icc_split n, rfl⟩

/-- For any balanced partition `(A, B)` of `{1, ..., 2n}`, `erdosMinOverlap n` does not exceed
`maxOverlapCount n A B`. -/
theorem erdosMinOverlap_le_maxOverlapCount {n : ℕ} {A B : Finset ℕ}
    (h : IsBalancedPartition n A B) : erdosMinOverlap n ≤ maxOverlapCount n A B :=
  Nat.sInf_le ⟨A, B, h, rfl⟩

/-- There exists a balanced partition `(A, B)` of `{1, ..., 2n}` attaining `erdosMinOverlap n`. -/
theorem exists_isBalancedPartition_erdosMinOverlap (n : ℕ) :
    ∃ A B : Finset ℕ, IsBalancedPartition n A B ∧ maxOverlapCount n A B = erdosMinOverlap n :=
  Nat.sInf_mem (nonempty_maxOverlapCount_set n)

@[simp]
theorem erdosMinOverlap_zero : erdosMinOverlap 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using erdosMinOverlap_le_maxOverlapCount (isBalancedPartition_Icc_split 0)

/-- Integer form of Erdős' averaging lower bound: `n < 4 * M(n)` for every `0 < n`. -/
theorem lt_four_mul_erdosMinOverlap {n : ℕ} (hn : 0 < n) : n < 4 * erdosMinOverlap n := by
  obtain ⟨A, B, hAB, hM⟩ := exists_isBalancedPartition_erdosMinOverlap n
  have hle : ∑ k ∈ Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ), overlapCount A B k ≤
      (Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ)).card * maxOverlapCount n A B := by
    simpa using Finset.sum_le_card_nsmul (Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ))
      (fun k ↦ overlapCount A B k) (maxOverlapCount n A B)
      (fun _ hk ↦ overlapCount_le_maxOverlapCount hk)
  rw [sum_overlapCount_eq_sq hAB, show (Finset.Ioo (-(2 * n : ℤ)) (2 * n : ℤ)).card = 4 * n - 1 by
    rw [Int.card_Ioo]; omega, hM] at hle
  have hpos : 0 < erdosMinOverlap n := by
    rcases Nat.eq_zero_or_pos (erdosMinOverlap n) with h0 | hpos
    · rw [h0, mul_zero] at hle; nlinarith
    · exact hpos
  have hsub : (4 * n - 1) * erdosMinOverlap n + erdosMinOverlap n = 4 * n * erdosMinOverlap n := by
    rw [show (4 * n - 1) * erdosMinOverlap n + erdosMinOverlap n =
      (4 * n - 1 + 1) * erdosMinOverlap n by ring, Nat.sub_add_cancel (by omega)]
  nlinarith

/-- Erdős' averaging lower bound on the discrete minimum overlap: `(n : ℝ) / 4 < M(n)`
for every positive integer `n`. -/
theorem erdos_min_overlap_gt_quarter {n : ℕ} (hn : 0 < n) :
    (n : ℝ) / 4 < (erdosMinOverlap n : ℝ) := by
  have h : (n : ℝ) < 4 * (erdosMinOverlap n : ℝ) := by exact_mod_cast lt_four_mul_erdosMinOverlap hn
  linarith

private lemma overlapCount_le_card_inter_shift (A B : Finset ℕ) (k : ℤ) :
    overlapCount A B k ≤ (B.filter fun b : ℕ ↦ ∃ a ∈ A, (a : ℤ) - (b : ℤ) = k).card := by
  unfold overlapCount
  refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
  · rintro ⟨a, b⟩ hp
    have hp' := Finset.mem_filter.mp hp
    have hab := Finset.mem_product.mp hp'.1
    exact Finset.mem_filter.mpr ⟨hab.2, a, hab.1, hp'.2⟩
  · rintro ⟨a1, b1⟩ hp1 ⟨a2, b2⟩ hp2 (hb : b1 = b2)
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    dsimp only at h1 h2; subst hb
    have ha : a1 = a2 := by omega
    subst ha; rfl

/-- Middle-interval upper bound on the discrete minimum overlap: `M(n) ≤ (n + 1) / 2`
for every `n : ℕ`. -/
theorem erdos_min_overlap_le_half_nat (n : ℕ) :
    erdosMinOverlap n ≤ (n + 1) / 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let m := n / 2
  have hm : m = n / 2 := rfl
  let A : Finset ℕ := Finset.Icc (m + 1) (m + n)
  let B : Finset ℕ := Finset.Icc 1 (2 * n) \ A
  have hsubA : A ⊆ Finset.Icc 1 (2 * n) := by
    intro x hx; simp only [A, Finset.mem_Icc] at hx ⊢; omega
  have hcA : A.card = n := by simp only [A, Nat.card_Icc]; omega
  have hpart : IsBalancedPartition n A B := by
    refine ⟨hsubA, Finset.sdiff_subset, Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset hsubA, hcA, ?_⟩
    rw [Finset.card_sdiff_of_subset hsubA, Nat.card_Icc, hcA]; omega
  refine (erdosMinOverlap_le_maxOverlapCount hpart).trans ?_
  rw [maxOverlapCount_def, Finset.sup_le_iff]
  intro k _
  refine (overlapCount_le_card_inter_shift A B k).trans ?_
  let S : Finset ℕ := B.filter fun b : ℕ ↦ ∃ a ∈ A, (a : ℤ) - (b : ℤ) = k
  by_cases hleft : ∃ b ∈ S, b ≤ m
  · rcases hleft with ⟨b0, hb0, hb0m⟩
    rcases (Finset.mem_filter.mp hb0).2 with ⟨a0, ha0, ha0b0⟩
    have ha0' := Finset.mem_Icc.mp ha0
    have hsub : S ⊆ Finset.Icc 1 m := by
      intro b hb
      rcases Finset.mem_filter.mp hb with ⟨hbB, a, ha, hab⟩
      have hbB' := Finset.mem_sdiff.mp hbB
      have hbIcc := Finset.mem_Icc.mp hbB'.1
      have hbnotA : ¬(m + 1 ≤ b ∧ b ≤ m + n) := by simpa [A, Finset.mem_Icc] using hbB'.2
      have haIcc := Finset.mem_Icc.mp ha
      rw [Finset.mem_Icc]; omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  · push Not at hleft
    have hsub : S ⊆ Finset.Icc (m + n + 1) (2 * n) := by
      intro b hb
      have hbm : m < b := hleft b hb
      have hbB' := Finset.mem_sdiff.mp (Finset.mem_filter.mp hb).1
      have hbIcc := Finset.mem_Icc.mp hbB'.1
      have hbnotA : ¬(m + 1 ≤ b ∧ b ≤ m + n) := by simpa [A, Finset.mem_Icc] using hbB'.2
      rw [Finset.mem_Icc]; omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

/-- Real-valued middle-interval upper bound on the discrete minimum overlap:
`(erdosMinOverlap n : ℝ) ≤ ((n + 1) / 2 : ℕ)` for all `n : ℕ`. -/
theorem erdos_min_overlap_le_half (n : ℕ) :
    (erdosMinOverlap n : ℝ) ≤ ((n + 1) / 2 : ℕ) := by
  exact_mod_cast erdos_min_overlap_le_half_nat n

/-- For every even natural number `n`, the discrete minimum overlap satisfies
`(erdosMinOverlap n : ℝ) ≤ (n : ℝ) / 2`. -/
theorem erdos_min_overlap_le_half_of_even {n : ℕ} (hn : Even n) :
    (erdosMinOverlap n : ℝ) ≤ (n : ℝ) / 2 := by
  rcases hn with ⟨m, rfl⟩
  have h := erdos_min_overlap_le_half_nat (m + m)
  rw [show (m + m + 1) / 2 = m by omega] at h
  have hr : (erdosMinOverlap (m + m) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
  push_cast; linarith

/-- Exact value `M(1) = 1` for balanced partitions of `{1, 2}`. -/
@[simp]
theorem erdosMinOverlap_one : erdosMinOverlap 1 = 1 := by
  have hgt : 1 < 4 * erdosMinOverlap 1 := lt_four_mul_erdosMinOverlap (by decide : 0 < 1)
  have hle : erdosMinOverlap 1 ≤ (1 + 1) / 2 := erdos_min_overlap_le_half_nat 1
  omega

/-- Counterexample at `n = 1` refuting the literal prose bound `M(n) ≤ n / 2` in
`minimum_overlap_7.tex:82` (`arXiv:2201.05704v1`): `1 > 0` yet `M(1) = 1 > 1 / 2`. -/
theorem not_erdos_min_overlap_le_half_one :
    (0 : ℕ) < 1 ∧ ¬ ((erdosMinOverlap 1 : ℝ) ≤ (1 : ℝ) / 2) := by
  refine ⟨by decide, ?_⟩
  rw [erdosMinOverlap_one]
  norm_num

end Papers.arxiv_2201_05704
