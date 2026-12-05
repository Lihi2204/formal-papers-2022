/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuejun Guo, Xin Li, Zhengyu Tao, Tao Wei,
   "The eigenvectors-eigenvalues identity and Sun's conjectures on determinants and permanents",
   arXiv:2206.02592 (v1), https://arxiv.org/abs/2206.02592. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.ReciprocalCycleSum
public import Papers.arxiv_2206_02592.Defs

/-!
# Full-Cycle Reciprocal Sums and Disjoint-Cycle-Partition Factorization

Recalls the canonical full-cycle reciprocal sum and cycle-cover partition theory from
`PaperLib.Combinatorics.Derangements.ReciprocalCycleSum` into `Papers.arxiv_2206_02592` and
proves the `Fin n` / `ℂ` statements and concrete witnesses from Section 3 of `arXiv:2206.02592v1`
under standard Lean axioms.

## Main declarations

- `fullCyclesFinset`, `fullCyclesFinset_def`, `mem_fullCyclesFinset_iff`,
  `mem_fullCyclesFinset_iff_isSpanningCycle`, `fullCyclesFinset_eq_filter_isSpanningCycle`
- `cycle_inv_diff_sum_eq_zero`, `spanningCycle_inv_diff_sum_eq_zero`, `cyclicSum_inv_diff_eq_zero`,
  `lemma_3_2`, `lemma_3_2_isSpanningCycle`, `lemma_3_2_fin3_witness`,
  `lemma_3_2_counterexample_fin2`
- `isCycleCoverPartition`, `isCycleCoverPartition_def`, `isCycleCoverPartition_iff`,
  `cycleSumOnFinset`, `cycleSumOnFinset_def`, `cycleSumOnFinset_apply`,
  `derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions`,
  `prod_sign_cycleCoverPartition_eq_one_iff_odd_card`,
  `derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions`,
  `derangements_sign_inv_diff_sum_eq_zero`, `disjointunion_fin3_witness`

## Source correspondence

- `main.tex` (`arXiv:2206.02592v1`):
  - Lemma 3.2 (, lines 243-264): `cycle_inv_diff_sum_eq_zero`,
    `spanningCycle_inv_diff_sum_eq_zero`, `cyclicSum_inv_diff_eq_zero`, `lemma_3_2`,
    `lemma_3_2_isSpanningCycle`, `lemma_3_2_fin3_witness`, `lemma_3_2_counterexample_fin2`
  - Equation (`\eqref{disjointunion}`, lines 293-303): `isCycleCoverPartition`, `cycleSumOnFinset`,
    `derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions`,
    `derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions`,
    `derangements_sign_inv_diff_sum_eq_zero`, `disjointunion_fin3_witness`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_02592

open scoped BigOperators

/-- The `Finset` of full cycles on `α`, i.e., cyclic permutations with no fixed points. -/
noncomputable abbrev fullCyclesFinset := @Equiv.Perm.fullCyclesFinset

/-- Definitional equality for `fullCyclesFinset`. -/
theorem fullCyclesFinset_def (α : Type*) [Fintype α] [DecidableEq α] :
    fullCyclesFinset α = @Finset.filter (Equiv.Perm α) (fun τ ↦ τ.IsCycle ∧ ∀ j : α, τ j ≠ j)
      (Classical.decPred _) Finset.univ := Equiv.Perm.fullCyclesFinset_def α

/-- Membership characterization for `fullCyclesFinset`. -/
theorem mem_fullCyclesFinset_iff {α : Type*} [Fintype α] [DecidableEq α] {τ : Equiv.Perm α} :
    τ ∈ fullCyclesFinset α ↔ τ.IsCycle ∧ ∀ j : α, τ j ≠ j := Equiv.Perm.mem_fullCyclesFinset_iff

/-- Membership in `fullCyclesFinset α` is equivalent to `Equiv.Perm.IsSpanningCycle` for
`2 ≤ Fintype.card α`. -/
theorem mem_fullCyclesFinset_iff_isSpanningCycle {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) {τ : Equiv.Perm α} :
    τ ∈ fullCyclesFinset α ↔ τ.IsSpanningCycle :=
  Equiv.Perm.mem_fullCyclesFinset_iff_isSpanningCycle hcard

/-- For `2 ≤ Fintype.card α`, `fullCyclesFinset α` equals `Finset.univ.filter IsSpanningCycle`. -/
theorem fullCyclesFinset_eq_filter_isSpanningCycle {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    fullCyclesFinset α = Finset.univ.filter Equiv.Perm.IsSpanningCycle :=
  Equiv.Perm.fullCyclesFinset_eq_filter_isSpanningCycle hcard

/-- Vanishing of the full-cycle reciprocal difference sum on `α` when `2 < Fintype.card α` and
`x : α → K` is injective into a field `K`. -/
theorem cycle_inv_diff_sum_eq_zero {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    (hcard : 2 < Fintype.card α) (x : α → K) (hx : Function.Injective x) :
    ∑ τ ∈ fullCyclesFinset α, ∏ j : α, (x (τ j) - x j)⁻¹ = 0 :=
  Equiv.Perm.cycle_inv_diff_sum_eq_zero hcard x hx

/-- Vanishing of the spanning-cycle reciprocal difference sum on `α` when `2 < Fintype.card α` and
`x : α → K` is injective. -/
theorem spanningCycle_inv_diff_sum_eq_zero {K α : Type*} [Field K] [Fintype α] [DecidableEq α]
    (hcard : 2 < Fintype.card α) (x : α → K) (hx : Function.Injective x) :
    ∑ τ ∈ Finset.univ.filter Equiv.Perm.IsSpanningCycle, ∏ j : α, (x (τ j) - x j)⁻¹ = 0 :=
  Equiv.Perm.spanningCycle_inv_diff_sum_eq_zero hcard x hx

/-- Vanishing of `Matrix.cyclicSum` for the Cauchy reciprocal-difference matrix when
`2 < Fintype.card α` and `x : α → K` is injective. -/
theorem cyclicSum_inv_diff_eq_zero {K α : Type*} [Field K] [Fintype α]
    (hcard : 2 < Fintype.card α) (x : α → K) (hx : Function.Injective x) :
    (Matrix.of fun i j : α ↦ (x i - x j)⁻¹).cyclicSum = 0 :=
  Matrix.cyclicSum_inv_diff_eq_zero hcard x hx

/-- Vanishing of the full-cycle reciprocal difference sum on `Fin n` over `ℂ` when `2 < n`. -/
theorem lemma_3_2 {n : ℕ} (hn : 2 < n) (x : Fin n → ℂ) (hx : Function.Injective x) :
    ∑ τ ∈ fullCyclesFinset (Fin n), ∏ j : Fin n, 1 / (x (τ j) - x j) = 0 := by
  simpa only [one_div] using cycle_inv_diff_sum_eq_zero (by simpa using hn) x hx

/-- Vanishing of the spanning-cycle reciprocal difference sum on `Fin n` over `ℂ` when `2 < n`. -/
theorem lemma_3_2_isSpanningCycle {n : ℕ} (hn : 2 < n) (x : Fin n → ℂ)
    (hx : Function.Injective x) :
    ∑ τ ∈ Finset.univ.filter Equiv.Perm.IsSpanningCycle,
      ∏ j : Fin n, 1 / (x (τ j) - x j) = 0 := by
  simpa only [one_div] using spanningCycle_inv_diff_sum_eq_zero (by simpa using hn) x hx

/-- Concrete non-vacuity witness for `lemma_3_2` at `n = 3` and `x = ![0, 1, 2] : Fin 3 → ℂ`. -/
theorem lemma_3_2_fin3_witness :
    let x : Fin 3 → ℂ := ![0, 1, 2]
    Function.Injective x ∧ (fullCyclesFinset (Fin 3)).card = 2 ∧
      ∑ τ ∈ fullCyclesFinset (Fin 3), ∏ j : Fin 3, 1 / (x (τ j) - x j) = 0 := by
  intro x
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hcard : (fullCyclesFinset (Fin 3)).card = 2 := by
    rw [fullCyclesFinset_eq_filter_isSpanningCycle (by decide)]; decide
  exact ⟨hinj, hcard, lemma_3_2 (by decide) x hinj⟩

/-- Sharpness witness for `lemma_3_2` at `n = 2` and `x = ![0, 1] : Fin 2 → ℂ` (sum `-1 ≠ 0`). -/
theorem lemma_3_2_counterexample_fin2 :
    let x : Fin 2 → ℂ := ![0, 1]
    Function.Injective x ∧
      ∑ τ ∈ Finset.univ.filter Equiv.Perm.IsSpanningCycle,
        ∏ j : Fin 2, 1 / (x (τ j) - x j) = -1 ∧
      ∑ τ ∈ Finset.univ.filter Equiv.Perm.IsSpanningCycle,
        ∏ j : Fin 2, 1 / (x (τ j) - x j) ≠ 0 := by
  intro x
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hfilter : (Finset.univ.filter Equiv.Perm.IsSpanningCycle : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.swap 0 1} := by decide
  have hval : ∑ τ ∈ Finset.univ.filter Equiv.Perm.IsSpanningCycle,
      ∏ j : Fin 2, 1 / (x (τ j) - x j) = -1 := by
    rw [hfilter, Finset.sum_singleton, Fin.prod_univ_two]; norm_num [x]
  exact ⟨hinj, hval, by rw [hval]; norm_num⟩

/-- Cycle-cover partition predicate on `Finset (Finset β)`. -/
abbrev isCycleCoverPartition := @Equiv.Perm.IsCycleCoverPartition

/-- Definitional equality for `isCycleCoverPartition`. -/
theorem isCycleCoverPartition_def {β : Type*} [Fintype β] [DecidableEq β]
    (P : Finset (Finset β)) : isCycleCoverPartition P = ((∀ S ∈ P, 2 ≤ S.card) ∧
      (P : Set (Finset β)).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ) :=
  Equiv.Perm.isCycleCoverPartition_def P

/-- Logical characterization of `isCycleCoverPartition`. -/
theorem isCycleCoverPartition_iff {β : Type*} [Fintype β] [DecidableEq β]
    {P : Finset (Finset β)} : isCycleCoverPartition P ↔ (∀ S ∈ P, 2 ≤ S.card) ∧
      (P : Set (Finset β)).PairwiseDisjoint id ∧ P.biUnion id = Finset.univ :=
  Equiv.Perm.isCycleCoverPartition_iff

/-- Full-cycle reciprocal difference sum restricted to `S : Finset β`. -/
noncomputable abbrev cycleSumOnFinset := @Equiv.Perm.cycleSumOnFinset

/-- Definitional equality for `cycleSumOnFinset`. -/
theorem cycleSumOnFinset_def {K β : Type*} [Field K] [DecidableEq β]
    (x : β → K) (S : Finset β) :
    cycleSumOnFinset x S = ∑ c ∈ fullCyclesFinset S, ∏ j : S, (x (c j).1 - x j.1)⁻¹ :=
  Equiv.Perm.cycleSumOnFinset_def x S

/-- Applied evaluation of `cycleSumOnFinset`. -/
theorem cycleSumOnFinset_apply {K β : Type*} [Field K] [DecidableEq β]
    (x : β → K) (S : Finset β) :
    cycleSumOnFinset x S = ∑ c ∈ fullCyclesFinset S, ∏ j : S, (x (c j).1 - x j.1)⁻¹ :=
  Equiv.Perm.cycleSumOnFinset_apply x S

/-- Disjoint-cycle-partition factorization of signed derangement reciprocal difference sums. -/
theorem derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions {K β : Type*} [Field K]
    [Fintype β] [DecidableEq β] (x : β → K) (ε : ℤˣ) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm β ↦ (∀ j, τ j ≠ j) ∧ τ.sign = ε),
        ∏ j : β, (x (τ j) - x j)⁻¹ =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Finset β) ↦
          isCycleCoverPartition P ∧ ∏ S ∈ P, -(-1 : ℤˣ) ^ S.card = ε),
        ∏ S ∈ P, cycleSumOnFinset x S :=
  Equiv.Perm.derangements_sign_inv_diff_sum_eq_sum_cycleCoverPartitions x ε

/-- Sign product characterization for cycle-cover partitions on odd-cardinality types. -/
theorem prod_sign_cycleCoverPartition_eq_one_iff_odd_card {β : Type*} [Fintype β] [DecidableEq β]
    (hodd : Odd (Fintype.card β)) {P : Finset (Finset β)} (hP : isCycleCoverPartition P) :
    (∏ S ∈ P, -(-1 : ℤˣ) ^ S.card = 1) ↔ Odd P.card :=
  Equiv.Perm.prod_sign_cycleCoverPartition_eq_one_iff_odd_card hodd hP

/-- Even-derangement reciprocal difference sum as an odd-block cycle-cover partition sum. -/
theorem derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions {K β : Type*}
    [Field K] [Fintype β] [DecidableEq β] (hodd : Odd (Fintype.card β)) (x : β → K) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm β ↦ (∀ j, τ j ≠ j) ∧ τ.sign = 1),
        ∏ j : β, (x (τ j) - x j)⁻¹ =
      ∑ P ∈ Finset.univ.filter (fun P : Finset (Finset β) ↦ isCycleCoverPartition P ∧ Odd P.card),
        ∏ S ∈ P, cycleSumOnFinset x S :=
  Equiv.Perm.derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions hodd x

/-- Vanishing of signed derangement reciprocal difference sums when every matching derangement
has a cycle of length exceeding `2`. -/
theorem derangements_sign_inv_diff_sum_eq_zero {K β : Type*} [Field K] [Fintype β]
    [DecidableEq β] (x : β → K) (hx : Function.Injective x) (ε : ℤˣ)
    (hgt : ∀ τ : Equiv.Perm β, (∀ j, τ j ≠ j) → τ.sign = ε →
      ∃ c ∈ τ.cycleFactorsFinset, 2 < c.support.card) :
    ∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm β ↦ (∀ j, τ j ≠ j) ∧ τ.sign = ε),
      ∏ j : β, (x (τ j) - x j)⁻¹ = 0 :=
  Equiv.Perm.derangements_sign_inv_diff_sum_eq_zero x hx ε hgt

/-- Concrete non-vacuity witness for
`derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions` at `β = Fin 3` and
`x = ![0, 1, 2] : Fin 3 → ℂ`. -/
theorem disjointunion_fin3_witness :
    let x : Fin 3 → ℂ := ![0, 1, 2]
    let P₀ : Finset (Finset (Fin 3)) := {Finset.univ}
    Odd (Fintype.card (Fin 3)) ∧ isCycleCoverPartition P₀ ∧ P₀.card = 1 ∧ Odd P₀.card ∧
      (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦ (∀ j, τ j ≠ j) ∧ τ.sign = 1),
        ∏ j : Fin 3, (x (τ j) - x j)⁻¹) = 0 ∧
      (∑ P ∈ Finset.univ.filter (fun P : Finset (Finset (Fin 3)) ↦
        isCycleCoverPartition P ∧ Odd P.card), ∏ S ∈ P, cycleSumOnFinset x S) = 0 := by
  intro x P₀
  have hodd : Odd (Fintype.card (Fin 3)) := ⟨1, by decide⟩
  have hP₀ : isCycleCoverPartition P₀ := by
    rw [isCycleCoverPartition_iff]
    exact ⟨fun S hS ↦ by rw [Finset.mem_singleton.mp hS]; decide, by simp [P₀], by simp [P₀]⟩
  have hcard : P₀.card = 1 := by simp [P₀]
  have hoddP₀ : Odd P₀.card := ⟨0, by simp [hcard]⟩
  have hinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hfilter : Finset.univ.filter
      (fun P : Finset (Finset (Fin 3)) ↦ isCycleCoverPartition P ∧ Odd P.card) = {P₀} := by
    simp only [Nat.odd_iff]; decide
  have hrhs : (∑ P ∈ Finset.univ.filter (fun P : Finset (Finset (Fin 3)) ↦
      isCycleCoverPartition P ∧ Odd P.card), ∏ S ∈ P, cycleSumOnFinset x S) = 0 := by
    rw [hfilter, Finset.sum_singleton, Finset.prod_singleton, cycleSumOnFinset_def]
    exact cycle_inv_diff_sum_eq_zero (by decide) (fun a : (Finset.univ : Finset (Fin 3)) ↦ x a.1)
      (hinj.comp Subtype.val_injective)
  have hlhs : (∑ τ ∈ Finset.univ.filter (fun τ : Equiv.Perm (Fin 3) ↦
      (∀ j, τ j ≠ j) ∧ τ.sign = 1), ∏ j : Fin 3, (x (τ j) - x j)⁻¹) = 0 := by
    have h := derangements_sign_one_inv_diff_sum_eq_sum_odd_cycleCoverPartitions hodd x
    simpa [Finset.sum_filter] using h.trans (by simpa [Finset.sum_filter] using hrhs)
  exact ⟨hodd, hP₀, hcard, hoddP₀, hlhs, hrhs⟩

end Papers.arxiv_2206_02592
