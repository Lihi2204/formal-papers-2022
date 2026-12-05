module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sayan Goswami, "An inductive proof of the Bollobás two family theorem", arXiv:2210.17072
(staged TeX source dated 2022-10-31), https://arxiv.org/abs/2210.17072. Original paper
copyright (c) 2022 Sayan Goswami, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Combinatorics.SetFamily.SetPair
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Proof-Step Counterexamples for `arXiv:2210.17072`

This module formalizes compiling counterexamples on genuine `Finset ℕ` set families inside
`Finset.Icc 1 n` to two steps in the proof of Theorem 1 in
`main.tex`:

1. **Expectation and conditional-probability step** (`main.tex`, lines 113–130): setting
   `𝒢₁(x) = {i | x ∉ A i ∧ x ∈ B i}` (`Papers.arxiv_2210_17072.paperSubfamilyIndices`), on
   `X = Finset.Icc 1 3` with `A = fun i ↦ if i = 0 then {1} else {2}` and
   `B = fun i ↦ if i = 0 then {2} else {1, 3}` (all hypotheses of Theorem 1 satisfied, with
   `m = 2` and every `B i` nonempty), the uniform expectation over `x ∈ X` of
   `∑ i ∈ 𝒢₁(x), ((#(A i) + #(B i) - 1).choose #(A i) : ℝ)⁻¹` equals `2 / 3`, whereas
   `∑ i, ((#(A i) + #(B i)).choose #(A i) : ℝ)⁻¹` equals `5 / 6`
   (`Papers.arxiv_2210_17072.exists_counterexample_paper_expectation_ne`). Moreover, no
   normalized real weight function `w` on `X` (`∑ x ∈ X, w x = 1`) satisfies
   `∑ x ∈ B i, w x = |B i| / (|A i| + |B i|)` for all `i`
   (`Papers.arxiv_2210_17072.not_exists_prob_weights_paper_step`).
2. **Empty-right exception scope** (`main.tex`, lines 106–108): on `X = Finset.Icc 1 2` with
   `m = 1`, `A 0 = {1}`, and `B 0 = ∅`, all hypotheses of Theorem 1 hold and `A 0 ≠ X`, yet
   `paperSubfamilyIndices 1 A B x = ∅` for every `x ∈ X`, giving uniform expectation `0 ≠ 1`
   (`Papers.arxiv_2210_17072.exists_counterexample_empty_right_not_full`).

## Main declarations

- `Papers.arxiv_2210_17072.paperSubfamilyIndices`,
  `Papers.arxiv_2210_17072.paperSubfamilyIndices_def`,
  `Papers.arxiv_2210_17072.mem_paperSubfamilyIndices`: index-set formalization of `𝒢₁(x)`.
- `Papers.arxiv_2210_17072.isCrossDisjointPairs_paperSubfamilyIndices_erase`,
  `Papers.arxiv_2210_17072.paperSubfamilyIndices_subset_erase`: verification that restricting
  `(A i, (B i).erase x)` to `paperSubfamilyIndices m A B x` preserves `Finset.IsCrossDisjointPairs`
  and stays supported inside `X.erase x`.
- `Papers.arxiv_2210_17072.exists_counterexample_paper_expectation_ne`: counterexample on
  `Finset.Icc 1 3` showing the uniform expectation `2 / 3` differs from the target sum `5 / 6` and
  `#(B 0) / #X = 1 / 3 ≠ 1 / 2 = #(B 0) / #(A 0 ∪ B 0)`.
- `Papers.arxiv_2210_17072.not_exists_prob_weights_paper_step`: impossibility of any probability
  weights on `Finset.Icc 1 3` satisfying `ℙ(x ∈ B i) = |B i| / (|A i| + |B i|)` simultaneously for
  both pairs.
- `Papers.arxiv_2210_17072.exists_counterexample_empty_right_not_full`: counterexample on
  `Finset.Icc 1 2` with `m = 1`, `A 0 = {1} ≠ X`, and `B 0 = ∅`.

## Source correspondence

- `main.tex` (`arXiv:2210.17072v1`):
  - Proof lines 105–112 (`𝒢₁(x)`, empty-`B_i` remark, and cross-disjointness over `X \ {x}`):
    `Papers.arxiv_2210_17072.paperSubfamilyIndices`,
    `Papers.arxiv_2210_17072.isCrossDisjointPairs_paperSubfamilyIndices_erase`,
    `Papers.arxiv_2210_17072.paperSubfamilyIndices_subset_erase`,
    `Papers.arxiv_2210_17072.exists_counterexample_empty_right_not_full`.
  - Proof lines 113–130 (expectation and conditional-probability chain):
    `Papers.arxiv_2210_17072.exists_counterexample_paper_expectation_ne`,
    `Papers.arxiv_2210_17072.not_exists_prob_weights_paper_step`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for full prose commentary; the
repaired inductive proof of Theorem 1 itself is formalized in
`Papers/arxiv_2210_17072/InductiveProof.lean`.
-/

public section

namespace Papers.arxiv_2210_17072

open Finset PaperLib.Finset

section PaperSubfamily

/-- The subfamily index set `{i : Fin m | x ∉ A i ∧ x ∈ B i}` corresponding to `𝒢₁(x)` in the
attempted inductive step. -/
@[expose] def paperSubfamilyIndices {α : Type*} [DecidableEq α] (m : ℕ) (A B : Fin m → Finset α)
    (x : α) : Finset (Fin m) :=
  Finset.univ.filter fun i ↦ x ∉ A i ∧ x ∈ B i

/-- Definitional unfolding of `Papers.arxiv_2210_17072.paperSubfamilyIndices`. -/
lemma paperSubfamilyIndices_def {α : Type*} [DecidableEq α] (m : ℕ) (A B : Fin m → Finset α)
    (x : α) :
    paperSubfamilyIndices m A B x = Finset.univ.filter fun i ↦ x ∉ A i ∧ x ∈ B i :=
  rfl

/-- Membership characterization for `Papers.arxiv_2210_17072.paperSubfamilyIndices`. -/
@[simp, grind =]
lemma mem_paperSubfamilyIndices {α : Type*} [DecidableEq α] {m : ℕ} {A B : Fin m → Finset α}
    {x : α} {i : Fin m} :
    i ∈ paperSubfamilyIndices m A B x ↔ x ∉ A i ∧ x ∈ B i := by
  simp [paperSubfamilyIndices]

/-- The paper's subfamily `(A i, (B i).erase x)` restricted to `paperSubfamilyIndices m A B x`
preserves cross-disjointness (verifying `main.tex`, lines 109–112). -/
theorem isCrossDisjointPairs_paperSubfamilyIndices_erase {α : Type*} [DecidableEq α]
    {m : ℕ} {A B : Fin m → Finset α} (h : IsCrossDisjointPairs A B) (x : α) :
    IsCrossDisjointPairs
      (fun i : paperSubfamilyIndices m A B x ↦ A i.1)
      (fun i : paperSubfamilyIndices m A B x ↦ (B i.1).erase x) := by
  refine ⟨fun i ↦ (h.disjoint i.1).mono_right (Finset.erase_subset x (B i.1)),
    fun i j hij hdisj ↦ ?_⟩
  rcases Finset.not_disjoint_iff.1 (h.not_disjoint (Subtype.coe_ne_coe.2 hij)) with ⟨y, hyA, hyB⟩
  have hyx : y ≠ x := by
    rintro rfl
    exact (mem_paperSubfamilyIndices.1 i.2).1 hyA
  exact Finset.disjoint_left.1 hdisj hyA (Finset.mem_erase.2 ⟨hyx, hyB⟩)

/-- When `A i ⊆ X` and `B i ⊆ X`, every pair `(A i, (B i).erase x)` indexed by
`paperSubfamilyIndices m A B x` is supported in `X.erase x` (verifying `main.tex`,
lines 110–112). -/
theorem paperSubfamilyIndices_subset_erase {α : Type*} [DecidableEq α]
    {m : ℕ} {X : Finset α} {A B : Fin m → Finset α} {x : α}
    (hA : ∀ i, A i ⊆ X) (hB : ∀ i, B i ⊆ X)
    {i : Fin m} (hi : i ∈ paperSubfamilyIndices m A B x) :
    A i ⊆ X.erase x ∧ (B i).erase x ⊆ X.erase x :=
  ⟨Finset.subset_erase.2 ⟨hA i, (mem_paperSubfamilyIndices.1 hi).1⟩,
    Finset.erase_subset_erase x (hB i)⟩

end PaperSubfamily

section Counterexamples

/-- Counterexample on `X = Finset.Icc 1 3` with `m = 2`, `A 0 = {1}`, `A 1 = {2}`, `B 0 = {2}`,
and `B 1 = {1, 3}`: every cross-disjointness hypothesis holds (with every `B i` nonempty), yet
`(#(B 0) : ℝ) / (#X : ℝ) ≠ (#(B 0) : ℝ) / (#(A 0 ∪ B 0) : ℝ)` and the uniform expectation over
`x ∈ X` of `∑ i ∈ paperSubfamilyIndices 2 A B x, ...` equals `2 / 3 ≠ 5 / 6`. -/
theorem exists_counterexample_paper_expectation_ne :
    let X : Finset ℕ := Finset.Icc 1 3
    let A : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {1} else {2}
    let B : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {2} else {1, 3}
    (∀ i, A i ⊆ X) ∧
      (∀ i, B i ⊆ X) ∧
      IsCrossDisjointPairs A B ∧
      (∀ i, (B i).Nonempty) ∧
      (#(B 0) : ℝ) / (#X : ℝ) ≠ (#(B 0) : ℝ) / (#(A 0 ∪ B 0) : ℝ) ∧
      ((#X : ℝ)⁻¹ * ∑ x ∈ X, ∑ i ∈ paperSubfamilyIndices 2 A B x,
        (1 : ℝ) / ((#(A i) + #(B i) - 1).choose #(A i) : ℝ)) = 2 / 3 ∧
      (∑ i : Fin 2, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ)) = 5 / 6 ∧
      ((#X : ℝ)⁻¹ * ∑ x ∈ X, ∑ i ∈ paperSubfamilyIndices 2 A B x,
        (1 : ℝ) / ((#(A i) + #(B i) - 1).choose #(A i) : ℝ)) ≠
        ∑ i : Fin 2, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ) := by
  intro X A B
  have hAX : ∀ i, A i ⊆ X := by
    intro i
    fin_cases i <;> decide
  have hBX : ∀ i, B i ⊆ X := by
    intro i
    fin_cases i <;> decide
  have hcross : IsCrossDisjointPairs A B := by
    rw [isCrossDisjointPairs_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> (first | exact False.elim (hij rfl) | decide)
  have hBne : ∀ i, (B i).Nonempty := by
    intro i
    fin_cases i <;> decide
  have hprob : (#(B 0) : ℝ) / (#X : ℝ) ≠ (#(B 0) : ℝ) / (#(A 0 ∪ B 0) : ℝ) := by
    have hXcard : #X = 3 := by decide
    have hAB0 : #(A 0 ∪ B 0) = 2 := by decide
    have hB0 : #(B 0) = 1 := by decide
    rw [hXcard, hAB0, hB0]
    norm_num
  have hXeq : X = {1, 2, 3} := by decide
  have hlhs :
      ((#X : ℝ)⁻¹ * ∑ x ∈ X, ∑ i ∈ paperSubfamilyIndices 2 A B x,
        (1 : ℝ) / ((#(A i) + #(B i) - 1).choose #(A i) : ℝ)) = 2 / 3 := by
    have hXcard : #X = 3 := by decide
    have h1 : paperSubfamilyIndices 2 A B 1 = {1} := by decide
    have h2 : paperSubfamilyIndices 2 A B 2 = {0} := by decide
    have h3 : paperSubfamilyIndices 2 A B 3 = {1} := by decide
    have hc0 : (#(A 0) + #(B 0) - 1).choose #(A 0) = 1 := by decide
    have hc1 : (#(A 1) + #(B 1) - 1).choose #(A 1) = 2 := by decide
    rw [hXcard, hXeq]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, h1, h2, h3, hc0, hc1]
    norm_num
  have hrhs :
      (∑ i : Fin 2, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ)) = 5 / 6 := by
    have hc0 : (#(A 0) + #(B 0)).choose #(A 0) = 2 := by decide
    have hc1 : (#(A 1) + #(B 1)).choose #(A 1) = 3 := by decide
    rw [Fin.sum_univ_two, hc0, hc1]
    norm_num
  refine ⟨hAX, hBX, hcross, hBne, hprob, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Nonexistence of any probability weights on `X = Finset.Icc 1 3` matching
`|B i| / (|A i| + |B i|)` for `A 0 = {1}`, `A 1 = {2}`, `B 0 = {2}`, and `B 1 = {1, 3}`: since
`B 0 = {2}` and `B 1 = {1, 3}` partition `X`, any `w : ℕ → ℝ` with `∑ x ∈ X, w x = 1` satisfies
`(∑ x ∈ B 0, w x) + (∑ x ∈ B 1, w x) = 1`, whereas `1 / 2 + 2 / 3 = 7 / 6 ≠ 1`. -/
theorem not_exists_prob_weights_paper_step :
    let X : Finset ℕ := Finset.Icc 1 3
    let A : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {1} else {2}
    let B : Fin 2 → Finset ℕ := fun i ↦ if i = 0 then {2} else {1, 3}
    (∀ i, A i ⊆ X) ∧
      (∀ i, B i ⊆ X) ∧
      IsCrossDisjointPairs A B ∧
      ¬ ∃ w : ℕ → ℝ,
        (∑ x ∈ X, w x = 1) ∧
          ∀ i : Fin 2, ∑ x ∈ B i, w x = (#(B i) : ℝ) / ((#(A i) + #(B i) : ℕ) : ℝ) := by
  intro X A B
  have hAX : ∀ i, A i ⊆ X := by
    intro i
    fin_cases i <;> decide
  have hBX : ∀ i, B i ⊆ X := by
    intro i
    fin_cases i <;> decide
  have hcross : IsCrossDisjointPairs A B := by
    rw [isCrossDisjointPairs_iff]
    refine ⟨fun i ↦ by fin_cases i <;> decide, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j <;> (first | exact False.elim (hij rfl) | decide)
  refine ⟨hAX, hBX, hcross, ?_⟩
  rintro ⟨w, hsum, hw⟩
  have h0 := hw 0
  have h1 := hw 1
  have hXeq : X = {1, 2, 3} := by decide
  have hsum' : w 1 + w 2 + w 3 = 1 := by
    rw [hXeq] at hsum
    simpa [Finset.sum_insert, add_assoc] using hsum
  have hw0 : w 2 = 1 / 2 := by
    simpa [A, B] using h0
  have hw1 : w 1 + w 3 = 2 / 3 := by
    simpa [A, B, Finset.sum_pair] using h1
  linarith

/-- Counterexample on `X = Finset.Icc 1 2` with `m = 1`, `A 0 = {1}`, and `B 0 = ∅`: every
cross-disjointness hypothesis holds and `A 0 ≠ X` (so the family is not `({X}, {∅})`), yet
`paperSubfamilyIndices 1 A B x = ∅` for all `x ∈ X`, giving uniform expectation `0 ≠ 1`. -/
theorem exists_counterexample_empty_right_not_full :
    let X : Finset ℕ := Finset.Icc 1 2
    let A : Fin 1 → Finset ℕ := fun _ ↦ {1}
    let B : Fin 1 → Finset ℕ := fun _ ↦ ∅
    (∀ i, A i ⊆ X) ∧
      (∀ i, B i ⊆ X) ∧
      IsCrossDisjointPairs A B ∧
      A 0 ≠ X ∧
      (∀ x ∈ X, paperSubfamilyIndices 1 A B x = ∅) ∧
      ((#X : ℝ)⁻¹ * ∑ x ∈ X, ∑ i ∈ paperSubfamilyIndices 1 A B x,
        (1 : ℝ) / ((#(A i) + #(B i) - 1).choose #(A i) : ℝ)) = 0 ∧
      (∑ i : Fin 1, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ)) = 1 := by
  intro X A B
  have hAX : ∀ i, A i ⊆ X := by
    intro i
    fin_cases i
    decide
  have hBX : ∀ i, B i ⊆ X := fun _ ↦ Finset.empty_subset X
  have hcross : IsCrossDisjointPairs A B := by
    rw [isCrossDisjointPairs_iff]
    refine ⟨fun i ↦ by fin_cases i; simp [B], fun i j hij ↦ ?_⟩
    fin_cases i
    fin_cases j
    exact False.elim (hij rfl)
  have hne : A 0 ≠ X := by decide
  have hEmpty : ∀ x ∈ X, paperSubfamilyIndices 1 A B x = ∅ := by
    intro x _
    ext i
    fin_cases i
    simp [B]
  have hlhs :
      ((#X : ℝ)⁻¹ * ∑ x ∈ X, ∑ i ∈ paperSubfamilyIndices 1 A B x,
        (1 : ℝ) / ((#(A i) + #(B i) - 1).choose #(A i) : ℝ)) = 0 := by
    have hzero :
        ∑ x ∈ X, ∑ i ∈ paperSubfamilyIndices 1 A B x,
          (1 : ℝ) / ((#(A i) + #(B i) - 1).choose #(A i) : ℝ) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [hEmpty x hx, Finset.sum_empty]
    rw [hzero, mul_zero]
  have hrhs : (∑ i : Fin 1, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ)) = 1 := by
    norm_num [A, B]
  exact ⟨hAX, hBX, hcross, hne, hEmpty, hlhs, hrhs⟩

end Counterexamples

end Papers.arxiv_2210_17072
