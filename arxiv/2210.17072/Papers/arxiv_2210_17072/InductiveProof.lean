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

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# An Inductive Proof of Bollobás's Two-Family Theorem

This module formalizes an elementary inductive proof of Bollobás's two-family theorem (set-pairs
inequality), repairing the inductive step of Goswami (`arXiv:2210.17072`) by restricting at each
ambient element `x ∈ S` to `{i ∈ s | x ∉ A i}` with pairs `(A i, (B i).erase x)`.

1. **Injectivity and empty-right subsingleton reduction**: in any cross-disjoint family `(A, B)`,
   both `A` and `B` are injective
   (`Papers.arxiv_2210_17072.isCrossDisjointPairs_injective_left`,
   `Papers.arxiv_2210_17072.isCrossDisjointPairs_injective_right`), and the presence of any empty
   `B i` forces at most one pair
   (`Papers.arxiv_2210_17072.subsingleton_of_isCrossDisjointPairs_exists_empty_right`,
   `Papers.arxiv_2210_17072.card_le_one_of_isCrossDisjointPairs_exists_empty_right`).
2. **Repaired inductive step and double-counting identity**: for every `x`, the family
   `(A i, (B i).erase x)` restricted to `{i ∈ s | x ∉ A i}` remains cross-disjoint
   (`Papers.arxiv_2210_17072.isCrossDisjointPairs_filter_notMem_erase`). When every `B i` is
   nonempty and `A i, B i ⊆ S`, summing over `x ∈ S` yields the exact identity
   `∑ x ∈ S, ∑ i ∈ {i ∈ s | x ∉ A i}, ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ =
   (#S : 𝕜) * ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹`
   (`Papers.arxiv_2210_17072.sum_erase_inv_choose_eq_card_mul`).
3. **Inductive proof of Bollobás's two-family theorem**: induction on `#S` proves
   `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_of_subset_inductive` and the unrestricted
   bound `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_inductive`, specializing to
   `Papers.arxiv_2210_17072.bollobas_two_family_Icc` over `{1, ..., n}` and the equality witness
   `Papers.arxiv_2210_17072.exists_bollobas_two_family_Icc_eq_one`.

## Main declarations

- `Papers.arxiv_2210_17072.isCrossDisjointPairs_injective_left`,
  `Papers.arxiv_2210_17072.isCrossDisjointPairs_injective_right`: injectivity of both set
  families.
- `Papers.arxiv_2210_17072.subsingleton_of_isCrossDisjointPairs_exists_empty_right`,
  `Papers.arxiv_2210_17072.card_le_one_of_isCrossDisjointPairs_exists_empty_right`: empty-set
  reduction to `≤ 1` pair.
- `Papers.arxiv_2210_17072.isCrossDisjointPairs_filter_notMem_erase`,
  `Papers.arxiv_2210_17072.sum_erase_inv_choose_eq_card_mul`: repaired inductive subfamily and
  exact sum identity.
- `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_of_subset_inductive`,
  `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_inductive`: general inductive proofs of
  Bollobás's two-family inequality.
- `Papers.arxiv_2210_17072.bollobas_two_family_Icc`: Bollobás's two-family theorem over
  `Finset.Icc 1 n` in `ℝ`.
- `Papers.arxiv_2210_17072.exists_bollobas_two_family_Icc_eq_one`: intended-domain
  equality-attaining witness on `Finset.Icc 1 3`.

## Source correspondence

- `main.tex`:
  - `\begin{thm}` (lines 94–100): `Papers.arxiv_2210_17072.bollobas_two_family_Icc`,
    `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_inductive`.
  - `\begin{proof}` (lines 102–132): repaired via
    `Papers.arxiv_2210_17072.isCrossDisjointPairs_filter_notMem_erase`,
    `Papers.arxiv_2210_17072.sum_erase_inv_choose_eq_card_mul`, and
    `Papers.arxiv_2210_17072.sum_inv_choose_add_le_one_of_subset_inductive`.

## Formalization notes

Two repairable proof-step gaps in `main.tex` (`arXiv:2210.17072v1`,
lines 106–108 and 113–130) are documented with compiling counterexamples in
`Papers/arxiv_2210_17072/Errata.lean` and under `## Formalization Notes` in
`README.md`; Theorem 1 itself holds unconditionally as proved here by the
repaired induction.
-/

public section

namespace Papers.arxiv_2210_17072

open Finset PaperLib.Finset

section InjectivityAndReduction

variable {α ι : Type*}

/-- In any cross-disjoint pair family `(A, B)`, the left indexing map `A` is injective. -/
theorem isCrossDisjointPairs_injective_left {A B : ι → Finset α}
    (h : IsCrossDisjointPairs A B) : Function.Injective A := by
  intro i j hij
  by_contra hne
  exact (h.not_disjoint hne) (hij ▸ h.disjoint j)

/-- In any cross-disjoint pair family `(A, B)`, the right indexing map `B` is injective. -/
theorem isCrossDisjointPairs_injective_right {A B : ι → Finset α}
    (h : IsCrossDisjointPairs A B) : Function.Injective B :=
  isCrossDisjointPairs_injective_left h.symm

/-- If a cross-disjoint pair family `(A, B)` has `B i = ∅` for some `i : ι`, then `ι` is a
`Subsingleton`. -/
theorem subsingleton_of_isCrossDisjointPairs_exists_empty_right {A B : ι → Finset α}
    (h : IsCrossDisjointPairs A B) (hB : ∃ i, B i = ∅) : Subsingleton ι := by
  rcases hB with ⟨i, hi⟩
  refine ⟨fun j k ↦ ?_⟩
  have eq_i : ∀ l, l = i := fun l ↦ by
    by_contra hne
    have hnd := h.not_disjoint hne
    rw [hi] at hnd
    exact hnd (disjoint_empty_right _)
  exact (eq_i j).trans (eq_i k).symm

/-- If a cross-disjoint pair family on a finite index set `s : Finset ι` contains an empty right
set `B i = ∅`, then `#s ≤ 1`. -/
theorem card_le_one_of_isCrossDisjointPairs_exists_empty_right
    {s : Finset ι} {A B : ι → Finset α}
    (h : IsCrossDisjointPairs (fun i : s ↦ A i.1) (fun i : s ↦ B i.1))
    (hB : ∃ i ∈ s, B i = ∅) : #s ≤ 1 := by
  rcases hB with ⟨i, hi, hBi⟩
  have : Subsingleton s :=
    subsingleton_of_isCrossDisjointPairs_exists_empty_right h ⟨⟨i, hi⟩, hBi⟩
  rw [← Fintype.card_coe]
  exact Fintype.card_le_one_iff_subsingleton.2 this

end InjectivityAndReduction

section RepairedInductiveStep

private lemma mul_choose_add_succ_eq (a b : ℕ) :
    (b + 1) * (a + (b + 1)).choose a = (a + (b + 1)) * (a + b).choose a := by
  have h1 : (a + (b + 1)).choose a = (a + (b + 1)).choose (b + 1) := Nat.choose_symm_add
  have h2 : (a + b).choose a = (a + b).choose b := Nat.choose_symm_add
  rw [h1, h2, Nat.mul_comm (b + 1)]
  simpa [Nat.add_assoc] using (Nat.add_one_mul_choose_eq (a + b) b).symm

private lemma card_mul_inv_choose_pred_eq {𝕜 : Type*} [Semifield 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (b : 𝕜) * ((a + (b - 1)).choose a : 𝕜)⁻¹ =
      ((a + b : ℕ) : 𝕜) * ((a + b).choose a : 𝕜)⁻¹ := by
  rcases Nat.exists_eq_succ_of_ne_zero hb.ne' with ⟨b', rfl⟩
  simp only [Nat.add_one_sub_one]
  have hp1 : ((a + b').choose a : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.2 (PaperLib.Nat.choose_add_pos a b').ne'
  have hp2 : ((a + (b' + 1)).choose a : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.2 (PaperLib.Nat.choose_add_pos a (b' + 1)).ne'
  apply mul_right_cancel₀ hp2
  apply mul_right_cancel₀ hp1
  calc
    ((b' + 1 : ℕ) : 𝕜) * ((a + b').choose a : 𝕜)⁻¹ *
        ((a + (b' + 1)).choose a : 𝕜) * ((a + b').choose a : 𝕜)
        = ((b' + 1 : ℕ) : 𝕜) * ((a + (b' + 1)).choose a : 𝕜) *
            (((a + b').choose a : 𝕜)⁻¹ * ((a + b').choose a : 𝕜)) := by
          simp only [mul_assoc, mul_left_comm]
    _ = ((b' + 1 : ℕ) : 𝕜) * ((a + (b' + 1)).choose a : 𝕜) := by
          rw [inv_mul_cancel₀ hp1, mul_one]
    _ = ((a + (b' + 1) : ℕ) : 𝕜) * ((a + b').choose a : 𝕜) := by
          exact_mod_cast mul_choose_add_succ_eq a b'
    _ = ((a + (b' + 1) : ℕ) : 𝕜) *
          (((a + (b' + 1)).choose a : 𝕜)⁻¹ * ((a + (b' + 1)).choose a : 𝕜)) *
            ((a + b').choose a : 𝕜) := by
          rw [inv_mul_cancel₀ hp2, mul_one]
    _ = ((a + (b' + 1) : ℕ) : 𝕜) * ((a + (b' + 1)).choose a : 𝕜)⁻¹ *
          ((a + (b' + 1)).choose a : 𝕜) * ((a + b').choose a : 𝕜) := by
          simp only [mul_assoc]

/-- Given a cross-disjoint family `(A, B)` on `s : Finset ι` and an element `x : α`, restricting to
`{i ∈ s | x ∉ A i}` and erasing `x` from each `B i` preserves cross-disjointness. -/
theorem isCrossDisjointPairs_filter_notMem_erase {α ι : Type*} [DecidableEq α]
    {s : Finset ι} {A B : ι → Finset α}
    (h : IsCrossDisjointPairs (fun i : s ↦ A i.1) (fun i : s ↦ B i.1)) (x : α) :
    IsCrossDisjointPairs
      (fun i : {i ∈ s | x ∉ A i} ↦ A i.1)
      (fun i : {i ∈ s | x ∉ A i} ↦ (B i.1).erase x) := by
  rw [isCrossDisjointPairs_iff]
  refine ⟨fun i ↦ ?_, fun i j hij hdisj ↦ ?_⟩
  · have hi : i.1 ∈ s := (Finset.mem_filter.1 i.2).1
    exact (h.disjoint ⟨i.1, hi⟩).mono_right (Finset.erase_subset _ _)
  · have hi : i.1 ∈ s := (Finset.mem_filter.1 i.2).1
    have hj : j.1 ∈ s := (Finset.mem_filter.1 j.2).1
    have hix : x ∉ A i.1 := (Finset.mem_filter.1 i.2).2
    have hne : (⟨i.1, hi⟩ : s) ≠ ⟨j.1, hj⟩ :=
      fun hEq ↦ hij (Subtype.ext (congrArg (Subtype.val : s → ι) hEq))
    rcases Finset.not_disjoint_iff.1 (h.not_disjoint hne) with ⟨y, hyA, hyB⟩
    have hyx : y ≠ x := fun hxy ↦ hix (hxy ▸ hyA)
    exact (Finset.not_disjoint_iff.2 ⟨y, hyA, Finset.mem_erase.2 ⟨hyx, hyB⟩⟩) hdisj

private lemma inner_sum_erase_eq {α 𝕜 : Type*} [DecidableEq α]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {S A B : Finset α} (hAS : A ⊆ S) (hBS : B ⊆ S) (hAB : Disjoint A B) (hBne : B.Nonempty) :
    ∑ x ∈ S with x ∉ A, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ =
      (#S : 𝕜) * ((#A + #B).choose #A : 𝕜)⁻¹ := by
  have hS_split : S.filter (fun x ↦ x ∉ A) = S \ A := by
    ext x
    simp [Finset.mem_sdiff]
  rw [hS_split]
  have hBsub : B ⊆ S \ A := fun x hx ↦
    Finset.mem_sdiff.2 ⟨hBS hx, Finset.disjoint_right.1 hAB hx⟩
  rw [← Finset.sum_sdiff hBsub]
  have h1 : ∑ x ∈ (S \ A) \ B, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ =
      (#((S \ A) \ B) : 𝕜) * ((#A + #B).choose #A : 𝕜)⁻¹ := by
    trans ∑ _x ∈ (S \ A) \ B, ((#A + #B).choose #A : 𝕜)⁻¹
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
      rw [Finset.erase_eq_of_notMem hxB]
    · simp
  have h2 : ∑ x ∈ B, ((#A + #(B.erase x)).choose #A : 𝕜)⁻¹ =
      (#B : 𝕜) * ((#A + (#B - 1)).choose #A : 𝕜)⁻¹ := by
    trans ∑ _x ∈ B, ((#A + (#B - 1)).choose #A : 𝕜)⁻¹
    · refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.card_erase_of_mem hx]
    · simp
  rw [h1, h2, card_mul_inv_choose_pred_eq #A hBne.card_pos]
  have hcard_le : #A + #B ≤ #S := by
    rw [← Finset.card_union_of_disjoint hAB]
    exact Finset.card_le_card (Finset.union_subset hAS hBS)
  have hcard_rest : #((S \ A) \ B) = #S - #A - #B := by
    rw [Finset.card_sdiff_of_subset hBsub, Finset.card_sdiff_of_subset hAS]
  have hsum_nat : #((S \ A) \ B) + (#A + #B) = #S := by omega
  rw [← add_mul]
  congr 1
  exact_mod_cast hsum_nat

/-- Exact double-counting identity for the repaired inductive step: when `A i ⊆ S`, `B i ⊆ S`,
`Disjoint (A i) (B i)`, and `(B i).Nonempty` for all `i ∈ s`, summing the reciprocal binomial
weights of `(A i, (B i).erase x)` over `i ∈ s` with `x ∉ A i` and `x ∈ S` equals `(#S : 𝕜)` times
the original sum over `s`. -/
theorem sum_erase_inv_choose_eq_card_mul {α ι 𝕜 : Type*} [DecidableEq α]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {S : Finset α} {s : Finset ι} {A B : ι → Finset α}
    (hA : ∀ i ∈ s, A i ⊆ S) (hB : ∀ i ∈ s, B i ⊆ S)
    (hdisj : ∀ i ∈ s, Disjoint (A i) (B i)) (hBne : ∀ i ∈ s, (B i).Nonempty) :
    ∑ x ∈ S, ∑ i ∈ {i ∈ s | x ∉ A i}, ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ =
      (#S : 𝕜) * ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ := by
  classical
  calc
    ∑ x ∈ S, ∑ i ∈ {i ∈ s | x ∉ A i}, ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹
        = ∑ x ∈ S, ∑ i ∈ s,
            (if x ∉ A i then ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ i ∈ s, ∑ x ∈ S,
            (if x ∉ A i then ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ else 0) :=
          Finset.sum_comm
    _ = ∑ i ∈ s, ∑ x ∈ S with x ∉ A i,
            ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_filter]
    _ = ∑ i ∈ s, (#S : 𝕜) * ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          exact inner_sum_erase_eq (hA i hi) (hB i hi) (hdisj i hi) (hBne i hi)
    _ = (#S : 𝕜) * ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ :=
          (Finset.mul_sum _ _ _).symm

end RepairedInductiveStep

section InductiveBollobas

private lemma sum_inv_choose_add_le_one_of_card_le_one {α ι 𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {s : Finset ι} {A B : ι → Finset α} (hs : #s ≤ 1) :
    ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hs with h0 | h1
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
    exact zero_le_one
  · rcases Finset.card_eq_one.1 h1 with ⟨i, rfl⟩
    rw [Finset.sum_singleton]
    have hpos : (1 : 𝕜) ≤ ((#(A i) + #(B i)).choose #(A i) : 𝕜) := by
      exact_mod_cast PaperLib.Nat.one_le_choose_add #(A i) #(B i)
    exact inv_le_one_of_one_le₀ hpos

/-- **Bollobás's Set-Pairs Inequality (Inductive Proof on Bounded Finite Ground Sets)**: for any
finite ground set `S : Finset α`, finite index subset `s : Finset ι`, and cross-disjoint family
`(A, B)` supported in `S`, the sum `∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹` is at most
`1` in any strictly ordered semifield `𝕜`, proved directly by induction on `#S`. -/
theorem sum_inv_choose_add_le_one_of_subset_inductive {α ι 𝕜 : Type*}
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {S : Finset α} {s : Finset ι} {A B : ι → Finset α}
    (hA : ∀ i ∈ s, A i ⊆ S) (hB : ∀ i ∈ s, B i ⊆ S)
    (hcross : IsCrossDisjointPairs (fun i : s ↦ A i.1) (fun i : s ↦ B i.1)) :
    ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 := by
  classical
  suffices h : ∀ n (S : Finset α), #S = n → ∀ (s : Finset ι) (A B : ι → Finset α),
      (∀ i ∈ s, A i ⊆ S) → (∀ i ∈ s, B i ⊆ S) →
      IsCrossDisjointPairs (fun i : s ↦ A i.1) (fun i : s ↦ B i.1) →
      ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 from
    h #S S rfl s A B hA hB hcross
  intro n
  induction n with
  | zero =>
    intro S hS s A B hA _ hcross
    have hs_empty : S = ∅ := Finset.card_eq_zero.1 hS
    have hs_le : #s ≤ 1 := by
      by_contra hgt
      have h1 : 1 < #s := Nat.lt_of_not_le hgt
      rcases Finset.one_lt_card.1 h1 with ⟨i, hi, j, hj, hij⟩
      have hne : (⟨i, hi⟩ : s) ≠ ⟨j, hj⟩ := fun hEq ↦ hij (congrArg Subtype.val hEq)
      have hAi : A i = ∅ := Finset.subset_empty.1 (hs_empty ▸ hA i hi)
      have hnd := hcross.not_disjoint hne
      rw [hAi] at hnd
      exact hnd (Finset.disjoint_empty_left _)
    exact sum_inv_choose_add_le_one_of_card_le_one hs_le
  | succ k ih =>
    intro S hS s A B hA hB hcross
    by_cases hs1 : #s ≤ 1
    · exact sum_inv_choose_add_le_one_of_card_le_one hs1
    · have hBne : ∀ i ∈ s, (B i).Nonempty := by
        intro i hi
        by_contra hEmp
        have hBi : B i = ∅ := Finset.not_nonempty_iff_eq_empty.1 hEmp
        exact hs1 (card_le_one_of_isCrossDisjointPairs_exists_empty_right hcross ⟨i, hi, hBi⟩)
      have hdisj : ∀ i ∈ s, Disjoint (A i) (B i) := fun i hi ↦ hcross.disjoint ⟨i, hi⟩
      have hx_le : ∀ x ∈ S,
          ∑ i ∈ {i ∈ s | x ∉ A i}, ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹ ≤ 1 := by
        intro x hx
        have hS' : #(S.erase x) = k := by
          rw [Finset.card_erase_of_mem hx, hS, Nat.add_one_sub_one]
        have hA' : ∀ i ∈ {i ∈ s | x ∉ A i}, A i ⊆ S.erase x := fun i hi ↦
          Finset.subset_erase.2 ⟨hA i (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
        have hB' : ∀ i ∈ {i ∈ s | x ∉ A i}, (B i).erase x ⊆ S.erase x := fun i hi ↦
          Finset.erase_subset_erase x (hB i (Finset.mem_filter.1 hi).1)
        exact ih (S.erase x) hS' {i ∈ s | x ∉ A i} A (fun i ↦ (B i).erase x) hA' hB'
          (isCrossDisjointPairs_filter_notMem_erase hcross x)
      have hsum_le :
          (#S : 𝕜) * ∑ i ∈ s, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ (#S : 𝕜) := by
        rw [← sum_erase_inv_choose_eq_card_mul hA hB hdisj hBne]
        calc
          ∑ x ∈ S, ∑ i ∈ {i ∈ s | x ∉ A i},
              ((#(A i) + #((B i).erase x)).choose #(A i) : 𝕜)⁻¹
              ≤ ∑ _x ∈ S, (1 : 𝕜) := Finset.sum_le_sum fun x hx ↦ hx_le x hx
          _ = (#S : 𝕜) := by simp
      have hSpos : (0 : 𝕜) < (#S : 𝕜) := by
        rw [hS]
        exact Nat.cast_pos.2 (Nat.succ_pos k)
      exact le_of_mul_le_mul_left (by simpa [mul_one] using hsum_le) hSpos

/-- **Bollobás's Set-Pairs Inequality (Inductive Proof on Arbitrary Ground Types)**: for any
finite index type `ι`, arbitrary ground type `α`, cross-disjoint family `(A, B)`, and strictly
ordered semifield `𝕜`, `∑ i : ι, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1`, proved via the
inductive bound over `Finset.univ.biUnion fun i ↦ A i ∪ B i`. -/
theorem sum_inv_choose_add_le_one_inductive {α ι 𝕜 : Type*} [Fintype ι]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {A B : ι → Finset α} (hcross : IsCrossDisjointPairs A B) :
    ∑ i : ι, ((#(A i) + #(B i)).choose #(A i) : 𝕜)⁻¹ ≤ 1 := by
  classical
  let S : Finset α := Finset.univ.biUnion fun i ↦ A i ∪ B i
  have hA : ∀ i ∈ (Finset.univ : Finset ι), A i ⊆ S := fun i _ x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hx⟩
  have hB : ∀ i ∈ (Finset.univ : Finset ι), B i ⊆ S := fun i _ x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hx⟩
  have hcross' :
      IsCrossDisjointPairs
        (fun i : (Finset.univ : Finset ι) ↦ A i.1)
        (fun i : (Finset.univ : Finset ι) ↦ B i.1) := by
    rw [isCrossDisjointPairs_iff]
    refine ⟨fun i ↦ hcross.disjoint i.1, fun i j hij ↦ hcross.not_disjoint ?_⟩
    exact fun hEq ↦ hij (Subtype.ext hEq)
  simpa using sum_inv_choose_add_le_one_of_subset_inductive (𝕜 := 𝕜) hA hB hcross'

/-- **Bollobás's Two-Family Theorem over `{1, ..., n}`**: if `A, B : Fin m → Finset ℕ` are two
families of subsets of `Finset.Icc 1 n` such that `Disjoint (A i) (B i)` for all `i` and
`¬ Disjoint (A i) (B j)` for all `i ≠ j`, then
`∑ i : Fin m, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ) ≤ 1`. -/
theorem bollobas_two_family_Icc (n m : ℕ) (A B : Fin m → Finset ℕ)
    (hA : ∀ i, A i ⊆ Finset.Icc 1 n) (hB : ∀ i, B i ⊆ Finset.Icc 1 n)
    (hdiag : ∀ i, Disjoint (A i) (B i))
    (hoff : ∀ i j, i ≠ j → ¬ Disjoint (A i) (B j)) :
    ∑ i : Fin m, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ) ≤ 1 := by
  have hcross :
      IsCrossDisjointPairs
        (fun i : (Finset.univ : Finset (Fin m)) ↦ A i.1)
        (fun i : (Finset.univ : Finset (Fin m)) ↦ B i.1) := by
    rw [isCrossDisjointPairs_iff]
    exact ⟨fun i ↦ hdiag i.1, fun i j hij ↦ hoff i.1 j.1 (fun hEq ↦ hij (Subtype.ext hEq))⟩
  have hle := sum_inv_choose_add_le_one_of_subset_inductive (𝕜 := ℝ)
    (S := Finset.Icc 1 n) (s := Finset.univ) (fun i _ ↦ hA i) (fun i _ ↦ hB i) hcross
  simpa [one_div] using hle

/-- Joint non-vacuity and sharpness witness for `Papers.arxiv_2210_17072.bollobas_two_family_Icc`
on `Finset.Icc 1 3` with `m = 3`: the singletons `A i = {i + 1}` and complements
`B i = Finset.Icc 1 3 \ {i + 1}` satisfy every hypothesis of
`Papers.arxiv_2210_17072.bollobas_two_family_Icc` and attain exact equality `1`. -/
theorem exists_bollobas_two_family_Icc_eq_one :
    ∃ (A B : Fin 3 → Finset ℕ),
      (∀ i, A i ⊆ Finset.Icc 1 3) ∧
      (∀ i, B i ⊆ Finset.Icc 1 3) ∧
      (∀ i, Disjoint (A i) (B i)) ∧
      (∀ i j, i ≠ j → ¬ Disjoint (A i) (B j)) ∧
      ∑ i : Fin 3, (1 : ℝ) / ((#(A i) + #(B i)).choose #(A i) : ℝ) = 1 := by
  let A : Fin 3 → Finset ℕ := fun i ↦ {i.1 + 1}
  let B : Fin 3 → Finset ℕ := fun i ↦ Finset.Icc 1 3 \ {i.1 + 1}
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (first | exact False.elim (hij rfl) | decide)
  · have h1 : #(Finset.Icc 1 3 \ {1}) = 2 := by decide
    have h2 : #(Finset.Icc 1 3 \ {2}) = 2 := by decide
    have h3 : #(Finset.Icc 1 3 \ {3}) = 2 := by decide
    norm_num [A, B, Fin.sum_univ_three, h1, h2, h3]

end InductiveBollobas

end Papers.arxiv_2210_17072
