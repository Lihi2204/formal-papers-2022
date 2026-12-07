module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Gauss's proof of
   Descartes's rule of signs", arXiv:2205.04249 (v2), https://arxiv.org/abs/2205.04249. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.BudanFourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Real.Basic

import PaperLib.Algebra.Polynomial.RuleOfSigns
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Data.List.SignVariations

/-!
# Variation of Sign, Addition Formula, Parity Lemma, and Derivative Sequences

This module formalizes Section 1 (*Variation of sign*) of Melvyn B. Nathanson, *Gauss's proof of
Descartes's rule of signs* (`arXiv:2205.04249v2`, `main.tex`,
lines 204–383).

All sign and sign-variation notions are stated directly on Mathlib's canonical `SignType`,
`SignType.sign`, `List.signVariations`, `iteratedDeriv`, and `Polynomial.derivSignVariations`.

## Main declarations

* `Papers.arxiv_2205_04249.signSeq`, `Papers.arxiv_2205_04249.signVariations_signSeq`:
  associated sign sequence and invariance of sign variations under taking elementwise signs.
* `Papers.arxiv_2205_04249.example_nonadditivity`: worked counterexample to naive additivity
  `A = [1, -1, 0, 1, -1]`.
* `Papers.arxiv_2205_04249.additionFormula_of_ne_zero`,
  `Papers.arxiv_2205_04249.additionFormula_of_prefix_or_suffix_zero`,
  `Papers.arxiv_2205_04249.additionFormula_of_eq_zero`: the three-case addition formula for
  sign variations.
* `Papers.arxiv_2205_04249.descartes_parity_even`,
  `Papers.arxiv_2205_04249.descartes_parity_odd`,
  `Papers.arxiv_2205_04249.descartes_triple_signVariations`: parity and length-3 sign-variation
  properties of `{1, 0, -1}`-sequences, together with
  their real-sequence corollaries `signVariations_even_of_same_endpoint_sign` and
  `signVariations_odd_of_opp_endpoint_sign`.
* `Papers.arxiv_2205_04249.realDerivSeq`, `Papers.arxiv_2205_04249.realDerivSignVariations`,
  `Papers.arxiv_2205_04249.realDerivSignVariations_poly_eval`,
  `Papers.arxiv_2205_04249.taylor_coeff_eq_iteratedDeriv_div_factorial`,
  `Papers.arxiv_2205_04249.derivSignVariations_eq_taylor_coeff_list`,
  `Papers.arxiv_2205_04249.example_degree_nine`,
  `Papers.arxiv_2205_04249.realDerivSignVariations_comp_add_const`,
  `Papers.arxiv_2205_04249.poly_derivSignVariations_shift`: derivative sequences, Taylor
  coefficient sign agreement, worked degree-9 example, and shift invariance.

## Source correspondence

* `main.tex` (`arXiv:2205.04249v2`, Section 1, lines 204–383):
  - Lines 206–233: `signSeq`, `signVariations_signSeq`.
  - Lines 234–242: `example_nonadditivity`.
  - Lemma 1 (, lines 244–282):
    `additionFormula_of_ne_zero`, `additionFormula_of_prefix_or_suffix_zero`,
    `additionFormula_of_eq_zero`.
  - Lemma 2 (, lines 285–313):
    `descartes_parity_even`, `descartes_parity_odd`, `descartes_triple_signVariations`.
  - Lines 316–350: `realDerivSeq`, `realDerivSignVariations`, `realDerivSignVariations_poly_eval`,
    `taylor_coeff_eq_iteratedDeriv_div_factorial`, `sign_taylor_coeff_eq_sign_iteratedDeriv`,
    `derivSignVariations_eq_taylor_coeff_list`.
  - Lines 353–366: `example_degree_nine`.
  - Equation (, lines 368–383): `realDerivSignVariations_comp_add_const`,
    `poly_derivSignVariations_shift`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2205_04249

open Polynomial

/-! ### 1. Sign Sequences and Worked Non-Additivity Example -/

/-- The associated sign sequence `sign(A) = (sign(a_0), …, sign(a_n))` of a real sequence `A`. -/
noncomputable def signSeq (A : List ℝ) : List SignType :=
  A.map SignType.sign

/-- Definitional formula for `signSeq`. -/
theorem signSeq_def (A : List ℝ) : signSeq A = A.map SignType.sign := by
  rfl

/-- The number of sign changes in a real sequence equals the number of sign changes in its
associated sign sequence. -/
@[simp]
theorem signVariations_signSeq (A : List ℝ) :
    (signSeq A).signVariations = A.signVariations :=
  List.signVariations_map_sign A

/-- Worked example illustrating failure of naive additivity when splitting at a zero entry:
for `A = [1, -1, 0, 1, -1]`, `A₁ = [1, -1, 0]`, and `A₂ = [0, 1, -1]`, one has
`V(A) = 3`, `V(A₁) = 1`, `V(A₂) = 1`, and `V(A) ≠ V(A₁) + V(A₂)`. -/
theorem example_nonadditivity :
    let A : List ℝ := [1, -1, 0, 1, -1]
    let A₁ : List ℝ := [1, -1, 0]
    let A₂ : List ℝ := [0, 1, -1]
    A.signVariations = 3 ∧ A₁.signVariations = 1 ∧ A₂.signVariations = 1 ∧
      A.signVariations ≠ A₁.signVariations + A₂.signVariations := by
  intro A A₁ A₂
  have hA : A.signVariations = 3 := by
    rw [← List.signVariations_map_sign]
    have hm : A.map SignType.sign = [1, -1, 0, 1, -1] := by
      simp [A, sign_pos, sign_neg]
    rw [hm]
    decide
  have hA₁ : A₁.signVariations = 1 := by
    rw [← List.signVariations_map_sign]
    have hm : A₁.map SignType.sign = [1, -1, 0] := by
      simp [A₁, sign_pos, sign_neg]
    rw [hm]
    decide
  have hA₂ : A₂.signVariations = 1 := by
    rw [← List.signVariations_map_sign]
    have hm : A₂.map SignType.sign = [0, 1, -1] := by
      simp [A₂, sign_pos, sign_neg]
    rw [hm]
    decide
  omega

/-! ### 2. Addition Formula for Sign Variations (Lemma 1) -/

private lemma ofFn_split_at {α : Type*} {n ℓ : ℕ} (a : Fin (n + 1) → α) (hℓ : ℓ ≤ n) :
    List.ofFn a =
      (List.ofFn a).take ℓ ++ a ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ :: (List.ofFn a).drop (ℓ + 1) := by
  have hlen : ℓ < (List.ofFn a).length := by simp; omega
  have hget : (List.ofFn a)[ℓ]'hlen = a ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ := List.getElem_ofFn hlen
  rw [← hget, ← List.drop_eq_getElem_cons hlen, List.take_append_drop]

private lemma take_succ_ofFn {α : Type*} {n ℓ : ℕ} (a : Fin (n + 1) → α) (hℓ : ℓ ≤ n) :
    (List.ofFn a).take (ℓ + 1) = (List.ofFn a).take ℓ ++ [a ⟨ℓ, Nat.lt_succ_of_le hℓ⟩] := by
  have hlen : ℓ < (List.ofFn a).length := by simp; omega
  rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some, List.getElem_ofFn]

private lemma drop_ofFn {α : Type*} {n ℓ : ℕ} (a : Fin (n + 1) → α) (hℓ : ℓ ≤ n) :
    (List.ofFn a).drop ℓ = a ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ :: (List.ofFn a).drop (ℓ + 1) := by
  have hlen : ℓ < (List.ofFn a).length := by simp; omega
  rw [List.drop_eq_getElem_cons hlen, List.getElem_ofFn]

/-- **Addition formula (Part 1, nonzero split entry)**: splitting a sequence `(a_0, …, a_n)` at a
nonzero entry `a_ℓ ≠ 0` splits its sign variations additively:
`V(a_0, …, a_n) = V(a_0, …, a_ℓ) + V(a_ℓ, …, a_n)`. -/
theorem additionFormula_of_ne_zero {n ℓ : ℕ} (a : Fin (n + 1) → ℝ) (hℓ : ℓ ≤ n)
    (ha : a ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ ≠ 0) :
    (List.ofFn a).signVariations =
      ((List.ofFn a).take (ℓ + 1)).signVariations + ((List.ofFn a).drop ℓ).signVariations := by
  rw [take_succ_ofFn a hℓ, drop_ofFn a hℓ]
  conv_lhs => rw [ofFn_split_at a hℓ]
  exact List.signVariations_append_cons_of_ne_zero _ _ ha

/-- **Addition formula (Part 2, vanishing prefix or suffix)**: if `a_i = 0` for all `i ≤ ℓ` or
`a_j = 0` for all `j ≥ ℓ`, then `V(a_0, …, a_n) = V(a_0, …, a_ℓ) + V(a_ℓ, …, a_n)`. -/
theorem additionFormula_of_prefix_or_suffix_zero {n ℓ : ℕ} (a : Fin (n + 1) → ℝ) (hℓ : ℓ ≤ n)
    (h : (∀ i : Fin (n + 1), i.val ≤ ℓ → a i = 0) ∨
      (∀ j : Fin (n + 1), ℓ ≤ j.val → a j = 0)) :
    (List.ofFn a).signVariations =
      ((List.ofFn a).take (ℓ + 1)).signVariations + ((List.ofFn a).drop ℓ).signVariations := by
  have h0 : a ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ = 0 := by
    rcases h with hpre | hsuf
    · exact hpre ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ le_rfl
    · exact hsuf ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ le_rfl
  rw [take_succ_ofFn a hℓ, drop_ofFn a hℓ, h0]
  conv_lhs => rw [ofFn_split_at a hℓ, h0]
  rw [List.signVariations_append, List.signVariations_append, List.signVariations_zero_cons,
    List.signVariations_zero_cons, List.firstSign_zero_cons, List.firstSign_singleton, sign_zero,
    List.signVariations_nil]
  simp only [mul_zero, reduceCtorEq, ↓reduceIte, add_zero]
  rcases h with hpre | hsuf
  · have hlast : List.lastSign ((List.ofFn a).take ℓ) = 0 := by
      rw [List.lastSign_eq_zero_iff]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hi_lt : i < ℓ := lt_of_lt_of_le hi (List.length_take_le _ _)
      have hi_n : i < n + 1 := by omega
      rw [List.getElem_take, List.getElem_ofFn]
      exact hpre ⟨i, hi_n⟩ hi_lt.le
    rw [hlast]
    simp
  · have hfirst : List.firstSign ((List.ofFn a).drop (ℓ + 1)) = 0 := by
      rw [List.firstSign_eq_zero_iff]
      intro x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨i, hi, rfl⟩
      have hi_n : ℓ + 1 + i < n + 1 := by
        simp only [List.length_drop, List.length_ofFn] at hi
        omega
      rw [List.getElem_drop, List.getElem_ofFn]
      exact hsuf ⟨ℓ + 1 + i, hi_n⟩ (show ℓ ≤ ℓ + 1 + i by omega)
    rw [hfirst]
    simp

private lemma lastSign_take_eq {n ℓ : ℕ} (a : Fin (n + 1) → ℝ) (hℓ : ℓ ≤ n)
    {ℓ₁ : Fin (n + 1)} (hℓ₁_lt : ℓ₁.val < ℓ) (hℓ₁_ne : a ℓ₁ ≠ 0)
    (hℓ₁_max : ∀ i : Fin (n + 1), ℓ₁.val < i.val → i.val < ℓ → a i = 0) :
    List.lastSign ((List.ofFn a).take ℓ) = SignType.sign (a ℓ₁) := by
  have hsplit :
      (List.ofFn a).take ℓ =
        (List.ofFn a).take ℓ₁.val ++ [a ℓ₁] ++ List.replicate (ℓ - ℓ₁.val - 1) (0 : ℝ) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    have hi_lt : i < ℓ := lt_of_lt_of_le hi₁ (List.length_take_le _ _)
    have hi_n : i < n + 1 := by omega
    rw [List.getElem_take, List.getElem_ofFn]
    by_cases h1 : i < ℓ₁.val
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_take, List.getElem_ofFn]
    · by_cases h2 : i = ℓ₁.val
      · subst h2
        rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
        simp [show (⟨ℓ₁.val, hi_n⟩ : Fin (n + 1)) = ℓ₁ from Fin.ext rfl]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
        exact hℓ₁_max ⟨i, hi_n⟩ (show ℓ₁.val < i by omega) hi_lt
  have hzero : ∀ x ∈ List.replicate (ℓ - ℓ₁.val - 1) (0 : ℝ), x = 0 :=
    fun _ hx ↦ List.eq_of_mem_replicate hx
  rw [hsplit, List.lastSign_append, List.lastSign_eq_zero_iff.mpr hzero, ite_eq_left rfl,
    List.lastSign_append, List.lastSign_singleton, ite_eq_right (sign_ne_zero.mpr hℓ₁_ne)]

private lemma firstSign_drop_eq {n ℓ : ℕ} (a : Fin (n + 1) → ℝ) (hℓ : ℓ ≤ n)
    {ℓ₂ : Fin (n + 1)} (hℓ₂_gt : ℓ < ℓ₂.val) (hℓ₂_ne : a ℓ₂ ≠ 0)
    (hℓ₂_min : ∀ j : Fin (n + 1), ℓ < j.val → j.val < ℓ₂.val → a j = 0) :
    List.firstSign ((List.ofFn a).drop (ℓ + 1)) = SignType.sign (a ℓ₂) := by
  have hsplit :
      (List.ofFn a).drop (ℓ + 1) =
        List.replicate (ℓ₂.val - (ℓ + 1)) (0 : ℝ) ++
          (a ℓ₂ :: (List.ofFn a).drop (ℓ₂.val + 1)) := by
    refine List.ext_getElem (by simp; omega) fun i hi₁ hi₂ ↦ ?_
    have hi_n : ℓ + 1 + i < n + 1 := by
      simp only [List.length_drop, List.length_ofFn] at hi₁
      omega
    rw [List.getElem_drop, List.getElem_ofFn]
    by_cases h1 : i < ℓ₂.val - (ℓ + 1)
    · rw [List.getElem_append_left (by simpa using h1), List.getElem_replicate]
      exact hℓ₂_min ⟨ℓ + 1 + i, hi_n⟩ (show ℓ < ℓ + 1 + i by omega)
        (show ℓ + 1 + i < ℓ₂.val by omega)
    · rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h1)]
      simp only [List.length_replicate]
      by_cases h2 : i = ℓ₂.val - (ℓ + 1)
      · have hsub : i - (ℓ₂.val - (ℓ + 1)) = 0 := by omega
        simp only [hsub, List.getElem_cons_zero]
        congr 1
        ext
        dsimp
        omega
      · have hpos : 0 < i - (ℓ₂.val - (ℓ + 1)) := by omega
        obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp only [ht, List.getElem_cons_succ, List.getElem_drop, List.getElem_ofFn]
        congr 1
        ext
        dsimp
        omega
  have hzero : ∀ x ∈ List.replicate (ℓ₂.val - (ℓ + 1)) (0 : ℝ), x = 0 :=
    fun _ hx ↦ List.eq_of_mem_replicate hx
  rw [hsplit, List.firstSign_append, List.firstSign_eq_zero_iff.mpr hzero, ite_eq_left rfl,
    List.firstSign_cons_of_ne_zero _ hℓ₂_ne]

/-- **Addition formula (Part 3, interior zero split entry)**: when `a_ℓ = 0`, `ℓ₁ < ℓ` is the
largest index below `ℓ` with `a_{ℓ₁} ≠ 0`, and `ℓ₂ > ℓ` is the smallest index above `ℓ` with
`a_{ℓ₂} ≠ 0`, then `V(A)` equals `V(A₁) + V(A₂)` if `sign(a_{ℓ₁}) = sign(a_{ℓ₂})`, and
`V(A₁) + V(A₂) + 1` otherwise. -/
theorem additionFormula_of_eq_zero {n ℓ : ℕ} (a : Fin (n + 1) → ℝ) (hℓ : ℓ ≤ n)
    (h0 : a ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ = 0)
    {ℓ₁ ℓ₂ : Fin (n + 1)} (hℓ₁_lt : ℓ₁.val < ℓ) (hℓ₁_ne : a ℓ₁ ≠ 0)
    (hℓ₁_max : ∀ i : Fin (n + 1), ℓ₁.val < i.val → i.val < ℓ → a i = 0)
    (hℓ₂_gt : ℓ < ℓ₂.val) (hℓ₂_ne : a ℓ₂ ≠ 0)
    (hℓ₂_min : ∀ j : Fin (n + 1), ℓ < j.val → j.val < ℓ₂.val → a j = 0) :
    (List.ofFn a).signVariations =
      if SignType.sign (a ℓ₁) = SignType.sign (a ℓ₂) then
        ((List.ofFn a).take (ℓ + 1)).signVariations + ((List.ofFn a).drop ℓ).signVariations
      else
        ((List.ofFn a).take (ℓ + 1)).signVariations + ((List.ofFn a).drop ℓ).signVariations +
          1 := by
  rw [take_succ_ofFn a hℓ, drop_ofFn a hℓ, h0]
  conv_lhs => rw [ofFn_split_at a hℓ, h0]
  rw [List.signVariations_append, List.signVariations_append, List.signVariations_zero_cons,
    List.signVariations_zero_cons, List.firstSign_zero_cons, List.firstSign_singleton, sign_zero,
    List.signVariations_nil]
  simp only [mul_zero, reduceCtorEq, ↓reduceIte, add_zero]
  rw [lastSign_take_eq a hℓ hℓ₁_lt hℓ₁_ne hℓ₁_max, firstSign_drop_eq a hℓ hℓ₂_gt hℓ₂_ne hℓ₂_min]
  have hs₁ : SignType.sign (a ℓ₁) ≠ 0 := sign_ne_zero.mpr hℓ₁_ne
  have hs₂ : SignType.sign (a ℓ₂) ≠ 0 := sign_ne_zero.mpr hℓ₂_ne
  have hcond :
      (if SignType.sign (a ℓ₁) * SignType.sign (a ℓ₂) = -1 then (1 : ℕ) else 0) =
        if SignType.sign (a ℓ₁) = SignType.sign (a ℓ₂) then 0 else 1 := by
    revert hs₁ hs₂
    cases SignType.sign (a ℓ₁) <;> cases SignType.sign (a ℓ₂) <;> decide
  rw [hcond]
  split_ifs <;> omega

/-! ### 3. Parity and Length-Three Lemma for Sign Sequences (Lemma 2) -/

private lemma parity_list_signType :
    ∀ (l : List SignType) (s t : SignType), s ≠ 0 → t ≠ 0 →
      (List.firstSign l = s → List.lastSign l = t →
        (s = t → Even l.signVariations) ∧ (s = -t → Odd l.signVariations)) := by
  intro l
  induction l with
  | nil =>
    intro s t hs _ hfirst _
    simp only [List.firstSign_nil] at hfirst
    exact absurd hfirst.symm hs
  | cons a l ih =>
    intro s t hs ht hfirst hlast
    by_cases ha : a = 0
    · subst ha
      rw [List.firstSign_zero_cons] at hfirst
      rw [List.lastSign_cons] at hlast
      by_cases hl : List.lastSign l = 0
      · rw [ite_eq_left hl, sign_zero] at hlast
        exact absurd hlast.symm ht
      · rw [ite_eq_right hl] at hlast
        simpa using ih s t hs ht hfirst hlast
    · have ha_eq : SignType.sign a = a := by cases a <;> rfl
      rw [List.firstSign_cons_of_ne_zero l ha, ha_eq] at hfirst
      subst hfirst
      rw [List.lastSign_cons] at hlast
      by_cases hl : List.lastSign l = 0
      · rw [ite_eq_left hl, ha_eq] at hlast
        subst hlast
        have hl0 : List.firstSign l = 0 := List.lastSign_eq_zero_iff_firstSign_eq_zero.mp hl
        have hvl : l.signVariations = 0 :=
          List.signVariations_eq_zero_of_forall_eq_zero (List.firstSign_eq_zero_iff.mp hl0)
        rw [List.signVariations_cons, ha_eq, hl0, hvl]
        simp only [mul_zero, reduceCtorEq, ↓reduceIte, add_zero]
        refine ⟨fun _ ↦ Even.zero, fun hneg ↦ ?_⟩
        exfalso
        revert hs hneg
        cases a <;> decide
      · rw [ite_eq_right hl] at hlast
        have hfl_ne : List.firstSign l ≠ 0 :=
          fun h ↦ hl (List.lastSign_eq_zero_iff_firstSign_eq_zero.mpr h)
        obtain ⟨heven, hodd⟩ := ih (List.firstSign l) t hfl_ne ht rfl hlast
        rw [List.signVariations_cons, ha_eq]
        by_cases hsame : a = List.firstSign l
        · have hmul : a * List.firstSign l ≠ -1 := by
            rw [← hsame]
            revert hs
            cases a <;> decide
          rw [ite_eq_right hmul, zero_add]
          exact ⟨fun h ↦ heven (hsame ▸ h), fun h ↦ hodd (hsame ▸ h)⟩
        · have hopp : a = -List.firstSign l := by
            revert hs hfl_ne hsame
            cases a <;> cases List.firstSign l <;> decide
          have hmul : a * List.firstSign l = -1 := by
            rw [hopp]
            revert hfl_ne
            cases List.firstSign l <;> decide
          rw [ite_eq_left hmul]
          refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · have hlt : List.firstSign l = -t := by
              rw [← h, hopp, neg_neg]
            obtain ⟨m, hm⟩ := hodd hlt
            exact ⟨m + 1, by omega⟩
          · have hlt : List.firstSign l = t := by
              have : -List.firstSign l = -t := hopp ▸ h
              exact neg_inj.mp this
            obtain ⟨m, hm⟩ := heven hlt
            exact ⟨m, by omega⟩

private lemma firstSign_ofFn_zero {k : ℕ} (ε : Fin (k + 1) → SignType) (h0 : ε 0 ≠ 0) :
    (List.ofFn ε).firstSign = ε 0 := by
  have hcons : List.ofFn ε = ε 0 :: (List.ofFn ε).drop 1 := by simp
  rw [hcons, List.firstSign_cons_of_ne_zero _ h0]
  cases ε 0 <;> rfl

private lemma lastSign_ofFn_last {k : ℕ} (ε : Fin (k + 1) → SignType) (hk : ε (Fin.last k) ≠ 0) :
    (List.ofFn ε).lastSign = ε (Fin.last k) := by
  have hsnoc : List.ofFn ε = (List.ofFn ε).take k ++ [ε (Fin.last k)] := by
    have h := take_succ_ofFn ε le_rfl
    have hlen : (List.ofFn ε).length ≤ k + 1 := by simp
    rw [List.take_of_length_le hlen] at h
    exact h
  rw [hsnoc, List.lastSign_append, List.lastSign_singleton]
  have hsign : SignType.sign (ε (Fin.last k)) = ε (Fin.last k) := by
    cases ε (Fin.last k) <;> rfl
  rw [hsign, ite_eq_right hk]

/-- **Sign-sequence parity lemma (same endpoint sign)**: if `ε = (ε_0, …, ε_k)` is a
`{1, 0, -1}`-sequence with `ε_0 * ε_k ≠ 0` and `ε_0 = ε_k`, then `V(ε)` is even. -/
theorem descartes_parity_even {k : ℕ} (ε : Fin (k + 1) → SignType)
    (h0k : ε 0 * ε (Fin.last k) ≠ 0) (heq : ε 0 = ε (Fin.last k)) :
    Even (List.ofFn ε).signVariations := by
  have h0 : ε 0 ≠ 0 := left_ne_zero_of_mul h0k
  have hk : ε (Fin.last k) ≠ 0 := right_ne_zero_of_mul h0k
  exact (parity_list_signType (List.ofFn ε) (ε 0) (ε (Fin.last k)) h0 hk
    (firstSign_ofFn_zero ε h0) (lastSign_ofFn_last ε hk)).1 heq

/-- **Sign-sequence parity lemma (opposite endpoint signs)**: if `ε = (ε_0, …, ε_k)` is a
`{1, 0, -1}`-sequence with `ε_0 * ε_k ≠ 0` and `ε_0 = -ε_k`, then `V(ε)` is odd. -/
theorem descartes_parity_odd {k : ℕ} (ε : Fin (k + 1) → SignType)
    (h0k : ε 0 * ε (Fin.last k) ≠ 0) (hopp : ε 0 = -ε (Fin.last k)) :
    Odd (List.ofFn ε).signVariations := by
  have h0 : ε 0 ≠ 0 := left_ne_zero_of_mul h0k
  have hk : ε (Fin.last k) ≠ 0 := right_ne_zero_of_mul h0k
  exact (parity_list_signType (List.ofFn ε) (ε 0) (ε (Fin.last k)) h0 hk
    (firstSign_ofFn_zero ε h0) (lastSign_ofFn_last ε hk)).2 hopp

/-- **Sign-sequence triple lemma**: if `ε_{i-1} * ε_{i+1} = -1` for some `i ∈ {1, …, k - 1}`,
then `V(ε_{i-1}, ε_i, ε_{i+1}) = 1` for every `ε_i ∈ {0, 1, -1}`. -/
theorem descartes_triple_signVariations {k i : ℕ} (ε : Fin (k + 1) → SignType)
    (hi1 : 1 ≤ i) (hi2 : i + 1 ≤ k)
    (hprod : ε ⟨i - 1, by omega⟩ * ε ⟨i + 1, by omega⟩ = -1) :
    ([ε ⟨i - 1, by omega⟩, ε ⟨i, by omega⟩, ε ⟨i + 1, by omega⟩]).signVariations = 1 := by
  generalize ha : ε ⟨i - 1, by omega⟩ = a at hprod ⊢
  generalize hb : ε ⟨i, by omega⟩ = b
  generalize hc : ε ⟨i + 1, by omega⟩ = c at hprod ⊢
  revert hprod
  cases a <;> cases b <;> cases c <;> decide

/-- Real-sequence parity corollary (same endpoint sign): if `a_0` and `a_k` are nonzero real
numbers with `sign(a_0) = sign(a_k)`, then `V(a_0, …, a_k)` is even. -/
theorem signVariations_even_of_same_endpoint_sign {k : ℕ} (a : Fin (k + 1) → ℝ)
    (h0 : a 0 ≠ 0) (hk : a (Fin.last k) ≠ 0)
    (heq : SignType.sign (a 0) = SignType.sign (a (Fin.last k))) :
    Even (List.ofFn a).signVariations := by
  let ε : Fin (k + 1) → SignType := fun i ↦ SignType.sign (a i)
  have hmap : List.ofFn ε = (List.ofFn a).map SignType.sign := by
    rw [List.map_ofFn]
    rfl
  rw [← List.signVariations_map_sign (List.ofFn a), ← hmap]
  exact descartes_parity_even ε
    (mul_ne_zero (sign_ne_zero.mpr h0) (sign_ne_zero.mpr hk)) heq

/-- Real-sequence parity corollary (opposite endpoint signs): if `a_0` and `a_k` are nonzero real
numbers with `sign(a_0) = -sign(a_k)`, then `V(a_0, …, a_k)` is odd. -/
theorem signVariations_odd_of_opp_endpoint_sign {k : ℕ} (a : Fin (k + 1) → ℝ)
    (h0 : a 0 ≠ 0) (hk : a (Fin.last k) ≠ 0)
    (hopp : SignType.sign (a 0) = -SignType.sign (a (Fin.last k))) :
    Odd (List.ofFn a).signVariations := by
  let ε : Fin (k + 1) → SignType := fun i ↦ SignType.sign (a i)
  have hmap : List.ofFn ε = (List.ofFn a).map SignType.sign := by
    rw [List.map_ofFn]
    rfl
  rw [← List.signVariations_map_sign (List.ofFn a), ← hmap]
  exact descartes_parity_odd ε
    (mul_ne_zero (sign_ne_zero.mpr h0) (sign_ne_zero.mpr hk)) hopp

/-! ### 4. Derivative Sequences, Taylor Coefficients, and Shift Invariance -/

/-- The derivative sequence `D_f^{(n)}(a) = (f(a), f'(a), …, f^{(n)}(a))` of a real function `f`. -/
noncomputable def realDerivSeq (f : ℝ → ℝ) (n : ℕ) (a : ℝ) : List ℝ :=
  (List.range (n + 1)).map fun j ↦ iteratedDeriv j f a

/-- Definitional equality for `realDerivSeq`. -/
theorem realDerivSeq_def (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    realDerivSeq f n a = (List.range (n + 1)).map fun j ↦ iteratedDeriv j f a := by
  rfl

/-- The variation of sign `V_f^{(n)}(a) = V(D_f^{(n)}(a))` of the derivative sequence of a real
function `f` at `a`. -/
noncomputable def realDerivSignVariations (f : ℝ → ℝ) (n : ℕ) (a : ℝ) : ℕ :=
  (realDerivSeq f n a).signVariations

/-- Definitional equality for `realDerivSignVariations`. -/
theorem realDerivSignVariations_def (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    realDerivSignVariations f n a = (realDerivSeq f n a).signVariations := by
  rfl

/-- For a real polynomial `f`, its analytic derivative sequence `D_f^{(n)}(a)` agrees identically
with the formal derivative sequence `(f(a), f'(a), …, f^{(n)}(a))`. -/
theorem realDerivSeq_poly_eval (f : ℝ[X]) (n : ℕ) (a : ℝ) :
    realDerivSeq (fun x ↦ f.eval x) n a =
      (List.range (n + 1)).map fun j ↦ (Polynomial.derivative^[j] f).eval a := by
  rw [realDerivSeq_def]
  refine List.map_congr_left fun j _ ↦ ?_
  rw [Polynomial.iteratedDeriv]

/-- For a real polynomial `f`, `realDerivSignVariations (fun x ↦ f.eval x) n a` equals the
canonical `Polynomial.derivSignVariations f n a`. -/
theorem realDerivSignVariations_poly_eval (f : ℝ[X]) (n : ℕ) (a : ℝ) :
    realDerivSignVariations (fun x ↦ f.eval x) n a = f.derivSignVariations n a := by
  rw [realDerivSignVariations_def, realDerivSeq_poly_eval, Polynomial.derivSignVariations_def]

/-- The `j`-th Taylor coefficient of a real polynomial `f` at `a` equals
`f^{(j)}(a) / j!`. -/
theorem taylor_coeff_eq_iteratedDeriv_div_factorial (f : ℝ[X]) (a : ℝ) (j : ℕ) :
    (Polynomial.taylor a f).coeff j =
      iteratedDeriv j (fun x ↦ f.eval x) a / (j.factorial : ℝ) := by
  rw [Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)),
    Polynomial.taylor_coeff]

/-- Each Taylor coefficient `a_j = f^{(j)}(a) / j!` of a real polynomial `f` at `a` has the same
sign as `f^{(j)}(a)`. -/
theorem sign_taylor_coeff_eq_sign_iteratedDeriv (f : ℝ[X]) (a : ℝ) (j : ℕ) :
    SignType.sign ((Polynomial.taylor a f).coeff j) =
      SignType.sign (iteratedDeriv j (fun x ↦ f.eval x) a) := by
  rw [Polynomial.iteratedDeriv]
  exact (Polynomial.sign_eval_iterate_derivative_eq_sign_coeff_taylor f a j).symm

/-- For every real polynomial `f` and order `n`, `V_f^{(n)}(a)` equals the sign variations of
the sequence of Taylor coefficients `(a_0, a_1, …, a_n)` at `a`. -/
theorem derivSignVariations_eq_taylor_coeff_list (f : ℝ[X]) (n : ℕ) (a : ℝ) :
    f.derivSignVariations n a =
      ((List.range (n + 1)).map (Polynomial.taylor a f).coeff).signVariations := by
  rw [Polynomial.derivSignVariations_def]
  refine List.signVariations_congr ?_
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun j _ ↦
    Polynomial.sign_eval_iterate_derivative_eq_sign_coeff_taylor f a j

/-- Worked degree-9 polynomial example:
`f(x) = 10 + 8x - 3x^2 - 5x^3 + 2x^5 + 7x^8 + x^9` has `V_f^{(9)}(0) = 2`. -/
theorem example_degree_nine :
    let f : ℝ[X] :=
      C 10 + C 8 * X - C 3 * X ^ 2 - C 5 * X ^ 3 + C 2 * X ^ 5 + C 7 * X ^ 8 + X ^ 9
    f.derivSignVariations 9 0 = 2 := by
  intro f
  rw [derivSignVariations_eq_taylor_coeff_list, Polynomial.taylor_zero]
  have hlist :
      (List.range 10).map f.coeff = [(10 : ℝ), 8, -3, -5, 0, 2, 0, 0, 7, 1] := by
    simp [List.range_succ, f, coeff_X_pow]
  rw [hlist, ← List.signVariations_map_sign]
  have hmap :
      ([(10 : ℝ), 8, -3, -5, 0, 2, 0, 0, 7, 1]).map SignType.sign =
        [1, 1, -1, -1, 0, 1, 0, 0, 1, 1] := by
    simp [sign_pos, sign_neg]
  rw [hmap]
  decide

/-- Shift invariance for real functions: setting `g(x) = f(x + a)` yields
`V_g^{(n)}(0) = V_f^{(n)}(a)`. -/
theorem realDerivSignVariations_comp_add_const (f : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    realDerivSignVariations (fun x ↦ f (x + a)) n 0 = realDerivSignVariations f n a := by
  rw [realDerivSignVariations_def, realDerivSignVariations_def, realDerivSeq_def, realDerivSeq_def]
  congr 1
  refine List.map_congr_left fun j _ ↦ ?_
  have h := congrFun (iteratedDeriv_comp_add_const (n := j) (f := f) (s := a)) 0
  simpa using h

/-- Polynomial shift invariance: setting `g(x) = f(x + a)` yields
`V_g^{(n)}(0) = V_f^{(n)}(a)`. -/
theorem poly_derivSignVariations_shift (f : ℝ[X]) (n : ℕ) (a : ℝ) :
    (f.comp (X + C a)).derivSignVariations n 0 = f.derivSignVariations n a :=
  Polynomial.derivSignVariations_comp_add_C f n a

end Papers.arxiv_2205_04249
