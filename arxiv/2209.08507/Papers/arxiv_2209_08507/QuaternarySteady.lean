module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Dębski, Jarosław Grytczuk,
   Bartłomiej Pawlik, "Extensions and reductions of squarefree words", arXiv:2209.08507,
   https://arxiv.org/abs/2209.08507, DOI: https://doi.org/10.1016/j.disc.2023.113825. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.Pansiot
public import Papers.arxiv_2209_08507.Defs

import Mathlib.Data.Set.Finite.Basic

/-!
# Steady Words Over a 4-Letter Alphabet

This module formalizes Section 2.1 of Michał Dębski, Jarosław Grytczuk, and Bartłomiej Pawlik,
*"Extensions and reductions of square-free words"* (`arXiv:2209.08507`), under standard Lean
axioms.

Using Pansiot's `(7 / 5)⁺`-freeness (`PaperLib.Combinatorics.Words.Pansiot`) and the resulting
factor separation property (`List.HasSeparationProperty`), we prove that every word satisfying the
separation property is steady (faithfully matching the two-case deletion analysis in the source
proof) and deduce Theorem 1: there exist arbitrarily long steady
words over `Fin 4` (and hence infinitely many quaternary steady words) as well as steady words of
every length over any alphabet of cardinality at least `4`.

## Main declarations

* `Papers.arxiv_2209_08507.IsSteady.of_hasSeparationProperty`: any word satisfying
  `List.HasSeparationProperty` is `IsSteady`, proved via Cases 1 and 2 of the source argument.
* `Papers.arxiv_2209_08507.exists_isSteady_length_fin4`: Theorem 1:
  for every `n : ℕ`, there exists a steady word of length `n` over `Fin 4`.
* `Papers.arxiv_2209_08507.infinite_isSteady_fin4`: there are infinitely many steady words over
  `Fin 4`.
* `Papers.arxiv_2209_08507.exists_isSteady_length_of_four_le_card`: existence of steady words of
  every length over any alphabet `α` with `4 ≤ ENat.card α`.

## Source correspondence

Corresponds to `Jumping_Thue_18.09_arxiv.tex` (`arXiv:2209.08507`),
Section 2.1 ("Steady words over a 4-letter alphabet", lines 130–149):
* Lines 140–142: `List.IsStrictPowerFreeWord.hasSeparationProperty_of_lt` (in
  `PaperLib.Combinatorics.Words.SquareFreeAvoidance`) and
  `List.exists_isStrictPowerFreeWord_seven_fifths_fin4` (in
  `PaperLib.Combinatorics.Words.Pansiot`).
* Lines 143–148: `IsSteady.of_hasSeparationProperty` (Case 1 `S = A C a C B`, Case 2
  `S = A C' a C'' C' C'' B`).
* Lines 136–138: `exists_isSteady_length_fin4`,
  `infinite_isSteady_fin4`, and `exists_isSteady_length_of_four_le_card`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_08507

section QuaternarySteady

variable {α : Type*}

private lemma infix_of_infix_reduceAt_split {w c : List α} {i : ℕ} (hi : i < w.length)
    (hcc : (c ++ c) <:+: reduceAt w i) :
    (c ++ c) <:+: w ∨
      ∃ c₁ c₂ : List α, c = c₁ ++ c₂ ∧
        ((c₁ ++ [w[i]] ++ c₂ ++ c₁ ++ c₂) <:+: w ∨
          (c₁ ++ c₂ ++ c₁ ++ [w[i]] ++ c₂) <:+: w) := by
  rw [reduceAt_eq_take_append_drop] at hcc
  rcases hcc with ⟨l, r, hlr⟩
  set a := w[i]
  set P := w.take i
  set Q := w.drop (i + 1)
  have hw_eq : w = P ++ [a] ++ Q := by
    have hdrop : w.drop i = a :: Q := List.drop_eq_getElem_cons hi
    conv_lhs => rw [← List.take_append_drop i w, hdrop]
    simp [P, Q, a]
  by_cases hl : l.length + (c ++ c).length ≤ P.length
  · left
    have h1 := congrArg (List.take P.length) hlr
    rw [List.take_append_of_le_length le_rfl, List.take_length, List.append_assoc,
      List.take_append, List.take_of_length_le (by omega : l.length ≤ P.length)] at h1
    have h2 := congrArg (List.drop l.length) h1
    rw [List.drop_left, List.take_append,
      List.take_of_length_le (by simp at hl ⊢; omega : (c ++ c).length ≤ P.length - l.length),
      List.append_assoc] at h2
    have hcc_P : (c ++ c) <:+: P :=
      ⟨P.take l.length, (r.take (P.length - l.length - (c ++ c).length)), by
        have ht : P.take l.length ++ P.drop l.length = P := List.take_append_drop l.length P
        rw [← h2] at ht
        simpa [List.append_assoc] using ht⟩
    exact List.IsInfix.trans hcc_P (hw_eq ▸ ⟨[], [a] ++ Q, by simp⟩)
  · by_cases hge : P.length ≤ l.length
    · left
      have hsuf : (c ++ c) <:+: Q := by
        refine ⟨l.drop P.length, r, ?_⟩
        have := congrArg (List.drop P.length) hlr
        rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
          List.nil_append, List.drop_append_of_le_length hge, ← List.append_assoc] at this
        exact this
      exact List.IsInfix.trans hsuf (hw_eq ▸ ⟨P ++ [a], [], by simp⟩)
    · push Not at hl hge
      right
      let k := P.length - l.length
      have hk_lt : k < c.length + c.length := by simp at hl; omega
      let u₁ := (c ++ c).take k
      let u₂ := (c ++ c).drop k
      have hP_eq : P = l ++ u₁ := by
        have h1 := congrArg (List.take P.length) hlr
        rw [List.take_append_of_le_length le_rfl, List.take_length, List.append_assoc,
          List.take_append, List.take_of_length_le hge.le,
          List.take_append_of_le_length (by simp at hk_lt ⊢; omega)] at h1
        exact h1.symm
      have hQ_eq : Q = u₂ ++ r := by
        have h1 := congrArg (List.drop P.length) hlr
        rw [List.append_assoc, List.drop_append_of_le_length le_rfl, List.drop_length,
          List.nil_append, List.drop_append, List.drop_eq_nil_of_le hge.le,
          List.nil_append, List.drop_append_of_le_length (by simp at hk_lt ⊢; omega)] at h1
        exact h1.symm
      have hsub : (u₁ ++ [a] ++ u₂) <:+: w := by
        refine ⟨l, r, ?_⟩
        rw [hw_eq, hP_eq, hQ_eq]
        simp [List.append_assoc]
      rcases le_or_gt k c.length with hkc | hkc
      · refine ⟨c.take k, c.drop k, (List.take_append_drop k c).symm, Or.inl ?_⟩
        have hu₁ : u₁ = c.take k := List.take_append_of_le_length hkc
        have hu₂ : u₂ = c.drop k ++ c := by
          simp [u₂, List.drop_append_of_le_length hkc]
        rw [hu₁, hu₂] at hsub
        simpa [List.append_assoc] using hsub
      · refine ⟨c.take (k - c.length), c.drop (k - c.length),
          (List.take_append_drop (k - c.length) c).symm, Or.inr ?_⟩
        have hu₁ : u₁ = c ++ c.take (k - c.length) := by
          simp [u₁, List.take_append, List.take_of_length_le hkc.le]
        have hu₂ : u₂ = c.drop (k - c.length) := by
          simp [u₂, List.drop_append, List.drop_eq_nil_of_le hkc.le]
        rw [hu₁, hu₂] at hsub
        simpa [List.append_assoc, List.take_append_drop] using hsub

/-- **Separation implies steady (Section 2.1, lines 143–148)**: every finite word satisfying
`List.HasSeparationProperty` is `IsSteady`, proved by the paper's two-case split on the position
of the deleted letter inside a putative square `c ++ c` in `reduceAt w i`. -/
theorem IsSteady.of_hasSeparationProperty {w : List α} (hw : w.HasSeparationProperty) :
    IsSteady w := by
  have hw' : ∀ x y : List α, x ≠ [] → (x ++ y ++ x) <:+: w → x.length < y.length :=
    List.hasSeparationProperty_iff.mp hw
  rw [isSteady_iff]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [List.isSquareFree_iff]
    intro x hx hxx
    exact hw.not_square_infix hx hxx
  · rw [List.isSquareFree_iff]
    intro c hc hcc
    rcases infix_of_infix_reduceAt_split hi hcc with hcw | ⟨c₁, c₂, hceq, hsplit | hsplit⟩
    · exact hw.not_square_infix hc hcw
    · by_cases hc1 : c₁ = []
      · have hc₂_ne : c₂ ≠ [] := by intro h; apply hc; simp [hceq, hc1, h]
        subst hc1
        simp only [List.nil_append] at hsplit
        have hcc_w : (c₂ ++ c₂) <:+: w :=
          List.IsInfix.trans ⟨[w[i]], [], by simp⟩ hsplit
        exact hw.not_square_infix hc₂_ne hcc_w
      · by_cases hc2 : c₂ = []
        · subst hc2
          -- Case 1 (L145): S = A C a C B
          simp only [List.append_nil] at hsplit
          have hlt := hw' c₁ [w[i]] hc1 (by simpa [List.append_assoc] using hsplit)
          have hpos : 1 ≤ c₁.length := List.length_pos_of_ne_nil hc1
          simp only [List.length_singleton] at hlt
          omega
        · -- Case 2 (L146): S = A C' a C'' C' C'' B
          rcases le_or_gt c₁.length c₂.length with hle | hlt
          · have hsub : (c₂ ++ c₁ ++ c₂) <:+: w :=
              List.IsInfix.trans ⟨c₁ ++ [w[i]], [], by simp [List.append_assoc]⟩ hsplit
            have hlt' := hw' c₂ c₁ hc2 hsub
            omega
          · have hsub : (c₁ ++ ([w[i]] ++ c₂) ++ c₁) <:+: w :=
              List.IsInfix.trans ⟨[], c₂, by simp [List.append_assoc]⟩ hsplit
            have hlt' := hw' c₁ ([w[i]] ++ c₂) hc1 hsub
            simp at hlt'
            omega
    · by_cases hc1 : c₁ = []
      · subst hc1
        -- Case 1 (L145) when deleted letter sits at start of the second copy of C
        simp only [List.nil_append, List.append_nil] at hsplit
        have hc₂_ne : c₂ ≠ [] := by intro h; apply hc; simp [hceq, h]
        have hlt := hw' c₂ [w[i]] hc₂_ne (by simpa [List.append_assoc] using hsplit)
        have hpos : 1 ≤ c₂.length := List.length_pos_of_ne_nil hc₂_ne
        simp only [List.length_singleton] at hlt
        omega
      · by_cases hc2 : c₂ = []
        · subst hc2
          simp only [List.append_nil] at hsplit
          have hcc_w : (c₁ ++ c₁) <:+: w :=
            List.IsInfix.trans ⟨[], [w[i]], by simp [List.append_assoc]⟩ hsplit
          exact hw.not_square_infix hc1 hcc_w
        · -- Symmetric Case 2 (L146): S = A C' C'' C' a C'' B
          rcases le_or_gt c₂.length c₁.length with hle | hlt
          · have hsub : (c₁ ++ c₂ ++ c₁) <:+: w :=
              List.IsInfix.trans ⟨[], [w[i]] ++ c₂, by simp [List.append_assoc]⟩ hsplit
            have hlt' := hw' c₁ c₂ hc1 hsub
            omega
          · have hsub : (c₂ ++ (c₁ ++ [w[i]]) ++ c₂) <:+: w :=
              List.IsInfix.trans ⟨c₁, [], by simp [List.append_assoc]⟩ hsplit
            have hlt' := hw' c₂ (c₁ ++ [w[i]]) hc2 hsub
            simp at hlt'
            omega

/-- **Theorem 1 (`\label{Theorem Steady 4}`, finite-length form)**: over `Fin 4`, there exists
a steady word of every length `n : ℕ`. -/
theorem exists_isSteady_length_fin4 (n : ℕ) :
    ∃ w : List (Fin 4), w.length = n ∧ IsSteady w := by
  obtain ⟨w, hwlen, hwsep⟩ := List.exists_hasSeparationProperty_fin4 n
  exact ⟨w, hwlen, IsSteady.of_hasSeparationProperty hwsep⟩

/-- **Theorem 1 (`\label{Theorem Steady 4}`, set-infinitude form)**: there are infinitely many
steady words over `Fin 4`. -/
theorem infinite_isSteady_fin4 : {w : List (Fin 4) | IsSteady w}.Infinite := by
  let f : ℕ → List (Fin 4) := fun n ↦ (exists_isSteady_length_fin4 n).choose
  have hf_inj : Function.Injective f := fun m n hmn ↦ by
    have hm : (f m).length = m := (exists_isSteady_length_fin4 m).choose_spec.1
    have hn : (f n).length = n := (exists_isSteady_length_fin4 n).choose_spec.1
    rw [← hm, ← hn, hmn]
  exact Set.infinite_of_injective_forall_mem hf_inj
    fun n ↦ (exists_isSteady_length_fin4 n).choose_spec.2

/-- **Theorem 1 (`\label{Theorem Steady 4}`, arbitrary alphabet form)**: over any alphabet `α`
with `4 ≤ ENat.card α`, there exists a steady word of every length `n : ℕ`. -/
theorem exists_isSteady_length_of_four_le_card {α : Type*} (hα : 4 ≤ ENat.card α) (n : ℕ) :
    ∃ w : List α, w.length = n ∧ IsSteady w := by
  obtain ⟨w, hwlen, hwsep⟩ := List.exists_hasSeparationProperty_of_four_le_card hα n
  exact ⟨w, hwlen, IsSteady.of_hasSeparationProperty hwsep⟩

end QuaternarySteady

end Papers.arxiv_2209_08507
