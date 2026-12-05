module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Nishimura, "Completeness of Tableau
   Calculi for Two-Dimensional Hybrid Logics", arXiv:2210.09630,
   https://arxiv.org/abs/2210.09630, DOI: https://doi.org/10.1093/logcom/exae018. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09630.Completeness

import Papers.arxiv_2210_09630.FairTableau

/-!
# Two-Dimensional Hybrid Product Logic: Incompleteness of TAB+Dec

This module formalizes the incompleteness of the unbridged decreasing-frame tableau calculus
$\mathbf{TAB}+Dec$ (`HybridCalculus.tabDec`) and its separation from
$\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$ (`HybridCalculus.tabDecBridge`):
- `HplFormula.psiDec`: the formula $(\diamondsuit_1 j \land @_j @_a \diamondsuit_2 b) \to
  @_a \diamondsuit_2 b$ (`Lemma 6.17`, `\label{leminc}`, and `Theorem 6.18`).
- `HplFormula.decValid_psiDec`: universal validity across all decreasing dependent product frames.
- `HplFormula.not_provable_tabDec_psiDec_of_ne` and `HplFormula.not_provable_tabDec_psiDec`:
  unprovability of `psiDec j a b` in `.tabDec` whenever `a ≠ b`, refuting `Theorem 6.18`.
- `HplFormula.exists_open_saturated_tabDec_not_isDecreasing`: an open, saturated maximal `.tabDec`
  branch rooted at `@_i₀ @_a₀ ¬(psiDec 1 1 2)` whose canonical dependent product frame
  `(canonR1 S, canonDepR2 S)` is not decreasing, refuting `Lemma 6.17` (`\label{leminc}`).
- `HplFormula.provable_tabDecBridge_psiDec`: provability of `psiDec 1 1 2` in the repaired
  calculus `.tabDecBridge`.

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.psiDec`, `Papers.«arxiv-2210.09630».HplFormula.psiDec_def`,
  `Papers.«arxiv-2210.09630».HplFormula.noms1_psiDec`,
  `Papers.«arxiv-2210.09630».HplFormula.noms2_psiDec`: incompleteness separator formula and its
  nominal occurrences.
- `Papers.«arxiv-2210.09630».HplFormula.decValid_psiDec`: universal decreasing-frame validity of
  `psiDec`.
- `Papers.«arxiv-2210.09630».HplFormula.not_provable_tabDec_psiDec_of_ne`,
  `Papers.«arxiv-2210.09630».HplFormula.not_provable_tabDec_psiDec`: syntactic unprovability in
  $\mathbf{TAB}+Dec$.
- `Papers.«arxiv-2210.09630».HplFormula.exists_open_saturated_tabDec_not_isDecreasing`: canonical
  decreasingness failure on an open saturated `.tabDec` branch.
- `Papers.«arxiv-2210.09630».HplFormula.provable_tabDecBridge_psiDec`: provability in
  $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$.

## Source correspondence

- `main.tex` (`Lemma 6.17`, `\label{leminc}`, `Theorem 6.18`,
  lines 1051--1070): `HplFormula.psiDec`, `HplFormula.decValid_psiDec`,
  `HplFormula.not_provable_tabDec_psiDec`,
  `HplFormula.exists_open_saturated_tabDec_not_isDecreasing`,
  `HplFormula.provable_tabDecBridge_psiDec`.

## Formalization notes

- Refutes `Lemma 6.17` (`\label{leminc}`) and `Theorem 6.18` in
  `main.tex` for $\mathbf{TAB}+Dec$, and establishes completeness
  separation from $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section TabDecIncompleteness

/-- Counterexample formula $\Psi_{Dec} := (\diamondsuit_1 j \land @_j @_a \diamondsuit_2 b) \to
@_a \diamondsuit_2 b$ separating $\mathbf{TAB}+Dec$ from $\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$. -/
def psiDec {P : Type u} {N₁ : Type v} {N₂ : Type w} (j : N₁) (a b : N₂) :
    HplFormula P N₁ N₂ :=
  .imp (.and (.dia1 (.nom1 j)) (.at1 j (.at2 a (.dia2 (.nom2 b))))) (.at2 a (.dia2 (.nom2 b)))

/-- Definitional expansion of `HplFormula.psiDec`. -/
lemma psiDec_def {P : Type u} {N₁ : Type v} {N₂ : Type w} (j : N₁) (a b : N₂) :
    (psiDec j a b : HplFormula P N₁ N₂) =
      .imp (.and (.dia1 (.nom1 j)) (.at1 j (.at2 a (.dia2 (.nom2 b)))))
        (.at2 a (.dia2 (.nom2 b))) := rfl

/-- First-dimension nominal occurrences in `psiDec j a b` are `{j}`. -/
@[simp, grind =]
theorem noms1_psiDec {P : Type u} {N₁ : Type v} {N₂ : Type w} (j : N₁) (a b : N₂) :
    (psiDec j a b : HplFormula P N₁ N₂).noms1 = {j} := by
  simp [psiDec_def]

/-- Second-dimension nominal occurrences in `psiDec j a b` are `{a, b}`. -/
@[simp, grind =]
theorem noms2_psiDec {P : Type u} {N₁ : Type v} {N₂ : Type w} (j : N₁) (a b : N₂) :
    (psiDec j a b : HplFormula P N₁ N₂).noms2 = {a, b} := by
  simp [psiDec_def]

/-- `psiDec j a b` is universally valid across all decreasing dependent product frames. -/
theorem decValid_psiDec {P : Type u} {N₁ : Type v} {N₂ : Type w} (j : N₁) (a b : N₂) :
    DecValid (psiDec j a b : HplFormula P N₁ N₂) := by
  rw [decValid_def]
  intro W₁ W₂ _ _ _ _ R₁ R₂ hdec valP valN₁ valN₂ w
  simp only [psiDec_def, dSatisfies_imp, dSatisfies_and, dSatisfies_dia1, dSatisfies_nom1,
    dSatisfies_at1, dSatisfies_at2, dSatisfies_dia2, dSatisfies_nom2]
  rintro ⟨⟨x', hx', rfl⟩, y', hy', rfl⟩
  exact ⟨valN₂ b, hdec.subset hx' hy', rfl⟩

private def PsiDecAllowed {P : Type u} {N₁ : Type v} {N₂ : Type w}
    (i₀ : N₁) (a₀ : N₂) (j : N₁) (a b : N₂) (e : TabEntry P N₁ N₂) : Prop :=
  e = ⟨.at1 i₀ (.at2 a₀ (.neg (psiDec j a b))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.and (.and (.dia1 (.nom1 j))
        (.at1 j (.at2 a (.dia2 (.nom2 b))))) (.neg (.at2 a (.dia2 (.nom2 b)))))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.and (.dia1 (.nom1 j)) (.at1 j (.at2 a (.dia2 (.nom2 b)))))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.neg (.at2 a (.dia2 (.nom2 b))))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.dia1 (.nom1 j))), false⟩ ∨
  e = ⟨.at1 i₀ (.at2 a₀ (.at1 j (.at2 a (.dia2 (.nom2 b))))), false⟩ ∨
  (∃ i₁ : N₁, i₁ ≠ i₀ ∧ i₁ ≠ j ∧ e = ⟨.at1 i₀ (.dia1 (.nom1 i₁)), true⟩) ∨
  (∃ k : N₁, k ≠ i₀ ∧ e = ⟨.at1 k (.at2 a₀ (.nom1 j)), false⟩) ∨
  (∃ k : N₁, k ≠ i₀ ∧ e = ⟨.at1 k (.nom1 j), false⟩) ∨
  e = ⟨.at1 j (.at2 a₀ (.at2 a (.dia2 (.nom2 b)))), false⟩ ∨
  e = ⟨.at1 j (.at2 a (.dia2 (.nom2 b))), false⟩ ∨
  (∃ b₁ : N₂, e = ⟨.at1 j (.at2 a (.dia2 (.nom2 b₁))), true⟩) ∨
  (∃ c : N₂, c ≠ a₀ ∧ c ≠ a ∧ e = ⟨.at1 j (.at2 c (.nom2 b)), false⟩) ∨
  (∃ c : N₂, c ≠ a₀ ∧ c ≠ a ∧ e = ⟨.at2 c (.nom2 b), false⟩) ∨
  e = ⟨.at1 i₀ (.at2 a (.neg (.dia2 (.nom2 b)))), false⟩

private lemma psiDecAllowed_appendNew_one {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {i₀ : N₁} {a₀ : N₂} {j : N₁} {a b : N₂} {nd nd' : TableauNode P N₁ N₂}
    {e₀ : TabEntry P N₁ N₂} (hmem : nd' ∈ [appendNew nd [e₀]])
    (hnd : ∀ e ∈ nd.entries, PsiDecAllowed i₀ a₀ j a b e)
    (he₀ : PsiDecAllowed i₀ a₀ j a b e₀) :
    ∀ e ∈ nd'.entries, PsiDecAllowed i₀ a₀ j a b e := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
  intro e he
  simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  exact he.elim (hnd e) fun h ↦ h ▸ he₀

private lemma psiDecAllowed_step {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {i₀ : N₁} {a₀ : N₂} {j : N₁} {a b : N₂}
    (hi₀j : i₀ ≠ j) (ha₀a : a₀ ≠ a) (ha₀b : a₀ ≠ b) (hab : a ≠ b)
    {nd : TableauNode P N₁ N₂} {ch : List (TableauNode P N₁ N₂)}
    (hstep : Step .tabDec nd ch)
    (hroot : ⟨.at1 i₀ (.at2 a₀ (.neg (psiDec j a b))), false⟩ ∈ nd.entries)
    (hnd : ∀ e ∈ nd.entries, PsiDecAllowed i₀ a₀ j a b e) :
    ∀ nd' ∈ ch, ∀ e ∈ nd'.entries, PsiDecAllowed i₀ a₀ j a b e := by
  intro nd' hmem
  cases hstep with
  | negNeg _ _ _ _ hm _ =>
    rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
      first
      | (cases h; exact psiDecAllowed_appendNew_one hmem hnd (Or.inr (Or.inl rfl)))
      | cases h
  | and _ _ _ _ _ hm _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro e he
    simp only [appendNew_entries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | rfl
    · exact hnd e h
    all_goals
      rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
        first
        | (cases h; tauto)
        | (rw [psiDec_def, imp_def] at h; cases h)
        | cases h
  | dia1 _ i₁ _ _ hm _ hfresh =>
    have hi₁₀ : i₁ ≠ i₀ := fun hEq ↦ hfresh (hEq ▸ mem_branchNoms1.mpr ⟨_, hroot, by simp⟩)
    have hi₁j : i₁ ≠ j :=
      fun hEq ↦ hfresh (hEq ▸ mem_branchNoms1.mpr ⟨_, hroot, by simp [psiDec_def, imp_def]⟩)
    rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
      try (cases h; done)
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | rfl
    · exact hnd e h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁₀, hi₁j, rfl⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i₁, hi₁₀, rfl⟩)))))))
  | dia2 _ _ _ _ hc _ _ _ => cases hc
  | negDia2 _ _ _ _ _ _ hc _ _ _ => cases hc
  | bridge1 _ _ _ _ hc _ _ _ => cases hc
  | dia2d _ _ b₁ _ _ hm _ hfresh =>
    have hb₁a₀ : b₁ ≠ a₀ := fun hEq ↦ hfresh (hEq ▸ mem_branchNoms2.mpr ⟨_, hroot, by simp⟩)
    have hb₁a : b₁ ≠ a :=
      fun hEq ↦ hfresh (hEq ▸ mem_branchNoms2.mpr ⟨_, hroot, by simp [psiDec_def, imp_def]⟩)
    rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
      try (cases h; done)
    cases h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    intro e he; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | rfl | rfl
    · exact hnd e h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨b₁, rfl⟩)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inr (Or.inl ⟨b₁, hb₁a₀, hb₁a, rfl⟩))))))))))))
  | negDia2d _ _ _ _ _ _ _ hm₁ hm₂ _ =>
    rcases hnd _ hm₁ with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
      try (cases h; done)
    cases h
    rcases hnd _ hm₂ with h' | h' | h' | h' | h' | h' | ⟨_, _, _, h'⟩ | ⟨_, _, h'⟩ |
      ⟨_, _, h'⟩ | h' | h' | ⟨_, h'⟩ | ⟨_, _, _, h'⟩ | ⟨_, _, _, h'⟩ | h' <;>
      try (cases h'; done)
    · cases h'; exact False.elim (hi₀j rfl)
    · cases h'; exact False.elim (hi₀j rfl)
  | at1 _ _ _ _ _ hm _ | at2 _ _ _ _ _ hm _ | negAt2 _ _ _ _ _ hm _ =>
    rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
      try (cases h; done)
    cases h; exact psiDecAllowed_appendNew_one hmem hnd (by tauto)
  | red1 i _ _ _ hs hm _ =>
    rcases isNom1Lit_iff.mp hs with ⟨k', rfl⟩ | ⟨k', rfl⟩
    · rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨k, hk, h⟩ | ⟨_, _, h⟩ |
        h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
        try (cases h; done)
      cases h
      exact psiDecAllowed_appendNew_one hmem hnd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨i, hk, rfl⟩)))))))))
    · rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
        cases h
  | red2 _ a _ _ ht hm _ =>
    rcases isNom2Lit_iff.mp ht with ⟨d', rfl⟩ | ⟨d', rfl⟩
    · rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        h | h | ⟨_, h⟩ | ⟨c', hc'1, hc'2, h⟩ | ⟨_, _, _, h⟩ | h <;>
        try (cases h; done)
      cases h
      exact psiDecAllowed_appendNew_one hmem hnd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hc'1, hc'2, rfl⟩))))))))))))))
    · rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
        h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
        cases h
  | id1 _ _ c _ _ _ hm₁ hm₂ hacc _ =>
    rcases hacc.elim (fun h ↦ by cases h) id with ⟨rfl, rfl⟩
    rcases hnd _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂⟩ | ⟨_, _, h₂⟩ |
      ⟨k', hk', h₂⟩ | h₂ | h₂ | ⟨_, h₂⟩ | ⟨_, _, _, h₂⟩ | ⟨_, _, _, h₂⟩ | h₂ <;>
      try (cases h₂; done)
    cases h₂
    rcases hnd _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁⟩ | ⟨_, _, h₁⟩ |
      ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨c', hc'1, hc'2, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁ <;>
      try (cases h₁; done)
    all_goals
      cases h₁
      first
      | exact False.elim (hk' rfl)
      | exact psiDecAllowed_appendNew_one hmem hnd
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inl ⟨j, hi₀j.symm, rfl⟩))))))))
      | exact psiDecAllowed_appendNew_one hmem hnd (by tauto)
  | id2 _ _ _ _ _ _ hm₁ hm₂ hacc _ =>
    rcases hacc.elim (fun h ↦ by cases h) id with ⟨rfl, rfl⟩
    rcases hnd _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂⟩ | ⟨_, _, h₂⟩ |
      ⟨_, _, h₂⟩ | h₂ | h₂ | ⟨_, h₂⟩ | ⟨_, _, _, h₂⟩ | ⟨c', hc'1, hc'2, h₂⟩ | h₂ <;>
      try (cases h₂; done)
    cases h₂
    rcases hnd _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁⟩ | ⟨_, _, h₁⟩ |
      ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨_, _, _, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁ <;>
      try (cases h₁; done)
    all_goals
      cases h₁
      first
      | exact False.elim (hc'1 rfl)
      | exact False.elim (hc'2 rfl)
      | exact psiDecAllowed_appendNew_one hmem hnd
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inr (Or.inr (Or.inl ⟨b, ha₀b.symm, hab.symm, rfl⟩)))))))))))))
  | id1' _ _ _ _ _ hs hm₁ hm₂ _ =>
    rcases isNom1Lit_iff.mp hs with ⟨k', rfl⟩ | ⟨k', rfl⟩
    · rcases hnd _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂⟩ | ⟨_, _, h₂⟩ |
        ⟨_, _, h₂⟩ | h₂ | h₂ | ⟨_, h₂⟩ | ⟨_, _, _, h₂⟩ | ⟨_, _, _, h₂⟩ | h₂ <;>
        try (cases h₂; done)
      cases h₂
      rcases hnd _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁⟩ | ⟨_, _, h₁⟩ |
        ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨_, _, _, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁ <;>
        try (cases h₁; done)
      cases h₁
      exact psiDecAllowed_appendNew_one hmem hnd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨j, hi₀j.symm, rfl⟩)))))))))
    · rcases hnd _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁⟩ | ⟨_, _, h₁⟩ |
        ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨_, _, _, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁ <;>
        cases h₁
  | id2' _ _ _ _ _ ht hm₁ hm₂ _ =>
    rcases isNom2Lit_iff.mp ht with ⟨d', rfl⟩ | ⟨d', rfl⟩
    · rcases hnd _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂⟩ | ⟨_, _, h₂⟩ |
        ⟨_, _, h₂⟩ | h₂ | h₂ | ⟨_, h₂⟩ | ⟨_, _, _, h₂⟩ | ⟨_, _, _, h₂⟩ | h₂ <;>
        try (cases h₂; done)
      cases h₂
      rcases hnd _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁⟩ | ⟨_, _, h₁⟩ |
        ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨_, _, _, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁ <;>
        try (cases h₁; done)
      cases h₁
      exact psiDecAllowed_appendNew_one hmem hnd
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, ha₀b.symm, hab.symm, rfl⟩))))))))))))))
    · rcases hnd _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁⟩ | ⟨_, _, h₁⟩ |
        ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨_, _, _, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁ <;>
        cases h₁
  | dec _ _ _ _ _ hm₁ hm₂ _ =>
    rcases hnd _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨i₁, _, hi₁j, h₁⟩ | ⟨_, _, h₁⟩ |
      ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨_, _, _, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁ <;>
      try (cases h₁; done)
    cases h₁
    rcases hnd _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂⟩ | ⟨_, _, h₂⟩ |
      ⟨_, _, h₂⟩ | h₂ | h₂ | ⟨_, h₂⟩ | ⟨_, _, _, h₂⟩ | ⟨_, _, _, h₂⟩ | h₂ <;>
      try (cases h₂; done)
    cases h₂; exact False.elim (hi₁j rfl)
  | negAnd _ _ _ _ _ hm _ _ | negAt1 _ _ _ _ _ hm _ =>
    rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h
  | negDia1 _ _ _ _ _ _ hm _ _ =>
    rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h
  | neg1 _ _ _ hm _ | neg2 _ _ _ hm _ =>
    rcases hnd _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
      h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h

private lemma not_isClosedEntries_of_psiDecAllowed {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {i₀ : N₁} {a₀ : N₂} {j : N₁} {a b : N₂} (hi₀j : i₀ ≠ j)
    {l : List (TabEntry P N₁ N₂)} (hl : ∀ e ∈ l, PsiDecAllowed i₀ a₀ j a b e) :
    ¬ IsClosedEntries l := by
  rw [isClosedEntries_def]
  rintro (⟨i, c, φ, h₁, h₂⟩ | ⟨i, φ, _, h₂⟩ | ⟨c, φ, _, h₂⟩)
  · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc₂, hm₂⟩
    rcases TabEntry.hasFormula_iff.mp h₁ with ⟨acc₁, hm₁⟩
    rcases hl _ hm₂ with h₂ | h₂ | h₂ | h₂ | h₂ | h₂ | ⟨_, _, _, h₂⟩ | ⟨_, _, h₂⟩ |
      ⟨_, _, h₂⟩ | h₂ | h₂ | ⟨_, h₂⟩ | ⟨_, _, _, h₂⟩ | ⟨_, _, _, h₂⟩ | h₂ <;>
      try (first | (cases h₂; done) | (rw [psiDec_def, imp_def] at h₂; cases h₂; done))
    all_goals
      cases h₂
      rcases hl _ hm₁ with h₁ | h₁ | h₁ | h₁ | h₁ | h₁ | ⟨_, _, _, h₁⟩ | ⟨_, _, h₁⟩ |
        ⟨_, _, h₁⟩ | h₁ | h₁ | ⟨_, h₁⟩ | ⟨_, _, _, h₁⟩ | ⟨_, _, _, h₁⟩ | h₁
      all_goals
        first | (cases h₁; exact hi₀j rfl) | cases h₁
  · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, hm⟩
    rcases hl _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, h⟩ | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h
  · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, hm⟩
    rcases hl _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, h⟩ | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;> cases h

private lemma psiDec_node_inv {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {i₀ : N₁} {a₀ : N₂} {j : N₁} {a b : N₂}
    (hi₀j : i₀ ≠ j) (ha₀a : a₀ ≠ a) (ha₀b : a₀ ≠ b) (hab : a ≠ b)
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .tabDec (.at1 i₀ (.at2 a₀ (.neg (psiDec j a b)))) T) :
    ∀ p nd, T p = some nd →
      ⟨.at1 i₀ (.at2 a₀ (.neg (psiDec j a b))), false⟩ ∈ nd.entries ∧
      (∀ e ∈ nd.entries, PsiDecAllowed i₀ a₀ j a b e) ∧
      ¬ IsClosedEntries nd.entries := by
  have hinv := node_inv_of_derivation hT
    (fun nd ↦ ⟨.at1 i₀ (.at2 a₀ (.neg (psiDec j a b))), false⟩ ∈ nd.entries ∧
      ∀ e ∈ nd.entries, PsiDecAllowed i₀ a₀ j a b e)
    ⟨List.mem_cons_self, fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he; exact Or.inl he⟩
    (fun hstep hm ⟨hr, hnd⟩ ↦
      ⟨hstep.entries_subset hm _ hr, psiDecAllowed_step hi₀j ha₀a ha₀b hab hstep hr hnd _ hm⟩)
  intro p nd hp
  obtain ⟨hr, hnd⟩ := hinv p nd hp
  exact ⟨hr, hnd, not_isClosedEntries_of_psiDecAllowed hi₀j hnd⟩

private lemma exists_closed_node_of_isClosedTableau {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau c r T) (hclosed : IsClosedTableau T) :
    ∃ p nd, T p = some nd ∧ IsClosedEntries nd.entries := by
  classical
  let seq : ℕ → List Bool :=
    Nat.rec [] fun _ p ↦ if (T (p ++ [false])).isSome then p ++ [false] else p
  have hsome : ∀ n, (T (seq n)).isSome := by
    intro n; induction n with
    | zero => change (T []).isSome; rw [((isDerivationTableau_def c r T).mp hT).1]; rfl
    | succ n ih =>
      change (T (if (T (seq n ++ [false])).isSome then seq n ++ [false] else seq n)).isSome
      split_ifs with h <;> assumption
  by_cases hstop : ∃ n, ¬ (T (seq n ++ [false])).isSome
  · obtain ⟨n, hn⟩ := hstop
    obtain ⟨nd, hnd⟩ := Option.isSome_iff_exists.mp (hsome n)
    have hF : T (seq n ++ [false]) = none := by
      cases h : T (seq n ++ [false]) with | none => rfl | some _ => simp [h] at hn
    have hT' : T (seq n ++ [true]) = none := by
      rcases ((isDerivationTableau_def c r T).mp hT).2.2 (seq n) nd hnd with
        ⟨_, hT'⟩ | ⟨_, ⟨_, _, hF', _⟩ | ⟨_, _, _, hF', _⟩⟩
      · exact hT'
      · rw [hF] at hF'; cases hF'
      · rw [hF] at hF'; cases hF'
    have hmax : IsMaximalBranch T (.finite (seq n)) :=
      (isMaximalBranch_finite T (seq n)).mpr ⟨hsome n, hF, hT'⟩
    exact ⟨seq n, nd, hnd, (isClosedBranch_finite_iff hT hnd).mp (hclosed (.finite (seq n)) hmax)⟩
  · exfalso; push Not at hstop
    have hseq : ∀ n, seq n = prefixList (fun _ ↦ false) n := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        change (if (T (seq n ++ [false])).isSome then seq n ++ [false] else seq n) =
          prefixList (fun _ ↦ false) n ++ [false]
        split_ifs with h
        · rw [ih]
        · exact False.elim (h (hstop n))
    have hinf : IsMaximalBranch T (.infinite (fun _ ↦ false)) :=
      (isMaximalBranch_infinite T _).mpr fun n ↦ by rw [← hseq n]; exact hsome n
    obtain ⟨p, hp⟩ := closedTableau_branches_finite hT hclosed hinf
    cases hp

/-- Unprovability of `psiDec j a b` in $\mathbf{TAB}+Dec$ whenever `a ≠ b`. -/
theorem not_provable_tabDec_psiDec_of_ne {P : Type u} {N₁ : Type v} {N₂ : Type w}
    {j : N₁} {a b : N₂} (hab : a ≠ b) :
    ¬ Provable .tabDec (psiDec j a b : HplFormula P N₁ N₂) := by
  intro hprov
  obtain ⟨i₀, a₀, hi₀, ha₀, T, hT, hclosed⟩ := (provable_def .tabDec _).mp hprov
  have hi₀j : i₀ ≠ j := fun h ↦ hi₀ (by simp [h])
  have ha₀a : a₀ ≠ a := fun h ↦ ha₀ (by simp [h])
  have ha₀b : a₀ ≠ b := fun h ↦ ha₀ (by simp [h])
  obtain ⟨p, nd, hp, hcl⟩ := exists_closed_node_of_isClosedTableau hT hclosed
  exact (psiDec_node_inv hi₀j ha₀a ha₀b hab hT p nd hp).2.2 hcl

/-- Unprovability of `psiDec 1 1 2` in $\mathbf{TAB}+Dec$ over `ℕ`. -/
theorem not_provable_tabDec_psiDec :
    ¬ Provable .tabDec (psiDec (1 : ℕ) 1 2 : HplFormula ℕ ℕ ℕ) :=
  not_provable_tabDec_psiDec_of_ne (by decide)

/-- Direct refutation of literal Theorem 6.18: unbridged $\mathbf{TAB}+Dec$ completeness fails
over countable vocabularies `ℕ`. -/
theorem not_forall_decValid_imp_provable_tabDec :
    ¬ ∀ φ : HplFormula ℕ ℕ ℕ, DecValid φ → Provable .tabDec φ :=
  fun h ↦ not_provable_tabDec_psiDec (h _ (decValid_psiDec 1 1 2))

/-- Failure of canonical decreasingness in $\mathbf{TAB}+Dec$: there exists an open, saturated
maximal `.tabDec` derivation tableau branch rooted at `@_i₀ @_a₀ ¬(psiDec 1 1 2)` whose canonical
dependent product frame `(canonR1 S, canonDepR2 S)` is not decreasing. -/
theorem exists_open_saturated_tabDec_not_isDecreasing :
    ∃ (i₀ a₀ : ℕ) (T : List Bool → Option (TableauNode ℕ ℕ ℕ)) (b : BranchPath),
      i₀ ∉ (psiDec (1 : ℕ) 1 2 : HplFormula ℕ ℕ ℕ).noms1 ∧
      a₀ ∉ (psiDec (1 : ℕ) 1 2 : HplFormula ℕ ℕ ℕ).noms2 ∧
      IsDerivationTableau .tabDec (.at1 i₀ (.at2 a₀ (.neg (psiDec 1 1 2)))) T ∧
      IsMaximalBranch T b ∧ ¬ IsClosedBranch T b ∧ IsSaturated .tabDec (BranchSet T b) ∧
      ¬ IsDecreasing (canonR1 (BranchSet T b)) (canonDepR2 (BranchSet T b)) := by
  obtain ⟨i₀, a₀, T, b, hi₀, ha₀, hT, hb, hopen, hsat⟩ :=
    exists_open_saturated_branch_of_not_provable not_provable_tabDec_psiDec
  have hi₀1 : i₀ ≠ 1 := fun h ↦ hi₀ (by simp [h])
  have ha₀1 : a₀ ≠ 1 := fun h ↦ ha₀ (by simp [h])
  have ha₀2 : a₀ ≠ 2 := fun h ↦ ha₀ (by simp [h])
  let S := BranchSet T b
  have hS_inv : ∀ e ∈ S, PsiDecAllowed i₀ a₀ 1 1 2 e := by
    intro e he; cases b with
    | finite p =>
      rcases (mem_branchSet_finite T p e).mp he with ⟨q, _, nd, hq, hm⟩
      exact (psiDec_node_inv hi₀1 ha₀1 ha₀2 (by decide) hT q nd hq).2.1 e hm
    | infinite f =>
      rcases (mem_branchSet_infinite T f e).mp he with ⟨n, nd, hn, hm⟩
      exact (psiDec_node_inv hi₀1 ha₀1 ha₀2 (by decide) hT (prefixList f n) nd hn).2.1 e hm
  have hroot := entrySetHasFormula_root hT b
  have h2 := hsat.negNeg hroot
  have h34 := hsat.and ⟨false, h2⟩
  have h56 := hsat.and ⟨false, h34.1⟩
  obtain ⟨i₁, hi₁_acc, hi₁_nom⟩ := hsat.dia1 h56.1
  have hi₁_eq := hsat.red1 (isNom1Lit_iff.mpr (Or.inl ⟨1, rfl⟩)) ⟨false, hi₁_nom⟩
  have h1_at := hsat.at1 ⟨false, h56.2⟩
  have h1_at2 := hsat.at2 ⟨false, h1_at⟩
  obtain ⟨b₁, hb₁_acc, hb₁_nom⟩ := hsat.dia2d (by decide) h1_at2
  have hb₁_eq := hsat.red2 (isNom2Lit_iff.mpr (Or.inl ⟨2, rfl⟩)) ⟨false, hb₁_nom⟩
  have hur_i₀ : urfather1 S i₀ = i₀ := by
    apply urfather1_eq_self
    rintro ⟨k, hk⟩; rw [mem_urSet1] at hk; rcases hk with ⟨_, ⟨acc, hm⟩, _⟩
    rcases hS_inv _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨k', hk', h⟩ | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
      try (cases h; done)
    cases h; exact hk' rfl
  have hur_1 : urfather1 S 1 = 1 := by
    have h11 : ⟨.at1 1 (.nom1 1), false⟩ ∈ S :=
      hsat.id1' (isNom1Lit_iff.mpr (Or.inl ⟨1, rfl⟩)) ⟨false, hi₁_eq⟩ ⟨false, hi₁_eq⟩
    have hmem := urfather1_mem_urSet1 ⟨1, 1, ⟨false, h11⟩, ⟨false, h11⟩⟩
    rw [mem_urSet1] at hmem; rcases hmem with ⟨k, _, ⟨acc, hm⟩⟩
    rcases hS_inv _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, h⟩ | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
      try cases h
    simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.nom1.injEq] at h
    exact h.1.2
  have hur_a1 : urfather2 S 1 = 1 := by
    apply urfather2_eq_self
    rintro ⟨c', hc'⟩; rw [mem_urSet2] at hc'; rcases hc' with ⟨_, ⟨acc, hm⟩, _⟩
    rcases hS_inv _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
      ⟨_, _, h⟩ | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨c'', _, hc''a, h⟩ | h <;>
      try (cases h; done)
    cases h; exact hc''a rfl
  have hi₀_mem : i₀ ∈ branchSetNoms1 S := mem_branchSetNoms1_root hT b
  have h1_mem1 : (1 : ℕ) ∈ branchSetNoms1 S := mem_branchSetNoms1_of_at1_at2 h1_at2
  have ha1_mem2 : (1 : ℕ) ∈ branchSetNoms2 S := mem_branchSetNoms2_of_at1_at2 h1_at2
  have hb2_mem2 : (2 : ℕ) ∈ branchSetNoms2 S := mem_branchSetNoms2.mpr
    ⟨⟨.at2 b₁ (.nom2 2), false⟩, hb₁_eq, by simp⟩
  let x : canonW1 S := canonW1Mk hi₀_mem
  let x' : canonW1 S := canonW1Mk h1_mem1
  let y₁ : canonW2 S := canonW2Mk ha1_mem2
  let y₂ : canonW2 S := canonW2Mk hb2_mem2
  have hxx' : (x, x') ∈ canonR1 S := by
    rw [mem_canonR1]
    refine ⟨i₁, ?_, ⟨true, ?_⟩⟩
    · simp only [x', canonW1Mk_val]
      exact (urfather1_eq_of_mem hsat ⟨false, hi₁_eq⟩).symm
    · simpa [x, canonW1Mk_val, hur_i₀] using hi₁_acc
  have hy : (y₁, y₂) ∈ canonDepR2 S x' := by
    rw [mem_canonDepR2]
    refine ⟨b₁, ?_, ⟨true, ?_⟩⟩
    · simp only [y₂, canonW2Mk_val]; exact (urfather2_eq_of_mem hsat ⟨false, hb₁_eq⟩).symm
    · simpa [x', y₁, canonW1Mk_val, canonW2Mk_val, hur_1, hur_a1] using hb₁_acc
  refine ⟨i₀, a₀, T, b, hi₀, ha₀, hT, hb, hopen, hsat, fun hdec ↦ ?_⟩
  have hxy := hdec.subset hxx' hy
  rw [mem_canonDepR2] at hxy; rcases hxy with ⟨b', _, ⟨acc, hm⟩⟩
  simp only [x, y₁, canonW1Mk_val, canonW2Mk_val, hur_i₀, hur_a1] at hm
  rcases hS_inv _ hm with h | h | h | h | h | h | ⟨_, _, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, h⟩ | h | h | ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | h <;>
    try (cases h; done)
  · cases h; exact hi₀1 rfl
  · cases h; exact hi₀1 rfl

/-- Provability of `psiDec 1 1 2` in the repaired decreasing calculus
$\mathbf{TAB}+Dec+[\mathrm{Bridge}_1]$. -/
theorem provable_tabDecBridge_psiDec :
    Provable .tabDecBridge (psiDec (1 : ℕ) 1 2 : HplFormula ℕ ℕ ℕ) :=
  provable_tabDecBridge_complete (decValid_psiDec 1 1 2)

end TabDecIncompleteness

end HplFormula

end Papers.arxiv_2210_09630
