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

public import Papers.arxiv_2210_09630.NonTermination

/-!
# Two-Dimensional Hybrid Product Logic: HdPL Finite Termination on the Figure 5 Formula

This module formalizes the $\mathbf{HdPL}$ finite-termination half of Subsection 7.1 of Nishimura's
paper on two-dimensional hybrid product logic (complementing the HPL non-termination construction in
`Papers.«arxiv-2210.09630».NonTermination`):
- An 11-entry node invariant showing that every $\mathbf{HdPL}$ derivation tableau rooted at
  `HplFormula.infRootFormula i₀ a₀ p q r` admits only finite maximal branches
  (`HplFormula.isDerivationTableau_hdpl_infRoot_branches_finite`).
- An explicit 7-node linear chain tableau witnessing a finite open maximal $\mathbf{HdPL}$
  derivation tableau rooted at `HplFormula.infRootFormula i₀ a₀ p q r` over infinite nominal types
  (`HplFormula.exists_isMaximalTableau_hdpl_finite_open_infRoot`).

## Main declarations

- `Papers.«arxiv-2210.09630».HplFormula.isDerivationTableau_hdpl_infRoot_branches_finite`:
  every maximal branch of every $\mathbf{HdPL}$ derivation tableau rooted at `infRootFormula` is
  finite.
- `Papers.«arxiv-2210.09630».HplFormula.exists_isMaximalTableau_hdpl_finite_open_infRoot`:
  existence of an explicit finite open maximal $\mathbf{HdPL}$ tableau rooted at `infRootFormula`.

## Source correspondence

- `main.tex` (Subsection 7.1, line 1117 remark on $\mathbf{HdPL}$
  finite termination on `@_i @_a (◇₁ p ∧ □₁ ◇₂ q ∧ □₂ ◇₁ r)`): both main theorems formalize the
  remark that `infRootFormula` admits a finite $\mathbf{HdPL}$ tableau (and in fact every
  $\mathbf{HdPL}$ tableau rooted at `infRootFormula` terminates).

## Formalization notes

None.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2210_09630

namespace HplFormula

section HdplTermination

variable {P : Type u} {N₁ : Type v} {N₂ : Type w}

private lemma step_entries_toFinset_card_lt [DecidableEq (TabEntry P N₁ N₂)]
    {c : HybridCalculus} {nd : TableauNode P N₁ N₂}
    {children : List (TableauNode P N₁ N₂)} (hstep : Step c nd children)
    {nd' : TableauNode P N₁ N₂} (hmem : nd' ∈ children) :
    nd.entries.toFinset.card < nd'.entries.toFinset.card := by
  suffices hss : nd.entries.toFinset ⊂ nd'.entries.toFinset from Finset.card_lt_card hss
  have hsub : nd.entries.toFinset ⊆ nd'.entries.toFinset := fun e he ↦
    List.mem_toFinset.mpr (hstep.entries_subset hmem e (List.mem_toFinset.mp he))
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨hsub, fun hEq ↦ ?_⟩
  have hmem_new : ∀ e ∈ nd'.entries, e ∈ nd.entries := fun e he ↦
    List.mem_toFinset.mp (hEq ▸ List.mem_toFinset.mpr he)
  cases hstep with
  | and _ _ _ _ _ _ hnew =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    rcases hnew with ⟨e, he, he_not⟩
    exact he_not (hmem_new e (by simp only [appendNew_entries, List.mem_append]; exact Or.inr he))
  | negAnd _ _ _ _ _ _ hnew₁ hnew₂ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hnew₁ (hmem_new _ (by simp))
    · exact hnew₂ (hmem_new _ (by simp))
  | dia1 i j _ _ _ _ hfresh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hfresh ((mem_branchNoms1).mpr
      ⟨_, hmem_new ⟨.at1 i (.dia1 (.nom1 j)), true⟩ (by simp), by simp⟩)
  | dia2 _ a b _ _ _ _ hfresh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hfresh ((mem_branchNoms2).mpr
      ⟨_, hmem_new ⟨.at2 a (.dia2 (.nom2 b)), false⟩ (by simp), by simp⟩)
  | dia2d i a b _ _ _ _ hfresh =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hfresh ((mem_branchNoms2).mpr
      ⟨_, hmem_new ⟨.at1 i (.at2 a (.dia2 (.nom2 b))), true⟩ (by simp), by simp⟩)
  | neg1 _ _ _ _ hnew | neg2 _ _ _ _ hnew =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hnew (hmem_new _ (by simp))
  | negNeg _ _ _ _ _ hnew =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hnew (hmem_new _ (by simp))
  | at1 _ _ _ _ _ _ hnew | at2 _ _ _ _ _ _ hnew | negAt1 _ _ _ _ _ _ hnew
  | negAt2 _ _ _ _ _ _ hnew | red1 _ _ _ _ _ _ hnew | red2 _ _ _ _ _ _ hnew =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hnew (hmem_new _ (by simp))
  | dec _ _ _ _ _ _ _ hnew | bridge1 _ _ _ _ _ _ _ hnew =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hnew (hmem_new _ (by simp))
  | negDia1 _ _ _ _ _ _ _ _ hnew | id1' _ _ _ _ _ _ _ _ hnew | id2' _ _ _ _ _ _ _ _ hnew =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hnew (hmem_new _ (by simp))
  | negDia2 _ _ _ _ _ _ _ _ _ hnew | negDia2d _ _ _ _ _ _ _ _ _ hnew
  | id1 _ _ _ _ _ _ _ _ _ hnew | id2 _ _ _ _ _ _ _ _ _ hnew =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; subst hmem
    exact hnew (hmem_new _ (by simp))

private def hdplBaseList (i₀ : N₁) (a₀ : N₂) (p q r : P) : List (TabEntry P N₁ N₂) :=
  [⟨infRootFormula i₀ a₀ p q r, false⟩,
   ⟨.at1 i₀ (.at2 a₀ (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))), false⟩,
   ⟨.at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))), false⟩,
   ⟨.at1 i₀ (.at2 a₀ (.dia1 (.prop p))), false⟩,
   ⟨.at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))), false⟩]

private def hdplMidList (i₀ j : N₁) (a₀ : N₂) (p q : P) : List (TabEntry P N₁ N₂) :=
  [⟨.at1 i₀ (.dia1 (.nom1 j)), true⟩,
   ⟨.at1 j (.at2 a₀ (.prop p)), false⟩,
   ⟨.at1 j (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩,
   ⟨.at1 j (.at2 a₀ (.dia2 (.prop q))), false⟩]

private def hdplTailList (j : N₁) (a₀ b : N₂) (q : P) : List (TabEntry P N₁ N₂) :=
  [⟨.at1 j (.at2 a₀ (.dia2 (.nom2 b))), true⟩,
   ⟨.at1 j (.at2 b (.prop q)), false⟩]

private def HdplNodeInv (i₀ : N₁) (a₀ : N₂) (p q r : P) (nd : TableauNode P N₁ N₂) : Prop :=
  ∃ (j : N₁) (b : N₂),
    (∀ e ∈ nd.entries,
      e ∈ hdplBaseList i₀ a₀ p q r ∨
      (j ≠ i₀ ∧ e ∈ hdplMidList i₀ j a₀ p q) ∨
      (j ≠ i₀ ∧ b ≠ a₀ ∧ e ∈ hdplTailList j a₀ b q)) ∧
    ((∃ e ∈ nd.entries, e ∉ hdplBaseList i₀ a₀ p q r) →
      .at1 i₀ (.at2 a₀ (.dia1 (.prop p))) ∈ nd.expandedDia1) ∧
    ((∃ e ∈ nd.entries,
        e ∉ hdplBaseList i₀ a₀ p q r ∧ e ∉ hdplMidList i₀ j a₀ p q) →
      .at1 j (.at2 a₀ (.dia2 (.prop q))) ∈ nd.expandedDia2)

private lemma hdplBaseList_ne_at1_neg_neg {i₀ : N₁} {a₀ : N₂} {p q r : P} {e : TabEntry P N₁ N₂}
    (he : e ∈ hdplBaseList i₀ a₀ p q r) {i : N₁} {a : N₂} {φ : HplFormula P N₁ N₂} :
    e.formula ≠ .at1 i (.at2 a (.neg (.neg φ))) := by
  simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;>
    simp [infRootFormula_def, infRootBody_def, box1_def, box2_def]

private lemma hdpl_no_other_heads {i₀ j : N₁} {a₀ b : N₂} {p q r : P} {e : TabEntry P N₁ N₂}
    (he : e ∈ hdplBaseList i₀ a₀ p q r ∨
      (j ≠ i₀ ∧ e ∈ hdplMidList i₀ j a₀ p q) ∨
      (j ≠ i₀ ∧ b ≠ a₀ ∧ e ∈ hdplTailList j a₀ b q)) :
    (∀ i a φ ψ, e.formula ≠ .at1 i (.at2 a (.neg (.and φ ψ)))) ∧
    (∀ i a j' φ, e.formula ≠ .at1 i (.at2 a (.at1 j' φ))) ∧
    (∀ i a b' φ, e.formula ≠ .at1 i (.at2 a (.at2 b' φ))) ∧
    (∀ i a j' φ, e.formula ≠ .at1 i (.at2 a (.neg (.at1 j' φ)))) ∧
    (∀ i a b' φ, e.formula ≠ .at1 i (.at2 a (.neg (.at2 b' φ)))) ∧
    (∀ i a s, IsNom1Lit s → e.formula ≠ .at1 i (.at2 a s)) ∧
    (∀ i a t, IsNom2Lit t → e.formula ≠ .at1 i (.at2 a t)) ∧
    (∀ i j', e.formula ≠ .at1 i (.neg (.nom1 j'))) ∧
    (∀ a b', e.formula ≠ .at2 a (.neg (.nom2 b'))) ∧
    (∀ i j', e.formula ≠ .at1 i (.nom1 j')) ∧
    (∀ a b', e.formula ≠ .at2 a (.nom2 b')) := by
  have hf : e.formula = infRootFormula i₀ a₀ p q r ∨
      e.formula = .at1 i₀ (.at2 a₀ (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))) ∨
      e.formula = .at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))) ∨
      e.formula = .at1 i₀ (.at2 a₀ (.dia1 (.prop p))) ∨
      e.formula = .at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))) ∨
      e.formula = .at1 i₀ (.dia1 (.nom1 j)) ∨ e.formula = .at1 j (.at2 a₀ (.prop p)) ∨
      e.formula = .at1 j (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))) ∨
      e.formula = .at1 j (.at2 a₀ (.dia2 (.prop q))) ∨
      e.formula = .at1 j (.at2 a₀ (.dia2 (.nom2 b))) ∨
      e.formula = .at1 j (.at2 b (.prop q)) := by
    rcases he with hb | ⟨_, hm⟩ | ⟨_, _, ht⟩
    · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl <;> tauto
    · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> tauto
    · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> tauto
  generalize e.formula = f at hf ⊢
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨fun _ _ _ _ h ↦ ?_, fun _ _ _ _ h ↦ ?_, fun _ _ _ _ h ↦ ?_,
      fun _ _ _ _ h ↦ ?_, fun _ _ _ _ h ↦ ?_, fun _ _ _ hs h ↦ ?_, fun _ _ _ ht h ↦ ?_,
      fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ _ h ↦ ?_⟩ <;>
    first
    | (rcases hs with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at h)
    | (rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at h)
    | simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at h

private lemma step_hdpl_cases {i₀ j : N₁} {a₀ b : N₂} {p q r : P}
    {nd : TableauNode P N₁ N₂} {children : List (TableauNode P N₁ N₂)}
    (hent : ∀ e ∈ nd.entries,
      e ∈ hdplBaseList i₀ a₀ p q r ∨
      (j ≠ i₀ ∧ e ∈ hdplMidList i₀ j a₀ p q) ∨
      (j ≠ i₀ ∧ b ≠ a₀ ∧ e ∈ hdplTailList j a₀ b q))
    (hstep : Step .hdpl nd children) :
    (children = [appendNew nd [⟨.at1 j (.at2 a₀ (.dia2 (.prop q))), false⟩]] ∧
      j ≠ i₀ ∧
      ⟨.at1 j (.at2 a₀ (.dia2 (.prop q))), false⟩ ∉ nd.entries ∧
      ⟨.at1 j (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩ ∈ nd.entries) ∨
    (children = [appendNew nd [
      ⟨.at1 i₀ (.at2 a₀ (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))), false⟩,
      ⟨.at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))), false⟩]] ∧
      (⟨.at1 i₀ (.at2 a₀ (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))), false⟩ ∉ nd.entries ∨
       ⟨.at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))), false⟩ ∉ nd.entries)) ∨
    (children = [appendNew nd [
      ⟨.at1 i₀ (.at2 a₀ (.dia1 (.prop p))), false⟩,
      ⟨.at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))), false⟩]] ∧
      (⟨.at1 i₀ (.at2 a₀ (.dia1 (.prop p))), false⟩ ∉ nd.entries ∨
       ⟨.at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))), false⟩ ∉ nd.entries)) ∨
    (∃ j', j' ≠ i₀ ∧
      .at1 i₀ (.at2 a₀ (.dia1 (.prop p))) ∉ nd.expandedDia1 ∧
      children = [⟨nd.entries ++
        [⟨.at1 i₀ (.dia1 (.nom1 j')), true⟩, ⟨.at1 j' (.at2 a₀ (.prop p)), false⟩],
        .at1 i₀ (.at2 a₀ (.dia1 (.prop p))) :: nd.expandedDia1, nd.expandedDia2⟩]) ∨
    (∃ b', b' ≠ a₀ ∧ j ≠ i₀ ∧
      ⟨.at1 j (.at2 a₀ (.dia2 (.prop q))), false⟩ ∈ nd.entries ∧
      .at1 j (.at2 a₀ (.dia2 (.prop q))) ∉ nd.expandedDia2 ∧
      children = [⟨nd.entries ++
        [⟨.at1 j (.at2 a₀ (.dia2 (.nom2 b'))), true⟩, ⟨.at1 j (.at2 b' (.prop q)), false⟩],
        nd.expandedDia1, .at1 j (.at2 a₀ (.dia2 (.prop q))) :: nd.expandedDia2⟩]) ∨
    (children = [appendNew nd [⟨.at1 j (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩]] ∧
      j ≠ i₀ ∧
      ⟨.at1 j (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩ ∉ nd.entries ∧
      ⟨.at1 i₀ (.dia1 (.nom1 j)), true⟩ ∈ nd.entries) := by
  cases hstep with
  | negNeg i a φ acc h₁ hnew =>
    rcases hent _ h₁ with hb | ⟨hj, hm⟩ | ⟨_, _, ht⟩
    · exact False.elim (hdplBaseList_ne_at1_neg_neg hb rfl)
    · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hEq | hEq | hEq | hEq <;> try (simp at hEq; done)
      simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq,
        HplFormula.neg.injEq] at hEq
      rcases hEq with ⟨⟨rfl, rfl, rfl⟩, rfl⟩; exact Or.inl ⟨rfl, hj, hnew, h₁⟩
    · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with hEq | hEq <;> simp at hEq
  | and i a φ ψ acc h₁ hnew =>
    have hcases : (i = i₀ ∧ a = a₀ ∧
          φ = .and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))) ∧
          ψ = .box2 (.dia1 (.prop r))) ∨
        (i = i₀ ∧ a = a₀ ∧ φ = .dia1 (.prop p) ∧ ψ = .box1 (.dia2 (.prop q))) := by
      rcases hent _ h₁ with hb | ⟨_, hm⟩ | ⟨_, _, ht⟩
      · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hEq | hEq | hEq | hEq | hEq
        · simp only [TabEntry.mk.injEq, infRootFormula_def, infRootBody_def,
            HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.and.injEq] at hEq
          exact Or.inl ⟨hEq.1.1, hEq.1.2.1, hEq.1.2.2.1, hEq.1.2.2.2⟩
        · simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq,
            HplFormula.and.injEq] at hEq
          exact Or.inr ⟨hEq.1.1, hEq.1.2.1, hEq.1.2.2.1, hEq.1.2.2.2⟩
        · simp [box2_def] at hEq
        · simp at hEq
        · simp [box1_def] at hEq
      · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hEq | hEq | hEq | hEq <;> simp at hEq
      · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with hEq | hEq <;> simp at hEq
    rcases hnew with ⟨e, he, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, by rcases he with rfl | rfl <;> tauto⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, by rcases he with rfl | rfl <;> tauto⟩))
  | dia1 i j' a φ h₁ hunexp hfresh =>
    have hdia1 : i = i₀ ∧ a = a₀ ∧ φ = .prop p := by
      rcases hent _ h₁ with hb | ⟨_, hm⟩ | ⟨_, _, ht⟩
      · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hEq | hEq | hEq | hEq | hEq <;>
          simp only [TabEntry.mk.injEq, infRootFormula_def, infRootBody_def, box1_def, box2_def,
            HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.dia1.injEq,
            reduceCtorEq, and_false, false_and] at hEq
        exact ⟨hEq.1.1, hEq.1.2.1, hEq.1.2.2⟩
      · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hEq | hEq | hEq | hEq <;> simp at hEq
      · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with hEq | hEq <;> simp at hEq
    rcases hdia1 with ⟨_, _, _⟩; subst i; subst a; subst φ
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j', fun hEq ↦
      hfresh ((mem_branchNoms1).mpr ⟨_, h₁, by simp [hEq]⟩), hunexp, rfl⟩)))
  | dia2 _ _ _ _ hc _ _ _ => cases hc
  | dia2d i a b' φ hc h₁ hunexp hfresh =>
    have hdia2 : i = j ∧ a = a₀ ∧ φ = .prop q ∧ j ≠ i₀ := by
      rcases hent _ h₁ with hb | ⟨hj, hm⟩ | ⟨_, _, ht⟩
      · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hEq | hEq | hEq | hEq | hEq <;>
          simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at hEq
      · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hEq | hEq | hEq | hEq <;> try (simp at hEq; done)
        simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq,
          HplFormula.dia2.injEq] at hEq
        exact ⟨hEq.1.1, hEq.1.2.1, hEq.1.2.2, hj⟩
      · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with hEq | hEq <;> simp at hEq
    rcases hdia2 with ⟨_, _, _, hj⟩; subst i; subst a; subst φ
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b', fun hEq ↦
      hfresh ((mem_branchNoms2).mpr ⟨_, h₁, by simp [hEq]⟩), hj, h₁, hunexp, rfl⟩))))
  | negDia1 i j' a φ acc₁ acc₂ h₁ h₂ hnew =>
    have hprem1 : i = i₀ ∧ a = a₀ ∧ φ = .neg (.dia2 (.prop q)) := by
      rcases hent _ h₁ with hb | ⟨_, hm⟩ | ⟨_, _, ht⟩
      · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hEq | hEq | hEq | hEq | hEq <;>
          simp only [TabEntry.mk.injEq, infRootFormula_def, infRootBody_def, box1_def, box2_def,
            HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq,
            HplFormula.dia1.injEq, reduceCtorEq, and_false, false_and] at hEq
        exact ⟨hEq.1.1, hEq.1.2.1, hEq.1.2.2⟩
      · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hEq | hEq | hEq | hEq <;> simp at hEq
      · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with hEq | hEq <;> simp at hEq
    rcases hprem1 with ⟨_, _, _⟩; subst i; subst a; subst φ
    have hprem2 : j' = j ∧ acc₂ = true ∧ j ≠ i₀ := by
      rcases hent _ h₂ with hb | ⟨hj, hm⟩ | ⟨_, _, ht⟩
      · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hEq | hEq | hEq | hEq | hEq <;>
          simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at hEq
      · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hEq | hEq | hEq | hEq <;> try (simp at hEq; done)
        simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.dia1.injEq,
          HplFormula.nom1.injEq, true_and] at hEq; exact ⟨hEq.1, hEq.2, hj⟩
      · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with hEq | hEq <;> simp at hEq
    rcases hprem2 with ⟨_, _, hj⟩; subst j'; subst acc₂
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hj, hnew, h₂⟩))))
  | negDia2 _ _ _ _ _ _ hc _ _ _ => cases hc
  | negDia2d i a b' φ acc₁ acc₂ hc h₁ h₂ _ =>
    exfalso
    have hprem1 : i = i₀ ∧ a = a₀ := by
      rcases hent _ h₁ with hb | ⟨_, hm⟩ | ⟨_, _, ht⟩
      · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with hEq | hEq | hEq | hEq | hEq <;>
          simp only [TabEntry.mk.injEq, infRootFormula_def, infRootBody_def, box1_def, box2_def,
            HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq,
            HplFormula.dia2.injEq, reduceCtorEq, and_false, false_and] at hEq
        exact ⟨hEq.1.1, hEq.1.2.1⟩
      · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hEq | hEq | hEq | hEq <;> simp at hEq
      · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with hEq | hEq <;> simp at hEq
    rcases hprem1 with ⟨_, _⟩; subst i; subst a
    rcases hent _ h₂ with hb | ⟨_, hm⟩ | ⟨hj, _, ht⟩
    · simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hEq | hEq | hEq | hEq | hEq <;>
        simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at hEq
    · simp only [hdplMidList, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hEq | hEq | hEq | hEq <;> simp at hEq
    · simp only [hdplTailList, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with hEq | hEq <;> try (simp at hEq; done)
      simp only [TabEntry.mk.injEq, HplFormula.at1.injEq, HplFormula.at2.injEq,
        HplFormula.dia2.injEq, HplFormula.nom2.injEq] at hEq; exact hj hEq.1.1.symm
  | negAnd _ _ _ _ _ h₁ _ _ => exact False.elim ((hdpl_no_other_heads (hent _ h₁)).1 _ _ _ _ rfl)
  | at1 _ _ _ _ _ h₁ _ => exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.1 _ _ _ _ rfl)
  | at2 _ _ _ _ _ h₁ _ => exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.2.1 _ _ _ _ rfl)
  | negAt1 _ _ _ _ _ h₁ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.2.2.1 _ _ _ _ rfl)
  | negAt2 _ _ _ _ _ h₁ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.2.2.2.1 _ _ _ _ rfl)
  | red1 _ _ s _ hs h₁ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.2.2.2.2.1 _ _ s hs rfl)
  | red2 _ _ t _ ht' h₁ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.2.2.2.2.2.1 _ _ t ht' rfl)
  | neg1 _ _ _ h₁ _ => exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.2.2.2.2.2.2.1 _ _ rfl)
  | neg2 _ _ _ h₁ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₁)).2.2.2.2.2.2.2.2.1 _ _ rfl)
  | id1 _ _ _ _ _ _ _ h₂ _ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₂)).2.2.2.2.2.2.2.2.2.1 _ _ rfl)
  | id2 _ _ _ _ _ _ _ h₂ _ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₂)).2.2.2.2.2.2.2.2.2.2 _ _ rfl)
  | id1' _ _ _ _ _ _ _ h₂ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₂)).2.2.2.2.2.2.2.2.2.1 _ _ rfl)
  | id2' _ _ _ _ _ _ _ h₂ _ =>
    exact False.elim ((hdpl_no_other_heads (hent _ h₂)).2.2.2.2.2.2.2.2.2.2 _ _ rfl)
  | dec _ _ _ _ hc _ _ _ => rcases hc with hc | hc <;> cases hc
  | bridge1 _ _ _ _ hc _ _ _ => cases hc

private lemma hdplNodeInv_root (i₀ : N₁) (a₀ : N₂) (p q r : P) :
    HdplNodeInv i₀ a₀ p q r ⟨[⟨infRootFormula i₀ a₀ p q r, false⟩], [], []⟩ := by
  refine ⟨i₀, a₀, ?_, ?_, ?_⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    exact Or.inl (by simp [hdplBaseList])
  · rintro ⟨e, he, hnot⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    exact False.elim (hnot (by simp [hdplBaseList]))
  · rintro ⟨e, he, hnot1, _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he; subst he
    exact False.elim (hnot1 (by simp [hdplBaseList]))

private lemma hdplNodeInv_step {i₀ : N₁} {a₀ : N₂} {p q r : P}
    {nd : TableauNode P N₁ N₂} (hinv : HdplNodeInv i₀ a₀ p q r nd)
    {children : List (TableauNode P N₁ N₂)} (hstep : Step .hdpl nd children)
    {nd' : TableauNode P N₁ N₂} (hmem : nd' ∈ children) :
    HdplNodeInv i₀ a₀ p q r nd' := by
  rcases hinv with ⟨j, b, hent, hexp1, hexp2⟩
  have handAppend : ∀ {e₁ e₂ : TabEntry P N₁ N₂},
      e₁ ∈ hdplBaseList i₀ a₀ p q r → e₂ ∈ hdplBaseList i₀ a₀ p q r →
      HdplNodeInv i₀ a₀ p q r (appendNew nd [e₁, e₂]) := by
    intro e₁ e₂ he₁ he₂
    refine ⟨j, b, fun e he ↦ ?_, ?_, ?_⟩
    · simp only [appendNew_entries, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact hent e he
      · exact Or.inl he₁
      · exact Or.inl he₂
    · rintro ⟨e, he, h1⟩
      simp only [appendNew_entries, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact hexp1 ⟨e, he, h1⟩
      · exact False.elim (h1 he₁)
      · exact False.elim (h1 he₂)
    · rintro ⟨e, he, h1, h2⟩
      simp only [appendNew_entries, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact hexp2 ⟨e, he, h1, h2⟩
      · exact False.elim (h1 he₁)
      · exact False.elim (h1 he₂)
  have hmidAppend : ∀ {e₀ ePrem : TabEntry P N₁ N₂},
      j ≠ i₀ → e₀ ∈ hdplMidList i₀ j a₀ p q →
      ePrem ∈ nd.entries → ePrem ∉ hdplBaseList i₀ a₀ p q r →
      HdplNodeInv i₀ a₀ p q r (appendNew nd [e₀]) := by
    intro e₀ ePrem hj he₀ hprem hnotBase
    refine ⟨j, b, fun e he ↦ ?_, fun _ ↦ hexp1 ⟨ePrem, hprem, hnotBase⟩, ?_⟩
    · simp only [appendNew_entries, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with he | rfl
      · exact hent e he
      · exact Or.inr (Or.inl ⟨hj, he₀⟩)
    · rintro ⟨e, he, h1, h2⟩
      simp only [appendNew_entries, List.mem_append, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with he | rfl
      · exact hexp2 ⟨e, he, h1, h2⟩
      · exact False.elim (h2 he₀)
  have hnotBase_q : ⟨.at1 j (.at2 a₀ (.dia2 (.prop q))), false⟩ ∉ hdplBaseList i₀ a₀ p q r :=
    fun hb ↦ by
      simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hEq | hEq | hEq | hEq | hEq <;>
        simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at hEq
  have hnotBase_nom : ⟨.at1 i₀ (.dia1 (.nom1 j)), true⟩ ∉ hdplBaseList i₀ a₀ p q r :=
    fun hb ↦ by
      simp only [hdplBaseList, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with hEq | hEq | hEq | hEq | hEq <;>
        simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at hEq
  rcases step_hdpl_cases hent hstep with
    ⟨hch, hj, _, hmem7⟩ | ⟨hch, _⟩ | ⟨hch, _⟩ |
    ⟨j', hj', hunexp, hch⟩ | ⟨b', hb', hj, hmem8, hunexp, hch⟩ | ⟨hch, hj, _, hmem5⟩
  · rw [hch, List.mem_singleton] at hmem; subst hmem
    exact hmidAppend hj (by simp [hdplMidList]) hmem7
      (fun hb ↦ hdplBaseList_ne_at1_neg_neg hb rfl)
  · rw [hch, List.mem_singleton] at hmem; subst hmem
    exact handAppend (by simp [hdplBaseList]) (by simp [hdplBaseList])
  · rw [hch, List.mem_singleton] at hmem; subst hmem
    exact handAppend (by simp [hdplBaseList]) (by simp [hdplBaseList])
  · rw [hch, List.mem_singleton] at hmem; subst hmem
    have hbase : ∀ e ∈ nd.entries, e ∈ hdplBaseList i₀ a₀ p q r := fun e he ↦ by
      by_contra hnot; exact hunexp (hexp1 ⟨e, he, hnot⟩)
    refine ⟨j', b, fun e he ↦ ?_, fun _ ↦ List.mem_cons_self, ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact Or.inl (hbase e he)
      · exact Or.inr (Or.inl ⟨hj', by simp [hdplMidList]⟩)
      · exact Or.inr (Or.inl ⟨hj', by simp [hdplMidList]⟩)
    · rintro ⟨e, he, h1, h2⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with he | rfl | rfl
      · exact False.elim (h1 (hbase e he))
      · exact False.elim (h2 (by simp [hdplMidList]))
      · exact False.elim (h2 (by simp [hdplMidList]))
  · rw [hch, List.mem_singleton] at hmem; subst hmem
    have hbaseMid : ∀ e ∈ nd.entries,
        e ∈ hdplBaseList i₀ a₀ p q r ∨ (j ≠ i₀ ∧ e ∈ hdplMidList i₀ j a₀ p q) := by
      intro e he
      rcases hent e he with hb | hm | ht
      · exact Or.inl hb
      · exact Or.inr hm
      · exfalso
        exact hunexp (hexp2 ⟨e, he,
          fun hb ↦ by
            simp only [hdplBaseList, hdplTailList, List.mem_cons, List.not_mem_nil,
              or_false] at hb ht
            rcases ht.2.2 with rfl | rfl <;>
              rcases hb with hEq | hEq | hEq | hEq | hEq <;>
                simp [infRootFormula_def, infRootBody_def, box1_def, box2_def] at hEq,
          fun hm ↦ by
            simp only [hdplMidList, hdplTailList, List.mem_cons, List.not_mem_nil,
              or_false] at hm ht
            rcases ht.2.2 with rfl | rfl <;>
              rcases hm with hEq | hEq | hEq | hEq <;> simp [ht.2.1] at hEq⟩)
    refine ⟨j, b', fun e he ↦ ?_, fun _ ↦ hexp1 ⟨_, hmem8, hnotBase_q⟩,
      fun _ ↦ List.mem_cons_self⟩
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | rfl | rfl
    · rcases hbaseMid e he with hb | hm
      · exact Or.inl hb
      · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨hj, hb', by simp [hdplTailList]⟩)
    · exact Or.inr (Or.inr ⟨hj, hb', by simp [hdplTailList]⟩)
  · rw [hch, List.mem_singleton] at hmem; subst hmem
    exact hmidAppend hj (by simp [hdplMidList]) hmem5 hnotBase_nom

private lemma hdplNodeInv_card_le [DecidableEq (TabEntry P N₁ N₂)]
    {i₀ : N₁} {a₀ : N₂} {p q r : P} {nd : TableauNode P N₁ N₂}
    (hinv : HdplNodeInv i₀ a₀ p q r nd) :
    nd.entries.toFinset.card ≤ 11 := by
  rcases hinv with ⟨j, b, hent, _, _⟩
  let univList : List (TabEntry P N₁ N₂) :=
    hdplBaseList i₀ a₀ p q r ++ hdplMidList i₀ j a₀ p q ++ hdplTailList j a₀ b q
  have hsub : nd.entries.toFinset ⊆ univList.toFinset := by
    intro e he; rw [List.mem_toFinset] at he ⊢
    rcases hent e he with hb | ⟨_, hm⟩ | ⟨_, _, ht⟩
    · exact List.mem_append_left _ (List.mem_append_left _ hb)
    · exact List.mem_append_left _ (List.mem_append_right _ hm)
    · exact List.mem_append_right _ ht
  calc
    nd.entries.toFinset.card ≤ univList.toFinset.card := Finset.card_le_card hsub
    _ ≤ univList.length := List.toFinset_card_le univList
    _ = 11 := rfl

private lemma isDerivationTableau_step_of_some {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    {T : List Bool → Option (TableauNode P N₁ N₂)} (hT : IsDerivationTableau c r T)
    {p : List Bool} {d : Bool} {nd nd' : TableauNode P N₁ N₂}
    (hp : T p = some nd) (hpd : T (p ++ [d]) = some nd') :
    ∃ children, Step c nd children ∧ nd' ∈ children := by
  rcases hT.2.2 p nd hp with ⟨hnoneF, hnoneT⟩ | ⟨_, hstep⟩
  · cases d <;> [rw [hnoneF] at hpd; rw [hnoneT] at hpd] <;> cases hpd
  · rcases hstep with ⟨_, hs₁, hF, hT'⟩ | ⟨_, _, hs₂, hF, hT'⟩
    · cases d
      · rw [hF] at hpd; cases hpd; exact ⟨_, hs₁, List.mem_cons_self⟩
      · rw [hT'] at hpd; cases hpd
    · cases d
      · rw [hF] at hpd; cases hpd; exact ⟨_, hs₂, List.mem_cons_self⟩
      · rw [hT'] at hpd; cases hpd; exact ⟨_, hs₂, List.mem_cons_of_mem _ List.mem_cons_self⟩

private lemma isDerivationTableau_hdpl_infRoot_inv
    (p q r : P) (i₀ : N₁) (a₀ : N₂)
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .hdpl (infRootFormula i₀ a₀ p q r) T) :
    ∀ path nd, T path = some nd → HdplNodeInv i₀ a₀ p q r nd := by
  intro path
  induction path using List.reverseRecOn with
  | nil => intro nd hp; rw [hT.1] at hp; cases hp; exact hdplNodeInv_root i₀ a₀ p q r
  | append_singleton pref d ih =>
    intro nd' hpd
    obtain ⟨nd, hpref⟩ := Option.isSome_iff_exists.mp
      (hT.isSome_of_prefix ⟨[d], rfl⟩ (by rw [hpd]; rfl))
    obtain ⟨ch, hstep, hmem⟩ := isDerivationTableau_step_of_some hT hpref hpd
    exact hdplNodeInv_step (ih nd hpref) hstep hmem

/-- For every propositional assignment `p, q, r`, every nominal choice `i₀, a₀`, and every
$\mathbf{HdPL}$ derivation tableau `T` rooted at `infRootFormula i₀ a₀ p q r`, every maximal branch
of `T` is finite. -/
theorem isDerivationTableau_hdpl_infRoot_branches_finite
    (p q r : P) (i₀ : N₁) (a₀ : N₂)
    {T : List Bool → Option (TableauNode P N₁ N₂)}
    (hT : IsDerivationTableau .hdpl (infRootFormula i₀ a₀ p q r) T)
    {b : BranchPath} (hb : IsMaximalBranch T b) :
    ∃ path : List Bool, b = .finite path := by
  classical
  cases b with
  | finite path => exact ⟨path, rfl⟩
  | infinite f =>
    exfalso
    have hcard : ∀ n : ℕ, ∃ nd,
        T (prefixList f n) = some nd ∧ n + 1 ≤ nd.entries.toFinset.card := by
      intro n
      induction n with
      | zero =>
        refine ⟨⟨[⟨infRootFormula i₀ a₀ p q r, false⟩], [], []⟩, by simp [hT.1], by simp⟩
      | succ n ih =>
        obtain ⟨nd, hn, hcn⟩ := ih
        obtain ⟨nd', hn'⟩ := Option.isSome_iff_exists.mp (hb (n + 1))
        rw [prefixList_succ] at hn'
        obtain ⟨ch, hstep, hmem⟩ := isDerivationTableau_step_of_some hT hn hn'
        have hlt := step_entries_toFinset_card_lt hstep hmem
        exact ⟨nd', hn', by omega⟩
    obtain ⟨nd₁₁, h11, hc11⟩ := hcard 11
    have hle := hdplNodeInv_card_le (isDerivationTableau_hdpl_infRoot_inv p q r i₀ a₀ hT _ _ h11)
    omega

private lemma chainTableau_none_ext (nodes : List (TableauNode P N₁ N₂)) :
    ∀ p b, chainTableau nodes p = none → chainTableau nodes (p ++ [b]) = none := by
  induction nodes with
  | nil => intro _ _ _; rfl
  | cons _ tl ih =>
    intro p b hp
    cases p with | nil => simp at hp | cons hd q => cases hd <;> [exact ih q b hp; rfl]

private lemma chainTableau_steps_ext {c : HybridCalculus} :
    ∀ (nodes : List (TableauNode P N₁ N₂)),
      List.IsChain (fun nd₁ nd₂ ↦ ¬ IsClosedEntries nd₁.entries ∧ Step c nd₁ [nd₂]) nodes →
      ∀ p nd, chainTableau nodes p = some nd →
        (chainTableau nodes (p ++ [false]) = none ∧
          chainTableau nodes (p ++ [true]) = none) ∨
        (¬ IsClosedEntries nd.entries ∧
          ((∃ nd₁, Step c nd [nd₁] ∧ chainTableau nodes (p ++ [false]) = some nd₁ ∧
              chainTableau nodes (p ++ [true]) = none) ∨
           (∃ ndL ndR, Step c nd [ndL, ndR] ∧ chainTableau nodes (p ++ [false]) = some ndL ∧
             chainTableau nodes (p ++ [true]) = some ndR)))
  | [], _, _, _, hp => by simp at hp
  | [_], _, p, _, hp => by
    cases p with
    | nil =>
      simp only [chainTableau_cons_nil, Option.some.injEq] at hp; subst hp
      exact Or.inl ⟨rfl, rfl⟩
    | cons b _ => cases b <;> simp at hp
  | _ :: nd₁ :: tl, hchain, p, nd, hp => by
    cases p with
    | nil =>
      simp only [chainTableau_cons_nil, Option.some.injEq] at hp; subst hp
      rw [List.isChain_cons_cons] at hchain
      exact Or.inr ⟨hchain.1.1, Or.inl ⟨nd₁, hchain.1.2, rfl, rfl⟩⟩
    | cons b q =>
      cases b
      · rw [List.isChain_cons_cons] at hchain
        exact chainTableau_steps_ext (nd₁ :: tl) hchain.2 q nd hp
      · simp at hp

private lemma chainTableau_leaf_last :
    ∀ (nds : List (TableauNode P N₁ N₂)) (h : nds ≠ []),
      ∃ p, chainTableau nds p = some (nds.getLast h) ∧
        chainTableau nds (p ++ [false]) = none ∧
        chainTableau nds (p ++ [true]) = none ∧
        ∀ q nd, chainTableau nds q = some nd →
          chainTableau nds (q ++ [false]) = none →
          chainTableau nds (q ++ [true]) = none →
          nd = nds.getLast h
  | [], h => False.elim (h rfl)
  | [x], _ => ⟨[], rfl, rfl, rfl, fun q _ hq _ _ ↦ by
      cases q with
      | nil => simp only [chainTableau_cons_nil, Option.some.injEq] at hq; exact hq.symm
      | cons b _ => cases b <;> simp at hq⟩
  | _ :: y :: ys, _ => by
      obtain ⟨p, hp, hF, hT', huniq⟩ := chainTableau_leaf_last (y :: ys) (List.cons_ne_nil _ _)
      refine ⟨false :: p, hp, hF, hT', fun q nd hq hqF hqT ↦ ?_⟩
      cases q with
      | nil => simp at hqF
      | cons b q' =>
        cases b
        · exact huniq q' nd hq hqF hqT
        · simp at hq

private lemma chainTableau_hdpl_open_maximal {c : HybridCalculus} {r : HplFormula P N₁ N₂}
    (nodes : List (TableauNode P N₁ N₂)) (hhead : nodes.head? = some ⟨[⟨r, false⟩], [], []⟩)
    (hchain : List.IsChain (fun nd₁ nd₂ ↦ ¬ IsClosedEntries nd₁.entries ∧ Step c nd₁ [nd₂]) nodes)
    (hne : nodes ≠ []) (hopenLast : ¬ IsClosedEntries (nodes.getLast hne).entries)
    (hmaxLast : ¬ ∃ children, Step c (nodes.getLast hne) children) :
    IsMaximalTableau c r (chainTableau nodes) ∧ ¬ IsClosedTableau (chainTableau nodes) := by
  cases nodes with
  | nil => exact False.elim (hne rfl)
  | cons nd₀ tl =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    have hT : IsDerivationTableau c r (chainTableau (nd₀ :: tl)) :=
      ⟨by simp [hhead], chainTableau_none_ext (nd₀ :: tl),
        chainTableau_steps_ext (nd₀ :: tl) hchain⟩
    obtain ⟨pLast, hpLast, hFLast, hTLast, huniqLast⟩ := chainTableau_leaf_last (nd₀ :: tl) hne
    have hmax : IsMaximalTableau c r (chainTableau (nd₀ :: tl)) := by
      refine ⟨hT, fun q nd hq hqF hqT _ ↦ ?_⟩
      rw [huniqLast q nd hq hqF hqT]
      exact hmaxLast
    have hnotClosed : ¬ IsClosedTableau (chainTableau (nd₀ :: tl)) := fun hclosed ↦
      hopenLast ((isClosedBranch_finite_iff hT hpLast).mp
        (hclosed (.finite pLast) ⟨by rw [hpLast]; rfl, hFLast, hTLast⟩))
    exact ⟨hmax, hnotClosed⟩

/-- Over infinite nominal types `N₁`, `N₂`, for every `p q r : P`, `i₀ : N₁`, `a₀ : N₂`, there
exists a finite open maximal $\mathbf{HdPL}$ derivation tableau rooted at
`infRootFormula i₀ a₀ p q r`. -/
theorem exists_isMaximalTableau_hdpl_finite_open_infRoot [Infinite N₁] [Infinite N₂]
    (p q r : P) (i₀ : N₁) (a₀ : N₂) :
    ∃ T : List Bool → Option (TableauNode P N₁ N₂),
      IsMaximalTableau .hdpl (infRootFormula i₀ a₀ p q r) T ∧
      ¬ IsClosedTableau T ∧
      ∀ b, IsMaximalBranch T b → ∃ path : List Bool, b = .finite path := by
  obtain ⟨i₁, hi₁⟩ := exists_fresh_nom1 ({i₀} : Set N₁) (Set.finite_singleton i₀)
  obtain ⟨a₁, ha₁⟩ := exists_fresh_nom2 ({a₀} : Set N₂) (Set.finite_singleton a₀)
  have hi₁₀ : i₁ ≠ i₀ := by simpa using hi₁
  have ha₁₀ : a₁ ≠ a₀ := by simpa using ha₁
  let e₀ : TabEntry P N₁ N₂ := ⟨infRootFormula i₀ a₀ p q r, false⟩
  let e₁ : TabEntry P N₁ N₂ :=
    ⟨.at1 i₀ (.at2 a₀ (.and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))), false⟩
  let e₂ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₀ (.box2 (.dia1 (.prop r)))), false⟩
  let e₃ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₀ (.dia1 (.prop p))), false⟩
  let e₄ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.at2 a₀ (.box1 (.dia2 (.prop q)))), false⟩
  let e₅ : TabEntry P N₁ N₂ := ⟨.at1 i₀ (.dia1 (.nom1 i₁)), true⟩
  let e₆ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a₀ (.prop p)), false⟩
  let e₇ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a₀ (.neg (.neg (.dia2 (.prop q))))), false⟩
  let e₈ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a₀ (.dia2 (.prop q))), false⟩
  let e₉ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a₀ (.dia2 (.nom2 a₁))), true⟩
  let e₁₀ : TabEntry P N₁ N₂ := ⟨.at1 i₁ (.at2 a₁ (.prop q)), false⟩
  let nd₀ : TableauNode P N₁ N₂ := ⟨[e₀], [], []⟩
  let nd₁ := appendNew nd₀ [e₁, e₂]
  let nd₂ := appendNew nd₁ [e₃, e₄]
  let nd₃ : TableauNode P N₁ N₂ := ⟨nd₂.entries ++ [e₅, e₆], [e₃.formula], []⟩
  let nd₄ := appendNew nd₃ [e₇]
  let nd₅ := appendNew nd₄ [e₈]
  let nd₆ : TableauNode P N₁ N₂ := ⟨nd₅.entries ++ [e₉, e₁₀], nd₅.expandedDia1, [e₈.formula]⟩
  have hs₀ : Step .hdpl nd₀ [nd₁] :=
    .and_of_notMem (nd := nd₀) (i := i₀) (a := a₀)
      (φ := .and (.dia1 (.prop p)) (.box1 (.dia2 (.prop q))))
      (ψ := .box2 (.dia1 (.prop r))) (acc := false)
      (by simp [nd₀, e₀, infRootFormula_def, infRootBody_def])
      (Or.inl (by simp [nd₀, e₀, infRootFormula_def, infRootBody_def]))
  have hs₁ : Step .hdpl nd₁ [nd₂] :=
    .and_of_notMem (nd := nd₁) (i := i₀) (a := a₀)
      (φ := .dia1 (.prop p)) (ψ := .box1 (.dia2 (.prop q))) (acc := false)
      (by simp [nd₁, e₁])
      (Or.inl (by simp [nd₁, nd₀, e₀, e₁, e₂, infRootFormula_def, infRootBody_def, box2_def]))
  have hs₂ : Step .hdpl nd₂ [nd₃] :=
    .dia1 .hdpl nd₂ i₀ i₁ a₀ (.prop p) (by simp [nd₂, e₃]) (by simp [nd₂, nd₁, nd₀]) (by
      simp only [mem_branchNoms1, nd₂, nd₁, nd₀, appendNew_entries,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
      rintro ⟨e, rfl | rfl | rfl | rfl | rfl, he⟩ <;>
        exact hi₁₀ (by simpa [e₀, e₁, e₂, e₃, e₄, infRootFormula_def] using he))
  have hs₃ : Step .hdpl nd₃ [nd₄] :=
    .negDia1 .hdpl nd₃ i₀ i₁ a₀ (.neg (.dia2 (.prop q))) false true
      (by have h4 : e₄ ∈ nd₃.entries := by simp [nd₃, nd₂]
          simpa [e₄, box1_def] using h4)
      (by simp [nd₃, e₅])
      (by simp [nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅, e₆, infRootFormula_def,
          infRootBody_def, box1_def, box2_def, hi₁₀])
  have hs₄ : Step .hdpl nd₄ [nd₅] :=
    .negNeg .hdpl nd₄ i₁ a₀ (.dia2 (.prop q)) false (by simp [nd₄, e₇])
      (by simp [nd₄, nd₃, nd₂, nd₁, nd₀, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, infRootFormula_def,
          infRootBody_def, box1_def, box2_def, hi₁₀])
  have hs₅ : Step .hdpl nd₅ [nd₆] :=
    .dia2d .hdpl nd₅ i₁ a₀ a₁ (.prop q) (by decide) (by simp [nd₅, e₈])
      (by simp [nd₅, nd₄, nd₃]) (by
        simp only [mem_branchNoms2, nd₅, nd₄, nd₃, nd₂, nd₁, nd₀, appendNew_entries,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro ⟨e, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, he⟩ <;>
          first
          | simp [e₅] at he
          | exact ha₁₀ (by simpa [e₀, e₁, e₂, e₃, e₄, e₆, e₇, e₈, infRootFormula_def] using he))
  have hnd6 : nd₆.entries = [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀] := by
    simp [nd₆, nd₅, nd₄, nd₃, nd₂, nd₁, nd₀]
  have hopen6 : ¬ IsClosedEntries nd₆.entries := by
    rw [isClosedEntries_def, hnd6]
    rintro (⟨i, a, φ, h₁, h₂⟩ | ⟨i, φ, h₁, h₂⟩ | ⟨a, φ, h₁, h₂⟩)
    · rcases TabEntry.hasFormula_iff.mp h₂ with ⟨acc, h₂⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇,
        e₈, e₉, e₁₀, infRootFormula_def, infRootBody_def, box1_def, box2_def, TabEntry.mk.injEq,
        HplFormula.at1.injEq, HplFormula.at2.injEq, HplFormula.neg.injEq, reduceCtorEq,
        false_and, and_false, false_or, or_false] at h₂
      rcases h₂ with ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ | ⟨⟨rfl, rfl, rfl⟩, _⟩ <;>
        simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, infRootFormula_def, infRootBody_def,
          box1_def, box2_def] at h₁
    · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, infRootFormula_def] at h₂
    · simp [e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀, infRootFormula_def] at h₂
  have hopenStep : ∀ {x y : TableauNode P N₁ N₂},
      Step .hdpl x [y] → ¬ IsClosedEntries y.entries → ¬ IsClosedEntries x.entries :=
    fun hs hy h ↦ hy (h.mono (hs.entries_subset List.mem_cons_self))
  have hopen5 := hopenStep hs₅ hopen6
  have hopen4 := hopenStep hs₄ hopen5
  have hopen3 := hopenStep hs₃ hopen4
  have hopen2 := hopenStep hs₂ hopen3
  have hopen1 := hopenStep hs₁ hopen2
  have hopen0 := hopenStep hs₀ hopen1
  have hmax6 : ¬ ∃ children, Step .hdpl nd₆ children := by
    rintro ⟨children, hstep⟩
    have hent6 : ∀ e ∈ nd₆.entries,
        e ∈ hdplBaseList i₀ a₀ p q r ∨
        (i₁ ≠ i₀ ∧ e ∈ hdplMidList i₀ i₁ a₀ p q) ∨
        (i₁ ≠ i₀ ∧ a₁ ≠ a₀ ∧ e ∈ hdplTailList i₁ a₀ a₁ q) := by
      intro e he; rw [hnd6] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hdplBaseList, hdplMidList, hdplTailList, e₀, e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉,
          e₁₀, hi₁₀, ha₁₀]
    rcases step_hdpl_cases hent6 hstep with
      ⟨_, _, hnot, _⟩ | ⟨_, hnot⟩ | ⟨_, hnot⟩ | ⟨_, _, hunexp, _⟩ |
      ⟨_, _, _, _, hunexp, _⟩ | ⟨_, _, hnot, _⟩
    · exact hnot (by rw [hnd6]; simp [e₈])
    · rcases hnot with hnot | hnot <;> exact hnot (by rw [hnd6]; simp [e₁, e₂])
    · rcases hnot with hnot | hnot <;> exact hnot (by rw [hnd6]; simp [e₃, e₄])
    · exact hunexp (by simp [nd₆, nd₅, nd₄, nd₃, e₃])
    · exact hunexp (by simp [nd₆, e₈])
    · exact hnot (by rw [hnd6]; simp [e₇])
  have hchain : List.IsChain (fun x y ↦ ¬ IsClosedEntries x.entries ∧ Step .hdpl x [y])
      [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅, nd₆] :=
    .cons_cons ⟨hopen0, hs₀⟩ (.cons_cons ⟨hopen1, hs₁⟩ (.cons_cons ⟨hopen2, hs₂⟩
      (.cons_cons ⟨hopen3, hs₃⟩ (.cons_cons ⟨hopen4, hs₄⟩ (.cons_cons ⟨hopen5, hs₅⟩
        (.singleton _))))))
  obtain ⟨hmax, hnotClosed⟩ := chainTableau_hdpl_open_maximal
    [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅, nd₆] rfl hchain (List.cons_ne_nil _ _) hopen6 hmax6
  exact ⟨chainTableau [nd₀, nd₁, nd₂, nd₃, nd₄, nd₅, nd₆], hmax, hnotClosed,
    fun _ hb ↦ isDerivationTableau_hdpl_infRoot_branches_finite p q r i₀ a₀ hmax.1 hb⟩

end HdplTermination

end HplFormula

end Papers.arxiv_2210_09630
