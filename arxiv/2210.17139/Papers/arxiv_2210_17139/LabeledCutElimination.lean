module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, "Nested Sequents for
   Intuitionistic Grammar Logics via Structural Refinement", arXiv:2210.17139 (v2),
   https://arxiv.org/abs/2210.17139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_17139.LabeledContraction

import Mathlib.Logic.Equiv.Defs

/-!
# Cut-Elimination for Labeled Sequent Calculi

This module formalizes cut-elimination (admissibility of the $(\mathrm{cut})$ rule) in
$\mathbf{L}_\Sigma(\mathcal{A})$ from Section 3 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.lcalc_cut_admiss`: Context-splitting admissibility of $(\mathrm{cut})$
  in $\mathbf{L}_\Sigma(\mathcal{A})$.
* `Papers.arxiv_2210_17139.lcalc_cut_same`: Context-sharing admissibility of $(\mathrm{cut})$
  obtained via iterated relational and formula contraction.

## Source correspondence

* `thm:cut-elim` (`body-3.tex:479`) -> `lcalc_cut_admiss`, `lcalc_cut_same`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

/-! ### Multiset Helpers -/

private theorem multiset_cons_eq_cons_cases {β : Type*} {a b : β} {s t : Multiset β}
    (h : a ::ₘ s = b ::ₘ t) :
    (a = b ∧ s = t) ∨ ∃ u, s = b ::ₘ u ∧ t = a ::ₘ u := by
  classical
  by_cases hab : a = b
  · subst hab; exact Or.inl ⟨rfl, (Multiset.cons_inj_right _).mp h⟩
  · have hb : b ∈ s := by
      have : b ∈ a ::ₘ s := h ▸ Multiset.mem_cons_self _ _
      exact (Multiset.mem_cons.mp this).resolve_left (Ne.symm hab)
    rcases Multiset.exists_cons_of_mem hb with ⟨u, rfl⟩
    rw [Multiset.cons_swap] at h
    exact Or.inr ⟨u, rfl, ((Multiset.cons_inj_right _).mp h).symm⟩

private theorem multiset_cons3 {β : Type*} (a b c : β) (s : Multiset β) :
    a ::ₘ b ::ₘ c ::ₘ s = c ::ₘ a ::ₘ b ::ₘ s := by
  rw [Multiset.cons_swap b c, Multiset.cons_swap a c]

private theorem lcalc_wk_deriv {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R R' : Multiset (RelAtom L α)} {Γ Γ' : Multiset (LabeledFormula L P α)}
    {v : L} {A : Formula P α} (hd : LCalcDeriv 𝒜 ⟨R, Γ, v, A⟩) :
    LCalcDeriv 𝒜 ⟨R' + R, Γ + Γ', v, A⟩ := by
  rcases hd with ⟨h, hd⟩
  rcases lcalc_wk_hp_admiss (R' := R') (Γ' := Γ') hd with ⟨k, _, dk⟩
  exact ⟨k, dk⟩

private theorem lcalc_wk_deriv_comm {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R R' : Multiset (RelAtom L α)} {Γ Γ' : Multiset (LabeledFormula L P α)}
    {v : L} {A : Formula P α} (hd : LCalcDeriv 𝒜 ⟨R, Γ, v, A⟩) :
    LCalcDeriv 𝒜 ⟨R + R', Γ' + Γ, v, A⟩ := by
  simpa [add_comm] using lcalc_wk_deriv (R' := R') (Γ' := Γ') hd

/-! ### Left-Premise Permutations (Non-Principal Left Rules) -/

/-- Auxiliary lemma: given the cut induction hypothesis at a fixed complexity and strictly smaller
sum of heights, permute a non-principal rule on the left premise above the cut. -/
private theorem cut_perm_right {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {A : Formula P α} {h₁ h₂ : ℕ}
    {R₁ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)}
    {w u : L} {B : Formula P α}
    (ih_h : ∀ {k₁ k₂ : ℕ}, k₁ + k₂ < h₁ + h₂ →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDerivAt 𝒜 k₁ ⟨Ra, Γa, wa, A⟩ →
        LCalcDerivAt 𝒜 k₂ ⟨Rb, ⟨wa, A⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (d₁ : LCalcDerivAt 𝒜 h₁ ⟨R₁, Γ₁, w, A⟩)
    (d₂ : LCalcDerivAt 𝒜 h₂ ⟨R₂, ⟨w, A⟩ ::ₘ Γ₂, u, B⟩)
    (h_or : ∀ A₁ A₂ : Formula P α, A ≠ A₁.or A₂)
    (h_and : ∀ A₁ A₂ : Formula P α, A ≠ A₁.and A₂)
    (h_dia : ∀ (x : ModalChar α) (A₀ : Formula P α), A ≠ A₀.dia x)
    (h_imp : ∀ {h₂a h₂b : ℕ} {A₁ A₂ : Formula P α}, A = A₁.imp A₂ → h₂ = max h₂a h₂b + 1 →
      LCalcDerivAt 𝒜 h₂a ⟨R₂, ⟨w, A₁.imp A₂⟩ ::ₘ Γ₂, w, A₁⟩ →
      LCalcDerivAt 𝒜 h₂b ⟨R₂, ⟨w, A₂⟩ ::ₘ Γ₂, u, B⟩ →
      LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u, B⟩)
    (h_box : ∀ {h₂' : ℕ} {R₂₀ : Multiset (RelAtom L α)} {v : L} {x : ModalChar α}
      {A₀ : Formula P α}, A = A₀.box x → h₂ = h₂' + 1 → R₂ = ⟨w, x, v⟩ ::ₘ R₂₀ →
      LCalcDerivAt 𝒜 h₂' ⟨⟨w, x, v⟩ ::ₘ R₂₀, ⟨w, A₀.box x⟩ ::ₘ ⟨v, A₀⟩ ::ₘ Γ₂, u, B⟩ →
      LCalcDeriv 𝒜 ⟨R₁ + (⟨w, x, v⟩ ::ₘ R₂₀), Γ₁ + Γ₂, u, B⟩) :
    LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u, B⟩ := by
  classical
  generalize hΛ₂ : (LabeledSequent.mk R₂ (⟨w, A⟩ ::ₘ Γ₂) u B) = Λ₂ at d₂
  cases d₂ with
  | @id R₀ Γ₀ w₀ p =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, hΓ, rfl, rfl⟩
    rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₀', rfl, rfl⟩
    · rcases LabeledFormula.mk.inj heq with ⟨rfl, rfl⟩
      simpa [add_comm] using lcalc_wk_deriv (R' := R₂) (Γ' := Γ₂) ⟨h₁, d₁⟩
    · rw [Multiset.add_cons]; exact ⟨0, .id _ _ _ _⟩
  | @botL R₀ Γ₀ w₀ v₀ B₀ =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, hΓ, rfl, rfl⟩
    rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₀', rfl, rfl⟩
    · rcases LabeledFormula.mk.inj heq with ⟨rfl, rfl⟩
      rcases lcalc_botR_hp_admiss (u := u) (A := B) d₁ with ⟨k, _, dk⟩
      simpa [add_comm] using lcalc_wk_deriv (R' := R₂) (Γ' := Γ₂) ⟨k, dk⟩
    · rw [Multiset.add_cons]; exact ⟨0, .botL _ _ _ _ _⟩
  | @serD h₂' _ _ w₀ v₀ _ x _ hser hfresh d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    have hfin : ((LabeledSequent.mk (R₁ + R₂) (Γ₁ + Γ₂) u B).labels ∪
        {w, w₀, v₀}).Finite :=
      (LabeledSequent.mk _ _ _ _).labels_finite.union
        (Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton v₀)))
    rcases hfin.exists_notMem with ⟨z, hz⟩
    have hzΛ : z ∉ (LabeledSequent.mk (R₁ + R₂) (Γ₁ + Γ₂) u B).labels := fun h => hz (Or.inl h)
    have hzw : z ≠ w := fun h => hz (Or.inr (Or.inl h))
    have hzOld : z ∉ (LabeledSequent.mk R₂ (⟨w, A⟩ ::ₘ Γ₂) u B).labels := by
      rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
      · exact hzΛ (Or.inl (Or.inl (by
          rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_add.mpr (Or.inr hr), hrt⟩)))
      · rcases Multiset.mem_cons.mp hlf with rfl | hlf
        · exact hzw rfl
        · exact hzΛ (Or.inl (Or.inr ⟨lf, Multiset.mem_add.mpr (Or.inr hlf), rfl⟩))
      · exact hzΛ (Or.inr hl)
    have ds := lcalc_mapLabel_inj (Equiv.swap v₀ z).injective d₂'
    have hfix := mapLabel_swap_of_notMem (u := v₀) (z := z) (R := R₂)
      (Γ := ⟨w, A⟩ ::ₘ Γ₂) (v := u)
      (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
      (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hzOld (Or.inl (Or.inr h)))
      (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
    simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
      Equiv.swap_apply_left, hfix.1, hfix.2.1, hfix.2.2] at ds
    rcases ih_h (by omega) d₁ ds with ⟨k, dk⟩
    rw [Multiset.add_cons] at dk
    exact ⟨k + 1, .serD hser hzΛ dk⟩
  | @orL h₂a h₂b _ Γ₀ w₀ _ C₁ C₂ _ d₂a d₂b =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, hΓ, rfl, rfl⟩
    rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₀', rfl, rfl⟩
    · exact False.elim (h_or C₁ C₂ (LabeledFormula.mk.inj heq).2)
    · rw [Multiset.cons_swap] at d₂a d₂b
      rcases ih_h (by omega) d₁ d₂a with ⟨ka, dka⟩
      rcases ih_h (by omega) d₁ d₂b with ⟨kb, dkb⟩
      rw [Multiset.add_cons] at dka dkb ⊢
      exact ⟨max ka kb + 1, .orL dka dkb⟩
  | @orR₁ h₂' _ _ _ _ D₂ d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    rcases ih_h (by omega) d₁ d₂' with ⟨k, dk⟩
    exact ⟨k + 1, .orR₁ D₂ dk⟩
  | @orR₂ h₂' _ _ _ D₁ _ d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    rcases ih_h (by omega) d₁ d₂' with ⟨k, dk⟩
    exact ⟨k + 1, .orR₂ D₁ dk⟩
  | @andL h₂' _ Γ₀ w₀ _ C₁ C₂ _ d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, hΓ, rfl, rfl⟩
    rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₀', rfl, rfl⟩
    · exact False.elim (h_and C₁ C₂ (LabeledFormula.mk.inj heq).2)
    · have d₂'' : LCalcDerivAt 𝒜 h₂'
          ⟨R₂, ⟨w, A⟩ ::ₘ ⟨w₀, C₁⟩ ::ₘ ⟨w₀, C₂⟩ ::ₘ Γ₀', u, B⟩ :=
        multiset_cons3 ⟨w₀, C₁⟩ ⟨w₀, C₂⟩ ⟨w, A⟩ Γ₀' ▸ d₂'
      rcases ih_h (by omega) d₁ d₂'' with ⟨k, dk⟩
      rw [Multiset.add_cons, Multiset.add_cons] at dk
      rw [Multiset.add_cons]
      exact ⟨k + 1, .andL dk⟩
  | @andR h₂a h₂b _ _ _ _ _ d₂a d₂b =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    rcases ih_h (by omega) d₁ d₂a with ⟨ka, dka⟩
    rcases ih_h (by omega) d₁ d₂b with ⟨kb, dkb⟩
    exact ⟨max ka kb + 1, .andR dka dkb⟩
  | @impL h₂a h₂b _ Γ₀ w₀ _ C₁ C₂ _ d₂a d₂b =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, hΓ, rfl, rfl⟩
    rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₀', rfl, rfl⟩
    · rcases LabeledFormula.mk.inj heq with ⟨rfl, hF⟩
      exact h_imp hF rfl d₂a d₂b
    · rw [Multiset.cons_swap] at d₂a d₂b
      rcases ih_h (by omega) d₁ d₂a with ⟨ka, dka⟩
      rcases ih_h (by omega) d₁ d₂b with ⟨kb, dkb⟩
      rw [Multiset.add_cons] at dka dkb ⊢
      exact ⟨max ka kb + 1, .impL dka dkb⟩
  | @impR h₂' _ _ _ _ _ d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    rw [Multiset.cons_swap] at d₂'
    rcases ih_h (by omega) d₁ d₂' with ⟨k, dk⟩
    rw [Multiset.add_cons] at dk
    exact ⟨k + 1, .impR dk⟩
  | @diaL h₂' _ Γ₀ w₀ v₀ _ x C₀ _ hfresh d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, hΓ, rfl, rfl⟩
    rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₀', rfl, rfl⟩
    · exact False.elim (h_dia x C₀ (LabeledFormula.mk.inj heq).2)
    · have hfin : ((LabeledSequent.mk (R₁ + R₂)
          (⟨w₀, C₀.dia x⟩ ::ₘ (Γ₁ + Γ₀')) u B).labels ∪ {w}).Finite :=
        (LabeledSequent.mk _ _ _ _).labels_finite.union (Set.finite_singleton w)
      rcases hfin.exists_notMem with ⟨z, hz⟩
      have hzΛ : z ∉ (LabeledSequent.mk (R₁ + R₂)
          (⟨w₀, C₀.dia x⟩ ::ₘ (Γ₁ + Γ₀')) u B).labels := fun h => hz (Or.inl h)
      have hzw : z ≠ w := fun h => hz (Or.inr h)
      have hw₀v₀ : w₀ ≠ v₀ := fun h =>
        hfresh (Or.inl (Or.inr ⟨⟨w₀, C₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hw₀z : w₀ ≠ z := fun h =>
        hzΛ (Or.inl (Or.inr ⟨⟨w₀, C₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hzOld : z ∉ (LabeledSequent.mk R₂
          (⟨w₀, C₀.dia x⟩ ::ₘ ⟨w, A⟩ ::ₘ Γ₀') u B).labels := by
        rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
        · exact hzΛ (Or.inl (Or.inl (by
            rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_add.mpr (Or.inr hr), hrt⟩)))
        · rcases Multiset.mem_cons.mp hlf with rfl | hlf
          · exact hw₀z rfl
          · rcases Multiset.mem_cons.mp hlf with rfl | hlf
            · exact hzw rfl
            · exact hzΛ (Or.inl (Or.inr ⟨lf,
                Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inr hlf)), rfl⟩))
        · exact hzΛ (Or.inr hl)
      have ds := lcalc_mapLabel_inj (Equiv.swap v₀ z).injective d₂'
      have hfix := mapLabel_swap_of_notMem (u := v₀) (z := z) (R := R₂)
        (Γ := ⟨w, A⟩ ::ₘ Γ₀') (v := u)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr (by
          rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
        (fun h => hzOld (Or.inl (Or.inr (by
          rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hw₀v₀ hw₀z, hfix.1, hfix.2.1, hfix.2.2] at ds
      rw [Multiset.cons_swap] at ds
      rcases ih_h (by omega) d₁ ds with ⟨k, dk⟩
      rw [Multiset.add_cons, Multiset.add_cons] at dk
      rw [Multiset.add_cons]
      exact ⟨k + 1, .diaL hzΛ dk⟩
  | @diaR h₂' R₀ _ _ v₀ x C₀ d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    rcases ih_h (by omega) d₁ d₂' with ⟨k, dk⟩
    rw [Multiset.add_cons] at dk ⊢
    exact ⟨k + 1, .diaR dk⟩
  | @boxR h₂' _ _ _ v₀ x C₀ hfresh d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    have hfin : ((LabeledSequent.mk (R₁ + R₂) (Γ₁ + Γ₂) u (C₀.box x)).labels ∪ {w}).Finite :=
      (LabeledSequent.mk _ _ _ _).labels_finite.union (Set.finite_singleton w)
    rcases hfin.exists_notMem with ⟨z, hz⟩
    have hzΛ : z ∉ (LabeledSequent.mk (R₁ + R₂) (Γ₁ + Γ₂) u (C₀.box x)).labels :=
      fun h => hz (Or.inl h)
    have hzw : z ≠ w := fun h => hz (Or.inr h)
    have huv₀ : u ≠ v₀ := fun h => hfresh (Or.inr (by simp [h]))
    have huz : u ≠ z := fun h => hzΛ (Or.inr (by simp [h]))
    have hzOld : z ∉ (LabeledSequent.mk R₂ (⟨w, A⟩ ::ₘ Γ₂) u (C₀.box x)).labels := by
      rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
      · exact hzΛ (Or.inl (Or.inl (by
          rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_add.mpr (Or.inr hr), hrt⟩)))
      · rcases Multiset.mem_cons.mp hlf with rfl | hlf
        · exact hzw rfl
        · exact hzΛ (Or.inl (Or.inr ⟨lf, Multiset.mem_add.mpr (Or.inr hlf), rfl⟩))
      · exact hzΛ (Or.inr hl)
    have ds := lcalc_mapLabel_inj (Equiv.swap v₀ z).injective d₂'
    have hfix := mapLabel_swap_of_notMem (u := v₀) (z := z) (R := R₂)
      (Γ := ⟨w, A⟩ ::ₘ Γ₂) (v := u)
      (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
      (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hzOld (Or.inl (Or.inr h)))
      (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
    simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne huv₀ huz, hfix.1, hfix.2.1] at ds
    rcases ih_h (by omega) d₁ ds with ⟨k, dk⟩
    rw [Multiset.add_cons] at dk
    exact ⟨k + 1, .boxR hzΛ dk⟩
  | @boxL h₂' R₀ Γ₀ w₀ v₀ _ x C₀ _ d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, hΓ, rfl, rfl⟩
    rcases multiset_cons_eq_cons_cases hΓ with ⟨heq, rfl⟩ | ⟨Γ₀', rfl, rfl⟩
    · rcases LabeledFormula.mk.inj heq with ⟨rfl, hF⟩
      exact h_box hF rfl rfl d₂'
    · have d₂'' : LCalcDerivAt 𝒜 h₂'
          ⟨⟨w₀, x, v₀⟩ ::ₘ R₀, ⟨w, A⟩ ::ₘ ⟨w₀, C₀.box x⟩ ::ₘ ⟨v₀, C₀⟩ ::ₘ Γ₀', u, B⟩ :=
        multiset_cons3 ⟨w₀, C₀.box x⟩ ⟨v₀, C₀⟩ ⟨w, A⟩ Γ₀' ▸ d₂'
      rcases ih_h (by omega) d₁ d₂'' with ⟨k, dk⟩
      rw [Multiset.add_cons, Multiset.add_cons, Multiset.add_cons] at dk
      rw [Multiset.add_cons, Multiset.add_cons]
      exact ⟨k + 1, .boxL dk⟩
  | @ipaR h₂' _ R_s _ _ x w₀ v₀ _ _ hipa hchain hsub d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    rcases ih_h (by omega) d₁ d₂' with ⟨k, dk⟩
    rw [Multiset.add_cons] at dk
    have hsub' : ∀ r ∈ R_s, r ∈ R₁ + R₂ := fun r hr => Multiset.mem_add.mpr (Or.inr (hsub r hr))
    exact ⟨k + 1, .ipaR hipa hchain hsub' dk⟩
  | @convR h₂' R₀ _ w₀ v₀ _ x _ d₂' =>
    rcases LabeledSequent.mk.inj hΛ₂ with ⟨rfl, rfl, rfl, rfl⟩
    rcases ih_h (by omega) d₁ d₂' with ⟨k, dk⟩
    rw [Multiset.add_cons, Multiset.add_cons] at dk
    rw [Multiset.add_cons]
    exact ⟨k + 1, .convR dk⟩

/-! ### Principal Cut Reductions -/

private theorem cut_principal_or {L P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {A₁ A₂ B : Formula P α} {h₁ h₂ : ℕ}
    {R₁ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)} {w u : L}
    (ih_c : ∀ C : Formula P α, C.complexity < (A₁.or A₂).complexity →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDeriv 𝒜 ⟨Ra, Γa, wa, C⟩ →
        LCalcDeriv 𝒜 ⟨Rb, ⟨wa, C⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (d₁ : LCalcDerivAt 𝒜 h₁ ⟨R₁, Γ₁, w, A₁⟩ ∨ LCalcDerivAt 𝒜 h₁ ⟨R₁, Γ₁, w, A₂⟩)
    (d₂ : LCalcDerivAt 𝒜 h₂ ⟨R₂, ⟨w, A₁.or A₂⟩ ::ₘ Γ₂, u, B⟩) :
    LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u, B⟩ := by
  rcases lcalc_orL_hp_invert d₂ with ⟨⟨k₁, _, dk₁⟩, ⟨k₂, _, dk₂⟩⟩
  rcases d₁ with d₁ | d₁
  · exact ih_c A₁ (by simp; omega) ⟨h₁, d₁⟩ ⟨k₁, dk₁⟩
  · exact ih_c A₂ (by simp; omega) ⟨h₁, d₁⟩ ⟨k₂, dk₂⟩

private theorem cut_principal_and {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {A₁ A₂ B : Formula P α} {h₁a h₁b h₂ : ℕ}
    {R₁ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)} {w u : L}
    (ih_c : ∀ C : Formula P α, C.complexity < (A₁.and A₂).complexity →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDeriv 𝒜 ⟨Ra, Γa, wa, C⟩ →
        LCalcDeriv 𝒜 ⟨Rb, ⟨wa, C⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (d₁a : LCalcDerivAt 𝒜 h₁a ⟨R₁, Γ₁, w, A₁⟩)
    (d₁b : LCalcDerivAt 𝒜 h₁b ⟨R₁, Γ₁, w, A₂⟩)
    (d₂ : LCalcDerivAt 𝒜 h₂ ⟨R₂, ⟨w, A₁.and A₂⟩ ::ₘ Γ₂, u, B⟩) :
    LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u, B⟩ := by
  rcases lcalc_andL_hp_invert d₂ with ⟨k, _, dk⟩
  have hcut1 : LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + (⟨w, A₂⟩ ::ₘ Γ₂), u, B⟩ :=
    ih_c A₁ (by simp; omega) ⟨h₁a, d₁a⟩ ⟨k, dk⟩
  rw [Multiset.add_cons] at hcut1
  have hcut2 : LCalcDeriv 𝒜 ⟨R₁ + (R₁ + R₂), Γ₁ + (Γ₁ + Γ₂), u, B⟩ :=
    ih_c A₂ (by simp; omega) ⟨h₁b, d₁b⟩ hcut1
  have hcut3 : LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + (Γ₁ + Γ₂), u, B⟩ :=
    lcalc_ctrRel_add_admiss R₁ (by simpa [add_assoc] using hcut2)
  exact lcalc_ctrForm_add_admiss Γ₁ (by simpa [add_assoc] using hcut3)

private theorem cut_principal_imp {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {A₁ A₂ B : Formula P α} {h₁' h₂ h₂a h₂b : ℕ}
    {R₁ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)} {w u : L}
    (ih_c : ∀ C : Formula P α, C.complexity < (A₁.imp A₂).complexity →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDeriv 𝒜 ⟨Ra, Γa, wa, C⟩ →
        LCalcDeriv 𝒜 ⟨Rb, ⟨wa, C⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (ih_h : ∀ {k₁ k₂ : ℕ}, k₁ + k₂ < (h₁' + 1) + h₂ →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDerivAt 𝒜 k₁ ⟨Ra, Γa, wa, A₁.imp A₂⟩ →
        LCalcDerivAt 𝒜 k₂ ⟨Rb, ⟨wa, A₁.imp A₂⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (d₁' : LCalcDerivAt 𝒜 h₁' ⟨R₁, ⟨w, A₁⟩ ::ₘ Γ₁, w, A₂⟩)
    (d₂a : LCalcDerivAt 𝒜 h₂a ⟨R₂, ⟨w, A₁.imp A₂⟩ ::ₘ Γ₂, w, A₁⟩)
    (d₂b : LCalcDerivAt 𝒜 h₂b ⟨R₂, ⟨w, A₂⟩ ::ₘ Γ₂, u, B⟩)
    (hh : h₂ = max h₂a h₂b + 1) :
    LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u, B⟩ := by
  have hP1 : LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, w, A₁⟩ :=
    ih_h (by omega) (.impR d₁') d₂a
  have hP2 : LCalcDeriv 𝒜 ⟨R₁ + R₂, ⟨w, A₁⟩ ::ₘ (Γ₁ + Γ₂), u, B⟩ := by
    have h := ih_c A₂ (by simp; omega) ⟨h₁', d₁'⟩ ⟨h₂b, d₂b⟩
    rwa [Multiset.cons_add] at h
  have hP3 : LCalcDeriv 𝒜 ⟨(R₁ + R₂) + (R₁ + R₂), (Γ₁ + Γ₂) + (Γ₁ + Γ₂), u, B⟩ :=
    ih_c A₁ (by simp; omega) hP1 hP2
  have hP4 : LCalcDeriv 𝒜 ⟨(R₁ + R₂) + 0, (Γ₁ + Γ₂) + (Γ₁ + Γ₂), u, B⟩ :=
    lcalc_ctrRel_add_admiss (R₁ + R₂) (by simpa using hP3)
  simpa using lcalc_ctrForm_add_admiss (Γ₁ + Γ₂) (R := R₁ + R₂) (Γ₀ := 0) (by simpa using hP4)

private theorem cut_principal_dia {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {A₀ B : Formula P α} {h₁' h₂ : ℕ}
    {R₁₀ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)} {w v u : L}
    (ih_c : ∀ C : Formula P α, C.complexity < (A₀.dia x).complexity →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDeriv 𝒜 ⟨Ra, Γa, wa, C⟩ →
        LCalcDeriv 𝒜 ⟨Rb, ⟨wa, C⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (d₁' : LCalcDerivAt 𝒜 h₁' ⟨⟨w, x, v⟩ ::ₘ R₁₀, Γ₁, v, A₀⟩)
    (d₂ : LCalcDerivAt 𝒜 h₂ ⟨R₂, ⟨w, A₀.dia x⟩ ::ₘ Γ₂, u, B⟩) :
    LCalcDeriv 𝒜 ⟨(⟨w, x, v⟩ ::ₘ R₁₀) + R₂, Γ₁ + Γ₂, u, B⟩ := by
  classical
  have hfin : ((LabeledSequent.mk R₂ (⟨w, A₀.dia x⟩ ::ₘ Γ₂) u B).labels ∪ {v}).Finite :=
    (LabeledSequent.mk _ _ _ _).labels_finite.union (Set.finite_singleton v)
  rcases hfin.exists_notMem with ⟨z, hz⟩
  have hzOld : z ∉ (LabeledSequent.mk R₂ (⟨w, A₀.dia x⟩ ::ₘ Γ₂) u B).labels :=
    fun h => hz (Or.inl h)
  rcases lcalc_diaL_hp_invert hzOld d₂ with ⟨k, _, dk⟩
  rcases lcalc_subst_hp_admiss v z dk with ⟨m, _, dm⟩
  have hzR₂ : z ∉ labelsRel R₂ := fun h => hzOld (Or.inl (Or.inl h))
  have hzΓ₂ : z ∉ labelsCtx Γ₂ := fun h =>
    hzOld (Or.inl (Or.inr (by
      rcases h with ⟨a, ha, rfl⟩; exact ⟨a, Multiset.mem_cons_of_mem ha, rfl⟩)))
  have hzw : w ≠ z := fun h =>
    hzOld (Or.inl (Or.inr ⟨⟨w, A₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
  have hzu : u ≠ z := fun h => hzOld (Or.inr (by simp [h]))
  have hRfix : R₂.map (RelAtom.mapLabel (substLabel v z)) = R₂ :=
    rels_mapLabel_eq_self fun y hy => substLabel_ne_eq (fun h => hzR₂ (h ▸ hy))
  have hΓfix : Γ₂.map (LabeledFormula.mapLabel (substLabel v z)) = Γ₂ :=
    ctx_mapLabel_eq_self fun y hy => substLabel_ne_eq (fun h => hzΓ₂ (h ▸ hy))
  simp only [labeledSequent_subst_def, labeledSequent_mapLabel_def, Multiset.map_cons,
    relAtom_mapLabel_def, labeledFormula_mapLabel_def, substLabel_self_eq,
    substLabel_ne_eq hzw, substLabel_ne_eq hzu, hRfix, hΓfix] at dm
  rcases ih_c A₀ (by simp) ⟨h₁', d₁'⟩ ⟨m, dm⟩ with ⟨n, dn⟩
  rw [Multiset.cons_add, Multiset.add_cons] at dn
  rcases lcalc_ctrRel_hp_admiss dn with ⟨p, _, dp⟩
  rw [Multiset.cons_add]
  exact ⟨p, dp⟩

private theorem cut_principal_box {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {x : ModalChar α} {A₀ B : Formula P α} {h₁' h₂' : ℕ}
    {R₁ R₂₀ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)} {w v₀ v u : L}
    (ih_c : ∀ C : Formula P α, C.complexity < (A₀.box x).complexity →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDeriv 𝒜 ⟨Ra, Γa, wa, C⟩ →
        LCalcDeriv 𝒜 ⟨Rb, ⟨wa, C⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (ih_h : ∀ {k₁ k₂ : ℕ}, k₁ + k₂ < (h₁' + 1) + (h₂' + 1) →
      ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
        {wa ua : L} {Ba : Formula P α},
        LCalcDerivAt 𝒜 k₁ ⟨Ra, Γa, wa, A₀.box x⟩ →
        LCalcDerivAt 𝒜 k₂ ⟨Rb, ⟨wa, A₀.box x⟩ ::ₘ Γb, ua, Ba⟩ →
        LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩)
    (hfresh : v₀ ∉ (LabeledSequent.mk R₁ Γ₁ w (A₀.box x)).labels)
    (d₁' : LCalcDerivAt 𝒜 h₁' ⟨⟨w, x, v₀⟩ ::ₘ R₁, Γ₁, v₀, A₀⟩)
    (d₂' : LCalcDerivAt 𝒜 h₂'
      ⟨⟨w, x, v⟩ ::ₘ R₂₀, ⟨w, A₀.box x⟩ ::ₘ ⟨v, A₀⟩ ::ₘ Γ₂, u, B⟩) :
    LCalcDeriv 𝒜 ⟨R₁ + (⟨w, x, v⟩ ::ₘ R₂₀), Γ₁ + Γ₂, u, B⟩ := by
  classical
  have hP1 : LCalcDeriv 𝒜 ⟨R₁ + (⟨w, x, v⟩ ::ₘ R₂₀), ⟨v, A₀⟩ ::ₘ (Γ₁ + Γ₂), u, B⟩ := by
    have h := ih_h (by omega) (.boxR hfresh d₁') d₂'
    have heqΓ : Γ₁ + (⟨v, A₀⟩ ::ₘ Γ₂) = ⟨v, A₀⟩ ::ₘ (Γ₁ + Γ₂) := Multiset.add_cons _ _ _
    exact heqΓ ▸ h
  rcases lcalc_subst_hp_admiss v v₀ d₁' with ⟨k, _, dk⟩
  have hv₀R₁ : v₀ ∉ labelsRel R₁ := fun h => hfresh (Or.inl (Or.inl h))
  have hv₀Γ₁ : v₀ ∉ labelsCtx Γ₁ := fun h => hfresh (Or.inl (Or.inr h))
  have hwv₀ : w ≠ v₀ := fun h => hfresh (Or.inr (by simp [h]))
  have hRfix : R₁.map (RelAtom.mapLabel (substLabel v v₀)) = R₁ :=
    rels_mapLabel_eq_self fun y hy => substLabel_ne_eq (fun h => hv₀R₁ (h ▸ hy))
  have hΓfix : Γ₁.map (LabeledFormula.mapLabel (substLabel v v₀)) = Γ₁ :=
    ctx_mapLabel_eq_self fun y hy => substLabel_ne_eq (fun h => hv₀Γ₁ (h ▸ hy))
  simp only [labeledSequent_subst_def, labeledSequent_mapLabel_def, Multiset.map_cons,
    relAtom_mapLabel_def, substLabel_self_eq, substLabel_ne_eq hwv₀, hRfix, hΓfix] at dk
  have hP2 : LCalcDeriv 𝒜 ⟨(⟨w, x, v⟩ ::ₘ R₁) + (R₁ + (⟨w, x, v⟩ ::ₘ R₂₀)),
      Γ₁ + (Γ₁ + Γ₂), u, B⟩ := ih_c A₀ (by simp) ⟨k, dk⟩ hP1
  have hP3 : LCalcDeriv 𝒜 ⟨R₁ + R₁ + (⟨w, x, v⟩ ::ₘ ⟨w, x, v⟩ ::ₘ R₂₀),
      Γ₁ + Γ₁ + Γ₂, u, B⟩ := by
    have heqR : (⟨w, x, v⟩ ::ₘ R₁) + (R₁ + (⟨w, x, v⟩ ::ₘ R₂₀)) =
        R₁ + R₁ + (⟨w, x, v⟩ ::ₘ ⟨w, x, v⟩ ::ₘ R₂₀) := by
      simp [Multiset.cons_add, Multiset.add_cons, add_assoc]
    have heqΓ : Γ₁ + (Γ₁ + Γ₂) = Γ₁ + Γ₁ + Γ₂ := by rw [add_assoc]
    exact heqR ▸ heqΓ ▸ hP2
  rcases lcalc_ctrRel_add_admiss R₁ hP3 with ⟨m, dm⟩
  have dm' : LCalcDerivAt 𝒜 m ⟨⟨w, x, v⟩ ::ₘ ⟨w, x, v⟩ ::ₘ (R₁ + R₂₀), Γ₁ + Γ₁ + Γ₂, u, B⟩ := by
    have heqR : R₁ + (⟨w, x, v⟩ ::ₘ ⟨w, x, v⟩ ::ₘ R₂₀) =
        ⟨w, x, v⟩ ::ₘ ⟨w, x, v⟩ ::ₘ (R₁ + R₂₀) := by
      simp [Multiset.add_cons]
    exact heqR ▸ dm
  rcases lcalc_ctrRel_hp_admiss dm' with ⟨p, _, dp⟩
  have dp' : LCalcDeriv 𝒜 ⟨R₁ + (⟨w, x, v⟩ ::ₘ R₂₀), Γ₁ + Γ₁ + Γ₂, u, B⟩ :=
    ⟨p, by
      have heqR : ⟨w, x, v⟩ ::ₘ (R₁ + R₂₀) = R₁ + (⟨w, x, v⟩ ::ₘ R₂₀) := by
        simp [Multiset.add_cons]
      exact heqR ▸ dp⟩
  exact lcalc_ctrForm_add_admiss Γ₁ dp'

/-! ### Main Cut-Elimination Theorems -/

/-- Context-splitting admissibility of $(\mathrm{cut})$ in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_cut_admiss {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R₁ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)}
    {w u : L} {A B : Formula P α}
    (hd₁ : LCalcDeriv 𝒜 ⟨R₁, Γ₁, w, A⟩)
    (hd₂ : LCalcDeriv 𝒜 ⟨R₂, ⟨w, A⟩ ::ₘ Γ₂, u, B⟩) :
    LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u, B⟩ := by
  classical
  have main : ∀ (c : ℕ) (A : Formula P α), A.complexity = c →
      ∀ (s : ℕ) {h₁ h₂ : ℕ}, h₁ + h₂ = s →
        ∀ {R₁ R₂ : Multiset (RelAtom L α)} {Γ₁ Γ₂ : Multiset (LabeledFormula L P α)}
          {w u : L} {B : Formula P α},
          LCalcDerivAt 𝒜 h₁ ⟨R₁, Γ₁, w, A⟩ →
          LCalcDerivAt 𝒜 h₂ ⟨R₂, ⟨w, A⟩ ::ₘ Γ₂, u, B⟩ →
          LCalcDeriv 𝒜 ⟨R₁ + R₂, Γ₁ + Γ₂, u, B⟩ := by
    intro c
    induction c using Nat.strong_induction_on with
    | ind c ih_c_raw =>
      intro A hAc s
      have ih_c : ∀ C : Formula P α, C.complexity < A.complexity →
          ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
            {wa ua : L} {Ba : Formula P α},
            LCalcDeriv 𝒜 ⟨Ra, Γa, wa, C⟩ →
            LCalcDeriv 𝒜 ⟨Rb, ⟨wa, C⟩ ::ₘ Γb, ua, Ba⟩ →
            LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩ := by
        intro C hC Ra Rb Γa Γb wa ua Ba ⟨ha, da⟩ ⟨hb, db⟩
        exact ih_c_raw C.complexity (hAc ▸ hC) C rfl (ha + hb) rfl da db
      induction s using Nat.strong_induction_on with
      | ind s ih_s_raw =>
        intro h₁ h₂ hs R₁ R₂ Γ₁ Γ₂ w u B d₁ d₂
        have ih_h : ∀ {k₁ k₂ : ℕ}, k₁ + k₂ < h₁ + h₂ →
            ∀ {Ra Rb : Multiset (RelAtom L α)} {Γa Γb : Multiset (LabeledFormula L P α)}
              {wa ua : L} {Ba : Formula P α},
              LCalcDerivAt 𝒜 k₁ ⟨Ra, Γa, wa, A⟩ →
              LCalcDerivAt 𝒜 k₂ ⟨Rb, ⟨wa, A⟩ ::ₘ Γb, ua, Ba⟩ →
              LCalcDeriv 𝒜 ⟨Ra + Rb, Γa + Γb, ua, Ba⟩ := by
          intro k₁ k₂ hlt Ra Rb Γa Γb wa ua Ba da db
          exact ih_s_raw (k₁ + k₂) (hs ▸ hlt) rfl da db
        have hd₁_copy := d₁
        generalize hΛ₁ : (LabeledSequent.mk R₁ Γ₁ w A) = Λ₁ at d₁
        cases d₁ with
        | @id _ Γ₁₀ _ p =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          have hw := lcalc_wk_deriv (R' := R₁) (Γ' := Γ₁₀) ⟨h₂, d₂⟩
          have heqΓ : (⟨w, .atom p⟩ ::ₘ Γ₂) + Γ₁₀ = (⟨w, .atom p⟩ ::ₘ Γ₁₀) + Γ₂ := by
            simp [add_comm]
          exact heqΓ ▸ hw
        | botL _ _ _ _ _ =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          rw [Multiset.cons_add]; exact ⟨0, .botL _ _ _ _ _⟩
        | @serD h₁' _ _ w₀ v₀ _ x _ hser hfresh d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          have hfin : ((LabeledSequent.mk (R₁ + R₂) (Γ₁ + Γ₂) u B).labels ∪
              {w, w₀, v₀}).Finite :=
            (LabeledSequent.mk _ _ _ _).labels_finite.union
              (Set.finite_insert.mpr (Set.finite_insert.mpr (Set.finite_singleton v₀)))
          rcases hfin.exists_notMem with ⟨z, hz⟩
          have hzΛ : z ∉ (LabeledSequent.mk (R₁ + R₂) (Γ₁ + Γ₂) u B).labels :=
            fun h => hz (Or.inl h)
          have hzw : z ≠ w := fun h => hz (Or.inr (Or.inl h))
          have hzOld : z ∉ (LabeledSequent.mk R₁ Γ₁ w A).labels := by
            rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
            · exact hzΛ (Or.inl (Or.inl (by
                rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_add.mpr (Or.inl hr), hrt⟩)))
            · exact hzΛ (Or.inl (Or.inr ⟨lf, Multiset.mem_add.mpr (Or.inl hlf), rfl⟩))
            · exact hzw (Set.mem_singleton_iff.mp hl)
          have ds := lcalc_mapLabel_inj (Equiv.swap v₀ z).injective d₁'
          have hfix := mapLabel_swap_of_notMem (u := v₀) (z := z) (R := R₁) (Γ := Γ₁) (v := w)
            (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
            (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hzOld (Or.inl (Or.inr h)))
            (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
          simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
            Equiv.swap_apply_left, hfix.1, hfix.2.1, hfix.2.2] at ds
          rcases ih_h (by omega) ds d₂ with ⟨k, dk⟩
          rw [Multiset.cons_add] at dk
          exact ⟨k + 1, .serD hser hzΛ dk⟩
        | @orL h₁a h₁b _ _ _ _ _ _ _ d₁a d₁b =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih_h (by omega) d₁a d₂ with ⟨ka, dka⟩
          rcases ih_h (by omega) d₁b d₂ with ⟨kb, dkb⟩
          rw [Multiset.cons_add] at dka dkb ⊢
          exact ⟨max ka kb + 1, .orL dka dkb⟩
        | @andL h₁' _ _ _ _ _ _ _ d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih_h (by omega) d₁' d₂ with ⟨k, dk⟩
          rw [Multiset.cons_add, Multiset.cons_add] at dk
          rw [Multiset.cons_add]
          exact ⟨k + 1, .andL dk⟩
        | @impL h₁a h₁b _ Γ₁₀ w₀ _ C₁ C₂ _ d₁a d₁b =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih_h (by omega) d₁b d₂ with ⟨kb, dkb⟩
          rw [Multiset.cons_add] at dkb ⊢
          rcases lcalc_wk_deriv_comm (R' := R₂) (Γ' := Γ₂) ⟨h₁a, d₁a⟩ with ⟨ka, dka⟩
          have dka' : LCalcDerivAt 𝒜 ka ⟨R₁ + R₂, ⟨w₀, C₁.imp C₂⟩ ::ₘ (Γ₁₀ + Γ₂), w₀, C₁⟩ := by
            have heq : Γ₂ + (⟨w₀, C₁.imp C₂⟩ ::ₘ Γ₁₀) = ⟨w₀, C₁.imp C₂⟩ ::ₘ (Γ₁₀ + Γ₂) := by
              rw [Multiset.add_cons, add_comm]
            exact heq ▸ dka
          exact ⟨max ka kb + 1, .impL dka' dkb⟩
        | @diaL h₁' _ Γ₀ w₀ v₀ _ x C₀ _ hfresh d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          have hfin : ((LabeledSequent.mk (R₁ + R₂)
              (⟨w₀, C₀.dia x⟩ ::ₘ (Γ₀ + Γ₂)) u B).labels ∪ {w}).Finite :=
            (LabeledSequent.mk _ _ _ _).labels_finite.union (Set.finite_singleton w)
          rcases hfin.exists_notMem with ⟨z, hz⟩
          have hzΛ : z ∉ (LabeledSequent.mk (R₁ + R₂)
              (⟨w₀, C₀.dia x⟩ ::ₘ (Γ₀ + Γ₂)) u B).labels := fun h => hz (Or.inl h)
          have hzw : z ≠ w := fun h => hz (Or.inr h)
          have hw₀v₀ : w₀ ≠ v₀ := fun h =>
            hfresh (Or.inl (Or.inr ⟨⟨w₀, C₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
          have hw₀z : w₀ ≠ z := fun h =>
            hzΛ (Or.inl (Or.inr ⟨⟨w₀, C₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
          have hzOld : z ∉ (LabeledSequent.mk R₁ (⟨w₀, C₀.dia x⟩ ::ₘ Γ₀) w A).labels := by
            rintro ((hl | ⟨lf, hlf, rfl⟩) | hl)
            · exact hzΛ (Or.inl (Or.inl (by
                rcases hl with ⟨r, hr, hrt⟩; exact ⟨r, Multiset.mem_add.mpr (Or.inl hr), hrt⟩)))
            · rcases Multiset.mem_cons.mp hlf with rfl | hlf
              · exact hw₀z rfl
              · exact hzΛ (Or.inl (Or.inr ⟨lf,
                  Multiset.mem_cons_of_mem (Multiset.mem_add.mpr (Or.inl hlf)), rfl⟩))
            · exact hzw (Set.mem_singleton_iff.mp hl)
          have ds := lcalc_mapLabel_inj (Equiv.swap v₀ z).injective d₁'
          have hfix := mapLabel_swap_of_notMem (u := v₀) (z := z) (R := R₁) (Γ := Γ₀) (v := w)
            (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hzOld (Or.inl (Or.inl h)))
            (fun h => hfresh (Or.inl (Or.inr (by
              rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
            (fun h => hzOld (Or.inl (Or.inr (by
              rcases h with ⟨lf, hlf, rfl⟩; exact ⟨lf, Multiset.mem_cons_of_mem hlf, rfl⟩))))
            (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hzOld (Or.inr (by simp [h])))
          simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
            labeledFormula_mapLabel_def, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hw₀v₀ hw₀z, hfix.1, hfix.2.1, hfix.2.2] at ds
          rcases ih_h (by omega) ds d₂ with ⟨k, dk⟩
          rw [Multiset.cons_add, Multiset.cons_add] at dk
          rw [Multiset.cons_add]
          exact ⟨k + 1, .diaL hzΛ dk⟩
        | @boxL h₁' _ _ _ _ _ _ _ _ d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih_h (by omega) d₁' d₂ with ⟨k, dk⟩
          rw [Multiset.cons_add, Multiset.cons_add, Multiset.cons_add] at dk
          rw [Multiset.cons_add, Multiset.cons_add]
          exact ⟨k + 1, .boxL dk⟩
        | @ipaR h₁' _ R_s _ _ x w₀ v₀ _ _ hipa hchain hsub d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih_h (by omega) d₁' d₂ with ⟨k, dk⟩
          rw [Multiset.cons_add] at dk
          have hsub' : ∀ r ∈ R_s, r ∈ R₁ + R₂ :=
            fun r hr => Multiset.mem_add.mpr (Or.inl (hsub r hr))
          exact ⟨k + 1, .ipaR hipa hchain hsub' dk⟩
        | @convR h₁' _ _ _ _ _ _ _ d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          rcases ih_h (by omega) d₁' d₂ with ⟨k, dk⟩
          rw [Multiset.cons_add, Multiset.cons_add] at dk
          rw [Multiset.cons_add]
          exact ⟨k + 1, .convR dk⟩
        | @orR₁ h₁' _ _ _ A₁ A₂ d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          exact cut_principal_or ih_c (Or.inl d₁') d₂
        | @orR₂ h₁' _ _ _ A₁ A₂ d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          exact cut_principal_or ih_c (Or.inr d₁') d₂
        | @andR h₁a h₁b _ _ _ A₁ A₂ d₁a d₁b =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          exact cut_principal_and ih_c d₁a d₁b d₂
        | @diaR h₁' R₁₀ _ _ v x A₀ d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          exact cut_principal_dia ih_c d₁' d₂
        | @impR h₁' _ _ _ A₁ A₂ d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          exact cut_perm_right ih_h hd₁_copy d₂
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun hF hh d₂a d₂b => by cases hF; exact cut_principal_imp ih_c ih_h d₁' d₂a d₂b hh)
            (fun hF _ _ _ => by cases hF)
        | @boxR h₁' _ _ _ v₀ x A₀ hfresh d₁' =>
          rcases LabeledSequent.mk.inj hΛ₁ with ⟨rfl, rfl, rfl, rfl⟩
          exact cut_perm_right ih_h hd₁_copy d₂
            (fun _ _ h => by cases h) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
            (fun hF _ _ _ => by cases hF)
            (fun hF hh hR d₂' => by
              cases hF; subst hR; subst hh
              exact cut_principal_box ih_c ih_h hfresh d₁' d₂')
  rcases hd₁ with ⟨h₁, d₁⟩
  rcases hd₂ with ⟨h₂, d₂⟩
  exact main A.complexity A rfl (h₁ + h₂) rfl d₁ d₂

/-- Context-sharing admissibility of $(\mathrm{cut})$ in $\mathbf{L}_\Sigma(\mathcal{A})$. -/
theorem lcalc_cut_same {L P α : Type*} [Infinite L] {𝒜 : Set (AxiomSchema α)}
    {R : Multiset (RelAtom L α)} {Γ : Multiset (LabeledFormula L P α)}
    {w u : L} {A B : Formula P α}
    (hd₁ : LCalcDeriv 𝒜 ⟨R, Γ, w, A⟩)
    (hd₂ : LCalcDeriv 𝒜 ⟨R, ⟨w, A⟩ ::ₘ Γ, u, B⟩) :
    LCalcDeriv 𝒜 ⟨R, Γ, u, B⟩ := by
  have h1 : LCalcDeriv 𝒜 ⟨R + R + 0, Γ + Γ + 0, u, B⟩ := by
    simpa using lcalc_cut_admiss hd₁ hd₂
  have h2 : LCalcDeriv 𝒜 ⟨R + 0, Γ + Γ + 0, u, B⟩ := lcalc_ctrRel_add_admiss R h1
  simpa using lcalc_ctrForm_add_admiss Γ h2

end Papers.arxiv_2210_17139
