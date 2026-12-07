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

public import Papers.arxiv_2210_17139.DecidabilityBounded

import Mathlib.Logic.Equiv.Defs

/-!
# Appendix Lemma 1: Bounded Derivations for Simple Grammar Logics

This module formalizes Appendix Lemma 1 (`app-decid-proof.tex:20-60`) from Tim S. Lyon,
*"Nested Sequents for Intuitionistic Grammar Logics via Structural Refinement"*
(`arXiv:2210.17139v2`), showing that in a simple intuitionistic grammar logic every
pseudo-derivation of $\Lambda_0$ transforms into a bounded pseudo-derivation of $\Lambda_0$
satisfying the depth, subformula, and modal-depth invariants, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.appendix_lemma1_aux`: Core size-inductive step for Appendix Lemma 1.
* `Papers.arxiv_2210_17139.appendix_lemma1`: Appendix Lemma 1 (`app-decid-proof.tex:20-60`).
* `Papers.arxiv_2210_17139.exists_boundedDeriv_of_rcalcDeriv`: Every derivable sequent admits a
  bounded derivation relative to itself.

## Source correspondence

* Appendix Lemma 1 (`app-decid-proof.tex:20-60`) -> `appendix_lemma1_aux`, `appendix_lemma1`,
  `exists_boundedDeriv_of_rcalcDeriv`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

private theorem simple_propPath_boundedRestr {L P α : Type*} [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} (hS : IsSimpleGrammarLogic 𝒜)
    {Λ₀ : LabeledSequent L P α} (E : RelExt Λ₀) (d : ℕ)
    {x : ModalChar α} {w₁ u₁ : L}
    (hw₁ : w₁ ∈ E.labels) (hdepw : E.depth w₁ + 1 ≤ d)
    (hp : HasPropPath 𝒜 E.rels x w₁ u₁) :
    u₁ ∈ E.labels ∧ E.depth u₁ ≤ E.depth w₁ + 1 ∧
      HasPropPath 𝒜 (E.boundedRestr d).rels x w₁ u₁ := by
  rcases (hasPropPath_simple_iff hS).mp hp with ⟨rfl, hnil⟩ | ⟨y, hy, hfwd | hbwd⟩
  · exact ⟨hw₁, Nat.le_succ _, (hasPropPath_simple_iff hS).mpr (Or.inl ⟨rfl, hnil⟩)⟩
  · rcases E.edge_depth_dichotomy hfwd with ⟨_, _, ht₀, _, hdt⟩ | ⟨_, _, _, htE, hdt⟩
    · dsimp only at hdt
      have hmemB := E.mem_boundedRestr_rels_of_mem d hfwd (by dsimp only; omega)
        (by dsimp only; omega)
      exact ⟨E.base_labels_subset ht₀, by omega,
        (hasPropPath_simple_iff hS).mpr (Or.inr ⟨y, hy, Or.inl hmemB⟩)⟩
    · dsimp only at hdt
      have hmemB := E.mem_boundedRestr_rels_of_mem d hfwd (by dsimp only; omega)
        (by dsimp only; omega)
      exact ⟨htE, by omega, (hasPropPath_simple_iff hS).mpr (Or.inr ⟨y, hy, Or.inl hmemB⟩)⟩
  · rcases E.edge_depth_dichotomy hbwd with ⟨_, hs₀, _, hds, _⟩ | ⟨_, _, hsE, _, hdt⟩
    · dsimp only at hds
      have hmemB := E.mem_boundedRestr_rels_of_mem d hbwd (by dsimp only; omega)
        (by dsimp only; omega)
      exact ⟨E.base_labels_subset hs₀, by omega,
        (hasPropPath_simple_iff hS).mpr (Or.inr ⟨y, hy, Or.inr hmemB⟩)⟩
    · dsimp only at hdt
      have hmemB := E.mem_boundedRestr_rels_of_mem d hbwd (by dsimp only; omega)
        (by dsimp only; omega)
      exact ⟨hsE, by omega, (hasPropPath_simple_iff hS).mpr (Or.inr ⟨y, hy, Or.inr hmemB⟩)⟩

/-- Given a pseudo-derivation relative to a leaf class `Leaves` closed under label swapping and
dropping isolated relational atoms, every sequent `⟨E.rels, Γ, v₀, A⟩` satisfying the subformula and
modal-depth bounds relative to `E : RelExt Λ₀` admits a bounded pseudo-derivation of
`⟨(E.boundedRestr (md Λ₀)).rels, Γ, v₀, A⟩` whose leaves are bounded restrictions of leaves from
`Leaves` preserving the label-depth, subformula, and modal-depth invariants. -/
theorem appendix_lemma1_aux {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} (hS : IsSimpleGrammarLogic 𝒜)
    (Λ₀ : LabeledSequent L P α) (Leaves : LabeledSequent L P α → Prop)
    (hLswap : ∀ (a b : L) (Λ : LabeledSequent L P α), Leaves Λ →
      Leaves (Λ.mapLabel (Equiv.swap a b)))
    (hLdrop : ∀ R_b R Γ v₀ A, Leaves ⟨R_b + R, Γ, v₀, A⟩ → Leaves ⟨R, Γ, v₀, A⟩) :
    ∀ (n : ℕ) (E : RelExt Λ₀) (Γ : Multiset (LabeledFormula L P α))
      (v₀ : L) (A : Formula P α),
      (∀ lf ∈ (⟨v₀, A⟩ ::ₘ Γ),
        lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
        lf.form.modalDepth + E.depth lf.label ≤ modalDepthSeq Λ₀) →
      PseudoDeriv 𝒜 Leaves n ⟨E.rels, Γ, v₀, A⟩ →
      ∃ k ≤ n, BoundedPseudoDeriv 𝒜 Λ₀
        (fun Λ' => ∃ (E_i : RelExt Λ₀),
          Leaves ⟨E_i.rels, Λ'.ctx, Λ'.conclLabel, Λ'.conclForm⟩ ∧
          (E_i.boundedRestr (modalDepthSeq Λ₀)).rels = Λ'.rels ∧
          (∀ lf ∈ (⟨Λ'.conclLabel, Λ'.conclForm⟩ ::ₘ Λ'.ctx),
            lf.label ∈ E_i.labels ∧ E_i.depth lf.label ≤ modalDepthSeq Λ₀ ∧
            lf.form ∈ subformulaSetSeq Λ₀ ∧
            lf.form.modalDepth + E_i.depth lf.label ≤ modalDepthSeq Λ₀))
        k ⟨(E.boundedRestr (modalDepthSeq Λ₀)).rels, Γ, v₀, A⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E Γ v₀ A hbound hd
    let d := modalDepthSeq Λ₀
    let EB := E.boundedRestr d
    have hEB_bounded : IsBoundedSeq Λ₀ ⟨EB.rels, Γ, v₀, A⟩ := by
      refine ⟨EB, rfl, fun z => E.boundedRestr_depth_le d z, ?_, ?_⟩
      · rintro z ((hr | ⟨lf, hlf, rfl⟩) | hc)
        · rw [EB.labels_eq]; exact Or.inr hr
        · rcases hbound lf (Multiset.mem_cons_of_mem hlf) with ⟨hE, _, hmd⟩
          exact (E.mem_boundedRestr_labels_iff d lf.label).mpr ⟨hE, by omega⟩
        · rcases Set.mem_singleton_iff.mp hc with rfl
          rcases hbound ⟨z, A⟩ (Multiset.mem_cons_self _ _) with ⟨hE, _, hmd⟩
          dsimp only at hmd
          exact (E.mem_boundedRestr_labels_iff d z).mpr ⟨hE, by omega⟩
      · intro lf hlf
        rcases hbound lf hlf with ⟨hE, hsufo, hmd⟩
        have hmemEB : lf.label ∈ EB.labels :=
          (E.mem_boundedRestr_labels_iff d lf.label).mpr ⟨hE, by omega⟩
        exact ⟨hsufo, by rw [E.depth_boundedRestr_of_mem d hmemEB]; exact hmd⟩
    have hsufo_sub : ∀ {B C : Formula P α},
        C ∈ subformulaSetSeq Λ₀ → B ∈ C.subformulaList → B ∈ subformulaSetSeq Λ₀ := by
      intro B C hC hBC
      rcases hC with h₁ | ⟨lf, hlf, h₂⟩
      · exact Or.inl (Formula.subformulaList_trans hBC h₁)
      · exact Or.inr ⟨lf, hlf, Formula.subformulaList_trans hBC h₂⟩
    have hnotEB_of_notE : ∀ {z : L} {Γ' : Multiset (LabeledFormula L P α)} {v' : L}
        {A' : Formula P α},
        z ∉ E.labels → (∀ lf ∈ (⟨v', A'⟩ ::ₘ Γ'), lf.label ∈ E.labels) →
        z ∉ (LabeledSequent.mk EB.rels Γ' v' A').labels := by
      intro z Γ' v' A' hz hlbl
      rintro ((hr | ⟨lf, hlf, rfl⟩) | hc)
      · exact hz ((E.mem_boundedRestr_labels_iff d z).mp (by rw [EB.labels_eq]; exact Or.inr hr)).1
      · exact hz (hlbl lf (Multiset.mem_cons_of_mem hlf))
      · exact hz (Set.mem_singleton_iff.mp hc ▸ hlbl ⟨v', A'⟩ (Multiset.mem_cons_self _ _))
    generalize hΛ : (LabeledSequent.mk E.rels Γ v₀ A) = Λ at hd
    cases hd with
    | leaf hL =>
      cases hΛ
      refine ⟨0, Nat.zero_le _, .leaf hEB_bounded ⟨E, hL, rfl, fun lf hlf => ?_⟩⟩
      rcases hbound lf hlf with ⟨hE, hsufo, hmd⟩; exact ⟨hE, by omega, hsufo, hmd⟩
    | id _ _ _ _ => cases hΛ; exact ⟨0, Nat.zero_le _, .id _ _ _ _ hEB_bounded⟩
    | botL _ _ _ _ _ => cases hΛ; exact ⟨0, Nat.zero_le _, .botL _ _ _ _ _ hEB_bounded⟩
    | @serD n' _ _ w₁ u₁ _ x _ hser hfresh d' =>
      cases hΛ
      by_cases hwE : w₁ ∈ E.labels
      · rcases (E.labels_finite.union (Set.toFinite {w₁, u₁})).exists_notMem with ⟨u', hu'⟩
        have hu'E : u' ∉ E.labels := fun h => hu' (Or.inl h)
        have hu'Λ : u' ∉ (LabeledSequent.mk E.rels Γ v₀ A).labels := by
          rintro ((hr | ⟨lf, hlf, rfl⟩) | hc)
          · exact hu'E (by rw [E.labels_eq]; exact Or.inr hr)
          · exact hu'E (hbound lf (Multiset.mem_cons_of_mem hlf)).1
          · exact hu'E
              (Set.mem_singleton_iff.mp hc ▸ (hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)).1)
        have hswap := pseudoDeriv_mapLabel_inj (Equiv.swap u₁ u').injective
          (fun _ h => hLswap u₁ u' _ h) d'
        have hfix := mapLabel_swap_of_notMem (u := u₁) (z := u') (R := E.rels) (Γ := Γ) (v := v₀)
          (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hu'Λ (Or.inl (Or.inl h)))
          (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hu'Λ (Or.inl (Or.inr h)))
          (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hu'Λ (Or.inr (by simp [h])))
        simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
          Equiv.swap_apply_left, hfix.1, hfix.2.1, hfix.2.2] at hswap
        by_cases hw_eq : w₁ = u₁
        · subst hw_eq
          rw [Equiv.swap_apply_left] at hswap
          have hdrop := pseudoDeriv_drop_isolated hLdrop (R_bad := {⟨u', x, u'⟩}) (R := E.rels)
            (S := {u'}) (fun r hr => by
              rcases Multiset.mem_singleton.mp hr with rfl; exact ⟨rfl, rfl⟩)
            (fun r hr => ⟨
              fun h => hu'E (by
                rw [E.labels_eq]
                exact Or.inr ⟨r, hr, Or.inl (Set.mem_singleton_iff.mp h).symm⟩),
              fun h => hu'E (by
                rw [E.labels_eq]
                exact Or.inr ⟨r, hr, Or.inr (Set.mem_singleton_iff.mp h).symm⟩)⟩)
            (fun lf hlf h => hu'E (Set.mem_singleton_iff.mp h ▸
              (hbound lf (Multiset.mem_cons_of_mem hlf)).1))
            (fun h => hu'E (Set.mem_singleton_iff.mp h ▸
              (hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)).1))
            (by simpa using hswap)
          rcases hdrop with ⟨m, hm, dm⟩
          rcases ih m (Nat.lt_succ_of_le hm) E Γ v₀ A hbound dm with ⟨k, hk, dk⟩
          exact ⟨k, le_trans hk (Nat.le_succ_of_le hm), dk⟩
        · have hw_ne_u' : w₁ ≠ u' := fun h => hu'E (h ▸ hwE)
          rw [Equiv.swap_apply_of_ne_of_ne hw_eq hw_ne_u'] at hswap
          let E' : RelExt Λ₀ := E.snoc w₁ x u' hwE hu'E
          have hbound' : ∀ lf ∈ (⟨v₀, A⟩ ::ₘ Γ),
              lf.label ∈ E'.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
              lf.form.modalDepth + E'.depth lf.label ≤ d := by
            intro lf hlf
            rcases hbound lf hlf with ⟨hE, hsufo, hmd⟩
            have hne : lf.label ≠ u' := fun h => hu'E (h ▸ hE)
            refine ⟨Set.mem_insert_of_mem _ hE, hsufo, ?_⟩
            rw [E.depth_snoc_of_ne w₁ x u' hwE hu'E hne]; exact hmd
          rcases ih n' (Nat.lt_succ_self _) E' Γ v₀ A hbound' hswap with ⟨k, hk, dk⟩
          by_cases hdep : E.depth w₁ + 1 ≤ d
          · rw [E.boundedRestr_snoc_of_le d w₁ x u' hwE hu'E hdep] at dk
            exact ⟨k + 1, Nat.succ_le_succ hk,
              .serD hEB_bounded hser (hnotEB_of_notE hu'E (fun lf hlf => (hbound lf hlf).1)) dk⟩
          · rw [E.boundedRestr_snoc_of_gt d w₁ x u' hwE hu'E hdep] at dk
            exact ⟨k, le_trans hk (Nat.le_succ _), dk⟩
      · have hdrop := pseudoDeriv_drop_isolated hLdrop (R_bad := {⟨w₁, x, u₁⟩}) (R := E.rels)
          (S := {w₁, u₁}) (fun r hr => by
            rcases Multiset.mem_singleton.mp hr with rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩)
          (fun r hr => ⟨fun h => h.elim
              (fun h => hwE (by rw [E.labels_eq]; exact Or.inr ⟨r, hr, Or.inl h.symm⟩))
              (fun h => hfresh
                (Or.inl (Or.inl ⟨r, hr, Or.inl (Set.mem_singleton_iff.mp h).symm⟩))),
            fun h => h.elim
              (fun h => hwE (by rw [E.labels_eq]; exact Or.inr ⟨r, hr, Or.inr h.symm⟩))
              (fun h => hfresh
                (Or.inl (Or.inl ⟨r, hr, Or.inr (Set.mem_singleton_iff.mp h).symm⟩)))⟩)
          (fun lf hlf h => h.elim
            (fun h => hwE (h ▸ (hbound lf (Multiset.mem_cons_of_mem hlf)).1))
            (fun h => hfresh (Or.inl (Or.inr ⟨lf, hlf, (Set.mem_singleton_iff.mp h).symm⟩))))
          (fun h => h.elim
            (fun h => hwE (h ▸ (hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)).1))
            (fun h => hfresh (Or.inr (Set.mem_singleton_iff.mp h).symm)))
          (by simpa using d')
        rcases hdrop with ⟨m, hm, dm⟩
        rcases ih m (Nat.lt_succ_of_le hm) E Γ v₀ A hbound dm with ⟨k, hk, dk⟩
        exact ⟨k, le_trans hk (Nat.le_succ_of_le hm), dk⟩
    | @orL n₁ n₂ _ Γ₀ w₁ _ B₁ B₂ _ d₁ d₂ =>
      cases hΛ
      have hbw := hbound ⟨w₁, B₁.or B₂⟩ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hsub₁ : B₁ ∈ (B₁.or B₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hsub₂ : B₂ ∈ (B₁.or B₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmdw : max B₁.modalDepth B₂.modalDepth + E.depth w₁ ≤ d := hbw.2.2
      have hb₁ : ∀ lf ∈ (⟨v₀, A⟩ ::ₘ ⟨w₁, B₁⟩ ::ₘ Γ₀),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
          · exact ⟨hbw.1, hsufo_sub hbw.2.1 hsub₁, by dsimp only; omega⟩
          · exact hbound lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf''))
      have hb₂ : ∀ lf ∈ (⟨v₀, A⟩ ::ₘ ⟨w₁, B₂⟩ ::ₘ Γ₀),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
          · exact ⟨hbw.1, hsufo_sub hbw.2.1 hsub₂, by dsimp only; omega⟩
          · exact hbound lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf''))
      rcases ih n₁ (by omega) E _ v₀ A hb₁ d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) E _ v₀ A hb₂ d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .orL hEB_bounded dk₁ dk₂⟩
    | @orR₁ n' _ _ _ A₁ A₂ d' =>
      cases hΛ
      have hba := hbound ⟨v₀, A₁.or A₂⟩ (Multiset.mem_cons_self _ _)
      have hsub₁ : A₁ ∈ (A₁.or A₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmda : max A₁.modalDepth A₂.modalDepth + E.depth v₀ ≤ d := hba.2.2
      have hb' : ∀ lf ∈ (⟨v₀, A₁⟩ ::ₘ Γ),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact ⟨hba.1, hsufo_sub hba.2.1 hsub₁, by dsimp only; omega⟩
        · exact hbound lf (Multiset.mem_cons_of_mem hlf')
      rcases ih n' (Nat.lt_succ_self _) E Γ v₀ A₁ hb' d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₁ A₂ hEB_bounded dk⟩
    | @orR₂ n' _ _ _ A₁ A₂ d' =>
      cases hΛ
      have hba := hbound ⟨v₀, A₁.or A₂⟩ (Multiset.mem_cons_self _ _)
      have hsub₂ : A₂ ∈ (A₁.or A₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmda : max A₁.modalDepth A₂.modalDepth + E.depth v₀ ≤ d := hba.2.2
      have hb' : ∀ lf ∈ (⟨v₀, A₂⟩ ::ₘ Γ),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact ⟨hba.1, hsufo_sub hba.2.1 hsub₂, by dsimp only; omega⟩
        · exact hbound lf (Multiset.mem_cons_of_mem hlf')
      rcases ih n' (Nat.lt_succ_self _) E Γ v₀ A₂ hb' d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .orR₂ A₁ hEB_bounded dk⟩
    | @andL n' _ Γ₀ w₁ _ B₁ B₂ _ d' =>
      cases hΛ
      have hbw := hbound ⟨w₁, B₁.and B₂⟩ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hsub₁ : B₁ ∈ (B₁.and B₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hsub₂ : B₂ ∈ (B₁.and B₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmdw : max B₁.modalDepth B₂.modalDepth + E.depth w₁ ≤ d := hbw.2.2
      have hb' : ∀ lf ∈ (⟨v₀, A⟩ ::ₘ ⟨w₁, B₁⟩ ::ₘ ⟨w₁, B₂⟩ ::ₘ Γ₀),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
          · exact ⟨hbw.1, hsufo_sub hbw.2.1 hsub₁, by dsimp only; omega⟩
          · rcases Multiset.mem_cons.mp hlf'' with rfl | hlf'''
            · exact ⟨hbw.1, hsufo_sub hbw.2.1 hsub₂, by dsimp only; omega⟩
            · exact hbound lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf'''))
      rcases ih n' (Nat.lt_succ_self _) E _ v₀ A hb' d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .andL hEB_bounded dk⟩
    | @andR n₁ n₂ _ _ _ A₁ A₂ d₁ d₂ =>
      cases hΛ
      have hba := hbound ⟨v₀, A₁.and A₂⟩ (Multiset.mem_cons_self _ _)
      have hsub₁ : A₁ ∈ (A₁.and A₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hsub₂ : A₂ ∈ (A₁.and A₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmda : max A₁.modalDepth A₂.modalDepth + E.depth v₀ ≤ d := hba.2.2
      have hb₁ : ∀ lf ∈ (⟨v₀, A₁⟩ ::ₘ Γ),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact ⟨hba.1, hsufo_sub hba.2.1 hsub₁, by dsimp only; omega⟩
        · exact hbound lf (Multiset.mem_cons_of_mem hlf')
      have hb₂ : ∀ lf ∈ (⟨v₀, A₂⟩ ::ₘ Γ),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact ⟨hba.1, hsufo_sub hba.2.1 hsub₂, by dsimp only; omega⟩
        · exact hbound lf (Multiset.mem_cons_of_mem hlf')
      rcases ih n₁ (by omega) E Γ v₀ A₁ hb₁ d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) E Γ v₀ A₂ hb₂ d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .andR hEB_bounded dk₁ dk₂⟩
    | @impL n₁ n₂ _ Γ₀ w₁ _ B₁ B₂ _ d₁ d₂ =>
      cases hΛ
      have hbw := hbound ⟨w₁, B₁.imp B₂⟩ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hsub₁ : B₁ ∈ (B₁.imp B₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hsub₂ : B₂ ∈ (B₁.imp B₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmdw : max B₁.modalDepth B₂.modalDepth + E.depth w₁ ≤ d := hbw.2.2
      have hb₁ : ∀ lf ∈ (⟨w₁, B₁⟩ ::ₘ ⟨w₁, B₁.imp B₂⟩ ::ₘ Γ₀),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact ⟨hbw.1, hsufo_sub hbw.2.1 hsub₁, by dsimp only; omega⟩
        · exact hbound lf (Multiset.mem_cons_of_mem hlf')
      have hb₂ : ∀ lf ∈ (⟨v₀, A⟩ ::ₘ ⟨w₁, B₂⟩ ::ₘ Γ₀),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
          · exact ⟨hbw.1, hsufo_sub hbw.2.1 hsub₂, by dsimp only; omega⟩
          · exact hbound lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf''))
      rcases ih n₁ (by omega) E _ w₁ B₁ hb₁ d₁ with ⟨k₁, hk₁, dk₁⟩
      rcases ih n₂ (by omega) E _ v₀ A hb₂ d₂ with ⟨k₂, hk₂, dk₂⟩
      exact ⟨k₁ + k₂ + 1, by omega, .impL hEB_bounded dk₁ dk₂⟩
    | @impR n' _ _ _ A₁ A₂ d' =>
      cases hΛ
      have hba := hbound ⟨v₀, A₁.imp A₂⟩ (Multiset.mem_cons_self _ _)
      have hsub₁ : A₁ ∈ (A₁.imp A₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hsub₂ : A₂ ∈ (A₁.imp A₂).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmda : max A₁.modalDepth A₂.modalDepth + E.depth v₀ ≤ d := hba.2.2
      have hb' : ∀ lf ∈ (⟨v₀, A₂⟩ ::ₘ ⟨v₀, A₁⟩ ::ₘ Γ),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact ⟨hba.1, hsufo_sub hba.2.1 hsub₂, by dsimp only; omega⟩
        · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
          · exact ⟨hba.1, hsufo_sub hba.2.1 hsub₁, by dsimp only; omega⟩
          · exact hbound lf (Multiset.mem_cons_of_mem hlf'')
      rcases ih n' (Nat.lt_succ_self _) E _ v₀ A₂ hb' d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .impR hEB_bounded dk⟩
    | @diaL n' _ Γ₀ w₁ u₁ _ x B₀ _ hfresh d' =>
      cases hΛ
      have hbw := hbound ⟨w₁, B₀.dia x⟩ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      have hsub : B₀ ∈ (B₀.dia x).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmdw : B₀.modalDepth + 1 + E.depth w₁ ≤ d := hbw.2.2
      rcases (E.labels_finite.union (Set.toFinite {w₁, u₁})).exists_notMem with ⟨u', hu'⟩
      have hu'E : u' ∉ E.labels := fun h => hu' (Or.inl h)
      have hu'Λ : u' ∉ (LabeledSequent.mk E.rels (⟨w₁, B₀.dia x⟩ ::ₘ Γ₀) v₀ A).labels := by
        rintro ((hr | ⟨lf, hlf, rfl⟩) | hc)
        · exact hu'E (by rw [E.labels_eq]; exact Or.inr hr)
        · exact hu'E (hbound lf (Multiset.mem_cons_of_mem hlf)).1
        · exact hu'E (Set.mem_singleton_iff.mp hc ▸ (hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)).1)
      have hwu₁ : w₁ ≠ u₁ := fun h =>
        hfresh (Or.inl (Or.inr ⟨⟨w₁, B₀.dia x⟩, Multiset.mem_cons_self _ _, h.symm⟩))
      have hwu' : w₁ ≠ u' := fun h => hu'E (h ▸ hbw.1)
      have hswap := pseudoDeriv_mapLabel_inj (Equiv.swap u₁ u').injective
        (fun _ h => hLswap u₁ u' _ h) d'
      have hfix := mapLabel_swap_of_notMem (u := u₁) (z := u') (R := E.rels) (Γ := Γ₀) (v := v₀)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hu'Λ (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr (by simp [h]))))
        (fun h => hu'Λ (Or.inl (Or.inr (by simp [h]))))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hu'Λ (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        labeledFormula_mapLabel_def, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne hwu₁ hwu', hfix.1, hfix.2.1, hfix.2.2] at hswap
      let E' : RelExt Λ₀ := E.snoc w₁ x u' hbw.1 hu'E
      have hb' : ∀ lf ∈ (⟨v₀, A⟩ ::ₘ ⟨u', B₀⟩ ::ₘ Γ₀),
          lf.label ∈ E'.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E'.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · rcases hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _) with ⟨hE, hsufo, hmd⟩
          have hne : v₀ ≠ u' := fun h => hu'E (h ▸ hE)
          exact ⟨Set.mem_insert_of_mem _ hE, hsufo, by
            rw [E.depth_snoc_of_ne w₁ x u' hbw.1 hu'E hne]; exact hmd⟩
        · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
          · refine ⟨Set.mem_insert u' _, hsufo_sub hbw.2.1 hsub, ?_⟩
            dsimp only; rw [E.depth_snoc_self w₁ x u' hbw.1 hu'E]; omega
          · rcases hbound lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf'')) with
              ⟨hE, hsufo, hmd⟩
            have hne : lf.label ≠ u' := fun h => hu'E (h ▸ hE)
            exact ⟨Set.mem_insert_of_mem _ hE, hsufo, by
              rw [E.depth_snoc_of_ne w₁ x u' hbw.1 hu'E hne]; exact hmd⟩
      rcases ih n' (Nat.lt_succ_self _) E' (⟨u', B₀⟩ ::ₘ Γ₀) v₀ A hb' hswap with ⟨k, hk, dk⟩
      rw [E.boundedRestr_snoc_of_le d w₁ x u' hbw.1 hu'E (by omega)] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk,
        .diaL hEB_bounded (hnotEB_of_notE hu'E (fun lf hlf => (hbound lf hlf).1)) dk⟩
    | @boxR n' _ _ _ u₁ x B₀ hfresh d' =>
      cases hΛ
      have hba := hbound ⟨v₀, B₀.box x⟩ (Multiset.mem_cons_self _ _)
      have hsub : B₀ ∈ (B₀.box x).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      have hmda : B₀.modalDepth + 1 + E.depth v₀ ≤ d := hba.2.2
      rcases (E.labels_finite.union (Set.toFinite {v₀, u₁})).exists_notMem with ⟨u', hu'⟩
      have hu'E : u' ∉ E.labels := fun h => hu' (Or.inl h)
      have hu'Λ : u' ∉ (LabeledSequent.mk E.rels Γ v₀ (B₀.box x)).labels := by
        rintro ((hr | ⟨lf, hlf, rfl⟩) | hc)
        · exact hu'E (by rw [E.labels_eq]; exact Or.inr hr)
        · exact hu'E (hbound lf (Multiset.mem_cons_of_mem hlf)).1
        · exact hu'E (Set.mem_singleton_iff.mp hc ▸ hba.1)
      have hvu₁ : v₀ ≠ u₁ := fun h => hfresh (Or.inr (by simp [h]))
      have hvu' : v₀ ≠ u' := fun h => hu'E (h ▸ hba.1)
      have hswap := pseudoDeriv_mapLabel_inj (Equiv.swap u₁ u').injective
        (fun _ h => hLswap u₁ u' _ h) d'
      have hfix := mapLabel_swap_of_notMem (u := u₁) (z := u') (R := E.rels) (Γ := Γ) (v := v₀)
        (fun h => hfresh (Or.inl (Or.inl h))) (fun h => hu'Λ (Or.inl (Or.inl h)))
        (fun h => hfresh (Or.inl (Or.inr h))) (fun h => hu'Λ (Or.inl (Or.inr h)))
        (fun h => hfresh (Or.inr (by simp [h]))) (fun h => hu'Λ (Or.inr (by simp [h])))
      simp only [labeledSequent_mapLabel_def, Multiset.map_cons, relAtom_mapLabel_def,
        Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hvu₁ hvu', hfix.1, hfix.2.1] at hswap
      let E' : RelExt Λ₀ := E.snoc v₀ x u' hba.1 hu'E
      have hb' : ∀ lf ∈ (⟨u', B₀⟩ ::ₘ Γ),
          lf.label ∈ E'.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E'.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · refine ⟨Set.mem_insert u' _, hsufo_sub hba.2.1 hsub, ?_⟩
          dsimp only; rw [E.depth_snoc_self v₀ x u' hba.1 hu'E]; omega
        · rcases hbound lf (Multiset.mem_cons_of_mem hlf') with ⟨hE, hsufo, hmd⟩
          have hne : lf.label ≠ u' := fun h => hu'E (h ▸ hE)
          exact ⟨Set.mem_insert_of_mem _ hE, hsufo, by
            rw [E.depth_snoc_of_ne v₀ x u' hba.1 hu'E hne]; exact hmd⟩
      rcases ih n' (Nat.lt_succ_self _) E' Γ u' B₀ hb' hswap with ⟨k, hk, dk⟩
      rw [E.boundedRestr_snoc_of_le d v₀ x u' hba.1 hu'E (by omega)] at dk
      exact ⟨k + 1, Nat.succ_le_succ hk,
        .boxR hEB_bounded (hnotEB_of_notE hu'E (fun lf hlf => (hbound lf hlf).1)) dk⟩
    | @propDia n' _ _ _ u₁ x B₀ hp d' =>
      cases hΛ
      have hba := hbound ⟨v₀, B₀.dia x⟩ (Multiset.mem_cons_self _ _)
      simp only [Formula.modalDepth_dia] at hba
      have hsub : B₀ ∈ (B₀.dia x).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      rcases simple_propPath_boundedRestr hS E d hba.1 (by omega) hp with ⟨huE, hdepu, hpB⟩
      have hb' : ∀ lf ∈ (⟨u₁, B₀⟩ ::ₘ Γ),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact ⟨huE, hsufo_sub hba.2.1 hsub, by dsimp only; omega⟩
        · exact hbound lf (Multiset.mem_cons_of_mem hlf')
      rcases ih n' (Nat.lt_succ_self _) E Γ u₁ B₀ hb' d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propDia hEB_bounded hpB dk⟩
    | @propBox n' _ Γ₀ w₁ u₁ _ x B₀ _ hp d' =>
      cases hΛ
      have hbw := hbound ⟨w₁, B₀.box x⟩ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
      simp only [Formula.modalDepth_box] at hbw
      have hsub : B₀ ∈ (B₀.box x).subformulaList := by
        simp [Formula.self_mem_subformulaList]
      rcases simple_propPath_boundedRestr hS E d hbw.1 (by omega) hp with ⟨huE, hdepu, hpB⟩
      have hb' : ∀ lf ∈ (⟨v₀, A⟩ ::ₘ ⟨w₁, B₀.box x⟩ ::ₘ ⟨u₁, B₀⟩ ::ₘ Γ₀),
          lf.label ∈ E.labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E.depth lf.label ≤ d := fun lf hlf => by
        rcases Multiset.mem_cons.mp hlf with rfl | hlf'
        · exact hbound ⟨v₀, A⟩ (Multiset.mem_cons_self _ _)
        · rcases Multiset.mem_cons.mp hlf' with rfl | hlf''
          · exact hbound ⟨w₁, B₀.box x⟩ (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
          · rcases Multiset.mem_cons.mp hlf'' with rfl | hlf'''
            · exact ⟨huE, hsufo_sub hbw.2.1 hsub, by dsimp only; omega⟩
            · exact hbound lf (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hlf'''))
      rcases ih n' (Nat.lt_succ_self _) E _ v₀ A hb' d' with ⟨k, hk, dk⟩
      exact ⟨k + 1, Nat.succ_le_succ hk, .propBox hEB_bounded hpB dk⟩

/-- In a simple intuitionistic grammar logic, every pseudo-derivation of a labeled sequent
$\Lambda_0$ from a swap- and isolated-atom-invariant leaf class `Leaves` yields a bounded
pseudo-derivation of $\Lambda_0$ whose leaves are bounded restrictions of leaves from `Leaves`
satisfying the label-depth, subformula, and modal-depth bounds. -/
theorem appendix_lemma1 {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} (hS : IsSimpleGrammarLogic 𝒜)
    (Λ₀ : LabeledSequent L P α) (Leaves : LabeledSequent L P α → Prop)
    (hLswap : ∀ (a b : L) (Λ : LabeledSequent L P α), Leaves Λ →
      Leaves (Λ.mapLabel (Equiv.swap a b)))
    (hLdrop : ∀ R_b R Γ v₀ A, Leaves ⟨R_b + R, Γ, v₀, A⟩ → Leaves ⟨R, Γ, v₀, A⟩)
    {n : ℕ} (hd : PseudoDeriv 𝒜 Leaves n Λ₀) :
    ∃ k ≤ n, BoundedPseudoDeriv 𝒜 Λ₀
      (fun Λ' => ∃ (E_i : RelExt Λ₀),
        Leaves ⟨E_i.rels, Λ'.ctx, Λ'.conclLabel, Λ'.conclForm⟩ ∧
        (E_i.boundedRestr (modalDepthSeq Λ₀)).rels = Λ'.rels ∧
        (∀ lf ∈ (⟨Λ'.conclLabel, Λ'.conclForm⟩ ::ₘ Λ'.ctx),
          lf.label ∈ E_i.labels ∧ E_i.depth lf.label ≤ modalDepthSeq Λ₀ ∧
          lf.form ∈ subformulaSetSeq Λ₀ ∧
          lf.form.modalDepth + E_i.depth lf.label ≤ modalDepthSeq Λ₀))
      k Λ₀ := by
  have hbound₀ : ∀ lf ∈ (⟨Λ₀.conclLabel, Λ₀.conclForm⟩ ::ₘ Λ₀.ctx),
      lf.label ∈ (RelExt.base Λ₀).labels ∧ lf.form ∈ subformulaSetSeq Λ₀ ∧
      lf.form.modalDepth + (RelExt.base Λ₀).depth lf.label ≤ modalDepthSeq Λ₀ := by
    intro lf hlf
    simp only [RelExt.base_labels, RelExt.base_depth, add_zero]
    rcases Multiset.mem_cons.mp hlf with rfl | hmem
    · exact ⟨Or.inr rfl, Or.inl Λ₀.conclForm.self_mem_subformulaList, le_max_left _ _⟩
    · exact ⟨Or.inl (Or.inr ⟨lf, hmem, rfl⟩),
        Or.inr ⟨lf, hmem, lf.form.self_mem_subformulaList⟩,
        le_trans (le_modalDepthCtx_of_mem hmem) (le_max_right _ _)⟩
  have hbase_eq :
      LabeledSequent.mk ((RelExt.base Λ₀).boundedRestr (modalDepthSeq Λ₀)).rels
        Λ₀.ctx Λ₀.conclLabel Λ₀.conclForm = Λ₀ := by
    cases Λ₀; rfl
  rw [← hbase_eq]
  exact appendix_lemma1_aux hS Λ₀ Leaves hLswap hLdrop n (RelExt.base Λ₀) Λ₀.ctx
    Λ₀.conclLabel Λ₀.conclForm hbound₀ hd

/-- In a simple intuitionistic grammar logic, every derivable labeled sequent $\Lambda_0$ admits a
bounded derivation relative to $\Lambda_0$. -/
theorem exists_boundedDeriv_of_rcalcDeriv {L P α : Type*} [Infinite L] [DecidableEq L]
    {𝒜 : Set (AxiomSchema α)} (hS : IsSimpleGrammarLogic 𝒜)
    {Λ₀ : LabeledSequent L P α} (hd : RCalcDeriv 𝒜 Λ₀) :
    ∃ n, BoundedDerivAt 𝒜 Λ₀ n Λ₀ := by
  rcases pseudoDeriv_of_rcalcDeriv hd with ⟨n, dn⟩
  rcases appendix_lemma1 hS Λ₀ (fun _ => False) (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) dn with
    ⟨k, _, dk⟩
  have hclean : ∀ {m : ℕ} {Λ' : LabeledSequent L P α},
      BoundedPseudoDeriv 𝒜 Λ₀
        (fun Λ₁ => ∃ (E_i : RelExt Λ₀), False ∧
          (E_i.boundedRestr (modalDepthSeq Λ₀)).rels = Λ₁.rels ∧
          (∀ lf ∈ (⟨Λ₁.conclLabel, Λ₁.conclForm⟩ ::ₘ Λ₁.ctx),
            lf.label ∈ E_i.labels ∧ E_i.depth lf.label ≤ modalDepthSeq Λ₀ ∧
            lf.form ∈ subformulaSetSeq Λ₀ ∧
            lf.form.modalDepth + E_i.depth lf.label ≤ modalDepthSeq Λ₀))
        m Λ' → BoundedDerivAt 𝒜 Λ₀ m Λ' := by
    intro m Λ' d
    induction d with
    | leaf _ h => exact False.elim h.choose_spec.1
    | id R Γ w₀ p hb => exact .id R Γ w₀ p hb
    | botL R Γ w₀ u₀ A hb => exact .botL R Γ w₀ u₀ A hb
    | serD hb hser hfresh _ ih => exact .serD hb hser hfresh ih
    | orL hb _ _ ih₁ ih₂ => exact .orL hb ih₁ ih₂
    | orR₁ A₂ hb _ ih => exact .orR₁ A₂ hb ih
    | orR₂ A₁ hb _ ih => exact .orR₂ A₁ hb ih
    | andL hb _ ih => exact .andL hb ih
    | andR hb _ _ ih₁ ih₂ => exact .andR hb ih₁ ih₂
    | impL hb _ _ ih₁ ih₂ => exact .impL hb ih₁ ih₂
    | impR hb _ ih => exact .impR hb ih
    | diaL hb hfresh _ ih => exact .diaL hb hfresh ih
    | boxR hb hfresh _ ih => exact .boxR hb hfresh ih
    | propDia hb hpath _ ih => exact .propDia hb hpath ih
    | propBox hb hpath _ ih => exact .propBox hb hpath ih
  exact ⟨k, hclean dk⟩

end Papers.arxiv_2210_17139
