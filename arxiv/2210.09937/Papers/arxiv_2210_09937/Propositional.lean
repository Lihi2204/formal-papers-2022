module

/- Source paper attribution (adapted work):
   Adapted from: Tiziano Dalmonte, "Wijesekera-style constructive modal logics",
   arXiv:2210.09937 (2022-10-18, version suffix unspecified in source metadata),
   https://arxiv.org/abs/2210.09937. Copyright (c) 2022 Tiziano Dalmonte,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided
   without warranties. Modifications: AI-generated Lean 4 formalization adapted
   from the preprint; no endorsement by the original author is implied.
-/

public import Papers.arxiv_2210_09937.Syntax

import Mathlib.Data.List.Perm.Basic

/-!
# Intuitionistic and Classical Propositional Calculi Over Modal Syntax

Shared intuitionistic (`IPLProves`) and classical (`CPLProves`) propositional Hilbert deduction
calculi over the bimodal language `Form Atm` (`Papers.arxiv-2210.09937.Syntax`), including the
deduction theorem, propositional connective laws, double-negation elimination in `CPL`, and
provable equivalences for finite list/multiset conjunctions, disjunctions, and sequent formulas.

## Main declarations

- `Papers.arxiv_2210_09937.IPLProves`, `Papers.arxiv_2210_09937.IPLProves.deduction`:
  intuitionistic propositional Hilbert provability from a set of assumptions and its deduction
  theorem.
- `Papers.arxiv_2210_09937.IPLProves.conjMultiset_cons`,
  `Papers.arxiv_2210_09937.IPLProves.conjMultiset_add`,
  `Papers.arxiv_2210_09937.IPLProves.disjMultiset_cons`,
  `Papers.arxiv_2210_09937.IPLProves.disjMultiset_add`,
  `Papers.arxiv_2210_09937.IPLProves.seqFormula_biimp_conjMultiset_imp`,
  `Papers.arxiv_2210_09937.IPLProves.cSeqFormula_biimp_conjMultiset_imp`: permutation-invariant
  multiset conjunction/disjunction equivalences and sequent-formula bridges.
- `Papers.arxiv_2210_09937.emSet`, `Papers.arxiv_2210_09937.CPLProves`,
  `Papers.arxiv_2210_09937.CPLProves.dne`: classical propositional Hilbert calculus formed by
  adjoining excluded middle `A ∨ ¬A`.

## Source correspondence

- Propositional bases `IPL` and `CPL` and sequent-formula connectives (Sec. 2, Sec. 3.1):
  `Papers.arxiv_2210_09937.IPLProves`, `Papers.arxiv_2210_09937.CPLProves`,
  `Papers.arxiv_2210_09937.IPLProves.seqFormula_biimp_conjMultiset_imp`,
  `Papers.arxiv_2210_09937.IPLProves.cSeqFormula_biimp_conjMultiset_imp`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2210_09937

/-! ### Intuitionistic Propositional Hilbert Calculus -/

/-- Intuitionistic propositional Hilbert derivability `Γ ⊢_IPL A` over `Form Atm`. -/
inductive IPLProves {Atm : Type u} (Γ : Set (Form Atm)) : Form Atm → Prop where
  | hyp {A : Form Atm} : A ∈ Γ → IPLProves Γ A
  | mp {A B : Form Atm} : IPLProves Γ (A.imp B) → IPLProves Γ A → IPLProves Γ B
  | axI1 (A B : Form Atm) : IPLProves Γ (A.imp (B.imp A))
  | axI2 (A B C : Form Atm) : IPLProves Γ ((A.imp (B.imp C)).imp ((A.imp B).imp (A.imp C)))
  | axC1 (A B : Form Atm) : IPLProves Γ ((A.and B).imp A)
  | axC2 (A B : Form Atm) : IPLProves Γ ((A.and B).imp B)
  | axC3 (A B : Form Atm) : IPLProves Γ (A.imp (B.imp (A.and B)))
  | axD1 (A B : Form Atm) : IPLProves Γ (A.imp (A.or B))
  | axD2 (A B : Form Atm) : IPLProves Γ (B.imp (A.or B))
  | axD3 (A B C : Form Atm) : IPLProves Γ ((A.imp C).imp ((B.imp C).imp ((A.or B).imp C)))
  | axEFQ (A : Form Atm) : IPLProves Γ (Form.bot.imp A)

namespace IPLProves

section Core

variable {Atm : Type u} {Γ Δ : Set (Form Atm)} {A B C D : Form Atm}

/-- Cut / transitivity of intuitionistic propositional derivability. -/
theorem of_forall (hΔ : IPLProves Δ A) (hΓ : ∀ B ∈ Δ, IPLProves Γ B) : IPLProves Γ A := by
  induction hΔ with
  | hyp hmem => exact hΓ _ hmem
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | axI1 a b => exact .axI1 a b
  | axI2 a b c => exact .axI2 a b c
  | axC1 a b => exact .axC1 a b
  | axC2 a b => exact .axC2 a b
  | axC3 a b => exact .axC3 a b
  | axD1 a b => exact .axD1 a b
  | axD2 a b => exact .axD2 a b
  | axD3 a b c => exact .axD3 a b c
  | axEFQ a => exact .axEFQ a

/-- Monotonicity of `IPLProves` under assumption inclusion. -/
theorem mono (hsub : Γ ⊆ Δ) (h : IPLProves Γ A) : IPLProves Δ A :=
  h.of_forall fun _ hm ↦ .hyp (hsub hm)

/-- Reflexivity of implication `Γ ⊢_IPL A → A`. -/
theorem imp_refl (A : Form Atm) : IPLProves Γ (A.imp A) :=
  .mp (.mp (.axI2 A (A.imp A) A) (.axI1 A (A.imp A))) (.axI1 A A)

/-- Intuitionistic deduction theorem: `insert A Γ ⊢_IPL B ↔ Γ ⊢_IPL A → B`. -/
theorem deduction : IPLProves (insert A Γ) B ↔ IPLProves Γ (A.imp B) := by
  refine ⟨fun h ↦ ?_, fun h ↦ .mp (h.mono (Set.subset_insert A Γ)) (.hyp (Set.mem_insert A Γ))⟩
  induction h with
  | hyp hmem =>
    rcases Set.mem_insert_iff.mp hmem with rfl | hΓ
    · exact imp_refl _
    · exact .mp (.axI1 _ A) (.hyp hΓ)
  | mp _ _ ih₁ ih₂ => exact .mp (.mp (.axI2 A _ _) ih₁) ih₂
  | axI1 a b => exact .mp (.axI1 _ A) (.axI1 a b)
  | axI2 a b c => exact .mp (.axI1 _ A) (.axI2 a b c)
  | axC1 a b => exact .mp (.axI1 _ A) (.axC1 a b)
  | axC2 a b => exact .mp (.axI1 _ A) (.axC2 a b)
  | axC3 a b => exact .mp (.axI1 _ A) (.axC3 a b)
  | axD1 a b => exact .mp (.axI1 _ A) (.axD1 a b)
  | axD2 a b => exact .mp (.axI1 _ A) (.axD2 a b)
  | axD3 a b c => exact .mp (.axI1 _ A) (.axD3 a b c)
  | axEFQ a => exact .mp (.axI1 _ A) (.axEFQ a)

/-- Implication transitivity in `IPLProves`. -/
theorem imp_trans (h₁ : IPLProves Γ (A.imp B)) (h₂ : IPLProves Γ (B.imp C)) :
    IPLProves Γ (A.imp C) :=
  deduction.mp (.mp (h₂.mono (Set.subset_insert A Γ))
    (.mp (h₁.mono (Set.subset_insert A Γ)) (.hyp (Set.mem_insert A Γ))))

/-- Verum `⊤` is provable in `IPLProves`. -/
theorem top : IPLProves Γ (Form.top : Form Atm) :=
  imp_refl Form.bot

/-- Ex falso rule from `Γ ⊢_IPL ⊥`. -/
theorem ex_falso (h : IPLProves Γ .bot) (A : Form Atm) : IPLProves Γ A :=
  .mp (.axEFQ A) h

/-- Conjunction introduction. -/
theorem and_intro (h₁ : IPLProves Γ A) (h₂ : IPLProves Γ B) : IPLProves Γ (A.and B) :=
  .mp (.mp (.axC3 A B) h₁) h₂

/-- Conjunction left elimination. -/
theorem and_elim_left (h : IPLProves Γ (A.and B)) : IPLProves Γ A := .mp (.axC1 A B) h

/-- Conjunction right elimination. -/
theorem and_elim_right (h : IPLProves Γ (A.and B)) : IPLProves Γ B := .mp (.axC2 A B) h

/-- Disjunction elimination. -/
theorem or_elim (h₁ : IPLProves Γ (A.imp C)) (h₂ : IPLProves Γ (B.imp C))
    (h₃ : IPLProves Γ (A.or B)) : IPLProves Γ C :=
  .mp (.mp (.mp (.axD3 A B C) h₁) h₂) h₃

/-- Bi-implication introduction. -/
theorem biimp_intro (h₁ : IPLProves Γ (A.imp B)) (h₂ : IPLProves Γ (B.imp A)) :
    IPLProves Γ (A.biimp B) :=
  and_intro h₁ h₂

/-- Bi-implication forward extraction. -/
theorem biimp_elim_left (h : IPLProves Γ (A.biimp B)) : IPLProves Γ (A.imp B) :=
  and_elim_left h

/-- Bi-implication backward extraction. -/
theorem biimp_elim_right (h : IPLProves Γ (A.biimp B)) : IPLProves Γ (B.imp A) :=
  and_elim_right h

/-- Symmetry of bi-implication. -/
theorem biimp_symm (h : IPLProves Γ (A.biimp B)) : IPLProves Γ (B.biimp A) :=
  biimp_intro (biimp_elim_right h) (biimp_elim_left h)

/-- Transitivity of bi-implication. -/
theorem biimp_trans (h₁ : IPLProves Γ (A.biimp B)) (h₂ : IPLProves Γ (B.biimp C)) :
    IPLProves Γ (A.biimp C) :=
  biimp_intro (imp_trans (biimp_elim_left h₁) (biimp_elim_left h₂))
    (imp_trans (biimp_elim_right h₂) (biimp_elim_right h₁))

/-- Currying / uncurrying equivalence `(A ∧ B → C) ↔ (A → B → C)`. -/
theorem and_imp_iff : IPLProves Γ ((A.and B).imp C) ↔ IPLProves Γ (A.imp (B.imp C)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← deduction, ← deduction]
    have hA : IPLProves (insert B (insert A Γ)) A :=
      .hyp (Set.mem_insert_of_mem B (Set.mem_insert A Γ))
    have hB : IPLProves (insert B (insert A Γ)) B := .hyp (Set.mem_insert B _)
    exact .mp (h.mono ((Set.subset_insert A Γ).trans (Set.subset_insert B _))) (and_intro hA hB)
  · rw [← deduction]
    have hAB : IPLProves (insert (A.and B) Γ) (A.and B) := .hyp (Set.mem_insert _ Γ)
    exact .mp (.mp (h.mono (Set.subset_insert _ Γ)) (and_elim_left hAB)) (and_elim_right hAB)

/-- Conjunction in consequent: `(A → B ∧ C) ↔ (A → B) ∧ (A → C)`. -/
theorem imp_and_iff :
    IPLProves Γ (A.imp (B.and C)) ↔ IPLProves Γ (A.imp B) ∧ IPLProves Γ (A.imp C) := by
  refine ⟨fun h ↦ ⟨imp_trans h (.axC1 B C), imp_trans h (.axC2 B C)⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← deduction] at h₁ h₂ ⊢
  exact and_intro h₁ h₂

/-- Disjunction in antecedent: `(A ∨ B → C) ↔ (A → C) ∧ (B → C)`. -/
theorem or_imp_iff :
    IPLProves Γ ((A.or B).imp C) ↔ IPLProves Γ (A.imp C) ∧ IPLProves Γ (B.imp C) :=
  ⟨fun h ↦ ⟨imp_trans (.axD1 A B) h, imp_trans (.axD2 A B) h⟩,
    fun ⟨h₁, h₂⟩ ↦ .mp (.mp (.axD3 A B C) h₁) h₂⟩

/-- Intuitionistic contraposition `(A → B) → (¬B → ¬A)`. -/
theorem contrapos (h : IPLProves Γ (A.imp B)) : IPLProves Γ (B.neg.imp A.neg) := by
  rw [Form.neg_def, Form.neg_def, ← deduction, ← deduction]
  exact .mp (.hyp (Set.mem_insert_of_mem A (Set.mem_insert B.neg Γ)))
    (.mp (h.mono ((Set.subset_insert _ Γ).trans (Set.subset_insert _ _)))
      (.hyp (Set.mem_insert A _)))

/-- Intuitionistic double negation introduction `A → ¬¬A`. -/
theorem double_neg_intro (A : Form Atm) : IPLProves Γ (A.imp A.neg.neg) := by
  rw [Form.neg_def, Form.neg_def, ← deduction, ← deduction]
  exact .mp (.hyp (Set.mem_insert A.neg _)) (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert A Γ)))

/-- Negation of conjunction to implication to negation: `¬(A ∧ B) → (B → ¬A)`. -/
theorem neg_and_imp_imp_neg (A B : Form Atm) :
    IPLProves Γ ((A.and B).neg.imp (B.imp A.neg)) := by
  rw [Form.neg_def, Form.neg_def, ← deduction, ← deduction, ← deduction]
  have h1 : IPLProves (insert A (insert B (insert (A.and B).neg Γ))) (A.and B).neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ Γ)))
  have hA : IPLProves (insert A (insert B (insert (A.and B).neg Γ))) A :=
    .hyp (Set.mem_insert _ _)
  have hB : IPLProves (insert A (insert B (insert (A.and B).neg Γ))) B :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact .mp h1 (and_intro hA hB)

/-- Converse `(B → ¬A) → ¬(A ∧ B)` in `IPLProves`. -/
theorem imp_neg_imp_neg_and (A B : Form Atm) :
    IPLProves Γ ((B.imp A.neg).imp (A.and B).neg) := by
  rw [Form.neg_def, Form.neg_def, ← deduction, ← deduction]
  have h1 : IPLProves (insert (A.and B) (insert (B.imp A.neg) Γ)) (B.imp A.neg) :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ Γ))
  have hAB : IPLProves (insert (A.and B) (insert (B.imp A.neg) Γ)) (A.and B) :=
    .hyp (Set.mem_insert _ _)
  exact .mp (.mp h1 (and_elim_right hAB)) (and_elim_left hAB)

/-- `¬(A ∧ B) → (A → ¬B)` in `IPLProves`. -/
theorem neg_and_imp_imp_neg_left (A B : Form Atm) :
    IPLProves Γ ((A.and B).neg.imp (A.imp B.neg)) := by
  rw [Form.neg_def, Form.neg_def, ← deduction, ← deduction, ← deduction]
  have h1 : IPLProves (insert B (insert A (insert (A.and B).neg Γ))) (A.and B).neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ Γ)))
  have hB : IPLProves (insert B (insert A (insert (A.and B).neg Γ))) B :=
    .hyp (Set.mem_insert _ _)
  have hA : IPLProves (insert B (insert A (insert (A.and B).neg Γ))) A :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  exact .mp h1 (and_intro hA hB)

/-- Equivalence `⊥ ↔ ¬⊤` in `IPLProves`. -/
theorem bot_biimp_neg_top : IPLProves Γ ((Form.bot : Form Atm).biimp Form.top.neg) :=
  biimp_intro (.axEFQ _) (by
    rw [Form.neg_def, ← deduction]
    exact .mp (.hyp (Set.mem_insert _ Γ)) top)

/-- Monotonicity of conjunction. -/
theorem and_mono (h₁ : IPLProves Γ (A.imp C)) (h₂ : IPLProves Γ (B.imp D)) :
    IPLProves Γ ((A.and B).imp (C.and D)) :=
  imp_and_iff.mpr ⟨imp_trans (.axC1 A B) h₁, imp_trans (.axC2 A B) h₂⟩

/-- Monotonicity of disjunction. -/
theorem or_mono (h₁ : IPLProves Γ (A.imp C)) (h₂ : IPLProves Γ (B.imp D)) :
    IPLProves Γ ((A.or B).imp (C.or D)) :=
  or_imp_iff.mpr ⟨imp_trans h₁ (.axD1 C D), imp_trans h₂ (.axD2 C D)⟩

/-- Commutativity of conjunction `A ∧ B → B ∧ A`. -/
theorem and_comm (A B : Form Atm) : IPLProves Γ ((A.and B).imp (B.and A)) :=
  imp_and_iff.mpr ⟨.axC2 A B, .axC1 A B⟩

/-- Commutativity of disjunction `A ∨ B → B ∨ A`. -/
theorem or_comm (A B : Form Atm) : IPLProves Γ ((A.or B).imp (B.or A)) :=
  or_imp_iff.mpr ⟨.axD2 B A, .axD1 B A⟩

/-- Elimination of verum antecedent `(⊤ → A) → A`. -/
theorem top_imp_elim (h : IPLProves Γ (Form.top.imp A)) : IPLProves Γ A :=
  .mp h top

/-- Weakening with verum `A → (⊤ → A)`. -/
theorem imp_top_imp (A : Form Atm) : IPLProves Γ (A.imp (Form.top.imp A)) :=
  .axI1 A Form.top

end Core

section ListAndMultiset

variable {Atm : Type u} {Γ : Set (Form Atm)}

/-- Extracting any member `A ∈ l` from `conjList l`. -/
theorem conjList_mem {l : List (Form Atm)} {A : Form Atm} (hmem : A ∈ l) :
    IPLProves Γ ((conjList l).imp A) := by
  induction l with
  | nil => exact absurd hmem (List.not_mem_nil)
  | cons B tl ih =>
    cases tl with
    | nil =>
      rw [conjList_singleton]
      rw [List.mem_singleton.mp hmem]
      exact imp_refl _
    | cons C tl' =>
      rw [conjList_cons_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact .axC1 _ _
      · exact imp_trans (.axC2 B _) (ih htl)

/-- Introducing `conjList l` from proofs of all its elements. -/
theorem conjList_intro {l : List (Form Atm)} (h : ∀ A ∈ l, IPLProves Γ A) :
    IPLProves Γ (conjList l) := by
  induction l with
  | nil => rw [conjList_nil]; exact top
  | cons B tl ih =>
    cases tl with
    | nil => rw [conjList_singleton]; exact h B List.mem_cons_self
    | cons C tl' =>
      rw [conjList_cons_cons]
      exact and_intro (h B List.mem_cons_self)
        (ih fun x hx ↦ h x (List.mem_cons_of_mem B hx))

/-- `conjList (A :: l)` is intuitionistically equivalent to `A ∧ conjList l`. -/
theorem conjList_cons (A : Form Atm) (l : List (Form Atm)) :
    IPLProves Γ ((conjList (A :: l)).biimp (A.and (conjList l))) := by
  cases l with
  | nil =>
    rw [conjList_singleton, conjList_nil]
    exact biimp_intro (imp_and_iff.mpr ⟨imp_refl A, by rw [← deduction]; exact top⟩) (.axC1 A .top)
  | cons B tl =>
    rw [conjList_cons_cons]
    exact biimp_intro (imp_refl _) (imp_refl _)

/-- `conjList` implication invariance under list permutation. -/
theorem conjList_perm {l₁ l₂ : List (Form Atm)} (hp : l₁.Perm l₂) :
    IPLProves Γ ((conjList l₁).imp (conjList l₂)) := by
  rw [← deduction]
  exact conjList_intro fun A hA ↦
    .mp (conjList_mem (hp.symm.mem_iff.mp hA) |>.mono (Set.subset_insert _ _))
      (.hyp (Set.mem_insert _ _))

/-- Equivalence of `conjList (l₁ ++ l₂)` with `conjList l₁ ∧ conjList l₂`. -/
theorem conjList_append (l₁ l₂ : List (Form Atm)) :
    IPLProves Γ ((conjList (l₁ ++ l₂)).biimp ((conjList l₁).and (conjList l₂))) := by
  refine biimp_intro ?_ ?_
  · rw [← deduction]
    have hl : IPLProves (insert (conjList (l₁ ++ l₂)) Γ) (conjList l₁) :=
      conjList_intro fun A hA ↦
        .mp (conjList_mem (List.mem_append_left l₂ hA) |>.mono (Set.subset_insert _ _))
          (.hyp (Set.mem_insert _ _))
    have hr : IPLProves (insert (conjList (l₁ ++ l₂)) Γ) (conjList l₂) :=
      conjList_intro fun A hA ↦
        .mp (conjList_mem (List.mem_append_right l₁ hA) |>.mono (Set.subset_insert _ _))
          (.hyp (Set.mem_insert _ _))
    exact and_intro hl hr
  · rw [← deduction]
    exact conjList_intro fun A hA ↦ by
      have hroot : IPLProves (insert ((conjList l₁).and (conjList l₂)) Γ)
          ((conjList l₁).and (conjList l₂)) := .hyp (Set.mem_insert _ _)
      rcases List.mem_append.mp hA with h₁ | h₂
      · exact .mp (conjList_mem h₁ |>.mono (Set.subset_insert _ _)) (and_elim_left hroot)
      · exact .mp (conjList_mem h₂ |>.mono (Set.subset_insert _ _)) (and_elim_right hroot)

private lemma perm_toList_cons (A : Form Atm) (Δ : Multiset (Form Atm)) :
    (A ::ₘ Δ).toList.Perm (A :: Δ.toList) := by
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.cons_coe, Multiset.coe_toList]

private lemma perm_toList_add (Δ₁ Δ₂ : Multiset (Form Atm)) :
    (Δ₁ + Δ₂).toList.Perm (Δ₁.toList ++ Δ₂.toList) := by
  rw [← Multiset.coe_eq_coe, Multiset.coe_toList, ← Multiset.coe_add,
    Multiset.coe_toList, Multiset.coe_toList]

/-- `conjMultiset (A ::ₘ Δ)` is intuitionistically equivalent to `A ∧ conjMultiset Δ`. -/
theorem conjMultiset_cons (A : Form Atm) (Δ : Multiset (Form Atm)) :
    IPLProves Γ ((conjMultiset (A ::ₘ Δ)).biimp (A.and (conjMultiset Δ))) := by
  have hp := perm_toList_cons A Δ
  rw [conjMultiset_def, conjMultiset_def]
  exact biimp_trans (biimp_intro (conjList_perm hp) (conjList_perm hp.symm)) (conjList_cons A _)

/-- `conjMultiset (Δ₁ + Δ₂)` is intuitionistically equivalent to
`conjMultiset Δ₁ ∧ conjMultiset Δ₂`. -/
theorem conjMultiset_add (Δ₁ Δ₂ : Multiset (Form Atm)) :
    IPLProves Γ ((conjMultiset (Δ₁ + Δ₂)).biimp ((conjMultiset Δ₁).and (conjMultiset Δ₂))) := by
  have hp := perm_toList_add Δ₁ Δ₂
  rw [conjMultiset_def, conjMultiset_def, conjMultiset_def]
  exact biimp_trans (biimp_intro (conjList_perm hp) (conjList_perm hp.symm))
    (conjList_append Δ₁.toList Δ₂.toList)

/-- Extracting any member `A ∈ Δ` from `conjMultiset Δ`. -/
theorem conjMultiset_mem {Δ : Multiset (Form Atm)} {A : Form Atm} (hmem : A ∈ Δ) :
    IPLProves Γ ((conjMultiset Δ).imp A) := by
  rw [conjMultiset_def]
  exact conjList_mem (Multiset.mem_toList.mpr hmem)

/-- Introducing `disjList l` from any member `A ∈ l`. -/
theorem disjList_mem {l : List (Form Atm)} {A : Form Atm} (hmem : A ∈ l) :
    IPLProves Γ (A.imp (disjList l)) := by
  induction l with
  | nil => exact absurd hmem (List.not_mem_nil)
  | cons B tl ih =>
    cases tl with
    | nil =>
      rw [disjList_singleton, List.mem_singleton.mp hmem]
      exact imp_refl _
    | cons C tl' =>
      rw [disjList_cons_cons]
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact .axD1 _ _
      · exact imp_trans (ih htl) (.axD2 B _)

/-- Eliminating `disjList l` into `C` from implications `A → C` for all `A ∈ l`. -/
theorem disjList_elim {l : List (Form Atm)} {C : Form Atm}
    (h : ∀ A ∈ l, IPLProves Γ (A.imp C)) :
    IPLProves Γ ((disjList l).imp C) := by
  induction l with
  | nil => rw [disjList_nil]; exact .axEFQ C
  | cons B tl ih =>
    cases tl with
    | nil => rw [disjList_singleton]; exact h B List.mem_cons_self
    | cons D tl' =>
      rw [disjList_cons_cons]
      exact or_imp_iff.mpr ⟨h B List.mem_cons_self, ih fun x hx ↦ h x (List.mem_cons_of_mem B hx)⟩

/-- `disjList` implication invariance under list permutation. -/
theorem disjList_perm {l₁ l₂ : List (Form Atm)} (hp : l₁.Perm l₂) :
    IPLProves Γ ((disjList l₁).imp (disjList l₂)) :=
  disjList_elim fun _ hA ↦ disjList_mem (hp.mem_iff.mp hA)

/-- `disjList (A :: l)` is intuitionistically equivalent to `A ∨ disjList l`. -/
theorem disjList_cons (A : Form Atm) (l : List (Form Atm)) :
    IPLProves Γ ((disjList (A :: l)).biimp (A.or (disjList l))) := by
  cases l with
  | nil =>
    rw [disjList_singleton, disjList_nil]
    exact biimp_intro (.axD1 A .bot) (or_imp_iff.mpr ⟨imp_refl A, .axEFQ A⟩)
  | cons B tl =>
    rw [disjList_cons_cons]
    exact biimp_intro (imp_refl _) (imp_refl _)

/-- Equivalence of `disjList (l₁ ++ l₂)` with `disjList l₁ ∨ disjList l₂`. -/
theorem disjList_append (l₁ l₂ : List (Form Atm)) :
    IPLProves Γ ((disjList (l₁ ++ l₂)).biimp ((disjList l₁).or (disjList l₂))) := by
  refine biimp_intro ?_ ?_
  · refine disjList_elim fun A hA ↦ ?_
    rcases List.mem_append.mp hA with h₁ | h₂
    · exact imp_trans (disjList_mem h₁) (.axD1 _ _)
    · exact imp_trans (disjList_mem h₂) (.axD2 _ _)
  · exact or_imp_iff.mpr ⟨disjList_elim fun A hA ↦ disjList_mem (List.mem_append_left l₂ hA),
      disjList_elim fun A hA ↦ disjList_mem (List.mem_append_right l₁ hA)⟩

/-- `disjMultiset (A ::ₘ Δ)` is intuitionistically equivalent to `A ∨ disjMultiset Δ`. -/
theorem disjMultiset_cons (A : Form Atm) (Δ : Multiset (Form Atm)) :
    IPLProves Γ ((disjMultiset (A ::ₘ Δ)).biimp (A.or (disjMultiset Δ))) := by
  have hp := perm_toList_cons A Δ
  rw [disjMultiset_def, disjMultiset_def]
  exact biimp_trans (biimp_intro (disjList_perm hp) (disjList_perm hp.symm)) (disjList_cons A _)

/-- `disjMultiset (Δ₁ + Δ₂)` is intuitionistically equivalent to
`disjMultiset Δ₁ ∨ disjMultiset Δ₂`. -/
theorem disjMultiset_add (Δ₁ Δ₂ : Multiset (Form Atm)) :
    IPLProves Γ ((disjMultiset (Δ₁ + Δ₂)).biimp ((disjMultiset Δ₁).or (disjMultiset Δ₂))) := by
  have hp := perm_toList_add Δ₁ Δ₂
  rw [disjMultiset_def, disjMultiset_def, disjMultiset_def]
  exact biimp_trans (biimp_intro (disjList_perm hp) (disjList_perm hp.symm))
    (disjList_append Δ₁.toList Δ₂.toList)

/-- Introducing `disjMultiset Δ` from any member `A ∈ Δ`. -/
theorem disjMultiset_mem {Δ : Multiset (Form Atm)} {A : Form Atm} (hmem : A ∈ Δ) :
    IPLProves Γ (A.imp (disjMultiset Δ)) := by
  rw [disjMultiset_def]
  exact disjList_mem (Multiset.mem_toList.mpr hmem)

/-- Eliminating `disjMultiset Δ` into `C` from implications `A → C` for all `A ∈ Δ`. -/
theorem disjMultiset_elim {Δ : Multiset (Form Atm)} {C : Form Atm}
    (h : ∀ A ∈ Δ, IPLProves Γ (A.imp C)) :
    IPLProves Γ ((disjMultiset Δ).imp C) := by
  rw [disjMultiset_def]
  exact disjList_elim fun A hA ↦ h A (Multiset.mem_toList.mp hA)

/-- Intuitionistic equivalence between `seqFormula Λ Δ` and `(conjMultiset Λ).imp (optDisj Δ)`. -/
theorem seqFormula_biimp_conjMultiset_imp (Λ : Multiset (Form Atm)) (Δ : Option (Form Atm)) :
    IPLProves Γ ((seqFormula Λ Δ).biimp ((conjMultiset Λ).imp (optDisj Δ))) := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    rw [seqFormula_zero, conjMultiset_zero]
    refine biimp_intro (imp_top_imp _) ?_
    rw [← deduction]
    exact .mp (.hyp (Set.mem_insert _ Γ)) top
  · rw [seqFormula_of_ne_zero hΛ]
    exact biimp_intro (imp_refl _) (imp_refl _)

/-- Intuitionistic equivalence between `cSeqFormula Λ Δ` and
`(conjMultiset Λ).imp (disjMultiset Δ)`. -/
theorem cSeqFormula_biimp_conjMultiset_imp (Λ Δ : Multiset (Form Atm)) :
    IPLProves Γ ((cSeqFormula Λ Δ).biimp ((conjMultiset Λ).imp (disjMultiset Δ))) := by
  by_cases hΛ : Λ = 0
  · subst hΛ
    rw [cSeqFormula_zero, conjMultiset_zero]
    refine biimp_intro (imp_top_imp _) ?_
    rw [← deduction]
    exact .mp (.hyp (Set.mem_insert _ Γ)) top
  · rw [cSeqFormula_of_ne_zero hΛ]
    exact biimp_intro (imp_refl _) (imp_refl _)

end ListAndMultiset

end IPLProves

/-! ### Classical Propositional Calculus -/

/-- Set of all classical excluded-middle instances `A ∨ ¬A`. -/
def emSet (Atm : Type u) : Set (Form Atm) :=
  {B | ∃ A : Form Atm, B = A.or A.neg}

/-- Definitional expansion of `emSet`. -/
lemma emSet_def (Atm : Type u) : emSet Atm = {B | ∃ A : Form Atm, B = A.or A.neg} := rfl

@[simp, grind =] theorem mem_emSet_iff {Atm : Type u} {B : Form Atm} :
    B ∈ emSet Atm ↔ ∃ A : Form Atm, B = A.or A.neg := Iff.rfl

/-- Classical propositional Hilbert derivability `Γ ⊢_CPL A` defined as intuitionistic
derivability from `Γ ∪ emSet Atm`. -/
def CPLProves {Atm : Type u} (Γ : Set (Form Atm)) (A : Form Atm) : Prop :=
  IPLProves (Γ ∪ emSet Atm) A

/-- Definitional expansion of `CPLProves`. -/
lemma cplProves_def {Atm : Type u} (Γ : Set (Form Atm)) (A : Form Atm) :
    CPLProves Γ A = IPLProves (Γ ∪ emSet Atm) A := rfl

namespace CPLProves

variable {Atm : Type u} {Γ Δ : Set (Form Atm)} {A B C : Form Atm}

/-- Embedding of `IPLProves` into `CPLProves`. -/
theorem of_ipl (h : IPLProves Γ A) : CPLProves Γ A :=
  h.mono Set.subset_union_left

/-- Hypothesis rule in `CPLProves`. -/
theorem hyp (h : A ∈ Γ) : CPLProves Γ A := IPLProves.hyp (Set.mem_union_left _ h)

/-- Modus ponens in `CPLProves`. -/
theorem mp (h₁ : CPLProves Γ (A.imp B)) (h₂ : CPLProves Γ A) : CPLProves Γ B :=
  IPLProves.mp h₁ h₂

/-- Excluded middle `A ∨ ¬A` in `CPLProves`. -/
theorem em (A : Form Atm) : CPLProves Γ (A.or A.neg) :=
  IPLProves.hyp (Set.mem_union_right _ ⟨A, rfl⟩)

/-- Monotonicity of `CPLProves`. -/
theorem mono (hsub : Γ ⊆ Δ) (h : CPLProves Γ A) : CPLProves Δ A :=
  IPLProves.mono (Set.union_subset_union_left _ hsub) h

/-- Cut / transitivity in `CPLProves`. -/
theorem of_forall (hΔ : CPLProves Δ A) (hΓ : ∀ B ∈ Δ, CPLProves Γ B) : CPLProves Γ A :=
  IPLProves.of_forall hΔ fun _ hm ↦ hm.elim (hΓ _) fun ⟨C, hC⟩ ↦ hC ▸ em C

/-- Classical deduction theorem: `CPLProves (insert A Γ) B ↔ CPLProves Γ (A.imp B)`. -/
theorem deduction : CPLProves (insert A Γ) B ↔ CPLProves Γ (A.imp B) := by
  have h : insert A Γ ∪ emSet Atm = insert A (Γ ∪ emSet Atm) := Set.insert_union
  rw [cplProves_def, cplProves_def, h, IPLProves.deduction]

/-- Double-negation elimination `¬¬A → A` in `CPLProves`. -/
theorem dne (A : Form Atm) : CPLProves Γ (A.neg.neg.imp A) := by
  refine IPLProves.or_elim (.axI1 A A.neg.neg) ?_ (em A)
  rw [Form.neg_def, ← IPLProves.deduction, ← IPLProves.deduction]
  have hn : IPLProves (insert A.neg.neg (insert A.neg (Γ ∪ emSet Atm))) A.neg :=
    .hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hnn : IPLProves (insert A.neg.neg (insert A.neg (Γ ∪ emSet Atm))) A.neg.neg :=
    .hyp (Set.mem_insert _ _)
  exact IPLProves.ex_falso (.mp hnn hn) A

/-- Classical contraposition reversal `(¬B → ¬A) → (A → B)`. -/
theorem contrapos_rev (h : CPLProves Γ (B.neg.imp A.neg)) : CPLProves Γ (A.imp B) := by
  refine IPLProves.imp_trans (IPLProves.double_neg_intro A) ?_
  exact IPLProves.imp_trans (IPLProves.contrapos h) (dne B)

/-- Classical disjunctive implication `(¬A → B) → (A ∨ B)`. -/
theorem neg_imp_to_or (A B : Form Atm) : CPLProves Γ ((A.neg.imp B).imp (A.or B)) := by
  rw [cplProves_def, ← IPLProves.deduction]
  refine IPLProves.or_elim (.axD1 A B) ?_
    (IPLProves.mono (Set.subset_insert _ _) (em A))
  exact IPLProves.imp_trans (.hyp (Set.mem_insert _ _)) (.axD2 A B)

/-- Classical equivalence `¬(A ∧ B) → (¬A ∨ ¬B)`. -/
theorem neg_and_imp_or (A B : Form Atm) : CPLProves Γ ((A.and B).neg.imp (A.neg.or B.neg)) := by
  refine IPLProves.imp_trans ?_ (neg_imp_to_or A.neg B.neg)
  refine IPLProves.imp_trans (IPLProves.neg_and_imp_imp_neg_left A B) ?_
  rw [← cplProves_def, ← deduction, ← deduction]
  have h1 : CPLProves (insert A.neg.neg (insert (A.imp B.neg) Γ)) (A.imp B.neg) :=
    hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have h2 : CPLProves (insert A.neg.neg (insert (A.imp B.neg) Γ)) A :=
    mp (dne A) (hyp (Set.mem_insert _ _))
  exact mp h1 h2

/-- Classical implication-to-disjunction `(A → B) → (¬A ∨ B)`. -/
theorem imp_to_not_or (A B : Form Atm) : CPLProves Γ ((A.imp B).imp (A.neg.or B)) := by
  rw [cplProves_def, ← IPLProves.deduction]
  refine IPLProves.or_elim ?_ (.axD1 A.neg B)
    (IPLProves.mono (Set.subset_insert _ _) (em A))
  rw [← IPLProves.deduction]
  exact .mp (.axD2 A.neg B)
    (.mp (.hyp (Set.mem_insert_of_mem _ (Set.mem_insert _ _))) (.hyp (Set.mem_insert _ _)))

end CPLProves

end Papers.arxiv_2210_09937
