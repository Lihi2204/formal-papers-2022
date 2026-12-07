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

public import Papers.arxiv_2210_17139.SyntaxSemantics

import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Order.Zorn

/-!
# Canonical Model Completeness for Intuitionistic Grammar Logics

This module proves strong soundness and completeness of the Hilbert axiomatizations
$\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ with respect to bi-relational
$(\Sigma, \mathcal{A})$-models from Section 2.1 of Tim S. Lyon, *"Nested Sequents for
Intuitionistic Grammar Logics via Structural Refinement"* (`arXiv:2210.17139v2`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2210_17139.ikmDerivable_iff_semEntails`: Strong soundness and completeness
  ($\mathscr{A} \vdash_{\mathcal{A}}^{\Sigma} A \iff \mathscr{A} \Vdash_{\mathcal{A}}^{\Sigma} A$)
  via the canonical prime-theory bi-relational model.
* `Papers.arxiv_2210_17139.ikmThm_iff_valid`: Formula theoremhood equivalence
  ($\vdash_{\mathcal{A}}^{\Sigma} A \iff \Vdash_{\mathcal{A}}^{\Sigma} A$).

## Source correspondence

* `thm:sound-complete-logic` (`body-1.tex:201`) -> `ikmDerivable_iff_semEntails`,
  `ikmThm_iff_valid`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17139

universe u v

/-! ### Hilbert Combinators and Canonical Model Completeness -/

private theorem IKmThm.imp_refl {P α : Type*} {𝒜 : Set (AxiomSchema α)} (A : Formula P α) :
    IKmThm 𝒜 (A.imp A) :=
  .mp (.axK A A) (.mp (.axK A (A.imp A)) (.axS A (A.imp A) A))

private theorem IKmThm.top_thm {P α : Type*} {𝒜 : Set (AxiomSchema α)} :
    IKmThm 𝒜 (Formula.top : Formula P α) := IKmThm.imp_refl .bot

private theorem IKmThm.wk {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A : Formula P α}
    (B : Formula P α) (h : IKmThm 𝒜 A) : IKmThm 𝒜 (B.imp A) := .mp h (.axK A B)

private theorem IKmThm.imp_trans {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B C : Formula P α}
    (h₁ : IKmThm 𝒜 (A.imp B)) (h₂ : IKmThm 𝒜 (B.imp C)) : IKmThm 𝒜 (A.imp C) :=
  .mp h₁ (.mp (IKmThm.wk A h₂) (.axS A B C))

private theorem IKmThm.imp_mp {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B C : Formula P α}
    (h₁ : IKmThm 𝒜 (A.imp B)) (h₂ : IKmThm 𝒜 (A.imp (B.imp C))) : IKmThm 𝒜 (A.imp C) :=
  .mp h₁ (.mp h₂ (.axS A B C))

private theorem IKmThm.imp_swap {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B C : Formula P α}
    (h : IKmThm 𝒜 (A.imp (B.imp C))) : IKmThm 𝒜 (B.imp (A.imp C)) :=
  IKmThm.imp_trans (.axK B A) (.mp h (.axS A B C))

private theorem IKmThm.imp_and {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B C : Formula P α}
    (h₁ : IKmThm 𝒜 (A.imp B)) (h₂ : IKmThm 𝒜 (A.imp C)) : IKmThm 𝒜 (A.imp (B.and C)) :=
  IKmThm.imp_mp h₂ (IKmThm.imp_trans h₁ (.andIntro B C))

private theorem IKmThm.and_left {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B : Formula P α}
    (h : IKmThm 𝒜 (A.and B)) : IKmThm 𝒜 A := .mp h (.andElimL A B)

private theorem IKmThm.and_right {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B : Formula P α}
    (h : IKmThm 𝒜 (A.and B)) : IKmThm 𝒜 B := .mp h (.andElimR A B)

private theorem IKmThm.curry {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B C : Formula P α}
    (h : IKmThm 𝒜 ((A.and B).imp C)) : IKmThm 𝒜 (A.imp (B.imp C)) :=
  IKmThm.imp_trans (.andIntro A B) (.mp (IKmThm.wk B h) (.axS B (A.and B) C))

private theorem IKmThm.or_imp {P α : Type*} {𝒜 : Set (AxiomSchema α)} {A B C : Formula P α}
    (h₁ : IKmThm 𝒜 (A.imp C)) (h₂ : IKmThm 𝒜 (B.imp C)) : IKmThm 𝒜 ((A.or B).imp C) :=
  .mp h₂ (.mp h₁ (.orElim A B C))

private theorem IKmThm.box_mono {P α : Type*} {𝒜 : Set (AxiomSchema α)} (x : ModalChar α)
    {A B : Formula P α} (h : IKmThm 𝒜 (A.imp B)) : IKmThm 𝒜 ((A.box x).imp (B.box x)) :=
  .mp (.nec x h) (.axA1 x A B)

private theorem IKmThm.dia_mono {P α : Type*} {𝒜 : Set (AxiomSchema α)} (x : ModalChar α)
    {A B : Formula P α} (h : IKmThm 𝒜 (A.imp B)) : IKmThm 𝒜 ((A.dia x).imp (B.dia x)) :=
  .mp (.nec x h) (.axA4 x A B)

private theorem IKmThm.box_and_imp {P α : Type*} {𝒜 : Set (AxiomSchema α)} (x : ModalChar α)
    (A B : Formula P α) : IKmThm 𝒜 (((A.box x).and (B.box x)).imp ((A.and B).box x)) :=
  IKmThm.and_right (.axA2 x A B)

private theorem IKmThm.box_listConj {P α : Type*} {𝒜 : Set (AxiomSchema α)} (x : ModalChar α)
    (L : List (Formula P α)) :
    IKmThm 𝒜 ((Formula.listConj (L.map (.box x))).imp ((Formula.listConj L).box x)) := by
  induction L with
  | nil => exact IKmThm.wk Formula.top (.nec x IKmThm.top_thm)
  | cons A L ih =>
    exact IKmThm.imp_trans
      (IKmThm.imp_and (.andElimL _ _) (IKmThm.imp_trans (.andElimR _ _) ih))
      (IKmThm.box_and_imp x A (Formula.listConj L))

private theorem IKmThm.listConj_append_imp {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (L₁ L₂ : List (Formula P α)) :
    IKmThm 𝒜 ((Formula.listConj (L₁ ++ L₂)).imp
      ((Formula.listConj L₁).and (Formula.listConj L₂))) := by
  induction L₁ with
  | nil => exact IKmThm.imp_and (IKmThm.wk _ IKmThm.top_thm) (IKmThm.imp_refl _)
  | cons A L₁ ih =>
    exact IKmThm.imp_and
      (IKmThm.imp_and (.andElimL _ _)
        (IKmThm.imp_trans (.andElimR _ _) (IKmThm.imp_trans ih (.andElimL _ _))))
      (IKmThm.imp_trans (.andElimR _ _) (IKmThm.imp_trans ih (.andElimR _ _)))

private theorem IKmDerivable.of_thm {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Set (Formula P α)} {A : Formula P α} (h : IKmThm 𝒜 A) : IKmDerivable 𝒜 Γ A :=
  ⟨[], by simp, IKmThm.wk Formula.top h⟩

private theorem IKmDerivable.of_mem {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Set (Formula P α)} {A : Formula P α} (h : A ∈ Γ) : IKmDerivable 𝒜 Γ A :=
  ⟨[A], by simpa using h, .andElimL A Formula.top⟩

private theorem IKmDerivable.mono {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ₁ Γ₂ : Set (Formula P α)} {A : Formula P α} (hsub : Γ₁ ⊆ Γ₂)
    (h : IKmDerivable 𝒜 Γ₁ A) : IKmDerivable 𝒜 Γ₂ A := by
  rcases h with ⟨L, hL, hthm⟩; exact ⟨L, fun B hB => hsub (hL B hB), hthm⟩

private theorem IKmDerivable.mp {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Set (Formula P α)} {A B : Formula P α}
    (hA : IKmDerivable 𝒜 Γ A) (hAB : IKmDerivable 𝒜 Γ (A.imp B)) : IKmDerivable 𝒜 Γ B := by
  rcases hA with ⟨L₁, hL₁, hthm₁⟩; rcases hAB with ⟨L₂, hL₂, hthm₂⟩
  refine ⟨L₁ ++ L₂, fun C hC => (List.mem_append.mp hC).elim (hL₁ C) (hL₂ C), ?_⟩
  exact IKmThm.imp_mp
    (IKmThm.imp_trans (IKmThm.listConj_append_imp L₁ L₂)
      (IKmThm.imp_trans (.andElimL _ _) hthm₁))
    (IKmThm.imp_trans (IKmThm.listConj_append_imp L₁ L₂)
      (IKmThm.imp_trans (.andElimR _ _) hthm₂))

private theorem IKmDerivable.imp_trans_thm {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Set (Formula P α)} {A B : Formula P α}
    (hA : IKmDerivable 𝒜 Γ A) (hAB : IKmThm 𝒜 (A.imp B)) : IKmDerivable 𝒜 Γ B :=
  IKmDerivable.mp hA (IKmDerivable.of_thm hAB)

private theorem listConj_insert_split {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Set (Formula P α)} {A : Formula P α} :
    ∀ L : List (Formula P α), (∀ C ∈ L, C ∈ insert A Γ) →
      ∃ L' : List (Formula P α), (∀ C ∈ L', C ∈ Γ) ∧
        IKmThm 𝒜 ((A.and (Formula.listConj L')).imp (Formula.listConj L))
  | [], _ => ⟨[], by simp, IKmThm.wk _ IKmThm.top_thm⟩
  | C :: L, hL => by
    rcases listConj_insert_split L (fun D hD => hL D (List.mem_cons_of_mem C hD)) with
      ⟨L', hL', hthm⟩
    rcases hL C List.mem_cons_self with rfl | hCΓ
    · exact ⟨L', hL', IKmThm.imp_and (.andElimL _ _) hthm⟩
    · refine ⟨C :: L', fun D hD => (List.mem_cons.mp hD).elim (fun h => h ▸ hCΓ) (hL' D), ?_⟩
      exact IKmThm.imp_and (IKmThm.imp_trans (.andElimR _ _) (.andElimL _ _))
        (IKmThm.imp_trans
          (IKmThm.imp_and (.andElimL _ _) (IKmThm.imp_trans (.andElimR _ _) (.andElimR _ _)))
          hthm)

private theorem ikmDerivable_insert_iff {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Set (Formula P α)} {A B : Formula P α} :
    IKmDerivable 𝒜 (insert A Γ) B ↔ IKmDerivable 𝒜 Γ (A.imp B) := by
  refine ⟨fun ⟨L, hL, hthm⟩ => ?_, fun h => IKmDerivable.mp
    (IKmDerivable.of_mem (Set.mem_insert A Γ)) (IKmDerivable.mono (Set.subset_insert A Γ) h)⟩
  rcases listConj_insert_split L hL with ⟨L', hL', hsplit⟩
  exact ⟨L', hL', IKmThm.imp_swap (IKmThm.curry (IKmThm.imp_trans hsplit hthm))⟩

/-- A prime theory over $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$: a deductively closed,
consistent set of formulas satisfying the disjunction property. -/
private structure PrimeTheory (P α : Type*) (𝒜 : Set (AxiomSchema α)) where
  carrier : Set (Formula P α)
  closed : ∀ A, IKmDerivable 𝒜 carrier A → A ∈ carrier
  bot_not_mem : Formula.bot ∉ carrier
  prime : ∀ A B, Formula.or A B ∈ carrier → A ∈ carrier ∨ B ∈ carrier

private instance {P α : Type*} {𝒜 : Set (AxiomSchema α)} :
    PartialOrder (PrimeTheory P α 𝒜) where
  le w u := w.carrier ⊆ u.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm w u h₁ h₂ := by cases w; cases u; congr; exact Set.Subset.antisymm h₁ h₂

private theorem chain_fin_subset_mem {X : Type*} {c : Set (Set X)}
    (hc : IsChain (· ⊆ ·) c) {T₀ : Set X} (hT₀ : T₀ ∈ c) :
    ∀ L : List X, (∀ x ∈ L, x ∈ ⋃₀ c) → ∃ T ∈ c, ∀ x ∈ L, x ∈ T
  | [], _ => ⟨T₀, hT₀, by simp⟩
  | x :: L, hL => by
    rcases Set.mem_sUnion.mp (hL x List.mem_cons_self) with ⟨T₁, hT₁, hx⟩
    rcases chain_fin_subset_mem hc hT₀ L (fun y hy => hL y (List.mem_cons_of_mem x hy)) with
      ⟨T₂, hT₂, hL₂⟩
    rcases hc.total hT₁ hT₂ with h₁₂ | h₂₁
    · exact ⟨T₂, hT₂, fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ h₁₂ hx) (hL₂ y)⟩
    · exact ⟨T₁, hT₁, fun y hy =>
        (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (fun h => h₂₁ (hL₂ y h))⟩

private theorem exists_primeTheory_extension {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ Δ : Set (Formula P α)} (hΔ_ne : Δ.Nonempty)
    (hΔ_or : ∀ D₁ ∈ Δ, ∀ D₂ ∈ Δ, Formula.or D₁ D₂ ∈ Δ)
    (hdisj : ∀ D ∈ Δ, ¬ IKmDerivable 𝒜 Γ D) :
    ∃ u : PrimeTheory P α 𝒜, Γ ⊆ u.carrier ∧ ∀ D ∈ Δ, D ∉ u.carrier := by
  let 𝒮 : Set (Set (Formula P α)) := {T | Γ ⊆ T ∧ ∀ D ∈ Δ, ¬ IKmDerivable 𝒜 T D}
  have hzorn : ∃ T, Γ ⊆ T ∧ Maximal (· ∈ 𝒮) T := by
    refine zorn_subset_nonempty 𝒮 ?_ Γ ⟨Set.Subset.rfl, hdisj⟩
    intro c hcS hchain ⟨T₀, hT₀⟩
    refine ⟨⋃₀ c, ⟨Set.Subset.trans (hcS hT₀).1 (Set.subset_sUnion_of_mem hT₀), ?_⟩,
      fun T hT => Set.subset_sUnion_of_mem hT⟩
    rintro D hD ⟨L, hL, hthm⟩
    rcases chain_fin_subset_mem hchain hT₀ L hL with ⟨T, hTc, hLT⟩
    exact (hcS hTc).2 D hD ⟨L, hLT, hthm⟩
  rcases hzorn with ⟨T, _, hTmax⟩
  have hTS : T ∈ 𝒮 := hTmax.prop
  have hclosed : ∀ A, IKmDerivable 𝒜 T A → A ∈ T := by
    intro A hA
    have hins : insert A T ∈ 𝒮 :=
      ⟨Set.Subset.trans hTS.1 (Set.subset_insert A T), fun D hD hder =>
        hTS.2 D hD (IKmDerivable.mp hA (ikmDerivable_insert_iff.mp hder))⟩
    exact (hTmax.eq_of_subset hins (Set.subset_insert A T)) ▸ Set.mem_insert A T
  have hbot : Formula.bot ∉ T := fun hbotT => by
    rcases hΔ_ne with ⟨D₀, hD₀⟩
    exact hTS.2 D₀ hD₀ (IKmDerivable.imp_trans_thm (IKmDerivable.of_mem hbotT) (.exFalso D₀))
  have hprime : ∀ A B, Formula.or A B ∈ T → A ∈ T ∨ B ∈ T := by
    intro A B hor; by_contra hnot; push Not at hnot; rcases hnot with ⟨hA, hB⟩
    have hA_ex : ∃ D₁ ∈ Δ, IKmDerivable 𝒜 (insert A T) D₁ := by
      by_contra hno; push Not at hno
      exact hA ((hTmax.eq_of_subset ⟨Set.Subset.trans hTS.1 (Set.subset_insert A T), hno⟩
        (Set.subset_insert A T)) ▸ Set.mem_insert A T)
    have hB_ex : ∃ D₂ ∈ Δ, IKmDerivable 𝒜 (insert B T) D₂ := by
      by_contra hno; push Not at hno
      exact hB ((hTmax.eq_of_subset ⟨Set.Subset.trans hTS.1 (Set.subset_insert B T), hno⟩
        (Set.subset_insert B T)) ▸ Set.mem_insert B T)
    rcases hA_ex with ⟨D₁, hD₁, hder₁⟩; rcases hB_ex with ⟨D₂, hD₂, hder₂⟩
    have himp₁ : IKmDerivable 𝒜 T (A.imp (D₁.or D₂)) :=
      ikmDerivable_insert_iff.mp
        (IKmDerivable.imp_trans_thm hder₁ (.orIntroL D₁ D₂))
    have himp₂ : IKmDerivable 𝒜 T (B.imp (D₁.or D₂)) :=
      ikmDerivable_insert_iff.mp
        (IKmDerivable.imp_trans_thm hder₂ (.orIntroR D₁ D₂))
    have horElim : IKmDerivable 𝒜 T ((A.or B).imp (D₁.or D₂)) :=
      IKmDerivable.mp himp₂ (IKmDerivable.imp_trans_thm himp₁ (.orElim A B (D₁.or D₂)))
    exact hTS.2 (D₁.or D₂) (hΔ_or D₁ hD₁ D₂ hD₂)
      (IKmDerivable.mp (IKmDerivable.of_mem hor) horElim)
  exact ⟨⟨T, hclosed, hbot, hprime⟩, hTS.1,
    fun D hD hDT => hTS.2 D hD (IKmDerivable.of_mem hDT)⟩

private theorem exists_primeTheory_of_not_derivable {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    {Γ : Set (Formula P α)} {A : Formula P α} (h : ¬ IKmDerivable 𝒜 Γ A) :
    ∃ u : PrimeTheory P α 𝒜, Γ ⊆ u.carrier ∧ A ∉ u.carrier := by
  rcases exists_primeTheory_extension (Δ := {D | IKmThm 𝒜 (D.imp A)}) ⟨A, IKmThm.imp_refl A⟩
      (fun _ h₁ _ h₂ => IKmThm.or_imp h₁ h₂)
      (fun _ hD hder => h (IKmDerivable.imp_trans_thm hder hD)) with
    ⟨u, hΓu, hdisj⟩
  exact ⟨u, hΓu, hdisj A (IKmThm.imp_refl A)⟩

private def unitBiRelModel (P α : Type*) : BiRelModel Unit P α where
  nonempty := ⟨()⟩
  rel _ _ _ := True
  val _ := ∅
  f1 _ _ _ _ _ _ := ⟨(), le_rfl, trivial⟩
  f2 _ _ _ _ _ _ := ⟨(), trivial, le_rfl⟩
  f3 _ _ _ := Iff.rfl
  val_mono _ _ _ := Set.Subset.rfl

private theorem unitBiRelModel_isExtModel {P α : Type*} (𝒜 : Set (AxiomSchema α)) :
    IsExtModel 𝒜 (unitBiRelModel P α) := by
  intro ax _; cases ax with
  | ser _ => exact fun _ => ⟨(), trivial⟩
  | ipa _ _ => exact fun _ _ _ => trivial

private instance {P α : Type*} {𝒜 : Set (AxiomSchema α)} :
    Nonempty (PrimeTheory P α 𝒜) := by
  have hnot : ¬ IKmDerivable 𝒜 (∅ : Set (Formula P α)) Formula.bot := fun hder =>
    ikmDerivable_sound (unitBiRelModel_isExtModel 𝒜) hder (w := ()) (by simp)
  rcases exists_primeTheory_of_not_derivable hnot with ⟨u, _, _⟩
  exact ⟨u⟩

private def canonRel {P α : Type*} {𝒜 : Set (AxiomSchema α)} (x : ModalChar α)
    (w u : PrimeTheory P α 𝒜) : Prop :=
  (∀ B, Formula.box x B ∈ w.carrier → B ∈ u.carrier) ∧
  (∀ B, B ∈ u.carrier → Formula.dia x B ∈ w.carrier)

private theorem PrimeTheory.top_mem {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : PrimeTheory P α 𝒜) : Formula.top ∈ w.carrier :=
  w.closed Formula.top (IKmDerivable.of_thm IKmThm.top_thm)

private theorem PrimeTheory.and_mem {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : PrimeTheory P α 𝒜) {A B : Formula P α}
    (hA : A ∈ w.carrier) (hB : B ∈ w.carrier) : A.and B ∈ w.carrier :=
  w.closed (A.and B) (IKmDerivable.mp (IKmDerivable.of_mem hB)
    (IKmDerivable.imp_trans_thm (IKmDerivable.of_mem hA) (.andIntro A B)))

private theorem PrimeTheory.mp_thm {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : PrimeTheory P α 𝒜) {A B : Formula P α}
    (hA : A ∈ w.carrier) (himp : IKmThm 𝒜 (A.imp B)) : B ∈ w.carrier :=
  w.closed B (IKmDerivable.imp_trans_thm (IKmDerivable.of_mem hA) himp)

private theorem PrimeTheory.listConj_mem {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : PrimeTheory P α 𝒜) :
    ∀ {L : List (Formula P α)}, (∀ B ∈ L, B ∈ w.carrier) → Formula.listConj L ∈ w.carrier
  | [], _ => w.top_mem
  | B :: _, hL =>
    w.and_mem (hL B List.mem_cons_self)
      (w.listConj_mem (fun C hC => hL C (List.mem_cons_of_mem B hC)))

private theorem PrimeTheory.box_listConj_mem {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : PrimeTheory P α 𝒜) (x : ModalChar α) {L : List (Formula P α)}
    (hL : ∀ B ∈ L, Formula.box x B ∈ w.carrier) :
    Formula.box x (Formula.listConj L) ∈ w.carrier := by
  refine w.mp_thm (w.listConj_mem ?_) (IKmThm.box_listConj x L)
  intro C hC; rcases List.mem_map.mp hC with ⟨B, hB, rfl⟩; exact hL B hB

private theorem exists_primeTheory_avoid_not_dia {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : PrimeTheory P α 𝒜) (x : ModalChar α) {Γ : Set (Formula P α)}
    (hdisj : ∀ C, IKmDerivable 𝒜 Γ C → C.dia x ∈ w.carrier) :
    ∃ u : PrimeTheory P α 𝒜, Γ ⊆ u.carrier ∧ ∀ C ∈ u.carrier, C.dia x ∈ w.carrier := by
  let Δ : Set (Formula P α) := {C | Formula.dia x C ∉ w.carrier}
  have hbotΔ : Formula.bot ∈ Δ := fun hdia => w.bot_not_mem (w.mp_thm hdia (.axA6 x))
  have hΔ_or : ∀ C₁ ∈ Δ, ∀ C₂ ∈ Δ, Formula.or C₁ C₂ ∈ Δ := fun C₁ hC₁ C₂ hC₂ hdia =>
    (w.prime _ _ (w.mp_thm hdia (IKmThm.and_left (.axA3 x C₁ C₂)))).elim hC₁ hC₂
  rcases exists_primeTheory_extension ⟨Formula.bot, hbotΔ⟩ hΔ_or
      (fun C hC hder => hC (hdisj C hder)) with ⟨u, hΓu, hdisj'⟩
  exact ⟨u, hΓu, fun C hCu => by_contra fun hnot => hdisj' C hnot hCu⟩

private theorem union_box_split {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (v w : PrimeTheory P α 𝒜) (x : ModalChar α) :
    ∀ L : List (Formula P α),
      (∀ C ∈ L, C ∈ v.carrier ∪ {B | Formula.box x B ∈ w.carrier}) →
      ∃ U V : Formula P α,
        Formula.box x U ∈ w.carrier ∧ V ∈ v.carrier ∧
        IKmThm 𝒜 ((U.and V).imp (Formula.listConj L))
  | [], _ =>
    ⟨Formula.top, Formula.top, w.closed _ (IKmDerivable.of_thm (.nec x IKmThm.top_thm)),
      v.top_mem, IKmThm.wk _ IKmThm.top_thm⟩
  | C :: L, hL => by
    rcases union_box_split v w x L (fun D hD => hL D (List.mem_cons_of_mem C hD)) with
      ⟨U, V, hU, hV, hthm⟩
    rcases hL C List.mem_cons_self with hCv | hCw
    · refine ⟨U, C.and V, hU, v.and_mem hCv hV, ?_⟩
      exact IKmThm.imp_and (IKmThm.imp_trans (.andElimR _ _) (.andElimL _ _))
        (IKmThm.imp_trans
          (IKmThm.imp_and (.andElimL _ _) (IKmThm.imp_trans (.andElimR _ _) (.andElimR _ _)))
          hthm)
    · refine ⟨C.and U, V, w.mp_thm (w.and_mem hCw hU) (IKmThm.box_and_imp x C U), hV, ?_⟩
      exact IKmThm.imp_and (IKmThm.imp_trans (.andElimL _ _) (.andElimL _ _))
        (IKmThm.imp_trans
          (IKmThm.imp_and (IKmThm.imp_trans (.andElimL _ _) (.andElimR _ _)) (.andElimR _ _))
          hthm)

private theorem canonRel_f3 {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (x : ModalChar α) (w u : PrimeTheory P α 𝒜) :
    canonRel x w u ↔ canonRel x.conv u w := by
  have aux : ∀ (y : ModalChar α) (w₁ u₁ : PrimeTheory P α 𝒜),
      canonRel y w₁ u₁ → canonRel y.conv u₁ w₁ := fun y w₁ u₁ h =>
    ⟨fun B hB => w₁.mp_thm (h.2 _ hB) (IKmThm.and_right (.axA7 y B)),
     fun B hB => h.1 _ (w₁.mp_thm hB (IKmThm.and_left (.axA7 y B)))⟩
  exact ⟨aux x w u, fun h => by simpa using aux x.conv u w h⟩

private theorem canonRel_f2 {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (x : ModalChar α) (w w' v : PrimeTheory P α 𝒜)
    (hww' : w ≤ w') (hrel : canonRel x w v) : ∃ v', canonRel x w' v' ∧ v ≤ v' := by
  rcases exists_primeTheory_avoid_not_dia w' x
      (Γ := v.carrier ∪ {B | Formula.box x B ∈ w'.carrier}) (by
    rintro C ⟨L, hL, hthm⟩
    rcases union_box_split v w' x L hL with ⟨U, V, hU, hV, hsplit⟩
    have hdiaUV : (U.and V).dia x ∈ w'.carrier :=
      w'.mp_thm (w'.and_mem hU (hww' (hrel.2 V hV))) (.axA5 x U V)
    exact w'.mp_thm hdiaUV (IKmThm.dia_mono x (IKmThm.imp_trans hsplit hthm))) with
    ⟨v', hΓv', hdia'⟩
  exact ⟨v', ⟨fun B hB => hΓv' (Or.inr hB), hdia'⟩, fun B hB => hΓv' (Or.inl hB)⟩

private theorem canonRel_f1 {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (x : ModalChar α) (w v v' : PrimeTheory P α 𝒜)
    (hrel : canonRel x w v) (hvv' : v ≤ v') : ∃ w', w ≤ w' ∧ canonRel x w' v' := by
  rcases canonRel_f2 x.conv v v' w hvv' ((canonRel_f3 x w v).mp hrel) with ⟨w', hrel'', hww'⟩
  exact ⟨w', hww', (canonRel_f3 x w' v').mpr hrel''⟩

private def canonModel (P α : Type*) (𝒜 : Set (AxiomSchema α)) :
    BiRelModel (PrimeTheory P α 𝒜) P α where
  nonempty := inferInstance
  rel := canonRel
  val w := {p | Formula.atom p ∈ w.carrier}
  f1 := canonRel_f1
  f2 := canonRel_f2
  f3 := canonRel_f3
  val_mono _ _ hwu _ hp := hwu hp

private theorem union_dia_split {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w v : PrimeTheory P α 𝒜) (x : ModalChar α) :
    ∀ L : List (Formula P α),
      (∀ C ∈ L, C ∈ w.carrier ∪ {E | ∃ D ∈ v.carrier, E = Formula.dia x D}) →
      ∃ W_f : Formula P α, ∃ D ∈ v.carrier,
        W_f ∈ w.carrier ∧ IKmThm 𝒜 ((W_f.and (D.dia x)).imp (Formula.listConj L))
  | [], _ => ⟨Formula.top, Formula.top, v.top_mem, w.top_mem, IKmThm.wk _ IKmThm.top_thm⟩
  | C :: L, hL => by
    rcases union_dia_split w v x L (fun E hE => hL E (List.mem_cons_of_mem C hE)) with
      ⟨W_f, D, hDv, hWw, hthm⟩
    rcases hL C List.mem_cons_self with hCw | ⟨D₀, hD₀v, rfl⟩
    · refine ⟨C.and W_f, D, hDv, w.and_mem hCw hWw, ?_⟩
      exact IKmThm.imp_and (IKmThm.imp_trans (.andElimL _ _) (.andElimL _ _))
        (IKmThm.imp_trans
          (IKmThm.imp_and (IKmThm.imp_trans (.andElimL _ _) (.andElimR _ _)) (.andElimR _ _))
          hthm)
    · refine ⟨W_f, D₀.and D, v.and_mem hD₀v hDv, hWw, ?_⟩
      exact IKmThm.imp_and
        (IKmThm.imp_trans (.andElimR _ _) (IKmThm.dia_mono x (.andElimL D₀ D)))
        (IKmThm.imp_trans
          (IKmThm.imp_and (.andElimL _ _)
            (IKmThm.imp_trans (.andElimR _ _) (IKmThm.dia_mono x (.andElimR D₀ D))))
          hthm)

private theorem forces_canonModel_iff {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (w : PrimeTheory P α 𝒜) (A : Formula P α) :
    Forces (canonModel P α 𝒜) w A ↔ A ∈ w.carrier := by
  induction A generalizing w with
  | atom _ => rfl
  | bot => simp [w.bot_not_mem]
  | or A B ihA ihB =>
    simp only [forces_or, ihA, ihB]
    exact ⟨fun h => h.elim (fun hA => w.mp_thm hA (.orIntroL A B))
      (fun hB => w.mp_thm hB (.orIntroR A B)), w.prime A B⟩
  | and A B ihA ihB =>
    simp only [forces_and, ihA, ihB]
    exact ⟨fun ⟨hA, hB⟩ => w.and_mem hA hB,
      fun hAB => ⟨w.mp_thm hAB (.andElimL A B), w.mp_thm hAB (.andElimR A B)⟩⟩
  | imp A B ihA ihB =>
    simp only [forces_imp, ihA, ihB]
    refine ⟨fun h => by_contra fun hnot => ?_, fun hAB w' hww' hAw' =>
      w'.closed B (IKmDerivable.mp (IKmDerivable.of_mem hAw') (IKmDerivable.of_mem (hww' hAB)))⟩
    have hnder : ¬ IKmDerivable 𝒜 (insert A w.carrier) B := fun hder =>
      hnot (w.closed (A.imp B) (ikmDerivable_insert_iff.mp hder))
    rcases exists_primeTheory_of_not_derivable hnder with ⟨w', hsub, hBw'⟩
    exact hBw' (h w' (fun C hC => hsub (Set.mem_insert_of_mem A hC))
      (hsub (Set.mem_insert A w.carrier)))
  | dia x A ih =>
    simp only [forces_dia, ih]
    refine ⟨fun ⟨v, hrel, hAv⟩ => hrel.2 A hAv, fun hdiaA => ?_⟩
    rcases exists_primeTheory_avoid_not_dia w x
        (Γ := insert A {B | Formula.box x B ∈ w.carrier}) (by
      rintro C ⟨L, hL, hthm⟩
      rcases listConj_insert_split L hL with ⟨L', hL', hsplit⟩
      have hdiaAnd : ((Formula.listConj L').and A).dia x ∈ w.carrier :=
        w.mp_thm (w.and_mem (w.box_listConj_mem x hL') hdiaA) (.axA5 x (Formula.listConj L') A)
      have hcomm : IKmThm 𝒜 (((Formula.listConj L').and A).imp (A.and (Formula.listConj L'))) :=
        IKmThm.imp_and (.andElimR _ _) (.andElimL _ _)
      exact w.mp_thm hdiaAnd
        (IKmThm.dia_mono x (IKmThm.imp_trans hcomm (IKmThm.imp_trans hsplit hthm)))) with
      ⟨v, hΓv, hdia'⟩
    exact ⟨v, ⟨fun B hB => hΓv (Set.mem_insert_of_mem A hB), hdia'⟩, hΓv (Set.mem_insert A _)⟩
  | box x A ih =>
    simp only [forces_box, ih]
    refine ⟨fun h => by_contra fun hnot => ?_, fun hbox w' v' hww' hrel => hrel.1 A (hww' hbox)⟩
    have hnder : ¬ IKmDerivable 𝒜 {X | Formula.box x X ∈ w.carrier} A := fun ⟨L, hL, hthm⟩ =>
      hnot (w.mp_thm (w.box_listConj_mem x hL) (IKmThm.box_mono x hthm))
    rcases exists_primeTheory_of_not_derivable hnder with ⟨v', hbox_v', hAv'⟩
    let Γ₁ : Set (Formula P α) := w.carrier ∪ {E | ∃ D ∈ v'.carrier, E = Formula.dia x D}
    let Δ₁ : Set (Formula P α) := {E | ∃ B ∉ v'.carrier, IKmThm 𝒜 (E.imp (B.box x))}
    have hΔ₁_or : ∀ E₁ ∈ Δ₁, ∀ E₂ ∈ Δ₁, Formula.or E₁ E₂ ∈ Δ₁ := by
      rintro E₁ ⟨B₁, hB₁, h₁⟩ E₂ ⟨B₂, hB₂, h₂⟩
      exact ⟨B₁.or B₂, fun hor => (v'.prime B₁ B₂ hor).elim hB₁ hB₂,
        IKmThm.or_imp (IKmThm.imp_trans h₁ (IKmThm.box_mono x (.orIntroL B₁ B₂)))
          (IKmThm.imp_trans h₂ (IKmThm.box_mono x (.orIntroR B₁ B₂)))⟩
    have hdisj₁ : ∀ E ∈ Δ₁, ¬ IKmDerivable 𝒜 Γ₁ E := by
      rintro E ⟨B, hBv', hEB⟩ ⟨L, hL, hthm⟩
      rcases union_dia_split w v' x L hL with ⟨W_f, D, hDv', hWw, hsplit⟩
      have hdia_imp_box : (D.dia x).imp (B.box x) ∈ w.carrier :=
        w.mp_thm hWw (IKmThm.curry (IKmThm.imp_trans hsplit (IKmThm.imp_trans hthm hEB)))
      have himp_v' : D.imp B ∈ v'.carrier :=
        hbox_v' (w.mp_thm hdia_imp_box (.axA8 x D B))
      exact hBv' (v'.closed B
        (IKmDerivable.mp (IKmDerivable.of_mem hDv') (IKmDerivable.of_mem himp_v')))
    have hΔ₁_ne : Δ₁.Nonempty := ⟨A.box x, ⟨A, hAv', IKmThm.imp_refl _⟩⟩
    rcases exists_primeTheory_extension hΔ₁_ne hΔ₁_or hdisj₁ with
      ⟨w', hΓ₁w', hdisj₁'⟩
    refine hAv' (h w' v' (fun C hC => hΓ₁w' (Or.inl hC)) ⟨?_, ?_⟩)
    · exact fun B hBw' => by_contra fun hBnot =>
        hdisj₁' (B.box x) ⟨B, hBnot, IKmThm.imp_refl _⟩ hBw'
    · exact fun D hDv' => hΓ₁w' (Or.inr ⟨D, hDv', rfl⟩)

private theorem canonModel_relStr_prop {P α : Type*} {𝒜 : Set (AxiomSchema α)}
    (s : List (ModalChar α)) {w u : PrimeTheory P α 𝒜}
    (hrel : (canonModel P α 𝒜).relStr s w u) :
    (∀ B, Formula.boxStr s B ∈ w.carrier → B ∈ u.carrier) ∧
    (∀ B, B ∈ u.carrier → Formula.diaStr s B ∈ w.carrier) := by
  induction s generalizing w u with
  | nil => cases hrel; exact ⟨fun _ h => h, fun _ h => h⟩
  | cons x s ih =>
    rcases hrel with ⟨v, hwv, hvu⟩; rcases ih hvu with ⟨ihBox, ihDia⟩
    exact ⟨fun B hB => ihBox B (hwv.1 (Formula.boxStr s B) hB),
      fun B hB => hwv.2 (Formula.diaStr s B) (ihDia B hB)⟩

private theorem canonModel_isExtModel (P α : Type*) (𝒜 : Set (AxiomSchema α)) :
    IsExtModel 𝒜 (canonModel P α 𝒜) := by
  intro ax hax; cases ax with
  | ser x =>
    intro w
    rcases exists_primeTheory_avoid_not_dia w x (Γ := {B | Formula.box x B ∈ w.carrier}) (by
      rintro C ⟨L, hL, hthm⟩
      exact w.mp_thm (w.mp_thm (w.box_listConj_mem x hL) (IKmThm.box_mono x hthm))
        (.axExt hax C)) with ⟨u, hΓu, hdia'⟩
    exact ⟨u, hΓu, hdia'⟩
  | ipa s x =>
    intro w u hrelS
    rcases canonModel_relStr_prop s hrelS with ⟨hBoxS, hDiaS⟩
    exact ⟨fun B hB => hBoxS B (w.mp_thm hB (IKmThm.and_right (.axExt hax B))),
      fun B hB => w.mp_thm (hDiaS B hB) (IKmThm.and_left (.axExt hax B))⟩

/-- Strong soundness and completeness of $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ with
respect to bi-relational $(\Sigma, \mathcal{A})$-models:
$\mathscr{A} \vdash_{\mathcal{A}}^{\Sigma} A$ if and only if
$\mathscr{A} \Vdash_{\mathcal{A}}^{\Sigma} A$. -/
theorem ikmDerivable_iff_semEntails {P : Type u} {α : Type v}
    {𝒜 : Set (AxiomSchema α)} {Γ : Set (Formula P α)} {A : Formula P α} :
    IKmDerivable 𝒜 Γ A ↔ SemEntails 𝒜 Γ A := by
  refine ⟨fun h W _ M hM w hw => ikmDerivable_sound hM h hw, fun h => by_contra fun hnot => ?_⟩
  rcases exists_primeTheory_of_not_derivable hnot with ⟨w, hΓw, hAw⟩
  exact hAw ((forces_canonModel_iff w A).mp
    (h (PrimeTheory P α 𝒜) (canonModel P α 𝒜) (canonModel_isExtModel P α 𝒜) w
      fun B hB => (forces_canonModel_iff w B).mpr (hΓw hB)))

/-- Soundness and completeness of $\mathcal{H}\mathsf{IK_m}(\Sigma, \mathcal{A})$ for theoremhood:
$\vdash_{\mathcal{A}}^{\Sigma} A$ if and only if $\Vdash_{\mathcal{A}}^{\Sigma} A$. -/
theorem ikmThm_iff_valid {P : Type u} {α : Type v}
    {𝒜 : Set (AxiomSchema α)} {A : Formula P α} :
    IKmThm 𝒜 A ↔ Valid 𝒜 A := by
  refine ⟨fun h W _ M hM => ikmThm_sound hM h, fun h => ?_⟩
  have hsem : SemEntails 𝒜 (∅ : Set (Formula P α)) A := fun W _ M hM w _ => h W M hM w
  rcases ikmDerivable_iff_semEntails.mpr hsem with ⟨L, hL, hthm⟩
  cases L with
  | nil => exact .mp IKmThm.top_thm hthm
  | cons B _ => exact False.elim (hL B List.mem_cons_self)

end Papers.arxiv_2210_17139
