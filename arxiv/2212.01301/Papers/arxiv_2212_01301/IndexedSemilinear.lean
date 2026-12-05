module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oscar H. Ibarra, Ian McQuillan,
   "Semilinearity of Families of Languages", arXiv:2212.01301, https://arxiv.org/abs/2212.01301,
   DOI: https://doi.org/10.1142/S0129054120420095. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01301.IndexedIRLIN

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic

/-!
# Semilinearity of Uncontrolled Finite-Index Indexed Languages (`UFIN`)

This module proves that every uncontrolled finite-index indexed language (`UFIN`,
`main.tex:460, 1166, 1177`) is letter-equivalent to a context-free language via the cohort CFG
construction `cfgOfUfin G r`, and hence is semilinear (`isSemilinearFamily_ufinFamily`,
`isSemilinearFamily_ilinFamily`, `isSemilinearFamily_irlinFamily`).

## Main results

- `Papers.arxiv_2212_01301.isSemilinear_of_uncontrolledIndex`: every uncontrolled index-`r`
  indexed grammar generates a semilinear language.
- `Papers.arxiv_2212_01301.isSemilinearFamily_ufinFamily`: `ufinFamily` is semilinear.
- `Papers.arxiv_2212_01301.isSemilinearFamily_ilinFamily`: `ilinFamily` is semilinear.
- `Papers.arxiv_2212_01301.isSemilinearFamily_irlinFamily`: `irlinFamily` is semilinear.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section UFINSemilinear

/-- Bounded-size list of nonterminals sharing the same index stack. -/
@[ext]
structure UfinCohort (V : Type) (r : ℕ) : Type where
  /-- List of nonterminals in the cohort. -/
  val : List V
  /-- Cohort size bound. -/
  length_le : val.length ≤ r
  deriving DecidableEq

private abbrev Cohort (V : Type) (r : ℕ) := UfinCohort V r

instance instFiniteUfinCohort {V : Type} {r : ℕ} [Finite V] : Finite (UfinCohort V r) := by
  let f : UfinCohort V r → Σ m : Fin (r + 1), Fin m.1 → V :=
    fun c => ⟨⟨c.1.length, Nat.lt_succ_of_le c.2⟩, fun j => c.1[j.1]'(j.2)⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply UfinCohort.ext
    have hlen : x.1.length = y.1.length := by
      have := congrArg (fun p => p.1.1) h; exact this
    refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
    have h1 : ∀ (m₁ m₂ : Fin (r + 1)) (g₁ : Fin m₁.1 → V) (g₂ : Fin m₂.1 → V),
        (⟨m₁, g₁⟩ : Σ m : Fin (r + 1), Fin m.1 → V) = ⟨m₂, g₂⟩ →
        ∀ (i : ℕ) (h₁ : i < m₁.1) (h₂ : i < m₂.1), g₁ ⟨i, h₁⟩ = g₂ ⟨i, h₂⟩ := by
      rintro m₁ _ g₁ g₂ hEq i h₁ h₂
      cases hEq; rfl
    exact h1 _ _ _ _ h i hi₁ hi₂
  exact Finite.of_injective f hinj

/-- Nonterminal of the Parikh-equivalent CFG `cfgOfUfin G r`. -/
inductive UfinNT (V I : Type) (r : ℕ) : Type
  | top (M : UfinCohort V r)
  | box (f : I) (M N : UfinCohort V r)
  deriving DecidableEq

instance instFiniteUfinNT {V I : Type} {r : ℕ} [Finite V] [Finite I] :
    Finite (UfinNT V I r) := by
  let f : UfinNT V I r → UfinCohort V r ⊕ (I × UfinCohort V r × UfinCohort V r)
    | .top M => Sum.inl M
    | .box idx M N => Sum.inr (idx, M, N)
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h <;> simp_all
  exact Finite.of_injective f hinj

private def cohortForm {V I α : Type} (σ : List I) (M : List V) : IndexedForm V I α :=
  M.map fun A => Sum.inl (A, σ)

@[simp]
private lemma cohortForm_nil {V I α : Type} (σ : List I) :
    cohortForm (α := α) σ ([] : List V) = [] := rfl

@[simp]
private lemma cohortForm_cons {V I α : Type} (σ : List I) (A : V) (M : List V) :
    cohortForm (α := α) σ (A :: M) = Sum.inl (A, σ) :: cohortForm σ M := rfl

@[simp]
private lemma cohortForm_append {V I α : Type} (σ : List I) (M₁ M₂ : List V) :
    cohortForm (α := α) σ (M₁ ++ M₂) = cohortForm σ M₁ ++ cohortForm σ M₂ := by
  simp [cohortForm]

@[simp]
private lemma formVars_cohortForm {V I α : Type} (σ : List I) (M : List V) :
    formVars (cohortForm (α := α) σ M) = M.length := by
  induction M with
  | nil => simp [cohortForm]
  | cons A M ih => simp [ih]

private lemma attachIdx_perm_terms_vars {V I α : Type} (σ : List I) (rhs : List (V ⊕ α)) :
    (attachIdx σ rhs).Perm ((rhsTerms rhs).map Sum.inr ++ cohortForm σ (rhsVars rhs)) := by
  induction rhs with
  | nil => exact List.Perm.refl []
  | cons x rhs ih =>
    cases x with
    | inl C =>
      simp only [attachIdx_cons_inl, rhsTerms_cons_inl, rhsVars_cons_inl, cohortForm_cons]
      exact (ih.cons _).trans List.perm_middle.symm
    | inr a =>
      simp only [attachIdx_cons_inr, rhsTerms_cons_inr, rhsVars_cons_inr, List.map_cons,
        List.cons_append]
      exact ih.cons _

private lemma parikh_eq_of_perm {α : Type} {w₁ w₂ : List α} (h : w₁.Perm w₂) :
    parikh w₁ = parikh w₂ := by
  induction h with
  | nil => rfl
  | @cons a l₁ l₂ _ ih =>
    change parikh ([a] ++ l₁) = parikh ([a] ++ l₂)
    rw [parikh_append, parikh_append, ih]
  | swap a b l =>
    change parikh ([b] ++ ([a] ++ l)) = parikh ([a] ++ ([b] ++ l))
    rw [parikh_append, parikh_append, parikh_append, parikh_append]
    abel
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma perm_map_inr_iff {V I α : Type} {s : IndexedForm V I α} {w : List α}
    (h : s.Perm (w.map Sum.inr)) : ∃ w' : List α, s = w'.map Sum.inr ∧ w'.Perm w := by
  have hall : ∀ x ∈ s, ∃ a : α, x = Sum.inr a := by
    intro x hx
    rcases List.mem_map.mp (h.subset hx) with ⟨a, _, rfl⟩
    exact ⟨a, rfl⟩
  let w' : List α := s.filterMap fun | Sum.inl _ => none | Sum.inr a => some a
  have hs_eq : s = w'.map Sum.inr := by
    dsimp only [w']
    clear h
    induction s with
    | nil => rfl
    | cons x s ih =>
      obtain ⟨a, rfl⟩ := hall x List.mem_cons_self
      change Sum.inr a :: s = Sum.inr a :: _
      congr 1
      exact ih fun y hy => hall y (List.mem_cons_of_mem _ hy)
  refine ⟨w', hs_eq, ?_⟩
  rw [hs_eq] at h
  have hfm := h.filterMap (fun | Sum.inl _ => none | Sum.inr a => some a)
  have hfm_map : ∀ u : List α,
      (u.map (Sum.inr : α → (V × List I) ⊕ α)).filterMap
        (fun | Sum.inl _ => none | Sum.inr a => some a) = u := by
    intro u; induction u with | nil => rfl | cons a u ih => simp [ih]
  rw [hfm_map, hfm_map] at hfm
  exact hfm

/-! #### Derivation Trees and Forests for Indexed Grammars -/

mutual
  private inductive ITree {V I α : Type} (G : IndexedGrammar V I α) :
      V → List I → List α → Type
    | copy {A σ rhs w} : (A, rhs) ∈ G.copyRules → IForest G σ rhs w → ITree G A σ w
    | push {A B f σ w} : (A, B, f) ∈ G.pushRules → ITree G B (f :: σ) w → ITree G A σ w
    | pop {A f σ rhs w} : (A, f, rhs) ∈ G.popRules → IForest G σ rhs w → ITree G A (f :: σ) w

  private inductive IForest {V I α : Type} (G : IndexedGrammar V I α) :
      List I → List (V ⊕ α) → List α → Type
    | nil (σ : List I) : IForest G σ [] []
    | consTerm {σ a rhs w} : IForest G σ rhs w → IForest G σ (Sum.inr a :: rhs) (a :: w)
    | consVar {σ C rhs w₁ w₂} : ITree G C σ w₁ → IForest G σ rhs w₂ →
        IForest G σ (Sum.inl C :: rhs) (w₁ ++ w₂)
end

mutual
  private def ITree.size {V I α : Type} {G : IndexedGrammar V I α} :
      ∀ {A σ w}, ITree G A σ w → ℕ
    | _, _, _, .copy _ ch => ch.size + 1
    | _, _, _, .push _ t => t.size + 1
    | _, _, _, .pop _ ch => ch.size + 1

  private def IForest.size {V I α : Type} {G : IndexedGrammar V I α} :
      ∀ {σ rhs w}, IForest G σ rhs w → ℕ
    | _, _, _, .nil _ => 0
    | _, _, _, .consTerm ch => ch.size
    | _, _, _, .consVar t ch => t.size + ch.size
end

/-- Forest of `ITree`s attached to an arbitrary sentential form `s`. -/
private inductive FormForest {V I α : Type} (G : IndexedGrammar V I α) :
    IndexedForm V I α → List α → Type
  | nil : FormForest G [] []
  | consTerm {a s w} : FormForest G s w → FormForest G (Sum.inr a :: s) (a :: w)
  | consVar {A σ s w₁ w₂} : ITree G A σ w₁ → FormForest G s w₂ →
      FormForest G (Sum.inl (A, σ) :: s) (w₁ ++ w₂)

private def FormForest.append {V I α : Type} {G : IndexedGrammar V I α} :
    ∀ {s₁ s₂ w₁ w₂}, FormForest G s₁ w₁ → FormForest G s₂ w₂ →
      FormForest G (s₁ ++ s₂) (w₁ ++ w₂)
  | _, _, _, _, .nil, f₂ => f₂
  | _, _, _, _, .consTerm f₁, f₂ => .consTerm (f₁.append f₂)
  | _, _, _, _, .consVar t f₁, f₂ => by
      simpa [List.append_assoc] using FormForest.consVar t (f₁.append f₂)

private def IForest.toFormForest {V I α : Type} {G : IndexedGrammar V I α} :
    ∀ {σ rhs w}, IForest G σ rhs w → FormForest G (attachIdx σ rhs) w
  | _, _, _, .nil _ => .nil
  | _, _, _, .consTerm ch => .consTerm ch.toFormForest
  | _, _, _, .consVar t ch => .consVar t ch.toFormForest

private def formForest_of_terms {V I α : Type} (G : IndexedGrammar V I α) :
    ∀ (w : List α), FormForest G (w.map Sum.inr) w
  | [] => .nil
  | _ :: w => .consTerm (formForest_of_terms G w)

private def formForest_split_append {V I α : Type} {G : IndexedGrammar V I α} :
    ∀ {s₁ s₂ w}, FormForest G (s₁ ++ s₂) w →
      Σ w₁ w₂, PLift (w = w₁ ++ w₂) × FormForest G s₁ w₁ × FormForest G s₂ w₂
  | [], _, w, f => ⟨[], w, ⟨rfl⟩, .nil, f⟩
  | Sum.inr a :: s₁, s₂, _, .consTerm f =>
      let ⟨w₁, w₂, ⟨heq⟩, f₁, f₂⟩ := formForest_split_append f
      ⟨a :: w₁, w₂, ⟨by simp [heq]⟩, .consTerm f₁, f₂⟩
  | Sum.inl (A, σ) :: s₁, s₂, _, .consVar t f =>
      let ⟨w₁, w₂, ⟨heq⟩, f₁, f₂⟩ := formForest_split_append f
      ⟨_ ++ w₁, w₂, ⟨by simp [heq, List.append_assoc]⟩, .consVar t f₁, f₂⟩

private lemma formForest_of_step {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ : IndexedForm V I α} (hs : G.Step s₁ s₂) :
    ∀ {w}, FormForest G s₂ w → Nonempty (FormForest G s₁ w) := by
  intro w f
  cases hs with
  | @copy pre post A σ rhs htr =>
    obtain ⟨w_pre, w_rest, ⟨heq1⟩, f_pre, f_rest⟩ :=
      formForest_split_append (s₁ := pre) (s₂ := attachIdx σ rhs ++ post)
        (by simpa [List.append_assoc] using f)
    obtain ⟨w_mid, w_post, ⟨heq2⟩, f_mid, f_post⟩ :=
      formForest_split_append (s₁ := attachIdx σ rhs) (s₂ := post) f_rest
    have hIF : ∀ (r : List (V ⊕ α)) (wm : List α),
        FormForest G (attachIdx σ r) wm → Nonempty (IForest G σ r wm) := by
      intro r
      induction r with
      | nil =>
        intro wm fm; cases fm; exact ⟨.nil σ⟩
      | cons x r ihr =>
        intro wm fm
        cases x with
        | inl C =>
          cases fm with
          | consVar t fm' =>
            obtain ⟨ch⟩ := ihr _ fm'
            exact ⟨.consVar t ch⟩
        | inr a =>
          cases fm with
          | consTerm fm' =>
            obtain ⟨ch⟩ := ihr _ fm'
            exact ⟨.consTerm ch⟩
    obtain ⟨ch⟩ := hIF rhs w_mid f_mid
    have hw : w = w_pre ++ (w_mid ++ w_post) := by rw [heq1, heq2]
    rw [hw]
    exact ⟨f_pre.append (.consVar (.copy htr ch) f_post)⟩
  | @push pre post A B fIdx σ htr =>
    obtain ⟨w_pre, w_rest, ⟨heq1⟩, f_pre, f_rest⟩ :=
      formForest_split_append (s₁ := pre) (s₂ := Sum.inl (B, fIdx :: σ) :: post) f
    cases f_rest with
    | consVar t f_post =>
      rw [heq1]
      exact ⟨f_pre.append (.consVar (.push htr t) f_post)⟩
  | @pop pre post A fIdx σ rhs htr =>
    obtain ⟨w_pre, w_rest, ⟨heq1⟩, f_pre, f_rest⟩ :=
      formForest_split_append (s₁ := pre) (s₂ := attachIdx σ rhs ++ post)
        (by simpa [List.append_assoc] using f)
    obtain ⟨w_mid, w_post, ⟨heq2⟩, f_mid, f_post⟩ :=
      formForest_split_append (s₁ := attachIdx σ rhs) (s₂ := post) f_rest
    have hIF : ∀ (r : List (V ⊕ α)) (wm : List α),
        FormForest G (attachIdx σ r) wm → Nonempty (IForest G σ r wm) := by
      intro r
      induction r with
      | nil =>
        intro wm fm; cases fm; exact ⟨.nil σ⟩
      | cons x r ihr =>
        intro wm fm
        cases x with
        | inl C =>
          cases fm with
          | consVar t fm' =>
            obtain ⟨ch⟩ := ihr _ fm'
            exact ⟨.consVar t ch⟩
        | inr a =>
          cases fm with
          | consTerm fm' =>
            obtain ⟨ch⟩ := ihr _ fm'
            exact ⟨.consTerm ch⟩
    obtain ⟨ch⟩ := hIF rhs w_mid f_mid
    have hw : w = w_pre ++ (w_mid ++ w_post) := by rw [heq1, heq2]
    rw [hw]
    exact ⟨f_pre.append (.consVar (.pop htr ch) f_post)⟩

private lemma exists_iTree_of_derives {V I α : Type} {G : IndexedGrammar V I α}
    {A : V} {σ : List I} {w : List α} (h : G.Derives [Sum.inl (A, σ)] (w.map Sum.inr)) :
    Nonempty (ITree G A σ w) := by
  have hF : ∀ {s₁ s₂}, G.Derives s₁ s₂ → Nonempty (FormForest G s₂ w) →
      Nonempty (FormForest G s₁ w) := by
    intro s₁ s₂ hd hf
    refine hd.head_induction_on (P := fun s₁ => Nonempty (FormForest G s₁ w)) hf ?_
    intro _ _ hs _ ih
    obtain ⟨f⟩ := ih
    exact formForest_of_step hs f
  obtain ⟨f⟩ := hF h ⟨formForest_of_terms G w⟩
  cases f with
  | consVar t rest =>
    cases rest with
    | nil => exact ⟨by simpa using t⟩

/-- Forest of `ITree`s attached to a cohort `M : List V` all at stack `τ : List I`. -/
private inductive CohortForest {V I α : Type} (G : IndexedGrammar V I α) (τ : List I) :
    List V → List α → Type
  | nil : CohortForest G τ [] []
  | cons {A M w₁ w₂} : ITree G A τ w₁ → CohortForest G τ M w₂ →
      CohortForest G τ (A :: M) (w₁ ++ w₂)

private def CohortForest.size {V I α : Type} {G : IndexedGrammar V I α} {τ : List I} :
    ∀ {M w}, CohortForest G τ M w → ℕ
  | _, _, .nil => 0
  | _, _, .cons t F => t.size + F.size

private def CohortForest.castYield {V I α : Type} {G : IndexedGrammar V I α} {τ : List I}
    {M : List V} {w₁ w₂ : List α} (h : w₁ = w₂) (F : CohortForest G τ M w₁) :
    CohortForest G τ M w₂ := h ▸ F

private lemma CohortForest.size_castYield {V I α : Type} {G : IndexedGrammar V I α} {τ : List I}
    {M : List V} {w₁ w₂ : List α} (h : w₁ = w₂) (F : CohortForest G τ M w₁) :
    (F.castYield h).size = F.size := by subst h; rfl

private def CohortForest.append {V I α : Type} {G : IndexedGrammar V I α} {τ : List I} :
    ∀ {M₁ M₂ w₁ w₂}, CohortForest G τ M₁ w₁ → CohortForest G τ M₂ w₂ →
      CohortForest G τ (M₁ ++ M₂) (w₁ ++ w₂)
  | _, _, _, _, .nil, F₂ => F₂
  | _, _, _, _, .cons t F₁, F₂ =>
      (CohortForest.cons t (F₁.append F₂)).castYield (List.append_assoc _ _ _).symm

private lemma CohortForest.size_append {V I α : Type} {G : IndexedGrammar V I α} {τ : List I} :
    ∀ {M₁ M₂ w₁ w₂} (F₁ : CohortForest G τ M₁ w₁) (F₂ : CohortForest G τ M₂ w₂),
      (F₁.append F₂).size = F₁.size + F₂.size
  | _, _, _, _, .nil, _ => by simp [CohortForest.append, CohortForest.size]
  | _, _, _, _, .cons t F₁, F₂ => by
      simp only [CohortForest.append, CohortForest.size_castYield, CohortForest.size,
        CohortForest.size_append F₁ F₂]
      omega

private def IForest.toCohort {V I α : Type} {G : IndexedGrammar V I α} :
    ∀ {σ rhs w}, IForest G σ rhs w →
      Σ w_v, CohortForest G σ (rhsVars rhs) w_v ×
        PLift (parikh (rhsTerms rhs) + parikh w_v = parikh w)
  | _, _, _, .nil _ => ⟨[], .nil, ⟨by simp⟩⟩
  | _, _, _, @IForest.consTerm _ _ _ _ _ a rhs w ch =>
      let ⟨w_v, F, ⟨hpar⟩⟩ := ch.toCohort
      ⟨w_v, F, ⟨by
        simp only [rhsTerms_cons_inr]
        change parikh ([a] ++ rhsTerms rhs) + parikh w_v = parikh ([a] ++ w)
        rw [parikh_append, parikh_append, add_assoc, hpar]⟩⟩
  | _, _, _, @IForest.consVar _ _ _ _ _ C rhs w₁ w₂ t ch =>
      let ⟨w_v, F, ⟨hpar⟩⟩ := ch.toCohort
      ⟨w₁ ++ w_v, .cons t F, ⟨by
        simp only [rhsTerms_cons_inl]
        rw [parikh_append, parikh_append, ← hpar]; abel⟩⟩

private lemma IForest.size_toCohort {V I α : Type} {G : IndexedGrammar V I α} :
    ∀ {σ rhs w} (ch : IForest G σ rhs w), ch.toCohort.2.1.size = ch.size
  | _, _, _, .nil _ => rfl
  | _, _, _, .consTerm ch => IForest.size_toCohort ch
  | _, _, _, .consVar t ch => by
      change t.size + ch.toCohort.2.1.size = t.size + ch.size
      rw [IForest.size_toCohort ch]

mutual
  private lemma iTree_to_derives_aux {V I α : Type} {G : IndexedGrammar V I α} :
      ∀ {A σ w}, ITree G A σ w → G.Derives [Sum.inl (A, σ)] (w.map Sum.inr)
    | _, _, _, .copy htr ch =>
        (IndexedGrammar.Derives.single
          (by simpa using IndexedGrammar.Step.copy (G := G) (pre := []) (post := []) htr)).trans
          (iForest_to_derives_aux ch)
    | _, _, _, .push htr t =>
        (IndexedGrammar.Derives.single
          (IndexedGrammar.Step.push (G := G) (pre := []) (post := []) htr)).trans
          (iTree_to_derives_aux t)
    | _, _, _, .pop htr ch =>
        (IndexedGrammar.Derives.single
          (by simpa using IndexedGrammar.Step.pop (G := G) (pre := []) (post := []) htr)).trans
          (iForest_to_derives_aux ch)

  private lemma iForest_to_derives_aux {V I α : Type} {G : IndexedGrammar V I α} :
      ∀ {σ rhs w}, IForest G σ rhs w → G.Derives (attachIdx σ rhs) (w.map Sum.inr)
    | _, _, _, .nil _ => .refl _
    | _, _, _, .consTerm ch => by
        simpa using (iForest_to_derives_aux ch).append_left [Sum.inr _]
    | _, _, _, @IForest.consVar _ _ _ _ σ _ rhs w₁ _ t ch => by
        have h1 := (iTree_to_derives_aux t).append_right (attachIdx σ rhs)
        have h2 := (iForest_to_derives_aux ch).append_left (w₁.map Sum.inr)
        simpa [List.map_append] using h1.trans h2
end

private lemma iTree_to_derives {V I α : Type} {G : IndexedGrammar V I α} :
    (∀ {A σ w}, ITree G A σ w → G.Derives [Sum.inl (A, σ)] (w.map Sum.inr)) ∧
    (∀ {σ rhs w}, IForest G σ rhs w → G.Derives (attachIdx σ rhs) (w.map Sum.inr)) :=
  ⟨fun t => iTree_to_derives_aux t, fun ch => iForest_to_derives_aux ch⟩

private lemma cohortForest_to_derives {V I α : Type} {G : IndexedGrammar V I α} {τ : List I}
    {M : List V} {w : List α} (F : CohortForest G τ M w) :
    G.Derives (cohortForm τ M) (w.map Sum.inr) := by
  induction F with
  | nil => exact .refl _
  | @cons A M w₁ w₂ t F' ih =>
    have h1 := (iTree_to_derives.1 t).append_right (cohortForm τ M)
    have h2 := ih.append_left (w₁.map Sum.inr)
    simpa [List.map_append] using h1.trans h2

/-! #### Cohort CFG `cfgOfUfin G r` and Semilinearity of `UFIN` -/

/-- Rule set of the Parikh-equivalent context-free grammar `cfgOfUfin G r hr`. -/
@[expose]
noncomputable def cfgOfUfinRules {V I α : Type} [Finite V] [Finite I]
    (G : IndexedGrammar V I α) (r : ℕ) (hr : 1 ≤ r) :
    Finset (ContextFreeRule α (UfinNT V I r)) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (UfinCohort V r) := Fintype.ofFinite (UfinCohort V r)
  let mkR : UfinNT V I r → List (Symbol α (UfinNT V I r)) →
      ContextFreeRule α (UfinNT V I r) := fun lhs rhs => ⟨lhs, rhs⟩
  let rBase : Finset (ContextFreeRule α (UfinNT V I r)) :=
    {mkR (.top ⟨[], Nat.zero_le r⟩) []} ∪
    (Finset.univ : Finset I).image fun f =>
      mkR (.box f ⟨[], Nat.zero_le r⟩ ⟨[], Nat.zero_le r⟩) []
  let rCopy : Finset (ContextFreeRule α (UfinNT V I r)) :=
    G.copyRules.biUnion fun rule =>
      (Finset.univ : Finset (UfinCohort V r)).biUnion fun rest =>
        if h : rest.1.length + 1 ≤ r ∧ (rhsVars rule.2).length + rest.1.length ≤ r then
          let M : UfinCohort V r := ⟨rule.1 :: rest.1, by simp; omega⟩
          let M' : UfinCohort V r := ⟨rhsVars rule.2 ++ rest.1, by simp; omega⟩
          let ts := (rhsTerms rule.2).map Symbol.terminal
          {mkR (.top M) (ts ++ [Symbol.nonterminal (.top M')])} ∪
          (Finset.univ : Finset (I × UfinCohort V r)).image fun p =>
            mkR (.box p.1 M p.2) (ts ++ [Symbol.nonterminal (.box p.1 M' p.2)])
        else ∅
  let rPush : Finset (ContextFreeRule α (UfinNT V I r)) :=
    G.pushRules.biUnion fun rule =>
      (Finset.univ : Finset (UfinCohort V r × UfinCohort V r)).biUnion fun p =>
        let rest := p.1
        let NB := p.2
        if h : rest.1.length + 1 ≤ r ∧ NB.1.length + rest.1.length ≤ r then
          let M : UfinCohort V r := ⟨rule.1 :: rest.1, by simp; omega⟩
          let B1 : UfinCohort V r := ⟨[rule.2.1], by simp [hr]⟩
          let M' : UfinCohort V r := ⟨NB.1 ++ rest.1, by simp; omega⟩
          {mkR (.top M)
            [Symbol.nonterminal (.box rule.2.2 B1 NB), Symbol.nonterminal (.top M')]} ∪
          (Finset.univ : Finset (I × UfinCohort V r)).image fun q =>
            mkR (.box q.1 M q.2)
              [Symbol.nonterminal (.box rule.2.2 B1 NB), Symbol.nonterminal (.box q.1 M' q.2)]
        else ∅
  let rPop : Finset (ContextFreeRule α (UfinNT V I r)) :=
    G.popRules.biUnion fun rule =>
      (Finset.univ : Finset (UfinCohort V r × UfinCohort V r)).biUnion fun p =>
        let rest := p.1
        let N' := p.2
        if h : rest.1.length + 1 ≤ r ∧ (rhsVars rule.2.2).length + N'.1.length ≤ r then
          let M : UfinCohort V r := ⟨rule.1 :: rest.1, by simp; omega⟩
          let N : UfinCohort V r := ⟨rhsVars rule.2.2 ++ N'.1, by simp; omega⟩
          let ts := (rhsTerms rule.2.2).map Symbol.terminal
          {mkR (.box rule.2.1 M N) (ts ++ [Symbol.nonterminal (.box rule.2.1 rest N')])}
        else ∅
  exact rBase ∪ (rCopy ∪ (rPush ∪ rPop))

/-- Parikh-equivalent context-free grammar for an uncontrolled index-`r` indexed grammar
(`r ≥ 1`). -/
@[expose]
noncomputable def cfgOfUfin {V I α : Type} [Finite V] [Finite I]
    (G : IndexedGrammar V I α) (r : ℕ) (hr : 1 ≤ r) : ContextFreeGrammar α :=
  ⟨UfinNT V I r, .top ⟨[G.start], by simp [hr]⟩, cfgOfUfinRules G r hr⟩

@[simp]
theorem cfgOfUfin_initial {V I α : Type} [Finite V] [Finite I]
    (G : IndexedGrammar V I α) (r : ℕ) (hr : 1 ≤ r) :
    (cfgOfUfin G r hr).initial = UfinNT.top ⟨[G.start], by simp [hr]⟩ := rfl

@[simp]
theorem cfgOfUfin_rules {V I α : Type} [Finite V] [Finite I]
    (G : IndexedGrammar V I α) (r : ℕ) (hr : 1 ≤ r) :
    (cfgOfUfin G r hr).rules = cfgOfUfinRules G r hr := rfl

/-- Characterization of rule membership in `cfgOfUfinRules G r hr`. -/
theorem mem_cfgOfUfinRules {V I α : Type} [Finite V] [Finite I]
    (G : IndexedGrammar V I α) (r : ℕ) (hr : 1 ≤ r)
    (rl : ContextFreeRule α (UfinNT V I r)) :
    rl ∈ cfgOfUfinRules G r hr ↔
      (rl = ⟨.top ⟨[], Nat.zero_le r⟩, []⟩ ∨
        ∃ f : I, ⟨.box f ⟨[], Nat.zero_le r⟩ ⟨[], Nat.zero_le r⟩, []⟩ = rl) ∨
      ((∃ rule ∈ G.copyRules, ∃ rest : UfinCohort V r,
          ∃ h : rest.1.length + 1 ≤ r ∧ (rhsVars rule.2).length + rest.1.length ≤ r,
            let M : UfinCohort V r := ⟨rule.1 :: rest.1, by simp; omega⟩
            let M' : UfinCohort V r := ⟨rhsVars rule.2 ++ rest.1, by simp; omega⟩
            let ts := (rhsTerms rule.2).map Symbol.terminal
            rl = ⟨.top M, ts ++ [Symbol.nonterminal (.top M')]⟩ ∨
            ∃ p : I × UfinCohort V r,
              ⟨.box p.1 M p.2, ts ++ [Symbol.nonterminal (.box p.1 M' p.2)]⟩ = rl) ∨
      ((∃ rule ∈ G.pushRules, ∃ p : UfinCohort V r × UfinCohort V r,
          ∃ h : p.1.1.length + 1 ≤ r ∧ p.2.1.length + p.1.1.length ≤ r,
            let M : UfinCohort V r := ⟨rule.1 :: p.1.1, by simp; omega⟩
            let B1 : UfinCohort V r := ⟨[rule.2.1], by simp [hr]⟩
            let M' : UfinCohort V r := ⟨p.2.1 ++ p.1.1, by simp; omega⟩
            rl = ⟨.top M,
              [Symbol.nonterminal (.box rule.2.2 B1 p.2), Symbol.nonterminal (.top M')]⟩ ∨
            ∃ q : I × UfinCohort V r,
              ⟨.box q.1 M q.2,
                [Symbol.nonterminal (.box rule.2.2 B1 p.2),
                  Symbol.nonterminal (.box q.1 M' q.2)]⟩ = rl) ∨
       (∃ rule ∈ G.popRules, ∃ p : UfinCohort V r × UfinCohort V r,
          ∃ h : p.1.1.length + 1 ≤ r ∧ (rhsVars rule.2.2).length + p.2.1.length ≤ r,
            let M : UfinCohort V r := ⟨rule.1 :: p.1.1, by simp; omega⟩
            let N : UfinCohort V r := ⟨rhsVars rule.2.2 ++ p.2.1, by simp; omega⟩
            let ts := (rhsTerms rule.2.2).map Symbol.terminal
            rl = ⟨.box rule.2.1 M N, ts ++ [Symbol.nonterminal (.box rule.2.1 p.1 p.2)]⟩))) := by
  classical
  dsimp only [cfgOfUfinRules]
  simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  constructor
  · rintro (hBase | (⟨rule, htr, rest, hcopy⟩ | (⟨rule, htr, p, hpush⟩ | ⟨rule, htr, p, hpop⟩)))
    · exact Or.inl hBase
    · right; left
      split_ifs at hcopy with h
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and] at hcopy
        exact ⟨rule, htr, rest, h, hcopy⟩
      · exact False.elim (Finset.notMem_empty _ hcopy)
    · right; right; left
      split_ifs at hpush with h
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
          true_and] at hpush
        exact ⟨rule, htr, p, h, hpush⟩
      · exact False.elim (Finset.notMem_empty _ hpush)
    · right; right; right
      split_ifs at hpop with h
      · simp only [Finset.mem_singleton] at hpop
        exact ⟨rule, htr, p, h, hpop⟩
      · exact False.elim (Finset.notMem_empty _ hpop)
  · rintro (hBase | (⟨rule, htr, rest, h, hcopy⟩ |
        (⟨rule, htr, p, h, hpush⟩ | ⟨rule, htr, p, h, hpop⟩)))
    · exact Or.inl hBase
    · right; left
      refine ⟨rule, htr, rest, ?_⟩
      simp only [h, and_self, ↓reduceDIte, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact hcopy
    · right; right; left
      refine ⟨rule, htr, p, ?_⟩
      simp only [h, and_self, ↓reduceDIte, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_univ, true_and]
      exact hpush
    · right; right; right
      refine ⟨rule, htr, p, ?_⟩
      simp only [h, and_self, ↓reduceDIte, Finset.mem_singleton]
      exact hpop

/-- `G.lang` and `(cfgOfUfin G r hr).language` are letter-equivalent (have the same Parikh image)
whenever `G` is uncontrolled index-`r` (`r ≥ 1`). -/
theorem parikhImage_cfgOfUfin {V I α : Type} [Finite V] [Finite I]
    {G : IndexedGrammar V I α} {r : ℕ} (hr : 1 ≤ r) (hu : G.IsUncontrolledIndex r) :
    parikhImage G.lang = parikhImage (cfgOfUfin G r hr).language := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  let _ : Fintype (UfinCohort V r) := Fintype.ofFinite (UfinCohort V r)
  let g : ContextFreeGrammar α :=
    ⟨UfinNT V I r, .top ⟨[G.start], by simp [hr]⟩, cfgOfUfinRules G r hr⟩
  -- Helper rule-membership lemmas for `g`:
  have hmem_base_top : ⟨UfinNT.top ⟨[], Nat.zero_le r⟩, []⟩ ∈ g.rules := by
    dsimp only [g, cfgOfUfin, cfgOfUfinRules]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
  have hmem_base_box : ∀ f : I,
      ⟨UfinNT.box f ⟨[], Nat.zero_le r⟩ ⟨[], Nat.zero_le r⟩, []⟩ ∈ g.rules := by
    intro f; dsimp only [g, cfgOfUfin]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨f, Finset.mem_univ f, rfl⟩))
  have hmem_copy_top : ∀ {A : V} {rhs : List (V ⊕ α)} (htr : (A, rhs) ∈ G.copyRules)
      (rest : Cohort V r) (h1 : rest.1.length + 1 ≤ r)
      (h2 : (rhsVars rhs).length + rest.1.length ≤ r),
      ⟨UfinNT.top ⟨A :: rest.1, by simp; omega⟩,
        (rhsTerms rhs).map Symbol.terminal ++
          [Symbol.nonterminal (.top ⟨rhsVars rhs ++ rest.1, by simp; omega⟩)]⟩ ∈ g.rules := by
    intro A rhs htr rest h1 h2
    dsimp only [g, cfgOfUfin, cfgOfUfinRules]
    refine Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(A, rhs), htr, Finset.mem_biUnion.mpr ⟨rest, Finset.mem_univ _,
        ?_⟩⟩))
    simp only [h1, h2, and_self, ↓reduceDIte]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have hmem_copy_box : ∀ {A : V} {rhs : List (V ⊕ α)} (htr : (A, rhs) ∈ G.copyRules)
      (f : I) (rest N : Cohort V r) (h1 : rest.1.length + 1 ≤ r)
      (h2 : (rhsVars rhs).length + rest.1.length ≤ r),
      ⟨UfinNT.box f ⟨A :: rest.1, by simp; omega⟩ N,
        (rhsTerms rhs).map Symbol.terminal ++
          [Symbol.nonterminal (.box f ⟨rhsVars rhs ++ rest.1, by simp; omega⟩ N)]⟩ ∈ g.rules := by
    intro A rhs htr f rest N h1 h2
    dsimp only [g, cfgOfUfin, cfgOfUfinRules]
    refine Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(A, rhs), htr, Finset.mem_biUnion.mpr ⟨rest, Finset.mem_univ _,
        ?_⟩⟩))
    simp only [h1, h2, and_self, ↓reduceDIte]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(f, N), Finset.mem_univ _, rfl⟩)
  have hmem_push_top : ∀ {A B : V} {gIdx : I} (htr : (A, B, gIdx) ∈ G.pushRules)
      (rest NB : Cohort V r) (h1 : rest.1.length + 1 ≤ r)
      (h2 : NB.1.length + rest.1.length ≤ r),
      ⟨UfinNT.top ⟨A :: rest.1, by simp; omega⟩,
        [Symbol.nonterminal (.box gIdx ⟨[B], by simp [hr]⟩ NB),
         Symbol.nonterminal (.top ⟨NB.1 ++ rest.1, by simp; omega⟩)]⟩ ∈ g.rules := by
    intro A B gIdx htr rest NB h1 h2
    dsimp only [g, cfgOfUfin, cfgOfUfinRules]
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(A, B, gIdx), htr,
        Finset.mem_biUnion.mpr ⟨(rest, NB), Finset.mem_univ _, ?_⟩⟩)))
    simp only [h1, h2, and_self, ↓reduceDIte]
    exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
  have hmem_push_box : ∀ {A B : V} {gIdx : I} (htr : (A, B, gIdx) ∈ G.pushRules)
      (f : I) (rest NB N : Cohort V r) (h1 : rest.1.length + 1 ≤ r)
      (h2 : NB.1.length + rest.1.length ≤ r),
      ⟨UfinNT.box f ⟨A :: rest.1, by simp; omega⟩ N,
        [Symbol.nonterminal (.box gIdx ⟨[B], by simp [hr]⟩ NB),
         Symbol.nonterminal (.box f ⟨NB.1 ++ rest.1, by simp; omega⟩ N)]⟩ ∈ g.rules := by
    intro A B gIdx htr f rest NB N h1 h2
    dsimp only [g, cfgOfUfin, cfgOfUfinRules]
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨(A, B, gIdx), htr,
        Finset.mem_biUnion.mpr ⟨(rest, NB), Finset.mem_univ _, ?_⟩⟩)))
    simp only [h1, h2, and_self, ↓reduceDIte]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(f, N), Finset.mem_univ _, rfl⟩)
  have hmem_pop_box : ∀ {A : V} {f : I} {rhs : List (V ⊕ α)} (htr : (A, f, rhs) ∈ G.popRules)
      (rest N' : Cohort V r) (h1 : rest.1.length + 1 ≤ r)
      (h2 : (rhsVars rhs).length + N'.1.length ≤ r),
      ⟨UfinNT.box f ⟨A :: rest.1, by simp; omega⟩ ⟨rhsVars rhs ++ N'.1, by simp; omega⟩,
        (rhsTerms rhs).map Symbol.terminal ++
          [Symbol.nonterminal (.box f rest N')]⟩ ∈ g.rules := by
    intro A f rhs htr rest N' h1 h2
    dsimp only [g, cfgOfUfin, cfgOfUfinRules]
    refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨(A, f, rhs), htr,
        Finset.mem_biUnion.mpr ⟨(rest, N'), Finset.mem_univ _, ?_⟩⟩)))
    simp only [h1, h2, and_self, ↓reduceDIte]
    exact Finset.mem_singleton_self _
  -- Soundness of `g`:
  let sem : UfinNT V I r → List α → Prop
    | .top M, w => ∃ s', s'.Perm (w.map Sum.inr) ∧ G.Derives (cohortForm [] M.1) s'
    | .box f M N, w => ∀ σ : List I,
        ∃ s', s'.Perm (w.map Sum.inr ++ cohortForm σ N.1) ∧ G.Derives (cohortForm (f :: σ) M.1) s'
  have hsound_tree : ∀ n : ℕ, ∀ {X : UfinNT V I r} (t : PTree g X), t.size ≤ n → sem X t.yield := by
    intro n
    induction n with
    | zero => intro X t ht; have := t.size_pos; omega
    | succ n ih =>
      intro X t ht
      have hterm_nt_f : ∀ (u : List α) (Y : UfinNT V I r)
          (f : PForest g (u.map Symbol.terminal ++ [Symbol.nonterminal Y])),
          f.size ≤ n → ∃ w, f.yield = u ++ w ∧ sem Y w := by
        intro u Y
        induction u with
        | nil =>
          intro f hf
          match f with
          | .consNode hr' ch .nil =>
            have hsz : (PTree.node hr' ch).size ≤ n := by
              simp only [PTree.size_node, PForest.size_consNode, PForest.size_nil] at hf ⊢; omega
            exact ⟨(PTree.node hr' ch).yield, by simp,
              ih (PTree.node hr' ch) hsz⟩
        | cons a u' ihu =>
          intro f hf
          match f with
          | .consTerm _ f' =>
            obtain ⟨w, hw, hsem⟩ := ihu f' (by simpa using hf)
            exact ⟨w, by simp [hw], hsem⟩
      have hpair_f : ∀ (Y₁ Y₂ : UfinNT V I r)
          (f : PForest g [Symbol.nonterminal Y₁, Symbol.nonterminal Y₂]),
          f.size ≤ n → ∃ w₁ w₂, f.yield = w₁ ++ w₂ ∧ sem Y₁ w₁ ∧ sem Y₂ w₂ := by
        intro Y₁ Y₂ f hf
        match f with
        | .consNode hr₁ ch₁ (.consNode hr₂ ch₂ .nil) =>
          have hsz1 : (PTree.node hr₁ ch₁).size ≤ n := by
            simp only [PTree.size_node, PForest.size_consNode, PForest.size_nil] at hf ⊢; omega
          have hsz2 : (PTree.node hr₂ ch₂).size ≤ n := by
            simp only [PTree.size_node, PForest.size_consNode, PForest.size_nil] at hf ⊢; omega
          exact ⟨(PTree.node hr₁ ch₁).yield, (PTree.node hr₂ ch₂).yield,
            by simp,
            ih (PTree.node hr₁ ch₁) hsz1, ih (PTree.node hr₂ ch₂) hsz2⟩
      cases t with
      | @node rhs hrule ch =>
        have hch_sz : ch.size ≤ n := by simp only [PTree.size_node] at ht; omega
        rw [PTree.yield_node]
        dsimp only [g, cfgOfUfin, cfgOfUfinRules] at hrule
        simp only [Finset.mem_union] at hrule
        rcases hrule with (hBaseTop | hBaseBox) | hCopy | hPush | hPop
        · simp only [Finset.mem_singleton] at hBaseTop
          injection hBaseTop with hX hrhs; subst hX; subst hrhs
          match ch with
          | .nil => exact ⟨[], List.Perm.refl [], .refl _⟩
        · simp only [Finset.mem_image, Finset.mem_univ, true_and] at hBaseBox
          rcases hBaseBox with ⟨f, hEq⟩
          injection hEq with hX hrhs; subst hX; subst hrhs
          match ch with
          | .nil => intro σ; exact ⟨[], List.Perm.refl [], .refl _⟩
        · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hCopy
          rcases hCopy with ⟨⟨A, rhsG⟩, htrG, rest, hmem⟩
          split_ifs at hmem with hcond
          · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_univ, true_and] at hmem
            rcases hmem with hEq | ⟨⟨f, N⟩, hEq⟩
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨w, hw, s', hperm', hder'⟩ := hterm_nt_f _ _ ch hch_sz
              rw [hw]
              have hstep : G.Step (cohortForm [] (A :: rest.1))
                  (attachIdx [] rhsG ++ cohortForm [] rest.1) :=
                IndexedGrammar.Step.copy (pre := []) htrG
              have hperm0 : (attachIdx ([] : List I) rhsG ++ cohortForm ([] : List I) rest.1).Perm
                  ((rhsTerms rhsG).map Sum.inr ++
                    cohortForm ([] : List I) (rhsVars rhsG ++ rest.1)) := by
                rw [cohortForm_append, ← List.append_assoc]
                exact (attachIdx_perm_terms_vars ([] : List I) rhsG).append_right _
              have hder1 := hder'.append_left ((rhsTerms rhsG).map Sum.inr)
              obtain ⟨s_fin, hpf, hdf⟩ := hder1.perm hperm0.symm
              refine ⟨s_fin, ?_, (IndexedGrammar.Derives.single hstep).trans hdf⟩
              exact hpf.symm.trans (by simpa [List.map_append] using hperm'.append_left _)
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨w, hw, hsem⟩ := hterm_nt_f _ _ ch hch_sz
              rw [hw]
              intro σ
              obtain ⟨s', hperm', hder'⟩ := hsem σ
              have hstep : G.Step (cohortForm (f :: σ) (A :: rest.1))
                  (attachIdx (f :: σ) rhsG ++ cohortForm (f :: σ) rest.1) :=
                IndexedGrammar.Step.copy (pre := []) htrG
              have hperm0 : (attachIdx (f :: σ) rhsG ++ cohortForm (f :: σ) rest.1).Perm
                  ((rhsTerms rhsG).map Sum.inr ++ cohortForm (f :: σ) (rhsVars rhsG ++ rest.1))
                    := by
                rw [cohortForm_append, ← List.append_assoc]
                exact (attachIdx_perm_terms_vars (f :: σ) rhsG).append_right _
              have hder1 := hder'.append_left ((rhsTerms rhsG).map Sum.inr)
              obtain ⟨s_fin, hpf, hdf⟩ := hder1.perm hperm0.symm
              refine ⟨s_fin, ?_, (IndexedGrammar.Derives.single hstep).trans hdf⟩
              exact hpf.symm.trans
                (by simpa [List.map_append, List.append_assoc] using hperm'.append_left _)
          · simp at hmem
        · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hPush
          rcases hPush with ⟨⟨A, B, gIdx⟩, htrG, ⟨rest, NB⟩, hmem⟩
          split_ifs at hmem with hcond
          · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_univ, true_and] at hmem
            rcases hmem with hEq | ⟨⟨f, N⟩, hEq⟩
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨w₁, w₂, hw, h1, h2⟩ := hpair_f _ _ ch hch_sz
              rw [hw]
              obtain ⟨sB, hpB, hdB⟩ := h1 []
              obtain ⟨sR, hpR, hdR⟩ := h2
              have hstep : G.Step (cohortForm [] (A :: rest.1))
                  (Sum.inl (B, [gIdx]) :: cohortForm [] rest.1) :=
                IndexedGrammar.Step.push (pre := []) htrG
              have hd1 := hdB.append_right (cohortForm [] rest.1)
              have hp1 : (sB ++ cohortForm [] rest.1).Perm
                  (w₁.map Sum.inr ++ cohortForm [] (NB.1 ++ rest.1)) := by
                rw [cohortForm_append, ← List.append_assoc]
                exact hpB.append_right _
              have hd2 := hdR.append_left (w₁.map Sum.inr)
              obtain ⟨s_fin, hpf, hdf⟩ := hd2.perm hp1.symm
              refine ⟨s_fin, ?_, ((IndexedGrammar.Derives.single hstep).trans hd1).trans hdf⟩
              exact hpf.symm.trans (by simpa [List.map_append] using hpR.append_left _)
            · injection hEq with hX hrhs; subst hX; subst hrhs
              obtain ⟨w₁, w₂, hw, h1, h2⟩ := hpair_f _ _ ch hch_sz
              rw [hw]
              intro σ
              obtain ⟨sB, hpB, hdB⟩ := h1 (f :: σ)
              obtain ⟨sR, hpR, hdR⟩ := h2 σ
              have hstep : G.Step (cohortForm (f :: σ) (A :: rest.1))
                  (Sum.inl (B, gIdx :: f :: σ) :: cohortForm (f :: σ) rest.1) :=
                IndexedGrammar.Step.push (pre := []) htrG
              have hd1 := hdB.append_right (cohortForm (f :: σ) rest.1)
              have hp1 : (sB ++ cohortForm (f :: σ) rest.1).Perm
                  (w₁.map Sum.inr ++ cohortForm (f :: σ) (NB.1 ++ rest.1)) := by
                rw [cohortForm_append, ← List.append_assoc]
                exact hpB.append_right _
              have hd2 := hdR.append_left (w₁.map Sum.inr)
              obtain ⟨s_fin, hpf, hdf⟩ := hd2.perm hp1.symm
              refine ⟨s_fin, ?_, ((IndexedGrammar.Derives.single hstep).trans hd1).trans hdf⟩
              exact hpf.symm.trans
                (by simpa [List.map_append, List.append_assoc] using hpR.append_left _)
          · simp at hmem
        · simp only [Finset.mem_biUnion, Finset.mem_univ, true_and] at hPop
          rcases hPop with ⟨⟨A, f, rhsG⟩, htrG, ⟨rest, N'⟩, hmem⟩
          split_ifs at hmem with hcond
          · simp only [Finset.mem_singleton] at hmem
            injection hmem with hX hrhs; subst hX; subst hrhs
            obtain ⟨w, hw, hsem⟩ := hterm_nt_f _ _ ch hch_sz
            rw [hw]
            intro σ
            obtain ⟨s', hperm', hder'⟩ := hsem σ
            have hstep : G.Step (cohortForm (f :: σ) (A :: rest.1))
                (attachIdx σ rhsG ++ cohortForm (f :: σ) rest.1) :=
              IndexedGrammar.Step.pop (pre := []) htrG
            have hd1 := hder'.append_left (attachIdx σ rhsG)
            refine ⟨attachIdx σ rhsG ++ s', ?_, (IndexedGrammar.Derives.single hstep).trans hd1⟩
            have hp1 : (attachIdx σ rhsG ++ s').Perm
                (((rhsTerms rhsG).map Sum.inr ++ cohortForm σ (rhsVars rhsG)) ++
                  (w.map Sum.inr ++ cohortForm σ N'.1)) :=
              (attachIdx_perm_terms_vars σ rhsG).append hperm'
            have hp2 : (((rhsTerms rhsG).map Sum.inr ++ cohortForm σ (rhsVars rhsG)) ++
                  (w.map Sum.inr ++ cohortForm σ N'.1)).Perm
                ((rhsTerms rhsG ++ w).map Sum.inr ++ cohortForm σ (rhsVars rhsG ++ N'.1)) := by
              rw [List.map_append, cohortForm_append]
              simp only [List.append_assoc]
              refine List.Perm.append_left _ ?_
              rw [← List.append_assoc (cohortForm σ (rhsVars rhsG))]
              exact (List.perm_append_comm.append_right _).trans (by simp [List.append_assoc])
            exact hp1.trans hp2
          · simp at hmem
  -- CFG derivation step helpers:
  have hcfg_step_unary : ∀ {X Y : g.NT} {u w : List α},
      ⟨X, u.map Symbol.terminal ++ [Symbol.nonterminal Y]⟩ ∈ g.rules →
      g.Derives [Symbol.nonterminal Y] (w.map Symbol.terminal) →
      g.Derives [Symbol.nonterminal X] ((u ++ w).map Symbol.terminal) := by
    intro X Y u w hrl hd
    have h1 : g.Derives [Symbol.nonterminal X]
        (u.map Symbol.terminal ++ [Symbol.nonterminal Y]) :=
      Relation.ReflTransGen.single ⟨_, hrl, ContextFreeRule.Rewrites.input_output⟩
    have h2 := hd.append_left (u.map Symbol.terminal)
    simpa [List.map_append] using h1.trans h2
  have hcfg_step_binary : ∀ {X Y₁ Y₂ : g.NT} {w₁ w₂ : List α},
      ⟨X, [Symbol.nonterminal Y₁, Symbol.nonterminal Y₂]⟩ ∈ g.rules →
      g.Derives [Symbol.nonterminal Y₁] (w₁.map Symbol.terminal) →
      g.Derives [Symbol.nonterminal Y₂] (w₂.map Symbol.terminal) →
      g.Derives [Symbol.nonterminal X] ((w₁ ++ w₂).map Symbol.terminal) := by
    intro X Y₁ Y₂ w₁ w₂ hrl hd1 hd2
    have h1 : g.Derives [Symbol.nonterminal X]
        ([Symbol.nonterminal Y₁] ++ [Symbol.nonterminal Y₂]) :=
      Relation.ReflTransGen.single ⟨_, hrl, ContextFreeRule.Rewrites.input_output⟩
    have h2 := hd1.append_right [Symbol.nonterminal Y₂]
    have h3 := hd2.append_left (w₁.map Symbol.terminal)
    simpa [List.map_append] using (h1.trans h2).trans h3
  -- Completeness of `g` via strong induction on `CohortForest.size`:
  have hcomp_strong : ∀ n : ℕ,
      (∀ (M : List V) (wM : List α) (F : CohortForest G [] M wM) (ctx : IndexedForm V I α)
          (w_ctx : List α),
        F.size ≤ n →
        (∃ s_full, s_full.Perm (cohortForm [] M ++ ctx) ∧
          G.Derives [Sum.inl (G.start, [])] s_full) →
        G.Derives ctx (w_ctx.map Sum.inr) →
        ∃ (hM : M.length ≤ r) (w' : List α),
          parikh w' = parikh wM ∧
          g.Derives [Symbol.nonterminal (.top ⟨M, hM⟩)] (w'.map Symbol.terminal)) ∧
      (∀ (f : I) (σ : List I) (M : List V) (wM : List α) (F : CohortForest G (f :: σ) M wM)
          (ctx : IndexedForm V I α) (w_ctx : List α),
        F.size ≤ n →
        (∃ s_full, s_full.Perm (cohortForm (f :: σ) M ++ ctx) ∧
          G.Derives [Sum.inl (G.start, [])] s_full) →
        G.Derives ctx (w_ctx.map Sum.inr) →
        ∃ (hM : M.length ≤ r) (N : Cohort V r) (w_ab w_bl w_ab' : List α)
          (s_mid : IndexedForm V I α),
          (∃ F_bl : CohortForest G σ N.1 w_bl, F_bl.size ≤ F.size) ∧
          s_mid.Perm (w_ab.map Sum.inr ++ cohortForm σ N.1) ∧
          G.Derives (cohortForm (f :: σ) M) s_mid ∧
          parikh w_ab + parikh w_bl = parikh wM ∧
          parikh w_ab' = parikh w_ab ∧
          g.Derives [Symbol.nonterminal (.box f ⟨M, hM⟩ N)] (w_ab'.map Symbol.terminal)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      have hlen_bound : ∀ {τ : List I} {M : List V} {wM : List α} (F : CohortForest G τ M wM)
          {ctx : IndexedForm V I α} {w_ctx : List α},
          (∃ s_full, s_full.Perm (cohortForm τ M ++ ctx) ∧
            G.Derives [Sum.inl (G.start, [])] s_full) →
          G.Derives ctx (w_ctx.map Sum.inr) → M.length ≤ r := by
        intro τ M wM F ctx w_ctx ⟨s_full, hpf, hreach⟩ hterm
        have hfull : G.Derives (cohortForm τ M ++ ctx) ((wM ++ w_ctx).map Sum.inr) := by
          have h1 := (cohortForest_to_derives F).append_right ctx
          have h2 := hterm.append_left (wM.map Sum.inr)
          simpa [List.map_append] using h1.trans h2
        obtain ⟨s_end, hpe, hde⟩ := hfull.perm hpf.symm
        obtain ⟨w_end, rfl, _⟩ := perm_map_inr_iff hpe.symm
        have hle := IndexedGrammar.isUncontrolledIndex_iff.mp hu s_full w_end hreach hde
        rw [formVars_perm hpf] at hle
        simp at hle; omega
      have hreach_step : ∀ {s₁ s₂ s₂' : IndexedForm V I α},
          (∃ s_full, s_full.Perm s₁ ∧ G.Derives [Sum.inl (G.start, [])] s_full) →
          G.Derives s₁ s₂ → s₂.Perm s₂' →
          ∃ s_full', s_full'.Perm s₂' ∧ G.Derives [Sum.inl (G.start, [])] s_full' := by
        intro s₁ s₂ s₂' ⟨s_full, hpf, hreach⟩ hder hp2
        obtain ⟨s_next, hpn, hdn⟩ := hder.perm hpf.symm
        exact ⟨s_next, hpn.symm.trans hp2, hreach.trans hdn⟩
      have hperm_copy : ∀ (τ : List I) (rhs : List (V ⊕ α)) (rest : List V)
          (ctx : IndexedForm V I α),
          (attachIdx τ rhs ++ cohortForm τ rest ++ ctx).Perm
            (cohortForm τ (rhsVars rhs ++ rest) ++ ((rhsTerms rhs).map Sum.inr ++ ctx)) := by
        intro τ rhs rest ctx
        have h1 := (attachIdx_perm_terms_vars τ rhs).append_right (cohortForm τ rest ++ ctx)
        rw [cohortForm_append]
        simp only [List.append_assoc] at h1 ⊢
        refine h1.trans ?_
        have ha : ((rhsTerms rhs).map Sum.inr ++
            (cohortForm τ (rhsVars rhs) ++ cohortForm τ rest)).Perm
            ((cohortForm τ (rhsVars rhs) ++ cohortForm τ rest) ++
              (rhsTerms rhs).map Sum.inr) := List.perm_append_comm
        simpa [List.append_assoc] using ha.append_right ctx
      have hperm_push : ∀ (τ : List I) {s_mid : IndexedForm V I α} {w_ab : List α}
          {NB rest : List V} (ctx : IndexedForm V I α),
          s_mid.Perm (w_ab.map Sum.inr ++ cohortForm τ NB) →
          (s_mid ++ (cohortForm τ rest ++ ctx)).Perm
            (cohortForm τ (NB ++ rest) ++ (w_ab.map Sum.inr ++ ctx)) := by
        intro τ s_mid w_ab NB rest ctx hp_mid
        have h1 := hp_mid.append_right (cohortForm τ rest ++ ctx)
        rw [cohortForm_append]
        simp only [List.append_assoc] at h1 ⊢
        refine h1.trans ?_
        have ha : (w_ab.map Sum.inr ++ (cohortForm τ NB ++ cohortForm τ rest)).Perm
            ((cohortForm τ NB ++ cohortForm τ rest) ++ w_ab.map Sum.inr) := List.perm_append_comm
        simpa [List.append_assoc] using ha.append_right ctx
      constructor
      · -- Claim 1 (`τ = []`)
        intro M wM F ctx w_ctx hsz hreach hterm
        have hM : M.length ≤ r := hlen_bound F hreach hterm
        cases F with
        | nil =>
          exact ⟨hM, [], rfl,
            Relation.ReflTransGen.single ⟨_, hmem_base_top, ContextFreeRule.Rewrites.input_output⟩⟩
        | @cons A rest wA wR tA Frest =>
          cases tA with
          | @copy _ _ rhs _ htr ch =>
            let tc := ch.toCohort
            let w_v := tc.1
            let F_v : CohortForest G [] (rhsVars rhs) w_v := tc.2.1
            have hpar_v : parikh (rhsTerms rhs) + parikh w_v = parikh wA := tc.2.2.down
            have hsz_v : F_v.size = ch.size := IForest.size_toCohort ch
            let F' : CohortForest G [] (rhsVars rhs ++ rest) (w_v ++ wR) := F_v.append Frest
            have hsz_lt : F'.size < n := by
              have ha := CohortForest.size_append F_v Frest
              dsimp only [F']
              simp only [CohortForest.size, ITree.size] at hsz
              omega
            have hstep : G.Step (cohortForm [] (A :: rest) ++ ctx)
                (attachIdx [] rhs ++ cohortForm [] rest ++ ctx) := by
              simpa [List.append_assoc] using
                IndexedGrammar.Step.copy (G := G) (pre := []) (post :=
                  cohortForm [] rest ++ ctx) htr
            have hreach' := hreach_step hreach (.single hstep) (hperm_copy [] rhs rest ctx)
            have hterm' : G.Derives ((rhsTerms rhs).map Sum.inr ++ ctx)
                ((rhsTerms rhs ++ w_ctx).map Sum.inr) := by
              simpa [List.map_append] using hterm.append_left ((rhsTerms rhs).map Sum.inr)
            obtain ⟨hM', w', hpw', hd'⟩ :=
              (ihn F'.size hsz_lt).1 (rhsVars rhs ++ rest) (w_v ++ wR) F'
                ((rhsTerms rhs).map Sum.inr ++ ctx) (rhsTerms rhs ++ w_ctx) le_rfl hreach' hterm'
            have h1 : rest.length + 1 ≤ r := by simp at hM; omega
            have h2 : (rhsVars rhs).length + rest.length ≤ r := by simpa using hM'
            refine ⟨hM, rhsTerms rhs ++ w', ?_,
              hcfg_step_unary (hmem_copy_top htr ⟨rest, by omega⟩ h1 h2) hd'⟩
            rw [parikh_append, hpw', parikh_append, parikh_append, ← add_assoc, hpar_v]
          | @push _ B gIdx _ _ htr tB =>
            have hstep : G.Step (cohortForm [] (A :: rest) ++ ctx)
                (cohortForm [gIdx] [B] ++ (cohortForm [] rest ++ ctx)) := by
              simpa [cohortForm, List.append_assoc] using
                IndexedGrammar.Step.push (G := G) (pre := []) (post :=
                  cohortForm [] rest ++ ctx) htr
            have hreachB := hreach_step hreach (.single hstep) (List.Perm.refl _)
            have htermB : G.Derives (cohortForm [] rest ++ ctx) ((wR ++ w_ctx).map Sum.inr) := by
              have h1 := (cohortForest_to_derives Frest).append_right ctx
              have h2 := hterm.append_left (wR.map Sum.inr)
              simpa [List.map_append] using h1.trans h2
            let FB : CohortForest G [gIdx] [B] (wA ++ []) := CohortForest.cons tB .nil
            have hszB_lt : FB.size < n := by
              simp only [FB, CohortForest.size, ITree.size] at hsz ⊢; omega
            obtain ⟨hB1, NB, w_ab, w_bl, w_ab', s_mid, ⟨F_bl, hFbl_sz⟩, hp_mid, hd_mid,
                hpar_split, hpw_ab', hd_box⟩ :=
              (ihn FB.size hszB_lt).2 gIdx [] [B] (wA ++ []) FB (cohortForm [] rest ++ ctx)
                (wR ++ w_ctx) le_rfl hreachB htermB
            let F₂ : CohortForest G [] (NB.1 ++ rest) (w_bl ++ wR) := F_bl.append Frest
            have hsz₂_lt : F₂.size < n := by
              have ha := CohortForest.size_append F_bl Frest
              dsimp only [F₂]
              simp only [FB, CohortForest.size, ITree.size] at hsz hFbl_sz
              omega
            have hreach₂ := hreach_step hreachB (hd_mid.append_right (cohortForm [] rest ++ ctx))
              (hperm_push [] ctx hp_mid)
            have hterm₂ : G.Derives (w_ab.map Sum.inr ++ ctx) ((w_ab ++ w_ctx).map Sum.inr) := by
              simpa [List.map_append] using hterm.append_left (w_ab.map Sum.inr)
            obtain ⟨hM', w₂', hpw₂', hd_top⟩ :=
              (ihn F₂.size hsz₂_lt).1 (NB.1 ++ rest) (w_bl ++ wR) F₂ (w_ab.map Sum.inr ++ ctx)
                (w_ab ++ w_ctx) le_rfl hreach₂ hterm₂
            have h1 : rest.length + 1 ≤ r := by simp at hM; omega
            have h2 : NB.1.length + rest.length ≤ r := by simpa using hM'
            refine ⟨hM, w_ab' ++ w₂', ?_,
              hcfg_step_binary (hmem_push_top htr ⟨rest, by omega⟩ NB h1 h2) hd_box hd_top⟩
            simp only [List.append_nil] at hpar_split
            rw [parikh_append, hpw_ab', hpw₂', parikh_append, parikh_append, ← add_assoc,
              hpar_split]
      · -- Claim 2 (`τ = f :: σ`)
        intro f σ M wM F ctx w_ctx hsz hreach hterm
        have hM : M.length ≤ r := hlen_bound F hreach hterm
        cases F with
        | nil =>
          exact ⟨hM, ⟨[], Nat.zero_le r⟩, [], [], [], [], ⟨.nil, le_rfl⟩, List.Perm.refl [],
            .refl [], by simp, rfl,
            Relation.ReflTransGen.single
              ⟨_, hmem_base_box f, ContextFreeRule.Rewrites.input_output⟩⟩
        | @cons A rest wA wR tA Frest =>
          cases tA with
          | @copy _ _ rhs _ htr ch =>
            let tc := ch.toCohort
            let w_v := tc.1
            let F_v : CohortForest G (f :: σ) (rhsVars rhs) w_v := tc.2.1
            have hpar_v : parikh (rhsTerms rhs) + parikh w_v = parikh wA := tc.2.2.down
            have hsz_v : F_v.size = ch.size := IForest.size_toCohort ch
            let F' : CohortForest G (f :: σ) (rhsVars rhs ++ rest) (w_v ++ wR) := F_v.append Frest
            have hsz_lt : F'.size < n := by
              have ha := CohortForest.size_append F_v Frest
              dsimp only [F']
              simp only [CohortForest.size, ITree.size] at hsz
              omega
            have hstep : G.Step (cohortForm (f :: σ) (A :: rest) ++ ctx)
                (attachIdx (f :: σ) rhs ++ cohortForm (f :: σ) rest ++ ctx) := by
              simpa [List.append_assoc] using
                IndexedGrammar.Step.copy (G := G) (pre := [])
                  (post := cohortForm (f :: σ) rest ++ ctx) htr
            have hreach' := hreach_step hreach (.single hstep) (hperm_copy (f :: σ) rhs rest ctx)
            have hterm' : G.Derives ((rhsTerms rhs).map Sum.inr ++ ctx)
                ((rhsTerms rhs ++ w_ctx).map Sum.inr) := by
              simpa [List.map_append] using hterm.append_left ((rhsTerms rhs).map Sum.inr)
            obtain ⟨hM', N, w_ab0, w_bl, w_ab0', s_mid0, ⟨F_bl, hFbl_sz⟩, hp_mid0, hd_mid0,
                hpar_split0, hpw_ab0', hd_box0⟩ :=
              (ihn F'.size hsz_lt).2 f σ (rhsVars rhs ++ rest) (w_v ++ wR) F'
                ((rhsTerms rhs).map Sum.inr ++ ctx) (rhsTerms rhs ++ w_ctx) le_rfl hreach' hterm'
            -- Lift derivation of `s_mid` from `cohortForm (f :: σ) (A :: rest)`:
            have hstep0 : G.Step (cohortForm (f :: σ) (A :: rest))
                (attachIdx (f :: σ) rhs ++ cohortForm (f :: σ) rest) :=
              IndexedGrammar.Step.copy (pre := []) htr
            have hp0 : (attachIdx (f :: σ) rhs ++ cohortForm (f :: σ) rest).Perm
                ((rhsTerms rhs).map Sum.inr ++ cohortForm (f :: σ) (rhsVars rhs ++ rest)) := by
              rw [cohortForm_append, ← List.append_assoc]
              exact (attachIdx_perm_terms_vars (f :: σ) rhs).append_right _
            obtain ⟨s_mid, hp_mid1, hd_mid1⟩ :=
              (hd_mid0.append_left ((rhsTerms rhs).map Sum.inr)).perm hp0.symm
            have h1 : rest.length + 1 ≤ r := by simp at hM; omega
            have h2 : (rhsVars rhs).length + rest.length ≤ r := by simpa using hM'
            have hFbl_bound : F_bl.size ≤ (CohortForest.cons (.copy htr ch) Frest).size := by
              have ha := CohortForest.size_append F_v Frest
              dsimp only [F'] at hFbl_sz
              simp only [CohortForest.size, ITree.size]
              omega
            refine ⟨hM, N, rhsTerms rhs ++ w_ab0, w_bl, rhsTerms rhs ++ w_ab0', s_mid,
              ⟨F_bl, hFbl_bound⟩, ?_, (IndexedGrammar.Derives.single hstep0).trans hd_mid1, ?_, ?_,
              hcfg_step_unary (hmem_copy_box htr f ⟨rest, by omega⟩ N h1 h2) hd_box0⟩
            · exact hp_mid1.symm.trans
                (by simpa [List.map_append, List.append_assoc] using hp_mid0.append_left _)
            · rw [parikh_append, add_assoc, hpar_split0, parikh_append, parikh_append,
                ← add_assoc, hpar_v]
            · rw [parikh_append, parikh_append, hpw_ab0']
          | @push _ B gIdx _ _ htr tB =>
            have hstep : G.Step (cohortForm (f :: σ) (A :: rest) ++ ctx)
                (cohortForm (gIdx :: f :: σ) [B] ++ (cohortForm (f :: σ) rest ++ ctx)) := by
              simpa [cohortForm, List.append_assoc] using
                IndexedGrammar.Step.push (G := G) (pre := [])
                  (post := cohortForm (f :: σ) rest ++ ctx) htr
            have hreachB := hreach_step hreach (.single hstep) (List.Perm.refl _)
            have htermB : G.Derives (cohortForm (f :: σ) rest ++ ctx)
                ((wR ++ w_ctx).map Sum.inr) := by
              have h1 := (cohortForest_to_derives Frest).append_right ctx
              have h2 := hterm.append_left (wR.map Sum.inr)
              simpa [List.map_append] using h1.trans h2
            let FB : CohortForest G (gIdx :: f :: σ) [B] (wA ++ []) := CohortForest.cons tB .nil
            have hszB_lt : FB.size < n := by
              simp only [FB, CohortForest.size, ITree.size] at hsz ⊢; omega
            obtain ⟨hB1, NB, w_ab1, w_bl1, w_ab1', s_mid1, ⟨F_bl1, hFbl1_sz⟩, hp_mid1, hd_mid1,
                hpar_split1, hpw_ab1', hd_box1⟩ :=
              (ihn FB.size hszB_lt).2 gIdx (f :: σ) [B] (wA ++ []) FB
                (cohortForm (f :: σ) rest ++ ctx) (wR ++ w_ctx) le_rfl hreachB htermB
            let F₂ : CohortForest G (f :: σ) (NB.1 ++ rest) (w_bl1 ++ wR) := F_bl1.append Frest
            have hsz₂_lt : F₂.size < n := by
              have ha := CohortForest.size_append F_bl1 Frest
              dsimp only [F₂]
              simp only [FB, CohortForest.size, ITree.size] at hsz hFbl1_sz
              omega
            have hreach₂ := hreach_step hreachB
              (hd_mid1.append_right (cohortForm (f :: σ) rest ++ ctx))
              (hperm_push (f :: σ) ctx hp_mid1)
            have hterm₂ : G.Derives (w_ab1.map Sum.inr ++ ctx) ((w_ab1 ++ w_ctx).map Sum.inr) := by
              simpa [List.map_append] using hterm.append_left (w_ab1.map Sum.inr)
            obtain ⟨hM', N, w_ab2, w_bl2, w_ab2', s_mid2, ⟨F_bl2, hFbl2_sz⟩, hp_mid2, hd_mid2,
                hpar_split2, hpw_ab2', hd_box2⟩ :=
              (ihn F₂.size hsz₂_lt).2 f σ (NB.1 ++ rest) (w_bl1 ++ wR) F₂
                (w_ab1.map Sum.inr ++ ctx) (w_ab1 ++ w_ctx) le_rfl hreach₂ hterm₂
            -- Lift derivation of `s_mid` from `cohortForm (f :: σ) (A :: rest)`:
            have hstep0 : G.Step (cohortForm (f :: σ) (A :: rest))
                (Sum.inl (B, gIdx :: f :: σ) :: cohortForm (f :: σ) rest) :=
              IndexedGrammar.Step.push (pre := []) htr
            have hd01 := hd_mid1.append_right (cohortForm (f :: σ) rest)
            have hp01 : (s_mid1 ++ cohortForm (f :: σ) rest).Perm
                (w_ab1.map Sum.inr ++ cohortForm (f :: σ) (NB.1 ++ rest)) := by
              rw [cohortForm_append, ← List.append_assoc]
              exact hp_mid1.append_right _
            obtain ⟨s_mid, hp_midf, hd_midf⟩ :=
              (hd_mid2.append_left (w_ab1.map Sum.inr)).perm hp01.symm
            have h1 : rest.length + 1 ≤ r := by simp at hM; omega
            have h2 : NB.1.length + rest.length ≤ r := by simpa using hM'
            have hFbl2_bound : F_bl2.size ≤ (CohortForest.cons (.push htr tB) Frest).size := by
              have ha := CohortForest.size_append F_bl1 Frest
              dsimp only [F₂, FB] at hFbl2_sz hFbl1_sz
              simp only [CohortForest.size, ITree.size] at hFbl1_sz ⊢
              omega
            refine ⟨hM, N, w_ab1 ++ w_ab2, w_bl2, w_ab1' ++ w_ab2', s_mid,
              ⟨F_bl2, hFbl2_bound⟩, ?_,
              ((IndexedGrammar.Derives.single hstep0).trans hd01).trans hd_midf, ?_, ?_,
              hcfg_step_binary (hmem_push_box htr f ⟨rest, by omega⟩ NB N h1 h2) hd_box1 hd_box2⟩
            · exact hp_midf.symm.trans
                (by simpa [List.map_append, List.append_assoc] using hp_mid2.append_left _)
            · simp only [List.append_nil] at hpar_split1
              rw [parikh_append, add_assoc, hpar_split2, parikh_append, parikh_append,
                ← add_assoc, hpar_split1]
            · rw [parikh_append, parikh_append, hpw_ab1', hpw_ab2']
          | @pop _ _ _ rhs _ htr ch =>
            let tc := ch.toCohort
            let w_v := tc.1
            let F_v : CohortForest G σ (rhsVars rhs) w_v := tc.2.1
            have hpar_v : parikh (rhsTerms rhs) + parikh w_v = parikh wA := tc.2.2.down
            have hsz_v : F_v.size = ch.size := IForest.size_toCohort ch
            have hstep : G.Step (cohortForm (f :: σ) (A :: rest) ++ ctx)
                (attachIdx σ rhs ++ cohortForm (f :: σ) rest ++ ctx) := by
              simpa [List.append_assoc] using
                IndexedGrammar.Step.pop (G := G) (pre := [])
                  (post := cohortForm (f :: σ) rest ++ ctx) htr
            have hperm_r : (attachIdx σ rhs ++ cohortForm (f :: σ) rest ++ ctx).Perm
                (cohortForm (f :: σ) rest ++ (attachIdx σ rhs ++ ctx)) := by
              simpa [List.append_assoc] using
                (List.perm_append_comm (l₁ := attachIdx σ rhs)
                  (l₂ := cohortForm (f :: σ) rest)).append_right ctx
            have hreach_r := hreach_step hreach (.single hstep) hperm_r
            have hterm_r : G.Derives (attachIdx σ rhs ++ ctx) ((wA ++ w_ctx).map Sum.inr) := by
              have h1 := (iTree_to_derives.2 ch).append_right ctx
              have h2 := hterm.append_left (wA.map Sum.inr)
              simpa [List.map_append] using h1.trans h2
            have hsz_r_lt : Frest.size < n := by
              simp only [CohortForest.size, ITree.size] at hsz; omega
            obtain ⟨hrest_le, N', w_ab_r, w_bl_r, w_ab_r', s_mid_r, ⟨F_bl_r, hFblr_sz⟩,
                hp_mid_r, hd_mid_r, hpar_r, hpw_ab_r', hd_box_r⟩ :=
              (ihn Frest.size hsz_r_lt).2 f σ rest wR Frest (attachIdx σ rhs ++ ctx)
                (wA ++ w_ctx) le_rfl hreach_r hterm_r
            have hstep0 : G.Step (cohortForm (f :: σ) (A :: rest))
                (attachIdx σ rhs ++ cohortForm (f :: σ) rest) :=
              IndexedGrammar.Step.pop (pre := []) htr
            have hd_mid : G.Derives (cohortForm (f :: σ) (A :: rest))
                (attachIdx σ rhs ++ s_mid_r) :=
              (IndexedGrammar.Derives.single hstep0).trans (hd_mid_r.append_left (attachIdx σ rhs))
            have hp_mid : (attachIdx σ rhs ++ s_mid_r).Perm
                ((rhsTerms rhs ++ w_ab_r).map Sum.inr ++ cohortForm σ (rhsVars rhs ++ N'.1)) := by
              have hp1 : (attachIdx σ rhs ++ s_mid_r).Perm
                  (((rhsTerms rhs).map Sum.inr ++ cohortForm σ (rhsVars rhs)) ++
                    (w_ab_r.map Sum.inr ++ cohortForm σ N'.1)) :=
                (attachIdx_perm_terms_vars σ rhs).append hp_mid_r
              have hp2 : (((rhsTerms rhs).map Sum.inr ++ cohortForm σ (rhsVars rhs)) ++
                    (w_ab_r.map Sum.inr ++ cohortForm σ N'.1)).Perm
                  ((rhsTerms rhs ++ w_ab_r).map Sum.inr ++
                    cohortForm σ (rhsVars rhs ++ N'.1)) := by
                rw [List.map_append, cohortForm_append]
                simp only [List.append_assoc]
                refine List.Perm.append_left _ ?_
                rw [← List.append_assoc (cohortForm σ (rhsVars rhs))]
                exact (List.perm_append_comm.append_right _).trans (by simp [List.append_assoc])
              exact hp1.trans hp2
            -- Bound `(rhsVars rhs ++ N'.1).length ≤ r` via `hlen_bound`:
            let F_bl : CohortForest G σ (rhsVars rhs ++ N'.1) (w_v ++ w_bl_r) := F_v.append F_bl_r
            have hFbl_sz : F_bl.size ≤ (CohortForest.cons (.pop htr ch) Frest).size := by
              have ha := CohortForest.size_append F_v F_bl_r
              dsimp only [F_bl]
              simp only [CohortForest.size, ITree.size]
              omega
            have hreach_N : ∃ s_full', s_full'.Perm
                (cohortForm σ (rhsVars rhs ++ N'.1) ++
                  ((rhsTerms rhs ++ w_ab_r).map Sum.inr ++ ctx)) ∧
                G.Derives [Sum.inl (G.start, [])] s_full' := by
              refine hreach_step hreach (hd_mid.append_right ctx) ?_
              have hpA := hp_mid.append_right ctx
              have hpB : (((rhsTerms rhs ++ w_ab_r).map Sum.inr ++
                    cohortForm σ (rhsVars rhs ++ N'.1)) ++ ctx).Perm
                  (cohortForm σ (rhsVars rhs ++ N'.1) ++
                    ((rhsTerms rhs ++ w_ab_r).map Sum.inr ++ ctx)) := by
                simpa [List.append_assoc] using
                  (List.perm_append_comm (l₁ := (rhsTerms rhs ++ w_ab_r).map Sum.inr)
                    (l₂ := cohortForm σ (rhsVars rhs ++ N'.1))).append_right ctx
              exact hpA.trans hpB
            have hterm_N : G.Derives ((rhsTerms rhs ++ w_ab_r).map Sum.inr ++ ctx)
                (((rhsTerms rhs ++ w_ab_r) ++ w_ctx).map Sum.inr) := by
              simpa [List.map_append] using hterm.append_left ((rhsTerms rhs ++ w_ab_r).map Sum.inr)
            have hN_le : (rhsVars rhs ++ N'.1).length ≤ r := hlen_bound F_bl hreach_N hterm_N
            have h1 : rest.length + 1 ≤ r := by simp at hM; omega
            have h2 : (rhsVars rhs).length + N'.1.length ≤ r := by simpa using hN_le
            refine ⟨hM, ⟨rhsVars rhs ++ N'.1, hN_le⟩, rhsTerms rhs ++ w_ab_r, w_v ++ w_bl_r,
              rhsTerms rhs ++ w_ab_r', attachIdx σ rhs ++ s_mid_r,
              ⟨F_bl, hFbl_sz⟩, hp_mid, hd_mid, ?_, ?_,
              hcfg_step_unary (hmem_pop_box htr ⟨rest, hrest_le⟩ N' h1 h2) hd_box_r⟩
            · rw [parikh_append, parikh_append, parikh_append]
              rw [← hpar_v, ← hpar_r]; abel
            · rw [parikh_append, parikh_append, hpw_ab_r']
  -- Combine soundness and completeness to prove `parikhImage G.lang = parikhImage g.language`:
  ext v
  simp only [mem_parikhImage]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [IndexedGrammar.mem_lang] at hw
    obtain ⟨t⟩ := exists_iTree_of_derives hw
    let F0 : CohortForest G [] [G.start] (w ++ []) := CohortForest.cons t .nil
    have hreach0 : ∃ s_full, s_full.Perm (cohortForm [] [G.start] ++ []) ∧
        G.Derives [Sum.inl (G.start, [])] s_full :=
      ⟨[Sum.inl (G.start, [])], List.Perm.refl _, .refl _⟩
    obtain ⟨_, w', hpw', hd'⟩ :=
      (hcomp_strong F0.size).1 [G.start] (w ++ []) F0 [] [] le_rfl hreach0 (.refl _)
    simp only [List.append_nil] at hpw'
    exact ⟨w', hd', hpw'⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨t, rfl⟩ := mem_cfg_language_iff_ptree.mp hw
    obtain ⟨s', hp', hd'⟩ := hsound_tree t.size t le_rfl
    obtain ⟨w', rfl, hpw⟩ := perm_map_inr_iff hp'
    exact ⟨w', IndexedGrammar.mem_lang.mpr hd', parikh_eq_of_perm hpw⟩

/-- Every uncontrolled index-`r` indexed grammar generates a semilinear language (letter-equivalent
to `cfgOfUfin G r`; cited in `main.tex:460, 1177`). -/
theorem isSemilinear_of_uncontrolledIndex {V I α : Type} [Finite V] [Finite I]
    {G : IndexedGrammar V I α} {r : ℕ} (hu : G.IsUncontrolledIndex r) :
    IsSemilinear G.lang := by
  by_cases hr0 : r = 0
  · subst hr0
    have hemp : G.lang = 0 := by
      ext w
      refine ⟨fun hw => ?_, fun h => False.elim h⟩
      have hle := IndexedGrammar.isUncontrolledIndex_iff.mp hu
        [Sum.inl (G.start, [])] w (.refl _) (IndexedGrammar.mem_lang.mp hw)
      simp at hle
    rw [hemp]; exact isSemilinear_zero
  have hr : 1 ≤ r := Nat.pos_of_ne_zero hr0
  have hpeq : LetterEquivalent G.lang (cfgOfUfin G r hr).language :=
    letterEquivalent_iff.mpr (parikhImage_cfgOfUfin hr hu)
  exact (isSemilinear_of_isContextFree ⟨cfgOfUfin G r hr, rfl⟩).of_letterEquivalent hpeq

/-- `ufinFamily` is a semilinear family of languages (cited in `main.tex:460, 1177`). -/
theorem isSemilinearFamily_ufinFamily : IsSemilinearFamily ufinFamily := by
  rw [isSemilinearFamily_iff]
  intro α _ L hL
  rcases mem_ufinFamily_iff.mp hL with ⟨V, I, _, _, G, huf, rfl⟩
  rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf with ⟨r, hu⟩
  exact isSemilinear_of_uncontrolledIndex hu

/-- `ilinFamily` is a semilinear family of languages. -/
theorem isSemilinearFamily_ilinFamily : IsSemilinearFamily ilinFamily :=
  isSemilinearFamily_iff.mpr fun α _ L hL =>
    isSemilinearFamily_iff.mp isSemilinearFamily_ufinFamily α L (ilinFamily_le_ufinFamily α hL)

/-- `irlinFamily` is a semilinear family of languages. -/
theorem isSemilinearFamily_irlinFamily : IsSemilinearFamily irlinFamily :=
  isSemilinearFamily_iff.mpr fun α _ L hL =>
    isSemilinearFamily_iff.mp isSemilinearFamily_ilinFamily α L (irlinFamily_le_ilinFamily α hL)

end UFINSemilinear

end Papers.arxiv_2212_01301
