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

public import Papers.arxiv_2212_01301.IndexedSemilinear

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Inverse Weak-Coding Closure of `ILIN` and `UFIN`

This module proves that linear indexed languages (`ILIN`) and uncontrolled finite-index indexed
languages (`UFIN`) are closed under inverse weak codings (`ilinFamily_invWeakCoding`,
`ufinFamily_invWeakCoding`), supporting the full trio theorems in `IndexedInterReg.lean`.

## Main results

- `Papers.arxiv_2212_01301.ilinFamily_invWeakCoding`: closure of `ilinFamily` under inverse
  weak codings.
- `Papers.arxiv_2212_01301.ufinFamily_invWeakCoding`: closure of `ufinFamily` under inverse
  weak codings.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section IndexedInvWeakCoding

/-! ### Helper: Derivation Trees and FilterMap Splitting -/

private lemma split_of_filterMap_eq {α β : Type} (f : α → Option β) :
    ∀ {s : List α} {l₁ l₂ : List β} {y : β},
      s.filterMap f = l₁ ++ y :: l₂ →
      ∃ pre post x, s = pre ++ x :: post ∧ f x = some y ∧
        pre.filterMap f = l₁ ∧ post.filterMap f = l₂
  | [], l₁, _, _, h => by cases l₁ <;> simp at h
  | a :: s, l₁, l₂, y, h => by
    cases hfa : f a with
    | none =>
      simp only [List.filterMap_cons, hfa] at h
      obtain ⟨pre, post, x, rfl, hfx, hpre, hpost⟩ := split_of_filterMap_eq f h
      exact ⟨a :: pre, post, x, rfl, hfx, by simp [hfa, hpre], hpost⟩
    | some b =>
      simp only [List.filterMap_cons, hfa] at h
      cases l₁ with
      | nil =>
        injection h with hby htail; subst hby
        exact ⟨[], s, a, rfl, hfa, rfl, htail⟩
      | cons b' l₁' =>
        injection h with hbb htail; subst hbb
        obtain ⟨pre, post, x, rfl, hfx, hpre, hpost⟩ := split_of_filterMap_eq f htail
        exact ⟨a :: pre, post, x, rfl, hfx, by simp [hfa, hpre], hpost⟩

private lemma formVars_eq_filterMap_length {V I α : Type} (s : IndexedForm V I α) :
    formVars s = (s.filterMap fun | Sum.inl x => some x | Sum.inr _ => none).length := by
  induction s with
  | nil => simp
  | cons x s ih => cases x <;> simp [ih]

private lemma eq_map_inr_of_filterMap_nil {V I α : Type} :
    ∀ {s : IndexedForm V I α},
      (s.filterMap fun | Sum.inl x => some x | Sum.inr _ => none) = [] →
      ∃ w : List α, s = w.map Sum.inr
  | [], _ => ⟨[], rfl⟩
  | Sum.inl _ :: _, h => by simp at h
  | Sum.inr a :: s, h => by
    simp only [List.filterMap_cons_none] at h
    obtain ⟨w, rfl⟩ := eq_map_inr_of_filterMap_nil h
    exact ⟨a :: w, rfl⟩

mutual
  private inductive TTree {V I α : Type} (G : IndexedGrammar V I α) :
      V → List I → List α → Type
    | copy {A σ rhs w} : (A, rhs) ∈ G.copyRules → TForest G σ rhs w → TTree G A σ w
    | push {A B f σ w} : (A, B, f) ∈ G.pushRules → TTree G B (f :: σ) w → TTree G A σ w
    | pop {A f σ rhs w} : (A, f, rhs) ∈ G.popRules → TForest G σ rhs w → TTree G A (f :: σ) w

  private inductive TForest {V I α : Type} (G : IndexedGrammar V I α) :
      List I → List (V ⊕ α) → List α → Type
    | nil (σ : List I) : TForest G σ [] []
    | consTerm {σ a rhs w} : TForest G σ rhs w → TForest G σ (Sum.inr a :: rhs) (a :: w)
    | consVar {σ C rhs w₁ w₂} : TTree G C σ w₁ → TForest G σ rhs w₂ →
        TForest G σ (Sum.inl C :: rhs) (w₁ ++ w₂)
end

mutual
  private def TTree.size {V I α : Type} {G : IndexedGrammar V I α} :
      ∀ {A σ w}, TTree G A σ w → ℕ
    | _, _, _, .copy _ ch => ch.size + 1
    | _, _, _, .push _ t => t.size + 1
    | _, _, _, .pop _ ch => ch.size + 1

  private def TForest.size {V I α : Type} {G : IndexedGrammar V I α} :
      ∀ {σ rhs w}, TForest G σ rhs w → ℕ
    | _, _, _, .nil _ => 0
    | _, _, _, .consTerm ch => ch.size
    | _, _, _, .consVar t ch => t.size + ch.size
end

private def tForest_peel_terms {V I α : Type} {G : IndexedGrammar V I α} {σ : List I} :
    ∀ (u₁ : List α) {rhs₂ : List (V ⊕ α)} {w : List α}
      (f : TForest G σ (u₁.map Sum.inr ++ rhs₂) w),
      Σ w₂ : List α, PLift (w = u₁ ++ w₂) × { f₂ : TForest G σ rhs₂ w₂ // f₂.size = f.size }
  | [], _, w, f => ⟨w, ⟨rfl⟩, ⟨f, rfl⟩⟩
  | a :: u₁, rhs₂, _, .consTerm f =>
      let ⟨w₂, ⟨heq⟩, ⟨f₂, hsz⟩⟩ := tForest_peel_terms u₁ f
      ⟨w₂, ⟨by simp [heq]⟩, ⟨f₂, hsz⟩⟩

private lemma tForest_eq_terms {V I α : Type} {G : IndexedGrammar V I α} {σ : List I} :
    ∀ (u₁ : List α) {w : List α}, TForest G σ (u₁.map Sum.inr) w → w = u₁
  | [], _, .nil _ => rfl
  | a :: u₁, _, .consTerm f => congrArg (a :: ·) (tForest_eq_terms u₁ f)

private inductive TFormForest {V I α : Type} (G : IndexedGrammar V I α) :
    IndexedForm V I α → List α → Type
  | nil : TFormForest G [] []
  | consTerm {a s w} : TFormForest G s w → TFormForest G (Sum.inr a :: s) (a :: w)
  | consVar {A σ s w₁ w₂} : TTree G A σ w₁ → TFormForest G s w₂ →
      TFormForest G (Sum.inl (A, σ) :: s) (w₁ ++ w₂)

private def TFormForest.append {V I α : Type} {G : IndexedGrammar V I α} :
    ∀ {s₁ s₂ w₁ w₂}, TFormForest G s₁ w₁ → TFormForest G s₂ w₂ →
      TFormForest G (s₁ ++ s₂) (w₁ ++ w₂)
  | _, _, _, _, .nil, f₂ => f₂
  | _, _, _, _, .consTerm f₁, f₂ => .consTerm (f₁.append f₂)
  | _, _, _, _, .consVar t f₁, f₂ => by
      simpa [List.append_assoc] using TFormForest.consVar t (f₁.append f₂)

private def tFormForest_of_terms {V I α : Type} (G : IndexedGrammar V I α) :
    ∀ (w : List α), TFormForest G (w.map Sum.inr) w
  | [] => .nil
  | _ :: w => .consTerm (tFormForest_of_terms G w)

private def tFormForest_split_append {V I α : Type} {G : IndexedGrammar V I α} :
    ∀ {s₁ s₂ w}, TFormForest G (s₁ ++ s₂) w →
      Σ w₁ w₂, PLift (w = w₁ ++ w₂) × TFormForest G s₁ w₁ × TFormForest G s₂ w₂
  | [], _, w, f => ⟨[], w, ⟨rfl⟩, .nil, f⟩
  | Sum.inr a :: s₁, s₂, _, .consTerm f =>
      let ⟨w₁, w₂, ⟨heq⟩, f₁, f₂⟩ := tFormForest_split_append f
      ⟨a :: w₁, w₂, ⟨by simp [heq]⟩, .consTerm f₁, f₂⟩
  | Sum.inl (_, _) :: s₁, s₂, _, .consVar t f =>
      let ⟨w₁, w₂, ⟨heq⟩, f₁, f₂⟩ := tFormForest_split_append f
      ⟨_ ++ w₁, w₂, ⟨by simp [heq, List.append_assoc]⟩, .consVar t f₁, f₂⟩

private lemma tFormForest_of_step {V I α : Type} {G : IndexedGrammar V I α}
    {s₁ s₂ : IndexedForm V I α} (hs : G.Step s₁ s₂) :
    ∀ {w}, TFormForest G s₂ w → Nonempty (TFormForest G s₁ w) := by
  intro w f
  have hTF : ∀ (σ : List I) (r : List (V ⊕ α)) (wm : List α),
      TFormForest G (attachIdx σ r) wm → Nonempty (TForest G σ r wm) := by
    intro σ r
    induction r with
    | nil => intro wm fm; cases fm; exact ⟨.nil σ⟩
    | cons x r ihr =>
      intro wm fm
      cases x with
      | inl C =>
        cases fm with
        | consVar t fm' => obtain ⟨ch⟩ := ihr _ fm'; exact ⟨.consVar t ch⟩
      | inr a =>
        cases fm with
        | consTerm fm' => obtain ⟨ch⟩ := ihr _ fm'; exact ⟨.consTerm ch⟩
  cases hs with
  | @copy pre post A σ rhs htr =>
    obtain ⟨w_pre, w_rest, ⟨heq1⟩, f_pre, f_rest⟩ :=
      tFormForest_split_append (s₁ := pre) (s₂ := attachIdx σ rhs ++ post)
        (by simpa [List.append_assoc] using f)
    obtain ⟨w_mid, w_post, ⟨heq2⟩, f_mid, f_post⟩ :=
      tFormForest_split_append (s₁ := attachIdx σ rhs) (s₂ := post) f_rest
    obtain ⟨ch⟩ := hTF σ rhs w_mid f_mid
    rw [heq1, heq2]
    exact ⟨f_pre.append (.consVar (.copy htr ch) f_post)⟩
  | @push pre post A B fIdx σ htr =>
    obtain ⟨w_pre, w_rest, ⟨heq1⟩, f_pre, f_rest⟩ :=
      tFormForest_split_append (s₁ := pre) (s₂ := Sum.inl (B, fIdx :: σ) :: post) f
    cases f_rest with
    | consVar t f_post =>
      rw [heq1]
      exact ⟨f_pre.append (.consVar (.push htr t) f_post)⟩
  | @pop pre post A fIdx σ rhs htr =>
    obtain ⟨w_pre, w_rest, ⟨heq1⟩, f_pre, f_rest⟩ :=
      tFormForest_split_append (s₁ := pre) (s₂ := attachIdx σ rhs ++ post)
        (by simpa [List.append_assoc] using f)
    obtain ⟨w_mid, w_post, ⟨heq2⟩, f_mid, f_post⟩ :=
      tFormForest_split_append (s₁ := attachIdx σ rhs) (s₂ := post) f_rest
    obtain ⟨ch⟩ := hTF σ rhs w_mid f_mid
    rw [heq1, heq2]
    exact ⟨f_pre.append (.consVar (.pop htr ch) f_post)⟩

private lemma exists_tTree_of_derives {V I α : Type} {G : IndexedGrammar V I α}
    {A : V} {σ : List I} {w : List α} (h : G.Derives [Sum.inl (A, σ)] (w.map Sum.inr)) :
    Nonempty (TTree G A σ w) := by
  have hF : ∀ {s₁ s₂}, G.Derives s₁ s₂ → Nonempty (TFormForest G s₂ w) →
      Nonempty (TFormForest G s₁ w) := by
    intro s₁ s₂ hd hf
    refine hd.head_induction_on (P := fun s₁ => Nonempty (TFormForest G s₁ w)) hf ?_
    intro _ _ hs _ ih
    obtain ⟨f⟩ := ih
    exact tFormForest_of_step hs f
  obtain ⟨f⟩ := hF h ⟨tFormForest_of_terms G w⟩
  cases f with
  | consVar t rest =>
    cases rest with
    | nil => exact ⟨by simpa using t⟩

/-! ### RHS Decomposition and `invWeakCodingIG` Construction -/

private def splitRHS {V α : Type} : List (V ⊕ α) → List (List α × V) × List α
  | [] => ([], [])
  | Sum.inl C :: xs =>
      let res := splitRHS xs
      (([], C) :: res.1, res.2)
  | Sum.inr a :: xs =>
      let res := splitRHS xs
      match res.1 with
      | [] => ([], a :: res.2)
      | (u, C) :: rest => ((a :: u, C) :: rest, res.2)

private lemma splitRHS_spec {V α : Type} (rhs : List (V ⊕ α)) :
    rhs = (splitRHS rhs).1.flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++
      (splitRHS rhs).2.map Sum.inr := by
  induction rhs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl C =>
      simp only [splitRHS, List.flatMap_cons, List.map_nil, List.nil_append, List.cons_append]
      exact congrArg (Sum.inl C :: ·) ih
    | inr a =>
      simp only [splitRHS]
      cases h1 : (splitRHS xs).1 with
      | nil =>
        rw [h1] at ih
        simp only [List.flatMap_nil, List.nil_append, List.map_cons] at ih ⊢
        exact congrArg (Sum.inr a :: ·) ih
      | cons p rest =>
        rcases p with ⟨u, C⟩
        rw [h1] at ih
        simp only [List.flatMap_cons, List.map_cons, List.cons_append] at ih ⊢
        exact congrArg (Sum.inr a :: ·) ih

private lemma splitRHS_vars {V α : Type} (rhs : List (V ⊕ α)) :
    (splitRHS rhs).1.map Prod.snd = rhsVars rhs := by
  induction rhs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | inl C => simp [splitRHS, ih]
    | inr a =>
      simp only [splitRHS, rhsVars_cons_inr]
      cases h1 : (splitRHS xs).1 with
      | nil => rw [h1] at ih; simpa using ih
      | cons p rest =>
        rcases p with ⟨u, C⟩
        rw [h1] at ih; simpa using ih

private lemma weakCoding_split_local {α β : Type} {h : Language.Hom β α} (hh : IsWeakCoding h)
    {w : List β} {v₁ v₂ : List α} (heq : h w = v₁ ++ v₂) :
    ∃ w₁ w₂ : List β, w = w₁ ++ w₂ ∧ h w₁ = v₁ ∧ h w₂ = v₂ := by
  induction w generalizing v₁ with
  | nil =>
    simp only [Language.Hom.map_nil] at heq
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp heq.symm
    exact ⟨[], [], rfl, by simp, by simp⟩
  | cons b w ih =>
    cases v₁ with
    | nil => exact ⟨[], b :: w, rfl, by simp, by simpa using heq⟩
    | cons a v₁' =>
      rw [Language.Hom.map_cons] at heq
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [hb, List.nil_append] at heq
        obtain ⟨w₁, w₂, rfl, hw1, hw2⟩ := ih heq
        exact ⟨b :: w₁, w₂, rfl, by rw [Language.Hom.map_cons, hb, List.nil_append, hw1], hw2⟩
      | cons c rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [hb, List.singleton_append, List.cons_append] at heq
        injection heq with hca htail; subst hca
        obtain ⟨w₁, w₂, rfl, hw1, hw2⟩ := ih htail
        exact ⟨b :: w₁, w₂, rfl, by rw [Language.Hom.map_cons, hb, hw1]; rfl, hw2⟩

private abbrev RuleId {V I α : Type} (G : IndexedGrammar V I α) :=
  ↥G.copyRules ⊕ ↥G.popRules

private def ruleRHS {V I α : Type} {G : IndexedGrammar V I α} : RuleId G → List (V ⊕ α)
  | Sum.inl r => r.1.2
  | Sum.inr r => r.1.2.2

private inductive InvVar {V I α : Type} (G : IndexedGrammar V I α) : Type
  | orig (A : V)
  | emitZero (r : RuleId G) (i : Fin ((splitRHS (ruleRHS r)).2.length + 1))
  | emitPost (r : RuleId G) (i : Fin ((splitRHS (ruleRHS r)).2.length + 1))
  | emitPre (r : RuleId G) (j : Fin (splitRHS (ruleRHS r)).1.length)
      (i : Fin (((splitRHS (ruleRHS r)).1[j.1]'j.2).1.length + 1))

private instance instFiniteInvVar {V I α : Type} [Finite V] (G : IndexedGrammar V I α) :
    Finite (InvVar G) := by
  let T := V ⊕
    (Σ r : RuleId G, Fin ((splitRHS (ruleRHS r)).2.length + 1)) ⊕
    (Σ r : RuleId G, Fin ((splitRHS (ruleRHS r)).2.length + 1)) ⊕
    (Σ r : RuleId G, Σ j : Fin (splitRHS (ruleRHS r)).1.length,
      Fin (((splitRHS (ruleRHS r)).1[j.1]'j.2).1.length + 1))
  let f : InvVar G → T
    | .orig A => Sum.inl A
    | .emitZero r i => Sum.inr (Sum.inl ⟨r, i⟩)
    | .emitPost r i => Sum.inr (Sum.inr (Sum.inl ⟨r, i⟩))
    | .emitPre r j i => Sum.inr (Sum.inr (Sum.inr ⟨r, j, i⟩))
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp only [f] at h <;> cases h <;> rfl
  exact Finite.of_injective f hinj

private def invWeakCodingIG {V I α β : Type} [Fintype β] [DecidableEq I]
    [DecidableEq α] [DecidableEq β] (G : IndexedGrammar V I α) [DecidableEq (InvVar G)]
    (h : Language.Hom β α) : IndexedGrammar (InvVar G) I β :=
  let cStart : Finset (InvVar G × List (InvVar G ⊕ β)) :=
    G.copyRules.attach.image fun r =>
      let rid : RuleId G := Sum.inl r
      if (splitRHS (ruleRHS rid)).1 = [] then
        (.orig r.1.1, [Sum.inl (.emitZero rid 0)])
      else
        (.orig r.1.1, [Sum.inl (.emitPost rid (Fin.last (splitRHS (ruleRHS rid)).2.length))])
  let allRid : Finset (RuleId G) := Finset.univ
  let cZero : Finset (InvVar G × List (InvVar G ⊕ β)) :=
    allRid.biUnion fun rid =>
      if (splitRHS (ruleRHS rid)).1 = [] then
        ((Finset.univ : Finset (Fin ((splitRHS (ruleRHS rid)).2.length + 1))).biUnion fun i =>
          ((Finset.univ : Finset β).filter (fun b => h [b] = [])).image (fun b =>
            (.emitZero rid i, [Sum.inr b, Sum.inl (.emitZero rid i)])) ∪
          (if hi : i.1 < (splitRHS (ruleRHS rid)).2.length then
            ((Finset.univ : Finset β).filter
              (fun b => h [b] = [(splitRHS (ruleRHS rid)).2[i.1]'hi])).image fun b =>
                (.emitZero rid i, [Sum.inr b, Sum.inl (.emitZero rid ⟨i.1 +
                  1, Nat.succ_lt_succ hi⟩)])
          else ∅)) ∪
        {(.emitZero rid (Fin.last (splitRHS (ruleRHS rid)).2.length), [])}
      else ∅
  let cPost : Finset (InvVar G × List (InvVar G ⊕ β)) :=
    allRid.biUnion fun rid =>
      ((Finset.univ : Finset (Fin ((splitRHS (ruleRHS rid)).2.length + 1))).biUnion fun i =>
        ((Finset.univ : Finset β).filter (fun b => h [b] = [])).image (fun b =>
          (.emitPost rid i, [Sum.inl (.emitPost rid i), Sum.inr b])) ∪
        (if hi : i.1 < (splitRHS (ruleRHS rid)).2.length then
          ((Finset.univ : Finset β).filter
            (fun b => h [b] = [(splitRHS (ruleRHS rid)).2[i.1]'hi])).image fun b =>
              (.emitPost rid ⟨i.1 + 1, Nat.succ_lt_succ hi⟩, [Sum.inl (.emitPost rid i), Sum.inr b])
        else ∅)) ∪
      {(.emitPost rid 0,
        (List.finRange (splitRHS (ruleRHS rid)).1.length).map fun j =>
          Sum.inl (.emitPre rid j 0))}
  let cPre : Finset (InvVar G × List (InvVar G ⊕ β)) :=
    allRid.biUnion fun rid =>
      (Finset.univ : Finset (Fin (splitRHS (ruleRHS rid)).1.length)).biUnion fun j =>
        ((Finset.univ : Finset (Fin (((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.length + 1))).biUnion
          fun i =>
            ((Finset.univ : Finset β).filter (fun b => h [b] = [])).image (fun b =>
              (.emitPre rid j i, [Sum.inr b, Sum.inl (.emitPre rid j i)])) ∪
            (if hi : i.1 < ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.length then
              ((Finset.univ : Finset β).filter
                (fun b => h [b] = [((splitRHS (ruleRHS rid)).1[j.1]'j.2).1[i.1]'hi])).image
                fun b => (.emitPre rid j i,
                  [Sum.inr b, Sum.inl (.emitPre rid j ⟨i.1 + 1, Nat.succ_lt_succ hi⟩)])
            else ∅)) ∪
        {(.emitPre rid j (Fin.last ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.length),
          [Sum.inl (.orig ((splitRHS (ruleRHS rid)).1[j.1]'j.2).2)])}
  let pPush : Finset (InvVar G × InvVar G × I) :=
    G.pushRules.image fun r => (.orig r.1, .orig r.2.1, r.2.2)
  let pPop : Finset (InvVar G × I × List (InvVar G ⊕ β)) :=
    G.popRules.attach.image fun r =>
      let rid : RuleId G := Sum.inr r
      if (splitRHS (ruleRHS rid)).1 = [] then
        (.orig r.1.1, r.1.2.1, [Sum.inl (.emitZero rid 0)])
      else
        (.orig r.1.1, r.1.2.1,
          [Sum.inl (.emitPost rid (Fin.last (splitRHS (ruleRHS rid)).2.length))])
  { start := .orig G.start
    copyRules := cStart ∪ (cZero ∪ (cPost ∪ cPre))
    pushRules := pPush
    popRules := pPop }

private lemma invWeakCodingIG_isLinear {V I α β : Type} [Fintype β] [DecidableEq I]
    [DecidableEq α] [DecidableEq β] {G : IndexedGrammar V I α} [DecidableEq (InvVar G)]
    (hlin : G.IsLinear) (h : Language.Hom β α) :
    (invWeakCodingIG G h).IsLinear := by
  rw [IndexedGrammar.isLinear_iff] at hlin ⊢
  constructor
  · intro rule hrule
    dsimp only [invWeakCodingIG] at hrule
    simp only [Finset.mem_union] at hrule
    rcases hrule with hS | hZ | hP | hPr
    · rcases Finset.mem_image.mp hS with ⟨r, _, rfl⟩
      split_ifs <;> simp
    · rcases Finset.mem_biUnion.mp hZ with ⟨rid, _, hmem⟩
      split_ifs at hmem with hnil
      · rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hm⟩
          rcases Finset.mem_union.mp hm with ha | hb
          · rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩; simp
          · split_ifs at hb with hi
            · rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩; simp
            · simp at hb
        · rw [Finset.mem_singleton] at h2; subst h2; simp
      · simp at hmem
    · rcases Finset.mem_biUnion.mp hP with ⟨rid, _, hmem⟩
      rcases Finset.mem_union.mp hmem with h1 | h2
      · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hm⟩
        rcases Finset.mem_union.mp hm with ha | hb
        · rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩; simp
        · split_ifs at hb with hi
          · rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩; simp
          · simp at hb
      · rw [Finset.mem_singleton] at h2; subst h2
        have hl : ∀ (l : List (Fin (splitRHS (ruleRHS rid)).1.length)),
            (rhsVars (l.map fun j =>
              (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))).length = l.length := by
          intro l; induction l with | nil => rfl | cons x l ih => simp [ih]
        have hvars : (rhsVars ((List.finRange (splitRHS (ruleRHS rid)).1.length).map
            fun j => (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))).length =
            (splitRHS (ruleRHS rid)).1.length := by
          simpa using hl (List.finRange _)
        rw [hvars]
        have hlen : (splitRHS (ruleRHS rid)).1.length = (rhsVars (ruleRHS rid)).length := by
          rw [← splitRHS_vars, List.length_map]
        rw [hlen]
        cases rid with
        | inl r => exact hlin.1 r.1 r.2
        | inr r => exact hlin.2 r.1 r.2
    · rcases Finset.mem_biUnion.mp hPr with ⟨rid, _, h1⟩
      rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hmem⟩
      rcases Finset.mem_union.mp hmem with h2 | h3
      · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hm⟩
        rcases Finset.mem_union.mp hm with ha | hb
        · rcases Finset.mem_image.mp ha with ⟨b, _, rfl⟩; simp
        · split_ifs at hb with hi
          · rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩; simp
          · simp at hb
      · rw [Finset.mem_singleton] at h3; subst h3; simp
  · intro rule hrule
    dsimp only [invWeakCodingIG] at hrule
    rcases Finset.mem_image.mp hrule with ⟨r, _, rfl⟩
    split_ifs <;> simp

private def invVarStack {V I α : Type} {G : IndexedGrammar V I α} :
    InvVar G × List I → V × List I
  | (.orig A, σ) => (A, σ)
  | (.emitZero (Sum.inl r) _, σ) => (r.1.1, σ)
  | (.emitZero (Sum.inr r) _, σ) => (r.1.1, r.1.2.1 :: σ)
  | (.emitPost (Sum.inl r) _, σ) => (r.1.1, σ)
  | (.emitPost (Sum.inr r) _, σ) => (r.1.1, r.1.2.1 :: σ)
  | (.emitPre r j _, σ) => (((splitRHS (ruleRHS r)).1[j.1]'j.2).2, σ)

private lemma invWeakCodingIG_isUncontrolledIndex {V I α β : Type} [Fintype β]
    [DecidableEq I] [DecidableEq α] [DecidableEq β] {G : IndexedGrammar V I α}
    [DecidableEq (InvVar G)] {r : ℕ} (hu : G.IsUncontrolledIndex r) (h : Language.Hom β α) :
    (invWeakCodingIG G h).IsUncontrolledIndex r := by
  let G' := invWeakCodingIG G h
  let fInv : ((InvVar G × List I) ⊕ β) → Option (V × List I)
    | Sum.inl x => some (invVarStack x)
    | Sum.inr _ => none
  let fOrig : ((V × List I) ⊕ α) → Option (V × List I)
    | Sum.inl x => some x
    | Sum.inr _ => none
  have hfm_attach : ∀ (σ : List I) (rhs : List (V ⊕ α)),
      (attachIdx σ rhs).filterMap fOrig = (rhsVars rhs).map (·, σ) := by
    intro σ rhs
    induction rhs with
    | nil => rfl
    | cons x rhs ih => cases x <;> simp [fOrig, ih]
  have hstep_sim : ∀ {s₁' s₂' : IndexedForm (InvVar G) I β} {s₁ : IndexedForm V I α},
      G'.Step s₁' s₂' → s₁'.filterMap fInv = s₁.filterMap fOrig →
      ∃ s₂ : IndexedForm V I α, G.Derives s₁ s₂ ∧ s₂'.filterMap fInv = s₂.filterMap fOrig := by
    intro s₁' s₂' s₁ hs hsim
    have hfire_rule : ∀ (rid : RuleId G) (σ : List I) (pre' post' : IndexedForm (InvVar G) I β)
        (v : InvVar G),
        invVarStack (v, σ) =
          (match rid with | Sum.inl r => (r.1.1, σ) | Sum.inr r => (r.1.1, r.1.2.1 :: σ)) →
        (pre' ++ Sum.inl (v, σ) :: post').filterMap fInv = s₁.filterMap fOrig →
        ∃ s₂ : IndexedForm V I α, G.Step s₁ s₂ ∧
          s₂.filterMap fOrig =
            pre'.filterMap fInv ++ (rhsVars (ruleRHS rid)).map (·, σ) ++ post'.filterMap fInv := by
      intro rid σ pre' post' v hv hsim'
      simp only [List.filterMap_append, List.filterMap_cons, fInv, hv] at hsim'
      obtain ⟨pre, post, x, rfl, hfx, hpre, hpost⟩ := split_of_filterMap_eq fOrig hsim'.symm
      cases x with
      | inr _ => simp [fOrig] at hfx
      | inl p =>
        simp only [fOrig, Option.some.injEq] at hfx
        cases rid with
        | inl rr =>
          rcases rr with ⟨⟨A₀, rhs₀⟩, hrr⟩
          dsimp only at hfx; subst hfx
          refine ⟨pre ++ attachIdx σ rhs₀ ++ post, IndexedGrammar.Step.copy hrr, ?_⟩
          simp [List.filterMap_append, hpre, hpost, hfm_attach, ruleRHS, fInv]
        | inr rr =>
          rcases rr with ⟨⟨A₀, f₀, rhs₀⟩, hrr⟩
          dsimp only at hfx; subst hfx
          refine ⟨pre ++ attachIdx σ rhs₀ ++ post, IndexedGrammar.Step.pop hrr, ?_⟩
          simp [List.filterMap_append, hpre, hpost, hfm_attach, ruleRHS, fInv]
    cases hs with
    | @copy pre' post' A σ rhs' htr' =>
      dsimp only [G', invWeakCodingIG] at htr'
      simp only [Finset.mem_union] at htr'
      rcases htr' with hS | hZ | hP | hPr
      · rcases Finset.mem_image.mp hS with ⟨rr, _, hEq⟩
        split_ifs at hEq with hnil
        · injection hEq with hA hrhs; subst hA; subst hrhs
          exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
        · injection hEq with hA hrhs; subst hA; subst hrhs
          exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
      · rcases Finset.mem_biUnion.mp hZ with ⟨rid, _, hmem⟩
        split_ifs at hmem with hnil
        · rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hm⟩
            rcases Finset.mem_union.mp hm with ha | hb
            · rcases Finset.mem_image.mp ha with ⟨b, _, hEq⟩
              injection hEq with hA hrhs; subst hA; subst hrhs
              exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
            · split_ifs at hb with hi
              · rcases Finset.mem_image.mp hb with ⟨b, _, hEq⟩
                injection hEq with hA hrhs; subst hA; subst hrhs
                refine ⟨s₁, .refl _, ?_⟩
                cases rid <;> simpa [List.filterMap_append, fInv, invVarStack] using hsim
              · simp at hb
          · rw [Finset.mem_singleton] at h2
            injection h2 with hA hrhs; subst hA; subst hrhs
            obtain ⟨s₂, hst, hs2⟩ := hfire_rule rid σ pre' post'
              (.emitZero rid (Fin.last (splitRHS (ruleRHS rid)).2.length))
              (by cases rid <;> rfl) hsim
            have hvars_nil : rhsVars (ruleRHS rid) = [] := by
              rw [← splitRHS_vars, hnil]; rfl
            refine ⟨s₂, .single hst, ?_⟩
            rw [hs2, hvars_nil]; simp [List.filterMap_append]
        · simp at hmem
      · rcases Finset.mem_biUnion.mp hP with ⟨rid, _, hmem⟩
        rcases Finset.mem_union.mp hmem with h1 | h2
        · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hm⟩
          rcases Finset.mem_union.mp hm with ha | hb
          · rcases Finset.mem_image.mp ha with ⟨b, _, hEq⟩
            injection hEq with hA hrhs; subst hA; subst hrhs
            exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
          · split_ifs at hb with hi
            · rcases Finset.mem_image.mp hb with ⟨b, _, hEq⟩
              injection hEq with hA hrhs; subst hA; subst hrhs
              refine ⟨s₁, .refl _, ?_⟩
              cases rid <;> simpa [List.filterMap_append, fInv, invVarStack] using hsim
            · simp at hb
        · rw [Finset.mem_singleton] at h2
          injection h2 with hA hrhs; subst hA; subst hrhs
          obtain ⟨s₂, hst, hs2⟩ := hfire_rule rid σ pre' post'
            (.emitPost rid 0) (by cases rid <;> rfl) hsim
          have hmid : (attachIdx σ ((List.finRange (splitRHS (ruleRHS rid)).1.length).map
              fun j => (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))).filterMap
              fInv = (rhsVars (ruleRHS rid)).map (·, σ) := by
            rw [← splitRHS_vars]
            let ps := (splitRHS (ruleRHS rid)).1
            have h1 : ∀ (l : List (Fin ps.length)),
                (attachIdx σ (l.map fun j =>
                  (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))).filterMap
                  fInv = l.map fun j => ((ps[j.1]'j.2).2, σ) := by
              intro l; induction l with
              | nil => rfl
              | cons x l ih =>
                rw [List.map_cons, attachIdx_cons_inl, List.filterMap_cons, List.map_cons]
                change ((ps[x.1]'x.2).2, σ) ::
                  (attachIdx σ (l.map fun j =>
                    (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))).filterMap fInv =
                  ((ps[x.1]'x.2).2, σ) :: l.map fun j => ((ps[j.1]'j.2).2, σ)
                rw [ih]
            rw [h1]
            refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_
            simp [ps]
          refine ⟨s₂, .single hst, ?_⟩
          rw [hs2, List.filterMap_append, List.filterMap_append, hmid]
      · rcases Finset.mem_biUnion.mp hPr with ⟨rid, _, h1⟩
        rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hmem⟩
        rcases Finset.mem_union.mp hmem with h2 | h3
        · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hm⟩
          rcases Finset.mem_union.mp hm with ha | hb
          · rcases Finset.mem_image.mp ha with ⟨b, _, hEq⟩
            injection hEq with hA hrhs; subst hA; subst hrhs
            exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
          · split_ifs at hb with hi
            · rcases Finset.mem_image.mp hb with ⟨b, _, hEq⟩
              injection hEq with hA hrhs; subst hA; subst hrhs
              exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
            · simp at hb
        · rw [Finset.mem_singleton] at h3
          injection h3 with hA hrhs; subst hA; subst hrhs
          exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
    | @push pre' post' A B f σ htr' =>
      dsimp only [G', invWeakCodingIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨⟨A₀, B₀, f₀⟩, htr, hEq⟩
      injection hEq with hA hpair; injection hpair with hB hf; subst hA; subst hB; subst hf
      simp only [List.filterMap_append, List.filterMap_cons, fInv, invVarStack] at hsim
      obtain ⟨pre, post, x, rfl, hfx, hpre, hpost⟩ := split_of_filterMap_eq fOrig hsim.symm
      cases x with
      | inr _ => simp [fOrig] at hfx
      | inl p =>
        simp only [fOrig, Option.some.injEq] at hfx; subst hfx
        refine ⟨pre ++ Sum.inl (B₀, f₀ :: σ) :: post, .single (IndexedGrammar.Step.push htr), ?_⟩
        simp [List.filterMap_append, fInv, fOrig, invVarStack, hpre, hpost]
    | @pop pre' post' A f σ rhs' htr' =>
      dsimp only [G', invWeakCodingIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨rr, _, hEq⟩
      split_ifs at hEq with hnil
      · injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
        exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
      · injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
        exact ⟨s₁, .refl _, by simpa [List.filterMap_append, fInv, invVarStack] using hsim⟩
  have hder_sim : ∀ {s₁' s₂' : IndexedForm (InvVar G) I β} {s₁ : IndexedForm V I α},
      G'.Derives s₁' s₂' → s₁'.filterMap fInv = s₁.filterMap fOrig →
      ∃ s₂ : IndexedForm V I α, G.Derives s₁ s₂ ∧ s₂'.filterMap fInv = s₂.filterMap fOrig := by
    intro s₁' s₂' s₁ hd hsim
    refine hd.tail_induction_on
      (P := fun s' => ∃ s : IndexedForm V I α, G.Derives s₁ s ∧
        s'.filterMap fInv = s.filterMap fOrig)
      ⟨s₁, .refl _, hsim⟩ ?_
    intro _ _ _ hs ⟨sb, hdb, hsb⟩
    obtain ⟨sc, hdc, hsc⟩ := hstep_sim hs hsb
    exact ⟨sc, hdb.trans hdc, hsc⟩
  rw [IndexedGrammar.isUncontrolledIndex_iff] at hu ⊢
  intro s' w' h1 h2
  obtain ⟨s, hd1, hsim1⟩ := hder_sim (s₁ := [Sum.inl (G.start, [])]) h1 rfl
  obtain ⟨s_end, hd2, hsim2⟩ := hder_sim h2 hsim1
  have hnil_end : (s_end.filterMap fun | Sum.inl x => some x | Sum.inr _ => none) = [] := by
    have h0 : ∀ u : List β,
        (u.map (Sum.inr : β → (InvVar G × List I) ⊕ β)).filterMap fInv = [] := by
      intro u
      induction u with
      | nil => rfl
      | cons b u ih => rw [List.map_cons, List.filterMap_cons]; exact ih
    exact hsim2.symm.trans (h0 w')
  obtain ⟨w, rfl⟩ := eq_map_inr_of_filterMap_nil hnil_end
  have hfv_eq : formVars s' = formVars s := by
    have hfv_inv : ∀ t : IndexedForm (InvVar G) I β, formVars t = (t.filterMap fInv).length := by
      intro t
      induction t with
      | nil => simp [formVars_nil]
      | cons x t ih =>
        cases x with
        | inl p =>
          rw [formVars_cons_inl, List.filterMap_cons]
          change formVars t + 1 = (invVarStack p :: t.filterMap fInv).length
          rw [List.length_cons, ih]
        | inr a =>
          rw [formVars_cons_inr, List.filterMap_cons]
          change formVars t = (t.filterMap fInv).length
          exact ih
    have hfv_orig : ∀ t : IndexedForm V I α, formVars t = (t.filterMap fOrig).length := by
      intro t
      induction t with
      | nil => simp [formVars_nil]
      | cons x t ih =>
        cases x with
        | inl p =>
          rw [formVars_cons_inl, List.filterMap_cons]
          change formVars t + 1 = (p :: t.filterMap fOrig).length
          rw [List.length_cons, ih]
        | inr a =>
          rw [formVars_cons_inr, List.filterMap_cons]
          change formVars t = (t.filterMap fOrig).length
          exact ih
    rw [hfv_inv, hfv_orig, hsim1]
  rw [hfv_eq]
  exact hu s w hd1 hd2

private lemma invWeakCodingIG_lang {V I α β : Type} [Fintype β] [DecidableEq I]
    [DecidableEq α] [DecidableEq β] (G : IndexedGrammar V I α) [DecidableEq (InvVar G)]
    {h : Language.Hom β α} (hh : IsWeakCoding h) :
    (invWeakCodingIG G h).lang = G.lang.preimage h := by
  let G' := invWeakCodingIG G h
  let projVar : InvVar G → List I → IndexedForm V I α
    | .orig A, σ => [Sum.inl (A, σ)]
    | .emitZero r i, _ => ((splitRHS (ruleRHS r)).2.drop i.1).map Sum.inr
    | .emitPost r i, σ =>
        (splitRHS (ruleRHS r)).1.flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl (p.2, σ)]) ++
          ((splitRHS (ruleRHS r)).2.take i.1).map Sum.inr
    | .emitPre r j i, σ =>
        (((splitRHS (ruleRHS r)).1[j.1]'j.2).1.drop i.1).map Sum.inr ++
          [Sum.inl (((splitRHS (ruleRHS r)).1[j.1]'j.2).2, σ)]
  let projForm : IndexedForm (InvVar G) I β → IndexedForm V I α := fun s' =>
    s'.flatMap fun
      | Sum.inl (v, σ) => projVar v σ
      | Sum.inr b => (h [b]).map Sum.inr
  have hproj_append : ∀ s₁' s₂', projForm (s₁' ++ s₂') = projForm s₁' ++ projForm s₂' := by
    intro s₁' s₂'; simp [projForm]
  have hproj_map_inr : ∀ w : List β, projForm (w.map Sum.inr) = (h w).map Sum.inr := by
    intro w
    induction w with
    | nil => simp [projForm]
    | cons b w ih =>
      rw [List.map_cons, Language.Hom.map_cons, List.map_append]
      simpa [projForm] using congrArg ((h [b]).map Sum.inr ++ ·) ih
  have hattach_split : ∀ (σ : List I) (rhs : List (V ⊕ α)),
      attachIdx σ rhs =
        (splitRHS rhs).1.flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl (p.2, σ)]) ++
          (splitRHS rhs).2.map Sum.inr := by
    intro σ rhs
    conv_lhs => rw [splitRHS_spec rhs]
    rw [attachIdx_append, attachIdx_map_inr]
    congr 1
    induction (splitRHS rhs).1 with
    | nil => rfl
    | cons p ps ih => simp [List.flatMap_cons, ih]
  have hsound_step : ∀ {s₁' s₂' : IndexedForm (InvVar G) I β},
      G'.Step s₁' s₂' → G.Derives (projForm s₁') (projForm s₂') := by
    intro s₁' s₂' hs
    cases hs with
    | @copy pre' post' A σ rhs' htr' =>
      rw [hproj_append, hproj_append, hproj_append]
      have hmid : G.Derives (projVar A σ) (projForm (attachIdx σ rhs')) →
          G.Derives (projForm pre' ++ (projVar A σ ++ projForm post'))
            (projForm pre' ++ (projForm (attachIdx σ rhs') ++ projForm post')) := fun hm =>
        (hm.append_right (projForm post')).append_left (projForm pre')
      simpa [projForm, List.append_assoc] using hmid <| by
        dsimp only [G', invWeakCodingIG] at htr'
        simp only [Finset.mem_union] at htr'
        rcases htr' with hS | hZ | hP | hPr
        · rcases Finset.mem_image.mp hS with ⟨rr, _, hEq⟩
          split_ifs at hEq with hnil
          · injection hEq with hA hrhs; subst hA; subst hrhs
            have hst := IndexedGrammar.Step.copy (G := G) (pre := []) (post := []) (σ := σ) rr.2
            have hat := hattach_split σ rr.1.2
            have hnil' : (splitRHS rr.1.2).1 = [] := hnil
            rw [hnil'] at hat
            simpa [projForm, projVar, ruleRHS, hat] using IndexedGrammar.Derives.single hst
          · injection hEq with hA hrhs; subst hA; subst hrhs
            have hst := IndexedGrammar.Step.copy (G := G) (pre := []) (post := []) (σ := σ) rr.2
            have hat := hattach_split σ rr.1.2
            simpa [projForm, projVar, ruleRHS, hat, Fin.val_last, ← List.map_take,
              List.take_length] using IndexedGrammar.Derives.single hst
        · rcases Finset.mem_biUnion.mp hZ with ⟨rid, _, hmem⟩
          split_ifs at hmem with hnil
          · rcases Finset.mem_union.mp hmem with h1 | h2
            · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hm⟩
              rcases Finset.mem_union.mp hm with ha | hb
              · rcases Finset.mem_image.mp ha with ⟨b, hbmem, hEq⟩
                have hb0 : h [b] = [] := (Finset.mem_filter.mp hbmem).2
                injection hEq with hA hrhs; subst hA; subst hrhs
                simpa [projForm, projVar, hb0] using IndexedGrammar.Derives.refl (G := G) _
              · split_ifs at hb with hi
                · rcases Finset.mem_image.mp hb with ⟨b, hbmem, hEq⟩
                  have hba : h [b] = [(splitRHS (ruleRHS rid)).2[i.1]'hi] :=
                    (Finset.mem_filter.mp hbmem).2
                  injection hEq with hA hrhs; subst hA; subst hrhs
                  simp only [projForm, projVar, attachIdx_cons_inr, attachIdx_cons_inl,
                    attachIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hba,
                    List.map_singleton, List.singleton_append]
                  rw [← List.map_cons, ← List.drop_eq_getElem_cons hi]
                  exact .refl _
                · simp at hb
            · rw [Finset.mem_singleton] at h2
              injection h2 with hA hrhs; subst hA; subst hrhs
              simp only [projForm, projVar, attachIdx_nil, List.flatMap_nil, Fin.val_last,
                List.drop_length, List.map_nil]
              exact .refl _
          · simp at hmem
        · rcases Finset.mem_biUnion.mp hP with ⟨rid, _, hmem⟩
          rcases Finset.mem_union.mp hmem with h1 | h2
          · rcases Finset.mem_biUnion.mp h1 with ⟨i, _, hm⟩
            rcases Finset.mem_union.mp hm with ha | hb
            · rcases Finset.mem_image.mp ha with ⟨b, hbmem, hEq⟩
              have hb0 : h [b] = [] := (Finset.mem_filter.mp hbmem).2
              injection hEq with hA hrhs; subst hA; subst hrhs
              simpa [projForm, projVar, hb0] using IndexedGrammar.Derives.refl (G := G) _
            · split_ifs at hb with hi
              · rcases Finset.mem_image.mp hb with ⟨b, hbmem, hEq⟩
                have hba : h [b] = [(splitRHS (ruleRHS rid)).2[i.1]'hi] :=
                  (Finset.mem_filter.mp hbmem).2
                injection hEq with hA hrhs; subst hA; subst hrhs
                simp only [projForm, projVar, attachIdx_cons_inl, attachIdx_cons_inr,
                  attachIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hba,
                  List.map_singleton, List.append_assoc]
                rw [List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton]
                exact .refl _
              · simp at hb
          · rw [Finset.mem_singleton] at h2
            injection h2 with hA hrhs; subst hA; subst hrhs
            let ps := (splitRHS (ruleRHS rid)).1
            have hfl : projForm (attachIdx σ ((List.finRange ps.length).map fun j =>
                (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))) =
                ps.flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl (p.2, σ)]) := by
              have hgen : ∀ (l : List (Fin ps.length)),
                  projForm (attachIdx σ (l.map fun j =>
                    (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))) =
                  l.flatMap fun j => (ps[j.1]'j.2).1.map Sum.inr ++ [Sum.inl ((ps[j.1]'j.2).2, σ)]
                := by
                intro l
                induction l with
                | nil => rfl
                | cons x l ih =>
                  rw [List.map_cons, attachIdx_cons_inl, List.flatMap_cons]
                  change ((ps[x.1]'x.2).1.map Sum.inr ++ [Sum.inl ((ps[x.1]'x.2).2, σ)]) ++
                    projForm (attachIdx σ (l.map fun j =>
                      (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β))) = _
                  rw [ih]
              rw [hgen]
              have hfin : (List.finRange ps.length).map (fun j => ps[j.1]'j.2) = ps := by
                refine List.ext_getElem (by simp) fun k hk₁ hk₂ => ?_; simp
              conv_rhs => rw [← hfin, List.flatMap_map]
            simp only [projVar, Fin.val_zero, List.take_zero, List.map_nil, List.append_nil]
            rw [hfl]
            exact .refl _
        · rcases Finset.mem_biUnion.mp hPr with ⟨rid, _, h1⟩
          rcases Finset.mem_biUnion.mp h1 with ⟨j, _, hmem⟩
          rcases Finset.mem_union.mp hmem with h2 | h3
          · rcases Finset.mem_biUnion.mp h2 with ⟨i, _, hm⟩
            rcases Finset.mem_union.mp hm with ha | hb
            · rcases Finset.mem_image.mp ha with ⟨b, hbmem, hEq⟩
              have hb0 : h [b] = [] := (Finset.mem_filter.mp hbmem).2
              injection hEq with hA hrhs; subst hA; subst hrhs
              simpa [projForm, projVar, hb0] using IndexedGrammar.Derives.refl (G := G) _
            · split_ifs at hb with hi
              · rcases Finset.mem_image.mp hb with ⟨b, hbmem, hEq⟩
                have hba : h [b] = [((splitRHS (ruleRHS rid)).1[j.1]'j.2).1[i.1]'hi] :=
                  (Finset.mem_filter.mp hbmem).2
                injection hEq with hA hrhs; subst hA; subst hrhs
                simp only [projForm, projVar, attachIdx_cons_inr, attachIdx_cons_inl,
                  attachIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, hba,
                  List.map_singleton, List.singleton_append]
                rw [← List.cons_append, ← List.map_cons, ← List.drop_eq_getElem_cons hi]
                exact .refl _
              · simp at hb
          · rw [Finset.mem_singleton] at h3
            injection h3 with hA hrhs; subst hA; subst hrhs
            simp only [projForm, projVar, attachIdx_cons_inl, attachIdx_nil, List.flatMap_cons,
              List.flatMap_nil, List.append_nil, Fin.val_last, List.drop_length, List.map_nil,
              List.nil_append]
            exact .refl _
    | @push pre' post' A B f σ htr' =>
      dsimp only [G', invWeakCodingIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨⟨A₀, B₀, f₀⟩, htr, hEq⟩
      injection hEq with hA hpair; injection hpair with hB hf; subst hA; subst hB; subst hf
      rw [hproj_append, hproj_append]
      simpa [projForm, projVar, List.append_assoc] using
        IndexedGrammar.Derives.single
          (IndexedGrammar.Step.push (G := G) (pre := projForm pre') (post := projForm post')
            (σ := σ) htr)
    | @pop pre' post' A f σ rhs' htr' =>
      dsimp only [G', invWeakCodingIG] at htr'
      rcases Finset.mem_image.mp htr' with ⟨rr, _, hEq⟩
      rw [hproj_append, hproj_append, hproj_append]
      split_ifs at hEq with hnil
      · injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
        have hst := IndexedGrammar.Step.pop (G := G) (pre := projForm pre')
          (post := projForm post') (σ := σ) rr.2
        have hat := hattach_split σ rr.1.2.2
        have hnil' : (splitRHS rr.1.2.2).1 = [] := hnil
        rw [hnil'] at hat
        simpa [projForm, projVar, ruleRHS, hat, List.append_assoc] using
          IndexedGrammar.Derives.single hst
      · injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
        have hst := IndexedGrammar.Step.pop (G := G) (pre := projForm pre')
          (post := projForm post') (σ := σ) rr.2
        have hat := hattach_split σ rr.1.2.2
        simpa [projForm, projVar, ruleRHS, hat, Fin.val_last, ← List.map_take, List.take_length,
          List.append_assoc] using IndexedGrammar.Derives.single hst
  -- Completeness helpers for `emitZero`, `emitPre`, `emitPost`:
  have hcomp_zero : ∀ (rid : RuleId G) (hnil : (splitRHS (ruleRHS rid)).1 = []) (σ : List I)
      (v : List β) (i : ℕ) (hi : i ≤ (splitRHS (ruleRHS rid)).2.length),
      h v = (splitRHS (ruleRHS rid)).2.drop i →
      G'.Derives [Sum.inl (.emitZero rid ⟨i, Nat.lt_succ_of_le hi⟩, σ)] (v.map Sum.inr) := by
    intro rid hnil σ v
    induction v with
    | nil =>
      intro i hi hv
      have hi_eq : i = (splitRHS (ruleRHS rid)).2.length := by
        have h1 : (splitRHS (ruleRHS rid)).2.drop i = [] := by simpa using hv.symm
        have := congrArg List.length h1; simp at this; omega
      subst hi_eq
      have hr : (InvVar.emitZero rid (Fin.last (splitRHS (ruleRHS rid)).2.length),
          ([] : List (InvVar G ⊕ β))) ∈ G'.copyRules := by
        dsimp only [G', invWeakCodingIG]
        refine Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _, ?_⟩))
        simp only [hnil, ↓reduceIte]
        exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      simpa [Fin.last] using IndexedGrammar.Derives.single
        (IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr)
    | cons b v ih =>
      intro i hi hv
      rw [Language.Hom.map_cons] at hv
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [hb, List.nil_append] at hv
        have hr : (InvVar.emitZero rid ⟨i, Nat.lt_succ_of_le hi⟩,
            [Sum.inr b, Sum.inl (.emitZero rid ⟨i, Nat.lt_succ_of_le hi⟩)]) ∈ G'.copyRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _, ?_⟩))
          simp only [hnil, ↓reduceIte]
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨⟨i, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _, Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)⟩)
        have h1 := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr
        simpa using (IndexedGrammar.Derives.single h1).trans
          ((ih i hi hv).append_left [Sum.inr b])
      | cons a rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        have hilt : i < (splitRHS (ruleRHS rid)).2.length := by
          by_contra hge
          have : (splitRHS (ruleRHS rid)).2.drop i = [] := List.drop_eq_nil_of_le (by omega)
          rw [this, hb] at hv; cases hv
        rw [List.drop_eq_getElem_cons hilt, hb, List.singleton_append] at hv
        injection hv with ha htail
        have hba : h [b] = [(splitRHS (ruleRHS rid)).2[i]'hilt] := by rw [hb, ha]
        have hr : (InvVar.emitZero rid ⟨i, Nat.lt_succ_of_le hi⟩,
            [Sum.inr b, Sum.inl (.emitZero rid ⟨i +
              1, Nat.succ_lt_succ hilt⟩)]) ∈ G'.copyRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _, ?_⟩))
          simp only [hnil, ↓reduceIte]
          refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨⟨i, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _, Finset.mem_union_right _ ?_⟩)
          simp only [hilt, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, rfl⟩
        have h1 := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr
        simpa using (IndexedGrammar.Derives.single h1).trans
          ((ih (i + 1) (Nat.succ_le_of_lt hilt) htail).append_left [Sum.inr b])
  have hcomp_pre : ∀ (rid : RuleId G) (j : Fin (splitRHS (ruleRHS rid)).1.length) (σ : List I)
      (v : List β) (i : ℕ) (hi : i ≤ ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.length),
      h v = ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.drop i →
      G'.Derives [Sum.inl (.emitPre rid j ⟨i, Nat.lt_succ_of_le hi⟩, σ)]
        (v.map Sum.inr ++ [Sum.inl (.orig ((splitRHS (ruleRHS rid)).1[j.1]'j.2).2, σ)]) := by
    intro rid j σ v
    induction v with
    | nil =>
      intro i hi hv
      have hi_eq : i = ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.length := by
        have h1 : ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.drop i = [] := by simpa using hv.symm
        have := congrArg List.length h1; simp at this; omega
      subst hi_eq
      have hr : (InvVar.emitPre rid j (Fin.last ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.length),
          [Sum.inl (.orig ((splitRHS (ruleRHS rid)).1[j.1]'j.2).2)]) ∈ G'.copyRules := by
        dsimp only [G', invWeakCodingIG]
        refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
              Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩⟩)))
      simpa [Fin.last] using IndexedGrammar.Derives.single
        (IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr)
    | cons b v ih =>
      intro i hi hv
      rw [Language.Hom.map_cons] at hv
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [hb, List.nil_append] at hv
        have hr : (InvVar.emitPre rid j ⟨i, Nat.lt_succ_of_le hi⟩,
            [Sum.inr b, Sum.inl (.emitPre rid j ⟨i, Nat.lt_succ_of_le hi⟩)]) ∈ G'.copyRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _,
                  Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)⟩)⟩⟩)))
        have h1 := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr
        simpa [List.append_assoc] using (IndexedGrammar.Derives.single h1).trans
          ((ih i hi hv).append_left [Sum.inr b])
      | cons a rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        have hilt : i < ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.length := by
          by_contra hge
          have : ((splitRHS (ruleRHS rid)).1[j.1]'j.2).1.drop i = [] :=
            List.drop_eq_nil_of_le (by omega)
          rw [this, hb] at hv; cases hv
        rw [List.drop_eq_getElem_cons hilt, hb, List.singleton_append] at hv
        injection hv with ha htail
        have hba : h [b] = [((splitRHS (ruleRHS rid)).1[j.1]'j.2).1[i]'hilt] := by rw [hb, ha]
        have hr : (InvVar.emitPre rid j ⟨i, Nat.lt_succ_of_le hi⟩,
            [Sum.inr b, Sum.inl (.emitPre rid j ⟨i + 1, Nat.succ_lt_succ hilt⟩)]) ∈
            G'.copyRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _,
              Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _,
                  Finset.mem_union_right _ ?_⟩)⟩⟩)))
          simp only [hilt, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, rfl⟩
        have h1 := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr
        simpa [List.append_assoc] using (IndexedGrammar.Derives.single h1).trans
          ((ih (i + 1) (Nat.succ_le_of_lt hilt) htail).append_left [Sum.inr b])
  have hcomp_post : ∀ (rid : RuleId G) (σ : List I) (v : List β) (i : ℕ)
      (hi : i ≤ (splitRHS (ruleRHS rid)).2.length),
      h v = (splitRHS (ruleRHS rid)).2.take i →
      G'.Derives [Sum.inl (.emitPost rid ⟨i, Nat.lt_succ_of_le hi⟩, σ)]
        ([Sum.inl (.emitPost rid 0, σ)] ++ v.map Sum.inr) := by
    intro rid σ v
    refine List.reverseRecOn v ?_ ?_
    · intro i hi hv
      have hi0 : i = 0 := by
        have h1 : (splitRHS (ruleRHS rid)).2.take i = [] := by simpa using hv.symm
        have := congrArg List.length h1
        rw [List.length_take, Nat.min_eq_left hi, List.length_nil] at this
        exact this
      subst hi0; exact .refl _
    · intro v b ih i hi hv
      rw [Language.Hom.map_append] at hv
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [hb, List.append_nil] at hv
        have hr : (InvVar.emitPost rid ⟨i, Nat.lt_succ_of_le hi⟩,
            [Sum.inl (.emitPost rid ⟨i, Nat.lt_succ_of_le hi⟩), Sum.inr b]) ∈ G'.copyRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _, Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _,
                Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, rfl⟩)⟩)⟩)))
        have h1 := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr
        have h2 := (ih i hi hv).append_right [Sum.inr b]
        simpa [List.map_append, List.append_assoc] using (IndexedGrammar.Derives.single h1).trans h2
      | cons a rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        have hipos : 0 < i := by
          by_contra h0
          have hi0 : i = 0 := by omega
          subst hi0; rw [hb] at hv; simp at hv
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hipos)
        have hi'lt : i' < (splitRHS (ruleRHS rid)).2.length := Nat.lt_of_succ_le hi
        rw [List.take_succ_eq_append_getElem hi'lt, hb] at hv
        have hlen_eq : (h v).length = ((splitRHS (ruleRHS rid)).2.take i').length := by
          have := congrArg List.length hv
          simp only [List.length_append, List.length_singleton, List.length_take] at this ⊢
          omega
        obtain ⟨hv_eq, hsing⟩ := List.append_inj hv hlen_eq
        injection hsing with ha _
        have hba : h [b] = [(splitRHS (ruleRHS rid)).2[i']'hi'lt] := by rw [hb, ha]
        have hr : (InvVar.emitPost rid ⟨i' + 1, Nat.succ_lt_succ hi'lt⟩,
            [Sum.inl (.emitPost rid ⟨i', Nat.lt_succ_of_lt hi'lt⟩), Sum.inr b]) ∈
            G'.copyRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _, Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨⟨i', Nat.lt_succ_of_lt hi'lt⟩, Finset.mem_univ _,
                Finset.mem_union_right _ ?_⟩)⟩)))
          simp only [hi'lt, ↓reduceDIte]
          exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, rfl⟩
        have h1 := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hr
        have h2 := (ih i' (Nat.le_of_lt hi'lt) hv_eq).append_right [Sum.inr b]
        simpa [List.map_append, List.append_assoc] using (IndexedGrammar.Derives.single h1).trans h2
  -- Completeness via strong induction on `TTree.size`:
  have hcomp_tree : ∀ (n : ℕ) {A : V} {σ : List I} {u : List α} (t : TTree G A σ u),
      t.size ≤ n → ∀ w : List β, h w = u →
      G'.Derives [Sum.inl (.orig A, σ)] (w.map Sum.inr) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ihn =>
      intro A σ u t hsz w hw
      have hcomp_rule : ∀ (rid : RuleId G) (σ' : List I) {u' : List α}
          (ch : TForest G σ' (ruleRHS rid) u'), ch.size < n →
          G'.Step [Sum.inl (.orig A, σ)]
            [Sum.inl (if (splitRHS (ruleRHS rid)).1 = [] then
              .emitZero rid 0
            else
              .emitPost rid (Fin.last (splitRHS (ruleRHS rid)).2.length), σ')] →
          ∀ w' : List β, h w' = u' →
          G'.Derives [Sum.inl (.orig A, σ)] (w'.map Sum.inr) := by
        intro rid σ' u' ch hch_lt hfirst w' hw'
        let ps := (splitRHS (ruleRHS rid)).1
        let tl := (splitRHS (ruleRHS rid)).2
        by_cases hnil : ps = []
        · simp only [ps, hnil, ↓reduceIte] at hfirst
          have hspec : ruleRHS rid = tl.map Sum.inr := by
            have := splitRHS_spec (ruleRHS rid)
            simpa [ps, tl, hnil] using this
          have hu'_eq : u' = tl := tForest_eq_terms tl (hspec ▸ ch)
          have h2 := hcomp_zero rid hnil σ' w' 0 (Nat.zero_le _) (by simpa [tl, hu'_eq] using hw')
          exact (IndexedGrammar.Derives.single hfirst).trans h2
        · simp only [ps, hnil, ↓reduceIte] at hfirst
          have hspawn : (InvVar.emitPost rid 0,
              (List.finRange ps.length).map fun j => Sum.inl (.emitPre rid j 0)) ∈
                G'.copyRules := by
            dsimp only [G', invWeakCodingIG]
            refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨rid, Finset.mem_univ _,
                Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩)))
          have hsp := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ') hspawn
          have hpeel_pairs : ∀ (m k : ℕ) (hk : k ≤ ps.length), ps.length - k = m →
              ∀ {u_rem : List α}
                (f : TForest G σ'
                  ((ps.drop k).flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++
                    tl.map Sum.inr) u_rem),
                f.size < n →
                ∀ w_rem : List β, h w_rem = u_rem →
                ∃ w_m w_tl : List β, w_rem = w_m ++ w_tl ∧ h w_tl = tl ∧
                  G'.Derives
                    (((List.finRange ps.length).drop k).map fun j =>
                      Sum.inl (.emitPre rid j 0, σ'))
                    (w_m.map Sum.inr) := by
            intro m
            induction m with
            | zero =>
              intro k hk hm u_rem f _ w_rem hw_rem
              have hk_eq : k = ps.length := by omega
              subst hk_eq
              have hdrop : ps.drop ps.length = [] := List.drop_eq_nil_of_le le_rfl
              have hfin : (List.finRange ps.length).drop ps.length = [] :=
                List.drop_eq_nil_of_le (by simp)
              rw [hdrop, List.flatMap_nil, List.nil_append] at f
              have hu_eq : u_rem = tl := tForest_eq_terms tl f
              exact ⟨[], w_rem, rfl, by simpa [hu_eq] using hw_rem, by rw [hfin]; exact .refl []⟩
            | succ m' ihm =>
              intro k hk hm u_rem f hf_lt w_rem hw_rem
              have hk_lt : k < ps.length := by omega
              let jk : Fin ps.length := ⟨k, hk_lt⟩
              let p := ps[k]'hk_lt
              have hdrop_ps : ps.drop k = p :: ps.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
              have hdrop_fin : (List.finRange ps.length).drop k =
                  jk :: (List.finRange ps.length).drop (k + 1) := by
                have hlt' : k < (List.finRange ps.length).length := by simpa using hk_lt
                rw [List.drop_eq_getElem_cons hlt']; simp [jk]
              have hform_eq :
                  (ps.drop k).flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++
                    tl.map Sum.inr =
                  p.1.map Sum.inr ++
                    (Sum.inl p.2 ::
                      ((ps.drop (k + 1)).flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++
                        tl.map Sum.inr)) := by
                rw [hdrop_ps, List.flatMap_cons, List.append_assoc, List.append_assoc,
                  List.singleton_append]
              let f_cast : TForest G σ'
                  (p.1.map Sum.inr ++
                    (Sum.inl p.2 ::
                      ((ps.drop (k + 1)).flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++
                        tl.map Sum.inr))) u_rem := hform_eq ▸ f
              have hf_cast_sz : f_cast.size = f.size := by
                dsimp only [f_cast]
                generalize p.1.map Sum.inr ++
                  (Sum.inl p.2 ::
                    ((ps.drop (k + 1)).flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++
                      tl.map Sum.inr)) = rhs₂ at hform_eq
                subst hform_eq; rfl
              obtain ⟨u₁, ⟨hu_eq1⟩, ⟨f₁, hsz1⟩⟩ := tForest_peel_terms p.1 f_cast
              cases f₁ with
              | @consVar _ _ _ u_C u_rest t_k f_rest =>
                have htk_lt : t_k.size < n := by
                  simp only [TForest.size] at hsz1; omega
                have hfr_lt : f_rest.size < n := by
                  simp only [TForest.size] at hsz1; omega
                rw [hu_eq1] at hw_rem
                obtain ⟨v_k, w_1, rfl, hvk, hw1⟩ := weakCoding_split_local hh hw_rem
                obtain ⟨w_C, w_rest, rfl, hwC, hwrest⟩ := weakCoding_split_local hh hw1
                obtain ⟨w_m2, w_tl, rfl, hwtl, hd_rest⟩ :=
                  ihm (k + 1) (by omega) (by omega) f_rest hfr_lt w_rest hwrest
                have hd_pre := hcomp_pre rid jk σ' v_k 0 (Nat.zero_le _) (by simpa [p,
                  jk] using hvk)
                have hd_C := ihn t_k.size htk_lt t_k le_rfl w_C hwC
                have hd_head : G'.Derives [Sum.inl (.emitPre rid jk 0, σ')]
                    ((v_k ++ w_C).map Sum.inr) := by
                  simpa [List.map_append] using hd_pre.trans (hd_C.append_left (v_k.map Sum.inr))
                refine ⟨v_k ++ w_C ++ w_m2, w_tl, by simp [List.append_assoc], hwtl, ?_⟩
                rw [hdrop_fin, List.map_cons]
                have h1 := hd_head.append_right (((List.finRange ps.length).drop (k + 1)).map
                  fun j => Sum.inl (.emitPre rid j 0, σ'))
                have h2 := hd_rest.append_left ((v_k ++ w_C).map Sum.inr)
                simpa [List.map_append] using h1.trans h2
          have hspec : ruleRHS rid =
              (ps.drop 0).flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++ tl.map Sum.inr :=
            by simpa [ps, tl] using splitRHS_spec (ruleRHS rid)
          have hch_sz_eq : (hspec ▸ ch : TForest G σ' _ u').size = ch.size := by
            generalize (ps.drop 0).flatMap (fun p => p.1.map Sum.inr ++ [Sum.inl p.2]) ++
              tl.map Sum.inr = rhs₂ at hspec
            subst hspec; rfl
          obtain ⟨w_m, w_tl, rfl, hwtl, hd_m⟩ :=
            hpeel_pairs ps.length 0 (Nat.zero_le _) (by omega) (hspec ▸ ch)
              (hch_sz_eq.symm ▸ hch_lt) w' hw'
          have hd_post := hcomp_post rid σ' w_tl tl.length le_rfl (by simpa [tl] using hwtl)
          have hd_sp : G'.Derives ([Sum.inl (.emitPost rid 0, σ')] ++ w_tl.map Sum.inr)
              (((List.finRange ps.length).map fun j => Sum.inl (.emitPre rid j 0, σ')) ++
                w_tl.map Sum.inr) := by
            have hatt : attachIdx σ' ((List.finRange ps.length).map fun j =>
                (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β)) =
                (List.finRange ps.length).map fun j => Sum.inl (.emitPre rid j 0, σ') := by
              have hl : ∀ (l : List (Fin ps.length)),
                  attachIdx σ' (l.map fun j => (Sum.inl (.emitPre rid j 0) : InvVar G ⊕ β)) =
                  l.map fun j => Sum.inl (.emitPre rid j 0, σ') := by
                intro l; induction l with
                | nil => rfl
                | cons x l ih => simp only [List.map_cons, attachIdx_cons_inl, ih]
              exact hl _
            have h1 := (IndexedGrammar.Derives.single hsp).append_right (w_tl.map Sum.inr)
            simp only [List.nil_append, List.append_nil] at h1
            rwa [hatt] at h1
          have hd_m0 : G'.Derives
              ((List.finRange ps.length).map fun j => Sum.inl (.emitPre rid j 0, σ'))
              (w_m.map Sum.inr) := by simpa using hd_m
          have hd_fin : G'.Derives
              (((List.finRange ps.length).map fun j => Sum.inl (.emitPre rid j 0, σ')) ++
                w_tl.map Sum.inr)
              ((w_m ++ w_tl).map Sum.inr) := by
            simpa [List.map_append] using hd_m0.append_right (w_tl.map Sum.inr)
          exact ((IndexedGrammar.Derives.single hfirst).trans
              (by simpa [Fin.last] using hd_post)).trans (hd_sp.trans hd_fin)
      cases t with
      | @push _ B fIdx _ _ htr tB =>
        have hp : (InvVar.orig A, InvVar.orig B, fIdx) ∈ G'.pushRules :=
          Finset.mem_image.mpr ⟨(A, B, fIdx), htr, rfl⟩
        have hst := IndexedGrammar.Step.push (G := G') (pre := []) (post := []) (σ := σ) hp
        have hlt : tB.size < n := by simp only [TTree.size] at hsz; omega
        exact (IndexedGrammar.Derives.single hst).trans (ihn tB.size hlt tB le_rfl w hw)
      | @copy _ _ rhs _ htr ch =>
        let rid : RuleId G := Sum.inl ⟨(A, rhs), htr⟩
        have hstart : (InvVar.orig A, [Sum.inl (if (splitRHS (ruleRHS rid)).1 = [] then
              .emitZero rid 0
            else
              .emitPost rid (Fin.last (splitRHS (ruleRHS rid)).2.length))]) ∈
            G'.copyRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨⟨(A, rhs), htr⟩, Finset.mem_attach _ _, ?_⟩)
          split_ifs <;> rfl
        have hst := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := σ) hstart
        have hlt : ch.size < n := by simp only [TTree.size] at hsz; omega
        exact hcomp_rule rid σ ch hlt (by simpa using hst) w hw
      | @pop _ fIdx σ' rhs _ htr ch =>
        let rid : RuleId G := Sum.inr ⟨(A, fIdx, rhs), htr⟩
        have hstart : (InvVar.orig A, fIdx, [Sum.inl (if (splitRHS (ruleRHS rid)).1 = [] then
              .emitZero rid 0
            else
              .emitPost rid (Fin.last (splitRHS (ruleRHS rid)).2.length))]) ∈
            G'.popRules := by
          dsimp only [G', invWeakCodingIG]
          refine Finset.mem_image.mpr ⟨⟨(A, fIdx, rhs), htr⟩, Finset.mem_attach _ _, ?_⟩
          split_ifs <;> rfl
        have hst := IndexedGrammar.Step.pop (G := G') (pre := []) (post := []) (σ := σ') hstart
        have hlt : ch.size < n := by simp only [TTree.size] at hsz; omega
        exact hcomp_rule rid σ' ch hlt (by simpa using hst) w hw
  ext w
  rw [IndexedGrammar.mem_lang, Language.mem_preimage, IndexedGrammar.mem_lang]
  constructor
  · intro hw
    have hsound : ∀ {s₁' s₂' : IndexedForm (InvVar G) I β}, G'.Derives s₁' s₂' →
        G.Derives (projForm s₁') (projForm s₂') := by
      intro s₁' s₂' hd
      refine hd.tail_induction_on
        (P := fun s' => G.Derives (projForm s₁') (projForm s')) (.refl _) ?_
      intro _ _ _ hs ih
      exact ih.trans (hsound_step hs)
    have h1 := hsound hw
    have hs0 : projForm [Sum.inl (G'.start, [])] = [Sum.inl (G.start, [])] := rfl
    rw [hs0, hproj_map_inr] at h1
    exact h1
  · intro hw
    obtain ⟨t⟩ := exists_tTree_of_derives hw
    exact hcomp_tree t.size t le_rfl w rfl

/-- `ilinFamily` is closed under inverse weak codings. -/
theorem ilinFamily_invWeakCoding {α β : Type} [Finite α] [Finite β] {L : Language α}
    {h : Language.Hom β α} (hL : L ∈ ilinFamily.mem α) (hh : IsWeakCoding h) :
    L.preimage h ∈ ilinFamily.mem β := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rcases mem_ilinFamily_iff.mp hL with ⟨V, I, _, _, G, hlin, rfl⟩
  exact mem_ilinFamily_iff.mpr
    ⟨InvVar G, I, inferInstance, inferInstance, invWeakCodingIG G h,
      invWeakCodingIG_isLinear hlin h, invWeakCodingIG_lang G hh⟩

/-- `ufinFamily` is closed under inverse weak codings. -/
theorem ufinFamily_invWeakCoding {α β : Type} [Finite α] [Finite β] {L : Language α}
    {h : Language.Hom β α} (hL : L ∈ ufinFamily.mem α) (hh : IsWeakCoding h) :
    L.preimage h ∈ ufinFamily.mem β := by
  classical
  let _ : Fintype β := Fintype.ofFinite β
  rcases mem_ufinFamily_iff.mp hL with ⟨V, I, _, _, G, huf, rfl⟩
  rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf with ⟨r, hu⟩
  exact mem_ufinFamily_iff.mpr
    ⟨InvVar G, I, inferInstance, inferInstance, invWeakCodingIG G h,
      IndexedGrammar.isUncontrolledFiniteIndex_iff.mpr ⟨r,
        invWeakCodingIG_isUncontrolledIndex hu h⟩,
      invWeakCodingIG_lang G hh⟩

end IndexedInvWeakCoding

end Papers.arxiv_2212_01301
