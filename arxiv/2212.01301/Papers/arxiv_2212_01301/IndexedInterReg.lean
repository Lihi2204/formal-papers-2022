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

public import Papers.arxiv_2212_01301.ET0LTrio
public import Papers.arxiv_2212_01301.FinCrossNTMSemilinear
public import Papers.arxiv_2212_01301.IndexedTrio
public import Papers.arxiv_2212_01301.KFlipPDASemilinear
public import Papers.arxiv_2212_01301.OrderedMPDASemilinear
public import Papers.arxiv_2212_01301.Section3

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Regular-Intersection Closure of `ILIN` and `UFIN`, Full Trio Theorems, and Section 3 Corollary

This module proves closure of `ilinFamily` and `ufinFamily` under intersection with regular
languages via the Bar-Hillel triple construction `interRegIG`, completes the full trio proofs
`isFullTrio_ilinFamily` and `isFullTrio_ufinFamily`, and establishes **Corollary (`main.tex:461`)**
for all six semilinear full trios.

## Main results

- `Papers.arxiv_2212_01301.ilinFamily_interReg`, `Papers.arxiv_2212_01301.ufinFamily_interReg`:
  closure of `ilinFamily` and `ufinFamily` under intersection with regular languages.
- `Papers.arxiv_2212_01301.isFullTrio_ilinFamily`: `ilinFamily` is a full trio.
- `Papers.arxiv_2212_01301.isFullTrio_ufinFamily`: `ufinFamily` is a full trio.
- `Papers.arxiv_2212_01301.cor_semilinear_fullAFL_six_families`: **Corollary (`main.tex:461`)** —
  `aflNcmClosure ℱ` is a semilinear full AFL for `cflFamily`, `et0lFinIdxFamily`, `ufinFamily`,
  `mpdaFamily`, `finCrossNTMFamily`, and `kFlipPDAFamily`.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section HomIG

private def mapRhs {V α β : Type} (h : Language.Hom α β) (rhs : List (V ⊕ α)) : List (V ⊕ β) :=
  rhs.flatMap fun
    | Sum.inl C => [Sum.inl C]
    | Sum.inr a => (h [a]).map Sum.inr

private def mapForm {V I α β : Type} (h : Language.Hom α β) (s : IndexedForm V I α) :
    IndexedForm V I β :=
  s.flatMap fun
    | Sum.inl x => [Sum.inl x]
    | Sum.inr a => (h [a]).map Sum.inr

private lemma rhsVars_mapRhs {V α β : Type} (h : Language.Hom α β) (rhs : List (V ⊕ α)) :
    rhsVars (mapRhs h rhs) = rhsVars rhs := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl C =>
      simp only [mapRhs, List.flatMap_cons, List.singleton_append, rhsVars_cons_inl] at ih ⊢
      exact congrArg (C :: ·) ih
    | inr a =>
      have hnil : rhsVars (V := V) ((h [a]).map Sum.inr) = [] := by
        induction h [a] with | nil => rfl | cons b u ihu => simp [ihu]
      simp only [mapRhs, List.flatMap_cons, rhsVars_append, hnil, List.nil_append,
        rhsVars_cons_inr] at ih ⊢
      exact ih

private lemma mapForm_append {V I α β : Type} (h : Language.Hom α β) (s₁ s₂ : IndexedForm V I α) :
    mapForm h (s₁ ++ s₂) = mapForm h s₁ ++ mapForm h s₂ := by
  simp [mapForm]

private lemma mapForm_attachIdx {V I α β : Type} (h : Language.Hom α β) (σ : List I)
    (rhs : List (V ⊕ α)) :
    mapForm h (attachIdx σ rhs) = attachIdx σ (mapRhs h rhs) := by
  induction rhs with
  | nil => rfl
  | cons x rhs ih =>
    cases x with
    | inl C =>
      simp only [mapForm, mapRhs, attachIdx_cons_inl, List.flatMap_cons, List.singleton_append]
        at ih ⊢
      exact congrArg (Sum.inl (C, σ) :: ·) ih
    | inr a =>
      simp only [mapForm, mapRhs, attachIdx_cons_inr, List.flatMap_cons, attachIdx_append,
        attachIdx_map_inr] at ih ⊢
      exact congrArg ((h [a]).map Sum.inr ++ ·) ih

private lemma mapForm_map_inr {V I α β : Type} (h : Language.Hom α β) (w : List α) :
    mapForm (V := V) (I := I) h (w.map Sum.inr) = (h w).map Sum.inr := by
  induction w with
  | nil => simp [mapForm]
  | cons a w ih =>
    rw [List.map_cons, Language.Hom.map_cons, List.map_append]
    simpa [mapForm] using congrArg ((h [a]).map Sum.inr ++ ·) ih

private lemma formVars_mapForm {V I α β : Type} (h : Language.Hom α β) (s : IndexedForm V I α) :
    formVars (mapForm h s) = formVars s := by
  induction s with
  | nil => simp [mapForm]
  | cons x s ih =>
    cases x with
    | inl p =>
      simp only [mapForm, List.flatMap_cons, List.singleton_append, formVars_cons_inl] at ih ⊢
      exact congrArg (· + 1) ih
    | inr a =>
      simp only [mapForm, List.flatMap_cons, formVars_append, formVars_map_inr, Nat.zero_add,
        formVars_cons_inr] at ih ⊢
      exact ih

private lemma mapForm_split_inl {V I α β : Type} (h : Language.Hom α β) :
    ∀ {s : IndexedForm V I α} {pre' post' : IndexedForm V I β} {x : V × List I},
      mapForm h s = pre' ++ Sum.inl x :: post' →
      ∃ pre post : IndexedForm V I α,
        s = pre ++ Sum.inl x :: post ∧ pre' = mapForm h pre ∧ post' = mapForm h post
  | [], pre', _, x, heq => by
      simp [mapForm] at heq
  | Sum.inl y :: s, pre', post', x, heq => by
      simp only [mapForm, List.flatMap_cons, List.singleton_append] at heq
      cases pre' with
      | nil =>
        injection heq with hxy hrest
        injection hxy with hxy; subst hxy
        exact ⟨[], s, rfl, rfl, hrest.symm⟩
      | cons z pre'' =>
        injection heq with hzy hrest; subst hzy
        obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapForm_split_inl h hrest
        exact ⟨Sum.inl y :: pre, post, rfl, by simp [mapForm], rfl⟩
  | Sum.inr a :: s, pre', post', x, heq => by
      simp only [mapForm, List.flatMap_cons] at heq
      have hlen : ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β)).length ≤ pre'.length := by
        by_contra hlt
        have hlt' : pre'.length < (h [a]).length := by simpa using hlt
        have hget := congrArg (fun l => l[pre'.length]?) heq
        have hl : ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β) ++
            s.flatMap fun | Sum.inl y => [Sum.inl y] | Sum.inr c => (h [c]).map Sum.inr)[
              pre'.length]? = some (Sum.inr ((h [a])[pre'.length]'hlt')) := by
          rw [List.getElem?_append_left (by simpa using hlt'), List.getElem?_map,
            List.getElem?_eq_getElem hlt']; rfl
        have hr : (pre' ++ Sum.inl x :: post')[pre'.length]? = some (Sum.inl x) := by
          rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
        rw [hl, hr] at hget; simp at hget
      let pre'' := pre'.drop (h [a]).length
      have htake : pre'.take (h [a]).length = (h [a]).map Sum.inr := by
        have h1 := congrArg (List.take (h [a]).length) heq
        have hle_m : (h [a]).length ≤ ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β)).length := by
          simp
        have hge_m : ((h [a]).map (Sum.inr : β → (V × List I) ⊕ β)).length ≤ (h [a]).length := by
          simp
        rw [List.take_append_of_le_length hle_m, List.take_of_length_le hge_m,
          List.take_append_of_le_length (by simpa using hlen)] at h1
        exact h1.symm
      have hpre'_eq : pre' = (h [a]).map Sum.inr ++ pre'' := by
        conv_lhs => rw [← List.take_append_drop (h [a]).length pre']
        rw [htake]
      rw [hpre'_eq, List.append_assoc] at heq
      have htail : mapForm h s = pre'' ++ Sum.inl x :: post' :=
        List.append_cancel_left heq
      obtain ⟨pre, post, rfl, hpre_eq, rfl⟩ := mapForm_split_inl h htail
      exact ⟨Sum.inr a :: pre, post, rfl, by simp [mapForm, hpre'_eq, hpre_eq], rfl⟩

private def homIG {V I α β : Type} [DecidableEq V] [DecidableEq I] [DecidableEq β]
    (G : IndexedGrammar V I α) (h : Language.Hom α β) : IndexedGrammar V I β :=
  { start := G.start
    copyRules := G.copyRules.image fun r => (r.1, mapRhs h r.2)
    pushRules := G.pushRules
    popRules := G.popRules.image fun r => (r.1, r.2.1, mapRhs h r.2.2) }

private lemma homIG_step_forward {V I α β : Type} [DecidableEq V] [DecidableEq I] [DecidableEq β]
    {G : IndexedGrammar V I α} (h : Language.Hom α β) {s₁ s₂ : IndexedForm V I α}
    (hs : G.Step s₁ s₂) :
    (homIG G h).Step (mapForm h s₁) (mapForm h s₂) := by
  cases hs with
  | @copy pre post A σ rhs htr =>
    have htr' : (A, mapRhs h rhs) ∈ (homIG G h).copyRules :=
      Finset.mem_image.mpr ⟨(A, rhs), htr, rfl⟩
    have hst := IndexedGrammar.Step.copy (G := homIG G h) (pre := mapForm h pre)
      (post := mapForm h post) (σ := σ) htr'
    rw [mapForm_append, mapForm_append, mapForm_append, mapForm_attachIdx]
    simpa [mapForm] using hst
  | @push pre post A B f σ htr =>
    have hst := IndexedGrammar.Step.push (G := homIG G h) (pre := mapForm h pre)
      (post := mapForm h post) (σ := σ) htr
    rw [mapForm_append, mapForm_append]
    simpa [mapForm] using hst
  | @pop pre post A f σ rhs htr =>
    have htr' : (A, f, mapRhs h rhs) ∈ (homIG G h).popRules :=
      Finset.mem_image.mpr ⟨(A, f, rhs), htr, rfl⟩
    have hst := IndexedGrammar.Step.pop (G := homIG G h) (pre := mapForm h pre)
      (post := mapForm h post) (σ := σ) htr'
    rw [mapForm_append, mapForm_append, mapForm_append, mapForm_attachIdx]
    simpa [mapForm] using hst

private lemma homIG_step_backward {V I α β : Type} [DecidableEq V] [DecidableEq I] [DecidableEq β]
    {G : IndexedGrammar V I α} (h : Language.Hom α β) {s₁ : IndexedForm V I α}
    {s₂' : IndexedForm V I β} (hs : (homIG G h).Step (mapForm h s₁) s₂') :
    ∃ s₂ : IndexedForm V I α, s₂' = mapForm h s₂ ∧ G.Step s₁ s₂ := by
  generalize heq : mapForm h s₁ = s₁' at hs
  cases hs with
  | @copy pre' post' A σ rhs' htr' =>
    obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapForm_split_inl h heq
    rcases Finset.mem_image.mp htr' with ⟨⟨A₀, rhs⟩, htr, hpair⟩
    injection hpair with hA hrhs; subst hA; subst hrhs
    refine ⟨pre ++ attachIdx σ rhs ++ post, ?_, IndexedGrammar.Step.copy htr⟩
    simp [mapForm_append, mapForm_attachIdx]
  | @push pre' post' A B f σ htr' =>
    obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapForm_split_inl h heq
    refine ⟨pre ++ Sum.inl (B, f :: σ) :: post, ?_, IndexedGrammar.Step.push htr'⟩
    rw [mapForm_append]; rfl
  | @pop pre' post' A f σ rhs' htr' =>
    obtain ⟨pre, post, rfl, rfl, rfl⟩ := mapForm_split_inl h heq
    rcases Finset.mem_image.mp htr' with ⟨⟨A₀, f₀, rhs⟩, htr, hpair⟩
    injection hpair with hA hpair'; injection hpair' with hf hrhs
    subst hA; subst hf; subst hrhs
    refine ⟨pre ++ attachIdx σ rhs ++ post, ?_, IndexedGrammar.Step.pop htr⟩
    simp [mapForm_append, mapForm_attachIdx]

private lemma homIG_derives_backward {V I α β : Type} [DecidableEq V] [DecidableEq I]
    [DecidableEq β] {G : IndexedGrammar V I α} (h : Language.Hom α β)
    {s₁ : IndexedForm V I α} {s₂' : IndexedForm V I β}
    (hd : (homIG G h).Derives (mapForm h s₁) s₂') :
    ∃ s₂ : IndexedForm V I α, s₂' = mapForm h s₂ ∧ G.Derives s₁ s₂ := by
  refine hd.tail_induction_on
    (P := fun s' => ∃ s : IndexedForm V I α, s' = mapForm h s ∧ G.Derives s₁ s)
    ⟨s₁, rfl, .refl _⟩ ?_
  intro b c _ hstep ⟨sb, hbeq, hdb⟩
  subst hbeq
  obtain ⟨sc, rfl, hsc⟩ := homIG_step_backward h hstep
  exact ⟨sc, rfl, hdb.trans (.single hsc)⟩

private lemma eq_map_inr_of_formVars_zero {V I α : Type} :
    ∀ {s : IndexedForm V I α}, formVars s = 0 → ∃ w : List α, s = w.map Sum.inr
  | [], _ => ⟨[], rfl⟩
  | Sum.inl _ :: _, h => by simp at h
  | Sum.inr a :: s, h => by
    simp only [formVars_cons_inr] at h
    obtain ⟨w, rfl⟩ := eq_map_inr_of_formVars_zero h
    exact ⟨a :: w, rfl⟩

private lemma homIG_lang {V I α β : Type} [DecidableEq V] [DecidableEq I] [DecidableEq β]
    (G : IndexedGrammar V I α) (h : Language.Hom α β) :
    (homIG G h).lang = G.lang.image h := by
  ext w'
  rw [IndexedGrammar.mem_lang, Language.mem_image]
  constructor
  · intro hw'
    have h0 : mapForm (V := V) (I := I) h [Sum.inl (G.start, [])] = [Sum.inl (G.start, [])] := rfl
    obtain ⟨s, hs_eq, hder⟩ := homIG_derives_backward h (h0.symm ▸ hw')
    have hfv : formVars s = 0 := by
      have := formVars_mapForm h s
      rw [← hs_eq, formVars_map_inr] at this
      exact this.symm
    obtain ⟨w, rfl⟩ := eq_map_inr_of_formVars_zero hfv
    rw [mapForm_map_inr] at hs_eq
    have hww' : h w = w' := by
      have h1 := congrArg (List.filterMap fun | Sum.inl _ => none | Sum.inr b => some b) hs_eq
      have hfm_m : ∀ u : List β,
          (u.map (Sum.inr : β → (V × List I) ⊕ β)).filterMap
            (fun | Sum.inl _ => none | Sum.inr b => some b) = u := by
        intro u; induction u with | nil => rfl | cons b u ih => simp [ih]
      rw [hfm_m, hfm_m] at h1
      exact h1.symm
    exact ⟨w, IndexedGrammar.mem_lang.mpr hder, hww'⟩
  · rintro ⟨w, hw, rfl⟩
    have hder := IndexedGrammar.mem_lang.mp hw
    have hlift : ∀ {s₁ s₂ : IndexedForm V I α}, G.Derives s₁ s₂ →
        (homIG G h).Derives (mapForm h s₁) (mapForm h s₂) := by
      intro s₁ s₂ hd
      refine hd.tail_induction_on
        (P := fun s => (homIG G h).Derives (mapForm h s₁) (mapForm h s)) (.refl _) ?_
      intro _ _ _ hs ih
      exact ih.trans (.single (homIG_step_forward h hs))
    have hres := hlift hder
    have h0 : mapForm (V := V) (I := I) h [Sum.inl (G.start, [])] = [Sum.inl (G.start, [])] := rfl
    rw [h0, mapForm_map_inr] at hres
    exact hres

private lemma homIG_isLinear {V I α β : Type} [DecidableEq V] [DecidableEq I] [DecidableEq β]
    {G : IndexedGrammar V I α} (hlin : G.IsLinear) (h : Language.Hom α β) :
    (homIG G h).IsLinear := by
  rw [IndexedGrammar.isLinear_iff] at hlin ⊢
  constructor
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
    simpa [rhsVars_mapRhs] using hlin.1 r₀ hr₀
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨r₀, hr₀, rfl⟩
    simpa [rhsVars_mapRhs] using hlin.2 r₀ hr₀

private lemma homIG_isUncontrolledIndex {V I α β : Type} [DecidableEq V] [DecidableEq I]
    [DecidableEq β] {G : IndexedGrammar V I α} {r : ℕ} (hu : G.IsUncontrolledIndex r)
    (h : Language.Hom α β) :
    (homIG G h).IsUncontrolledIndex r := by
  rw [IndexedGrammar.isUncontrolledIndex_iff] at hu ⊢
  intro s' w' h1 h2
  have h0 : mapForm (V := V) (I := I) h [Sum.inl (G.start, [])] = [Sum.inl (G.start, [])] := rfl
  obtain ⟨s, rfl, hd1⟩ := homIG_derives_backward h (h0.symm ▸ h1)
  obtain ⟨s_end, hse_eq, hd2⟩ := homIG_derives_backward h h2
  have hfv : formVars s_end = 0 := by
    have := formVars_mapForm h s_end
    rw [← hse_eq, formVars_map_inr] at this
    exact this.symm
  obtain ⟨w, rfl⟩ := eq_map_inr_of_formVars_zero hfv
  rw [formVars_mapForm]
  exact hu s w hd1 hd2

/-- `ilinFamily` is closed under homomorphisms. -/
theorem ilinFamily_hom {α β : Type} [Finite α] [Finite β] {L : Language α}
    (hL : L ∈ ilinFamily.mem α) (h : Language.Hom α β) : L.image h ∈ ilinFamily.mem β := by
  classical
  rcases mem_ilinFamily_iff.mp hL with ⟨V, I, _, _, G, hlin, rfl⟩
  exact mem_ilinFamily_iff.mpr
    ⟨V, I, inferInstance, inferInstance, homIG G h, homIG_isLinear hlin h, homIG_lang G h⟩

/-- `ufinFamily` is closed under homomorphisms. -/
theorem ufinFamily_hom {α β : Type} [Finite α] [Finite β] {L : Language α}
    (hL : L ∈ ufinFamily.mem α) (h : Language.Hom α β) : L.image h ∈ ufinFamily.mem β := by
  classical
  rcases mem_ufinFamily_iff.mp hL with ⟨V, I, _, _, G, huf, rfl⟩
  rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf with ⟨r, hu⟩
  exact mem_ufinFamily_iff.mpr
    ⟨V, I, inferInstance, inferInstance, homIG G h,
      IndexedGrammar.isUncontrolledFiniteIndex_iff.mpr ⟨r, homIG_isUncontrolledIndex hu h⟩,
      homIG_lang G h⟩

end HomIG

section InterRegIG

/-- A state sequence `qs` threads validly across `rhs` under DFA `D` when every terminal symbol
advances the DFA state according to `D.tr`. -/
def validThread {V Q α : Type} (D : DA.FinAcc Q α) (rhs : List (V ⊕ α))
    (qs : Fin (rhs.length + 1) → Q) : Prop :=
  ∀ (i : Fin rhs.length) (a : α), rhs[i.1]'i.2 = Sum.inr a → qs i.succ = D.tr (qs i.castSucc) a

theorem validThread_iff {V Q α : Type} {D : DA.FinAcc Q α} {rhs : List (V ⊕ α)}
    {qs : Fin (rhs.length + 1) → Q} :
    validThread D rhs qs ↔
      ∀ (i : Fin rhs.length) (a : α),
        rhs[i.1]'i.2 = Sum.inr a → qs i.succ = D.tr (qs i.castSucc) a := by rfl

/-- Decorate each nonterminal in `rhs` with its start/end DFA state pair from `qs`. -/
def threadRhs {V Q α : Type} (rhs : List (V ⊕ α)) (qs : Fin (rhs.length + 1) → Q) :
    List (Option (Q × V × Q) ⊕ α) :=
  (List.finRange rhs.length).map fun i =>
    match rhs[i.1]'i.2 with
    | Sum.inl C => Sum.inl (some (qs i.castSucc, C, qs i.succ))
    | Sum.inr a => Sum.inr a

theorem length_threadRhs {V Q α : Type} (rhs : List (V ⊕ α)) (qs : Fin (rhs.length + 1) → Q) :
    (threadRhs rhs qs).length = rhs.length := by
  simp [threadRhs]

theorem getElem_threadRhs {V Q α : Type} (rhs : List (V ⊕ α)) (qs : Fin (rhs.length + 1) → Q)
    (k : ℕ) (hk : k < (threadRhs rhs qs).length) :
    (threadRhs rhs qs)[k]'hk =
      match rhs[k]'(by simpa [length_threadRhs] using hk) with
      | Sum.inl C => Sum.inl (some (qs ⟨k, by have := length_threadRhs rhs qs; omega⟩, C,
          qs ⟨k + 1, by have := length_threadRhs rhs qs; omega⟩))
      | Sum.inr a => Sum.inr a := by
  have hkr : k < rhs.length := by simpa [length_threadRhs] using hk
  simp only [threadRhs, List.getElem_map, List.getElem_finRange]
  rfl

private def projInterSym {V I Q α : Type} (v₀ : V) :
    ((Option (Q × V × Q) × List I) ⊕ α) → ((V × List I) ⊕ α)
  | Sum.inl (none, σ) => Sum.inl (v₀, σ)
  | Sum.inl (some (_, A, _), σ) => Sum.inl (A, σ)
  | Sum.inr a => Sum.inr a

private lemma formVars_map_projInterSym {V I Q α : Type} (v₀ : V)
    (s : IndexedForm (Option (Q × V × Q)) I α) :
    formVars (s.map (projInterSym v₀)) = formVars s := by
  induction s with
  | nil => simp [formVars_nil]
  | cons x s ih =>
    cases x with
    | inl p => rcases p with ⟨none | ⟨_, _, _⟩, σ⟩ <;> simp [projInterSym, ih]
    | inr a => simp [projInterSym, ih]

private lemma map_projInterSym_attachIdx_threadRhs {V I Q α : Type} (v₀ : V) (σ : List I)
    (rhs : List (V ⊕ α)) (qs : Fin (rhs.length + 1) → Q) :
    (attachIdx σ (threadRhs rhs qs)).map (projInterSym v₀) = attachIdx σ rhs := by
  refine List.ext_getElem (by simp [threadRhs]) fun k hk₁ hk₂ => ?_
  have hkr : k < rhs.length := by simpa [threadRhs] using hk₁
  simp only [List.getElem_map, getElem_attachIdx, threadRhs, List.getElem_finRange]
  cases hget : rhs[k]'hkr with
  | inl C => simp [projInterSym, hget]
  | inr a => simp [projInterSym, hget]

private lemma rhsVars_threadRhs_length {V Q α : Type} (rhs : List (V ⊕ α))
    (qs : Fin (rhs.length + 1) → Q) :
    (rhsVars (threadRhs rhs qs)).length = (rhsVars rhs).length := by
  have h1 := formVars_attachIdx (I := Unit) (σ := []) (threadRhs rhs qs)
  have h2 := formVars_attachIdx (I := Unit) (σ := []) rhs
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    rw [← h1, ← h2]
    rw [← formVars_map_projInterSym v₀, map_projInterSym_attachIdx_threadRhs]
  · have hnil : rhsVars rhs = [] := by
      cases hr : rhsVars rhs with
      | nil => rfl
      | cons v _ => exact False.elim (hV ⟨v⟩)
    have hnil' : rhsVars (threadRhs rhs qs) = [] := by
      cases hr : rhsVars (threadRhs rhs qs) with
      | nil => rfl
      | cons x _ =>
        have hmem : Sum.inl x ∈ threadRhs rhs qs :=
          mem_rhsVars_iff.mp (by rw [hr]; simp)
        simp only [threadRhs, List.mem_map] at hmem
        rcases hmem with ⟨i, _, hi⟩
        cases hget : rhs[i.1]'i.2 with
        | inl C => exact False.elim (hV ⟨C⟩)
        | inr a => rw [hget] at hi; cases hi
    simp [hnil, hnil']

private def ChainDfa {V I Q α : Type} (D : DA.FinAcc Q α) :
    Q → Q → IndexedForm (Option (Q × V × Q)) I α → Prop
  | p, q, [] => p = q
  | p, q, Sum.inr a :: s => ChainDfa D (D.tr p a) q s
  | p, q, Sum.inl (some (q₁, _, q₂), _) :: s => p = q₁ ∧ ChainDfa D q₂ q s
  | _, _, Sum.inl (none, _) :: _ => False

private lemma chainDfa_map_inr {V I Q α : Type} (D : DA.FinAcc Q α) (p q : Q) (w : List α) :
    ChainDfa (V := V) (I := I) D p q (w.map Sum.inr) ↔ D.mtr p w = q := by
  induction w generalizing p with
  | nil => simp [ChainDfa]
  | cons a w ih => exact ih (D.tr p a)

private lemma chainDfa_append {V I Q α : Type} (D : DA.FinAcc Q α) (p q : Q)
    (s₁ s₂ : IndexedForm (Option (Q × V × Q)) I α) :
    ChainDfa D p q (s₁ ++ s₂) ↔ ∃ r : Q, ChainDfa D p r s₁ ∧ ChainDfa D r q s₂ := by
  induction s₁ generalizing p with
  | nil => simp [ChainDfa]
  | cons x s₁ ih =>
    cases x with
    | inr a => simp [ChainDfa, ih]
    | inl y =>
      rcases y with ⟨none | ⟨q₁, A, q₂⟩, σ⟩
      · simp [ChainDfa]
      · rw [List.cons_append, ChainDfa, ih]
        constructor
        · rintro ⟨rfl, r, h1, h2⟩; exact ⟨r, ⟨rfl, h1⟩, h2⟩
        · rintro ⟨r, ⟨rfl, h1⟩, h2⟩; exact ⟨rfl, r, h1, h2⟩

private lemma chainDfa_threadRhs {V I Q α : Type} (D : DA.FinAcc Q α) (σ : List I)
    (rhs : List (V ⊕ α)) (qs : Fin (rhs.length + 1) → Q) (hv : validThread D rhs qs) :
    ChainDfa D (qs 0) (qs (Fin.last rhs.length)) (attachIdx σ (threadRhs rhs qs)) := by
  suffices ∀ (k : ℕ) (hk : k ≤ rhs.length),
      ChainDfa D (qs ⟨k, Nat.lt_succ_of_le hk⟩) (qs (Fin.last rhs.length))
        (attachIdx σ (((List.finRange rhs.length).drop k).map fun i =>
          match rhs[i.1]'i.2 with
          | Sum.inl C => Sum.inl (some (qs i.castSucc, C, qs i.succ))
          | Sum.inr a => Sum.inr a)) by
    simpa [threadRhs] using this 0 (Nat.zero_le _)
  intro k hk
  suffices ∀ m k (hk : k ≤ rhs.length), rhs.length - k = m →
      ChainDfa D (qs ⟨k, Nat.lt_succ_of_le hk⟩) (qs (Fin.last rhs.length))
        (attachIdx σ (((List.finRange rhs.length).drop k).map fun i =>
          match rhs[i.1]'i.2 with
          | Sum.inl C => Sum.inl (some (qs i.castSucc, C, qs i.succ))
          | Sum.inr a => Sum.inr a)) from
    this (rhs.length - k) k hk rfl
  intro m
  induction m with
  | zero =>
    intro k hk hm
    have hk_eq : k = rhs.length := by omega
    subst hk_eq
    have hd : (List.finRange rhs.length).drop rhs.length = [] :=
      List.drop_eq_nil_of_le (by simp)
    rw [hd]; rfl
  | succ m' ih =>
    intro k hk hm
    have hk_lt : k < rhs.length := by omega
    let ik : Fin rhs.length := ⟨k, hk_lt⟩
    have hdrop : (List.finRange rhs.length).drop k =
        ik :: (List.finRange rhs.length).drop (k + 1) := by
      have hlt' : k < (List.finRange rhs.length).length := by simpa using hk_lt
      rw [List.drop_eq_getElem_cons hlt']; simp [ik]
    rw [hdrop, List.map_cons]
    have hrec := ih (k + 1) (by omega) (by omega)
    cases hget : rhs[k]'hk_lt with
    | inl C =>
      simp only [ik, attachIdx_cons_inl, ChainDfa]
      exact ⟨rfl, hrec⟩
    | inr a =>
      simp only [attachIdx_cons_inr, ChainDfa]
      have htr := hv ik a hget
      have hsucc : ik.succ = ⟨k + 1, by omega⟩ := rfl
      have hcast : ik.castSucc = ⟨k, Nat.lt_succ_of_le hk⟩ := rfl
      rw [hsucc, hcast] at htr
      rw [← htr]
      exact hrec

private def hasStack {V I Q α : Type} (σ : List I) :
    ((Option (Q × V × Q) × List I) ⊕ α) → Prop
  | Sum.inl (none, _) => False
  | Sum.inl (some _, τ) => τ = σ
  | Sum.inr _ => True

private lemma extract_thread_of_chainDfa {V I Q α : Type} (D : DA.FinAcc Q α) (v₀ : V)
    (σ : List I) :
    ∀ (rhs : List (V ⊕ α)) (mid' : IndexedForm (Option (Q × V × Q)) I α) (q₁ q₂ : Q),
      mid'.map (projInterSym v₀) = attachIdx σ rhs →
      (∀ x ∈ mid', hasStack σ x) →
      ChainDfa D q₁ q₂ mid' →
      ∃ qs : Fin (rhs.length + 1) → Q,
        qs 0 = q₁ ∧ qs (Fin.last rhs.length) = q₂ ∧
        validThread D rhs qs ∧ mid' = attachIdx σ (threadRhs rhs qs) := by
  intro rhs
  induction rhs with
  | nil =>
    intro mid' q₁ q₂ hproj _ hch
    cases mid' with
    | nil =>
      have hq : q₁ = q₂ := hch
      subst hq
      exact ⟨fun _ => q₁, rfl, rfl, fun i => Fin.elim0 i, rfl⟩
    | cons _ _ => simp at hproj
  | cons x rhs ih =>
    intro mid' q₁ q₂ hproj hstks hch
    cases mid' with
    | nil => cases x <;> simp at hproj
    | cons y mid'' =>
      have hstks_tl : ∀ z ∈ mid'', hasStack σ z :=
        fun z hz => hstks z (List.mem_cons_of_mem _ hz)
      have hstks_hd := hstks y List.mem_cons_self
      cases x with
      | inl C =>
        simp only [List.map_cons, attachIdx_cons_inl] at hproj
        injection hproj with hy htl
        cases y with
        | inr _ => simp [projInterSym] at hy
        | inl p =>
          rcases p with ⟨none | ⟨qa, A, qb⟩, τ⟩
          · exact False.elim hstks_hd
          · simp only [projInterSym, Sum.inl.injEq, Prod.mk.injEq] at hy
            rcases hy with ⟨rfl, rfl⟩
            rcases hch with ⟨rfl, hch''⟩
            obtain ⟨qs', h0', hlast', hv', hmid''⟩ := ih mid'' qb q₂ htl hstks_tl hch''
            let qs : Fin ((Sum.inl A :: rhs).length + 1) → Q := Fin.cons q₁ qs'
            refine ⟨qs, rfl, ?_, ?_, ?_⟩
            · exact hlast'
            · intro i a hi
              revert hi
              refine Fin.cases ?_ ?_ i
              · intro hi; simp at hi
              · intro j hi
                exact hv' j a hi
            · rw [hmid'']
              refine List.ext_getElem (by simp [threadRhs]) fun k hk₁ hk₂ => ?_
              cases k with
              | zero => simp [getElem_attachIdx, threadRhs, qs, h0']
              | succ k' =>
                simp only [List.getElem_cons_succ, getElem_attachIdx, threadRhs, List.getElem_map,
                  List.getElem_finRange]
                have hlt : k' < rhs.length := by simpa [threadRhs] using hk₁
                cases hget : rhs[k']'hlt with
                | inl D' =>
                  simp only [qs, hget, Fin.cast_mk, Fin.castSucc_mk, Fin.succ_mk,
                    List.length_cons, List.getElem_cons_succ]
                  rfl
                | inr b => simp [hget]
      | inr a =>
        simp only [List.map_cons, attachIdx_cons_inr] at hproj
        injection hproj with hy htl
        cases y with
        | inl p =>
          rcases p with ⟨none | ⟨_, _, _⟩, _⟩ <;> simp [projInterSym] at hy
        | inr a' =>
          simp only [projInterSym, Sum.inr.injEq] at hy; subst hy
          obtain ⟨qs', h0', hlast', hv', hmid''⟩ := ih mid'' (D.tr q₁ a') q₂ htl hstks_tl hch
          let qs : Fin ((Sum.inr a' :: rhs).length + 1) → Q := Fin.cons q₁ qs'
          refine ⟨qs, rfl, ?_, ?_, ?_⟩
          · exact hlast'
          · intro i b hi
            revert hi
            refine Fin.cases ?_ ?_ i
            · intro hi
              simp only [Fin.val_zero, List.getElem_cons_zero, Sum.inr.injEq] at hi; subst hi
              exact h0'
            · intro j hi
              exact hv' j b hi
          · rw [hmid'']
            refine List.ext_getElem (by simp [threadRhs]) fun k hk₁ hk₂ => ?_
            cases k with
            | zero => simp [getElem_attachIdx, threadRhs]
            | succ k' =>
              simp only [List.getElem_cons_succ, getElem_attachIdx, threadRhs, List.getElem_map,
                List.getElem_finRange]
              have hlt : k' < rhs.length := by simpa [threadRhs] using hk₁
              cases hget : rhs[k']'hlt with
              | inl D' =>
                simp only [qs, hget, Fin.cast_mk, Fin.castSucc_mk, Fin.succ_mk,
                  List.length_cons, List.getElem_cons_succ]
                rfl
              | inr b => simp [hget]

/-- Bar-Hillel triple indexed grammar intersecting `G` with the regular language of DFA `D`. -/
noncomputable def interRegIG {V I Q α : Type} [Fintype Q]
    (G : IndexedGrammar V I α) (D : DA.FinAcc Q α) :
    IndexedGrammar (Option (Q × V × Q)) I α :=
  let _ := Classical.propDecidable
  let cInit : Finset (Option (Q × V × Q) × List (Option (Q × V × Q) ⊕ α)) :=
    (Finset.univ.filter fun q : Q => q ∈ D.accept).image fun qf =>
      (none, [Sum.inl (some (D.start, G.start, qf))])
  let cCopy : Finset (Option (Q × V × Q) × List (Option (Q × V × Q) ⊕ α)) :=
    G.copyRules.biUnion fun r =>
      ((Finset.univ : Finset (Fin (r.2.length + 1) → Q)).filter (validThread D r.2)).image
        fun qs => (some (qs 0, r.1, qs (Fin.last r.2.length)), threadRhs r.2 qs)
  let pPush : Finset (Option (Q × V × Q) × Option (Q × V × Q) × I) :=
    G.pushRules.biUnion fun r =>
      (Finset.univ : Finset (Q × Q)).image fun p =>
        (some (p.1, r.1, p.2), some (p.1, r.2.1, p.2), r.2.2)
  let pPop : Finset (Option (Q × V × Q) × I × List (Option (Q × V × Q) ⊕ α)) :=
    G.popRules.biUnion fun r =>
      ((Finset.univ : Finset (Fin (r.2.2.length + 1) → Q)).filter (validThread D r.2.2)).image
        fun qs => (some (qs 0, r.1, qs (Fin.last r.2.2.length)), r.2.1, threadRhs r.2.2 qs)
  { start := none, copyRules := cInit ∪ cCopy, pushRules := pPush, popRules := pPop }

theorem interRegIG_start {V I Q α : Type} [Fintype Q]
    (G : IndexedGrammar V I α) (D : DA.FinAcc Q α) :
    (interRegIG G D).start = none := by rfl

theorem mem_interRegIG_copyRules {V I Q α : Type} [Fintype Q]
    {G : IndexedGrammar V I α} {D : DA.FinAcc Q α}
    {r : Option (Q × V × Q) × List (Option (Q × V × Q) ⊕ α)} :
    r ∈ (interRegIG G D).copyRules ↔
      (∃ qf ∈ D.accept, r = (none, [Sum.inl (some (D.start, G.start, qf))])) ∨
      (∃ A rhs, (A, rhs) ∈ G.copyRules ∧
        ∃ qs : Fin (rhs.length + 1) → Q, validThread D rhs qs ∧
          r = (some (qs 0, A, qs (Fin.last rhs.length)), threadRhs rhs qs)) := by
  classical
  dsimp only [interRegIG]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨qf, hqf, hEq⟩ | ⟨A, rhs, htr, qs, hv, hEq⟩)
    · exact Or.inl ⟨qf, hqf, hEq.symm⟩
    · exact Or.inr ⟨A, rhs, htr, qs, hv, hEq.symm⟩
  · rintro (⟨qf, hqf, rfl⟩ | ⟨A, rhs, htr, qs, hv, rfl⟩)
    · exact Or.inl ⟨qf, hqf, rfl⟩
    · exact Or.inr ⟨A, rhs, htr, qs, hv, rfl⟩

theorem mem_interRegIG_pushRules {V I Q α : Type} [Fintype Q]
    {G : IndexedGrammar V I α} {D : DA.FinAcc Q α}
    {r : Option (Q × V × Q) × Option (Q × V × Q) × I} :
    r ∈ (interRegIG G D).pushRules ↔
      ∃ A B f, (A, B, f) ∈ G.pushRules ∧
        ∃ q₁ q₂ : Q, r = (some (q₁, A, q₂), some (q₁, B, q₂), f) := by
  classical
  dsimp only [interRegIG]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨A, B, f, htr, q₁, q₂, hEq⟩; exact ⟨A, B, f, htr, q₁, q₂, hEq.symm⟩
  · rintro ⟨A, B, f, htr, q₁, q₂, rfl⟩; exact ⟨A, B, f, htr, q₁, q₂, rfl⟩

theorem mem_interRegIG_popRules {V I Q α : Type} [Fintype Q]
    {G : IndexedGrammar V I α} {D : DA.FinAcc Q α}
    {r : Option (Q × V × Q) × I × List (Option (Q × V × Q) ⊕ α)} :
    r ∈ (interRegIG G D).popRules ↔
      ∃ A f rhs, (A, f, rhs) ∈ G.popRules ∧
        ∃ qs : Fin (rhs.length + 1) → Q, validThread D rhs qs ∧
          r = (some (qs 0, A, qs (Fin.last rhs.length)), f, threadRhs rhs qs) := by
  classical
  dsimp only [interRegIG]
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Prod.exists]
  constructor
  · rintro ⟨A, f, rhs, htr, qs, hv, hEq⟩; exact ⟨A, f, rhs, htr, qs, hv, hEq.symm⟩
  · rintro ⟨A, f, rhs, htr, qs, hv, rfl⟩; exact ⟨A, f, rhs, htr, qs, hv, rfl⟩

private lemma interRegIG_step_proj {V I Q α : Type} [Fintype Q]
    {G : IndexedGrammar V I α} {D : DA.FinAcc Q α}
    {s₁' s₂' : IndexedForm (Option (Q × V × Q)) I α}
    (hs : (interRegIG G D).Step s₁' s₂') :
    G.Derives (s₁'.map (projInterSym G.start)) (s₂'.map (projInterSym G.start)) := by
  classical
  cases hs with
  | @copy pre post A σ rhs' htr =>
    dsimp only [interRegIG] at htr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at htr
    rcases htr with ⟨qf, _, hEq⟩ | ⟨⟨A₀, rhs⟩, htrG, qs, _, hEq⟩
    · injection hEq with hA hrhs; subst hA; subst hrhs
      simp only [List.map_append, List.map_cons, projInterSym, attachIdx_cons_inl,
        attachIdx_nil, List.append_assoc, List.singleton_append]
      exact .refl _
    · injection hEq with hA hrhs; subst hA; subst hrhs
      simp only [List.map_append, List.map_cons, projInterSym,
        map_projInterSym_attachIdx_threadRhs]
      exact .single (IndexedGrammar.Step.copy htrG)
  | @push pre post A B f σ htr =>
    dsimp only [interRegIG] at htr
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at htr
    rcases htr with ⟨⟨A₀, B₀, f₀⟩, htrG, ⟨q₁, q₂⟩, hEq⟩
    injection hEq with hA hpair; injection hpair with hB hf; subst hA; subst hB; subst hf
    simp only [List.map_append, List.map_cons, projInterSym]
    exact .single (IndexedGrammar.Step.push htrG)
  | @pop pre post A f σ rhs' htr =>
    dsimp only [interRegIG] at htr
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at htr
    rcases htr with ⟨⟨A₀, f₀, rhs⟩, htrG, qs, _, hEq⟩
    injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
    simp only [List.map_append, List.map_cons, projInterSym,
      map_projInterSym_attachIdx_threadRhs]
    exact .single (IndexedGrammar.Step.pop htrG)

private lemma interRegIG_derives_proj {V I Q α : Type} [Fintype Q]
    {G : IndexedGrammar V I α} {D : DA.FinAcc Q α}
    {s₁' s₂' : IndexedForm (Option (Q × V × Q)) I α}
    (hd : (interRegIG G D).Derives s₁' s₂') :
    G.Derives (s₁'.map (projInterSym G.start)) (s₂'.map (projInterSym G.start)) := by
  refine hd.tail_induction_on
    (P := fun s' => G.Derives (s₁'.map (projInterSym G.start)) (s'.map (projInterSym G.start)))
    (.refl _) ?_
  intro _ _ _ hs ih
  exact ih.trans (interRegIG_step_proj hs)

private lemma interRegIG_isLinear {V I Q α : Type} [Fintype Q]
    {G : IndexedGrammar V I α} (hlin : G.IsLinear)
    (D : DA.FinAcc Q α) :
    (interRegIG G D).IsLinear := by
  classical
  rw [IndexedGrammar.isLinear_iff] at hlin ⊢
  constructor
  · intro r hr
    dsimp only [interRegIG] at hr
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and] at hr
    rcases hr with ⟨_, _, rfl⟩ | ⟨r₀, hr₀, qs, _, rfl⟩
    · simp
    · simpa [rhsVars_threadRhs_length] using hlin.1 r₀ hr₀
  · intro r hr
    dsimp only [interRegIG] at hr
    simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hr
    rcases hr with ⟨r₀, hr₀, qs, _, rfl⟩
    simpa [rhsVars_threadRhs_length] using hlin.2 r₀ hr₀

/-- `interRegIG` preserves the uncontrolled index bound `r`. -/
theorem interRegIG_isUncontrolledIndex {V I Q α : Type} [Fintype Q]
    {G : IndexedGrammar V I α} {r : ℕ}
    (hu : G.IsUncontrolledIndex r) (D : DA.FinAcc Q α) :
    (interRegIG G D).IsUncontrolledIndex r := by
  rw [IndexedGrammar.isUncontrolledIndex_iff] at hu ⊢
  intro s' w h1 h2
  have hd1 : G.Derives [Sum.inl (G.start, [])] (s'.map (projInterSym G.start)) :=
    interRegIG_derives_proj h1
  have hd2 : G.Derives (s'.map (projInterSym G.start)) (w.map Sum.inr) := by
    simpa [List.map_map, Function.comp_def, projInterSym] using interRegIG_derives_proj h2
  rw [← formVars_map_projInterSym G.start s']
  exact hu _ w hd1 hd2

/-- Language generated by `interRegIG G D` equals `G.lang ⊓ Acceptor.language D`. -/
theorem interRegIG_lang {V I Q α : Type} [Fintype Q]
    (G : IndexedGrammar V I α) (D : DA.FinAcc Q α) :
    (interRegIG G D).lang = G.lang ⊓ Acceptor.language D := by
  classical
  let G' := interRegIG G D
  have hchain_step : ∀ {p q : Q} {s₁' s₂' : IndexedForm (Option (Q × V × Q)) I α},
      ChainDfa D p q s₁' → G'.Step s₁' s₂' → ChainDfa D p q s₂' := by
    intro p q s₁' s₂' hch hs
    cases hs with
    | @copy pre post A σ rhs' htr =>
      rw [chainDfa_append] at hch
      rw [List.append_assoc, chainDfa_append]
      rcases hch with ⟨r₁, hpre, hrest⟩
      dsimp only [G', interRegIG] at htr
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and] at htr
      rcases htr with ⟨qf, _, hEq⟩ | ⟨⟨A₀, rhs⟩, _, qs, hval, hEq⟩
      · injection hEq with hA _; subst hA; exact False.elim hrest
      · injection hEq with hA hrhs; subst hA; subst hrhs
        rcases hrest with ⟨rfl, hpost⟩
        refine ⟨qs 0, hpre, ?_⟩
        rw [chainDfa_append]
        exact ⟨qs (Fin.last rhs.length), chainDfa_threadRhs D σ rhs qs hval, hpost⟩
    | @push pre post A B f σ htr =>
      rw [chainDfa_append] at hch ⊢
      rcases hch with ⟨r₁, hpre, hrest⟩
      dsimp only [G', interRegIG] at htr
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at htr
      rcases htr with ⟨⟨A₀, B₀, f₀⟩, _, ⟨q₁, q₂⟩, hEq⟩
      injection hEq with hA hpair; injection hpair with hB _; subst hA; subst hB
      rcases hrest with ⟨rfl, hpost⟩
      exact ⟨r₁, hpre, rfl, hpost⟩
    | @pop pre post A f σ rhs' htr =>
      rw [chainDfa_append] at hch
      rw [List.append_assoc, chainDfa_append]
      rcases hch with ⟨r₁, hpre, hrest⟩
      dsimp only [G', interRegIG] at htr
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at htr
      rcases htr with ⟨⟨A₀, f₀, rhs⟩, _, qs, hval, hEq⟩
      injection hEq with hA hpair; injection hpair with hf hrhs; subst hA; subst hf; subst hrhs
      rcases hrest with ⟨rfl, hpost⟩
      refine ⟨qs 0, hpre, ?_⟩
      rw [chainDfa_append]
      exact ⟨qs (Fin.last rhs.length), chainDfa_threadRhs D σ rhs qs hval, hpost⟩
  have hchain_der : ∀ {p q : Q} {s₁' s₂' : IndexedForm (Option (Q × V × Q)) I α},
      ChainDfa D p q s₁' → G'.Derives s₁' s₂' → ChainDfa D p q s₂' := by
    intro p q s₁' s₂' hch hd
    refine hd.tail_induction_on (P := fun s' => ChainDfa D p q s') hch ?_
    intro _ _ _ hs ih
    exact hchain_step ih hs
  ext w
  rw [IndexedGrammar.mem_lang, Language.mem_inf, IndexedGrammar.mem_lang]
  constructor
  · intro hw
    have hstart : (interRegIG G D).start = none := rfl
    rw [hstart] at hw
    refine ⟨?_, ?_⟩
    · simpa [List.map_map, Function.comp_def, projInterSym] using interRegIG_derives_proj hw
    · rcases hw.cases_head with heq | ⟨s₁', hst, hrest⟩
      · exfalso
        have hmem : Sum.inl (none, ([] : List I)) ∈
            w.map (Sum.inr : α → (Option (Q × V × Q) × List I) ⊕ α) := by rw [← heq]; simp
        rcases List.mem_map.mp hmem with ⟨_, _, h⟩; cases h
      · generalize hs0 : ([Sum.inl ((none : Option (Q × V × Q)), ([] : List I))] :
            IndexedForm (Option (Q × V × Q)) I α) = s₀ at hst
        cases hst with
        | @copy pre post A σ rhs' htr =>
          have hpre_nil : pre = [] := by
            cases pre with | nil => rfl | cons _ pre' =>
              have := congrArg List.length hs0; simp at this
          subst hpre_nil
          injection hs0 with hhd hpost; subst hpost
          injection hhd with hpair; injection hpair with hA hσ; subst hA; subst hσ
          dsimp only [G', interRegIG] at htr
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and] at htr
          rcases htr with ⟨qf, hqf, hEq⟩ | ⟨_, _, _, _, hEq⟩
          · injection hEq with _ hrhs; subst hrhs
            have hch0 : ChainDfa (I := I) D D.start qf
                ([] ++ attachIdx ([] : List I) [Sum.inl (some (D.start, G.start, qf))] ++ []) := by
              simp [ChainDfa]
            have hchf := hchain_der hch0 hrest
            rw [chainDfa_map_inr] at hchf
            change D.mtr D.start w ∈ D.accept
            rwa [hchf]
          · cases hEq
        | @push pre post A B f σ htr =>
          have hpre_nil : pre = [] := by
            cases pre with | nil => rfl | cons _ _ => have := congrArg List.length hs0; simp at this
          subst hpre_nil; injection hs0 with hhd _; injection hhd with hpair
          injection hpair with hA _; subst hA
          dsimp only [G', interRegIG] at htr
          simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at htr
          rcases htr with ⟨_, _, _, hEq⟩; cases hEq
        | @pop pre post A f σ rhs' htr =>
          have hpre_nil : pre = [] := by
            cases pre with | nil => rfl | cons _ _ => have := congrArg List.length hs0; simp at this
          subst hpre_nil; injection hs0 with hhd _; injection hhd with hpair
          injection hpair with _ hσ; cases hσ
  · rintro ⟨hwG, hwD⟩
    have hcomp : ∀ {s : IndexedForm V I α}, G.Derives s (w.map Sum.inr) →
        ∃ s' : IndexedForm (Option (Q × V × Q)) I α,
          s'.map (projInterSym G.start) = s ∧
          (∀ x ∈ s', match x with | Sum.inl (none, _) => False | _ => True) ∧
          ChainDfa D D.start (D.mtr D.start w) s' ∧ G'.Derives s' (w.map Sum.inr) := by
      intro s hd
      refine hd.head_induction_on
        (P := fun s => ∃ s' : IndexedForm (Option (Q × V × Q)) I α,
          s'.map (projInterSym G.start) = s ∧
          (∀ x ∈ s', match x with | Sum.inl (none, _) => False | _ => True) ∧
          ChainDfa D D.start (D.mtr D.start w) s' ∧ G'.Derives s' (w.map Sum.inr)) ?_ ?_
      · refine ⟨w.map Sum.inr, by simp [List.map_map, Function.comp_def, projInterSym], ?_,
          (chainDfa_map_inr D D.start (D.mtr D.start w) w).mpr rfl, .refl _⟩
        intro x hx; rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; trivial
      · intro s₁ s₂ hstep _ ⟨s₂', hproj2, hno2, hch2, hder2⟩
        -- Helper: split `s₂'` matching `pre ++ mid ++ post`
        have hsplit3 : ∀ {a b c : IndexedForm V I α} {s' : IndexedForm (Option (Q × V × Q)) I α},
            s'.map (projInterSym G.start) = a ++ b ++ c →
            ∃ a' b' c', s' = a' ++ b' ++ c' ∧
              a'.map (projInterSym G.start) = a ∧ b'.map (projInterSym G.start) = b ∧
              c'.map (projInterSym G.start) = c := by
          intro a b c s' hm
          let a' := s'.take a.length
          let rest' := s'.drop a.length
          let b' := rest'.take b.length
          let c' := rest'.drop b.length
          have h1 : s' = a' ++ b' ++ c' := by
            simp only [a', b', c', rest', List.append_assoc, List.take_append_drop]
          have ha' : a'.map (projInterSym G.start) = a := by
            have := congrArg (List.take a.length) hm
            rw [← List.map_take, List.append_assoc, List.take_left'] at this
            · exact this
            · rfl
          have hrest' : rest'.map (projInterSym G.start) = b ++ c := by
            have := congrArg (List.drop a.length) hm
            rw [← List.map_drop, List.append_assoc, List.drop_left'] at this
            · exact this
            · rfl
          have hb' : b'.map (projInterSym G.start) = b := by
            have := congrArg (List.take b.length) hrest'
            rw [← List.map_take, List.take_left'] at this
            · exact this
            · rfl
          have hc' : c'.map (projInterSym G.start) = c := by
            have := congrArg (List.drop b.length) hrest'
            rw [← List.map_drop, List.drop_left'] at this
            · exact this
            · rfl
          exact ⟨a', b', c', h1, ha', hb', hc'⟩
        cases hstep with
        | @copy pre post A σ rhs htr =>
          obtain ⟨pre', mid', post', rfl, hpre, hmid, hpost⟩ := hsplit3 hproj2
          rcases (chainDfa_append D D.start (D.mtr D.start w) (pre' ++ mid') post').mp hch2 with
            ⟨q₂, hpm, hch_post⟩
          rcases (chainDfa_append D D.start q₂ pre' mid').mp hpm with ⟨q₁, hch_pre, hch_mid⟩
          have hstks : ∀ x ∈ mid', hasStack σ x := by
            intro x hx
            have hnx := hno2 x (by simp [hx])
            cases x with
            | inr _ => trivial
            | inl p =>
              rcases p with ⟨none | ⟨qa, C, qb⟩, τ⟩
              · exact hnx
              · have hm_in : Sum.inl (C, τ) ∈ attachIdx σ rhs := by
                  rw [← hmid]
                  exact List.mem_map.mpr ⟨Sum.inl (some (qa, C, qb), τ), hx, rfl⟩
                exact (mem_attachIdx_inl_iff.mp hm_in).2
          obtain ⟨qs, hq0, hqlast, hval, rfl⟩ :=
            extract_thread_of_chainDfa D G.start σ rhs mid' q₁ q₂ hmid hstks hch_mid
          have htr' : (some (qs 0, A, qs (Fin.last rhs.length)), threadRhs rhs qs) ∈ G'.copyRules
              :=
            mem_interRegIG_copyRules.mpr (Or.inr ⟨A, rhs, htr, qs, hval, rfl⟩)
          refine ⟨pre' ++ Sum.inl (some (q₁, A, q₂), σ) :: post', ?_, ?_, ?_, ?_⟩
          · simp [hpre, hpost, projInterSym]
          · intro x hx
            simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with h | rfl | h
            · exact hno2 x (by simp [h])
            · trivial
            · exact hno2 x (by simp [h])
          · rw [chainDfa_append]; exact ⟨q₁, hch_pre, rfl, hch_post⟩
          · rw [← hq0, ← hqlast]
            exact (IndexedGrammar.Derives.single (IndexedGrammar.Step.copy htr')).trans hder2
        | @push pre post A B f σ htr =>
          have hproj2' : s₂'.map (projInterSym G.start) =
              pre ++ [Sum.inl (B, f :: σ)] ++ post := by simpa using hproj2
          obtain ⟨pre', mid', post', rfl, hpre, hmid, hpost⟩ := hsplit3 hproj2'
          cases mid' with
          | nil => simp at hmid
          | cons y mid'' =>
            cases mid'' with
            | cons _ _ => simp at hmid
            | nil =>
              have hny := hno2 y (by simp)
              cases y with
              | inr _ => simp [projInterSym] at hmid
              | inl p =>
                rcases p with ⟨none | ⟨q₁, B', q₂⟩, τ⟩
                · exact False.elim hny
                · simp only [List.map_cons, List.map_nil, projInterSym, List.cons.injEq,
                    Sum.inl.injEq, Prod.mk.injEq, and_true] at hmid
                  rcases hmid with ⟨rfl, rfl⟩
                  rcases (chainDfa_append D D.start (D.mtr D.start w)
                      (pre' ++ [Sum.inl (some (q₁, B', q₂), f :: σ)]) post').mp hch2 with
                    ⟨q₂', hpm, hch_post⟩
                  rcases (chainDfa_append D D.start q₂' pre'
                      [Sum.inl (some (q₁, B', q₂), f :: σ)]).mp hpm with
                    ⟨q₁', hch_pre, hq1, hq2⟩
                  rw [hq1] at hch_pre
                  have hq2eq : q₂ = q₂' := hq2
                  subst hq2eq
                  have htr' : (some (q₁, A, q₂), some (q₁, B', q₂), f) ∈ G'.pushRules :=
                    mem_interRegIG_pushRules.mpr ⟨A, B', f, htr, q₁, q₂, rfl⟩
                  refine ⟨pre' ++ Sum.inl (some (q₁, A, q₂), σ) :: post', ?_, ?_, ?_, ?_⟩
                  · simp [hpre, hpost, projInterSym]
                  · intro x hx
                    simp only [List.mem_append, List.mem_cons] at hx
                    rcases hx with h | rfl | h
                    · exact hno2 x (by simp [h])
                    · trivial
                    · exact hno2 x (by simp [h])
                  · rw [chainDfa_append]; exact ⟨q₁, hch_pre, rfl, hch_post⟩
                  · exact (IndexedGrammar.Derives.single (IndexedGrammar.Step.push htr')).trans
                      (by simpa using hder2)
        | @pop pre post A f σ rhs htr =>
          obtain ⟨pre', mid', post', rfl, hpre, hmid, hpost⟩ := hsplit3 hproj2
          rcases (chainDfa_append D D.start (D.mtr D.start w) (pre' ++ mid') post').mp hch2 with
            ⟨q₂, hpm, hch_post⟩
          rcases (chainDfa_append D D.start q₂ pre' mid').mp hpm with ⟨q₁, hch_pre, hch_mid⟩
          have hstks : ∀ x ∈ mid', hasStack σ x := by
            intro x hx
            have hnx := hno2 x (by simp [hx])
            cases x with
            | inr _ => trivial
            | inl p =>
              rcases p with ⟨none | ⟨qa, C, qb⟩, τ⟩
              · exact hnx
              · have hm_in : Sum.inl (C, τ) ∈ attachIdx σ rhs := by
                  rw [← hmid]
                  exact List.mem_map.mpr ⟨Sum.inl (some (qa, C, qb), τ), hx, rfl⟩
                exact (mem_attachIdx_inl_iff.mp hm_in).2
          obtain ⟨qs, hq0, hqlast, hval, rfl⟩ :=
            extract_thread_of_chainDfa D G.start σ rhs mid' q₁ q₂ hmid hstks hch_mid
          have htr' : (some (qs 0, A, qs (Fin.last rhs.length)), f, threadRhs rhs qs) ∈ G'.popRules
              :=
            mem_interRegIG_popRules.mpr ⟨A, f, rhs, htr, qs, hval, rfl⟩
          refine ⟨pre' ++ Sum.inl (some (q₁, A, q₂), f :: σ) :: post', ?_, ?_, ?_, ?_⟩
          · simp [hpre, hpost, projInterSym]
          · intro x hx
            simp only [List.mem_append, List.mem_cons] at hx
            rcases hx with h | rfl | h
            · exact hno2 x (by simp [h])
            · trivial
            · exact hno2 x (by simp [h])
          · rw [chainDfa_append]; exact ⟨q₁, hch_pre, rfl, hch_post⟩
          · rw [← hq0, ← hqlast]
            exact (IndexedGrammar.Derives.single (IndexedGrammar.Step.pop htr')).trans hder2
    obtain ⟨s₀', hproj0, hno0, hch0, hder0⟩ := hcomp hwG
    cases s₀' with
    | nil => simp at hproj0
    | cons y rest =>
      cases rest with
      | cons _ _ => simp at hproj0
      | nil =>
        have hny := hno0 y List.mem_cons_self
        cases y with
        | inr _ => simp [projInterSym] at hproj0
        | inl p =>
          rcases p with ⟨none | ⟨q₁, A, q₂⟩, σ⟩
          · exact False.elim hny
          · simp only [List.map_cons, List.map_nil, projInterSym, List.cons.injEq, Sum.inl.injEq,
              Prod.mk.injEq, and_true] at hproj0
            rcases hproj0 with ⟨rfl, rfl⟩
            rcases hch0 with ⟨rfl, hq2⟩
            have hq2eq : q₂ = D.mtr D.start w := hq2
            subst hq2eq
            have hacc : D.mtr D.start w ∈ D.accept := hwD
            have hinit : (none, [Sum.inl (some (D.start, G.start, D.mtr D.start w))]) ∈
                G'.copyRules := by
              dsimp only [G', interRegIG]
              exact Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨D.mtr D.start w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hacc⟩, rfl⟩)
            have hst := IndexedGrammar.Step.copy (G := G') (pre := []) (post := []) (σ := []) hinit
            have hstart : (interRegIG G D).start = none := rfl
            rw [hstart]
            exact (IndexedGrammar.Derives.single (by simpa using hst)).trans hder0

/-- `ilinFamily` is closed under intersection with regular languages. -/
theorem ilinFamily_interReg {α : Type} [Finite α] {L R : Language α}
    (hL : L ∈ ilinFamily.mem α) (hR : R.IsRegular) : L ⊓ R ∈ ilinFamily.mem α := by
  classical
  rcases mem_ilinFamily_iff.mp hL with ⟨V, I, _, _, G, hlin, rfl⟩
  rcases IsRegular.iff_dfa.mp hR with ⟨Q, _, D, rfl⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  exact mem_ilinFamily_iff.mpr
    ⟨Option (Q × V × Q), I, inferInstance, inferInstance, interRegIG G D,
      interRegIG_isLinear hlin D, interRegIG_lang G D⟩

/-- `ufinFamily` is closed under intersection with regular languages. -/
theorem ufinFamily_interReg {α : Type} [Finite α] {L R : Language α}
    (hL : L ∈ ufinFamily.mem α) (hR : R.IsRegular) : L ⊓ R ∈ ufinFamily.mem α := by
  classical
  rcases mem_ufinFamily_iff.mp hL with ⟨V, I, _, _, G, huf, rfl⟩
  rcases IndexedGrammar.isUncontrolledFiniteIndex_iff.mp huf with ⟨r, hu⟩
  rcases IsRegular.iff_dfa.mp hR with ⟨Q, _, D, rfl⟩
  let _ : Fintype Q := Fintype.ofFinite Q
  exact mem_ufinFamily_iff.mpr
    ⟨Option (Q × V × Q), I, inferInstance, inferInstance, interRegIG G D,
      IndexedGrammar.isUncontrolledFiniteIndex_iff.mpr ⟨r, interRegIG_isUncontrolledIndex hu D⟩,
      interRegIG_lang G D⟩

/-- `ilinFamily` is a full trio (Duske–Parchmann 1984, cited in `main.tex:1016`). -/
theorem isFullTrio_ilinFamily : IsFullTrio ilinFamily :=
  isFullTrio_of_weakCoding_interReg
    (fun hL _ => ilinFamily_hom hL _)
    (fun hL hh => ilinFamily_invWeakCoding hL hh)
    (fun hL hR => ilinFamily_interReg hL hR)

/-- `ufinFamily` is a full trio (Ibarra–McQuillan 2017, cited in `main.tex:460, 1177`). -/
theorem isFullTrio_ufinFamily : IsFullTrio ufinFamily :=
  isFullTrio_of_weakCoding_interReg
    (fun hL _ => ufinFamily_hom hL _)
    (fun hL hh => ufinFamily_invWeakCoding hL hh)
    (fun hL hR => ufinFamily_interReg hL hR)

end InterRegIG

/-! ### Section 3 Corollary (`main.tex:461`): Six Semilinear Full AFLs -/

/-- **Corollary (`main.tex:461`)**: Let `ℱ` be any of the six families:
1. context-free languages (`cflFamily`),
2. finite-index ET0L languages (`et0lFinIdxFamily`),
3. uncontrolled finite-index indexed languages (`ufinFamily`),
4. one-way ordered multi-pushdown automaton languages (`mpdaFamily`),
5. one-way read-only input nondeterministic Turing machines with a two-way finite-crossing
   read/write worktape (`finCrossNTMFamily`),
6. one-way `k`-flip pushdown automaton languages (`kFlipPDAFamily`).

Then `F̂_NCM(ℱ)` (`aflNcmClosure ℱ`) is a semilinear full AFL. -/
theorem cor_semilinear_fullAFL_six_families :
    (IsSemilinearFamily (aflNcmClosure cflFamily) ∧ IsFullAFL (aflNcmClosure cflFamily)) ∧
    (IsSemilinearFamily (aflNcmClosure et0lFinIdxFamily) ∧
      IsFullAFL (aflNcmClosure et0lFinIdxFamily)) ∧
    (IsSemilinearFamily (aflNcmClosure ufinFamily) ∧ IsFullAFL (aflNcmClosure ufinFamily)) ∧
    (IsSemilinearFamily (aflNcmClosure mpdaFamily) ∧ IsFullAFL (aflNcmClosure mpdaFamily)) ∧
    (IsSemilinearFamily (aflNcmClosure finCrossNTMFamily) ∧
      IsFullAFL (aflNcmClosure finCrossNTMFamily)) ∧
    (IsSemilinearFamily (aflNcmClosure kFlipPDAFamily) ∧
      IsFullAFL (aflNcmClosure kFlipPDAFamily)) :=
  ⟨prop_fullAFLClosed isSemilinearFamily_cflFamily isFullTrio_cflFamily,
   prop_fullAFLClosed isSemilinearFamily_et0lFinIdxFamily isFullTrio_et0lFinIdxFamily,
   prop_fullAFLClosed isSemilinearFamily_ufinFamily isFullTrio_ufinFamily,
   prop_fullAFLClosed isSemilinearFamily_mpdaFamily isFullTrio_mpdaFamily,
   prop_fullAFLClosed isSemilinearFamily_finCrossNTMFamily isFullTrio_finCrossNTMFamily,
   prop_fullAFLClosed isSemilinearFamily_kFlipPDAFamily isFullTrio_kFlipPDAFamily⟩

end Papers.arxiv_2212_01301
