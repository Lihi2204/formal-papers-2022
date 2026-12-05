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

public import Papers.arxiv_2212_01301.ParikhCFG

/-!
# One-Way Read-Only NTMs with a Two-Way Finite-Crossing Worktape

This module formalizes one-way read-only input nondeterministic Turing machines with a two-way
finite-crossing read/write worktape (`FinCrossNTM`, Harju–Ibarra–Karhumäki–Salomaa 2002, cited in
Section 3, `main.tex:460, 468`) and proves full trio closure (`isFullTrio_finCrossNTMFamily`).
Semilinearity via crossing sequences is proved in `FinCrossNTMSemilinear`.

## Main definitions

- `Papers.arxiv_2212_01301.TapeMove`: worktape head movements (`left`, `stay`, `right`).
- `Papers.arxiv_2212_01301.FinCrossNTM`: one-way read-only NTM with finite-crossing worktape.
- `Papers.arxiv_2212_01301.FinCrossNTM.lang`: accepted language.
- `Papers.arxiv_2212_01301.finCrossNTMFamily`: the family of finite-crossing NTM languages.

## Main results

- `Papers.arxiv_2212_01301.isFullTrio_finCrossNTMFamily`: `finCrossNTMFamily` is a full trio.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-- Worktape head movement directions. -/
inductive TapeMove : Type
  | left
  | stay
  | right
  deriving DecidableEq

/-- One-way read-only nondeterministic Turing machine with a half-infinite (`ℕ`) two-way
read/write worktape whose boundary crossings are bounded by `crossBound`. -/
@[ext]
structure FinCrossNTM (Q Γ α : Type) where
  /-- Initial control state. -/
  start : Q
  /-- Set of accepting control states. -/
  accept : Set Q
  /-- Initial blank symbol filling the half-infinite worktape. -/
  blank : Γ
  /-- Maximum allowed crossings across any worktape cell boundary. -/
  crossBound : ℕ
  /-- Finite transition relation `(state, inputOpt, scannedSymbol) ↦ (nextState, write, move)`. -/
  trans : Q → Option α → Γ → Finset (Q × Γ × TapeMove)

/-- Single worktape step of `M`, recording the crossed boundary (if any). -/
inductive FinCrossNTM.Step {Q Γ α : Type} (M : FinCrossNTM Q Γ α) :
    (Q × ℕ × (ℕ → Γ)) → Option α → Option ℕ → (Q × ℕ × (ℕ → Γ)) → Prop
  | stay {q q' : Q} {aOpt : Option α} {p : ℕ} {T : ℕ → Γ} {γ' : Γ} :
      (q', γ', .stay) ∈ M.trans q aOpt (T p) →
      FinCrossNTM.Step M (q, p, T) aOpt none (q', p, Function.update T p γ')
  | right {q q' : Q} {aOpt : Option α} {p : ℕ} {T : ℕ → Γ} {γ' : Γ} :
      (q', γ', .right) ∈ M.trans q aOpt (T p) →
      FinCrossNTM.Step M (q, p, T) aOpt (some p) (q', p + 1, Function.update T p γ')
  | left {q q' : Q} {aOpt : Option α} {p : ℕ} {T : ℕ → Γ} {γ' : Γ} :
      (q', γ', .left) ∈ M.trans q aOpt (T (p + 1)) →
      FinCrossNTM.Step M (q, p + 1, T) aOpt (some p) (q', p, Function.update T (p + 1) γ')

/-- Boundary-crossing counter increment for a single step. -/
def bumpCross (bOpt : Option ℕ) (cross : ℕ → ℕ) : ℕ → ℕ :=
  match bOpt with
  | none => cross
  | some b => Function.update cross b (cross b + 1)

/-- Multi-step run of `M`, tracking the input word `w` and boundary-crossing counts `cross`. -/
inductive FinCrossNTM.Run {Q Γ α : Type} (M : FinCrossNTM Q Γ α) :
    (Q × ℕ × (ℕ → Γ)) → List α → (ℕ → ℕ) → (Q × ℕ × (ℕ → Γ)) → Prop
  | refl (c : Q × ℕ × (ℕ → Γ)) : FinCrossNTM.Run M c [] (fun _ => 0) c
  | stepEps {c₁ c₂ c₃ bOpt w cross} :
      M.Step c₁ none bOpt c₂ → FinCrossNTM.Run M c₂ w cross c₃ →
      FinCrossNTM.Run M c₁ w (bumpCross bOpt cross) c₃
  | stepChar {c₁ c₂ c₃ bOpt a w cross} :
      M.Step c₁ (some a) bOpt c₂ → FinCrossNTM.Run M c₂ w cross c₃ →
      FinCrossNTM.Run M c₁ (a :: w) (bumpCross bOpt cross) c₃

/-- The language accepted by a finite-crossing NTM `M` (at most `M.crossBound` crossings across
every cell boundary `(i, i + 1)`). -/
def FinCrossNTM.lang {Q Γ α : Type} (M : FinCrossNTM Q Γ α) : Language α :=
  { w | ∃ q ∈ M.accept, ∃ p T cross,
    M.Run (M.start, 0, fun _ => M.blank) w cross (q, p, T) ∧ ∀ i, cross i ≤ M.crossBound }

/-- The family of languages accepted by one-way finite-crossing NTMs. -/
def finCrossNTMFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ)
    (M : FinCrossNTM Q Γ α), M.lang = L }⟩

theorem FinCrossNTM.mem_lang {Q Γ α : Type} {M : FinCrossNTM Q Γ α} {w : List α} :
    w ∈ M.lang ↔
      ∃ q ∈ M.accept, ∃ p T cross,
        M.Run (M.start, 0, fun _ => M.blank) w cross (q, p, T) ∧
        ∀ i, cross i ≤ M.crossBound := by rfl

theorem mem_finCrossNTMFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ finCrossNTMFamily.mem α ↔
      ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ)
        (M : FinCrossNTM Q Γ α), M.lang = L := by rfl

@[simp]
lemma bumpCross_none (cross : ℕ → ℕ) : bumpCross none cross = cross := by rfl

@[simp]
lemma bumpCross_some_self (b : ℕ) (cross : ℕ → ℕ) :
    bumpCross (some b) cross b = cross b + 1 := by
  simp [bumpCross]

@[simp]
lemma bumpCross_some_ne {b j : ℕ} (h : j ≠ b) (cross : ℕ → ℕ) :
    bumpCross (some b) cross j = cross j := by
  simp [bumpCross, h]

lemma bumpCross_add (bOpt : Option ℕ) (c₁ c₂ : ℕ → ℕ) :
    bumpCross bOpt (fun i => c₁ i + c₂ i) = fun i => bumpCross bOpt c₁ i + c₂ i := by
  cases bOpt with
  | none => rfl
  | some b =>
    funext i
    by_cases h : i = b
    · subst h; simp [bumpCross]; omega
    · simp [bumpCross, h]

theorem FinCrossNTM.Run.trans {Q Γ α : Type} {M : FinCrossNTM Q Γ α}
    {c₁ c₂ c₃ : Q × ℕ × (ℕ → Γ)} {w₁ w₂ : List α} {cr₁ cr₂ : ℕ → ℕ}
    (h₁ : M.Run c₁ w₁ cr₁ c₂) (h₂ : M.Run c₂ w₂ cr₂ c₃) :
    M.Run c₁ (w₁ ++ w₂) (fun i => cr₁ i + cr₂ i) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | @stepEps _ _ _ bOpt _ cr hs _ ih =>
    rw [← bumpCross_add]
    exact FinCrossNTM.Run.stepEps hs (ih h₂)
  | @stepChar _ _ _ bOpt _ _ cr hs _ ih =>
    rw [← bumpCross_add]
    exact FinCrossNTM.Run.stepChar hs (ih h₂)

/-! ### Full Trio Closure of `finCrossNTMFamily` -/

section FullTrio

private noncomputable def weakCodingNTM {Q Γ α β : Type} [Fintype α] [DecidableEq Q]
    [DecidableEq Γ] [DecidableEq β] (M : FinCrossNTM Q Γ α) (h : Language.Hom α β) :
    FinCrossNTM Q Γ β where
  start := M.start
  accept := M.accept
  blank := M.blank
  crossBound := M.crossBound
  trans q bOpt γ :=
    match bOpt with
    | none =>
        M.trans q none γ ∪
          (Finset.univ.filter (fun a : α => h [a] = [])).biUnion fun a => M.trans q (some a) γ
    | some b =>
        (Finset.univ.filter (fun a : α => h [a] = [b])).biUnion fun a => M.trans q (some a) γ

private lemma finCrossNTM_weakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {h : Language.Hom α β}
    (hL : L ∈ finCrossNTMFamily.mem α) (hh : IsWeakCoding h) :
    L.image h ∈ finCrossNTMFamily.mem β := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rcases mem_finCrossNTMFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  let M' := weakCodingNTM M h
  have hsound : ∀ {c₁ c₂ w' cr}, M'.Run c₁ w' cr c₂ → ∃ w, h w = w' ∧ M.Run c₁ w cr c₂ := by
    intro c₁ c₂ w' cr hr
    induction hr with
    | refl c => exact ⟨[], by simp, FinCrossNTM.Run.refl c⟩
    | @stepEps c₁ c₂ c₃ bOpt w' cr hs _ ih =>
      obtain ⟨w, rfl, hM⟩ := ih
      cases hs with
      | stay htr =>
        simp only [M', weakCodingNTM, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, FinCrossNTM.Run.stepEps (FinCrossNTM.Step.stay h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            FinCrossNTM.Run.stepChar (FinCrossNTM.Step.stay h0) hM⟩
      | right htr =>
        simp only [M', weakCodingNTM, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, FinCrossNTM.Run.stepEps (FinCrossNTM.Step.right h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            FinCrossNTM.Run.stepChar (FinCrossNTM.Step.right h0) hM⟩
      | left htr =>
        simp only [M', weakCodingNTM, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, FinCrossNTM.Run.stepEps (FinCrossNTM.Step.left h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            FinCrossNTM.Run.stepChar (FinCrossNTM.Step.left h0) hM⟩
    | @stepChar c₁ c₂ c₃ bOpt b w' cr hs _ ih =>
      obtain ⟨w, rfl, hM⟩ := ih
      cases hs with
      | stay htr =>
        simp only [M', weakCodingNTM, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          FinCrossNTM.Run.stepChar (FinCrossNTM.Step.stay h0) hM⟩
      | right htr =>
        simp only [M', weakCodingNTM, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          FinCrossNTM.Run.stepChar (FinCrossNTM.Step.right h0) hM⟩
      | left htr =>
        simp only [M', weakCodingNTM, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          FinCrossNTM.Run.stepChar (FinCrossNTM.Step.left h0) hM⟩
  have hcomp : ∀ {c₁ c₂ w cr}, M.Run c₁ w cr c₂ → M'.Run c₁ (h w) cr c₂ := by
    intro c₁ c₂ w cr hr
    induction hr with
    | refl c => simpa using FinCrossNTM.Run.refl c
    | @stepEps c₁ c₂ c₃ bOpt w cr hs _ ih =>
      cases hs with
      | stay htr =>
        exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.stay (by simp [M', weakCodingNTM, htr])) ih
      | right htr =>
        exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.right (by simp [M', weakCodingNTM, htr])) ih
      | left htr =>
        exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.left (by simp [M', weakCodingNTM, htr])) ih
    | @stepChar c₁ c₂ c₃ bOpt a w cr hs _ ih =>
      rw [Language.Hom.map_cons]
      have hlen := isWeakCoding_iff.mp hh a
      cases ha : h [a] with
      | nil =>
        rw [List.nil_append]
        have hlift : ∀ {q q' γ γ' mv}, (q', γ', mv) ∈ M.trans q (some a) γ →
            (q', γ', mv) ∈ M'.trans q none γ := fun htr => by
          simp only [M', weakCodingNTM, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨a, ha, htr⟩
        cases hs with
        | stay htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.stay (hlift htr)) ih
        | right htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.right (hlift htr)) ih
        | left htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.left (hlift htr)) ih
      | cons b rest =>
        rw [ha] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [List.singleton_append]
        have hlift : ∀ {q q' γ γ' mv}, (q', γ', mv) ∈ M.trans q (some a) γ →
            (q', γ', mv) ∈ M'.trans q (some b) γ := fun htr => by
          simp only [M', weakCodingNTM, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨a, ha, htr⟩
        cases hs with
        | stay htr => exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.stay (hlift htr)) ih
        | right htr => exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.right (hlift htr)) ih
        | left htr => exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.left (hlift htr)) ih
  rw [mem_finCrossNTMFamily_iff]
  refine ⟨Q, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w'
  rw [FinCrossNTM.mem_lang]
  constructor
  · rintro ⟨q, hq, p, T, cr, hr, hcr⟩
    obtain ⟨w, rfl, hM⟩ := hsound hr
    exact ⟨w, FinCrossNTM.mem_lang.mpr ⟨q, hq, p, T, cr, hM, hcr⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, p, T, cr, hM, hcr⟩ := FinCrossNTM.mem_lang.mp hw
    exact ⟨q, hq, p, T, cr, hcomp hM, hcr⟩

private noncomputable def invWeakCodingNTM {Q Γ α β : Type}
    (M : FinCrossNTM Q Γ α) (h : Language.Hom β α) : FinCrossNTM Q Γ β where
  start := M.start
  accept := M.accept
  blank := M.blank
  crossBound := M.crossBound
  trans q bOpt γ :=
    match bOpt with
    | none => M.trans q none γ
    | some b =>
        match h [b] with
        | [] => {(q, γ, .stay)}
        | [a] => M.trans q (some a) γ
        | _ :: _ :: _ => ∅

private lemma finCrossNTM_invWeakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {h : Language.Hom β α}
    (hL : L ∈ finCrossNTMFamily.mem α) (hh : IsWeakCoding h) :
    L.preimage h ∈ finCrossNTMFamily.mem β := by
  classical
  rcases mem_finCrossNTMFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  let M' := invWeakCodingNTM M h
  have hsound : ∀ {c₁ c₂ w cr}, M'.Run c₁ w cr c₂ → M.Run c₁ (h w) cr c₂ := by
    intro c₁ c₂ w cr hr
    induction hr with
    | refl c => simpa using FinCrossNTM.Run.refl c
    | @stepEps c₁ c₂ c₃ bOpt w cr hs _ ih =>
      cases hs with
      | stay htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.stay htr) ih
      | right htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.right htr) ih
      | left htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.left htr) ih
    | @stepChar c₁ c₂ c₃ bOpt b w cr hs _ ih =>
      rw [Language.Hom.map_cons]
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [List.nil_append]
        cases hs with
        | stay htr =>
          simp only [M', invWeakCodingNTM, hb, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl, _⟩
          simpa [bumpCross] using ih
        | right htr => simp [M', invWeakCodingNTM, hb] at htr
        | left htr => simp [M', invWeakCodingNTM, hb] at htr
      | cons a rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [List.singleton_append]
        cases hs with
        | stay htr =>
          simp only [M', invWeakCodingNTM, hb] at htr
          exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.stay htr) ih
        | right htr =>
          simp only [M', invWeakCodingNTM, hb] at htr
          exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.right htr) ih
        | left htr =>
          simp only [M', invWeakCodingNTM, hb] at htr
          exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.left htr) ih
  have herase : ∀ (c : Q × ℕ × (ℕ → Γ)) (b : β), h [b] = [] → M'.Step c (some b) none c := by
    rintro ⟨q, p, T⟩ b hb
    have hst : M'.Step (q, p, T) (some b) none (q, p, Function.update T p (T p)) :=
      FinCrossNTM.Step.stay (by simp [M', invWeakCodingNTM, hb])
    simpa using hst
  have hcomp : ∀ {c₁ c₂ v cr}, M.Run c₁ v cr c₂ → ∀ w, h w = v → M'.Run c₁ w cr c₂ := by
    intro c₁ c₂ v cr hr
    induction hr with
    | refl c =>
      intro w hw
      induction w with
      | nil => exact FinCrossNTM.Run.refl c
      | cons b w ih =>
        rw [Language.Hom.map_cons] at hw
        have ⟨hb, hw'⟩ := List.append_eq_nil_iff.mp hw
        exact FinCrossNTM.Run.stepChar (herase c b hb) (ih hw')
    | @stepEps c₁ c₂ c₃ bOpt v cr hs _ ih =>
      intro w hw
      cases hs with
      | stay htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.stay htr) (ih w hw)
      | right htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.right htr) (ih w hw)
      | left htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.left htr) (ih w hw)
    | @stepChar c₁ c₂ c₃ bOpt a v cr hs _ ih =>
      intro w hw
      induction w with
      | nil => simp at hw
      | cons b w ihw =>
        rw [Language.Hom.map_cons] at hw
        have hlen := isWeakCoding_iff.mp hh b
        cases hb : h [b] with
        | nil =>
          rw [hb, List.nil_append] at hw
          have hstep := FinCrossNTM.Run.stepChar (herase c₁ b hb) (ihw hw)
          simpa [bumpCross] using hstep
        | cons a' rest =>
          rw [hb] at hlen
          have hrest : rest = [] := by cases rest <;> simp_all
          subst hrest
          rw [hb, List.singleton_append] at hw
          injection hw with ha htail; subst ha
          cases hs with
          | stay htr =>
            exact FinCrossNTM.Run.stepChar
              (FinCrossNTM.Step.stay (by simp [M', invWeakCodingNTM, hb, htr])) (ih w htail)
          | right htr =>
            exact FinCrossNTM.Run.stepChar
              (FinCrossNTM.Step.right (by simp [M', invWeakCodingNTM, hb, htr])) (ih w htail)
          | left htr =>
            exact FinCrossNTM.Run.stepChar
              (FinCrossNTM.Step.left (by simp [M', invWeakCodingNTM, hb, htr])) (ih w htail)
  rw [mem_finCrossNTMFamily_iff]
  refine ⟨Q, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w
  rw [FinCrossNTM.mem_lang, Language.mem_preimage, FinCrossNTM.mem_lang]
  exact ⟨fun ⟨q, hq, p, T, cr, hr, hcr⟩ => ⟨q, hq, p, T, cr, hsound hr, hcr⟩,
    fun ⟨q, hq, p, T, cr, hr, hcr⟩ => ⟨q, hq, p, T, cr, hcomp hr w rfl, hcr⟩⟩

private noncomputable def interRegNTM {Q Γ S α : Type} [DecidableEq Q] [DecidableEq S]
    [DecidableEq Γ] (M : FinCrossNTM Q Γ α) (D : DA.FinAcc S α) : FinCrossNTM (Q × S) Γ α where
  start := (M.start, D.start)
  accept := M.accept ×ˢ D.accept
  blank := M.blank
  crossBound := M.crossBound
  trans qs aOpt γ :=
    match aOpt with
    | none => (M.trans qs.1 none γ).image fun p => ((p.1, qs.2), p.2)
    | some a => (M.trans qs.1 (some a) γ).image fun p => ((p.1, D.tr qs.2 a), p.2)

private lemma finCrossNTM_interReg {α : Type} [Finite α] {L R : Language α}
    (hL : L ∈ finCrossNTMFamily.mem α) (hR : R.IsRegular) :
    L ⊓ R ∈ finCrossNTMFamily.mem α := by
  classical
  rcases mem_finCrossNTMFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  obtain ⟨S, _, D, rfl⟩ := Cslib.Language.IsRegular.iff_dfa.mp hR
  let M' := interRegNTM M D
  have hsound : ∀ {q₁ s₁ p₁ T₁ q₂ s₂ p₂ T₂ w cr},
      M'.Run ((q₁, s₁), p₁, T₁) w cr ((q₂, s₂), p₂, T₂) →
      M.Run (q₁, p₁, T₁) w cr (q₂, p₂, T₂) ∧ D.mtr s₁ w = s₂ := by
    intro q₁ s₁ p₁ T₁ q₂ s₂ p₂ T₂ w cr hr
    generalize hc1 : ((q₁, s₁), p₁, T₁) = c₁ at hr
    generalize hc2 : ((q₂, s₂), p₂, T₂) = c₂ at hr
    induction hr generalizing q₁ s₁ p₁ T₁ with
    | refl _ =>
      subst hc1
      injection hc2 with hqs h2; injection hqs with hq hs; injection h2 with hp hT
      subst hq; subst hs; subst hp; subst hT
      exact ⟨FinCrossNTM.Run.refl _, rfl⟩
    | @stepEps _ c₂' _ bOpt w cr hs _ ih =>
      subst hc1
      cases hs with
      | @stay _ q' _ _ _ γ' htr =>
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', γ'', mv'', h0, hEq⟩
        injection hEq with hqs h2; injection h2 with hγ hmv
        subst hγ; subst hmv; rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨FinCrossNTM.Run.stepEps (FinCrossNTM.Step.stay h0) hM, hD⟩
      | @right _ q' _ _ _ γ' htr =>
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', γ'', mv'', h0, hEq⟩
        injection hEq with hqs h2; injection h2 with hγ hmv
        subst hγ; subst hmv; rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨FinCrossNTM.Run.stepEps (FinCrossNTM.Step.right h0) hM, hD⟩
      | @left _ q' _ _ _ γ' htr =>
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', γ'', mv'', h0, hEq⟩
        injection hEq with hqs h2; injection h2 with hγ hmv
        subst hγ; subst hmv; rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨FinCrossNTM.Run.stepEps (FinCrossNTM.Step.left h0) hM, hD⟩
    | @stepChar _ c₂' _ bOpt a w cr hs _ ih =>
      subst hc1
      cases hs with
      | @stay _ q' _ _ _ γ' htr =>
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', γ'', mv'', h0, hEq⟩
        injection hEq with hqs h2; injection h2 with hγ hmv
        subst hγ; subst hmv; rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨FinCrossNTM.Run.stepChar (FinCrossNTM.Step.stay h0) hM, hD⟩
      | @right _ q' _ _ _ γ' htr =>
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', γ'', mv'', h0, hEq⟩
        injection hEq with hqs h2; injection h2 with hγ hmv
        subst hγ; subst hmv; rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨FinCrossNTM.Run.stepChar (FinCrossNTM.Step.right h0) hM, hD⟩
      | @left _ q' _ _ _ γ' htr =>
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', γ'', mv'', h0, hEq⟩
        injection hEq with hqs h2; injection h2 with hγ hmv
        subst hγ; subst hmv; rcases q' with ⟨q'₁, s'₁⟩
        injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨FinCrossNTM.Run.stepChar (FinCrossNTM.Step.left h0) hM, hD⟩
  have hcomp : ∀ {q₁ p₁ T₁ q₂ p₂ T₂ w cr}, M.Run (q₁, p₁, T₁) w cr (q₂, p₂, T₂) →
      ∀ s : S, M'.Run ((q₁, s), p₁, T₁) w cr ((q₂, D.mtr s w), p₂, T₂) := by
    intro q₁ p₁ T₁ q₂ p₂ T₂ w cr hr
    generalize hc1 : (q₁, p₁, T₁) = c₁ at hr
    generalize hc2 : (q₂, p₂, T₂) = c₂ at hr
    induction hr generalizing q₁ p₁ T₁ with
    | refl _ =>
      subst hc1
      injection hc2 with hq h2; injection h2 with hp hT; subst hq; subst hp; subst hT
      intro s; exact FinCrossNTM.Run.refl _
    | @stepEps _ c₂' _ bOpt w cr hs _ ih =>
      subst hc1; intro s
      have hlift : ∀ {q' γ γ' mv}, (q', γ', mv) ∈ M.trans q₁ none γ →
          ((q', s), γ', mv) ∈ M'.trans (q₁, s) none γ := by
        intro q' γ γ' mv htr
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists]
        exact ⟨q', γ', mv, htr, rfl⟩
      cases hs with
      | stay htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.stay (hlift htr)) (ih rfl hc2 s)
      | right htr =>
        exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.right (hlift htr)) (ih rfl hc2 s)
      | left htr => exact FinCrossNTM.Run.stepEps (FinCrossNTM.Step.left (hlift htr)) (ih rfl hc2 s)
    | @stepChar _ c₂' _ bOpt a w cr hs _ ih =>
      subst hc1; intro s
      have hlift : ∀ {q' γ γ' mv}, (q', γ', mv) ∈ M.trans q₁ (some a) γ →
          ((q', D.tr s a), γ', mv) ∈ M'.trans (q₁, s) (some a) γ := by
        intro q' γ γ' mv htr
        simp only [M', interRegNTM, Finset.mem_image, Prod.exists]
        exact ⟨q', γ', mv, htr, rfl⟩
      cases hs with
      | stay htr =>
        exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.stay (hlift htr)) (ih rfl hc2 (D.tr s a))
      | right htr =>
        exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.right (hlift htr)) (ih rfl hc2 (D.tr s a))
      | left htr =>
        exact FinCrossNTM.Run.stepChar (FinCrossNTM.Step.left (hlift htr)) (ih rfl hc2 (D.tr s a))
  rw [mem_finCrossNTMFamily_iff]
  refine ⟨Q × S, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w
  rw [FinCrossNTM.mem_lang, Language.mem_inf, FinCrossNTM.mem_lang]
  constructor
  · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, p, T, cr, hr, hcr⟩
    obtain ⟨hM, hD⟩ := hsound hr
    refine ⟨⟨q, hq, p, T, cr, hM, hcr⟩, ?_⟩
    change D.mtr D.start w ∈ D.accept
    rwa [hD]
  · rintro ⟨⟨q, hq, p, T, cr, hM, hcr⟩, hDw⟩
    exact ⟨(q, D.mtr D.start w), ⟨hq, hDw⟩, p, T, cr, hcomp hM D.start, hcr⟩

/-- `finCrossNTMFamily` is a full trio (Harju–Ibarra–Karhumäki–Salomaa 2002,
`main.tex:460, 468`). -/
theorem isFullTrio_finCrossNTMFamily : IsFullTrio finCrossNTMFamily :=
  isFullTrio_of_weakCoding_interReg
    (fun hL hh => finCrossNTM_weakCoding hL hh)
    (fun hL hh => finCrossNTM_invWeakCoding hL hh)
    (fun hL hR => finCrossNTM_interReg hL hR)

end FullTrio

end Papers.arxiv_2212_01301
