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

public import Papers.arxiv_2212_01301.OrderedMPDASemilinear

/-!
# One-Way `k`-Flip Pushdown Automata

This module formalizes one-way `k`-flip pushdown automata (`KFlipPDA`, Holzer & Kutrib 2003, cited
in Section 3, `main.tex:460, 470`) and proves full trio closure (`isFullTrio_kFlipPDAFamily`).
Semilinearity by induction on `k` is proved in `KFlipPDASemilinear`.

## Main definitions

- `Papers.arxiv_2212_01301.KFlipPDA`: one-way pushdown automaton allowed up to `flipBound`
  stack reversals.
- `Papers.arxiv_2212_01301.KFlipPDA.lang`: accepted language.
- `Papers.arxiv_2212_01301.kFlipPDAFamily`: the family of `k`-flip PDA languages.

## Main results

- `Papers.arxiv_2212_01301.isFullTrio_kFlipPDAFamily`: `kFlipPDAFamily` is a full trio.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

/-- One-way pushdown automaton that may reverse ("flip") its entire pushdown stack up to
`flipBound` times during a computation (Holzer–Kutrib 2003, cited in `main.tex:460, 470`). -/
@[ext]
structure KFlipPDA (Q Γ α : Type) where
  /-- Initial control state. -/
  start : Q
  /-- Set of accepting control states. -/
  accept : Set Q
  /-- Maximum number of stack-reversal ("flip") operations allowed per computation. -/
  flipBound : ℕ
  /-- Pushdown transitions `(state, inputOpt, topOpt) ↦ (nextState, pushString)`. -/
  popTrans : Q → Option α → Option Γ → Finset (Q × List Γ)
  /-- Stack-flip transitions `(state, inputOpt) ↦ nextState`. -/
  flipTrans : Q → Option α → Finset Q

/-- Single transition step of a `k`-flip PDA on configurations `(state, stack, flipsUsed)`. -/
inductive KFlipPDA.Step {Q Γ α : Type} (M : KFlipPDA Q Γ α) :
    (Q × List Γ × ℕ) → Option α → (Q × List Γ × ℕ) → Prop
  | stepEmpty {q q' : Q} {aOpt : Option α} {push : List Γ} {f : ℕ} :
      (q', push) ∈ M.popTrans q aOpt none →
      KFlipPDA.Step M (q, [], f) aOpt (q', push, f)
  | stepPop {q q' : Q} {aOpt : Option α} {γ : Γ} {rest push : List Γ} {f : ℕ} :
      (q', push) ∈ M.popTrans q aOpt (some γ) →
      KFlipPDA.Step M (q, γ :: rest, f) aOpt (q', push ++ rest, f)
  | stepFlip {q q' : Q} {aOpt : Option α} {st : List Γ} {f : ℕ} :
      f < M.flipBound → q' ∈ M.flipTrans q aOpt →
      KFlipPDA.Step M (q, st, f) aOpt (q', st.reverse, f + 1)

/-- Multi-step run of a `k`-flip PDA reading input word `w`. -/
inductive KFlipPDA.Run {Q Γ α : Type} (M : KFlipPDA Q Γ α) :
    (Q × List Γ × ℕ) → List α → (Q × List Γ × ℕ) → Prop
  | refl (c : Q × List Γ × ℕ) : KFlipPDA.Run M c [] c
  | stepEps {c₁ c₂ c₃ : Q × List Γ × ℕ} {w : List α} :
      M.Step c₁ none c₂ → KFlipPDA.Run M c₂ w c₃ → KFlipPDA.Run M c₁ w c₃
  | stepChar {c₁ c₂ c₃ : Q × List Γ × ℕ} {a : α} {w : List α} :
      M.Step c₁ (some a) c₂ → KFlipPDA.Run M c₂ w c₃ → KFlipPDA.Run M c₁ (a :: w) c₃

/-- Language accepted by a `k`-flip PDA `M` (by final state). -/
def KFlipPDA.lang {Q Γ α : Type} (M : KFlipPDA Q Γ α) : Language α :=
  { w | ∃ q ∈ M.accept, ∃ st f, M.Run (M.start, [], 0) w (q, st, f) }

/-- The family of languages accepted by one-way `k`-flip pushdown automata. -/
def kFlipPDAFamily : LanguageFamily :=
  ⟨fun α _ => { L | ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ)
    (M : KFlipPDA Q Γ α), M.lang = L }⟩

theorem KFlipPDA.mem_lang {Q Γ α : Type} {M : KFlipPDA Q Γ α} {w : List α} :
    w ∈ M.lang ↔ ∃ q ∈ M.accept, ∃ st f, M.Run (M.start, [], 0) w (q, st, f) := by rfl

theorem mem_kFlipPDAFamily_iff {α : Type} [Finite α] {L : Language α} :
    L ∈ kFlipPDAFamily.mem α ↔
      ∃ (Q Γ : Type) (_ : Finite Q) (_ : Finite Γ) (M : KFlipPDA Q Γ α), M.lang = L := by rfl

theorem KFlipPDA.Run.trans {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {c₁ c₂ c₃ : Q × List Γ × ℕ} {w₁ w₂ : List α}
    (h₁ : M.Run c₁ w₁ c₂) (h₂ : M.Run c₂ w₂ c₃) : M.Run c₁ (w₁ ++ w₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | stepEps hs _ ih => exact KFlipPDA.Run.stepEps hs (ih h₂)
  | stepChar hs _ ih => exact KFlipPDA.Run.stepChar hs (ih h₂)

lemma KFlipPDA.Run.flips_mono {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {q₁ q₂ : Q} {st₁ st₂ : List Γ} {f₁ f₂ : ℕ} {w : List α}
    (h : M.Run (q₁, st₁, f₁) w (q₂, st₂, f₂)) : f₁ ≤ f₂ := by
  generalize hc1 : (q₁, st₁, f₁) = c₁ at h
  generalize hc2 : (q₂, st₂, f₂) = c₂ at h
  induction h generalizing q₁ st₁ f₁ with
  | refl _ =>
    subst hc1; injection hc2 with _ h2; injection h2 with _ hf; omega
  | stepEps hs _ ih =>
    subst hc1
    cases hs with
    | stepEmpty _ => exact ih rfl hc2
    | stepPop _ => exact ih rfl hc2
    | stepFlip _ _ => exact Nat.le_of_succ_le (ih rfl hc2)
  | stepChar hs _ ih =>
    subst hc1
    cases hs with
    | stepEmpty _ => exact ih rfl hc2
    | stepPop _ => exact ih rfl hc2
    | stepFlip _ _ => exact Nat.le_of_succ_le (ih rfl hc2)

lemma KFlipPDA.Run.flips_le_bound {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {q₁ q₂ : Q} {st₁ st₂ : List Γ} {f₁ f₂ : ℕ} {w : List α}
    (h : M.Run (q₁, st₁, f₁) w (q₂, st₂, f₂)) (hf1 : f₁ ≤ M.flipBound) : f₂ ≤ M.flipBound := by
  generalize hc1 : (q₁, st₁, f₁) = c₁ at h
  generalize hc2 : (q₂, st₂, f₂) = c₂ at h
  induction h generalizing q₁ st₁ f₁ with
  | refl _ =>
    subst hc1; injection hc2 with _ h2; injection h2 with _ hf; omega
  | stepEps hs _ ih =>
    subst hc1
    cases hs with
    | stepEmpty _ => exact ih hf1 rfl hc2
    | stepPop _ => exact ih hf1 rfl hc2
    | stepFlip hlt _ => exact ih (Nat.succ_le_of_lt hlt) rfl hc2
  | stepChar hs _ ih =>
    subst hc1
    cases hs with
    | stepEmpty _ => exact ih hf1 rfl hc2
    | stepPop _ => exact ih hf1 rfl hc2
    | stepFlip hlt _ => exact ih (Nat.succ_le_of_lt hlt) rfl hc2

/-! ### Full Trio Closure of `kFlipPDAFamily` -/

section FullTrio

private noncomputable def weakCodingKFlip {Q Γ α β : Type} [Fintype α] [DecidableEq Q]
    [DecidableEq Γ] [DecidableEq β] (M : KFlipPDA Q Γ α) (h : Language.Hom α β) :
    KFlipPDA Q Γ β where
  start := M.start
  accept := M.accept
  flipBound := M.flipBound
  popTrans q bOpt top :=
    match bOpt with
    | none =>
        M.popTrans q none top ∪
          (Finset.univ.filter (fun a : α => h [a] = [])).biUnion fun a => M.popTrans q (some a) top
    | some b =>
        (Finset.univ.filter (fun a : α => h [a] = [b])).biUnion fun a => M.popTrans q (some a) top
  flipTrans q bOpt :=
    match bOpt with
    | none =>
        M.flipTrans q none ∪
          (Finset.univ.filter (fun a : α => h [a] = [])).biUnion fun a => M.flipTrans q (some a)
    | some b =>
        (Finset.univ.filter (fun a : α => h [a] = [b])).biUnion fun a => M.flipTrans q (some a)

private lemma kFlipPDA_weakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {h : Language.Hom α β}
    (hL : L ∈ kFlipPDAFamily.mem α) (hh : IsWeakCoding h) :
    L.image h ∈ kFlipPDAFamily.mem β := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rcases mem_kFlipPDAFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  let M' := weakCodingKFlip M h
  have hsound : ∀ {c₁ c₂ w'}, M'.Run c₁ w' c₂ → ∃ w, h w = w' ∧ M.Run c₁ w c₂ := by
    intro c₁ c₂ w' hr
    induction hr with
    | refl c => exact ⟨[], by simp, KFlipPDA.Run.refl c⟩
    | stepEps hs _ ih =>
      obtain ⟨w, rfl, hM⟩ := ih
      cases hs with
      | stepEmpty htr =>
        simp only [M', weakCodingKFlip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty h0) hM⟩
      | stepPop htr =>
        simp only [M', weakCodingKFlip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop h0) hM⟩
      | stepFlip hlt htr =>
        simp only [M', weakCodingKFlip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
          Finset.mem_univ, true_and] at htr
        rcases htr with h0 | ⟨a, ha, h0⟩
        · exact ⟨w, rfl, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt h0) hM⟩
        · exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.nil_append],
            KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt h0) hM⟩
    | stepChar hs _ ih =>
      obtain ⟨w, rfl, hM⟩ := ih
      cases hs with
      | stepEmpty htr =>
        simp only [M', weakCodingKFlip, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty h0) hM⟩
      | stepPop htr =>
        simp only [M', weakCodingKFlip, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop h0) hM⟩
      | stepFlip hlt htr =>
        simp only [M', weakCodingKFlip, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
          true_and] at htr
        rcases htr with ⟨a, ha, h0⟩
        exact ⟨a :: w, by rw [Language.Hom.map_cons, ha, List.singleton_append],
          KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt h0) hM⟩
  have hcomp : ∀ {c₁ c₂ w}, M.Run c₁ w c₂ → M'.Run c₁ (h w) c₂ := by
    intro c₁ c₂ w hr
    induction hr with
    | refl c => simpa using KFlipPDA.Run.refl c
    | stepEps hs _ ih =>
      cases hs with
      | stepEmpty htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty (by simp [M', weakCodingKFlip, htr])) ih
      | stepPop htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop (by simp [M', weakCodingKFlip, htr])) ih
      | stepFlip hlt htr =>
        exact KFlipPDA.Run.stepEps
          (KFlipPDA.Step.stepFlip hlt (by simp [M', weakCodingKFlip, htr])) ih
    | @stepChar _ _ _ a _ hs _ ih =>
      rw [Language.Hom.map_cons]
      have hlen := isWeakCoding_iff.mp hh a
      cases ha : h [a] with
      | nil =>
        rw [List.nil_append]
        cases hs with
        | stepEmpty htr =>
          refine KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty ?_) ih
          simp only [M', weakCodingKFlip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨a, ha, htr⟩
        | stepPop htr =>
          refine KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop ?_) ih
          simp only [M', weakCodingKFlip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨a, ha, htr⟩
        | stepFlip hlt htr =>
          refine KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt ?_) ih
          simp only [M', weakCodingKFlip, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
            Finset.mem_univ, true_and]
          exact Or.inr ⟨a, ha, htr⟩
      | cons b rest =>
        rw [ha] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [List.singleton_append]
        cases hs with
        | stepEmpty htr =>
          refine KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty ?_) ih
          simp only [M', weakCodingKFlip, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨a, ha, htr⟩
        | stepPop htr =>
          refine KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop ?_) ih
          simp only [M', weakCodingKFlip, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨a, ha, htr⟩
        | stepFlip hlt htr =>
          refine KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt ?_) ih
          simp only [M', weakCodingKFlip, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and]
          exact ⟨a, ha, htr⟩
  rw [mem_kFlipPDAFamily_iff]
  refine ⟨Q, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w'
  rw [KFlipPDA.mem_lang]
  constructor
  · rintro ⟨q, hq, st, f, hr⟩
    obtain ⟨w, rfl, hM⟩ := hsound hr
    exact ⟨w, KFlipPDA.mem_lang.mpr ⟨q, hq, st, f, hM⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨q, hq, st, f, hM⟩ := KFlipPDA.mem_lang.mp hw
    exact ⟨q, hq, st, f, hcomp hM⟩

private noncomputable def invWeakCodingKFlip {Q Γ α β : Type}
    (M : KFlipPDA Q Γ α) (h : Language.Hom β α) : KFlipPDA Q Γ β where
  start := M.start
  accept := M.accept
  flipBound := M.flipBound
  popTrans q bOpt top :=
    match bOpt with
    | none => M.popTrans q none top
    | some b =>
        match h [b] with
        | [] =>
            match top with
            | none => {(q, [])}
            | some γ => {(q, [γ])}
        | [a] => M.popTrans q (some a) top
        | _ :: _ :: _ => ∅
  flipTrans q bOpt :=
    match bOpt with
    | none => M.flipTrans q none
    | some b =>
        match h [b] with
        | [a] => M.flipTrans q (some a)
        | _ => ∅

private lemma kFlipPDA_invWeakCoding {α β : Type} [Finite α] [Finite β]
    {L : Language α} {h : Language.Hom β α}
    (hL : L ∈ kFlipPDAFamily.mem α) (hh : IsWeakCoding h) :
    L.preimage h ∈ kFlipPDAFamily.mem β := by
  classical
  rcases mem_kFlipPDAFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  let M' := invWeakCodingKFlip M h
  have hsound : ∀ {c₁ c₂ w}, M'.Run c₁ w c₂ → M.Run c₁ (h w) c₂ := by
    intro c₁ c₂ w hr
    induction hr with
    | refl c => simpa using KFlipPDA.Run.refl c
    | stepEps hs _ ih =>
      cases hs with
      | stepEmpty htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty htr) ih
      | stepPop htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop htr) ih
      | stepFlip hlt htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt htr) ih
    | @stepChar _ _ _ b _ hs _ ih =>
      rw [Language.Hom.map_cons]
      have hlen := isWeakCoding_iff.mp hh b
      cases hb : h [b] with
      | nil =>
        rw [List.nil_append]
        cases hs with
        | stepEmpty htr =>
          simp only [M', invWeakCodingKFlip, hb, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩; exact ih
        | stepPop htr =>
          simp only [M', invWeakCodingKFlip, hb, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩; exact ih
        | stepFlip _ htr => simp [M', invWeakCodingKFlip, hb] at htr
      | cons a rest =>
        rw [hb] at hlen
        have hrest : rest = [] := by cases rest <;> simp_all
        subst hrest
        rw [List.singleton_append]
        cases hs with
        | stepEmpty htr =>
          simp only [M', invWeakCodingKFlip, hb] at htr
          exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty htr) ih
        | stepPop htr =>
          simp only [M', invWeakCodingKFlip, hb] at htr
          exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop htr) ih
        | stepFlip hlt htr =>
          simp only [M', invWeakCodingKFlip, hb] at htr
          exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt htr) ih
  have herase : ∀ (c : Q × List Γ × ℕ) (b : β), h [b] = [] → M'.Step c (some b) c := by
    rintro ⟨q, st, f⟩ b hb
    cases st with
    | nil => exact KFlipPDA.Step.stepEmpty (by simp [M', invWeakCodingKFlip, hb])
    | cons γ rest =>
      have := KFlipPDA.Step.stepPop (M := M') (q := q) (q' := q) (aOpt := some b)
        (γ := γ) (rest := rest) (push := [γ]) (f := f) (by simp [M', invWeakCodingKFlip, hb])
      simpa using this
  have hcomp : ∀ {c₁ c₂ v}, M.Run c₁ v c₂ → ∀ w, h w = v → M'.Run c₁ w c₂ := by
    intro c₁ c₂ v hr
    induction hr with
    | refl c =>
      intro w hw
      induction w with
      | nil => exact KFlipPDA.Run.refl c
      | cons b w ih =>
        rw [Language.Hom.map_cons] at hw
        have ⟨hb, hw'⟩ := List.append_eq_nil_iff.mp hw
        exact KFlipPDA.Run.stepChar (herase c b hb) (ih hw')
    | stepEps hs _ ih =>
      intro w hw
      cases hs with
      | stepEmpty htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty htr) (ih w hw)
      | stepPop htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop htr) (ih w hw)
      | stepFlip hlt htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt htr) (ih w hw)
    | @stepChar c₁ _ _ a _ hs _ ih =>
      intro w hw
      induction w with
      | nil => simp at hw
      | cons b w ihw =>
        rw [Language.Hom.map_cons] at hw
        have hlen := isWeakCoding_iff.mp hh b
        cases hb : h [b] with
        | nil =>
          rw [hb, List.nil_append] at hw
          exact KFlipPDA.Run.stepChar (herase c₁ b hb) (ihw hw)
        | cons a' rest =>
          rw [hb] at hlen
          have hrest : rest = [] := by cases rest <;> simp_all
          subst hrest
          rw [hb, List.singleton_append] at hw
          injection hw with ha htail; subst ha
          cases hs with
          | stepEmpty htr =>
            exact KFlipPDA.Run.stepChar
              (KFlipPDA.Step.stepEmpty (by simp [M', invWeakCodingKFlip, hb, htr])) (ih w htail)
          | stepPop htr =>
            exact KFlipPDA.Run.stepChar
              (KFlipPDA.Step.stepPop (by simp [M', invWeakCodingKFlip, hb, htr])) (ih w htail)
          | stepFlip hlt htr =>
            exact KFlipPDA.Run.stepChar
              (KFlipPDA.Step.stepFlip hlt (by simp [M', invWeakCodingKFlip, hb, htr])) (ih w htail)
  rw [mem_kFlipPDAFamily_iff]
  refine ⟨Q, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w
  rw [KFlipPDA.mem_lang, Language.mem_preimage, KFlipPDA.mem_lang]
  exact ⟨fun ⟨q, hq, st, f, hr⟩ => ⟨q, hq, st, f, hsound hr⟩,
    fun ⟨q, hq, st, f, hr⟩ => ⟨q, hq, st, f, hcomp hr w rfl⟩⟩

private noncomputable def interRegKFlip {Q Γ S α : Type} [DecidableEq Q] [DecidableEq S]
    [DecidableEq Γ] (M : KFlipPDA Q Γ α) (D : DA.FinAcc S α) : KFlipPDA (Q × S) Γ α where
  start := (M.start, D.start)
  accept := M.accept ×ˢ D.accept
  flipBound := M.flipBound
  popTrans qs aOpt top :=
    match aOpt with
    | none => (M.popTrans qs.1 none top).image fun p => ((p.1, qs.2), p.2)
    | some a => (M.popTrans qs.1 (some a) top).image fun p => ((p.1, D.tr qs.2 a), p.2)
  flipTrans qs aOpt :=
    match aOpt with
    | none => (M.flipTrans qs.1 none).image fun q' => (q', qs.2)
    | some a => (M.flipTrans qs.1 (some a)).image fun q' => (q', D.tr qs.2 a)

private lemma kFlipPDA_interReg {α : Type} [Finite α] {L R : Language α}
    (hL : L ∈ kFlipPDAFamily.mem α) (hR : R.IsRegular) :
    L ⊓ R ∈ kFlipPDAFamily.mem α := by
  classical
  rcases mem_kFlipPDAFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  obtain ⟨S, _, D, rfl⟩ := Cslib.Language.IsRegular.iff_dfa.mp hR
  let M' := interRegKFlip M D
  have hsound : ∀ {q₁ s₁ st₁ f₁ q₂ s₂ st₂ f₂ w},
      M'.Run ((q₁, s₁), st₁, f₁) w ((q₂, s₂), st₂, f₂) →
      M.Run (q₁, st₁, f₁) w (q₂, st₂, f₂) ∧ D.mtr s₁ w = s₂ := by
    intro q₁ s₁ st₁ f₁ q₂ s₂ st₂ f₂ w hr
    generalize hc1 : ((q₁, s₁), st₁, f₁) = c₁ at hr
    generalize hc2 : ((q₂, s₂), st₂, f₂) = c₂ at hr
    induction hr generalizing q₁ s₁ st₁ f₁ with
    | refl _ =>
      subst hc1
      injection hc2 with hqs h2; injection hqs with hq hs; injection h2 with hst hf
      subst hq; subst hs; subst hst; subst hf
      exact ⟨KFlipPDA.Run.refl _, rfl⟩
    | stepEps hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push _ htr =>
        simp only [M', interRegKFlip, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩; injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty h0) hM, hD⟩
      | @stepPop _ q' _ _ _ push _ htr =>
        simp only [M', interRegKFlip, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩; injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop h0) hM, hD⟩
      | @stepFlip _ q' _ _ _ hlt htr =>
        simp only [M', interRegKFlip, Finset.mem_image] at htr
        rcases htr with ⟨q'', h0, hEq⟩
        rcases q' with ⟨q'₁, s'₁⟩; injection hEq with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt h0) hM, hD⟩
    | stepChar hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push _ htr =>
        simp only [M', interRegKFlip, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩; injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty h0) hM, hD⟩
      | @stepPop _ q' _ _ _ push _ htr =>
        simp only [M', interRegKFlip, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hqs hp; subst hp
        rcases q' with ⟨q'₁, s'₁⟩; injection hqs with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop h0) hM, hD⟩
      | @stepFlip _ q' _ _ _ hlt htr =>
        simp only [M', interRegKFlip, Finset.mem_image] at htr
        rcases htr with ⟨q'', h0, hEq⟩
        rcases q' with ⟨q'₁, s'₁⟩; injection hEq with hq' hs'; subst hq'; subst hs'
        obtain ⟨hM, hD⟩ := ih rfl hc2
        exact ⟨KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt h0) hM, hD⟩
  have hcomp : ∀ {q₁ st₁ f₁ q₂ st₂ f₂ w}, M.Run (q₁, st₁, f₁) w (q₂, st₂, f₂) →
      ∀ s : S, M'.Run ((q₁, s), st₁, f₁) w ((q₂, D.mtr s w), st₂, f₂) := by
    intro q₁ st₁ f₁ q₂ st₂ f₂ w hr
    generalize hc1 : (q₁, st₁, f₁) = c₁ at hr
    generalize hc2 : (q₂, st₂, f₂) = c₂ at hr
    induction hr generalizing q₁ st₁ f₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq h2; injection h2 with hst hf; subst hq; subst hst; subst hf
      intro s; exact KFlipPDA.Run.refl _
    | stepEps hs _ ih =>
      subst hc1; intro s
      cases hs with
      | stepEmpty htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2 s)
      | stepPop htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2 s)
      | stepFlip hlt htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2 s)
    | @stepChar _ _ _ a _ hs _ ih =>
      subst hc1; intro s
      cases hs with
      | stepEmpty htr =>
        exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2 (D.tr s a))
      | stepPop htr =>
        exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2 (D.tr s a))
      | stepFlip hlt htr =>
        exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2 (D.tr s a))
  rw [mem_kFlipPDAFamily_iff]
  refine ⟨Q × S, Γ, inferInstance, inferInstance, M', ?_⟩
  ext w
  rw [KFlipPDA.mem_lang, Language.mem_inf, KFlipPDA.mem_lang]
  constructor
  · rintro ⟨⟨q, s⟩, ⟨hq, hs⟩, st, f, hr⟩
    obtain ⟨hM, hD⟩ := hsound hr
    refine ⟨⟨q, hq, st, f, hM⟩, ?_⟩
    change D.mtr D.start w ∈ D.accept
    rwa [hD]
  · rintro ⟨⟨q, hq, st, f, hM⟩, hDw⟩
    exact ⟨(q, D.mtr D.start w), ⟨hq, hDw⟩, st, f, hcomp hM D.start⟩

/-- `kFlipPDAFamily` is a full trio (Holzer–Kutrib 2003, cited in `main.tex:460, 470`). -/
theorem isFullTrio_kFlipPDAFamily : IsFullTrio kFlipPDAFamily :=
  isFullTrio_of_weakCoding_interReg
    (fun hL hh => kFlipPDA_weakCoding hL hh)
    (fun hL hh => kFlipPDA_invWeakCoding hL hh)
    (fun hL hR => kFlipPDA_interReg hL hR)

end FullTrio

end Papers.arxiv_2212_01301
