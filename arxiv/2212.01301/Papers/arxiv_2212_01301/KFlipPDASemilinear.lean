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

public import Papers.arxiv_2212_01301.KFlipPDA

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

/-!
# Semilinearity of One-Way `k`-Flip Pushdown Automata

This module proves that every language accepted by a one-way `k`-flip pushdown automaton
(`KFlipPDA`, Holzer & Kutrib 2003, cited in Section 3, `main.tex:460, 470`) is semilinear by
induction on the flip bound `k`, via last-flip decomposition, 1-stack `OrderedMPDA` base cases,
and Ginsburg–Spanier substitution (`isSemilinear_subst`).

## Main results

- `Papers.arxiv_2212_01301.isSemilinear_of_kFlipPDA`: every `k`-flip PDA language is semilinear.
- `Papers.arxiv_2212_01301.isSemilinearFamily_kFlipPDAFamily`: `kFlipPDAFamily` is semilinear.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section Semilinearity

/-! #### Zero-flip runs and reduction to 1-stack `OrderedMPDA` -/

/-- Single 0-flip step of `M` (allowing `stepEmpty` and `stepPop`, forbidding `stepFlip`). -/
private inductive Step0 {Q Γ α : Type} (M : KFlipPDA Q Γ α) :
    (Q × List Γ) → Option α → (Q × List Γ) → Prop
  | stepEmpty {q q' : Q} {aOpt : Option α} {push : List Γ} :
      (q', push) ∈ M.popTrans q aOpt none → Step0 M (q, []) aOpt (q', push)
  | stepPop {q q' : Q} {aOpt : Option α} {γ : Γ} {rest push : List Γ} :
      (q', push) ∈ M.popTrans q aOpt (some γ) → Step0 M (q, γ :: rest) aOpt (q', push ++ rest)

/-- Multi-step 0-flip run of `M`. -/
private inductive Run0 {Q Γ α : Type} (M : KFlipPDA Q Γ α) :
    (Q × List Γ) → List α → (Q × List Γ) → Prop
  | refl (c : Q × List Γ) : Run0 M c [] c
  | stepEps {c₁ c₂ c₃ w} : Step0 M c₁ none c₂ → Run0 M c₂ w c₃ → Run0 M c₁ w c₃
  | stepChar {c₁ c₂ c₃ a w} : Step0 M c₁ (some a) c₂ → Run0 M c₂ w c₃ → Run0 M c₁ (a :: w) c₃

private lemma run0_trans {Q Γ α : Type} {M : KFlipPDA Q Γ α} {c₁ c₂ c₃ w₁ w₂}
    (h₁ : Run0 M c₁ w₁ c₂) (h₂ : Run0 M c₂ w₂ c₃) : Run0 M c₁ (w₁ ++ w₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | stepEps hs _ ih => exact Run0.stepEps hs (ih h₂)
  | stepChar hs _ ih => exact Run0.stepChar hs (ih h₂)

/-- Multi-step 0-flip run of `M` that never uses `stepEmpty` (only `stepPop`). -/
private inductive NonEmptyRun0 {Q Γ α : Type} (M : KFlipPDA Q Γ α) :
    (Q × List Γ) → List α → (Q × List Γ) → Prop
  | refl (c : Q × List Γ) : NonEmptyRun0 M c [] c
  | stepEps {q₁ q₂ γ rest push c₃ w} :
      (q₂, push) ∈ M.popTrans q₁ none (some γ) →
      NonEmptyRun0 M (q₂, push ++ rest) w c₃ →
      NonEmptyRun0 M (q₁, γ :: rest) w c₃
  | stepChar {q₁ q₂ γ rest push c₃ a w} :
      (q₂, push) ∈ M.popTrans q₁ (some a) (some γ) →
      NonEmptyRun0 M (q₂, push ++ rest) w c₃ →
      NonEmptyRun0 M (q₁, γ :: rest) (a :: w) c₃

private lemma nonEmptyRun0_trans {Q Γ α : Type} {M : KFlipPDA Q Γ α} {c₁ c₂ c₃ w₁ w₂}
    (h₁ : NonEmptyRun0 M c₁ w₁ c₂) (h₂ : NonEmptyRun0 M c₂ w₂ c₃) :
    NonEmptyRun0 M c₁ (w₁ ++ w₂) c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | stepEps htr _ ih => exact NonEmptyRun0.stepEps htr (ih h₂)
  | stepChar htr _ ih => exact NonEmptyRun0.stepChar htr (ih h₂)

private lemma nonEmptyRun0_to_run0 {Q Γ α : Type} {M : KFlipPDA Q Γ α} {c₁ c₂ w}
    (h : NonEmptyRun0 M c₁ w c₂) : Run0 M c₁ w c₂ := by
  induction h with
  | refl _ => exact Run0.refl _
  | stepEps htr _ ih => exact Run0.stepEps (Step0.stepPop htr) ih
  | stepChar htr _ ih => exact Run0.stepChar (Step0.stepPop htr) ih

private lemma nonEmptyRun0_append_stack {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {q₁ q₂ : Q} {s₁ s₂ t : List Γ} {w : List α}
    (h : NonEmptyRun0 M (q₁, s₁) w (q₂, s₂)) :
    NonEmptyRun0 M (q₁, s₁ ++ t) w (q₂, s₂ ++ t) := by
  generalize hc1 : (q₁, s₁) = c₁ at h
  generalize hc2 : (q₂, s₂) = c₂ at h
  induction h generalizing q₁ s₁ with
  | refl _ =>
    subst hc1; injection hc2 with hq hs; subst hq; subst hs; exact NonEmptyRun0.refl _
  | @stepEps _ q₂' _ rest push _ _ htr _ ih =>
    injection hc1 with hq hs; subst hq; subst hs
    have hrec := ih (s₁ := push ++ rest) rfl hc2
    exact NonEmptyRun0.stepEps htr (by simpa [List.append_assoc] using hrec)
  | @stepChar _ q₂' _ rest push _ _ _ htr _ ih =>
    injection hc1 with hq hs; subst hq; subst hs
    have hrec := ih (s₁ := push ++ rest) rfl hc2
    exact NonEmptyRun0.stepChar htr (by simpa [List.append_assoc] using hrec)

/-- Split any non-empty 0-flip run from `(p₁, s ++ rest)` to `(p₂, [])` at the first moment `s` is
drained and `rest` is exposed. -/
private lemma nonEmptyRun0_split_prefix {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {p₁ p₂ : Q} {s rest : List Γ} {w : List α}
    (h : NonEmptyRun0 M (p₁, s ++ rest) w (p₂, [])) :
    ∃ q_m w₁ w₂, w = w₁ ++ w₂ ∧
      NonEmptyRun0 M (p₁, s) w₁ (q_m, []) ∧ NonEmptyRun0 M (q_m, rest) w₂ (p₂, []) := by
  generalize hc1 : (p₁, s ++ rest) = c₁ at h
  generalize hc2 : (p₂, ([] : List Γ)) = c₂ at h
  induction h generalizing p₁ s with
  | refl _ =>
    subst hc1; injection hc2 with hq hs; subst hq
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hs.symm
    exact ⟨p₂, [], [], rfl, NonEmptyRun0.refl _, NonEmptyRun0.refl _⟩
  | @stepEps q₁ q₂ γ rest' push c₃ w' htr hrest ih =>
    cases s with
    | nil =>
      injection hc1 with hq hs; subst hq; subst hs
      exact ⟨p₁, [], w', rfl, NonEmptyRun0.refl _, NonEmptyRun0.stepEps htr (hc2 ▸ hrest)⟩
    | cons γ₀ s' =>
      injection hc1 with hq hs; subst hq
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      obtain ⟨q_m, w₁, w₂, rfl, hne1, hne2⟩ :=
        ih (p₁ := q₂) (s := push ++ s') (by simp [List.append_assoc]) hc2
      exact ⟨q_m, w₁, w₂, rfl, NonEmptyRun0.stepEps htr hne1, hne2⟩
  | @stepChar q₁ q₂ γ rest' push c₃ a w' htr hrest ih =>
    cases s with
    | nil =>
      injection hc1 with hq hs; subst hq; subst hs
      exact ⟨p₁, [], a :: w', rfl, NonEmptyRun0.refl _, NonEmptyRun0.stepChar htr (hc2 ▸ hrest)⟩
    | cons γ₀ s' =>
      injection hc1 with hq hs; subst hq
      simp only [List.cons_append, List.cons.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      obtain ⟨q_m, w₁, w₂, rfl, hne1, hne2⟩ :=
        ih (p₁ := q₂) (s := push ++ s') (by simp [List.append_assoc]) hc2
      exact ⟨q_m, a :: w₁, w₂, rfl, NonEmptyRun0.stepChar htr hne1, hne2⟩

/-- Split any 0-flip run from `(p₁, s ++ rest)` to `(p₂, [])` at the first moment `s` is drained
and `rest` is exposed. -/
private lemma run0_split_prefix {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {p₁ p₂ : Q} {s rest : List Γ} {w : List α}
    (h : Run0 M (p₁, s ++ rest) w (p₂, [])) :
    ∃ q_m w₁ w₂, w = w₁ ++ w₂ ∧
      NonEmptyRun0 M (p₁, s) w₁ (q_m, []) ∧ Run0 M (q_m, rest) w₂ (p₂, []) := by
  generalize hc1 : (p₁, s ++ rest) = c₁ at h
  generalize hc2 : (p₂, ([] : List Γ)) = c₂ at h
  induction h generalizing p₁ s with
  | refl _ =>
    subst hc1; injection hc2 with hq hs; subst hq
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hs.symm
    exact ⟨p₂, [], [], rfl, NonEmptyRun0.refl _, Run0.refl _⟩
  | stepEps hs hrest ih =>
    subst hc1
    cases s with
    | nil =>
      exact ⟨p₁, [], _, rfl, NonEmptyRun0.refl _, Run0.stepEps hs (by simpa [hc2] using hrest)⟩
    | cons γ s' =>
      cases hs with
      | @stepPop _ q' _ _ _ push htr =>
        obtain ⟨q_m, w₁, w₂, rfl, hne, hr⟩ :=
          ih (p₁ := q') (s := push ++ s') (by simp [List.append_assoc]) hc2
        exact ⟨q_m, w₁, w₂, rfl, NonEmptyRun0.stepEps htr hne, hr⟩
  | @stepChar _ _ _ a _ hs hrest ih =>
    subst hc1
    cases s with
    | nil =>
      exact ⟨p₁, [], a :: _, rfl, NonEmptyRun0.refl _,
        Run0.stepChar hs (by simpa [hc2] using hrest)⟩
    | cons γ s' =>
      cases hs with
      | @stepPop _ q' _ _ _ push htr =>
        obtain ⟨q_m, w₁, w₂, rfl, hne, hr⟩ :=
          ih (p₁ := q') (s := push ++ s') (by simp [List.append_assoc]) hc2
        exact ⟨q_m, a :: w₁, w₂, rfl, NonEmptyRun0.stepChar htr hne, hr⟩

private lemma run0_iff_kFlipRun_const {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {q₁ q₂ : Q} {st₁ st₂ : List Γ} {f : ℕ} {w : List α} :
    Run0 M (q₁, st₁) w (q₂, st₂) ↔ M.Run (q₁, st₁, f) w (q₂, st₂, f) := by
  constructor
  · intro h
    generalize hc1 : (q₁, st₁) = c₁ at h
    generalize hc2 : (q₂, st₂) = c₂ at h
    induction h generalizing q₁ st₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq hs; subst hq; subst hs; exact KFlipPDA.Run.refl _
    | stepEps hs _ ih =>
      subst hc1
      cases hs with
      | stepEmpty htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty htr) (ih rfl hc2)
      | stepPop htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop htr) (ih rfl hc2)
    | stepChar hs _ ih =>
      subst hc1
      cases hs with
      | stepEmpty htr => exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty htr) (ih rfl hc2)
      | stepPop htr => exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop htr) (ih rfl hc2)
  · intro h
    generalize hc1 : (q₁, st₁, f) = c₁ at h
    generalize hc2 : (q₂, st₂, f) = c₂ at h
    induction h generalizing q₁ st₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq h2; injection h2 with hs _; subst hq; subst hs
      exact Run0.refl _
    | stepEps hs hrest ih =>
      subst hc1
      cases hs with
      | stepEmpty htr => exact Run0.stepEps (Step0.stepEmpty htr) (ih rfl hc2)
      | stepPop htr => exact Run0.stepEps (Step0.stepPop htr) (ih rfl hc2)
      | stepFlip _ _ =>
        have hle := KFlipPDA.Run.flips_mono (hc2 ▸ hrest); omega
    | stepChar hs hrest ih =>
      subst hc1
      cases hs with
      | stepEmpty htr => exact Run0.stepChar (Step0.stepEmpty htr) (ih rfl hc2)
      | stepPop htr => exact Run0.stepChar (Step0.stepPop htr) (ih rfl hc2)
      | stepFlip _ _ =>
        have hle := KFlipPDA.Run.flips_mono (hc2 ▸ hrest); omega

/-- Semilinearity of `nonEmptyPop0Lang M γ p₁ p₂ = { w | NonEmptyRun0 M (p₁, [γ]) w (p₂, []) }`
via a 1-stack `OrderedMPDA`. -/
private def nonEmptyPop0Lang {Q Γ α : Type} (M : KFlipPDA Q Γ α) (γ : Γ) (p₁ p₂ : Q) :
    Language α :=
  { w | NonEmptyRun0 M (p₁, [γ]) w (p₂, []) }

private lemma isSemilinear_nonEmptyPop0Lang {Q Γ α : Type} [Finite Q] [Finite Γ] [Finite α]
    (M : KFlipPDA Q Γ α) (γ : Γ) (p₁ p₂ : Q) :
    IsSemilinear (nonEmptyPop0Lang M γ p₁ p₂) := by
  classical
  let A : OrderedMPDA (Option Q ⊕ Unit) Γ α 1 :=
    { start := Sum.inl none
      accept := {Sum.inr ()}
      trans := fun s aOpt top =>
        match s, aOpt, top with
        | Sum.inl none, none, none => {(Sum.inl (some p₁), fun _ => [γ])}
        | Sum.inl (some q), aOpt, some (_, γ') =>
            (M.popTrans q aOpt (some γ')).image fun p => (Sum.inl (some p.1), fun _ => p.2)
        | Sum.inl (some q), none, none =>
            if q = p₂ then {(Sum.inr (), fun _ => [])} else ∅
        | _, _, _ => ∅ }
  have hdone : ∀ {st w q' st'}, A.Reach (Sum.inr (), st) w (q', st') →
      w = [] ∧ q' = Sum.inr () ∧ st' = st := by
    intro st w q' st' hr
    cases hr with
    | refl _ => exact ⟨rfl, rfl, rfl⟩
    | stepEps hs _ => cases hs <;> simp [A] at *
    | stepChar hs _ => cases hs <;> simp [A] at *
  have hsim_sound : ∀ {q st w st_f},
      A.Reach (Sum.inl (some q), fun _ => st) w (Sum.inr (), st_f) →
      NonEmptyRun0 M (q, st) w (p₂, []) := by
    intro q st w st_f hr
    generalize hc1 : (Sum.inl (some q), (fun _ : Fin 1 => st)) = c₁ at hr
    generalize hc2 : (Sum.inr (), st_f) = c₂ at hr
    induction hr generalizing q st with
    | refl _ => subst hc1; cases hc2
    | stepEps hs hrest ih =>
      subst hc1
      generalize hst_eq : (fun _ : Fin 1 => st) = st1 at hs
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        have hst0 : st = [] := by simpa using congrFun hst_eq 0
        subst hst0
        simp only [A] at htr
        split_ifs at htr with hq
        · subst hq
          simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          obtain ⟨rfl, _, _⟩ := hdone (hc2 ▸ hrest)
          exact NonEmptyRun0.refl _
        · simp at htr
      | @stepPop _ q' _ j γ' rest _ push _ hstj htr =>
        have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
        have hst_cons : st = γ' :: rest := by simpa [← hst_eq] using hstj
        subst hst_cons
        simp only [A, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hq' hpush; subst hq'; subst hpush
        have hst' : (fun i : Fin 1 => push'' ++ if i = 0 then rest else st1 i) =
            fun _ => push'' ++ rest := funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
        exact NonEmptyRun0.stepEps h0 (ih (by rw [hst']) hc2)
    | stepChar hs _ ih =>
      subst hc1
      generalize hst_eq : (fun _ : Fin 1 => st) = st1 at hs
      cases hs with
      | stepEmpty htr => simp [A] at htr
      | @stepPop _ q' _ j γ' rest _ push _ hstj htr =>
        have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
        have hst_cons : st = γ' :: rest := by simpa [← hst_eq] using hstj
        subst hst_cons
        simp only [A, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hq' hpush; subst hq'; subst hpush
        have hst' : (fun i : Fin 1 => push'' ++ if i = 0 then rest else st1 i) =
            fun _ => push'' ++ rest := funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
        exact NonEmptyRun0.stepChar h0 (ih (by rw [hst']) hc2)
  have hsim_comp : ∀ {q st w}, NonEmptyRun0 M (q, st) w (p₂, []) →
      A.Reach (Sum.inl (some q), fun _ => st) w (Sum.inr (), fun _ => []) := by
    intro q st w hr
    generalize hc1 : (q, st) = c₁ at hr
    generalize hc2 : (p₂, ([] : List Γ)) = c₂ at hr
    induction hr generalizing q st with
    | refl _ =>
      subst hc1; injection hc2 with hq hs; subst hq; subst hs
      exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty (by simp [A]))
        (OrderedMPDA.Reach.refl _)
    | @stepEps _ q₂ γ' rest push _ _ htr _ ih =>
      injection hc1 with hq hs; subst hq; subst hs
      have hst' : (fun i : Fin 1 => push ++ if i = 0 then rest else γ' :: rest) =
          fun _ => push ++ rest := funext fun i => by
        have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
      have hstep : A.Step (Sum.inl (some q), fun _ => γ' :: rest) none
          (Sum.inl (some q₂), fun _ => push ++ rest) := by
        rw [← hst']
        exact OrderedMPDA.Step.stepPop (j := 0) (fun i hi => absurd hi (Nat.not_lt_zero _)) rfl
          (by simp only [A, Finset.mem_image, Prod.exists]; exact ⟨q₂, push, htr, rfl⟩)
      exact OrderedMPDA.Reach.stepEps hstep (ih rfl hc2)
    | @stepChar _ q₂ γ' rest push _ a _ htr _ ih =>
      injection hc1 with hq hs; subst hq; subst hs
      have hst' : (fun i : Fin 1 => push ++ if i = 0 then rest else γ' :: rest) =
          fun _ => push ++ rest := funext fun i => by
        have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
      have hstep : A.Step (Sum.inl (some q), fun _ => γ' :: rest) (some a)
          (Sum.inl (some q₂), fun _ => push ++ rest) := by
        rw [← hst']
        exact OrderedMPDA.Step.stepPop (j := 0) (fun i hi => absurd hi (Nat.not_lt_zero _)) rfl
          (by simp only [A, Finset.mem_image, Prod.exists]; exact ⟨q₂, push, htr, rfl⟩)
      exact OrderedMPDA.Reach.stepChar hstep (ih rfl hc2)
  have hlang : A.lang = nonEmptyPop0Lang M γ p₁ p₂ := by
    ext w
    rw [OrderedMPDA.mem_lang]
    constructor
    · rintro ⟨q_f, hqf, st_f, hr⟩
      simp only [A, Set.mem_singleton_iff] at hqf; subst hqf
      cases hr with
      | stepEps hs hrest =>
        cases hs with
        | stepEmpty htr =>
          simp only [A, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          exact hsim_sound hrest
        | stepPop _ hstj _ => cases hstj
      | stepChar hs _ =>
        cases hs with
        | stepEmpty htr => simp [A] at htr
        | stepPop _ hstj _ => cases hstj
    · intro hw
      refine ⟨Sum.inr (), rfl, fun _ => [], ?_⟩
      exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty (by simp [A])) (hsim_comp hw)
  rw [← hlang]
  exact isSemilinear_of_mpda A

/-- Semilinearity of `empty0Lang M q_s q_f = { w | Run0 M (q_s, []) w (q_f, []) }` via a 1-stack
`OrderedMPDA`. -/
private def empty0Lang {Q Γ α : Type} (M : KFlipPDA Q Γ α) (q_s q_f : Q) : Language α :=
  { w | Run0 M (q_s, []) w (q_f, []) }

private lemma isSemilinear_empty0Lang {Q Γ α : Type} [Finite Q] [Finite Γ] [Finite α]
    (M : KFlipPDA Q Γ α) (q_s q_f : Q) :
    IsSemilinear (empty0Lang M q_s q_f) := by
  classical
  let A : OrderedMPDA (Q ⊕ Unit) Γ α 1 :=
    { start := Sum.inl q_s
      accept := {Sum.inr ()}
      trans := fun s aOpt top =>
        match s, aOpt, top with
        | Sum.inl q, none, none =>
            (M.popTrans q none none).image (fun p => (Sum.inl p.1, fun _ => p.2)) ∪
              (if q = q_f then {(Sum.inr (), fun _ => [])} else ∅)
        | Sum.inl q, some a, none =>
            (M.popTrans q (some a) none).image fun p => (Sum.inl p.1, fun _ => p.2)
        | Sum.inl q, aOpt, some (_, γ') =>
            (M.popTrans q aOpt (some γ')).image fun p => (Sum.inl p.1, fun _ => p.2)
        | Sum.inr (), _, _ => ∅ }
  have hdone : ∀ {st w q' st'}, A.Reach (Sum.inr (), st) w (q', st') →
      w = [] ∧ q' = Sum.inr () ∧ st' = st := by
    intro st w q' st' hr
    cases hr with
    | refl _ => exact ⟨rfl, rfl, rfl⟩
    | stepEps hs _ => cases hs <;> simp [A] at *
    | stepChar hs _ => cases hs <;> simp [A] at *
  have hsound : ∀ {q st w st_f},
      A.Reach (Sum.inl q, fun _ => st) w (Sum.inr (), st_f) → Run0 M (q, st) w (q_f, []) := by
    intro q st w st_f hr
    generalize hc1 : (Sum.inl q, (fun _ : Fin 1 => st)) = c₁ at hr
    generalize hc2 : (Sum.inr (), st_f) = c₂ at hr
    induction hr generalizing q st with
    | refl _ => subst hc1; cases hc2
    | stepEps hs hrest ih =>
      subst hc1
      generalize hst_eq : (fun _ : Fin 1 => st) = st1 at hs
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        have hst0 : st = [] := by simpa using congrFun hst_eq 0
        subst hst0
        simp only [A, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩ | hfin
        · injection hEq with hq' hpush; subst hq'; subst hpush
          exact Run0.stepEps (Step0.stepEmpty h0) (ih rfl hc2)
        · split_ifs at hfin with hq
          · subst hq
            simp only [Finset.mem_singleton, Prod.mk.injEq] at hfin
            rcases hfin with ⟨rfl, rfl⟩
            obtain ⟨rfl, _, _⟩ := hdone (hc2 ▸ hrest)
            exact Run0.refl _
          · simp at hfin
      | @stepPop _ q' _ j γ' rest _ push _ hstj htr =>
        have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
        have hst_cons : st = γ' :: rest := by simpa [← hst_eq] using hstj
        subst hst_cons
        simp only [A, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hq' hpush; subst hq'; subst hpush
        have hst' : (fun i : Fin 1 => push'' ++ if i = 0 then rest else st1 i) =
            fun _ => push'' ++ rest := funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
        exact Run0.stepEps (Step0.stepPop h0) (ih (by rw [hst']) hc2)
    | stepChar hs _ ih =>
      subst hc1
      generalize hst_eq : (fun _ : Fin 1 => st) = st1 at hs
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        have hst0 : st = [] := by simpa using congrFun hst_eq 0
        subst hst0
        simp only [A, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hq' hpush; subst hq'; subst hpush
        exact Run0.stepChar (Step0.stepEmpty h0) (ih rfl hc2)
      | @stepPop _ q' _ j γ' rest _ push _ hstj htr =>
        have hj0 : j = 0 := Subsingleton.elim j 0; subst hj0
        have hst_cons : st = γ' :: rest := by simpa [← hst_eq] using hstj
        subst hst_cons
        simp only [A, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hq' hpush; subst hq'; subst hpush
        have hst' : (fun i : Fin 1 => push'' ++ if i = 0 then rest else st1 i) =
            fun _ => push'' ++ rest := funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
        exact Run0.stepChar (Step0.stepPop h0) (ih (by rw [hst']) hc2)
  have hcomp : ∀ {q st w}, Run0 M (q, st) w (q_f, []) →
      A.Reach (Sum.inl q, fun _ => st) w (Sum.inr (), fun _ => []) := by
    intro q st w hr
    generalize hc1 : (q, st) = c₁ at hr
    generalize hc2 : (q_f, ([] : List Γ)) = c₂ at hr
    induction hr generalizing q st with
    | refl _ =>
      subst hc1; injection hc2 with hq hs; subst hq; subst hs
      exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty (by simp [A]))
        (OrderedMPDA.Reach.refl _)
    | stepEps hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        exact OrderedMPDA.Reach.stepEps (OrderedMPDA.Step.stepEmpty
          (by simp only [A, Finset.mem_union, Finset.mem_image, Prod.exists]
              exact Or.inl ⟨q', push, htr, rfl⟩)) (ih rfl hc2)
      | @stepPop _ q' _ γ' rest push htr =>
        have hst' : (fun i : Fin 1 => push ++ if i = 0 then rest else γ' :: rest) =
            fun _ => push ++ rest := funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
        have hstep : A.Step (Sum.inl q, fun _ => γ' :: rest) none
            (Sum.inl q', fun _ => push ++ rest) := by
          rw [← hst']
          exact OrderedMPDA.Step.stepPop (j := 0) (fun i hi => absurd hi (Nat.not_lt_zero _)) rfl
            (by simp only [A, Finset.mem_image, Prod.exists]; exact ⟨q', push, htr, rfl⟩)
        exact OrderedMPDA.Reach.stepEps hstep (ih rfl hc2)
    | @stepChar _ _ _ a _ hs _ ih =>
      subst hc1
      cases hs with
      | @stepEmpty _ q' _ push htr =>
        exact OrderedMPDA.Reach.stepChar (OrderedMPDA.Step.stepEmpty
          (by simp only [A, Finset.mem_image, Prod.exists]; exact ⟨q', push, htr, rfl⟩))
          (ih rfl hc2)
      | @stepPop _ q' _ γ' rest push htr =>
        have hst' : (fun i : Fin 1 => push ++ if i = 0 then rest else γ' :: rest) =
            fun _ => push ++ rest := funext fun i => by
          have hi : i = 0 := Subsingleton.elim i 0; simp [hi]
        have hstep : A.Step (Sum.inl q, fun _ => γ' :: rest) (some a)
            (Sum.inl q', fun _ => push ++ rest) := by
          rw [← hst']
          exact OrderedMPDA.Step.stepPop (j := 0) (fun i hi => absurd hi (Nat.not_lt_zero _)) rfl
            (by simp only [A, Finset.mem_image, Prod.exists]; exact ⟨q', push, htr, rfl⟩)
        exact OrderedMPDA.Reach.stepChar hstep (ih rfl hc2)
  have hlang : A.lang = empty0Lang M q_s q_f := by
    ext w
    rw [OrderedMPDA.mem_lang]
    constructor
    · rintro ⟨q', hq', st_f, hr⟩
      simp only [A, Set.mem_singleton_iff] at hq'; subst hq'
      exact hsound hr
    · intro hw
      exact ⟨Sum.inr (), rfl, fun _ => [], hcomp hw⟩
  rw [← hlang]
  exact isSemilinear_of_mpda A

/-! #### Reduction to empty-stack acceptance (`drainKFlip`) -/

private noncomputable def drainKFlip {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : KFlipPDA Q Γ α) : KFlipPDA (Option Q) Γ α where
  start := some M.start
  accept := {none}
  flipBound := M.flipBound
  popTrans s aOpt top :=
    match s, aOpt, top with
    | some q, none, none =>
        (M.popTrans q none none).image (fun p => (some p.1, p.2)) ∪
          (if @Decidable.decide (q ∈ M.accept) (Classical.propDecidable _) then {(none, [])} else ∅)
    | some q, none, some γ =>
        (M.popTrans q none (some γ)).image (fun p => (some p.1, p.2)) ∪
          (if @Decidable.decide (q ∈ M.accept) (Classical.propDecidable _) then {(none, [γ])}
            else ∅)
    | some q, some a, top => (M.popTrans q (some a) top).image fun p => (some p.1, p.2)
    | none, none, some _ => {(none, [])}
    | none, _, _ => ∅
  flipTrans s aOpt :=
    match s with
    | some q => (M.flipTrans q aOpt).image some
    | none => ∅

private lemma drainKFlip_run_none {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : KFlipPDA Q Γ α) {st₁ st₂ : List Γ} {f₁ f₂ : ℕ} {w : List α}
    (h : (drainKFlip M).Run (none, st₁, f₁) w (none, st₂, f₂)) : w = [] ∧ f₁ = f₂ := by
  generalize hc1 : ((none : Option Q), st₁, f₁) = c₁ at h
  generalize hc2 : ((none : Option Q), st₂, f₂) = c₂ at h
  induction h generalizing st₁ f₁ with
  | refl _ => subst hc1; injection hc2 with _ h2; injection h2 with _ hf; exact ⟨rfl, hf.symm⟩
  | stepEps hs _ ih =>
    subst hc1
    cases hs with
    | stepEmpty htr => simp [drainKFlip] at htr
    | stepPop htr =>
      simp only [drainKFlip, Finset.mem_singleton, Prod.mk.injEq] at htr
      rcases htr with ⟨rfl, rfl⟩; exact ih rfl hc2
    | stepFlip _ htr => simp [drainKFlip] at htr
  | stepChar hs _ _ =>
    subst hc1
    cases hs with
    | stepEmpty htr => simp [drainKFlip] at htr
    | stepPop htr => simp [drainKFlip] at htr
    | stepFlip _ htr => simp [drainKFlip] at htr

private lemma drainKFlip_drain_stack {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : KFlipPDA Q Γ α) (st : List Γ) (f : ℕ) :
    (drainKFlip M).Run (none, st, f) [] (none, [], f) := by
  induction st with
  | nil => exact KFlipPDA.Run.refl _
  | cons γ rest ih =>
    have hstep : (drainKFlip M).Step (none, γ :: rest, f) none (none, [] ++ rest, f) :=
      KFlipPDA.Step.stepPop (by simp [drainKFlip])
    exact KFlipPDA.Run.stepEps hstep ih

private lemma drainKFlip_lang_eq {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : KFlipPDA Q Γ α) :
    M.lang = { w | ∃ f, (drainKFlip M).Run (some M.start, [], 0) w (none, [], f) } := by
  classical
  have hsound : ∀ {q st f w st₂ f₂},
      (drainKFlip M).Run (some q, st, f) w (none, st₂, f₂) →
      ∃ q' ∈ M.accept, ∃ st' f', M.Run (q, st, f) w (q', st', f') := by
    intro q st f w st₂ f₂ hr
    generalize hc1 : (some q, st, f) = c₁ at hr
    generalize hc2 : ((none : Option Q), st₂, f₂) = c₂ at hr
    induction hr generalizing q st f with
    | refl _ => subst hc1; cases hc2
    | stepEps hs hrest ih =>
      subst hc1
      cases hs with
      | stepEmpty htr =>
        simp only [drainKFlip, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩ | hfin
        · injection hEq with hq' hpush; subst hq'; subst hpush
          obtain ⟨qa, hqa, sta, fa, hM⟩ := ih rfl hc2
          exact ⟨qa, hqa, sta, fa, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty h0) hM⟩
        · split_ifs at hfin with hacc
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at hfin
            rcases hfin with ⟨rfl, rfl⟩
            obtain ⟨rfl, _⟩ := drainKFlip_run_none M (hc2 ▸ hrest)
            exact ⟨q, of_decide_eq_true hacc, [], f, KFlipPDA.Run.refl _⟩
          · simp at hfin
      | stepPop htr =>
        simp only [drainKFlip, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩ | hfin
        · injection hEq with hq' hpush; subst hq'; subst hpush
          obtain ⟨qa, hqa, sta, fa, hM⟩ := ih rfl hc2
          exact ⟨qa, hqa, sta, fa, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop h0) hM⟩
        · split_ifs at hfin with hacc
          · simp only [Finset.mem_singleton, Prod.mk.injEq] at hfin
            rcases hfin with ⟨rfl, rfl⟩
            obtain ⟨rfl, _⟩ := drainKFlip_run_none M (hc2 ▸ hrest)
            exact ⟨q, of_decide_eq_true hacc, _ :: _, f, KFlipPDA.Run.refl _⟩
          · simp at hfin
      | stepFlip hlt htr =>
        simp only [drainKFlip, Finset.mem_image] at htr
        rcases htr with ⟨q'', h0, rfl⟩
        obtain ⟨qa, hqa, sta, fa, hM⟩ := ih rfl hc2
        exact ⟨qa, hqa, sta, fa, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt h0) hM⟩
    | stepChar hs _ ih =>
      subst hc1
      cases hs with
      | stepEmpty htr =>
        simp only [drainKFlip, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hq' hpush; subst hq'; subst hpush
        obtain ⟨qa, hqa, sta, fa, hM⟩ := ih rfl hc2
        exact ⟨qa, hqa, sta, fa, KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty h0) hM⟩
      | stepPop htr =>
        simp only [drainKFlip, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩
        injection hEq with hq' hpush; subst hq'; subst hpush
        obtain ⟨qa, hqa, sta, fa, hM⟩ := ih rfl hc2
        exact ⟨qa, hqa, sta, fa, KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop h0) hM⟩
      | stepFlip hlt htr =>
        simp only [drainKFlip, Finset.mem_image] at htr
        rcases htr with ⟨q'', h0, rfl⟩
        obtain ⟨qa, hqa, sta, fa, hM⟩ := ih rfl hc2
        exact ⟨qa, hqa, sta, fa, KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt h0) hM⟩
  have hlift : ∀ {q₁ st₁ f₁ q₂ st₂ f₂ w}, M.Run (q₁, st₁, f₁) w (q₂, st₂, f₂) →
      (drainKFlip M).Run (some q₁, st₁, f₁) w (some q₂, st₂, f₂) := by
    intro q₁ st₁ f₁ q₂ st₂ f₂ w hr
    generalize hc1 : (q₁, st₁, f₁) = c₁ at hr
    generalize hc2 : (q₂, st₂, f₂) = c₂ at hr
    induction hr generalizing q₁ st₁ f₁ with
    | refl _ =>
      subst hc1; injection hc2 with hq h2; injection h2 with hst hf; subst hq; subst hst; subst hf
      exact KFlipPDA.Run.refl _
    | stepEps hs _ ih =>
      subst hc1
      cases hs with
      | stepEmpty htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty
          (by simp only [drainKFlip, Finset.mem_union, Finset.mem_image, Prod.exists]
              exact Or.inl ⟨_, _, htr, rfl⟩)) (ih rfl hc2)
      | stepPop htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop
          (by simp only [drainKFlip, Finset.mem_union, Finset.mem_image, Prod.exists]
              exact Or.inl ⟨_, _, htr, rfl⟩)) (ih rfl hc2)
      | stepFlip hlt htr =>
        exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hlt
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2)
    | stepChar hs _ ih =>
      subst hc1
      cases hs with
      | stepEmpty htr =>
        exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty
          (by simp only [drainKFlip, Finset.mem_image, Prod.exists]; exact ⟨_, _, htr, rfl⟩))
          (ih rfl hc2)
      | stepPop htr =>
        exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop
          (by simp only [drainKFlip, Finset.mem_image, Prod.exists]; exact ⟨_, _, htr, rfl⟩))
          (ih rfl hc2)
      | stepFlip hlt htr =>
        exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hlt
          (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2)
  ext w
  rw [KFlipPDA.mem_lang]
  constructor
  · rintro ⟨q, hq, st, f, hr⟩
    refine ⟨f, ?_⟩
    have h1 := hlift hr
    have h2 : (drainKFlip M).Step (some q, st, f) none (none, st, f) := by
      cases st with
      | nil => exact KFlipPDA.Step.stepEmpty (by simp [drainKFlip, hq])
      | cons γ rest =>
        have := KFlipPDA.Step.stepPop (M := drainKFlip M) (q := some q) (q' := none) (aOpt := none)
          (γ := γ) (rest := rest) (push := [γ]) (f := f) (by simp [drainKFlip, hq])
        simpa using this
    simpa using h1.trans (KFlipPDA.Run.stepEps h2 (drainKFlip_drain_stack M st f))
  · rintro ⟨f, hr⟩
    exact hsound hr

/-! #### Last-flip decomposition and `preKFlipPDA` lemmas -/

/-- Split any run with `f₁ < f₂` at its last flip transition. -/
private lemma kFlipPDA_split_last_flip {Q Γ α : Type} {M : KFlipPDA Q Γ α}
    {q₁ q₂ : Q} {st₁ st₂ : List Γ} {f₁ f₂ : ℕ} {w : List α}
    (h : M.Run (q₁, st₁, f₁) w (q₂, st₂, f₂)) (hlt : f₁ < f₂) :
    ∃ q_b q_a st_b aOpt w₁ w₂,
      w = w₁ ++ (match aOpt with | none => [] | some a => [a]) ++ w₂ ∧
      M.Run (q₁, st₁, f₁) w₁ (q_b, st_b, f₂ - 1) ∧
      f₂ - 1 < M.flipBound ∧ q_a ∈ M.flipTrans q_b aOpt ∧
      Run0 M (q_a, st_b.reverse) w₂ (q₂, st₂) := by
  generalize hc1 : (q₁, st₁, f₁) = c₁ at h
  generalize hc2 : (q₂, st₂, f₂) = c₂ at h
  induction h generalizing q₁ st₁ f₁ with
  | refl _ =>
    subst hc1; injection hc2 with _ h2; injection h2 with _ hf; omega
  | @stepEps _ _ _ w_rest hs hrest ih =>
    subst hc1
    cases hs with
    | stepEmpty htr =>
      obtain ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw, hpre, hlt', hfl, hpost⟩ := ih hlt rfl hc2
      exact ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw,
        KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty htr) hpre, hlt', hfl, hpost⟩
    | stepPop htr =>
      obtain ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw, hpre, hlt', hfl, hpost⟩ := ih hlt rfl hc2
      exact ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw,
        KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop htr) hpre, hlt', hfl, hpost⟩
    | @stepFlip _ q' _ _ _ hltM htr =>
      have hrest' : M.Run (q', st₁.reverse, f₁ + 1) w_rest (q₂, st₂, f₂) := hc2 ▸ hrest
      have hmono := KFlipPDA.Run.flips_mono hrest'
      by_cases heq : f₁ + 1 = f₂
      · have hfsub : f₂ - 1 = f₁ := by omega
        rw [hfsub]
        refine ⟨q₁, q', st₁, none, [], w_rest, by simp, KFlipPDA.Run.refl _, hltM, htr, ?_⟩
        exact run0_iff_kFlipRun_const.mpr (heq ▸ hrest')
      · obtain ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw, hpre, hlt', hfl, hpost⟩ :=
          ih (by omega) rfl hc2
        exact ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw,
          KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip hltM htr) hpre, hlt', hfl, hpost⟩
  | @stepChar _ _ _ a w_rest hs hrest ih =>
    subst hc1
    cases hs with
    | stepEmpty htr =>
      obtain ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw, hpre, hlt', hfl, hpost⟩ := ih hlt rfl hc2
      exact ⟨q_b, q_a, st_b, aOpt, a :: w₁, w₂, by simp [hw],
        KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty htr) hpre, hlt', hfl, hpost⟩
    | stepPop htr =>
      obtain ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw, hpre, hlt', hfl, hpost⟩ := ih hlt rfl hc2
      exact ⟨q_b, q_a, st_b, aOpt, a :: w₁, w₂, by simp [hw],
        KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop htr) hpre, hlt', hfl, hpost⟩
    | @stepFlip _ q' _ _ _ hltM htr =>
      have hrest' : M.Run (q', st₁.reverse, f₁ + 1) w_rest (q₂, st₂, f₂) := hc2 ▸ hrest
      have hmono := KFlipPDA.Run.flips_mono hrest'
      by_cases heq : f₁ + 1 = f₂
      · have hfsub : f₂ - 1 = f₁ := by omega
        rw [hfsub]
        refine ⟨q₁, q', st₁, some a, [], w_rest, by simp, KFlipPDA.Run.refl _, hltM, htr, ?_⟩
        exact run0_iff_kFlipRun_const.mpr (heq ▸ hrest')
      · obtain ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw, hpre, hlt', hfl, hpost⟩ :=
          ih (by omega) rfl hc2
        exact ⟨q_b, q_a, st_b, aOpt, a :: w₁, w₂, by simp [hw],
          KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip hltM htr) hpre, hlt', hfl, hpost⟩

private abbrev PreAlpha (Q Γ α : Type) := α ⊕ (Γ × Q × Q) ⊕ (Q × Q)

private inductive PreState (Q : Type) : Type
  | sim (q : Q)
  | postFlip (q_a : Q)
  | drain (q_a cur : Q)
  | done
  deriving DecidableEq

private instance instFinitePreState {Q : Type} [Finite Q] : Finite (PreState Q) := by
  let f : PreState Q → (Q ⊕ Q) ⊕ (Q × Q) ⊕ Unit
    | .sim q => Sum.inl (Sum.inl q)
    | .postFlip q_a => Sum.inl (Sum.inr q_a)
    | .drain q_a cur => Sum.inr (Sum.inl (q_a, cur))
    | .done => Sum.inr (Sum.inr ())
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h <;> simp_all
  exact Finite.of_injective f hinj

private def preSubst {Q Γ α : Type} (M : KFlipPDA Q Γ α) : PreAlpha Q Γ α → Language α
  | Sum.inl a => {[a]}
  | Sum.inr (Sum.inl (γ, p₁, p₂)) => nonEmptyPop0Lang M γ p₁ p₂
  | Sum.inr (Sum.inr (q_m, q_f)) => empty0Lang M q_m q_f

private noncomputable def preKFlipPDA {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (M : KFlipPDA Q Γ α) (q_f : Q) (k : ℕ) : KFlipPDA (PreState Q) Γ (PreAlpha Q Γ α) where
  start := .sim M.start
  accept := {.done}
  flipBound := k
  popTrans s cOpt top :=
    match s, cOpt, top with
    | .sim q, none, none =>
        (M.popTrans q none none).image (fun p => (.sim p.1, p.2)) ∪
          (M.flipTrans q none).image fun q_a => (.postFlip q_a, [])
    | .sim q, none, some γ =>
        (M.popTrans q none (some γ)).image (fun p => (.sim p.1, p.2)) ∪
          (M.flipTrans q none).image fun q_a => (.postFlip q_a, [γ])
    | .sim q, some (Sum.inl a), none =>
        (M.popTrans q (some a) none).image (fun p => (.sim p.1, p.2)) ∪
          (M.flipTrans q (some a)).image fun q_a => (.postFlip q_a, [])
    | .sim q, some (Sum.inl a), some γ =>
        (M.popTrans q (some a) (some γ)).image (fun p => (.sim p.1, p.2)) ∪
          (M.flipTrans q (some a)).image fun q_a => (.postFlip q_a, [γ])
    | .postFlip q_a, some (Sum.inr (Sum.inr (q_m, q_end))), none =>
        if q_end = q_f then {(.drain q_a q_m, [])} else ∅
    | .postFlip q_a, some (Sum.inr (Sum.inr (q_m, q_end))), some γ =>
        if q_end = q_f then {(.drain q_a q_m, [γ])} else ∅
    | .drain q_a cur, some (Sum.inr (Sum.inl (γ', cur', cur_t))), some γ =>
        if γ' = γ ∧ cur_t = cur then {(.drain q_a cur', [])} else ∅
    | .drain q_a cur, none, none =>
        if cur = q_a then {(.done, [])} else ∅
    | _, _, _ => ∅
  flipTrans s cOpt :=
    match s, cOpt with
    | .sim q, none => (M.flipTrans q none).image PreState.sim
    | .sim q, some (Sum.inl a) => (M.flipTrans q (some a)).image PreState.sim
    | _, _ => ∅

private lemma run0_of_popTrans_eq {Q Γ α : Type} {M₁ M₂ : KFlipPDA Q Γ α}
    (hpop : M₁.popTrans = M₂.popTrans) {c₁ c₂ w} (h : Run0 M₁ c₁ w c₂) : Run0 M₂ c₁ w c₂ := by
  induction h with
  | refl c => exact Run0.refl c
  | stepEps hs _ ih =>
    cases hs with
    | stepEmpty htr => exact Run0.stepEps (Step0.stepEmpty (hpop ▸ htr)) ih
    | stepPop htr => exact Run0.stepEps (Step0.stepPop (hpop ▸ htr)) ih
  | stepChar hs _ ih =>
    cases hs with
    | stepEmpty htr => exact Run0.stepChar (Step0.stepEmpty (hpop ▸ htr)) ih
    | stepPop htr => exact Run0.stepChar (Step0.stepPop (hpop ▸ htr)) ih

private lemma kFlipPDA_run_lift_bound {Q Γ α : Type} {M₁ M₂ : KFlipPDA Q Γ α}
    (hpop : M₁.popTrans = M₂.popTrans) (hflip : M₁.flipTrans = M₂.flipTrans)
    (hle : M₁.flipBound ≤ M₂.flipBound) {c₁ c₂ w} (h : M₁.Run c₁ w c₂) : M₂.Run c₁ w c₂ := by
  induction h with
  | refl c => exact KFlipPDA.Run.refl c
  | stepEps hs _ ih =>
    cases hs with
    | stepEmpty htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty (hpop ▸ htr)) ih
    | stepPop htr => exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop (hpop ▸ htr)) ih
    | stepFlip hlt htr =>
      exact KFlipPDA.Run.stepEps
        (KFlipPDA.Step.stepFlip (lt_of_lt_of_le hlt hle) (hflip ▸ htr)) ih
  | stepChar hs _ ih =>
    cases hs with
    | stepEmpty htr => exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty (hpop ▸ htr)) ih
    | stepPop htr => exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop (hpop ▸ htr)) ih
    | stepFlip hlt htr =>
      exact KFlipPDA.Run.stepChar
        (KFlipPDA.Step.stepFlip (lt_of_lt_of_le hlt hle) (hflip ▸ htr)) ih

private lemma wordSubst_map_inl {Q Γ α : Type} (M : KFlipPDA Q Γ α) (w : List α) :
    wordSubst (preSubst M) (w.map Sum.inl) = {w} := by
  induction w with
  | nil => simp [wordSubst_nil]; rfl
  | cons a w ih =>
    rw [List.map_cons, wordSubst_cons, ih]
    change ({[a]} : Language α) * {w} = {a :: w}
    ext u
    simp only [Language.mem_mul]
    constructor
    · rintro ⟨x, rfl, y, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨[a], rfl, w, rfl, rfl⟩

private lemma preKFlip_run_done {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (D : KFlipPDA Q Γ α) (q_f : Q) (k : ℕ) {st f w q' st' f'}
    (hr : (preKFlipPDA D q_f k).Run (.done, st, f) w (q', st', f')) :
    w = [] ∧ q' = .done ∧ st' = st ∧ f' = f := by
  cases hr with
  | refl _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | stepEps hs _ => cases hs <;> simp [preKFlipPDA] at *
  | stepChar hs _ => cases hs <;> simp [preKFlipPDA] at *

private lemma preKFlip_drain_sound {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (D : KFlipPDA Q Γ α) (q_f : Q) (k : ℕ) {q_a cur : Q} {st : List Γ} {f : ℕ}
    {u : List (PreAlpha Q Γ α)} {st' : List Γ} {f' : ℕ}
    (hr : (preKFlipPDA D q_f k).Run (.drain q_a cur, st, f) u (.done, st', f')) :
    ∀ y ∈ wordSubst (preSubst D) u,
      ∃ w_d, parikh w_d = parikh y ∧ NonEmptyRun0 D (q_a, st.reverse) w_d (cur, []) := by
  generalize hc1 : (PreState.drain q_a cur, st, f) = c₁ at hr
  generalize hc2 : (PreState.done, st', f') = c₂ at hr
  induction hr generalizing q_a cur st f with
  | refl _ => subst hc1; cases hc2
  | stepEps hs hrest ih =>
    subst hc1
    cases hs with
    | stepEmpty htr =>
      simp only [preKFlipPDA] at htr
      split_ifs at htr with hcur
      · subst hcur
        simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
        rcases htr with ⟨rfl, rfl⟩
        obtain ⟨rfl, _, _, _⟩ := preKFlip_run_done D q_f k (hc2 ▸ hrest)
        intro y hy
        rw [wordSubst_nil, Language.mem_one] at hy; subst hy
        exact ⟨[], rfl, NonEmptyRun0.refl _⟩
      · simp at htr
    | stepPop htr => simp [preKFlipPDA] at htr
    | stepFlip _ htr => simp [preKFlipPDA] at htr
  | @stepChar _ _ _ c _ hs _ ih =>
    subst hc1
    cases hs with
    | stepEmpty htr => simp [preKFlipPDA] at htr
    | stepFlip _ htr => simp [preKFlipPDA] at htr
    | @stepPop _ q' _ γ rest push _ htr =>
      cases c with
      | inl _ => simp [preKFlipPDA] at htr
      | inr c' =>
        cases c' with
        | inr _ => simp [preKFlipPDA] at htr
        | inl x =>
          rcases x with ⟨γ', cur', cur_t⟩
          simp only [preKFlipPDA] at htr
          split_ifs at htr with hcond
          · rcases hcond with ⟨rfl, rfl⟩
            simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            intro y hy
            rw [wordSubst_cons, Language.mem_mul] at hy
            rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
            obtain ⟨w_rest, hpar_rest, hne_rest⟩ := ih rfl hc2 y₂ hy₂
            refine ⟨w_rest ++ y₁, ?_, ?_⟩
            · rw [parikh_append, parikh_append, hpar_rest, add_comm]
            · rw [List.reverse_cons]
              exact nonEmptyRun0_trans (nonEmptyRun0_append_stack hne_rest) hy₁
          · simp at htr

private lemma preKFlip_drain_comp {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (D : KFlipPDA Q Γ α) (q_f : Q) (k : ℕ) (st : List Γ) (q_a cur : Q) (w_d : List α) (f : ℕ)
    (hne : NonEmptyRun0 D (q_a, st.reverse) w_d (cur, [])) :
    ∃ u_d y_d, (preKFlipPDA D q_f k).Run (.drain q_a cur, st, f) u_d (.done, [], f) ∧
      y_d ∈ wordSubst (preSubst D) u_d ∧ parikh y_d = parikh w_d := by
  induction st generalizing cur w_d with
  | nil =>
    cases hne with
    | refl _ =>
      exact ⟨[], [],
        KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty (by simp [preKFlipPDA]))
          (KFlipPDA.Run.refl _),
        by rw [wordSubst_nil, Language.mem_one], rfl⟩
  | cons γ rest ihst =>
    rw [List.reverse_cons] at hne
    obtain ⟨q_b, w₁, w₂, rfl, hne1, hne2⟩ := nonEmptyRun0_split_prefix hne
    obtain ⟨u_rest, y_rest, hP_rest, hy_rest, hpar_rest⟩ := ihst q_b w₁ hne1
    have hstep : (preKFlipPDA D q_f k).Step (.drain q_a cur, γ :: rest, f)
        (some (Sum.inr (Sum.inl (γ, q_b, cur)))) (.drain q_a q_b, rest, f) := by
      have := KFlipPDA.Step.stepPop (M := preKFlipPDA D q_f k)
        (q := .drain q_a cur) (q' := .drain q_a q_b)
        (aOpt := some (Sum.inr (Sum.inl (γ, q_b, cur)))) (γ := γ) (rest := rest) (push := [])
        (f := f) (by simp [preKFlipPDA])
      simpa using this
    refine ⟨Sum.inr (Sum.inl (γ, q_b, cur)) :: u_rest, w₂ ++ y_rest,
      KFlipPDA.Run.stepChar hstep hP_rest, ?_, ?_⟩
    · rw [wordSubst_cons, Language.mem_mul]
      exact ⟨w₂, hne2, y_rest, hy_rest, rfl⟩
    · rw [parikh_append, parikh_append, hpar_rest, add_comm]

private lemma preKFlip_post_sound {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (D : KFlipPDA Q Γ α) (q_f : Q) (k : ℕ) {q_a : Q} {st : List Γ} {f : ℕ}
    {u : List (PreAlpha Q Γ α)} {st' : List Γ} {f' : ℕ}
    (hr : (preKFlipPDA D q_f k).Run (.postFlip q_a, st, f) u (.done, st', f'))
    {y : List α} (hy : y ∈ wordSubst (preSubst D) u) :
    ∃ w_p, parikh w_p = parikh y ∧ Run0 D (q_a, st.reverse) w_p (q_f, []) := by
  cases hr with
  | stepEps hs _ => cases hs <;> simp [preKFlipPDA] at *
  | @stepChar _ _ _ c u' hs hrest =>
    cases c with
    | inl _ => cases hs <;> simp [preKFlipPDA] at *
    | inr c' =>
      cases c' with
      | inl _ => cases hs <;> simp [preKFlipPDA] at *
      | inr qpair =>
        rcases qpair with ⟨q_m, q_end⟩
        rw [wordSubst_cons, Language.mem_mul] at hy
        rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
        cases hs with
        | stepFlip _ htr => simp [preKFlipPDA] at htr
        | stepEmpty htr =>
          simp only [preKFlipPDA] at htr
          split_ifs at htr with hqend
          · subst q_end
            simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            obtain ⟨w_d, hpar_d, hne_d⟩ := preKFlip_drain_sound D q_f k hrest y₂ hy₂
            refine ⟨w_d ++ y₁, ?_, run0_trans (nonEmptyRun0_to_run0 hne_d) hy₁⟩
            rw [parikh_append, parikh_append, hpar_d, add_comm]
          · simp at htr
        | stepPop htr =>
          simp only [preKFlipPDA] at htr
          split_ifs at htr with hqend
          · subst q_end
            simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
            rcases htr with ⟨rfl, rfl⟩
            obtain ⟨w_d, hpar_d, hne_d⟩ := preKFlip_drain_sound D q_f k hrest y₂ hy₂
            refine ⟨w_d ++ y₁, ?_, run0_trans (nonEmptyRun0_to_run0 hne_d) hy₁⟩
            rw [parikh_append, parikh_append, hpar_d, add_comm]
          · simp at htr

private lemma preKFlip_sim_sound {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (D : KFlipPDA Q Γ α) (q_f : Q) (k : ℕ) (hbound : D.flipBound = k + 1)
    {q : Q} {st : List Γ} {f : ℕ} {u : List (PreAlpha Q Γ α)} {st' : List Γ} {f' : ℕ}
    (hr : (preKFlipPDA D q_f k).Run (.sim q, st, f) u (.done, st', f')) (hfk : f ≤ k) :
    ∀ y ∈ wordSubst (preSubst D) u,
      ∃ w_s f_s, parikh w_s = parikh y ∧ D.Run (q, st, f) w_s (q_f, [], f_s) := by
  generalize hc1 : (PreState.sim q, st, f) = c₁ at hr
  generalize hc2 : (PreState.done, st', f') = c₂ at hr
  induction hr generalizing q st f with
  | refl _ => subst hc1; cases hc2
  | stepEps hs hrest ih =>
    subst hc1; intro y hy
    cases hs with
    | stepEmpty htr =>
      simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
      rcases htr with ⟨q'', push'', h0, hEq⟩ | ⟨q_a, h0, hEq⟩
      · injection hEq with hq' hpush; subst hq'; subst hpush
        obtain ⟨w_s, f_s, hpar, hD⟩ := ih hfk rfl hc2 y hy
        exact ⟨w_s, f_s, hpar, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty h0) hD⟩
      · injection hEq with hq' hpush; subst hq'; subst hpush
        obtain ⟨w_p, hpar, hpost⟩ := preKFlip_post_sound D q_f k (hc2 ▸ hrest) hy
        exact ⟨w_p, f + 1, hpar,
          KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip (by omega) h0)
            (run0_iff_kFlipRun_const.mp hpost)⟩
    | stepPop htr =>
      simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
      rcases htr with ⟨q'', push'', h0, hEq⟩ | ⟨q_a, h0, hEq⟩
      · injection hEq with hq' hpush; subst hq'; subst hpush
        obtain ⟨w_s, f_s, hpar, hD⟩ := ih hfk rfl hc2 y hy
        exact ⟨w_s, f_s, hpar, KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop h0) hD⟩
      · injection hEq with hq' hpush; subst hq'; subst hpush
        obtain ⟨w_p, hpar, hpost⟩ := preKFlip_post_sound D q_f k (hc2 ▸ hrest) hy
        exact ⟨w_p, f + 1, hpar,
          KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip (by omega) h0)
            (run0_iff_kFlipRun_const.mp hpost)⟩
    | stepFlip hlt htr =>
      simp only [preKFlipPDA, Finset.mem_image] at htr
      rcases htr with ⟨q'', h0, rfl⟩
      have hlt_k : f < k := hlt
      obtain ⟨w_s, f_s, hpar, hD⟩ := ih (Nat.succ_le_of_lt hlt_k) rfl hc2 y hy
      exact ⟨w_s, f_s, hpar,
        KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip (by omega) h0) hD⟩
  | @stepChar _ _ _ c u' hs hrest ih =>
    subst hc1; intro y hy
    cases c with
    | inr _ => cases hs <;> simp [preKFlipPDA] at *
    | inl a =>
      rw [wordSubst_cons, Language.mem_mul] at hy
      rcases hy with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      have hy1_eq : y₁ = [a] := hy₁
      subst hy1_eq
      cases hs with
      | stepEmpty htr =>
        simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩ | ⟨q_a, h0, hEq⟩
        · injection hEq with hq' hpush; subst hq'; subst hpush
          obtain ⟨w_s, f_s, hpar, hD⟩ := ih hfk rfl hc2 y₂ hy₂
          exact ⟨a :: w_s, f_s,
            by rw [List.singleton_append, parikh_cons a w_s, parikh_cons a y₂, hpar],
            KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty h0) hD⟩
        · injection hEq with hq' hpush; subst hq'; subst hpush
          obtain ⟨w_p, hpar, hpost⟩ := preKFlip_post_sound D q_f k (hc2 ▸ hrest) hy₂
          exact ⟨a :: w_p, f + 1,
            by rw [List.singleton_append, parikh_cons a w_p, parikh_cons a y₂, hpar],
            KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip (by omega) h0)
              (run0_iff_kFlipRun_const.mp hpost)⟩
      | stepPop htr =>
        simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists] at htr
        rcases htr with ⟨q'', push'', h0, hEq⟩ | ⟨q_a, h0, hEq⟩
        · injection hEq with hq' hpush; subst hq'; subst hpush
          obtain ⟨w_s, f_s, hpar, hD⟩ := ih hfk rfl hc2 y₂ hy₂
          exact ⟨a :: w_s, f_s,
            by rw [List.singleton_append, parikh_cons a w_s, parikh_cons a y₂, hpar],
            KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop h0) hD⟩
        · injection hEq with hq' hpush; subst hq'; subst hpush
          obtain ⟨w_p, hpar, hpost⟩ := preKFlip_post_sound D q_f k (hc2 ▸ hrest) hy₂
          exact ⟨a :: w_p, f + 1,
            by rw [List.singleton_append, parikh_cons a w_p, parikh_cons a y₂, hpar],
            KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip (by omega) h0)
              (run0_iff_kFlipRun_const.mp hpost)⟩
      | stepFlip hlt htr =>
        simp only [preKFlipPDA, Finset.mem_image] at htr
        rcases htr with ⟨q'', h0, rfl⟩
        have hlt_k : f < k := hlt
        obtain ⟨w_s, f_s, hpar, hD⟩ := ih (Nat.succ_le_of_lt hlt_k) rfl hc2 y₂ hy₂
        exact ⟨a :: w_s, f_s,
          by rw [List.singleton_append, parikh_cons a w_s, parikh_cons a y₂, hpar],
          KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip (by omega) h0) hD⟩

private lemma preKFlip_sim_comp {Q Γ α : Type} [DecidableEq Q] [DecidableEq Γ]
    (D : KFlipPDA Q Γ α) (q_f : Q) (k : ℕ)
    {q₁ st₁ f₁ q₂ st₂ f₂ w} (hr : D.Run (q₁, st₁, f₁) w (q₂, st₂, f₂)) (hf2 : f₂ ≤ k) :
    (preKFlipPDA D q_f k).Run (.sim q₁, st₁, f₁) (w.map Sum.inl) (.sim q₂, st₂, f₂) := by
  generalize hc1 : (q₁, st₁, f₁) = c₁ at hr
  generalize hc2 : (q₂, st₂, f₂) = c₂ at hr
  induction hr generalizing q₁ st₁ f₁ with
  | refl _ =>
    subst hc1; injection hc2 with hq h2; injection h2 with hs hf; subst hq; subst hs; subst hf
    exact KFlipPDA.Run.refl _
  | stepEps hs hrest ih =>
    subst hc1
    cases hs with
    | stepEmpty htr =>
      exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty
        (by simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists]
            exact Or.inl ⟨_, _, htr, rfl⟩)) (ih rfl hc2)
    | stepPop htr =>
      exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepPop
        (by simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists]
            exact Or.inl ⟨_, _, htr, rfl⟩)) (ih rfl hc2)
    | stepFlip _ htr =>
      have hmono := KFlipPDA.Run.flips_mono (hc2 ▸ hrest)
      exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepFlip (by change f₁ < k; omega)
        (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2)
  | stepChar hs hrest ih =>
    subst hc1
    cases hs with
    | stepEmpty htr =>
      exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty
        (by simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists]
            exact Or.inl ⟨_, _, htr, rfl⟩)) (ih rfl hc2)
    | stepPop htr =>
      exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepPop
        (by simp only [preKFlipPDA, Finset.mem_union, Finset.mem_image, Prod.exists]
            exact Or.inl ⟨_, _, htr, rfl⟩)) (ih rfl hc2)
    | stepFlip _ htr =>
      have hmono := KFlipPDA.Run.flips_mono (hc2 ▸ hrest)
      exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepFlip (by change f₁ < k; omega)
        (Finset.mem_image.mpr ⟨_, htr, rfl⟩)) (ih rfl hc2)

/-- Key inductive step: every `k`-flip PDA accepts a semilinear language. -/
private lemma isSemilinear_of_kFlipPDA_aux :
    ∀ k : ℕ, ∀ (Q Γ α : Type) [Finite Q] [Finite Γ] [Finite α] (M : KFlipPDA Q Γ α),
      M.flipBound = k → IsSemilinear M.lang := by
  intro k
  induction k with
  | zero =>
    intro Q Γ α _ _ _ M hk
    classical
    let D := drainKFlip M
    have hDeq : M.lang = empty0Lang D (some M.start) none := by
      rw [drainKFlip_lang_eq M]
      ext w
      simp only [empty0Lang]
      constructor
      · rintro ⟨f, hr⟩
        have hfb : f ≤ D.flipBound := KFlipPDA.Run.flips_le_bound hr (Nat.zero_le _)
        have hf0 : f = 0 := by have : D.flipBound = 0 := hk; omega
        subst hf0
        exact run0_iff_kFlipRun_const.mpr hr
      · intro hr
        exact ⟨0, run0_iff_kFlipRun_const.mp hr⟩
    rw [hDeq]
    exact isSemilinear_empty0Lang D (some M.start) none
  | succ k ih =>
    intro Q Γ α _ _ _ M hk
    classical
    let D := drainKFlip M
    have hDbound : D.flipBound = k + 1 := hk
    let D_le : KFlipPDA (Option Q) Γ α := { D with flipBound := k }
    let P := preKFlipPDA D none k
    have hpeq : LetterEquivalent M.lang (D_le.lang + langSubst (preSubst D) P.lang) := by
      rw [letterEquivalent_iff]
      ext v
      simp only [mem_parikhImage, Language.mem_add, mem_langSubst]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [drainKFlip_lang_eq M] at hw
        rcases hw with ⟨f, hrun⟩
        have hf_le : f ≤ k + 1 := by
          have := KFlipPDA.Run.flips_le_bound (M := D) hrun (Nat.zero_le _); omega
        by_cases hf0 : f = 0
        · subst hf0
          refine ⟨w, Or.inl ?_, rfl⟩
          rw [KFlipPDA.mem_lang]
          refine ⟨none, rfl, [], 0, ?_⟩
          have hr0 : Run0 D (some M.start, []) w (none, []) := run0_iff_kFlipRun_const.mpr hrun
          have hr0' : Run0 D_le (some M.start, []) w (none, []) :=
            run0_of_popTrans_eq (M₁ := D) (M₂ := D_le) rfl hr0
          exact (run0_iff_kFlipRun_const (M := D_le)).mp hr0'
        · have hpos : 0 < f := Nat.pos_of_ne_zero hf0
          obtain ⟨q_b, q_a, st_b, aOpt, w₁, w₂, hw_eq, hpre, _, hfl, hpost⟩ :=
            kFlipPDA_split_last_flip hrun hpos
          obtain ⟨q_m, w_ne, w_tail, rfl, hne_rev, hr_tail⟩ :=
            run0_split_prefix (s := st_b.reverse) (rest := []) (by simpa using hpost)
          obtain ⟨u_d, y_d, hP_drain, hy_d, hpar_d⟩ :=
            preKFlip_drain_comp D none k st_b q_a q_m w_ne (f - 1) hne_rev
          have hP_pre := preKFlip_sim_comp D none k hpre (by omega)
          let aList : List α := match aOpt with | none => [] | some a => [a]
          have hw_eq' : w = w₁ ++ aList ++ (w_ne ++ w_tail) := by cases aOpt <;> exact hw_eq
          have hP_vflip : P.Run (.sim q_b, st_b, f - 1) (aList.map Sum.inl)
              (.postFlip q_a, st_b, f - 1) := by
            cases aOpt with
            | none =>
              cases st_b with
              | nil =>
                exact KFlipPDA.Run.stepEps (KFlipPDA.Step.stepEmpty
                  (by simp only [P, preKFlipPDA, Finset.mem_union, Finset.mem_image]
                      exact Or.inr ⟨q_a, hfl, rfl⟩)) (KFlipPDA.Run.refl _)
              | cons γ rs =>
                have hst := KFlipPDA.Step.stepPop (M := P) (q := .sim q_b) (q' := .postFlip q_a)
                  (aOpt := none) (γ := γ) (rest := rs) (push := [γ]) (f := f - 1)
                  (by simp only [P, preKFlipPDA, Finset.mem_union, Finset.mem_image]
                      exact Or.inr ⟨q_a, hfl, rfl⟩)
                exact KFlipPDA.Run.stepEps (by simpa using hst) (KFlipPDA.Run.refl _)
            | some a =>
              cases st_b with
              | nil =>
                exact KFlipPDA.Run.stepChar (KFlipPDA.Step.stepEmpty
                  (by simp only [P, preKFlipPDA, Finset.mem_union, Finset.mem_image]
                      exact Or.inr ⟨q_a, hfl, rfl⟩)) (KFlipPDA.Run.refl _)
              | cons γ rs =>
                have hst := KFlipPDA.Step.stepPop (M := P) (q := .sim q_b) (q' := .postFlip q_a)
                  (aOpt := some (Sum.inl a)) (γ := γ) (rest := rs) (push := [γ]) (f := f - 1)
                  (by simp only [P, preKFlipPDA, Finset.mem_union, Finset.mem_image]
                      exact Or.inr ⟨q_a, hfl, rfl⟩)
                exact KFlipPDA.Run.stepChar (by simpa using hst) (KFlipPDA.Run.refl _)
          have hP_post : P.Step (.postFlip q_a, st_b, f - 1)
              (some (Sum.inr (Sum.inr (q_m, none)))) (.drain q_a q_m, st_b, f - 1) := by
            cases st_b with
            | nil => exact KFlipPDA.Step.stepEmpty (by simp [P, preKFlipPDA])
            | cons γ rs =>
              have := KFlipPDA.Step.stepPop (M := P) (q := .postFlip q_a) (q' := .drain q_a q_m)
                (aOpt := some (Sum.inr (Sum.inr (q_m, none)))) (γ := γ) (rest := rs) (push := [γ])
                (f := f - 1) (by simp [P, preKFlipPDA])
              simpa using this
          let u_full := w₁.map Sum.inl ++ aList.map Sum.inl ++
            (Sum.inr (Sum.inr (q_m, none)) :: u_d)
          have hP_full : P.Run (.sim (some M.start), [], 0) u_full (.done, [], f - 1) :=
            (hP_pre.trans hP_vflip).trans (KFlipPDA.Run.stepChar hP_post hP_drain)
          refine ⟨w₁ ++ aList ++ (w_tail ++ y_d), Or.inr ⟨u_full, ?_, ?_⟩, ?_⟩
          · exact KFlipPDA.mem_lang.mpr ⟨.done, rfl, [], f - 1, hP_full⟩
          · simp only [u_full, wordSubst_append, wordSubst_map_inl, wordSubst_cons]
            rw [Language.mem_mul]
            refine ⟨w₁ ++ aList, ?_, w_tail ++ y_d, ?_, rfl⟩
            · rw [Language.mem_mul]; exact ⟨w₁, rfl, aList, rfl, rfl⟩
            · rw [Language.mem_mul]; exact ⟨w_tail, hr_tail, y_d, hy_d, rfl⟩
          · rw [hw_eq', parikh_append, parikh_append, parikh_append, parikh_append, parikh_append,
              parikh_append, hpar_d]
            abel
      · rintro ⟨y, hy_le | ⟨u, hu, hy⟩, rfl⟩
        · rw [KFlipPDA.mem_lang] at hy_le
          rcases hy_le with ⟨q', hq', st', f', hrun⟩
          simp only [D_le, D, drainKFlip, Set.mem_singleton_iff] at hq'; subst hq'
          have hrun' : D_le.Run (some M.start, [], 0) y (none, st', f') := hrun
          have hDrun : D.Run (some M.start, [], 0) y (none, st', f') :=
            kFlipPDA_run_lift_bound (M₁ := D_le) (M₂ := D) rfl rfl (by simp [D_le, hDbound]) hrun'
          have hDempty : D.Run (some M.start, [], 0) y (none, [], f') := by
            simpa using hDrun.trans (drainKFlip_drain_stack M st' f')
          exact ⟨y, by rw [drainKFlip_lang_eq M]; exact ⟨f', hDempty⟩, rfl⟩
        · rw [KFlipPDA.mem_lang] at hu
          rcases hu with ⟨q', hq', st', f', hrun⟩
          simp only [P, preKFlipPDA, Set.mem_singleton_iff] at hq'; subst hq'
          obtain ⟨w_s, f_s, hpar, hDrun⟩ :=
            preKFlip_sim_sound D none k hDbound hrun (Nat.zero_le k) y hy
          exact ⟨w_s, by rw [drainKFlip_lang_eq M]; exact ⟨f_s, hDrun⟩, hpar⟩
    have hDle_semi : IsSemilinear D_le.lang := ih (Option Q) Γ α D_le rfl
    have hP_semi : IsSemilinear P.lang :=
      ih (PreState (Option Q)) Γ (PreAlpha (Option Q) Γ α) P rfl
    have hSubst_semi : IsSemilinear (langSubst (preSubst D) P.lang) := by
      refine isSemilinear_subst hP_semi fun c => ?_
      rcases c with a | ⟨γ, p₁, p₂⟩ | ⟨q_m, q_end⟩
      · exact isSemilinear_singleton [a]
      · exact isSemilinear_nonEmptyPop0Lang D γ p₁ p₂
      · exact isSemilinear_empty0Lang D q_m q_end
    exact (hDle_semi.add hSubst_semi).of_letterEquivalent hpeq

/-- Every language accepted by a one-way `k`-flip PDA is semilinear (Holzer–Kutrib 2003, cited in
`main.tex:460, 470`). -/
theorem isSemilinear_of_kFlipPDA {Q Γ α : Type} [Finite Q] [Finite Γ] [Finite α]
    (M : KFlipPDA Q Γ α) : IsSemilinear M.lang :=
  isSemilinear_of_kFlipPDA_aux M.flipBound Q Γ α M rfl

/-- `kFlipPDAFamily` is a semilinear family of languages (cited in `main.tex:460, 470`). -/
theorem isSemilinearFamily_kFlipPDAFamily : IsSemilinearFamily kFlipPDAFamily := by
  rw [isSemilinearFamily_iff]
  intro α _ L hL
  rcases mem_kFlipPDAFamily_iff.mp hL with ⟨Q, Γ, _, _, M, rfl⟩
  exact isSemilinear_of_kFlipPDA M

end Semilinearity

end Papers.arxiv_2212_01301
