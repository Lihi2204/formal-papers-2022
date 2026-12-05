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

public import Papers.arxiv_2212_01301.OrderedMPDA

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Perm.Basic

/-!
# Semilinearity of Ordered Multi-Pushdown Automata

This module completes the proof that every language accepted by a one-way ordered
`k`-multi-pushdown automaton is semilinear (`isSemilinearFamily_mpdaFamily`, Breveglieri et al.
1996, cited in Section 3, `main.tex:460, 467`), by induction on `k` via last-stack epoch
decomposition into a Parikh-equivalent context-free grammar.

## Main results

- `Papers.arxiv_2212_01301.isSemilinear_of_mpda`: every ordered MPDA language is semilinear.
- `Papers.arxiv_2212_01301.isSemilinearFamily_mpdaFamily`: `mpdaFamily` is a semilinear family.
-/

public section

namespace Papers.arxiv_2212_01301

open scoped Computability
open Cslib Cslib.Language Cslib.Automata

section Semilinearity

/-- Auxiliary alphabet `Δ = Γ × Q × Q` for the epoch `k`-MPDA. -/
private abbrev EpochSym (Q Γ α : Type) := α ⊕ (Γ × Q × Q)

private def listSuffixes {Γ : Type} [DecidableEq Γ] : List Γ → Finset (List Γ)
  | [] => {[]}
  | x :: xs => insert (x :: xs) (listSuffixes xs)

private lemma self_mem_listSuffixes {Γ : Type} [DecidableEq Γ] (l : List Γ) :
    l ∈ listSuffixes l := by
  cases l <;> simp [listSuffixes]

private lemma tail_mem_listSuffixes {Γ : Type} [DecidableEq Γ] :
    ∀ {l : List Γ} {δ : Γ} {rem : List Γ},
      δ :: rem ∈ listSuffixes l → rem ∈ listSuffixes l := by
  intro l
  induction l with
  | nil =>
    intro δ rem h
    simp [listSuffixes] at h
  | cons x xs ih =>
    intro δ rem h
    simp only [listSuffixes, Finset.mem_insert] at h ⊢
    rcases h with hEq | hmem
    · injection hEq with _ htl; subst rem
      exact Or.inr (self_mem_listSuffixes xs)
    · exact Or.inr (ih hmem)

private noncomputable def allLastPushes {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Γ] (M : OrderedMPDA Q Γ α (k + 1)) : Finset (List Γ) :=
  Finset.univ.biUnion fun (p : Q × Option α × Option (Fin (k + 1) × Γ)) =>
    (M.trans p.1 p.2.1 p.2.2).image fun tr => tr.2 (Fin.last k)

private noncomputable def allRevSufs {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Γ] (M : OrderedMPDA Q Γ α (k + 1)) : Finset (List Γ) :=
  (allLastPushes M).biUnion fun l => listSuffixes l.reverse

private lemma mem_allRevSufs_of_trans {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Γ] {M : OrderedMPDA Q Γ α (k + 1)} {q q' : Q} {aOpt : Option α}
    {top : Option (Fin (k + 1) × Γ)} {push : Fin (k + 1) → List Γ}
    (htr : (q', push) ∈ M.trans q aOpt top) :
    (push (Fin.last k)).reverse ∈ allRevSufs M := by
  simp only [allRevSufs, Finset.mem_biUnion]
  refine ⟨push (Fin.last k), ?_, self_mem_listSuffixes _⟩
  simp only [allLastPushes, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  exact ⟨(q, aOpt, top), (q', push), htr, rfl⟩

private lemma mem_allRevSufs_tail {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Γ] {M : OrderedMPDA Q Γ α (k + 1)} {δ : Γ} {rem : List Γ}
    (h : δ :: rem ∈ allRevSufs M) : rem ∈ allRevSufs M := by
  simp only [allRevSufs, Finset.mem_biUnion] at h ⊢
  rcases h with ⟨l, hl, hmem⟩
  exact ⟨l, hl, tail_mem_listSuffixes hmem⟩

/-- State space of the epoch `k`-MPDA simulating one initial `stepEmpty` or `stepPop (last, γ)`
plus all subsequent lower-only steps until `lower = empty`. -/
private inductive EpochState (Q Γ : Type) (S : Finset (List Γ)) : Type
  | init
  | active (q cur : Q)
  | emit (q : Q) (rem : { l : List Γ // l ∈ S }) (cur : Q)
  | done
  deriving DecidableEq

private instance instFiniteEpochState {Q Γ : Type} [Finite Q] (S : Finset (List Γ)) :
    Finite (EpochState Q Γ S) := by
  let f : EpochState Q Γ S → Unit ⊕ (Q × Q) ⊕ (Q × { l : List Γ // l ∈ S } × Q) ⊕ Unit
    | .init => Sum.inl ()
    | .active q cur => Sum.inr (Sum.inl (q, cur))
    | .emit q rem cur => Sum.inr (Sum.inr (Sum.inl (q, rem, cur)))
    | .done => Sum.inr (Sum.inr (Sum.inr ()))
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h <;> simp_all
  exact Finite.of_injective f hinj

/-- The epoch `k`-MPDA for an initial transition on `initTop` (`none` for `stepEmpty`, or
`some (Fin.last k, γ)` for `stepPop last`) from state `q₀` targeting drain-end state `r`. -/
private noncomputable def epochMPDA {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Q] [DecidableEq Γ]
    (M : OrderedMPDA Q Γ α (k + 1)) (initTop : Option (Fin (k + 1) × Γ)) (q₀ r : Q) :
    OrderedMPDA (EpochState Q Γ (allRevSufs M)) Γ (EpochSym Q Γ α) k where
  start := .init
  accept := {.done}
  trans st symOpt top :=
    match st with
    | .init =>
        match top, symOpt with
        | none, none =>
            (M.trans q₀ none initTop).attach.image fun tr =>
              (.emit tr.1.1 ⟨(tr.1.2 (Fin.last k)).reverse, mem_allRevSufs_of_trans tr.2⟩ r,
                fun i => tr.1.2 i.castSucc)
        | none, some (Sum.inl a) =>
            (M.trans q₀ (some a) initTop).attach.image fun tr =>
              (.emit tr.1.1 ⟨(tr.1.2 (Fin.last k)).reverse, mem_allRevSufs_of_trans tr.2⟩ r,
                fun i => tr.1.2 i.castSucc)
        | _, _ => ∅
    | .emit q rem cur =>
        match rem with
        | ⟨[], _⟩ =>
            match symOpt with
            | none => {(.active q cur, mpdaRepush top)}
            | some _ => ∅
        | ⟨δ :: tl, hmem⟩ =>
            match symOpt with
            | some (Sum.inr (δ', cur', cur'')) =>
                if δ' = δ ∧ cur'' = cur then
                  {(.emit q ⟨tl, mem_allRevSufs_tail hmem⟩ cur', mpdaRepush top)}
                else ∅
            | _ => ∅
    | .active q cur =>
        match top, symOpt with
        | none, none => if q = cur then {(.done, fun _ => [])} else ∅
        | some (j, γ), none =>
            (M.trans q none (some (j.castSucc, γ))).attach.image fun tr =>
              (.emit tr.1.1 ⟨(tr.1.2 (Fin.last k)).reverse, mem_allRevSufs_of_trans tr.2⟩ cur,
                fun i => tr.1.2 i.castSucc)
        | some (j, γ), some (Sum.inl a) =>
            (M.trans q (some a) (some (j.castSucc, γ))).attach.image fun tr =>
              (.emit tr.1.1 ⟨(tr.1.2 (Fin.last k)).reverse, mem_allRevSufs_of_trans tr.2⟩ cur,
                fun i => tr.1.2 i.castSucc)
        | _, _ => ∅
    | .done => ∅

private def symAlpha {Q Γ α : Type} (z : List (EpochSym Q Γ α)) : List α :=
  z.filterMap fun x => match x with | Sum.inl a => some a | Sum.inr _ => none

private def symDelta {Q Γ α : Type} (z : List (EpochSym Q Γ α)) : List (Γ × Q × Q) :=
  z.filterMap fun x => match x with | Sum.inl _ => none | Sum.inr d => some d

private lemma symAlpha_append {Q Γ α : Type} (z₁ z₂ : List (EpochSym Q Γ α)) :
    symAlpha (z₁ ++ z₂) = symAlpha z₁ ++ symAlpha z₂ := by
  simp [symAlpha, List.filterMap_append]

private lemma symDelta_append {Q Γ α : Type} (z₁ z₂ : List (EpochSym Q Γ α)) :
    symDelta (z₁ ++ z₂) = symDelta z₁ ++ symDelta z₂ := by
  simp [symDelta, List.filterMap_append]

private lemma epochMPDA_step_repush {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Q] [DecidableEq Γ]
    {M : OrderedMPDA Q Γ α (k + 1)} {initTop q₀ r}
    {s₁ s₂ : EpochState Q Γ (allRevSufs M)} {symOpt : Option (EpochSym Q Γ α)}
    {lo : Fin k → List Γ}
    (h : ∀ top, (s₂, mpdaRepush top) ∈ (epochMPDA M initTop q₀ r).trans s₁ symOpt top) :
    (epochMPDA M initTop q₀ r).Step (s₁, lo) symOpt (s₂, lo) := by
  rcases mpda_exists_top lo with hall | ⟨j, γ, rest, hlt, htop⟩
  · have hlo : lo = fun _ => [] := funext hall
    subst hlo
    have h0 := h none
    rw [mpdaRepush_none] at h0
    exact OrderedMPDA.Step.stepEmpty h0
  · have hst := OrderedMPDA.Step.stepPop hlt htop (h (some (j, γ)))
    rwa [mpda_step_repush_eq htop] at hst

/-- Emit-phase characterization for `epochMPDA`: running from `emit q ⟨rem, _⟩ cur` to `active`
leaves `lo` untouched and emits a reverse `StateChain` for `rem.reverse`. -/
private lemma epochMPDA_emit_complete {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Q] [DecidableEq Γ]
    {M : OrderedMPDA Q Γ α (k + 1)} {initTop q₀ r} (q : Q) (lo : Fin k → List Γ) :
    ∀ (rem : List Γ) (hmem : rem ∈ allRevSufs M) (cur₁ cur₂ : Q) (ms : List (Γ × Q × Q)),
      StateChain rem.reverse cur₁ cur₂ ms →
      (epochMPDA M initTop q₀ r).Reach (.emit q ⟨rem, hmem⟩ cur₂, lo)
        (ms.reverse.map Sum.inr) (.active q cur₁, lo) := by
  intro rem
  induction rem with
  | nil =>
    intro hmem cur₁ cur₂ ms hch
    cases hch with
    | nil =>
      refine OrderedMPDA.Reach.stepEps (epochMPDA_step_repush fun top => ?_)
        (OrderedMPDA.Reach.refl _)
      simp [epochMPDA]
  | cons δ tl ih =>
    intro hmem cur₁ cur₂ ms hch
    rw [List.reverse_cons] at hch
    -- Split `StateChain (tl.reverse ++ [δ]) cur₁ cur₂ ms` at the last element `δ`.
    have hsplit : ∀ (u : List Γ) (a c : Q) (l : List (Γ × Q × Q)),
        StateChain (u ++ [δ]) a c l →
        ∃ (b : Q) (l₁ : List (Γ × Q × Q)), l = l₁ ++ [(δ, b, c)] ∧ StateChain u a b l₁ := by
      intro u
      induction u with
      | nil =>
        intro a c l h
        cases h with
        | cons h' =>
          cases h' with
          | nil => exact ⟨a, [], rfl, StateChain.nil a⟩
      | cons x u' ihu =>
        intro a c l h
        cases h with
        | @cons _ _ _ q₂ _ ms' h' =>
          obtain ⟨b, l₁, rfl, h1⟩ := ihu _ _ _ h'
          exact ⟨b, (x, a, q₂) :: l₁, rfl, StateChain.cons h1⟩
    obtain ⟨mid, ms₁, rfl, hch₁⟩ := hsplit tl.reverse cur₁ cur₂ ms hch
    have hstep : (epochMPDA M initTop q₀ r).Step (.emit q ⟨δ :: tl, hmem⟩ cur₂, lo)
        (some (Sum.inr (δ, mid, cur₂)))
        (.emit q ⟨tl, mem_allRevSufs_tail hmem⟩ mid, lo) :=
      epochMPDA_step_repush fun top => by simp [epochMPDA]
    have hrest := ih (mem_allRevSufs_tail hmem) cur₁ mid ms₁ hch₁
    simpa [List.reverse_append] using OrderedMPDA.Reach.stepChar hstep hrest

/-- Soundness of `epochMPDA` from `.active` and `.emit` states down to `.done`. -/
private lemma epochMPDA_sound_aux {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Q] [DecidableEq Γ]
    {M : OrderedMPDA Q Γ α (k + 1)} {initTop q₀ r} :
    ∀ {c₁ c₂ z}, (epochMPDA M initTop q₀ r).Reach c₁ z c₂ → c₂.1 = .done →
      (∀ q cur lo, c₁ = (.active q cur, lo) →
        ∃ (n : ℕ) (q_end : Q) (v : List Γ) (ms : List (Γ × Q × Q)),
          LowerRun M n (q, lo) (symAlpha z) (q_end, v) ∧
          StateChain v q_end cur ms ∧
          ms.Perm (symDelta z)) ∧
      (∀ q rem cur lo, c₁ = (.emit q rem cur, lo) →
        ∃ (n : ℕ) (q_end : Q) (v : List Γ) (ms : List (Γ × Q × Q)),
          LowerRun M n (q, lo) (symAlpha z) (q_end, v) ∧
          StateChain (v ++ rem.1.reverse) q_end cur ms ∧
          ms.Perm (symDelta z)) := by
  intro c₁ c₂ z hr
  induction hr with
  | refl c =>
    intro hdone
    refine ⟨(fun q cur lo h => by rw [h] at hdone; cases hdone),
      (fun q rem cur lo h => by rw [h] at hdone; cases hdone)⟩
  | @stepEps c₁ c₂ c₃ z hs hrest ih =>
    intro hdone
    obtain ⟨ihA, ihE⟩ := ih hdone
    constructor
    · intro q cur lo hc1
      subst hc1
      cases hs with
      | @stepEmpty _ s' _ push htr =>
        simp only [epochMPDA] at htr
        split_ifs at htr with hqcur
        · subst hqcur
          simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          -- From `.done`, no steps exist, so `z = []`.
          have hz : z = [] := by
            cases hrest with
            | refl => rfl
            | stepEps hs' _ => cases hs' <;> simp [epochMPDA] at *
            | stepChar hs' _ => cases hs' <;> simp [epochMPDA] at *
          subst hz
          exact ⟨0, q, [], [], LowerRun.refl q, StateChain.nil q, List.Perm.refl _⟩
        · simp at htr
      | @stepPop _ s' _ j γ rest _ push hlt htop htr =>
        simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Prod.exists] at htr
        rcases htr with ⟨q', pM, hpM, hEq⟩
        injection hEq with hs' hpush; subst hs'; subst hpush
        obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ := ihE q' _ cur _ rfl
        have hlo' : LowerRun M (n + 1) (q, lo) (symAlpha z) (q_end, v ++ pM (Fin.last k)) :=
          LowerRun.stepEps hlt htop hpM hlo
        rw [List.reverse_reverse] at hch
        exact ⟨n + 1, q_end, v ++ pM (Fin.last k), ms, hlo', hch, hperm⟩
    · intro q rem cur lo hc1
      subst hc1
      rcases rem with ⟨remList, hmem⟩
      cases remList with
      | nil =>
        cases hs with
        | stepEmpty htr =>
          simp only [epochMPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ := ihA q cur _ rfl
          rw [mpdaRepush_none] at hlo
          exact ⟨n, q_end, v, ms, hlo, by simpa using hch, hperm⟩
        | stepPop hlt htop htr =>
          simp only [epochMPDA, Finset.mem_singleton, Prod.mk.injEq] at htr
          rcases htr with ⟨rfl, rfl⟩
          rw [mpda_step_repush_eq htop] at ihA
          obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ := ihA q cur lo rfl
          exact ⟨n, q_end, v, ms, hlo, by simpa using hch, hperm⟩
      | cons δ tl =>
        cases hs <;> simp [epochMPDA] at *
  | @stepChar c₁ c₂ c₃ sym z hs hrest ih =>
    intro hdone
    obtain ⟨ihA, ihE⟩ := ih hdone
    constructor
    · intro q cur lo hc1
      subst hc1
      cases sym with
      | inr d => cases hs <;> simp [epochMPDA] at *
      | inl a =>
        cases hs with
        | stepEmpty htr => simp [epochMPDA] at htr
        | @stepPop _ s' _ j γ rest _ push hlt htop htr =>
          simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
            Prod.exists] at htr
          rcases htr with ⟨q', pM, hpM, hEq⟩
          injection hEq with hs' hpush; subst hs'; subst hpush
          obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ := ihE q' _ cur _ rfl
          have hlo' : LowerRun M (n + 1) (q, lo) (a :: symAlpha z) (q_end, v ++ pM (Fin.last k)) :=
            LowerRun.stepChar hlt htop hpM hlo
          rw [List.reverse_reverse] at hch
          exact ⟨n + 1, q_end, v ++ pM (Fin.last k), ms, hlo', hch, hperm⟩
    · intro q rem cur lo hc1
      subst hc1
      rcases rem with ⟨remList, hmem⟩
      cases remList with
      | nil => cases hs <;> simp [epochMPDA] at *
      | cons δ tl =>
        cases sym with
        | inl a => cases hs <;> simp [epochMPDA] at *
        | inr d =>
          rcases d with ⟨δ', cur', cur''⟩
          cases hs with
          | stepEmpty htr =>
            simp only [epochMPDA] at htr
            split_ifs at htr with heq
            · rcases heq with ⟨rfl, rfl⟩
              simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
              rcases htr with ⟨rfl, rfl⟩
              obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ := ihE q _ cur' _ rfl
              rw [mpdaRepush_none] at hlo
              have hch' : StateChain ((v ++ tl.reverse) ++ [δ']) q_end cur''
                  (ms ++ [(δ', cur', cur'')]) :=
                stateChain_append hch (StateChain.cons (StateChain.nil cur''))
              refine ⟨n, q_end, v, ms ++ [(δ', cur', cur'')], hlo, ?_, ?_⟩
              · simpa [List.reverse_cons, List.append_assoc] using hch'
              · exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hperm)
            · simp at htr
          | stepPop hlt htop htr =>
            simp only [epochMPDA] at htr
            split_ifs at htr with heq
            · rcases heq with ⟨rfl, rfl⟩
              simp only [Finset.mem_singleton, Prod.mk.injEq] at htr
              rcases htr with ⟨rfl, rfl⟩
              rw [mpda_step_repush_eq htop] at ihE
              obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ := ihE q _ cur' lo rfl
              have hch' : StateChain ((v ++ tl.reverse) ++ [δ']) q_end cur''
                  (ms ++ [(δ', cur', cur'')]) :=
                stateChain_append hch (StateChain.cons (StateChain.nil cur''))
              refine ⟨n, q_end, v, ms ++ [(δ', cur', cur'')], hlo, ?_, ?_⟩
              · simpa [List.reverse_cons, List.append_assoc] using hch'
              · exact (List.perm_append_singleton _ _).trans (List.Perm.cons _ hperm)
            · simp at htr

private lemma stateChain_split {Q Γ : Type} :
    ∀ {u₁ u₂ : List Γ} {a c : Q} {l : List (Γ × Q × Q)},
      StateChain (u₁ ++ u₂) a c l →
      ∃ (b : Q) (l₁ l₂ : List (Γ × Q × Q)),
        l = l₁ ++ l₂ ∧ StateChain u₁ a b l₁ ∧ StateChain u₂ b c l₂ := by
  intro u₁
  induction u₁ with
  | nil => intro u₂ a c l h; exact ⟨a, [], l, rfl, StateChain.nil a, h⟩
  | cons x u₁' ihu =>
    intro u₂ a c l h
    cases h with
    | @cons _ _ _ q₂ _ ms' h' =>
      obtain ⟨b, l₁, l₂, rfl, h1, h2⟩ := ihu h'
      exact ⟨b, (x, a, q₂) :: l₁, l₂, rfl, StateChain.cons h1, h2⟩

/-- Completeness of `epochMPDA` from `.active` down to `.done`. -/
private lemma epochMPDA_complete_active {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Q] [DecidableEq Γ]
    {M : OrderedMPDA Q Γ α (k + 1)} {initTop q₀ r} :
    ∀ {n q lo w q_end v}, LowerRun M n (q, lo) w (q_end, v) →
      ∀ {cur : Q} {ms : List (Γ × Q × Q)},
      StateChain v q_end cur ms →
      ∃ z : List (EpochSym Q Γ α),
        (epochMPDA M initTop q₀ r).Reach (.active q cur, lo) z (.done, fun _ => []) ∧
        symAlpha z = w ∧ ms.Perm (symDelta z) := by
  intro n q lo w q_end v hlo
  generalize hc1 : (q, lo) = c₁ at hlo
  generalize hc2 : (q_end, v) = c₂ at hlo
  induction hlo generalizing q lo q_end v with
  | refl q' =>
    injection hc1 with hq hlo'; subst hq; subst hlo'
    injection hc2 with hqe hv; subst hqe; subst hv
    intro cur ms hch
    cases hch with
    | nil =>
      refine ⟨[], OrderedMPDA.Reach.stepEps
        (OrderedMPDA.Step.stepEmpty (by simp [epochMPDA])) (OrderedMPDA.Reach.refl _),
        rfl, List.Perm.refl _⟩
  | @stepEps n q₁ lo₁ q' j γ rest push q_e w v' hlt htop htr _ ih =>
    injection hc1 with hq hlo'; subst q; subst lo
    injection hc2 with hqe hv; subst q_end; subst v
    intro cur ms hch
    obtain ⟨mid, ms₁, ms₂, rfl, hch₁, hch₂⟩ := stateChain_split hch
    obtain ⟨z_rest, hreach_rest, hα_rest, hδ_rest⟩ := ih rfl rfl hch₁
    have hst : (epochMPDA M initTop q₀ r).Step (.active q₁ cur, lo₁) none
        (.emit q' ⟨(push (Fin.last k)).reverse, mem_allRevSufs_of_trans htr⟩ cur,
          fun i => push i.castSucc ++ if i = j then rest else lo₁ i) :=
      OrderedMPDA.Step.stepPop hlt htop (by
        simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Prod.exists]
        exact ⟨q', push, htr, rfl⟩)
    have hemit := epochMPDA_emit_complete (M := M) (initTop := initTop) (q₀ := q₀) (r := r)
      q' (fun i => push i.castSucc ++ if i = j then rest else lo₁ i)
      (push (Fin.last k)).reverse (mem_allRevSufs_of_trans htr) mid cur ms₂
      (by simpa using hch₂)
    refine ⟨ms₂.reverse.map Sum.inr ++ z_rest,
      OrderedMPDA.Reach.stepEps hst (hemit.trans hreach_rest), ?_, ?_⟩
    · rw [symAlpha_append, hα_rest]
      have : symAlpha (Q := Q) (Γ := Γ) (α := α) (ms₂.reverse.map Sum.inr) = [] := by
        simp [symAlpha]
      rw [this, List.nil_append]
    · rw [symDelta_append]
      have hdm : symDelta (Q := Q) (Γ := Γ) (α := α) (ms₂.reverse.map Sum.inr) = ms₂.reverse := by
        simp [symDelta]
      rw [hdm]
      exact (List.perm_append_comm).trans
        (List.Perm.append (List.reverse_perm ms₂).symm hδ_rest)
  | @stepChar n q₁ lo₁ q' j γ rest push q_e a w v' hlt htop htr _ ih =>
    injection hc1 with hq hlo'; subst q; subst lo
    injection hc2 with hqe hv; subst q_end; subst v
    intro cur ms hch
    obtain ⟨mid, ms₁, ms₂, rfl, hch₁, hch₂⟩ := stateChain_split hch
    obtain ⟨z_rest, hreach_rest, hα_rest, hδ_rest⟩ := ih rfl rfl hch₁
    have hst : (epochMPDA M initTop q₀ r).Step (.active q₁ cur, lo₁) (some (Sum.inl a))
        (.emit q' ⟨(push (Fin.last k)).reverse, mem_allRevSufs_of_trans htr⟩ cur,
          fun i => push i.castSucc ++ if i = j then rest else lo₁ i) :=
      OrderedMPDA.Step.stepPop hlt htop (by
        simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Prod.exists]
        exact ⟨q', push, htr, rfl⟩)
    have hemit := epochMPDA_emit_complete (M := M) (initTop := initTop) (q₀ := q₀) (r := r)
      q' (fun i => push i.castSucc ++ if i = j then rest else lo₁ i)
      (push (Fin.last k)).reverse (mem_allRevSufs_of_trans htr) mid cur ms₂
      (by simpa using hch₂)
    refine ⟨Sum.inl a :: (ms₂.reverse.map Sum.inr ++ z_rest),
      OrderedMPDA.Reach.stepChar hst (hemit.trans hreach_rest), ?_, ?_⟩
    · have h1 : symAlpha (Sum.inl a :: (ms₂.reverse.map Sum.inr ++ z_rest)) =
          a :: symAlpha z_rest := by
        simp [symAlpha, List.filterMap_append]
      rw [h1, hα_rest]
    · have h1 : symDelta (Sum.inl a :: (ms₂.reverse.map Sum.inr ++ z_rest)) =
          ms₂.reverse ++ symDelta z_rest := by
        simp [symDelta, List.filterMap_append]
      rw [h1]
      exact (List.perm_append_comm).trans
        (List.Perm.append (List.reverse_perm ms₂).symm hδ_rest)

/-- Soundness of `(epochMPDA M initTop q₀ r).lang`. -/
private lemma epochMPDA_lang_sound {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Q] [DecidableEq Γ]
    {M : OrderedMPDA Q Γ α (k + 1)} {initTop q₀ r} {z : List (EpochSym Q Γ α)}
    (hz : z ∈ (epochMPDA M initTop q₀ r).lang) :
    ∃ (aOpt : Option α) (q' : Q) (push : Fin (k + 1) → List Γ)
      (n : ℕ) (q_end : Q) (v : List Γ) (w_lo : List α) (ms : List (Γ × Q × Q)),
      (q', push) ∈ M.trans q₀ aOpt initTop ∧
      LowerRun M n (q', fun i => push i.castSucc) w_lo (q_end, v) ∧
      StateChain (v ++ push (Fin.last k)) q_end r ms ∧
      symAlpha z = (match aOpt with | none => w_lo | some a => a :: w_lo) ∧
      ms.Perm (symDelta z) := by
  obtain ⟨s_f, hs_f, lo_f, hr⟩ := OrderedMPDA.mem_lang.mp hz
  have hdone : s_f = .done := Set.mem_singleton_iff.mp hs_f
  subst hdone
  cases hr with
  | @stepEps _ c₂ _ _ hs hrest =>
    cases hs with
    | @stepEmpty _ s' _ push' htr =>
      simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
        Prod.exists] at htr
      rcases htr with ⟨q', pM, hpM, hEq⟩
      injection hEq with hs' hpush'; subst hs'; subst hpush'
      obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ :=
        (epochMPDA_sound_aux hrest rfl).2 q' _ r _ rfl
      rw [List.reverse_reverse] at hch
      exact ⟨none, q', pM, n, q_end, v, symAlpha z, ms, hpM, hlo, hch, rfl, hperm⟩
    | stepPop _ _ htr => simp [epochMPDA] at htr
  | @stepChar _ c₂ _ sym z' hs hrest =>
    cases sym with
    | inr d => cases hs <;> simp [epochMPDA] at *
    | inl a =>
      cases hs with
      | @stepEmpty _ s' _ push' htr =>
        simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Prod.exists] at htr
        rcases htr with ⟨q', pM, hpM, hEq⟩
        injection hEq with hs' hpush'; subst hs'; subst hpush'
        obtain ⟨n, q_end, v, ms, hlo, hch, hperm⟩ :=
          (epochMPDA_sound_aux hrest rfl).2 q' _ r _ rfl
        rw [List.reverse_reverse] at hch
        exact ⟨some a, q', pM, n, q_end, v, symAlpha z', ms, hpM, hlo, hch, rfl, hperm⟩
      | stepPop _ _ htr => simp [epochMPDA] at htr

/-- Completeness of `(epochMPDA M initTop q₀ r).lang`. -/
private lemma epochMPDA_lang_complete {Q Γ α : Type} {k : ℕ} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq Q] [DecidableEq Γ]
    {M : OrderedMPDA Q Γ α (k + 1)} {initTop q₀ r}
    {aOpt : Option α} {q' : Q} {push : Fin (k + 1) → List Γ}
    {n : ℕ} {q_end : Q} {v : List Γ} {w_lo : List α} {ms : List (Γ × Q × Q)}
    (hpM : (q', push) ∈ M.trans q₀ aOpt initTop)
    (hlo : LowerRun M n (q', fun i => push i.castSucc) w_lo (q_end, v))
    (hch : StateChain (v ++ push (Fin.last k)) q_end r ms) :
    ∃ z : List (EpochSym Q Γ α),
      z ∈ (epochMPDA M initTop q₀ r).lang ∧
      symAlpha z = (match aOpt with | none => w_lo | some a => a :: w_lo) ∧
      ms.Perm (symDelta z) := by
  obtain ⟨mid, ms₁, ms₂, rfl, hch₁, hch₂⟩ := stateChain_split hch
  obtain ⟨z_rest, hreach_rest, hα_rest, hδ_rest⟩ :=
    epochMPDA_complete_active (M := M) (initTop := initTop) (q₀ := q₀) (r := r) hlo hch₁
  have hemit := epochMPDA_emit_complete (M := M) (initTop := initTop) (q₀ := q₀) (r := r)
    q' (fun i => push i.castSucc)
    (push (Fin.last k)).reverse (mem_allRevSufs_of_trans hpM) mid r ms₂ (by simpa using hch₂)
  cases aOpt with
  | none =>
    have hst : (epochMPDA M initTop q₀ r).Step (.init, fun _ => []) none
        (.emit q' ⟨(push (Fin.last k)).reverse, mem_allRevSufs_of_trans hpM⟩ r,
          fun i => push i.castSucc) :=
      OrderedMPDA.Step.stepEmpty (by
        simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Prod.exists]
        exact ⟨q', push, hpM, rfl⟩)
    refine ⟨ms₂.reverse.map Sum.inr ++ z_rest,
      OrderedMPDA.mem_lang.mpr ⟨.done, Set.mem_singleton _, fun _ => [],
        OrderedMPDA.Reach.stepEps hst (hemit.trans hreach_rest)⟩, ?_, ?_⟩
    · rw [symAlpha_append, hα_rest]
      have : symAlpha (Q := Q) (Γ := Γ) (α := α) (ms₂.reverse.map Sum.inr) = [] := by
        simp [symAlpha]
      rw [this, List.nil_append]
    · rw [symDelta_append]
      have hdm : symDelta (Q := Q) (Γ := Γ) (α := α) (ms₂.reverse.map Sum.inr) = ms₂.reverse := by
        simp [symDelta]
      rw [hdm]
      exact (List.perm_append_comm).trans
        (List.Perm.append (List.reverse_perm ms₂).symm hδ_rest)
  | some a =>
    have hst : (epochMPDA M initTop q₀ r).Step (.init, fun _ => []) (some (Sum.inl a))
        (.emit q' ⟨(push (Fin.last k)).reverse, mem_allRevSufs_of_trans hpM⟩ r,
          fun i => push i.castSucc) :=
      OrderedMPDA.Step.stepEmpty (by
        simp only [epochMPDA, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Prod.exists]
        exact ⟨q', push, hpM, rfl⟩)
    refine ⟨Sum.inl a :: (ms₂.reverse.map Sum.inr ++ z_rest),
      OrderedMPDA.mem_lang.mpr ⟨.done, Set.mem_singleton _, fun _ => [],
        OrderedMPDA.Reach.stepChar hst (hemit.trans hreach_rest)⟩, ?_, ?_⟩
    · have : symAlpha (Sum.inl a :: (ms₂.reverse.map Sum.inr ++ z_rest)) =
          a :: symAlpha z_rest := by
        simp [symAlpha, List.filterMap_append]
      rw [this, hα_rest]
    · have : symDelta (Sum.inl a :: (ms₂.reverse.map Sum.inr ++ z_rest)) =
          ms₂.reverse ++ symDelta z_rest := by
        simp [symDelta, List.filterMap_append]
      rw [this]
      exact (List.perm_append_comm).trans
        (List.Perm.append (List.reverse_perm ms₂).symm hδ_rest)

/-! #### Parikh/Perm Helpers and Combined Context-Free Grammar for `k + 1` -/

private lemma perm_of_parikh_eq {α : Type} {u v : List α} (h : parikh u = parikh v) :
    u.Perm v := by
  classical
  exact List.perm_iff_count.mpr fun a => by
    rw [← parikh_count, ← parikh_count, h]

private lemma parikh_eq_of_perm {α : Type} {u v : List α} (h : u.Perm v) :
    parikh u = parikh v := by
  classical
  funext a
  rw [parikh_count, parikh_count]
  exact h.count_eq a

private lemma exists_forall2_of_perm {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α}
    {ws : List β} (hp : l₁.Perm l₂) (hf : List.Forall₂ R l₁ ws) :
    ∃ ws' : List β, ws.Perm ws' ∧ List.Forall₂ R l₂ ws' := by
  induction hp generalizing ws with
  | nil => cases hf; exact ⟨[], List.Perm.refl _, List.Forall₂.nil⟩
  | cons x _ ih =>
    cases hf with
    | cons hr hrest =>
      obtain ⟨ws', hp', hf'⟩ := ih hrest
      exact ⟨_ :: ws', hp'.cons _, List.Forall₂.cons hr hf'⟩
  | swap x y l =>
    cases hf with
    | cons hr₁ hrest =>
      cases hrest with
      | cons hr₂ hrest₂ =>
        exact ⟨_ :: _ :: _, List.Perm.swap _ _ _,
          List.Forall₂.cons hr₂ (List.Forall₂.cons hr₁ hrest₂)⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨ws₁, hp₁, hf₁⟩ := ih₁ hf
    obtain ⟨ws₂, hp₂, hf₂⟩ := ih₂ hf₁
    exact ⟨ws₂, hp₁.trans hp₂, hf₂⟩

private lemma parikh_flatten_of_perm {α : Type} {ws₁ ws₂ : List (List α)} (hp : ws₁.Perm ws₂) :
    parikh ws₁.flatten = parikh ws₂.flatten := by
  induction hp with
  | nil => rfl
  | cons w _ ih => simp [List.flatten_cons, parikh_append, ih]
  | swap w₁ w₂ l =>
    simp only [List.flatten_cons, parikh_append]
    abel
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Nonterminal type for the combined Parikh-equivalent CFG of an `(k + 1)`-MPDA given DFAs for
all epoch `k`-MPDAs. -/
private inductive CombNT (Q Γ : Type)
    (SEmp : Q → Q → Type) (SPop : Γ → Q → Q → Type) : Type
  | emp (q s : Q)
  | pop (γ : Γ) (q s : Q)
  | dfaEmp (q r : Q) (st : SEmp q r)
  | dfaPop (γ : Γ) (q r : Q) (st : SPop γ q r)

private instance instFiniteCombNT {Q Γ : Type} {SEmp : Q → Q → Type} {SPop : Γ → Q → Q → Type}
    [Finite Q] [Finite Γ] [∀ q r, Finite (SEmp q r)] [∀ γ q r, Finite (SPop γ q r)] :
    Finite (CombNT Q Γ SEmp SPop) := by
  let f : CombNT Q Γ SEmp SPop →
      (Q × Q) ⊕ (Γ × Q × Q) ⊕ (Σ p : Q × Q, SEmp p.1 p.2) ⊕ (Σ p : Γ × Q × Q, SPop p.1 p.2.1 p.2.2)
    | .emp q s => Sum.inl (q, s)
    | .pop γ q s => Sum.inr (Sum.inl (γ, q, s))
    | .dfaEmp q r st => Sum.inr (Sum.inr (Sum.inl ⟨(q, r), st⟩))
    | .dfaPop γ q r st => Sum.inr (Sum.inr (Sum.inr ⟨(γ, q, r), st⟩))
  have hinj : Function.Injective f := by
    intro x y h
    cases x <;> cases y <;> simp [f] at h <;> simp_all
  exact Finite.of_injective f hinj

/-- Combined CFG over `α` translating all DFA transitions over `α ⊕ (Γ × Q × Q)` into CFG rules. -/
private noncomputable def combCFG {Q Γ α : Type} [Fintype Q] [Fintype Γ] [Fintype α]
    [DecidableEq α]
    {SEmp : Q → Q → Type} {SPop : Γ → Q → Q → Type}
    [∀ q r, Fintype (SEmp q r)] [∀ γ q r, Fintype (SPop γ q r)]
    [DecidableEq (CombNT Q Γ SEmp SPop)]
    (DEmp : ∀ q r, DA.FinAcc (SEmp q r) (EpochSym Q Γ α))
    (DPop : ∀ γ q r, DA.FinAcc (SPop γ q r) (EpochSym Q Γ α))
    (q₀ q_f : Q) : ContextFreeGrammar α where
  NT := CombNT Q Γ SEmp SPop
  initial := .emp q₀ q_f
  rules :=
    let rEmpNil : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      Finset.univ.image fun q : Q => ⟨.emp q q, []⟩
    let rEmpStep : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset (Q × Q × Q)).image fun p =>
        ⟨.emp p.1 p.2.2,
          [Symbol.nonterminal (.dfaEmp p.1 p.2.1 (DEmp p.1 p.2.1).start),
           Symbol.nonterminal (.emp p.2.1 p.2.2)]⟩
    let rPopStart : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset (Γ × Q × Q)).image fun p =>
        ⟨.pop p.1 p.2.1 p.2.2,
          [Symbol.nonterminal (.dfaPop p.1 p.2.1 p.2.2 (DPop p.1 p.2.1 p.2.2).start)]⟩
    let rDfaEmpAcc : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset (Σ p : Q × Q, SEmp p.1 p.2)).biUnion fun x =>
        @ite _ (x.2 ∈ (DEmp x.1.1 x.1.2).accept) (Classical.propDecidable _)
          {⟨.dfaEmp x.1.1 x.1.2 x.2, []⟩} ∅
    let rDfaEmpChar : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset ((Σ p : Q × Q, SEmp p.1 p.2) × α)).image fun xa =>
        ⟨.dfaEmp xa.1.1.1 xa.1.1.2 xa.1.2,
          [Symbol.terminal xa.2,
           Symbol.nonterminal (.dfaEmp xa.1.1.1 xa.1.1.2
             ((DEmp xa.1.1.1 xa.1.1.2).tr xa.1.2 (Sum.inl xa.2)))]⟩
    let rDfaEmpNT : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset ((Σ p : Q × Q, SEmp p.1 p.2) × (Γ × Q × Q))).image fun xd =>
        ⟨.dfaEmp xd.1.1.1 xd.1.1.2 xd.1.2,
          [Symbol.nonterminal (.pop xd.2.1 xd.2.2.1 xd.2.2.2),
           Symbol.nonterminal (.dfaEmp xd.1.1.1 xd.1.1.2
             ((DEmp xd.1.1.1 xd.1.1.2).tr xd.1.2 (Sum.inr xd.2)))]⟩
    let rDfaPopAcc : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset (Σ p : Γ × Q × Q, SPop p.1 p.2.1 p.2.2)).biUnion fun x =>
        @ite _ (x.2 ∈ (DPop x.1.1 x.1.2.1 x.1.2.2).accept) (Classical.propDecidable _)
          {⟨.dfaPop x.1.1 x.1.2.1 x.1.2.2 x.2, []⟩} ∅
    let rDfaPopChar : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset ((Σ p : Γ × Q × Q, SPop p.1 p.2.1 p.2.2) × α)).image fun xa =>
        ⟨.dfaPop xa.1.1.1 xa.1.1.2.1 xa.1.1.2.2 xa.1.2,
          [Symbol.terminal xa.2,
           Symbol.nonterminal (.dfaPop xa.1.1.1 xa.1.1.2.1 xa.1.1.2.2
             ((DPop xa.1.1.1 xa.1.1.2.1 xa.1.1.2.2).tr xa.1.2 (Sum.inl xa.2)))]⟩
    let rDfaPopNT : Finset (ContextFreeRule α (CombNT Q Γ SEmp SPop)) :=
      (Finset.univ : Finset ((Σ p : Γ × Q × Q, SPop p.1 p.2.1 p.2.2) × (Γ × Q × Q))).image fun xd =>
        ⟨.dfaPop xd.1.1.1 xd.1.1.2.1 xd.1.1.2.2 xd.1.2,
          [Symbol.nonterminal (.pop xd.2.1 xd.2.2.1 xd.2.2.2),
           Symbol.nonterminal (.dfaPop xd.1.1.1 xd.1.1.2.1 xd.1.1.2.2
             ((DPop xd.1.1.1 xd.1.1.2.1 xd.1.1.2.2).tr xd.1.2 (Sum.inr xd.2)))]⟩
    rEmpNil ∪ rEmpStep ∪ rPopStart ∪ rDfaEmpAcc ∪ rDfaEmpChar ∪ rDfaEmpNT ∪
      rDfaPopAcc ∪ rDfaPopChar ∪ rDfaPopNT

-- Length-indexed CFG derivation from a single nonterminal `A` (or list of symbols) to a terminal
-- string `w`.
mutual
private inductive CFGTree {α NT : Type} (rules : Finset (ContextFreeRule α NT)) :
    ℕ → NT → List α → Prop
  | rule {n : ℕ} {A : NT} {rhs : List (Symbol α NT)} {w : List α} :
      ⟨A, rhs⟩ ∈ rules → CFGTreeList rules n rhs w → CFGTree rules (n + 1) A w

private inductive CFGTreeList {α NT : Type} (rules : Finset (ContextFreeRule α NT)) :
    ℕ → List (Symbol α NT) → List α → Prop
  | nil : CFGTreeList rules 0 [] []
  | consT {n : ℕ} {a : α} {rhs : List (Symbol α NT)} {w : List α} :
      CFGTreeList rules n rhs w → CFGTreeList rules n (Symbol.terminal a :: rhs) (a :: w)
  | consNT {n₁ n₂ : ℕ} {A : NT} {rhs : List (Symbol α NT)} {w₁ w₂ : List α} :
      CFGTree rules n₁ A w₁ → CFGTreeList rules n₂ rhs w₂ →
      CFGTreeList rules (n₁ + n₂) (Symbol.nonterminal A :: rhs) (w₁ ++ w₂)
end

private lemma cfgDerives_append {α : Type} {G : ContextFreeGrammar α}
    {u₁ u₂ v₁ v₂ : List (Symbol α G.NT)}
    (h₁ : G.Derives u₁ v₁) (h₂ : G.Derives u₂ v₂) :
    G.Derives (u₁ ++ u₂) (v₁ ++ v₂) :=
  (h₁.append_right u₂).trans (h₂.append_left v₁)

private lemma cfgDerives_rule {α : Type} {G : ContextFreeGrammar α} {A : G.NT}
    {rhs : List (Symbol α G.NT)} (hr : ⟨A, rhs⟩ ∈ G.rules) :
    G.Derives [Symbol.nonterminal A] rhs :=
  Relation.ReflTransGen.single ⟨⟨A, rhs⟩, hr, ContextFreeRule.Rewrites.input_output⟩

private lemma cfgTree_of_derives {α : Type} {G : ContextFreeGrammar α} :
    ∀ {s : List (Symbol α G.NT)} {w : List α},
      G.Derives s (w.map Symbol.terminal) → ∃ n, CFGTreeList G.rules n s w := by
  intro s w hd
  generalize hdst : w.map (Symbol.terminal : α → Symbol α G.NT) = dst at hd
  induction hd using Relation.ReflTransGen.head_induction_on generalizing w with
  | refl =>
    subst hdst
    induction w with
    | nil => exact ⟨0, CFGTreeList.nil⟩
    | cons a w ih =>
      obtain ⟨n, ht⟩ := ih
      exact ⟨n, CFGTreeList.consT ht⟩
  | @head x y hprod _ ih =>
    obtain ⟨n, hty⟩ := ih hdst
    rcases hprod with ⟨r, hr, hrew⟩
    have hsplit : ∀ {l₁ l₂ : List (Symbol α G.NT)} {m : ℕ} {u : List α},
        CFGTreeList G.rules m (l₁ ++ l₂) u →
        ∃ m₁ m₂ u₁ u₂, m₁ + m₂ = m ∧ u = u₁ ++ u₂ ∧
          CFGTreeList G.rules m₁ l₁ u₁ ∧ CFGTreeList G.rules m₂ l₂ u₂ := by
      intro l₁
      induction l₁ with
      | nil => intro l₂ m u h; exact ⟨0, m, [], u, Nat.zero_add _, rfl, CFGTreeList.nil, h⟩
      | cons sym l₁ ihl =>
        intro l₂ m u h
        cases sym with
        | terminal a =>
          cases h with
          | consT h' =>
            obtain ⟨m₁, m₂, u₁, u₂, hm, rfl, h1, h2⟩ := ihl h'
            exact ⟨m₁, m₂, a :: u₁, u₂, hm, rfl, CFGTreeList.consT h1, h2⟩
        | nonterminal B =>
          cases h with
          | @consNT k₁ k₂ _ _ v₁ v₂ hB h' =>
            obtain ⟨m₁, m₂, u₁, u₂, hm, rfl, h1, h2⟩ := ihl h'
            exact ⟨k₁ + m₁, m₂, v₁ ++ u₁, u₂, by omega, by simp [List.append_assoc],
              CFGTreeList.consNT hB h1, h2⟩
    have hback : ∀ {u₁ u₂ : List (Symbol α G.NT)} (h : r.Rewrites u₁ u₂) {m : ℕ} {v : List α},
        CFGTreeList G.rules m u₂ v → ∃ m', CFGTreeList G.rules m' u₁ v := by
      intro u₁ u₂ h
      induction h with
      | head q =>
        intro m v ht
        obtain ⟨mr, mq, wr, wq, _, rfl, htr, htq⟩ := hsplit ht
        exact ⟨(mr + 1) + mq, CFGTreeList.consNT (CFGTree.rule hr htr) htq⟩
      | cons sym _ ihw =>
        intro m v ht
        cases sym with
        | terminal a =>
          cases ht with
          | consT ht' =>
            obtain ⟨m', ht''⟩ := ihw ht'
            exact ⟨m', CFGTreeList.consT ht''⟩
        | nonterminal B =>
          cases ht with
          | @consNT k₁ k₂ _ _ v₁ v₂ hB ht' =>
            obtain ⟨m', ht''⟩ := ihw ht'
            exact ⟨k₁ + m', CFGTreeList.consNT hB ht''⟩
    exact hback hrew hty

private lemma isSemilinear_mpdaEmptyLang :
    ∀ (k : ℕ) {Q Γ α : Type} [Finite Q] [Finite Γ] [Finite α]
      (M : OrderedMPDA Q Γ α k) (q₀ q_f : Q),
      IsSemilinear (mpdaEmptyLang M q₀ q_f) := by
  intro k
  induction k with
  | zero => intro Q Γ α _ _ _ M q₀ q_f; exact isSemilinear_mpdaEmptyLang_zero M q₀ q_f
  | succ k ih =>
    intro Q Γ α _ _ _ M q₀ q_f
    classical
    let _ : Fintype Q := Fintype.ofFinite Q
    let _ : Fintype Γ := Fintype.ofFinite Γ
    let _ : Fintype α := Fintype.ofFinite α
    -- By IH, every epoch `k`-MPDA is semilinear, hence letter-equivalent to a DFA.
    have hEmpReg : ∀ q r : Q, ∃ (S : Type) (_ : Finite S) (D : DA.FinAcc S (EpochSym Q Γ α)),
        LetterEquivalent (epochMPDA M none q r).lang (Acceptor.language D) := by
      intro q r
      have hsem : IsSemilinear (epochMPDA M none q r).lang := by
        have h1 := ih (drainMPDA (epochMPDA M none q r)) (some (epochMPDA M none q r).start) none
        rwa [drainMPDA_emptyLang_eq_lang] at h1
      obtain ⟨R, hRreg, hRle⟩ := isSemilinear_iff_exists_regular_letterEquivalent.mp hsem
      obtain ⟨S, hS, D, rfl⟩ := Cslib.Language.IsRegular.iff_dfa.mp hRreg
      exact ⟨S, hS, D, hRle⟩
    have hPopReg : ∀ (γ : Γ) (q r : Q),
        ∃ (S : Type) (_ : Finite S) (D : DA.FinAcc S (EpochSym Q Γ α)),
          LetterEquivalent (epochMPDA M (some (Fin.last k, γ)) q r).lang (Acceptor.language D) := by
      intro γ q r
      have hsem : IsSemilinear (epochMPDA M (some (Fin.last k, γ)) q r).lang := by
        have h1 := ih (drainMPDA (epochMPDA M (some (Fin.last k, γ)) q r))
          (some (epochMPDA M (some (Fin.last k, γ)) q r).start) none
        rwa [drainMPDA_emptyLang_eq_lang] at h1
      obtain ⟨R, hRreg, hRle⟩ := isSemilinear_iff_exists_regular_letterEquivalent.mp hsem
      obtain ⟨S, hS, D, rfl⟩ := Cslib.Language.IsRegular.iff_dfa.mp hRreg
      exact ⟨S, hS, D, hRle⟩
    let SEmp : Q → Q → Type := fun q r => (hEmpReg q r).choose
    let _ : ∀ q r, Finite (SEmp q r) := fun q r => (hEmpReg q r).choose_spec.choose
    let _ : ∀ q r, Fintype (SEmp q r) := fun q r => Fintype.ofFinite (SEmp q r)
    let DEmp : ∀ q r, DA.FinAcc (SEmp q r) (EpochSym Q Γ α) :=
      fun q r => (hEmpReg q r).choose_spec.choose_spec.choose
    have hDEmp_le : ∀ q r,
        LetterEquivalent (epochMPDA M none q r).lang (Acceptor.language (DEmp q r)) :=
      fun q r => (hEmpReg q r).choose_spec.choose_spec.choose_spec
    let SPop : Γ → Q → Q → Type := fun γ q r => (hPopReg γ q r).choose
    let _ : ∀ γ q r, Finite (SPop γ q r) := fun γ q r => (hPopReg γ q r).choose_spec.choose
    let _ : ∀ γ q r, Fintype (SPop γ q r) := fun γ q r => Fintype.ofFinite (SPop γ q r)
    let DPop : ∀ γ q r, DA.FinAcc (SPop γ q r) (EpochSym Q Γ α) :=
      fun γ q r => (hPopReg γ q r).choose_spec.choose_spec.choose
    have hDPop_le : ∀ γ q r,
        LetterEquivalent (epochMPDA M (some (Fin.last k, γ)) q r).lang
          (Acceptor.language (DPop γ q r)) :=
      fun γ q r => (hPopReg γ q r).choose_spec.choose_spec.choose_spec
    let G := combCFG DEmp DPop q₀ q_f
    -- Helper: convert a `StateChain` + `Forall₂` of `NonEmptyReach` runs into a single
    -- `NonEmptyReach`.
    have hchain_run : ∀ {u : List Γ} {a b : Q} {ms : List (Γ × Q × Q)}
        (hch : StateChain u a b ms) {ws : List (List α)}
        (hf : List.Forall₂
          (fun d w => ∃ m, NonEmptyReach M m (d.2.1, fun _ => [], [d.1]) w (d.2.2, fun _ => [], []))
          ms ws),
        ∃ m, NonEmptyReach M m (a, fun _ => [], u) ws.flatten (b, fun _ => [], []) := by
      intro u a b ms hch
      induction hch with
      | nil q =>
        intro ws hf; cases hf; exact ⟨0, NonEmptyReach.refl _⟩
      | @cons γ u' q₁ q₂ q₃ ms' _ ihc =>
        intro ws hf
        cases hf with
        | @cons _ w _ ws' hhead htail =>
          obtain ⟨m₁, hr₁⟩ := hhead
          obtain ⟨m₂, hr₂⟩ := ihc htail
          have hr₁' : NonEmptyReach M m₁ (q₁, fun _ => [], γ :: u') w (q₂, fun _ => [], u') := by
            simpa using nonEmptyReach_append_hi hr₁ u'
          exact ⟨m₁ + m₂, nonEmptyReach_trans hr₁' hr₂⟩
    -- Soundness: every `CFGTree` of `G` has a Parikh-equivalent run of `M`.
    have hsound : ∀ (n : ℕ),
        (∀ q s w, CFGTree G.rules n (.emp q s) w →
          ∃ w' m, parikh w' = parikh w ∧ ReachN M m (q, fun _ => [], []) w' (s, fun _ => [], [])) ∧
        (∀ γ q s w, CFGTree G.rules n (.pop γ q s) w →
          ∃ w' m, parikh w' = parikh w ∧
            NonEmptyReach M m (q, fun _ => [], [γ]) w' (s, fun _ => [], [])) ∧
        (∀ q r st w, CFGTree G.rules n (.dfaEmp q r st) w →
          ∃ (z : List (EpochSym Q Γ α)) (ws : List (List α)),
            (DEmp q r).mtr st z ∈ (DEmp q r).accept ∧
            List.Forall₂
              (fun d u => ∃ m, NonEmptyReach M m (d.2.1, fun _ => [], [d.1]) u
                (d.2.2, fun _ => [], []))
              (symDelta z) ws ∧
            parikh w = parikh (symAlpha z) + parikh ws.flatten) ∧
        (∀ γ q r st w, CFGTree G.rules n (.dfaPop γ q r st) w →
          ∃ (z : List (EpochSym Q Γ α)) (ws : List (List α)),
            (DPop γ q r).mtr st z ∈ (DPop γ q r).accept ∧
            List.Forall₂
              (fun d u => ∃ m, NonEmptyReach M m (d.2.1, fun _ => [], [d.1]) u
                (d.2.2, fun _ => [], []))
              (symDelta z) ws ∧
            parikh w = parikh (symAlpha z) + parikh ws.flatten) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · -- `emp q s`
          intro q s w htr
          cases htr with
          | @rule n' _ rhs _ hrmem htl =>
            simp only [G, combCFG, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
              Finset.mem_univ, true_and, ContextFreeRule.mk.injEq] at hrmem
            rcases hrmem with (((((((⟨q₁, hEq⟩ | ⟨⟨q₁, r₁, s₁⟩, hEq⟩) | ⟨_, hEq⟩) |
              ⟨_, hite⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩) | ⟨_, hite⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩
            · rcases hEq with ⟨hnt, rfl⟩
              injection hnt with hq1 hs1; subst hq1; subst hs1
              cases htl
              exact ⟨[], 0, rfl, ReachN.refl _⟩
            · rcases hEq with ⟨hnt, rfl⟩
              injection hnt with hq1 hs1; subst hq1; subst hs1
              cases htl with
              | @consNT m₁ m₂ _ _ w₁ w₂ hdfa htl₂ =>
                cases htl₂ with
                | @consNT m₃ m₄ _ _ w₃ w₄ hemp htl₃ =>
                  cases htl₃
                  obtain ⟨z, ws, hacc, hfor, hpar1⟩ :=
                    (ihn m₁ (by omega)).2.2.1 q₁ r₁ (DEmp q₁ r₁).start w₁ hdfa
                  obtain ⟨w₂', m₂', hpar2, hrem⟩ := (ihn m₃ (by omega)).1 r₁ s₁ w₃ hemp
                  have hz_acc : z ∈ Acceptor.language (DEmp q₁ r₁) := hacc
                  have hz_im : parikh z ∈ parikhImage (epochMPDA M none q₁ r₁).lang := by
                    rw [letterEquivalent_iff.mp (hDEmp_le q₁ r₁), mem_parikhImage]
                    exact ⟨z, hz_acc, rfl⟩
                  obtain ⟨z', hz'_lang, hz'_par⟩ := mem_parikhImage.mp hz_im
                  have hz_perm : z.Perm z' := perm_of_parikh_eq hz'_par.symm
                  have hα_perm : (symAlpha z).Perm (symAlpha z') := hz_perm.filterMap _
                  have hδ_perm : (symDelta z).Perm (symDelta z') := hz_perm.filterMap _
                  obtain ⟨aOpt, q', push, nlo, q_end, v, w_lo, ms, hpM, hlo, hch, hα', hδ'⟩ :=
                    epochMPDA_lang_sound hz'_lang
                  obtain ⟨ws', hws_perm, hfor'⟩ :=
                    exists_forall2_of_perm (hδ_perm.trans hδ'.symm) hfor
                  obtain ⟨mdr, hdr⟩ := hchain_run hch hfor'
                  have hloR := lowerRun_toNonEmptyReach hlo (push (Fin.last k))
                  have hmid := nonEmptyReach_toReachN (nonEmptyReach_trans hloR hdr)
                  have hcomb := reachN_trans hmid hrem
                  have hstep1 : M.Step (q₁, mpdaSnoc (fun _ => []) []) aOpt
                      (q', mpdaSnoc (fun i => push i.castSucc) (push (Fin.last k))) := by
                    rw [mpdaSnoc_empty, mpdaSnoc_of_fn]
                    exact OrderedMPDA.Step.stepEmpty hpM
                  cases aOpt with
                  | none =>
                    dsimp only at hα'
                    refine ⟨(w_lo ++ ws'.flatten) ++ w₂', (nlo + mdr) + m₂' + 1, ?_,
                      ReachN.stepEps hstep1 hcomb⟩
                    simp only [List.append_nil]
                    rw [parikh_append, parikh_append, parikh_append, hpar1, hpar2, ← hα',
                      parikh_eq_of_perm hα_perm.symm, parikh_flatten_of_perm hws_perm.symm]
                  | some a =>
                    dsimp only at hα'
                    refine ⟨a :: ((w_lo ++ ws'.flatten) ++ w₂'), (nlo + mdr) + m₂' + 1, ?_,
                      ReachN.stepChar hstep1 hcomb⟩
                    simp only [List.append_nil]
                    rw [parikh_cons a ((w_lo ++ ws'.flatten) ++ w₂'), parikh_append, parikh_append,
                      parikh_append, hpar1, hpar2, parikh_eq_of_perm hα_perm, hα',
                        parikh_cons a w_lo,
                      parikh_flatten_of_perm hws_perm.symm]
                    abel
            · cases hEq.1
            · split_ifs at hite <;> simp at hite
            · cases hEq.1
            · cases hEq.1
            · split_ifs at hite <;> simp at hite
            · cases hEq.1
            · cases hEq.1
        · -- `pop γ q s`
          intro γ q s w htr
          cases htr with
          | @rule n' _ rhs _ hrmem htl =>
            simp only [G, combCFG, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
              Finset.mem_univ, true_and, ContextFreeRule.mk.injEq] at hrmem
            rcases hrmem with (((((((⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨⟨γ₁, q₁, r₁⟩, hEq⟩) |
              ⟨_, hite⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩) | ⟨_, hite⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩
            · cases hEq.1
            · cases hEq.1
            · rcases hEq with ⟨hnt, rfl⟩
              injection hnt with hγ1 hq1 hr1; subst hγ1; subst hq1; subst hr1
              cases htl with
              | @consNT m₁ m₂ _ _ w₁ w₂ hdfa htl₂ =>
                cases htl₂
                obtain ⟨z, ws, hacc, hfor, hpar1⟩ :=
                  (ihn m₁ (by omega)).2.2.2 γ₁ q₁ r₁ (DPop γ₁ q₁ r₁).start w₁ hdfa
                have hz_acc : z ∈ Acceptor.language (DPop γ₁ q₁ r₁) := hacc
                have hz_im : parikh z ∈
                    parikhImage (epochMPDA M (some (Fin.last k, γ₁)) q₁ r₁).lang := by
                  rw [letterEquivalent_iff.mp (hDPop_le γ₁ q₁ r₁), mem_parikhImage]
                  exact ⟨z, hz_acc, rfl⟩
                obtain ⟨z', hz'_lang, hz'_par⟩ := mem_parikhImage.mp hz_im
                have hz_perm : z.Perm z' := perm_of_parikh_eq hz'_par.symm
                have hα_perm : (symAlpha z).Perm (symAlpha z') := hz_perm.filterMap _
                have hδ_perm : (symDelta z).Perm (symDelta z') := hz_perm.filterMap _
                obtain ⟨aOpt, q', push, nlo, q_end, v, w_lo, ms, hpM, hlo, hch, hα', hδ'⟩ :=
                  epochMPDA_lang_sound hz'_lang
                obtain ⟨ws', hws_perm, hfor'⟩ :=
                  exists_forall2_of_perm (hδ_perm.trans hδ'.symm) hfor
                obtain ⟨mdr, hdr⟩ := hchain_run hch hfor'
                have hloR := lowerRun_toNonEmptyReach hlo (push (Fin.last k))
                have hmid := nonEmptyReach_trans hloR hdr
                have hstep1 : NonEmptyStep M (q₁, fun _ => [], [γ₁]) aOpt
                    (q', fun i => push i.castSucc, push (Fin.last k)) := by
                  simpa using NonEmptyStep.last (rest := []) hpM
                cases aOpt with
                | none =>
                  dsimp only at hα'
                  refine ⟨w_lo ++ ws'.flatten, (nlo + mdr) + 1, ?_,
                    NonEmptyReach.stepEps hstep1 hmid⟩
                  simp only [List.append_nil]
                  rw [parikh_append, hpar1, ← hα',
                    parikh_eq_of_perm hα_perm.symm, parikh_flatten_of_perm hws_perm.symm]
                | some a =>
                  dsimp only at hα'
                  refine ⟨a :: (w_lo ++ ws'.flatten), (nlo + mdr) + 1, ?_,
                    NonEmptyReach.stepChar hstep1 hmid⟩
                  simp only [List.append_nil]
                  rw [parikh_cons a (w_lo ++ ws'.flatten), parikh_append, hpar1,
                    parikh_eq_of_perm hα_perm, hα', parikh_cons a w_lo,
                    parikh_flatten_of_perm hws_perm.symm]
                  abel
            · split_ifs at hite <;> simp at hite
            · cases hEq.1
            · cases hEq.1
            · split_ifs at hite <;> simp at hite
            · cases hEq.1
            · cases hEq.1
        · -- `dfaEmp q r st`
          intro q r st w htr
          cases htr with
          | @rule n' _ rhs _ hrmem htl =>
            simp only [G, combCFG, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
              Finset.mem_univ, true_and, ContextFreeRule.mk.injEq] at hrmem
            rcases hrmem with (((((((⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩) |
              ⟨⟨⟨q₁, r₁⟩, st₁⟩, hite⟩) | ⟨⟨⟨⟨q₁, r₁⟩, st₁⟩, a⟩, hEq⟩) |
              ⟨⟨⟨⟨q₁, r₁⟩, st₁⟩, ⟨γ₁, p₁, p₂⟩⟩, hEq⟩) | ⟨_, hite⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩
            · cases hEq.1
            · cases hEq.1
            · cases hEq.1
            · split_ifs at hite with hacc
              · simp only [Finset.mem_singleton, ContextFreeRule.mk.injEq] at hite
                rcases hite with ⟨hnt, rfl⟩
                cases hnt
                cases htl
                exact ⟨[], [], hacc, List.Forall₂.nil, by simp [symAlpha]⟩
              · simp at hite
            · rcases hEq with ⟨hnt, rfl⟩
              cases hnt
              cases htl with
              | consT htl₁ =>
                cases htl₁ with
                | @consNT m₁ m₂ _ _ w₁ w₂ hnext htl₂ =>
                  cases htl₂
                  obtain ⟨z, ws, hacc, hfor, hpar⟩ :=
                    (ihn m₁ (by omega)).2.2.1 q₁ r₁ ((DEmp q₁ r₁).tr st₁ (Sum.inl a)) w₁ hnext
                  refine ⟨Sum.inl a :: z, ws, hacc, hfor, ?_⟩
                  have h1 : symAlpha (Sum.inl a :: z) = a :: symAlpha z := rfl
                  simp only [List.append_nil]
                  rw [h1, parikh_cons a w₁, parikh_cons a (symAlpha z), hpar, add_assoc]
            · rcases hEq with ⟨hnt, rfl⟩
              cases hnt
              cases htl with
              | @consNT m₁ m₂ _ _ w₁ w₂ hpop htl₂ =>
                cases htl₂ with
                | @consNT m₃ m₄ _ _ w₃ w₄ hnext htl₃ =>
                  cases htl₃
                  obtain ⟨w₁', m₁', hpar1, hrun1⟩ := (ihn m₁ (by omega)).2.1 γ₁ p₁ p₂ w₁ hpop
                  obtain ⟨z, ws, hacc, hfor, hpar2⟩ :=
                    (ihn m₃ (by omega)).2.2.1 q₁ r₁
                      ((DEmp q₁ r₁).tr st₁ (Sum.inr (γ₁, p₁, p₂))) w₃ hnext
                  refine ⟨Sum.inr (γ₁, p₁, p₂) :: z, w₁' :: ws, hacc,
                    List.Forall₂.cons ⟨m₁', hrun1⟩ hfor, ?_⟩
                  have h1 : symAlpha (Sum.inr (γ₁, p₁, p₂) :: z) = symAlpha z := rfl
                  simp only [List.append_nil, List.flatten_cons]
                  rw [h1, parikh_append, parikh_append, hpar1, hpar2]
                  abel
            · split_ifs at hite <;> simp at hite
            · cases hEq.1
            · cases hEq.1
        · -- `dfaPop γ q r st`
          intro γ q r st w htr
          cases htr with
          | @rule n' _ rhs _ hrmem htl =>
            simp only [G, combCFG, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion,
              Finset.mem_univ, true_and, ContextFreeRule.mk.injEq] at hrmem
            rcases hrmem with (((((((⟨_, hEq⟩ | ⟨_, hEq⟩) | ⟨_, hEq⟩) |
              ⟨_, hite⟩) | ⟨_, hEq⟩) | ⟨_, hEq⟩) | ⟨⟨⟨γ₁, q₁, r₁⟩, st₁⟩, hite⟩) |
              ⟨⟨⟨⟨γ₁, q₁, r₁⟩, st₁⟩, a⟩, hEq⟩) | ⟨⟨⟨⟨γ₁, q₁, r₁⟩, st₁⟩, ⟨γ₂, p₁, p₂⟩⟩, hEq⟩
            · cases hEq.1
            · cases hEq.1
            · cases hEq.1
            · split_ifs at hite <;> simp at hite
            · cases hEq.1
            · cases hEq.1
            · split_ifs at hite with hacc
              · simp only [Finset.mem_singleton, ContextFreeRule.mk.injEq] at hite
                rcases hite with ⟨hnt, rfl⟩
                cases hnt
                cases htl
                exact ⟨[], [], hacc, List.Forall₂.nil, by simp [symAlpha]⟩
              · simp at hite
            · rcases hEq with ⟨hnt, rfl⟩
              cases hnt
              cases htl with
              | consT htl₁ =>
                cases htl₁ with
                | @consNT m₁ m₂ _ _ w₁ w₂ hnext htl₂ =>
                  cases htl₂
                  obtain ⟨z, ws, hacc, hfor, hpar⟩ :=
                    (ihn m₁ (by omega)).2.2.2 γ₁ q₁ r₁ ((DPop γ₁ q₁ r₁).tr st₁ (Sum.inl a)) w₁ hnext
                  refine ⟨Sum.inl a :: z, ws, hacc, hfor, ?_⟩
                  have h1 : symAlpha (Sum.inl a :: z) = a :: symAlpha z := rfl
                  simp only [List.append_nil]
                  rw [h1, parikh_cons a w₁, parikh_cons a (symAlpha z), hpar, add_assoc]
            · rcases hEq with ⟨hnt, rfl⟩
              cases hnt
              cases htl with
              | @consNT m₁ m₂ _ _ w₁ w₂ hpop htl₂ =>
                cases htl₂ with
                | @consNT m₃ m₄ _ _ w₃ w₄ hnext htl₃ =>
                  cases htl₃
                  obtain ⟨w₁', m₁', hpar1, hrun1⟩ := (ihn m₁ (by omega)).2.1 γ₂ p₁ p₂ w₁ hpop
                  obtain ⟨z, ws, hacc, hfor, hpar2⟩ :=
                    (ihn m₃ (by omega)).2.2.2 γ₁ q₁ r₁
                      ((DPop γ₁ q₁ r₁).tr st₁ (Sum.inr (γ₂, p₁, p₂))) w₃ hnext
                  refine ⟨Sum.inr (γ₂, p₁, p₂) :: z, w₁' :: ws, hacc,
                    List.Forall₂.cons ⟨m₁', hrun1⟩ hfor, ?_⟩
                  have h1 : symAlpha (Sum.inr (γ₂, p₁, p₂) :: z) = symAlpha z := rfl
                  simp only [List.append_nil, List.flatten_cons]
                  rw [h1, parikh_append, parikh_append, hpar1, hpar2]
                  abel
    -- Helper: build a CFG derivation from `dfaEmp` / `dfaPop` given an accepted word `z` and
    -- CFG derivations for each `Δ`-symbol in `symDelta z`.
    have hdfaEmp_build : ∀ (q r : Q) (z : List (EpochSym Q Γ α)) (st : SEmp q r),
        (DEmp q r).mtr st z ∈ (DEmp q r).accept →
        ∀ ws : List (List α),
          List.Forall₂
            (fun d u => G.Derives [Symbol.nonterminal (.pop d.1 d.2.1 d.2.2)]
              (u.map Symbol.terminal))
            (symDelta z) ws →
          ∃ w', G.Derives [Symbol.nonterminal (.dfaEmp q r st)] (w'.map Symbol.terminal) ∧
            parikh w' = parikh (symAlpha z) + parikh ws.flatten := by
      intro q r z
      induction z with
      | nil =>
        intro st hacc ws hf
        cases hf
        have hst_acc : st ∈ (DEmp q r).accept := hacc
        refine ⟨[], cfgDerives_rule (G := G) (by
          unfold G combCFG; dsimp only
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨⟨(q, r), st⟩, Finset.mem_univ _,
                by simp [hst_acc]⟩))))))), by simp [symAlpha]⟩
      | cons sym z ihz =>
        intro st hacc ws hf
        cases sym with
        | inl a =>
          obtain ⟨w', hder, hpar⟩ := ihz ((DEmp q r).tr st (Sum.inl a)) hacc ws hf
          have hrule : G.Derives [Symbol.nonterminal (.dfaEmp q r st)]
              [Symbol.terminal a,
               Symbol.nonterminal (.dfaEmp q r ((DEmp q r).tr st (Sum.inl a)))] :=
            cfgDerives_rule (G := G) (by
              unfold G combCFG; dsimp only
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨(⟨(q, r), st⟩, a), Finset.mem_univ _, rfl⟩))))))
          refine ⟨a :: w', hrule.trans ?_, ?_⟩
          · simpa using cfgDerives_append
              (Relation.ReflTransGen.refl (a := [Symbol.terminal a])) hder
          · have h1 : symAlpha (Sum.inl a :: z) = a :: symAlpha z := rfl
            rw [h1, parikh_cons a w', parikh_cons a (symAlpha z), hpar, add_assoc]
        | inr d =>
          rcases d with ⟨γ₁, p₁, p₂⟩
          cases hf with
          | @cons _ u _ ws' hpop hrest =>
            obtain ⟨w', hder, hpar⟩ := ihz ((DEmp q r).tr st (Sum.inr (γ₁, p₁, p₂))) hacc ws' hrest
            have hrule : G.Derives [Symbol.nonterminal (.dfaEmp q r st)]
                [Symbol.nonterminal (.pop γ₁ p₁ p₂),
                 Symbol.nonterminal (.dfaEmp q r ((DEmp q r).tr st (Sum.inr (γ₁, p₁, p₂))))] :=
              cfgDerives_rule (G := G) (by
                unfold G combCFG; dsimp only
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(⟨(q, r), st⟩, (γ₁, p₁, p₂)), Finset.mem_univ _,
                      rfl⟩)))))
            refine ⟨u ++ w', hrule.trans ?_, ?_⟩
            · simpa [List.map_append] using cfgDerives_append hpop hder
            · have h1 : symAlpha (Sum.inr (γ₁, p₁, p₂) :: z) = symAlpha z := rfl
              rw [h1, List.flatten_cons, parikh_append, parikh_append, hpar]
              abel
    have hdfaPop_build : ∀ (γ : Γ) (q r : Q) (z : List (EpochSym Q Γ α)) (st : SPop γ q r),
        (DPop γ q r).mtr st z ∈ (DPop γ q r).accept →
        ∀ ws : List (List α),
          List.Forall₂
            (fun d u => G.Derives [Symbol.nonterminal (.pop d.1 d.2.1 d.2.2)]
              (u.map Symbol.terminal))
            (symDelta z) ws →
          ∃ w', G.Derives [Symbol.nonterminal (.dfaPop γ q r st)] (w'.map Symbol.terminal) ∧
            parikh w' = parikh (symAlpha z) + parikh ws.flatten := by
      intro γ q r z
      induction z with
      | nil =>
        intro st hacc ws hf
        cases hf
        have hst_acc : st ∈ (DPop γ q r).accept := hacc
        refine ⟨[], cfgDerives_rule (G := G) (by
          unfold G combCFG; dsimp only
          exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨⟨(γ, q, r), st⟩, Finset.mem_univ _,
              by simp [hst_acc]⟩)))), by simp [symAlpha]⟩
      | cons sym z ihz =>
        intro st hacc ws hf
        cases sym with
        | inl a =>
          obtain ⟨w', hder, hpar⟩ := ihz ((DPop γ q r).tr st (Sum.inl a)) hacc ws hf
          have hrule : G.Derives [Symbol.nonterminal (.dfaPop γ q r st)]
              [Symbol.terminal a,
               Symbol.nonterminal (.dfaPop γ q r ((DPop γ q r).tr st (Sum.inl a)))] :=
            cfgDerives_rule (G := G) (by
              unfold G combCFG; dsimp only
              exact Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_image.mpr ⟨(⟨(γ, q, r), st⟩, a), Finset.mem_univ _, rfl⟩)))
          refine ⟨a :: w', hrule.trans ?_, ?_⟩
          · simpa using cfgDerives_append
              (Relation.ReflTransGen.refl (a := [Symbol.terminal a])) hder
          · have h1 : symAlpha (Sum.inl a :: z) = a :: symAlpha z := rfl
            rw [h1, parikh_cons a w', parikh_cons a (symAlpha z), hpar, add_assoc]
        | inr d =>
          rcases d with ⟨γ₁, p₁, p₂⟩
          cases hf with
          | @cons _ u _ ws' hpop hrest =>
            obtain ⟨w', hder, hpar⟩ :=
              ihz ((DPop γ q r).tr st (Sum.inr (γ₁, p₁, p₂))) hacc ws' hrest
            have hrule : G.Derives [Symbol.nonterminal (.dfaPop γ q r st)]
                [Symbol.nonterminal (.pop γ₁ p₁ p₂),
                 Symbol.nonterminal (.dfaPop γ q r ((DPop γ q r).tr st (Sum.inr (γ₁, p₁, p₂))))] :=
              cfgDerives_rule (G := G) (by
                unfold G combCFG; dsimp only
                exact Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨(⟨(γ, q, r), st⟩, (γ₁, p₁, p₂)), Finset.mem_univ _, rfl⟩))
            refine ⟨u ++ w', hrule.trans ?_, ?_⟩
            · simpa [List.map_append] using cfgDerives_append hpop hder
            · have h1 : symAlpha (Sum.inr (γ₁, p₁, p₂) :: z) = symAlpha z := rfl
              rw [h1, List.flatten_cons, parikh_append, parikh_append, hpar]
              abel
    -- Helper: peel a stack list `u` via `reachN_split_suffix` / `nonEmptyReach_split_suffix`.
    have hpeel_reachN : ∀ (u : List Γ) (n : ℕ) (q s : Q) (w : List α),
        ReachN M n (q, fun _ => [], u) w (s, fun _ => [], []) →
        ∃ (r_end : Q) (ms : List (Γ × Q × Q)) (ws : List (List α)) (n_tail : ℕ) (w_tail : List α),
          StateChain u q r_end ms ∧
          List.Forall₂
            (fun d u' => ∃ m ≤ n, NonEmptyReach M m (d.2.1, fun _ => [], [d.1]) u'
              (d.2.2, fun _ => [], []))
            ms ws ∧
          n_tail ≤ n ∧ ReachN M n_tail (r_end, fun _ => [], []) w_tail (s, fun _ => [], []) ∧
          w = ws.flatten ++ w_tail := by
      intro u
      induction u with
      | nil =>
        intro n q s w hr
        exact ⟨q, [], [], n, w, StateChain.nil q, List.Forall₂.nil, le_rfl, hr, rfl⟩
      | cons γ u' ihu =>
        intro n q s w hr
        have hr' : ReachN M n (q, fun _ => [], [γ] ++ u') w (s, fun _ => [], []) := hr
        obtain ⟨r₁, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := reachN_split_suffix hr'
        obtain ⟨r_end, ms, ws, n_tail, w_tail, hch, hfor, hnt, htail, rfl⟩ := ihu n₂ r₁ s w₂ h2
        refine ⟨r_end, (γ, q, r₁) :: ms, w₁ :: ws, n_tail, w_tail, StateChain.cons hch,
          List.Forall₂.cons ⟨n₁, by omega, h1⟩ (hfor.imp fun _ _ ⟨m, hm, h⟩ => ⟨m, by omega, h⟩),
          by omega, htail, by simp [List.append_assoc]⟩
    have hpeel_ne : ∀ (u : List Γ) (n : ℕ) (q s : Q) (w : List α),
        NonEmptyReach M n (q, fun _ => [], u) w (s, fun _ => [], []) →
        ∃ (ms : List (Γ × Q × Q)) (ws : List (List α)),
          StateChain u q s ms ∧
          List.Forall₂
            (fun d u' => ∃ m ≤ n, NonEmptyReach M m (d.2.1, fun _ => [], [d.1]) u'
              (d.2.2, fun _ => [], []))
            ms ws ∧
          w = ws.flatten := by
      intro u
      induction u with
      | nil =>
        intro n q s w hr
        cases hr with
        | refl => exact ⟨[], [], StateChain.nil q, List.Forall₂.nil, rfl⟩
        | stepEps hs _ => cases hs with | lower _ htop _ => cases htop
        | stepChar hs _ => cases hs with | lower _ htop _ => cases htop
      | cons γ u' ihu =>
        intro n q s w hr
        have hr' : NonEmptyReach M n (q, fun _ => [], [γ] ++ u') w (s, fun _ => [], []) := hr
        obtain ⟨r₁, n₁, n₂, w₁, w₂, hn, rfl, h1, h2⟩ := nonEmptyReach_split_suffix hr'
        obtain ⟨ms, ws, hch, hfor, rfl⟩ := ihu n₂ r₁ s w₂ h2
        exact ⟨(γ, q, r₁) :: ms, w₁ :: ws, StateChain.cons hch,
          List.Forall₂.cons ⟨n₁, by omega, h1⟩ (hfor.imp fun _ _ ⟨m, hm, h⟩ => ⟨m, by omega, h⟩),
          rfl⟩
    -- Completeness: every `ReachN` / `NonEmptyReach` has a Parikh-equivalent CFG derivation.
    have hcomp : ∀ (n : ℕ),
        (∀ q s w, ReachN M n (q, fun _ => [], []) w (s, fun _ => [], []) →
          ∃ w', parikh w' = parikh w ∧
            G.Derives [Symbol.nonterminal (.emp q s)] (w'.map Symbol.terminal)) ∧
        (∀ γ q s w, NonEmptyReach M n (q, fun _ => [], [γ]) w (s, fun _ => [], []) →
          ∃ w', parikh w' = parikh w ∧
            G.Derives [Symbol.nonterminal (.pop γ q s)] (w'.map Symbol.terminal)) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        have hlift_for : ∀ {m : ℕ}, m < n →
            ∀ {ms : List (Γ × Q × Q)} {ws : List (List α)},
              List.Forall₂
                (fun d u => ∃ m₀ ≤ m, NonEmptyReach M m₀ (d.2.1, fun _ => [], [d.1]) u
                  (d.2.2, fun _ => [], []))
                ms ws →
              ∃ ws' : List (List α),
                parikh ws'.flatten = parikh ws.flatten ∧
                List.Forall₂
                  (fun d u => G.Derives [Symbol.nonterminal (.pop d.1 d.2.1 d.2.2)]
                    (u.map Symbol.terminal))
                  ms ws' := by
          intro m hm ms ws hfor
          induction hfor with
          | nil => exact ⟨[], rfl, List.Forall₂.nil⟩
          | @cons d u ms₁ ws₁ hhd _ ihf =>
            obtain ⟨m₀, hm₀, hrun₀⟩ := hhd
            obtain ⟨u', hparu, hderu⟩ := (ihn m₀ (by omega)).2 d.1 d.2.1 d.2.2 u hrun₀
            obtain ⟨ws₁', hpar1, hfor1⟩ := ihf
            exact ⟨u' :: ws₁', by simp [List.flatten_cons, parikh_append, hparu, hpar1],
              List.Forall₂.cons hderu hfor1⟩
        have hemp_step : ∀ {m : ℕ}, m < n →
            ∀ {q s q' : Q} {aOpt : Option α} {push : Fin (k + 1) → List Γ} {w' : List α},
              (q', push) ∈ M.trans q aOpt none →
              ReachN M m (q', fun i => push i.castSucc, push (Fin.last k)) w' (s, fun _ => [], []) →
              ∃ w_out, parikh w_out = parikh (match aOpt with | none => w' | some a => a :: w') ∧
                G.Derives [Symbol.nonterminal (.emp q s)] (w_out.map Symbol.terminal) := by
          intro m hm q s q' aOpt push w' hpM hrest
          obtain ⟨q_end, v, n₁, n₂, w_lo, w_rem, hn, rfl, hlo, hrem⟩ := reachN_split_lower hrest
          obtain ⟨r_end, ms, ws, n_tail, w_tail, hch, hfor, hnt, htail, rfl⟩ :=
            hpeel_reachN (v ++ push (Fin.last k)) n₂ q_end s w_rem hrem
          obtain ⟨w_tail', hpar_tail, hder_tail⟩ :=
            (ihn n_tail (by omega)).1 r_end s w_tail htail
          obtain ⟨ws', hpar_ws, hfor_cfg'⟩ := hlift_for (by omega : n₂ < n) hfor
          obtain ⟨z', hz'_lang, hα', hδ'⟩ :=
            epochMPDA_lang_complete (M := M) (initTop := none) (q₀ := q) (r := r_end) hpM hlo hch
          have hz_im : parikh z' ∈ parikhImage (Acceptor.language (DEmp q r_end)) := by
            rw [← letterEquivalent_iff.mp (hDEmp_le q r_end), mem_parikhImage]
            exact ⟨z', hz'_lang, rfl⟩
          obtain ⟨z, hz_acc, hz_par⟩ := mem_parikhImage.mp hz_im
          have hz_perm : z'.Perm z := perm_of_parikh_eq hz_par.symm
          have hα_perm : (symAlpha z').Perm (symAlpha z) := hz_perm.filterMap _
          have hδ_perm : (symDelta z').Perm (symDelta z) := hz_perm.filterMap _
          obtain ⟨ws'', hws_perm, hfor_z⟩ :=
            exists_forall2_of_perm (hδ'.trans hδ_perm) hfor_cfg'
          obtain ⟨w₁', hder1, hpar1⟩ :=
            hdfaEmp_build q r_end z (DEmp q r_end).start hz_acc ws'' hfor_z
          have hrule : G.Derives [Symbol.nonterminal (.emp q s)]
              [Symbol.nonterminal (.dfaEmp q r_end (DEmp q r_end).start),
               Symbol.nonterminal (.emp r_end s)] :=
            cfgDerives_rule (G := G) (by
              unfold G combCFG; dsimp only
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(q, r_end, s), Finset.mem_univ _, rfl⟩)))))))))
          refine ⟨w₁' ++ w_tail', ?_, hrule.trans ?_⟩
          · cases aOpt with
            | none =>
              dsimp only at hα'
              rw [parikh_append, hpar1, hpar_tail, parikh_append, parikh_append,
                ← parikh_flatten_of_perm hws_perm, hpar_ws, ← parikh_eq_of_perm hα_perm, hα']
              abel
            | some a =>
              dsimp only at hα'
              rw [parikh_append, hpar1, hpar_tail, parikh_cons a (w_lo ++ (ws.flatten ++ w_tail)),
                parikh_append, parikh_append, ← parikh_flatten_of_perm hws_perm, hpar_ws,
                ← parikh_eq_of_perm hα_perm, hα', parikh_cons a w_lo]
              abel
          · simpa [List.map_append] using cfgDerives_append hder1 hder_tail
        have hpop_step : ∀ {m : ℕ}, m < n →
            ∀ {γ : Γ} {q s q' : Q} {aOpt : Option α} {push : Fin (k + 1) → List Γ} {w' : List α},
              (q', push) ∈ M.trans q aOpt (some (Fin.last k, γ)) →
              NonEmptyReach M m (q', fun i => push i.castSucc, push (Fin.last k)) w'
                (s, fun _ => [], []) →
              ∃ w_out, parikh w_out = parikh (match aOpt with | none => w' | some a => a :: w') ∧
                G.Derives [Symbol.nonterminal (.pop γ q s)] (w_out.map Symbol.terminal) := by
          intro m hm γ q s q' aOpt push w' hpM hrest
          obtain ⟨q_end, v, n₁, n₂, w_lo, w_rem, hn, rfl, hlo, hrem⟩ :=
            nonEmptyReach_split_lower hrest
          obtain ⟨ms, ws, hch, hfor, rfl⟩ :=
            hpeel_ne (v ++ push (Fin.last k)) n₂ q_end s w_rem hrem
          obtain ⟨ws', hpar_ws, hfor_cfg'⟩ := hlift_for (by omega : n₂ < n) hfor
          obtain ⟨z', hz'_lang, hα', hδ'⟩ :=
            epochMPDA_lang_complete (M := M) (initTop := some (Fin.last k, γ))
              (q₀ := q) (r := s) hpM hlo hch
          have hz_im : parikh z' ∈ parikhImage (Acceptor.language (DPop γ q s)) := by
            rw [← letterEquivalent_iff.mp (hDPop_le γ q s), mem_parikhImage]
            exact ⟨z', hz'_lang, rfl⟩
          obtain ⟨z, hz_acc, hz_par⟩ := mem_parikhImage.mp hz_im
          have hz_perm : z'.Perm z := perm_of_parikh_eq hz_par.symm
          have hα_perm : (symAlpha z').Perm (symAlpha z) := hz_perm.filterMap _
          have hδ_perm : (symDelta z').Perm (symDelta z) := hz_perm.filterMap _
          obtain ⟨ws'', hws_perm, hfor_z⟩ :=
            exists_forall2_of_perm (hδ'.trans hδ_perm) hfor_cfg'
          obtain ⟨w₁', hder1, hpar1⟩ :=
            hdfaPop_build γ q s z (DPop γ q s).start hz_acc ws'' hfor_z
          have hrule : G.Derives [Symbol.nonterminal (.pop γ q s)]
              [Symbol.nonterminal (.dfaPop γ q s (DPop γ q s).start)] :=
            cfgDerives_rule (G := G) (by
              unfold G combCFG; dsimp only
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_right _
                    (Finset.mem_image.mpr ⟨(γ, q, s), Finset.mem_univ _, rfl⟩))))))))
          refine ⟨w₁', ?_, hrule.trans hder1⟩
          cases aOpt with
          | none =>
            dsimp only at hα'
            rw [hpar1, parikh_append, ← parikh_flatten_of_perm hws_perm, hpar_ws,
              ← parikh_eq_of_perm hα_perm, hα']
          | some a =>
            dsimp only at hα'
            rw [hpar1, parikh_cons a (w_lo ++ ws.flatten), parikh_append,
              ← parikh_flatten_of_perm hws_perm, hpar_ws, ← parikh_eq_of_perm hα_perm, hα',
              parikh_cons a w_lo]
            abel
        constructor
        · intro q s w hr
          cases hr with
          | refl =>
            exact ⟨[], rfl, cfgDerives_rule (G := G) (by
              unfold G combCFG; dsimp only
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩)))))))))⟩
          | @stepEps m _ _ _ q' lo' hi' _ _ hs hrest =>
            rcases step_cases_snoc hs with ⟨_, _, push, hpM, rfl, rfl⟩ | hne
            · exact hemp_step (Nat.lt_succ_self m) hpM hrest
            · cases hne with | lower _ htop _ => cases htop
          | @stepChar m _ _ _ q' lo' hi' _ a w' hs hrest =>
            rcases step_cases_snoc hs with ⟨_, _, push, hpM, rfl, rfl⟩ | hne
            · exact hemp_step (Nat.lt_succ_self m) hpM hrest
            · cases hne with | lower _ htop _ => cases htop
        · intro γ q s w hr
          cases hr with
          | @stepEps m _ _ _ _ hs hrest =>
            cases hs with
            | lower _ htop _ => cases htop
            | @last _ q' _ _ _ push hpM =>
              simp only [List.append_nil] at hrest
              exact hpop_step (Nat.lt_succ_self m) hpM hrest
          | @stepChar m _ _ _ a w' hs hrest =>
            cases hs with
            | lower _ htop _ => cases htop
            | @last _ q' _ _ _ push hpM =>
              simp only [List.append_nil] at hrest
              exact hpop_step (Nat.lt_succ_self m) hpM hrest
    -- Conclude letter-equivalence between `mpdaEmptyLang M q₀ q_f` and `G.language`.
    have hpar_eq : parikhImage (mpdaEmptyLang M q₀ q_f) = parikhImage G.language := by
      ext v
      rw [mem_parikhImage, mem_parikhImage]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [mem_mpdaEmptyLang_iff, ← mpdaSnoc_empty, reach_iff_exists_reachN] at hw
        obtain ⟨n, hN⟩ := hw
        obtain ⟨w', hpar, hder⟩ := (hcomp n).1 q₀ q_f w hN
        exact ⟨w', hder, hpar⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨n, htl⟩ := cfgTree_of_derives hw
        cases htl with
        | @consNT m₁ m₂ _ _ w₁ w₂ htr hnil =>
          cases hnil
          simp only [List.append_nil]
          obtain ⟨w', m', hpar, hN⟩ := (hsound m₁).1 q₀ q_f w₁ htr
          refine ⟨w', ?_, hpar⟩
          rw [mem_mpdaEmptyLang_iff, ← mpdaSnoc_empty, reach_iff_exists_reachN]
          exact ⟨m', hN⟩
    have hcfg_sem : IsSemilinear G.language :=
      isSemilinear_of_isContextFree ⟨G, rfl⟩
    exact hcfg_sem.of_letterEquivalent (letterEquivalent_iff.mpr hpar_eq)

/-- Every language accepted by an ordered multi-pushdown automaton is semilinear. -/
theorem isSemilinear_of_mpda {α : Type} [Finite α] {k : ℕ} {Q Γ : Type} [Finite Q] [Finite Γ]
    (M : OrderedMPDA Q Γ α k) : IsSemilinear M.lang := by
  classical
  have h := isSemilinear_mpdaEmptyLang k (drainMPDA M) (some M.start) none
  rwa [drainMPDA_emptyLang_eq_lang] at h

/-- `mpdaFamily` is a semilinear family of languages (Breveglieri et al. 1996,
`main.tex:460, 467`). -/
theorem isSemilinearFamily_mpdaFamily : IsSemilinearFamily mpdaFamily := by
  rw [isSemilinearFamily_iff]
  intro α _ L hL
  rcases mem_mpdaFamily_iff.mp hL with ⟨k, Q, Γ, _, _, M, rfl⟩
  exact isSemilinear_of_mpda M

end Semilinearity

end Papers.arxiv_2212_01301
