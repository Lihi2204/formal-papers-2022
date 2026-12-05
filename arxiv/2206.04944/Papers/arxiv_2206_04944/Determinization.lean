module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Almeida, "A Report on Achieving
   Complete Regular-Expression Matching using Mealy Machines", arXiv:2206.04944,
   https://arxiv.org/abs/2206.04944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Automata.EpsilonNA.OfRegularExpression
public import Papers.arxiv_2206_04944.Defs

import Mathlib.Basic.Finite.Set

/-!
# Thompson FSTs and Transducer Determinization (`subsetT`)

Formalizes Sections 3.1 and 3.2 of Ricardo Almeida, *"A Report on Achieving Complete
Regular-Expression Matching using Mealy Machines"* (`arXiv:2206.04944`):

* Behaviour congruence from language equality (`patternBehaviour_congr_matches'`, Section 3.1).
* Thompson's FST `thompsonFST e` built directly on top of Cslib's `RegularExpression.toEpsilonNA`,
  together with exact characterizations of its behaviour for `ZeroFree` and `OutputAccepting`
  pattern regular expressions (`thompsonFST_behaviour_eq_prefixPatternBehaviour`,
  `thompsonFST_behaviour_eq_patternBehaviour`).
* Impossibility of determinizing FSTs that emit outputs before reading any input
  (`not_exists_mealy_equiv_of_behaviour_nil_nonempty`, Section 3.2).
* The transducer subset construction `subsetT` (with reachable macrostate set `SubsetTState M`
  and reachable nonempty output alphabet `SubsetTOut M`) and **Proposition 3.1**: `prop_subsetT`.
-/

public section

namespace Papers.arxiv_2206_04944

open Cslib Cslib.Automata

universe u v w

/-! ## Section 3.1: Pattern Regexp Behaviour and Thompson's FST -/

/-- Equal languages imply equal pattern behaviours (Section 3.1, "not vice-versa"). -/
theorem patternBehaviour_congr_matches' {α : Type v} {Γ : Type w}
    {e₁ e₂ : RegularExpression (PatternAlphabet α Γ)}
    (h : e₁.matches' = e₂.matches') :
    patternBehaviour e₁ = patternBehaviour e₂ := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp only [patternBehaviour_nil]
  | append_singleton w σ _ =>
    simp only [patternBehaviour_append_singleton, h]

/-- Equal languages imply equal prefix-output behaviours. -/
theorem prefixPatternBehaviour_congr_matches' {α : Type v} {Γ : Type w}
    {e₁ e₂ : RegularExpression (PatternAlphabet α Γ)}
    (h : e₁.matches' = e₂.matches') :
    prefixPatternBehaviour e₁ = prefixPatternBehaviour e₂ := by
  funext w
  induction w using List.reverseRecOn with
  | nil => simp only [prefixPatternBehaviour_nil]
  | append_singleton w σ _ =>
    simp only [prefixPatternBehaviour_append_singleton, h]

/-- The exact behaviour `B(e)` is always contained in the prefix-output behaviour. -/
theorem patternBehaviour_subset_prefixPatternBehaviour {α : Type v} {Γ : Type w}
    (e : RegularExpression (PatternAlphabet α Γ)) (w : List α) :
    patternBehaviour e w ⊆ prefixPatternBehaviour e w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [patternBehaviour_nil, prefixPatternBehaviour_nil]
  | append_singleton w σ _ =>
    intro γ hγ
    rw [mem_patternBehaviour_append_singleton] at hγ
    rw [mem_prefixPatternBehaviour_append_singleton]
    obtain ⟨u, hu, hmem⟩ := hγ
    exact ⟨u, [], hu, by simpa using hmem⟩

/-- For any `OutputAccepting` pattern regexp, the prefix-output behaviour coincides with
Definition 3.1's `patternBehaviour`. -/
theorem prefixPatternBehaviour_eq_patternBehaviour {α : Type v} {Γ : Type w}
    {e : RegularExpression (PatternAlphabet α Γ)} (he : OutputAccepting e) :
    prefixPatternBehaviour e = patternBehaviour e := by
  funext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [prefixPatternBehaviour_nil, patternBehaviour_nil]
  | append_singleton w σ _ =>
    apply Set.Subset.antisymm _ (patternBehaviour_subset_prefixPatternBehaviour e _)
    intro γ hγ
    rw [mem_prefixPatternBehaviour_append_singleton] at hγ
    rw [mem_patternBehaviour_append_singleton]
    obtain ⟨u, v, hu, hmem⟩ := hγ
    exact ⟨u, hu, he.truncate hmem⟩

/-- Thompson's FST for a pattern regular expression `e`, constructed from Cslib's Thompson
`εNA` (`RegularExpression.toEpsilonNA e`) by relabelling each `(σ, o)`-transition as input `σ`
with output `o` and keeping `ε`-transitions output-free (Section 3.1). -/
def thompsonFST {α : Type v} {Γ : Type w}
    (e : RegularExpression (PatternAlphabet α Γ)) : FST e.State α Γ where
  start := e.toEpsilonNA.start
  accept := e.toEpsilonNA.accept
  trans p a o q :=
    match a with
    | none => o = none ∧ e.toEpsilonNA.Tr p none q
    | some σ => e.toEpsilonNA.Tr p (some (σ, o)) q

/-- Thompson's FST has no output-emitting `ε`-transitions, so `B(thompsonFST e)([]) = ∅`. -/
theorem thompsonFST_stateBehaviour_nil {α : Type v} {Γ : Type w}
    (e : RegularExpression (PatternAlphabet α Γ)) (p : e.State) :
    (thompsonFST e).stateBehaviour p [] = ∅ := by
  ext γ
  simp only [FST.stateBehaviour_nil, FST.mem_epsOutputs_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, _, _, _, htr⟩
  exact Option.some_ne_none γ htr.1

/-- Thompson's FST emits no outputs before any input symbol is read. -/
@[simp]
theorem thompsonFST_behaviour_nil {α : Type v} {Γ : Type w}
    (e : RegularExpression (PatternAlphabet α Γ)) :
    (thompsonFST e).behaviour [] = ∅ := by
  ext γ
  simp only [FST.mem_behaviour_iff, thompsonFST_stateBehaviour_nil, Set.mem_empty_iff_false,
    and_false, exists_false]

private lemma toEpsilonNA_start_nonempty {α : Type*} {e : RegularExpression α}
    (he : ZeroFree e) : e.toEpsilonNA.start.Nonempty := by
  induction he with
  | epsilon => exact ⟨(), Set.mem_singleton _⟩
  | char _ => exact ⟨false, Set.mem_singleton _⟩
  | plus _ _ _ _ => exact ⟨.inl false, Set.mem_singleton _⟩
  | comp _ _ ih₁ _ =>
    obtain ⟨s, hs⟩ := ih₁
    exact ⟨.inl s, Set.mem_image_of_mem _ hs⟩
  | star _ _ => exact ⟨.inl (), Set.mem_singleton _⟩

private lemma toEpsilonNA_coaccessible {α : Type*} {e : RegularExpression α}
    (he : ZeroFree e) (s : e.State) :
    ∃ t ∈ e.toEpsilonNA.accept, ∃ μs : List (Option α), e.toEpsilonNA.MTr s μs t := by
  induction he with
  | epsilon =>
    exact ⟨(), Set.mem_singleton _, [], .refl⟩
  | char a =>
    cases s with
    | false =>
      exact ⟨true, Set.mem_singleton _, [some a], .single _ ⟨rfl, rfl, rfl⟩⟩
    | true =>
      exact ⟨true, Set.mem_singleton _, [], .refl⟩
  | @plus P Q hP _ ihP ihQ =>
    have hinr : LTS.IsSimulationMap
        (εNA.FinAcc.sum P.toEpsilonNA Q.toEpsilonNA).toLTS
        (εNA.FinAcc.sum P.toEpsilonNA Q.toEpsilonNA).toSingleStartAccept.toLTS Sum.inr :=
      fun _ _ _ ↦ εNA.FinAcc.toSingleStartAccept_tr_inr_inr.mpr
    rcases s with (_ | _) | (sP | sQ)
    · obtain ⟨s₀, hs₀⟩ := toEpsilonNA_start_nonempty hP
      obtain ⟨t, ht, μs, hrun⟩ := ihP s₀
      have hsum : (εNA.FinAcc.sum P.toEpsilonNA Q.toEpsilonNA).MTr (.inl s₀) μs (.inl t) :=
        LTS.unionSum_mTr_inl_iff.mpr hrun
      refine ⟨.inl true, Set.mem_singleton _, none :: (μs ++ [none]), ?_⟩
      exact .stepL
        (εNA.FinAcc.toSingleStartAccept_tr_start
          (Set.mem_union_left _ (Set.mem_image_of_mem _ hs₀)))
        ((hinr.sim_trace hsum).comp _
          (.single _ (εNA.FinAcc.toSingleStartAccept_tr_accept
            (Set.mem_union_left _ (Set.mem_image_of_mem _ ht)))))
    · exact ⟨.inl true, Set.mem_singleton _, [], .refl⟩
    · obtain ⟨t, ht, μs, hrun⟩ := ihP sP
      have hsum : (εNA.FinAcc.sum P.toEpsilonNA Q.toEpsilonNA).MTr (.inl sP) μs (.inl t) :=
        LTS.unionSum_mTr_inl_iff.mpr hrun
      refine ⟨.inl true, Set.mem_singleton _, μs ++ [none], ?_⟩
      exact (hinr.sim_trace hsum).comp _
        (.single _ (εNA.FinAcc.toSingleStartAccept_tr_accept
          (Set.mem_union_left _ (Set.mem_image_of_mem _ ht))))
    · obtain ⟨t, ht, μs, hrun⟩ := ihQ sQ
      have hsum : (εNA.FinAcc.sum P.toEpsilonNA Q.toEpsilonNA).MTr (.inr sQ) μs (.inr t) :=
        LTS.unionSum_mTr_inr_iff.mpr hrun
      refine ⟨.inl true, Set.mem_singleton _, μs ++ [none], ?_⟩
      exact (hinr.sim_trace hsum).comp _
        (.single _ (εNA.FinAcc.toSingleStartAccept_tr_accept
          (Set.mem_union_right _ (Set.mem_image_of_mem _ ht))))
  | @comp P Q _ hQ ihP ihQ =>
    have hinl : LTS.IsSimulationMap
        P.toEpsilonNA.toLTS (εNA.FinAcc.concat P.toEpsilonNA Q.toEpsilonNA).toLTS Sum.inl :=
      fun _ _ _ ↦ εNA.FinAcc.ConcatTr.left
    have hinr : LTS.IsSimulationMap
        Q.toEpsilonNA.toLTS (εNA.FinAcc.concat P.toEpsilonNA Q.toEpsilonNA).toLTS Sum.inr :=
      fun _ _ _ ↦ εNA.FinAcc.ConcatTr.right
    rcases s with sP | sQ
    · obtain ⟨tP, htP, μs₁, hrun₁⟩ := ihP sP
      obtain ⟨sQ₀, hsQ₀⟩ := toEpsilonNA_start_nonempty hQ
      obtain ⟨tQ, htQ, μs₂, hrun₂⟩ := ihQ sQ₀
      refine ⟨.inr tQ, Set.mem_image_of_mem _ htQ, μs₁ ++ none :: μs₂, ?_⟩
      exact (hinl.sim_trace hrun₁).comp _
        (.stepL (εNA.FinAcc.ConcatTr.bridge htP hsQ₀) (hinr.sim_trace hrun₂))
    · obtain ⟨tQ, htQ, μs₂, hrun₂⟩ := ihQ sQ
      exact ⟨.inr tQ, Set.mem_image_of_mem _ htQ, μs₂, hinr.sim_trace hrun₂⟩
  | @star P _ ihP =>
    rcases s with ⟨⟩ | sP
    · exact ⟨.inl (), Set.mem_singleton _, [], .refl⟩
    · obtain ⟨tP, htP, μs, hrun⟩ := ihP sP
      have hinr : LTS.IsSimulationMap
          P.toEpsilonNA.toLTS (εNA.FinAcc.star P.toEpsilonNA).toLTS Sum.inr :=
        fun _ _ _ ↦ εNA.FinAcc.StarTr.inner
      refine ⟨.inl (), Set.mem_singleton _, μs ++ [none], ?_⟩
      exact (hinr.sim_trace hrun).comp _ (.single _ (εNA.FinAcc.StarTr.exit htP))

private lemma mTr_split_append {S L : Type*} {lts : LTS S L}
    {s t : S} {μs₁ μs₂ : List L} (h : lts.MTr s (μs₁ ++ μs₂) t) :
    ∃ m : S, lts.MTr s μs₁ m ∧ lts.MTr m μs₂ t := by
  induction μs₁ generalizing s with
  | nil => exact ⟨s, .refl, h⟩
  | cons μ μs₁ ih =>
    obtain ⟨y, htr, h'⟩ := LTS.MTr.cons_iff.mp h
    obtain ⟨m, h₁, h₂⟩ := ih h'
    exact ⟨m, .stepL htr h₁, h₂⟩

private lemma reduceOption_eq_append_singleton {α : Type*}
    {μs : List (Option α)} {u : List α} {a : α}
    (h : μs.reduceOption = u ++ [a]) :
    ∃ μs₁ μs₂ : List (Option α),
      μs = μs₁ ++ some a :: μs₂ ∧ μs₁.reduceOption = u ∧ μs₂.reduceOption = [] := by
  induction μs using List.reverseRecOn with
  | nil => simp at h
  | append_singleton μs μ ih =>
    cases μ with
    | none =>
      simp only [List.reduceOption_append, List.reduceOption_cons_of_none, List.reduceOption_nil,
        List.append_nil] at h
      obtain ⟨μs₁, μs₂, rfl, h₁, h₂⟩ := ih h
      refine ⟨μs₁, μs₂ ++ [none], by simp, h₁, ?_⟩
      simp [List.reduceOption_append, h₂]
    | some b =>
      simp only [List.reduceOption_append, List.reduceOption_cons_of_some, List.reduceOption_nil]
        at h
      have hu : μs.reduceOption = u := List.append_inj_left' h rfl
      have hba : b = a := List.cons.inj (List.append_inj_right' h rfl) |>.1
      subst hba
      exact ⟨μs, [], by simp, hu, rfl⟩

private lemma reduceOption_eq_append_cons {α : Type*}
    {μs : List (Option α)} {u v : List α} {a : α}
    (h : μs.reduceOption = u ++ a :: v) :
    ∃ μs₁ μs₂ : List (Option α),
      μs = μs₁ ++ some a :: μs₂ ∧ μs₁.reduceOption = u := by
  induction μs generalizing u with
  | nil => simp at h
  | cons μ μs ih =>
    cases μ with
    | none =>
      simp only [List.reduceOption_cons_of_none] at h
      obtain ⟨μs₁, μs₂, rfl, h₁⟩ := ih h
      exact ⟨none :: μs₁, μs₂, rfl, h₁⟩
    | some x =>
      simp only [List.reduceOption_cons_of_some] at h
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h
        obtain ⟨rfl, _⟩ := h
        exact ⟨[], μs, rfl, rfl⟩
      | cons b u' =>
        simp only [List.cons_append, List.cons.injEq] at h
        obtain ⟨rfl, hrest⟩ := h
        obtain ⟨μs₁, μs₂, rfl, h₁⟩ := ih hrest
        exact ⟨some x :: μs₁, μs₂, rfl, by simp [h₁]⟩

private lemma mem_thompsonFST_epsClosure_iff {α : Type v} {Γ : Type w}
    (e : RegularExpression (PatternAlphabet α Γ)) {p q : e.State} :
    q ∈ (thompsonFST e).epsClosure {p} ↔
      ∃ μs : List (Option (PatternAlphabet α Γ)),
        μs.reduceOption = [] ∧ e.toEpsilonNA.MTr p μs q := by
  constructor
  · intro hq
    refine (thompsonFST e).epsClosure_induction
      (motive := fun q ↦ ∃ μs : List (Option (PatternAlphabet α Γ)),
        μs.reduceOption = [] ∧ e.toEpsilonNA.MTr p μs q) ?_ ?_ hq
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      exact ⟨[], rfl, .refl⟩
    · intro x y hyx _ ih
      obtain ⟨μs, hred, hrun⟩ := ih
      obtain ⟨o, _, htr⟩ := hyx
      refine ⟨μs ++ [none], ?_, hrun.comp _ (.single _ htr)⟩
      simp [List.reduceOption_append, hred]
  · rintro ⟨μs, hred, hrun⟩
    induction μs generalizing p with
    | nil =>
      cases hrun
      exact (thompsonFST e).subset_epsClosure _ (Set.mem_singleton _)
    | cons μ μs ih =>
      cases μ with
      | some x => simp at hred
      | none =>
        simp only [List.reduceOption_cons_of_none] at hred
        obtain ⟨y, htr, h'⟩ := LTS.MTr.cons_iff.mp hrun
        have hy : y ∈ (thompsonFST e).epsClosure {p} :=
          (thompsonFST e).mem_epsClosure_of_trans
            ((thompsonFST e).subset_epsClosure {p} (Set.mem_singleton p)) ⟨rfl, htr⟩
        have hq : q ∈ (thompsonFST e).epsClosure {y} := ih hred h'
        have hsub : (thompsonFST e).epsClosure {y} ⊆ (thompsonFST e).epsClosure {p} := by
          have := (thompsonFST e).epsClosure_mono (Set.singleton_subset_iff.mpr hy)
          rwa [(thompsonFST e).epsClosure_idem] at this
        exact hsub hq

private lemma mem_thompsonFST_evalFrom_iff {α : Type v} {Γ : Type w}
    (e : RegularExpression (PatternAlphabet α Γ)) {p q : e.State} {w : List α} :
    q ∈ (thompsonFST e).evalFrom {p} w ↔
      ∃ μs : List (Option (PatternAlphabet α Γ)),
        inputProj μs.reduceOption = w ∧ e.toEpsilonNA.MTr p μs q := by
  induction w using List.reverseRecOn generalizing q with
  | nil =>
    rw [FST.evalFrom_nil, mem_thompsonFST_epsClosure_iff]
    constructor
    · rintro ⟨μs, hred, hrun⟩
      exact ⟨μs, by simp [hred], hrun⟩
    · rintro ⟨μs, hproj, hrun⟩
      exact ⟨μs, inputProj_eq_nil_iff.mp hproj, hrun⟩
  | append_singleton w σ ih =>
    rw [FST.evalFrom_append_singleton, FST.mem_stepSet_iff]
    constructor
    · rintro ⟨s, hs, r, ⟨o, htr⟩, hqr⟩
      obtain ⟨μs₁, hproj₁, hrun₁⟩ := (ih (q := s)).mp hs
      obtain ⟨μs₂, hred₂, hrun₂⟩ := (mem_thompsonFST_epsClosure_iff e).mp hqr
      refine ⟨μs₁ ++ some (σ, o) :: μs₂, ?_, hrun₁.comp _ (.stepL htr hrun₂)⟩
      simp [List.reduceOption_append, hred₂, hproj₁]
    · rintro ⟨μs, hproj, hrun⟩
      have hlen : μs.reduceOption ≠ [] := by
        intro h0
        simp [h0] at hproj
      obtain ⟨u, ⟨σ', o⟩, hu⟩ : ∃ u a, μs.reduceOption = u ++ [a] := by
        induction hred : μs.reduceOption using List.reverseRecOn with
        | nil => exact (hlen hred).elim
        | append_singleton u a _ => exact ⟨u, a, rfl⟩
      have hproj' : inputProj u ++ [σ'] = w ++ [σ] := by
        simpa [hu] using hproj
      have hproj_u : inputProj u = w := List.append_inj_left' hproj' rfl
      have hσ : σ' = σ := List.cons.inj (List.append_inj_right' hproj' rfl) |>.1
      subst hσ
      obtain ⟨μs₁, μs₂, rfl, hred₁, hred₂⟩ := reduceOption_eq_append_singleton hu
      obtain ⟨s, hrun₁, hrun₂'⟩ := mTr_split_append hrun
      obtain ⟨r, htr, hrun₂⟩ := LTS.MTr.cons_iff.mp hrun₂'
      refine ⟨s, (ih (q := s)).mpr ⟨μs₁, by rw [hred₁, hproj_u], hrun₁⟩,
        r, ⟨o, htr⟩, (mem_thompsonFST_epsClosure_iff e).mpr ⟨μs₂, hred₂, hrun₂⟩⟩

/-- Every output emitted by `patternBehaviour e` is also emitted by Thompson's FST
`thompsonFST e` (unconditionally for any regular expression `e`). -/
theorem patternBehaviour_subset_thompsonFST_behaviour {α : Type v} {Γ : Type w}
    (e : RegularExpression (PatternAlphabet α Γ)) (w : List α) :
    patternBehaviour e w ⊆ (thompsonFST e).behaviour w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [patternBehaviour_nil, thompsonFST_behaviour_nil]
  | append_singleton w σ _ =>
    intro γ hγ
    rw [mem_patternBehaviour_append_singleton] at hγ
    obtain ⟨u, hu, hmem⟩ := hγ
    rw [← RegularExpression.language_toEpsilonNA, εNA.FinAcc.mem_language_iff] at hmem
    obtain ⟨s₀, hs₀, t, _, μs, hred, hrun⟩ := hmem
    obtain ⟨μs₁, μs₂, rfl, hred₁, _⟩ := reduceOption_eq_append_singleton hred
    obtain ⟨q, hrun₁, hrun₂'⟩ := mTr_split_append hrun
    obtain ⟨r, htr, _⟩ := LTS.MTr.cons_iff.mp hrun₂'
    rw [FST.mem_behaviour_iff]
    refine ⟨s₀, hs₀, ?_⟩
    rw [FST.stateBehaviour_append_singleton, Set.mem_ofPred_eq]
    refine ⟨some γ, q, r,
      (mem_thompsonFST_evalFrom_iff e).mpr ⟨μs₁, by rw [hred₁, hu], hrun₁⟩,
      htr, Or.inl rfl⟩

/-- Exact characterization of Thompson's FST behaviour on any `ZeroFree` pattern regular
expression: `(thompsonFST e).behaviour = prefixPatternBehaviour e`. -/
theorem thompsonFST_behaviour_eq_prefixPatternBehaviour {α : Type v} {Γ : Type w}
    {e : RegularExpression (PatternAlphabet α Γ)} (he : ZeroFree e) :
    (thompsonFST e).behaviour = prefixPatternBehaviour e := by
  funext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [thompsonFST_behaviour_nil, prefixPatternBehaviour_nil]
  | append_singleton w σ _ =>
    ext γ
    rw [FST.mem_behaviour_iff, mem_prefixPatternBehaviour_append_singleton]
    constructor
    · rintro ⟨s₀, hs₀, hγ⟩
      rw [FST.stateBehaviour_append_singleton, Set.mem_ofPred_eq] at hγ
      obtain ⟨o, q, r, hq, htr, ho | hnil⟩ := hγ
      · subst ho
        obtain ⟨μs₁, hproj₁, hrun₁⟩ := (mem_thompsonFST_evalFrom_iff e).mp hq
        obtain ⟨t, ht, μs₂, hrun₂⟩ := toEpsilonNA_coaccessible he r
        have hmem : (μs₁ ++ some (σ, some γ) :: μs₂).reduceOption ∈ e.matches' := by
          rw [← RegularExpression.language_toEpsilonNA, εNA.FinAcc.mem_language_iff]
          exact ⟨s₀, hs₀, t, ht, μs₁ ++ some (σ, some γ) :: μs₂, rfl,
            hrun₁.comp _ (.stepL htr hrun₂)⟩
        refine ⟨μs₁.reduceOption, μs₂.reduceOption, hproj₁, ?_⟩
        simpa [List.reduceOption_append] using hmem
      · rw [thompsonFST_stateBehaviour_nil] at hnil
        exact hnil.elim
    · rintro ⟨u, v, hu, hmem⟩
      rw [← RegularExpression.language_toEpsilonNA, εNA.FinAcc.mem_language_iff] at hmem
      obtain ⟨s₀, hs₀, t, _, μs, hred, hrun⟩ := hmem
      have hred' : μs.reduceOption = u ++ (σ, some γ) :: v := by simpa using hred
      obtain ⟨μs₁, μs₂, rfl, hred₁⟩ := reduceOption_eq_append_cons hred'
      obtain ⟨q, hrun₁, hrun₂'⟩ := mTr_split_append hrun
      obtain ⟨r, htr, _⟩ := LTS.MTr.cons_iff.mp hrun₂'
      refine ⟨s₀, hs₀, ?_⟩
      rw [FST.stateBehaviour_append_singleton, Set.mem_ofPred_eq]
      exact ⟨some γ, q, r,
        (mem_thompsonFST_evalFrom_iff e).mpr ⟨μs₁, by rw [hred₁, hu], hrun₁⟩,
        htr, Or.inl rfl⟩

/-- For any `ZeroFree`, `OutputAccepting` pattern regular expression `e` (including all
end-marked patterns such as `e₁`, `e₂`, `e₃` in Table 1), Thompson's FST realizes Definition 3.1's
behaviour `patternBehaviour e` exactly. -/
theorem thompsonFST_behaviour_eq_patternBehaviour {α : Type v} {Γ : Type w}
    {e : RegularExpression (PatternAlphabet α Γ)}
    (he : ZeroFree e) (hoa : OutputAccepting e) :
    (thompsonFST e).behaviour = patternBehaviour e :=
  (thompsonFST_behaviour_eq_prefixPatternBehaviour he).trans
    (prefixPatternBehaviour_eq_patternBehaviour hoa)

/-! ## Section 3.2: Determinizing FSTs (`subsetT`) and Proposition 3.1 -/

/-- Section 3.2 remark: any FST that emits an output symbol before reading any input has no
equivalent Mealy machine (for any state space, output alphabet, and subset decoder). -/
theorem not_exists_mealy_equiv_of_behaviour_nil_nonempty
    {Q : Type u} {α : Type v} {Γ : Type w}
    (M : FST Q α Γ) (h_nil : (M.behaviour []).Nonempty)
    (Q' : Type*) (Λ : Type*) (N : CompleteMealyMachine Q' α Λ) (decode : Λ → Set Γ) :
    N.decodedBehaviour decode ≠ M.behaviour := by
  intro heq
  have h0 : N.decodedBehaviour decode [] = ∅ := N.decodedBehaviour_nil decode
  rw [heq] at h0
  exact h_nil.ne_empty h0

namespace FST

variable {Q : Type u} {α : Type v} {Γ : Type w}

/-- Combined output function `G(S, σ) = G_σ(S) ∪ G_ε(T(S, σ))` from Section 3.2. -/
def subsetTOutSet (M : FST Q α Γ) (S : Set Q) (σ : α) : Set Γ :=
  M.stepOutputs S σ ∪ M.epsOutputs (M.stepSet S σ)

theorem mem_subsetTOutSet_iff (M : FST Q α Γ) {S : Set Q} {σ : α} {γ : Γ} :
    γ ∈ M.subsetTOutSet S σ ↔
      γ ∈ M.stepOutputs S σ ∨ γ ∈ M.epsOutputs (M.stepSet S σ) := by rfl

/-- The reachable macrostate set `Q' ⊆ P(Q)` computed by `subsetT` starting from `i = ε(I)`. -/
abbrev SubsetTState (M : FST Q α Γ) : Type u :=
  { S : Set Q // ∃ w : List α, M.eval w = S }

/-- When `Q` is finite, the macrostate set `SubsetTState M` computed by `subsetT` is finite. -/
instance instFiniteSubsetTState [Finite Q] (M : FST Q α Γ) : Finite (SubsetTState M) :=
  Subtype.finite

/-- The output alphabet `Λ ⊆ P(Γ) \ {∅}` computed by `subsetT`: all nonempty output sets
`G(S, σ)` encountered on reachable macrostates `S ∈ Q'` and inputs `σ ∈ α`. -/
abbrev SubsetTOut (M : FST Q α Γ) : Type w :=
  { O : Set Γ // O.Nonempty ∧ ∃ (S : SubsetTState M) (σ : α), M.subsetTOutSet S.val σ = O }

/-- When `Γ` is finite, the output alphabet `SubsetTOut M` computed by `subsetT` is finite. -/
instance instFiniteSubsetTOut [Finite Γ] (M : FST Q α Γ) : Finite (SubsetTOut M) :=
  Subtype.finite

/-- The `subsetT` determinization algorithm (Section 3.2): builds the complete Mealy machine
`(Q', α, Λ, i, T, G)` on reachable macrostates `Q' = SubsetTState M` and nonempty output sets
`Λ = SubsetTOut M` (encoding `∅` as `none` = `ε`). -/
noncomputable def subsetT (M : FST Q α Γ) :
    CompleteMealyMachine (SubsetTState M) α (SubsetTOut M) where
  start := ⟨M.epsClosure M.start, ⟨[], M.eval_nil⟩⟩
  step S σ := ⟨M.stepSet S.val σ, by
    obtain ⟨w, hw⟩ := S.property
    exact ⟨w ++ [σ], by rw [M.eval_append_singleton, hw]⟩⟩
  out S σ :=
    @dite _ (M.subsetTOutSet S.val σ).Nonempty (Classical.propDecidable _)
      (fun h ↦ some ⟨M.subsetTOutSet S.val σ, h, S, σ, rfl⟩)
      (fun _ ↦ none)

@[simp]
theorem subsetT_eval_val (M : FST Q α Γ) (w : List α) :
    ((subsetT M).eval w).val = M.eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.eval_nil, M.eval_nil]
    rfl
  | append_singleton w σ ih =>
    rw [CompleteMealyMachine.eval_append_singleton, M.eval_append_singleton]
    change M.stepSet ((subsetT M).eval w).val σ = M.stepSet (M.eval w) σ
    rw [ih]

theorem subsetT_decodedBehaviour_append_singleton (M : FST Q α Γ) (w : List α) (σ : α) :
    (subsetT M).decodedBehaviour Subtype.val (w ++ [σ]) = M.subsetTOutSet (M.eval w) σ := by
  classical
  rw [CompleteMealyMachine.decodedBehaviour_append_singleton]
  have hout : (subsetT M).out ((subsetT M).eval w) σ =
      if h : (M.subsetTOutSet ((subsetT M).eval w).val σ).Nonempty then
        some ⟨M.subsetTOutSet ((subsetT M).eval w).val σ, h, (subsetT M).eval w, σ, rfl⟩
      else none := rfl
  rw [hout]
  split_ifs with h
  · exact congrArg (fun S ↦ M.subsetTOutSet S σ) (M.subsetT_eval_val w)
  · rw [M.subsetT_eval_val w] at h
    exact (Set.not_nonempty_iff_eq_empty.mp h).symm

/-- Key identity connecting `G_ε` on an `ε`-closed set with pointwise `stateBehaviour · []`. -/
theorem mem_epsOutputs_stepSet_iff (M : FST Q α Γ) {S : Set Q} {σ : α} {γ : Γ} :
    γ ∈ M.epsOutputs (M.stepSet S σ) ↔
      ∃ p ∈ S, ∃ r : Q, (∃ o : Option Γ, M.trans p (some σ) o r) ∧
        γ ∈ M.stateBehaviour r [] := by
  rw [mem_epsOutputs_iff]
  constructor
  · rintro ⟨x, hx, y, _, htr⟩
    obtain ⟨p, hp, r, hr, hxr⟩ := M.mem_stepSet_iff.mp hx
    refine ⟨p, hp, r, hr, ?_⟩
    rw [stateBehaviour_nil, mem_epsOutputs_iff]
    exact ⟨x, hxr, y, M.mem_epsClosure_of_trans hxr htr, htr⟩
  · rintro ⟨p, hp, r, hr, hγ⟩
    rw [stateBehaviour_nil, mem_epsOutputs_iff] at hγ
    obtain ⟨x, hxr, y, hyr, htr⟩ := hγ
    exact ⟨x, M.mem_stepSet_iff.mpr ⟨p, hp, r, hr, hxr⟩,
      y, M.mem_stepSet_iff.mpr ⟨p, hp, r, hr, hyr⟩, htr⟩

/-- Paper's Step 1 in the proof of Proposition 3.1: for any `S ⊆ Q` and `σ, σ' ∈ α`,
`G(T(S, σ), σ') = ⋃_{s ∈ S} ⋃_{p : s ⟶^σ p} B(p)(σ')`. -/
theorem subsetT_step1 (M : FST Q α Γ) (S : Set Q) (σ σ' : α) :
    M.subsetTOutSet (M.stepSet S σ) σ' =
      ⋃ s ∈ S, ⋃ p ∈ { r | ∃ o : Option Γ, M.trans s (some σ) o r },
        M.stateBehaviour p [σ'] := by
  ext γ
  simp only [subsetTOutSet, Set.mem_union, mem_stepOutputs_iff, mem_epsOutputs_stepSet_iff,
    Set.mem_iUnion, exists_prop, Set.mem_ofPred_eq]
  have hsing : ∀ p : Q, M.stateBehaviour p [σ'] =
      { γ' : Γ | ∃ (o : Option Γ) (q r : Q),
          q ∈ M.epsClosure {p} ∧ M.trans q (some σ') o r ∧
          (o = some γ' ∨ γ' ∈ M.stateBehaviour r []) } := by
    intro p
    simpa [M.evalFrom_nil] using M.stateBehaviour_append_singleton p [] σ'
  simp_rw [hsing, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨q, hq, r, htr⟩ | ⟨q, hq, r, ⟨o, htr⟩, hγ⟩)
    · obtain ⟨s, hs, p, hp, hqp⟩ := M.mem_stepSet_iff.mp hq
      exact ⟨s, hs, p, hp, some γ, q, r, hqp, htr, Or.inl rfl⟩
    · obtain ⟨s, hs, p, hp, hqp⟩ := M.mem_stepSet_iff.mp hq
      exact ⟨s, hs, p, hp, o, q, r, hqp, htr, Or.inr hγ⟩
  · rintro ⟨s, hs, p, hp, o, q, r, hqp, htr, ho | hγ⟩
    · subst ho
      exact Or.inl ⟨q, M.mem_stepSet_iff.mpr ⟨s, hs, p, hp, hqp⟩, r, htr⟩
    · exact Or.inr ⟨q, M.mem_stepSet_iff.mpr ⟨s, hs, p, hp, hqp⟩, r, ⟨o, htr⟩, hγ⟩

/-- General word-level identity (Steps 4–5 of the proof of Proposition 3.1): for any FST `M`,
any prefix `w`, and any final symbol `σ`, `G(M.eval w, σ) = B(M)(w ++ [σ])`. -/
theorem subsetTOutSet_eval_eq_behaviour (M : FST Q α Γ) (w : List α) (σ : α) :
    M.subsetTOutSet (M.eval w) σ = M.behaviour (w ++ [σ]) := by
  ext γ
  simp only [subsetTOutSet, Set.mem_union, mem_stepOutputs_iff, mem_epsOutputs_stepSet_iff,
    mem_behaviour_iff, stateBehaviour_append_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨q, hq, r, htr⟩ | ⟨q, hq, r, ⟨o, htr⟩, hγ⟩)
    · obtain ⟨s₀, hs₀, hqs⟩ := M.mem_eval_iff_exists.mp hq
      exact ⟨s₀, hs₀, some γ, q, r, hqs, htr, Or.inl rfl⟩
    · obtain ⟨s₀, hs₀, hqs⟩ := M.mem_eval_iff_exists.mp hq
      exact ⟨s₀, hs₀, o, q, r, hqs, htr, Or.inr hγ⟩
  · rintro ⟨s₀, hs₀, o, q, r, hqs, htr, ho | hγ⟩
    · subst ho
      exact Or.inl ⟨q, M.mem_eval_iff_exists.mpr ⟨s₀, hs₀, hqs⟩, r, htr⟩
    · exact Or.inr ⟨q, M.mem_eval_iff_exists.mpr ⟨s₀, hs₀, hqs⟩, r, ⟨o, htr⟩, hγ⟩

/-- Unconditional behaviour agreement of `subsetT` on all nonempty input words `w ≠ []`. -/
theorem subsetT_decodedBehaviour_of_ne_nil (M : FST Q α Γ) {w : List α} (hw : w ≠ []) :
    (subsetT M).decodedBehaviour Subtype.val w = M.behaviour w := by
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton u σ _ =>
    rw [M.subsetT_decodedBehaviour_append_singleton, M.subsetTOutSet_eval_eq_behaviour]

/-- **Proposition 3.1** (, set-valued form): for any FST `M` that emits no
outputs before reading any input (`M.behaviour [] = ∅`, standing assumption of Section 3.2),
`subsetT M` has the exact same behaviour `B(subsetT M) = B(M)`. -/
theorem subsetT_decodedBehaviour (M : FST Q α Γ) (h_nil : M.behaviour [] = ∅) :
    (subsetT M).decodedBehaviour Subtype.val = M.behaviour := by
  funext w
  by_cases hw : w = []
  · subst hw
    rw [CompleteMealyMachine.decodedBehaviour_nil, h_nil]
  · exact M.subsetT_decodedBehaviour_of_ne_nil hw

/-- **Proposition 3.1**: for any FST `M = (Q, α, Γ, I, F, δ)` that does
not emit outputs before any input is read (`M.behaviour [] = ∅`, Section 3.2 standing assumption),
the determinized Mealy machine `M' = subsetT M` satisfies `B_Γ(M') = B_Γ(M)`. -/
theorem prop_subsetT (M : FST Q α Γ) (h_nil : M.behaviour [] = ∅) :
    (subsetT M).decodedOutputBehaviour Subtype.val = M.outputBehaviour := by
  rw [← (subsetT M).toOutputBehaviour_decodedBehaviour Subtype.val (fun o ↦ o.property.1),
    M.subsetT_decodedBehaviour h_nil, M.outputBehaviour_eq_toOutputBehaviour]

end FST

end Papers.arxiv_2206_04944
