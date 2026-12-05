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

public import Papers.arxiv_2206_04944.Determinization
public import Papers.arxiv_2206_04944.Minimization

import Mathlib.Basic.Finite.Set

/-!
# Complete Regular-Expression Matching (`subsetTC`) and Input-Only Languages

Formalizes Section 3.4 of Ricardo Almeida, *"A Report on Achieving Complete Regular-Expression
Matching using Mealy Machines"* (`arXiv:2206.04944`):

* The `subsetTC` algorithm (`FST.subsetTC`), replacing `T(S, σ)` by
  `T'(S, σ) = T(S, σ) ∪ ε(I)`, with its suffix-union macrostate invariant
  (`FST.evalTC_eq_iUnion_suffixes`).
* Soundness and completeness of `subsetTC` for complete matching of any FST with
  `M.behaviour [] = ∅` (`FST.subsetTC_performsCompleteFSTMatching`) and optimality/uniqueness
  of the minimized machine `minComp (subsetTC M).toMealyMachine`
  (`FST.minComp_subsetTC_minimal_completeFSTMatching`).
* End-to-end complete matching theorems for pattern regular expressions via Thompson's FST
  (`subsetTC_thompsonFST_performsCompletePrefixMatching`,
  `subsetTC_thompsonFST_performsCompleteMatching`, and
  `minComp_subsetTC_thompsonFST_minimal_completeMatching`).
* "A note on languages over `Σ`" (Section 3.4): complete matching for input-only NFAs and
  regular expressions (`subsetNFATC`, `loopStartNFA`, `allCharsRegexp`, and their equivalence
  to `Σ* · L(e)`).
-/

public section

namespace Papers.arxiv_2206_04944

universe u v w u'

/-! ## The `subsetTC` Construction (Section 3.4) -/

namespace FST

variable {Q : Type u} {α : Type v} {Γ : Type w}

/-- The modified macrostate transition `T'(S, σ) = T(S, σ) ∪ ε(I)` of `subsetTC`. -/
def subsetTCStepSet (M : FST Q α Γ) (S : Set Q) (σ : α) : Set Q :=
  M.stepSet S σ ∪ M.epsClosure M.start

/-- Multi-step macrostate evaluation under `T'` starting from `i = ε(I)`. -/
def evalTC (M : FST Q α Γ) (w : List α) : Set Q :=
  List.foldl M.subsetTCStepSet (M.epsClosure M.start) w

@[simp]
theorem evalTC_nil (M : FST Q α Γ) :
    M.evalTC [] = M.epsClosure M.start := by rfl

@[simp]
theorem evalTC_append_singleton (M : FST Q α Γ) (w : List α) (σ : α) :
    M.evalTC (w ++ [σ]) = M.subsetTCStepSet (M.evalTC w) σ := by
  simp only [evalTC, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Key suffix-union invariant of `subsetTC`: after reading `w`, the macrostate `evalTC M w` is
precisely the union of `M.eval w''` over all suffixes `w''` of `w`. -/
theorem evalTC_eq_iUnion_suffixes (M : FST Q α Γ) (w : List α) :
    M.evalTC w = ⋃ (w' : List α), ⋃ (w'' : List α), ⋃ (_ : w = w' ++ w''), M.eval w'' := by
  induction w using List.reverseRecOn with
  | nil =>
    ext q
    simp only [evalTC_nil, Set.mem_iUnion, exists_prop]
    constructor
    · intro hq
      exact ⟨[], [], rfl, by rwa [M.eval_nil]⟩
    · rintro ⟨w', w'', hnil, hq⟩
      have hw'' : w'' = [] := (List.append_eq_nil_iff.mp hnil.symm).2
      subst hw''
      rwa [M.eval_nil] at hq
  | append_singleton w σ ih =>
    ext q
    rw [evalTC_append_singleton, subsetTCStepSet, Set.mem_union, ih, M.stepSet_iUnion]
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨w', hq⟩ | hinit)
      · rw [M.stepSet_iUnion] at hq
        obtain ⟨w'', hq⟩ := Set.mem_iUnion.mp hq
        rw [M.stepSet_iUnion] at hq
        obtain ⟨hw, hq⟩ := Set.mem_iUnion.mp hq
        refine ⟨w', w'' ++ [σ], by rw [hw, List.append_assoc], ?_⟩
        rwa [M.eval_append_singleton]
      · exact ⟨w ++ [σ], [], by simp, by rwa [M.eval_nil]⟩
    · rintro ⟨w', w'', heq, hq⟩
      induction w'' using List.reverseRecOn with
      | nil =>
        rw [M.eval_nil] at hq
        exact Or.inr hq
      | append_singleton u σ' _ =>
        rw [← List.append_assoc] at heq
        have hw : w = w' ++ u := List.append_inj_left' heq rfl
        have hσ : σ = σ' := (List.cons.inj (List.append_inj_right' heq rfl)).1
        subst hσ
        left
        refine ⟨w', ?_⟩
        rw [M.stepSet_iUnion]
        refine Set.mem_iUnion.mpr ⟨u, ?_⟩
        rw [M.stepSet_iUnion]
        refine Set.mem_iUnion.mpr ⟨hw, ?_⟩
        rwa [← M.eval_append_singleton]

/-- Combined output function `G'(S, σ) = G_σ(S) ∪ G_ε(T'(S, σ))` of `subsetTC`. -/
def subsetTCOutSet (M : FST Q α Γ) (S : Set Q) (σ : α) : Set Γ :=
  M.stepOutputs S σ ∪ M.epsOutputs (M.subsetTCStepSet S σ)

/-- Under the standing assumption `M.behaviour [] = ∅`, adding `ε(I)` to `T(S, σ)` introduces no
spurious `ε`-outputs, so `G'(S, σ) = G(S, σ)`. -/
theorem subsetTCOutSet_eq_subsetTOutSet (M : FST Q α Γ) (h_nil : M.behaviour [] = ∅)
    (S : Set Q) (σ : α) :
    M.subsetTCOutSet S σ = M.subsetTOutSet S σ := by
  ext γ
  rw [M.mem_subsetTOutSet_iff]
  simp only [subsetTCOutSet, Set.mem_union, subsetTCStepSet, mem_epsOutputs_iff]
  constructor
  · rintro (hstep | ⟨p, hp | hp, q, _, htr⟩)
    · exact Or.inl hstep
    · have hq : q ∈ M.stepSet S σ := by
        rw [← M.epsClosure_stepSet]
        exact M.mem_epsClosure_of_trans (by rwa [M.epsClosure_stepSet]) htr
      exact Or.inr ⟨p, hp, q, hq, htr⟩
    · exfalso
      obtain ⟨s₀, hs₀, hps⟩ := M.mem_epsClosure_iff_exists.mp hp
      have hγ : γ ∈ M.behaviour [] := by
        rw [M.mem_behaviour_iff]
        refine ⟨s₀, hs₀, ?_⟩
        rw [M.stateBehaviour_nil, M.mem_epsOutputs_iff]
        exact ⟨p, hps, q, M.mem_epsClosure_of_trans hps htr, htr⟩
      rw [h_nil] at hγ
      exact hγ
  · rintro (hstep | ⟨p, hp, q, hq, htr⟩)
    · exact Or.inl hstep
    · exact Or.inr ⟨p, Or.inl hp, q, Or.inl hq, htr⟩

/-- Reachable macrostates `Q'_TC ⊆ P(Q)` computed by `subsetTC`. -/
abbrev SubsetTCState (M : FST Q α Γ) : Type u :=
  { S : Set Q // ∃ w : List α, M.evalTC w = S }

/-- When `Q` is finite, `SubsetTCState M` is finite. -/
instance instFiniteSubsetTCState [Finite Q] (M : FST Q α Γ) : Finite (SubsetTCState M) :=
  Subtype.finite

/-- Output alphabet `Λ_TC ⊆ P(Γ) \ {∅}` computed by `subsetTC`. -/
abbrev SubsetTCOut (M : FST Q α Γ) : Type w :=
  { O : Set Γ // O.Nonempty ∧ ∃ (S : SubsetTCState M) (σ : α), M.subsetTCOutSet S.val σ = O }

/-- When `Γ` is finite, `SubsetTCOut M` is finite. -/
instance instFiniteSubsetTCOut [Finite Γ] (M : FST Q α Γ) : Finite (SubsetTCOut M) :=
  Subtype.finite

/-- The `subsetTC` algorithm (Section 3.4): constructs a complete Mealy machine directly from
an FST `M` by replacing `T(S, σ)` with `T'(S, σ) = T(S, σ) ∪ ε(I)`. -/
noncomputable def subsetTC (M : FST Q α Γ) :
    CompleteMealyMachine (SubsetTCState M) α (SubsetTCOut M) where
  start := ⟨M.epsClosure M.start, ⟨[], M.evalTC_nil⟩⟩
  step S σ := ⟨M.subsetTCStepSet S.val σ, by
    obtain ⟨w, hw⟩ := S.property
    exact ⟨w ++ [σ], by rw [M.evalTC_append_singleton, hw]⟩⟩
  out S σ :=
    @dite _ (M.subsetTCOutSet S.val σ).Nonempty (Classical.propDecidable _)
      (fun h ↦ some ⟨M.subsetTCOutSet S.val σ, h, S, σ, rfl⟩)
      (fun _ ↦ none)

@[simp]
theorem subsetTC_eval_val (M : FST Q α Γ) (w : List α) :
    ((subsetTC M).eval w).val = M.evalTC w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.eval_nil, M.evalTC_nil]
    rfl
  | append_singleton w σ ih =>
    rw [CompleteMealyMachine.eval_append_singleton, M.evalTC_append_singleton]
    change M.subsetTCStepSet ((subsetTC M).eval w).val σ = M.subsetTCStepSet (M.evalTC w) σ
    rw [ih]

theorem subsetTC_decodedBehaviour_append_singleton (M : FST Q α Γ) (w : List α) (σ : α) :
    (subsetTC M).decodedBehaviour Subtype.val (w ++ [σ]) = M.subsetTCOutSet (M.evalTC w) σ := by
  classical
  rw [CompleteMealyMachine.decodedBehaviour_append_singleton]
  have hout : (subsetTC M).out ((subsetTC M).eval w) σ =
      if h : (M.subsetTCOutSet ((subsetTC M).eval w).val σ).Nonempty then
        some ⟨M.subsetTCOutSet ((subsetTC M).eval w).val σ, h, (subsetTC M).eval w, σ, rfl⟩
      else none := rfl
  rw [hout]
  split_ifs with h
  · exact congrArg (fun S ↦ M.subsetTCOutSet S σ) (M.subsetTC_eval_val w)
  · rw [M.subsetTC_eval_val w] at h
    exact (Set.not_nonempty_iff_eq_empty.mp h).symm

/-- Soundness and completeness of `subsetTC` for any FST `M` with `M.behaviour [] = ∅`:
`subsetTC M` performs complete FST matching of `M`. -/
theorem subsetTC_performsCompleteFSTMatching (M : FST Q α Γ) (h_nil : M.behaviour [] = ∅) :
    PerformsCompleteFSTMatching M (subsetTC M) Subtype.val := by
  rw [performsCompleteFSTMatching_iff]
  intro w
  induction w using List.reverseRecOn with
  | nil =>
    ext γ
    rw [CompleteMealyMachine.decodedBehaviour_nil, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ h.elim, ?_⟩
    rintro ⟨w', w'', hnil, hγ⟩
    have hw'' : w'' = [] := (List.append_eq_nil_iff.mp hnil.symm).2
    rw [hw'', h_nil] at hγ
    exact hγ
  | append_singleton w σ _ =>
    rw [M.subsetTC_decodedBehaviour_append_singleton, M.subsetTCOutSet_eq_subsetTOutSet h_nil]
    ext γ
    rw [M.mem_subsetTOutSet_iff, mem_stepOutputs_iff, mem_epsOutputs_stepSet_iff,
      evalTC_eq_iUnion_suffixes, Set.mem_ofPred_eq]
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨p, ⟨w', w'', hw, hp⟩, q, htr⟩ | ⟨p, ⟨w', w'', hw, hp⟩, r, hr, hγ⟩)
      · refine ⟨w', w'' ++ [σ], by rw [hw, List.append_assoc], ?_⟩
        rw [← M.subsetTOutSet_eval_eq_behaviour, M.mem_subsetTOutSet_iff]
        exact Or.inl (M.mem_stepOutputs_iff.mpr ⟨p, hp, q, htr⟩)
      · refine ⟨w', w'' ++ [σ], by rw [hw, List.append_assoc], ?_⟩
        rw [← M.subsetTOutSet_eval_eq_behaviour, M.mem_subsetTOutSet_iff]
        exact Or.inr (M.mem_epsOutputs_stepSet_iff.mpr ⟨p, hp, r, hr, hγ⟩)
    · rintro ⟨w', w'', heq, hγ⟩
      induction w'' using List.reverseRecOn with
      | nil =>
        rw [h_nil] at hγ
        exact hγ.elim
      | append_singleton u σ' _ =>
        rw [← List.append_assoc] at heq
        have hw : w = w' ++ u := List.append_inj_left' heq rfl
        have hσ : σ = σ' := (List.cons.inj (List.append_inj_right' heq rfl)).1
        subst hσ
        rw [← M.subsetTOutSet_eval_eq_behaviour, M.mem_subsetTOutSet_iff] at hγ
        rcases hγ with hstep | heps
        · obtain ⟨p, hp, q, htr⟩ := M.mem_stepOutputs_iff.mp hstep
          exact Or.inl ⟨p, ⟨w', u, hw, hp⟩, q, htr⟩
        · obtain ⟨p, hp, r, hr, hγ'⟩ := M.mem_epsOutputs_stepSet_iff.mp heps
          exact Or.inr ⟨p, ⟨w', u, hw, hp⟩, r, hr, hγ'⟩

/-- Composing `subsetTC` with `minComp` produces the unique minimal complete Mealy machine
performing complete FST matching of `M`. -/
theorem minComp_subsetTC_minimal_completeFSTMatching [Finite Q]
    (M : FST Q α Γ) (h_nil : M.behaviour [] = ∅) :
    let Mtc := (subsetTC M).toMealyMachine
    let Mmin := Mtc.minComp
    Finite (MealyMachine.MinState Mtc) ∧
    PerformsCompleteFSTMatching M Mmin Subtype.val ∧
    (∀ {Q₂ : Type u'} [Finite Q₂] (N : CompleteMealyMachine Q₂ α (SubsetTCOut M)),
      N.outputBehaviour = Mtc.outputBehaviour →
      Nat.card (MealyMachine.MinState Mtc) ≤ Nat.card Q₂) ∧
    (∀ {Q₂ : Type u'} [Finite Q₂] (N : CompleteMealyMachine Q₂ α (SubsetTCOut M)),
      N.outputBehaviour = Mtc.outputBehaviour →
      Nat.card Q₂ = Nat.card (MealyMachine.MinState Mtc) →
      ∃ φ : CompleteMealyIso N Mmin, ∀ ψ : CompleteMealyIso N Mmin, ψ = φ) := by
  intro Mtc Mmin
  have hprop := Mtc.prop_correctnessMinimize
  refine ⟨hprop.1, ?_, hprop.2.2.1, hprop.2.2.2⟩
  rw [performsCompleteFSTMatching_iff]
  intro w
  have heq : Mmin.outputBehaviour = (subsetTC M).outputBehaviour :=
    hprop.2.1.trans (subsetTC M).toMealyMachine_outputBehaviour
  rw [CompleteMealyMachine.decodedBehaviour_eq_of_outputBehaviour_eq Subtype.val heq]
  exact (performsCompleteFSTMatching_iff.mp (M.subsetTC_performsCompleteFSTMatching h_nil)) w

end FST

/-! ## End-to-End Complete Regexp Matching Theorems (Section 3.4) -/

/-- For any `ZeroFree` pattern regular expression `e`, `subsetTC (thompsonFST e)` performs
complete prefix-output matching of `e` (including interior sub-patterns). -/
theorem subsetTC_thompsonFST_performsCompletePrefixMatching {α : Type v} {Γ : Type w}
    {e : RegularExpression (PatternAlphabet α Γ)} (he : ZeroFree e) :
    PerformsCompletePrefixMatching e (thompsonFST e).subsetTC Subtype.val := by
  rw [performsCompletePrefixMatching_iff]
  intro w
  have h := performsCompleteFSTMatching_iff.mp
    ((thompsonFST e).subsetTC_performsCompleteFSTMatching (thompsonFST_behaviour_nil e)) w
  rwa [thompsonFST_behaviour_eq_prefixPatternBehaviour he] at h

/-- For any `ZeroFree`, `OutputAccepting` pattern regular expression `e`, `subsetTC (thompsonFST e)`
performs complete regular-expression matching of `e` in the exact sense of Definition 3.3. -/
theorem subsetTC_thompsonFST_performsCompleteMatching {α : Type v} {Γ : Type w}
    {e : RegularExpression (PatternAlphabet α Γ)} (he : ZeroFree e) (hoa : OutputAccepting e) :
    PerformsCompleteMatching e (thompsonFST e).subsetTC Subtype.val := by
  rw [performsCompleteMatching_iff]
  intro w
  have h := performsCompleteFSTMatching_iff.mp
    ((thompsonFST e).subsetTC_performsCompleteFSTMatching (thompsonFST_behaviour_nil e)) w
  rwa [thompsonFST_behaviour_eq_patternBehaviour he hoa] at h

/-- Full pipeline theorem (`e ↦ thompsonFST e ↦ subsetTC ↦ minComp`): for any `ZeroFree`,
`OutputAccepting` pattern regular expression `e`, `minComp (subsetTC (thompsonFST e))` is a
finite complete Mealy machine performing complete regular-expression matching of `e`
(Definition 3.3) that achieves the minimum number of states and is unique up to unique
isomorphism. -/
theorem minComp_subsetTC_thompsonFST_minimal_completeMatching {α : Type v} {Γ : Type w}
    {e : RegularExpression (PatternAlphabet α Γ)} (he : ZeroFree e) (hoa : OutputAccepting e) :
    let Mtc := (thompsonFST e).subsetTC.toMealyMachine
    let Mmin := Mtc.minComp
    Finite (MealyMachine.MinState Mtc) ∧
    PerformsCompleteMatching e Mmin Subtype.val ∧
    (∀ {Q₂ : Type u'} [Finite Q₂]
      (N : CompleteMealyMachine Q₂ α (FST.SubsetTCOut (thompsonFST e))),
      N.outputBehaviour = Mtc.outputBehaviour →
      Nat.card (MealyMachine.MinState Mtc) ≤ Nat.card Q₂) ∧
    (∀ {Q₂ : Type u'} [Finite Q₂]
      (N : CompleteMealyMachine Q₂ α (FST.SubsetTCOut (thompsonFST e))),
      N.outputBehaviour = Mtc.outputBehaviour →
      Nat.card Q₂ = Nat.card (MealyMachine.MinState Mtc) →
      ∃ φ : CompleteMealyIso N Mmin, ∀ ψ : CompleteMealyIso N Mmin, ψ = φ) := by
  intro Mtc Mmin
  have hfst := (thompsonFST e).minComp_subsetTC_minimal_completeFSTMatching
    (thompsonFST_behaviour_nil e)
  refine ⟨hfst.1, ?_, hfst.2.2.1, hfst.2.2.2⟩
  rw [performsCompleteMatching_iff]
  intro w
  have h := performsCompleteFSTMatching_iff.mp hfst.2.1 w
  rwa [thompsonFST_behaviour_eq_patternBehaviour he hoa] at h

/-! ## Section 3.4 Note: Complete Matching for Input-Only Languages over `Σ` -/

/-- The universal language `Σ*` over alphabet `α`. -/
def univLanguage (α : Type v) : Language α := Set.univ

@[simp]
theorem mem_univLanguage {α : Type v} (w : List α) : w ∈ univLanguage α :=
  Set.mem_univ w

/-- Complete matching of an input-only regular expression `e ∈ E_Σ` by a DFA `A`:
`L(A) = Σ* · L(e)` (Section 3.4, "A note on languages over `Σ`"). -/
def PerformsCompleteDFAMatching {Q : Type u} {α : Type v}
    (e : RegularExpression α) (A : DFA α Q) : Prop :=
  A.accepts = univLanguage α * e.matches'

/-- The `subsetTC` construction specialized to an input-only `εNFA`: preserves `ε(I)` in every
macrostate created by `stepSet`. -/
def subsetNFATC {Q : Type u} {α : Type v} (N : εNFA α Q) : DFA α (Set Q) where
  start := N.εClosure N.start
  step S σ := N.stepSet S σ ∪ N.εClosure N.start
  accept := { S | (S ∩ N.accept).Nonempty }

private lemma εNFA_stepSet_iUnion {Q : Type u} {α : Type v} (N : εNFA α Q)
    {ι : Sort*} (f : ι → Set Q) (σ : α) :
    N.stepSet (⋃ i, f i) σ = ⋃ i, N.stepSet (f i) σ := by
  ext q
  simp only [εNFA.mem_stepSet_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨p, ⟨i, hp⟩, hq⟩
    exact ⟨i, p, hp, hq⟩
  · rintro ⟨i, p, hp, hq⟩
    exact ⟨p, ⟨i, hp⟩, hq⟩

/-- Suffix-union invariant for `subsetNFATC`: after reading `w`, the macrostate is the union of
`N.eval w''` over all suffixes `w''` of `w`. -/
theorem subsetNFATC_eval {Q : Type u} {α : Type v} (N : εNFA α Q) (w : List α) :
    (subsetNFATC N).eval w =
      ⋃ (w' : List α), ⋃ (w'' : List α), ⋃ (_ : w = w' ++ w''), N.eval w'' := by
  induction w using List.reverseRecOn with
  | nil =>
    ext q
    simp only [DFA.eval_nil, subsetNFATC, Set.mem_iUnion, exists_prop]
    constructor
    · intro hq
      exact ⟨[], [], rfl, hq⟩
    · rintro ⟨w', w'', hnil, hq⟩
      have hw'' : w'' = [] := (List.append_eq_nil_iff.mp hnil.symm).2
      subst hw''
      exact hq
  | append_singleton w σ ih =>
    ext q
    rw [DFA.eval_append_singleton]
    change q ∈ N.stepSet ((subsetNFATC N).eval w) σ ∪ N.εClosure N.start ↔ _
    rw [Set.mem_union, ih, εNFA_stepSet_iUnion]
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · rintro (⟨w', hq⟩ | hinit)
      · rw [εNFA_stepSet_iUnion] at hq
        obtain ⟨w'', hq⟩ := Set.mem_iUnion.mp hq
        rw [εNFA_stepSet_iUnion] at hq
        obtain ⟨hw, hq⟩ := Set.mem_iUnion.mp hq
        refine ⟨w', w'' ++ [σ], by rw [hw, List.append_assoc], ?_⟩
        rwa [N.eval_append_singleton]
      · exact ⟨w ++ [σ], [], by simp, hinit⟩
    · rintro ⟨w', w'', heq, hq⟩
      induction w'' using List.reverseRecOn with
      | nil => exact Or.inr hq
      | append_singleton u σ' _ =>
        rw [← List.append_assoc] at heq
        have hw : w = w' ++ u := List.append_inj_left' heq rfl
        have hσ : σ = σ' := (List.cons.inj (List.append_inj_right' heq rfl)).1
        subst hσ
        left
        refine ⟨w', ?_⟩
        rw [εNFA_stepSet_iUnion]
        refine Set.mem_iUnion.mpr ⟨u, ?_⟩
        rw [εNFA_stepSet_iUnion]
        refine Set.mem_iUnion.mpr ⟨hw, ?_⟩
        rwa [← N.eval_append_singleton]

/-- `subsetNFATC N` accepts precisely `Σ* · L(N)`. -/
theorem subsetNFATC_accepts {Q : Type u} {α : Type v} (N : εNFA α Q) :
    (subsetNFATC N).accepts = univLanguage α * N.accepts := by
  ext w
  rw [DFA.mem_accepts, Language.mem_mul]
  change ((subsetNFATC N).eval w ∩ N.accept).Nonempty ↔ _
  rw [subsetNFATC_eval]
  constructor
  · rintro ⟨q, hq, hacc⟩
    obtain ⟨w', hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨w'', hq⟩ := Set.mem_iUnion.mp hq
    obtain ⟨hw, hq⟩ := Set.mem_iUnion.mp hq
    exact ⟨w', mem_univLanguage w', w'', ⟨q, hacc, hq⟩, hw.symm⟩
  · rintro ⟨w', _, w'', ⟨q, hacc, hq⟩, hw⟩
    refine ⟨q, ?_, hacc⟩
    exact Set.mem_iUnion.mpr ⟨w', Set.mem_iUnion.mpr ⟨w'', Set.mem_iUnion.mpr ⟨hw.symm, hq⟩⟩⟩

/-- The augmented `εNFA` from Figure 4 (`NFAInputOnlyLanguages`): adds a fresh initial state `none`
with a self-loop on every symbol `σ ∈ α` and `ε`-transitions to `N.start`. -/
def loopStartNFA {Q : Type u} {α : Type v} (N : εNFA α Q) : εNFA α (Option Q) where
  start := {none}
  accept := some '' N.accept
  step s a :=
    match s, a with
    | none, none => some '' N.start
    | none, some _ => {none}
    | some p, a => some '' N.step p a

private lemma loopStartNFA_εClosure_some {Q : Type u} {α : Type v} (N : εNFA α Q)
    (S : Set Q) :
    (loopStartNFA N).εClosure (some '' S) = some '' N.εClosure S := by
  apply Set.Subset.antisymm
  · refine (loopStartNFA N).εClosure_min (Set.image_mono (N.subset_εClosure S)) ?_
    rintro x ⟨p, hp, rfl⟩ y hy
    obtain ⟨q, hq, rfl⟩ := hy
    exact ⟨q, N.mem_εClosure_of_mem_step hq hp, rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    induction hq using εNFA.εClosure_induction with
    | base x hx =>
      exact (loopStartNFA N).subset_εClosure _ ⟨x, hx, rfl⟩
    | step x y hyx _ ih =>
      exact (loopStartNFA N).mem_εClosure_of_mem_step
        (show some y ∈ (loopStartNFA N).step (some x) none from ⟨y, hyx, rfl⟩) ih

private lemma loopStartNFA_εClosure_none {Q : Type u} {α : Type v} (N : εNFA α Q) :
    (loopStartNFA N).εClosure {none} = {none} ∪ some '' N.εClosure N.start := by
  apply Set.Subset.antisymm
  · refine (loopStartNFA N).εClosure_min (Set.subset_union_left) ?_
    rintro x (hx | ⟨p, hp, rfl⟩) y hy
    · obtain rfl := Set.mem_singleton_iff.mp hx
      obtain ⟨s, hs, rfl⟩ := hy
      exact Or.inr ⟨s, N.subset_εClosure N.start hs, rfl⟩
    · obtain ⟨q, hq, rfl⟩ := hy
      exact Or.inr ⟨q, N.mem_εClosure_of_mem_step hq hp, rfl⟩
  · rintro x (hx | ⟨q, hq, rfl⟩)
    · exact (loopStartNFA N).subset_εClosure _ hx
    · induction hq using εNFA.εClosure_induction with
      | base s hs =>
        exact (loopStartNFA N).mem_εClosure_of_mem_step
          (show some s ∈ (loopStartNFA N).step none none from ⟨s, hs, rfl⟩)
          ((loopStartNFA N).subset_εClosure _ (Set.mem_singleton none))
      | step x y hyx _ ih =>
        exact (loopStartNFA N).mem_εClosure_of_mem_step
          (show some y ∈ (loopStartNFA N).step (some x) none from ⟨y, hyx, rfl⟩) ih

private lemma loopStartNFA_eval {Q : Type u} {α : Type v} (N : εNFA α Q) (w : List α) :
    (loopStartNFA N).eval w = {none} ∪ some '' (subsetNFATC N).eval w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [εNFA.eval_nil, DFA.eval_nil]
    exact loopStartNFA_εClosure_none N
  | append_singleton w σ ih =>
    rw [εNFA.eval_append_singleton, ih, DFA.eval_append_singleton]
    ext x
    rw [εNFA.mem_stepSet_iff]
    change (∃ t ∈ {none} ∪ some '' (subsetNFATC N).eval w,
        x ∈ (loopStartNFA N).εClosure ((loopStartNFA N).step t (some σ))) ↔
      x ∈ {none} ∪ some '' (N.stepSet ((subsetNFATC N).eval w) σ ∪ N.εClosure N.start)
    constructor
    · rintro ⟨t, ht | ⟨p, hp, rfl⟩, hx⟩
      · obtain rfl := Set.mem_singleton_iff.mp ht
        rw [show (loopStartNFA N).step none (some σ) = {none} from rfl,
          loopStartNFA_εClosure_none] at hx
        rcases hx with hnone | ⟨q, hq, rfl⟩
        · exact Or.inl hnone
        · exact Or.inr ⟨q, Or.inr hq, rfl⟩
      · rw [show (loopStartNFA N).step (some p) (some σ) = some '' N.step p (some σ) from rfl,
          loopStartNFA_εClosure_some] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        exact Or.inr ⟨q, Or.inl (εNFA.mem_stepSet_iff.mpr ⟨p, hp, hq⟩), rfl⟩
    · rintro (hnone | ⟨q, hstep | hinit, rfl⟩)
      · refine ⟨none, Or.inl (Set.mem_singleton none), ?_⟩
        rw [show (loopStartNFA N).step none (some σ) = {none} from rfl, loopStartNFA_εClosure_none]
        exact Or.inl hnone
      · obtain ⟨p, hp, hq⟩ := εNFA.mem_stepSet_iff.mp hstep
        refine ⟨some p, Or.inr ⟨p, hp, rfl⟩, ?_⟩
        rw [show (loopStartNFA N).step (some p) (some σ) = some '' N.step p (some σ) from rfl,
          loopStartNFA_εClosure_some]
        exact ⟨q, hq, rfl⟩
      · refine ⟨none, Or.inl (Set.mem_singleton none), ?_⟩
        rw [show (loopStartNFA N).step none (some σ) = {none} from rfl, loopStartNFA_εClosure_none]
        exact Or.inr ⟨q, hinit, rfl⟩

/-- Figure 4 equivalence (Section 3.4): `loopStartNFA N` accepts `Σ* · L(N)`, matching
`subsetNFATC N` and its standard subset-construction DFA `(loopStartNFA N).toNFA.toDFA`. -/
theorem loopStartNFA_accepts {Q : Type u} {α : Type v} (N : εNFA α Q) :
    (loopStartNFA N).accepts = univLanguage α * N.accepts := by
  rw [← subsetNFATC_accepts N]
  ext w
  rw [DFA.mem_accepts]
  change (∃ x ∈ some '' N.accept, x ∈ (loopStartNFA N).eval w) ↔
    ((subsetNFATC N).eval w ∩ N.accept).Nonempty
  rw [loopStartNFA_eval]
  constructor
  · rintro ⟨x, ⟨q, hq, rfl⟩, hx | ⟨p, hp, hpx⟩⟩
    · exact (Option.some_ne_none q (Set.mem_singleton_iff.mp hx)).elim
    · obtain rfl := Option.some.inj hpx
      exact ⟨p, hp, hq⟩
  · rintro ⟨q, hq, hacc⟩
    exact ⟨some q, ⟨q, hacc, rfl⟩, Or.inr ⟨q, hq, rfl⟩⟩

/-- Computing `subsetTC` on `N` accepts the exact same language as computing standard `subset`
(`toNFA.toDFA`) on the start-loop augmented NFA `loopStartNFA N` (Figure 4). -/
theorem subsetNFATC_equiv_loopStartNFA_toDFA {Q : Type u} {α : Type v} (N : εNFA α Q) :
    (subsetNFATC N).accepts = (loopStartNFA N).toNFA.toDFA.accepts := by
  rw [NFA.toDFA_correct, εNFA.toNFA_correct, loopStartNFA_accepts, subsetNFATC_accepts]

/-- Over a finite alphabet `α`, the regular expression `σ₁ + ... + σₙ` matching every single
symbol of `α`. -/
noncomputable def allCharsRegexp (α : Type v) [Fintype α] : RegularExpression α :=
  (Finset.univ : Finset α).toList.foldr (fun a r ↦ .char a + r) 0

private lemma mem_foldr_char_matches' {α : Type v} (l : List α) (w : List α) :
    w ∈ (l.foldr (fun a r ↦ RegularExpression.char a + r) 0).matches' ↔
      ∃ a ∈ l, w = [a] := by
  induction l with
  | nil =>
    rw [List.foldr_nil, RegularExpression.matches'_zero]
    exact ⟨fun h ↦ (Language.notMem_zero w h).elim, fun ⟨_, ha, _⟩ ↦ (List.not_mem_nil ha).elim⟩
  | cons a l ih =>
    simp only [List.foldr_cons, RegularExpression.matches'_add, Language.mem_add,
      RegularExpression.matches'_char, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨b, hb, rfl⟩)
      · exact ⟨a, Or.inl rfl, h⟩
      · exact ⟨b, Or.inr hb, rfl⟩
    · rintro ⟨b, rfl | hb, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨b, hb, rfl⟩

/-- `(σ₁ + ... + σₙ)*` matches every word in `Σ*`. -/
theorem allCharsRegexp_star_matches' (α : Type v) [Fintype α] :
    (allCharsRegexp α).star.matches' = univLanguage α := by
  ext w
  rw [RegularExpression.matches'_star, Language.mem_kstar]
  have hflat : w = (w.map (fun a ↦ [a])).flatten := by
    induction w with
    | nil => rfl
    | cons a t ih =>
      simp only [List.map_cons, List.flatten_cons, List.singleton_append, List.cons.injEq,
        true_and]
      exact ih
  refine ⟨fun _ ↦ mem_univLanguage w, fun _ ↦ ⟨w.map (fun a ↦ [a]), hflat, ?_⟩⟩
  intro y hy
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hy
  rw [allCharsRegexp, mem_foldr_char_matches']
  exact ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), rfl⟩

/-- Section 3.4 note: for any regular expression `e` over a finite alphabet `α` and any `εNFA`
`N` accepting `e.matches'`, `subsetNFATC N` accepts `((σ₁ + ... + σₙ)* · e).matches'`, i.e.,
performs complete DFA matching of `e`. -/
theorem subsetNFATC_matches_allChars_star_mul {Q : Type u} {α : Type v} [Fintype α]
    (e : RegularExpression α) (N : εNFA α Q) (hN : N.accepts = e.matches') :
    PerformsCompleteDFAMatching e (subsetNFATC N) ∧
    (subsetNFATC N).accepts = ((allCharsRegexp α).star * e).matches' := by
  have h1 : (subsetNFATC N).accepts = univLanguage α * e.matches' := by
    rw [subsetNFATC_accepts, hN]
  refine ⟨h1, ?_⟩
  rw [h1, RegularExpression.matches'_mul, allCharsRegexp_star_matches']

end Papers.arxiv_2206_04944
