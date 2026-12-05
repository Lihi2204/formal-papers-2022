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

public import Cslib.Computability.Languages.MyhillNerode
public import Mathlib.Computability.MyhillNerode
public import Papers.arxiv_2206_04944.Defs

/-!
# Mealy Machine Minimization via Indirect DFA Minimization (`minComp`)

Formalizes Section 3.3 of Ricardo Almeida, *"A Report on Achieving Complete Regular-Expression
Matching using Mealy Machines"* (`arXiv:2206.04944`):

* Step 1 (`MealyMachine.complete`): completes a partial Mealy machine with an absorbing state
  `⊥` (`none`) emitting no outputs, preserving `outputBehaviour`.
* Steps 2–3 (`CompleteMealyMachine.toCompleteDFA`): encodes a complete Mealy machine as a
  complete DFA over `α × Option Λ` with a non-final sink `⊥'` (`none`), establishing the exact
  correspondence `(i)` and `(ii)` between state behaviours and DFA languages
  (`CompleteMealyMachine.toCompleteDFA_acceptsFrom_eq_iff`).
* Step 4 (`MealyMachine.minDFA`): computes the minimal DFA via `Mathlib.Computability.MyhillNerode`
  (`Language.toDFA`), with a bridge to `Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`.
* Steps 5–6 (`MealyMachine.minComp`): removes the non-final sink macrostate and translates back
  to a complete Mealy machine.
* **Proposition 3.2**: `prop_correctnessMinimize`,
  proving that `minComp M` is equivalent to `M`, has finitely many states when `Q` is finite,
  achieves the minimum possible state count among all equivalent finite complete Mealy machines,
  and is unique up to unique `CompleteMealyIso`.
-/

public section

namespace Papers.arxiv_2206_04944

universe u v w u'

/-! ## Step 1: Completing a Partial Mealy Machine -/

namespace MealyMachine

variable {Q : Type u} {α : Type v} {Λ : Type w}

/-- Step 1 of `minComp`: complete a partial Mealy machine `M` by adding an absorbing state `⊥`
(`none`) with silent (`none`) transitions for all undefined `(p, σ)` pairs. -/
def complete (M : MealyMachine Q α Λ) : CompleteMealyMachine (Option Q) α Λ where
  start := some M.start
  step s σ :=
    match s with
    | none => none
    | some p => (M.trans p σ).map Prod.fst
  out s σ :=
    match s with
    | none => none
    | some p => (M.trans p σ).bind Prod.snd

@[simp]
theorem complete_evalFrom_none (M : MealyMachine Q α Λ) (w : List α) :
    M.complete.evalFrom none w = none := by
  induction w with
  | nil => exact CompleteMealyMachine.evalFrom_nil _ _
  | cons σ w ih =>
    rw [CompleteMealyMachine.evalFrom_cons]
    exact ih

@[simp]
theorem complete_outputBehaviourFrom_none (M : MealyMachine Q α Λ) (w : List α) :
    M.complete.outputBehaviourFrom none w = none := by
  induction w using List.reverseRecOn with
  | nil => exact CompleteMealyMachine.outputBehaviourFrom_nil _ _
  | append_singleton w σ _ =>
    rw [CompleteMealyMachine.outputBehaviourFrom_append_singleton, complete_evalFrom_none]
    rfl

theorem complete_evalFrom_some (M : MealyMachine Q α Λ) (p : Q) (w : List α) :
    M.complete.evalFrom (some p) w = M.evalFrom p w := by
  induction w generalizing p with
  | nil =>
    rw [CompleteMealyMachine.evalFrom_nil, MealyMachine.evalFrom_nil]
  | cons σ w ih =>
    rw [CompleteMealyMachine.evalFrom_cons, MealyMachine.evalFrom_cons,
      MealyMachine.step_eq_map_fst]
    cases h : M.trans p σ with
    | none =>
      change M.complete.evalFrom ((M.trans p σ).map Prod.fst) w = _
      rw [h]
      simp [complete_evalFrom_none]
    | some qo =>
      change M.complete.evalFrom ((M.trans p σ).map Prod.fst) w = _
      rw [h]
      exact ih qo.1

theorem complete_outputBehaviourFrom_some (M : MealyMachine Q α Λ) (p : Q) :
    M.complete.outputBehaviourFrom (some p) = M.outputBehaviourFrom p := by
  funext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.outputBehaviourFrom_nil, MealyMachine.outputBehaviourFrom_nil]
  | append_singleton w σ _ =>
    rw [CompleteMealyMachine.outputBehaviourFrom_append_singleton,
      MealyMachine.outputBehaviourFrom_append_singleton, complete_evalFrom_some]
    cases h : M.evalFrom p w with
    | none => rfl
    | some q => rfl

/-- Step 1 preserves the outputting behaviour: `B_Λ(M.complete) = B_Λ(M)`. -/
theorem complete_outputBehaviour (M : MealyMachine Q α Λ) :
    M.complete.outputBehaviour = M.outputBehaviour := by
  rw [CompleteMealyMachine.outputBehaviour_eq_outputBehaviourFrom,
    MealyMachine.outputBehaviour_eq_outputBehaviourFrom]
  exact M.complete_outputBehaviourFrom_some M.start

end MealyMachine

/-! ## Steps 2 & 3: Translating a Complete Mealy Machine to a Complete DFA -/

namespace CompleteMealyMachine

variable {Q : Type u} {α : Type v} {Λ : Type w}

/-- The unique input-output trace in `(α × Option Λ)*` generated by reading input word `w` from
state `p` in a complete Mealy machine `M`. -/
def traceFrom (M : CompleteMealyMachine Q α Λ) (p : Q) : List α → List (PatternAlphabet α Λ)
  | [] => []
  | σ :: w => (σ, M.out p σ) :: M.traceFrom (M.step p σ) w

@[simp]
theorem traceFrom_nil (M : CompleteMealyMachine Q α Λ) (p : Q) :
    M.traceFrom p [] = [] := by rfl

@[simp]
theorem traceFrom_cons (M : CompleteMealyMachine Q α Λ) (p : Q) (σ : α) (w : List α) :
    M.traceFrom p (σ :: w) = (σ, M.out p σ) :: M.traceFrom (M.step p σ) w := by rfl

theorem traceFrom_append (M : CompleteMealyMachine Q α Λ) (p : Q) (w₁ w₂ : List α) :
    M.traceFrom p (w₁ ++ w₂) = M.traceFrom p w₁ ++ M.traceFrom (M.evalFrom p w₁) w₂ := by
  induction w₁ generalizing p with
  | nil => simp [traceFrom_nil, evalFrom_nil]
  | cons σ w₁ ih =>
    simp only [List.cons_append, traceFrom_cons, evalFrom_cons, ih]

theorem traceFrom_append_singleton (M : CompleteMealyMachine Q α Λ) (p : Q) (w : List α) (σ : α) :
    M.traceFrom p (w ++ [σ]) = M.traceFrom p w ++ [(σ, M.out (M.evalFrom p w) σ)] := by
  rw [traceFrom_append]
  rfl

@[simp]
theorem inputProj_traceFrom (M : CompleteMealyMachine Q α Λ) (p : Q) (w : List α) :
    inputProj (M.traceFrom p w) = w := by
  induction w generalizing p with
  | nil => rfl
  | cons σ w ih =>
    simp only [traceFrom_cons, inputProj_cons, ih]

/-- Steps 2 & 3 of `minComp`: translate a complete Mealy machine `M` into the complete DFA `A`
over alphabet `U = α × (Λ ∪ {ε})` with states `Option Q`, accepting states `some '' univ`
(all states of `M`), and non-final sink `none` (`⊥'`). -/
noncomputable def toCompleteDFA (M : CompleteMealyMachine Q α Λ) :
    DFA (PatternAlphabet α Λ) (Option Q) where
  start := some M.start
  accept := Set.range some
  step s u :=
    match s with
    | none => none
    | some p => @ite _ (M.out p u.1 = u.2) (Classical.propDecidable _) (some (M.step p u.1)) none

@[simp]
theorem toCompleteDFA_evalFrom_none (M : CompleteMealyMachine Q α Λ)
    (u : List (PatternAlphabet α Λ)) :
    M.toCompleteDFA.evalFrom none u = none := by
  induction u with
  | nil => rfl
  | cons a u ih => exact ih

@[simp]
theorem toCompleteDFA_acceptsFrom_none (M : CompleteMealyMachine Q α Λ) :
    M.toCompleteDFA.acceptsFrom none = 0 := by
  ext u
  rw [DFA.mem_acceptsFrom, toCompleteDFA_evalFrom_none]
  exact ⟨fun ⟨_, h⟩ ↦ (Option.some_ne_none _ h).elim, fun h ↦ (Language.notMem_zero u h).elim⟩

theorem toCompleteDFA_evalFrom_traceFrom (M : CompleteMealyMachine Q α Λ) (p : Q) (w : List α) :
    M.toCompleteDFA.evalFrom (some p) (M.traceFrom p w) = some (M.evalFrom p w) := by
  classical
  induction w generalizing p with
  | nil =>
    rw [traceFrom_nil, DFA.evalFrom_nil, evalFrom_nil]
  | cons σ w ih =>
    rw [traceFrom_cons, DFA.evalFrom_cons, evalFrom_cons]
    have hstep : M.toCompleteDFA.step (some p) (σ, M.out p σ) = some (M.step p σ) := by
      simp [toCompleteDFA]
    rw [hstep]
    exact ih (M.step p σ)

/-- Exact characterization of `L(p)` in the translated DFA `A` (unifies `(i)` and `(ii)` in the
proof of Proposition 3.2): a word `u ∈ U*` is accepted from `some p` iff `u` equals the unique
trace of `u|_α` starting at `p`. -/
theorem mem_toCompleteDFA_acceptsFrom_iff (M : CompleteMealyMachine Q α Λ) (p : Q)
    (u : List (PatternAlphabet α Λ)) :
    u ∈ M.toCompleteDFA.acceptsFrom (some p) ↔ u = M.traceFrom p (inputProj u) := by
  classical
  induction u generalizing p with
  | nil =>
    simp [DFA.mem_acceptsFrom, toCompleteDFA]
  | cons a u ih =>
    rcases a with ⟨σ, o⟩
    rw [DFA.mem_acceptsFrom, DFA.evalFrom_cons, inputProj_cons, traceFrom_cons]
    have hstep : M.toCompleteDFA.step (some p) (σ, o) =
        if M.out p σ = o then some (M.step p σ) else none := by
      simp [toCompleteDFA]
    rw [hstep]
    split_ifs with ho
    · rw [← DFA.mem_acceptsFrom, ih (M.step p σ), ho]
      simp
    · rw [toCompleteDFA_evalFrom_none]
      constructor
      · intro hmem
        simp [toCompleteDFA] at hmem
      · intro heq
        have := (Prod.mk.inj (List.cons.inj heq).1).2
        exact (ho this.symm).elim

theorem toCompleteDFA_eval_eq_some_of_mem_accepts (M : CompleteMealyMachine Q α Λ)
    {u : List (PatternAlphabet α Λ)} (hu : u ∈ M.toCompleteDFA.accepts) :
    M.toCompleteDFA.eval u = some (M.eval (inputProj u)) := by
  have hu' : u = M.traceFrom M.start (inputProj u) :=
    (M.mem_toCompleteDFA_acceptsFrom_iff M.start u).mp hu
  rw [M.eval_eq_evalFrom]
  conv_lhs => rw [hu']
  exact M.toCompleteDFA_evalFrom_traceFrom M.start (inputProj u)

/-- Paper's `(i)` and `(ii)` in Proposition 3.2: two states `p, q` of a complete Mealy machine
have identical DFA languages in `toCompleteDFA` if and only if they have identical outputting
behaviours `B_Λ(p) = B_Λ(q)`. -/
theorem toCompleteDFA_acceptsFrom_eq_iff (M : CompleteMealyMachine Q α Λ) (p q : Q) :
    M.toCompleteDFA.acceptsFrom (some p) = M.toCompleteDFA.acceptsFrom (some q) ↔
      M.outputBehaviourFrom p = M.outputBehaviourFrom q := by
  constructor
  · intro hlang
    funext w
    induction w using List.reverseRecOn with
    | nil =>
      rw [outputBehaviourFrom_nil, outputBehaviourFrom_nil]
    | append_singleton w σ _ =>
      have hmem : M.traceFrom p (w ++ [σ]) ∈ M.toCompleteDFA.acceptsFrom (some q) := by
        rw [← hlang, mem_toCompleteDFA_acceptsFrom_iff, inputProj_traceFrom]
      have heq := (M.mem_toCompleteDFA_acceptsFrom_iff q _).mp hmem
      rw [inputProj_traceFrom, traceFrom_append_singleton, traceFrom_append_singleton] at heq
      have hlast : (σ, M.out (M.evalFrom p w) σ) = (σ, M.out (M.evalFrom q w) σ) :=
        (List.cons.inj (List.append_inj_right' heq rfl)).1
      rw [outputBehaviourFrom_append_singleton, outputBehaviourFrom_append_singleton]
      exact (Prod.mk.inj hlast).2
  · intro hbeh
    have htrace : ∀ w : List α, M.traceFrom p w = M.traceFrom q w := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w σ ih =>
        rw [traceFrom_append_singleton, traceFrom_append_singleton, ih]
        have hout := congrFun hbeh (w ++ [σ])
        rw [outputBehaviourFrom_append_singleton, outputBehaviourFrom_append_singleton] at hout
        rw [hout]
    ext u
    rw [mem_toCompleteDFA_acceptsFrom_iff, mem_toCompleteDFA_acceptsFrom_iff, htrace]

end CompleteMealyMachine

/-! ## Steps 4, 5, and 6: Minimal DFA and `minComp` -/

namespace MealyMachine

variable {Q : Type u} {α : Type v} {Λ : Type w}

/-- Step 4 of `minComp`: the minimal complete DFA `A'` for the language of
`M.complete.toCompleteDFA`, constructed via Mathlib's Myhill–Nerode quotient `Language.toDFA`. -/
noncomputable abbrev minDFA (M : MealyMachine Q α Λ) :
    DFA (PatternAlphabet α Λ) (Set.range M.complete.toCompleteDFA.accepts.leftQuotient) :=
  M.complete.toCompleteDFA.accepts.toDFA

/-- The state type of `minDFA M` is finite whenever `Q` is finite (independent of whether `α` or
`Λ` is finite). -/
instance instFiniteMinDFAState [Finite Q] (M : MealyMachine Q α Λ) :
    Finite (Set.range M.complete.toCompleteDFA.accepts.leftQuotient) := by
  have hsub : Set.range M.complete.toCompleteDFA.accepts.leftQuotient ⊆
      Set.range M.complete.toCompleteDFA.acceptsFrom := by
    rintro L ⟨u, rfl⟩
    exact ⟨M.complete.toCompleteDFA.eval u,
      (Language.leftQuotient_accepts_apply M.complete.toCompleteDFA u).symm⟩
  exact ((Set.finite_range M.complete.toCompleteDFA.acceptsFrom).subset hsub).to_subtype

/-- Bridge to Cslib's `DA.FinAcc.IsMinimalAutomaton`: at `Type 0`, `minDFA M` has the exact
Myhill–Nerode minimal state count of `M.complete.toCompleteDFA.accepts`. -/
theorem minDFA_isMinimalAutomaton {Q : Type} {α Λ : Type}
    (M : MealyMachine Q α Λ) :
    let A' := M.minDFA
    let da : Cslib.Automata.DA.FinAcc
        (Set.range M.complete.toCompleteDFA.accepts.leftQuotient) (PatternAlphabet α Λ) :=
      ⟨⟨⟨A'.step⟩, A'.start⟩, A'.accept⟩
    Cslib.Automata.DA.FinAcc.IsMinimalAutomaton da M.complete.toCompleteDFA.accepts := by
  intro A' da
  have hlang : Cslib.Automata.Acceptor.language da = M.complete.toCompleteDFA.accepts := by
    ext u
    change da.mtr da.start u ∈ da.accept ↔ u ∈ M.complete.toCompleteDFA.accepts
    have hmtr : da.mtr da.start u = A'.eval u := by
      have hgen : ∀ s v, da.mtr s v = A'.evalFrom s v := fun s v ↦ rfl
      exact hgen da.start u
    rw [hmtr]
    have hacc : A'.eval u ∈ A'.accept ↔ u ∈ A'.accepts := (DFA.mem_accepts (M := A')).symm
    rw [hacc]
    exact Iff.of_eq (congrArg (u ∈ ·) (Language.accepts_toDFA M.complete.toCompleteDFA.accepts))
  refine ⟨hlang, ?_⟩
  let L := M.complete.toCompleteDFA.accepts
  have hbij : Nonempty (Set.range L.leftQuotient ≃ L.NerodeQuotient) := by
    let f : L.NerodeQuotient → Set.range L.leftQuotient :=
      Quotient.lift (fun u ↦ ⟨L.leftQuotient u, ⟨u, rfl⟩⟩) fun x y hxy ↦ by
        apply Subtype.ext
        ext z
        rw [Language.mem_leftQuotient, Language.mem_leftQuotient]
        exact hxy z
    have hf_inj : Function.Injective f := by
      intro a b hab
      induction a using Quotient.inductionOn with
      | h x =>
        induction b using Quotient.inductionOn with
        | h y =>
          apply Quotient.sound
          intro z
          have hval : L.leftQuotient x = L.leftQuotient y := congrArg Subtype.val hab
          have hz : z ∈ L.leftQuotient x ↔ z ∈ L.leftQuotient y := by rw [hval]
          simpa [Language.mem_leftQuotient] using hz
    have hf_surj : Function.Surjective f := by
      rintro ⟨_, u, rfl⟩
      exact ⟨⟦u⟧, rfl⟩
    exact ⟨(Equiv.ofBijective f ⟨hf_inj, hf_surj⟩).symm⟩
  exact Nat.card_congr (Classical.choice hbij)

/-- Step 5 of `minComp`: the surviving state set `Q'` of `minDFA M` after removing the non-final
sink macrostate containing `⊥'` (keeping only accepting states `s ∈ A'.accept`). -/
abbrev MinState (M : MealyMachine Q α Λ) : Type (max v w) :=
  { s : Set.range M.complete.toCompleteDFA.accepts.leftQuotient // s ∈ (minDFA M).accept }

/-- `MinState M` is finite whenever `Q` is finite. -/
instance instFiniteMinState [Finite Q] (M : MealyMachine Q α Λ) : Finite (MinState M) :=
  Subtype.finite

private lemma minState_exists_eval (M : MealyMachine Q α Λ) (s : MinState M) :
    ∃ w : List α, s.val.val = M.complete.toCompleteDFA.acceptsFrom (some (M.complete.eval w)) := by
  obtain ⟨u, hu⟩ := s.val.property
  have hnil : [] ∈ s.val.val := (Language.mem_accept_toDFA _).mp s.property
  rw [← hu, Language.mem_leftQuotient, List.append_nil] at hnil
  have heval := M.complete.toCompleteDFA_eval_eq_some_of_mem_accepts hnil
  refine ⟨inputProj u, ?_⟩
  rw [← hu, Language.leftQuotient_accepts_apply, heval]

private lemma minState_existsUnique_out (M : MealyMachine Q α Λ) (s : MinState M) (σ : α) :
    ∃! o : Option Λ, (minDFA M).step s.val (σ, o) ∈ (minDFA M).accept := by
  obtain ⟨w, hw⟩ := minState_exists_eval M s
  refine ⟨M.complete.out (M.complete.eval w) σ, ?_, ?_⟩
  · dsimp only
    rw [Language.mem_accept_toDFA, Language.step_toDFA, Language.mem_leftQuotient, List.append_nil,
      hw, CompleteMealyMachine.mem_toCompleteDFA_acceptsFrom_iff]
    rfl
  · intro o ho
    rw [Language.mem_accept_toDFA, Language.step_toDFA, Language.mem_leftQuotient, List.append_nil,
      hw, CompleteMealyMachine.mem_toCompleteDFA_acceptsFrom_iff] at ho
    have hpair := (List.cons.inj ho).1
    exact (Prod.mk.inj hpair).2

/-- Step 6 of `minComp`: the complete Mealy machine `M'` translated back from `A'` after
removing the sink macrostate `⊥'`. -/
noncomputable def minComp (M : MealyMachine Q α Λ) :
    CompleteMealyMachine (MinState M) α Λ where
  start := ⟨(minDFA M).start, by
    rw [Language.mem_accept_toDFA, Language.start_toDFA]
    exact (M.complete.mem_toCompleteDFA_acceptsFrom_iff M.complete.start []).mpr rfl⟩
  out s σ := Classical.choose (minState_existsUnique_out M s σ)
  step s σ :=
    ⟨(minDFA M).step s.val (σ, Classical.choose (minState_existsUnique_out M s σ)),
      (Classical.choose_spec (minState_existsUnique_out M s σ)).1⟩

private lemma minComp_out_eq_of_eq (M : MealyMachine Q α Λ) {s : MinState M} {q : Option Q}
    (hs : s.val.val = M.complete.toCompleteDFA.acceptsFrom (some q)) (σ : α) :
    (minComp M).out s σ = M.complete.out q σ := by
  have hmem : (minDFA M).step s.val (σ, (minComp M).out s σ) ∈ (minDFA M).accept :=
    (Classical.choose_spec (minState_existsUnique_out M s σ)).1
  rw [Language.mem_accept_toDFA, Language.step_toDFA, Language.mem_leftQuotient, List.append_nil,
    hs, CompleteMealyMachine.mem_toCompleteDFA_acceptsFrom_iff] at hmem
  exact (Prod.mk.inj (List.cons.inj hmem).1).2

private lemma minComp_step_val_of_eq (M : MealyMachine Q α Λ) {s : MinState M} {q : Option Q}
    (hs : s.val.val = M.complete.toCompleteDFA.acceptsFrom (some q)) (σ : α) :
    ((minComp M).step s σ).val.val =
      M.complete.toCompleteDFA.acceptsFrom (some (M.complete.step q σ)) := by
  classical
  have hout := minComp_out_eq_of_eq M hs σ
  change ((minDFA M).step s.val (σ, (minComp M).out s σ)).val = _
  rw [hout, Language.step_toDFA, hs]
  ext u
  rw [Language.mem_leftQuotient, CompleteMealyMachine.mem_toCompleteDFA_acceptsFrom_iff,
    CompleteMealyMachine.mem_toCompleteDFA_acceptsFrom_iff]
  simp [CompleteMealyMachine.traceFrom_cons]

/-- Invariant relating multi-step evaluation of `minComp M` to `M.complete.toCompleteDFA`. -/
theorem minComp_eval_val_val (M : MealyMachine Q α Λ) (w : List α) :
    ((minComp M).eval w).val.val =
      M.complete.toCompleteDFA.acceptsFrom (some (M.complete.eval w)) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.eval_nil, CompleteMealyMachine.eval_nil]
    exact Language.start_toDFA M.complete.toCompleteDFA.accepts
  | append_singleton w σ ih =>
    rw [CompleteMealyMachine.eval_append_singleton, CompleteMealyMachine.eval_append_singleton]
    exact minComp_step_val_of_eq M ih σ

/-- Every state of `minComp M` is reachable from its initial state. -/
theorem minComp_reachable (M : MealyMachine Q α Λ) (s : MinState M) :
    ∃ w : List α, (minComp M).eval w = s := by
  obtain ⟨w, hw⟩ := minState_exists_eval M s
  refine ⟨w, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  rw [minComp_eval_val_val, hw]

/-- Behaviour preservation: `minComp M` has the exact same outputting behaviour as `M`. -/
theorem minComp_outputBehaviour (M : MealyMachine Q α Λ) :
    (minComp M).outputBehaviour = M.outputBehaviour := by
  rw [← M.complete_outputBehaviour]
  funext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.outputBehaviour_nil, CompleteMealyMachine.outputBehaviour_nil]
  | append_singleton w σ _ =>
    rw [CompleteMealyMachine.outputBehaviour_append_singleton,
      CompleteMealyMachine.outputBehaviour_append_singleton]
    exact minComp_out_eq_of_eq M (minComp_eval_val_val M w) σ

/-- Pairwise distinguishability of states in `minComp M`: no two distinct states have the same
outputting behaviour (the contradiction step of Proposition 3.2). -/
theorem minComp_distinguishable (M : MealyMachine Q α Λ) {s₁ s₂ : MinState M}
    (h : (minComp M).outputBehaviourFrom s₁ = (minComp M).outputBehaviourFrom s₂) :
    s₁ = s₂ := by
  obtain ⟨w₁, rfl⟩ := minComp_reachable M s₁
  obtain ⟨w₂, rfl⟩ := minComp_reachable M s₂
  have hcomp : M.complete.outputBehaviourFrom (M.complete.eval w₁) =
      M.complete.outputBehaviourFrom (M.complete.eval w₂) := by
    funext z
    induction z using List.reverseRecOn with
    | nil =>
      rw [CompleteMealyMachine.outputBehaviourFrom_nil,
        CompleteMealyMachine.outputBehaviourFrom_nil]
    | append_singleton z σ _ =>
      have hz := congrFun h (z ++ [σ])
      rw [CompleteMealyMachine.outputBehaviourFrom_append_singleton,
        CompleteMealyMachine.outputBehaviourFrom_append_singleton] at hz ⊢
      rw [← CompleteMealyMachine.eval_append, ← CompleteMealyMachine.eval_append] at hz ⊢
      rw [minComp_out_eq_of_eq M (minComp_eval_val_val M (w₁ ++ z)) σ,
        minComp_out_eq_of_eq M (minComp_eval_val_val M (w₂ ++ z)) σ] at hz
      exact hz
  apply Subtype.ext
  apply Subtype.ext
  rw [minComp_eval_val_val, minComp_eval_val_val]
  exact (M.complete.toCompleteDFA_acceptsFrom_eq_iff _ _).mpr hcomp

private lemma minComp_eval_eq_of_equiv_eval {Q₂ : Type u'} (M : MealyMachine Q α Λ)
    (N : CompleteMealyMachine Q₂ α Λ) (hN : N.outputBehaviour = M.outputBehaviour)
    {w₁ w₂ : List α} (heq : N.eval w₁ = N.eval w₂) :
    (minComp M).eval w₁ = (minComp M).eval w₂ := by
  apply minComp_distinguishable M
  funext z
  induction z using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.outputBehaviourFrom_nil, CompleteMealyMachine.outputBehaviourFrom_nil]
  | append_singleton z σ _ =>
    rw [CompleteMealyMachine.outputBehaviourFrom_append_singleton,
      CompleteMealyMachine.outputBehaviourFrom_append_singleton,
      ← CompleteMealyMachine.eval_append, ← CompleteMealyMachine.eval_append]
    have h1 : (minComp M).out ((minComp M).eval (w₁ ++ z)) σ = N.out (N.eval (w₁ ++ z)) σ := by
      have hbeh := congrFun ((minComp_outputBehaviour M).trans hN.symm) ((w₁ ++ z) ++ [σ])
      rw [CompleteMealyMachine.outputBehaviour_append_singleton,
        CompleteMealyMachine.outputBehaviour_append_singleton] at hbeh
      exact hbeh
    have h2 : (minComp M).out ((minComp M).eval (w₂ ++ z)) σ = N.out (N.eval (w₂ ++ z)) σ := by
      have hbeh := congrFun ((minComp_outputBehaviour M).trans hN.symm) ((w₂ ++ z) ++ [σ])
      rw [CompleteMealyMachine.outputBehaviour_append_singleton,
        CompleteMealyMachine.outputBehaviour_append_singleton] at hbeh
      exact hbeh
    rw [h1, h2, CompleteMealyMachine.eval_append, CompleteMealyMachine.eval_append, heq]

/-- State-count minimality: every finite complete Mealy machine `N` equivalent to `M` has at
least as many states as `minComp M`. -/
theorem minComp_card_le {Q₂ : Type u'} [Finite Q₂]
    (M : MealyMachine Q α Λ) (N : CompleteMealyMachine Q₂ α Λ)
    (hN : N.outputBehaviour = M.outputBehaviour) :
    Nat.card (MinState M) ≤ Nat.card Q₂ := by
  let rep : MinState M → List α := fun s ↦ Classical.choose (minComp_reachable M s)
  have hrep : ∀ s : MinState M, (minComp M).eval (rep s) = s :=
    fun s ↦ Classical.choose_spec (minComp_reachable M s)
  have hinj : Function.Injective (fun s : MinState M ↦ N.eval (rep s)) := by
    intro s₁ s₂ h
    rw [← hrep s₁, ← hrep s₂]
    exact minComp_eval_eq_of_equiv_eval M N hN h
  exact Nat.card_le_card_of_injective (fun s ↦ N.eval (rep s)) hinj

/-- Uniqueness up to unique isomorphism: any finite complete Mealy machine `N` equivalent to `M`
with the minimal number of states admits a unique isomorphism `CompleteMealyIso N (minComp M)`. -/
theorem minComp_unique_minimal [Finite Q] {Q₂ : Type u'} [Finite Q₂]
    (M : MealyMachine Q α Λ) (N : CompleteMealyMachine Q₂ α Λ)
    (hN : N.outputBehaviour = M.outputBehaviour)
    (hcard : Nat.card Q₂ = Nat.card (MinState M)) :
    ∃ φ : CompleteMealyIso N (minComp M), ∀ ψ : CompleteMealyIso N (minComp M), ψ = φ := by
  let rep : MinState M → List α := fun s ↦ Classical.choose (minComp_reachable M s)
  have hrep : ∀ s : MinState M, (minComp M).eval (rep s) = s :=
    fun s ↦ Classical.choose_spec (minComp_reachable M s)
  let emb : MinState M → Q₂ := fun s ↦ N.eval (rep s)
  have hemb_inj : Function.Injective emb := by
    intro s₁ s₂ h
    rw [← hrep s₁, ← hrep s₂]
    exact minComp_eval_eq_of_equiv_eval M N hN h
  have hemb_bij : Function.Bijective emb := by
    have eqT : Q₂ ≃ MinState M := Classical.choice (Finite.card_eq.mp hcard)
    have hcomp_inj : Function.Injective (eqT ∘ emb) := eqT.injective.comp hemb_inj
    have hcomp_bij : Function.Bijective (eqT ∘ emb) := Finite.injective_iff_bijective.mp hcomp_inj
    refine ⟨hemb_inj, fun q ↦ ?_⟩
    obtain ⟨s, hs⟩ := hcomp_bij.2 (eqT q)
    exact ⟨s, eqT.injective hs⟩
  let e : Q₂ ≃ MinState M := (Equiv.ofBijective emb hemb_bij).symm
  have he_eval : ∀ w : List α, e (N.eval w) = (minComp M).eval w := by
    intro w
    obtain ⟨s, hs⟩ := hemb_bij.2 (N.eval w)
    have hmeq : (minComp M).eval w = s := by
      rw [← hrep s]
      exact minComp_eval_eq_of_equiv_eval M N hN hs.symm
    rw [hmeq, ← hs]
    exact (Equiv.ofBijective emb hemb_bij).symm_apply_apply s
  have hN_reach : ∀ q : Q₂, ∃ w : List α, N.eval w = q := by
    intro q
    obtain ⟨s, hs⟩ := hemb_bij.2 q
    exact ⟨rep s, hs⟩
  let φ : CompleteMealyIso N (minComp M) :=
    { toEquiv := e
      map_start := by
        simpa [CompleteMealyMachine.eval_nil] using he_eval []
      map_step := fun q σ ↦ by
        obtain ⟨w, rfl⟩ := hN_reach q
        rw [← CompleteMealyMachine.eval_append_singleton, he_eval,
          CompleteMealyMachine.eval_append_singleton, he_eval]
      map_out := fun q σ ↦ by
        obtain ⟨w, rfl⟩ := hN_reach q
        rw [he_eval]
        have hbeh := congrFun ((minComp_outputBehaviour M).trans hN.symm) (w ++ [σ])
        simpa [CompleteMealyMachine.outputBehaviour_append_singleton] using hbeh }
  refine ⟨φ, fun ψ ↦ ?_⟩
  ext q
  obtain ⟨w, rfl⟩ := hN_reach q
  rw [ψ.map_eval w, φ.map_eval w]

/-- **Proposition 3.2**: for any finite (possibly partial)
Mealy machine `M`, `minComp M` is a finite complete Mealy machine with `B_Λ(minComp M) = B_Λ(M)`
that achieves the minimum number of states among all equivalent finite complete Mealy machines
and is unique up to unique `CompleteMealyIso`. -/
theorem prop_correctnessMinimize [Finite Q] (M : MealyMachine Q α Λ) :
    Finite (MinState M) ∧
    (minComp M).outputBehaviour = M.outputBehaviour ∧
    (∀ {Q₂ : Type u'} [Finite Q₂] (N : CompleteMealyMachine Q₂ α Λ),
      N.outputBehaviour = M.outputBehaviour →
      Nat.card (MinState M) ≤ Nat.card Q₂) ∧
    (∀ {Q₂ : Type u'} [Finite Q₂] (N : CompleteMealyMachine Q₂ α Λ),
      N.outputBehaviour = M.outputBehaviour →
      Nat.card Q₂ = Nat.card (MinState M) →
      ∃ φ : CompleteMealyIso N (minComp M),
        ∀ ψ : CompleteMealyIso N (minComp M), ψ = φ) :=
  ⟨inferInstance, minComp_outputBehaviour M,
    fun N hN ↦ minComp_card_le M N hN,
    fun N hN hcard ↦ minComp_unique_minimal M N hN hcard⟩

end MealyMachine

end Papers.arxiv_2206_04944
