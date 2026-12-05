module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Carton, Sylvain Perifel,
   "Deterministic pushdown automata can compress some normal sequences", arXiv:2205.00734,
   https://arxiv.org/abs/2205.00734, DOI: https://doi.org/10.46298/lmcs-20(3:15)2024. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00734.Defs
public import Papers.arxiv_2205_00734.Rewriting

/-!
# Transducer Simulation, Stack Characterization, and Injectivity

This module analyzes the deterministic pushdown transducer `transducer k` ($\mathcal{T}_k$) from
Sections 2–3 of Olivier Carton and Sylvain Perifel, *Deterministic pushdown automata can compress
some normal sequences* (`arXiv:2205.00734`, `main.tex` lines 204–259, 359–370):

* `transducer_isDeterministic`: $\mathcal{T}_k$ is deterministic.
* `tkStep` and `tkRun`: exact simulation of $\mathcal{T}_k$ on bottom-up stack contents above `⊥`,
  giving existence and uniqueness of runs (`transducer_existsUnique_infiniteRun`).
* `transducer_stack_after_word` (Lemma `lem:stack`, `main.tex:359–363`): after reading any word
  `w`, the stack content of $\mathcal{T}_k$ is `⊥ ŵ`, where `ŵ = reduceWord w` is the unique
  irreducible word reachable from `w` under `→`.
* `decodeStep`, `decodeWord`, and `transducer_isOneToOne`: explicit left-inverse decoder matching
  $E'$ (`main.tex:240–258`), proving that $\mathcal{T}_k$ realizes a one-to-one function on
  infinite sequences.
* `tkRun_blockWord_state_eq_one`: for `k ≥ 1` and `n ≥ 2`, reading `blockWord k n` from any state
  `q` with empty stack `[⊥]` ends in state `1` with stack `[⊥]`.
-/

public section

namespace Papers.arxiv_2205_00734

/-! ## Determinism of `𝒯_k` -/

/-- The pushdown transducer `𝒯_k` is deterministic (`main.tex` lines 207, 230–239). -/
theorem transducer_isDeterministic (k : ℕ) : (transducer k).IsDeterministic := by
  rw [PushdownTransducer.isDeterministic_iff]
  intro t₁ ht₁ t₂ ht₂ hsrc hpop hin
  rw [transducer_mem_transitions_iff] at ht₁ ht₂
  rcases ht₁ with ⟨p₁, z₁, a₁, rfl⟩
  rcases ht₂ with ⟨p₂, z₂, a₂, rfl⟩
  rw [transducerTransition_src, transducerTransition_src] at hsrc
  rw [transducerTransition_pop, transducerTransition_pop] at hpop
  rw [transducerTransition_input, transducerTransition_input] at hin
  subst hsrc
  subst hpop
  subst hin
  rfl

/-! ## Stack Representation and Computable Run of `𝒯_k` -/

/-- Bottom-up stack `⊥ :: s.map StackSym.sym` corresponding to a word `s` above `⊥`. -/
def stackOfList {k : ℕ} (s : List (Fin k)) : List (StackSym k) :=
  StackSym.bot :: s.map StackSym.sym

@[simp]
theorem stackOfList_nil (k : ℕ) : stackOfList ([] : List (Fin k)) = [StackSym.bot] := by rfl

theorem stackOfList_append_singleton {k : ℕ} (s : List (Fin k)) (a : Fin k) :
    stackOfList (s ++ [a]) = stackOfList s ++ [StackSym.sym a] := by
  simp [stackOfList]

/-- Single-step execution of `𝒯_k` on state `q`, stack contents `s` above `⊥`, and input `a`,
returning `(nextState, nextStack, emittedOutput)`. -/
def tkStep {k : ℕ} (q : Fin 2) (s : List (Fin k)) (a : Fin k) :
    Fin 2 × List (Fin k) × List (OutSym k) :=
  match s.reverse with
  | [] =>
    if q = 0 then (0, [a], [.sym a]) else (0, [a], [.tri, .sym a])
  | b :: rest =>
    if b = a then
      if q = 0 then (1, rest.reverse, []) else (0, rest.reverse, [.sq])
    else
      if q = 0 then (0, s ++ [a], [.sym a]) else (0, s ++ [a], [.tri, .sym a])

theorem tkStep_nil {k : ℕ} (q : Fin 2) (a : Fin k) :
    tkStep q [] a = if q = 0 then (0, [a], [.sym a]) else (0, [a], [.tri, .sym a]) := by rfl

theorem tkStep_append_singleton {k : ℕ} (q : Fin 2) (s : List (Fin k)) (b a : Fin k) :
    tkStep q (s ++ [b]) a =
      if b = a then
        if q = 0 then (1, s, []) else (0, s, [.sq])
      else
        if q = 0 then (0, s ++ [b, a], [.sym a]) else (0, s ++ [b, a], [.tri, .sym a]) := by
  unfold tkStep
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.reverse_reverse, List.append_assoc]

theorem tkStep_stack {k : ℕ} (q : Fin 2) (s : List (Fin k)) (a : Fin k) :
    (tkStep q s a).2.1 = pushReduce s a := by
  rcases s.eq_nil_or_concat with rfl | ⟨t, b, rfl⟩
  · rw [tkStep_nil, pushReduce_nil]
    split_ifs <;> rfl
  · rw [List.concat_eq_append, tkStep_append_singleton, pushReduce_append_singleton]
    split_ifs <;> rfl

theorem tkStep_state_zero_of_one {k : ℕ} (s : List (Fin k)) (a : Fin k) :
    (tkStep 1 s a).1 = 0 := by
  rcases s.eq_nil_or_concat with rfl | ⟨t, b, rfl⟩
  · rw [tkStep_nil]; simp
  · rw [List.concat_eq_append, tkStep_append_singleton]
    split_ifs <;> simp_all

theorem runStep_tkStep {k : ℕ} (q : Fin 2) (s : List (Fin k)) (a : Fin k) :
    (transducer k).RunStep ⟨q, stackOfList s⟩ a (tkStep q s a).2.2
      ⟨(tkStep q s a).1, stackOfList (tkStep q s a).2.1⟩ := by
  rw [PushdownTransducer.runStep_iff]
  rcases s.eq_nil_or_concat with rfl | ⟨t, b, rfl⟩
  · refine ⟨transducerTransition q .bot a,
      (transducer_mem_transitions_iff _).mpr ⟨q, .bot, a, rfl⟩, [], ?_, ?_,
      transducerTransition_input q .bot a, ?_⟩
    · simp [transducerTransition_src, transducerTransition_pop]
    · rw [tkStep_nil]
      fin_cases q
      · simp [transducerTransition_bot_zero, stackOfList]
      · simp [transducerTransition_bot_one, stackOfList]
    · rw [tkStep_nil]
      fin_cases q
      · simp [transducerTransition_bot_zero]
      · simp [transducerTransition_bot_one]
  · rw [List.concat_eq_append]
    refine ⟨transducerTransition q (.sym b) a,
      (transducer_mem_transitions_iff _).mpr ⟨q, .sym b, a, rfl⟩, stackOfList t, ?_, ?_,
      transducerTransition_input q (.sym b) a, ?_⟩
    · simp [transducerTransition_src, transducerTransition_pop, stackOfList_append_singleton]
    · rw [tkStep_append_singleton]
      by_cases hba : b = a
      · subst hba
        fin_cases q
        · simp [transducerTransition_sym_eq_zero, stackOfList]
        · simp [transducerTransition_sym_eq_one, stackOfList]
      · fin_cases q
        · simp [hba, transducerTransition_sym_ne_zero hba, stackOfList]
        · simp [hba, transducerTransition_sym_ne_one hba, stackOfList]
    · rw [tkStep_append_singleton]
      by_cases hba : b = a
      · subst hba
        fin_cases q
        · simp [transducerTransition_sym_eq_zero]
        · simp [transducerTransition_sym_eq_one]
      · fin_cases q
        · simp [hba, transducerTransition_sym_ne_zero hba]
        · simp [hba, transducerTransition_sym_ne_one hba]

/-- Multi-step execution of `𝒯_k` on a finite word `w`, starting from `(q, s)`. -/
def tkRun {k : ℕ} (q : Fin 2) (s : List (Fin k)) :
    List (Fin k) → Fin 2 × List (Fin k) × List (OutSym k)
  | [] => (q, s, [])
  | a :: as =>
    let r₁ := tkStep q s a
    let r₂ := tkRun r₁.1 r₁.2.1 as
    (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2)

@[simp]
theorem tkRun_nil {k : ℕ} (q : Fin 2) (s : List (Fin k)) :
    tkRun q s [] = (q, s, []) := by rfl

theorem tkRun_cons {k : ℕ} (q : Fin 2) (s : List (Fin k)) (a : Fin k) (as : List (Fin k)) :
    tkRun q s (a :: as) =
      let r₁ := tkStep q s a
      let r₂ := tkRun r₁.1 r₁.2.1 as
      (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2) := by rfl

theorem tkRun_append {k : ℕ} (q : Fin 2) (s : List (Fin k)) (u v : List (Fin k)) :
    tkRun q s (u ++ v) =
      let r₁ := tkRun q s u
      let r₂ := tkRun r₁.1 r₁.2.1 v
      (r₂.1, r₂.2.1, r₁.2.2 ++ r₂.2.2) := by
  induction u generalizing q s with
  | nil => simp [tkRun]
  | cons a us ih =>
    simp only [List.cons_append, tkRun_cons, ih, List.append_assoc]

theorem tkRun_stack {k : ℕ} (q : Fin 2) (s : List (Fin k)) (w : List (Fin k)) :
    (tkRun q s w).2.1 = w.foldl pushReduce s := by
  induction w generalizing q s with
  | nil => rfl
  | cons a ws ih =>
    simp only [tkRun_cons, List.foldl_cons, ih, tkStep_stack]

theorem finiteRun_tkRun {k : ℕ} (q : Fin 2) (s : List (Fin k)) (w : List (Fin k)) :
    (transducer k).FiniteRun
      ⟨q, stackOfList s⟩ w (tkRun q s w).2.2 ⟨(tkRun q s w).1, stackOfList (tkRun q s w).2.1⟩ := by
  induction w generalizing q s with
  | nil => exact .nil _
  | cons a ws ih =>
    exact .cons (runStep_tkStep q s a) (ih (tkStep q s a).1 (tkStep q s a).2.1)

/-- Lemma `lem:stack` (`main.tex` lines 359–363): after reading a word `w` from the initial
configuration, the stack content of `𝒯_k` is `⊥ ŵ` where `ŵ = reduceWord w` is the unique
irreducible word such that `w →* ŵ`. -/
theorem transducer_stack_after_word {k : ℕ} {w : List (Fin k)} {out : List (OutSym k)}
    {C : Config (StackSym k) (Fin 2)}
    (hrun : (transducer k).FiniteRun (transducer k).initConfig w out C) :
    C.stack = stackOfList (reduceWord w) ∧
      Relation.ReflTransGen (@RewriteStep (Fin k)) w (reduceWord w) ∧
      Relation.Normal (@RewriteStep (Fin k)) (reduceWord w) ∧
      ∀ wHat, Relation.ReflTransGen (@RewriteStep (Fin k)) w wHat →
        Relation.Normal (@RewriteStep (Fin k)) wHat → wHat = reduceWord w := by
  have hsim := finiteRun_tkRun (k := k) 0 [] w
  have hinit : (⟨0, stackOfList ([] : List (Fin k))⟩ : Config (StackSym k) (Fin 2)) =
      (transducer k).initConfig := by
    rw [stackOfList_nil, transducer_initConfig]
  rw [hinit] at hsim
  have hC : C = ⟨(tkRun 0 [] w).1, stackOfList (tkRun 0 [] w).2.1⟩ :=
    (hrun.deterministic (transducer_isDeterministic k) hsim).2
  refine ⟨?_, reflTransGen_reduceWord w, normal_reduceWord w,
    fun wHat h1 h2 ↦ reduceWord_eq_of_reflTransGen_normal h1 h2⟩
  rw [hC, tkRun_stack, ← reduceWord_eq_foldl]

/-- The canonical infinite run of `𝒯_k` on any infinite sequence `x : ℕ → Fin k`. -/
def transducerInfiniteRun {k : ℕ} (x : ℕ → Fin k) : (transducer k).InfiniteRun x where
  configs n :=
    let r := tkRun 0 [] (prefixWord x n)
    ⟨r.1, stackOfList r.2.1⟩
  outputs n :=
    let r := tkRun 0 [] (prefixWord x n)
    (tkStep r.1 r.2.1 (x n)).2.2
  init := by
    simp [transducer_initConfig]
  step n := by
    dsimp only
    rw [prefixWord_succ, tkRun_append]
    simpa [tkRun] using runStep_tkStep (tkRun 0 [] (prefixWord x n)).1
      (tkRun 0 [] (prefixWord x n)).2.1 (x n)

/-- Every infinite input sequence `x : ℕ → Fin k` admits a unique infinite run in `𝒯_k`. -/
theorem transducer_existsUnique_infiniteRun {k : ℕ} (x : ℕ → Fin k) :
    ∃! _ : (transducer k).InfiniteRun x, True :=
  ⟨transducerInfiniteRun x, trivial, fun r _ ↦
    r.unique_of_isDeterministic (transducer_isDeterministic k) (transducerInfiniteRun x)⟩

theorem transducerInfiniteRun_outputPrefix {k : ℕ} (x : ℕ → Fin k) (n : ℕ) :
    (transducerInfiniteRun x).outputPrefix n = (tkRun 0 [] (prefixWord x n)).2.2 := by
  have h1 := (transducerInfiniteRun x).finiteRun_prefix n
  have h2 := finiteRun_tkRun (k := k) 0 [] (prefixWord x n)
  rw [show (⟨0, stackOfList ([] : List (Fin k))⟩ : Config (StackSym k) (Fin 2)) =
      (transducer k).initConfig by rw [stackOfList_nil, transducer_initConfig]] at h2
  exact (h1.deterministic (transducer_isDeterministic k) h2).1

/-- After reading the first `m` palindrome blocks `w₁ w̃₁ ⋯ w_m w̃_m`, the stack of `𝒯_k` contains
only the bottom symbol `⊥` (`main.tex` lines 366–369). -/
theorem transducer_stack_after_cumBlockLen {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ((transducerInfiniteRun (targetSeq k hk)).configs (cumBlockLen k m)).stack =
      [StackSym.bot] := by
  have hred : reduceWord (prefixWord (targetSeq k hk) (cumBlockLen k m)) = [] := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prefixWord_targetSeq_cumBlockLen_succ, reduceWord_append, ih, List.nil_append,
        blockWord_eq_append_reverse, reduceWord_append_reverse, reduceWord_nil]
  have h := (transducer_stack_after_word
    ((transducerInfiniteRun (targetSeq k hk)).finiteRun_prefix (cumBlockLen k m))).1
  rw [h, hred, stackOfList_nil]

/-! ## Explicit Left-Inverse Decoder and Injectivity (`IsOneToOne`) -/

/-- One step of the inverse pushdown decoder (`E'`, `main.tex:240–258`) on bottom-up stack `s`
and output symbol `y : OutSym k`, returning `(nextStack, decodedSymbols)`. -/
def decodeStep {k : ℕ} (s : List (Fin k)) : OutSym k → List (Fin k) × List (Fin k)
  | .sym a => (s ++ [a], [a])
  | .tri =>
    match s.reverse with
    | a :: rest => (rest.reverse, [a])
    | [] => ([], [])
  | .sq =>
    match s.reverse with
    | a :: b :: rest => (rest.reverse, [a, b])
    | _ => ([], [])

/-- Iterated decoder reading a word `ys : List (OutSym k)` starting from bottom-up stack `s`. -/
def decodeWord {k : ℕ} (s : List (Fin k)) : List (OutSym k) → List (Fin k) × List (Fin k)
  | [] => (s, [])
  | y :: ys =>
    let r₁ := decodeStep s y
    let r₂ := decodeWord r₁.1 ys
    (r₂.1, r₁.2 ++ r₂.2)

@[simp]
theorem decodeWord_nil {k : ℕ} (s : List (Fin k)) : decodeWord s [] = (s, []) := by rfl

theorem decodeWord_append {k : ℕ} (s : List (Fin k)) (ys₁ ys₂ : List (OutSym k)) :
    decodeWord s (ys₁ ++ ys₂) =
      let r₁ := decodeWord s ys₁
      let r₂ := decodeWord r₁.1 ys₂
      (r₂.1, r₁.2 ++ r₂.2) := by
  induction ys₁ generalizing s with
  | nil => simp [decodeWord]
  | cons y ys ih =>
    simp only [List.cons_append, decodeWord, ih, List.append_assoc]

theorem decodeWord_prefix_mono {k : ℕ} (s : List (Fin k)) {ys₁ ys₂ : List (OutSym k)}
    (h : ys₁ <+: ys₂) :
    (decodeWord s ys₁).2 <+: (decodeWord s ys₂).2 := by
  rcases h with ⟨t, rfl⟩
  rw [decodeWord_append]
  exact List.prefix_append _ _

private theorem fin2_eq_zero_or_one (q : Fin 2) : q = 0 ∨ q = 1 := by
  fin_cases q <;> simp

private theorem decodeWord_tkRun_invariant {k : ℕ} (w : List (Fin k)) :
    let r := tkRun 0 [] w
    (r.1 = 0 → decodeWord [] r.2.2 = (r.2.1, w)) ∧
    (r.1 = 1 → ∃ (a : Fin k) (w₀ : List (Fin k)),
      w = w₀ ++ [a] ∧ decodeWord [] r.2.2 = (r.2.1 ++ [a], w₀)) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [tkRun]
  | append_singleton w c ih =>
    rcases ih with ⟨ih0, ih1⟩
    set r := tkRun 0 [] w
    have hr_app : tkRun 0 [] (w ++ [c]) =
        let r₁ := tkStep r.1 r.2.1 c
        (r₁.1, r₁.2.1, r.2.2 ++ r₁.2.2) := by
      simp [r, tkRun_append, tkRun]
    dsimp only
    rw [hr_app]
    dsimp only
    rcases fin2_eq_zero_or_one r.1 with hq | hq
    · have hdec := ih0 hq
      rcases r.2.1.eq_nil_or_concat with hnil | ⟨t, b, hcat⟩
      · rw [hq, hnil, tkStep_nil]
        simp only [↓reduceIte, decodeWord_append, hdec, hnil, decodeWord, decodeStep,
          List.append_nil, List.nil_append]
        exact ⟨fun _ ↦ trivial, fun h ↦ nomatch h⟩
      · rw [List.concat_eq_append] at hcat
        rw [hq, hcat, tkStep_append_singleton]
        by_cases hbc : b = c
        · subst hbc
          simp only [↓reduceIte, List.append_nil]
          constructor
          · intro h; cases h
          · intro _
            exact ⟨b, w, rfl, by rw [hdec, hcat]⟩
        · simp only [hbc, ↓reduceIte, decodeWord_append, hdec, decodeWord, decodeStep,
            List.append_nil, List.append_assoc]
          rw [hcat]
          exact ⟨fun _ ↦ by simp [List.append_assoc], fun h ↦ nomatch h⟩
    · rcases ih1 hq with ⟨a, w₀, hw, hdec⟩
      rcases r.2.1.eq_nil_or_concat with hnil | ⟨t, b, hcat⟩
      · rw [hq, hnil, tkStep_nil]
        simp only [Fin.reduceEq, ↓reduceIte, decodeWord_append, hdec, hnil, List.nil_append]
        refine ⟨fun _ ↦ ?_, fun h ↦ nomatch h⟩
        simp [decodeWord, decodeStep, hw, List.append_assoc]
      · rw [List.concat_eq_append] at hcat
        rw [hq, hcat, tkStep_append_singleton]
        by_cases hbc : b = c
        · subst hbc
          simp only [↓reduceIte, Fin.reduceEq, decodeWord_append, hdec, hcat]
          refine ⟨fun _ ↦ ?_, fun h ↦ nomatch h⟩
          simp only [decodeWord, decodeStep, List.append_assoc,
            List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.reverse_reverse, List.append_nil, hw]
        · simp only [hbc, ↓reduceIte, Fin.reduceEq, decodeWord_append, hdec, hcat]
          refine ⟨fun _ ↦ ?_, fun h ↦ nomatch h⟩
          simp only [decodeWord, decodeStep, List.reverse_append, List.reverse_cons,
            List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse,
            List.append_nil, List.append_assoc, hw]

theorem prefixWord_prefix_decodeWord_succ {k : ℕ} (x : ℕ → Fin k) (n : ℕ) :
    prefixWord x n <+: (decodeWord [] ((transducerInfiniteRun x).outputPrefix (n + 1))).2 := by
  rw [transducerInfiniteRun_outputPrefix]
  have hinv := decodeWord_tkRun_invariant (prefixWord x (n + 1))
  rcases fin2_eq_zero_or_one (tkRun 0 [] (prefixWord x (n + 1))).1 with hq | hq
  · rw [hinv.1 hq, prefixWord_succ]
    exact List.prefix_append _ _
  · rcases hinv.2 hq with ⟨a, w₀, hw, hdec⟩
    rw [hdec]
    have hlen : w₀.length = n := by
      have := congrArg List.length hw
      simp at this
      omega
    have heq : w₀ = prefixWord x n := by
      have h1 := congrArg (List.take n) hw
      rw [prefixWord_succ, List.take_left' (length_prefixWord x n), List.take_left' hlen] at h1
      exact h1.symm
    rw [heq]

private theorem outputPrefix_prefix_of_outputSeq_eq {A B Z Q : Type*}
    {T : PushdownTransducer A B Z Q} {x₁ x₂ : ℕ → A}
    {r₁ : T.InfiniteRun x₁} {r₂ : T.InfiniteRun x₂}
    (hseq : r₁.outputSeq = r₂.outputSeq) {n₁ n₂ : ℕ}
    (hle : (r₁.outputPrefix n₁).length ≤ (r₂.outputPrefix n₂).length) :
    r₁.outputPrefix n₁ <+: r₂.outputPrefix n₂ := by
  have htake : (r₂.outputPrefix n₂).take (r₁.outputPrefix n₁).length = r₁.outputPrefix n₁ := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left hle]
    · intro i hi₁ hi₂
      have hi₂' : i < (r₂.outputPrefix n₂).length := lt_of_lt_of_le hi₂ hle
      have h1 := r₁.outputSeq_eq_some_of_lt hi₂
      have h2 := r₂.outputSeq_eq_some_of_lt hi₂'
      rw [hseq] at h1
      have heq := Option.some.inj (h2.symm.trans h1)
      simpa [List.getElem_take] using heq
  have happ := List.take_append_drop (r₁.outputPrefix n₁).length (r₂.outputPrefix n₂)
  rw [htake] at happ
  exact ⟨(r₂.outputPrefix n₂).drop (r₁.outputPrefix n₁).length, happ⟩

/-- The transducer `𝒯_k` realizes a one-to-one function on infinite sequences
(`main.tex` line 240, 272). -/
theorem transducer_isOneToOne (k : ℕ) : (transducer k).IsOneToOne := by
  rw [PushdownTransducer.isOneToOne_iff]
  intro x₁ x₂ r₁ r₂ hseq
  have hr₁ : r₁ = transducerInfiniteRun x₁ :=
    r₁.unique_of_isDeterministic (transducer_isDeterministic k) _
  have hr₂ : r₂ = transducerInfiniteRun x₂ :=
    r₂.unique_of_isDeterministic (transducer_isDeterministic k) _
  subst hr₁
  subst hr₂
  funext n
  have hp₁ := prefixWord_prefix_decodeWord_succ x₁ (n + 1)
  have hp₂ := prefixWord_prefix_decodeWord_succ x₂ (n + 1)
  have hpref_eq : prefixWord x₁ (n + 1) = prefixWord x₂ (n + 1) := by
    rcases le_total
        ((transducerInfiniteRun x₁).outputPrefix (n + 2)).length
        ((transducerInfiniteRun x₂).outputPrefix (n + 2)).length with hle | hle
    · have hpre := outputPrefix_prefix_of_outputSeq_eq hseq hle
      have hp₁' := hp₁.trans (decodeWord_prefix_mono [] hpre)
      rcases hp₁' with ⟨t₁, ht₁⟩
      rcases hp₂ with ⟨t₂, ht₂⟩
      have h1 := congrArg (List.take (n + 1)) (ht₁.trans ht₂.symm)
      simpa [List.take_left' (length_prefixWord x₁ (n + 1)),
        List.take_left' (length_prefixWord x₂ (n + 1))] using h1
    · have hpre := outputPrefix_prefix_of_outputSeq_eq hseq.symm hle
      have hp₂' := hp₂.trans (decodeWord_prefix_mono [] hpre)
      rcases hp₁ with ⟨t₁, ht₁⟩
      rcases hp₂' with ⟨t₂, ht₂⟩
      have h1 := congrArg (List.take (n + 1)) (ht₁.trans ht₂.symm)
      simpa [List.take_left' (length_prefixWord x₁ (n + 1)),
        List.take_left' (length_prefixWord x₂ (n + 1))] using h1
  have hget := congrArg (fun l ↦ l[n]?) hpref_eq
  simp only [List.getElem?_eq_getElem (show n < (prefixWord x₁ (n + 1)).length by simp),
    List.getElem?_eq_getElem (show n < (prefixWord x₂ (n + 1)).length by simp),
    getElem_prefixWord, Option.some.injEq] at hget
  exact hget

/-! ## End-State Behavior After Palindrome Blocks `w_n w̃_n` -/

theorem lexWord_starts_with_zeros {k n : ℕ} (hk : 0 < k) :
    List.replicate n (⟨0, hk⟩ : Fin k) <+: lexWord k n := by
  have hhead : ∃ rest, allWordsLex k n = List.replicate n (⟨0, hk⟩ : Fin k) :: rest := by
    induction n with
    | zero => exact ⟨[], allWordsLex_zero k⟩
    | succ n ih =>
      rcases ih with ⟨rest, hrest⟩
      have hfin : ∃ tl, List.finRange k = ⟨0, hk⟩ :: tl := by
        cases k with
        | zero => omega
        | succ k' => exact ⟨(List.finRange (k' + 1)).tail, by simp [List.finRange_succ]⟩
      rcases hfin with ⟨tl, htl⟩
      rw [allWordsLex_succ, htl, List.flatMap_cons, hrest, List.map_cons, List.cons_append]
      exact ⟨_, rfl⟩
  rcases hhead with ⟨rest, hrest⟩
  exact ⟨rest.flatten, by simp [lexWord_eq_flatten, hrest]⟩

/-- For `k ≥ 1` and `n ≥ 2`, `blockWord k n` ends with `[0, 0]`, so reading it from any state
`q` with empty stack `[⊥]` ends in state `1` with stack `[⊥]`. -/
theorem tkRun_blockWord_state_eq_one {k n : ℕ} (hk : 0 < k) (hn : 2 ≤ n) (q : Fin 2) :
    (tkRun q [] (blockWord k n)).1 = 1 ∧ (tkRun q [] (blockWord k n)).2.1 = [] := by
  have hstk : (tkRun q [] (blockWord k n)).2.1 = [] := by
    rw [tkRun_stack, ← reduceWord_eq_foldl, blockWord_eq_append_reverse]
    exact reduceWord_append_reverse (lexWord k n)
  refine ⟨?_, hstk⟩
  rcases lexWord_starts_with_zeros (n := n) hk with ⟨rest, hrest⟩
  have hrep : List.replicate n (⟨0, hk⟩ : Fin k) =
      [⟨0, hk⟩, ⟨0, hk⟩] ++ List.replicate (n - 2) (⟨0, hk⟩ : Fin k) := by
    have : n = 2 + (n - 2) := by omega
    conv_lhs => rw [this]
    rw [List.replicate_add]
    rfl
  set z₀ : Fin k := ⟨0, hk⟩
  set u := lexWord k n ++ (List.replicate (n - 2) z₀ ++ rest).reverse
  have hblk : blockWord k n = u ++ [z₀, z₀] := by
    have hrev_lex : (lexWord k n).reverse =
        (List.replicate (n - 2) z₀ ++ rest).reverse ++ [z₀, z₀] := by
      have hlex : lexWord k n = [z₀, z₀] ++ (List.replicate (n - 2) z₀ ++ rest) := by
        rw [← hrest, hrep, List.append_assoc]
      rw [hlex, List.reverse_append]
      rfl
    rw [blockWord_eq_append_reverse, hrev_lex]
    simp [u, List.append_assoc]
  have hred_u : reduceWord u = [] := by
    have h1 : reduceWord (u ++ [z₀, z₀]) = [] := by
      rw [← hblk, blockWord_eq_append_reverse]
      exact reduceWord_append_reverse (lexWord k n)
    have h2 : reduceWord [z₀, z₀] = [] := reduceWord_pair_eq_nil z₀
    rw [reduceWord_append, h2, List.append_nil] at h1
    have h3 : reduceWord (reduceWord u) = reduceWord u :=
      (reduceWord_eq_of_reflTransGen_normal .refl (normal_reduceWord u)).symm
    rwa [h3] at h1
  have hu_stk : (tkRun q [] u).2.1 = [] := by
    rw [tkRun_stack, ← reduceWord_eq_foldl]
    exact hred_u
  rw [hblk, tkRun_append]
  dsimp only
  rw [hu_stk]
  set q₁ := (tkRun q [] u).1
  have hstep1 : (tkStep q₁ [] z₀).1 = 0 ∧ (tkStep q₁ [] z₀).2.1 = [z₀] := by
    rw [tkStep_nil]
    rcases fin2_eq_zero_or_one q₁ with hq₁ | hq₁ <;> simp [hq₁]
  simp only [tkRun_cons, tkRun_nil, hstep1.1, hstep1.2]
  have hstep2 := tkStep_append_singleton (k := k) 0 [] z₀ z₀
  simp only [List.nil_append, ↓reduceIte] at hstep2
  simp [hstep2]

/-- In the infinite run of `𝒯_k` on `targetSeq k hk`, the state at block boundary `cumBlockLen k m`
is `0` for `m = 0` and `1` for every `m ≥ 2` (so entering state `≤` exiting state on every block
`w_{m+1} w̃_{m+1}`). -/
theorem transducerInfiniteRun_state_le_next {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ((transducerInfiniteRun (targetSeq k hk)).configs (cumBlockLen k m)).state.val ≤
      ((transducerInfiniteRun (targetSeq k hk)).configs (cumBlockLen k (m + 1))).state.val := by
  cases m with
  | zero =>
    simp [transducerInfiniteRun]
  | succ m' =>
    have hrun := (transducerInfiniteRun (targetSeq k hk)).finiteRun_segment
      (cumBlockLen k (m' + 1)) (blockWord k (m' + 2)).length
    rw [segment_targetSeq_eq_blockWord hk (m' + 1), ← cumBlockLen_succ] at hrun
    set C₁ := (transducerInfiniteRun (targetSeq k hk)).configs (cumBlockLen k (m' + 1))
    set C₂ := (transducerInfiniteRun (targetSeq k hk)).configs (cumBlockLen k (m' + 2))
    have hstk₁ : C₁.stack = stackOfList [] := transducer_stack_after_cumBlockLen hk (m' + 1)
    have hC₁ : C₁ = ⟨C₁.state, stackOfList []⟩ := Config.ext rfl hstk₁
    rw [hC₁] at hrun
    have hsim := finiteRun_tkRun C₁.state [] (blockWord k (m' + 2))
    have hC₂ : C₂ = ⟨(tkRun C₁.state [] (blockWord k (m' + 2))).1,
        stackOfList (tkRun C₁.state [] (blockWord k (m' + 2))).2.1⟩ :=
      (hrun.deterministic (transducer_isDeterministic k) hsim).2
    have hst₂ : C₂.state = 1 := by
      rw [hC₂]
      exact (tkRun_blockWord_state_eq_one hk (by omega) C₁.state).1
    rw [hst₂]
    exact Nat.le_of_lt_succ C₁.state.isLt

end Papers.arxiv_2205_00734
