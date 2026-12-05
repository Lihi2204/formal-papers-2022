module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans de Nivelle, Dina Muktubayeva,
   "Generating Tokenizers with Flat Automata", arXiv:2209.10313,
   https://arxiv.org/abs/2209.10313, DOI: https://doi.org/10.4204/EPTCS.370.5. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10313.Reachability

/-!
# Concrete Acceptor and Classifier Examples (`Ex_ident`, `Ex_while`, `Ex_classifier`)

This module formalizes Examples `Ex_ident`, `Ex_while`, and `Ex_classifier` from Hans de Nivelle
and Dina Muktubayeva, *Generating Tokenizers with Flat Automata* (`arXiv:2209.10313`, GandALF
2022) over the 7-bit ASCII alphabet `Ascii := Fin 128`, together with joint non-vacuity witnesses
for determinization and compiling witnesses supporting `Papers/arxiv_2209_10313/README.md`
`## Formalization Notes`.

## Main definitions

* `Ascii`: the 7-bit ASCII well-ordered alphabet `Fin 128`.
* `identAcceptor`: 2-state standard-identifier acceptor (`Ex_ident`).
* `whileAcceptor`: 5-state `"while"` acceptor (`Ex_while`).
* `IdentWhileToken`, `identWhileClassifier`: literal 10-state nondeterministic identifier/`"while"`
  classifier `C_E[I : A_id, W : A_while]` (`Ex_classifier`, with the `(c_⊥, 0)` self-loop of
  Definition 5.2).
* `constErrorSink`, `identWhileClassifierRepaired`: repaired base error classifier with
  `{ (c_⊥, #) }` (no self-loop) and resulting repaired identifier/`"while"` classifier.

## Main results

* `mem_language_identAcceptor`: `identAcceptor` accepts exactly words starting with an ASCII letter
  followed by zero or more letters, digits, or `'_'` (`Ex_ident`).
* `mem_language_whileAcceptor`: `whileAcceptor` accepts exactly `["while"]` (`Ex_while`).
* `wellFormed_identWhileClassifier`, `classify_identWhile_while`, `classify_identWhile_while1`,
  `classify_identWhile_digit`, `classify_identWhile_zero_a_literal`,
  `classify_identWhileRepaired_zero_a`, `classify_determinize_identWhile`: well-formedness,
  classification examples, literal `(c_⊥, 0)` self-loop counterexample + sink repair, and concrete
  determinization witness (`Ex_classifier`).
* `optional_eps_language`, `absolute_offset_out_of_bounds_witness`: formalization-note witnesses
  for `Def_two_more` (`‖A_ε‖ = 0`) and `Def_determinization` step 5 (relative vs. absolute offset).
-/

namespace Papers.arxiv_2209_10313

public section

section AsciiAlphabet

/-- The 7-bit ASCII alphabet `{0, …, 127}` ordered by standard ASCII code point. -/
abbrev Ascii := Fin 128

/-- Construct an ASCII symbol from a code point `< 128`. -/
abbrev ascii (n : ℕ) (h : n < 128 := by decide) : Ascii := ⟨n, h⟩

/-- ASCII `'0'` (48). -/
abbrev ch0 : Ascii := ascii 48
/-- ASCII `'1'` (49). -/
abbrev ch1 : Ascii := ascii 49
/-- ASCII `'9'` (57). -/
abbrev ch9 : Ascii := ascii 57
/-- ASCII `'A'` (65). -/
abbrev chA : Ascii := ascii 65
/-- ASCII `'Z'` (90). -/
abbrev chZ : Ascii := ascii 90
/-- ASCII `'_'` (95). -/
abbrev chUnderscore : Ascii := ascii 95
/-- ASCII `'a'` (97). -/
abbrev cha : Ascii := ascii 97
/-- ASCII `'e'` (101). -/
abbrev che : Ascii := ascii 101
/-- ASCII `'f'` (102). -/
abbrev chf : Ascii := ascii 102
/-- ASCII `'h'` (104). -/
abbrev chh : Ascii := ascii 104
/-- ASCII `'i'` (105). -/
abbrev chi : Ascii := ascii 105
/-- ASCII `'l'` (108). -/
abbrev chl : Ascii := ascii 108
/-- ASCII `'o'` (111). -/
abbrev cho : Ascii := ascii 111
/-- ASCII `'r'` (114). -/
abbrev chr : Ascii := ascii 114
/-- ASCII `'w'` (119). -/
abbrev chw : Ascii := ascii 119
/-- ASCII `'z'` (122). -/
abbrev chz : Ascii := ascii 122

/-- The ASCII word `"while"`. -/
abbrev wordWhile : List Ascii := [chw, chh, chi, chl, che]

/-- The ASCII word `"for"`. -/
abbrev wordFor : List Ascii := [chf, cho, chr]

/-- ASCII digit predicate (`'0' ≤ c ≤ '9'`). -/
abbrev isAsciiDigit (c : Ascii) : Prop := 48 ≤ c.val ∧ c.val ≤ 57

/-- ASCII upper-case letter predicate (`'A' ≤ c ≤ 'Z'`). -/
abbrev isAsciiUpper (c : Ascii) : Prop := 65 ≤ c.val ∧ c.val ≤ 90

/-- ASCII lower-case letter predicate (`'a' ≤ c ≤ 'z'`). -/
abbrev isAsciiLower (c : Ascii) : Prop := 97 ≤ c.val ∧ c.val ≤ 122

/-- ASCII letter predicate (`'A'..'Z'` or `'a'..'z'`). -/
abbrev isAsciiLetter (c : Ascii) : Prop := isAsciiUpper c ∨ isAsciiLower c

/-- Identifier continuation character predicate (digit, letter, or `'_'`). -/
abbrev isIdentCont (c : Ascii) : Prop := isAsciiDigit c ∨ isAsciiLetter c ∨ c.val = 95

/-- Closed-interval Boolean border function `[lo, hi]`. -/
noncomputable def rangeBool (lo hi : Ascii) : BorderFunc Ascii Bool :=
  BorderFunc.interBool (BorderFunc.geBool lo) (BorderFunc.leBool hi)

theorem eval_rangeBool (lo hi c : Ascii) :
    (rangeBool lo hi).eval c = decide (lo ≤ c ∧ c ≤ hi) := by
  simp only [rangeBool, BorderFunc.eval_interBool, BorderFunc.eval_geBool, BorderFunc.eval_leBool]
  by_cases h1 : lo ≤ c <;> by_cases h2 : c ≤ hi <;> simp [h1, h2]

/-- Singleton Boolean border function `{c}`. -/
noncomputable def singleBool (a : Ascii) : BorderFunc Ascii Bool :=
  rangeBool a a

theorem eval_singleBool (a c : Ascii) :
    (singleBool a).eval c = decide (c = a) := by
  rw [singleBool, eval_rangeBool]
  by_cases h : c = a
  · subst h; simp
  · have hnot : ¬ (a ≤ c ∧ c ≤ a) := fun ⟨h1, h2⟩ ↦ h (le_antisymm h2 h1)
    simp [h, hnot]

/-- Single-character acceptor recognizing `{[a]}` (`Def_acc_from_borderfunc`). -/
noncomputable def charAcceptor (a : Ascii) : Acceptor Ascii :=
  Acceptor.ofBorderFunc (singleBool a)

theorem mem_language_charAcceptor (a : Ascii) (w : List Ascii) :
    w ∈ (charAcceptor a).language ↔ w = [a] := by
  rw [charAcceptor, Acceptor.mem_language_ofBorderFunc]
  constructor
  · rintro ⟨c, rfl, hc⟩
    rw [eval_singleBool, decide_eq_true_eq] at hc
    rw [hc]
  · rintro rfl
    exact ⟨a, rfl, by rw [eval_singleBool]; simp⟩

end AsciiAlphabet

section ExampleIdent

/-- Boolean border function for ASCII letters `['A'..'Z'] ∪ ['a'..'z']`. -/
private noncomputable def letterBool : BorderFunc Ascii Bool :=
  BorderFunc.unionBool (rangeBool chA chZ) (rangeBool cha chz)

private theorem eval_letterBool (c : Ascii) :
    letterBool.eval c = true ↔ isAsciiLetter c := by
  simp only [letterBool, BorderFunc.eval_unionBool, eval_rangeBool, Bool.or_eq_true,
    decide_eq_true_eq, Fin.le_iff_val_le_val, chA, chZ, cha, chz, ascii]

/-- Boolean border function for identifier continuation symbols (digits, letters, `'_'`). -/
private noncomputable def identContBool : BorderFunc Ascii Bool :=
  BorderFunc.unionBool (rangeBool ch0 ch9)
    (BorderFunc.unionBool letterBool (singleBool chUnderscore))

private theorem eval_identContBool (c : Ascii) :
    identContBool.eval c = true ↔ isIdentCont c := by
  simp only [identContBool, BorderFunc.eval_unionBool, eval_rangeBool, eval_singleBool,
    Bool.or_eq_true, decide_eq_true_eq, Fin.le_iff_val_le_val, Fin.ext_iff, ch0, ch9,
    chUnderscore, ascii, eval_letterBool]

/-- Concrete 2-state standard identifier acceptor (`Ex_ident`, `main.tex` L464–488). -/
noncomputable def identAcceptor : Acceptor Ascii where
  states :=
    [ { eps := ∅, trans := letterBool.map fun b ↦ if b then some 1 else none },
      { eps := {1}, trans := identContBool.map fun b ↦ if b then some 0 else none } ]
  eps_valid i hi j hj := by
    match i with
    | 0 => simp at hj
    | 1 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, Finset.mem_singleton] at hj
      subst hj; simp
    | i + 2 =>
      simp only [List.length_cons, List.length_nil] at hi
      omega
  trans_valid i hi σ _ j hfun := by
    have hev := BorderFunc.eval_eq_of_toFun_eq_some hfun
    match i with
    | 0 =>
      simp only [List.getElem_cons_zero, BorderFunc.eval_map] at hev
      split_ifs at hev
      simp only [Option.some.injEq] at hev; subst hev; simp
    | 1 =>
      simp only [List.getElem_cons_succ, List.getElem_cons_zero, BorderFunc.eval_map] at hev
      split_ifs at hev
      simp only [Option.some.injEq] at hev; subst hev; simp
    | i + 2 =>
      simp only [List.length_cons, List.length_nil] at hi
      omega

theorem size_identAcceptor : identAcceptor.size = 2 := by
  rfl

private theorem identAcceptor_step_from_one (u : List Ascii) (c : Ascii) (hc : isIdentCont c) :
    identAcceptor.Step (1, u) (1, u ++ [c]) := by
  refine Acceptor.Step.char 1 (by rw [size_identAcceptor]; omega) u c 0 ?_ 1 (by omega)
  simp only [identAcceptor, List.getElem_cons_succ, List.getElem_cons_zero, BorderFunc.eval_map]
  rw [(eval_identContBool c).2 hc]
  rfl

private theorem identAcceptor_steps_from_one (u rest : List Ascii)
    (hrest : ∀ x ∈ rest, isIdentCont x) :
    identAcceptor.Steps (1, u) (1, u ++ rest) := by
  induction rest generalizing u with
  | nil => simp only [List.append_nil]; exact Acceptor.Steps.refl
  | cons c tl ih =>
    have hstep : identAcceptor.Step (1, u) (1, u ++ [c]) :=
      identAcceptor_step_from_one u c (hrest c (List.mem_cons_self ..))
    have htl := ih (u ++ [c]) (fun x hx ↦ hrest x (List.mem_cons_of_mem _ hx))
    simpa [List.append_assoc] using Acceptor.Steps.head hstep htl

/-- Exact language characterization for `identAcceptor` (`Ex_ident`): a word is accepted iff it
starts with an ASCII letter followed by zero or more digits, letters, or underscores. -/
theorem mem_language_identAcceptor (w : List Ascii) :
    w ∈ identAcceptor.language ↔
      ∃ (c : Ascii) (rest : List Ascii),
        w = c :: rest ∧ isAsciiLetter c ∧ ∀ x ∈ rest, isIdentCont x := by
  rw [Acceptor.mem_language_iff, Acceptor.accepts_iff]
  constructor
  · intro hsteps
    obtain ⟨k, hk⟩ := Acceptor.steps_iff_exists_stepsN.1 hsteps
    have hinv : ∀ n c₁ c₂, identAcceptor.StepsN n c₁ c₂ →
        ((c₁ = (0, [])) →
          c₂ = (0, []) ∨
          ((c₂.1 = 1 ∨ c₂.1 = 2) ∧
            ∃ (c : Ascii) (rest : List Ascii),
              c₂.2 = c :: rest ∧ isAsciiLetter c ∧ ∀ x ∈ rest, isIdentCont x)) ∧
        (((c₁.1 = 1 ∨ c₁.1 = 2) ∧
          ∃ (c : Ascii) (rest : List Ascii),
            c₁.2 = c :: rest ∧ isAsciiLetter c ∧ ∀ x ∈ rest, isIdentCont x) →
          ((c₂.1 = 1 ∨ c₂.1 = 2) ∧
            ∃ (c : Ascii) (rest : List Ascii),
              c₂.2 = c :: rest ∧ isAsciiLetter c ∧ ∀ x ∈ rest, isIdentCont x)) := by
      intro n c₁ c₂ hr
      induction hr with
      | refl c => exact ⟨fun h ↦ Or.inl h, fun h ↦ h⟩
      | @head m c₁ c₂ c₃ hstep _ ih =>
        constructor
        · intro h1
          subst h1
          cases hstep with
          | eps _ _ _ j hj _ _ => simp [identAcceptor] at hj
          | char _ _ _ σ j hj t ht =>
            simp only [identAcceptor, List.getElem_cons_zero, BorderFunc.eval_map] at hj
            split_ifs at hj with hlet
            simp only [Option.some.injEq] at hj
            subst hj
            have ht1 : t = 1 := by omega
            subst ht1
            exact Or.inr (ih.2 ⟨Or.inl rfl, σ, [], rfl, (eval_letterBool σ).1 hlet,
              fun _ h ↦ nomatch h⟩)
        · rintro ⟨hstate, c, rest, hw, hc, hrest⟩
          cases hstep with
          | eps s hs u j hj t ht =>
            dsimp only at hstate hw
            rcases hstate with rfl | rfl
            · simp only [identAcceptor, List.getElem_cons_succ, List.getElem_cons_zero,
                Finset.mem_singleton] at hj
              subst hj
              have ht2 : t = 2 := by omega
              subst ht2
              exact ih.2 ⟨Or.inr rfl, c, rest, hw, hc, hrest⟩
            · rw [size_identAcceptor] at hs; omega
          | char s hs u σ j hj t ht =>
            dsimp only at hstate hw
            rcases hstate with rfl | rfl
            · simp only [identAcceptor, List.getElem_cons_succ, List.getElem_cons_zero,
                BorderFunc.eval_map] at hj
              split_ifs at hj with hcont
              simp only [Option.some.injEq] at hj
              subst hj
              have ht1 : t = 1 := by omega
              subst ht1
              refine ih.2 ⟨Or.inl rfl, c, rest ++ [σ], by simp [hw], hc, fun x hx ↦ ?_⟩
              rcases List.mem_append.1 hx with h1 | h2
              · exact hrest x h1
              · rw [List.mem_singleton.1 h2]; exact (eval_identContBool σ).1 hcont
            · rw [size_identAcceptor] at hs; omega
    rcases (hinv k _ _ hk).1 rfl with h0 | ⟨_, hres⟩
    · rw [size_identAcceptor] at h0; simp at h0
    · exact hres
  · rintro ⟨c, rest, rfl, hc, hrest⟩
    have hstep0 : identAcceptor.Step (0, []) (1, [c]) := by
      refine Acceptor.Step.char 0 (by rw [size_identAcceptor]; omega) [] c 1 ?_ 1 (by omega)
      simp only [identAcceptor, List.getElem_cons_zero, BorderFunc.eval_map]
      rw [(eval_letterBool c).2 hc]
      rfl
    have hmid : identAcceptor.Steps (1, [c]) (1, c :: rest) := by
      simpa using identAcceptor_steps_from_one [c] rest hrest
    have hfin : identAcceptor.Step (1, c :: rest) (2, c :: rest) :=
      Acceptor.Step.eps 1 (by rw [size_identAcceptor]; omega) (c :: rest) 1
        (by simp [identAcceptor]) 2 (by omega)
    rw [size_identAcceptor]
    exact Acceptor.Steps.head hstep0 (Acceptor.Steps.tail hmid hfin)

end ExampleIdent

section ExampleWhile

/-- Concrete 5-state acceptor for `"while"` (`Ex_while`, `main.tex` L490–508), built by
concatenating single-character border-function acceptors (`Def_operations`). -/
noncomputable def whileAcceptor : Acceptor Ascii :=
  ((((charAcceptor chw).concat (charAcceptor chh)).concat (charAcceptor chi)).concat
    (charAcceptor chl)).concat (charAcceptor che)

theorem size_whileAcceptor : whileAcceptor.size = 5 := by
  simp only [whileAcceptor, Acceptor.size_concat, charAcceptor, Acceptor.size_ofBorderFunc]

/-- Exact language characterization for `whileAcceptor` (`Ex_while`): it accepts precisely the
5-letter word `"while"`. -/
theorem mem_language_whileAcceptor (w : List Ascii) :
    w ∈ whileAcceptor.language ↔ w = wordWhile := by
  simp only [whileAcceptor, Acceptor.mem_language_concat, mem_language_charAcceptor, wordWhile]
  constructor
  · rintro ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, ⟨_, _, rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rfl
  · rintro rfl
    exact ⟨[chw, chh, chi, chl], [che], rfl,
      ⟨[chw, chh, chi], [chl], rfl,
        ⟨[chw, chh], [chi], rfl, ⟨[chw], [chh], rfl, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

end ExampleWhile

section ExampleClassifier

/-- Token set `{E, I, W}` for `Ex_classifier` (`main.tex` L922–959). -/
inductive IdentWhileToken where
  /-- Error token `E`. -/
  | err
  /-- Identifier token `I`. -/
  | ident
  /-- Reserved-word `"while"` token `W`. -/
  | kwWhile
  deriving DecidableEq

/-- Intermediate 4-state classifier `C_E[I : A_id]`. -/
private noncomputable def identOnlyClassifier : Classifier Ascii IdentWhileToken :=
  (Classifier.constError IdentWhileToken.err).addAcceptor IdentWhileToken.ident identAcceptor

private theorem size_identOnlyClassifier : identOnlyClassifier.size = 4 := by
  simp only [identOnlyClassifier, Classifier.size_addAcceptor, Classifier.size_constError,
    size_identAcceptor]

/-- Literal 10-state classifier `C_E[I : A_id, W : A_while]` (`Ex_classifier`, `main.tex`
L922–959), starting from `C_E = (∅, { (c_⊥, 0) }, E)` (Definition 5.2, L896). -/
noncomputable def identWhileClassifier : Classifier Ascii IdentWhileToken :=
  identOnlyClassifier.addAcceptor IdentWhileToken.kwWhile whileAcceptor

theorem size_identWhileClassifier : identWhileClassifier.size = 10 := by
  simp only [identWhileClassifier, Classifier.size_addAcceptor, size_identOnlyClassifier,
    size_whileAcceptor]

/-- `identWhileClassifier` is well-formed (neither `identAcceptor` nor `whileAcceptor` accepts the
empty word). -/
theorem wellFormed_identWhileClassifier : identWhileClassifier.WellFormed := by
  have h0 : (Classifier.constError (α := Ascii) IdentWhileToken.err).WellFormed :=
    Classifier.wellFormed_constError IdentWhileToken.err
  have h1 : identOnlyClassifier.WellFormed := by
    refine Classifier.wellFormed_addAcceptor h0 IdentWhileToken.ident ?_
    rw [mem_language_identAcceptor]
    rintro ⟨_, _, h, _, _⟩
    simp at h
  refine Classifier.wellFormed_addAcceptor h1 IdentWhileToken.kwWhile ?_
  rw [mem_language_whileAcceptor]
  intro h
  simp [wordWhile] at h

private theorem errorToken_identOnly : identOnlyClassifier.errorToken = IdentWhileToken.err := by
  simp only [identOnlyClassifier, Classifier.errorToken_addAcceptor,
    Classifier.errorToken_constError]

private theorem errorToken_identWhile : identWhileClassifier.errorToken = IdentWhileToken.err := by
  simp only [identWhileClassifier, Classifier.errorToken_addAcceptor, errorToken_identOnly]

private theorem token_identOnly_eq (i : Fin identOnlyClassifier.size) :
    identOnlyClassifier.token i =
      if i.val = 3 then IdentWhileToken.ident else IdentWhileToken.err := by
  have ht := Classifier.token_addAcceptor (Classifier.constError (α := Ascii) IdentWhileToken.err)
    IdentWhileToken.ident identAcceptor i
  change identOnlyClassifier.token i = _ at ht
  rw [ht]
  by_cases h0 : i.val < (Classifier.constError (α := Ascii) IdentWhileToken.err).size
  · simp only [h0, ↓reduceDIte, Classifier.token_constError]
    have h0' : i.val = 0 := by rw [Classifier.size_constError] at h0; omega
    simp [h0']
  · simp only [h0, ↓reduceDIte, Classifier.errorToken_constError]
    have heq : (Classifier.constError (α := Ascii) IdentWhileToken.err).size + identAcceptor.size =
        3 := by simp only [Classifier.size_constError, size_identAcceptor]
    rw [heq]

private theorem token_identWhile_eq (i : Fin identWhileClassifier.size) :
    identWhileClassifier.token i =
      if i.val = 3 then IdentWhileToken.ident
      else if i.val = 9 then IdentWhileToken.kwWhile
      else IdentWhileToken.err := by
  have ht := Classifier.token_addAcceptor identOnlyClassifier IdentWhileToken.kwWhile
    whileAcceptor i
  change identWhileClassifier.token i = _ at ht
  rw [ht]
  by_cases h1 : i.val < identOnlyClassifier.size
  · simp only [h1, ↓reduceDIte, token_identOnly_eq]
    have hne9 : i.val ≠ 9 := by rw [size_identOnlyClassifier] at h1; omega
    split_ifs <;> simp_all
  · simp only [h1, ↓reduceDIte, errorToken_identOnly]
    have hne3 : i.val ≠ 3 := by rw [size_identOnlyClassifier] at h1; omega
    have heq9 : identOnlyClassifier.size + whileAcceptor.size = 9 := by
      simp only [size_identOnlyClassifier, size_whileAcceptor]
    simp only [heq9, hne3, ↓reduceIte]

/-- Exact characterization of non-error reachable states in the literal `Ex_classifier`: because
state `1` carries the self-loop `{ (c_⊥, 0) }` (`main.tex` L896, L932), states `4` and `10`
(0-based `3` and `9`) are reachable whenever `u` has a suffix in `L(A_id)` or `L(A_while)`. -/
private theorem identWhile_nonErr_iff (u : List Ascii) (i : Fin identWhileClassifier.size) :
    (identWhileClassifier.Reaches i u ∧
      identWhileClassifier.token i ≠ identWhileClassifier.errorToken) ↔
    (i.val = 3 ∧ ∃ w₁ w₂, u = w₁ ++ w₂ ∧ w₂ ∈ identAcceptor.language) ∨
    (i.val = 9 ∧ ∃ w₁ w₂, u = w₁ ++ w₂ ∧ w₂ ∈ whileAcceptor.language) := by
  have hC1_start : ∀ w₁ : List Ascii, identOnlyClassifier.Reaches identOnlyClassifier.start w₁ := by
    intro w₁
    refine (Classifier.reaches_addAcceptor_iff ..).2 (Or.inl ⟨?_, ?_⟩)
    · rw [Classifier.start_val, Classifier.size_constError]; omega
    · exact Classifier.reaches_constError IdentWhileToken.err _ w₁
  constructor
  · rintro ⟨hreach, hne⟩
    rw [token_identWhile_eq, errorToken_identWhile] at hne
    have hreach' := (Classifier.reaches_addAcceptor_iff identOnlyClassifier
      IdentWhileToken.kwWhile whileAcceptor i u).1 hreach
    rcases hreach' with ⟨hi1, hreach1⟩ | ⟨hge1, w₁, w₂, rfl, _, haccW⟩
    · have hi3 : i.val = 3 := by
        rw [size_identOnlyClassifier] at hi1
        by_contra h3
        have h9 : i.val ≠ 9 := by omega
        simp [h3, h9] at hne
      left
      have hreach0 := (Classifier.reaches_addAcceptor_iff
        (Classifier.constError (α := Ascii) IdentWhileToken.err)
        IdentWhileToken.ident identAcceptor ⟨i.val, hi1⟩ u).1 hreach1
      rcases hreach0 with ⟨hi0, _⟩ | ⟨_, w₁, w₂, rfl, _, haccI⟩
      · dsimp only at hi0; rw [Classifier.size_constError] at hi0; omega
      · refine ⟨hi3, w₁, w₂, rfl, ?_⟩
        rw [Acceptor.mem_language_iff, Acceptor.accepts_iff, size_identAcceptor]
        dsimp only at haccI
        rw [Classifier.size_constError, hi3] at haccI
        exact haccI
    · have hi9 : i.val = 9 := by
        rw [size_identOnlyClassifier] at hge1
        by_contra h9
        have h3 : i.val ≠ 3 := by omega
        simp [h3, h9] at hne
      right
      refine ⟨hi9, w₁, w₂, rfl, ?_⟩
      rw [Acceptor.mem_language_iff, Acceptor.accepts_iff, size_whileAcceptor]
      have hsub : i.val - identOnlyClassifier.size = 5 := by rw [size_identOnlyClassifier]; omega
      simpa [hsub] using haccW
  · rintro (⟨hi3, w₁, w₂, rfl, hmemI⟩ | ⟨hi9, w₁, w₂, rfl, hmemW⟩)
    · have hi1 : i.val < identOnlyClassifier.size := by rw [size_identOnlyClassifier]; omega
      have hreach1 : identOnlyClassifier.Reaches ⟨i.val, hi1⟩ (w₁ ++ w₂) := by
        refine (Classifier.reaches_addAcceptor_iff ..).2 (Or.inr ⟨?_, w₁, w₂, rfl,
          Classifier.reaches_constError IdentWhileToken.err _ w₁, ?_⟩)
        · dsimp only; rw [Classifier.size_constError]; omega
        · dsimp only
          have hsub : i.val - (Classifier.constError (α := Ascii) IdentWhileToken.err).size =
              identAcceptor.size := by rw [Classifier.size_constError, size_identAcceptor]; omega
          rw [hsub]
          exact Acceptor.accepts_iff.1 (Acceptor.mem_language_iff.1 hmemI)
      refine ⟨(Classifier.reaches_addAcceptor_iff identOnlyClassifier
          IdentWhileToken.kwWhile whileAcceptor i _).2 (Or.inl ⟨hi1, hreach1⟩), ?_⟩
      rw [token_identWhile_eq, errorToken_identWhile, hi3]
      decide
    · have hge1 : identOnlyClassifier.size ≤ i.val := by rw [size_identOnlyClassifier]; omega
      refine ⟨(Classifier.reaches_addAcceptor_iff identOnlyClassifier
          IdentWhileToken.kwWhile whileAcceptor i _).2
          (Or.inr ⟨hge1, w₁, w₂, rfl, hC1_start w₁, ?_⟩), ?_⟩
      · have hsub : i.val - identOnlyClassifier.size = whileAcceptor.size := by
          rw [size_identOnlyClassifier, size_whileAcceptor]; omega
        rw [hsub]
        exact Acceptor.accepts_iff.1 (Acceptor.mem_language_iff.1 hmemW)
      · rw [token_identWhile_eq, errorToken_identWhile, hi9]
        decide

/-- In `Ex_classifier`, `"while"` is classified as `("while", W)` (maximal state `10 > 4` resolves
the ambiguity in favor of `W`, `main.tex` L960–969). -/
theorem classify_identWhile_while :
    identWhileClassifier.classify wordWhile = (wordWhile, IdentWhileToken.kwWhile) := by
  rw [← Classifier.classifies_iff_classify_eq, Classifier.classifies_iff]
  right
  set i9 : Fin identWhileClassifier.size := ⟨9, by rw [size_identWhileClassifier]; omega⟩
  have h9 : identWhileClassifier.Reaches i9 wordWhile ∧
      identWhileClassifier.token i9 ≠ identWhileClassifier.errorToken :=
    (identWhile_nonErr_iff wordWhile i9).2
      (Or.inr ⟨rfl, [], wordWhile, rfl, (mem_language_whileAcceptor _).2 rfl⟩)
  refine ⟨List.prefix_rfl, fun u hu _ ↦ hu, i9, h9.1, h9.2, ?_, ?_⟩
  · intro j _ _
    have hlt : j.val < 10 := by simpa [size_identWhileClassifier] using j.isLt
    exact Fin.mk_le_mk.2 (by omega)
  · rw [token_identWhile_eq]; rfl

/-- In `Ex_classifier`, `"while1"` is classified by longest match as `("while1", I)`. -/
theorem classify_identWhile_while1 :
    identWhileClassifier.classify (wordWhile ++ [ch1]) =
      (wordWhile ++ [ch1], IdentWhileToken.ident) := by
  rw [← Classifier.classifies_iff_classify_eq, Classifier.classifies_iff]
  right
  set i3 : Fin identWhileClassifier.size := ⟨3, by rw [size_identWhileClassifier]; omega⟩
  have hmemI : wordWhile ++ [ch1] ∈ identAcceptor.language := by
    rw [mem_language_identAcceptor]
    refine ⟨chw, [chh, chi, chl, che, ch1], rfl, ?_, ?_⟩
    · right; decide
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (Or.inr (by decide)))
      · exact Or.inr (Or.inl (Or.inr (by decide)))
      · exact Or.inr (Or.inl (Or.inr (by decide)))
      · exact Or.inr (Or.inl (Or.inr (by decide)))
      · exact Or.inl (by decide)
  have h3 : identWhileClassifier.Reaches i3 (wordWhile ++ [ch1]) ∧
      identWhileClassifier.token i3 ≠ identWhileClassifier.errorToken :=
    (identWhile_nonErr_iff _ i3).2 (Or.inl ⟨rfl, [], wordWhile ++ [ch1], rfl, hmemI⟩)
  refine ⟨List.prefix_rfl, fun u hu _ ↦ hu, i3, h3.1, h3.2, ?_, ?_⟩
  · intro j hrj hnej
    rcases (identWhile_nonErr_iff _ j).1 ⟨hrj, hnej⟩ with ⟨hj3, _⟩ | ⟨_, w₁, w₂, heq, hmemW⟩
    · exact Fin.mk_le_mk.2 (by omega)
    · rw [mem_language_whileAcceptor] at hmemW
      subst hmemW
      have hlast := congrArg List.getLast? heq
      simp [wordWhile, ch1, che, ascii] at hlast
  · rw [token_identWhile_eq]; rfl

/-- In `Ex_classifier`, `"0"` is classified as `("", E)`. -/
theorem classify_identWhile_digit :
    identWhileClassifier.classify [ch0] = ([], IdentWhileToken.err) := by
  rw [← Classifier.classifies_iff_classify_eq, Classifier.classifies_iff]
  left
  refine ⟨?_, rfl, errorToken_identWhile.symm⟩
  intro u hu i hri
  by_contra hne
  have hcases : u = [] ∨ u = [ch0] := by
    obtain ⟨t, ht⟩ := hu
    cases u with
    | nil => exact Or.inl rfl
    | cons a l =>
      cases l with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        exact Or.inr (by rw [ht.1])
      | cons b l' => simp at ht
  rcases (identWhile_nonErr_iff u i).1 ⟨hri, hne⟩ with
      ⟨_, w₁, w₂, heq, hmemI⟩ | ⟨_, w₁, w₂, heq, hmemW⟩
  · rw [mem_language_identAcceptor] at hmemI
    obtain ⟨c, rest, rfl, hc, _⟩ := hmemI
    rcases hcases with rfl | rfl
    · simp at heq
    · cases w₁ with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        rcases heq with ⟨rfl, _⟩
        rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      | cons a l =>
        have hlen := congrArg List.length heq
        simp at hlen
  · rw [mem_language_whileAcceptor] at hmemW
    subst hmemW
    have hlen := congrArg List.length heq
    rcases hcases with rfl | rfl <;> simp [wordWhile] at hlen

/-- Counterexample witnessing that the self-loop `{ (c_⊥, 0) }` in Definition 5.2 (`main.tex`
L896) and `Ex_classifier` (`main.tex` L932) allows skipping arbitrary leading characters before
entering an appended acceptor: the non-identifier `"0a"` is classified as `("0a", I)`. -/
theorem classify_identWhile_zero_a_literal :
    identWhileClassifier.classify [ch0, cha] = ([ch0, cha], IdentWhileToken.ident) := by
  rw [← Classifier.classifies_iff_classify_eq, Classifier.classifies_iff]
  right
  set i3 : Fin identWhileClassifier.size := ⟨3, by rw [size_identWhileClassifier]; omega⟩
  have hmemA : [cha] ∈ identAcceptor.language := by
    rw [mem_language_identAcceptor]
    exact ⟨cha, [], rfl, Or.inr (by decide), fun _ h ↦ nomatch h⟩
  have h3 : identWhileClassifier.Reaches i3 [ch0, cha] ∧
      identWhileClassifier.token i3 ≠ identWhileClassifier.errorToken :=
    (identWhile_nonErr_iff _ i3).2 (Or.inl ⟨rfl, [ch0], [cha], rfl, hmemA⟩)
  refine ⟨List.prefix_rfl, fun u hu _ ↦ hu, i3, h3.1, h3.2, ?_, ?_⟩
  · intro j hrj hnej
    rcases (identWhile_nonErr_iff _ j).1 ⟨hrj, hnej⟩ with ⟨hj3, _⟩ | ⟨_, w₁, w₂, heq, hmemW⟩
    · exact Fin.mk_le_mk.2 (by omega)
    · rw [mem_language_whileAcceptor] at hmemW
      subst hmemW
      have hlen := congrArg List.length heq
      simp [wordWhile] at hlen
  · rw [token_identWhile_eq]; rfl

/-- Repaired base error classifier `((∅, { (c_⊥, #) }, e))` with no self-loop on state `0`,
preventing appended acceptors from matching arbitrary suffixes (consistent with
`Ex_reachability_while_for`, `main.tex` L1464). -/
noncomputable def constErrorSink (e : IdentWhileToken) : Classifier Ascii IdentWhileToken where
  states := [{ eps := ∅, trans := BorderFunc.const none, token := e }]
  nonempty := List.cons_ne_nil _ _
  eps_valid i hi j hj := by
    have h0 : i = 0 := by simp at hi; omega
    subst h0; simp at hj
  trans_valid i hi σ _ j hfun := by
    have hev := BorderFunc.eval_eq_of_toFun_eq_some hfun
    have h0 : i = 0 := by simp at hi; omega
    subst h0; simp at hev

private theorem constErrorSink_reaches_iff (e : IdentWhileToken) (i : Fin (constErrorSink e).size)
    (w : List Ascii) : (constErrorSink e).Reaches i w ↔ w = [] := by
  rw [Classifier.reaches_iff]
  have hi0 : i.val = 0 := by
    have := i.isLt; change i.val < 1 at this; omega
  constructor
  · intro h
    have hgen : ∀ c₁ c₂, Relation.ReflTransGen (constErrorSink e).Step c₁ c₂ → c₁ = c₂ := by
      intro c₁ c₂ hr
      induction hr with
      | refl => rfl
      | tail _ hstep _ =>
        cases hstep with
        | eps s hs _ j hj _ _ =>
          have hs0 : s = 0 := by change s < 1 at hs; omega
          subst hs0; simp [constErrorSink] at hj
        | char s hs _ _ j hj _ _ =>
          have hs0 : s = 0 := by change s < 1 at hs; omega
          subst hs0; simp [constErrorSink] at hj
    have heq := hgen _ _ (Classifier.steps_iff_reflTransGen.1 h)
    exact (Prod.mk.inj heq).2.symm
  · rintro rfl
    rw [hi0]
    exact Classifier.Steps.refl

/-- Intermediate 4-state repaired classifier built on `constErrorSink`. -/
private noncomputable def identOnlyRepaired : Classifier Ascii IdentWhileToken :=
  (constErrorSink IdentWhileToken.err).addAcceptor IdentWhileToken.ident identAcceptor

/-- Repaired 10-state identifier/`"while"` classifier built on `constErrorSink`. -/
noncomputable def identWhileClassifierRepaired : Classifier Ascii IdentWhileToken :=
  identOnlyRepaired.addAcceptor IdentWhileToken.kwWhile whileAcceptor

/-- In `identWhileClassifierRepaired`, the non-identifier `"0a"` is properly classified as
`("", E)`. -/
theorem classify_identWhileRepaired_zero_a :
    identWhileClassifierRepaired.classify [ch0, cha] = ([], IdentWhileToken.err) := by
  have hsz0 : (constErrorSink IdentWhileToken.err).size = 1 := rfl
  have hsz1 : identOnlyRepaired.size = 4 := by
    simp only [identOnlyRepaired, Classifier.size_addAcceptor, hsz0, size_identAcceptor]
  have herr0 : (constErrorSink IdentWhileToken.err).errorToken = IdentWhileToken.err := by
    simp only [Classifier.errorToken_eq, Classifier.token_eq, Classifier.start_val, constErrorSink,
      List.getElem_cons_zero]
  have herr1 : identOnlyRepaired.errorToken = IdentWhileToken.err := by
    change ((constErrorSink IdentWhileToken.err).addAcceptor
      IdentWhileToken.ident identAcceptor).errorToken = _
    rw [Classifier.errorToken_addAcceptor, herr0]
  have herr : identWhileClassifierRepaired.errorToken = IdentWhileToken.err := by
    change (identOnlyRepaired.addAcceptor IdentWhileToken.kwWhile whileAcceptor).errorToken = _
    rw [Classifier.errorToken_addAcceptor, herr1]
  have hC1_start : ∀ w : List Ascii, identOnlyRepaired.Reaches identOnlyRepaired.start w →
      w = [] := by
    intro w hr
    have hr' := (Classifier.reaches_addAcceptor_iff (constErrorSink IdentWhileToken.err)
      IdentWhileToken.ident identAcceptor identOnlyRepaired.start w).1 hr
    rcases hr' with ⟨h0, hr0⟩ | ⟨hge, _⟩
    · exact (constErrorSink_reaches_iff IdentWhileToken.err _ w).1 hr0
    · rw [Classifier.start_val, hsz0] at hge; omega
  rw [← Classifier.classifies_iff_classify_eq, Classifier.classifies_iff]
  left
  refine ⟨?_, rfl, herr.symm⟩
  intro u hu i hri
  by_contra hne
  have hcases : u = [] ∨ u = [ch0] ∨ u = [ch0, cha] := by
    obtain ⟨t, ht⟩ := hu
    cases u with
    | nil => exact Or.inl rfl
    | cons a l =>
      cases l with
      | nil =>
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        exact Or.inr (Or.inl (by rw [ht.1]))
      | cons b l' =>
        cases l' with
        | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
          exact Or.inr (Or.inr (by rw [ht.1, ht.2.1]))
        | cons _ _ => simp at ht
  have hri' := (Classifier.reaches_addAcceptor_iff identOnlyRepaired
    IdentWhileToken.kwWhile whileAcceptor i u).1 hri
  rcases hri' with ⟨hi1, hr1⟩ | ⟨hge1, w₁, w₂, rfl, hr1, haccW⟩
  · have htok : identWhileClassifierRepaired.token i = identOnlyRepaired.token ⟨i.val, hi1⟩ := by
      have ht := Classifier.token_addAcceptor identOnlyRepaired IdentWhileToken.kwWhile
        whileAcceptor i
      change identWhileClassifierRepaired.token i = _ at ht
      rw [ht]
      simp only [hi1, ↓reduceDIte]
    rw [htok, herr] at hne
    have hr0 := (Classifier.reaches_addAcceptor_iff (constErrorSink IdentWhileToken.err)
      IdentWhileToken.ident identAcceptor ⟨i.val, hi1⟩ u).1 hr1
    rcases hr0 with ⟨hi0, _⟩ | ⟨hge0, w₁, w₂, rfl, hr0', haccI⟩
    · have htok0 : identOnlyRepaired.token ⟨i.val, hi1⟩ = IdentWhileToken.err := by
        have ht := Classifier.token_addAcceptor (constErrorSink IdentWhileToken.err)
          IdentWhileToken.ident identAcceptor ⟨i.val, hi1⟩
        change identOnlyRepaired.token ⟨i.val, hi1⟩ = _ at ht
        rw [ht]
        simp only [hi0, ↓reduceDIte]
        have hi0' : i.val = 0 := by dsimp only at hi0; rw [hsz0] at hi0; omega
        rw [Classifier.token_eq]; simp [constErrorSink, hi0']
      exact hne htok0
    · have hw1 : w₁ = [] := (constErrorSink_reaches_iff _ _ _).1 hr0'
      subst hw1
      simp only [List.nil_append] at hcases
      by_cases hi3 : i.val = 3
      · have hmemI : w₂ ∈ identAcceptor.language := by
          rw [Acceptor.mem_language_iff, Acceptor.accepts_iff, size_identAcceptor]
          have hsub : i.val - (constErrorSink IdentWhileToken.err).size = 2 := by omega
          simpa [hsub] using haccI
        rw [mem_language_identAcceptor] at hmemI
        obtain ⟨c, rest, rfl, hc, _⟩ := hmemI
        rcases hcases with h | h | h
        · simp at h
        · simp only [List.cons.injEq] at h
          rcases h with ⟨rfl, _⟩
          rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
        · simp only [List.cons.injEq] at h
          rcases h with ⟨rfl, _⟩
          rcases hc with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp at h1
      · have htokE : identOnlyRepaired.token ⟨i.val, hi1⟩ = IdentWhileToken.err := by
          have ht := Classifier.token_addAcceptor (constErrorSink IdentWhileToken.err)
            IdentWhileToken.ident identAcceptor ⟨i.val, hi1⟩
          change identOnlyRepaired.token ⟨i.val, hi1⟩ = _ at ht
          rw [ht]
          have hnot1 : ¬ i.val < (constErrorSink IdentWhileToken.err).size := by
            dsimp only at hge0; omega
          have hnot2 : i.val ≠ (constErrorSink IdentWhileToken.err).size + identAcceptor.size := by
            rw [hsz0, size_identAcceptor]; omega
          simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte, herr0]
        exact hne htokE
  · have hw1 : w₁ = [] := hC1_start w₁ hr1
    subst hw1
    simp only [List.nil_append] at hcases
    by_cases hi9 : i.val = 9
    · have hmemW : w₂ ∈ whileAcceptor.language := by
        rw [Acceptor.mem_language_iff, Acceptor.accepts_iff, size_whileAcceptor]
        have hsub : i.val - identOnlyRepaired.size = 5 := by omega
        simpa [hsub] using haccW
      rw [mem_language_whileAcceptor] at hmemW
      subst hmemW
      rcases hcases with h | h | h <;> simp [wordWhile] at h
    · have htokE : identWhileClassifierRepaired.token i = IdentWhileToken.err := by
        have ht := Classifier.token_addAcceptor identOnlyRepaired IdentWhileToken.kwWhile
          whileAcceptor i
        change identWhileClassifierRepaired.token i = _ at ht
        rw [ht]
        have hnot1 : ¬ i.val < identOnlyRepaired.size := by omega
        have hnot2 : i.val ≠ identOnlyRepaired.size + whileAcceptor.size := by
          rw [hsz1, size_whileAcceptor]; omega
        simp only [hnot1, ↓reduceDIte, hnot2, ↓reduceIte, herr1]
      exact hne (htokE.trans herr.symm)

/-- Concrete non-vacuity witness for `Theorem_determinization` on the 10-state ASCII classifier of
`Ex_classifier`: determinization preserves the classification of `"while"`. -/
theorem classify_determinize_identWhile :
    identWhileClassifier.determinize.classify wordWhile = (wordWhile, IdentWhileToken.kwWhile) := by
  rw [Classifier.classify_determinize wellFormed_identWhileClassifier wordWhile,
    classify_identWhile_while]

end ExampleClassifier

section FormalizationNoteWitnesses

/-- Witness for `Def_two_more` (`main.tex` L812–814) on the 0-state empty-word acceptor `A_ε`:
`optional` keeps `‖A_ε‖ = 0` valid and preserves `L(A_ε?) = L(A_ε) ∪ {ε} = {ε}`. -/
theorem optional_eps_language :
    (Acceptor.eps : Acceptor Ascii).optional.language = (1 : Language Ascii) := by
  rw [Acceptor.language_optional, Acceptor.language_eps]
  ext w
  simp

/-- Witness for `Def_determinization` step 5 (`main.tex` L1151): storing the absolute state index
`H(S'')` instead of the relative offset `H(S'') - i` in a 2-state classifier (`i = 1`, `H(S'') = 1`)
violates the classifier transition bound `0 ≤ i + j < ‖C‖` of `Def_classifier` (`main.tex` L865),
since `1 + 1 = 2 ≥ 2`. -/
theorem absolute_offset_out_of_bounds_witness :
    let size := 2
    let i := 1
    let target := 1
    ¬ ((i : ℤ) + (target : ℤ) < (size : ℤ)) ∧
      (0 ≤ (i : ℤ) + ((target : ℤ) - (i : ℤ)) ∧
        (i : ℤ) + ((target : ℤ) - (i : ℤ)) < (size : ℤ)) := by
  decide

end FormalizationNoteWitnesses

end

end Papers.arxiv_2209_10313
