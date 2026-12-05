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

public import Papers.arxiv_2206_04944.CompleteMatching

/-!
# Concrete Examples, Joint Non-Vacuity Witnesses, and Appendix A Counterexample

Formalizes the concrete examples, boundary counterexample, non-vacuity witnesses, and Appendix A
of Ricardo Almeida, *"A Report on Achieving Complete Regular-Expression Matching using Mealy
Machines"* (`arXiv:2206.04944`):

* Section 3.1 examples: distinct languages with identical behaviour (`a⟨α⟩` vs `a + a⟨α⟩`,
  `example_diff_lang_same_behaviour`) and identical outputting behaviour (`a⟨α⟩` vs `a⟨α⟩a*`,
  `example_diff_lang_same_output`).
* Sharp boundary counterexample (`counterexample_thompsonFST_non_outputAccepting`): for
  `e = a⟨α⟩ · b`, Thompson's FST emits `α` after `[a]` whereas Definition 3.1 gives `B(e)([a]) = ∅`,
  demonstrating the necessity of `OutputAccepting` (or `prefixPatternBehaviour`).
* Section 1 & Table 1 examples: pulse-wave detector `lh⁺l` on overlapping square waves, and
  `e₁`, `e₂`, `e₃ = e₁ + e₂` evaluated on the 13-symbol trace `s = abdbcabcbcdcd` (emitting `{α}`
  at length 3, `{α, β}` at length 11, `{β}` at length 13), serving simultaneously as concrete
  non-degenerate joint-hypothesis witnesses for the main theorems.
* Appendix A: counterexample to the state-merging orthogonality
  condition of Solov'ev (2011) (`solovevCounterexample`, `appendixA_solovev_not_necessary`),
  including the proof that `minComp` reduces the 3-cycle machine to 1 state.
-/

public section

namespace Papers.arxiv_2206_04944

universe v w

/-! ## Helper Predicates for `OutputAccepting` -/

/-- A pattern regular expression has `NoOutputs` if every letter in every word of its language
carries output `none` (`ε`). -/
def NoOutputs {α : Type v} {Γ : Type w}
    (r : RegularExpression (PatternAlphabet α Γ)) : Prop :=
  ∀ w ∈ r.matches', ∀ p ∈ w, p.2 = none

theorem noOutputs_epsilon {α : Type v} {Γ : Type w} :
    NoOutputs (1 : RegularExpression (PatternAlphabet α Γ)) := by
  intro w hw p hp
  rw [RegularExpression.matches'_epsilon, Language.mem_one] at hw
  subst hw
  exact (List.not_mem_nil hp).elim

theorem noOutputs_char_none {α : Type v} {Γ : Type w} (σ : α) :
    NoOutputs (RegularExpression.char (σ, (none : Option Γ))) := by
  intro w hw p hp
  rw [RegularExpression.matches'_char, Language.mem_singleton] at hw
  subst hw
  obtain rfl := List.mem_singleton.mp hp
  rfl

theorem noOutputs_add {α : Type v} {Γ : Type w}
    {r₁ r₂ : RegularExpression (PatternAlphabet α Γ)}
    (h₁ : NoOutputs r₁) (h₂ : NoOutputs r₂) : NoOutputs (r₁ + r₂) := by
  intro w hw p hp
  rw [RegularExpression.matches'_add, Language.mem_add] at hw
  rcases hw with hw | hw
  · exact h₁ w hw p hp
  · exact h₂ w hw p hp

theorem noOutputs_mul {α : Type v} {Γ : Type w}
    {r₁ r₂ : RegularExpression (PatternAlphabet α Γ)}
    (h₁ : NoOutputs r₁) (h₂ : NoOutputs r₂) : NoOutputs (r₁ * r₂) := by
  intro w hw p hp
  rw [RegularExpression.matches'_mul, Language.mem_mul] at hw
  obtain ⟨x, hx, y, hy, rfl⟩ := hw
  rcases List.mem_append.mp hp with hp | hp
  · exact h₁ x hx p hp
  · exact h₂ y hy p hp

theorem noOutputs_star {α : Type v} {Γ : Type w}
    {r : RegularExpression (PatternAlphabet α Γ)} (h : NoOutputs r) :
    NoOutputs r.star := by
  intro w hw p hp
  rw [RegularExpression.matches'_star, Language.mem_kstar] at hw
  obtain ⟨L, rfl, hL⟩ := hw
  obtain ⟨y, hyL, hpy⟩ := List.mem_flatten.mp hp
  exact h y (hL y hyL) p hpy

/-- Any end-marked pattern `r · (σ, γ)` whose prefix `r` emits no outputs is `OutputAccepting`. -/
theorem outputAccepting_mul_char {α : Type v} {Γ : Type w}
    {r : RegularExpression (PatternAlphabet α Γ)} (hr : NoOutputs r) (σ₀ : α) (γ₀ : Γ) :
    OutputAccepting (r * .char (σ₀, some γ₀)) := by
  rw [outputAccepting_iff]
  intro u v σ γ hmem
  rw [RegularExpression.matches'_mul, Language.mem_mul] at hmem
  obtain ⟨x, hx, y, hy, heq⟩ := hmem
  rw [RegularExpression.matches'_char, Language.mem_singleton] at hy
  subst hy
  cases v with
  | nil =>
    rw [List.append_nil] at heq
    rw [RegularExpression.matches'_mul, Language.mem_mul]
    exact ⟨x, hx, [(σ₀, some γ₀)], rfl, heq⟩
  | cons b v' =>
    exfalso
    have hsplit : u ++ (σ, some γ) :: b :: v' = x ++ [(σ₀, some γ₀)] := by
      simpa [List.append_assoc] using heq.symm
    obtain ⟨v₀, c, hv⟩ : ∃ v₀ c, b :: v' = v₀ ++ [c] := by
      induction hbv : b :: v' using List.reverseRecOn with
      | nil => exact (List.cons_ne_nil b v' hbv).elim
      | append_singleton v₀ c _ => exact ⟨v₀, c, rfl⟩
    rw [hv] at hsplit
    have hsplit' : (u ++ (σ, some γ) :: v₀) ++ [c] = x ++ [(σ₀, some γ₀)] := by
      simpa [List.append_assoc] using hsplit
    have hx_eq : u ++ (σ, some γ) :: v₀ = x := List.append_inj_left' hsplit' rfl
    have hmem_x : (σ, some γ) ∈ x := by
      rw [← hx_eq]
      exact List.mem_append_right u (List.mem_cons_self ..)
    exact Option.some_ne_none γ (hr x hx (σ, some γ) hmem_x)

/-- `OutputAccepting` is closed under alternation (`+`). -/
theorem outputAccepting_add {α : Type v} {Γ : Type w}
    {e₁ e₂ : RegularExpression (PatternAlphabet α Γ)}
    (h₁ : OutputAccepting e₁) (h₂ : OutputAccepting e₂) :
    OutputAccepting (e₁ + e₂) := by
  rw [outputAccepting_iff]
  intro u v σ γ hmem
  rw [RegularExpression.matches'_add, Language.mem_add] at hmem ⊢
  rcases hmem with h | h
  · exact Or.inl (h₁.truncate h)
  · exact Or.inr (h₂.truncate h)

/-- One-or-more repetition `r⁺ = r · r*`. -/
def plusExpr {ι : Type*} (r : RegularExpression ι) : RegularExpression ι :=
  r * r.star

theorem zeroFree_plusExpr {ι : Type*} {r : RegularExpression ι} (hr : ZeroFree r) :
    ZeroFree (plusExpr r) :=
  ZeroFree.comp hr (ZeroFree.star hr)

theorem noOutputs_plusExpr {α : Type v} {Γ : Type w}
    {r : RegularExpression (PatternAlphabet α Γ)} (hr : NoOutputs r) :
    NoOutputs (plusExpr r) :=
  noOutputs_mul hr (noOutputs_star hr)

/-! ## Section 3.1 Examples and Boundary Counterexample -/

/-- Section 3.1 example: `a⟨α⟩` and `a + a⟨α⟩` have different languages yet identical behaviour
`B` (and hence identical outputting behaviour `B_Γ`). -/
theorem example_diff_lang_same_behaviour :
    let e₁ : RegularExpression (PatternAlphabet Unit Unit) := .char ((), some ())
    let e₂ : RegularExpression (PatternAlphabet Unit Unit) :=
      .char ((), none) + .char ((), some ())
    e₁.matches' ≠ e₂.matches' ∧ patternBehaviour e₁ = patternBehaviour e₂ := by
  intro e₁ e₂
  constructor
  · intro heq
    have hmem : [((), (none : Option Unit))] ∈ e₂.matches' := by
      rw [RegularExpression.matches'_add, Language.mem_add]
      exact Or.inl rfl
    rw [← heq, RegularExpression.matches'_char, Language.mem_singleton] at hmem
    exact Option.some_ne_none () (Prod.mk.inj (List.cons.inj hmem).1).2.symm
  · funext w
    induction w using List.reverseRecOn with
    | nil => rw [patternBehaviour_nil, patternBehaviour_nil]
    | append_singleton w σ _ =>
      ext γ
      rw [mem_patternBehaviour_append_singleton, mem_patternBehaviour_append_singleton]
      constructor
      · rintro ⟨u, hu, hmem⟩
        refine ⟨u, hu, ?_⟩
        rw [RegularExpression.matches'_add, Language.mem_add]
        exact Or.inr hmem
      · rintro ⟨u, hu, hmem⟩
        rw [RegularExpression.matches'_add, Language.mem_add] at hmem
        rcases hmem with hnone | hsome
        · exfalso
          rw [RegularExpression.matches'_char, Language.mem_singleton] at hnone
          cases u with
          | nil =>
            exact Option.some_ne_none γ (Prod.mk.inj (List.cons.inj hnone).1).2
          | cons _ u' =>
            have hlen := congrArg List.length hnone
            simp at hlen
        · exact ⟨u, hu, hsome⟩

/-- Section 3.1 example: `a⟨α⟩` and `a⟨α⟩a*` have different languages yet identical outputting
behaviour `B_Γ`. -/
theorem example_diff_lang_same_output :
    let e₁ : RegularExpression (PatternAlphabet Unit Unit) := .char ((), some ())
    let e₂ : RegularExpression (PatternAlphabet Unit Unit) :=
      RegularExpression.char ((), some ()) * (RegularExpression.char ((), none)).star
    e₁.matches' ≠ e₂.matches' ∧ patternOutputBehaviour e₁ = patternOutputBehaviour e₂ := by
  intro e₁ e₂
  constructor
  · intro heq
    have hmem : [((), some ()), ((), none)] ∈ e₂.matches' := by
      rw [RegularExpression.matches'_mul, Language.mem_mul]
      refine ⟨[((), some ())], rfl, [((), none)], ?_, rfl⟩
      rw [RegularExpression.matches'_star, Language.mem_kstar]
      exact ⟨[[((), none)]], by simp, fun y hy ↦ by
        obtain rfl := List.mem_singleton.mp hy
        rfl⟩
    rw [← heq, RegularExpression.matches'_char, Language.mem_singleton] at hmem
    have hlen := congrArg List.length hmem
    simp at hlen
  · rw [patternOutputBehaviour_eq_toOutputBehaviour, patternOutputBehaviour_eq_toOutputBehaviour,
      toOutputBehaviour_eq_iff]
    funext w
    induction w using List.reverseRecOn with
    | nil => rw [patternBehaviour_nil, patternBehaviour_nil]
    | append_singleton w σ _ =>
      ext γ
      rw [mem_patternBehaviour_append_singleton, mem_patternBehaviour_append_singleton]
      constructor
      · rintro ⟨u, hu, hmem⟩
        refine ⟨u, hu, ?_⟩
        rw [RegularExpression.matches'_mul, Language.mem_mul]
        exact ⟨u ++ [(σ, some γ)], hmem, [], Language.nil_mem_kstar _, by simp⟩
      · rintro ⟨u, hu, hmem⟩
        rw [RegularExpression.matches'_mul, Language.mem_mul] at hmem
        obtain ⟨x, hx, y, hy, heq⟩ := hmem
        rw [RegularExpression.matches'_char, Language.mem_singleton] at hx
        subst hx
        have hno : NoOutputs (RegularExpression.char ((), (none : Option Unit))).star :=
          noOutputs_star (noOutputs_char_none ())
        cases y with
        | nil =>
          rw [List.append_nil] at heq
          exact ⟨u, hu, by rw [← heq]; rfl⟩
        | cons b y' =>
          exfalso
          obtain ⟨y₀, c, hy_eq⟩ : ∃ y₀ c, b :: y' = y₀ ++ [c] := by
            induction hby : b :: y' using List.reverseRecOn with
            | nil => exact (List.cons_ne_nil b y' hby).elim
            | append_singleton y₀ c _ => exact ⟨y₀, c, rfl⟩
          have heq' : ([((), some ())] ++ y₀) ++ [c] = u ++ [(σ, some γ)] := by
            simpa [hy_eq, List.append_assoc] using heq
          have hc : c = (σ, some γ) :=
            (List.cons.inj (List.append_inj_right' heq' rfl)).1
          have hmem_y : (σ, some γ) ∈ b :: y' := by
            rw [hy_eq, hc]
            exact List.mem_append_right y₀ (List.mem_singleton_self _)
          exact Option.some_ne_none γ (hno (b :: y') hy (σ, some γ) hmem_y)

/-- Sharp boundary counterexample between Definition 3.1 (`patternBehaviour`) and Thompson's FST
(Definition 3.2): for the `ZeroFree` expression `e = a⟨α⟩ · b` (an output at a non-accepting
interior position), `B(e)([a]) = ∅`, whereas `(thompsonFST e).behaviour [a] = {α}` and
`subsetTC (thompsonFST e)` emits `{α}` on `[a]`, violating Definition 3.3 unless `e` is
`OutputAccepting` (or Definition 3.1 is interpreted as `prefixPatternBehaviour`). -/
theorem counterexample_thompsonFST_non_outputAccepting :
    let e : RegularExpression (PatternAlphabet Bool Unit) :=
      .char (false, some ()) * .char (true, none)
    ZeroFree e ∧
    patternBehaviour e [false] = ∅ ∧
    (thompsonFST e).behaviour [false] = {()} ∧
    ¬ PerformsCompleteMatching e (thompsonFST e).subsetTC Subtype.val := by
  intro e
  have hzf : ZeroFree e := ZeroFree.comp (ZeroFree.char _) (ZeroFree.char _)
  have hpat : patternBehaviour e [false] = ∅ := by
    ext γ
    have hmem := mem_patternBehaviour_append_singleton (e := e) (w := []) (σ := false) (γ := γ)
    simp only [List.nil_append, Set.mem_empty_iff_false, iff_false] at hmem ⊢
    rw [hmem]
    rintro ⟨u, hu, hlang⟩
    rw [RegularExpression.matches'_mul, Language.mem_mul] at hlang
    obtain ⟨x, hx, y, hy, heq⟩ := hlang
    rw [RegularExpression.matches'_char, Language.mem_singleton] at hx hy
    subst hx hy
    have hu0 : u = [] := inputProj_eq_nil_iff.mp hu
    subst hu0
    have hlen := congrArg List.length heq
    simp at hlen
  have hfst : (thompsonFST e).behaviour [false] = {()} := by
    rw [thompsonFST_behaviour_eq_prefixPatternBehaviour hzf]
    ext γ
    have hmem :=
      mem_prefixPatternBehaviour_append_singleton (e := e) (w := []) (σ := false) (γ := γ)
    simp only [List.nil_append] at hmem
    rw [hmem, Set.mem_singleton_iff]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _
      refine ⟨[], [(true, none)], rfl, ?_⟩
      rw [RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨[(false, some ())], rfl, [(true, none)], rfl, rfl⟩
  refine ⟨hzf, hpat, hfst, ?_⟩
  intro hperf
  have hw := (performsCompleteMatching_iff.mp hperf) [false]
  have htc := (performsCompleteFSTMatching_iff.mp
    ((thompsonFST e).subsetTC_performsCompleteFSTMatching (thompsonFST_behaviour_nil e))) [false]
  rw [htc] at hw
  have hmem_l : () ∈ { γ : Unit | ∃ w' w'', [false] = w' ++ w'' ∧
      γ ∈ (thompsonFST e).behaviour w'' } :=
    ⟨[], [false], rfl, by rw [hfst]; rfl⟩
  rw [hw] at hmem_l
  obtain ⟨w', w'', hsplit, hγ⟩ := hmem_l
  cases w' with
  | nil =>
    simp only [List.nil_append] at hsplit
    rw [← hsplit, hpat] at hγ
    exact hγ
  | cons a w' =>
    simp only [List.cons_append, List.cons.injEq] at hsplit
    obtain ⟨_, hw0⟩ := hsplit
    have hw'' : w'' = [] := (List.append_eq_nil_iff.mp hw0.symm).2
    rw [hw'', patternBehaviour_nil] at hγ
    exact hγ

/-! ## Section 1 Examples: Pulse Waves and Table 1 (`e₁`, `e₂`, `e₃`) -/

/-- Input alphabet `{l, h}` for the Section 1 digital-triggering pulse-wave example. -/
inductive PulseSym : Type where
  | l
  | h
  deriving DecidableEq

/-- The Section 1 pulse-wave pattern regular expression `l h⁺ l⟨•⟩`. -/
def pulseRegexp : RegularExpression (PatternAlphabet PulseSym Unit) :=
  .char (.l, none) * plusExpr (.char (.h, none)) * .char (.l, some ())

theorem zeroFree_pulseRegexp : ZeroFree pulseRegexp := by
  exact ZeroFree.comp (ZeroFree.comp (ZeroFree.char _) (zeroFree_plusExpr (ZeroFree.char _)))
    (ZeroFree.char _)

theorem outputAccepting_pulseRegexp : OutputAccepting pulseRegexp := by
  exact outputAccepting_mul_char
    (noOutputs_mul (noOutputs_char_none PulseSym.l)
      (noOutputs_plusExpr (noOutputs_char_none PulseSym.h)))
    PulseSym.l ()

/-- On the overlapping square wave `l h l h l`, complete matching of `pulseRegexp` detects BOTH
overlapping pulses (at prefix `[l, h, l]` and at `[l, h, l, h, l]`). -/
theorem pulseRegexp_square_wave_overlapping :
    let M := (thompsonFST pulseRegexp).subsetTC
    () ∈ M.decodedBehaviour Subtype.val [.l, .h, .l] ∧
    () ∈ M.decodedBehaviour Subtype.val [.l, .h, .l, .h, .l] := by
  intro M
  have hperf := performsCompleteMatching_iff.mp
    (subsetTC_thompsonFST_performsCompleteMatching zeroFree_pulseRegexp outputAccepting_pulseRegexp)
  have hmatch : () ∈ patternBehaviour pulseRegexp [PulseSym.l, PulseSym.h, PulseSym.l] := by
    have hmem := mem_patternBehaviour_append_singleton
      (e := pulseRegexp) (w := [PulseSym.l, PulseSym.h]) (σ := PulseSym.l) (γ := ())
    change () ∈ patternBehaviour pulseRegexp [PulseSym.l, PulseSym.h, PulseSym.l] ↔ _ at hmem
    rw [hmem]
    refine ⟨[(PulseSym.l, none), (PulseSym.h, none)], rfl, ?_⟩
    rw [pulseRegexp, RegularExpression.matches'_mul, Language.mem_mul]
    refine ⟨[(PulseSym.l, none), (PulseSym.h, none)], ?_, [(PulseSym.l, some ())], rfl, rfl⟩
    rw [RegularExpression.matches'_mul, Language.mem_mul]
    refine ⟨[(PulseSym.l, none)], rfl, [(PulseSym.h, none)], ?_, rfl⟩
    rw [plusExpr, RegularExpression.matches'_mul, Language.mem_mul]
    exact ⟨[(PulseSym.h, none)], rfl, [], Language.nil_mem_kstar _, by simp⟩
  constructor
  · rw [hperf]
    exact ⟨[], [PulseSym.l, PulseSym.h, PulseSym.l], rfl, hmatch⟩
  · rw [hperf]
    exact ⟨[PulseSym.l, PulseSym.h], [PulseSym.l, PulseSym.h, PulseSym.l], rfl, hmatch⟩

/-- Input alphabet `{a, b, c, d}` for Table 1 (`e₁`, `e₂`, `e₃`). -/
inductive ExSym : Type where
  | a
  | b
  | c
  | d
  deriving DecidableEq

/-- Output alphabet `{α, β}` for Table 1 (`e₁`, `e₂`, `e₃`). -/
inductive ExOut : Type where
  | α
  | β
  deriving DecidableEq

/-- Table 1 pattern `e₁ = a (b + c)⁺ d⟨α⟩`. -/
def exprE1 : RegularExpression (PatternAlphabet ExSym ExOut) :=
  .char (.a, none) * plusExpr (.char (.b, none) + .char (.c, none)) * .char (.d, some .α)

/-- Table 1 pattern `e₂ = d ((a* b⁺ + b*) c)⁺ d⟨β⟩`. -/
def exprE2 : RegularExpression (PatternAlphabet ExSym ExOut) :=
  .char (.d, none) *
    plusExpr ((((RegularExpression.char (ExSym.a, none)).star *
      plusExpr (.char (.b, none))) +
      (RegularExpression.char (ExSym.b, none)).star) * .char (.c, none)) *
    .char (.d, some .β)

/-- Table 1 combined pattern `e₃ = e₁ + e₂`. -/
def exprE3 : RegularExpression (PatternAlphabet ExSym ExOut) :=
  exprE1 + exprE2

theorem zeroFree_exprE1 : ZeroFree exprE1 := by
  exact ZeroFree.comp
    (ZeroFree.comp (ZeroFree.char _)
      (zeroFree_plusExpr (ZeroFree.plus (ZeroFree.char _) (ZeroFree.char _))))
    (ZeroFree.char _)

theorem zeroFree_exprE2 : ZeroFree exprE2 := by
  exact ZeroFree.comp
    (ZeroFree.comp (ZeroFree.char _)
      (zeroFree_plusExpr
        (ZeroFree.comp
          (ZeroFree.plus
            (ZeroFree.comp (ZeroFree.star (ZeroFree.char _)) (zeroFree_plusExpr (ZeroFree.char _)))
            (ZeroFree.star (ZeroFree.char _)))
          (ZeroFree.char _))))
    (ZeroFree.char _)

theorem zeroFree_exprE3 : ZeroFree exprE3 := by
  exact ZeroFree.plus zeroFree_exprE1 zeroFree_exprE2

theorem outputAccepting_exprE1 : OutputAccepting exprE1 := by
  exact outputAccepting_mul_char
    (noOutputs_mul (noOutputs_char_none ExSym.a)
      (noOutputs_plusExpr
        (noOutputs_add (noOutputs_char_none ExSym.b) (noOutputs_char_none ExSym.c))))
    ExSym.d ExOut.α

theorem outputAccepting_exprE2 : OutputAccepting exprE2 := by
  exact outputAccepting_mul_char
    (noOutputs_mul (noOutputs_char_none ExSym.d)
      (noOutputs_plusExpr
        (noOutputs_mul
          (noOutputs_add
            (noOutputs_mul (noOutputs_star (noOutputs_char_none ExSym.a))
              (noOutputs_plusExpr (noOutputs_char_none ExSym.b)))
            (noOutputs_star (noOutputs_char_none ExSym.b)))
          (noOutputs_char_none ExSym.c))))
    ExSym.d ExOut.β

theorem outputAccepting_exprE3 : OutputAccepting exprE3 := by
  exact outputAccepting_add outputAccepting_exprE1 outputAccepting_exprE2

/-- The 13-symbol example trace `s = a b d b c a b c b c d c d` from Section 1 and Table 2. -/
def traceS : List ExSym :=
  [.a, .b, .d, .b, .c, .a, .b, .c, .b, .c, .d, .c, .d]

private lemma map_flatten_singleton {α β : Type*} (f : α → β) (l : List α) :
    l.map f = (l.map (fun x ↦ [f x])).flatten := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    simp only [List.map_cons, List.flatten_cons, List.singleton_append, List.cons.injEq, true_and]
    exact ih

private lemma mem_exprE1_of_bc_list (mid : List ExSym) (hne : mid ≠ [])
    (hbc : ∀ s ∈ mid, s = ExSym.b ∨ s = ExSym.c) :
    ((ExSym.a, (none : Option ExOut)) :: mid.map (fun s ↦ (s, none))) ++ [(ExSym.d, some ExOut.α)] ∈
      exprE1.matches' := by
  rw [exprE1, RegularExpression.matches'_mul, Language.mem_mul]
  refine ⟨(ExSym.a, none) :: mid.map (fun s ↦ (s, none)), ?_, [(ExSym.d, some ExOut.α)], rfl, rfl⟩
  rw [RegularExpression.matches'_mul, Language.mem_mul]
  refine ⟨[(ExSym.a, none)], rfl, mid.map (fun s ↦ (s, none)), ?_, rfl⟩
  cases mid with
  | nil => exact (hne rfl).elim
  | cons x xs =>
    rw [plusExpr, RegularExpression.matches'_mul, Language.mem_mul]
    have hx : [(x, (none : Option ExOut))] ∈
        (RegularExpression.char (ExSym.b, (none : Option ExOut)) +
          RegularExpression.char (ExSym.c, none)).matches' := by
      rw [RegularExpression.matches'_add, Language.mem_add]
      rcases hbc x (List.mem_cons_self ..) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine ⟨[(x, none)], hx, xs.map (fun s ↦ (s, none)), ?_, rfl⟩
    rw [RegularExpression.matches'_star, Language.mem_kstar]
    refine ⟨xs.map (fun s ↦ [(s, none)]), map_flatten_singleton (fun s ↦ (s, none)) xs, ?_⟩
    intro y hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
    rw [RegularExpression.matches'_add, Language.mem_add]
    rcases hbc s (List.mem_cons_of_mem x hs) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

private abbrev e2BlockInner : RegularExpression (PatternAlphabet ExSym ExOut) :=
  ((RegularExpression.char (ExSym.a, none)).star * plusExpr (.char (.b, none))) +
    (RegularExpression.char (ExSym.b, none)).star

private abbrev e2Block : RegularExpression (PatternAlphabet ExSym ExOut) :=
  e2BlockInner * .char (.c, none)

private lemma mem_e2_block (u : List (PatternAlphabet ExSym ExOut))
    (hu : u ∈ e2BlockInner.matches') :
    u ++ [(ExSym.c, none)] ∈ e2Block.matches' := by
  rw [e2Block, RegularExpression.matches'_mul, Language.mem_mul]
  exact ⟨u, hu, [(ExSym.c, none)], rfl, rfl⟩

private lemma mem_exprE2_of_blocks (blocks : List (List (PatternAlphabet ExSym ExOut)))
    (hne : blocks ≠ [])
    (hb : ∀ blk ∈ blocks, blk ∈ e2Block.matches') :
    ((ExSym.d, (none : Option ExOut)) :: blocks.flatten) ++ [(ExSym.d, some ExOut.β)] ∈
      exprE2.matches' := by
  rw [exprE2, RegularExpression.matches'_mul, Language.mem_mul]
  refine ⟨(ExSym.d, none) :: blocks.flatten, ?_, [(ExSym.d, some ExOut.β)], rfl, rfl⟩
  rw [RegularExpression.matches'_mul, Language.mem_mul]
  refine ⟨[(ExSym.d, none)], rfl, blocks.flatten, ?_, rfl⟩
  cases blocks with
  | nil => exact (hne rfl).elim
  | cons b bs =>
    rw [plusExpr, RegularExpression.matches'_mul, Language.mem_mul]
    refine ⟨b, hb b (List.mem_cons_self ..), bs.flatten, ?_, rfl⟩
    rw [RegularExpression.matches'_star, Language.mem_kstar]
    exact ⟨bs, rfl, fun y hy ↦ hb y (List.mem_cons_of_mem b hy)⟩

/-- Verification of the Section 1 / Table 2 matching trace `s = abdbcabcbcdcd` on the minimized
complete matching machine `Mmin = minComp (subsetTC (thompsonFST e₃))`:
* at prefix length 3 (`abd`), `α` is emitted;
* at prefix length 11 (`abdbcabcbcd`), BOTH `α` and `β` are emitted (overlapping matches of `e₁`
  and `e₂`);
* at prefix length 13 (`s`), `β` is emitted (second overlapping match of `e₂`).
This also acts as a concrete non-degenerate joint-hypothesis witness for our main pipeline theorem
`minComp_subsetTC_thompsonFST_minimal_completeMatching`. -/
theorem table2_traceS_overlapping_matches :
    let Mtc := (thompsonFST exprE3).subsetTC.toMealyMachine
    let Mmin := Mtc.minComp
    Finite (MealyMachine.MinState Mtc) ∧
    ExOut.α ∈ Mmin.decodedBehaviour Subtype.val (traceS.take 3) ∧
    ExOut.α ∈ Mmin.decodedBehaviour Subtype.val (traceS.take 11) ∧
    ExOut.β ∈ Mmin.decodedBehaviour Subtype.val (traceS.take 11) ∧
    ExOut.β ∈ Mmin.decodedBehaviour Subtype.val traceS := by
  intro Mtc Mmin
  have hpipe := minComp_subsetTC_thompsonFST_minimal_completeMatching.{0, 0, 0}
    zeroFree_exprE3 outputAccepting_exprE3
  have hperf := performsCompleteMatching_iff.mp hpipe.2.1
  have h_e1_abd : ExOut.α ∈ patternBehaviour exprE3 [ExSym.a, ExSym.b, ExSym.d] := by
    have hmem := mem_patternBehaviour_append_singleton
      (e := exprE3) (w := [ExSym.a, ExSym.b]) (σ := ExSym.d) (γ := ExOut.α)
    change ExOut.α ∈ patternBehaviour exprE3 [ExSym.a, ExSym.b, ExSym.d] ↔ _ at hmem
    rw [hmem]
    refine ⟨[(ExSym.a, none), (ExSym.b, none)], rfl, ?_⟩
    rw [exprE3, RegularExpression.matches'_add, Language.mem_add]
    exact Or.inl (mem_exprE1_of_bc_list [ExSym.b] (by simp) (by simp))
  have h_e1_abcbcd :
      ExOut.α ∈ patternBehaviour exprE3 [ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c, ExSym.d] := by
    have hmem := mem_patternBehaviour_append_singleton
      (e := exprE3) (w := [ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c])
      (σ := ExSym.d) (γ := ExOut.α)
    change ExOut.α ∈ patternBehaviour exprE3
      [ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c, ExSym.d] ↔ _ at hmem
    rw [hmem]
    refine ⟨[(ExSym.a, none), (ExSym.b, none), (ExSym.c, none), (ExSym.b, none), (ExSym.c, none)],
      rfl, ?_⟩
    rw [exprE3, RegularExpression.matches'_add, Language.mem_add]
    exact Or.inl (mem_exprE1_of_bc_list [ExSym.b, ExSym.c, ExSym.b, ExSym.c] (by simp) (by simp))
  have h_b_star_nil : ([] : List (PatternAlphabet ExSym ExOut)) ∈
      (RegularExpression.char (ExSym.b, (none : Option ExOut))).star.matches' :=
    Language.nil_mem_kstar _
  have h_b_star_one : [(ExSym.b, (none : Option ExOut))] ∈
      (RegularExpression.char (ExSym.b, (none : Option ExOut))).star.matches' := by
    rw [RegularExpression.matches'_star, Language.mem_kstar]
    exact ⟨[[(ExSym.b, none)]], by simp, fun y hy ↦ by
      obtain rfl := List.mem_singleton.mp hy
      rfl⟩
  have h_ab : [(ExSym.a, (none : Option ExOut)), (ExSym.b, none)] ∈
      ((RegularExpression.char (ExSym.a, (none : Option ExOut))).star *
        plusExpr (RegularExpression.char (ExSym.b, none))).matches' := by
    rw [RegularExpression.matches'_mul, Language.mem_mul]
    refine ⟨[(ExSym.a, none)], ?_, [(ExSym.b, none)], ?_, rfl⟩
    · rw [RegularExpression.matches'_star, Language.mem_kstar]
      exact ⟨[[(ExSym.a, none)]], by simp, fun y hy ↦ by
        obtain rfl := List.mem_singleton.mp hy
        rfl⟩
    · rw [plusExpr, RegularExpression.matches'_mul, Language.mem_mul]
      exact ⟨[(ExSym.b, none)], rfl, [], Language.nil_mem_kstar _, by simp⟩
  have h_blk_bc : [(ExSym.b, (none : Option ExOut)), (ExSym.c, none)] ∈ e2Block.matches' :=
    mem_e2_block [(ExSym.b, none)] (by
      rw [e2BlockInner, RegularExpression.matches'_add, Language.mem_add]
      exact Or.inr h_b_star_one)
  have h_blk_abc :
      [(ExSym.a, (none : Option ExOut)), (ExSym.b, none), (ExSym.c, none)] ∈ e2Block.matches' :=
    mem_e2_block [(ExSym.a, none), (ExSym.b, none)] (by
      rw [e2BlockInner, RegularExpression.matches'_add, Language.mem_add]
      exact Or.inl h_ab)
  have h_blk_c : [(ExSym.c, (none : Option ExOut))] ∈ e2Block.matches' :=
    mem_e2_block [] (by
      rw [e2BlockInner, RegularExpression.matches'_add, Language.mem_add]
      exact Or.inr h_b_star_nil)
  have h_e2_long : ExOut.β ∈ patternBehaviour exprE3
      [ExSym.d, ExSym.b, ExSym.c, ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c, ExSym.d] := by
    have hmem := mem_patternBehaviour_append_singleton
      (e := exprE3)
      (w := [ExSym.d, ExSym.b, ExSym.c, ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c])
      (σ := ExSym.d) (γ := ExOut.β)
    change ExOut.β ∈ patternBehaviour exprE3
      [ExSym.d, ExSym.b, ExSym.c, ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c, ExSym.d] ↔ _ at hmem
    rw [hmem]
    refine ⟨[(ExSym.d, none), (ExSym.b, none), (ExSym.c, none), (ExSym.a, none), (ExSym.b, none),
      (ExSym.c, none), (ExSym.b, none), (ExSym.c, none)], rfl, ?_⟩
    rw [exprE3, RegularExpression.matches'_add, Language.mem_add]
    exact Or.inr (mem_exprE2_of_blocks
      [[(ExSym.b, none), (ExSym.c, none)], [(ExSym.a, none), (ExSym.b, none), (ExSym.c, none)],
        [(ExSym.b, none), (ExSym.c, none)]]
      (by simp) (by
        intro blk hblk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
        rcases hblk with rfl | rfl | rfl
        · exact h_blk_bc
        · exact h_blk_abc
        · exact h_blk_bc))
  have h_e2_dcd : ExOut.β ∈ patternBehaviour exprE3 [ExSym.d, ExSym.c, ExSym.d] := by
    have hmem := mem_patternBehaviour_append_singleton
      (e := exprE3) (w := [ExSym.d, ExSym.c]) (σ := ExSym.d) (γ := ExOut.β)
    change ExOut.β ∈ patternBehaviour exprE3 [ExSym.d, ExSym.c, ExSym.d] ↔ _ at hmem
    rw [hmem]
    refine ⟨[(ExSym.d, none), (ExSym.c, none)], rfl, ?_⟩
    rw [exprE3, RegularExpression.matches'_add, Language.mem_add]
    exact Or.inr (mem_exprE2_of_blocks [[(ExSym.c, none)]] (by simp) (by
      intro blk hblk
      obtain rfl := List.mem_singleton.mp hblk
      exact h_blk_c))
  refine ⟨hpipe.1, ?_, ?_, ?_, ?_⟩
  · rw [hperf]
    exact ⟨[], [ExSym.a, ExSym.b, ExSym.d], rfl, h_e1_abd⟩
  · rw [hperf]
    exact ⟨[ExSym.a, ExSym.b, ExSym.d, ExSym.b, ExSym.c],
      [ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c, ExSym.d], rfl, h_e1_abcbcd⟩
  · rw [hperf]
    exact ⟨[ExSym.a, ExSym.b],
      [ExSym.d, ExSym.b, ExSym.c, ExSym.a, ExSym.b, ExSym.c, ExSym.b, ExSym.c, ExSym.d],
      rfl, h_e2_long⟩
  · rw [hperf]
    exact ⟨[ExSym.a, ExSym.b, ExSym.d, ExSym.b, ExSym.c, ExSym.a, ExSym.b, ExSym.c, ExSym.b,
      ExSym.c], [ExSym.d, ExSym.c, ExSym.d], rfl, h_e2_dcd⟩

/-! ## Appendix A: Counterexample to Solov'ev (2011) State-Merging Minimization -/

/-- Ternary vector entries `{0, 1, -}` encoding transition rules `X(a_i, a_j)` in Solov'ev (2011)
(Appendix A, ). -/
inductive Ternary : Type where
  | zero
  | one
  | dash
  deriving DecidableEq

/-- Two ternary transition rules `X(a_i, a_h)` and `X(a_j, a_t)` are *orthogonal* iff at some
input symbol one has `0` and the other has `1` (Appendix A). -/
def Orthogonal {α : Type v} (v₁ v₂ : α → Ternary) : Prop :=
  ∃ σ : α, (v₁ σ = .zero ∧ v₂ σ = .one) ∨ (v₁ σ = .one ∧ v₂ σ = .zero)

/-- Single-symbol transition rule `X(a_i, a_j)` for a standard Mealy transition triggered by `σ₀`:
`1` at `σ₀` and `0` at all other symbols (Appendix A). -/
def singleSymbolRule {α : Type v} [DecidableEq α] (σ₀ : α) : α → Ternary :=
  fun σ ↦ if σ = σ₀ then .one else .zero

/-- The successor set `A(a_i)` of states reachable in one transition from `a_i` (Appendix A). -/
def CompleteMealyMachine.successors {Q : Type*} {α : Type v} {Λ : Type w}
    (M : CompleteMealyMachine Q α Λ) (p : Q) : Set Q :=
  { q | ∃ σ : α, M.step p σ = q }

/-- Situation `(i)` of Solov'ev (2011): `A(a_i) ∩ A(a_j) = ∅` (Appendix A). -/
def CompleteMealyMachine.SituationI {Q : Type*} {α : Type v} {Λ : Type w}
    (M : CompleteMealyMachine Q α Λ) (p q : Q) : Prop :=
  Disjoint (M.successors p) (M.successors q)

/-- Solov'ev's (2011) claimed necessary-and-sufficient condition for merging `p` and `q` in
situation `(i)`: every transition rule `X(p, a_h)` from `p` must be orthogonal to every
transition rule `X(q, a_t)` from `q` (Appendix A). -/
def CompleteMealyMachine.SolovevConditionI {Q : Type*} {α : Type v} {Λ : Type w} [DecidableEq α]
    (M : CompleteMealyMachine Q α Λ) (p q : Q) : Prop :=
  ∀ (σ₁ σ₂ : α) (h t : Q), M.step p σ₁ = h → M.step q σ₂ = t →
    Orthogonal (singleSymbolRule σ₁) (singleSymbolRule σ₂)

/-- The 3-state, 1-symbol counterexample Mealy machine from Appendix A (Figure 5): states
`p = 0, q = 1, r = 2` forming a 3-cycle `p → q → r → p` with identical silent outputs. -/
def solovevCounterexample : CompleteMealyMachine (Fin 3) Unit Unit where
  start := 0
  step q _ := q + 1
  out _ _ := none

/-- Every pair of distinct states in `solovevCounterexample` satisfies situation `(i)`:
`A(p) ∩ A(q) = ∅`. -/
theorem solovevCounterexample_situationI {p q : Fin 3} (hne : p ≠ q) :
    solovevCounterexample.SituationI p q := by
  rw [CompleteMealyMachine.SituationI, Set.disjoint_iff]
  rintro x ⟨⟨_, rfl⟩, ⟨_, hx⟩⟩
  apply hne
  exact add_right_cancel hx.symm

/-- Solov'ev's orthogonality condition for situation `(i)` fails for EVERY pair of states in
`solovevCounterexample`, so the algorithm merges no states at all. -/
theorem solovevCounterexample_not_solovevConditionI (p q : Fin 3) :
    ¬ solovevCounterexample.SolovevConditionI p q := by
  intro hcond
  obtain ⟨σ, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ := hcond () () (p + 1) (q + 1) rfl rfl
  · simp [singleSymbolRule] at h0
  · simp [singleSymbolRule] at h0

/-- Yet all three states of `solovevCounterexample` are completely indistinguishable (have
identical outputting behaviour). -/
theorem solovevCounterexample_same_behaviour (p q : Fin 3) :
    solovevCounterexample.outputBehaviourFrom p = solovevCounterexample.outputBehaviourFrom q := by
  funext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.outputBehaviourFrom_nil, CompleteMealyMachine.outputBehaviourFrom_nil]
  | append_singleton w σ _ =>
    rw [CompleteMealyMachine.outputBehaviourFrom_append_singleton,
      CompleteMealyMachine.outputBehaviourFrom_append_singleton]
    rfl

/-- An equivalent 1-state complete Mealy machine with a self-loop (obtained by merging all 3
indistinguishable states of `solovevCounterexample`). -/
def solovevOneState : CompleteMealyMachine Unit Unit Unit where
  start := ()
  step _ _ := ()
  out _ _ := none

theorem solovevOneState_equiv :
    solovevOneState.outputBehaviour = solovevCounterexample.outputBehaviour := by
  funext w
  induction w using List.reverseRecOn with
  | nil =>
    rw [CompleteMealyMachine.outputBehaviour_nil, CompleteMealyMachine.outputBehaviour_nil]
  | append_singleton w σ _ =>
    rw [CompleteMealyMachine.outputBehaviour_append_singleton,
      CompleteMealyMachine.outputBehaviour_append_singleton]
    rfl

/-- **Appendix A theorem**: on `solovevCounterexample`, every distinct pair satisfies situation
`(i)` and fails Solov'ev's orthogonality condition (so no states are merged), yet all states have
identical behaviour and `minComp` reduces the 3-state machine to a minimal 1-state machine
(`Nat.card = 1`). Therefore Solov'ev's orthogonality condition is not necessary. -/
theorem appendixA_solovev_not_necessary :
    (∀ p q : Fin 3, p ≠ q → solovevCounterexample.SituationI p q) ∧
    (∀ p q : Fin 3, ¬ solovevCounterexample.SolovevConditionI p q) ∧
    (∀ p q : Fin 3,
      solovevCounterexample.outputBehaviourFrom p = solovevCounterexample.outputBehaviourFrom q) ∧
    Nat.card (MealyMachine.MinState solovevCounterexample.toMealyMachine) = 1 := by
  refine ⟨fun _ _ h ↦ solovevCounterexample_situationI h,
    solovevCounterexample_not_solovevConditionI,
    solovevCounterexample_same_behaviour, ?_⟩
  have hle : Nat.card (MealyMachine.MinState solovevCounterexample.toMealyMachine) ≤
      Nat.card Unit :=
    MealyMachine.minComp_card_le solovevCounterexample.toMealyMachine solovevOneState
      (solovevOneState_equiv.trans solovevCounterexample.toMealyMachine_outputBehaviour.symm)
  have hpos : 0 < Nat.card (MealyMachine.MinState solovevCounterexample.toMealyMachine) := by
    have : Nonempty (MealyMachine.MinState solovevCounterexample.toMealyMachine) :=
      ⟨solovevCounterexample.toMealyMachine.minComp.start⟩
    exact Nat.card_pos
  have hunit : Nat.card Unit = 1 := by simp
  omega

end Papers.arxiv_2206_04944
