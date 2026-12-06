module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samira Attou, Ludovic Mignot, Clément
   Miklarz, Florent Nicart, "Monadic Expressions and their Derivatives", arXiv:2208.14724,
   https://arxiv.org/abs/2208.14724, DOI: https://doi.org/10.4204/EPTCS.367.4. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Category.KleisliCat
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Computability.DFA
public import Mathlib.Computability.NFA
public import Papers.arxiv_2208_14724.Derivatives

/-!
# Categorical Automata and Monadic Derivative Automata

This module formalizes Section 6 (`sec aut cons`, `main.tex:785-841`) of Attou, Mignot,
Miklarz, and Nicart, *"Monadic Expressions and their Derivatives"*:

## Main definitions

* `Papers.arxiv_2208_14724.CatAutomaton`: `C`-automata `(I, Q, F, i, δ, f)` over an alphabet
  `A` in a category `C`, together with word transitions `transWord` and morphism-valued weights
  `weight`.
* `Papers.arxiv_2208_14724.PartialDFA` and `Papers.arxiv_2208_14724.WeightedAutomaton`:
  partial deterministic and finitely supported weighted automata.
* `Papers.arxiv_2208_14724.ofDFA`, `Papers.arxiv_2208_14724.partialDFAEquiv`,
  `Papers.arxiv_2208_14724.nfaEquiv`, and `Papers.arxiv_2208_14724.weightedAutomatonEquiv`:
  exact correspondences with `Type`-, `KleisliCat Option`-, `KleisliCat SetM`-, and
  `KleisliCat (LinComb K)`-automata.
* `Papers.arxiv_2208_14724.derivativeAutomaton`: the Kleisli-category derivative automaton
  associated with an expressive support `S` and a proper `M`-monadic expression `E`.

## Main results

* `Papers.arxiv_2208_14724.CatAutomaton.transWord_append`: monoid-homomorphism extension of
  `δ` to `List A`.
* `Papers.arxiv_2208_14724.ofDFA_weight_iff`,
  `Papers.arxiv_2208_14724.ofPartialDFA_weight_iff`,
  `Papers.arxiv_2208_14724.ofNFA_weight_iff`,
  `Papers.arxiv_2208_14724.ofWeightedAutomaton_weight`: weight preservation for all four
  classical automaton classes.
* `Papers.arxiv_2208_14724.derivativeAutomaton_weight`: the Kleisli derivative automaton of
  `E` assigns weight `ProperExpr.weight w E` to every word `w`.
-/

namespace Papers.arxiv_2208_14724

open CategoryTheory

public section

universe u v w

/-! ## Categorical Automata (`main.tex:795-813`) -/

/-- A `C`-automaton over alphabet `A` with initial object `I`, state object `Q`, and final object
`F` (`main.tex:795-804`). -/
@[ext]
structure CatAutomaton (C : Type u) [Category.{v} C] (A : Type w) (I Q F : C) where
  /-- Initial morphism `i : I ⟶ Q`. -/
  initMor : I ⟶ Q
  /-- Transition family `δ : A → (Q ⟶ Q)`. -/
  trans : A → (Q ⟶ Q)
  /-- Final / value morphism `f : Q ⟶ F`. -/
  finalMor : Q ⟶ F

namespace CatAutomaton

variable {C : Type u} [Category.{v} C] {A : Type w} {I Q F : C}

/-- Extension of the transition function `δ` to words in `List A` (`main.tex:806-807`),
ordered diagrammatically so `transWord (a :: w) = trans a ≫ transWord w`. -/
def transWord (M : CatAutomaton C A I Q F) : List A → (Q ⟶ Q)
  | [] => 𝟙 Q
  | a :: v => M.trans a ≫ M.transWord v

@[simp]
theorem transWord_nil (M : CatAutomaton C A I Q F) : M.transWord [] = 𝟙 Q := by rfl

@[simp]
theorem transWord_cons (M : CatAutomaton C A I Q F) (a : A) (v : List A) :
    M.transWord (a :: v) = M.trans a ≫ M.transWord v := by rfl

theorem transWord_singleton (M : CatAutomaton C A I Q F) (a : A) :
    M.transWord [a] = M.trans a := by
  rw [M.transWord_cons, M.transWord_nil, Category.comp_id]

/-- `transWord` is a monoid homomorphism from `(List A, ++, [])` into diagrammatic composition on
`Q ⟶ Q` (`main.tex:806-807`). -/
theorem transWord_append (M : CatAutomaton C A I Q F) (u v : List A) :
    M.transWord (u ++ v) = M.transWord u ≫ M.transWord v := by
  induction u with
  | nil => simp [M.transWord_nil]
  | cons a u ih =>
    simp [ih, M.transWord_cons, Category.assoc]

/-- The weight morphism `f ∘ δ(w) ∘ i : I ⟶ F` associated with a word `w` (`main.tex:809-813`). -/
def weight (M : CatAutomaton C A I Q F) (w : List A) : I ⟶ F :=
  M.initMor ≫ M.transWord w ≫ M.finalMor

theorem weight_eq (M : CatAutomaton C A I Q F) (w : List A) :
    M.weight w = M.initMor ≫ M.transWord w ≫ M.finalMor := by rfl

end CatAutomaton

/-- View a morphism in `KleisliCat M` as an ordinary Kleisli arrow `α → M β`. -/
def kleisliEval {M : Type u → Type u} [Monad M] {α β : Type u}
    (f : KleisliCat.mk M α ⟶ KleisliCat.mk M β) (x : α) : M β :=
  f x

theorem kleisliEval_apply {M : Type u → Type u} [Monad M] {α β : Type u} (f : α → M β) (x : α) :
    kleisliEval (f : KleisliCat.mk M α ⟶ KleisliCat.mk M β) x = f x := by rfl

theorem kleisliEval_id {M : Type u → Type u} [Monad M] (α : Type u) (x : α) :
    kleisliEval (𝟙 (KleisliCat.mk M α)) x = pure x := by rfl

theorem kleisliEval_comp {M : Type u → Type u} [Monad M] {α β γ : Type u}
    (f : KleisliCat.mk M α ⟶ KleisliCat.mk M β)
    (g : KleisliCat.mk M β ⟶ KleisliCat.mk M γ) (x : α) :
    kleisliEval (f ≫ g) x = (kleisliEval f x >>= kleisliEval g) := by rfl

/-! ## Complete DFAs as `Type`-Automata (`main.tex:815-818`) -/

section CompleteDFA

variable {A : Type w} {Q : Type u}

/-- Embedding of a complete Mathlib `DFA A Q` into a `Type u`-automaton with `I = PUnit` and
`F = ULift Bool` (`main.tex:815-818`). -/
def ofDFA (D : DFA A Q) [DecidablePred (· ∈ D.accept)] :
    CatAutomaton (Type u) A PUnit.{u + 1} Q (ULift.{u} Bool) where
  initMor := TypeCat.ofHom (fun _ ↦ D.start)
  trans a := TypeCat.ofHom (fun q ↦ D.step q a)
  finalMor := TypeCat.ofHom (fun q ↦ ULift.up.{u} (decide (q ∈ D.accept)))

/-- Extraction of a Mathlib `DFA A Q` from a `Type u`-automaton with `I = PUnit` and
`F = ULift Bool` (`main.tex:817-818`). -/
def toDFA (C : CatAutomaton (Type u) A PUnit.{u + 1} Q (ULift.{u} Bool)) : DFA A Q where
  step q a := C.trans a q
  start := C.initMor PUnit.unit
  accept := {q | (C.finalMor q).down = true}

theorem toDFA_ofDFA (D : DFA A Q) [DecidablePred (· ∈ D.accept)] :
    toDFA (ofDFA D) = D := by
  cases D with | mk step start accept =>
  simp only [toDFA, ofDFA, TypeCat.ofHom_apply, decide_eq_true_eq]
  rfl

theorem ofDFA_transWord (D : DFA A Q) [DecidablePred (· ∈ D.accept)] (w : List A) (q : Q) :
    (ofDFA D).transWord w q = D.evalFrom q w := by
  induction w generalizing q with
  | nil => simp [DFA.evalFrom_nil]
  | cons a v ih =>
    rw [CatAutomaton.transWord_cons, types_comp_apply, DFA.evalFrom_cons]
    exact ih (D.step q a)

/-- The `Type u`-automaton `ofDFA D` accepts a word `w` iff `w ∈ D.accepts`
(`main.tex:817-818`). -/
theorem ofDFA_weight_iff (D : DFA A Q) [DecidablePred (· ∈ D.accept)] (w : List A) :
    ((ofDFA D).weight w PUnit.unit).down = true ↔ w ∈ D.accepts := by
  rw [CatAutomaton.weight_eq, types_comp_apply, types_comp_apply]
  change (ULift.up.{u} (decide (((ofDFA D).transWord w D.start) ∈ D.accept))).down = true ↔ _
  rw [ofDFA_transWord, decide_eq_true_eq, DFA.mem_accepts]
  rfl

theorem toDFA_accepts_iff (C : CatAutomaton (Type u) A PUnit.{u + 1} Q (ULift.{u} Bool))
    (w : List A) :
    w ∈ (toDFA C).accepts ↔ (C.weight w PUnit.unit).down = true := by
  have htr : ∀ (v : List A) (q : Q), (toDFA C).evalFrom q v = C.transWord v q := by
    intro v; induction v with
    | nil => intro q; simp [DFA.evalFrom_nil]
    | cons a v ih =>
      intro q
      rw [DFA.evalFrom_cons, CatAutomaton.transWord_cons, types_comp_apply]
      exact ih (C.trans a q)
  rw [DFA.mem_accepts, CatAutomaton.weight_eq, types_comp_apply, types_comp_apply]
  change ((toDFA C).evalFrom (C.initMor PUnit.unit) w) ∈ {q | (C.finalMor q).down = true} ↔ _
  rw [htr]
  rfl

end CompleteDFA

/-! ## Partial DFAs as `KleisliCat Option`-Automata (`main.tex:832`) -/

/-- A (possibly incomplete) deterministic automaton over alphabet `A` and state set `Q`
(`main.tex:832`). -/
@[ext]
structure PartialDFA (A : Type w) (Q : Type u) where
  /-- Optional initial state. -/
  start : Option Q
  /-- Partial transition function. -/
  step : Q → A → Option Q
  /-- Set of accepting states. -/
  accept : Set Q

namespace PartialDFA

variable {A : Type w} {Q : Type u}

/-- Evaluation of a `PartialDFA` from an optional state along a word. -/
def evalFrom (D : PartialDFA A Q) : Option Q → List A → Option Q
  | q, [] => q
  | q, a :: v => D.evalFrom (q >>= fun s ↦ D.step s a) v

@[simp]
theorem evalFrom_nil (D : PartialDFA A Q) (q : Option Q) : D.evalFrom q [] = q := by rfl

@[simp]
theorem evalFrom_cons (D : PartialDFA A Q) (q : Option Q) (a : A) (v : List A) :
    D.evalFrom q (a :: v) = D.evalFrom (q >>= fun s ↦ D.step s a) v := by rfl

theorem evalFrom_bind (D : PartialDFA A Q) (q : Option Q) (w : List A) :
    D.evalFrom q w = (q >>= fun s ↦ D.evalFrom (some s) w) := by
  induction w generalizing q with
  | nil => simp
  | cons a v ih =>
    rw [evalFrom_cons, ih]
    cases q with
    | none => rfl
    | some s =>
      exact (ih (D.step s a)).symm

/-- Language accepted by a `PartialDFA`. -/
def accepts (D : PartialDFA A Q) : Language A :=
  {w | ∃ q, D.evalFrom D.start w = some q ∧ q ∈ D.accept}

theorem mem_accepts (D : PartialDFA A Q) (w : List A) :
    w ∈ D.accepts ↔ ∃ q, D.evalFrom D.start w = some q ∧ q ∈ D.accept := by rfl

end PartialDFA

section KleisliOption

variable {A : Type w} {Q : Type u}

/-- Embedding of a `PartialDFA A Q` into a `KleisliCat Option`-automaton with `I = F = 1`
(`main.tex:832`). -/
noncomputable def ofPartialDFA (D : PartialDFA A Q) :
    CatAutomaton (KleisliCat Option) A
      (KleisliCat.mk Option PUnit.{u + 1}) (KleisliCat.mk Option Q)
      (KleisliCat.mk Option PUnit.{u + 1}) where
  initMor _ := D.start
  trans a q := D.step q a
  finalMor q := by classical exact if q ∈ D.accept then some PUnit.unit else none

/-- Extraction of a `PartialDFA A Q` from a `KleisliCat Option`-automaton with `I = F = 1`
(`main.tex:832`). -/
def toPartialDFA
    (C : CatAutomaton (KleisliCat Option) A
      (KleisliCat.mk Option PUnit.{u + 1}) (KleisliCat.mk Option Q)
      (KleisliCat.mk Option PUnit.{u + 1})) : PartialDFA A Q where
  start := kleisliEval C.initMor PUnit.unit
  step q a := kleisliEval (C.trans a) q
  accept := {q | kleisliEval C.finalMor q = some PUnit.unit}

/-- Exact equivalence between `PartialDFA A Q` and `KleisliCat Option`-automata with `I = F = 1`
(`main.tex:832`). -/
noncomputable def partialDFAEquiv :
    PartialDFA A Q ≃
      CatAutomaton (KleisliCat Option) A
        (KleisliCat.mk Option PUnit.{u + 1}) (KleisliCat.mk Option Q)
        (KleisliCat.mk Option PUnit.{u + 1}) where
  toFun := ofPartialDFA
  invFun := toPartialDFA
  left_inv D := by
    ext q
    · rfl
    · rfl
    · change (by classical exact if q ∈ D.accept then some PUnit.unit else none) =
        some PUnit.unit ↔ q ∈ D.accept
      classical
      split_ifs with h <;> simp [h]
  right_inv C := by
    apply CatAutomaton.ext
    · funext x; cases x; rfl
    · rfl
    · funext x
      dsimp only [ofPartialDFA, toPartialDFA]
      split_ifs with h
      · exact h.symm
      · cases hx : C.finalMor x with
        | none => rfl
        | some u => cases u; exact absurd hx h

theorem ofPartialDFA_transWord (D : PartialDFA A Q) (w : List A) (q : Q) :
    kleisliEval ((ofPartialDFA D).transWord w) q = D.evalFrom (some q) w := by
  induction w generalizing q with
  | nil =>
    rw [CatAutomaton.transWord_nil, kleisliEval_id]
    rfl
  | cons a v ih =>
    rw [CatAutomaton.transWord_cons, kleisliEval_comp, PartialDFA.evalFrom_cons,
      PartialDFA.evalFrom_bind]
    change D.step q a >>= kleisliEval ((ofPartialDFA D).transWord v) = _
    congr 1; funext s; exact ih s

/-- The `KleisliCat Option`-automaton `ofPartialDFA D` assigns `some PUnit.unit` to `w` iff
`w ∈ D.accepts` (`main.tex:832`). -/
theorem ofPartialDFA_weight_iff (D : PartialDFA A Q) (w : List A) :
    kleisliEval ((ofPartialDFA D).weight w) PUnit.unit = some PUnit.unit ↔ w ∈ D.accepts := by
  rw [CatAutomaton.weight_eq, kleisliEval_comp, PartialDFA.mem_accepts]
  have hcomp :
      kleisliEval ((ofPartialDFA D).transWord w ≫ (ofPartialDFA D).finalMor) =
        fun q ↦ kleisliEval ((ofPartialDFA D).transWord w) q >>=
          kleisliEval (ofPartialDFA D).finalMor := by
    funext q; exact kleisliEval_comp _ _ q
  rw [hcomp, ← bind_assoc]
  have hrun : (kleisliEval (ofPartialDFA D).initMor PUnit.unit >>=
      kleisliEval ((ofPartialDFA D).transWord w)) = D.evalFrom D.start w := by
    rw [PartialDFA.evalFrom_bind]
    change D.start >>= kleisliEval ((ofPartialDFA D).transWord w) = _
    congr 1; funext s; exact ofPartialDFA_transWord D w s
  rw [hrun]
  cases h : D.evalFrom D.start w with
  | none =>
    change (none : Option PUnit.{u + 1}) = some PUnit.unit ↔ _
    simp
  | some q =>
    change kleisliEval (ofPartialDFA D).finalMor q = some PUnit.unit ↔ _
    simp only [Option.some.injEq, exists_eq_left']
    change (by classical exact if q ∈ D.accept then some PUnit.unit else none) =
      some PUnit.unit ↔ _
    classical
    split_ifs with hq <;> simp [hq]

end KleisliOption

/-! ## NFAs as `KleisliCat SetM`-Automata (`main.tex:833`) -/

section KleisliSet

variable {A : Type w} {Q : Type u}

/-- Embedding of a Mathlib `NFA A Q` into a `KleisliCat SetM`-automaton with `I = F = 1`
(`main.tex:833`). -/
def ofNFA (N : NFA A Q) :
    CatAutomaton (KleisliCat SetM) A
      (KleisliCat.mk SetM PUnit.{u + 1}) (KleisliCat.mk SetM Q)
      (KleisliCat.mk SetM PUnit.{u + 1}) where
  initMor _ := (N.start : Set Q)
  trans a q := (N.step q a : Set Q)
  finalMor q := (Set.ofPred fun _ : PUnit.{u + 1} ↦ q ∈ N.accept : Set PUnit.{u + 1})

/-- Extraction of a Mathlib `NFA A Q` from a `KleisliCat SetM`-automaton with `I = F = 1`
(`main.tex:833`). -/
def toNFA
    (C : CatAutomaton (KleisliCat SetM) A
      (KleisliCat.mk SetM PUnit.{u + 1}) (KleisliCat.mk SetM Q)
      (KleisliCat.mk SetM PUnit.{u + 1})) : NFA A Q where
  step q a := (kleisliEval (C.trans a) q).run
  start := (kleisliEval C.initMor PUnit.unit).run
  accept := {q | PUnit.unit ∈ (kleisliEval C.finalMor q).run}

/-- Exact equivalence between Mathlib's `NFA A Q` and `KleisliCat SetM`-automata with `I = F = 1`
(`main.tex:833`). -/
def nfaEquiv :
    NFA A Q ≃
      CatAutomaton (KleisliCat SetM) A
        (KleisliCat.mk SetM PUnit.{u + 1}) (KleisliCat.mk SetM Q)
        (KleisliCat.mk SetM PUnit.{u + 1}) where
  toFun := ofNFA
  invFun := toNFA
  left_inv N := by
    cases N with | mk step start accept =>
    simp only [toNFA, ofNFA, kleisliEval]
    congr 1
  right_inv C := by
    apply CatAutomaton.ext
    · funext x; cases x; rfl
    · rfl
    · funext x
      change (Set.ofPred fun _ : PUnit.{u + 1} ↦ PUnit.unit ∈ (kleisliEval C.finalMor x).run :
        Set PUnit.{u + 1}) = (kleisliEval C.finalMor x).run
      ext u; cases u; rfl

private theorem setM_pure_run {α : Type u} (a : α) : (pure a : SetM α).run = {a} := by
  exact Set.pure_def a

private theorem setM_bind_run {α β : Type u} (s : SetM α) (f : α → SetM β) :
    (s >>= f).run = ⋃ x ∈ s.run, (f x).run :=
  @Set.bind_def.{u} α β s.run (fun x ↦ (f x).run)

theorem ofNFA_transWord (N : NFA A Q) (w : List A) (q : Q) :
    (kleisliEval ((ofNFA N).transWord w) q).run = N.evalFrom {q} w := by
  induction w generalizing q with
  | nil =>
    rw [CatAutomaton.transWord_nil, kleisliEval_id, NFA.evalFrom_nil, setM_pure_run]
  | cons a v ih =>
    rw [CatAutomaton.transWord_cons, kleisliEval_comp, NFA.evalFrom_cons, setM_bind_run]
    rw [NFA.evalFrom_eq_biUnion_singleton]
    have hstep : N.stepSet {q} a = N.step q a := by
      simp [NFA.stepSet]
    rw [hstep]
    refine Set.iUnion₂_congr fun s _ ↦ ih s

/-- The `KleisliCat SetM`-automaton `ofNFA N` accepts `w` (gives `{PUnit.unit}`) iff
`w ∈ N.accepts` (`main.tex:833`). -/
theorem ofNFA_weight_iff (N : NFA A Q) (w : List A) :
    PUnit.unit ∈ (kleisliEval ((ofNFA N).weight w) PUnit.unit).run ↔ w ∈ N.accepts := by
  rw [CatAutomaton.weight_eq, kleisliEval_comp, NFA.mem_accepts]
  have hcomp :
      kleisliEval ((ofNFA N).transWord w ≫ (ofNFA N).finalMor) =
        fun q ↦ kleisliEval ((ofNFA N).transWord w) q >>=
          kleisliEval (ofNFA N).finalMor := by
    funext q; exact kleisliEval_comp _ _ q
  rw [hcomp, ← bind_assoc, setM_bind_run]
  have hrun : (kleisliEval (ofNFA N).initMor PUnit.unit >>=
      kleisliEval ((ofNFA N).transWord w)).run = N.evalFrom N.start w := by
    rw [setM_bind_run, NFA.evalFrom_eq_biUnion_singleton]
    refine Set.iUnion₂_congr fun s _ ↦ ofNFA_transWord N w s
  rw [hrun]
  simp only [Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨q, hq_run, hq_acc⟩
    exact ⟨q, hq_acc, hq_run⟩
  · rintro ⟨q, hq_acc, hq_run⟩
    exact ⟨q, hq_run, hq_acc⟩

end KleisliSet

/-! ## Weighted Automata as `KleisliCat (LinComb K)`-Automata (`main.tex:834`) -/

/-- A finitely supported weighted automaton over alphabet `A`, state set `Q`, and semiring `K`
(`main.tex:834`). -/
@[ext]
structure WeightedAutomaton (A : Type w) (Q : Type u) (K : Type u) [Semiring K] where
  /-- Initial weight vector in `Q →₀ K`. -/
  init : Q →₀ K
  /-- Transition weight function `A → Q → (Q →₀ K)`. -/
  trans : A → Q → (Q →₀ K)
  /-- Final weight function `Q → K`. -/
  final : Q → K

namespace WeightedAutomaton

variable {A : Type w} {Q : Type u} {K : Type u} [Semiring K]

/-- Single-letter transition step on state weight vectors. -/
noncomputable def stepVec (W : WeightedAutomaton A Q K) (v : Q →₀ K) (a : A) : Q →₀ K :=
  v.sum fun q k ↦ (W.trans a q).mapRange (k * ·) (mul_zero k)

/-- Word evaluation on state weight vectors. -/
noncomputable def evalFrom (W : WeightedAutomaton A Q K) : (Q →₀ K) → List A → (Q →₀ K)
  | v, [] => v
  | v, a :: w => W.evalFrom (W.stepVec v a) w

@[simp]
theorem evalFrom_nil (W : WeightedAutomaton A Q K) (v : Q →₀ K) : W.evalFrom v [] = v := by rfl

@[simp]
theorem evalFrom_cons (W : WeightedAutomaton A Q K) (v : Q →₀ K) (a : A) (w : List A) :
    W.evalFrom v (a :: w) = W.evalFrom (W.stepVec v a) w := by rfl

/-- Scalar weight assigned by `W` to a word `w`. -/
noncomputable def weight (W : WeightedAutomaton A Q K) (w : List A) : K :=
  (W.evalFrom W.init w).sum fun q k ↦ k * W.final q

end WeightedAutomaton

section KleisliLinComb

variable {A : Type w} {Q : Type u} {K : Type u} [Semiring K]

/-- Embedding of a `WeightedAutomaton A Q K` into a `KleisliCat (LinComb K)`-automaton with
`I = F = 1` (`main.tex:834`). -/
noncomputable def ofWeightedAutomaton (W : WeightedAutomaton A Q K) :
    CatAutomaton (KleisliCat (LinComb K)) A
      (KleisliCat.mk (LinComb K) PUnit.{u + 1}) (KleisliCat.mk (LinComb K) Q)
      (KleisliCat.mk (LinComb K) PUnit.{u + 1}) where
  initMor _ := ⟨W.init⟩
  trans a q := ⟨W.trans a q⟩
  finalMor q := LinComb.ofScalar (W.final q)

/-- Extraction of a `WeightedAutomaton A Q K` from a `KleisliCat (LinComb K)`-automaton with
`I = F = 1` (`main.tex:834`). -/
noncomputable def toWeightedAutomaton
    (C : CatAutomaton (KleisliCat (LinComb K)) A
      (KleisliCat.mk (LinComb K) PUnit.{u + 1}) (KleisliCat.mk (LinComb K) Q)
      (KleisliCat.mk (LinComb K) PUnit.{u + 1})) : WeightedAutomaton A Q K where
  init := (kleisliEval C.initMor PUnit.unit).toFinsupp
  trans a q := (kleisliEval (C.trans a) q).toFinsupp
  final q := LinComb.toScalar (kleisliEval C.finalMor q)

/-- Exact equivalence between `WeightedAutomaton A Q K` and `KleisliCat (LinComb K)`-automata
with `I = F = 1` (`main.tex:834`). -/
noncomputable def weightedAutomatonEquiv :
    WeightedAutomaton A Q K ≃
      CatAutomaton (KleisliCat (LinComb K)) A
        (KleisliCat.mk (LinComb K) PUnit.{u + 1}) (KleisliCat.mk (LinComb K) Q)
        (KleisliCat.mk (LinComb K) PUnit.{u + 1}) where
  toFun := ofWeightedAutomaton
  invFun := toWeightedAutomaton
  left_inv W := by
    ext x
    · rfl
    · rfl
    · exact LinComb.toScalar_ofScalar (W.final x)
  right_inv C := by
    apply CatAutomaton.ext
    · funext x; cases x; rfl
    · rfl
    · funext x; exact LinComb.ofScalar_toScalar (kleisliEval C.finalMor x)

private theorem linComb_bind_stepVec (W : WeightedAutomaton A Q K) (v : Q →₀ K) (a : A) :
    ((⟨v⟩ : LinComb K Q) >>= kleisliEval ((ofWeightedAutomaton W).trans a)) =
      ⟨W.stepVec v a⟩ := by
  ext q
  rw [LinComb.bind_toFinsupp, WeightedAutomaton.stepVec]
  rw [Finsupp.sum_apply, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun s _ ↦ ?_
  rw [LinComb.smulLC_toFinsupp_apply, Finsupp.mapRange_apply]
  rfl

private theorem ofWeightedAutomaton_evalFrom (W : WeightedAutomaton A Q K) (v : Q →₀ K)
    (w : List A) :
    ((⟨v⟩ : LinComb K Q) >>= kleisliEval ((ofWeightedAutomaton W).transWord w)) =
      ⟨W.evalFrom v w⟩ := by
  induction w generalizing v with
  | nil =>
    rw [CatAutomaton.transWord_nil, WeightedAutomaton.evalFrom_nil]
    have hid : kleisliEval (𝟙 (KleisliCat.mk (LinComb K) Q)) = pure := by
      funext q; exact kleisliEval_id Q q
    rw [hid, bind_pure]
  | cons a rest ih =>
    rw [CatAutomaton.transWord_cons, WeightedAutomaton.evalFrom_cons]
    have hcomp :
        kleisliEval ((ofWeightedAutomaton W).trans a ≫ (ofWeightedAutomaton W).transWord rest) =
          fun q ↦ kleisliEval ((ofWeightedAutomaton W).trans a) q >>=
            kleisliEval ((ofWeightedAutomaton W).transWord rest) := by
      funext q; exact kleisliEval_comp _ _ q
    rw [hcomp, ← bind_assoc, linComb_bind_stepVec]
    exact ih (W.stepVec v a)

/-- The `KleisliCat (LinComb K)`-automaton `ofWeightedAutomaton W` assigns the exact scalar weight
`W.weight w` to every word `w` (`main.tex:834`). -/
theorem ofWeightedAutomaton_weight (W : WeightedAutomaton A Q K) (w : List A) :
    LinComb.toScalar (kleisliEval ((ofWeightedAutomaton W).weight w) PUnit.unit) = W.weight w := by
  rw [CatAutomaton.weight_eq, kleisliEval_comp]
  have hcomp :
      kleisliEval ((ofWeightedAutomaton W).transWord w ≫ (ofWeightedAutomaton W).finalMor) =
        fun q ↦ kleisliEval ((ofWeightedAutomaton W).transWord w) q >>=
          kleisliEval (ofWeightedAutomaton W).finalMor := by
    funext q; exact kleisliEval_comp _ _ q
  rw [hcomp, ← bind_assoc]
  change LinComb.toScalar
    ((((⟨W.init⟩ : LinComb K Q) >>= kleisliEval ((ofWeightedAutomaton W).transWord w)) >>=
      kleisliEval (ofWeightedAutomaton W).finalMor)) = _
  rw [ofWeightedAutomaton_evalFrom, WeightedAutomaton.weight, LinComb.toScalar_eq_apply,
    LinComb.bind_toFinsupp, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun q _ ↦ ?_
  rw [LinComb.smulLC_toFinsupp_apply]
  change (W.evalFrom W.init w) q * (LinComb.ofScalar (W.final q)).toFinsupp PUnit.unit = _
  rw [LinComb.ofScalar_toFinsupp, Finsupp.single_eq_same]

end KleisliLinComb

/-! ## Derivative Automaton in `KleisliCat M` (`main.tex:838-840`) -/

section DerivativeAutomaton

variable {M : Type u → Type u} [Monad M] [LawfulMonad M] [Semiring (M PUnit.{u + 1})]
  {A : Type u}

/-- The derivative automaton associated with an expressive support `S` and a proper `M`-monadic
expression `E` in the Kleisli category `KleisliCat M` (`main.tex:838-840`):
initial morphism `pure E`, transition `δ(a)(E') = d_a(E')`, final morphism `Null`. -/
noncomputable def derivativeAutomaton (S : ExpressiveSupport M A) (E : ProperExpr M A) :
    CatAutomaton (KleisliCat M) A
      (KleisliCat.mk M PUnit.{u + 1}) (KleisliCat.mk M (ProperExpr M A))
      (KleisliCat.mk M PUnit.{u + 1}) where
  initMor _ := pure E
  trans a E' := derivChar S a E'
  finalMor E' := ProperExpr.null E'

@[simp]
theorem derivativeAutomaton_initMor (S : ExpressiveSupport M A) (E : ProperExpr M A) :
    kleisliEval (derivativeAutomaton S E).initMor PUnit.unit = pure E := by rfl

@[simp]
theorem derivativeAutomaton_trans (S : ExpressiveSupport M A) (E : ProperExpr M A) (a : A)
    (E' : ProperExpr M A) :
    kleisliEval ((derivativeAutomaton S E).trans a) E' = derivChar S a E' := by rfl

@[simp]
theorem derivativeAutomaton_finalMor (S : ExpressiveSupport M A) (E : ProperExpr M A)
    (E' : ProperExpr M A) :
    kleisliEval (derivativeAutomaton S E).finalMor E' = ProperExpr.null E' := by rfl

/-- Word transitions in `derivativeAutomaton S E` coincide with iterated word derivatives
`derivWord S w` (`main.tex:838-840`). -/
theorem derivativeAutomaton_transWord (S : ExpressiveSupport M A) (E : ProperExpr M A)
    (w : List A) (E₀ : ProperExpr M A) :
    kleisliEval ((derivativeAutomaton S E).transWord w) E₀ = derivWord S w E₀ := by
  induction w generalizing E₀ with
  | nil =>
    rw [CatAutomaton.transWord_nil, kleisliEval_id, derivWord_nil S E₀]
  | cons a v ih =>
    rw [CatAutomaton.transWord_cons, kleisliEval_comp, derivWord_cons]
    change derivChar S a E₀ >>= kleisliEval ((derivativeAutomaton S E).transWord v) = _
    congr 1; funext F; exact ih F

/-- Soundness of the derivative automaton construction (`main.tex:838-840`): for every word
`w : List A`, `kleisliEval ((derivativeAutomaton S E).weight w) PUnit.unit = ProperExpr.weight w E`.
-/
theorem derivativeAutomaton_weight (S : ExpressiveSupport M A) (E : ProperExpr M A) (w : List A) :
    kleisliEval ((derivativeAutomaton S E).weight w) PUnit.unit = ProperExpr.weight w E := by
  rw [CatAutomaton.weight_eq, kleisliEval_comp]
  change pure E >>= kleisliEval ((derivativeAutomaton S E).transWord w ≫
      (derivativeAutomaton S E).finalMor) = _
  rw [pure_bind, kleisliEval_comp, derivativeAutomaton_transWord]
  exact (weight_eq_derivWord_bind_null S E w).symm

end DerivativeAutomaton

end

end Papers.arxiv_2208_14724
