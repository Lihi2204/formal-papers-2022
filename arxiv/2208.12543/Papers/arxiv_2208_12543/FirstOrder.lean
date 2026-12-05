module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans L. Bodlaender, Carla Groenland, Michał
   Pilipczuk, "Parameterized Complexity of Binary CSP: Vertex Cover, Treedepth, and Related
   Parameters", arXiv:2208.12543, https://arxiv.org/abs/2208.12543. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12543.Defs
import Mathlib.Tactic.Linarith

/-!
# Finite Relational Structures, Quantifier-Free FO, `Σ_t` Model-Checking, and `A[t]`

This module defines finite relational structures (`FinRelStruct`), quantifier-free first-order
formulas (`QFFormula`), prenex `Σ_t` first-order sentences (`SigmaFormula`), `p-MC(Σ_t)`
(`SigmaFOMC`), and the `A`-hierarchy (`AClass`, Flum–Grohe Definition 5.7) used in Sections 4.2
and 5 of `arXiv:2208.12543`.
-/

namespace Papers.arxiv_2208_12543

open Cslib Cslib.Complexity Turing.MultiTapeTM

/-! ### Part 1: Finite Relational Structures, `QFFormula`, `SigmaFormula`, and `AClass` -/

public section

/-- A finite relational signature specified by the arities of its relation symbols. -/
abbrev RelSig : Type := List ℕ

/-- A finite relational structure with universe `univ : List ℕ` and relation interpretations
`rels[r] : List (List ℕ)` listing the tuples in relation `r`. -/
@[ext]
structure FinRelStruct where
  /-- Finite universe of elements. -/
  univ : List ℕ
  /-- Interpretations of each relation symbol as a list of tuples. -/
  rels : List (List (List ℕ))
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `FinRelStruct`. -/
@[expose] def encFinRelStruct : FinRelStruct ↪ List Bool :=
  ⟨fun A => encPair (encList encNat) (encList (encList (encList encNat))) (A.univ, A.rels),
    fun A₁ A₂ h => by
      have h' := (encPair (encList encNat) (encList (encList (encList encNat)))).injective h
      cases A₁; cases A₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

theorem encFinRelStruct_eq :
    encFinRelStruct = (
  ⟨fun A => encPair (encList encNat) (encList (encList (encList encNat))) (A.univ, A.rels),
    fun A₁ A₂ h => by
      have h' := (encPair (encList encNat) (encList (encList (encList encNat)))).injective h
      cases A₁; cases A₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩
    ) := rfl

/-- `A` is a valid finite relational structure over signature `sig`. -/
@[expose] def FinRelStruct.IsValidFor (A : FinRelStruct) (sig : RelSig) : Prop :=
  A.rels.length = sig.length ∧
    ∀ r < sig.length, ∀ tup ∈ A.rels.getD r [],
      tup.length = sig.getD r 0 ∧ ∀ x ∈ tup, x ∈ A.univ

theorem FinRelStruct.IsValidFor_unfold_eq (A : FinRelStruct) (sig : RelSig) :
    FinRelStruct.IsValidFor A sig = (
  A.rels.length = sig.length ∧
    ∀ r < sig.length, ∀ tup ∈ A.rels.getD r [],
      tup.length = sig.getD r 0 ∧ ∀ x ∈ tup, x ∈ A.univ
    ) := rfl

/-- Tuple membership in relation `r` of `A`. -/
@[expose] def FinRelStruct.holds (A : FinRelStruct) (r : ℕ) (tup : List ℕ) : Prop :=
  tup ∈ A.rels.getD r []

theorem FinRelStruct.holds_eq (A : FinRelStruct) (r : ℕ) (tup : List ℕ) :
    FinRelStruct.holds A r tup = (tup ∈ A.rels.getD r []) := rfl

/-- Quantifier-free first-order formulas with equality and relational atoms over variable indices
`ℕ`. -/
inductive QFFormula where
  /-- Logical truth `⊤`. -/
  | top : QFFormula
  /-- Logical falsity `⊥`. -/
  | bot : QFFormula
  /-- Equality atom `x_i = x_j`. -/
  | eq : ℕ → ℕ → QFFormula
  /-- Relational atom `R_r(x_{i_1}, ..., x_{i_a})`. -/
  | rel : ℕ → List ℕ → QFFormula
  /-- Negation `¬φ`. -/
  | neg : QFFormula → QFFormula
  /-- Conjunction `φ ∧ ψ`. -/
  | and : QFFormula → QFFormula → QFFormula
  /-- Disjunction `φ ∨ ψ`. -/
  | or : QFFormula → QFFormula → QFFormula
  deriving DecidableEq, Repr, Inhabited

/-- Prefix-code token alphabet for serializing `QFFormula`. -/
abbrev QFToken : Type := ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × List ℕ)

/-- Binary encoding of `QFToken`. -/
@[expose] def encQFToken : QFToken ↪ List Bool :=
  encSum encNat (encSum (encPair encNat encNat) (encPair encNat (encList encNat)))

theorem encQFToken_eq :
    encQFToken =
      (encSum encNat (encSum (encPair encNat encNat) (encPair encNat (encList encNat)))) := rfl

/-- Serialize a `QFFormula` into unambiguous prefix (Polish) notation. -/
@[expose] def QFFormula.toTokens : QFFormula → List QFToken
  | .top => [Sum.inl 0]
  | .bot => [Sum.inl 1]
  | .eq x y => [Sum.inr (Sum.inl (x, y))]
  | .rel r xs => [Sum.inr (Sum.inr (r, xs))]
  | .neg φ => Sum.inl 2 :: φ.toTokens
  | .and φ ψ => Sum.inl 3 :: (φ.toTokens ++ ψ.toTokens)
  | .or φ ψ => Sum.inl 4 :: (φ.toTokens ++ ψ.toTokens)

theorem QFFormula.toTokens_top : QFFormula.top.toTokens = [Sum.inl 0] := rfl
theorem QFFormula.toTokens_bot : QFFormula.bot.toTokens = [Sum.inl 1] := rfl
theorem QFFormula.toTokens_eq (x y : ℕ) :
    (QFFormula.eq x y).toTokens = [Sum.inr (Sum.inl (x, y))] := rfl
theorem QFFormula.toTokens_rel (r : ℕ) (xs : List ℕ) :
    (QFFormula.rel r xs).toTokens = [Sum.inr (Sum.inr (r, xs))] := rfl
theorem QFFormula.toTokens_neg (φ : QFFormula) :
    (QFFormula.neg φ).toTokens = Sum.inl 2 :: φ.toTokens := rfl
theorem QFFormula.toTokens_and (φ ψ : QFFormula) :
    (QFFormula.and φ ψ).toTokens = Sum.inl 3 :: (φ.toTokens ++ ψ.toTokens) := rfl
theorem QFFormula.toTokens_or (φ ψ : QFFormula) :
    (QFFormula.or φ ψ).toTokens = Sum.inl 4 :: (φ.toTokens ++ ψ.toTokens) := rfl

/-- Fuel-bounded prefix parser inverting `QFFormula.toTokens`. -/
@[expose] def parseQFTokens : ℕ → List QFToken → Option (QFFormula × List QFToken)
  | 0, _ => none
  | fuel + 1, toks =>
    match toks with
    | [] => none
    | Sum.inl 0 :: rest => some (.top, rest)
    | Sum.inl 1 :: rest => some (.bot, rest)
    | Sum.inr (Sum.inl (x, y)) :: rest => some (.eq x y, rest)
    | Sum.inr (Sum.inr (r, xs)) :: rest => some (.rel r xs, rest)
    | Sum.inl 2 :: rest =>
      match parseQFTokens fuel rest with
      | some (φ, rest') => some (.neg φ, rest')
      | none => none
    | Sum.inl 3 :: rest =>
      match parseQFTokens fuel rest with
      | some (φ, rest₁) =>
        match parseQFTokens fuel rest₁ with
        | some (ψ, rest₂) => some (.and φ ψ, rest₂)
        | none => none
      | none => none
    | Sum.inl 4 :: rest =>
      match parseQFTokens fuel rest with
      | some (φ, rest₁) =>
        match parseQFTokens fuel rest₁ with
        | some (ψ, rest₂) => some (.or φ ψ, rest₂)
        | none => none
      | none => none
    | _ => none

/-- Size (number of AST nodes) of a `QFFormula`. -/
@[expose] def QFFormula.astSize : QFFormula → ℕ
  | .top | .bot | .eq _ _ | .rel _ _ => 1
  | .neg φ => φ.astSize + 1
  | .and φ ψ => φ.astSize + ψ.astSize + 1
  | .or φ ψ => φ.astSize + ψ.astSize + 1

theorem parseQFTokens_toTokens (φ : QFFormula) :
    ∀ fuel rest, φ.astSize ≤ fuel → parseQFTokens fuel (φ.toTokens ++ rest) = some (φ, rest) := by
  induction φ with
  | top | bot | eq _ _ | rel _ _ =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [QFFormula.astSize] at hf
    | succ fuel => rfl
  | neg φ ih =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [QFFormula.astSize] at hf
    | succ fuel =>
      simp only [QFFormula.toTokens, List.cons_append, parseQFTokens]
      rw [ih fuel rest (by simp [QFFormula.astSize] at hf; omega)]
  | and φ ψ ih₁ ih₂ =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [QFFormula.astSize] at hf
    | succ fuel =>
      simp only [QFFormula.toTokens, List.cons_append, List.append_assoc, parseQFTokens]
      rw [ih₁ fuel (ψ.toTokens ++ rest) (by simp [QFFormula.astSize] at hf; omega)]
      dsimp only
      rw [ih₂ fuel rest (by simp [QFFormula.astSize] at hf; omega)]
  | or φ ψ ih₁ ih₂ =>
    intro fuel rest hf
    cases fuel with
    | zero => simp [QFFormula.astSize] at hf
    | succ fuel =>
      simp only [QFFormula.toTokens, List.cons_append, List.append_assoc, parseQFTokens]
      rw [ih₁ fuel (ψ.toTokens ++ rest) (by simp [QFFormula.astSize] at hf; omega)]
      dsimp only
      rw [ih₂ fuel rest (by simp [QFFormula.astSize] at hf; omega)]

theorem QFFormula.toTokens_injective : Function.Injective QFFormula.toTokens := by
  intro φ₁ φ₂ h
  have h1 := parseQFTokens_toTokens φ₁ (max φ₁.astSize φ₂.astSize) [] (le_max_left _ _)
  have h2 := parseQFTokens_toTokens φ₂ (max φ₁.astSize φ₂.astSize) [] (le_max_right _ _)
  rw [List.append_nil] at h1 h2
  rw [h, h2] at h1
  exact (Prod.mk.inj (Option.some.inj h1)).1.symm

/-- Binary encoding of `QFFormula` via prefix token serialization. -/
@[expose] def encQFFormula : QFFormula ↪ List Bool :=
  ⟨fun φ => encList encQFToken φ.toTokens,
    fun _ _ h => QFFormula.toTokens_injective ((encList encQFToken).injective h)⟩

/-- Semantics of a quantifier-free first-order formula under variable assignment `val`. -/
@[expose] def QFFormula.eval (A : FinRelStruct) (val : ℕ → ℕ) : QFFormula → Prop
  | .top => True
  | .bot => False
  | .eq x y => val x = val y
  | .rel r xs => A.holds r (xs.map val)
  | .neg φ => ¬ φ.eval A val
  | .and φ ψ => φ.eval A val ∧ ψ.eval A val
  | .or φ ψ => φ.eval A val ∨ ψ.eval A val

theorem QFFormula.eval_top (A : FinRelStruct) (val : ℕ → ℕ) :
    QFFormula.top.eval A val = True := rfl
theorem QFFormula.eval_bot (A : FinRelStruct) (val : ℕ → ℕ) :
    QFFormula.bot.eval A val = False := rfl
theorem QFFormula.eval_eq (A : FinRelStruct) (val : ℕ → ℕ) (x y : ℕ) :
    (QFFormula.eq x y).eval A val = (val x = val y) := rfl
theorem QFFormula.eval_rel (A : FinRelStruct) (val : ℕ → ℕ) (r : ℕ) (xs : List ℕ) :
    (QFFormula.rel r xs).eval A val = A.holds r (xs.map val) := rfl
theorem QFFormula.eval_neg (A : FinRelStruct) (val : ℕ → ℕ) (φ : QFFormula) :
    (QFFormula.neg φ).eval A val = (¬ φ.eval A val) := rfl
theorem QFFormula.eval_and (A : FinRelStruct) (val : ℕ → ℕ) (φ ψ : QFFormula) :
    (QFFormula.and φ ψ).eval A val = (φ.eval A val ∧ ψ.eval A val) := rfl
theorem QFFormula.eval_or (A : FinRelStruct) (val : ℕ → ℕ) (φ ψ : QFFormula) :
    (QFFormula.or φ ψ).eval A val = (φ.eval A val ∨ ψ.eval A val) := rfl

/-- Free variables occurring in a `QFFormula`. -/
@[expose] def QFFormula.freeVars : QFFormula → List ℕ
  | .top | .bot => []
  | .eq x y => [x, y]
  | .rel _ xs => xs
  | .neg φ => φ.freeVars
  | .and φ ψ => φ.freeVars ++ ψ.freeVars
  | .or φ ψ => φ.freeVars ++ ψ.freeVars

theorem QFFormula.freeVars_top : QFFormula.top.freeVars = [] := rfl
theorem QFFormula.freeVars_bot : QFFormula.bot.freeVars = [] := rfl
theorem QFFormula.freeVars_eq (x y : ℕ) : (QFFormula.eq x y).freeVars = [x, y] := rfl
theorem QFFormula.freeVars_rel (r : ℕ) (xs : List ℕ) : (QFFormula.rel r xs).freeVars = xs := rfl
theorem QFFormula.freeVars_neg (φ : QFFormula) : (QFFormula.neg φ).freeVars = φ.freeVars := rfl
theorem QFFormula.freeVars_and (φ ψ : QFFormula) :
    (QFFormula.and φ ψ).freeVars = φ.freeVars ++ ψ.freeVars := rfl
theorem QFFormula.freeVars_or (φ ψ : QFFormula) :
    (QFFormula.or φ ψ).freeVars = φ.freeVars ++ ψ.freeVars := rfl

/-- `φ` only references relation symbols of `sig` with matching arities. -/
@[expose] def QFFormula.UsesSig (sig : RelSig) : QFFormula → Prop
  | .top | .bot | .eq _ _ => True
  | .rel r xs => r < sig.length ∧ xs.length = sig.getD r 0
  | .neg φ => φ.UsesSig sig
  | .and φ ψ => φ.UsesSig sig ∧ ψ.UsesSig sig
  | .or φ ψ => φ.UsesSig sig ∧ ψ.UsesSig sig

theorem QFFormula.UsesSig_top (sig : RelSig) : QFFormula.top.UsesSig sig = True := rfl
theorem QFFormula.UsesSig_bot (sig : RelSig) : QFFormula.bot.UsesSig sig = True := rfl
theorem QFFormula.UsesSig_eq (sig : RelSig) (x y : ℕ) :
    (QFFormula.eq x y).UsesSig sig = True := rfl
theorem QFFormula.UsesSig_rel (sig : RelSig) (r : ℕ) (xs : List ℕ) :
    (QFFormula.rel r xs).UsesSig sig = (r < sig.length ∧ xs.length = sig.getD r 0) := rfl
theorem QFFormula.UsesSig_neg (sig : RelSig) (φ : QFFormula) :
    (QFFormula.neg φ).UsesSig sig = φ.UsesSig sig := rfl
theorem QFFormula.UsesSig_and (sig : RelSig) (φ ψ : QFFormula) :
    (QFFormula.and φ ψ).UsesSig sig = (φ.UsesSig sig ∧ ψ.UsesSig sig) := rfl
theorem QFFormula.UsesSig_or (sig : RelSig) (φ ψ : QFFormula) :
    (QFFormula.or φ ψ).UsesSig sig = (φ.UsesSig sig ∧ ψ.UsesSig sig) := rfl

/-- Right-nested conjunction of a list of quantifier-free formulas. -/
@[expose] def QFFormula.bigAnd : List QFFormula → QFFormula
  | [] => .top
  | φ :: fs => .and φ (QFFormula.bigAnd fs)

/-- Right-nested disjunction of a list of quantifier-free formulas. -/
@[expose] def QFFormula.bigOr : List QFFormula → QFFormula
  | [] => .bot
  | φ :: fs => .or φ (QFFormula.bigOr fs)

theorem QFFormula.toTokens_bigAnd (fs : List QFFormula) :
    (QFFormula.bigAnd fs).toTokens =
      (fs.flatMap fun φ => Sum.inl 3 :: φ.toTokens) ++ [Sum.inl 0] := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [bigAnd, toTokens, List.flatMap_cons, List.cons_append, List.append_assoc, ih]

theorem QFFormula.toTokens_bigOr (fs : List QFFormula) :
    (QFFormula.bigOr fs).toTokens =
      (fs.flatMap fun φ => Sum.inl 4 :: φ.toTokens) ++ [Sum.inl 1] := by
  induction fs with
  | nil => rfl
  | cons φ fs ih =>
    simp only [bigOr, toTokens, List.flatMap_cons, List.cons_append, List.append_assoc, ih]

theorem QFFormula.eval_bigAnd (A : FinRelStruct) (val : ℕ → ℕ) (fs : List QFFormula) :
    (QFFormula.bigAnd fs).eval A val ↔ ∀ φ ∈ fs, φ.eval A val := by
  induction fs with
  | nil => simp [bigAnd, eval]
  | cons φ fs ih => simp [bigAnd, eval, ih]

theorem QFFormula.eval_bigOr (A : FinRelStruct) (val : ℕ → ℕ) (fs : List QFFormula) :
    (QFFormula.bigOr fs).eval A val ↔ ∃ φ ∈ fs, φ.eval A val := by
  induction fs with
  | nil => simp [bigOr, eval]
  | cons φ fs ih => simp [bigOr, eval, ih]

theorem QFFormula.usesSig_bigAnd {sig : RelSig} {fs : List QFFormula}
    (h : ∀ φ ∈ fs, φ.UsesSig sig) : (QFFormula.bigAnd fs).UsesSig sig := by
  induction fs with
  | nil => trivial
  | cons φ fs ih =>
    exact ⟨h φ (List.mem_cons_self ..), ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem QFFormula.usesSig_bigOr {sig : RelSig} {fs : List QFFormula}
    (h : ∀ φ ∈ fs, φ.UsesSig sig) : (QFFormula.bigOr fs).UsesSig sig := by
  induction fs with
  | nil => trivial
  | cons φ fs ih =>
    exact ⟨h φ (List.mem_cons_self ..), ih fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)⟩

theorem QFFormula.mem_freeVars_bigAnd {fs : List QFFormula} {x : ℕ} :
    x ∈ (QFFormula.bigAnd fs).freeVars ↔ ∃ φ ∈ fs, x ∈ φ.freeVars := by
  induction fs with
  | nil => simp [bigAnd, freeVars]
  | cons φ fs ih => simp [bigAnd, freeVars, ih]

theorem QFFormula.mem_freeVars_bigOr {fs : List QFFormula} {x : ℕ} :
    x ∈ (QFFormula.bigOr fs).freeVars ↔ ∃ φ ∈ fs, x ∈ φ.freeVars := by
  induction fs with
  | nil => simp [bigOr, freeVars]
  | cons φ fs ih => simp [bigOr, freeVars, ih]

/-- A first-order prenex formula starting with an existential block (`Σ_t` when
`blocks.length ≤ t`), matching Flum–Grohe Definition 5.7 and `arXiv:2208.12543` lines 844–848. -/
@[ext]
structure SigmaFormula where
  /-- Alternating quantifier blocks: block `0` is `∃`, block `1` is `∀`, block `2` is `∃`, etc. -/
  blocks : List (List ℕ)
  /-- Quantifier-free matrix. -/
  matrix : QFFormula
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SigmaFormula`. -/
@[expose] def encSigmaFormula : SigmaFormula ↪ List Bool :=
  ⟨fun φ => encPair (encList (encList encNat)) encQFFormula (φ.blocks, φ.matrix),
    fun φ₁ φ₂ h => by
      have h' := (encPair (encList (encList encNat)) encQFFormula).injective h
      cases φ₁; cases φ₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- Evaluate a single quantifier block (`∃` when `isExists = true`, `∀` when `isExists = false`). -/
@[expose] def evalQuantBlock (A : FinRelStruct) (isExists : Bool) :
    List ℕ → ((ℕ → ℕ) → Prop) → (ℕ → ℕ) → Prop
  | [], P, val => P val
  | v :: vs, P, val =>
    if isExists then ∃ a ∈ A.univ, evalQuantBlock A true vs P (Function.update val v a)
    else ∀ a ∈ A.univ, evalQuantBlock A false vs P (Function.update val v a)

theorem evalQuantBlock_nil (A : FinRelStruct) (isExists : Bool) (P : (ℕ → ℕ) → Prop)
    (val : ℕ → ℕ) : evalQuantBlock A isExists [] P val = P val := rfl

theorem evalQuantBlock_cons (A : FinRelStruct) (isExists : Bool) (v : ℕ) (vs : List ℕ)
    (P : (ℕ → ℕ) → Prop) (val : ℕ → ℕ) :
    evalQuantBlock A isExists (v :: vs) P val =
      (if isExists then ∃ a ∈ A.univ, evalQuantBlock A true vs P (Function.update val v a)
       else ∀ a ∈ A.univ, evalQuantBlock A false vs P (Function.update val v a)) := rfl

/-- Evaluate a list of alternating quantifier blocks starting with `isExists`. -/
@[expose] def evalBlocks (A : FinRelStruct) :
    Bool → List (List ℕ) → QFFormula → (ℕ → ℕ) → Prop
  | _, [], m, val => m.eval A val
  | isExists, vs :: bs, m, val =>
    evalQuantBlock A isExists vs (evalBlocks A (!isExists) bs m) val

theorem evalBlocks_nil (A : FinRelStruct) (isExists : Bool) (m : QFFormula) (val : ℕ → ℕ) :
    evalBlocks A isExists [] m val = m.eval A val := rfl

theorem evalBlocks_cons (A : FinRelStruct) (isExists : Bool) (vs : List ℕ) (bs : List (List ℕ))
    (m : QFFormula) (val : ℕ → ℕ) :
    evalBlocks A isExists (vs :: bs) m val =
      evalQuantBlock A isExists vs (evalBlocks A (!isExists) bs m) val := rfl

/-- Satisfaction `A ⊨ φ` for a `SigmaFormula` (starting with an existential quantifier block). -/
@[expose] def SigmaFormula.eval (A : FinRelStruct) (φ : SigmaFormula) : Prop :=
  evalBlocks A true φ.blocks φ.matrix (fun _ => 0)

theorem SigmaFormula.eval_eq (A : FinRelStruct) (φ : SigmaFormula) :
    φ.eval A = evalBlocks A true φ.blocks φ.matrix (fun _ => 0) := rfl

/-- `φ` is a sentence (every free variable of its matrix is bound by some quantifier block). -/
@[expose] def SigmaFormula.IsSentence (φ : SigmaFormula) : Prop :=
  ∀ x ∈ φ.matrix.freeVars, x ∈ φ.blocks.flatten

/-- `φ` uses only relation symbols of `sig` with matching arities. -/
@[expose] def SigmaFormula.UsesSig (sig : RelSig) (φ : SigmaFormula) : Prop :=
  φ.matrix.UsesSig sig

/-- An instance `(A, φ)` of first-order `Σ_t` model-checking (`p-MC(Σ_t)`). -/
@[ext]
structure SigmaFOMCInstance where
  /-- The finite relational structure `A`. -/
  struct : FinRelStruct
  /-- The `Σ_t` formula `φ`. -/
  formula : SigmaFormula
  deriving DecidableEq, Repr, Inhabited

/-- Binary encoding of `SigmaFOMCInstance`. -/
@[expose] def encSigmaFOMC : SigmaFOMCInstance ↪ List Bool :=
  ⟨fun I => encPair encFinRelStruct encSigmaFormula (I.struct, I.formula),
    fun I₁ I₂ h => by
      have h' := (encPair encFinRelStruct encSigmaFormula).injective h
      cases I₁; cases I₂
      simp only [Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      rfl⟩

/-- Parameter of `SigmaFOMCInstance`: the encoded length `‖φ‖` of the formula `φ`. -/
@[expose] def SigmaFOMCInstance.param (I : SigmaFOMCInstance) : ℕ :=
  (encSigmaFormula I.formula).length

theorem SigmaFOMCInstance.param_eq (I : SigmaFOMCInstance) :
    SigmaFOMCInstance.param I = ((encSigmaFormula I.formula).length) := rfl

/-- **`p-MC(Σ_t)` over signature `sig`** (Flum–Grohe Definition 5.7): valid `sig`-structures `A`
satisfying a `Σ_t`-sentence `φ` over `sig`. -/
@[expose] def SigmaFOMC (sig : RelSig) (t : ℕ) : Set SigmaFOMCInstance :=
  {I | I.struct.IsValidFor sig ∧ I.formula.UsesSig sig ∧
       I.formula.IsSentence ∧ I.formula.blocks.length ≤ t ∧
       I.formula.eval I.struct}

/-- **The `A`-hierarchy `A[t]`** (Flum–Grohe Definition 5.7): parameterized problems FPT-reducible
to `p-MC(Σ_t)` over some fixed finite relational signature `sig`. -/
@[expose] def AClass (t : ℕ) {α : Type} (enc : α ↪ List Bool) (κ : α → ℕ) : Set (Set α) :=
  {P | ∃ sig : RelSig,
    FPTReducible enc encSigmaFOMC κ SigmaFOMCInstance.param P (SigmaFOMC sig t)}

end

end Papers.arxiv_2208_12543
