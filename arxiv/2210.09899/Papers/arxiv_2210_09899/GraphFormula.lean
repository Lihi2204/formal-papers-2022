module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Lampis, "First Order Logic on
   Pathwidth Revisited Again", arXiv:2210.09899, https://arxiv.org/abs/2210.09899, DOI:
   https://doi.org/10.46298/lmcs-22(2:26)2026. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09899.Similarity
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD

/-!
# Binary-Encoded Graph First-Order Formulas and Elementary Bounded-Degree Model Checking

This module constructs:

1. An explicit first-order syntax `GraphFormula k` (`GraphSentence := GraphFormula 0`) in exact
   equivalence (`GraphFormula.equivBoundedFormula`) with Mathlib's
   `FirstOrder.Language.graph.BoundedFormula Empty k`, together with an injective binary encoding
   `encGraphSentence : GraphSentence ↪ List Bool` as a postfix subformula array on which both
   `quantifierRank` and `quantifierCount` are polynomial-time computable in unary.
2. A two-pass non-recursive multi-tape Turing machine evaluator `evalBoundedDegreePad`
   (certified in `Turing.MultiTapeTM.ComputableInPolyTime` on `(G, φ, budget)` with `budget` in
   unary) that decides `modelsSentence G.induced φ.toSentence` on every graph `G` of maximum degree
   at most `D` whenever `seeseBudget D (quantifierRank φ.toSentence) ≤ budget`, using Lemma
    (`models_snoc_iff_of_isRSimilar`) to prune each quantifier instantiation to
   the current terminals plus one representative per `(2 ^ r - 1)`-similarity class of
   non-terminals. Since `seeseBudget (D q) q` is elementary whenever `D` is elementary, this
   discharges the bounded-degree model-checking step of Theorem
   (`fopathwidth.tex:1624–1635`) under standard Lean axioms alone.
-/

public section

namespace Papers.arxiv_2210_09899

open scoped List

open PaperLib Cslib.Complexity Turing.MultiTapeTM FirstOrder Language Cslib.Logic.FO

/-! ### Concrete first-order graph formulas and equivalence with `Language.graph` -/

/-- Concrete syntax of first-order formulas in the language of graphs with `k` free variables. -/
inductive GraphFormula : ℕ → Type
  | falsum {k : ℕ} : GraphFormula k
  | equal {k : ℕ} (i j : Fin k) : GraphFormula k
  | adj {k : ℕ} (i j : Fin k) : GraphFormula k
  | imp {k : ℕ} (φ₁ φ₂ : GraphFormula k) : GraphFormula k
  | all {k : ℕ} (ψ : GraphFormula (k + 1)) : GraphFormula k
  deriving DecidableEq, Repr

/-- Closed first-order sentences in the language of graphs (`k = 0` free variables). -/
abbrev GraphSentence : Type := GraphFormula 0

/-- Translate a `GraphFormula k` into Mathlib's `Language.graph.BoundedFormula Empty k`. -/
@[expose] def GraphFormula.toBoundedFormula : ∀ {k : ℕ}, GraphFormula k →
    Language.graph.BoundedFormula Empty k
  | _, .falsum => .falsum
  | _, .equal i j => (Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j))
  | _, .adj i j => Language.adj.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j))
  | _, .imp φ₁ φ₂ => φ₁.toBoundedFormula.imp φ₂.toBoundedFormula
  | _, .all ψ => ψ.toBoundedFormula.all

/-- Underlying `FirstOrder.Language.graph.Sentence` of a `GraphSentence`. -/
abbrev GraphSentence.toSentence (φ : GraphSentence) : Language.graph.Sentence :=
  φ.toBoundedFormula

/-- `falsum` maps to `.falsum`. -/
@[simp] theorem GraphFormula.toBoundedFormula_falsum {k : ℕ} :
    (GraphFormula.falsum (k := k)).toBoundedFormula = .falsum := rfl
/-- `.equal i j` maps to variable equality. -/
@[simp] theorem GraphFormula.toBoundedFormula_equal {k : ℕ} (i j : Fin k) :
    (GraphFormula.equal i j).toBoundedFormula =
      (Term.var (Sum.inr i)).bdEqual (Term.var (Sum.inr j)) := rfl
/-- `.adj i j` maps to binary adjacency. -/
@[simp] theorem GraphFormula.toBoundedFormula_adj {k : ℕ} (i j : Fin k) :
    (GraphFormula.adj i j).toBoundedFormula =
      Language.adj.boundedFormula₂ (Term.var (Sum.inr i)) (Term.var (Sum.inr j)) := rfl
/-- `.imp` maps to implication. -/
@[simp] theorem GraphFormula.toBoundedFormula_imp {k : ℕ} (φ₁ φ₂ : GraphFormula k) :
    (φ₁.imp φ₂).toBoundedFormula = φ₁.toBoundedFormula.imp φ₂.toBoundedFormula := rfl
/-- `.all` maps to universal quantification. -/
@[simp] theorem GraphFormula.toBoundedFormula_all {k : ℕ} (ψ : GraphFormula (k + 1)) :
    ψ.all.toBoundedFormula = ψ.toBoundedFormula.all := rfl

/-- Satisfaction of `φ.toSentence` unfolds directly to `models G Fin.elim0 φ.toBoundedFormula`. -/
theorem GraphSentence.modelsSentence_toSentence_iff {V : Type*} (G : _root_.SimpleGraph V)
    (φ : GraphSentence) :
    modelsSentence G φ.toSentence ↔ models G Fin.elim0 φ.toBoundedFormula :=
  modelsSentence_iff_models G φ.toBoundedFormula

/-- Extract the unique variable index `Fin k` from any `Language.graph.Term (Empty ⊕ Fin k)`. -/
@[expose] def graphTermVar {k : ℕ} : Language.graph.Term (Empty ⊕ Fin k) → Fin k
  | .var (.inl e) => e.elim
  | .var (.inr i) => i
  | .func f _ => by
    cases f

private lemma graphTerm_eq_var {k : ℕ} (t : Language.graph.Term (Empty ⊕ Fin k)) :
    t = Term.var (Sum.inr (graphTermVar t)) := by
  cases t with
  | var s => cases s with | inl e => exact e.elim | inr _ => rfl
  | func f _ => exact f.elim

/-- Translate any Mathlib `Language.graph.BoundedFormula Empty k` back into `GraphFormula k`. -/
@[expose] def GraphFormula.ofBoundedFormula : ∀ {k : ℕ},
    Language.graph.BoundedFormula Empty k → GraphFormula k
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (graphTermVar t₁) (graphTermVar t₂)
  | _, @BoundedFormula.rel _ _ _ l R ts =>
    match l, R, ts with
    | 0, R, _ => nomatch R
    | 1, R, _ => nomatch R
    | 2, _, ts => .adj (graphTermVar (ts 0)) (graphTermVar (ts 1))
    | _ + 3, R, _ => nomatch R
  | _, .imp φ₁ φ₂ => .imp (ofBoundedFormula φ₁) (ofBoundedFormula φ₂)
  | _, .all ψ => .all (ofBoundedFormula ψ)

/-- Exact equivalence between `GraphFormula k` and Mathlib's
`FirstOrder.Language.graph.BoundedFormula Empty k`. -/
@[expose] def GraphFormula.equivBoundedFormula (k : ℕ) :
    GraphFormula k ≃ Language.graph.BoundedFormula Empty k where
  toFun := toBoundedFormula
  invFun := ofBoundedFormula
  left_inv := by
    have h : ∀ {m : ℕ} (φ : GraphFormula m), ofBoundedFormula φ.toBoundedFormula = φ := by
      intro m φ; induction φ with
      | falsum | equal _ _ | adj _ _ => rfl
      | imp a b iha ihb => simp [toBoundedFormula, ofBoundedFormula, iha, ihb]
      | all a ih => simp [toBoundedFormula, ofBoundedFormula, ih]
    exact h
  right_inv := by
    have h : ∀ {m : ℕ} (φ : Language.graph.BoundedFormula Empty m),
        (ofBoundedFormula φ).toBoundedFormula = φ := by
      intro m φ; induction φ with
      | falsum => rfl
      | equal t₁ t₂ =>
        simp only [ofBoundedFormula, toBoundedFormula, Term.bdEqual]
        rw [← graphTerm_eq_var t₁, ← graphTerm_eq_var t₂]
      | @rel _ l R ts =>
        match l with
        | 0 | 1 | _ + 3 => exact nomatch R
        | 2 =>
          cases R
          simp only [ofBoundedFormula, toBoundedFormula, Relations.boundedFormula₂,
            Relations.boundedFormula, Language.adj]
          congr 1; funext a; fin_cases a
          · exact (graphTerm_eq_var (ts 0)).symm
          · exact (graphTerm_eq_var (ts 1)).symm
      | imp a b iha ihb => simp [ofBoundedFormula, iha, ihb]
      | all a ih => simp [ofBoundedFormula, ih]
    exact h

/-- Quantifier rank of a `GraphFormula k`. -/
@[expose] def GraphFormula.qrank : ∀ {k : ℕ}, GraphFormula k → ℕ
  | _, .falsum | _, .equal _ _ | _, .adj _ _ => 0
  | _, .imp φ₁ φ₂ => max φ₁.qrank φ₂.qrank
  | _, .all ψ => ψ.qrank + 1

/-- Quantifier rank of `.falsum`. -/
@[simp] theorem GraphFormula.qrank_falsum {k : ℕ} : (GraphFormula.falsum (k := k)).qrank = 0 := rfl
/-- Quantifier rank of `.equal`. -/
@[simp] theorem GraphFormula.qrank_equal {k : ℕ} (i j : Fin k) :
    (GraphFormula.equal i j).qrank = 0 := rfl
/-- Quantifier rank of `.adj`. -/
@[simp] theorem GraphFormula.qrank_adj {k : ℕ} (i j : Fin k) :
    (GraphFormula.adj i j).qrank = 0 := rfl
/-- Quantifier rank of `.imp`. -/
@[simp] theorem GraphFormula.qrank_imp {k : ℕ} (φ₁ φ₂ : GraphFormula k) :
    (φ₁.imp φ₂).qrank = max φ₁.qrank φ₂.qrank := rfl
/-- Quantifier rank of `.all`. -/
@[simp] theorem GraphFormula.qrank_all {k : ℕ} (ψ : GraphFormula (k + 1)) :
    ψ.all.qrank = ψ.qrank + 1 := rfl

/-- Total quantifier count of a `GraphFormula k`. -/
@[expose] def GraphFormula.qcount : ∀ {k : ℕ}, GraphFormula k → ℕ
  | _, .falsum | _, .equal _ _ | _, .adj _ _ => 0
  | _, .imp φ₁ φ₂ => φ₁.qcount + φ₂.qcount
  | _, .all ψ => ψ.qcount + 1

/-- `GraphFormula.qrank` agrees identically with `Cslib.Logic.FO.quantifierRank`. -/
@[simp]
theorem GraphFormula.qrank_eq_quantifierRank : ∀ {k : ℕ} (φ : GraphFormula k),
    φ.qrank = quantifierRank φ.toBoundedFormula
  | _, .falsum => by simp [qrank, toBoundedFormula]
  | _, .equal _ _ => by simp [qrank, toBoundedFormula, Term.bdEqual]
  | _, .adj _ _ => by simp [qrank, toBoundedFormula, Relations.boundedFormula₂,
    Relations.boundedFormula]
  | _, .imp a b => by simp [qrank, toBoundedFormula, qrank_eq_quantifierRank a,
    qrank_eq_quantifierRank b]
  | _, .all a => by simp [qrank, toBoundedFormula, qrank_eq_quantifierRank a]

/-- `GraphFormula.qcount` agrees identically with `quantifierCount`. -/
@[simp]
theorem GraphFormula.qcount_eq_quantifierCount : ∀ {k : ℕ} (φ : GraphFormula k),
    φ.qcount = quantifierCount φ.toBoundedFormula
  | _, .falsum | _, .equal _ _ | _, .adj _ _ => rfl
  | _, .imp a b => by simp [qcount, toBoundedFormula, qcount_eq_quantifierCount a,
    qcount_eq_quantifierCount b]
  | _, .all a => by simp [qcount, toBoundedFormula, qcount_eq_quantifierCount a]

/-! ### Postfix subformula-array binary encoding `encGraphFormula` / `encGraphSentence` -/

/-- One serialized subformula node in the postfix representation of a `GraphFormula`. -/
@[ext]
structure FormulaNode where
  /-- Constructor tag: `0 = falsum`, `1 = equal`, `2 = adj`, `3 = imp`, `4 = all`. -/
  tag : ℕ
  /-- Number of free variables at this subformula. -/
  arity : ℕ
  /-- Left variable index (tags `1, 2`) or first child index (tags `3, 4`). -/
  arg1 : ℕ
  /-- Right variable index (tags `1, 2`) or second child index (tag `3`). -/
  arg2 : ℕ
  /-- Quantifier rank of this subformula. -/
  qrank : ℕ
  deriving DecidableEq, Repr

/-- Default fallback node. -/
@[expose] def defaultFormulaNode : FormulaNode := ⟨0, 0, 0, 0, 0⟩

/-- Unary-field binary encoding of `FormulaNode`. -/
enc_structure encFormulaNode : FormulaNode where
  tag : encUnary,
  arity : encUnary,
  arg1 : encUnary,
  arg2 : encUnary,
  qrank : encUnary

attribute [local fun_prop] encFormulaNode_tag_polyTime encFormulaNode_arity_polyTime
  encFormulaNode_arg1_polyTime encFormulaNode_arg2_polyTime encFormulaNode_qrank_polyTime
  encFormulaNode_mk_polyTime

/-- Serialize a `GraphFormula k` into a nonempty postfix node array starting at base index `off`. -/
@[expose] def GraphFormula.toNodes : ∀ {k : ℕ}, GraphFormula k → ℕ → List FormulaNode
  | k, .falsum, _ => [⟨0, k, 0, 0, 0⟩]
  | k, .equal i j, _ => [⟨1, k, i.val, j.val, 0⟩]
  | k, .adj i j, _ => [⟨2, k, i.val, j.val, 0⟩]
  | k, .imp φ₁ φ₂, off =>
    let n₁ := φ₁.toNodes off
    let n₂ := φ₂.toNodes (off + n₁.length)
    n₁ ++ n₂ ++ [⟨3, k, off + n₁.length - 1, off + n₁.length + n₂.length - 1,
      max φ₁.qrank φ₂.qrank⟩]
  | k, .all ψ, off =>
    let n₁ := ψ.toNodes off
    n₁ ++ [⟨4, k, off + n₁.length - 1, 0, ψ.qrank + 1⟩]

/-- Node serialization of `.falsum`. -/
@[simp] theorem GraphFormula.toNodes_falsum {k : ℕ} (off : ℕ) :
    (GraphFormula.falsum (k := k)).toNodes off = [⟨0, k, 0, 0, 0⟩] := rfl
/-- Node serialization of `.equal`. -/
@[simp] theorem GraphFormula.toNodes_equal {k : ℕ} (i j : Fin k) (off : ℕ) :
    (GraphFormula.equal i j).toNodes off = [⟨1, k, i.val, j.val, 0⟩] := rfl
/-- Node serialization of `.adj`. -/
@[simp] theorem GraphFormula.toNodes_adj {k : ℕ} (i j : Fin k) (off : ℕ) :
    (GraphFormula.adj i j).toNodes off = [⟨2, k, i.val, j.val, 0⟩] := rfl
/-- Node serialization of `.imp`. -/
@[simp] theorem GraphFormula.toNodes_imp {k : ℕ} (φ₁ φ₂ : GraphFormula k) (off : ℕ) :
    (φ₁.imp φ₂).toNodes off = φ₁.toNodes off ++ φ₂.toNodes (off + (φ₁.toNodes off).length) ++
      [⟨3, k, off + (φ₁.toNodes off).length - 1, off + (φ₁.toNodes off).length +
        (φ₂.toNodes (off + (φ₁.toNodes off).length)).length - 1, max φ₁.qrank φ₂.qrank⟩] := rfl
/-- Node serialization of `.all`. -/
@[simp] theorem GraphFormula.toNodes_all {k : ℕ} (ψ : GraphFormula (k + 1)) (off : ℕ) :
    ψ.all.toNodes off =
      ψ.toNodes off ++ [⟨4, k, off + (ψ.toNodes off).length - 1, 0, ψ.qrank + 1⟩] := rfl

/-- Every serialized formula has positive node count. -/
theorem GraphFormula.toNodes_length_pos : ∀ {k : ℕ} (φ : GraphFormula k) (off : ℕ),
    1 ≤ (φ.toNodes off).length
  | _, .falsum, _ | _, .equal _ _, _ | _, .adj _ _, _ => le_rfl
  | _, .imp _ _, _ => by simp [toNodes]; omega
  | _, .all _, _ => by simp [toNodes]

/-- Auxiliary helper `GraphFormula` for bounded-degree first-order evaluation. -/
lemma GraphFormula.toNodes_getLast {k : ℕ} (φ : GraphFormula k) (off : ℕ) :
    ((φ.toNodes off).reverse.headD defaultFormulaNode).qrank = φ.qrank ∧
    ((φ.toNodes off).reverse.headD defaultFormulaNode).tag =
      match φ with
      | .falsum => 0 | .equal _ _ => 1 | .adj _ _ => 2 | .imp _ _ => 3 | .all _ => 4 := by
  cases φ <;> simp [toNodes, qrank]

/-- `GraphFormula.toNodes · off` is injective for every `k` and `off`. -/
theorem GraphFormula.toNodes_injective : ∀ {k : ℕ} {φ₁ φ₂ : GraphFormula k} {off : ℕ},
    φ₁.toNodes off = φ₂.toNodes off → φ₁ = φ₂ := by
  intro k φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ off h
    have ht := congrArg (fun l ↦ (l.reverse.headD defaultFormulaNode).tag) h
    cases φ₂ <;> simp [toNodes] at ht h ⊢
  | equal i₁ j₁ =>
    intro φ₂ off h
    have ht := congrArg (fun l ↦ (l.reverse.headD defaultFormulaNode).tag) h
    cases φ₂ with
    | equal i₂ j₂ =>
      simp only [toNodes, List.cons.injEq, FormulaNode.mk.injEq] at h
      exact congrArg₂ equal (Fin.ext h.1.2.2.1) (Fin.ext h.1.2.2.2.1)
    | _ => simp [toNodes] at ht
  | adj i₁ j₁ =>
    intro φ₂ off h
    have ht := congrArg (fun l ↦ (l.reverse.headD defaultFormulaNode).tag) h
    cases φ₂ with
    | adj i₂ j₂ =>
      simp only [toNodes, List.cons.injEq, FormulaNode.mk.injEq] at h
      exact congrArg₂ adj (Fin.ext h.1.2.2.1) (Fin.ext h.1.2.2.2.1)
    | _ => simp [toNodes] at ht
  | imp a₁ b₁ iha ihb =>
    intro φ₂ off h
    have ht := congrArg (fun l ↦ (l.reverse.headD defaultFormulaNode).tag) h
    cases φ₂ with
    | imp a₂ b₂ =>
      simp only [toNodes] at h
      have ⟨hpre, hroot⟩ := List.append_inj' h rfl
      have ha1 := congrArg FormulaNode.arg1 (List.singleton_injective hroot)
      dsimp only at ha1
      have hp1 := a₁.toNodes_length_pos off
      have hp2 := a₂.toNodes_length_pos off
      have hlen1 : (a₁.toNodes off).length = (a₂.toNodes off).length := by omega
      have ⟨heqa, heqb⟩ := List.append_inj hpre hlen1
      rw [hlen1] at heqb
      exact congrArg₂ imp (iha heqa) (ihb heqb)
    | _ => simp [toNodes] at ht
  | all ψ₁ ih =>
    intro φ₂ off h
    have ht := congrArg (fun l ↦ (l.reverse.headD defaultFormulaNode).tag) h
    cases φ₂ with
    | all ψ₂ =>
      simp only [toNodes] at h
      exact congrArg all (ih (List.append_inj' h rfl).1)
    | _ => simp [toNodes] at ht

/-- Auxiliary helper `GraphFormula` for bounded-degree first-order evaluation. -/
lemma GraphFormula.countP_tag_four : ∀ {k : ℕ} (φ : GraphFormula k) (off : ℕ),
    (φ.toNodes off).countP (fun nd ↦ nd.tag == 4) = φ.qcount
  | _, .falsum, _ | _, .equal _ _, _ | _, .adj _ _, _ => rfl
  | _, .imp a b, off => by
    simp [toNodes, qcount, List.countP_append, countP_tag_four a, countP_tag_four b]
  | _, .all a, off => by
    simp [toNodes, qcount, List.countP_append, countP_tag_four a]

/-- Injective binary encoding of `GraphFormula k` via its postfix subformula node list. -/
@[expose] def encGraphFormula (k : ℕ) : GraphFormula k ↪ List Bool where
  toFun φ := encList encFormulaNode (φ.toNodes 0)
  inj' _ _ h := GraphFormula.toNodes_injective ((encList encFormulaNode).injective h)

/-- Injective binary encoding of closed graph FO sentences `GraphSentence`. -/
abbrev encGraphSentence : GraphSentence ↪ List Bool := encGraphFormula 0

/-- Every `GraphSentence` has `quantifierRank ≤ quantifierCount ≤ (encGraphSentence φ).length`. -/
theorem quantifierCount_le_length_encGraphSentence (φ : GraphSentence) :
    quantifierCount φ.toSentence ≤ (encGraphSentence φ).length := by
  rw [← φ.qcount_eq_quantifierCount, ← φ.countP_tag_four 0]
  exact (List.countP_le_length).trans (length_le_length_encList encFormulaNode (φ.toNodes 0))

/-- `quantifierRank φ.toSentence` is bounded by `(encGraphSentence φ).length`. -/
theorem quantifierRank_le_length_encGraphSentence (φ : GraphSentence) :
    quantifierRank φ.toSentence ≤ (encGraphSentence φ).length :=
  (quantifierRank_le_quantifierCount φ.toSentence).trans
    (quantifierCount_le_length_encGraphSentence φ)

/-- Extracting the postfix node list `φ.toNodes 0` is trivially polynomial-time (`rfl` on codes). -/
theorem computableInPolyTime_toNodes (k : ℕ) :
    ComputableInPolyTime (fun φ : GraphFormula k ↦ φ.toNodes 0)
      (encGraphFormula k) (encList encFormulaNode) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

/-- `quantifierRank φ.toSentence` is polynomial-time computable in unary from `encGraphSentence`. -/
theorem computableInPolyTime_quantifierRank :
    ComputableInPolyTime (fun φ : GraphSentence ↦ quantifierRank φ.toSentence)
      encGraphSentence encUnary := by
  open ComputableInPolyTime in
  have hnodes := computableInPolyTime_toNodes 0
  have hhd := listHeadDWithInput ((listReverse encFormulaNode).comp hnodes)
    (const defaultFormulaNode : ComputableInPolyTime _ encGraphSentence encFormulaNode)
  exact (encFormulaNode_qrank_polyTime hhd).of_enc_eq fun φ ↦ by
    dsimp only [Function.comp_apply]; rw [(φ.toNodes_getLast 0).1, φ.qrank_eq_quantifierRank]

/-- `quantifierCount φ.toSentence` is polynomial-time computable in unary from
`encGraphSentence`. -/
theorem computableInPolyTime_quantifierCount :
    ComputableInPolyTime (fun φ : GraphSentence ↦ quantifierCount φ.toSentence)
      encGraphSentence encUnary := by
  open ComputableInPolyTime in
  have hc := countPWithInput (test := fun (_ : GraphSentence) (nd : FormulaNode) ↦ nd.tag == 4)
    (computableInPolyTime_toNodes 0)
    (unary_beq (encFormulaNode_tag_polyTime (snd _ _))
      (const 4 : ComputableInPolyTime _ _ encUnary))
  convert hc using 1
  funext φ
  exact (φ.qcount_eq_quantifierCount.symm.trans (φ.countP_tag_four 0).symm)

/-! ### Executable bounded-degree FO model checker `evalBoundedDegreePad` -/

/-- Radius-`rad` non-terminal reachable list of `v` in `G` avoiding terminal list `tup`. -/
@[expose] def nontermReachList (G : Graph) (tup : List ℕ) (rad v : ℕ) : List ℕ :=
  let N := G.distinctVertices.filter fun u ↦ !tup.elem u
  let step (ball : List ℕ) : List ℕ :=
    N.filter fun w ↦ ball.elem w || ball.any fun u ↦ G.adjBool u w
  step^[rad] (N.filter fun u ↦ u == v)

/-- Base-`base` digit `idx` of unary code `code`, computed via iterated unary division. -/
@[expose] def decodeDigit (code base idx : ℕ) : ℕ :=
  ((fun x ↦ x / base)^[idx] code) % base

/-- Exact arithmetic identity `decodeDigit code base idx = (code / base ^ idx) % base`. -/
theorem decodeDigit_eq (code base : ℕ) : ∀ idx : ℕ,
    decodeDigit code base idx = (code / base ^ idx) % base := by
  have hdiv : ∀ idx : ℕ, (fun x ↦ x / base)^[idx] code = code / base ^ idx := by
    intro idx; induction idx with
    | zero => simp
    | succ idx ih => rw [Function.iterate_succ_apply', ih, Nat.div_div_eq_div_mul, ← pow_succ]
  exact fun idx ↦ by rw [decodeDigit, hdiv idx]

/-- Test whether unary code `code` encodes a terminal-fixing isomorphism `r₁ ≃ r₂` sending
`v₁ ↦ v₂` in `G` relative to terminal list `tup`. -/
@[expose] def isSimilarCodeBool (G : Graph) (tup r₁ r₂ : List ℕ) (v₁ v₂ code : ℕ) : Bool :=
  let s := r₁.length
  let f (a : ℕ) : ℕ := decodeDigit code s a
  (s == r₂.length) &&
  (f (r₁.idxOf v₁) == r₂.idxOf v₂) &&
  ((List.range s).all fun a ↦ (List.range s).all fun b ↦ (a == b) || (f a != f b)) &&
  (tup.all fun t ↦ (List.range s).all fun a ↦
    G.adjBool t (r₁.getD a 0) == G.adjBool t (r₂.getD (f a) 0)) &&
  ((List.range s).all fun a ↦ (List.range s).all fun b ↦
    G.adjBool (r₁.getD a 0) (r₁.getD b 0) == G.adjBool (r₂.getD (f a) 0) (r₂.getD (f b) 0))

/-- Budget-capped test for `IsRSimilar G.induced T G.induced T rad v₁ v₂`. -/
@[expose] def areSimilarCapBool (G : Graph) (tup : List ℕ) (rad budget v₁ v₂ : ℕ) : Bool :=
  let r₁ := nontermReachList G tup (min budget rad) v₁
  let r₂ := nontermReachList G tup (min budget rad) v₂
  (List.range budget).any fun code ↦ isSimilarCodeBool G tup r₁ r₂ v₁ v₂ code

/-- Greedily collect up to `budget` pairwise non-`rad`-similar non-terminal representatives. -/
@[expose] def nontermRepsCap (G : Graph) (tup : List ℕ) (rad budget : ℕ) : List ℕ :=
  let N := G.distinctVertices.filter fun u ↦ !tup.elem u
  N.foldl (fun reps v ↦
    if decide (reps.length < budget) &&
       !(reps.any fun u ↦ areSimilarCapBool G tup rad budget u v)
    then reps ++ [v] else reps) []

/-- Candidate quantifier-instantiation domain at quantifier rank `qr = q' + 1`: all distinct
vertices of `G` occurring in `tup` together with `nontermRepsCap G tup (2 ^ qr - 1) budget`. -/
@[expose] def extendDomainCap (G : Graph) (tup : List ℕ) (qr budget : ℕ) : List ℕ :=
  let rad := ((fun x ↦ min budget (x + x))^[min budget qr] (min budget 1)) - 1
  let reps := nontermRepsCap G tup rad budget
  (G.distinctVertices.filter fun u ↦ tup.elem u || reps.elem u).take budget

/-- Functional update replacing entry `idx` of a list `l` with `val` (using fallback `d`). -/
@[expose] def listUpdateAt {α : Type} (d : α) (l : List α) (idx : ℕ) (val : α) : List α :=
  (List.range l.length).map fun i ↦ if i == idx then val else l.getD i d

/-- Length preservation of `listUpdateAt`. -/
@[simp] theorem listUpdateAt_length {α : Type} (d : α) (l : List α) (idx : ℕ) (val : α) :
    (listUpdateAt d l idx val).length = l.length := by simp [listUpdateAt]

/-- Entrywise read-after-write characterization of `listUpdateAt`. -/
theorem listUpdateAt_getD {α : Type} (d : α) (l : List α) (idx : ℕ) (val : α) (j : ℕ)
    (hj : j < l.length) :
    (listUpdateAt d l idx val).getD j d = if j = idx then val else l.getD j d := by
  simp only [listUpdateAt, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hj, Option.map_some, Option.getD_some, beq_iff_eq]

/-- Pass 1 (top-down): collect budget-capped lists of needed variable assignments for each node. -/
@[expose] def neededTuplesPass (G : Graph) (nodes : List FormulaNode) (budget : ℕ) :
    List (List (List ℕ)) :=
  let m := nodes.length
  let init : List (List (List ℕ)) :=
    (List.range m).map fun i ↦ if i + 1 == m then ([ [] ] : List (List ℕ)).take budget else []
  (List.range m).reverse.foldl (fun req idx ↦
    let nd := nodes.getD idx defaultFormulaNode
    let tups := (req.getD idx []).take budget
    if nd.tag == 3 then
      listUpdateAt [] (listUpdateAt [] req nd.arg1 tups) nd.arg2 tups
    else if nd.tag == 4 then
      let small := tups.filter fun tup ↦ decide (tup.length < m)
      let child := (small.flatMap fun tup ↦
        (extendDomainCap G tup nd.qrank budget).map fun v ↦ tup ++ [v]).take budget
      listUpdateAt [] req nd.arg1 child
    else req) init

/-- Look up the truth value stored for `tup` at node `idx` in `vals`. -/
@[expose] def lookupNodeVal (vals : List (List (List ℕ × Bool))) (idx : ℕ) (tup : List ℕ) : Bool :=
  (((vals.getD idx []).find? fun tb ↦ decide (tb.1 = tup)).map Prod.snd).getD false

/-- Truncating `vals` past `c` leaves `lookupNodeVal _ c tup` unchanged. -/
theorem lookupNodeVal_take (vals : List (List (List ℕ × Bool))) {c idx : ℕ} (hc : c < idx)
    (tup : List ℕ) : lookupNodeVal (vals.take idx) c tup = lookupNodeVal vals c tup := by
  dsimp only [lookupNodeVal]
  by_cases hcv : c < vals.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hc]
  · have h1 : (vals.take idx)[c]? = none := List.getElem?_eq_none (by simp; omega)
    have h2 : vals[c]? = none := List.getElem?_eq_none (by omega)
    simp [List.getD_eq_getElem?_getD, h1, h2]

/-- Reading `lookupNodeVal vals idx tup` from a row of the form `ts.map fun t ↦ (t, f t)`. -/
theorem lookupNodeVal_of_getD_map {vals : List (List (List ℕ × Bool))} {idx : ℕ}
    {ts : List (List ℕ)} {f : List ℕ → Bool} {tup : List ℕ}
    (hrow : vals.getD idx [] = ts.map fun t ↦ (t, f t)) (htup : tup ∈ ts) :
    lookupNodeVal vals idx tup = f tup := by
  dsimp only [lookupNodeVal]
  rw [hrow]
  have hmem : (tup, f tup) ∈ ts.map fun t ↦ (t, f t) := List.mem_map_of_mem htup
  cases hf : (ts.map fun t ↦ (t, f t)).find? (fun tb ↦ decide (tb.1 = tup)) with
  | none => have := List.find?_eq_none.mp hf _ hmem; simp at this
  | some tb =>
    obtain ⟨t', _, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
    have hteq : t' = tup := of_decide_eq_true (by simpa using List.find?_some hf)
    subst hteq; rfl

/-- Option-branch characterization of `lookupNodeVal` via `Option.isSome` and `Option.getD`. -/
theorem lookupNodeVal_eq_ite_isSome (vals : List (List (List ℕ × Bool))) (idx : ℕ)
    (tup : List ℕ) :
    lookupNodeVal vals idx tup =
      if ((vals.getD idx []).find? fun tb ↦ decide (tb.1 = tup)).isSome then
        (((vals.getD idx []).find? fun tb ↦ decide (tb.1 = tup)).getD ([], false)).2
      else false := by
  dsimp only [lookupNodeVal]
  cases (vals.getD idx []).find? (fun tb ↦ decide (tb.1 = tup)) <;> rfl

/-- Evaluate a single `FormulaNode` at assignment `tup` from already-computed child rows `vals`. -/
@[expose] def evalSingleNode (G : Graph) (vals : List (List (List ℕ × Bool))) (nd : FormulaNode)
    (tup : List ℕ) (budget : ℕ) : Bool :=
  if nd.tag == 0 then false
  else if nd.tag == 1 then tup.getD nd.arg1 0 == tup.getD nd.arg2 0
  else if nd.tag == 2 then G.adjBool (tup.getD nd.arg1 0) (tup.getD nd.arg2 0)
  else if nd.tag == 3 then
    !(lookupNodeVal vals nd.arg1 tup) || lookupNodeVal vals nd.arg2 tup
  else if nd.tag == 4 then
    (extendDomainCap G tup nd.qrank budget).all fun v ↦
      lookupNodeVal vals nd.arg1 (tup ++ [v])
  else false

/-- Evaluation of tag `0` (`falsum`). -/
@[simp] theorem evalSingleNode_tag_zero (G : Graph) (vals : List (List (List ℕ × Bool)))
    (ar a1 a2 qr : ℕ) (tup : List ℕ) (budget : ℕ) :
    evalSingleNode G vals ⟨0, ar, a1, a2, qr⟩ tup budget = false := rfl
/-- Evaluation of tag `1` (`equal`). -/
@[simp] theorem evalSingleNode_tag_one (G : Graph) (vals : List (List (List ℕ × Bool)))
    (ar a1 a2 qr : ℕ) (tup : List ℕ) (budget : ℕ) :
    evalSingleNode G vals ⟨1, ar, a1, a2, qr⟩ tup budget = (tup.getD a1 0 == tup.getD a2 0) := rfl
/-- Evaluation of tag `2` (`adj`). -/
@[simp] theorem evalSingleNode_tag_two (G : Graph) (vals : List (List (List ℕ × Bool)))
    (ar a1 a2 qr : ℕ) (tup : List ℕ) (budget : ℕ) :
    evalSingleNode G vals ⟨2, ar, a1, a2, qr⟩ tup budget =
      G.adjBool (tup.getD a1 0) (tup.getD a2 0) := rfl
/-- Evaluation of tag `3` (`imp`). -/
@[simp] theorem evalSingleNode_tag_three (G : Graph) (vals : List (List (List ℕ × Bool)))
    (ar a1 a2 qr : ℕ) (tup : List ℕ) (budget : ℕ) :
    evalSingleNode G vals ⟨3, ar, a1, a2, qr⟩ tup budget =
      (!(lookupNodeVal vals a1 tup) || lookupNodeVal vals a2 tup) := rfl
/-- Evaluation of tag `4` (`all`). -/
@[simp] theorem evalSingleNode_tag_four (G : Graph) (vals : List (List (List ℕ × Bool)))
    (ar a1 a2 qr : ℕ) (tup : List ℕ) (budget : ℕ) :
    evalSingleNode G vals ⟨4, ar, a1, a2, qr⟩ tup budget =
      ((extendDomainCap G tup qr budget).all fun v ↦ lookupNodeVal vals a1 (tup ++ [v])) := rfl

/-- Pass 2 (bottom-up): evaluate every node on its requested tuple list. -/
@[expose] def evalNodesPass (G : Graph) (nodes : List FormulaNode) (req : List (List (List ℕ)))
    (budget : ℕ) : List (List (List ℕ × Bool)) :=
  (List.range nodes.length).foldl (fun vals idx ↦
    let nd := nodes.getD idx defaultFormulaNode
    let tups := (req.getD idx []).take budget
    let row := tups.map fun tup ↦ (tup, evalSingleNode G vals nd tup budget)
    vals ++ [row]) []

/-- Budget-padded bounded-degree first-order model checker (`fopathwidth.tex:1624–1635`). -/
@[expose] def evalBoundedDegreePad (G : Graph) (φ : GraphSentence) (budget : ℕ) : Bool :=
  let nodes := φ.toNodes 0
  let req := neededTuplesPass G nodes budget
  let vals := evalNodesPass G nodes req budget
  lookupNodeVal vals (nodes.length - 1) []

/-! ### Exact soundness of `evalBoundedDegreePad` on bounded-degree graphs -/

/-- Elementary sufficiency budget ensuring `evalBoundedDegreePad G φ budget` suffers zero
truncation on any graph of max degree `≤ D` and sentence of quantifier rank `q`. -/
@[expose] def seeseBudget (D q : ℕ) : ℕ :=
  let rMax := 2 ^ q
  let M := (D + 1) ^ rMax
  let isoMax := M ^ M
  let clsMax := (M + 1) * 2 ^ (q * M + M * M)
  let domMax := q + clsMax + 1
  rMax + isoMax + clsMax + domMax ^ (q + 1) + 2

/-- Whenever `D : ℕ → ℕ` is elementary, `q ↦ seeseBudget (D q) q` is elementary. -/
theorem isElementary_seeseBudget {D : ℕ → ℕ} (hD : IsElementary D) :
    IsElementary (fun q ↦ seeseBudget (D q) q) := by
  have hr : IsElementary (fun q ↦ 2 ^ q) :=
    (PaperLib.Complexity.IsElementaryBounded.const 2).pow .id
  have hM : IsElementary (fun q ↦ (D q + 1) ^ (2 ^ q)) := (hD.add (.const 1)).pow hr
  have hiso : IsElementary (fun q ↦ ((D q + 1) ^ (2 ^ q)) ^ ((D q + 1) ^ (2 ^ q))) := hM.self_pow
  have hcls : IsElementary (fun q ↦ ((D q + 1) ^ (2 ^ q) + 1) *
      2 ^ (q * (D q + 1) ^ (2 ^ q) + (D q + 1) ^ (2 ^ q) * (D q + 1) ^ (2 ^ q))) :=
    (hM.add (.const 1)).mul ((PaperLib.Complexity.IsElementaryBounded.const 2).pow
      ((PaperLib.Complexity.IsElementaryBounded.id.mul hM).add (hM.mul hM)))
  have hdom : IsElementary (fun q ↦ q + (((D q + 1) ^ (2 ^ q) + 1) *
      2 ^ (q * (D q + 1) ^ (2 ^ q) + (D q + 1) ^ (2 ^ q) * (D q + 1) ^ (2 ^ q))) + 1) :=
    (PaperLib.Complexity.IsElementaryBounded.id.add hcls).add (.const 1)
  exact ((((hr.add hiso).add hcls).add
    (hdom.pow (PaperLib.Complexity.IsElementaryBounded.id.add (.const 1)))).add (.const 2))

private lemma mixed_radix_code {s : ℕ} (hs : 1 ≤ s) (σ : Fin s → Fin s) :
    ∃ code < s ^ s, ∀ a : Fin s, decodeDigit code s a.val = (σ a).val := by
  have haux : ∀ m (hm : m ≤ s), ∃ c < s ^ m,
      ∀ (a : ℕ) (ha : a < m), (c / s ^ a) % s = (σ ⟨a, by omega⟩).val := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨0, by simp, fun _ ha ↦ by omega⟩
    | succ m ih =>
      intro hm
      obtain ⟨c, hc, hdig⟩ := ih (by omega)
      let d := (σ ⟨m, hm⟩).val
      have hd : d < s := (σ ⟨m, hm⟩).isLt
      have hsm_pos : 0 < s ^ m := Nat.pow_pos hs
      refine ⟨c + d * s ^ m, ?_, fun a ha ↦ ?_⟩
      · rw [pow_succ]
        have : d + 1 ≤ s := hd
        calc c + d * s ^ m < s ^ m + d * s ^ m := Nat.add_lt_add_right hc _
          _ = s ^ m * (d + 1) := by ring
          _ ≤ s ^ m * s := Nat.mul_le_mul_left _ this
      · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
        · have hpow : s ^ m = s ^ a * (s * s ^ (m - a - 1)) := by
            rw [show s * s ^ (m - a - 1) =
              s ^ (m - a - 1) * s from mul_comm _ _, ← pow_succ, ← pow_add]; congr 1; omega
          have heq_div : (c + d * s ^ m) / s ^ a =
              c / s ^ a + s * (d * s ^ (m - a - 1)) := by
            rw [hpow, show d * (s ^ a * (s * s ^ (m - a - 1))) =
              s ^ a * (s * (d * s ^ (m - a - 1))) by ring,
              Nat.add_mul_div_left _ _ (Nat.pow_pos hs)]
          rw [heq_div, Nat.add_mul_mod_self_left]; exact hdig a hlt
        · rw [Nat.add_mul_div_right _ _ hsm_pos, Nat.div_eq_of_lt hc, zero_add]
          exact Nat.mod_eq_of_lt hd
  obtain ⟨c, hc, hdig⟩ := haux s le_rfl
  exact ⟨c, hc, fun a ↦ by rw [decodeDigit_eq]; exact hdig a.val a.isLt⟩

private lemma mem_nonterminalReachSet_sdiff {G : Graph} {k : ℕ}
    {T : Fin k → {u // u ∈ G.vertices}} {r : ℕ} {v x : {u // u ∈ G.vertices}}
    (hv : v ∈ nonterminalSet T) :
    x ∈ nonterminalReachSet G.induced T r v \ terminalSet T ↔
      ∃ w : G.induced.Walk v x, w.length ≤ r ∧ ∀ z ∈ w.support, z ∈ nonterminalSet T := by
  constructor
  · rintro ⟨⟨w, hwl, hwi⟩, hxnt⟩
    exact ⟨w, hwl, (isNonterminalInternalWalk_iff_forall_support hv hxnt w).mp hwi⟩
  · rintro ⟨w, hwl, hws⟩
    have hxnt : x ∈ nonterminalSet T := hws x w.end_mem_support
    exact ⟨⟨w, hwl, (isNonterminalInternalWalk_iff_forall_support hv hxnt w).mpr hws⟩, hxnt⟩

private lemma split_walk_last {V : Type*} {H : _root_.SimpleGraph V} {P : V → Prop}
    {a b : V} (p : H.Walk a b) : ∀ (m : ℕ), p.length = m + 1 → (∀ z ∈ p.support, P z) →
      ∃ (y : V) (p' : H.Walk a y), p'.length = m ∧ (∀ z ∈ p'.support, P z) ∧ H.Adj y b := by
  induction p with
  | nil => intro m hm; simp at hm
  | @cons a c b ha rest ihr =>
    intro m hm hnt
    cases m with
    | zero =>
      have hcb : c = b := by cases rest with | nil => rfl | cons _ _ => simp at hm
      subst hcb
      exact ⟨a, .nil, rfl, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hnt a (by simp), ha⟩
    | succ m =>
      obtain ⟨y, p', hl', hnt', hyb⟩ := ihr m (by simpa using hm)
        fun z hz ↦ hnt z (List.mem_cons_of_mem _ hz)
      exact ⟨y, .cons ha p', by simp [hl'], fun z hz ↦
        (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hnt a (by simp)) (hnt' z), hyb⟩

private lemma nontermReachList_spec (G : Graph) {tup : List ℕ}
    (htup : ∀ t ∈ tup, t ∈ G.vertices) (rad : ℕ) {v : {u // u ∈ G.vertices}}
    (hv_nt : v.val ∉ tup) :
    let T : Fin tup.length → {u // u ∈ G.vertices} :=
      fun i ↦ ⟨tup[i.val], htup _ (List.getElem_mem i.isLt)⟩
    let rl := nontermReachList G tup rad v.val
    rl.Nodup ∧ rl <+ G.distinctVertices ∧ (∀ u ∈ rl, u ∉ tup) ∧ v.val ∈ rl ∧
    (∀ x : {u // u ∈ G.vertices},
      x.val ∈ rl ↔ x ∈ nonterminalReachSet G.induced T rad v ∧ x ∉ terminalSet T) := by
  intro T rl
  let N := G.distinctVertices.filter fun u ↦ !tup.elem u
  have hmemN (x : {u // u ∈ G.vertices}) : x.val ∈ N ↔ x ∈ nonterminalSet T := by
    simp only [N, List.mem_filter, Graph.mem_distinctVertices.mpr x.2, true_and,
      Bool.not_eq_true', List.elem_eq_mem, decide_eq_false_iff_not, mem_nonterminalSet_iff,
      mem_terminalSet_iff, T, Subtype.ext_iff]
    exact ⟨fun hn ⟨i, hi⟩ ↦ hn (hi ▸ List.getElem_mem i.isLt),
      fun hn hm ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem hm; hn ⟨⟨i, hi⟩, heq⟩⟩
  have hvT : v ∈ nonterminalSet T := (hmemN v).mp (List.mem_filter.mpr
    ⟨Graph.mem_distinctVertices.mpr v.2, by simp [hv_nt]⟩)
  let step (ball : List ℕ) : List ℕ :=
    N.filter fun w ↦ ball.elem w || ball.any fun u ↦ G.adjBool u w
  have hiter : ∀ m : ℕ,
      let bm := step^[m] (N.filter fun u ↦ u == v.val)
      bm <+ N ∧ ∀ x : {u // u ∈ G.vertices}, x.val ∈ bm ↔
        ∃ w : G.induced.Walk v x, w.length ≤ m ∧ ∀ z ∈ w.support, z ∈ nonterminalSet T := by
    intro m; induction m with
    | zero =>
      refine ⟨List.filter_sublist, fun x ↦ ?_⟩
      simp only [Function.iterate_zero, id_eq, List.mem_filter, beq_iff_eq, hmemN x]
      refine ⟨fun ⟨hxnt, hxv⟩ ↦ ?_, fun ⟨w, hw0, hwnt⟩ ↦ ?_⟩
      · have hxeq : x = v := Subtype.ext hxv; subst hxeq
        exact ⟨.nil, le_rfl, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hxnt⟩
      · have hxeq : v = x := by cases w with | nil => rfl | cons _ _ => simp at hw0
        subst hxeq; exact ⟨hwnt v (by simp), rfl⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hsub, hiff⟩ := ih
      set bm := step^[m] (N.filter fun u ↦ u == v.val)
      refine ⟨List.filter_sublist, fun x ↦ ?_⟩
      simp only [step, List.mem_filter, hmemN x, Bool.or_eq_true, List.elem_eq_mem,
        decide_eq_true_eq, List.any_eq_true]
      constructor
      · rintro ⟨hxnt, hxb | ⟨u, hub, hadj⟩⟩
        · obtain ⟨w, hwl, hwnt⟩ := (hiff x).mp hxb
          exact ⟨w, by omega, hwnt⟩
        · have huV : u ∈ G.vertices :=
            Graph.mem_distinctVertices.mp (List.filter_sublist.subset (hsub.subset hub))
          have hadj' : G.induced.Adj ⟨u, huV⟩ x := (G.adjBool_eq_true_iff u x.val).mp hadj
          obtain ⟨w, hwl, hwnt⟩ := (hiff ⟨u, huV⟩).mp hub
          refine ⟨w.concat hadj', by simp; omega, fun z hz ↦ ?_⟩
          rw [_root_.SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hz
          exact hz.elim (hwnt z) fun h ↦ h ▸ hxnt
      · rintro ⟨w, hwl, hwnt⟩
        refine ⟨hwnt x w.end_mem_support, ?_⟩
        rcases le_iff_lt_or_eq.mp hwl with hlt | heq
        · exact Or.inl ((hiff x).mpr ⟨w, by omega, hwnt⟩)
        · obtain ⟨y, w', hl', hnt', hyx⟩ := split_walk_last w m heq hwnt
          exact Or.inr ⟨y.val, (hiff y).mpr ⟨w', hl'.le, hnt'⟩,
            (G.adjBool_eq_true_iff y.val x.val).mpr hyx⟩
  obtain ⟨hsub, hiff⟩ := hiter rad
  have hsubV : rl <+ G.distinctVertices := hsub.trans List.filter_sublist
  have hv_in : v.val ∈ rl := (hiff v).mpr
    ⟨.nil, Nat.zero_le _, fun z hz ↦ (List.mem_singleton.mp hz) ▸ hvT⟩
  exact ⟨hsubV.nodup G.nodup_distinctVertices, hsubV,
    fun u hu ↦ by
      have := (List.mem_filter.mp (hsub.subset hu)).2
      simpa [List.elem_eq_mem] using this,
    hv_in, fun x ↦ (hiff x).trans (mem_nonterminalReachSet_sdiff hvT).symm⟩

private lemma nonterminalReach_card_le {G : Graph} {D : ℕ}
    (hdeg : ∀ x : {u // u ∈ G.vertices}, G.induced.degree x ≤ D)
    {k : ℕ} (T : Fin k → {u // u ∈ G.vertices}) {v : {u // u ∈ G.vertices}}
    (hv : v ∈ nonterminalSet T) :
    ∀ r : ℕ,
      (Set.toFinite (nonterminalReachSet G.induced T r v \ terminalSet T)).toFinset.card ≤
        (D + 1) ^ r := by
  classical
  intro r; induction r with
  | zero =>
    have hsub :
        (Set.toFinite (nonterminalReachSet G.induced T 0 v \ terminalSet T)).toFinset ⊆ {v} := by
      intro x hx
      rw [Set.Finite.mem_toFinset, mem_nonterminalReachSet_sdiff hv] at hx
      obtain ⟨w, hw0, _⟩ := hx
      have : v = x := by cases w with | nil => rfl | cons _ _ => simp at hw0
      simp [this]
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ r ih =>
    set Br := (Set.toFinite (nonterminalReachSet G.induced T r v \ terminalSet T)).toFinset
    set Br1 := (Set.toFinite (nonterminalReachSet G.induced T (r + 1) v \ terminalSet T)).toFinset
    have hsub : Br1 ⊆ Br.biUnion fun y ↦ insert y (G.induced.neighborFinset y) := by
      intro x hx
      rw [Set.Finite.mem_toFinset, mem_nonterminalReachSet_sdiff hv] at hx
      obtain ⟨w, hwl, hwnt⟩ := hx
      rcases le_iff_lt_or_eq.mp hwl with hlt | heq
      · refine Finset.mem_biUnion.mpr ⟨x, ?_, Finset.mem_insert_self x _⟩
        rw [Set.Finite.mem_toFinset, mem_nonterminalReachSet_sdiff hv]
        exact ⟨w, by omega, hwnt⟩
      · obtain ⟨y, w', hl', hnt', hyx⟩ := split_walk_last w r heq hwnt
        refine Finset.mem_biUnion.mpr ⟨y, ?_,
          Finset.mem_insert_of_mem ((G.induced.mem_neighborFinset y x).mpr hyx)⟩
        rw [Set.Finite.mem_toFinset, mem_nonterminalReachSet_sdiff hv]
        exact ⟨w', hl'.le, hnt'⟩
    calc Br1.card ≤ (Br.biUnion fun y ↦ insert y (G.induced.neighborFinset y)).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Br, (insert y (G.induced.neighborFinset y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Br, (D + 1) := Finset.sum_le_sum fun y _ ↦
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (hdeg y) 1)
      _ = Br.card * (D + 1) := by simp
      _ ≤ (D + 1) ^ r * (D + 1) := Nat.mul_le_mul_right _ ih
      _ = (D + 1) ^ (r + 1) := (pow_succ _ _).symm

private lemma areSimilarCapBool_eq_true_iff {G : Graph} {D : ℕ}
    (hdeg : ∀ x : {u // u ∈ G.vertices}, G.induced.degree x ≤ D)
    {tup : List ℕ} (htup : ∀ t ∈ tup, t ∈ G.vertices) {rad budget : ℕ}
    (hrad : rad ≤ budget) (hiso_bud : ((D + 1) ^ rad) ^ ((D + 1) ^ rad) ≤ budget)
    {v₁ v₂ : {u // u ∈ G.vertices}} (hv₁ : v₁.val ∉ tup) (hv₂ : v₂.val ∉ tup) :
    let T : Fin tup.length → {u // u ∈ G.vertices} :=
      fun i ↦ ⟨tup[i.val], htup _ (List.getElem_mem i.isLt)⟩
    areSimilarCapBool G tup rad budget v₁.val v₂.val = true ↔
      IsRSimilar G.induced T G.induced T rad v₁ v₂ := by
  intro T
  obtain ⟨hnd1, hsub1, hnt1, hvin1, hiff1⟩ := nontermReachList_spec G htup rad hv₁
  obtain ⟨hnd2, hsub2, hnt2, hvin2, hiff2⟩ := nontermReachList_spec G htup rad hv₂
  set r₁ := nontermReachList G tup rad v₁.val
  set r₂ := nontermReachList G tup rad v₂.val
  have hmin : min budget rad = rad := min_eq_right hrad
  have hT_iff (x : {u // u ∈ G.vertices}) : x ∈ terminalSet T ↔ x.val ∈ tup := by
    simp only [mem_terminalSet_iff, T, Subtype.ext_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem i.isLt,
      fun hm ↦ let ⟨i, hi, heq⟩ := List.getElem_of_mem hm; ⟨⟨i, hi⟩, heq⟩⟩
  have hr1V {a : ℕ} (ha : a < r₁.length) : r₁[a] ∈ G.vertices :=
    Graph.mem_distinctVertices.mp (hsub1.subset (List.getElem_mem ha))
  have hr2V {a : ℕ} (ha : a < r₂.length) : r₂[a] ∈ G.vertices :=
    Graph.mem_distinctVertices.mp (hsub2.subset (List.getElem_mem ha))
  have hs_pos : 1 ≤ r₁.length := List.length_pos_of_mem hvin1
  have hs_le : r₁.length ≤ (D + 1) ^ rad := by
    classical
    rw [← List.toFinset_card_of_nodup hnd1]
    refine (Finset.card_le_card_of_injOn
      (fun u ↦ if hu : u ∈ G.vertices then ⟨u, hu⟩ else v₁)
      (fun u hu ↦ by
        have hm := List.mem_toFinset.mp hu
        have huV := Graph.mem_distinctVertices.mp (hsub1.subset hm)
        simp only [huV, ↓reduceDIte, Finset.mem_coe, Set.Finite.mem_toFinset]
        exact (hiff1 ⟨u, huV⟩).mp hm)
      (fun u₁ h1 u₂ h2 heq ↦ by
        have g1 := Graph.mem_distinctVertices.mp (hsub1.subset (List.mem_toFinset.mp h1))
        have g2 := Graph.mem_distinctVertices.mp (hsub1.subset (List.mem_toFinset.mp h2))
        simpa [g1, g2] using heq)).trans
      (nonterminalReach_card_le hdeg T (fun h ↦ hv₁ ((hT_iff v₁).mp h)) rad)
  unfold areSimilarCapBool
  simp only [hmin, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨code, _, hok⟩
    unfold isSimilarCodeBool at hok
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      bne_iff_ne] at hok
    obtain ⟨⟨⟨⟨hlen, hctr⟩, hinj⟩, htadj⟩, hradj⟩ := hok
    let s := r₁.length
    have hs_def : s = r₁.length := rfl
    let σ (a : Fin s) : Fin s :=
      ⟨decodeDigit code s a.val, by rw [decodeDigit_eq]; exact Nat.mod_lt _ hs_pos⟩
    have hσ_inj : Function.Injective σ := fun a b heq ↦ Fin.ext <|
      (hinj a.val a.isLt b.val b.isLt).resolve_right (not_not.mpr (congrArg Fin.val heq))
    have hσ_bij : Function.Bijective σ := (Fintype.bijective_iff_injective_and_card σ).mpr
      ⟨hσ_inj, rfl⟩
    let eσ := Equiv.ofBijective σ hσ_bij
    classical
    have hj_lt (idx : Fin s) : (eσ idx).val < r₂.length := by
      rw [← hlen]; exact (eσ idx).isLt
    let toF (a : nonterminalBallSet G.induced T rad v₁) :
        nonterminalBallSet G.induced T rad v₂ :=
      if haT : a.1.val ∈ tup then ⟨a.1, Or.inl ((hT_iff a.1).mpr haT)⟩
      else
        have har : a.1.val ∈ r₁ := (hiff1 a.1).mpr
          ⟨a.2.resolve_left fun h ↦ haT ((hT_iff a.1).mp h), fun h ↦ haT ((hT_iff a.1).mp h)⟩
        let idx : Fin s := ⟨r₁.idxOf a.1.val, List.idxOf_lt_length_of_mem har⟩
        have hj2 : (eσ idx).val < r₂.length := hj_lt idx
        ⟨⟨r₂[(eσ idx).val], hr2V hj2⟩,
          Or.inr ((hiff2 ⟨r₂[(eσ idx).val], hr2V hj2⟩).mp (List.getElem_mem hj2)).1⟩
    let invF (b : nonterminalBallSet G.induced T rad v₂) :
        nonterminalBallSet G.induced T rad v₁ :=
      if hbT : b.1.val ∈ tup then ⟨b.1, Or.inl ((hT_iff b.1).mpr hbT)⟩
      else
        have hbr : b.1.val ∈ r₂ := (hiff2 b.1).mpr
          ⟨b.2.resolve_left fun h ↦ hbT ((hT_iff b.1).mp h), fun h ↦ hbT ((hT_iff b.1).mp h)⟩
        have hb_s : r₂.idxOf b.1.val < s := by
          change r₂.idxOf b.1.val < r₁.length; rw [hlen]; exact List.idxOf_lt_length_of_mem hbr
        let idx2 : Fin s := ⟨r₂.idxOf b.1.val, hb_s⟩
        have hi1 : (eσ.symm idx2).val < r₁.length := (eσ.symm idx2).isLt
        ⟨⟨r₁[(eσ.symm idx2).val], hr1V hi1⟩,
          Or.inr ((hiff1 ⟨r₁[(eσ.symm idx2).val], hr1V hi1⟩).mp (List.getElem_mem hi1)).1⟩
    have hleft (a) : invF (toF a) = a := by
      apply Subtype.ext; apply Subtype.ext
      by_cases haT : a.1.val ∈ tup
      · simp [toF, invF, haT]
      · have har : a.1.val ∈ r₁ := (hiff1 a.1).mpr
          ⟨a.2.resolve_left fun h ↦ haT ((hT_iff a.1).mp h), fun h ↦ haT ((hT_iff a.1).mp h)⟩
        let idx : Fin s := ⟨r₁.idxOf a.1.val, List.idxOf_lt_length_of_mem har⟩
        have hj2 : (eσ idx).val < r₂.length := hj_lt idx
        have hjnt : r₂[(eσ idx).val] ∉ tup := hnt2 _ (List.getElem_mem hj2)
        have h1 : (toF a).1.val = r₂[(eσ idx).val] := by
          dsimp only [toF]; split_ifs; rfl
        have h1nt : (toF a).1.val ∉ tup := h1.symm ▸ hjnt
        have hidx2 : r₂.idxOf (toF a).1.val = (eσ idx).val := by
          rw [h1]; exact hnd2.idxOf_getElem (eσ idx).val hj2
        have hp : r₂.idxOf (toF a).1.val < s := by
          change _ < r₁.length; rw [hlen, hidx2]; exact hj2
        have h2eq : (invF (toF a)).1.val = r₁[(eσ.symm ⟨r₂.idxOf (toF a).1.val, hp⟩).val] := by
          dsimp only [invF]; rw [dite_eq_right h1nt]
        have hfe : (⟨r₂.idxOf (toF a).1.val, hp⟩ : Fin s) = eσ idx := Fin.ext hidx2
        have hv : (eσ.symm ⟨r₂.idxOf (toF a).1.val, hp⟩).val = idx.val := by
          rw [hfe, eσ.symm_apply_apply]
        rw [h2eq]; simp only [hv]; exact List.getElem_idxOf idx.isLt
    have hright (b) : toF (invF b) = b := by
      apply Subtype.ext; apply Subtype.ext
      by_cases hbT : b.1.val ∈ tup
      · simp [toF, invF, hbT]
      · have hbr : b.1.val ∈ r₂ := (hiff2 b.1).mpr
          ⟨b.2.resolve_left fun h ↦ hbT ((hT_iff b.1).mp h), fun h ↦ hbT ((hT_iff b.1).mp h)⟩
        have hb2 := List.idxOf_lt_length_of_mem hbr
        let idx2 : Fin s := ⟨r₂.idxOf b.1.val, by change _ < r₁.length; rwa [hlen]⟩
        have hint : r₁[(eσ.symm idx2).val] ∉ tup := hnt1 _ (List.getElem_mem (eσ.symm idx2).isLt)
        have h1 : (invF b).1.val = r₁[(eσ.symm idx2).val] := by
          dsimp only [invF]; split_ifs; rfl
        have h1nt : (invF b).1.val ∉ tup := h1.symm ▸ hint
        have hidx1 : r₁.idxOf (invF b).1.val = (eσ.symm idx2).val := by
          rw [h1]; exact hnd1.idxOf_getElem (eσ.symm idx2).val (eσ.symm idx2).isLt
        have hp : r₁.idxOf (invF b).1.val < s := by
          rw [hidx1]; exact (eσ.symm idx2).isLt
        have h2eq : (toF (invF b)).1.val =
          r₂[(eσ ⟨r₁.idxOf (invF b).1.val, hp⟩).val]'(hj_lt _) := by
          dsimp only [toF]; split_ifs; rfl
        have hfe : (⟨r₁.idxOf (invF b).1.val, hp⟩ : Fin s) = eσ.symm idx2 := Fin.ext hidx1
        rw [h2eq]; simp only [hfe, eσ.apply_symm_apply]; exact List.getElem_idxOf hb2
    refine ⟨{ toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright
              map_rel_iff' := fun {a b} ↦ ?_ },
      fun i ↦ Subtype.ext <| Subtype.ext <| by
        have hiT : (nonterminalBallTerminals G.induced T rad v₁ i).1.val ∈ tup := by
          rw [nonterminalBallTerminals_val]; exact List.getElem_mem i.isLt
        have h1 : (toF (nonterminalBallTerminals G.induced T rad v₁ i)).1.val =
            (nonterminalBallTerminals G.induced T rad v₁ i).1.val := by
          dsimp only [toF]; split_ifs; rfl
        exact h1.trans (by rw [nonterminalBallTerminals_val, nonterminalBallTerminals_val]),
      Subtype.ext <| Subtype.ext <| by
        have hc1 : (nonterminalBallCenter G.induced T rad v₁).1.val = v₁.val := by
          rw [nonterminalBallCenter_val]
        have hnt1' : (nonterminalBallCenter G.induced T rad v₁).1.val ∉ tup := hc1.symm ▸ hv₁
        have hlt1 : r₁.idxOf (nonterminalBallCenter G.induced T rad v₁).1.val < s := by
          rw [hc1]; exact List.idxOf_lt_length_of_mem hvin1
        have h1 : (toF (nonterminalBallCenter G.induced T rad v₁)).1.val =
            r₂[(eσ ⟨r₁.idxOf (nonterminalBallCenter G.induced T rad v₁).1.val,
              hlt1⟩).val]'(hj_lt _) := by
          dsimp only [toF]; split_ifs; rfl
        have hj : (eσ ⟨r₁.idxOf (nonterminalBallCenter G.induced T rad v₁).1.val, hlt1⟩).val =
            r₂.idxOf v₂.val := by simp only [hc1]; exact hctr
        have hc2 : (nonterminalBallCenter G.induced T rad v₂).1.val = v₂.val := by
          rw [nonterminalBallCenter_val]
        refine h1.trans ((?_ : _ = v₂.val).trans hc2.symm)
        simp only [hj]; exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hvin2)⟩
    change G.toSimpleGraph.Adj (toF a).1.val (toF b).1.val ↔ G.toSimpleGraph.Adj a.1.val b.1.val
    have htoF_pos {z : nonterminalBallSet G.induced T rad v₁} (hz : z.1.val ∈ tup) :
        (toF z).1.val = z.1.val := by
      dsimp only [toF]; split_ifs; rfl
    have htoF_neg {z : nonterminalBallSet G.induced T rad v₁} (hz : z.1.val ∉ tup)
        (hi : r₁.idxOf z.1.val < s) :
        (toF z).1.val = r₂[decodeDigit code s (r₁.idxOf z.1.val)]'(hj_lt ⟨_, hi⟩) := by
      dsimp only [toF]; split_ifs; rfl
    by_cases haT : a.1.val ∈ tup <;> by_cases hbT : b.1.val ∈ tup
    · rw [htoF_pos haT, htoF_pos hbT]
    · have hbnt : b.1 ∉ terminalSet T := fun h ↦ hbT ((hT_iff b.1).mp h)
      have hbr := (hiff1 b.1).mpr ⟨b.2.resolve_left hbnt, hbnt⟩
      have hi := List.idxOf_lt_length_of_mem hbr
      have hj : decodeDigit code s (r₁.idxOf b.1.val) < r₂.length := hj_lt ⟨_, hi⟩
      have h := Bool.eq_iff_iff.mp (htadj a.1.val haT (r₁.idxOf b.1.val) hi)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        List.getElem_idxOf hi, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff] at h
      rw [htoF_pos haT, htoF_neg hbT hi]; exact h.symm
    · have hant : a.1 ∉ terminalSet T := fun h ↦ haT ((hT_iff a.1).mp h)
      have har := (hiff1 a.1).mpr ⟨a.2.resolve_left hant, hant⟩
      have hi := List.idxOf_lt_length_of_mem har
      have hj : decodeDigit code s (r₁.idxOf a.1.val) < r₂.length := hj_lt ⟨_, hi⟩
      have h := Bool.eq_iff_iff.mp (htadj b.1.val hbT (r₁.idxOf a.1.val) hi)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
        List.getElem_idxOf hi, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff] at h
      rw [htoF_neg haT hi, htoF_pos hbT]
      exact ⟨fun ha ↦ (h.mpr ha.symm).symm, fun ha ↦ (h.mp ha.symm).symm⟩
    · have hant : a.1 ∉ terminalSet T := fun h ↦ haT ((hT_iff a.1).mp h)
      have hbnt : b.1 ∉ terminalSet T := fun h ↦ hbT ((hT_iff b.1).mp h)
      have har := (hiff1 a.1).mpr ⟨a.2.resolve_left hant, hant⟩
      have hbr := (hiff1 b.1).mpr ⟨b.2.resolve_left hbnt, hbnt⟩
      have hia := List.idxOf_lt_length_of_mem har
      have hib := List.idxOf_lt_length_of_mem hbr
      have hja : decodeDigit code s (r₁.idxOf a.1.val) < r₂.length := hj_lt ⟨_, hia⟩
      have hjb : decodeDigit code s (r₁.idxOf b.1.val) < r₂.length := hj_lt ⟨_, hib⟩
      have h := Bool.eq_iff_iff.mp (hradj (r₁.idxOf a.1.val) hia (r₁.idxOf b.1.val) hib)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hia, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hja, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some,
        List.getElem_idxOf hia, List.getElem_idxOf hib,
        Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff] at h
      rw [htoF_neg haT hia, htoF_neg hbT hib]; exact h.symm
  · rintro ⟨iso, hisoT, hisov⟩
    have hmap_r1 (a : Fin r₁.length) :
        (iso ⟨⟨r₁[a.val], hr1V a.isLt⟩,
          Or.inr ((hiff1 _).mp (List.getElem_mem a.isLt)).1⟩).1.val ∈ r₂ := by
      set y := iso ⟨⟨r₁[a.val], hr1V a.isLt⟩, Or.inr ((hiff1 _).mp (List.getElem_mem a.isLt)).1⟩
      have hy_nt : y.1 ∉ terminalSet T := fun ⟨i, hi⟩ ↦ by
        have heq : iso (nonterminalBallTerminals G.induced T rad v₁ i) = y :=
          (hisoT i).trans (Subtype.ext (by rw [nonterminalBallTerminals_val]; exact hi))
        have hval : tup[i.val] = r₁[a.val] := by
          have := congrArg (fun z ↦ z.1.val) (iso.injective heq)
          simpa only [nonterminalBallTerminals_val] using this
        exact hnt1 r₁[a.val] (List.getElem_mem a.isLt) (hval ▸ List.getElem_mem i.isLt)
      exact (hiff2 y.1).mpr ⟨y.2.resolve_left hy_nt, hy_nt⟩
    have hmap_r2 (b : Fin r₂.length) :
        (iso.symm ⟨⟨r₂[b.val], hr2V b.isLt⟩,
          Or.inr ((hiff2 _).mp (List.getElem_mem b.isLt)).1⟩).1.val ∈ r₁ := by
      set x := iso.symm ⟨⟨r₂[b.val], hr2V b.isLt⟩,
        Or.inr ((hiff2 _).mp (List.getElem_mem b.isLt)).1⟩
      have hx_nt : x.1 ∉ terminalSet T := fun ⟨i, hi⟩ ↦ by
        have hx_eq : x = nonterminalBallTerminals G.induced T rad v₁ i :=
          Subtype.ext (by rw [nonterminalBallTerminals_val]; exact hi.symm)
        have heq : iso x = nonterminalBallTerminals G.induced T rad v₂ i :=
          (congrArg iso hx_eq).trans (hisoT i)
        have h2 : iso x = ⟨⟨r₂[b.val], hr2V b.isLt⟩, _⟩ := iso.apply_symm_apply _
        have hval : tup[i.val] = r₂[b.val] := by
          have := congrArg (fun z ↦ z.1.val) (heq.symm.trans h2)
          simpa only [nonterminalBallTerminals_val] using this
        exact hnt2 r₂[b.val] (List.getElem_mem b.isLt) (hval ▸ List.getElem_mem i.isLt)
      exact (hiff1 x.1).mpr ⟨x.2.resolve_left hx_nt, hx_nt⟩
    let toIdx (a : Fin r₁.length) : Fin r₂.length :=
      ⟨r₂.idxOf (iso ⟨⟨r₁[a.val], hr1V a.isLt⟩,
        Or.inr ((hiff1 _).mp (List.getElem_mem a.isLt)).1⟩).1.val,
        List.idxOf_lt_length_of_mem (hmap_r1 a)⟩
    let invIdx (b : Fin r₂.length) : Fin r₁.length :=
      ⟨r₁.idxOf (iso.symm ⟨⟨r₂[b.val], hr2V b.isLt⟩,
        Or.inr ((hiff2 _).mp (List.getElem_mem b.isLt)).1⟩).1.val,
        List.idxOf_lt_length_of_mem (hmap_r2 b)⟩
    let hbij_eq : Fin r₁.length ≃ Fin r₂.length :=
      { toFun := toIdx, invFun := invIdx
        left_inv := fun a ↦ Fin.ext <| by
          have hg2 : r₂[(toIdx a).val] = (iso ⟨⟨r₁[a.val], hr1V a.isLt⟩,
              Or.inr ((hiff1 _).mp (List.getElem_mem a.isLt)).1⟩).1.val :=
            List.getElem_idxOf (toIdx a).isLt
          let x₁ : nonterminalBallSet G.induced T rad v₁ :=
            ⟨⟨r₁[a.val], hr1V a.isLt⟩, Or.inr ((hiff1 _).mp (List.getElem_mem a.isLt)).1⟩
          let y₂ : nonterminalBallSet G.induced T rad v₂ :=
            ⟨⟨r₂[(toIdx a).val], hr2V (toIdx a).isLt⟩,
              Or.inr ((hiff2 _).mp (List.getElem_mem (toIdx a).isLt)).1⟩
          have hyx : iso.symm y₂ = x₁ :=
            (RelIso.symm_apply_eq iso).mpr (Subtype.ext (Subtype.ext hg2))
          change r₁.idxOf (iso.symm y₂).1.val = a.val
          rw [hyx]; exact hnd1.idxOf_getElem a.val a.isLt
        right_inv := fun b ↦ Fin.ext <| by
          have hg1 : r₁[(invIdx b).val] = (iso.symm ⟨⟨r₂[b.val], hr2V b.isLt⟩,
              Or.inr ((hiff2 _).mp (List.getElem_mem b.isLt)).1⟩).1.val :=
            List.getElem_idxOf (invIdx b).isLt
          let y₂ : nonterminalBallSet G.induced T rad v₂ :=
            ⟨⟨r₂[b.val], hr2V b.isLt⟩, Or.inr ((hiff2 _).mp (List.getElem_mem b.isLt)).1⟩
          let x₁ : nonterminalBallSet G.induced T rad v₁ :=
            ⟨⟨r₁[(invIdx b).val], hr1V (invIdx b).isLt⟩,
              Or.inr ((hiff1 _).mp (List.getElem_mem (invIdx b).isLt)).1⟩
          have hxy : iso x₁ = y₂ := by
            rw [show x₁ = iso.symm y₂ from Subtype.ext (Subtype.ext hg1)]
            exact iso.apply_symm_apply y₂
          change r₂.idxOf (iso x₁).1.val = b.val
          rw [hxy]; exact hnd2.idxOf_getElem b.val b.isLt }
    have hlen : r₁.length = r₂.length :=
      Fintype.card_fin r₁.length ▸ Fintype.card_fin r₂.length ▸ Fintype.card_congr hbij_eq
    let σ (a : Fin r₁.length) : Fin r₁.length :=
      ⟨(toIdx a).val, by have := (toIdx a).isLt; omega⟩
    obtain ⟨code, hcode_lt, hcode_dig⟩ := mixed_radix_code hs_pos σ
    have hcode_bud : code < budget := lt_of_lt_of_le hcode_lt <|
      ((Nat.pow_le_pow_left hs_le r₁.length).trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hs_le)).trans hiso_bud
    refine ⟨code, hcode_bud, ?_⟩
    unfold isSimilarCodeBool
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      bne_iff_ne]
    have hdig_lt (a : Fin r₁.length) : decodeDigit code r₁.length a.val < r₂.length := by
      have : decodeDigit code r₁.length a.val = (toIdx a).val := hcode_dig a
      rw [this]; exact (toIdx a).isLt
    have hget_σ (a : Fin r₁.length) :
        r₂[decodeDigit code r₁.length a.val]'(hdig_lt a) =
        (iso ⟨⟨r₁[a.val], hr1V a.isLt⟩,
          Or.inr ((hiff1 _).mp (List.getElem_mem a.isLt)).1⟩).1.val := by
      have hd : decodeDigit code r₁.length a.val = (toIdx a).val := hcode_dig a
      simp only [hd]; exact List.getElem_idxOf (toIdx a).isLt
    refine ⟨⟨⟨⟨hlen, ?_⟩, fun a ha b hb ↦ ?_⟩, fun t ht a ha ↦ ?_⟩, fun a ha b hb ↦ ?_⟩
    · let a0 : Fin r₁.length := ⟨r₁.idxOf v₁.val, List.idxOf_lt_length_of_mem hvin1⟩
      rw [hcode_dig a0]
      let x₀ : nonterminalBallSet G.induced T rad v₁ :=
        ⟨⟨r₁[a0.val], hr1V a0.isLt⟩, Or.inr ((hiff1 _).mp (List.getElem_mem a0.isLt)).1⟩
      have hv_eq : x₀ = nonterminalBallCenter G.induced T rad v₁ := Subtype.ext
        (by rw [nonterminalBallCenter_val]; exact Subtype.ext (List.getElem_idxOf a0.isLt))
      have hix : (iso x₀).1.val = v₂.val := by rw [hv_eq, hisov, nonterminalBallCenter_val]
      change r₂.idxOf (iso x₀).1.val = r₂.idxOf v₂.val; rw [hix]
    · by_cases heq : a = b
      · exact Or.inl heq
      · refine Or.inr fun hdeq ↦ heq ?_
        have hab : (⟨a, ha⟩ : Fin r₁.length) = ⟨b, hb⟩ := hbij_eq.injective
          (Fin.ext ((hcode_dig ⟨a, ha⟩).symm.trans (hdeq.trans (hcode_dig ⟨b, hb⟩))))
        exact congrArg Fin.val hab
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
      apply Bool.eq_iff_iff.mpr
      have hja := hdig_lt ⟨a, ha⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hja, Option.getD_some,
        hget_σ ⟨a, ha⟩, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
      have hadj := @_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso
        (nonterminalBallTerminals G.induced T rad v₁ ⟨i, hi⟩)
        ⟨⟨r₁[a], hr1V ha⟩, Or.inr ((hiff1 _).mp (List.getElem_mem ha)).1⟩
      rw [hisoT ⟨i, hi⟩] at hadj
      change G.toSimpleGraph.Adj (nonterminalBallTerminals G.induced T rad v₂ ⟨i, hi⟩).1.val _ ↔
        G.toSimpleGraph.Adj (nonterminalBallTerminals G.induced T rad v₁ ⟨i, hi⟩).1.val _ at hadj
      simp only [nonterminalBallTerminals_val] at hadj
      exact hadj.symm
    · apply Bool.eq_iff_iff.mpr
      have hja := hdig_lt ⟨a, ha⟩
      have hjb := hdig_lt ⟨b, hb⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hja, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjb, Option.getD_some,
        hget_σ ⟨a, ha⟩, hget_σ ⟨b, hb⟩, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff]
      exact (@_root_.SimpleGraph.Iso.map_adj_iff _ _ _ _ iso
        ⟨⟨r₁[a], hr1V ha⟩, Or.inr ((hiff1 _).mp (List.getElem_mem ha)).1⟩
        ⟨⟨r₁[b], hr1V hb⟩, Or.inr ((hiff1 _).mp (List.getElem_mem hb)).1⟩).symm

/-- Bound on the number of pairwise non-`rad`-similar non-terminals in a graph of maximum degree
at most `D` with `k` terminals: at most `(M + 1) * 2 ^ (k * M + M * M)` where
`M = (D + 1) ^ rad`. -/
private lemma pairwise_not_similar_length_le {G : Graph} {D : ℕ}
    (hdeg : ∀ x : {u // u ∈ G.vertices}, G.induced.degree x ≤ D)
    {tup : List ℕ} (htup : ∀ t ∈ tup, t ∈ G.vertices) (rad : ℕ)
    {reps : List ℕ} (_ : reps.Nodup) (hsub : ∀ u ∈ reps, u ∈ G.vertices ∧ u ∉ tup)
    (hpw : reps.Pairwise fun u w ↦
      let T : Fin tup.length → {x // x ∈ G.vertices} :=
        fun i ↦ ⟨tup[i.val], htup _ (List.getElem_mem i.isLt)⟩
      ∀ (hu : u ∈ G.vertices) (hw : w ∈ G.vertices),
        ¬ IsRSimilar G.induced T G.induced T rad ⟨u, hu⟩ ⟨w, hw⟩) :
    let M := (D + 1) ^ rad
    reps.length ≤ (M + 1) * 2 ^ (tup.length * M + M * M) := by
  classical
  let M := (D + 1) ^ rad
  let k := tup.length
  let T : Fin k → {x // x ∈ G.vertices} := fun i ↦ ⟨tup[i.val], htup _ (List.getElem_mem i.isLt)⟩
  let ord (u : ℕ) : List ℕ := u :: (nontermReachList G tup rad u).erase u
  have hord_spec {u : ℕ} (hu : u ∈ reps) :
      let vu : {x // x ∈ G.vertices} := ⟨u, (hsub u hu).1⟩
      (ord u).Nodup ∧ (ord u).length ≤ M ∧ (ord u)[0]'(by simp [ord]) = u ∧
      (∀ w ∈ ord u, w ∈ G.vertices ∧ w ∉ tup) ∧
      (∀ x : {y // y ∈ G.vertices},
        x.val ∈ ord u ↔ x ∈ nonterminalReachSet G.induced T rad vu ∧ x ∉ terminalSet T) := by
    obtain ⟨huV, hunt⟩ := hsub u hu
    obtain ⟨rnd, rsub, rnt, rvin, riff⟩ := nontermReachList_spec G htup rad (v := ⟨u, huV⟩) hunt
    have hperm : (ord u).Perm (nontermReachList G tup rad u) :=
      (List.perm_cons_erase rvin).symm
    have hlen_le : (nontermReachList G tup rad u).length ≤ M := by
      rw [← List.toFinset_card_of_nodup rnd]
      refine (Finset.card_le_card_of_injOn
        (fun w ↦ if hw : w ∈ G.vertices then ⟨w, hw⟩ else ⟨u, huV⟩)
        (fun w hw ↦ by
          have hm := List.mem_toFinset.mp hw
          have hwV := Graph.mem_distinctVertices.mp (rsub.subset hm)
          simp only [hwV, ↓reduceDIte, Finset.mem_coe, Set.Finite.mem_toFinset]
          exact (riff ⟨w, hwV⟩).mp hm)
        (fun w₁ h1 w₂ h2 heq ↦ by
          have g1 := Graph.mem_distinctVertices.mp (rsub.subset (List.mem_toFinset.mp h1))
          have g2 := Graph.mem_distinctVertices.mp (rsub.subset (List.mem_toFinset.mp h2))
          simpa [g1, g2] using heq)).trans (nonterminalReach_card_le hdeg T (by
            rintro ⟨i, hi⟩
            have htu : tup[i.val] = u := congrArg Subtype.val hi
            exact hunt (htu ▸ List.getElem_mem i.isLt)) rad)
    exact ⟨hperm.nodup_iff.mpr rnd, by rw [hperm.length_eq]; exact hlen_le, rfl,
      fun w hw ↦ ⟨Graph.mem_distinctVertices.mp (rsub.subset (hperm.subset hw)),
        rnt w (hperm.subset hw)⟩,
      fun x ↦ hperm.mem_iff.trans (riff x)⟩
  let Sig := Fin (M + 1) × (Fin k × Fin M → Bool) × (Fin M × Fin M → Bool)
  let sig (x : Fin reps.length) : Sig :=
    let u := reps[x.val]
    let l := ord u
    (⟨min l.length M, by omega⟩,
     fun p ↦ decide (p.2.val < l.length) && G.adjBool tup[p.1.val] (l.getD p.2.val 0),
     fun p ↦ decide (p.1.val < l.length) && decide (p.2.val < l.length) &&
       G.adjBool (l.getD p.1.val 0) (l.getD p.2.val 0))
  have hsig_inj : Function.Injective sig := fun i₁ i₂ heq ↦ by
    by_contra hne
    have hsim_of_eq {a b : Fin reps.length} (hse : sig a = sig b) :
        IsRSimilar G.induced T G.induced T rad
          ⟨reps[a.val], (hsub _ (List.getElem_mem a.isLt)).1⟩
          ⟨reps[b.val], (hsub _ (List.getElem_mem b.isLt)).1⟩ := by
      have sa := hord_spec (List.getElem_mem a.isLt)
      have sb := hord_spec (List.getElem_mem b.isLt)
      set la := ord reps[a.val]; set lb := ord reps[b.val]
      have hlen : la.length = lb.length := by
        have := congrArg (fun z : Sig ↦ z.1.val) hse
        dsimp only [sig] at this
        rwa [min_eq_left sa.2.1, min_eq_left sb.2.1] at this
      have ht_eq := congrArg (fun z : Sig ↦ z.2.1) hse
      have hr_eq := congrArg (fun z : Sig ↦ z.2.2) hse
      have hT_iff (x : {y // y ∈ G.vertices}) : x ∈ terminalSet T ↔ x.val ∈ tup := by
        simp only [mem_terminalSet_iff, T, Subtype.ext_iff]
        exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.getElem_mem i.isLt,
          fun hm ↦ let ⟨i, hi, h⟩ := List.getElem_of_mem hm; ⟨⟨i, hi⟩, h⟩⟩
      let va : {y // y ∈ G.vertices} := ⟨reps[a.val], (hsub _ (List.getElem_mem a.isLt)).1⟩
      let vb : {y // y ∈ G.vertices} := ⟨reps[b.val], (hsub _ (List.getElem_mem b.isLt)).1⟩
      let toF (x : nonterminalBallSet G.induced T rad va) :
          nonterminalBallSet G.induced T rad vb :=
        if hxT : x.1.val ∈ tup then ⟨x.1, Or.inl ((hT_iff x.1).mpr hxT)⟩
        else
          have hxnt : x.1 ∉ terminalSet T := fun h ↦ hxT ((hT_iff x.1).mp h)
          have hxr : x.1.val ∈ la := (sa.2.2.2.2 x.1).mpr ⟨x.2.resolve_left hxnt, hxnt⟩
          have hjb : la.idxOf x.1.val < lb.length := hlen ▸ List.idxOf_lt_length_of_mem hxr
          ⟨⟨lb[la.idxOf x.1.val], (sb.2.2.2.1 _ (List.getElem_mem hjb)).1⟩,
            Or.inr ((sb.2.2.2.2 _).mp (List.getElem_mem hjb)).1⟩
      let invF (y : nonterminalBallSet G.induced T rad vb) :
          nonterminalBallSet G.induced T rad va :=
        if hyT : y.1.val ∈ tup then ⟨y.1, Or.inl ((hT_iff y.1).mpr hyT)⟩
        else
          have hynt : y.1 ∉ terminalSet T := fun h ↦ hyT ((hT_iff y.1).mp h)
          have hyr : y.1.val ∈ lb := (sb.2.2.2.2 y.1).mpr ⟨y.2.resolve_left hynt, hynt⟩
          have hia : lb.idxOf y.1.val < la.length := hlen.symm ▸ List.idxOf_lt_length_of_mem hyr
          ⟨⟨la[lb.idxOf y.1.val], (sa.2.2.2.1 _ (List.getElem_mem hia)).1⟩,
            Or.inr ((sa.2.2.2.2 _).mp (List.getElem_mem hia)).1⟩
      have htoF_pos {z : nonterminalBallSet G.induced T rad va} (hz : z.1.val ∈ tup) :
          (toF z).1.val = z.1.val := by dsimp only [toF]; split_ifs; rfl
      have htoF_neg {z : nonterminalBallSet G.induced T rad va} (hz : z.1.val ∉ tup)
          (hj : la.idxOf z.1.val < lb.length) :
          (toF z).1.val = lb[la.idxOf z.1.val] := by dsimp only [toF]; split_ifs; rfl
      have hinvF_neg {z : nonterminalBallSet G.induced T rad vb} (hz : z.1.val ∉ tup)
          (hi : lb.idxOf z.1.val < la.length) :
          (invF z).1.val = la[lb.idxOf z.1.val] := by
        dsimp only [invF]; split_ifs; rfl
      refine ⟨{ toFun := toF, invFun := invF
                left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| by
                  by_cases hxT : x.1.val ∈ tup
                  · have h1 := htoF_pos (z := x) hxT
                    dsimp only [invF]; split_ifs with h'
                    · exact h1
                    · exact absurd (h1.symm ▸ hxT) h'
                  · have hxnt : x.1 ∉ terminalSet T := fun h ↦ hxT ((hT_iff x.1).mp h)
                    have hxr := (sa.2.2.2.2 x.1).mpr ⟨x.2.resolve_left hxnt, hxnt⟩
                    have hia := List.idxOf_lt_length_of_mem hxr
                    have hjb : la.idxOf x.1.val < lb.length := by rwa [← hlen]
                    have h1 := htoF_neg hxT hjb
                    have h1nt : (toF x).1.val ∉ tup :=
                      h1.symm ▸ (sb.2.2.2.1 lb[la.idxOf x.1.val] (List.getElem_mem hjb)).2
                    have hidx : lb.idxOf (toF x).1.val = la.idxOf x.1.val := by
                      rw [h1]; exact sb.1.idxOf_getElem (la.idxOf x.1.val) hjb
                    rw [hinvF_neg h1nt (by omega)]; simp only [hidx]
                    exact List.getElem_idxOf hia
                right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
                  by_cases hyT : y.1.val ∈ tup
                  · have h1 : (invF y).1.val = y.1.val := by
                      dsimp only [invF]; split_ifs <;> rfl
                    rw [htoF_pos (h1.symm ▸ hyT), h1]
                  · have hynt : y.1 ∉ terminalSet T := fun h ↦ hyT ((hT_iff y.1).mp h)
                    have hyr := (sb.2.2.2.2 y.1).mpr ⟨y.2.resolve_left hynt, hynt⟩
                    have hjb := List.idxOf_lt_length_of_mem hyr
                    have hia : lb.idxOf y.1.val < la.length := by rwa [hlen]
                    have h1 := hinvF_neg hyT hia
                    have h1nt : (invF y).1.val ∉ tup :=
                      h1.symm ▸ (sa.2.2.2.1 la[lb.idxOf y.1.val] (List.getElem_mem hia)).2
                    have hidx : la.idxOf (invF y).1.val = lb.idxOf y.1.val := by
                      rw [h1]; exact sa.1.idxOf_getElem (lb.idxOf y.1.val) hia
                    rw [htoF_neg h1nt (by omega)]; simp only [hidx]
                    exact List.getElem_idxOf hjb
                map_rel_iff' := fun {x y} ↦ ?_ },
        fun i ↦ Subtype.ext <| Subtype.ext <| by
          have hiT : (nonterminalBallTerminals G.induced T rad va i).1.val ∈ tup := by
            rw [nonterminalBallTerminals_val]; exact List.getElem_mem i.isLt
          exact (htoF_pos hiT).trans
            (by rw [nonterminalBallTerminals_val, nonterminalBallTerminals_val]),
        Subtype.ext <| Subtype.ext <| by
          have hca : (nonterminalBallCenter G.induced T rad va).1.val = reps[a.val] := by
            rw [nonterminalBallCenter_val]
          have hnt_a : (nonterminalBallCenter G.induced T rad va).1.val ∉ tup :=
            hca.symm ▸ (hsub _ (List.getElem_mem a.isLt)).2
          have h0a : 0 < la.length := by simp [la, ord]
          have hidx0 : la.idxOf (nonterminalBallCenter G.induced T rad va).1.val = 0 := by
            rw [hca]; conv_lhs => rw [← sa.2.2.1]
            exact sa.1.idxOf_getElem 0 h0a
          have hcb : (nonterminalBallCenter G.induced T rad vb).1.val = reps[b.val] := by
            rw [nonterminalBallCenter_val]
          refine (htoF_neg hnt_a (by omega)).trans ((?_ : _ = reps[b.val]).trans hcb.symm)
          simp only [hidx0]; exact sb.2.2.1⟩
      change G.toSimpleGraph.Adj (toF x).1.val (toF y).1.val ↔ G.toSimpleGraph.Adj x.1.val y.1.val
      by_cases hxT : x.1.val ∈ tup <;> by_cases hyT : y.1.val ∈ tup
      · rw [htoF_pos hxT, htoF_pos hyT]
      · obtain ⟨ti, hti, hteq⟩ := List.getElem_of_mem hxT
        have hynt : y.1 ∉ terminalSet T := fun h ↦ hyT ((hT_iff y.1).mp h)
        have hyr := (sa.2.2.2.2 y.1).mpr ⟨y.2.resolve_left hynt, hynt⟩
        have hiy := List.idxOf_lt_length_of_mem hyr
        have hjy : la.idxOf y.1.val < lb.length := by rwa [← hlen]
        have h := Bool.eq_iff_iff.mp
          (congrFun ht_eq (⟨ti, hti⟩, ⟨la.idxOf y.1.val, lt_of_lt_of_le hiy sa.2.1⟩))
        change (decide (la.idxOf y.1.val < la.length) &&
            G.adjBool tup[ti] (la.getD (la.idxOf y.1.val) 0)) = true ↔
          (decide (la.idxOf y.1.val < lb.length) &&
            G.adjBool tup[ti] (lb.getD (la.idxOf y.1.val) 0)) = true at h
        rw [decide_eq_true hiy, decide_eq_true hjy, Bool.true_and, Bool.true_and,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiy, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some,
          List.getElem_idxOf hiy, hteq, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff] at h
        rw [htoF_pos hxT, htoF_neg hyT hjy]; exact h.symm
      · obtain ⟨ti, hti, hteq⟩ := List.getElem_of_mem hyT
        have hxnt : x.1 ∉ terminalSet T := fun h ↦ hxT ((hT_iff x.1).mp h)
        have hxr := (sa.2.2.2.2 x.1).mpr ⟨x.2.resolve_left hxnt, hxnt⟩
        have hix := List.idxOf_lt_length_of_mem hxr
        have hjx : la.idxOf x.1.val < lb.length := by rwa [← hlen]
        have h := Bool.eq_iff_iff.mp
          (congrFun ht_eq (⟨ti, hti⟩, ⟨la.idxOf x.1.val, lt_of_lt_of_le hix sa.2.1⟩))
        change (decide (la.idxOf x.1.val < la.length) &&
            G.adjBool tup[ti] (la.getD (la.idxOf x.1.val) 0)) = true ↔
          (decide (la.idxOf x.1.val < lb.length) &&
            G.adjBool tup[ti] (lb.getD (la.idxOf x.1.val) 0)) = true at h
        rw [decide_eq_true hix, decide_eq_true hjx, Bool.true_and, Bool.true_and,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx, Option.getD_some,
          List.getElem_idxOf hix, hteq, Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff] at h
        rw [htoF_neg hxT hjx, htoF_pos hyT]
        exact ⟨fun ha ↦ (h.mpr ha.symm).symm, fun ha ↦ (h.mp ha.symm).symm⟩
      · have hxnt : x.1 ∉ terminalSet T := fun h ↦ hxT ((hT_iff x.1).mp h)
        have hynt : y.1 ∉ terminalSet T := fun h ↦ hyT ((hT_iff y.1).mp h)
        have hxr := (sa.2.2.2.2 x.1).mpr ⟨x.2.resolve_left hxnt, hxnt⟩
        have hyr := (sa.2.2.2.2 y.1).mpr ⟨y.2.resolve_left hynt, hynt⟩
        have hix := List.idxOf_lt_length_of_mem hxr
        have hiy := List.idxOf_lt_length_of_mem hyr
        have hjx : la.idxOf x.1.val < lb.length := by rwa [← hlen]
        have hjy : la.idxOf y.1.val < lb.length := by rwa [← hlen]
        have h := Bool.eq_iff_iff.mp (congrFun hr_eq
          (⟨la.idxOf x.1.val, lt_of_lt_of_le hix sa.2.1⟩,
           ⟨la.idxOf y.1.val, lt_of_lt_of_le hiy sa.2.1⟩))
        change (decide (la.idxOf x.1.val < la.length) && decide (la.idxOf y.1.val < la.length) &&
            G.adjBool (la.getD (la.idxOf x.1.val) 0) (la.getD (la.idxOf y.1.val) 0)) = true ↔
          (decide (la.idxOf x.1.val < lb.length) && decide (la.idxOf y.1.val < lb.length) &&
            G.adjBool (lb.getD (la.idxOf x.1.val) 0) (lb.getD (la.idxOf y.1.val) 0)) = true at h
        rw [decide_eq_true hix, decide_eq_true hiy, decide_eq_true hjx, decide_eq_true hjy,
          Bool.true_and, Bool.true_and, Bool.true_and,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hix, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiy, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjx, Option.getD_some,
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some,
          List.getElem_idxOf hix, List.getElem_idxOf hiy,
          Graph.adjBool_eq_true_iff, Graph.adjBool_eq_true_iff] at h
        rw [htoF_neg hxT hjx, htoF_neg hyT hjy]; exact h.symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i₁.val i₂.val i₁.isLt i₂.isLt hlt _ _
        (hsim_of_eq heq)
    · exact List.pairwise_iff_getElem.mp hpw i₂.val i₁.val i₂.isLt i₁.isLt hgt _ _
        (hsim_of_eq heq.symm)
  calc reps.length = Fintype.card (Fin reps.length) := (Fintype.card_fin _).symm
    _ ≤ Fintype.card Sig := Fintype.card_le_of_injective sig hsig_inj
    _ = (M + 1) * 2 ^ (k * M + M * M) := by
      simp [Sig, pow_add]

/-- Auxiliary helper `extendDomainCap_spec` for bounded-degree first-order evaluation. -/
lemma extendDomainCap_spec {G : Graph} {D q : ℕ}
    (hdeg : ∀ x : {u // u ∈ G.vertices}, G.induced.degree x ≤ D)
    {budget : ℕ} (hbud : seeseBudget D q ≤ budget)
    {tup : List ℕ} (htup : ∀ t ∈ tup, t ∈ G.vertices) {qr : ℕ}
    (hqr_pos : 1 ≤ qr) (hkq : tup.length + qr ≤ q) :
    let T : Fin tup.length → {x // x ∈ G.vertices} :=
      fun i ↦ ⟨tup[i.val], htup _ (List.getElem_mem i.isLt)⟩
    let dom := extendDomainCap G tup qr budget
    let M := (D + 1) ^ (2 ^ q)
    let domMax :=
    q + (M + 1) * 2 ^ (q * M + M * M) + 1
    (∀ u ∈ dom, u ∈ G.vertices) ∧
    dom.length ≤ domMax ∧
    (∀ t ∈ tup, t ∈ dom) ∧
    (∀ x : {y // y ∈ G.vertices}, x.val ∉ tup →
      ∃ (u : ℕ) (huV : u ∈ G.vertices), u ∈ dom ∧ u ∉ tup ∧
        IsRSimilar G.induced T G.induced T (2 ^ qr - 1) ⟨u, huV⟩ x) := by
  intro T dom M domMax
  let rad := 2 ^ qr - 1
  have hrad_le_rMax : rad ≤ 2 ^ q :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hMr_le : (D + 1) ^ rad ≤ M := Nat.pow_le_pow_right (by omega) hrad_le_rMax
  have hrad_bud : rad ≤ budget := by dsimp [seeseBudget] at hbud; omega
  have hqr_bud : qr ≤ budget :=
    (show qr ≤ 2 ^ q from (by omega : qr ≤ q).trans Nat.lt_two_pow_self.le).trans
      (by dsimp [seeseBudget] at hbud; omega)
  have h2qr_bud : 2 ^ qr ≤ budget :=
    (Nat.pow_le_pow_right (by omega) (show qr ≤ q by omega)).trans
      (by dsimp [seeseBudget] at hbud; omega)
  have hrad_eq : ((fun x ↦ min budget (x + x))^[min budget qr] (min budget 1)) - 1 = rad := by
    have hiter : ∀ m, (fun x ↦ min budget (x + x))^[m] (min budget 1) = min budget (2 ^ m) := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, pow_succ]
        rw [Nat.min_def, Nat.min_def, Nat.min_def]; split_ifs <;> omega
    rw [hiter, min_eq_right hqr_bud, min_eq_right h2qr_bud]
  have hiso_bud : ((D + 1) ^ rad) ^ ((D + 1) ^ rad) ≤ budget := by
    have hMM : ((D + 1) ^ rad) ^ ((D + 1) ^ rad) ≤ M ^ M :=
      (Nat.pow_le_pow_left hMr_le _).trans (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) hMr_le)
    have : M ^ M ≤ seeseBudget D q := by dsimp [seeseBudget, M]; omega
    exact hMM.trans (this.trans hbud)
  let clsMax := (M + 1) * 2 ^ (q * M + M * M)
  have hcls_mono : ((D + 1) ^ rad + 1) *
      2 ^ (tup.length * (D + 1) ^ rad + (D + 1) ^ rad * (D + 1) ^ rad) ≤ clsMax :=
    Nat.mul_le_mul (by omega) <| Nat.pow_le_pow_right (by omega) <|
      Nat.add_le_add (Nat.mul_le_mul (by omega) hMr_le) (Nat.mul_le_mul hMr_le hMr_le)
  have hcls_lt_bud : clsMax < budget := by dsimp [seeseBudget, clsMax, M] at hbud ⊢; omega
  -- Invariant of the greedy `nontermRepsCap` fold!
  let N := G.distinctVertices.filter fun u ↦ !tup.elem u
  let fstep (reps : List ℕ) (v : ℕ) : List ℕ :=
    if decide (reps.length < budget) &&
       !(reps.any fun u ↦ areSimilarCapBool G tup rad budget u v)
    then reps ++ [v] else reps
  have hfold : ∀ (l : List ℕ), l.Nodup → (∀ v ∈ l, v ∈ N) →
      let reps := l.foldl fstep []
      reps.Nodup ∧ (∀ u ∈ reps, u ∈ G.vertices ∧ u ∉ tup) ∧
      (reps.Pairwise fun u w ↦ ∀ (hu : u ∈ G.vertices) (hw : w ∈ G.vertices),
        ¬ IsRSimilar G.induced T G.induced T rad ⟨u, hu⟩ ⟨w, hw⟩) ∧
      reps.length ≤ clsMax ∧
      (∀ v ∈ l, ∀ hv : v ∈ G.vertices, ∃ (u : ℕ) (hu : u ∈ G.vertices),
        u ∈ reps ∧ IsRSimilar G.induced T G.induced T rad ⟨u, hu⟩ ⟨v, hv⟩) := by
    intro l; induction l using List.reverseRecOn with
    | nil => exact fun _ _ ↦ ⟨List.nodup_nil, by simp, List.Pairwise.nil, Nat.zero_le _, by simp⟩
    | append_singleton ls v ih =>
      intro hnd hl
      have ⟨hnd_ls, hv_not_ls⟩ : ls.Nodup ∧ v ∉ ls := by
        have hp := (List.nodup_append.mp hnd)
        exact ⟨hp.1, fun hm ↦ hp.2.2 v hm v (List.mem_singleton.mpr rfl) rfl⟩
      obtain ⟨rnd, rsub, rpw, rlen, rcov⟩ := ih hnd_ls fun w hw ↦ hl w (List.mem_append_left _ hw)
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set reps := ls.foldl fstep []
      have hvN := hl v (List.mem_append_right _ (List.mem_singleton.mpr rfl))
      have hvV : v ∈ G.vertices := Graph.mem_distinctVertices.mp (List.mem_filter.mp hvN).1
      have hvnt : v ∉ tup := by simpa [List.elem_eq_mem] using (List.mem_filter.mp hvN).2
      have hlt_b : reps.length < budget := lt_of_le_of_lt rlen hcls_lt_bud
      by_cases hany : (reps.any fun u ↦ areSimilarCapBool G tup rad budget u v) = true
      · have hfs : fstep reps v = reps := by
          simp only [fstep, hany, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfs]
        obtain ⟨u, hur, hsimb⟩ := List.any_eq_true.mp hany
        obtain ⟨huV, hunt⟩ := rsub u hur
        have hsim := (areSimilarCapBool_eq_true_iff hdeg htup hrad_bud hiso_bud
          (v₁ := ⟨u, huV⟩) (v₂ := ⟨v, hvV⟩) hunt hvnt).mp hsimb
        refine ⟨rnd, rsub, rpw, rlen, fun w hw hwV ↦ ?_⟩
        rcases List.mem_append.mp hw with hwl | hwr
        · exact rcov w hwl hwV
        · obtain rfl := List.mem_singleton.mp hwr
          exact ⟨u, huV, hur, hsim⟩
      · have hfs : fstep reps v = reps ++ [v] := by
          have hff : (reps.any fun u ↦ areSimilarCapBool G tup rad budget u v) = false :=
            Bool.eq_false_iff.mpr hany
          simp only [fstep, hlt_b, decide_true, hff, Bool.not_false, Bool.and_true, ↓reduceIte]
        rw [hfs]
        have hnot_sim : ∀ u ∈ reps, ∀ (hu : u ∈ G.vertices) (hv : v ∈ G.vertices),
            ¬ IsRSimilar G.induced T G.induced T rad ⟨u, hu⟩ ⟨v, hv⟩ := fun u hur hu hv hs ↦ by
          have hb := (areSimilarCapBool_eq_true_iff hdeg htup hrad_bud hiso_bud
            (v₁ := ⟨u, hu⟩) (v₂ := ⟨v, hv⟩) (rsub u hur).2 hvnt).mpr hs
          exact hany (List.any_eq_true.mpr ⟨u, hur, hb⟩)
        have hvnr : v ∉ reps := fun hvr ↦
          hnot_sim v hvr hvV hvV (IsRSimilar.refl G.induced T rad ⟨v, hvV⟩)
        have hnd' : (reps ++ [v]).Nodup := List.nodup_append.mpr
          ⟨rnd, List.nodup_singleton v,
            fun x hx y hy heq ↦ by have :=
              List.mem_singleton.mp hy; subst this; subst heq; exact hvnr hx⟩
        have hsub' : ∀ u ∈ reps ++ [v], u ∈ G.vertices ∧ u ∉ tup := fun u hu ↦
          (List.mem_append.mp hu).elim (rsub u) fun h ↦ (List.mem_singleton.mp h) ▸ ⟨hvV, hvnt⟩
        have hpw' : (reps ++ [v]).Pairwise fun u w ↦ ∀ (hu : u ∈ G.vertices) (hw : w ∈ G.vertices),
            ¬ IsRSimilar G.induced T G.induced T rad ⟨u, hu⟩ ⟨w, hw⟩ :=
          List.pairwise_append.mpr ⟨rpw, List.pairwise_singleton _ v,
            fun u hu w hw ↦ by have := List.mem_singleton.mp hw; subst this; exact hnot_sim u hu⟩
        have hlen' : (reps ++ [v]).length ≤ clsMax :=
          (pairwise_not_similar_length_le hdeg htup rad hnd' hsub' hpw').trans hcls_mono
        refine ⟨hnd', hsub', hpw', hlen', fun w hw hwV ↦ ?_⟩
        rcases List.mem_append.mp hw with hwl | hwr
        · obtain ⟨u, huV, hur, hs⟩ := rcov w hwl hwV
          exact ⟨u, huV, List.mem_append_left _ hur, hs⟩
        · have hwv := List.mem_singleton.mp hwr; subst hwv
          exact ⟨w, hwV, List.mem_append_right _ (List.mem_singleton.mpr rfl),
            IsRSimilar.refl G.induced T rad ⟨w, hwV⟩⟩
  obtain ⟨rnd, rsub, _, rlen, rcov⟩ := hfold N (G.nodup_distinctVertices.filter _) fun _ h ↦ h
  set reps := nontermRepsCap G tup rad budget
  let raw := G.distinctVertices.filter fun u ↦ tup.elem u || reps.elem u
  have hraw_len : raw.length ≤ domMax := by
    classical
    rw [← List.toFinset_card_of_nodup (G.nodup_distinctVertices.filter _)]
    have hsub_fs : raw.toFinset ⊆ tup.toFinset ∪ reps.toFinset := fun u hu ↦ by
      have hm := List.mem_filter.mp (List.mem_toFinset.mp hu)
      simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hm
      exact Finset.mem_union.mpr (hm.2.imp List.mem_toFinset.mpr List.mem_toFinset.mpr)
    calc raw.toFinset.card ≤ (tup.toFinset ∪ reps.toFinset).card := Finset.card_le_card hsub_fs
      _ ≤ tup.toFinset.card + reps.toFinset.card := Finset.card_union_le _ _
      _ ≤ tup.length + reps.length :=
          Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)
      _ ≤ domMax := by
          have h1 : tup.length ≤ q := by omega
          have h2 : reps.length ≤ clsMax := rlen
          dsimp only [domMax]; omega
  have hdomMax_bud : domMax ≤ budget := by
    have h1 : domMax ≤ domMax ^ (q + 1) := Nat.le_self_pow (by omega) domMax
    have h2 : domMax ^ (q + 1) ≤ seeseBudget D q := by
      change domMax ^ (q + 1) ≤ 2 ^ q + M ^ M + clsMax + domMax ^ (q + 1) + 2; omega
    exact h1.trans (h2.trans hbud)
  have hdom_eq : dom = raw := by
    simp only [dom, extendDomainCap, hrad_eq]
    exact List.take_of_length_le (hraw_len.trans hdomMax_bud)
  rw [hdom_eq]
  refine ⟨fun u hu ↦ Graph.mem_distinctVertices.mp (List.mem_filter.mp hu).1, hraw_len,
    fun t ht ↦ List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr (htup t ht), by simp [ht]⟩,
    fun x hxnt ↦ ?_⟩
  have hxN : x.val ∈ N := List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr x.2, by simp [hxnt]⟩
  obtain ⟨u, huV, hur, hsim⟩ := rcov x.val hxN x.2
  have hur' : u ∈ reps := hur
  exact ⟨u, huV, List.mem_filter.mpr ⟨Graph.mem_distinctVertices.mpr huV, by simp [hur']⟩,
    (rsub u hur).2, hsim⟩

end Papers.arxiv_2210_09899
