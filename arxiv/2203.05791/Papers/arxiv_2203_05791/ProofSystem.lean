module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukihiro Oda, Daisuke Kimura, "A study for
   recovering the cut-elimination property in cyclic proof systems by restricting the arity of
   inductive predicates", arXiv:2203.05791 (v2), https://arxiv.org/abs/2203.05791. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05791.Syntax

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.List.Basic

/-!
# Infinitary and Cyclic Proof Systems `ℬ^ω` and `Cℬ^ω`

This file formalizes the inference rules, derivation trees, paths, traces, global trace condition,
the infinitary proof system `ℬ^ω`, and the cyclic proof system `Cℬ^ω` (companions, pre-proofs,
tree-unfolding, cycle-normal pre-proofs, and cut-free provability).

## Main declarations

- `Papers.«arxiv-2203.05791».RuleApp`, `Papers.«arxiv-2203.05791».RuleInstance`: inference rules
  of `ℬ^ω` and `Cℬ^ω`.
- `Papers.«arxiv-2203.05791».DerivationTree`: prefix-closed derivation trees over `ℕ*`.
- `Papers.«arxiv-2203.05791».InfPath`, `Papers.«arxiv-2203.05791».FinPath`: infinite and finite
  paths in a derivation tree.
- `Papers.«arxiv-2203.05791».TraceStep`, `Papers.«arxiv-2203.05791».IsInfTrace`,
  `Papers.«arxiv-2203.05791».SatisfiesGTC`: traces, progress points, and the global trace
  condition.
- `Papers.«arxiv-2203.05791».CBaseOmPreProof`,
  `Papers.«arxiv-2203.05791».CBaseOmPreProof.treeUnfolding`,
  `Papers.«arxiv-2203.05791».CBaseOmProof`,
  `Papers.«arxiv-2203.05791».CBaseOmPreProof.IsCycleNormal`: cyclic pre-proofs, tree-unfolding,
  cycle-normality, and (cut-free) provability in `Cℬ^ω`.

## Source correspondence

- `proof-system.tex` (`sec:proof-system`, `subsec:inference_rules`,
  `subsec:InfSys`, `subsec:CyclicSys`), `fig_rules.tex`,
  `arXiv:2203.05791v2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_05791

open FirstOrder

/-- Nodes in a derivation tree are finite sequences of natural numbers `ℕ*`. -/
abbrev Node : Type := List ℕ

/-- An inference rule application in `ℬ^ω` / `Cℬ^ω`, carrying the rule's principal parameters
(substitution, equality substitution terms/variables, cut formula, or inductive predicate
parameters) so that traces and switching points refer unambiguously to the rule instance. -/
inductive RuleApp (S : InductiveSignature) (Φ : IndDefSet S) : Type
  | axiomRule
  | weak
  | cut (φ : BaseFormula S ℕ)
  | subst (θ : ℕ → S.toLanguage.Term ℕ)
  | eqLa (x y : ℕ) (t u : S.toLanguage.Term ℕ)
  | eqR (t : S.toLanguage.Term ℕ)
  | indR {n : ℕ} (P : S.IndPred n) (idx : Fin (Φ.prods P).length)
      (args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ)
  | caseRule {n : ℕ} (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
      (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ)

/-- Predicate stating that a rule application is the `(Cut)` rule. -/
def RuleApp.isCut {S : InductiveSignature} {Φ : IndDefSet S} : RuleApp S Φ → Prop
  | .cut _ => True
  | _ => False

@[simp]
theorem RuleApp.isCut_cut {S : InductiveSignature} {Φ : IndDefSet S} (φ : BaseFormula S ℕ) :
    (RuleApp.cut (Φ := Φ) φ).isCut := by
  trivial

@[simp]
theorem RuleApp.isCut_axiomRule {S : InductiveSignature} {Φ : IndDefSet S} :
    ¬(RuleApp.axiomRule (S := S) (Φ := Φ)).isCut := by
  exact not_false

@[simp]
theorem RuleApp.isCut_weak {S : InductiveSignature} {Φ : IndDefSet S} :
    ¬(RuleApp.weak (S := S) (Φ := Φ)).isCut := by
  exact not_false

@[simp]
theorem RuleApp.isCut_subst {S : InductiveSignature} {Φ : IndDefSet S}
    (θ : ℕ → S.toLanguage.Term ℕ) :
    ¬(RuleApp.subst (Φ := Φ) θ).isCut := by
  exact not_false

@[simp]
theorem RuleApp.isCut_eqLa {S : InductiveSignature} {Φ : IndDefSet S}
    (x y : ℕ) (t u : S.toLanguage.Term ℕ) :
    ¬(RuleApp.eqLa (Φ := Φ) x y t u).isCut := by
  exact not_false

@[simp]
theorem RuleApp.isCut_eqR {S : InductiveSignature} {Φ : IndDefSet S}
    (t : S.toLanguage.Term ℕ) :
    ¬(RuleApp.eqR (Φ := Φ) t).isCut := by
  exact not_false

@[simp]
theorem RuleApp.isCut_indR {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} (P : S.IndPred n) (idx : Fin (Φ.prods P).length)
    (args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ) :
    ¬(RuleApp.indR P idx args).isCut := by
  exact not_false

@[simp]
theorem RuleApp.isCut_caseRule {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
    (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ) :
    ¬(RuleApp.caseRule P args fresh).isCut := by
  exact not_false

/-- Node rule label in a derivation tree: either `(Bud)` or an inference rule application. -/
inductive NodeRule (S : InductiveSignature) (Φ : IndDefSet S) : Type
  | bud
  | rule (r : RuleApp S Φ)

/-- Validity of an inference rule instance `prems / concl` for rule `r` in `ℬ^ω` / `Cℬ^ω`. -/
def RuleInstance (S : InductiveSignature) (Φ : IndDefSet S) :
    RuleApp S Φ → List (Sequent (BaseFormula S ℕ)) → Sequent (BaseFormula S ℕ) → Prop
  | .axiomRule, prems, concl =>
      prems = [] ∧ (concl.ant ∩ concl.suc).Nonempty
  | .weak, prems, concl =>
      ∃ prem, prems = [prem] ∧ prem.ant ⊆ concl.ant ∧ prem.suc ⊆ concl.suc
  | .cut φ, prems, concl =>
      ∃ p₁ p₂, prems = [p₁, p₂] ∧
        p₁.ant = concl.ant ∧ p₁.suc = insert φ concl.suc ∧
        p₂.ant = insert φ concl.ant ∧ p₂.suc = concl.suc
  | .subst θ, prems, concl =>
      ∃ prem, prems = [prem] ∧ concl = prem.subst θ
  | .eqLa x y t u, prems, concl =>
      ∃ prem, prems = [prem] ∧ ∃ base : Sequent (BaseFormula S ℕ),
        concl.ant = insert (.eq t u) (BaseFormula.subst (swapSubst x y t u) '' base.ant) ∧
        concl.suc = BaseFormula.subst (swapSubst x y t u) '' base.suc ∧
        prem.ant = insert (.eq t u) (BaseFormula.subst (swapSubst x y u t) '' base.ant) ∧
        prem.suc = BaseFormula.subst (swapSubst x y u t) '' base.suc
  | .eqR t, prems, concl =>
      prems = [] ∧ BaseFormula.eq t t ∈ concl.suc
  | .indR P idx args, prems, concl =>
      let p := (Φ.prods P).get idx
      ∃ Δ' : Set (BaseFormula S ℕ),
        concl.suc = insert (.indPred P (p.instHeadArgs args)) Δ' ∧
        ∃ hlen : prems.length = (p.instAssumptions args).length,
          ∀ (i : Fin prems.length),
            (prems[i]).ant = concl.ant ∧
            (prems[i]).suc = insert ((p.instAssumptions args)[i.1]'(hlen ▸ i.2)) Δ'
  | .caseRule P args fresh, prems, concl =>
      ∃ Γ' : Set (BaseFormula S ℕ),
        concl.ant = insert (.indPred P args) Γ' ∧
        ∃ hlen : prems.length = (Φ.prods P).length,
          ∀ (idx : Fin (Φ.prods P).length),
            let p := (Φ.prods P).get idx
            Function.Injective (fresh idx) ∧
            (∀ k, fresh idx k ∉ concl.freeVars) ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).ant =
              Γ' ∪ {φ | φ ∈ p.caseEqualities args (fresh idx)} ∪
              {φ | φ ∈ p.instOrdAssumptions (Language.Term.var ∘ fresh idx)} ∪
              {φ | φ ∈ p.caseDescendants (fresh idx)} ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).suc = concl.suc

@[simp]
theorem ruleInstance_axiom {S : InductiveSignature} {Φ : IndDefSet S}
    {prems : List (Sequent (BaseFormula S ℕ))} {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ .axiomRule prems concl ↔
      prems = [] ∧ (concl.ant ∩ concl.suc).Nonempty := by
  rfl

@[simp]
theorem ruleInstance_weak {S : InductiveSignature} {Φ : IndDefSet S}
    {prems : List (Sequent (BaseFormula S ℕ))} {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ .weak prems concl ↔
      ∃ prem, prems = [prem] ∧ prem.ant ⊆ concl.ant ∧ prem.suc ⊆ concl.suc := by
  rfl

@[simp]
theorem ruleInstance_cut {S : InductiveSignature} {Φ : IndDefSet S}
    {φ : BaseFormula S ℕ} {prems : List (Sequent (BaseFormula S ℕ))}
    {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ (.cut φ) prems concl ↔
      ∃ p₁ p₂, prems = [p₁, p₂] ∧
        p₁.ant = concl.ant ∧ p₁.suc = insert φ concl.suc ∧
        p₂.ant = insert φ concl.ant ∧ p₂.suc = concl.suc := by
  rfl

@[simp]
theorem ruleInstance_subst {S : InductiveSignature} {Φ : IndDefSet S}
    {θ : ℕ → S.toLanguage.Term ℕ} {prems : List (Sequent (BaseFormula S ℕ))}
    {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ (.subst θ) prems concl ↔
      ∃ prem, prems = [prem] ∧ concl = prem.subst θ := by
  rfl

@[simp]
theorem ruleInstance_eqLa {S : InductiveSignature} {Φ : IndDefSet S}
    {x y : ℕ} {t u : S.toLanguage.Term ℕ} {prems : List (Sequent (BaseFormula S ℕ))}
    {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ (.eqLa x y t u) prems concl ↔
      ∃ prem, prems = [prem] ∧ ∃ base : Sequent (BaseFormula S ℕ),
        concl.ant = insert (.eq t u) (BaseFormula.subst (swapSubst x y t u) '' base.ant) ∧
        concl.suc = BaseFormula.subst (swapSubst x y t u) '' base.suc ∧
        prem.ant = insert (.eq t u) (BaseFormula.subst (swapSubst x y u t) '' base.ant) ∧
        prem.suc = BaseFormula.subst (swapSubst x y u t) '' base.suc := by
  rfl

@[simp]
theorem ruleInstance_eqR {S : InductiveSignature} {Φ : IndDefSet S}
    {t : S.toLanguage.Term ℕ} {prems : List (Sequent (BaseFormula S ℕ))}
    {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ (.eqR t) prems concl ↔
      prems = [] ∧ BaseFormula.eq t t ∈ concl.suc := by
  rfl

@[simp]
theorem ruleInstance_indR {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} {P : S.IndPred n} {idx : Fin (Φ.prods P).length}
    {args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ}
    {prems : List (Sequent (BaseFormula S ℕ))} {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ (.indR P idx args) prems concl ↔
      let p := (Φ.prods P).get idx
      ∃ Δ' : Set (BaseFormula S ℕ),
        concl.suc = insert (.indPred P (p.instHeadArgs args)) Δ' ∧
        ∃ hlen : prems.length = (p.instAssumptions args).length,
          ∀ (i : Fin prems.length),
            (prems[i]).ant = concl.ant ∧
            (prems[i]).suc = insert ((p.instAssumptions args)[i.1]'(hlen ▸ i.2)) Δ' := by
  rfl

@[simp]
theorem ruleInstance_caseRule {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} {P : S.IndPred n} {args : Fin n → S.toLanguage.Term ℕ}
    {fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ}
    {prems : List (Sequent (BaseFormula S ℕ))} {concl : Sequent (BaseFormula S ℕ)} :
    RuleInstance S Φ (.caseRule P args fresh) prems concl ↔
      ∃ Γ' : Set (BaseFormula S ℕ),
        concl.ant = insert (.indPred P args) Γ' ∧
        ∃ hlen : prems.length = (Φ.prods P).length,
          ∀ (idx : Fin (Φ.prods P).length),
            let p := (Φ.prods P).get idx
            Function.Injective (fresh idx) ∧
            (∀ k, fresh idx k ∉ concl.freeVars) ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).ant =
              Γ' ∪ {φ | φ ∈ p.caseEqualities args (fresh idx)} ∪
              {φ | φ ∈ p.instOrdAssumptions (Language.Term.var ∘ fresh idx)} ∪
              {φ | φ ∈ p.caseDescendants (fresh idx)} ∧
            (prems[idx.1]'(hlen.symm ▸ idx.2)).suc = concl.suc := by
  rfl

/-- A derivation tree `𝒟` is a partial function `ℕ* ⇀ Seq × (Rule ∪ {Bud})` with prefix-closed
domain containing the root, downward-closed sibling indices, childless buds, and valid rule
instances at every inner node. -/
@[ext]
structure DerivationTree (S : InductiveSignature) (Φ : IndDefSet S) where
  /-- The underlying partial function assigning `(Seq(𝒟, σ), Rule(𝒟, σ))` to each node `σ`. -/
  tree : Node → Option (Sequent (BaseFormula S ℕ) × NodeRule S Φ)
  /-- The root node `⟨⟩` lies in `dom(𝒟)`. -/
  root_mem : (tree []).isSome
  /-- `dom(𝒟)` is prefix-closed. -/
  prefix_closed : ∀ σ₁ σ₂, (tree (σ₁ ++ σ₂)).isSome → (tree σ₁).isSome
  /-- Sibling indices are downward-closed: `σn ∈ dom(𝒟)` and `m ≤ n` imply `σm ∈ dom(𝒟)`. -/
  child_closed : ∀ σ n m, m ≤ n → (tree (σ ++ [n])).isSome → (tree (σ ++ [m])).isSome
  /-- Buds have no children. -/
  bud_no_child : ∀ σ seq, tree σ = some (seq, .bud) → tree (σ ++ [0]) = none
  /-- Every inner node realizes its inference rule with its children as premises. -/
  rule_valid : ∀ σ seq r, tree σ = some (seq, .rule r) →
    ∃ (prems : List (Sequent (BaseFormula S ℕ))),
      (∀ i : Fin prems.length, ∃ lbl, tree (σ ++ [i.1]) = some (prems[i], lbl)) ∧
      tree (σ ++ [prems.length]) = none ∧
      RuleInstance S Φ r prems seq

namespace DerivationTree

variable {S : InductiveSignature} {Φ : IndDefSet S}

/-- Domain `dom(𝒟)` of a derivation tree. -/
def dom (D : DerivationTree S Φ) : Set Node :=
  {σ | (D.tree σ).isSome}

/-- Set of bud nodes `bud(𝒟)` of a derivation tree. -/
def buds (D : DerivationTree S Φ) : Set Node :=
  {σ | ∃ seq, D.tree σ = some (seq, .bud)}

/-- Set of inner (non-bud) nodes `dom(𝒟) \ bud(𝒟)` of a derivation tree. -/
def innerNodes (D : DerivationTree S Φ) : Set Node :=
  {σ | ∃ seq r, D.tree σ = some (seq, .rule r)}

theorem mem_dom (D : DerivationTree S Φ) {σ : Node} :
    σ ∈ D.dom ↔ (D.tree σ).isSome := by
  rfl

theorem mem_buds (D : DerivationTree S Φ) {σ : Node} :
    σ ∈ D.buds ↔ ∃ seq, D.tree σ = some (seq, .bud) := by
  rfl

theorem mem_innerNodes (D : DerivationTree S Φ) {σ : Node} :
    σ ∈ D.innerNodes ↔ ∃ seq r, D.tree σ = some (seq, .rule r) := by
  rfl

theorem buds_subset_dom (D : DerivationTree S Φ) : D.buds ⊆ D.dom := by
  rintro σ ⟨seq, h⟩
  simp [dom, h]

theorem innerNodes_subset_dom (D : DerivationTree S Φ) : D.innerNodes ⊆ D.dom := by
  rintro σ ⟨seq, r, h⟩
  simp [dom, h]

theorem innerNodes_eq_dom_diff_buds (D : DerivationTree S Φ) :
    D.innerNodes = D.dom \ D.buds := by
  ext σ
  simp only [innerNodes, dom, buds, Set.mem_sdiff, Set.mem_ofPred_eq]
  cases h : D.tree σ with
  | none => simp
  | some p =>
    rcases p with ⟨seq, lbl⟩
    cases lbl with
    | bud => simp
    | rule r => simp

theorem bud_no_child_any (D : DerivationTree S Φ) {σ : Node} (hbud : σ ∈ D.buds) (n : ℕ) :
    D.tree (σ ++ [n]) = none := by
  rcases hbud with ⟨seq, hseq⟩
  by_contra hne
  have hsome : (D.tree (σ ++ [n])).isSome := Option.isSome_iff_ne_none.mpr hne
  have h0 : (D.tree (σ ++ [0])).isSome := D.child_closed σ n 0 (Nat.zero_le n) hsome
  rw [D.bud_no_child σ seq hseq] at h0
  simp at h0

theorem bud_not_strict_prefix_dom (D : DerivationTree S Φ) {σ₁ σ₂ : Node}
    (hbud : σ₁ ∈ D.buds) (hne : σ₂ ≠ []) : σ₁ ++ σ₂ ∉ D.dom := by
  cases σ₂ with
  | nil => exact (hne rfl).elim
  | cons n ns =>
    intro hdom
    have hpre : (D.tree (σ₁ ++ [n])).isSome := by
      have : σ₁ ++ (n :: ns) = (σ₁ ++ [n]) ++ ns := by simp
      rw [this] at hdom
      exact D.prefix_closed (σ₁ ++ [n]) ns hdom
    rw [D.bud_no_child_any hbud n] at hpre
    simp at hpre

/-- The sequent `Seq(𝒟, σ)` at a node `σ ∈ dom(𝒟)`. -/
def seqOf (D : DerivationTree S Φ) {σ : Node} (h : σ ∈ D.dom) : Sequent (BaseFormula S ℕ) :=
  ((D.tree σ).get h).1

/-- The rule label `Rule(𝒟, σ)` at a node `σ ∈ dom(𝒟)`. -/
def ruleOf (D : DerivationTree S Φ) {σ : Node} (h : σ ∈ D.dom) : NodeRule S Φ :=
  ((D.tree σ).get h).2

/-- The conclusion (root sequent) `Seq(𝒟, ⟨⟩)` of a derivation tree. -/
def rootSeq (D : DerivationTree S Φ) : Sequent (BaseFormula S ℕ) :=
  D.seqOf D.root_mem

theorem seqOf_nil (D : DerivationTree S Φ) (h : [] ∈ D.dom) : D.seqOf h = D.rootSeq := by
  rfl

theorem tree_eq_some_seqOf_ruleOf (D : DerivationTree S Φ) {σ : Node} (h : σ ∈ D.dom) :
    D.tree σ = some (D.seqOf h, D.ruleOf h) := by
  simp only [seqOf, ruleOf, Prod.mk.eta]
  exact (Option.some_get h).symm

theorem seqOf_eq_of_tree_eq (D : DerivationTree S Φ) {σ : Node} {h : σ ∈ D.dom}
    {seq : Sequent (BaseFormula S ℕ)} {lbl : NodeRule S Φ} (ht : D.tree σ = some (seq, lbl)) :
    D.seqOf h = seq := by
  simp [seqOf, ht]

theorem ruleOf_eq_of_tree_eq (D : DerivationTree S Φ) {σ : Node} {h : σ ∈ D.dom}
    {seq : Sequent (BaseFormula S ℕ)} {lbl : NodeRule S Φ} (ht : D.tree σ = some (seq, lbl)) :
    D.ruleOf h = lbl := by
  simp [ruleOf, ht]

/-- A derivation tree is cut-free if no inner node uses the `(Cut)` rule. -/
def IsCutFree (D : DerivationTree S Φ) : Prop :=
  ∀ σ seq r, D.tree σ = some (seq, .rule r) → ¬r.isCut

theorem isCutFree_def (D : DerivationTree S Φ) :
    D.IsCutFree ↔ ∀ σ seq r, D.tree σ = some (seq, .rule r) → ¬r.isCut := by
  rfl

/-- A `ℬ^ω` pre-proof is a derivation tree without buds. -/
def IsBaseOmPreProof (D : DerivationTree S Φ) : Prop :=
  D.buds = ∅

theorem isBaseOmPreProof_def (D : DerivationTree S Φ) :
    D.IsBaseOmPreProof ↔ D.buds = ∅ := by
  rfl

end DerivationTree

/-! ### Paths, Traces, and the Global Trace Condition -/

/-- A finite path `(σ_i)_{0 ≤ i < len}` in a derivation tree `𝒟` with `len ≥ 1`. -/
structure FinPath {S : InductiveSignature} {Φ : IndDefSet S} (D : DerivationTree S Φ) where
  /-- Length `α ≥ 1` of the path (number of nodes). -/
  len : ℕ
  /-- Positivity `0 < len`. -/
  len_pos : 0 < len
  /-- The sequence of nodes along the path. -/
  nodes : Fin len → Node
  /-- Every node lies in `dom(𝒟)`. -/
  mem : ∀ i, nodes i ∈ D.dom
  /-- Consecutive nodes satisfy `σ_{i+1} = σ_i n` for some `n ∈ ℕ`. -/
  step : ∀ (i : ℕ) (hi : i + 1 < len),
    ∃ n : ℕ, nodes ⟨i + 1, hi⟩ = nodes ⟨i, Nat.lt_of_succ_lt hi⟩ ++ [n]

/-- An infinite path `(σ_i)_{i ≥ 0}` in a derivation tree `𝒟`. -/
structure InfPath {S : InductiveSignature} {Φ : IndDefSet S} (D : DerivationTree S Φ) where
  /-- The infinite sequence of nodes. -/
  nodes : ℕ → Node
  /-- Every node lies in `dom(𝒟)`. -/
  mem : ∀ i, nodes i ∈ D.dom
  /-- Consecutive nodes satisfy `σ_{i+1} = σ_i n` for some `n ∈ ℕ`. -/
  step : ∀ i, ∃ n : ℕ, nodes (i + 1) = nodes i ++ [n]

/-- Single-step progress condition for a trace at a node with rule `r` going to child `c`. -/
def IsProgressStep {S : InductiveSignature} {Φ : IndDefSet S} :
    RuleApp S Φ → ℕ → BaseFormula S ℕ → BaseFormula S ℕ → Prop
  | .caseRule P args fresh, c, τ₀, τ₁ =>
      τ₀ = .indPred P args ∧
      ∃ hc : c < (Φ.prods P).length,
        τ₁ ∈ ((Φ.prods P).get ⟨c, hc⟩).caseDescendants (fresh ⟨c, hc⟩)
  | _, _, _, _ => False

/-- Single-step trace relation between `τ_i` and `τ_{i+1}` across rule `r` to child index `c`. -/
def TraceStep {S : InductiveSignature} {Φ : IndDefSet S} :
    RuleApp S Φ → ℕ → BaseFormula S ℕ → BaseFormula S ℕ → Prop
  | .subst θ, _, τ₀, τ₁ => τ₀ = τ₁.subst θ
  | .eqLa x y t u, _, τ₀, τ₁ =>
      ∃ φ : BaseFormula S ℕ,
        τ₀ = φ.subst (swapSubst x y t u) ∧ τ₁ = φ.subst (swapSubst x y u t)
  | .caseRule P args fresh, c, τ₀, τ₁ =>
      IsProgressStep (.caseRule P args fresh) c τ₀ τ₁ ∨ τ₁ = τ₀
  | _, _, τ₀, τ₁ => τ₁ = τ₀

@[simp]
theorem traceStep_subst {S : InductiveSignature} {Φ : IndDefSet S}
    (θ : ℕ → S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (Φ := Φ) (.subst θ) c τ₀ τ₁ ↔ τ₀ = τ₁.subst θ := by
  rfl

@[simp]
theorem traceStep_eqLa {S : InductiveSignature} {Φ : IndDefSet S}
    (x y : ℕ) (t u : S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (Φ := Φ) (.eqLa x y t u) c τ₀ τ₁ ↔
      ∃ φ : BaseFormula S ℕ,
        τ₀ = φ.subst (swapSubst x y t u) ∧ τ₁ = φ.subst (swapSubst x y u t) := by
  rfl

@[simp]
theorem traceStep_caseRule {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
    (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ)
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (.caseRule P args fresh) c τ₀ τ₁ ↔
      IsProgressStep (.caseRule P args fresh) c τ₀ τ₁ ∨ τ₁ = τ₀ := by
  rfl

@[simp]
theorem traceStep_axiomRule {S : InductiveSignature} {Φ : IndDefSet S}
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (Φ := Φ) .axiomRule c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem traceStep_weak {S : InductiveSignature} {Φ : IndDefSet S}
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (Φ := Φ) .weak c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem traceStep_cut {S : InductiveSignature} {Φ : IndDefSet S}
    (φ : BaseFormula S ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (Φ := Φ) (.cut φ) c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem traceStep_eqR {S : InductiveSignature} {Φ : IndDefSet S}
    (t : S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (Φ := Φ) (.eqR t) c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem traceStep_indR {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} (P : S.IndPred n) (idx : Fin (Φ.prods P).length)
    (args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ)
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    TraceStep (.indR P idx args) c τ₀ τ₁ ↔ τ₁ = τ₀ := by
  rfl

@[simp]
theorem isProgressStep_caseRule {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
    (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ)
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    IsProgressStep (.caseRule P args fresh) c τ₀ τ₁ ↔
      τ₀ = .indPred P args ∧
      ∃ hc : c < (Φ.prods P).length,
        τ₁ ∈ ((Φ.prods P).get ⟨c, hc⟩).caseDescendants (fresh ⟨c, hc⟩) := by
  rfl

@[simp]
theorem isProgressStep_axiomRule {S : InductiveSignature} {Φ : IndDefSet S}
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    ¬IsProgressStep (Φ := Φ) .axiomRule c τ₀ τ₁ := by
  exact not_false

@[simp]
theorem isProgressStep_weak {S : InductiveSignature} {Φ : IndDefSet S}
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    ¬IsProgressStep (Φ := Φ) .weak c τ₀ τ₁ := by
  exact not_false

@[simp]
theorem isProgressStep_cut {S : InductiveSignature} {Φ : IndDefSet S}
    (φ : BaseFormula S ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    ¬IsProgressStep (Φ := Φ) (.cut φ) c τ₀ τ₁ := by
  exact not_false

@[simp]
theorem isProgressStep_subst {S : InductiveSignature} {Φ : IndDefSet S}
    (θ : ℕ → S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    ¬IsProgressStep (Φ := Φ) (.subst θ) c τ₀ τ₁ := by
  exact not_false

@[simp]
theorem isProgressStep_eqLa {S : InductiveSignature} {Φ : IndDefSet S}
    (x y : ℕ) (t u : S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    ¬IsProgressStep (Φ := Φ) (.eqLa x y t u) c τ₀ τ₁ := by
  exact not_false

@[simp]
theorem isProgressStep_eqR {S : InductiveSignature} {Φ : IndDefSet S}
    (t : S.toLanguage.Term ℕ) (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    ¬IsProgressStep (Φ := Φ) (.eqR t) c τ₀ τ₁ := by
  exact not_false

@[simp]
theorem isProgressStep_indR {S : InductiveSignature} {Φ : IndDefSet S}
    {n : ℕ} (P : S.IndPred n) (idx : Fin (Φ.prods P).length)
    (args : Fin ((Φ.prods P).get idx).numVars → S.toLanguage.Term ℕ)
    (c : ℕ) (τ₀ τ₁ : BaseFormula S ℕ) :
    ¬IsProgressStep (.indR P idx args) c τ₀ τ₁ := by
  exact not_false

theorem isProgressStep_iff {S : InductiveSignature} {Φ : IndDefSet S}
    {r : RuleApp S Φ} {c : ℕ} {τ₀ τ₁ : BaseFormula S ℕ} :
    IsProgressStep r c τ₀ τ₁ ↔
      ∃ (n : ℕ) (P : S.IndPred n) (args : Fin n → S.toLanguage.Term ℕ)
        (fresh : ∀ idx : Fin (Φ.prods P).length, Fin ((Φ.prods P).get idx).numVars → ℕ),
        r = .caseRule P args fresh ∧ τ₀ = .indPred P args ∧
        ∃ hc : c < (Φ.prods P).length,
          τ₁ ∈ ((Φ.prods P).get ⟨c, hc⟩).caseDescendants (fresh ⟨c, hc⟩) := by
  cases r with
  | caseRule P args fresh =>
    constructor
    · intro h
      exact ⟨_, P, args, fresh, rfl, h⟩
    · rintro ⟨_, P', args', fresh', heq, h⟩
      injection heq with hn hP hargs hfresh
      subst hn
      cases eq_of_heq hP
      cases eq_of_heq hargs
      cases eq_of_heq hfresh
      exact h
  | axiomRule => simp
  | weak => simp
  | cut _ => simp
  | subst _ => simp
  | eqLa _ _ _ _ => simp
  | eqR _ => simp
  | indR _ _ _ => simp

/-- An infinite trace `(τ_k)_{k ≥ 0}` following the tail `(σ_{p + k})_{k ≥ 0}` of an infinite path
`π` in a derivation tree `𝒟`. -/
def IsInfTrace {S : InductiveSignature} {Φ : IndDefSet S} {D : DerivationTree S Φ}
    (π : InfPath D) (p : ℕ) (τ : ℕ → BaseFormula S ℕ) : Prop :=
  (∀ k, τ k ∈ (D.seqOf (π.mem (p + k))).ant ∧ (τ k).isIndPred) ∧
  ∀ k, ∃ (r : RuleApp S Φ) (c : ℕ),
    D.ruleOf (π.mem (p + k)) = .rule r ∧
    π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
    TraceStep r c (τ k) (τ (k + 1))

/-- Position `k` is a progress point of a trace `τ` following tail `p` of path `π`. -/
def IsProgressPoint {S : InductiveSignature} {Φ : IndDefSet S} {D : DerivationTree S Φ}
    (π : InfPath D) (p : ℕ) (τ : ℕ → BaseFormula S ℕ) (k : ℕ) : Prop :=
  ∃ (r : RuleApp S Φ) (c : ℕ),
    D.ruleOf (π.mem (p + k)) = .rule r ∧
    π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
    IsProgressStep r c (τ k) (τ (k + 1))

/-- An infinite trace is infinitely progressing if it has infinitely many progress points. -/
def IsInfProgressing {S : InductiveSignature} {Φ : IndDefSet S} {D : DerivationTree S Φ}
    (π : InfPath D) (p : ℕ) (τ : ℕ → BaseFormula S ℕ) : Prop :=
  IsInfTrace π p τ ∧ ∀ N, ∃ k ≥ N, IsProgressPoint π p τ k

/-- The global trace condition: every infinite path in `𝒟` admits an infinitely progressing trace
following some tail of the path. -/
def SatisfiesGTC {S : InductiveSignature} {Φ : IndDefSet S} (D : DerivationTree S Φ) : Prop :=
  ∀ π : InfPath D, ∃ (p : ℕ) (τ : ℕ → BaseFormula S ℕ), IsInfProgressing π p τ

theorem isInfTrace_def {S : InductiveSignature} {Φ : IndDefSet S} {D : DerivationTree S Φ}
    (π : InfPath D) (p : ℕ) (τ : ℕ → BaseFormula S ℕ) :
    IsInfTrace π p τ ↔
      (∀ k, τ k ∈ (D.seqOf (π.mem (p + k))).ant ∧ (τ k).isIndPred) ∧
      ∀ k, ∃ (r : RuleApp S Φ) (c : ℕ),
        D.ruleOf (π.mem (p + k)) = .rule r ∧
        π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
        TraceStep r c (τ k) (τ (k + 1)) := by
  rfl

theorem isProgressPoint_def {S : InductiveSignature} {Φ : IndDefSet S} {D : DerivationTree S Φ}
    (π : InfPath D) (p : ℕ) (τ : ℕ → BaseFormula S ℕ) (k : ℕ) :
    IsProgressPoint π p τ k ↔
      ∃ (r : RuleApp S Φ) (c : ℕ),
        D.ruleOf (π.mem (p + k)) = .rule r ∧
        π.nodes (p + k + 1) = π.nodes (p + k) ++ [c] ∧
        IsProgressStep r c (τ k) (τ (k + 1)) := by
  rfl

theorem isInfProgressing_def {S : InductiveSignature} {Φ : IndDefSet S} {D : DerivationTree S Φ}
    (π : InfPath D) (p : ℕ) (τ : ℕ → BaseFormula S ℕ) :
    IsInfProgressing π p τ ↔ IsInfTrace π p τ ∧ ∀ N, ∃ k ≥ N, IsProgressPoint π p τ k := by
  rfl

theorem satisfiesGTC_def {S : InductiveSignature} {Φ : IndDefSet S} (D : DerivationTree S Φ) :
    SatisfiesGTC D ↔
      ∀ π : InfPath D, ∃ (p : ℕ) (τ : ℕ → BaseFormula S ℕ), IsInfProgressing π p τ := by
  rfl

/-- A `ℬ^ω` proof is a `ℬ^ω` pre-proof satisfying the global trace condition. -/
structure BaseOmProof (S : InductiveSignature) (Φ : IndDefSet S) where
  /-- The underlying derivation tree. -/
  D : DerivationTree S Φ
  /-- `𝒟` has no buds. -/
  no_buds : D.IsBaseOmPreProof
  /-- `𝒟` satisfies the global trace condition. -/
  gtc : SatisfiesGTC D

/-! ### Cyclic Proof System `Cℬ^ω` and Tree-Unfolding -/

/-- A `Cℬ^ω` pre-proof is a pair `(𝒟, 𝒞)` of a finite derivation tree `𝒟` and a companion map
`𝒞` sending each bud `σ` to an inner node with the same sequent. -/
structure CBaseOmPreProof (S : InductiveSignature) (Φ : IndDefSet S) where
  /-- The underlying finite derivation tree `𝒟`. -/
  D : DerivationTree S Φ
  /-- Finiteness of `dom(𝒟)`. -/
  dom_finite : D.dom.Finite
  /-- Companion map sending each bud to an inner node carrying the same sequent. -/
  companion : ∀ σ, σ ∈ D.buds → Node
  /-- Every companion is an inner node of `𝒟`. -/
  companion_inner : ∀ σ (h : σ ∈ D.buds), companion σ h ∈ D.innerNodes
  /-- Every companion has the same sequent as its bud. -/
  companion_seq : ∀ σ (h : σ ∈ D.buds),
    D.seqOf (D.innerNodes_subset_dom (companion_inner σ h)) = D.seqOf (D.buds_subset_dom h)

namespace CBaseOmPreProof

variable {S : InductiveSignature} {Φ : IndDefSet S}

/-- The root of a `Cℬ^ω` pre-proof is always an inner node (never a bud). -/
theorem root_inner (P : CBaseOmPreProof S Φ) : [] ∈ P.D.innerNodes := by
  rw [P.D.innerNodes_eq_dom_diff_buds]
  refine ⟨P.D.root_mem, fun hbud ↦ ?_⟩
  have hcomp := P.companion_inner [] hbud
  have hcomp_dom := P.D.innerNodes_subset_dom hcomp
  cases h : P.companion [] hbud with
  | nil =>
    rw [h] at hcomp
    rw [P.D.innerNodes_eq_dom_diff_buds] at hcomp
    exact hcomp.2 hbud
  | cons n ns =>
    have hnot := P.D.bud_not_strict_prefix_dom hbud (List.cons_ne_nil n ns)
    rw [List.nil_append, ← h] at hnot
    exact hnot hcomp_dom

/-- Single unfolding step from an inner node `cur` along child index `n`, jumping to the companion
whenever `cur ++ [n]` is a bud. -/
noncomputable def unfoldStep (P : CBaseOmPreProof S Φ) (cur : Node) (n : ℕ) : Option Node := by
  classical
  exact if h : cur ++ [n] ∈ P.D.buds then
    some (P.companion (cur ++ [n]) h)
  else if cur ++ [n] ∈ P.D.dom then
    some (cur ++ [n])
  else
    none

/-- Follow a path suffix `σ` from an inner node `start` through the cyclic pre-proof `P`. -/
noncomputable def unfoldNodeFrom (P : CBaseOmPreProof S Φ) : Node → List ℕ → Option Node
  | start, [] => some start
  | start, n :: ns => (P.unfoldStep start n).bind fun nxt ↦ P.unfoldNodeFrom nxt ns

/-- Map a node `σ` in the tree-unfolding `T(P)` to the corresponding inner node of `P.D`. -/
noncomputable def unfoldNode (P : CBaseOmPreProof S Φ) (σ : Node) : Option Node :=
  P.unfoldNodeFrom [] σ

theorem unfoldStep_of_mem_buds (P : CBaseOmPreProof S Φ) {cur : Node} {n : ℕ}
    (hbud : cur ++ [n] ∈ P.D.buds) :
    P.unfoldStep cur n = some (P.companion (cur ++ [n]) hbud) := by
  classical
  simp [unfoldStep, hbud]

theorem unfoldStep_of_not_mem_buds_of_mem_dom (P : CBaseOmPreProof S Φ) {cur : Node} {n : ℕ}
    (hnbud : cur ++ [n] ∉ P.D.buds) (hdom : cur ++ [n] ∈ P.D.dom) :
    P.unfoldStep cur n = some (cur ++ [n]) := by
  classical
  simp [unfoldStep, hnbud, hdom]

theorem unfoldStep_of_not_mem_dom (P : CBaseOmPreProof S Φ) {cur : Node} {n : ℕ}
    (hndom : cur ++ [n] ∉ P.D.dom) :
    P.unfoldStep cur n = none := by
  classical
  have hnbud : cur ++ [n] ∉ P.D.buds := fun h ↦ hndom (P.D.buds_subset_dom h)
  simp [unfoldStep, hnbud, hndom]

theorem unfoldStep_inner (P : CBaseOmPreProof S Φ) {cur nxt : Node} {n : ℕ}
    (h : P.unfoldStep cur n = some nxt) : nxt ∈ P.D.innerNodes := by
  classical
  simp only [unfoldStep] at h
  split_ifs at h with hbud hdom
  · injection h with h
    rw [← h]
    exact P.companion_inner (cur ++ [n]) hbud
  · injection h with h
    rw [← h, P.D.innerNodes_eq_dom_diff_buds]
    exact ⟨hdom, hbud⟩

theorem unfoldStep_seq (P : CBaseOmPreProof S Φ) {cur nxt : Node} {n : ℕ}
    (h : P.unfoldStep cur n = some nxt) :
    ∃ (hdom : cur ++ [n] ∈ P.D.dom),
      P.D.seqOf (P.D.innerNodes_subset_dom (P.unfoldStep_inner h)) = P.D.seqOf hdom := by
  classical
  simp only [unfoldStep] at h
  split_ifs at h with hbud hdom
  · injection h with h'
    refine ⟨P.D.buds_subset_dom hbud, ?_⟩
    subst h'
    exact P.companion_seq (cur ++ [n]) hbud
  · injection h with h'
    refine ⟨hdom, ?_⟩
    subst h'
    rfl

theorem unfoldStep_isSome_iff (P : CBaseOmPreProof S Φ) (cur : Node) (n : ℕ) :
    (P.unfoldStep cur n).isSome ↔ cur ++ [n] ∈ P.D.dom := by
  classical
  simp only [unfoldStep]
  split_ifs with hbud hdom
  · simp [P.D.buds_subset_dom hbud]
  · simp [hdom]
  · simp [hdom]

theorem unfoldNodeFrom_nil (P : CBaseOmPreProof S Φ) (start : Node) :
    P.unfoldNodeFrom start [] = some start := by
  rfl

theorem unfoldNodeFrom_cons (P : CBaseOmPreProof S Φ) (start : Node) (n : ℕ) (ns : List ℕ) :
    P.unfoldNodeFrom start (n :: ns) =
      (P.unfoldStep start n).bind fun nxt ↦ P.unfoldNodeFrom nxt ns := by
  rfl

theorem unfoldNodeFrom_append (P : CBaseOmPreProof S Φ) (start : Node) (σ₁ σ₂ : List ℕ) :
    P.unfoldNodeFrom start (σ₁ ++ σ₂) =
      (P.unfoldNodeFrom start σ₁).bind fun cur ↦ P.unfoldNodeFrom cur σ₂ := by
  induction σ₁ generalizing start with
  | nil => simp [unfoldNodeFrom_nil]
  | cons n ns ih =>
    simp only [List.cons_append, unfoldNodeFrom_cons]
    cases h : P.unfoldStep start n with
    | none => rfl
    | some nxt => simpa using ih nxt

theorem unfoldNode_append (P : CBaseOmPreProof S Φ) (σ₁ σ₂ : Node) :
    P.unfoldNode (σ₁ ++ σ₂) = (P.unfoldNode σ₁).bind fun cur ↦ P.unfoldNodeFrom cur σ₂ :=
  P.unfoldNodeFrom_append [] σ₁ σ₂

theorem unfoldNodeFrom_inner (P : CBaseOmPreProof S Φ) {start cur : Node} {σ : List ℕ}
    (hstart : start ∈ P.D.innerNodes) (h : P.unfoldNodeFrom start σ = some cur) :
    cur ∈ P.D.innerNodes := by
  induction σ generalizing start with
  | nil =>
    rw [unfoldNodeFrom_nil] at h
    injection h with h'
    rwa [← h']
  | cons n ns ih =>
    rw [unfoldNodeFrom_cons] at h
    cases hs : P.unfoldStep start n with
    | none => simp [hs] at h
    | some nxt =>
      simp only [hs, Option.bind_some] at h
      exact ih (P.unfoldStep_inner hs) h

theorem unfoldNode_inner (P : CBaseOmPreProof S Φ) {σ cur : Node}
    (h : P.unfoldNode σ = some cur) : cur ∈ P.D.innerNodes :=
  P.unfoldNodeFrom_inner P.root_inner h

theorem unfoldNode_eq_self_of_inner (P : CBaseOmPreProof S Φ) {σ : Node}
    (h : σ ∈ P.D.innerNodes) : P.unfoldNode σ = some σ := by
  induction σ using List.reverseRecOn with
  | nil => rfl
  | append_singleton τ n ih =>
    have hdom : τ ++ [n] ∈ P.D.dom := P.D.innerNodes_subset_dom h
    have hτ_dom : τ ∈ P.D.dom := P.D.prefix_closed τ [n] hdom
    have hτ_not_bud : τ ∉ P.D.buds := by
      intro hbud
      exact P.D.bud_not_strict_prefix_dom hbud (List.cons_ne_nil n []) hdom
    have hτ_inner : τ ∈ P.D.innerNodes := by
      rw [P.D.innerNodes_eq_dom_diff_buds]
      exact ⟨hτ_dom, hτ_not_bud⟩
    have hnotbud : τ ++ [n] ∉ P.D.buds := by
      rw [P.D.innerNodes_eq_dom_diff_buds] at h
      exact h.2
    rw [P.unfoldNode_append, ih hτ_inner, Option.bind_some, unfoldNodeFrom_cons]
    classical
    simp only [unfoldStep, hnotbud, ↓reduceDIte, hdom, ↓reduceIte, Option.bind_some,
      unfoldNodeFrom_nil]

theorem unfoldNode_eq_companion_of_bud (P : CBaseOmPreProof S Φ) {σ : Node}
    (h : σ ∈ P.D.buds) : P.unfoldNode σ = some (P.companion σ h) := by
  cases σ using List.reverseRecOn with
  | nil =>
    have hinner := P.root_inner
    rw [P.D.innerNodes_eq_dom_diff_buds] at hinner
    exact (hinner.2 h).elim
  | append_singleton τ n =>
    have hdom : τ ++ [n] ∈ P.D.dom := P.D.buds_subset_dom h
    have hτ_dom : τ ∈ P.D.dom := P.D.prefix_closed τ [n] hdom
    have hτ_not_bud : τ ∉ P.D.buds := by
      intro hbud
      exact P.D.bud_not_strict_prefix_dom hbud (List.cons_ne_nil n []) hdom
    have hτ_inner : τ ∈ P.D.innerNodes := by
      rw [P.D.innerNodes_eq_dom_diff_buds]
      exact ⟨hτ_dom, hτ_not_bud⟩
    rw [P.unfoldNode_append, P.unfoldNode_eq_self_of_inner hτ_inner, Option.bind_some,
      unfoldNodeFrom_cons]
    classical
    simp only [unfoldStep, h, ↓reduceDIte, Option.bind_some, unfoldNodeFrom_nil]

theorem unfoldNode_bud_append (P : CBaseOmPreProof S Φ) {σ₁ : Node} (h : σ₁ ∈ P.D.buds)
    (σ₂ : Node) : P.unfoldNode (σ₁ ++ σ₂) = P.unfoldNode (P.companion σ₁ h ++ σ₂) := by
  rw [P.unfoldNode_append, P.unfoldNode_eq_companion_of_bud h, Option.bind_some,
    P.unfoldNode_append, P.unfoldNode_eq_self_of_inner (P.companion_inner σ₁ h), Option.bind_some]

/-- The tree-unfolding `T(𝒫)` of a `Cℬ^ω` pre-proof `𝒫 = (𝒟, 𝒞)`, yielding a bud-free
derivation tree (`ℬ^ω` pre-proof). -/
noncomputable def treeUnfolding (P : CBaseOmPreProof S Φ) : DerivationTree S Φ where
  tree σ := (P.unfoldNode σ).bind P.D.tree
  root_mem := by
    simp only [unfoldNode, unfoldNodeFrom_nil, Option.bind_some]
    exact P.D.root_mem
  prefix_closed σ₁ σ₂ h := by
    rw [P.unfoldNode_append] at h
    cases hu : P.unfoldNode σ₁ with
    | none => simp [hu] at h
    | some cur =>
      simp only [Option.bind_some]
      exact P.D.innerNodes_subset_dom (P.unfoldNode_inner hu)
  child_closed σ n m hmn h := by
    rw [P.unfoldNode_append] at h ⊢
    cases hu : P.unfoldNode σ with
    | none => simp [hu] at h
    | some cur =>
      simp only [hu, Option.bind_some, unfoldNodeFrom_cons, unfoldNodeFrom_nil, Option.bind_some]
        at h ⊢
      cases hsn : P.unfoldStep cur n with
      | none => simp [hsn] at h
      | some nxt =>
        have hdom_n : cur ++ [n] ∈ P.D.dom := (P.unfoldStep_isSome_iff cur n).mp (by simp [hsn])
        have hdom_m : cur ++ [m] ∈ P.D.dom := P.D.child_closed cur n m hmn hdom_n
        have hsm_some : (P.unfoldStep cur m).isSome := (P.unfoldStep_isSome_iff cur m).mpr hdom_m
        rcases Option.isSome_iff_exists.mp hsm_some with ⟨nxt', hsm⟩
        simp only [hsm, Option.bind_some]
        exact P.D.innerNodes_subset_dom (P.unfoldStep_inner hsm)
  bud_no_child σ seq h := by
    cases hu : P.unfoldNode σ with
    | none => simp [hu] at h
    | some cur =>
      simp only [hu, Option.bind_some] at h
      have hinner := P.unfoldNode_inner hu
      rw [P.D.innerNodes_eq_dom_diff_buds] at hinner
      exact (hinner.2 ⟨seq, h⟩).elim
  rule_valid σ seq r h := by
    cases hu : P.unfoldNode σ with
    | none => simp [hu] at h
    | some cur =>
      simp only [hu, Option.bind_some] at h
      rcases P.D.rule_valid cur seq r h with ⟨prems, hprems, hnone, hinst⟩
      refine ⟨prems, ?_, ?_, hinst⟩
      · intro i
        rcases hprems i with ⟨lbl, htree_i⟩
        have hdom_i : cur ++ [i.1] ∈ P.D.dom := by simp [DerivationTree.dom, htree_i]
        have hs_some : (P.unfoldStep cur i.1).isSome :=
          (P.unfoldStep_isSome_iff cur i.1).mpr hdom_i
        rcases Option.isSome_iff_exists.mp hs_some with ⟨nxt, hs⟩
        have hnxt_inner := P.unfoldStep_inner hs
        rcases P.unfoldStep_seq hs with ⟨hdom_i', hseq_eq⟩
        have hnxt_dom := P.D.innerNodes_subset_dom hnxt_inner
        refine ⟨P.D.ruleOf hnxt_dom, ?_⟩
        rw [P.unfoldNode_append, hu, Option.bind_some, unfoldNodeFrom_cons, hs, Option.bind_some,
          unfoldNodeFrom_nil, Option.bind_some, P.D.tree_eq_some_seqOf_ruleOf hnxt_dom]
        congr 2
        rw [hseq_eq, P.D.seqOf_eq_of_tree_eq htree_i]
      · rw [P.unfoldNode_append, hu, Option.bind_some, unfoldNodeFrom_cons]
        have hnotdom : cur ++ [prems.length] ∉ P.D.dom := by
          simp [DerivationTree.dom, hnone]
        have hs_none : P.unfoldStep cur prems.length = none := by
          rw [← Option.not_isSome_iff_eq_none, P.unfoldStep_isSome_iff]
          exact hnotdom
        simp [hs_none]

theorem treeUnfolding_tree (P : CBaseOmPreProof S Φ) (σ : Node) :
    P.treeUnfolding.tree σ = (P.unfoldNode σ).bind P.D.tree := by
  rfl

theorem treeUnfolding_isBaseOmPreProof (P : CBaseOmPreProof S Φ) :
    P.treeUnfolding.IsBaseOmPreProof := by
  ext σ
  simp only [DerivationTree.buds, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
    not_exists]
  intro seq h
  rw [treeUnfolding_tree] at h
  cases hu : P.unfoldNode σ with
  | none => simp [hu] at h
  | some cur =>
    simp only [hu, Option.bind_some] at h
    have hinner := P.unfoldNode_inner hu
    rw [P.D.innerNodes_eq_dom_diff_buds] at hinner
    exact hinner.2 ⟨seq, h⟩

theorem treeUnfolding_eq_inner (P : CBaseOmPreProof S Φ) {σ : Node} (h : σ ∈ P.D.innerNodes) :
    P.treeUnfolding.tree σ = P.D.tree σ := by
  rw [treeUnfolding_tree, P.unfoldNode_eq_self_of_inner h, Option.bind_some]

theorem treeUnfolding_eq_bud (P : CBaseOmPreProof S Φ) {σ₁ : Node} (h : σ₁ ∈ P.D.buds)
    (σ₂ : Node) :
    P.treeUnfolding.tree (σ₁ ++ σ₂) = P.treeUnfolding.tree (P.companion σ₁ h ++ σ₂) := by
  rw [treeUnfolding_tree, treeUnfolding_tree, P.unfoldNode_bud_append h σ₂]

theorem treeUnfolding_rootSeq (P : CBaseOmPreProof S Φ) :
    P.treeUnfolding.rootSeq = P.D.rootSeq := by
  have h := P.treeUnfolding_eq_inner P.root_inner
  rw [DerivationTree.rootSeq, DerivationTree.rootSeq]
  exact P.treeUnfolding.seqOf_eq_of_tree_eq (h.trans (P.D.tree_eq_some_seqOf_ruleOf P.D.root_mem))

theorem treeUnfolding_isCutFree_iff (P : CBaseOmPreProof S Φ) :
    P.treeUnfolding.IsCutFree ↔ P.D.IsCutFree := by
  constructor
  · intro hcf σ seq r ht
    have hinner : σ ∈ P.D.innerNodes := ⟨seq, r, ht⟩
    exact hcf σ seq r (by rw [P.treeUnfolding_eq_inner hinner, ht])
  · intro hcf σ seq r ht
    rw [treeUnfolding_tree] at ht
    cases hu : P.unfoldNode σ with
    | none => simp [hu] at ht
    | some cur =>
      simp only [hu, Option.bind_some] at ht
      exact hcf cur seq r ht

theorem unfoldNode_isSome_iff_mem_treeUnfolding_dom (P : CBaseOmPreProof S Φ) (σ : Node) :
    (P.unfoldNode σ).isSome ↔ σ ∈ P.treeUnfolding.dom := by
  rw [DerivationTree.mem_dom, treeUnfolding_tree]
  cases hu : P.unfoldNode σ with
  | none => simp
  | some cur =>
    simp only [Option.isSome_some, Option.bind_some, true_iff]
    exact P.D.innerNodes_subset_dom (P.unfoldNode_inner hu)

/-- A `Cℬ^ω` pre-proof is cycle-normal if every companion is an ancestor (prefix) of its bud. -/
def IsCycleNormal (P : CBaseOmPreProof S Φ) : Prop :=
  ∀ σ (h : σ ∈ P.D.buds), P.companion σ h <+: σ

theorem isCycleNormal_def (P : CBaseOmPreProof S Φ) :
    P.IsCycleNormal ↔ ∀ σ (h : σ ∈ P.D.buds), P.companion σ h <+: σ := by
  rfl

/-- In a cycle-normal pre-proof, every companion is a strict ancestor of its bud. -/
theorem companion_length_lt_of_isCycleNormal (P : CBaseOmPreProof S Φ) (hcn : P.IsCycleNormal)
    {σ : Node} (h : σ ∈ P.D.buds) : (P.companion σ h).length < σ.length := by
  have hpre := hcn σ h
  have hle := hpre.length_le
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hEq : P.companion σ h = σ := by
    rcases hpre with ⟨suf, hsuf⟩
    have hsuf_len : suf.length = 0 := by
      have := congr_arg List.length hsuf
      simp only [List.length_append] at this
      omega
    rw [List.eq_nil_of_length_eq_zero hsuf_len, List.append_nil] at hsuf
    exact hsuf
  have hinner := P.companion_inner σ h
  rw [hEq, P.D.innerNodes_eq_dom_diff_buds] at hinner
  exact hinner.2 h

end CBaseOmPreProof

/-- A `Cℬ^ω` proof is a `Cℬ^ω` pre-proof whose tree-unfolding satisfies the global trace
condition. -/
structure CBaseOmProof (S : InductiveSignature) (Φ : IndDefSet S) extends CBaseOmPreProof S Φ where
  /-- The tree-unfolding satisfies the global trace condition. -/
  gtc : SatisfiesGTC toCBaseOmPreProof.treeUnfolding

/-- A sequent `seq` is provable in `Cℬ^ω` if there exists a `Cℬ^ω` proof with conclusion `seq`. -/
def ProvableCBaseOm (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (BaseFormula S ℕ)) : Prop :=
  ∃ P : CBaseOmProof S Φ, P.D.rootSeq = seq

/-- A sequent `seq` is cut-free provable in `Cℬ^ω` if there exists a cut-free `Cℬ^ω` proof with
conclusion `seq`. -/
def CutFreeProvableCBaseOm (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (BaseFormula S ℕ)) : Prop :=
  ∃ P : CBaseOmProof S Φ, P.D.rootSeq = seq ∧ P.D.IsCutFree

theorem provableCBaseOm_def (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (BaseFormula S ℕ)) :
    ProvableCBaseOm S Φ seq ↔ ∃ P : CBaseOmProof S Φ, P.D.rootSeq = seq := by
  rfl

theorem cutFreeProvableCBaseOm_def (S : InductiveSignature) (Φ : IndDefSet S)
    (seq : Sequent (BaseFormula S ℕ)) :
    CutFreeProvableCBaseOm S Φ seq ↔
      ∃ P : CBaseOmProof S Φ, P.D.rootSeq = seq ∧ P.D.IsCutFree := by
  rfl

end Papers.arxiv_2203_05791
