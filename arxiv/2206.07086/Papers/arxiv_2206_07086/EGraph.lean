module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Briggs, Pavel Panchekha, "Synthesizing
   Mathematical Identities with E-Graphs", arXiv:2206.07086, https://arxiv.org/abs/2206.07086.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.DisjointSet.Spec
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2206_07086.Defs
import Mathlib.Tactic.Linarith

/-!
# Finite E-Graphs, Congruence Closure, Domain-Preserving Saturation, and Extraction

Formalizes the e-graph representation, congruence closure, and inductive domain-preservation
invariant of Ian Briggs and Pavel Panchekha, *Synthesizing Mathematical Identities with
E-Graphs* (`arXiv:2206.07086`, `main.tex`, §3.1):

- **Disjoint-set e-graph carrier**: built directly over `Cslib.DataStructure.DisjointSet.Partition`
  from `CslibFrontier.DataStructure.DisjointSet.Spec`, with explicit e-nodes (`ENode`) and
  terminating congruence-closure rebuilding (`EGraph.rebuild`, proven to terminate via
  `Partition.numComponents_merge_of_not_rel`).
- **Inductive domain-preservation and soundness of equality saturation (`§3.1`,
  `main.tex:462-468`)**: starting from an expression `e₀`, any sequence of domain-preserving
  sound rewrite applications preserves a semantic valuation across all e-classes on `e₀.dom f`.
  Consequently: (1) every expression represented anywhere in the e-graph is defined at every
  point of `e₀.dom f`; (2) if `e₀.dom f` is nonempty, no wholly-undefined expression is ever
  represented; (3) every expression in the root e-class agrees with `e₀` on `e₀.dom f`; and
  (4) distinct constants (such as `0` and `1`) can never be merged.
-/

public section

namespace Papers.arxiv_2206_07086

open Cslib.DataStructure.DisjointSet

/-! ### Partition Extension for Fresh E-Class Allocation -/

/-- Extend a finite disjoint-set partition on `Fin n` by one fresh singleton equivalence class
`Fin.last n`. -/
def extendPartition {n : ℕ} (p : Partition n) : Partition (n + 1) where
  rel a b :=
    if ha : a.1 < n then
      if hb : b.1 < n then p.rel ⟨a.1, ha⟩ ⟨b.1, hb⟩ else false
    else
      if b.1 < n then false else true
  refl x := by
    by_cases hx : x.1 < n
    · simp only [hx, ↓reduceDIte]; exact p.refl ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte, ↓reduceIte]
  symm {x y} h := by
    by_cases hx : x.1 < n <;> by_cases hy : y.1 < n <;>
      simp only [hx, hy, ↓reduceDIte, ↓reduceIte] at h ⊢
    · exact p.symm h
    · exact (Bool.false_ne_true h).elim
    · exact (Bool.false_ne_true h).elim
  trans {x y z} hxy hyz := by
    by_cases hx : x.1 < n <;> by_cases hy : y.1 < n <;> by_cases hz : z.1 < n <;>
      simp only [hx, hy, hz, ↓reduceDIte, ↓reduceIte] at hxy hyz ⊢
    · exact p.trans hxy hyz
    · exact (Bool.false_ne_true hyz).elim
    · exact (Bool.false_ne_true hxy).elim
    · exact (Bool.false_ne_true hxy).elim
    · exact (Bool.false_ne_true hxy).elim
    · exact (Bool.false_ne_true hyz).elim

@[simp]
theorem extendPartition_rel_castSucc {n : ℕ} (p : Partition n) (a b : Fin n) :
    (extendPartition p).rel a.castSucc b.castSucc = p.rel a b := by
  rw [extendPartition]
  simp only [Fin.val_castSucc, a.2, b.2, ↓reduceDIte, Fin.eta]

theorem extendPartition_rel_last_iff {n : ℕ} (p : Partition n) (b : Fin (n + 1)) :
    (extendPartition p).rel (Fin.last n) b = true ↔ b = Fin.last n := by
  rw [extendPartition]
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
  split_ifs with hb
  · constructor
    · intro h; exact h.elim
    · intro h; subst h; exact (lt_irrefl n hb).elim
  · constructor
    · intro _
      apply Fin.ext
      have hblt := b.2
      rw [Fin.val_last]
      omega
    · intro _; rfl

theorem extendPartition_rel_castSucc_last {n : ℕ} (p : Partition n) (a : Fin n) :
    (extendPartition p).rel a.castSucc (Fin.last n) = false := by
  rw [extendPartition]
  simp only [Fin.val_castSucc, a.2, ↓reduceDIte, Fin.val_last, lt_self_iff_false]

/-! ### E-Nodes and E-Graphs -/

/-- An e-node over `n` e-classes (`Fin n`): an operator applied to child e-class IDs
(`main.tex:406, 514, 543`). -/
inductive ENode (n : ℕ) where
  /-- Real constant leaf. -/
  | const (r : ℝ)
  /-- Input variable `x`. -/
  | var
  /-- Call to `thefunc` on a child e-class. -/
  | thefunc (arg : Fin n)
  /-- Unary operator applied to a child e-class. -/
  | unary (op : UnaryOp) (arg : Fin n)
  /-- Binary operator applied to two child e-classes. -/
  | binary (op : BinaryOp) (lhs rhs : Fin n)

namespace ENode

/-- Remap child e-class IDs along a function `g : Fin m → Fin n`. -/
def map {m n : ℕ} (g : Fin m → Fin n) : ENode m → ENode n
  | .const r => .const r
  | .var => .var
  | .thefunc a => .thefunc (g a)
  | .unary op a => .unary op (g a)
  | .binary op l r => .binary op (g l) (g r)

@[simp]
theorem map_const {m n : ℕ} (g : Fin m → Fin n) (r : ℝ) :
    (const r).map g = const r := by rw [map]

@[simp]
theorem map_var {m n : ℕ} (g : Fin m → Fin n) :
    (var : ENode m).map g = var := by rw [map]

@[simp]
theorem map_thefunc {m n : ℕ} (g : Fin m → Fin n) (a : Fin m) :
    (thefunc a).map g = thefunc (g a) := by rw [map]

@[simp]
theorem map_unary {m n : ℕ} (g : Fin m → Fin n) (op : UnaryOp) (a : Fin m) :
    (unary op a).map g = unary op (g a) := by rw [map]

@[simp]
theorem map_binary {m n : ℕ} (g : Fin m → Fin n) (op : BinaryOp) (l r : Fin m) :
    (binary op l r).map g = binary op (g l) (g r) := by rw [map]

@[simp]
theorem map_id {n : ℕ} (nd : ENode n) : nd.map id = nd := by
  cases nd <;> simp

theorem map_comp {k m n : ℕ} (g₂ : Fin m → Fin n) (g₁ : Fin k → Fin m) (nd : ENode k) :
    (nd.map g₁).map g₂ = nd.map (g₂ ∘ g₁) := by
  cases nd <;> simp

/-- Evaluate an e-node strictly at input `x` given an interpretation `f` for `thefunc` and a
real valuation `val` for child e-classes. -/
noncomputable def evalWith {n : ℕ} (f : ℝ → Option ℝ) (x : ℝ) (val : Fin n → ℝ) :
    ENode n → Option ℝ
  | .const r => some r
  | .var => some x
  | .thefunc a => f (val a)
  | .unary op a => op.evalPartial (val a)
  | .binary op l r => op.evalPartial (val l) (val r)

@[simp]
theorem evalWith_const {n : ℕ} (f : ℝ → Option ℝ) (x : ℝ) (val : Fin n → ℝ) (r : ℝ) :
    (const r).evalWith f x val = some r := by rw [evalWith]

@[simp]
theorem evalWith_var {n : ℕ} (f : ℝ → Option ℝ) (x : ℝ) (val : Fin n → ℝ) :
    var.evalWith f x val = some x := by rw [evalWith]

@[simp]
theorem evalWith_thefunc {n : ℕ} (f : ℝ → Option ℝ) (x : ℝ) (val : Fin n → ℝ) (a : Fin n) :
    (thefunc a).evalWith f x val = f (val a) := by rw [evalWith]

@[simp]
theorem evalWith_unary {n : ℕ} (f : ℝ → Option ℝ) (x : ℝ) (val : Fin n → ℝ)
    (op : UnaryOp) (a : Fin n) :
    (unary op a).evalWith f x val = op.evalPartial (val a) := by rw [evalWith]

@[simp]
theorem evalWith_binary {n : ℕ} (f : ℝ → Option ℝ) (x : ℝ) (val : Fin n → ℝ)
    (op : BinaryOp) (l r : Fin n) :
    (binary op l r).evalWith f x val = op.evalPartial (val l) (val r) := by rw [evalWith]

theorem evalWith_map {m n : ℕ} (f : ℝ → Option ℝ) (x : ℝ) (g : Fin m → Fin n)
    (val : Fin n → ℝ) (nd : ENode m) :
    (nd.map g).evalWith f x val = nd.evalWith f x (fun a ↦ val (g a)) := by
  cases nd <;> simp

/-- Two e-nodes are congruent modulo a partition `p` when they share the same operator and
have `p`-equivalent child e-classes. -/
def SameShapeEquiv {n : ℕ} (p : Partition n) : ENode n → ENode n → Prop
  | .const r₁, .const r₂ => r₁ = r₂
  | .var, .var => True
  | .thefunc a₁, .thefunc a₂ => p.rel a₁ a₂ = true
  | .unary op₁ a₁, .unary op₂ a₂ => op₁ = op₂ ∧ p.rel a₁ a₂ = true
  | .binary op₁ l₁ r₁, .binary op₂ l₂ r₂ =>
      op₁ = op₂ ∧ p.rel l₁ l₂ = true ∧ p.rel r₁ r₂ = true
  | _, _ => False

/-- Congruent e-nodes evaluate identically under any partition-respecting valuation. -/
theorem evalWith_eq_of_sameShapeEquiv {n : ℕ} {p : Partition n} {f : ℝ → Option ℝ} {x : ℝ}
    {val : Fin n → ℝ} (hval : ∀ a b, p.rel a b = true → val a = val b)
    {nd₁ nd₂ : ENode n} (h : SameShapeEquiv p nd₁ nd₂) :
    nd₁.evalWith f x val = nd₂.evalWith f x val := by
  cases nd₁ <;> cases nd₂ <;> simp only [SameShapeEquiv] at h
  · subst h; rfl
  · rfl
  · rw [evalWith_thefunc, evalWith_thefunc, hval _ _ h]
  · rcases h with ⟨rfl, ha⟩
    rw [evalWith_unary, evalWith_unary, hval _ _ ha]
  · rcases h with ⟨rfl, hl, hr⟩
    rw [evalWith_binary, evalWith_binary, hval _ _ hl, hval _ _ hr]

end ENode

/-- A finite e-graph backed by `Cslib.DataStructure.DisjointSet.Partition` (`main.tex:402-407`,
`501-554`): `numClasses` e-class identifiers partitioned by `uf`, together with a finite list
of `(eclass, enode)` memberships `nodes`. -/
@[ext]
structure EGraph where
  /-- Number of allocated e-classes. -/
  numClasses : ℕ
  /-- Equivalence-class partition maintained by union-find. -/
  uf : Partition numClasses
  /-- E-nodes belonging to e-classes in this e-graph. -/
  nodes : List (Fin numClasses × ENode numClasses)

namespace EGraph

/-- The empty e-graph with `0` e-classes and no e-nodes. -/
@[expose]
def empty : EGraph where
  numClasses := 0
  uf := Partition.discrete 0
  nodes := []

/-- E-class equivalence in `G` (`G.uf.rel c₁ c₂ = true`). -/
def Equiv (G : EGraph) (c₁ c₂ : Fin G.numClasses) : Prop :=
  G.uf.rel c₁ c₂ = true

theorem equiv_iff (G : EGraph) (c₁ c₂ : Fin G.numClasses) :
    G.Equiv c₁ c₂ ↔ G.uf.rel c₁ c₂ = true := Iff.rfl

theorem equiv_refl (G : EGraph) (c : Fin G.numClasses) : G.Equiv c c :=
  G.uf.refl c

theorem Equiv.symm {G : EGraph} {c₁ c₂ : Fin G.numClasses} (h : G.Equiv c₁ c₂) :
    G.Equiv c₂ c₁ :=
  G.uf.symm h

theorem Equiv.trans {G : EGraph} {c₁ c₂ c₃ : Fin G.numClasses}
    (h₁ : G.Equiv c₁ c₂) (h₂ : G.Equiv c₂ c₃) : G.Equiv c₁ c₃ :=
  G.uf.trans h₁ h₂

/-- The e-graph congruence invariant: any two e-nodes with the same operator and equivalent
child e-classes live in equivalent e-classes. -/
def IsCongruent (G : EGraph) : Prop :=
  ∀ c₁ n₁ c₂ n₂, (c₁, n₁) ∈ G.nodes → (c₂, n₂) ∈ G.nodes →
    ENode.SameShapeEquiv G.uf n₁ n₂ → G.Equiv c₁ c₂

/-- Term representation in an e-graph: `G.Represents c e` holds when e-class `c` represents
expression `e` via its e-nodes modulo `G.Equiv`. -/
inductive Represents (G : EGraph) : Fin G.numClasses → Expr → Prop
  | const {c c' : Fin G.numClasses} {r : ℝ} :
      (c', .const r) ∈ G.nodes → G.Equiv c c' → Represents G c (.const r)
  | var {c c' : Fin G.numClasses} :
      (c', .var) ∈ G.nodes → G.Equiv c c' → Represents G c .var
  | thefunc {c c' a : Fin G.numClasses} {e : Expr} :
      (c', .thefunc a) ∈ G.nodes → G.Equiv c c' → Represents G a e →
      Represents G c (.thefunc e)
  | unary {c c' a : Fin G.numClasses} {op : UnaryOp} {e : Expr} :
      (c', .unary op a) ∈ G.nodes → G.Equiv c c' → Represents G a e →
      Represents G c (.unary op e)
  | binary {c c' l r : Fin G.numClasses} {op : BinaryOp} {e₁ e₂ : Expr} :
      (c', .binary op l r) ∈ G.nodes → G.Equiv c c' →
      Represents G l e₁ → Represents G r e₂ → Represents G c (.binary op e₁ e₂)

/-- Representation is invariant under e-class equivalence. -/
theorem Represents.of_equiv {G : EGraph} {c₁ c₂ : Fin G.numClasses} {e : Expr}
    (heq : G.Equiv c₁ c₂) (h : G.Represents c₂ e) : G.Represents c₁ e := by
  cases h with
  | const hn he => exact .const hn (heq.trans he)
  | var hn he => exact .var hn (heq.trans he)
  | thefunc hn he ha => exact .thefunc hn (heq.trans he) ha
  | unary hn he ha => exact .unary hn (heq.trans he) ha
  | binary hn he hl hr => exact .binary hn (heq.trans he) hl hr

/-- In a congruent e-graph, any two e-classes representing the same expression are equivalent. -/
theorem IsCongruent.equiv_of_represents {G : EGraph} (hcong : G.IsCongruent)
    {e : Expr} {c₁ c₂ : Fin G.numClasses}
    (h₁ : G.Represents c₁ e) (h₂ : G.Represents c₂ e) : G.Equiv c₁ c₂ := by
  induction e generalizing c₁ c₂ with
  | const r =>
      cases h₁ with
      | const hn₁ he₁ =>
          cases h₂ with
          | const hn₂ he₂ => exact he₁.trans ((hcong _ _ _ _ hn₁ hn₂ rfl).trans he₂.symm)
  | var =>
      cases h₁ with
      | var hn₁ he₁ =>
          cases h₂ with
          | var hn₂ he₂ => exact he₁.trans ((hcong _ _ _ _ hn₁ hn₂ trivial).trans he₂.symm)
  | thefunc arg ih =>
      cases h₁ with
      | thefunc hn₁ he₁ ha₁ =>
          cases h₂ with
          | thefunc hn₂ he₂ ha₂ =>
              exact he₁.trans ((hcong _ _ _ _ hn₁ hn₂ (ih ha₁ ha₂)).trans he₂.symm)
  | unary op arg ih =>
      cases h₁ with
      | unary hn₁ he₁ ha₁ =>
          cases h₂ with
          | unary hn₂ he₂ ha₂ =>
              exact he₁.trans ((hcong _ _ _ _ hn₁ hn₂ ⟨rfl, ih ha₁ ha₂⟩).trans he₂.symm)
  | binary op l r ihl ihr =>
      cases h₁ with
      | binary hn₁ he₁ hl₁ hr₁ =>
          cases h₂ with
          | binary hn₂ he₂ hl₂ hr₂ =>
              exact he₁.trans
                ((hcong _ _ _ _ hn₁ hn₂ ⟨rfl, ihl hl₁ hl₂, ihr hr₁ hr₂⟩).trans he₂.symm)

/-- A semantic model of an e-graph `G` over domain `D` under interpretation `f` for `thefunc`:
every e-class `c` has a real value `val c x` for each `x ∈ D`, equivalent e-classes agree on
`D`, and every e-node in class `c` is defined on `D` and evaluates to `val c x`
(`main.tex:462-468`). -/
def IsSemanticModel (G : EGraph) (f : ℝ → Option ℝ) (D : Set ℝ)
    (val : Fin G.numClasses → ℝ → ℝ) : Prop :=
  (∀ c₁ c₂, G.Equiv c₁ c₂ → ∀ x ∈ D, val c₁ x = val c₂ x) ∧
  (∀ c nd, (c, nd) ∈ G.nodes → ∀ x ∈ D, nd.evalWith f x (fun a ↦ val a x) = some (val c x))

/-- Existence of a semantic model of `G` on domain `D` under `f`. -/
def HasSemanticModel (G : EGraph) (f : ℝ → Option ℝ) (D : Set ℝ) : Prop :=
  ∃ val, G.IsSemanticModel f D val

theorem isSemanticModel_iff (G : EGraph) (f : ℝ → Option ℝ) (D : Set ℝ)
    (val : Fin G.numClasses → ℝ → ℝ) :
    G.IsSemanticModel f D val ↔
      (∀ c₁ c₂, G.Equiv c₁ c₂ → ∀ x ∈ D, val c₁ x = val c₂ x) ∧
      (∀ c nd, (c, nd) ∈ G.nodes → ∀ x ∈ D,
        nd.evalWith f x (fun a ↦ val a x) = some (val c x)) :=
  Iff.rfl

theorem hasSemanticModel_iff (G : EGraph) (f : ℝ → Option ℝ) (D : Set ℝ) :
    G.HasSemanticModel f D ↔ ∃ val, G.IsSemanticModel f D val :=
  Iff.rfl

/-- Every expression represented in an e-class of a semantically valid e-graph is defined at
every `x ∈ D` and evaluates to the e-class's semantic value (`main.tex:462-468`). -/
theorem IsSemanticModel.evalPartial_of_represents {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    {c : Fin G.numClasses} {e : Expr} (hrep : G.Represents c e) {x : ℝ} (hx : x ∈ D) :
    e.evalPartial f x = some (val c x) := by
  induction hrep with
  | const hn he =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ he x hx
      simp only [ENode.evalWith_const, Option.some.injEq] at h1
      rw [Expr.evalPartial_const]
      exact congrArg some (h1.trans h2.symm)
  | var hn he =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ he x hx
      simp only [ENode.evalWith_var, Option.some.injEq] at h1
      rw [Expr.evalPartial_var]
      exact congrArg some (h1.trans h2.symm)
  | thefunc hn he _ ih =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ he x hx
      simp only [ENode.evalWith_thefunc] at h1
      rw [Expr.evalPartial_thefunc, ih, Option.bind_some, h1, h2]
  | unary hn he _ ih =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ he x hx
      simp only [ENode.evalWith_unary] at h1
      rw [Expr.evalPartial_unary, ih, Option.bind_some, h1, h2]
  | binary hn he _ _ ihl ihr =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ he x hx
      simp only [ENode.evalWith_binary] at h1
      rw [Expr.evalPartial_binary, ihl, Option.bind_some, ihr, Option.bind_some, h1, h2]

/-- In a semantically valid e-graph on domain `D`, every represented expression is defined at
every point of `D`. -/
theorem HasSemanticModel.dom_subset_of_represents {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    (hmod : G.HasSemanticModel f D) {c : Fin G.numClasses} {e : Expr} (hrep : G.Represents c e) :
    D ⊆ e.dom f := by
  rcases hmod with ⟨val, hval⟩
  intro x hx
  rw [Expr.mem_dom_iff]
  exact ⟨val c x, hval.evalPartial_of_represents hrep hx⟩

/-- In a semantically valid e-graph on a nonempty domain `D`, distinct constants can never
live in equivalent e-classes (`main.tex:447-449`). -/
theorem HasSemanticModel.not_equiv_distinct_consts {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    (hmod : G.HasSemanticModel f D) (hD : D.Nonempty)
    {c₁ c₂ : Fin G.numClasses} {r₁ r₂ : ℝ} (hr : r₁ ≠ r₂)
    (h₁ : G.Represents c₁ (.const r₁)) (h₂ : G.Represents c₂ (.const r₂)) :
    ¬ G.Equiv c₁ c₂ := by
  intro heq
  rcases hmod with ⟨val, hval⟩
  rcases hD with ⟨x, hx⟩
  have hv₁ := hval.evalPartial_of_represents h₁ hx
  have hv₂ := hval.evalPartial_of_represents h₂ hx
  simp only [Expr.evalPartial_const, Option.some.injEq] at hv₁ hv₂
  have hce := hval.1 c₁ c₂ heq x hx
  exact hr (hv₁.trans (hce.trans hv₂.symm))

/-! ### E-Graph Extensions, Node Insertion, Merging, and Congruence Closure -/

/-- Structural monotonicity of an e-graph embedding `emb : Fin G.numClasses → Fin G'.numClasses`:
all old equivalences and e-nodes are preserved. -/
def ExtPreserves (G G' : EGraph) (emb : Fin G.numClasses → Fin G'.numClasses) : Prop :=
  (∀ c₁ c₂, G.Equiv c₁ c₂ → G'.Equiv (emb c₁) (emb c₂)) ∧
  (∀ c nd, (c, nd) ∈ G.nodes → (emb c, nd.map emb) ∈ G'.nodes)

theorem ExtPreserves.equiv {G G' : EGraph} {emb : Fin G.numClasses → Fin G'.numClasses}
    (h : ExtPreserves G G' emb) {c₁ c₂ : Fin G.numClasses} (heq : G.Equiv c₁ c₂) :
    G'.Equiv (emb c₁) (emb c₂) :=
  h.1 c₁ c₂ heq

theorem ExtPreserves.mem_nodes {G G' : EGraph} {emb : Fin G.numClasses → Fin G'.numClasses}
    (h : ExtPreserves G G' emb) {c : Fin G.numClasses} {nd : ENode G.numClasses}
    (hn : (c, nd) ∈ G.nodes) :
    (emb c, nd.map emb) ∈ G'.nodes :=
  h.2 c nd hn

theorem ExtPreserves.refl (G : EGraph) : ExtPreserves G G id := by
  refine ⟨fun _ _ h ↦ h, fun c nd h ↦ ?_⟩
  simpa using h

theorem ExtPreserves.comp {G₁ G₂ G₃ : EGraph}
    {emb₁ : Fin G₁.numClasses → Fin G₂.numClasses}
    {emb₂ : Fin G₂.numClasses → Fin G₃.numClasses}
    (h₁ : ExtPreserves G₁ G₂ emb₁) (h₂ : ExtPreserves G₂ G₃ emb₂) :
    ExtPreserves G₁ G₃ (emb₂ ∘ emb₁) := by
  refine ⟨fun c₁ c₂ heq ↦ h₂.1 _ _ (h₁.1 c₁ c₂ heq), fun c nd hn ↦ ?_⟩
  have hstep := h₂.2 _ _ (h₁.2 c nd hn)
  simpa [ENode.map_comp] using hstep

/-- Structural extensions preserve all represented expressions. -/
theorem ExtPreserves.represents {G G' : EGraph}
    {emb : Fin G.numClasses → Fin G'.numClasses}
    (hpres : ExtPreserves G G' emb) {c : Fin G.numClasses} {e : Expr}
    (hrep : G.Represents c e) : G'.Represents (emb c) e := by
  induction hrep with
  | const hn he => exact .const (hpres.2 _ _ hn) (hpres.1 _ _ he)
  | var hn he => exact .var (hpres.2 _ _ hn) (hpres.1 _ _ he)
  | thefunc hn he _ ih => exact .thefunc (hpres.2 _ _ hn) (hpres.1 _ _ he) ih
  | unary hn he _ ih => exact .unary (hpres.2 _ _ hn) (hpres.1 _ _ he) ih
  | binary hn he _ _ ihl ihr => exact .binary (hpres.2 _ _ hn) (hpres.1 _ _ he) ihl ihr

/-- Result of extending an e-graph `G` with new e-classes and returning a root e-class ID
together with an embedding of all existing e-classes. -/
structure Extension (G : EGraph) where
  /-- Resulting extended e-graph. -/
  graph : EGraph
  /-- Designated root e-class in `graph`. -/
  root : Fin graph.numClasses
  /-- Embedding of `G`'s e-class IDs into `graph`. -/
  embed : Fin G.numClasses → Fin graph.numClasses

/-- Allocate a fresh e-class `Fin.last G.numClasses` holding e-node `nd`. -/
@[expose]
def addNode (G : EGraph) (nd : ENode G.numClasses) : EGraph where
  numClasses := G.numClasses + 1
  uf := extendPartition G.uf
  nodes :=
    (Fin.last G.numClasses, nd.map Fin.castSucc) ::
      G.nodes.map (fun p ↦ (p.1.castSucc, p.2.map Fin.castSucc))

theorem addNode_numClasses (G : EGraph) (nd : ENode G.numClasses) :
    (G.addNode nd).numClasses = G.numClasses + 1 := rfl

theorem extPreserves_addNode (G : EGraph) (nd : ENode G.numClasses) :
    ExtPreserves G (G.addNode nd) Fin.castSucc := by
  refine ⟨?_, ?_⟩
  · intro c₁ c₂ heq
    change (extendPartition G.uf).rel c₁.castSucc c₂.castSucc = true
    rw [extendPartition_rel_castSucc]
    exact heq
  · intro c n hn
    change (c.castSucc, n.map Fin.castSucc) ∈
      (Fin.last G.numClasses, nd.map Fin.castSucc) ::
        G.nodes.map (fun p ↦ (p.1.castSucc, p.2.map Fin.castSucc))
    exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(c, n), hn, rfl⟩)

theorem mem_nodes_addNode_head (G : EGraph) (nd : ENode G.numClasses) :
    (Fin.last G.numClasses, nd.map Fin.castSucc) ∈ (G.addNode nd).nodes :=
  List.mem_cons_self ..

/-- Adding an e-node that is well-defined on `D` under `val` extends the semantic model to
the fresh e-class `Fin.last G.numClasses`. -/
theorem IsSemanticModel.addNode {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    (nd : ENode G.numClasses) (v : ℝ → ℝ)
    (hv : ∀ x ∈ D, nd.evalWith f x (fun a ↦ val a x) = some (v x)) :
    (G.addNode nd).IsSemanticModel f D (Fin.lastCases v val) := by
  unfold IsSemanticModel Equiv EGraph.addNode
  dsimp only
  refine ⟨?_, ?_⟩
  · intro c₁ c₂
    refine Fin.lastCases ?_ (fun a₁ ↦ ?_) c₁ <;> refine Fin.lastCases ?_ (fun a₂ ↦ ?_) c₂
    · intro _ _ _; rfl
    · intro heq _ _
      rw [extendPartition_rel_last_iff] at heq
      exact (Fin.castSucc_ne_last a₂ heq).elim
    · intro heq _ _
      have hsym := (extendPartition G.uf).symm heq
      rw [extendPartition_rel_last_iff] at hsym
      exact (Fin.castSucc_ne_last a₁ hsym).elim
    · intro heq x hx
      rw [extendPartition_rel_castSucc] at heq
      simp only [Fin.lastCases_castSucc]
      exact hmod.1 a₁ a₂ heq x hx
  · intro c n hn x hx
    rcases List.mem_cons.mp hn with hhead | htail
    · rcases Prod.mk.inj hhead with ⟨rfl, rfl⟩
      rw [ENode.evalWith_map]
      simpa only [Fin.lastCases_castSucc, Fin.lastCases_last] using hv x hx
    · rcases List.mem_map.mp htail with ⟨⟨c₀, n₀⟩, hmem, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [ENode.evalWith_map]
      simpa only [Fin.lastCases_castSucc] using hmod.2 c₀ n₀ hmem x hx

/-- Merge two e-classes in `G` via `Cslib.DataStructure.DisjointSet.Partition.merge`. -/
@[expose]
def merge (G : EGraph) (c₁ c₂ : Fin G.numClasses) : EGraph where
  numClasses := G.numClasses
  uf := G.uf.merge c₁ c₂
  nodes := G.nodes

theorem extPreserves_merge (G : EGraph) (c₁ c₂ : Fin G.numClasses) :
    ExtPreserves G (G.merge c₁ c₂) id := by
  unfold ExtPreserves Equiv merge
  dsimp only
  refine ⟨fun a b h ↦ ?_, fun c nd hn ↦ by simpa using hn⟩
  rw [Partition.rel_merge_eq_true]
  exact Or.inl h

theorem merge_equiv_self (G : EGraph) (c₁ c₂ : Fin G.numClasses) :
    (G.merge c₁ c₂).Equiv c₁ c₂ := by
  unfold Equiv merge
  dsimp only
  rw [Partition.rel_merge_eq_true]
  exact Or.inr (Or.inl ⟨G.uf.refl c₁, G.uf.refl c₂⟩)

/-- Merging two e-classes that agree on `D` under `val` preserves `IsSemanticModel` with the
exact same valuation `val`. -/
theorem IsSemanticModel.merge {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    {c₁ c₂ : Fin G.numClasses} (hval : ∀ x ∈ D, val c₁ x = val c₂ x) :
    (G.merge c₁ c₂).IsSemanticModel f D val := by
  unfold IsSemanticModel Equiv EGraph.merge
  dsimp only
  refine ⟨?_, hmod.2⟩
  intro a b hab x hx
  rw [Partition.rel_merge_eq_true] at hab
  rcases hab with h | ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact hmod.1 a b h x hx
  · exact (hmod.1 a c₁ ha x hx).trans ((hval x hx).trans (hmod.1 c₂ b hb x hx))
  · exact (hmod.1 a c₂ ha x hx).trans ((hval x hx).symm.trans (hmod.1 c₁ b hb x hx))

/-- Terminating congruence-closure fixed point on a `Partition n` given node list `nodes`,
decreasing `uf.numComponents` strictly on every merge via
`Cslib.DataStructure.DisjointSet.Partition.numComponents_merge_of_not_rel`. -/
noncomputable def rebuildPartition (n : ℕ) (nodes : List (Fin n × ENode n))
    (uf : Partition n) : Partition n := by
  classical
  exact
    if h : ∃ p₁ ∈ nodes, ∃ p₂ ∈ nodes,
        ENode.SameShapeEquiv uf p₁.2 p₂.2 ∧ uf.rel p₁.1 p₂.1 = false then
      let p₁ := h.choose
      let h₁ := h.choose_spec
      let p₂ := h₁.2.choose
      rebuildPartition n nodes (uf.merge p₁.1 p₂.1)
    else uf
termination_by uf.numComponents
decreasing_by
  have hne : uf.rel h.choose.1 h.choose_spec.2.choose.1 = false :=
    h.choose_spec.2.choose_spec.2.2
  have hdec := Partition.numComponents_merge_of_not_rel hne
  omega

private theorem rebuildPartition_spec (n : ℕ) (nodes : List (Fin n × ENode n)) :
    ∀ (k : ℕ) (uf : Partition n),
      uf.numComponents = k →
      (∀ a b, uf.rel a b = true → (rebuildPartition n nodes uf).rel a b = true) ∧
      (∀ p₁ ∈ nodes, ∀ p₂ ∈ nodes,
        ENode.SameShapeEquiv (rebuildPartition n nodes uf) p₁.2 p₂.2 →
        (rebuildPartition n nodes uf).rel p₁.1 p₂.1 = true) ∧
      (∀ (f : ℝ → Option ℝ) (D : Set ℝ) (val : Fin n → ℝ → ℝ),
        (∀ c₁ c₂, uf.rel c₁ c₂ = true → ∀ x ∈ D, val c₁ x = val c₂ x) →
        (∀ c nd, (c, nd) ∈ nodes → ∀ x ∈ D,
          nd.evalWith f x (fun a ↦ val a x) = some (val c x)) →
        ∀ c₁ c₂, (rebuildPartition n nodes uf).rel c₁ c₂ = true →
          ∀ x ∈ D, val c₁ x = val c₂ x) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro uf hk
      rw [rebuildPartition]
      split_ifs with h
      · set p₁ := h.choose
        have hp₁ : p₁ ∈ nodes := h.choose_spec.1
        set p₂ := h.choose_spec.2.choose
        have hp₂ : p₂ ∈ nodes := h.choose_spec.2.choose_spec.1
        have hshape : ENode.SameShapeEquiv uf p₁.2 p₂.2 := h.choose_spec.2.choose_spec.2.1
        have hne : uf.rel p₁.1 p₂.1 = false := h.choose_spec.2.choose_spec.2.2
        have hlt : (uf.merge p₁.1 p₂.1).numComponents < k := by
          have hdec := Partition.numComponents_merge_of_not_rel hne
          omega
        rcases ih _ hlt (uf.merge p₁.1 p₂.1) rfl with ⟨hmono, hcong, hsem⟩
        refine ⟨?_, hcong, ?_⟩
        · intro a b hab
          apply hmono
          rw [Partition.rel_merge_eq_true]
          exact Or.inl hab
        · intro f D val hEq hNodes
          have hpair : ∀ x ∈ D, val p₁.1 x = val p₂.1 x := by
            intro x hx
            have hv₁ := hNodes p₁.1 p₁.2 hp₁ x hx
            have hv₂ := hNodes p₂.1 p₂.2 hp₂ x hx
            have hev := ENode.evalWith_eq_of_sameShapeEquiv
              (f := f) (x := x) (val := fun a ↦ val a x)
              (fun a b hab ↦ hEq a b hab x hx) hshape
            exact Option.some.inj (hv₁.symm.trans (hev.trans hv₂))
          apply hsem f D val _ hNodes
          intro a b hab x hx
          rw [Partition.rel_merge_eq_true] at hab
          rcases hab with h0 | ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact hEq a b h0 x hx
          · exact (hEq a p₁.1 ha x hx).trans ((hpair x hx).trans (hEq p₂.1 b hb x hx))
          · exact (hEq a p₂.1 ha x hx).trans ((hpair x hx).symm.trans (hEq p₁.1 b hb x hx))
      · refine ⟨fun _ _ hab ↦ hab, ?_, fun _ _ _ hEq _ ↦ hEq⟩
        intro p₁ hp₁ p₂ hp₂ hshape
        cases hrel : uf.rel p₁.1 p₂.1
        · exact (h ⟨p₁, hp₁, p₂, hp₂, hshape, hrel⟩).elim
        · rfl

/-- Restore the e-graph congruence invariant by merging all congruent e-class pairs to a
fixed point. -/
@[expose]
noncomputable def rebuild (G : EGraph) : EGraph where
  numClasses := G.numClasses
  uf := rebuildPartition G.numClasses G.nodes G.uf
  nodes := G.nodes

theorem extPreserves_rebuild (G : EGraph) : ExtPreserves G G.rebuild id := by
  dsimp only [ExtPreserves, Equiv, rebuild]
  refine ⟨?_, fun c nd hn ↦ by simpa using hn⟩
  intro a b hab
  exact (rebuildPartition_spec G.numClasses G.nodes G.uf.numComponents G.uf rfl).1 a b hab

/-- Rebuilding always establishes the e-graph congruence invariant `IsCongruent`. -/
theorem isCongruent_rebuild (G : EGraph) : G.rebuild.IsCongruent := by
  intro c₁ n₁ c₂ n₂ h₁ h₂ hshape
  exact (rebuildPartition_spec G.numClasses G.nodes G.uf.numComponents G.uf rfl).2.1
    (c₁, n₁) h₁ (c₂, n₂) h₂ hshape

/-- Rebuilding preserves any semantic model `val` of `G` on domain `D`. -/
theorem IsSemanticModel.rebuild {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val) :
    G.rebuild.IsSemanticModel f D val :=
  ⟨(rebuildPartition_spec G.numClasses G.nodes G.uf.numComponents G.uf rfl).2.2
      f D val hmod.1 hmod.2, hmod.2⟩

/-! ### Inserting Expressions, Lists of Expressions, and Patterns -/

/-- Insert an expression `e` recursively into e-graph `G`, allocating fresh e-classes for
every subexpression and returning the root e-class plus the old-to-new embedding. -/
def addExpr (G : EGraph) : Expr → Extension G
  | .const r =>
      { graph := G.addNode (.const r)
        root := Fin.last G.numClasses
        embed := Fin.castSucc }
  | .var =>
      { graph := G.addNode .var
        root := Fin.last G.numClasses
        embed := Fin.castSucc }
  | .thefunc arg =>
      let ext := G.addExpr arg
      { graph := ext.graph.addNode (.thefunc ext.root)
        root := Fin.last ext.graph.numClasses
        embed := fun c ↦ (ext.embed c).castSucc }
  | .unary op arg =>
      let ext := G.addExpr arg
      { graph := ext.graph.addNode (.unary op ext.root)
        root := Fin.last ext.graph.numClasses
        embed := fun c ↦ (ext.embed c).castSucc }
  | .binary op l r =>
      let ext₁ := G.addExpr l
      let ext₂ := ext₁.graph.addExpr r
      let lRoot := ext₂.embed ext₁.root
      { graph := ext₂.graph.addNode (.binary op lRoot ext₂.root)
        root := Fin.last ext₂.graph.numClasses
        embed := fun c ↦ (ext₂.embed (ext₁.embed c)).castSucc }

theorem extPreserves_addExpr (G : EGraph) (e : Expr) :
    ExtPreserves G (G.addExpr e).graph (G.addExpr e).embed := by
  induction e generalizing G with
  | const r => exact extPreserves_addNode G (.const r)
  | var => exact extPreserves_addNode G .var
  | thefunc arg ih =>
      exact (ih G).comp (extPreserves_addNode _ _)
  | unary op arg ih =>
      exact (ih G).comp (extPreserves_addNode _ _)
  | binary op l r ihl ihr =>
      exact ((ihl G).comp (ihr _)).comp (extPreserves_addNode _ _)

/-- The root returned by `G.addExpr e` represents `e`. -/
theorem represents_addExpr (G : EGraph) (e : Expr) :
    (G.addExpr e).graph.Represents (G.addExpr e).root e := by
  induction e generalizing G with
  | const r =>
      exact .const (mem_nodes_addNode_head G (.const r)) (equiv_refl _ _)
  | var =>
      exact .var (mem_nodes_addNode_head G .var) (equiv_refl _ _)
  | thefunc arg ih =>
      exact .thefunc (mem_nodes_addNode_head _ _) (equiv_refl _ _)
        ((extPreserves_addNode _ _).represents (ih G))
  | unary op arg ih =>
      exact .unary (mem_nodes_addNode_head _ _) (equiv_refl _ _)
        ((extPreserves_addNode _ _).represents (ih G))
  | binary op l r ihl ihr =>
      dsimp only [addExpr]
      let ext₁ := G.addExpr l
      let ext₂ := ext₁.graph.addExpr r
      let nd : ENode ext₂.graph.numClasses := .binary op (ext₂.embed ext₁.root) ext₂.root
      have hl := ((extPreserves_addExpr ext₁.graph r).comp
        (extPreserves_addNode ext₂.graph nd)).represents (ihl G)
      have hr := (extPreserves_addNode ext₂.graph nd).represents (ihr ext₁.graph)
      exact .binary (mem_nodes_addNode_head ext₂.graph nd) (equiv_refl _ _) hl hr

/-- Inserting an expression `e` that is defined everywhere on `D` (`D ⊆ e.dom f`) extends
any semantic model `val` of `G` on `D` so that `ext.root` evaluates to `e` on `D`
(`main.tex:465-468`). -/
theorem IsSemanticModel.addExpr {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    {e : Expr} (hdom : D ⊆ e.dom f) :
    ∃ val' : Fin (G.addExpr e).graph.numClasses → ℝ → ℝ,
      (G.addExpr e).graph.IsSemanticModel f D val' ∧
      (∀ c x, val' ((G.addExpr e).embed c) x = val c x) ∧
      (∀ x ∈ D, e.evalPartial f x = some (val' (G.addExpr e).root x)) := by
  induction e generalizing G with
  | const r =>
      simp only [EGraph.addExpr]
      refine ⟨Fin.lastCases (fun _ ↦ r) val, ?_, fun c x ↦ by simp, fun x _ ↦ by simp⟩
      exact hmod.addNode (.const r) (fun _ ↦ r) (fun _ _ ↦ rfl)
  | var =>
      simp only [EGraph.addExpr]
      refine ⟨Fin.lastCases (fun x ↦ x) val, ?_, fun c x ↦ by simp, fun x _ ↦ by simp⟩
      exact hmod.addNode .var (fun x ↦ x) (fun _ _ ↦ rfl)
  | thefunc arg ih =>
      simp only [EGraph.addExpr]
      have hargDom : D ⊆ arg.dom f := by
        intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        rw [Expr.evalPartial_thefunc, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨v, hv, _⟩
        exact Expr.mem_dom_iff.mpr ⟨v, hv⟩
      rcases ih hmod hargDom with ⟨val₁, hmod₁, hext₁, heval₁⟩
      let v : ℝ → ℝ := fun x ↦ ((Expr.thefunc arg).evalPartial f x).getD 0
      have hv : ∀ x ∈ D,
          (ENode.thefunc (G.addExpr arg).root).evalWith f x (fun a ↦ val₁ a x) = some (v x) := by
        intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        have hfv : f (val₁ (G.addExpr arg).root x) = some w := by
          rw [Expr.evalPartial_thefunc, heval₁ x hx, Option.bind_some] at hw
          exact hw
        simp only [ENode.evalWith_thefunc, hfv, v, hw, Option.getD_some]
      refine ⟨Fin.lastCases v val₁, hmod₁.addNode _ v hv, ?_, ?_⟩
      · intro c x
        simp only [Fin.lastCases_castSucc, hext₁]
      · intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        simp only [Fin.lastCases_last, v, hw, Option.getD_some]
  | unary op arg ih =>
      simp only [EGraph.addExpr]
      have hargDom : D ⊆ arg.dom f := by
        intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        rw [Expr.evalPartial_unary, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨v, hv, _⟩
        exact Expr.mem_dom_iff.mpr ⟨v, hv⟩
      rcases ih hmod hargDom with ⟨val₁, hmod₁, hext₁, heval₁⟩
      let v : ℝ → ℝ := fun x ↦ ((Expr.unary op arg).evalPartial f x).getD 0
      have hv : ∀ x ∈ D,
          (ENode.unary op (G.addExpr arg).root).evalWith f x (fun a ↦ val₁ a x) =
            some (v x) := by
        intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        have hop : op.evalPartial (val₁ (G.addExpr arg).root x) = some w := by
          rw [Expr.evalPartial_unary, heval₁ x hx, Option.bind_some] at hw
          exact hw
        simp only [ENode.evalWith_unary, hop, v, hw, Option.getD_some]
      refine ⟨Fin.lastCases v val₁, hmod₁.addNode _ v hv, ?_, ?_⟩
      · intro c x
        simp only [Fin.lastCases_castSucc, hext₁]
      · intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        simp only [Fin.lastCases_last, v, hw, Option.getD_some]
  | binary op l r ihl ihr =>
      simp only [EGraph.addExpr]
      have hlDom : D ⊆ l.dom f := by
        intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        rw [Expr.evalPartial_binary, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨a, ha, _⟩
        exact Expr.mem_dom_iff.mpr ⟨a, ha⟩
      have hrDom : D ⊆ r.dom f := by
        intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        simp only [Expr.evalPartial_binary, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨_, _, b, hb, _⟩
        exact Expr.mem_dom_iff.mpr ⟨b, hb⟩
      rcases ihl hmod hlDom with ⟨val₁, hmod₁, hext₁, heval₁⟩
      rcases ihr hmod₁ hrDom with ⟨val₂, hmod₂, hext₂, heval₂⟩
      let v : ℝ → ℝ := fun x ↦ ((Expr.binary op l r).evalPartial f x).getD 0
      have hv : ∀ x ∈ D,
          (ENode.binary op ((G.addExpr l).graph.addExpr r |>.embed (G.addExpr l).root)
              ((G.addExpr l).graph.addExpr r).root).evalWith f x (fun a ↦ val₂ a x) =
            some (v x) := by
        intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        have hop : op.evalPartial
            (val₂ (((G.addExpr l).graph.addExpr r).embed (G.addExpr l).root) x)
            (val₂ ((G.addExpr l).graph.addExpr r).root x) = some w := by
          rw [hext₂, Expr.evalPartial_binary] at *
          rw [heval₁ x hx, Option.bind_some, heval₂ x hx, Option.bind_some] at hw
          exact hw
        simp only [ENode.evalWith_binary, hop, v, hw, Option.getD_some]
      refine ⟨Fin.lastCases v val₂, hmod₂.addNode _ v hv, ?_, ?_⟩
      · intro c x
        simp only [Fin.lastCases_castSucc, hext₂, hext₁]
      · intro x hx
        rcases Expr.mem_dom_iff.mp (hdom hx) with ⟨w, hw⟩
        simp only [Fin.lastCases_last, v, hw, Option.getD_some]

/-- The empty e-graph is trivially a semantic model for any `f` and `D`. -/
theorem isSemanticModel_empty (f : ℝ → Option ℝ) (D : Set ℝ) :
    EGraph.empty.IsSemanticModel f D (fun c ↦ Fin.elim0 c) :=
  ⟨fun c _ _ _ _ ↦ Fin.elim0 c, fun c _ _ _ _ ↦ Fin.elim0 c⟩

/-- Initializing an e-graph from an expression `e₀` yields a semantically valid e-graph on
`e₀.dom f` whose root represents `e₀`. -/
theorem ofExpr_semantic_model (f : ℝ → Option ℝ) (e₀ : Expr) :
    ∃ val : Fin (EGraph.empty.addExpr e₀).graph.numClasses → ℝ → ℝ,
      (EGraph.empty.addExpr e₀).graph.IsSemanticModel f (e₀.dom f) val ∧
      (∀ x ∈ e₀.dom f, e₀.evalPartial f x = some (val (EGraph.empty.addExpr e₀).root x)) := by
  rcases (isSemanticModel_empty f (e₀.dom f)).addExpr (Set.Subset.refl _) with
    ⟨val', hmod', _, heval'⟩
  exact ⟨val', hmod', heval'⟩

/-- Insert a list of expressions `es` into an e-graph `G`, returning the resulting e-graph,
the list of root e-classes (in order), and the old-to-new embedding. -/
structure ListExtension (G : EGraph) where
  /-- Resulting extended e-graph. -/
  graph : EGraph
  /-- Root e-classes corresponding to each inserted expression. -/
  roots : List (Fin graph.numClasses)
  /-- Embedding of `G`'s e-class IDs into `graph`. -/
  embed : Fin G.numClasses → Fin graph.numClasses

/-- Recursively insert a list of expressions into `G` (used to build the secondary
deduplication e-graph in §4, `main.tex:587-590`). -/
def addExprList (G : EGraph) : List Expr → ListExtension G
  | [] => { graph := G, roots := [], embed := id }
  | e :: es =>
      let ext₁ := G.addExpr e
      let ext₂ := ext₁.graph.addExprList es
      { graph := ext₂.graph
        roots := ext₂.embed ext₁.root :: ext₂.roots
        embed := ext₂.embed ∘ ext₁.embed }

theorem extPreserves_addExprList (G : EGraph) (es : List Expr) :
    ExtPreserves G (G.addExprList es).graph (G.addExprList es).embed := by
  induction es generalizing G with
  | nil => exact ExtPreserves.refl G
  | cons e es ih =>
      exact (extPreserves_addExpr G e).comp (ih _)

theorem addExprList_length (G : EGraph) (es : List Expr) :
    (G.addExprList es).roots.length = es.length := by
  induction es generalizing G with
  | nil => rfl
  | cons e es ih =>
      change ((G.addExpr e).graph.addExprList es).roots.length + 1 = es.length + 1
      rw [ih]

/-- Each root returned by `addExprList` represents its corresponding expression. -/
theorem addExprList_represents (G : EGraph) (es : List Expr) :
    ∀ (i : ℕ) (hi : i < es.length),
      (G.addExprList es).graph.Represents
        ((G.addExprList es).roots[i]'(by rw [addExprList_length]; exact hi))
        (es[i]'hi) := by
  induction es generalizing G with
  | nil => intro i hi; exact (Nat.not_lt_zero i hi).elim
  | cons e es ih =>
      intro i hi
      cases i with
      | zero =>
          exact (extPreserves_addExprList _ es).represents (represents_addExpr G e)
      | succ j =>
          exact ih (G.addExpr e).graph j (Nat.lt_of_succ_lt_succ hi)

/-- Inserting a list of expressions all defined on `D` preserves `IsSemanticModel` on `D`. -/
theorem IsSemanticModel.addExprList {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    {es : List Expr} (hdom : ∀ e ∈ es, D ⊆ e.dom f) :
    ∃ val' : Fin (G.addExprList es).graph.numClasses → ℝ → ℝ,
      (G.addExprList es).graph.IsSemanticModel f D val' ∧
      (∀ c x, val' ((G.addExprList es).embed c) x = val c x) := by
  induction es generalizing G with
  | nil => exact ⟨val, hmod, fun _ _ ↦ rfl⟩
  | cons e es ih =>
      have he : D ⊆ e.dom f := hdom e (List.mem_cons_self ..)
      have hes : ∀ e' ∈ es, D ⊆ e'.dom f := fun e' hmem ↦ hdom e' (List.mem_cons_of_mem _ hmem)
      rcases hmod.addExpr he with ⟨val₁, hmod₁, hext₁, _⟩
      rcases ih hmod₁ hes with ⟨val₂, hmod₂, hext₂⟩
      refine ⟨val₂, hmod₂, fun c x ↦ ?_⟩
      change val₂ (((G.addExpr e).graph.addExprList es).embed ((G.addExpr e).embed c)) x = val c x
      rw [hext₂, hext₁]

/-! ### E-Matching, Rewrite Application, and Equality Saturation (§3.1) -/

/-- Structural e-matching: `G.Matches c p σ` holds when pattern `p` matches e-class `c` under
e-class substitution `σ : ℕ → Fin G.numClasses`. -/
inductive Matches (G : EGraph) : Fin G.numClasses → Pat → (ℕ → Fin G.numClasses) → Prop
  | pvar {c : Fin G.numClasses} {n : ℕ} {σ : ℕ → Fin G.numClasses} :
      G.Equiv c (σ n) → Matches G c (.pvar n) σ
  | const {c c' : Fin G.numClasses} {r : ℝ} {σ : ℕ → Fin G.numClasses} :
      (c', .const r) ∈ G.nodes → G.Equiv c c' → Matches G c (.const r) σ
  | var {c c' : Fin G.numClasses} {σ : ℕ → Fin G.numClasses} :
      (c', .var) ∈ G.nodes → G.Equiv c c' → Matches G c .var σ
  | thefunc {c c' a : Fin G.numClasses} {p : Pat} {σ : ℕ → Fin G.numClasses} :
      (c', .thefunc a) ∈ G.nodes → G.Equiv c c' → Matches G a p σ →
      Matches G c (.thefunc p) σ
  | unary {c c' a : Fin G.numClasses} {op : UnaryOp} {p : Pat} {σ : ℕ → Fin G.numClasses} :
      (c', .unary op a) ∈ G.nodes → G.Equiv c c' → Matches G a p σ →
      Matches G c (.unary op p) σ
  | binary {c c' l r : Fin G.numClasses} {op : BinaryOp} {p₁ p₂ : Pat}
      {σ : ℕ → Fin G.numClasses} :
      (c', .binary op l r) ∈ G.nodes → G.Equiv c c' →
      Matches G l p₁ σ → Matches G r p₂ σ → Matches G c (.binary op p₁ p₂) σ

/-- In a semantically valid e-graph, any matched pattern evaluates to the matched e-class's
value on `D`. -/
theorem IsSemanticModel.pat_evalPartial_of_matches {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    {c : Fin G.numClasses} {p : Pat} {σ : ℕ → Fin G.numClasses}
    (hm : G.Matches c p σ) {x : ℝ} (hx : x ∈ D) :
    p.evalPartial f x (fun n ↦ some (val (σ n) x)) = some (val c x) := by
  induction hm with
  | pvar heq =>
      simp only [Pat.evalPartial_pvar, Option.some.injEq]
      exact (hmod.1 _ _ heq x hx).symm
  | const hn heq =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ heq x hx
      simp only [ENode.evalWith_const, Option.some.injEq] at h1
      rw [Pat.evalPartial_const]
      exact congrArg some (h1.trans h2.symm)
  | var hn heq =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ heq x hx
      simp only [ENode.evalWith_var, Option.some.injEq] at h1
      rw [Pat.evalPartial_var]
      exact congrArg some (h1.trans h2.symm)
  | thefunc hn heq _ ih =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ heq x hx
      simp only [ENode.evalWith_thefunc] at h1
      rw [Pat.evalPartial_thefunc, ih, Option.bind_some, h1, h2]
  | unary hn heq _ ih =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ heq x hx
      simp only [ENode.evalWith_unary] at h1
      rw [Pat.evalPartial_unary, ih, Option.bind_some, h1, h2]
  | binary hn heq _ _ ihl ihr =>
      have h1 := hmod.2 _ _ hn x hx
      have h2 := hmod.1 _ _ heq x hx
      simp only [ENode.evalWith_binary] at h1
      rw [Pat.evalPartial_binary, ihl, Option.bind_some, ihr, Option.bind_some, h1, h2]

/-- Instantiate a pattern `p` inside e-graph `G` using e-class substitution `σ`. -/
def addPat (G : EGraph) (σ : ℕ → Fin G.numClasses) : Pat → Extension G
  | .pvar n => { graph := G, root := σ n, embed := id }
  | .const r =>
      { graph := G.addNode (.const r)
        root := Fin.last G.numClasses
        embed := Fin.castSucc }
  | .var =>
      { graph := G.addNode .var
        root := Fin.last G.numClasses
        embed := Fin.castSucc }
  | .thefunc p =>
      let ext := G.addPat σ p
      { graph := ext.graph.addNode (.thefunc ext.root)
        root := Fin.last ext.graph.numClasses
        embed := fun c ↦ (ext.embed c).castSucc }
  | .unary op p =>
      let ext := G.addPat σ p
      { graph := ext.graph.addNode (.unary op ext.root)
        root := Fin.last ext.graph.numClasses
        embed := fun c ↦ (ext.embed c).castSucc }
  | .binary op p₁ p₂ =>
      let ext₁ := G.addPat σ p₁
      let ext₂ := ext₁.graph.addPat (ext₁.embed ∘ σ) p₂
      let lRoot := ext₂.embed ext₁.root
      { graph := ext₂.graph.addNode (.binary op lRoot ext₂.root)
        root := Fin.last ext₂.graph.numClasses
        embed := fun c ↦ (ext₂.embed (ext₁.embed c)).castSucc }

theorem extPreserves_addPat (G : EGraph) (σ : ℕ → Fin G.numClasses) (p : Pat) :
    ExtPreserves G (G.addPat σ p).graph (G.addPat σ p).embed := by
  induction p generalizing G with
  | pvar n => exact ExtPreserves.refl G
  | const r => exact extPreserves_addNode G (.const r)
  | var => exact extPreserves_addNode G .var
  | thefunc arg ih => exact (ih G σ).comp (extPreserves_addNode _ _)
  | unary op arg ih => exact (ih G σ).comp (extPreserves_addNode _ _)
  | binary op l r ihl ihr => exact ((ihl G σ).comp (ihr _ _)).comp (extPreserves_addNode _ _)

/-- Inserting a pattern `p` that is defined on `D` under `σ` extends `val` to `(G.addPat σ p)`
with `(G.addPat σ p).root` matching `p.evalPartial` on `D`. -/
theorem IsSemanticModel.addPat {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    (σ : ℕ → Fin G.numClasses) {p : Pat}
    (hdom : ∀ x ∈ D, (p.evalPartial f x (fun n ↦ some (val (σ n) x))).isSome) :
    ∃ val' : Fin (G.addPat σ p).graph.numClasses → ℝ → ℝ,
      (G.addPat σ p).graph.IsSemanticModel f D val' ∧
      (∀ c x, val' ((G.addPat σ p).embed c) x = val c x) ∧
      (∀ x ∈ D, p.evalPartial f x (fun n ↦ some (val (σ n) x)) =
        some (val' (G.addPat σ p).root x)) := by
  induction p generalizing G with
  | pvar n =>
      simp only [EGraph.addPat]
      exact ⟨val, hmod, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  | const r =>
      simp only [EGraph.addPat]
      refine ⟨Fin.lastCases (fun _ ↦ r) val, ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      exact hmod.addNode (.const r) (fun _ ↦ r) (fun _ _ ↦ rfl)
  | var =>
      simp only [EGraph.addPat]
      refine ⟨Fin.lastCases (fun x ↦ x) val, ?_, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
      exact hmod.addNode .var (fun x ↦ x) (fun _ _ ↦ rfl)
  | thefunc arg ih =>
      simp only [EGraph.addPat]
      have hargDom : ∀ x ∈ D, (arg.evalPartial f x (fun n ↦ some (val (σ n) x))).isSome := by
        intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        rw [Pat.evalPartial_thefunc, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨v, hv, _⟩
        exact Option.isSome_iff_exists.mpr ⟨v, hv⟩
      rcases ih hmod σ hargDom with ⟨val₁, hmod₁, hext₁, heval₁⟩
      let v : ℝ → ℝ :=
        fun x ↦ ((Pat.thefunc arg).evalPartial f x (fun n ↦ some (val (σ n) x))).getD 0
      have hv : ∀ x ∈ D,
          (ENode.thefunc (G.addPat σ arg).root).evalWith f x (fun a ↦ val₁ a x) =
            some (v x) := by
        intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        have hfv : f (val₁ (G.addPat σ arg).root x) = some w := by
          rw [Pat.evalPartial_thefunc, heval₁ x hx, Option.bind_some] at hw
          exact hw
        simp only [ENode.evalWith_thefunc, hfv, v, hw, Option.getD_some]
      refine ⟨Fin.lastCases v val₁, hmod₁.addNode _ v hv, ?_, ?_⟩
      · intro c x
        simp only [Fin.lastCases_castSucc, hext₁]
      · intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        simp only [Fin.lastCases_last, v, hw, Option.getD_some]
  | unary op arg ih =>
      simp only [EGraph.addPat]
      have hargDom : ∀ x ∈ D, (arg.evalPartial f x (fun n ↦ some (val (σ n) x))).isSome := by
        intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        rw [Pat.evalPartial_unary, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨v, hv, _⟩
        exact Option.isSome_iff_exists.mpr ⟨v, hv⟩
      rcases ih hmod σ hargDom with ⟨val₁, hmod₁, hext₁, heval₁⟩
      let v : ℝ → ℝ :=
        fun x ↦ ((Pat.unary op arg).evalPartial f x (fun n ↦ some (val (σ n) x))).getD 0
      have hv : ∀ x ∈ D,
          (ENode.unary op (G.addPat σ arg).root).evalWith f x (fun a ↦ val₁ a x) =
            some (v x) := by
        intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        have hop : op.evalPartial (val₁ (G.addPat σ arg).root x) = some w := by
          rw [Pat.evalPartial_unary, heval₁ x hx, Option.bind_some] at hw
          exact hw
        simp only [ENode.evalWith_unary, hop, v, hw, Option.getD_some]
      refine ⟨Fin.lastCases v val₁, hmod₁.addNode _ v hv, ?_, ?_⟩
      · intro c x
        simp only [Fin.lastCases_castSucc, hext₁]
      · intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        simp only [Fin.lastCases_last, v, hw, Option.getD_some]
  | binary op l r ihl ihr =>
      simp only [EGraph.addPat]
      have hlDom : ∀ x ∈ D, (l.evalPartial f x (fun n ↦ some (val (σ n) x))).isSome := by
        intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        rw [Pat.evalPartial_binary, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨a, ha, _⟩
        exact Option.isSome_iff_exists.mpr ⟨a, ha⟩
      rcases ihl hmod σ hlDom with ⟨val₁, hmod₁, hext₁, heval₁⟩
      have hσ₁ : ∀ x n, val₁ (((G.addPat σ l).embed ∘ σ) n) x = val (σ n) x :=
        fun x n ↦ hext₁ (σ n) x
      have hrDom : ∀ x ∈ D,
          (r.evalPartial f x (fun n ↦ some (val₁ (((G.addPat σ l).embed ∘ σ) n) x))).isSome := by
        intro x hx
        have hfun : (fun n ↦ some (val₁ (((G.addPat σ l).embed ∘ σ) n) x)) =
            (fun n ↦ some (val (σ n) x)) := funext (fun n ↦ by rw [hσ₁ x n])
        rw [hfun]
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        simp only [Pat.evalPartial_binary, Option.bind_eq_some_iff] at hw
        rcases hw with ⟨_, _, b, hb, _⟩
        exact Option.isSome_iff_exists.mpr ⟨b, hb⟩
      rcases ihr hmod₁ ((G.addPat σ l).embed ∘ σ) hrDom with ⟨val₂, hmod₂, hext₂, heval₂⟩
      let v : ℝ → ℝ :=
        fun x ↦ ((Pat.binary op l r).evalPartial f x (fun n ↦ some (val (σ n) x))).getD 0
      have hv : ∀ x ∈ D,
          (ENode.binary op
            (((G.addPat σ l).graph.addPat ((G.addPat σ l).embed ∘ σ) r).embed (G.addPat σ l).root)
            ((G.addPat σ l).graph.addPat ((G.addPat σ l).embed ∘ σ) r).root).evalWith f x
              (fun a ↦ val₂ a x) = some (v x) := by
        intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        have hfun : (fun n ↦ some (val₁ (((G.addPat σ l).embed ∘ σ) n) x)) =
            (fun n ↦ some (val (σ n) x)) := funext (fun n ↦ by rw [hσ₁ x n])
        have hr_eq : r.evalPartial f x (fun n ↦ some (val (σ n) x)) =
            some (val₂ ((G.addPat σ l).graph.addPat ((G.addPat σ l).embed ∘ σ) r).root x) := by
          rw [← hfun]; exact heval₂ x hx
        have hle : val₂
            (((G.addPat σ l).graph.addPat ((G.addPat σ l).embed ∘ σ) r).embed (G.addPat σ l).root)
            x = val₁ (G.addPat σ l).root x := hext₂ (G.addPat σ l).root x
        have hop : op.evalPartial
            (val₂ (((G.addPat σ l).graph.addPat ((G.addPat σ l).embed ∘ σ) r).embed
              (G.addPat σ l).root) x)
            (val₂ ((G.addPat σ l).graph.addPat ((G.addPat σ l).embed ∘ σ) r).root x) =
            some w := by
          rw [hle]
          rw [Pat.evalPartial_binary, heval₁ x hx, Option.bind_some, hr_eq, Option.bind_some] at hw
          exact hw
        simp only [ENode.evalWith_binary, hop, v, hw, Option.getD_some]
      refine ⟨Fin.lastCases v val₂, hmod₂.addNode _ v hv, ?_, ?_⟩
      · intro c x
        simp only [Fin.lastCases_castSucc, hext₂, hext₁]
      · intro x hx
        rcases Option.isSome_iff_exists.mp (hdom x hx) with ⟨w, hw⟩
        simp only [Fin.lastCases_last, v, hw, Option.getD_some]

/-- Apply one rewrite rule `r` at a matched e-class `c` under e-class substitution `σ`:
insert `r.rhs`, merge it with `c`, and rebuild congruence closure. -/
noncomputable def applyRule (G : EGraph) (r : RewriteRule)
    (c : Fin G.numClasses) (σ : ℕ → Fin G.numClasses) : Extension G :=
  let ext := G.addPat σ r.rhs
  { graph := (ext.graph.merge (ext.embed c) ext.root).rebuild
    root := ext.root
    embed := ext.embed }

theorem extPreserves_applyRule (G : EGraph) (r : RewriteRule)
    (c : Fin G.numClasses) (σ : ℕ → Fin G.numClasses) :
    ExtPreserves G (G.applyRule r c σ).graph (G.applyRule r c σ).embed := by
  have h1 := extPreserves_addPat G σ r.rhs
  have h2 := extPreserves_merge (G.addPat σ r.rhs).graph
    ((G.addPat σ r.rhs).embed c) (G.addPat σ r.rhs).root
  have h3 := extPreserves_rebuild ((G.addPat σ r.rhs).graph.merge
    ((G.addPat σ r.rhs).embed c) (G.addPat σ r.rhs).root)
  exact (h1.comp h2).comp h3

theorem isCongruent_applyRule (G : EGraph) (r : RewriteRule)
    (c : Fin G.numClasses) (σ : ℕ → Fin G.numClasses) :
    (G.applyRule r c σ).graph.IsCongruent :=
  isCongruent_rebuild _

theorem applyRule_equiv_root (G : EGraph) (r : RewriteRule)
    (c : Fin G.numClasses) (σ : ℕ → Fin G.numClasses) :
    (G.applyRule r c σ).graph.Equiv ((G.applyRule r c σ).embed c) (G.applyRule r c σ).root := by
  exact (extPreserves_rebuild _).1 _ _ (merge_equiv_self _ _ _)

/-- Applying a rule whose right-hand side is a pattern variable `pvar n` merges the matched
e-class `c` with `σ n`. -/
theorem applyRule_pvar_equiv (G : EGraph) (lhs : Pat) (n : ℕ)
    (c : Fin G.numClasses) (σ : ℕ → Fin G.numClasses) :
    let ext := G.applyRule ⟨lhs, .pvar n⟩ c σ
    ext.graph.Equiv (ext.embed c) (ext.embed (σ n)) :=
  applyRule_equiv_root G ⟨lhs, .pvar n⟩ c σ

/-- Applying a rule whose right-hand side is a binary pattern installs a matching binary e-node
at the returned `root` e-class. -/
theorem applyRule_binary_mem_nodes (G : EGraph) (lhs : Pat) (op : BinaryOp) (p₁ p₂ : Pat)
    (c : Fin G.numClasses) (σ : ℕ → Fin G.numClasses) :
    let ext := G.applyRule ⟨lhs, .binary op p₁ p₂⟩ c σ
    ∃ l r, (ext.root, ENode.binary op l r) ∈ ext.graph.nodes := by
  dsimp only [applyRule, addPat, merge, rebuild]
  exact ⟨_, _, mem_nodes_addNode_head _ _⟩

/-- Single-step domain-preserving rewrite invariance (`main.tex:462-468`): applying any
domain-preserving sound rule at a match preserves `IsSemanticModel` on `D`. -/
theorem IsSemanticModel.applyRule {G : EGraph} {f : ℝ → Option ℝ} {D : Set ℝ}
    {val : Fin G.numClasses → ℝ → ℝ} (hmod : G.IsSemanticModel f D val)
    {r : RewriteRule} (hr : r.IsDomainPreservingFor f)
    {c : Fin G.numClasses} {σ : ℕ → Fin G.numClasses} (hm : G.Matches c r.lhs σ) :
    ∃ val' : Fin (G.applyRule r c σ).graph.numClasses → ℝ → ℝ,
      (G.applyRule r c σ).graph.IsSemanticModel f D val' ∧
      (∀ a x, val' ((G.applyRule r c σ).embed a) x = val a x) := by
  have hrhs_eval : ∀ x ∈ D,
      r.rhs.evalPartial f x (fun n ↦ some (val (σ n) x)) = some (val c x) := fun x hx ↦
    hr.apply (hmod.pat_evalPartial_of_matches hm hx)
  have hdom : ∀ x ∈ D, (r.rhs.evalPartial f x (fun n ↦ some (val (σ n) x))).isSome :=
    fun x hx ↦ Option.isSome_iff_exists.mpr ⟨val c x, hrhs_eval x hx⟩
  rcases hmod.addPat σ hdom with ⟨val', hmod', hext', heval'⟩
  have hagree : ∀ x ∈ D, val' ((G.addPat σ r.rhs).embed c) x = val' (G.addPat σ r.rhs).root x := by
    intro x hx
    rw [hext' c x]
    exact Option.some.inj ((hrhs_eval x hx).symm.trans (heval' x hx))
  exact ⟨val', (hmod'.merge hagree).rebuild, hext'⟩

/-- Multi-step equality saturation relation tracking the e-class embedding from initial e-graph
`G₀` to saturated e-graph `G` using rules in `R` (`main.tex:402-407, 462-468`). -/
inductive SatRel (R : Set RewriteRule) (G₀ : EGraph) :
    (G : EGraph) → (Fin G₀.numClasses → Fin G.numClasses) → Prop
  | refl : SatRel R G₀ G₀ id
  | step {G₁ : EGraph} {emb₁ : Fin G₀.numClasses → Fin G₁.numClasses}
      {r : RewriteRule} {c : Fin G₁.numClasses} {σ : ℕ → Fin G₁.numClasses} :
      SatRel R G₀ G₁ emb₁ → r ∈ R → G₁.Matches c r.lhs σ →
      SatRel R G₀ (G₁.applyRule r c σ).graph ((G₁.applyRule r c σ).embed ∘ emb₁)

/-- Equality saturation preserves all previously valid equivalences and represented expressions. -/
theorem SatRel.extPreserves {R : Set RewriteRule} {G₀ G : EGraph}
    {emb : Fin G₀.numClasses → Fin G.numClasses} (h : SatRel R G₀ G emb) :
    ExtPreserves G₀ G emb := by
  induction h with
  | refl => exact ExtPreserves.refl G₀
  | step _ _ _ ih => exact ih.comp (extPreserves_applyRule _ _ _ _)

/-- **Inductive semantic-model preservation under equality saturation (`§3.1`,
`main.tex:462-468`)**: if every rule in `R` is domain-preserving and sound for `f`, then any
number of saturation steps preserves `IsSemanticModel` on `D`. -/
theorem SatRel.isSemanticModel {R : Set RewriteRule} {f : ℝ → Option ℝ}
    (hR : ∀ r ∈ R, r.IsDomainPreservingFor f) {G₀ G : EGraph}
    {emb : Fin G₀.numClasses → Fin G.numClasses} (hsat : SatRel R G₀ G emb)
    {D : Set ℝ} {val₀ : Fin G₀.numClasses → ℝ → ℝ} (hmod₀ : G₀.IsSemanticModel f D val₀) :
    ∃ val : Fin G.numClasses → ℝ → ℝ,
      G.IsSemanticModel f D val ∧ (∀ c x, val (emb c) x = val₀ c x) := by
  induction hsat with
  | refl => exact ⟨val₀, hmod₀, fun _ _ ↦ rfl⟩
  | step _ hr hm ih =>
      rcases ih with ⟨val₁, hmod₁, hext₁⟩
      rcases hmod₁.applyRule (hR _ hr) hm with ⟨val₂, hmod₂, hext₂⟩
      exact ⟨val₂, hmod₂, fun c x ↦ (hext₂ _ x).trans (hext₁ c x)⟩

/-- **Main Domain-Preservation Theorem (`§3.1`, `main.tex:462-468`)**: starting from any
expression `e₀` and saturating with domain-preserving sound rules `R`:
1. Every expression represented in any e-class of the saturated e-graph is defined at every
   point of `e₀.dom f` (`e₀.dom f ⊆ e.dom f`).
2. If `e₀.dom f` is nonempty, no wholly-undefined expression (`e.dom f = ∅`) is ever
   represented in the e-graph.
3. Every expression represented in the root e-class evaluates identically to `e₀` on `e₀.dom f`.
4. If `e₀.dom f` is nonempty, no two distinct constants `r₁ ≠ r₂` can ever be merged into the
   same e-class (preventing the `0 = 1` collapse of `main.tex:435-437`). -/
theorem saturation_domain_preservation {R : Set RewriteRule} {f : ℝ → Option ℝ}
    (hR : ∀ r ∈ R, r.IsDomainPreservingFor f) (e₀ : Expr)
    {G : EGraph} {emb : Fin (EGraph.empty.addExpr e₀).graph.numClasses → Fin G.numClasses}
    (hsat : SatRel R (EGraph.empty.addExpr e₀).graph G emb) :
    (∀ (c : Fin G.numClasses) (e : Expr), G.Represents c e → e₀.dom f ⊆ e.dom f) ∧
    ((e₀.dom f).Nonempty →
      ∀ (c : Fin G.numClasses) (e : Expr), G.Represents c e → e.dom f ≠ ∅) ∧
    (∀ (e : Expr), G.Represents (emb (EGraph.empty.addExpr e₀).root) e →
      ∀ x ∈ e₀.dom f, e.evalPartial f x = e₀.evalPartial f x) ∧
    ((e₀.dom f).Nonempty →
      ∀ (c₁ c₂ : Fin G.numClasses) (r₁ r₂ : ℝ), r₁ ≠ r₂ →
        G.Represents c₁ (.const r₁) → G.Represents c₂ (.const r₂) → ¬ G.Equiv c₁ c₂) := by
  rcases ofExpr_semantic_model f e₀ with ⟨val₀, hmod₀, heval₀⟩
  rcases hsat.isSemanticModel hR hmod₀ with ⟨val, hmod, hext⟩
  have hhas : G.HasSemanticModel f (e₀.dom f) := ⟨val, hmod⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c e hrep
    exact hhas.dom_subset_of_represents hrep
  · intro hne c e hrep hemp
    rcases hne with ⟨x, hx⟩
    have hx' : x ∈ e.dom f := hhas.dom_subset_of_represents hrep hx
    rw [hemp] at hx'
    exact hx'
  · intro e hrep x hx
    rw [hmod.evalPartial_of_represents hrep hx, hext, heval₀ x hx]
  · intro hne c₁ c₂ r₁ r₂ hr h₁ h₂
    exact hhas.not_equiv_distinct_consts hne hr h₁ h₂

private theorem exists_represents_addNode {G : EGraph} (nd : ENode G.numClasses)
    (hG : ∀ c : Fin G.numClasses, ∃ e, G.Represents c e) :
    ∀ c : Fin (G.addNode nd).numClasses, ∃ e, (G.addNode nd).Represents c e := by
  intro c
  refine Fin.lastCases ?_ (fun a ↦ ?_) c
  · have hmem := mem_nodes_addNode_head G nd
    have hre := equiv_refl (G.addNode nd) (Fin.last G.numClasses)
    cases nd with
    | const r => exact ⟨.const r, .const hmem hre⟩
    | var => exact ⟨.var, .var hmem hre⟩
    | thefunc a =>
        rcases hG a with ⟨e, he⟩
        exact ⟨.thefunc e, .thefunc hmem hre ((extPreserves_addNode G _).represents he)⟩
    | unary op a =>
        rcases hG a with ⟨e, he⟩
        exact ⟨.unary op e, .unary hmem hre ((extPreserves_addNode G _).represents he)⟩
    | binary op l r =>
        rcases hG l with ⟨e₁, h₁⟩
        rcases hG r with ⟨e₂, h₂⟩
        exact ⟨.binary op e₁ e₂, .binary hmem hre ((extPreserves_addNode G _).represents h₁)
          ((extPreserves_addNode G _).represents h₂)⟩
  · rcases hG a with ⟨e, he⟩
    exact ⟨e, (extPreserves_addNode G nd).represents he⟩

private theorem exists_represents_addExpr {G : EGraph} (e : Expr)
    (hG : ∀ c, ∃ t, G.Represents c t) :
    ∀ c, ∃ t, (G.addExpr e).graph.Represents c t := by
  induction e generalizing G with
  | const r => exact exists_represents_addNode (.const r) hG
  | var => exact exists_represents_addNode .var hG
  | thefunc arg ih => exact exists_represents_addNode _ (ih hG)
  | unary op arg ih => exact exists_represents_addNode _ (ih hG)
  | binary op l r ihl ihr => exact exists_represents_addNode _ (ihr (ihl hG))

private theorem exists_represents_addPat {G : EGraph} (σ : ℕ → Fin G.numClasses) (p : Pat)
    (hG : ∀ c, ∃ t, G.Represents c t) :
    ∀ c, ∃ t, (G.addPat σ p).graph.Represents c t := by
  induction p generalizing G with
  | pvar _ => exact hG
  | const r => exact exists_represents_addNode (.const r) hG
  | var => exact exists_represents_addNode .var hG
  | thefunc arg ih => exact exists_represents_addNode _ (ih σ hG)
  | unary op arg ih => exact exists_represents_addNode _ (ih σ hG)
  | binary op l r ihl ihr => exact exists_represents_addNode _ (ihr _ (ihl σ hG))

/-- Every e-class in an e-graph reachable by equality saturation from `e₀` represents at least
one expression, so a valid per-class extraction table `best` always exists. -/
theorem SatRel.exists_best {R : Set RewriteRule} {e₀ : Expr} {G : EGraph}
    {emb : Fin (EGraph.empty.addExpr e₀).graph.numClasses → Fin G.numClasses}
    (hsat : SatRel R (EGraph.empty.addExpr e₀).graph G emb) :
    ∃ best : Fin G.numClasses → Expr, ∀ c, G.Represents c (best c) := by
  have hall : ∀ c, ∃ t, G.Represents c t := by
    induction hsat with
    | refl => exact exists_represents_addExpr e₀ (fun c ↦ Fin.elim0 c)
    | step _ _ _ ih =>
        intro c
        rcases exists_represents_addPat _ _ ih c with ⟨t, ht⟩
        exact ⟨t, ((extPreserves_merge _ _ _).comp (extPreserves_rebuild _)).represents ht⟩
  exact ⟨fun c ↦ (hall c).choose, fun c ↦ (hall c).choose_spec⟩

end EGraph

end Papers.arxiv_2206_07086
