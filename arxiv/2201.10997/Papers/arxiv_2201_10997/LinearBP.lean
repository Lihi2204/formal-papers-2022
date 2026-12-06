module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors", arXiv:2201.10997v1,
   https://arxiv.org/abs/2201.10997, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Logic.Relation

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Finiteness.Cardinality

/-!
# Linear Branching Programs and Affine Mixedness

This module formalizes read-once linear branching programs over `𝔽₂`, canonical affine subspaces
for computation paths, standard `d`-mixedness, `d`-affine mixedness, and the worst-case size
lower bounds for standard read-once branching programs and strongly read-once linear branching
programs.

## Main declarations

- `NodeKind`, `HasEdge`, `LinearBP`: directed acyclic graphs whose inner nodes query linear forms
  over `ZMod 2` with outgoing `0`- and `1`-branches, a unique source, and sink output labels.
- `LinearBP.evalFrom`, `LinearBP.eval`, `LinearBP.Computes`, `LinearBP.reindex`: well-founded
  evaluation semantics and vertex reindexing.
- `LinearBP.Path`: explicit paths in a linear branching program, together with `queries`,
  `queryAnswers`, `querySpace`, `Follows`, `affineSet`, `supportSpace`, `append`, and
  disjointness of affine sets for distinct paths ending at the same node.
- `LinearBP.pre`, `LinearBP.post`, `LinearBP.IsWeaklyReadOnce`, `LinearBP.IsStronglyReadOnce`:
  weakly and strongly read-once conditions and linear independence of queries along paths.
- `LinearBP.Path.IsCanonicalShift`, `LinearBP.IsStronglyReadOnce.exists_canonicalShift`,
  `LinearBP.Path.affineSubspace`: canonical affine subspaces and shifts vanishing on `post`.
- `IsMixed`, `isMixed_iff_exists_shift`, `LinearBP.IsStandardBP`,
  `IsMixed.le_size_standardBP`: standard `d`-mixedness, its shift characterization, and the
  `2 ^ (n - d) - 1` size lower bound for standard read-once BPs.
- `IsAffineMixed`, `IsAffineMixed.isMixed`, `IsAffineMixed.le_size_stronglyReadOnce`,
  `IsAffineMixed.le_size_stronglyReadOnce_fin`: `d`-affine mixedness and the `2 ^ (n - d) - 1`
  size lower bound for strongly read-once linear branching programs.

## Source correspondence

Corresponds to Section 1.2 (Definitions 1–2, `mixedness.tex:161-187`), Section 2 (Definition 3,
`mixedness.tex:191-213`), and Section 3 (Definitions 6 and 9, Theorem 7, Lemma 8, and Theorem 10,
`mixedness.tex:278-323`) of `mixedness.tex` (`arXiv:2201.10997v1`).
-/

public section

namespace Papers.arxiv_2201_10997

/-! ### Core definitions: linear branching programs -/

/-- The label of a vertex in a linear branching program over `ZMod 2`: either a sink carrying an
output value in `α`, or an inner query node labeled by a linear form `q` with `0`- and
`1`-successors `zero` and `one`. -/
inductive NodeKind (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] (V α : Type*) where
  /-- A sink node outputting `out`. -/
  | sink (out : α)
  /-- An inner node querying `q` and branching to `zero` on `0` and `one` on `1`. -/
  | query (q : Module.Dual (ZMod 2) E) (zero : V) (one : V)

/-- Directed adjacency relation induced by a node labeling: `HasEdge label u w` holds when `u` is
a query node having `w` as its `0`- or `1`-successor. -/
@[expose]
def HasEdge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {V α : Type*}
    (label : V → NodeKind E V α) (u w : V) : Prop :=
  ∃ q z o, label u = .query q z o ∧ (w = z ∨ w = o)

/-- A linear branching program over a `ZMod 2`-vector space `E` computing values in `α` with vertex
set `V`: an acyclic directed graph in which every vertex is reachable from a distinguished
`source`, and each vertex is labeled as either a sink or a linear query with two outgoing
branches. -/
structure LinearBP (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] (α : Type*) (V : Type*) where
  /-- The unique source vertex of the branching program. -/
  source : V
  /-- The node labeling (sink output or linear query with `0`- and `1`-children). -/
  label : V → NodeKind E V α
  /-- Acyclicity of the underlying directed graph. -/
  acyclic : ∀ v, ¬ Relation.TransGen (HasEdge label) v v
  /-- Every vertex is reachable from `source`. -/
  reachable : ∀ v, Relation.ReflTransGen (HasEdge label) source v

private theorem add_self_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  rw [← two_smul (ZMod 2) x]
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [h2, zero_smul]

private theorem sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  rw [sub_eq_add_neg, add_right_inj]
  exact (eq_neg_of_add_eq_zero_left (add_self_zmod2 y)).symm

private theorem list_range_eq_mem {α : Type*} (l : List α) :
    Set.range (fun i : Fin l.length ↦ l[i]) = {x | x ∈ l} := by
  ext x
  simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.1, i.2, hi⟩, fun ⟨i, hi, hx⟩ ↦ ⟨⟨i, hi⟩, hx⟩⟩

namespace LinearBP

section Core

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {α V V' : Type*}

/-- The reversed edge relation on a finite linear branching program is well-founded, allowing
recursion from sinks back toward the source. -/
theorem wf_revEdge [Finite V] (P : LinearBP E α V) :
    WellFounded (fun u v ↦ HasEdge P.label v u) := by
  let r : V → V → Prop := fun u v ↦ Relation.TransGen (HasEdge P.label) v u
  have htrans : IsTrans V r := ⟨fun _ _ _ hab hbc ↦ Relation.TransGen.trans hbc hab⟩
  have hirrefl : Std.Irrefl r := ⟨fun v hv ↦ P.acyclic v hv⟩
  exact Subrelation.wf (fun {u v} h ↦ Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl r)

/-- Evaluate a finite linear branching program `P` starting from vertex `v` on input `x`. -/
noncomputable def evalFrom [Finite V] (P : LinearBP E α V) (v : V) (x : E) : α :=
  (P.wf_revEdge).fix (fun u rec ↦
    match h : P.label u with
    | .sink a => a
    | .query q z o =>
      if q x = 0 then rec z ⟨q, z, o, h, Or.inl rfl⟩ else rec o ⟨q, z, o, h, Or.inr rfl⟩) v

/-- Evaluating `LinearBP.evalFrom` at a sink node returns its output label. -/
@[simp] theorem evalFrom_sink [Finite V] (P : LinearBP E α V) {v : V} {a : α}
    (hv : P.label v = .sink a) (x : E) : P.evalFrom v x = a := by
  rw [evalFrom, WellFounded.fix_eq]
  split <;> rename_i h <;> rw [show P.label v = .sink a from hv] at h <;> cases h; rfl

/-- Evaluating `LinearBP.evalFrom` at a query node branches on `q x = 0`. -/
theorem evalFrom_query [Finite V] (P : LinearBP E α V) {v z o : V}
    {q : Module.Dual (ZMod 2) E} (hv : P.label v = .query q z o) (x : E) :
    P.evalFrom v x = if q x = 0 then P.evalFrom z x else P.evalFrom o x := by
  conv_lhs => rw [evalFrom, WellFounded.fix_eq]
  split <;> rename_i h <;> rw [show P.label v = .query q z o from hv] at h <;> cases h; rfl

/-- Evaluate a finite linear branching program `P` on input `x` starting from its source. -/
noncomputable def eval [Finite V] (P : LinearBP E α V) (x : E) : α := P.evalFrom P.source x

/-- A finite linear branching program `P` computes `f` if `P.eval x = f x` for all inputs `x`. -/
@[expose]
def Computes [Finite V] (P : LinearBP E α V) (f : E → α) : Prop := ∀ x, P.eval x = f x

/-- Unfolding lemma for `LinearBP.eval`. -/
theorem eval_def [Finite V] (P : LinearBP E α V) (x : E) :
    P.eval x = P.evalFrom P.source x := by rfl

/-- Characterization of `LinearBP.Computes`. -/
theorem computes_iff [Finite V] (P : LinearBP E α V) (f : E → α) :
    P.Computes f ↔ ∀ x, P.eval x = f x := by rfl

/-- Map vertex references inside a `NodeKind` along a vertex equivalence. -/
def reindexNodeKind (e : V ≃ V') : NodeKind E V α → NodeKind E V' α
  | .sink a => .sink a
  | .query q z o => .query q (e z) (e o)

private theorem hasEdge_reindex_iff (e : V ≃ V') (label : V → NodeKind E V α) (u' w' : V') :
    HasEdge (fun v' ↦ reindexNodeKind e (label (e.symm v'))) u' w' ↔
      HasEdge label (e.symm u') (e.symm w') := by
  constructor
  · rintro ⟨q, z', o', hq, hmem⟩
    cases hl : label (e.symm u') with
    | sink _ => simp [reindexNodeKind, hl] at hq
    | query q₀ z₀ o₀ =>
      simp only [reindexNodeKind, hl, NodeKind.query.injEq] at hq
      rcases hq with ⟨rfl, rfl, rfl⟩
      exact ⟨q₀, z₀, o₀, hl, by rcases hmem with rfl | rfl <;> simp⟩
  · rintro ⟨q, z, o, hl, hmem⟩
    refine ⟨q, e z, e o, by simp [reindexNodeKind, hl], ?_⟩
    rcases hmem with h | h
    · exact Or.inl (e.symm_apply_eq.mp h)
    · exact Or.inr (e.symm_apply_eq.mp h)

/-- Transport a linear branching program along an equivalence of its vertex set. -/
def reindex (e : V ≃ V') (P : LinearBP E α V) : LinearBP E α V' where
  source := e P.source
  label v' := reindexNodeKind e (P.label (e.symm v'))
  acyclic v' hv' := by
    have hback : ∀ a b,
        Relation.TransGen (HasEdge (fun v ↦ reindexNodeKind e (P.label (e.symm v)))) a b →
        Relation.TransGen (HasEdge P.label) (e.symm a) (e.symm b) := fun a b h ↦ by
      induction h with
      | single hs => exact .single ((hasEdge_reindex_iff e P.label _ _).mp hs)
      | tail _ hs ih => exact .tail ih ((hasEdge_reindex_iff e P.label _ _).mp hs)
    exact P.acyclic (e.symm v') (hback v' v' hv')
  reachable v' := by
    have hfwd : ∀ a b, Relation.ReflTransGen (HasEdge P.label) a b →
        Relation.ReflTransGen (HasEdge (fun v ↦ reindexNodeKind e (P.label (e.symm v))))
          (e a) (e b) := fun a b h ↦ by
      induction h with
      | refl => exact .refl
      | tail _ hs ih =>
        exact .tail ih ((hasEdge_reindex_iff e P.label (e _) (e _)).mpr (by simpa))
    simpa using hfwd P.source (e.symm v') (P.reachable (e.symm v'))

@[simp] theorem reindex_source (e : V ≃ V') (P : LinearBP E α V) :
    (P.reindex e).source = e P.source := by rfl

/-- Evaluating a reindexed linear branching program from `e v` agrees with evaluating `P` from
`v`. -/
theorem evalFrom_reindex [Finite V] [Finite V'] (e : V ≃ V') (P : LinearBP E α V)
    (v : V) (x : E) : (P.reindex e).evalFrom (e v) x = P.evalFrom v x := by
  induction v using P.wf_revEdge.induction with
  | h u ih =>
    cases hl : P.label u with
    | sink a =>
      have hl' : (P.reindex e).label (e u) = .sink a := by simp [reindex, reindexNodeKind, hl]
      rw [evalFrom_sink _ hl', evalFrom_sink _ hl]
    | query q z o =>
      have hl' : (P.reindex e).label (e u) = .query q (e z) (e o) := by
        simp [reindex, reindexNodeKind, hl]
      rw [evalFrom_query _ hl', evalFrom_query _ hl]
      split_ifs
      · exact ih z ⟨q, z, o, hl, Or.inl rfl⟩
      · exact ih o ⟨q, z, o, hl, Or.inr rfl⟩

@[simp] theorem eval_reindex [Finite V] [Finite V'] (e : V ≃ V') (P : LinearBP E α V) (x : E) :
    (P.reindex e).eval x = P.eval x := by
  simpa [eval] using evalFrom_reindex e P P.source x

/-! ### Explicit computation paths -/

/-- A directed path in `P` from `u` to `v`, recording at each step the queried linear form and
the branch bit `b : ZMod 2` taken (`0` for the `zero` child, `1` for the `one` child). -/
inductive Path (P : LinearBP E α V) : V → V → Type _ where
  /-- The empty path from `v` to `v`. -/
  | nil (v : V) : Path P v v
  /-- A step from `u` querying `q` along branch `b` to `w`, followed by `rest` from `w` to `v`. -/
  | cons {u w v z o : V} {q : Module.Dual (ZMod 2) E}
      (hl : P.label u = .query q z o) (b : ZMod 2)
      (hw : w = if b = 0 then z else o) (rest : Path P w v) : Path P u v

namespace Path

/-- Number of query edges along a path. -/
def length {P : LinearBP E α V} : ∀ {u v : V}, P.Path u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ _ _ rest => rest.length + 1

/-- The list of linear queries encountered along a path, in order from start to end. -/
def queries {P : LinearBP E α V} : ∀ {u v : V}, P.Path u v → List (Module.Dual (ZMod 2) E)
  | _, _, .nil _ => []
  | _, _, .cons (q := q) _ _ _ rest => q :: rest.queries

/-- The list of `(query, answer)` pairs encountered along a path. -/
def queryAnswers {P : LinearBP E α V} :
    ∀ {u v : V}, P.Path u v → List (Module.Dual (ZMod 2) E × ZMod 2)
  | _, _, .nil _ => []
  | _, _, .cons (q := q) _ b _ rest => (q, b) :: rest.queryAnswers

@[simp] theorem length_nil (P : LinearBP E α V) (v : V) :
    (Path.nil (P := P) v).length = 0 := by rfl
@[simp] theorem length_cons {P : LinearBP E α V} {u w v z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label u = .query q z o) (b : ZMod 2) (hw : w = if b = 0 then z else o)
    (rest : P.Path w v) : (Path.cons hl b hw rest).length = rest.length + 1 := by rfl
@[simp] theorem queries_nil (P : LinearBP E α V) (v : V) :
    (Path.nil (P := P) v).queries = [] := by rfl
@[simp] theorem queries_cons {P : LinearBP E α V} {u w v z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label u = .query q z o) (b : ZMod 2) (hw : w = if b = 0 then z else o)
    (rest : P.Path w v) : (Path.cons hl b hw rest).queries = q :: rest.queries := by rfl
@[simp] theorem queryAnswers_nil (P : LinearBP E α V) (v : V) :
    (Path.nil (P := P) v).queryAnswers = [] := by rfl
@[simp] theorem queryAnswers_cons {P : LinearBP E α V} {u w v z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label u = .query q z o) (b : ZMod 2) (hw : w = if b = 0 then z else o)
    (rest : P.Path w v) :
    (Path.cons hl b hw rest).queryAnswers = (q, b) :: rest.queryAnswers := by rfl

@[simp] theorem length_queries {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    p.queries.length = p.length := by
  induction p with | nil _ => rfl | cons _ _ _ _ ih => simp [ih]

@[simp] theorem length_queryAnswers {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    p.queryAnswers.length = p.length := by
  induction p with | nil _ => rfl | cons _ _ _ _ ih => simp [ih]

@[simp] theorem map_fst_queryAnswers {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    p.queryAnswers.map Prod.fst = p.queries := by
  induction p with | nil _ => rfl | cons _ _ _ _ ih => simp [ih]

private theorem queries_getElem_eq_fst {P : LinearBP E α V} {u v : V} (p : P.Path u v)
    (k : ℕ) (hk : k < p.queryAnswers.length) :
    p.queries[k]'(by simpa using hk) = p.queryAnswers[k].1 := by
  have h1 : (p.queryAnswers.map Prod.fst)[k]'(by simpa using hk) = p.queryAnswers[k].1 :=
    List.getElem_map Prod.fst
  rw [← h1]; congr 1; exact p.map_fst_queryAnswers.symm

/-- The subspace of `Module.Dual (ZMod 2) E` spanned by all queries along `p`. -/
@[expose]
def querySpace {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) E) :=
  Submodule.span (ZMod 2) {q | q ∈ p.queries}

/-- An input `x` follows a path `p` if every query along `p` evaluates on `x` to the branch bit
taken by `p`. -/
@[expose]
def Follows {P : LinearBP E α V} {u v : V} (p : P.Path u v) (x : E) : Prop :=
  ∀ qa ∈ p.queryAnswers, qa.1 x = qa.2

/-- The affine subset of inputs following path `p`. -/
@[expose]
def affineSet {P : LinearBP E α V} {u v : V} (p : P.Path u v) : Set E := {x | p.Follows x}

/-- The supporting vector space of `p`: the coannihilator of `p.querySpace`, consisting of all
vectors `x : E` on which every query along `p` vanishes. -/
@[expose]
def supportSpace {P : LinearBP E α V} {u v : V} (p : P.Path u v) : Submodule (ZMod 2) E :=
  p.querySpace.dualCoannihilator

theorem querySpace_eq_span {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    p.querySpace = Submodule.span (ZMod 2) {q | q ∈ p.queries} := rfl

@[simp] theorem querySpace_nil (P : LinearBP E α V) (v : V) :
    (Path.nil (P := P) v).querySpace = ⊥ := by
  simp [querySpace]

theorem querySpace_cons {P : LinearBP E α V} {u w v z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label u = .query q z o) (b : ZMod 2) (hw : w = if b = 0 then z else o)
    (rest : P.Path w v) :
    (Path.cons hl b hw rest).querySpace = Submodule.span (ZMod 2) {q} ⊔ rest.querySpace := by
  simp only [querySpace, queries_cons]
  rw [show {r | r ∈ q :: rest.queries} = {q} ∪ {r | r ∈ rest.queries} by ext; simp]
  exact Submodule.span_union _ _

theorem supportSpace_eq_dualCoannihilator {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    p.supportSpace = p.querySpace.dualCoannihilator := rfl

@[simp] theorem mem_affineSet {P : LinearBP E α V} {u v : V} (p : P.Path u v) (x : E) :
    x ∈ p.affineSet ↔ p.Follows x := Iff.rfl
@[simp] theorem follows_nil (P : LinearBP E α V) (v : V) (x : E) :
    (Path.nil (P := P) v).Follows x := by simp [Follows]
@[simp] theorem follows_cons {P : LinearBP E α V} {u w v z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label u = .query q z o) (b : ZMod 2) (hw : w = if b = 0 then z else o)
    (rest : P.Path w v) (x : E) :
    (Path.cons hl b hw rest).Follows x ↔ q x = b ∧ rest.Follows x := by simp [Follows]

/-- Membership characterization of `Path.supportSpace`: `x` belongs to `p.supportSpace` iff every
query along `p` vanishes on `x`. -/
theorem mem_supportSpace_iff {P : LinearBP E α V} {u v : V} (p : P.Path u v) (x : E) :
    x ∈ p.supportSpace ↔ ∀ q ∈ p.queries, q x = 0 := by
  rw [supportSpace, querySpace, Submodule.mem_dualCoannihilator]
  refine ⟨fun hx q hq ↦ hx q (Submodule.subset_span hq), fun hx φ hφ ↦ ?_⟩
  exact Submodule.span_induction (fun q hq ↦ hx q hq) (by simp)
    (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hφ

/-- Concatenate two compatible paths in `P`. -/
def append {P : LinearBP E α V} : ∀ {u v w : V}, P.Path u v → P.Path v w → P.Path u w
  | _, _, _, .nil _, p₂ => p₂
  | _, _, _, .cons hl b hw rest, p₂ => .cons hl b hw (rest.append p₂)

@[simp] theorem length_append {P : LinearBP E α V} {u v w : V} (p₁ : P.Path u v)
    (p₂ : P.Path v w) : (p₁.append p₂).length = p₁.length + p₂.length := by
  induction p₁ with
  | nil _ => simp [append]
  | cons _ _ _ _ ih => simp [append, ih, Nat.add_right_comm]

@[simp] theorem queries_append {P : LinearBP E α V} {u v w : V} (p₁ : P.Path u v)
    (p₂ : P.Path v w) : (p₁.append p₂).queries = p₁.queries ++ p₂.queries := by
  induction p₁ with | nil _ => rfl | cons _ _ _ _ ih => simp [append, ih]

@[simp] theorem queryAnswers_append {P : LinearBP E α V} {u v w : V} (p₁ : P.Path u v)
    (p₂ : P.Path v w) : (p₁.append p₂).queryAnswers = p₁.queryAnswers ++ p₂.queryAnswers := by
  induction p₁ with | nil _ => rfl | cons _ _ _ _ ih => simp [append, ih]

@[simp] theorem follows_append {P : LinearBP E α V} {u v w : V} (p₁ : P.Path u v) (p₂ : P.Path v w)
    (x : E) : (p₁.append p₂).Follows x ↔ p₁.Follows x ∧ p₂.Follows x := by
  simp [Follows, or_imp, forall_and]

/-- The query space of a concatenated path is the supremum of the query spaces of its segments. -/
theorem querySpace_append {P : LinearBP E α V} {u v w : V} (p₁ : P.Path u v) (p₂ : P.Path v w) :
    (p₁.append p₂).querySpace = p₁.querySpace ⊔ p₂.querySpace := by
  simp only [querySpace, queries_append, List.mem_append]
  exact Submodule.span_union {q | q ∈ p₁.queries} {q | q ∈ p₂.queries}

/-- Every path from `u` to `v` witnesses `Relation.ReflTransGen (HasEdge P.label) u v`. -/
theorem toReflTransGen {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    Relation.ReflTransGen (HasEdge P.label) u v := by
  induction p with
  | nil _ => exact .refl
  | cons hl b hw _ ih => exact .head ⟨_, _, _, hl, by split_ifs at hw <;> simp [hw]⟩ ih

/-- A nonempty path from `u` to `v` witnesses `Relation.TransGen (HasEdge P.label) u v`. -/
theorem toTransGen_of_pos {P : LinearBP E α V} {u v : V} (p : P.Path u v) (hp : 0 < p.length) :
    Relation.TransGen (HasEdge P.label) u v := by
  cases p with
  | nil _ => simp at hp
  | cons hl b hw rest =>
    exact .head' ⟨_, _, _, hl, by split_ifs at hw <;> simp [hw]⟩ rest.toReflTransGen

/-- In an acyclic branching program, every path from `v` to `v` is the empty path. -/
theorem eq_nil_of_end_eq {P : LinearBP E α V} {v : V} (p : P.Path v v) : p = .nil v := by
  cases p with
  | nil _ => rfl
  | cons hl b hw rest =>
    exact (P.acyclic v (toTransGen_of_pos (.cons hl b hw rest) (Nat.succ_pos _))).elim

/-- If `x` follows a path `p` from `u` to `v`, then evaluating `P` from `u` agrees with evaluating
`P` from `v`. -/
theorem evalFrom_eq_of_follows [Finite V] {P : LinearBP E α V} {u v : V}
    (p : P.Path u v) {x : E} (hx : p.Follows x) : P.evalFrom u x = P.evalFrom v x := by
  induction p with
  | nil _ => rfl
  | @cons u' w' v' z o q hl b hw rest ih =>
    rw [follows_cons] at hx; rw [evalFrom_query P hl, hx.1]
    have hstep : (if b = 0 then P.evalFrom z x else P.evalFrom o x) = P.evalFrom w' x := by
      split_ifs at hw ⊢ <;> subst hw <;> rfl
    rw [hstep]; exact ih hx.2

/-- If `x` follows a path `p` from `P.source` to `v`, then `P.eval x = P.evalFrom v x`. -/
theorem eval_eq_evalFrom_of_follows [Finite V] {P : LinearBP E α V} {v : V}
    (p : P.Path P.source v) {x : E} (hx : p.Follows x) : P.eval x = P.evalFrom v x :=
  p.evalFrom_eq_of_follows hx

/-- Two distinct paths between the same endpoints must diverge at some node on opposite branch
bits, so their affine sets are disjoint. -/
theorem disjoint_affineSet_of_ne {P : LinearBP E α V} {u v : V}
    {p₁ p₂ : P.Path u v} (hne : p₁ ≠ p₂) : Disjoint p₁.affineSet p₂.affineSet := by
  induction p₁ with
  | nil v => exact absurd (eq_nil_of_end_eq p₂).symm hne
  | cons hl₁ b₁ hw₁ rest₁ ih =>
    cases p₂ with
    | nil _ => exact absurd (eq_nil_of_end_eq (.cons hl₁ b₁ hw₁ rest₁)) hne
    | cons hl₂ b₂ hw₂ rest₂ =>
      injection hl₁.symm.trans hl₂ with hq hz ho; subst hq; subst hz; subst ho
      by_cases hb : b₁ = b₂
      · subst hb; have hw := hw₁.trans hw₂.symm; subst hw
        refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rw [mem_affineSet, follows_cons] at hx₁ hx₂
        exact Set.disjoint_left.mp (ih fun h ↦ hne (by subst h; rfl)) hx₁.2 hx₂.2
      · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
        rw [mem_affineSet, follows_cons] at hx₁ hx₂
        exact hb (hx₁.1.symm.trans hx₂.1)

/-- In characteristic 2, membership in `p.affineSet` is a coset of `p.supportSpace` around any
basepoint `b ∈ p.affineSet`. -/
theorem mem_affineSet_iff_add_mem_supportSpace {P : LinearBP E α V} {u v : V}
    (p : P.Path u v) {b : E} (hb : b ∈ p.affineSet) (x : E) :
    x ∈ p.affineSet ↔ x + b ∈ p.supportSpace := by
  rw [mem_affineSet, mem_supportSpace_iff]
  constructor
  · intro hx q hq
    rw [← p.map_fst_queryAnswers, List.mem_map] at hq
    rcases hq with ⟨⟨q', c⟩, hmem, rfl⟩
    rw [map_add, hx (q', c) hmem, hb (q', c) hmem, CharTwo.add_self_eq_zero]
  · intro hx qa hqa
    have h0 := hx qa.1 (p.map_fst_queryAnswers ▸ List.mem_map_of_mem hqa)
    rw [map_add, hb qa hqa, CharTwo.add_eq_zero] at h0; exact h0

/-- The affine subspace `p.supportSpace` shifted by a basepoint `b` following `p`. -/
def affineSubspace {P : LinearBP E α V} {u v : V} (p : P.Path u v) (b : E) :
    AffineSubspace (ZMod 2) E := AffineSubspace.mk' b p.supportSpace

@[simp] theorem direction_affineSubspace {P : LinearBP E α V} {u v : V} (p : P.Path u v) (b : E) :
    (p.affineSubspace b).direction = p.supportSpace := AffineSubspace.direction_mk' b p.supportSpace

/-- For any basepoint `b ∈ p.affineSet`, the carrier of `p.affineSubspace b` equals
`p.affineSet`. -/
theorem coe_affineSubspace {P : LinearBP E α V} {u v : V} (p : P.Path u v) {b : E}
    (hb : b ∈ p.affineSet) : (p.affineSubspace b : Set E) = p.affineSet := by
  ext x
  rw [SetLike.mem_coe, affineSubspace, AffineSubspace.mem_mk', vsub_eq_sub, sub_eq_add_zmod2,
    mem_affineSet_iff_add_mem_supportSpace p hb]

private theorem follows_of_forall_getElem {P : LinearBP E α V} {u v : V} (p : P.Path u v) {b : E}
    (h : ∀ i : Fin p.queries.length,
      p.queries[i] b = (p.queryAnswers[i.1]'(by simpa using i.isLt)).2) : p.Follows b := by
  intro qa hqa; rw [List.mem_iff_getElem] at hqa; rcases hqa with ⟨i, hi, rfl⟩
  have hi' : i < p.queries.length := by simpa using hi
  simpa [p.queries_getElem_eq_fst i hi] using h ⟨i, hi'⟩

end Path

/-! ### `pre`, `post`, and read-once conditions -/

/-- The subspace of `Module.Dual (ZMod 2) E` spanned by all queries appearing strictly before `v`
on paths in `P`. -/
@[expose]
def pre (P : LinearBP E α V) (v : V) : Submodule (ZMod 2) (Module.Dual (ZMod 2) E) :=
  Submodule.span (ZMod 2)
    {q | ∃ u z o, P.label u = .query q z o ∧ Relation.TransGen (HasEdge P.label) u v}

/-- The subspace of `Module.Dual (ZMod 2) E` spanned by all queries in the subprogram starting at
`v` (including `v` itself). -/
@[expose]
def post (P : LinearBP E α V) (v : V) : Submodule (ZMod 2) (Module.Dual (ZMod 2) E) :=
  Submodule.span (ZMod 2)
    {q | ∃ u z o, P.label u = .query q z o ∧ Relation.ReflTransGen (HasEdge P.label) v u}

/-- `pre` is monotone along directed edges of `P`. -/
theorem pre_mono {P : LinearBP E α V} {u v : V} (h : HasEdge P.label u v) : P.pre u ≤ P.pre v :=
  Submodule.span_mono fun _ ⟨w, z, o, hl, hwu⟩ ↦ ⟨w, z, o, hl, .tail hwu h⟩

/-- `pre` is monotone along directed reachability in `P`. -/
theorem pre_mono_reflTransGen {P : LinearBP E α V} {u v : V}
    (h : Relation.ReflTransGen (HasEdge P.label) u v) : P.pre u ≤ P.pre v := by
  induction h with | refl => exact le_rfl | tail _ hs ih => exact ih.trans (pre_mono hs)

/-- The query at `u` lies in `P.pre v` for every outgoing neighbor `v` of `u`. -/
theorem mem_pre_of_edge {P : LinearBP E α V} {u v z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label u = .query q z o) (h : HasEdge P.label u v) : q ∈ P.pre v :=
  Submodule.subset_span ⟨u, z, o, hl, .single h⟩

/-- The query at `v` belongs to `P.post v`. -/
theorem mem_post_self {P : LinearBP E α V} {v z o : V} {q : Module.Dual (ZMod 2) E}
    (hl : P.label v = .query q z o) : q ∈ P.post v :=
  Submodule.subset_span ⟨v, z, o, hl, .refl⟩

/-- `post` is antitone along directed edges of `P`. -/
theorem post_anti {P : LinearBP E α V} {u v : V} (h : HasEdge P.label u v) : P.post v ≤ P.post u :=
  Submodule.span_mono fun _ ⟨w, z, o, hl, hvw⟩ ↦ ⟨w, z, o, hl, .head h hvw⟩

/-- The query space of any path ending at `v` is contained in `P.pre v`. -/
theorem Path.querySpace_le_pre {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    p.querySpace ≤ P.pre v := by
  induction p with
  | nil _ => simp [Path.querySpace]
  | @cons u' w' v' z o q hl b hw rest ih =>
    have hedge : HasEdge P.label u' w' := ⟨q, z, o, hl, by split_ifs at hw <;> simp [hw]⟩
    rw [Path.querySpace, Path.queries_cons]
    refine Submodule.span_le.mpr fun q' hq' ↦ ?_
    rcases List.mem_cons.mp hq' with rfl | hmem
    · exact Submodule.subset_span ⟨u', z, o, hl, .head' hedge rest.toReflTransGen⟩
    · exact ih (Submodule.subset_span hmem)

/-- A linear branching program `P` is weakly read-once if every query `q` at an inner node `v` is
outside `P.pre v`. -/
@[expose]
def IsWeaklyReadOnce (P : LinearBP E α V) : Prop :=
  ∀ v q z o, P.label v = .query q z o → q ∉ P.pre v

/-- A linear branching program `P` is strongly read-once if it is weakly read-once and
`P.pre v ⊓ P.post v = ⊥` for every vertex `v`. -/
@[expose]
def IsStronglyReadOnce (P : LinearBP E α V) : Prop :=
  P.IsWeaklyReadOnce ∧ ∀ v : V, P.pre v ⊓ P.post v = ⊥

/-- Equivalent characterization of `IsStronglyReadOnce`: all node queries are nonzero and
`P.pre v ⊓ P.post v = ⊥` at every vertex `v`. -/
theorem isStronglyReadOnce_iff_ne_zero_and_disjoint (P : LinearBP E α V) :
    P.IsStronglyReadOnce ↔
      (∀ v q z o, P.label v = .query q z o → q ≠ 0) ∧ ∀ v : V, P.pre v ⊓ P.post v = ⊥ := by
  refine ⟨fun ⟨hw, hd⟩ ↦ ⟨fun v q z o hl hq ↦ hw v q z o hl (hq ▸ Submodule.zero_mem _), hd⟩,
    fun ⟨hnz, hd⟩ ↦ ⟨fun v q z o hl hmem ↦ hnz v q z o hl ?_, hd⟩⟩
  have hinf : q ∈ P.pre v ⊓ P.post v := ⟨hmem, mem_post_self hl⟩
  rwa [hd v, Submodule.mem_bot] at hinf

/-- Every strongly read-once linear branching program is weakly read-once. -/
theorem IsStronglyReadOnce.isWeaklyReadOnce {P : LinearBP E α V} (h : P.IsStronglyReadOnce) :
    P.IsWeaklyReadOnce := h.1

private theorem zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 := by
  fin_cases c
  · exact absurd rfl hc
  · rfl

private theorem linearIndependent_of_prefix_not_mem {M : Type*} [AddCommGroup M]
    [Module (ZMod 2) M] (l : List M)
    (hnot : ∀ i : Fin l.length,
      l[i] ∉ Submodule.span (ZMod 2) {x | ∃ j : Fin l.length, j.1 < i.1 ∧ l[j] = x}) :
    LinearIndependent (ZMod 2) (fun i : Fin l.length ↦ l[i]) := by
  rw [Fintype.linearIndependent_iff]; intro g hg; by_contra hne; push Not at hne
  have hS : (Finset.univ.filter (fun i : Fin l.length ↦ g i ≠ 0)).Nonempty := by
    rcases hne with ⟨i, hi⟩; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let m : Fin l.length := (Finset.univ.filter (fun i : Fin l.length ↦ g i ≠ 0)).max' hS
  have hm_one : g m = 1 := zmod2_eq_one_of_ne_zero (Finset.mem_filter.mp (Finset.max'_mem _ hS)).2
  have hm_max : ∀ j : Fin l.length, g j ≠ 0 → j ≤ m := fun j hj ↦
    Finset.le_max' _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  have hsum_split : l[m] + ∑ j ∈ Finset.univ.erase m, g j • l[j] = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), hm_one, one_smul] at hg; exact hg
  have hl_eq : l[m] = ∑ j ∈ Finset.univ.erase m, g j • l[j] :=
    (eq_neg_of_add_eq_zero_left hsum_split).trans
      (by simpa using sub_eq_add_zmod2 (0 : M) (∑ j ∈ Finset.univ.erase m, g j • l[j]))
  refine hnot m (hl_eq ▸ Submodule.sum_mem _ fun j hj ↦ ?_)
  by_cases hgj : g j = 0
  · simp [hgj]
  · have hjlt : j.1 < m.1 := lt_of_le_of_ne (hm_max j hgj)
      (fun h ↦ Finset.ne_of_mem_erase hj (Fin.ext h))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hjlt, rfl⟩)

private theorem path_query_exists_node {P : LinearBP E α V} :
    ∀ {u v : V} (p : P.Path u v) (i : Fin p.queries.length),
      ∃ x z o, P.label x = .query p.queries[i] z o ∧
        Relation.ReflTransGen (HasEdge P.label) u x ∧
        ∀ j : Fin p.queries.length, j.1 < i.1 → p.queries[j] ∈ P.pre x := by
  intro u v p
  induction p with
  | nil _ => intro i; exact Fin.elim0 i
  | @cons u w v z o q hl b hw rest ih =>
    have hedge : HasEdge P.label u w := ⟨q, z, o, hl, by split_ifs at hw <;> simp [hw]⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      exact ⟨u, z, o, by simpa [Path.queries] using hl, .refl,
        fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩
    | succ k =>
      rcases ih k with ⟨x, z', o', hx, hwx, hprev⟩
      refine ⟨x, z', o', by simpa [Path.queries] using hx, .head hedge hwx, fun j hj ↦ ?_⟩
      cases j using Fin.cases with
      | zero => exact pre_mono_reflTransGen hwx (mem_pre_of_edge hl hedge)
      | succ j' => exact hprev j' (Nat.lt_of_succ_lt_succ hj)

/-- In a weakly read-once linear branching program, the sequence of queries along any path is
linearly independent over `ZMod 2`. -/
theorem IsWeaklyReadOnce.linearIndependent_queries {P : LinearBP E α V}
    (hP : P.IsWeaklyReadOnce) {u v : V} (p : P.Path u v) :
    LinearIndependent (ZMod 2) (fun i : Fin p.queries.length ↦ p.queries[i]) := by
  refine linearIndependent_of_prefix_not_mem p.queries fun i hmem ↦ ?_
  rcases path_query_exists_node p i with ⟨x, z, o, hx, _, hprev⟩
  have hle : Submodule.span (ZMod 2)
      {y | ∃ j : Fin p.queries.length, j.1 < i.1 ∧ p.queries[j] = y} ≤ P.pre x :=
    Submodule.span_le.mpr fun _ ⟨j, hj, hjeq⟩ ↦ hjeq ▸ hprev j hj
  exact hP x p.queries[i] z o hx (hle hmem)

/-- In a weakly read-once linear branching program, the dimension of a path's query space equals
the path length. -/
theorem IsWeaklyReadOnce.finrank_querySpace {P : LinearBP E α V}
    (hP : P.IsWeaklyReadOnce) {u v : V} (p : P.Path u v) :
    Module.finrank (ZMod 2) p.querySpace = p.length := by
  have hli := hP.linearIndependent_queries p
  rw [Path.querySpace, ← list_range_eq_mem p.queries, finrank_span_eq_card hli,
    Fintype.card_fin, Path.length_queries]

/-- If a vector `b` vanishes on `P.post v`, then shifting an input by `b` does not affect the
evaluation of `P` starting from `v`. -/
theorem evalFrom_add_of_post_eq_zero [Finite V] {P : LinearBP E α V} {v : V} {b : E}
    (hb : ∀ q ∈ P.post v, q b = 0) (y : E) : P.evalFrom v (y + b) = P.evalFrom v y := by
  induction v using P.wf_revEdge.induction with
  | h u ih =>
    cases hl : P.label u with
    | sink a => rw [evalFrom_sink _ hl, evalFrom_sink _ hl]
    | query q z o =>
      rw [evalFrom_query _ hl, evalFrom_query _ hl]
      have hqadd : q (y + b) = q y := by simp [hb q (mem_post_self hl)]
      rw [hqadd]; split_ifs
      · exact ih z ⟨q, z, o, hl, Or.inl rfl⟩ fun q' hq' ↦
          hb q' (post_anti ⟨q, z, o, hl, Or.inl rfl⟩ hq')
      · exact ih o ⟨q, z, o, hl, Or.inr rfl⟩ fun q' hq' ↦
          hb q' (post_anti ⟨q, z, o, hl, Or.inr rfl⟩ hq')

/-! ### Section 2: Canonical affine subspaces and canonical shifts -/

section Canonical

variable [Finite E]

/-- On a finite `ZMod 2`-vector space `E`, the dual annihilator of `p.supportSpace` recovers
`p.querySpace`. -/
theorem Path.supportSpace_dualAnnihilator {P : LinearBP E α V} {u v : V} (p : P.Path u v) :
    p.supportSpace.dualAnnihilator = p.querySpace := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  exact Subspace.dualCoannihilator_dualAnnihilator_eq (W := p.querySpace)

/-- In a weakly read-once linear branching program on a finite `ZMod 2`-vector space `E`, the
dimension of a path's supporting vector space plus the path length equals `finrank E`. -/
theorem IsWeaklyReadOnce.finrank_supportSpace {P : LinearBP E α V}
    (hP : P.IsWeaklyReadOnce) {u v : V} (p : P.Path u v) :
    Module.finrank (ZMod 2) p.supportSpace + p.length = Module.finrank (ZMod 2) E := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq (K := ZMod 2) (V := E) p.querySpace
  rw [hP.finrank_querySpace p, add_comm] at hsum; exact hsum

/-- In a weakly read-once linear branching program on a finite `ZMod 2`-vector space `E`, every
path has length at most `finrank E`. -/
theorem IsWeaklyReadOnce.path_length_le_finrank {P : LinearBP E α V}
    (hP : P.IsWeaklyReadOnce) {u v : V} (p : P.Path u v) :
    p.length ≤ Module.finrank (ZMod 2) E := by
  have h := hP.finrank_supportSpace p; omega

/-- A shift `b : E` is canonical for a path `p` ending at `v` if `b` follows `p` and every query
in `P.post v` vanishes on `b`. -/
@[expose]
def Path.IsCanonicalShift {P : LinearBP E α V} {u v : V} (p : P.Path u v) (b : E) : Prop :=
  p.Follows b ∧ ∀ q ∈ P.post v, q b = 0

/-- Given linearly independent linear forms `qs` whose span is disjoint from a dual subspace `W`,
there exists `b : E` taking prescribed values `bs` on `qs` while vanishing on `W`. -/
theorem exists_eval_eq_of_disjoint {qs : List (Module.Dual (ZMod 2) E)}
    {bs : Fin qs.length → ZMod 2}
    (hli : LinearIndependent (ZMod 2) (fun i : Fin qs.length ↦ qs[i]))
    {W : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)}
    (hdisj : Disjoint (Submodule.span (ZMod 2) {q | q ∈ qs}) W) :
    ∃ b : E, (∀ i : Fin qs.length, qs[i] b = bs i) ∧ ∀ q ∈ W, q b = 0 := by
  classical
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  let bW := Module.Basis.ofVectorSpace (ZMod 2) W
  have hWspan :
      Submodule.span (ZMod 2) (Set.range (fun j ↦ (bW j : Module.Dual (ZMod 2) E))) = W := by
    calc
      Submodule.span (ZMod 2) (Set.range (fun j ↦ (bW j : Module.Dual (ZMod 2) E)))
        = Submodule.map W.subtype (Submodule.span (ZMod 2) (Set.range bW)) := by
          rw [Submodule.map_span, ← Set.range_comp]; rfl
      _ = Submodule.map W.subtype ⊤ := by rw [bW.span_eq]
      _ = W := Submodule.map_subtype_top W
  have hliW : LinearIndependent (ZMod 2) (fun j ↦ (bW j : Module.Dual (ZMod 2) E)) :=
    bW.linearIndependent.map' W.subtype W.ker_subtype
  have hdisj' : Disjoint (Submodule.span (ZMod 2) (Set.range (fun i : Fin qs.length ↦ qs[i])))
      (Submodule.span (ZMod 2) (Set.range (fun j ↦ (bW j : Module.Dual (ZMod 2) E)))) := by
    rwa [list_range_eq_mem qs, hWspan]
  have hliSum := LinearIndependent.sum_type hli hliW hdisj'
  let I := Module.Basis.ofVectorSpaceIndex (ZMod 2) W
  let fsum : Fin qs.length ⊕ I → Module.Dual (ZMod 2) E :=
    Sum.elim (fun i ↦ qs[i]) (fun j ↦ (bW j : Module.Dual (ZMod 2) E))
  let vals : Fin qs.length ⊕ I → ZMod 2 := Sum.elim bs (fun _ ↦ 0)
  let S : Submodule (ZMod 2) (Module.Dual (ZMod 2) E) := Submodule.span (ZMod 2) (Set.range fsum)
  let bS := Module.Basis.span hliSum
  let ψS : S →ₗ[ZMod 2] ZMod 2 := bS.constr (ZMod 2) vals
  obtain ⟨π, hπ⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let ψ : Module.Dual (ZMod 2) (Module.Dual (ZMod 2) E) := ψS.comp π
  let b : E := (Module.evalEquiv (ZMod 2) E).symm ψ
  have hval : ∀ t, fsum t b = vals t := fun t ↦ by
    have hmem : fsum t ∈ S := Submodule.subset_span ⟨t, rfl⟩
    have hπeq : π (fsum t) = ⟨fsum t, hmem⟩ := by
      simpa using LinearMap.congr_fun hπ ⟨fsum t, hmem⟩
    have hbSt : bS t = ⟨fsum t, hmem⟩ :=
      Subtype.ext (by simp only [bS, Module.Basis.span_apply]; rfl)
    calc
      fsum t b = ψ (fsum t) := by simp [b]
      _ = ψS (π (fsum t)) := rfl
      _ = ψS (bS t) := by rw [hπeq, ← hbSt]
      _ = vals t := by simp [ψS]
  refine ⟨b, fun i ↦ hval (Sum.inl i), fun q hq ↦ ?_⟩
  rw [← hWspan] at hq
  exact Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ hval (Sum.inr j)) (by simp)
    (fun _ _ _ _ hx hy ↦ by simp [hx, hy]) (fun _ _ _ hx ↦ by simp [hx]) hq

/-- In a strongly read-once linear branching program on a finite `ZMod 2`-vector space `E`, every
path `p` ending at `v` admits a canonical shift `b` following `p` and annihilating `P.post v`. -/
theorem IsStronglyReadOnce.exists_canonicalShift {P : LinearBP E α V}
    (hP : P.IsStronglyReadOnce) {u v : V} (p : P.Path u v) :
    ∃ b : E, p.IsCanonicalShift b := by
  have hli := hP.isWeaklyReadOnce.linearIndependent_queries p
  have hdisj : Disjoint p.querySpace (P.post v) :=
    disjoint_iff.mpr (le_antisymm ((inf_le_inf_right _ p.querySpace_le_pre).trans
      (le_of_eq (hP.2 v))) bot_le)
  let bs : Fin p.queries.length → ZMod 2 := fun i ↦
    (p.queryAnswers[i.1]'(by simpa using i.isLt)).2
  obtain ⟨b, hb_eq, hb_post⟩ := exists_eval_eq_of_disjoint hli hdisj (bs := bs)
  exact ⟨b, p.follows_of_forall_getElem hb_eq, hb_post⟩

/-- In a weakly read-once linear branching program on a finite `ZMod 2`-vector space `E`, every
path `p` is followed by at least one input `b : E`. -/
theorem IsWeaklyReadOnce.exists_follows {P : LinearBP E α V}
    (hP : P.IsWeaklyReadOnce) {u v : V} (p : P.Path u v) :
    ∃ b : E, p.Follows b := by
  have hli := hP.linearIndependent_queries p
  let bs : Fin p.queries.length → ZMod 2 := fun i ↦
    (p.queryAnswers[i.1]'(by simpa using i.isLt)).2
  obtain ⟨b, hb_eq, _⟩ := exists_eval_eq_of_disjoint hli (W := ⊥) disjoint_bot_right (bs := bs)
  exact ⟨b, p.follows_of_forall_getElem hb_eq⟩

end Canonical

end Core

end LinearBP

/-! ### Section 3: Standard `d`-mixedness, `d`-affine mixedness, and worst-case lower bounds -/

section Mixedness

/-- The support of a Boolean vector `c : Fin n → ZMod 2`, consisting of all coordinates where
`c i ≠ 0`. -/
def supportVec {n : ℕ} (c : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ c i ≠ 0

/-- The domain of a partial assignment `σ : Fin n → Option (ZMod 2)`: the coordinates where `σ`
is defined. -/
def partialDom {n : ℕ} (σ : Fin n → Option (ZMod 2)) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ (σ i).isSome

/-- An assignment `x : Fin n → ZMod 2` is consistent with a partial assignment `σ` if `x i = b`
whenever `σ i = some b`. -/
def ConsistentWith {n : ℕ} (x : Fin n → ZMod 2) (σ : Fin n → Option (ZMod 2)) : Prop :=
  ∀ i b, σ i = some b → x i = b

/-- Override an assignment `z` on the domain of a partial assignment `σ`. -/
def override {n : ℕ} (σ : Fin n → Option (ZMod 2)) (z : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ (σ i).getD (z i)

@[simp] theorem mem_supportVec {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    i ∈ supportVec c ↔ c i ≠ 0 := by simp [supportVec]
@[simp] theorem mem_partialDom {n : ℕ} (σ : Fin n → Option (ZMod 2)) (i : Fin n) :
    i ∈ partialDom σ ↔ (σ i).isSome := by simp [partialDom]
/-- Overriding `z` by a partial assignment `σ` produces an assignment consistent with `σ`. -/
theorem consistentWith_override {n : ℕ} (σ : Fin n → Option (ZMod 2)) (z : Fin n → ZMod 2) :
    ConsistentWith (override σ z) σ := fun i b h ↦ by simp [override, h]

/-- A Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is `d`-mixed if for every two distinct
partial assignments `σ` and `τ` sharing the same domain of size at most `n - d`, the restrictions
of `f` under `σ` and `τ` differ on some completion `z`. -/
@[expose]
def IsMixed {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (σ τ : Fin n → Option (ZMod 2)),
    partialDom σ = partialDom τ → (partialDom σ).card ≤ n - d → σ ≠ τ →
    ∃ z : Fin n → ZMod 2, f (override σ z) ≠ f (override τ z)

/-- Equivalent shift characterization of `d`-mixedness: `f` is
`d`-mixed iff for every partial assignment `σ` of domain size at most `n - d` and every nonzero
shift `c` supported inside `partialDom σ`, there is `x` consistent with `σ` such that
`f x ≠ f (x + c)`. -/
theorem isMixed_iff_exists_shift {n : ℕ} (d : ℕ) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMixed d f ↔
      ∀ (σ : Fin n → Option (ZMod 2)), (partialDom σ).card ≤ n - d →
        ∀ (c : Fin n → ZMod 2), c ≠ 0 → supportVec c ⊆ partialDom σ →
          ∃ x : Fin n → ZMod 2, ConsistentWith x σ ∧ f x ≠ f (x + c) := by
  constructor
  · intro hmix σ hcard c hc hsupp
    let τ : Fin n → Option (ZMod 2) := fun i ↦ (σ i).map (· + c i)
    have hdom : partialDom σ = partialDom τ := by ext i; simp [τ]
    have hne : σ ≠ τ := by
      intro heq; apply hc; ext i
      by_cases hci : c i = 0
      · exact hci
      · have hmem := hsupp ((mem_supportVec c i).mpr hci)
        rw [mem_partialDom, Option.isSome_iff_exists] at hmem
        rcases hmem with ⟨b, hb⟩
        have hi := congrFun heq i
        simp only [τ, hb, Option.map_some, Option.some.injEq] at hi
        simpa [← add_assoc, CharTwo.add_self_eq_zero] using (congrArg (fun y ↦ b + y) hi).symm
    obtain ⟨z, hz⟩ := hmix σ τ hdom hcard hne
    refine ⟨override σ z, consistentWith_override σ z, ?_⟩
    have hadd : override σ z + c = override τ z := by
      ext i; cases hσ : σ i with
      | none =>
        have hci : c i = 0 := by
          by_contra hci
          have hmem := hsupp ((mem_supportVec c i).mpr hci); simp [hσ] at hmem
        simp [override, τ, hσ, hci]
      | some b => simp [override, τ, hσ]
    rwa [hadd]
  · intro hshift σ τ hdom hcard hne
    let c : Fin n → ZMod 2 := fun i ↦
      match σ i, τ i with | some a, some b => a + b | _, _ => 0
    have hsupp : supportVec c ⊆ partialDom σ := fun i hi ↦ by
      rw [mem_supportVec] at hi; rw [mem_partialDom]
      cases hσ : σ i with | none => simp [c, hσ] at hi | some _ => simp
    have hc : c ≠ 0 := by
      intro hc0; apply hne; ext i
      have hdom_i : (σ i).isSome ↔ (τ i).isSome := by
        simpa [mem_partialDom] using Finset.ext_iff.mp hdom i
      cases hσ : σ i with
      | none => cases hτ : τ i with | none => rfl | some _ => simp [hσ, hτ] at hdom_i
      | some a =>
        cases hτ : τ i with
        | none => simp [hσ, hτ] at hdom_i
        | some b =>
          have hci : a + b = 0 := by simpa [c, hσ, hτ] using congrFun hc0 i
          rw [CharTwo.add_eq_zero] at hci; simp [hci]
    obtain ⟨x, hx, hfx⟩ := hshift σ hcard c hc hsupp
    refine ⟨x, ?_⟩
    have h1 : override σ x = x := by
      ext i; cases hσ : σ i with
      | none => simp [override, hσ] | some a => simp [override, hσ, hx i a hσ]
    have h2 : override τ x = x + c := by
      ext i
      have hdom_i : (σ i).isSome ↔ (τ i).isSome := by
        simpa [mem_partialDom] using Finset.ext_iff.mp hdom i
      cases hσ : σ i with
      | none => cases hτ : τ i with
        | none => simp [override, c, hσ, hτ] | some _ => simp [hσ, hτ] at hdom_i
      | some a => cases hτ : τ i with
        | none => simp [hσ, hτ] at hdom_i
        | some b =>
          simp [override, c, hσ, hτ, hx i a hσ, ← add_assoc, CharTwo.add_self_eq_zero]
    rwa [h1, h2]

/-- A Boolean function `f : E → ZMod 2` on a `ZMod 2`-vector space `E` is `d`-affine mixed if
for every nonempty affine subspace `S` of dimension at least `d` and every shift vector `c`
outside `S.direction`, there exists `x ∈ S` with `f x ≠ f (x + c)`. -/
@[expose]
def IsAffineMixed {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ (S : AffineSubspace (ZMod 2) E), (S : Set E).Nonempty →
    d ≤ Module.finrank (ZMod 2) S.direction → ∀ c : E, c ∉ S.direction →
      ∃ x ∈ S, f x ≠ f (x + c)

/-- Every `d`-affine mixed function on `Fin n → ZMod 2` is `d`-mixed. -/
theorem IsAffineMixed.isMixed {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsAffineMixed d f) : IsMixed d f := by
  rw [isMixed_iff_exists_shift]
  intro σ hcard c hc hsupp
  by_cases hdn : n < d
  · have hemp : partialDom σ = ∅ := Finset.card_eq_zero.mp (by omega)
    exfalso; apply hc; ext i; by_contra hci
    have := hsupp ((mem_supportVec c i).mpr hci); simp [hemp] at this
  have hdn' : d ≤ n := Nat.le_of_not_lt hdn
  let W : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    { carrier := {y | ∀ i ∈ partialDom σ, y i = 0}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi] }
  let b : Fin n → ZMod 2 := override σ 0
  let S : AffineSubspace (ZMod 2) (Fin n → ZMod 2) := AffineSubspace.mk' b W
  let C : Finset (Fin n) := (partialDom σ)ᶜ
  have hW_finrank : Module.finrank (ZMod 2) W = C.card := by
    let e : W ≃ₗ[ZMod 2] (C → ZMod 2) :=
      { toFun := fun y i ↦ y.1 i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun g ↦
          ⟨fun i ↦ if hi : i ∈ C then g ⟨i, hi⟩ else 0, fun i hi ↦ by
            have hnot : i ∉ C := by simp [C, hi]
            simp [hnot]⟩
        left_inv := fun y ↦ by
          ext i; by_cases hi : i ∈ C
          · simp [hi]
          · have hi' : i ∈ partialDom σ := not_not.mp (Finset.mem_compl.not.mp hi)
            simp [hi, y.2 i hi']
        right_inv := fun g ↦ by ext ⟨i, hi⟩; simp [hi] }
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  have hdim : d ≤ Module.finrank (ZMod 2) S.direction := by
    rw [AffineSubspace.direction_mk', hW_finrank]
    have htot : (partialDom σ).card + C.card = n := by
      have := Finset.card_add_card_compl (partialDom σ)
      simpa only [C, Fintype.card_fin] using this
    omega
  have hc_not : c ∉ S.direction := by
    rw [AffineSubspace.direction_mk']
    intro hcW; apply hc; ext i
    by_cases hci : c i = 0
    · exact hci
    · exact hcW i (hsupp ((mem_supportVec c i).mpr hci))
  obtain ⟨x, hxS, hfx⟩ := hf S ⟨b, AffineSubspace.self_mem_mk' b W⟩ hdim c hc_not
  refine ⟨x, fun i a hσ ↦ ?_, hfx⟩
  have hxW : x - b ∈ W := by simpa [S, AffineSubspace.mem_mk', vsub_eq_sub] using hxS
  have hdiff : x i - b i = 0 := hxW i (by simp [hσ])
  rw [sub_eq_zero] at hdiff; simpa [b, override, hσ] using hdiff

namespace LinearBP

/-- A linear branching program on `Fin n → ZMod 2` is a standard branching program if every query
at an inner node is a single coordinate projection `LinearMap.proj i`. -/
@[expose]
def IsStandardBP {n : ℕ} {α V : Type*} (P : LinearBP (Fin n → ZMod 2) α V) : Prop :=
  ∀ v q z o, P.label v = .query q z o → ∃ i : Fin n, q = LinearMap.proj i

/-- For a standard branching program (querying single coordinates), being weakly read-once is
equivalent to being strongly read-once. -/
theorem IsStandardBP.isWeaklyReadOnce_iff_isStronglyReadOnce {n : ℕ} {α V : Type*}
    {P : LinearBP (Fin n → ZMod 2) α V} (hstd : P.IsStandardBP) :
    P.IsWeaklyReadOnce ↔ P.IsStronglyReadOnce := by
  refine ⟨fun hw ↦ ⟨hw, fun v ↦ eq_bot_iff.mpr fun φ ⟨hpre, hpost⟩ ↦ ?_⟩,
    IsStronglyReadOnce.isWeaklyReadOnce⟩
  let S₁ : Set (Fin n) := {i | ∃ u z o, P.label u = .query (LinearMap.proj i) z o ∧
    Relation.TransGen (HasEdge P.label) u v}
  let S₂ : Set (Fin n) := {i | ∃ u z o, P.label u = .query (LinearMap.proj i) z o ∧
    Relation.ReflTransGen (HasEdge P.label) v u}
  have hdisjS : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun i ⟨u₁, z₁, o₁, hl₁, hu₁⟩
      ⟨u₂, z₂, o₂, hl₂, hu₂⟩ ↦
    hw u₂ _ z₂ o₂ hl₂ (Submodule.subset_span ⟨u₁, z₁, o₁, hl₁, hu₁.trans_left hu₂⟩)
  have hpre_le : P.pre v ≤ Submodule.span (ZMod 2)
      ((fun j : Fin n ↦ (LinearMap.proj j : Module.Dual (ZMod 2) (Fin n → ZMod 2))) '' S₁) :=
    Submodule.span_le.mpr fun q ⟨u, z, o, hl, huv⟩ ↦ by
      rcases hstd u q z o hl with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, ⟨u, z, o, hl, huv⟩, rfl⟩
  have hpost_le : P.post v ≤ Submodule.span (ZMod 2)
      ((fun j : Fin n ↦ (LinearMap.proj j : Module.Dual (ZMod 2) (Fin n → ZMod 2))) '' S₂) :=
    Submodule.span_le.mpr fun q ⟨u, z, o, hl, hvu⟩ ↦ by
      rcases hstd u q z o hl with ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, ⟨u, z, o, hl, hvu⟩, rfl⟩
  have hzero_on : ∀ i : Fin n, φ (Pi.single i 1) = 0 := fun i ↦ by
    by_cases hi : i ∈ S₁
    · have hi₂ : i ∉ S₂ := Set.disjoint_left.mp hdisjS hi
      exact Submodule.span_induction
        (fun _ ⟨j, hj, hjeq⟩ ↦ by
          have hne : j ≠ i := fun h ↦ hi₂ (h ▸ hj)
          rw [← hjeq]; simp [Pi.single_eq_of_ne hne])
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
        (hpost_le hpost)
    · exact Submodule.span_induction
        (fun _ ⟨j, hj, hjeq⟩ ↦ by
          have hne : j ≠ i := fun h ↦ hi (h ▸ hj)
          rw [← hjeq]; simp [Pi.single_eq_of_ne hne])
        (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha])
        (hpre_le hpre)
  rw [Submodule.mem_bot]; apply LinearMap.ext; intro x
  have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : ZMod 2) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [hx, map_sum]; simp [hzero_on]

/-! ### Worst-case lower bounds via complete binary prefix trees -/

section LowerBounds

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {V : Type*}

private theorem exists_path_of_no_sink {P : LinearBP E (ZMod 2) V} {m : ℕ}
    (hnosink : ∀ (k : ℕ) (v : V) (p : P.Path P.source v), p.length = k →
      k < m → ∀ a, P.label v ≠ .sink a) :
    ∀ (k : ℕ), k ≤ m → ∀ (bs : List (ZMod 2)), bs.length = k →
      ∃ (v : V) (p : P.Path P.source v), p.queryAnswers.map Prod.snd = bs := by
  intro k hk
  induction k with
  | zero =>
    intro bs hbs; cases bs with
    | nil => exact ⟨P.source, .nil P.source, rfl⟩ | cons _ _ => simp at hbs
  | succ k ih =>
    intro bs hbs
    cases hrev : bs.reverse with
    | nil =>
      have hnil : bs = [] := by simpa using congrArg List.reverse hrev
      subst hnil; simp at hbs
    | cons b rs =>
      have hbs_eq : bs = rs.reverse ++ [b] := by
        simpa [List.reverse_cons] using congrArg List.reverse hrev
      have hrs_len : rs.reverse.length = k := by
        have hlen := congrArg List.length hbs_eq
        rw [hbs, List.length_append, List.length_singleton, List.length_reverse] at hlen
        rw [List.length_reverse]; omega
      obtain ⟨v, p, hp⟩ := ih (Nat.le_of_succ_le hk) rs.reverse hrs_len
      have hplen : p.length = k := by simpa [hrs_len] using congrArg List.length hp
      cases hl : P.label v with
      | sink a => exact absurd hl (hnosink k v p hplen (Nat.lt_of_succ_le hk) a)
      | query q z o =>
        let w : V := if b = 0 then z else o
        refine ⟨w, p.append (.cons hl b rfl (.nil w)), ?_⟩
        rw [Path.queryAnswers_append, List.map_append, hp, hbs_eq]; rfl

private theorem size_ge_of_complete_prefix_tree [Fintype V] {P : LinearBP E (ZMod 2) V} (m : ℕ)
    (hnosink : ∀ (v : V) (p : P.Path P.source v), p.length < m → ∀ a, P.label v ≠ .sink a)
    (huniq : ∀ (v : V) (p₁ p₂ : P.Path P.source v),
      p₁.length < m → p₂.length < m → p₁ = p₂) :
    2 ^ m - 1 ≤ Fintype.card V := by
  classical
  have hex : ∀ (k : Fin m) (bs : Fin k.1 → ZMod 2),
      ∃ (v : V) (p : P.Path P.source v), p.queryAnswers.map Prod.snd = List.ofFn bs :=
    fun k bs ↦ exists_path_of_no_sink (fun _ v p hlen hkm ↦ hnosink v p (hlen.symm ▸ hkm))
      k.1 (Nat.le_of_lt k.isLt) (List.ofFn bs) List.length_ofFn
  let nodeOf : ((k : Fin m) × (Fin k.1 → ZMod 2)) → V := fun t ↦ (hex t.1 t.2).choose
  have hinj : Function.Injective nodeOf := by
    rintro ⟨k₁, bs₁⟩ ⟨k₂, bs₂⟩ hv
    obtain ⟨p₁, hp₁⟩ := (hex k₁ bs₁).choose_spec
    obtain ⟨p₂, hp₂⟩ := (hex k₂ bs₂).choose_spec
    have hlen₁ : p₁.length < m := by
      have h : p₁.length = k₁.1 := by simpa using congrArg List.length hp₁
      exact h.symm ▸ k₁.isLt
    have hlen₂ : p₂.length < m := by
      have h : p₂.length = k₂.1 := by simpa using congrArg List.length hp₂
      exact h.symm ▸ k₂.isLt
    have hbits_eq : ∀ {v₁ v₂ : V} (q₁ : P.Path P.source v₁) (q₂ : P.Path P.source v₂),
        v₁ = v₂ → q₁.length < m → q₂.length < m →
        q₁.queryAnswers.map Prod.snd = q₂.queryAnswers.map Prod.snd := by
      rintro v₁ _ q₁ q₂ rfl hq₁ hq₂; rw [huniq v₁ q₁ q₂ hq₁ hq₂]
    have hbits : List.ofFn bs₁ = List.ofFn bs₂ := by
      rw [← hp₁, ← hp₂]; exact hbits_eq p₁ p₂ hv hlen₁ hlen₂
    have hk_eq : k₁ = k₂ := Fin.ext (by simpa using congrArg List.length hbits)
    subst hk_eq; congr 1; exact List.ofFn_injective hbits
  have hcard : Fintype.card ((k : Fin m) × (Fin k.1 → ZMod 2)) ≤ Fintype.card V :=
    Fintype.card_le_of_injective nodeOf hinj
  have hsum : ∀ t : ℕ, ∑ i : Fin t, 2 ^ i.1 = 2 ^ t - 1 := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      have hpos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
      have hpow : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by rw [pow_succ, mul_two]
      omega
  have htot : Fintype.card ((k : Fin m) × (Fin k.1 → ZMod 2)) = 2 ^ m - 1 := by
    rw [Fintype.card_sigma]; simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact hsum m
  omega

private theorem false_of_canonical_shifts_disjoint [Finite V] {d : ℕ} {f : E → ZMod 2}
    (hf : IsAffineMixed d f) {P : LinearBP E (ZMod 2) V} (hcomp : P.Computes f)
    {v : V} {p₁ p₂ : P.Path P.source v} {a₁ a₂ : E}
    (ha₁_fol : p₁.Follows a₁) (ha₂_fol : p₂.Follows a₂)
    (ha₁_post : ∀ q ∈ P.post v, q a₁ = 0) (ha₂_post : ∀ q ∈ P.post v, q a₂ = 0)
    (V' : Submodule (ZMod 2) E) (hV₁ : V' ≤ p₁.supportSpace) (hV₂ : V' ≤ p₂.supportSpace)
    (hdim : d ≤ Module.finrank (ZMod 2) V') (hnot : a₁ + a₂ ∉ V') : False := by
  let S : AffineSubspace (ZMod 2) E := AffineSubspace.mk' a₁ V'
  obtain ⟨x, hxS, hfx⟩ := hf S ⟨a₁, AffineSubspace.self_mem_mk' a₁ V'⟩
    (by rwa [AffineSubspace.direction_mk']) (a₁ + a₂) (by rwa [AffineSubspace.direction_mk'])
  have hzV' : x + a₁ ∈ V' := by
    have hxV' : x - a₁ ∈ V' := by simpa [S, AffineSubspace.mem_mk', vsub_eq_sub] using hxS
    rwa [sub_eq_add_zmod2] at hxV'
  have hx_eq : x = (x + a₁) + a₁ := by rw [add_assoc, add_self_zmod2, add_zero]
  have hxc_eq : x + (a₁ + a₂) = (x + a₁) + a₂ := by rw [← add_assoc]
  have hfol₁ : p₁.Follows ((x + a₁) + a₁) := by
    rw [← Path.mem_affineSet, p₁.mem_affineSet_iff_add_mem_supportSpace ha₁_fol,
      add_assoc, add_self_zmod2, add_zero]
    exact hV₁ hzV'
  have hfol₂ : p₂.Follows ((x + a₁) + a₂) := by
    rw [← Path.mem_affineSet, p₂.mem_affineSet_iff_add_mem_supportSpace ha₂_fol,
      add_assoc, add_self_zmod2, add_zero]
    exact hV₂ hzV'
  have heval_eq : f ((x + a₁) + a₁) = f ((x + a₁) + a₂) := by
    rw [← hcomp _, ← hcomp _,
      p₁.eval_eq_evalFrom_of_follows hfol₁, p₂.eval_eq_evalFrom_of_follows hfol₂,
      evalFrom_add_of_post_eq_zero ha₁_post, evalFrom_add_of_post_eq_zero ha₂_post]
  exact hfx ((congrArg f hx_eq).trans (heval_eq.trans (congrArg f hxc_eq.symm)))

section AffineMixedBound

variable [Finite E]

private theorem no_sink_of_affineMixed [Finite V] {d : ℕ} {f : E → ZMod 2}
    (hf : IsAffineMixed d f) {P : LinearBP E (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes f)
    {v : V} (p : P.Path P.source v) (hlen : p.length < Module.finrank (ZMod 2) E - d)
    {a : ZMod 2} (hsink : P.label v = .sink a) : False := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  obtain ⟨b, hb_fol, _⟩ := hP.exists_canonicalShift p
  have hdim_supp : d + 1 ≤ Module.finrank (ZMod 2) p.supportSpace := by
    have := hP.isWeaklyReadOnce.finrank_supportSpace p; omega
  have hne_bot : p.supportSpace ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim_supp; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let L : Submodule (ZMod 2) p.supportSpace := Submodule.span (ZMod 2) {⟨c, hc_mem⟩}
  obtain ⟨V₀, hV₀⟩ := Submodule.exists_isCompl (K := ZMod 2) L
  let V' : Submodule (ZMod 2) E := V₀.map p.supportSpace.subtype
  have hV'_le : V' ≤ p.supportSpace := Submodule.map_subtype_le _ _
  have hc_not_V' : c ∉ V' := by
    rintro ⟨⟨x, hx⟩, hxV₀, hxeq⟩
    have hcV₀ : (⟨c, hc_mem⟩ : p.supportSpace) ∈ V₀ := by
      have : (⟨x, hx⟩ : p.supportSpace) = ⟨c, hc_mem⟩ := Subtype.ext hxeq; rwa [← this]
    have hinf : (⟨c, hc_mem⟩ : p.supportSpace) ∈ L ⊓ V₀ := ⟨Submodule.subset_span rfl, hcV₀⟩
    rw [hV₀.inf_eq_bot, Submodule.mem_bot] at hinf; exact hc_ne (congrArg Subtype.val hinf)
  have hfinV' : d ≤ Module.finrank (ZMod 2) V' := by
    have hfinL : Module.finrank (ZMod 2) L = 1 :=
      finrank_span_singleton (fun h ↦ hc_ne (congrArg Subtype.val h))
    have hmap : Module.finrank (ZMod 2) V' = Module.finrank (ZMod 2) V₀ :=
      Submodule.finrank_map_subtype_eq p.supportSpace V₀
    have hcompl := Submodule.finrank_add_eq_of_isCompl hV₀; omega
  let S : AffineSubspace (ZMod 2) E := AffineSubspace.mk' b V'
  obtain ⟨x, hxS, hfx⟩ := hf S ⟨b, AffineSubspace.self_mem_mk' b V'⟩
    (by rwa [AffineSubspace.direction_mk']) c (by rwa [AffineSubspace.direction_mk'])
  have hx_sub : x + b ∈ p.supportSpace := by
    have hxV' : x - b ∈ V' := by simpa [S, AffineSubspace.mem_mk', vsub_eq_sub] using hxS
    rw [sub_eq_add_zmod2] at hxV'; exact hV'_le hxV'
  have hx_fol : p.Follows x := (p.mem_affineSet_iff_add_mem_supportSpace hb_fol x).mpr hx_sub
  have hxc_fol : p.Follows (x + c) := by
    rw [← Path.mem_affineSet, p.mem_affineSet_iff_add_mem_supportSpace hb_fol]
    have : x + c + b = (x + b) + c := by abel
    rw [this]; exact p.supportSpace.add_mem hx_sub hc_mem
  have h1 : f x = a := by
    rw [← hcomp x, p.eval_eq_evalFrom_of_follows hx_fol, evalFrom_sink P hsink]
  have h2 : f (x + c) = a := by
    rw [← hcomp (x + c), p.eval_eq_evalFrom_of_follows hxc_fol, evalFrom_sink P hsink]
  exact hfx (h1.trans h2.symm)

private theorem eq_of_same_end_of_affineMixed [Finite V] {d : ℕ} {f : E → ZMod 2}
    (hf : IsAffineMixed d f) {P : LinearBP E (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes f)
    {v : V} {p₁ p₂ : P.Path P.source v}
    (hp₁ : p₁.length < Module.finrank (ZMod 2) E - d)
    (hp₂ : p₂.length < Module.finrank (ZMod 2) E - d) : p₁ = p₂ := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  by_contra hne
  have h_no_extra : ∀ (p : P.Path P.source v) (ℓ : Module.Dual (ZMod 2) E),
      p.length < Module.finrank (ZMod 2) E - d → ℓ ∈ P.pre v → ℓ ∉ p.querySpace → False := by
    intro p ℓ hlen hℓ_pre hℓ_not
    have hli_p := hP.isWeaklyReadOnce.linearIndependent_queries p
    have hli_ext : LinearIndependent (ZMod 2)
        (fun i : Fin (ℓ :: p.queries).length ↦ (ℓ :: p.queries)[i]) := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hsum : g 0 • ℓ + ∑ i : Fin p.queries.length, g i.succ • p.queries[i] = 0 := by
        simpa [Fin.sum_univ_succ] using hg
      have hg0 : g 0 = 0 := by
        by_contra hne0
        have h1 : ℓ + ∑ i : Fin p.queries.length, g i.succ • p.queries[i] = 0 := by
          rwa [zmod2_eq_one_of_ne_zero hne0, one_smul] at hsum
        have hℓ_eq : ℓ = ∑ i : Fin p.queries.length, g i.succ • p.queries[i] :=
          (eq_neg_of_add_eq_zero_left h1).trans (by
            simpa using sub_eq_add_zmod2 (0 : Module.Dual (ZMod 2) E)
              (∑ i : Fin p.queries.length, g i.succ • p.queries[i]))
        refine hℓ_not (hℓ_eq ▸ Submodule.sum_mem _ fun i _ ↦ ?_)
        exact Submodule.smul_mem _ _ (Submodule.subset_span (List.getElem_mem i.isLt))
      have hrest : ∀ i : Fin p.queries.length, g i.succ = 0 :=
        (Fintype.linearIndependent_iff.mp hli_p) (fun i ↦ g i.succ) (by simpa [hg0] using hsum)
      intro i; cases i using Fin.cases with | zero => exact hg0 | succ j => exact hrest j
    have hspan_le : Submodule.span (ZMod 2) {q | q ∈ (ℓ :: p.queries)} ≤ P.pre v :=
      Submodule.span_le.mpr fun q hq ↦ by
        rcases List.mem_cons.mp hq with rfl | hmem
        · exact hℓ_pre
        · exact p.querySpace_le_pre (Submodule.subset_span hmem)
    have hdisj : Disjoint (Submodule.span (ZMod 2) {q | q ∈ (ℓ :: p.queries)}) (P.post v) :=
      disjoint_iff.mpr (le_antisymm ((inf_le_inf_right _ hspan_le).trans
        (le_of_eq (hP.2 v))) bot_le)
    let bs₀ : Fin (ℓ :: p.queries).length → ZMod 2 := fun i ↦
      Fin.cases (0 : ZMod 2) (fun j ↦ (p.queryAnswers[j.1]'(by simpa using j.isLt)).2) i
    let bs₁ : Fin (ℓ :: p.queries).length → ZMod 2 := fun i ↦
      Fin.cases (1 : ZMod 2) (fun j ↦ (p.queryAnswers[j.1]'(by simpa using j.isLt)).2) i
    obtain ⟨a₁, ha₁_eq, ha₁_post⟩ := exists_eval_eq_of_disjoint hli_ext hdisj (bs := bs₀)
    obtain ⟨a₂, ha₂_eq, ha₂_post⟩ := exists_eval_eq_of_disjoint hli_ext hdisj (bs := bs₁)
    have ha₁_fol : p.Follows a₁ := p.follows_of_forall_getElem fun i ↦ by
      simpa [bs₀] using ha₁_eq i.succ
    have ha₂_fol : p.Follows a₂ := p.follows_of_forall_getElem fun i ↦ by
      simpa [bs₁] using ha₂_eq i.succ
    let U : Submodule (ZMod 2) (Module.Dual (ZMod 2) E) :=
      Submodule.span (ZMod 2) {q | q ∈ (ℓ :: p.queries)}
    have hV'_le : U.dualCoannihilator ≤ p.supportSpace :=
      Submodule.dualCoannihilator_anti (Submodule.span_mono fun _ hq ↦ List.mem_cons_of_mem _ hq)
    have hfinU : Module.finrank (ZMod 2) U = p.length + 1 := by
      have hUeq : U = Submodule.span (ZMod 2)
          (Set.range (fun i : Fin (ℓ :: p.queries).length ↦ (ℓ :: p.queries)[i])) := by
        dsimp only [U]
        rw [list_range_eq_mem]
      rw [hUeq, finrank_span_eq_card hli_ext, Fintype.card_fin]; simp
    have hfinV' : d ≤ Module.finrank (ZMod 2) U.dualCoannihilator := by
      have hsum := Subspace.finrank_add_finrank_dualCoannihilator_eq (K := ZMod 2) (V := E) U
      rw [hfinU] at hsum; omega
    have hnot : a₁ + a₂ ∉ U.dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]; intro hmem
      have h0 := hmem ℓ (Submodule.subset_span List.mem_cons_self)
      have hℓ₁ : ℓ a₁ = 0 := by simpa [bs₀] using ha₁_eq 0
      have hℓ₂ : ℓ a₂ = 1 := by simpa [bs₁] using ha₂_eq 0
      rw [map_add, hℓ₁, hℓ₂, zero_add] at h0; exact one_ne_zero h0
    exact false_of_canonical_shifts_disjoint hf hcomp ha₁_fol ha₂_fol ha₁_post ha₂_post
      U.dualCoannihilator hV'_le hV'_le hfinV' hnot
  have hqs_eq : p₁.querySpace = p₂.querySpace := le_antisymm
    (fun ℓ hℓ ↦ by_contra fun hnot ↦ h_no_extra p₂ ℓ hp₂ (p₁.querySpace_le_pre hℓ) hnot)
    (fun ℓ hℓ ↦ by_contra fun hnot ↦ h_no_extra p₁ ℓ hp₁ (p₂.querySpace_le_pre hℓ) hnot)
  have hsupp_eq : p₁.supportSpace = p₂.supportSpace := by simp [Path.supportSpace, hqs_eq]
  obtain ⟨a, ha_fol, ha_post⟩ := hP.exists_canonicalShift p₁
  obtain ⟨b, hb_fol, hb_post⟩ := hP.exists_canonicalShift p₂
  have hab_not : a + b ∉ p₁.supportSpace := fun hmem ↦
    Set.disjoint_left.mp (Path.disjoint_affineSet_of_ne hne)
      ((p₁.mem_affineSet_iff_add_mem_supportSpace ha_fol b).mpr (add_comm a b ▸ hmem)) hb_fol
  have hdim_p₁ : d ≤ Module.finrank (ZMod 2) p₁.supportSpace := by
    have := hP.isWeaklyReadOnce.finrank_supportSpace p₁; omega
  exact false_of_canonical_shifts_disjoint hf hcomp ha_fol hb_fol ha_post hb_post
    p₁.supportSpace le_rfl (le_of_eq hsupp_eq) hdim_p₁ hab_not

end AffineMixedBound

/-! ### Standard read-once BP lower bound -/

private theorem proj_injective {n : ℕ} {i j : Fin n}
    (h : (LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)) = LinearMap.proj j) :
    i = j := by
  by_contra hne
  have h1 := LinearMap.congr_fun h (Pi.single j 1)
  simp [Pi.single_eq_of_ne hne] at h1

private theorem path_to_partialAssignment {n : ℕ} {P : LinearBP (Fin n → ZMod 2) (ZMod 2) V}
    (hstd : P.IsStandardBP) (hw : P.IsWeaklyReadOnce) {v : V} (p : P.Path P.source v) :
    ∃ σ : Fin n → Option (ZMod 2), (partialDom σ).card = p.length ∧
      (∀ x, p.Follows x ↔ ConsistentWith x σ) ∧
      (∀ i ∈ partialDom σ, (LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)) ∈
        p.querySpace) := by
  classical
  have hli := hw.linearIndependent_queries p
  have hget_coord : ∀ k : Fin p.queries.length, ∃ i : Fin n, p.queries[k] = LinearMap.proj i :=
    fun k ↦ by rcases path_query_exists_node p k with ⟨u, z, o, hu, _, _⟩; exact hstd u _ z o hu
  let σ : Fin n → Option (ZMod 2) := fun i ↦
    if h : ∃ b : ZMod 2, ((LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)), b) ∈
        p.queryAnswers then some h.choose else none
  have huniq : ∀ {i : Fin n} {b₁ b₂ : ZMod 2},
      ((LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)), b₁) ∈ p.queryAnswers →
      ((LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)), b₂) ∈ p.queryAnswers →
      b₁ = b₂ := by
    intro i b₁ b₂ h₁ h₂
    rw [List.mem_iff_getElem] at h₁ h₂
    rcases h₁ with ⟨k₁, hk₁, heq₁⟩; rcases h₂ with ⟨k₂, hk₂, heq₂⟩
    have hq₁ : p.queries[k₁]'(by simpa using hk₁) = LinearMap.proj i := by
      rw [p.queries_getElem_eq_fst k₁ hk₁, heq₁]
    have hq₂ : p.queries[k₂]'(by simpa using hk₂) = LinearMap.proj i := by
      rw [p.queries_getElem_eq_fst k₂ hk₂, heq₂]
    have hk_eq : k₁ = k₂ := congrArg Fin.val (hli.injective
      (show p.queries[⟨k₁, by simpa using hk₁⟩] = p.queries[⟨k₂, by simpa using hk₂⟩] from
        hq₁.trans hq₂.symm))
    subst hk_eq; exact congrArg Prod.snd (heq₁.symm.trans heq₂)
  have hσ_some : ∀ i b, σ i = some b ↔
      ((LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)), b) ∈ p.queryAnswers := by
    intro i b; constructor
    · intro h
      by_cases hex : ∃ b' : ZMod 2,
          ((LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)), b') ∈ p.queryAnswers
      · simp only [σ, hex, ↓reduceDIte, Option.some.injEq] at h; rw [← h]; exact hex.choose_spec
      · simp [σ, hex] at h
    · intro hmem
      have hex : ∃ b' : ZMod 2,
          ((LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)), b') ∈ p.queryAnswers :=
        ⟨b, hmem⟩
      simp only [σ, hex, ↓reduceDIte, Option.some.injEq]; exact huniq hex.choose_spec hmem
  have hdom_mem : ∀ i, i ∈ partialDom σ ↔
      (LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)) ∈ p.queries := by
    intro i; rw [mem_partialDom, Option.isSome_iff_exists]; constructor
    · rintro ⟨b, hb⟩; exact p.map_fst_queryAnswers ▸ List.mem_map_of_mem ((hσ_some i b).mp hb)
    · intro hmem; rw [← p.map_fst_queryAnswers, List.mem_map] at hmem
      rcases hmem with ⟨⟨q, b⟩, hqa, rfl⟩; exact ⟨b, (hσ_some i b).mpr hqa⟩
  have hcard : (partialDom σ).card = p.length := by
    let fIdx : Fin p.queries.length → partialDom σ := fun k ↦
      ⟨(hget_coord k).choose,
        (hdom_mem _).mpr ((hget_coord k).choose_spec ▸ List.getElem_mem k.isLt)⟩
    have hfIdx_bij : Function.Bijective fIdx := by
      refine ⟨fun k₁ k₂ heq ↦ hli.injective ?_, fun ⟨i, hi⟩ ↦ ?_⟩
      · have hval : (hget_coord k₁).choose = (hget_coord k₂).choose := congrArg Subtype.val heq
        exact (hget_coord k₁).choose_spec.trans (hval ▸ (hget_coord k₂).choose_spec.symm)
      · have hmem := (hdom_mem i).mp hi; rw [List.mem_iff_getElem] at hmem
        rcases hmem with ⟨k, hk, hkeq⟩
        exact ⟨⟨k, hk⟩, Subtype.ext
          (proj_injective ((hget_coord ⟨k, hk⟩).choose_spec.symm.trans hkeq))⟩
    have hcard_eq := Fintype.card_of_bijective hfIdx_bij
    rw [Fintype.card_fin, Path.length_queries, Fintype.card_coe] at hcard_eq; exact hcard_eq.symm
  refine ⟨σ, hcard, fun x ↦ ⟨fun hfol i b hb ↦ hfol _ ((hσ_some i b).mp hb),
    fun hcons qa hqa ↦ ?_⟩, fun i hi ↦ Submodule.subset_span ((hdom_mem i).mp hi)⟩
  rw [List.mem_iff_getElem] at hqa; rcases hqa with ⟨k, hk, rfl⟩
  rcases hget_coord ⟨k, by simpa using hk⟩ with ⟨i, hi⟩
  have hfst : p.queryAnswers[k].1 = LinearMap.proj i :=
    (p.queries_getElem_eq_fst k hk).symm.trans hi
  have hqa' : ((LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)), p.queryAnswers[k].2) ∈
      p.queryAnswers := hfst ▸ List.getElem_mem hk
  simpa [hfst] using hcons i p.queryAnswers[k].2 ((hσ_some i p.queryAnswers[k].2).mpr hqa')

private theorem exists_diff_of_mixed_free_coord {n d : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsMixed d f) (σ : Fin n → Option (ZMod 2)) (i₀ : Fin n)
    (hi₀_not : i₀ ∉ partialDom σ) (hcard : (partialDom σ).card < n - d) :
    ∃ z : Fin n → ZMod 2,
      ConsistentWith (override (Function.update σ i₀ (some 0)) z) σ ∧
      ConsistentWith (override (Function.update σ i₀ (some 1)) z) σ ∧
      override (Function.update σ i₀ (some 1)) z =
        override (Function.update σ i₀ (some 0)) z + Pi.single i₀ 1 ∧
      f (override (Function.update σ i₀ (some 0)) z) ≠
        f (override (Function.update σ i₀ (some 1)) z) := by
  let τ₀ := Function.update σ i₀ (some 0); let τ₁ := Function.update σ i₀ (some 1)
  have hdom : partialDom τ₀ = partialDom τ₁ := by ext i; by_cases h : i = i₀ <;> simp [τ₀, τ₁, h]
  have hcard' : (partialDom τ₀).card ≤ n - d := by
    have hins : partialDom τ₀ = insert i₀ (partialDom σ) := by
      ext i; by_cases h : i = i₀ <;> simp [τ₀, h]
    rw [hins, Finset.card_insert_of_notMem hi₀_not]; omega
  obtain ⟨z, hz⟩ := hf τ₀ τ₁ hdom hcard' (fun h ↦ by have := congrFun h i₀; simp [τ₀, τ₁] at this)
  have hcons : ∀ (b₀ : ZMod 2), ConsistentWith (override (Function.update σ i₀ (some b₀)) z) σ :=
    fun b₀ i b hb ↦ by
      have hne' : i ≠ i₀ := fun heq ↦ hi₀_not (by subst heq; simp [hb])
      simpa [hne', hb] using consistentWith_override (Function.update σ i₀ (some b₀)) z i b
  have hdiff : override τ₁ z = override τ₀ z + Pi.single i₀ 1 := by
    ext i; by_cases h : i = i₀
    · subst h; simp [override, τ₀, τ₁]
    · simp [override, τ₀, τ₁, h]
  exact ⟨z, hcons 0, hcons 1, hdiff, hz⟩

private theorem no_sink_of_mixed {n d : ℕ} [Finite V] {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsMixed d f) {P : LinearBP (Fin n → ZMod 2) (ZMod 2) V}
    (hstd : P.IsStandardBP) (hw : P.IsWeaklyReadOnce) (hcomp : P.Computes f)
    {v : V} (p : P.Path P.source v) (hlen : p.length < n - d)
    {a : ZMod 2} (hsink : P.label v = .sink a) : False := by
  classical
  obtain ⟨σ, hcard, hfol_iff, _⟩ := path_to_partialAssignment hstd hw p
  have hcompl_ne : (partialDom σ)ᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have htot := Finset.card_add_card_compl (partialDom σ); simp [hemp] at htot; omega
  obtain ⟨i₀, hi₀⟩ := hcompl_ne
  obtain ⟨z, hcons₀, hcons₁, _, hz⟩ :=
    exists_diff_of_mixed_free_coord hf σ i₀ (by simpa using hi₀) (hcard.symm ▸ hlen)
  have h0 : f (override (Function.update σ i₀ (some 0)) z) = a := by
    rw [← hcomp _, p.eval_eq_evalFrom_of_follows ((hfol_iff _).mpr hcons₀), evalFrom_sink P hsink]
  have h1 : f (override (Function.update σ i₀ (some 1)) z) = a := by
    rw [← hcomp _, p.eval_eq_evalFrom_of_follows ((hfol_iff _).mpr hcons₁), evalFrom_sink P hsink]
  exact hz (h0.trans h1.symm)

private theorem eq_of_same_end_of_mixed {n d : ℕ} [Finite V] {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsMixed d f) {P : LinearBP (Fin n → ZMod 2) (ZMod 2) V}
    (hstd : P.IsStandardBP) (hw : P.IsWeaklyReadOnce) (hcomp : P.Computes f)
    {v : V} {p₁ p₂ : P.Path P.source v}
    (hp₁ : p₁.length < n - d) (hp₂ : p₂.length < n - d) : p₁ = p₂ := by
  classical
  have hS := hstd.isWeaklyReadOnce_iff_isStronglyReadOnce.mp hw
  by_contra hne
  obtain ⟨σ₁, hcard₁, hfol₁, hdom_le₁⟩ := path_to_partialAssignment hstd hw p₁
  obtain ⟨σ₂, hcard₂, hfol₂, hdom_le₂⟩ := path_to_partialAssignment hstd hw p₂
  have hpost_single_zero : ∀ i : Fin n,
      (LinearMap.proj i : Module.Dual (ZMod 2) (Fin n → ZMod 2)) ∈ P.pre v →
      ∀ q ∈ P.post v, q (Pi.single i 1) = 0 := by
    intro i hi_pre q hq_post
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun _ _ _ ha ↦ by simp [ha]) hq_post
    rintro q' ⟨u, zu, ou, hl, hvu⟩; rcases hstd u q' zu ou hl with ⟨j, rfl⟩
    have hji : j ≠ i := fun heq ↦ by
      subst heq
      have hinf : (LinearMap.proj j : Module.Dual (ZMod 2) (Fin n → ZMod 2)) ∈
          P.pre v ⊓ P.post v := ⟨hi_pre, Submodule.subset_span ⟨u, zu, ou, hl, hvu⟩⟩
      rw [hS.2 v, Submodule.mem_bot] at hinf
      have h1 := LinearMap.congr_fun hinf (Pi.single j 1); simp at h1
    simp [Pi.single_eq_of_ne hji]
  have hsub_dir : ∀ (p : P.Path P.source v) (σ : Fin n → Option (ZMod 2)),
      p.length < n - d → (partialDom σ).card = p.length →
      (∀ x, p.Follows x ↔ ConsistentWith x σ) →
      ∀ i₀ : Fin n, (LinearMap.proj i₀ : Module.Dual (ZMod 2) (Fin n → ZMod 2)) ∈ P.pre v →
        i₀ ∈ partialDom σ := by
    intro p σ hlen hcard hfol i₀ hi₀_pre; by_contra hi₀_not
    obtain ⟨z, hcons₀, hcons₁, hdiff, hz⟩ :=
      exists_diff_of_mixed_free_coord hf σ i₀ hi₀_not (hcard.symm ▸ hlen)
    exact hz (by
      rw [← hcomp _, ← hcomp _, p.eval_eq_evalFrom_of_follows ((hfol _).mpr hcons₀),
        p.eval_eq_evalFrom_of_follows ((hfol _).mpr hcons₁),
        hdiff, evalFrom_add_of_post_eq_zero (hpost_single_zero i₀ hi₀_pre)])
  have hdom_eq : partialDom σ₁ = partialDom σ₂ := by
    ext i
    exact ⟨fun hi ↦ hsub_dir p₂ σ₂ hp₂ hcard₂ hfol₂ i (p₁.querySpace_le_pre (hdom_le₁ i hi)),
      fun hi ↦ hsub_dir p₁ σ₁ hp₁ hcard₁ hfol₁ i (p₂.querySpace_le_pre (hdom_le₂ i hi))⟩
  have hσ_ne : σ₁ ≠ σ₂ := fun heq ↦
    Set.disjoint_left.mp (Path.disjoint_affineSet_of_ne hne)
      ((hfol₁ _).mpr (consistentWith_override σ₁ 0))
      ((hfol₂ _).mpr (heq ▸ consistentWith_override σ₁ 0))
  obtain ⟨z, hz⟩ := hf σ₁ σ₂ hdom_eq (by omega) hσ_ne
  let dvec : Fin n → ZMod 2 := override σ₁ z + override σ₂ z
  have hdvec_post : ∀ q ∈ P.post v, q dvec = 0 := fun q hq_post ↦ by
    have hd_eq : dvec = ∑ i ∈ partialDom σ₁, dvec i • Pi.single i (1 : ZMod 2) := by
      ext j; rw [Finset.sum_apply]
      by_cases hj : j ∈ partialDom σ₁
      · simp [Pi.single_apply, hj]
      · have hj₂ : j ∉ partialDom σ₂ := hdom_eq ▸ hj
        have h1 : σ₁ j = none := Option.not_isSome_iff_eq_none.mp (by simpa using hj)
        have h2 : σ₂ j = none := Option.not_isSome_iff_eq_none.mp (by simpa using hj₂)
        simp [dvec, override, h1, h2, CharTwo.add_self_eq_zero, Pi.single_apply, hj]
    rw [hd_eq, map_sum]
    exact Finset.sum_eq_zero fun i hi ↦ by
      rw [map_smul, hpost_single_zero i (p₁.querySpace_le_pre (hdom_le₁ i hi)) q hq_post, smul_zero]
  have hadd : override σ₂ z = override σ₁ z + dvec := by
    ext i; simp [dvec, ← add_assoc, CharTwo.add_self_eq_zero]
  exact hz (by
    rw [← hcomp _, ← hcomp _,
      p₁.eval_eq_evalFrom_of_follows ((hfol₁ _).mpr (consistentWith_override σ₁ z)),
      p₂.eval_eq_evalFrom_of_follows ((hfol₂ _).mpr (consistentWith_override σ₂ z)),
      hadd, evalFrom_add_of_post_eq_zero hdvec_post])

end LowerBounds

end LinearBP

/-- Main worst-case lower bound of Section 3: any strongly read-once linear branching program on a
finite `ZMod 2`-vector space `E` computing a `d`-affine mixed Boolean function `f` has at least
`2 ^ (finrank E - d) - 1` vertices. -/
theorem IsAffineMixed.le_size_stronglyReadOnce
    {E V : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E] [Fintype V]
    {d : ℕ} {f : E → ZMod 2}
    (hf : IsAffineMixed d f) {P : LinearBP E (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes f) :
    2 ^ (Module.finrank (ZMod 2) E - d) - 1 ≤ Fintype.card V :=
  LinearBP.size_ge_of_complete_prefix_tree (Module.finrank (ZMod 2) E - d)
    (fun _ p hlen _ hsink ↦ LinearBP.no_sink_of_affineMixed hf hP hcomp p hlen hsink)
    (fun _ _ _ hp₁ hp₂ ↦ LinearBP.eq_of_same_end_of_affineMixed hf hP hcomp hp₁ hp₂)

/-- Concrete specialization of `IsAffineMixed.le_size_stronglyReadOnce` to `E = Fin n → ZMod 2`. -/
theorem IsAffineMixed.le_size_stronglyReadOnce_fin
    {n d : ℕ} {V : Type*} [Fintype V] {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsAffineMixed d f) {P : LinearBP (Fin n → ZMod 2) (ZMod 2) V}
    (hP : P.IsStronglyReadOnce) (hcomp : P.Computes f) :
    2 ^ (n - d) - 1 ≤ Fintype.card V := by
  simpa [Module.finrank_fin_fun] using hf.le_size_stronglyReadOnce hP hcomp

/-- Standard read-once branching program size lower bound: any
standard weakly read-once branching program computing a `d`-mixed Boolean function on `n`
variables has at least `2 ^ (n - d) - 1` vertices. -/
theorem IsMixed.le_size_standardBP
    {n d : ℕ} {V : Type*} [Fintype V] {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsMixed d f) {P : LinearBP (Fin n → ZMod 2) (ZMod 2) V}
    (hstd : P.IsStandardBP) (hw : P.IsWeaklyReadOnce) (hcomp : P.Computes f) :
    2 ^ (n - d) - 1 ≤ Fintype.card V :=
  LinearBP.size_ge_of_complete_prefix_tree (n - d)
    (fun _ p hlen _ hsink ↦ LinearBP.no_sink_of_mixed hf hstd hw hcomp p hlen hsink)
    (fun _ _ _ hp₁ hp₂ ↦ LinearBP.eq_of_same_end_of_mixed hf hstd hw hcomp hp₁ hp₂)

end Mixedness

attribute [nolint defsWithUnderscore]
  HasEdge LinearBP.source LinearBP.label LinearBP.evalFrom LinearBP.eval LinearBP.Computes
  LinearBP.reindexNodeKind LinearBP.reindex LinearBP.Path.length LinearBP.Path.queries
  LinearBP.Path.queryAnswers LinearBP.Path.querySpace LinearBP.Path.Follows
  LinearBP.Path.affineSet LinearBP.Path.supportSpace LinearBP.Path.append
  LinearBP.Path.affineSubspace LinearBP.pre LinearBP.post LinearBP.IsWeaklyReadOnce
  LinearBP.IsStronglyReadOnce LinearBP.Path.IsCanonicalShift supportVec partialDom
  ConsistentWith override IsMixed IsAffineMixed LinearBP.IsStandardBP

end Papers.arxiv_2201_10997
