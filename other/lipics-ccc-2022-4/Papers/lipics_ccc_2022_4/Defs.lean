module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors",
   lipics-ccc-2022-4, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import PaperLib.Computability.ProofComplexity.LinearResolution

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Linear Branching Programs and Directional Affine Extractors

This module defines the mathematical objects of Svyatoslav Gryaznov, Pavel Pudlák, and Navid
Talebanfard, *Linear Branching Programs and Directional Affine Extractors* (LIPIcs CCC 2022,
Vol. 234, pp. 4:1--4:16, DOI: `10.4230/LIPIcs.CCC.2022.4`):

- Linear branching programs (`LinearBP`), paths, `Pre`/`Post`/`PostEff` query spaces, and
  weakly/strongly/effectively strongly read-once linear branching programs (Definition 1).
- Regular `Res[⊕]` refutation DAGs (`ResXorDAG`, `ResXorDAG.IsRegular`, Definition 2) built on
  `PaperLib.ProofComplexity.LinearClause`.
- Canonical affine subspaces and representations (Definition 3), parity decision trees, and
  standard read-once branching programs.
- Affine dispersers, affine extractors, bias, bent functions, `d`-mixed and `d`-affine mixed
  Boolean functions (Definitions 7 and 10), and directional affine extractors/dispersers
  (Definition 12).
-/

public section

namespace Papers.lipics_ccc_2022_4

open PaperLib.ProofComplexity

/-! ### Conversion between `ZMod 2` and `Bool`, and linear forms over `𝔽₂` -/

/-- Convert an element of `ZMod 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
@[expose, nolint defsWithUnderscore] def zmodToBool (a : ZMod 2) : Bool := decide (a = 1)

/-- Convert `Bool` to `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
@[expose, nolint defsWithUnderscore] def boolToZMod (b : Bool) : ZMod 2 := if b then 1 else 0

@[simp] theorem zmodToBool_zero : zmodToBool 0 = false := by decide

@[simp] theorem zmodToBool_one : zmodToBool 1 = true := by decide

@[simp] theorem boolToZMod_false : boolToZMod false = 0 := rfl

@[simp] theorem boolToZMod_true : boolToZMod true = 1 := rfl

@[simp] theorem boolToZMod_zmodToBool (a : ZMod 2) : boolToZMod (zmodToBool a) = a := by
  fin_cases a
  · change boolToZMod (zmodToBool 0) = 0; simp
  · change boolToZMod (zmodToBool 1) = 1; simp

@[simp] theorem zmodToBool_boolToZMod (b : Bool) : zmodToBool (boolToZMod b) = b := by
  cases b <;> decide

/-- A linear form over `𝔽₂` in `n` variables (element of `(𝔽₂ⁿ)*`). -/
@[nolint defsWithUnderscore] abbrev LinearForm (n : ℕ) := Module.Dual (ZMod 2) (Fin n → ZMod 2)

/-- The linear form corresponding to a subset `S : Finset (Fin n)` of variables:
`x ↦ ∑ i ∈ S, x i`. -/
@[expose, nolint defsWithUnderscore] def finsetToForm {n : ℕ} (S : Finset (Fin n)) :
    LinearForm n where
  toFun x := ∑ i ∈ S, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

@[simp] theorem finsetToForm_apply {n : ℕ} (S : Finset (Fin n)) (x : Fin n → ZMod 2) :
    finsetToForm S x = ∑ i ∈ S, x i := rfl

/-- The support `Finset (Fin n)` of a linear form `q : LinearForm n` in the standard basis. -/
@[expose, nolint defsWithUnderscore] noncomputable def formToFinset {n : ℕ} (q : LinearForm n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun i => q (Pi.single i 1) = 1)

/-! ### Linear Branching Programs (Section 1.2, Definition 1, Definition 3) -/

/-- The action at a vertex of a linear branching program: either a sink outputting a value in `Out`,
or an inner query node evaluating a linear form `q` over `𝔽₂` and branching on `q(x) = 0` or
`q(x) = 1`. -/
inductive BPStep (n : ℕ) (V Out : Type) where
  | sink (val : Out)
  | query (q : LinearForm n) (child0 child1 : V)

/-- A linear branching program in `n` variables over `𝔽₂` with sink labels in `Out`: a finite DAG
on `Fin size` with a single source, sinks labeled by `Out`, inner nodes labeled by linear forms
over `𝔽₂`, and topological rank strictly decreasing along every edge. Its size is `size` (total
number of nodes). -/
structure LinearBP (n : ℕ) (Out : Type) where
  /-- Total number of nodes in the DAG. -/
  size : ℕ
  /-- The unique source node. -/
  source : Fin size
  /-- Node label and outgoing edges. -/
  step : Fin size → BPStep n (Fin size) Out
  /-- Topological rank, strictly decreasing along edges to guarantee acyclicity. -/
  rank : Fin size → ℕ
  /-- The `0`-edge strictly decreases rank. -/
  rank_lt_zero : ∀ v q c0 c1, step v = .query q c0 c1 → rank c0 < rank v
  /-- The `1`-edge strictly decreases rank. -/
  rank_lt_one : ∀ v q c0 c1, step v = .query q c0 c1 → rank c1 < rank v

attribute [nolint defsWithUnderscore] LinearBP.size LinearBP.source LinearBP.step LinearBP.rank

/-- A Boolean linear branching program (outputting `0` or `1` in `𝔽₂`). -/
@[nolint defsWithUnderscore] abbrev BoolLinearBP (n : ℕ) := LinearBP n (ZMod 2)

namespace LinearBP

variable {n : ℕ} {Out : Type}

/-- Evaluate a linear branching program `P` starting from node `v` on input `x`. -/
@[expose, nolint defsWithUnderscore] def evalAt (P : LinearBP n Out) (v : Fin P.size)
    (x : Fin n → ZMod 2) : Out :=
  match h : P.step v with
  | .sink val => val
  | .query q c0 c1 =>
    if q x = 0 then
      have : P.rank c0 < P.rank v := P.rank_lt_zero v q c0 c1 h
      P.evalAt c0 x
    else
      have : P.rank c1 < P.rank v := P.rank_lt_one v q c0 c1 h
      P.evalAt c1 x
termination_by P.rank v

/-- The output of `P` on input `x`, starting at `P.source`. -/
@[expose, nolint defsWithUnderscore] def eval (P : LinearBP n Out) (x : Fin n → ZMod 2) : Out :=
  P.evalAt P.source x

theorem evalAt_sink (P : LinearBP n Out) {v : Fin P.size} {val : Out}
    (h : P.step v = .sink val) (x : Fin n → ZMod 2) :
    P.evalAt v x = val := by
  rw [evalAt]
  split
  · rename_i val' h'
    obtain rfl := BPStep.sink.inj (h.symm.trans h')
    rfl
  · rename_i q c0 c1 h'
    rw [h] at h'
    cases h'

theorem evalAt_query_zero (P : LinearBP n Out) {v c0 c1 : Fin P.size} {q : LinearForm n}
    (h : P.step v = .query q c0 c1) {x : Fin n → ZMod 2} (hq : q x = 0) :
    P.evalAt v x = P.evalAt c0 x := by
  rw [evalAt]
  split
  · rename_i val' h'
    rw [h] at h'
    cases h'
  · rename_i q' c0' c1' h'
    rw [h] at h'
    obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj h'
    simp [hq]

theorem evalAt_query_one (P : LinearBP n Out) {v c0 c1 : Fin P.size} {q : LinearForm n}
    (h : P.step v = .query q c0 c1) {x : Fin n → ZMod 2} (hq : q x ≠ 0) :
    P.evalAt v x = P.evalAt c1 x := by
  rw [evalAt]
  split
  · rename_i val' h'
    rw [h] at h'
    cases h'
  · rename_i q' c0' c1' h'
    rw [h] at h'
    obtain ⟨rfl, rfl, rfl⟩ := BPStep.query.inj h'
    simp [hq]

theorem eval_eq_evalAt (P : LinearBP n Out) (x : Fin n → ZMod 2) :
    P.eval x = P.evalAt P.source x := rfl

/-- `P` computes `f : (Fin n → ZMod 2) → Out`. -/
@[expose, nolint defsWithUnderscore] def Computes (P : LinearBP n Out)
    (f : (Fin n → ZMod 2) → Out) : Prop :=
  ∀ x, P.eval x = f x

/-- Directed paths in `P` from node `u` to node `v`, recording each traversed edge label `b ∈ 𝔽₂`
and queried linear form `q`. -/
inductive PathFrom (P : LinearBP n Out) : Fin P.size → Fin P.size → Type where
  | nil (v : Fin P.size) : PathFrom P v v
  | step {u w v : Fin P.size} (q : LinearForm n) (c0 c1 : Fin P.size) (b : ZMod 2)
      (hstep : P.step u = .query q c0 c1)
      (hw : w = if b = 0 then c0 else c1)
      (rest : PathFrom P w v) : PathFrom P u v

/-- Length (number of edges) of a directed path. -/
@[expose, nolint defsWithUnderscore] def PathFrom.length {P : LinearBP n Out} {u v : Fin P.size} :
    P.PathFrom u v → ℕ
  | .nil _ => 0
  | .step _ _ _ _ _ _ rest => rest.length + 1

@[simp] theorem PathFrom.length_nil {P : LinearBP n Out} (v : Fin P.size) :
    (PathFrom.nil (P := P) v).length = 0 := rfl

@[simp] theorem PathFrom.length_step {P : LinearBP n Out} {u w v : Fin P.size}
    (q : LinearForm n) (c0 c1 : Fin P.size) (b : ZMod 2)
    (hs : P.step u = .query q c0 c1) (hw : w = if b = 0 then c0 else c1)
    (rest : P.PathFrom w v) :
    (PathFrom.step q c0 c1 b hs hw rest).length = rest.length + 1 := rfl

/-- List of linear forms queried along a path (excluding the endpoint `v`). -/
@[expose, nolint defsWithUnderscore] def PathFrom.queries {P : LinearBP n Out} {u v : Fin P.size} :
    P.PathFrom u v → List (LinearForm n)
  | .nil _ => []
  | .step q _ _ _ _ _ rest => q :: rest.queries

@[simp] theorem PathFrom.queries_nil {P : LinearBP n Out} (v : Fin P.size) :
    (PathFrom.nil (P := P) v).queries = [] := rfl

@[simp] theorem PathFrom.queries_step {P : LinearBP n Out} {u w v : Fin P.size}
    (q : LinearForm n) (c0 c1 : Fin P.size) (b : ZMod 2)
    (hs : P.step u = .query q c0 c1) (hw : w = if b = 0 then c0 else c1)
    (rest : P.PathFrom w v) :
    (PathFrom.step q c0 c1 b hs hw rest).queries = q :: rest.queries := rfl

/-- List of `(query, answer)` pairs along a path. -/
@[expose, nolint defsWithUnderscore] def PathFrom.answers {P : LinearBP n Out} {u v : Fin P.size} :
    P.PathFrom u v → List (LinearForm n × ZMod 2)
  | .nil _ => []
  | .step q _ _ b _ _ rest => (q, b) :: rest.answers

@[simp] theorem PathFrom.answers_nil {P : LinearBP n Out} (v : Fin P.size) :
    (PathFrom.nil (P := P) v).answers = [] := rfl

@[simp] theorem PathFrom.answers_step {P : LinearBP n Out} {u w v : Fin P.size}
    (q : LinearForm n) (c0 c1 : Fin P.size) (b : ZMod 2)
    (hs : P.step u = .query q c0 c1) (hw : w = if b = 0 then c0 else c1)
    (rest : P.PathFrom w v) :
    (PathFrom.step q c0 c1 b hs hw rest).answers = (q, b) :: rest.answers := rfl

/-- Concatenate two compatible paths. -/
@[expose, nolint defsWithUnderscore] def PathFrom.append {P : LinearBP n Out} {u v w : Fin P.size} :
    P.PathFrom u v → P.PathFrom v w → P.PathFrom u w
  | .nil _, p2 => p2
  | .step q c0 c1 b hs hw rest, p2 => .step q c0 c1 b hs hw (rest.append p2)

@[simp] theorem PathFrom.append_nil {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : p.append (.nil v) = p := by
  induction p with
  | nil _ => rfl
  | step q c0 c1 b hs hw rest ih => simp [PathFrom.append, ih]

@[simp] theorem PathFrom.queries_append {P : LinearBP n Out} {u v w : Fin P.size}
    (p1 : P.PathFrom u v) (p2 : P.PathFrom v w) :
    (p1.append p2).queries = p1.queries ++ p2.queries := by
  induction p1 with
  | nil _ => rfl
  | step q c0 c1 b hs hw rest ih => simp [PathFrom.append, ih]

@[simp] theorem PathFrom.answers_append {P : LinearBP n Out} {u v w : Fin P.size}
    (p1 : P.PathFrom u v) (p2 : P.PathFrom v w) :
    (p1.append p2).answers = p1.answers ++ p2.answers := by
  induction p1 with
  | nil _ => rfl
  | step q c0 c1 b hs hw rest ih => simp [PathFrom.append, ih]

@[simp] theorem PathFrom.length_append {P : LinearBP n Out} {u v w : Fin P.size}
    (p1 : P.PathFrom u v) (p2 : P.PathFrom v w) :
    (p1.append p2).length = p1.length + p2.length := by
  induction p1 with
  | nil _ => simp [PathFrom.append]
  | step q c0 c1 b hs hw rest ih => simp [PathFrom.append, ih]; omega

/-- The query space of a path `p`: the linear span of all queries appearing along `p`. -/
@[expose, nolint defsWithUnderscore] def PathFrom.querySpace {P : LinearBP n Out}
    {u v : Fin P.size} (p : P.PathFrom u v) : Submodule (ZMod 2) (LinearForm n) :=
  Submodule.span (ZMod 2) { q | q ∈ p.queries }

theorem PathFrom.querySpace_eq_span {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : p.querySpace = Submodule.span (ZMod 2) { q | q ∈ p.queries } := rfl

/-- Supporting vector space `V_p = {x : ∀ q ∈ p, q(x) = 0}` of a path `p`. -/
@[expose, nolint defsWithUnderscore] def PathFrom.direction {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := { x | ∀ q ∈ p.queries, q x = 0 }
  add_mem' {x y} hx hy q hq := by simp [hx q hq, hy q hq]
  zero_mem' q _ := by simp
  smul_mem' c {x} hx q hq := by simp [hx q hq]

@[simp] theorem PathFrom.mem_direction {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) (x : Fin n → ZMod 2) :
    x ∈ p.direction ↔ ∀ q ∈ p.queries, q x = 0 := Iff.rfl

/-- Canonical affine subspace (as a set) `S_p = {x : ∀ (q, a) ∈ p, q(x) = a}` of a path `p`
(Definition 3). -/
@[expose, nolint defsWithUnderscore] def PathFrom.affineSet {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) : Set (Fin n → ZMod 2) :=
  { x | ∀ qa ∈ p.answers, qa.1 x = qa.2 }

@[simp] theorem PathFrom.mem_affineSet {P : LinearBP n Out} {u v : Fin P.size}
    (p : P.PathFrom u v) (x : Fin n → ZMod 2) :
    x ∈ p.affineSet ↔ ∀ qa ∈ p.answers, qa.1 x = qa.2 := Iff.rfl

/-- Reachability relation in the DAG of `P`. -/
@[expose, nolint defsWithUnderscore] def Reachable (P : LinearBP n Out) (u v : Fin P.size) : Prop :=
  Nonempty (P.PathFrom u v)

/-- Whether node `v` is reachable from `P.source`. -/
@[expose, nolint defsWithUnderscore] def IsReachable (P : LinearBP n Out) (v : Fin P.size) : Prop :=
  P.Reachable P.source v

theorem Reachable.refl (P : LinearBP n Out) (v : Fin P.size) : P.Reachable v v :=
  ⟨.nil v⟩

theorem Reachable.trans {P : LinearBP n Out} {u v w : Fin P.size}
    (h1 : P.Reachable u v) (h2 : P.Reachable v w) : P.Reachable u w :=
  let ⟨p1⟩ := h1
  let ⟨p2⟩ := h2
  ⟨p1.append p2⟩

/-- `Pre(v)`: the span of all queries appearing on any path from the source of `P` to `v`,
excluding the query at `v`. -/
@[expose, nolint defsWithUnderscore] def Pre (P : LinearBP n Out) (v : Fin P.size) :
    Submodule (ZMod 2) (LinearForm n) :=
  Submodule.span (ZMod 2) { q | ∃ p : P.PathFrom P.source v, q ∈ p.queries }

/-- `Post(v)`: the span of all queries in the subprogram starting at `v`. -/
@[expose, nolint defsWithUnderscore] def Post (P : LinearBP n Out) (v : Fin P.size) :
    Submodule (ZMod 2) (LinearForm n) :=
  Submodule.span (ZMod 2)
    { q | ∃ (w c0 c1 : Fin P.size), P.Reachable v w ∧ P.step w = .query q c0 c1 }

/-- `PostEff(v)`: the span of all *effective* (non-multipath, i.e., `c0 ≠ c1`) queries in the
subprogram starting at `v`. Coincides with `Post(v)` whenever `P` has no dummy multipath nodes. -/
@[expose, nolint defsWithUnderscore] def PostEff (P : LinearBP n Out) (v : Fin P.size) :
    Submodule (ZMod 2) (LinearForm n) :=
  Submodule.span (ZMod 2)
    { q | ∃ (w c0 c1 : Fin P.size), P.Reachable v w ∧ P.step w = .query q c0 c1 ∧ c0 ≠ c1 }

/-- **Definition 1 (Weakly read-once)**: every inner node `v` querying `q` satisfies
`q ∉ Pre(v)`. -/
@[expose, nolint defsWithUnderscore] def IsWeaklyReadOnce (P : LinearBP n Out) : Prop :=
  ∀ v q c0 c1, P.step v = .query q c0 c1 → q ∉ P.Pre v

/-- **Definition 1 (Strongly read-once)**: every node `v` satisfies
`Pre(v) ∩ Post(v) = {0}`. -/
@[expose, nolint defsWithUnderscore] def IsStronglyReadOnce (P : LinearBP n Out) : Prop :=
  ∀ v, P.Pre v ⊓ P.Post v = ⊥

/-- **Effectively strongly read-once**: every node `v` satisfies `Pre(v) ∩ PostEff(v) = {0}`.
Implied by `IsStronglyReadOnce` and preserved under multipath padding (Lemma 16). -/
@[expose, nolint defsWithUnderscore] def IsEffectivelyStronglyReadOnce (P : LinearBP n Out) :
    Prop :=
  ∀ v, P.Pre v ⊓ P.PostEff v = ⊥

/-- **Definition 3 (Canonical representation)**: `V_p + b = S_p` where `b ∈ S_p` and every
`q ∈ Post(v)` vanishes on `b`. -/
@[expose, nolint defsWithUnderscore] def IsCanonicalRep (P : LinearBP n Out) (v : Fin P.size)
    (p : P.PathFrom P.source v) (b : Fin n → ZMod 2) : Prop :=
  b ∈ p.affineSet ∧ ∀ q ∈ P.Post v, q b = 0

/-- Effective canonical representation: `b ∈ S_p` and every `q ∈ PostEff(v)` vanishes on `b`. -/
@[expose, nolint defsWithUnderscore] def IsEffCanonicalRep (P : LinearBP n Out) (v : Fin P.size)
    (p : P.PathFrom P.source v) (b : Fin n → ZMod 2) : Prop :=
  b ∈ p.affineSet ∧ ∀ q ∈ P.PostEff v, q b = 0

/-- A linear branching program is *full* (Section 5) if for every node `v`, all paths leading to
`v` have the same query space (equivalently, equal to `Pre(v)`). -/
@[expose, nolint defsWithUnderscore] def IsFull (P : LinearBP n Out) : Prop :=
  ∀ v (p : P.PathFrom P.source v), p.querySpace = P.Pre v

/-- A subset `A` of nodes is an *antichain* (Section 5) if none of its nodes is a descendant of
another. -/
@[expose, nolint defsWithUnderscore] def IsAntichain (P : LinearBP n Out)
    (A : Finset (Fin P.size)) : Prop :=
  ∀ u ∈ A, ∀ v ∈ A, u ≠ v → ¬ P.Reachable u v

/-- A standard (coordinate-query) branching program queries only single coordinates `x_i`. -/
@[expose, nolint defsWithUnderscore] def IsStandardCoord (P : LinearBP n Out) : Prop :=
  ∀ v q c0 c1, P.step v = .query q c0 c1 → ∃ i : Fin n, q = LinearMap.proj i

/-- Standard path read-once property: no query is repeated on any path from the source. -/
@[expose, nolint defsWithUnderscore] def IsPathReadOnce (P : LinearBP n Out) : Prop :=
  ∀ v (p : P.PathFrom P.source v), p.queries.Nodup

/-- A standard read-once branching program (Section 1.2, Theorem 8). -/
@[expose, nolint defsWithUnderscore] def IsStandardReadOnceBP (P : LinearBP n Out) : Prop :=
  P.IsStandardCoord ∧ P.IsPathReadOnce

theorem IsStronglyReadOnce.isEffectivelyStronglyReadOnce {P : LinearBP n Out}
    (h : P.IsStronglyReadOnce) : P.IsEffectivelyStronglyReadOnce := by
  intro v
  apply le_antisymm _ bot_le
  have hsub : P.PostEff v ≤ P.Post v := by
    apply Submodule.span_mono
    rintro q ⟨w, c0, c1, hr, hs, _⟩
    exact ⟨w, c0, c1, hr, hs⟩
  exact (inf_le_inf_left (P.Pre v) hsub).trans (h v).le

end LinearBP

/-! ### Parity Decision Trees (Section 2, Lemma 4) -/

/-- A parity decision tree in `n` variables over `𝔽₂`: a binary tree whose internal nodes query
linear forms over `𝔽₂` and whose leaves return values in `𝔽₂`. -/
inductive ParityDecisionTree (n : ℕ) where
  | leaf (val : ZMod 2)
  | node (q : LinearForm n) (left right : ParityDecisionTree n)

namespace ParityDecisionTree

variable {n : ℕ}

/-- Evaluate a parity decision tree on input `x`. -/
@[expose, nolint defsWithUnderscore] def eval : ParityDecisionTree n → (Fin n → ZMod 2) → ZMod 2
  | .leaf val, _ => val
  | .node q l r, x => if q x = 0 then l.eval x else r.eval x

/-- Total number of nodes (internal nodes + leaves) of a parity decision tree. -/
@[expose, nolint defsWithUnderscore] def size : ParityDecisionTree n → ℕ
  | .leaf _ => 1
  | .node _ l r => 1 + l.size + r.size

/-- Height (maximum root-to-leaf path length) of a parity decision tree. -/
@[expose, nolint defsWithUnderscore] def height : ParityDecisionTree n → ℕ
  | .leaf _ => 0
  | .node _ l r => 1 + max l.height r.height

/-- Auxiliary conversion of a parity decision tree to a `BoolLinearBP` bundling size and height
bounds so topological rank checks stay linear-time. -/
@[expose, nolint defsWithUnderscore] def toLinearBPAux :
    (T : ParityDecisionTree n) →
      { P : BoolLinearBP n // P.size = T.size ∧ ∀ v, P.rank v ≤ T.height }
  | .leaf val =>
    ⟨{ size := 1
       source := ⟨0, Nat.zero_lt_one⟩
       step := fun _ => .sink val
       rank := fun _ => 0
       rank_lt_zero := fun _ _ _ _ h => by cases h
       rank_lt_one := fun _ _ _ _ h => by cases h },
     rfl, fun _ => le_rfl⟩
  | .node q l r =>
    let ⟨Pl, hszL, hrkL⟩ := l.toLinearBPAux
    let ⟨Pr, hszR, hrkR⟩ := r.toLinearBPAux
    let sz := 1 + Pl.size + Pr.size
    let toL : Fin Pl.size → Fin sz := fun i => ⟨1 + i.1, by omega⟩
    let toR : Fin Pr.size → Fin sz := fun j => ⟨1 + Pl.size + j.1, by omega⟩
    let hTop := 1 + max l.height r.height
    ⟨{ size := sz
       source := ⟨0, by omega⟩
       step := fun v =>
         if _ : v.1 = 0 then
           .query q (toL Pl.source) (toR Pr.source)
         else if h1 : v.1 < 1 + Pl.size then
           match Pl.step ⟨v.1 - 1, by omega⟩ with
           | .sink b => .sink b
           | .query q' c0 c1 => .query q' (toL c0) (toL c1)
         else
           match Pr.step ⟨v.1 - 1 - Pl.size, by omega⟩ with
           | .sink b => .sink b
           | .query q' c0 c1 => .query q' (toR c0) (toR c1)
       rank := fun v =>
         if _ : v.1 = 0 then hTop
         else if h1 : v.1 < 1 + Pl.size then Pl.rank ⟨v.1 - 1, by omega⟩
         else Pr.rank ⟨v.1 - 1 - Pl.size, by omega⟩
       rank_lt_zero := fun v q' c0 c1 h => by
         by_cases h0 : v.1 = 0
         · simp only [h0, ↓reduceDIte, BPStep.query.injEq] at h
           obtain ⟨_, rfl, _⟩ := h
           simp only [h0, ↓reduceDIte, toL]
           have hl1 : 1 + Pl.source.1 ≠ 0 := by omega
           have hl2 : 1 + Pl.source.1 < 1 + Pl.size := by omega
           simp only [hl1, ↓reduceDIte, hl2, Nat.add_sub_cancel_left, Fin.eta]
           have := hrkL Pl.source
           omega
         · by_cases h1 : v.1 < 1 + Pl.size
           · simp only [h0, ↓reduceDIte, h1] at h ⊢
             split at h
             · cases h
             · rename_i q'' a0 a1 hs
               simp only [BPStep.query.injEq] at h
               obtain ⟨_, rfl, _⟩ := h
               have ha0 : (toL a0).1 ≠ 0 := by simp [toL]
               have ha1 : (toL a0).1 < 1 + Pl.size := by simp [toL]
               simp only [ha0, ↓reduceDIte, ha1, toL, Nat.add_sub_cancel_left, Fin.eta]
               exact Pl.rank_lt_zero ⟨v.1 - 1, by omega⟩ q'' a0 a1 hs
           · simp only [h0, ↓reduceDIte, h1] at h ⊢
             split at h
             · cases h
             · rename_i q'' a0 a1 hs
               simp only [BPStep.query.injEq] at h
               obtain ⟨_, rfl, _⟩ := h
               have ha0 : (toR a0).1 ≠ 0 := by simp [toR]
               have ha1 : ¬ (toR a0).1 < 1 + Pl.size := by simp [toR]
               simp only [ha0, ↓reduceDIte, ha1, toR]
               have hsub : 1 + Pl.size + a0.1 - 1 - Pl.size = a0.1 := by omega
               simp only [hsub, Fin.eta]
               exact Pr.rank_lt_zero ⟨v.1 - 1 - Pl.size, by omega⟩ q'' a0 a1 hs
       rank_lt_one := fun v q' c0 c1 h => by
         by_cases h0 : v.1 = 0
         · simp only [h0, ↓reduceDIte, BPStep.query.injEq] at h
           obtain ⟨_, _, rfl⟩ := h
           simp only [h0, ↓reduceDIte, toR]
           have hr1 : 1 + Pl.size + Pr.source.1 ≠ 0 := by omega
           have hr2 : ¬ 1 + Pl.size + Pr.source.1 < 1 + Pl.size := by omega
           simp only [hr1, ↓reduceDIte, hr2]
           have hsub : 1 + Pl.size + Pr.source.1 - 1 - Pl.size = Pr.source.1 := by omega
           simp only [hsub, Fin.eta]
           have := hrkR Pr.source
           omega
         · by_cases h1 : v.1 < 1 + Pl.size
           · simp only [h0, ↓reduceDIte, h1] at h ⊢
             split at h
             · cases h
             · rename_i q'' a0 a1 hs
               simp only [BPStep.query.injEq] at h
               obtain ⟨_, _, rfl⟩ := h
               have ha0 : (toL a1).1 ≠ 0 := by simp [toL]
               have ha1 : (toL a1).1 < 1 + Pl.size := by simp [toL]
               simp only [ha0, ↓reduceDIte, ha1, toL, Nat.add_sub_cancel_left, Fin.eta]
               exact Pl.rank_lt_one ⟨v.1 - 1, by omega⟩ q'' a0 a1 hs
           · simp only [h0, ↓reduceDIte, h1] at h ⊢
             split at h
             · cases h
             · rename_i q'' a0 a1 hs
               simp only [BPStep.query.injEq] at h
               obtain ⟨_, _, rfl⟩ := h
               have ha0 : (toR a1).1 ≠ 0 := by simp [toR]
               have ha1 : ¬ (toR a1).1 < 1 + Pl.size := by simp [toR]
               simp only [ha0, ↓reduceDIte, ha1, toR]
               have hsub : 1 + Pl.size + a1.1 - 1 - Pl.size = a1.1 := by omega
               simp only [hsub, Fin.eta]
               exact Pr.rank_lt_one ⟨v.1 - 1 - Pl.size, by omega⟩ q'' a0 a1 hs },
     by simp [sz, size, hszL, hszR],
     fun v => by
       have hv : v.1 < 1 + Pl.size + Pr.size := v.2
       by_cases h0 : v.1 = 0
       · simp [h0, hTop, height]
       · by_cases h1 : v.1 < 1 + Pl.size
         · simp only [h0, ↓reduceDIte, h1, height]
           have := hrkL ⟨v.1 - 1, by omega⟩
           omega
         · simp only [h0, ↓reduceDIte, h1, height]
           have := hrkR ⟨v.1 - 1 - Pl.size, by omega⟩
           omega⟩

/-- Convert a parity decision tree to a `BoolLinearBP` of the same size computing the same
function. -/
@[expose, nolint defsWithUnderscore] def toLinearBP (T : ParityDecisionTree n) : BoolLinearBP n :=
  T.toLinearBPAux.1

theorem toLinearBP_size (T : ParityDecisionTree n) : T.toLinearBP.size = T.size :=
  T.toLinearBPAux.2.1

theorem toLinearBP_leaf_step (val : ZMod 2)
    (v : Fin (ParityDecisionTree.leaf (n := n) val).toLinearBP.size) :
    (ParityDecisionTree.leaf val).toLinearBP.step v = .sink val := rfl

theorem toLinearBP_node_step_zero (q : LinearForm n) (l r : ParityDecisionTree n)
    (v : Fin (ParityDecisionTree.node q l r).toLinearBP.size) (hv : v.1 = 0) :
    (ParityDecisionTree.node q l r).toLinearBP.step v =
      .query q
        ⟨1 + l.toLinearBP.source.1, by
          have := l.toLinearBP.source.2
          have hl := toLinearBP_size l
          have hsz := toLinearBP_size (ParityDecisionTree.node q l r)
          simp only [size] at hsz; omega⟩
        ⟨1 + l.toLinearBP.size + r.toLinearBP.source.1, by
          have := r.toLinearBP.source.2
          have hl := toLinearBP_size l
          have hr := toLinearBP_size r
          have hsz := toLinearBP_size (ParityDecisionTree.node q l r)
          simp only [size] at hsz; omega⟩ := by
  change (if _ : v.1 = 0 then _ else _) = _; simp only [hv, ↓reduceDIte]; rfl

theorem toLinearBP_node_step_left (q : LinearForm n) (l r : ParityDecisionTree n)
    (i : Fin l.toLinearBP.size)
    (hi : 1 + i.1 < (ParityDecisionTree.node q l r).toLinearBP.size) :
    (ParityDecisionTree.node q l r).toLinearBP.step ⟨1 + i.1, hi⟩ =
      match l.toLinearBP.step i with
      | .sink b => .sink b
      | .query q' c0 c1 =>
        .query q'
          ⟨1 + c0.1, by
            have := c0.2; have hl := toLinearBP_size l
            have hsz := toLinearBP_size (ParityDecisionTree.node q l r)
            simp only [size] at hsz; omega⟩
          ⟨1 + c1.1, by
            have := c1.2; have hl := toLinearBP_size l
            have hsz := toLinearBP_size (ParityDecisionTree.node q l r)
            simp only [size] at hsz; omega⟩ := by
  have hv0 : (1 + i.1) ≠ 0 := by omega
  have hv1 : 1 + i.1 < 1 + l.toLinearBPAux.1.size := by
    have := i.2; dsimp only [toLinearBP] at *; omega
  have hcast : (ParityDecisionTree.node q l r).toLinearBP.step ⟨1 + i.1, hi⟩ =
      (ParityDecisionTree.node q l r).toLinearBPAux.1.step ⟨1 + i.1, by
        have := i.2; dsimp only [toLinearBP] at *; omega⟩ := rfl
  have hstep : l.toLinearBPAux.1.step ⟨1 + i.1 - 1, by
      have := i.2; dsimp only [toLinearBP] at *; omega⟩ = l.toLinearBP.step i :=
    congrArg l.toLinearBP.step (Fin.ext (by simp))
  rw [hcast]
  dsimp only [toLinearBPAux]
  simp only [hv0, hv1, ↓reduceDIte, hstep]
  cases l.toLinearBP.step i <;> rfl

theorem toLinearBP_node_step_right (q : LinearForm n) (l r : ParityDecisionTree n)
    (j : Fin r.toLinearBP.size)
    (hj : 1 + l.toLinearBP.size + j.1 < (ParityDecisionTree.node q l r).toLinearBP.size) :
    (ParityDecisionTree.node q l r).toLinearBP.step ⟨1 + l.toLinearBP.size + j.1, hj⟩ =
      match r.toLinearBP.step j with
      | .sink b => .sink b
      | .query q' c0 c1 =>
        .query q'
          ⟨1 + l.toLinearBP.size + c0.1, by
            have := c0.2; have hl := toLinearBP_size l; have hr := toLinearBP_size r
            have hsz := toLinearBP_size (ParityDecisionTree.node q l r)
            simp only [size] at hsz; omega⟩
          ⟨1 + l.toLinearBP.size + c1.1, by
            have := c1.2; have hl := toLinearBP_size l; have hr := toLinearBP_size r
            have hsz := toLinearBP_size (ParityDecisionTree.node q l r)
            simp only [size] at hsz; omega⟩ := by
  have hv0 : (1 + l.toLinearBP.size + j.1) ≠ 0 := by omega
  have hv1 : ¬ (1 + l.toLinearBP.size + j.1 < 1 + l.toLinearBPAux.1.size) := by
    dsimp only [toLinearBP] at *; omega
  have hcast : (ParityDecisionTree.node q l r).toLinearBP.step
        ⟨1 + l.toLinearBP.size + j.1, hj⟩ =
      (ParityDecisionTree.node q l r).toLinearBPAux.1.step
        ⟨1 + l.toLinearBP.size + j.1, by
          have := j.2; dsimp only [toLinearBP] at *; omega⟩ := rfl
  have hstep : r.toLinearBPAux.1.step
        ⟨1 + l.toLinearBP.size + j.1 - 1 - l.toLinearBPAux.1.size, by
          have := j.2; dsimp only [toLinearBP] at *; omega⟩ = r.toLinearBP.step j :=
    congrArg r.toLinearBP.step (Fin.ext (by dsimp only [toLinearBP] at *; omega))
  rw [hcast]
  dsimp only [toLinearBPAux]
  simp only [hv0, hv1, ↓reduceDIte, hstep]
  cases r.toLinearBP.step j <;> rfl

end ParityDecisionTree

/-! ### Affine Extractors, Dispersers, Mixedness, and Bent Functions (Sections 2.2, 3, 4, 5) -/

/-- Sign representation `(-1)^b` of `b ∈ 𝔽₂` in `ℝ`: `0 ↦ 1`, `1 ↦ -1`. -/
@[expose, nolint defsWithUnderscore] def boolSign (b : ZMod 2) : ℝ := if b = 0 then 1 else -1

@[simp] theorem boolSign_zero : boolSign 0 = 1 := by simp [boolSign]

@[simp] theorem boolSign_one : boolSign 1 = -1 := by simp [boolSign]

theorem boolSign_add (a b : ZMod 2) : boolSign (a + b) = boolSign a * boolSign b := by
  fin_cases a <;> fin_cases b
  · change boolSign (0 + 0) = boolSign 0 * boolSign 0; simp
  · change boolSign (0 + 1) = boolSign 0 * boolSign 1; simp
  · change boolSign (1 + 0) = boolSign 1 * boolSign 0; simp
  · change boolSign (1 + 1) = boolSign 1 * boolSign 1
    have h : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h]

theorem boolSign_sq (a : ZMod 2) : boolSign a * boolSign a = 1 := by
  fin_cases a
  · change boolSign 0 * boolSign 0 = 1; simp
  · change boolSign 1 * boolSign 1 = 1; simp

/-- Dimension of an affine subspace `S ⊆ 𝔽₂ⁿ` (dimension of its supporting vector space). -/
@[expose, nolint defsWithUnderscore] noncomputable def affineDim {n : ℕ}
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : ℕ :=
  Module.finrank (ZMod 2) S.direction

theorem affineDim_eq_finrank {n : ℕ}
    (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) :
    affineDim S = Module.finrank (ZMod 2) S.direction := rfl

/-- The bias of a Boolean function `f : 𝔽₂ⁿ → 𝔽₂` on the whole cube:
`|𝔼_{x ∈ U_n}[(-1)^{f(x)}]|`. -/
@[expose, nolint defsWithUnderscore] noncomputable def bias {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  |(∑ x : Fin n → ZMod 2, boolSign (f x)) / (2 : ℝ) ^ n|

/-- The bias of `f` restricted to an affine subspace `S ⊆ 𝔽₂ⁿ`:
`|𝔼_{x ∈ U(S)}[(-1)^{f(x)}]|`. -/
@[expose, nolint defsWithUnderscore] noncomputable def biasOn {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) : ℝ :=
  let := Classical.decPred (· ∈ S)
  |(∑ x ∈ Finset.univ.filter (· ∈ S), boolSign (f x)) /
    ((Finset.univ.filter (· ∈ S)).card : ℝ)|

/-- `f : 𝔽₂ⁿ → 𝔽₂` is an *affine disperser* for dimension `d` if `f` is non-constant on every
nonempty affine subspace of dimension at least `d` (Section 2.2). -/
@[expose, nolint defsWithUnderscore] def IsAffineDisperser {n : ℕ} (d : ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ S : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
    (S : Set (Fin n → ZMod 2)).Nonempty → d ≤ affineDim S → ∃ x ∈ S, ∃ y ∈ S, f x ≠ f y

/-- `f : 𝔽₂ⁿ → 𝔽₂` is an *affine extractor* for dimension `d` with bias `ε` if for every nonempty
affine subspace `S` of dimension at least `d`, `biasOn f S ≤ ε` (Section 2.2). -/
@[expose, nolint defsWithUnderscore] def IsAffineExtractor {n : ℕ} (d : ℕ) (ε : ℝ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ S : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
    (S : Set (Fin n → ZMod 2)).Nonempty → d ≤ affineDim S → biasOn f S ≤ ε

/-- A partial assignment to the variables `x₁, ..., xₙ`. -/
@[nolint defsWithUnderscore] abbrev PartialAssignment (n : ℕ) := Fin n → Option (ZMod 2)

/-- Domain `dom(σ) = {i : σ(x_i) is defined}` of a partial assignment. -/
@[expose, nolint defsWithUnderscore] def PartialAssignment.dom {n : ℕ}
    (σ : PartialAssignment n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (σ i).isSome)

@[simp] theorem PartialAssignment.mem_dom {n : ℕ} (σ : PartialAssignment n) (i : Fin n) :
    i ∈ σ.dom ↔ (σ i).isSome = true := by
  simp [PartialAssignment.dom]

/-- `a ∈ 𝔽₂ⁿ` is consistent with `σ` if `σ(x_i) = some (a_i)` for all `i ∈ dom(σ)`. -/
@[expose, nolint defsWithUnderscore] def PartialAssignment.Consistent {n : ℕ}
    (σ : PartialAssignment n) (a : Fin n → ZMod 2) : Prop :=
  ∀ i b, σ i = some b → a i = b

theorem PartialAssignment.consistent_iff {n : ℕ} (σ : PartialAssignment n)
    (a : Fin n → ZMod 2) : σ.Consistent a ↔ ∀ i b, σ i = some b → a i = b := Iff.rfl

/-- Support `supp(c) = {i : c_i ≠ 0}` of a vector `c ∈ 𝔽₂ⁿ`. -/
@[expose, nolint defsWithUnderscore] def vecSupp {n : ℕ} (c : Fin n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => c i ≠ 0)

@[simp] theorem mem_vecSupp {n : ℕ} (c : Fin n → ZMod 2) (i : Fin n) :
    i ∈ vecSupp c ↔ c i ≠ 0 := by
  simp [vecSupp]

/-- Restriction `f|_σ` of `f` by a partial assignment `σ`, evaluated on `z : Fin n → ZMod 2` by
overriding coordinates in `dom(σ)` with `σ`. -/
@[expose, nolint defsWithUnderscore] def restrictBy {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (σ : PartialAssignment n) (z : Fin n → ZMod 2) : ZMod 2 :=
  f (fun i => (σ i).getD (z i))

theorem restrictBy_apply {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (σ : PartialAssignment n) (z : Fin n → ZMod 2) :
    restrictBy f σ z = f (fun i => (σ i).getD (z i)) := rfl

/-- **Definition 7 (`d`-mixed)**: for every `I ⊆ [n]` of size at most `n - d` and every two
distinct partial assignments `σ, τ` with `dom(σ) = dom(τ) = I`, `f|_σ ≠ f|_τ`. -/
@[expose, nolint defsWithUnderscore] def IsMixed {n : ℕ} (d : ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (I : Finset (Fin n)), I.card ≤ n - d →
    ∀ (σ τ : PartialAssignment n), σ.dom = I → τ.dom = I → σ ≠ τ →
      restrictBy f σ ≠ restrictBy f τ

/-- **Definition 10 (`d`-affine mixed)**: for every nonempty affine subspace `S` of dimension at
least `d` and every vector `c ∉ S.direction`, there exists `x ∈ S` with `f(x) ≠ f(x + c)`. -/
@[expose, nolint defsWithUnderscore] def IsAffineMixed {n : ℕ} (d : ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (S : AffineSubspace (ZMod 2) (Fin n → ZMod 2)),
    (S : Set (Fin n → ZMod 2)).Nonempty → d ≤ affineDim S →
    ∀ c : Fin n → ZMod 2, c ∉ S.direction → ∃ x ∈ S, f x ≠ f (x + c)

/-- Directional derivative `D_a f(x) = f(x + a) + f(x)` (Section 4). -/
@[expose, nolint defsWithUnderscore] def dirDeriv {n : ℕ} (a : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) : (Fin n → ZMod 2) → ZMod 2 :=
  fun x => f (x + a) + f x

theorem dirDeriv_apply {n : ℕ} (a : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) (x : Fin n → ZMod 2) :
    dirDeriv a f x = f (x + a) + f x := rfl

/-- **Definition 12 (Directional affine extractor)**: for every non-zero `a ∈ 𝔽₂ⁿ`, `D_a f` is an
affine extractor for dimension `d` with bias `ε`. -/
@[expose, nolint defsWithUnderscore] def IsDirectionalAffineExtractor {n : ℕ} (d : ℕ) (ε : ℝ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ a : Fin n → ZMod 2, a ≠ 0 → IsAffineExtractor d ε (dirDeriv a f)

/-- **Definition 12 (Directional affine disperser)**: for every non-zero `a ∈ 𝔽₂ⁿ`, `D_a f` is an
affine disperser for dimension `d`. -/
@[expose, nolint defsWithUnderscore] def IsDirectionalAffineDisperser {n : ℕ} (d : ℕ)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ a : Fin n → ZMod 2, a ≠ 0 → IsAffineDisperser d (dirDeriv a f)

/-- Normalized Fourier coefficient `f̂_±(α) = 2^{-n} ∑_x (-1)^{f(x) + α · x}` of the `±1`
representation of `f : 𝔽₂ⁿ → 𝔽₂`. -/
@[expose, nolint defsWithUnderscore] noncomputable def fourierCoeff {n : ℕ}
    (f : (Fin n → ZMod 2) → ZMod 2) (α : Fin n → ZMod 2) : ℝ :=
  (∑ x : Fin n → ZMod 2, boolSign (f x + ∑ i : Fin n, α i * x i)) / (2 : ℝ) ^ n

/-- A Boolean function `f : 𝔽₂ⁿ → 𝔽₂` is *bent* (Section 4) if all Fourier coefficients of its
`±1` representation have the same absolute value. -/
@[expose, nolint defsWithUnderscore] def IsBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ α β : Fin n → ZMod 2, |fourierCoeff f α| = |fourierCoeff f β|

/-- Relative Hamming distance `dist(f, g) = Pr_{x ∈ U_n}[f(x) ≠ g(x)]` between Boolean functions
`f, g : 𝔽₂ⁿ → 𝔽₂` (Section 5). -/
@[expose, nolint defsWithUnderscore] noncomputable def relDist {n : ℕ}
    (f g : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  ((Finset.univ.filter (fun x : Fin n → ZMod 2 => f x ≠ g x)).card : ℝ) / (2 : ℝ) ^ n

/-! ### Regular `Res[⊕]` Refutations and CNF Search Problem (Sections 1.3 & 6, Definition 2) -/

/-- A CNF formula in `n` variables, matching `PaperLib.ProofComplexity`. -/
@[nolint defsWithUnderscore] abbrev CNFFormula (n : ℕ) := List (List (Fin n × Bool))

/-- A linear branching program `P : LinearBP n (Fin F.length)` solves the search problem for an
unsatisfiable CNF `F` if on every assignment `x ∈ 𝔽₂ⁿ`, `P` outputs the index of a clause of `F`
falsified by `x`. -/
@[expose, nolint defsWithUnderscore] def SolvesSearchProblem {n : ℕ} (F : CNFFormula n)
    (P : LinearBP n (Fin F.length)) : Prop :=
  ∀ x : Fin n → ZMod 2,
    evalCNFClause (F.get (P.eval x)) (fun i => zmodToBool (x i)) = false

/-- Justification of a node in a `Res[⊕]` proof DAG. -/
inductive ResXorNodeStep (n : ℕ) (F : CNFFormula n) (V : Type) where
  | ax (idx : Fin F.length)
  | weaken (parent : V)
  | resolve (q : Finset (Fin n)) (p0 p1 : V)

/-- A `Res[⊕]` refutation DAG of a CNF formula `F` (Section 1.3, Definition 2), using
`PaperLib.ProofComplexity.LinearClause (Fin n)`. The topological rank decreases from derived
clauses to their premises (so axioms have minimal rank and the empty-clause root has maximal rank).
Its size is `size` (total number of nodes in the proof DAG). -/
structure ResXorDAG (n : ℕ) (F : CNFFormula n) where
  /-- Total number of nodes (clauses) in the refutation DAG. -/
  size : ℕ
  /-- The root node deriving the empty clause `⊥`. -/
  root : Fin size
  /-- Linear clause at each node. -/
  clause : Fin size → LinearClause (Fin n)
  /-- Derivation rule applied at each node. -/
  step : Fin size → ResXorNodeStep n F (Fin size)
  /-- Topological rank decreasing from conclusion to premise (acyclic proof DAG). -/
  rank : Fin size → ℕ
  /-- The root derives the empty clause `⊥`. -/
  root_empty : clause root = []
  /-- Axiom nodes are clauses of `F`. -/
  ax_valid : ∀ v idx, step v = .ax idx → clause v = LinearClause.ofCNFClause (F.get idx)
  /-- Weakening steps are semantically implied and strictly decrease rank. -/
  weaken_valid : ∀ v p, step v = .weaken p →
    LinearClause.SemImplies (clause p) (clause v) ∧ rank p < rank v
  /-- Resolution steps resolve `(q = 0) ∨ C₀` and `(q = 1) ∨ C₁` to `C₀ ∨ C₁` and strictly
  decrease rank. -/
  resolve_valid : ∀ v q p0 p1, step v = .resolve q p0 p1 →
    (∀ e ∈ clause p0, e = ⟨q, false⟩ ∨ e ∈ clause v) ∧
    (∀ e ∈ clause p1, e = ⟨q, true⟩ ∨ e ∈ clause v) ∧
    rank p0 < rank v ∧ rank p1 < rank v

attribute [nolint defsWithUnderscore] ResXorDAG.size ResXorDAG.root ResXorDAG.clause
attribute [nolint defsWithUnderscore] ResXorDAG.step ResXorDAG.rank

namespace ResXorDAG

variable {n : ℕ} {F : CNFFormula n}

/-- One reverse-derivation edge from a derived clause `u` to one of its premises `v`. -/
@[expose, nolint defsWithUnderscore] def PremiseEdge (R : ResXorDAG n F) (u v : Fin R.size) :
    Prop :=
  R.step u = .weaken v ∨ ∃ q p0 p1, R.step u = .resolve q p0 p1 ∧ (v = p0 ∨ v = p1)

/-- `DerivedFrom R u v` holds if `u` is derived from `v` (zero or more steps, i.e., `v` is an
ancestor of `u` in the proof DAG). -/
@[expose, nolint defsWithUnderscore] def DerivedFrom (R : ResXorDAG n F) :
    Fin R.size → Fin R.size → Prop :=
  Relation.ReflTransGen R.PremiseEdge

/-- **Definition 2 (Regular `Res[⊕]`)**: for every clause node `v` obtained by the resolution rule
on a linear literal `q`, the span of all linear literals `q'` appearing in any application of the
resolution rule to `v` or a clause derived from `v` (i.e. any resolution node `w` strictly derived
from `v`) does not contain `q`. -/
@[expose, nolint defsWithUnderscore] def IsRegular (R : ResXorDAG n F) : Prop :=
  ∀ v q p0 p1, R.step v = .resolve q p0 p1 →
    finsetToForm q ∉ Submodule.span (ZMod 2)
      { f : LinearForm n | ∃ (w : Fin R.size) (q' : Finset (Fin n)) (u0 u1 : Fin R.size),
        R.step w = .resolve q' u0 u1 ∧ (R.DerivedFrom u0 v ∨ R.DerivedFrom u1 v) ∧
        f = finsetToForm q' }

end ResXorDAG

end Papers.lipics_ccc_2022_4
