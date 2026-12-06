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

public import Papers.arxiv_2201_10997.FullBP

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Weakly Read-Once Linear Branching Programs and `Res[⊕]`

This module formalizes Section 6 (Theorem 19, `mixedness.tex:623-665`) of Gryaznov, Pudlák, and
Talebanfard, "Linear Branching Programs and Directional Affine Extractors" (`arXiv:2201.10997v1`):
the bidirectional correspondence between `Res[⊕]` refutations of unsatisfiable (linear) CNFs and
linear branching programs solving the associated search problem.

## Main declarations

- `LinearLiteral`, `LinearClause`, `LinearClause.Satisfies`, `LinearClause.Falsifies`,
  `LinearClause.SemImplies`, `LinearClause.rowSpace`, `IsCNFClause`, `IsStandardCNF`,
  `Unsatisfiable`, `LinearBP.SolvesSearch`: linear clauses over `𝔽₂`, CNFs, and CNF search
  problems.
- `ResLinStep`, `ResLinHasEdge`, `ResLinRefutation`, `ResLinRefutation.resPre`,
  `ResLinRefutation.IsRegular`: DAG-like `Res[⊕]` refutations (with axiom, semantic weakening,
  and linear resolution rules) and regularity.
- `ResLinRefutation.toLinearBP`, `ResLinRefutation.toLinearBP_solvesSearch`,
  `ResLinRefutation.toLinearBP_card_le`, `ResLinRefutation.toLinearBP_isWeaklyReadOnce`:
  Theorem 19 Part 1 (`mixedness.tex:625`), translating any `Res[⊕]` refutation into a linear BP
  solving the search problem without increasing size (and preserving weak read-once when regular).
- `LinearBP.toRegularResLin`, `LinearBP.toRegularResLin_isRegular`,
  `LinearBP.toRegularResLin_card_le`, `LinearBP.toRegularResLin_card_le_ten_mul`:
  Theorem 19 Part 2 (`mixedness.tex:627`), translating any weakly read-once linear BP of size `s`
  solving the search problem for a CNF in `n` variables into a regular `Res[⊕]` refutation of size
  `O(n * s)` (`≤ 10 * n * s` for `n ≥ 1`, unconditionally `≤ 3 * (s + 2 * n * s) + 1`).
- `resLin_correspondence_nonvacuous`, `resLin_dag_reuse_nonvacuous`: concrete joint non-vacuity
  witnesses instantiating Theorem 19 (including multi-literal DAG clause reuse without weakening).
-/

public section

namespace Papers.arxiv_2201_10997

/-! ### Linear clauses, CNFs, and search problems -/

section Clauses

variable (E : Type*) [AddCommGroup E] [Module (ZMod 2) E]

/-- A linear literal `q(x) = a` over `ZMod 2`. -/
abbrev LinearLiteral := Module.Dual (ZMod 2) E × ZMod 2

/-- A linear clause represented as a finite disjunction (list) of linear literals. -/
abbrev LinearClause := List (LinearLiteral E)

end Clauses

namespace LinearClause

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

/-- An assignment `x : E` satisfies a linear clause `C` if some equation `(q, a) ∈ C` holds at
`x`. -/
@[expose]
def Satisfies (C : LinearClause E) (x : E) : Prop :=
  ∃ lit ∈ C, lit.1 x = lit.2

/-- An assignment `x : E` falsifies a linear clause `C` if every equation `(q, a) ∈ C` fails at
`x`. -/
@[expose]
def Falsifies (C : LinearClause E) (x : E) : Prop :=
  ∀ lit ∈ C, lit.1 x ≠ lit.2

/-- Semantic implication `C ⊨ D`: every assignment satisfying `C` also satisfies `D`. -/
@[expose]
def SemImplies (C D : LinearClause E) : Prop :=
  ∀ x : E, C.Satisfies x → D.Satisfies x

/-- The row space of a linear clause `C`: the span of all linear forms occurring in `C`. -/
@[expose]
def rowSpace (C : LinearClause E) : Submodule (ZMod 2) (Module.Dual (ZMod 2) E) :=
  Submodule.span (ZMod 2) {q | ∃ a : ZMod 2, (q, a) ∈ C}

theorem falsifies_iff_not_satisfies (C : LinearClause E) (x : E) :
    C.Falsifies x ↔ ¬ C.Satisfies x := by
  simp only [Falsifies, Satisfies, not_exists, not_and]

theorem falsifies_nil (x : E) : LinearClause.Falsifies ([] : LinearClause E) x := by
  simp [Falsifies]

theorem falsifies_cons (lit : LinearLiteral E) (C : LinearClause E) (x : E) :
    LinearClause.Falsifies (lit :: C) x ↔ lit.1 x ≠ lit.2 ∧ C.Falsifies x := by
  simp [Falsifies]

theorem falsifies_append (C₁ C₂ : LinearClause E) (x : E) :
    LinearClause.Falsifies (C₁ ++ C₂) x ↔ C₁.Falsifies x ∧ C₂.Falsifies x := by
  simp [Falsifies, or_imp, forall_and]

theorem semImplies_iff_falsifies (C D : LinearClause E) :
    C.SemImplies D ↔ ∀ x : E, D.Falsifies x → C.Falsifies x := by
  simp only [SemImplies, falsifies_iff_not_satisfies]
  exact ⟨fun h x hD hC ↦ hD (h x hC), fun h x hC ↦ by_contra fun hD ↦ h x hD hC⟩

theorem rowSpace_append (C₁ C₂ : LinearClause E) :
    (C₁ ++ C₂).rowSpace = C₁.rowSpace ⊔ C₂.rowSpace := by
  simp only [rowSpace, List.mem_append]
  have hset : {q | ∃ a : ZMod 2, (q, a) ∈ C₁ ∨ (q, a) ∈ C₂} =
      {q | ∃ a : ZMod 2, (q, a) ∈ C₁} ∪ {q | ∃ a : ZMod 2, (q, a) ∈ C₂} := by
    ext q; simp [exists_or]
  rw [hset, Submodule.span_union]

end LinearClause

section CNFAndSearch

/-- A linear clause on `Fin n → ZMod 2` is a standard CNF clause if every literal queries a single
coordinate `LinearMap.proj i`. -/
@[expose]
def IsCNFClause {n : ℕ} (C : LinearClause (Fin n → ZMod 2)) : Prop :=
  ∀ lit ∈ C, ∃ i : Fin n, lit.1 = LinearMap.proj i

/-- A family of clauses on `Fin n → ZMod 2` is a standard CNF if every clause is a standard CNF
clause. -/
@[expose]
def IsStandardCNF {n m : ℕ} (F : Fin m → LinearClause (Fin n → ZMod 2)) : Prop :=
  ∀ i : Fin m, IsCNFClause (F i)

/-- A family of linear clauses `F : Fin m → LinearClause E` is unsatisfiable if every assignment
`x : E` falsifies at least one clause `F i`. -/
@[expose]
def Unsatisfiable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ}
    (F : Fin m → LinearClause E) : Prop :=
  ∀ x : E, ∃ i : Fin m, (F i).Falsifies x

/-- A finite linear branching program `P` outputting clause indices `Fin m` solves the search
problem for `F` if on every input `x : E`, the clause `F (P.eval x)` is falsified by `x`. -/
@[expose]
def LinearBP.SolvesSearch {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {m : ℕ} {V : Type*} [Finite V] (P : LinearBP E (Fin m) V)
    (F : Fin m → LinearClause E) : Prop :=
  ∀ x : E, (F (P.eval x)).Falsifies x

/-- Any clause family admitting a linear BP solving its search problem is unsatisfiable. -/
theorem LinearBP.SolvesSearch.unsatisfiable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    {m : ℕ} {V : Type*} [Finite V] {P : LinearBP E (Fin m) V}
    {F : Fin m → LinearClause E} (h : P.SolvesSearch F) : Unsatisfiable F :=
  fun x ↦ ⟨P.eval x, h x⟩

end CNFAndSearch

/-! ### `Res[⊕]` refutations and regularity -/

section ResLinDefs

/-- Derivation step at a vertex of a `Res[⊕]` proof DAG: an input axiom clause, a semantic
weakening of a single premise, or a linear resolution step eliminating a linear form `q`. -/
inductive ResLinStep (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] (m : ℕ) (V : Type*) where
  /-- Input clause `F idx`. -/
  | axiom_ (idx : Fin m)
  /-- Weakening from premise `u`. -/
  | weaken (u : V)
  /-- Linear resolution on `q` from `u₀` (containing `q = 0`) and `u₁` (containing `q = 1`). -/
  | resolve (u₀ u₁ : V) (q : Module.Dual (ZMod 2) E) (C₀ C₁ : LinearClause E)

/-- Top-down directed edge relation of a `Res[⊕]` proof DAG (from derived clause to premise). -/
@[expose]
def ResLinHasEdge {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ} {V : Type*}
    (step : V → ResLinStep E m V) (v u : V) : Prop :=
  (step v = .weaken u) ∨
    ∃ u₀ u₁ q C₀ C₁, step v = .resolve u₀ u₁ q C₀ C₁ ∧ (u = u₀ ∨ u = u₁)

/-- A DAG-like `Res[⊕]` refutation of a clause family `F : Fin m → LinearClause E` with vertex
set `V`. -/
structure ResLinRefutation (E : Type*) [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ}
    (F : Fin m → LinearClause E) (V : Type*) where
  /-- The root vertex deriving the empty clause `[]`. -/
  root : V
  /-- The linear clause derived at each vertex. -/
  clause : V → LinearClause E
  /-- The derivation rule applied at each vertex. -/
  step : V → ResLinStep E m V
  /-- The root derives the empty clause. -/
  root_empty : clause root = []
  /-- Acyclicity of the proof DAG. -/
  acyclic : ∀ v, ¬ Relation.TransGen (ResLinHasEdge step) v v
  /-- Soundness of every derivation step (order-independent over literals in each clause). -/
  valid : ∀ v, match step v with
    | .axiom_ idx => ∀ lit, lit ∈ clause v ↔ lit ∈ F idx
    | .weaken u => (clause u).SemImplies (clause v)
    | .resolve u₀ u₁ q C₀ C₁ =>
        (∀ lit, lit ∈ clause u₀ ↔ lit = (q, 0) ∨ lit ∈ C₀) ∧
        (∀ lit, lit ∈ clause u₁ ↔ lit = (q, 1) ∨ lit ∈ C₁) ∧
        (∀ lit, lit ∈ clause v ↔ lit ∈ C₀ ∨ lit ∈ C₁)

namespace ResLinRefutation

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] {m : ℕ}
  {F : Fin m → LinearClause E} {V : Type*}

/-- The subspace spanned by all linear forms resolved strictly above `v` (closer to the root) in
a `Res[⊕]` refutation. -/
@[expose]
def resPre (π : ResLinRefutation E F V) (v : V) :
    Submodule (ZMod 2) (Module.Dual (ZMod 2) E) :=
  Submodule.span (ZMod 2)
    {q | ∃ u u₀ u₁ C₀ C₁, π.step u = .resolve u₀ u₁ q C₀ C₁ ∧
      Relation.TransGen (ResLinHasEdge π.step) u v}

/-- A `Res[⊕]` refutation is regular if every resolution step at `v` resolves on a linear form
outside `π.resPre v` (hence resolved forms along any root-to-leaf path are linearly independent). -/
@[expose]
def IsRegular (π : ResLinRefutation E F V) : Prop :=
  ∀ v u₀ u₁ q C₀ C₁, π.step v = .resolve u₀ u₁ q C₀ C₁ → q ∉ π.resPre v

/-- Reversed edge relation of a finite `Res[⊕]` refutation is well-founded. -/
theorem wf_revEdge [Finite V] (π : ResLinRefutation E F V) :
    WellFounded (fun u v ↦ ResLinHasEdge π.step v u) := by
  let r : V → V → Prop := fun u v ↦ Relation.TransGen (ResLinHasEdge π.step) v u
  have htrans : IsTrans V r := ⟨fun _ _ _ hab hbc ↦ Relation.TransGen.trans hbc hab⟩
  have hirrefl : Std.Irrefl r := ⟨fun v hv ↦ π.acyclic v hv⟩
  exact Subrelation.wf (fun {u v} h ↦ Relation.TransGen.single h)
    (Finite.wellFounded_of_trans_of_irrefl r)

/-! ### Theorem 19 Part 1 (`mixedness.tex:625`): `Res[⊕]` refutation → linear BP -/

/-- Contract chains of weakening edges starting from `v` to reach a non-weakening vertex. -/
noncomputable def skipWeaken [Finite V] (π : ResLinRefutation E F V) (v : V) : V :=
  (π.wf_revEdge).fix (fun u rec ↦
    match h : π.step u with
    | .weaken w => rec w (Or.inl h)
    | .axiom_ _ => u
    | .resolve _ _ _ _ _ => u) v

private theorem skipWeaken_weaken [Finite V] (π : ResLinRefutation E F V) {v w : V}
    (hv : π.step v = .weaken w) : π.skipWeaken v = π.skipWeaken w := by
  rw [skipWeaken, WellFounded.fix_eq]
  split <;> rename_i h <;> rw [hv] at h <;> cases h; rfl

private theorem skipWeaken_axiom [Finite V] (π : ResLinRefutation E F V) {v : V} {idx : Fin m}
    (hv : π.step v = .axiom_ idx) : π.skipWeaken v = v := by
  rw [skipWeaken, WellFounded.fix_eq]
  split <;> simp_all

private theorem skipWeaken_resolve [Finite V] (π : ResLinRefutation E F V) {v u₀ u₁ : V}
    {q : Module.Dual (ZMod 2) E} {C₀ C₁ : LinearClause E}
    (hv : π.step v = .resolve u₀ u₁ q C₀ C₁) : π.skipWeaken v = v := by
  rw [skipWeaken, WellFounded.fix_eq]
  split <;> simp_all

private theorem skipWeaken_reach [Finite V] (π : ResLinRefutation E F V) (v : V) :
    Relation.ReflTransGen (ResLinHasEdge π.step) v (π.skipWeaken v) := by
  induction v using π.wf_revEdge.induction with
  | h u ih =>
    cases hu : π.step u with
    | axiom_ idx => rw [skipWeaken_axiom π hu]
    | resolve u₀ u₁ q C₀ C₁ => rw [skipWeaken_resolve π hu]
    | weaken w =>
      rw [skipWeaken_weaken π hu]
      exact .head (Or.inl hu) (ih w (Or.inl hu))

private theorem skipWeaken_not_weaken [Finite V] (π : ResLinRefutation E F V) (v : V) (w : V) :
    π.step (π.skipWeaken v) ≠ .weaken w := by
  induction v using π.wf_revEdge.induction with
  | h u ih =>
    cases hu : π.step u with
    | axiom_ idx => rw [skipWeaken_axiom π hu, hu]; intro h; cases h
    | resolve u₀ u₁ q C₀ C₁ => rw [skipWeaken_resolve π hu, hu]; intro h; cases h
    | weaken w' => rw [skipWeaken_weaken π hu]; exact ih w' (Or.inl hu)

private theorem skipWeaken_falsifies [Finite V] (π : ResLinRefutation E F V) {v : V} {x : E}
    (hf : (π.clause v).Falsifies x) : (π.clause (π.skipWeaken v)).Falsifies x := by
  induction v using π.wf_revEdge.induction with
  | h u ih =>
    cases hu : π.step u with
    | axiom_ idx => rwa [skipWeaken_axiom π hu]
    | resolve u₀ u₁ q C₀ C₁ => rwa [skipWeaken_resolve π hu]
    | weaken w =>
      rw [skipWeaken_weaken π hu]
      have hvalid := π.valid u
      rw [hu] at hvalid
      exact ih w (Or.inl hu) ((LinearClause.semImplies_iff_falsifies _ _).mp hvalid x hf)

/-- Auxiliary branching-program label function on all vertices of `π` (used to define reachable
vertices in `BPVert`). -/
noncomputable def rawBPLabel [Finite V] (π : ResLinRefutation E F V) (v : V) :
    NodeKind E V (Fin m) :=
  match π.step v with
  | .axiom_ idx => .sink idx
  | .resolve u₀ u₁ q _ _ => .query q (π.skipWeaken u₁) (π.skipWeaken u₀)
  | .weaken _ =>
    -- Never reached from `skipWeaken π.root` because `skipWeaken` lands on non-weakening nodes.
    .query 0 v v

private theorem rawBPLabel_step_trans [Finite V] (π : ResLinRefutation E F V) {u w : V}
    (hu_nw : ∀ y, π.step u ≠ .weaken y) (h : HasEdge (rawBPLabel π) u w) :
    Relation.TransGen (ResLinHasEdge π.step) u w ∧ ∀ y, π.step w ≠ .weaken y := by
  rcases h with ⟨q, z, o, hl, hmem⟩
  simp only [rawBPLabel] at hl
  cases hsu : π.step u with
  | axiom_ idx => simp [hsu] at hl
  | weaken y => exact absurd hsu (hu_nw y)
  | resolve u₀ u₁ q' C₀ C₁ =>
    simp only [hsu, NodeKind.query.injEq] at hl
    rcases hl with ⟨rfl, rfl, rfl⟩
    rcases hmem with rfl | rfl
    · refine ⟨.head' (Or.inr ⟨u₀, u₁, q', C₀, C₁, hsu, Or.inr rfl⟩) (π.skipWeaken_reach u₁),
        π.skipWeaken_not_weaken u₁⟩
    · refine ⟨.head' (Or.inr ⟨u₀, u₁, q', C₀, C₁, hsu, Or.inl rfl⟩) (π.skipWeaken_reach u₀),
        π.skipWeaken_not_weaken u₀⟩

/-- The reachable non-weakening vertices of `π`, serving as the vertex set of `π.toLinearBP`. -/
abbrev BPVert [Finite V] (π : ResLinRefutation E F V) : Type _ :=
  {v : V // Relation.ReflTransGen (HasEdge (rawBPLabel π)) (π.skipWeaken π.root) v}

private theorem bpVert_not_weaken [Finite V] (π : ResLinRefutation E F V) (v : BPVert π) :
    ∀ y, π.step v.1 ≠ .weaken y := by
  rcases v with ⟨v, hv⟩
  induction hv with
  | refl => exact π.skipWeaken_not_weaken π.root
  | tail _ he ih => exact (rawBPLabel_step_trans π ih he).2

private theorem bpVert_transGen [Finite V] (π : ResLinRefutation E F V) {u v : BPVert π}
    (h : Relation.TransGen (HasEdge (rawBPLabel π)) u.1 v.1) :
    Relation.TransGen (ResLinHasEdge π.step) u.1 v.1 := by
  have haux : ∀ {a b : V}, (∀ y, π.step a ≠ .weaken y) →
      Relation.TransGen (HasEdge (rawBPLabel π)) a b →
      Relation.TransGen (ResLinHasEdge π.step) a b ∧ ∀ y, π.step b ≠ .weaken y := by
    intro a b ha htr
    induction htr with
    | single he => exact rawBPLabel_step_trans π ha he
    | tail _ he ih =>
      have h2 := rawBPLabel_step_trans π ih.2 he
      exact ⟨ih.1.trans h2.1, h2.2⟩
  exact (haux (bpVert_not_weaken π u) h).1

private noncomputable def bpLabel [Finite V] (π : ResLinRefutation E F V) (v : BPVert π) :
    NodeKind E (BPVert π) (Fin m) :=
  match h : π.step v.1 with
  | .axiom_ idx => .sink idx
  | .resolve u₀ u₁ q _ _ =>
    let z : BPVert π := ⟨π.skipWeaken u₁,
      v.2.tail ⟨q, π.skipWeaken u₁, π.skipWeaken u₀, by simp [rawBPLabel, h], Or.inl rfl⟩⟩
    let o : BPVert π := ⟨π.skipWeaken u₀,
      v.2.tail ⟨q, π.skipWeaken u₁, π.skipWeaken u₀, by simp [rawBPLabel, h], Or.inr rfl⟩⟩
    .query q z o
  | .weaken w => absurd h (bpVert_not_weaken π v w)

private theorem bpLabel_axiom [Finite V] (π : ResLinRefutation E F V) {v : BPVert π} {idx : Fin m}
    (h : π.step v.1 = .axiom_ idx) : bpLabel π v = .sink idx := by
  unfold bpLabel
  split
  · rename_i h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i h'; rw [h] at h'; cases h'

private theorem bpLabel_resolve [Finite V] (π : ResLinRefutation E F V) {v : BPVert π}
    {u₀ u₁ : V} {q : Module.Dual (ZMod 2) E} {C₀ C₁ : LinearClause E}
    (h : π.step v.1 = .resolve u₀ u₁ q C₀ C₁) :
    bpLabel π v = .query q
      ⟨π.skipWeaken u₁,
        v.2.tail ⟨q, π.skipWeaken u₁, π.skipWeaken u₀, by simp [rawBPLabel, h], Or.inl rfl⟩⟩
      ⟨π.skipWeaken u₀,
        v.2.tail ⟨q, π.skipWeaken u₁, π.skipWeaken u₀, by simp [rawBPLabel, h], Or.inr rfl⟩⟩ := by
  unfold bpLabel
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i h'; rw [h] at h'; cases h'; rfl
  · rename_i h'; rw [h] at h'; cases h'

private theorem hasEdge_bpLabel_imp [Finite V] (π : ResLinRefutation E F V) {u v : BPVert π}
    (h : HasEdge (bpLabel π) u v) : HasEdge (rawBPLabel π) u.1 v.1 := by
  rcases h with ⟨q, z, o, hl, hmem⟩
  cases hsu : π.step u.1 with
  | axiom_ idx => rw [bpLabel_axiom π hsu] at hl; cases hl
  | weaken w => exact absurd hsu (bpVert_not_weaken π u w)
  | resolve u₀ u₁ q' C₀ C₁ =>
    rw [bpLabel_resolve π hsu] at hl
    cases hl
    refine ⟨q, π.skipWeaken u₁, π.skipWeaken u₀, by simp [rawBPLabel, hsu], ?_⟩
    rcases hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- Theorem 19 Part 1 (`mixedness.tex:625`): the linear branching program extracted from a `Res[⊕]`
refutation `π` by labeling resolution branches and contracting weakening edges. -/
noncomputable def toLinearBP [Finite V] (π : ResLinRefutation E F V) :
    LinearBP E (Fin m) (BPVert π) where
  source := ⟨π.skipWeaken π.root, .refl⟩
  label := bpLabel π
  acyclic v hv := by
    have htr : ∀ {a b : BPVert π}, Relation.TransGen (HasEdge (bpLabel π)) a b →
        Relation.TransGen (HasEdge (rawBPLabel π)) a.1 b.1 := by
      intro a b hab
      induction hab with
      | single he => exact .single (hasEdge_bpLabel_imp π he)
      | tail _ he ih => exact ih.tail (hasEdge_bpLabel_imp π he)
    exact π.acyclic v.1 (bpVert_transGen π (htr hv))
  reachable v := by
    rcases v with ⟨v, hv⟩
    have hlift : ∀ (w : V) (hw : Relation.ReflTransGen (HasEdge (rawBPLabel π))
        (π.skipWeaken π.root) w),
        Relation.ReflTransGen (HasEdge (bpLabel π))
          ⟨π.skipWeaken π.root, .refl⟩ ⟨w, hw⟩ := by
      intro w hw
      induction hw with
      | refl => exact .refl
      | @tail b c hrb hbc ih =>
        have hbnw : ∀ y, π.step b ≠ .weaken y := bpVert_not_weaken π ⟨b, hrb⟩
        rcases hbc with ⟨q, z, o, hlb, hmem⟩
        simp only [rawBPLabel] at hlb
        cases hsb : π.step b with
        | axiom_ idx => simp [hsb] at hlb
        | weaken y => exact absurd hsb (hbnw y)
        | resolve u₀ u₁ q' C₀ C₁ =>
          simp only [hsb, NodeKind.query.injEq] at hlb
          rcases hlb with ⟨rfl, rfl, rfl⟩
          refine (ih).tail ⟨q', _, _, bpLabel_resolve π (v := ⟨b, hrb⟩) hsb, ?_⟩
          rcases hmem with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
    exact hlift v hv

/-- Theorem 19 Part 1 (`mixedness.tex:625`, size bound): `π.toLinearBP` has size at most `|V|`. -/
theorem toLinearBP_card_le [Fintype V] (π : ResLinRefutation E F V)
    [Fintype (BPVert π)] : Fintype.card (BPVert π) ≤ Fintype.card V := by
  exact Fintype.card_subtype_le _

/-- Theorem 19 Part 1 (`mixedness.tex:625`, correctness): `π.toLinearBP` solves the search problem
for `F`. -/
theorem toLinearBP_solvesSearch [Finite V] (π : ResLinRefutation E F V) :
    (π.toLinearBP).SolvesSearch F := by
  intro x
  have haux : ∀ (v : BPVert π), (π.clause v.1).Falsifies x →
      (F ((π.toLinearBP).evalFrom v x)).Falsifies x := by
    intro v
    induction v using (π.toLinearBP).wf_revEdge.induction with
    | h u ih =>
      intro hfals
      cases hsu : π.step u.1 with
      | weaken w => exact absurd hsu (bpVert_not_weaken π u w)
      | axiom_ idx =>
        have hl : (π.toLinearBP).label u = .sink idx := bpLabel_axiom π hsu
        rw [LinearBP.evalFrom_sink _ hl]
        have hval := π.valid u.1
        rw [hsu] at hval
        intro lit hlit
        exact hfals lit ((hval lit).mpr hlit)
      | resolve u₀ u₁ q C₀ C₁ =>
        have hval := π.valid u.1
        rw [hsu] at hval
        rcases hval with ⟨hcu₀, hcu₁, hcu⟩
        let z : BPVert π := ⟨π.skipWeaken u₁,
          u.2.tail ⟨q, π.skipWeaken u₁, π.skipWeaken u₀, by simp [rawBPLabel, hsu], Or.inl rfl⟩⟩
        let o : BPVert π := ⟨π.skipWeaken u₀,
          u.2.tail ⟨q, π.skipWeaken u₁, π.skipWeaken u₀, by simp [rawBPLabel, hsu], Or.inr rfl⟩⟩
        have hl : (π.toLinearBP).label u = .query q z o := bpLabel_resolve π hsu
        rw [LinearBP.evalFrom_query _ hl]
        split_ifs with hq
        · have hu₁_fals : (π.clause u₁).Falsifies x := by
            intro lit hlit
            rcases (hcu₁ lit).mp hlit with rfl | hC₁
            · simp [hq]
            · exact hfals lit ((hcu lit).mpr (Or.inr hC₁))
          exact ih z ⟨q, z, o, hl, Or.inl rfl⟩ (π.skipWeaken_falsifies hu₁_fals)
        · have hq1 : q x = 1 := by
            have h01 : q x = 0 ∨ q x = 1 := by
              generalize q x = b; fin_cases b <;> first | exact Or.inl rfl | exact Or.inr rfl
            exact h01.resolve_left hq
          have hu₀_fals : (π.clause u₀).Falsifies x := by
            intro lit hlit
            rcases (hcu₀ lit).mp hlit with rfl | hC₀
            · simp [hq1]
            · exact hfals lit ((hcu lit).mpr (Or.inl hC₀))
          exact ih o ⟨q, z, o, hl, Or.inr rfl⟩ (π.skipWeaken_falsifies hu₀_fals)
  have hroot : (π.clause π.root).Falsifies x := by
    rw [π.root_empty]; exact LinearClause.falsifies_nil x
  rw [LinearBP.eval_def]
  exact haux ⟨π.skipWeaken π.root, .refl⟩ (π.skipWeaken_falsifies hroot)

/-- Regularity bonus for Part 1: if `π` is regular, then `π.toLinearBP` is weakly read-once. -/
theorem toLinearBP_isWeaklyReadOnce [Finite V] {π : ResLinRefutation E F V} (hreg : π.IsRegular) :
    (π.toLinearBP).IsWeaklyReadOnce := by
  intro v q z o hlv hmem
  cases hsv : π.step v.1 with
  | axiom_ idx =>
    rw [show (π.toLinearBP).label v = .sink idx from bpLabel_axiom π hsv] at hlv
    cases hlv
  | weaken w => exact absurd hsv (bpVert_not_weaken π v w)
  | resolve u₀ u₁ q' C₀ C₁ =>
    have hlv' : (π.toLinearBP).label v = _ := bpLabel_resolve π hsv
    rw [hlv'] at hlv
    cases hlv
    have hpre_le : (π.toLinearBP).pre v ≤ π.resPre v.1 := by
      refine Submodule.span_le.mpr ?_
      rintro r ⟨u, z', o', hlu, huv⟩
      have htr_raw : ∀ {a b : BPVert π}, Relation.TransGen (HasEdge (bpLabel π)) a b →
          Relation.TransGen (HasEdge (rawBPLabel π)) a.1 b.1 := by
        intro a b hab
        induction hab with
        | single he => exact .single (hasEdge_bpLabel_imp π he)
        | tail _ he ih => exact ih.tail (hasEdge_bpLabel_imp π he)
      have htr := bpVert_transGen π (htr_raw huv)
      cases hsu : π.step u.1 with
      | axiom_ idx =>
        rw [show (π.toLinearBP).label u = .sink idx from bpLabel_axiom π hsu] at hlu
        cases hlu
      | weaken w => exact absurd hsu (bpVert_not_weaken π u w)
      | resolve a₀ a₁ r' D₀ D₁ =>
        have hlu' : (π.toLinearBP).label u = _ := bpLabel_resolve π hsu
        rw [hlu'] at hlu
        cases hlu
        exact Submodule.subset_span ⟨u.1, a₀, a₁, D₀, D₁, hsu, htr⟩
    exact hreg v.1 u₀ u₁ q C₀ C₁ hsv (hpre_le hmem)

end ResLinRefutation

end ResLinDefs

/-! ### Theorem 19 Part 2 (`mixedness.tex:627`): Weakly read-once BP → regular `Res[⊕]` -/

section BPToResLin

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Finite E]
  {m : ℕ} {F : Fin m → LinearClause E}

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Project a linear clause `C` with `C.rowSpace ≤ U ⊔ span {q}` into `U` by substituting
`q = b₀`: literals `(ℓ, a)` with `ℓ ∈ U` remain unchanged, while those with `ℓ ∉ U` become
`(ℓ + q, a + b₀)` (since `ℓ + q ∈ U` in characteristic 2). -/
private noncomputable def projectClause (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (q : Module.Dual (ZMod 2) E) (b₀ : ZMod 2) (C : LinearClause E) : LinearClause E := by
  classical
  exact C.map fun lit ↦ if lit.1 ∈ U then lit else (lit.1 + q, lit.2 + b₀)

omit [Finite E] in
private theorem projectClause_rowSpace_le {U : Submodule (ZMod 2) (Module.Dual (ZMod 2) E)}
    {q : Module.Dual (ZMod 2) E} (b₀ : ZMod 2) {C : LinearClause E}
    (hrow : C.rowSpace ≤ U ⊔ Submodule.span (ZMod 2) {q}) :
    (projectClause U q b₀ C).rowSpace ≤ U := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro r ⟨a, ha⟩
  simp only [projectClause, List.mem_map] at ha
  rcases ha with ⟨⟨ℓ, c⟩, hmem, heq⟩
  split_ifs at heq with hU
  · injection heq with hr _; exact hr ▸ hU
  · injection heq with hr _; subst hr
    have hℓ_in : ℓ ∈ U ⊔ Submodule.span (ZMod 2) {q} :=
      hrow (Submodule.subset_span ⟨c, hmem⟩)
    rcases Submodule.mem_sup.mp hℓ_in with ⟨u, hu, w, hw, huw⟩
    rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
    rcases zmod2_eq_zero_or_one t with rfl | rfl
    · simp only [zero_smul, add_zero] at huw
      exact absurd (huw ▸ hu) hU
    · simp only [one_smul] at huw
      have hadd : ℓ + q = u := by
        rw [← huw, add_assoc]
        have hqq : q + q = 0 := by
          ext x; simp [CharTwo.add_self_eq_zero]
        rw [hqq, add_zero]
      rwa [hadd]

omit [Finite E] in
private theorem projectClause_semImplies (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (q : Module.Dual (ZMod 2) E) (b₀ : ZMod 2) (C : LinearClause E) :
    C.SemImplies ((q, b₀ + 1) :: projectClause U q b₀ C) := by
  classical
  rw [LinearClause.semImplies_iff_falsifies]
  intro x hx
  rw [LinearClause.falsifies_cons] at hx
  rcases hx with ⟨hqne, hDf⟩
  have hqb : q x = b₀ := by
    have h11 : (1 + 1 : ZMod 2) = 0 := rfl
    rcases zmod2_eq_zero_or_one (q x) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one b₀ with rfl | rfl <;> simp_all
  intro ⟨ℓ, a⟩ hmem
  have hlit := hDf _ (List.mem_map_of_mem hmem)
  dsimp only at hlit
  split_ifs at hlit with hU
  · exact hlit
  · intro hℓa
    apply hlit
    simp [hℓa, hqb]

omit [Finite E] in
private theorem projectClause_falsifies (U : Submodule (ZMod 2) (Module.Dual (ZMod 2) E))
    (q : Module.Dual (ZMod 2) E) (b₀ : ZMod 2) {C : LinearClause E} {x : E}
    (hqx : q x = b₀) (hCf : C.Falsifies x) :
    (projectClause U q b₀ C).Falsifies x := by
  classical
  intro lit hlit
  simp only [projectClause, List.mem_map] at hlit
  rcases hlit with ⟨⟨ℓ, a⟩, hmem, rfl⟩
  have hne := hCf (ℓ, a) hmem
  dsimp only at hne ⊢
  split_ifs with hU
  · exact hne
  · intro heq
    apply hne
    simp only [LinearMap.add_apply, hqx] at heq
    exact add_right_cancel heq

/-- At a sink of a full weakly read-once BP solving `F`, every literal of the output clause has
its linear form inside `Q.pre v`. -/
private theorem sink_rowSpace_le_pre {W : Type*} [Finite W] {Q : LinearBP E (Fin m) W}
    (hw : Q.IsWeaklyReadOnce) (hfull : Q.IsFull) (hsolves : Q.SolvesSearch F)
    {v : W} {idx : Fin m} (hsink : Q.label v = .sink idx) :
    (F idx).rowSpace ≤ Q.pre v := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  obtain ⟨p⟩ := Q.nonempty_path_from_source v
  obtain ⟨b, hb_fol⟩ := hw.exists_follows p
  refine Submodule.span_le.mpr ?_
  rintro ℓ ⟨a, hmem⟩
  rw [← hfull v p, ← p.supportSpace_dualAnnihilator, SetLike.mem_coe, Submodule.mem_dualAnnihilator]
  intro h hh
  by_contra hℓh
  have hℓh1 : ℓ h = 1 := (zmod2_eq_zero_or_one (ℓ h)).resolve_left hℓh
  have hb_eval : Q.eval b = idx := by
    rw [p.eval_eq_evalFrom_of_follows hb_fol, LinearBP.evalFrom_sink Q hsink]
  have hbh_fol : p.Follows (b + h) := by
    rw [← LinearBP.Path.mem_affineSet, p.mem_affineSet_iff_add_mem_supportSpace hb_fol]
    have hsum : b + h + b = h := by
      calc
        b + h + b = h + (b + b) := by abel
        _ = h := by
          have hbb : b + b = 0 := by
            rw [← two_smul (ZMod 2) b, show (2 : ZMod 2) = 0 from rfl, zero_smul]
          rw [hbb, add_zero]
    rwa [hsum]
  have hbh_eval : Q.eval (b + h) = idx := by
    rw [p.eval_eq_evalFrom_of_follows hbh_fol, LinearBP.evalFrom_sink Q hsink]
  have hf1 : ℓ b ≠ a := (hb_eval ▸ hsolves b) (ℓ, a) hmem
  have hf2 : ℓ (b + h) ≠ a := (hbh_eval ▸ hsolves (b + h)) (ℓ, a) hmem
  rw [map_add, hℓh1] at hf2
  have h11 : (1 + 1 : ZMod 2) = 0 := rfl
  rcases zmod2_eq_zero_or_one (ℓ b) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp_all

/-- Bottom-up derived clause at each vertex `v` of a full weakly read-once BP `Q`. -/
private noncomputable def fullNodeClause {W : Type*} [Finite W] (F : Fin m → LinearClause E)
    (Q : LinearBP E (Fin m) W) (v : W) : LinearClause E :=
  (Q.wf_revEdge).fix (fun u rec ↦
    match h : Q.label u with
    | .sink idx => F idx
    | .query q z o =>
      let cz := rec z ⟨q, z, o, h, Or.inl rfl⟩
      let co := rec o ⟨q, z, o, h, Or.inr rfl⟩
      projectClause (Q.pre u) q 1 co ++ projectClause (Q.pre u) q 0 cz) v

omit [Finite E] in
private theorem fullNodeClause_sink {W : Type*} [Finite W] (F : Fin m → LinearClause E)
    (Q : LinearBP E (Fin m) W) {v : W} {idx : Fin m} (hv : Q.label v = .sink idx) :
    fullNodeClause F Q v = F idx := by
  rw [fullNodeClause, WellFounded.fix_eq]
  split <;> rename_i h <;> rw [hv] at h <;> cases h; rfl

omit [Finite E] in
private theorem fullNodeClause_query {W : Type*} [Finite W] (F : Fin m → LinearClause E)
    (Q : LinearBP E (Fin m) W) {v z o : W} {q : Module.Dual (ZMod 2) E}
    (hv : Q.label v = .query q z o) :
    fullNodeClause F Q v =
      projectClause (Q.pre v) q 1 (fullNodeClause F Q o) ++
      projectClause (Q.pre v) q 0 (fullNodeClause F Q z) := by
  rw [fullNodeClause, WellFounded.fix_eq]
  split <;> rename_i h <;> rw [hv] at h <;> cases h; rfl

private theorem fullNodeClause_inv {W : Type*} [Finite W] {Q : LinearBP E (Fin m) W}
    (hw : Q.IsWeaklyReadOnce) (hfull : Q.IsFull) (hsolves : Q.SolvesSearch F) (v : W) :
    (fullNodeClause F Q v).rowSpace ≤ Q.pre v ∧
      ∀ (p : Q.Path Q.source v) (x : E), p.Follows x → (fullNodeClause F Q v).Falsifies x := by
  have : Module.Finite (ZMod 2) E := Module.Finite.of_finite
  induction v using Q.wf_revEdge.induction with
  | h u ih =>
    cases hlu : Q.label u with
    | sink idx =>
      rw [fullNodeClause_sink F Q hlu]
      refine ⟨sink_rowSpace_le_pre hw hfull hsolves hlu, fun p x hfol ↦ ?_⟩
      have heval : Q.eval x = idx := by
        rw [p.eval_eq_evalFrom_of_follows hfol, LinearBP.evalFrom_sink Q hlu]
      exact heval ▸ hsolves x
    | query q z o =>
      rw [fullNodeClause_query F Q hlu]
      obtain ⟨hz_row, hz_fals⟩ := ih z ⟨q, z, o, hlu, Or.inl rfl⟩
      obtain ⟨ho_row, ho_fals⟩ := ih o ⟨q, z, o, hlu, Or.inr rfl⟩
      have hpre_z : Q.pre z = Q.pre u ⊔ Submodule.span (ZMod 2) {q} :=
        hfull.pre_child_eq hlu (Or.inl rfl)
      have hpre_o : Q.pre o = Q.pre u ⊔ Submodule.span (ZMod 2) {q} :=
        hfull.pre_child_eq hlu (Or.inr rfl)
      have hDz_row : (projectClause (Q.pre u) q 0 (fullNodeClause F Q z)).rowSpace ≤ Q.pre u :=
        projectClause_rowSpace_le 0 (hpre_z ▸ hz_row)
      have hDo_row : (projectClause (Q.pre u) q 1 (fullNodeClause F Q o)).rowSpace ≤ Q.pre u :=
        projectClause_rowSpace_le 1 (hpre_o ▸ ho_row)
      refine ⟨?_, fun p x hfol ↦ ?_⟩
      · rw [LinearClause.rowSpace_append]
        exact sup_le hDo_row hDz_row
      · -- There exists `h ∈ p.supportSpace` with `q h = 1` since `q ∉ Q.pre u = p.querySpace`
        have hq_not : q ∉ p.supportSpace.dualAnnihilator := by
          rw [p.supportSpace_dualAnnihilator, hfull u p]
          exact hw u q z o hlu
        have hex_h : ∃ h ∈ p.supportSpace, q h = 1 := by
          by_contra hnone; push Not at hnone
          apply hq_not
          rw [Submodule.mem_dualAnnihilator]
          intro h hh
          exact (zmod2_eq_zero_or_one (q h)).resolve_right (hnone h hh)
        obtain ⟨h, hh_supp, hqh⟩ := hex_h
        have hxh_fol : p.Follows (x + h) := by
          rw [← LinearBP.Path.mem_affineSet, p.mem_affineSet_iff_add_mem_supportSpace hfol]
          have hsum : x + h + x = h := by
            calc
              x + h + x = h + (x + x) := by abel
              _ = h := by
                have hxx : x + x = 0 := by
                  rw [← two_smul (ZMod 2) x, show (2 : ZMod 2) = 0 from rfl, zero_smul]
                rw [hxx, add_zero]
          rwa [hsum]
        have hagree : ∀ (D : LinearClause E), D.rowSpace ≤ Q.pre u →
            D.Falsifies (x + h) → D.Falsifies x := by
          intro D hD hDf lit hlit
          have hℓ_in : lit.1 ∈ p.querySpace :=
            (hfull u p).symm ▸ hD (Submodule.subset_span ⟨lit.2, hlit⟩)
          have hℓh : lit.1 h = 0 := by
            rw [p.supportSpace_eq_dualCoannihilator, Submodule.mem_dualCoannihilator] at hh_supp
            exact hh_supp lit.1 hℓ_in
          have hne := hDf lit hlit
          simpa [map_add, hℓh] using hne
        rw [LinearClause.falsifies_append]
        constructor
        · -- `D_o` falsifies `x`
          by_cases hqx : q x = 1
          · have ho_f : (fullNodeClause F Q o).Falsifies x :=
              ho_fals (p.append (.cons hlu 1 (by simp) (.nil o))) x (by simp [hfol, hqx])
            exact projectClause_falsifies (Q.pre u) q 1 hqx ho_f
          · have hqx0 : q x = 0 := (zmod2_eq_zero_or_one (q x)).resolve_right hqx
            have hqxh : q (x + h) = 1 := by simp [map_add, hqx0, hqh]
            have ho_f : (fullNodeClause F Q o).Falsifies (x + h) :=
              ho_fals (p.append (.cons hlu 1 (by simp) (.nil o))) (x + h)
                (by simp [hxh_fol, hqxh])
            exact hagree _ hDo_row (projectClause_falsifies (Q.pre u) q 1 hqxh ho_f)
        · -- `D_z` falsifies `x`
          by_cases hqx : q x = 0
          · have hz_f : (fullNodeClause F Q z).Falsifies x :=
              hz_fals (p.append (.cons hlu 0 (by simp) (.nil z))) x (by simp [hfol, hqx])
            exact projectClause_falsifies (Q.pre u) q 0 hqx hz_f
          · have hqx1 : q x = 1 := (zmod2_eq_zero_or_one (q x)).resolve_left hqx
            have hqxh : q (x + h) = 0 := by simp [map_add, hqx1, hqh, CharTwo.add_self_eq_zero]
            have hz_f : (fullNodeClause F Q z).Falsifies (x + h) :=
              hz_fals (p.append (.cons hlu 0 (by simp) (.nil z))) (x + h)
                (by simp [hxh_fol, hqxh])
            exact hagree _ hDz_row (projectClause_falsifies (Q.pre u) q 0 hqxh hz_f)

/-- Vertex set of the regular `Res[⊕]` refutation built from a full weakly read-once BP `Q`. -/
abbrev FullRefVert (W : Type*) := Option (W × Fin 3)

private noncomputable def fullRefClause {W : Type*} [Finite W] (F : Fin m → LinearClause E)
    (Q : LinearBP E (Fin m) W) : FullRefVert W → LinearClause E
  | none => []
  | some (v, ⟨0, _⟩) => fullNodeClause F Q v
  | some (v, ⟨1, _⟩) =>
    match Q.label v with
    | .sink idx => F idx
    | .query q _ o => (q, 0) :: projectClause (Q.pre v) q 1 (fullNodeClause F Q o)
  | some (v, ⟨2, _⟩) =>
    match Q.label v with
    | .sink idx => F idx
    | .query q z _ => (q, 1) :: projectClause (Q.pre v) q 0 (fullNodeClause F Q z)

private noncomputable def fullRefStep {W : Type*} [Finite W] (F : Fin m → LinearClause E)
    (Q : LinearBP E (Fin m) W) : FullRefVert W → ResLinStep E m (FullRefVert W)
  | none => .weaken (some (Q.source, 0))
  | some (v, ⟨0, _⟩) =>
    match Q.label v with
    | .sink idx => .axiom_ idx
    | .query q z o =>
      .resolve (some (v, 1)) (some (v, 2)) q
        (projectClause (Q.pre v) q 1 (fullNodeClause F Q o))
        (projectClause (Q.pre v) q 0 (fullNodeClause F Q z))
  | some (v, ⟨1, _⟩) =>
    match Q.label v with
    | .sink idx => .axiom_ idx
    | .query _ _ o => .weaken (some (o, 0))
  | some (v, ⟨2, _⟩) =>
    match Q.label v with
    | .sink idx => .axiom_ idx
    | .query _ z _ => .weaken (some (z, 0))

private def FullRefLt {W : Type*} (Q : LinearBP E (Fin m) W) :
    FullRefVert W → FullRefVert W → Prop
  | none, none => False
  | none, some _ => True
  | some _, none => False
  | some (u, i), some (v, j) =>
    Relation.TransGen (HasEdge Q.label) u v ∨ (u = v ∧ i.1 < j.1)

omit [Finite E] in
private theorem fullRefLt_irrefl {W : Type*} (Q : LinearBP E (Fin m) W) (x : FullRefVert W) :
    ¬ FullRefLt Q x x := by
  rcases x with _ | ⟨u, i⟩
  · exact id
  · rintro (h | ⟨_, hlt⟩)
    · exact Q.acyclic u h
    · exact Nat.lt_irrefl _ hlt

omit [Finite E] in
private theorem fullRefLt_trans {W : Type*} (Q : LinearBP E (Fin m) W)
    {x y z : FullRefVert W} (hxy : FullRefLt Q x y) (hyz : FullRefLt Q y z) :
    FullRefLt Q x z := by
  rcases x with _ | ⟨u, i⟩ <;> rcases y with _ | ⟨v, j⟩ <;> rcases z with _ | ⟨w, k⟩
  · exact hxy
  · exact False.elim hxy
  · exact hyz
  · trivial
  · exact hxy
  · exact False.elim hxy
  · exact hyz
  · rcases hxy with h1 | ⟨rfl, hi⟩ <;> rcases hyz with h2 | ⟨rfl, hj⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, hi.trans hj⟩

omit [Finite E] in
private theorem fullRefLt_of_hasEdge {W : Type*} [Finite W] (Q : LinearBP E (Fin m) W)
    {x y : FullRefVert W} (h : ResLinHasEdge (fullRefStep F Q) x y) : FullRefLt Q x y := by
  rcases x with _ | ⟨u, i⟩
  · rcases h with hw | ⟨_, _, _, _, _, hr, _⟩
    · simp only [fullRefStep, ResLinStep.weaken.injEq] at hw; subst hw; trivial
    · simp [fullRefStep] at hr
  · fin_cases i
    · rcases h with hw | ⟨u₀, u₁, q, C₀, C₁, hr, hmem⟩
      · simp only [fullRefStep] at hw; cases hlu : Q.label u <;> simp [hlu] at hw
      · simp only [fullRefStep] at hr
        cases hlu : Q.label u with
        | sink idx => simp [hlu] at hr
        | query q' z o =>
          simp only [hlu, ResLinStep.resolve.injEq] at hr
          rcases hr with ⟨rfl, rfl, -, -, -⟩
          rcases hmem with rfl | rfl <;> exact Or.inr ⟨rfl, by decide⟩
    · rcases h with hw | ⟨_, _, _, _, _, hr, _⟩
      · simp only [fullRefStep] at hw
        cases hlu : Q.label u with
        | sink idx => simp [hlu] at hw
        | query q' z o =>
          simp only [hlu, ResLinStep.weaken.injEq] at hw; subst hw
          exact Or.inl (.single ⟨q', z, o, hlu, Or.inr rfl⟩)
      · simp only [fullRefStep] at hr; cases hlu : Q.label u <;> simp [hlu] at hr
    · rcases h with hw | ⟨_, _, _, _, _, hr, _⟩
      · simp only [fullRefStep] at hw
        cases hlu : Q.label u with
        | sink idx => simp [hlu] at hw
        | query q' z o =>
          simp only [hlu, ResLinStep.weaken.injEq] at hw; subst hw
          exact Or.inl (.single ⟨q', z, o, hlu, Or.inl rfl⟩)
      · simp only [fullRefStep] at hr; cases hlu : Q.label u <;> simp [hlu] at hr

omit [Finite E] in
private theorem fullRefLt_of_transGen {W : Type*} [Finite W] (Q : LinearBP E (Fin m) W)
    {x y : FullRefVert W} (h : Relation.TransGen (ResLinHasEdge (fullRefStep F Q)) x y) :
    FullRefLt Q x y := by
  induction h with
  | single he => exact fullRefLt_of_hasEdge Q he
  | tail _ he ih => exact fullRefLt_trans Q ih (fullRefLt_of_hasEdge Q he)

/-- Construct a regular `Res[⊕]` refutation from a full weakly read-once linear BP `Q` solving
the search problem for `F`. -/
noncomputable def fullBPToResLin {W : Type*} [Finite W] (Q : LinearBP E (Fin m) W)
    (hw : Q.IsWeaklyReadOnce) (hfull : Q.IsFull) (hsolves : Q.SolvesSearch F) :
    ResLinRefutation E F (FullRefVert W) where
  root := none
  clause := fullRefClause F Q
  step := fullRefStep F Q
  root_empty := rfl
  acyclic x hx := fullRefLt_irrefl Q x (fullRefLt_of_transGen Q hx)
  valid x := by
    rcases x with _ | ⟨v, i⟩
    · simp only [fullRefStep, fullRefClause]
      rw [LinearClause.semImplies_iff_falsifies]
      intro a _
      exact (fullNodeClause_inv hw hfull hsolves Q.source).2 (.nil Q.source) a (by simp)
    · fin_cases i
      · simp only [fullRefStep, fullRefClause]
        cases hlv : Q.label v with
        | sink idx =>
          rw [fullNodeClause_sink F Q hlv]
          exact fun _ ↦ Iff.rfl
        | query q z o =>
          refine ⟨fun lit ↦ ?_, fun lit ↦ ?_, fun lit ↦ ?_⟩
          · simp [hlv, List.mem_cons]
          · simp [hlv, List.mem_cons]
          · rw [fullNodeClause_query F Q hlv, List.mem_append]
      · simp only [fullRefStep, fullRefClause]
        cases hlv : Q.label v with
        | sink idx => exact fun _ ↦ Iff.rfl
        | query q z o =>
          have h11 : (1 + 1 : ZMod 2) = 0 := rfl
          simpa only [h11] using
            projectClause_semImplies (Q.pre v) q 1 (fullNodeClause F Q o)
      · simp only [fullRefStep, fullRefClause]
        cases hlv : Q.label v with
        | sink idx => exact fun _ ↦ Iff.rfl
        | query q z o =>
          have h01 : (0 + 1 : ZMod 2) = 1 := rfl
          simpa only [h01] using
            projectClause_semImplies (Q.pre v) q 0 (fullNodeClause F Q z)

private theorem fullBPToResLin_isRegular {W : Type*} [Finite W] (Q : LinearBP E (Fin m) W)
    (hw : Q.IsWeaklyReadOnce) (hfull : Q.IsFull) (hsolves : Q.SolvesSearch F) :
    (fullBPToResLin Q hw hfull hsolves).IsRegular := by
  intro x u₀ u₁ q C₀ C₁ hx hmem
  rcases x with _ | ⟨v, i⟩
  · simp [fullBPToResLin, fullRefStep] at hx
  · fin_cases i
    · simp only [fullBPToResLin, fullRefStep] at hx
      cases hlv : Q.label v with
      | sink idx => simp [hlv] at hx
      | query q' z o =>
        simp only [hlv, ResLinStep.resolve.injEq] at hx
        rcases hx with ⟨-, -, rfl, -, -⟩
        have hpre_le : (fullBPToResLin Q hw hfull hsolves).resPre (some (v, 0)) ≤ Q.pre v := by
          refine Submodule.span_le.mpr ?_
          rintro r ⟨y, a₀, a₁, D₀, D₁, hy, hyv⟩
          rcases y with _ | ⟨u, j⟩
          · simp [fullBPToResLin, fullRefStep] at hy
          · fin_cases j
            · simp only [fullBPToResLin, fullRefStep] at hy
              cases hlu : Q.label u with
              | sink idx => simp [hlu] at hy
              | query r' zu ou =>
                simp only [hlu, ResLinStep.resolve.injEq] at hy
                rcases hy with ⟨-, -, rfl, -, -⟩
                have hlt := fullRefLt_of_transGen Q hyv
                rcases hlt with huv | ⟨_, h00⟩
                · exact Submodule.subset_span ⟨u, zu, ou, hlu, huv⟩
                · exact absurd h00 (Nat.lt_irrefl _)
            · simp only [fullBPToResLin, fullRefStep] at hy
              cases hlu : Q.label u <;> simp [hlu] at hy
            · simp only [fullBPToResLin, fullRefStep] at hy
              cases hlu : Q.label u <;> simp [hlu] at hy
        exact hw v q' z o hlv (hpre_le hmem)
    · simp only [fullBPToResLin, fullRefStep] at hx
      cases hlv : Q.label v <;> simp [hlv] at hx
    · simp only [fullBPToResLin, fullRefStep] at hx
      cases hlv : Q.label v <;> simp [hlv] at hx

/-- Theorem 19 Part 2 (`mixedness.tex:627`): every weakly read-once linear BP `P` solving the search
problem for `F` can be translated into a regular `Res[⊕]` refutation of `F`. -/
noncomputable def LinearBP.toRegularResLin {V : Type*} [Finite V]
    (P : LinearBP E (Fin m) V) (hP : P.IsWeaklyReadOnce) (hsolves : P.SolvesSearch F) :
    ResLinRefutation E F (FullRefVert (LinearBP.FullVert P hP)) :=
  fullBPToResLin (P.toFull hP) (LinearBP.toFull_isWeaklyReadOnce P hP)
    (LinearBP.toFull_isFull P hP) (fun x ↦ by rw [LinearBP.toFull_eval]; exact hsolves x)

/-- The `Res[⊕]` refutation `P.toRegularResLin hP hsolves` is regular. -/
theorem LinearBP.toRegularResLin_isRegular {V : Type*} [Finite V]
    (P : LinearBP E (Fin m) V) (hP : P.IsWeaklyReadOnce) (hsolves : P.SolvesSearch F) :
    (P.toRegularResLin hP hsolves).IsRegular :=
  fullBPToResLin_isRegular (P.toFull hP) (LinearBP.toFull_isWeaklyReadOnce P hP)
    (LinearBP.toFull_isFull P hP) (fun x ↦ by rw [LinearBP.toFull_eval]; exact hsolves x)

/-- Unconditional size bound for Theorem 19 Part 2 (`mixedness.tex:627`):
`≤ 3 * (s + 2 * n * s) + 1`. -/
theorem LinearBP.toRegularResLin_card_le {V : Type*} [Fintype V]
    (P : LinearBP E (Fin m) V) (hP : P.IsWeaklyReadOnce) :
    Fintype.card (FullRefVert (LinearBP.FullVert P hP)) ≤
      3 * (Fintype.card V + 2 * Module.finrank (ZMod 2) E * Fintype.card V) + 1 := by
  have h1 : Fintype.card (FullRefVert (LinearBP.FullVert P hP)) =
      3 * Fintype.card (LinearBP.FullVert P hP) + 1 := by
    rw [show Fintype.card (FullRefVert (LinearBP.FullVert P hP)) =
      Fintype.card (LinearBP.FullVert P hP × Fin 3) + 1 from Fintype.card_option]
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have h2 := LinearBP.toFull_card_le P hP
  omega

/-- `O(n * s)` size bound for Theorem 19 Part 2 (`mixedness.tex:627`) whenever `1 ≤ n`: at most
`10 * n * s` vertices (and `≤ 10 * n * s` for `E = Fin n → ZMod 2`). -/
theorem LinearBP.toRegularResLin_card_le_ten_mul {V : Type*} [Fintype V]
    (P : LinearBP E (Fin m) V) (hP : P.IsWeaklyReadOnce)
    (hn : 1 ≤ Module.finrank (ZMod 2) E) :
    Fintype.card (FullRefVert (LinearBP.FullVert P hP)) ≤
      10 * Module.finrank (ZMod 2) E * Fintype.card V := by
  have h1 : Fintype.card (FullRefVert (LinearBP.FullVert P hP)) =
      3 * Fintype.card (LinearBP.FullVert P hP) + 1 := by
    rw [show Fintype.card (FullRefVert (LinearBP.FullVert P hP)) =
      Fintype.card (LinearBP.FullVert P hP × Fin 3) + 1 from Fintype.card_option]
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have h2 := LinearBP.toFull_card_le_three_mul P hP hn
  have hs : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨P.source⟩
  have hns : 1 ≤ Module.finrank (ZMod 2) E * Fintype.card V := Nat.mul_pos (by omega) hs
  have h3 : 3 * (3 * Module.finrank (ZMod 2) E * Fintype.card V) + 1 ≤
      10 * Module.finrank (ZMod 2) E * Fintype.card V := by
    calc
      3 * (3 * Module.finrank (ZMod 2) E * Fintype.card V) + 1
          = 9 * (Module.finrank (ZMod 2) E * Fintype.card V) + 1 := by ring
      _ ≤ 9 * (Module.finrank (ZMod 2) E * Fintype.card V) +
            Module.finrank (ZMod 2) E * Fintype.card V := Nat.add_le_add_left hns _
      _ = 10 * Module.finrank (ZMod 2) E * Fintype.card V := by ring
  omega

end BPToResLin

/-! ### Non-vacuity witness for Theorem 19 (`mixedness.tex:623-665`) -/

section ResLinNonvacuity

/-- Joint non-vacuity witness for Theorem 19 (`mixedness.tex:623-665`): on the 1-variable
unsatisfiable standard CNF `(x₀ = 0) ∧ (x₀ = 1)`, a 3-node weakly read-once linear BP solves the
search problem, yields a regular `Res[⊕]` refutation via Part 2, and translates back to a weakly
read-once linear BP via Part 1. -/
theorem resLin_correspondence_nonvacuous :
    ∃ (F : Fin 2 → LinearClause (Fin 1 → ZMod 2))
      (P : LinearBP (Fin 1 → ZMod 2) (Fin 2) (Fin 3)),
      IsStandardCNF F ∧
      Unsatisfiable F ∧
      P.IsWeaklyReadOnce ∧
      P.SolvesSearch F := by
  let q₀ : Module.Dual (ZMod 2) (Fin 1 → ZMod 2) := LinearMap.proj 0
  let F : Fin 2 → LinearClause (Fin 1 → ZMod 2) := fun i ↦
    match i with
    | 0 => [(q₀, 0)]
    | 1 => [(q₀, 1)]
  let lbl : Fin 3 → NodeKind (Fin 1 → ZMod 2) (Fin 3) (Fin 2) := fun v ↦
    match v with
    | 0 => .query q₀ 1 2
    | 1 => .sink 1
    | 2 => .sink 0
  have hlt : ∀ {u v : Fin 3}, HasEdge lbl u v → u.1 < v.1 := by
    rintro u v ⟨q, z, o, hl, hmem⟩
    fin_cases u <;> simp only [lbl] at hl <;> cases hl
    rcases hmem with rfl | rfl <;> decide
  have htr_lt : ∀ {u v : Fin 3}, Relation.TransGen (HasEdge lbl) u v → u.1 < v.1 := fun h ↦ by
    induction h with
    | single he => exact hlt he
    | tail _ he ih => exact ih.trans (hlt he)
  let P : LinearBP (Fin 1 → ZMod 2) (Fin 2) (Fin 3) :=
    { source := 0
      label := lbl
      acyclic := fun v hv ↦ Nat.lt_irrefl _ (htr_lt hv)
      reachable := fun v ↦ by
        fin_cases v
        · exact .refl
        · exact .single ⟨q₀, 1, 2, rfl, Or.inl rfl⟩
        · exact .single ⟨q₀, 1, 2, rfl, Or.inr rfl⟩ }
  have hstd : IsStandardCNF F := by
    intro i lit hlit
    fin_cases i <;> simp only [F, List.mem_singleton] at hlit <;> subst hlit <;> exact ⟨0, rfl⟩
  have hsolves : P.SolvesSearch F := by
    intro x
    have hl0 : P.label 0 = .query q₀ 1 2 := rfl
    have hl1 : P.label 1 = .sink 1 := rfl
    have hl2 : P.label 2 = .sink 0 := rfl
    rw [LinearBP.eval_def, show P.source = 0 from rfl, LinearBP.evalFrom_query P hl0]
    split_ifs with hq
    · rw [LinearBP.evalFrom_sink P hl1]
      intro lit hlit
      simp only [F, List.mem_singleton] at hlit; subst hlit
      rw [hq]; exact zero_ne_one
    · rw [LinearBP.evalFrom_sink P hl2]
      intro lit hlit
      simp only [F, List.mem_singleton] at hlit; subst hlit
      exact hq
  have hw : P.IsWeaklyReadOnce := by
    intro v q z o hlv hmem
    fin_cases v <;> simp only [P, lbl] at hlv <;> cases hlv
    have hpre0 : P.pre 0 = ⊥ := by
      rw [eq_bot_iff]; exact Submodule.span_le.mpr fun _ ⟨u, _, _, _, hu0⟩ ↦ by
        have := htr_lt hu0; omega
    change q₀ ∈ P.pre 0 at hmem
    rw [hpre0, Submodule.mem_bot] at hmem
    have h1 := LinearMap.congr_fun hmem (Pi.single 0 1)
    simp [q₀] at h1
  exact ⟨F, P, hstd, hsolves.unsatisfiable, hw, hsolves⟩

/-- DAG-reuse witness for `ResLinRefutation`: a single multi-literal clause `[(x₀, 0), (x₁, 0)]`
at vertex `5` is reused directly by two resolution steps resolving on `x₀` and `x₁` respectively,
without inserting any `.weaken` reordering vertex. -/
theorem resLin_dag_reuse_nonvacuous :
    ∃ (F : Fin 5 → LinearClause (Fin 3 → ZMod 2))
      (π : ResLinRefutation (Fin 3 → ZMod 2) F (Fin 10)),
      IsStandardCNF F ∧
      (∀ v, match π.step v with | .weaken _ => False | _ => True) ∧
      (π.toLinearBP).SolvesSearch F := by
  let q₀ : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.proj 0
  let q₁ : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.proj 1
  let q₂ : Module.Dual (ZMod 2) (Fin 3 → ZMod 2) := LinearMap.proj 2
  let F : Fin 5 → LinearClause (Fin 3 → ZMod 2)
    | 0 => [(q₀, 0), (q₁, 0)]
    | 1 => [(q₀, 1), (q₂, 0)]
    | 2 => [(q₁, 1)]
    | 3 => [(q₂, 1), (q₁, 1)]
    | 4 => [(q₀, 1)]
  let cls : Fin 10 → LinearClause (Fin 3 → ZMod 2)
    | 0 => []
    | 1 => [(q₂, 0)]
    | 2 => [(q₁, 0), (q₂, 0)]
    | 3 => [(q₂, 1)]
    | 4 => [(q₀, 0), (q₂, 1)]
    | 5 => F 0
    | 6 => F 1
    | 7 => F 2
    | 8 => F 3
    | 9 => F 4
  let stp : Fin 10 → ResLinStep (Fin 3 → ZMod 2) 5 (Fin 10)
    | 0 => .resolve 1 3 q₂ [] []
    | 1 => .resolve 2 7 q₁ [(q₂, 0)] []
    | 2 => .resolve 5 6 q₀ [(q₁, 0)] [(q₂, 0)]
    | 3 => .resolve 4 9 q₀ [(q₂, 1)] []
    | 4 => .resolve 5 8 q₁ [(q₀, 0)] [(q₂, 1)]
    | 5 => .axiom_ 0
    | 6 => .axiom_ 1
    | 7 => .axiom_ 2
    | 8 => .axiom_ 3
    | 9 => .axiom_ 4
  have hlt : ∀ {u v : Fin 10}, ResLinHasEdge stp u v → u.1 < v.1 := by
    rintro u v (hw | ⟨u₀, u₁, q, C₀, C₁, hr, hmem⟩)
    · fin_cases u <;> simp [stp] at hw
    · fin_cases u <;> simp only [stp] at hr <;> cases hr
      all_goals rcases hmem with rfl | rfl <;> decide
  have htr : ∀ {u v : Fin 10}, Relation.TransGen (ResLinHasEdge stp) u v → u.1 < v.1 := fun h ↦ by
    induction h with
    | single he => exact hlt he
    | tail _ he ih => exact ih.trans (hlt he)
  let π : ResLinRefutation (Fin 3 → ZMod 2) F (Fin 10) :=
    { root := 0
      clause := cls
      step := stp
      root_empty := rfl
      acyclic := fun v hv ↦ Nat.lt_irrefl _ (htr hv)
      valid := fun v ↦ by
        fin_cases v
        · refine ⟨fun lit ↦ ?_, fun lit ↦ ?_, fun lit ↦ ?_⟩ <;> simp [cls]
        · refine ⟨fun lit ↦ ?_, fun lit ↦ ?_, fun lit ↦ ?_⟩ <;>
            simp [cls, F, or_comm]
        · refine ⟨fun lit ↦ ?_, fun lit ↦ ?_, fun lit ↦ ?_⟩ <;>
            simp [cls, F, or_comm]
        · refine ⟨fun lit ↦ ?_, fun lit ↦ ?_, fun lit ↦ ?_⟩ <;>
            simp [cls, F, or_comm]
        · refine ⟨fun lit ↦ ?_, fun lit ↦ ?_, fun lit ↦ ?_⟩
          · simp [cls, F, or_comm]
          · simp [cls, F, or_comm]
          · simp [cls, or_comm]
        · exact fun _ ↦ Iff.rfl
        · exact fun _ ↦ Iff.rfl
        · exact fun _ ↦ Iff.rfl
        · exact fun _ ↦ Iff.rfl
        · exact fun _ ↦ Iff.rfl }
  have hstd : IsStandardCNF F := by
    intro i lit hlit
    fin_cases i <;> simp only [F, List.mem_cons, List.not_mem_nil, or_false] at hlit
    · rcases hlit with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
    · rcases hlit with rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨2, rfl⟩]
    · subst hlit; exact ⟨1, rfl⟩
    · rcases hlit with rfl | rfl <;> [exact ⟨2, rfl⟩; exact ⟨1, rfl⟩]
    · subst hlit; exact ⟨0, rfl⟩
  have hnw : ∀ v, match π.step v with | .weaken _ => False | _ => True := by
    intro v; fin_cases v <;> trivial
  exact ⟨F, π, hstd, hnw, π.toLinearBP_solvesSearch⟩

end ResLinNonvacuity

attribute [nolint defsWithUnderscore]
  LinearLiteral LinearClause LinearClause.Satisfies LinearClause.Falsifies
  LinearClause.SemImplies LinearClause.rowSpace IsCNFClause IsStandardCNF Unsatisfiable
  LinearBP.SolvesSearch ResLinHasEdge ResLinRefutation.root ResLinRefutation.clause
  ResLinRefutation.step ResLinRefutation.resPre ResLinRefutation.IsRegular
  ResLinRefutation.skipWeaken ResLinRefutation.rawBPLabel ResLinRefutation.BPVert
  ResLinRefutation.toLinearBP FullRefVert fullBPToResLin LinearBP.toRegularResLin

end Papers.arxiv_2201_10997
