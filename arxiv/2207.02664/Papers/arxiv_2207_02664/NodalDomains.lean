module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lei Zhang, Yaoping Hou, "Nodal domain theorems of signed hypergraphs", arXiv:2207.02664 (v1),
https://arxiv.org/abs/2207.02664. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2207_02664.SignedHypergraph

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Strong and Weak Nodal Domains on Signed Hypergraphs

This module formalizes Section 3 of Zhang–Hou (`arXiv:2207.02664v1`): strong nodal paths (`SPath`,
Definition 3.1) and strong nodal cycles (`IsSCycle`), faithful zero-interior hypergraph paths
(`SimpleZeroPath`, Section 2 and Definition 3.2, with distinct vertices and distinct hyperedges),
weak nodal paths (`WPath`, Definition 3.2), the equivalence relations `strongRel` and `weakRel` on
`supportSet f` (Definition 3.3), strong and weak nodal domains (`strongDomainOf`, `strongDomains`,
`strongDomainCount`, `weakCoreOf`, `weakDomainOf`, `weakDomains`, `weakDomainCount`,
Definition 3.4), unconditional connectedness of `weakDomainGraph` when `Γ` is connected
(Proposition 3.7), `2`-uniform triple-intersection emptiness `D₁ ∩ D₂ ∩ D₃ = ∅` (Proposition 3.8)
and zero-neighborhood containment `B(x) ⊆ D ∪ D'` and `S₁(x) ⊆ D ∪ D'` (Corollary 3.9), together
with explicit connected rank-`3` and rank-`4` counterexamples on `Fin 4`.

## Main declarations

- `SignedHypergraph.supportSet`, `SignedHypergraph.SAdj`, `SignedHypergraph.SPath`,
  `SignedHypergraph.IsSCycle`, `SignedHypergraph.SimpleZeroPath`, `SignedHypergraph.WJump`,
  `SignedHypergraph.WPath`, `SignedHypergraph.strongRel`, `SignedHypergraph.weakRel`.
- `SignedHypergraph.strongDomainOf`, `SignedHypergraph.strongDomains`,
  `SignedHypergraph.strongDomainCount`, `SignedHypergraph.weakCoreOf`,
  `SignedHypergraph.weakDomainOf`, `SignedHypergraph.weakDomains`,
  `SignedHypergraph.weakDomainCount`.
- `SignedHypergraph.weakDomainAdj`, `SignedHypergraph.weakDomainGraph`,
  `SignedHypergraph.weakDomainGraph_reachable_of_vertReachable`,
  `SignedHypergraph.weakDomainGraph_connected`: Proposition 3.7 (unconditional).
- `SignedHypergraph.weakDomain_triple_inter_empty`,
  `SignedHypergraph.zeroNeighborBall_subset_union`, `SignedHypergraph.adjSet_subset_union`:
  Proposition 3.8 and Corollary 3.9 for `2`-uniform signed hypergraphs.
- `SignedHypergraph.rank3TripleCounterexample`,
  `SignedHypergraph.weakDomain_triple_inter_nonempty_rank3`,
  `SignedHypergraph.adjSet_not_subset_union_rank3`,
  `SignedHypergraph.rank4TripleCounterexample`,
  `SignedHypergraph.weakDomain_triple_inter_nonempty_rank4`: connected positive-degree
  counterexamples in ranks `3` and `4`.

## Source correspondence

- `111.tex` (`arXiv:2207.02664v1`):
  - Definitions 3.1–3.4 (`\label{3.1}`–`\label{3.4}`) & Section 5 `S`-cycles: `SAdj`, `SPath`,
    `IsSCycle`, `SimpleZeroPath`, `WJump`, `WPath`, `supportSet`, `strongRel`, `weakRel`,
    `strongDomainOf`, `strongDomains`, `strongDomainCount`, `weakCoreOf`, `weakDomainOf`,
    `weakDomains`, `weakDomainCount`.
  - Proposition 3.7: `weakDomainAdj`, `weakDomainGraph`,
    `weakDomainGraph_connected`.
  - Proposition 3.8 & Corollary 3.9: `zeroNeighborBall`,
    `weakDomain_triple_inter_empty`, `zeroNeighborBall_subset_union`, `adjSet_subset_union`,
    `weakDomain_triple_inter_nonempty_rank3`, `adjSet_not_subset_union_rank3`,
    `weakDomain_triple_inter_nonempty_rank4`.

## Formalization Notes

Under the hypergraph path definition of Section 2 (distinct vertices and distinct hyperedges) used
in Definition 3.2, Proposition 3.8 and Corollary 3.9 hold on `2`-uniform signed hypergraphs
(`weakDomain_triple_inter_empty`, `zeroNeighborBall_subset_union`, `adjSet_subset_union`), whereas
in rank `≥ 3` concatenating two zero-interior steps inside one hyperedge repeats that hyperedge and
both claims fail on connected signed hypergraphs of rank `3`
(`weakDomain_triple_inter_nonempty_rank3`, `adjSet_not_subset_union_rank3`) and rank `4`
(`weakDomain_triple_inter_nonempty_rank4`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2207_02664

open scoped BigOperators Finset

namespace SignedHypergraph

/-! ### 1. Support Set and Vertex Neighborhoods -/

section SupportAndNeighborhoods

variable {V : Type*}

/-- The support set `Ω = {v : V | f v ≠ 0}` of a function `f : V → ℝ` (Definition 3.3). -/
def supportSet (f : V → ℝ) : Set V := {v : V | f v ≠ 0}

lemma supportSet_def (f : V → ℝ) : supportSet f = {v : V | f v ≠ 0} := rfl

@[simp, grind =]
theorem mem_supportSet_iff {f : V → ℝ} {v : V} : v ∈ supportSet f ↔ f v ≠ 0 := Iff.rfl

/-- The zero-vertex neighborhood `B(x)` (Corollary 3.9): when `f x = 0`, all vertices `y` sharing
a hyperedge with `x`. -/
def zeroNeighborBall (Γ : SignedHypergraph V) (f : V → ℝ) (x : V) : Set V :=
  {y : V | f x = 0 ∧ ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e}

lemma zeroNeighborBall_def (Γ : SignedHypergraph V) (f : V → ℝ) (x : V) :
    Γ.zeroNeighborBall f x = {y : V | f x = 0 ∧ ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e} := rfl

@[simp, grind =]
theorem mem_zeroNeighborBall_iff {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} :
    y ∈ Γ.zeroNeighborBall f x ↔ f x = 0 ∧ ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e := Iff.rfl

/-- The neighborhood `S₁(x)` of vertices sharing a hyperedge with `x` (Corollary 3.9). -/
def adjSet (Γ : SignedHypergraph V) (x : V) : Set V :=
  {y : V | ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e}

lemma adjSet_def (Γ : SignedHypergraph V) (x : V) :
    Γ.adjSet x = {y : V | ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e} := rfl

@[simp, grind =]
theorem mem_adjSet_iff {Γ : SignedHypergraph V} {x y : V} :
    y ∈ Γ.adjSet x ↔ ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e := Iff.rfl

end SupportAndNeighborhoods

/-! ### 2. Strong/Weak Nodal Paths, `S`-Cycles, and Nodal Domains -/

section NodalDefs

variable {V : Type*} [DecidableEq V]

/-- Single-edge strong nodal adjacency `SAdj Γ f x y`: there exists `e ∈ Γ.edges` with
`x ∈ e`, `y ∈ e`, and `f x * Γ.edgeSign e * f y > 0` (Definition 3.1). -/
def SAdj (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) : Prop :=
  ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e ∧ 0 < f x * Γ.edgeSign e * f y

lemma sAdj_def (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) :
    Γ.SAdj f x y ↔ ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e ∧ 0 < f x * Γ.edgeSign e * f y := Iff.rfl

theorem SAdj.symm {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} : Γ.SAdj f x y → Γ.SAdj f y x :=
  fun ⟨e, he, hx, hy, hpos⟩ ↦ ⟨e, he, hy, hx, by linarith⟩

theorem SAdj.ne_zero_left {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V}
    (h : Γ.SAdj f x y) : f x ≠ 0 := by
  obtain ⟨_, _, _, _, hpos⟩ := h; exact fun hx0 ↦ by simp [hx0] at hpos

theorem SAdj.ne_zero_right {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V}
    (h : Γ.SAdj f x y) : f y ≠ 0 := h.symm.ne_zero_left

/-- A strong nodal domain path (`S`-path, Definition 3.1) from `x` to `y`: reflexive-transitive
closure of `Γ.SAdj f` on `supportSet f`. -/
def SPath (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) : Prop :=
  f x ≠ 0 ∧ f y ≠ 0 ∧ Relation.ReflTransGen (Γ.SAdj f) x y

lemma sPath_def (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) :
    Γ.SPath f x y ↔ f x ≠ 0 ∧ f y ≠ 0 ∧ Relation.ReflTransGen (Γ.SAdj f) x y := Iff.rfl

theorem SPath.refl {Γ : SignedHypergraph V} {f : V → ℝ} {x : V} (hx : f x ≠ 0) :
    Γ.SPath f x x := ⟨hx, hx, .refl⟩

theorem SPath.symm {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} (h : Γ.SPath f x y) :
    Γ.SPath f y x := by
  suffices ∀ {a b : V}, Relation.ReflTransGen (Γ.SAdj f) a b →
      Relation.ReflTransGen (Γ.SAdj f) b a from ⟨h.2.1, h.1, this h.2.2⟩
  intro a b hab; induction hab with
  | refl => exact .refl
  | tail _ ha ih => exact (Relation.ReflTransGen.single ha.symm).trans ih

theorem SPath.trans {Γ : SignedHypergraph V} {f : V → ℝ} {x y z : V} (hxy : Γ.SPath f x y)
    (hyz : Γ.SPath f y z) : Γ.SPath f x z := ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem SPath.of_sAdj {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} (h : Γ.SAdj f x y) :
    Γ.SPath f x y := ⟨h.ne_zero_left, h.ne_zero_right, .single h⟩

/-- A strong nodal domain cycle (`S`-cycle, Section 2 and Section 5): a hypergraph cycle of
length `q ≥ 1` with distinct vertices `verts : Fin q → V` and distinct hyperedges
`edges : Fin q → Finset V` in `Γ.edges` such that consecutive cyclic vertices belong to `edges i`
with positive signed product. -/
def IsSCycle (Γ : SignedHypergraph V) (f : V → ℝ) {q : ℕ} (verts : Fin q → V)
    (edges : Fin q → Finset V) : Prop :=
  ∃ hq : 1 ≤ q, Function.Injective verts ∧ Function.Injective edges ∧ ∀ i : Fin q,
    edges i ∈ Γ.edges ∧ verts i ∈ edges i ∧ verts ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩ ∈ edges i ∧
    0 < f (verts i) * Γ.edgeSign (edges i) * f (verts ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩)

lemma isSCycle_def (Γ : SignedHypergraph V) (f : V → ℝ) {q : ℕ} (verts : Fin q → V)
    (edges : Fin q → Finset V) :
    Γ.IsSCycle f verts edges ↔
      ∃ hq : 1 ≤ q, Function.Injective verts ∧ Function.Injective edges ∧ ∀ i : Fin q,
        edges i ∈ Γ.edges ∧ verts i ∈ edges i ∧
        verts ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩ ∈ edges i ∧
        0 < f (verts i) * Γ.edgeSign (edges i) *
          f (verts ⟨(i.1 + 1) % q, Nat.mod_lt _ hq⟩) := Iff.rfl

/-- Every pair of vertices on an `S`-cycle is connected by an `S`-path. -/
theorem IsSCycle.sPath {Γ : SignedHypergraph V} {f : V → ℝ} {q : ℕ} {verts : Fin q → V}
    {edges : Fin q → Finset V} (hc : Γ.IsSCycle f verts edges) (i j : Fin q) :
    Γ.SPath f (verts i) (verts j) := by
  obtain ⟨hq, _, _, hstep⟩ := hc
  have hzero : ∀ k : ℕ, (hk : k < q) → Γ.SPath f (verts ⟨0, hq⟩) (verts ⟨k, hk⟩) := by
    intro k; induction k with
    | zero =>
      intro _; obtain ⟨he, hv1, hv2, hpos⟩ := hstep ⟨0, hq⟩
      exact SPath.refl (SAdj.ne_zero_left ⟨edges ⟨0, hq⟩, he, hv1, hv2, hpos⟩)
    | succ m ih =>
      intro hm; have hm' : m < q := Nat.lt_of_succ_lt hm
      obtain ⟨he, hv1, hv2, hpos⟩ := hstep ⟨m, hm'⟩
      have hmod : (⟨(m + 1) % q, Nat.mod_lt _ hq⟩ : Fin q) = ⟨m + 1, hm⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hm)
      rw [hmod] at hv2 hpos
      exact (ih hm').trans (SPath.of_sAdj ⟨edges ⟨m, hm'⟩, he, hv1, hv2, hpos⟩)
  exact (hzero i.1 i.2).symm.trans (hzero j.1 j.2)

/-- A faithful zero-interior hypergraph path `SimpleZeroPath Γ f s x y` of length `q ≥ 1`
(Section 2 and Definition 3.2): distinct vertices `verts : Fin (q + 1) → V` from `x` to `y` and
distinct hyperedges `edges : Fin q → Finset V` in `Γ.edges` whose strict interior vertices satisfy
`f (verts k) = 0` and whose cumulative edge-sign product is `s = ∏ i, Γ.edgeSign (edges i)`. -/
def SimpleZeroPath (Γ : SignedHypergraph V) (f : V → ℝ) (s : ℝ) (x y : V) : Prop :=
  ∃ (q : ℕ) (_hq : 1 ≤ q) (verts : Fin (q + 1) → V) (edges : Fin q → Finset V),
    verts 0 = x ∧ verts (Fin.last q) = y ∧ Function.Injective verts ∧ Function.Injective edges ∧
    (∀ i : Fin q, edges i ∈ Γ.edges ∧ verts i.castSucc ∈ edges i ∧ verts i.succ ∈ edges i) ∧
    (∀ k : Fin (q + 1), k ≠ 0 → k ≠ Fin.last q → f (verts k) = 0) ∧
    s = ∏ i : Fin q, Γ.edgeSign (edges i)

lemma simpleZeroPath_def (Γ : SignedHypergraph V) (f : V → ℝ) (s : ℝ) (x y : V) :
    Γ.SimpleZeroPath f s x y ↔
      ∃ (q : ℕ) (_hq : 1 ≤ q) (verts : Fin (q + 1) → V) (edges : Fin q → Finset V),
        verts 0 = x ∧ verts (Fin.last q) = y ∧ Function.Injective verts ∧
        Function.Injective edges ∧
        (∀ i : Fin q, edges i ∈ Γ.edges ∧ verts i.castSucc ∈ edges i ∧ verts i.succ ∈ edges i) ∧
        (∀ k : Fin (q + 1), k ≠ 0 → k ≠ Fin.last q → f (verts k) = 0) ∧
        s = ∏ i : Fin q, Γ.edgeSign (edges i) := Iff.rfl

theorem SimpleZeroPath.ne {Γ : SignedHypergraph V} {f : V → ℝ} {s : ℝ} {x y : V}
    (h : Γ.SimpleZeroPath f s x y) : x ≠ y := by
  obtain ⟨q, hq, verts, _, rfl, rfl, hinj, -⟩ := h
  exact fun hEq ↦ by have := congrArg Fin.val (hinj hEq); dsimp at this; omega

/-- A single hyperedge `e ∈ Γ.edges` containing distinct vertices `x ≠ y` forms a
`SimpleZeroPath` of length `1` and sign `Γ.edgeSign e`. -/
theorem SimpleZeroPath.single {Γ : SignedHypergraph V} {f : V → ℝ} {e : Finset V}
    (he : e ∈ Γ.edges) {x y : V} (hxy : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    Γ.SimpleZeroPath f (Γ.edgeSign e) x y := by
  refine ⟨1, le_rfl, ![x, y], fun _ ↦ e, rfl, rfl, ?_, fun i j _ ↦ Subsingleton.elim i j,
    fun i ↦ by fin_cases i; exact ⟨he, hx, hy⟩,
    fun k hk0 hkl ↦ by fin_cases k <;> contradiction,
    (Fin.prod_univ_one fun _ ↦ Γ.edgeSign e).symm⟩
  intro i j hij; fin_cases i <;> fin_cases j <;>
    first | rfl | exact absurd hij hxy | exact absurd hij hxy.symm

/-- Reversing a `SimpleZeroPath` yields a `SimpleZeroPath` in the opposite direction with the
same cumulative sign. -/
theorem SimpleZeroPath.reverse {Γ : SignedHypergraph V} {f : V → ℝ} {s : ℝ} {x y : V}
    (h : Γ.SimpleZeroPath f s x y) : Γ.SimpleZeroPath f s y x := by
  obtain ⟨q, hq, verts, edges, hv0, hvl, hinj_v, hinj_e, hedges, hint, hs⟩ := h
  refine ⟨q, hq, verts ∘ Fin.rev, edges ∘ Fin.rev, by simp [Fin.rev_zero, hvl],
    by simp [Fin.rev_last, hv0], hinj_v.comp Fin.rev_injective, hinj_e.comp Fin.rev_injective,
    ?_, fun k hk0 hkl ↦ hint (Fin.rev k)
      (fun hr ↦ hkl (by simpa [Fin.rev_zero] using congrArg Fin.rev hr))
      (fun hr ↦ hk0 (by simpa [Fin.rev_last] using congrArg Fin.rev hr)),
    hs.trans (Equiv.prod_comp Fin.revPerm (fun j ↦ Γ.edgeSign (edges j))).symm⟩
  intro i; obtain ⟨he, h1, h2⟩ := hedges (Fin.rev i)
  have hcs : Fin.rev i.castSucc = (Fin.rev i).succ := by ext; dsimp [Fin.rev]; omega
  have hsc : Fin.rev i.succ = (Fin.rev i).castSucc := by ext; dsimp [Fin.rev]; omega
  exact ⟨he, by simp only [Function.comp_apply, hcs]; exact h2,
    by simp only [Function.comp_apply, hsc]; exact h1⟩

theorem SimpleZeroPath.sign_sq_eq_one {Γ : SignedHypergraph V} {f : V → ℝ} {s : ℝ} {x y : V}
    (h : Γ.SimpleZeroPath f s x y) : s ^ 2 = 1 := by
  obtain ⟨_, _, _, edges, _, _, _, _, hedges, _, rfl⟩ := h
  rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun i _ ↦ Γ.edgeSign_sq (hedges i).1

theorem SimpleZeroPath.sign_ne_zero {Γ : SignedHypergraph V} {f : V → ℝ} {s : ℝ} {x y : V}
    (h : Γ.SimpleZeroPath f s x y) : s ≠ 0 :=
  fun hs ↦ by have h1 := h.sign_sq_eq_one; simp [hs] at h1

theorem SimpleZeroPath.exists_incident_left {Γ : SignedHypergraph V} {f : V → ℝ} {s : ℝ}
    {x y : V} (h : Γ.SimpleZeroPath f s x y) : ∃ e ∈ Γ.edges, x ∈ e := by
  obtain ⟨q, hq, _, edges, rfl, _, _, _, hedges, -⟩ := h
  exact ⟨edges ⟨0, hq⟩, (hedges ⟨0, hq⟩).1, (hedges ⟨0, hq⟩).2.1⟩

theorem SimpleZeroPath.vertReachable {Γ : SignedHypergraph V} {f : V → ℝ} {s : ℝ} {x y : V}
    (h : Γ.SimpleZeroPath f s x y) : Γ.toHypergraph.VertReachable x y := by
  obtain ⟨q, _, verts, edges, rfl, rfl, _, _, hedges, -⟩ := h
  have hstep : ∀ (m : ℕ) (hm : m ≤ q),
      Γ.toHypergraph.VertReachable (verts 0) (verts ⟨m, Nat.lt_succ_of_le hm⟩) := by
    intro m; induction m with
    | zero => exact fun _ ↦ Hypergraph.VertReachable.refl (by simp [toHypergraph_vertexSet])
    | succ k ih =>
      intro hk; obtain ⟨he, h1, h2⟩ := hedges ⟨k, hk⟩
      exact (ih (Nat.le_of_succ_le hk)).trans (Hypergraph.VertReachable.of_mem_edgeSet
        ((Γ.coe_mem_toHypergraph_edgeSet_iff _).mpr he) h1 h2)
  exact hstep q le_rfl

/-- Extending a `SimpleZeroPath` from `b` (`f b = 0`) to `w` (`f w ≠ 0`) backward across a zero
step `a, b ∈ e ∈ Γ.edges` (`f a = 0`), performing vertex loop-erasure and hyperedge shortcutting
so both vertices and hyperedges remain injective. -/
theorem exists_simpleZeroPath_of_adj_zero {Γ : SignedHypergraph V} {f : V → ℝ}
    {a b w : V} {e : Finset V} {s : ℝ} (ha0 : f a = 0) (hb0 : f b = 0) (hw : f w ≠ 0)
    (he : e ∈ Γ.edges) (hae : a ∈ e) (hbe : b ∈ e) (hbw : Γ.SimpleZeroPath f s b w) :
    ∃ s' : ℝ, Γ.SimpleZeroPath f s' a w := by
  obtain ⟨q, hq, verts, edges, hv0, hvl, hinj_v, hinj_e, hedges, hint, -⟩ := hbw
  have hv_zero : ∀ k : Fin (q + 1), k ≠ Fin.last q → f (verts k) = 0 := fun k hkl ↦ by
    by_cases hk0 : k = 0
    · simpa [hk0, hv0] using hb0
    · exact hint k hk0 hkl
  by_cases ha_mem : ∃ k : Fin (q + 1), verts k = a
  · obtain ⟨k, hvk⟩ := ha_mem
    have hkl : k ≠ Fin.last q := fun hEq ↦ hw (by rw [← hvl, ← hEq, hvk]; exact ha0)
    have hkq : k.1 < q := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp k.2) (fun h ↦ hkl (Fin.ext h))
    let q' : ℕ := q - k.1
    let verts' : Fin (q' + 1) → V := fun j ↦ verts ⟨k.1 + j.1, by omega⟩
    let edges' : Fin q' → Finset V := fun j ↦ edges ⟨k.1 + j.1, by omega⟩
    refine ⟨∏ j : Fin q', Γ.edgeSign (edges' j), q', by omega, verts', edges',
      by simpa [verts'] using hvk, ?_, ?_, ?_, fun j ↦ hedges ⟨k.1 + j.1, by omega⟩, ?_, rfl⟩
    · have hlast : (⟨k.1 + q', by omega⟩ : Fin (q + 1)) = Fin.last q := by ext; dsimp [q']; omega
      simpa [verts', hlast] using hvl
    · intro j₁ j₂ hj; have := congrArg Fin.val (hinj_v hj); ext; dsimp at this; omega
    · intro j₁ j₂ hj; have := congrArg Fin.val (hinj_e hj); ext; dsimp at this; omega
    · intro j _ hjl
      have hne : j.1 ≠ q' := fun h ↦ hjl (Fin.ext h)
      exact hv_zero ⟨k.1 + j.1, by omega⟩
        (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  · push Not at ha_mem
    by_cases he_mem : ∃ i : Fin q, edges i = e
    · obtain ⟨i, hei⟩ := he_mem
      let q' : ℕ := q - i.1
      let verts' : Fin (q' + 1) → V := fun j ↦ if j.1 = 0 then a else verts ⟨i.1 + j.1, by omega⟩
      let edges' : Fin q' → Finset V := fun j ↦ edges ⟨i.1 + j.1, by omega⟩
      refine ⟨∏ j : Fin q', Γ.edgeSign (edges' j), q', by omega, verts', edges',
        by simp [verts'], ?_, ?_, ?_, ?_, ?_, rfl⟩
      · have hq'_ne : q' ≠ 0 := by omega
        have hlast : (⟨i.1 + q', by omega⟩ : Fin (q + 1)) = Fin.last q := by ext; dsimp [q']; omega
        simp [verts', hq'_ne, hlast, hvl]
      · intro j₁ j₂ hj; dsimp [verts'] at hj
        by_cases hj₁ : j₁.1 = 0 <;> by_cases hj₂ : j₂.1 = 0
        · ext; omega
        · simp only [hj₁, hj₂, ↓reduceIte] at hj; exact absurd hj.symm (ha_mem _)
        · simp only [hj₁, hj₂, ↓reduceIte] at hj; exact absurd hj (ha_mem _)
        · simp only [hj₁, hj₂, ↓reduceIte] at hj
          have := congrArg Fin.val (hinj_v hj); ext; dsimp at this; omega
      · intro j₁ j₂ hj; have := congrArg Fin.val (hinj_e hj); ext; dsimp at this; omega
      · intro j
        by_cases hj0 : j.1 = 0
        · have he0 : edges' j = e := by
            have hidx : (⟨i.1 + j.1, by omega⟩ : Fin q) = i := by ext; dsimp; omega
            simpa [edges', hidx] using hei
          have hv_succ : verts' j.succ = verts i.succ := by
            dsimp [verts']; congr 1; ext; dsimp; omega
          refine ⟨he0 ▸ he, ?_, by rw [hv_succ, he0, ← hei]; exact (hedges i).2.2⟩
          rw [he0]; dsimp [verts']; split_ifs; exact hae
        · obtain ⟨he', h1, h2⟩ := hedges ⟨i.1 + j.1, by omega⟩
          exact ⟨he', by simp only [verts', Fin.val_castSucc, hj0, ↓reduceIte]; exact h1,
            by simp only [verts', Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]; exact h2⟩
      · intro j hj0 hjl
        have hj0' : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h)
        have hne : j.1 ≠ q' := fun h ↦ hjl (Fin.ext h)
        simp only [verts', hj0', ↓reduceIte]
        exact hv_zero ⟨i.1 + j.1, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    · push Not at he_mem
      let verts' : Fin (q + 2) → V := Fin.cons a verts
      let edges' : Fin (q + 1) → Finset V := Fin.cons e edges
      refine ⟨∏ j : Fin (q + 1), Γ.edgeSign (edges' j), q + 1, by omega, verts', edges',
        rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · have hlast : Fin.last (q + 1) = (Fin.last q).succ := rfl
        rw [hlast]; simpa [verts'] using hvl
      · intro j₁ j₂; revert j₂; refine Fin.cases ?_ ?_ j₁
        · exact Fin.cases (fun _ ↦ rfl) (fun k₂ hk ↦ absurd hk.symm (ha_mem k₂))
        · exact fun k₁ ↦ Fin.cases (fun hk ↦ absurd hk (ha_mem k₁))
            (fun _ hk ↦ congrArg Fin.succ (hinj_v hk))
      · intro j₁ j₂; revert j₂; refine Fin.cases ?_ ?_ j₁
        · exact Fin.cases (fun _ ↦ rfl) (fun k₂ hk ↦ absurd hk.symm (he_mem k₂))
        · exact fun k₁ ↦ Fin.cases (fun hk ↦ absurd hk (he_mem k₁))
            (fun _ hk ↦ congrArg Fin.succ (hinj_e hk))
      · refine Fin.cases ⟨he, hae, by change verts 0 ∈ e; rwa [hv0]⟩ fun i ↦ ?_
        obtain ⟨he', h1, h2⟩ := hedges i
        exact ⟨he', by rw [← Fin.succ_castSucc]; exact h1, h2⟩
      · intro k hk0 hkl
        refine Fin.cases (fun h ↦ absurd rfl h) (fun j _ hjl ↦ ?_) k hk0 hkl
        exact hv_zero j (fun h ↦ hjl (congrArg Fin.succ h))

/-- A single weak-jump relation `WJump Γ f x y` between two nonzero vertices `x, y ∈ supportSet f`:
there exists a faithful `SimpleZeroPath` from `x` to `y` of sign `s` with `f x * s * f y > 0`
(Definition 3.2). -/
def WJump (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) : Prop :=
  ∃ s : ℝ, Γ.SimpleZeroPath f s x y ∧ 0 < f x * s * f y

lemma wJump_def (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) :
    Γ.WJump f x y ↔ ∃ s : ℝ, Γ.SimpleZeroPath f s x y ∧ 0 < f x * s * f y := Iff.rfl

theorem WJump.symm {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} : Γ.WJump f x y → Γ.WJump f y x :=
  fun ⟨s, hpath, hpos⟩ ↦ ⟨s, hpath.reverse, by linarith⟩

theorem WJump.ne_zero_left {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V}
    (h : Γ.WJump f x y) : f x ≠ 0 := by
  obtain ⟨_, _, hpos⟩ := h; exact fun hx0 ↦ by simp [hx0] at hpos

theorem WJump.ne_zero_right {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V}
    (h : Γ.WJump f x y) : f y ≠ 0 := h.symm.ne_zero_left

theorem SAdj.wJump_of_ne {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} (h : Γ.SAdj f x y)
    (hxy : x ≠ y) : Γ.WJump f x y :=
  let ⟨e, he, hx, hy, hpos⟩ := h; ⟨Γ.edgeSign e, .single he hxy hx hy, hpos⟩

/-- A weak nodal domain path (`W`-path, Definition 3.2) between two nonzero vertices `x, y`:
reflexive-transitive closure of `WJump Γ f` on `supportSet f`. -/
def WPath (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) : Prop :=
  f x ≠ 0 ∧ f y ≠ 0 ∧ Relation.ReflTransGen (Γ.WJump f) x y

lemma wPath_def (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) :
    Γ.WPath f x y ↔ f x ≠ 0 ∧ f y ≠ 0 ∧ Relation.ReflTransGen (Γ.WJump f) x y := Iff.rfl

theorem WPath.refl {Γ : SignedHypergraph V} {f : V → ℝ} {x : V} (hx : f x ≠ 0) :
    Γ.WPath f x x := ⟨hx, hx, .refl⟩

theorem WPath.symm {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} (h : Γ.WPath f x y) :
    Γ.WPath f y x := by
  suffices ∀ {a b : V}, Relation.ReflTransGen (Γ.WJump f) a b →
      Relation.ReflTransGen (Γ.WJump f) b a from ⟨h.2.1, h.1, this h.2.2⟩
  intro a b hab; induction hab with
  | refl => exact .refl
  | tail _ ha ih => exact (Relation.ReflTransGen.single ha.symm).trans ih

theorem WPath.trans {Γ : SignedHypergraph V} {f : V → ℝ} {x y z : V} (hxy : Γ.WPath f x y)
    (hyz : Γ.WPath f y z) : Γ.WPath f x z := ⟨hxy.1, hyz.2.1, hxy.2.2.trans hyz.2.2⟩

theorem SAdj.wPath {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} (h : Γ.SAdj f x y) :
    Γ.WPath f x y := by
  by_cases hxy : x = y
  · subst hxy; exact WPath.refl h.ne_zero_left
  · exact ⟨h.ne_zero_left, h.ne_zero_right, .single (h.wJump_of_ne hxy)⟩

theorem SPath.wPath {Γ : SignedHypergraph V} {f : V → ℝ} {x y : V} (h : Γ.SPath f x y) :
    Γ.WPath f x y := by
  suffices ∀ {a b : V}, Relation.ReflTransGen (Γ.SAdj f) a b →
      Relation.ReflTransGen (Γ.WJump f) a b from ⟨h.1, h.2.1, this h.2.2⟩
  intro a b hab; induction hab with
  | refl => exact .refl
  | @tail b c _ ha ih =>
    by_cases hbc : b = c
    · subst hbc; exact ih
    · exact ih.tail (ha.wJump_of_ne hbc)

/-- The equivalence relation `R_S` on `supportSet f` (Definition 3.3(i)). -/
def strongRel (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) : Prop := Γ.SPath f x y

lemma strongRel_def (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) :
    Γ.strongRel f x y ↔ Γ.SPath f x y := Iff.rfl

/-- The equivalence relation `R_W` on `supportSet f` (Definition 3.3(ii)). -/
def weakRel (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) : Prop := Γ.WPath f x y

lemma weakRel_def (Γ : SignedHypergraph V) (f : V → ℝ) (x y : V) :
    Γ.weakRel f x y ↔ Γ.WPath f x y := Iff.rfl

theorem strongRel_equivalence (Γ : SignedHypergraph V) (f : V → ℝ) :
    Equivalence (fun x y : supportSet f ↦ Γ.strongRel f x.1 y.1) :=
  ⟨fun x ↦ SPath.refl x.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

theorem weakRel_equivalence (Γ : SignedHypergraph V) (f : V → ℝ) :
    Equivalence (fun x y : supportSet f ↦ Γ.weakRel f x.1 y.1) :=
  ⟨fun x ↦ WPath.refl x.2, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The strong nodal domain containing a nonzero vertex `u ∈ supportSet f` (Definition 3.4(i)). -/
def strongDomainOf (Γ : SignedHypergraph V) (f : V → ℝ) (u : V) : Set V := {v : V | Γ.SPath f u v}

lemma strongDomainOf_def (Γ : SignedHypergraph V) (f : V → ℝ) (u : V) :
    Γ.strongDomainOf f u = {v : V | Γ.SPath f u v} := rfl

@[simp, grind =]
theorem mem_strongDomainOf_iff {Γ : SignedHypergraph V} {f : V → ℝ} {u v : V} :
    v ∈ Γ.strongDomainOf f u ↔ Γ.SPath f u v := Iff.rfl

theorem strongDomainOf_eq_iff {Γ : SignedHypergraph V} {f : V → ℝ} {u v : V} (hu : f u ≠ 0) :
    Γ.strongDomainOf f u = Γ.strongDomainOf f v ↔ Γ.SPath f u v :=
  ⟨fun h ↦ (h ▸ SPath.refl hu : u ∈ Γ.strongDomainOf f v).symm,
    fun huv ↦ Set.ext fun _ ↦ ⟨huv.symm.trans, huv.trans⟩⟩

theorem strongDomainOf_subset_supportSet (Γ : SignedHypergraph V) (f : V → ℝ) (u : V) :
    Γ.strongDomainOf f u ⊆ supportSet f := fun _ hv ↦ hv.2.1

/-- The family `{S_i}` of strong nodal domain vertex sets of `f` (Definition 3.4(i)). -/
def strongDomains (Γ : SignedHypergraph V) (f : V → ℝ) : Set (Set V) :=
  {S : Set V | ∃ u : V, f u ≠ 0 ∧ Γ.strongDomainOf f u = S}

lemma strongDomains_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.strongDomains f = {S : Set V | ∃ u : V, f u ≠ 0 ∧ Γ.strongDomainOf f u = S} := rfl

theorem mem_strongDomains_iff {Γ : SignedHypergraph V} {f : V → ℝ} {S : Set V} :
    S ∈ Γ.strongDomains f ↔ ∃ u : V, f u ≠ 0 ∧ Γ.strongDomainOf f u = S := Iff.rfl

theorem strongDomainOf_mem_strongDomains {Γ : SignedHypergraph V} {f : V → ℝ} {u : V}
    (hu : f u ≠ 0) : Γ.strongDomainOf f u ∈ Γ.strongDomains f := ⟨u, hu, rfl⟩

theorem disjoint_or_eq_strongDomainOf {Γ : SignedHypergraph V} {f : V → ℝ} (u v : V) :
    Disjoint (Γ.strongDomainOf f u) (Γ.strongDomainOf f v) ∨
      Γ.strongDomainOf f u = Γ.strongDomainOf f v := by
  by_cases h : ∃ w, w ∈ Γ.strongDomainOf f u ∧ w ∈ Γ.strongDomainOf f v
  · obtain ⟨w, hwu, hwv⟩ := h
    exact Or.inr ((strongDomainOf_eq_iff hwu.1).mpr (hwu.trans hwv.symm))
  · exact Or.inl (Set.disjoint_left.mpr fun w hwu hwv ↦ h ⟨w, hwu, hwv⟩)

/-- The number of strong nodal domains `\mathfrak{S}(f)` (Definition 3.4(i)). -/
noncomputable def strongDomainCount (Γ : SignedHypergraph V) (f : V → ℝ) : ℕ :=
  (Γ.strongDomains f).ncard

lemma strongDomainCount_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.strongDomainCount f = (Γ.strongDomains f).ncard := rfl

/-- The `R_W`-equivalence class `W_u` of a nonzero vertex `u` on `supportSet f`. -/
def weakCoreOf (Γ : SignedHypergraph V) (f : V → ℝ) (u : V) : Set V := {v : V | Γ.WPath f u v}

lemma weakCoreOf_def (Γ : SignedHypergraph V) (f : V → ℝ) (u : V) :
    Γ.weakCoreOf f u = {v : V | Γ.WPath f u v} := rfl

@[simp, grind =]
theorem mem_weakCoreOf_iff {Γ : SignedHypergraph V} {f : V → ℝ} {u v : V} :
    v ∈ Γ.weakCoreOf f u ↔ Γ.WPath f u v := Iff.rfl

theorem weakCoreOf_eq_iff {Γ : SignedHypergraph V} {f : V → ℝ} {u v : V} (hu : f u ≠ 0) :
    Γ.weakCoreOf f u = Γ.weakCoreOf f v ↔ Γ.WPath f u v :=
  ⟨fun h ↦ (h ▸ WPath.refl hu : u ∈ Γ.weakCoreOf f v).symm,
    fun huv ↦ Set.ext fun _ ↦ ⟨huv.symm.trans, huv.trans⟩⟩

/-- A vertex `x` has a zero-interior `W`-path reaching a nonzero vertex `w` (`f w ≠ 0`): either
`x = w` (`f x ≠ 0`) or `f x = 0` and there exists a `SimpleZeroPath` from `x` to `w`
(Definition 3.4(ii)). -/
def ReachesZeroFree (Γ : SignedHypergraph V) (f : V → ℝ) (x w : V) : Prop :=
  (x = w ∧ f w ≠ 0) ∨ (f x = 0 ∧ f w ≠ 0 ∧ ∃ s : ℝ, Γ.SimpleZeroPath f s x w)

lemma reachesZeroFree_def (Γ : SignedHypergraph V) (f : V → ℝ) (x w : V) :
    Γ.ReachesZeroFree f x w ↔
      (x = w ∧ f w ≠ 0) ∨ (f x = 0 ∧ f w ≠ 0 ∧ ∃ s : ℝ, Γ.SimpleZeroPath f s x w) := Iff.rfl

/-- The weak nodal domain `W_u^0` associated with `u ∈ supportSet f` (Definition 3.4(ii)):
`W_u` together with all zero vertices connected to `W_u` by a `SimpleZeroPath`. -/
def weakDomainOf (Γ : SignedHypergraph V) (f : V → ℝ) (u : V) : Set V :=
  {x : V | ∃ w ∈ Γ.weakCoreOf f u, Γ.ReachesZeroFree f x w}

lemma weakDomainOf_def (Γ : SignedHypergraph V) (f : V → ℝ) (u : V) :
    Γ.weakDomainOf f u = {x : V | ∃ w ∈ Γ.weakCoreOf f u, Γ.ReachesZeroFree f x w} := rfl

theorem mem_weakDomainOf_of_ne_zero {Γ : SignedHypergraph V} {f : V → ℝ} {u x : V}
    (hx : f x ≠ 0) : x ∈ Γ.weakDomainOf f u ↔ x ∈ Γ.weakCoreOf f u :=
  ⟨fun ⟨_, hwu, hr⟩ ↦ hr.elim (fun ⟨h, _⟩ ↦ h ▸ hwu) (fun ⟨hx0, _⟩ ↦ absurd hx0 hx),
    fun hxu ↦ ⟨x, hxu, Or.inl ⟨rfl, hx⟩⟩⟩

theorem weakDomainOf_eq_iff {Γ : SignedHypergraph V} {f : V → ℝ} {u v : V}
    (hu : f u ≠ 0) :
    Γ.weakDomainOf f u = Γ.weakDomainOf f v ↔ Γ.WPath f u v := by
  refine ⟨fun h ↦ ?_, fun huv ↦ ?_⟩
  · have hu_mem : u ∈ Γ.weakDomainOf f v := h ▸ ⟨u, WPath.refl hu, Or.inl ⟨rfl, hu⟩⟩
    exact ((mem_weakDomainOf_of_ne_zero hu).mp hu_mem).symm
  · ext x; simp [weakDomainOf_def, (weakCoreOf_eq_iff hu).mpr huv]

/-- The family `{W_i^0}` of weak nodal domains of `f` (Definition 3.4(ii)). -/
def weakDomains (Γ : SignedHypergraph V) (f : V → ℝ) : Set (Set V) :=
  {D : Set V | ∃ u : V, f u ≠ 0 ∧ Γ.weakDomainOf f u = D}

lemma weakDomains_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.weakDomains f = {D : Set V | ∃ u : V, f u ≠ 0 ∧ Γ.weakDomainOf f u = D} := rfl

theorem mem_weakDomains_iff {Γ : SignedHypergraph V} {f : V → ℝ} {D : Set V} :
    D ∈ Γ.weakDomains f ↔ ∃ u : V, f u ≠ 0 ∧ Γ.weakDomainOf f u = D := Iff.rfl

theorem weakDomainOf_mem_weakDomains {Γ : SignedHypergraph V} {f : V → ℝ} {u : V}
    (hu : f u ≠ 0) : Γ.weakDomainOf f u ∈ Γ.weakDomains f := ⟨u, hu, rfl⟩

/-- The number of weak nodal domains `\mathfrak{W}(f)` (Definition 3.4(ii)). -/
noncomputable def weakDomainCount (Γ : SignedHypergraph V) (f : V → ℝ) : ℕ :=
  (Γ.weakDomains f).ncard

lemma weakDomainCount_def (Γ : SignedHypergraph V) (f : V → ℝ) :
    Γ.weakDomainCount f = (Γ.weakDomains f).ncard := rfl

end NodalDefs

/-! ### 3. Unconditional Connectedness of Weak Nodal Domains (Proposition 3.7) -/

section WeakDomainConnectivity

variable {V : Type*} [DecidableEq V]

/-- Every zero vertex `x` (`f x = 0`) in the same connected component of `Γ` as a nonzero vertex
`z` (`f z ≠ 0`) admits a faithful `SimpleZeroPath` to some nonzero vertex `w` (`f w ≠ 0`). -/
theorem exists_simpleZeroPath_to_nonzero_of_vertReachable {Γ : SignedHypergraph V} {f : V → ℝ}
    {x z : V} (hreach : Γ.toHypergraph.VertReachable x z) (hx0 : f x = 0) (hz : f z ≠ 0) :
    ∃ w : V, f w ≠ 0 ∧ ∃ s : ℝ, Γ.SimpleZeroPath f s x w := by
  obtain ⟨_, _, hrel⟩ := hreach
  refine Relation.ReflTransGen.head_induction_on hrel (fun hx hz' ↦ absurd hx hz') ?_ hx0 hz
  intro a c hadj _ ih ha0 hb
  by_cases hac : a = c
  · subst hac; exact ih ha0 hb
  · obtain ⟨e, he, hae, hce⟩ := Γ.toHypergraph_adj_iff.mp hadj
    by_cases hc0 : f c = 0
    · obtain ⟨w, hw, s, hcw⟩ := ih hc0 hb
      obtain ⟨s', haw⟩ := exists_simpleZeroPath_of_adj_zero ha0 hc0 hw he hae hce hcw
      exact ⟨w, hw, s', haw⟩
    · exact ⟨c, hc0, Γ.edgeSign e, .single he hac hae hce⟩

private lemma exists_reachesZeroFree_of_vertReachable {Γ : SignedHypergraph V} {f : V → ℝ}
    {x z : V} (hreach : Γ.toHypergraph.VertReachable x z) (hz : f z ≠ 0) :
    ∃ w : V, Γ.ReachesZeroFree f x w := by
  by_cases hx : f x = 0
  · obtain ⟨w, hw, s, hpath⟩ := exists_simpleZeroPath_to_nonzero_of_vertReachable hreach hx hz
    exact ⟨w, Or.inr ⟨hx, hw, s, hpath⟩⟩
  · exact ⟨x, Or.inl ⟨rfl, hx⟩⟩

/-- Every vertex belongs to at least one weak nodal domain when `Γ` is connected and `f ≠ 0`. -/
theorem exists_mem_weakDomains_of_isConnected {Γ : SignedHypergraph V} {f : V → ℝ}
    (hconn : Γ.IsConnected) (hf : f ≠ 0) (x : V) :
    ∃ D ∈ Γ.weakDomains f, x ∈ D := by
  obtain ⟨z, hz⟩ : ∃ z : V, f z ≠ 0 := Function.ne_iff.mp hf
  obtain ⟨w, hw⟩ := exists_reachesZeroFree_of_vertReachable (hconn.2 (by simp) (by simp)) hz
  have hw_nz : f w ≠ 0 := by rcases hw with ⟨_, hw⟩ | ⟨-, hw, -⟩ <;> exact hw
  exact ⟨Γ.weakDomainOf f w, Γ.weakDomainOf_mem_weakDomains hw_nz, ⟨w, WPath.refl hw_nz, hw⟩⟩

/-- Every weak nodal domain `D ∈ Γ.weakDomains f` is nonempty. -/
theorem nonempty_of_mem_weakDomains {Γ : SignedHypergraph V} {f : V → ℝ} {D : Set V} :
    D ∈ Γ.weakDomains f → D.Nonempty :=
  fun ⟨u, hu, hEq⟩ ↦ hEq ▸ ⟨u, u, WPath.refl hu, Or.inl ⟨rfl, hu⟩⟩

/-- Adjacency of two weak nodal domains `D₁` and `D₂` (Subsection 3.2):
`D₁ ≠ D₂` and there exist `x ∈ D₁`, `y ∈ D₂`, `e ∈ Γ.edges` with `x ∈ e` and `y ∈ e`. -/
def weakDomainAdj (Γ : SignedHypergraph V) (f : V → ℝ) (D₁ D₂ : Γ.weakDomains f) : Prop :=
  D₁ ≠ D₂ ∧ ∃ x ∈ D₁.1, ∃ y ∈ D₂.1, ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e

lemma weakDomainAdj_def (Γ : SignedHypergraph V) (f : V → ℝ) (D₁ D₂ : Γ.weakDomains f) :
    Γ.weakDomainAdj f D₁ D₂ ↔
      D₁ ≠ D₂ ∧ ∃ x ∈ D₁.1, ∃ y ∈ D₂.1, ∃ e ∈ Γ.edges, x ∈ e ∧ y ∈ e := Iff.rfl

lemma weakDomainAdj_symm (Γ : SignedHypergraph V) (f : V → ℝ) : Std.Symm (Γ.weakDomainAdj f) :=
  ⟨fun _ _ ⟨hne, x, hx, y, hy, e, he, hxe, hye⟩ ↦ ⟨hne.symm, y, hy, x, hx, e, he, hye, hxe⟩⟩

lemma weakDomainAdj_irrefl (Γ : SignedHypergraph V) (f : V → ℝ) : Std.Irrefl (Γ.weakDomainAdj f) :=
  ⟨fun _ h ↦ h.1 rfl⟩

/-- The weak nodal domain adjacency graph `H_D = (V_D, E_D)` (Proposition 3.7). -/
def weakDomainGraph (Γ : SignedHypergraph V) (f : V → ℝ) : SimpleGraph (Γ.weakDomains f) :=
  ⟨Γ.weakDomainAdj f, weakDomainAdj_symm Γ f, weakDomainAdj_irrefl Γ f⟩

/-- Component-wise Proposition 3.7 (unconditional): if `D₁, D₂` are weak nodal domains of `f`
containing vertices `x ∈ D₁` and `y ∈ D₂` in the same connected component of `Γ`, then `D₁` and
`D₂` are reachable from one another in `Γ.weakDomainGraph f`. -/
theorem weakDomainGraph_reachable_of_vertReachable {Γ : SignedHypergraph V} {f : V → ℝ}
    {D₁ D₂ : Γ.weakDomains f} {x y : V} (hx : x ∈ D₁.1) (hy : y ∈ D₂.1)
    (hxy : Γ.toHypergraph.VertReachable x y) :
    (Γ.weakDomainGraph f).Reachable D₁ D₂ := by
  obtain ⟨u₁, hu₁, huD₁⟩ := D₁.2
  obtain ⟨z, hz, hxz⟩ : ∃ z : V, f z ≠ 0 ∧ Γ.toHypergraph.VertReachable x z := by
    obtain ⟨w, _, hw⟩ := (huD₁ ▸ hx : x ∈ Γ.weakDomainOf f u₁)
    rcases hw with ⟨rfl, hnz⟩ | ⟨-, hwnz, _, hc⟩
    · exact ⟨x, hnz, Hypergraph.VertReachable.refl (by simp [toHypergraph_vertexSet])⟩
    · exact ⟨w, hwnz, hc.vertReachable⟩
  have hreach_mem : ∀ c : V, Γ.toHypergraph.VertReachable c z →
      ∃ D ∈ Γ.weakDomains f, c ∈ D := fun c hcz ↦ by
    obtain ⟨w, hw⟩ := exists_reachesZeroFree_of_vertReachable hcz hz
    have hw_nz : f w ≠ 0 := by rcases hw with ⟨_, hw⟩ | ⟨-, hw, -⟩ <;> exact hw
    exact ⟨Γ.weakDomainOf f w, Γ.weakDomainOf_mem_weakDomains hw_nz, ⟨w, WPath.refl hw_nz, hw⟩⟩
  suffices h : ∀ {a b : V}, Relation.ReflTransGen Γ.toHypergraph.Adj a b →
      Γ.toHypergraph.VertReachable b z → ∀ (Da : Γ.weakDomains f), a ∈ Da.1 →
      ∀ (Db : Γ.weakDomains f), b ∈ Db.1 → (Γ.weakDomainGraph f).Reachable Da Db from
    h hxy.2.2 (hxy.symm.trans hxz) D₁ hx D₂ hy
  intro a b hab; induction hab with
  | refl =>
    intro _ Da ha Db hb
    by_cases hEq : Da = Db
    · subst hEq; rfl
    · obtain ⟨e, he, hae⟩ : ∃ e ∈ Γ.edges, a ∈ e := by
        obtain ⟨u, hu, huD⟩ := Da.2
        obtain ⟨w, _, hw⟩ := (huD ▸ ha : a ∈ Γ.weakDomainOf f u)
        rcases hw with ⟨rfl, haw⟩ | ⟨-, _, _, hch⟩
        · exfalso; obtain ⟨v, -, hvD⟩ := Db.2
          have h1 : a ∈ Γ.weakCoreOf f u := (mem_weakDomainOf_of_ne_zero haw).mp (huD ▸ ha)
          have h2 : a ∈ Γ.weakCoreOf f v := (mem_weakDomainOf_of_ne_zero haw).mp (hvD ▸ hb)
          exact hEq (Subtype.ext (huD.symm.trans (((weakDomainOf_eq_iff hu).mpr
            (h1.trans h2.symm)).trans hvD)))
        · exact hch.exists_incident_left
      exact SimpleGraph.Adj.reachable ⟨hEq, a, ha, a, hb, e, he, hae, hae⟩
  | @tail c d _ hadj ih =>
    intro hdz Da ha Dd hd
    have hcz : Γ.toHypergraph.VertReachable c z :=
      (Hypergraph.VertReachable.of_adj hadj).trans hdz
    obtain ⟨Dc, hDc, hc⟩ := hreach_mem c hcz
    have h1 : (Γ.weakDomainGraph f).Reachable Da ⟨Dc, hDc⟩ := ih hcz Da ha ⟨Dc, hDc⟩ hc
    by_cases hEq : (⟨Dc, hDc⟩ : Γ.weakDomains f) = Dd
    · rwa [← hEq]
    · obtain ⟨e, he, hce, hde⟩ := Γ.toHypergraph_adj_iff.mp hadj
      exact h1.trans (SimpleGraph.Adj.reachable ⟨hEq, c, hc, d, hd, e, he, hce, hde⟩)

/-- **Proposition 3.7** (unconditional): If `Γ` is connected and `f ≠ 0`, then the weak nodal
domain adjacency graph `Γ.weakDomainGraph f` is connected. -/
theorem weakDomainGraph_connected {Γ : SignedHypergraph V} {f : V → ℝ}
    (hconn : Γ.IsConnected) (hf : f ≠ 0) : (Γ.weakDomainGraph f).Connected := by
  have : Nonempty (Γ.weakDomains f) :=
    let ⟨z, hz⟩ := Function.ne_iff.mp hf; ⟨⟨Γ.weakDomainOf f z, Γ.weakDomainOf_mem_weakDomains hz⟩⟩
  refine ⟨fun D₁ D₂ ↦ ?_⟩
  obtain ⟨x, hx⟩ := nonempty_of_mem_weakDomains D₁.2
  obtain ⟨y, hy⟩ := nonempty_of_mem_weakDomains D₂.2
  exact weakDomainGraph_reachable_of_vertReachable hx hy (hconn.2 (by simp) (by simp))

end WeakDomainConnectivity

/-! ### 4. Proposition 3.8 and Corollary 3.9 for `2`-Uniform Signed Hypergraphs -/

end SignedHypergraph

end Papers.arxiv_2207_02664

public section

namespace Papers.arxiv_2207_02664.SignedHypergraph

open scoped BigOperators Finset

section TwoUniformProperties

variable {V : Type*} [DecidableEq V]

private lemma pair_eq_of_mem_twoUniform {Γ : SignedHypergraph V}
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) {e : Finset V} (he : e ∈ Γ.edges) {u v : V}
    (huv : u ≠ v) (hu : u ∈ e) (hv : v ∈ e) : ({u, v} : Finset V) = e := by
  refine Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) (by rw [h2 e he, Finset.card_pair huv])
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  exact hz.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)

private lemma consecutive_pairs_injective {q : ℕ} {verts : Fin (q + 1) → V}
    (hinj : Function.Injective verts) :
    Function.Injective (fun i : Fin q ↦ ({verts i.castSucc, verts i.succ} : Finset V)) := by
  intro i j hij
  dsimp only at hij
  have hi_mem : verts i.castSucc ∈ ({verts j.castSucc, verts j.succ} : Finset V) := by
    rw [← hij]; exact Finset.mem_insert_self _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
  rcases hi_mem with h1 | h1
  · exact Fin.castSucc_injective q (hinj h1)
  · exfalso
    have hval1 : i.1 = j.1 + 1 := congrArg Fin.val (hinj h1)
    have his_mem : verts i.succ ∈ ({verts j.castSucc, verts j.succ} : Finset V) := by
      rw [← hij]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at his_mem
    rcases his_mem with h2 | h2 <;>
      · have := congrArg Fin.val (hinj h2); dsimp at this; omega

private def ZeroAdj (Γ : SignedHypergraph V) (f : V → ℝ) (a b : V) : Prop :=
  a ≠ b ∧ f a = 0 ∧ f b = 0 ∧ ({a, b} : Finset V) ∈ Γ.edges

private def ZeroReach (Γ : SignedHypergraph V) (f : V → ℝ) (x z : V) : Prop :=
  f z = 0 ∧ Relation.ReflTransGen (ZeroAdj Γ f) x z

private def ZeroSteps (Γ : SignedHypergraph V) (f : V → ℝ) (x : V) : ℕ → V → Prop
  | 0, z => z = x
  | d + 1, z => ∃ p : V, ZeroSteps Γ f x d p ∧ ZeroAdj Γ f p z

private lemma exists_zeroSteps {Γ : SignedHypergraph V} {f : V → ℝ} {x z : V}
    (hz : ZeroReach Γ f x z) : ∃ d : ℕ, ZeroSteps Γ f x d z := by
  suffices ∀ {b : V}, Relation.ReflTransGen (ZeroAdj Γ f) x b → ∃ d, ZeroSteps Γ f x d b from
    this hz.2
  intro b hrel; induction hrel with
  | refl => exact ⟨0, rfl⟩
  | @tail c _ _ hcd ih => obtain ⟨d, hd⟩ := ih; exact ⟨d + 1, c, hd, hcd⟩

private lemma zeroReach_of_zeroSteps {Γ : SignedHypergraph V} {f : V → ℝ} {x : V}
    (hx0 : f x = 0) : ∀ {d : ℕ} {z : V}, ZeroSteps Γ f x d z → ZeroReach Γ f x z
  | 0, _, rfl => ⟨hx0, .refl⟩
  | _ + 1, _, ⟨_, hp, hadj⟩ => ⟨hadj.2.2.1, (zeroReach_of_zeroSteps hx0 hp).2.tail hadj⟩

private noncomputable def zDist (Γ : SignedHypergraph V) (f : V → ℝ) (x z : V) : ℕ := by
  classical
  exact if hz : ZeroReach Γ f x z then Nat.find (exists_zeroSteps hz) else 0

private lemma zDist_spec {Γ : SignedHypergraph V} {f : V → ℝ} {x z : V}
    (hz : ZeroReach Γ f x z) : ZeroSteps Γ f x (zDist Γ f x z) z := by
  classical
  have hd : zDist Γ f x z = Nat.find (exists_zeroSteps hz) := by dsimp [zDist]; split_ifs; rfl
  rw [hd]; exact Nat.find_spec (exists_zeroSteps hz)

private lemma zDist_le_of_zeroSteps {Γ : SignedHypergraph V} {f : V → ℝ} {x z : V}
    (hz : ZeroReach Γ f x z) {d : ℕ} (hs : ZeroSteps Γ f x d z) : zDist Γ f x z ≤ d := by
  classical
  have hd : zDist Γ f x z = Nat.find (exists_zeroSteps hz) := by dsimp [zDist]; split_ifs; rfl
  rw [hd]; exact Nat.find_min' (exists_zeroSteps hz) hs

private lemma eq_of_zDist_eq_zero {Γ : SignedHypergraph V} {f : V → ℝ} {x z : V}
    (hz : ZeroReach Γ f x z) (h0 : zDist Γ f x z = 0) : z = x := by
  have hs := zDist_spec hz; rwa [h0] at hs

private lemma exists_zParent {Γ : SignedHypergraph V} {f : V → ℝ} {x : V} (hx0 : f x = 0)
    {z : V} (hz : ZeroReach Γ f x z) (hpos : 0 < zDist Γ f x z) :
    ∃ prev : V, ZeroReach Γ f x prev ∧
      zDist Γ f x prev + 1 = zDist Γ f x z ∧ ZeroAdj Γ f prev z := by
  set d := zDist Γ f x z - 1
  have hs := zDist_spec hz
  rw [show zDist Γ f x z = d + 1 by omega] at hs
  obtain ⟨prev, hprev_steps, hadj⟩ := hs
  have hprev_reach := zeroReach_of_zeroSteps hx0 hprev_steps
  have hle := zDist_le_of_zeroSteps hprev_reach hprev_steps
  have hge : d ≤ zDist Γ f x prev := by
    by_contra hlt
    have := zDist_le_of_zeroSteps hz (d := zDist Γ f x prev + 1)
      ⟨prev, zDist_spec hprev_reach, hadj⟩
    omega
  exact ⟨prev, hprev_reach, by omega, hadj⟩

private noncomputable def zParent (Γ : SignedHypergraph V) (f : V → ℝ) (x : V) (z : V) : V := by
  classical
  exact if h : ∃ prev : V, ZeroReach Γ f x prev ∧
      zDist Γ f x prev + 1 = zDist Γ f x z ∧ ZeroAdj Γ f prev z
    then Classical.choose h else x

private lemma zParent_spec {Γ : SignedHypergraph V} {f : V → ℝ} {x : V} (hx0 : f x = 0) {z : V}
    (hz : ZeroReach Γ f x z) (hpos : 0 < zDist Γ f x z) :
    ZeroReach Γ f x (zParent Γ f x z) ∧
      zDist Γ f x (zParent Γ f x z) + 1 = zDist Γ f x z ∧
      ZeroAdj Γ f (zParent Γ f x z) z := by
  classical
  have hex := exists_zParent hx0 hz hpos
  have hp : zParent Γ f x z = Classical.choose hex := by dsimp [zParent]; split_ifs; rfl
  rw [hp]; exact Classical.choose_spec hex

private lemma iterate_zParent_props {Γ : SignedHypergraph V} {f : V → ℝ} {x : V}
    (hx0 : f x = 0) {z : V} (hz : ZeroReach Γ f x z) :
    ∀ r ≤ zDist Γ f x z,
      ZeroReach Γ f x ((zParent Γ f x)^[r] z) ∧
      zDist Γ f x ((zParent Γ f x)^[r] z) = zDist Γ f x z - r := by
  intro r
  induction r with
  | zero => exact fun _ ↦ ⟨hz, Nat.sub_zero _⟩
  | succ r ih =>
    intro hr
    obtain ⟨hr_reach, hr_dist⟩ := ih (Nat.le_of_succ_le hr)
    obtain ⟨hp_reach, hp_dist, -⟩ := zParent_spec hx0 hr_reach (by omega)
    rw [Function.iterate_succ_apply']; exact ⟨hp_reach, by omega⟩

private lemma exists_zeroLast_of_simpleZeroPath {Γ : SignedHypergraph V} {f : V → ℝ}
    (h2 : ∀ e ∈ Γ.edges, e.card = 2) {x w : V} {s : ℝ} (hx0 : f x = 0)
    (hp : Γ.SimpleZeroPath f s x w) :
    ∃ z : V, ZeroReach Γ f x z ∧ ({z, w} : Finset V) ∈ Γ.edges := by
  obtain ⟨q, hq, verts, edges, hv0, hvl, hinj_v, _, hedges, hint, -⟩ := hp
  have hv_zero : ∀ k : ℕ, (hk : k < q) → f (verts ⟨k, by omega⟩) = 0 := fun k hk ↦
    if hk0 : k = 0 then (Fin.ext hk0 : (⟨k, by omega⟩ : Fin (q + 1)) = 0) ▸ hv0 ▸ hx0
    else hint ⟨k, by omega⟩ (fun h ↦ hk0 (congrArg Fin.val h))
      (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
  have hreach : ∀ k : ℕ, (hk : k < q) → ZeroReach Γ f x (verts ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : verts ⟨0, by omega⟩ = x := hv0
      rw [h0]; exact ⟨hx0, .refl⟩
    | succ m ih =>
      intro hm
      have hm' : m < q := Nat.lt_of_succ_lt hm
      obtain ⟨he, h1, h2'⟩ := hedges ⟨m, hm'⟩
      have hne : verts ⟨m, by omega⟩ ≠ verts ⟨m + 1, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val (hinj_v h); dsimp at this; omega
      exact ⟨hv_zero (m + 1) hm, (ih hm').2.tail ⟨hne, hv_zero m hm', hv_zero (m + 1) hm,
        pair_eq_of_mem_twoUniform h2 he hne h1 h2' ▸ he⟩⟩
  refine ⟨verts ⟨q - 1, by omega⟩, hreach (q - 1) (by omega), ?_⟩
  obtain ⟨he, h1, h2'⟩ := hedges ⟨q - 1, by omega⟩
  have hlast : verts (⟨q - 1, by omega⟩ : Fin q).succ = w := by
    rw [← hvl]; congr 1; ext; simp; omega
  have hne : verts ⟨q - 1, by omega⟩ ≠ w := by
    rw [← hlast]; intro h; have := congrArg Fin.val (hinj_v h); dsimp at this; omega
  exact pair_eq_of_mem_twoUniform h2 he hne h1 (hlast ▸ h2') ▸ he

private noncomputable def treeSign (Γ : SignedHypergraph V) (f : V → ℝ) (x z : V) : ℝ :=
  let d := zDist Γ f x z
  let L : ℕ → V := fun k ↦ (zParent Γ f x)^[d - k] z
  ∏ k ∈ Finset.range d, Γ.edgeSign {L k, L (k + 1)}

private lemma treeSign_sq_eq_one {Γ : SignedHypergraph V} {f : V → ℝ} {x : V} (hx0 : f x = 0)
    {z : V} (hz : ZeroReach Γ f x z) : (treeSign Γ f x z) ^ 2 = 1 := by
  dsimp [treeSign]
  set d := zDist Γ f x z
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  obtain ⟨hreach_next, hdist_next⟩ := iterate_zParent_props hx0 hz (d - (k + 1)) (by omega)
  obtain ⟨_, _, hadj⟩ := zParent_spec hx0 hreach_next (by omega)
  have hstep : (zParent Γ f x)^[d - k] z =
      zParent Γ f x ((zParent Γ f x)^[d - (k + 1)] z) := by
    rw [show d - k = (d - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
  rw [hstep]; exact Γ.edgeSign_sq hadj.2.2.2

private lemma simpleZeroPath_of_lca_chains {Γ : SignedHypergraph V} {f : V → ℝ}
    {z₁ z₂ w₁ w₂ : V} (hw₁ : f w₁ ≠ 0) (hw₂ : f w₂ ≠ 0) (hw₁₂ : w₁ ≠ w₂)
    (d₁ d₂ m : ℕ) (L₁ L₂ : ℕ → V)
    (hm₁ : m ≤ d₁) (hm₂ : m ≤ d₂) (hm_eq : L₁ m = L₂ m) (hm_prefix : ∀ j ≤ m, L₁ j = L₂ j)
    (hz₁_eq : L₁ d₁ = z₁) (hz₂_eq : L₂ d₂ = z₂)
    (hL₁_zero : ∀ k ≤ d₁, f (L₁ k) = 0) (hL₂_zero : ∀ k ≤ d₂, f (L₂ k) = 0)
    (hL₁_inj : ∀ {a b : ℕ}, a ≤ d₁ → b ≤ d₁ → L₁ a = L₁ b → a = b)
    (hL₂_inj : ∀ {a b : ℕ}, a ≤ d₂ → b ≤ d₂ → L₂ a = L₂ b → a = b)
    (hm_disj : ∀ {a b : ℕ}, m ≤ a → a ≤ d₁ → m ≤ b → b ≤ d₂ → L₁ a = L₂ b → a = m ∧ b = m)
    (hL₁_adj : ∀ k < d₁, ({L₁ k, L₁ (k + 1)} : Finset V) ∈ Γ.edges)
    (hL₂_adj : ∀ k < d₂, ({L₂ k, L₂ (k + 1)} : Finset V) ∈ Γ.edges)
    (he₁ : ({z₁, w₁} : Finset V) ∈ Γ.edges) (he₂ : ({z₂, w₂} : Finset V) ∈ Γ.edges) :
    Γ.SimpleZeroPath f
      (((∏ k ∈ Finset.range d₁, Γ.edgeSign {L₁ k, L₁ (k + 1)}) * Γ.edgeSign {z₁, w₁}) *
        ((∏ k ∈ Finset.range d₂, Γ.edgeSign {L₂ k, L₂ (k + 1)}) * Γ.edgeSign {z₂, w₂})) w₁ w₂ := by
  let q : ℕ := (d₁ - m) + (d₂ - m) + 2
  let vNat : ℕ → V := fun k ↦
    if k = 0 then w₁
    else if k ≤ d₁ - m + 1 then L₁ (d₁ + 1 - k)
    else if k ≤ (d₁ - m) + (d₂ - m) + 1 then L₂ (m + (k - (d₁ - m + 1)))
    else w₂
  let edgeNat : ℕ → Finset V := fun i ↦
    if i = 0 then {z₁, w₁}
    else if i ≤ d₁ - m then {L₁ (d₁ - i), L₁ (d₁ - i + 1)}
    else if i ≤ (d₁ - m) + (d₂ - m) then
      {L₂ (m + (i - (d₁ - m + 1))), L₂ (m + (i - (d₁ - m + 1)) + 1)}
    else {z₂, w₂}
  let verts : Fin (q + 1) → V := fun k ↦ vNat k.1
  let edges : Fin q → Finset V := fun i ↦ {verts i.castSucc, verts i.succ}
  have hv0 : verts 0 = w₁ := rfl
  have hvl : verts (Fin.last q) = w₂ := by
    dsimp [verts, vNat, q]; split_ifs <;> first | rfl | omega
  have hv_int_zero : ∀ k : Fin (q + 1), k ≠ 0 → k ≠ Fin.last q → f (verts k) = 0 := by
    intro k hk0 hkl
    have hk0' : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h)
    have hkl' : k.1 ≤ (d₁ - m) + (d₂ - m) + 1 := by
      have := k.2; have hne : k.1 ≠ q := fun h ↦ hkl (Fin.ext h); omega
    dsimp [verts, vNat]
    split_ifs <;> first | omega | exact hL₁_zero _ (by omega) | exact hL₂_zero _ (by omega)
  have hv_eq_w₁ : ∀ k : Fin (q + 1), verts k = w₁ → k = 0 := fun k hk ↦ by
    by_contra hk0
    by_cases hkl : k = Fin.last q
    · exact hw₁₂ (hk.symm.trans (hkl ▸ hvl))
    · exact hw₁ (hk ▸ hv_int_zero k hk0 hkl)
  have hv_eq_w₂ : ∀ k : Fin (q + 1), verts k = w₂ → k = Fin.last q := fun k hk ↦ by
    by_contra hkl
    by_cases hk0 : k = 0
    · exact hw₁₂ ((hk0 ▸ hv0).symm.trans hk)
    · exact hw₂ (hk ▸ hv_int_zero k hk0 hkl)
  have hinj_v : Function.Injective verts := by
    intro k₁ k₂ hvk
    by_cases hk₁0 : k₁ = 0
    · exact hk₁0.trans (hv_eq_w₁ k₂ (hvk.symm.trans (hk₁0 ▸ hv0))).symm
    · by_cases hk₂0 : k₂ = 0
      · exact (hv_eq_w₁ k₁ (hvk.trans (hk₂0 ▸ hv0))).trans hk₂0.symm
      · by_cases hk₁l : k₁ = Fin.last q
        · exact hk₁l.trans (hv_eq_w₂ k₂ (hvk.symm.trans (hk₁l ▸ hvl))).symm
        · by_cases hk₂l : k₂ = Fin.last q
          · exact (hv_eq_w₂ k₁ (hvk.trans (hk₂l ▸ hvl))).trans hk₂l.symm
          · have hk₁0' : k₁.1 ≠ 0 := fun h ↦ hk₁0 (Fin.ext h)
            have hk₂0' : k₂.1 ≠ 0 := fun h ↦ hk₂0 (Fin.ext h)
            have hk₁b : k₁.1 ≤ (d₁ - m) + (d₂ - m) + 1 := by
              have := k₁.2; have hne : k₁.1 ≠ q := fun h ↦ hk₁l (Fin.ext h); omega
            have hk₂b : k₂.1 ≤ (d₁ - m) + (d₂ - m) + 1 := by
              have := k₂.2; have hne : k₂.1 ≠ q := fun h ↦ hk₂l (Fin.ext h); omega
            dsimp [verts, vNat] at hvk
            split_ifs at hvk
            all_goals try omega
            · have := hL₁_inj (by omega) (by omega) hvk; ext; omega
            · obtain ⟨_, hbm⟩ := hm_disj (by omega) (by omega) (by omega) (by omega) hvk; omega
            · obtain ⟨_, hbm⟩ := hm_disj (by omega) (by omega) (by omega) (by omega) hvk.symm; omega
            · have := hL₂_inj (by omega) (by omega) hvk; ext; omega
  have hpair_eq : ∀ i < q, ({vNat i, vNat (i + 1)} : Finset V) = edgeNat i := by
    intro i hi
    have hi_bound : i ≤ (d₁ - m) + (d₂ - m) + 1 := by dsimp [q] at hi; omega
    by_cases hi0 : i = 0
    · subst hi0
      have hv1 : vNat 1 = z₁ := by dsimp [vNat]; simpa using hz₁_eq
      change ({w₁, vNat 1} : Finset V) = _
      simp [edgeNat, hv1, Finset.pair_comm]
    · by_cases hi1 : i ≤ d₁ - m
      · have ha : vNat i = L₁ (d₁ - i + 1) := by
          dsimp [vNat]; split_ifs <;> first | omega | (congr 1; omega)
        have hb : vNat (i + 1) = L₁ (d₁ - i) := by
          dsimp [vNat]; split_ifs <;> first | omega | (congr 1; omega)
        have hrhs : edgeNat i = {L₁ (d₁ - i), L₁ (d₁ - i + 1)} := by dsimp [edgeNat]; split_ifs; rfl
        rw [hrhs, ha, hb, Finset.pair_comm]
      · by_cases hi2 : i ≤ (d₁ - m) + (d₂ - m)
        · set t := m + (i - (d₁ - m + 1))
          have ha : vNat i = L₂ t := by
            by_cases hmid : i ≤ d₁ - m + 1
            · have hv : vNat i = L₁ (d₁ + 1 - i) := by dsimp [vNat]; split_ifs; rfl
              rw [hv, show d₁ + 1 - i = m by omega, show t = m by dsimp [t]; omega, hm_eq]
            · dsimp [vNat, t]; split_ifs; rfl
          have hb : vNat (i + 1) = L₂ (t + 1) := by
            dsimp [vNat]; split_ifs <;> first | omega | (congr 1; dsimp [t]; omega)
          have hrhs : edgeNat i = {L₂ t, L₂ (t + 1)} := by dsimp [edgeNat]; split_ifs; rfl
          rw [hrhs, ha, hb]
        · have ha : vNat i = z₂ := by
            by_cases hmid : i ≤ d₁ - m + 1
            · have hv : vNat i = L₁ (d₁ + 1 - i) := by dsimp [vNat]; split_ifs; rfl
              rw [hv, show d₁ + 1 - i = m by omega, hm_eq, show m = d₂ by omega, hz₂_eq]
            · have hv : vNat i = L₂ (m + (i - (d₁ - m + 1))) := by dsimp [vNat]; split_ifs; rfl
              rw [hv, show m + (i - (d₁ - m + 1)) = d₂ by omega, hz₂_eq]
          have hb : vNat (i + 1) = w₂ := by dsimp [vNat]; split_ifs <;> first | rfl | omega
          have hrhs : edgeNat i = {z₂, w₂} := by dsimp [edgeNat]; split_ifs; rfl
          rw [hrhs, ha, hb]
  have hedges_mem : ∀ i : Fin q,
      edges i ∈ Γ.edges ∧ verts i.castSucc ∈ edges i ∧ verts i.succ ∈ edges i := fun i ↦ by
    refine ⟨?_, Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    change {vNat i.1, vNat (i.1 + 1)} ∈ Γ.edges
    rw [hpair_eq i.1 i.2]; dsimp [edgeNat]
    split_ifs
    · exact he₁
    · exact hL₁_adj (d₁ - i.1) (by omega)
    · exact hL₂_adj (m + (i.1 - (d₁ - m + 1))) (by omega)
    · exact he₂
  have hsign : (((∏ k ∈ Finset.range d₁, Γ.edgeSign {L₁ k, L₁ (k + 1)}) * Γ.edgeSign {z₁, w₁}) *
      ((∏ k ∈ Finset.range d₂, Γ.edgeSign {L₂ k, L₂ (k + 1)}) * Γ.edgeSign {z₂, w₂})) =
      ∏ i : Fin q, Γ.edgeSign (edges i) := by
    let f₁ : ℕ → ℝ := fun r ↦ Γ.edgeSign {L₁ (m + r), L₁ (m + r + 1)}
    let f₂ : ℕ → ℝ := fun t ↦ Γ.edgeSign {L₂ (m + t), L₂ (m + t + 1)}
    let Pm : ℝ := ∏ k ∈ Finset.range m, Γ.edgeSign {L₁ k, L₁ (k + 1)}
    let S₁ : ℝ := ∏ r ∈ Finset.range (d₁ - m), f₁ r
    let S₂ : ℝ := ∏ t ∈ Finset.range (d₂ - m), f₂ t
    have hPm_sq : Pm ^ 2 = 1 := by
      dsimp [Pm]; rw [← Finset.prod_pow]
      exact Finset.prod_eq_one fun k hk ↦
        Γ.edgeSign_sq (hL₁_adj k (lt_of_lt_of_le (Finset.mem_range.mp hk) hm₁))
    have hts₁ : (∏ k ∈ Finset.range d₁, Γ.edgeSign {L₁ k, L₁ (k + 1)}) = Pm * S₁ := by
      rw [show Finset.range d₁ = Finset.range (m + (d₁ - m)) from congrArg Finset.range (by omega),
        Finset.prod_range_add]
    have hts₂ : (∏ k ∈ Finset.range d₂, Γ.edgeSign {L₂ k, L₂ (k + 1)}) = Pm * S₂ := by
      rw [show Finset.range d₂ = Finset.range (m + (d₂ - m)) from congrArg Finset.range (by omega),
        Finset.prod_range_add]
      congr 1
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [hm_prefix k (by omega), hm_prefix (k + 1) (by omega)]
    let g : ℕ → ℝ := fun i ↦ Γ.edgeSign (edgeNat i)
    have hprod_g : (∏ i : Fin q, Γ.edgeSign (edges i)) = ∏ i ∈ Finset.range q, g i := by
      rw [← Fin.prod_univ_eq_prod_range]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change Γ.edgeSign {vNat i.1, vNat (i.1 + 1)} = Γ.edgeSign (edgeNat i.1)
      rw [hpair_eq i.1 i.2]
    have hq_sp : Finset.range q = Finset.range (((1 + (d₁ - m)) + (d₂ - m)) + 1) :=
      congrArg Finset.range (by dsimp [q]; omega)
    have hp1 : ∏ i ∈ Finset.range 1, g i = Γ.edgeSign {z₁, w₁} := by
      rw [Finset.prod_range_one]; simp [g, edgeNat]
    have hp2 : ∏ j ∈ Finset.range (d₁ - m), g (1 + j) = S₁ := by
      have hcongr : ∀ j ∈ Finset.range (d₁ - m), g (1 + j) = f₁ ((d₁ - m) - 1 - j) := by
        intro j hj; rw [Finset.mem_range] at hj
        dsimp [g, edgeNat, f₁]; split_ifs <;> try omega
        rw [show d₁ - (1 + j) = m + (d₁ - m - 1 - j) by omega]
      rw [Finset.prod_congr rfl hcongr]
      exact Finset.prod_range_reflect f₁ (d₁ - m)
    have hp3 : ∏ t ∈ Finset.range (d₂ - m), g ((1 + (d₁ - m)) + t) = S₂ := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      rw [Finset.mem_range] at ht
      dsimp [g, edgeNat, f₂]; split_ifs <;> try omega
      rw [show m + (1 + (d₁ - m) + t - (d₁ - m + 1)) = m + t by omega]
    have hp4 : ∏ j ∈ Finset.range 1, g (((1 + (d₁ - m)) + (d₂ - m)) + j) =
        Γ.edgeSign {z₂, w₂} := by
      rw [Finset.prod_range_one]; dsimp [g, edgeNat]; split_ifs <;> first | rfl | omega
    rw [hprod_g, hq_sp, Finset.prod_range_add, Finset.prod_range_add, Finset.prod_range_add,
      hp1, hp2, hp3, hp4, hts₁, hts₂]
    calc
      (Pm * S₁ * Γ.edgeSign {z₁, w₁}) * (Pm * S₂ * Γ.edgeSign {z₂, w₂})
          = Pm ^ 2 * (Γ.edgeSign {z₁, w₁} * S₁ * S₂ * Γ.edgeSign {z₂, w₂}) := by ring
      _ = Γ.edgeSign {z₁, w₁} * S₁ * S₂ * Γ.edgeSign {z₂, w₂} := by rw [hPm_sq, one_mul]
  exact ⟨q, by dsimp [q]; omega, verts, edges, hv0, hvl, hinj_v,
    consecutive_pairs_injective hinj_v, hedges_mem, hv_int_zero, hsign⟩

private lemma exists_simpleZeroPath_between_branches {Γ : SignedHypergraph V} {f : V → ℝ}
    {x z₁ z₂ w₁ w₂ : V} (hx0 : f x = 0) (hw₁ : f w₁ ≠ 0) (hw₂ : f w₂ ≠ 0) (hw₁₂ : w₁ ≠ w₂)
    (hz₁ : ZeroReach Γ f x z₁) (hz₂ : ZeroReach Γ f x z₂)
    (he₁ : ({z₁, w₁} : Finset V) ∈ Γ.edges) (he₂ : ({z₂, w₂} : Finset V) ∈ Γ.edges) :
    Γ.SimpleZeroPath f
      ((treeSign Γ f x z₁ * Γ.edgeSign {z₁, w₁}) *
        (treeSign Γ f x z₂ * Γ.edgeSign {z₂, w₂})) w₁ w₂ := by
  classical
  let d₁ := zDist Γ f x z₁
  let d₂ := zDist Γ f x z₂
  let L₁ : ℕ → V := fun k ↦ (zParent Γ f x)^[d₁ - k] z₁
  let L₂ : ℕ → V := fun k ↦ (zParent Γ f x)^[d₂ - k] z₂
  have hL₁_props : ∀ k ≤ d₁, ZeroReach Γ f x (L₁ k) ∧ zDist Γ f x (L₁ k) = k := fun k hk ↦ by
    obtain ⟨hr, hd⟩ := iterate_zParent_props hx0 hz₁ (d₁ - k) (Nat.sub_le d₁ k)
    exact ⟨hr, hd.trans (Nat.sub_sub_self hk)⟩
  have hL₂_props : ∀ k ≤ d₂, ZeroReach Γ f x (L₂ k) ∧ zDist Γ f x (L₂ k) = k := fun k hk ↦ by
    obtain ⟨hr, hd⟩ := iterate_zParent_props hx0 hz₂ (d₂ - k) (Nat.sub_le d₂ k)
    exact ⟨hr, hd.trans (Nat.sub_sub_self hk)⟩
  have hL₁_adj : ∀ k < d₁, ({L₁ k, L₁ (k + 1)} : Finset V) ∈ Γ.edges := fun k _ ↦ by
    obtain ⟨hr, _⟩ := hL₁_props (k + 1) (by omega)
    obtain ⟨_, _, hadj⟩ := zParent_spec hx0 hr (by omega)
    have hstep : L₁ k = zParent Γ f x (L₁ (k + 1)) := by
      dsimp [L₁]; rw [show d₁ - k = (d₁ - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
    rw [hstep]; exact hadj.2.2.2
  have hL₂_adj : ∀ k < d₂, ({L₂ k, L₂ (k + 1)} : Finset V) ∈ Γ.edges := fun k _ ↦ by
    obtain ⟨hr, _⟩ := hL₂_props (k + 1) (by omega)
    obtain ⟨_, _, hadj⟩ := zParent_spec hx0 hr (by omega)
    have hstep : L₂ k = zParent Γ f x (L₂ (k + 1)) := by
      dsimp [L₂]; rw [show d₂ - k = (d₂ - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
    rw [hstep]; exact hadj.2.2.2
  have hL₁_zero : L₁ 0 = x :=
    eq_of_zDist_eq_zero (hL₁_props 0 (Nat.zero_le _)).1 (hL₁_props 0 (Nat.zero_le _)).2
  have hL₂_zero : L₂ 0 = x :=
    eq_of_zDist_eq_zero (hL₂_props 0 (Nat.zero_le _)).1 (hL₂_props 0 (Nat.zero_le _)).2
  have hL_agree : ∀ {k₁ k₂ : ℕ}, k₁ ≤ d₁ → k₂ ≤ d₂ → L₁ k₁ = L₂ k₂ →
      k₁ = k₂ ∧ ∀ j ≤ k₁, L₁ j = L₂ j := by
    intro k₁ k₂ hk₁ hk₂ heq
    have hkeq : k₁ = k₂ := by
      have hd1 := (hL₁_props k₁ hk₁).2; have hd2 := (hL₂_props k₂ hk₂).2; rw [heq] at hd1; omega
    subst hkeq
    refine ⟨rfl, fun j _ ↦ ?_⟩
    have h1 : L₁ j = (zParent Γ f x)^[k₁ - j] (L₁ k₁) := by
      dsimp [L₁]; rw [← Function.iterate_add_apply]; congr 1; omega
    have h2 : L₂ j = (zParent Γ f x)^[k₁ - j] (L₂ k₁) := by
      dsimp [L₂]; rw [← Function.iterate_add_apply]; congr 1; omega
    rw [h1, h2, heq]
  let common : Finset ℕ := (Finset.range (min d₁ d₂ + 1)).filter fun k ↦ L₁ k = L₂ k
  have h0_mem : 0 ∈ common := by simp [common, hL₁_zero, hL₂_zero]
  let m : ℕ := common.max' ⟨0, h0_mem⟩
  have hm_mem : m ∈ common := Finset.max'_mem common ⟨0, h0_mem⟩
  have hm_le_min : m ≤ min d₁ d₂ := by
    have := Finset.mem_range.mp (Finset.mem_filter.mp hm_mem).1; omega
  have hm_d₁ : m ≤ d₁ := le_trans hm_le_min (Nat.min_le_left _ _)
  have hm_d₂ : m ≤ d₂ := le_trans hm_le_min (Nat.min_le_right _ _)
  have hm_eq : L₁ m = L₂ m := (Finset.mem_filter.mp hm_mem).2
  exact simpleZeroPath_of_lca_chains hw₁ hw₂ hw₁₂ d₁ d₂ m L₁ L₂ hm_d₁ hm_d₂ hm_eq
    (hL_agree hm_d₁ hm_d₂ hm_eq).2 (by simp [L₁]) (by simp [L₂])
    (fun k hk ↦ (hL₁_props k hk).1.1) (fun k hk ↦ (hL₂_props k hk).1.1)
    (fun ha hb heq ↦ by
      have h1 := (hL₁_props _ ha).2; have h2 := (hL₁_props _ hb).2; rw [heq] at h1; omega)
    (fun ha hb heq ↦ by
      have h1 := (hL₂_props _ ha).2; have h2 := (hL₂_props _ hb).2; rw [heq] at h1; omega)
    (fun hk₁m hk₁d hk₂m hk₂d heq ↦ by
      obtain ⟨hkeq, -⟩ := hL_agree hk₁d hk₂d heq
      subst hkeq
      have := Finset.le_max' common _ (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), heq⟩); omega)
    hL₁_adj hL₂_adj he₁ he₂

/-- **Proposition 3.8** (`2`-uniform signed hypergraphs): On a `2`-uniform signed hypergraph, no
vertex can belong to three pairwise distinct weak nodal domains of `f`:
`D₁ ∩ D₂ ∩ D₃ = ∅`. -/
theorem weakDomain_triple_inter_empty {Γ : SignedHypergraph V} {f : V → ℝ}
    (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    {D₁ D₂ D₃ : Set V} (hD₁ : D₁ ∈ Γ.weakDomains f) (hD₂ : D₂ ∈ Γ.weakDomains f)
    (hD₃ : D₃ ∈ Γ.weakDomains f) (h₁₂ : D₁ ≠ D₂) (h₁₃ : D₁ ≠ D₃) (h₂₃ : D₂ ≠ D₃) :
    D₁ ∩ D₂ ∩ D₃ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨⟨hx₁, hx₂⟩, hx₃⟩
  obtain ⟨u₁, hu₁, rfl⟩ := hD₁; obtain ⟨u₂, hu₂, rfl⟩ := hD₂; obtain ⟨u₃, hu₃, rfl⟩ := hD₃
  obtain ⟨w₁, hw₁, hr₁⟩ := hx₁; obtain ⟨w₂, hw₂, hr₂⟩ := hx₂; obtain ⟨w₃, hw₃, hr₃⟩ := hx₃
  have hx0 : f x = 0 := by
    by_contra hfx
    rcases hr₁ with ⟨rfl, -⟩ | ⟨h0, -⟩
    · rcases hr₂ with ⟨rfl, -⟩ | ⟨h0', -⟩
      · exact h₁₂ ((weakDomainOf_eq_iff hu₁).mpr (hw₁.trans hw₂.symm))
      · exact hfx h0'
    · exact hfx h0
  rcases hr₁ with ⟨rfl, hnz⟩ | ⟨-, hw₁nz, _, hc₁⟩; · exact hnz hx0
  rcases hr₂ with ⟨rfl, hnz⟩ | ⟨-, hw₂nz, _, hc₂⟩; · exact hnz hx0
  rcases hr₃ with ⟨rfl, hnz⟩ | ⟨-, hw₃nz, _, hc₃⟩; · exact hnz hx0
  obtain ⟨z₁, hz₁, he₁⟩ := exists_zeroLast_of_simpleZeroPath h2 hx0 hc₁
  obtain ⟨z₂, hz₂, he₂⟩ := exists_zeroLast_of_simpleZeroPath h2 hx0 hc₂
  obtain ⟨z₃, hz₃, he₃⟩ := exists_zeroLast_of_simpleZeroPath h2 hx0 hc₃
  have hbranch_nz : ∀ {z w : V}, ZeroReach Γ f x z → ({z, w} : Finset V) ∈ Γ.edges →
      f w ≠ 0 → f w * (treeSign Γ f x z * Γ.edgeSign {z, w}) ≠ 0 := fun hz he hwnz ↦
    mul_ne_zero hwnz (mul_ne_zero
      (fun h0 ↦ by have := treeSign_sq_eq_one hx0 hz; simp [h0] at this)
      (Γ.edgeSign_ne_zero he))
  have hpair_lt : ∀ {ua ub wa wb za zb : V}, f ua ≠ 0 → f ub ≠ 0 →
      Γ.weakDomainOf f ua ≠ Γ.weakDomainOf f ub →
      wa ∈ Γ.weakCoreOf f ua → wb ∈ Γ.weakCoreOf f ub → f wa ≠ 0 → f wb ≠ 0 →
      ZeroReach Γ f x za → ZeroReach Γ f x zb →
      ({za, wa} : Finset V) ∈ Γ.edges → ({zb, wb} : Finset V) ∈ Γ.edges →
      (f wa * (treeSign Γ f x za * Γ.edgeSign {za, wa})) *
        (f wb * (treeSign Γ f x zb * Γ.edgeSign {zb, wb})) < 0 := by
    intro ua ub wa wb za zb hua _ hne hwa hwb hwan hwb_nz hza hzb hea heb
    have hwab : wa ≠ wb := fun h ↦
      hne ((weakDomainOf_eq_iff hua).mpr (hwa.trans (h ▸ hwb).symm))
    have hle : (f wa * (treeSign Γ f x za * Γ.edgeSign {za, wa})) *
        (f wb * (treeSign Γ f x zb * Γ.edgeSign {zb, wb})) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hpath := exists_simpleZeroPath_between_branches hx0 hwan hwb_nz hwab hza hzb hea heb
      have hmul : f wa * ((treeSign Γ f x za * Γ.edgeSign {za, wa}) *
          (treeSign Γ f x zb * Γ.edgeSign {zb, wb})) * f wb =
          (f wa * (treeSign Γ f x za * Γ.edgeSign {za, wa})) *
            (f wb * (treeSign Γ f x zb * Γ.edgeSign {zb, wb})) := by ring
      exact hne ((weakDomainOf_eq_iff hua).mpr
        ((hwa.trans ⟨hwan, hwb_nz, .single ⟨_, hpath, by linarith⟩⟩).trans hwb.symm))
    exact lt_of_le_of_ne hle
      (mul_ne_zero (hbranch_nz hza hea hwan) (hbranch_nz hzb heb hwb_nz))
  have h12 := hpair_lt hu₁ hu₂ h₁₂ hw₁ hw₂ hw₁nz hw₂nz hz₁ hz₂ he₁ he₂
  have h13 := hpair_lt hu₁ hu₃ h₁₃ hw₁ hw₃ hw₁nz hw₃nz hz₁ hz₃ he₁ he₃
  have h23 := hpair_lt hu₂ hu₃ h₂₃ hw₂ hw₃ hw₂nz hw₃nz hz₂ hz₃ he₂ he₃
  nlinarith [mul_pos_of_neg_of_neg h12 h13, sq_pos_of_ne_zero (hbranch_nz hz₁ he₁ hw₁nz)]

/-- **Corollary 3.9** (`2`-uniform signed hypergraphs): If a zero vertex `x` lies in two distinct
weak nodal domains `D` and `D'` of `f` on a `2`-uniform signed hypergraph, then
`Γ.zeroNeighborBall f x ⊆ D ∪ D'`. -/
theorem zeroNeighborBall_subset_union {Γ : SignedHypergraph V} {f : V → ℝ}
    (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    {D D' : Set V} (hD : D ∈ Γ.weakDomains f) (hD' : D' ∈ Γ.weakDomains f)
    (hne : D ≠ D') {x : V} (hxD : x ∈ D) (hxD' : x ∈ D') :
    Γ.zeroNeighborBall f x ⊆ D ∪ D' := by
  intro y ⟨hx0, e, he, hxe, hye⟩
  obtain ⟨u, hu, rfl⟩ := hD; obtain ⟨v, hv, rfl⟩ := hD'
  obtain ⟨w₁, hw₁, hr₁⟩ := hxD; obtain ⟨w₂, hw₂, hr₂⟩ := hxD'
  rcases hr₁ with ⟨rfl, hnz⟩ | ⟨-, hw₁nz, s₁, hc₁⟩; · exact absurd hx0 hnz
  rcases hr₂ with ⟨rfl, hnz⟩ | ⟨-, hw₂nz, s₂, hc₂⟩; · exact absurd hx0 hnz
  by_cases hy0 : f y = 0
  · obtain ⟨s₁', hc₁'⟩ := exists_simpleZeroPath_of_adj_zero hy0 hx0 hw₁nz he hye hxe hc₁
    exact Or.inl ⟨w₁, hw₁, Or.inr ⟨hy0, hw₁nz, s₁', hc₁'⟩⟩
  · by_cases hy1 : y ∈ Γ.weakDomainOf f u
    · exact Or.inl hy1
    · by_cases hy2 : y ∈ Γ.weakDomainOf f v
      · exact Or.inr hy2
      · exfalso
        have hxy : x ≠ y := fun h ↦ hy0 (h ▸ hx0)
        have hy_self : y ∈ Γ.weakDomainOf f y := ⟨y, WPath.refl hy0, Or.inl ⟨rfl, hy0⟩⟩
        have hemp := weakDomain_triple_inter_empty h2 ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
          (Γ.weakDomainOf_mem_weakDomains hy0) hne (fun h ↦ hy1 (h ▸ hy_self))
          (fun h ↦ hy2 (h ▸ hy_self))
        have hmem : x ∈ (Γ.weakDomainOf f u) ∩ (Γ.weakDomainOf f v) ∩ (Γ.weakDomainOf f y) :=
          ⟨⟨⟨w₁, hw₁, Or.inr ⟨hx0, hw₁nz, s₁, hc₁⟩⟩,
            ⟨w₂, hw₂, Or.inr ⟨hx0, hw₂nz, s₂, hc₂⟩⟩⟩,
            ⟨y, WPath.refl hy0, Or.inr ⟨hx0, hy0, Γ.edgeSign e, .single he hxy hxe hye⟩⟩⟩
        rw [hemp] at hmem; exact hmem

/-- **Corollary 3.9 (adjacency specialization)**: On a `2`-uniform signed hypergraph, if
`x ∈ D ∩ D'` for distinct weak nodal domains `D ≠ D'`, then `S₁(x) ⊆ D ∪ D'`. -/
theorem adjSet_subset_union {Γ : SignedHypergraph V} {f : V → ℝ}
    (h2 : ∀ e ∈ Γ.edges, e.card = 2)
    {D D' : Set V} (hD : D ∈ Γ.weakDomains f) (hD' : D' ∈ Γ.weakDomains f)
    (hne : D ≠ D') {x : V} (hxD : x ∈ D) (hxD' : x ∈ D') :
    Γ.adjSet x ⊆ D ∪ D' := by
  have hx0 : f x = 0 := by
    by_contra hfx
    obtain ⟨u, hu, rfl⟩ := hD; obtain ⟨_, -, rfl⟩ := hD'
    exact hne ((weakDomainOf_eq_iff hu).mpr
      (((mem_weakDomainOf_of_ne_zero hfx).mp hxD).trans
        ((mem_weakDomainOf_of_ne_zero hfx).mp hxD').symm))
  exact fun y ⟨e, he, hxe, hye⟩ ↦
    zeroNeighborBall_subset_union h2 hD hD' hne hxD hxD' ⟨hx0, e, he, hxe, hye⟩

end TwoUniformProperties

/-! ### 5. Rank-`3` and Rank-`4` Counterexamples to Proposition 3.8 and Corollary 3.9 -/

section HigherRankCounterexamples

/-- Connected rank-`3` signed hypergraph on `Fin 4` with hyperedges `e₁ = {0, 1, 2}` (`sgn = -1`)
and `e₂ = {0, 3}` (`sgn = +1`). -/
def rank3TripleCounterexample : SignedHypergraph (Fin 4) where
  edges := {{0, 1, 2}, {0, 3}}
  incidenceSign v e :=
    if e = ({0, 1, 2} : Finset (Fin 4)) ∧ v ∈ e then -1
    else if e = ({0, 3} : Finset (Fin 4)) ∧ v ∈ e then (if v = 0 then 1 else -1)
    else 0
  incidenceSign_mem := by decide
  incidenceSign_eq_zero_of_notMem := by decide

lemma rank3TripleCounterexample_edges :
    rank3TripleCounterexample.edges = {{0, 1, 2}, {0, 3}} := rfl

private lemma rank3_edgeSign_e1 :
    rank3TripleCounterexample.edgeSign ({0, 1, 2} : Finset (Fin 4)) = -1 := by
  have he : ({0, 1, 2} : Finset (Fin 4)) ∈ rank3TripleCounterexample.edges := by decide
  have hc : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
  have hp : ∏ v ∈ ({0, 1, 2} : Finset (Fin 4)),
      rank3TripleCounterexample.incidenceSign v {0, 1, 2} = -1 := by decide
  rw [edgeSign_def, ite_eq_left_iff.mpr fun h ↦ absurd he h, hc, ← Int.cast_prod, hp]; norm_num

private lemma rank3_edgeSign_e2 :
    rank3TripleCounterexample.edgeSign ({0, 3} : Finset (Fin 4)) = 1 := by
  have he : ({0, 3} : Finset (Fin 4)) ∈ rank3TripleCounterexample.edges := by decide
  have hc : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
  have hp : ∏ v ∈ ({0, 3} : Finset (Fin 4)),
      rank3TripleCounterexample.incidenceSign v {0, 3} = -1 := by decide
  rw [edgeSign_def, ite_eq_left_iff.mpr fun h ↦ absurd he h, hc, ← Int.cast_prod, hp]; norm_num

private lemma rank3_no_wJump :
    ∀ x y : Fin 4, ¬ rank3TripleCounterexample.WJump ![0, 1, 1, 1] x y := by
  intro x y ⟨s, hpath, hpos⟩
  have hxy : x ≠ y := hpath.ne
  have hfx : (![0, 1, 1, 1] : Fin 4 → ℝ) x = 1 ∧ x ≠ 0 := by fin_cases x <;> simp_all
  have hfy : (![0, 1, 1, 1] : Fin 4 → ℝ) y = 1 ∧ y ≠ 0 := by fin_cases y <;> simp_all
  obtain ⟨q, hq, verts, edges, hv0, hvl, _, hinj_e, hedges, _, hs⟩ := hpath
  have hq_le : q ≤ 2 := by
    let fEdge : Fin q → {e // e ∈ rank3TripleCounterexample.edges} :=
      fun i ↦ ⟨edges i, (hedges i).1⟩
    have hinj : Function.Injective fEdge := fun i j hij ↦ hinj_e (congrArg Subtype.val hij)
    have hcard : Fintype.card {e // e ∈ rank3TripleCounterexample.edges} = 2 := by
      rw [Fintype.card_coe]; decide
    simpa [hcard] using Fintype.card_le_of_injective fEdge hinj
  have hs_neg : s = -1 := by
    by_cases hq1 : q = 1
    · subst hq1
      rw [hs, Fin.prod_univ_one]
      obtain ⟨he0, hx_mem, hy_mem⟩ := hedges 0
      have hx_mem' : x ∈ edges 0 := by simpa [hv0] using hx_mem
      have hy_mem' : y ∈ edges 0 := by simpa [show verts 1 = y from hvl] using hy_mem
      simp only [rank3TripleCounterexample_edges, Finset.mem_insert, Finset.mem_singleton] at he0
      rcases he0 with he0 | he0
      · rw [he0, rank3_edgeSign_e1]
      · exfalso
        rw [he0] at hx_mem' hy_mem'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem' hy_mem'
        exact hxy ((hx_mem'.resolve_left hfx.2).trans (hy_mem'.resolve_left hfy.2).symm)
    · have hq2 : q = 2 := by omega
      subst hq2
      rw [hs, Fin.prod_univ_two]
      have he0 := (hedges 0).1; have he1 := (hedges 1).1
      have hne01 : edges 0 ≠ edges 1 := fun h ↦ absurd (hinj_e h) (by decide)
      simp only [rank3TripleCounterexample_edges, Finset.mem_insert,
        Finset.mem_singleton] at he0 he1
      rcases he0 with h0 | h0 <;> rcases he1 with h1 | h1
      · exact absurd (h0.trans h1.symm) hne01
      · rw [h0, h1, rank3_edgeSign_e1, rank3_edgeSign_e2]; norm_num
      · rw [h0, h1, rank3_edgeSign_e2, rank3_edgeSign_e1]; norm_num
      · exact absurd (h0.trans h1.symm) hne01
  rw [hfx.1, hfy.1, hs_neg] at hpos; norm_num at hpos

private lemma rank3_wPath_iff {u v : Fin 4} :
    rank3TripleCounterexample.WPath ![0, 1, 1, 1] u v ↔
      (![0, 1, 1, 1] : Fin 4 → ℝ) u ≠ 0 ∧ u = v := by
  refine ⟨?_, fun ⟨hu, h⟩ ↦ h ▸ WPath.refl hu⟩
  rintro ⟨hu, _, hrel⟩
  cases hrel with
  | refl => exact ⟨hu, rfl⟩
  | tail _ hj => exact absurd hj (rank3_no_wJump _ _)

/-- **Counterexample to Proposition 3.8 in rank `3`**: On the connected signed hypergraph
`rank3TripleCounterexample` (positive vertex degrees, rank `3`) with `f = ![0, 1, 1, 1]`, the weak
nodal domains of `1`, `2`, and `3` are three pairwise distinct members of `weakDomains f` whose
triple intersection contains `0`. -/
theorem weakDomain_triple_inter_nonempty_rank3 :
    let Γ := rank3TripleCounterexample
    let f : Fin 4 → ℝ := ![0, 1, 1, 1]
    let D₁ := Γ.weakDomainOf f 1
    let D₂ := Γ.weakDomainOf f 2
    let D₃ := Γ.weakDomainOf f 3
    Γ.IsConnected ∧ (∀ v : Fin 4, 0 < Γ.degree v) ∧
      (∀ e ∈ Γ.edges, e.card ≤ 3) ∧ (∃ e ∈ Γ.edges, e.card = 3) ∧ f ≠ 0 ∧
      D₁ ∈ Γ.weakDomains f ∧ D₂ ∈ Γ.weakDomains f ∧ D₃ ∈ Γ.weakDomains f ∧
      D₁ ≠ D₂ ∧ D₁ ≠ D₃ ∧ D₂ ≠ D₃ ∧ (0 : Fin 4) ∈ D₁ ∩ D₂ ∩ D₃ := by
  dsimp only
  have hf1 : (![0, 1, 1, 1] : Fin 4 → ℝ) 1 ≠ 0 := by norm_num
  have hf2 : (![0, 1, 1, 1] : Fin 4 → ℝ) 2 ≠ 0 := by norm_num
  have hf3 : (![0, 1, 1, 1] : Fin 4 → ℝ) 3 ≠ 0 := by norm_num
  have he1 : ({0, 1, 2} : Finset (Fin 4)) ∈ rank3TripleCounterexample.edges := by decide
  have he2 : ({0, 3} : Finset (Fin 4)) ∈ rank3TripleCounterexample.edges := by decide
  refine ⟨?_, ?_, by decide, ⟨{0, 1, 2}, he1, by decide⟩, fun h0 ↦ hf1 (congrFun h0 1),
    weakDomainOf_mem_weakDomains hf1, weakDomainOf_mem_weakDomains hf2,
    weakDomainOf_mem_weakDomains hf3,
    fun h ↦ absurd (rank3_wPath_iff.mp ((weakDomainOf_eq_iff hf1).mp h)).2 (by decide),
    fun h ↦ absurd (rank3_wPath_iff.mp ((weakDomainOf_eq_iff hf1).mp h)).2 (by decide),
    fun h ↦ absurd (rank3_wPath_iff.mp ((weakDomainOf_eq_iff hf2).mp h)).2 (by decide),
    ⟨⟨⟨1, WPath.refl hf1, Or.inr ⟨by simp, hf1, _,
        SimpleZeroPath.single he1 (by decide) (by decide) (by decide)⟩⟩,
      ⟨2, WPath.refl hf2, Or.inr ⟨by simp, hf2, _,
        SimpleZeroPath.single he1 (by decide) (by decide) (by decide)⟩⟩⟩,
      ⟨3, WPath.refl hf3, Or.inr ⟨by simp, hf3, _,
        SimpleZeroPath.single he2 (by decide) (by decide) (by decide)⟩⟩⟩⟩
  · refine ⟨Set.univ_nonempty, fun u _ v _ ↦ ?_⟩
    have h0 : ∀ w : Fin 4, rank3TripleCounterexample.toHypergraph.VertReachable 0 w := fun w ↦ by
      fin_cases w
      · exact Hypergraph.VertReachable.refl (by simp [toHypergraph_vertexSet])
      · exact Hypergraph.VertReachable.of_mem_edgeSet
          ((rank3TripleCounterexample.coe_mem_toHypergraph_edgeSet_iff _).mpr he1)
          (by decide) (by decide)
      · exact Hypergraph.VertReachable.of_mem_edgeSet
          ((rank3TripleCounterexample.coe_mem_toHypergraph_edgeSet_iff _).mpr he1)
          (by decide) (by decide)
      · exact Hypergraph.VertReachable.of_mem_edgeSet
          ((rank3TripleCounterexample.coe_mem_toHypergraph_edgeSet_iff _).mpr he2)
          (by decide) (by decide)
    exact (h0 u).symm.trans (h0 v)
  · intro v; rw [degree_def, Finset.card_pos]
    fin_cases v
    · exact ⟨{0, 1, 2}, by simp [he1]⟩
    · exact ⟨{0, 1, 2}, by simp [he1]⟩
    · exact ⟨{0, 1, 2}, by simp [he1]⟩
    · exact ⟨{0, 3}, by simp [he2]⟩

/-- **Counterexample to Corollary 3.9 in rank `3`**: On `rank3TripleCounterexample` with
`f = ![0, 1, 1, 1]`, the zero vertex `0` lies in two distinct weak nodal domains
`D₁ = weakDomainOf f 1` and `D₂ = weakDomainOf f 2`, yet `3 ∈ zeroNeighborBall f 0` (and
`3 ∈ adjSet 0`) while `3 ∉ D₁ ∪ D₂`. -/
theorem adjSet_not_subset_union_rank3 :
    let Γ := rank3TripleCounterexample
    let f : Fin 4 → ℝ := ![0, 1, 1, 1]
    let D₁ := Γ.weakDomainOf f 1
    let D₂ := Γ.weakDomainOf f 2
    D₁ ∈ Γ.weakDomains f ∧ D₂ ∈ Γ.weakDomains f ∧ D₁ ≠ D₂ ∧
      (0 : Fin 4) ∈ D₁ ∧ (0 : Fin 4) ∈ D₂ ∧
      ¬ (Γ.zeroNeighborBall f 0 ⊆ D₁ ∪ D₂) ∧ ¬ (Γ.adjSet 0 ⊆ D₁ ∪ D₂) := by
  dsimp only
  obtain ⟨_, _, _, _, _, hD₁, hD₂, _, h12, _, _, ⟨⟨h0D₁, h0D₂⟩, -⟩⟩ :=
    weakDomain_triple_inter_nonempty_rank3
  have hf3 : (![0, 1, 1, 1] : Fin 4 → ℝ) 3 ≠ 0 := by norm_num
  have he2 : ({0, 3} : Finset (Fin 4)) ∈ rank3TripleCounterexample.edges := by decide
  have h3_not : (3 : Fin 4) ∉
      rank3TripleCounterexample.weakDomainOf ![0, 1, 1, 1] 1 ∪
        rank3TripleCounterexample.weakDomainOf ![0, 1, 1, 1] 2 := by
    rintro (h31 | h32)
    · exact absurd (rank3_wPath_iff.mp ((mem_weakDomainOf_of_ne_zero hf3).mp h31)).2 (by decide)
    · exact absurd (rank3_wPath_iff.mp ((mem_weakDomainOf_of_ne_zero hf3).mp h32)).2 (by decide)
  exact ⟨hD₁, hD₂, h12, h0D₁, h0D₂,
    fun hsub ↦ h3_not (hsub ⟨by simp, {0, 3}, he2, by decide, by decide⟩),
    fun hsub ↦ h3_not (hsub ⟨{0, 3}, he2, by decide, by decide⟩)⟩

/-- Single `4`-edge `{0, 1, 2, 3}` on `Fin 4` with all vertex–edge incidences `+1` (`sgn = -1`). -/
def rank4TripleCounterexample : SignedHypergraph (Fin 4) where
  edges := {Finset.univ}
  incidenceSign _ e := if e = Finset.univ then 1 else 0
  incidenceSign_mem := by decide
  incidenceSign_eq_zero_of_notMem := by decide

lemma rank4TripleCounterexample_edges :
    rank4TripleCounterexample.edges = {Finset.univ} := rfl

private lemma rank4_no_wJump :
    ∀ x y : Fin 4, ¬ rank4TripleCounterexample.WJump ![0, 1, 1, 1] x y := by
  intro x y ⟨s, ⟨q, hq, _, edges, _, _, _, hinj_e, hedges, _, hs⟩, hpos⟩
  have hfx : (![0, 1, 1, 1] : Fin 4 → ℝ) x = 1 := by fin_cases x <;> simp_all
  have hfy : (![0, 1, 1, 1] : Fin 4 → ℝ) y = 1 := by fin_cases y <;> simp_all
  have hq1 : q = 1 := by
    let fEdge : Fin q → {e // e ∈ rank4TripleCounterexample.edges} :=
      fun i ↦ ⟨edges i, (hedges i).1⟩
    have hinj : Function.Injective fEdge := fun i j hij ↦ hinj_e (congrArg Subtype.val hij)
    have hcard : Fintype.card {e // e ∈ rank4TripleCounterexample.edges} = 1 := by
      rw [Fintype.card_coe]; simp [rank4TripleCounterexample_edges]
    have hle : q ≤ 1 := by simpa [hcard] using Fintype.card_le_of_injective fEdge hinj
    omega
  subst hq1
  have he0 : edges 0 = Finset.univ := Finset.mem_singleton.mp (hedges 0).1
  have hsgn : rank4TripleCounterexample.edgeSign Finset.univ = -1 := by
    simp [edgeSign_def, rank4TripleCounterexample]; norm_num
  rw [hs, Fin.prod_univ_one, he0, hsgn, hfx, hfy] at hpos; norm_num at hpos

/-- **Counterexample to Proposition 3.8 in rank `4`** (`4`-uniform): On `rank4TripleCounterexample`
(connected, `4`-uniform, positive vertex degrees) with `f = ![0, 1, 1, 1]`, the weak nodal domains
of `1`, `2`, and `3` are three pairwise distinct members of `weakDomains f` whose triple
intersection contains `0`. -/
theorem weakDomain_triple_inter_nonempty_rank4 :
    let Γ := rank4TripleCounterexample
    let f : Fin 4 → ℝ := ![0, 1, 1, 1]
    let D₁ := Γ.weakDomainOf f 1
    let D₂ := Γ.weakDomainOf f 2
    let D₃ := Γ.weakDomainOf f 3
    Γ.IsConnected ∧ (∀ v : Fin 4, 0 < Γ.degree v) ∧
      (∀ e ∈ Γ.edges, e.card = 4) ∧ f ≠ 0 ∧
      D₁ ∈ Γ.weakDomains f ∧ D₂ ∈ Γ.weakDomains f ∧ D₃ ∈ Γ.weakDomains f ∧
      D₁ ≠ D₂ ∧ D₁ ≠ D₃ ∧ D₂ ≠ D₃ ∧ (0 : Fin 4) ∈ D₁ ∩ D₂ ∩ D₃ := by
  dsimp only
  have hf1 : (![0, 1, 1, 1] : Fin 4 → ℝ) 1 ≠ 0 := by norm_num
  have hf2 : (![0, 1, 1, 1] : Fin 4 → ℝ) 2 ≠ 0 := by norm_num
  have hf3 : (![0, 1, 1, 1] : Fin 4 → ℝ) 3 ≠ 0 := by norm_num
  have huniv : (Finset.univ : Finset (Fin 4)) ∈ rank4TripleCounterexample.edges :=
    Finset.mem_singleton_self _
  have hwpath_eq : ∀ {a b : Fin 4}, rank4TripleCounterexample.WPath ![0, 1, 1, 1] a b → a = b := by
    rintro a b ⟨_, _, hrel⟩
    cases hrel with
    | refl => rfl
    | tail _ hj => exact absurd hj (rank4_no_wJump _ _)
  refine ⟨⟨Set.univ_nonempty, fun u _ v _ ↦ Hypergraph.VertReachable.of_mem_edgeSet
      ((rank4TripleCounterexample.coe_mem_toHypergraph_edgeSet_iff _).mpr huniv)
      (Finset.mem_univ u) (Finset.mem_univ v)⟩,
    fun v ↦ by rw [degree_def, Finset.card_pos]; exact ⟨Finset.univ, by simp [huniv]⟩,
    by decide, fun h0 ↦ hf1 (congrFun h0 1),
    weakDomainOf_mem_weakDomains hf1, weakDomainOf_mem_weakDomains hf2,
    weakDomainOf_mem_weakDomains hf3,
    fun h ↦ absurd (hwpath_eq ((weakDomainOf_eq_iff hf1).mp h)) (by decide),
    fun h ↦ absurd (hwpath_eq ((weakDomainOf_eq_iff hf1).mp h)) (by decide),
    fun h ↦ absurd (hwpath_eq ((weakDomainOf_eq_iff hf2).mp h)) (by decide),
    ⟨⟨⟨1, WPath.refl hf1, Or.inr ⟨by simp, hf1, _,
        SimpleZeroPath.single huniv (by decide) (Finset.mem_univ _) (Finset.mem_univ _)⟩⟩,
      ⟨2, WPath.refl hf2, Or.inr ⟨by simp, hf2, _,
        SimpleZeroPath.single huniv (by decide) (Finset.mem_univ _) (Finset.mem_univ _)⟩⟩⟩,
      ⟨3, WPath.refl hf3, Or.inr ⟨by simp, hf3, _,
        SimpleZeroPath.single huniv (by decide) (Finset.mem_univ _) (Finset.mem_univ _)⟩⟩⟩⟩

end HigherRankCounterexamples

end Papers.arxiv_2207_02664.SignedHypergraph
