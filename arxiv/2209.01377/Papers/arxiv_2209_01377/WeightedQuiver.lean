module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Int.Interval
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Weighted Directed Pseudographs and First-Return Cycle Decompositions

Canonical formalization of weighted directed pseudographs (`WeightedQuiver`), path vertex splitting,
first-return cycle decompositions (`FirstReturnCycle`, `closedWalkEquivOptionFirstReturn`,
`closedWalkEquivListFirstReturn`), closed-walk counts (`walkCountZ`, `walkCombsCountZ`),
conditioning identities (`walkCountZ_eq_sum_firstReturn`, `walkCombsCountZ_eq_sum_firstReturn`),
and induced subquivers (`SubVertex`, `WeightedQuiver.subquiver`, `WithoutLoopVertex`,
`WeightedQuiver.withoutLoop`), supporting Section 5, Section 6
(`\label{s:idn}`, Theorem `\label{T:CN}`), and the Appendix (Theorem `\label{T:PCN}`) of
Michael A. Allen, *On a Two-Parameter Family of Generalizations of Pascal's Triangle*
(`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.WeightedQuiver`: directed pseudograph equipped with positive integer
  arc lengths and comb counts bounded by arc length.
- `Papers.arxiv_2209_01377.FirstReturnCycle`,
  `Papers.arxiv_2209_01377.closedWalkEquivOptionFirstReturn`,
  `Papers.arxiv_2209_01377.closedWalkEquivListFirstReturn`: first-return cycles at a base
  vertex and unique decomposition of closed walks into lists of first-return cycles.
- `Papers.arxiv_2209_01377.walkCountZ`, `Papers.arxiv_2209_01377.walkCombsCountZ`,
  `Papers.arxiv_2209_01377.walkCountZ_eq_sum_firstReturn`,
  `Papers.arxiv_2209_01377.walkCombsCountZ_eq_sum_firstReturn`: closed-walk counts and
  conditioning recurrences over first-return cycles.
- `Papers.arxiv_2209_01377.SubVertex`, `Papers.arxiv_2209_01377.WeightedQuiver.subquiver`,
  `Papers.arxiv_2209_01377.WithoutLoopVertex`,
  `Papers.arxiv_2209_01377.WeightedQuiver.withoutLoop`: induced finite subquivers and
  single-loop deletion.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 5, Section 6 (`\label{s:idn}`, Theorem `\label{T:CN}`), and
    Appendix (Theorem `\label{T:PCN}`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Weighted Directed Pseudographs -/

/-- A weighted directed pseudograph on vertex type `V`, assigning a positive integer length and
a comb count (at most the length) to each directed arc. -/
structure WeightedQuiver (V : Type*) [Quiver V] where
  /-- Length (tile count or cell count) of a directed arc. -/
  len : ∀ {u v : V}, (u ⟶ v) → ℕ
  /-- Number of combs carried by a directed arc. -/
  combs : ∀ {u v : V}, (u ⟶ v) → ℕ
  /-- Every arc has strictly positive length. -/
  len_pos : ∀ {u v : V} (e : u ⟶ v), 0 < len e
  /-- Every arc carries at most as many combs as its length. -/
  combs_le_len : ∀ {u v : V} (e : u ⟶ v), combs e ≤ len e

namespace WeightedQuiver

/-- Total length of a directed walk in a weighted pseudograph. -/
def pathLen {V : Type*} [Quiver V] (G : WeightedQuiver V) {u : V} :
    ∀ {v : V}, Quiver.Path u v → ℕ
  | _, .nil => 0
  | _, .cons p e => pathLen G p + G.len e

/-- Unfolding lemma for `WeightedQuiver.pathLen`. -/
theorem pathLen_def {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v : V}
    (p : Quiver.Path u v) :
    G.pathLen p = match p with | .nil => 0 | .cons q e => G.pathLen q + G.len e := by
  cases p <;> rfl

@[simp] theorem pathLen_nil {V : Type*} [Quiver V] (G : WeightedQuiver V) (u : V) :
    G.pathLen (.nil : Quiver.Path u u) = 0 := rfl

@[simp] theorem pathLen_cons {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v w : V}
    (p : Quiver.Path u v) (e : v ⟶ w) : G.pathLen (p.cons e) = G.pathLen p + G.len e := rfl

@[simp] theorem pathLen_toPath {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v : V}
    (e : u ⟶ v) : G.pathLen e.toPath = G.len e := Nat.zero_add (G.len e)

@[simp] theorem pathLen_comp {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    G.pathLen (p.comp q) = G.pathLen p + G.pathLen q := by
  induction q with
  | nil => rfl
  | cons q e ih => rw [Quiver.Path.comp_cons, pathLen_cons, pathLen_cons, ih, Nat.add_assoc]

/-- Total number of combs along a directed walk in a weighted pseudograph. -/
def pathCombs {V : Type*} [Quiver V] (G : WeightedQuiver V) {u : V} :
    ∀ {v : V}, Quiver.Path u v → ℕ
  | _, .nil => 0
  | _, .cons p e => pathCombs G p + G.combs e

/-- Unfolding lemma for `WeightedQuiver.pathCombs`. -/
theorem pathCombs_def {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v : V}
    (p : Quiver.Path u v) :
    G.pathCombs p = match p with | .nil => 0 | .cons q e => G.pathCombs q + G.combs e := by
  cases p <;> rfl

@[simp] theorem pathCombs_nil {V : Type*} [Quiver V] (G : WeightedQuiver V) (u : V) :
    G.pathCombs (.nil : Quiver.Path u u) = 0 := rfl

@[simp] theorem pathCombs_cons {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v w : V}
    (p : Quiver.Path u v) (e : v ⟶ w) : G.pathCombs (p.cons e) = G.pathCombs p + G.combs e := rfl

@[simp] theorem pathCombs_toPath {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v : V}
    (e : u ⟶ v) : G.pathCombs e.toPath = G.combs e := Nat.zero_add (G.combs e)

@[simp] theorem pathCombs_comp {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v w : V}
    (p : Quiver.Path u v) (q : Quiver.Path v w) :
    G.pathCombs (p.comp q) = G.pathCombs p + G.pathCombs q := by
  induction q with
  | nil => rfl
  | cons q e ih => rw [Quiver.Path.comp_cons, pathCombs_cons, pathCombs_cons, ih, Nat.add_assoc]

/-- The edge count of a walk is bounded above by its weighted length. -/
theorem length_le_pathLen {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v : V}
    (p : Quiver.Path u v) : p.length ≤ G.pathLen p := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih => have hpos := G.len_pos e; rw [Quiver.Path.length_cons, pathLen_cons]; omega

/-- The comb count of a walk is bounded above by its weighted length. -/
theorem pathCombs_le_pathLen {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v : V}
    (p : Quiver.Path u v) : G.pathCombs p ≤ G.pathLen p := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih => have hle := G.combs_le_len e; rw [pathCombs_cons, pathLen_cons]; omega

/-- Every nonempty walk has strictly positive weighted length. -/
theorem pathLen_pos_of_length_pos {V : Type*} [Quiver V] (G : WeightedQuiver V) {u v : V}
    {p : Quiver.Path u v} (hp : 0 < p.length) : 0 < G.pathLen p :=
  lt_of_lt_of_le hp (G.length_le_pathLen p)

/-- A closed walk of weighted length zero must be empty. -/
theorem eq_nil_of_pathLen_eq_zero {V : Type*} [Quiver V] (G : WeightedQuiver V) {u : V}
    {p : Quiver.Path u u} (hp : G.pathLen p = 0) : p = .nil :=
  Quiver.Path.eq_nil_of_length_zero p (by have := G.length_le_pathLen p; omega)

end WeightedQuiver

/-- Alias for `WeightedQuiver.pathLen`. -/
abbrev pathLen := @WeightedQuiver.pathLen

/-- Alias for `WeightedQuiver.pathCombs`. -/
abbrev pathCombs := @WeightedQuiver.pathCombs

/-! ### Path Vertex and First-Return Cycle Decompositions -/

/-- Vertices of a single edge followed by a path. -/
theorem vertices_toPath_comp {V : Type*} [Quiver V] {a b c : V}
    (e : a ⟶ b) (q : Quiver.Path b c) : (e.toPath.comp q).vertices = a :: q.vertices := by
  rw [Quiver.Path.vertices_comp]; rfl

/-- A closed walk whose prefix `vertices.dropLast` avoids `a` must be empty. -/
theorem eq_nil_of_notMem_dropLast {V : Type*} [Quiver V] {a : V}
    (q : Quiver.Path a a) (hq : a ∉ q.vertices.dropLast) : q = .nil := by
  cases hlen : q.length with
  | zero => exact Quiver.Path.eq_nil_of_length_zero q hlen
  | succ k =>
    obtain ⟨w, e, q', _, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ q hlen
    rw [vertices_toPath_comp,
      List.dropLast_cons_of_ne_nil (Quiver.Path.vertices_ne_nil q')] at hq
    exact absurd List.mem_cons_self hq

/-- Any path of positive length splits at its first edge. -/
theorem exists_firstEdge_of_pos {V : Type*} [Quiver V] {u v : V}
    (q : Quiver.Path u v) (hq : 0 < q.length) :
    ∃ (w : V) (e : u ⟶ w) (q' : Quiver.Path w v), q = e.toPath.comp q' := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
  obtain ⟨w, e, q', _, hq_eq⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ q hk
  exact ⟨w, e, q', hq_eq⟩

/-- Any path between distinct vertices splits at its first edge. -/
theorem exists_firstEdge_of_ne {V : Type*} [Quiver V] {u v : V} (hne : u ≠ v)
    (q : Quiver.Path u v) :
    ∃ (w : V) (e : u ⟶ w) (q' : Quiver.Path w v), q = e.toPath.comp q' := by
  have hpos : 0 < q.length := by
    by_contra h0
    have hzero : q.length = 0 := by omega
    obtain rfl := Quiver.Path.eq_of_length_zero q hzero
    exact hne rfl
  exact exists_firstEdge_of_pos q hpos

/-- Splitting a path at its first visit to a vertex `x ∈ q.vertices`. -/
theorem exists_eq_comp_and_notMem_dropLast {V : Type*} [Quiver V] {u v : V}
    (q : Quiver.Path u v) {x : V} (hx : x ∈ q.vertices) :
    ∃ (p₁ : Quiver.Path u x) (q₂ : Quiver.Path x v),
      q = p₁.comp q₂ ∧ x ∉ p₁.vertices.dropLast := by
  classical
  induction hlen : q.length using Nat.strong_induction_on generalizing u q with
  | ind n ih =>
    rcases eq_or_ne u x with rfl | hne
    · exact ⟨.nil, q, (Quiver.Path.nil_comp q).symm, by simp⟩
    · have hpos : 0 < q.length := by
        by_contra h0
        have hzero : q.length = 0 := by omega
        obtain rfl := Quiver.Path.eq_of_length_zero q hzero
        obtain rfl := Quiver.Path.eq_nil_of_length_zero q hzero
        simp at hx
        exact hne hx.symm
      obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_pos q hpos
      have hx' : x ∈ q'.vertices := by
        rw [vertices_toPath_comp, List.mem_cons] at hx
        exact hx.resolve_left hne.symm
      have hlt : q'.length < n := by
        rw [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hlen; omega
      obtain ⟨p₁', q₂, rfl, hnot⟩ := ih q'.length hlt q' hx' rfl
      refine ⟨e.toPath.comp p₁', q₂, (Quiver.Path.comp_assoc _ _ _).symm, ?_⟩
      rw [vertices_toPath_comp,
        List.dropLast_cons_of_ne_nil (Quiver.Path.vertices_ne_nil p₁'), List.mem_cons, not_or]
      exact ⟨hne.symm, hnot⟩

private lemma eq_of_comp_eq_of_length_eq {V : Type*} [Quiver V] {a b₁ b₂ c : V}
    {p₁ : Quiver.Path a b₁} {p₂ : Quiver.Path a b₂}
    {q₁ : Quiver.Path b₁ c} {q₂ : Quiver.Path b₂ c}
    (hp : p₁.length = p₂.length) (h : p₁.comp q₁ = p₂.comp q₂) : b₁ = b₂ := by
  have hlen : p₁.length + q₁.length = p₂.length + q₂.length := by
    simpa [Quiver.Path.length_comp] using congrArg Quiver.Path.length h
  have hq : q₁.length = q₂.length := by omega
  clear hlen
  revert hp hq
  induction q₁ generalizing b₂ p₂ with
  | nil =>
    intro hp hq
    cases q₂ with
    | nil => rfl
    | cons _ _ => simp at hq
  | @cons d₁ c₁ q₁' e₁ ih =>
    intro hp hq
    cases q₂ with
    | nil => simp at hq
    | @cons d₂ c₂ q₂' e₂ =>
      simp only [Quiver.Path.comp_cons] at h
      obtain rfl := Quiver.Path.obj_eq_of_cons_eq_cons h
      have hq' : q₁'.length = q₂'.length := Nat.succ.inj hq
      exact ih (eq_of_heq (Quiver.Path.heq_of_cons_eq_cons h)) hp hq'

private lemma length_le_of_comp_notMem_dropLast {V : Type*} [Quiver V] {u v x : V}
    {p₁ p₂ : Quiver.Path u x} {q₁ q₂ : Quiver.Path x v}
    (hp₁ : x ∉ p₁.vertices.dropLast) (h : p₁.comp q₁ = p₂.comp q₂) :
    p₁.length ≤ p₂.length := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, r₁, r₂, hp₁_eq, hr₁⟩ :=
    p₁.exists_eq_comp_of_le_length (by omega : p₂.length ≤ p₁.length)
  have hlen_tot : p₁.length + q₁.length = p₂.length + q₂.length := by
    simpa [Quiver.Path.length_comp] using congrArg Quiver.Path.length h
  have hr₂q₁ : (r₂.comp q₁).length = q₂.length := by
    have hp := congrArg Quiver.Path.length hp₁_eq
    rw [Quiver.Path.length_comp] at hp ⊢
    omega
  rw [hp₁_eq, Quiver.Path.comp_assoc] at h
  rcases eq_of_comp_eq_of_length_eq hr₁ h with rfl
  obtain ⟨rfl, _⟩ := (Quiver.Path.comp_inj hr₂q₁).mp h
  have hr₂_pos : 0 < r₂.length := by
    have hlen := congrArg Quiver.Path.length hp₁_eq
    rw [Quiver.Path.length_comp] at hlen
    omega
  obtain ⟨w, e, r₂', rfl⟩ := exists_firstEdge_of_pos r₂ hr₂_pos
  have hmem : y ∈ p₁.vertices.dropLast := by
    rw [hp₁_eq, Quiver.Path.vertices_comp, vertices_toPath_comp,
      List.dropLast_append_of_ne_nil (List.cons_ne_nil y _),
      List.dropLast_cons_of_ne_nil (Quiver.Path.vertices_ne_nil r₂')]
    exact List.mem_append_right _ List.mem_cons_self
  exact hp₁ hmem

/-- Uniqueness of path splitting at the first visit to `x`. -/
theorem comp_inj_of_notMem_dropLast {V : Type*} [Quiver V] {u v x : V}
    {p₁ p₂ : Quiver.Path u x} {q₁ q₂ : Quiver.Path x v}
    (hp₁ : x ∉ p₁.vertices.dropLast) (hp₂ : x ∉ p₂.vertices.dropLast)
    (h : p₁.comp q₁ = p₂.comp q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hp_len : p₁.length = p₂.length :=
    le_antisymm (length_le_of_comp_notMem_dropLast hp₁ h)
      (length_le_of_comp_notMem_dropLast hp₂ h.symm)
  have hq_len : q₁.length = q₂.length := by
    have hlen := congrArg Quiver.Path.length h
    rw [Quiver.Path.length_comp, Quiver.Path.length_comp] at hlen
    omega
  exact (Quiver.Path.comp_inj hq_len).mp h

private lemma length_le_of_comp_notMem_tail {V : Type*} [Quiver V] {u v x : V}
    {p₁ p₂ : Quiver.Path u x} {q₁ q₂ : Quiver.Path x v}
    (hq₁ : x ∉ q₁.vertices.tail) (h : p₁.comp q₁ = p₂.comp q₂) :
    p₂.length ≤ p₁.length := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨y, r₁, r₂, hp₂_eq, hr₁⟩ :=
    p₂.exists_eq_comp_of_le_length (by omega : p₁.length ≤ p₂.length)
  have hlen_tot : p₁.length + q₁.length = p₂.length + q₂.length := by
    simpa [Quiver.Path.length_comp] using congrArg Quiver.Path.length h
  have hq₁r₂ : q₁.length = (r₂.comp q₂).length := by
    have hp := congrArg Quiver.Path.length hp₂_eq
    rw [Quiver.Path.length_comp] at hp ⊢
    omega
  rw [hp₂_eq, Quiver.Path.comp_assoc] at h
  rcases eq_of_comp_eq_of_length_eq hr₁ h.symm with rfl
  obtain ⟨rfl, hq_eq⟩ := (Quiver.Path.comp_inj hq₁r₂).mp h
  have hr₂_pos : 0 < r₂.length := by
    have hlen := congrArg Quiver.Path.length hp₂_eq
    rw [Quiver.Path.length_comp] at hlen
    omega
  obtain ⟨w, e, r₂', rfl⟩ := exists_firstEdge_of_pos r₂ hr₂_pos
  have hq₁_eq : q₁ = e.toPath.comp (r₂'.comp q₂) := by
    rw [← Quiver.Path.comp_assoc]; exact hq_eq
  have hmem : y ∈ q₁.vertices.tail := by
    rw [hq₁_eq, vertices_toPath_comp, List.tail_cons, Quiver.Path.vertices_comp]
    exact List.mem_append_right _ (Quiver.Path.start_mem_vertices q₂)
  exact hq₁ hmem

/-- Uniqueness of path splitting at the last visit to `x`. -/
theorem comp_inj_of_notMem_tail {V : Type*} [Quiver V] {u v x : V}
    {p₁ p₂ : Quiver.Path u x} {q₁ q₂ : Quiver.Path x v}
    (hq₁ : x ∉ q₁.vertices.tail) (hq₂ : x ∉ q₂.vertices.tail)
    (h : p₁.comp q₁ = p₂.comp q₂) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hp_len : p₁.length = p₂.length :=
    le_antisymm (length_le_of_comp_notMem_tail hq₂ h.symm)
      (length_le_of_comp_notMem_tail hq₁ h)
  have hq_len : q₁.length = q₂.length := by
    have hlen := congrArg Quiver.Path.length h
    rw [Quiver.Path.length_comp, Quiver.Path.length_comp] at hlen
    omega
  exact (Quiver.Path.comp_inj hq_len).mp h

/-- A first-return cycle (metatile) based at `v₀`: a nonempty closed walk from `v₀` to `v₀`
whose internal vertices never revisit `v₀`. -/
abbrev FirstReturnCycle {V : Type*} [Quiver V] (v₀ : V) : Type _ :=
  { c : Quiver.Path v₀ v₀ // 0 < c.length ∧ v₀ ∉ c.vertices.tail.dropLast }

/-- Unfolding lemma for `FirstReturnCycle`. -/
theorem firstReturnCycle_def {V : Type*} [Quiver V] (v₀ : V) :
    FirstReturnCycle v₀ =
      { c : Quiver.Path v₀ v₀ // 0 < c.length ∧ v₀ ∉ c.vertices.tail.dropLast } := rfl

namespace FirstReturnCycle

variable {V : Type*} [Quiver V] {v₀ : V}

theorem length_pos (c : FirstReturnCycle v₀) : 0 < c.1.length := c.2.1
theorem notMem_internal (c : FirstReturnCycle v₀) : v₀ ∉ c.1.vertices.tail.dropLast := c.2.2
theorem pathLen_pos (G : WeightedQuiver V) (c : FirstReturnCycle v₀) : 0 < G.pathLen c.1 :=
  G.pathLen_pos_of_length_pos c.2.1
theorem length_le_pathLen (G : WeightedQuiver V) (c : FirstReturnCycle v₀) :
    c.1.length ≤ G.pathLen c.1 := G.length_le_pathLen c.1

end FirstReturnCycle

private lemma vertices_cons_tail_dropLast {V : Type*} [Quiver V] {a b c : V}
    (q : Quiver.Path a b) (e : b ⟶ c) : (q.cons e).vertices.tail.dropLast = q.vertices.tail := by
  cases q with
  | nil => rfl
  | cons q' e' =>
    simp only [Quiver.Path.vertices_cons, List.concat_eq_append]
    rw [List.tail_append_of_ne_nil (by simp), List.dropLast_concat]

private lemma length_le_of_comp_firstReturn_eq {V : Type*} [Quiver V]
    {v₀ : V} {p₁ p₂ : Quiver.Path v₀ v₀} {c₁ c₂ : FirstReturnCycle v₀}
    (h : p₁.comp c₁.1 = p₂.comp c₂.1) : c₁.1.length ≤ c₂.1.length := by
  by_contra hlt
  rw [not_le] at hlt
  have hlen : p₁.length + c₁.1.length = p₂.length + c₂.1.length := by
    simpa [Quiver.Path.length_comp] using congrArg Quiver.Path.length h
  obtain ⟨y, r₁, r₂, hp₂_eq, hr₁⟩ :=
    p₂.exists_eq_comp_of_le_length (by omega : p₁.length ≤ p₂.length)
  have hc₁r₂ : c₁.1.length = (r₂.comp c₂.1).length := by
    have hp := congrArg Quiver.Path.length hp₂_eq
    rw [Quiver.Path.length_comp] at hp ⊢
    omega
  rw [hp₂_eq, Quiver.Path.comp_assoc] at h
  rcases eq_of_comp_eq_of_length_eq hr₁ h.symm with rfl
  obtain ⟨rfl, hc_eq⟩ := (Quiver.Path.comp_inj hc₁r₂).mp h
  have hr₂_pos : 0 < r₂.length := by
    have hp := congrArg Quiver.Path.length hp₂_eq
    rw [Quiver.Path.length_comp] at hp
    omega
  obtain ⟨w, e, r₂', rfl⟩ := exists_firstEdge_of_pos r₂ hr₂_pos
  have hc₁_eq : c₁.1 = e.toPath.comp (r₂'.comp c₂.1) := by
    rw [← Quiver.Path.comp_assoc]; exact hc_eq
  have hmem : y ∈ c₁.1.vertices.tail.dropLast := by
    obtain ⟨w₂, e₂, q₂', hq₂'⟩ := exists_firstEdge_of_pos c₂.1 c₂.length_pos
    rw [hc₁_eq, vertices_toPath_comp, List.tail_cons, Quiver.Path.vertices_comp,
      List.dropLast_append_of_ne_nil (Quiver.Path.vertices_ne_nil c₂.1), hq₂',
      vertices_toPath_comp, List.dropLast_cons_of_ne_nil (Quiver.Path.vertices_ne_nil q₂')]
    exact List.mem_append_right _ List.mem_cons_self
  exact c₁.notMem_internal hmem

private lemma comp_firstReturn_inj {V : Type*} [Quiver V] {v₀ : V}
    {p₁ p₂ : Quiver.Path v₀ v₀} {c₁ c₂ : FirstReturnCycle v₀}
    (h : p₁.comp c₁.1 = p₂.comp c₂.1) : p₁ = p₂ ∧ c₁ = c₂ := by
  have hlen : c₁.1.length = c₂.1.length :=
    le_antisymm (length_le_of_comp_firstReturn_eq h) (length_le_of_comp_firstReturn_eq h.symm)
  obtain ⟨hp, hc⟩ := (Quiver.Path.comp_inj hlen).mp h
  exact ⟨hp, Subtype.ext hc⟩

namespace WeightedQuiver

/-- Existence of the final first-return cycle decomposition for a nonempty closed walk. -/
theorem exists_splitLastFirstReturn {V : Type*} [Quiver V]
    {v₀ : V} (p : Quiver.Path v₀ v₀) (hp : 0 < p.length) :
    ∃ (p₁ : Quiver.Path v₀ v₀) (c : FirstReturnCycle v₀), p = p₁.comp c.1 := by
  obtain ⟨u, q, e, rfl⟩ := (Quiver.Path.length_ne_zero_iff_eq_cons p).mp hp.ne'
  obtain ⟨p₁, q₂, hq, hnot⟩ :=
    q.exists_eq_comp_and_notMem_tail_of_mem_vertices (Quiver.Path.start_mem_vertices q)
  exact ⟨p₁, ⟨q₂.cons e, Nat.succ_pos _, vertices_cons_tail_dropLast q₂ e ▸ hnot⟩,
    hq ▸ Quiver.Path.comp_cons p₁ q₂ e⟩

/-- Chosen final first-return cycle decomposition of a nonempty closed walk. -/
noncomputable def splitLastFirstReturn {V : Type*} [Quiver V]
    {v₀ : V} (p : Quiver.Path v₀ v₀) (hp : 0 < p.length) :
    { x : Quiver.Path v₀ v₀ × FirstReturnCycle v₀ // p = x.1.comp x.2.1 } :=
  let hex := exists_splitLastFirstReturn p hp
  ⟨(Exists.choose hex, Exists.choose (Exists.choose_spec hex)),
    Exists.choose_spec (Exists.choose_spec hex)⟩

theorem splitLastFirstReturn_length_lt {V : Type*} [Quiver V]
    {v₀ : V} (p : Quiver.Path v₀ v₀) (hp : 0 < p.length) :
    (splitLastFirstReturn p hp).1.1.length < p.length := by
  have hcpos := (splitLastFirstReturn p hp).1.2.length_pos
  have hlen : p.length =
      (splitLastFirstReturn p hp).1.1.length + (splitLastFirstReturn p hp).1.2.1.length := by
    simpa [Quiver.Path.length_comp] using
      congrArg Quiver.Path.length (splitLastFirstReturn p hp).2
  omega

end WeightedQuiver

/-- Splitting a closed walk at its final return to `v₀`: either the walk is empty (`none`) or it
decomposes uniquely as `p₁.comp c` with `c` a first-return cycle. -/
noncomputable def closedWalkEquivOptionFirstReturn {V : Type*} [Quiver V] (v₀ : V) :
    Quiver.Path v₀ v₀ ≃ Option (Quiver.Path v₀ v₀ × FirstReturnCycle v₀) where
  toFun p := if hp : 0 < p.length then some (WeightedQuiver.splitLastFirstReturn p hp).1 else none
  invFun
    | none => .nil
    | some (p₁, c) => p₁.comp c.1
  left_inv p := by
    dsimp only; split_ifs with hp
    · exact (WeightedQuiver.splitLastFirstReturn p hp).2.symm
    · exact (Quiver.Path.eq_nil_of_length_zero p (by omega)).symm
  right_inv x := by
    rcases x with _ | ⟨p₁, c⟩
    · simp
    · have hpos : 0 < (p₁.comp c.1).length := by
        rw [Quiver.Path.length_comp]; have := c.length_pos; omega
      dsimp only; split_ifs
      obtain ⟨hp₁, hc⟩ := comp_firstReturn_inj
        (WeightedQuiver.splitLastFirstReturn (p₁.comp c.1) hpos).2.symm
      exact congrArg some (Prod.ext hp₁ hc)

@[simp] theorem closedWalkEquivOptionFirstReturn_nil {V : Type*} [Quiver V] (v₀ : V) :
    closedWalkEquivOptionFirstReturn v₀ .nil = none := by
  simp [closedWalkEquivOptionFirstReturn]

@[simp] theorem closedWalkEquivOptionFirstReturn_comp {V : Type*} [Quiver V] (v₀ : V)
    (p : Quiver.Path v₀ v₀) (c : FirstReturnCycle v₀) :
    closedWalkEquivOptionFirstReturn v₀ (p.comp c.1) = some (p, c) :=
  (closedWalkEquivOptionFirstReturn v₀).right_inv (some (p, c))

@[simp] theorem closedWalkEquivOptionFirstReturn_symm_none {V : Type*} [Quiver V] (v₀ : V) :
    (closedWalkEquivOptionFirstReturn v₀).symm none = .nil := rfl

@[simp] theorem closedWalkEquivOptionFirstReturn_symm_some {V : Type*} [Quiver V] (v₀ : V)
    (p : Quiver.Path v₀ v₀) (c : FirstReturnCycle v₀) :
    (closedWalkEquivOptionFirstReturn v₀).symm (some (p, c)) = p.comp c.1 := rfl

@[simp] theorem closedWalkEquivOptionFirstReturn_eq_none_iff {V : Type*} [Quiver V] (v₀ : V)
    (p : Quiver.Path v₀ v₀) :
    closedWalkEquivOptionFirstReturn v₀ p = none ↔ p = .nil := by
  rw [← (closedWalkEquivOptionFirstReturn v₀).eq_symm_apply,
    closedWalkEquivOptionFirstReturn_symm_none]

@[simp] theorem closedWalkEquivOptionFirstReturn_eq_some_iff {V : Type*} [Quiver V] (v₀ : V)
    (p p₁ : Quiver.Path v₀ v₀) (c : FirstReturnCycle v₀) :
    closedWalkEquivOptionFirstReturn v₀ p = some (p₁, c) ↔ p = p₁.comp c.1 := by
  rw [← (closedWalkEquivOptionFirstReturn v₀).eq_symm_apply,
    closedWalkEquivOptionFirstReturn_symm_some]

namespace WeightedQuiver

/-- Recursively splits a closed walk into a list of first-return cycles. -/
noncomputable def walkToListFirstReturn {V : Type*} [Quiver V]
    (v₀ : V) (p : Quiver.Path v₀ v₀) : List (FirstReturnCycle v₀) :=
  if hp : 0 < p.length then
    have _hlt : (splitLastFirstReturn p hp).1.1.length < p.length :=
      splitLastFirstReturn_length_lt p hp
    walkToListFirstReturn v₀ (splitLastFirstReturn p hp).1.1 ++
      [(splitLastFirstReturn p hp).1.2]
  else []
termination_by p.length

theorem walkToListFirstReturn_nil {V : Type*} [Quiver V] (v₀ : V) :
    walkToListFirstReturn v₀ .nil = [] := by
  rw [walkToListFirstReturn.eq_def]; simp

theorem walkToListFirstReturn_comp {V : Type*} [Quiver V]
    (v₀ : V) (p : Quiver.Path v₀ v₀) (c : FirstReturnCycle v₀) :
    walkToListFirstReturn v₀ (p.comp c.1) = walkToListFirstReturn v₀ p ++ [c] := by
  have hpos : 0 < (p.comp c.1).length := by
    rw [Quiver.Path.length_comp]; have := c.length_pos; omega
  rw [walkToListFirstReturn.eq_def]; split_ifs; dsimp only
  obtain ⟨hp', hc⟩ := comp_firstReturn_inj (splitLastFirstReturn (p.comp c.1) hpos).2.symm
  rw [hp', hc]

/-- Concatenates a list of first-return cycles into a closed walk. -/
def listFirstReturnToWalk {V : Type*} [Quiver V]
    (v₀ : V) : List (FirstReturnCycle v₀) → Quiver.Path v₀ v₀
  | [] => .nil
  | c :: cs => c.1.comp (listFirstReturnToWalk v₀ cs)

/-- Unfolding lemma for `listFirstReturnToWalk`. -/
theorem listFirstReturnToWalk_def {V : Type*} [Quiver V] (v₀ : V)
    (L : List (FirstReturnCycle v₀)) :
    listFirstReturnToWalk v₀ L =
      match L with | [] => .nil | c :: cs => c.1.comp (listFirstReturnToWalk v₀ cs) := by
  cases L <;> rfl

@[simp] theorem listFirstReturnToWalk_nil {V : Type*} [Quiver V] (v₀ : V) :
    listFirstReturnToWalk v₀ [] = .nil := rfl

@[simp] theorem listFirstReturnToWalk_cons {V : Type*} [Quiver V] (v₀ : V)
    (c : FirstReturnCycle v₀) (cs : List (FirstReturnCycle v₀)) :
    listFirstReturnToWalk v₀ (c :: cs) = c.1.comp (listFirstReturnToWalk v₀ cs) := rfl

theorem listFirstReturnToWalk_append_singleton {V : Type*} [Quiver V] (v₀ : V)
    (cs : List (FirstReturnCycle v₀)) (c : FirstReturnCycle v₀) :
    listFirstReturnToWalk v₀ (cs ++ [c]) = (listFirstReturnToWalk v₀ cs).comp c.1 := by
  induction cs with
  | nil => simp
  | cons c₀ cs ih => simp only [List.cons_append, listFirstReturnToWalk_cons, ih,
      Quiver.Path.comp_assoc]

end WeightedQuiver

/-- Canonical bijection between closed walks at `v₀` and lists of first-return cycles at `v₀`. -/
noncomputable def closedWalkEquivListFirstReturn {V : Type*} [Quiver V] (v₀ : V) :
    Quiver.Path v₀ v₀ ≃ List (FirstReturnCycle v₀) where
  toFun := WeightedQuiver.walkToListFirstReturn v₀
  invFun := WeightedQuiver.listFirstReturnToWalk v₀
  left_inv p := by
    induction hlen : p.length using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      by_cases hp : 0 < p.length
      · rw [WeightedQuiver.walkToListFirstReturn.eq_def]; split_ifs; dsimp only
        have hlt : (WeightedQuiver.splitLastFirstReturn p hp).1.1.length < n :=
          hlen ▸ WeightedQuiver.splitLastFirstReturn_length_lt p hp
        rw [WeightedQuiver.listFirstReturnToWalk_append_singleton, ih _ hlt _ rfl]
        exact (WeightedQuiver.splitLastFirstReturn p hp).2.symm
      · have hzero : p.length = 0 := by omega
        obtain rfl := Quiver.Path.eq_nil_of_length_zero p hzero
        rw [WeightedQuiver.walkToListFirstReturn_nil, WeightedQuiver.listFirstReturnToWalk_nil]
  right_inv cs := by
    induction cs using List.reverseRecOn with
    | nil => rw [WeightedQuiver.listFirstReturnToWalk_nil,
        WeightedQuiver.walkToListFirstReturn_nil]
    | append_singleton cs c ih =>
      rw [WeightedQuiver.listFirstReturnToWalk_append_singleton,
        WeightedQuiver.walkToListFirstReturn_comp, ih]

@[simp] theorem closedWalkEquivListFirstReturn_nil {V : Type*} [Quiver V] (v₀ : V) :
    closedWalkEquivListFirstReturn v₀ .nil = [] :=
  WeightedQuiver.walkToListFirstReturn_nil v₀

@[simp] theorem closedWalkEquivListFirstReturn_symm_nil {V : Type*} [Quiver V] (v₀ : V) :
    (closedWalkEquivListFirstReturn v₀).symm [] = .nil := rfl

@[simp] theorem closedWalkEquivListFirstReturn_symm_cons {V : Type*} [Quiver V] (v₀ : V)
    (c : FirstReturnCycle v₀) (cs : List (FirstReturnCycle v₀)) :
    (closedWalkEquivListFirstReturn v₀).symm (c :: cs) =
      c.1.comp ((closedWalkEquivListFirstReturn v₀).symm cs) := rfl

/-- `closedWalkEquivListFirstReturn.symm` preserves weighted path length. -/
@[simp] theorem pathLen_closedWalkEquivListFirstReturn_symm {V : Type*} [Quiver V]
    (G : WeightedQuiver V) (v₀ : V) (cs : List (FirstReturnCycle v₀)) :
    G.pathLen ((closedWalkEquivListFirstReturn v₀).symm cs) =
      (cs.map fun c ↦ G.pathLen c.1).sum := by
  induction cs <;> simp [*]

/-- `closedWalkEquivListFirstReturn.symm` preserves comb count. -/
@[simp] theorem pathCombs_closedWalkEquivListFirstReturn_symm {V : Type*} [Quiver V]
    (G : WeightedQuiver V) (v₀ : V) (cs : List (FirstReturnCycle v₀)) :
    G.pathCombs ((closedWalkEquivListFirstReturn v₀).symm cs) =
      (cs.map fun c ↦ G.pathCombs c.1).sum := by
  induction cs <;> simp [*]

/-- `closedWalkEquivListFirstReturn` preserves weighted path length. -/
theorem pathLen_closedWalkEquivListFirstReturn {V : Type*} [Quiver V]
    (G : WeightedQuiver V) (v₀ : V) (p : Quiver.Path v₀ v₀) :
    ((closedWalkEquivListFirstReturn v₀ p).map fun c ↦ G.pathLen c.1).sum = G.pathLen p := by
  have h := pathLen_closedWalkEquivListFirstReturn_symm G v₀ (closedWalkEquivListFirstReturn v₀ p)
  simpa using h.symm

/-- `closedWalkEquivListFirstReturn` preserves comb count. -/
theorem pathCombs_closedWalkEquivListFirstReturn {V : Type*} [Quiver V]
    (G : WeightedQuiver V) (v₀ : V) (p : Quiver.Path v₀ v₀) :
    ((closedWalkEquivListFirstReturn v₀ p).map fun c ↦ G.pathCombs c.1).sum =
      G.pathCombs p := by
  have h := pathCombs_closedWalkEquivListFirstReturn_symm G v₀
    (closedWalkEquivListFirstReturn v₀ p)
  simpa using h.symm

/-! ### Closed-Walk Counting and Conditioning Identities -/

/-- Explicit finite set of all directed paths from `u` to `v` of edge length at most `n`. -/
def boundedPathsFinset {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (u : V) : ℕ → ∀ v : V, Finset (Quiver.Path u v)
  | 0, v => if h : u = v then by subst h; exact {Quiver.Path.nil} else ∅
  | n + 1, v =>
    boundedPathsFinset u n v ∪
      (Finset.univ : Finset V).biUnion fun w ↦
        (boundedPathsFinset u n w).biUnion fun p ↦
          (Finset.univ : Finset (w ⟶ v)).image fun e ↦ p.cons e

/-- Membership in `boundedPathsFinset u n v` characterizes paths of edge length at most `n`. -/
@[simp] theorem mem_boundedPathsFinset_iff {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    {u v : V} {n : ℕ} {p : Quiver.Path u v} :
    p ∈ boundedPathsFinset u n v ↔ p.length ≤ n := by
  induction n generalizing v p with
  | zero =>
    cases p with
    | nil =>
      rw [boundedPathsFinset]; split_ifs with h
      · simp
      · exact absurd rfl h
    | cons q e =>
      rw [boundedPathsFinset]; split_ifs with h
      · subst h; simp [Quiver.Path.cons_ne_nil]
      · simp
  | succ n ih =>
    rw [boundedPathsFinset, Finset.mem_union]
    cases p with
    | nil => exact ⟨fun _ ↦ Nat.zero_le _, fun _ ↦ Or.inl (ih.mpr (Nat.zero_le _))⟩
    | cons q e =>
      simp only [Quiver.Path.length_cons, Nat.add_le_add_iff_right, ih, Finset.mem_biUnion,
        Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro (hq | ⟨w, p, hp, f, hcons⟩)
        · omega
        · obtain ⟨rfl, hq, _⟩ := Quiver.Path.cons.inj hcons; rwa [← eq_of_heq hq]
      · intro hq; exact Or.inr ⟨_, q, hq, e, rfl⟩

/-- Finite set of first-return cycles at `v₀` of weighted length at most `n`. -/
def boundedFirstReturnFinset {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) : Finset (FirstReturnCycle v₀) :=
  ((boundedPathsFinset v₀ n v₀).filter fun p ↦ G.pathLen p ≤ n).filterMap
    (fun p ↦ if h : 0 < p.length ∧ v₀ ∉ p.vertices.tail.dropLast then some ⟨p, h⟩ else none)
    (fun p₁ p₂ c h₁ h₂ ↦ by
      rw [Option.mem_def] at h₁ h₂
      split_ifs at h₁ h₂
      · exact congrArg Subtype.val ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))

@[simp] theorem mem_boundedFirstReturnFinset_iff {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) (c : FirstReturnCycle v₀) :
    c ∈ boundedFirstReturnFinset G v₀ n ↔ G.pathLen c.1 ≤ n := by
  simp only [boundedFirstReturnFinset, Finset.mem_filterMap, Finset.mem_filter,
    mem_boundedPathsFinset_iff]
  constructor
  · rintro ⟨p, ⟨_, hpL⟩, hsome⟩
    split_ifs at hsome
    obtain rfl := Option.some.inj hsome; exact hpL
  · intro hc
    exact ⟨c.1, ⟨le_trans (G.length_le_pathLen c.1) hc, hc⟩, by simp [c.2]⟩

instance instFintypeBoundedFirstReturn {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) :
    Fintype { c : FirstReturnCycle v₀ // G.pathLen c.1 ≤ n } :=
  Fintype.subtype (boundedFirstReturnFinset G v₀ n) (mem_boundedFirstReturnFinset_iff G v₀ n)

/-- Number of closed walks from `v₀` to `v₀` of weighted length `n` (`0` for `n < 0`). -/
def walkCountZ {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℤ) : ℕ :=
  if 0 ≤ n then
    ((boundedPathsFinset v₀ n.toNat v₀).filter fun p ↦ G.pathLen p = n.toNat).card
  else 0

/-- Unfolding lemma for `walkCountZ`. -/
theorem walkCountZ_def {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℤ) :
    walkCountZ G v₀ n = if 0 ≤ n then
      ((boundedPathsFinset v₀ n.toNat v₀).filter fun p ↦ G.pathLen p = n.toNat).card
    else 0 := rfl

@[simp] theorem walkCountZ_ofNat {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℕ) :
    walkCountZ G v₀ n =
      ((boundedPathsFinset v₀ n v₀).filter fun p ↦ G.pathLen p = n).card := by
  rw [walkCountZ, ite_eq_left_iff.mpr (fun h ↦ absurd (Int.natCast_nonneg n) h), Int.toNat_natCast]

@[simp] theorem walkCountZ_of_neg {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) {n : ℤ} (hn : n < 0) : walkCountZ G v₀ n = 0 := by
  simp [walkCountZ, not_le.mpr hn]

private lemma boundedPathsFinset_zero {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)] (v₀ : V) :
    boundedPathsFinset v₀ 0 v₀ = {Quiver.Path.nil} := by
  ext p; simp only [mem_boundedPathsFinset_iff, Finset.mem_singleton]
  exact ⟨fun hp ↦ Quiver.Path.eq_nil_of_length_zero p (Nat.eq_zero_of_le_zero hp),
    fun hp ↦ hp ▸ le_rfl⟩

@[simp] theorem walkCountZ_zero {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) : walkCountZ G v₀ 0 = 1 := by
  change walkCountZ G v₀ ((0 : ℕ) : ℤ) = 1
  rw [walkCountZ_ofNat, boundedPathsFinset_zero, Finset.filter_singleton,
    ite_eq_left_iff.mpr (fun h ↦ absurd (G.pathLen_nil v₀) h), Finset.card_singleton]

/-- Number of closed walks from `v₀` to `v₀` of weighted length `n` and comb count `k`
(`0` when `n < 0` or `k < 0`). -/
def walkCombsCountZ {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then
    ((boundedPathsFinset v₀ n.toNat v₀).filter
      fun p ↦ G.pathLen p = n.toNat ∧ G.pathCombs p = k.toNat).card
  else 0

/-- Unfolding lemma for `walkCombsCountZ`. -/
theorem walkCombsCountZ_def {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n k : ℤ) :
    walkCombsCountZ G v₀ n k = if 0 ≤ n ∧ 0 ≤ k then
      ((boundedPathsFinset v₀ n.toNat v₀).filter
        fun p ↦ G.pathLen p = n.toNat ∧ G.pathCombs p = k.toNat).card
    else 0 := rfl

@[simp] theorem walkCombsCountZ_ofNat {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n k : ℕ) :
    walkCombsCountZ G v₀ n k =
      ((boundedPathsFinset v₀ n v₀).filter
        fun p ↦ G.pathLen p = n ∧ G.pathCombs p = k).card := by
  rw [walkCombsCountZ,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨Int.natCast_nonneg n, Int.natCast_nonneg k⟩ h),
    Int.toNat_natCast, Int.toNat_natCast]

theorem walkCombsCountZ_of_neg_left {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) {n : ℤ} (hn : n < 0) (k : ℤ) :
    walkCombsCountZ G v₀ n k = 0 := by simp [walkCombsCountZ, not_le.mpr hn]

theorem walkCombsCountZ_of_neg_right {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℤ) {k : ℤ} (hk : k < 0) :
    walkCombsCountZ G v₀ n k = 0 := by simp [walkCombsCountZ, not_le.mpr hk]

@[simp] theorem walkCombsCountZ_zero_left {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (k : ℤ) :
    walkCombsCountZ G v₀ 0 k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [walkCombsCountZ_of_neg_right G v₀ 0 hk]; split_ifs <;> omega
  · change walkCombsCountZ G v₀ ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) = 1
    rw [walkCombsCountZ_ofNat, boundedPathsFinset_zero, Finset.filter_singleton,
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨G.pathLen_nil v₀, G.pathCombs_nil v₀⟩ h),
      Finset.card_singleton]
  · lift k to ℕ using hk.le; change walkCombsCountZ G v₀ (0 : ℕ) k = _
    rw [walkCombsCountZ_ofNat, boundedPathsFinset_zero]
    simp only [Finset.filter_singleton, G.pathLen_nil, G.pathCombs_nil, true_and]
    split_ifs <;> simp <;> omega

private lemma card_boundedPaths_filter_eq {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) {n : ℕ} (hn : 0 < n)
    (P : ℕ → Prop) [DecidablePred P] :
    ((boundedPathsFinset v₀ n v₀).filter fun p ↦ G.pathLen p = n ∧ P (G.pathCombs p)).card =
      ∑ c ∈ boundedFirstReturnFinset G v₀ n,
        ((boundedPathsFinset v₀ (n - G.pathLen c.1) v₀).filter
          fun p₁ ↦ G.pathLen p₁ = n - G.pathLen c.1 ∧
            P (G.pathCombs p₁ + G.pathCombs c.1)).card := by
  let fiber : FirstReturnCycle v₀ → Finset (Quiver.Path v₀ v₀) := fun c ↦
    ((boundedPathsFinset v₀ (n - G.pathLen c.1) v₀).filter
      fun p₁ ↦ G.pathLen p₁ = n - G.pathLen c.1 ∧
        P (G.pathCombs p₁ + G.pathCombs c.1)).image (·.comp c.1)
  have hpart : ((boundedPathsFinset v₀ n v₀).filter
      fun p ↦ G.pathLen p = n ∧ P (G.pathCombs p)) =
      (boundedFirstReturnFinset G v₀ n).biUnion fiber := by
    ext p
    simp only [Finset.mem_filter, mem_boundedPathsFinset_iff, Finset.mem_biUnion,
      mem_boundedFirstReturnFinset_iff, fiber, Finset.mem_image]
    constructor
    · rintro ⟨_, hpL, hpP⟩
      have hpos : 0 < p.length := by
        by_contra h0
        have hnil := Quiver.Path.eq_nil_of_length_zero p (by omega)
        rw [hnil, G.pathLen_nil] at hpL; omega
      obtain ⟨p₁, c, rfl⟩ := WeightedQuiver.exists_splitLastFirstReturn p hpos
      rw [G.pathLen_comp] at hpL; rw [G.pathCombs_comp] at hpP
      exact ⟨c, by omega, p₁, ⟨le_trans (G.length_le_pathLen p₁) (by omega), by omega, hpP⟩, rfl⟩
    · rintro ⟨c, hc, p₁, ⟨_, hp₁L, hp₁P⟩, rfl⟩
      have hlen : G.pathLen (p₁.comp c.1) = n := by rw [G.pathLen_comp, hp₁L, Nat.sub_add_cancel hc]
      rw [G.pathCombs_comp]; exact ⟨le_trans (G.length_le_pathLen _) hlen.le, hlen, hp₁P⟩
  rw [hpart, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun c _ ↦
      Finset.card_image_of_injective _ fun p₁ p₂ h ↦ (comp_firstReturn_inj h).1
  · intro c₁ _ c₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂; simp only [fiber, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨q₁, _, rfl⟩; rcases hp₂ with ⟨q₂, _, hcomp⟩
    exact hne (comp_firstReturn_inj hcomp.symm).2

private lemma sum_boundedFirstReturn_of_nonpos {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) {n : ℤ} (_hn : n ≤ 0)
    (f : { c : FirstReturnCycle v₀ // G.pathLen c.1 ≤ n.toNat } → ℕ) :
    (∑ c : { c : FirstReturnCycle v₀ // G.pathLen c.1 ≤ n.toNat }, f c) = 0 :=
  Finset.sum_eq_zero fun c _ ↦ by have := c.1.pathLen_pos G; omega

/-- Conditioning identity for closed-walk counts by the final first-return cycle (metatile). -/
theorem walkCountZ_eq_sum_firstReturn {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n : ℤ) :
    walkCountZ G v₀ n = (if n = 0 then 1 else 0) +
      ∑ c : { c : FirstReturnCycle v₀ // G.pathLen c.1 ≤ n.toNat },
        walkCountZ G v₀ (n - G.pathLen c.1.1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [walkCountZ_of_neg G v₀ hn, sum_boundedFirstReturn_of_nonpos G v₀ hn.le, add_zero]
    split_ifs <;> omega
  · rw [walkCountZ_zero, sum_boundedFirstReturn_of_nonpos G v₀ le_rfl]; simp
  · lift n to ℕ using hn.le
    have hn_pos : 0 < n := by exact_mod_cast hn
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), zero_add, walkCountZ_ofNat]
    have hsum :
        (∑ c : { c : FirstReturnCycle v₀ // G.pathLen c.1 ≤ (n : ℤ).toNat },
          walkCountZ G v₀ ((n : ℤ) - G.pathLen c.1.1)) =
        ∑ c ∈ boundedFirstReturnFinset G v₀ n,
          walkCountZ G v₀ ((n : ℤ) - G.pathLen c.1) := by
      rw [Int.toNat_natCast]
      exact (Finset.sum_subtype (boundedFirstReturnFinset G v₀ n)
        (mem_boundedFirstReturnFinset_iff G v₀ n)
        (fun c ↦ walkCountZ G v₀ ((n : ℤ) - G.pathLen c.1))).symm
    rw [hsum]
    simpa [walkCountZ_ofNat, Int.ofNat_sub] using
      (card_boundedPaths_filter_eq G v₀ hn_pos (fun _ ↦ True)).trans
        (Finset.sum_congr rfl fun c hc ↦ by
          rw [mem_boundedFirstReturnFinset_iff] at hc
          rw [← Int.ofNat_sub hc, walkCountZ_ofNat]; simp)

/-- Conditioning identity for comb-weighted closed-walk counts by the final first-return
cycle (metatile). -/
theorem walkCombsCountZ_eq_sum_firstReturn {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (v₀ : V) (n k : ℤ) :
    walkCombsCountZ G v₀ n k = (if n = 0 ∧ k = 0 then 1 else 0) +
      ∑ c : { c : FirstReturnCycle v₀ // G.pathLen c.1 ≤ n.toNat },
        walkCombsCountZ G v₀ (n - G.pathLen c.1.1) (k - G.pathCombs c.1.1) := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · rw [walkCombsCountZ_of_neg_left G v₀ hn, sum_boundedFirstReturn_of_nonpos G v₀ hn.le, add_zero]
    split_ifs <;> omega
  · rw [walkCombsCountZ_zero_left, sum_boundedFirstReturn_of_nonpos G v₀ le_rfl, add_zero]; simp
  · lift n to ℕ using hn.le
    have hn_pos : 0 < n := by exact_mod_cast hn
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 (by omega)), zero_add]
    have hsum :
        (∑ c : { c : FirstReturnCycle v₀ // G.pathLen c.1 ≤ (n : ℤ).toNat },
          walkCombsCountZ G v₀ ((n : ℤ) - G.pathLen c.1.1) (k - G.pathCombs c.1.1)) =
        ∑ c ∈ boundedFirstReturnFinset G v₀ n,
          walkCombsCountZ G v₀ ((n : ℤ) - G.pathLen c.1) (k - G.pathCombs c.1) := by
      rw [Int.toNat_natCast]
      exact (Finset.sum_subtype (boundedFirstReturnFinset G v₀ n)
        (mem_boundedFirstReturnFinset_iff G v₀ n)
        (fun c ↦ walkCombsCountZ G v₀ ((n : ℤ) - G.pathLen c.1) (k - G.pathCombs c.1))).symm
    rw [hsum]
    by_cases hk : 0 ≤ k
    · lift k to ℕ using hk
      rw [walkCombsCountZ_ofNat]
      refine (card_boundedPaths_filter_eq G v₀ hn_pos (fun m ↦ m = k)).trans
        (Finset.sum_congr rfl fun c hc ↦ ?_)
      rw [mem_boundedFirstReturnFinset_iff] at hc
      by_cases hck : G.pathCombs c.1 ≤ k
      · rw [← Int.ofNat_sub hc, ← Int.ofNat_sub hck, walkCombsCountZ_ofNat]
        congr 1; ext p₁; simp only [Finset.mem_filter, mem_boundedPathsFinset_iff]
        have hle := G.length_le_pathLen p₁; omega
      · rw [walkCombsCountZ_of_neg_right G v₀ _ (by omega), Finset.card_eq_zero,
          Finset.filter_eq_empty_iff]
        intro p₁ _ ⟨_, hp₁K⟩; omega
    · have hk_lt : k < 0 := Int.lt_of_not_ge hk
      rw [walkCombsCountZ_of_neg_right G v₀ n hk_lt]
      exact (Finset.sum_eq_zero fun c _ ↦ walkCombsCountZ_of_neg_right G v₀ _ (by omega)).symm

/-! ### Induced Subquivers and Single-Loop Deletion -/

/-- Vertex of an induced subquiver supported on `S : Finset V`. -/
@[ext] structure SubVertex {V : Type*} (S : Finset V) where
  /-- Underlying vertex in `V`. -/
  val : V
  /-- Membership in the supporting finset `S`. -/
  mem : val ∈ S
  deriving DecidableEq

instance instFintypeSubVertex {V : Type*} (S : Finset V) :
    Fintype (SubVertex S) :=
  Fintype.ofEquiv { u : V // u ∈ S }
    { toFun := fun u ↦ ⟨u.1, u.2⟩
      invFun := fun u ↦ ⟨u.val, u.mem⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

instance instQuiverSubVertex {V : Type*} [Quiver V] (S : Finset V) : Quiver (SubVertex S) where
  Hom u v := u.val ⟶ v.val

/-- Induced weighted subquiver on `S : Finset V`. -/
def WeightedQuiver.subquiver {V : Type*} [Quiver V]
    (G : WeightedQuiver V) (S : Finset V) : WeightedQuiver (SubVertex S) where
  len e := G.len e
  combs e := G.combs e
  len_pos e := G.len_pos e
  combs_le_len e := G.combs_le_len e

/-- Projection of a path in `SubVertex S` to `V`. -/
def SubVertex.toPath {V : Type*} [Quiver V] {S : Finset V} {u : SubVertex S} :
    ∀ {v : SubVertex S}, Quiver.Path u v → Quiver.Path u.val v.val
  | _, .nil => .nil
  | _, .cons p e => (SubVertex.toPath p).cons e

@[simp] theorem SubVertex.pathLen_toPath {V : Type*} [Quiver V] {S : Finset V}
    (G : WeightedQuiver V) {u v : SubVertex S} (p : Quiver.Path u v) :
    G.pathLen (SubVertex.toPath p) = (G.subquiver S).pathLen p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [SubVertex.toPath, WeightedQuiver.subquiver, ih]

@[simp] theorem SubVertex.pathCombs_toPath {V : Type*} [Quiver V] {S : Finset V}
    (G : WeightedQuiver V) {u v : SubVertex S} (p : Quiver.Path u v) :
    G.pathCombs (SubVertex.toPath p) = (G.subquiver S).pathCombs p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [SubVertex.toPath, WeightedQuiver.subquiver, ih]

private lemma SubVertex.toPath_injective {V : Type*} [Quiver V] {S : Finset V}
    {u v : SubVertex S} : Function.Injective (@SubVertex.toPath V _ S u v) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons q e => simp [SubVertex.toPath] at h
  | @cons w₁ v₁ p₁' e₁ ih =>
    cases p₂ with
    | nil => simp [SubVertex.toPath] at h
    | @cons w₂ v₂ p₂' e₂ =>
      simp only [SubVertex.toPath] at h
      obtain ⟨hw, hp, he⟩ := Quiver.Path.cons.inj h
      have hw' : w₁ = w₂ := SubVertex.ext hw
      subst hw'
      obtain rfl := eq_of_heq he
      congr 1
      exact ih (eq_of_heq hp)

private def SubVertex.liftPath {V : Type*} [Quiver V] {S : Finset V}
    (hclosed : ∀ {a b : V}, a ∈ S → (a ⟶ b) → b ∈ S) {u : V} (hu : u ∈ S) :
    ∀ {v : V} (p : Quiver.Path u v),
      Σ' (hv : v ∈ S) (q : Quiver.Path ⟨u, hu⟩ ⟨v, hv⟩), SubVertex.toPath q = p
  | _, .nil => ⟨hu, .nil, rfl⟩
  | _, .cons p e =>
    let r := SubVertex.liftPath hclosed hu p
    have hv : _ ∈ S := hclosed r.1 e
    ⟨hv, r.2.1.cons e, by simp [SubVertex.toPath, r.2.2]⟩

/-- Closed walks in an induced subquiver closed under outgoing arcs match closed walks in `V`. -/
theorem walkCountZ_subquiver {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (S : Finset V) (v₀ : V) (hv₀ : v₀ ∈ S)
    (hclosed : ∀ {a b : V}, a ∈ S → (a ⟶ b) → b ∈ S) (n : ℤ) :
    walkCountZ (G.subquiver S) ⟨v₀, hv₀⟩ n = walkCountZ G v₀ n := by
  by_cases hn : 0 ≤ n
  · lift n to ℕ using hn
    rw [walkCountZ_ofNat, walkCountZ_ofNat]
    refine Finset.card_bij (fun p _ ↦ SubVertex.toPath p) ?_
      (fun _ _ _ _ h ↦ SubVertex.toPath_injective h) (fun p hp ↦ ?_)
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hpL⟩
      rw [← SubVertex.pathLen_toPath] at hpL
      exact Finset.mem_filter.mpr
        ⟨mem_boundedPathsFinset_iff.mpr (le_trans (G.length_le_pathLen _) hpL.le), hpL⟩
    · rcases Finset.mem_filter.mp hp with ⟨_, hpL⟩
      obtain ⟨hv', q, hq⟩ := SubVertex.liftPath hclosed hv₀ p
      obtain rfl : hv' = hv₀ := rfl
      refine ⟨q, Finset.mem_filter.mpr ⟨mem_boundedPathsFinset_iff.mpr ?_, ?_⟩, hq⟩
      · have hlen := (G.subquiver S).length_le_pathLen q
        rw [← SubVertex.pathLen_toPath, hq, hpL] at hlen; exact hlen
      · rw [← SubVertex.pathLen_toPath, hq, hpL]
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCountZ_of_neg _ _ hnlt, walkCountZ_of_neg _ _ hnlt]

/-- Comb-weighted closed walks in an induced subquiver closed under outgoing arcs match `V`. -/
theorem walkCombsCountZ_subquiver {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]
    (G : WeightedQuiver V) (S : Finset V) (v₀ : V) (hv₀ : v₀ ∈ S)
    (hclosed : ∀ {a b : V}, a ∈ S → (a ⟶ b) → b ∈ S) (n k : ℤ) :
    walkCombsCountZ (G.subquiver S) ⟨v₀, hv₀⟩ n k = walkCombsCountZ G v₀ n k := by
  by_cases hn : 0 ≤ n
  · by_cases hk : 0 ≤ k
    · lift n to ℕ using hn; lift k to ℕ using hk
      rw [walkCombsCountZ_ofNat, walkCombsCountZ_ofNat]
      refine Finset.card_bij (fun p _ ↦ SubVertex.toPath p) ?_
        (fun _ _ _ _ h ↦ SubVertex.toPath_injective h) (fun p hp ↦ ?_)
      · intro p hp
        rcases Finset.mem_filter.mp hp with ⟨_, hpL, hpK⟩
        rw [← SubVertex.pathLen_toPath] at hpL
        rw [← SubVertex.pathCombs_toPath] at hpK
        exact Finset.mem_filter.mpr
          ⟨mem_boundedPathsFinset_iff.mpr (le_trans (G.length_le_pathLen _) hpL.le), hpL, hpK⟩
      · rcases Finset.mem_filter.mp hp with ⟨_, hpL, hpK⟩
        obtain ⟨hv', q, hq⟩ := SubVertex.liftPath hclosed hv₀ p
        obtain rfl : hv' = hv₀ := rfl
        refine ⟨q, Finset.mem_filter.mpr ⟨mem_boundedPathsFinset_iff.mpr ?_, ?_, ?_⟩, hq⟩
        · have hlen := (G.subquiver S).length_le_pathLen q
          rw [← SubVertex.pathLen_toPath, hq, hpL] at hlen; exact hlen
        · rw [← SubVertex.pathLen_toPath, hq, hpL]
        · rw [← SubVertex.pathCombs_toPath, hq, hpK]
    · have hklt : k < 0 := Int.lt_of_not_ge hk
      rw [walkCombsCountZ_of_neg_right _ _ n hklt, walkCombsCountZ_of_neg_right _ _ n hklt]
  · have hnlt : n < 0 := Int.lt_of_not_ge hn
    rw [walkCombsCountZ_of_neg_left _ _ hnlt k, walkCombsCountZ_of_neg_left _ _ hnlt k]

/-- Casts an edge along endpoint equalities. -/
def castHom {V : Type*} [Quiver V] {u₁ v₁ u₂ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (e : u₁ ⟶ v₁) : u₂ ⟶ v₂ :=
  hu ▸ (hv ▸ e : u₁ ⟶ v₂)

@[simp] theorem castHom_rfl {V : Type*} [Quiver V] {u v : V} (e : u ⟶ v) :
    castHom (rfl : u = u) (rfl : v = v) e = e := rfl

/-- Boolean test identifying a distinguished self-loop `e₀ : v_e ⟶ v_e`. -/
def isLoopArc {V : Type*} [Quiver V] [DecidableEq V] [∀ a b : V, DecidableEq (a ⟶ b)]
    {v_e : V} (e₀ : v_e ⟶ v_e) (u v : V) (e : u ⟶ v) : Bool :=
  if hu : u = v_e then
    if hv : v = v_e then decide (castHom hu hv e = e₀)
    else false
  else false

@[simp] theorem isLoopArc_self {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) :
    isLoopArc e₀ v_e v_e e₀ = true := by
  simp [isLoopArc]

theorem eq_of_isLoopArc_true {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} {e₀ : v_e ⟶ v_e} {u v : V} {e : u ⟶ v}
    (h : isLoopArc e₀ u v e = true) :
    ∃ (hu : u = v_e) (hv : v = v_e), castHom hu hv e = e₀ := by
  dsimp only [isLoopArc] at h
  split_ifs at h with hu hv
  · exact ⟨hu, hv, decide_eq_true_eq.mp h⟩

/-- Vertex wrapper for the subquiver obtained by deleting a single self-loop `e₀ : v_e ⟶ v_e`. -/
@[ext] structure WithoutLoopVertex (V : Type*) [Quiver V] {v_e : V} (e₀ : v_e ⟶ v_e) where
  /-- Underlying vertex in `V`. -/
  val : V
  deriving DecidableEq

instance instFintypeWithoutLoopVertex {V : Type*} [Quiver V] [Fintype V]
    {v_e : V} (e₀ : v_e ⟶ v_e) : Fintype (WithoutLoopVertex V e₀) :=
  Fintype.ofEquiv V
    { toFun := WithoutLoopVertex.mk
      invFun := WithoutLoopVertex.val
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_⟩ ↦ rfl }

instance instQuiverWithoutLoopVertex {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) :
    Quiver (WithoutLoopVertex V e₀) where
  Hom u v := { e : u.val ⟶ v.val // isLoopArc e₀ u.val v.val e = false }

/-- Weighted subquiver obtained by removing the single self-loop `e₀ : v_e ⟶ v_e`. -/
def WeightedQuiver.withoutLoop {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] (G : WeightedQuiver V) {v_e : V} (e₀ : v_e ⟶ v_e) :
    WeightedQuiver (WithoutLoopVertex V e₀) where
  len e := G.len e.1
  combs e := G.combs e.1
  len_pos e := G.len_pos e.1
  combs_le_len e := G.combs_le_len e.1

/-- Projection of a path in `WithoutLoopVertex V e₀` to `V`. -/
def WithoutLoopVertex.toPath {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} {e₀ : v_e ⟶ v_e}
    {u : WithoutLoopVertex V e₀} :
    ∀ {v : WithoutLoopVertex V e₀}, Quiver.Path u v → Quiver.Path u.val v.val
  | _, .nil => .nil
  | _, .cons p e => (WithoutLoopVertex.toPath p).cons e.1

@[simp] theorem WithoutLoopVertex.pathLen_toPath {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] (G : WeightedQuiver V) {v_e : V} {e₀ : v_e ⟶ v_e}
    {u v : WithoutLoopVertex V e₀} (p : Quiver.Path u v) :
    G.pathLen (WithoutLoopVertex.toPath p) = (G.withoutLoop e₀).pathLen p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [WithoutLoopVertex.toPath, WeightedQuiver.withoutLoop, ih]

@[simp] theorem WithoutLoopVertex.pathCombs_toPath {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] (G : WeightedQuiver V) {v_e : V} {e₀ : v_e ⟶ v_e}
    {u v : WithoutLoopVertex V e₀} (p : Quiver.Path u v) :
    G.pathCombs (WithoutLoopVertex.toPath p) = (G.withoutLoop e₀).pathCombs p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [WithoutLoopVertex.toPath, WeightedQuiver.withoutLoop, ih]

/-- Injectivity of `WithoutLoopVertex.toPath`. -/
theorem WithoutLoopVertex.toPath_injective {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} {e₀ : v_e ⟶ v_e}
    {u v : WithoutLoopVertex V e₀} :
    Function.Injective (@WithoutLoopVertex.toPath V _ _ _ v_e e₀ u v) := by
  intro p₁ p₂ h
  induction p₁ with
  | nil =>
    cases p₂ with
    | nil => rfl
    | cons q e => simp [WithoutLoopVertex.toPath] at h
  | @cons w₁ v₁ p₁' e₁ ih =>
    cases p₂ with
    | nil => simp [WithoutLoopVertex.toPath] at h
    | @cons w₂ v₂ p₂' e₂ =>
      simp only [WithoutLoopVertex.toPath] at h
      obtain ⟨hw, hp, he⟩ := Quiver.Path.cons.inj h
      have hw' : w₁ = w₂ := WithoutLoopVertex.ext hw
      subst hw'
      have he' : e₁ = e₂ := Subtype.ext (eq_of_heq he)
      subst he'
      congr 1
      exact ih (eq_of_heq hp)

/-- Lifting a path in `V` that never traverses `e₀` to `WithoutLoopVertex V e₀`. -/
def WithoutLoopVertex.liftPath {V : Type*} [Quiver V] [DecidableEq V]
    [∀ a b : V, DecidableEq (a ⟶ b)] {v_e : V} (e₀ : v_e ⟶ v_e) (u : V) :
    ∀ {v : V} (p : Quiver.Path u v),
      Option { q : Quiver.Path (⟨u⟩ : WithoutLoopVertex V e₀) (⟨v⟩ : WithoutLoopVertex V e₀) //
        WithoutLoopVertex.toPath q = p }
  | _, .nil => some ⟨.nil, rfl⟩
  | _, .cons p e =>
    match WithoutLoopVertex.liftPath e₀ u p with
    | none => none
    | some ⟨q, hq⟩ =>
      if he : isLoopArc e₀ _ _ e = false then
        some ⟨q.cons ⟨e, he⟩, by simp [WithoutLoopVertex.toPath, hq]⟩
      else none

end Papers.arxiv_2209_01377
