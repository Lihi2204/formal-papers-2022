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
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2209_01377.WeightedQuiver
public import Papers.arxiv_2209_01377.WalkSeries

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Common-Node Digraph Recurrences

Formalization of Theorem `\label{T:CN}` (Eqs. `\label{e:CNBn}` and `\label{e:CNBnk}`) from
Section 6 (`\label{s:idn}`, lines 849–877) of Michael A. Allen, *On a Two-Parameter Family of
Generalizations of Pascal's Triangle* (`arXiv:2209.01377`), giving the finite-order recurrence
relations for closed-walk counts $B_n$ and comb-weighted closed-walk counts $B_{n,k}$ in a finite
weighted directed pseudograph possessing a common node.

## Main declarations

- `Papers.arxiv_2209_01377.HasCommonNode`,
  `Papers.arxiv_2209_01377.hasCommonNode_of_rank`: common-node predicate on a quiver and a
  rank-function criterion for proving it.
- `Papers.arxiv_2209_01377.OuterCycle`, `Papers.arxiv_2209_01377.InnerCycle`,
  `Papers.arxiv_2209_01377.FirstHalf`, `Papers.arxiv_2209_01377.SecondHalf`,
  `Papers.arxiv_2209_01377.CommonCircuit`: outer cycles, inner cycles, simple halves, and
  common circuits relative to `(v₀, v_c)`.
- `Papers.arxiv_2209_01377.firstReturnEquivOuterOrCommon`: canonical bijection decomposing
  first-return cycles at `v₀` into outer cycles and factored common-node walks.
- `Papers.arxiv_2209_01377.commonNode_walkSeries_eq`,
  `Papers.arxiv_2209_01377.commonNode_walkCombsCountZ_rec`,
  `Papers.arxiv_2209_01377.commonNode_walkCountZ_rec`,
  `Papers.arxiv_2209_01377.commonNode_walkCombsCountZ_rec_fin`,
  `Papers.arxiv_2209_01377.commonNode_walkCountZ_rec_fin`: generating-series factorization and
  recurrence relations (`\label{e:CNBnk}` and `\label{e:CNBn}`).

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 6 (`\label{s:idn}`, lines 849–877): Theorem `\label{T:CN}`, Eqs. `\label{e:CNBn}`
    and `\label{e:CNBnk}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Common-Node Predicate and Simple Path Decomposition -/

/-- A vertex `v_c ≠ v₀` is a common node for `v₀` in `Quiver V` if every nonempty closed walk in
`V` visits `v₀` or `v_c` (so `V \ {v₀, v_c}` is acyclic). -/
@[expose] def HasCommonNode {V : Type*} [Quiver V] (v₀ v_c : V) : Prop :=
  v_c ≠ v₀ ∧ ∀ u : V, u ≠ v₀ → u ≠ v_c → ∀ p : Quiver.Path u u, 0 < p.length →
    v₀ ∈ p.vertices ∨ v_c ∈ p.vertices

/-- Unfolding lemma for `HasCommonNode`. -/
theorem hasCommonNode_def {V : Type*} [Quiver V] (v₀ v_c : V) :
    HasCommonNode v₀ v_c =
      (v_c ≠ v₀ ∧ ∀ u : V, u ≠ v₀ → u ≠ v_c → ∀ p : Quiver.Path u u, 0 < p.length →
        v₀ ∈ p.vertices ∨ v_c ∈ p.vertices) := rfl

theorem HasCommonNode.ne {V : Type*} [Quiver V] {v₀ v_c : V} (h : HasCommonNode v₀ v_c) :
    v_c ≠ v₀ := h.1

private lemma rank_lt_of_avoid {V : Type*} [Quiver V] {v₀ v_c : V} (rank : V → ℕ)
    (hrank : ∀ {u w : V}, u ≠ v₀ → u ≠ v_c → w ≠ v₀ → w ≠ v_c → Nonempty (u ⟶ w) →
      rank w < rank u) :
    ∀ {u v : V} (p : Quiver.Path u v), 0 < p.length →
      v₀ ∉ p.vertices → v_c ∉ p.vertices → rank v < rank u
  | _, _, .nil, hp, _, _ => by simp at hp
  | _, _, .cons p e, _, hv0, hvc => by
    have hpv0 : v₀ ∉ p.vertices := fun h ↦
      hv0 ((Quiver.Path.mem_vertices_cons p e).mpr (Or.inl h))
    have hpvc : v_c ∉ p.vertices := fun h ↦
      hvc ((Quiver.Path.mem_vertices_cons p e).mpr (Or.inl h))
    have hw0 : _ ≠ v₀ := fun h ↦ hv0 (h ▸ Quiver.Path.end_mem_vertices _)
    have hwc : _ ≠ v_c := fun h ↦ hvc (h ▸ Quiver.Path.end_mem_vertices _)
    have hm0 : _ ≠ v₀ := fun h ↦ hpv0 (h ▸ Quiver.Path.end_mem_vertices p)
    have hmc : _ ≠ v_c := fun h ↦ hpvc (h ▸ Quiver.Path.end_mem_vertices p)
    have hlt := hrank hm0 hmc hw0 hwc ⟨e⟩
    cases p with
    | nil => exact hlt
    | cons p' e' =>
      exact lt_trans hlt
        (rank_lt_of_avoid rank hrank (p'.cons e') (Nat.succ_pos _) hpv0 hpvc)

/-- Rank-function criterion for `HasCommonNode`: if a map `rank : V → ℕ` strictly decreases along
every arc whose endpoints avoid `{v₀, v_c}`, then `v_c` is a common node for `v₀`. -/
theorem hasCommonNode_of_rank {V : Type*} [Quiver V] {v₀ v_c : V} (hne : v_c ≠ v₀)
    (rank : V → ℕ)
    (hrank : ∀ {u w : V}, u ≠ v₀ → u ≠ v_c → w ≠ v₀ → w ≠ v_c → Nonempty (u ⟶ w) →
      rank w < rank u) :
    HasCommonNode v₀ v_c := by
  refine ⟨hne, fun u _ _ p hp ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  exact lt_irrefl (rank u) (rank_lt_of_avoid rank hrank p hp hnot.1 hnot.2)

private lemma exists_closed_subpath_of_not_nodup {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b), ¬ p.vertices.Nodup →
      ∃ (x : V) (c : Quiver.Path x x), 0 < c.length ∧ ∀ z ∈ c.vertices, z ∈ p.vertices
  | a, _, .nil, hnod => by
    simp [Quiver.Path.vertices_nil] at hnod
  | a, b, .cons p e, hnod => by
    by_cases hp : p.vertices.Nodup
    · have hb : b ∈ p.vertices := by
        by_contra hnb
        apply hnod
        rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.nodup_append]
        exact ⟨hp, List.nodup_singleton b, fun x hx y hy hxy ↦ by
          rw [List.mem_singleton] at hy; subst hy; exact hnb (hxy ▸ hx)⟩
      obtain ⟨p₁, p₂, hp_eq⟩ := p.exists_eq_comp_of_mem_vertices hb
      refine ⟨b, p₂.cons e, Nat.succ_pos _, fun z hz ↦ ?_⟩
      rw [Quiver.Path.vertices_cons, List.concat_eq_append, List.mem_append] at hz ⊢
      rcases hz with hz | hz
      · left; rw [hp_eq, Quiver.Path.vertices_comp, List.mem_append]
        exact Or.inr hz
      · exact Or.inr hz
    · obtain ⟨x, c, hc, hsub⟩ := exists_closed_subpath_of_not_nodup p hp
      exact ⟨x, c, hc, fun z hz ↦
        (Quiver.Path.mem_vertices_cons p e).mpr (Or.inl (hsub z hz))⟩

private lemma nodup_vertices_of_avoid {V : Type*} [Quiver V] {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) {a b : V} (p : Quiver.Path a b)
    (hv0 : v₀ ∉ p.vertices) (hvc : v_c ∉ p.vertices) : p.vertices.Nodup := by
  by_contra hnot
  obtain ⟨x, c, hcpos, hcsub⟩ := exists_closed_subpath_of_not_nodup p hnot
  have hx0 : x ≠ v₀ := fun h ↦ hv0 (h ▸ hcsub x (Quiver.Path.start_mem_vertices c))
  have hxc : x ≠ v_c := fun h ↦ hvc (h ▸ hcsub x (Quiver.Path.start_mem_vertices c))
  rcases hCN.2 x hx0 hxc c hcpos with h0 | hc
  · exact hv0 (hcsub v₀ h0)
  · exact hvc (hcsub v_c hc)

private lemma nodup_tail_dropLast_of_avoid {V : Type*} [Quiver V] {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) {a : V} (p : Quiver.Path a a)
    (hv0 : v₀ ∉ p.vertices.tail.dropLast) (hvc : v_c ∉ p.vertices.tail.dropLast) :
    p.vertices.tail.dropLast.Nodup := by
  cases hlen : p.length with
  | zero =>
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p hlen
    simp [Quiver.Path.vertices_nil]
  | succ k =>
    obtain ⟨w, e, q, _, rfl⟩ := Quiver.Path.eq_toPath_comp_of_length_eq_succ p hlen
    rw [vertices_toPath_comp, List.tail_cons] at hv0 hvc ⊢
    cases q with
    | nil => simp [Quiver.Path.vertices_nil]
    | cons r e' =>
      rw [Quiver.Path.vertices_cons, List.concat_eq_append,
        List.dropLast_append_of_ne_nil (List.cons_ne_nil a []), List.dropLast_singleton,
        List.append_nil] at hv0 hvc ⊢
      exact nodup_vertices_of_avoid hCN r hv0 hvc

private lemma nodup_vertices_of_first_last {V : Type*} [Quiver V] {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) {a b : V} (hab : a ≠ b) (p : Quiver.Path a b)
    (ha_not : a ∉ p.vertices.tail) (hb_not : b ∉ p.vertices.dropLast)
    (ha_in : a = v₀ ∨ a = v_c) (hb_in : b = v₀ ∨ b = v_c)
    (hv0 : v₀ ∉ p.vertices.tail.dropLast) (hvc : v_c ∉ p.vertices.tail.dropLast) :
    p.vertices.Nodup := by
  have hpos : 0 < p.length := by
    by_contra h0
    have hzero : p.length = 0 := by omega
    obtain rfl := Quiver.Path.eq_of_length_zero p hzero
    exact hab rfl
  obtain ⟨w, e, q, rfl⟩ := exists_firstEdge_of_pos p hpos
  rw [vertices_toPath_comp] at ha_not hb_not hv0 hvc ⊢
  rw [List.tail_cons] at ha_not hv0 hvc
  rw [List.nodup_cons]; refine ⟨ha_not, ?_⟩
  cases q with
  | nil => simp [Quiver.Path.vertices_nil]
  | cons r e' =>
    rw [Quiver.Path.vertices_cons, List.concat_eq_append] at ha_not hb_not hv0 hvc ⊢
    rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil b []), List.dropLast_singleton,
      List.append_nil] at hv0 hvc
    have hb_r : b ∉ r.vertices := by
      intro hmem
      apply hb_not
      rw [List.dropLast_cons_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil b [])),
        List.dropLast_append_of_ne_nil (List.cons_ne_nil b []), List.dropLast_singleton,
        List.append_nil]
      exact List.mem_cons_of_mem a hmem
    rw [List.nodup_append]
    refine ⟨?_, List.nodup_singleton b, ?_⟩
    · have hv0' : v₀ ∉ r.vertices := fun h ↦ by
        rcases ha_in with rfl | rfl
        · exact ha_not (List.mem_append_left _ h)
        · exact hv0 h
      have hvc' : v_c ∉ r.vertices := fun h ↦ by
        rcases ha_in with rfl | rfl
        · exact hvc h
        · exact ha_not (List.mem_append_left _ h)
      exact nodup_vertices_of_avoid hCN r hv0' hvc'
    · intro x hx y hy; rw [List.mem_singleton] at hy; subst hy; exact fun h ↦ hb_r (h ▸ hx)

private lemma length_le_card_of_nodup_tail_dropLast {V : Type*} [Quiver V] [Fintype V]
    {a : V} (p : Quiver.Path a a) (hnod : p.vertices.tail.dropLast.Nodup)
    (ha : a ∉ p.vertices.tail.dropLast) :
    p.length ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos p.length with h0 | hpos
  · omega
  · have hnod' : (a :: p.vertices.tail.dropLast).Nodup := List.nodup_cons.mpr ⟨ha, hnod⟩
    have h1 := Quiver.Path.vertices_length p
    have h2 : p.vertices.tail.dropLast.length = p.vertices.length - 2 := by
      rw [List.length_dropLast, List.length_tail]; omega
    have hcard := hnod'.length_le_card
    rw [List.length_cons] at hcard
    omega

private lemma length_le_card_of_nodup {V : Type*} [Quiver V] [Fintype V]
    {a b : V} (p : Quiver.Path a b) (hnod : p.vertices.Nodup) :
    p.length ≤ Fintype.card V := by
  have h1 := Quiver.Path.vertices_length p
  have hcard := hnod.length_le_card
  omega

/-! ### Outer Cycles, Inner Cycles, and Common Circuits -/

/-- An outer cycle at `v₀` relative to `v_c`: a first-return cycle at `v₀` avoiding `v_c`. -/
abbrev OuterCycle {V : Type*} [Quiver V] (v₀ v_c : V) : Type _ :=
  { c : FirstReturnCycle v₀ // v_c ∉ c.1.vertices }

/-- Unfolding lemma for `OuterCycle`. -/
theorem outerCycle_def {V : Type*} [Quiver V] (v₀ v_c : V) :
    OuterCycle v₀ v_c = { c : FirstReturnCycle v₀ // v_c ∉ c.1.vertices } := rfl

/-- An inner cycle at `v_c` relative to `v₀`: a first-return cycle at `v_c` avoiding `v₀`. -/
abbrev InnerCycle {V : Type*} [Quiver V] (v₀ v_c : V) : Type _ :=
  { c : FirstReturnCycle v_c // v₀ ∉ c.1.vertices }

/-- Unfolding lemma for `InnerCycle`. -/
theorem innerCycle_def {V : Type*} [Quiver V] (v₀ v_c : V) :
    InnerCycle v₀ v_c = { c : FirstReturnCycle v_c // v₀ ∉ c.1.vertices } := rfl

/-- First half of a common circuit: a path from `v₀` to `v_c` avoiding `v₀` in `tail` and `v_c`
in `dropLast`. -/
abbrev FirstHalf {V : Type*} [Quiver V] (v₀ v_c : V) : Type _ :=
  { a : Quiver.Path v₀ v_c // v₀ ∉ a.vertices.tail ∧ v_c ∉ a.vertices.dropLast }

/-- Unfolding lemma for `FirstHalf`. -/
theorem firstHalf_def {V : Type*} [Quiver V] (v₀ v_c : V) :
    FirstHalf v₀ v_c =
      { a : Quiver.Path v₀ v_c // v₀ ∉ a.vertices.tail ∧ v_c ∉ a.vertices.dropLast } := rfl

/-- Second half of a common circuit: a path from `v_c` to `v₀` avoiding `v_c` in `tail` and `v₀`
in `dropLast`. -/
abbrev SecondHalf {V : Type*} [Quiver V] (v₀ v_c : V) : Type _ :=
  { b : Quiver.Path v_c v₀ // v_c ∉ b.vertices.tail ∧ v₀ ∉ b.vertices.dropLast }

/-- Unfolding lemma for `SecondHalf`. -/
theorem secondHalf_def {V : Type*} [Quiver V] (v₀ v_c : V) :
    SecondHalf v₀ v_c =
      { b : Quiver.Path v_c v₀ // v_c ∉ b.vertices.tail ∧ v₀ ∉ b.vertices.dropLast } := rfl

/-- A common circuit relative to `(v₀, v_c)`: a pair of simple first-half and second-half paths
between `v₀` and `v_c`. -/
abbrev CommonCircuit {V : Type*} [Quiver V] (v₀ v_c : V) : Type _ :=
  FirstHalf v₀ v_c × SecondHalf v₀ v_c

/-- Unfolding lemma for `CommonCircuit`. -/
theorem commonCircuit_def {V : Type*} [Quiver V] (v₀ v_c : V) :
    CommonCircuit v₀ v_c = (FirstHalf v₀ v_c × SecondHalf v₀ v_c) := rfl

section LengthBounds

variable {V : Type*} [Quiver V] [Fintype V]

theorem outerCycle_length_le {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c)
    (o : OuterCycle v₀ v_c) : o.1.1.length ≤ Fintype.card V := by
  have hvc : v_c ∉ o.1.1.vertices.tail.dropLast := fun h ↦
    o.2 (List.mem_of_mem_tail (List.mem_of_mem_dropLast h))
  exact length_le_card_of_nodup_tail_dropLast o.1.1
    (nodup_tail_dropLast_of_avoid hCN o.1.1 o.1.notMem_internal hvc) o.1.notMem_internal

theorem innerCycle_length_le {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c)
    (r : InnerCycle v₀ v_c) : r.1.1.length ≤ Fintype.card V := by
  have hv0 : v₀ ∉ r.1.1.vertices.tail.dropLast := fun h ↦
    r.2 (List.mem_of_mem_tail (List.mem_of_mem_dropLast h))
  exact length_le_card_of_nodup_tail_dropLast r.1.1
    (nodup_tail_dropLast_of_avoid hCN r.1.1 hv0 r.1.notMem_internal) r.1.notMem_internal

theorem firstHalf_length_le {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c)
    (a : FirstHalf v₀ v_c) : a.1.length ≤ Fintype.card V := by
  have hv0 : v₀ ∉ a.1.vertices.tail.dropLast := fun h ↦ a.2.1 (List.mem_of_mem_dropLast h)
  have hvc : v_c ∉ a.1.vertices.tail.dropLast := fun h ↦
    a.2.2 (List.mem_of_mem_tail (List.tail_dropLast (l := a.1.vertices) ▸ h))
  exact length_le_card_of_nodup a.1
    (nodup_vertices_of_first_last hCN hCN.ne.symm a.1 a.2.1 a.2.2
      (Or.inl rfl) (Or.inr rfl) hv0 hvc)

theorem secondHalf_length_le {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c)
    (b : SecondHalf v₀ v_c) : b.1.length ≤ Fintype.card V := by
  have hvc : v_c ∉ b.1.vertices.tail.dropLast := fun h ↦ b.2.1 (List.mem_of_mem_dropLast h)
  have hv0 : v₀ ∉ b.1.vertices.tail.dropLast := fun h ↦
    b.2.2 (List.mem_of_mem_tail (List.tail_dropLast (l := b.1.vertices) ▸ h))
  exact length_le_card_of_nodup b.1
    (nodup_vertices_of_first_last hCN hCN.ne b.1 b.2.1 b.2.2
      (Or.inr rfl) (Or.inl rfl) hv0 hvc)

end LengthBounds

section FintypeCycles

variable {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]

/-- Finite set of all outer cycles at `(v₀, v_c)` of edge length at most `Fintype.card V`. -/
def outerCycleFinset (v₀ v_c : V) : Finset (OuterCycle v₀ v_c) :=
  (boundedPathsFinset v₀ (Fintype.card V) v₀).filterMap
    (fun p ↦ if h : 0 < p.length ∧ v₀ ∉ p.vertices.tail.dropLast ∧ v_c ∉ p.vertices then
      some ⟨⟨p, h.1, h.2.1⟩, h.2.2⟩ else none)
    (fun p₁ p₂ c h₁ h₂ ↦ by
      rw [Option.mem_def] at h₁ h₂; split_ifs at h₁ h₂
      exact congrArg (fun x : OuterCycle v₀ v_c ↦ x.1.1)
        ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))

/-- Finite set of all inner cycles at `(v₀, v_c)` of edge length at most `Fintype.card V`. -/
def innerCycleFinset (v₀ v_c : V) : Finset (InnerCycle v₀ v_c) :=
  (boundedPathsFinset v_c (Fintype.card V) v_c).filterMap
    (fun p ↦ if h : 0 < p.length ∧ v_c ∉ p.vertices.tail.dropLast ∧ v₀ ∉ p.vertices then
      some ⟨⟨p, h.1, h.2.1⟩, h.2.2⟩ else none)
    (fun p₁ p₂ c h₁ h₂ ↦ by
      rw [Option.mem_def] at h₁ h₂; split_ifs at h₁ h₂
      exact congrArg (fun x : InnerCycle v₀ v_c ↦ x.1.1)
        ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))

/-- Finite set of all first-half paths from `v₀` to `v_c` of edge length at most
`Fintype.card V`. -/
def firstHalfFinset (v₀ v_c : V) : Finset (FirstHalf v₀ v_c) :=
  (boundedPathsFinset v₀ (Fintype.card V) v_c).filterMap
    (fun p ↦ if h : v₀ ∉ p.vertices.tail ∧ v_c ∉ p.vertices.dropLast then
      some ⟨p, h⟩ else none)
    (fun p₁ p₂ c h₁ h₂ ↦ by
      rw [Option.mem_def] at h₁ h₂; split_ifs at h₁ h₂
      exact congrArg Subtype.val ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))

/-- Finite set of all second-half paths from `v_c` to `v₀` of edge length at most
`Fintype.card V`. -/
def secondHalfFinset (v₀ v_c : V) : Finset (SecondHalf v₀ v_c) :=
  (boundedPathsFinset v_c (Fintype.card V) v₀).filterMap
    (fun p ↦ if h : v_c ∉ p.vertices.tail ∧ v₀ ∉ p.vertices.dropLast then
      some ⟨p, h⟩ else none)
    (fun p₁ p₂ c h₁ h₂ ↦ by
      rw [Option.mem_def] at h₁ h₂; split_ifs at h₁ h₂
      exact congrArg Subtype.val ((Option.some.inj h₁).trans (Option.some.inj h₂).symm))

/-- `Fintype` instance for `OuterCycle v₀ v_c` under `HasCommonNode v₀ v_c`. -/
@[instance_reducible]
def fintypeOuterCycle {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c) :
    Fintype (OuterCycle v₀ v_c) where
  elems := outerCycleFinset v₀ v_c
  complete o := by
    simp only [outerCycleFinset, Finset.mem_filterMap, mem_boundedPathsFinset_iff]
    exact ⟨o.1.1, outerCycle_length_le hCN o, by simp [o.1.2.1, o.1.2.2, o.2]⟩

/-- `Fintype` instance for `InnerCycle v₀ v_c` under `HasCommonNode v₀ v_c`. -/
@[instance_reducible]
def fintypeInnerCycle {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c) :
    Fintype (InnerCycle v₀ v_c) where
  elems := innerCycleFinset v₀ v_c
  complete r := by
    simp only [innerCycleFinset, Finset.mem_filterMap, mem_boundedPathsFinset_iff]
    exact ⟨r.1.1, innerCycle_length_le hCN r, by simp [r.1.2.1, r.1.2.2, r.2]⟩

/-- `Fintype` instance for `FirstHalf v₀ v_c` under `HasCommonNode v₀ v_c`. -/
@[instance_reducible]
def fintypeFirstHalf {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c) :
    Fintype (FirstHalf v₀ v_c) where
  elems := firstHalfFinset v₀ v_c
  complete a := by
    simp only [firstHalfFinset, Finset.mem_filterMap, mem_boundedPathsFinset_iff]
    exact ⟨a.1, firstHalf_length_le hCN a, by simp [a.2.1, a.2.2]⟩

/-- `Fintype` instance for `SecondHalf v₀ v_c` under `HasCommonNode v₀ v_c`. -/
@[instance_reducible]
def fintypeSecondHalf {v₀ v_c : V} (hCN : HasCommonNode v₀ v_c) :
    Fintype (SecondHalf v₀ v_c) where
  elems := secondHalfFinset v₀ v_c
  complete b := by
    simp only [secondHalfFinset, Finset.mem_filterMap, mem_boundedPathsFinset_iff]
    exact ⟨b.1, secondHalf_length_le hCN b, by simp [b.2.1, b.2.2]⟩

end FintypeCycles

/-! ### Decomposition of First-Return Cycles via a Common Node -/

private lemma mem_vertices_comp_tail_dropLast {V : Type*} [Quiver V] {a b c : V}
    (p : Quiver.Path a b) (q : Quiver.Path b c) (hp : 0 < p.length) (hq : 0 < q.length)
    (x : V) :
    x ∈ (p.comp q).vertices.tail.dropLast ↔ x ∈ p.vertices.tail ∨ x ∈ q.vertices.dropLast := by
  have hpv : 1 < p.vertices.length := by rw [Quiver.Path.vertices_length]; omega
  have hqv : 1 < q.vertices.length := by rw [Quiver.Path.vertices_length]; omega
  have hpd : p.vertices.dropLast ≠ [] := List.ne_nil_of_length_pos (by
    rw [List.length_dropLast]; omega)
  rw [Quiver.Path.vertices_comp, List.tail_append_of_ne_nil hpd,
    List.dropLast_append_of_ne_nil (Quiver.Path.vertices_ne_nil q)]
  have hpd_tail : p.vertices.dropLast.tail ++ [b] = p.vertices.tail := by
    have h1 := Quiver.Path.dropLast_append_end_eq p
    cases h : p.vertices.dropLast with
    | nil =>
      rw [h, List.nil_append] at h1
      have hlen := congrArg List.length h1
      simp only [List.length_singleton, Quiver.Path.vertices_length] at hlen; omega
    | cons y ys =>
      rw [h, List.cons_append] at h1
      rw [← h1, List.tail_cons, List.tail_cons]
  have hb_q : b ∈ q.vertices.dropLast := by
    have h2 : q.vertices = b :: q.vertices.tail := by
      cases h : q.vertices with
      | nil => exact absurd h (Quiver.Path.vertices_ne_nil q)
      | cons y ys =>
        have hy := Quiver.Path.getElem_vertices_zero q
        simp only [h, List.getElem_cons_zero] at hy
        rw [List.tail_cons, hy]
    rw [h2, List.dropLast_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by rw [List.length_tail]; omega))]
    exact List.mem_cons_self
  rw [← hpd_tail, List.mem_append, List.mem_append, List.mem_singleton]
  constructor
  · rintro (h | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
  · rintro ((h | rfl) | h)
    · exact Or.inl h
    · exact Or.inr hb_q
    · exact Or.inr h

private lemma mem_vertices_tail_of_first_visit {V : Type*} [Quiver V] {v₀ v_c : V}
    (hne : v_c ≠ v₀) {a : Quiver.Path v₀ v_c} {q : Quiver.Path v_c v₀}
    (hnot : v₀ ∉ (a.comp q).vertices.tail.dropLast) :
    v₀ ∉ a.vertices.tail ∧ v₀ ∉ q.vertices.dropLast := by
  have ha_pos : 0 < a.length := by
    by_contra h0; obtain rfl := Quiver.Path.eq_of_length_zero a (by omega); exact hne rfl
  have hq_pos : 0 < q.length := by
    by_contra h0; obtain rfl := Quiver.Path.eq_of_length_zero q (by omega); exact hne.symm rfl
  rw [mem_vertices_comp_tail_dropLast a q ha_pos hq_pos, not_or] at hnot
  exact hnot

private lemma mem_vertices_comp_dropLast {V : Type*} [Quiver V] {v₀ v_c : V}
    (hne : v_c ≠ v₀) {m : Quiver.Path v_c v_c} {b : Quiver.Path v_c v₀}
    (hnot : v₀ ∉ (m.comp b).vertices.dropLast) :
    v₀ ∉ m.vertices ∧ v₀ ∉ b.vertices.dropLast := by
  have hb_pos : 0 < b.length := by
    by_contra h0; obtain rfl := Quiver.Path.eq_of_length_zero b (by omega); exact hne.symm rfl
  have hbd : b.vertices.dropLast ≠ [] := List.ne_nil_of_length_pos (by
    rw [List.length_dropLast, Quiver.Path.vertices_length]; omega)
  rw [Quiver.Path.vertices_comp, List.dropLast_append_of_ne_nil (Quiver.Path.vertices_ne_nil b),
    List.mem_append, not_or] at hnot
  have hmlast : v₀ ∉ m.vertices := fun h ↦ by
    rw [← Quiver.Path.dropLast_append_end_eq m, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact hnot.1 h
    · exact hne rfl
  exact ⟨hmlast, hnot.2⟩

private lemma notMem_internal_comp_firstHalf_secondHalf {V : Type*} [Quiver V] {v₀ v_c : V}
    (hne : v_c ≠ v₀) (a : FirstHalf v₀ v_c) (m : Quiver.Path v_c v_c)
    (hm : v₀ ∉ m.vertices) (b : SecondHalf v₀ v_c) :
    0 < (a.1.comp (m.comp b.1)).length ∧
      v₀ ∉ (a.1.comp (m.comp b.1)).vertices.tail.dropLast := by
  have ha_pos : 0 < a.1.length := by
    by_contra h0; obtain rfl := Quiver.Path.eq_of_length_zero a.1 (by omega); exact hne rfl
  have hb_pos : 0 < b.1.length := by
    by_contra h0; obtain rfl := Quiver.Path.eq_of_length_zero b.1 (by omega); exact hne.symm rfl
  have hmb_pos : 0 < (m.comp b.1).length := by rw [Quiver.Path.length_comp]; omega
  refine ⟨by rw [Quiver.Path.length_comp]; omega, ?_⟩
  rw [mem_vertices_comp_tail_dropLast a.1 (m.comp b.1) ha_pos hmb_pos, not_or]
  refine ⟨a.2.1, ?_⟩
  rw [Quiver.Path.vertices_comp, List.dropLast_append_of_ne_nil (Quiver.Path.vertices_ne_nil b.1),
    List.mem_append, not_or]
  exact ⟨fun h ↦ hm (m.dropLast_append_end_eq ▸ List.mem_append_left _ h), b.2.2⟩

private lemma innerCycle_list_toWalk_notMem {V : Type*} [Quiver V] {v₀ v_c : V}
    (hne : v_c ≠ v₀) (L : List (InnerCycle v₀ v_c)) :
    v₀ ∉ (WeightedQuiver.listFirstReturnToWalk v_c (L.map Subtype.val)).vertices := by
  induction L with
  | nil =>
    rw [List.map_nil, WeightedQuiver.listFirstReturnToWalk_nil, Quiver.Path.vertices_nil,
      List.mem_singleton]
    exact hne.symm
  | cons d ds ih =>
    rw [List.map_cons, WeightedQuiver.listFirstReturnToWalk_cons, Quiver.Path.vertices_comp,
      List.mem_append, not_or]
    exact ⟨fun h ↦ d.2 (d.1.1.dropLast_append_end_eq ▸ List.mem_append_left _ h), ih⟩

private lemma innerCycle_list_of_walk_notMem {V : Type*} [Quiver V] {v₀ v_c : V}
    (m : Quiver.Path v_c v_c) (hm : v₀ ∉ m.vertices)
    (d : FirstReturnCycle v_c) (hd : d ∈ closedWalkEquivListFirstReturn v_c m) :
    v₀ ∉ d.1.vertices := by
  have hm_eq := (closedWalkEquivListFirstReturn v_c).symm_apply_apply m
  have hsub : ∀ (L : List (FirstReturnCycle v_c)) (c : FirstReturnCycle v_c),
      c ∈ L → c.1.vertices ⊆ ((closedWalkEquivListFirstReturn v_c).symm L).vertices := by
    intro L c hc
    induction L with
    | nil => exact (List.not_mem_nil hc).elim
    | cons d₀ ds ih =>
      rw [closedWalkEquivListFirstReturn_symm_cons, Quiver.Path.vertices_comp]
      rcases List.mem_cons.mp hc with rfl | hc'
      · intro z hz
        rw [← c.1.dropLast_append_end_eq, List.mem_append, List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact List.mem_append_left _ hz
        · exact List.mem_append_right _ (Quiver.Path.start_mem_vertices _)
      · exact fun z hz ↦ List.mem_append_right _ (ih hc' hz)
  intro hmem
  exact hm (hm_eq ▸ hsub _ d hd hmem)

/-- Canonical bijection decomposing first-return cycles at `v₀` into outer cycles (avoiding
`v_c`) and triples `(a, L, b)` of a first half `v₀ → v_c`, a list of inner cycles at `v_c`, and
a second half `v_c → v₀`. -/
noncomputable def firstReturnEquivOuterOrCommon {V : Type*} [Quiver V] {v₀ v_c : V}
    (hne : v_c ≠ v₀) :
    FirstReturnCycle v₀ ≃
      OuterCycle v₀ v_c ⊕ (FirstHalf v₀ v_c × List (InnerCycle v₀ v_c) × SecondHalf v₀ v_c) where
  toFun c :=
    @dite _ (v_c ∉ c.1.vertices) (Classical.propDecidable _)
      (fun h ↦ Sum.inl ⟨c, h⟩)
      (fun h ↦
        let hsplit₁ := exists_eq_comp_and_notMem_dropLast c.1 (Classical.not_not.mp h)
        let a := Exists.choose hsplit₁
        let q := Exists.choose (Exists.choose_spec hsplit₁)
        have hspec₁ := Exists.choose_spec (Exists.choose_spec hsplit₁)
        have haq := mem_vertices_tail_of_first_visit hne (hspec₁.1 ▸ c.notMem_internal)
        let hsplit₂ := Quiver.Path.exists_eq_comp_and_notMem_tail_of_mem_vertices q
          (Quiver.Path.start_mem_vertices q)
        let m := Exists.choose hsplit₂
        let b := Exists.choose (Exists.choose_spec hsplit₂)
        have hspec₂ := Exists.choose_spec (Exists.choose_spec hsplit₂)
        have hmb := mem_vertices_comp_dropLast hne (hspec₂.1 ▸ haq.2)
        let Lraw := closedWalkEquivListFirstReturn v_c m
        let L : List (InnerCycle v₀ v_c) := Lraw.attach.map fun d ↦
          ⟨d.1, innerCycle_list_of_walk_notMem m hmb.1 d.1 d.2⟩
        Sum.inr (⟨a, haq.1, hspec₁.2⟩, L, ⟨b, hspec₂.2, hmb.2⟩))
  invFun
    | Sum.inl o => o.1
    | Sum.inr (a, L, b) =>
      let m := WeightedQuiver.listFirstReturnToWalk v_c (L.map Subtype.val)
      ⟨a.1.comp (m.comp b.1),
        notMem_internal_comp_firstHalf_secondHalf hne a m
          (innerCycle_list_toWalk_notMem hne L) b⟩
  left_inv c := by
    classical
    dsimp only
    by_cases h : v_c ∉ c.1.vertices
    · rw [dite_eq_left h]
    · rw [dite_eq_right h]
      apply Subtype.ext; dsimp only
      let hsplit₁ := exists_eq_comp_and_notMem_dropLast c.1 (Classical.not_not.mp h)
      let a := Exists.choose hsplit₁
      let q := Exists.choose (Exists.choose_spec hsplit₁)
      have hspec₁ := Exists.choose_spec (Exists.choose_spec hsplit₁)
      have haq := mem_vertices_tail_of_first_visit hne (hspec₁.1 ▸ c.notMem_internal)
      let hsplit₂ := Quiver.Path.exists_eq_comp_and_notMem_tail_of_mem_vertices q
        (Quiver.Path.start_mem_vertices q)
      let m := Exists.choose hsplit₂
      let b := Exists.choose (Exists.choose_spec hsplit₂)
      have hspec₂ := Exists.choose_spec (Exists.choose_spec hsplit₂)
      have hmb := mem_vertices_comp_dropLast hne (by rw [← hspec₂.1]; exact haq.2)
      have hmap :
          (List.map (fun d : { x // x ∈ closedWalkEquivListFirstReturn v_c m } ↦
            (⟨d.1, innerCycle_list_of_walk_notMem m hmb.1 d.1 d.2⟩ : InnerCycle v₀ v_c))
            (closedWalkEquivListFirstReturn v_c m).attach).map Subtype.val =
          closedWalkEquivListFirstReturn v_c m := by
        rw [List.map_map]
        exact (List.attach_map_val (f := id)).trans (List.map_id _)
      change a.comp ((WeightedQuiver.listFirstReturnToWalk v_c
        ((List.map (fun d : { x // x ∈ closedWalkEquivListFirstReturn v_c m } ↦
          (⟨d.1, innerCycle_list_of_walk_notMem m hmb.1 d.1 d.2⟩ : InnerCycle v₀ v_c))
          (closedWalkEquivListFirstReturn v_c m).attach).map Subtype.val)).comp b) = c.1
      rw [hmap]
      have hsymm : WeightedQuiver.listFirstReturnToWalk v_c
          (closedWalkEquivListFirstReturn v_c m) = m :=
        (closedWalkEquivListFirstReturn v_c).symm_apply_apply m
      rw [hsymm, ← hspec₂.1, ← hspec₁.1]
  right_inv
    | Sum.inl o => by
      classical
      dsimp only
      rw [dite_eq_left o.2]
    | Sum.inr (a, L, b) => by
      classical
      dsimp only
      set m := WeightedQuiver.listFirstReturnToWalk v_c (L.map Subtype.val)
      have hvc_mem : v_c ∈ (a.1.comp (m.comp b.1)).vertices := by
        rw [Quiver.Path.vertices_comp, List.mem_append]
        exact Or.inr (Quiver.Path.start_mem_vertices (m.comp b.1))
      rw [dite_eq_right (not_not.mpr hvc_mem)]
      have hsplit₁ := exists_eq_comp_and_notMem_dropLast (a.1.comp (m.comp b.1)) hvc_mem
      have hspec₁ := Exists.choose_spec (Exists.choose_spec hsplit₁)
      obtain ⟨ha_eq, hq_eq⟩ := comp_inj_of_notMem_dropLast hspec₁.2 a.2.2 hspec₁.1.symm
      have hq_mem : v_c ∈ (Exists.choose (Exists.choose_spec hsplit₁)).vertices :=
        Quiver.Path.start_mem_vertices _
      have hsplit₂ := Quiver.Path.exists_eq_comp_and_notMem_tail_of_mem_vertices
        (Exists.choose (Exists.choose_spec hsplit₁)) hq_mem
      have hspec₂ := Exists.choose_spec (Exists.choose_spec hsplit₂)
      obtain ⟨hm_eq, hb_eq⟩ :=
        comp_inj_of_notMem_tail hspec₂.2 b.2.1 (hspec₂.1.symm.trans hq_eq)
      congr 1; apply Prod.ext
      · exact Subtype.ext ha_eq
      · apply Prod.ext
        · apply List.map_injective_iff.mpr Subtype.val_injective
          rw [List.map_map]
          set m' := Exists.choose hsplit₂
          have hattach :
              List.map (fun d : { x // x ∈ closedWalkEquivListFirstReturn v_c m' } ↦ d.1)
                (closedWalkEquivListFirstReturn v_c m').attach =
              closedWalkEquivListFirstReturn v_c m' :=
            (List.attach_map_val (f := id)).trans (List.map_id _)
          change List.map (fun d : { x // x ∈ closedWalkEquivListFirstReturn v_c m' } ↦ d.1)
              (closedWalkEquivListFirstReturn v_c m').attach = L.map Subtype.val
          rw [hattach, show m' = m from hm_eq]
          exact (closedWalkEquivListFirstReturn v_c).right_inv (L.map Subtype.val)
        · exact Subtype.ext hb_eq

theorem val_firstReturnEquivOuterOrCommon_symm_inl {V : Type*} [Quiver V] {v₀ v_c : V}
    (hne : v_c ≠ v₀) (o : OuterCycle v₀ v_c) :
    ((firstReturnEquivOuterOrCommon hne).symm (Sum.inl o)).1 = o.1.1 := by rfl

theorem val_firstReturnEquivOuterOrCommon_symm_inr {V : Type*} [Quiver V] {v₀ v_c : V}
    (hne : v_c ≠ v₀) (x : FirstHalf v₀ v_c × List (InnerCycle v₀ v_c) × SecondHalf v₀ v_c) :
    ((firstReturnEquivOuterOrCommon hne).symm (Sum.inr x)).1 =
      x.1.1.comp ((WeightedQuiver.listFirstReturnToWalk v_c (x.2.1.map Subtype.val)).comp
        x.2.2.1) := by rfl

/-! ### Generating-Series Factorization and Recurrence Theorems -/

section GeneratingSeries

variable {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
  [∀ u v : V, Fintype (u ⟶ v)] [∀ u v : V, DecidableEq (u ⟶ v)]

private lemma weightedSeries_eq_sum {α : Type*} [Fintype α] (len combs : α → ℕ)
    [∀ n : ℕ, Fintype { a : α // len a = n }] :
    weightedSeries len combs =
      ∑ a : α, PowerSeries.C (Polynomial.X ^ combs a) * PowerSeries.X ^ len a := by
  classical
  apply PowerSeries.ext
  intro n
  rw [coeff_weightedSeries, map_sum]
  simp_rw [PowerSeries.coeff_C_mul_X_pow]
  rw [← Finset.sum_subtype (Finset.univ.filter fun a : α ↦ len a = n)
    (fun a ↦ by simp) (fun a ↦ (Polynomial.X ^ combs a : Polynomial ℤ)), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [eq_comm]

@[instance_reducible]
private def fintypeSubtypeOfFintype {α : Type*} [Fintype α] (len : α → ℕ) (n : ℕ) :
    Fintype { a : α // len a = n } :=
  Fintype.subtype (Finset.univ.filter fun a : α ↦ len a = n) (fun a ↦ by simp)

/-- Generating polynomial of outer cycles at `v₀` avoiding `v_c`. -/
@[expose] noncomputable def outerSeries (G : WeightedQuiver V) (v₀ v_c : V)
    (hCN : HasCommonNode v₀ v_c) : PowerSeries (Polynomial ℤ) :=
  let _ := fintypeOuterCycle hCN
  ∑ o : OuterCycle v₀ v_c,
    PowerSeries.C (Polynomial.X ^ G.pathCombs o.1.1) * PowerSeries.X ^ G.pathLen o.1.1

/-- Unfolding lemma for `outerSeries`. -/
theorem outerSeries_def (G : WeightedQuiver V) (v₀ v_c : V) (hCN : HasCommonNode v₀ v_c) :
    outerSeries G v₀ v_c hCN =
      let _ := fintypeOuterCycle hCN
      ∑ o : OuterCycle v₀ v_c,
        PowerSeries.C (Polynomial.X ^ G.pathCombs o.1.1) * PowerSeries.X ^ G.pathLen o.1.1 := rfl

/-- Generating polynomial of inner cycles at `v_c` avoiding `v₀`. -/
@[expose] noncomputable def innerSeries (G : WeightedQuiver V) (v₀ v_c : V)
    (hCN : HasCommonNode v₀ v_c) : PowerSeries (Polynomial ℤ) :=
  let _ := fintypeInnerCycle hCN
  ∑ r : InnerCycle v₀ v_c,
    PowerSeries.C (Polynomial.X ^ G.pathCombs r.1.1) * PowerSeries.X ^ G.pathLen r.1.1

/-- Unfolding lemma for `innerSeries`. -/
theorem innerSeries_def (G : WeightedQuiver V) (v₀ v_c : V) (hCN : HasCommonNode v₀ v_c) :
    innerSeries G v₀ v_c hCN =
      let _ := fintypeInnerCycle hCN
      ∑ r : InnerCycle v₀ v_c,
        PowerSeries.C (Polynomial.X ^ G.pathCombs r.1.1) * PowerSeries.X ^ G.pathLen r.1.1 := rfl

/-- Generating polynomial of common circuits relative to `(v₀, v_c)`. -/
@[expose] noncomputable def commonCircuitSeries (G : WeightedQuiver V) (v₀ v_c : V)
    (hCN : HasCommonNode v₀ v_c) : PowerSeries (Polynomial ℤ) :=
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  ∑ cc : CommonCircuit v₀ v_c,
    PowerSeries.C (Polynomial.X ^ (G.pathCombs cc.1.1 + G.pathCombs cc.2.1)) *
      PowerSeries.X ^ (G.pathLen cc.1.1 + G.pathLen cc.2.1)

/-- Unfolding lemma for `commonCircuitSeries`. -/
theorem commonCircuitSeries_def (G : WeightedQuiver V) (v₀ v_c : V)
    (hCN : HasCommonNode v₀ v_c) :
    commonCircuitSeries G v₀ v_c hCN =
      let _ := fintypeFirstHalf hCN
      let _ := fintypeSecondHalf hCN
      ∑ cc : CommonCircuit v₀ v_c,
        PowerSeries.C (Polynomial.X ^ (G.pathCombs cc.1.1 + G.pathCombs cc.2.1)) *
          PowerSeries.X ^ (G.pathLen cc.1.1 + G.pathLen cc.2.1) := rfl

/-- Fundamental generating-series equation for a digraph with common node `v_c`:
`(1 - I - O + I * O - C) * walkSeries G v₀ = 1 - I`. -/
theorem commonNode_walkSeries_eq (G : WeightedQuiver V) {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) :
    ((1 - innerSeries G v₀ v_c hCN) * (1 - outerSeries G v₀ v_c hCN) -
        commonCircuitSeries G v₀ v_c hCN) * walkSeries G v₀ =
      1 - innerSeries G v₀ v_c hCN := by
  classical
  let instOut := fintypeOuterCycle hCN
  let instInn := fintypeInnerCycle hCN
  let instFH := fintypeFirstHalf hCN
  let instSH := fintypeSecondHalf hCN
  let lenO : OuterCycle v₀ v_c → ℕ := fun o ↦ G.pathLen o.1.1
  let combsO : OuterCycle v₀ v_c → ℕ := fun o ↦ G.pathCombs o.1.1
  let lenI : InnerCycle v₀ v_c → ℕ := fun r ↦ G.pathLen r.1.1
  let combsI : InnerCycle v₀ v_c → ℕ := fun r ↦ G.pathCombs r.1.1
  let lenFH : FirstHalf v₀ v_c → ℕ := fun a ↦ G.pathLen a.1
  let combsFH : FirstHalf v₀ v_c → ℕ := fun a ↦ G.pathCombs a.1
  let lenSH : SecondHalf v₀ v_c → ℕ := fun b ↦ G.pathLen b.1
  let combsSH : SecondHalf v₀ v_c → ℕ := fun b ↦ G.pathCombs b.1
  let instO_n := fintypeSubtypeOfFintype lenO
  let instI_n := fintypeSubtypeOfFintype lenI
  let instFH_n := fintypeSubtypeOfFintype lenFH
  let instSH_n := fintypeSubtypeOfFintype lenSH
  have hI_pos : ∀ r : InnerCycle v₀ v_c, 1 ≤ lenI r := fun r ↦ r.1.pathLen_pos G
  let instList := fintypeListOfLen lenI hI_pos
  let lenMid : List (InnerCycle v₀ v_c) × SecondHalf v₀ v_c → ℕ :=
    fun x ↦ listLen lenI x.1 + lenSH x.2
  let combsMid : List (InnerCycle v₀ v_c) × SecondHalf v₀ v_c → ℕ :=
    fun x ↦ listCombs combsI x.1 + combsSH x.2
  let lenCom : FirstHalf v₀ v_c × List (InnerCycle v₀ v_c) × SecondHalf v₀ v_c → ℕ :=
    fun x ↦ lenFH x.1 + lenMid x.2
  let combsCom : FirstHalf v₀ v_c × List (InnerCycle v₀ v_c) × SecondHalf v₀ v_c → ℕ :=
    fun x ↦ combsFH x.1 + combsMid x.2
  let instMid_n : ∀ n, Fintype { x // lenMid x = n } := fun n ↦
    Fintype.subtype
      ((Finset.range (n + 1)).biUnion fun d ↦
        ((listsOfLen lenI d) ×ˢ (Finset.univ : Finset (SecondHalf v₀ v_c))).filter
          fun x ↦ listLen lenI x.1 + lenSH x.2 = n)
      (fun x ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
          mem_listsOfLen_iff lenI hI_pos, Finset.mem_univ, and_true]
        refine ⟨fun ⟨_, _, _, hsum⟩ ↦ hsum, fun hsum ↦ ?_⟩
        change listLen lenI x.1 + lenSH x.2 = n at hsum
        exact ⟨listLen lenI x.1, by omega, rfl, hsum⟩)
  let instCom_n : ∀ n, Fintype { x // lenCom x = n } := fun n ↦
    Fintype.subtype
      ((Finset.univ : Finset (FirstHalf v₀ v_c)).biUnion fun a ↦
        (((Finset.range (n + 1)).biUnion fun d ↦
          (listsOfLen lenI d) ×ˢ (Finset.univ : Finset (SecondHalf v₀ v_c))).filter
            (fun y ↦ lenFH a + (listLen lenI y.1 + lenSH y.2) = n)).map
              ⟨fun y ↦ (a, y), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩)
      (fun x ↦ by
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map, Finset.mem_filter,
          Finset.mem_product, mem_listsOfLen_iff lenI hI_pos, Finset.mem_range, true_and]
        constructor
        · rintro ⟨a, y, ⟨_, hsum⟩, rfl⟩; exact hsum
        · intro hsum
          change lenFH x.1 + (listLen lenI x.2.1 + lenSH x.2.2) = n at hsum
          exact ⟨x.1, x.2, ⟨⟨listLen lenI x.2.1, by omega, rfl, trivial⟩, hsum⟩, rfl⟩)
  let instSum_n : ∀ n, Fintype { x // Sum.elim lenO lenCom x = n } := fun n ↦
    Fintype.ofEquiv ({ a // lenO a = n } ⊕ { b // lenCom b = n })
      { toFun := fun | Sum.inl ⟨a, h⟩ => ⟨Sum.inl a, h⟩ | Sum.inr ⟨b, h⟩ => ⟨Sum.inr b, h⟩
        invFun := fun | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, h⟩ | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, h⟩
        left_inv := fun x ↦ by rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
        right_inv := fun ⟨x, _⟩ ↦ by cases x <;> rfl }
  have hFR : firstReturnSeries G v₀ =
      @weightedSeries _ lenO combsO instO_n +
        @weightedSeries _ lenFH combsFH instFH_n *
          (@weightedSeries _ (listLen lenI) (listCombs combsI) instList *
            @weightedSeries _ lenSH combsSH instSH_n) := by
    have hcongr := @weightedSeries_congr
      (OuterCycle v₀ v_c ⊕ (FirstHalf v₀ v_c × List (InnerCycle v₀ v_c) × SecondHalf v₀ v_c))
      (FirstReturnCycle v₀)
      (Sum.elim lenO lenCom) (Sum.elim combsO combsCom)
      (fun c ↦ G.pathLen c.1) (fun c ↦ G.pathCombs c.1)
      instSum_n (fintypeFirstReturnOfLen G v₀)
      (firstReturnEquivOuterOrCommon hCN.ne).symm
      (fun
        | Sum.inl o => rfl
        | Sum.inr (a, L, b) => by
          dsimp only [firstReturnEquivOuterOrCommon, Sum.elim_inr, lenCom, lenMid, lenFH, lenSH,
            lenI, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk]
          rw [G.pathLen_comp, G.pathLen_comp]
          have hm_len : G.pathLen (WeightedQuiver.listFirstReturnToWalk v_c (L.map Subtype.val)) =
              listLen (fun r : InnerCycle v₀ v_c ↦ G.pathLen r.1.1) L := by
            induction L with
            | nil => rfl
            | cons d ds ih =>
              simp only [List.map_cons, WeightedQuiver.listFirstReturnToWalk_cons,
                G.pathLen_comp, listLen_cons, ih]
          rw [hm_len])
      (fun
        | Sum.inl o => rfl
        | Sum.inr (a, L, b) => by
          dsimp only [firstReturnEquivOuterOrCommon, Sum.elim_inr, combsCom, combsMid, combsFH,
            combsSH, combsI, Equiv.coe_fn_symm_mk]
          rw [G.pathCombs_comp, G.pathCombs_comp]
          have hm_combs : G.pathCombs (WeightedQuiver.listFirstReturnToWalk v_c
              (L.map Subtype.val)) =
              listCombs (fun r : InnerCycle v₀ v_c ↦ G.pathCombs r.1.1) L := by
            induction L with
            | nil => rfl
            | cons d ds ih =>
              simp only [List.map_cons, WeightedQuiver.listFirstReturnToWalk_cons,
                G.pathCombs_comp, listCombs_cons, ih]
          rw [hm_combs])
    have hsum := @weightedSeries_sum _ _ lenO combsO lenCom combsCom instO_n instCom_n instSum_n
    have hprod1 := @weightedSeries_prod _ _ lenFH combsFH lenMid combsMid
      instFH_n instMid_n instCom_n
    have hprod2 := @weightedSeries_prod _ _ (listLen lenI) (listCombs combsI) lenSH combsSH
      instList instSH_n instMid_n
    rw [firstReturnSeries_def, ← hcongr, hsum, hprod1, hprod2]
  have hO_eq : @weightedSeries _ lenO combsO instO_n = outerSeries G v₀ v_c hCN :=
    @weightedSeries_eq_sum _ instOut lenO combsO instO_n
  have hFH_eq : @weightedSeries _ lenFH combsFH instFH_n =
      ∑ a : FirstHalf v₀ v_c,
        PowerSeries.C (Polynomial.X ^ G.pathCombs a.1) * PowerSeries.X ^ G.pathLen a.1 :=
    @weightedSeries_eq_sum _ instFH lenFH combsFH instFH_n
  have hSH_eq : @weightedSeries _ lenSH combsSH instSH_n =
      ∑ b : SecondHalf v₀ v_c,
        PowerSeries.C (Polynomial.X ^ G.pathCombs b.1) * PowerSeries.X ^ G.pathLen b.1 :=
    @weightedSeries_eq_sum _ instSH lenSH combsSH instSH_n
  have hI_eq : @weightedSeries _ lenI combsI instI_n = innerSeries G v₀ v_c hCN :=
    @weightedSeries_eq_sum _ instInn lenI combsI instI_n
  let Lser := @weightedSeries _ (listLen lenI) (listCombs combsI) instList
  have hlist : Lser = 1 + innerSeries G v₀ v_c hCN * Lser := by
    simpa [Lser, hI_eq] using @weightedSeries_list _ _ lenI combsI hI_pos instI_n
  have hL_inv : (1 - innerSeries G v₀ v_c hCN) * Lser = 1 := by
    calc (1 - innerSeries G v₀ v_c hCN) * Lser
        = Lser - innerSeries G v₀ v_c hCN * Lser := by ring
      _ = (1 + innerSeries G v₀ v_c hCN * Lser) - innerSeries G v₀ v_c hCN * Lser := by
          nth_rw 1 [hlist]
      _ = 1 := by ring
  have hCC_eq :
      (@weightedSeries _ lenFH combsFH instFH_n) * (@weightedSeries _ lenSH combsSH instSH_n) =
        commonCircuitSeries G v₀ v_c hCN := by
    rw [hFH_eq, hSH_eq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun cc _ ↦ ?_
    calc (PowerSeries.C (Polynomial.X ^ G.pathCombs cc.1.1) * PowerSeries.X ^ G.pathLen cc.1.1) *
          (PowerSeries.C (Polynomial.X ^ G.pathCombs cc.2.1) * PowerSeries.X ^ G.pathLen cc.2.1)
        = (PowerSeries.C (Polynomial.X ^ G.pathCombs cc.1.1) *
            PowerSeries.C (Polynomial.X ^ G.pathCombs cc.2.1)) *
            (PowerSeries.X ^ G.pathLen cc.1.1 * PowerSeries.X ^ G.pathLen cc.2.1) := by ring
      _ = PowerSeries.C (Polynomial.X ^ (G.pathCombs cc.1.1 + G.pathCombs cc.2.1)) *
            PowerSeries.X ^ (G.pathLen cc.1.1 + G.pathLen cc.2.1) := by
          rw [← map_mul, ← pow_add, ← pow_add]
  have hmain := one_sub_firstReturnSeries_mul_walkSeries G v₀
  rw [hFR, hO_eq] at hmain
  have hmul := congrArg ((1 - innerSeries G v₀ v_c hCN) * ·) hmain
  have hL_term : (1 - innerSeries G v₀ v_c hCN) *
      (1 - (outerSeries G v₀ v_c hCN + @weightedSeries _ lenFH combsFH instFH_n *
        (Lser * @weightedSeries _ lenSH combsSH instSH_n))) =
      (1 - innerSeries G v₀ v_c hCN) * (1 - outerSeries G v₀ v_c hCN) -
        commonCircuitSeries G v₀ v_c hCN := by
    calc (1 - innerSeries G v₀ v_c hCN) *
          (1 - (outerSeries G v₀ v_c hCN + @weightedSeries _ lenFH combsFH instFH_n *
            (Lser * @weightedSeries _ lenSH combsSH instSH_n)))
        = (1 - innerSeries G v₀ v_c hCN) * (1 - outerSeries G v₀ v_c hCN) -
            ((1 - innerSeries G v₀ v_c hCN) * Lser) *
              ((@weightedSeries _ lenFH combsFH instFH_n) *
                (@weightedSeries _ lenSH combsSH instSH_n)) := by ring
      _ = (1 - innerSeries G v₀ v_c hCN) * (1 - outerSeries G v₀ v_c hCN) -
            commonCircuitSeries G v₀ v_c hCN := by rw [hL_inv, one_mul, hCC_eq]
  rw [← mul_assoc, hL_term, mul_one] at hmul
  exact hmul

/-- Theorem `\label{T:CN}`, Eq. `\label{e:CNBnk}`: recurrence relation for comb-weighted closed
walks `B_{n,k} = walkCombsCountZ G v₀ n k` in a finite weighted directed pseudograph with common
node `v_c`. -/
theorem commonNode_walkCombsCountZ_rec (G : WeightedQuiver V) {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) (n k : ℤ) :
    let _ := fintypeInnerCycle hCN
    let _ := fintypeOuterCycle hCN
    let _ := fintypeFirstHalf hCN
    let _ := fintypeSecondHalf hCN
    (walkCombsCountZ G v₀ n k : ℤ) =
      (if n = 0 ∧ k = 0 then 1 else 0) +
      ∑ r : InnerCycle v₀ v_c,
        ((walkCombsCountZ G v₀ (n - G.pathLen r.1.1) (k - G.pathCombs r.1.1) : ℤ) -
          if n = G.pathLen r.1.1 ∧ k = G.pathCombs r.1.1 then 1 else 0) +
      ∑ o : OuterCycle v₀ v_c,
        ((walkCombsCountZ G v₀ (n - G.pathLen o.1.1) (k - G.pathCombs o.1.1) : ℤ) -
          ∑ r : InnerCycle v₀ v_c,
            (walkCombsCountZ G v₀ (n - G.pathLen o.1.1 - G.pathLen r.1.1)
              (k - G.pathCombs o.1.1 - G.pathCombs r.1.1) : ℤ)) +
      ∑ cc : CommonCircuit v₀ v_c,
        (walkCombsCountZ G v₀ (n - (G.pathLen cc.1.1 + G.pathLen cc.2.1))
          (k - (G.pathCombs cc.1.1 + G.pathCombs cc.2.1)) : ℤ) := by
  let _ := fintypeInnerCycle hCN
  let _ := fintypeOuterCycle hCN
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  have hw : walkSeries G v₀ =
      (1 - innerSeries G v₀ v_c hCN) +
        (innerSeries G v₀ v_c hCN + outerSeries G v₀ v_c hCN -
          innerSeries G v₀ v_c hCN * outerSeries G v₀ v_c hCN +
          commonCircuitSeries G v₀ v_c hCN) * walkSeries G v₀ := by
    have h := commonNode_walkSeries_eq G hCN
    calc walkSeries G v₀
        = (1 - innerSeries G v₀ v_c hCN) +
            (walkSeries G v₀ - ((1 - innerSeries G v₀ v_c hCN) *
              (1 - outerSeries G v₀ v_c hCN) - commonCircuitSeries G v₀ v_c hCN) *
              walkSeries G v₀) := by rw [h]; ring
      _ = _ := by ring
  have hcoeff := congrArg (fun F ↦ seriesCoeffZ F n k) hw
  simp only [seriesCoeffZ_walkSeries, seriesCoeffZ_add, seriesCoeffZ_sub, seriesCoeffZ_one,
    add_mul, sub_mul] at hcoeff
  rw [hcoeff]
  simp only [innerSeries, outerSeries, commonCircuitSeries, Finset.sum_mul, Finset.mul_sum,
    seriesCoeffZ_sum, seriesCoeffZ_monomial]
  have hmul₁ : ∀ L K : ℕ,
      seriesCoeffZ
        ((PowerSeries.C (Polynomial.X ^ K) * PowerSeries.X ^ L) * walkSeries G v₀) n k =
      (walkCombsCountZ G v₀ (n - L) (k - K) : ℤ) := fun L K ↦ by
    rw [mul_comm, seriesCoeffZ_mul_monomial, seriesCoeffZ_walkSeries]
  have hmul : ∀ (o : OuterCycle v₀ v_c) (r : InnerCycle v₀ v_c),
      seriesCoeffZ
        ((PowerSeries.C (Polynomial.X ^ G.pathCombs r.1.1) * PowerSeries.X ^ G.pathLen r.1.1 *
          (PowerSeries.C (Polynomial.X ^ G.pathCombs o.1.1) * PowerSeries.X ^ G.pathLen o.1.1)) *
          walkSeries G v₀) n k =
      (walkCombsCountZ G v₀ (n - G.pathLen o.1.1 - G.pathLen r.1.1)
        (k - G.pathCombs o.1.1 - G.pathCombs r.1.1) : ℤ) := by
    intro o r
    have hmon :
        (PowerSeries.C (Polynomial.X ^ G.pathCombs r.1.1) * PowerSeries.X ^ G.pathLen r.1.1 *
          (PowerSeries.C (Polynomial.X ^ G.pathCombs o.1.1) * PowerSeries.X ^ G.pathLen o.1.1) :
            PowerSeries (Polynomial ℤ)) =
        PowerSeries.C (Polynomial.X ^ (G.pathCombs o.1.1 + G.pathCombs r.1.1)) *
          PowerSeries.X ^ (G.pathLen o.1.1 + G.pathLen r.1.1) := by
      rw [mul_mul_mul_comm, ← map_mul, ← pow_add, ← pow_add, add_comm (G.pathCombs r.1.1),
        add_comm (G.pathLen r.1.1)]
    rw [hmon, mul_comm, seriesCoeffZ_mul_monomial, seriesCoeffZ_walkSeries]
    push_cast; ring_nf
  simp only [hmul₁, hmul, Nat.cast_add, sub_add_eq_sub_sub, Finset.sum_sub_distrib]
  ring

/-- Theorem `\label{T:CN}`, Eq. `\label{e:CNBn}`: recurrence relation for total closed walks
`B_n = walkCountZ G v₀ n` in a finite weighted directed pseudograph with common node `v_c`. -/
theorem commonNode_walkCountZ_rec (G : WeightedQuiver V) {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) (n : ℤ) :
    let _ := fintypeInnerCycle hCN
    let _ := fintypeOuterCycle hCN
    let _ := fintypeFirstHalf hCN
    let _ := fintypeSecondHalf hCN
    (walkCountZ G v₀ n : ℤ) =
      (if n = 0 then 1 else 0) +
      ∑ r : InnerCycle v₀ v_c,
        ((walkCountZ G v₀ (n - G.pathLen r.1.1) : ℤ) - if n = G.pathLen r.1.1 then 1 else 0) +
      ∑ o : OuterCycle v₀ v_c,
        ((walkCountZ G v₀ (n - G.pathLen o.1.1) : ℤ) -
          ∑ r : InnerCycle v₀ v_c,
            (walkCountZ G v₀ (n - G.pathLen o.1.1 - G.pathLen r.1.1) : ℤ)) +
      ∑ cc : CommonCircuit v₀ v_c,
        (walkCountZ G v₀ (n - (G.pathLen cc.1.1 + G.pathLen cc.2.1)) : ℤ) := by
  let _ := fintypeInnerCycle hCN
  let _ := fintypeOuterCycle hCN
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  have hw : walkSeries G v₀ =
      (1 - innerSeries G v₀ v_c hCN) +
        (innerSeries G v₀ v_c hCN + outerSeries G v₀ v_c hCN -
          innerSeries G v₀ v_c hCN * outerSeries G v₀ v_c hCN +
          commonCircuitSeries G v₀ v_c hCN) * walkSeries G v₀ := by
    have h := commonNode_walkSeries_eq G hCN
    calc walkSeries G v₀
        = (1 - innerSeries G v₀ v_c hCN) +
            (walkSeries G v₀ - ((1 - innerSeries G v₀ v_c hCN) *
              (1 - outerSeries G v₀ v_c hCN) - commonCircuitSeries G v₀ v_c hCN) *
              walkSeries G v₀) := by rw [h]; ring
      _ = _ := by ring
  let φ := Polynomial.evalRingHom (1 : ℤ)
  have hmap := congrArg (PowerSeries.map φ) hw
  have h1 : ∀ a b : ℕ, (PowerSeries.map φ) (PowerSeries.C (Polynomial.X ^ a) * PowerSeries.X ^ b) =
      PowerSeries.X ^ b := fun a b ↦ by
    simp [φ]
  simp only [map_add, map_sub, map_mul, map_one, innerSeries, outerSeries, commonCircuitSeries,
    map_sum, h1] at hmap
  rw [← walkCountSeries_def] at hmap
  have hcoeff := congrArg (fun F ↦ seriesCoeffZ₁ F n) hmap
  simp only [seriesCoeffZ₁_walkCountSeries, seriesCoeffZ₁_add, seriesCoeffZ₁_sub,
    seriesCoeffZ₁_one, add_mul, sub_mul, Finset.sum_mul, seriesCoeffZ₁_sum,
    seriesCoeffZ₁_X_pow] at hcoeff
  rw [hcoeff]
  have hmul₁ : ∀ L : ℕ, seriesCoeffZ₁ (PowerSeries.X ^ L * walkCountSeries G v₀) n =
      (walkCountZ G v₀ (n - L) : ℤ) := fun L ↦ by
    rw [mul_comm, seriesCoeffZ₁_mul_X_pow, seriesCoeffZ₁_walkCountSeries]
  have hmul : ∀ (o : OuterCycle v₀ v_c) (r : InnerCycle v₀ v_c),
      seriesCoeffZ₁
        ((PowerSeries.X ^ G.pathLen r.1.1 * PowerSeries.X ^ G.pathLen o.1.1) *
          walkCountSeries G v₀) n =
      (walkCountZ G v₀ (n - G.pathLen o.1.1 - G.pathLen r.1.1) : ℤ) := by
    intro o r
    rw [← pow_add, add_comm (G.pathLen r.1.1), mul_comm, seriesCoeffZ₁_mul_X_pow,
      seriesCoeffZ₁_walkCountSeries]
    push_cast; ring_nf
  simp only [Finset.mul_sum, Finset.sum_mul, seriesCoeffZ₁_sum, hmul₁, hmul, Nat.cast_add,
    sub_add_eq_sub_sub, Finset.sum_sub_distrib]
  have hcomm :
      (∑ r : InnerCycle v₀ v_c, ∑ o : OuterCycle v₀ v_c,
        (walkCountZ G v₀ (n - G.pathLen o.1.1 - G.pathLen r.1.1) : ℤ)) =
      ∑ o : OuterCycle v₀ v_c, ∑ r : InnerCycle v₀ v_c,
        (walkCountZ G v₀ (n - G.pathLen o.1.1 - G.pathLen r.1.1) : ℤ) :=
    Finset.sum_comm
  rw [hcomm]
  ring

/-- Indexed `Fin`-parameterized form of Eq. `\label{e:CNBnk}` under explicit enumerations of inner
cycles (`Fin N`), outer cycles (`Fin N_o`), and common circuits (`Fin N_c`). -/
theorem commonNode_walkCombsCountZ_rec_fin (G : WeightedQuiver V) {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) {N N_o N_c : ℕ}
    (eI : Fin N ≃ InnerCycle v₀ v_c) (eO : Fin N_o ≃ OuterCycle v₀ v_c)
    (eC : Fin N_c ≃ CommonCircuit v₀ v_c) (n k : ℤ) :
    let L := fun r : Fin N ↦ G.pathLen (eI r).1.1
    let K := fun r : Fin N ↦ G.pathCombs (eI r).1.1
    let lO := fun i : Fin N_o ↦ G.pathLen (eO i).1.1
    let kO := fun i : Fin N_o ↦ G.pathCombs (eO i).1.1
    let lC := fun i : Fin N_c ↦ G.pathLen (eC i).1.1 + G.pathLen (eC i).2.1
    let kC := fun i : Fin N_c ↦ G.pathCombs (eC i).1.1 + G.pathCombs (eC i).2.1
    (walkCombsCountZ G v₀ n k : ℤ) =
      (if n = 0 ∧ k = 0 then 1 else 0) +
      ∑ r : Fin N,
        ((walkCombsCountZ G v₀ (n - L r) (k - K r) : ℤ) -
          if n = L r ∧ k = K r then 1 else 0) +
      ∑ i : Fin N_o,
        ((walkCombsCountZ G v₀ (n - lO i) (k - kO i) : ℤ) -
          ∑ r : Fin N, (walkCombsCountZ G v₀ (n - lO i - L r) (k - kO i - K r) : ℤ)) +
      ∑ i : Fin N_c, (walkCombsCountZ G v₀ (n - lC i) (k - kC i) : ℤ) := by
  let _ := fintypeInnerCycle hCN
  let _ := fintypeOuterCycle hCN
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  rw [commonNode_walkCombsCountZ_rec G hCN n k]
  simp_rw [← Fintype.sum_equiv eI _ _ (fun _ ↦ rfl)]
  rw [← Fintype.sum_equiv eO _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv eC _ _ (fun _ ↦ rfl)]
  simp only [Nat.cast_add]

/-- Indexed `Fin`-parameterized form of Eq. `\label{e:CNBn}` under explicit enumerations of inner
cycles (`Fin N`), outer cycles (`Fin N_o`), and common circuits (`Fin N_c`). -/
theorem commonNode_walkCountZ_rec_fin (G : WeightedQuiver V) {v₀ v_c : V}
    (hCN : HasCommonNode v₀ v_c) {N N_o N_c : ℕ}
    (eI : Fin N ≃ InnerCycle v₀ v_c) (eO : Fin N_o ≃ OuterCycle v₀ v_c)
    (eC : Fin N_c ≃ CommonCircuit v₀ v_c) (n : ℤ) :
    let L := fun r : Fin N ↦ G.pathLen (eI r).1.1
    let lO := fun i : Fin N_o ↦ G.pathLen (eO i).1.1
    let lC := fun i : Fin N_c ↦ G.pathLen (eC i).1.1 + G.pathLen (eC i).2.1
    (walkCountZ G v₀ n : ℤ) =
      (if n = 0 then 1 else 0) +
      ∑ r : Fin N, ((walkCountZ G v₀ (n - L r) : ℤ) - if n = L r then 1 else 0) +
      ∑ i : Fin N_o,
        ((walkCountZ G v₀ (n - lO i) : ℤ) -
          ∑ r : Fin N, (walkCountZ G v₀ (n - lO i - L r) : ℤ)) +
      ∑ i : Fin N_c, (walkCountZ G v₀ (n - lC i) : ℤ) := by
  let _ := fintypeInnerCycle hCN
  let _ := fintypeOuterCycle hCN
  let _ := fintypeFirstHalf hCN
  let _ := fintypeSecondHalf hCN
  rw [commonNode_walkCountZ_rec G hCN n]
  simp_rw [← Fintype.sum_equiv eI _ _ (fun _ ↦ rfl)]
  rw [← Fintype.sum_equiv eO _ _ (fun _ ↦ rfl), ← Fintype.sum_equiv eC _ _ (fun _ ↦ rfl)]
  simp only [Nat.cast_add]

end GeneratingSeries

end Papers.arxiv_2209_01377
