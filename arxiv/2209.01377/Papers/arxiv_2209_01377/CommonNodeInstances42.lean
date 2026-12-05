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

public import Papers.arxiv_2209_01377.Basic
public import Papers.arxiv_2209_01377.WeightedQuiver
public import Papers.arxiv_2209_01377.MetatileDigraph
public import Papers.arxiv_2209_01377.CommonNodeDigraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Common-Node Digraph Instantiation for `(m, t) = (4, 2)`

Formalization of the `(m, t) = (4, 2)` metatile digraph recurrence identities from Section 6
(`\label{s:idn}`, lines 1024–1104) of Michael A. Allen, *On a Two-Parameter Family of
Generalizations of Pascal's Triangle* (`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.S42`, `Papers.arxiv_2209_01377.S42_closed`:
  the 8-vertex reachable state set of `MetatileState 4 2` and its closure under outgoing arcs.
- `Papers.arxiv_2209_01377.hasCommonNode_4_2`:
  proof that `001` (`{2}`) is a common node for `0` (`∅`) in `SubVertex S42`.
- `Papers.arxiv_2209_01377.innerCycleEquiv_4_2`, `Papers.arxiv_2209_01377.outerCycleEquiv_4_2`,
  `Papers.arxiv_2209_01377.firstHalfEquiv_4_2`,
  `Papers.arxiv_2209_01377.secondHalfEquiv_4_2`,
  `Papers.arxiv_2209_01377.commonCircuitEquiv_4_2`:
  exact enumerations of the 3 inner cycles, 5 outer cycles, 2 first halves, 4 second halves, and
  8 common circuits.
- `Papers.arxiv_2209_01377.chb_rec_4_2`: recurrence for $\langle n \mid k \rangle_{4,2}$.
- `Papers.arxiv_2209_01377.rowSum_rec_4_2`: row-sum recurrence for `(4, 2)`.
- `Papers.arxiv_2209_01377.antidiagSum_rec_4_2`: `(1, 1)`-antidiagonal-sum recurrence for
  `(4, 2)`.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 6 (`\label{s:idn}`, lines 1024–1104): Identities `\label{I:rr42}`, and `\label{I:A42}`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Reachable 8-State Subquiver for `(m, t) = (4, 2)` -/

/-- Reachable 8-vertex set of the `(4, 2)` metatile digraph:
`∅`, `{3}`, `{2,3}`, `{2}`, `{1,2,3}`, `{1,2}`, `{1,3}`, `{1}`. -/
@[expose] def S42 : Finset (MetatileState 4 2) :=
  {metatileZero 4 2, ⟨{3}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{2}, by decide⟩,
    ⟨{1, 2, 3}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1}, by decide⟩}

/-- Unfolding lemma for `S42`. -/
theorem S42_def :
    S42 =
      {metatileZero 4 2, ⟨{3}, by decide⟩, ⟨{2, 3}, by decide⟩, ⟨{2}, by decide⟩,
        ⟨{1, 2, 3}, by decide⟩, ⟨{1, 2}, by decide⟩, ⟨{1, 3}, by decide⟩, ⟨{1}, by decide⟩} :=
  rfl

private abbrev m0 : MetatileState 4 2 := metatileZero 4 2
private abbrev m1 : MetatileState 4 2 := ⟨{1}, by decide⟩
private abbrev m2 : MetatileState 4 2 := ⟨{1, 2, 3}, by decide⟩
private abbrev m3 : MetatileState 4 2 := ⟨{2}, by decide⟩
private abbrev m4 : MetatileState 4 2 := ⟨{3}, by decide⟩
private abbrev m5 : MetatileState 4 2 := ⟨{1, 3}, by decide⟩
private abbrev m6 : MetatileState 4 2 := ⟨{1, 2}, by decide⟩
private abbrev m7 : MetatileState 4 2 := ⟨{2, 3}, by decide⟩

private lemma mem_S42_m0 : m0 ∈ S42 := by rw [S42_def]; simp
private lemma mem_S42_m1 : m1 ∈ S42 := by rw [S42_def]; simp
private lemma mem_S42_m2 : m2 ∈ S42 := by rw [S42_def]; simp
private lemma mem_S42_m3 : m3 ∈ S42 := by rw [S42_def]; simp
private lemma mem_S42_m4 : m4 ∈ S42 := by rw [S42_def]; simp
private lemma mem_S42_m5 : m5 ∈ S42 := by rw [S42_def]; simp
private lemma mem_S42_m6 : m6 ∈ S42 := by rw [S42_def]; simp
private lemma mem_S42_m7 : m7 ∈ S42 := by rw [S42_def]; simp

private lemma canPlaceComb_4_2 (u : MetatileState 4 2) : canPlaceComb 4 2 u := by
  rw [canPlaceComb_iff]
  intro q hq1 hq2 hmem
  have hq : q = 1 := by omega
  subst hq
  have := (Finset.mem_Icc.mp (u.prop hmem)).2
  omega

private lemma stepSquare_m0 : stepSquare 4 2 m0 = m0 := by decide
private lemma stepSquare_m1 : stepSquare 4 2 m1 = m0 := by decide
private lemma stepSquare_m2 : stepSquare 4 2 m2 = m0 := by decide
private lemma stepSquare_m3 : stepSquare 4 2 m3 = m1 := by decide
private lemma stepSquare_m4 : stepSquare 4 2 m4 = m3 := by decide
private lemma stepSquare_m5 : stepSquare 4 2 m5 = m1 := by decide
private lemma stepSquare_m6 : stepSquare 4 2 m6 = m0 := by decide
private lemma stepSquare_m7 : stepSquare 4 2 m7 = m6 := by decide

private lemma stepComb_m0 : stepComb 4 2 m0 = m4 := by decide
private lemma stepComb_m1 : stepComb 4 2 m1 = m3 := by decide
private lemma stepComb_m2 : stepComb 4 2 m2 = m0 := by decide
private lemma stepComb_m3 : stepComb 4 2 m3 = m5 := by decide
private lemma stepComb_m4 : stepComb 4 2 m4 = m7 := by decide
private lemma stepComb_m5 : stepComb 4 2 m5 = m6 := by decide
private lemma stepComb_m6 : stepComb 4 2 m6 = m1 := by decide
private lemma stepComb_m7 : stepComb 4 2 m7 = m2 := by decide

/-- Closure of `S42` under all outgoing arcs of the `(4, 2)` metatile digraph. -/
theorem S42_closed {a b : MetatileState 4 2} (ha : a ∈ S42) (e : a ⟶ b) : b ∈ S42 := by
  simp only [S42_def, Finset.mem_insert, Finset.mem_singleton] at ha
  cases e with
  | square h =>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst h
    exacts [stepSquare_m0 ▸ mem_S42_m0, stepSquare_m4 ▸ mem_S42_m3,
      stepSquare_m7 ▸ mem_S42_m6, stepSquare_m3 ▸ mem_S42_m1,
      stepSquare_m2 ▸ mem_S42_m0, stepSquare_m6 ▸ mem_S42_m0,
      stepSquare_m5 ▸ mem_S42_m1, stepSquare_m1 ▸ mem_S42_m0]
  | comb _ h =>
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> subst h
    exacts [stepComb_m0 ▸ mem_S42_m4, stepComb_m4 ▸ mem_S42_m7,
      stepComb_m7 ▸ mem_S42_m2, stepComb_m3 ▸ mem_S42_m5,
      stepComb_m2 ▸ mem_S42_m0, stepComb_m6 ▸ mem_S42_m1,
      stepComb_m5 ▸ mem_S42_m6, stepComb_m1 ▸ mem_S42_m3]

/-! ### Common Node `001` (`{2}`) via Rank Function -/

private abbrev v0 : SubVertex S42 := ⟨m0, mem_S42_m0⟩
private abbrev v1 : SubVertex S42 := ⟨m1, mem_S42_m1⟩
private abbrev v2 : SubVertex S42 := ⟨m2, mem_S42_m2⟩
private abbrev v3 : SubVertex S42 := ⟨m3, mem_S42_m3⟩
private abbrev v4 : SubVertex S42 := ⟨m4, mem_S42_m4⟩
private abbrev v5 : SubVertex S42 := ⟨m5, mem_S42_m5⟩
private abbrev v6 : SubVertex S42 := ⟨m6, mem_S42_m6⟩
private abbrev v7 : SubVertex S42 := ⟨m7, mem_S42_m7⟩

private lemma subVertex_cases (u : SubVertex S42) :
    u = v0 ∨ u = v4 ∨ u = v7 ∨ u = v3 ∨ u = v2 ∨ u = v6 ∨ u = v5 ∨ u = v1 := by
  have hu := u.mem
  simp only [S42_def, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h | h | h | h | h | h | h
  · exact Or.inl (SubVertex.ext h)
  · exact Or.inr (Or.inl (SubVertex.ext h))
  · exact Or.inr (Or.inr (Or.inl (SubVertex.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (SubVertex.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (SubVertex.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (SubVertex.ext h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (SubVertex.ext h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (SubVertex.ext h)))))))

private def rank42 (u : SubVertex S42) : ℕ :=
  if u = v4 then 4 else if u = v7 then 3 else if u = v5 then 2 else if u = v6 then 1 else 0

/-- Node `001` (`{2}`) is a common node for `0` (`∅`) in the reachable `(4, 2)` metatile
subquiver `SubVertex S42`. -/
theorem hasCommonNode_4_2 :
    HasCommonNode (⟨metatileZero 4 2, by decide⟩ : SubVertex S42)
      ⟨⟨{2}, by decide⟩, by decide⟩ := by
  change HasCommonNode v0 v3
  refine hasCommonNode_of_rank (by decide : v3 ≠ v0) rank42 ?_
  intro u w hu0 hu3 hw0 hw3 ⟨e⟩
  rcases subVertex_cases u with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hu0
  · cases e with
    | square h => exact absurd (SubVertex.ext (h.symm.trans stepSquare_m4)) hw3
    | comb _ h => obtain rfl : w = v7 := SubVertex.ext (h.symm.trans stepComb_m4); decide
  · cases e with
    | square h => obtain rfl : w = v6 := SubVertex.ext (h.symm.trans stepSquare_m7); decide
    | comb _ h => obtain rfl : w = v2 := SubVertex.ext (h.symm.trans stepComb_m7); decide
  · exact absurd rfl hu3
  · cases e with
    | square h => exact absurd (SubVertex.ext (h.symm.trans stepSquare_m2)) hw0
    | comb _ h => exact absurd (SubVertex.ext (h.symm.trans stepComb_m2)) hw0
  · cases e with
    | square h => exact absurd (SubVertex.ext (h.symm.trans stepSquare_m6)) hw0
    | comb _ h => obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepComb_m6); decide
  · cases e with
    | square h => obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepSquare_m5); decide
    | comb _ h => obtain rfl : w = v6 := SubVertex.ext (h.symm.trans stepComb_m5); decide
  · cases e with
    | square h => exact absurd (SubVertex.ext (h.symm.trans stepSquare_m1)) hw0
    | comb _ h => exact absurd (SubVertex.ext (h.symm.trans stepComb_m1)) hw3

/-! ### Cycle, Half-Circuit, and Common-Circuit Enumerations -/

private abbrev e00S : v0 ⟶ v0 := MetatileArc.square stepSquare_m0
private abbrev e04C : v0 ⟶ v4 := MetatileArc.comb (canPlaceComb_4_2 m0) stepComb_m0
private abbrev e10S : v1 ⟶ v0 := MetatileArc.square stepSquare_m1
private abbrev e13C : v1 ⟶ v3 := MetatileArc.comb (canPlaceComb_4_2 m1) stepComb_m1
private abbrev e20S : v2 ⟶ v0 := MetatileArc.square stepSquare_m2
private abbrev e20C : v2 ⟶ v0 := MetatileArc.comb (canPlaceComb_4_2 m2) stepComb_m2
private abbrev e31S : v3 ⟶ v1 := MetatileArc.square stepSquare_m3
private abbrev e35C : v3 ⟶ v5 := MetatileArc.comb (canPlaceComb_4_2 m3) stepComb_m3
private abbrev e43S : v4 ⟶ v3 := MetatileArc.square stepSquare_m4
private abbrev e47C : v4 ⟶ v7 := MetatileArc.comb (canPlaceComb_4_2 m4) stepComb_m4
private abbrev e51S : v5 ⟶ v1 := MetatileArc.square stepSquare_m5
private abbrev e56C : v5 ⟶ v6 := MetatileArc.comb (canPlaceComb_4_2 m5) stepComb_m5
private abbrev e60S : v6 ⟶ v0 := MetatileArc.square stepSquare_m6
private abbrev e61C : v6 ⟶ v1 := MetatileArc.comb (canPlaceComb_4_2 m6) stepComb_m6
private abbrev e76S : v7 ⟶ v6 := MetatileArc.square stepSquare_m7
private abbrev e72C : v7 ⟶ v2 := MetatileArc.comb (canPlaceComb_4_2 m7) stepComb_m7

private lemma notMem_vertices_of_comp {V : Type*} [Quiver V] {u w t x : V}
    {e : u ⟶ w} {q : Quiver.Path w t} (hx : x ∉ (e.toPath.comp q).vertices) :
    x ∉ q.vertices := by
  rw [vertices_toPath_comp, List.mem_cons] at hx
  exact fun h ↦ hx (Or.inr h)

private lemma notMem_dropLast_of_comp {V : Type*} [Quiver V] {u w t x : V}
    {e : u ⟶ w} {q : Quiver.Path w t} (hx : x ∉ (e.toPath.comp q).vertices.dropLast) :
    x ∉ q.vertices.dropLast := by
  rw [vertices_toPath_comp, List.dropLast_cons_of_ne_nil (Quiver.Path.vertices_ne_nil q),
    List.mem_cons] at hx
  exact fun h ↦ hx (Or.inr h)

private lemma absurd_avoid_edge {u w t a : SubVertex S42} {e : u ⟶ w} {q' : Quiver.Path w t}
    (ha : a ∉ (e.toPath.comp q').vertices) (hw : w.val = a.val) : False := by
  obtain rfl : w = a := SubVertex.ext hw
  exact absurd (Quiver.Path.start_mem_vertices q') (notMem_vertices_of_comp ha)

private abbrev p13_0 : Quiver.Path v1 v3 := e13C.toPath
private abbrev p63_0 : Quiver.Path v6 v3 := e61C.toPath.comp p13_0
private abbrev p53_0 : Quiver.Path v5 v3 := e51S.toPath.comp p13_0
private abbrev p53_1 : Quiver.Path v5 v3 := e56C.toPath.comp p63_0
private abbrev p73_0 : Quiver.Path v7 v3 := e76S.toPath.comp p63_0
private abbrev p43_0 : Quiver.Path v4 v3 := e43S.toPath
private abbrev p43_1 : Quiver.Path v4 v3 := e47C.toPath.comp p73_0

private lemma path_v1_v3 {q : Quiver.Path v1 v3}
    (hv0 : v0 ∉ q.vertices) (hv3 : v3 ∉ q.vertices.dropLast) : q = p13_0 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v1 ≠ v3) q
  cases e with
  | square h => exact (absurd_avoid_edge hv0 (h.symm.trans stepSquare_m1)).elim
  | comb _ h =>
    obtain rfl : w = v3 := SubVertex.ext (h.symm.trans stepComb_m1)
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hv3); rfl

private lemma path_v2_v3 {q : Quiver.Path v2 v3} (hv0 : v0 ∉ q.vertices) : False := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v2 ≠ v3) q
  cases e with
  | square h => exact absurd_avoid_edge hv0 (h.symm.trans stepSquare_m2)
  | comb _ h => exact absurd_avoid_edge hv0 (h.symm.trans stepComb_m2)

private lemma path_v6_v3 {q : Quiver.Path v6 v3}
    (hv0 : v0 ∉ q.vertices) (hv3 : v3 ∉ q.vertices.dropLast) : q = p63_0 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v6 ≠ v3) q
  cases e with
  | square h => exact (absurd_avoid_edge hv0 (h.symm.trans stepSquare_m6)).elim
  | comb _ h =>
    obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepComb_m6)
    rw [path_v1_v3 (notMem_vertices_of_comp hv0) (notMem_dropLast_of_comp hv3)]

private lemma path_v5_v3 {q : Quiver.Path v5 v3}
    (hv0 : v0 ∉ q.vertices) (hv3 : v3 ∉ q.vertices.dropLast) : q = p53_0 ∨ q = p53_1 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v5 ≠ v3) q
  cases e with
  | square h =>
    obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepSquare_m5)
    rw [path_v1_v3 (notMem_vertices_of_comp hv0) (notMem_dropLast_of_comp hv3)]; exact Or.inl rfl
  | comb _ h =>
    obtain rfl : w = v6 := SubVertex.ext (h.symm.trans stepComb_m5)
    rw [path_v6_v3 (notMem_vertices_of_comp hv0) (notMem_dropLast_of_comp hv3)]; exact Or.inr rfl

private lemma path_v7_v3 {q : Quiver.Path v7 v3}
    (hv0 : v0 ∉ q.vertices) (hv3 : v3 ∉ q.vertices.dropLast) : q = p73_0 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v7 ≠ v3) q
  cases e with
  | square h =>
    obtain rfl : w = v6 := SubVertex.ext (h.symm.trans stepSquare_m7)
    rw [path_v6_v3 (notMem_vertices_of_comp hv0) (notMem_dropLast_of_comp hv3)]
  | comb _ h =>
    obtain rfl : w = v2 := SubVertex.ext (h.symm.trans stepComb_m7)
    exact (path_v2_v3 (notMem_vertices_of_comp hv0)).elim

private lemma path_v4_v3 {q : Quiver.Path v4 v3}
    (hv0 : v0 ∉ q.vertices) (hv3 : v3 ∉ q.vertices.dropLast) : q = p43_0 ∨ q = p43_1 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v4 ≠ v3) q
  cases e with
  | square h =>
    obtain rfl : w = v3 := SubVertex.ext (h.symm.trans stepSquare_m4)
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hv3); exact Or.inl rfl
  | comb _ h =>
    obtain rfl : w = v7 := SubVertex.ext (h.symm.trans stepComb_m4)
    rw [path_v7_v3 (notMem_vertices_of_comp hv0) (notMem_dropLast_of_comp hv3)]; exact Or.inr rfl

private abbrev p10_0 : Quiver.Path v1 v0 := e10S.toPath
private abbrev p20_0 : Quiver.Path v2 v0 := e20S.toPath
private abbrev p20_1 : Quiver.Path v2 v0 := e20C.toPath
private abbrev p60_0 : Quiver.Path v6 v0 := e60S.toPath
private abbrev p60_1 : Quiver.Path v6 v0 := e61C.toPath.comp p10_0
private abbrev p50_0 : Quiver.Path v5 v0 := e51S.toPath.comp p10_0
private abbrev p50_1 : Quiver.Path v5 v0 := e56C.toPath.comp p60_0
private abbrev p50_2 : Quiver.Path v5 v0 := e56C.toPath.comp p60_1
private abbrev p70_0 : Quiver.Path v7 v0 := e76S.toPath.comp p60_0
private abbrev p70_1 : Quiver.Path v7 v0 := e76S.toPath.comp p60_1
private abbrev p70_2 : Quiver.Path v7 v0 := e72C.toPath.comp p20_0
private abbrev p70_3 : Quiver.Path v7 v0 := e72C.toPath.comp p20_1
private abbrev p40_0 : Quiver.Path v4 v0 := e47C.toPath.comp p70_0
private abbrev p40_1 : Quiver.Path v4 v0 := e47C.toPath.comp p70_1
private abbrev p40_2 : Quiver.Path v4 v0 := e47C.toPath.comp p70_2
private abbrev p40_3 : Quiver.Path v4 v0 := e47C.toPath.comp p70_3

private lemma path_v1_v0 {q : Quiver.Path v1 v0}
    (hv3 : v3 ∉ q.vertices) (hv0 : v0 ∉ q.vertices.dropLast) : q = p10_0 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v1 ≠ v0) q
  cases e with
  | square h =>
    obtain rfl : w = v0 := SubVertex.ext (h.symm.trans stepSquare_m1)
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hv0); rfl
  | comb _ h => exact (absurd_avoid_edge hv3 (h.symm.trans stepComb_m1)).elim

private lemma path_v2_v0 {q : Quiver.Path v2 v0}
    (hv0 : v0 ∉ q.vertices.dropLast) : q = p20_0 ∨ q = p20_1 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v2 ≠ v0) q
  cases e with
  | square h =>
    obtain rfl : w = v0 := SubVertex.ext (h.symm.trans stepSquare_m2)
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hv0); exact Or.inl rfl
  | comb _ h =>
    obtain rfl : w = v0 := SubVertex.ext (h.symm.trans stepComb_m2)
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hv0); exact Or.inr rfl

private lemma path_v6_v0 {q : Quiver.Path v6 v0}
    (hv3 : v3 ∉ q.vertices) (hv0 : v0 ∉ q.vertices.dropLast) : q = p60_0 ∨ q = p60_1 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v6 ≠ v0) q
  cases e with
  | square h =>
    obtain rfl : w = v0 := SubVertex.ext (h.symm.trans stepSquare_m6)
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hv0); exact Or.inl rfl
  | comb _ h =>
    obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepComb_m6)
    rw [path_v1_v0 (notMem_vertices_of_comp hv3) (notMem_dropLast_of_comp hv0)]; exact Or.inr rfl

private lemma path_v5_v0 {q : Quiver.Path v5 v0}
    (hv3 : v3 ∉ q.vertices) (hv0 : v0 ∉ q.vertices.dropLast) :
    q = p50_0 ∨ q = p50_1 ∨ q = p50_2 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v5 ≠ v0) q
  cases e with
  | square h =>
    obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepSquare_m5)
    rw [path_v1_v0 (notMem_vertices_of_comp hv3) (notMem_dropLast_of_comp hv0)]; exact Or.inl rfl
  | comb _ h =>
    obtain rfl : w = v6 := SubVertex.ext (h.symm.trans stepComb_m5)
    rcases path_v6_v0 (notMem_vertices_of_comp hv3) (notMem_dropLast_of_comp hv0) with rfl | rfl <;>
      simp only [or_true, true_or]

private lemma path_v7_v0 {q : Quiver.Path v7 v0}
    (hv3 : v3 ∉ q.vertices) (hv0 : v0 ∉ q.vertices.dropLast) :
    q = p70_0 ∨ q = p70_1 ∨ q = p70_2 ∨ q = p70_3 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v7 ≠ v0) q
  cases e with
  | square h =>
    obtain rfl : w = v6 := SubVertex.ext (h.symm.trans stepSquare_m7)
    rcases path_v6_v0 (notMem_vertices_of_comp hv3) (notMem_dropLast_of_comp hv0) with rfl | rfl <;>
      simp only [or_true, true_or]
  | comb _ h =>
    obtain rfl : w = v2 := SubVertex.ext (h.symm.trans stepComb_m7)
    rcases path_v2_v0 (notMem_dropLast_of_comp hv0) with rfl | rfl <;>
      simp only [or_true, true_or]

private lemma path_v4_v0 {q : Quiver.Path v4 v0}
    (hv3 : v3 ∉ q.vertices) (hv0 : v0 ∉ q.vertices.dropLast) :
    q = p40_0 ∨ q = p40_1 ∨ q = p40_2 ∨ q = p40_3 := by
  obtain ⟨w, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : v4 ≠ v0) q
  cases e with
  | square h => exact (absurd_avoid_edge hv3 (h.symm.trans stepSquare_m4)).elim
  | comb _ h =>
    obtain rfl : w = v7 := SubVertex.ext (h.symm.trans stepComb_m4)
    rcases path_v7_v0 (notMem_vertices_of_comp hv3) (notMem_dropLast_of_comp hv0) with
      rfl | rfl | rfl | rfl <;> simp only [or_true, true_or]

private lemma cycle_inner_cases (c : InnerCycle v0 v3) :
    c.1.1 = e31S.toPath.comp p13_0 ∨
    c.1.1 = e35C.toPath.comp p53_0 ∨
    c.1.1 = e35C.toPath.comp p53_1 := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos c.1.1 c.1.length_pos
  have hv0 : v0 ∉ q.vertices := notMem_vertices_of_comp (hq ▸ c.2)
  have hv3 : v3 ∉ q.vertices.dropLast := by
    have h := c.1.notMem_internal; rw [hq, vertices_toPath_comp, List.tail_cons] at h; exact h
  cases e with
  | square h =>
    obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepSquare_m3)
    rw [hq, path_v1_v3 hv0 hv3]; exact Or.inl rfl
  | comb _ h =>
    obtain rfl : w = v5 := SubVertex.ext (h.symm.trans stepComb_m3)
    rcases path_v5_v3 hv0 hv3 with rfl | rfl <;> rw [hq] <;>
      simp only [or_true, true_or]

private lemma cycle_outer_cases (o : OuterCycle v0 v3) :
    o.1.1 = e00S.toPath ∨ o.1.1 = e04C.toPath.comp p40_0 ∨ o.1.1 = e04C.toPath.comp p40_1 ∨
    o.1.1 = e04C.toPath.comp p40_2 ∨ o.1.1 = e04C.toPath.comp p40_3 := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_pos o.1.1 o.1.length_pos
  have hv3 : v3 ∉ q.vertices := notMem_vertices_of_comp (hq ▸ o.2)
  have hv0 : v0 ∉ q.vertices.dropLast := by
    have h := o.1.notMem_internal; rw [hq, vertices_toPath_comp, List.tail_cons] at h; exact h
  cases e with
  | square h =>
    obtain rfl : w = v0 := SubVertex.ext (h.symm.trans stepSquare_m0)
    obtain rfl := eq_nil_of_notMem_dropLast q hv0; exact Or.inl hq
  | comb _ h =>
    obtain rfl : w = v4 := SubVertex.ext (h.symm.trans stepComb_m0)
    rcases path_v4_v0 hv3 hv0 with rfl | rfl | rfl | rfl <;> rw [hq] <;>
      simp only [or_true, true_or]

private lemma firstHalf_cases (a : FirstHalf v0 v3) :
    a.1 = e04C.toPath.comp p43_0 ∨ a.1 = e04C.toPath.comp p43_1 := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_ne (by decide : v0 ≠ v3) a.1
  have hv0 : v0 ∉ q.vertices := by
    have h := a.2.1; rw [hq, vertices_toPath_comp, List.tail_cons] at h; exact h
  have hv3 : v3 ∉ q.vertices.dropLast := notMem_dropLast_of_comp (hq ▸ a.2.2)
  cases e with
  | square h =>
    obtain rfl : w = v0 := SubVertex.ext (h.symm.trans stepSquare_m0)
    exact absurd (Quiver.Path.start_mem_vertices q) hv0
  | comb _ h =>
    obtain rfl : w = v4 := SubVertex.ext (h.symm.trans stepComb_m0)
    rcases path_v4_v3 hv0 hv3 with rfl | rfl <;> rw [hq] <;>
      simp only [or_true, true_or]

private lemma secondHalf_cases (b : SecondHalf v0 v3) :
    b.1 = e31S.toPath.comp p10_0 ∨ b.1 = e35C.toPath.comp p50_0 ∨
    b.1 = e35C.toPath.comp p50_1 ∨ b.1 = e35C.toPath.comp p50_2 := by
  obtain ⟨w, e, q, hq⟩ := exists_firstEdge_of_ne (by decide : v3 ≠ v0) b.1
  have hv3 : v3 ∉ q.vertices := by
    have h := b.2.1; rw [hq, vertices_toPath_comp, List.tail_cons] at h; exact h
  have hv0 : v0 ∉ q.vertices.dropLast := notMem_dropLast_of_comp (hq ▸ b.2.2)
  cases e with
  | square h =>
    obtain rfl : w = v1 := SubVertex.ext (h.symm.trans stepSquare_m3)
    rw [hq, path_v1_v0 hv3 hv0]; exact Or.inl rfl
  | comb _ h =>
    obtain rfl : w = v5 := SubVertex.ext (h.symm.trans stepComb_m3)
    rcases path_v5_v0 hv3 hv0 with rfl | rfl | rfl <;> rw [hq] <;>
      simp only [or_true, true_or]

private def mkInnerCycle : Fin 3 → InnerCycle v0 v3
  | ⟨0, _⟩ => ⟨⟨e31S.toPath.comp p13_0, by decide, by decide⟩, by decide⟩
  | ⟨1, _⟩ => ⟨⟨e35C.toPath.comp p53_0, by decide, by decide⟩, by decide⟩
  | ⟨2, _⟩ => ⟨⟨e35C.toPath.comp p53_1, by decide, by decide⟩, by decide⟩

private def mkOuterCycle : Fin 5 → OuterCycle v0 v3
  | ⟨0, _⟩ => ⟨⟨e00S.toPath, by decide, by decide⟩, by decide⟩
  | ⟨1, _⟩ => ⟨⟨e04C.toPath.comp p40_0, by decide, by decide⟩, by decide⟩
  | ⟨2, _⟩ => ⟨⟨e04C.toPath.comp p40_1, by decide, by decide⟩, by decide⟩
  | ⟨3, _⟩ => ⟨⟨e04C.toPath.comp p40_2, by decide, by decide⟩, by decide⟩
  | ⟨4, _⟩ => ⟨⟨e04C.toPath.comp p40_3, by decide, by decide⟩, by decide⟩

private def mkFirstHalf : Fin 2 → FirstHalf v0 v3
  | ⟨0, _⟩ => ⟨e04C.toPath.comp p43_0, by decide, by decide⟩
  | ⟨1, _⟩ => ⟨e04C.toPath.comp p43_1, by decide, by decide⟩

private def mkSecondHalf : Fin 4 → SecondHalf v0 v3
  | ⟨0, _⟩ => ⟨e31S.toPath.comp p10_0, by decide, by decide⟩
  | ⟨1, _⟩ => ⟨e35C.toPath.comp p50_0, by decide, by decide⟩
  | ⟨2, _⟩ => ⟨e35C.toPath.comp p50_1, by decide, by decide⟩
  | ⟨3, _⟩ => ⟨e35C.toPath.comp p50_2, by decide, by decide⟩

private lemma pathLen_mkInnerCycle (r : Fin 3) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (mkInnerCycle r).1.1 =
      match r with | 0 => 2 | 1 => 3 | 2 => 4 := by
  fin_cases r <;> rfl

private lemma pathCombs_mkInnerCycle (r : Fin 3) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (mkInnerCycle r).1.1 =
      match r with | 0 => 1 | 1 => 2 | 2 => 4 := by
  fin_cases r <;> rfl

private lemma pathLen_mkOuterCycle (i : Fin 5) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (mkOuterCycle i).1.1 =
      match i with | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 4 | 4 => 4 := by
  fin_cases i <;> rfl

private lemma pathCombs_mkOuterCycle (i : Fin 5) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (mkOuterCycle i).1.1 =
      match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 4 := by
  fin_cases i <;> rfl

private lemma pathLen_mkFirstHalf (i : Fin 2) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (mkFirstHalf i).1 =
      match i with | 0 => 2 | 1 => 5 := by
  fin_cases i <;> rfl

private lemma pathCombs_mkFirstHalf (i : Fin 2) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (mkFirstHalf i).1 =
      match i with | 0 => 1 | 1 => 4 := by
  fin_cases i <;> rfl

private lemma pathLen_mkSecondHalf (i : Fin 4) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (mkSecondHalf i).1 =
      match i with | 0 => 2 | 1 => 3 | 2 => 3 | 3 => 4 := by
  fin_cases i <;> rfl

private lemma pathCombs_mkSecondHalf (i : Fin 4) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (mkSecondHalf i).1 =
      match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 := by
  fin_cases i <;> rfl

private lemma mkInnerCycle_bijective : Function.Bijective mkInnerCycle := by
  refine ⟨fun i j h ↦ ?_, fun c ↦ ?_⟩
  · have hlen := congrArg (fun x : InnerCycle v0 v3 ↦
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen x.1.1) h
    rw [pathLen_mkInnerCycle, pathLen_mkInnerCycle] at hlen
    clear h; fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only at hlen; omega)
  · rcases cycle_inner_cases c with hc | hc | hc
    exacts [⟨0, Subtype.ext (Subtype.ext hc.symm)⟩, ⟨1, Subtype.ext (Subtype.ext hc.symm)⟩,
      ⟨2, Subtype.ext (Subtype.ext hc.symm)⟩]

private lemma mkOuterCycle_bijective : Function.Bijective mkOuterCycle := by
  refine ⟨fun i j h ↦ ?_, fun o ↦ ?_⟩
  · have hlen := congrArg (fun x : OuterCycle v0 v3 ↦
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen x.1.1) h
    have hcombs := congrArg (fun x : OuterCycle v0 v3 ↦
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs x.1.1) h
    rw [pathLen_mkOuterCycle, pathLen_mkOuterCycle] at hlen
    rw [pathCombs_mkOuterCycle, pathCombs_mkOuterCycle] at hcombs
    clear h; fin_cases i <;> fin_cases j <;>
      first | rfl | (dsimp only at hlen hcombs; omega)
  · rcases cycle_outer_cases o with ho | ho | ho | ho | ho
    exacts [⟨0, Subtype.ext (Subtype.ext ho.symm)⟩, ⟨1, Subtype.ext (Subtype.ext ho.symm)⟩,
      ⟨2, Subtype.ext (Subtype.ext ho.symm)⟩, ⟨3, Subtype.ext (Subtype.ext ho.symm)⟩,
      ⟨4, Subtype.ext (Subtype.ext ho.symm)⟩]

private lemma mkFirstHalf_bijective : Function.Bijective mkFirstHalf := by
  refine ⟨fun i j h ↦ ?_, fun a ↦ ?_⟩
  · have hlen := congrArg (fun x : FirstHalf v0 v3 ↦
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen x.1) h
    rw [pathLen_mkFirstHalf, pathLen_mkFirstHalf] at hlen
    clear h; fin_cases i <;> fin_cases j <;> first | rfl | (dsimp only at hlen; omega)
  · rcases firstHalf_cases a with ha | ha
    exacts [⟨0, Subtype.ext ha.symm⟩, ⟨1, Subtype.ext ha.symm⟩]

private lemma mkSecondHalf_bijective : Function.Bijective mkSecondHalf := by
  refine ⟨fun i j h ↦ ?_, fun b ↦ ?_⟩
  · have hlen := congrArg (fun x : SecondHalf v0 v3 ↦
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen x.1) h
    have hcombs := congrArg (fun x : SecondHalf v0 v3 ↦
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs x.1) h
    rw [pathLen_mkSecondHalf, pathLen_mkSecondHalf] at hlen
    rw [pathCombs_mkSecondHalf, pathCombs_mkSecondHalf] at hcombs
    clear h; fin_cases i <;> fin_cases j <;>
      first | rfl | (dsimp only at hlen hcombs; omega)
  · rcases secondHalf_cases b with hb | hb | hb | hb
    exacts [⟨0, Subtype.ext hb.symm⟩, ⟨1, Subtype.ext hb.symm⟩,
      ⟨2, Subtype.ext hb.symm⟩, ⟨3, Subtype.ext hb.symm⟩]

/-- Bijection between `Fin 3` and the inner cycles at `001` (`{2}`) avoiding `0` (`∅`). -/
noncomputable def innerCycleEquiv_4_2 :
    Fin 3 ≃ InnerCycle (⟨metatileZero 4 2, by decide⟩ : SubVertex S42)
      ⟨⟨{2}, by decide⟩, by decide⟩ :=
  Equiv.ofBijective mkInnerCycle mkInnerCycle_bijective

/-- Bijection between `Fin 5` and the outer cycles at `0` (`∅`) avoiding `001` (`{2}`). -/
noncomputable def outerCycleEquiv_4_2 :
    Fin 5 ≃ OuterCycle (⟨metatileZero 4 2, by decide⟩ : SubVertex S42)
      ⟨⟨{2}, by decide⟩, by decide⟩ :=
  Equiv.ofBijective mkOuterCycle mkOuterCycle_bijective

/-- Bijection between `Fin 2` and the first halves from `0` (`∅`) to `001` (`{2}`). -/
noncomputable def firstHalfEquiv_4_2 :
    Fin 2 ≃ FirstHalf (⟨metatileZero 4 2, by decide⟩ : SubVertex S42)
      ⟨⟨{2}, by decide⟩, by decide⟩ :=
  Equiv.ofBijective mkFirstHalf mkFirstHalf_bijective

/-- Bijection between `Fin 4` and the second halves from `001` (`{2}`) to `0` (`∅`). -/
noncomputable def secondHalfEquiv_4_2 :
    Fin 4 ≃ SecondHalf (⟨metatileZero 4 2, by decide⟩ : SubVertex S42)
      ⟨⟨{2}, by decide⟩, by decide⟩ :=
  Equiv.ofBijective mkSecondHalf mkSecondHalf_bijective

private def fin8EquivProd : Fin 8 ≃ Fin 2 × Fin 4 where
  toFun
    | ⟨0, _⟩ => (0, 0) | ⟨1, _⟩ => (0, 1) | ⟨2, _⟩ => (0, 2) | ⟨3, _⟩ => (0, 3)
    | ⟨4, _⟩ => (1, 0) | ⟨5, _⟩ => (1, 1) | ⟨6, _⟩ => (1, 2) | ⟨7, _⟩ => (1, 3)
  invFun
    | (⟨0, _⟩, ⟨0, _⟩) => 0 | (⟨0, _⟩, ⟨1, _⟩) => 1
    | (⟨0, _⟩, ⟨2, _⟩) => 2 | (⟨0, _⟩, ⟨3, _⟩) => 3
    | (⟨1, _⟩, ⟨0, _⟩) => 4 | (⟨1, _⟩, ⟨1, _⟩) => 5
    | (⟨1, _⟩, ⟨2, _⟩) => 6 | (⟨1, _⟩, ⟨3, _⟩) => 7
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- Bijection between `Fin 8` and the common circuits relative to `(0, 001)` in `SubVertex S42`. -/
noncomputable def commonCircuitEquiv_4_2 :
    Fin 8 ≃ CommonCircuit (⟨metatileZero 4 2, by decide⟩ : SubVertex S42)
      ⟨⟨{2}, by decide⟩, by decide⟩ :=
  fin8EquivProd.trans (firstHalfEquiv_4_2.prodCongr secondHalfEquiv_4_2)

/-! ### Identities `\label{I:rr42}`, and `\label{I:A42}` -/

private local instance instFintypeHomSubVertex42 (u v : SubVertex S42) : Fintype (u ⟶ v) :=
  instFintypeMetatileArc 4 2 u.val v.val

private local instance instDecidableEqHomSubVertex42 (u v : SubVertex S42) :
    DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (MetatileArc 4 2 u.val v.val))

private lemma cell_pathLen_eq {u v : SubVertex S42} (p : Quiver.Path u v) :
    ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42).pathLen p =
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen p +
        ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs p := by
  rw [← SubVertex.pathLen_toPath, ← SubVertex.pathLen_toPath, ← SubVertex.pathCombs_toPath,
    pathLen_cellWeighted_eq_tileWeighted_add]
  simp

private lemma innerLen_4_2 (r : Fin 3) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (innerCycleEquiv_4_2 r).1.1 =
      match r with | 0 => 2 | 1 => 3 | 2 => 4 :=
  pathLen_mkInnerCycle r

private lemma innerCombs_4_2 (r : Fin 3) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (innerCycleEquiv_4_2 r).1.1 =
      match r with | 0 => 1 | 1 => 2 | 2 => 4 :=
  pathCombs_mkInnerCycle r

private lemma outerLen_4_2 (i : Fin 5) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (outerCycleEquiv_4_2 i).1.1 =
      match i with | 0 => 1 | 1 => 4 | 2 => 5 | 3 => 4 | 4 => 4 :=
  pathLen_mkOuterCycle i

private lemma outerCombs_4_2 (i : Fin 5) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (outerCycleEquiv_4_2 i).1.1 =
      match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 3 | 4 => 4 :=
  pathCombs_mkOuterCycle i

private lemma circuitLen_4_2 (i : Fin 8) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (commonCircuitEquiv_4_2 i).1.1 +
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathLen (commonCircuitEquiv_4_2 i).2.1 =
      match i with
      | 0 => 4 | 1 => 5 | 2 => 5 | 3 => 6
      | 4 => 7 | 5 => 8 | 6 => 8 | 7 => 9 := by
  fin_cases i <;>
    simp [commonCircuitEquiv_4_2, fin8EquivProd, firstHalfEquiv_4_2, secondHalfEquiv_4_2,
      pathLen_mkFirstHalf, pathLen_mkSecondHalf]

private lemma circuitCombs_4_2 (i : Fin 8) :
    ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (commonCircuitEquiv_4_2 i).1.1 +
      ((tileWeightedMetatileQuiver 4 2).subquiver S42).pathCombs (commonCircuitEquiv_4_2 i).2.1 =
      match i with
      | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 4
      | 4 => 4 | 5 => 5 | 6 => 6 | 7 => 7 := by
  fin_cases i <;>
    simp [commonCircuitEquiv_4_2, fin8EquivProd, firstHalfEquiv_4_2, secondHalfEquiv_4_2,
      pathCombs_mkFirstHalf, pathCombs_mkSecondHalf]

/-- Identity `\label{I:rr42}` (Eq. `\label{e:rr42}`): recurrence relation for
$\langle n \mid k \rangle_{4,2}$. -/
theorem chb_rec_4_2 (n k : ℤ) :
    (chb 4 2 n k : ℤ) =
      (if n = 0 ∧ k = 0 then 1 else 0) -
      (if n = 2 ∧ k = 1 then 1 else 0) -
      (if n = 3 ∧ k = 2 then 1 else 0) -
      (if n = 4 ∧ k = 4 then 1 else 0) +
      (chb 4 2 (n - 1) k : ℤ) + (chb 4 2 (n - 2) (k - 1) : ℤ) -
      (chb 4 2 (n - 3) (k - 1) : ℤ) + (chb 4 2 (n - 3) (k - 2) : ℤ) +
      (chb 4 2 (n - 4) (k - 1) : ℤ) + (chb 4 2 (n - 4) (k - 3) : ℤ) +
      2 * (chb 4 2 (n - 4) (k - 4) : ℤ) +
      (chb 4 2 (n - 5) (k - 2) : ℤ) + 2 * (chb 4 2 (n - 5) (k - 3) : ℤ) -
      (chb 4 2 (n - 5) (k - 4) : ℤ) -
      (chb 4 2 (n - 6) (k - 3) : ℤ) - (chb 4 2 (n - 6) (k - 5) : ℤ) -
      (chb 4 2 (n - 7) (k - 4) : ℤ) - (chb 4 2 (n - 7) (k - 5) : ℤ) -
      (chb 4 2 (n - 7) (k - 6) : ℤ) -
      (chb 4 2 (n - 8) (k - 7) : ℤ) - (chb 4 2 (n - 8) (k - 8) : ℤ) := by
  have hrec := commonNode_walkCombsCountZ_rec_fin
    ((tileWeightedMetatileQuiver 4 2).subquiver S42) hasCommonNode_4_2
    innerCycleEquiv_4_2 outerCycleEquiv_4_2 commonCircuitEquiv_4_2 n k
  dsimp only at hrec
  simp_rw [innerLen_4_2, innerCombs_4_2, outerLen_4_2, outerCombs_4_2,
    circuitLen_4_2, circuitCombs_4_2] at hrec
  rw [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_eight] at hrec
  simp only [Fin.sum_univ_three] at hrec
  have hbridge : ∀ a b : ℤ,
      walkCombsCountZ ((tileWeightedMetatileQuiver 4 2).subquiver S42) v0 a b = chb 4 2 a b :=
    fun a b ↦ (walkCombsCountZ_subquiver (tileWeightedMetatileQuiver 4 2) S42 m0 mem_S42_m0
      (@S42_closed) a b).trans (walkCombsCountZ_tileWeighted_eq_chb (by omega) (by omega) a b)
  change (walkCombsCountZ ((tileWeightedMetatileQuiver 4 2).subquiver S42) v0 n k : ℤ) = _ at hrec
  simp_rw [hbridge, sub_sub] at hrec
  norm_num at hrec
  rw [hrec]
  ring

/-- Identity `\label{I:B42}`: recurrence relation for the row sum
$B_n = \sum_k \langle n \mid k \rangle_{4,2}$. -/
theorem rowSum_rec_4_2 (n : ℤ) :
    (rowSum 4 2 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 2 then 1 else 0) -
      (if n = 3 then 1 else 0) - (if n = 4 then 1 else 0) +
      (rowSum 4 2 (n - 1) : ℤ) + (rowSum 4 2 (n - 2) : ℤ) +
      4 * (rowSum 4 2 (n - 4) : ℤ) + 2 * (rowSum 4 2 (n - 5) : ℤ) -
      2 * (rowSum 4 2 (n - 6) : ℤ) - 3 * (rowSum 4 2 (n - 7) : ℤ) -
      2 * (rowSum 4 2 (n - 8) : ℤ) := by
  have hrec := commonNode_walkCountZ_rec_fin
    ((tileWeightedMetatileQuiver 4 2).subquiver S42) hasCommonNode_4_2
    innerCycleEquiv_4_2 outerCycleEquiv_4_2 commonCircuitEquiv_4_2 n
  dsimp only at hrec
  simp_rw [innerLen_4_2, outerLen_4_2, circuitLen_4_2] at hrec
  rw [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_eight] at hrec
  simp only [Fin.sum_univ_three] at hrec
  have hbridge : ∀ a : ℤ,
      walkCountZ ((tileWeightedMetatileQuiver 4 2).subquiver S42) v0 a = rowSum 4 2 a :=
    fun a ↦ (walkCountZ_subquiver (tileWeightedMetatileQuiver 4 2) S42 m0 mem_S42_m0
      (@S42_closed) a).trans (walkCountZ_tileWeighted_eq_rowSum (by omega) (by omega) a)
  change (walkCountZ ((tileWeightedMetatileQuiver 4 2).subquiver S42) v0 n : ℤ) = _ at hrec
  simp_rw [hbridge, sub_sub] at hrec
  norm_num at hrec
  rw [hrec]
  ring

/-- Identity `\label{I:A42}`: recurrence relation for the `(1, 1)`-antidiagonal sum
$A_n = \sum_k \langle n - k \mid k \rangle_{4,2}$. -/
theorem antidiagSum_rec_4_2 (n : ℤ) :
    (antidiagSum 4 2 1 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 3 then 1 else 0) -
      (if n = 5 then 1 else 0) - (if n = 8 then 1 else 0) +
      (antidiagSum 4 2 1 (n - 1) : ℤ) + (antidiagSum 4 2 1 (n - 3) : ℤ) -
      (antidiagSum 4 2 1 (n - 4) : ℤ) + 2 * (antidiagSum 4 2 1 (n - 5) : ℤ) +
      2 * (antidiagSum 4 2 1 (n - 7) : ℤ) + 4 * (antidiagSum 4 2 1 (n - 8) : ℤ) -
      2 * (antidiagSum 4 2 1 (n - 9) : ℤ) - 2 * (antidiagSum 4 2 1 (n - 11) : ℤ) -
      (antidiagSum 4 2 1 (n - 12) : ℤ) - (antidiagSum 4 2 1 (n - 13) : ℤ) -
      (antidiagSum 4 2 1 (n - 15) : ℤ) - (antidiagSum 4 2 1 (n - 16) : ℤ) := by
  have hrec := commonNode_walkCountZ_rec_fin
    ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42) hasCommonNode_4_2
    innerCycleEquiv_4_2 outerCycleEquiv_4_2 commonCircuitEquiv_4_2 n
  dsimp only at hrec
  have hI : ∀ r : Fin 3,
      ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42).pathLen
        (innerCycleEquiv_4_2 r).1.1 = match r with | 0 => 3 | 1 => 5 | 2 => 8 := fun r ↦ by
    rw [cell_pathLen_eq, innerLen_4_2, innerCombs_4_2]; fin_cases r <;> rfl
  have hO : ∀ i : Fin 5,
      ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42).pathLen
        (outerCycleEquiv_4_2 i).1.1 =
        match i with | 0 => 1 | 1 => 6 | 2 => 8 | 3 => 7 | 4 => 8 := fun i ↦ by
    rw [cell_pathLen_eq, outerLen_4_2, outerCombs_4_2]; fin_cases i <;> rfl
  have hC : ∀ i : Fin 8,
      ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42).pathLen
        (commonCircuitEquiv_4_2 i).1.1 +
      ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42).pathLen
        (commonCircuitEquiv_4_2 i).2.1 =
        match i with
        | 0 => 5 | 1 => 7 | 2 => 8 | 3 => 10
        | 4 => 11 | 5 => 13 | 6 => 14 | 7 => 16 := fun i ↦ by
    rw [cell_pathLen_eq, cell_pathLen_eq, add_add_add_comm, circuitLen_4_2 i, circuitCombs_4_2 i]
    fin_cases i <;> rfl
  simp_rw [hI, hO, hC] at hrec
  rw [Fin.sum_univ_three, Fin.sum_univ_five, Fin.sum_univ_eight] at hrec
  simp only [Fin.sum_univ_three] at hrec
  have hbridge : ∀ a : ℤ,
      walkCountZ ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42) v0 a =
        antidiagSum 4 2 1 a :=
    fun a ↦ (walkCountZ_subquiver (cellWeightedMetatileQuiver 4 2 (by omega)) S42 m0 mem_S42_m0
      (@S42_closed) a).trans
      (walkCountZ_cellWeighted_eq_antidiagSum (m := 4) (t := 2) (by omega) (by omega) a)
  change (walkCountZ ((cellWeightedMetatileQuiver 4 2 (by omega)).subquiver S42) v0 n : ℤ) = _
    at hrec
  simp_rw [hbridge, sub_sub] at hrec
  norm_num at hrec
  rw [hrec]
  ring

end Papers.arxiv_2209_01377
