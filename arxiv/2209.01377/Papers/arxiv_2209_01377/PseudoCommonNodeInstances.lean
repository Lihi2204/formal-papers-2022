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
public import Papers.arxiv_2209_01377.ErrantLoopBijection
public import Papers.arxiv_2209_01377.PseudoCommonNodeEquiv
public import Papers.arxiv_2209_01377.PseudoCommonNodeDigraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pseudo-Common-Node Digraph Instantiation for `(m, t) = (2, 5)`

Formalization of the `(m, t) = (2, 5)` metatile digraph recurrence identities from Section 6
(`\label{s:idn}`, lines 1110–1187) of Michael A. Allen, *On a Two-Parameter Family of
Generalizations of Pascal's Triangle* (`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.S25`, `Papers.arxiv_2209_01377.S25_closed`:
  the 5-vertex reachable state set of `MetatileState 2 5` and its closure under outgoing arcs.
- `Papers.arxiv_2209_01377.errantLoop25`, `Papers.arxiv_2209_01377.hasCommonNode_2_5`:
  the errant self-loop `C` at node `0101` (`{1, 3}`) and proof that `010101` (`{1, 3, 5}`) is a
  pseudo-common node for `0` (`∅`) in `WithoutLoopVertex (SubVertex S25) errantLoop25`.
- `Papers.arxiv_2209_01377.outerCycleEquiv_2_5`, `Papers.arxiv_2209_01377.outerCycle_2_5_plain`,
  `Papers.arxiv_2209_01377.r1_2_5`, `Papers.arxiv_2209_01377.r2_2_5`,
  `Papers.arxiv_2209_01377.commonCircuitEquiv_2_5`,
  `Papers.arxiv_2209_01377.plainCommonCircuitEquiv_2_5`:
  exact enumerations of the 2 plain outer cycles, the plain/non-plain inner cycles, and the 2
  common circuits (1 plain).
- `Papers.arxiv_2209_01377.chb_rec_2_5`: recurrence for $\langle n \mid k \rangle_{2,5}$.
- `Papers.arxiv_2209_01377.rowSum_rec_2_5`: row-sum recurrence for `(2, 5)`.
- `Papers.arxiv_2209_01377.antidiagSum_rec_2_5`: `(1, 4)`-antidiagonal-sum recurrence for
  `(2, 5)`.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 6 (`\label{s:idn}`, lines 1110–1187): Figure `\ref{f:25}`, Identities
    `\label{I:rr25}`, and `\label{I:A25}`.

## Formalization Notes

- In `GenFibPwrTri_00.tex` (`arXiv:2209.01377`), line 1180 in the proof of `\label{I:A25}` writes
  `l_{pc2} = 9` for the length of the non-plain common circuit `CS^4`; the intended symbol is
  `l_{c2} = 9` (the sole plain common circuit has length `l_{pc1} = 12`).
-/

public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Reachable 5-State Subquiver for `(m, t) = (2, 5)` -/

/-- Reachable 5-vertex set of the `(2, 5)` metatile digraph:
`∅` (`0`), `{1, 3, 5, 7}` (`01010101`), `{1, 3, 5}` (`010101`), `{1, 3}` (`0101`), and
`{1}` (`01`). -/
@[expose] def S25 : Finset (MetatileState 2 5) :=
  {metatileZero 2 5, ⟨{1, 3, 5, 7}, by decide⟩, ⟨{1, 3, 5}, by decide⟩,
    ⟨{1, 3}, by decide⟩, ⟨{1}, by decide⟩}

/-- Unfolding lemma for `S25`. -/
theorem S25_def :
    S25 =
      {metatileZero 2 5, ⟨{1, 3, 5, 7}, by decide⟩, ⟨{1, 3, 5}, by decide⟩,
        ⟨{1, 3}, by decide⟩, ⟨{1}, by decide⟩} := rfl

private abbrev m0 : MetatileState 2 5 := metatileZero 2 5
private abbrev m8 : MetatileState 2 5 := ⟨{1, 3, 5, 7}, by decide⟩
private abbrev m3 : MetatileState 2 5 := ⟨{1, 3, 5}, by decide⟩
private abbrev m2 : MetatileState 2 5 := ⟨{1, 3}, by decide⟩
private abbrev m1 : MetatileState 2 5 := ⟨{1}, by decide⟩

private lemma mem_S25_m0 : m0 ∈ S25 := by rw [S25_def]; simp
private lemma mem_S25_m8 : m8 ∈ S25 := by rw [S25_def]; simp
private lemma mem_S25_m3 : m3 ∈ S25 := by rw [S25_def]; simp
private lemma mem_S25_m2 : m2 ∈ S25 := by rw [S25_def]; simp
private lemma mem_S25_m1 : m1 ∈ S25 := by rw [S25_def]; simp

private lemma stepSquare_m0 : stepSquare 2 5 m0 = m0 := by decide
private lemma stepSquare_m8 : stepSquare 2 5 m8 = m3 := by decide
private lemma stepSquare_m3 : stepSquare 2 5 m3 = m2 := by decide
private lemma stepSquare_m2 : stepSquare 2 5 m2 = m1 := by decide
private lemma stepSquare_m1 : stepSquare 2 5 m1 = m0 := by decide

private lemma stepComb_m0 : stepComb 2 5 m0 = m8 := by decide
private lemma stepComb_m8 : stepComb 2 5 m8 = m0 := by decide
private lemma stepComb_m3 : stepComb 2 5 m3 = m1 := by decide
private lemma stepComb_m2 : stepComb 2 5 m2 = m2 := by decide
private lemma stepComb_m1 : stepComb 2 5 m1 = m3 := by decide

/-- Closure of `S25` under all outgoing arcs of the `(2, 5)` metatile digraph. -/
theorem S25_closed {a b : MetatileState 2 5} (ha : a ∈ S25) (e : a ⟶ b) : b ∈ S25 := by
  simp only [S25_def, Finset.mem_insert, Finset.mem_singleton] at ha
  cases e with
  | square h =>
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> subst h
    exacts [stepSquare_m0 ▸ mem_S25_m0, stepSquare_m8 ▸ mem_S25_m3,
      stepSquare_m3 ▸ mem_S25_m2, stepSquare_m2 ▸ mem_S25_m1, stepSquare_m1 ▸ mem_S25_m0]
  | comb _ h =>
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> subst h
    exacts [stepComb_m0 ▸ mem_S25_m8, stepComb_m8 ▸ mem_S25_m0,
      stepComb_m3 ▸ mem_S25_m1, stepComb_m2 ▸ mem_S25_m2, stepComb_m1 ▸ mem_S25_m3]

/-! ### Errant Self-Loop `0101 → 0101` and Pseudo-Common Node `010101` (`{1, 3, 5}`) -/

/-- Finite hom-set instance on vertices of the `(2, 5)` reachable subquiver `SubVertex S25`. -/
@[instance_reducible]
scoped instance instFintypeHomSubVertex25 (u v : SubVertex S25) : Fintype (u ⟶ v) :=
  instFintypeMetatileArc 2 5 u.val v.val

/-- Decidable equality on arcs of the `(2, 5)` reachable subquiver `SubVertex S25`. -/
@[instance_reducible]
scoped instance instDecidableEqHomSubVertex25 (u v : SubVertex S25) : DecidableEq (u ⟶ v) :=
  inferInstanceAs (DecidableEq (MetatileArc 2 5 u.val v.val))

private abbrev v0 : SubVertex S25 := ⟨m0, mem_S25_m0⟩
private abbrev v8 : SubVertex S25 := ⟨m8, mem_S25_m8⟩
private abbrev v3 : SubVertex S25 := ⟨m3, mem_S25_m3⟩
private abbrev v2 : SubVertex S25 := ⟨m2, mem_S25_m2⟩
private abbrev v1 : SubVertex S25 := ⟨m1, mem_S25_m1⟩

/-- The errant self-loop `C` at node `0101` (`{1, 3}`) in `SubVertex S25`. -/
@[expose] def errantLoop25 :
    (⟨⟨{1, 3}, by decide⟩, by decide⟩ : SubVertex S25) ⟶
      ⟨⟨{1, 3}, by decide⟩, by decide⟩ :=
  MetatileArc.comb (by decide) (by decide)

private abbrev w0 : WithoutLoopVertex (SubVertex S25) errantLoop25 := ⟨v0⟩
private abbrev w8 : WithoutLoopVertex (SubVertex S25) errantLoop25 := ⟨v8⟩
private abbrev w3 : WithoutLoopVertex (SubVertex S25) errantLoop25 := ⟨v3⟩
private abbrev w2 : WithoutLoopVertex (SubVertex S25) errantLoop25 := ⟨v2⟩
private abbrev w1 : WithoutLoopVertex (SubVertex S25) errantLoop25 := ⟨v1⟩

private lemma withoutLoopVertex_cases (u : WithoutLoopVertex (SubVertex S25) errantLoop25) :
    u = w0 ∨ u = w8 ∨ u = w3 ∨ u = w2 ∨ u = w1 := by
  have hu := u.val.mem
  simp only [S25_def, Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with h | h | h | h | h
  · exact Or.inl (WithoutLoopVertex.ext (SubVertex.ext h))
  · exact Or.inr (Or.inl (WithoutLoopVertex.ext (SubVertex.ext h)))
  · exact Or.inr (Or.inr (Or.inl (WithoutLoopVertex.ext (SubVertex.ext h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (WithoutLoopVertex.ext (SubVertex.ext h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (WithoutLoopVertex.ext (SubVertex.ext h)))))

private def rank25 (u : WithoutLoopVertex (SubVertex S25) errantLoop25) : ℕ :=
  if u = w2 then 1 else 0

private lemma absurd_errantLoop25 {w : WithoutLoopVertex (SubVertex S25) errantLoop25}
    (e : w2 ⟶ w) {hcan : canPlaceComb 2 5 m2} {h : stepComb 2 5 m2 = w.val.val}
    (he : e.1 = MetatileArc.comb hcan h) : False := by
  obtain rfl : w = w2 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m2))
  have hf := e.2
  rw [he] at hf
  have htrue : isLoopArc errantLoop25 v2 v2 (MetatileArc.comb hcan h : v2 ⟶ v2) = true := rfl
  rw [htrue] at hf
  exact Bool.false_ne_true hf.symm

/-- Node `010101` (`{1, 3, 5}`) is a pseudo-common node for `0` (`∅`) in
`WithoutLoopVertex (SubVertex S25) errantLoop25`. -/
theorem hasCommonNode_2_5 :
    HasCommonNode
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩ := by
  change HasCommonNode w0 w3
  refine hasCommonNode_of_rank (by decide : w3 ≠ w0) rank25 ?_
  intro u w hu0 hu3 hw0 hw3 ⟨e⟩
  rcases withoutLoopVertex_cases u with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hu0
  · cases he : e.1 with
    | square h =>
      exact absurd (WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m8))) hw3
    | comb _ h =>
      exact absurd (WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m8))) hw0
  · exact absurd rfl hu3
  · cases he : e.1 with
    | square h =>
      obtain rfl : w = w1 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m2))
      decide
    | comb _ h => exact (absurd_errantLoop25 e he).elim
  · cases he : e.1 with
    | square h =>
      exact absurd (WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m1))) hw0
    | comb _ h =>
      exact absurd (WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m1))) hw3

/-! ### Cycle and Circuit Enumerations in `WithoutLoopVertex (SubVertex S25) errantLoop25` -/

private def mkLoopFreeArc {u v : SubVertex S25} (e : u ⟶ v)
    (he : isLoopArc errantLoop25 u v e = false) :
    (⟨u⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25) ⟶ ⟨v⟩ := ⟨e, he⟩

private abbrev e00S : w0 ⟶ w0 := mkLoopFreeArc (MetatileArc.square stepSquare_m0) (by decide)
private abbrev e08C : w0 ⟶ w8 :=
  mkLoopFreeArc (MetatileArc.comb (by decide) stepComb_m0) (by decide)
private abbrev e83S : w8 ⟶ w3 := mkLoopFreeArc (MetatileArc.square stepSquare_m8) (by decide)
private abbrev e80C : w8 ⟶ w0 :=
  mkLoopFreeArc (MetatileArc.comb (by decide) stepComb_m8) (by decide)
private abbrev e32S : w3 ⟶ w2 := mkLoopFreeArc (MetatileArc.square stepSquare_m3) (by decide)
private abbrev e31C : w3 ⟶ w1 :=
  mkLoopFreeArc (MetatileArc.comb (by decide) stepComb_m3) (by decide)
private abbrev e21S : w2 ⟶ w1 := mkLoopFreeArc (MetatileArc.square stepSquare_m2) (by decide)
private abbrev e10S : w1 ⟶ w0 := mkLoopFreeArc (MetatileArc.square stepSquare_m1) (by decide)
private abbrev e13C : w1 ⟶ w3 :=
  mkLoopFreeArc (MetatileArc.comb (by decide) stepComb_m1) (by decide)

private lemma notMem_vertices_of_comp
    {u z t x : WithoutLoopVertex (SubVertex S25) errantLoop25}
    {e : u ⟶ z} {q : Quiver.Path z t} (hx : x ∉ (e.toPath.comp q).vertices) :
    x ∉ q.vertices := by
  rw [vertices_toPath_comp, List.mem_cons] at hx
  exact fun h ↦ hx (Or.inr h)

private lemma notMem_dropLast_of_comp
    {u z t x : WithoutLoopVertex (SubVertex S25) errantLoop25}
    {e : u ⟶ z} {q : Quiver.Path z t} (hx : x ∉ (e.toPath.comp q).vertices.dropLast) :
    x ∉ q.vertices.dropLast := by
  rw [vertices_toPath_comp, List.dropLast_cons_of_ne_nil (Quiver.Path.vertices_ne_nil q),
    List.mem_cons] at hx
  exact fun h ↦ hx (Or.inr h)

private lemma absurd_avoid_edge
    {u z t a : WithoutLoopVertex (SubVertex S25) errantLoop25}
    {e : u ⟶ z} {q' : Quiver.Path z t} (ha : a ∉ (e.toPath.comp q').vertices)
    (hz : z.val.val = a.val.val) : False := by
  obtain rfl : z = a := WithoutLoopVertex.ext (SubVertex.ext hz)
  exact absurd (Quiver.Path.start_mem_vertices q') (notMem_vertices_of_comp ha)

private abbrev p13_0 : Quiver.Path w1 w3 := e13C.toPath
private abbrev p23_0 : Quiver.Path w2 w3 := e21S.toPath.comp p13_0
private abbrev p83_0 : Quiver.Path w8 w3 := e83S.toPath
private abbrev p10_0 : Quiver.Path w1 w0 := e10S.toPath
private abbrev p20_0 : Quiver.Path w2 w0 := e21S.toPath.comp p10_0
private abbrev p80_0 : Quiver.Path w8 w0 := e80C.toPath

private lemma path_w1_w3 {q : Quiver.Path w1 w3}
    (hw0 : w0 ∉ q.vertices) (hw3 : w3 ∉ q.vertices.dropLast) : q = p13_0 := by
  obtain ⟨z, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : w1 ≠ w3) q
  cases he : e.1 with
  | square h => exact (absurd_avoid_edge hw0 (h.symm.trans stepSquare_m1)).elim
  | comb _ h =>
    obtain rfl : z = w3 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m1))
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hw3)
    have heq : e = e13C := Subtype.ext he
    rw [heq]; rfl

private lemma path_w2_w3 {q : Quiver.Path w2 w3}
    (hw0 : w0 ∉ q.vertices) (hw3 : w3 ∉ q.vertices.dropLast) : q = p23_0 := by
  obtain ⟨z, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : w2 ≠ w3) q
  cases he : e.1 with
  | square h =>
    obtain rfl : z = w1 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m2))
    rw [path_w1_w3 (notMem_vertices_of_comp hw0) (notMem_dropLast_of_comp hw3)]
    have heq : e = e21S := Subtype.ext he
    rw [heq]
  | comb _ _ => exact (absurd_errantLoop25 e he).elim

private lemma path_w8_w3 {q : Quiver.Path w8 w3}
    (hw0 : w0 ∉ q.vertices) (hw3 : w3 ∉ q.vertices.dropLast) : q = p83_0 := by
  obtain ⟨z, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : w8 ≠ w3) q
  cases he : e.1 with
  | square h =>
    obtain rfl : z = w3 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m8))
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hw3)
    have heq : e = e83S := Subtype.ext he
    rw [heq]; rfl
  | comb _ h => exact (absurd_avoid_edge hw0 (h.symm.trans stepComb_m8)).elim

private lemma path_w1_w0 {q : Quiver.Path w1 w0}
    (hw3 : w3 ∉ q.vertices) (hw0 : w0 ∉ q.vertices.dropLast) : q = p10_0 := by
  obtain ⟨z, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : w1 ≠ w0) q
  cases he : e.1 with
  | square h =>
    obtain rfl : z = w0 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m1))
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hw0)
    have heq : e = e10S := Subtype.ext he
    rw [heq]; rfl
  | comb _ h => exact (absurd_avoid_edge hw3 (h.symm.trans stepComb_m1)).elim

private lemma path_w2_w0 {q : Quiver.Path w2 w0}
    (hw3 : w3 ∉ q.vertices) (hw0 : w0 ∉ q.vertices.dropLast) : q = p20_0 := by
  obtain ⟨z, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : w2 ≠ w0) q
  cases he : e.1 with
  | square h =>
    obtain rfl : z = w1 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m2))
    rw [path_w1_w0 (notMem_vertices_of_comp hw3) (notMem_dropLast_of_comp hw0)]
    have heq : e = e21S := Subtype.ext he
    rw [heq]
  | comb _ _ => exact (absurd_errantLoop25 e he).elim

private lemma path_w8_w0 {q : Quiver.Path w8 w0}
    (hw3 : w3 ∉ q.vertices) (hw0 : w0 ∉ q.vertices.dropLast) : q = p80_0 := by
  obtain ⟨z, e, q', rfl⟩ := exists_firstEdge_of_ne (by decide : w8 ≠ w0) q
  cases he : e.1 with
  | square h => exact (absurd_avoid_edge hw3 (h.symm.trans stepSquare_m8)).elim
  | comb _ h =>
    obtain rfl : z = w0 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m8))
    obtain rfl := eq_nil_of_notMem_dropLast q' (notMem_dropLast_of_comp hw0)
    have heq : e = e80C := Subtype.ext he
    rw [heq]; rfl

private abbrev oc0 : OuterCycle w0 w3 := ⟨⟨e00S.toPath, by decide, by decide⟩, by decide⟩
private abbrev oc1 : OuterCycle w0 w3 :=
  ⟨⟨e08C.toPath.comp p80_0, by decide, by decide⟩, by decide⟩

private lemma outerCycle_cases (o : OuterCycle w0 w3) : o = oc0 ∨ o = oc1 := by
  obtain ⟨z, e, q, hq⟩ := exists_firstEdge_of_pos o.1.1 o.1.length_pos
  have hw3 : w3 ∉ q.vertices := notMem_vertices_of_comp (hq ▸ o.2)
  have hw0 : w0 ∉ q.vertices.dropLast := by
    have h := o.1.notMem_internal
    rw [hq, vertices_toPath_comp, List.tail_cons] at h
    exact h
  cases he : e.1 with
  | square h =>
    obtain rfl : z = w0 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m0))
    obtain rfl := eq_nil_of_notMem_dropLast q hw0
    have heq : e = e00S := Subtype.ext he
    exact Or.inl (Subtype.ext (Subtype.ext (by rw [hq, Quiver.Path.comp_nil, heq])))
  | comb _ h =>
    obtain rfl : z = w8 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m0))
    rw [path_w8_w0 hw3 hw0] at hq
    have heq : e = e08C := Subtype.ext he
    exact Or.inr (Subtype.ext (Subtype.ext (by rw [hq, heq])))

/-- Bijection between `Fin 2` and the outer cycles `S`, `C^2` at `0` avoiding `010101` in
`WithoutLoopVertex (SubVertex S25) errantLoop25`. -/
noncomputable def outerCycleEquiv_2_5 :
    Fin 2 ≃ OuterCycle
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩ where
  toFun | ⟨0, _⟩ => oc0 | ⟨1, _⟩ => oc1
  invFun o := if o.1.1.length = 1 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv o := by rcases outerCycle_cases o with rfl | rfl <;> rfl

/-- Every outer cycle in `WithoutLoopVertex (SubVertex S25) errantLoop25` is plain (avoids
`0101`). -/
theorem outerCycle_2_5_plain
    (o : OuterCycle
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩) :
    (⟨⟨⟨{1, 3}, by decide⟩, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25) ∉
      o.1.1.vertices := by
  rcases outerCycle_cases o with rfl | rfl <;> decide

/-- The unique plain inner cycle `r₁ = C^2` at `010101` avoiding `0` and `0101`. -/
def r1_2_5 :
    InnerCycle
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩ :=
  ⟨⟨e31C.toPath.comp p13_0, by decide, by decide⟩, by decide⟩

/-- The unique non-plain inner cycle `r₂ = S^2 C` at `010101` visiting `0101` and avoiding `0`. -/
def r2_2_5 :
    InnerCycle
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩ :=
  ⟨⟨e32S.toPath.comp p23_0, by decide, by decide⟩, by decide⟩

private lemma innerCycle_cases (r : InnerCycle w0 w3) : r = r1_2_5 ∨ r = r2_2_5 := by
  obtain ⟨z, e, q, hq⟩ := exists_firstEdge_of_pos r.1.1 r.1.length_pos
  have hw0 : w0 ∉ q.vertices := notMem_vertices_of_comp (hq ▸ r.2)
  have hw3 : w3 ∉ q.vertices.dropLast := by
    have h := r.1.notMem_internal
    rw [hq, vertices_toPath_comp, List.tail_cons] at h
    exact h
  cases he : e.1 with
  | comb _ h =>
    obtain rfl : z = w1 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m3))
    rw [path_w1_w3 hw0 hw3] at hq
    have heq : e = e31C := Subtype.ext he
    exact Or.inl (Subtype.ext (Subtype.ext (by rw [hq, heq]; rfl)))
  | square h =>
    obtain rfl : z = w2 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m3))
    rw [path_w2_w3 hw0 hw3] at hq
    have heq : e = e32S := Subtype.ext he
    exact Or.inr (Subtype.ext (Subtype.ext (by rw [hq, heq]; rfl)))

/-- `r1_2_5` avoids the errant-loop vertex `0101`. -/
theorem r1_2_5_plain :
    (⟨⟨⟨{1, 3}, by decide⟩, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25) ∉
      r1_2_5.1.1.vertices := by decide

/-- `r1_2_5` is the unique plain inner cycle in `WithoutLoopVertex (SubVertex S25) errantLoop25`. -/
theorem r1_2_5_uniq
    (r : InnerCycle
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩)
    (hr : (⟨⟨⟨{1, 3}, by decide⟩, by decide⟩⟩ :
      WithoutLoopVertex (SubVertex S25) errantLoop25) ∉ r.1.1.vertices) :
    r = r1_2_5 := by
  rcases innerCycle_cases r with rfl | rfl
  · rfl
  · exact absurd (by decide : w2 ∈ r2_2_5.1.1.vertices) hr

/-- `r2_2_5` visits the errant-loop vertex `0101`. -/
theorem r2_2_5_nonplain :
    (⟨⟨⟨{1, 3}, by decide⟩, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25) ∈
      r2_2_5.1.1.vertices := by decide

/-- `r2_2_5` is the unique non-plain inner cycle in
`WithoutLoopVertex (SubVertex S25) errantLoop25`. -/
theorem r2_2_5_uniq
    (r : InnerCycle
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩)
    (hr : (⟨⟨⟨{1, 3}, by decide⟩, by decide⟩⟩ :
      WithoutLoopVertex (SubVertex S25) errantLoop25) ∈ r.1.1.vertices) :
    r = r2_2_5 := by
  rcases innerCycle_cases r with rfl | rfl
  · exact absurd hr r1_2_5_plain
  · rfl

private abbrev fh0 : FirstHalf w0 w3 := ⟨e08C.toPath.comp p83_0, by decide, by decide⟩
private abbrev sh0 : SecondHalf w0 w3 := ⟨e31C.toPath.comp p10_0, by decide, by decide⟩
private abbrev sh1 : SecondHalf w0 w3 := ⟨e32S.toPath.comp p20_0, by decide, by decide⟩

private lemma firstHalf_uniq (a : FirstHalf w0 w3) : a = fh0 := by
  obtain ⟨z, e, q, hq⟩ := exists_firstEdge_of_ne (by decide : w0 ≠ w3) a.1
  have hw0 : w0 ∉ q.vertices := by
    have h := a.2.1
    rw [hq, vertices_toPath_comp, List.tail_cons] at h
    exact h
  have hw3 : w3 ∉ q.vertices.dropLast := notMem_dropLast_of_comp (hq ▸ a.2.2)
  cases he : e.1 with
  | square h =>
    obtain rfl : z = w0 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m0))
    exact absurd (Quiver.Path.start_mem_vertices q) hw0
  | comb _ h =>
    obtain rfl : z = w8 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m0))
    rw [path_w8_w3 hw0 hw3] at hq
    have heq : e = e08C := Subtype.ext he
    exact Subtype.ext (by rw [hq, heq])

private lemma secondHalf_cases (b : SecondHalf w0 w3) : b = sh0 ∨ b = sh1 := by
  obtain ⟨z, e, q, hq⟩ := exists_firstEdge_of_ne (by decide : w3 ≠ w0) b.1
  have hw3 : w3 ∉ q.vertices := by
    have h := b.2.1
    rw [hq, vertices_toPath_comp, List.tail_cons] at h
    exact h
  have hw0 : w0 ∉ q.vertices.dropLast := notMem_dropLast_of_comp (hq ▸ b.2.2)
  cases he : e.1 with
  | comb _ h =>
    obtain rfl : z = w1 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepComb_m3))
    rw [path_w1_w0 hw3 hw0] at hq
    have heq : e = e31C := Subtype.ext he
    exact Or.inl (Subtype.ext (by rw [hq, heq]))
  | square h =>
    obtain rfl : z = w2 := WithoutLoopVertex.ext (SubVertex.ext (h.symm.trans stepSquare_m3))
    rw [path_w2_w0 hw3 hw0] at hq
    have heq : e = e32S := Subtype.ext he
    exact Or.inr (Subtype.ext (by rw [hq, heq]))

/-- Bijection between `Fin 2` and the common circuits `CSCS` and `CS^4` in
`WithoutLoopVertex (SubVertex S25) errantLoop25`. -/
noncomputable def commonCircuitEquiv_2_5 :
    Fin 2 ≃ CommonCircuit
      (⟨⟨metatileZero 2 5, by decide⟩⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25)
      ⟨⟨⟨{1, 3, 5}, by decide⟩, by decide⟩⟩ where
  toFun | ⟨0, _⟩ => (fh0, sh0) | ⟨1, _⟩ => (fh0, sh1)
  invFun cc := if cc.2.1.length = 2 then 0 else 1
  left_inv i := by fin_cases i <;> rfl
  right_inv cc := by
    rcases cc with ⟨a, b⟩
    obtain rfl := firstHalf_uniq a
    rcases secondHalf_cases b with rfl | rfl <;> rfl

/-- Bijection between `Fin 1` and the unique plain common circuit `CSCS` in
`WithoutLoopVertex (SubVertex S25) errantLoop25`. -/
noncomputable def plainCommonCircuitEquiv_2_5 :
    Fin 1 ≃ PlainCommonCircuit errantLoop25 ⟨metatileZero 2 5, by decide⟩
      ⟨⟨{1, 3, 5}, by decide⟩, by decide⟩ where
  toFun _ := ⟨(fh0, sh0), by decide, by decide⟩
  invFun _ := 0
  left_inv i := by fin_cases i; rfl
  right_inv cc := by
    rcases cc with ⟨⟨a, b⟩, ha, hb⟩
    obtain rfl := firstHalf_uniq a
    rcases secondHalf_cases b with rfl | rfl
    · rfl
    · exact absurd (by decide : w2 ∈ sh1.1.vertices) hb

/-! ### Identities `\label{I:rr25}`, and `\label{I:A25}` -/

private lemma withoutLoop_pathLen_eq {G : WeightedQuiver (SubVertex S25)} {u v : SubVertex S25}
    (p : Quiver.Path (⟨u⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25) ⟨v⟩) :
    (G.withoutLoop errantLoop25).pathLen p = G.pathLen (WithoutLoopVertex.toPath p) :=
  (WithoutLoopVertex.pathLen_toPath G p).symm

private lemma withoutLoop_pathCombs_eq {G : WeightedQuiver (SubVertex S25)} {u v : SubVertex S25}
    (p : Quiver.Path (⟨u⟩ : WithoutLoopVertex (SubVertex S25) errantLoop25) ⟨v⟩) :
    (G.withoutLoop errantLoop25).pathCombs p = G.pathCombs (WithoutLoopVertex.toPath p) :=
  (WithoutLoopVertex.pathCombs_toPath G p).symm

private abbrev qTile25 : WeightedQuiver (SubVertex S25) :=
  (tileWeightedMetatileQuiver 2 5).subquiver S25

private abbrev qCell25 : WeightedQuiver (SubVertex S25) :=
  (cellWeightedMetatileQuiver 2 5 (by omega)).subquiver S25

private lemma tileWeights25 :
    qTile25.len errantLoop25 = 1 ∧ qTile25.combs errantLoop25 = 1 ∧
    (qTile25.withoutLoop errantLoop25).pathLen r1_2_5.1.1 = 2 ∧
    (qTile25.withoutLoop errantLoop25).pathCombs r1_2_5.1.1 = 2 ∧
    (qTile25.withoutLoop errantLoop25).pathLen r2_2_5.1.1 = 3 ∧
    (qTile25.withoutLoop errantLoop25).pathCombs r2_2_5.1.1 = 1 ∧
    (qTile25.withoutLoop errantLoop25).pathLen (outerCycleEquiv_2_5 0).1.1 = 1 ∧
    (qTile25.withoutLoop errantLoop25).pathCombs (outerCycleEquiv_2_5 0).1.1 = 0 ∧
    (qTile25.withoutLoop errantLoop25).pathLen (outerCycleEquiv_2_5 1).1.1 = 2 ∧
    (qTile25.withoutLoop errantLoop25).pathCombs (outerCycleEquiv_2_5 1).1.1 = 2 ∧
    (qTile25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 0).1.1 +
      (qTile25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 0).2.1 = 4 ∧
    (qTile25.withoutLoop errantLoop25).pathCombs (commonCircuitEquiv_2_5 0).1.1 +
      (qTile25.withoutLoop errantLoop25).pathCombs (commonCircuitEquiv_2_5 0).2.1 = 2 ∧
    (qTile25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 1).1.1 +
      (qTile25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 1).2.1 = 5 ∧
    (qTile25.withoutLoop errantLoop25).pathCombs (commonCircuitEquiv_2_5 1).1.1 +
      (qTile25.withoutLoop errantLoop25).pathCombs (commonCircuitEquiv_2_5 1).2.1 = 1 ∧
    (qTile25.withoutLoop errantLoop25).pathLen (plainCommonCircuitEquiv_2_5 0).1.1.1 +
      (qTile25.withoutLoop errantLoop25).pathLen (plainCommonCircuitEquiv_2_5 0).1.2.1 = 4 ∧
    (qTile25.withoutLoop errantLoop25).pathCombs (plainCommonCircuitEquiv_2_5 0).1.1.1 +
      (qTile25.withoutLoop errantLoop25).pathCombs (plainCommonCircuitEquiv_2_5 0).1.2.1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Identity `\label{I:rr25}` (Eq. `\label{e:rr25}`): recurrence relation for
$\langle n \mid k \rangle_{2,5}$ over all integers `n` and `k`. -/
theorem chb_rec_2_5 (n k : ℤ) :
    (chb 2 5 n k : ℤ) =
      (if n = 0 ∧ k = 0 then 1 else 0) -
      (if n = 1 ∧ k = 1 then 1 else 0) -
      (if n = 2 ∧ k = 2 then 1 else 0) +
      (if n = 3 then (if k = 3 then 1 else 0) - (if k = 1 then 1 else 0) else 0) +
      (chb 2 5 (n - 1) k : ℤ) + (chb 2 5 (n - 1) (k - 1) : ℤ) -
      (chb 2 5 (n - 2) (k - 1) : ℤ) + 2 * (chb 2 5 (n - 2) (k - 2) : ℤ) +
      (chb 2 5 (n - 3) (k - 1) : ℤ) - (chb 2 5 (n - 3) (k - 2) : ℤ) -
      2 * (chb 2 5 (n - 3) (k - 3) : ℤ) -
      (chb 2 5 (n - 4) (k - 1) : ℤ) + (chb 2 5 (n - 4) (k - 2) : ℤ) +
      (chb 2 5 (n - 4) (k - 3) : ℤ) - (chb 2 5 (n - 4) (k - 4) : ℤ) +
      (chb 2 5 (n - 5) (k - 1) : ℤ) - 2 * (chb 2 5 (n - 5) (k - 3) : ℤ) +
      (chb 2 5 (n - 5) (k - 5) : ℤ) := by
  have hrec := pseudoCommonNode_walkCombsCountZ_rec_fin qTile25 errantLoop25 hasCommonNode_2_5
    outerCycle_2_5_plain r1_2_5 r1_2_5_plain r1_2_5_uniq r2_2_5 r2_2_5_nonplain r2_2_5_uniq
    outerCycleEquiv_2_5 commonCircuitEquiv_2_5 plainCommonCircuitEquiv_2_5 n k
  have hwalk : ∀ a b : ℤ, walkCombsCountZ qTile25 v0 a b = chb 2 5 a b := fun a b ↦
    (walkCombsCountZ_subquiver (tileWeightedMetatileQuiver 2 5) S25 m0 mem_S25_m0 (@S25_closed)
      a b).trans (walkCombsCountZ_tileWeighted_eq_chb (by omega) (by omega) a b)
  obtain ⟨h0L, h0K, h1L, h1K, h2L, h2K, ho0L, ho0K, ho1L, ho1K,
    hc0L, hc0K, hc1L, hc1K, hpcL, hpcK⟩ := tileWeights25
  dsimp only at hrec
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one] at hrec
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, h0L, h0K, h1L, h1K, h2L, h2K, ho0L, ho0K, ho1L, ho1K, hc0L, hc0K, hc1L, hc1K,
    hpcL, hpcK, hwalk, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, sub_zero] at hrec
  have hd : (if n = 3 then (if k = 3 then (1 : ℤ) else 0) - if k = 1 then 1 else 0 else 0) =
      (if n = 3 ∧ k = 3 then (1 : ℤ) else 0) - if n = 3 ∧ k = 1 then 1 else 0 := by
    by_cases hn : n = 3 <;> by_cases hk3 : k = 3 <;> by_cases hk1 : k = 1 <;> simp [hn, hk3, hk1]
  rw [hd]
  norm_num [sub_sub] at hrec
  rw [hrec]
  ring

/-- Identity `\label{I:B25}`: for all integers `n`, the `n`-th row sum of
$\langle n \mid k \rangle_{2,5}$ satisfies
`B_n = \delta_{n,0} - \delta_{n,1} - \delta_{n,2} + 2 B_{n-1} + B_{n-2} - 2 B_{n-3}`. -/
theorem rowSum_rec_2_5 (n : ℤ) :
    (rowSum 2 5 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 1 then 1 else 0) - (if n = 2 then 1 else 0) +
      2 * (rowSum 2 5 (n - 1) : ℤ) + (rowSum 2 5 (n - 2) : ℤ) -
      2 * (rowSum 2 5 (n - 3) : ℤ) := by
  have hrec := pseudoCommonNode_walkCountZ_rec_fin qTile25 errantLoop25 hasCommonNode_2_5
    outerCycle_2_5_plain r1_2_5 r1_2_5_plain r1_2_5_uniq r2_2_5 r2_2_5_nonplain r2_2_5_uniq
    outerCycleEquiv_2_5 commonCircuitEquiv_2_5 plainCommonCircuitEquiv_2_5 n
  have hwalk : ∀ a : ℤ, walkCountZ qTile25 v0 a = rowSum 2 5 a := fun a ↦
    (walkCountZ_subquiver (tileWeightedMetatileQuiver 2 5) S25 m0 mem_S25_m0 (@S25_closed)
      a).trans (walkCountZ_tileWeighted_eq_rowSum (by omega) (by omega) a)
  obtain ⟨h0L, _, h1L, _, h2L, _, ho0L, _, ho1L, _, hc0L, _, hc1L, _, hpcL, _⟩ := tileWeights25
  dsimp only at hrec
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one] at hrec
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, h0L, h1L, h2L, ho0L, ho1L, hc0L, hc1L, hpcL, hwalk, Nat.cast_one,
    Nat.cast_ofNat] at hrec
  norm_num [sub_sub] at hrec
  rw [hrec]
  ring

private lemma cellWeights25 :
    qCell25.len errantLoop25 = 5 ∧
    (qCell25.withoutLoop errantLoop25).pathLen r1_2_5.1.1 = 10 ∧
    (qCell25.withoutLoop errantLoop25).pathLen r2_2_5.1.1 = 7 ∧
    (qCell25.withoutLoop errantLoop25).pathLen (outerCycleEquiv_2_5 0).1.1 = 1 ∧
    (qCell25.withoutLoop errantLoop25).pathLen (outerCycleEquiv_2_5 1).1.1 = 10 ∧
    (qCell25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 0).1.1 +
      (qCell25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 0).2.1 = 12 ∧
    (qCell25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 1).1.1 +
      (qCell25.withoutLoop errantLoop25).pathLen (commonCircuitEquiv_2_5 1).2.1 = 9 ∧
    (qCell25.withoutLoop errantLoop25).pathLen (plainCommonCircuitEquiv_2_5 0).1.1.1 +
      (qCell25.withoutLoop errantLoop25).pathLen (plainCommonCircuitEquiv_2_5 0).1.2.1 = 12 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Identity `\label{I:A25}`: recurrence relation for the `n`-th `(1, 4)`-antidiagonal sum of
$\langle n \mid k \rangle_{2,5}$ over all integers `n`. -/
theorem antidiagSum_rec_2_5 (n : ℤ) :
    (antidiagSum 2 5 4 n : ℤ) =
      (if n = 0 then 1 else 0) - (if n = 5 then 1 else 0) - (if n = 7 then 1 else 0) -
      (if n = 10 then 1 else 0) + (if n = 15 then 1 else 0) +
      (antidiagSum 2 5 4 (n - 1) : ℤ) + (antidiagSum 2 5 4 (n - 5) : ℤ) -
      (antidiagSum 2 5 4 (n - 6) : ℤ) + (antidiagSum 2 5 4 (n - 7) : ℤ) -
      (antidiagSum 2 5 4 (n - 8) : ℤ) + (antidiagSum 2 5 4 (n - 9) : ℤ) +
      2 * (antidiagSum 2 5 4 (n - 10) : ℤ) - (antidiagSum 2 5 4 (n - 11) : ℤ) +
      (antidiagSum 2 5 4 (n - 12) : ℤ) - 2 * (antidiagSum 2 5 4 (n - 15) : ℤ) +
      (antidiagSum 2 5 4 (n - 16) : ℤ) - 2 * (antidiagSum 2 5 4 (n - 17) : ℤ) -
      (antidiagSum 2 5 4 (n - 20) : ℤ) + (antidiagSum 2 5 4 (n - 25) : ℤ) := by
  have hrec := pseudoCommonNode_walkCountZ_rec_fin qCell25 errantLoop25 hasCommonNode_2_5
    outerCycle_2_5_plain r1_2_5 r1_2_5_plain r1_2_5_uniq r2_2_5 r2_2_5_nonplain r2_2_5_uniq
    outerCycleEquiv_2_5 commonCircuitEquiv_2_5 plainCommonCircuitEquiv_2_5 n
  have hwalk : ∀ a : ℤ, walkCountZ qCell25 v0 a = antidiagSum 2 5 4 a := fun a ↦
    (walkCountZ_subquiver (cellWeightedMetatileQuiver 2 5 (by omega)) S25 m0 mem_S25_m0
      (@S25_closed) a).trans (walkCountZ_cellWeighted_eq_antidiagSum (m := 2) (t := 5)
        (by omega) (by omega) a)
  obtain ⟨h0L, h1L, h2L, ho0L, ho1L, hc0L, hc1L, hpcL⟩ := cellWeights25
  dsimp only at hrec
  rw [Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one] at hrec
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, h0L, h1L, h2L, ho0L, ho1L, hc0L, hc1L, hpcL, hwalk, Nat.cast_one,
    Nat.cast_ofNat] at hrec
  norm_num [sub_sub] at hrec
  rw [hrec]
  ring

end Papers.arxiv_2209_01377
