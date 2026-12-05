module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cheng Chi, Long-Tu Yuan, "The Turán number
   for the edge blow-up of trees: The missing case", arXiv:2206.05162v1 (2022),
   https://arxiv.org/abs/2206.05162, DOI: https://doi.org/10.1016/j.disc.2023.113370 (Discrete
   Mathematics, 2023). Original paper copyright (c) 2022–2023 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05162.MainTheorem

import Papers.arxiv_2206_05162.DecompositionFamily

/-!
# Double Broom Turán Corollary (`arXiv:2206.05162`)

This module formalizes the double broom example (`main.tex:321-354`) and Corollary 1.6
(`main.tex:357-370`) of Theorem 1.5 (`THM:main result 1`) in Cheng Chi and Long-Tu Yuan's paper
(`arXiv:2206.05162`) on the canonical `PaperLib` double broom `SimpleGraph.doubleBroom`,
strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Under `SimpleGraph.doubleBroom m a b`
(`PaperLib.Combinatorics.ExtremalGraphTheory.DistanceExtremal`), the central path has `m - 1`
vertices (`0 — 1 — … — (m - 2)`), with `a` left leaves attached at `0` and `b` right leaves
attached at `m - 2`. Thus Chi and Yuan's double broom $B(2k, s, t)$ (with $2k$-vertex spine
$P_{2k}$) is `doubleBroom (2 * k + 1) s t` on `Fin (2 * k) ⊕ Fin s ⊕ Fin t`, and Figure 1's
$B(7, 5, 3)$ (with $7$-vertex spine $P_7$) is `doubleBroom 8 5 3`:

1. **Bipartite witness and Figure 1 example (`doubleBroom_bipartite_witness`,
   `card_edgeFinset_doubleBroom_7_5_3`)**: recalls `SimpleGraph.doubleBroom_bipartite_witness`
   (for `k, s, t ≥ 2`, `doubleBroom (2 * k + 1) s t` is a tree with covering bipartition `(A, B)`
   satisfying `A.ncard = k + min s t`, `B.ncard = k + max s t`, `minDegreeOn A = 1`, and
   `indepNum = k - 1 + s + t > B.ncard`) and `SimpleGraph.card_edgeFinset_doubleBroom_8_5_3` for
   Figure 1 (`fig:double broom`, `main.tex:325-354`).
2. **Decomposition covering parameters (`forall_vertexCoverNumNat_doubleBroom_decomp`,
   `treeBlowUpParamQ_doubleBroom`)**: for `k ≥ 2`, `s, t ≥ 1`, and `p ≥ 3`, every graph in
   `treeBlowUpDecompFamily (doubleBroom (2 * k + 1) s t) p` has vertex cover number at least
   `k + 1`, and splitting path vertex `2 * k - 3` achieves independent covering number `k + 1`,
   giving `treeBlowUpParamQ (doubleBroom (2 * k + 1) s t) p = k + 1`.
3. **Boundary family (`boundaryFamily_doubleBroom`)**: under the same hypotheses,
   `boundaryFamily (doubleBroom (2 * k + 1) s t) p = singletonFamily (completeGraph (Fin (k + 1)))`.
4. **Main double broom corollary (`doubleBroom_corollary`)**: for `k, s, t ≥ 2` and `p ≥ 3`, for
   all sufficiently large `n`,
   `extremalNumber n ((doubleBroom (2 * k + 1) s t).edgeBlowUp (p + 1))`
   equals `turanApexEdgeCount n p (k + 1)`, with `turanApexJoin n p (k + 1)` as the unique
   extremal graph up to isomorphism.

## Main declarations

- `Papers.arxiv_2206_05162.doubleBroom_bipartite_witness`
- `Papers.arxiv_2206_05162.card_edgeFinset_doubleBroom_7_5_3`
- `Papers.arxiv_2206_05162.forall_vertexCoverNumNat_doubleBroom_decomp`
- `Papers.arxiv_2206_05162.treeBlowUpParamQ_doubleBroom`
- `Papers.arxiv_2206_05162.boundaryFamily_doubleBroom`
- `Papers.arxiv_2206_05162.doubleBroom_corollary`

## Source correspondence

- `main.tex:325-354` (Figure 1, `fig:double broom`): `card_edgeFinset_doubleBroom_7_5_3`.
- `main.tex:357-364` (Corollary 1.6): `doubleBroom_corollary`.
- `main.tex:366-370` (Proof of Corollary 1.6): `doubleBroom_bipartite_witness`,
  `forall_vertexCoverNumNat_doubleBroom_decomp`, `treeBlowUpParamQ_doubleBroom`,
  `boundaryFamily_doubleBroom`.
-/

public section

namespace Papers.arxiv_2206_05162

open SimpleGraph
open scoped Finset

/-! ### 1. Bipartite Witness and Figure 1 Recall for `SimpleGraph.doubleBroom` -/

/-- For `k, s, t ≥ 2`, `doubleBroom (2 * k + 1) s t` (modeling $B(2k, s, t)$ with $2k$-vertex
spine `Fin (2 * k)` under `SimpleGraph.doubleBroom`'s `m - 1` spine convention) is a tree
admitting a covering bipartition `(A, B)` with `A.ncard = k + min s t`, `B.ncard = k + max s t`,
`A.ncard ≤ B.ncard`, `minDegreeOn A = 1`, and `indepNum = k - 1 + s + t > B.ncard`
(`main.tex:366-368`). -/
theorem doubleBroom_bipartite_witness {k s t : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (ht : 2 ≤ t) :
    ∃ A B : Set (Fin (2 * k) ⊕ Fin s ⊕ Fin t),
      (doubleBroom (2 * k + 1) s t).IsTree ∧
      (doubleBroom (2 * k + 1) s t).IsBipartiteWith A B ∧
      A ∪ B = Set.univ ∧
      A.ncard = k + min s t ∧
      B.ncard = k + max s t ∧
      A.ncard ≤ B.ncard ∧
      (doubleBroom (2 * k + 1) s t).minDegreeOn A = 1 ∧
      (doubleBroom (2 * k + 1) s t).indepNum = k - 1 + s + t ∧
      B.ncard < (doubleBroom (2 * k + 1) s t).indepNum :=
  SimpleGraph.doubleBroom_bipartite_witness hk hs ht

/-- Figure 1 (`fig:double broom`, `main.tex:325-354`): the double broom `B(7, 5, 3)`, modeled as
`doubleBroom 8 5 3` under `SimpleGraph.doubleBroom`'s `m - 1` spine convention (`Fin 7` spine), is
a tree with `14` edges. -/
theorem card_edgeFinset_doubleBroom_7_5_3 :
    (doubleBroom 8 5 3).edgeFinset.card = 14 ∧ (doubleBroom 8 5 3).IsTree :=
  SimpleGraph.card_edgeFinset_doubleBroom_8_5_3

/-! ### 2. Decomposition Cover Lower Bounds and $q(B(2k, s, t)^{p+1}) = k + 1$ -/

private abbrev DoubleBroomVert (k s t : ℕ) : Type :=
  Fin (2 * k) ⊕ Fin s ⊕ Fin t

private def dbDisjointBlock {k s t : ℕ} (hk : 2 ≤ k) (i : Fin (k + 1)) :
    Set (DoubleBroomVert k s t) :=
  if i.1 = 0 then
    {.inl ⟨0, by omega⟩} ∪ Set.range (fun a : Fin s ↦ .inr (.inl a))
  else if i.1 = 1 then
    {.inl ⟨2 * k - 1, by omega⟩} ∪ Set.range (fun b : Fin t ↦ .inr (.inr b))
  else {.inl ⟨2 * (i.1 - 2) + 1, by omega⟩, .inl ⟨2 * (i.1 - 2) + 2, by omega⟩}

private theorem mem_dbDisjointBlock_inl {k s t : ℕ} (hk : 2 ≤ k) {i : Fin (k + 1)}
    {idx : Fin (2 * k)} (h : (.inl idx : DoubleBroomVert k s t) ∈ dbDisjointBlock hk i) :
    (i.1 = 0 ∧ idx.1 = 0) ∨
      (i.1 = 1 ∧ idx.1 = 2 * k - 1) ∨
      (i.1 ≠ 0 ∧ i.1 ≠ 1 ∧ (idx.1 = 2 * (i.1 - 2) + 1 ∨ idx.1 = 2 * (i.1 - 2) + 2)) := by
  dsimp only [dbDisjointBlock] at h
  split_ifs at h with hi0 hi1
  · rcases h with h1 | ⟨_, h1⟩
    · exact Or.inl ⟨hi0, congrArg Fin.val (Sum.inl.inj h1)⟩
    · cases h1
  · rcases h with h1 | ⟨_, h1⟩
    · exact Or.inr (Or.inl ⟨hi1, congrArg Fin.val (Sum.inl.inj h1)⟩)
    · cases h1
  · rcases h with h1 | h1
    · exact Or.inr (Or.inr ⟨hi0, hi1, Or.inl (congrArg Fin.val (Sum.inl.inj h1))⟩)
    · exact Or.inr (Or.inr ⟨hi0, hi1, Or.inr (congrArg Fin.val (Sum.inl.inj h1))⟩)

private theorem mem_dbDisjointBlock_inr_inl {k s t : ℕ} (hk : 2 ≤ k) {i : Fin (k + 1)}
    {a : Fin s} (h : (.inr (.inl a) : DoubleBroomVert k s t) ∈ dbDisjointBlock hk i) :
    i.1 = 0 := by
  dsimp only [dbDisjointBlock] at h
  split_ifs at h with hi0 hi1
  · exact hi0
  · rcases h with h1 | ⟨_, h1⟩
    · cases h1
    · cases Sum.inr.inj h1
  · rcases h with h1 | h1 <;> cases h1

private theorem mem_dbDisjointBlock_inr_inr {k s t : ℕ} (hk : 2 ≤ k) {i : Fin (k + 1)}
    {b : Fin t} (h : (.inr (.inr b) : DoubleBroomVert k s t) ∈ dbDisjointBlock hk i) :
    i.1 = 1 := by
  dsimp only [dbDisjointBlock] at h
  split_ifs at h with hi0 hi1
  · rcases h with h1 | ⟨_, h1⟩
    · cases h1
    · cases Sum.inr.inj h1
  · exact hi1
  · rcases h with h1 | h1 <;> cases h1

private theorem dbDisjointBlock_pairwise_eq {k s t : ℕ} (hk : 2 ≤ k)
    {i j : Fin (k + 1)} {x : DoubleBroomVert k s t}
    (hi : x ∈ dbDisjointBlock hk i) (hj : x ∈ dbDisjointBlock hk j) : i = j := by
  rcases x with idx | a | b
  · have hi_lt := i.2
    have hj_lt := j.2
    rcases mem_dbDisjointBlock_inl hk hi with ⟨hi0, hxi⟩ | ⟨hi1, hxi⟩ | ⟨hi0, hi1, hxi | hxi⟩ <;>
      rcases mem_dbDisjointBlock_inl hk hj with ⟨hj0, hxj⟩ | ⟨hj1, hxj⟩ | ⟨hj0, hj1, hxj | hxj⟩ <;>
      exact Fin.ext (by omega)
  · exact Fin.ext ((mem_dbDisjointBlock_inr_inl hk hi).trans
      (mem_dbDisjointBlock_inr_inl hk hj).symm)
  · exact Fin.ext ((mem_dbDisjointBlock_inr_inr hk hi).trans
      (mem_dbDisjointBlock_inr_inr hk hj).symm)

private theorem exists_edge_in_dbDisjointBlock {k s t : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (i : Fin (k + 1)) :
    ∃ a b : DoubleBroomVert k s t,
      a ∈ dbDisjointBlock hk i ∧ b ∈ dbDisjointBlock hk i ∧
        (doubleBroom (2 * k + 1) s t).Adj a b := by
  dsimp only [dbDisjointBlock]
  split_ifs with hi0 hi1
  · refine ⟨.inl ⟨0, by omega⟩, .inr (.inl ⟨0, hs⟩), ?_, ?_, ?_⟩
    · left; rfl
    · right; exact ⟨⟨0, hs⟩, rfl⟩
    · exact doubleBroom_adj_inl_inr_inl.mpr rfl
  · refine ⟨.inl ⟨2 * k - 1, by omega⟩, .inr (.inr ⟨0, ht⟩), ?_, ?_, ?_⟩
    · left; rfl
    · right; exact ⟨⟨0, ht⟩, rfl⟩
    · exact doubleBroom_adj_inl_inr_inr.mpr (by dsimp; omega)
  · refine ⟨.inl ⟨2 * (i.1 - 2) + 1, by omega⟩, .inl ⟨2 * (i.1 - 2) + 2, by omega⟩,
      ?_, ?_, ?_⟩
    · left; rfl
    · right; rfl
    · rw [doubleBroom_adj_inl_inl]
      left; rfl

private theorem le_vertexCoverNumNat_vertexSplit_doubleBroom {k s t : ℕ}
    (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t) (U : Set (DoubleBroomVert k s t)) :
    k + 1 ≤ ((doubleBroom (2 * k + 1) s t).vertexSplit U).vertexCoverNumNat := by
  classical
  let T := doubleBroom (2 * k + 1) s t
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  let _ : Finite (VertexSplitVert T U) := Finite.of_fintype _
  obtain ⟨C, hC_cov, hC_card⟩ :=
    exists_isVertexCover_ncard_eq_vertexCoverNumNat (T.vertexSplit U)
  have hpick : ∀ i : Fin (k + 1), ∃ z : C, vertexSplitProj z.1 ∈ dbDisjointBlock hk i := by
    intro i
    obtain ⟨a, b, haS, hbS, hadj⟩ := exists_edge_in_dbDisjointBlock hk hs ht i
    let e : T.edgeSet := ⟨s(a, b), hadj⟩
    let e' : (T.vertexSplit U).edgeSet := (T.vertexSplitEdgeEquiv U).symm e
    let x : VertexSplitVert T U := (Quot.out (e' : Sym2 (VertexSplitVert T U))).1
    let y : VertexSplitVert T U := (Quot.out (e' : Sym2 (VertexSplitVert T U))).2
    have hout : s(x, y) = (e' : Sym2 (VertexSplitVert T U)) := Quot.out_eq _
    have hadj' : (T.vertexSplit U).Adj x y := by
      rw [← mem_edgeSet, hout]
      exact e'.2
    have hmap : s(vertexSplitProj x, vertexSplitProj y) = s(a, b) := by
      have h1 : ((T.vertexSplitEdgeEquiv U) e').1 = s(a, b) :=
        congrArg Subtype.val ((T.vertexSplitEdgeEquiv U).apply_symm_apply e)
      rw [vertexSplitEdgeEquiv_apply, Hom.mapEdgeSet_coe] at h1
      change Sym2.map (T.vertexSplitProjHom U) (e' : Sym2 _) = s(a, b) at h1
      rw [← hout, Sym2.map_mk, vertexSplitProjHom_apply, vertexSplitProjHom_apply] at h1
      exact h1
    have hpx : vertexSplitProj x ∈ dbDisjointBlock hk i := by
      have hx_mem : vertexSplitProj x ∈ s(vertexSplitProj x, vertexSplitProj y) :=
        Sym2.mem_mk_left _ _
      rw [hmap, Sym2.mem_iff] at hx_mem
      rcases hx_mem with h | h
      · exact h ▸ haS
      · exact h ▸ hbS
    have hpy : vertexSplitProj y ∈ dbDisjointBlock hk i := by
      have hy_mem : vertexSplitProj y ∈ s(vertexSplitProj x, vertexSplitProj y) :=
        Sym2.mem_mk_right _ _
      rw [hmap, Sym2.mem_iff] at hy_mem
      rcases hy_mem with h | h
      · exact h ▸ haS
      · exact h ▸ hbS
    rcases hC_cov hadj' with hxC | hyC
    · exact ⟨⟨x, hxC⟩, hpx⟩
    · exact ⟨⟨y, hyC⟩, hpy⟩
  let f : Fin (k + 1) → C := fun i ↦ Classical.choose (hpick i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hi : vertexSplitProj (f i).1 ∈ dbDisjointBlock hk i := Classical.choose_spec (hpick i)
    have hj : vertexSplitProj (f j).1 ∈ dbDisjointBlock hk j := Classical.choose_spec (hpick j)
    rw [hij] at hi
    exact dbDisjointBlock_pairwise_eq hk hi hj
  have hcard_le : Nat.card (Fin (k + 1)) ≤ Nat.card C := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq, hC_card] at hcard_le
  exact hcard_le

/-- For `k ≥ 2`, `s, t ≥ 1`, and `p ≥ 3`, every graph in
`treeBlowUpDecompFamily (doubleBroom (2 * k + 1) s t) p` has vertex cover number
(`SimpleGraph.vertexCoverNumNat`) at least `k + 1`. -/
theorem forall_vertexCoverNumNat_doubleBroom_decomp {k s t p : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s)
    (ht : 1 ≤ t) (hp : 3 ≤ p) :
    ∀ P ∈ treeBlowUpDecompFamily (doubleBroom (2 * k + 1) s t) p,
      k + 1 ≤ P.2.vertexCoverNumNat := by
  let T := doubleBroom (2 * k + 1) s t
  have hT : T.IsTree := isTree_doubleBroom (by omega) s t
  let _ : Nontrivial (Fin (2 * k + 1 - 1) ⊕ Fin s ⊕ Fin t) :=
    ⟨⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩,
      fun h ↦ Nat.zero_ne_one (congrArg Fin.val (Sum.inl.inj h))⟩⟩
  intro P hP
  rw [treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isTree hT hp,
    mem_vertexSplitFamily_iff] at hP
  obtain ⟨U, ⟨eP⟩⟩ := hP
  rw [vertexCoverNumNat_congr eP]
  exact le_vertexCoverNumNat_vertexSplit_doubleBroom hk hs ht U

private def dbUpperSplitVert (k s t : ℕ) (hk : 2 ≤ k) : DoubleBroomVert k s t :=
  .inl ⟨2 * k - 3, by omega⟩

private def dbUpperSplitSet (k s t : ℕ) (hk : 2 ≤ k) : Set (DoubleBroomVert k s t) :=
  {dbUpperSplitVert k s t hk}

private def dbUpperSplitEdge {k s t : ℕ} (hk : 2 ≤ k) :
    (doubleBroom (2 * k + 1) s t).edgeSet :=
  ⟨s(dbUpperSplitVert k s t hk, .inl ⟨2 * k - 2, by omega⟩), by
    change (doubleBroom (2 * k + 1) s t).Adj (.inl ⟨2 * k - 3, by omega⟩)
      (.inl ⟨2 * k - 2, by omega⟩)
    rw [doubleBroom_adj_inl_inl]
    left
    dsimp
    omega⟩

private theorem dbUpperSplitEdge_coe {k s t : ℕ} (hk : 2 ≤ k) :
    (dbUpperSplitEdge (s := s) (t := t) hk :
        Sym2 (Fin (2 * k + 1 - 1) ⊕ Fin s ⊕ Fin t)) =
      s(.inl ⟨2 * k - 3, by omega⟩, .inl ⟨2 * k - 2, by omega⟩) := rfl

private noncomputable def dbUpperWitnessCoverMap {k s t : ℕ} (hk : 2 ≤ k) :
    Fin (k + 1) →
      VertexSplitVert (doubleBroom (2 * k + 1) s t) (dbUpperSplitSet k s t hk) := fun j ↦
  if hj0 : j.1 < k - 1 then
    .inl ⟨.inl ⟨2 * j.1, by omega⟩, by
      intro h
      have hval := congrArg Fin.val (Sum.inl.inj h)
      dsimp [dbUpperSplitVert] at hval
      omega⟩
  else if hj1 : j.1 = k - 1 then
    .inr ⟨(dbUpperSplitVert k s t hk, dbUpperSplitEdge hk),
      ⟨rfl, by rw [dbUpperSplitEdge_coe]; exact Sym2.mem_mk_left _ _⟩⟩
  else
    .inl ⟨.inl ⟨2 * k - 1, by omega⟩, by
      intro h
      have hval := congrArg Fin.val (Sum.inl.inj h)
      dsimp [dbUpperSplitVert] at hval
      omega⟩

private theorem dbUpperWitnessCoverMap_lt {k s t : ℕ} (hk : 2 ≤ k) {j : Fin (k + 1)}
    (hj : j.1 < k - 1) :
    ∃ hmem : (.inl ⟨2 * j.1, by omega⟩ : DoubleBroomVert k s t) ∉ dbUpperSplitSet k s t hk,
      dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk j =
        .inl ⟨.inl ⟨2 * j.1, by omega⟩, hmem⟩ := by
  refine ⟨?_, ?_⟩
  · intro h
    have hval := congrArg Fin.val (Sum.inl.inj h)
    dsimp [dbUpperSplitVert] at hval
    omega
  · dsimp only [dbUpperWitnessCoverMap]
    split_ifs
    rfl

private theorem dbUpperWitnessCoverMap_eq {k s t : ℕ} (hk : 2 ≤ k) {j : Fin (k + 1)}
    (hj : j.1 = k - 1) :
    dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk j =
      .inr ⟨(dbUpperSplitVert k s t hk, dbUpperSplitEdge hk),
        ⟨rfl, by rw [dbUpperSplitEdge_coe]; exact Sym2.mem_mk_left _ _⟩⟩ := by
  dsimp only [dbUpperWitnessCoverMap]
  split_ifs
  · omega
  · rfl

private theorem dbUpperWitnessCoverMap_gt {k s t : ℕ} (hk : 2 ≤ k) {j : Fin (k + 1)}
    (hj : k - 1 < j.1) :
    ∃ hmem : (.inl ⟨2 * k - 1, by omega⟩ : DoubleBroomVert k s t) ∉
        dbUpperSplitSet k s t hk,
      dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk j =
        .inl ⟨.inl ⟨2 * k - 1, by omega⟩, hmem⟩ := by
  refine ⟨?_, ?_⟩
  · intro h
    have hval := congrArg Fin.val (Sum.inl.inj h)
    dsimp [dbUpperSplitVert] at hval
    omega
  · dsimp only [dbUpperWitnessCoverMap]
    split_ifs <;> first | omega | rfl

private theorem dbUpperWitnessCoverMap_inj {k s t : ℕ} (hk : 2 ≤ k) :
    Function.Injective (dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk) := by
  intro i j h
  rcases lt_trichotomy i.1 (k - 1) with hi_lt | hi_eq | hi_gt <;>
    rcases lt_trichotomy j.1 (k - 1) with hj_lt | hj_eq | hj_gt
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hi_lt
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hj_lt
    rw [hi, hj] at h
    have hval := congrArg Fin.val (Sum.inl.inj (Subtype.mk.inj (Sum.inl.inj h)))
    exact Fin.ext (by dsimp at hval; omega)
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hi_lt
    have hj := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hj_eq
    rw [hi, hj] at h
    cases h
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hi_lt
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hj_gt
    rw [hi, hj] at h
    have hval := congrArg Fin.val (Sum.inl.inj (Subtype.mk.inj (Sum.inl.inj h)))
    dsimp at hval; omega
  · have hi := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hi_eq
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hj_lt
    rw [hi, hj] at h
    cases h
  · exact Fin.ext (hi_eq.trans hj_eq.symm)
  · have hi := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hi_eq
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hj_gt
    rw [hi, hj] at h
    cases h
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hi_gt
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hj_lt
    rw [hi, hj] at h
    have hval := congrArg Fin.val (Sum.inl.inj (Subtype.mk.inj (Sum.inl.inj h)))
    dsimp at hval; omega
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hi_gt
    have hj := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hj_eq
    rw [hi, hj] at h
    cases h
  · exact Fin.ext (by omega)

private theorem isIndepSet_dbUpperWitness {k s t : ℕ} (hk : 2 ≤ k) :
    ((doubleBroom (2 * k + 1) s t).vertexSplit (dbUpperSplitSet k s t hk)).IsIndepSet
      (Set.range (dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk)) := by
  let φ := dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij hadj
  rcases lt_trichotomy i.1 (k - 1) with hi_lt | hi_eq | hi_gt <;>
    rcases lt_trichotomy j.1 (k - 1) with hj_lt | hj_eq | hj_gt
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hi_lt
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hj_lt
    rw [hi, hj, vertexSplit_adj_inl_inl, doubleBroom_adj_inl_inl] at hadj
    dsimp at hadj; omega
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hi_lt
    have hj := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hj_eq
    rw [hi, hj, vertexSplit_adj_inl_inr] at hadj
    dsimp only [dbUpperSplitEdge, dbUpperSplitVert] at hadj
    have hmem : (.inl ⟨2 * i.1, by omega⟩ : Fin (2 * k + 1 - 1) ⊕ Fin s ⊕ Fin t) ∈
        s(.inl ⟨2 * k - 3, by omega⟩, .inl ⟨2 * k - 2, by omega⟩) :=
      hadj ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
      have hval := congrArg Fin.val (Sum.inl.inj h1) <;>
      dsimp at hval <;> omega
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hi_lt
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hj_gt
    rw [hi, hj, vertexSplit_adj_inl_inl, doubleBroom_adj_inl_inl] at hadj
    dsimp at hadj; omega
  · have hi := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hi_eq
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hj_lt
    rw [hi, hj, vertexSplit_adj_inr_inl] at hadj
    dsimp only [dbUpperSplitEdge, dbUpperSplitVert] at hadj
    have hmem : (.inl ⟨2 * j.1, by omega⟩ : Fin (2 * k + 1 - 1) ⊕ Fin s ⊕ Fin t) ∈
        s(.inl ⟨2 * k - 3, by omega⟩, .inl ⟨2 * k - 2, by omega⟩) :=
      hadj ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
      have hval := congrArg Fin.val (Sum.inl.inj h1) <;>
      dsimp at hval <;> omega
  · have hi := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hi_eq
    have hj := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hj_eq
    rw [hi, hj, vertexSplit_adj_inr_inr] at hadj
    exact hadj.2 rfl
  · have hi := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hi_eq
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hj_gt
    rw [hi, hj, vertexSplit_adj_inr_inl] at hadj
    dsimp only [dbUpperSplitEdge, dbUpperSplitVert] at hadj
    have hmem : (.inl ⟨2 * k - 1, by omega⟩ : Fin (2 * k + 1 - 1) ⊕ Fin s ⊕ Fin t) ∈
        s(.inl ⟨2 * k - 3, by omega⟩, .inl ⟨2 * k - 2, by omega⟩) :=
      hadj ▸ Sym2.mem_mk_right _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
      have hval := congrArg Fin.val (Sum.inl.inj h1) <;>
      dsimp at hval <;> omega
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hi_gt
    obtain ⟨_, hj⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk hj_lt
    rw [hi, hj, vertexSplit_adj_inl_inl, doubleBroom_adj_inl_inl] at hadj
    dsimp at hadj; omega
  · obtain ⟨_, hi⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk hi_gt
    have hj := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk hj_eq
    rw [hi, hj, vertexSplit_adj_inl_inr] at hadj
    dsimp only [dbUpperSplitEdge, dbUpperSplitVert] at hadj
    have hmem : (.inl ⟨2 * k - 1, by omega⟩ : Fin (2 * k + 1 - 1) ⊕ Fin s ⊕ Fin t) ∈
        s(.inl ⟨2 * k - 3, by omega⟩, .inl ⟨2 * k - 2, by omega⟩) :=
      hadj ▸ Sym2.mem_mk_left _ _
    rcases Sym2.mem_iff.mp hmem with h1 | h1 <;>
      have hval := congrArg Fin.val (Sum.inl.inj h1) <;>
      dsimp at hval <;> omega
  · exact hij (congrArg φ (Fin.ext (by omega)))

private theorem isVertexCover_dbUpperWitness {k s t : ℕ} (hk : 2 ≤ k) :
    ((doubleBroom (2 * k + 1) s t).vertexSplit (dbUpperSplitSet k s t hk)).IsVertexCover
      (Set.range (dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk)) := by
  let T := doubleBroom (2 * k + 1) s t
  let U := dbUpperSplitSet k s t hk
  let φ := dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk
  have h_inl_inr : ∀ u q,
      (T.vertexSplit U).Adj (.inl u) (.inr q) →
      .inl u ∈ Set.range φ ∨ .inr q ∈ Set.range φ := by
    intro ⟨u, hu⟩ ⟨⟨qu, qe⟩, hqU, _⟩ hadj
    rw [vertexSplit_adj_inl_inr] at hadj
    dsimp only at hadj
    have hqu : qu = dbUpperSplitVert k s t hk := hqU
    subst hqu
    have hu_adj : T.Adj u (dbUpperSplitVert k s t hk) := by
      rw [← mem_edgeSet, ← hadj]
      exact qe.2
    dsimp only [T, dbUpperSplitVert] at hu_adj
    rcases u with iu | au | bu
    · rw [doubleBroom_adj_inl_inl] at hu_adj
      rcases hu_adj with h1 | h1
      · left
        obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk
          (j := ⟨k - 2, by omega⟩) (by dsimp; omega)
        refine ⟨⟨k - 2, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext ?_))⟩
        dsimp at h1
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · right
        have heq := dbUpperWitnessCoverMap_eq (s := s) (t := t) hk
          (j := ⟨k - 1, by omega⟩) rfl
        have heq_e : dbUpperSplitEdge (s := s) (t := t) hk = qe := by
          apply Subtype.ext
          rw [dbUpperSplitEdge_coe, hadj]
          dsimp at h1
          have hiu : iu = ⟨2 * k - 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hiu, Sym2.eq_swap]
          rfl
        refine ⟨⟨k - 1, by omega⟩, heq.trans (congrArg Sum.inr (Subtype.ext ?_))⟩
        exact Prod.ext rfl heq_e
    · rw [doubleBroom_adj_inr_inl_inl] at hu_adj
      dsimp at hu_adj
      omega
    · rw [doubleBroom_adj_inr_inr_inl] at hu_adj
      dsimp at hu_adj
      omega
  rintro (⟨u, hu⟩ | ⟨⟨qu, qe⟩, hqU, hq_mem⟩) (⟨v, hv⟩ | ⟨⟨qv, qev⟩, hqvU, hqv_mem⟩) hxy
  · rw [vertexSplit_adj_inl_inl] at hxy
    have hu_ne : u ≠ dbUpperSplitVert k s t hk := hu
    have hv_ne : v ≠ dbUpperSplitVert k s t hk := hv
    rcases u with iu | xu <;> rcases v with iv | yv
    · rw [doubleBroom_adj_inl_inl] at hxy
      have hiu : iu.1 ≠ 2 * k - 3 := fun h ↦ hu_ne (congrArg Sum.inl (Fin.ext h))
      have hiv : iv.1 ≠ 2 * k - 3 := fun h ↦ hv_ne (congrArg Sum.inl (Fin.ext h))
      by_cases hiu_end : iu.1 = 2 * k - 1
      · left
        obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk
          (j := ⟨k, by omega⟩) (by dsimp; omega)
        exact ⟨⟨k, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
          (congrArg Sum.inl (Fin.ext hiu_end.symm))))⟩
      · by_cases hiv_end : iv.1 = 2 * k - 1
        · right
          obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk
            (j := ⟨k, by omega⟩) (by dsimp; omega)
          exact ⟨⟨k, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
            (congrArg Sum.inl (Fin.ext hiv_end.symm))))⟩
        · have hlt : iu.1 ≤ 2 * k - 4 ∨ iv.1 ≤ 2 * k - 4 := by omega
          have heven : iu.1 % 2 = 0 ∨ iv.1 % 2 = 0 := by omega
          rcases heven with hiu_ev | hiv_ev
          · left
            obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk
              (j := ⟨iu.1 / 2, by omega⟩) (by dsimp; omega)
            exact ⟨⟨iu.1 / 2, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
              (congrArg Sum.inl (Fin.ext (by dsimp; omega)))))⟩
          · right
            obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk
              (j := ⟨iv.1 / 2, by omega⟩) (by dsimp; omega)
            exact ⟨⟨iv.1 / 2, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
              (congrArg Sum.inl (Fin.ext (by dsimp; omega)))))⟩
    · rcases yv with av | bv
      · rw [doubleBroom_adj_inl_inr_inl] at hxy
        left
        obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk
          (j := ⟨0, by omega⟩) (by dsimp; omega)
        exact ⟨⟨0, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
          (congrArg Sum.inl (Fin.ext (by dsimp at hxy ⊢; omega)))))⟩
      · rw [doubleBroom_adj_inl_inr_inr] at hxy
        left
        obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk
          (j := ⟨k, by omega⟩) (by dsimp; omega)
        exact ⟨⟨k, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
          (congrArg Sum.inl (Fin.ext (by dsimp at hxy ⊢; omega)))))⟩
    · rcases xu with au | bu
      · rw [doubleBroom_adj_inr_inl_inl] at hxy
        right
        obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_lt (s := s) (t := t) hk
          (j := ⟨0, by omega⟩) (by dsimp; omega)
        exact ⟨⟨0, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
          (congrArg Sum.inl (Fin.ext (by dsimp at hxy ⊢; omega)))))⟩
      · rw [doubleBroom_adj_inr_inr_inl] at hxy
        right
        obtain ⟨_, heq⟩ := dbUpperWitnessCoverMap_gt (s := s) (t := t) hk
          (j := ⟨k, by omega⟩) (by dsimp; omega)
        exact ⟨⟨k, by omega⟩, heq.trans (congrArg Sum.inl (Subtype.ext
          (congrArg Sum.inl (Fin.ext (by dsimp at hxy ⊢; omega)))))⟩
    · exact False.elim (not_doubleBroom_adj_inr_inr _ _ hxy)
  · exact h_inl_inr ⟨u, hu⟩ ⟨⟨qv, qev⟩, hqvU, hqv_mem⟩ hxy
  · exact (h_inl_inr ⟨v, hv⟩ ⟨⟨qu, qe⟩, hqU, hq_mem⟩ hxy.symm).symm
  · rw [vertexSplit_adj_inr_inr] at hxy
    have h1 : qu = dbUpperSplitVert k s t hk := hqU
    have h2 : qv = dbUpperSplitVert k s t hk := hqvU
    exact False.elim (hxy.2 (h1.trans h2.symm))

private theorem isIndepVertexCover_dbUpperWitness {k s t : ℕ} (hk : 2 ≤ k) :
    IsIndepVertexCover
      ((doubleBroom (2 * k + 1) s t).vertexSplit (dbUpperSplitSet k s t hk))
      (Set.range (dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk)) :=
  isIndepVertexCover_iff.mpr
    ⟨isIndepSet_dbUpperWitness hk, isVertexCover_dbUpperWitness hk⟩

/-- For `k ≥ 2`, `s, t ≥ 1`, and `p ≥ 3`, the tree blow-up parameter of
`doubleBroom (2 * k + 1) s t` equals `k + 1`. -/
theorem treeBlowUpParamQ_doubleBroom {k s t p : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hp : 3 ≤ p) :
    treeBlowUpParamQ (doubleBroom (2 * k + 1) s t) p = k + 1 := by
  classical
  let T := doubleBroom (2 * k + 1) s t
  have hT : T.IsTree := isTree_doubleBroom (by omega) s t
  let _ : Nontrivial (Fin (2 * k + 1 - 1) ⊕ Fin s ⊕ Fin t) :=
    ⟨⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩,
      fun h ↦ Nat.zero_ne_one (congrArg Fin.val (Sum.inl.inj h))⟩⟩
  let _ : Fintype T.edgeSet := Fintype.ofFinite T.edgeSet
  apply le_antisymm
  · let U := dbUpperSplitSet k s t hk
    let _ : Finite (VertexSplitVert T U) := Finite.of_fintype _
    let φ := dbUpperWitnessCoverMap (k := k) (s := s) (t := t) hk
    have hIC := isIndepVertexCover_dbUpperWitness (k := k) (s := s) (t := t) hk
    have hcard : (Set.range φ).ncard = k + 1 := by
      rw [← Set.image_univ, Set.ncard_image_of_injective _ (dbUpperWitnessCoverMap_inj hk),
        Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hind_le : (T.vertexSplit U).indepCoveringNumber ≤ k + 1 :=
      hcard ▸ hIC.indepCoveringNumber_le
    let P := finModelOfFinite (T.vertexSplit U)
    let eP : P.2 ≃g T.vertexSplit U := finModelIso (T.vertexSplit U)
    have hP_mem : P ∈ treeBlowUpDecompFamily T p := by
      rw [treeBlowUpDecompFamily_eq_vertexSplitFamily_of_isTree hT hp, mem_vertexSplitFamily_iff]
      exact ⟨U, ⟨eP⟩⟩
    have hP_bip : P.2.IsBipartite := (hT.isBipartite.vertexSplit U).of_hom eP.toHom
    have hq_le : treeBlowUpParamQ T p ≤ P.2.indepCoveringNumber := by
      rw [treeBlowUpParamQ_def]
      exact familyIndepCoverNum_le_of_mem hP_mem hP_bip
    rw [Iso.indepCoveringNumber_eq eP] at hq_le
    exact hq_le.trans hind_le
  · obtain ⟨P, hP, hP_bip, hP_q⟩ :=
      exists_mem_bipartite_indepCoveringNumber_eq
        (exists_mem_treeBlowUpDecompFamily_isBipartite hT.isBipartite (isTree_ne_bot hT) hp)
    rw [← treeBlowUpParamQ_def] at hP_q
    have hcov := forall_vertexCoverNumNat_doubleBroom_decomp hk hs ht hp P hP
    exact (hcov.trans (vertexCoverNumNat_le_indepCoveringNumber hP_bip)).trans_eq hP_q

/-! ### 3. Boundary Family and Main Double Broom Corollary -/

/-- For `k ≥ 2`, `s, t ≥ 1`, and `p ≥ 3`, the boundary family of `doubleBroom (2 * k + 1) s t`
is the singleton family `{completeGraph (Fin (k + 1))}`. -/
theorem boundaryFamily_doubleBroom {k s t p : ℕ} (hk : 2 ≤ k) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hp : 3 ≤ p) :
    boundaryFamily (doubleBroom (2 * k + 1) s t) p =
      singletonFamily (completeGraph (Fin (k + 1))) := by
  have hq := treeBlowUpParamQ_doubleBroom hk hs ht hp
  have hcov := forall_vertexCoverNumNat_doubleBroom_decomp hk hs ht hp
  rw [← hq]
  exact boundaryFamily_of_forall (by omega) (by rw [hq]; exact hcov)

private theorem completeGraph_succ_free_top (k : ℕ) :
    (completeGraph (Fin (k + 1))).Free (⊤ : SimpleGraph (Fin k)) := by
  rintro ⟨f⟩
  have h := Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_fin] at h
  omega

private theorem familyExtremalNum_singleton_completeGraph (k : ℕ) :
    familyExtremalNum k (singletonFamily (completeGraph (Fin (k + 1)))) = k.choose 2 := by
  classical
  have htop_free :
      FamilyFree (singletonFamily (completeGraph (Fin (k + 1))))
        (⊤ : SimpleGraph (Fin k)) :=
    (familyFree_singletonFamily _ _).mpr (completeGraph_succ_free_top k)
  apply le_antisymm
  · obtain ⟨G, _, _, hcard⟩ := exists_familyFree_card_edgeFinset_eq ⟨⊤, htop_free⟩
    rw [← hcard, ← Set.ncard_coe_finset, coe_edgeFinset]
    calc
      G.edgeSet.ncard ≤ (⊤ : SimpleGraph (Fin k)).edgeSet.ncard :=
        Set.ncard_le_ncard (edgeSet_mono le_top) (Set.toFinite _)
      _ = #(⊤ : SimpleGraph (Fin k)).edgeFinset := by
        rw [← coe_edgeFinset, Set.ncard_coe_finset]
      _ = k.choose 2 := by rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  · have hle := card_edgeFinset_le_familyExtremalNum htop_free
    rwa [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at hle

private theorem isFamilyExtremal_singleton_completeGraph_iff (k : ℕ)
    (Q : SimpleGraph (Fin k)) :
    IsFamilyExtremal (singletonFamily (completeGraph (Fin (k + 1)))) Q ↔ Q = ⊤ := by
  classical
  rw [isFamilyExtremal_iff_card_edgeFinset, Fintype.card_fin,
    familyExtremalNum_singleton_completeGraph]
  constructor
  · rintro ⟨_, hcard⟩
    have hsub : Q.edgeFinset ⊆ (⊤ : SimpleGraph (Fin k)).edgeFinset := edgeFinset_mono le_top
    have htop_card : #(⊤ : SimpleGraph (Fin k)).edgeFinset = k.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    exact edgeFinset_inj.mp (Finset.eq_of_subset_of_card_le hsub (by omega))
  · rintro rfl
    refine ⟨(familyFree_singletonFamily _ _).mpr (completeGraph_succ_free_top k), ?_⟩
    have htop : #(⊤ : SimpleGraph (Fin k)).edgeFinset = k.choose 2 := by
      rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    convert htop

/-- **Double broom Turán corollary (`main.tex:357-364`)**: for integers `k, s, t ≥ 2` and `p ≥ 3`,
modeling Chi and Yuan's $B(2k, s, t)$ as `doubleBroom (2 * k + 1) s t` (spine `Fin (2 * k)` under
`SimpleGraph.doubleBroom`'s `m - 1` spine convention), there exists `N : ℕ` such that for every
`n ≥ N`, the extremal number of `(doubleBroom (2 * k + 1) s t).edgeBlowUp (p + 1)` on `n`
vertices equals `turanApexEdgeCount n p (k + 1)`, and the unique extremal graph on `n` vertices up
to isomorphism is `turanApexJoin n p (k + 1)`. -/
theorem doubleBroom_corollary {k s t p : ℕ} (hk : 2 ≤ k) (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hp : 3 ≤ p) :
    ∃ N : ℕ, ∀ n ≥ N,
      extremalNumber n ((doubleBroom (2 * k + 1) s t).edgeBlowUp (p + 1)) =
        turanApexEdgeCount n p (k + 1) ∧
      ∀ {V : Type*} [Fintype V], Fintype.card V = n →
        ∀ (L : SimpleGraph V) [DecidableRel L.Adj],
          L.IsExtremal ((doubleBroom (2 * k + 1) s t).edgeBlowUp (p + 1)).Free ↔
            Nonempty (L ≃g turanApexJoin n p (k + 1)) := by
  obtain ⟨A, B, hTree, hAB, hcov, _, _, hle, hmin, _, _⟩ :=
    doubleBroom_bipartite_witness hk hs ht
  obtain ⟨N, hN⟩ := main_theorem hTree hp hAB hcov hle hmin
  have hq : treeBlowUpParamQ (doubleBroom (2 * k + 1) s t) p = k + 1 :=
    treeBlowUpParamQ_doubleBroom hk (by omega) (by omega) hp
  have hB : boundaryFamily (doubleBroom (2 * k + 1) s t) p =
      singletonFamily (completeGraph (Fin (k + 1))) :=
    boundaryFamily_doubleBroom hk (by omega) (by omega) hp
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hnum, hchar⟩ := hN n hn
  refine ⟨?_, ?_⟩
  · rw [hq, hB] at hnum
    rw [hnum, turanApexEdgeCount_eq_turanIndepEdgeCount_add n p (k + 1)]
    simp only [Nat.add_sub_cancel, familyExtremalNum_singleton_completeGraph]
  · intro V _ hV L _
    rw [hchar hV L, isInExtremalBlowUpFamily_iff, hq, hB]
    constructor
    · rintro ⟨_, Q, hQ, ⟨e⟩⟩
      have hQ_top : Q = ⊤ := (isFamilyExtremal_singleton_completeGraph_iff k Q).mp hQ
      rw [hQ_top, ← turanApexJoin_def] at e
      exact ⟨e⟩
    · rintro ⟨e⟩
      have hcard : k + 1 - 1 ≤ n := by
        have hle_card := Fintype.card_congr e.toEquiv
        rw [hV, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hle_card
        omega
      refine ⟨hcard, ⊤, (isFamilyExtremal_singleton_completeGraph_iff k ⊤).mpr rfl, ⟨?_⟩⟩
      rw [← turanApexJoin_def]
      exact e

end Papers.arxiv_2206_05162
