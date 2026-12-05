module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07214.Substructures
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Determinants of Incidence Matrices for Rootless Mixed Trees (Lemmas 2.1 and 2.2)

Formalizes the rooted-tree parent-edge bijection, distance characterization of edges directed away
from the root, the triangular determinant identity for incidence matrices supported on parent edges,
and Lemmas 2.1 and 2.2 of `arXiv:2207.07214` (for both canonical vertex-to-parent-edge alignment
and arbitrary orderings on any general incidence matrix satisfying `IsIncidenceS`/`IsIncidenceT`).

## Main declarations

- `treePath`, `treeDepth`, `treeDepth_eq_dist`, `treeParent`, `treeParent_adj`,
  `treePath_eq_concat_parent`, `treeDepth_parent_add_one`, `treeParent_eq_iff_adj_and_dist`,
  `treeParentEdge`, `treeParentEdgeEquiv`
- `det_of_supported_on_treeParentEdge`
- `awayArcCount`, `awayDigonCount`
- `det_incidenceS_rootlessTree`, `norm_det_isIncidenceS_rootlessTree` (Lemma 2.1)
- `det_incidenceT_rootlessTree`, `norm_det_isIncidenceT_rootlessTree` (Lemma 2.2)

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Section 2 (line 208): rootless tree, away/towards root via tree distance.
  - Lemma 2.1 (lines 210–233): `det_incidenceS_rootlessTree`, `norm_det_isIncidenceS_rootlessTree`.
  - Lemma 2.2 (lines 235–237): `det_incidenceT_rootlessTree`, `norm_det_isIncidenceT_rootlessTree`.

## Formalization Notes

None for Lemmas 2.1 and 2.2 once `incidenceS` and `incidenceT` follow the general recurrences
(lines 170–175, 190–195).
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Rooted Tree Paths, Parent Edges, and Distance Characterization -/

section RootedTree

variable {W : Type*} {T : SimpleGraph W}

/-- The unique path from root `r` to `v` in a tree `T`. -/
noncomputable def treePath (hT : T.IsTree) (r v : W) : T.Path r v := by
  classical
  exact (hT.connected r v).some.toPath

/-- Every path from `r` to `v` in a tree `T` coincides with `treePath hT r v`. -/
theorem treePath_unique (hT : T.IsTree) (r v : W) (p : T.Path r v) :
    p = treePath hT r v :=
  (hT.isAcyclic.subsingleton_path r v).elim p (treePath hT r v)

/-- Depth of `v` from root `r` in a tree `T`, defined as the length of `treePath hT r v`. -/
noncomputable def treeDepth (hT : T.IsTree) (r v : W) : ℕ :=
  (treePath hT r v).1.length

/-- In a tree, `treeDepth hT r v` equals the graph distance `T.dist r v`. -/
theorem treeDepth_eq_dist (hT : T.IsTree) (r v : W) :
    treeDepth hT r v = T.dist r v := by
  classical
  have hle : T.dist r v ≤ treeDepth hT r v := SimpleGraph.dist_le (treePath hT r v).1
  obtain ⟨p, hp⟩ := (hT.connected r v).exists_walk_length_eq_dist
  have hge : treeDepth hT r v ≤ T.dist r v := by
    rw [← hp, treeDepth, ← treePath_unique hT r v p.toPath]
    exact Walk.length_bypass_le_length p
  exact le_antisymm hge hle

/-- The path from `r` to a non-root vertex `v ≠ r` is non-nil. -/
theorem treePath_not_nil (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) :
    ¬ (treePath hT r v.1).1.Nil := by
  intro hnil
  exact v.2 (Walk.Nil.eq hnil).symm

/-- The parent of a non-root vertex `v` in the tree `T` rooted at `r`. -/
noncomputable def treeParent (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) : W :=
  (treePath hT r v.1).1.penultimate

/-- Every non-root vertex `v` is adjacent to its parent `treeParent hT r v`. -/
theorem treeParent_adj (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) :
    T.Adj (treeParent hT r v) v.1 :=
  Walk.adj_penultimate (treePath_not_nil hT r v)

/-- The unique path from `r` to `v` equals the path from `r` to `treeParent hT r v` concatenated
with the parent edge. -/
theorem treePath_eq_concat_parent (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) :
    (treePath hT r v.1).1 =
      (treePath hT r (treeParent hT r v)).1.concat (treeParent_adj hT r v) :=
  hT.isAcyclic.path_concat (treePath hT r (treeParent hT r v)).2 (treePath hT r v.1).2
    (treeParent_adj hT r v)
    (List.mem_of_mem_dropLast (Walk.penultimate_mem_dropLast_support (treePath_not_nil hT r v)))

/-- The depth of a non-root vertex exceeds the depth of its parent by `1`. -/
theorem treeDepth_parent_add_one (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) :
    treeDepth hT r (treeParent hT r v) + 1 = treeDepth hT r v.1 := by
  unfold treeDepth
  rw [treePath_eq_concat_parent hT r v, Walk.length_concat]

/-- Distance characterization of `treeParent` (matching line 208: `d_{ru} = d_{rv} - 1`):
`u = treeParent hT r v` iff `T.Adj u v.1` and `T.dist r u + 1 = T.dist r v.1`. -/
theorem treeParent_eq_iff_adj_and_dist (hT : T.IsTree) (r : W) (u : W)
    (v : {w : W // w ≠ r}) :
    u = treeParent hT r v ↔ T.Adj u v.1 ∧ T.dist r u + 1 = T.dist r v.1 := by
  constructor
  · rintro rfl
    refine ⟨treeParent_adj hT r v, ?_⟩
    rw [← treeDepth_eq_dist, ← treeDepth_eq_dist]
    exact treeDepth_parent_add_one hT r v
  · rintro ⟨hadj, hdist⟩
    have hvnot : v.1 ∉ (treePath hT r u).1.support := by
      intro hvmem
      have hcat := hT.isAcyclic.path_concat (treePath hT r v.1).2 (treePath hT r u).2
        hadj.symm hvmem
      have hlen : treeDepth hT r u = treeDepth hT r v.1 + 1 := by
        unfold treeDepth; rw [hcat, Walk.length_concat]
      rw [treeDepth_eq_dist, treeDepth_eq_dist] at hlen
      omega
    have hpath : ((treePath hT r u).1.concat hadj).IsPath :=
      (treePath hT r u).2.concat hvnot hadj
    have heq : (treePath hT r v.1).1 = (treePath hT r u).1.concat hadj := by
      have hsub := treePath_unique hT r v.1 ⟨_, hpath⟩
      exact (congrArg Subtype.val hsub).symm
    unfold treeParent
    rw [heq, Walk.penultimate_concat]

/-- The parent edge `{treeParent hT r v, v}` of a non-root vertex `v`. -/
noncomputable def treeParentEdge [Fintype W] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) : T.edgeFinset :=
  ⟨s(treeParent hT r v, v.1), SimpleGraph.mem_edgeFinset.mpr (treeParent_adj hT r v)⟩

/-- Underlying edge of `treeParentEdge`. -/
@[simp] theorem treeParentEdge_val [Fintype W] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) :
    (treeParentEdge hT r v).1 = s(treeParent hT r v, v.1) := by rfl

/-- Distinct non-root vertices have distinct parent edges. -/
theorem treeParentEdge_injective [Fintype W] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : W) : Function.Injective (treeParentEdge hT r) := by
  intro v₁ v₂ h
  have hval : s(treeParent hT r v₁, v₁.1) = s(treeParent hT r v₂, v₂.1) :=
    congrArg Subtype.val h
  rw [Sym2.eq_iff] at hval
  rcases hval with ⟨_, hv⟩ | ⟨h1, h2⟩
  · exact Subtype.ext hv
  · exfalso
    have hd1 := treeDepth_parent_add_one hT r v₁
    have hd2 := treeDepth_parent_add_one hT r v₂
    rw [h1] at hd1
    rw [← h2] at hd2
    omega

/-- Canonical bijection between non-root vertices `{w : W // w ≠ r}` and edges `T.edgeFinset`
of a finite tree `T`. -/
noncomputable def treeParentEdgeEquiv [Fintype W] [DecidableEq W] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : W) : {w : W // w ≠ r} ≃ T.edgeFinset :=
  Equiv.ofBijective (treeParentEdge hT r) <|
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨treeParentEdge_injective hT r, by
      have hcard := hT.card_edgeFinset
      have hcomp :
          Fintype.card {w : W // ¬ w = r} = Fintype.card W - Fintype.card {w : W // w = r} :=
        Fintype.card_subtype_compl (fun w : W ↦ w = r)
      have huniq : Fintype.card {w : W // w = r} = 1 := Fintype.card_unique
      have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩
      rw [Fintype.card_coe]
      change Fintype.card {w : W // ¬ w = r} = T.edgeFinset.card
      omega⟩

@[simp] theorem treeParentEdgeEquiv_apply [Fintype W] [DecidableEq W] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : W) (v : {w : W // w ≠ r}) :
    treeParentEdgeEquiv hT r v = treeParentEdge hT r v := by rfl

/-- **Triangular determinant identity on a rooted tree**: any square matrix `M` indexed by
non-root vertices `{w : W // w ≠ r}` whose `(u, v)` entry vanishes whenever `u` is not incident
to `treeParentEdge hT r v` has determinant equal to the product of its diagonal entries. -/
theorem det_of_supported_on_treeParentEdge [Fintype W] [DecidableEq W] [DecidableRel T.Adj]
    (hT : T.IsTree) (r : W) (M : Matrix {w : W // w ≠ r} {w : W // w ≠ r} ℂ)
    (hM : ∀ u v : {w : W // w ≠ r}, u.1 ∉ (treeParentEdge hT r v).1 → M u v = 0) :
    M.det = ∏ v : {w : W // w ≠ r}, M v v := by
  rw [Matrix.det_apply]
  rw [Finset.sum_eq_single (1 : Equiv.Perm {w : W // w ≠ r})]
  · simp
  · intro σ _ hne
    suffices hprod : ∏ v : {w : W // w ≠ r}, M (σ v) v = 0 by simp [hprod]
    by_contra hnz
    change (∏ v : {w : W // w ≠ r}, M (σ v) v) ≠ 0 at hnz
    rw [Finset.prod_ne_zero_iff] at hnz
    have hle : ∀ v : {w : W // w ≠ r},
        treeDepth hT r (σ v).1 ≤ treeDepth hT r v.1 := by
      intro v
      have hm : M (σ v) v ≠ 0 := hnz v (Finset.mem_univ v)
      have hinc : (σ v).1 ∈ (treeParentEdge hT r v).1 := by
        by_contra hnot; exact hm (hM (σ v) v hnot)
      simp only [treeParentEdge, Sym2.mem_iff] at hinc
      rcases hinc with hp | hv
      · rw [hp]; have := treeDepth_parent_add_one hT r v; omega
      · rw [hv]
    have hlt_ex : ∃ v : {w : W // w ≠ r},
        treeDepth hT r (σ v).1 < treeDepth hT r v.1 := by
      have hex : ∃ v : {w : W // w ≠ r}, σ v ≠ v := by
        by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
      obtain ⟨v, hvne⟩ := hex
      refine ⟨v, ?_⟩
      have hm : M (σ v) v ≠ 0 := hnz v (Finset.mem_univ v)
      have hinc : (σ v).1 ∈ (treeParentEdge hT r v).1 := by
        by_contra hnot; exact hm (hM (σ v) v hnot)
      simp only [treeParentEdge, Sym2.mem_iff] at hinc
      rcases hinc with hp | hv
      · rw [hp]; have := treeDepth_parent_add_one hT r v; omega
      · exact absurd (Subtype.ext hv) hvne
    obtain ⟨v₀, hv₀⟩ := hlt_ex
    have hsum_lt : ∑ v : {w : W // w ≠ r}, treeDepth hT r (σ v).1 <
        ∑ v : {w : W // w ≠ r}, treeDepth hT r v.1 :=
      Finset.sum_lt_sum (fun v _ ↦ hle v) ⟨v₀, Finset.mem_univ v₀, hv₀⟩
    have hsum_eq : ∑ v : {w : W // w ≠ r}, treeDepth hT r (σ v).1 =
        ∑ v : {w : W // w ≠ r}, treeDepth hT r v.1 :=
      Equiv.sum_comp σ (fun v : {w : W // w ≠ r} ↦ treeDepth hT r v.1)
    omega
  · intro h; exact absurd (Finset.mem_univ _) h

end RootedTree

/-! ### 2. Lemmas 2.1 and 2.2: Determinants of Rootless Mixed Trees -/

section Lemmas21And22

variable {V W : Type*} [Fintype W]

/-- Number `α` of directed arcs of `X` in a rooted tree `(T, r)` (embedded via `ι`) oriented away
from the root `r` (i.e., from `treeParent hT r v` to `v`). -/
noncomputable def awayArcCount [DecidableEq W] (X : MixedGraph V) [DecidableRel X.arc]
    {T : SimpleGraph W} (hT : T.IsTree) (ι : T →g X.underlyingGraph) (r : W) : ℕ :=
  (Finset.univ.filter fun v : {w : W // w ≠ r} ↦ X.arc (ι (treeParent hT r v)) (ι v.1)).card

/-- Number `β` of digons of `X` in a rooted tree `(T, r)` (embedded via `ι`) oriented away from
the root `r` under digon orientation `o`. -/
noncomputable def awayDigonCount (X : MixedGraph V) (o : DigonOrientation X)
    {T : SimpleGraph W} (hT : T.IsTree) (ι : T →g X.underlyingGraph) (r : W) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : {w : W // w ≠ r} ↦
    o.dir (ι (treeParent hT r v)) (ι v.1)).card

/-- Map an edge of `T` along a graph homomorphism `ι : T →g X.underlyingGraph` into
`X.underlyingGraph.edgeFinset`. -/
def mapEdgeFinset [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T : SimpleGraph W} [DecidableRel T.Adj]
    (ι : T →g X.underlyingGraph) (e : T.edgeFinset) : X.underlyingGraph.edgeFinset :=
  ⟨Sym2.map ι e.1, SimpleGraph.mem_edgeFinset.mpr <| by
    rcases e with ⟨eVal, heMem⟩
    induction eVal using Sym2.ind with
    | _ x y => exact ι.map_rel (SimpleGraph.mem_edgeFinset.mp heMem)⟩

/-- Underlying unordered pair of `mapEdgeFinset X ι e`. -/
@[simp] theorem mapEdgeFinset_val [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {T : SimpleGraph W} [DecidableRel T.Adj]
    (ι : T →g X.underlyingGraph) (e : T.edgeFinset) :
    (mapEdgeFinset X ι e).1 = Sym2.map ι e.1 := by rfl

/-- **Lemma 2.1 (canonical alignment)** (lines 210–233): for a rootless mixed tree `(T, r)`
embedded injectively in `X` via `ι`, the determinant of the special incidence submatrix
`S(M_R)` with columns aligned to `treeParentEdge` equals `(-star omega2) ^ α * (-1) ^ β`. -/
theorem det_incidenceS_rootlessTree [DecidableEq W] [DecidableEq V] (X : MixedGraph V)
    [DecidableRel X.arc] (o : DigonOrientation X)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι) (r : W) :
    (Matrix.of fun u v : {w : W // w ≠ r} ↦
      incidenceSEntry X o (ι u.1) (Sym2.map ι (treeParentEdge hT r v).1)).det =
      (-star omega2) ^ awayArcCount X hT ι r * (-1 : ℂ) ^ awayDigonCount X o hT ι r := by
  classical
  rw [det_of_supported_on_treeParentEdge hT r]
  · have hdiag : ∀ v : {w : W // w ≠ r},
        incidenceSEntry X o (ι v.1) (Sym2.map ι (treeParentEdge hT r v).1) =
          (if X.arc (ι (treeParent hT r v)) (ι v.1) then -star omega2 else 1) *
          (if o.dir (ι (treeParent hT r v)) (ι v.1) then -1 else 1) := by
      intro v
      change incidenceSEntry X o (ι v.1) s(ι (treeParent hT r v), ι v.1) = _
      have hadj : X.underlyingGraph.Adj (ι (treeParent hT r v)) (ι v.1) :=
        ι.map_rel (treeParent_adj hT r v)
      rcases hadj with hdig | harc | harc'
      · rcases (o.digon_iff).mp hdig with hdir | hdir
        · rw [incidenceSEntry_digon_right X o hdir]
          simp only [X.disjoint_digon_arc hdig, hdir, ↓reduceIte, one_mul]
        · rw [Sym2.eq_swap, incidenceSEntry_digon_left X o hdir]
          simp only [X.disjoint_digon_arc hdig, o.dir_asymm hdir, ↓reduceIte, mul_one]
      · rw [incidenceSEntry_arc_right X o harc]
        have hndir : ¬ o.dir (ι (treeParent hT r v)) (ι v.1) := fun hd ↦
          X.disjoint_digon_arc ((o.digon_iff).mpr (Or.inl hd)) harc
        simp only [harc, hndir, ↓reduceIte, mul_one]
      · rw [Sym2.eq_swap, incidenceSEntry_arc_left X o harc']
        have hndir : ¬ o.dir (ι (treeParent hT r v)) (ι v.1) := fun hd ↦
          X.disjoint_digon_arc_symm ((o.digon_iff).mpr (Or.inl hd)) harc'
        simp only [X.arc_asymm harc', hndir, ↓reduceIte, mul_one]
    simp_rw [Matrix.of_apply, hdiag, Finset.prod_mul_distrib, Finset.prod_ite,
      Finset.prod_const_one, Finset.prod_const, mul_one]
    congr 1
    congr 1
    unfold awayDigonCount
    convert rfl
  · intro u v hnot
    apply incidenceSEntry_of_notMem
    intro hmem
    rw [Sym2.mem_map] at hmem
    obtain ⟨x, hx, hxu⟩ := hmem
    exact hnot (hι hxu ▸ hx)

/-- **Lemma 2.2 (canonical alignment)** (lines 235–237): for a rootless mixed tree `(T, r)`
embedded injectively in `X` via `ι`, the determinant of the special quasi-incidence submatrix
`T(M_R)` with columns aligned to `treeParentEdge` equals `(star omega2) ^ α`. -/
theorem det_incidenceT_rootlessTree [DecidableEq W] [DecidableEq V] (X : MixedGraph V)
    [DecidableRel X.arc]
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι) (r : W) :
    (Matrix.of fun u v : {w : W // w ≠ r} ↦
      incidenceTEntry X (ι u.1) (Sym2.map ι (treeParentEdge hT r v).1)).det =
      (star omega2) ^ awayArcCount X hT ι r := by
  classical
  rw [det_of_supported_on_treeParentEdge hT r]
  · have hdiag : ∀ v : {w : W // w ≠ r},
        incidenceTEntry X (ι v.1) (Sym2.map ι (treeParentEdge hT r v).1) =
          if X.arc (ι (treeParent hT r v)) (ι v.1) then star omega2 else 1 := by
      intro v
      change incidenceTEntry X (ι v.1) s(ι (treeParent hT r v), ι v.1) = _
      have hadj : X.underlyingGraph.Adj (ι (treeParent hT r v)) (ι v.1) :=
        ι.map_rel (treeParent_adj hT r v)
      rcases hadj with hdig | harc | harc'
      · rw [incidenceTEntry_digon_right X hdig]
        simp only [X.disjoint_digon_arc hdig, ↓reduceIte]
      · rw [incidenceTEntry_arc_right X harc]
        simp only [harc, ↓reduceIte]
      · rw [Sym2.eq_swap, incidenceTEntry_arc_left X harc']
        simp only [X.arc_asymm harc', ↓reduceIte]
    simp_rw [Matrix.of_apply, hdiag, Finset.prod_ite, Finset.prod_const_one,
      Finset.prod_const, mul_one]
    rfl
  · intro u v hnot
    apply incidenceTEntry_of_notMem
    intro hmem
    rw [Sym2.mem_map] at hmem
    obtain ⟨x, hx, hxu⟩ := hmem
    exact hnot (hι hxu ▸ hx)

/-- **Lemma 2.1 (arbitrary ordering, general `IsIncidenceS`)**: for any general incidence matrix
`S` satisfying `IsIncidenceS X S` and any row/column index bijections `eV`, `eE` of a rootless
mixed tree `(T, r)` embedded injectively in `X`, `‖det S(M_R)‖ = 1`. -/
theorem norm_det_isIncidenceS_rootlessTree [Fintype V] {α : Type*} [Fintype α] [DecidableEq α]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {S : Matrix V X.underlyingGraph.edgeFinset ℂ} (hS : IsIncidenceS X S)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι) (r : W)
    (eV : α ≃ {w : W // w ≠ r}) (eE : α ≃ T.edgeFinset) :
    ‖(Matrix.of fun i j : α ↦ S (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det‖ = 1 := by
  classical
  let σ : Equiv.Perm α := eV.trans ((treeParentEdgeEquiv hT r).trans eE.symm)
  let M : Matrix {w : W // w ≠ r} {w : W // w ≠ r} ℂ :=
    Matrix.of fun u v ↦ S (ι u.1) (mapEdgeFinset X ι (treeParentEdge hT r v))
  have hsub :
      (Matrix.of fun i j : α ↦ S (ι (eV i).1) (mapEdgeFinset X ι (eE j))).submatrix id σ =
        M.submatrix eV eV := by
    ext i j
    simp [M, σ]
  have hdet_eq :
      ‖(Matrix.of fun i j : α ↦ S (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det‖ = ‖M.det‖ := by
    have h1 := Matrix.det_permute' σ
      (Matrix.of fun i j : α ↦ S (ι (eV i).1) (mapEdgeFinset X ι (eE j)))
    have h2 : ((Matrix.of fun i j : α ↦ S (ι (eV i).1) (mapEdgeFinset X ι (eE j))).submatrix
        id σ).det = M.det := by
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [h2] at h1
    rw [h1]
    have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [norm_mul, hsign, one_mul]
  rw [hdet_eq, det_of_supported_on_treeParentEdge hT r M]
  · rw [norm_prod]
    refine Finset.prod_eq_one fun v _ ↦ hS.norm_eq_one ?_
    change ι v.1 ∈ Sym2.map ι s(treeParent hT r v, v.1)
    exact Sym2.mem_map.mpr ⟨v.1, Sym2.mem_mk_right _ _, rfl⟩
  · intro u v hnot
    refine hS.eq_zero_of_notMem ?_
    intro hmem
    change ι u.1 ∈ Sym2.map ι (treeParentEdge hT r v).1 at hmem
    rw [Sym2.mem_map] at hmem
    obtain ⟨x, hx, hxu⟩ := hmem
    exact hnot (hι hxu ▸ hx)

/-- **Lemma 2.2 (arbitrary ordering, general `IsIncidenceT`)**: for any general quasi-incidence
matrix `Tmat` satisfying `IsIncidenceT X Tmat` and any row/column index bijections `eV`, `eE` of a
rootless mixed tree `(T, r)` embedded injectively in `X`, `‖det T(M_R)‖ = 1`. -/
theorem norm_det_isIncidenceT_rootlessTree [Fintype V] {α : Type*} [Fintype α] [DecidableEq α]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {Tmat : Matrix V X.underlyingGraph.edgeFinset ℂ} (hTmat : IsIncidenceT X Tmat)
    {T : SimpleGraph W} [DecidableRel T.Adj] (hT : T.IsTree)
    (ι : T →g X.underlyingGraph) (hι : Function.Injective ι) (r : W)
    (eV : α ≃ {w : W // w ≠ r}) (eE : α ≃ T.edgeFinset) :
    ‖(Matrix.of fun i j : α ↦ Tmat (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det‖ = 1 := by
  classical
  let σ : Equiv.Perm α := eV.trans ((treeParentEdgeEquiv hT r).trans eE.symm)
  let M : Matrix {w : W // w ≠ r} {w : W // w ≠ r} ℂ :=
    Matrix.of fun u v ↦ Tmat (ι u.1) (mapEdgeFinset X ι (treeParentEdge hT r v))
  have hsub :
      (Matrix.of fun i j : α ↦ Tmat (ι (eV i).1) (mapEdgeFinset X ι (eE j))).submatrix id σ =
        M.submatrix eV eV := by
    ext i j
    simp [M, σ]
  have hdet_eq :
      ‖(Matrix.of fun i j : α ↦ Tmat (ι (eV i).1) (mapEdgeFinset X ι (eE j))).det‖ = ‖M.det‖ := by
    have h1 := Matrix.det_permute' σ
      (Matrix.of fun i j : α ↦ Tmat (ι (eV i).1) (mapEdgeFinset X ι (eE j)))
    have h2 : ((Matrix.of fun i j : α ↦ Tmat (ι (eV i).1) (mapEdgeFinset X ι (eE j))).submatrix
        id σ).det = M.det := by
      rw [hsub, Matrix.det_submatrix_equiv_self]
    rw [h2] at h1
    rw [h1]
    have hsign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [norm_mul, hsign, one_mul]
  rw [hdet_eq, det_of_supported_on_treeParentEdge hT r M]
  · rw [norm_prod]
    refine Finset.prod_eq_one fun v _ ↦ hTmat.norm_eq_one ?_
    change ι v.1 ∈ Sym2.map ι s(treeParent hT r v, v.1)
    exact Sym2.mem_map.mpr ⟨v.1, Sym2.mem_mk_right _ _, rfl⟩
  · intro u v hnot
    refine hTmat.eq_zero_of_notMem ?_
    intro hmem
    change ι u.1 ∈ Sym2.map ι (treeParentEdge hT r v).1 at hmem
    rw [Sym2.mem_map] at hmem
    obtain ⟨x, hx, hxu⟩ := hmem
    exact hnot (hι hxu ▸ hx)

end Lemmas21And22

end Papers.arxiv_2207_07214
