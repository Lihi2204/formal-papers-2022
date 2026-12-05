module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Balaji, Vinayak Gupta, "Moore-Penrose
   inverse of distance Laplacians of trees are Z matrices", arXiv:2207.12402,
   https://arxiv.org/abs/2207.12402. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2207_12402.Preliminaries

import Mathlib.Analysis.Matrix.PosDef

/-!
# Positive Semidefiniteness of Principal Submatrices of R

This module proves that whenever a vertex `α` lies on the geodesic path between `v₁` and `v₂` in a
positively edge-weighted tree `T` and `C` is a connected component of `T \ {α}` avoiding `v₁` and
`v₂`, every connected subgraph `X` of `C` containing the unique neighbor `u` of `α` in `C` defines
a positive semidefinite principal submatrix `reformulationSubmatrix T w v₁ v₂ E`, in Lean with
standard axioms.

## Main declarations

- **Tree component separation and boundary neighbor**: `mem_treePath_of_connectedComponentCompl`,
  `treePath_eq_cons_of_connectedComponentCompl`, `mem_treePath_adj_of_connectedComponentCompl`,
  `existsUnique_adj_mem_connectedComponentCompl`.
- **Symmetry and constant-diagonal auxiliary matrix**: `isSymm_reformulationSubmatrix`,
  `isHermitian_reformulationSubmatrix`, `constDiagReformulation`,
  `isSymm_constDiagReformulation`, `isHermitian_constDiagReformulation`,
  `reformulationSubmatrix_eq_constDiagReformulation_add_diagonal`.
- **Pendant-vertex identities and diagonal dominance**:
  `reformulationSubmatrix_apply_eq_of_pendant`,
  `reformulationSubmatrix_apply_pendant_eq_two_mul_weightedDist`,
  `two_mul_weightedDist_le_reformulationSubmatrix_diag`,
  `exists_posSemidef_constDiagReformulation`.
- **Positive semidefiniteness and determinant nonnegativity of principal submatrices**:
  `posSemidef_reformulationSubmatrix_of_subgraph`,
  `det_reformulationSubmatrix_nonneg_of_subgraph`,
  `posSemidef_reformulationSubmatrix_of_componentCompl`,
  `det_reformulationSubmatrix_nonneg_of_componentCompl`.

## Source correspondence

Corresponds to `arXiv:2207.12402` (`main.tex`, lines 409–646):
- Section 3.2 Lemma : `posSemidef_reformulationSubmatrix_of_subgraph`,
  `det_reformulationSubmatrix_nonneg_of_subgraph`,
  `posSemidef_reformulationSubmatrix_of_componentCompl`,
  `det_reformulationSubmatrix_nonneg_of_componentCompl`.
- Section 3.2 Claim 1: `isSymm_reformulationSubmatrix`, `isHermitian_reformulationSubmatrix`.
- Section 3.2 Claim 2: `reformulationSubmatrix_apply_eq_of_pendant`.
- Section 3.2 Claim 3: `reformulationSubmatrix_apply_pendant_eq_two_mul_weightedDist`.
- Section 3.2 Claim 4: `two_mul_weightedDist_le_reformulationSubmatrix_diag`.
- Section 3.2 Claim 5: `constDiagReformulation`, `exists_posSemidef_constDiagReformulation`.

## Formalization Notes

None.
-/

@[expose] public section

open Function
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_12402

/-! ### 1. Component Separation and Unique Boundary Neighbor in a Tree -/

section ComponentSeparation

private lemma reachable_induce_compl_of_notMem_support {V : Type*} {G : SimpleGraph V}
    {α a b : V} (p : G.Walk a b) (hα : α ∉ p.support) :
    (G.induce {x : V | x ≠ α}).Reachable
      ⟨a, fun h ↦ hα (h ▸ p.start_mem_support)⟩
      ⟨b, fun h ↦ hα (h ▸ p.end_mem_support)⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y _ hadj q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hα
    have hxy : (G.induce {v : V | v ≠ α}).Adj ⟨x, Ne.symm hα.1⟩
        ⟨y, fun h ↦ hα.2 (h ▸ q.start_mem_support)⟩ := hadj
    exact hxy.reachable.trans (ih hα.2)

private lemma isPath_map_of_injective {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G →g H) (hf : Function.Injective f) {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    (p.map f).IsPath :=
  SimpleGraph.Walk.IsPath.mk' (by
    rw [SimpleGraph.Walk.support_map]
    exact hp.support_nodup.map hf)

/-- If `z` belongs to a connected component `C` of `T \ {α}` and `v` does not belong to `C`, then
`α` lies on the geodesic path `treePath hT z.1 v`. -/
theorem mem_treePath_of_connectedComponentCompl {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {α v : V} {C : (T.induce {x : V | x ≠ α}).ConnectedComponent}
    {z : ↥{x : V | x ≠ α}} (hz : (T.induce {x : V | x ≠ α}).connectedComponentMk z = C)
    (hv : ∀ y : ↥{x : V | x ≠ α},
      (T.induce {x : V | x ≠ α}).connectedComponentMk y = C → y.1 ≠ v) :
    α ∈ (treePath hT z.1 v).support := by
  by_contra hnot
  have hreach := reachable_induce_compl_of_notMem_support (treePath hT z.1 v) hnot
  have hcomp : (T.induce {x : V | x ≠ α}).connectedComponentMk
      ⟨v, fun h ↦ hnot (h ▸ (treePath hT z.1 v).end_mem_support)⟩ = C :=
    (SimpleGraph.ConnectedComponent.sound hreach.symm).trans hz
  exact hv _ hcomp rfl

/-- If `u` and `r` belong to the same connected component `C` of `T \ {α}` and `u` is adjacent to
`α` in `T`, then `treePath hT α r.1` starts with the edge from `α` to `u.1` followed by a simple
path avoiding `α`. -/
theorem treePath_eq_cons_of_connectedComponentCompl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {α : V} {C : (T.induce {x : V | x ≠ α}).ConnectedComponent}
    {u r : ↥{x : V | x ≠ α}} (hu : u ∈ C.supp) (hr : r ∈ C.supp) (hu_adj : T.Adj α u.1) :
    ∃ q : T.Walk u.1 r.1, q.IsPath ∧ α ∉ q.support ∧
      treePath hT α r.1 = SimpleGraph.Walk.cons hu_adj q := by
  obtain ⟨q₀, hq₀⟩ := (C.reachable_of_mem_supp hu hr).exists_isPath
  let emb := SimpleGraph.Embedding.induce (G := T) {x : V | x ≠ α}
  let q : T.Walk u.1 r.1 := q₀.map emb.toHom
  have hq_path : q.IsPath := isPath_map_of_injective emb.toHom emb.injective hq₀
  have hα_not_q : α ∉ q.support := by
    intro hmem
    change α ∈ (q₀.map emb.toHom).support at hmem
    rw [SimpleGraph.Walk.support_map] at hmem
    obtain ⟨y, _, hy⟩ := List.mem_map.mp hmem
    exact y.2 hy
  have hcons_path : (SimpleGraph.Walk.cons hu_adj q).IsPath :=
    (SimpleGraph.Walk.cons_isPath_iff hu_adj q).mpr ⟨hq_path, hα_not_q⟩
  exact ⟨q, hq_path, hα_not_q, treePath_eq_of_isPath hT hcons_path⟩

/-- Every geodesic path in `T` from `α` into a connected component `C` of `T \ {α}` passes through
any neighbor `u` of `α` belonging to `C`. -/
theorem mem_treePath_adj_of_connectedComponentCompl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {α : V} {C : (T.induce {x : V | x ≠ α}).ConnectedComponent}
    {u r : ↥{x : V | x ≠ α}} (hu : u ∈ C.supp) (hr : r ∈ C.supp) (hu_adj : T.Adj α u.1) :
    u.1 ∈ (treePath hT α r.1).support := by
  obtain ⟨q, _, _, hpath⟩ := treePath_eq_cons_of_connectedComponentCompl hT hu hr hu_adj
  rw [hpath, SimpleGraph.Walk.support_cons]
  exact List.mem_cons_of_mem _ q.start_mem_support

/-- Every connected component `C` of `T \ {α}` in a tree `T` contains a unique vertex `u` adjacent
to `α`. -/
theorem existsUnique_adj_mem_connectedComponentCompl {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) (α : V) (C : (T.induce {x : V | x ≠ α}).ConnectedComponent) :
    ∃! u : ↥{x : V | x ≠ α},
      (T.induce {x : V | x ≠ α}).connectedComponentMk u = C ∧ T.Adj α u.1 := by
  obtain ⟨⟨v₀, hv₀⟩, hr₀⟩ := C.nonempty_supp
  generalize hp_eq : treePath hT α v₀ = p
  have hp : p.IsPath := hp_eq ▸ isPath_treePath hT α v₀
  cases p with
  | nil => exact (hv₀ rfl).elim
  | @cons _ u₀ _ hadj q =>
    have hq := (SimpleGraph.Walk.cons_isPath_iff hadj q).mp hp
    let u : ↥{x : V | x ≠ α} := ⟨u₀, (T.ne_of_adj hadj).symm⟩
    have hreach := reachable_induce_compl_of_notMem_support q hq.2
    have huC : (T.induce {x : V | x ≠ α}).connectedComponentMk u = C :=
      (SimpleGraph.ConnectedComponent.sound hreach).trans ((C.mem_supp_iff ⟨v₀, hv₀⟩).mp hr₀)
    refine ⟨u, ⟨huC, hadj⟩, ?_⟩
    rintro u' ⟨hu'C, hadj'⟩
    obtain ⟨q', _, _, heq₁⟩ := treePath_eq_cons_of_connectedComponentCompl hT
      ((C.mem_supp_iff u).mpr huC) ((C.mem_supp_iff u').mpr hu'C) hadj
    have heq₂ : treePath hT α u'.1 = SimpleGraph.Walk.cons hadj' .nil :=
      treePath_eq_of_isPath hT hadj'.isPath_toWalk
    have hsupp := congrArg SimpleGraph.Walk.support (heq₁.symm.trans heq₂)
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.cons.injEq] at hsupp
    have hhead : q'.support.head? = some u.1 := by cases q' <;> simp
    rw [hsupp.2] at hhead
    exact Subtype.ext (Option.some.inj hhead)

end ComponentSeparation

/-! ### 2. Induced Subtree on a Subset `E` and Geodesic Convexity -/

section InducedSubtree

private abbrev subIndGraph {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    {v₁ v₂ : V} (E : Finset (RemVertices v₁ v₂)) : SimpleGraph ↥E :=
  T.comap fun x : ↥E ↦ x.1.1

private abbrev subIndHom {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    {v₁ v₂ : V} (E : Finset (RemVertices v₁ v₂)) : subIndGraph T E →g T where
  toFun x := x.1.1
  map_rel' h := h

private lemma subIndHom_injective {V : Type*} [Fintype V] [DecidableEq V] {v₁ v₂ : V}
    (E : Finset (RemVertices v₁ v₂)) :
    Function.Injective (fun x : ↥E ↦ x.1.1) :=
  fun _ _ h ↦ Subtype.ext (Subtype.ext h)

private lemma isTree_subIndGraph {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)} (hT : T.IsTree)
    (hconn : (subIndGraph T E).Connected) :
    (subIndGraph T E).IsTree :=
  ⟨hconn, hT.isAcyclic.comap (subIndHom T E) (subIndHom_injective E)⟩

private lemma treePath_eq_map_subIndGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)} (hT : T.IsTree)
    (hGE : (subIndGraph T E).IsTree) (x y : ↥E) :
    treePath hT x.1.1 y.1.1 = (treePath hGE x y).map (subIndHom T E) :=
  treePath_eq_of_isPath hT
    (isPath_map_of_injective (subIndHom T E) (subIndHom_injective E) (isPath_treePath hGE x y))

private lemma ne_alpha_of_root_mem {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)} (hT : T.IsTree) {u : ↥E}
    (hu_adj : T.Adj α u.1.1) (hu_root : ∀ x : ↥E, u.1.1 ∈ (treePath hT α x.1.1).support)
    (x : ↥E) : x.1.1 ≠ α := by
  intro hx
  have hmem := hu_root x
  rw [hx, treePath_self, SimpleGraph.Walk.support_nil, List.mem_singleton] at hmem
  exact (T.ne_of_adj hu_adj) hmem.symm

private lemma treePath_alpha_eq_cons_subIndGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)} (hT : T.IsTree)
    (hGE : (subIndGraph T E).IsTree) {u : ↥E} (hu_adj : T.Adj α u.1.1)
    (hu_root : ∀ x : ↥E, u.1.1 ∈ (treePath hT α x.1.1).support) (x : ↥E) :
    treePath hT α x.1.1 =
      SimpleGraph.Walk.cons hu_adj ((treePath hGE u x).map (subIndHom T E)) := by
  let q := (treePath hGE u x).map (subIndHom T E)
  have hq_path : q.IsPath :=
    isPath_map_of_injective (subIndHom T E) (subIndHom_injective E) (isPath_treePath hGE u x)
  have hα_not_q : α ∉ q.support := by
    intro hmem
    change α ∈ ((treePath hGE u x).map (subIndHom T E)).support at hmem
    rw [SimpleGraph.Walk.support_map] at hmem
    obtain ⟨z, _, hz⟩ := List.mem_map.mp hmem
    exact ne_alpha_of_root_mem hT hu_adj hu_root z hz
  exact treePath_eq_of_isPath hT
    ((SimpleGraph.Walk.cons_isPath_iff hu_adj q).mpr ⟨hq_path, hα_not_q⟩)

private lemma mem_treePath_alpha_iff_subIndGraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)} (hT : T.IsTree)
    (hGE : (subIndGraph T E).IsTree) {u : ↥E} (hu_adj : T.Adj α u.1.1)
    (hu_root : ∀ x : ↥E, u.1.1 ∈ (treePath hT α x.1.1).support) (x y : ↥E) :
    x.1.1 ∈ (treePath hT α y.1.1).support ↔ x ∈ (treePath hGE u y).support := by
  rw [treePath_alpha_eq_cons_subIndGraph hT hGE hu_adj hu_root y,
    SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.support_map, List.mem_map]
  refine ⟨fun h ↦ ?_, fun hx ↦ Or.inr ⟨x, hx, rfl⟩⟩
  rcases h with hα | ⟨z, hz, hzx⟩
  · exact (ne_alpha_of_root_mem hT hu_adj hu_root x hα).elim
  · exact subIndHom_injective E hzx ▸ hz

private lemma notMem_support_isPath_of_unique_adj {W : Type*} {G : SimpleGraph W}
    {xt δ a b : W} (hunique : ∀ z : W, G.Adj xt z → z = δ)
    (ha : a ≠ xt) (hb : b ≠ xt) {p : G.Walk a b} (hp : p.IsPath) :
    xt ∉ p.support := by
  induction p with
  | nil => simp [ha.symm]
  | @cons x y c hxy q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or]
    refine ⟨ha.symm, ?_⟩
    by_cases hy : y = xt
    · subst hy
      cases q with
      | nil => exact absurd rfl hb
      | @cons _ z _ hyz r =>
        have h1 : x = δ := hunique x hxy.symm
        have h2 : z = δ := hunique z hyz
        have hx_not_q : x ∉ (SimpleGraph.Walk.cons hyz r).support :=
          ((SimpleGraph.Walk.cons_isPath_iff hxy _).mp hp).2
        exfalso; apply hx_not_q
        rw [h1, ← h2, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ r.start_mem_support
    · exact ih hy hb hp.of_cons

private lemma reachable_erase_of_notMem_support {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)} {xt a b : ↥E}
    (q : (subIndGraph T E).Walk a b) (hxt : xt ∉ q.support) :
    (subIndGraph T (E.erase xt.1)).Reachable
      ⟨a.1, Finset.mem_erase.mpr ⟨fun h ↦ hxt (Subtype.ext h ▸ q.start_mem_support), a.2⟩⟩
      ⟨b.1, Finset.mem_erase.mpr ⟨fun h ↦ hxt (Subtype.ext h ▸ q.end_mem_support), b.2⟩⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y _ hxy r ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at hxt
    have hx' : x.1 ∈ E.erase xt.1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ hxt.1 (Subtype.ext h).symm, x.2⟩
    have hy' : y.1 ∈ E.erase xt.1 :=
      Finset.mem_erase.mpr ⟨fun h ↦ hxt.2 (Subtype.ext h ▸ r.start_mem_support), y.2⟩
    have hadj' : (subIndGraph T (E.erase xt.1)).Adj ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ := hxy
    exact hadj'.reachable.trans (ih hxt.2)

private lemma connected_subIndGraph_erase_of_unique_adj {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)}
    (hGE : (subIndGraph T E).IsTree) {xt δ u : ↥E} (hxt_u : xt ≠ u)
    (hunique : ∀ z : ↥E, (subIndGraph T E).Adj xt z → z = δ) :
    (subIndGraph T (E.erase xt.1)).Connected := by
  have hu' : u.1 ∈ E.erase xt.1 :=
    Finset.mem_erase.mpr ⟨fun h ↦ hxt_u (Subtype.ext h.symm), u.2⟩
  refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨u.1, hu'⟩⟩ }
  let aE : ↥E := ⟨a.1, Finset.mem_of_mem_erase a.2⟩
  let bE : ↥E := ⟨b.1, Finset.mem_of_mem_erase b.2⟩
  have ha_ne : aE ≠ xt := fun h ↦ (Finset.ne_of_mem_erase a.2) (congrArg Subtype.val h)
  have hb_ne : bE ≠ xt := fun h ↦ (Finset.ne_of_mem_erase b.2) (congrArg Subtype.val h)
  have hnot := notMem_support_isPath_of_unique_adj hunique ha_ne hb_ne
    (isPath_treePath hGE aE bE)
  exact reachable_erase_of_notMem_support (treePath hGE aE bE) hnot

end InducedSubtree

/-! ### 3. Symmetry, Constant-Diagonal Matrix, and Pendant-Vertex Identities -/

section SymmetryAndPendantIdentities

/-- If `α` separates every vertex in `E` from both `v₁` and `v₂`, then the principal submatrix
`reformulationSubmatrix T w v₁ v₂ E` is symmetric. -/
theorem isSymm_reformulationSubmatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)}
    (hsep₁ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₁).support)
    (hsep₂ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₂).support) :
    (reformulationSubmatrix T w v₁ v₂ E).IsSymm := by
  ext r s
  rw [Matrix.transpose_apply, reformulationSubmatrix_apply, reformulationSubmatrix_apply]
  by_cases hrs : s = r
  · subst hrs; rfl
  · have hrs_val : s.1 ≠ r.1 := fun h ↦ hrs (Subtype.ext h)
    rw [reformulationMatrix_apply_of_ne T w v₁ v₂ hrs_val,
      reformulationMatrix_apply_of_ne T w v₁ v₂ hrs_val.symm]
    have hs1 := weightedDist_eq_add_of_mem_treePath hT hw (hsep₁ s.1 s.2)
    have hr1 := weightedDist_eq_add_of_mem_treePath hT hw (hsep₁ r.1 r.2)
    have hs2 := weightedDist_eq_add_of_mem_treePath hT hw (hsep₂ s.1 s.2)
    have hr2 := weightedDist_eq_add_of_mem_treePath hT hw (hsep₂ r.1 r.2)
    linarith [T.weightedDist_symm hw.symm v₂ r.1.1, T.weightedDist_symm hw.symm v₂ s.1.1,
      T.weightedDist_symm hw.symm s.1.1 r.1.1]

/-- Under geodesic separation through `α`, `reformulationSubmatrix T w v₁ v₂ E` is Hermitian. -/
theorem isHermitian_reformulationSubmatrix {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)}
    (hsep₁ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₁).support)
    (hsep₂ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₂).support) :
    (reformulationSubmatrix T w v₁ v₂ E).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_reformulationSubmatrix hT hw hsep₁ hsep₂

/-- Matrix obtained from `reformulationSubmatrix T w v₁ v₂ E` by replacing all diagonal entries
with a uniform scalar `c`. -/
noncomputable def constDiagReformulation {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂))
    (c : ℝ) : Matrix ↥E ↥E ℝ :=
  Matrix.of fun i j ↦ if i = j then c else reformulationSubmatrix T w v₁ v₂ E i j

theorem constDiagReformulation_def {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂)) (c : ℝ) :
    constDiagReformulation T w v₁ v₂ E c =
      Matrix.of fun i j ↦ if i = j then c else reformulationSubmatrix T w v₁ v₂ E i j := rfl

@[simp, grind =]
theorem constDiagReformulation_apply_self {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂))
    (c : ℝ) (i : ↥E) :
    constDiagReformulation T w v₁ v₂ E c i i = c := by
  simp [constDiagReformulation_def]

@[simp, grind =]
theorem constDiagReformulation_apply_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂))
    (c : ℝ) {i j : ↥E} (hij : i ≠ j) :
    constDiagReformulation T w v₁ v₂ E c i j = reformulationSubmatrix T w v₁ v₂ E i j := by
  simp [constDiagReformulation_def, hij]

/-- Whenever `reformulationSubmatrix T w v₁ v₂ E` is symmetric, replacing its diagonal by `c`
preserves symmetry. -/
theorem isSymm_constDiagReformulation {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)}
    (hSymm : (reformulationSubmatrix T w v₁ v₂ E).IsSymm) (c : ℝ) :
    (constDiagReformulation T w v₁ v₂ E c).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : j = i
  · subst hij; rfl
  · rw [constDiagReformulation_apply_of_ne T w v₁ v₂ E c hij,
      constDiagReformulation_apply_of_ne T w v₁ v₂ E c (Ne.symm hij)]
    exact hSymm.apply i j

/-- Whenever `reformulationSubmatrix T w v₁ v₂ E` is symmetric, `constDiagReformulation` is
Hermitian. -/
theorem isHermitian_constDiagReformulation {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)}
    (hSymm : (reformulationSubmatrix T w v₁ v₂ E).IsSymm) (c : ℝ) :
    (constDiagReformulation T w v₁ v₂ E c).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_constDiagReformulation hSymm c

/-- Decomposition of `reformulationSubmatrix T w v₁ v₂ E` into `constDiagReformulation` plus a
diagonal remainder matrix. -/
theorem reformulationSubmatrix_eq_constDiagReformulation_add_diagonal {V : Type*} [Fintype V]
    [DecidableEq V] (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V)
    (E : Finset (RemVertices v₁ v₂)) (c : ℝ) :
    reformulationSubmatrix T w v₁ v₂ E =
      constDiagReformulation T w v₁ v₂ E c +
        Matrix.diagonal fun r : ↥E ↦ reformulationSubmatrix T w v₁ v₂ E r r - c := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- Column-equality identity for off-diagonal entries of `reformulationSubmatrix` at a pendant
vertex `xt` whose geodesic paths to `α` and to `i` both pass through `δ`. -/
theorem reformulationSubmatrix_apply_eq_of_pendant {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)} {i δ xt : ↥E}
    (hsep₂_δ : α ∈ (treePath hT δ.1.1 v₂).support)
    (hsep₂_xt : α ∈ (treePath hT xt.1.1 v₂).support)
    (hδ_α : δ.1.1 ∈ (treePath hT α xt.1.1).support)
    (hδ_i : δ.1.1 ∈ (treePath hT i.1.1 xt.1.1).support)
    (hiδ : i ≠ δ) (hixt : i ≠ xt) :
    reformulationSubmatrix T w v₁ v₂ E i δ = reformulationSubmatrix T w v₁ v₂ E i xt := by
  rw [reformulationSubmatrix_apply, reformulationSubmatrix_apply,
    reformulationMatrix_apply_of_ne T w v₁ v₂ (fun h ↦ hiδ (Subtype.ext h)),
    reformulationMatrix_apply_of_ne T w v₁ v₂ (fun h ↦ hixt (Subtype.ext h))]
  have hd2δ := weightedDist_eq_add_of_mem_treePath hT hw hsep₂_δ
  have hd2xt := weightedDist_eq_add_of_mem_treePath hT hw hsep₂_xt
  have hdαxt := weightedDist_eq_add_of_mem_treePath hT hw hδ_α
  have hdixt := weightedDist_eq_add_of_mem_treePath hT hw hδ_i
  linarith [T.weightedDist_symm hw.symm v₂ δ.1.1, T.weightedDist_symm hw.symm v₂ xt.1.1,
    T.weightedDist_symm hw.symm α xt.1.1, T.weightedDist_symm hw.symm α δ.1.1]

/-- Off-diagonal entry of `reformulationSubmatrix` between `δ` and a pendant vertex `xt` whose
geodesic path to `α` passes through `δ`: `R_{δ, xt} = 2 d(δ, α)`. -/
theorem reformulationSubmatrix_apply_pendant_eq_two_mul_weightedDist {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {E : Finset (RemVertices v₁ v₂)} {δ xt : ↥E}
    (hsep₁_δ : α ∈ (treePath hT δ.1.1 v₁).support)
    (hsep₂_xt : α ∈ (treePath hT xt.1.1 v₂).support)
    (hδ_α : δ.1.1 ∈ (treePath hT α xt.1.1).support) (hne : δ ≠ xt) :
    reformulationSubmatrix T w v₁ v₂ E δ xt = 2 * T.weightedDist w δ.1.1 α := by
  rw [reformulationSubmatrix_apply,
    reformulationMatrix_apply_of_ne T w v₁ v₂ (fun h ↦ hne (Subtype.ext h))]
  have hd12 := weightedDist_eq_add_of_mem_treePath hT hw hα
  have hdδ1 := weightedDist_eq_add_of_mem_treePath hT hw hsep₁_δ
  have hdxt2 := weightedDist_eq_add_of_mem_treePath hT hw hsep₂_xt
  have hdαxt := weightedDist_eq_add_of_mem_treePath hT hw hδ_α
  linarith [T.weightedDist_symm hw.symm v₂ v₁, T.weightedDist_symm hw.symm v₂ xt.1.1,
    T.weightedDist_symm hw.symm α v₁, T.weightedDist_symm hw.symm α xt.1.1,
    T.weightedDist_symm hw.symm α δ.1.1]

/-- Every diagonal entry of `reformulationSubmatrix T w v₁ v₂ E` is at least `2 d(δ, α)` whenever
`δ` lies on `treePath hT α xt.1.1` for a distinct vertex `xt ∈ E`. -/
theorem two_mul_weightedDist_le_reformulationSubmatrix_diag {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {E : Finset (RemVertices v₁ v₂)} {δ xt : ↥E}
    (hδ_α : δ.1.1 ∈ (treePath hT α xt.1.1).support) (hne : δ ≠ xt) {r : ↥E}
    (hsep₁_r : α ∈ (treePath hT r.1.1 v₁).support)
    (hsep₂_r : α ∈ (treePath hT r.1.1 v₂).support) :
    2 * T.weightedDist w δ.1.1 α ≤ reformulationSubmatrix T w v₁ v₂ E r r := by
  rw [reformulationSubmatrix_apply, reformulationMatrix_apply_self]
  have hd12 := weightedDist_eq_add_of_mem_treePath hT hw hα
  have hdr1 := weightedDist_eq_add_of_mem_treePath hT hw hsep₁_r
  have hdr2 := weightedDist_eq_add_of_mem_treePath hT hw hsep₂_r
  have hdαxt := weightedDist_eq_add_of_mem_treePath hT hw hδ_α
  have hne_val : δ.1.1 ≠ xt.1.1 := fun h ↦ hne (subIndHom_injective E h)
  have hpair_le : T.weightedDist w r.1.1 δ.1.1 + T.weightedDist w r.1.1 xt.1.1 ≤
      ∑ k : V, T.weightedDist w r.1.1 k := by
    have hsub : ({δ.1.1, xt.1.1} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun k _ _ ↦ T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) r.1.1 k)
    rwa [Finset.sum_pair hne_val] at hsum
  have htri₁ := weightedDist_triangle hT hw δ.1.1 r.1.1 α
  have htri₂ := weightedDist_triangle hT hw xt.1.1 r.1.1 α
  have hpos_δxt : 0 ≤ T.weightedDist w δ.1.1 xt.1.1 :=
    T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) δ.1.1 xt.1.1
  linarith [T.weightedDist_symm hw.symm v₂ v₁, T.weightedDist_symm hw.symm v₂ r.1.1,
    T.weightedDist_symm hw.symm α v₁, T.weightedDist_symm hw.symm α δ.1.1,
    T.weightedDist_symm hw.symm α xt.1.1, T.weightedDist_symm hw.symm δ.1.1 r.1.1,
    T.weightedDist_symm hw.symm xt.1.1 r.1.1]

end SymmetryAndPendantIdentities

/-! ### 4. Farthest Branch/Root Extraction and Constant-Diagonal Induction -/

section ConstantDiagonalInduction

private noncomputable def omegaFinset {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) {v₁ v₂ : V} (E : Finset (RemVertices v₁ v₂)) (u : ↥E) : Finset ↥E := by
  classical
  exact Finset.univ.filter fun x : ↥E ↦
    x = u ∨ ∃ y₁ y₂ : ↥E, y₁ ≠ y₂ ∧ T.Adj x.1.1 y₁.1.1 ∧ T.Adj x.1.1 y₂.1.1

private lemma mem_omegaFinset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)} {u x : ↥E} :
    x ∈ omegaFinset T E u ↔
      x = u ∨ ∃ y₁ y₂ : ↥E, y₁ ≠ y₂ ∧ T.Adj x.1.1 y₁.1.1 ∧ T.Adj x.1.1 y₂.1.1 := by
  classical
  simp [omegaFinset]

private lemma root_mem_omegaFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ : V} {E : Finset (RemVertices v₁ v₂)} (u : ↥E) :
    u ∈ omegaFinset T E u :=
  mem_omegaFinset_iff.mpr (Or.inl rfl)

private lemma exists_farther_neighbor_of_mem_omegaFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)} (hcard : 2 ≤ E.card)
    (hGE : (subIndGraph T E).IsTree) {u : ↥E} (hu_adj : T.Adj α u.1.1)
    (hu_root : ∀ z : ↥E, u.1.1 ∈ (treePath hT α z.1.1).support) {x : ↥E}
    (hx : x ∈ omegaFinset T E u) :
    ∃ y : ↥E, (subIndGraph T E).Adj x y ∧ x.1.1 ∈ (treePath hT α y.1.1).support ∧
      T.weightedDist w x.1.1 α < T.weightedDist w y.1.1 α := by
  suffices hstep : ∃ y : ↥E, (subIndGraph T E).Adj x y ∧
      x.1.1 ∈ (treePath hT α y.1.1).support by
    obtain ⟨y, hadj, hx_on_y⟩ := hstep
    have hxy_ne : x.1.1 ≠ y.1.1 := T.ne_of_adj hadj
    have hsplit := weightedDist_eq_add_of_mem_treePath hT hw
      ((mem_support_treePath_comm hT α y.1.1 x.1.1).mp hx_on_y)
    have hpos : 0 < T.weightedDist w y.1.1 x.1.1 := weightedDist_pos_of_ne hT hw hxy_ne.symm
    exact ⟨y, hadj, hx_on_y, by linarith⟩
  by_cases hxu : x = u
  · subst hxu
    have hnt : Nontrivial ↥E := by
      rw [← Fintype.one_lt_card_iff_nontrivial, Fintype.card_coe]; omega
    obtain ⟨y, hadj⟩ := hGE.connected.preconnected.exists_adj_of_nontrivial x
    exact ⟨y, hadj, hu_root y⟩
  · rcases (mem_omegaFinset_iff.mp hx).resolve_left hxu with ⟨y₁, y₂, hy₁₂, hadj₁, hadj₂⟩
    generalize hp_eq : treePath hGE x u = p
    have hp : p.IsPath := hp_eq ▸ isPath_treePath hGE x u
    cases p with
    | nil => exact absurd rfl hxu
    | @cons _ p₀ _ hadj₀ q =>
      obtain ⟨y, hy_ne_p₀, hadj_xy⟩ : ∃ y : ↥E, y ≠ p₀ ∧ (subIndGraph T E).Adj x y := by
        by_cases hy₁ : y₁ = p₀
        · exact ⟨y₂, fun h ↦ hy₁₂ (hy₁.trans h.symm), hadj₂⟩
        · exact ⟨y₁, hy₁, hadj₁⟩
      have hx_not_q : x ∉ q.support := ((SimpleGraph.Walk.cons_isPath_iff hadj₀ q).mp hp).2
      have hq_path : q.IsPath := hp.of_cons
      have hy_not_p : y ∉ (SimpleGraph.Walk.cons hadj₀ q).support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        rintro (rfl | hyq)
        · exact (subIndGraph T E).loopless.irrefl y hadj_xy
        · let r := q.takeUntil y hyq
          have hr_path : (SimpleGraph.Walk.cons hadj₀ r).IsPath :=
            (SimpleGraph.Walk.cons_isPath_iff hadj₀ r).mpr ⟨hq_path.takeUntil hyq,
              fun hxr ↦ hx_not_q ((q.isSubwalk_takeUntil hyq).support_subset hxr)⟩
          have heq_walk : SimpleGraph.Walk.cons hadj₀ r = SimpleGraph.Walk.cons hadj_xy .nil :=
            (treePath_eq_of_isPath hGE hr_path).symm.trans
              (treePath_eq_of_isPath hGE hadj_xy.isPath_toWalk)
          have hsupp := congrArg SimpleGraph.Walk.support heq_walk
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.cons.injEq] at hsupp
          have hhead : r.support.head? = some p₀ := by cases r <;> simp
          rw [hsupp.2] at hhead
          exact hy_ne_p₀ (Option.some.inj hhead)
      have hyu_path : (SimpleGraph.Walk.cons hadj_xy.symm (SimpleGraph.Walk.cons hadj₀ q)).IsPath :=
        (SimpleGraph.Walk.cons_isPath_iff hadj_xy.symm _).mpr ⟨hp, hy_not_p⟩
      have hyu_eq : treePath hGE y u =
          SimpleGraph.Walk.cons hadj_xy.symm (SimpleGraph.Walk.cons hadj₀ q) :=
        treePath_eq_of_isPath hGE hyu_path
      have hx_on_yu : x ∈ (treePath hGE u y).support := by
        rw [mem_support_treePath_comm hGE u y x, hyu_eq, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      exact ⟨y, hadj_xy,
        (mem_treePath_alpha_iff_subIndGraph hT hGE hu_adj hu_root x y).mpr hx_on_yu⟩

private lemma exists_pendant_of_max_omegaFinset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)} (hcard : 2 ≤ E.card)
    (hGE : (subIndGraph T E).IsTree) {u δ : ↥E} (hu_adj : T.Adj α u.1.1)
    (hu_root : ∀ z : ↥E, u.1.1 ∈ (treePath hT α z.1.1).support)
    (hδ_mem : δ ∈ omegaFinset T E u)
    (hδ_max : ∀ x ∈ omegaFinset T E u, T.weightedDist w x.1.1 α ≤ T.weightedDist w δ.1.1 α) :
    ∃ xt : ↥E, (subIndGraph T E).Adj δ xt ∧ δ.1.1 ∈ (treePath hT α xt.1.1).support ∧
      xt ≠ u ∧ (∀ z : ↥E, (subIndGraph T E).Adj xt z → z = δ) ∧
      (∀ i : ↥E, i ≠ xt → δ.1.1 ∈ (treePath hT i.1.1 xt.1.1).support) := by
  obtain ⟨xt, hadj, hδ_α, hd_lt⟩ :=
    exists_farther_neighbor_of_mem_omegaFinset hT hw hcard hGE hu_adj hu_root hδ_mem
  have hxt_not_omega : xt ∉ omegaFinset T E u := fun hmem ↦ (not_le_of_gt hd_lt) (hδ_max xt hmem)
  rw [mem_omegaFinset_iff, not_or] at hxt_not_omega
  have hunique : ∀ z : ↥E, (subIndGraph T E).Adj xt z → z = δ := fun z hadj_z ↦ by
    by_contra hne
    exact hxt_not_omega.2 ⟨z, δ, hne, hadj_z, hadj.symm⟩
  refine ⟨xt, hadj, hδ_α, hxt_not_omega.1, hunique, fun i hne ↦ ?_⟩
  generalize hp_eq : treePath hGE xt i = p
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ z _ hadj_z q =>
    have hz : z = δ := hunique z hadj_z
    subst hz
    have hδ_in_GE : z ∈ (treePath hGE i xt).support := by
      rw [mem_support_treePath_comm hGE i xt z, hp_eq, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ q.start_mem_support
    rw [treePath_eq_map_subIndGraph hT hGE i xt, SimpleGraph.Walk.support_map]
    exact List.mem_map_of_mem hδ_in_GE

private lemma posSemidef_constDiagReformulation_of_subsingleton {V : Type*} [Fintype V]
    [DecidableEq V] (T : SimpleGraph V) (w : V → V → ℝ) (v₁ v₂ : V)
    (E : Finset (RemVertices v₁ v₂)) [Subsingleton ↥E] {c : ℝ} (hc : 0 ≤ c) :
    (constDiagReformulation T w v₁ v₂ E c).PosSemidef := by
  have heq : constDiagReformulation T w v₁ v₂ E c = Matrix.diagonal fun _ : ↥E ↦ c := by
    ext i j; rw [Subsingleton.elim i j]; simp
  rw [heq]
  exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ hc

private lemma posSemidef_reformulationSubmatrix_of_subsingleton {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) (v₁ v₂ : V) (E : Finset (RemVertices v₁ v₂)) [Subsingleton ↥E] :
    (reformulationSubmatrix T w v₁ v₂ E).PosSemidef := by
  have heq : reformulationSubmatrix T w v₁ v₂ E =
      Matrix.diagonal fun i : ↥E ↦ reformulationMatrix T w v₁ v₂ i.1 i.1 := by
    ext i j; rw [Subsingleton.elim i j]; simp
  rw [heq]
  exact Matrix.posSemidef_diagonal_iff.mpr
    fun i ↦ (reformulationMatrix_diag_pos hT hw v₁ v₂ i.1).le

private lemma posSemidef_constDiagReformulation_max_omega {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support) :
    ∀ (n : ℕ) (E : Finset (RemVertices v₁ v₂)), E.card = n → 2 ≤ E.card →
      (∀ x ∈ E, α ∈ (treePath hT x.1 v₁).support) →
      (∀ x ∈ E, α ∈ (treePath hT x.1 v₂).support) →
      (subIndGraph T E).Connected →
      ∀ (u δ : ↥E), T.Adj α u.1.1 →
        (∀ x : ↥E, u.1.1 ∈ (treePath hT α x.1.1).support) →
        δ ∈ omegaFinset T E u →
        (∀ x ∈ omegaFinset T E u, T.weightedDist w x.1.1 α ≤ T.weightedDist w δ.1.1 α) →
        (constDiagReformulation T w v₁ v₂ E (2 * T.weightedDist w δ.1.1 α)).PosSemidef := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E hcard_eq hcard hsep₁ hsep₂ hconn u δ hu_adj hu_root hδ_mem hδ_max
    have hGE : (subIndGraph T E).IsTree := isTree_subIndGraph hT hconn
    obtain ⟨xt, hadj_δxt, hδ_α, hxt_u, hunique, hδ_i⟩ :=
      exists_pendant_of_max_omegaFinset hT hw hcard hGE hu_adj hu_root hδ_mem hδ_max
    have hδ_ne_xt : δ ≠ xt := (subIndGraph T E).ne_of_adj hadj_δxt
    set c : ℝ := 2 * T.weightedDist w δ.1.1 α
    let P := constDiagReformulation T w v₁ v₂ E c
    have hR_symm : (reformulationSubmatrix T w v₁ v₂ E).IsSymm :=
      isSymm_reformulationSubmatrix hT hw hsep₁ hsep₂
    have hP_symm : P.IsSymm := isSymm_constDiagReformulation hR_symm c
    have hcol_eq : ∀ i : ↥E, P i δ = P i xt := fun i ↦ by
      by_cases hiδ : i = δ
      · rw [hiδ]; dsimp only [P]
        rw [constDiagReformulation_apply_self,
          constDiagReformulation_apply_of_ne T w v₁ v₂ E c hδ_ne_xt,
          reformulationSubmatrix_apply_pendant_eq_two_mul_weightedDist hT hw hα
            (hsep₁ δ.1 δ.2) (hsep₂ xt.1 xt.2) hδ_α hδ_ne_xt]
      · by_cases hixt : i = xt
        · rw [hixt]
          refine (hP_symm.apply δ xt).trans ?_
          dsimp only [P]
          rw [constDiagReformulation_apply_of_ne T w v₁ v₂ E c hδ_ne_xt,
            constDiagReformulation_apply_self]
          exact reformulationSubmatrix_apply_pendant_eq_two_mul_weightedDist hT hw hα
            (hsep₁ δ.1 δ.2) (hsep₂ xt.1 xt.2) hδ_α hδ_ne_xt
        · dsimp only [P]
          rw [constDiagReformulation_apply_of_ne T w v₁ v₂ E c hiδ,
            constDiagReformulation_apply_of_ne T w v₁ v₂ E c hixt]
          exact reformulationSubmatrix_apply_eq_of_pendant hT hw (hsep₂ δ.1 δ.2) (hsep₂ xt.1 xt.2)
            hδ_α (hδ_i i hixt) hiδ hixt
    let E' : Finset (RemVertices v₁ v₂) := E.erase xt.1
    let incl : ↥E' → ↥E := fun x ↦ ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hincl_inj : Function.Injective incl :=
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥E → RemVertices v₁ v₂) h)
    have hδ_mem_E' : δ.1 ∈ E' :=
      Finset.mem_erase.mpr ⟨fun h ↦ hδ_ne_xt (Subtype.ext h), δ.2⟩
    let δ' : ↥E' := ⟨δ.1, hδ_mem_E'⟩
    let π : ↥E → ↥E' := fun i ↦
      if hi : i = xt then δ'
      else ⟨i.1, Finset.mem_erase.mpr ⟨fun h ↦ hi (Subtype.ext h), i.2⟩⟩
    let Psub := constDiagReformulation T w v₁ v₂ E' c
    have hPsub_incl : P.submatrix incl incl = Psub := by
      ext a b
      simp only [Matrix.submatrix_apply, P, Psub]
      by_cases hab : a = b
      · subst hab; simp
      · rw [constDiagReformulation_apply_of_ne T w v₁ v₂ E c (hincl_inj.ne hab),
          constDiagReformulation_apply_of_ne T w v₁ v₂ E' c hab]; rfl
    have hP_eq_pullback : Psub.submatrix π π = P := by
      rw [← hPsub_incl]
      ext i j
      simp only [Matrix.submatrix_apply]
      have hincl_π : ∀ z : ↥E, incl (π z) = if z = xt then δ else z := fun z ↦ by
        by_cases hz : z = xt <;> simp [π, hz, incl, δ']
      rw [hincl_π i, hincl_π j]
      have hrow_eq : ∀ b : ↥E, P δ b = P xt b := fun b ↦
        (hP_symm.apply δ b).symm.trans ((hcol_eq b).trans (hP_symm.apply xt b))
      by_cases hi : i = xt <;> by_cases hj : j = xt
      · simp only [hi, hj, ↓reduceIte]; exact (hrow_eq δ).trans (hcol_eq xt)
      · simp only [hi, hj, ↓reduceIte]; exact hrow_eq j
      · simp only [hi, hj, ↓reduceIte]; exact hcol_eq i
      · simp only [hi, hj, ↓reduceIte]
    suffices hPsub_psd : Psub.PosSemidef by
      change P.PosSemidef
      rw [← hP_eq_pullback]
      exact hPsub_psd.submatrix π
    by_cases hcard' : E'.card ≤ 1
    · have : Subsingleton ↥E' := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hcard')
      have hc_nonneg : 0 ≤ c :=
        mul_nonneg zero_le_two (T.weightedDist_nonneg (fun _ _ h ↦ hw.nonneg h) δ.1.1 α)
      exact posSemidef_constDiagReformulation_of_subsingleton T w v₁ v₂ E' hc_nonneg
    · push Not at hcard'
      have hlt : E'.card < n := by
        rw [← hcard_eq]; exact Finset.card_erase_lt_of_mem xt.2
      have hconn' : (subIndGraph T E').Connected :=
        connected_subIndGraph_erase_of_unique_adj hGE hxt_u hunique
      let u' : ↥E' :=
        ⟨u.1, Finset.mem_erase.mpr ⟨fun h ↦ hxt_u (Subtype.ext h.symm), u.2⟩⟩
      obtain ⟨μ, hμ_mem, hμ_max⟩ := Finset.exists_max_image (omegaFinset T E' u')
        (fun x : ↥E' ↦ T.weightedDist w x.1.1 α) ⟨u', root_mem_omegaFinset u'⟩
      have hP₁_psd :
          (constDiagReformulation T w v₁ v₂ E' (2 * T.weightedDist w μ.1.1 α)).PosSemidef :=
        ih E'.card hlt E' rfl (by omega)
          (fun x hx ↦ hsep₁ x (Finset.mem_of_mem_erase hx))
          (fun x hx ↦ hsep₂ x (Finset.mem_of_mem_erase hx))
          hconn' u' μ hu_adj (fun x ↦ hu_root (incl x)) hμ_mem hμ_max
      have hincl_μ_omega : incl μ ∈ omegaFinset T E u := by
        rw [mem_omegaFinset_iff] at hμ_mem ⊢
        rcases hμ_mem with rfl | ⟨y₁, y₂, hy₁₂, hadj₁, hadj₂⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨incl y₁, incl y₂, hincl_inj.ne hy₁₂, hadj₁, hadj₂⟩
      have hd_μ_le_δ : T.weightedDist w μ.1.1 α ≤ T.weightedDist w δ.1.1 α :=
        hδ_max (incl μ) hincl_μ_omega
      have hPsub_split : Psub =
          constDiagReformulation T w v₁ v₂ E' (2 * T.weightedDist w μ.1.1 α) +
            Matrix.diagonal fun _ : ↥E' ↦ c - 2 * T.weightedDist w μ.1.1 α := by
        ext a b
        by_cases hab : a = b
        · subst hab; simp [Psub]
        · simp [Psub, hab]
      have hdiag_psd :
          (Matrix.diagonal fun _ : ↥E' ↦ c - 2 * T.weightedDist w μ.1.1 α).PosSemidef :=
        Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by dsimp only [c]; linarith
      rw [hPsub_split]
      exact hP₁_psd.add hdiag_psd

/-- For any subset `E` of cardinality at least `2` inducing a connected subtree rooted at a
neighbor `u` of `α` with `α` on `treePath hT v₁ v₂` separating `E` from `v₁` and `v₂`, there exists
`δ ∈ E` such that `constDiagReformulation T w v₁ v₂ E (2 * d(δ, α))` is positive semidefinite and
dominates the diagonal of `reformulationSubmatrix T w v₁ v₂ E` from below. -/
theorem exists_posSemidef_constDiagReformulation {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {E : Finset (RemVertices v₁ v₂)} (hcard : 2 ≤ E.card)
    (hsep₁ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₁).support)
    (hsep₂ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₂).support)
    {u : RemVertices v₁ v₂} (hu_mem : u ∈ E) (hu_adj : T.Adj α u.1)
    (hu_root : ∀ x ∈ E, u.1 ∈ (treePath hT α x.1).support)
    (hconn : (T.comap fun x : ↥E ↦ x.1.1).Connected) :
    ∃ δ : ↥E,
      (constDiagReformulation T w v₁ v₂ E (2 * T.weightedDist w δ.1.1 α)).PosSemidef ∧
        ∀ r : ↥E, 2 * T.weightedDist w δ.1.1 α ≤ reformulationSubmatrix T w v₁ v₂ E r r := by
  let uE : ↥E := ⟨u, hu_mem⟩
  obtain ⟨δ, hδ_mem, hδ_max⟩ := Finset.exists_max_image (omegaFinset T E uE)
    (fun x : ↥E ↦ T.weightedDist w x.1.1 α) ⟨uE, root_mem_omegaFinset uE⟩
  have hGE : (subIndGraph T E).IsTree := isTree_subIndGraph hT hconn
  obtain ⟨xt, hadj_δxt, hδ_α, _, _, _⟩ :=
    exists_pendant_of_max_omegaFinset hT hw hcard hGE hu_adj (fun x ↦ hu_root x.1 x.2)
      hδ_mem hδ_max
  have hP_psd := posSemidef_constDiagReformulation_max_omega hT hw hα E.card E rfl hcard
    hsep₁ hsep₂ hconn uE δ hu_adj (fun x ↦ hu_root x.1 x.2) hδ_mem hδ_max
  refine ⟨δ, hP_psd, fun r ↦ ?_⟩
  exact two_mul_weightedDist_le_reformulationSubmatrix_diag hT hw hα hδ_α
    ((subIndGraph T E).ne_of_adj hadj_δxt) (hsep₁ r.1 r.2) (hsep₂ r.1 r.2)

private lemma posSemidef_reformulationSubmatrix_of_invariants {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {E : Finset (RemVertices v₁ v₂)}
    (hsep₁ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₁).support)
    (hsep₂ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₂).support)
    {u : RemVertices v₁ v₂} (hu_mem : u ∈ E) (hu_adj : T.Adj α u.1)
    (hu_root : ∀ x ∈ E, u.1 ∈ (treePath hT α x.1).support)
    (hconn : (subIndGraph T E).Connected) :
    (reformulationSubmatrix T w v₁ v₂ E).PosSemidef := by
  by_cases hcard : E.card ≤ 1
  · have : Subsingleton ↥E := Fintype.card_le_one_iff_subsingleton.mp (by simpa using hcard)
    exact posSemidef_reformulationSubmatrix_of_subsingleton hT hw v₁ v₂ E
  · push Not at hcard
    obtain ⟨δ, hP_psd, hdiag_le⟩ := exists_posSemidef_constDiagReformulation hT hw hα hcard
      hsep₁ hsep₂ hu_mem hu_adj hu_root hconn
    rw [reformulationSubmatrix_eq_constDiagReformulation_add_diagonal T w v₁ v₂ E
      (2 * T.weightedDist w δ.1.1 α)]
    have hΛ_psd : (Matrix.diagonal fun r : ↥E ↦
        reformulationSubmatrix T w v₁ v₂ E r r - 2 * T.weightedDist w δ.1.1 α).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun r ↦ sub_nonneg.mpr (hdiag_le r)
    exact hP_psd.add hΛ_psd

end ConstantDiagonalInduction

/-! ### 5. Positive Semidefiniteness of Principal Submatrices of `R` -/

section MainSubmatrixTheorems

private lemma remVertices_mem_compl {V : Type*} [Fintype V] [DecidableEq V] {v₁ v₂ x : V}
    (hx₁ : x ≠ v₁) (hx₂ : x ≠ v₂) : x ∈ ({v₁, v₂} : Finset V)ᶜ := by
  simp [hx₁, hx₂]

private lemma walk_subIndGraph_of_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {v₁ v₂ : V} {X : T.Subgraph} {E : Finset (RemVertices v₁ v₂)}
    (hX_rem : ∀ v ∈ X.verts, v ≠ v₁ ∧ v ≠ v₂)
    (hE : ∀ z : RemVertices v₁ v₂, z ∈ E ↔ z.1 ∈ X.verts)
    {a b : X.verts} (p : X.coe.Walk a b) :
    (subIndGraph T E).Reachable
      ⟨⟨a.1, remVertices_mem_compl (hX_rem a.1 a.2).1 (hX_rem a.1 a.2).2⟩,
        (hE _).mpr a.2⟩
      ⟨⟨b.1, remVertices_mem_compl (hX_rem b.1 b.2).1 (hX_rem b.1 b.2).2⟩,
        (hE _).mpr b.2⟩ := by
  induction p with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons x y _ hxy q ih =>
    have hxE : (⟨x.1, remVertices_mem_compl (hX_rem x.1 x.2).1 (hX_rem x.1 x.2).2⟩ :
        RemVertices v₁ v₂) ∈ E := (hE _).mpr x.2
    have hyE : (⟨y.1, remVertices_mem_compl (hX_rem y.1 y.2).1 (hX_rem y.1 y.2).2⟩ :
        RemVertices v₁ v₂) ∈ E := (hE _).mpr y.2
    have hadj : (subIndGraph T E).Adj ⟨_, hxE⟩ ⟨_, hyE⟩ := X.adj_sub hxy
    exact hadj.reachable.trans ih

/-- If `α` lies on the geodesic path between `v₁` and `v₂` in a positively edge-weighted tree `T`,
`C` is a connected component of `T \ {α}` avoiding `v₁` and `v₂`, `u` is the neighbor of `α` in
`C`, and `X` is a connected subgraph of `T` contained in `C` and containing `u`, then the principal
submatrix `reformulationSubmatrix T w v₁ v₂ E` on `E = V(X)` is positive semidefinite. -/
theorem posSemidef_reformulationSubmatrix_of_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {C : (T.induce {x : V | x ≠ α}).ConnectedComponent}
    (hC : ∀ z : ↥{x : V | x ≠ α},
      (T.induce {x : V | x ≠ α}).connectedComponentMk z = C → z.1 ≠ v₁ ∧ z.1 ≠ v₂)
    {u : ↥{x : V | x ≠ α}} (hu_adj : T.Adj α u.1)
    {X : T.Subgraph} (hX_conn : X.Connected) (hX_sub : X.verts ⊆ Subtype.val '' C.supp)
    (hu_mem : u.1 ∈ X.verts)
    {E : Finset (RemVertices v₁ v₂)} (hE : ∀ z : RemVertices v₁ v₂, z ∈ E ↔ z.1 ∈ X.verts) :
    (reformulationSubmatrix T w v₁ v₂ E).PosSemidef := by
  have hmem_C : ∀ v ∈ X.verts, ∃ z : ↥{x : V | x ≠ α}, z ∈ C.supp ∧ z.1 = v :=
    fun v hv ↦ hX_sub hv
  have hu_in_C : u ∈ C.supp := by
    obtain ⟨z, hzC, hzu⟩ := hmem_C u.1 hu_mem
    exact Subtype.ext hzu ▸ hzC
  have hX_rem : ∀ v ∈ X.verts, v ≠ v₁ ∧ v ≠ v₂ := fun v hv ↦ by
    obtain ⟨z, hzC, rfl⟩ := hmem_C v hv
    exact hC z ((C.mem_supp_iff z).mp hzC)
  let u_rem : RemVertices v₁ v₂ :=
    ⟨u.1, remVertices_mem_compl (hX_rem u.1 hu_mem).1 (hX_rem u.1 hu_mem).2⟩
  have huE : u_rem ∈ E := (hE u_rem).mpr hu_mem
  have hsep₁ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₁).support := fun x hx ↦ by
    obtain ⟨z, hzC, hzx⟩ := hmem_C x.1 ((hE x).mp hx)
    rw [← hzx]
    exact mem_treePath_of_connectedComponentCompl hT
      ((C.mem_supp_iff z).mp hzC) fun y hy ↦ (hC y hy).1
  have hsep₂ : ∀ x ∈ E, α ∈ (treePath hT x.1 v₂).support := fun x hx ↦ by
    obtain ⟨z, hzC, hzx⟩ := hmem_C x.1 ((hE x).mp hx)
    rw [← hzx]
    exact mem_treePath_of_connectedComponentCompl hT
      ((C.mem_supp_iff z).mp hzC) fun y hy ↦ (hC y hy).2
  have hu_root : ∀ x ∈ E, u_rem.1 ∈ (treePath hT α x.1).support := fun x hx ↦ by
    obtain ⟨z, hzC, hzx⟩ := hmem_C x.1 ((hE x).mp hx)
    rw [← hzx]
    exact mem_treePath_adj_of_connectedComponentCompl hT hu_in_C hzC hu_adj
  have hconn : (subIndGraph T E).Connected :=
    { preconnected := fun a b ↦ by
        obtain ⟨p⟩ := hX_conn.coe ⟨a.1.1, (hE a.1).mp a.2⟩ ⟨b.1.1, (hE b.1).mp b.2⟩
        exact walk_subIndGraph_of_subgraph hX_rem hE p
      nonempty := ⟨⟨u_rem, huE⟩⟩ }
  exact posSemidef_reformulationSubmatrix_of_invariants hT hw hα hsep₁ hsep₂ huE hu_adj
    hu_root hconn

/-- Determinant nonnegativity for principal submatrices of `R` arising from connected subgraphs of
a connected component of `T \ {α}` containing the neighbor `u` of `α`. -/
theorem det_reformulationSubmatrix_nonneg_of_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree) (hw : T.IsPosEdgeWeight w)
    {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {C : (T.induce {x : V | x ≠ α}).ConnectedComponent}
    (hC : ∀ z : ↥{x : V | x ≠ α},
      (T.induce {x : V | x ≠ α}).connectedComponentMk z = C → z.1 ≠ v₁ ∧ z.1 ≠ v₂)
    {u : ↥{x : V | x ≠ α}} (hu_adj : T.Adj α u.1)
    {X : T.Subgraph} (hX_conn : X.Connected) (hX_sub : X.verts ⊆ Subtype.val '' C.supp)
    (hu_mem : u.1 ∈ X.verts)
    {E : Finset (RemVertices v₁ v₂)} (hE : ∀ z : RemVertices v₁ v₂, z ∈ E ↔ z.1 ∈ X.verts) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ E).det :=
  (posSemidef_reformulationSubmatrix_of_subgraph hT hw hα hC hu_adj hX_conn hX_sub hu_mem
    hE).det_nonneg

private lemma walk_mem_of_closed {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V}
    {v₁ v₂ α : V} {E : Finset (RemVertices v₁ v₂)}
    (hclosed : ∀ z ∈ E, ∀ y : V, y ≠ α → T.Adj z.1 y →
      ∃ hy : y ∈ ({v₁, v₂} : Finset V)ᶜ, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ E)
    {a b : ↥{x : V | x ≠ α}} (p : (T.induce {x : V | x ≠ α}).Walk a b)
    (ha : ∃ ha' : a.1 ∈ ({v₁, v₂} : Finset V)ᶜ, (⟨a.1, ha'⟩ : RemVertices v₁ v₂) ∈ E) :
    ∃ hb' : b.1 ∈ ({v₁, v₂} : Finset V)ᶜ, (⟨b.1, hb'⟩ : RemVertices v₁ v₂) ∈ E := by
  induction p with
  | nil => exact ha
  | @cons x y _ hxy q ih =>
    obtain ⟨hx', hxE⟩ := ha
    exact ih (hclosed ⟨x.1, hx'⟩ hxE y.1 y.2 hxy)

/-- If `α` lies on `treePath hT v₁ v₂` and `E : Finset (RemVertices v₁ v₂)` avoids `α`, induces a
connected subgraph when nonempty, and is closed under adjacency in `T \ {α}`, then
`reformulationSubmatrix T w v₁ v₂ E` is positive semidefinite. -/
theorem posSemidef_reformulationSubmatrix_of_componentCompl {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {E : Finset (RemVertices v₁ v₂)} (hα_ne : ∀ z ∈ E, z.1 ≠ α)
    (hconn : E.Nonempty →
      (T.induce {x : V | ∃ hx : x ∈ ({v₁, v₂} : Finset V)ᶜ,
        (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ E}).Connected)
    (hclosed : ∀ z ∈ E, ∀ y : V, y ≠ α → T.Adj z.1 y →
      ∃ hy : y ∈ ({v₁, v₂} : Finset V)ᶜ, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ E) :
    (reformulationSubmatrix T w v₁ v₂ E).PosSemidef := by
  rcases E.eq_empty_or_nonempty with rfl | hne
  · exact posSemidef_reformulationSubmatrix_of_subsingleton hT hw v₁ v₂ ∅
  · set S : Set V :=
      {x : V | ∃ hx : x ∈ ({v₁, v₂} : Finset V)ᶜ, (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ E}
    let H := T.induce {x : V | x ≠ α}
    have ⟨z₀, hz₀⟩ := hne
    let z₀' : ↥{x : V | x ≠ α} := ⟨z₀.1, hα_ne z₀ hz₀⟩
    let C : H.ConnectedComponent := H.connectedComponentMk z₀'
    have hC_in_S : ∀ y : ↥{x : V | x ≠ α}, H.connectedComponentMk y = C → y.1 ∈ S := by
      intro y hyC
      obtain ⟨p⟩ := (SimpleGraph.ConnectedComponent.exact hyC).symm
      exact walk_mem_of_closed hclosed p ⟨z₀.2, hz₀⟩
    have hC : ∀ z : ↥{x : V | x ≠ α}, H.connectedComponentMk z = C → z.1 ≠ v₁ ∧ z.1 ≠ v₂ := by
      intro z hzC
      obtain ⟨hz_rem, _⟩ := hC_in_S z hzC
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hz_rem
      exact hz_rem
    have hS_sub_C : S ⊆ Subtype.val '' C.supp := by
      intro x hxS
      obtain ⟨hx_rem, hxE⟩ := hxS
      let hom : T.induce S →g H :=
        { toFun := fun v ↦ ⟨v.1, let ⟨hv, hvE⟩ := v.2; hα_ne ⟨v.1, hv⟩ hvE⟩
          map_rel' := fun h ↦ h }
      have hreach : H.Reachable ⟨x, hα_ne ⟨x, hx_rem⟩ hxE⟩ z₀' :=
        ((hconn hne).preconnected ⟨x, hx_rem, hxE⟩ ⟨z₀.1, z₀.2, hz₀⟩).map hom
      exact ⟨⟨x, hα_ne ⟨x, hx_rem⟩ hxE⟩,
        (C.mem_supp_iff _).mpr (SimpleGraph.ConnectedComponent.sound hreach), rfl⟩
    obtain ⟨u, ⟨huC, hu_adj⟩, _⟩ := existsUnique_adj_mem_connectedComponentCompl hT α C
    let X : T.Subgraph := (⊤ : T.Subgraph).induce S
    have hX_conn : X.Connected := ⟨SimpleGraph.induce_eq_coe_induce_top S ▸ hconn hne⟩
    have hE : ∀ z : RemVertices v₁ v₂, z ∈ E ↔ z.1 ∈ X.verts := fun z ↦
      ⟨fun hz ↦ ⟨z.2, hz⟩, fun ⟨_, hz⟩ ↦ hz⟩
    exact posSemidef_reformulationSubmatrix_of_subgraph hT hw hα hC hu_adj hX_conn hS_sub_C
      (hC_in_S u huC) hE

/-- Under the component-of-complement hypotheses on `E`, the determinant of
`reformulationSubmatrix T w v₁ v₂ E` is nonnegative. -/
theorem det_reformulationSubmatrix_nonneg_of_componentCompl {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} {w : V → V → ℝ} (hT : T.IsTree)
    (hw : T.IsPosEdgeWeight w) {v₁ v₂ α : V} (hα : α ∈ (treePath hT v₁ v₂).support)
    {E : Finset (RemVertices v₁ v₂)} (hα_ne : ∀ z ∈ E, z.1 ≠ α)
    (hconn : E.Nonempty →
      (T.induce {x : V | ∃ hx : x ∈ ({v₁, v₂} : Finset V)ᶜ,
        (⟨x, hx⟩ : RemVertices v₁ v₂) ∈ E}).Connected)
    (hclosed : ∀ z ∈ E, ∀ y : V, y ≠ α → T.Adj z.1 y →
      ∃ hy : y ∈ ({v₁, v₂} : Finset V)ᶜ, (⟨y, hy⟩ : RemVertices v₁ v₂) ∈ E) :
    0 ≤ (reformulationSubmatrix T w v₁ v₂ E).det :=
  (posSemidef_reformulationSubmatrix_of_componentCompl hT hw hα hα_ne hconn hclosed).det_nonneg

end MainSubmatrixTheorems

end Papers.arxiv_2207_12402

end
