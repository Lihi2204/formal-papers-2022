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

public import Papers.arxiv_2207_07214.Unicyclic
public import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Block-Partition Determinant Reductions and Component Decompositions

Provides the block-diagonal determinant tools and connected-component vertex/edge decompositions of
`edgeSubgraph X E₁` used in the proofs of Lemmas 2.5–2.6, Theorems 2.7–2.8, and Section 3 of
`arXiv:2207.07214`.

## Main declarations

- `det_eq_zero_of_block_card_lt`, `det_eq_sign_mul_prod_blocks`, `norm_det_eq_prod_blocks`
- `connected_card_le_edgeFinset_add_one`, `isTree_of_connected_and_card_edgeFinset`
- `edgeComp`, `edgeComp_eq_of_mem`, `compEdgeEquiv`, `compEdgeEquiv_map`, `compVertEquiv`,
  `comp_card_eq_of_rootlessOrUnicyclic`, `isSubstructureI_card_eq`, `isSubstructureII_card_eq`,
  `rootlessOrUnicyclic_of_comp_card_eq`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Block-diagonal component reductions supporting Lemmas 2.5–2.6 (lines 349–371) and
    Section 3 (lines 471–521).

## Formalization Notes

None for the results in this module.
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Block-Partition Determinant Reductions -/

section BlockPartition

/-- If a matrix `M : Matrix α α ℂ` vanishes whenever `f i ≠ g j` and some block `c₀` has strictly
fewer rows than columns, then `M.det = 0`. -/
theorem det_eq_zero_of_block_card_lt {α C : Type*} [Fintype α] [DecidableEq α] [DecidableEq C]
    (M : Matrix α α ℂ) (f g : α → C) (hzero : ∀ i j : α, f i ≠ g j → M i j = 0)
    (c₀ : C)
    (hlt : (Finset.univ.filter fun i ↦ f i = c₀).card <
      (Finset.univ.filter fun j ↦ g j = c₀).card) :
    M.det = 0 := by
  rw [Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  suffices hprod : ∏ j : α, M (σ j) j = 0 by rw [hprod, smul_zero]
  have hex : ∃ j ∈ Finset.univ.filter (fun j : α ↦ g j = c₀), f (σ j) ≠ c₀ := by
    by_contra hall
    push Not at hall
    have hcard : (Finset.univ.filter fun j : α ↦ g j = c₀).card ≤
        (Finset.univ.filter fun i : α ↦ f i = c₀).card :=
      Finset.card_le_card_of_injOn (fun j ↦ σ j)
        (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j hj⟩)
        (fun _ _ _ _ h ↦ σ.injective h)
    omega
  obtain ⟨j, hj, hne⟩ := hex
  have hgj : g j = c₀ := (Finset.mem_filter.mp hj).2
  exact Finset.prod_eq_zero (Finset.mem_univ j) (hzero (σ j) j (hgj ▸ hne))

private lemma sigma_col_left_inv {α C : Type*} {f g : α → C}
    (e : ∀ c : C, {i : α // f i = c} ≃ {j : α // g j = c})
    {c c' : C} (hc : c' = c) (j : {j : α // g j = c'}) :
    (⟨c', (e c').symm j⟩ : Σ x : C, {i : α // f i = x}) =
      ⟨c, (e c).symm ⟨j.1, hc ▸ j.2⟩⟩ := by
  subst hc; rfl

/-- Exact signed block-diagonal factorization of a matrix `M : Matrix α α ℂ` supported on blocks
`f i = g j` with per-block index equivalences `e c : {i // f i = c} ≃ {j // g j = c}`. -/
theorem det_eq_sign_mul_prod_blocks {α C : Type*} [Fintype α] [DecidableEq α]
    [Fintype C] [DecidableEq C]
    (M : Matrix α α ℂ) (f g : α → C) (hzero : ∀ i j : α, f i ≠ g j → M i j = 0)
    (e : ∀ c : C, {i : α // f i = c} ≃ {j : α // g j = c}) :
    let eRow : (Σ c : C, {i : α // f i = c}) ≃ α :=
      { toFun := fun x ↦ x.2.1
        invFun := fun i ↦ ⟨f i, ⟨i, rfl⟩⟩
        left_inv := fun ⟨_, ⟨_, hi⟩⟩ ↦ by subst hi; rfl
        right_inv := fun _ ↦ rfl }
    let eCol : (Σ c : C, {i : α // f i = c}) ≃ α :=
      { toFun := fun x ↦ (e x.1 x.2).1
        invFun := fun j ↦ ⟨g j, (e (g j)).symm ⟨j, rfl⟩⟩
        left_inv := fun ⟨c, i⟩ ↦ by
          refine (sigma_col_left_inv e (e c i).2 ⟨(e c i).1, rfl⟩).trans ?_
          exact congrArg (Sigma.mk c) ((e c).symm_apply_apply i)
        right_inv := fun j ↦ by simp }
    M.det = (Equiv.Perm.sign (eCol.trans eRow.symm) : ℂ) *
      ∏ c : C, (Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (e c j).1).det := by
  intro eRow eCol
  let σ : Equiv.Perm (Σ c : C, {i : α // f i = c}) := eCol.trans eRow.symm
  let B : ∀ c : C, Matrix {i : α // f i = c} {i : α // f i = c} ℂ :=
    fun c ↦ Matrix.of fun i j ↦ M i.1 (e c j).1
  have hblk : M.submatrix eRow eCol = Matrix.blockDiagonal' B := by
    ext ⟨c₁, i⟩ ⟨c₂, j⟩
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
    by_cases hc : c₁ = c₂
    · subst hc
      simp [B, eRow, eCol]
    · simp only [hc, ↓reduceDIte]
      exact hzero i.1 (e c₂ j).1 (by rw [i.2, (e c₂ j).2]; exact hc)
  have hsub : M.submatrix eRow eCol = (M.submatrix eRow eRow).submatrix id σ := by
    ext x y
    simp [σ]
  have hdet1 : (M.submatrix eRow eCol).det = (Equiv.Perm.sign σ : ℂ) * M.det := by
    rw [hsub, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rw [hblk, Matrix.det_blockDiagonal'] at hdet1
  have hsq : ((Equiv.Perm.sign σ : ℂ)) * ((Equiv.Perm.sign σ : ℂ)) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  calc M.det = ((Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign σ : ℂ)) * M.det := by
        rw [hsq, one_mul]
    _ = (Equiv.Perm.sign σ : ℂ) * ((Equiv.Perm.sign σ : ℂ) * M.det) := by ring
    _ = (Equiv.Perm.sign σ : ℂ) * ∏ c : C, (B c).det := by rw [← hdet1]

/-- Modulus version of `det_eq_sign_mul_prod_blocks`. -/
theorem norm_det_eq_prod_blocks {α C : Type*} [Fintype α] [DecidableEq α]
    [Fintype C] [DecidableEq C]
    (M : Matrix α α ℂ) (f g : α → C) (hzero : ∀ i j : α, f i ≠ g j → M i j = 0)
    (e : ∀ c : C, {i : α // f i = c} ≃ {j : α // g j = c}) :
    ‖M.det‖ = ∏ c : C, ‖(Matrix.of fun i j : {a : α // f a = c} ↦ M i.1 (e c j).1).det‖ := by
  have hdet := det_eq_sign_mul_prod_blocks M f g hzero e
  dsimp only at hdet
  rw [hdet, norm_mul, norm_prod]
  have hsign : ∀ (σ : Equiv.Perm (Σ c : C, {i : α // f i = c})),
      ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := fun σ ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
  rw [hsign, one_mul]

end BlockPartition

/-! ### 2. Connected Component Decomposition of `edgeSubgraph X E₁` -/

section ComponentDecomposition

variable {V : Type*}

/-- Any finite connected simple graph has at most `|E| + 1` vertices. -/
theorem connected_card_le_edgeFinset_add_one {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected) :
    Fintype.card W ≤ H.edgeFinset.card + 1 := by
  classical
  obtain ⟨T, hTle, hT⟩ := hconn.exists_isTree_le
  have hsub : T.edgeFinset ⊆ H.edgeFinset := by
    intro e he
    rw [SimpleGraph.mem_edgeFinset] at he ⊢
    exact SimpleGraph.edgeSet_mono hTle he
  have hcardT : T.edgeFinset.card + 1 = Fintype.card W := by
    have h1 := hT.card_edgeFinset
    omega
  have hle := Finset.card_le_card hsub
  omega

/-- A finite connected simple graph with `|E| + 1 = |V|` is a tree. -/
theorem isTree_of_connected_and_card_edgeFinset {W : Type*} [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] (hconn : H.Connected)
    (hcard : H.edgeFinset.card + 1 = Fintype.card W) : H.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  rw [← SimpleGraph.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
    Nat.card_eq_fintype_card]
  exact hcard

private lemma exists_mk_eq {α : Type*} (e : Sym2 α) : ∃ x y : α, e = s(x, y) :=
  Sym2.exists.mp ⟨e, rfl⟩

/-- The connected component of `edgeSubgraph X E₁` containing an edge `e ∈ E₁`. -/
noncomputable def edgeComp (X : MixedGraph V) (E₁ : Finset (Sym2 V)) (e : E₁) :
    (edgeSubgraph X E₁).ConnectedComponent :=
  (edgeSubgraph X E₁).connectedComponentMk (exists_mk_eq e.1).choose

/-- Every endpoint `v ∈ e.1` lies in `edgeComp X E₁ e`. -/
theorem edgeComp_eq_of_mem [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset) (e : E₁)
    {v : V} (hv : v ∈ e.1) :
    edgeComp X E₁ e = (edgeSubgraph X E₁).connectedComponentMk v := by
  unfold edgeComp
  set x := (exists_mk_eq e.1).choose
  obtain ⟨y, hxy⟩ := (exists_mk_eq e.1).choose_spec
  have hemem : s(x, y) ∈ E₁ := hxy ▸ e.2
  have hadjX : X.underlyingGraph.Adj x y := SimpleGraph.mem_edgeFinset.mp (hE₁ hemem)
  have hadj : (edgeSubgraph X E₁).Adj x y := (edgeSubgraph_adj X E₁ x y).mpr ⟨hadjX, hemem⟩
  rw [hxy, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · rfl
  · exact SimpleGraph.ConnectedComponent.sound hadj.reachable

/-- Equivalence between edges of `E₁` in component `c` and `(compGraph X E₁ c).edgeFinset`. -/
noncomputable def compEdgeEquiv [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (c : (edgeSubgraph X E₁).ConnectedComponent)
    [Fintype c.supp] [DecidableRel (compGraph X E₁ c).Adj] :
    {e : E₁ // edgeComp X E₁ e = c} ≃ (compGraph X E₁ c).edgeFinset := by
  classical
  let fwd : (compGraph X E₁ c).edgeFinset → {e : E₁ // edgeComp X E₁ e = c} := fun e ↦
    ⟨⟨Sym2.map Subtype.val e.1, by
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ u v =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, compGraph_adj,
          edgeSubgraph_adj] at heMem
        exact heMem.2⟩, by
      rcases e with ⟨eVal, heMem⟩
      induction eVal using Sym2.ind with
      | _ u v =>
        rw [edgeComp_eq_of_mem X E₁ hE₁ _ (v := u.1) (Sym2.mem_mk_left u.1 v.1)]
        exact u.2⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun e₁ e₂ heq ↦ ?_, fun ⟨⟨eVal, heMem⟩, hcomp⟩ ↦ ?_⟩
    · apply Subtype.ext
      exact Sym2.map.injective Subtype.val_injective (congrArg (fun z ↦ z.1.1) heq)
    · induction eVal using Sym2.ind with
      | _ u v =>
        have hu : (edgeSubgraph X E₁).connectedComponentMk u = c :=
          (edgeComp_eq_of_mem X E₁ hE₁ ⟨s(u, v), heMem⟩ (Sym2.mem_mk_left u v)).symm.trans hcomp
        have hv : (edgeSubgraph X E₁).connectedComponentMk v = c :=
          (edgeComp_eq_of_mem X E₁ hE₁ ⟨s(u, v), heMem⟩ (Sym2.mem_mk_right u v)).symm.trans hcomp
        have hadjX : X.underlyingGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp (hE₁ heMem)
        have hadjC : (compGraph X E₁ c).Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
          rw [compGraph_adj, edgeSubgraph_adj]; exact ⟨hadjX, heMem⟩
        refine ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), SimpleGraph.mem_edgeFinset.mpr hadjC⟩, ?_⟩
        exact Subtype.ext (Subtype.ext rfl)
  exact (Equiv.ofBijective fwd hbij).symm

/-- Mapping a component edge back into `X.underlyingGraph.edgeFinset` recovers the original edge. -/
theorem compEdgeEquiv_map [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (E₁ : Finset (Sym2 V)) (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (c : (edgeSubgraph X E₁).ConnectedComponent)
    [Fintype c.supp] [DecidableRel (compGraph X E₁ c).Adj]
    (e : {e : E₁ // edgeComp X E₁ e = c}) :
    mapEdgeFinset X (compHom X E₁ c) (compEdgeEquiv X E₁ hE₁ c e) = ⟨e.1.1, hE₁ e.1.2⟩ := by
  apply Subtype.ext
  rw [mapEdgeFinset_val]
  have h := (compEdgeEquiv X E₁ hE₁ c).symm_apply_apply e
  exact congrArg (fun z : {e : E₁ // edgeComp X E₁ e = c} ↦ z.1.1) h

/-- Equivalence between vertices of `V₁` in component `c` and `{w : c.supp // w.1 ∈ V₁}`. -/
def compVertEquiv (X : MixedGraph V) (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) :
    {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} ≃ {w : c.supp // w.1 ∈ V₁} where
  toFun v := ⟨⟨v.1.1, v.2⟩, v.1.2⟩
  invFun w := ⟨⟨w.1.1, w.2⟩, w.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- In a rootless tree or unicyclic component inside `V₁`, the vertex and edge counts match. -/
theorem comp_card_eq_of_rootlessOrUnicyclic [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (c : (edgeSubgraph X E₁).ConnectedComponent)
    [DecidableEq (edgeSubgraph X E₁).ConnectedComponent]
    (h : IsRootlessTreeComp X V₁ E₁ c ∨ IsUnicyclicComp X V₁ E₁ c) :
    Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} =
      Fintype.card {e : E₁ // edgeComp X E₁ e = c} := by
  classical
  rw [Fintype.card_congr (compVertEquiv X V₁ E₁ c),
    Fintype.card_congr (compEdgeEquiv X E₁ hE₁ c), Fintype.card_coe]
  rcases h with htree | huni
  · rw [isRootlessTreeComp_iff] at htree
    obtain ⟨hT, r, hrnot, hruniq⟩ := htree
    have heq_sub : Fintype.card {w : c.supp // w.1 ∈ V₁} = Fintype.card {w : c.supp // w ≠ r} := by
      refine Fintype.card_congr ⟨fun w ↦ ⟨w.1, fun hwr ↦ hrnot (hwr ▸ w.2)⟩,
        fun w ↦ ⟨w.1, by_contra fun hnot ↦ w.2 (hruniq w.1 hnot)⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq_sub]
    have h1 := hT.card_edgeFinset
    have h2 : Fintype.card {w : c.supp // w ≠ r} =
        Fintype.card c.supp - Fintype.card {w : c.supp // w = r} :=
      Fintype.card_subtype_compl (fun w : c.supp ↦ w = r)
    have h3 : Fintype.card {w : c.supp // w = r} = 1 := Fintype.card_unique
    omega
  · rw [isUnicyclicComp_iff] at huni
    have hall : Fintype.card {w : c.supp // w.1 ∈ V₁} = Fintype.card c.supp :=
      Fintype.card_congr ⟨fun w ↦ w.1, fun w ↦ ⟨w, huni.2 w⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hall, huni.1.2]

/-- Every substructure `SI` has `V₁.card = E₁.card`. -/
theorem isSubstructureI_card_eq [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ : Finset V} {E₁ : Finset (Sym2 V)} (h : IsSubstructureI X V₁ E₁) :
    V₁.card = E₁.card := by
  classical
  rw [isSubstructureI_iff] at h
  have h1 : Fintype.card V₁ =
      ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
        Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      ⟨fun v ↦ ⟨(edgeSubgraph X E₁).connectedComponentMk v.1, ⟨v, rfl⟩⟩, fun x ↦ x.2.1,
        fun _ ↦ rfl, fun ⟨c, ⟨v, hv⟩⟩ ↦ by subst hv; rfl⟩
  have h2 : Fintype.card E₁ =
      ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
        Fintype.card {e : E₁ // edgeComp X E₁ e = c} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      ⟨fun e ↦ ⟨edgeComp X E₁ e, ⟨e, rfl⟩⟩, fun x ↦ x.2.1,
        fun _ ↦ rfl, fun ⟨c, ⟨e, he⟩⟩ ↦ by subst he; rfl⟩
  rw [← Fintype.card_coe V₁, ← Fintype.card_coe E₁, h1, h2]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine comp_card_eq_of_rootlessOrUnicyclic X V₁ E₁ h.1 c ?_
  rcases h.2 c with ht | ⟨hu, _⟩
  · exact Or.inl ht
  · exact Or.inr hu

/-- Every substructure `SII` has `V₁.card = E₁.card`. -/
theorem isSubstructureII_card_eq [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {V₁ : Finset V} {E₁ : Finset (Sym2 V)} (h : IsSubstructureII X V₁ E₁) :
    V₁.card = E₁.card := by
  classical
  rw [isSubstructureII_iff] at h
  have h1 : Fintype.card V₁ =
      ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
        Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      ⟨fun v ↦ ⟨(edgeSubgraph X E₁).connectedComponentMk v.1, ⟨v, rfl⟩⟩, fun x ↦ x.2.1,
        fun _ ↦ rfl, fun ⟨c, ⟨v, hv⟩⟩ ↦ by subst hv; rfl⟩
  have h2 : Fintype.card E₁ =
      ∑ c : (edgeSubgraph X E₁).ConnectedComponent,
        Fintype.card {e : E₁ // edgeComp X E₁ e = c} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr
      ⟨fun e ↦ ⟨edgeComp X E₁ e, ⟨e, rfl⟩⟩, fun x ↦ x.2.1,
        fun _ ↦ rfl, fun ⟨c, ⟨e, he⟩⟩ ↦ by subst he; rfl⟩
  rw [← Fintype.card_coe V₁, ← Fintype.card_coe E₁, h1, h2]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  refine comp_card_eq_of_rootlessOrUnicyclic X V₁ E₁ h.1 c ?_
  rcases h.2 c with ht | ⟨hu, _⟩
  · exact Or.inl ht
  · exact Or.inr hu

/-- If a connected component of `edgeSubgraph X E₁` has equal vertex count in `V₁` and edge count,
it is either a rootless tree relative to `V₁` or a unicyclic component contained in `V₁`. -/
theorem rootlessOrUnicyclic_of_comp_card_eq [Fintype V] (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V)) (hE₁ : E₁ ⊆ X.underlyingGraph.edgeFinset)
    (c : (edgeSubgraph X E₁).ConnectedComponent)
    [DecidableEq (edgeSubgraph X E₁).ConnectedComponent]
    (heq : Fintype.card {v : V₁ // (edgeSubgraph X E₁).connectedComponentMk v.1 = c} =
      Fintype.card {e : E₁ // edgeComp X E₁ e = c}) :
    IsRootlessTreeComp X V₁ E₁ c ∨ IsUnicyclicComp X V₁ E₁ c := by
  classical
  rw [Fintype.card_congr (compVertEquiv X V₁ E₁ c),
    Fintype.card_congr (compEdgeEquiv X E₁ hE₁ c), Fintype.card_coe] at heq
  have hconn : (compGraph X E₁ c).Connected := compGraph_connected X E₁ c
  have hlower := connected_card_le_edgeFinset_add_one hconn
  have hupper : Fintype.card {w : c.supp // w.1 ∈ V₁} ≤ Fintype.card c.supp :=
    Fintype.card_subtype_le _
  have hcompl : Fintype.card {w : c.supp // w.1 ∉ V₁} =
      Fintype.card c.supp - Fintype.card {w : c.supp // w.1 ∈ V₁} :=
    Fintype.card_subtype_compl (fun w : c.supp ↦ w.1 ∈ V₁)
  by_cases hfull : Fintype.card {w : c.supp // w.1 ∈ V₁} = Fintype.card c.supp
  · right
    rw [isUnicyclicComp_iff]
    refine ⟨⟨hconn, by omega⟩, fun w ↦ by_contra fun hnot ↦ ?_⟩
    have hpos : 0 < Fintype.card {w : c.supp // w.1 ∉ V₁} := Fintype.card_pos_iff.mpr ⟨⟨w, hnot⟩⟩
    omega
  · left
    have hcard_edge : (compGraph X E₁ c).edgeFinset.card + 1 = Fintype.card c.supp := by omega
    have hcard_not : Fintype.card {w : c.supp // w.1 ∉ V₁} = 1 := by omega
    obtain ⟨r, hr_uniq⟩ := Fintype.card_eq_one_iff.mp hcard_not
    rw [isRootlessTreeComp_iff]
    exact ⟨isTree_of_connected_and_card_edgeFinset hconn hcard_edge,
      ⟨r.1, r.2, fun y hy ↦ congrArg Subtype.val (hr_uniq ⟨y, hy⟩)⟩⟩

end ComponentDecomposition

end Papers.arxiv_2207_07214
