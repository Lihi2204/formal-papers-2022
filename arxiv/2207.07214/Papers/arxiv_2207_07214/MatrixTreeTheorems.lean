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

public import Papers.arxiv_2207_07214.NonPrincipalMinors
public import Papers.arxiv_2207_07214.SPCharacterization
public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor

/-!
# Generalized Matrix-Tree Theorems for `L(M_G)` and `Q(M_G)` (Theorems 3.7 and 3.8)

Formalizes Theorems 3.7 and 3.8 of `arXiv:2207.07214`:

1. **Theorem 3.7**: if `X` is an `SP` mixed graph, then every cofactor
   `(hermitianLapSecond X).cofactor u v` has modulus equal to `X.underlyingGraph.spanningTreeCount`.
2. **Theorem 3.8**: if every cycle of `X` belongs to `Ψ₄`, then every cofactor
   `(hermitianQuasiLapSecond X).cofactor u v` has modulus equal to
   `X.underlyingGraph.spanningTreeCount`.

## Main declarations

- `cofactor_hermitianLapSecond_diag_eq_spanningTreeCount`
- `norm_cofactor_hermitianLapSecond_eq_spanningTreeCount` (Theorem 3.7)
- `norm_cofactor_hermitianLapSecond_eq` (Theorem 3.7 equal-cofactor form)
- `cofactor_hermitianQuasiLapSecond_diag_eq_spanningTreeCount`
- `norm_cofactor_hermitianQuasiLapSecond_eq_spanningTreeCount` (Theorem 3.8)
- `norm_cofactor_hermitianQuasiLapSecond_eq` (Theorem 3.8 equal-cofactor form)

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Theorem 3.7 (lines 525–527): `norm_cofactor_hermitianLapSecond_eq_spanningTreeCount`,
    `norm_cofactor_hermitianLapSecond_eq`.
  - Theorem 3.8 (lines 529–531): `norm_cofactor_hermitianQuasiLapSecond_eq_spanningTreeCount`,
    `norm_cofactor_hermitianQuasiLapSecond_eq`.

## Formalization Notes

None for Theorems 3.7 and 3.8: the equal-cofactor theorems remain valid and are proved directly
from Theorem 2.7/2.8 (diagonal cofactors) and repaired Theorems 3.5/3.6 (off-diagonal cofactors).
-/

public section

open Finset SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. Cofactor Submatrix Reductions and Spanning-Tree Bijections -/

section SpanningTreeBijections

private noncomputable def eraseEquiv {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (e : Fin (m + 1) ≃ V) (w : V) : Fin m ≃ Finset.univ.erase w :=
  Equiv.ofBijective
    (fun k ↦ ⟨e ((e.symm w).succAbove k),
      Finset.mem_erase.mpr ⟨fun heq ↦
        Fin.succAbove_ne (e.symm w) k (e.injective (heq.trans (e.apply_symm_apply w).symm)),
        Finset.mem_univ _⟩⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦
        (Fin.strictMono_succAbove (e.symm w)).injective (e.injective (congrArg Subtype.val h)),
        by
          rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ w),
            Finset.card_univ]
          have he := Fintype.card_congr e
          rw [Fintype.card_fin] at he
          omega⟩)

private lemma cofactor_diag_eq_det_submatrix {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (u : V) :
    A.cofactor u u = (A.submatrix (Subtype.val : Finset.univ.erase u → V) Subtype.val).det := by
  let m := Fintype.card V - 1
  have _ : Nonempty V := ⟨u⟩
  have hcard : Fintype.card V = m + 1 := by
    have := Fintype.card_pos (α := V)
    omega
  let e : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  have h1 : A.cofactor u u = (A.submatrix e e).cofactor (e.symm u) (e.symm u) := by
    rw [Matrix.cofactor_submatrix_equiv_self e A]
    simp [Matrix.submatrix_apply]
  rw [h1, Matrix.cofactor_eq_sign_mul_minor_det]
  have hsgn :
      (-1 : ℂ) ^ (((e.symm u : Fin (m + 1)) : ℕ) + ((e.symm u : Fin (m + 1)) : ℕ)) = 1 := by
    rw [← two_mul, pow_mul, neg_one_sq, one_pow]
  rw [hsgn, one_mul]
  let e₁ := eraseEquiv e u
  have hsub : ((A.submatrix e e).submatrix (e.symm u).succAbove (e.symm u).succAbove) =
      (A.submatrix (Subtype.val : Finset.univ.erase u → V) Subtype.val).submatrix e₁ e₁ := by
    ext i j
    rfl
  rw [hsub, Matrix.det_submatrix_equiv_self]

private lemma cofactor_offdiag_eq_sign_mul_erase_det {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) (u v : V) :
    ∃ (m : ℕ) (e₁ : Fin m ≃ Finset.univ.erase u) (e₂ : Fin m ≃ Finset.univ.erase v)
      (s : ℤˣ),
      A.cofactor u v =
        (s : ℂ) * (A.submatrix (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)).det := by
  let m := Fintype.card V - 1
  have _ : Nonempty V := ⟨u⟩
  have hcard : Fintype.card V = m + 1 := by
    have := Fintype.card_pos (α := V)
    omega
  let e : Fin (m + 1) ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨m, eraseEquiv e u, eraseEquiv e v,
    (-1 : ℤˣ) ^ (((e.symm u : Fin (m + 1)) : ℕ) + ((e.symm v : Fin (m + 1)) : ℕ)), ?_⟩
  have h1 : A.cofactor u v = (A.submatrix e e).cofactor (e.symm u) (e.symm v) := by
    rw [Matrix.cofactor_submatrix_equiv_self e A]
    simp [Matrix.submatrix_apply]
  rw [h1, Matrix.cofactor_eq_sign_mul_minor_det]
  push_cast
  rfl

private def IsRootlessSpanningErase {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (u : V) (E₁ : Finset (Sym2 V)) : Prop :=
  E₁ ⊆ X.underlyingGraph.edgeFinset ∧
  ∀ c : (edgeSubgraph X E₁).ConnectedComponent, IsRootlessTreeComp X (Finset.univ.erase u) E₁ c

private noncomputable def rootlessEraseEquivSpanningTree {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc] (u : V) :
    {E₁ : Finset (Sym2 V) // IsRootlessSpanningErase X u E₁} ≃ X.underlyingGraph.SpanningTree := by
  classical
  refine
    { toFun := fun ⟨E₁, hsub, hcomp⟩ ↦
        let c₀ := (edgeSubgraph X E₁).connectedComponentMk u
        have hcomp_eq : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, c = c₀ := fun c ↦ by
          obtain ⟨_, r, hrnot, _⟩ := (isRootlessTreeComp_iff X (Finset.univ.erase u) E₁ c).mp
            (hcomp c)
          have hru : r.1 = u := by
            by_contra hne
            exact hrnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
          have humem : u ∈ c.supp := hru ▸ r.2
          exact ((SimpleGraph.ConnectedComponent.mem_supp_iff c u).mp humem).symm
        have hmem_c₀ : ∀ x : V, x ∈ c₀.supp := fun x ↦ by
          have hcx : (edgeSubgraph X E₁).connectedComponentMk x = c₀ :=
            hcomp_eq ((edgeSubgraph X E₁).connectedComponentMk x)
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff c₀ x).mpr hcx
        have hT₀ : (compGraph X E₁ c₀).IsTree :=
          ((isRootlessTreeComp_iff X (Finset.univ.erase u) E₁ c₀).mp (hcomp c₀)).1
        let iso : compGraph X E₁ c₀ ≃g edgeSubgraph X E₁ :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, hmem_c₀ x⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {a b} ↦ (compGraph_adj X E₁ c₀ a b).symm }
        { toSimpleGraph := edgeSubgraph X E₁
          le := edgeSubgraph_le X E₁
          isTree := (SimpleGraph.Iso.isTree_iff iso).mp hT₀ }
      invFun := fun T ↦
        ⟨T.toSimpleGraph.edgeFinset,
          fun e he ↦ by
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono T.le he,
          fun c ↦ by
            have hall : ∀ x : V, x ∈ c.supp := fun x ↦ by
              obtain ⟨y, hy⟩ := c.exists_rep
              have hreach : (edgeSubgraph X T.toSimpleGraph.edgeFinset).Reachable x y := by
                have hrt := T.isTree.connected x y
                refine hrt.mono (fun a b hab ↦ ?_)
                rw [edgeSubgraph_adj, SimpleGraph.mem_edgeFinset]
                exact ⟨T.le hab, hab⟩
              exact (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mpr
                ((SimpleGraph.ConnectedComponent.sound hreach).trans hy)
            let iso : compGraph X T.toSimpleGraph.edgeFinset c ≃g T.toSimpleGraph :=
              { toFun := Subtype.val
                invFun := fun x ↦ ⟨x, hall x⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := fun {a b} ↦ by
                  change T.toSimpleGraph.Adj a.1 b.1 ↔
                    (compGraph X T.toSimpleGraph.edgeFinset c).Adj a b
                  rw [compGraph_adj, edgeSubgraph_adj, SimpleGraph.mem_edgeFinset]
                  exact ⟨fun h ↦ ⟨T.le h, h⟩, fun h ↦ h.2⟩ }
            rw [isRootlessTreeComp_iff]
            refine ⟨(SimpleGraph.Iso.isTree_iff iso).mpr T.isTree, ⟨u, hall u⟩, ?_, ?_⟩
            · simp
            · intro y hy
              apply Subtype.ext
              by_contra hne
              exact hy (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)⟩
      left_inv := fun ⟨E₁, hsub, _⟩ ↦ by
        apply Subtype.ext
        exact edgeFinset_edgeSubgraph X hsub
      right_inv := fun T ↦ by
        apply SimpleGraph.SpanningTree.ext
        ext a b
        change (edgeSubgraph X T.toSimpleGraph.edgeFinset).Adj a b ↔ T.toSimpleGraph.Adj a b
        rw [edgeSubgraph_adj, SimpleGraph.mem_edgeFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨T.le h, h⟩⟩ }

private def IsMatchingSpanningErase {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (u v : V) (E₁ : Finset (Sym2 V)) : Prop :=
  E₁ ⊆ X.underlyingGraph.edgeFinset ∧
  ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
    IsMatchingTreeComp X (Finset.univ.erase u) (Finset.univ.erase v) E₁ c

private lemma mem_sdiff_erase_left {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) (x : V) :
    x ∈ (Finset.univ.erase u) \ (Finset.univ.erase v) ↔ x = v := by
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true, not_not]
  exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨huv.symm, rfl⟩⟩

private lemma mem_sdiff_erase_right {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) (x : V) :
    x ∈ (Finset.univ.erase v) \ (Finset.univ.erase u) ↔ x = u :=
  mem_sdiff_erase_left huv.symm x

private lemma union_erase_eq_univ {V : Type*} [Fintype V] [DecidableEq V] {u v : V}
    (huv : u ≠ v) :
    (Finset.univ.erase u) ∪ (Finset.univ.erase v) = Finset.univ := by
  ext x
  simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
  by_cases hxu : x = u
  · right; exact hxu ▸ huv
  · left; exact hxu

private noncomputable def matchingEraseEquivSpanningTree {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (huv : u ≠ v) :
    {E₁ : Finset (Sym2 V) // IsMatchingSpanningErase X u v E₁} ≃
      X.underlyingGraph.SpanningTree := by
  classical
  let V₁ := Finset.univ.erase u
  let V₂ := Finset.univ.erase v
  refine
    { toFun := fun ⟨E₁, hsub, hcomp⟩ ↦
        let c₀ := (edgeSubgraph X E₁).connectedComponentMk u
        have hcomp_eq : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, c = c₀ := fun c ↦ by
          have hw := matchingTreeVertexV_mem X V₁ V₂ E₁ (hcomp c)
          have hwu : (matchingTreeVertexV X V₁ V₂ E₁ (hcomp c)).1 = u :=
            (mem_sdiff_erase_right huv _).mp hw
          have humem : u ∈ c.supp := hwu ▸ (matchingTreeVertexV X V₁ V₂ E₁ (hcomp c)).2
          exact ((SimpleGraph.ConnectedComponent.mem_supp_iff c u).mp humem).symm
        have hmem_c₀ : ∀ x : V, x ∈ c₀.supp := fun x ↦ by
          have hcx : (edgeSubgraph X E₁).connectedComponentMk x = c₀ :=
            hcomp_eq ((edgeSubgraph X E₁).connectedComponentMk x)
          exact (SimpleGraph.ConnectedComponent.mem_supp_iff c₀ x).mpr hcx
        have hT₀ : (compGraph X E₁ c₀).IsTree := (hcomp c₀).isTree
        let iso : compGraph X E₁ c₀ ≃g edgeSubgraph X E₁ :=
          { toFun := Subtype.val
            invFun := fun x ↦ ⟨x, hmem_c₀ x⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := fun {a b} ↦ (compGraph_adj X E₁ c₀ a b).symm }
        { toSimpleGraph := edgeSubgraph X E₁
          le := edgeSubgraph_le X E₁
          isTree := (SimpleGraph.Iso.isTree_iff iso).mp hT₀ }
      invFun := fun T ↦
        ⟨T.toSimpleGraph.edgeFinset,
          fun e he ↦ by
            rw [SimpleGraph.mem_edgeFinset] at he ⊢
            exact SimpleGraph.edgeSet_mono T.le he,
          fun c ↦ by
            have hall : ∀ x : V, x ∈ c.supp := fun x ↦ by
              obtain ⟨y, hy⟩ := c.exists_rep
              have hreach : (edgeSubgraph X T.toSimpleGraph.edgeFinset).Reachable x y := by
                have hrt := T.isTree.connected x y
                refine hrt.mono (fun a b hab ↦ ?_)
                rw [edgeSubgraph_adj, SimpleGraph.mem_edgeFinset]
                exact ⟨T.le hab, hab⟩
              exact (SimpleGraph.ConnectedComponent.mem_supp_iff c x).mpr
                ((SimpleGraph.ConnectedComponent.sound hreach).trans hy)
            let iso : compGraph X T.toSimpleGraph.edgeFinset c ≃g T.toSimpleGraph :=
              { toFun := Subtype.val
                invFun := fun x ↦ ⟨x, hall x⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl
                map_rel_iff' := fun {a b} ↦ by
                  change T.toSimpleGraph.Adj a.1 b.1 ↔
                    (compGraph X T.toSimpleGraph.edgeFinset c).Adj a b
                  rw [compGraph_adj, edgeSubgraph_adj, SimpleGraph.mem_edgeFinset]
                  exact ⟨fun h ↦ ⟨T.le h, h⟩, fun h ↦ h.2⟩ }
            rw [isMatchingTreeComp_iff]
            refine ⟨(SimpleGraph.Iso.isTree_iff iso).mpr T.isTree,
              fun w ↦ by rw [union_erase_eq_univ huv]; exact Finset.mem_univ w.1, ?_, ?_⟩
            · refine ⟨⟨v, hall v⟩, (mem_sdiff_erase_left huv v).mpr rfl, fun y hy ↦ ?_⟩
              exact Subtype.ext ((mem_sdiff_erase_left huv y.1).mp hy)
            · refine ⟨⟨u, hall u⟩, (mem_sdiff_erase_right huv u).mpr rfl, fun y hy ↦ ?_⟩
              exact Subtype.ext ((mem_sdiff_erase_right huv y.1).mp hy)⟩
      left_inv := fun ⟨E₁, hsub, _⟩ ↦ by
        apply Subtype.ext
        exact edgeFinset_edgeSubgraph X hsub
      right_inv := fun T ↦ by
        apply SimpleGraph.SpanningTree.ext
        ext a b
        change (edgeSubgraph X T.toSimpleGraph.edgeFinset).Adj a b ↔ T.toSimpleGraph.Adj a b
        rw [edgeSubgraph_adj, SimpleGraph.mem_edgeFinset]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨T.le h, h⟩⟩ }

end SpanningTreeBijections

/-! ### 2. Theorems 3.7 and 3.8: Matrix-Tree Theorems for `L(M_G)` and `Q(M_G)` -/

section Theorems37And38

private lemma exists_cycle_of_isUnicyclicComp {V : Type*} [Fintype V]
    (X : MixedGraph V) (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (c : (edgeSubgraph X E₁).ConnectedComponent) (huni : IsUnicyclicComp X V₁ E₁ c) :
    ∃ (w : c.supp) (p : (compGraph X E₁ c).Walk w w),
      p.IsCycle ∧ (compWalkMap X E₁ c p).IsCycle := by
  classical
  have huni' := (isUnicyclicComp_iff X V₁ E₁ c).mp huni
  have hnotac := huni'.1.not_isAcyclic
  unfold SimpleGraph.IsAcyclic at hnotac
  push Not at hnotac
  obtain ⟨w, p, hp⟩ := hnotac
  refine ⟨w, p, hp, ?_⟩
  rw [compWalkMap_def]
  exact hp.map (compHom_injective X E₁ c)

private lemma substructureIFinset_erase_iff_rootless {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hPhi4 : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle → walkPhiClass X p = .phi4)
    (u : V) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ substructureIFinset X (Finset.univ.erase u) ↔ IsRootlessSpanningErase X u E₁ := by
  classical
  rw [mem_substructureIFinset, isSubstructureI_iff]
  constructor
  · rintro ⟨hsub, hcomp⟩
    refine ⟨hsub, fun c ↦ ?_⟩
    rcases hcomp c with ht | ⟨huni, hno4⟩
    · exact ht
    · exfalso
      obtain ⟨w, p, hp, hp_map⟩ := exists_cycle_of_isUnicyclicComp X _ E₁ c huni
      exact hno4 w p hp (hPhi4 _ hp_map)
  · rintro ⟨hsub, hcomp⟩
    exact ⟨hsub, fun c ↦ Or.inl (hcomp c)⟩

private lemma substructureIIFinset_erase_iff_rootless {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hPsi4 : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle → walkPsiClass X p = .psi4)
    (u : V) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ substructureIIFinset X (Finset.univ.erase u) ↔ IsRootlessSpanningErase X u E₁ := by
  classical
  rw [mem_substructureIIFinset, isSubstructureII_iff]
  constructor
  · rintro ⟨hsub, hcomp⟩
    refine ⟨hsub, fun c ↦ ?_⟩
    rcases hcomp c with ht | ⟨huni, hno4⟩
    · exact ht
    · exfalso
      obtain ⟨w, p, hp, hp_map⟩ := exists_cycle_of_isUnicyclicComp X _ E₁ c huni
      exact hno4 w p hp (hPsi4 _ hp_map)
  · rintro ⟨hsub, hcomp⟩
    exact ⟨hsub, fun c ↦ Or.inl (hcomp c)⟩

private lemma countPhiComps_eq_zero_of_rootless {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (htree : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, IsRootlessTreeComp X V₁ E₁ c)
    (k : PhiClass) :
    countPhiComps X V₁ E₁ k = 0 := by
  classical
  rw [countPhiComps_eq_card X V₁ E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
  rw [isUnicyclicComp_iff] at huni
  exact huni.1.not_isAcyclic ((isRootlessTreeComp_iff X V₁ E₁ c).mp (htree c)).1.isAcyclic

private lemma countPsiComps_eq_zero_of_rootless {V : Type*} [Fintype V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ : Finset V) (E₁ : Finset (Sym2 V))
    (htree : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, IsRootlessTreeComp X V₁ E₁ c)
    (k : PsiClass) :
    countPsiComps X V₁ E₁ k = 0 := by
  classical
  rw [countPsiComps_eq_card X V₁ E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
  rw [isUnicyclicComp_iff] at huni
  exact huni.1.not_isAcyclic ((isRootlessTreeComp_iff X V₁ E₁ c).mp (htree c)).1.isAcyclic

private lemma countPhiComps_eq_zero_of_matching {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (hmatch : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, IsMatchingTreeComp X V₁ V₂ E₁ c)
    (k : PhiClass) :
    countPhiComps X (V₁ ∩ V₂) E₁ k = 0 := by
  classical
  rw [countPhiComps_eq_card X (V₁ ∩ V₂) E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
  rw [isUnicyclicComp_iff] at huni
  exact huni.1.not_isAcyclic (hmatch c).isTree.isAcyclic

private lemma countPsiComps_eq_zero_of_matching {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (V₁ V₂ : Finset V) (E₁ : Finset (Sym2 V))
    (hmatch : ∀ c : (edgeSubgraph X E₁).ConnectedComponent, IsMatchingTreeComp X V₁ V₂ E₁ c)
    (k : PsiClass) :
    countPsiComps X (V₁ ∩ V₂) E₁ k = 0 := by
  classical
  rw [countPsiComps_eq_card X (V₁ ∩ V₂) E₁ k _ (fun _ ↦ Iff.rfl), Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  rintro c hc
  obtain ⟨huni, _⟩ := (Finset.mem_filter.mp hc).2
  rw [isUnicyclicComp_iff] at huni
  exact huni.1.not_isAcyclic (hmatch c).isTree.isAcyclic

private lemma generalizedMatchingI_erase_iff {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hPhi4 : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle → walkPhiClass X p = .phi4)
    {u v : V} (huv : u ≠ v) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ generalizedMatchingIFinset X (Finset.univ.erase u) (Finset.univ.erase v) ↔
      IsMatchingSpanningErase X u v E₁ := by
  classical
  let V₁ := Finset.univ.erase u
  let V₂ := Finset.univ.erase v
  rw [mem_generalizedMatchingIFinset, isGeneralizedMatchingI_iff_components]
  constructor
  · rintro ⟨hsub, hcomp⟩
    refine ⟨hsub, fun c ↦ ?_⟩
    rcases hcomp c with hc_comm | hm
    · rw [isCommonSubstructureIComp_iff] at hc_comm
      rcases hc_comm with ⟨ht, hunion⟩ | ⟨huni, hno4⟩
      · exfalso
        obtain ⟨_, r, hrnot, _⟩ := (isRootlessTreeComp_iff X (V₁ ∩ V₂) E₁ c).mp ht
        have hr_mem : r.1 ∈ V₁ ∪ V₂ := by
          rw [union_erase_eq_univ huv]
          exact Finset.mem_univ _
        exact hrnot (hunion r hr_mem)
      · exfalso
        obtain ⟨w, p, hp, hp_map⟩ := exists_cycle_of_isUnicyclicComp X _ E₁ c huni
        exact hno4 w p hp (hPhi4 _ hp_map)
    · exact hm
  · rintro ⟨hsub, hcomp⟩
    exact ⟨hsub, fun c ↦ Or.inr (hcomp c)⟩

private lemma generalizedMatchingII_erase_iff {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hPsi4 : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle → walkPsiClass X p = .psi4)
    {u v : V} (huv : u ≠ v) (E₁ : Finset (Sym2 V)) :
    E₁ ∈ generalizedMatchingIIFinset X (Finset.univ.erase u) (Finset.univ.erase v) ↔
      IsMatchingSpanningErase X u v E₁ := by
  classical
  let V₁ := Finset.univ.erase u
  let V₂ := Finset.univ.erase v
  rw [mem_generalizedMatchingIIFinset, isGeneralizedMatchingII_iff_components]
  constructor
  · rintro ⟨hsub, hcomp⟩
    refine ⟨hsub, fun c ↦ ?_⟩
    rcases hcomp c with hc_comm | hm
    · rw [isCommonSubstructureIIComp_iff] at hc_comm
      rcases hc_comm with ⟨ht, hunion⟩ | ⟨huni, hno4⟩
      · exfalso
        obtain ⟨_, r, hrnot, _⟩ := (isRootlessTreeComp_iff X (V₁ ∩ V₂) E₁ c).mp ht
        have hr_mem : r.1 ∈ V₁ ∪ V₂ := by
          rw [union_erase_eq_univ huv]
          exact Finset.mem_univ _
        exact hrnot (hunion r hr_mem)
      · exfalso
        obtain ⟨w, p, hp, hp_map⟩ := exists_cycle_of_isUnicyclicComp X _ E₁ c huni
        exact hno4 w p hp (hPsi4 _ hp_map)
    · exact hm
  · rintro ⟨hsub, hcomp⟩
    exact ⟨hsub, fun c ↦ Or.inr (hcomp c)⟩

private lemma matchingVertexEquiv_erase_const {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (huv : u ≠ v) (E₁ : Finset (Sym2 V))
    (hM : IsMatchingComponents X (Finset.univ.erase u) (Finset.univ.erase v) E₁)
    (x : Finset.univ.erase u) :
    (matchingVertexEquiv X (Finset.univ.erase u) (Finset.univ.erase v) E₁ hM x).1 =
      if x.1 = v then u else x.1 := by
  let V₁ := Finset.univ.erase u
  let V₂ := Finset.univ.erase v
  by_cases hxv : x.1 = v
  · rw [ite_eq_left hxv]
    have hx_sdiff : x.1 ∈ V₁ \ V₂ := Finset.mem_sdiff.mpr
      ⟨x.2, hxv ▸ Finset.notMem_erase v Finset.univ⟩
    let hm := isMatchingTreeComp_of_mem_sdiff_left X V₁ V₂ E₁ hM hx_sdiff
    have hu_eq : (matchingTreeVertexU X V₁ V₂ E₁ hm).1 = x.1 :=
      ((mem_sdiff_erase_left huv _).mp (matchingTreeVertexU_mem X V₁ V₂ E₁ hm)).trans hxv.symm
    have hsub : ⟨(matchingTreeVertexU X V₁ V₂ E₁ hm).1,
        (Finset.mem_sdiff.mp (matchingTreeVertexU_mem X V₁ V₂ E₁ hm)).1⟩ = x :=
      Subtype.ext hu_eq
    have hmv := matchingVertexEquiv_matchingTreeVertexU X V₁ V₂ E₁ hM hm
    rw [hsub] at hmv
    rw [hmv]
    exact (mem_sdiff_erase_right huv _).mp (matchingTreeVertexV_mem X V₁ V₂ E₁ hm)
  · rw [ite_eq_right hxv]
    have hx2 : x.1 ∈ V₂ := Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩
    exact matchingVertexEquiv_of_mem X V₁ V₂ E₁ hM hx2

private lemma matchingTreeComps_singleton_of_erase {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) {u v : V} (huv : u ≠ v) (E₁ : Finset (Sym2 V))
    (hmatch : ∀ c : (edgeSubgraph X E₁).ConnectedComponent,
      IsMatchingTreeComp X (Finset.univ.erase u) (Finset.univ.erase v) E₁ c) :
    let c₀ := (edgeSubgraph X E₁).connectedComponentMk u
    matchingTreeComps X (Finset.univ.erase u) (Finset.univ.erase v) E₁ = {c₀} := by
  classical
  intro c₀
  let V₁ := Finset.univ.erase u
  let V₂ := Finset.univ.erase v
  ext c
  rw [mem_matchingTreeComps, Finset.mem_singleton]
  constructor
  · intro hm
    have hw := (mem_sdiff_erase_right huv _).mp (matchingTreeVertexV_mem X V₁ V₂ E₁ hm)
    have humem : u ∈ c.supp := hw ▸ (matchingTreeVertexV X V₁ V₂ E₁ hm).2
    exact ((SimpleGraph.ConnectedComponent.mem_supp_iff c u).mp humem).symm
  · rintro rfl
    exact hmatch c₀

private lemma neg_one_pow_len_sub_one_mul_omega2_zpow {V : Type*}
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    {u v : V} (q : X.underlyingGraph.Walk v u) (hq : 0 < q.length) :
    (-1 : ℂ) ^ (q.length - 1) *
        omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
      -(X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) q) := by
  rw [walkProd_neg_hermitianAdjSecond_eq]
  have hsum := walkForwardCount_add_walkBackwardCount_add_walkDigonCount X q
  let L : ℂ := (-1 : ℂ) ^ (q.length - 1)
  let W : ℂ := (-1 : ℂ) ^ walkDigonCount X q *
    (-omega2) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))
  let O : ℂ := omega2 ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))
  have hL2 : L * L = 1 := by
    dsimp only [L]
    rw [← sq, ← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  have hneg1 : L = -((-1 : ℂ) ^ q.length) := by
    dsimp only [L]
    have hpow : (-1 : ℂ) ^ q.length = (-1 : ℂ) ^ (q.length - 1) * (-1 : ℂ) := by
      conv_lhs => rw [show q.length = (q.length - 1) + 1 by omega, pow_succ]
    rw [hpow]; ring
  have hneg_pow : (-omega2) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
      (-1 : ℂ) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) * O := by
    dsimp only [O]
    rw [show (-omega2 : ℂ) = (-1 : ℂ) * omega2 by ring, mul_zpow]
  have hpow_even : (-1 : ℂ) ^ ((q.length : ℤ) + (walkDigonCount X q : ℤ) +
      ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) = 1 := by
    have hexp : (q.length : ℤ) + (walkDigonCount X q : ℤ) +
        ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) =
        2 * ((walkForwardCount X q : ℤ) + (walkDigonCount X q : ℤ)) := by omega
    rw [hexp, zpow_mul]
    norm_num
  have hLW : L * W = -O := by
    dsimp only [W]
    rw [hneg1, hneg_pow]
    calc -((-1 : ℂ) ^ q.length) *
            ((-1 : ℂ) ^ walkDigonCount X q *
              ((-1 : ℂ) ^ ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) * O))
        = -((-1 : ℂ) ^ ((q.length : ℤ) + (walkDigonCount X q : ℤ) +
              ((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ))) * O) := by
          rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
          simp only [zpow_natCast]; ring
      _ = -O := by rw [hpow_even, one_mul]
  change L * O = -W
  calc L * O = -(L * (-O)) := by ring
    _ = -(L * (L * W)) := by rw [hLW]
    _ = -((L * L) * W) := by ring
    _ = -W := by rw [hL2, one_mul]

private lemma adj_neg_hermitianAdjSecond_mul_swap {V : Type*} (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] ⦃x y : V⦄
    (h : X.underlyingGraph.Adj x y) :
    (-hermitianAdjSecond X x y) * (-hermitianAdjSecond X y x) = 1 := by
  rcases h with hd | ha | ha'
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_digon omega2 hd,
      X.hermitianAdjMatrix_of_digon omega2 hd.symm]
    norm_num
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc omega2 ha,
      X.hermitianAdjMatrix_of_arc_symm omega2 ha]
    calc (-omega2) * (-star omega2) = omega2 * star omega2 := by ring
      _ = 1 := omega2_mul_star
  · rw [hermitianAdjSecond_def, X.hermitianAdjMatrix_of_arc_symm omega2 ha',
      X.hermitianAdjMatrix_of_arc omega2 ha']
    calc (-star omega2) * (-omega2) = star omega2 * omega2 := by ring
      _ = 1 := star_mul_omega2

/-- Diagonal cofactor formula for an `SP` mixed graph: `(hermitianLapSecond X).cofactor u u`
equals `X.underlyingGraph.spanningTreeCount`. -/
theorem cofactor_hermitianLapSecond_diag_eq_spanningTreeCount {V : Type*}
    [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hSP : IsSP X) (u : V) :
    (hermitianLapSecond X).cofactor u u = (X.underlyingGraph.spanningTreeCount : ℂ) := by
  classical
  have hPhi4 := (isSP_iff_forall_cycle_phi4 X).mp hSP
  rw [cofactor_diag_eq_det_submatrix, det_hermitianLapSecond_principalMinor]
  have hsum_one :
      (∑ E₁ ∈ substructureIFinset X (Finset.univ.erase u),
        ((3 : ℂ) ^ countPhiComps X (Finset.univ.erase u) E₁ .phi2 *
          (4 : ℂ) ^ countPhiComps X (Finset.univ.erase u) E₁ .phi3)) =
      ((substructureIFinset X (Finset.univ.erase u)).card : ℂ) := by
    have h1 : ∀ E₁ ∈ substructureIFinset X (Finset.univ.erase u),
        (3 : ℂ) ^ countPhiComps X (Finset.univ.erase u) E₁ .phi2 *
          (4 : ℂ) ^ countPhiComps X (Finset.univ.erase u) E₁ .phi3 = 1 := fun E₁ hE₁ ↦ by
      have hr := ((substructureIFinset_erase_iff_rootless X hPhi4 u E₁).mp hE₁).2
      rw [countPhiComps_eq_zero_of_rootless X _ E₁ hr,
        countPhiComps_eq_zero_of_rootless X _ E₁ hr]
      norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_one, spanningTreeCount_eq_fintype_card]
  congr 1
  rw [← Fintype.card_coe (substructureIFinset X (Finset.univ.erase u))]
  refine Fintype.card_congr ?_
  refine Equiv.trans ?_ (rootlessEraseEquivSpanningTree X u)
  exact
    { toFun := fun E₁ ↦ ⟨E₁.1, (substructureIFinset_erase_iff_rootless X hPhi4 u E₁.1).mp E₁.2⟩
      invFun := fun E₁ ↦ ⟨E₁.1, (substructureIFinset_erase_iff_rootless X hPhi4 u E₁.1).mpr E₁.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Diagonal cofactor formula when all cycles of `X` belong to `Ψ₄`:
`(hermitianQuasiLapSecond X).cofactor u u` equals `X.underlyingGraph.spanningTreeCount`. -/
theorem cofactor_hermitianQuasiLapSecond_diag_eq_spanningTreeCount {V : Type*}
    [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hPsi4 : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle → walkPsiClass X p = .psi4)
    (u : V) :
    (hermitianQuasiLapSecond X).cofactor u u = (X.underlyingGraph.spanningTreeCount : ℂ) := by
  classical
  rw [cofactor_diag_eq_det_submatrix, det_hermitianQuasiLapSecond_principalMinor]
  have hsum_one :
      (∑ E₁ ∈ substructureIIFinset X (Finset.univ.erase u),
        ((3 : ℂ) ^ countPsiComps X (Finset.univ.erase u) E₁ .psi2 *
          (4 : ℂ) ^ countPsiComps X (Finset.univ.erase u) E₁ .psi3)) =
      ((substructureIIFinset X (Finset.univ.erase u)).card : ℂ) := by
    have h1 : ∀ E₁ ∈ substructureIIFinset X (Finset.univ.erase u),
        (3 : ℂ) ^ countPsiComps X (Finset.univ.erase u) E₁ .psi2 *
          (4 : ℂ) ^ countPsiComps X (Finset.univ.erase u) E₁ .psi3 = 1 := fun E₁ hE₁ ↦ by
      have hr := ((substructureIIFinset_erase_iff_rootless X hPsi4 u E₁).mp hE₁).2
      rw [countPsiComps_eq_zero_of_rootless X _ E₁ hr,
        countPsiComps_eq_zero_of_rootless X _ E₁ hr]
      norm_num
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum_one, spanningTreeCount_eq_fintype_card]
  congr 1
  rw [← Fintype.card_coe (substructureIIFinset X (Finset.univ.erase u))]
  refine Fintype.card_congr ?_
  refine Equiv.trans ?_ (rootlessEraseEquivSpanningTree X u)
  exact
    { toFun := fun E₁ ↦ ⟨E₁.1, (substructureIIFinset_erase_iff_rootless X hPsi4 u E₁.1).mp E₁.2⟩
      invFun := fun E₁ ↦ ⟨E₁.1, (substructureIIFinset_erase_iff_rootless X hPsi4 u E₁.1).mpr E₁.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Theorem 3.7** (lines 525–527): if `X` is an `SP` mixed graph, then for all `u, v : V`,
`‖(hermitianLapSecond X).cofactor u v‖ = X.underlyingGraph.spanningTreeCount`. -/
theorem norm_cofactor_hermitianLapSecond_eq_spanningTreeCount {V : Type*}
    [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hSP : IsSP X) (u v : V) :
    ‖(hermitianLapSecond X).cofactor u v‖ = (X.underlyingGraph.spanningTreeCount : ℝ) := by
  classical
  by_cases huv : u = v
  · subst huv
    rw [cofactor_hermitianLapSecond_diag_eq_spanningTreeCount X hSP u, Complex.norm_natCast]
  · have hPhi4 := (isSP_iff_forall_cycle_phi4 X).mp hSP
    obtain ⟨f, hdig, harc⟩ := (isSP_iff X).mp hSP
    obtain ⟨m, e₁, e₂, s, hcof⟩ := cofactor_offdiag_eq_sign_mul_erase_det (hermitianLapSecond X) u v
    rw [hcof, norm_mul]
    have hs_norm : ‖(s : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or s with hs | hs <;> rw [hs] <;> simp
    rw [hs_norm, one_mul, det_hermitianLapSecond_nonPrincipalMinor_simplified X e₁ e₂]
    let V₁ := Finset.univ.erase u
    let V₂ := Finset.univ.erase v
    let GM := generalizedMatchingIFinset X V₁ V₂
    have hcard_eq : GM.card = X.underlyingGraph.spanningTreeCount := by
      rw [spanningTreeCount_eq_fintype_card, ← Fintype.card_coe GM]
      refine Fintype.card_congr ?_
      refine Equiv.trans ?_ (matchingEraseEquivSpanningTree X huv)
      exact
        { toFun := fun E₁ ↦ ⟨E₁.1, (generalizedMatchingI_erase_iff X hPhi4 huv E₁.1).mp E₁.2⟩
          invFun := fun E₁ ↦ ⟨E₁.1, (generalizedMatchingI_erase_iff X hPhi4 huv E₁.1).mpr E₁.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    by_cases hne : GM.Nonempty
    · obtain ⟨E₀, hE₀⟩ := hne
      let swapEquiv : V₁ ≃ V₂ :=
        { toFun := fun x ↦ ⟨if x.1 = v then u else x.1, by
            by_cases h : x.1 = v
            · simp only [h, ↓reduceIte, V₂, Finset.mem_erase, Finset.mem_univ, and_true]
              exact huv
            · simp only [h, ↓reduceIte, V₂, Finset.mem_erase, Finset.mem_univ, and_true]
              exact h⟩
          invFun := fun y ↦ ⟨if y.1 = u then v else y.1, by
            by_cases h : y.1 = u
            · simp only [h, ↓reduceIte, V₁, Finset.mem_erase, Finset.mem_univ, and_true]
              exact fun hvu ↦ huv hvu.symm
            · simp only [h, ↓reduceIte, V₁, Finset.mem_erase, Finset.mem_univ, and_true]
              exact h⟩
          left_inv := fun x ↦ Subtype.ext <| by
            by_cases h : x.1 = v
            · simp [h]
            · have hxu : x.1 ≠ u := (Finset.mem_erase.mp x.2).1
              simp [h, hxu]
          right_inv := fun y ↦ Subtype.ext <| by
            by_cases h : y.1 = u
            · simp [h]
            · have hyv : y.1 ≠ v := (Finset.mem_erase.mp y.2).1
              simp [h, hyv] }
      let σ₀ : Equiv.Perm (Fin m) := e₁.trans (swapEquiv.trans e₂.symm)
      let z₀ : ℂ := (Equiv.Perm.sign σ₀ : ℂ) * (-1 : ℂ) * omega2 ^ (f u - f v).val
      have hz₀_norm : ‖z₀‖ = 1 := by
        have hs0 : ‖(Equiv.Perm.sign σ₀ : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with hs | hs <;> rw [hs] <;> simp
        rw [show z₀ = (Equiv.Perm.sign σ₀ : ℂ) * (-1 : ℂ) * omega2 ^ (f u - f v).val from rfl,
          norm_mul, norm_mul, hs0]
        simp
      have hconst : ∀ E₁ ∈ GM.attach,
          let hM := ((mem_generalizedMatchingIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
          let Tcomps := matchingTreeComps X V₁ V₂ E₁.1
          (matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ : ℂ) *
            (-1 : ℂ) ^ Tcomps.card *
            omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c) *
            ((3 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi2 *
              (4 : ℂ) ^ countPhiComps X (V₁ ∩ V₂) E₁.1 .phi3) = z₀ := by
        intro E₁ _
        dsimp only
        set hM := ((mem_generalizedMatchingIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
        have hmatch := ((generalizedMatchingI_erase_iff X hPhi4 huv E₁.1).mp E₁.2).2
        have hsgn_eq : matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ = Equiv.Perm.sign σ₀ := by
          rw [matchingSign_def]
          congr 1
          apply Equiv.ext
          intro i
          simp only [Equiv.trans_apply, σ₀, swapEquiv]
          apply congrArg e₂.symm
          apply Subtype.ext
          exact matchingVertexEquiv_erase_const X huv E₁.1 hM (e₁ i)
        let c₀ := (edgeSubgraph X E₁.1).connectedComponentMk u
        have hTcomps : matchingTreeComps X V₁ V₂ E₁.1 = {c₀} :=
          matchingTreeComps_singleton_of_erase X huv E₁.1 hmatch
        rw [hsgn_eq, hTcomps, Finset.card_singleton, pow_one, Finset.sum_singleton,
          countPhiComps_eq_zero_of_matching X V₁ V₂ E₁.1 hmatch,
          countPhiComps_eq_zero_of_matching X V₁ V₂ E₁.1 hmatch]
        simp only [pow_zero, mul_one]
        have hc₀ := hmatch c₀
        rw [matchingTreeArcDiff_of_isMatchingTree X V₁ V₂ E₁.1 hc₀]
        let q0 := matchingTreePath X V₁ V₂ E₁.1 c₀ hc₀
        have hu_eq : (matchingTreeVertexU X V₁ V₂ E₁.1 hc₀).1 = v :=
          (mem_sdiff_erase_left huv _).mp (matchingTreeVertexU_mem X V₁ V₂ E₁.1 hc₀)
        have hv_eq : (matchingTreeVertexV X V₁ V₂ E₁.1 hc₀).1 = u :=
          (mem_sdiff_erase_right huv _).mp (matchingTreeVertexV_mem X V₁ V₂ E₁.1 hc₀)
        let q := q0.copy hu_eq hv_eq
        have hmod : (((walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)) : ZMod 6) =
            f u - f v := (walk_zmod6_eq_of_isSP X hdig harc q).symm
        have hdiff_eq : (walkForwardCount X q0 : ℤ) - (walkBackwardCount X q0 : ℤ) =
            (walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ) := by
          rw [walkForwardCount_copy X q0 hu_eq hv_eq, walkBackwardCount_copy X q0 hu_eq hv_eq]
        have how : omega2 ^ ((walkForwardCount X q0 : ℤ) - (walkBackwardCount X q0 : ℤ)) =
            omega2 ^ (f u - f v).val := by
          rw [hdiff_eq]
          set d := (walkForwardCount X q : ℤ) - (walkBackwardCount X q : ℤ)
          have hsub_zmod : ((d - ((f u - f v).val : ℤ) : ℤ) : ZMod 6) = 0 := by
            dsimp only [d]
            rw [Int.cast_sub, Int.cast_sub, hmod, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
          have hdvd : ((6 : ℕ) : ℤ) ∣ (d - ((f u - f v).val : ℤ)) :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ 6).mp hsub_zmod
          have hmod_eq : d % 6 = ((f u - f v).val : ℤ) := by
            have hlt := (f u - f v).val_lt
            omega
          rw [omega2_zpow_eq_mod_six d, hmod_eq, Int.toNat_natCast]
        rw [how]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
        norm_mul, hz₀_norm, mul_one, Complex.norm_natCast, hcard_eq]
    · have hcard0 : X.underlyingGraph.spanningTreeCount = 0 := by
        rw [← hcard_eq, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
      rw [hcard0, Nat.cast_zero, norm_eq_zero]
      exact Finset.sum_eq_zero fun E₁ _ ↦ False.elim (hne ⟨E₁.1, E₁.2⟩)

/-- **Theorem 3.7 (equal-cofactor form)** (lines 525–527): all cofactors of `hermitianLapSecond X`
of an `SP` mixed graph share the same modulus. -/
theorem norm_cofactor_hermitianLapSecond_eq {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hSP : IsSP X) (u₁ v₁ u₂ v₂ : V) :
    ‖(hermitianLapSecond X).cofactor u₁ v₁‖ = ‖(hermitianLapSecond X).cofactor u₂ v₂‖ := by
  rw [norm_cofactor_hermitianLapSecond_eq_spanningTreeCount X hSP u₁ v₁,
    norm_cofactor_hermitianLapSecond_eq_spanningTreeCount X hSP u₂ v₂]

/-- **Theorem 3.8** (lines 529–531): if every cycle of `X` belongs to `Ψ₄`, then for all
`u, v : V`, `‖(hermitianQuasiLapSecond X).cofactor u v‖ = X.underlyingGraph.spanningTreeCount`. -/
theorem norm_cofactor_hermitianQuasiLapSecond_eq_spanningTreeCount {V : Type*}
    [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hPsi4 : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle → walkPsiClass X p = .psi4)
    (u v : V) :
    ‖(hermitianQuasiLapSecond X).cofactor u v‖ = (X.underlyingGraph.spanningTreeCount : ℝ) := by
  classical
  by_cases huv : u = v
  · subst huv
    rw [cofactor_hermitianQuasiLapSecond_diag_eq_spanningTreeCount X hPsi4 u,
      Complex.norm_natCast]
  · obtain ⟨m, e₁, e₂, s, hcof⟩ :=
      cofactor_offdiag_eq_sign_mul_erase_det (hermitianQuasiLapSecond X) u v
    rw [hcof, norm_mul]
    have hs_norm : ‖(s : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or s with hs | hs <;> rw [hs] <;> simp
    rw [hs_norm, one_mul, det_hermitianQuasiLapSecond_nonPrincipalMinor X e₁ e₂]
    let V₁ := Finset.univ.erase u
    let V₂ := Finset.univ.erase v
    let GM := generalizedMatchingIIFinset X V₁ V₂
    have hcard_eq : GM.card = X.underlyingGraph.spanningTreeCount := by
      rw [spanningTreeCount_eq_fintype_card, ← Fintype.card_coe GM]
      refine Fintype.card_congr ?_
      refine Equiv.trans ?_ (matchingEraseEquivSpanningTree X huv)
      exact
        { toFun := fun E₁ ↦ ⟨E₁.1, (generalizedMatchingII_erase_iff X hPsi4 huv E₁.1).mp E₁.2⟩
          invFun := fun E₁ ↦ ⟨E₁.1, (generalizedMatchingII_erase_iff X hPsi4 huv E₁.1).mpr E₁.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    by_cases hne : GM.Nonempty
    · obtain ⟨E₀, hE₀⟩ := hne
      let swapEquiv : V₁ ≃ V₂ :=
        { toFun := fun x ↦ ⟨if x.1 = v then u else x.1, by
            by_cases h : x.1 = v
            · simp only [h, ↓reduceIte, V₂, Finset.mem_erase, Finset.mem_univ, and_true]
              exact huv
            · simp only [h, ↓reduceIte, V₂, Finset.mem_erase, Finset.mem_univ, and_true]
              exact h⟩
          invFun := fun y ↦ ⟨if y.1 = u then v else y.1, by
            by_cases h : y.1 = u
            · simp only [h, ↓reduceIte, V₁, Finset.mem_erase, Finset.mem_univ, and_true]
              exact fun hvu ↦ huv hvu.symm
            · simp only [h, ↓reduceIte, V₁, Finset.mem_erase, Finset.mem_univ, and_true]
              exact h⟩
          left_inv := fun x ↦ Subtype.ext <| by
            by_cases h : x.1 = v
            · simp [h]
            · have hxu : x.1 ≠ u := (Finset.mem_erase.mp x.2).1
              simp [h, hxu]
          right_inv := fun y ↦ Subtype.ext <| by
            by_cases h : y.1 = u
            · simp [h]
            · have hyv : y.1 ≠ v := (Finset.mem_erase.mp y.2).1
              simp [h, hyv] }
      let σ₀ : Equiv.Perm (Fin m) := e₁.trans (swapEquiv.trans e₂.symm)
      have hM₀ := ((mem_generalizedMatchingIIFinset X V₁ V₂ E₀).mp hE₀).isMatchingComponents
      have hmatch₀ := ((generalizedMatchingII_erase_iff X hPsi4 huv E₀).mp hE₀).2
      let c₀' := (edgeSubgraph X E₀).connectedComponentMk u
      have hc₀' := hmatch₀ c₀'
      let q0' := matchingTreePath X V₁ V₂ E₀ c₀' hc₀'
      have hu_eq' : (matchingTreeVertexU X V₁ V₂ E₀ hc₀').1 = v :=
        (mem_sdiff_erase_left huv _).mp (matchingTreeVertexU_mem X V₁ V₂ E₀ hc₀')
      have hv_eq' : (matchingTreeVertexV X V₁ V₂ E₀ hc₀').1 = u :=
        (mem_sdiff_erase_right huv _).mp (matchingTreeVertexV_mem X V₁ V₂ E₀ hc₀')
      let q' : X.underlyingGraph.Walk v u := q0'.copy hu_eq' hv_eq'
      let z₀ : ℂ := (Equiv.Perm.sign σ₀ : ℂ) *
        (-1 : ℂ) ^ (q0'.length - 1) *
        omega2 ^ ((walkForwardCount X q0' : ℤ) - (walkBackwardCount X q0' : ℤ))
      have hz₀_norm : ‖z₀‖ = 1 := by
        have hs0 : ‖(Equiv.Perm.sign σ₀ : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with hs | hs <;> rw [hs] <;> simp
        have hneg : ‖(-1 : ℂ) ^ (q0'.length - 1)‖ = 1 := by simp
        have hom : ‖omega2 ^ ((walkForwardCount X q0' : ℤ) - (walkBackwardCount X q0' : ℤ))‖ =
            1 := by simp
        rw [show z₀ = (Equiv.Perm.sign σ₀ : ℂ) * (-1 : ℂ) ^ (q0'.length - 1) *
            omega2 ^ ((walkForwardCount X q0' : ℤ) - (walkBackwardCount X q0' : ℤ)) from rfl,
          norm_mul, norm_mul, hs0, hneg, hom, one_mul, one_mul]
      have hclosed : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w),
          X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) p = 1 :=
        (SimpleGraph.forall_walk_walkProd_eq_one_iff_forall_isCycle
          (adj_neg_hermitianAdjSecond_mul_swap X)).mpr fun w p hp ↦
          (walkPsiClass_eq_psi4_iff_walkProd X p).mp (hPsi4 p hp)
      have hz₀_walk :
          (-1 : ℂ) ^ (q0'.length - 1) *
            omega2 ^ ((walkForwardCount X q0' : ℤ) - (walkBackwardCount X q0' : ℤ)) =
          -(X.underlyingGraph.walkProd (fun x y ↦ -hermitianAdjSecond X x y) q') := by
        have hlen' : q'.length = q0'.length := by simp [q']
        have hf' : walkForwardCount X q' = walkForwardCount X q0' :=
          walkForwardCount_copy X q0' hu_eq' hv_eq'
        have hb' : walkBackwardCount X q' = walkBackwardCount X q0' :=
          walkBackwardCount_copy X q0' hu_eq' hv_eq'
        have hpos' : 0 < q'.length := by
          by_contra h0
          have hl : q'.length = 0 := by omega
          exact huv (Walk.eq_of_length_eq_zero hl).symm
        rw [← hlen', ← hf', ← hb']
        exact neg_one_pow_len_sub_one_mul_omega2_zpow X q' hpos'
      have hconst : ∀ E₁ ∈ GM.attach,
          let hM := ((mem_generalizedMatchingIIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
          let Tcomps := matchingTreeComps X V₁ V₂ E₁.1
          (matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ : ℂ) *
            (-1 : ℂ) ^ (∑ c ∈ Tcomps, (matchingTreePathLength X V₁ V₂ E₁.1 c - 1)) *
            omega2 ^ (∑ c ∈ Tcomps, matchingTreeArcDiff X V₁ V₂ E₁.1 c) *
            ((3 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁.1 .psi2 *
              (4 : ℂ) ^ countPsiComps X (V₁ ∩ V₂) E₁.1 .psi3) = z₀ := by
        intro E₁ _
        dsimp only
        set hM := ((mem_generalizedMatchingIIFinset X V₁ V₂ E₁.1).mp E₁.2).isMatchingComponents
        have hmatch := ((generalizedMatchingII_erase_iff X hPsi4 huv E₁.1).mp E₁.2).2
        have hsgn_eq : matchingSign X V₁ V₂ E₁.1 hM e₁ e₂ = Equiv.Perm.sign σ₀ := by
          rw [matchingSign_def]
          congr 1
          apply Equiv.ext
          intro i
          simp only [Equiv.trans_apply, σ₀, swapEquiv]
          apply congrArg e₂.symm
          apply Subtype.ext
          exact matchingVertexEquiv_erase_const X huv E₁.1 hM (e₁ i)
        let c₀ := (edgeSubgraph X E₁.1).connectedComponentMk u
        have hTcomps : matchingTreeComps X V₁ V₂ E₁.1 = {c₀} :=
          matchingTreeComps_singleton_of_erase X huv E₁.1 hmatch
        rw [hsgn_eq, hTcomps, Finset.sum_singleton, Finset.sum_singleton,
          countPsiComps_eq_zero_of_matching X V₁ V₂ E₁.1 hmatch,
          countPsiComps_eq_zero_of_matching X V₁ V₂ E₁.1 hmatch]
        simp only [pow_zero, mul_one]
        have hc₀ := hmatch c₀
        rw [matchingTreePathLength_of_isMatchingTree X V₁ V₂ E₁.1 hc₀,
          matchingTreeArcDiff_of_isMatchingTree X V₁ V₂ E₁.1 hc₀]
        let q0 := matchingTreePath X V₁ V₂ E₁.1 c₀ hc₀
        have hu_eq : (matchingTreeVertexU X V₁ V₂ E₁.1 hc₀).1 = v :=
          (mem_sdiff_erase_left huv _).mp (matchingTreeVertexU_mem X V₁ V₂ E₁.1 hc₀)
        have hv_eq : (matchingTreeVertexV X V₁ V₂ E₁.1 hc₀).1 = u :=
          (mem_sdiff_erase_right huv _).mp (matchingTreeVertexV_mem X V₁ V₂ E₁.1 hc₀)
        let q : X.underlyingGraph.Walk v u := q0.copy hu_eq hv_eq
        have hlen : q.length = q0.length := by simp [q]
        have hf : walkForwardCount X q = walkForwardCount X q0 :=
          walkForwardCount_copy X q0 hu_eq hv_eq
        have hb : walkBackwardCount X q = walkBackwardCount X q0 :=
          walkBackwardCount_copy X q0 hu_eq hv_eq
        have hpos : 0 < q.length := by
          by_contra h0
          have hl : q.length = 0 := by omega
          exact huv (Walk.eq_of_length_eq_zero hl).symm
        have hwalk_eq :
            (-1 : ℂ) ^ (q0.length - 1) *
              omega2 ^ ((walkForwardCount X q0 : ℤ) - (walkBackwardCount X q0 : ℤ)) =
            (-1 : ℂ) ^ (q0'.length - 1) *
              omega2 ^ ((walkForwardCount X q0' : ℤ) - (walkBackwardCount X q0' : ℤ)) := by
          rw [← hlen, ← hf, ← hb, neg_one_pow_len_sub_one_mul_omega2_zpow X q hpos, hz₀_walk]
          congr 1
          exact SimpleGraph.walkProd_eq_of_forall_closed_walk
            (adj_neg_hermitianAdjSecond_mul_swap X) hclosed q q'
        change (Equiv.Perm.sign σ₀ : ℂ) * (-1 : ℂ) ^ (q0.length - 1) *
            omega2 ^ ((walkForwardCount X q0 : ℤ) - (walkBackwardCount X q0 : ℤ)) = z₀
        rw [mul_assoc, hwalk_eq, ← mul_assoc]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, nsmul_eq_mul,
        norm_mul, hz₀_norm, mul_one, Complex.norm_natCast, hcard_eq]
    · have hcard0 : X.underlyingGraph.spanningTreeCount = 0 := by
        rw [← hcard_eq, Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)]
      rw [hcard0, Nat.cast_zero, norm_eq_zero]
      exact Finset.sum_eq_zero fun E₁ _ ↦ False.elim (hne ⟨E₁.1, E₁.2⟩)

/-- **Theorem 3.8 (equal-cofactor form)** (lines 529–531): when all cycles of `X` belong to `Ψ₄`,
all cofactors of `hermitianQuasiLapSecond X` share the same modulus. -/
theorem norm_cofactor_hermitianQuasiLapSecond_eq {V : Type*} [Fintype V] [DecidableEq V]
    (X : MixedGraph V) [DecidableRel X.digon.Adj] [DecidableRel X.arc]
    (hPsi4 : ∀ ⦃w : V⦄ (p : X.underlyingGraph.Walk w w), p.IsCycle → walkPsiClass X p = .psi4)
    (u₁ v₁ u₂ v₂ : V) :
    ‖(hermitianQuasiLapSecond X).cofactor u₁ v₁‖ =
      ‖(hermitianQuasiLapSecond X).cofactor u₂ v₂‖ := by
  rw [norm_cofactor_hermitianQuasiLapSecond_eq_spanningTreeCount X hPsi4 u₁ v₁,
    norm_cofactor_hermitianQuasiLapSecond_eq_spanningTreeCount X hPsi4 u₂ v₂]

end Theorems37And38

end Papers.arxiv_2207_07214
