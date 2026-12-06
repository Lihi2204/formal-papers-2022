module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shangyou Zhang, "The nodal basis of
   $C^m$-$P_{k}^{(3)}$ and $C^m$-$P_{k}^{(4)}$ finite elements on tetrahedral and 4D simplicial
   grids", arXiv:2202.05837, https://arxiv.org/abs/2202.05837. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_05837.TruncatedLattice4D
public import Papers.arxiv_2202_05837.EuclideanSubsimplex

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# Local 4D $C^m$-$P_k^{(4)}$ Finite Element, Bubble Factorization, and Unisolvency

Formalizes Section 3 local results of `main.tex`:
the 5-block 4D degree-of-freedom index type `DofIdx4D` and functional family `dof4DLM`,
exact block and total dimension counts matching `dof4Total` and `dimPoly 4 k`, the non-unisolvency
consequence of the unedited face-tetrahedron polynomial `(3.4)`, single-facet and full 4D
bubble factorization (`(3.10)`), and Theorem 3.1 (4D unisolvency) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_05837.SimplexFaceTri4D`, `SimplexFaceTet4D`, `DofIdx4D`, `dof4DLM`:
  4D sub-simplices, 5-block degree-of-freedom index type, and linear functional family.
* `Papers.arxiv_2202_05837.card_dof4D_vertex`--`card_dofIdx4D_eq_dimPoly`: exact cardinality
  matches with `dof4Vertex`--`dof4Total` and `dimPoly 4 k` for `1 ≤ m`, `16 * m + 1 ≤ k`.
* `Papers.arxiv_2202_05837.not_isUnisolvent_of_card_dof4TotalPaper`: non-unisolvency of any
  system indexed by the unedited count `dof4TotalPaper m k₁` (`m ≥ 2`, `k₁ ≥ 1`).
* `Papers.arxiv_2202_05837.facet_bubble_factor_of_dof4D_face_zero`,
  `bubble_factor_of_dof4D_boundary_zero`: single-facet and full 4D bubble factorization.
* `Papers.arxiv_2202_05837.theorem3_1_isUnisolvent_4D`, `nodalBasis4D`: 4D $C^m$-$P_k^{(4)}$
  unisolvency and dual nodal basis.

## Source correspondence

* `main.tex`: Section 3 (`(3.1)`--`(3.6)`, `(3.10)`, and Theorem 3.1, lines 410--568).

## Formalization Notes

See `Papers/arxiv_2202_05837/PolyDimFormulas.lean`.
-/

public section

namespace Papers.arxiv_2202_05837

open Filter Function Metric Set
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. 4D Sub-Simplices, Degree-of-Freedom Index Type, and Linear Functional Family -/

/-- Unordered 2-faces (face-triangles) of a 4-simplex (`3`-element subsets of `Fin 5`). -/
@[nolint defsWithUnderscore]
abbrev SimplexFaceTri4D : Type := {F : Finset (Fin 5) // F.card = 3}

/-- Unordered 3-faces (face-tetrahedra) of a 4-simplex (`4`-element subsets of `Fin 5`). -/
@[nolint defsWithUnderscore]
abbrev SimplexFaceTet4D : Type := {T : Finset (Fin 5) // T.card = 4}

private lemma card_fin5_subset (r : ℕ) :
    Fintype.card {s : Finset (Fin 5) // s.card = r} = (5 : ℕ).choose r := by
  let p := (Finset.univ : Finset (Fin 5)).powersetCard r
  have h : Fintype.card {s : Finset (Fin 5) // s.card = r} = Fintype.card p :=
    Fintype.card_congr
      { toFun := fun ⟨s, hs⟩ ↦ ⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩⟩
        invFun := fun ⟨s, hs⟩ ↦ ⟨s, (Finset.mem_powersetCard.mp hs).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [h, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem card_simplexEdge4D : Fintype.card (SimplexEdge 4) = 10 := by
  rw [card_fin5_subset 2]; decide

theorem card_simplexFaceTri4D : Fintype.card SimplexFaceTri4D = 10 := by
  rw [card_fin5_subset 3]; decide

theorem card_simplexFaceTet4D : Fintype.card SimplexFaceTet4D = 5 := by
  rw [card_fin5_subset 4]; decide

/-- Block 1: vertex jet indices (`< 8 * m + 1`) on the 5 vertices of a 4-simplex. -/
@[nolint defsWithUnderscore]
abbrev DofIdx4DVertex (m : ℕ) : Type := Fin 5 × VertexJetMulti 4 (8 * m + 1)

/-- Block 2: edge normal jet indices (`< 4 * m + 1`) on the 10 edges of a 4-simplex. -/
@[nolint defsWithUnderscore]
abbrev DofIdx4DEdge (m k : ℕ) : Type :=
  Σ (_e : SimplexEdge 4) (j' : Fin (4 * m + 1)),
    SimplexBaryIndex 2 j' × EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))

/-- Block 3: face-triangle normal jet indices (`< 2 * m + 1`) on the 10 face-triangles. -/
@[nolint defsWithUnderscore]
abbrev DofIdx4DFaceTri (m k : ℕ) : Type :=
  SimplexFaceTri4D × Σ (i : Fin (2 * m + 1)),
    SimplexBaryIndex 1 i.1 × TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)

/-- Block 4: face-tetrahedron normal jet indices (`≤ m`) on the 5 face-tetrahedra. -/
@[nolint defsWithUnderscore]
abbrev DofIdx4DFaceTet (m k : ℕ) : Type :=
  SimplexFaceTet4D × Σ (i : Fin (m + 1)),
    TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)

/-- Block 5: interior 4-simplex value indices. -/
@[nolint defsWithUnderscore]
abbrev DofIdx4DSimplex (m k : ℕ) : Type :=
  TruncSet4D (k - 5 * m - 5) (4 * m - 3) (m - 2)

/-- Disjoint union of all 5 blocks of 4D $C^m$-$P_k^{(4)}$ degrees of freedom. -/
@[nolint defsWithUnderscore]
abbrev DofIdx4D (m k : ℕ) : Type :=
  DofIdx4DVertex m ⊕ DofIdx4DEdge m k ⊕ DofIdx4DFaceTri m k ⊕
    DofIdx4DFaceTet m k ⊕ DofIdx4DSimplex m k

/-- Linear projection from all functions `EuclideanSpace ℝ (Fin 4) → ℝ` onto
`smoothFunSubmodule (EuclideanSpace ℝ (Fin 4))`, acting as identity on smooth functions. -/
@[nolint defsWithUnderscore]
noncomputable def smoothFunProj4D :
    (EuclideanSpace ℝ (Fin 4) → ℝ) →ₗ[ℝ] smoothFunSubmodule (EuclideanSpace ℝ (Fin 4)) :=
  (smoothFunSubmodule (EuclideanSpace ℝ (Fin 4))).projectionOnto _
    (Submodule.exists_isCompl (smoothFunSubmodule (EuclideanSpace ℝ (Fin 4)))).choose_spec

theorem smoothFunProj4D_of_mem {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : f ∈ smoothFunSubmodule (EuclideanSpace ℝ (Fin 4))) :
    smoothFunProj4D f = ⟨f, hf⟩ :=
  (smoothFunSubmodule (EuclideanSpace ℝ (Fin 4))).projectionOnto_apply_left _ ⟨f, hf⟩

/-- Extension of `dirJetLM x vs` to all functions `EuclideanSpace ℝ (Fin 4) → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def extDirJetLM4D (x : EuclideanSpace ℝ (Fin 4))
    (vs : List (EuclideanSpace ℝ (Fin 4))) : (EuclideanSpace ℝ (Fin 4) → ℝ) →ₗ[ℝ] ℝ :=
  (dirJetLM x vs).comp smoothFunProj4D

theorem extDirJetLM4D_def (x : EuclideanSpace ℝ (Fin 4))
    (vs : List (EuclideanSpace ℝ (Fin 4))) :
    extDirJetLM4D x vs = (dirJetLM x vs).comp smoothFunProj4D := by rfl

@[simp, grind =]
theorem extDirJetLM4D_apply_of_contDiff (x : EuclideanSpace ℝ (Fin 4))
    (vs : List (EuclideanSpace ℝ (Fin 4))) {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    extDirJetLM4D x vs f = TauCeti.iteratedFDerivAlong ℝ vs f x := by
  rw [extDirJetLM4D_def, LinearMap.comp_apply,
    smoothFunProj4D_of_mem (mem_smoothFunSubmodule_iff.mpr hf), dirJetLM_apply]

theorem extDirJetLM4D_apply_of_mem_polyFunSubmodule (x : EuclideanSpace ℝ (Fin 4))
    (vs : List (EuclideanSpace ℝ (Fin 4))) {k : ℕ} {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k) :
    extDirJetLM4D x vs f = TauCeti.iteratedFDerivAlong ℝ vs f x :=
  extDirJetLM4D_apply_of_contDiff x vs (contDiff_of_mem_polyFunSubmodule hf ∞)

/-- Evaluation node of a 4D degree of freedom `idx : DofIdx4D m k` on `S`. -/
@[nolint defsWithUnderscore]
noncomputable def dof4DNode (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    (m k : ℕ) : DofIdx4D m k → EuclideanSpace ℝ (Fin 4)
  | Sum.inl ⟨v, _⟩ => S.points v
  | Sum.inr (Sum.inl ⟨e, j', _, a⟩) =>
      baryPoint (S.face e.2) (edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j')) a.1)
  | Sum.inr (Sum.inr (Sum.inl ⟨F, i, _, a⟩)) =>
      baryPoint (S.face F.2) (truncWeights2D (k - 12 * m - 3 + 2 * i) (i - 1) a.1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨T, i, a⟩))) =>
      baryPoint (S.face T.2)
        (truncWeights3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1) a.1)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
      baryPoint S (truncWeights4D (k - 5 * m - 5) (4 * m - 3) (m - 2) b.1)

/-- Differentiation direction list of a 4D degree of freedom `idx : DofIdx4D m k` on `S`. -/
@[nolint defsWithUnderscore]
noncomputable def dof4DDirs (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    (m k : ℕ) : DofIdx4D m k → List (EuclideanSpace ℝ (Fin 4))
  | Sum.inl ⟨_, α⟩ => axisDirList (EuclideanSpace.basisFun (Fin 4) ℝ) α.1
  | Sum.inr (Sum.inl ⟨e, _, β, _⟩) =>
      axisDirList (subsimplexNormalBasis 4 3 (S.points '' (e.1 : Set (Fin 5)))) β.1
  | Sum.inr (Sum.inr (Sum.inl ⟨F, _, β, _⟩)) =>
      axisDirList (subsimplexNormalBasis 4 2 (S.points '' (F.1 : Set (Fin 5)))) β.1
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨T, i, _⟩))) =>
      List.replicate i.1 (subsimplexNormalBasis 4 1 (S.points '' (T.1 : Set (Fin 5))) 0)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr _))) => []

@[simp]
theorem dof4DNode_vertex (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (v : Fin 5) (α : VertexJetMulti 4 (8 * m + 1)) :
    dof4DNode S m k (Sum.inl ⟨v, α⟩) = S.points v := by rfl

@[simp]
theorem dof4DNode_edge (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (e : SimplexEdge 4) (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
    (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))) :
    dof4DNode S m k (Sum.inr (Sum.inl ⟨e, j', β, a⟩)) =
      baryPoint (S.face e.2)
        (edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j')) a.1) := by rfl

@[simp]
theorem dof4DNode_faceTri (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (F : SimplexFaceTri4D) (i : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 i.1)
    (a : TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)) :
    dof4DNode S m k (Sum.inr (Sum.inr (Sum.inl ⟨F, i, β, a⟩))) =
      baryPoint (S.face F.2) (truncWeights2D (k - 12 * m - 3 + 2 * i) (i - 1) a.1) := by rfl

@[simp]
theorem dof4DNode_faceTet (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (T : SimplexFaceTet4D) (i : Fin (m + 1))
    (a : TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)) :
    dof4DNode S m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨T, i, a⟩)))) =
      baryPoint (S.face T.2)
        (truncWeights3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1) a.1) := by rfl

@[simp]
theorem dof4DNode_simplex (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (b : TruncSet4D (k - 5 * m - 5) (4 * m - 3) (m - 2)) :
    dof4DNode S m k (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))) =
      baryPoint S (truncWeights4D (k - 5 * m - 5) (4 * m - 3) (m - 2) b.1) := by rfl

@[simp]
theorem dof4DDirs_vertex (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (v : Fin 5) (α : VertexJetMulti 4 (8 * m + 1)) :
    dof4DDirs S m k (Sum.inl ⟨v, α⟩) =
      axisDirList (EuclideanSpace.basisFun (Fin 4) ℝ) α.1 := by rfl

@[simp]
theorem dof4DDirs_edge (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (e : SimplexEdge 4) (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
    (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))) :
    dof4DDirs S m k (Sum.inr (Sum.inl ⟨e, j', β, a⟩)) =
      axisDirList (subsimplexNormalBasis 4 3 (S.points '' (e.1 : Set (Fin 5)))) β.1 := by rfl

@[simp]
theorem dof4DDirs_faceTri (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (F : SimplexFaceTri4D) (i : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 i.1)
    (a : TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)) :
    dof4DDirs S m k (Sum.inr (Sum.inr (Sum.inl ⟨F, i, β, a⟩))) =
      axisDirList (subsimplexNormalBasis 4 2 (S.points '' (F.1 : Set (Fin 5)))) β.1 := by rfl

@[simp]
theorem dof4DDirs_faceTet (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (T : SimplexFaceTet4D) (i : Fin (m + 1))
    (a : TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)) :
    dof4DDirs S m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨T, i, a⟩)))) =
      List.replicate i.1 (subsimplexNormalBasis 4 1 (S.points '' (T.1 : Set (Fin 5))) 0) := by
  rfl

@[simp]
theorem dof4DDirs_simplex (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (b : TruncSet4D (k - 5 * m - 5) (4 * m - 3) (m - 2)) :
    dof4DDirs S m k (Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))) = [] := by rfl

/-- Local 4D $C^m$-$P_k^{(4)}$ degree-of-freedom linear functional family on `S`. -/
@[nolint defsWithUnderscore]
noncomputable def dof4DLM (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ) :
    DofIdx4D m k → ((EuclideanSpace ℝ (Fin 4) → ℝ) →ₗ[ℝ] ℝ) :=
  fun idx ↦ extDirJetLM4D (dof4DNode S m k idx) (dof4DDirs S m k idx)

theorem dof4DLM_def (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) (m k : ℕ)
    (idx : DofIdx4D m k) :
    dof4DLM S m k idx = extDirJetLM4D (dof4DNode S m k idx) (dof4DDirs S m k idx) := by rfl

@[simp, grind =]
theorem dof4DLM_apply_of_contDiff (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    (m k : ℕ) (idx : DofIdx4D m k) {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : ContDiff ℝ (∞ : ℕ∞ω) f) :
    dof4DLM S m k idx f =
      TauCeti.iteratedFDerivAlong ℝ (dof4DDirs S m k idx) f (dof4DNode S m k idx) := by
  rw [dof4DLM_def, extDirJetLM4D_apply_of_contDiff _ _ hf]

theorem dof4DLM_apply_of_mem_polyFunSubmodule (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    (m k : ℕ) (idx : DofIdx4D m k) {f : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hf : f ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k) :
    dof4DLM S m k idx f =
      TauCeti.iteratedFDerivAlong ℝ (dof4DDirs S m k idx) f (dof4DNode S m k idx) :=
  dof4DLM_apply_of_contDiff S m k idx (contDiff_of_mem_polyFunSubmodule hf ∞)

/-! ### 2. Exact Block Counts (`(3.1)`--`(3.6)`) and Erratum Consequence -/

theorem card_dof4D_vertex (m : ℕ) :
    Fintype.card (DofIdx4DVertex m) = 5 * dof4Vertex m := by
  rw [Fintype.card_prod, Fintype.card_fin, card_vertexJetMulti]
  have h1 : dimPoly 4 (((8 * m + 1 : ℕ) : ℤ) - 1) = (4 + 8 * m).choose (8 * m) := by
    rw [show ((8 * m + 1 : ℕ) : ℤ) - 1 = ((8 * m : ℕ) : ℤ) by push_cast; ring, dimPoly_natCast]
  rw [h1, dof4Vertex_def,
    show (8 * (m : ℤ)) = ((8 * m : ℕ) : ℤ) by push_cast; ring, dimPoly_natCast]

theorem card_dof4D_edge {m k : ℕ} (hk : 16 * m + 1 ≤ k) :
    Fintype.card (DofIdx4DEdge m k) = 10 * dof4Edge m k := by
  have hcard : ∀ (_e : SimplexEdge 4),
      Fintype.card (Σ (j' : Fin (4 * m + 1)),
        SimplexBaryIndex 2 j' × EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))) =
      ∑ j' : Fin (4 * m + 1), dimPoly 2 j'.1 * Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1) := by
    intro _e
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Fintype.card_prod, card_simplexBaryIndex, card_edgeInteriorIdx]
  rw [Fintype.card_sigma, Finset.sum_congr rfl fun e _ ↦ hcard e]
  rw [Finset.sum_const, Finset.card_univ, card_simplexEdge4D, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun i ↦ dimPoly 2 i * Int.toNat ((k : ℤ) - 16 * m - 1 + i)),
    dof4Edge_eq_of_le hk]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hnat : Int.toNat ((k : ℤ) - 16 * m - 1 + i) = k - 16 * m - 1 + i := by
    have := Int.toNat_of_nonneg (by omega : 0 ≤ (k : ℤ) - 16 * m - 1 + i)
    omega
  rw [hnat, mul_comm]

theorem card_dof4D_faceTri {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    Fintype.card (DofIdx4DFaceTri m k) = 10 * dof4FaceTriNat m k := by
  have hfiber : ∀ i ∈ Finset.range (2 * m + 1),
      (Fintype.card (SimplexBaryIndex 1 i × TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)) : ℤ) =
        (dimPoly 1 i : ℤ) * dimPoly 2 ((k : ℤ) - 12 * m - 3 + 2 * i) -
          3 * dimPoly 1 i * dimPoly 2 ((i : ℤ) - 2) := fun i _ ↦ by
    rw [Fintype.card_prod, card_simplexBaryIndex]
    have h2c : 2 * (i - 1) ≤ (k - 12 * m - 3 + 2 * i) + 1 := by omega
    have hadd := card_truncSet2D_add_jetIdx h2c
    have hjet : Fintype.card (SimplexJetIdx 2 (k - 12 * m - 3 + 2 * i) (i - 1) 0) =
        3 * dimPoly 2 (((i - 1 : ℕ) : ℤ) - 1) := by
      rw [card_simplexJetIdx]; simp
    have hdim2 : dimPoly 2 (((i - 1 : ℕ) : ℤ) - 1) = dimPoly 2 ((i : ℤ) - 2) := by
      rcases i with _ | i
      · simp
      · congr 1; omega
    have hdimd : dimPoly 2 ((k - 12 * m - 3 + 2 * i : ℕ) : ℤ) =
        dimPoly 2 ((k : ℤ) - 12 * m - 3 + 2 * i) := by
      congr 2; omega
    rw [hjet, hdim2] at hadd
    have hz : (Fintype.card (TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)) : ℤ) =
        dimPoly 2 ((k : ℤ) - 12 * m - 3 + 2 * i) - 3 * dimPoly 2 ((i : ℤ) - 2) := by
      have hadd_z := congrArg (Nat.cast : ℕ → ℤ) hadd
      rw [Nat.cast_add, Nat.cast_mul, hdimd] at hadd_z
      linarith
    push_cast; rw [hz]; ring
  have hsum : (Fintype.card (DofIdx4DFaceTri m k) : ℤ) = 10 * dof4FaceTri m k := by
    rw [Fintype.card_prod, card_simplexFaceTri4D, Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun i ↦
        Fintype.card (SimplexBaryIndex 1 i × TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1))),
      Nat.cast_mul, Nat.cast_sum, dof4FaceTri_def]
    congr 1; exact Finset.sum_congr rfl hfiber
  exact_mod_cast (by rwa [dof4FaceTriNat_cast hk] :
    (Fintype.card (DofIdx4DFaceTri m k) : ℤ) = 10 * (dof4FaceTriNat m k : ℤ))

private lemma card_dof4D_faceTet_fiber {m k i : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    (hi : i ≤ m) :
    (Fintype.card (TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)) : ℤ) =
      (dimPoly 3 ((k : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
        4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ) -
        6 * ∑ j ∈ Finset.Icc 2 i,
          ((i : ℤ) - j + 1) * (4 * m + 2 - j + ((k : ℤ) - 16 * m - 1)) := by
  let d := k - 8 * m - 4 + 3 * i
  let c := 2 * m + 2 * i - 2
  let w := i - 1
  have hcd : 2 * c ≤ d + 1 := by dsimp [d, c]; omega
  have hcw : 2 * w ≤ c + 1 := by dsimp [c, w]; omega
  have hadd := card_truncSet3D_add_jetIdx hcd hcw
  have hjet := card_simplexJetIdx 3 d c w
  have hc_eq : ((c : ℤ) - 1) = 2 * (m : ℤ) + 2 * i - 3 := by dsimp [c]; omega
  have hd_eq : (d : ℤ) = (k : ℤ) - 8 * m - 4 + 3 * i := by dsimp [d]; omega
  have hwedge : (∑ j' ∈ Finset.range w,
        (dimPoly 1 j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ)) =
      ∑ j ∈ Finset.Icc 2 i, ((i : ℤ) - j + 1) * (4 * m + 2 - j + ((k : ℤ) - 16 * m - 1)) := by
    by_cases hi2 : 2 ≤ i
    · refine Finset.sum_bij (fun j' _ ↦ i - j') (fun j' hj' ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun j hj ↦ ?_) (fun j' hj' ↦ ?_)
      · rw [Finset.mem_range] at hj'; rw [Finset.mem_Icc]; dsimp [w] at hj'; omega
      · rw [Finset.mem_range] at ha hb; dsimp [w] at ha hb; omega
      · rw [Finset.mem_Icc] at hj
        exact ⟨i - j, Finset.mem_range.mpr (by dsimp [w]; omega), by omega⟩
      · rw [Finset.mem_range] at hj'; dsimp [w] at hj'
        have h1 : (dimPoly 1 j' : ℤ) = (i : ℤ) - ((i - j' : ℕ) : ℤ) + 1 := by
          rw [dimPoly_one_nat]; push_cast [Nat.cast_sub (by omega : j' ≤ i)]; ring
        have hnn : 0 ≤ (d : ℤ) - 2 * c + 1 + j' := by dsimp [d, c]; omega
        have h2 : (Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ) =
            4 * m + 2 - ((i - j' : ℕ) : ℤ) + ((k : ℤ) - 16 * m - 1) := by
          rw [Int.toNat_of_nonneg hnn]
          dsimp [d, c]; push_cast [Nat.cast_sub (by omega : j' ≤ i)]; omega
        rw [h1, h2]
    · have hw0 : w = 0 := by dsimp [w]; omega
      have hicc : Finset.Icc 2 i = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hw0, Finset.range_zero, Finset.sum_empty, hicc, Finset.sum_empty]
  have hdim_d : dimPoly 3 (d : ℤ) = dimPoly 3 ((k : ℤ) - 8 * m - 4 + 3 * i) := by rw [hd_eq]
  rw [hjet, hc_eq, show (4 : ℕ).choose 2 = 6 by decide] at hadd
  have hadd_z := congrArg (Nat.cast : ℕ → ℤ) hadd
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum,
    show ((3 - 2 : ℕ) : ℕ) = 1 from rfl] at hadd_z
  change _ + (4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ) +
    6 * ∑ j' ∈ Finset.range w, (dimPoly 1 j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ)) =
    (dimPoly 3 (d : ℤ) : ℤ) at hadd_z
  linarith [congrArg (Nat.cast : ℕ → ℤ) hdim_d]

theorem card_dof4D_faceTet {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    Fintype.card (DofIdx4DFaceTet m k) = 5 * dof4FaceTetNat m k := by
  have hsum : (Fintype.card (DofIdx4DFaceTet m k) : ℤ) = 5 * dof4FaceTet m k := by
    rw [Fintype.card_prod, card_simplexFaceTet4D, Fintype.card_sigma,
      Fin.sum_univ_eq_sum_range (fun i ↦
        Fintype.card (TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1))),
      Nat.cast_mul, Nat.cast_sum, dof4FaceTet_def]
    congr 1
    have hsplit : ∑ i ∈ Finset.range (m + 1),
          (Fintype.card (TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)) : ℤ) =
        (∑ i ∈ Finset.range (m + 1),
          ((dimPoly 3 ((k : ℤ) - 8 * m - 4 + 3 * i) : ℤ) -
            4 * (dimPoly 3 (2 * (m : ℤ) + 2 * i - 3) : ℤ))) -
          6 * ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc 2 i,
            ((i : ℤ) - j + 1) * (4 * m + 2 - j + ((k : ℤ) - 16 * m - 1)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact card_dof4D_faceTet_fiber hm hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    have hrange : Finset.range (m + 1) = insert 0 (insert 1 (Finset.Icc 2 m)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hwedge_eq : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.Icc 2 i,
          ((i : ℤ) - j + 1) * (4 * m + 2 - j + ((k : ℤ) - 16 * m - 1)) =
        ∑ i ∈ Finset.Icc 2 m, ∑ j ∈ Finset.Icc 2 i,
          ((i : ℤ) - j + 1) * (4 * m + 2 - j + ((k : ℤ) - 16 * m - 1)) := by
      rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have h0 : Finset.Icc 2 0 = ∅ := Finset.Icc_eq_empty (by omega)
      have h1 : Finset.Icc 2 1 = ∅ := Finset.Icc_eq_empty (by omega)
      rw [h0, h1, Finset.sum_empty, Finset.sum_empty, zero_add, zero_add]
    rw [hsplit, hwedge_eq]
  exact_mod_cast (by rwa [dof4FaceTetNat_cast hk] :
    (Fintype.card (DofIdx4DFaceTet m k) : ℤ) = 5 * (dof4FaceTetNat m k : ℤ))

theorem card_dof4D_simplex {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    Fintype.card (DofIdx4DSimplex m k) = dof4SimplexNat m k := by
  let d := k - 5 * m - 5
  let c := 4 * m - 3
  let w := m - 2
  have hcd : 2 * c ≤ d + 1 := by dsimp [d, c]; omega
  have hcw : 2 * w ≤ c + 1 := by dsimp [c, w]; omega
  have hadd := card_truncSet4D_add_jetIdx hcd hcw
  have hjet := card_simplexJetIdx 4 d c w
  have hc_eq : ((c : ℤ) - 1) = 4 * (m : ℤ) - 4 := by dsimp [c]; omega
  have hd_eq : (d : ℤ) = (k : ℤ) - 5 * m - 5 := by dsimp [d]; omega
  have hwedge : (∑ j' ∈ Finset.range w,
        (dimPoly 2 j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ)) =
      ∑ i ∈ Finset.Icc 3 m,
        (dimPoly 2 ((m : ℤ) - i) : ℤ) * (4 * m + ((k : ℤ) - 16 * m - 1) - i + 3) := by
    by_cases hm3 : 3 ≤ m
    · refine Finset.sum_bij (fun j' _ ↦ m - j') (fun j' hj' ↦ ?_) (fun a ha b hb hab ↦ ?_)
        (fun i hi ↦ ?_) (fun j' hj' ↦ ?_)
      · rw [Finset.mem_range] at hj'; rw [Finset.mem_Icc]; dsimp [w] at hj'; omega
      · rw [Finset.mem_range] at ha hb; dsimp [w] at ha hb; omega
      · rw [Finset.mem_Icc] at hi
        exact ⟨m - i, Finset.mem_range.mpr (by dsimp [w]; omega), by omega⟩
      · rw [Finset.mem_range] at hj'; dsimp [w] at hj'
        have h1 : (dimPoly 2 (j' : ℕ) : ℤ) = dimPoly 2 ((m : ℤ) - ((m - j' : ℕ) : ℤ)) := by
          congr 2; push_cast [Nat.cast_sub (by omega : j' ≤ m)]; ring
        have hnn : 0 ≤ (d : ℤ) - 2 * c + 1 + j' := by dsimp [d, c]; omega
        have h2 : (Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ) =
            4 * m + ((k : ℤ) - 16 * m - 1) - ((m - j' : ℕ) : ℤ) + 3 := by
          rw [Int.toNat_of_nonneg hnn]
          dsimp [d, c]; push_cast [Nat.cast_sub (by omega : j' ≤ m)]; omega
        rw [h1, h2]
    · have hw0 : w = 0 := by dsimp [w]; omega
      have hicc : Finset.Icc 3 m = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hw0, Finset.range_zero, Finset.sum_empty, hicc, Finset.sum_empty]
  have hdim_d : dimPoly 4 (d : ℤ) = dimPoly 4 ((k : ℤ) - 5 * m - 5) := by rw [hd_eq]
  rw [hjet, hc_eq, show (5 : ℕ).choose 2 = 10 by decide] at hadd
  have hadd_z := congrArg (Nat.cast : ℕ → ℤ) hadd
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum,
    show ((4 - 2 : ℕ) : ℕ) = 2 from rfl] at hadd_z
  change (Fintype.card (DofIdx4DSimplex m k) : ℤ) + (5 * (dimPoly 4 (4 * (m : ℤ) - 4) : ℤ) +
    10 * ∑ j' ∈ Finset.range w, (dimPoly 2 j' * Int.toNat ((d : ℤ) - 2 * c + 1 + j') : ℤ)) =
    (dimPoly 4 (d : ℤ) : ℤ) at hadd_z
  have hz : (Fintype.card (DofIdx4DSimplex m k) : ℤ) = dof4Simplex m k := by
    rw [dof4Simplex_def, ← hwedge]
    linarith [congrArg (Nat.cast : ℕ → ℤ) hdim_d]
  exact_mod_cast (by rwa [dof4SimplexNat_cast hk] :
    (Fintype.card (DofIdx4DSimplex m k) : ℤ) = (dof4SimplexNat m k : ℤ))

theorem card_dofIdx4D_eq_dof4Total {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    Fintype.card (DofIdx4D m k) = dof4Total m k := by
  simp only [Fintype.card_sum, card_dof4D_vertex m, card_dof4D_edge hk,
    card_dof4D_faceTri hm hk, card_dof4D_faceTet hm hk, card_dof4D_simplex hm hk, dof4Total_def]
  ring

theorem card_dofIdx4D_eq_dimPoly {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    Fintype.card (DofIdx4D m k) = dimPoly 4 k :=
  (card_dofIdx4D_eq_dof4Total hm hk).trans (dof4Total_eq_dimPoly hk)

/-- **Erratum link**: no linear functional family indexed by the unedited count
`dof4TotalPaper m k₁` can be unisolvent on `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4))
(16 * m + 1 + k₁)` when `2 ≤ m` and `1 ≤ k₁`. -/
theorem not_isUnisolvent_of_card_dof4TotalPaper {m k₁ : ℕ} (hm : 2 ≤ m) (hk₁ : 1 ≤ k₁)
    (σ : Fin (dof4TotalPaper m k₁).toNat → ((EuclideanSpace ℝ (Fin 4) → ℝ) →ₗ[ℝ] ℝ)) :
    ¬ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) (16 * m + 1 + k₁)).IsUnisolvent σ := by
  intro huni
  have hfin := huni.finrank_eq
  rw [finrank_polyFunSubmodule_eq_dimPoly, Fintype.card_fin] at hfin
  have hlt := dimPoly_lt_dof4TotalPaper hm hk₁
  have hcast : (dimPoly 4 (16 * (m : ℤ) + 1 + k₁) : ℤ) = dof4TotalPaper m k₁ := by
    have hfin' : (dimPoly 4 ((16 * m + 1 + k₁ : ℕ) : ℤ) : ℤ) = (dof4TotalPaper m k₁).toNat := by
      exact congrArg Nat.cast hfin
    rw [show ((16 * m + 1 + k₁ : ℕ) : ℤ) = 16 * (m : ℤ) + 1 + k₁ by push_cast; ring] at hfin'
    rw [hfin', Int.ofNat_toNat, max_eq_left (by omega)]
  omega

/-! ### 3. Single-Facet Bubble Factorization, Full Bubble, and Theorem 3.1 (4D Unisolvency) -/

private lemma baryCoord_refAffineEquiv4D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} (K : Affine.Simplex ℝ E d) (hdim : Module.finrank ℝ E = d)
    (i : Fin (d + 1)) (y : Fin d → ℝ) :
    baryCoord K hdim i (K.refAffineEquiv hdim y) =
      baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i y := by
  let w : Fin (d + 1) → ℝ := fun j ↦ baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) j y
  have hw : ∑ j : Fin (d + 1), w j = 1 := sum_baryCoord (stdSimplex d) _ y
  have hy : y = baryPoint (stdSimplex d) w := by
    rw [baryPoint_def]
    exact (affineCombination_baryCoord_eq_self (stdSimplex d) (Module.finrank_fin_fun ℝ) y).symm
  conv_lhs => rw [hy, refAffineEquiv_baryPoint K hdim hw, baryCoord_baryPoint K hdim hw i]

private lemma baryCoord_linear_refAffineEquiv4D {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (K : Affine.Simplex ℝ E d)
    (hdim : Module.finrank ℝ E = d) (i : Fin (d + 1)) (v : E) :
    (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i).linear
        ((K.refAffineEquiv hdim).linear.symm v) =
      (baryCoord K hdim i).linear v := by
  let A := K.refAffineEquiv hdim
  have h0 : A (A.linear.symm v) = v +ᵥ A 0 := by
    have hmap := A.map_vadd 0 (A.linear.symm v)
    rw [vadd_eq_add, add_zero, A.linear.apply_symm_apply] at hmap
    exact hmap
  have h1 := congrArg (baryCoord K hdim i) h0
  rw [baryCoord_refAffineEquiv4D, vadd_eq_add] at h1
  have hl := (baryCoord (stdSimplex d) (Module.finrank_fin_fun ℝ) i).map_vadd 0 (A.linear.symm v)
  have hr := (baryCoord K hdim i).map_vadd (A 0) v
  rw [vadd_eq_add, add_zero, vadd_eq_add] at hl
  rw [vadd_eq_add, vadd_eq_add] at hr
  have hzero := baryCoord_refAffineEquiv4D K hdim i 0
  linarith

private lemma baryCoord_simplexParamMap_face4D {n m' : ℕ} {F : Finset (Fin (n + 1))}
    (hF : F.card = m' + 1) (j : Fin (m' + 1)) (y : Fin m' → ℝ) :
    baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) (F.orderEmbOfFin hF j)
        (simplexParamMap ((stdSimplex n).face hF) y) =
      baryCoord (stdSimplex m') (Module.finrank_fin_fun ℝ) j y := by
  let u : Fin (m' + 1) → ℝ := fun i ↦ baryCoord (stdSimplex m') (Module.finrank_fin_fun ℝ) i y
  have hu : ∑ i : Fin (m' + 1), u i = 1 := sum_baryCoord (stdSimplex m') _ y
  have hy : y = baryPoint (stdSimplex m') u := by
    rw [baryPoint_def]
    exact (affineCombination_baryCoord_eq_self (stdSimplex m') (Module.finrank_fin_fun ℝ) y).symm
  rw [hy, simplexParamMap_baryPoint _ hu, baryPoint_face_eq (stdSimplex n) hF hu]
  have hw : ∑ v : Fin (n + 1),
      (if hv : v ∈ F then u ((F.orderIsoOfFin hF).symm ⟨v, hv⟩) else 0) = 1 := by
    calc ∑ v : Fin (n + 1), (if hv : v ∈ F then u ((F.orderIsoOfFin hF).symm ⟨v, hv⟩) else 0)
        = ∑ v ∈ F, (if hv : v ∈ F then u ((F.orderIsoOfFin hF).symm ⟨v, hv⟩) else 0) :=
          (Finset.sum_subset (Finset.subset_univ F) fun v _ hv ↦ by simp [hv]).symm
      _ = ∑ i : Fin (m' + 1), u i :=
          (Finset.sum_bij (fun i _ ↦ F.orderEmbOfFin hF i)
            (fun i _ ↦ Finset.orderEmbOfFin_mem F hF i)
            (fun _ _ _ _ h ↦ (F.orderEmbOfFin hF).injective h)
            (fun v hv ↦ ⟨(F.orderIsoOfFin hF).symm ⟨v, hv⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F.orderIsoOfFin hF).apply_symm_apply ⟨v, hv⟩)⟩)
            (fun i _ ↦ by
              have hi : F.orderEmbOfFin hF i ∈ F := Finset.orderEmbOfFin_mem F hF i
              have hiso : (F.orderIsoOfFin hF).symm ⟨F.orderEmbOfFin hF i, hi⟩ = i :=
                (F.orderIsoOfFin hF).symm_apply_apply i
              rw [dite_eq_left hi, hiso])).symm
      _ = 1 := hu
  rw [baryCoord_baryPoint (stdSimplex n) _ hw (F.orderEmbOfFin hF j)]
  have hj : F.orderEmbOfFin hF j ∈ F := Finset.orderEmbOfFin_mem F hF j
  rw [dite_eq_left hj]
  have hiso : (F.orderIsoOfFin hF).symm ⟨F.orderEmbOfFin hF j, hj⟩ = j :=
    (F.orderIsoOfFin hF).symm_apply_apply j
  change u _ = baryCoord (stdSimplex m') _ j (baryPoint (stdSimplex m') u)
  rw [hiso, baryCoord_baryPoint (stdSimplex m') _ hu j]

private lemma simplexParamMap_face_stdSimplex_pts4D {n m' : ℕ} {F : Finset (Fin (n + 1))}
    (hF : F.card = m' + 1) (j : Fin (m' + 1)) :
    simplexParamMap ((stdSimplex n).face hF) (stdSimplexPts m' j) =
      stdSimplexPts n (F.orderEmbOfFin hF j) := by
  cases j using Fin.lastCases with
  | last =>
    rw [stdSimplexPts_last, simplexParamMap_apply, Affine.Simplex.face_points, stdSimplex_points]
    simp
  | cast t =>
    rw [stdSimplexPts_castSucc, simplexParamMap_apply]
    simp only [Affine.Simplex.face_points, stdSimplex_points, Pi.single_apply, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    abel

private lemma baryCoord_faceOpposite_simplexParamMap4D {n m' : ℕ}
    (v : Fin (n + 1)) {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1) (hFv : v ∉ F)
    (y : Fin m' → ℝ) :
    baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) v
      (simplexParamMap ((stdSimplex n).face hF) y) = 0 := by
  let B := simplexParamMap ((stdSimplex n).face hF)
  have h0 : baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) v (B 0) = 0 := by
    rw [← stdSimplexPts_last m', simplexParamMap_face_stdSimplex_pts4D hF, ← stdSimplex_points n,
      baryCoord_apply_vertex]
    exact ite_eq_right_iff.mpr fun h ↦ (hFv (h ▸ Finset.orderEmbOfFin_mem F hF (Fin.last m'))).elim
  have hlin : ∀ w : Fin m' → ℝ,
      (baryCoord (stdSimplex n) (Module.finrank_fin_fun ℝ) v).linear (B.contLinear w) = 0 := by
    intro w
    have hmap : B.contLinear w =
        ∑ j : Fin m', w j • (stdSimplexPts n (F.orderEmbOfFin hF (Fin.castSucc j)) -
          stdSimplexPts n (F.orderEmbOfFin hF (Fin.last m'))) := by
      have hw : B w - B 0 = B.contLinear w := by
        have hv := B.toAffineMap.map_vadd 0 w
        rw [vadd_eq_add, add_zero, vadd_eq_add] at hv
        exact sub_eq_iff_eq_add.mpr hv
      rw [← hw]
      simp only [B, simplexParamMap_apply, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
        add_zero, add_sub_cancel_left, Affine.Simplex.face_points, stdSimplex_points]
    rw [hmap, map_sum]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, ← vsub_eq_sub, AffineMap.linear_apply_vsub, ← stdSimplex_points n]
    have hne1 : v ≠ F.orderEmbOfFin hF (Fin.castSucc j) :=
      fun h ↦ hFv (h ▸ Finset.orderEmbOfFin_mem F hF _)
    have hne2 : v ≠ F.orderEmbOfFin hF (Fin.last m') :=
      fun h ↦ hFv (h ▸ Finset.orderEmbOfFin_mem F hF _)
    simp [vsub_eq_sub, baryCoord_apply_vertex, hne1, hne2]
  have hvadd : B y = B.contLinear y +ᵥ B 0 := by
    change B.toAffineMap y = B.toAffineMap.linear y +ᵥ B.toAffineMap 0
    rw [← B.toAffineMap.map_vadd 0 y, vadd_eq_add, add_zero]
  rw [hvadd, AffineMap.map_vadd, hlin y, h0, vadd_eq_add, add_zero]

private lemma orderEmbOfFin_map4D {n m' k' : ℕ} {F : Finset (Fin (n + 1))} (hF : F.card = m' + 1)
    {s : Finset (Fin (m' + 1))} (hs : s.card = k')
    (hmap : (s.map (F.orderEmbOfFin hF).toEmbedding).card = k') (i : Fin k') :
    (s.map (F.orderEmbOfFin hF).toEmbedding).orderEmbOfFin hmap i =
      F.orderEmbOfFin hF (s.orderEmbOfFin hs i) := by
  let φ : Fin k' ↪o Fin (n + 1) := (s.orderEmbOfFin hs).trans (F.orderEmbOfFin hF)
  have hmem : ∀ t : Fin k', φ t ∈ s.map (F.orderEmbOfFin hF).toEmbedding := fun t ↦
    Finset.mem_map.mpr ⟨s.orderEmbOfFin hs t, Finset.orderEmbOfFin_mem s hs t, rfl⟩
  exact (DFunLike.congr_fun (Finset.orderEmbOfFin_unique' hmap hmem) i).symm

private lemma baryPoint_nested_face4D {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Affine.Simplex ℝ E 4) (hdim : Module.finrank ℝ E = 4)
    {T : Finset (Fin 5)} (hT : T.card = 4) {F_T : Finset (Fin 4)} (hF_T : F_T.card = 3)
    (F : Finset (Fin 5)) (hFeq : F = F_T.map (T.orderEmbOfFin hT).toEmbedding) (hF : F.card = 3)
    {wt : Fin 3 → ℝ} (hwt : ∑ j : Fin 3, wt j = 1) :
    S.refAffineEquiv hdim (simplexParamMap ((stdSimplex 4).face hT)
      (simplexParamMap ((stdSimplex 3).face hF_T) (baryPoint (stdSimplex 2) wt))) =
      baryPoint (S.face hF) wt := by
  subst hFeq
  have hmap_pt := orderEmbOfFin_map4D hT hF_T hF
  rw [simplexParamMap_baryPoint _ hwt, baryPoint_face_eq (stdSimplex 3) hF_T hwt]
  let w₃ : Fin 4 → ℝ := fun k ↦ if hk : k ∈ F_T then wt ((F_T.orderIsoOfFin hF_T).symm ⟨k, hk⟩)
    else 0
  have hw₃_sum : ∑ k : Fin 4, w₃ k = 1 := by
    calc ∑ k : Fin 4, w₃ k = ∑ k ∈ F_T, w₃ k :=
          (Finset.sum_subset (Finset.subset_univ F_T) fun k _ hk ↦ by simp [w₃, hk]).symm
      _ = ∑ j : Fin 3, w₃ (F_T.orderEmbOfFin hF_T j) :=
          (Finset.sum_bij (fun j _ ↦ F_T.orderEmbOfFin hF_T j)
            (fun j _ ↦ Finset.orderEmbOfFin_mem F_T hF_T j)
            (fun _ _ _ _ h ↦ (F_T.orderEmbOfFin hF_T).injective h)
            (fun k hk ↦ ⟨(F_T.orderIsoOfFin hF_T).symm ⟨k, hk⟩, Finset.mem_univ _,
              congrArg Subtype.val ((F_T.orderIsoOfFin hF_T).apply_symm_apply ⟨k, hk⟩)⟩)
            (fun _ _ ↦ rfl)).symm
      _ = ∑ j : Fin 3, wt j := Finset.sum_congr rfl fun j _ ↦ by
          have hj := Finset.orderEmbOfFin_mem F_T hF_T j
          have hiso : (F_T.orderIsoOfFin hF_T).symm ⟨F_T.orderEmbOfFin hF_T j, hj⟩ = j :=
            (F_T.orderIsoOfFin hF_T).symm_apply_apply j
          simp only [w₃, hj, ↓reduceDIte, hiso]
      _ = 1 := hwt
  rw [simplexParamMap_baryPoint _ hw₃_sum, baryPoint_face_eq (stdSimplex 4) hT hw₃_sum]
  let w₄ : Fin 5 → ℝ := fun z ↦ if hz : z ∈ T then w₃ ((T.orderIsoOfFin hT).symm ⟨z, hz⟩) else 0
  have hw₄_sum : ∑ z : Fin 5, w₄ z = 1 := by
    calc ∑ z : Fin 5, w₄ z = ∑ z ∈ T, w₄ z :=
          (Finset.sum_subset (Finset.subset_univ T) fun z _ hz ↦ by simp [w₄, hz]).symm
      _ = ∑ k : Fin 4, w₄ (T.orderEmbOfFin hT k) :=
          (Finset.sum_bij (fun k _ ↦ T.orderEmbOfFin hT k)
            (fun k _ ↦ Finset.orderEmbOfFin_mem T hT k)
            (fun _ _ _ _ h ↦ (T.orderEmbOfFin hT).injective h)
            (fun z hz ↦ ⟨(T.orderIsoOfFin hT).symm ⟨z, hz⟩, Finset.mem_univ _,
              congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨z, hz⟩)⟩)
            (fun _ _ ↦ rfl)).symm
      _ = ∑ k : Fin 4, w₃ k := Finset.sum_congr rfl fun k _ ↦ by
          have hk := Finset.orderEmbOfFin_mem T hT k
          have hiso : (T.orderIsoOfFin hT).symm ⟨T.orderEmbOfFin hT k, hk⟩ = k :=
            (T.orderIsoOfFin hT).symm_apply_apply k
          simp only [w₄, hk, ↓reduceDIte, hiso]
      _ = 1 := hw₃_sum
  rw [refAffineEquiv_baryPoint S hdim hw₄_sum, baryPoint_face_eq S hF hwt]
  congr 1; ext z
  by_cases hzF : z ∈ F_T.map (T.orderEmbOfFin hT).toEmbedding
  · obtain ⟨k, hkF, rfl⟩ := Finset.mem_map.mp hzF
    have hkT : T.orderEmbOfFin hT k ∈ T := Finset.orderEmbOfFin_mem T hT k
    have hzF' : T.orderEmbOfFin hT k ∈ F_T.map (T.orderEmbOfFin hT).toEmbedding :=
      Finset.mem_map.mpr ⟨k, hkF, rfl⟩
    let j := (F_T.orderIsoOfFin hF_T).symm ⟨k, hkF⟩
    have hj_eq : F_T.orderEmbOfFin hF_T j = k :=
      congrArg Subtype.val ((F_T.orderIsoOfFin hF_T).apply_symm_apply ⟨k, hkF⟩)
    have hF_emb : (F_T.map (T.orderEmbOfFin hT).toEmbedding).orderEmbOfFin hF j =
        T.orderEmbOfFin hT k := (hmap_pt j).trans (congrArg _ hj_eq)
    have hiso : ((F_T.map (T.orderEmbOfFin hT).toEmbedding).orderIsoOfFin hF).symm
        ⟨T.orderEmbOfFin hT k, hzF'⟩ = j := by
      apply ((F_T.map (T.orderEmbOfFin hT).toEmbedding).orderIsoOfFin hF).injective
      rw [OrderIso.apply_symm_apply]; exact Subtype.ext hF_emb.symm
    have hisoT : (T.orderIsoOfFin hT).symm ⟨T.orderEmbOfFin hT k, hkT⟩ = k :=
      (T.orderIsoOfFin hT).symm_apply_apply k
    change (if hz : T.orderEmbOfFin hT k ∈ T then
        if hk : (T.orderIsoOfFin hT).symm ⟨T.orderEmbOfFin hT k, hz⟩ ∈ F_T then
          wt ((F_T.orderIsoOfFin hF_T).symm
            ⟨(T.orderIsoOfFin hT).symm ⟨T.orderEmbOfFin hT k, hz⟩, hk⟩)
        else 0 else 0) =
      if hv : T.orderEmbOfFin hT k ∈ F_T.map (T.orderEmbOfFin hT).toEmbedding then
        wt (((F_T.map (T.orderEmbOfFin hT).toEmbedding).orderIsoOfFin hF).symm
          ⟨T.orderEmbOfFin hT k, hv⟩)
      else 0
    rw [dite_eq_left hkT, dite_eq_left hzF']
    have hkF' : (T.orderIsoOfFin hT).symm ⟨T.orderEmbOfFin hT k, hkT⟩ ∈ F_T := by
      rw [hisoT]; exact hkF
    rw [dite_eq_left hkF', hiso]
    congr 1; apply ((F_T.orderIsoOfFin hF_T)).injective
    simp only [OrderIso.apply_symm_apply]; apply Subtype.ext; simp [hisoT, hj_eq]
  · rw [dite_eq_right hzF]
    by_cases hzT : z ∈ T
    · simp only [w₄, hzT, ↓reduceDIte, w₃]
      refine dite_eq_right fun hmem ↦ hzF (Finset.mem_map.mpr ⟨_, hmem, ?_⟩)
      exact congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨z, hzT⟩)
    · simp [w₄, hzT]

private lemma dof4D_pullback_ker4D (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k)
    {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k} (v : Fin 5)
    (hvert : ∀ u ∈ ({v}ᶜ : Finset (Fin 5)), ∀ α : VertexJetMulti 4 (8 * m + 1),
      dof4DLM S m k (Sum.inl ⟨u, α⟩) p.1 = 0)
    (hedge : ∀ e : SimplexEdge 4, e.1 ⊆ ({v}ᶜ : Finset (Fin 5)) →
      ∀ (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
        (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))),
      dof4DLM S m k (Sum.inr (Sum.inl ⟨e, j', β, a⟩)) p.1 = 0) :
    let p_std : (Fin 4 → ℝ) → ℝ := fun y ↦ p.1 (S.refAffineEquiv finrank_euclideanSpace_fin y)
    (∀ u ∈ ({v}ᶜ : Finset (Fin 5)), ∀ vs : List (Fin 4 → ℝ), vs.length < 8 * m + 1 →
      TauCeti.iteratedFDerivAlong ℝ vs p_std (stdSimplexPts 4 u) = 0) ∧
    (∀ e : SimplexEdge 4, e.1 ⊆ ({v}ᶜ : Finset (Fin 5)) →
      ∀ ws : List (Fin 4 → ℝ), ws.length < 4 * m + 1 → ∀ t : ℝ,
        TauCeti.iteratedFDerivAlong ℝ ws p_std
          ((1 - t) • stdSimplexPts 4 e.endpoints.1 + t • stdSimplexPts 4 e.endpoints.2) = 0) := by
  let A := S.refAffineEquiv finrank_euclideanSpace_fin
  let Ac : (Fin 4 → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p.1 := contDiff_of_mem_polyFunSubmodule p.2 ∞
  have hv_euc : ∀ u ∈ ({v}ᶜ : Finset (Fin 5)), ∀ vs : List (EuclideanSpace ℝ (Fin 4)),
      vs.length < 8 * m + 1 → TauCeti.iteratedFDerivAlong ℝ vs p.1 (S.points u) = 0 := by
    intro u hu vs hlen
    let bas := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    have hzero : ∀ ws : List (EuclideanSpace ℝ (Fin 4)), ws.length = vs.length →
        (∀ w ∈ ws, w ∈ Set.range bas) →
        TauCeti.iteratedFDerivAlong ℝ ws p.1 (S.points u) = 0 := fun ws hwslen hws ↦ by
      obtain ⟨β, hβ⟩ := exists_perm_axisDirList bas ws hws
      have hsum_β : ∑ j : Fin 4, β j < 8 * m + 1 := by
        rw [← length_axisDirList bas β, ← hβ.length_eq, hwslen]; exact hlen
      rw [hβ.iteratedFDerivAlong_eq hp_cd (WithTop.coe_le_coe.mpr le_top)]
      simpa only [bas, OrthonormalBasis.coe_toBasis, dof4DLM_apply_of_mem_polyFunSubmodule S m k
        _ p.2, dof4DNode_vertex, dof4DDirs_vertex] using hvert u hu ⟨β, hsum_β⟩
    have hfull := iteratedFDeriv_eq_zero_of_forall_iteratedFDerivAlong_span hp_cd
      (r := vs.length) (WithTop.coe_le_coe.mpr le_top) bas.span_eq hzero
    rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
        List.ofFn (fun t : Fin vs.length ↦ vs[t]) = vs),
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        (hp_cd.of_le (WithTop.coe_le_coe.mpr le_top)) _ (S.points u), hfull]
    simp
  refine ⟨fun u hu vs hlen ↦ ?_, fun e heT ws hwslen t ↦ ?_⟩
  · change TauCeti.iteratedFDerivAlong ℝ vs (fun y ↦ p.1 (Ac y)) (stdSimplexPts 4 u) = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hp_cd vs
      (WithTop.coe_le_coe.mpr le_top)]
    change TauCeti.iteratedFDerivAlong ℝ (vs.map Ac.contLinear) p.1
      (A (stdSimplexPts 4 u)) = 0
    rw [refAffineEquiv_stdSimplexPts]
    exact hv_euc u hu _ (by simp [hlen])
  · have hed := (single_edge_fullJet_vanish_of_euclidean_jets (d := 4) (k := k) (c := 8 * m + 1)
      (w := 4 * m + 1) (by decide) (by omega) (by omega) S e
      (fun u hu α ↦ by
        simpa [polyDirJetLM_apply, dof4DLM_apply_of_mem_polyFunSubmodule S m k _ p.2] using
          hvert u (heT hu) α)
      (fun j' β a ↦ by
        have hN : Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1) =
            Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1) := congrArg Int.toNat (by push_cast; ring)
        let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) :=
          ⟨a.1, hN ▸ a.2.1, a.2.2⟩
        have h := hedge e heT j' β a'
        rw [dof4DLM_apply_of_mem_polyFunSubmodule S m k _ p.2, dof4DNode_edge,
          dof4DDirs_edge] at h
        have hwt : edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1)) a.1 =
            edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) a'.1 := by
          change edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1)) a.1 =
            edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) a.1
          congr 1
        rw [polyDirJetLM_apply, hwt]; exact h)).1
    change TauCeti.iteratedFDerivAlong ℝ ws (fun y ↦ p.1 (Ac y))
      ((1 - t) • stdSimplexPts 4 e.endpoints.1 + t • stdSimplexPts 4 e.endpoints.2) = 0
    rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hp_cd ws
      (WithTop.coe_le_coe.mpr le_top)]
    have hline : Ac ((1 - t) • stdSimplexPts 4 e.endpoints.1 +
          t • stdSimplexPts 4 e.endpoints.2) =
        (1 - t) • S.points e.endpoints.1 + t • S.points e.endpoints.2 := by
      have h1 : (1 - t) • stdSimplexPts 4 e.endpoints.1 + t • stdSimplexPts 4 e.endpoints.2 =
          AffineMap.lineMap (stdSimplexPts 4 e.endpoints.1)
            (stdSimplexPts 4 e.endpoints.2) t := by rw [AffineMap.lineMap_apply_module]
      change A ((1 - t) • stdSimplexPts 4 e.endpoints.1 + t • stdSimplexPts 4 e.endpoints.2) = _
      rw [h1, AffineEquiv.apply_lineMap, refAffineEquiv_stdSimplexPts,
        refAffineEquiv_stdSimplexPts, AffineMap.lineMap_apply_module]
    rw [hline]
    exact hed (ws.map Ac.contLinear) (by rw [List.length_map]; exact hwslen) t

private lemma mem_ker_simplexJetLM_congr4D {n d₁ d₂ c₁ c₂ w₁ w₂ : ℕ} (hn : 2 ≤ n)
    (hd : d₁ = d₂) (hc : c₁ = c₂) (hw : w₁ = w₂)
    {f₁ : Module.polyFunSubmodule (Fin n → ℝ) d₁}
    {f₂ : Module.polyFunSubmodule (Fin n → ℝ) d₂}
    (hf : (f₁ : (Fin n → ℝ) → ℝ) = f₂)
    (hmem : f₁ ∈ LinearMap.ker (simplexJetLM n hn d₁ c₁ w₁)) :
    f₂ ∈ LinearMap.ker (simplexJetLM n hn d₂ c₂ w₂) := by
  subst hd hc hw; rw [show f₂ = f₁ from Subtype.ext hf.symm]; exact hmem

/-- **Single-facet bubble factorization**: if `1 ≤ m`, `16 * m + 1 ≤ k`, and
`p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k` vanishes on all vertex, edge,
face-triangle, and face-tetrahedron DOFs supported in the facet `T = {v}ᶜ` of `S`, then `p`
factors as `(baryCoord S _ v) ^ (m + 1) * q` (`q ∈ polyFunSubmodule _ (k - (m + 1))`), and
all `r ≤ m` Fréchet derivatives of `p` vanish on `(S.faceOpposite v).closedInterior`. -/
theorem facet_bubble_factor_of_dof4D_face_zero
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) {m k : ℕ} (hm : 1 ≤ m)
    (hk : 16 * m + 1 ≤ k) {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (v : Fin 5)
    (hvert : ∀ u ∈ ({v}ᶜ : Finset (Fin 5)), ∀ α : VertexJetMulti 4 (8 * m + 1),
      dof4DLM S m k (Sum.inl ⟨u, α⟩) p.1 = 0)
    (hedge : ∀ e : SimplexEdge 4, e.1 ⊆ ({v}ᶜ : Finset (Fin 5)) →
      ∀ (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
        (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))),
      dof4DLM S m k (Sum.inr (Sum.inl ⟨e, j', β, a⟩)) p.1 = 0)
    (hfaceTri : ∀ F : SimplexFaceTri4D, F.1 ⊆ ({v}ᶜ : Finset (Fin 5)) →
      ∀ (i : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 i.1)
        (a : TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)),
      dof4DLM S m k (Sum.inr (Sum.inr (Sum.inl ⟨F, i, β, a⟩))) p.1 = 0)
    (hfaceTet : ∀ (T : SimplexFaceTet4D), T.1 = ({v}ᶜ : Finset (Fin 5)) →
      ∀ (i : Fin (m + 1))
        (a : TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)),
      dof4DLM S m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨T, i, a⟩)))) p.1 = 0) :
    (∃ q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) (k - (m + 1)),
      ∀ x : EuclideanSpace ℝ (Fin 4),
        p.1 x = (baryCoord S finrank_euclideanSpace_fin v x) ^ (m + 1) * q x) ∧
      (∀ r ≤ m, ∀ x ∈ (S.faceOpposite v).closedInterior, iteratedFDeriv ℝ r p.1 x = 0) := by
  classical
  let T : Finset (Fin 5) := {v}ᶜ
  have hT : T.card = 4 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
  let A := S.refAffineEquiv finrank_euclideanSpace_fin
  let Ac : (Fin 4 → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ⟨A.toAffineMap, A.continuous_of_finiteDimensional⟩
  let p_std : (Fin 4 → ℝ) → ℝ := fun y ↦ p.1 (A y)
  have hp_std_mem : p_std ∈ Module.polyFunSubmodule (Fin 4 → ℝ) k :=
    comp_refAffineEquiv_mem_polyFunSubmodule S finrank_euclideanSpace_fin p.2
  have hp_cd : ContDiff ℝ (∞ : ℕ∞ω) p.1 := contDiff_of_mem_polyFunSubmodule p.2 ∞
  have hp_std_cd : ContDiff ℝ (∞ : ℕ∞ω) p_std := contDiff_of_mem_polyFunSubmodule hp_std_mem ∞
  obtain ⟨hp_vert, hp_edge⟩ := dof4D_pullback_ker4D S hm hk v hvert hedge
  let lam_v : (Fin 4 → ℝ) →ᴬ[ℝ] ℝ :=
    ⟨baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) v,
      (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) v).continuous_of_finiteDimensional⟩
  let S_T : Set (EuclideanSpace ℝ (Fin 4)) := S.points '' (T : Set (Fin 5))
  let n_v : EuclideanSpace ℝ (Fin 4) := subsimplexNormalBasis 4 1 S_T 0
  let d_v : Fin 4 → ℝ := A.linear.symm n_v
  have hd_v : lam_v.contLinear d_v ≠ 0 := by
    change (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) v).linear
      (A.linear.symm n_v) ≠ 0
    rw [baryCoord_linear_refAffineEquiv4D]
    exact baryCoord_linear_subsimplexNormalBasis_faceOpposite_ne_zero S v
  have hfin_T : Module.finrank ℝ (subsimplexNormalSubspace 4 S_T) = 1 := by
    rw [finrank_subsimplexNormalSubspace_face S (m' := 3) hT]
  have hn_v_mem : n_v ∈ subsimplexNormalSubspace 4 S_T := subsimplexNormalBasis_mem hfin_T 0
  let B_T : (Fin 3 → ℝ) →ᴬ[ℝ] (Fin 4 → ℝ) := simplexParamMap ((stdSimplex 4).face hT)
  have hlam_BT_zero : ∀ y₃ : Fin 3 → ℝ, lam_v (B_T y₃) = 0 := fun y₃ ↦
    baryCoord_faceOpposite_simplexParamMap4D v hT (by simp [T]) y₃
  have hlam_BT_lin : ∀ w : Fin 3 → ℝ, lam_v.contLinear (B_T.contLinear w) = 0 := fun w ↦ by
    have h0 := hlam_BT_zero 0; have hw := hlam_BT_zero w
    have hvadd : B_T w = B_T.contLinear w +ᵥ B_T 0 := by
      change B_T.toAffineMap w = B_T.toAffineMap.linear w +ᵥ B_T.toAffineMap 0
      rw [← B_T.toAffineMap.map_vadd 0 w, vadd_eq_add, add_zero]
    have h := lam_v.toAffineMap.map_vadd (B_T 0) (B_T.contLinear w)
    change lam_v (B_T.contLinear w +ᵥ B_T 0) =
      lam_v.contLinear (B_T.contLinear w) +ᵥ lam_v (B_T 0) at h
    rw [← hvadd, hw, h0, vadd_eq_add, add_zero] at h
    exact h.symm
  have houter : ∀ i : ℕ, i ≤ m + 1 →
      ∃ g ∈ Module.polyFunSubmodule (Fin 4 → ℝ) (k - i),
        ∀ y : Fin 4 → ℝ, p_std y = (lam_v y) ^ i * g y := by
    intro i; induction i with
    | zero => intro _; exact ⟨p_std, by simpa using hp_std_mem, fun _ ↦ by simp⟩
    | succ i ih =>
      intro hi_le
      obtain ⟨g, hg_mem, hpg⟩ := ih (by omega)
      have hg_cd : ContDiff ℝ (∞ : ℕ∞ω) g := contDiff_of_mem_polyFunSubmodule hg_mem ∞
      have hfac_ne : (i.factorial : ℝ) * (lam_v.contLinear d_v) ^ i ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)) (pow_ne_zero i hd_v)
      let g_T : Module.polyFunSubmodule (Fin 3 → ℝ) (k - i) :=
        ⟨fun y₃ ↦ g (B_T y₃), comp_simplexParamMap_mem_polyFunSubmodule _ hg_mem⟩
      have hg_T_ker : g_T ∈ LinearMap.ker
          (simplexJetLM 3 (by decide) (k - i) (8 * m + 1 - i) (4 * m + 1 - i)) := by
        rw [mem_ker_simplexJetLM_iff (by decide), vanishesAtVertices_iff]
        refine ⟨fun j us hus ↦ ?_, fun e₃ j' r us huslen _ ↦ ?_⟩
        · let u := T.orderEmbOfFin hT j
          have huT : u ∈ T := Finset.orderEmbOfFin_mem T hT j
          have hBT_j : B_T (stdSimplexPts 3 j) = stdSimplexPts 4 u :=
            simplexParamMap_face_stdSimplex_pts4D hT j
          have hpow := iteratedFDerivAlong_pow_mul_eq lam_v i hg_cd (x := stdSimplexPts 4 u)
            (v := d_v) (by rw [← hBT_j]; exact hlam_BT_zero _) rfl (us.map B_T.contLinear)
            (by simp) (fun w hw ↦ by
              obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw; exact hlam_BT_lin z)
          rw [← funext hpg] at hpow
          have hp0 := hp_vert u huT (List.replicate i d_v ++ us.map B_T.contLinear)
            (by simp only [List.length_append, List.length_replicate, List.length_map]; omega)
          rw [hp0, zero_eq_mul] at hpow
          have hg0 : TauCeti.iteratedFDerivAlong ℝ (us.map B_T.contLinear) g
              (B_T (stdSimplexPts 3 j)) = 0 := by
            rw [hBT_j]; exact hpow.resolve_left hfac_ne
          change TauCeti.iteratedFDerivAlong ℝ us (fun y₃ ↦ g (B_T y₃))
            ((stdSimplex 3).points j) = 0
          rw [stdSimplex_points, TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt
            (fun _ ↦ B_T.hasFDerivAt) hg_cd us (WithTop.coe_le_coe.mpr le_top)]
          exact hg0
        · let e₄ : SimplexEdge 4 := ⟨e₃.1.map (T.orderEmbOfFin hT).toEmbedding, by simp [e₃.2]⟩
          have he₄T : e₄.1 ⊆ T := fun x hx ↦ by
            obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx; exact Finset.orderEmbOfFin_mem T hT j
          have he0 : e₄.endpoints.1 = T.orderEmbOfFin hT e₃.endpoints.1 := by
            rw [SimplexEdge.endpoints_fst, SimplexEdge.endpoints_fst]
            exact orderEmbOfFin_map4D hT e₃.2 e₄.2 0
          have he1 : e₄.endpoints.2 = T.orderEmbOfFin hT e₃.endpoints.2 := by
            rw [SimplexEdge.endpoints_snd, SimplexEdge.endpoints_snd]
            exact orderEmbOfFin_map4D hT e₃.2 e₄.2 1
          let N' := Int.toNat (((k - i : ℕ) : ℤ) - 2 * ↑(8 * m + 1 - i) + 1 + j'.1)
          let r' : Fin N' := r
          let t : ℝ := ((r'.1 : ℝ) + 1) / ((N' : ℝ) + 1)
          have hBT_node : B_T (edgeNodePoint 3 e₃ N' r') =
              (1 - t) • stdSimplexPts 4 e₄.endpoints.1 + t • stdSimplexPts 4 e₄.endpoints.2 := by
            have hl : edgeNodePoint 3 e₃ N' r' = AffineMap.lineMap
                (stdSimplexPts 3 e₃.endpoints.1) (stdSimplexPts 3 e₃.endpoints.2) t := by
              rw [AffineMap.lineMap_apply_module, edgeNodePoint_def]
            change B_T.toAffineMap (edgeNodePoint 3 e₃ N' r') = _
            rw [hl, B_T.toAffineMap.apply_lineMap]
            change AffineMap.lineMap (B_T (stdSimplexPts 3 e₃.endpoints.1))
                (B_T (stdSimplexPts 3 e₃.endpoints.2)) t = _
            rw [simplexParamMap_face_stdSimplex_pts4D hT, simplexParamMap_face_stdSimplex_pts4D hT,
              ← he0, ← he1, AffineMap.lineMap_apply_module]
          have hpow := iteratedFDerivAlong_pow_mul_eq lam_v i hg_cd
            (x := B_T (edgeNodePoint 3 e₃ N' r')) (v := d_v) (hlam_BT_zero _) rfl
            (us.map B_T.contLinear) (by simp) (fun w hw ↦ by
              obtain ⟨z, _, rfl⟩ := List.mem_map.mp hw; exact hlam_BT_lin z)
          rw [← funext hpg, hBT_node] at hpow
          have hp0 := hp_edge e₄ he₄T (List.replicate i d_v ++ us.map B_T.contLinear)
            (by
              simp only [List.length_append, List.length_replicate, List.length_map, huslen]
              have := j'.isLt; omega) t
          rw [hp0, zero_eq_mul] at hpow
          have hg0 : TauCeti.iteratedFDerivAlong ℝ (us.map B_T.contLinear) g
              (B_T (edgeNodePoint 3 e₃ N' r')) = 0 := by
            rw [hBT_node]; exact hpow.resolve_left hfac_ne
          change TauCeti.iteratedFDerivAlong ℝ us (fun y₃ ↦ g (B_T y₃))
            (edgeNodePoint 3 e₃ N' r') = 0
          rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ B_T.hasFDerivAt) hg_cd us
            (WithTop.coe_le_coe.mpr le_top)]
          exact hg0
      let μ := baryCoord (stdSimplex 3) (Module.finrank_fin_fun ℝ)
      have hinner : ∀ s : ℕ, s ≤ 2 * m + 1 - i →
          ∃ q ∈ Module.polyFunSubmodule (Fin 3 → ℝ) (k - i - 4 * s),
            ∀ y₃ : Fin 3 → ℝ, g_T.1 y₃ = (∏ w : Fin 4, (μ w y₃) ^ s) * q y₃ := by
        intro s; induction s with
        | zero => intro _; exact ⟨g_T.1, by simp [g_T.2], fun _ ↦ by simp⟩
        | succ s ihs =>
          intro hs_le
          obtain ⟨q, hq_mem, hgq⟩ := ihs (by omega)
          let q_sub : Module.polyFunSubmodule (Fin 3 → ℝ) (k - i - 4 * s) := ⟨q, hq_mem⟩
          have hq_ker : q_sub ∈ LinearMap.ker (simplexJetLM 3 (by decide)
              (k - i - 4 * s) (8 * m + 1 - i - 3 * s) (4 * m + 1 - i - 2 * s)) :=
            bubble_mem_ker_simplexJetLM (n := 3) (r := s) (by decide)
              ⟨by omega, by omega⟩ hg_T_ker hq_mem (fun _ ↦ by omega) (fun _ ↦ by omega) hgq
          have hface_van : ∀ (u_T : Fin 4) (j : ℕ), j < 1 →
              ∀ y₃ ∈ ((stdSimplex 3).faceOpposite u_T).closedInterior,
                TauCeti.iteratedFDerivAlong ℝ
                  (List.replicate j (stdSimplexPts 3 u_T - stdSimplexPts 3 (u_T + 1)))
                  q_sub.1 y₃ = 0 := by
            intro u_T j hj y₃ hy₃
            obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
            rw [List.replicate_zero, TauCeti.iteratedFDerivAlong_nil]
            let F_T : Finset (Fin 4) := {u_T}ᶜ
            have hF_T : F_T.card = 3 := by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
            refine eq_zero_on_faceOpposite_of_comp_simplexParamMap u_T hF_T (fun y₂ ↦ ?_) y₃ hy₃
            let d' := k - i - 4 * s
            let c' := 8 * m + 1 - i - 3 * s
            let w' := 4 * m + 1 - i - 2 * s
            let q_F : Module.polyFunSubmodule (Fin 2 → ℝ) d' :=
              ⟨fun z ↦ q_sub.1 (simplexParamMap ((stdSimplex 3).face hF_T) z),
                comp_simplexParamMap_mem_polyFunSubmodule _ q_sub.2⟩
            have hq_F_ker : q_F ∈ LinearMap.ker (simplexJetLM 2 (by decide) d' c' w') :=
              comp_simplexParamMap_mem_ker_simplexJetLM (by decide) (by decide) hF_T hq_ker
            have h2d : d' - 3 * w' = k - 12 * m - 3 + 2 * (i + s) := by dsimp [d', w']; omega
            have h2c : c' - 2 * w' = (i + s) - 1 := by dsimp [c', w']; omega
            have huni := isUnisolvent_ker2D_edge (d := d') (c := c') (w := w')
              (by dsimp [c', w']; omega) (by dsimp [c', w']; omega)
              (by dsimp [d', c']; omega) (by dsimp [d', w']; omega)
            have hq_F0 : q_F = 0 := by
              refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni.finrank_eq).mp huni
                q_F hq_F_ker fun a ↦ ?_
              let F : Finset (Fin 5) := F_T.map (T.orderEmbOfFin hT).toEmbedding
              have hF : F.card = 3 := by rw [Finset.card_map, hF_T]
              have hFT : F ⊆ T := fun z hz ↦ by
                obtain ⟨k₀, _, rfl⟩ := Finset.mem_map.mp hz; exact Finset.orderEmbOfFin_mem T hT k₀
              let u : Fin 5 := T.orderEmbOfFin hT u_T
              have huT : u ∈ T := Finset.orderEmbOfFin_mem T hT u_T
              have huF : u ∉ F := fun hmem ↦ by
                obtain ⟨k₀, hk₀, heq⟩ := Finset.mem_map.mp hmem
                have hk_eq := (T.orderEmbOfFin hT).injective heq
                have : u_T ∈ F_T := hk_eq ▸ hk₀
                simp [F_T] at this
              let u₀ : Fin 5 := F.orderEmbOfFin hF 0
              have hu₀F : u₀ ∈ F := Finset.orderEmbOfFin_mem F hF 0
              have hu₀T : u₀ ∈ T := hFT hu₀F
              have hu₀_ne : u₀ ≠ u := fun h ↦ huF (h ▸ hu₀F)
              let S_F : Set (EuclideanSpace ℝ (Fin 4)) := S.points '' (F : Set (Fin 5))
              let W_F : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := vectorSpan ℝ S_F
              let n_u : EuclideanSpace ℝ (Fin 4) :=
                (S.points u - S.points u₀) - W_F.starProjection (S.points u - S.points u₀)
              have hn_u_orth : n_u ∈ subsimplexNormalSubspace 4 S_F := by
                rw [mem_subsimplexNormalSubspace_iff]
                exact Submodule.sub_starProjection_mem_orthogonal _
              have hn_v_orth : n_v ∈ subsimplexNormalSubspace 4 S_F := by
                rw [mem_subsimplexNormalSubspace_iff] at hn_v_mem ⊢
                have hle : W_F ≤ vectorSpan ℝ S_T :=
                  vectorSpan_mono ℝ (Set.image_mono (by exact_mod_cast hFT))
                exact Submodule.orthogonal_le hle hn_v_mem
              have hW_F_le : W_F ≤
                  LinearMap.ker (baryCoord S finrank_euclideanSpace_fin u).linear := by
                dsimp only [W_F]
                rw [vectorSpan_def, Submodule.span_le]
                rintro z ⟨p₁, ⟨j₁, hj₁, rfl⟩, p₂, ⟨j₂, hj₂, rfl⟩, rfl⟩
                have h1 : u ≠ j₁ := fun h ↦ huF (h ▸ hj₁)
                have h2 : u ≠ j₂ := fun h ↦ huF (h ▸ hj₂)
                change (baryCoord S _ u).linear (S.points j₁ -ᵥ S.points j₂) = 0
                rw [(baryCoord S _ u).linear_apply_vsub, vsub_eq_sub, baryCoord_apply_vertex,
                  baryCoord_apply_vertex, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
                  ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), sub_self]
              have hS_T_le : vectorSpan ℝ S_T ≤
                  LinearMap.ker (baryCoord S finrank_euclideanSpace_fin v).linear := by
                rw [vectorSpan_def, Submodule.span_le]
                rintro z ⟨p₁, ⟨j₁, hj₁, rfl⟩, p₂, ⟨j₂, hj₂, rfl⟩, rfl⟩
                have h1 : v ≠ j₁ := fun h ↦ by simp [T, h] at hj₁
                have h2 : v ≠ j₂ := fun h ↦ by simp [T, h] at hj₂
                change (baryCoord S _ v).linear (S.points j₁ -ᵥ S.points j₂) = 0
                rw [(baryCoord S _ v).linear_apply_vsub, vsub_eq_sub, baryCoord_apply_vertex,
                  baryCoord_apply_vertex, ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
                  ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim), sub_self]
              have hn_u_S_T : n_u ∈ vectorSpan ℝ S_T := by
                have hdiff : S.points u - S.points u₀ ∈ vectorSpan ℝ S_T := by
                  rw [← vsub_eq_sub]
                  exact vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan
                    (mem_affineSpan ℝ ⟨u, huT, rfl⟩) (mem_affineSpan ℝ ⟨u₀, hu₀T, rfl⟩)
                have hproj : W_F.starProjection (S.points u - S.points u₀) ∈ vectorSpan ℝ S_T :=
                  vectorSpan_mono ℝ (Set.image_mono (by exact_mod_cast hFT))
                    (Submodule.starProjection_apply_mem W_F (S.points u - S.points u₀))
                exact Submodule.sub_mem _ hdiff hproj
              have hker_BT : LinearMap.range B_T.contLinear.toLinearMap =
                  LinearMap.ker lam_v.contLinear.toLinearMap := by
                have hinj : Function.Injective B_T.contLinear := fun x₁ x₂ h ↦ by
                  have h' : B_T x₁ = B_T x₂ := by
                    have hx₁ : B_T x₁ = B_T.contLinear x₁ +ᵥ B_T 0 := by
                      change B_T.toAffineMap x₁ = B_T.toAffineMap.linear x₁ +ᵥ B_T.toAffineMap 0
                      rw [← B_T.toAffineMap.map_vadd 0 x₁, vadd_eq_add, add_zero]
                    have hx₂ : B_T x₂ = B_T.contLinear x₂ +ᵥ B_T 0 := by
                      change B_T.toAffineMap x₂ = B_T.toAffineMap.linear x₂ +ᵥ B_T.toAffineMap 0
                      rw [← B_T.toAffineMap.map_vadd 0 x₂, vadd_eq_add, add_zero]
                    rw [hx₁, hx₂, h]
                  exact simplexParamMap_injective _ h'
                have hfin_rng :
                    Module.finrank ℝ (LinearMap.range B_T.contLinear.toLinearMap) = 3 := by
                  rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
                have hfin_ker :
                    Module.finrank ℝ (LinearMap.ker lam_v.contLinear.toLinearMap) = 3 := by
                  have hne : lam_v.contLinear.toLinearMap ≠ 0 :=
                    baryCoord_linear_ne_zero (stdSimplex 4) _ v
                  have hsurj : Function.Surjective lam_v.contLinear.toLinearMap := fun c ↦ by
                    obtain ⟨z, hz⟩ : ∃ z, lam_v.contLinear z ≠ 0 := by
                      by_contra! hall
                      exact hne (LinearMap.ext hall)
                    exact ⟨(c / lam_v.contLinear z) • z, by
                      change lam_v.contLinear ((c / lam_v.contLinear z) • z) = c
                      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hz]⟩
                  have hrk := LinearMap.finrank_range_add_finrank_ker lam_v.contLinear.toLinearMap
                  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
                    Module.finrank_fin_fun] at hrk
                  omega
                exact Submodule.eq_of_le_of_finrank_eq
                  (LinearMap.range_le_iff_comap.mpr (eq_top_iff.mpr fun z _ ↦ hlam_BT_lin z))
                  (hfin_rng.trans hfin_ker.symm)
              have hn_u_ker : A.linear.symm n_u ∈ LinearMap.ker lam_v.contLinear.toLinearMap := by
                change (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) v).linear
                  (A.linear.symm n_u) = 0
                rw [baryCoord_linear_refAffineEquiv4D]
                exact hS_T_le hn_u_S_T
              obtain ⟨d_u', hd_u'⟩ : ∃ d_u' : Fin 3 → ℝ, B_T.contLinear d_u' = A.linear.symm n_u :=
                LinearMap.mem_range.mp (hker_BT ▸ hn_u_ker)
              have hμ_du : (μ u_T).linear d_u' = 1 := by
                have hμ_eq : ∀ z₃ : Fin 3 → ℝ, μ u_T z₃ =
                    baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) u (B_T z₃) := fun z₃ ↦
                  (baryCoord_simplexParamMap_face4D hT u_T z₃).symm
                have hdiff : μ u_T d_u' - μ u_T 0 = (μ u_T).linear d_u' := by
                  have h := (μ u_T).map_vadd 0 d_u'
                  rw [vadd_eq_add, add_zero, vadd_eq_add] at h; linarith
                rw [← hdiff, hμ_eq d_u', hμ_eq 0]
                have hlin4 : baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) u (B_T d_u') -
                    baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) u (B_T 0) =
                    (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) u).linear
                      (B_T.contLinear d_u') := by
                  have hv : B_T d_u' = B_T.contLinear d_u' +ᵥ B_T 0 := by
                    change B_T.toAffineMap d_u' = B_T.toAffineMap.linear d_u' +ᵥ B_T.toAffineMap 0
                    rw [← B_T.toAffineMap.map_vadd 0 d_u', vadd_eq_add, add_zero]
                  have h := (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) u).map_vadd
                    (B_T 0) (B_T.contLinear d_u')
                  rw [← hv, vadd_eq_add] at h; linarith
                rw [hlin4, hd_u', baryCoord_linear_refAffineEquiv4D]
                dsimp only [n_u]
                rw [map_sub, hW_F_le (Submodule.starProjection_apply_mem W_F _), sub_zero,
                  ← vsub_eq_sub, (baryCoord S _ u).linear_apply_vsub, vsub_eq_sub,
                  baryCoord_apply_vertex, baryCoord_apply_vertex, ite_eq_left_iff.mpr (by simp),
                  ite_eq_right_iff.mpr (fun h ↦ (hu₀_ne.symm h).elim), sub_zero]
              let a' : TruncSet2D (k - 12 * m - 3 + 2 * (i + s)) ((i + s) - 1) :=
                ⟨a.1, h2d ▸ a.2.1, h2c ▸ a.2.2⟩
              let wt₂ := truncWeights2D (d' - 3 * w') (c' - 2 * w') a.1
              have h2_cond : 2 * (c' - 2 * w') ≤ (d' - 3 * w') + 1 := by omega
              have hwt_sum : ∑ j : Fin 3, wt₂ j = 1 := sum_truncWeights2D h2_cond a
              let y₂ := baryPoint (stdSimplex 2) wt₂
              let x₃ := simplexParamMap ((stdSimplex 3).face hF_T) y₂
              let x₄ := B_T x₃
              have hAx : A x₄ = baryPoint (S.face hF) wt₂ :=
                baryPoint_nested_face4D S finrank_euclideanSpace_fin hT hF_T F rfl hF hwt_sum
              have hp_van_pt : TauCeti.iteratedFDerivAlong ℝ
                  (List.replicate i n_v ++ List.replicate s n_u) p.1 (A x₄) = 0 := by
                have hfin_F : Module.finrank ℝ (subsimplexNormalSubspace 4 S_F) = 1 + 1 := by
                  rw [finrank_subsimplexNormalSubspace_face S (m' := 2) hF]
                refine iteratedFDerivAlong_eq_zero_of_subsimplexNormalBasis hfin_F hp_cd
                  (r := i + s) (fun β ↦ ?_) (by simp) (fun z hz ↦ by
                    rcases List.mem_append.mp hz with hz1 | hz2
                    · rw [List.eq_of_mem_replicate hz1]; exact hn_v_orth
                    · rw [List.eq_of_mem_replicate hz2]; exact hn_u_orth)
                have hft := hfaceTri ⟨F, hF⟩ hFT ⟨i + s, by omega⟩ β a'
                rw [dof4DLM_apply_of_mem_polyFunSubmodule S m k _ p.2, dof4DNode_faceTri,
                  dof4DDirs_faceTri] at hft
                have hwt_eq : truncWeights2D (k - 12 * m - 3 + 2 * (i + s)) ((i + s) - 1) a'.1 =
                    wt₂ := by
                  change truncWeights2D (k - 12 * m - 3 + 2 * (i + s)) ((i + s) - 1) a.1 =
                    truncWeights2D (d' - 3 * w') (c' - 2 * w') a.1
                  have heq : ∀ {x₁ x₂ y₁ y₂ : ℕ}, x₁ = x₂ → y₁ = y₂ →
                      truncWeights2D x₁ y₁ a.1 = truncWeights2D x₂ y₂ a.1 := by
                    rintro _ _ _ _ rfl rfl; rfl
                  exact heq h2d.symm h2c.symm
                simpa only [hAx, ← hwt_eq] using hft
              have hp_std_van : TauCeti.iteratedFDerivAlong ℝ
                  (List.replicate i d_v ++ List.replicate s (B_T.contLinear d_u'))
                  p_std (B_T x₃) = 0 := by
                change TauCeti.iteratedFDerivAlong ℝ _ (fun z ↦ p.1 (Ac z)) x₄ = 0
                rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt)
                  hp_cd _ (WithTop.coe_le_coe.mpr le_top)]
                have hmap_list : (List.replicate i d_v ++
                    List.replicate s (B_T.contLinear d_u')).map Ac.contLinear =
                    List.replicate i n_v ++ List.replicate s n_u := by
                  simp only [List.map_append, List.map_replicate, d_v, hd_u']
                  change List.replicate i (A.linear (A.linear.symm n_v)) ++
                    List.replicate s (A.linear (A.linear.symm n_u)) = _
                  simp
                rw [hmap_list]; exact hp_van_pt
              have hpow1 := iteratedFDerivAlong_pow_mul_eq lam_v i hg_cd (x := B_T x₃) (v := d_v)
                (hlam_BT_zero x₃) rfl (List.replicate s (B_T.contLinear d_u')) (by simp)
                (fun z hz ↦ by rw [List.eq_of_mem_replicate hz]; exact hlam_BT_lin d_u')
              rw [← funext hpg, hp_std_van, zero_eq_mul] at hpow1
              have hg_van : TauCeti.iteratedFDerivAlong ℝ
                  (List.replicate s (B_T.contLinear d_u')) g (B_T x₃) = 0 :=
                hpow1.resolve_left hfac_ne
              have hgT_cd : ContDiff ℝ (∞ : ℕ∞ω) g_T.1 :=
                contDiff_of_mem_polyFunSubmodule g_T.2 ∞
              have hg_T_van :
                  TauCeti.iteratedFDerivAlong ℝ (List.replicate s d_u') g_T.1 x₃ = 0 := by
                change TauCeti.iteratedFDerivAlong ℝ (List.replicate s d_u')
                  (fun z ↦ g (B_T z)) x₃ = 0
                rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ B_T.hasFDerivAt) hg_cd
                  _ (WithTop.coe_le_coe.mpr le_top), List.map_replicate]
                exact hg_van
              let R : (Fin 3 → ℝ) → ℝ := fun z₃ ↦
                (∏ w ∈ Finset.univ.erase u_T, (μ w z₃) ^ s) * q z₃
              have hR_cd : ContDiff ℝ (∞ : ℕ∞ω) R :=
                (contDiff_prod fun w _ ↦ (contDiff_continuousAffineMap
                  ⟨μ w, (μ w).continuous_of_finiteDimensional⟩ ∞).pow s).mul
                  (contDiff_of_mem_polyFunSubmodule hq_mem ∞)
              have hgT_split : ∀ z₃ : Fin 3 → ℝ, g_T.1 z₃ = (μ u_T z₃) ^ s * R z₃ := fun z₃ ↦ by
                rw [hgq z₃, ← Finset.mul_prod_erase Finset.univ (fun w ↦ (μ w z₃) ^ s)
                  (Finset.mem_univ u_T), mul_assoc]
              have hμ_x₃_zero : μ u_T x₃ = 0 :=
                baryCoord_faceOpposite_simplexParamMap4D u_T hF_T (by simp [F_T]) y₂
              let μc : (Fin 3 → ℝ) →ᴬ[ℝ] ℝ := ⟨μ u_T, (μ u_T).continuous_of_finiteDimensional⟩
              have hpow2 := iteratedFDerivAlong_pow_mul_eq
                μc s hR_cd (x := x₃) (v := d_u') hμ_x₃_zero hμ_du [] (by simp)
                (fun _ h ↦ by simp at h)
              have hfn_eq : (fun z₃ ↦ μc z₃ ^ s * R z₃) = g_T.1 :=
                funext fun z₃ ↦ (hgT_split z₃).symm
              rw [List.append_nil, hfn_eq, hg_T_van, TauCeti.iteratedFDerivAlong_nil,
                zero_eq_mul] at hpow2
              have hs_ne : (s.factorial : ℝ) * (1 : ℝ) ^ s ≠ 0 := by
                simp [Nat.factorial_ne_zero s]
              have hRx₃ : R x₃ = 0 := hpow2.resolve_left hs_ne
              have hprod_ne : (∏ w ∈ Finset.univ.erase u_T, (μ w x₃) ^ s) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun w hw ↦ by
                  have hwF : w ∈ F_T := by simpa [F_T] using (Finset.mem_erase.mp hw).1
                  let j := (F_T.orderIsoOfFin hF_T).symm ⟨w, hwF⟩
                  have hj : F_T.orderEmbOfFin hF_T j = w :=
                    congrArg Subtype.val ((F_T.orderIsoOfFin hF_T).apply_symm_apply ⟨w, hwF⟩)
                  rw [← hj]
                  dsimp only [μ, x₃, y₂]
                  rw [baryCoord_simplexParamMap_face4D hF_T j,
                    baryCoord_baryPoint (stdSimplex 2) _ hwt_sum j]
                  exact pow_ne_zero s (truncWeights2D_pos h2_cond a j).ne'
              exact (mul_eq_zero.mp hRx₃).resolve_left hprod_ne
            exact congrFun (congrArg Subtype.val hq_F0) y₂
          have hv3 : ∀ j : Fin 4,
              (μ j).linear (stdSimplexPts 3 j - stdSimplexPts 3 (j + 1)) ≠ 0 := fun j ↦ by
            have h := (μ j).linear_apply_vsub (stdSimplexPts 3 j) (stdSimplexPts 3 (j + 1))
            rw [vsub_eq_sub] at h; rw [h, ← stdSimplex_points 3]
            have hne : j ≠ j + 1 := by fin_cases j <;> decide
            simp [vsub_eq_sub, μ, hne]
          obtain ⟨⟨q', hq'mem, hqq'⟩, _⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
            (r := 1) (stdSimplex 3) (Module.finrank_fin_fun ℝ) q_sub.2
            (fun j ↦ stdSimplexPts 3 j - stdSimplexPts 3 (j + 1)) hv3 hface_van
          refine ⟨q', by rwa [show k - i - 4 * (s + 1) = (k - i - 4 * s) - 4 * 1 by omega],
            fun y₃ ↦ ?_⟩
          have hq' := hqq' y₃
          change q y₃ = (∏ i : Fin 4, μ i y₃ ^ 1) * q' y₃ at hq'
          rw [hgq y₃, hq']
          calc (∏ w : Fin 4, μ w y₃ ^ s) * ((∏ i : Fin 4, μ i y₃ ^ 1) * q' y₃) =
                ((∏ w : Fin 4, μ w y₃ ^ s) * (∏ i : Fin 4, μ i y₃ ^ 1)) * q' y₃ := by ring
            _ = (∏ w : Fin 4, μ w y₃ ^ s * μ w y₃ ^ 1) * q' y₃ := by rw [← Finset.prod_mul_distrib]
            _ = (∏ w : Fin 4, μ w y₃ ^ (s + 1)) * q' y₃ := by
                simp only [pow_succ, pow_zero, one_mul]
      obtain ⟨h_T, hh_T_mem, hgh_T⟩ := hinner (2 * m + 1 - i) le_rfl
      have hdeg_T : k - i - 4 * (2 * m + 1 - i) = k - 8 * m - 4 + 3 * i := by omega
      let h_T_sub : Module.polyFunSubmodule (Fin 3 → ℝ) (k - 8 * m - 4 + 3 * i) :=
        ⟨h_T, hdeg_T ▸ hh_T_mem⟩
      have hh_ker : h_T_sub ∈ LinearMap.ker (simplexJetLM 3 (by decide)
          (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)) := by
        have hker' := bubble_mem_ker_simplexJetLM (n := 3) (r := 2 * m + 1 - i) (by decide)
          ⟨by omega, by omega⟩ hg_T_ker hh_T_mem (fun _ ↦ by omega) (fun _ ↦ by omega) hgh_T
        have hd1 : (k - i) - (3 + 1) * (2 * m + 1 - i) = k - 8 * m - 4 + 3 * i := by omega
        have hc1 : (8 * m + 1 - i) - 3 * (2 * m + 1 - i) = 2 * m + 2 * i - 2 := by omega
        have hw1 : (4 * m + 1 - i) - (3 - 1) * (2 * m + 1 - i) = i - 1 := by omega
        exact mem_ker_simplexJetLM_congr4D (by decide) hd1 hc1 hw1 rfl hker'
      have hwc' : i - 1 ≤ 2 * m + 2 * i - 2 := by omega
      have hcw' : 2 * (i - 1) ≤ (2 * m + 2 * i - 2) + 1 := by omega
      have hcd' : 2 * (2 * m + 2 * i - 2) ≤ (k - 8 * m - 4 + 3 * i) + 1 := by omega
      have huni3 := isUnisolvent_ker3D_truncWeights3D hwc' hcw' hcd'
      have hh0 : h_T_sub = 0 := by
        refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni3.finrank_eq).mp huni3
          h_T_sub hh_ker fun b ↦ ?_
        let wt₃ := truncWeights3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1) b.1
        have hwt₃_sum := sum_truncWeights3D hwc' hcw' hcd' b
        have hwt₃_pos := truncWeights3D_pos hwc' hcw' hcd' b
        let x₃ := baryPoint (stdSimplex 3) wt₃
        have hAx : A (B_T x₃) = baryPoint (S.face hT) wt₃ := by
          rw [simplexParamMap_baryPoint _ hwt₃_sum, baryPoint_face_eq (stdSimplex 4) hT hwt₃_sum]
          let w₄ : Fin 5 → ℝ :=
            fun z ↦ if hz : z ∈ T then wt₃ ((T.orderIsoOfFin hT).symm ⟨z, hz⟩) else 0
          have hw₄_sum : ∑ z : Fin 5, w₄ z = 1 := by
            calc ∑ z : Fin 5, w₄ z = ∑ z ∈ T, w₄ z :=
                  (Finset.sum_subset (Finset.subset_univ T) fun z _ hz ↦ by simp [w₄, hz]).symm
              _ = ∑ j : Fin 4, wt₃ j :=
                  (Finset.sum_bij (fun j _ ↦ T.orderEmbOfFin hT j)
                    (fun j _ ↦ Finset.orderEmbOfFin_mem T hT j)
                    (fun _ _ _ _ h ↦ (T.orderEmbOfFin hT).injective h)
                    (fun z hz ↦ ⟨(T.orderIsoOfFin hT).symm ⟨z, hz⟩, Finset.mem_univ _,
                      congrArg Subtype.val ((T.orderIsoOfFin hT).apply_symm_apply ⟨z, hz⟩)⟩)
                    (fun j _ ↦ by
                      have hj := Finset.orderEmbOfFin_mem T hT j
                      have hiso : (T.orderIsoOfFin hT).symm ⟨T.orderEmbOfFin hT j, hj⟩ = j :=
                        (T.orderIsoOfFin hT).symm_apply_apply j
                      simp [w₄, hj, hiso])).symm
              _ = 1 := hwt₃_sum
          rw [refAffineEquiv_baryPoint S finrank_euclideanSpace_fin hw₄_sum,
            baryPoint_face_eq S hT hwt₃_sum]
        have hft := hfaceTet ⟨T, hT⟩ rfl ⟨i, by omega⟩ b
        rw [dof4DLM_apply_of_mem_polyFunSubmodule S m k _ p.2, dof4DNode_faceTet,
          dof4DDirs_faceTet, ← hAx] at hft
        have hp_std_van : TauCeti.iteratedFDerivAlong ℝ (List.replicate i d_v)
            p_std (B_T x₃) = 0 := by
          change TauCeti.iteratedFDerivAlong ℝ (List.replicate i d_v) (fun z ↦ p.1 (Ac z))
            (B_T x₃) = 0
          rw [TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt (fun _ ↦ Ac.hasFDerivAt) hp_cd
            _ (WithTop.coe_le_coe.mpr le_top), List.map_replicate]
          have hd_eq : Ac.contLinear d_v = n_v := by
            change A.linear (A.linear.symm n_v) = n_v; exact A.linear.apply_symm_apply n_v
          rw [hd_eq]; exact hft
        have hpow := iteratedFDerivAlong_pow_mul_eq lam_v i hg_cd (x := B_T x₃) (v := d_v)
          (hlam_BT_zero x₃) rfl [] (by simp) (fun _ h ↦ by simp at h)
        rw [List.append_nil, ← funext hpg, hp_std_van, TauCeti.iteratedFDerivAlong_nil,
          zero_eq_mul] at hpow
        have hg_x₃ : g_T.1 x₃ = 0 := hpow.resolve_left hfac_ne
        rw [hgh_T x₃] at hg_x₃
        have hprod_ne : (∏ w : Fin 4, (μ w x₃) ^ (2 * m + 1 - i)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun w _ ↦ pow_ne_zero _ (by
            dsimp only [μ, x₃]; rw [baryCoord_baryPoint (stdSimplex 3) _ hwt₃_sum w]
            exact (hwt₃_pos w).ne')
        exact (mul_eq_zero.mp hg_x₃).resolve_left hprod_ne
      have hg_T0 : ∀ y₃ : Fin 3 → ℝ, g_T.1 y₃ = 0 := fun y₃ ↦ by
        rw [hgh_T y₃, show h_T y₃ = 0 from congrFun (congrArg Subtype.val hh0) y₃, mul_zero]
      have hg_face0 : ∀ x ∈ ((stdSimplex 4).faceOpposite v).closedInterior, g x = 0 :=
        eq_zero_on_faceOpposite_of_comp_simplexParamMap v hT hg_T0
      have hd_v_bary : (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) v).linear d_v ≠ 0 :=
        hd_v
      obtain ⟨⟨g', hg'mem, hgg'⟩, _⟩ := exists_polyFunSubmodule_pow_mul_baryCoord_of_faceOpposite
        (r := 1) (stdSimplex 4) (Module.finrank_fin_fun ℝ) v hg_mem hd_v_bary
        fun j hj x hx ↦ by
          obtain rfl : j = 0 := Nat.lt_one_iff.mp hj; simpa using hg_face0 x hx
      refine ⟨g', by rwa [show k - (i + 1) = (k - i) - 1 by omega], fun y ↦ ?_⟩
      have hgg'y : g y = lam_v y ^ 1 * g' y := hgg' y
      rw [hpg y, hgg'y, pow_one, pow_succ]; ring
  obtain ⟨g, hg_mem, hpg⟩ := houter (m + 1) le_rfl
  let q : EuclideanSpace ℝ (Fin 4) → ℝ := fun x ↦ g (A.symm x)
  have hq_mem : q ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) (k - (m + 1)) := by
    obtain ⟨P, hP, hgP⟩ := (Module.mem_polyFunSubmodule_iff_of_affineEquiv
      (AffineEquiv.refl ℝ (Fin 4 → ℝ))).mp hg_mem
    exact (Module.mem_polyFunSubmodule_iff_of_affineEquiv A.symm).mpr
      ⟨P, hP, fun x ↦ by simpa using hgP (A.symm x)⟩
  have hpx : ∀ x : EuclideanSpace ℝ (Fin 4),
      p.1 x = (baryCoord S finrank_euclideanSpace_fin v x) ^ (m + 1) * q x := fun x ↦ by
    have hp_eq := hpg (A.symm x)
    rw [show p_std (A.symm x) = p.1 x by simp [p_std, A.apply_symm_apply]] at hp_eq
    have hlam_eq : lam_v (A.symm x) = baryCoord S finrank_euclideanSpace_fin v x := by
      change baryCoord (stdSimplex 4) _ v (A.symm x) = _
      rw [← baryCoord_refAffineEquiv4D S finrank_euclideanSpace_fin v (A.symm x),
        A.apply_symm_apply]
    rwa [hlam_eq] at hp_eq
  refine ⟨⟨q, hq_mem, hpx⟩, fun r hr x hx ↦ ?_⟩
  rw [show p.1 = fun z ↦ (baryCoord S finrank_euclideanSpace_fin v z) ^ (m + 1) * q z from
    funext hpx]
  exact iteratedFDeriv_pow_mul_eq_zero_of_eq_zero
    ⟨baryCoord S finrank_euclideanSpace_fin v,
      (baryCoord S finrank_euclideanSpace_fin v).continuous_of_finiteDimensional⟩
    (baryCoord_eq_zero_of_mem_faceOpposite S finrank_euclideanSpace_fin v hx)
    (by omega) (contDiff_of_mem_polyFunSubmodule hq_mem _).contDiffAt

/-- **Full 4D bubble factorization (`(3.10)`)**: if `1 ≤ m`, `16 * m + 1 ≤ k`, and
`p ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k` vanishes on blocks 1–4 of `dof4DLM S m k`
(vertices, edges, face-triangles, and face-tetrahedra), then `p` is divisible by
`∏ v : Fin 5, (baryCoord S _ v) ^ (m + 1)` with quotient in `polyFunSubmodule _ (k - 5 * m - 5)`,
and all `r ≤ m` Fréchet derivatives vanish on every facet `(S.faceOpposite v).closedInterior`. -/
theorem bubble_factor_of_dof4D_boundary_zero
    (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4) {m k : ℕ} (hm : 1 ≤ m)
    (hk : 16 * m + 1 ≤ k) {p : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k}
    (hvert : ∀ (v : Fin 5) (α : VertexJetMulti 4 (8 * m + 1)),
      dof4DLM S m k (Sum.inl ⟨v, α⟩) p.1 = 0)
    (hedge : ∀ (e : SimplexEdge 4) (j' : Fin (4 * m + 1)) (β : SimplexBaryIndex 2 j')
      (a : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'))),
      dof4DLM S m k (Sum.inr (Sum.inl ⟨e, j', β, a⟩)) p.1 = 0)
    (hfaceTri : ∀ (F : SimplexFaceTri4D) (i : Fin (2 * m + 1)) (β : SimplexBaryIndex 1 i.1)
      (a : TruncSet2D (k - 12 * m - 3 + 2 * i) (i - 1)),
      dof4DLM S m k (Sum.inr (Sum.inr (Sum.inl ⟨F, i, β, a⟩))) p.1 = 0)
    (hfaceTet : ∀ (T : SimplexFaceTet4D) (i : Fin (m + 1))
      (a : TruncSet3D (k - 8 * m - 4 + 3 * i) (2 * m + 2 * i - 2) (i - 1)),
      dof4DLM S m k (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨T, i, a⟩)))) p.1 = 0) :
    (∃ g ∈ Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) (k - 5 * m - 5),
      ∀ x : EuclideanSpace ℝ (Fin 4),
        p.1 x = (∏ v : Fin 5, (baryCoord S finrank_euclideanSpace_fin v x) ^ (m + 1)) * g x) ∧
      (∀ (v : Fin 5) (r : ℕ), r ≤ m →
        ∀ x ∈ (S.faceOpposite v).closedInterior, iteratedFDeriv ℝ r p.1 x = 0) := by
  have hfac : ∀ v : Fin 5, ∀ r ≤ m, ∀ x ∈ (S.faceOpposite v).closedInterior,
      iteratedFDeriv ℝ r p.1 x = 0 := fun v ↦
    (facet_bubble_factor_of_dof4D_face_zero S hm hk v (fun u _ ↦ hvert u)
      (fun e _ ↦ hedge e) (fun F _ ↦ hfaceTri F) (fun T _ ↦ hfaceTet T)).2
  let n_vec : Fin 5 → EuclideanSpace ℝ (Fin 4) := fun v ↦
    subsimplexNormalBasis 4 1 (S.points '' (({v}ᶜ : Finset (Fin 5)) : Set (Fin 5))) 0
  have hn_trans : ∀ v : Fin 5,
      (baryCoord S finrank_euclideanSpace_fin v).linear (n_vec v) ≠ 0 :=
    baryCoord_linear_subsimplexNormalBasis_faceOpposite_ne_zero S
  have hvan : ∀ (v : Fin 5) (j : ℕ), j < m + 1 →
      ∀ x ∈ (S.faceOpposite v).closedInterior,
        TauCeti.iteratedFDerivAlong ℝ (List.replicate j (n_vec v)) p.1 x = 0 := by
    intro v j hj x hx
    have hfull := hfac v j (Nat.lt_succ_iff.mp hj) x hx
    rw [← (List.ext_getElem (by simp) fun _ _ _ ↦ by simp :
        List.ofFn (fun _ : Fin j ↦ n_vec v) = List.replicate j (n_vec v)),
      TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv
        ((contDiff_of_mem_polyFunSubmodule p.2 ∞).of_le
          (WithTop.coe_le_coe.mpr le_top)) _ x, hfull]
    simp
  obtain ⟨⟨g, hg_mem, hpg⟩, _⟩ := exists_polyFunSubmodule_bubble_mul_of_faceOpposite
    (r := m + 1) S finrank_euclideanSpace_fin p.2 n_vec hn_trans hvan
  exact ⟨⟨g, by rwa [show k - 5 * m - 5 = k - (4 + 1) * (m + 1) by omega], hpg⟩, hfac⟩

/-- **Theorem 3.1 (4D unisolvency)**: for `1 ≤ m` and `16 * m + 1 ≤ k`, `dof4DLM S m k` is
unisolvent on `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k`. -/
theorem theorem3_1_isUnisolvent_4D (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k).IsUnisolvent (dof4DLM S m k) := by
  have hfin : Module.finrank ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k) =
      Fintype.card (DofIdx4D m k) := by
    rw [finrank_polyFunSubmodule_eq_dimPoly, card_dofIdx4D_eq_dimPoly hm hk]
  rw [Submodule.isUnisolvent_iff_forall_eq_zero _ hfin]
  intro p hp hzero
  let p_sub : Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k := ⟨p, hp⟩
  have h_all : ∀ idx, dof4DLM S m k idx p_sub.1 = 0 := hzero
  obtain ⟨⟨g, hg_mem, hpg⟩, _⟩ := bubble_factor_of_dof4D_boundary_zero S hm hk
    (fun v α ↦ h_all (Sum.inl ⟨v, α⟩))
    (fun e j' β a ↦ h_all (Sum.inr (Sum.inl ⟨e, j', β, a⟩)))
    (fun F i β a ↦ h_all (Sum.inr (Sum.inr (Sum.inl ⟨F, i, β, a⟩))))
    (fun T i a ↦ h_all (Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨T, i, a⟩)))))
  let A := S.refAffineEquiv finrank_euclideanSpace_fin
  let p_std : Module.polyFunSubmodule (Fin 4 → ℝ) k :=
    ⟨fun y ↦ p_sub.1 (A y), comp_refAffineEquiv_mem_polyFunSubmodule S _ p_sub.2⟩
  let g_std : (Fin 4 → ℝ) → ℝ := fun y ↦ g (A y)
  have hg_std_mem : g_std ∈ Module.polyFunSubmodule (Fin 4 → ℝ) (k - 5 * m - 5) :=
    comp_refAffineEquiv_mem_polyFunSubmodule S _ hg_mem
  have hp_std_ker : p_std ∈ LinearMap.ker
      (simplexJetLM 4 (by decide) k (8 * m + 1) (4 * m + 1)) := by
    refine pullback_mem_ker_simplexJetLM_of_euclidean_jets (d := 4) (c := 8 * m + 1)
      (w := 4 * m + 1) (by decide) (by omega) (by omega) S (p := p_sub)
      (fun v α ↦ by
        have h := h_all (Sum.inl ⟨v, α⟩)
        simpa [polyDirJetLM_apply, dof4DLM_apply_of_mem_polyFunSubmodule S m k _ p_sub.2] using h)
      (fun e j' β a ↦ by
        have hN : Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1) =
            Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1) := congrArg Int.toNat (by push_cast; ring)
        let a' : EdgeInteriorIdx (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) :=
          ⟨a.1, hN ▸ a.2.1, a.2.2⟩
        have h := h_all (Sum.inr (Sum.inl ⟨e, j', β, a'⟩))
        rw [dof4DLM_apply_of_mem_polyFunSubmodule S m k _ p_sub.2, dof4DNode_edge,
          dof4DDirs_edge] at h
        have hwt : edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1)) a.1 =
            edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) a'.1 := by
          change edgeInteriorWeights (Int.toNat ((k : ℤ) - 2 * ↑(8 * m + 1) + 1 + j'.1)) a.1 =
            edgeInteriorWeights (Int.toNat ((k : ℤ) - 16 * m - 1 + j'.1)) a.1
          congr 1
        rw [polyDirJetLM_apply, hwt]; exact h)
  have hpg_std : ∀ y : Fin 4 → ℝ, p_std.1 y =
      (∏ v : Fin 5, (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) v y) ^ (m + 1)) *
        g_std y := fun y ↦ by
    change p_sub.1 (A y) = _
    rw [hpg (A y)]
    congr 1; refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [baryCoord_refAffineEquiv4D]
  have hdeg5 : k - (4 + 1) * (m + 1) = k - 5 * m - 5 := by omega
  let g_std_sub : Module.polyFunSubmodule (Fin 4 → ℝ) (k - 5 * m - 5) := ⟨g_std, hg_std_mem⟩
  have hg_std_ker : g_std_sub ∈ LinearMap.ker
      (simplexJetLM 4 (by decide) (k - 5 * m - 5) (4 * m - 3) (m - 2)) := by
    have hker' := bubble_mem_ker_simplexJetLM (n := 4) (r := m + 1) (by decide)
      ⟨by omega, by omega⟩ hp_std_ker (hdeg5.symm ▸ hg_std_mem) (fun _ ↦ by omega)
      (fun _ ↦ by omega) hpg_std
    have hc4 : (8 * m + 1) - 4 * (m + 1) = 4 * m - 3 := by omega
    have hw4 : (4 * m + 1) - (4 - 1) * (m + 1) = m - 2 := by omega
    exact mem_ker_simplexJetLM_congr4D (by decide) hdeg5 hc4 hw4 rfl hker'
  have hwc4 : m - 2 ≤ 4 * m - 3 := by omega
  have hcw4 : 2 * (m - 2) ≤ (4 * m - 3) + 1 := by omega
  have hcd4 : 2 * (4 * m - 3) ≤ (k - 5 * m - 5) + 1 := by omega
  have huni4 := isUnisolvent_ker4D_truncWeights4D hwc4 hcw4 hcd4
  have hg0 : g_std_sub = 0 := by
    refine (Submodule.isUnisolvent_iff_forall_eq_zero _ huni4.finrank_eq).mp huni4
      g_std_sub hg_std_ker fun b ↦ ?_
    let wt₄ := truncWeights4D (k - 5 * m - 5) (4 * m - 3) (m - 2) b.1
    have hwt₄_sum := sum_truncWeights4D hwc4 hcw4 hcd4 b
    have hwt₄_pos := truncWeights4D_pos hwc4 hcw4 hcd4 b
    have hpt : A (baryPoint (stdSimplex 4) wt₄) = baryPoint S wt₄ :=
      refAffineEquiv_baryPoint S finrank_euclideanSpace_fin hwt₄_sum
    have hsimp := h_all (Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))
    rw [dof4DLM_apply_of_mem_polyFunSubmodule S m k _ p_sub.2, dof4DNode_simplex,
      dof4DDirs_simplex, TauCeti.iteratedFDerivAlong_nil, ← hpt] at hsimp
    change p_std.1 (baryPoint (stdSimplex 4) wt₄) = 0 at hsimp
    rw [hpg_std] at hsimp
    have hprod_ne : (∏ v : Fin 5,
        (baryCoord (stdSimplex 4) (Module.finrank_fin_fun ℝ) v
          (baryPoint (stdSimplex 4) wt₄)) ^ (m + 1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero _ (by
        rw [baryCoord_baryPoint (stdSimplex 4) _ hwt₄_sum v]; exact (hwt₄_pos v).ne')
    exact (mul_eq_zero.mp hsimp).resolve_left hprod_ne
  ext x
  have hx := hpg x
  have hg_x : g x = g_std (A.symm x) := by simp [g_std, A.apply_symm_apply]
  have hg_zero : g_std (A.symm x) = 0 := congrFun (congrArg Subtype.val hg0) (A.symm x)
  change p x = 0
  rw [show p x = p_sub.1 x from rfl, hx, hg_x, hg_zero, mul_zero]

/-- Dual nodal basis of `Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k` for
4D $C^m$-$P_k^{(4)}$ (`1 ≤ m`, `16 * m + 1 ≤ k`). -/
@[nolint defsWithUnderscore]
noncomputable def nodalBasis4D (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    Module.Basis (DofIdx4D m k) ℝ (Module.polyFunSubmodule (EuclideanSpace ℝ (Fin 4)) k) :=
  (theorem3_1_isUnisolvent_4D S hm hk).nodalBasis

theorem nodalBasis4D_def (S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 4)) 4)
    {m k : ℕ} (hm : 1 ≤ m) (hk : 16 * m + 1 ≤ k) :
    nodalBasis4D S hm hk = (theorem3_1_isUnisolvent_4D S hm hk).nodalBasis := by rfl

end Papers.arxiv_2202_05837
