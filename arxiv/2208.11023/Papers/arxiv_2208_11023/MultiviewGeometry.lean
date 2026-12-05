module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changqing Xu, Kaijie Xu, Jun Wang, Jingxuan
   Bai, "Grassmann Tensors and their applications in geometry", arXiv:2208.11023v1,
   https://arxiv.org/abs/2208.11023v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11023.MatrixWedge
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import PaperLib.Optimization.IntegerProgramming.Basic
public import PaperLib.Geometry.Convex.Zonotope
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Boundary
import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Grassmann Tensors: Applications in Multiview Geometry and Polytopes

This module formalizes Section 3 (`main.tex`, lines 550–744) of Changqing Xu, Kaijie Xu, Jun
Wang, and Jingxuan Bai, *Grassmann Tensors and their Applications in Multiview Geometry*
(`arXiv:2208.11023`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.11023».epipolar_eq_multilinearContract`,
  `Papers.«arxiv-2208.11023».epipolar_eq_zero_iff_multilinearContract`: equivalence of the
  fundamental-matrix epipolar constraint `(x')ᵀ F x = 0` (`\label{eq3-1}`) and tensor mode
  contraction `F ×₁ x' ×₂ x = 0` (`\label{eq3-2}`).
* `Papers.«arxiv-2208.11023».not_isCollinear_triple_iff_linearIndependent`,
  `Papers.«arxiv-2208.11023».prop3_1`, `Papers.«arxiv-2208.11023».prop3_1_proj`: Proposition 3.1
  (`\label{p3-1}`) characterizing incidence with the projective plane spanned by three
  non-collinear points in `ℙ³` via `det [X, X₁, X₂, X₃] = 0`.
* `Papers.«arxiv-2208.11023».lastModeVecContract_grassmannTensor_three_eq_zero_iff`,
  `Papers.«arxiv-2208.11023».thm3_2_unique_projective_intersection`: Theorem 3.2
  (`\label{th3-2}`, `\label{eqt3-3}`–`\label{eqt3-4}`) characterizing the unique intersection point
  of three general-position planes in `ℙ³` by `(α₁ ∧ α₂ ∧ α₃) x = 0`.
* `Papers.«arxiv-2208.11023».cor3_3_plane_covector`,
  `Papers.«arxiv-2208.11023».cor3_3_point_incidence_wedge`,
  `Papers.«arxiv-2208.11023».not_co3_3_point_incidence_iff_contract_zero`: repaired dual forms of
  Corollary 3.3 (`\label{co3-3}`) together with a genuine `ℝ³` counterexample to the literal point
  incidence claim `𝒜 x = 0`.
* `Papers.«arxiv-2208.11023».pluckerMatrix_eq_mul_elementaryAntisym2_mul_transpose`,
  `Papers.«arxiv-2208.11023».pluckerMatrix_mulVec_eq_zero_iff`,
  `Papers.«arxiv-2208.11023».pluckerMatrix_linearComb`, `Papers.«arxiv-2208.11023».thm3_5`:
  Theorem 3.5 (`\label{th3-5}`, `\label{eq3-5}`–`\label{eq3-8}`) on equivalence of Plücker
  matrices under `GL₂`.
* `Papers.«arxiv-2208.11023».gramSchmidt_pluckerMatrix_orthonormal`,
  `Papers.«arxiv-2208.11023».gramSchmidt_pluckerMatrix_eq_smul`,
  `Papers.«arxiv-2208.11023».not_exists_orthonormal_pluckerMatrix_eq`: Gram–Schmidt
  orthonormalization (`\label{eq3-9}`, lines 646–657) and scale factor analysis.
* `Papers.«arxiv-2208.11023».pluckerMatrix_mulVec_left_of_orthonormal`,
  `Papers.«arxiv-2208.11023».pluckerMatrix_mulVec_right_of_orthonormal`,
  `Papers.«arxiv-2208.11023».pluckerMatrix_complex_eigenvectors`,
  `Papers.«arxiv-2208.11023».not_pluckerMatrix_eq_reflection`,
  `Papers.«arxiv-2208.11023».not_complex_eigenvectors_unit_norm`: true action and complex
  eigenpairs of orthonormal Plücker matrices (`\label{th3-6}` proof) together with a counterexample
  to the claim that `P[X, Y]` is a reflection (`Submodule.reflection`).
* `Papers.«arxiv-2208.11023».prop3_7_mem_iff`,
  `Papers.«arxiv-2208.11023».prop3_7_unique_skewSymm`,
  `Papers.«arxiv-2208.11023».prop3_7_unique_pluckerMatrix`: Proposition 3.7 (`\label{p3-7}`) on
  the Plücker matrix of the intersection line of two planes and its uniqueness up to scaling.
* `Papers.«arxiv-2208.11023».isConvexPolyhedron_transpose_halfspacePolyhedron`,
  `Papers.«arxiv-2208.11023».isPolytope_transpose_halfspacePolyhedron_of_isBounded`,
  `Papers.«arxiv-2208.11023».thm3_9_repaired`,
  `Papers.«arxiv-2208.11023».not_th3_9_frontier_eq_grassmann_zero`: polytope representations
  (`\label{eq3-16}`), repaired Theorem 3.9 (`\label{th3-9}`, `\label{eq3-17}`) characterizing
  `ker Aᵀ`, and the unit-square counterexample to the literal polytope-boundary claim.

## Source correspondence

* Section 3 (`main.tex`, lines 550–744):
  - Equations `\label{eq3-1}`, `\label{eq3-2}`: `epipolar_eq_multilinearContract`.
  - Proposition `\label{p3-1}`: `prop3_1`, `prop3_1_proj`.
  - Theorem `\label{th3-2}` (`\label{eqt3-3}`, `\label{eqt3-4}`):
    `lastModeVecContract_grassmannTensor_three_eq_zero_iff`,
    `thm3_2_unique_projective_intersection`.
  - Corollary `\label{co3-3}`: `cor3_3_plane_covector`, `cor3_3_point_incidence_wedge`,
    `not_co3_3_point_incidence_iff_contract_zero`.
  - Theorem `\label{th3-5}` (`\label{eq3-5}`–`\label{eq3-8}`):
    `pluckerMatrix_eq_mul_elementaryAntisym2_mul_transpose`, `pluckerMatrix_mulVec_eq_zero_iff`,
    `pluckerMatrix_linearComb`, `thm3_5`.
  - Gram–Schmidt (`\label{eq3-9}`, lines 646–657): `gramSchmidt_pluckerMatrix_orthonormal`,
    `gramSchmidt_pluckerMatrix_eq_smul`, `not_exists_orthonormal_pluckerMatrix_eq`.
  - Theorem `\label{th3-6}`: `pluckerMatrix_mulVec_left_of_orthonormal`,
    `pluckerMatrix_mulVec_right_of_orthonormal`, `pluckerMatrix_complex_eigenvectors`,
    `not_pluckerMatrix_eq_reflection`, `not_complex_eigenvectors_unit_norm`.
  - Proposition `\label{p3-7}`: `prop3_7_mem_iff`, `prop3_7_unique_skewSymm`,
    `prop3_7_unique_pluckerMatrix`.
  - Polytopes & Theorem `\label{th3-9}` (`\label{eq3-16}`, `\label{eq3-17}`):
    `isConvexPolyhedron_transpose_halfspacePolyhedron`,
    `isPolytope_transpose_halfspacePolyhedron_of_isBounded`, `thm3_9_repaired`,
    `not_th3_9_frontier_eq_grassmann_zero`.

## Formalization notes

1. Corollary 3.3 (`main.tex`, lines 595–598): by projective duality from Theorem 3.2,
   `(α₁ ∧ α₂ ∧ α₃) π = 0` characterizes the plane covector `π`, whereas point incidence on `π`
   is characterized by `(α₁ ∧ α₂ ∧ α₃) ∧ x = 0`; the literal claim that point incidence is
   `𝒜 x = 0` fails (`not_co3_3_point_incidence_iff_contract_zero`).
2. Section 3 (`main.tex`, line 650): orthonormalizing `X, Y` via Gram–Schmidt yields
   `P[X, Y] = (‖X‖ * ‖Ȳ‖) • P[X', Y']`, not literal matrix equality `P[X, Y] = P[X', Y']`
   (`not_exists_orthonormal_pluckerMatrix_eq`).
3. Theorem 3.6 (`main.tex`, lines 659–671): for orthonormal `X, Y`, `P[X, Y]` is a rank-2
   skew-symmetric partial rotation (`P X = -Y`, `P Y = X`, `P² = -I` on `span{X, Y}`, `0` on
   `span{X, Y}ᗮ`), not a reflection (`not_pluckerMatrix_eq_reflection`); moreover the complex
   eigenvectors `X ± i Y` are orthogonal with norm `√2`, not unit norm `1`
   (`not_complex_eigenvectors_unit_norm`).
4. Theorem 3.9 (`main.tex`, lines 725–743): `(a^{i₁} ∧ ⋯ ∧ a^{i_r}) x = 0` characterizes
   `ker Aᵀ = {x | Aᵀ x = 0}` (`thm3_9_repaired`), not the topological or intrinsic boundary of
   the polytope `W(A, b) = {x | Aᵀ x ≤ b}` (`not_th3_9_frontier_eq_grassmann_zero`).
-/

public section

open scoped BigOperators Matrix RealInnerProductSpace InnerProductSpace
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2208_11023

/-! ### 1. Fundamental matrix epipolar constraint (`eq3-1`, `eq3-2`) -/

/-- Equivalence between the epipolar bilinear form `(x')ᵀ F x` (`\label{eq3-1}`) and the
2-mode tensor contraction `F ×₁ x' ×₂ x` (`\label{eq3-2}`) via `Matrix.multilinearContract`. -/
theorem epipolar_eq_multilinearContract {R : Type*} [CommSemiring R] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) R) (x' x : Fin n → R) :
    x' ⬝ᵥ (F *ᵥ x) =
      Matrix.multilinearContract
        (fun k : Fin 2 ↦ ![Matrix.of fun (_ : Fin 1) ↦ x', Matrix.of fun (_ : Fin 1) ↦ x] k)
        ((matrixTensorEquiv R n).symm F) (fun _ ↦ 0) := by
  rw [Matrix.multilinearContract_def]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let e : (Fin n × Fin n) ≃ (Fin 2 → Fin n) :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun σ ↦ (σ 0, σ 1)
      left_inv := fun ⟨a, b⟩ ↦ rfl
      right_inv := fun σ ↦ by ext k; fin_cases k <;> rfl }
  refine Fintype.sum_equiv e (fun p : Fin n × Fin n ↦ x' p.1 * (F p.1 p.2 * x p.2))
    (fun σ : Fin 2 → Fin n ↦
      (∏ k : Fin 2, (![Matrix.of fun (_ : Fin 1) ↦ x', Matrix.of fun (_ : Fin 1) ↦ x] k) 0 (σ k)) *
        (matrixTensorEquiv R n).symm F σ)
    fun p ↦ ?_
  simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.of_apply, matrixTensorEquiv_symm_apply]
  ring

/-- Tensor-form epipolar constraint (`\label{eq3-1}`, `\label{eq3-2}`):
`(x')ᵀ F x = 0 ↔ F ×₁ x' ×₂ x = 0`. -/
theorem epipolar_eq_zero_iff_multilinearContract {R : Type*} [CommSemiring R] {n : ℕ}
    (F : Matrix (Fin n) (Fin n) R) (x' x : Fin n → R) :
    x' ⬝ᵥ (F *ᵥ x) = 0 ↔
      Matrix.multilinearContract
        (fun k : Fin 2 ↦ ![Matrix.of fun (_ : Fin 1) ↦ x', Matrix.of fun (_ : Fin 1) ↦ x] k)
        ((matrixTensorEquiv R n).symm F) (fun _ ↦ 0) = 0 := by
  rw [epipolar_eq_multilinearContract]

/-! ### 2. Projective planes and Proposition 3.1 (`p3-1`) -/

private lemma submodule_span_mk_triple {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {v₁ v₂ v₃ : V} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (h₃ : v₃ ≠ 0) :
    (Projectivization.Subspace.span
      ({Projectivization.mk K v₁ h₁, Projectivization.mk K v₂ h₂,
        Projectivization.mk K v₃ h₃} : Set (ℙ K V))).submodule =
      Submodule.span K (Set.range ![v₁, v₂, v₃]) := by
  rw [Projectivization.Subspace.submodule_span]
  have hrange : Set.range ![v₁, v₂, v₃] = {v₁, v₂, v₃} := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rw [hrange]
  apply le_antisymm
  · refine iSup₂_le fun p hp ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with hp₁ | hp₂ | hp₃
    · rw [hp₁, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [hp₂, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    · rw [hp₃, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  · rw [Submodule.span_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with hx₁ | hx₂ | hx₃
    · rw [hx₁]
      refine le_iSup₂ (f := fun (p : ℙ K V)
        (_ : p ∈ ({Projectivization.mk K v₁ h₁, Projectivization.mk K v₂ h₂,
          Projectivization.mk K v₃ h₃} : Set (ℙ K V))) ↦ p.submodule)
        (Projectivization.mk K v₁ h₁) (Set.mem_insert _ _) ?_
      rw [Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    · rw [hx₂]
      refine le_iSup₂ (f := fun (p : ℙ K V)
        (_ : p ∈ ({Projectivization.mk K v₁ h₁, Projectivization.mk K v₂ h₂,
          Projectivization.mk K v₃ h₃} : Set (ℙ K V))) ↦ p.submodule)
        (Projectivization.mk K v₂ h₂)
        (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) ?_
      rw [Projectivization.submodule_mk]
      exact Submodule.subset_span rfl
    · rw [hx₃]
      refine le_iSup₂ (f := fun (p : ℙ K V)
        (_ : p ∈ ({Projectivization.mk K v₁ h₁, Projectivization.mk K v₂ h₂,
          Projectivization.mk K v₃ h₃} : Set (ℙ K V))) ↦ p.submodule)
        (Projectivization.mk K v₃ h₃)
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) ?_
      rw [Projectivization.submodule_mk]
      exact Submodule.subset_span rfl

/-- Three projective points in `ℙ K V` are non-collinear (in general position) if and only if
their homogeneous coordinate representatives are linearly independent. -/
theorem not_isCollinear_triple_iff_linearIndependent {K : Type*} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {v₁ v₂ v₃ : V} (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0) (h₃ : v₃ ≠ 0) :
    ¬ Projectivization.IsCollinear
        ({Projectivization.mk K v₁ h₁, Projectivization.mk K v₂ h₂,
          Projectivization.mk K v₃ h₃} : Set (ℙ K V)) ↔
      LinearIndependent K ![v₁, v₂, v₃] := by
  rw [Projectivization.isCollinear_iff_span, submodule_span_mk_triple]
  have hfin : Module.Finite K (Submodule.span K (Set.range ![v₁, v₂, v₃])) :=
    Module.Finite.span_of_finite K (Set.finite_range _)
  rw [and_iff_right hfin]
  constructor
  · intro hgt
    have hge : 3 ≤ Module.finrank K (Submodule.span K (Set.range ![v₁, v₂, v₃])) := by omega
    have hle : Module.finrank K (Submodule.span K (Set.range ![v₁, v₂, v₃])) ≤ 3 := by
      have hrange : Submodule.span K (Set.range ![v₁, v₂, v₃]) =
          LinearMap.range (Fintype.linearCombination K ![v₁, v₂, v₃]) := by
        rw [Fintype.range_linearCombination]
      rw [hrange]
      exact le_trans (LinearMap.finrank_range_le _) (by simp)
    have heq : Module.finrank K (Submodule.span K (Set.range ![v₁, v₂, v₃])) =
        Fintype.card (Fin 3) := by
      simpa using le_antisymm hle hge
    exact linearIndependent_iff_card_eq_finrank_span.mpr heq.symm
  · intro hli hle
    have hcard : Module.finrank K (Submodule.span K (Set.range ![v₁, v₂, v₃])) = 3 := by
      simpa using finrank_span_eq_card hli
    omega

/-- Proposition 3.1 (`\label{p3-1}`): let `X₁, X₂, X₃ ∈ K⁴` represent three non-collinear points
in `ℙ³(K)`. Then `X ∈ K⁴` lies in the projective plane determined by `X₁, X₂, X₃` if and only if
`det [X, X₁, X₂, X₃] = 0`. -/
theorem prop3_1 {K : Type*} [Field K] {X₁ X₂ X₃ : Fin 4 → K}
    (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0) (h₃ : X₃ ≠ 0)
    (hnc : ¬ Projectivization.IsCollinear
      ({Projectivization.mk K X₁ h₁, Projectivization.mk K X₂ h₂,
        Projectivization.mk K X₃ h₃} : Set (ℙ K (Fin 4 → K))))
    (X : Fin 4 → K) :
    X ∈ (Projectivization.Subspace.span
      ({Projectivization.mk K X₁ h₁, Projectivization.mk K X₂ h₂,
        Projectivization.mk K X₃ h₃} : Set (ℙ K (Fin 4 → K)))).submodule ↔
      (Matrix.of fun i j : Fin 4 ↦ ![X, X₁, X₂, X₃] j i).det = 0 := by
  have hli : LinearIndependent K ![X₁, X₂, X₃] :=
    (not_isCollinear_triple_iff_linearIndependent h₁ h₂ h₃).mp hnc
  rw [submodule_span_mk_triple]
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j : Fin 4 ↦ ![X, X₁, X₂, X₃] j i
  have hMcols : M.col = ![X, X₁, X₂, X₃] := by
    ext j i; rfl
  have hdet_iff : M.det = 0 ↔ ¬ LinearIndependent K ![X, X₁, X₂, X₃] := by
    constructor
    · intro hdet hli4
      have hu : IsUnit M.det := by
        rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit, hMcols]
        exact hli4
      exact hu.ne_zero hdet
    · intro hdep
      exact Matrix.det_eq_zero_of_not_linearIndependent_cols (hMcols.symm ▸ hdep)
  rw [hdet_iff]
  have hcons : LinearIndependent K ![X, X₁, X₂, X₃] ↔
      X ∉ Submodule.span K (Set.range ![X₁, X₂, X₃]) := by
    have hvec : (![X, X₁, X₂, X₃] : Fin 4 → Fin 4 → K) = Matrix.vecCons X ![X₁, X₂, X₃] := rfl
    rw [hvec, linearIndependent_iff_notMem_span]
    constructor
    · intro h
      have h0 := h 0
      have hsub : Set.range ![X₁, X₂, X₃] ⊆
          Matrix.vecCons X ![X₁, X₂, X₃] '' (Set.univ \ {(0 : Fin 4)}) := by
        rintro y ⟨k, rfl⟩
        exact ⟨k.succ, ⟨trivial, Fin.succ_ne_zero k⟩, rfl⟩
      exact fun hx ↦ h0 (Submodule.span_mono hsub hx)
    · intro hx i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · have heq : Matrix.vecCons X ![X₁, X₂, X₃] '' (Set.univ \ {(0 : Fin 4)}) =
            Set.range ![X₁, X₂, X₃] := by
          ext y
          simp only [Set.mem_image, Set.mem_sdiff, Set.mem_univ, Set.mem_singleton_iff, true_and,
            Set.mem_range]
          constructor
          · rintro ⟨j, hj, rfl⟩
            refine ⟨j.pred hj, ?_⟩
            fin_cases j
            · exact (hj rfl).elim
            · rfl
            · rfl
            · rfl
          · rintro ⟨k, rfl⟩
            exact ⟨k.succ, Fin.succ_ne_zero k, rfl⟩
        rw [heq]
        exact hx
      · intro hmem
        have hmem_span : (![X₁, X₂, X₃] k) ∈
            Submodule.span K (insert X ((![X₁, X₂, X₃]) '' (Set.univ \ {k}))) := by
          have hsub : Matrix.vecCons X ![X₁, X₂, X₃] '' (Set.univ \ {k.succ}) ⊆
              insert X ((![X₁, X₂, X₃]) '' (Set.univ \ {k})) := by
            rintro y ⟨j, ⟨_, hj⟩, rfl⟩
            rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨m, rfl⟩
            · exact Set.mem_insert _ _
            · exact Set.mem_insert_of_mem _
                ⟨m, ⟨trivial, fun hm ↦ hj (congr_arg Fin.succ hm)⟩, rfl⟩
          exact Submodule.span_mono hsub hmem
        rw [Submodule.mem_span_insert] at hmem_span
        rcases hmem_span with ⟨c, y, hy, hyeq⟩
        by_cases hc : c = 0
        · rw [hc, zero_smul, zero_add] at hyeq
          rw [← hyeq] at hy
          exact linearIndependent_iff_notMem_span.mp hli k hy
        · have hx_mem : X ∈ Submodule.span K (Set.range ![X₁, X₂, X₃]) := by
            have hy_range : y ∈ Submodule.span K (Set.range ![X₁, X₂, X₃]) :=
              Submodule.span_mono (Set.image_subset_range _ _) hy
            have hk_range : ![X₁, X₂, X₃] k ∈ Submodule.span K (Set.range ![X₁, X₂, X₃]) :=
              Submodule.subset_span ⟨k, rfl⟩
            have hcx : c • X = ![X₁, X₂, X₃] k - y := by
              rw [hyeq]; abel
            have hcx_mem : c • X ∈ Submodule.span K (Set.range ![X₁, X₂, X₃]) := by
              rw [hcx]; exact Submodule.sub_mem _ hk_range hy_range
            have := Submodule.smul_mem _ c⁻¹ hcx_mem
            simpa [hc] using this
          exact hx hx_mem
  rw [hcons, not_not]

/-- Projective-point form of Proposition 3.1 (`\label{p3-1}`). -/
theorem prop3_1_proj {K : Type*} [Field K] {X₁ X₂ X₃ X : Fin 4 → K}
    (h₁ : X₁ ≠ 0) (h₂ : X₂ ≠ 0) (h₃ : X₃ ≠ 0) (hX : X ≠ 0)
    (hnc : ¬ Projectivization.IsCollinear
      ({Projectivization.mk K X₁ h₁, Projectivization.mk K X₂ h₂,
        Projectivization.mk K X₃ h₃} : Set (ℙ K (Fin 4 → K)))) :
    Projectivization.mk K X hX ∈ Projectivization.Subspace.span
      ({Projectivization.mk K X₁ h₁, Projectivization.mk K X₂ h₂,
        Projectivization.mk K X₃ h₃} : Set (ℙ K (Fin 4 → K))) ↔
      (Matrix.of fun i j : Fin 4 ↦ ![X, X₁, X₂, X₃] j i).det = 0 := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ hX]
  exact prop3_1 h₁ h₂ h₃ hnc X

/-! ### 3. Intersection of three planes (Theorem 3.2) and Corollary 3.3 -/

/-- Core algebraic equivalence of Theorem 3.2 (`\label{th3-2}`, `\label{eqt3-3}`–`\label{eqt3-4}`):
over any integral domain `R`, if `α₁, α₂, α₃ : Fin n → R` are linearly independent, then
`(α₁ ∧ α₂ ∧ α₃) x = 0` if and only if `α₁ · x = α₂ · x = α₃ · x = 0`. -/
theorem lastModeVecContract_grassmannTensor_three_eq_zero_iff
    {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {α₁ α₂ α₃ : Fin n → R} (hli : LinearIndependent R ![α₁, α₂, α₃]) (x : Fin n → R) :
    lastModeVecContract (grassmannTensor ![α₁, α₂, α₃]) x = 0 ↔
      α₁ ⬝ᵥ x = 0 ∧ α₂ ⬝ᵥ x = 0 ∧ α₃ ⬝ᵥ x = 0 := by
  rw [lastModeVecContract_grassmannTensor_three]
  constructor
  · intro h0
    have hcyc := grassmannTensor_two_cyclic_linearIndependent hli
    rw [Fintype.linearIndependent_iff] at hcyc
    have hsum : ∑ k : Fin 3, (![α₃ ⬝ᵥ x, α₁ ⬝ᵥ x, α₂ ⬝ᵥ x] : Fin 3 → R) k •
        (![grassmannTensor ![α₁, α₂], grassmannTensor ![α₂, α₃],
          grassmannTensor ![α₃, α₁]] : Fin 3 → UniformTensor R 2 n) k = 0 := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      exact h0
    have hcoeff := hcyc ![α₃ ⬝ᵥ x, α₁ ⬝ᵥ x, α₂ ⬝ᵥ x] hsum
    exact ⟨hcoeff 1, hcoeff 2, hcoeff 0⟩
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

/-- Theorem 3.2 (`\label{th3-2}`): three planes in general position in `ℙ³(K)`, represented by
linearly independent covectors `α₁, α₂, α₃ : Fin 4 → K`, meet at a unique projective point
`p : ℙ K (Fin 4 → K)`, and a nonzero vector `x : Fin 4 → K` represents `p` if and only if
`(α₁ ∧ α₂ ∧ α₃) x = 0`. -/
theorem thm3_2_unique_projective_intersection {K : Type*} [Field K]
    {α₁ α₂ α₃ : Fin 4 → K} (hli : LinearIndependent K ![α₁, α₂, α₃]) :
    ∃! p : ℙ K (Fin 4 → K),
      (∀ x ∈ p.submodule, α₁ ⬝ᵥ x = 0 ∧ α₂ ⬝ᵥ x = 0 ∧ α₃ ⬝ᵥ x = 0) ∧
      (∀ (x : Fin 4 → K) (hx : x ≠ 0),
        Projectivization.mk K x hx = p ↔
          lastModeVecContract (grassmannTensor ![α₁, α₂, α₃]) x = 0) := by
  let M : Matrix (Fin 3) (Fin 4) K := Matrix.of ![α₁, α₂, α₃]
  have hker_mem : ∀ x : Fin 4 → K,
      x ∈ LinearMap.ker M.mulVecLin ↔ α₁ ⬝ᵥ x = 0 ∧ α₂ ⬝ᵥ x = 0 ∧ α₃ ⬝ᵥ x = 0 := by
    intro x
    rw [LinearMap.mem_ker, funext_iff]
    constructor
    · intro h
      exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
  have hrank : Module.finrank K (LinearMap.range M.mulVecLin) = 3 := by
    have hrow : M.rank = 3 := by
      rw [← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols]
      have hcols : (Set.range Mᵀ.col) = Set.range ![α₁, α₂, α₃] := by
        ext v
        simp only [Set.mem_range]
        constructor <;> rintro ⟨i, rfl⟩ <;> exact ⟨i, rfl⟩
      rw [hcols, finrank_span_eq_card hli, Fintype.card_fin]
    simpa [Matrix.rank] using hrow
  have hnullity : Module.finrank K (LinearMap.ker M.mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
    rw [hrank, Module.finrank_fin_fun] at hrn
    omega
  have hne_bot : LinearMap.ker M.mulVecLin ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hnullity
    omega
  rcases Submodule.exists_mem_ne_zero_of_ne_bot hne_bot with ⟨v₀, hv₀_mem, hv₀_ne⟩
  have hker_eq : LinearMap.ker M.mulVecLin = Submodule.span K {v₀} := by
    symm
    refine Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem v₀ _).mpr hv₀_mem) ?_
    rw [finrank_span_singleton hv₀_ne, hnullity]
  refine ⟨Projectivization.mk K v₀ hv₀_ne, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    rw [Projectivization.submodule_mk, ← hker_eq] at hx
    exact (hker_mem x).mp hx
  · intro x hx
    rw [lastModeVecContract_grassmannTensor_three_eq_zero_iff hli, ← hker_mem, hker_eq,
      Submodule.mem_span_singleton, Projectivization.mk_eq_mk_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(u : K), hu⟩
    · rintro ⟨a, ha⟩
      have ha_ne : a ≠ 0 := by
        rintro rfl; simp at ha; exact hx ha.symm
      exact ⟨Units.mk0 a ha_ne, ha⟩
  · rintro q ⟨hq_orth, _⟩
    have hq_sub : q.submodule ≤ LinearMap.ker M.mulVecLin := fun x hx ↦
      (hker_mem x).mpr (hq_orth x hx)
    have hq_rep_mem : q.rep ∈ Submodule.span K {v₀} := by
      rw [← hker_eq]
      apply hq_sub
      have hrep : q.rep ∈ (Projectivization.mk K q.rep q.rep_ne_zero).submodule := by
        rw [Projectivization.submodule_mk]
        exact Submodule.subset_span rfl
      simpa [Projectivization.mk_rep] using hrep
    rcases Submodule.mem_span_singleton.mp hq_rep_mem with ⟨a, ha⟩
    have ha_ne : a ≠ 0 := by
      rintro rfl; simp at ha; exact q.rep_ne_zero ha.symm
    rw [← Projectivization.mk_rep q, Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 a ha_ne, ha⟩

/-- Repaired Corollary 3.3 (`\label{co3-3}`, plane covector part): three non-collinear points
`α₁, α₂, α₃ : Fin 4 → K` uniquely determine a projective plane covector `π ∈ ℙ³(K)` satisfying
`αᵢ · π = 0`, characterized by `(α₁ ∧ α₂ ∧ α₃) π = 0`. -/
theorem cor3_3_plane_covector {K : Type*} [Field K]
    {α₁ α₂ α₃ : Fin 4 → K} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (h₃ : α₃ ≠ 0)
    (hnc : ¬ Projectivization.IsCollinear
      ({Projectivization.mk K α₁ h₁, Projectivization.mk K α₂ h₂,
        Projectivization.mk K α₃ h₃} : Set (ℙ K (Fin 4 → K)))) :
    ∃! q : ℙ K (Fin 4 → K),
      (∀ π ∈ q.submodule, α₁ ⬝ᵥ π = 0 ∧ α₂ ⬝ᵥ π = 0 ∧ α₃ ⬝ᵥ π = 0) ∧
      (∀ (π : Fin 4 → K) (hπ : π ≠ 0),
        Projectivization.mk K π hπ = q ↔
          lastModeVecContract (grassmannTensor ![α₁, α₂, α₃]) π = 0) :=
  thm3_2_unique_projective_intersection
    ((not_isCollinear_triple_iff_linearIndependent h₁ h₂ h₃).mp hnc)

/-- Repaired Corollary 3.3 (`\label{co3-3}`, point incidence part): a point `x ∈ K⁴` lies on the
plane spanned by three non-collinear points `α₁, α₂, α₃ ∈ K⁴` if and only if the wedge product
`(α₁ ∧ α₂ ∧ α₃) ∧ x` vanishes. -/
theorem cor3_3_point_incidence_wedge {K : Type*} [Field K]
    {α₁ α₂ α₃ : Fin 4 → K} (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (h₃ : α₃ ≠ 0)
    (hnc : ¬ Projectivization.IsCollinear
      ({Projectivization.mk K α₁ h₁, Projectivization.mk K α₂ h₂,
        Projectivization.mk K α₃ h₃} : Set (ℙ K (Fin 4 → K))))
    (x : Fin 4 → K) :
    x ∈ (Projectivization.Subspace.span
      ({Projectivization.mk K α₁ h₁, Projectivization.mk K α₂ h₂,
        Projectivization.mk K α₃ h₃} : Set (ℙ K (Fin 4 → K)))).submodule ↔
      tensorVecWedge (grassmannTensor ![α₁, α₂, α₃]) x = 0 := by
  have hwedge : -tensorVecWedge (grassmannTensor ![α₁, α₂, α₃]) x =
      grassmannTensor ![α₁, α₂, α₃, x] := by
    have h1 := tensorWedge_one_right (grassmannTensor ![α₁, α₂, α₃]) x
    have h2 : tensorWedge (grassmannTensor ![α₁, α₂, α₃]) (vecToTensor1 x) =
        grassmannTensor ![α₁, α₂, α₃, x] := by
      rw [← grassmannTensor_one x, tensorWedge_grassmannTensor]
      congr 1
      ext k i
      fin_cases k <;> rfl
    rw [h2] at h1
    simpa using h1.symm
  rw [← neg_eq_zero, hwedge, prop3_1 h₁ h₂ h₃ hnc x]
  have hne_iff : grassmannTensor ![α₁, α₂, α₃, x] = 0 ↔
      ¬ LinearIndependent K ![α₁, α₂, α₃, x] := by
    rw [← not_iff_not, not_not]
    exact grassmannTensor_ne_zero_iff_linearIndependent ![α₁, α₂, α₃, x]
  rw [hne_iff]
  let M : Matrix (Fin 4) (Fin 4) K := Matrix.of fun i j : Fin 4 ↦ ![x, α₁, α₂, α₃] j i
  have hMcols : M.col = ![x, α₁, α₂, α₃] := by ext j i; rfl
  have hdet_iff : M.det = 0 ↔ ¬ LinearIndependent K ![x, α₁, α₂, α₃] := by
    constructor
    · intro hdet hli4
      have hu : IsUnit M.det := by
        rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_col_iff_isUnit, hMcols]
        exact hli4
      exact hu.ne_zero hdet
    · intro hdep
      exact Matrix.det_eq_zero_of_not_linearIndependent_cols (hMcols.symm ▸ hdep)
  rw [hdet_iff]
  let σ : Equiv.Perm (Fin 4) :=
    { toFun := ![1, 2, 3, 0]
      invFun := ![3, 0, 1, 2]
      left_inv := by decide
      right_inv := by decide }
  have hcomp : (![α₁, α₂, α₃, x] : Fin 4 → Fin 4 → K) = (![x, α₁, α₂, α₃]) ∘ σ := by
    ext k i
    fin_cases k <;> rfl
  rw [hcomp, linearIndependent_equiv σ]

/-- Counterexample to the literal point-incidence claim of Corollary 3.3 (`\label{co3-3}`):
for the three non-collinear affine points `(0,0,0,1), (1,0,0,1), (0,1,0,1) ∈ ℝ⁴` spanning the
plane `z = 0`, the point `x = (0,0,0,1)` lies on the plane yet `(α₁ ∧ α₂ ∧ α₃) x ≠ 0`, while
`y = (0,0,1,0)` does not lie on the plane yet `(α₁ ∧ α₂ ∧ α₃) y = 0`. -/
theorem not_co3_3_point_incidence_iff_contract_zero :
    ∃ (α₁ α₂ α₃ : Fin 4 → ℝ) (h₁ : α₁ ≠ 0) (h₂ : α₂ ≠ 0) (h₃ : α₃ ≠ 0),
      ¬ Projectivization.IsCollinear
        ({Projectivization.mk ℝ α₁ h₁, Projectivization.mk ℝ α₂ h₂,
          Projectivization.mk ℝ α₃ h₃} : Set (ℙ ℝ (Fin 4 → ℝ))) ∧
      (∃ x : Fin 4 → ℝ,
        x ∈ (Projectivization.Subspace.span
          ({Projectivization.mk ℝ α₁ h₁, Projectivization.mk ℝ α₂ h₂,
            Projectivization.mk ℝ α₃ h₃} : Set (ℙ ℝ (Fin 4 → ℝ)))).submodule ∧
        lastModeVecContract (grassmannTensor ![α₁, α₂, α₃]) x ≠ 0) ∧
      (∃ y : Fin 4 → ℝ,
        y ∉ (Projectivization.Subspace.span
          ({Projectivization.mk ℝ α₁ h₁, Projectivization.mk ℝ α₂ h₂,
            Projectivization.mk ℝ α₃ h₃} : Set (ℙ ℝ (Fin 4 → ℝ)))).submodule ∧
        lastModeVecContract (grassmannTensor ![α₁, α₂, α₃]) y = 0) := by
  let α₁ : Fin 4 → ℝ := ![0, 0, 0, 1]
  let α₂ : Fin 4 → ℝ := ![1, 0, 0, 1]
  let α₃ : Fin 4 → ℝ := ![0, 1, 0, 1]
  have h₁ : α₁ ≠ 0 := by intro h; have := congr_fun h 3; norm_num [α₁] at this
  have h₂ : α₂ ≠ 0 := by intro h; have := congr_fun h 0; norm_num [α₂] at this
  have h₃ : α₃ ≠ 0 := by intro h; have := congr_fun h 1; norm_num [α₃] at this
  have hli : LinearIndependent ℝ ![α₁, α₂, α₃] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    have h3 := congr_fun hc 3
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 h1 h3
    norm_num [α₁, α₂, α₃] at h0 h1 h3
    intro k
    fin_cases k
    · change c 0 = 0; linarith
    · exact h0
    · exact h1
  have hnc : ¬ Projectivization.IsCollinear
      ({Projectivization.mk ℝ α₁ h₁, Projectivization.mk ℝ α₂ h₂,
        Projectivization.mk ℝ α₃ h₃} : Set (ℙ ℝ (Fin 4 → ℝ))) :=
    (not_isCollinear_triple_iff_linearIndependent h₁ h₂ h₃).mpr hli
  refine ⟨α₁, α₂, α₃, h₁, h₂, h₃, hnc, ?_, ?_⟩
  · refine ⟨α₁, ?_, ?_⟩
    · rw [submodule_span_mk_triple]
      exact Submodule.subset_span ⟨0, rfl⟩
    · intro h0
      have hdot := ((lastModeVecContract_grassmannTensor_three_eq_zero_iff hli α₁).mp h0).1
      norm_num [α₁, dotProduct, Fin.sum_univ_four] at hdot
  · refine ⟨![0, 0, 1, 0], ?_, ?_⟩
    · rw [submodule_span_mk_triple]
      intro hmem
      have hsub : Submodule.span ℝ (Set.range ![α₁, α₂, α₃]) ≤
          LinearMap.ker (LinearMap.proj (R := ℝ) (2 : Fin 4)) := by
        rw [Submodule.span_le]
        rintro _ ⟨k, rfl⟩
        fin_cases k <;> simp [α₁, α₂, α₃]
      have h2 := hsub hmem
      simp at h2
    · rw [lastModeVecContract_grassmannTensor_three_eq_zero_iff hli]
      refine ⟨?_, ?_, ?_⟩ <;> norm_num [α₁, α₂, α₃, dotProduct, Fin.sum_univ_four]

/-! ### 4. Plücker matrices of lines and Theorem 3.5 (`eq3-5`–`eq3-8`, `th3-5`) -/

/-- Factorized form of the Plücker matrix (`\label{eq3-7}`):
`P[X, Y] = M₁ E₂ M₁ᵀ`, where `M₁ = [X, Y] ∈ R^{n × 2}` and `E₂ = [[0, 1], [-1, 0]]`. -/
theorem pluckerMatrix_eq_mul_elementaryAntisym2_mul_transpose
    {R : Type*} [CommRing R] {n : ℕ} (X Y : Fin n → R) :
    let M₁ : Matrix (Fin n) (Fin 2) R := Matrix.of fun i j ↦ ![X, Y] j i
    pluckerMatrix X Y = M₁ * elementaryAntisym2 R * M₁ᵀ := by
  intro M₁
  ext i j
  simp only [pluckerMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    M₁, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    elementaryAntisym2_zero_zero, elementaryAntisym2_zero_one, elementaryAntisym2_one_zero,
    elementaryAntisym2_one_one]
  ring

/-- `2 × 2` congruence identity `Q E₂ Qᵀ = det(Q) • E₂` (`\label{eq3-8}`, line 636). -/
theorem mul_elementaryAntisym2_mul_transpose {R : Type*} [CommRing R]
    (Q : Matrix (Fin 2) (Fin 2) R) :
    Q * elementaryAntisym2 R * Qᵀ = Q.det • elementaryAntisym2 R := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;> ring

/-- Action of a Plücker matrix on a vector (`\label{eq3-6}` proof, line 624):
`P[X, Y] *ᵥ Z = (Y · Z) • X - (X · Z) • Y`. -/
theorem pluckerMatrix_mulVec {R : Type*} [CommRing R] {n : ℕ} (X Y Z : Fin n → R) :
    pluckerMatrix X Y *ᵥ Z = (Y ⬝ᵥ Z) • X - (X ⬝ᵥ Z) • Y := by
  ext i
  simp only [Matrix.mulVec, dotProduct, pluckerMatrix_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nullspace characterization (`\label{eq3-6-1}`): for linearly independent `X, Y : Fin n → R`
over a commutative ring `R`, `P[X, Y] *ᵥ Z = 0 ↔ X · Z = 0 ∧ Y · Z = 0`. -/
theorem pluckerMatrix_mulVec_eq_zero_iff {R : Type*} [CommRing R] {n : ℕ}
    {X Y : Fin n → R} (hli : LinearIndependent R ![X, Y]) (Z : Fin n → R) :
    pluckerMatrix X Y *ᵥ Z = 0 ↔ X ⬝ᵥ Z = 0 ∧ Y ⬝ᵥ Z = 0 := by
  rw [pluckerMatrix_mulVec]
  constructor
  · intro h0
    have hlin := hli
    rw [Fintype.linearIndependent_iff] at hlin
    have hsum : ∑ k : Fin 2,
        (![Y ⬝ᵥ Z, -(X ⬝ᵥ Z)] : Fin 2 → R) k • (![X, Y] : Fin 2 → _) k = 0 := by
      rw [Fin.sum_univ_two]
      simpa [sub_eq_add_neg] using h0
    have hc := hlin ![Y ⬝ᵥ Z, -(X ⬝ᵥ Z)] hsum
    exact ⟨neg_eq_zero.mp (hc 1), hc 0⟩
  · rintro ⟨hX, hY⟩
    simp [hX, hY]

/-- Linear-transformation identity for Plücker matrices (`\label{eq3-5}`, `\label{eq3-8}`):
if `X' = q₀₀ X + q₀₁ Y` and `Y' = q₁₀ X + q₁₁ Y`, then `P[X', Y'] = det(Q) • P[X, Y]`. -/
theorem pluckerMatrix_linearComb {R : Type*} [CommRing R] {n : ℕ}
    (X Y : Fin n → R) (Q : Matrix (Fin 2) (Fin 2) R) :
    pluckerMatrix (Q 0 0 • X + Q 0 1 • Y) (Q 1 0 • X + Q 1 1 • Y) =
      Q.det • pluckerMatrix X Y := by
  ext i j
  simp only [pluckerMatrix_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply, Matrix.det_fin_two]
  ring

/-- Theorem 3.5 (`\label{th3-5}`, `\label{eq3-5}`): for two pairs `(X, Y)` and `(X', Y')` in
`Kⁿ` (with `X, Y` representing distinct projective points, i.e., linearly independent),
`P[X, Y] = λ • P[X', Y']` for some nonzero `λ ∈ K` if and only if there is a nonsingular
`Q ∈ GL₂(K)` such that `X' = q₀₀ X + q₀₁ Y` and `Y' = q₁₀ X + q₁₁ Y`. -/
theorem thm3_5 {K : Type*} [Field K] {n : ℕ} {X Y X' Y' : Fin n → K}
    (hXY : LinearIndependent K ![X, Y]) :
    (∃ c : K, c ≠ 0 ∧ pluckerMatrix X Y = c • pluckerMatrix X' Y') ↔
      ∃ Q : Matrix (Fin 2) (Fin 2) K, IsUnit Q.det ∧
        X' = Q 0 0 • X + Q 0 1 • Y ∧ Y' = Q 1 0 • X + Q 1 1 • Y := by
  constructor
  · rintro ⟨c, hc, hP⟩
    have hPne : pluckerMatrix X Y ≠ 0 := by
      rw [← matrixTensorEquiv_grassmannTensor_two]
      intro h0
      exact (grassmannTensor_ne_zero_iff_linearIndependent ![X, Y]).mpr hXY
        ((matrixTensorEquiv K n).map_eq_zero_iff.mp h0)
    have hP'ne : pluckerMatrix X' Y' ≠ 0 := by
      intro h0
      rw [h0, smul_zero] at hP
      exact hPne hP
    have hex : ∃ i j : Fin n, pluckerMatrix X' Y' i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hP'ne (Matrix.ext fun i j ↦ hall i j)
    rcases hex with ⟨i, j, hij⟩
    let d : K := pluckerMatrix X' Y' i j
    have hd : d ≠ 0 := hij
    have hP' : pluckerMatrix X' Y' = c⁻¹ • pluckerMatrix X Y := by
      rw [hP, inv_smul_smul₀ hc]
    let Q : Matrix (Fin 2) (Fin 2) K :=
      Matrix.of ![
        ![(c * d)⁻¹ * (X' i * Y j - X' j * Y i), (c * d)⁻¹ * (X' j * X i - X' i * X j)],
        ![(c * d)⁻¹ * (Y' i * Y j - Y' j * Y i), (c * d)⁻¹ * (Y' j * X i - Y' i * X j)]]
    have hX' : X' = Q 0 0 • X + Q 0 1 • Y := by
      ext k
      have hki := congr_fun (congr_fun hP k) i
      have hkj := congr_fun (congr_fun hP k) j
      simp only [pluckerMatrix_apply, Matrix.smul_apply, smul_eq_mul] at hki hkj
      have hlin : c * (X' i * Y' j - Y' i * X' j) * X' k =
          X' i * (c * (X' k * Y' j - Y' k * X' j)) -
            X' j * (c * (X' k * Y' i - Y' k * X' i)) := by ring
      have hd_def : d = X' i * Y' j - Y' i * X' j := pluckerMatrix_apply X' Y' i j
      rw [← hd_def, ← hki, ← hkj] at hlin
      simp only [Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc, hd]
      linear_combination hlin
    have hY' : Y' = Q 1 0 • X + Q 1 1 • Y := by
      ext k
      have hki := congr_fun (congr_fun hP k) i
      have hkj := congr_fun (congr_fun hP k) j
      simp only [pluckerMatrix_apply, Matrix.smul_apply, smul_eq_mul] at hki hkj
      have hlin : c * (X' i * Y' j - Y' i * X' j) * Y' k =
          Y' i * (c * (X' k * Y' j - Y' k * X' j)) -
            Y' j * (c * (X' k * Y' i - Y' k * X' i)) := by ring
      have hd_def : d = X' i * Y' j - Y' i * X' j := pluckerMatrix_apply X' Y' i j
      rw [← hd_def, ← hki, ← hkj] at hlin
      simp only [Q, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hc, hd]
      linear_combination hlin
    have hdet_ne : Q.det ≠ 0 := by
      intro hdet0
      have h0 : pluckerMatrix X' Y' = 0 := by
        rw [hX', hY', pluckerMatrix_linearComb, hdet0, zero_smul]
      exact hP'ne h0
    exact ⟨Q, isUnit_iff_ne_zero.mpr hdet_ne, hX', hY'⟩
  · rintro ⟨Q, hQ, hX', hY'⟩
    refine ⟨(Q.det)⁻¹, inv_ne_zero hQ.ne_zero, ?_⟩
    rw [hX', hY', pluckerMatrix_linearComb, inv_smul_smul₀ hQ.ne_zero]

/-! ### 5. Gram–Schmidt orthonormalization (`eq3-9`) and Theorem 3.6 (`th3-6`) -/

/-- Orthonormality of the Gram–Schmidt output `X', Y'` on `EuclideanSpace ℝ (Fin n)`
(`\label{eq3-9}`, lines 646–657). -/
theorem gramSchmidt_pluckerMatrix_orthonormal {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ ![X, Y]) :
    let X' := InnerProductSpace.gramSchmidtNormed ℝ ![X, Y] 0
    let Y' := InnerProductSpace.gramSchmidtNormed ℝ ![X, Y] 1
    Orthonormal ℝ ![X', Y'] ∧ ⟪X', X'⟫ = 1 ∧ ⟪Y', Y'⟫ = 1 ∧ ⟪X', Y'⟫ = 0 := by
  intro X' Y'
  have horth : Orthonormal ℝ (InnerProductSpace.gramSchmidtNormed ℝ ![X, Y]) :=
    InnerProductSpace.gramSchmidtNormed_orthonormal hli
  have heq : ![X', Y'] = InnerProductSpace.gramSchmidtNormed ℝ ![X, Y] := by
    ext k; fin_cases k <;> rfl
  rw [heq]
  refine ⟨horth, ?_, ?_, ?_⟩
  · rw [real_inner_self_eq_norm_sq, horth.1 0]; norm_num
  · rw [real_inner_self_eq_norm_sq, horth.1 1]; norm_num
  · exact horth.2 (by decide : (0 : Fin 2) ≠ 1)

/-- Explicit Gram–Schmidt formulas and Plücker-matrix scaling identity (lines 650–657):
`X' = ‖X‖⁻¹ • X`, `Ȳ = Y - ⟪X', Y⟫ • X'`, `Y' = ‖Ȳ‖⁻¹ • Ȳ`, and
`P[X, Y] = (‖X‖ * ‖Ȳ‖) • P[X', Y']` with `0 < ‖X‖ * ‖Ȳ‖`. -/
theorem gramSchmidt_pluckerMatrix_eq_smul {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n)} (hli : LinearIndependent ℝ ![X, Y]) :
    let X' := InnerProductSpace.gramSchmidtNormed ℝ ![X, Y] 0
    let Ybar := Y - ⟪X', Y⟫ • X'
    let Y' := InnerProductSpace.gramSchmidtNormed ℝ ![X, Y] 1
    X' = (‖X‖⁻¹) • X ∧
    Ybar = InnerProductSpace.gramSchmidt ℝ ![X, Y] 1 ∧
    Y' = (‖Ybar‖⁻¹) • Ybar ∧
    0 < ‖X‖ * ‖Ybar‖ ∧
    pluckerMatrix X.ofLp Y.ofLp = (‖X‖ * ‖Ybar‖) • pluckerMatrix X'.ofLp Y'.ofLp := by
  intro X' Ybar Y'
  have hXne : X ≠ 0 := hli.ne_zero 0
  have hgs0 : InnerProductSpace.gramSchmidt ℝ ![X, Y] 0 = X :=
    InnerProductSpace.gramSchmidt_bot ℝ ![X, Y]
  have hX' : X' = (‖X‖⁻¹) • X := by
    simp [X', InnerProductSpace.gramSchmidtNormed, hgs0]
  have hYbar : Ybar = InnerProductSpace.gramSchmidt ℝ ![X, Y] 1 := by
    have hdef := InnerProductSpace.gramSchmidt_def'' ℝ ![X, Y] 1
    have hIio : (Finset.Iio (1 : Fin 2)) = {0} := by decide
    rw [hIio, Finset.sum_singleton, hgs0] at hdef
    simp only [Matrix.cons_val_one] at hdef
    have hproj : (⟪X, Y⟫ / ‖X‖ ^ 2) • X = ⟪X', Y⟫ • X' := by
      rw [hX', inner_smul_left, RCLike.conj_to_real, smul_smul]
      congr 1
      ring
    change Y - ⟪X', Y⟫ • X' = _
    rw [← hproj]
    exact (eq_sub_of_add_eq hdef.symm).symm
  have hY' : Y' = (‖Ybar‖⁻¹) • Ybar := by
    simp [Y', InnerProductSpace.gramSchmidtNormed, hYbar]
  have hYbar_ne : Ybar ≠ 0 := by
    rw [hYbar]
    exact InnerProductSpace.gramSchmidt_ne_zero 1 hli
  have hpos : 0 < ‖X‖ * ‖Ybar‖ :=
    mul_pos (norm_pos_iff.mpr hXne) (norm_pos_iff.mpr hYbar_ne)
  have hPl : pluckerMatrix X.ofLp Y.ofLp = (‖X‖ * ‖Ybar‖) • pluckerMatrix X'.ofLp Y'.ofLp := by
    have hX_eq : X.ofLp = ‖X‖ • X'.ofLp := by
      rw [hX']
      change X.ofLp = ‖X‖ • (‖X‖⁻¹ • X.ofLp)
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hXne), one_smul]
    have hY_eq : Y.ofLp = ⟪X', Y⟫ • X'.ofLp + ‖Ybar‖ • Y'.ofLp := by
      have h1 : Y = ⟪X', Y⟫ • X' + Ybar := by simp [Ybar]
      have h2 : Ybar = ‖Ybar‖ • Y' := by
        rw [hY', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hYbar_ne), one_smul]
      rw [h2] at h1
      exact congr_arg WithLp.ofLp h1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![‖X‖, 0], ![⟪X', Y⟫, ‖Ybar‖]]
    have hQ : pluckerMatrix X.ofLp Y.ofLp = Q.det • pluckerMatrix X'.ofLp Y'.ofLp := by
      have h := pluckerMatrix_linearComb X'.ofLp Y'.ofLp Q
      simpa [Q, hX_eq, hY_eq] using h
    simpa [Q, Matrix.det_fin_two] using hQ
  exact ⟨hX', hYbar, hY', hpos, hPl⟩

/-- Counterexample showing that literal matrix equality `P[X, Y] = P[X', Y']` (without the
nonzero scalar factor of Theorem 3.5, `main.tex` line 650) cannot hold for an orthonormal pair
`X', Y'` when `X = 2 e₀, Y = e₁ ∈ ℝ⁴`: every orthonormal Plücker matrix has Frobenius norm² `2`,
whereas `P[2 e₀, e₁]` has Frobenius norm² `8`. -/
theorem not_exists_orthonormal_pluckerMatrix_eq :
    let X : EuclideanSpace ℝ (Fin 4) := (2 : ℝ) • EuclideanSpace.single 0 1
    let Y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
    LinearIndependent ℝ ![X, Y] ∧
      ¬ ∃ X' Y' : EuclideanSpace ℝ (Fin 4),
        Orthonormal ℝ ![X', Y'] ∧ pluckerMatrix X.ofLp Y.ofLp = pluckerMatrix X'.ofLp Y'.ofLp := by
  intro X Y
  have hXval : ∀ i : Fin 4, X.ofLp i = if i = 0 then 2 else 0 := by
    intro i; fin_cases i <;> simp [X, EuclideanSpace.single]
  have hYval : ∀ i : Fin 4, Y.ofLp i = if i = 1 then 1 else 0 := by
    intro i; fin_cases i <;> simp [Y, EuclideanSpace.single]
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun (congr_arg WithLp.ofLp hc) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hc) 1
    simp only [Fin.sum_univ_two, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_zero,
      Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, hXval, hYval] at h0 h1
    norm_num at h0 h1
    intro k
    fin_cases k
    · exact h0
    · exact h1
  · rintro ⟨X', Y', horth, hEq⟩
    have hfrob_orth :
        ∑ i : Fin 4, ∑ j : Fin 4, (pluckerMatrix X'.ofLp Y'.ofLp i j) ^ 2 = 2 := by
      have hXX : ∑ i : Fin 4, (X'.ofLp i) ^ 2 = 1 := by
        have h : ‖X'‖ = 1 := by simpa using horth.1 0
        have hsq : ‖X'‖ ^ 2 = 1 := by rw [h]; norm_num
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
        simpa [dotProduct, sq] using hsq
      have hYY : ∑ i : Fin 4, (Y'.ofLp i) ^ 2 = 1 := by
        have h : ‖Y'‖ = 1 := by simpa using horth.1 1
        have hsq : ‖Y'‖ ^ 2 = 1 := by rw [h]; norm_num
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
        simpa [dotProduct, sq] using hsq
      have hXY : ∑ i : Fin 4, X'.ofLp i * Y'.ofLp i = 0 := by
        have h : ⟪X', Y'⟫ = 0 := by simpa using horth.2 (by decide : (0 : Fin 2) ≠ 1)
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h
        simpa [dotProduct, mul_comm] using h
      have hexp : ∀ i j : Fin 4, (pluckerMatrix X'.ofLp Y'.ofLp i j) ^ 2 =
          (X'.ofLp i) ^ 2 * (Y'.ofLp j) ^ 2 + (Y'.ofLp i) ^ 2 * (X'.ofLp j) ^ 2 -
            2 * ((X'.ofLp i * Y'.ofLp i) * (X'.ofLp j * Y'.ofLp j)) := by
        intro i j
        rw [pluckerMatrix_apply]
        ring
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      rw [hXX, hYY, hXY]
      ring
    have hfrob_XY :
        ∑ i : Fin 4, ∑ j : Fin 4, (pluckerMatrix X.ofLp Y.ofLp i j) ^ 2 = 8 := by
      simp [Fin.sum_univ_four, pluckerMatrix_apply, hXval, hYval]
      norm_num
    rw [hEq] at hfrob_XY
    linarith

/-- Action of an orthonormal Plücker matrix on `X` (`\label{th3-6}` proof, line 666):
`P[X, Y] X = -Y`. -/
theorem pluckerMatrix_mulVec_left_of_orthonormal {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n)} (h : Orthonormal ℝ ![X, Y]) :
    pluckerMatrix X.ofLp Y.ofLp *ᵥ X.ofLp = -Y.ofLp := by
  rw [pluckerMatrix_mulVec]
  have hXX : X.ofLp ⬝ᵥ X.ofLp = 1 := by
    have h1 : ‖X‖ = 1 := by simpa using h.1 0
    have hsq : ‖X‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simpa using hsq
  have hYX : Y.ofLp ⬝ᵥ X.ofLp = 0 := by
    have h2 : ⟪X, Y⟫ = 0 := by simpa using h.2 (by decide : (0 : Fin 2) ≠ 1)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa using h2
  rw [hXX, hYX]
  simp

/-- Action of an orthonormal Plücker matrix on `Y` (`\label{th3-6}` proof, line 666):
`P[X, Y] Y = X`. -/
theorem pluckerMatrix_mulVec_right_of_orthonormal {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n)} (h : Orthonormal ℝ ![X, Y]) :
    pluckerMatrix X.ofLp Y.ofLp *ᵥ Y.ofLp = X.ofLp := by
  rw [pluckerMatrix_mulVec]
  have hYY : Y.ofLp ⬝ᵥ Y.ofLp = 1 := by
    have h1 : ‖Y‖ = 1 := by simpa using h.1 1
    have hsq : ‖Y‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simpa using hsq
  have hXY : X.ofLp ⬝ᵥ Y.ofLp = 0 := by
    have h2 : ⟪Y, X⟫ = 0 := by simpa using h.2 (by decide : (1 : Fin 2) ≠ 0)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simpa using h2
  rw [hYY, hXY]
  simp

/-- An orthonormal Plücker matrix vanishes on `span {X, Y}ᗮ`. -/
theorem pluckerMatrix_mulVec_of_orthogonal {n : ℕ}
    {X Y Z : EuclideanSpace ℝ (Fin n)} (hXZ : ⟪X, Z⟫ = 0) (hYZ : ⟪Y, Z⟫ = 0) :
    pluckerMatrix X.ofLp Y.ofLp *ᵥ Z.ofLp = 0 := by
  rw [pluckerMatrix_mulVec]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at hXZ hYZ
  have h1 : X.ofLp ⬝ᵥ Z.ofLp = 0 := by simpa [dotProduct_comm] using hXZ
  have h2 : Y.ofLp ⬝ᵥ Z.ofLp = 0 := by simpa [dotProduct_comm] using hYZ
  simp [h1, h2]

/-- On `span {X, Y}`, an orthonormal Plücker matrix satisfies `P² Z = -Z` (a `90°` rotation, not
an involution). -/
theorem pluckerMatrix_sq_mulVec_on_span {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n)} (h : Orthonormal ℝ ![X, Y])
    {Z : EuclideanSpace ℝ (Fin n)} (hZ : Z ∈ Submodule.span ℝ ({X, Y} : Set _)) :
    pluckerMatrix X.ofLp Y.ofLp *ᵥ (pluckerMatrix X.ofLp Y.ofLp *ᵥ Z.ofLp) = -Z.ofLp := by
  rw [Submodule.mem_span_pair] at hZ
  rcases hZ with ⟨a, b, rfl⟩
  change pluckerMatrix X.ofLp Y.ofLp *ᵥ
      (pluckerMatrix X.ofLp Y.ofLp *ᵥ (a • X.ofLp + b • Y.ofLp)) =
    -(a • X.ofLp + b • Y.ofLp)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    pluckerMatrix_mulVec_left_of_orthonormal h, pluckerMatrix_mulVec_right_of_orthonormal h,
    Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_neg,
    pluckerMatrix_mulVec_right_of_orthonormal h, pluckerMatrix_mulVec_left_of_orthonormal h]
  ext i
  simp
  ring

/-- Complex eigenpair calculation from the proof of Theorem 3.6 (`main.tex`, lines 667–670):
for orthonormal `X, Y ∈ ℝⁿ`, the vectors `α = X + i Y` and `β = X - i Y` in `ℂⁿ` satisfy
`P_ℂ α = i α`, `P_ℂ β = -i β`, and are orthogonal with squared norm `2`. -/
theorem pluckerMatrix_complex_eigenvectors {n : ℕ}
    {X Y : EuclideanSpace ℝ (Fin n)} (h : Orthonormal ℝ ![X, Y]) :
    let Pℂ : Matrix (Fin n) (Fin n) ℂ := (pluckerMatrix X.ofLp Y.ofLp).map Complex.ofReal
    let Xℂ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ (X.ofLp i : ℂ))
    let Yℂ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i ↦ (Y.ofLp i : ℂ))
    let α : EuclideanSpace ℂ (Fin n) := Xℂ + Complex.I • Yℂ
    let β : EuclideanSpace ℂ (Fin n) := Xℂ - Complex.I • Yℂ
    Pℂ *ᵥ α.ofLp = Complex.I • α.ofLp ∧
    Pℂ *ᵥ β.ofLp = (-Complex.I) • β.ofLp ∧
    ⟪α, β⟫_ℂ = 0 ∧
    ‖α‖ ^ 2 = 2 ∧
    ‖β‖ ^ 2 = 2 := by
  intro Pℂ Xℂ Yℂ α β
  have hPX : Pℂ *ᵥ Xℂ.ofLp = -Yℂ.ofLp := by
    have hr := pluckerMatrix_mulVec_left_of_orthonormal h
    ext i
    have hri := congr_fun hr i
    simp only [Pℂ, Xℂ, Yℂ, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.neg_apply] at hri ⊢
    exact_mod_cast hri
  have hPY : Pℂ *ᵥ Yℂ.ofLp = Xℂ.ofLp := by
    have hr := pluckerMatrix_mulVec_right_of_orthonormal h
    ext i
    have hri := congr_fun hr i
    simp only [Pℂ, Xℂ, Yℂ, Matrix.mulVec, dotProduct, Matrix.map_apply] at hri ⊢
    exact_mod_cast hri
  have hXX : ∑ i : Fin n, (X.ofLp i : ℂ) * (X.ofLp i : ℂ) = 1 := by
    have h1 : ‖X‖ = 1 := by simpa using h.1 0
    have hsq : ‖X‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simp only [dotProduct] at hsq
    exact_mod_cast hsq
  have hYY : ∑ i : Fin n, (Y.ofLp i : ℂ) * (Y.ofLp i : ℂ) = 1 := by
    have h1 : ‖Y‖ = 1 := by simpa using h.1 1
    have hsq : ‖Y‖ ^ 2 = 1 := by rw [h1]; norm_num
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at hsq
    simp only [dotProduct] at hsq
    exact_mod_cast hsq
  have hXY : ∑ i : Fin n, (X.ofLp i : ℂ) * (Y.ofLp i : ℂ) = 0 := by
    have h2 : ⟪Y, X⟫ = 0 := by simpa using h.2 (by decide : (1 : Fin 2) ≠ 0)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h2
    simp only [dotProduct] at h2
    exact_mod_cast h2
  have hYX : ∑ i : Fin n, (Y.ofLp i : ℂ) * (X.ofLp i : ℂ) = 0 := by
    simpa [mul_comm] using hXY
  have hXℂXℂ : ⟪Xℂ, Xℂ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [Xℂ, dotProduct] using hXX
  have hYℂYℂ : ⟪Yℂ, Yℂ⟫_ℂ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [Yℂ, dotProduct] using hYY
  have hXℂYℂ : ⟪Xℂ, Yℂ⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [Xℂ, Yℂ, dotProduct] using hYX
  have hYℂXℂ : ⟪Yℂ, Xℂ⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simpa [Xℂ, Yℂ, dotProduct] using hXY
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change Pℂ *ᵥ (Xℂ.ofLp + Complex.I • Yℂ.ofLp) = Complex.I • (Xℂ.ofLp + Complex.I • Yℂ.ofLp)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, hPX, hPY]
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  · change Pℂ *ᵥ (Xℂ.ofLp - Complex.I • Yℂ.ofLp) =
      (-Complex.I) • (Xℂ.ofLp - Complex.I • Yℂ.ofLp)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hPX, hPY]
    ext i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
  · simp only [α, β, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      hXℂXℂ, hYℂYℂ, hXℂYℂ, hYℂXℂ, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  · have hinner : ⟪α, α⟫_ℂ = (2 : ℂ) := by
      simp only [α, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hXℂXℂ, hYℂYℂ, hXℂYℂ, hYℂXℂ, Complex.conj_I]
      ring_nf
      simp [Complex.I_sq]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at hinner
    exact Complex.ofReal_injective (by simpa using hinner)
  · have hinner : ⟪β, β⟫_ℂ = (2 : ℂ) := by
      simp only [β, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        hXℂXℂ, hYℂYℂ, hXℂYℂ, hYℂXℂ, Complex.conj_I]
      ring_nf
      simp [Complex.I_sq]
      norm_num
    rw [inner_self_eq_norm_sq_to_K] at hinner
    exact Complex.ofReal_injective (by simpa using hinner)

private lemma orthonormal_single_zero_one :
    Orthonormal ℝ
      ![(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)),
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))] := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change ⟪(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)),
        (EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0
      rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single]
    · change ⟪(EuclideanSpace.single 1 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)),
        (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4))⟫_ℝ = 0
      rw [EuclideanSpace.inner_single_left]
      simp [EuclideanSpace.single]
    · exact (hij rfl).elim

/-- Counterexample to Theorem 3.6 (`\label{th3-6}`, lines 659–661): for orthonormal
`X = e₀, Y = e₁ ∈ ℝ⁴`, the Plücker matrix `P[X, Y]` is NOT the reflection across `ℝ ∙ Y`, NOT
the reflection across `(ℝ ∙ Y)ᗮ`, and in fact NOT `Submodule.reflection W` for ANY subspace
`W ≤ EuclideanSpace ℝ (Fin 4)` (since reflections are involutions while `P(P X) = -X ≠ X`). -/
theorem not_pluckerMatrix_eq_reflection :
    let X : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    let Y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
    Orthonormal ℝ ![X, Y] ∧
      ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin 4)),
        ¬ (∀ Z : EuclideanSpace ℝ (Fin 4),
          pluckerMatrix X.ofLp Y.ofLp *ᵥ Z.ofLp = (W.reflection Z).ofLp) := by
  intro X Y
  have horth : Orthonormal ℝ ![X, Y] := orthonormal_single_zero_one
  refine ⟨horth, fun W hW ↦ ?_⟩
  have h1 : pluckerMatrix X.ofLp Y.ofLp *ᵥ X.ofLp = (W.reflection X).ofLp := hW X
  have h2 : pluckerMatrix X.ofLp Y.ofLp *ᵥ (W.reflection X).ofLp =
      (W.reflection (W.reflection X)).ofLp := hW (W.reflection X)
  rw [Submodule.reflection_reflection, ← h1] at h2
  have hsq := pluckerMatrix_sq_mulVec_on_span horth
    (Submodule.subset_span (Set.mem_insert X {Y}))
  rw [hsq] at h2
  have h0 := congr_fun h2 0
  simp [X, EuclideanSpace.single] at h0
  norm_num at h0

/-- Counterexample showing that `α = X + i Y` and `β = X - i Y` in the proof of Theorem 3.6
(`main.tex`, line 667) are not unit-norm (`‖α‖ = √2 ≠ 1`), so they are orthogonal rather than
orthonormal. -/
theorem not_complex_eigenvectors_unit_norm :
    let X : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    let Y : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 1
    let Xℂ : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun i ↦ (X.ofLp i : ℂ))
    let Yℂ : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 (fun i ↦ (Y.ofLp i : ℂ))
    Orthonormal ℝ ![X, Y] ∧ ‖Xℂ + Complex.I • Yℂ‖ ≠ 1 := by
  intro X Y Xℂ Yℂ
  have horth : Orthonormal ℝ ![X, Y] := orthonormal_single_zero_one
  refine ⟨horth, fun h1 ↦ ?_⟩
  have h2 := (pluckerMatrix_complex_eigenvectors horth).2.2.2.1
  rw [h1] at h2
  norm_num at h2

/-! ### 6. Dual Plücker representation of an intersection line (Proposition 3.7, `p3-7`) -/

/-- Proposition 3.7 (`\label{p3-7}`, incidence part): if `a, b : Fin n → K` are linearly
independent covectors defining two distinct hyperplanes, then `P[a, b] x = 0` if and only if
`a · x = 0` and `b · x = 0`. -/
theorem prop3_7_mem_iff {K : Type*} [Field K] {n : ℕ} {a b : Fin n → K}
    (hli : LinearIndependent K ![a, b]) (x : Fin n → K) :
    pluckerMatrix a b *ᵥ x = 0 ↔ a ⬝ᵥ x = 0 ∧ b ⬝ᵥ x = 0 :=
  pluckerMatrix_mulVec_eq_zero_iff hli x

/-- Strong uniqueness for Proposition 3.7 (`\label{p3-7}`): over a field `K` with `2 ≠ 0`, any
skew-symmetric matrix `Q : Matrix (Fin n) (Fin n) K` (`Qᵀ = -Q`) whose nullspace equals the
intersection `{x | a · x = 0 ∧ b · x = 0}` is a nonzero scalar multiple of `P[a, b]`. -/
theorem prop3_7_unique_skewSymm {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    {a b : Fin n → K} (hli : LinearIndependent K ![a, b])
    {Q : Matrix (Fin n) (Fin n) K} (hQskew : Qᵀ = -Q)
    (hQker : ∀ x : Fin n → K, Q *ᵥ x = 0 ↔ a ⬝ᵥ x = 0 ∧ b ⬝ᵥ x = 0) :
    ∃ c : K, c ≠ 0 ∧ Q = c • pluckerMatrix a b := by
  have hPne : pluckerMatrix a b ≠ 0 := by
    rw [← matrixTensorEquiv_grassmannTensor_two]
    intro h0
    exact (grassmannTensor_ne_zero_iff_linearIndependent ![a, b]).mpr hli
      ((matrixTensorEquiv K n).map_eq_zero_iff.mp h0)
  have hex : ∃ i j : Fin n, pluckerMatrix a b i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hPne (Matrix.ext fun i j ↦ hall i j)
  rcases hex with ⟨i, j, hij⟩
  let d : K := a i * b j - b i * a j
  have hd : d ≠ 0 := by simpa [d, pluckerMatrix_apply] using hij
  let u : Fin n → K := (d⁻¹ * b j) • Pi.single i 1 - (d⁻¹ * b i) • Pi.single j 1
  let v : Fin n → K := (-(d⁻¹ * a j)) • Pi.single i 1 + (d⁻¹ * a i) • Pi.single j 1
  have hau : a ⬝ᵥ u = 1 := by
    simp only [u, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    field_simp [hd]
    simp only [d]; ring
  have hbu : b ⬝ᵥ u = 0 := by
    simp only [u, dotProduct_sub, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    ring
  have hav : a ⬝ᵥ v = 0 := by
    simp only [v, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    ring
  have hbv : b ⬝ᵥ v = 1 := by
    simp only [v, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one]
    field_simp [hd]
    simp only [d]; ring
  have hskew_dot : ∀ x y : Fin n → K, y ⬝ᵥ (Q *ᵥ x) = -(x ⬝ᵥ (Q *ᵥ y)) := by
    intro x y
    calc y ⬝ᵥ (Q *ᵥ x) = (Qᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = ((-Q) *ᵥ y) ⬝ᵥ x := by rw [hQskew]
      _ = -(x ⬝ᵥ (Q *ᵥ y)) := by rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_comm]
  have hself_zero : ∀ x : Fin n → K, x ⬝ᵥ (Q *ᵥ x) = 0 := by
    intro x
    have h := hskew_dot x x
    have h2 : (2 : K) * (x ⬝ᵥ (Q *ᵥ x)) = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne 2)
  have hdecomp : ∀ x : Fin n → K,
      Q *ᵥ x = (a ⬝ᵥ x) • (Q *ᵥ u) + (b ⬝ᵥ x) • (Q *ᵥ v) := by
    intro x
    let z : Fin n → K := x - (a ⬝ᵥ x) • u - (b ⬝ᵥ x) • v
    have hz : Q *ᵥ z = 0 := by
      rw [hQker]
      refine ⟨?_, ?_⟩
      · simp [z, dotProduct_sub, dotProduct_smul, hau, hav]
      · simp [z, dotProduct_sub, dotProduct_smul, hbu, hbv]
    have hxz : x = (a ⬝ᵥ x) • u + (b ⬝ᵥ x) • v + z := by simp [z]
    conv_lhs => rw [hxz]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hz, add_zero]
  let c : K := u ⬝ᵥ (Q *ᵥ v)
  have hbilin : ∀ y x : Fin n → K,
      y ⬝ᵥ (Q *ᵥ x) = c * ((a ⬝ᵥ y) * (b ⬝ᵥ x) - (b ⬝ᵥ y) * (a ⬝ᵥ x)) := by
    intro y x
    let zy : Fin n → K := y - (a ⬝ᵥ y) • u - (b ⬝ᵥ y) • v
    have hzy : Q *ᵥ zy = 0 := by
      rw [hQker]
      refine ⟨?_, ?_⟩
      · simp [zy, dotProduct_sub, dotProduct_smul, hau, hav]
      · simp [zy, dotProduct_sub, dotProduct_smul, hbu, hbv]
    have hy : y = (a ⬝ᵥ y) • u + (b ⬝ᵥ y) • v + zy := by simp [zy]
    have hzy_dot : ∀ w : Fin n → K, zy ⬝ᵥ (Q *ᵥ w) = 0 := by
      intro w
      rw [hskew_dot, hzy, dotProduct_zero, neg_zero]
    conv_lhs => rw [hy]
    rw [add_dotProduct, hzy_dot, add_zero, add_dotProduct, smul_dotProduct, smul_dotProduct,
      hdecomp x, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul,
      dotProduct_smul, dotProduct_smul, hself_zero u, hself_zero v, hskew_dot u v]
    simp only [c, smul_eq_mul]
    ring
  have hQeq : Q = c • pluckerMatrix a b := by
    ext r s
    have h := hbilin (Pi.single r 1) (Pi.single s 1)
    simp only [Matrix.mulVec_single, single_dotProduct, one_mul, MulOpposite.op_one, one_smul,
      Matrix.col_apply, dotProduct_single, mul_one, Matrix.smul_apply, pluckerMatrix_apply,
      smul_eq_mul] at h ⊢
    exact h
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul] at hQeq
    have hu0 : Q *ᵥ u = 0 := by rw [hQeq, Matrix.zero_mulVec]
    have ha1 := ((hQker u).mp hu0).1
    rw [hau] at ha1
    exact one_ne_zero ha1
  exact ⟨c, hc_ne, hQeq⟩

/-- Proposition 3.7 (`\label{p3-7}`, Plücker uniqueness part): if `Q = P[a', b']` is also a
Plücker matrix for the intersection line `l = {x | a · x = 0 ∧ b · x = 0}` in `ℝ⁴` (or over any
field with `2 ≠ 0`), then `Q = c • P[a, b]` for some nonzero scalar `c`. -/
theorem prop3_7_unique_pluckerMatrix {K : Type*} [Field K] [NeZero (2 : K)] {n : ℕ}
    {a b a' b' : Fin n → K} (hli : LinearIndependent K ![a, b])
    (hker : ∀ x : Fin n → K, pluckerMatrix a' b' *ᵥ x = 0 ↔ a ⬝ᵥ x = 0 ∧ b ⬝ᵥ x = 0) :
    ∃ c : K, c ≠ 0 ∧ pluckerMatrix a' b' = c • pluckerMatrix a b :=
  prop3_7_unique_skewSymm hli (transpose_pluckerMatrix a' b') hker

/-! ### 7. Polytopes and Theorem 3.9 (`eq3-16`, `eq3-17`, `th3-9`) -/

/-- The half-space polyhedron `W(A, b) = {x ∈ ℝᵈ | Aᵀ x ≤ b}` (`\label{eq3-16}`) is a convex
polyhedron in the canonical `TauCeti.IsConvexPolyhedron` sense. -/
theorem isConvexPolyhedron_transpose_halfspacePolyhedron {d m : ℕ}
    (A : Matrix (Fin d) (Fin m) ℝ) (b : Fin m → ℝ) :
    TauCeti.IsConvexPolyhedron (Aᵀ.halfspacePolyhedron b) :=
  Optimization.isConvexPolyhedron_halfspacePolyhedron Aᵀ b

/-- Any bounded half-space polyhedron `W(A, b) = {x ∈ ℝᵈ | Aᵀ x ≤ b}` (`\label{eq3-16}`) is a
convex polytope (`Convex.IsPolytope`, i.e. the convex hull of finitely many vertices). -/
theorem isPolytope_transpose_halfspacePolyhedron_of_isBounded {d m : ℕ}
    {A : Matrix (Fin d) (Fin m) ℝ} {b : Fin m → ℝ}
    (hbdd : Bornology.IsBounded (Aᵀ.halfspacePolyhedron b)) :
    Convex.IsPolytope (Aᵀ.halfspacePolyhedron b) := by
  rw [Convex.isPolytope_iff]
  have hfin := Matrix.finite_extremePoints_halfspacePolyhedron Aᵀ b
  refine ⟨hfin.toFinset, ?_⟩
  simpa using Matrix.convexHull_extremePoints_halfspacePolyhedron hbdd

/-- Repaired Theorem 3.9 (`\label{th3-9}`, `\label{eq3-17}`): for any matrix
`A ∈ K^{d × m}` over a field `K` and any column-basis selection `idx : Fin (r + 1) → Fin m`
(`A.col ∘ idx` linearly independent and spanning the column space of `A`), the Grassmann
contraction `(a^{i₁} ∧ ⋯ ∧ a^{i_{r+1}}) x` vanishes if and only if `Aᵀ *ᵥ x = 0`. -/
theorem thm3_9_repaired {K : Type*} [Field K] {d m r : ℕ}
    (A : Matrix (Fin d) (Fin m) K) (idx : Fin (r + 1) → Fin m)
    (hli : LinearIndependent K (fun k ↦ A.col (idx k)))
    (hspan : Submodule.span K (Set.range (fun k ↦ A.col (idx k))) =
      Submodule.span K (Set.range A.col))
    (x : Fin d → K) :
    lastModeVecContract (grassmannTensor (fun k ↦ A.col (idx k))) x = 0 ↔
      Aᵀ *ᵥ x = 0 := by
  rw [lastModeVecContract_grassmannTensor]
  have hsub := subwedgeFamily_linearIndependent hli
  rw [Fintype.linearIndependent_iff] at hsub
  have hbasis_iff :
      (∑ k : Fin (r + 1), (-1 : ℤ) ^ (r - (k : ℕ)) •
        ((A.col (idx k) ⬝ᵥ x) • subwedgeFamily (fun k ↦ A.col (idx k)) k) = 0) ↔
      ∀ k : Fin (r + 1), A.col (idx k) ⬝ᵥ x = 0 := by
    constructor
    · intro h0 k
      let f : Fin (r + 1) → K :=
        fun j ↦ (((-1 : ℤ) ^ (r - (j : ℕ)) : ℤ) : K) * (A.col (idx j) ⬝ᵥ x)
      have hsum : ∑ j : Fin (r + 1), f j • subwedgeFamily (fun j ↦ A.col (idx j)) j = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [f, mul_smul, Int.cast_smul_eq_zsmul K]
      have hjk : f k = 0 := hsub f hsum k
      have hsign : (((-1 : ℤ) ^ (r - (k : ℕ)) : ℤ) : K) ≠ 0 := by
        rcases neg_one_pow_eq_or ℤ (r - (k : ℕ)) with hs | hs <;> rw [hs] <;> simp
      exact (mul_eq_zero.mp hjk).resolve_left hsign
    · intro hall
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hall k, zero_smul, smul_zero]
  rw [hbasis_iff]
  constructor
  · intro hall
    ext j
    have hj_mem : A.col j ∈ Submodule.span K (Set.range (fun k ↦ A.col (idx k))) := by
      rw [hspan]
      exact Submodule.subset_span ⟨j, rfl⟩
    let φ : (Fin d → K) →ₗ[K] K :=
      { toFun := fun v ↦ v ⬝ᵥ x
        map_add' := fun u v ↦ add_dotProduct u v x
        map_smul' := fun c v ↦ by simp [smul_dotProduct] }
    have hle : Submodule.span K (Set.range (fun k ↦ A.col (idx k))) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hall k
    have hj0 : A.col j ⬝ᵥ x = 0 := hle hj_mem
    exact hj0
  · intro hAx k
    have hk := congr_fun hAx (idx k)
    exact hk

/-- Counterexample to the literal boundary claim of Theorem 3.9 (`\label{th3-9}`, lines 725–743):
for the compact square `W = [-1, 1]² = Aᵀ.halfspacePolyhedron b ⊂ ℝ²` with
`A = [e₀, -e₀, e₁, -e₁] ∈ ℝ^{2 × 4}` (`rank A = 2 > 1`) and `b = ![1, 1, 1, 1]`:
* `W` is both a `Convex.IsPolytope` and a `TauCeti.IsConvexPolyhedron`;
* `e₀, e₁` form a basis of the columns of `A`;
* `0 ∉ frontier W` and `0 ∉ intrinsicFrontier ℝ W`, yet `(e₀ ∧ e₁) 0 = 0`;
* `![1, 0] ∈ frontier W ∩ intrinsicFrontier ℝ W`, yet `(e₀ ∧ e₁) ![1, 0] ≠ 0`. -/
theorem not_th3_9_frontier_eq_grassmann_zero :
    let A : Matrix (Fin 2) (Fin 4) ℝ :=
      Matrix.of ![![1, -1, 0, 0], ![0, 0, 1, -1]]
    let b : Fin 4 → ℝ := ![1, 1, 1, 1]
    let W : Set (Fin 2 → ℝ) := Aᵀ.halfspacePolyhedron b
    let idx : Fin 2 → Fin 4 := ![0, 2]
    Convex.IsPolytope W ∧
    TauCeti.IsConvexPolyhedron W ∧
    A.rank = 2 ∧
    LinearIndependent ℝ (fun k ↦ A.col (idx k)) ∧
    Submodule.span ℝ (Set.range (fun k ↦ A.col (idx k))) =
      Submodule.span ℝ (Set.range A.col) ∧
    ((0 : Fin 2 → ℝ) ∉ frontier W ∧ (0 : Fin 2 → ℝ) ∉ intrinsicFrontier ℝ W ∧
      lastModeVecContract (grassmannTensor (fun k ↦ A.col (idx k))) 0 = 0) ∧
    ((![1, 0] : Fin 2 → ℝ) ∈ frontier W ∧ (![1, 0] : Fin 2 → ℝ) ∈ intrinsicFrontier ℝ W ∧
      lastModeVecContract (grassmannTensor (fun k ↦ A.col (idx k))) ![1, 0] ≠ 0) := by
  intro A b W idx
  have hW_mem : ∀ x : Fin 2 → ℝ, x ∈ W ↔ (-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (-1 ≤ x 1 ∧ x 1 ≤ 1) := by
    intro x
    rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
    constructor
    · intro h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      have h3 := h 3
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, A, b,
        Matrix.of_apply] at h0 h1 h2 h3
      norm_num at h0 h1 h2 h3
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩ i
      fin_cases i <;>
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, A, b,
          Matrix.of_apply] <;> norm_num <;> linarith
  have hW_eq : W = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x
    rw [hW_mem]
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies, Fin.forall_fin_two]
  have hbdd : Bornology.IsBounded W := by
    rw [hW_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).isBounded
  have hpoly : Convex.IsPolytope W :=
    isPolytope_transpose_halfspacePolyhedron_of_isBounded hbdd
  have hconvpoly : TauCeti.IsConvexPolyhedron W :=
    isConvexPolyhedron_transpose_halfspacePolyhedron A b
  have hcol0 : A.col (idx 0) = ![1, 0] := by ext i; fin_cases i <;> rfl
  have hcol1 : A.col (idx 1) = ![0, 1] := by ext i; fin_cases i <;> rfl
  have hli : LinearIndependent ℝ (fun k ↦ A.col (idx k)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congr_fun hc 0
    have h1 := congr_fun hc 1
    simp only [Fin.sum_univ_two, hcol0, hcol1, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    intro k
    fin_cases k
    · change c 0 = 0; linarith
    · change c 1 = 0; linarith
  have hspan_top : Submodule.span ℝ (Set.range (fun k ↦ A.col (idx k))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = x 0 • A.col (idx 0) + x 1 • A.col (idx 1) := by
      ext i; fin_cases i <;> simp [hcol0, hcol1]
    rw [hx]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hspan : Submodule.span ℝ (Set.range (fun k ↦ A.col (idx k))) =
      Submodule.span ℝ (Set.range A.col) := by
    rw [hspan_top]
    exact (top_le_iff.mp (hspan_top ▸ Submodule.span_mono (fun _ ⟨k, hk⟩ ↦ ⟨idx k, hk⟩))).symm
  have hrank : A.rank = 2 := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hspan, hspan_top, finrank_top, Module.finrank_fin_fun]
  have hint : interior W = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioo (-1 : ℝ) 1) := by
    rw [hW_eq, interior_pi_set Set.finite_univ]
    ext x
    simp [interior_Icc]
  have haff : affineSpan ℝ W = ⊤ := by
    have h0 : (0 : Fin 2 → ℝ) ∈ W := (hW_mem 0).mpr (by norm_num)
    have he0 : (![1, 0] : Fin 2 → ℝ) ∈ W := (hW_mem _).mpr (by norm_num)
    have he1 : (![0, 1] : Fin 2 → ℝ) ∈ W := (hW_mem _).mpr (by norm_num)
    rw [eq_top_iff]
    intro x _
    have hdir : (affineSpan ℝ W).direction = ⊤ := by
      rw [eq_top_iff]
      intro v _
      have hv0 : (![1, 0] : Fin 2 → ℝ) ∈ (affineSpan ℝ W).direction := by
        have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ W he0)
          (subset_affineSpan ℝ W h0)
        simpa using this
      have hv1 : (![0, 1] : Fin 2 → ℝ) ∈ (affineSpan ℝ W).direction := by
        have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ W he1)
          (subset_affineSpan ℝ W h0)
        simpa using this
      have hv : v = v 0 • (![1, 0] : Fin 2 → ℝ) + v 1 • (![0, 1] : Fin 2 → ℝ) := by
        ext i; fin_cases i <;> simp
      rw [hv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv0) (Submodule.smul_mem _ _ hv1)
    have hmem : x -ᵥ (0 : Fin 2 → ℝ) ∈ (affineSpan ℝ W).direction := by
      rw [hdir]; trivial
    have := AffineSubspace.vadd_mem_of_mem_direction hmem (subset_affineSpan ℝ W h0)
    simpa using this
  have h0_int : (0 : Fin 2 → ℝ) ∈ interior W := by
    rw [hint]
    simp
  have h0_nfr : (0 : Fin 2 → ℝ) ∉ frontier W := by
    rw [frontier, Set.mem_sdiff, not_and_or]
    exact Or.inr (not_not.mpr h0_int)
  have h0_nifr : (0 : Fin 2 → ℝ) ∉ intrinsicFrontier ℝ W :=
    fun h ↦ h0_nfr (intrinsicFrontier_subset_frontier h)
  have h0_zero : lastModeVecContract (grassmannTensor (fun k ↦ A.col (idx k))) 0 = 0 :=
    lastModeVecContract_zero_right _
  have he0_mem : (![1, 0] : Fin 2 → ℝ) ∈ W := (hW_mem _).mpr (by norm_num)
  have he0_nint : (![1, 0] : Fin 2 → ℝ) ∉ interior W := by
    rw [hint]
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have he0_fr : (![1, 0] : Fin 2 → ℝ) ∈ frontier W :=
    ⟨subset_closure he0_mem, he0_nint⟩
  have he0_ifr : (![1, 0] : Fin 2 → ℝ) ∈ intrinsicFrontier ℝ W := by
    rw [← closure_sdiff_intrinsicInterior, Set.mem_sdiff]
    refine ⟨subset_closure he0_mem, fun hiint ↦ he0_nint ?_⟩
    rcases mem_intrinsicInterior.mp hiint with ⟨y, hy_int, hy_eq⟩
    rw [mem_interior_iff_mem_nhds, nhds_induced] at hy_int
    rcases Filter.mem_comap.mp hy_int with ⟨U, hU_nhds, hU_sub⟩
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset (hy_eq ▸ hU_nhds) fun z hz ↦ ?_
    have hz_aff : z ∈ affineSpan ℝ W := by rw [haff]; trivial
    exact hU_sub (a := ⟨z, hz_aff⟩) hz
  have he0_ne : lastModeVecContract (grassmannTensor (fun k ↦ A.col (idx k))) ![1, 0] ≠ 0 := by
    rw [ne_eq, thm3_9_repaired A idx hli hspan]
    intro h0
    have h00 := congr_fun h0 0
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A] at h00
  exact ⟨hpoly, hconvpoly, hrank, hli, hspan, ⟨h0_nfr, h0_nifr, h0_zero⟩,
    ⟨he0_fr, he0_ifr, he0_ne⟩⟩

end Papers.arxiv_2208_11023
