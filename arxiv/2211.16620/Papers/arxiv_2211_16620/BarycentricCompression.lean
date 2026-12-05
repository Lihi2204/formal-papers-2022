module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alvise Sommariva, Marco Vianello,
   "TetraFreeQ: tetrahedra-free quadrature on polyhedral elements", arXiv:2211.16620 (v1),
   https://arxiv.org/abs/2211.16620. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.NumericalAnalysis.Approximation.Wilhelmsen
public import PaperLib.Optimization.Conic.NonnegativeLeastSquares
public import Papers.arxiv_2211_16620.ChebyshevMoments
public import Papers.arxiv_2211_16620.FaceQuadrature
public import Papers.arxiv_2211_16620.TetraFreeQ
public import Papers.arxiv_2211_16620.TetrahedralComparison

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Reference-Tetrahedron Barycentric Transfer, Table 1, and Discrete Compression (`Q_{TC}`)

Formalizes the remaining general constructions of Remark 2.2
(`polyhedra_APNUM.tex`, `arXiv:2211.16620v1`, lines 401–447)
under standard Lean axioms:

1. **Paper reference tetrahedron (`lines 404–405`)**: `paperRefTetrahedronVertices` with vertices
   `(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 1)`, `affineIndependent_paperRefTetrahedronVertices`,
   `paperRefTetrahedron`, `closedInterior_paperRefTetrahedron`, and `volume_paperRefTetrahedron`.
2. **General barycentric rule transfer (`lines 411–412`)**: `barycentricTetNodes`,
   `barycentricTetWeights`, `barycentricTet_exact_deg`, and `barycentricTet_stroud_exact_deg`,
   transferring any interior positive reference rule `(lam, w_ref)` exact on
   `TauCeti.polynomialsDegLE (Fin 3) n` over `paperRefTetrahedron.closedInterior` (and
   specifically the `((n + 2) / 2)^3`-point Stroud rule for arbitrary degree `n`) to any
   3-simplex `M` in `ℝ³`.
3. **General Carathéodory–Tchakaloff discrete measure compression (`lines 439–446`)**:
   `compressDiscreteQuadrature` and `compositeBarycentricTet_compression`, compressing any exact
   positive quadrature rule (in particular, a composite barycentric tetrahedral rule) via NNLS to a
   positive sub-rule of cardinality `1 ≤ ν_TC ≤ min ((n + 1)(n + 2)(n + 3) / 6) (T * ν_ref)`
   with optimal conditioning `1`.
4. **Table 1 near-minimal rule cardinalities (`lines 422–426`)**: `table1NearMinimalCard` and
   `table1_nearMinimal_card` for `n = 1, ..., 20`, plus a genuine `T = 2` (`Fin 2`,
   non-`Subsingleton`) regular-tetrahedron mesh witness (`reflectXOne`, `twoRegularTetrahedra`,
   `aedisjoint_twoRegularTetrahedra`, and `compositeBarycentricTet_twoRegularTetrahedra_witness`).

## Formalization notes

None in this module; see `Papers/arxiv-2211.16620/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2211.16620/Errata.lean` for Section 2.1 Eq. `(mc3)`, lines 261–270, and
Remark 2.1.
-/

public section

namespace Papers.arxiv_2211_16620

open EuclideanGeometry Filter MeasureTheory MvPolynomial Set
open scoped EuclideanGeometry Matrix RealInnerProductSpace

/-! ### 1. Table 1 Near-Minimal Reference-Tetrahedron Rule Cardinalities (`lines 422–426`) -/

section TableOne

/-- Near-minimal PI rule cardinalities on the reference tetrahedron for degrees `n = 1, ..., 20`
from Table 1 (`polyhedra_APNUM.tex:422–426`), totalized to `0` outside `1 ≤ n ≤ 20`. -/
@[expose] def table1NearMinimalCard (n : ℕ) : ℕ :=
  match n with
  | 1 => 1 | 2 => 4 | 3 => 6 | 4 => 11 | 5 => 14
  | 6 => 23 | 7 => 31 | 8 => 44 | 9 => 57 | 10 => 74
  | 11 => 94 | 12 => 117 | 13 => 144 | 14 => 175 | 15 => 207
  | 16 => 247 | 17 => 288 | 18 => 338 | 19 => 390 | 20 => 448
  | _ => 0

theorem table1NearMinimalCard_def (n : ℕ) :
    table1NearMinimalCard n =
      match n with
      | 1 => 1 | 2 => 4 | 3 => 6 | 4 => 11 | 5 => 14
      | 6 => 23 | 7 => 31 | 8 => 44 | 9 => 57 | 10 => 74
      | 11 => 94 | 12 => 117 | 13 => 144 | 14 => 175 | 15 => 207
      | 16 => 247 | 17 => 288 | 18 => 338 | 19 => 390 | 20 => 448
      | _ => 0 := rfl

/-- Exact Table 1 (`lines 422–426`) near-minimal cardinalities for `n = 1, ..., 20`, verifying
that each cardinality is strictly below `dim(P_n^3) = (n + 1)(n + 2)(n + 3)/6` and at most the
Stroud count `⌈(n + 1)/2⌉³ = ((n + 2)/2)³`. -/
theorem table1_nearMinimal_card :
    (∀ n ∈ Finset.Icc 1 20,
      table1NearMinimalCard n < (n + 1) * (n + 2) * (n + 3) / 6 ∧
      table1NearMinimalCard n ≤ ((n + 2) / 2) ^ 3) ∧
    List.map table1NearMinimalCard (List.range' 1 20) =
      [1, 4, 6, 11, 14, 23, 31, 44, 57, 74, 94, 117, 144, 175, 207, 247, 288, 338, 390, 448] := by
  decide

end TableOne

noncomputable section

/-! ### 2. Reference Tetrahedron `(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 1)` (`line 405`) -/

section ReferenceTetrahedron

/-- Reference tetrahedron vertices `(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 1)` (`line 405`). -/
@[expose] def paperRefTetrahedronVertices : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0], !₂[0, 0, 1]]

theorem paperRefTetrahedronVertices_def :
    paperRefTetrahedronVertices = ![!₂[1, 0, 0], !₂[0, 1, 0], !₂[0, 0, 0], !₂[0, 0, 1]] := rfl

@[simp, grind =]
theorem paperRefTetrahedronVertices_zero : paperRefTetrahedronVertices 0 = !₂[1, 0, 0] := rfl

@[simp, grind =]
theorem paperRefTetrahedronVertices_one : paperRefTetrahedronVertices 1 = !₂[0, 1, 0] := rfl

@[simp, grind =]
theorem paperRefTetrahedronVertices_two : paperRefTetrahedronVertices 2 = !₂[0, 0, 0] := rfl

@[simp, grind =]
theorem paperRefTetrahedronVertices_three : paperRefTetrahedronVertices 3 = !₂[0, 0, 1] := rfl

/-- Vertex permutation mapping `orthogonalCornerTetrahedron` to `paperRefTetrahedron`. -/
@[expose] def paperRefPerm : Fin 4 ≃ Fin 4 where
  toFun := ![2, 0, 1, 3]
  invFun := ![1, 2, 0, 3]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

theorem paperRefPerm_def :
    paperRefPerm =
      { toFun := ![2, 0, 1, 3]
        invFun := ![1, 2, 0, 3]
        left_inv := fun i ↦ by fin_cases i <;> rfl
        right_inv := fun i ↦ by fin_cases i <;> rfl } := rfl

/-- The four reference tetrahedron vertices `(1,0,0), (0,1,0), (0,0,0), (0,0,1)` are affinely
independent. -/
theorem affineIndependent_paperRefTetrahedronVertices :
    AffineIndependent ℝ paperRefTetrahedronVertices := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 2, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 2}) =
      {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩} := by
    ext ⟨x, hx⟩; fin_cases x
    · simp
    · simp
    · exact (hx rfl).elim
    · simp
  change ∑ x ∈ (Finset.univ : Finset {x : Fin 4 // x ≠ 2}),
    g x • (paperRefTetrahedronVertices x -ᵥ paperRefTetrahedronVertices 2) = 0 at hg
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hg
  have hc0 : g ⟨0, by decide⟩ = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
  have hc1 : g ⟨1, by decide⟩ = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  have hc3 : g ⟨3, by decide⟩ = 0 := by
    simpa [vsub_eq_sub] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
  rcases i with ⟨x, hx⟩
  fin_cases x <;> first | exact (hx rfl).elim | exact hc0 | exact hc1 | exact hc3

/-- Paper reference tetrahedron on `(1, 0, 0), (0, 1, 0), (0, 0, 0), (0, 0, 1)` (`line 405`). -/
@[expose] def paperRefTetrahedron : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ⟨paperRefTetrahedronVertices, affineIndependent_paperRefTetrahedronVertices⟩

theorem paperRefTetrahedron_def :
    paperRefTetrahedron =
      ⟨paperRefTetrahedronVertices, affineIndependent_paperRefTetrahedronVertices⟩ := rfl

@[simp, grind =]
theorem paperRefTetrahedron_points :
    paperRefTetrahedron.points = paperRefTetrahedronVertices := rfl

private lemma paperRefTetrahedron_eq_reindex :
    paperRefTetrahedron = EuclideanGeometry.orthogonalCornerTetrahedron.reindex paperRefPerm := by
  apply Affine.Simplex.ext
  intro i
  fin_cases i <;> rfl

theorem closedInterior_paperRefTetrahedron :
    paperRefTetrahedron.closedInterior =
      EuclideanGeometry.orthogonalCornerTetrahedron.closedInterior := by
  rw [paperRefTetrahedron_eq_reindex, Affine.Simplex.closedInterior_reindex]

theorem volume_orthogonalCornerTetrahedron :
    EuclideanGeometry.orthogonalCornerTetrahedron.volume = 1 / 6 := by
  have h1 := stroud_quadrature_orthogonalCornerTetrahedron_const
  dsimp only at h1
  rw [← Finset.mul_sum, Quadrature.sum_tetraStroudWeight (by norm_num)] at h1
  linarith

theorem volume_paperRefTetrahedron : paperRefTetrahedron.volume = 1 / 6 := by
  rw [paperRefTetrahedron_eq_reindex, Affine.Simplex.volume_reindex,
    volume_orthogonalCornerTetrahedron]

end ReferenceTetrahedron

/-! ### 3. General Barycentric Rule Transfer (`lines 411–412`) -/

section BarycentricTransfer

/-- Barycentric quadrature nodes `∑ k, λ_{j,k} • M.points k` on a general 3-simplex `M`. -/
@[expose] def barycentricTetNodes (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {ν_ref : ℕ} (lam : Fin ν_ref → Fin 4 → ℝ) : Fin ν_ref → EuclideanSpace ℝ (Fin 3) :=
  fun j ↦ ∑ k : Fin 4, lam j k • M.points k

theorem barycentricTetNodes_def (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) {ν_ref : ℕ}
    (lam : Fin ν_ref → Fin 4 → ℝ) :
    barycentricTetNodes M lam = fun j ↦ ∑ k : Fin 4, lam j k • M.points k := rfl

@[simp, grind =]
theorem barycentricTetNodes_apply (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) {ν_ref : ℕ}
    (lam : Fin ν_ref → Fin 4 → ℝ) (j : Fin ν_ref) :
    barycentricTetNodes M lam j = ∑ k : Fin 4, lam j k • M.points k := rfl

/-- Scaled quadrature weights `(6 * vol(M)) * w_ref j` on a general 3-simplex `M`. -/
@[expose] def barycentricTetWeights (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {ν_ref : ℕ} (w_ref : Fin ν_ref → ℝ) : Fin ν_ref → ℝ :=
  fun j ↦ (6 * M.volume) * w_ref j

theorem barycentricTetWeights_def (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) {ν_ref : ℕ}
    (w_ref : Fin ν_ref → ℝ) :
    barycentricTetWeights M w_ref = fun j ↦ (6 * M.volume) * w_ref j := rfl

@[simp, grind =]
theorem barycentricTetWeights_apply (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    {ν_ref : ℕ} (w_ref : Fin ν_ref → ℝ) (j : Fin ν_ref) :
    barycentricTetWeights M w_ref j = (6 * M.volume) * w_ref j := rfl

private lemma barycentricTetNodes_paperRef (lam : Fin 4 → ℝ) (j : Fin 3) :
    (∑ k : Fin 4, lam k • paperRefTetrahedron.points k) j =
      ![lam 0, lam 1, lam 3] j := by
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp

private def permSimplexCoordMap (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    (Fin 3 → ℝ) →ᵃ[ℝ] (Fin 3 → ℝ) where
  toFun u := (tetAffineMap (M.reindex paperRefPerm.symm) u).ofLp
  linear :=
    { toFun u := ((tetAffineMap (M.reindex paperRefPerm.symm)).linear u).ofLp
      map_add' u v := by rw [map_add]; rfl
      map_smul' c u := by rw [map_smul]; rfl }
  map_vadd' u v := by
    change (tetAffineMap (M.reindex paperRefPerm.symm) (v +ᵥ u)).ofLp =
      ((tetAffineMap (M.reindex paperRefPerm.symm)).linear v).ofLp +
        (tetAffineMap (M.reindex paperRefPerm.symm) u).ofLp
    rw [(tetAffineMap (M.reindex paperRefPerm.symm)).map_vadd]; rfl

/-- **Barycentric quadrature transfer (Remark 2.2, `lines 411–412`)**: any interior positive
reference rule `(lam, w_ref)` exact on `TauCeti.polynomialsDegLE (Fin 3) n` over
`paperRefTetrahedron.closedInterior` transfers to an interior positive rule on any 3-simplex `M`
with optimal conditioning `1` and exactness on `TauCeti.polynomialsDegLE (Fin 3) n` over
`M.closedInterior`. -/
theorem barycentricTet_exact_deg (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (n : ℕ)
    {ν_ref : ℕ} (lam : Fin ν_ref → Fin 4 → ℝ) (w_ref : Fin ν_ref → ℝ)
    (hlam_pos : ∀ j k, 0 < lam j k) (hlam_sum : ∀ j, ∑ k : Fin 4, lam j k = 1)
    (hw_ref : ∀ j, 0 < w_ref j)
    (href_exact : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in paperRefTetrahedron.closedInterior, p x =
        ∑ j : Fin ν_ref, w_ref j * p (barycentricTetNodes paperRefTetrahedron lam j)) :
    0 < ν_ref ∧
    (∀ j, barycentricTetNodes M lam j ∈ M.interior) ∧
    (∀ j, 0 < barycentricTetWeights M w_ref j) ∧
    quadConditioning (barycentricTetWeights M w_ref) = 1 ∧
    ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in M.closedInterior, p x =
        ∑ j : Fin ν_ref, barycentricTetWeights M w_ref j * p (barycentricTetNodes M lam j) := by
  have hν_pos : 0 < ν_ref := by
    by_contra h0
    have hν0 : ν_ref = 0 := by omega
    subst hν0
    have h1 := href_exact (fun _ ↦ 1) (TauCeti.const_mem_polynomialsDegLE (Fin 3) n 1)
    rw [Fintype.sum_empty, setIntegral_one_eq_measureReal,
      ← paperRefTetrahedron.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      volume_paperRefTetrahedron] at h1
    norm_num at h1
  have hmem_int : ∀ j, barycentricTetNodes M lam j ∈ M.interior := fun j ↦ by
    rw [barycentricTetNodes_apply,
      ← Finset.affineCombination_eq_linear_combination _ _ _ (hlam_sum j),
      M.affineCombination_mem_interior_iff (hlam_sum j)]
    intro k
    let k' : Fin 4 := if k = 0 then 1 else 0
    have hne : k ≠ k' := by fin_cases k <;> simp [k']
    have hle_sum : lam j k + lam j k' ≤ ∑ m : Fin 4, lam j m :=
      Finset.add_le_sum (fun m _ ↦ (hlam_pos j m).le) (Finset.mem_univ k)
        (Finset.mem_univ k') hne
    exact ⟨hlam_pos j k, by linarith [hlam_pos j k', hlam_sum j]⟩
  have hw_pos : ∀ j, 0 < barycentricTetWeights M w_ref j := fun j ↦
    mul_pos (mul_pos (by norm_num) M.volume_pos) (hw_ref j)
  have hcond : quadConditioning (barycentricTetWeights M w_ref) = 1 :=
    quadConditioning_eq_one_of_pos hν_pos hw_pos
  have hex : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in M.closedInterior, p x =
        ∑ j : Fin ν_ref, barycentricTetWeights M w_ref j * p (barycentricTetNodes M lam j) := by
    intro p hp
    obtain ⟨P, hP_deg, hP_eq⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin 3)).mp hp
    let M' := M.reindex paperRefPerm.symm
    let P' := affinePullbackPoly (permSimplexCoordMap M) P
    have hP'_deg : P'.totalDegree ≤ n := (totalDegree_affinePullbackPoly_le _ P).trans hP_deg
    let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ MvPolynomial.eval y.ofLp P'
    have hq_mem : q ∈ TauCeti.polynomialsDegLE (Fin 3) n := by
      rw [TauCeti.mem_polynomialsDegLE_iff]
      exact ⟨P', hP'_deg, by ext y; exact TauCeti.polynomialEvalₗ_apply (Fin 3) P' y⟩
    have hq_pt : ∀ u : Fin 3 → ℝ, p (tetAffineMap M' u) = q (WithLp.toLp 2 u) := fun u ↦ by
      rw [← hP_eq, TauCeti.polynomialEvalₗ_apply]; dsimp [q]; rw [eval_affinePullbackPoly]; rfl
    have htet_ortho : ∀ u : Fin 3 → ℝ,
        tetAffineMap EuclideanGeometry.orthogonalCornerTetrahedron u = WithLp.toLp 2 u :=
      fun u ↦ by ext i; fin_cases i <;> simp [tetAffineMap_apply]
    have hM_int : ∫ x in M.closedInterior, p x =
        (6 * M.volume) * Quadrature.tetraIntegral (fun u ↦ p (tetAffineMap M' u)) := by
      rw [← Affine.Simplex.closedInterior_reindex M paperRefPerm.symm,
        integral_closedInterior_tetrahedron_eq M' (continuous_of_mem_polynomialsDegLE hp),
        Affine.Simplex.volume_reindex]
    have href_int : ∫ y in paperRefTetrahedron.closedInterior, q y =
        Quadrature.tetraIntegral (fun u ↦ p (tetAffineMap M' u)) := by
      rw [closedInterior_paperRefTetrahedron,
        integral_closedInterior_tetrahedron_eq EuclideanGeometry.orthogonalCornerTetrahedron
          (continuous_of_mem_polynomialsDegLE hq_mem),
        volume_orthogonalCornerTetrahedron, show (6 : ℝ) * (1 / 6) = 1 by norm_num, one_mul]
      congr 1; ext u; rw [htet_ortho u, hq_pt u]
    have hnode_eq : ∀ j : Fin ν_ref,
        q (barycentricTetNodes paperRefTetrahedron lam j) = p (barycentricTetNodes M lam j) :=
      fun j ↦ by
        let u : Fin 3 → ℝ := ![lam j 0, lam j 1, lam j 3]
        have hu_eq : barycentricTetNodes paperRefTetrahedron lam j = WithLp.toLp 2 u := by
          ext i; exact barycentricTetNodes_paperRef (lam j) i
        have hM_node : tetAffineMap M' u = barycentricTetNodes M lam j := by
          rw [tetAffineMap_apply, barycentricTetNodes_apply, Fin.sum_univ_four]
          have hsum := hlam_sum j; rw [Fin.sum_univ_four] at hsum
          have h2 : lam j 2 = 1 - lam j 0 - lam j 1 - lam j 3 := by linarith
          change M.points 2 + u 0 • (M.points 0 - M.points 2) +
            u 1 • (M.points 1 - M.points 2) + u 2 • (M.points 3 - M.points 2) = _
          rw [h2]; dsimp [u]; module
        rw [hu_eq, ← hq_pt u, hM_node]
    rw [hM_int, ← href_int, href_exact q hq_mem, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [barycentricTetWeights_apply, hnode_eq j]; ring
  exact ⟨hν_pos, hmem_int, hw_pos, hcond, hex⟩

/-- **Stroud barycentric transfer for arbitrary degree `n : ℕ` (Remark 2.2, `lines 407–412`)**:
for every `n : ℕ` and any 3-simplex `M` in `ℝ³`, transferring the `m = stroudDegreeCount n` Stroud
reference rule (`tetStroudBarycentric m ∘ paperRefPerm.symm` with weights
`Quadrature.tetraStroudWeight m` on `paperRefTetrahedron`) via `barycentricTet_exact_deg` yields a
positive interior rule on `M` with `((n + 2) / 2) ^ 3` nodes, optimal conditioning `1`, and
exactness on `TauCeti.polynomialsDegLE (Fin 3) n`. -/
theorem barycentricTet_stroud_exact_deg (M : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (n : ℕ) :
    let m := stroudDegreeCount n
    let e_q : Fin (((n + 2) / 2) ^ 3) ≃ Fin m × Fin m × Fin m :=
      (Fintype.equivFinOfCardEq (card_stroudDegreeCount_cube n)).symm
    let lam : Fin (((n + 2) / 2) ^ 3) → Fin 4 → ℝ :=
      fun j k ↦ tetStroudBarycentric m (e_q j) (paperRefPerm.symm k)
    let w_ref : Fin (((n + 2) / 2) ^ 3) → ℝ :=
      fun j ↦ Quadrature.tetraStroudWeight m (e_q j)
    0 < ((n + 2) / 2) ^ 3 ∧
    (∀ j, barycentricTetNodes M lam j ∈ M.interior) ∧
    (∀ j, 0 < barycentricTetWeights M w_ref j) ∧
    quadConditioning (barycentricTetWeights M w_ref) = 1 ∧
    ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in M.closedInterior, p x =
        ∑ j : Fin (((n + 2) / 2) ^ 3),
          barycentricTetWeights M w_ref j * p (barycentricTetNodes M lam j) := by
  intro m e_q lam w_ref
  have hlam_pos : ∀ j k, 0 < lam j k := fun j k ↦
    tetStroudBarycentric_pos m (e_q j) (paperRefPerm.symm k)
  have hlam_sum : ∀ j, ∑ k : Fin 4, lam j k = 1 := fun j ↦ by
    simpa [lam] using
      (Fintype.sum_equiv paperRefPerm.symm
        (fun k ↦ tetStroudBarycentric m (e_q j) (paperRefPerm.symm k))
        (fun k ↦ tetStroudBarycentric m (e_q j) k) (fun _ ↦ rfl)).trans
        (sum_tetStroudBarycentric m (e_q j))
  have hw_ref : ∀ j, 0 < w_ref j := fun j ↦ Quadrature.tetraStroudWeight_pos m (e_q j)
  have href_exact : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in paperRefTetrahedron.closedInterior, p x =
        ∑ j : Fin (((n + 2) / 2) ^ 3),
          w_ref j * p (barycentricTetNodes paperRefTetrahedron lam j) := by
    intro p hp
    have hst :=
      (tetrahedron_stroud_exact_deg EuclideanGeometry.orthogonalCornerTetrahedron n).2.2.2.2.2
        p hp
    have hnode : ∀ q : Fin m × Fin m × Fin m,
        barycentricTetNodes paperRefTetrahedron lam (e_q.symm q) =
          tetAffineMap EuclideanGeometry.orthogonalCornerTetrahedron
            (Quadrature.tetraStroudNode m q) := fun q ↦ by
      rw [barycentricTetNodes_apply,
        ← sum_smul_tetStroudBarycentric EuclideanGeometry.orthogonalCornerTetrahedron m q]
      dsimp only [lam]
      simp only [Equiv.apply_symm_apply]
      rw [paperRefTetrahedron_eq_reindex]
      exact Fintype.sum_equiv paperRefPerm.symm
        (fun k ↦ tetStroudBarycentric m q (paperRefPerm.symm k) •
          (EuclideanGeometry.orthogonalCornerTetrahedron.reindex paperRefPerm).points k)
        (fun k ↦ tetStroudBarycentric m q k •
          EuclideanGeometry.orthogonalCornerTetrahedron.points k)
        fun k ↦ by rw [Affine.Simplex.reindex_points]; rfl
    have hwt : ∀ q : Fin m × Fin m × Fin m,
        (6 * EuclideanGeometry.orthogonalCornerTetrahedron.volume) *
            Quadrature.tetraStroudWeight m q =
          w_ref (e_q.symm q) := fun q ↦ by
      rw [volume_orthogonalCornerTetrahedron, show (6 : ℝ) * (1 / 6) = 1 by norm_num, one_mul]
      dsimp only [w_ref]
      rw [Equiv.apply_symm_apply]
    rw [closedInterior_paperRefTetrahedron, hst]
    refine (Fintype.sum_equiv e_q
      (fun j ↦ w_ref j * p (barycentricTetNodes paperRefTetrahedron lam j))
      (fun q ↦ ((6 * EuclideanGeometry.orthogonalCornerTetrahedron.volume) *
          Quadrature.tetraStroudWeight m q) *
        p (tetAffineMap EuclideanGeometry.orthogonalCornerTetrahedron
          (Quadrature.tetraStroudNode m q)))
      fun j ↦ ?_).symm
    have hq_eq := hnode (e_q j)
    have hw_eq := hwt (e_q j)
    rw [Equiv.symm_apply_apply] at hq_eq hw_eq
    rw [hw_eq, hq_eq]
  exact barycentricTet_exact_deg M n lam w_ref hlam_pos hlam_sum hw_ref href_exact

end BarycentricTransfer

/-! ### 4. General Carathéodory–Tchakaloff Discrete Compression (`lines 439–446`) -/

section DiscreteCompression

/-- **Carathéodory–Tchakaloff discrete measure compression (Remark 2.2, `lines 439–446`)**:
given any compact domain `Ω ⊆ ℝ³` with nonempty interior and any starting positive rule
`(ν_T, X_T, w_T)` exact on `TauCeti.polynomialsDegLE (Fin 3) n`, solving the NNLS problem with
`(chebyshevVandermonde a b n X_T)ᵀ` and `chebyshevMoments Ω a b n` yields a zero-residual
primal-optimal KKT solution `(u, 0)` whose positive support gives a compressed rule
`(ν_TC, Q_TC, w_TC)` with `1 ≤ ν_TC ≤ min ((n + 1)(n + 2)(n + 3)/6) ν_T`, nodes inside
`Set.range X_T`, conditioning `1`, and exactness on `TauCeti.polynomialsDegLE (Fin 3) n`. -/
theorem compressDiscreteQuadrature {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ_comp : IsCompact Ω) (hΩ_int : (interior Ω).Nonempty)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    (ν_T : ℕ) (X_T : Fin ν_T → Ω) (w_T : Fin ν_T → ℝ) (hw_T : ∀ j, 0 < w_T j)
    (hex_T : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x = ∑ j : Fin ν_T, w_T j * p (X_T j).1) :
    ∃ (u : EuclideanSpace ℝ (Fin ν_T)) (ν_TC : ℕ) (Q_TC : Fin ν_TC → Ω) (w_TC : Fin ν_TC → ℝ),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X_T)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν_TC ∧ ν_TC ≤ (n + 1) * (n + 2) * (n + 3) / 6 ∧ ν_TC ≤ ν_T ∧
      (∀ j, Q_TC j ∈ Set.range X_T) ∧ (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 := by
  classical
  have hrep : ∀ f : polyDomainSubmodule Ω n,
      polyDomainIntegral Ω hΩ_comp n f = ∑ j : Fin ν_T, w_T j * f.1 (X_T j) := fun f ↦ by
    obtain ⟨p, hp, hfp⟩ := mem_polyDomainSubmodule_iff.mp f.2
    have hint : polyDomainIntegral Ω hΩ_comp n f = ∫ x in Ω, p x := by
      rw [polyDomainIntegral_apply, domainMeasure_def,
        show (fun x : Ω ↦ f.1 x) = fun x : Ω ↦ p x.1 from funext hfp]
      exact integral_subtype_comap hΩ_comp.isClosed.measurableSet p
    rw [hint, hex_T p hp]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hfp (X_T j)]
  have hTch : Quadrature.IsTchakaloffSet (polyDomainSubmodule Ω n)
      (polyDomainIntegral Ω hΩ_comp n) (Set.range X_T) :=
    Quadrature.exists_tchakaloffSet_of_nonneg_rule X_T w_T (fun j ↦ (hw_T j).le) hrep
  obtain ⟨u, hu_opt, hu_kkt, hu_nn, hu_eq, hu_card⟩ :=
    exists_nnls_kkt_of_tchakaloffPrefix hΩ_comp a b n X_T hTch
  let supp : Finset (Fin ν_T) := Finset.univ.filter fun l ↦ u l ≠ 0
  let e : Fin supp.card ≃ supp := supp.equivFin.symm
  let Q_TC : Fin supp.card → Ω := fun j ↦ X_T (e j).1
  let w_TC : Fin supp.card → ℝ := fun j ↦ u (e j).1
  have hw_TC : ∀ j, 0 < w_TC j := fun j ↦
    lt_of_le_of_ne (hu_nn (e j).1) (Ne.symm (Finset.mem_filter.mp (e j).2).2)
  have hmom : ∀ α : MultiIndex3 n,
      ∑ j : Fin supp.card, w_TC j * MvPolynomial.eval (Q_TC j).1.ofLp (prodChebyshevPoly a b α.1) =
        chebyshevMoments Ω a b n α := fun α ↦ by
    have hα := congrArg (fun v : EuclideanSpace ℝ (MultiIndex3 n) ↦ v α) hu_eq
    have hsplit : ∑ l : Fin ν_T, MvPolynomial.eval (X_T l).1.ofLp (prodChebyshevPoly a b α.1) *
        u.ofLp l =
        ∑ l ∈ supp, MvPolynomial.eval (X_T l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l : Fin ν_T ↦ u l ≠ 0)]
      have hz : ∑ l ∈ Finset.univ.filter (fun l : Fin ν_T ↦ ¬ u l ≠ 0),
          MvPolynomial.eval (X_T l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by simp [not_not.mp (Finset.mem_filter.mp hl).2]
      rw [hz, add_zero]
    have hreidx : ∑ j : Fin supp.card,
        w_TC j * MvPolynomial.eval (Q_TC j).1.ofLp (prodChebyshevPoly a b α.1) =
        ∑ l ∈ supp, MvPolynomial.eval (X_T l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l := by
      rw [Finset.sum_congr rfl (fun j _ ↦ mul_comm _ _),
        Fintype.sum_equiv e _ (fun s : supp ↦
          MvPolynomial.eval (X_T s.1).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp s.1)
          (fun _ ↦ rfl)]
      exact Finset.sum_coe_sort supp fun l ↦
        MvPolynomial.eval (X_T l).1.ofLp (prodChebyshevPoly a b α.1) * u.ofLp l
    exact hreidx.trans (hsplit.symm.trans hα)
  have hex_TC := exact_of_eq_chebyshevMoments hΩ_comp hab n Q_TC w_TC hmom
  have h1_le : 1 ≤ supp.card := by
    by_contra h0
    have hs0 : supp.card = 0 := by omega
    have : IsEmpty (Fin supp.card) := by rw [hs0]; infer_instance
    have hvol_pos : 0 < volume.real Ω := ENNReal.toReal_pos
      ((isOpen_interior.measure_pos volume hΩ_int).trans_le (measure_mono interior_subset)).ne'
      hΩ_comp.measure_lt_top.ne
    have h1 := hex_TC (fun _ ↦ (1 : ℝ)) (TauCeti.const_mem_polynomialsDegLE (Fin 3) n 1)
    rw [setIntegral_one_eq_measureReal, Fintype.sum_empty] at h1
    linarith
  exact ⟨u, supp.card, Q_TC, w_TC, hu_opt, hu_kkt, hu_eq, h1_le, hu_card,
    (Finset.card_le_univ supp).trans_eq (Fintype.card_fin ν_T),
    fun j ↦ Set.mem_range_self (e j).1, hw_TC, quadConditioning_eq_one_of_pos h1_le hw_TC, hex_TC⟩

/-- **Composite barycentric tetrahedral rule and Carathéodory–Tchakaloff compression**:
combining `barycentricTet_exact_deg` over an almost-disjoint tetrahedralization `M` of `Ω` (`0 < T`)
with `compressDiscreteQuadrature` compresses any exact `ν_ref`-point reference rule `(lam, w_ref)`
to a rule `(Q_TC, w_TC)` supported on the composite interior nodes with cardinality
`1 ≤ ν_TC ≤ min ((n + 1)(n + 2)(n + 3)/6) (T * ν_ref)` and optimal conditioning `1`. -/
theorem compositeBarycentricTet_compression {T : ℕ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ_comp : IsCompact Ω)
    (M : Fin T → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3)
    (hdisj : Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (M t).closedInterior))
    (hcov : Ω =ᵐ[volume] ⋃ t : Fin T, (M t).closedInterior)
    (hsub : ∀ t, (M t).closedInterior ⊆ Ω)
    (a b : Fin 3 → ℝ) (hab : ∀ i, a i ≠ b i) (n : ℕ)
    {ν_ref : ℕ} (lam : Fin ν_ref → Fin 4 → ℝ) (w_ref : Fin ν_ref → ℝ)
    (hlam_pos : ∀ j k, 0 < lam j k) (hlam_sum : ∀ j, ∑ k : Fin 4, lam j k = 1)
    (hw_ref : ∀ j, 0 < w_ref j)
    (href_exact : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in paperRefTetrahedron.closedInterior, p x =
        ∑ j : Fin ν_ref, w_ref j * p (barycentricTetNodes paperRefTetrahedron lam j)) :
    let e_idx : Fin (T * ν_ref) ≃ Fin T × Fin ν_ref := finProdFinEquiv.symm
    let X_T : Fin (T * ν_ref) → Ω := fun l ↦
      ⟨barycentricTetNodes (M (e_idx l).1) lam (e_idx l).2,
        hsub _ ((M _).interior_subset_closedInterior
          ((barycentricTet_exact_deg (M (e_idx l).1) n lam w_ref
            hlam_pos hlam_sum hw_ref href_exact).2.1 (e_idx l).2))⟩
    ∃ (u : EuclideanSpace ℝ (Fin (T * ν_ref))) (ν_TC : ℕ) (Q_TC : Fin ν_TC → Ω)
      (w_TC : Fin ν_TC → ℝ),
      NNLS.IsPrimalOptimal (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u ∧
      NNLS.IsKKT (chebyshevVandermonde a b n X_T)ᵀ (chebyshevMoments Ω a b n) u 0 ∧
      WithLp.toLp 2 ((chebyshevVandermonde a b n X_T)ᵀ *ᵥ u.ofLp) = chebyshevMoments Ω a b n ∧
      1 ≤ ν_TC ∧ ν_TC ≤ min ((n + 1) * (n + 2) * (n + 3) / 6) (T * ν_ref) ∧
      (∀ j, Q_TC j ∈ Set.range X_T) ∧
      (∀ j, (Q_TC j).1 ∈ ⋃ t, (M t).interior) ∧ (∀ j, (Q_TC j).1 ∈ interior Ω) ∧
      (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in Ω, p x = ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 := by
  intro e_idx X_T
  have hpiece : ∀ t : Fin T,
      (∀ j, barycentricTetNodes (M t) lam j ∈ (M t).interior) ∧
      (∀ j, 0 < barycentricTetWeights (M t) w_ref j) ∧
      ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
        ∫ x in (M t).closedInterior, p x =
          ∑ j : Fin ν_ref, barycentricTetWeights (M t) w_ref j *
            p (barycentricTetNodes (M t) lam j) := fun t ↦ by
    have ht := barycentricTet_exact_deg (M t) n lam w_ref hlam_pos hlam_sum hw_ref href_exact
    exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2.2⟩
  let w_T : Fin (T * ν_ref) → ℝ := fun l ↦ barycentricTetWeights (M (e_idx l).1) w_ref (e_idx l).2
  have hw_T : ∀ l, 0 < w_T l := fun l ↦ (hpiece (e_idx l).1).2.1 (e_idx l).2
  have hex_T : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) n,
      ∫ x in Ω, p x = ∑ l : Fin (T * ν_ref), w_T l * p (X_T l).1 := by
    intro p hp
    have hint : IntegrableOn p (⋃ t : Fin T, (M t).closedInterior) :=
      (continuous_of_mem_polynomialsDegLE hp).continuousOn.integrableOn_compact
        (isCompact_iUnion_closedInterior M)
    rw [setIntegral_congr_set hcov,
      integral_iUnion_ae (fun t ↦ (M t).isClosed_closedInterior.measurableSet.nullMeasurableSet)
        hdisj hint, tsum_fintype,
      Finset.sum_congr rfl fun t _ ↦ (hpiece t).2.2 p hp,
      ← Fintype.sum_prod_type (fun idx : Fin T × Fin ν_ref ↦
        barycentricTetWeights (M idx.1) w_ref idx.2 *
          p (barycentricTetNodes (M idx.1) lam idx.2))]
    exact (Fintype.sum_equiv e_idx (fun l ↦ w_T l * p (X_T l).1)
      (fun idx ↦ barycentricTetWeights (M idx.1) w_ref idx.2 *
        p (barycentricTetNodes (M idx.1) lam idx.2)) fun _ ↦ rfl).symm
  obtain ⟨u, ν_TC, Q_TC, w_TC, hu_opt, hu_kkt, hu_eq, h1_le, hle_dim, hle_T,
    hQ_mem, hw_TC, hcond, hex_TC⟩ :=
    compressDiscreteQuadrature hΩ_comp (nonempty_interior_of_tetMesh hT M hsub) a b hab n
      (T * ν_ref) X_T w_T hw_T hex_T
  refine ⟨u, ν_TC, Q_TC, w_TC, hu_opt, hu_kkt, hu_eq, h1_le, le_min hle_dim hle_T,
    hQ_mem, fun j ↦ ?_, fun j ↦ ?_, hw_TC, hcond, hex_TC⟩
  · obtain ⟨l, hl⟩ := hQ_mem j; rw [← hl]
    exact Set.mem_iUnion.mpr ⟨(e_idx l).1, (hpiece (e_idx l).1).1 (e_idx l).2⟩
  · obtain ⟨l, hl⟩ := hQ_mem j; rw [← hl]
    exact simplex_interior_subset_interior (hsub (e_idx l).1) ((hpiece (e_idx l).1).1 (e_idx l).2)

end DiscreteCompression

/-! ### 5. Concrete `T = 2` Witness on `paperRefTetrahedron` and `regularTetrahedron` -/

section Witnesses

/-- Reflection across the hyperplane `x₀ = 1` in `ℝ³`, mapping `x ↦ (2 - x₀, x₁, x₂)`. -/
@[expose] def reflectXOne : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v ↦ !₂[-v 0, v 1, v 2]
      invFun := fun v ↦ !₂[-v 0, v 1, v 2]
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp
      norm_map' := fun v ↦ by simp [EuclideanSpace.norm_eq, Fin.sum_univ_three] }
  L.toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 3)) !₂[2, 0, 0])

theorem reflectXOne_apply (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXOne x = !₂[2 - x 0, x 1, x 2] := by
  ext i
  fin_cases i <;> simp [reflectXOne, vadd_eq_add]
  ring

@[simp, grind =]
theorem reflectXOne_apply_zero (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXOne x 0 = 2 - x 0 := by
  rw [reflectXOne_apply]; rfl

@[simp, grind =]
theorem reflectXOne_apply_one (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXOne x 1 = x 1 := by
  rw [reflectXOne_apply]; rfl

@[simp, grind =]
theorem reflectXOne_apply_two (x : EuclideanSpace ℝ (Fin 3)) :
    reflectXOne x 2 = x 2 := by
  rw [reflectXOne_apply]; rfl

/-- Genuine two-simplex mesh (`T = 2`, non-`Subsingleton`) joining `regularTetrahedron` (in
`x₀ ≤ 1`) with its reflection across `x₀ = 1` (in `1 ≤ x₀`). -/
@[expose] def twoRegularTetrahedra : Fin 2 → Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 :=
  ![EuclideanGeometry.regularTetrahedron,
    EuclideanGeometry.regularTetrahedron.map reflectXOne.toAffineMap reflectXOne.injective]

theorem twoRegularTetrahedra_def :
    twoRegularTetrahedra =
      ![EuclideanGeometry.regularTetrahedron,
        EuclideanGeometry.regularTetrahedron.map
          reflectXOne.toAffineMap reflectXOne.injective] := rfl

@[simp, grind =]
theorem twoRegularTetrahedra_zero :
    twoRegularTetrahedra 0 = EuclideanGeometry.regularTetrahedron := rfl

@[simp, grind =]
theorem twoRegularTetrahedra_one :
    twoRegularTetrahedra 1 =
      EuclideanGeometry.regularTetrahedron.map
        reflectXOne.toAffineMap reflectXOne.injective := rfl

private lemma volume_setOf_coord0_eq_one :
    volume {x : EuclideanSpace ℝ (Fin 3) | x 0 = (1 : ℝ)} = 0 := by
  let dir : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0).toLinearMap
  let H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    AffineSubspace.mk' (EuclideanSpace.single 0 (1 : ℝ)) dir
  have hH_ne : H ≠ ⊤ := by
    intro htop
    have hmem : ((2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ H := by
      simp [htop]
    rw [AffineSubspace.mem_mk', vsub_eq_sub] at hmem
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0)
      ((2 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) -
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 at hmem
    simp at hmem
    norm_num at hmem
  have hH_eq : (H : Set (EuclideanSpace ℝ (Fin 3))) =
      {x : EuclideanSpace ℝ (Fin 3) | x 0 = (1 : ℝ)} := by
    ext x
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
    change (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0)
      (x - EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = 0 ↔ x 0 = 1
    simp [sub_eq_zero]
  rw [← hH_eq]
  exact MeasureTheory.Measure.addHaar_affineSubspace volume H hH_ne

private lemma coord0_le_one_of_mem_regularTetrahedron
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ EuclideanGeometry.regularTetrahedron.closedInterior) : x 0 ≤ 1 := by
  rcases hx with ⟨w, hw1, hw01, hcomb⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
  have hx0 : x 0 =
      (∑ i : Fin 4, w i • EuclideanGeometry.regularTetrahedron.points i) 0 := by
    rw [hcomb]
  rw [hx0, Fin.sum_univ_four]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanGeometry.regularTetrahedron_points,
    EuclideanGeometry.regularTetrahedronVertices_zero,
    EuclideanGeometry.regularTetrahedronVertices_one,
    EuclideanGeometry.regularTetrahedronVertices_two,
    EuclideanGeometry.regularTetrahedronVertices_three]
  rw [Fin.sum_univ_four] at hw1
  have h0 := (hw01 0).1
  have h1 := (hw01 1).1
  have h2 := (hw01 2).1
  have h3 := (hw01 3).1
  simp only [Matrix.cons_val_zero]
  linarith

/-- Nontrivial `AEDisjoint volume` proof for the two-tetrahedron mesh `twoRegularTetrahedra`:
`(M 0).closedInterior ∩ (M 1).closedInterior ⊆ {x | x 0 = 1}`, which has measure zero. -/
theorem aedisjoint_twoRegularTetrahedra :
    Pairwise (Function.onFun (AEDisjoint volume) fun t ↦ (twoRegularTetrahedra t).closedInterior)
      := by
  have h01 : AEDisjoint volume (twoRegularTetrahedra 0).closedInterior
      (twoRegularTetrahedra 1).closedInterior := by
    refine measure_mono_null (fun x hx ↦ ?_) volume_setOf_coord0_eq_one
    rcases hx with ⟨hx0, hx1⟩
    rw [twoRegularTetrahedra_zero] at hx0
    rw [twoRegularTetrahedra_one,
      Affine.Simplex.closedInterior_map EuclideanGeometry.regularTetrahedron
        reflectXOne.injective] at hx1
    rcases hx1 with ⟨y, hy, rfl⟩
    have hy0 : y 0 ≤ 1 := coord0_le_one_of_mem_regularTetrahedron hy
    have hrx0 : (reflectXOne.toAffineMap y) 0 ≤ 1 :=
      coord0_le_one_of_mem_regularTetrahedron hx0
    change (reflectXOne y) 0 ≤ 1 at hrx0
    rw [reflectXOne_apply_zero] at hrx0
    change (reflectXOne y) 0 = 1
    rw [reflectXOne_apply_zero]
    linarith
  intro t₁ t₂ hne
  fin_cases t₁ <;> fin_cases t₂
  · exact (hne rfl).elim
  · exact h01
  · exact h01.symm
  · exact (hne rfl).elim

/-- Concrete `n = 1` barycentric transfer and compression witness on the genuine `T = 2` (`Fin 2`,
non-`Subsingleton`) mesh `twoRegularTetrahedra`: the centroid rule `λ = (1/4, 1/4, 1/4, 1/4)`,
`w_ref = 1/6` transfers to both `M 0` and `M 1` with interior nodes, conditioning `1`, and
weight `barycentricTetWeights (M t) w_ref 0 = 8/3`, and compresses via
`compositeBarycentricTet_compression` to `1 ≤ ν_TC ≤ 2` (`min 4 2 = 2`). -/
theorem compositeBarycentricTet_twoRegularTetrahedra_witness :
    let M := twoRegularTetrahedra
    let Ω : Set (EuclideanSpace ℝ (Fin 3)) := ⋃ t : Fin 2, (M t).closedInterior
    let lam : Fin 1 → Fin 4 → ℝ := fun _ _ ↦ 1 / 4
    let w_ref : Fin 1 → ℝ := fun _ ↦ 1 / 6
    (∀ t : Fin 2, barycentricTetNodes (M t) lam 0 ∈ (M t).interior) ∧
    (∀ t : Fin 2, quadConditioning (barycentricTetWeights (M t) w_ref) = 1) ∧
    (∀ t : Fin 2, barycentricTetWeights (M t) w_ref 0 = 8 / 3) ∧
      ∃ (ν_TC : ℕ) (Q_TC : Fin ν_TC → Ω) (w_TC : Fin ν_TC → ℝ),
        1 ≤ ν_TC ∧ ν_TC ≤ 2 ∧ (∀ j, 0 < w_TC j) ∧ quadConditioning w_TC = 1 ∧
        ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) 1,
          ∫ x in Ω, p x = ∑ j : Fin ν_TC, w_TC j * p (Q_TC j).1 := by
  intro M Ω lam w_ref
  have hlam_pos : ∀ j k, 0 < lam j k := fun _ _ ↦ by norm_num
  have hlam_sum : ∀ j, ∑ k : Fin 4, lam j k = 1 := fun _ ↦ by rw [Fin.sum_univ_four]; norm_num
  have hw_ref : ∀ j, 0 < w_ref j := fun _ ↦ by norm_num
  have href_exact : ∀ p ∈ TauCeti.polynomialsDegLE (Fin 3) 1,
      ∫ x in paperRefTetrahedron.closedInterior, p x =
        ∑ j : Fin 1, w_ref j * p (barycentricTetNodes paperRefTetrahedron lam j) := by
    intro p hp
    have hst : ∫ x in paperRefTetrahedron.closedInterior, p x =
        ∑ q : Fin 1 × Fin 1 × Fin 1,
          ((6 * paperRefTetrahedron.volume) * Quadrature.tetraStroudWeight 1 q) *
            p (tetAffineMap paperRefTetrahedron (Quadrature.tetraStroudNode 1 q)) :=
      (tetrahedron_stroud_exact_deg paperRefTetrahedron 1).2.2.2.2.2 p hp
    have hnode : tetAffineMap paperRefTetrahedron (Quadrature.tetraStroudNode 1 (0, 0, 0)) =
        barycentricTetNodes paperRefTetrahedron lam 0 := by
      rw [← sum_smul_tetStroudBarycentric, tetStroudBarycentric_one_eq]
      exact Finset.sum_congr rfl fun k _ ↦ by fin_cases k <;> rfl
    have hwt : (6 * paperRefTetrahedron.volume) * Quadrature.tetraStroudWeight 1 (0, 0, 0) =
        w_ref 0 := by
      have hw1 : Quadrature.tetraStroudWeight 1 (0, 0, 0) = 1 / 6 := by
        have hsum := Quadrature.sum_tetraStroudWeight (m := 1) Nat.zero_lt_one
        simp only [Fintype.sum_prod_type, Fin.sum_univ_one] at hsum
        exact hsum
      rw [volume_paperRefTetrahedron, hw1]; dsimp [w_ref]; norm_num
    rw [hst]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one]
    rw [hnode, hwt]
  have htrans := fun t : Fin 2 ↦
    barycentricTet_exact_deg (M t) 1 lam w_ref hlam_pos hlam_sum hw_ref href_exact
  have hw_val : ∀ t : Fin 2, barycentricTetWeights (M t) w_ref 0 = 8 / 3 := fun t ↦ by
    rw [barycentricTetWeights_apply]
    have hvol : (M t).volume = 8 / 3 := by
      fin_cases t
      · change (twoRegularTetrahedra 0).volume = 8 / 3
        rw [twoRegularTetrahedra_zero, EuclideanGeometry.volume_regularTetrahedron]
      · change (twoRegularTetrahedra 1).volume = 8 / 3
        rw [twoRegularTetrahedra_one]
        exact (Affine.Simplex.volume_map EuclideanGeometry.regularTetrahedron
          reflectXOne.toAffineIsometry).trans EuclideanGeometry.volume_regularTetrahedron
    rw [hvol]
    dsimp [w_ref]
    norm_num
  have hsub : ∀ t, (M t).closedInterior ⊆ Ω :=
    fun t ↦ subset_iUnion (fun s ↦ (M s).closedInterior) t
  obtain ⟨_, ν_TC, Q_TC, w_TC, _, _, _, h1_TC, hcard_TC, _, _, _, hw_TC, hcond_TC, hex_TC⟩ :=
    compositeBarycentricTet_compression (by decide : 0 < 2) (isCompact_iUnion_closedInterior M)
      M aedisjoint_twoRegularTetrahedra
      (ae_eq_set.mpr ⟨by rw [sdiff_self, measure_empty], by rw [sdiff_self, measure_empty]⟩)
      hsub 0 1 (fun _ ↦ zero_ne_one) 1
      lam w_ref hlam_pos hlam_sum hw_ref href_exact
  exact ⟨fun t ↦ (htrans t).2.1 0, fun t ↦ (htrans t).2.2.2.1, hw_val,
    ν_TC, Q_TC, w_TC, h1_TC, by omega, hw_TC, hcond_TC, hex_TC⟩

end Witnesses

end

end Papers.arxiv_2211_16620

end
