module

/- Source paper attribution (adapted work):
   Adapted from: Vladimir Zolotov, "Scalar product and distance in barycentric
   coordinates", arXiv:2212.11712, https://arxiv.org/abs/2212.11712.
   Copyright (c) 2022 Vladimir Zolotov. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization; no
   endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_11712.ScalarProduct
public import Papers.arxiv_2212_11712.SpanningWitnesses
public import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Multidimensional Scaling and Overcomplete Barycentric Witness Evaluations

This module formalizes the multidimensional scaling double-centering identity (Section 6.2) and
concrete overcomplete witness evaluations of the barycentric scalar-product and squared-norm
formulas (Section 5) of Vladimir Zolotov, *"Scalar product and distance in barycentric
coordinates"* (`arXiv:2212.11712`):

1. **Multidimensional scaling and double-centered distance matrices (Section 6.2)**: defines the
   uniform barycenter `Papers.arxiv_2212_11712.baryCenter`, centered bilinear Gram matrix
   `Papers.arxiv_2212_11712.centeredGramMatrix`, and centering matrix
   `Papers.arxiv_2212_11712.centeringMatrix` ($I - \frac{1}{n} J$), proves that
   $e_i - \frac{1}{n} \mathbf{1}_n$ is a generalized displacement vector of $x_i - p$
   (`Papers.arxiv_2212_11712.isDispVector_sub_baryCenter`), and derives the double-centering
   identity `G = (I - n⁻¹ J) (-(1 / 2) D) (I - n⁻¹ J)`
   (`Papers.arxiv_2212_11712.centeredGramMatrix_eq_centeringMatrix_mul`) directly from
   `Papers.arxiv_2212_11712.theorem_bsp`, together with Euclidean specialization to
   `Matrix.gram` and `Finset.univ.centroid`
   (`Papers.arxiv_2212_11712.gram_sub_centroid_eq_centeringMatrix_mul`), positive
   semidefiniteness (`Papers.arxiv_2212_11712.posSemidef_centeringMatrix_mul_sqDistMatrix`),
   positive Euclidean evaluation
   (`Papers.arxiv_2212_11712.centeredGramMatrix_euclidTri_posSemidef_and_pos`), and indefinite
   pseudo-Euclidean behavior
   (`Papers.arxiv_2212_11712.centeredGramMatrix_pseudoSimplex_indefinite`).
2. **Overcomplete barycentric scalar-product and squared-norm evaluations (Section 5)**: validates
   `Papers.arxiv_2212_11712.theorem_bsp_inner` on the overcomplete planar square `euclidQuad`
   (`Papers.arxiv_2212_11712.bsp_euclidQuad_distinct_disp_agree`) and
   `Papers.arxiv_2212_11712.theorem_bsp_signedInner_self` on a timelike vector in neutral
   four-space `pseudoHex` (`Papers.arxiv_2212_11712.bsp_pseudoHex_negative_sqNorm`).

## Main declarations

- `Papers.arxiv_2212_11712.baryCenter`, `Papers.arxiv_2212_11712.baryCenter_def`,
  `Papers.arxiv_2212_11712.baryCenter_zero`, `Papers.arxiv_2212_11712.baryCenter_pi_apply`,
  `Papers.arxiv_2212_11712.baryCenter_eq_centroid`,
  `Papers.arxiv_2212_11712.isNormBaryCoords_baryCenter`
- `Papers.arxiv_2212_11712.centeredGramMatrix`,
  `Papers.arxiv_2212_11712.centeredGramMatrix_def`,
  `Papers.arxiv_2212_11712.centeredGramMatrix_apply`,
  `Papers.arxiv_2212_11712.isSymm_centeredGramMatrix`
- `Papers.arxiv_2212_11712.centeringMatrix`, `Papers.arxiv_2212_11712.centeringMatrix_def`,
  `Papers.arxiv_2212_11712.centeringMatrix_apply`,
  `Papers.arxiv_2212_11712.isSymm_centeringMatrix`,
  `Papers.arxiv_2212_11712.sum_centeringMatrix_col`,
  `Papers.arxiv_2212_11712.sum_centeringMatrix_row`,
  `Papers.arxiv_2212_11712.centeringMatrix_mul_self`
- `Papers.arxiv_2212_11712.isDispVector_sub_baryCenter`,
  `Papers.arxiv_2212_11712.centeredGramMatrix_eq_centeringMatrix_mul`,
  `Papers.arxiv_2212_11712.gram_sub_centroid_eq_centeredGramMatrix`,
  `Papers.arxiv_2212_11712.gram_sub_centroid_eq_centeringMatrix_mul`,
  `Papers.arxiv_2212_11712.posSemidef_centeringMatrix_mul_sqDistMatrix`,
  `Papers.arxiv_2212_11712.centeredGramMatrix_euclidTri_posSemidef_and_pos`,
  `Papers.arxiv_2212_11712.centeredGramMatrix_pseudoSimplex_indefinite`
- `Papers.arxiv_2212_11712.bsp_euclidQuad_distinct_disp_agree`,
  `Papers.arxiv_2212_11712.bsp_pseudoHex_negative_sqNorm`

## Source correspondence

- `BaryProduct.tex`, Section 6.2 (Relationship between Gram matrix and distance
  matrix, lines 391–406): `baryCenter`, `baryCenter_eq_centroid`, `centeredGramMatrix`,
  `centeringMatrix`, `isDispVector_sub_baryCenter`, `centeredGramMatrix_eq_centeringMatrix_mul`,
  `gram_sub_centroid_eq_centeringMatrix_mul`, `posSemidef_centeringMatrix_mul_sqDistMatrix`,
  `centeredGramMatrix_euclidTri_posSemidef_and_pos`,
  `centeredGramMatrix_pseudoSimplex_indefinite`.
- `BaryProduct.tex`, Section 5 (Theorem 1, Equation (BSP), lines 246–257, 322–361):
  `bsp_euclidQuad_distinct_disp_agree`, `bsp_pseudoHex_negative_sqNorm`.
-/

public section

namespace Papers.arxiv_2212_11712

open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Multidimensional Scaling: Centered Gram Matrix and Distance Matrix (Section 6.2) -/

section MultidimensionalScaling

variable {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]

/-- Uniform barycenter `(card ι)⁻¹ • ∑ i, x i` of a finite indexed family `x : ι → M`. -/
noncomputable def baryCenter (x : ι → M) : M :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i

/-- Definitional unfolding of `Papers.arxiv_2212_11712.baryCenter`. -/
theorem baryCenter_def (x : ι → M) :
    baryCenter x = (Fintype.card ι : ℝ)⁻¹ • ∑ i, x i := by
  rfl

@[simp, grind =]
theorem baryCenter_zero : baryCenter (0 : ι → M) = 0 := by
  rw [baryCenter_def]
  simp

@[simp, grind =]
theorem baryCenter_pi_apply {κ : Type*} (x : ι → κ → ℝ) (k : κ) :
    baryCenter x k = (Fintype.card ι : ℝ)⁻¹ * ∑ i, x i k := by
  rw [baryCenter_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- On a nonempty finite index type `ι`, `baryCenter x` coincides with Mathlib's affine centroid
`Finset.univ.centroid ℝ x`. -/
theorem baryCenter_eq_centroid [Nonempty ι] (x : ι → M) :
    baryCenter x = Finset.univ.centroid ℝ x := by
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  have hsum : ∑ i ∈ (Finset.univ : Finset ι), Finset.centroidWeights ℝ Finset.univ i = 1 :=
    Finset.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ hne
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _ hsum]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, baryCenter_def, Finset.smul_sum]

/-- On a nonempty finite index type `ι`, the uniform weight `fun _ ↦ (Fintype.card ι : ℝ)⁻¹` gives
generalized normalized barycentric coordinates of `baryCenter x`. -/
theorem isNormBaryCoords_baryCenter [Nonempty ι] (x : ι → M) :
    IsNormBaryCoords x (baryCenter x) (fun _ ↦ (Fintype.card ι : ℝ)⁻¹) := by
  rw [isNormBaryCoords_iff]
  refine ⟨?_, ?_⟩
  · simp
  · rw [baryCenter_def, Finset.smul_sum]

/-- Centered bilinear Gram matrix `G_{ij} = B(x_i - p, x_j - p)` of `x : ι → M` around
`p = baryCenter x`. -/
noncomputable def centeredGramMatrix (B : LinearMap.BilinForm ℝ M) (x : ι → M) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ B (x i - baryCenter x) (x j - baryCenter x)

/-- Definitional unfolding of `Papers.arxiv_2212_11712.centeredGramMatrix`. -/
theorem centeredGramMatrix_def (B : LinearMap.BilinForm ℝ M) (x : ι → M) :
    centeredGramMatrix B x = Matrix.of fun i j ↦ B (x i - baryCenter x) (x j - baryCenter x) := by
  rfl

@[simp, grind =]
theorem centeredGramMatrix_apply (B : LinearMap.BilinForm ℝ M) (x : ι → M) (i j : ι) :
    centeredGramMatrix B x i j = B (x i - baryCenter x) (x j - baryCenter x) := by
  rfl

/-- Symmetry of `centeredGramMatrix B x` when `B` is symmetric. -/
theorem isSymm_centeredGramMatrix {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (x : ι → M) :
    (centeredGramMatrix B x).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, centeredGramMatrix_apply]
  exact hB.eq (x j - baryCenter x) (x i - baryCenter x)

end MultidimensionalScaling

section CenteringMatrix

/-- Classical MDS centering matrix `I - n⁻¹ J` on a finite index type `ι`. -/
noncomputable def centeringMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℝ :=
  (1 : Matrix ι ι ℝ) - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2212_11712.centeringMatrix`. -/
theorem centeringMatrix_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    centeringMatrix ι =
      (1 : Matrix ι ι ℝ) - (Fintype.card ι : ℝ)⁻¹ • Matrix.of fun _ _ ↦ (1 : ℝ) := by
  rfl

@[simp, grind =]
theorem centeringMatrix_apply (ι : Type*) [Fintype ι] [DecidableEq ι] (i j : ι) :
    centeringMatrix ι i j =
      if i = j then 1 - (Fintype.card ι : ℝ)⁻¹ else -(Fintype.card ι : ℝ)⁻¹ := by
  rw [centeringMatrix_def, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, mul_one]
  split_ifs <;> ring

/-- The centering matrix `centeringMatrix ι` is symmetric. -/
theorem isSymm_centeringMatrix (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (centeringMatrix ι).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, centeringMatrix_apply, eq_comm]

/-- Every column sum of `centeringMatrix ι` vanishes when `ι` is nonempty. -/
theorem sum_centeringMatrix_col {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (j : ι) :
    ∑ i : ι, centeringMatrix ι i j = 0 := by
  have hrewrite : (∑ i : ι, centeringMatrix ι i j) =
      ∑ i : ι, ((if i = j then (1 : ℝ) else 0) - (Fintype.card ι : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [centeringMatrix_apply]
    split_ifs <;> ring
  rw [hrewrite, Finset.sum_sub_distrib]
  simp

/-- Every row sum of `centeringMatrix ι` vanishes when `ι` is nonempty. -/
theorem sum_centeringMatrix_row {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (i : ι) :
    ∑ j : ι, centeringMatrix ι i j = 0 := by
  have heq : (∑ j : ι, centeringMatrix ι i j) = ∑ j : ι, centeringMatrix ι j i := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact (isSymm_centeringMatrix ι).apply j i
  rw [heq, sum_centeringMatrix_col]

/-- Idempotence `H * H = H` of `centeringMatrix ι` when `ι` is nonempty. -/
theorem centeringMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    centeringMatrix ι * centeringMatrix ι = centeringMatrix ι := by
  ext i j
  rw [Matrix.mul_apply]
  have hterm (k : ι) :
      centeringMatrix ι i k * centeringMatrix ι k j =
        (if i = k then centeringMatrix ι k j else 0) -
          (Fintype.card ι : ℝ)⁻¹ * centeringMatrix ι k j := by
    rw [centeringMatrix_apply ι i k]
    split_ifs <;> ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_centeringMatrix_col j, mul_zero,
    sub_zero]
  simp

end CenteringMatrix

section DoubleCenteringIdentity

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [AddCommGroup M] [Module ℝ M]

/-- For a nonempty finite index type `ι`, the centered indicator vector `e_i - n⁻¹ 1_n` is a
generalized displacement vector for `x i - baryCenter x`. -/
theorem isDispVector_sub_baryCenter (x : ι → M) (i : ι) :
    IsDispVector x (x i - baryCenter x)
      (fun k ↦ if k = i then 1 - (Fintype.card ι : ℝ)⁻¹ else -(Fintype.card ι : ℝ)⁻¹) := by
  have hdisp := (isNormBaryCoords_single x i).sub_isDispVector (isNormBaryCoords_baryCenter x)
  convert hdisp using 1
  ext k
  simp only [Pi.sub_apply, Pi.single_apply]
  split_ifs <;> ring

/-- **Double-centering identity (Section 6.2)**: for any symmetric bilinear form `B` and nonempty
finite family `x : ι → M`, the centered Gram matrix equals
`centeringMatrix ι * (-((1 / 2 : ℝ)) • sqDistMatrix B x) * centeringMatrix ι`. -/
theorem centeredGramMatrix_eq_centeringMatrix_mul
    {B : LinearMap.BilinForm ℝ M} (hB : B.IsSymm) (x : ι → M) :
    centeredGramMatrix B x =
      centeringMatrix ι * (-((1 / 2 : ℝ)) • sqDistMatrix B x) * centeringMatrix ι := by
  let A : Matrix ι ι ℝ := -((1 / 2 : ℝ)) • sqDistMatrix B x
  ext i j
  rw [centeredGramMatrix_apply,
    theorem_bsp hB (isDispVector_sub_baryCenter x i) (isDispVector_sub_baryCenter x j)]
  change (fun k ↦ if k = i then 1 - (Fintype.card ι : ℝ)⁻¹ else -(Fintype.card ι : ℝ)⁻¹) ⬝ᵥ
      (A *ᵥ fun l ↦ if l = j then 1 - (Fintype.card ι : ℝ)⁻¹ else -(Fintype.card ι : ℝ)⁻¹) =
    (centeringMatrix ι * A * centeringMatrix ι) i j
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hki : (if k = i then 1 - (Fintype.card ι : ℝ)⁻¹ else -(Fintype.card ι : ℝ)⁻¹) =
      centeringMatrix ι i k := by
    simp only [centeringMatrix_apply, eq_comm]
  have hlj : (if l = j then 1 - (Fintype.card ι : ℝ)⁻¹ else -(Fintype.card ι : ℝ)⁻¹) =
      centeringMatrix ι l j := by
    rw [centeringMatrix_apply]
  rw [hki, hlj]
  ring

end DoubleCenteringIdentity

section EuclideanMDS

private lemma isSymm_innerₗ (E : Type*) [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] :
    LinearMap.BilinForm.IsSymm (innerₗ E) :=
  ⟨fun u v ↦ by simp [real_inner_comm]⟩

/-- On a real inner-product space `E`, `Matrix.gram ℝ` of the centroid-centered family
`fun i ↦ x i - Finset.univ.centroid ℝ x` coincides with `centeredGramMatrix (innerₗ E) x`. -/
theorem gram_sub_centroid_eq_centeredGramMatrix {ι E : Type*} [Fintype ι] [Nonempty ι]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) :
    Matrix.gram ℝ (fun i ↦ x i - Finset.univ.centroid ℝ x) = centeredGramMatrix (innerₗ E) x := by
  ext i j
  rw [Matrix.gram_apply, centeredGramMatrix_apply, innerₗ_apply_apply, baryCenter_eq_centroid]

/-- **Euclidean MDS double-centering formula**: for any nonempty finite family `x : ι → E` in a
real inner-product space `E`, the Gram matrix of `x i - Finset.univ.centroid ℝ x` equals
`centeringMatrix ι * (-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ E) x) * centeringMatrix ι`. -/
theorem gram_sub_centroid_eq_centeringMatrix_mul {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) :
    Matrix.gram ℝ (fun i ↦ x i - Finset.univ.centroid ℝ x) =
      centeringMatrix ι * (-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ E) x) * centeringMatrix ι := by
  rw [gram_sub_centroid_eq_centeredGramMatrix,
    centeredGramMatrix_eq_centeringMatrix_mul (isSymm_innerₗ E) x]

/-- For any nonempty finite configuration `x : ι → E` in a real inner-product space `E`, the
double-centered squared-distance matrix is positive semidefinite. -/
theorem posSemidef_centeringMatrix_mul_sqDistMatrix {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (x : ι → E) :
    (centeringMatrix ι * (-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ E) x) *
      centeringMatrix ι).PosSemidef := by
  rw [← gram_sub_centroid_eq_centeringMatrix_mul]
  exact Matrix.posSemidef_gram ℝ (fun i ↦ x i - Finset.univ.centroid ℝ x)

/-- Concrete Euclidean check on `euclidTri`: the centered Gram matrix equals the double-centered
squared-distance matrix, is positive semidefinite, and has `(0, 0)` entry `2 / 9`. -/
theorem centeredGramMatrix_euclidTri_posSemidef_and_pos :
    let B := innerₗ (EuclideanSpace ℝ (Fin 2))
    centeredGramMatrix B euclidTri =
        centeringMatrix (Fin 3) * (-((1 / 2 : ℝ)) • sqDistMatrix B euclidTri) *
          centeringMatrix (Fin 3) ∧
      (centeredGramMatrix B euclidTri).PosSemidef ∧
      centeredGramMatrix B euclidTri 0 0 = 2 / 9 := by
  intro B
  refine ⟨centeredGramMatrix_eq_centeringMatrix_mul (isSymm_innerₗ _) euclidTri, ?_, ?_⟩
  · rw [centeredGramMatrix_eq_centeringMatrix_mul (isSymm_innerₗ _) euclidTri]
    exact posSemidef_centeringMatrix_mul_sqDistMatrix euclidTri
  · rw [centeredGramMatrix_apply, baryCenter_def]
    simp only [B, innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_two,
      Fintype.card_fin, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      euclidTri_zero, euclidTri_one, euclidTri_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial]
    norm_num

/-- Concrete pseudo-Euclidean check on `pseudoSimplex` under neutral signature `e42Sign`: the
double-centering formula holds while `centeredGramMatrix` exhibits lightlike (`0`), spacelike
(`3 / 5`), and timelike (`-3 / 5`) diagonal entries and is therefore not positive semidefinite. -/
theorem centeredGramMatrix_pseudoSimplex_indefinite :
    let B := PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign
    centeredGramMatrix B pseudoSimplex =
        centeringMatrix (Fin 5) * (-((1 / 2 : ℝ)) • sqDistMatrix B pseudoSimplex) *
          centeringMatrix (Fin 5) ∧
      centeredGramMatrix B pseudoSimplex 0 0 = 0 ∧
      centeredGramMatrix B pseudoSimplex 1 1 = 3 / 5 ∧
      centeredGramMatrix B pseudoSimplex 3 3 = -(3 / 5 : ℝ) ∧
      ¬ (centeredGramMatrix B pseudoSimplex).PosSemidef := by
  intro B
  have hsymm := PseudoEuclidean.isSymm_signedBilinForm PseudoEuclidean.e42Sign
  have hdiag_eval (i : Fin 5) :
      centeredGramMatrix B pseudoSimplex i i =
        (pseudoSimplex i 0 - 1 / 5) ^ 2 + (pseudoSimplex i 1 - 1 / 5) ^ 2 -
          (pseudoSimplex i 2 - 1 / 5) ^ 2 - (pseudoSimplex i 3 - 1 / 5) ^ 2 := by
    rw [centeredGramMatrix_apply, PseudoEuclidean.signedBilinForm_apply]
    simp only [Fin.sum_univ_four, Fin.sum_univ_five, Pi.sub_apply, baryCenter_pi_apply,
      Fintype.card_fin, pseudoSimplex_zero, pseudoSimplex_one, pseudoSimplex_two,
      pseudoSimplex_three, pseudoSimplex_four]
    norm_num
    ring
  have h00 : centeredGramMatrix B pseudoSimplex 0 0 = 0 := by rw [hdiag_eval]; norm_num
  have h11 : centeredGramMatrix B pseudoSimplex 1 1 = 3 / 5 := by rw [hdiag_eval]; norm_num
  have h33 : centeredGramMatrix B pseudoSimplex 3 3 = -(3 / 5 : ℝ) := by rw [hdiag_eval]; norm_num
  refine ⟨centeredGramMatrix_eq_centeringMatrix_mul hsymm pseudoSimplex, h00, h11, h33, fun hpsd ↦
    ?_⟩
  have hdiag : 0 ≤ centeredGramMatrix B pseudoSimplex 3 3 := hpsd.diag_nonneg
  linarith

end EuclideanMDS

/-! ### 2. Overcomplete Barycentric Witness Evaluations (Section 5) -/

section WitnessEvaluations

/-- On the overcomplete planar square `euclidQuad`, two distinct generalized displacement vectors
`![-1, 0, 0, 1]` and `![-2, 1, 1, 0]` of `!₂[1, 1]` evaluate to the same Euclidean scalar product
`1` against `![-1, 1, 0, 0]` (`!₂[1, 0]`) via `sqDistMatrix`. -/
theorem bsp_euclidQuad_distinct_disp_agree :
    let u : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let ubar₁ : Fin 4 → ℝ := ![-1, 0, 0, 1]
    let ubar₂ : Fin 4 → ℝ := ![-2, 1, 1, 0]
    let vbar : Fin 4 → ℝ := ![-1, 1, 0, 0]
    ubar₁ ≠ ubar₂ ∧
      IsDispVector euclidQuad u ubar₁ ∧
      IsDispVector euclidQuad u ubar₂ ∧
      IsDispVector euclidQuad v vbar ∧
      ubar₁ ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ (EuclideanSpace ℝ (Fin 2)))
          euclidQuad) *ᵥ vbar) = 1 ∧
      ubar₂ ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix (innerₗ (EuclideanSpace ℝ (Fin 2)))
          euclidQuad) *ᵥ vbar) = 1 := by
  intro u v ubar₁ ubar₂ vbar
  have hne : ubar₁ ≠ ubar₂ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 4 → ℝ ↦ f 0) h
    norm_num [ubar₁, ubar₂] at h0
  have hu₁ : IsDispVector euclidQuad u ubar₁ := by
    rw [isDispVector_iff_sum_eq_zero_and_sum_smul]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [ubar₁], ?_⟩
    ext k
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp [u, ubar₁]
  have hu₂ : IsDispVector euclidQuad u ubar₂ := by
    rw [isDispVector_iff_sum_eq_zero_and_sum_smul]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [ubar₂], ?_⟩
    ext k
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp [u, ubar₂]
  have hv : IsDispVector euclidQuad v vbar := by
    rw [isDispVector_iff_sum_eq_zero_and_sum_smul]
    refine ⟨by rw [Fin.sum_univ_four]; norm_num [vbar], ?_⟩
    ext k
    rw [Fin.sum_univ_four]
    fin_cases k <;> simp [v, vbar]
  have hinner : ⟪u, v⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [u, v]
  exact ⟨hne, hu₁, hu₂, hv, (theorem_bsp_inner hu₁ hv).symm.trans hinner,
    (theorem_bsp_inner hu₂ hv).symm.trans hinner⟩

/-- On the overcomplete 6-point configuration `pseudoHex` in neutral four-space `Fin 4 → ℝ` with
signature `e42Sign = ![1, 1, -1, -1]`, two distinct generalized displacement vectors of the
timelike vector `![0, 0, 1, 1]` both evaluate via `sqDistMatrix` to the strictly negative squared
norm `-2`. -/
theorem bsp_pseudoHex_negative_sqNorm :
    let u : Fin 4 → ℝ := ![0, 0, 1, 1]
    let ubar₁ : Fin 6 → ℝ := ![-2, 0, 0, 1, 1, 0]
    let ubar₂ : Fin 6 → ℝ := ![1, -1, -1, 0, 0, 1]
    ubar₁ ≠ ubar₂ ∧
      IsDispVector pseudoHex u ubar₁ ∧
      IsDispVector pseudoHex u ubar₂ ∧
      ubar₁ ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix
          (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign) pseudoHex) *ᵥ ubar₁) = -2 ∧
      ubar₂ ⬝ᵥ ((-((1 / 2 : ℝ)) • sqDistMatrix
          (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign) pseudoHex) *ᵥ ubar₂) = -2 := by
  intro u ubar₁ ubar₂
  have hne : ubar₁ ≠ ubar₂ := fun h ↦ by
    have h0 := congrArg (fun f : Fin 6 → ℝ ↦ f 0) h
    norm_num [ubar₁, ubar₂] at h0
  have hu₁ : IsDispVector pseudoHex u ubar₁ := by
    rw [isDispVector_iff_sum_eq_zero_and_sum_smul]
    refine ⟨by rw [Fin.sum_univ_six]; norm_num [ubar₁], ?_⟩
    ext k
    rw [Fin.sum_univ_six]
    fin_cases k <;> norm_num [u, ubar₁]
  have hu₂ : IsDispVector pseudoHex u ubar₂ := by
    rw [isDispVector_iff_sum_eq_zero_and_sum_smul]
    refine ⟨by rw [Fin.sum_univ_six]; norm_num [ubar₂], ?_⟩
    ext k
    rw [Fin.sum_univ_six]
    fin_cases k <;> norm_num [u, ubar₂]
  have hsq : PseudoEuclidean.signedInner PseudoEuclidean.e42Sign u u = -2 := by
    rw [← PseudoEuclidean.e42Inner_def, PseudoEuclidean.e42Inner_apply]
    norm_num [u]
  exact ⟨hne, hu₁, hu₂,
    (theorem_bsp_signedInner_self PseudoEuclidean.e42Sign hu₁).symm.trans hsq,
    (theorem_bsp_signedInner_self PseudoEuclidean.e42Sign hu₂).symm.trans hsq⟩

end WitnessEvaluations

end Papers.arxiv_2212_11712

end
