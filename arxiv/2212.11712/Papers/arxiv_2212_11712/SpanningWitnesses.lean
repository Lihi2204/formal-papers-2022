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

public import Papers.arxiv_2212_11712.BarycentricCoordinates

/-!
# Concrete Euclidean and Pseudo-Euclidean Spanning Witnesses

This module provides explicit general-position and overcomplete point configurations in planar
Euclidean space `EuclideanSpace ℝ (Fin 2)` and neutral signature-$(2, 2)$ pseudo-Euclidean
four-space `Fin 4 → ℝ` for `arXiv:2212.11712` (`BaryProduct.tex`,
Sections 2–4):

- `Papers.arxiv_2212_11712.euclidTri`: affinely independent planar triangle spanning
  `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2212_11712.euclidQuad`: overcomplete 4-point planar square configuration
  exhibiting coordinate and displacement-vector multiplicity.
- `Papers.arxiv_2212_11712.pseudoSimplex`: affinely independent 5-point simplex in `Fin 4 → ℝ`
  with both strictly positive and strictly negative `PseudoEuclidean.e42Sign` squared distances.
- `Papers.arxiv_2212_11712.pseudoHex`: overcomplete 6-point configuration in `Fin 4 → ℝ`
  combining displacement-vector multiplicity with positive and negative pseudo-Euclidean squared
  distances.
-/

public section

namespace Papers.arxiv_2212_11712

open scoped BigOperators InnerProductSpace Matrix

section SpanningWitnesses

/-- Standard planar triangle `((0, 0), (1, 0), (0, 1))` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidTri : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1]]

/-- Definitional unfolding of `Papers.arxiv_2212_11712.euclidTri`. -/
theorem euclidTri_def :
    euclidTri = ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1]] := by
  rfl

/-- Vertex `0` of `euclidTri` is `!₂[0, 0]`. -/
@[simp, grind =]
theorem euclidTri_zero : euclidTri 0 = !₂[(0 : ℝ), 0] := by
  rfl

/-- Vertex `1` of `euclidTri` is `!₂[1, 0]`. -/
@[simp, grind =]
theorem euclidTri_one : euclidTri 1 = !₂[(1 : ℝ), 0] := by
  rfl

/-- Vertex `2` of `euclidTri` is `!₂[0, 1]`. -/
@[simp, grind =]
theorem euclidTri_two : euclidTri 2 = !₂[(0 : ℝ), 1] := by
  rfl

/-- The planar triangle `euclidTri` is affinely independent over `ℝ`. -/
theorem affineIndependent_euclidTri : AffineIndependent ℝ euclidTri := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hcomb
  rw [Finset.univ.weightedVSub_eq_linear_combination hw0] at hcomb
  have h0 : (∑ e : Fin 3, w e • euclidTri e) 0 = 0 := congrArg (fun v ↦ v 0) hcomb
  have h1 : (∑ e : Fin 3, w e • euclidTri e) 1 = 0 := congrArg (fun v ↦ v 1) hcomb
  rw [Fin.sum_univ_three] at hw0 h0 h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclidTri_zero, euclidTri_one,
    euclidTri_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, mul_one, zero_add,
    add_zero] at h0 h1
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The planar triangle `euclidTri` affinely spans `EuclideanSpace ℝ (Fin 2)`. -/
theorem affineSpan_euclidTri_eq_top :
    affineSpan ℝ (Set.range euclidTri) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hp : IsNormBaryCoords euclidTri p ![1 - p 0 - p 1, p 0, p 1] := by
    rw [isNormBaryCoords_iff]
    refine ⟨by rw [Fin.sum_univ_three]; simp; ring, ?_⟩
    ext k
    rw [Fin.sum_univ_three]
    fin_cases k <;> simp
  exact hp.mem_affineSpan

/-- Overcomplete 4-point square configuration `((0, 0), (1, 0), (0, 1), (1, 1))` in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclidQuad : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]]

/-- Definitional unfolding of `Papers.arxiv_2212_11712.euclidQuad`. -/
theorem euclidQuad_def :
    euclidQuad = ![!₂[(0 : ℝ), 0], !₂[1, 0], !₂[0, 1], !₂[1, 1]] := by
  rfl

/-- Vertex `0` of `euclidQuad` is `!₂[0, 0]`. -/
@[simp, grind =]
theorem euclidQuad_zero : euclidQuad 0 = !₂[(0 : ℝ), 0] := by
  rfl

/-- Vertex `1` of `euclidQuad` is `!₂[1, 0]`. -/
@[simp, grind =]
theorem euclidQuad_one : euclidQuad 1 = !₂[(1 : ℝ), 0] := by
  rfl

/-- Vertex `2` of `euclidQuad` is `!₂[0, 1]`. -/
@[simp, grind =]
theorem euclidQuad_two : euclidQuad 2 = !₂[(0 : ℝ), 1] := by
  rfl

/-- Vertex `3` of `euclidQuad` is `!₂[1, 1]`. -/
@[simp, grind =]
theorem euclidQuad_three : euclidQuad 3 = !₂[(1 : ℝ), 1] := by
  rfl

/-- The 4-point planar configuration `euclidQuad` affinely spans `EuclideanSpace ℝ (Fin 2)`. -/
theorem affineSpan_euclidQuad_eq_top :
    affineSpan ℝ (Set.range euclidQuad) = ⊤ := by
  rw [eq_top_iff, ← affineSpan_euclidTri_eq_top]
  refine affineSpan_mono ℝ ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

/-- The 4-point planar configuration `euclidQuad` is not affinely independent. -/
theorem not_affineIndependent_euclidQuad : ¬ AffineIndependent ℝ euclidQuad := by
  refine not_affineIndependent_of_finrank_add_one_lt ?_ euclidQuad
  rw [finrank_euclideanSpace_fin]
  norm_num

/-- Every point and vector in `EuclideanSpace ℝ (Fin 2)` admits multiple generalized normalized
barycentric coordinate tuples and multiple generalized displacement vectors with respect to
`euclidQuad`. -/
theorem exists_multiple_coords_and_disp_euclidQuad (p v : EuclideanSpace ℝ (Fin 2)) :
    (∃ a₁ a₂ : Fin 4 → ℝ,
        a₁ ≠ a₂ ∧ IsNormBaryCoords euclidQuad p a₁ ∧ IsNormBaryCoords euclidQuad p a₂) ∧
      ∃ vbar₁ vbar₂ : Fin 4 → ℝ,
        vbar₁ ≠ vbar₂ ∧ IsDispVector euclidQuad v vbar₁ ∧ IsDispVector euclidQuad v vbar₂ := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1 < Fintype.card (Fin 4) := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  exact ⟨exists_pair_isNormBaryCoords_of_finrank_add_one_lt hcard
      (affineSpan_euclidQuad_eq_top ▸ AffineSubspace.mem_top ℝ _ p),
    exists_pair_isDispVector_of_finrank_add_one_lt hcard affineSpan_euclidQuad_eq_top v⟩

/-- Standard 5-point affine simplex in `Fin 4 → ℝ` for neutral signature-$(2, 2)$ pseudo-Euclidean
four-space `E_2^4`. -/
def pseudoSimplex : Fin 5 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]

/-- Definitional unfolding of `Papers.arxiv_2212_11712.pseudoSimplex`. -/
theorem pseudoSimplex_def :
    pseudoSimplex =
      ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  rfl

/-- Vertex `0` of `pseudoSimplex`. -/
@[simp, grind =]
theorem pseudoSimplex_zero : pseudoSimplex 0 = ![0, 0, 0, 0] := by
  rfl

/-- Vertex `1` of `pseudoSimplex`. -/
@[simp, grind =]
theorem pseudoSimplex_one : pseudoSimplex 1 = ![1, 0, 0, 0] := by
  rfl

/-- Vertex `2` of `pseudoSimplex`. -/
@[simp, grind =]
theorem pseudoSimplex_two : pseudoSimplex 2 = ![0, 1, 0, 0] := by
  rfl

/-- Vertex `3` of `pseudoSimplex`. -/
@[simp, grind =]
theorem pseudoSimplex_three : pseudoSimplex 3 = ![0, 0, 1, 0] := by
  rfl

/-- Vertex `4` of `pseudoSimplex`. -/
@[simp, grind =]
theorem pseudoSimplex_four : pseudoSimplex 4 = ![0, 0, 0, 1] := by
  rfl

/-- The 5-point configuration `pseudoSimplex` in `Fin 4 → ℝ` is affinely independent over `ℝ`. -/
theorem affineIndependent_pseudoSimplex : AffineIndependent ℝ pseudoSimplex := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw0 hcomb
  rw [Finset.univ.weightedVSub_eq_linear_combination hw0] at hcomb
  have hc (k : Fin 4) : (∑ i : Fin 5, w i • pseudoSimplex i) k = 0 :=
    congrArg (fun f : Fin 4 → ℝ ↦ f k) hcomb
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  rw [Fin.sum_univ_five] at hw0 h0 h1 h2 h3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pseudoSimplex_zero, pseudoSimplex_one,
    pseudoSimplex_two, pseudoSimplex_three, pseudoSimplex_four] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The 5-point configuration `pseudoSimplex` affinely spans `Fin 4 → ℝ`. -/
theorem affineSpan_pseudoSimplex_eq_top :
    affineSpan ℝ (Set.range pseudoSimplex) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  have hp : IsNormBaryCoords pseudoSimplex p
      ![1 - p 0 - p 1 - p 2 - p 3, p 0, p 1, p 2, p 3] := by
    rw [isNormBaryCoords_iff]
    refine ⟨by rw [Fin.sum_univ_five]; simp; ring, ?_⟩
    ext k
    rw [Fin.sum_univ_five]
    fin_cases k <;> simp
  exact hp.mem_affineSpan

/-- Under the nondegenerate neutral bilinear form `signedBilinForm e42Sign`, the distance matrix of
`pseudoSimplex` takes both strictly positive and strictly negative values. -/
theorem sqDistMatrix_pseudoSimplex_pos_and_neg :
    (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign).Nondegenerate ∧
      0 < sqDistMatrix (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign)
        pseudoSimplex 1 0 ∧
      sqDistMatrix (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign)
        pseudoSimplex 3 0 < 0 := by
  refine ⟨PseudoEuclidean.nondegenerate_signedBilinForm PseudoEuclidean.isCausalSignVec_e42Sign,
    ?_, ?_⟩
  · rw [sqDistMatrix_signedBilinForm, Fin.sum_univ_four]
    norm_num
  · rw [sqDistMatrix_signedBilinForm, Fin.sum_univ_four]
    norm_num

/-- Overcomplete 6-point configuration in `Fin 4 → ℝ` extending `pseudoSimplex` by
`![1, 1, 1, 1]`. -/
def pseudoHex : Fin 6 → Fin 4 → ℝ :=
  ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]]

/-- Definitional unfolding of `Papers.arxiv_2212_11712.pseudoHex`. -/
theorem pseudoHex_def :
    pseudoHex = ![![0, 0, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
      ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]] := by
  rfl

/-- Vertex `0` of `pseudoHex`. -/
@[simp, grind =]
theorem pseudoHex_zero : pseudoHex 0 = ![0, 0, 0, 0] := by
  rfl

/-- Vertex `1` of `pseudoHex`. -/
@[simp, grind =]
theorem pseudoHex_one : pseudoHex 1 = ![1, 0, 0, 0] := by
  rfl

/-- Vertex `2` of `pseudoHex`. -/
@[simp, grind =]
theorem pseudoHex_two : pseudoHex 2 = ![0, 1, 0, 0] := by
  rfl

/-- Vertex `3` of `pseudoHex`. -/
@[simp, grind =]
theorem pseudoHex_three : pseudoHex 3 = ![0, 0, 1, 0] := by
  rfl

/-- Vertex `4` of `pseudoHex`. -/
@[simp, grind =]
theorem pseudoHex_four : pseudoHex 4 = ![0, 0, 0, 1] := by
  rfl

/-- Vertex `5` of `pseudoHex`. -/
@[simp, grind =]
theorem pseudoHex_five : pseudoHex 5 = ![1, 1, 1, 1] := by
  rfl

/-- The 6-point configuration `pseudoHex` affinely spans `Fin 4 → ℝ`. -/
theorem affineSpan_pseudoHex_eq_top :
    affineSpan ℝ (Set.range pseudoHex) = ⊤ := by
  rw [eq_top_iff, ← affineSpan_pseudoSimplex_eq_top]
  refine affineSpan_mono ℝ ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩

/-- The 6-point configuration `pseudoHex` in `Fin 4 → ℝ` is not affinely independent. -/
theorem not_affineIndependent_pseudoHex : ¬ AffineIndependent ℝ pseudoHex := by
  refine not_affineIndependent_of_finrank_add_one_lt ?_ pseudoHex
  rw [Module.finrank_fin_fun]
  norm_num

/-- The overcomplete configuration `pseudoHex` affinely spans `Fin 4 → ℝ`, admits multiple
displacement vectors for every `v : Fin 4 → ℝ`, and has both positive and strictly negative
`e42Sign` squared-distance matrix entries. -/
theorem sqDistMatrix_pseudoHex_pos_and_neg_with_multiplicity (v : Fin 4 → ℝ) :
    (∃ vbar₁ vbar₂ : Fin 6 → ℝ,
        vbar₁ ≠ vbar₂ ∧ IsDispVector pseudoHex v vbar₁ ∧ IsDispVector pseudoHex v vbar₂) ∧
      0 < sqDistMatrix (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign)
        pseudoHex 1 0 ∧
      sqDistMatrix (PseudoEuclidean.signedBilinForm PseudoEuclidean.e42Sign)
        pseudoHex 3 0 < 0 := by
  have hcard : Module.finrank ℝ (Fin 4 → ℝ) + 1 < Fintype.card (Fin 6) := by
    rw [Module.finrank_fin_fun]
    norm_num
  refine ⟨exists_pair_isDispVector_of_finrank_add_one_lt hcard affineSpan_pseudoHex_eq_top v,
    ?_, ?_⟩
  · rw [sqDistMatrix_signedBilinForm, Fin.sum_univ_four]
    norm_num
  · rw [sqDistMatrix_signedBilinForm, Fin.sum_univ_four]
    norm_num

end SpanningWitnesses

end Papers.arxiv_2212_11712
