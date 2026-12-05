module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Algebraic And\^o
   Dilation", arXiv:2210.11310, https://arxiv.org/abs/2210.11310 (DOI:
   10.2298/FIL2322401M). Original paper copyright (c) 2022 K. Mahesh Krishna, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.AndoDilation

/-!
# Hilbert-Space And\^o Dilation Theorem

This module connects the adjoint compression in `OperatorDilation.ando_unitary_dilation` to the
orthogonal projection onto the isometrically embedded subspace `LinearMap.range I.toLinearMap`,
formalizing the classical Hilbert-space And\^o dilation theorem together with a non-scalar
two-dimensional witness on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2210_11310.starProjection_range_linearIsometry_apply`: pointwise formula
  `(LinearMap.range I.toLinearMap).starProjection y = I ((I.toContinuousLinearMap†) y)` for a
  linear isometry `I : H →ₗᵢ[ℂ] K` between complex Hilbert spaces.
* `Papers.arxiv_2210_11310.starProjection_range_linearIsometry_eq`: operator identity
  `(LinearMap.range I.toLinearMap).starProjection =
  I.toContinuousLinearMap ∘L (I.toContinuousLinearMap)†`.
* `Papers.arxiv_2210_11310.hilbert_ando_dilation`: Hilbert-space And\^o unitary dilation theorem
  with both the adjoint compression and orthogonal-projection formulations.
* `Papers.arxiv_2210_11310.diagonalOperator`, `Papers.arxiv_2210_11310.diagonalOperator_def`,
  `Papers.arxiv_2210_11310.diagonalOperator_apply`,
  `Papers.arxiv_2210_11310.diagonalOperator_comp`,
  `Papers.arxiv_2210_11310.norm_diagonalOperator_le_one`: diagonal bounded operators on
  `EuclideanSpace ℂ (Fin n)`.
* `Papers.arxiv_2210_11310.hilbert_ando_dilation_witness_fin2`: concrete witness on
  `EuclideanSpace ℂ (Fin 2)` using non-scalar commuting diagonal contractions.

## Source correspondence

Corresponds to `ANDO.tex`:
* `\label{ANDOTHEOREM}`: `Papers.arxiv_2210_11310.hilbert_ando_dilation`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2210_11310

open ContinuousLinearMap OperatorDilation
open scoped InnerProductSpace InnerProduct

universe u

/-- For a linear isometry `I : H →ₗᵢ[ℂ] K` between complex Hilbert spaces whose range admits an
orthogonal projection, the orthogonal projection onto `LinearMap.range I.toLinearMap` satisfies
`(LinearMap.range I.toLinearMap).starProjection y = I ((I.toContinuousLinearMap†) y)` for every
`y : K`. -/
theorem starProjection_range_linearIsometry_apply {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (I : H →ₗᵢ[ℂ] K) [(LinearMap.range I.toLinearMap).HasOrthogonalProjection]
    (y : K) :
    (LinearMap.range I.toLinearMap).starProjection y = I ((I.toContinuousLinearMap†) y) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    ⟨(I.toContinuousLinearMap†) y, rfl⟩ ?_
  rintro _ ⟨x, rfl⟩
  rw [inner_sub_left, LinearIsometry.coe_toLinearMap, I.inner_map_map,
    ← LinearIsometry.coe_toContinuousLinearMap I, adjoint_inner_left, sub_self]

/-- For a linear isometry `I : H →ₗᵢ[ℂ] K` between complex Hilbert spaces whose range admits an
orthogonal projection, the orthogonal projection onto `LinearMap.range I.toLinearMap` equals
`I.toContinuousLinearMap ∘L (I.toContinuousLinearMap)†`. -/
theorem starProjection_range_linearIsometry_eq {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (I : H →ₗᵢ[ℂ] K) [(LinearMap.range I.toLinearMap).HasOrthogonalProjection] :
    (LinearMap.range I.toLinearMap).starProjection =
      I.toContinuousLinearMap ∘L (I.toContinuousLinearMap)† :=
  ContinuousLinearMap.ext (starProjection_range_linearIsometry_apply I)

/-- **Ando's commuting unitary dilation theorem.** For any pair of commuting contractions
`T, S : H →L[ℂ] H` on a complex Hilbert space `H : Type u` (`‖T‖ ≤ 1`, `‖S‖ ≤ 1`,
`T ∘L S = S ∘L T`), there exist a complex Hilbert space `K : Type u`, a linear isometry
`I : H →ₗᵢ[ℂ] K` whose range admits an orthogonal projection, and commuting unitaries
`U, V : K ≃ₗᵢ[ℂ] K` such that
`(I.toContinuousLinearMap)† ∘L (((U : K →L[ℂ] K) ^ n) ∘L ((V : K →L[ℂ] K) ^ m)) ∘L
I.toContinuousLinearMap = (T ^ n) ∘L (S ^ m)` and
`(LinearMap.range I.toLinearMap).starProjection
(((U : K →L[ℂ] K) ^ n) (((V : K →L[ℂ] K) ^ m) (I x))) = I (((T ^ n) ∘L (S ^ m)) x)` for all
`n, m : ℕ` and `x : H`. -/
theorem hilbert_ando_dilation {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T S : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) (hS : ‖S‖ ≤ 1)
    (hcomm : T ∘L S = S ∘L T) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (I : H →ₗᵢ[ℂ] K) (U V : K ≃ₗᵢ[ℂ] K)
      (_ : (LinearMap.range I.toLinearMap).HasOrthogonalProjection),
      (U : K →L[ℂ] K) ∘L (V : K →L[ℂ] K) = (V : K →L[ℂ] K) ∘L (U : K →L[ℂ] K) ∧
      (∀ n m : ℕ, (I.toContinuousLinearMap)† ∘L
        (((U : K →L[ℂ] K) ^ n) ∘L ((V : K →L[ℂ] K) ^ m)) ∘L I.toContinuousLinearMap =
          (T ^ n) ∘L (S ^ m)) ∧
      (∀ (n m : ℕ) (x : H),
        (LinearMap.range I.toLinearMap).starProjection
          (((U : K →L[ℂ] K) ^ n) (((V : K →L[ℂ] K) ^ m) (I x))) =
            I (((T ^ n) ∘L (S ^ m)) x)) := by
  obtain ⟨K, _, _, _, I, U, V, hUV, hdil⟩ := ando_unitary_dilation T S hT hS hcomm
  have hCompleteRange : CompleteSpace (LinearMap.range I.toLinearMap) :=
    I.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  have hProj : (LinearMap.range I.toLinearMap).HasOrthogonalProjection := inferInstance
  refine ⟨K, inferInstance, inferInstance, inferInstance, I, U, V, hProj, hUV, hdil,
    fun n m x ↦ ?_⟩
  rw [starProjection_range_linearIsometry_apply I]
  exact congrArg I (DFunLike.congr_fun (hdil n m) x)

/-- Diagonal bounded linear operator on `EuclideanSpace ℂ (Fin n)` multiplying each coordinate `i`
by `d i`. -/
@[expose] noncomputable def diagonalOperator {n : ℕ} (d : Fin n → ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i ↦ d i • EuclideanSpace.proj i

/-- Definitional expansion of `diagonalOperator`. -/
theorem diagonalOperator_def {n : ℕ} (d : Fin n → ℂ) :
    diagonalOperator d = (EuclideanSpace.equiv (Fin n) ℂ).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun i ↦ d i • EuclideanSpace.proj i :=
  rfl

/-- Coordinatewise action of `diagonalOperator d` on `EuclideanSpace ℂ (Fin n)`. -/
@[simp]
theorem diagonalOperator_apply {n : ℕ} (d : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    diagonalOperator d x i = d i * x i :=
  rfl

/-- Composition of two diagonal operators on `EuclideanSpace ℂ (Fin n)` multiplies their diagonals
pointwise. -/
theorem diagonalOperator_comp {n : ℕ} (d₁ d₂ : Fin n → ℂ) :
    diagonalOperator d₁ ∘L diagonalOperator d₂ = diagonalOperator (fun i ↦ d₁ i * d₂ i) := by
  ext x i
  simp [mul_assoc]

/-- A diagonal operator on `EuclideanSpace ℂ (Fin n)` with entrywise norm at most `1` is a
contraction. -/
theorem norm_diagonalOperator_le_one {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) :
    ‖diagonalOperator d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [diagonalOperator_apply, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hd i))

private lemma diagonalOperator_not_scalar_fin2 {d : Fin 2 → ℂ} (hd : d 0 ≠ d 1) :
    ¬ ∃ c : ℂ, diagonalOperator d = c • 1 := by
  rintro ⟨c, hc⟩
  let x : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1)
  have h0 : d 0 = c := by
    have hx0 := congrArg (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ A x 0)
      hc
    simpa [x] using hx0
  have h1 : d 1 = c := by
    have hx1 := congrArg (fun A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦ A x 1)
      hc
    simpa [x] using hx1
  exact hd (h0.trans h1.symm)

/-- Concrete non-vacuous witness of `hilbert_ando_dilation` on `EuclideanSpace ℂ (Fin 2)` for a
non-scalar pair of commuting diagonal contractions. -/
theorem hilbert_ando_dilation_witness_fin2 :
    let H := EuclideanSpace ℂ (Fin 2)
    let T : H →L[ℂ] H := diagonalOperator ![(1 / 2 : ℂ), -1 / 3]
    let S : H →L[ℂ] H := diagonalOperator ![(1 / 4 : ℂ), -2 / 5]
    (¬ ∃ c : ℂ, T = c • 1) ∧ (¬ ∃ c : ℂ, S = c • 1) ∧
    ∃ (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (I : H →ₗᵢ[ℂ] K) (U V : K ≃ₗᵢ[ℂ] K)
      (_ : (LinearMap.range I.toLinearMap).HasOrthogonalProjection),
      (U : K →L[ℂ] K) ∘L (V : K →L[ℂ] K) = (V : K →L[ℂ] K) ∘L (U : K →L[ℂ] K) ∧
      (∀ n m : ℕ, (I.toContinuousLinearMap)† ∘L
        (((U : K →L[ℂ] K) ^ n) ∘L ((V : K →L[ℂ] K) ^ m)) ∘L I.toContinuousLinearMap =
          (T ^ n) ∘L (S ^ m)) ∧
      (∀ (n m : ℕ) (x : H),
        (LinearMap.range I.toLinearMap).starProjection
          (((U : K →L[ℂ] K) ^ n) (((V : K →L[ℂ] K) ^ m) (I x))) =
            I (((T ^ n) ∘L (S ^ m)) x)) := by
  intro H T S
  refine ⟨diagonalOperator_not_scalar_fin2 (by norm_num),
    diagonalOperator_not_scalar_fin2 (by norm_num), ?_⟩
  have hT : ‖T‖ ≤ 1 := norm_diagonalOperator_le_one fun i ↦ by
    fin_cases i <;> simp <;> norm_num
  have hS : ‖S‖ ≤ 1 := norm_diagonalOperator_le_one fun i ↦ by
    fin_cases i <;> simp <;> norm_num
  have hcomm : T ∘L S = S ∘L T := by
    dsimp only [T, S]
    rw [diagonalOperator_comp, diagonalOperator_comp]
    congr 1
    ext i
    exact mul_comm _ _
  exact hilbert_ando_dilation T S hT hS hcomm

end Papers.arxiv_2210_11310
