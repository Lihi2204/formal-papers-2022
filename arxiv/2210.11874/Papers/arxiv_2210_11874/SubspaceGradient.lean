module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Natali, Geert Leus, "Blind
   Polynomial Regression", arXiv:2210.11874 (v1), https://arxiv.org/abs/2210.11874. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2210_11874.SubspaceFitting

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix A: Matrix-Calculus Gradient Computation for Subspace Cost

This module formalizes the Appendix A gradient computation for the reduced subspace cost
`subspaceCost P K x = (1 / 2 : ℝ) * ‖P * Matrix.vandermondeMat x K‖ ^ 2` from
`arXiv:2210.11874v1` (Alberto Natali and Geert Leus, "Blind Polynomial Regression"), verified under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2210.11874».vandermondeMat_mul_polyDerivMatrix_apply`: entrywise identity
  `(Matrix.vandermondeMat x K * Matrix.polyDerivMatrix ℝ K) i j = (j : ℝ) * x i ^ (j - 1)`
  connecting the directional derivative `Diag(dx) * (V(x) * D_K)` (`main.tex:106-109`) to
  `Matrix.polyDerivMatrix`.
- `Papers.«arxiv-2210.11874».subspaceCostGrad`: closed-form Euclidean gradient
  `diag (Pᵀ * P * vandermondeMat x K * (polyDerivMatrix ℝ K)ᵀ * (vandermondeMat x K)ᵀ)`
  (`main.tex:129`).
- `Papers.«arxiv-2210.11874».subspaceCostGrad_of_isOrthoProj`,
  `Papers.«arxiv-2210.11874».subspaceCostGrad_orthoCompProj`: projector simplification
  `Pᵀ * P = P`.
- `Papers.«arxiv-2210.11874».hasFDerivAt_subspaceCost`,
  `Papers.«arxiv-2210.11874».gradient_subspaceCost`: Fréchet derivative and Hilbert-space
  `gradient` of `y ↦ subspaceCost P K y` on `EuclideanSpace ℝ (Fin N)`.
- `Papers.«arxiv-2210.11874».subspaceCostGrad_eq_zero_of_subspaceCost_eq_zero`: first-order
  stationarity at any zero-cost vector.

## Source correspondence

- Appendix A ("Gradient Computation", `main.tex:100-130`):
  `vandermondeMat_mul_polyDerivMatrix_apply`, `subspaceCostGrad`, `subspaceCostGrad_def`,
  `subspaceCostGrad_of_isOrthoProj`, `subspaceCostGrad_orthoCompProj`, `hasFDerivAt_subspaceCost`,
  `gradient_subspaceCost`, `subspaceCostGrad_eq_zero_of_subspaceCost_eq_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2210_11874

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace Gradient

/-- Entrywise polynomial differentiation identity `(V(x) * D_K) i j = j * x_i^(j - 1)`,
matching the Vandermonde differential `dV(x) = Diag(dx) (V(x) D_K)`. -/
theorem vandermondeMat_mul_polyDerivMatrix_apply {N : ℕ} (x : Fin N → ℝ) (K : ℕ)
    (i : Fin N) (j : Fin K) :
    (Matrix.vandermondeMat x K * Matrix.polyDerivMatrix ℝ K) i j =
      ((j : ℕ) : ℝ) * x i ^ ((j : ℕ) - 1) := by
  have hrow := congrFun (Matrix.vandermondeVec_vecMul_polyDerivMatrix (x i) K) j
  simpa only [Matrix.mul_apply, Matrix.vandermondeMat_apply, Matrix.vecMul, dotProduct,
    TauCeti.vandermondeVec_apply] using hrow

/-- Closed-form Euclidean gradient of `subspaceCost P K` at `x`:
`diag (Pᵀ * P * vandermondeMat x K * (polyDerivMatrix ℝ K)ᵀ * (vandermondeMat x K)ᵀ)`. -/
noncomputable def subspaceCostGrad {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x : Fin N → ℝ) : Fin N → ℝ :=
  Matrix.diag
    (Pᵀ * P * Matrix.vandermondeMat x K * (Matrix.polyDerivMatrix ℝ K)ᵀ *
      (Matrix.vandermondeMat x K)ᵀ)

/-- Definitional expansion of `subspaceCostGrad`. -/
theorem subspaceCostGrad_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ) (x : Fin N → ℝ) :
    subspaceCostGrad P K x =
      Matrix.diag
        (Pᵀ * P * Matrix.vandermondeMat x K * (Matrix.polyDerivMatrix ℝ K)ᵀ *
          (Matrix.vandermondeMat x K)ᵀ) :=
  rfl

/-- Simplification of `subspaceCostGrad P K x` when `P` is a symmetric idempotent projector
(`Pᵀ = P` and `P * P = P`). -/
theorem subspaceCostGrad_of_isOrthoProj {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hPsymm : Pᵀ = P) (hPidem : P * P = P) (K : ℕ) (x : Fin N → ℝ) :
    subspaceCostGrad P K x =
      Matrix.diag
        (P * Matrix.vandermondeMat x K * (Matrix.polyDerivMatrix ℝ K)ᵀ *
          (Matrix.vandermondeMat x K)ᵀ) := by
  rw [subspaceCostGrad_def, hPsymm, hPidem]

/-- Simplification of `subspaceCostGrad` for `orthoCompProj U`. -/
theorem subspaceCostGrad_orthoCompProj {N K : ℕ} (U : Matrix (Fin N) (Fin K) ℝ)
    (x : Fin N → ℝ) :
    subspaceCostGrad (orthoCompProj U) K x =
      Matrix.diag
        (orthoCompProj U * Matrix.vandermondeMat x K * (Matrix.polyDerivMatrix ℝ K)ᵀ *
          (Matrix.vandermondeMat x K)ᵀ) :=
  subspaceCostGrad_of_isOrthoProj (transpose_orthoCompProj U) (orthoCompProj_mul_self U) K x

private lemma subspaceCost_eq_sum_sq {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x : Fin N → ℝ) :
    subspaceCost P K x =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin K, ((P * Matrix.vandermondeMat x K) i j) ^ 2 := by
  rw [subspaceCost_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [sq]

/-- Fréchet derivative of `y ↦ subspaceCost P K y` on `EuclideanSpace ℝ (Fin N)`. -/
theorem hasFDerivAt_subspaceCost {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ subspaceCost P K y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        ((EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K x))) x := by
  have hfn : (fun y : EuclideanSpace ℝ (Fin N) ↦ subspaceCost P K y) =
      fun y ↦ (1 / 2 : ℝ) *
        ∑ i : Fin N, ∑ j : Fin K, (∑ m : Fin N, P i m * (y m) ^ (j : ℕ)) ^ 2 := by
    ext y
    rw [subspaceCost_eq_sum_sq]
    simp_rw [Matrix.mul_apply, Matrix.vandermondeMat_apply]
  rw [hfn]
  have hpow : ∀ (m : Fin N) (j : Fin K),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (y m) ^ (j : ℕ))
        (((j : ℕ) • ((x m : ℝ) ^ ((j : ℕ) - 1))) • EuclideanSpace.proj (𝕜 := ℝ) m) x := by
    intro m j
    change HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin N) ↦ (EuclideanSpace.proj (𝕜 := ℝ) m y) ^ (j : ℕ))
      (((j : ℕ) • ((EuclideanSpace.proj (𝕜 := ℝ) m x) ^ ((j : ℕ) - 1))) •
        EuclideanSpace.proj (𝕜 := ℝ) m) x
    exact (EuclideanSpace.proj (𝕜 := ℝ) m).hasFDerivAt.pow (j : ℕ)
  have hentry : ∀ (i : Fin N) (j : Fin K),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ m : Fin N, P i m * (y m) ^ (j : ℕ))
        (∑ m : Fin N, P i m • (((j : ℕ) • ((x m : ℝ) ^ ((j : ℕ) - 1))) •
          EuclideanSpace.proj (𝕜 := ℝ) m)) x := by
    intro i j
    refine HasFDerivAt.fun_sum fun m _ ↦ (hpow m j).const_mul (P i m)
  have hsq : ∀ (i : Fin N) (j : Fin K),
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦
          (∑ m : Fin N, P i m * (y m) ^ (j : ℕ)) ^ 2)
        (((2 : ℕ) • ((∑ m : Fin N, P i m * (x m) ^ (j : ℕ)) ^ (2 - 1))) •
          (∑ m : Fin N, P i m • (((j : ℕ) • ((x m : ℝ) ^ ((j : ℕ) - 1))) •
            EuclideanSpace.proj (𝕜 := ℝ) m))) x :=
    fun i j ↦ (hentry i j).pow 2
  have htot :
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (1 / 2 : ℝ) *
          ∑ i : Fin N, ∑ j : Fin K, (∑ m : Fin N, P i m * (y m) ^ (j : ℕ)) ^ 2)
        ((1 / 2 : ℝ) • ∑ i : Fin N, ∑ j : Fin K,
          (((2 : ℕ) • ((∑ m : Fin N, P i m * (x m) ^ (j : ℕ)) ^ (2 - 1))) •
            (∑ m : Fin N, P i m • (((j : ℕ) • ((x m : ℝ) ^ ((j : ℕ) - 1))) •
              EuclideanSpace.proj (𝕜 := ℝ) m)))) x := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ hsq i j).const_mul
      (1 / 2 : ℝ)
  convert htot using 1
  ext h
  simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul, nsmul_eq_mul,
    EuclideanSpace.coe_proj, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  change ∑ m : Fin N, h m * subspaceCostGrad P K x m =
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin K,
      2 * (∑ m : Fin N, P i m * x m ^ (j : ℕ)) *
        ∑ m : Fin N, P i m * (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) * h m)
  have hgrad_m : ∀ m : Fin N,
      subspaceCostGrad P K x m =
        ∑ j : Fin K, (∑ i : Fin N, P i m * (∑ r : Fin N, P i r * x r ^ (j : ℕ))) *
          (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1)) := by
    intro m
    rw [subspaceCostGrad_def, Matrix.diag_apply, Matrix.mul_apply]
    have hinner_m : ∀ k : Fin K,
        (Pᵀ * P * Matrix.vandermondeMat x K * (Matrix.polyDerivMatrix ℝ K)ᵀ) m k =
          ∑ j : Fin K, (Pᵀ * P * Matrix.vandermondeMat x K) m j *
            (Matrix.polyDerivMatrix ℝ K)ᵀ j k :=
      fun k ↦ Matrix.mul_apply
    simp_rw [hinner_m, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum]
    · have hrow := congrFun (Matrix.vandermondeVec_vecMul_polyDerivMatrix (x m) K) j
      have hrow' : ∑ i : Fin K, Matrix.polyDerivMatrix ℝ K i j * x m ^ (i : ℕ) =
          ((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) := by
        simpa only [Matrix.vecMul, dotProduct, TauCeti.vandermondeVec_apply, mul_comm] using hrow
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermondeMat_apply, hrow']
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      ring
  simp_rw [hgrad_m]
  trans ∑ m : Fin N, ∑ j : Fin K, ∑ i : Fin N,
      (P i m * (∑ r : Fin N, P i r * x r ^ (j : ℕ))) *
        (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) * h m)
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_assoc, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · calc
      ∑ m : Fin N, ∑ j : Fin K, ∑ i : Fin N,
          (P i m * (∑ r : Fin N, P i r * x r ^ (j : ℕ))) *
            (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) * h m)
          = ∑ m : Fin N, ∑ i : Fin N, ∑ j : Fin K,
              (P i m * (∑ r : Fin N, P i r * x r ^ (j : ℕ))) *
                (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) * h m) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin N, ∑ m : Fin N, ∑ j : Fin K,
            (P i m * (∑ r : Fin N, P i r * x r ^ (j : ℕ))) *
              (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) * h m) :=
            Finset.sum_comm
      _ = ∑ i : Fin N, ∑ j : Fin K, ∑ m : Fin N,
            (P i m * (∑ r : Fin N, P i r * x r ^ (j : ℕ))) *
              (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) * h m) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin K,
            2 * (∑ m : Fin N, P i m * x m ^ (j : ℕ)) *
              ∑ m : Fin N, P i m * (((j : ℕ) : ℝ) * x m ^ ((j : ℕ) - 1) * h m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            rw [← mul_assoc, Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ ?_
            ring

/-- Explicit Hilbert-space gradient of `y ↦ subspaceCost P K y` on `EuclideanSpace ℝ (Fin N)`. -/
theorem gradient_subspaceCost {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ) (K : ℕ)
    (x : EuclideanSpace ℝ (Fin N)) :
    gradient (fun y : EuclideanSpace ℝ (Fin N) ↦ subspaceCost P K y) x =
      (EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K x) := by
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ subspaceCost P K y)
      ((EuclideanSpace.equiv (Fin N) ℝ).symm (subspaceCostGrad P K x)) x := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (hasFDerivAt_subspaceCost P K x).hasGradientAt
  exact (hasFDerivAt_subspaceCost P K x).differentiableAt.hasGradientAt.unique hgrad

/-- Every zero-cost point `x` (`subspaceCost P K x = 0`) is stationary
(`subspaceCostGrad P K x = 0`). -/
theorem subspaceCostGrad_eq_zero_of_subspaceCost_eq_zero {N K : ℕ}
    (P : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (h : subspaceCost P K x = 0) :
    subspaceCostGrad P K x = 0 := by
  rw [subspaceCost_def] at h
  have hsq : ‖P * Matrix.vandermondeMat x K‖ ^ 2 = 0 := by linarith
  have hPV : P * Matrix.vandermondeMat x K = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [subspaceCostGrad_def, Matrix.mul_assoc Pᵀ P, hPV, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.zero_mul, Matrix.diag_zero]

end Papers.arxiv_2210_11874
