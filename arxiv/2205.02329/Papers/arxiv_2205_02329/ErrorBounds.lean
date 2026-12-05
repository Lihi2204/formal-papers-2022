module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dyro, Edward Schmerling, Nikos
   Arechiga, Marco Pavone, "Second-Order Sensitivity Analysis for Bilevel Optimization",
   arXiv:2205.02329, https://arxiv.org/abs/2205.02329. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02329.MatrixNorms
public import Papers.arxiv_2205_02329.SecondOrderIFT

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Perturbation Error Bounds for First- and Second-Order Implicit Differentiation

This module formalizes Section 4.2 (Error Analysis) and Appendix A (Proofs of Theorems 3, 4,
and 5) of Dyro–Schmerling–Aréchiga–Pavone (`arXiv:2205.02329`), building on the norm, resolvent,
and coercivity helpers in `Papers.arxiv_2205_02329.MatrixNorms` and the exact IFT formulas
in `Papers.arxiv_2205_02329.SecondOrderIFT`:

1. **Theorem 3 (First-Order Error Bound)**:
   - `Papers.arxiv_2205_02329.firstOrder_error_bound`: bounds `‖-Ã⁻¹ B̃ - (-A⁻¹ B)‖_F` by
     `(β / α₁) δ + (γ R / (α₁ α₂)) δ` under coercivity and perturbation bounds.
   - `Papers.arxiv_2205_02329.firstOrder_ift_error_bound`: end-to-end specialization substituting
     `coordJacobian zStar p` via `firstOrder_ift_eq`.
2. **Theorem 4 (Second-Order Error Bound)**:
   - `Papers.arxiv_2205_02329.secondOrder_error_bound_abstract`: general Kronecker perturbation
     bound for `H = -(A⁻¹ ⊗ I) B` and `H̃ = -(Ã⁻¹ ⊗ I) B̃`.
   - `Papers.arxiv_2205_02329.frobNorm_stackedMixedDeriv_sub_eq`: Schwarz mixed-partial Frobenius
     norm symmetry `‖D_{pz} k(z, p) - D_{pz} k(z⋆, p)‖_F = ‖D_{zp} k(z, p) - D_{zp} k(z⋆, p)‖_F`
     for $C^2$ `k`.
   - `Papers.arxiv_2205_02329.secondOrderRHS`, `Papers.arxiv_2205_02329.secondOrderRHS_def`,
     `Papers.arxiv_2205_02329.secondOrder_rhs_diff_bound`, and
     `Papers.arxiv_2205_02329.secondOrder_rhs_diff_bound_of_contDiff`: sharp Frobenius
     perturbation bounds for the composite second-order RHS including `J̃ - J` cross terms.
   - `Papers.arxiv_2205_02329.secondOrder_error_bound_repaired`,
     `Papers.arxiv_2205_02329.secondOrder_error_bound_repaired_of_contDiff`, and
     `Papers.arxiv_2205_02329.secondOrder_ift_error_bound_repaired`: repaired Theorem 4 bounds,
     including the end-to-end specialization substituting `stackedHessianMap zStar p`.
3. **Theorem 5 (Regularized First-Order Error Bound)**:
   - `Papers.arxiv_2205_02329.regularized_firstOrder_error_bound_of_coercive`: exact Eq. (11)/(24)
     bound for `Ĵ = -(Ã + ε I)⁻¹ B̃` assuming `‖(Ã + ε I) v‖ ≥ α_hat ‖v‖`.
   - `Papers.arxiv_2205_02329.regularized_firstOrder_error_bound_symm` and
     `Papers.arxiv_2205_02329.regularized_firstOrder_ift_error_bound_symm`: symmetric PSD case
     with denominator `α₁ + ε`.
   - `Papers.arxiv_2205_02329.regularized_firstOrder_error_bound_general` and
     `Papers.arxiv_2205_02329.regularized_firstOrder_ift_error_bound_general`: general accretive
     case with denominator `√(α₁² + ε²)`.

## Source correspondence & notes

Corresponds to `sections/analysis.tex` (Section 4.2, Theorems 3,
4, and 5) and `sections/appendix.tex` (Appendix A, proofs of Theorems 3, 4, and 5). See
`Papers/arxiv_2205_02329/README.md` (`## Formalization Notes`) for the omitted Jacobian-perturbation
cross terms in Theorem 4 and the symmetry requirement on `Ã` in Theorem 5 (with counterexamples in
`Papers.arxiv_2205_02329.ErrorBoundCounterexamples`).
-/

public section

namespace Papers.arxiv_2205_02329

open AdjointSensitivity Filter Topology
open scoped Matrix Kronecker InnerProductSpace ContDiff

private lemma l2_opNorm_inv_sub_inv_le_of_coercive {m : Type*} [Fintype m] [DecidableEq m]
    (A A_tilde : Matrix m m ℝ) {α₁ α₂ c : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA_diff : l2OpNorm (A_tilde - A) ≤ c)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A_tilde.toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ m, α₂ * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    l2OpNorm (A_tilde⁻¹ - A⁻¹) ≤ α₁⁻¹ * c * α₂⁻¹ := by
  have hmid := l2_opNorm_inv_sub_inv_le A_tilde A
    (isUnit_det_of_coercive A_tilde hα₁ hA_tilde_coerc)
    (isUnit_det_of_coercive A hα₂ hA_coerc)
  have hstep1 : l2OpNorm A_tilde⁻¹ * l2OpNorm (A_tilde - A) ≤ α₁⁻¹ * c :=
    mul_le_mul (l2_opNorm_inv_le_of_coercive A_tilde hα₁ hA_tilde_coerc) hA_diff
      (l2OpNorm_nonneg _) (inv_nonneg.mpr hα₁.le)
  exact hmid.trans (mul_le_mul hstep1 (l2_opNorm_inv_le_of_coercive A hα₂ hA_coerc)
    (l2OpNorm_nonneg _) (mul_nonneg (inv_nonneg.mpr hα₁.le) ((l2OpNorm_nonneg _).trans hA_diff)))

/-! ### 1. Theorem 3: First-Order Error Bound (Section 4.2.1 & Appendix A) -/

section FirstOrderErrorBound

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Section 4.2.1 & Appendix A, Theorem 3 (First-Order Error Bound)**:
given exact Jacobian `J = -A⁻¹ B` and inexact Jacobian `J̃ = -Ã⁻¹ B̃`, if
`‖Ã - A‖_op ≤ γ δ`, `‖B̃ - B‖_F ≤ β δ`, `‖B‖_F ≤ R`, and `Ã, A` satisfy the coercivity bounds
`‖Ã v‖ ≥ α₁ ‖v‖` and `‖A v‖ ≥ α₂ ‖v‖` with `α₁, α₂ > 0`, then
`‖J̃ - J‖_F ≤ (β / α₁) δ + (γ R / (α₁ α₂)) δ`. -/
theorem firstOrder_error_bound
    (A A_tilde : Matrix m m ℝ) (B B_tilde : Matrix m n ℝ)
    {δ γ β R α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA_diff : l2OpNorm (A_tilde - A) ≤ γ * δ)
    (hB_diff : frobNorm (B_tilde - B) ≤ β * δ)
    (hB_bound : frobNorm B ≤ R)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A_tilde.toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ m, α₂ * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    frobNorm (-A_tilde⁻¹ * B_tilde - (-A⁻¹ * B)) ≤
      (β / α₁) * δ + (γ * R / (α₁ * α₂)) * δ := by
  have hsplit : -(-A_tilde⁻¹ * B_tilde - (-A⁻¹ * B)) =
      A_tilde⁻¹ * (B_tilde - B) + (A_tilde⁻¹ - A⁻¹) * B := by
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [← frobNorm_neg, hsplit]
  have h1 : frobNorm (A_tilde⁻¹ * (B_tilde - B)) ≤ α₁⁻¹ * (β * δ) :=
    (frobenius_norm_mul_le_l2_opNorm_mul_frobenius _ _).trans
      (mul_le_mul (l2_opNorm_inv_le_of_coercive A_tilde hα₁ hA_tilde_coerc) hB_diff
        (frobNorm_nonneg _) (inv_nonneg.mpr hα₁.le))
  have hdiff_inv :=
    l2_opNorm_inv_sub_inv_le_of_coercive A A_tilde hα₁ hα₂ hA_diff hA_tilde_coerc hA_coerc
  have h2 : frobNorm ((A_tilde⁻¹ - A⁻¹) * B) ≤ (α₁⁻¹ * (γ * δ) * α₂⁻¹) * R :=
    (frobenius_norm_mul_le_l2_opNorm_mul_frobenius _ _).trans
      (mul_le_mul hdiff_inv hB_bound (frobNorm_nonneg _) ((l2OpNorm_nonneg _).trans hdiff_inv))
  calc frobNorm (A_tilde⁻¹ * (B_tilde - B) + (A_tilde⁻¹ - A⁻¹) * B)
      ≤ frobNorm (A_tilde⁻¹ * (B_tilde - B)) + frobNorm ((A_tilde⁻¹ - A⁻¹) * B) :=
        frobNorm_add_le _ _
    _ ≤ α₁⁻¹ * (β * δ) + (α₁⁻¹ * (γ * δ) * α₂⁻¹) * R := add_le_add h1 h2
    _ = (β / α₁) * δ + (γ * R / (α₁ * α₂)) * δ := by field_simp

/-- **End-to-end Theorem 3 (First-Order IFT Error Bound)**:
substituting `coordJacobian zStar p = -(D_z k(zStar p, p))⁻¹ D_p k(zStar p, p)` from
`firstOrder_ift_eq` bounds the Frobenius distance between the approximate IFT Jacobian
`-(D_z k(z, p))⁻¹ D_p k(z, p)` and the true Jacobian `coordJacobian zStar p`. -/
theorem firstOrder_ift_error_bound
    {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hkStar : DifferentiableAt ℝ (Function.uncurry k) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0)
    {δ γ β R α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA_diff : l2OpNorm (partialJacX k z p - partialJacX k (zStar p) p) ≤ γ * δ)
    (hB_diff : frobNorm (partialJacU k z p - partialJacU k (zStar p) p) ≤ β * δ)
    (hB_bound : frobNorm (partialJacU k (zStar p) p) ≤ R)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ ZIdx,
      α₁ * ‖v‖ ≤ ‖(partialJacX k z p).toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ ZIdx,
      α₂ * ‖v‖ ≤ ‖(partialJacX k (zStar p) p).toEuclideanLin v‖) :
    frobNorm (-(partialJacX k z p)⁻¹ * partialJacU k z p - coordJacobian zStar p) ≤
      (β / α₁) * δ + (γ * R / (α₁ * α₂)) * δ := by
  have hdet : IsUnit (partialJacX k (zStar p) p).det :=
    isUnit_det_of_coercive (partialJacX k (zStar p) p) hα₂ hA_coerc
  rw [firstOrder_ift_eq hkStar hz hzero hdet]
  exact firstOrder_error_bound (partialJacX k (zStar p) p) (partialJacX k z p)
    (partialJacU k (zStar p) p) (partialJacU k z p)
    hα₁ hα₂ hA_diff hB_diff hB_bound hA_tilde_coerc hA_coerc

end FirstOrderErrorBound

/-! ### 2. Theorem 4: Second-Order Error Bound (Section 4.2.2 & Appendix A) -/

section SecondOrderRHSDef

variable {m n : Type*} [Fintype m] [DecidableEq m]

/-- The bracketed right-hand side `B` in the Second-Order IFT formula (Eq. (7)):
`B(H_p, D_{pz}, D_{zp}, H_z, J) = H_p + D_{pz} * J + (I ⊗ Jᵀ) * D_{zp} + (I ⊗ Jᵀ) * H_z * J`. -/
def secondOrderRHS (Hp : Matrix (m × n) n ℝ) (Dpz : Matrix (m × n) m ℝ)
    (Dzp : Matrix (m × m) n ℝ) (Hz : Matrix (m × m) m ℝ) (J : Matrix m n ℝ) :
    Matrix (m × n) n ℝ :=
  Hp + Dpz * J + ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Dzp +
    ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Hz * J

/-- Definitional expansion of `Papers.arxiv_2205_02329.secondOrderRHS`. -/
theorem secondOrderRHS_def (Hp : Matrix (m × n) n ℝ) (Dpz : Matrix (m × n) m ℝ)
    (Dzp : Matrix (m × m) n ℝ) (Hz : Matrix (m × m) m ℝ) (J : Matrix m n ℝ) :
    secondOrderRHS Hp Dpz Dzp Hz J =
      Hp + Dpz * J + ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Dzp +
        ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Hz * J := by rfl

end SecondOrderRHSDef

private lemma frobNorm_one_kronecker_mul_mul_le {m n p q r : Type*}
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq m] [DecidableEq p] [DecidableEq r]
    (M : Matrix n p ℝ) (X : Matrix (m × p) q ℝ) (Y : Matrix q r ℝ) :
    frobNorm ((((1 : Matrix m m ℝ) ⊗ₖ M) * X) * Y) ≤ l2OpNorm M * frobNorm X * l2OpNorm Y :=
  (frobenius_norm_mul_le_frobenius_mul_l2_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (frobenius_norm_one_kronecker_mul_le M X) (l2OpNorm_nonneg Y))

section SecondOrderErrorBound

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Abstract Kronecker second-order perturbation bound** (Appendix A, Eq. (22)–(23)):
for `H = -(A⁻¹ ⊗ I) B` and `H̃ = -(Ã⁻¹ ⊗ I) B̃`, if `‖Ã - A‖_op ≤ γ δ`, `‖B̃ - B‖_F ≤ β_B`,
`‖B‖_F ≤ R_H`, and `‖Ã v‖ ≥ α₁ ‖v‖`, `‖A v‖ ≥ α₂ ‖v‖` (`α₁, α₂ > 0`), then
`‖H̃ - H‖_F ≤ β_B / α₁ + (γ R_H / (α₁ α₂)) δ`. -/
theorem secondOrder_error_bound_abstract [DecidableEq n]
    (A A_tilde : Matrix m m ℝ) (B B_tilde : Matrix (m × n) n ℝ)
    {δ γ β_B R_H α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA_diff : l2OpNorm (A_tilde - A) ≤ γ * δ)
    (hB_diff : frobNorm (B_tilde - B) ≤ β_B)
    (hB_bound : frobNorm B ≤ R_H)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A_tilde.toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ m, α₂ * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    frobNorm (-(A_tilde⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * B_tilde -
        (-(A⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * B)) ≤
      β_B / α₁ + (γ * R_H / (α₁ * α₂)) * δ := by
  have hsplit : -(-(A_tilde⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * B_tilde -
      (-(A⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * B)) =
      (A_tilde⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * (B_tilde - B) +
        ((A_tilde⁻¹ - A⁻¹) ⊗ₖ (1 : Matrix n n ℝ)) * B := by
    rw [sub_kronecker_real]; simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [← frobNorm_neg, hsplit]
  have h1 : frobNorm ((A_tilde⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * (B_tilde - B)) ≤ α₁⁻¹ * β_B :=
    (frobenius_norm_kronecker_one_mul_le _ _).trans
      (mul_le_mul (l2_opNorm_inv_le_of_coercive A_tilde hα₁ hA_tilde_coerc) hB_diff
        (frobNorm_nonneg _) (inv_nonneg.mpr hα₁.le))
  have hdiff_inv :=
    l2_opNorm_inv_sub_inv_le_of_coercive A A_tilde hα₁ hα₂ hA_diff hA_tilde_coerc hA_coerc
  have h2 : frobNorm (((A_tilde⁻¹ - A⁻¹) ⊗ₖ (1 : Matrix n n ℝ)) * B) ≤
      (α₁⁻¹ * (γ * δ) * α₂⁻¹) * R_H :=
    (frobenius_norm_kronecker_one_mul_le _ _).trans
      (mul_le_mul hdiff_inv hB_bound (frobNorm_nonneg _) ((l2OpNorm_nonneg _).trans hdiff_inv))
  calc frobNorm ((A_tilde⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * (B_tilde - B) +
        ((A_tilde⁻¹ - A⁻¹) ⊗ₖ (1 : Matrix n n ℝ)) * B)
      ≤ frobNorm ((A_tilde⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * (B_tilde - B)) +
        frobNorm (((A_tilde⁻¹ - A⁻¹) ⊗ₖ (1 : Matrix n n ℝ)) * B) := frobNorm_add_le _ _
    _ ≤ α₁⁻¹ * β_B + (α₁⁻¹ * (γ * δ) * α₂⁻¹) * R_H := add_le_add h1 h2
    _ = β_B / α₁ + (γ * R_H / (α₁ * α₂)) * δ := by field_simp

/-- **Schwarz-Frobenius mixed-partial symmetry**: for a $C^2$ map
`k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)`, the entrywise equality of mixed second partials
`∂² k_i / ∂p_j ∂z_r = ∂² k_i / ∂z_r ∂p_j` implies that the row-stacked mixed partial matrices
`D_{pz} k` (`stackedMixedDerivSwap`) and `D_{zp} k` (`stackedMixedDeriv`) have identical
Frobenius difference norms between `(z, p)` and `(zStar, p)`. -/
theorem frobNorm_stackedMixedDeriv_sub_eq
    {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {z zStar : ZIdx → ℝ} {p : PIdx → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (z, p))
    (hkStar : ContDiffAt ℝ 2 (Function.uncurry k) (zStar, p)) :
    frobNorm (stackedMixedDerivSwap k z p - stackedMixedDerivSwap k zStar p) =
      frobNorm (stackedMixedDeriv k z p - stackedMixedDeriv k zStar p) := by
  have hentry : ∀ (i : ZIdx) (j : PIdx) (r : ZIdx),
      (stackedMixedDerivSwap k z p - stackedMixedDerivSwap k zStar p) (i, j) r =
        (stackedMixedDeriv k z p - stackedMixedDeriv k zStar p) (i, r) j := by
    intro i j r
    let pr : (ZIdx → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hki : ContDiffAt ℝ 2 (Function.uncurry fun z' p' ↦ k z' p' i) (z, p) :=
      pr.contDiff.contDiffAt.comp (z, p) hk
    have hkiStar : ContDiffAt ℝ 2 (Function.uncurry fun z' p' ↦ k z' p' i) (zStar, p) :=
      pr.contDiff.contDiffAt.comp (zStar, p) hkStar
    have htr1 := congrFun (congrFun (transpose_hessXU hki) j) r
    have htr2 := congrFun (congrFun (transpose_hessXU hkiStar) j) r
    simp only [Matrix.sub_apply, stackedMixedDerivSwap_apply, stackedMixedDeriv_apply,
      Matrix.transpose_apply] at htr1 htr2 ⊢
    rw [← htr1, ← htr2]
  have hsq :
      frobNorm (stackedMixedDerivSwap k z p - stackedMixedDerivSwap k zStar p) ^ 2 =
        frobNorm (stackedMixedDeriv k z p - stackedMixedDeriv k zStar p) ^ 2 := by
    rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hentry i j r]
  exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq

/-- **Sharp Frobenius perturbation bound for the composite second-order RHS**
`B̃ - B = secondOrderRHS H̃_p D̃_{pz} D̃_{zp} H̃_z J̃ - secondOrderRHS H_p D_{pz} D_{zp} H_z J`:
bounded by the sum of the derivative-perturbation terms (weighted by `M_J`) and the
Jacobian-perturbation terms (weighted by `M_D` and `M_H`). -/
theorem secondOrder_rhs_diff_bound
    (Hp Hp_tilde : Matrix (m × n) n ℝ)
    (Dpz Dpz_tilde : Matrix (m × n) m ℝ)
    (Dzp Dzp_tilde : Matrix (m × m) n ℝ)
    (Hz Hz_tilde : Matrix (m × m) m ℝ)
    (J J_tilde : Matrix m n ℝ)
    {δ ζ η ν κ_J M_J M_Dpz M_Dzp M_Hz : ℝ}
    (hHp : frobNorm (Hp_tilde - Hp) ≤ ζ * δ)
    (hDpz : frobNorm (Dpz_tilde - Dpz) ≤ η * δ)
    (hDzp : frobNorm (Dzp_tilde - Dzp) ≤ η * δ)
    (hHz : frobNorm (Hz_tilde - Hz) ≤ ν * δ)
    (hJ_diff : frobNorm (J_tilde - J) ≤ κ_J * δ)
    (hJ_bound : frobNorm J ≤ M_J)
    (hJ_tilde_bound : frobNorm J_tilde ≤ M_J)
    (hDpz_bound : frobNorm Dpz ≤ M_Dpz)
    (hDzp_bound : frobNorm Dzp ≤ M_Dzp)
    (hHz_bound : frobNorm Hz ≤ M_Hz) :
    frobNorm (secondOrderRHS Hp_tilde Dpz_tilde Dzp_tilde Hz_tilde J_tilde -
        secondOrderRHS Hp Dpz Dzp Hz J) ≤
      (ζ + 2 * η * M_J + ν * M_J ^ 2 +
        κ_J * (M_Dpz + M_Dzp + 2 * M_Hz * M_J)) * δ := by
  classical
  have hMJ_nonneg : 0 ≤ M_J := (frobNorm_nonneg J).trans hJ_bound
  have hJ_op : l2OpNorm J ≤ M_J := (l2OpNorm_le_frobNorm J).trans hJ_bound
  have hJt_op : l2OpNorm J_tilde ≤ M_J := (l2OpNorm_le_frobNorm J_tilde).trans hJ_tilde_bound
  have hJtr_op : l2OpNorm Jᵀ ≤ M_J := by rw [l2OpNorm_transpose]; exact hJ_op
  have hJttr_op : l2OpNorm J_tildeᵀ ≤ M_J := by rw [l2OpNorm_transpose]; exact hJt_op
  have hJdiff_op : l2OpNorm (J_tilde - J) ≤ κ_J * δ :=
    (l2OpNorm_le_frobNorm (J_tilde - J)).trans hJ_diff
  have hJtr_diff_op : l2OpNorm (J_tildeᵀ - Jᵀ) ≤ κ_J * δ := by
    rw [← Matrix.transpose_sub, l2OpNorm_transpose]; exact hJdiff_op
  have hT2 : frobNorm (Dpz_tilde * J_tilde - Dpz * J) ≤ η * δ * M_J + M_Dpz * (κ_J * δ) := by
    have hsplit : Dpz_tilde * J_tilde - Dpz * J =
        (Dpz_tilde - Dpz) * J_tilde + Dpz * (J_tilde - J) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
    rw [hsplit]
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (frobenius_norm_mul_le_frobenius_mul_l2_opNorm _ _).trans
        (mul_le_mul hDpz hJt_op (l2OpNorm_nonneg _) ((frobNorm_nonneg _).trans hDpz))
    · exact (frobenius_norm_mul_le_frobenius_mul_l2_opNorm _ _).trans
        (mul_le_mul hDpz_bound hJdiff_op (l2OpNorm_nonneg _)
          ((frobNorm_nonneg _).trans hDpz_bound))
  have hT3 : frobNorm (((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * Dzp_tilde -
      ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Dzp) ≤ M_J * (η * δ) + κ_J * δ * M_Dzp := by
    have hsplit : ((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * Dzp_tilde -
        ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Dzp =
        ((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * (Dzp_tilde - Dzp) +
        ((1 : Matrix m m ℝ) ⊗ₖ (J_tildeᵀ - Jᵀ)) * Dzp := by
      rw [kronecker_sub_real]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    refine (frobNorm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (frobenius_norm_one_kronecker_mul_le _ _).trans
        (mul_le_mul hJttr_op hDzp (frobNorm_nonneg _) hMJ_nonneg)
    · exact (frobenius_norm_one_kronecker_mul_le _ _).trans
        (mul_le_mul hJtr_diff_op hDzp_bound (frobNorm_nonneg _)
          ((l2OpNorm_nonneg _).trans hJtr_diff_op))
  have hT4 : frobNorm (((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * Hz_tilde * J_tilde -
      ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Hz * J) ≤
      M_J * (ν * δ) * M_J + (κ_J * δ) * M_Hz * M_J + M_J * M_Hz * (κ_J * δ) := by
    have hsplit : ((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * Hz_tilde * J_tilde -
        ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Hz * J =
        (((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * (Hz_tilde - Hz)) * J_tilde +
        (((1 : Matrix m m ℝ) ⊗ₖ (J_tildeᵀ - Jᵀ)) * Hz) * J_tilde +
        (((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Hz) * (J_tilde - J) := by
      rw [kronecker_sub_real]; simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    have h4a := (frobNorm_one_kronecker_mul_mul_le J_tildeᵀ (Hz_tilde - Hz) J_tilde).trans
      (mul_le_mul (mul_le_mul hJttr_op hHz (frobNorm_nonneg _) hMJ_nonneg) hJt_op
        (l2OpNorm_nonneg _) (mul_nonneg hMJ_nonneg ((frobNorm_nonneg _).trans hHz)))
    have h4b := (frobNorm_one_kronecker_mul_mul_le (J_tildeᵀ - Jᵀ) Hz J_tilde).trans
      (mul_le_mul (mul_le_mul hJtr_diff_op hHz_bound (frobNorm_nonneg _)
        ((l2OpNorm_nonneg _).trans hJtr_diff_op)) hJt_op (l2OpNorm_nonneg _)
        (mul_nonneg ((l2OpNorm_nonneg _).trans hJtr_diff_op) ((frobNorm_nonneg _).trans hHz_bound)))
    have h4c := (frobNorm_one_kronecker_mul_mul_le Jᵀ Hz (J_tilde - J)).trans
      (mul_le_mul (mul_le_mul hJtr_op hHz_bound (frobNorm_nonneg _) hMJ_nonneg) hJdiff_op
        (l2OpNorm_nonneg _) (mul_nonneg hMJ_nonneg ((frobNorm_nonneg _).trans hHz_bound)))
    exact (frobNorm_add_le _ _).trans
      (add_le_add ((frobNorm_add_le _ _).trans (add_le_add h4a h4b)) h4c)
  have hall : secondOrderRHS Hp_tilde Dpz_tilde Dzp_tilde Hz_tilde J_tilde -
      secondOrderRHS Hp Dpz Dzp Hz J =
      (Hp_tilde - Hp) + (Dpz_tilde * J_tilde - Dpz * J) +
      (((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * Dzp_tilde - ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Dzp) +
      (((1 : Matrix m m ℝ) ⊗ₖ J_tildeᵀ) * Hz_tilde * J_tilde -
        ((1 : Matrix m m ℝ) ⊗ₖ Jᵀ) * Hz * J) := by
    simp only [secondOrderRHS]; abel
  rw [hall]
  have hsum := (frobNorm_add_le _ _).trans (add_le_add ((frobNorm_add_le _ _).trans
    (add_le_add ((frobNorm_add_le _ _).trans (add_le_add hHp hT2)) hT3)) hT4)
  linarith

/-- **$C^2$ specialization of `secondOrder_rhs_diff_bound`**: for a $C^2$ constraint map
`k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)`, the `D_{pz} k` difference bound follows
automatically from `hDzp` via `frobNorm_stackedMixedDeriv_sub_eq`. -/
theorem secondOrder_rhs_diff_bound_of_contDiff
    {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {z zStar : ZIdx → ℝ} {p : PIdx → ℝ}
    (J J_tilde : Matrix ZIdx PIdx ℝ)
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (z, p))
    (hkStar : ContDiffAt ℝ 2 (Function.uncurry k) (zStar, p))
    {δ ζ η ν κ_J M_J M_Dpz M_Dzp M_Hz : ℝ}
    (hHp : frobNorm (stackedHessianSnd k z p - stackedHessianSnd k zStar p) ≤ ζ * δ)
    (hDzp : frobNorm (stackedMixedDeriv k z p - stackedMixedDeriv k zStar p) ≤ η * δ)
    (hHz : frobNorm (stackedHessianFst k z p - stackedHessianFst k zStar p) ≤ ν * δ)
    (hJ_diff : frobNorm (J_tilde - J) ≤ κ_J * δ)
    (hJ_bound : frobNorm J ≤ M_J)
    (hJ_tilde_bound : frobNorm J_tilde ≤ M_J)
    (hDpz_bound : frobNorm (stackedMixedDerivSwap k zStar p) ≤ M_Dpz)
    (hDzp_bound : frobNorm (stackedMixedDeriv k zStar p) ≤ M_Dzp)
    (hHz_bound : frobNorm (stackedHessianFst k zStar p) ≤ M_Hz) :
    frobNorm (secondOrderRHS (stackedHessianSnd k z p) (stackedMixedDerivSwap k z p)
          (stackedMixedDeriv k z p) (stackedHessianFst k z p) J_tilde -
        secondOrderRHS (stackedHessianSnd k zStar p) (stackedMixedDerivSwap k zStar p)
          (stackedMixedDeriv k zStar p) (stackedHessianFst k zStar p) J) ≤
      (ζ + 2 * η * M_J + ν * M_J ^ 2 +
        κ_J * (M_Dpz + M_Dzp + 2 * M_Hz * M_J)) * δ :=
  secondOrder_rhs_diff_bound _ _ _ _ _ _ _ _ J J_tilde
    hHp ((frobNorm_stackedMixedDeriv_sub_eq hk hkStar).le.trans hDzp) hDzp hHz
    hJ_diff hJ_bound hJ_tilde_bound hDpz_bound hDzp_bound hHz_bound

/-- **Repaired Theorem 4 (Second-Order Error Bound)**: combining `secondOrder_error_bound_abstract`
with `secondOrder_rhs_diff_bound` yields the complete, sharp second-order IFT perturbation bound
$$\lVert \widetilde{H} - H \rVert_F \le
  \frac{\zeta + 2 \eta M_J + \nu M_J^2 + \kappa_J (M_{D_{pz}} + M_{D_{zp}} + 2 M_{H_z} M_J)}
       {\alpha_1} \delta
  + \frac{\gamma R_H}{\alpha_1 \alpha_2} \delta.$$
In the special case where `J̃ = J` (so `κ_J = 0`) and `‖J‖_F ≤ M_J`, this reduces to
`(ζ + 2 η M_J + ν M_J²) δ / α₁ + (γ R_H / (α₁ α₂)) δ`. -/
theorem secondOrder_error_bound_repaired [DecidableEq n]
    (A A_tilde : Matrix m m ℝ)
    (Hp Hp_tilde : Matrix (m × n) n ℝ)
    (Dpz Dpz_tilde : Matrix (m × n) m ℝ)
    (Dzp Dzp_tilde : Matrix (m × m) n ℝ)
    (Hz Hz_tilde : Matrix (m × m) m ℝ)
    (J J_tilde : Matrix m n ℝ)
    {δ γ ζ η ν κ_J M_J M_Dpz M_Dzp M_Hz R_H α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA_diff : l2OpNorm (A_tilde - A) ≤ γ * δ)
    (hHp : frobNorm (Hp_tilde - Hp) ≤ ζ * δ)
    (hDpz : frobNorm (Dpz_tilde - Dpz) ≤ η * δ)
    (hDzp : frobNorm (Dzp_tilde - Dzp) ≤ η * δ)
    (hHz : frobNorm (Hz_tilde - Hz) ≤ ν * δ)
    (hJ_diff : frobNorm (J_tilde - J) ≤ κ_J * δ)
    (hJ_bound : frobNorm J ≤ M_J)
    (hJ_tilde_bound : frobNorm J_tilde ≤ M_J)
    (hDpz_bound : frobNorm Dpz ≤ M_Dpz)
    (hDzp_bound : frobNorm Dzp ≤ M_Dzp)
    (hHz_bound : frobNorm Hz ≤ M_Hz)
    (hB_bound : frobNorm (secondOrderRHS Hp Dpz Dzp Hz J) ≤ R_H)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A_tilde.toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ m, α₂ * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    frobNorm (-(A_tilde⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) *
          secondOrderRHS Hp_tilde Dpz_tilde Dzp_tilde Hz_tilde J_tilde -
        (-(A⁻¹ ⊗ₖ (1 : Matrix n n ℝ)) * secondOrderRHS Hp Dpz Dzp Hz J)) ≤
      ((ζ + 2 * η * M_J + ν * M_J ^ 2 +
          κ_J * (M_Dpz + M_Dzp + 2 * M_Hz * M_J)) / α₁) * δ +
        (γ * R_H / (α₁ * α₂)) * δ := by
  have hRHS := secondOrder_rhs_diff_bound Hp Hp_tilde Dpz Dpz_tilde Dzp Dzp_tilde Hz Hz_tilde
    J J_tilde hHp hDpz hDzp hHz hJ_diff hJ_bound hJ_tilde_bound hDpz_bound hDzp_bound hHz_bound
  simpa only [mul_div_right_comm] using secondOrder_error_bound_abstract A A_tilde
    (secondOrderRHS Hp Dpz Dzp Hz J) (secondOrderRHS Hp_tilde Dpz_tilde Dzp_tilde Hz_tilde J_tilde)
    hα₁ hα₂ hA_diff hRHS hB_bound hA_tilde_coerc hA_coerc

/-- **$C^2$ specialization of `secondOrder_error_bound_repaired`**: derives the `D_{pz} k`
perturbation bound automatically from `hDzp` via `frobNorm_stackedMixedDeriv_sub_eq`. -/
theorem secondOrder_error_bound_repaired_of_contDiff
    {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {z zStar : ZIdx → ℝ} {p : PIdx → ℝ}
    (J J_tilde : Matrix ZIdx PIdx ℝ)
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (z, p))
    (hkStar : ContDiffAt ℝ 2 (Function.uncurry k) (zStar, p))
    {δ γ ζ η ν κ_J M_J M_Dpz M_Dzp M_Hz R_H α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA_diff : l2OpNorm (partialJacX k z p - partialJacX k zStar p) ≤ γ * δ)
    (hHp : frobNorm (stackedHessianSnd k z p - stackedHessianSnd k zStar p) ≤ ζ * δ)
    (hDzp : frobNorm (stackedMixedDeriv k z p - stackedMixedDeriv k zStar p) ≤ η * δ)
    (hHz : frobNorm (stackedHessianFst k z p - stackedHessianFst k zStar p) ≤ ν * δ)
    (hJ_diff : frobNorm (J_tilde - J) ≤ κ_J * δ)
    (hJ_bound : frobNorm J ≤ M_J)
    (hJ_tilde_bound : frobNorm J_tilde ≤ M_J)
    (hDpz_bound : frobNorm (stackedMixedDerivSwap k zStar p) ≤ M_Dpz)
    (hDzp_bound : frobNorm (stackedMixedDeriv k zStar p) ≤ M_Dzp)
    (hHz_bound : frobNorm (stackedHessianFst k zStar p) ≤ M_Hz)
    (hB_bound : frobNorm (secondOrderRHS (stackedHessianSnd k zStar p)
        (stackedMixedDerivSwap k zStar p) (stackedMixedDeriv k zStar p)
        (stackedHessianFst k zStar p) J) ≤ R_H)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ ZIdx, α₁ * ‖v‖ ≤
      ‖(partialJacX k z p).toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ ZIdx, α₂ * ‖v‖ ≤
      ‖(partialJacX k zStar p).toEuclideanLin v‖) :
    frobNorm (-((partialJacX k z p)⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
          secondOrderRHS (stackedHessianSnd k z p) (stackedMixedDerivSwap k z p)
            (stackedMixedDeriv k z p) (stackedHessianFst k z p) J_tilde -
        (-((partialJacX k zStar p)⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
          secondOrderRHS (stackedHessianSnd k zStar p) (stackedMixedDerivSwap k zStar p)
            (stackedMixedDeriv k zStar p) (stackedHessianFst k zStar p) J)) ≤
      ((ζ + 2 * η * M_J + ν * M_J ^ 2 +
          κ_J * (M_Dpz + M_Dzp + 2 * M_Hz * M_J)) / α₁) * δ +
        (γ * R_H / (α₁ * α₂)) * δ :=
  secondOrder_error_bound_repaired (partialJacX k zStar p) (partialJacX k z p)
    _ _ _ _ _ _ _ _ J J_tilde hα₁ hα₂ hA_diff hHp
    ((frobNorm_stackedMixedDeriv_sub_eq hk hkStar).le.trans hDzp) hDzp hHz
    hJ_diff hJ_bound hJ_tilde_bound hDpz_bound hDzp_bound hHz_bound hB_bound
    hA_tilde_coerc hA_coerc

/-- **End-to-end Repaired Theorem 4 (Second-Order IFT Error Bound)**:
substituting `stackedHessianMap zStar p` via `secondOrder_ift_eq` bounds the Frobenius error
between the inexact second-order IFT Hessian evaluated at `(z, p)` with first-order IFT
Jacobian `-(D_z k(z, p))⁻¹ D_p k(z, p)` and the exact stacked Hessian `stackedHessianMap zStar p`.
-/
theorem secondOrder_ift_error_bound_repaired
    {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hk : ContDiffAt ℝ 2 (Function.uncurry k) (z, p))
    (hkStar : ContDiffAt ℝ 2 (Function.uncurry k) (zStar p, p))
    (hz : ContDiffAt ℝ 2 zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0)
    {δ γ ζ η ν κ_J M_J M_Dpz M_Dzp M_Hz R_H α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hA_diff : l2OpNorm (partialJacX k z p - partialJacX k (zStar p) p) ≤ γ * δ)
    (hHp : frobNorm (stackedHessianSnd k z p - stackedHessianSnd k (zStar p) p) ≤ ζ * δ)
    (hDzp : frobNorm (stackedMixedDeriv k z p - stackedMixedDeriv k (zStar p) p) ≤ η * δ)
    (hHz : frobNorm (stackedHessianFst k z p - stackedHessianFst k (zStar p) p) ≤ ν * δ)
    (hJ_diff :
      frobNorm (-(partialJacX k z p)⁻¹ * partialJacU k z p - coordJacobian zStar p) ≤ κ_J * δ)
    (hJ_bound : frobNorm (coordJacobian zStar p) ≤ M_J)
    (hJ_tilde_bound : frobNorm (-(partialJacX k z p)⁻¹ * partialJacU k z p) ≤ M_J)
    (hDpz_bound : frobNorm (stackedMixedDerivSwap k (zStar p) p) ≤ M_Dpz)
    (hDzp_bound : frobNorm (stackedMixedDeriv k (zStar p) p) ≤ M_Dzp)
    (hHz_bound : frobNorm (stackedHessianFst k (zStar p) p) ≤ M_Hz)
    (hB_bound : frobNorm (secondOrderRHS (stackedHessianSnd k (zStar p) p)
        (stackedMixedDerivSwap k (zStar p) p) (stackedMixedDeriv k (zStar p) p)
        (stackedHessianFst k (zStar p) p) (coordJacobian zStar p)) ≤ R_H)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ ZIdx, α₁ * ‖v‖ ≤
      ‖(partialJacX k z p).toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ ZIdx,
      α₂ * ‖v‖ ≤ ‖(partialJacX k (zStar p) p).toEuclideanLin v‖) :
    frobNorm (-((partialJacX k z p)⁻¹ ⊗ₖ (1 : Matrix PIdx PIdx ℝ)) *
          secondOrderRHS (stackedHessianSnd k z p) (stackedMixedDerivSwap k z p)
            (stackedMixedDeriv k z p) (stackedHessianFst k z p)
            (-(partialJacX k z p)⁻¹ * partialJacU k z p) -
        stackedHessianMap zStar p) ≤
      ((ζ + 2 * η * M_J + ν * M_J ^ 2 +
          κ_J * (M_Dpz + M_Dzp + 2 * M_Hz * M_J)) / α₁) * δ +
        (γ * R_H / (α₁ * α₂)) * δ := by
  have hdet : IsUnit (partialJacX k (zStar p) p).det :=
    isUnit_det_of_coercive (partialJacX k (zStar p) p) hα₂ hA_coerc
  rw [secondOrder_ift_eq hkStar hz hzero hdet]
  exact secondOrder_error_bound_repaired_of_contDiff
    (coordJacobian zStar p) (-(partialJacX k z p)⁻¹ * partialJacU k z p)
    hk hkStar hα₁ hα₂ hA_diff hHp hDzp hHz hJ_diff hJ_bound hJ_tilde_bound
    hDpz_bound hDzp_bound hHz_bound hB_bound hA_tilde_coerc hA_coerc

end SecondOrderErrorBound

/-! ### 3. Theorem 5: Regularized First-Order Error Bound (Section 4.2.3 & Appendix A) -/

section RegularizedErrorBound

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]

/-- **Section 4.2.3 & Appendix A, Theorem 5 (Regularized First-Order Error Bound, given
coercivity of `Â = Ã + ε I`)**:
for `J = -A⁻¹ B` and regularized `Ĵ = -(Ã + ε I)⁻¹ B̃`, if `‖Ã - A‖_op ≤ γ δ`,
`‖B̃ - B‖_F ≤ β δ`, `‖B‖_F ≤ R`, `‖(Ã + ε I) v‖ ≥ α_hat ‖v‖` (`α_hat > 0`), and
`‖A v‖ ≥ α₂ ‖v‖` (`α₂ > 0`), then
`‖Ĵ - J‖_F ≤ (β δ) / α_hat + R (γ δ + ε) / (α_hat α₂)`. -/
theorem regularized_firstOrder_error_bound_of_coercive
    (A A_tilde : Matrix m m ℝ) (B B_tilde : Matrix m n ℝ)
    {δ γ β R α_hat α₂ ε : ℝ} (hα_hat : 0 < α_hat) (hα₂ : 0 < α₂) (hε : 0 ≤ ε)
    (hA_diff : l2OpNorm (A_tilde - A) ≤ γ * δ)
    (hB_diff : frobNorm (B_tilde - B) ≤ β * δ)
    (hB_bound : frobNorm B ≤ R)
    (hA_hat_coerc : ∀ v : EuclideanSpace ℝ m,
      α_hat * ‖v‖ ≤ ‖(A_tilde + ε • (1 : Matrix m m ℝ)).toEuclideanLin v‖)
    (hA_coerc : ∀ v : EuclideanSpace ℝ m, α₂ * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    frobNorm (-(A_tilde + ε • (1 : Matrix m m ℝ))⁻¹ * B_tilde - (-A⁻¹ * B)) ≤
      (β * δ) / α_hat + (R * (γ * δ + ε)) / (α_hat * α₂) := by
  let A_hat : Matrix m m ℝ := A_tilde + ε • (1 : Matrix m m ℝ)
  have hA_hat_diff : l2OpNorm (A_hat - A) ≤ γ * δ + ε := by
    have hsplit : A_hat - A = (A_tilde - A) + ε • (1 : Matrix m m ℝ) := by simp only [A_hat]; abel
    rw [hsplit]
    calc l2OpNorm ((A_tilde - A) + ε • (1 : Matrix m m ℝ))
        ≤ l2OpNorm (A_tilde - A) + l2OpNorm (ε • (1 : Matrix m m ℝ)) := l2OpNorm_add_le _ _
      _ ≤ γ * δ + |ε| := add_le_add hA_diff (l2OpNorm_smul_one_le ε)
      _ = γ * δ + ε := by rw [abs_of_nonneg hε]
  have hsplit : -(-A_hat⁻¹ * B_tilde - (-A⁻¹ * B)) =
      A_hat⁻¹ * (B_tilde - B) + (A_hat⁻¹ - A⁻¹) * B := by
    simp only [Matrix.neg_mul, Matrix.mul_sub, Matrix.sub_mul]; abel
  change frobNorm (-A_hat⁻¹ * B_tilde - (-A⁻¹ * B)) ≤ _
  rw [← frobNorm_neg, hsplit]
  have h1 : frobNorm (A_hat⁻¹ * (B_tilde - B)) ≤ α_hat⁻¹ * (β * δ) :=
    (frobenius_norm_mul_le_l2_opNorm_mul_frobenius _ _).trans
      (mul_le_mul (l2_opNorm_inv_le_of_coercive A_hat hα_hat hA_hat_coerc) hB_diff
        (frobNorm_nonneg _) (inv_nonneg.mpr hα_hat.le))
  have hdiff_inv :=
    l2_opNorm_inv_sub_inv_le_of_coercive A A_hat hα_hat hα₂ hA_hat_diff hA_hat_coerc hA_coerc
  have h2 : frobNorm ((A_hat⁻¹ - A⁻¹) * B) ≤ (α_hat⁻¹ * (γ * δ + ε) * α₂⁻¹) * R :=
    (frobenius_norm_mul_le_l2_opNorm_mul_frobenius _ _).trans
      (mul_le_mul hdiff_inv hB_bound (frobNorm_nonneg _) ((l2OpNorm_nonneg _).trans hdiff_inv))
  calc frobNorm (A_hat⁻¹ * (B_tilde - B) + (A_hat⁻¹ - A⁻¹) * B)
      ≤ frobNorm (A_hat⁻¹ * (B_tilde - B)) + frobNorm ((A_hat⁻¹ - A⁻¹) * B) := frobNorm_add_le _ _
    _ ≤ α_hat⁻¹ * (β * δ) + (α_hat⁻¹ * (γ * δ + ε) * α₂⁻¹) * R := add_le_add h1 h2
    _ = (β * δ) / α_hat + (R * (γ * δ + ε)) / (α_hat * α₂) := by field_simp

/-- **Theorem 5 (Symmetric PSD case, exact Eq. (11)/(24))**: when `Ã` is symmetric positive
semidefinite (as for `D_z k = H_z f_L` in unconstrained convex lower-level problems) with
`‖Ã v‖ ≥ α₁ ‖v‖` and `ε ≥ 0` (`α₁ + ε > 0`), we obtain the paper's exact regularized bound
`‖Ĵ - J‖_F ≤ (β δ) / (α₁ + ε) + R (γ δ + ε) / ((α₁ + ε) α₂)`. -/
theorem regularized_firstOrder_error_bound_symm
    (A A_tilde : Matrix m m ℝ) (B B_tilde : Matrix m n ℝ)
    {δ γ β R α₁ α₂ ε : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 < α₂) (hε : 0 ≤ ε)
    (hpos : 0 < α₁ + ε)
    (hsymm : A_tilde.IsSymm)
    (hA_diff : l2OpNorm (A_tilde - A) ≤ γ * δ)
    (hB_diff : frobNorm (B_tilde - B) ≤ β * δ)
    (hB_bound : frobNorm B ≤ R)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A_tilde.toEuclideanLin v‖)
    (hA_tilde_acc : ∀ v : EuclideanSpace ℝ m, 0 ≤ ⟪v, A_tilde.toEuclideanLin v⟫_ℝ)
    (hA_coerc : ∀ v : EuclideanSpace ℝ m, α₂ * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    frobNorm (-(A_tilde + ε • (1 : Matrix m m ℝ))⁻¹ * B_tilde - (-A⁻¹ * B)) ≤
      (β * δ) / (α₁ + ε) + (R * (γ * δ + ε)) / ((α₁ + ε) * α₂) :=
  regularized_firstOrder_error_bound_of_coercive A A_tilde B B_tilde hpos hα₂ hε
    hA_diff hB_diff hB_bound
    (coercive_add_smul_one_of_symm A_tilde hα₁ hε hsymm hA_tilde_coerc hA_tilde_acc) hA_coerc

/-- **Theorem 5 (General non-symmetric accretive case)**: without assuming symmetry of `Ã`,
the regularized bound holds unconditionally with denominator `√(α₁² + ε²)`. -/
theorem regularized_firstOrder_error_bound_general
    (A A_tilde : Matrix m m ℝ) (B B_tilde : Matrix m n ℝ)
    {δ γ β R α₁ α₂ ε : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 < α₂) (hε : 0 ≤ ε)
    (hpos : 0 < α₁ ^ 2 + ε ^ 2)
    (hA_diff : l2OpNorm (A_tilde - A) ≤ γ * δ)
    (hB_diff : frobNorm (B_tilde - B) ≤ β * δ)
    (hB_bound : frobNorm B ≤ R)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ m, α₁ * ‖v‖ ≤ ‖A_tilde.toEuclideanLin v‖)
    (hA_tilde_acc : ∀ v : EuclideanSpace ℝ m, 0 ≤ ⟪v, A_tilde.toEuclideanLin v⟫_ℝ)
    (hA_coerc : ∀ v : EuclideanSpace ℝ m, α₂ * ‖v‖ ≤ ‖A.toEuclideanLin v‖) :
    frobNorm (-(A_tilde + ε • (1 : Matrix m m ℝ))⁻¹ * B_tilde - (-A⁻¹ * B)) ≤
      (β * δ) / Real.sqrt (α₁ ^ 2 + ε ^ 2) +
        (R * (γ * δ + ε)) / (Real.sqrt (α₁ ^ 2 + ε ^ 2) * α₂) :=
  regularized_firstOrder_error_bound_of_coercive A A_tilde B B_tilde
    (Real.sqrt_pos.mpr hpos) hα₂ hε hA_diff hB_diff hB_bound
    (coercive_add_smul_one_general A_tilde hα₁ hε hA_tilde_coerc hA_tilde_acc) hA_coerc

/-- **End-to-end Theorem 5 (Symmetric PSD Regularized First-Order IFT Error Bound)**:
substituting `coordJacobian zStar p` via `firstOrder_ift_eq` bounds the Frobenius error of the
diagonally regularized IFT Jacobian `-(D_z k(z, p) + ε I)⁻¹ D_p k(z, p)` when `D_z k(z, p)` is
symmetric positive semidefinite. -/
theorem regularized_firstOrder_ift_error_bound_symm
    {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hkStar : DifferentiableAt ℝ (Function.uncurry k) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0)
    {δ γ β R α₁ α₂ ε : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 < α₂) (hε : 0 ≤ ε)
    (hpos : 0 < α₁ + ε)
    (hsymm : (partialJacX k z p).IsSymm)
    (hA_diff : l2OpNorm (partialJacX k z p - partialJacX k (zStar p) p) ≤ γ * δ)
    (hB_diff : frobNorm (partialJacU k z p - partialJacU k (zStar p) p) ≤ β * δ)
    (hB_bound : frobNorm (partialJacU k (zStar p) p) ≤ R)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ ZIdx, α₁ * ‖v‖ ≤
      ‖(partialJacX k z p).toEuclideanLin v‖)
    (hA_tilde_acc : ∀ v : EuclideanSpace ℝ ZIdx, 0 ≤ ⟪v, (partialJacX k z p).toEuclideanLin v⟫_ℝ)
    (hA_coerc : ∀ v : EuclideanSpace ℝ ZIdx,
      α₂ * ‖v‖ ≤ ‖(partialJacX k (zStar p) p).toEuclideanLin v‖) :
    frobNorm (-(partialJacX k z p + ε • (1 : Matrix ZIdx ZIdx ℝ))⁻¹ * partialJacU k z p -
          coordJacobian zStar p) ≤
        (β * δ) / (α₁ + ε) + (R * (γ * δ + ε)) / ((α₁ + ε) * α₂) := by
  have hdet : IsUnit (partialJacX k (zStar p) p).det :=
    isUnit_det_of_coercive (partialJacX k (zStar p) p) hα₂ hA_coerc
  rw [firstOrder_ift_eq hkStar hz hzero hdet]
  exact regularized_firstOrder_error_bound_symm (partialJacX k (zStar p) p) (partialJacX k z p)
    (partialJacU k (zStar p) p) (partialJacU k z p) hα₁ hα₂ hε hpos hsymm
    hA_diff hB_diff hB_bound hA_tilde_coerc hA_tilde_acc hA_coerc

/-- **End-to-end Theorem 5 (General Non-Symmetric Regularized First-Order IFT Error Bound)**:
substituting `coordJacobian zStar p` via `firstOrder_ift_eq` bounds the Frobenius error of the
diagonally regularized IFT Jacobian `-(D_z k(z, p) + ε I)⁻¹ D_p k(z, p)` for general accretive
`D_z k(z, p)` with denominator `√(α₁² + ε²)`. -/
theorem regularized_firstOrder_ift_error_bound_general
    {ZIdx PIdx : Type*} [Fintype ZIdx] [Fintype PIdx] [DecidableEq ZIdx] [DecidableEq PIdx]
    {k : (ZIdx → ℝ) → (PIdx → ℝ) → (ZIdx → ℝ)}
    {zStar : (PIdx → ℝ) → (ZIdx → ℝ)} {z : ZIdx → ℝ} {p : PIdx → ℝ}
    (hkStar : DifferentiableAt ℝ (Function.uncurry k) (zStar p, p))
    (hz : DifferentiableAt ℝ zStar p)
    (hzero : ∀ᶠ p' in 𝓝 p, k (zStar p') p' = 0)
    {δ γ β R α₁ α₂ ε : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 < α₂) (hε : 0 ≤ ε)
    (hpos : 0 < α₁ ^ 2 + ε ^ 2)
    (hA_diff : l2OpNorm (partialJacX k z p - partialJacX k (zStar p) p) ≤ γ * δ)
    (hB_diff : frobNorm (partialJacU k z p - partialJacU k (zStar p) p) ≤ β * δ)
    (hB_bound : frobNorm (partialJacU k (zStar p) p) ≤ R)
    (hA_tilde_coerc : ∀ v : EuclideanSpace ℝ ZIdx, α₁ * ‖v‖ ≤
      ‖(partialJacX k z p).toEuclideanLin v‖)
    (hA_tilde_acc : ∀ v : EuclideanSpace ℝ ZIdx, 0 ≤ ⟪v, (partialJacX k z p).toEuclideanLin v⟫_ℝ)
    (hA_coerc : ∀ v : EuclideanSpace ℝ ZIdx,
      α₂ * ‖v‖ ≤ ‖(partialJacX k (zStar p) p).toEuclideanLin v‖) :
    frobNorm (-(partialJacX k z p + ε • (1 : Matrix ZIdx ZIdx ℝ))⁻¹ * partialJacU k z p -
          coordJacobian zStar p) ≤
        (β * δ) / Real.sqrt (α₁ ^ 2 + ε ^ 2) +
          (R * (γ * δ + ε)) / (Real.sqrt (α₁ ^ 2 + ε ^ 2) * α₂) := by
  have hdet : IsUnit (partialJacX k (zStar p) p).det :=
    isUnit_det_of_coercive (partialJacX k (zStar p) p) hα₂ hA_coerc
  rw [firstOrder_ift_eq hkStar hz hzero hdet]
  exact regularized_firstOrder_error_bound_general (partialJacX k (zStar p) p) (partialJacX k z p)
    (partialJacU k (zStar p) p) (partialJacU k z p) hα₁ hα₂ hε hpos
    hA_diff hB_diff hB_bound hA_tilde_coerc hA_tilde_acc hA_coerc

end RegularizedErrorBound

end Papers.arxiv_2205_02329
