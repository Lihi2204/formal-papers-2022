module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.Basic

/-!
# Matrix Functional Equation and Differential Systems for the Dual Functionals

This module formalizes Section 3 of Douak–Maroni (`arXiv:2212.11949`) in Lean with standard axioms,
deriving the $2 \times 2$ matrix distributional differential equation satisfied by `(u_0, u_1)` and
reducing it to the three scalar differential systems for the functional pair.

## Main declarations

* Finite dual-expansion lemma and initial dual identities:
  `Papers.«arxiv-2212.11949».lemma_3_1`, `Papers.«arxiv-2212.11949».derivDual_zero_eq`,
  `Papers.«arxiv-2212.11949».derivDual_one_eq`, and
  `Papers.«arxiv-2212.11949».two_mul_gamma_smul_dual_two`.
* Matrix functional differential equation and nonsingularity:
  `Papers.«arxiv-2212.11949».phiMatrix`, `Papers.«arxiv-2212.11949».psiMatrix`,
  `Papers.«arxiv-2212.11949».derivDualVec_eq_matMulFunctional_phiMatrix`,
  `Papers.«arxiv-2212.11949».matrix_diff_eq`, `Papers.«arxiv-2212.11949».matrix_diff_eq_dualSeq`,
  `Papers.«arxiv-2212.11949».det_psiMatrix_ne_zero`,
  `Papers.«arxiv-2212.11949».C_gamma_mul_det_phiMatrix_eq_phiPoly`, and
  `Papers.«arxiv-2212.11949».det_phiMatrix_ne_zero_iff`.
* Coefficient polynomials and three reduced systems:
  `Papers.«arxiv-2212.11949».etaParam`, `Papers.«arxiv-2212.11949».phiPoly`,
  `Papers.«arxiv-2212.11949».varthetaPoly`, `Papers.«arxiv-2212.11949».chiPoly`,
  `Papers.«arxiv-2212.11949».varrhoPoly`, `Papers.«arxiv-2212.11949».sigmaPoly`,
  `Papers.«arxiv-2212.11949».tauPoly`, `Papers.«arxiv-2212.11949».second_row_diff_eq`,
  `Papers.«arxiv-2212.11949».first_row_diff_eq`, `Papers.«arxiv-2212.11949».system1_diff_eq`,
  `Papers.«arxiv-2212.11949».system1_relation`, `Papers.«arxiv-2212.11949».system2_diff_eq`,
  `Papers.«arxiv-2212.11949».system2_relation`, `Papers.«arxiv-2212.11949».system2_aux_eq`,
  `Papers.«arxiv-2212.11949».system3_diff_eq`, `Papers.«arxiv-2212.11949».system3_relation`, and
  `Papers.«arxiv-2212.11949».functional_systems_of_isDualSeq`.
* Concrete non-vacuity witnesses over `ℚ`:
  `Papers.«arxiv-2212.11949».system1_witness_rat`,
  `Papers.«arxiv-2212.11949».system2_witness_rat`,
  `Papers.«arxiv-2212.11949».system3_laguerre_witness_rat`, and
  `Papers.«arxiv-2212.11949».system3_hermite_witness_rat`.

## Source correspondence

* `main.tex`, Section 3 (lines 389–511):
  * Lemma 3.1 (lines 392–400): `lemma_3_1`.
  * Theorem 3.2 (also cited in source prose as Theorem 3.1; equations (3.1)–(3.7),
    lines 402–451): `phiMatrix`, `psiMatrix`, `derivDual_zero_apply_polySeq`,
    `derivDual_one_apply_polySeq`, `derivDual_zero_eq`, `derivDual_one_eq`,
    `two_mul_gamma_smul_dual_two`, `derivDualVec_eq_matMulFunctional_phiMatrix`,
    `matrix_diff_eq`, `matrix_diff_eq_dualSeq`, `det_psiMatrix_ne_zero`, and
    `det_phiMatrix_ne_zero_iff`.
  * Corollary 3.3 (also cited in source prose as Corollary 3.1; equations (3.8)–(3.19),
    lines 453–499): `etaParam`, `phiPoly`, `varthetaPoly`, `chiPoly`, `varrhoPoly`, `sigmaPoly`,
    `tauPoly`, `C_gamma_mul_det_phiMatrix_eq_phiPoly`,
    `phiPoly_eq_neg_delta0_mul_sigmaPoly_sub_eta`,
    `not_etaParam_eq_zero_and_delta0_eq_zero_of_det_phiMatrix_ne_zero`,
    `second_row_diff_eq_of_matrix_diff_eq`, `first_row_diff_eq_of_matrix_diff_eq`,
    `system1_diff_eq`, `system1_relation`, `system2_diff_eq`, `system2_relation`,
    `system2_aux_eq`, `system3_diff_eq`, `system3_relation`, and `functional_systems_of_isDualSeq`.
  * Regularity remark for `u_1` (lines 504–505): `not_isQuasiDefinite_dual_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Polynomial

/-! ### 1. Algebraic Helpers for Functionals and Parameter Identities -/

section AlgebraicHelpers

variable {K : Type*} [CommRing K]

private theorem leftMulFunctional_C (c : K) (u : K[X] →ₗ[K] K) :
    leftMulFunctional (C c) u = c • u := by
  refine LinearMap.ext fun f ↦ ?_; simp [← smul_eq_C_mul]

private theorem leftMulFunctional_neg_left (h : K[X]) (u : K[X] →ₗ[K] K) :
    leftMulFunctional (-h) u = -leftMulFunctional h u := by
  refine LinearMap.ext fun f ↦ ?_; simp

private theorem leftMulFunctional_sub_left (h g : K[X]) (u : K[X] →ₗ[K] K) :
    leftMulFunctional (h - g) u = leftMulFunctional h u - leftMulFunctional g u := by
  refine LinearMap.ext fun f ↦ ?_; simp [sub_mul]

private theorem distributionalDeriv_neg (u : K[X] →ₗ[K] K) :
    distributionalDeriv (-u) = -distributionalDeriv u := by
  refine LinearMap.ext fun f ↦ ?_; simp

private theorem distributionalDeriv_sub (u v : K[X] →ₗ[K] K) :
    distributionalDeriv (u - v) = distributionalDeriv u - distributionalDeriv v := by
  refine LinearMap.ext fun f ↦ ?_; simp [sub_eq_add_neg]; abel

private theorem distributionalDeriv_leftMulFunctional_X_sub_C (β₀ : K) (u : K[X] →ₗ[K] K) :
    distributionalDeriv (leftMulFunctional (X - C β₀) u) =
      leftMulFunctional (X - C β₀) (distributionalDeriv u) + u := by
  rw [distributionalDeriv_leftMulFunctional, derivative_sub, derivative_X, derivative_C,
    sub_zero, leftMulFunctional_one]

private theorem matMulFunctional_two_zero (M : Matrix (Fin 2) (Fin 2) K[X])
    (U : Fin 2 → (K[X] →ₗ[K] K)) :
    matMulFunctional M U 0 =
      leftMulFunctional (M 0 0) (U 0) + leftMulFunctional (M 0 1) (U 1) := by
  simp [matMulFunctional_apply, Fin.sum_univ_two]

private theorem matMulFunctional_two_one (M : Matrix (Fin 2) (Fin 2) K[X])
    (U : Fin 2 → (K[X] →ₗ[K] K)) :
    matMulFunctional M U 1 =
      leftMulFunctional (M 1 0) (U 0) + leftMulFunctional (M 1 1) (U 1) := by
  simp [matMulFunctional_apply, Fin.sum_univ_two]

private theorem natDegree_C_mul_X_sub_add_C_le_one (a b c : K) :
    (C a * (X - C b) + C c).natDegree ≤ 1 := by
  have heq : C a * (X - C b) + C c = C a * X + C (c - a * b) := by
    simp only [map_sub, map_mul]; ring
  rw [heq]
  exact (natDegree_add_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      ((natDegree_C _).trans_le (Nat.zero_le 1)))

private theorem deltaSeq_zero_add_deltaSeq_one (r s : K) :
    deltaSeq r s 0 + deltaSeq r s 1 = 2 * s := by
  simp only [deltaSeq_zero, deltaSeq_one]; ring

private theorem deltaSeq_zero_sub_deltaSeq_one (r s : K) :
    deltaSeq r s 0 - deltaSeq r s 1 = 2 * r := by
  simp only [deltaSeq_zero, deltaSeq_one]; ring

end AlgebraicHelpers

/-! ### 2. Polynomial Matrix Definitions and Scalar Coefficient Polynomials -/

section FieldDefinitions

variable {K : Type*} [Field K]

/-- Maroni's finite dual-expansion characterization specialized to `polySeq r s β₀ α₁ γ`: for
`1 ≤ m`, a linear functional `L` satisfies `L (P (m - 1)) ≠ 0` and `L (P n) = 0` for all `n ≥ m`
if and only if `L` is a linear combination of `u 0, ..., u (m - 1)` with nonzero `(m - 1)`-st
coefficient. -/
theorem lemma_3_1 {r s β₀ α₁ γ : K} {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) (L : K[X] →ₗ[K] K) {m : ℕ} (hm : 1 ≤ m) :
    (L (polySeq r s β₀ α₁ γ (m - 1)) ≠ 0 ∧ ∀ n ≥ m, L (polySeq r s β₀ α₁ γ n) = 0) ↔
      ∃ c : ℕ → K, c (m - 1) ≠ 0 ∧ L = ∑ ν ∈ Finset.range m, c ν • u ν :=
  exists_eq_sum_isDualSeq_iff (isMonicDegSeq_polySeq r s β₀ α₁ γ) hu hm

/-- Linear-functional recurrence at `n = 0`:
`(2 * γ) • u 2 = leftMulFunctional (X - C β₀) (u 0) - α₁ • u 1`. -/
theorem two_mul_gamma_smul_dual_two {r s β₀ α₁ γ : K} {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    (2 * γ) • u 2 = leftMulFunctional (X - C β₀) (u 0) - α₁ • u 1 := by
  have hX := leftMulFunctional_X_isDualSeq hu 0
  simp only [↓reduceIte, zero_add, betaCoeff_zero, alphaCoeff_one, gammaCoeff_one] at hX
  rw [leftMulFunctional_sub_left, leftMulFunctional_C, hX]
  abel

/-- Canonical dual-sequence specialization of `two_mul_gamma_smul_dual_two`. -/
theorem two_mul_gamma_smul_dualSeq_two (r s β₀ α₁ γ : K) :
    (2 * γ) • dualSeq r s β₀ α₁ γ 2 =
      leftMulFunctional (X - C β₀) (dualSeq r s β₀ α₁ γ 0) -
        α₁ • dualSeq r s β₀ α₁ γ 1 :=
  two_mul_gamma_smul_dual_two (isDualSeq_dualSeq r s β₀ α₁ γ)

/-- First $2 \times 2$ polynomial matrix `Φ` in the matrix differential equation
`(Φ U)' + Ψ U = 0`. -/
@[expose] def phiMatrix (r s β₀ α₁ γ : K) : Matrix (Fin 2) (Fin 2) K[X] :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => -C (deltaSeq r s 0)
    | 1, 0 => -C (deltaSeq r s 1 / γ) * (X - C β₀)
    | 1, 1 => 1 + C (deltaSeq r s 1 / γ * α₁)

/-- Definitional unfolding of `phiMatrix`. -/
theorem phiMatrix_def (r s β₀ α₁ γ : K) :
    phiMatrix r s β₀ α₁ γ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 1
        | 0, 1 => -C (deltaSeq r s 0)
        | 1, 0 => -C (deltaSeq r s 1 / γ) * (X - C β₀)
        | 1, 1 => 1 + C (deltaSeq r s 1 / γ * α₁) := rfl

/-- `(0, 0)`-entry of `phiMatrix`. -/
@[simp, grind =]
theorem phiMatrix_zero_zero (r s β₀ α₁ γ : K) : phiMatrix r s β₀ α₁ γ 0 0 = 1 := rfl

/-- `(0, 1)`-entry of `phiMatrix`. -/
@[simp, grind =]
theorem phiMatrix_zero_one (r s β₀ α₁ γ : K) :
    phiMatrix r s β₀ α₁ γ 0 1 = -C (deltaSeq r s 0) := rfl

/-- `(1, 0)`-entry of `phiMatrix`. -/
@[simp, grind =]
theorem phiMatrix_one_zero (r s β₀ α₁ γ : K) :
    phiMatrix r s β₀ α₁ γ 1 0 = -C (deltaSeq r s 1 / γ) * (X - C β₀) := rfl

/-- `(1, 1)`-entry of `phiMatrix`. -/
@[simp, grind =]
theorem phiMatrix_one_one (r s β₀ α₁ γ : K) :
    phiMatrix r s β₀ α₁ γ 1 1 = 1 + C (deltaSeq r s 1 / γ * α₁) := rfl

/-- Second $2 \times 2$ polynomial matrix `Ψ` in the matrix differential equation
`(Φ U)' + Ψ U = 0`. -/
@[expose] def psiMatrix (β₀ α₁ γ : K) : Matrix (Fin 2) (Fin 2) K[X] :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => C γ⁻¹ * (X - C β₀)
    | 1, 1 => -C (α₁ / γ)

/-- Definitional unfolding of `psiMatrix`. -/
theorem psiMatrix_def (β₀ α₁ γ : K) :
    psiMatrix β₀ α₁ γ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => 0
        | 0, 1 => 1
        | 1, 0 => C γ⁻¹ * (X - C β₀)
        | 1, 1 => -C (α₁ / γ) := rfl

/-- `(0, 0)`-entry of `psiMatrix`. -/
@[simp, grind =]
theorem psiMatrix_zero_zero (β₀ α₁ γ : K) : psiMatrix β₀ α₁ γ 0 0 = 0 := rfl

/-- `(0, 1)`-entry of `psiMatrix`. -/
@[simp, grind =]
theorem psiMatrix_zero_one (β₀ α₁ γ : K) : psiMatrix β₀ α₁ γ 0 1 = 1 := rfl

/-- `(1, 0)`-entry of `psiMatrix`. -/
@[simp, grind =]
theorem psiMatrix_one_zero (β₀ α₁ γ : K) :
    psiMatrix β₀ α₁ γ 1 0 = C γ⁻¹ * (X - C β₀) := rfl

/-- `(1, 1)`-entry of `psiMatrix`. -/
@[simp, grind =]
theorem psiMatrix_one_one (β₀ α₁ γ : K) :
    psiMatrix β₀ α₁ γ 1 1 = -C (α₁ / γ) := rfl

/-- Scalar parameter `η = 2 * r * α₁ - γ` separating the reduced differential systems. -/
@[expose] def etaParam (r α₁ γ : K) : K := 2 * r * α₁ - γ

/-- Definitional unfolding of `etaParam`. -/
theorem etaParam_def (r α₁ γ : K) : etaParam r α₁ γ = 2 * r * α₁ - γ := rfl

/-- Coefficient polynomial `φ(x) = -δ₁ δ₀ (x - β₀) + δ₁ α₁ + γ`. -/
@[expose] def phiPoly (r s β₀ α₁ γ : K) : K[X] :=
  -C (deltaSeq r s 1 * deltaSeq r s 0) * (X - C β₀) + C (deltaSeq r s 1 * α₁ + γ)

/-- Definitional unfolding of `phiPoly`. -/
theorem phiPoly_def (r s β₀ α₁ γ : K) :
    phiPoly r s β₀ α₁ γ =
      -C (deltaSeq r s 1 * deltaSeq r s 0) * (X - C β₀) + C (deltaSeq r s 1 * α₁ + γ) := rfl

/-- `phiPoly` has natural degree at most `1`. -/
theorem natDegree_phiPoly_le_one (r s β₀ α₁ γ : K) : (phiPoly r s β₀ α₁ γ).natDegree ≤ 1 := by
  rw [phiPoly_def, ← map_neg]
  exact natDegree_C_mul_X_sub_add_C_le_one _ _ _

/-- `phiPoly` has degree at most `1`. -/
theorem degree_phiPoly_le_one (r s β₀ α₁ γ : K) : (phiPoly r s β₀ α₁ γ).degree ≤ 1 :=
  degree_le_of_natDegree_le (natDegree_phiPoly_le_one r s β₀ α₁ γ)

/-- Coefficient polynomial `ϑ(x) = 2 s (x - β₀) - α₁`. -/
@[expose] def varthetaPoly (s β₀ α₁ : K) : K[X] := C (2 * s) * (X - C β₀) - C α₁

/-- Definitional unfolding of `varthetaPoly`. -/
theorem varthetaPoly_def (s β₀ α₁ : K) :
    varthetaPoly s β₀ α₁ = C (2 * s) * (X - C β₀) - C α₁ := rfl

/-- `varthetaPoly` has natural degree at most `1`. -/
theorem natDegree_varthetaPoly_le_one (s β₀ α₁ : K) :
    (varthetaPoly s β₀ α₁).natDegree ≤ 1 := by
  rw [varthetaPoly_def, sub_eq_add_neg, ← map_neg]
  exact natDegree_C_mul_X_sub_add_C_le_one _ _ _

/-- `varthetaPoly` has degree at most `1`. -/
theorem degree_varthetaPoly_le_one (s β₀ α₁ : K) : (varthetaPoly s β₀ α₁).degree ≤ 1 :=
  degree_le_of_natDegree_le (natDegree_varthetaPoly_le_one s β₀ α₁)

/-- Coefficient polynomial `χ(x) = -x + β₀`. -/
@[expose] def chiPoly (β₀ : K) : K[X] := -X + C β₀

/-- Definitional unfolding of `chiPoly`. -/
theorem chiPoly_def (β₀ : K) : chiPoly β₀ = -X + C β₀ := rfl

/-- `chiPoly` has natural degree at most `1`. -/
theorem natDegree_chiPoly_le_one (β₀ : K) : (chiPoly β₀).natDegree ≤ 1 := by
  rw [show chiPoly β₀ = C (-1 : K) * (X - C β₀) + C 0 by simp [chiPoly]; ring]
  exact natDegree_C_mul_X_sub_add_C_le_one _ _ _

/-- `chiPoly` has degree at most `1`. -/
theorem degree_chiPoly_le_one (β₀ : K) : (chiPoly β₀).degree ≤ 1 :=
  degree_le_of_natDegree_le (natDegree_chiPoly_le_one β₀)

/-- Coefficient polynomial `ϱ(x) = δ₀ (x - β₀)`. -/
@[expose] def varrhoPoly (r s β₀ : K) : K[X] := C (deltaSeq r s 0) * (X - C β₀)

/-- Definitional unfolding of `varrhoPoly`. -/
theorem varrhoPoly_def (r s β₀ : K) :
    varrhoPoly r s β₀ = C (deltaSeq r s 0) * (X - C β₀) := rfl

/-- `varrhoPoly` has natural degree at most `1`. -/
theorem natDegree_varrhoPoly_le_one (r s β₀ : K) : (varrhoPoly r s β₀).natDegree ≤ 1 := by
  rw [show varrhoPoly r s β₀ = C (deltaSeq r s 0) * (X - C β₀) + C 0 by simp [varrhoPoly]]
  exact natDegree_C_mul_X_sub_add_C_le_one _ _ _

/-- `varrhoPoly` has degree at most `1`. -/
theorem degree_varrhoPoly_le_one (r s β₀ : K) : (varrhoPoly r s β₀).degree ≤ 1 :=
  degree_le_of_natDegree_le (natDegree_varrhoPoly_le_one r s β₀)

/-- Coefficient polynomial `σ(x) = δ₁ (x - β₀) - α₁`. -/
@[expose] def sigmaPoly (r s β₀ α₁ : K) : K[X] := C (deltaSeq r s 1) * (X - C β₀) - C α₁

/-- Definitional unfolding of `sigmaPoly`. -/
theorem sigmaPoly_def (r s β₀ α₁ : K) :
    sigmaPoly r s β₀ α₁ = C (deltaSeq r s 1) * (X - C β₀) - C α₁ := rfl

/-- `sigmaPoly` has natural degree at most `1`. -/
theorem natDegree_sigmaPoly_le_one (r s β₀ α₁ : K) : (sigmaPoly r s β₀ α₁).natDegree ≤ 1 := by
  rw [sigmaPoly_def, sub_eq_add_neg, ← map_neg]
  exact natDegree_C_mul_X_sub_add_C_le_one _ _ _

/-- `sigmaPoly` has degree at most `1`. -/
theorem degree_sigmaPoly_le_one (r s β₀ α₁ : K) : (sigmaPoly r s β₀ α₁).degree ≤ 1 :=
  degree_le_of_natDegree_le (natDegree_sigmaPoly_le_one r s β₀ α₁)

/-- Coefficient polynomial `τ(x) = -x + β₀ + δ₁`. -/
@[expose] def tauPoly (r s β₀ : K) : K[X] := -X + C (β₀ + deltaSeq r s 1)

/-- Definitional unfolding of `tauPoly`. -/
theorem tauPoly_def (r s β₀ : K) : tauPoly r s β₀ = -X + C (β₀ + deltaSeq r s 1) := rfl

/-- `tauPoly` has natural degree at most `1`. -/
theorem natDegree_tauPoly_le_one (r s β₀ : K) : (tauPoly r s β₀).natDegree ≤ 1 := by
  rw [show tauPoly r s β₀ = C (-1 : K) * (X - C β₀) + C (deltaSeq r s 1) by
    simp [tauPoly, map_add]; ring]
  exact natDegree_C_mul_X_sub_add_C_le_one _ _ _

/-- `tauPoly` has degree at most `1`. -/
theorem degree_tauPoly_le_one (r s β₀ : K) : (tauPoly r s β₀).degree ≤ 1 :=
  degree_le_of_natDegree_le (natDegree_tauPoly_le_one r s β₀)

/-- Determinant of `psiMatrix`: `det (psiMatrix β₀ α₁ γ) = -C γ⁻¹ * (X - C β₀)`. -/
theorem det_psiMatrix (β₀ α₁ γ : K) : (psiMatrix β₀ α₁ γ).det = -C γ⁻¹ * (X - C β₀) := by
  rw [Matrix.det_fin_two, psiMatrix_zero_zero, psiMatrix_zero_one, psiMatrix_one_zero,
    psiMatrix_one_one]; ring

/-- `psiMatrix` is nonsingular whenever `γ ≠ 0`. -/
theorem det_psiMatrix_ne_zero {β₀ α₁ γ : K} (hγ : γ ≠ 0) : (psiMatrix β₀ α₁ γ).det ≠ 0 := by
  rw [det_psiMatrix]
  exact mul_ne_zero (neg_ne_zero.mpr (C_ne_zero.mpr (inv_ne_zero hγ))) (monic_X_sub_C β₀).ne_zero

/-- Identity relating `det (phiMatrix ...)` and `phiPoly`: `C γ * det (phiMatrix ...) = phiPoly`. -/
theorem C_gamma_mul_det_phiMatrix_eq_phiPoly {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) :
    C γ * (phiMatrix r s β₀ α₁ γ).det = phiPoly r s β₀ α₁ γ := by
  rw [Matrix.det_fin_two, phiMatrix_zero_zero, phiMatrix_zero_one, phiMatrix_one_zero,
    phiMatrix_one_one, phiPoly_def]
  have hdiv : γ * (deltaSeq r s 1 / γ) = deltaSeq r s 1 := mul_div_cancel₀ _ hγ
  have h1 : C γ * C (deltaSeq r s 1 / γ) = C (deltaSeq r s 1) := by rw [← C_mul, hdiv]
  have h2 : C γ * C (deltaSeq r s 1 / γ * α₁) = C (deltaSeq r s 1 * α₁) := by
    rw [← C_mul, ← mul_assoc, hdiv]
  rw [one_mul, mul_sub, mul_add, mul_one, h2]
  calc C γ + C (deltaSeq r s 1 * α₁) -
        C γ * (-C (deltaSeq r s 0) * (-C (deltaSeq r s 1 / γ) * (X - C β₀)))
      = C γ + C (deltaSeq r s 1 * α₁) -
          (C γ * C (deltaSeq r s 1 / γ)) * C (deltaSeq r s 0) * (X - C β₀) := by ring
    _ = -C (deltaSeq r s 1 * deltaSeq r s 0) * (X - C β₀) + C (deltaSeq r s 1 * α₁ + γ) := by
        rw [h1]; simp only [map_mul, map_add]; ring

/-- Factorization `φ(x) = -δ₀ σ(x) - η`. -/
theorem phiPoly_eq_neg_delta0_mul_sigmaPoly_sub_eta (r s β₀ α₁ γ : K) :
    phiPoly r s β₀ α₁ γ =
      -C (deltaSeq r s 0) * sigmaPoly r s β₀ α₁ - C (etaParam r α₁ γ) := by
  rw [phiPoly_def, sigmaPoly_def, etaParam_def]
  simp only [deltaSeq_zero, deltaSeq_one, map_add, map_sub, map_mul, map_ofNat]; ring

/-- When `γ ≠ 0`, `phiPoly` vanishes if and only if both `η = 0` and `δ₀ = 0`. -/
theorem phiPoly_eq_zero_iff {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) :
    phiPoly r s β₀ α₁ γ = 0 ↔ etaParam r α₁ γ = 0 ∧ deltaSeq r s 0 = 0 := by
  constructor
  · intro hφ
    have hlin : phiPoly r s β₀ α₁ γ =
        C (-(deltaSeq r s 1 * deltaSeq r s 0)) * X +
          C (deltaSeq r s 1 * deltaSeq r s 0 * β₀ + (deltaSeq r s 1 * α₁ + γ)) := by
      simp only [phiPoly, map_neg, map_add, map_mul]; ring
    have hcoeff1 : (phiPoly r s β₀ α₁ γ).coeff 1 = 0 := by rw [hφ, coeff_zero]
    rw [hlin, coeff_add, coeff_C_mul_X, coeff_C, ite_eq_right one_ne_zero, add_zero] at hcoeff1
    have heval : (phiPoly r s β₀ α₁ γ).eval β₀ = 0 := by rw [hφ, eval_zero]
    rw [phiPoly_def] at heval
    simp only [eval_add, eval_mul, eval_neg, eval_C, eval_sub, eval_X, sub_self, mul_zero,
      zero_add] at heval
    have hδ₀ : deltaSeq r s 0 = 0 := by
      rcases mul_eq_zero.mp (neg_eq_zero.mp hcoeff1) with hδ₁ | hδ₀
      · exfalso; rw [hδ₁, zero_mul, zero_add] at heval; exact hγ heval
      · exact hδ₀
    have hη : etaParam r α₁ γ = 0 := by
      have hs : s = -r := eq_neg_of_add_eq_zero_left (by simpa [deltaSeq_zero] using hδ₀)
      rw [deltaSeq_one, hs] at heval
      rw [etaParam_def]
      linear_combination -heval
    exact ⟨hη, hδ₀⟩
  · rintro ⟨hη, hδ₀⟩
    rw [phiPoly_eq_neg_delta0_mul_sigmaPoly_sub_eta, hδ₀, hη, map_zero, neg_zero, zero_mul,
      sub_zero]

/-- When `γ ≠ 0`, `phiMatrix` is nonsingular if and only if `η ≠ 0 ∨ δ₀ ≠ 0`. -/
theorem det_phiMatrix_ne_zero_iff {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) :
    (phiMatrix r s β₀ α₁ γ).det ≠ 0 ↔ etaParam r α₁ γ ≠ 0 ∨ deltaSeq r s 0 ≠ 0 := by
  have hC := C_gamma_mul_det_phiMatrix_eq_phiPoly (r := r) (s := s) (β₀ := β₀) (α₁ := α₁) hγ
  have hdet0 : (phiMatrix r s β₀ α₁ γ).det = 0 ↔ etaParam r α₁ γ = 0 ∧ deltaSeq r s 0 = 0 := by
    rw [← phiPoly_eq_zero_iff hγ, ← hC]
    exact ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left (C_ne_zero.mpr hγ)⟩
  rw [ne_eq, hdet0, not_and_or, ← ne_eq, ← ne_eq]

/-- When `γ ≠ 0` and `det (phiMatrix ...) ≠ 0`, `η` and `δ₀` cannot both vanish. -/
theorem not_etaParam_eq_zero_and_delta0_eq_zero_of_det_phiMatrix_ne_zero {r s β₀ α₁ γ : K}
    (hγ : γ ≠ 0) (hdet : (phiMatrix r s β₀ α₁ γ).det ≠ 0) :
    ¬ (etaParam r α₁ γ = 0 ∧ deltaSeq r s 0 = 0) := by
  rintro ⟨hη, hδ₀⟩
  exact ((det_phiMatrix_ne_zero_iff hγ).mp hdet).elim (fun h ↦ h hη) (fun h ↦ h hδ₀)

/-- Every `u` dual to `polySeq` has first moment `u 1 1 = 0`. -/
theorem dual_one_apply_one_eq_zero {r s β₀ α₁ γ : K} {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) : u 1 1 = 0 := by
  simpa [polySeq_zero] using hu.apply_ne (show (1 : ℕ) ≠ 0 by decide)

/-- A linear functional `L : K[X] →ₗ[K] K` is quasi-definite (regular for ordinary orthogonality)
if there exists a monic degree-graded polynomial sequence orthogonal with respect to `L`. -/
@[expose] def IsQuasiDefinite (L : K[X] →ₗ[K] K) : Prop :=
  ∃ poly : ℕ → K[X], IsMonicDegSeq poly ∧
    (∀ m n : ℕ, m ≠ n → L (poly m * poly n) = 0) ∧
    (∀ n : ℕ, L (poly n * poly n) ≠ 0)

private theorem IsQuasiDefinite.apply_one_ne_zero {L : K[X] →ₗ[K] K}
    (h : IsQuasiDefinite L) : L 1 ≠ 0 := by
  rcases h with ⟨poly, hmon, -, hnorm⟩
  have ⟨hm, hd⟩ := hmon 0
  have h0 : poly 0 = 1 := by
    have hc : (poly 0).coeff 0 = 1 := by
      have hl : (poly 0).coeff (poly 0).natDegree = 1 := hm.leadingCoeff
      rwa [hd] at hl
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hc, map_one]
  simpa [h0] using hnorm 0

/-- The second functional `u 1` in any dual sequence of `polySeq` is never quasi-definite. -/
theorem not_isQuasiDefinite_dual_one {r s β₀ α₁ γ : K} {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) : ¬ IsQuasiDefinite (u 1) :=
  fun hq ↦ hq.apply_one_ne_zero (dual_one_apply_one_eq_zero hu)

end FieldDefinitions

/-! ### 3. Algebraic Reduction of the Matrix Differential Equation -/

section MatrixDiffReduction

variable {K : Type*} [Field K]

/-- Second row of the matrix differential equation `(Φ U)' + Ψ U = 0` cleared of `γ`:
`(δ₁ α₁ + γ) u₁' - α₁ u₁ = δ₁ ((x - β₀) u₀)' - (x - β₀) u₀`. -/
theorem second_row_diff_eq_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    (deltaSeq r s 1 * α₁ + γ) • distributionalDeriv u₁ - α₁ • u₁ =
      deltaSeq r s 1 • distributionalDeriv (leftMulFunctional (X - C β₀) u₀) -
        leftMulFunctional (X - C β₀) u₀ := by
  have h1 := congrFun heq 1
  simp only [Pi.zero_apply, matMulFunctional_two_one, phiMatrix_one_zero, phiMatrix_one_one,
    psiMatrix_one_zero, psiMatrix_one_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    leftMulFunctional_mul, leftMulFunctional_neg_left, leftMulFunctional_C,
    leftMulFunctional_add_left, leftMulFunctional_one, distributionalDeriv_add,
    distributionalDeriv_neg, distributionalDeriv_smul] at h1
  have hscaled := congrArg (fun L ↦ γ • L) h1
  simp only [smul_zero, smul_add, smul_neg, smul_smul] at hscaled
  have hc1 : γ * (deltaSeq r s 1 / γ) = deltaSeq r s 1 := mul_div_cancel₀ _ hγ
  have hc2 : γ * (deltaSeq r s 1 / γ * α₁) = deltaSeq r s 1 * α₁ := by rw [← mul_assoc, hc1]
  rw [hc1, hc2, mul_inv_cancel₀ hγ, mul_div_cancel₀ _ hγ, one_smul] at hscaled
  rw [← sub_eq_zero, ← hscaled, add_smul]
  abel

/-- First row of the matrix differential equation `(Φ U)' + Ψ U = 0`: `δ₀ u₁' - u₁ = u₀'`. -/
theorem first_row_diff_eq_of_matrix_diff_eq {r s β₀ α₁ γ : K} {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    deltaSeq r s 0 • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ := by
  have h0 := congrFun heq 0
  simp only [Pi.zero_apply, matMulFunctional_two_zero, phiMatrix_zero_zero, phiMatrix_zero_one,
    psiMatrix_zero_zero, psiMatrix_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    leftMulFunctional_one, leftMulFunctional_neg_left, leftMulFunctional_C, leftMulFunctional_zero,
    zero_add, distributionalDeriv_add, distributionalDeriv_neg, distributionalDeriv_smul] at h0
  rw [← sub_eq_zero, ← neg_eq_zero.mpr h0]
  abel

/-- System 1 relation deriving `η u₁ = (φ u₀)' + ϱ u₀` from the matrix differential equation. -/
theorem system1_relation_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    etaParam r α₁ γ • u₁ =
      distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀) +
        leftMulFunctional (varrhoPoly r s β₀) u₀ := by
  have h1 := second_row_diff_eq_of_matrix_diff_eq hγ heq
  have h0 := first_row_diff_eq_of_matrix_diff_eq heq
  have hcomb := congrArg (fun L ↦ deltaSeq r s 0 • L) h1
  simp only [smul_sub, smul_smul] at hcomb
  have hsub : deltaSeq r s 0 • distributionalDeriv u₁ = distributionalDeriv u₀ + u₁ :=
    sub_eq_iff_eq_add.mp h0
  rw [mul_comm (deltaSeq r s 0), ← smul_smul, hsub, smul_add] at hcomb
  have heta : (deltaSeq r s 1 * α₁ + γ) - deltaSeq r s 0 * α₁ = -etaParam r α₁ γ := by
    have hdiff := deltaSeq_zero_sub_deltaSeq_one r s
    rw [etaParam_def]; linear_combination -α₁ * hdiff
  have hscalar :
      (deltaSeq r s 1 * α₁ + γ) • u₁ - (deltaSeq r s 0 * α₁) • u₁ = -(etaParam r α₁ γ • u₁) := by
    rw [← sub_smul, heta, neg_smul]
  have hrhs :
      distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀) +
          leftMulFunctional (varrhoPoly r s β₀) u₀ =
        (deltaSeq r s 1 * α₁ + γ) • distributionalDeriv u₀ -
          (deltaSeq r s 0 * deltaSeq r s 1) •
            distributionalDeriv (leftMulFunctional (X - C β₀) u₀) +
          deltaSeq r s 0 • leftMulFunctional (X - C β₀) u₀ := by
    simp only [phiPoly_def, varrhoPoly_def, leftMulFunctional_add_left, leftMulFunctional_mul,
      leftMulFunctional_neg_left, leftMulFunctional_C, distributionalDeriv_add,
      distributionalDeriv_neg, distributionalDeriv_smul, mul_comm (deltaSeq r s 0)]
    abel
  rw [hrhs, ← sub_eq_zero, ← neg_eq_zero.mpr (sub_eq_zero.mpr hcomb), add_sub_assoc, hscalar]
  abel

/-- System 1 second-order equation deriving `(φ u₀)'' + (ϑ u₀)' + χ u₀ = 0` from the
matrix differential equation when `δ₀ ≠ 0`. -/
theorem system1_diff_eq_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    (hδ₀ : deltaSeq r s 0 ≠ 0) {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀)) +
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) +
      leftMulFunctional (chiPoly β₀) u₀ = 0 := by
  have hrel := system1_relation_of_matrix_diff_eq hγ heq
  have h0 := first_row_diff_eq_of_matrix_diff_eq heq
  have hdrel := congrArg distributionalDeriv hrel
  rw [distributionalDeriv_smul, distributionalDeriv_add] at hdrel
  have hη0 := congrArg (fun L ↦ etaParam r α₁ γ • L) h0
  rw [smul_sub, smul_smul, mul_comm (etaParam r α₁ γ) (deltaSeq r s 0), ← smul_smul,
    hdrel, hrel, smul_add] at hη0
  have hcomb := sub_eq_zero.mpr hη0
  have hpoly_eq :
      C (deltaSeq r s 0) * varrhoPoly r s β₀ - phiPoly r s β₀ α₁ γ - C (etaParam r α₁ γ) =
        C (deltaSeq r s 0) * varthetaPoly s β₀ α₁ := by
    rw [varrhoPoly_def, phiPoly_def, varthetaPoly_def, etaParam_def]
    simp only [deltaSeq_zero, deltaSeq_one, map_add, map_sub, map_mul, map_ofNat]; ring
  have hpoly := congrArg (fun p ↦ distributionalDeriv (leftMulFunctional p u₀)) hpoly_eq
  simp only [leftMulFunctional_sub_left, leftMulFunctional_mul, leftMulFunctional_C,
    distributionalDeriv_sub, distributionalDeriv_smul] at hpoly
  have hchi_eq : -varrhoPoly r s β₀ = C (deltaSeq r s 0) * chiPoly β₀ := by
    rw [varrhoPoly_def, chiPoly_def]; ring
  have hchi := congrArg (fun p ↦ leftMulFunctional p u₀) hchi_eq
  simp only [leftMulFunctional_neg_left, leftMulFunctional_mul, leftMulFunctional_C] at hchi
  have hscaled :
      deltaSeq r s 0 •
          (distributionalDeriv
              (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀)) +
            distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) +
            leftMulFunctional (chiPoly β₀) u₀) = 0 := by
    rw [smul_add, smul_add, ← hpoly, ← hchi, ← hcomb]
    abel
  have hinv := congrArg (fun L ↦ (deltaSeq r s 0)⁻¹ • L) hscaled
  rw [smul_smul, inv_mul_cancel₀ hδ₀, one_smul, smul_zero] at hinv
  exact hinv

/-- System 2 relation deriving `u₁ = -u₀'` from the matrix differential equation when `δ₀ = 0`. -/
theorem system2_relation_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hδ₀ : deltaSeq r s 0 = 0)
    {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    u₁ = -distributionalDeriv u₀ := by
  have h0 := first_row_diff_eq_of_matrix_diff_eq heq
  rw [hδ₀, zero_smul, zero_sub, neg_eq_iff_eq_neg] at h0
  exact h0

/-- Intermediate identity for System 2 when `δ₀ = 0`:
`η u₁' + α₁ u₁ = 2 r ((x - β₀) u₀)' + (x - β₀) u₀`. -/
theorem system2_aux_eq_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    (hδ₀ : deltaSeq r s 0 = 0) {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    etaParam r α₁ γ • distributionalDeriv u₁ + α₁ • u₁ =
      (2 * r) • distributionalDeriv (leftMulFunctional (X - C β₀) u₀) +
        leftMulFunctional (X - C β₀) u₀ := by
  have h1 := second_row_diff_eq_of_matrix_diff_eq hγ heq
  have hδ₁ : deltaSeq r s 1 = -(2 * r) := by
    have hdiff := deltaSeq_zero_sub_deltaSeq_one r s
    rw [hδ₀] at hdiff; linear_combination -hdiff
  have hlead : deltaSeq r s 1 * α₁ + γ = -etaParam r α₁ γ := by rw [hδ₁, etaParam_def]; ring
  rw [hlead, hδ₁, neg_smul, neg_smul] at h1
  have h1' := congrArg Neg.neg h1
  simpa [sub_eq_add_neg, add_comm] using h1'

/-- System 2 second-order equation deriving `η u₀'' - (ϑ u₀)' - χ u₀ = 0` from the matrix
differential equation when `δ₀ = 0`. -/
theorem system2_diff_eq_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    (hδ₀ : deltaSeq r s 0 = 0) {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    etaParam r α₁ γ • distributionalDeriv (distributionalDeriv u₀) -
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) -
      leftMulFunctional (chiPoly β₀) u₀ = 0 := by
  have hrel := system2_relation_of_matrix_diff_eq hδ₀ heq
  have haux := system2_aux_eq_of_matrix_diff_eq hγ hδ₀ heq
  rw [hrel, distributionalDeriv_neg, smul_neg, smul_neg] at haux
  have hsr : s + r = 0 := by simpa [deltaSeq_zero] using hδ₀
  have h2s : 2 * s = -(2 * r) := by linear_combination 2 * hsr
  have hvart :
      leftMulFunctional (varthetaPoly s β₀ α₁) u₀ =
        -((2 * r) • leftMulFunctional (X - C β₀) u₀ + α₁ • u₀) := by
    rw [varthetaPoly_def, h2s, leftMulFunctional_sub_left, leftMulFunctional_mul,
      leftMulFunctional_C, leftMulFunctional_C, neg_smul]; abel
  have hchi : leftMulFunctional (chiPoly β₀) u₀ = -leftMulFunctional (X - C β₀) u₀ := by
    rw [chiPoly_def, ← leftMulFunctional_neg_left]; congr 1; ring
  rw [hvart, hchi, distributionalDeriv_neg, distributionalDeriv_add, distributionalDeriv_smul,
    distributionalDeriv_smul, ← neg_eq_zero.mpr (sub_eq_zero.mpr haux)]
  abel

/-- System 3 first-order equation deriving `σ u₀' + τ u₀ = 0` from the matrix differential
equation when `η = 0`. -/
theorem system3_diff_eq_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    (hη : etaParam r α₁ γ = 0) {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv u₀) +
      leftMulFunctional (tauPoly r s β₀) u₀ = 0 := by
  have h1 := second_row_diff_eq_of_matrix_diff_eq hγ heq
  have h0 := first_row_diff_eq_of_matrix_diff_eq heq
  have hc : deltaSeq r s 1 * α₁ + γ = α₁ * deltaSeq r s 0 := by
    have hdiff := deltaSeq_zero_sub_deltaSeq_one r s
    rw [etaParam_def] at hη; linear_combination -hη - α₁ * hdiff
  rw [hc, ← smul_smul, ← smul_sub, h0,
    distributionalDeriv_leftMulFunctional_X_sub_C, smul_add] at h1
  have hsig :
      leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv u₀) =
        deltaSeq r s 1 • leftMulFunctional (X - C β₀) (distributionalDeriv u₀) -
          α₁ • distributionalDeriv u₀ := by
    rw [sigmaPoly_def, leftMulFunctional_sub_left, leftMulFunctional_mul, leftMulFunctional_C,
      leftMulFunctional_C]
  have htau :
      leftMulFunctional (tauPoly r s β₀) u₀ =
        deltaSeq r s 1 • u₀ - leftMulFunctional (X - C β₀) u₀ := by
    rw [tauPoly_def, ← leftMulFunctional_C (deltaSeq r s 1), ← leftMulFunctional_sub_left]
    congr 1; rw [map_add]; ring
  rw [hsig, htau, ← neg_eq_zero.mpr (sub_eq_zero.mpr h1)]
  abel

/-- System 3 relation `δ₀ u₁' - u₁ = u₀'` from the matrix differential equation. -/
theorem system3_relation_of_matrix_diff_eq {r s β₀ α₁ γ : K} {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    deltaSeq r s 0 • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀ :=
  first_row_diff_eq_of_matrix_diff_eq heq

/-- Three-case classification from `matrix_diff_eq`: whenever `γ ≠ 0` and `det (phiMatrix ...) ≠ 0`,
any solution `(u₀, u₁)` of `(Φ U)' + Ψ U = 0` satisfies one of System 1, System 2, or System 3. -/
theorem functional_systems_of_matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    (hdet : (phiMatrix r s β₀ α₁ γ).det ≠ 0) {u₀ u₁ : K[X] →ₗ[K] K}
    (heq : (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u₀, u₁] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u₀, u₁] i) = 0) :
    (etaParam r α₁ γ ≠ 0 ∧ deltaSeq r s 0 ≠ 0 ∧
      (distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀)) +
        distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) +
        leftMulFunctional (chiPoly β₀) u₀ = 0 ∧
      etaParam r α₁ γ • u₁ =
        distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) u₀) +
        leftMulFunctional (varrhoPoly r s β₀) u₀)) ∨
    (etaParam r α₁ γ ≠ 0 ∧ deltaSeq r s 0 = 0 ∧
      (etaParam r α₁ γ • distributionalDeriv (distributionalDeriv u₀) -
        distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) -
        leftMulFunctional (chiPoly β₀) u₀ = 0 ∧
      u₁ = -distributionalDeriv u₀)) ∨
    (etaParam r α₁ γ = 0 ∧ deltaSeq r s 0 ≠ 0 ∧
      (leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv u₀) +
        leftMulFunctional (tauPoly r s β₀) u₀ = 0 ∧
      deltaSeq r s 0 • distributionalDeriv u₁ - u₁ = distributionalDeriv u₀)) := by
  have hne := not_etaParam_eq_zero_and_delta0_eq_zero_of_det_phiMatrix_ne_zero hγ hdet
  by_cases hη : etaParam r α₁ γ = 0
  · have hδ₀ : deltaSeq r s 0 ≠ 0 := fun h ↦ hne ⟨hη, h⟩
    exact Or.inr (Or.inr ⟨hη, hδ₀,
      system3_diff_eq_of_matrix_diff_eq hγ hη heq,
      system3_relation_of_matrix_diff_eq heq⟩)
  · by_cases hδ₀ : deltaSeq r s 0 = 0
    · exact Or.inr (Or.inl ⟨hη, hδ₀,
        system2_diff_eq_of_matrix_diff_eq hγ hδ₀ heq,
        system2_relation_of_matrix_diff_eq hδ₀ heq⟩)
    · exact Or.inl ⟨hη, hδ₀,
        system1_diff_eq_of_matrix_diff_eq hγ hδ₀ heq,
        system1_relation_of_matrix_diff_eq hγ heq⟩

end MatrixDiffReduction

/-! ### 4. Matrix Differential Equation and Derived Differential Systems -/

section CharZeroTheory

variable {K : Type*} [Field K] [CharZero K]

/-- If `δ₀ = 0`, then `γ₂ = -6 * η`. In particular, `γ₂ ≠ 0` excludes `η = 0 ∧ δ₀ = 0`. -/
theorem gammaCoeff_two_eq_neg_six_etaParam_of_delta0_eq_zero {r s α₁ γ : K}
    (hδ₀ : deltaSeq r s 0 = 0) :
    gammaCoeff r s α₁ γ 2 = -6 * etaParam r α₁ γ := by
  have hs : s = -r := eq_neg_of_add_eq_zero_left (by simpa [deltaSeq_zero] using hδ₀)
  rw [show (2 : ℕ) = 1 + 1 by rfl, gammaCoeff_succ, etaParam_def, hs]
  simp only [Nat.cast_one, epsSign_one]
  field_simp [two_ne_zero (α := K)]; ring

/-- Action of `v 0` on `polySeq`:
`⟨v 0, P 0⟩ = 1`, `⟨v 0, P 1⟩ = -δ₀`, and `⟨v 0, P n⟩ = 0` for `n ≥ 2`. -/
theorem derivDual_zero_apply_polySeq {r s β₀ α₁ γ : K} {v : ℕ → (K[X] →ₗ[K] K)}
    (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v) :
    v 0 (polySeq r s β₀ α₁ γ 0) = 1 ∧
      v 0 (polySeq r s β₀ α₁ γ 1) = -deltaSeq r s 0 ∧
      ∀ n ≥ 2, v 0 (polySeq r s β₀ α₁ γ n) = 0 := by
  refine ⟨?_, ?_, fun n hn ↦ ?_⟩
  · rw [polySeq_zero_eq_derivPolySeq_zero]; exact hv.apply_self 0
  · rw [polySeq_succ_eq_derivPolySeq_sub, map_sub, map_smul, smul_eq_mul,
      hv.apply_ne (by decide), hv.apply_self 0, deltaSeq_add_two]; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 2 = (k + 1) + 1 by ring, polySeq_succ_eq_derivPolySeq_sub, map_sub, map_smul,
      smul_eq_mul, hv.apply_ne (by omega), hv.apply_ne (by omega), mul_zero, sub_self]

/-- Action of `v 1` on `polySeq`:
`⟨v 1, P 0⟩ = 0`, `⟨v 1, P 1⟩ = 1`, `⟨v 1, P 2⟩ = -2 δ₁`, and `⟨v 1, P n⟩ = 0` for `n ≥ 3`. -/
theorem derivDual_one_apply_polySeq {r s β₀ α₁ γ : K} {v : ℕ → (K[X] →ₗ[K] K)}
    (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v) :
    v 1 (polySeq r s β₀ α₁ γ 0) = 0 ∧
      v 1 (polySeq r s β₀ α₁ γ 1) = 1 ∧
      v 1 (polySeq r s β₀ α₁ γ 2) = -(2 * deltaSeq r s 1) ∧
      ∀ n ≥ 3, v 1 (polySeq r s β₀ α₁ γ n) = 0 := by
  refine ⟨?_, ?_, ?_, fun n hn ↦ ?_⟩
  · rw [polySeq_zero_eq_derivPolySeq_zero]; exact hv.apply_ne (by decide)
  · rw [polySeq_succ_eq_derivPolySeq_sub, map_sub, map_smul, smul_eq_mul,
      hv.apply_self 1, hv.apply_ne (by decide)]; ring
  · rw [show (2 : ℕ) = 1 + 1 by rfl, polySeq_succ_eq_derivPolySeq_sub, map_sub, map_smul,
      smul_eq_mul, hv.apply_ne (by decide), hv.apply_self 1, deltaSeq_add_two]
    norm_num; ring
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show k + 3 = (k + 2) + 1 by ring, polySeq_succ_eq_derivPolySeq_sub, map_sub, map_smul,
      smul_eq_mul, hv.apply_ne (by omega), hv.apply_ne (by omega), mul_zero, sub_self]

/-- First dual-interconnection relation: `v 0 = u 0 - δ₀ • u 1`. -/
theorem derivDual_zero_eq {r s β₀ α₁ γ : K} {u v : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u)
    (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v) :
    v 0 = u 0 - deltaSeq r s 0 • u 1 := by
  obtain ⟨h0, h1, hge⟩ := derivDual_zero_apply_polySeq hv
  have hexp := eq_sum_isDualSeq_of_forall_ge (isMonicDegSeq_polySeq r s β₀ α₁ γ) hu hge
  rw [hexp, Finset.sum_range_succ, Finset.sum_range_one, h0, h1, one_smul, neg_smul,
    ← sub_eq_add_neg]

/-- Canonical dual-sequence form of `derivDual_zero_eq`. -/
theorem derivDualSeq_zero_eq (r s β₀ α₁ γ : K) :
    derivDualSeq r s β₀ α₁ γ 0 =
      dualSeq r s β₀ α₁ γ 0 - deltaSeq r s 0 • dualSeq r s β₀ α₁ γ 1 :=
  derivDual_zero_eq (isDualSeq_dualSeq r s β₀ α₁ γ) (isDualSeq_derivDualSeq r s β₀ α₁ γ)

/-- Second dual-interconnection relation: `v 1 = u 1 - (2 * δ₁) • u 2`. -/
theorem derivDual_one_eq {r s β₀ α₁ γ : K} {u v : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u)
    (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v) :
    v 1 = u 1 - (2 * deltaSeq r s 1) • u 2 := by
  obtain ⟨h0, h1, h2, hge⟩ := derivDual_one_apply_polySeq hv
  have hexp := eq_sum_isDualSeq_of_forall_ge (isMonicDegSeq_polySeq r s β₀ α₁ γ) hu hge
  rw [hexp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, h2, zero_smul, zero_add, one_smul, neg_smul, ← sub_eq_add_neg]

/-- Canonical dual-sequence form of `derivDual_one_eq`. -/
theorem derivDualSeq_one_eq (r s β₀ α₁ γ : K) :
    derivDualSeq r s β₀ α₁ γ 1 =
      dualSeq r s β₀ α₁ γ 1 - (2 * deltaSeq r s 1) • dualSeq r s β₀ α₁ γ 2 :=
  derivDual_one_eq (isDualSeq_dualSeq r s β₀ α₁ γ) (isDualSeq_derivDualSeq r s β₀ α₁ γ)

/-- Matrix relation linking the derivative dual pair `![v 0, v 1]` and `![u 0, u 1]`:
`![v 0, v 1] = matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u 0, u 1]`. -/
theorem derivDualVec_eq_matMulFunctional_phiMatrix {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    {u v : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u)
    (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v) :
    ![v 0, v 1] = matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u 0, u 1] := by
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · simp only [Matrix.cons_val_zero, matMulFunctional_two_zero, phiMatrix_zero_zero,
      phiMatrix_zero_one, leftMulFunctional_one, leftMulFunctional_neg_left,
      leftMulFunctional_C, ← sub_eq_add_neg]
    exact derivDual_zero_eq hu hv
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, matMulFunctional_two_one,
      phiMatrix_one_zero, phiMatrix_one_one, leftMulFunctional_mul, leftMulFunctional_neg_left,
      leftMulFunctional_C, leftMulFunctional_add_left, leftMulFunctional_one]
    have hv1 := derivDual_one_eq hu hv
    have hu2 := two_mul_gamma_smul_dual_two hu
    have hcoeff : 2 * deltaSeq r s 1 = (deltaSeq r s 1 / γ) * (2 * γ) := by field_simp [hγ]
    rw [hv1, hcoeff, ← smul_smul, hu2, smul_sub, smul_smul]
    abel

/-- Canonical dual-sequence form of `derivDualVec_eq_matMulFunctional_phiMatrix`. -/
theorem derivDualSeqVec_eq_matMulFunctional_phiMatrix (r s β₀ α₁ γ : K) (hγ : γ ≠ 0) :
    ![derivDualSeq r s β₀ α₁ γ 0, derivDualSeq r s β₀ α₁ γ 1] =
      matMulFunctional (phiMatrix r s β₀ α₁ γ)
        ![dualSeq r s β₀ α₁ γ 0, dualSeq r s β₀ α₁ γ 1] :=
  derivDualVec_eq_matMulFunctional_phiMatrix hγ
    (isDualSeq_dualSeq r s β₀ α₁ γ) (isDualSeq_derivDualSeq r s β₀ α₁ γ)

/-- Matrix differential equation `(Φ U)' + Ψ U = 0` satisfied by any sequence `u` dual to
`polySeq r s β₀ α₁ γ` whenever `γ ≠ 0`. -/
theorem matrix_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    (fun i : Fin 2 ↦
      distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u 0, u 1] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ) ![u 0, u 1] i) = 0 := by
  have hv := isDualSeq_derivDualSeq r s β₀ α₁ γ
  have hvec := derivDualVec_eq_matMulFunctional_phiMatrix hγ hu hv
  refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · have h0 := congrFun hvec 0
    simp only [Matrix.cons_val_zero] at h0
    rw [← h0, distributionalDeriv_isDualSeq_derivPolySeq hu hv 0, CharP.cast_eq_zero, zero_add,
      one_smul, matMulFunctional_two_zero, psiMatrix_zero_zero, psiMatrix_zero_one,
      leftMulFunctional_zero, leftMulFunctional_one]
    simp
  · have h1 := congrFun hvec 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rw [← h1, distributionalDeriv_isDualSeq_derivPolySeq hu hv 1]
    have hu2 := two_mul_gamma_smul_dual_two hu
    have hmul : (((1 : ℕ) : K) + 1) • u 2 = γ⁻¹ • ((2 * γ) • u 2) := by
      rw [smul_smul]; congr 1; field_simp [hγ]; ring
    rw [hmul, hu2, smul_sub, smul_smul, matMulFunctional_two_one, psiMatrix_one_zero,
      psiMatrix_one_one, leftMulFunctional_mul, leftMulFunctional_neg_left, leftMulFunctional_C,
      leftMulFunctional_C, show γ⁻¹ * α₁ = α₁ / γ by ring]
    simp only [Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    abel

/-- Componentwise form of `matrix_diff_eq`. -/
theorem matrix_diff_eq_apply {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) (i : Fin 2) :
    distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u 0, u 1] i) +
      matMulFunctional (psiMatrix β₀ α₁ γ) ![u 0, u 1] i = 0 :=
  congrFun (matrix_diff_eq hγ hu) i

/-- Canonical dual-sequence corollary of `matrix_diff_eq`. -/
theorem matrix_diff_eq_dualSeq (r s β₀ α₁ γ : K) (hγ : γ ≠ 0) :
    (fun i : Fin 2 ↦
      distributionalDeriv
          (matMulFunctional (phiMatrix r s β₀ α₁ γ)
            ![dualSeq r s β₀ α₁ γ 0, dualSeq r s β₀ α₁ γ 1] i) +
        matMulFunctional (psiMatrix β₀ α₁ γ)
          ![dualSeq r s β₀ α₁ γ 0, dualSeq r s β₀ α₁ γ 1] i) = 0 :=
  matrix_diff_eq hγ (isDualSeq_dualSeq r s β₀ α₁ γ)

/-- Second-row intermediate differential identity for any dual sequence of `polySeq`. -/
theorem second_row_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    (deltaSeq r s 1 * α₁ + γ) • distributionalDeriv (u 1) - α₁ • u 1 =
      deltaSeq r s 1 • distributionalDeriv (leftMulFunctional (X - C β₀) (u 0)) -
        leftMulFunctional (X - C β₀) (u 0) :=
  second_row_diff_eq_of_matrix_diff_eq hγ (matrix_diff_eq hγ hu)

/-- First-row intermediate differential identity for any dual sequence of `polySeq`. -/
theorem first_row_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    deltaSeq r s 0 • distributionalDeriv (u 1) - u 1 = distributionalDeriv (u 0) :=
  first_row_diff_eq_of_matrix_diff_eq (matrix_diff_eq hγ hu)

/-- System 1 relation for any dual sequence of `polySeq`: `η • u 1 = (φ u 0)' + ϱ u 0`. -/
theorem system1_relation {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    etaParam r α₁ γ • u 1 =
      distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (u 0)) +
        leftMulFunctional (varrhoPoly r s β₀) (u 0) :=
  system1_relation_of_matrix_diff_eq hγ (matrix_diff_eq hγ hu)

/-- Explicit form of System 1 relation solving for `u 1` when `η ≠ 0`. -/
theorem system1_relation_explicit {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hη : etaParam r α₁ γ ≠ 0)
    {u : ℕ → (K[X] →ₗ[K] K)} (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    u 1 =
      (etaParam r α₁ γ)⁻¹ •
        (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (u 0)) +
          leftMulFunctional (varrhoPoly r s β₀) (u 0)) := by
  rw [← system1_relation hγ hu, smul_smul, inv_mul_cancel₀ hη, one_smul]

/-- System 1 second-order equation for any dual sequence of `polySeq`:
`(φ u 0)'' + (ϑ u 0)' + χ u 0 = 0` when `δ₀ ≠ 0`. -/
theorem system1_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 ≠ 0)
    {u : ℕ → (K[X] →ₗ[K] K)} (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (u 0))) +
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (u 0)) +
      leftMulFunctional (chiPoly β₀) (u 0) = 0 :=
  system1_diff_eq_of_matrix_diff_eq hγ hδ₀ (matrix_diff_eq hγ hu)

/-- Canonical dual-sequence corollary for System 1 (`η ≠ 0`, `δ₀ ≠ 0`). -/
theorem system1_dualSeq (r s β₀ α₁ γ : K) (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 ≠ 0) :
    (distributionalDeriv
        (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (dualSeq r s β₀ α₁ γ 0))) +
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (dualSeq r s β₀ α₁ γ 0)) +
      leftMulFunctional (chiPoly β₀) (dualSeq r s β₀ α₁ γ 0) = 0) ∧
    etaParam r α₁ γ • dualSeq r s β₀ α₁ γ 1 =
      distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (dualSeq r s β₀ α₁ γ 0)) +
        leftMulFunctional (varrhoPoly r s β₀) (dualSeq r s β₀ α₁ γ 0) :=
  ⟨system1_diff_eq hγ hδ₀ (isDualSeq_dualSeq r s β₀ α₁ γ),
    system1_relation hγ (isDualSeq_dualSeq r s β₀ α₁ γ)⟩

/-- System 2 relation for any dual sequence of `polySeq`: `u 1 = -(u 0)'` when `δ₀ = 0`. -/
theorem system2_relation {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 = 0)
    {u : ℕ → (K[X] →ₗ[K] K)} (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    u 1 = -distributionalDeriv (u 0) :=
  system2_relation_of_matrix_diff_eq hδ₀ (matrix_diff_eq hγ hu)

/-- Intermediate System 2 identity for any dual sequence of `polySeq`. -/
theorem system2_aux_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 = 0)
    {u : ℕ → (K[X] →ₗ[K] K)} (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    etaParam r α₁ γ • distributionalDeriv (u 1) + α₁ • u 1 =
      (2 * r) • distributionalDeriv (leftMulFunctional (X - C β₀) (u 0)) +
        leftMulFunctional (X - C β₀) (u 0) :=
  system2_aux_eq_of_matrix_diff_eq hγ hδ₀ (matrix_diff_eq hγ hu)

/-- System 2 second-order equation for any dual sequence of `polySeq`:
`η • (u 0)'' - (ϑ u 0)' - χ u 0 = 0` when `δ₀ = 0`. -/
theorem system2_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 = 0)
    {u : ℕ → (K[X] →ₗ[K] K)} (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    etaParam r α₁ γ • distributionalDeriv (distributionalDeriv (u 0)) -
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (u 0)) -
      leftMulFunctional (chiPoly β₀) (u 0) = 0 :=
  system2_diff_eq_of_matrix_diff_eq hγ hδ₀ (matrix_diff_eq hγ hu)

/-- Explicit form of System 2 second-order equation when `η ≠ 0` and `δ₀ = 0`. -/
theorem system2_diff_eq_explicit {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hη : etaParam r α₁ γ ≠ 0)
    (hδ₀ : deltaSeq r s 0 = 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    distributionalDeriv (distributionalDeriv (u 0)) =
      (etaParam r α₁ γ)⁻¹ •
        (distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (u 0)) +
          leftMulFunctional (chiPoly β₀) (u 0)) := by
  have h := sub_eq_iff_eq_add.mp (sub_eq_zero.mp (system2_diff_eq hγ hδ₀ hu))
  rw [add_comm] at h
  have h' := congrArg (fun L ↦ (etaParam r α₁ γ)⁻¹ • L) h
  rw [smul_smul, inv_mul_cancel₀ hη, one_smul] at h'
  exact h'

/-- Canonical dual-sequence corollary for System 2 (`η ≠ 0`, `δ₀ = 0`). -/
theorem system2_dualSeq (r s β₀ α₁ γ : K) (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 = 0) :
    (etaParam r α₁ γ • distributionalDeriv (distributionalDeriv (dualSeq r s β₀ α₁ γ 0)) -
      distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (dualSeq r s β₀ α₁ γ 0)) -
      leftMulFunctional (chiPoly β₀) (dualSeq r s β₀ α₁ γ 0) = 0) ∧
    dualSeq r s β₀ α₁ γ 1 = -distributionalDeriv (dualSeq r s β₀ α₁ γ 0) :=
  ⟨system2_diff_eq hγ hδ₀ (isDualSeq_dualSeq r s β₀ α₁ γ),
    system2_relation hγ hδ₀ (isDualSeq_dualSeq r s β₀ α₁ γ)⟩

/-- System 3 first-order equation for any dual sequence of `polySeq`:
`σ (u 0)' + τ u 0 = 0` when `η = 0`. -/
theorem system3_diff_eq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hη : etaParam r α₁ γ = 0)
    {u : ℕ → (K[X] →ₗ[K] K)} (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv (u 0)) +
      leftMulFunctional (tauPoly r s β₀) (u 0) = 0 :=
  system3_diff_eq_of_matrix_diff_eq hγ hη (matrix_diff_eq hγ hu)

/-- System 3 relation for any dual sequence of `polySeq`: `δ₀ • (u 1)' - u 1 = (u 0)'`. -/
theorem system3_relation {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    deltaSeq r s 0 • distributionalDeriv (u 1) - u 1 = distributionalDeriv (u 0) :=
  system3_relation_of_matrix_diff_eq (matrix_diff_eq hγ hu)

/-- Explicit form of System 3 relation solving for `(u 1)'` when `δ₀ ≠ 0`. -/
theorem system3_relation_explicit {r s β₀ α₁ γ : K} (hγ : γ ≠ 0) (hδ₀ : deltaSeq r s 0 ≠ 0)
    {u : ℕ → (K[X] →ₗ[K] K)} (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    distributionalDeriv (u 1) =
      (deltaSeq r s 0)⁻¹ • (distributionalDeriv (u 0) + u 1) := by
  have h' : deltaSeq r s 0 • distributionalDeriv (u 1) = distributionalDeriv (u 0) + u 1 :=
    sub_eq_iff_eq_add.mp (system3_relation hγ hu)
  have h'' := congrArg (fun L ↦ (deltaSeq r s 0)⁻¹ • L) h'
  rw [smul_smul, inv_mul_cancel₀ hδ₀, one_smul] at h''
  exact h''

/-- Canonical dual-sequence corollary for System 3 (`η = 0`, `δ₀ ≠ 0`). -/
theorem system3_dualSeq (r s β₀ α₁ γ : K) (hγ : γ ≠ 0) (hη : etaParam r α₁ γ = 0) :
    (leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv (dualSeq r s β₀ α₁ γ 0)) +
      leftMulFunctional (tauPoly r s β₀) (dualSeq r s β₀ α₁ γ 0) = 0) ∧
    deltaSeq r s 0 • distributionalDeriv (dualSeq r s β₀ α₁ γ 1) - dualSeq r s β₀ α₁ γ 1 =
      distributionalDeriv (dualSeq r s β₀ α₁ γ 0) :=
  ⟨system3_diff_eq hγ hη (isDualSeq_dualSeq r s β₀ α₁ γ),
    system3_relation hγ (isDualSeq_dualSeq r s β₀ α₁ γ)⟩

/-- Three-case classification for any dual sequence `u` of `polySeq r s β₀ α₁ γ`. -/
theorem functional_systems_of_isDualSeq {r s β₀ α₁ γ : K} (hγ : γ ≠ 0)
    (hdet : (phiMatrix r s β₀ α₁ γ).det ≠ 0) {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) :
    (etaParam r α₁ γ ≠ 0 ∧ deltaSeq r s 0 ≠ 0 ∧
      (distributionalDeriv
          (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (u 0))) +
        distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (u 0)) +
        leftMulFunctional (chiPoly β₀) (u 0) = 0 ∧
      etaParam r α₁ γ • u 1 =
        distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (u 0)) +
        leftMulFunctional (varrhoPoly r s β₀) (u 0))) ∨
    (etaParam r α₁ γ ≠ 0 ∧ deltaSeq r s 0 = 0 ∧
      (etaParam r α₁ γ • distributionalDeriv (distributionalDeriv (u 0)) -
        distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (u 0)) -
        leftMulFunctional (chiPoly β₀) (u 0) = 0 ∧
      u 1 = -distributionalDeriv (u 0))) ∨
    (etaParam r α₁ γ = 0 ∧ deltaSeq r s 0 ≠ 0 ∧
      (leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv (u 0)) +
        leftMulFunctional (tauPoly r s β₀) (u 0) = 0 ∧
      deltaSeq r s 0 • distributionalDeriv (u 1) - u 1 = distributionalDeriv (u 0))) :=
  functional_systems_of_matrix_diff_eq hγ hdet (matrix_diff_eq hγ hu)

end CharZeroTheory

/-! ### 5. Concrete Non-Vacuity Witnesses over `ℚ` -/

section Witnesses

private theorem gammaCoeff_rat_ne_zero_of_bounds {r s α₁ γ : ℚ}
    (heven : ∀ m : ℕ, (r - s) ^ 2 * r * (m : ℚ) + γ ≠ 0)
    (hodd : ∀ m : ℕ, -(r + s) ^ 2 * r * (m : ℚ) - ((r + s) ^ 2 + 2 * α₁) * r + γ ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → gammaCoeff r s α₁ γ k ≠ 0 := by
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [gammaCoeff_succ]
  refine mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) ?_
  rcases Nat.even_or_odd m with hm | hm
  · have he : epsSign (K := ℚ) m = 1 := by rw [epsSign_def]; exact hm.neg_one_pow
    rw [he]
    convert heven m using 1
    ring
  · have ho : epsSign (K := ℚ) m = -1 := by rw [epsSign_def]; exact hm.neg_one_pow
    rw [ho]
    convert hodd m using 1
    ring

private theorem witness_core_rat {r s β₀ α₁ γ : ℚ} (hγ : γ ≠ 0)
    (hdet : etaParam r α₁ γ ≠ 0 ∨ deltaSeq r s 0 ≠ 0)
    (heven : ∀ m : ℕ, (r - s) ^ 2 * r * (m : ℚ) + γ ≠ 0)
    (hodd : ∀ m : ℕ, -(r + s) ^ 2 * r * (m : ℚ) - ((r + s) ^ 2 + 2 * α₁) * r + γ ≠ 0) :
    (phiMatrix r s β₀ α₁ γ).det ≠ 0 ∧ (psiMatrix β₀ α₁ γ).det ≠ 0 ∧
      IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![dualSeq r s β₀ α₁ γ 0, dualSeq r s β₀ α₁ γ 1] ∧
      (∀ i : Fin 2,
        distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ)
          ![dualSeq r s β₀ α₁ γ 0, dualSeq r s β₀ α₁ γ 1] i) +
          matMulFunctional (psiMatrix β₀ α₁ γ)
            ![dualSeq r s β₀ α₁ γ 0, dualSeq r s β₀ α₁ γ 1] i = 0) :=
  ⟨(det_phiMatrix_ne_zero_iff hγ).mpr hdet, det_psiMatrix_ne_zero hγ,
    isDOrthogonal_polySeq (gammaCoeff_rat_ne_zero_of_bounds heven hodd),
    fun i ↦ congrFun (matrix_diff_eq_dualSeq r s β₀ α₁ γ hγ) i⟩

/-- Non-vacuity witness for System 1 (`r = 0, s = -1, β₀ = 2, α₁ = 3, γ = 1` over `ℚ`),
verifying 2-orthogonality, nonsingularity of `Φ` and `Ψ`, the matrix differential equation, and
both equations of System 1. -/
theorem system1_witness_rat :
    let r : ℚ := 0
    let s : ℚ := -1
    let β₀ : ℚ := 2
    let α₁ : ℚ := 3
    let γ : ℚ := 1
    let u := dualSeq r s β₀ α₁ γ
    etaParam r α₁ γ ≠ 0 ∧ deltaSeq r s 0 ≠ 0 ∧
      (phiMatrix r s β₀ α₁ γ).det ≠ 0 ∧ (psiMatrix β₀ α₁ γ).det ≠ 0 ∧
      IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![u 0, u 1] ∧
      (∀ i : Fin 2,
        distributionalDeriv (matMulFunctional (phiMatrix r s β₀ α₁ γ) ![u 0, u 1] i) +
          matMulFunctional (psiMatrix β₀ α₁ γ) ![u 0, u 1] i = 0) ∧
      (distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (u 0))) +
        distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (u 0)) +
        leftMulFunctional (chiPoly β₀) (u 0) = 0) ∧
      etaParam r α₁ γ • u 1 =
        distributionalDeriv (leftMulFunctional (phiPoly r s β₀ α₁ γ) (u 0)) +
          leftMulFunctional (varrhoPoly r s β₀) (u 0) := by
  intro r s β₀ α₁ γ u
  have hγ : γ ≠ 0 := by norm_num [γ]
  have hη : etaParam r α₁ γ ≠ 0 := by norm_num [etaParam, r, α₁, γ]
  have hδ₀ : deltaSeq r s 0 ≠ 0 := by norm_num [deltaSeq_zero, r, s]
  have hc := witness_core_rat (r := r) (s := s) (β₀ := β₀) (α₁ := α₁) (γ := γ)
    hγ (Or.inl hη) (fun m ↦ by dsimp [r, s, γ]; norm_num)
    (fun m ↦ by dsimp [r, s, α₁, γ]; norm_num)
  have hsys := system1_dualSeq r s β₀ α₁ γ hγ hδ₀
  exact ⟨hη, hδ₀, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hsys.1, hsys.2⟩

/-- Non-vacuity witness for System 2 (`r = 0, s = 0, β₀ = 0, α₁ = 2, γ = 1` over `ℚ`),
verifying 2-orthogonality, nonsingularity of `Φ` and `Ψ`, the matrix differential equation, and
the System 2 equations. -/
theorem system2_witness_rat :
    let r : ℚ := 0
    let s : ℚ := 0
    let β₀ : ℚ := 0
    let α₁ : ℚ := 2
    let γ : ℚ := 1
    let u := dualSeq r s β₀ α₁ γ
    etaParam r α₁ γ ≠ 0 ∧ deltaSeq r s 0 = 0 ∧
      IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![u 0, u 1] ∧
      (phiMatrix r s β₀ α₁ γ).det ≠ 0 ∧ (psiMatrix β₀ α₁ γ).det ≠ 0 ∧
      (etaParam r α₁ γ • distributionalDeriv (distributionalDeriv (u 0)) -
        distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) (u 0)) -
        leftMulFunctional (chiPoly β₀) (u 0) = 0) ∧
      u 1 = -distributionalDeriv (u 0) ∧
      etaParam r α₁ γ • distributionalDeriv (u 1) + α₁ • u 1 =
        (2 * r) • distributionalDeriv (leftMulFunctional (X - C β₀) (u 0)) +
          leftMulFunctional (X - C β₀) (u 0) := by
  intro r s β₀ α₁ γ u
  have hγ : γ ≠ 0 := by norm_num [γ]
  have hη : etaParam r α₁ γ ≠ 0 := by norm_num [etaParam, r, α₁, γ]
  have hδ₀ : deltaSeq r s 0 = 0 := by norm_num [deltaSeq_zero, r, s]
  have hc := witness_core_rat (r := r) (s := s) (β₀ := β₀) (α₁ := α₁) (γ := γ)
    hγ (Or.inl hη) (fun m ↦ by dsimp [r, s, γ]; norm_num)
    (fun m ↦ by dsimp [r, s, α₁, γ]; norm_num)
  have hsys := system2_dualSeq r s β₀ α₁ γ hγ hδ₀
  exact ⟨hη, hδ₀, hc.2.2.1, hc.1, hc.2.1, hsys.1, hsys.2,
    system2_aux_eq hγ hδ₀ (isDualSeq_dualSeq r s β₀ α₁ γ)⟩

/-- Non-vacuity witness for System 3 with `δ₁ ≠ 0` (`r = 1, s = 0, β₀ = 1, α₁ = 1, γ = 2` over
`ℚ`), verifying 2-orthogonality, nonsingularity of `Φ` and `Ψ`, and both equations of System 3. -/
theorem system3_laguerre_witness_rat :
    let r : ℚ := 1
    let s : ℚ := 0
    let β₀ : ℚ := 1
    let α₁ : ℚ := 1
    let γ : ℚ := 2
    let u := dualSeq r s β₀ α₁ γ
    etaParam r α₁ γ = 0 ∧ deltaSeq r s 0 ≠ 0 ∧ deltaSeq r s 1 ≠ 0 ∧
      IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![u 0, u 1] ∧
      (phiMatrix r s β₀ α₁ γ).det ≠ 0 ∧ (psiMatrix β₀ α₁ γ).det ≠ 0 ∧
      (leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv (u 0)) +
        leftMulFunctional (tauPoly r s β₀) (u 0) = 0) ∧
      deltaSeq r s 0 • distributionalDeriv (u 1) - u 1 = distributionalDeriv (u 0) := by
  intro r s β₀ α₁ γ u
  have hγ : γ ≠ 0 := by norm_num [γ]
  have hη : etaParam r α₁ γ = 0 := by norm_num [etaParam, r, α₁, γ]
  have hδ₀ : deltaSeq r s 0 ≠ 0 := by norm_num [deltaSeq_zero, r, s]
  have hδ₁ : deltaSeq r s 1 ≠ 0 := by norm_num [deltaSeq_one, r, s]
  have hc := witness_core_rat (r := r) (s := s) (β₀ := β₀) (α₁ := α₁) (γ := γ)
    hγ (Or.inr hδ₀) (fun m ↦ ne_of_gt (by dsimp [r, s, γ]; positivity))
    (fun m ↦ ne_of_lt (by dsimp [r, s, α₁, γ]; norm_num; linarith))
  have hsys := system3_dualSeq r s β₀ α₁ γ hγ hη
  exact ⟨hη, hδ₀, hδ₁, hc.2.2.1, hc.1, hc.2.1, hsys.1, hsys.2⟩

/-- Non-vacuity witness for System 3 with `δ₁ = 0` (`r = 1, s = 1, β₀ = 0, α₁ = 1/2, γ = 1` over
`ℚ`), verifying 2-orthogonality, nonsingularity of `Φ` and `Ψ`, and both equations of System 3. -/
theorem system3_hermite_witness_rat :
    let r : ℚ := 1
    let s : ℚ := 1
    let β₀ : ℚ := 0
    let α₁ : ℚ := 1 / 2
    let γ : ℚ := 1
    let u := dualSeq r s β₀ α₁ γ
    etaParam r α₁ γ = 0 ∧ deltaSeq r s 0 ≠ 0 ∧ deltaSeq r s 1 = 0 ∧
      (phiMatrix r s β₀ α₁ γ).det ≠ 0 ∧ IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![u 0, u 1] ∧
      (psiMatrix β₀ α₁ γ).det ≠ 0 ∧
      (leftMulFunctional (sigmaPoly r s β₀ α₁) (distributionalDeriv (u 0)) +
        leftMulFunctional (tauPoly r s β₀) (u 0) = 0) ∧
      deltaSeq r s 0 • distributionalDeriv (u 1) - u 1 = distributionalDeriv (u 0) := by
  intro r s β₀ α₁ γ u
  have hγ : γ ≠ 0 := by norm_num [γ]
  have hη : etaParam r α₁ γ = 0 := by norm_num [etaParam, r, α₁, γ]
  have hδ₀ : deltaSeq r s 0 ≠ 0 := by norm_num [deltaSeq_zero, r, s]
  have hδ₁ : deltaSeq r s 1 = 0 := by norm_num [deltaSeq_one, r, s]
  have hc := witness_core_rat (r := r) (s := s) (β₀ := β₀) (α₁ := α₁) (γ := γ)
    hγ (Or.inr hδ₀) (fun m ↦ by dsimp [r, s, γ]; norm_num)
    (fun m ↦ ne_of_lt (by dsimp [r, s, α₁, γ]; norm_num; linarith))
  have hsys := system3_dualSeq r s β₀ α₁ γ hγ hη
  exact ⟨hη, hδ₀, hδ₁, hc.1, hc.2.2.1, hc.2.1, hsys.1, hsys.2⟩

end Witnesses

end Papers.arxiv_2212_11949

end
