module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.Covariance
public import Papers.arxiv_2211_03385.Precision

import TauCeti.Analysis.Matrix.Frobenius

/-!
# Anisotropic Rate Renormalization and Kronecker Inverse Limit

This module formalizes the anisotropic rate matrices `V_n = diag(1 - ρ_n, 1, …, 1)` (`\label{MatV}`)
and `W_n = (V_n^{1/2} P_n⁻¹) ⊗ (V_n^{1/2} P_n⁻¹)` (`\label{MatW}`), the normalized Kronecker
inverse limit `W_n B_n⁻¹ → H*` (`\label{LimWB}`), convergence in probability of the renormalized
empirical Gram matrix `V_n^{1/2} P_n⁻¹ (S_{n, n-1} / n) (P_n⁻¹)ᵀ V_n^{1/2} → H`
(`\label{CvgSnRenorm}`), the multivariate OLS estimator `\widehat{θ}_n` (`\label{Intro_OLSMulti}`),
its algebraic error decomposition (`\label{EstErr}`), and consistency in probability
`‖\widehat{θ}_n - θ_n‖ → 0` (`\label{Thm_Consist}`) and `\widehat{θ}_n → θ` (`\label{ConsistOLS}`)
from Sections 2.2 and 3.3 of Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality
in a class of nearly unstable processes* (`arXiv:2211.03385v2`).

## Main declarations

* `arRateDiag`, `arRateDiagSqrt`, `arRateDiagSqrtInv`, `arKroneckerRate`: anisotropic diagonal
  rate matrix `V_n` (`\label{MatV}`), square root `V_n^{1/2}`, inverse square root `V_n^{-1/2}`,
  and Kronecker normalization `W_n` (`\label{MatW}`).
* `arKroneckerLimitDiag`, `arKroneckerRateInvLimit`,
  `tendsto_arKroneckerRate_mul_inv_varKroneckerSub`,
  `unvec_smul_arKroneckerRateInvLimit_mulVec`: asymptotic limit `H*` (`\label{LimWB}`) and
  identification `unvec(σ² H* e_{p²}) = H` (`\label{CvgSnRenorm}`).
* `arRenormGramComplex`, `arRenormGramReal`,
  `tendsto_measureReal_arRenormGramComplex_horizon`,
  `tendsto_measureReal_arRenormGramComplex`, `tendsto_measureReal_arRenormGramReal`:
  convergence in probability of the renormalized empirical Gram matrix (`\label{CvgSnRenorm}`).
* `arOlsCrossVec`, `arOlsEst`, `arOlsEst_sub_eq_of_isUnit`,
  `tendsto_measureReal_not_isUnit_arRenormGramComplex`,
  `tendsto_measureReal_norm_arOlsEst_sub`, `tendsto_measureReal_norm_arOlsEst_sub_limit`:
  multivariate OLS estimator (`\label{Intro_OLSMulti}`), estimation error identity
  (`\label{EstErr}`), and consistency theorems (`\label{Thm_Consist}`, `\label{ConsistOLS}`).

## Source correspondence

* Section 1 (`\label{Intro_OLSMulti}`): `arOlsCrossVec`, `arOlsEst`.
* Section 2.2 (`\label{MatV}`, `\label{MatW}`, `\label{Thm_Consist}`, `\label{ConsistOLS}`):
  `arRateDiag`, `arRateDiagSqrt`, `arRateDiagSqrtInv`, `arKroneckerRate`,
  `tendsto_measureReal_norm_arOlsEst_sub`, `tendsto_measureReal_norm_arOlsEst_sub_limit`.
* Section 3.3 (`\label{LimWB}` eq. `(3.23)`, `\label{CvgSnRenorm}` eq. `(3.24)`):
  `arKroneckerLimitDiag`, `arKroneckerRateInvLimit`,
  `tendsto_arKroneckerRate_mul_inv_varKroneckerSub`, `arRenormGramComplex`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2211_03385

/-! ### 1. Anisotropic Rate Matrices `V_n` and `W_n` (`\label{MatV}`, `\label{MatW}`) -/

section RateMatrices

/-- Anisotropic diagonal rate matrix `V_n = diag(r, 1, …, 1)` (`\label{MatV}`) with `r = 1 - ρ_n`.
-/
def arRateDiag {p : ℕ} [NeZero p] (r : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal fun i : Fin p ↦ if i = 0 then r else 1

/-- Definitional expansion of `arRateDiag`. -/
theorem arRateDiag_def {p : ℕ} [NeZero p] (r : ℝ) :
    arRateDiag (p := p) r = Matrix.diagonal fun i : Fin p ↦ if i = 0 then r else 1 := by rfl

/-- Square root `V_n^{1/2} = diag(√r, 1, …, 1)` of `arRateDiag r`. -/
noncomputable def arRateDiagSqrt {p : ℕ} [NeZero p] (r : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal fun i : Fin p ↦ if i = 0 then Real.sqrt r else 1

/-- Definitional expansion of `arRateDiagSqrt`. -/
theorem arRateDiagSqrt_def {p : ℕ} [NeZero p] (r : ℝ) :
    arRateDiagSqrt (p := p) r =
      Matrix.diagonal fun i : Fin p ↦ if i = 0 then Real.sqrt r else 1 := by rfl

/-- Inverse square root `V_n^{-1/2} = diag((√r)⁻¹, 1, …, 1)` of `arRateDiag r`. -/
noncomputable def arRateDiagSqrtInv {p : ℕ} [NeZero p] (r : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal fun i : Fin p ↦ if i = 0 then (Real.sqrt r)⁻¹ else 1

/-- Definitional expansion of `arRateDiagSqrtInv`. -/
theorem arRateDiagSqrtInv_def {p : ℕ} [NeZero p] (r : ℝ) :
    arRateDiagSqrtInv (p := p) r =
      Matrix.diagonal fun i : Fin p ↦ if i = 0 then (Real.sqrt r)⁻¹ else 1 := by rfl

theorem arRateDiagSqrt_mul_self {p : ℕ} [NeZero p] {r : ℝ} (hr : 0 ≤ r) :
    arRateDiagSqrt (p := p) r * arRateDiagSqrt r = arRateDiag r := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi; simp [arRateDiagSqrt, arRateDiag, Real.mul_self_sqrt hr]
    · simp [arRateDiagSqrt, arRateDiag, hi]
  · simp [arRateDiagSqrt, arRateDiag, hij]

theorem arRateDiagSqrt_mul_inv {p : ℕ} [NeZero p] {r : ℝ} (hr : 0 < r) :
    arRateDiagSqrt (p := p) r * arRateDiagSqrtInv r = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      simp [arRateDiagSqrt, arRateDiagSqrtInv,
        mul_inv_cancel₀ (Real.sqrt_pos.mpr hr).ne']
    · simp [arRateDiagSqrt, arRateDiagSqrtInv, hi]
  · simp [arRateDiagSqrt, arRateDiagSqrtInv, hij]

theorem arRateDiagSqrtInv_mul_self {p : ℕ} [NeZero p] {r : ℝ} (hr : 0 < r) :
    arRateDiagSqrtInv (p := p) r * arRateDiagSqrt r = 1 := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = 0
    · subst hi
      simp [arRateDiagSqrt, arRateDiagSqrtInv,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne']
    · simp [arRateDiagSqrt, arRateDiagSqrtInv, hi]
  · simp [arRateDiagSqrt, arRateDiagSqrtInv, hij]

theorem isUnit_arRateDiagSqrt {p : ℕ} [NeZero p] {r : ℝ} (hr : 0 < r) :
    IsUnit (arRateDiagSqrt (p := p) r) :=
  ⟨⟨arRateDiagSqrt r, arRateDiagSqrtInv r, arRateDiagSqrt_mul_inv hr,
    arRateDiagSqrtInv_mul_self hr⟩, rfl⟩

theorem frobenius_norm_arRateDiagSqrt_le {p : ℕ} [NeZero p] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ‖arRateDiagSqrt (p := p) r‖ ≤ Real.sqrt p := by
  rw [arRateDiagSqrt, frobenius_norm_diagonal, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt ?_
  calc
    (∑ i : Fin p, ‖if i = 0 then Real.sqrt r else 1‖ ^ 2)
        ≤ ∑ _i : Fin p, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          by_cases hi : i = 0
          · subst hi
            simp [Real.norm_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr0, hr1]
          · simp [hi]
    _ = (p : ℝ) := by simp

/-- Kronecker rate matrix `W_n = (V_n^{1/2} P_n⁻¹) ⊗ (V_n^{1/2} P_n⁻¹)` (`\label{MatW}`). -/
noncomputable def arKroneckerRate {p : ℕ} [NeZero p] (r : ℝ)
    (P_n : Matrix (Fin p) (Fin p) ℂ) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ :=
  let R := (arRateDiagSqrt r).map Complex.ofReal * P_n⁻¹
  R ⊗ₖ R

theorem arKroneckerRate_def {p : ℕ} [NeZero p] (r : ℝ) (P_n : Matrix (Fin p) (Fin p) ℂ) :
    arKroneckerRate r P_n =
      ((arRateDiagSqrt r).map Complex.ofReal * P_n⁻¹) ⊗ₖ
        ((arRateDiagSqrt r).map Complex.ofReal * P_n⁻¹) := by
  rfl

end RateMatrices

/-! ### 2. Normalized Kronecker Inverse Limit `H*` (`\label{LimWB}`, `\label{CvgSnRenorm}`) -/

section KroneckerRateLimit

/-- Limit block-diagonal factor `diag(K_p / 2, Δ₂, …, Δ_p)` appearing in `H*` (`\label{LimWB}`).
-/
noncomputable def arKroneckerLimitDiag {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ :=
  Matrix.diagonal fun ij : Fin p × Fin p ↦
    if ij.1 = 0 ∧ ij.2 = 0 then (1 / 2 : ℂ)
    else if ij.1 = 0 ∨ ij.2 = 0 then 0
    else (1 - lam ij.1 * lam ij.2)⁻¹

/-- Asymptotic Kronecker rate limit `H* = diag(K_p / 2, Δ₂, …, Δ_p) (P⁻¹ ⊗ P⁻¹)` (`\label{LimWB}`).
-/
noncomputable def arKroneckerRateInvLimit {p : ℕ} [NeZero p] (lam : Fin p → ℂ) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ :=
  arKroneckerLimitDiag lam * ((arEigenMatrix lam)⁻¹ ⊗ₖ (arEigenMatrix lam)⁻¹)

/-- Algebraic identification `unvec(σ² H* e_{p²}) = H` (`\label{CvgSnRenorm}`, eq. `(3.24)`). -/
theorem unvec_smul_arKroneckerRateInvLimit_mulVec {p : ℕ} [NeZero p]
    (lam : Fin p → ℂ) (σSq : ℝ) :
    unvec ((σSq : ℂ) • (arKroneckerRateInvLimit lam).mulVec (arProjFirst p ℂ).vec) =
      arPrecisionComplex lam σSq := by
  ext i j
  rw [unvec_apply, Pi.smul_apply, smul_eq_mul, arKroneckerRateInvLimit, arKroneckerLimitDiag,
    Matrix.mulVec, dotProduct]
  have hdiag_row :
      (∑ kl : Fin p × Fin p,
        ((Matrix.diagonal fun ij : Fin p × Fin p ↦
            if ij.1 = 0 ∧ ij.2 = 0 then (1 / 2 : ℂ)
            else if ij.1 = 0 ∨ ij.2 = 0 then 0
            else (1 - lam ij.1 * lam ij.2)⁻¹) *
          ((arEigenMatrix lam)⁻¹ ⊗ₖ (arEigenMatrix lam)⁻¹)) (j, i) kl *
          (arProjFirst p ℂ).vec kl) =
      (if j = 0 ∧ i = 0 then (1 / 2 : ℂ)
       else if j = 0 ∨ i = 0 then 0
       else (1 - lam j * lam i)⁻¹) *
        ∑ kl : Fin p × Fin p,
          ((arEigenMatrix lam)⁻¹ ⊗ₖ (arEigenMatrix lam)⁻¹) (j, i) kl *
            (arProjFirst p ℂ).vec kl := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (j, i)]
    · simp
    · intro ab _ hab; simp [hab.symm]
    · intro hji; exact absurd (Finset.mem_univ _) hji
  rw [hdiag_row]
  have hrow : (∑ kl : Fin p × Fin p,
      ((arEigenMatrix lam)⁻¹ ⊗ₖ (arEigenMatrix lam)⁻¹) (j, i) kl *
        (arProjFirst p ℂ).vec kl) =
      (arEigenMatrix lam)⁻¹ j 0 * (arEigenMatrix lam)⁻¹ i 0 := by
    rw [Finset.sum_eq_single ((0 : Fin p), (0 : Fin p))]
    · simp [arProjFirst_apply]
    · intro kl _ hkl
      have h0 : (arProjFirst p ℂ).vec kl = 0 := by
        simp only [Matrix.vec, arProjFirst_apply, ite_eq_right_iff]
        intro h1
        exact False.elim (hkl (Prod.ext h1.2 h1.1))
      rw [h0, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrow]
  simp only [arPrecisionComplex_def, Matrix.smul_apply, smul_eq_mul]
  congr 1
  by_cases hi : i = 0 <;> by_cases hj : j = 0
  · subst hi; subst hj
    simp only [and_self, ↓reduceIte, arPrecisionStdComplex_apply_zero_zero, sq]
    ring
  · simp [hi, hj]
  · simp [hi, hj]
  · simp only [hi, hj, and_self, or_self, ↓reduceIte,
      arPrecisionStdComplex_apply_of_ne_of_ne lam hi hj]
    ring

private lemma arKroneckerRate_mul_inv_varKroneckerSub_eq {p : ℕ} [NeZero p]
    {r : ℝ} {P_n : Matrix (Fin p) (Fin p) ℂ} (hP : IsUnit P_n) {μ : Fin p → ℂ}
    (hne : ∀ i j : Fin p, 1 - μ i * μ j ≠ 0) :
    arKroneckerRate r P_n *
        (varKroneckerSub (P_n * Matrix.diagonal μ * P_n⁻¹))⁻¹ =
      (Matrix.diagonal fun ij : Fin p × Fin p ↦
        (((arRateDiagSqrt r).map Complex.ofReal) ij.1 ij.1 *
          ((arRateDiagSqrt r).map Complex.ofReal) ij.2 ij.2) / (1 - μ ij.1 * μ ij.2)) *
        (P_n⁻¹ ⊗ₖ P_n⁻¹) := by
  have hunit : IsUnit P_n.det := (Matrix.isUnit_iff_isUnit_det P_n).mp hP
  have hPinvP : (P_n⁻¹ ⊗ₖ P_n⁻¹) * (P_n ⊗ₖ P_n) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul P_n hunit, Matrix.one_kronecker_one]
  let Dinv : Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ :=
    Matrix.diagonal fun ij : Fin p × Fin p ↦ (1 - μ ij.1 * μ ij.2)⁻¹
  let D : Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ :=
    Matrix.diagonal fun ij : Fin p × Fin p ↦ 1 - μ ij.1 * μ ij.2
  have hDDinv : D * Dinv = 1 := by
    ext ij kl
    by_cases h : ij = kl
    · subst h; simp [D, Dinv, mul_inv_cancel₀ (hne ij.1 ij.2)]
    · simp [D, Dinv, h]
  have hDinvD : Dinv * D = 1 := by
    ext ij kl
    by_cases h : ij = kl
    · subst h; simp [D, Dinv, inv_mul_cancel₀ (hne ij.1 ij.2)]
    · simp [D, Dinv, h]
  have hB_inv : (varKroneckerSub (P_n * Matrix.diagonal μ * P_n⁻¹))⁻¹ =
      (P_n ⊗ₖ P_n) * Dinv * (P_n⁻¹ ⊗ₖ P_n⁻¹) := by
    have hPPinv : (P_n ⊗ₖ P_n) * (P_n⁻¹ ⊗ₖ P_n⁻¹) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv P_n hunit, Matrix.one_kronecker_one]
    have hB_eq : varKroneckerSub (P_n * Matrix.diagonal μ * P_n⁻¹) =
        (P_n ⊗ₖ P_n) * D * (P_n⁻¹ ⊗ₖ P_n⁻¹) := by
      have hD_sub : D = (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ) -
          (Matrix.diagonal μ ⊗ₖ Matrix.diagonal μ) := by
        ext ij kl
        by_cases h : ij = kl
        · subst h; simp [D]
        · dsimp only [D]
          rw [Matrix.diagonal_apply_ne _ h, Matrix.sub_apply, Matrix.one_apply_ne h,
            Matrix.kroneckerMap_apply, zero_sub]
          have hor : ij.1 ≠ kl.1 ∨ ij.2 ≠ kl.2 := by
            by_contra hnot; push Not at hnot; exact h (Prod.ext hnot.1 hnot.2)
          rcases hor with h1 | h2
          · rw [Matrix.diagonal_apply_ne _ h1, zero_mul, neg_zero]
          · rw [Matrix.diagonal_apply_ne _ h2, mul_zero, neg_zero]
      rw [varKroneckerSub_def, hD_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPPinv,
        Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    rw [hB_eq]
    refine Matrix.inv_eq_right_inv ?_
    calc
      ((P_n ⊗ₖ P_n) * D * (P_n⁻¹ ⊗ₖ P_n⁻¹)) * ((P_n ⊗ₖ P_n) * Dinv * (P_n⁻¹ ⊗ₖ P_n⁻¹))
        = (P_n ⊗ₖ P_n) * (D * ((P_n⁻¹ ⊗ₖ P_n⁻¹) * (P_n ⊗ₖ P_n)) * Dinv) * (P_n⁻¹ ⊗ₖ P_n⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPinvP, Matrix.mul_one, hDDinv, Matrix.mul_one, hPPinv]
  let Vc : Matrix (Fin p) (Fin p) ℂ := (arRateDiagSqrt r).map Complex.ofReal
  have hW_fac : arKroneckerRate r P_n = (Vc ⊗ₖ Vc) * (P_n⁻¹ ⊗ₖ P_n⁻¹) := by
    rw [arKroneckerRate_def, Matrix.mul_kronecker_mul]
  rw [hW_fac, hB_inv]
  calc
    (Vc ⊗ₖ Vc) * (P_n⁻¹ ⊗ₖ P_n⁻¹) * ((P_n ⊗ₖ P_n) * Dinv * (P_n⁻¹ ⊗ₖ P_n⁻¹))
      = (Vc ⊗ₖ Vc) * ((P_n⁻¹ ⊗ₖ P_n⁻¹) * (P_n ⊗ₖ P_n)) * Dinv * (P_n⁻¹ ⊗ₖ P_n⁻¹) := by
          simp only [Matrix.mul_assoc]
    _ = ((Vc ⊗ₖ Vc) * Dinv) * (P_n⁻¹ ⊗ₖ P_n⁻¹) := by rw [hPinvP, Matrix.mul_one]
    _ = (Matrix.diagonal fun ij : Fin p × Fin p ↦
          (Vc ij.1 ij.1 * Vc ij.2 ij.2) / (1 - μ ij.1 * μ ij.2)) * (P_n⁻¹ ⊗ₖ P_n⁻¹) := by
          congr 1
          ext ij kl
          by_cases h : ij = kl
          · subst h
            simp only [Matrix.mul_apply, Dinv, Matrix.diagonal_apply, mul_ite, mul_zero]
            rw [Finset.sum_eq_single ij]
            · simp [div_eq_mul_inv]
            · intro ab _ hab; simp [hab]
            · intro hij; exact (hij (Finset.mem_univ ij)).elim
          · simp only [Matrix.mul_apply, Dinv, Matrix.diagonal_apply, mul_ite, mul_zero]
            rw [Finset.sum_eq_single kl]
            · simp only [↓reduceIte, h, Matrix.kroneckerMap_apply, Vc, arRateDiagSqrt,
                Matrix.map_apply]
              have hor : ij.1 ≠ kl.1 ∨ ij.2 ≠ kl.2 := by
                by_contra hnot; push Not at hnot; exact h (Prod.ext hnot.1 hnot.2)
              rcases hor with h1 | h2
              · simp [h1]
              · simp [h2]
            · intro ab _ hab; simp [hab]
            · intro hkl; exact (hkl (Finset.mem_univ kl)).elim

/-- **Normalized Kronecker inverse convergence** (`\label{LimWB}`, eq. `(3.23)`): under `(H₁)`,
`(H₂₁)`, and `(H₃)`, `W_n B_n⁻¹ → H*` in `Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ`. -/
theorem tendsto_arKroneckerRate_mul_inv_varKroneckerSub {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v) :
    Tendsto (fun n : ℕ ↦
        arKroneckerRate (1 - realSpectralRadius (arCompanion (θSeq n)))
          (arEigenMatrix (arEigenBranch θSeq lam n)) *
        (varKroneckerSub ((arCompanion (θSeq n)).map Complex.ofReal))⁻¹)
      atTop (𝓝 (arKroneckerRateInvLimit lam)) := by
  have hH1' := isHypH1_iff.mp hH1
  have hH21' := isHypH21_iff.mp hH21
  have hH3' := isHypH3_iff.mp hH3
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun n ↦ arCompanion (θSeq n)
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (A n)
  let μ : ℕ → Fin p → ℂ := fun n ↦ arEigenBranch θSeq lam n
  obtain ⟨n₁, hn₁, _, _, _, _, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  obtain ⟨n₂, hn₂, hbranch21⟩ := exists_arEigenBranch_of_isHypH21 hH1 hH21 hH3
  have hρ_tendsto : Tendsto ρ atTop (𝓝 1) := hH3.tendsto_realSpectralRadius
  have h1ρ_tendsto : Tendsto (fun n ↦ 1 - ρ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_tendsto
  have hsqrt_tendsto : Tendsto (fun n ↦ Real.sqrt (1 - ρ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp h1ρ_tendsto
  have hdiag_tendsto : Tendsto (fun n : ℕ ↦
      Matrix.diagonal fun ij : Fin p × Fin p ↦
        (((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal) ij.1 ij.1 *
          ((arRateDiagSqrt (1 - ρ n)).map Complex.ofReal) ij.2 ij.2) /
          (1 - μ n ij.1 * μ n ij.2))
      atTop (𝓝 (arKroneckerLimitDiag lam)) := by
    refine tendsto_pi_nhds.mpr fun ij ↦ tendsto_pi_nhds.mpr fun kl ↦ ?_
    by_cases hkl : ij = kl
    · subst hkl
      simp only [Matrix.diagonal_apply_eq, arKroneckerLimitDiag]
      by_cases hi : ij.1 = 0 <;> by_cases hj : ij.2 = 0
      · simp only [hi, hj, and_self, ↓reduceIte, arRateDiagSqrt, Matrix.map_apply,
          Matrix.diagonal_apply_eq]
        have hev : (fun n : ℕ ↦
            ((Real.sqrt (1 - ρ n) : ℂ) * (Real.sqrt (1 - ρ n) : ℂ)) /
              (1 - μ n 0 * μ n 0)) =ᶠ[atTop]
            fun n : ℕ ↦ ((1 + ρ n : ℝ) : ℂ)⁻¹ := by
          filter_upwards [eventually_gt_atTop (max n₁ n₂), eventually_ge_atTop 1] with n hn hn1
          have hρ_lt : ρ n < 1 := hH3'.2.1 n hn1
          have hρ_nonneg : 0 ≤ ρ n := realSpectralRadius_nonneg _
          have hμ0 := (hbranch21 n ((le_max_right n₁ n₂).trans_lt hn)).1
          have hlam0_sq : lam 0 ^ 2 = 1 := by
            rcases hH21'.1 with h | h <;> simp [h]
          have hden : 1 - μ n 0 * μ n 0 = ((1 - ρ n) * (1 + ρ n) : ℝ) := by
            dsimp only [μ, ρ]
            rw [hμ0]
            have : (lam 0 * (realSpectralRadius (A n) : ℂ)) *
                (lam 0 * (realSpectralRadius (A n) : ℂ)) =
                lam 0 ^ 2 * (realSpectralRadius (A n) : ℂ) ^ 2 := by ring
            rw [this, hlam0_sq, one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_one,
              ← Complex.ofReal_sub]
            congr 1; ring
          have hnum : (Real.sqrt (1 - ρ n) : ℂ) * (Real.sqrt (1 - ρ n) : ℂ) =
              ((1 - ρ n : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
          have h1ρ_ne : ((1 - ρ n : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (sub_pos.mpr hρ_lt).ne'
          rw [hnum, hden, Complex.ofReal_mul, div_mul_eq_div_div, div_self h1ρ_ne, one_div]
        have hlim_c : Tendsto (fun n : ℕ ↦ ((1 + ρ n : ℝ) : ℂ)⁻¹) atTop (𝓝 (1 / 2 : ℂ)) := by
          have h1 : Tendsto (fun n : ℕ ↦ ((1 + ρ n : ℝ) : ℂ)) atTop (𝓝 (2 : ℂ)) := by
            have hr := (tendsto_const_nhds (x := (1 : ℝ))).add hρ_tendsto
            rw [show (1 : ℝ) + 1 = 2 by norm_num] at hr
            have hcomp := (Complex.continuous_ofReal.tendsto 2).comp hr
            simpa [Function.comp_def, Complex.ofReal_add, Complex.ofReal_one] using hcomp
          simpa [one_div] using h1.inv₀ (by norm_num)
        exact hlim_c.congr' hev.symm
      · simp only [hi, hj, and_false, ↓reduceIte, arRateDiagSqrt, Matrix.map_apply,
          Matrix.diagonal_apply_eq]
        have hden_ne : 1 - lam 0 * lam ij.2 ≠ 0 := by
          intro h0
          have h1 : lam 0 * lam ij.2 = 1 := sub_eq_zero.mp (by linear_combination -h0)
          have hn : ‖lam 0‖ * ‖lam ij.2‖ = 1 := by rw [← norm_mul, h1, norm_one]
          rw [hH1'.2.2.2.2.2, one_mul] at hn
          exact (hH21'.2 ij.2 hj).ne hn
        have hnum_t : Tendsto (fun n : ℕ ↦ (Real.sqrt (1 - ρ n) : ℂ) * 1) atTop (𝓝 0) := by
          have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hsqrt_tendsto
          simpa [Function.comp_def, Complex.ofReal_zero] using hcomp
        have hden_t : Tendsto (fun n : ℕ ↦ 1 - μ n 0 * μ n ij.2) atTop
            (𝓝 (1 - lam 0 * lam ij.2)) :=
          tendsto_const_nhds.sub
            ((tendsto_arEigenBranch hH1 0).mul (tendsto_arEigenBranch hH1 ij.2))
        convert hnum_t.div hden_t hden_ne using 1
        simp
      · simp only [hi, hj, or_true, ↓reduceIte, arRateDiagSqrt, Matrix.map_apply,
          Matrix.diagonal_apply_eq]
        have hden_ne : 1 - lam ij.1 * lam 0 ≠ 0 := by
          intro h0
          have h1 : lam ij.1 * lam 0 = 1 := sub_eq_zero.mp (by linear_combination -h0)
          have hn : ‖lam ij.1‖ * ‖lam 0‖ = 1 := by rw [← norm_mul, h1, norm_one]
          rw [hH1'.2.2.2.2.2, mul_one] at hn
          exact (hH21'.2 ij.1 hi).ne hn
        have hnum_t : Tendsto (fun n : ℕ ↦ (1 : ℂ) * (Real.sqrt (1 - ρ n) : ℂ)) atTop (𝓝 0) := by
          have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hsqrt_tendsto
          simpa [Function.comp_def, Complex.ofReal_zero] using hcomp
        have hden_t : Tendsto (fun n : ℕ ↦ 1 - μ n ij.1 * μ n 0) atTop
            (𝓝 (1 - lam ij.1 * lam 0)) :=
          tendsto_const_nhds.sub
            ((tendsto_arEigenBranch hH1 ij.1).mul (tendsto_arEigenBranch hH1 0))
        convert hnum_t.div hden_t hden_ne using 1
        simp
      · simp only [hi, hj, and_self, or_self, ↓reduceIte, arRateDiagSqrt, Matrix.map_apply,
          Matrix.diagonal_apply_eq, one_mul, Complex.ofReal_one]
        have hden_ne : 1 - lam ij.1 * lam ij.2 ≠ 0 := by
          intro h0
          have h1 : lam ij.1 * lam ij.2 = 1 := sub_eq_zero.mp (by linear_combination -h0)
          have hn : ‖lam ij.1‖ * ‖lam ij.2‖ = 1 := by rw [← norm_mul, h1, norm_one]
          have hli := hH21'.2 ij.1 hi
          have hlj := hH21'.2 ij.2 hj
          nlinarith [norm_nonneg (lam ij.1), norm_nonneg (lam ij.2)]
        have hden_t : Tendsto (fun n : ℕ ↦ 1 - μ n ij.1 * μ n ij.2) atTop
            (𝓝 (1 - lam ij.1 * lam ij.2)) :=
          tendsto_const_nhds.sub
            ((tendsto_arEigenBranch hH1 ij.1).mul (tendsto_arEigenBranch hH1 ij.2))
        convert (tendsto_const_nhds (x := (1 : ℂ))).div hden_t hden_ne using 1
        simp [one_div]
    · simp [arKroneckerLimitDiag, hkl]
  have hPinv_kron : Tendsto (fun n : ℕ ↦
      (arEigenMatrix (μ n))⁻¹ ⊗ₖ (arEigenMatrix (μ n))⁻¹) atTop
      (𝓝 ((arEigenMatrix lam)⁻¹ ⊗ₖ (arEigenMatrix lam)⁻¹)) := by
    refine tendsto_pi_nhds.mpr fun ij ↦ tendsto_pi_nhds.mpr fun kl ↦ ?_
    have hinv := tendsto_arEigenMatrix_arEigenBranch_inv hH1
    have h1 := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hinv) ij.1)) kl.1
    have h2 := (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hinv) ij.2)) kl.2
    rw [Matrix.kroneckerMap_apply]
    exact h1.mul h2
  refine (hdiag_tendsto.mul hPinv_kron).congr' ?_
  filter_upwards [eventually_gt_atTop n₁] with n hn
  obtain ⟨hinj, hbounds, _, hdiag_n, _, _, _, _⟩ := hdiag_all n hn
  have hP_unit : IsUnit (arEigenMatrix (μ n)) :=
    isUnit_arEigenMatrix hinj (fun j ↦ norm_pos_iff.mp (hbounds j).1)
  have hne_prod : ∀ i j : Fin p, 1 - μ n i * μ n j ≠ 0 := by
    intro i j h0
    have h1 : μ n i * μ n j = 1 := sub_eq_zero.mp (by linear_combination -h0)
    have hnorm : ‖μ n i‖ * ‖μ n j‖ = 1 := by rw [← norm_mul, h1, norm_one]
    have hli := (hbounds i).2
    have hlj := (hbounds j).2
    nlinarith [norm_nonneg (μ n i), norm_nonneg (μ n j)]
  symm
  rw [show (A n).map Complex.ofReal =
      arEigenMatrix (μ n) * Matrix.diagonal (μ n) * (arEigenMatrix (μ n))⁻¹ from hdiag_n]
  exact arKroneckerRate_mul_inv_varKroneckerSub_eq hP_unit hne_prod

end KroneckerRateLimit

/-! ### 3. Renormalized Empirical Gram Convergence (`\label{CvgSnRenorm}`, eq. `(3.24)`) -/

section RenormGramConvergence

/-- Partial pre-terminal empirical Gram matrix
`S_{n, m-1}(ω) = ∑_{k=0}^{m-1} Φ_{n, k}(ω) Φ_{n, k}(ω)ᵀ` up to horizon `m`. -/
def varEmpCovHorizon {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ k ∈ Finset.range m,
    Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (varStateArray A Φ₀ ε n k ω)

/-- Definitional expansion of `varEmpCovHorizon`. -/
theorem varEmpCovHorizon_def {p : ℕ} [NeZero p] {Ω : Type*} (A : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    varEmpCovHorizon A Φ₀ ε n m ω =
      ∑ k ∈ Finset.range m,
        Matrix.vecMulVec (varStateArray A Φ₀ ε n k ω) (varStateArray A Φ₀ ε n k ω) := by rfl

theorem varEmpCovHorizon_self {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) :
    varEmpCovHorizon A Φ₀ ε n n ω = varEmpCovPre A Φ₀ ε n ω := by
  rw [varEmpCovHorizon_def, varEmpCovPre_def]

/-- Renormalized complex empirical Gram matrix
`V_n^{1/2} P_n⁻¹ (S_{n, m-1} / m) (P_n⁻¹)ᵀ V_n^{1/2}` (`\label{CvgSnRenorm}`). -/
noncomputable def arRenormGramComplex {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℂ :=
  let R := (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
    (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹
  R * ((m : ℝ)⁻¹ • varEmpCovHorizon (fun k ↦ arCompanion (θSeq k)) Φ₀ ε n m ω).map Complex.ofReal *
    Rᵀ

/-- Definitional expansion of `arRenormGramComplex`. -/
theorem arRenormGramComplex_def {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    arRenormGramComplex θSeq lam Φ₀ ε n m ω =
      let R := (arRateDiagSqrt (1 - realSpectralRadius (arCompanion (θSeq n)))).map Complex.ofReal *
        (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹
      R *
        ((m : ℝ)⁻¹ • varEmpCovHorizon (fun k ↦ arCompanion (θSeq k)) Φ₀ ε n m ω).map
          Complex.ofReal *
        Rᵀ := by rfl

/-- Real projection of `arRenormGramComplex` (used when `A` has purely real spectrum). -/
noncomputable def arRenormGramReal {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    Matrix (Fin p) (Fin p) ℝ :=
  (arRenormGramComplex θSeq lam Φ₀ ε n m ω).map Complex.re

/-- Definitional expansion of `arRenormGramReal`. -/
theorem arRenormGramReal_def {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) (n m : ℕ) (ω : Ω) :
    arRenormGramReal θSeq lam Φ₀ ε n m ω =
      (arRenormGramComplex θSeq lam Φ₀ ε n m ω).map Complex.re := by rfl

/-- Horizon isolation remainder `Φ_{n, 0} Φ_{n, 0}ᵀ - Φ_{n, m} Φ_{n, m}ᵀ`. -/
def varIsolTermHorizon {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n m : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω) -
    Matrix.vecMulVec (varStateArray A Φ₀ ε n m ω) (varStateArray A Φ₀ ε n m ω)

/-- Definitional expansion of `varIsolTermHorizon`. -/
theorem varIsolTermHorizon_def {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n m : ℕ) (ω : Ω) :
    varIsolTermHorizon A Φ₀ ε n m ω =
      Matrix.vecMulVec (Φ₀ n ω) (Φ₀ n ω) -
        Matrix.vecMulVec (varStateArray A Φ₀ ε n m ω) (varStateArray A Φ₀ ε n m ω) := by rfl

/-- Horizon martingale remainder `∑_{k=1}^m Φ_{n, k-1} E_kᵀ`. -/
def varMartTermHorizon {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n m : ℕ) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    Matrix.vecMulVec (varStateArray A Φ₀ ε n (k - 1) ω) (arNoiseVec p ε k ω)

/-- Definitional expansion of `varMartTermHorizon`. -/
theorem varMartTermHorizon_def {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n m : ℕ) (ω : Ω) :
    varMartTermHorizon A Φ₀ ε n m ω =
      ∑ k ∈ Finset.Icc 1 m,
        Matrix.vecMulVec (varStateArray A Φ₀ ε n (k - 1) ω) (arNoiseVec p ε k ω) := by rfl

private lemma varStateArray_const_row {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    (n m k : ℕ) (ω : Ω) :
    varStateArray (fun _ ↦ A n) (fun _ ↦ Φ₀ n) ε m k ω = varStateArray A Φ₀ ε n k ω := by
  induction k with
  | zero => rw [varStateArray_zero, varStateArray_zero]
  | succ k ih => simp [varStateArray_succ, ih]

private lemma vec_inv_smul_varEmpCovHorizon_eq {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    {n m : ℕ} (hm : 1 ≤ m) (hB : IsUnit (1 - A n ⊗ₖ A n)) (ω : Ω) :
    ((m : ℝ)⁻¹ • varEmpCovHorizon A Φ₀ ε n m ω).vec =
      (1 - A n ⊗ₖ A n)⁻¹.mulVec ((m : ℝ)⁻¹ • varIsolTermHorizon A Φ₀ ε n m ω).vec +
      ((1 - A n ⊗ₖ A n)⁻¹ * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n)).mulVec
        ((m : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n m ω).vec +
      ((1 - A n ⊗ₖ A n)⁻¹ * (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))).mulVec
        ((m : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n m ω)ᵀ.vec +
      (1 - A n ⊗ₖ A n)⁻¹.mulVec ((m : ℝ)⁻¹ • varNoiseCov p ε m ω).vec := by
  let A' : ℕ → Matrix (Fin p) (Fin p) ℝ := fun _ ↦ A n
  let Φ₀' : ℕ → Ω → Fin p → ℝ := fun _ ↦ Φ₀ n
  have hst : ∀ k : ℕ, varStateArray A' Φ₀' ε m k ω = varStateArray A Φ₀ ε n k ω :=
    fun k ↦ varStateArray_const_row A Φ₀ ε n m k ω
  have h1 : varEmpCovPre A' Φ₀' ε m ω = varEmpCovHorizon A Φ₀ ε n m ω := by
    simp only [varEmpCovPre_def, varEmpCovHorizon, hst]
  have h2 : varIsolTerm A' Φ₀' ε m ω = varIsolTermHorizon A Φ₀ ε n m ω := by
    simp only [varIsolTerm_def, varIsolTermHorizon, hst, Φ₀']
  have h3 : varMartTerm A' Φ₀' ε m ω = varMartTermHorizon A Φ₀ ε n m ω := by
    simp only [varMartTerm_def, varMartTermHorizon, hst]
  have hdec := vec_inv_smul_varEmpCovPre_eq A' Φ₀' ε hm hB ω
  simpa only [A', h1, h2, h3] using hdec

private lemma vec_mul_mul_transpose {p : ℕ} {R : Type*} [CommRing R]
    (A S : Matrix (Fin p) (Fin p) R) :
    (A * S * Aᵀ).vec = (A ⊗ₖ A).mulVec S.vec := by
  ext ⟨j, i⟩
  simp only [Matrix.vec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.kronecker_apply, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

theorem vec_arRenormGramComplex_eq {p : ℕ} [NeZero p] {Ω : Type*}
    (θSeq : ℕ → Fin p → ℝ) (lam : Fin p → ℂ)
    (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ) {n m : ℕ} (hm : 1 ≤ m)
    (hB : IsUnit (1 - (arCompanion (θSeq n)).map Complex.ofReal ⊗ₖ
      (arCompanion (θSeq n)).map Complex.ofReal)) (ω : Ω) :
    let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦ arCompanion (θSeq k)
    let r := 1 - realSpectralRadius (A n)
    let M₁ := arKroneckerRate r (arEigenMatrix (arEigenBranch θSeq lam n)) *
      (varKroneckerSub ((A n).map Complex.ofReal))⁻¹
    let M₂ := M₁ * ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (A n).map Complex.ofReal)
    let M₃ := M₁ * ((A n).map Complex.ofReal ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
    (arRenormGramComplex θSeq lam Φ₀ ε n m ω).vec =
      M₁.mulVec (((m : ℝ)⁻¹ • varIsolTermHorizon A Φ₀ ε n m ω).map Complex.ofReal).vec +
      M₂.mulVec (((m : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n m ω).map Complex.ofReal).vec +
      M₃.mulVec (((m : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n m ω)ᵀ.map Complex.ofReal).vec +
      M₁.mulVec (((m : ℝ)⁻¹ • varNoiseCov p ε m ω).map Complex.ofReal).vec := by
  dsimp only [arRenormGramComplex]
  rw [vec_mul_mul_transpose, ← arKroneckerRate_def]
  have hmap_sub : ∀ M : Matrix (Fin p) (Fin p) ℝ,
      (1 - M ⊗ₖ M).map Complex.ofReal = varKroneckerSub (M.map Complex.ofReal) := by
    intro M
    ext ij kl
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
      varKroneckerSub_def, Complex.ofReal_sub, Complex.ofReal_mul]
    split_ifs <;> simp
  have hmap_kron_one_right : ∀ M : Matrix (Fin p) (Fin p) ℝ,
      (M ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ)).map Complex.ofReal =
        M.map Complex.ofReal ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ) := by
    intro M
    ext ij kl
    simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.ofReal_mul]
    split_ifs <;> simp
  have hmap_kron_one_left : ∀ M : Matrix (Fin p) (Fin p) ℝ,
      ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ M).map Complex.ofReal =
        (1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ M.map Complex.ofReal := by
    intro M
    ext ij kl
    simp only [Matrix.map_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Complex.ofReal_mul]
    split_ifs <;> simp
  have hmap_mul : ∀ X Y : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ,
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
    intro X Y
    ext ij kl
    simp [Matrix.map_apply, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hmap_mulVec : ∀ (X : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) (v : Fin p × Fin p → ℝ),
      (fun ij ↦ ((X.mulVec v ij : ℝ) : ℂ)) =
        (X.map Complex.ofReal).mulVec (fun kl ↦ (v kl : ℂ)) := by
    intro X v
    ext ij
    simp [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have hB_real : IsUnit (1 - arCompanion (θSeq n) ⊗ₖ arCompanion (θSeq n)) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hB ⊢
    rw [isUnit_iff_ne_zero] at hB ⊢
    intro hdet0
    apply hB
    rw [← varKroneckerSub_def, ← hmap_sub,
      show (1 - arCompanion (θSeq n) ⊗ₖ arCompanion (θSeq n)).map Complex.ofReal =
        Complex.ofRealHom.mapMatrix (1 - arCompanion (θSeq n) ⊗ₖ arCompanion (θSeq n)) from rfl,
      ← RingHom.map_det, hdet0, map_zero]
  have hdec := vec_inv_smul_varEmpCovHorizon_eq (fun k ↦ arCompanion (θSeq k)) Φ₀ ε hm hB_real ω
  have hBc_inv :
      ((1 - arCompanion (θSeq n) ⊗ₖ arCompanion (θSeq n))⁻¹).map Complex.ofReal =
        (varKroneckerSub ((arCompanion (θSeq n)).map Complex.ofReal))⁻¹ := by
    have hB_det : IsUnit (1 - arCompanion (θSeq n) ⊗ₖ arCompanion (θSeq n)).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hB_real
    refine (Matrix.inv_eq_left_inv ?_).symm
    rw [← hmap_sub, ← hmap_mul, Matrix.nonsing_inv_mul _ hB_det]
    ext ij kl
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hdec_c :
      (((m : ℝ)⁻¹ •
        varEmpCovHorizon (fun k ↦ arCompanion (θSeq k)) Φ₀ ε n m ω).map Complex.ofReal).vec =
      (varKroneckerSub ((arCompanion (θSeq n)).map Complex.ofReal))⁻¹.mulVec
        (((m : ℝ)⁻¹ • varIsolTermHorizon (fun k ↦ arCompanion (θSeq k)) Φ₀ ε n m ω).map
          Complex.ofReal).vec +
      ((varKroneckerSub ((arCompanion (θSeq n)).map Complex.ofReal))⁻¹ *
        ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (arCompanion (θSeq n)).map Complex.ofReal)).mulVec
        (((m : ℝ)⁻¹ • varMartTermHorizon (fun k ↦ arCompanion (θSeq k)) Φ₀ ε n m ω).map
          Complex.ofReal).vec +
      ((varKroneckerSub ((arCompanion (θSeq n)).map Complex.ofReal))⁻¹ *
        ((arCompanion (θSeq n)).map Complex.ofReal ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))).mulVec
        (((m : ℝ)⁻¹ • varMartTermHorizon (fun k ↦ arCompanion (θSeq k)) Φ₀ ε n m ω)ᵀ.map
          Complex.ofReal).vec +
      (varKroneckerSub ((arCompanion (θSeq n)).map Complex.ofReal))⁻¹.mulVec
        (((m : ℝ)⁻¹ • varNoiseCov p ε m ω).map Complex.ofReal).vec := by
    ext ij
    have hij := congrFun hdec ij
    have hij_c := congrArg Complex.ofReal hij
    simp only [Pi.add_apply, Complex.ofReal_add] at hij_c
    rw [congrFun (hmap_mulVec _ _) ij, congrFun (hmap_mulVec _ _) ij,
      congrFun (hmap_mulVec _ _) ij, congrFun (hmap_mulVec _ _) ij,
      hmap_mul, hmap_mul, hBc_inv, hmap_kron_one_left,
      hmap_kron_one_right] at hij_c
    exact hij_c
  rw [hdec_c, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

end RenormGramConvergence

end Papers.arxiv_2211_03385
