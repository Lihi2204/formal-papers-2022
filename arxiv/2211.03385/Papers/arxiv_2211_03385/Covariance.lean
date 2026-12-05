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

public import Papers.arxiv_2211_03385.Autocovariance
public import Papers.arxiv_2211_03385.Companion

import Papers.arxiv_2211_03385.Convergence
import Papers.arxiv_2211_03385.Memory

/-!
# Kronecker Difference Inversion and Empirical Covariance Consistency

This module formalizes the Kronecker difference operator `B_n = I_{p²} - A_n ⊗ A_n`, its
invertibility under stability (`\label{Lem_InvB}`), its renormalized asymptotic limit under
`(H₁)`, `(H₂₁)`, and `(H₃)` (`\label{Lem_RatInvB}`), the normalized stationary covariance limit
`(1 - ρ(A_n)) Γ_n(0) → Γ` (`\label{CvgGam}`), and the consistency in probability of the
renormalized empirical covariance matrix `S_{n, n} / n` (`\label{Prop_Cov}`) from Sections 2.1
and 3.1–3.2 of Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class
of nearly unstable processes* (`arXiv:2211.03385v2`).

## Main declarations

* `unvec`: inverse matrix vectorization operator `vec⁻¹ : (n × m → R) → Matrix m n R`.
* `varKroneckerSub`, `isUnit_varKroneckerSub_of_realSpectralRadius_lt_one`: Kronecker difference
  matrix `B(M) = 1 - M ⊗ₖ M` (`\label{MatB}`) and invertibility for `realSpectralRadius M < 1`
  (`\label{Lem_InvB}`).
* `tendsto_one_sub_smul_inv_varKroneckerSub`: normalized Kronecker inverse limit
  `(1 - ρ(A_n)) • (varKroneckerSub A_n)⁻¹ → (1 / 2) • (A* ⊗ₖ A*)` (`\label{Lem_RatInvB}`).
* `arLimitCov`, `arLimitCov_eq_smul_unvec_kronecker`, `tendsto_one_sub_smul_varAutocov_zero`:
  asymptotic covariance matrix `Γ = (σ² / 2) A* K_p (A*)ᵀ` and stationary covariance limit
  `(1 - ρ(A_n)) • Γ_n(0) → Γ` (`\label{CvgGam}`).
* `tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov`,
  `tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov_sub_varAutocov`: consistency in probability
  of `((1 - ρ(A_n)) / n) • S_{n, n}` (`\label{Prop_Cov}`).

## Source correspondence

* Section 2.1 (`\label{Prop_Cov}`): `arLimitCov`, `arLimitCov_eq_smul_unvec_kronecker`,
  `tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov`,
  `tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov_sub_varAutocov`.
* Section 3.1 (`\label{MatB}`, `\label{Lem_InvB}`, `\label{Lem_RatInvB}`): `varKroneckerSub`,
  `isUnit_varKroneckerSub_of_realSpectralRadius_lt_one`,
  `tendsto_one_sub_smul_inv_varKroneckerSub`.
* Section 3.2 (`\label{CvgGam}`, eq. `(3.22)`): `tendsto_one_sub_smul_varAutocov_zero`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2211_03385

/-! ### 1. Inverse Vectorization and Kronecker Difference Matrix
(`\label{MatB}`, `\label{Lem_InvB}`) -/

section UnvecAndKroneckerSub

/-- Inverse matrix vectorization operator `vec⁻¹ : (n × m → R) → Matrix m n R` sending `v` to
`(i, j) ↦ v (j, i)`, left- and right-inverse to `Matrix.vec`. -/
def unvec {m n R : Type*} (v : n × m → R) : Matrix m n R :=
  Matrix.of fun i j ↦ v (j, i)

/-- Definitional expansion of `unvec`. -/
theorem unvec_def {m n R : Type*} (v : n × m → R) :
    unvec v = Matrix.of fun i j ↦ v (j, i) := by rfl

@[simp, grind =]
theorem unvec_apply {m n R : Type*} (v : n × m → R) (i : m) (j : n) :
    unvec v i j = v (j, i) := by rfl

@[simp, grind =]
theorem unvec_vec {m n R : Type*} (A : Matrix m n R) : unvec A.vec = A := by
  ext i j; rfl

@[simp, grind =]
theorem vec_unvec {m n R : Type*} (v : n × m → R) : (unvec v).vec = v := by
  ext ⟨j, i⟩; rfl

theorem unvec_smul {m n α R : Type*} [SMul α R] (c : α) (v : n × m → R) :
    unvec (c • v) = c • unvec v := by
  ext i j; rfl

/-- Kronecker difference matrix `B(M) = 1 - M ⊗ₖ M` (`\label{MatB}`). -/
def varKroneckerSub {p : ℕ} {R : Type*} [Ring R] (M : Matrix (Fin p) (Fin p) R) :
    Matrix (Fin p × Fin p) (Fin p × Fin p) R :=
  1 - M ⊗ₖ M

/-- Definitional expansion of `varKroneckerSub`. -/
theorem varKroneckerSub_def {p : ℕ} {R : Type*} [Ring R] (M : Matrix (Fin p) (Fin p) R) :
    varKroneckerSub M = 1 - M ⊗ₖ M := by rfl

@[simp, grind =]
theorem varKroneckerSub_apply {p : ℕ} {R : Type*} [Ring R] (M : Matrix (Fin p) (Fin p) R)
    (ij kl : Fin p × Fin p) :
    varKroneckerSub M ij kl =
      (if ij = kl then 1 else 0) - M ij.1 kl.1 * M ij.2 kl.2 := by
  simp [varKroneckerSub_def, Matrix.one_apply, Matrix.kroneckerMap_apply]

@[simp, grind =]
theorem varKroneckerSub_zero (p : ℕ) (R : Type*) [Ring R] :
    varKroneckerSub (0 : Matrix (Fin p) (Fin p) R) = 1 := by
  simp [varKroneckerSub_def]

@[simp, grind =]
theorem map_varKroneckerSub {p : ℕ} {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (M : Matrix (Fin p) (Fin p) R) :
    (varKroneckerSub M).map f = varKroneckerSub (M.map f) := by
  ext ij kl
  simp

@[simp, grind =]
theorem transpose_varKroneckerSub {p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin p) (Fin p) R) :
    (varKroneckerSub M)ᵀ = varKroneckerSub Mᵀ := by
  ext ij kl
  simp [eq_comm]

/-- Action of `varKroneckerSub M` on `X.vec` equals `(X - M * X * Mᵀ).vec`. -/
theorem varKroneckerSub_mulVec_vec {p : ℕ} {R : Type*} [CommRing R]
    (M X : Matrix (Fin p) (Fin p) R) :
    (varKroneckerSub M).mulVec X.vec = (X - M * X * Mᵀ).vec := by
  rw [varKroneckerSub_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.kronecker_mulVec_vec,
    Matrix.vec_sub]

private lemma frobenius_norm_kronecker {p : ℕ} (A B : Matrix (Fin p) (Fin p) ℝ) :
    ‖A ⊗ₖ B‖ = ‖A‖ * ‖B‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hsum :
      (∑ ij : Fin p × Fin p, ∑ kl : Fin p × Fin p, ‖(A ⊗ₖ B) ij kl‖ ^ (2 : ℝ)) =
        (∑ i : Fin p, ∑ k : Fin p, ‖A i k‖ ^ (2 : ℝ)) *
          (∑ j : Fin p, ∑ l : Fin p, ‖B j l‖ ^ (2 : ℝ)) := by
    simp only [Real.rpow_two, Matrix.kronecker_apply, norm_mul, mul_pow, Fintype.sum_prod_type]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    exact (Finset.sum_mul_sum _ _ _ _).symm
  rw [hsum, Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]

private lemma kronecker_pow_self {p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin p) (Fin p) R) (k : ℕ) :
    (M ⊗ₖ M) ^ k = (M ^ k) ⊗ₖ (M ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, ← Matrix.mul_kronecker_mul]

/-- **Invertibility of `B(M) = 1 - M ⊗ₖ M`** (`\label{Lem_InvB}`): whenever
`realSpectralRadius M < 1`,
`varKroneckerSub M` is invertible (`IsUnit (varKroneckerSub M)`). -/
theorem isUnit_varKroneckerSub_of_realSpectralRadius_lt_one {p : ℕ} [NeZero p]
    {M : Matrix (Fin p) (Fin p) ℝ} (hM : realSpectralRadius M < 1) :
    IsUnit (varKroneckerSub M) := by
  obtain ⟨C, _, r, ⟨hr0, hr1⟩, hbound⟩ :=
    exists_frobenius_pow_le_of_realSpectralRadius_lt_one M hM
  let K : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ := M ⊗ₖ M
  have hK_bound (k : ℕ) : ‖K ^ k‖ ≤ C ^ 2 * (r ^ 2) ^ k := by
    calc
      ‖K ^ k‖ = ‖(M ^ k) ⊗ₖ (M ^ k)‖ := by rw [kronecker_pow_self]
      _ = ‖M ^ k‖ * ‖M ^ k‖ := frobenius_norm_kronecker (M ^ k) (M ^ k)
      _ ≤ (C * r ^ k) * (C * r ^ k) :=
          mul_le_mul (hbound k) (hbound k) (norm_nonneg _)
            (mul_nonneg ((norm_nonneg (M ^ 0)).trans (by simpa using hbound 0)) (pow_nonneg hr0 k))
      _ = C ^ 2 * (r ^ 2) ^ k := by ring
  have hs : Summable (fun k : ℕ ↦ K ^ k) :=
    Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (sq_nonneg r) (by nlinarith)).mul_left (C ^ 2)) hK_bound
  have hleft : (1 - K) * (∑' k : ℕ, K ^ k) = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, ← hs.tsum_mul_left K, hs.tsum_eq_zero_add, pow_zero,
      tsum_congr fun k ↦ pow_succ' K k, add_sub_cancel_right]
  have hright : (∑' k : ℕ, K ^ k) * (1 - K) = 1 := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← hs.tsum_mul_right K, hs.tsum_eq_zero_add, pow_zero,
      tsum_congr fun k ↦ pow_succ K k, add_sub_cancel_right]
  exact ⟨⟨varKroneckerSub M, ∑' k : ℕ, K ^ k, hleft, hright⟩, rfl⟩

end UnvecAndKroneckerSub

/-! ### 2. Asymptotic Normalized Kronecker Inverse Limit (`\label{Lem_RatInvB}`) -/

section KroneckerRatioLimit

private lemma varKroneckerSub_conj_diagonal {p : ℕ} {𝕜 : Type*} [Field 𝕜]
    {P : Matrix (Fin p) (Fin p) 𝕜} (hP : IsUnit P) (μ : Fin p → 𝕜) :
    varKroneckerSub (P * Matrix.diagonal μ * P⁻¹) =
      (P ⊗ₖ P) * Matrix.diagonal (fun ij : Fin p × Fin p ↦ 1 - μ ij.1 * μ ij.2) *
        (P⁻¹ ⊗ₖ P⁻¹) := by
  have hunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPPinv : (P ⊗ₖ P) * (P⁻¹ ⊗ₖ P⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv P hunit, Matrix.one_kronecker_one]
  have hdiag_sub :
      (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) 𝕜) -
        (Matrix.diagonal μ ⊗ₖ Matrix.diagonal μ) =
      Matrix.diagonal (fun ij : Fin p × Fin p ↦ 1 - μ ij.1 * μ ij.2) := by
    rw [Matrix.diagonal_kronecker_diagonal]
    ext ij kl
    by_cases h : ij = kl
    · subst h; simp
    · simp [h]
  calc
    varKroneckerSub (P * Matrix.diagonal μ * P⁻¹)
      = 1 - ((P * Matrix.diagonal μ * P⁻¹) ⊗ₖ (P * Matrix.diagonal μ * P⁻¹)) := rfl
    _ = (P ⊗ₖ P) * (1 - (Matrix.diagonal μ ⊗ₖ Matrix.diagonal μ)) * (P⁻¹ ⊗ₖ P⁻¹) := by
        rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hPPinv,
          Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    _ = (P ⊗ₖ P) * Matrix.diagonal (fun ij : Fin p × Fin p ↦ 1 - μ ij.1 * μ ij.2) *
          (P⁻¹ ⊗ₖ P⁻¹) := by
        rw [hdiag_sub]

private lemma inv_varKroneckerSub_conj_diagonal {p : ℕ} {𝕜 : Type*} [Field 𝕜]
    {P : Matrix (Fin p) (Fin p) 𝕜} (hP : IsUnit P) {μ : Fin p → 𝕜}
    (hne : ∀ i j : Fin p, 1 - μ i * μ j ≠ 0) :
    (varKroneckerSub (P * Matrix.diagonal μ * P⁻¹))⁻¹ =
      (P ⊗ₖ P) * Matrix.diagonal (fun ij : Fin p × Fin p ↦ (1 - μ ij.1 * μ ij.2)⁻¹) *
        (P⁻¹ ⊗ₖ P⁻¹) := by
  have hunit : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPPinv : (P ⊗ₖ P) * (P⁻¹ ⊗ₖ P⁻¹) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv P hunit, Matrix.one_kronecker_one]
  have hPinvP : (P⁻¹ ⊗ₖ P⁻¹) * (P ⊗ₖ P) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.nonsing_inv_mul P hunit, Matrix.one_kronecker_one]
  let D : Matrix (Fin p × Fin p) (Fin p × Fin p) 𝕜 :=
    Matrix.diagonal (fun ij : Fin p × Fin p ↦ 1 - μ ij.1 * μ ij.2)
  let Dinv : Matrix (Fin p × Fin p) (Fin p × Fin p) 𝕜 :=
    Matrix.diagonal (fun ij : Fin p × Fin p ↦ (1 - μ ij.1 * μ ij.2)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext ij kl
    by_cases h : ij = kl
    · subst h; simp [D, Dinv, mul_inv_cancel₀ (hne ij.1 ij.2)]
    · simp [D, Dinv, h]
  let Q : Matrix (Fin p × Fin p) (Fin p × Fin p) 𝕜 := (P ⊗ₖ P) * Dinv * (P⁻¹ ⊗ₖ P⁻¹)
  have hBQ : varKroneckerSub (P * Matrix.diagonal μ * P⁻¹) * Q = 1 := by
    rw [varKroneckerSub_conj_diagonal hP μ]
    calc
      ((P ⊗ₖ P) * D * (P⁻¹ ⊗ₖ P⁻¹)) * ((P ⊗ₖ P) * Dinv * (P⁻¹ ⊗ₖ P⁻¹))
        = (P ⊗ₖ P) * (D * ((P⁻¹ ⊗ₖ P⁻¹) * (P ⊗ₖ P)) * Dinv) * (P⁻¹ ⊗ₖ P⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = (P ⊗ₖ P) * (D * Dinv) * (P⁻¹ ⊗ₖ P⁻¹) := by rw [hPinvP, Matrix.mul_one]
      _ = 1 := by rw [hDDinv, Matrix.mul_one, hPPinv]
  exact Matrix.inv_eq_right_inv hBQ

private lemma tendsto_kronecker_of_tendsto {p : ℕ} {R : Type*} [TopologicalSpace R] [Ring R]
    [IsTopologicalRing R] {A B : ℕ → Matrix (Fin p) (Fin p) R}
    {A₀ B₀ : Matrix (Fin p) (Fin p) R}
    (hA : Tendsto A atTop (𝓝 A₀)) (hB : Tendsto B atTop (𝓝 B₀)) :
    Tendsto (fun n ↦ A n ⊗ₖ B n) atTop (𝓝 (A₀ ⊗ₖ B₀)) := by
  refine tendsto_pi_nhds.mpr fun ij ↦ tendsto_pi_nhds.mpr fun kl ↦ ?_
  have h1 : Tendsto (fun n ↦ A n ij.1 kl.1) atTop (𝓝 (A₀ ij.1 kl.1)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hA) ij.1)) kl.1
  have h2 : Tendsto (fun n ↦ B n ij.2 kl.2) atTop (𝓝 (B₀ ij.2 kl.2)) :=
    (tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hB) ij.2)) kl.2
  rw [Matrix.kronecker_apply]
  exact h1.mul h2

private lemma tendsto_diagonal_one_sub_div_one_sub_mul {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v) :
    Tendsto (fun n : ℕ ↦
      Matrix.diagonal (fun ij : Fin p × Fin p ↦
        ((1 - realSpectralRadius (arCompanion (θSeq n)) : ℝ) : ℂ) /
          (1 - arEigenBranch θSeq lam n ij.1 * arEigenBranch θSeq lam n ij.2)))
      atTop (𝓝 ((1 / 2 : ℂ) • (arProjFirst p ℂ ⊗ₖ arProjFirst p ℂ))) := by
  have hH21' := isHypH21_iff.mp hH21
  have hH3' := isHypH3_iff.mp hH3
  obtain ⟨n₀, hn₀, hbranch⟩ := exists_arEigenBranch_of_isHypH21 hH1 hH21 hH3
  have hρ_lim : Tendsto (fun n ↦ realSpectralRadius (arCompanion (θSeq n))) atTop (𝓝 1) :=
    hH3.tendsto_realSpectralRadius
  have hnum_lim :
      Tendsto (fun n ↦ ((1 - realSpectralRadius (arCompanion (θSeq n)) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hreal : Tendsto (fun n ↦ 1 - realSpectralRadius (arCompanion (θSeq n))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hρ_lim
    have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
    simpa [Function.comp_def, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_zero]
      using hcomp
  have hlim_eq :
      (1 / 2 : ℂ) • (arProjFirst p ℂ ⊗ₖ arProjFirst p ℂ) =
        Matrix.diagonal (fun ij : Fin p × Fin p ↦ if ij = (0, 0) then (1 / 2 : ℂ) else 0) := by
    ext ij kl
    by_cases h1 : ij = kl
    · subst h1
      by_cases h0 : ij = (0, 0)
      · subst h0; simp [arProjFirst_apply]
      · have hor : ij.1 ≠ 0 ∨ ij.2 ≠ 0 := by
          by_contra hnot; push Not at hnot; exact h0 (Prod.ext hnot.1 hnot.2)
        rcases hor with hi | hj
        · simp [h0, hi, arProjFirst_apply]
        · simp [h0, hj, arProjFirst_apply]
    · rw [Matrix.diagonal_apply_ne _ h1]
      simp only [one_div, Matrix.smul_apply, kroneckerMap_apply, arProjFirst_apply, mul_ite,
        mul_one, mul_zero, smul_eq_mul]
      split_ifs with h2 h3
      · exfalso; exact h1 (Prod.ext (h3.1.trans h3.2.symm) (h2.1.trans h2.2.symm))
      · rfl
      · rfl
  rw [hlim_eq]
  refine tendsto_pi_nhds.mpr fun ij ↦ tendsto_pi_nhds.mpr fun kl ↦ ?_
  by_cases hkl : ij = kl
  · subst hkl
    simp only [Matrix.diagonal_apply_eq]
    by_cases h0 : ij = (0, 0)
    · subst h0
      simp only [↓reduceIte]
      have hlam0_sq : (lam 0) ^ 2 = 1 := by rcases hH21'.1 with h | h <;> simp [h]
      have hev : ∀ᶠ n in atTop,
          ((1 - realSpectralRadius (arCompanion (θSeq n)) : ℝ) : ℂ) /
            (1 - arEigenBranch θSeq lam n 0 * arEigenBranch θSeq lam n 0) =
          (((1 + realSpectralRadius (arCompanion (θSeq n)))⁻¹ : ℝ) : ℂ) := by
        filter_upwards [eventually_gt_atTop n₀] with n hn
        have hn1 : 1 ≤ n := hn₀.trans hn.le
        have hρ_lt : realSpectralRadius (arCompanion (θSeq n)) < 1 := hH3'.2.1 n hn1
        have hρ_nonneg : 0 ≤ realSpectralRadius (arCompanion (θSeq n)) :=
          realSpectralRadius_nonneg _
        have hμ0 : arEigenBranch θSeq lam n 0 =
            lam 0 * (realSpectralRadius (arCompanion (θSeq n)) : ℂ) := (hbranch n hn).1
        have hprod : arEigenBranch θSeq lam n 0 * arEigenBranch θSeq lam n 0 =
            ((realSpectralRadius (arCompanion (θSeq n)) ^ 2 : ℝ) : ℂ) := by
          rw [hμ0]
          calc
            lam 0 * (realSpectralRadius (arCompanion (θSeq n)) : ℂ) *
                (lam 0 * (realSpectralRadius (arCompanion (θSeq n)) : ℂ))
              = (lam 0) ^ 2 * ((realSpectralRadius (arCompanion (θSeq n)) : ℂ) ^ 2) := by ring
            _ = ((realSpectralRadius (arCompanion (θSeq n)) ^ 2 : ℝ) : ℂ) := by
                rw [hlam0_sq, one_mul, Complex.ofReal_pow]
        rw [hprod, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
        refine congrArg Complex.ofReal ?_
        have h1m : 1 - realSpectralRadius (arCompanion (θSeq n)) ≠ 0 := by linarith
        have h1p : 1 + realSpectralRadius (arCompanion (θSeq n)) ≠ 0 := by linarith
        have hfac : 1 - realSpectralRadius (arCompanion (θSeq n)) ^ 2 =
            (1 - realSpectralRadius (arCompanion (θSeq n))) *
              (1 + realSpectralRadius (arCompanion (θSeq n))) := by ring
        rw [hfac, div_mul_eq_div_div, div_self h1m, one_div]
      have hreal_lim :
          Tendsto (fun n ↦ (1 + realSpectralRadius (arCompanion (θSeq n)))⁻¹)
            atTop (𝓝 ((1 / 2 : ℝ))) := by
        have hsum :
            Tendsto (fun n ↦ 1 + realSpectralRadius (arCompanion (θSeq n))) atTop (𝓝 2) := by
          simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add hρ_lim
        simpa [one_div] using hsum.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
      have hc_lim :
          Tendsto (fun n ↦ (((1 + realSpectralRadius (arCompanion (θSeq n)))⁻¹ : ℝ) : ℂ))
            atTop (𝓝 ((1 / 2 : ℂ))) := by
        have hcomp := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal_lim
        simpa [Function.comp_def, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one,
          one_div] using hcomp
      exact hc_lim.congr' (hev.mono fun _ h ↦ h.symm)
    · simp only [h0, ↓reduceIte]
      have hnorm_lt : ‖lam ij.1 * lam ij.2‖ < 1 := by
        rw [norm_mul]
        have hor : ij.1 ≠ 0 ∨ ij.2 ≠ 0 := by
          by_contra hnot; push Not at hnot; exact h0 (Prod.ext hnot.1 hnot.2)
        rcases hor with hi | hj
        · have h1 : ‖lam ij.1‖ < 1 := hH21'.2 ij.1 hi
          have h2 : ‖lam ij.2‖ ≤ 1 := hH1.norm_lam_le_one ij.2
          calc
            ‖lam ij.1‖ * ‖lam ij.2‖ < 1 * 1 :=
              mul_lt_mul_of_lt_of_le_of_nonneg_of_pos h1 h2 (norm_nonneg _) zero_lt_one
            _ = 1 := mul_one 1
        · have h1 : ‖lam ij.1‖ ≤ 1 := hH1.norm_lam_le_one ij.1
          have h2 : ‖lam ij.2‖ < 1 := hH21'.2 ij.2 hj
          calc
            ‖lam ij.1‖ * ‖lam ij.2‖ < 1 * 1 :=
              mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h1 h2 (norm_nonneg _) zero_lt_one
            _ = 1 := mul_one 1
      have hden_ne : 1 - lam ij.1 * lam ij.2 ≠ 0 := by
        intro heq
        have h1 : ‖lam ij.1 * lam ij.2‖ = 1 := by
          have := sub_eq_zero.mp heq
          rw [← this, norm_one]
        linarith
      have hden_lim :
          Tendsto (fun n ↦ 1 - arEigenBranch θSeq lam n ij.1 * arEigenBranch θSeq lam n ij.2)
            atTop (𝓝 (1 - lam ij.1 * lam ij.2)) :=
        tendsto_const_nhds.sub
          ((tendsto_arEigenBranch hH1 ij.1).mul (tendsto_arEigenBranch hH1 ij.2))
      have hdiv := hnum_lim.div hden_lim hden_ne
      rw [zero_div] at hdiv
      exact hdiv
  · simp [Matrix.diagonal_apply_ne _ hkl]

/-- **Asymptotic normalized Kronecker inverse limit** (`\label{Lem_RatInvB}`): under `IsHypH1`,
`IsHypH21`, and `IsHypH3`,
`(1 - ρ(A_n)) • (varKroneckerSub (arCompanion (θSeq n)))⁻¹ → (1 / 2) • (A* ⊗ₖ A*)`. -/
theorem tendsto_one_sub_smul_inv_varKroneckerSub {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v) :
    Tendsto (fun n : ℕ ↦
      (1 - realSpectralRadius (arCompanion (θSeq n))) •
        (varKroneckerSub (arCompanion (θSeq n)))⁻¹)
      atTop (𝓝 ((1 / 2 : ℝ) • (arRealLimitProj lam ⊗ₖ arRealLimitProj lam))) := by
  have hH1' := isHypH1_iff.mp hH1
  have hH21' := isHypH21_iff.mp hH21
  have hH3' := isHypH3_iff.mp hH3
  obtain ⟨n₀, hn₀, _, _, _, _, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  have him0 : (lam 0).im = 0 := by rcases hH21'.1 with h | h <;> simp [h]
  have hP_lim :
      Tendsto (fun n ↦ arEigenMatrix (arEigenBranch θSeq lam n) ⊗ₖ
        arEigenMatrix (arEigenBranch θSeq lam n))
        atTop (𝓝 (arEigenMatrix lam ⊗ₖ arEigenMatrix lam)) :=
    tendsto_kronecker_of_tendsto
      (tendsto_arEigenMatrix_arEigenBranch hH1) (tendsto_arEigenMatrix_arEigenBranch hH1)
  have hPinv_lim :
      Tendsto (fun n ↦ (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ ⊗ₖ
        (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹)
        atTop (𝓝 ((arEigenMatrix lam)⁻¹ ⊗ₖ (arEigenMatrix lam)⁻¹)) :=
    tendsto_kronecker_of_tendsto
      (tendsto_arEigenMatrix_arEigenBranch_inv hH1) (tendsto_arEigenMatrix_arEigenBranch_inv hH1)
  have hD_lim := tendsto_diagonal_one_sub_div_one_sub_mul hH1 hH21 hH3
  have hprod_lim :
      Tendsto (fun n : ℕ ↦
        (arEigenMatrix (arEigenBranch θSeq lam n) ⊗ₖ arEigenMatrix (arEigenBranch θSeq lam n)) *
          Matrix.diagonal (fun ij : Fin p × Fin p ↦
            ((1 - realSpectralRadius (arCompanion (θSeq n)) : ℝ) : ℂ) /
              (1 - arEigenBranch θSeq lam n ij.1 * arEigenBranch θSeq lam n ij.2)) *
          ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ ⊗ₖ
            (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹))
        atTop (𝓝 ((1 / 2 : ℂ) • (arLimitProj lam ⊗ₖ arLimitProj lam))) := by
    have hlim_alg :
        (arEigenMatrix lam ⊗ₖ arEigenMatrix lam) *
            ((1 / 2 : ℂ) • (arProjFirst p ℂ ⊗ₖ arProjFirst p ℂ)) *
            ((arEigenMatrix lam)⁻¹ ⊗ₖ (arEigenMatrix lam)⁻¹) =
          (1 / 2 : ℂ) • (arLimitProj lam ⊗ₖ arLimitProj lam) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        arLimitProj_def]
    rw [← hlim_alg]
    exact (hP_lim.mul hD_lim).mul hPinv_lim
  have hev_map : ∀ᶠ n in atTop,
      ((1 - realSpectralRadius (arCompanion (θSeq n))) •
        (varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal =
      (arEigenMatrix (arEigenBranch θSeq lam n) ⊗ₖ arEigenMatrix (arEigenBranch θSeq lam n)) *
        Matrix.diagonal (fun ij : Fin p × Fin p ↦
          ((1 - realSpectralRadius (arCompanion (θSeq n)) : ℝ) : ℂ) /
            (1 - arEigenBranch θSeq lam n ij.1 * arEigenBranch θSeq lam n ij.2)) *
        ((arEigenMatrix (arEigenBranch θSeq lam n))⁻¹ ⊗ₖ
          (arEigenMatrix (arEigenBranch θSeq lam n))⁻¹) := by
    filter_upwards [eventually_gt_atTop n₀] with n hn
    obtain ⟨hinj, hbounds, _, hdiag, _, _, _, _⟩ := hdiag_all n hn
    let μ := arEigenBranch θSeq lam n
    let P_n := arEigenMatrix μ
    have hne : ∀ j, μ j ≠ 0 := fun j ↦ norm_pos_iff.mp (hbounds j).1
    have hP_unit : IsUnit P_n := isUnit_arEigenMatrix hinj hne
    have hden_ne : ∀ i j : Fin p, 1 - μ i * μ j ≠ 0 := fun i j ↦ by
      intro heq
      have h1 : ‖μ i * μ j‖ = 1 := by
        have := sub_eq_zero.mp heq
        rw [← this, norm_one]
      rw [norm_mul] at h1
      have hlt : ‖μ i‖ * ‖μ j‖ < 1 := by
        calc
          ‖μ i‖ * ‖μ j‖ < 1 * 1 :=
            mul_lt_mul'' (hbounds i).2 (by linarith [(hbounds j).2])
              (norm_nonneg _) (norm_nonneg _)
          _ = 1 := mul_one 1
      linarith
    have hB_unit : IsUnit (varKroneckerSub (arCompanion (θSeq n))) :=
      isUnit_varKroneckerSub_of_realSpectralRadius_lt_one (hH3'.2.1 n (hn₀.trans hn.le))
    have hB_det : IsUnit (varKroneckerSub (arCompanion (θSeq n))).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
    have hmap_inv :
        ((varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal =
          (varKroneckerSub (P_n * Matrix.diagonal μ * P_n⁻¹))⁻¹ := by
      have hleft :
          ((varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal *
            varKroneckerSub (P_n * Matrix.diagonal μ * P_n⁻¹) = 1 := by
        have hmap_sub : (varKroneckerSub (arCompanion (θSeq n))).map Complex.ofReal =
            varKroneckerSub ((arCompanion (θSeq n)).map Complex.ofReal) := by
          ext ij kl
          simp only [varKroneckerSub_def, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply,
            Matrix.kroneckerMap_apply, Complex.ofReal_sub, Complex.ofReal_mul]
          by_cases hij : ij = kl <;> simp [hij]
        rw [← hdiag, ← hmap_sub]
        have hinv_mul := Matrix.nonsing_inv_mul (varKroneckerSub (arCompanion (θSeq n))) hB_det
        ext ij kl
        have h_entry := congrArg Complex.ofReal (congrFun (congrFun hinv_mul ij) kl)
        simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, Complex.ofReal_sum,
          Complex.ofReal_mul] at h_entry ⊢
        split_ifs at h_entry ⊢ <;> simpa using h_entry
      exact (Matrix.inv_eq_left_inv hleft).symm
    have hsmul_map :
        ((1 - realSpectralRadius (arCompanion (θSeq n))) •
          (varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal =
        ((1 - realSpectralRadius (arCompanion (θSeq n)) : ℝ) : ℂ) •
          ((varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal := by
      ext ij kl; simp
    rw [hsmul_map, hmap_inv, inv_varKroneckerSub_conj_diagonal hP_unit hden_ne,
      ← smul_mul_assoc, ← mul_smul_comm]
    congr 2
    ext ij kl
    by_cases hij : ij = kl <;> simp [hij, μ, div_eq_mul_inv]
  have hmap_lim :
      Tendsto (fun n : ℕ ↦
        ((1 - realSpectralRadius (arCompanion (θSeq n))) •
          (varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal)
        atTop (𝓝 ((1 / 2 : ℂ) • (arLimitProj lam ⊗ₖ arLimitProj lam))) :=
    hprod_lim.congr' (hev_map.mono fun _ h ↦ h.symm)
  have hre_cont :
      Continuous (fun M : Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ ↦ M.map Complex.re) :=
    continuous_matrix fun ij kl ↦ Complex.continuous_re.comp (continuous_apply kl |>.comp
      (continuous_apply ij))
  have hre_lim :
      Tendsto (fun n : ℕ ↦
        (((1 - realSpectralRadius (arCompanion (θSeq n))) •
          (varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal).map Complex.re)
        atTop (𝓝 (((1 / 2 : ℂ) • (arLimitProj lam ⊗ₖ arLimitProj lam)).map Complex.re)) :=
    (hre_cont.tendsto _).comp hmap_lim
  have hre_eq_lhs :
      (fun n : ℕ ↦ (((1 - realSpectralRadius (arCompanion (θSeq n))) •
        (varKroneckerSub (arCompanion (θSeq n)))⁻¹).map Complex.ofReal).map Complex.re) =
      fun n : ℕ ↦ (1 - realSpectralRadius (arCompanion (θSeq n))) •
        (varKroneckerSub (arCompanion (θSeq n)))⁻¹ := by
    ext n ij kl; simp
  have hre_eq_rhs :
      ((1 / 2 : ℂ) • (arLimitProj lam ⊗ₖ arLimitProj lam)).map Complex.re =
        (1 / 2 : ℝ) • (arRealLimitProj lam ⊗ₖ arRealLimitProj lam) := by
    have hA_real := map_ofReal_arRealLimitProj hH1'.2.2.1 hH1.lam_ne_zero hH1'.2.2.2.1 him0
    ext ij kl
    have h1 := congrArg (fun M ↦ M ij.1 kl.1) hA_real
    have h2 := congrArg (fun M ↦ M ij.2 kl.2) hA_real
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply]
      at h1 h2 ⊢
    rw [← h1, ← h2]
    simp
  rwa [hre_eq_lhs, hre_eq_rhs] at hre_lim

end KroneckerRatioLimit

/-! ### 3. Asymptotic Stationary Covariance Limit (`\label{Prop_Cov}`, `\label{CvgGam}`) -/

section LimitCovariance

/-- Asymptotic normalized covariance matrix
`Γ = (σ² / 2) A* K_p (A*)ᵀ = (σ² / 2) vec⁻¹((A* ⊗ A*) e_{p²})` from Proposition 2.2
(`\label{Prop_Cov}`). -/
noncomputable def arLimitCov {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (σSq / 2) • (arRealLimitProj lam * Matrix.single 0 0 1 * (arRealLimitProj lam)ᵀ)

/-- Definitional expansion of `arLimitCov`. -/
theorem arLimitCov_def {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    arLimitCov lam σSq =
      (σSq / 2) • (arRealLimitProj lam * Matrix.single 0 0 1 * (arRealLimitProj lam)ᵀ) := by
  rfl

/-- Symmetry `(arLimitCov lam σSq)ᵀ = arLimitCov lam σSq`. -/
@[simp, grind =]
theorem transpose_arLimitCov {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    (arLimitCov lam σSq)ᵀ = arLimitCov lam σSq := by
  rw [arLimitCov_def, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_single, Matrix.mul_assoc]

/-- Vectorized Kronecker representation of `arLimitCov`:
`(arLimitCov lam σSq).vec = (σSq / 2) • ((A* ⊗ₖ A*).mulVec (Matrix.single 0 0 1).vec)`. -/
theorem vec_arLimitCov {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    (arLimitCov lam σSq).vec =
      (σSq / 2) •
        ((arRealLimitProj lam ⊗ₖ arRealLimitProj lam).mulVec (Matrix.single 0 0 (1 : ℝ)).vec) := by
  rw [arLimitCov_def, Matrix.vec_smul, Matrix.kronecker_mulVec_vec]

/-- Inverse-vectorized Kronecker representation of `arLimitCov` (`\label{Prop_Cov}`):
`arLimitCov lam σSq = (σSq / 2) • unvec ((A* ⊗ₖ A*).mulVec (Matrix.single 0 0 1).vec)`. -/
theorem arLimitCov_eq_smul_unvec_kronecker {p : ℕ} [NeZero p] (lam : Fin p → ℂ) (σSq : ℝ) :
    arLimitCov lam σSq =
      (σSq / 2) •
        unvec
          ((arRealLimitProj lam ⊗ₖ arRealLimitProj lam).mulVec
            (Matrix.single 0 0 (1 : ℝ)).vec) := by
  rw [← unvec_smul, ← vec_arLimitCov, unvec_vec]

/-- **Asymptotic normalized stationary covariance** (`\label{CvgGam}`): under `IsHypH1`,
`IsHypH21`, and `IsHypH3`, `(1 - ρ(A_n)) • Γ_n(0) → arLimitCov lam σSq` as `n → ∞`. -/
theorem tendsto_one_sub_smul_varAutocov_zero {p : ℕ} [NeZero p]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v) (σSq : ℝ) :
    Tendsto (fun n : ℕ ↦
      (1 - realSpectralRadius (arCompanion (θSeq n))) •
        varAutocov (arCompanion (θSeq n)) σSq 0)
      atTop (𝓝 (arLimitCov lam σSq)) := by
  have hH3' := isHypH3_iff.mp hH3
  obtain ⟨n₀, hn₀, _, _, C_pow, hC_pow, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  let e0 : (Fin p × Fin p) → ℝ := (σSq • Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)).vec
  have hB_lim := tendsto_one_sub_smul_inv_varKroneckerSub hH1 hH21 hH3
  have hcont :
      Continuous (fun B : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ ↦ unvec (B.mulVec e0)) :=
    continuous_matrix fun i j ↦ by
      simp only [unvec_apply, Matrix.mulVec, dotProduct]
      exact continuous_finsetSum Finset.univ fun kl _ ↦
        Continuous.mul ((continuous_apply kl).comp (continuous_apply (j, i))) continuous_const
  have hvec_lim := (hcont.tendsto _).comp hB_lim
  have hev_eq : ∀ᶠ n in atTop,
      unvec (((1 - realSpectralRadius (arCompanion (θSeq n))) •
        (varKroneckerSub (arCompanion (θSeq n)))⁻¹).mulVec e0) =
      (1 - realSpectralRadius (arCompanion (θSeq n))) •
        varAutocov (arCompanion (θSeq n)) σSq 0 := by
    filter_upwards [eventually_gt_atTop n₀] with n hn
    have hn1 : 1 ≤ n := hn₀.trans hn.le
    have hρ_lt : realSpectralRadius (arCompanion (θSeq n)) < 1 := hH3'.2.1 n hn1
    have hbound := (hdiag_all n hn).2.2.2.2.2.2.2
    have hlyap := varAutocov_zero_sub_mul_transpose (arCompanion (θSeq n)) σSq
      (realSpectralRadius_nonneg _) hρ_lt hbound
    have hlyap_vec :
        (varKroneckerSub (arCompanion (θSeq n))).mulVec
          (varAutocov (arCompanion (θSeq n)) σSq 0).vec = e0 := by
      rw [varKroneckerSub_mulVec_vec, hlyap]
    have hB_unit : IsUnit (varKroneckerSub (arCompanion (θSeq n))) :=
      isUnit_varKroneckerSub_of_realSpectralRadius_lt_one hρ_lt
    have hB_det : IsUnit (varKroneckerSub (arCompanion (θSeq n))).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hB_unit
    have hGam_vec :
        (varAutocov (arCompanion (θSeq n)) σSq 0).vec =
          (varKroneckerSub (arCompanion (θSeq n)))⁻¹.mulVec e0 := by
      rw [← hlyap_vec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hB_det, Matrix.one_mulVec]
    rw [Matrix.smul_mulVec, ← hGam_vec, ← Matrix.vec_smul, unvec_vec]
  have hrhs_eq :
      unvec (((1 / 2 : ℝ) • (arRealLimitProj lam ⊗ₖ arRealLimitProj lam)).mulVec e0) =
        arLimitCov lam σSq := by
    rw [arLimitCov_eq_smul_unvec_kronecker]
    dsimp only [e0]
    rw [Matrix.vec_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      show (1 / 2 : ℝ) * σSq = σSq / 2 by ring, unvec_smul]
  rw [hrhs_eq] at hvec_lim
  exact hvec_lim.congr' hev_eq

end LimitCovariance

/-! ### 4. Consistency in Probability of Renormalized Empirical Covariance (`\label{Prop_Cov}`) -/

section EmpiricalCovarianceConsistency

private lemma tendsto_measureReal_mulVec_ge_of_tendsto_matrix {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Matrix ι ι ℝ} {M₀ : Matrix ι ι ℝ}
    {X : ℕ → Ω → ι → ℝ} {X₀ : ι → ℝ}
    (hM : Tendsto M atTop (𝓝 M₀))
    (hX : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ ‖WithLp.toLp 2 ((M n).mulVec (X n ω) - M₀.mulVec X₀)‖})
      atTop (𝓝 0) := by
  let K : ℝ := ‖M₀‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hM_norm : Tendsto (fun n ↦ ‖M n - M₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hM
  have hM_bdd : ∀ᶠ n in atTop, ‖M n‖ ≤ K := by
    filter_upwards [(hM.norm).eventually (gt_mem_nhds (lt_add_one ‖M₀‖))] with n hn using hn.le
  have hM_X₀ : ∀ᶠ n in atTop, ‖M n - M₀‖ * ‖WithLp.toLp 2 X₀‖ < δ / 2 := by
    have hprod : Tendsto (fun n ↦ ‖M n - M₀‖ * ‖WithLp.toLp 2 X₀‖) atTop (𝓝 0) := by
      simpa using hM_norm.mul_const ‖WithLp.toLp 2 X₀‖
    exact hprod.eventually (gt_mem_nhds (half_pos hδ))
  have hnorm_mulVec : ∀ (N : Matrix ι ι ℝ) (u : ι → ℝ),
      ‖WithLp.toLp 2 (N.mulVec u)‖ ≤ ‖N‖ * ‖WithLp.toLp 2 u‖ := by
    intro N u
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ i : ι, ‖N.mulVec u i‖ ^ 2
        ≤ ∑ i : ι, (∑ j : ι, ‖N i j‖ ^ 2) * (∑ j : ι, ‖u j‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa [Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs] using
              Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun j ↦ N i j) u
      _ = (∑ i : ι, ∑ j : ι, ‖N i j‖ ^ (2 : ℝ)) * ∑ j : ι, ‖u j‖ ^ 2 := by
            simp only [Real.rpow_two, ← Finset.sum_mul]
  have hδK : 0 < δ / (2 * K) := by positivity
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ (hX hδK)
  filter_upwards [hM_bdd, hM_X₀] with n hnK hnX₀
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsplit :
      WithLp.toLp 2 ((M n).mulVec (X n ω) - M₀.mulVec X₀) =
        WithLp.toLp 2 ((M n).mulVec (X n ω - X₀)) +
          WithLp.toLp 2 ((M n - M₀).mulVec X₀) := by
    ext i
    simp [Matrix.mulVec_sub, Matrix.sub_mulVec]
  have h1 : ‖WithLp.toLp 2 ((M n).mulVec (X n ω - X₀))‖ ≤ K * ‖WithLp.toLp 2 (X n ω - X₀)‖ :=
    (hnorm_mulVec (M n) (X n ω - X₀)).trans
      (mul_le_mul_of_nonneg_right hnK (norm_nonneg _))
  have h2 : ‖WithLp.toLp 2 ((M n - M₀).mulVec X₀)‖ < δ / 2 :=
    (hnorm_mulVec (M n - M₀) X₀).trans_lt hnX₀
  have htri : ‖WithLp.toLp 2 ((M n).mulVec (X n ω) - M₀.mulVec X₀)‖ ≤
      K * ‖WithLp.toLp 2 (X n ω - X₀)‖ + ‖WithLp.toLp 2 ((M n - M₀).mulVec X₀)‖ := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add_left h1 _)
  have hKmul : δ / (2 * K) ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖ := by
    rw [div_le_iff₀' (by positivity : 0 < 2 * K)]
    linarith
  exact hKmul

private lemma tendsto_measureReal_add_ge_of_tendsto {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ι → ℝ} {X₀ Y₀ : ι → ℝ}
    (hX : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖}) atTop (𝓝 0))
    (hY : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (Y n ω - Y₀)‖}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ ‖WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀))‖})
      atTop (𝓝 0) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsum : Tendsto (fun n ↦
      P.real {ω | δ / 2 ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖} +
        P.real {ω | δ / 2 ≤ ‖WithLp.toLp 2 (Y n ω - Y₀)‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hX hδ2).add (hY hδ2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  let S₁ : Set Ω := {ω | δ / 2 ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖}
  let S₂ : Set Ω := {ω | δ / 2 ≤ ‖WithLp.toLp 2 (Y n ω - Y₀)‖}
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : ‖WithLp.toLp 2 (X n ω - X₀)‖ < δ / 2 := lt_of_not_ge hnot.1
  have h2 : ‖WithLp.toLp 2 (Y n ω - Y₀)‖ < δ / 2 := lt_of_not_ge hnot.2
  have htri : ‖WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀))‖ ≤
      ‖WithLp.toLp 2 (X n ω - X₀)‖ + ‖WithLp.toLp 2 (Y n ω - Y₀)‖ := by
    have hsplit : WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀)) =
        WithLp.toLp 2 (X n ω - X₀) + WithLp.toLp 2 (Y n ω - Y₀) := by
      ext i; simp; ring
    rw [hsplit]
    exact norm_add_le _ _
  exact not_le_of_gt (by linarith : ‖WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀))‖ < δ) hω

private lemma norm_toLp_vec_sub_eq_frobenius {p : ℕ} (M N : Matrix (Fin p) (Fin p) ℝ) :
    ‖WithLp.toLp 2 (M.vec - N.vec)‖ = ‖M - N‖ := by
  rw [← Matrix.vec_sub, norm_toLp_vec_eq_frobenius]

private lemma norm_toLp_vec_eq_frobenius_of_zero {p : ℕ} (M : Matrix (Fin p) (Fin p) ℝ) :
    ‖WithLp.toLp 2 (M.vec - 0)‖ = ‖M‖ := by
  rw [sub_zero, norm_toLp_vec_eq_frobenius]

private lemma vec_one_sub_smul_inv_smul_varEmpCovPre_eq {p : ℕ} [NeZero p] {Ω : Type*}
    (A : ℕ → Matrix (Fin p) (Fin p) ℝ) (Φ₀ : ℕ → Ω → Fin p → ℝ) (ε : ℕ → Ω → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hB : IsUnit (1 - A n ⊗ₖ A n)) (ω : Ω) :
    (((1 - realSpectralRadius (A n)) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω).vec =
      (((1 - realSpectralRadius (A n)) • (varKroneckerSub (A n))⁻¹).mulVec
        ((n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n ω).vec) +
      ((((1 - realSpectralRadius (A n)) • (varKroneckerSub (A n))⁻¹) *
        ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n)).mulVec
        ((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).vec) +
      ((((1 - realSpectralRadius (A n)) • (varKroneckerSub (A n))⁻¹) *
        (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))).mulVec
        ((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω)ᵀ.vec) +
      (((1 - realSpectralRadius (A n)) • (varKroneckerSub (A n))⁻¹).mulVec
        ((n : ℝ)⁻¹ • varNoiseCov p ε n ω).vec) := by
  have hdec := vec_inv_smul_varEmpCovPre_eq A Φ₀ ε hn hB ω
  have hsmul : (((1 - realSpectralRadius (A n)) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω).vec =
      (1 - realSpectralRadius (A n)) • ((n : ℝ)⁻¹ • varEmpCovPre A Φ₀ ε n ω).vec := by
    rw [mul_smul, Matrix.vec_smul]
  rw [hsmul, hdec, smul_add, smul_add, smul_add,
    ← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec, ← Matrix.smul_mulVec,
    ← Matrix.smul_mul, ← Matrix.smul_mul]
  simp [varKroneckerSub_def]

private lemma tendsto_measureReal_four_mulVec_add {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {M₁ M₂ M₃ M₄ : ℕ → Matrix ι ι ℝ}
    {M₁₀ M₂₀ M₃₀ M₄₀ : Matrix ι ι ℝ}
    {X₁ X₂ X₃ X₄ : ℕ → Ω → ι → ℝ}
    {X₁₀ X₂₀ X₃₀ X₄₀ : ι → ℝ}
    (hM₁ : Tendsto M₁ atTop (𝓝 M₁₀)) (hM₂ : Tendsto M₂ atTop (𝓝 M₂₀))
    (hM₃ : Tendsto M₃ atTop (𝓝 M₃₀)) (hM₄ : Tendsto M₄ atTop (𝓝 M₄₀))
    (hX₁ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₁ n ω - X₁₀)‖}) atTop (𝓝 0))
    (hX₂ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₂ n ω - X₂₀)‖}) atTop (𝓝 0))
    (hX₃ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₃ n ω - X₃₀)‖}) atTop (𝓝 0))
    (hX₄ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₄ n ω - X₄₀)‖}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤
      ‖WithLp.toLp 2 (((M₁ n).mulVec (X₁ n ω) +
        (M₂ n).mulVec (X₂ n ω) +
        (M₃ n).mulVec (X₃ n ω) +
        (M₄ n).mulVec (X₄ n ω)) -
        (M₁₀.mulVec X₁₀ + M₂₀.mulVec X₂₀ + M₃₀.mulVec X₃₀ + M₄₀.mulVec X₄₀))‖})
      atTop (𝓝 0) :=
  tendsto_measureReal_add_ge_of_tendsto
    (tendsto_measureReal_add_ge_of_tendsto
      (tendsto_measureReal_add_ge_of_tendsto
        (tendsto_measureReal_mulVec_ge_of_tendsto_matrix hM₁ hX₁)
        (tendsto_measureReal_mulVec_ge_of_tendsto_matrix hM₂ hX₂))
      (tendsto_measureReal_mulVec_ge_of_tendsto_matrix hM₃ hX₃))
    (tendsto_measureReal_mulVec_ge_of_tendsto_matrix hM₄ hX₄) hδ

private lemma tendsto_measureReal_one_sub_smul_inv_smul_varEmpCovPre {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖((1 - realSpectralRadius (arCompanion (θSeq n))) * (n : ℝ)⁻¹) •
        varEmpCovPre (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n ω - arLimitCov lam σSq‖})
      atTop (𝓝 0) := by
  have hH1' := isHypH1_iff.mp hH1
  have hH3' := isHypH3_iff.mp hH3
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (A n)
  obtain ⟨n₀, hn₀, _, _, C_pow, hC_pow, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  have hbound : ∃ n₁ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₁, 0 ≤ ρ n ∧ ρ n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * ρ n ^ k :=
    ⟨n₀, C_pow, hC_pow, fun n hn ↦
      ⟨realSpectralRadius_nonneg _, hH3'.2.1 n (hn₀.trans hn.le), (hdiag_all n hn).2.2.2.2.2.2.2⟩⟩
  have hr_lim : Tendsto (fun n : ℕ ↦ (1 - ρ n)⁻¹ / (n : ℝ)) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, (1 - ρ n)⁻¹ / (n : ℝ) = (v n / (n : ℝ)) / c := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hρ_eq : 1 - ρ n = c / v n := by dsimp [ρ, A]; linarith [hH3'.2.2.1 n hn]
      rw [hρ_eq, inv_div]
      ring
    have hdiv : Tendsto (fun n : ℕ ↦ (v n / (n : ℝ)) / c) atTop (𝓝 0) := by
      simpa using hH3'.2.2.2.2.div_const c
    exact hdiv.congr' (hev.mono fun _ h ↦ h.symm)
  generalize hM₁_def :
      (fun n : ℕ ↦ (1 - ρ n) • (varKroneckerSub (A n))⁻¹) = M₁
  let M₁₀ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
    (1 / 2 : ℝ) • (arRealLimitProj lam ⊗ₖ arRealLimitProj lam)
  have hM₁_lim : Tendsto M₁ atTop (𝓝 M₁₀) := by
    rw [← hM₁_def]; exact tendsto_one_sub_smul_inv_varKroneckerSub hH1 hH21 hH3
  generalize hM₂_def :
      (fun n : ℕ ↦ M₁ n * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ A n)) = M₂
  let M₂₀ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
    M₁₀ * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ arCompanion θ)
  have hM₂_lim : Tendsto M₂ atTop (𝓝 M₂₀) := by
    rw [← hM₂_def]; exact hM₁_lim.mul (tendsto_kronecker_of_tendsto tendsto_const_nhds hH1'.1)
  generalize hM₃_def :
      (fun n : ℕ ↦ M₁ n * (A n ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))) = M₃
  let M₃₀ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
    M₁₀ * (arCompanion θ ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℝ))
  have hM₃_lim : Tendsto M₃ atTop (𝓝 M₃₀) := by
    rw [← hM₃_def]; exact hM₁_lim.mul (tendsto_kronecker_of_tendsto hH1'.1 tendsto_const_nhds)
  have hT_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 (((n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n ω).vec - 0)‖}) atTop (𝓝 0) := by
    intro ε' hε'
    simpa only [norm_toLp_vec_eq_frobenius_of_zero] using
      hNoise.tendsto_measureReal_inv_smul_varIsolTerm A hbound hr_lim hε'
  have hZ_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 (((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).vec - 0)‖}) atTop (𝓝 0) := by
    intro ε' hε'
    simpa only [norm_toLp_vec_eq_frobenius_of_zero] using
      hNoise.tendsto_measureReal_inv_smul_varMartTerm A hbound hr_lim hε'
  have hZt_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 (((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω)ᵀ.vec - 0)‖}) atTop (𝓝 0) := by
    intro ε' hε'
    have hnorm_eq : ∀ (n : ℕ) ω,
        ‖WithLp.toLp 2 (((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω)ᵀ.vec - 0)‖ =
          ‖(n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω‖ := fun n ω ↦ by
      rw [norm_toLp_vec_eq_frobenius_of_zero, Matrix.frobenius_norm_transpose]
    simpa only [hnorm_eq] using
      hNoise.tendsto_measureReal_inv_smul_varMartTerm A hbound hr_lim hε'
  have hL_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 (((n : ℝ)⁻¹ • varNoiseCov p ε n ω).vec -
          (σSq • Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)).vec)‖}) atTop (𝓝 0) := by
    intro ε' hε'
    simpa only [norm_toLp_vec_sub_eq_frobenius] using
      hNoise.tendsto_measureReal_inv_smul_varNoiseCov hε'
  have hsum_vec :=
    tendsto_measureReal_four_mulVec_add
      hM₁_lim hM₂_lim hM₃_lim hM₁_lim hT_lim hZ_lim hZt_lim hL_lim hδ
  have hlim_rhs :
      M₁₀.mulVec 0 + M₂₀.mulVec 0 + M₃₀.mulVec 0 +
          M₁₀.mulVec (σSq • Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)).vec =
        (arLimitCov lam σSq).vec := by
    simp only [Matrix.mulVec_zero, add_zero, zero_add, M₁₀, vec_arLimitCov]
    rw [Matrix.vec_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul,
      show (1 / 2 : ℝ) * σSq = σSq / 2 by ring]
  have hev_decomp : ∀ᶠ n in atTop,
      P.real {ω | δ ≤
        ‖((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω - arLimitCov lam σSq‖} =
      P.real {ω | δ ≤
        ‖WithLp.toLp 2 (((M₁ n).mulVec ((n : ℝ)⁻¹ • varIsolTerm A Φ₀ ε n ω).vec +
          (M₂ n).mulVec ((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω).vec +
          (M₃ n).mulVec ((n : ℝ)⁻¹ • varMartTerm A Φ₀ ε n ω)ᵀ.vec +
          (M₁ n).mulVec ((n : ℝ)⁻¹ • varNoiseCov p ε n ω).vec) -
          (M₁₀.mulVec 0 + M₂₀.mulVec 0 + M₃₀.mulVec 0 +
            M₁₀.mulVec (σSq • Matrix.single (0 : Fin p) (0 : Fin p) (1 : ℝ)).vec))‖} := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hB : IsUnit (1 - A n ⊗ₖ A n) :=
      isUnit_varKroneckerSub_of_realSpectralRadius_lt_one (hH3'.2.1 n hn)
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← norm_toLp_vec_sub_eq_frobenius, hlim_rhs,
      vec_one_sub_smul_inv_smul_varEmpCovPre_eq A Φ₀ ε hn hB ω,
      congrFun hM₁_def n, congrFun hM₂_def n, congrFun hM₃_def n]
  exact hsum_vec.congr' (hev_decomp.mono fun _ h ↦ h.symm)

/-- **Consistency in probability of the renormalized empirical covariance** (`\label{Prop_Cov}`,
part 1): under `[IsProbabilityMeasure P]`, `IsHypH1`, `IsHypH21`, `IsHypH3`, and
`IsNearlyUnstableNoise`,
`((1 - ρ(A_n)) * n⁻¹) • S_{n, n}` converges in `P.real`-probability to `arLimitCov lam σSq`. -/
theorem tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖((1 - realSpectralRadius (arCompanion (θSeq n))) * (n : ℝ)⁻¹) •
        varEmpCov (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n n ω - arLimitCov lam σSq‖})
      atTop (𝓝 0) := by
  have hH3' := isHypH3_iff.mp hH3
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (A n)
  obtain ⟨n₀, hn₀, _, _, C_pow, hC_pow, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  have hbound : ∃ n₁ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₁, 0 ≤ ρ n ∧ ρ n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * ρ n ^ k :=
    ⟨n₀, C_pow, hC_pow, fun n hn ↦
      ⟨realSpectralRadius_nonneg _, hH3'.2.1 n (hn₀.trans hn.le), (hdiag_all n hn).2.2.2.2.2.2.2⟩⟩
  have hr_lim : Tendsto (fun n : ℕ ↦ (1 - ρ n)⁻¹ / (n : ℝ)) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, (1 - ρ n)⁻¹ / (n : ℝ) = (v n / (n : ℝ)) / c := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hρ_eq : 1 - ρ n = c / v n := by dsimp [ρ, A]; linarith [hH3'.2.2.1 n hn]
      rw [hρ_eq, inv_div]
      ring
    have hdiv : Tendsto (fun n : ℕ ↦ (v n / (n : ℝ)) / c) atTop (𝓝 0) := by
      simpa using hH3'.2.2.2.2.div_const c
    exact hdiv.congr' (hev.mono fun _ h ↦ h.symm)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have htail_prob :
      Tendsto (fun n : ℕ ↦ P.real {ω | δ / 2 ≤
        ‖((1 - ρ n) * (n : ℝ)⁻¹) •
          Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖})
        atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (hNoise.tendsto_measureReal_inv_smul_vecMulVec_varStateArray A hbound hr_lim hδ2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hρ_nonneg : 0 ≤ ρ n := realSpectralRadius_nonneg _
    have hρ_lt : ρ n < 1 := hH3'.2.1 n hn
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [mul_smul, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - ρ n)] at hω
    calc
      δ / 2 ≤ (1 - ρ n) *
          ‖(n : ℝ)⁻¹ •
            Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖ := hω
      _ ≤ 1 *
          ‖(n : ℝ)⁻¹ •
            Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ = ‖(n : ℝ)⁻¹ •
            Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖ :=
          one_mul _
  have hsum_prob : Tendsto (fun n : ℕ ↦
      P.real {ω | δ / 2 ≤
        ‖((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω - arLimitCov lam σSq‖} +
      P.real {ω | δ / 2 ≤
        ‖((1 - ρ n) * (n : ℝ)⁻¹) •
          Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖})
      atTop (𝓝 0) := by
    simpa only [add_zero] using
      (tendsto_measureReal_one_sub_smul_inv_smul_varEmpCovPre
        hH1 hH21 hH3 hNoise hδ2).add htail_prob
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum_prob
  let S₁ : Set Ω := {ω | δ / 2 ≤
    ‖((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω - arLimitCov lam σSq‖}
  let S₂ : Set Ω := {ω | δ / 2 ≤
    ‖((1 - ρ n) * (n : ℝ)⁻¹) •
      Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖}
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
  simp only [Set.mem_ofPred_eq] at hω
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : ‖((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω - arLimitCov lam σSq‖ < δ / 2 :=
    lt_of_not_ge hnot.1
  have h2 :
      ‖((1 - ρ n) * (n : ℝ)⁻¹) •
        Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖ < δ / 2 :=
    lt_of_not_ge hnot.2
  have hsplit :
      ((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCov A Φ₀ ε n n ω - arLimitCov lam σSq =
        (((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω - arLimitCov lam σSq) +
          ((1 - ρ n) * (n : ℝ)⁻¹) •
            Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω) := by
    rw [varEmpCov_self_eq_varEmpCovPre_add, smul_add]
    abel
  have htri :
      ‖((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCov A Φ₀ ε n n ω - arLimitCov lam σSq‖ ≤
        ‖((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCovPre A Φ₀ ε n ω - arLimitCov lam σSq‖ +
          ‖((1 - ρ n) * (n : ℝ)⁻¹) •
            Matrix.vecMulVec (varStateArray A Φ₀ ε n n ω) (varStateArray A Φ₀ ε n n ω)‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  linarith

/-- **Asymptotic equivalence of empirical and stationary covariances** (`\label{Prop_Cov}`,
part 2): under `[IsProbabilityMeasure P]`, `IsHypH1`, `IsHypH21`, `IsHypH3`, and
`IsNearlyUnstableNoise`,
`(1 - ρ(A_n)) * ‖n⁻¹ • S_{n, n} - Γ_n(0)‖` converges in `P.real`-probability to `0`. -/
theorem tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov_sub_varAutocov {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      (1 - realSpectralRadius (arCompanion (θSeq n))) *
        ‖(n : ℝ)⁻¹ • varEmpCov (fun m ↦ arCompanion (θSeq m)) Φ₀ ε n n ω -
          varAutocov (arCompanion (θSeq n)) σSq 0‖})
      atTop (𝓝 0) := by
  have hH3' := isHypH3_iff.mp hH3
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun m ↦ arCompanion (θSeq m)
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (A n)
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hGam_lim :
      Tendsto (fun n : ℕ ↦ ‖(1 - ρ n) • varAutocov (A n) σSq 0 - arLimitCov lam σSq‖)
        atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_one_sub_smul_varAutocov_zero hH1 hH21 hH3 σSq)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (tendsto_measureReal_one_sub_smul_inv_smul_varEmpCov hH1 hH21 hH3 hNoise hδ2)
  filter_upwards [eventually_ge_atTop 1, hGam_lim.eventually (gt_mem_nhds hδ2)] with n hn hGam
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hnonneg : 0 ≤ 1 - ρ n := by linarith [hH3'.2.1 n hn]
  have hrewrite :
      (1 - ρ n) * ‖(n : ℝ)⁻¹ • varEmpCov A Φ₀ ε n n ω - varAutocov (A n) σSq 0‖ =
        ‖(((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCov A Φ₀ ε n n ω - arLimitCov lam σSq) -
          ((1 - ρ n) • varAutocov (A n) σSq 0 - arLimitCov lam σSq)‖ := by
    rw [← Real.norm_of_nonneg hnonneg, ← norm_smul]
    congr 1
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_of_nonneg hnonneg]
    ring
  rw [hrewrite] at hω
  have htri :=
    norm_sub_le (((1 - ρ n) * (n : ℝ)⁻¹) • varEmpCov A Φ₀ ε n n ω - arLimitCov lam σSq)
      ((1 - ρ n) • varAutocov (A n) σSq 0 - arLimitCov lam σSq)
  linarith

end EmpiricalCovarianceConsistency

end Papers.arxiv_2211_03385
