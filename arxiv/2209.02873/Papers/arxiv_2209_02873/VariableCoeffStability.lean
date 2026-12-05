module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anindya Goswami, Kuldip Singh Patel,
   Pradeep Kumar Sahu, "A novel difference equation approach for the stability and robustness of
   compact schemes for variable coefficient PDEs", arXiv:2209.02873 (v1),
   https://arxiv.org/abs/2209.02873. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.UpperHessenberg
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2209_02873.CharacteristicPoly
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SchemeMatrixEquiv
public import Papers.arxiv_2209_02873.SpecialPDEs

import Papers.arxiv_2209_02873.PathTreeRecurrence
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Variable-Coefficient Spectral Characterization and Compact Scheme Stability

Spectral equivalence between roots of `D_N^1` and complex eigenvalues of `W = X⁻¹ * Y`, Backward
Euler and
Crank–Nicolson Schur stability theorems, PDE stencil bridges,
concrete `N = 3` non-vacuity witnesses, and Section 2.1 errata counterexamples.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `eval_compactCharD1_eq_zero_iff_mem_spectrum`.
* `backwardEuler_compact_stability`,
  `crankNicolson_compact_stability`,
  `exists_nonvacuous_compact_stability_witness`.
* `CompactConvDiffPDE.compactCharD1`, `CompactConvDiffPDE.compactCharD1_def`,
  `CompactConvDiffPDE.eval_compactCharD1_eq_zero_iff_mem_spectrum`,
  `backwardEuler_compact_stability_pde`, `crankNicolson_compact_stability_pde`,
  `paperBenchmarkPDE_compact_stability_three`.
* `lem2_scalar_set_collapse_counterexample`, `real_part_v_proof_step_counterexample`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 2.1:
  - `\label{theorem:real part_v}` -> `eval_compactCharD1_eq_zero_iff_mem_spectrum`,
    `CompactConvDiffPDE.eval_compactCharD1_eq_zero_iff_mem_spectrum`
  - `\label{theorem:stability_B_v}` -> `backwardEuler_compact_stability`,
    `backwardEuler_compact_stability_pde`
  - `\label{theorem:stability_v}` -> `crankNicolson_compact_stability`,
    `crankNicolson_compact_stability_pde`

## Formalization Notes

* Scalar-set indexing in `\label{lem2}` (lines 268–284) collapses distinct branches when weights
  coincide (`lem2_scalar_set_collapse_counterexample`).
* The 2D solution-space step `\beta_0' = \beta_0'' = 1, \beta_1' \neq \beta_1''` in the proof
  of `\label{theorem:real part_v}` (lines 324–327) fails when `A_1 = 0` and `B_1 \neq 0`
  (`real_part_v_proof_step_counterexample`); the full equivalence holds via
  `compactPolyD1_eq_neg_one_pow_mul_det` whenever `IsUnit X`.
-/

public section

namespace Papers.arxiv_2209_02873

open scoped Polynomial Matrix

/-! ### 1. Spectral Characterization and Stability Theorems -/

section Stability

private lemma map_tridiagonal_sub_smul (p q r l m n : ℕ → ℝ) (N : ℕ) (μ : ℂ) :
    (Matrix.tridiagonalMatrix
        (fun j ↦ l (j + 2)) (fun j ↦ m (j + 1)) (fun j ↦ n (j + 1)) (N - 1)).map
        Complex.ofRealHom -
      μ • (Matrix.tridiagonalMatrix
        (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)).map
        Complex.ofRealHom =
      Matrix.tridiagonalMatrix
        (fun j ↦ (l (j + 2) : ℂ) - μ * (p (j + 2) : ℂ))
        (fun j ↦ (m (j + 1) : ℂ) - μ * (q (j + 1) : ℂ))
        (fun j ↦ (n (j + 1) : ℂ) - μ * (r (j + 1) : ℂ)) (N - 1) := by
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.tridiagonalMatrix_apply, Complex.ofRealHom_eq_coe, smul_eq_mul]
  split_ifs <;> simp

private lemma map_inv_ofReal {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA : IsUnit A) :
    (A⁻¹).map Complex.ofRealHom = (A.map Complex.ofRealHom)⁻¹ := by
  have hmul : A.map Complex.ofRealHom * (A⁻¹).map Complex.ofRealHom = 1 := by
    rw [← Complex.ofRealHom.mapMatrix_apply, ← Complex.ofRealHom.mapMatrix_apply, ← map_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hA), map_one]
  exact (Matrix.inv_eq_right_inv hmul).symm

private lemma map_one_add_ofReal {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    (1 + A).map Complex.ofRealHom = 1 + A.map Complex.ofRealHom := by
  ext i j; by_cases hij : i = j <;> simp [hij]

private lemma isUnit_add_of_neg_one_not_mem_spectrum {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hspec : (-1 : ℂ) ∉ spectrum ℂ (A.map Complex.ofRealHom)) : IsUnit (1 + A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet; apply hspec
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not]
  have hneg : (-1 : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) - A.map Complex.ofRealHom =
      -((1 + A).map Complex.ofRealHom) := by
    rw [map_one_add_ofReal]; ext i j; by_cases hij : i = j <;> simp [hij]; ring
  rw [hneg, Matrix.det_neg, ← Complex.ofRealHom.mapMatrix_apply, ← RingHom.map_det, hdet]
  simp

private lemma isUnit_map_one_add_det_ne_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : IsUnit (1 + A)) : (1 + A.map Complex.ofRealHom).det ≠ 0 := by
  have hunit : IsUnit ((1 + A).map Complex.ofRealHom) := hA.map Complex.ofRealHom.mapMatrix
  rw [map_one_add_ofReal] at hunit
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- For `N ≥ 2` and tridiagonal matrices
`X = tridiagonalMatrix (p (j + 2)) (q (j + 1)) (r (j + 1)) (N - 1)` and
`Y = tridiagonalMatrix (l (j + 2)) (m (j + 1)) (n (j + 1)) (N - 1)` over `ℝ` with `IsUnit X`
and `W = X⁻¹ * Y`, a complex scalar `μ` is a root of `compactCharD1 p q r l m n N` if and only if
`μ ∈ spectrum ℂ (W.map Complex.ofRealHom)`. -/
theorem eval_compactCharD1_eq_zero_iff_mem_spectrum (p q r l m n : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hX : IsUnit (Matrix.tridiagonalMatrix
      (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)))
    (μ : ℂ) :
    let X := Matrix.tridiagonalMatrix
      (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)
    let Y := Matrix.tridiagonalMatrix
      (fun j ↦ l (j + 2)) (fun j ↦ m (j + 1)) (fun j ↦ n (j + 1)) (N - 1)
    Polynomial.eval μ (compactCharD1 p q r l m n N) = 0 ↔
      μ ∈ spectrum ℂ ((X⁻¹ * Y).map Complex.ofRealHom) := by
  intro X Y
  rw [eval_compactCharD1, compactPolyD1_eq_neg_one_pow_mul_det _ _ _ hN]
  have hsub := map_tridiagonal_sub_smul p q r l m n N μ
  change ((-1 : ℂ) ^ (N - 1) *
      (Matrix.tridiagonalMatrix
        (fun j ↦ (l (j + 2) : ℂ) - μ * (p (j + 2) : ℂ))
        (fun j ↦ (m (j + 1) : ℂ) - μ * (q (j + 1) : ℂ))
        (fun j ↦ (n (j + 1) : ℂ) - μ * (r (j + 1) : ℂ)) (N - 1)).det = 0) ↔ _
  rw [← hsub]
  have hpow_ne : ((-1 : ℂ) ^ (N - 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hX_det : (X.map Complex.ofRealHom).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (hX.map Complex.ofRealHom.mapMatrix)).ne_zero
  have hXinv_det : (X.map Complex.ofRealHom)⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hX_det
  have hWmap : (X⁻¹ * Y).map Complex.ofRealHom =
      (X.map Complex.ofRealHom)⁻¹ * Y.map Complex.ofRealHom := by
    rw [← Complex.ofRealHom.mapMatrix_apply, map_mul, Complex.ofRealHom.mapMatrix_apply,
      Complex.ofRealHom.mapMatrix_apply, map_inv_ofReal hX]
  have hXX : (X.map Complex.ofRealHom)⁻¹ * X.map Complex.ofRealHom = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hX_det)
  have hfac : μ • (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) - (X⁻¹ * Y).map Complex.ofRealHom =
      -(X.map Complex.ofRealHom)⁻¹ * (Y.map Complex.ofRealHom - μ • X.map Complex.ofRealHom) := by
    rw [hWmap, Matrix.mul_sub, Matrix.mul_smul, Matrix.neg_mul, Matrix.neg_mul, hXX, smul_neg,
      sub_neg_eq_add, add_comm, ← sub_eq_add_neg]
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, not_not, hfac, Matrix.det_mul, Matrix.det_neg, Fintype.card_fin]
  simp only [mul_eq_zero, hpow_ne, false_or, hXinv_det]
  rfl

private lemma backwardEuler_of_spectrum_re_pos {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hW_pos : ∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re) :
    IsUnit (1 + W) ∧ (∀ μ ∈ spectrum ℂ ((1 + W)⁻¹.map Complex.ofRealHom), ‖μ‖ < 1) ∧
      ((1 + W)⁻¹).IsSchurStable := by
  have h1W : IsUnit (1 + W) := isUnit_add_of_neg_one_not_mem_spectrum fun hneg1 ↦ by
    have hlt := hW_pos (-1) hneg1; norm_num at hlt
  have hspec : ∀ ν ∈ spectrum ℂ ((1 + W)⁻¹.map Complex.ofRealHom), ‖ν‖ < 1 := by
    intro ν hν
    rcases Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hν with ⟨v, hv_ne, hv⟩
    rw [map_inv_ofReal h1W, map_one_add_ofReal] at hv
    have hv_eq : (1 + W.map Complex.ofRealHom) *ᵥ (ν • v) = v := by
      rw [← hv, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (isUnit_map_one_add_det_ne_zero h1W)),
        Matrix.one_mulVec]
    have hν_ne : ν ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul, Matrix.mulVec_zero] at hv_eq; exact hv_ne hv_eq.symm
    have hW_vec : W.map Complex.ofRealHom *ᵥ v = (ν⁻¹ - 1) • v := by
      have h1 : ν • (v + W.map Complex.ofRealHom *ᵥ v) = v := by
        simpa [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.one_mulVec] using hv_eq
      have h2 := congrArg (ν⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hν_ne, one_smul] at h2
      rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]; exact h2
    have hre := hW_pos (ν⁻¹ - 1)
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hW_vec⟩)
    set μ := ν⁻¹ - 1
    have hsum : 1 + μ = ν⁻¹ := by simp [μ]
    have hν_eq : ν = (1 + μ)⁻¹ := by rw [hsum, inv_inv]
    rw [hν_eq, norm_inv]
    refine inv_lt_one_of_one_lt₀ ?_
    have hsq : (1 : ℝ) < ‖1 + μ‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
      nlinarith [sq_nonneg μ.re, sq_nonneg μ.im]
    nlinarith [norm_nonneg (1 + μ)]
  exact ⟨h1W, hspec, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hspec⟩

private lemma crankNicolson_of_spectrum_re_pos {m : ℕ} (W : Matrix (Fin m) (Fin m) ℝ)
    (hW_pos : ∀ μ ∈ spectrum ℂ (W.map Complex.ofRealHom), 0 < μ.re) :
    let Wtilde := (1 / 2 : ℝ) • W
    IsUnit (1 + Wtilde) ∧
      (∀ μ ∈ spectrum ℂ (((1 + Wtilde)⁻¹ * (1 - Wtilde)).map Complex.ofRealHom), ‖μ‖ < 1) ∧
      ((1 + Wtilde)⁻¹ * (1 - Wtilde)).IsSchurStable := by
  intro Wtilde
  have hWtilde_map : Wtilde.map Complex.ofRealHom = (1 / 2 : ℂ) • W.map Complex.ofRealHom := by
    ext i j; simp [Wtilde]
  have hWtilde_pos : ∀ μ ∈ spectrum ℂ (Wtilde.map Complex.ofRealHom), 0 < μ.re := fun μ hμ ↦ by
    rcases Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ with ⟨v, hv_ne, hv⟩
    rw [hWtilde_map, Matrix.smul_mulVec] at hv
    have hW_vec : W.map Complex.ofRealHom *ᵥ v = (2 * μ) • v := by
      simpa [smul_smul] using congrArg ((2 : ℂ) • ·) hv
    have hre := hW_pos (2 * μ)
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hW_vec⟩)
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at hre
    linarith
  have h1Wtilde : IsUnit (1 + Wtilde) := isUnit_add_of_neg_one_not_mem_spectrum fun hneg1 ↦ by
    have hlt := hWtilde_pos (-1) hneg1; norm_num at hlt
  have hspec :
      ∀ ν ∈ spectrum ℂ (((1 + Wtilde)⁻¹ * (1 - Wtilde)).map Complex.ofRealHom), ‖ν‖ < 1 := by
    intro ν hν
    rcases Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp hν with ⟨v, hv_ne, hv⟩
    have hmap_H : ((1 + Wtilde)⁻¹ * (1 - Wtilde)).map Complex.ofRealHom =
        (1 + Wtilde.map Complex.ofRealHom)⁻¹ * (1 - Wtilde.map Complex.ofRealHom) := by
      have h2 : (1 - Wtilde).map Complex.ofRealHom = 1 - Wtilde.map Complex.ofRealHom := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [← Complex.ofRealHom.mapMatrix_apply, map_mul, Complex.ofRealHom.mapMatrix_apply,
        Complex.ofRealHom.mapMatrix_apply, map_inv_ofReal h1Wtilde, map_one_add_ofReal, h2]
    rw [hmap_H, ← Matrix.mulVec_mulVec] at hv
    have hv_eq : (1 + Wtilde.map Complex.ofRealHom) *ᵥ (ν • v) =
        (1 - Wtilde.map Complex.ofRealHom) *ᵥ v := by
      rw [← hv, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (isUnit_map_one_add_det_ne_zero h1Wtilde)),
        Matrix.one_mulVec]
    have hv_comb : (1 + ν) • (Wtilde.map Complex.ofRealHom *ᵥ v) = (1 - ν) • v := by
      simp only [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
        smul_add] at hv_eq
      rw [add_smul, one_smul, sub_smul, one_smul, eq_sub_iff_add_eq]
      rw [eq_sub_iff_add_eq] at hv_eq
      abel_nf at hv_eq ⊢; exact hv_eq
    have h1ν_ne : 1 + ν ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hv_comb
      have hν1 : ν = -1 := by linear_combination h0
      have h2v : (2 : ℂ) • v = 0 := by
        simpa [hν1, show (1 : ℂ) - (-1) = 2 by ring] using hv_comb.symm
      exact hv_ne (by simpa using congrArg ((2 : ℂ)⁻¹ • ·) h2v)
    have hWtilde_vec : Wtilde.map Complex.ofRealHom *ᵥ v = ((1 - ν) / (1 + ν)) • v := by
      simpa [smul_smul, inv_mul_cancel₀ h1ν_ne, div_eq_inv_mul] using
        congrArg ((1 + ν)⁻¹ • ·) hv_comb
    have hre := hWtilde_pos ((1 - ν) / (1 + ν))
      (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hWtilde_vec⟩)
    set lam := (1 - ν) / (1 + ν)
    have h1lam_ne : 1 + lam ≠ 0 := fun h0 ↦ by
      have : (1 + lam).re = 0 := by rw [h0]; simp
      simp only [Complex.add_re, Complex.one_re] at this; linarith
    have hν_eq : ν = (1 - lam) / (1 + lam) := by
      dsimp only [lam]; field_simp [h1ν_ne, h1lam_ne]; ring
    rw [hν_eq, norm_div]
    refine (div_lt_one (norm_pos_iff.mpr h1lam_ne)).mpr ?_
    have hsq : ‖1 - lam‖ ^ 2 < ‖1 + lam‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
        Complex.add_re, Complex.add_im, neg_mul, mul_neg, neg_neg]
      nlinarith
    nlinarith [norm_nonneg (1 - lam), norm_nonneg (1 + lam)]
  exact ⟨h1Wtilde, hspec, Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr hspec⟩

/-- **Backward Euler compact stability.** If every root `μ` of `compactCharD1 p q r l m n N`
satisfies `0 < μ.re`, then `1 + W` is invertible, every complex eigenvalue of `(1 + W)⁻¹` has
modulus strictly less than `1`, and `(1 + W)⁻¹` is Schur stable. -/
theorem backwardEuler_compact_stability (p q r l m n : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hX : IsUnit (Matrix.tridiagonalMatrix
      (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)))
    (hpos : ∀ μ : ℂ, Polynomial.eval μ (compactCharD1 p q r l m n N) = 0 → 0 < μ.re) :
    let W := (Matrix.tridiagonalMatrix
        (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1))⁻¹ *
      Matrix.tridiagonalMatrix
        (fun j ↦ l (j + 2)) (fun j ↦ m (j + 1)) (fun j ↦ n (j + 1)) (N - 1)
    IsUnit (1 + W) ∧ (∀ μ ∈ spectrum ℂ ((1 + W)⁻¹.map Complex.ofRealHom), ‖μ‖ < 1) ∧
      ((1 + W)⁻¹).IsSchurStable := by
  intro W
  exact backwardEuler_of_spectrum_re_pos W fun μ hμ ↦
    hpos μ ((eval_compactCharD1_eq_zero_iff_mem_spectrum p q r l m n hN hX μ).mpr hμ)

/-- **Crank–Nicolson compact stability.** Under the same positive-real-part assumption on the
roots of `compactCharD1 p q r l m n N`, with `Wtilde = (1 / 2 : ℝ) • W`, `1 + Wtilde` is
invertible, every complex eigenvalue of `(1 + Wtilde)⁻¹ * (1 - Wtilde)` has modulus strictly less
than `1`, and `(1 + Wtilde)⁻¹ * (1 - Wtilde)` is Schur stable. -/
theorem crankNicolson_compact_stability (p q r l m n : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hX : IsUnit (Matrix.tridiagonalMatrix
      (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1)))
    (hpos : ∀ μ : ℂ, Polynomial.eval μ (compactCharD1 p q r l m n N) = 0 → 0 < μ.re) :
    let Wtilde := (1 / 2 : ℝ) • ((Matrix.tridiagonalMatrix
        (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (N - 1))⁻¹ *
      Matrix.tridiagonalMatrix
        (fun j ↦ l (j + 2)) (fun j ↦ m (j + 1)) (fun j ↦ n (j + 1)) (N - 1))
    IsUnit (1 + Wtilde) ∧
      (∀ μ ∈ spectrum ℂ (((1 + Wtilde)⁻¹ * (1 - Wtilde)).map Complex.ofRealHom), ‖μ‖ < 1) ∧
      ((1 + Wtilde)⁻¹ * (1 - Wtilde)).IsSchurStable := by
  intro Wtilde
  exact crankNicolson_of_spectrum_re_pos _ fun μ hμ ↦
    hpos μ ((eval_compactCharD1_eq_zero_iff_mem_spectrum p q r l m n hN hX μ).mpr hμ)

/-- **Non-vacuity witness (`N = 3`).** Explicit `2 × 2` tridiagonal compact-scheme coefficients
(`c = 1, δz = 1, δv = 1`) satisfy `IsUnit X`, positive real parts for all roots of `D_3^1`, and
therefore both Backward Euler and Crank–Nicolson Schur stability. -/
theorem exists_nonvacuous_compact_stability_witness :
    let p : ℕ → ℝ := fun _ ↦ 1 / 8
    let q : ℕ → ℝ := fun _ ↦ 5 / 6
    let r : ℕ → ℝ := fun _ ↦ 1 / 24
    let l : ℕ → ℝ := fun _ ↦ -19 / 12
    let m : ℕ → ℝ := fun _ ↦ 13 / 6
    let n : ℕ → ℝ := fun _ ↦ -7 / 12
    let X := Matrix.tridiagonalMatrix
      (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) 2
    let Y := Matrix.tridiagonalMatrix
      (fun j ↦ l (j + 2)) (fun j ↦ m (j + 1)) (fun j ↦ n (j + 1)) 2
    let W := X⁻¹ * Y
    let Wtilde := (1 / 2 : ℝ) • W
    IsUnit X ∧
      (∀ μ : ℂ, Polynomial.eval μ (compactCharD1 p q r l m n 3) = 0 → 0 < μ.re) ∧
      ((1 + W)⁻¹).IsSchurStable ∧
      ((1 + Wtilde)⁻¹ * (1 - Wtilde)).IsSchurStable := by
  intro p q r l m n X Y W Wtilde
  have hXdet : X.det = 397 / 576 := by
    have hX0 : X = Matrix.tridiagonalMatrix
        (fun j ↦ p (j + 2)) (fun j ↦ q (j + 1)) (fun j ↦ r (j + 1)) (0 + 2) := rfl
    rw [hX0, Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_one,
      Matrix.det_tridiagonalMatrix_zero]
    simp [p, q, r]; norm_num
  have hX : IsUnit X := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hXdet]; norm_num
  have hpos : ∀ μ : ℂ, Polynomial.eval μ (compactCharD1 p q r l m n 3) = 0 → 0 < μ.re := by
    intro μ hμ; rw [eval_compactCharD1, compactPolyD1_three] at hμ
    dsimp only [p, q, r, l, m, n] at hμ
    push_cast at hμ
    have hquad : (397 : ℂ) * μ ^ 2 - 2160 * μ + 2172 = 0 := by linear_combination 576 * hμ
    have hre := congrArg Complex.re hquad; have him := congrArg Complex.im hquad
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, add_zero, Complex.zero_im] at hre him
    by_cases him0 : μ.im = 0
    · rw [him0, mul_zero, sub_zero] at hre; by_contra! hle; nlinarith
    · have hfac : (397 * (2 * μ.re) - 2160) * μ.im = 0 := by linarith [him]
      have hre_eq : 397 * (2 * μ.re) - 2160 = 0 := (mul_eq_zero.mp hfac).resolve_right him0
      linarith
  exact ⟨hX, hpos, (backwardEuler_compact_stability p q r l m n (N := 3) (by decide) hX hpos).2.2,
    (crankNicolson_compact_stability p q r l m n (N := 3) (by decide) hX hpos).2.2⟩

end Stability

/-! ### 2. PDE Bridges and Errata Counterexamples -/

section PdeBridgesAndErrata

private lemma mul_inv_mul_eq_inv_mul_pde {n : Type*} [Fintype n] [DecidableEq n]
    {X B C : Matrix n n ℝ} (hXB : IsUnit (X * B)) (hB : IsUnit B) :
    (X * B)⁻¹ * (X * C) = B⁻¹ * C := by
  have hU1 := (Matrix.isUnit_iff_isUnit_det _).mp hXB
  have hU2 := (Matrix.isUnit_iff_isUnit_det _).mp hB
  calc (X * B)⁻¹ * (X * C)
      = (X * B)⁻¹ * ((X * B) * (B⁻¹ * C)) := by
          rw [Matrix.mul_assoc X B (B⁻¹ * C), ← Matrix.mul_assoc B B⁻¹ C,
            Matrix.mul_nonsing_inv _ hU2, Matrix.one_mul]
    _ = B⁻¹ * C := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU1, Matrix.one_mul]

private lemma eq_inv_mulVec_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (u v : Fin n → ℝ) : A *ᵥ u = v ↔ u = A⁻¹ *ᵥ v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  constructor
  · intro h
    have := congrArg (A⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at this
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Characteristic polynomial `D_N^1(λ)` attached to a `CompactConvDiffPDE`. -/
noncomputable def CompactConvDiffPDE.compactCharD1 (P : CompactConvDiffPDE) (N : ℕ)
    (dv : ℝ) : ℂ[X] :=
  Papers.arxiv_2209_02873.compactCharD1 (P.pCoeff N dv) (P.qCoeff N dv) (P.rCoeff N dv)
    (P.lCoeff N) (P.mCoeff N) (P.nCoeff N) N

/-- Definitional unfolding of `CompactConvDiffPDE.compactCharD1`. -/
theorem CompactConvDiffPDE.compactCharD1_def (P : CompactConvDiffPDE) (N : ℕ) (dv : ℝ) :
    P.compactCharD1 N dv =
      Papers.arxiv_2209_02873.compactCharD1 (P.pCoeff N dv) (P.qCoeff N dv) (P.rCoeff N dv)
        (P.lCoeff N) (P.mCoeff N) (P.nCoeff N) N := by rfl

/-- For `N ≥ 2` and invertible `P.compactMatX N dv`, `μ : ℂ` is a root of `P.compactCharD1 N dv`
iff `μ ∈ spectrum ℂ ((P.compactMatW N dv).map Complex.ofRealHom)`. -/
theorem CompactConvDiffPDE.eval_compactCharD1_eq_zero_iff_mem_spectrum
    (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N) {dv : ℝ}
    (hX : IsUnit (P.compactMatX N dv)) (μ : ℂ) :
    Polynomial.eval μ (P.compactCharD1 N dv) = 0 ↔
      μ ∈ spectrum ℂ ((P.compactMatW N dv).map Complex.ofRealHom) := by
  rw [P.compactCharD1_def, P.compactMatW_def, P.compactMatX_def, P.compactMatY_def]
  exact Papers.arxiv_2209_02873.eval_compactCharD1_eq_zero_iff_mem_spectrum
    (P.pCoeff N dv) (P.qCoeff N dv) (P.rCoeff N dv) (P.lCoeff N) (P.mCoeff N) (P.nCoeff N)
    hN (by simpa [P.compactMatX_def] using hX) μ

/-- **Backward Euler PDE stability and scheme bridge.** If `N ≥ 2`, `dv ≠ 0`,
`P.compactMatX N dv` is invertible, and every root `μ` of `P.compactCharD1 N dv` satisfies
`0 < μ.re`, then `1 + W` and `X + Y` are invertible, `(X + Y)⁻¹ * X = (1 + W)⁻¹`,
`((1 + W)⁻¹)` is Schur stable, and `IsCompactSchemeStep P N dv 1` rewrites into the explicit
amplification update `U^{m+1} = (1 + W)⁻¹ U^m + (X + Y)⁻¹ F^m`. -/
theorem backwardEuler_compact_stability_pde (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N)
    {dv : ℝ} (hdv : dv ≠ 0) (hX : IsUnit (P.compactMatX N dv))
    (hpos : ∀ μ : ℂ, Polynomial.eval μ (P.compactCharD1 N dv) = 0 → 0 < μ.re) :
    IsUnit (1 + P.compactMatW N dv) ∧
      IsUnit (P.compactMatX N dv + P.compactMatY N dv) ∧
      (P.compactMatX N dv + P.compactMatY N dv)⁻¹ * P.compactMatX N dv =
        (1 + P.compactMatW N dv)⁻¹ ∧
      (∀ μ ∈ spectrum ℂ (((1 + P.compactMatW N dv)⁻¹).map Complex.ofRealHom), ‖μ‖ < 1) ∧
      ((1 + P.compactMatW N dv)⁻¹).IsSchurStable ∧
      ∀ h1 h2 m uPrev uNext,
        uPrev 0 = h1 (m * dv) → uPrev N = h2 (m * dv) →
        uNext 0 = h1 ((m + 1) * dv) → uNext N = h2 ((m + 1) * dv) →
          (IsCompactSchemeStep P N dv 1 h1 h2 m uPrev uNext ↔
            interiorGridVec N uNext =
              (1 + P.compactMatW N dv)⁻¹ *ᵥ interiorGridVec N uPrev +
                (P.compactMatX N dv + P.compactMatY N dv)⁻¹ *ᵥ
                  P.backwardEulerForcingVec N dv h1 h2 m) := by
  have hcore := backwardEuler_compact_stability (P.pCoeff N dv) (P.qCoeff N dv) (P.rCoeff N dv)
    (P.lCoeff N) (P.mCoeff N) (P.nCoeff N) hN (by simpa [P.compactMatX_def] using hX)
    (by simpa [P.compactCharD1_def] using hpos)
  dsimp only at hcore
  rw [← P.compactMatX_def, ← P.compactMatY_def, ← P.compactMatW_def] at hcore
  rcases hcore with ⟨h1W, hspec, hschur⟩
  have hXdet := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hXW : P.compactMatX N dv * P.compactMatW N dv = P.compactMatY N dv := by
    rw [P.compactMatW_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXdet, Matrix.one_mul]
  have hfac : P.compactMatX N dv + P.compactMatY N dv =
      P.compactMatX N dv * (1 + P.compactMatW N dv) := by
    rw [Matrix.mul_add, Matrix.mul_one, hXW]
  have hXY : IsUnit (P.compactMatX N dv + P.compactMatY N dv) := hfac ▸ hX.mul h1W
  have hamp : (P.compactMatX N dv + P.compactMatY N dv)⁻¹ * P.compactMatX N dv =
      (1 + P.compactMatW N dv)⁻¹ := by
    rw [hfac]
    simpa using mul_inv_mul_eq_inv_mul_pde (C := 1) (hfac ▸ hXY) h1W
  have hinv_eq : (1 + P.compactMatW N dv)⁻¹ * (P.compactMatX N dv)⁻¹ =
      (P.compactMatX N dv + P.compactMatY N dv)⁻¹ := by
    rw [hfac, Matrix.mul_inv_rev]
  refine ⟨h1W, hXY, hamp, hspec, hschur, fun h1 h2 m uPrev uNext hb0 hbN hn0 hnN ↦ ?_⟩
  rw [isCompactSchemeStep_backwardEuler_iff_matW_eq P hN hdv hX h1 h2 m uPrev uNext
    hb0 hbN hn0 hnN, eq_inv_mulVec_iff h1W, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv_eq]

/-- **Crank–Nicolson PDE stability and scheme bridge.** Under the same positive-real-part
assumption on `P.compactCharD1 N dv`, `W̃`, `1 + W̃`, and `X + Ỹ` are invertible,
`(1 + W̃)⁻¹ * (1 - W̃)` is Schur stable, and `IsCompactSchemeStep P N dv (1 / 2)` rewrites into
`U^{m+1} = (1 + W̃)⁻¹ (1 - W̃) U^m + (X + Ỹ)⁻¹ F̃^m`. -/
theorem crankNicolson_compact_stability_pde (P : CompactConvDiffPDE) {N : ℕ} (hN : 2 ≤ N)
    {dv : ℝ} (hdv : dv ≠ 0) (hX : IsUnit (P.compactMatX N dv))
    (hpos : ∀ μ : ℂ, Polynomial.eval μ (P.compactCharD1 N dv) = 0 → 0 < μ.re) :
    IsUnit (P.compactMatWTilde N dv) ∧
      IsUnit (1 + P.compactMatWTilde N dv) ∧
      IsUnit (P.compactMatX N dv + P.compactMatYTilde N dv) ∧
      (∀ μ ∈ spectrum ℂ (((1 + P.compactMatWTilde N dv)⁻¹ *
        (1 - P.compactMatWTilde N dv)).map Complex.ofRealHom), ‖μ‖ < 1) ∧
      ((1 + P.compactMatWTilde N dv)⁻¹ * (1 - P.compactMatWTilde N dv)).IsSchurStable ∧
      ∀ h1 h2 m uPrev uNext,
        uPrev 0 = h1 (m * dv) → uPrev N = h2 (m * dv) →
        uNext 0 = h1 ((m + 1) * dv) → uNext N = h2 ((m + 1) * dv) →
          (IsCompactSchemeStep P N dv (1 / 2) h1 h2 m uPrev uNext ↔
            interiorGridVec N uNext =
              ((1 + P.compactMatWTilde N dv)⁻¹ * (1 - P.compactMatWTilde N dv)) *ᵥ
                  interiorGridVec N uPrev +
                (P.compactMatX N dv + P.compactMatYTilde N dv)⁻¹ *ᵥ
                  P.crankNicolsonForcingVec N dv h1 h2 m) := by
  have hcore := crankNicolson_compact_stability (P.pCoeff N dv) (P.qCoeff N dv) (P.rCoeff N dv)
    (P.lCoeff N) (P.mCoeff N) (P.nCoeff N) hN (by simpa [P.compactMatX_def] using hX)
    (by simpa [P.compactCharD1_def] using hpos)
  dsimp only at hcore
  rw [← P.compactMatX_def, ← P.compactMatY_def, ← P.compactMatW_def,
    ← P.compactMatWTilde_eq_half_mul] at hcore
  rcases hcore with ⟨h1Wt, hspec, hschur⟩
  have hW_unit : IsUnit (P.compactMatWTilde N dv) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    have hdetC : ((P.compactMatWTilde N dv).map Complex.ofRealHom).det = 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetC
    have hW0 : (P.compactMatW N dv).map Complex.ofRealHom *ᵥ v = (0 : ℂ) • v := by
      have hmap : (P.compactMatW N dv).map Complex.ofRealHom =
          (2 : ℂ) • ((P.compactMatWTilde N dv).map Complex.ofRealHom) := by
        ext i j; simp [P.compactMatWTilde_eq_half_mul]
      rw [hmap, Matrix.smul_mulVec, hv0, smul_zero, zero_smul]
    have hmem : (0 : ℂ) ∈ spectrum ℂ ((P.compactMatW N dv).map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hW0⟩
    have hre := hpos 0 ((P.eval_compactCharD1_eq_zero_iff_mem_spectrum hN hX 0).mpr hmem)
    norm_num at hre
  have hXdet := (Matrix.isUnit_iff_isUnit_det _).mp hX
  have hXWt : P.compactMatX N dv * P.compactMatWTilde N dv = P.compactMatYTilde N dv := by
    rw [P.compactMatWTilde_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hXdet, Matrix.one_mul]
  have hfac : P.compactMatX N dv + P.compactMatYTilde N dv =
      P.compactMatX N dv * (1 + P.compactMatWTilde N dv) := by
    rw [Matrix.mul_add, Matrix.mul_one, hXWt]
  have hXYt : IsUnit (P.compactMatX N dv + P.compactMatYTilde N dv) := hfac ▸ hX.mul h1Wt
  have hinv_eq : (1 + P.compactMatWTilde N dv)⁻¹ * (P.compactMatX N dv)⁻¹ =
      (P.compactMatX N dv + P.compactMatYTilde N dv)⁻¹ := by
    rw [hfac, Matrix.mul_inv_rev]
  refine ⟨hW_unit, h1Wt, hXYt, hspec, hschur, fun h1 h2 m uPrev uNext hb0 hbN hn0 hnN ↦ ?_⟩
  rw [isCompactSchemeStep_crankNicolson_iff_matWTilde_eq P hN hdv hX h1 h2 m uPrev uNext
    hb0 hbN hn0 hnN, eq_inv_mulVec_iff h1Wt, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hinv_eq]

private lemma bench3_vals :
    paperBenchmarkPDE.qCoeff 3 (1 / 10) 1 = 25 / 3 ∧
      paperBenchmarkPDE.rCoeff 3 (1 / 10) 1 = 5 / 16 ∧
      paperBenchmarkPDE.pCoeff 3 (1 / 10) 2 = 5 / 4 ∧
      paperBenchmarkPDE.qCoeff 3 (1 / 10) 2 = 25 / 3 ∧
      paperBenchmarkPDE.lCoeff 3 2 = -649 / 24 ∧
      paperBenchmarkPDE.mCoeff 3 1 = 187 / 6 ∧
      paperBenchmarkPDE.nCoeff 3 1 = -1309 / 96 ∧
      paperBenchmarkPDE.mCoeff 3 2 = 295 / 6 := by
  have hq1 : paperBenchmarkPDE.qCoeff 3 (1 / 10) 1 = 25 / 3 := by
    rw [CompactConvDiffPDE.qCoeff_def]; norm_num
  have hq2 : paperBenchmarkPDE.qCoeff 3 (1 / 10) 2 = 25 / 3 := by
    rw [CompactConvDiffPDE.qCoeff_def]; norm_num
  have hg1 : paperBenchmarkPDE.gammaCoeff 3 1 = 15 / 4 := by
    rw [paperBenchmarkPDE_gammaCoeff (by decide) (by decide)]; norm_num
  have hg2 : paperBenchmarkPDE.gammaCoeff 3 2 = 3 := by
    rw [paperBenchmarkPDE_gammaCoeff (by decide) (by decide)]; norm_num
  have hr1 : paperBenchmarkPDE.rCoeff 3 (1 / 10) 1 = 5 / 16 := by
    rw [CompactConvDiffPDE.rCoeff_def, paperBenchmarkPDE_dz, hg1]; norm_num
  have hp2 : paperBenchmarkPDE.pCoeff 3 (1 / 10) 2 = 5 / 4 := by
    rw [CompactConvDiffPDE.pCoeff_def, paperBenchmarkPDE_dz, hg2]; norm_num
  have ha : paperBenchmarkPDE.a = fun z ↦ z + 1 := rfl
  have hb : paperBenchmarkPDE.b = fun z ↦ (z + 1) ^ 2 := rfl
  have hz1 : paperBenchmarkPDE.zetaCoeff 3 1 = 187 / 144 := by
    rw [CompactConvDiffPDE.zetaCoeff_def, ha, hb]
    simp [paperBenchmarkPDE_dz, paperBenchmarkPDE_gridPoint, centralDiff1_apply,
      centralDiff2_apply]
    norm_num
  have ha1 : paperBenchmarkPDE.alphaCoeff 3 1 = 187 / 108 := by
    rw [CompactConvDiffPDE.alphaCoeff_def, ha, hb]
    simp [paperBenchmarkPDE_dz, paperBenchmarkPDE_gridPoint, centralDiff1_apply,
      centralDiff2_apply]
    norm_num
  have hz2 : paperBenchmarkPDE.zetaCoeff 3 2 = 59 / 36 := by
    rw [CompactConvDiffPDE.zetaCoeff_def, ha, hb]
    simp [paperBenchmarkPDE_dz, paperBenchmarkPDE_gridPoint, centralDiff1_apply,
      centralDiff2_apply]
    norm_num
  have ha2 : paperBenchmarkPDE.alphaCoeff 3 2 = 295 / 108 := by
    rw [CompactConvDiffPDE.alphaCoeff_def, ha, hb]
    simp [paperBenchmarkPDE_dz, paperBenchmarkPDE_gridPoint, centralDiff1_apply,
      centralDiff2_apply]
    norm_num
  have hl2 : paperBenchmarkPDE.lCoeff 3 2 = -649 / 24 := by
    rw [CompactConvDiffPDE.lCoeff_def, hz2, ha2, paperBenchmarkPDE_dz]; norm_num
  have hm1 : paperBenchmarkPDE.mCoeff 3 1 = 187 / 6 := by
    rw [CompactConvDiffPDE.mCoeff_def, ha1, paperBenchmarkPDE_dz]; norm_num
  have hn1 : paperBenchmarkPDE.nCoeff 3 1 = -1309 / 96 := by
    rw [CompactConvDiffPDE.nCoeff_def, hz1, ha1, paperBenchmarkPDE_dz]; norm_num
  have hm2 : paperBenchmarkPDE.mCoeff 3 2 = 295 / 6 := by
    rw [CompactConvDiffPDE.mCoeff_def, ha2, paperBenchmarkPDE_dz]; norm_num
  exact ⟨hq1, hr1, hp2, hq2, hl2, hm1, hn1, hm2⟩

/-- Instantiation of `backwardEuler_compact_stability_pde` and `crankNicolson_compact_stability_pde`
on `paperBenchmarkPDE` at `N = 3`, `dv = 1 / 10`. -/
theorem paperBenchmarkPDE_compact_stability_three :
    IsUnit (paperBenchmarkPDE.compactMatX 3 (1 / 10)) ∧
      (∀ μ : ℂ, Polynomial.eval μ (paperBenchmarkPDE.compactCharD1 3 (1 / 10)) = 0 → 0 < μ.re) ∧
      ((1 + paperBenchmarkPDE.compactMatW 3 (1 / 10))⁻¹).IsSchurStable ∧
      ((1 + paperBenchmarkPDE.compactMatWTilde 3 (1 / 10))⁻¹ *
        (1 - paperBenchmarkPDE.compactMatWTilde 3 (1 / 10))).IsSchurStable := by
  have hX : IsUnit (paperBenchmarkPDE.compactMatX 3 (1 / 10)) :=
    (paperBenchmarkPDE_compactMatX_isStrictlyRowDiagDominant (by decide) (by norm_num)).2
  have hpos : ∀ μ : ℂ,
      Polynomial.eval μ (paperBenchmarkPDE.compactCharD1 3 (1 / 10)) = 0 → 0 < μ.re := by
    intro μ hμ
    rw [CompactConvDiffPDE.compactCharD1_def, eval_compactCharD1, compactPolyD1_three] at hμ
    rcases bench3_vals with ⟨hq1, hr1, hp2, hq2, hl2, hm1, hn1, hm2⟩
    rw [hq1, hr1, hp2, hq2, hl2, hm1, hn1, hm2] at hμ
    push_cast at hμ
    have hquad : (159100 : ℂ) * μ ^ 2 - 1601140 * μ + 2681019 = 0 := by
      linear_combination 2304 * hμ
    have hre := congrArg Complex.re hquad
    have him := congrArg Complex.im hquad
    simp only [sq, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, add_zero, Complex.zero_im] at hre him
    by_cases him0 : μ.im = 0
    · rw [him0, mul_zero, sub_zero] at hre; by_contra! hle; nlinarith
    · have hfac : (159100 * (2 * μ.re) - 1601140) * μ.im = 0 := by linarith [him]
      have hre_eq : 159100 * (2 * μ.re) - 1601140 = 0 := (mul_eq_zero.mp hfac).resolve_right him0
      linarith
  have hbe :=
    backwardEuler_compact_stability_pde paperBenchmarkPDE (by decide) (by norm_num) hX hpos
  have hcn :=
    crankNicolson_compact_stability_pde paperBenchmarkPDE (by decide) (by norm_num) hX hpos
  exact ⟨hX, hpos, hbe.2.2.2.2.1, hcn.2.2.2.2.1⟩

/-- Counterexample showing scalar-set branch collapse when `-B₁ = -C₁`: for
`P = constCoeffPDE 1 one_pos 0 2 (by norm_num)`, `N = 2`, `dv = 1`, and `μ = 90 / 17`, the
recurrence entries satisfy `-B₁ = -C₁ = 229 / 102`, so `{-B₁, -C₁} : Finset ℂ` has cardinality
`1 < 2 = Nat.fib 3` and no scalar map `s₀ : ℂ → ℂ` satisfies both `s₀ (-C₁) = 1` and
`s₀ (-B₁) = 0`. -/
theorem lem2_scalar_set_collapse_counterexample :
    let P := constCoeffPDE 1 one_pos 0 2 (by norm_num)
    let μ : ℂ := 90 / 17
    let B₁ : ℂ := (P.mCoeff 2 1 : ℂ) - μ * (P.qCoeff 2 1 1 : ℂ)
    let C₁ : ℂ := (P.lCoeff 2 1 : ℂ) - μ * (P.pCoeff 2 1 1 : ℂ)
    (-B₁) = (-C₁) ∧ ({-B₁, -C₁} : Finset ℂ).card < Nat.fib 3 ∧
      ¬ (∃ s₀ : ℂ → ℂ, s₀ (-C₁) = 1 ∧ s₀ (-B₁) = 0) := by
  intro P μ B₁ C₁
  have hdz : P.dz 2 = 1 := by rw [constCoeffPDE_dz]; norm_num
  have hp1 : P.pCoeff 2 1 1 = 1 / 8 := by rw [constCoeffPDE_pCoeff, hdz, constC1_def]; norm_num
  have hq1 : P.qCoeff 2 1 1 = 5 / 6 := by rw [constCoeffPDE_qCoeff, constC2_def]; norm_num
  have hl1 : P.lCoeff 2 1 = -19 / 12 := by rw [constCoeffPDE_lCoeff, hdz, constY1_def]; norm_num
  have hm1 : P.mCoeff 2 1 = 13 / 6 := by rw [constCoeffPDE_mCoeff, hdz, constY2_def]; norm_num
  have hBC : -B₁ = -C₁ := by
    dsimp [B₁, C₁, μ]; rw [hp1, hq1, hl1, hm1]; push_cast; norm_num
  refine ⟨hBC, ?_, fun ⟨s₀, h1, h0⟩ ↦ by rw [← hBC, h0] at h1; norm_num at h1⟩
  rw [hBC, Finset.pair_eq_singleton, Finset.card_singleton]; decide

/-- Counterexample showing degenerate recurrence dimension when `A₁ = 0` and `B₁ ≠ 0`: for
`P = constCoeffPDE 1 one_pos 0 2 (by norm_num)`, `N = 2`, `dv = 1`, and `μ = -14`, the leading
coefficient `A₁ = n₁ - μ r₁` vanishes while `B₁ = m₁ - μ q₁ = 83 / 6 ≠ 0`, so any two solutions
`β', β'' : Fin 3 → ℂ` of `C₁ β₀ + B₁ β₁ + A₁ β₂ = 0` with `β' 0 = 1` and `β'' 0 = 1` satisfy
`β' 1 = β'' 1`. -/
theorem real_part_v_proof_step_counterexample :
    let P := constCoeffPDE 1 one_pos 0 2 (by norm_num)
    let μ : ℂ := -14
    let A₁ : ℂ := (P.nCoeff 2 1 : ℂ) - μ * (P.rCoeff 2 1 1 : ℂ)
    let B₁ : ℂ := (P.mCoeff 2 1 : ℂ) - μ * (P.qCoeff 2 1 1 : ℂ)
    let C₁ : ℂ := (P.lCoeff 2 1 : ℂ) - μ * (P.pCoeff 2 1 1 : ℂ)
    A₁ = 0 ∧ B₁ ≠ 0 ∧
      ∀ β' β'' : Fin 3 → ℂ,
        C₁ * β' 0 + B₁ * β' 1 + A₁ * β' 2 = 0 →
        C₁ * β'' 0 + B₁ * β'' 1 + A₁ * β'' 2 = 0 →
        β' 0 = 1 → β'' 0 = 1 → β' 1 = β'' 1 := by
  intro P μ A₁ B₁ C₁
  have hdz : P.dz 2 = 1 := by rw [constCoeffPDE_dz]; norm_num
  have hq1 : P.qCoeff 2 1 1 = 5 / 6 := by rw [constCoeffPDE_qCoeff, constC2_def]; norm_num
  have hr1 : P.rCoeff 2 1 1 = 1 / 24 := by rw [constCoeffPDE_rCoeff, hdz, constC3_def]; norm_num
  have hm1 : P.mCoeff 2 1 = 13 / 6 := by rw [constCoeffPDE_mCoeff, hdz, constY2_def]; norm_num
  have hn1 : P.nCoeff 2 1 = -7 / 12 := by rw [constCoeffPDE_nCoeff, hdz, constY3_def]; norm_num
  have hA0 : A₁ = 0 := by dsimp [A₁, μ]; rw [hn1, hr1]; push_cast; norm_num
  have hB0 : B₁ ≠ 0 := by dsimp [B₁, μ]; rw [hm1, hq1]; push_cast; norm_num
  refine ⟨hA0, hB0, fun β' β'' h1 h2 hb' hb'' ↦ ?_⟩
  rw [hA0, hb', mul_one, zero_mul, add_zero] at h1
  rw [hA0, hb'', mul_one, zero_mul, add_zero] at h2
  have hdiff : B₁ * (β' 1 - β'' 1) = 0 := by linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hB0)

end PdeBridgesAndErrata

end Papers.arxiv_2209_02873
