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

public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import Papers.arxiv_2209_02873.ConstantCoeffSpectrum
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SchemeMatrixEquiv
public import Papers.arxiv_2209_02873.SpecialPDEs

import PaperLib.LinearAlgebra.Matrix.DiagDominant
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Unconditional Constant-Coefficient Stability, PDE Rescaling, and Errata Counterexamples

Unconditional Backward Euler and Crank–Nicolson Schur stability for the constant-coefficient
compact scheme, PDE
rescaling (`\label{eq:oned_main_equation1}` to `\label{eq:oned_main_equation_2}`), scheme stencil
bridges, boundary-regime witnesses (`dz = 12`, `dz = 2`), and Section 3 errata counterexamples.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `isUnit_one_add_constMatW1`, `isUnit_constMatX1_add_constMatY1`, `backwardEuler_amp_eq`,
  `norm_lt_one_of_mem_spectrum_inv_one_add_constMatW1`, `isSchurStable_inv_one_add_constMatW1`,
  `spectralRadius_inv_one_add_constMatW1_lt_one`, `isSchurStable_backwardEuler_const`.
* `isUnit_one_add_constMatWTilde1`, `isUnit_constMatX1_add_constMatYTilde1`,
  `crankNicolson_amp_eq`, `norm_lt_one_of_mem_spectrum_crankNicolson`,
  `isSchurStable_crankNicolson_const`, `spectralRadius_crankNicolson_const_lt_one`,
  `isUnit_and_isSchurStable_crankNicolson_const`.
* `witness_non_diag_dominant_dz_twelve`, `witness_superdiag_zero_dz_two`.
* `constCoeff_pde_rescaling`, `constMatW1_eq_compactMatW`,
  `constMatWTilde1_eq_compactMatWTilde`, `isCompactSchemeStep_backwardEuler_const_iff`,
  `isCompactSchemeStep_crankNicolson_const_iff`.
* `eq_lemma_1_neg_B_counterexample`, `constMatX1_not_rowDiagDominant_dz_twelve`,
  `constCoeff_A_eq_zero_eigenvalue_counterexample`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 3:
  - `\label{eq:oned_main_equation1}`, `\label{eq:oned_main_equation_2}` ->
    `constCoeff_pde_rescaling`
  - `\label{eq:w_B}`, `\label{lemma:stability_B}` -> `isSchurStable_backwardEuler_const`,
    `isCompactSchemeStep_backwardEuler_const_iff`
  - `\label{eq:w}`, `\label{lemma:stability}` -> `isUnit_and_isSchurStable_crankNicolson_const`,
    `isCompactSchemeStep_crankNicolson_const_iff`

## Formalization Notes

1. `\label{eq:lemma_1}` (line 586) flips to `cos φ - i sin φ` when `B < 0`
   (`eq_lemma_1_neg_B_counterexample`).
2. `X₁` fails row diagonal dominance for `dz ≥ 10` (`constMatX1_not_rowDiagDominant_dz_twelve`).
3. At the real root of `dz³ - 12 dz² + 72 dz - 144 = 0`, `λ = y₂ / c₂` yields `A = B = 0` as
   an actual eigenvalue (`constCoeff_A_eq_zero_eigenvalue_counterexample`).
-/

public section

namespace Papers.arxiv_2209_02873

open scoped Matrix

/-! ### 1. Unconditional stability of Backward Euler and Crank–Nicolson compact schemes -/

section Stability

private lemma norm_inv_one_add_lt_one_of_re_pos {z : ℂ} (hz : 0 < z.re) : ‖(1 + z)⁻¹‖ < 1 := by
  have hsq : 1 < ‖1 + z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hnorm_gt : 1 < ‖1 + z‖ := by nlinarith [norm_nonneg (1 + z)]
  rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hnorm_gt

private lemma norm_one_sub_div_one_add_lt_one_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    ‖(1 - z) / (1 + z)‖ < 1 := by
  have hsq : ‖1 - z‖ ^ 2 < ‖1 + z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
      Complex.add_re, Complex.add_im, zero_sub, zero_add]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  have hpos : 0 < ‖1 + z‖ := by
    have hnorm_sq : 0 < ‖1 + z‖ ^ 2 := lt_of_le_of_lt (sq_nonneg _) hsq
    exact lt_of_le_of_ne (norm_nonneg _) (fun h ↦ by simp [← h] at hnorm_sq)
  have hlt : ‖1 - z‖ < ‖1 + z‖ := by nlinarith [norm_nonneg (1 - z)]
  rw [norm_div]; exact (div_lt_one hpos).mpr hlt

private theorem isUnit_one_add_of_re_pos_spectrum {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hspec : ∀ lam ∈ spectrum ℂ (A.map Complex.ofRealHom), 0 < lam.re) :
    IsUnit (1 + A) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet0
  have hdetℂ : ((1 + A).map Complex.ofRealHom).det = 0 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet0, map_zero]
  obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetℂ
  have hA_mul : (A.map Complex.ofRealHom) *ᵥ v = (-1 : ℂ) • v := by
    have hmap : (1 + A).map Complex.ofRealHom = (1 : Matrix n n ℂ) + A.map Complex.ofRealHom := by
      simp [Matrix.map_add]
    rw [hmap, Matrix.add_mulVec, Matrix.one_mulVec] at hv_eq
    calc (A.map Complex.ofRealHom) *ᵥ v = -v := eq_neg_of_add_eq_zero_right hv_eq
      _ = (-1 : ℂ) • v := by simp
  have hre := hspec (-1) (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hA_mul⟩)
  norm_num at hre

private lemma mul_inv_mul_eq_inv_mul {n : Type*} [Fintype n] [DecidableEq n]
    {X B C : Matrix n n ℝ} (hXB : IsUnit (X * B)) (hB : IsUnit B) :
    (X * B)⁻¹ * (X * C) = B⁻¹ * C := by
  have hU1 := (Matrix.isUnit_iff_isUnit_det _).mp hXB
  have hU2 := (Matrix.isUnit_iff_isUnit_det _).mp hB
  calc (X * B)⁻¹ * (X * C)
      = (X * B)⁻¹ * ((X * B) * (B⁻¹ * C)) := by
          rw [Matrix.mul_assoc X B (B⁻¹ * C), ← Matrix.mul_assoc B B⁻¹ C,
            Matrix.mul_nonsing_inv _ hU2, Matrix.one_mul]
    _ = B⁻¹ * C := by rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hU1, Matrix.one_mul]

/-- `1 + W₁` is invertible (`IsUnit`) for all `c > 0`, `dz > 0`, `dv > 0`, and `2 ≤ N`. -/
theorem isUnit_one_add_constMatW1 {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz) (hdv : 0 < dv)
    {N : ℕ} (hN : 2 ≤ N) : IsUnit (1 + constMatW1 c dz dv N) :=
  isUnit_one_add_of_re_pos_spectrum fun _ hlam ↦
    re_pos_of_mem_spectrum_constMatW1 hc hdz hdv hN hlam

/-- `X₁ + Y₁` is invertible (`IsUnit`) for all `c > 0`, `dz > 0`, `dv > 0`, and `2 ≤ N`. -/
theorem isUnit_constMatX1_add_constMatY1 {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (constMatX1 dz dv N + constMatY1 c dz N) := by
  have hfac : constMatX1 dz dv N + constMatY1 c dz N =
      constMatX1 dz dv N * (1 + constMatW1 c dz dv N) := by
    rw [Matrix.mul_add, Matrix.mul_one, constMatX1_mul_constMatW1 c dz hdv N]
  rw [hfac]; exact (isUnit_constMatX1 hdv N).mul (isUnit_one_add_constMatW1 hc hdz hdv hN)

/-- Algebraic equivalence `(X₁ + Y₁)⁻¹ * X₁ = (1 + W₁)⁻¹`. -/
theorem backwardEuler_amp_eq {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz) (hdv : 0 < dv)
    {N : ℕ} (hN : 2 ≤ N) :
    (constMatX1 dz dv N + constMatY1 c dz N)⁻¹ * constMatX1 dz dv N =
      (1 + constMatW1 c dz dv N)⁻¹ := by
  have hfac : constMatX1 dz dv N + constMatY1 c dz N =
      constMatX1 dz dv N * (1 + constMatW1 c dz dv N) := by
    rw [Matrix.mul_add, Matrix.mul_one, constMatX1_mul_constMatW1 c dz hdv N]
  have hU1 : IsUnit (constMatX1 dz dv N * (1 + constMatW1 c dz dv N)) :=
    hfac ▸ isUnit_constMatX1_add_constMatY1 hc hdz hdv hN
  rw [hfac]
  simpa using mul_inv_mul_eq_inv_mul (C := 1) hU1 (isUnit_one_add_constMatW1 hc hdz hdv hN)

/-- Every complex eigenvalue of `(1 + W₁)⁻¹` has modulus strictly less than `1`. -/
theorem norm_lt_one_of_mem_spectrum_inv_one_add_constMatW1 {c dz dv : ℝ} (hc : 0 < c)
    (hdz : 0 < dz) (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (((1 + constMatW1 c dz dv N)⁻¹).map Complex.ofRealHom)) : ‖μ‖ < 1 := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  let Wℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (constMatW1 c dz dv N).map Complex.ofRealHom
  let Hℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
    ((1 + constMatW1 c dz dv N)⁻¹).map Complex.ofRealHom
  have hprod : ((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) + Wℂ) * Hℂ = 1 := by
    have hmul := Matrix.mul_nonsing_inv (1 + constMatW1 c dz dv N)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_constMatW1 hc hdz hdv hN))
    simpa [Wℂ, Hℂ, map_mul, Matrix.map_add, Matrix.map_one] using
      congrArg Complex.ofRealHom.mapMatrix hmul
  have hv_mul : v = μ • (((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) + Wℂ) *ᵥ v) := by
    calc v = (((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) + Wℂ) * Hℂ) *ᵥ v := by
          rw [hprod, Matrix.one_mulVec]
      _ = μ • (((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) + Wℂ) *ᵥ v) := by
          rw [← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_smul]
  have hμ0 : μ ≠ 0 := fun hz ↦ hv_ne (by simpa [hz] using hv_mul)
  have hW_mul : Wℂ *ᵥ v = (μ⁻¹ - 1) • v := by
    have h1 := congrArg (μ⁻¹ • ·) hv_mul
    rw [smul_smul, inv_mul_cancel₀ hμ0, one_smul, Matrix.add_mulVec, Matrix.one_mulVec] at h1
    rw [sub_smul, one_smul, h1]; abel
  have hre := re_pos_of_mem_spectrum_constMatW1 hc hdz hdv hN
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hW_mul⟩)
  rw [show μ = (1 + (μ⁻¹ - 1))⁻¹ by rw [show (1 : ℂ) + (μ⁻¹ - 1) = μ⁻¹ by ring, inv_inv]]
  exact norm_inv_one_add_lt_one_of_re_pos hre

/-- The Backward Euler compact amplification matrix `(1 + W₁)⁻¹` is Schur stable. -/
theorem isSchurStable_inv_one_add_constMatW1 {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) : ((1 + constMatW1 c dz dv N)⁻¹).IsSchurStable :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr fun _ hμ ↦
    norm_lt_one_of_mem_spectrum_inv_one_add_constMatW1 hc hdz hdv hN hμ

/-- The complex spectral radius of `(1 + W₁)⁻¹` is strictly less than `1`. -/
theorem spectralRadius_inv_one_add_constMatW1_lt_one {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    spectralRadius ℂ (((1 + constMatW1 c dz dv N)⁻¹).map Complex.ofRealHom) < 1 := by
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mp
    (isSchurStable_inv_one_add_constMatW1 hc hdz hdv hN)

/-- Combined Backward Euler stability: `IsUnit (1 + W₁)` and `((1 + W₁)⁻¹).IsSchurStable`. -/
theorem isSchurStable_backwardEuler_const {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (1 + constMatW1 c dz dv N) ∧ ((1 + constMatW1 c dz dv N)⁻¹).IsSchurStable :=
  ⟨isUnit_one_add_constMatW1 hc hdz hdv hN, isSchurStable_inv_one_add_constMatW1 hc hdz hdv hN⟩

/-- `1 + W̃₁` is invertible (`IsUnit`) for all `c > 0`, `dz > 0`, `dv > 0`, and `2 ≤ N`. -/
theorem isUnit_one_add_constMatWTilde1 {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) : IsUnit (1 + constMatWTilde1 c dz dv N) :=
  isUnit_one_add_of_re_pos_spectrum fun _ hlam ↦
    re_pos_of_mem_spectrum_constMatWTilde1 hc hdz hdv hN hlam

/-- `X₁ + Ỹ₁` is invertible (`IsUnit`) for all `c > 0`, `dz > 0`, `dv > 0`, and `2 ≤ N`. -/
theorem isUnit_constMatX1_add_constMatYTilde1 {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (constMatX1 dz dv N + constMatYTilde1 c dz N) := by
  have hfac : constMatX1 dz dv N + constMatYTilde1 c dz N =
      constMatX1 dz dv N * (1 + constMatWTilde1 c dz dv N) := by
    rw [Matrix.mul_add, Matrix.mul_one, constMatX1_mul_constMatWTilde1 c dz hdv N]
  rw [hfac]; exact (isUnit_constMatX1 hdv N).mul (isUnit_one_add_constMatWTilde1 hc hdz hdv hN)

/-- Algebraic equivalence `(X₁ + Ỹ₁)⁻¹ * (X₁ - Ỹ₁) = (1 + W̃₁)⁻¹ * (1 - W̃₁)`. -/
theorem crankNicolson_amp_eq {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz) (hdv : 0 < dv)
    {N : ℕ} (hN : 2 ≤ N) :
    (constMatX1 dz dv N + constMatYTilde1 c dz N)⁻¹ *
        (constMatX1 dz dv N - constMatYTilde1 c dz N) =
      (1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N) := by
  have hadd : constMatX1 dz dv N + constMatYTilde1 c dz N =
      constMatX1 dz dv N * (1 + constMatWTilde1 c dz dv N) := by
    rw [Matrix.mul_add, Matrix.mul_one, constMatX1_mul_constMatWTilde1 c dz hdv N]
  have hsub : constMatX1 dz dv N - constMatYTilde1 c dz N =
      constMatX1 dz dv N * (1 - constMatWTilde1 c dz dv N) := by
    rw [Matrix.mul_sub, Matrix.mul_one, constMatX1_mul_constMatWTilde1 c dz hdv N]
  have hU1 : IsUnit (constMatX1 dz dv N * (1 + constMatWTilde1 c dz dv N)) :=
    hadd ▸ isUnit_constMatX1_add_constMatYTilde1 hc hdz hdv hN
  rw [hadd, hsub]; exact mul_inv_mul_eq_inv_mul hU1 (isUnit_one_add_constMatWTilde1 hc hdz hdv hN)

/-- Every complex eigenvalue of `(1 + W̃₁)⁻¹ * (1 - W̃₁)` has modulus strictly less than `1`. -/
theorem norm_lt_one_of_mem_spectrum_crankNicolson {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ
      (((1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N)).map
        Complex.ofRealHom)) : ‖μ‖ < 1 := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  let Wℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
    (constMatWTilde1 c dz dv N).map Complex.ofRealHom
  let Hℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
    ((1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N)).map Complex.ofRealHom
  have hprod : ((1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) + Wℂ) * Hℂ = 1 - Wℂ := by
    have hmul := Matrix.mul_nonsing_inv (1 + constMatWTilde1 c dz dv N)
      ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_one_add_constMatWTilde1 hc hdz hdv hN))
    have hreal : (1 + constMatWTilde1 c dz dv N) *
        ((1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N)) =
        1 - constMatWTilde1 c dz dv N := by rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
    simpa [Wℂ, Hℂ, map_mul, Matrix.map_add, Matrix.map_sub, Matrix.map_one] using
      congrArg Complex.ofRealHom.mapMatrix hreal
  have hrel : (1 - Wℂ) *ᵥ v = μ • ((1 + Wℂ) *ᵥ v) := by
    calc (1 - Wℂ) *ᵥ v = ((1 + Wℂ) * Hℂ) *ᵥ v := by rw [hprod]
      _ = μ • ((1 + Wℂ) *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hv_eq, Matrix.mulVec_smul]
  rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, smul_add] at hrel
  have h1μ : 1 + μ ≠ 0 := by
    intro h0; rw [eq_neg_of_add_eq_zero_right h0, neg_one_smul] at hrel
    have hv2 : (2 : ℂ) • v = 0 := by
      calc (2 : ℂ) • v = (v - Wℂ *ᵥ v) + (v + Wℂ *ᵥ v) := by rw [two_smul]; abel
        _ = (-v + (-1 : ℂ) • (Wℂ *ᵥ v)) + (v + Wℂ *ᵥ v) := by rw [hrel]
        _ = 0 := by simp only [neg_one_smul]; abel
    exact hv_ne ((smul_eq_zero.mp hv2).resolve_left (by norm_num))
  have hW_mul : Wℂ *ᵥ v = ((1 - μ) / (1 + μ)) • v := by
    have hcomb : (1 + μ) • (Wℂ *ᵥ v) = (1 - μ) • v := by
      rw [add_smul, one_smul, sub_smul, one_smul]; linear_combination -hrel
    have h1 := congrArg ((1 + μ)⁻¹ • ·) hcomb
    simpa [smul_smul, inv_mul_cancel₀ h1μ, inv_mul_eq_div] using h1
  have hre := re_pos_of_mem_spectrum_constMatWTilde1 hc hdz hdv hN
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hW_mul⟩)
  rw [show μ = (1 - (1 - μ) / (1 + μ)) / (1 + (1 - μ) / (1 + μ)) by field_simp [h1μ]; ring]
  exact norm_one_sub_div_one_add_lt_one_of_re_pos hre

/-- The Crank–Nicolson compact amplification matrix `(1 + W̃₁)⁻¹ * (1 - W̃₁)` is Schur stable. -/
theorem isSchurStable_crankNicolson_const {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    ((1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N)).IsSchurStable :=
  Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one.mpr fun _ hμ ↦
    norm_lt_one_of_mem_spectrum_crankNicolson hc hdz hdv hN hμ

/-- The complex spectral radius of `(1 + W̃₁)⁻¹ * (1 - W̃₁)` is strictly less than `1`. -/
theorem spectralRadius_crankNicolson_const_lt_one {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    spectralRadius ℂ
      (((1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N)).map
        Complex.ofRealHom) < 1 := by
  have : Nonempty (Fin (N - 1)) := ⟨⟨0, by omega⟩⟩
  exact Matrix.isSchurStable_iff_spectralRadius_lt_one.mp
    (isSchurStable_crankNicolson_const hc hdz hdv hN)

/-- Combined Crank–Nicolson stability: `IsUnit (1 + W̃₁)` and
`((1 + W̃₁)⁻¹ * (1 - W̃₁)).IsSchurStable`. -/
theorem isUnit_and_isSchurStable_crankNicolson_const {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) :
    IsUnit (1 + constMatWTilde1 c dz dv N) ∧
      ((1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N)).IsSchurStable :=
  ⟨isUnit_one_add_constMatWTilde1 hc hdz hdv hN, isSchurStable_crankNicolson_const hc hdz hdv hN⟩

end Stability

/-! ### 2. Concrete non-vacuity and boundary-regime witnesses -/

section Witnesses

/-- Non-diagonally-dominant witness (`dz = 12 ≥ 10`, `c = 1`, `dv = 1`, `N = 4`): `constMatX1`
violates row diagonal dominance (`|c₁| + |c₃| = 1 > 5/6 = c₂`) yet remains invertible, and both
Backward Euler and Crank–Nicolson compact schemes are Schur stable. -/
theorem witness_non_diag_dominant_dz_twelve :
    constC2 1 < |constC1 12 1| + |constC3 12 1| ∧
      IsUnit (constMatX1 12 1 4) ∧ IsUnit (1 + constMatW1 1 12 1 4) ∧
      ((1 + constMatW1 1 12 1 4)⁻¹).IsSchurStable ∧
      ((1 + constMatWTilde1 1 12 1 4)⁻¹ * (1 - constMatWTilde1 1 12 1 4)).IsSchurStable := by
  refine ⟨?_, isUnit_constMatX1 one_pos 4,
    isUnit_one_add_constMatW1 one_pos (by norm_num) one_pos (by decide),
    isSchurStable_inv_one_add_constMatW1 one_pos (by norm_num) one_pos (by decide),
    isSchurStable_crankNicolson_const one_pos (by norm_num) one_pos (by decide)⟩
  rw [constC1_def, constC2_def, constC3_def]; norm_num

/-- Vanishing-superdiagonal witness (`dz = 2`, `c = 1`, `dv = 1`, `N = 3`): `c₃ = 0`, yet
`constMatX1` is invertible, all eigenvalues of `constMatW1` have positive real part, and both
Backward Euler and Crank–Nicolson compact schemes are Schur stable. -/
theorem witness_superdiag_zero_dz_two :
    constC3 2 1 = 0 ∧ IsUnit (constMatX1 2 1 3) ∧
      (∀ lam ∈ spectrum ℂ ((constMatW1 1 2 1 3).map Complex.ofRealHom), 0 < lam.re) ∧
      ((1 + constMatW1 1 2 1 3)⁻¹).IsSchurStable ∧
      ((1 + constMatWTilde1 1 2 1 3)⁻¹ * (1 - constMatWTilde1 1 2 1 3)).IsSchurStable :=
  ⟨by rw [constC3_def]; norm_num, isUnit_constMatX1 one_pos 3,
    fun _ hlam ↦ re_pos_of_mem_spectrum_constMatW1 one_pos two_pos one_pos (by decide) hlam,
    isSchurStable_inv_one_add_constMatW1 one_pos two_pos one_pos (by decide),
    isSchurStable_crankNicolson_const one_pos two_pos one_pos (by decide)⟩

end Witnesses

/-! ### 3. PDE Rescaling, Scheme Bridges, and Errata Counterexamples -/

section BridgesAndErrata

/-- **Constant-coefficient PDE spatial rescaling.** If `a ≠ 0`, `b > 0`, `c = a ^ 2 / b > 0`, and
`u v z = (b / a) * ψ v ((b / a) * z)`, then `∂_v ψ + a ∂_x ψ - b ∂_{xx} ψ = 0` at
`(v, (b / a) * z)` implies `∂_v u + c ∂_z u - c ∂_{zz} u = 0` at `(v, z)`. -/
theorem constCoeff_pde_rescaling {a b : ℝ} (ha : a ≠ 0) (hb : 0 < b) (ψ : ℝ → ℝ → ℝ)
    (v z : ℝ)
    (hv : DifferentiableAt ℝ (fun v' ↦ ψ v' ((b / a) * z)) v)
    (hx1 : ∀ᶠ x' in nhds ((b / a) * z), DifferentiableAt ℝ (fun y ↦ ψ v y) x')
    (hx2 : DifferentiableAt ℝ (fun x' ↦ deriv (fun y ↦ ψ v y) x') ((b / a) * z))
    (hpde : deriv (fun v' ↦ ψ v' ((b / a) * z)) v +
      a * deriv (fun x' ↦ ψ v x') ((b / a) * z) -
      b * deriv (fun x' ↦ deriv (fun y ↦ ψ v y) x') ((b / a) * z) = 0) :
    let c : ℝ := a ^ 2 / b
    let u : ℝ → ℝ → ℝ := fun v' z' ↦ (b / a) * ψ v' ((b / a) * z')
    0 < c ∧
      deriv (fun v' ↦ u v' z) v + c * deriv (fun z' ↦ u v z') z -
        c * deriv (fun z' ↦ deriv (fun w ↦ u v w) z') z = 0 := by
  intro c u
  refine ⟨div_pos (sq_pos_of_ne_zero ha) hb, ?_⟩
  have hdv : deriv (fun v' ↦ u v' z) v =
      (b / a) * deriv (fun v' ↦ ψ v' ((b / a) * z)) v := by
    change deriv (fun v' ↦ (b / a) * ψ v' ((b / a) * z)) v = _
    rw [deriv_const_mul _ hv]
  have hdz1_fun : ∀ z',
      DifferentiableAt ℝ (fun y ↦ ψ v y) ((b / a) * z') →
      deriv (fun z'' ↦ u v z'') z' =
        (b / a) ^ 2 * deriv (fun y ↦ ψ v y) ((b / a) * z') := fun z' hz' ↦ by
    have hlin : HasDerivAt (fun z'' : ℝ ↦ (b / a) * z'') (b / a) z' := by
      simpa only [mul_one] using (hasDerivAt_id' z').const_mul (b / a)
    have hcomp : HasDerivAt (fun z'' ↦ ψ v ((b / a) * z''))
        (deriv (fun y ↦ ψ v y) ((b / a) * z') * (b / a)) z' :=
      HasDerivAt.comp z' (hz'.hasDerivAt) hlin
    have hmul : HasDerivAt (fun z'' ↦ (b / a) * ψ v ((b / a) * z''))
        ((b / a) * (deriv (fun y ↦ ψ v y) ((b / a) * z') * (b / a))) z' :=
      hcomp.const_mul (b / a)
    rw [show (fun z'' ↦ u v z'') = (fun z'' ↦ (b / a) * ψ v ((b / a) * z'')) from rfl,
      hmul.deriv]
    ring
  have hdz1 : deriv (fun z' ↦ u v z') z =
      (b / a) ^ 2 * deriv (fun x' ↦ ψ v x') ((b / a) * z) := hdz1_fun z hx1.self_of_nhds
  have hdz2 : deriv (fun z' ↦ deriv (fun w ↦ u v w) z') z =
      (b / a) ^ 3 * deriv (fun x' ↦ deriv (fun y ↦ ψ v y) x') ((b / a) * z) := by
    have hlin : HasDerivAt (fun z' : ℝ ↦ (b / a) * z') (b / a) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (b / a)
    have hcomp : HasDerivAt (fun z' ↦ deriv (fun y ↦ ψ v y) ((b / a) * z'))
        (deriv (fun x' ↦ deriv (fun y ↦ ψ v y) x') ((b / a) * z) * (b / a)) z :=
      HasDerivAt.comp z (hx2.hasDerivAt) hlin
    have hscale : HasDerivAt
        (fun z' ↦ (b / a) ^ 2 * deriv (fun y ↦ ψ v y) ((b / a) * z'))
        ((b / a) ^ 2 * (deriv (fun x' ↦ deriv (fun y ↦ ψ v y) x') ((b / a) * z) * (b / a))) z :=
      hcomp.const_mul ((b / a) ^ 2)
    have htend : Filter.Tendsto (fun z' : ℝ ↦ (b / a) * z') (nhds z) (nhds ((b / a) * z)) :=
      (continuous_const.mul continuous_id).continuousAt
    have hcongr : (fun z' ↦ deriv (fun w ↦ u v w) z') =ᶠ[nhds z]
        (fun z' ↦ (b / a) ^ 2 * deriv (fun y ↦ ψ v y) ((b / a) * z')) :=
      (htend.eventually hx1).mono fun z' hz' ↦ hdz1_fun z' hz'
    rw [hcongr.deriv_eq, hscale.deriv]; ring
  rw [hdv, hdz1, hdz2]
  have hb0 : b ≠ 0 := hb.ne'
  calc
    (b / a) * deriv (fun v' ↦ ψ v' ((b / a) * z)) v +
        c * ((b / a) ^ 2 * deriv (fun x' ↦ ψ v x') ((b / a) * z)) -
        c * ((b / a) ^ 3 * deriv (fun x' ↦ deriv (fun y ↦ ψ v y) x') ((b / a) * z))
        = (b / a) * (deriv (fun v' ↦ ψ v' ((b / a) * z)) v +
            a * deriv (fun x' ↦ ψ v x') ((b / a) * z) -
            b * deriv (fun x' ↦ deriv (fun y ↦ ψ v y) x') ((b / a) * z)) := by
          dsimp [c]; field_simp
    _ = 0 := by rw [hpde, mul_zero]

/-- Agreement between `(constCoeffPDE c hc zLeft zRight hz).compactMatW N dv` and `constMatW1`. -/
theorem constMatW1_eq_compactMatW (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) :
    (constCoeffPDE c hc zLeft zRight hz).compactMatW N dv =
      constMatW1 c ((constCoeffPDE c hc zLeft zRight hz).dz N) dv N :=
  constCoeffPDE_compactMatW c hc zLeft zRight hz N dv

/-- Agreement between `(constCoeffPDE c hc zLeft zRight hz).compactMatWTilde N dv` and
`constMatWTilde1`. -/
theorem constMatWTilde1_eq_compactMatWTilde (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) (N : ℕ) (dv : ℝ) :
    (constCoeffPDE c hc zLeft zRight hz).compactMatWTilde N dv =
      constMatWTilde1 c ((constCoeffPDE c hc zLeft zRight hz).dz N) dv N :=
  constCoeffPDE_compactMatWTilde c hc zLeft zRight hz N dv

private lemma eq_inv_mulVec_const_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A)
    (u v : Fin n → ℝ) : A *ᵥ u = v ↔ u = A⁻¹ *ᵥ v := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hA
  constructor
  · intro h
    have := congrArg (A⁻¹ *ᵥ ·) h
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at this
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Constant-coefficient Backward Euler stencil equivalence for
`constCoeffPDE c hc zLeft zRight hz`. -/
theorem isCompactSchemeStep_backwardEuler_const_iff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : 0 < dv) (h1 h2 : ℝ → ℝ)
    (m : ℕ) (uPrev uNext : ℕ → ℝ)
    (hb0 : uPrev 0 = h1 (m * dv)) (hbN : uPrev N = h2 (m * dv))
    (hn0 : uNext 0 = h1 ((m + 1) * dv)) (hnN : uNext N = h2 ((m + 1) * dv)) :
    let P := constCoeffPDE c hc zLeft zRight hz
    let dz := P.dz N
    IsCompactSchemeStep P N dv 1 h1 h2 m uPrev uNext ↔
      interiorGridVec N uNext =
        (1 + constMatW1 c dz dv N)⁻¹ *ᵥ interiorGridVec N uPrev +
          (constMatX1 dz dv N + constMatY1 c dz N)⁻¹ *ᵥ
            P.backwardEulerForcingVec N dv h1 h2 m := by
  intro P dz
  have hX : IsUnit (P.compactMatX N dv) := by
    rw [constCoeffPDE_compactMatX]; exact isUnit_constMatX1 hdv N
  have h1W : IsUnit (1 + constMatW1 c dz dv N) :=
    isUnit_one_add_constMatW1 hc (P.dz_pos (by omega)) hdv hN
  have hfac : constMatX1 dz dv N + constMatY1 c dz N =
      constMatX1 dz dv N * (1 + constMatW1 c dz dv N) := by
    rw [Matrix.mul_add, Matrix.mul_one, constMatX1_mul_constMatW1 c dz hdv N]
  have hinv : (1 + constMatW1 c dz dv N)⁻¹ * (constMatX1 dz dv N)⁻¹ =
      (constMatX1 dz dv N + constMatY1 c dz N)⁻¹ := by
    rw [hfac, Matrix.mul_inv_rev]
  rw [isCompactSchemeStep_backwardEuler_iff_matW_eq P hN hdv.ne' hX h1 h2 m uPrev uNext
    hb0 hbN hn0 hnN]
  have hW : P.compactMatW N dv = constMatW1 c dz dv N := constMatW1_eq_compactMatW _ _ _ _ _ _ _
  have hX' : P.compactMatX N dv = constMatX1 dz dv N := constCoeffPDE_compactMatX _ _ _ _ _ _ _
  rw [hW, hX', eq_inv_mulVec_const_iff h1W, Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv]

/-- Constant-coefficient Crank–Nicolson stencil equivalence for
`constCoeffPDE c hc zLeft zRight hz`. -/
theorem isCompactSchemeStep_crankNicolson_const_iff (c : ℝ) (hc : 0 < c) (zLeft zRight : ℝ)
    (hz : zLeft < zRight) {N : ℕ} (hN : 2 ≤ N) {dv : ℝ} (hdv : 0 < dv) (h1 h2 : ℝ → ℝ)
    (m : ℕ) (uPrev uNext : ℕ → ℝ)
    (hb0 : uPrev 0 = h1 (m * dv)) (hbN : uPrev N = h2 (m * dv))
    (hn0 : uNext 0 = h1 ((m + 1) * dv)) (hnN : uNext N = h2 ((m + 1) * dv)) :
    let P := constCoeffPDE c hc zLeft zRight hz
    let dz := P.dz N
    IsCompactSchemeStep P N dv (1 / 2) h1 h2 m uPrev uNext ↔
      interiorGridVec N uNext =
        ((1 + constMatWTilde1 c dz dv N)⁻¹ * (1 - constMatWTilde1 c dz dv N)) *ᵥ
            interiorGridVec N uPrev +
          (constMatX1 dz dv N + constMatYTilde1 c dz N)⁻¹ *ᵥ
            P.crankNicolsonForcingVec N dv h1 h2 m := by
  intro P dz
  have hX : IsUnit (P.compactMatX N dv) := by
    rw [constCoeffPDE_compactMatX]; exact isUnit_constMatX1 hdv N
  have h1Wt : IsUnit (1 + constMatWTilde1 c dz dv N) :=
    isUnit_one_add_constMatWTilde1 hc (P.dz_pos (by omega)) hdv hN
  have hfac : constMatX1 dz dv N + constMatYTilde1 c dz N =
      constMatX1 dz dv N * (1 + constMatWTilde1 c dz dv N) := by
    rw [Matrix.mul_add, Matrix.mul_one, constMatX1_mul_constMatWTilde1 c dz hdv N]
  have hinv : (1 + constMatWTilde1 c dz dv N)⁻¹ * (constMatX1 dz dv N)⁻¹ =
      (constMatX1 dz dv N + constMatYTilde1 c dz N)⁻¹ := by
    rw [hfac, Matrix.mul_inv_rev]
  rw [isCompactSchemeStep_crankNicolson_iff_matWTilde_eq P hN hdv.ne' hX h1 h2 m uPrev uNext
    hb0 hbN hn0 hnN]
  have hWt : P.compactMatWTilde N dv = constMatWTilde1 c dz dv N :=
    constMatWTilde1_eq_compactMatWTilde _ _ _ _ _ _ _
  have hX' : P.compactMatX N dv = constMatX1 dz dv N := constCoeffPDE_compactMatX _ _ _ _ _ _ _
  rw [hWt, hX', eq_inv_mulVec_const_iff h1Wt, Matrix.mulVec_add, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, hinv]

/-- Counterexample showing the sign flip when `B < 0` in the quadratic trigonometric identity:
at `A = 1`, `B = -1`, `C = 1`, `φ = 2 * π / 3 ∈ [0, π]`, we have `cos²(φ / 2) = B² / (4 A C)`,
yet `(2 B² - 4 A C + 2 B √(B² - 4 A C)) / (4 A C) = cos φ - i sin φ ≠ cos φ + i sin φ`. -/
theorem eq_lemma_1_neg_B_counterexample :
    let A : ℝ := 1
    let B : ℝ := -1
    let C : ℝ := 1
    let φ : ℝ := 2 * Real.pi / 3
    A * C ≠ 0 ∧ φ ∈ Set.Icc 0 Real.pi ∧ Real.cos (φ / 2) ^ 2 = B ^ 2 / (4 * A * C) ∧
      ((2 * (B : ℂ) ^ 2 - 4 * A * C + 2 * B * Complex.sqrt ((B : ℂ) ^ 2 - 4 * A * C)) /
          (4 * A * C)) =
        (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) ∧
      ((2 * (B : ℂ) ^ 2 - 4 * A * C + 2 * B * Complex.sqrt ((B : ℂ) ^ 2 - 4 * A * C)) /
          (4 * A * C)) ≠
        (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
  intro A B C φ
  have hAC : A * C ≠ 0 := by norm_num [A, C]
  have hφ : φ ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by dsimp [φ]; linarith [Real.pi_pos]⟩
  have hcos : Real.cos (φ / 2) ^ 2 = B ^ 2 / (4 * A * C) := by
    have hdiv : φ / 2 = Real.pi / 3 := by dsimp [φ]; ring
    rw [hdiv, Real.cos_pi_div_three]; norm_num [A, B, C]
  have hgen := eq_lemma_1_general hAC hφ hcos
  have hBneg : ¬ (0 : ℝ) ≤ B := by norm_num [B]
  simp only [hBneg, ↓reduceIte] at hgen
  have heq : ((2 * (B : ℂ) ^ 2 - 4 * A * C +
        2 * B * Complex.sqrt ((B : ℂ) ^ 2 - 4 * A * C)) / (4 * A * C)) =
      (Real.cos φ : ℂ) - Complex.I * (Real.sin φ : ℂ) := by
    rw [hgen]; ring
  have hsin : Real.sin φ ≠ 0 := by
    have hpos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi (by dsimp [φ]; positivity)
        (by dsimp [φ]; linarith [Real.pi_pos])
    exact hpos.ne'
  refine ⟨hAC, hφ, hcos, heq, fun hbad ↦ ?_⟩
  rw [heq] at hbad
  have him := congrArg Complex.im hbad
  simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero] at him
  exact hsin (by linarith)

/-- Counterexample showing `constMatX1` is not always row diagonally dominant: for `dz = 12`,
`dv = 1`, `N = 4`, `constMatX1 12 1 4` fails weak row diagonal dominance. -/
theorem constMatX1_not_rowDiagDominant_dz_twelve :
    ¬ (constMatX1 12 1 4).IsRowDiagDominant := by
  intro hdom
  have hrow := hdom (1 : Fin 3)
  rw [Matrix.offDiagRowSum_def] at hrow
  have hsum : ∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 1,
      ‖constMatX1 12 1 4 1 j‖ = 1 := by
    have hval0 : ‖constMatX1 12 1 4 1 0‖ = 7 / 12 := by
      change ‖constCompactMatX 4 12 1 1 0‖ = 7 / 12
      rw [constCompactMatX_apply]
      simp [constC1_def]; norm_num
    have hval2 : ‖constMatX1 12 1 4 1 2‖ = 5 / 12 := by
      change ‖constCompactMatX 4 12 1 1 2‖ = 5 / 12
      rw [constCompactMatX_apply]
      simp [constC3_def]; norm_num
    have heq : (∑ j ∈ (Finset.univ : Finset (Fin 3)).erase 1, ‖constMatX1 12 1 4 1 j‖) =
        ‖constMatX1 12 1 4 1 0‖ + ‖constMatX1 12 1 4 1 2‖ := by
      have h02 : ({0, 2} : Finset (Fin 3)) = (Finset.univ : Finset (Fin 3)).erase 1 := by decide
      rw [← h02, Finset.sum_pair (by decide)]
    rw [heq, hval0, hval2]; norm_num
  have hdiag : ‖constMatX1 12 1 4 1 1‖ = 5 / 6 := by
    change ‖constCompactMatX 4 12 1 1 1‖ = 5 / 6
    rw [constCompactMatX_apply]
    simp [constC2_def]
  rw [hsum, hdiag] at hrow
  norm_num at hrow

/-- At a real root `dz₀ ∈ [3, 4]` of `dz³ - 12 dz² + 72 dz - 144 = 0`, for every `c > 0`, `dv > 0`,
and `N ≥ 2`, `λ = y₂ / c₂` yields `y₃ - λ c₃ = 0` and `y₂ - λ c₂ = 0` simultaneously, and `λ` is
an eigenvalue of `constMatW1 c dz₀ dv N` (with eigenvector `e_{N-2}`). -/
theorem constCoeff_A_eq_zero_eigenvalue_counterexample :
    ∃ dz₀ ∈ Set.Icc (3 : ℝ) 4,
      dz₀ ^ 3 - 12 * dz₀ ^ 2 + 72 * dz₀ - 144 = 0 ∧
      ∀ {c dv : ℝ}, 0 < c → 0 < dv → ∀ {N : ℕ}, 2 ≤ N →
        let lam : ℂ := ((constY2 c dz₀ / constC2 dv : ℝ) : ℂ)
        (constY3 c dz₀ : ℂ) - lam * (constC3 dz₀ dv : ℂ) = 0 ∧
          (constY2 c dz₀ : ℂ) - lam * (constC2 dv : ℂ) = 0 ∧
          lam ∈ spectrum ℂ ((constMatW1 c dz₀ dv N).map Complex.ofRealHom) := by
  let f : ℝ → ℝ := fun z ↦ z ^ 3 - 12 * z ^ 2 + 72 * z - 144
  have hcont : ContinuousOn f (Set.Icc 3 4) := by fun_prop
  have h3 : f 3 = -9 := by norm_num [f]
  have h4 : f 4 = 16 := by norm_num [f]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (f 3) (f 4) := by rw [h3, h4]; exact ⟨by norm_num, by norm_num⟩
  obtain ⟨dz₀, hdz₀_mem, hdz₀_root⟩ :=
    intermediate_value_Icc (by norm_num : (3 : ℝ) ≤ 4) hcont h0_mem
  refine ⟨dz₀, hdz₀_mem, hdz₀_root, fun {c dv} hc hdv {N} hN ↦ ?_⟩
  intro lam
  have hdz₀_pos : 0 < dz₀ := by linarith [hdz₀_mem.1]
  have hc2_ne : constC2 dv ≠ 0 := by rw [constC2_def]; positivity
  have hB0 : (constY2 c dz₀ : ℂ) - lam * (constC2 dv : ℂ) = 0 := by
    dsimp [lam]; rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hc2_ne, sub_self]
  have hA0_real : constY3 c dz₀ - (constY2 c dz₀ / constC2 dv) * constC3 dz₀ dv = 0 := by
    rw [constY3_def, constY2_def, constC2_def, constC3_def]
    have hdz0 : dz₀ ≠ 0 := hdz₀_pos.ne'
    have hdv0 : dv ≠ 0 := hdv.ne'
    calc
      c / (2 * dz₀) - (c + c * dz₀ ^ 2 / 12) / dz₀ ^ 2 -
          2 * (c + c * dz₀ ^ 2 / 12) / dz₀ ^ 2 / (5 / (6 * dv)) * ((2 - dz₀) / (24 * dv))
          = (c / (120 * dz₀ ^ 2)) * (dz₀ ^ 3 - 12 * dz₀ ^ 2 + 72 * dz₀ - 144) := by
            field_simp; ring
      _ = 0 := by change (c / (120 * dz₀ ^ 2)) * f dz₀ = 0; rw [hdz₀_root, mul_zero]
  have hA0 : (constY3 c dz₀ : ℂ) - lam * (constC3 dz₀ dv : ℂ) = 0 := by
    dsimp [lam]; exact_mod_cast hA0_real
  refine ⟨hA0, hB0, ?_⟩
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  let v : Fin (N - 1) → ℂ := fun k ↦ if k.1 = N - 2 then 1 else 0
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hvlast := congr_fun h0 ⟨N - 2, by omega⟩
    simp [v] at hvlast
  refine ⟨v, hv_ne, ?_⟩
  let Xℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (constMatX1 dz₀ dv N).map Complex.ofRealHom
  let Yℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (constMatY1 c dz₀ N).map Complex.ofRealHom
  let Wℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (constMatW1 c dz₀ dv N).map Complex.ofRealHom
  have hXW : Xℂ * Wℂ = Yℂ := by
    simpa [Xℂ, Wℂ, Yℂ, map_mul] using
      congrArg Complex.ofRealHom.mapMatrix (constMatX1_mul_constMatW1 c dz₀ hdv N)
  have hdiff : (Yℂ - lam • Xℂ) *ᵥ v = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    have htri : Yℂ - lam • Xℂ = Matrix.tridiagonalMatrix
        (fun _ ↦ (constY1 c dz₀ : ℂ) - lam * (constC1 dz₀ dv : ℂ))
        (fun _ ↦ (constY2 c dz₀ : ℂ) - lam * (constC2 dv : ℂ))
        (fun _ ↦ (constY3 c dz₀ : ℂ) - lam * (constC3 dz₀ dv : ℂ)) (N - 1) := by
      ext r s
      simp only [Yℂ, Xℂ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, constCompactMatY_apply, constCompactMatX_apply, Matrix.tridiagonalMatrix_apply]
      split_ifs <;> simp
    rw [htri]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 = N - 2
    · rw [Matrix.tridiagonalMatrix_apply]
      have hi_lt : i.1 < N - 1 := i.isLt
      split_ifs with h1 h2 h3
      · rw [hB0, zero_mul]
      · rw [hA0, zero_mul]
      · omega
      · simp
    · simp [v, hj]
  have hXunit : IsUnit Xℂ := (isUnit_constMatX1 hdv N).map Complex.ofRealHom.mapMatrix
  have hX_mul : Xℂ *ᵥ (Wℂ *ᵥ v - lam • v) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hXW, Matrix.mulVec_smul,
      ← Matrix.smul_mulVec, ← Matrix.sub_mulVec, hdiff]
  have hzero := (Matrix.mulVec_injective_iff_isUnit.mpr hXunit)
    (hX_mul.trans (Matrix.mulVec_zero Xℂ).symm)
  exact sub_eq_zero.mp hzero

end BridgesAndErrata

end Papers.arxiv_2209_02873
