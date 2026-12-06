module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "On the banded Toeplitz structured distance to symmetric
positive semidefiniteness", arXiv:2204.05812 (https://arxiv.org/abs/2204.05812), Electron. J.
Linear Algebra 38 (2022), pp. 260-273 (DOI: 10.13001/ela.2022.6571). Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Toeplitz.Basic
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.Analysis.Toeplitz.Tridiagonal

import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Structured Distance to Symmetric Positive Semidefiniteness in the Tridiagonal Case

This module formalizes the theoretical results of Section 4 of Silvia Noschese and Lothar Reichel,
*On the banded Toeplitz structured distance to symmetric positive semidefiniteness*
(`arXiv:2204.05812v1`, *Electron. J. Linear Algebra* 38 (2022), pp. 260–273):

- **Tridiagonal spectrum**: closed-form complex characteristic polynomial roots
  `δ + 2 √(σ₁ τ₁) cos(j π / (n + 1))` and decreasingly sorted real eigenvalues of `T_{1,(1)}^*`.
- **Zero-diagonal case (`δ = 0`, Subsection 4.1)**:
  - Spectral negation symmetry, vanishing middle eigenvalue for odd `n`, nonvanishing for even `n`
    (`σ₁ + τ₁ ≠ 0`), spectral obstruction preventing `(T_{1,(1)}^*)_+` from being tridiagonal
    Toeplitz for `3 ≤ n` (`σ₁ + τ₁ ≠ 0`), and the `n = 2` witness
    `(2; 1; s, 0, s)_+ = (2; 1; s / 2, |s| / 2, s / 2)`.
  - Proposition 4.1: `δ_F^+(T_{1,(1)}^*) = (√(n - 1) / 2) |σ₁ + τ₁|`.
  - Corollary 4.2 (Eq. (9)) and sharpness comparison (Eq. (10)):
    `(√(n - 1) / 2) |σ₁ + τ₁| ≤ Δ_F^+(T_{1,(1)}^*) ≤ √((n - 1) / 2) |σ₁ + τ₁|`, strictly
    sharper than the spectral-radius shift `√n |σ₁ + τ₁| cos(π / (n + 1))` for `3 ≤ n` (equal
    for `n ∈ {1, 2}`), and vanishing of the shift iff `σ₁ = -τ₁` (`T_{1,(1)}^* = 0`,
    `T_{2,(1)}^* = T_{(1)}`).
  - Theorem 4.3 (Eq. (11)):
    `((n - 1) / 4)(3 σ₁² + 3 τ₁² - 2 σ₁ τ₁) ≤ Δ_F^+(T_{(1)})² ≤ (n - 1)(σ₁² + τ₁²)`.
- **Nonzero-diagonal case (`δ ≠ 0`, Subsection 4.2)**:
  - Shift (Eq. (14)): `γ_n = |δ - |σ₁ + τ₁| cos(π / (n + 1))|`, yielding PSD
    `T̃_{(1)}^+ = T_{1,(1)}^* + γ_n I`.
  - Theorem 4.4: `O(1)` upper bounds on `Δ_F^+(T_{(1)})²` for `δ > 0` and
    `δ ≤ 0`.

For the numerical benchmarks in Examples 3 and 4, see
`Papers.arxiv_2204_05812.TridiagonalExamples`.

## Main declarations

- `Papers.arxiv_2204_05812.tridiag_charpoly_complex`,
  `Papers.arxiv_2204_05812.tridiag_symPart_eigenvalues₀`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_eigenvalues₀_rev`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_eigenvalues₀_mid`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_eigenvalues₀_ne_zero`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_spectral_obstruction`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_charpoly_obstruction`,
  `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart`,
  `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart_counterexample`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_unstructuredPsdDist`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_symPart_psdDist_bounds`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_spectral_radius_shift_zero_iff`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_shift_zero_eq_zero`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_shift_ineq`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_psdDist_sq_bounds`.
- `Papers.arxiv_2204_05812.tridiag_symPart_posSemidef_iff`,
  `Papers.arxiv_2204_05812.tridiagShift`,
  `Papers.arxiv_2204_05812.tridiagShift_eq_abs_sub_of_not_posSemidef`,
  `Papers.arxiv_2204_05812.approxPsdTridiag`,
  `Papers.arxiv_2204_05812.approxPsdTridiag_eq_of_not_posSemidef`,
  `Papers.arxiv_2204_05812.approxPsdTridiag_mem_psdSet`.
- `Papers.arxiv_2204_05812.tridiag_psdDist_sq_upper_of_pos`,
  `Papers.arxiv_2204_05812.tridiag_psdDist_sq_upper_of_nonpos`.

## Source correspondence

Corresponds to `paperfinal.tex`, Section 4:
- Section 4 intro (line 467): `Papers.arxiv_2204_05812.tridiag_charpoly_complex`,
  `Papers.arxiv_2204_05812.tridiag_symPart_eigenvalues₀`.
- Subsection 4.1 (lines 476–492):
  `Papers.arxiv_2204_05812.tridiag_zero_diag_eigenvalues₀_rev`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_eigenvalues₀_mid`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_eigenvalues₀_ne_zero`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_spectral_obstruction`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_charpoly_obstruction`,
  `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart`,
  `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart_counterexample`.
- Proposition 4.1 (lines 493–499):
  `Papers.arxiv_2204_05812.tridiag_zero_diag_unstructuredPsdDist`.
- Corollary 4.2 (Eq. (9), lines 517–523), lines 544–545, and Eq. (10) (lines 551–560):
  `Papers.arxiv_2204_05812.tridiag_zero_diag_symPart_psdDist_bounds`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_spectral_radius_shift_zero_iff`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_shift_zero_eq_zero`,
  `Papers.arxiv_2204_05812.tridiag_zero_diag_shift_ineq`.
- Theorem 4.3 and Eq. (11) (lines 566–574):
  `Papers.arxiv_2204_05812.tridiag_zero_diag_psdDist_sq_bounds`.
- Subsection 4.2 and Eq. (14) (lines 663–679):
  `Papers.arxiv_2204_05812.tridiag_symPart_posSemidef_iff`,
  `Papers.arxiv_2204_05812.tridiagShift`,
  `Papers.arxiv_2204_05812.tridiagShift_eq_abs_sub_of_not_posSemidef`,
  `Papers.arxiv_2204_05812.approxPsdTridiag`,
  `Papers.arxiv_2204_05812.approxPsdTridiag_eq_of_not_posSemidef`,
  `Papers.arxiv_2204_05812.approxPsdTridiag_mem_psdSet`.
- Theorem 4.4 (lines 683–697):
  `Papers.arxiv_2204_05812.tridiag_psdDist_sq_upper_of_pos`,
  `Papers.arxiv_2204_05812.tridiag_psdDist_sq_upper_of_nonpos`.

## Formalization Notes

- In Subsection 4.1 (`paperfinal.tex:487-491`), the assertion that Higham's nearest PSD
  matrix to `T_{1,(1)}^*` (`δ = 0`) cannot have the spectrum of a tridiagonal Toeplitz matrix
  fails at order `n = 2` (even for `k = 1 ≤ ⌊n / 2⌋` and `σ₁ + τ₁ ≠ 0`), as witnessed by
  `Papers.arxiv_2204_05812.tridiag_two_zero_diag_posSemidefPart_counterexample`. The obstruction
  holds for all `3 ≤ n` with `σ₁ + τ₁ ≠ 0` against both symmetric tridiagonal Toeplitz
  spectra (`Papers.arxiv_2204_05812.tridiag_zero_diag_spectral_obstruction`) and general
  (possibly nonsymmetric) tridiagonal Toeplitz characteristic polynomials
  (`Papers.arxiv_2204_05812.tridiag_zero_diag_charpoly_obstruction`); see
  `README.md#formalization-notes`.
- In Subsection 4.1 (`paperfinal.tex:484-485`), `tridiag_zero_diag_eigenvalues₀_ne_zero`
  explicitly includes `σ₁ + τ₁ ≠ 0` (since `σ₁ + τ₁ = 0` yields `T_{1,(1)}^* = 0`).
- In Subsection 4.1 (`paperfinal.tex:544-545`), `tridiag_zero_diag_spectral_radius_shift_zero_iff`
  explicitly includes `2 ≤ n` (matching `k = 1 ≤ ⌊n / 2⌋`, since `cos(π / 2) = 0` at `n = 1`).
- Proposition 4.1, Corollary 4.2, Eq. (10), Theorem 4.3, Subsection 4.2, and Theorem 4.4
  explicitly include `1 ≤ n` to prevent `0 × 0` vacuity and natural-number subtraction
  underflow in `n - 1`. The prose `O(1)` flop-count remark in Theorem 4.4
  (`paperfinal.tex:696`) is noted in `README.md`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05812

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. General Tridiagonal Spectrum and Zero-Diagonal Analysis (`δ = 0`) -/

section ZeroDiag

/-- Complex characteristic polynomial of `T_{(1)} = (n; 1; σ₁, δ, τ₁)` (`s² = σ₁ τ₁`). -/
theorem tridiag_charpoly_complex (n : ℕ) (σ₁ δ τ₁ s : ℂ) (hs : s ^ 2 = σ₁ * τ₁) :
    (tridiagToeplitz n σ₁ δ τ₁).charpoly =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (δ + 2 * s *
        ((Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ))) :=
  charpoly_tridiagToeplitz_complex n σ₁ δ τ₁ s hs

/-- Decreasingly ordered eigenvalues of `T_{1,(1)}^* = (n; 1; (σ₁ + τ₁) / 2, δ, (σ₁ + τ₁) / 2)`:
`λ_j = δ + |σ₁ + τ₁| cos((j + 1) π / (n + 1))`. -/
theorem tridiag_symPart_eigenvalues₀ (n : ℕ) (σ₁ δ τ₁ : ℝ)
    (j : Fin (Fintype.card (Fin n))) :
    (isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2) δ).eigenvalues₀ j =
      δ + |σ₁ + τ₁| * Real.cos
        ((((Fin.cast (Fintype.card_fin n) j).1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  rw [eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_def]
  have h2 : 2 * |(σ₁ + τ₁) / 2| = |σ₁ + τ₁| := by
    rw [abs_div, abs_two]
    ring
  rw [h2]

/-- Spectral negation symmetry around `0` for `δ = 0`:
`λ_{n - 1 - j}(T_{1,(1)}^*) = -λ_j(T_{1,(1)}^*)`. -/
theorem tridiag_zero_diag_eigenvalues₀_rev (n : ℕ) (σ₁ τ₁ : ℝ)
    (j : Fin (Fintype.card (Fin n))) :
    (isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2) 0).eigenvalues₀ (Fin.rev j) =
      -(isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2) 0).eigenvalues₀ j :=
  eigenvalues₀_tridiagToeplitz_zero_diag_rev ((σ₁ + τ₁) / 2) j

/-- For odd order `n = 2 m + 1` and `δ = 0`, the middle eigenvalue of `T_{1,(1)}^*` vanishes. -/
theorem tridiag_zero_diag_eigenvalues₀_mid (m : ℕ) (σ₁ τ₁ : ℝ) :
    (isHermitian_tridiagToeplitz_symm (2 * m + 1) ((σ₁ + τ₁) / 2) 0).eigenvalues₀
      ⟨m, by simp only [Fintype.card_fin]; omega⟩ = 0 :=
  eigenvalues₀_tridiagToeplitz_zero_diag_mid ((σ₁ + τ₁) / 2)

/-- For even order `n` and `σ₁ + τ₁ ≠ 0`, no eigenvalue of `T_{1,(1)}^*` (`δ = 0`) vanishes. -/
theorem tridiag_zero_diag_eigenvalues₀_ne_zero {n : ℕ} (hn : Even n) {σ₁ τ₁ : ℝ}
    (hne : σ₁ + τ₁ ≠ 0) (j : Fin (Fintype.card (Fin n))) :
    (isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2) 0).eigenvalues₀ j ≠ 0 :=
  eigenvalues₀_tridiagToeplitz_zero_diag_ne_zero hn (div_ne_zero hne two_ne_zero) j

/-- Zero-diagonal spectral obstruction: for `3 ≤ n` and `σ₁ + τ₁ ≠ 0`, no symmetric tridiagonal
Toeplitz matrix has the same sorted eigenvalues as `(T_{1,(1)}^*)_+`. -/
theorem tridiag_zero_diag_spectral_obstruction {n : ℕ} (hn : 3 ≤ n) {σ₁ τ₁ : ℝ}
    (hne : σ₁ + τ₁ ≠ 0) :
    ¬ ∃ s' δ' : ℝ,
      (isHermitian_tridiagToeplitz_symm n s' δ').eigenvalues₀ =
        (isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2)
          0).isHermitian_posSemidefPart.eigenvalues₀ :=
  not_exists_tridiagToeplitz_eigenvalues₀_eq_posSemidefPart_zero_diag hn
    (div_ne_zero hne two_ne_zero)

private lemma roots_prod_X_sub_C_univ {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∏ i : ι, (Polynomial.X - Polynomial.C (f i))).roots = (Finset.univ : Finset ι).val.map f := by
  rw [Polynomial.roots_prod _ _
    (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _)]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]

/-- Zero-diagonal characteristic-polynomial obstruction: for `3 ≤ n` and `σ₁ + τ₁ ≠ 0`, no
(possibly nonsymmetric) real tridiagonal Toeplitz matrix has the same characteristic polynomial
(spectrum with multiplicity) as `(T_{1,(1)}^*)_+`. -/
theorem tridiag_zero_diag_charpoly_obstruction {n : ℕ} (hn : 3 ≤ n) {σ₁ τ₁ : ℝ}
    (hne : σ₁ + τ₁ ≠ 0) :
    ¬ ∃ σ₁' δ' τ₁' : ℝ,
      (tridiagToeplitz n σ₁' δ' τ₁').charpoly =
        (isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2) 0).posSemidefPart.charpoly := by
  rintro ⟨σ₁', δ', τ₁', hEq⟩
  set hS := isHermitian_tridiagToeplitz_symm n ((σ₁ + τ₁) / 2) 0
  set P := hS.posSemidefPart
  set hP := hS.isHermitian_posSemidefPart
  have hP_charpoly :
      P.charpoly =
        ∏ k : Fin (Fintype.card (Fin n)), (Polynomial.X - Polynomial.C (hP.eigenvalues₀ k)) := by
    have hspec : P = (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
        diagonal hP.eigenvalues * star (hP.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) :=
      hP.spectral_theorem
    have hchar : P.charpoly = (diagonal hP.eigenvalues).charpoly := by
      conv_lhs => rw [hspec]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
        Unitary.coe_star_mul_self hP.eigenvectorUnitary, Matrix.one_mul]
    rw [hchar, Matrix.charpoly_diagonal]
    refine (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n))))
      (fun k : Fin (Fintype.card (Fin n)) ↦ Polynomial.X - Polynomial.C (hP.eigenvalues₀ k))
      (fun i : Fin n ↦ Polynomial.X - Polynomial.C (hP.eigenvalues i))
      fun k ↦ ?_).symm
    rw [IsHermitian.eigenvalues_apply_equivOfCardEq]
  have hs' : ∃ s' : ℂ, s' ^ 2 = (σ₁' : ℂ) * (τ₁' : ℂ) := by
    rcases le_total 0 (σ₁' * τ₁') with hnn | hnp
    · refine ⟨(Real.sqrt (σ₁' * τ₁') : ℝ), ?_⟩
      exact_mod_cast Real.sq_sqrt hnn
    · refine ⟨Complex.I * (Real.sqrt (-(σ₁' * τ₁')) : ℝ), ?_⟩
      rw [mul_pow, Complex.I_sq]
      have hsq : ((Real.sqrt (-(σ₁' * τ₁')) : ℝ) : ℂ) ^ 2 = (-(σ₁' * τ₁') : ℂ) := by
        exact_mod_cast Real.sq_sqrt (neg_nonneg.mpr hnp)
      rw [hsq]
      ring
  obtain ⟨s', hs'⟩ := hs'
  have hC :
      (∏ j : Fin n, (Polynomial.X - Polynomial.C ((δ' : ℂ) + 2 * s' *
        ((Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ)))) =
        ∏ k : Fin (Fintype.card (Fin n)),
          (Polynomial.X - Polynomial.C ((hP.eigenvalues₀ k : ℝ) : ℂ)) := by
    have hmap := congrArg (Polynomial.map Complex.ofRealHom) hEq
    have hTmap : (tridiagToeplitz n σ₁' δ' τ₁').map Complex.ofRealHom =
        tridiagToeplitz n (σ₁' : ℂ) (δ' : ℂ) (τ₁' : ℂ) := by
      ext i j
      simp only [Matrix.map_apply, tridiagToeplitz_def, bandedToeplitz_def, Matrix.of_apply]
      split_ifs <;> simp
    rw [← Matrix.charpoly_map, hTmap,
      charpoly_tridiagToeplitz_complex n (σ₁' : ℂ) (δ' : ℂ) (τ₁' : ℂ) s' hs'] at hmap
    rw [← Matrix.charpoly_map, Matrix.charpoly_map, hP_charpoly, Polynomial.map_prod] at hmap
    refine hmap.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hroots := congrArg Polynomial.roots hC
  rw [roots_prod_X_sub_C_univ, roots_prod_X_sub_C_univ] at hroots
  let k0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp only [Fintype.card_fin]; omega⟩
  let k1 : Fin (Fintype.card (Fin n)) := ⟨n - 2, by simp only [Fintype.card_fin]; omega⟩
  let k2 : Fin (Fintype.card (Fin n)) := ⟨n - 1, by simp only [Fintype.card_fin]; omega⟩
  have hs_ne : (σ₁ + τ₁) / 2 ≠ 0 := div_ne_zero hne two_ne_zero
  have hS0 : 0 < hS.eigenvalues₀ k0 := by
    rw [eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_def, zero_add]
    have hcos : 0 < Real.cos (Real.pi / ((n : ℝ) + 1)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have hpi := Real.pi_pos
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        nlinarith [div_pos hpi hn_pos]
      · rw [div_lt_div_iff₀ (by positivity) two_pos]
        have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [Real.pi_pos]
    have harg : ((((Fin.cast (Fintype.card_fin n) k0).1 + 1 : ℕ) : ℝ) * Real.pi /
        ((n : ℝ) + 1)) = Real.pi / ((n : ℝ) + 1) := by simp [k0]
    rw [harg]
    exact mul_pos (mul_pos two_pos (abs_pos.mpr hs_ne)) hcos
  have hS1 : hS.eigenvalues₀ k1 ≤ 0 := by
    rw [eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_def, zero_add]
    have hle : Real.pi / 2 ≤ ((n - 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; nlinarith [Real.pi_pos]
    have hlt_pi : ((n - 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) ≤ Real.pi + Real.pi / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hn3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; nlinarith [Real.pi_pos]
    have harg : ((((Fin.cast (Fintype.card_fin n) k1).1 + 1 : ℕ) : ℝ) * Real.pi /
        ((n : ℝ) + 1)) = ((n - 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1) := by
      simp only [k1, Fin.val_cast]
      have : n - 2 + 1 = n - 1 := by omega
      rw [this]
    rw [harg]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (Real.cos_nonpos_of_pi_div_two_le_of_le hle hlt_pi)
  have hS2 : hS.eigenvalues₀ k2 ≤ 0 :=
    le_trans (hS.eigenvalues₀_antitone (by simp only [Fin.le_def, k1, k2]; omega)) hS1
  have hp0 : 0 < hP.eigenvalues₀ k0 := by
    rw [hS.eigenvalues₀_posSemidefPart]; exact lt_max_of_lt_left hS0
  have hp1 : hP.eigenvalues₀ k1 = 0 := by
    rw [hS.eigenvalues₀_posSemidefPart, max_eq_right hS1]
  have hp2 : hP.eigenvalues₀ k2 = 0 := by
    rw [hS.eigenvalues₀_posSemidefPart, max_eq_right hS2]
  by_cases hs0 : s' = 0
  · subst hs0
    have hroots0 : (Finset.univ : Finset (Fin n)).val.map (fun _ : Fin n ↦ (δ' : ℂ)) =
        (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val.map
          (fun k ↦ ((hP.eigenvalues₀ k : ℝ) : ℂ)) := by
      simpa using hroots
    have hmem0 : ((hP.eigenvalues₀ k0 : ℝ) : ℂ) ∈
        (Finset.univ : Finset (Fin n)).val.map (fun _ : Fin n ↦ (δ' : ℂ)) := by
      rw [hroots0]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k0)
    have hmem2 : ((hP.eigenvalues₀ k2 : ℝ) : ℂ) ∈
        (Finset.univ : Finset (Fin n)).val.map (fun _ : Fin n ↦ (δ' : ℂ)) := by
      rw [hroots0]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ k2)
    rw [Multiset.mem_map] at hmem0 hmem2
    rcases hmem0 with ⟨_, _, h0⟩
    rcases hmem2 with ⟨_, _, h2⟩
    have h0' : hP.eigenvalues₀ k0 = hP.eigenvalues₀ k2 :=
      Complex.ofReal_injective (h0.symm.trans h2)
    linarith
  · have hinj : Function.Injective (fun j : Fin n ↦ (δ' : ℂ) + 2 * s' *
        ((Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ)) := by
      intro a b hab
      have h1 :
          2 * s' * ((Real.cos (((a.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ) =
            2 * s' * ((Real.cos (((b.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ) :=
        add_left_cancel hab
      have h2 : ((Real.cos (((a.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ) =
          ((Real.cos (((b.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ) :=
        mul_left_cancel₀ (mul_ne_zero two_ne_zero hs0) h1
      have hcos : Real.cos (((a.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
          Real.cos (((b.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) :=
        Complex.ofReal_injective h2
      have hmem : ∀ j : Fin n, (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) ∈
          Set.Icc 0 Real.pi := by
        intro j
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        have hj : ((j.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast Nat.le_succ_of_le j.isLt
        nlinarith [Real.pi_pos]
      have harg := Real.strictAntiOn_cos.injOn (hmem a) (hmem b) hcos
      have hmul : ((a.1 + 1 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 1)) =
          ((b.1 + 1 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 1)) := by
        simpa [mul_div_assoc] using harg
      have hpos_step : Real.pi / ((n : ℝ) + 1) ≠ 0 := div_ne_zero Real.pi_ne_zero (by positivity)
      have hnat : a.1 + 1 = b.1 + 1 := Nat.cast_injective (mul_right_cancel₀ hpos_step hmul)
      exact Fin.ext (by omega)
    have hnodup :
        ((Finset.univ : Finset (Fin n)).val.map (fun j : Fin n ↦ (δ' : ℂ) + 2 * s' *
          ((Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) : ℝ) : ℂ))).Nodup :=
      Multiset.Nodup.map hinj Finset.univ.nodup
    rw [hroots] at hnodup
    have hk12 : k1 ≠ k2 := by
      intro h
      have := congrArg Fin.val h
      simp [k1, k2] at this
      omega
    have hsub : ({k1, k2} : Finset (Fin (Fintype.card (Fin n)))).val ≤
        (Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val :=
      Finset.val_le_iff.mpr fun x _ ↦ Finset.mem_univ x
    have hle2 : 2 ≤ Multiset.count (0 : ℂ)
        ((Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val.map
          (fun k ↦ ((hP.eigenvalues₀ k : ℝ) : ℂ))) := by
      have hmap_le := Multiset.map_le_map (f := fun k ↦ ((hP.eigenvalues₀ k : ℝ) : ℂ)) hsub
      have hcount := Multiset.count_le_of_le (0 : ℂ) hmap_le
      have hc : Multiset.count (0 : ℂ)
          (({k1, k2} : Finset (Fin (Fintype.card (Fin n)))).val.map
            (fun k ↦ ((hP.eigenvalues₀ k : ℝ) : ℂ))) = 2 := by
        rw [Finset.insert_val_of_notMem (by simp [hk12]), Finset.singleton_val]
        simp [hp1, hp2]
      linarith
    have hle1 : Multiset.count (0 : ℂ)
        ((Finset.univ : Finset (Fin (Fintype.card (Fin n)))).val.map
          (fun k ↦ ((hP.eigenvalues₀ k : ℝ) : ℂ))) ≤ 1 :=
      Multiset.nodup_iff_count_le_one.mp hnodup 0
    omega

/-- Exact `n = 2` positive semidefinite part for `δ = 0`:
`(2; 1; (σ₁ + τ₁) / 2, 0, (σ₁ + τ₁) / 2)_+ =`
`(2; 1; (σ₁ + τ₁) / 4, |σ₁ + τ₁| / 4, (σ₁ + τ₁) / 4)`. -/
theorem tridiag_two_zero_diag_posSemidefPart (σ₁ τ₁ : ℝ) :
    (isHermitian_tridiagToeplitz_symm 2 ((σ₁ + τ₁) / 2) 0).posSemidefPart =
      tridiagToeplitz 2 ((σ₁ + τ₁) / 4) (|σ₁ + τ₁| / 4) ((σ₁ + τ₁) / 4) := by
  rw [posSemidefPart_tridiagToeplitz_two_zero_diag]
  have h1 : ((σ₁ + τ₁) / 2) / 2 = (σ₁ + τ₁) / 4 := by ring
  have h2 : |(σ₁ + τ₁) / 2| / 2 = |σ₁ + τ₁| / 4 := by
    rw [abs_div, abs_two]
    ring
  rw [h1, h2]

/-- Explicit `2 × 2` witness `T = (2; 1; 1, 0, 1)` (`n = 2`, `k = 1 ≤ ⌊n / 2⌋`,
`σ₁ + τ₁ = 2 ≠ 0`) for which `T_{1,(1)}^* = T` has `n / 2 = 1` positive eigenvalue and `1`
negative eigenvalue, yet Higham's nearest PSD matrix `T_+ = (2; 1; 1 / 2, 1 / 2, 1 / 2)` is
itself symmetric tridiagonal Toeplitz. -/
theorem tridiag_two_zero_diag_posSemidefPart_counterexample :
    let hT := isHermitian_tridiagToeplitz_symm 2 1 0
    (0 < hT.eigenvalues₀ 0 ∧ hT.eigenvalues₀ 1 < 0) ∧
      hT.posSemidefPart = tridiagToeplitz 2 (1 / 2) (1 / 2) (1 / 2) ∧
      hT.posSemidefPart ∈ bandedToeplitzPsdSet 2 1 ∧
      ∃ s' δ' : ℝ,
        (isHermitian_tridiagToeplitz_symm 2 s' δ').eigenvalues₀ =
          hT.isHermitian_posSemidefPart.eigenvalues₀ := by
  intro hT
  have heig0 : hT.eigenvalues₀ 0 = 1 := by
    rw [eigenvalues₀_tridiagToeplitz_symm, tridiagSymmEig_def]
    have harg : ((((Fin.cast (Fintype.card_fin 2) 0).1 + 1 : ℕ) : ℝ) * Real.pi /
        (((2 : ℕ) : ℝ) + 1)) = Real.pi / 3 := by
      simp only [Fin.val_cast, Fin.val_zero, zero_add, Nat.cast_one, one_mul, Nat.cast_ofNat]
      ring
    rw [harg, Real.cos_pi_div_three]
    norm_num
  have heig1 : hT.eigenvalues₀ 1 = -1 := by
    have hrev : (1 : Fin (Fintype.card (Fin 2))) = Fin.rev 0 := rfl
    rw [hrev, eigenvalues₀_tridiagToeplitz_zero_diag_rev]
    rw [heig0]
  have hpos : hT.posSemidefPart = tridiagToeplitz 2 (1 / 2) (1 / 2) (1 / 2) := by
    rw [posSemidefPart_tridiagToeplitz_two_zero_diag]
    norm_num
  have hmem : hT.posSemidefPart ∈ bandedToeplitzPsdSet 2 1 := by
    rw [mem_bandedToeplitzPsdSet_iff]
    refine ⟨?_, ?_, hT.posSemidef_posSemidefPart⟩
    · rw [hpos, tridiagToeplitz_def]
      exact isToeplitz_bandedToeplitz _ _ _
    · rw [hpos, tridiagToeplitz_def]
      exact isBanded_bandedToeplitz _ _ _
  have heig_congr : ∀ {A B : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.IsHermitian)
      (hB : B.IsHermitian), A = B → hA.eigenvalues₀ = hB.eigenvalues₀ := by
    intro A B hA hB hAB
    subst hAB
    rfl
  refine ⟨⟨by linarith, by linarith⟩, hpos, hmem, ⟨1 / 2, 1 / 2, ?_⟩⟩
  exact heig_congr _ _ hpos.symm

/-- For `1 ≤ n`, the unstructured PSD distance of the symmetric part `T_{1,(1)}^*` (`δ = 0`)
is `δ_F^+(T_{1,(1)}^*) = (√(n - 1) / 2) |σ₁ + τ₁|`. -/
theorem tridiag_zero_diag_unstructuredPsdDist {n : ℕ} (hn : 1 ≤ n) (σ₁ τ₁ : ℝ) :
    psdDist (bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁)) =
      (√((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| := by
  have hsq : psdDist (bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁)) ^ 2 =
      ((√((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁|) ^ 2 := by
    rw [bandedToeplitzSymPart_def, bandedToeplitz_one_eq_tridiagToeplitz,
      psdDist_tridiagToeplitz_zero_diag_sq hn]
    have hnn : (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    conv_rhs => rw [mul_pow, div_pow, Real.sq_sqrt hnn, sq_abs]
    ring
  refine le_antisymm
    (le_of_sq_le_sq (le_of_eq hsq) (by positivity))
    (le_of_sq_le_sq (le_of_eq hsq.symm) (psdDist_nonneg _))

/-- Zero-diagonal symmetric-part structured PSD distance bounds for all `1 ≤ n`:
`(√(n - 1) / 2) |σ₁ + τ₁| ≤ Δ_F^+(T_{1,(1)}^*) ≤ √((n - 1) / 2) |σ₁ + τ₁|`. -/
theorem tridiag_zero_diag_symPart_psdDist_bounds {n : ℕ} (hn : 1 ≤ n) (σ₁ τ₁ : ℝ) :
    let T₁ := bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁)
    (√((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| ≤ bandedToeplitzPsdDist n 1 T₁ ∧
      bandedToeplitzPsdDist n 1 T₁ ≤ √(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| := by
  intro T₁
  have hlo : (√((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| ≤ bandedToeplitzPsdDist n 1 T₁ := by
    rw [← tridiag_zero_diag_unstructuredPsdDist hn σ₁ τ₁]
    exact psdDist_le_bandedToeplitzPsdDist n 1 T₁
  have hup_sq : bandedToeplitzPsdDist n 1 T₁ ^ 2 ≤
      (√(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁|) ^ 2 := by
    have h0 := bandedToeplitzPsdDist_le_of_mem (zero_mem_bandedToeplitzPsdSet n 1 :
      (0 : Matrix (Fin n) (Fin n) ℝ) ∈ bandedToeplitzPsdSet n 1) (A := T₁)
    rw [sub_zero] at h0
    have hT1_sq : ‖T₁‖ ^ 2 = ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ + τ₁) ^ 2 := by
      dsimp only [T₁]
      rw [bandedToeplitzSymPart_def, frobenius_norm_sq_bandedToeplitz hn]
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
      ring
    have hsq : bandedToeplitzPsdDist n 1 T₁ ^ 2 ≤ ‖T₁‖ ^ 2 := by
      nlinarith [bandedToeplitzPsdDist_nonneg n 1 T₁]
    rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
    linarith
  exact ⟨hlo, le_of_sq_le_sq hup_sq (by positivity)⟩

/-- For `2 ≤ n`, the zero-diagonal spectral-radius shift `γ_n = |σ₁ + τ₁| cos(π / (n + 1))`
vanishes if and only if `σ₁ = -τ₁`. -/
theorem tridiag_zero_diag_spectral_radius_shift_zero_iff {n : ℕ} (hn : 2 ≤ n) (σ₁ τ₁ : ℝ) :
    |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) = 0 ↔ σ₁ = -τ₁ := by
  have hcos_pos : 0 < Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have hpi := Real.pi_pos
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      nlinarith [div_pos hpi hn_pos]
    · rw [div_lt_div_iff₀ (by positivity) two_pos]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.pi_pos]
  rw [mul_eq_zero, or_iff_left hcos_pos.ne', abs_eq_zero]
  exact ⟨fun h ↦ eq_neg_of_add_eq_zero_left h, fun h ↦ by rw [h, neg_add_cancel]⟩

/-- When `σ₁ = -τ₁` (so `γ_n = 0`), the symmetric part `T_{1,(1)}^*` (`δ = 0`) vanishes and the
skew-symmetric part `T_{2,(1)}^*` equals `T_{(1)} = (n; 1; σ₁, 0, τ₁)`. -/
theorem tridiag_zero_diag_shift_zero_eq_zero (n : ℕ) {σ₁ τ₁ : ℝ} (h : σ₁ = -τ₁) :
    bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁) = 0 ∧
      bandedToeplitzSkewPart n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁) = tridiagToeplitz n σ₁ 0 τ₁ := by
  subst h
  constructor
  · rw [bandedToeplitzSymPart_def, bandedToeplitz_one_eq_tridiagToeplitz]
    have h0 : ((-τ₁ + τ₁) / 2 : ℝ) = 0 := by ring
    simp only [h0]
    ext i j
    rw [Matrix.zero_apply]
    by_cases h0ij : i = j
    · subst h0ij; exact tridiagToeplitz_apply_self _ _ _ _ _
    · by_cases hup : i.1 + 1 = j.1
      · exact tridiagToeplitz_apply_upper _ _ _ hup
      · by_cases hlo : j.1 + 1 = i.1
        · exact tridiagToeplitz_apply_lower _ _ _ hlo
        · have hne : i.1 ≠ j.1 := Fin.val_ne_of_ne h0ij
          exact tridiagToeplitz_apply_of_dist_gt _ _ _ (by omega)
  · rw [bandedToeplitzSkewPart_def, bandedToeplitz_one_eq_tridiagToeplitz, tridiagToeplitz_def,
      tridiagToeplitz_def]
    congr 1
    · ext _; ring
    · ext _; ring

private lemma cos_pi_div_add_one_nonneg {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := by
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have hpi := Real.pi_pos
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    linarith [div_pos hpi hn_pos]
  · rw [div_le_div_iff₀ (by positivity) two_pos]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [Real.pi_pos]

/-- Comparison between zero-diagonal Frobenius bounds for all `1 ≤ n`:
`√((n - 1) / 2) |σ₁ + τ₁| ≤ √n |σ₁ + τ₁| cos(π / (n + 1))`, with equality when `n ∈ {1, 2}`,
`1 / 2 ≤ cos²(π / (n + 1))` when `3 ≤ n`, and strict inequality whenever `3 ≤ n` and
`σ₁ + τ₁ ≠ 0`. -/
theorem tridiag_zero_diag_shift_ineq {n : ℕ} (hn : 1 ≤ n) (σ₁ τ₁ : ℝ) :
    √(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| ≤
        √(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) ∧
      ((n = 1 ∨ n = 2) →
        √(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| =
          √(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1))) ∧
      (3 ≤ n → 1 / 2 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2) ∧
      ((3 ≤ n ∧ σ₁ + τ₁ ≠ 0) →
        √(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| <
          √(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1))) := by
  have hcos_nn : 0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := cos_pi_div_add_one_nonneg hn
  have hcos_ge : 3 ≤ n → 1 / 2 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2 := by
    intro hn3
    have hmem4 : Real.pi / 4 ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmemn : Real.pi / ((n : ℝ) + 1) ∈ Set.Icc 0 Real.pi := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ (by positivity)]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
      nlinarith [Real.pi_pos]
    have hle_arg : Real.pi / ((n : ℝ) + 1) ≤ Real.pi / 4 := by
      gcongr
      exact_mod_cast (by omega : (4 : ℕ) ≤ n + 1)
    have hle_cos : Real.cos (Real.pi / 4) ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) :=
      Real.strictAntiOn_cos.antitoneOn hmemn hmem4 hle_arg
    have hsq4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hcos4_nn : 0 ≤ Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]; positivity
    nlinarith
  have heq12 : (n = 1 ∨ n = 2) →
      √(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| =
        √(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rintro (rfl | rfl)
    · have harg : Real.pi / (((1 : ℕ) : ℝ) + 1) = Real.pi / 2 := by norm_num
      rw [harg, Real.cos_pi_div_two]
      norm_num
    · have harg : Real.pi / (((2 : ℕ) : ℝ) + 1) = Real.pi / 3 := by norm_num
      rw [harg, Real.cos_pi_div_three]
      have hsq : (√(((2 - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁|) ^ 2 =
          (√((2 : ℕ) : ℝ) * |σ₁ + τ₁| * (1 / 2)) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
        norm_num
        ring
      refine le_antisymm
        (le_of_sq_le_sq (le_of_eq hsq) (by positivity))
        (le_of_sq_le_sq (le_of_eq hsq.symm) (by positivity))
  have hlt3 : (3 ≤ n ∧ σ₁ + τ₁ ≠ 0) →
      √(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| <
        √(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rintro ⟨hn3, hne⟩
    have hsq_lt : (√(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁|) ^ 2 <
        (√(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1))) ^ 2 := by
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn, Nat.cast_one]
      have hcos2 := hcos_ge hn3
      have habs_pos : 0 < |σ₁ + τ₁| ^ 2 := sq_pos_of_pos (abs_pos.mpr hne)
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (Nat.cast_nonneg n),
        hcast]
      have h1 : ((n : ℝ) - 1) / 2 < (n : ℝ) * Real.cos (Real.pi / ((n : ℝ) + 1)) ^ 2 := by
        nlinarith
      nlinarith
    by_contra hnot
    push Not at hnot
    have hsq_le : (√(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1))) ^ 2 ≤
        (√(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁|) ^ 2 := by
      have hrhs_nn : 0 ≤ √(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
        positivity
      nlinarith
    linarith
  have hle_all : √(((n - 1 : ℕ) : ℝ) / 2) * |σ₁ + τ₁| ≤
      √(n : ℝ) * |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rcases lt_or_ge n 3 with hn_lt3 | hn3
    · have hor : n = 1 ∨ n = 2 := by omega
      exact (heq12 hor).le
    · by_cases hne : σ₁ + τ₁ = 0
      · simp [hne]
      · exact (hlt3 ⟨hn3, hne⟩).le
  exact ⟨hle_all, heq12, hcos_ge, hlt3⟩

/-- Lower and upper bounds on the squared `3`-banded Toeplitz PSD distance for `1 ≤ n` and
`T_{(1)} = (n; 1; σ₁, 0, τ₁)`:
`((n - 1) / 4)(3 σ₁² + 3 τ₁² - 2 σ₁ τ₁) ≤ Δ_F^+(T_{(1)})² ≤ (n - 1)(σ₁² + τ₁²)`. -/
theorem tridiag_zero_diag_psdDist_sq_bounds {n : ℕ} (hn : 1 ≤ n) (σ₁ τ₁ : ℝ) :
    ((n - 1 : ℕ) : ℝ) / 4 * (3 * σ₁ ^ 2 + 3 * τ₁ ^ 2 - 2 * σ₁ * τ₁) ≤
        bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ 0 τ₁) ^ 2 ∧
      bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ 0 τ₁) ^ 2 ≤
        ((n - 1 : ℕ) : ℝ) * (σ₁ ^ 2 + τ₁ ^ 2) := by
  set T := tridiagToeplitz n σ₁ 0 τ₁
  have hlo : ((n - 1 : ℕ) : ℝ) / 4 * (3 * σ₁ ^ 2 + 3 * τ₁ ^ 2 - 2 * σ₁ * τ₁) ≤
      bandedToeplitzPsdDist n 1 T ^ 2 := by
    rw [← psdDist_tridiagToeplitz_zero_diag_sq hn σ₁ τ₁]
    have hle := psdDist_le_bandedToeplitzPsdDist n 1 T
    nlinarith [psdDist_nonneg T]
  have hup : bandedToeplitzPsdDist n 1 T ^ 2 ≤ ((n - 1 : ℕ) : ℝ) * (σ₁ ^ 2 + τ₁ ^ 2) := by
    have h0 := bandedToeplitzPsdDist_le_of_mem (zero_mem_bandedToeplitzPsdSet n 1 :
      (0 : Matrix (Fin n) (Fin n) ℝ) ∈ bandedToeplitzPsdSet n 1) (A := T)
    rw [sub_zero] at h0
    have hnorm_sq : ‖T‖ ^ 2 = ((n - 1 : ℕ) : ℝ) * (σ₁ ^ 2 + τ₁ ^ 2) := by
      rw [show T = bandedToeplitz n 1 (fun _ ↦ σ₁) 0 (fun _ ↦ τ₁) from rfl,
        frobenius_norm_sq_bandedToeplitz hn]
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
      ring
    nlinarith [bandedToeplitzPsdDist_nonneg n 1 T]
  exact ⟨hlo, hup⟩

end ZeroDiag

/-! ### 2. General Nonzero-Diagonal Tridiagonal Shift and Upper Bounds -/

section NonzeroDiag

/-- Sharp PSD criterion for `T_{1,(1)}^* = (n; 1; (σ₁ + τ₁) / 2, δ, (σ₁ + τ₁) / 2)` (`1 ≤ n`):
it is positive semidefinite iff `|σ₁ + τ₁| cos(π / (n + 1)) ≤ δ`. -/
theorem tridiag_symPart_posSemidef_iff {n : ℕ} (hn : 1 ≤ n) (σ₁ δ τ₁ : ℝ) :
    (bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁)).PosSemidef ↔
      |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) ≤ δ := by
  rw [bandedToeplitzSymPart_def, bandedToeplitz_one_eq_tridiagToeplitz,
    posSemidef_tridiagToeplitz_iff hn]
  have h2 : 2 * |(σ₁ + τ₁) / 2| = |σ₁ + τ₁| := by
    rw [abs_div, abs_two]
    ring
  rw [h2]

/-- Tridiagonal spectral-radius diagonal shift:
`γ_n = max 0 (|σ₁ + τ₁| cos(π / (n + 1)) - δ)`. -/
@[expose] def tridiagShift (n : ℕ) (σ₁ δ τ₁ : ℝ) : ℝ :=
  max 0 (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ)

theorem tridiagShift_def (n : ℕ) (σ₁ δ τ₁ : ℝ) :
    tridiagShift n σ₁ δ τ₁ = max 0 (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ) := rfl

theorem tridiagShift_nonneg (n : ℕ) (σ₁ δ τ₁ : ℝ) : 0 ≤ tridiagShift n σ₁ δ τ₁ :=
  le_max_left 0 _

/-- When `T_{1,(1)}^*` is not positive semidefinite (`1 ≤ n`), `tridiagShift n σ₁ δ τ₁` equals
`|δ - |σ₁ + τ₁| cos(π / (n + 1))|`. -/
theorem tridiagShift_eq_abs_sub_of_not_posSemidef {n : ℕ} (hn : 1 ≤ n) {σ₁ δ τ₁ : ℝ}
    (hnot : ¬ (bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁)).PosSemidef) :
    tridiagShift n σ₁ δ τ₁ = |δ - |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1))| := by
  have hlt : δ < |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rw [tridiag_symPart_posSemidef_iff hn] at hnot
    exact lt_of_not_ge hnot
  rw [tridiagShift_def, max_eq_right (sub_nonneg.mpr hlt.le), abs_of_neg (sub_neg.mpr hlt),
    neg_sub]

/-- Approximate nearest symmetric PSD tridiagonal Toeplitz matrix
`T̃_{(1)}^+ = T_{1,(1)}^* + γ_n I_n`. -/
@[expose] def approxPsdTridiag (n : ℕ) (σ₁ δ τ₁ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) +
    tridiagShift n σ₁ δ τ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)

theorem approxPsdTridiag_def (n : ℕ) (σ₁ δ τ₁ : ℝ) :
    approxPsdTridiag n σ₁ δ τ₁ =
      bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) +
        tridiagShift n σ₁ δ τ₁ • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

/-- Explicit `tridiagToeplitz` representation of `approxPsdTridiag n σ₁ δ τ₁`. -/
theorem approxPsdTridiag_eq_tridiagToeplitz (n : ℕ) (σ₁ δ τ₁ : ℝ) :
    approxPsdTridiag n σ₁ δ τ₁ =
      tridiagToeplitz n ((σ₁ + τ₁) / 2) (δ + tridiagShift n σ₁ δ τ₁) ((σ₁ + τ₁) / 2) := by
  rw [approxPsdTridiag_def, bandedToeplitzSymPart_def, bandedToeplitz_one_eq_tridiagToeplitz,
    tridiagToeplitz_add_smul_one]

/-- Real Hermitian certificate for `approxPsdTridiag n σ₁ δ τ₁`. -/
theorem isHermitian_approxPsdTridiag (n : ℕ) (σ₁ δ τ₁ : ℝ) :
    (approxPsdTridiag n σ₁ δ τ₁).IsHermitian := by
  rw [approxPsdTridiag_eq_tridiagToeplitz]
  exact isHermitian_tridiagToeplitz_symm n _ _

/-- When `T_{1,(1)}^*` is not positive semidefinite (`1 ≤ n`),
`T̃_{(1)}^+ = (n; 1; (σ₁ + τ₁) / 2, |σ₁ + τ₁| cos(π / (n + 1)), (σ₁ + τ₁) / 2)`. -/
theorem approxPsdTridiag_eq_of_not_posSemidef {n : ℕ} (hn : 1 ≤ n) {σ₁ δ τ₁ : ℝ}
    (hnot : ¬ (bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁)).PosSemidef) :
    approxPsdTridiag n σ₁ δ τ₁ =
      tridiagToeplitz n ((σ₁ + τ₁) / 2)
        (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1))) ((σ₁ + τ₁) / 2) := by
  have hlt : δ < |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) := by
    rw [tridiag_symPart_posSemidef_iff hn] at hnot
    exact lt_of_not_ge hnot
  rw [approxPsdTridiag_eq_tridiagToeplitz, tridiagShift_def,
    max_eq_right (sub_nonneg.mpr hlt.le)]
  congr 1
  ring

/-- For `1 ≤ n` and `σ₁, δ, τ₁ : ℝ`,
`approxPsdTridiag n σ₁ δ τ₁ ∈ bandedToeplitzPsdSet n 1`. -/
theorem approxPsdTridiag_mem_psdSet {n : ℕ} (hn : 1 ≤ n) (σ₁ δ τ₁ : ℝ) :
    approxPsdTridiag n σ₁ δ τ₁ ∈ bandedToeplitzPsdSet n 1 := by
  rw [mem_bandedToeplitzPsdSet_iff, approxPsdTridiag_eq_tridiagToeplitz]
  refine ⟨?_, ?_, ?_⟩
  · rw [tridiagToeplitz_def]; exact isToeplitz_bandedToeplitz _ _ _
  · rw [tridiagToeplitz_def]; exact isBanded_bandedToeplitz _ _ _
  · rw [posSemidef_tridiagToeplitz_iff hn]
    have h2 : 2 * |(σ₁ + τ₁) / 2| = |σ₁ + τ₁| := by
      rw [abs_div, abs_two]; ring
    rw [h2, tridiagShift_def]
    linarith [le_max_right (0 : ℝ) (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ)]

/-- Upper bound for the squared `3`-banded Toeplitz PSD distance when `1 ≤ n` and `0 < δ`:
`Δ_F^+(T_{(1)})² ≤ min ((n - 1)(σ₁² + τ₁²))`
`(n max(0, |σ₁ + τ₁| cos(π / (n + 1)) - δ)² + ((n - 1) / 2)(σ₁ - τ₁)²)`. -/
theorem tridiag_psdDist_sq_upper_of_pos {n : ℕ} (hn : 1 ≤ n) (σ₁ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (τ₁ : ℝ) :
    bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤
      min (((n - 1 : ℕ) : ℝ) * (σ₁ ^ 2 + τ₁ ^ 2))
        ((n : ℝ) * max 0 (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ) ^ 2 +
          ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ - τ₁) ^ 2) := by
  have hskew_sq :
      ‖bandedToeplitzSkewPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
          δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ - τ₁) ^ 2 := by
    rw [bandedToeplitzSkewPart_def, bandedToeplitz_sub_smul_one, sub_self,
      frobenius_norm_sq_bandedToeplitz hn, zero_pow two_ne_zero, mul_zero, zero_add]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring
  have h1 :
      bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤
        ((n - 1 : ℕ) : ℝ) * (σ₁ ^ 2 + τ₁ ^ 2) := by
    have hbd := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart (n := n) (k := 1)
      (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) (X := max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ))
      ⟨isToeplitz_smul_one _, isBanded_smul_one 1 _, PosSemidef.one.smul (le_max_left 0 δ)⟩
    have hsym_sq :
        ‖bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
            max 0 δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
          ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ + τ₁) ^ 2 := by
      rw [max_eq_right hδ.le, bandedToeplitzSymPart_def, bandedToeplitz_sub_smul_one, sub_self,
        frobenius_norm_sq_bandedToeplitz hn, zero_pow two_ne_zero, mul_zero, zero_add]
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
      ring
    rw [hsym_sq, hskew_sq] at hbd
    change bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤ _ at hbd
    linarith
  have h2 :
      bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤
        (n : ℝ) * max 0 (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ) ^ 2 +
          ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ - τ₁) ^ 2 := by
    have hbd := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart (n := n) (k := 1)
      (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) (approxPsdTridiag_mem_psdSet hn σ₁ δ τ₁)
    have hdiff : bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
          approxPsdTridiag n σ₁ δ τ₁ =
        -(tridiagShift n σ₁ δ τ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [approxPsdTridiag_def]
      abel
    have hsym_sq :
        ‖bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
            approxPsdTridiag n σ₁ δ τ₁‖ ^ 2 =
          (n : ℝ) * tridiagShift n σ₁ δ τ₁ ^ 2 := by
      rw [hdiff, norm_neg, ← bandedToeplitz_zero_k n (0 : Fin 0 → ℝ) (tridiagShift n σ₁ δ τ₁) 0,
        frobenius_norm_sq_bandedToeplitz (Nat.zero_le n)]
      simp
    rw [hsym_sq, hskew_sq, tridiagShift_def] at hbd
    exact hbd
  exact le_min h1 h2

/-- Upper bound for the squared `3`-banded Toeplitz PSD distance when `1 ≤ n` and `δ ≤ 0`:
`Δ_F^+(T_{(1)})² ≤ min ((n - 1)(σ₁² + τ₁²) + n δ²)`
`(n (|σ₁ + τ₁| cos(π / (n + 1)) - δ)² + ((n - 1) / 2)(σ₁ - τ₁)²)`. -/
theorem tridiag_psdDist_sq_upper_of_nonpos {n : ℕ} (hn : 1 ≤ n) (σ₁ : ℝ) {δ : ℝ} (hδ : δ ≤ 0)
    (τ₁ : ℝ) :
    bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤
      min (((n - 1 : ℕ) : ℝ) * (σ₁ ^ 2 + τ₁ ^ 2) + (n : ℝ) * δ ^ 2)
        ((n : ℝ) * (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ) ^ 2 +
          ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ - τ₁) ^ 2) := by
  have hskew_sq :
      ‖bandedToeplitzSkewPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
          δ • (1 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ - τ₁) ^ 2 := by
    rw [bandedToeplitzSkewPart_def, bandedToeplitz_sub_smul_one, sub_self,
      frobenius_norm_sq_bandedToeplitz hn, zero_pow two_ne_zero, mul_zero, zero_add]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    ring
  have h1 :
      bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤
        ((n - 1 : ℕ) : ℝ) * (σ₁ ^ 2 + τ₁ ^ 2) + (n : ℝ) * δ ^ 2 := by
    have hbd := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart (n := n) (k := 1)
      (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) (X := (0 : Matrix (Fin n) (Fin n) ℝ))
      (zero_mem_bandedToeplitzPsdSet n 1)
    have hsym_sq :
        ‖bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
            (0 : Matrix (Fin n) (Fin n) ℝ)‖ ^ 2 =
          (n : ℝ) * δ ^ 2 + ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ + τ₁) ^ 2 := by
      rw [sub_zero, bandedToeplitzSymPart_def, frobenius_norm_sq_bandedToeplitz hn]
      simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
      ring
    rw [hsym_sq, hskew_sq] at hbd
    change bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤ _ at hbd
    linarith
  have h2 :
      bandedToeplitzPsdDist n 1 (tridiagToeplitz n σ₁ δ τ₁) ^ 2 ≤
        (n : ℝ) * (|σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ) ^ 2 +
          ((n - 1 : ℕ) : ℝ) / 2 * (σ₁ - τ₁) ^ 2 := by
    have hbd := bandedToeplitzPsdDist_sq_le_symPart_add_skewPart (n := n) (k := 1)
      (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) (approxPsdTridiag_mem_psdSet hn σ₁ δ τ₁)
    have hdiff : bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
          approxPsdTridiag n σ₁ δ τ₁ =
        -(tridiagShift n σ₁ δ τ₁ • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      rw [approxPsdTridiag_def]
      abel
    have hsym_sq :
        ‖bandedToeplitzSymPart n 1 (fun _ ↦ σ₁) δ (fun _ ↦ τ₁) -
            approxPsdTridiag n σ₁ δ τ₁‖ ^ 2 =
          (n : ℝ) * tridiagShift n σ₁ δ τ₁ ^ 2 := by
      rw [hdiff, norm_neg, ← bandedToeplitz_zero_k n (0 : Fin 0 → ℝ) (tridiagShift n σ₁ δ τ₁) 0,
        frobenius_norm_sq_bandedToeplitz (Nat.zero_le n)]
      simp
    have hcos_nn : 0 ≤ Real.cos (Real.pi / ((n : ℝ) + 1)) := cos_pi_div_add_one_nonneg hn
    have harg_nn : 0 ≤ |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) - δ := by
      have hmul_nn : 0 ≤ |σ₁ + τ₁| * Real.cos (Real.pi / ((n : ℝ) + 1)) :=
        mul_nonneg (abs_nonneg _) hcos_nn
      linarith
    rw [hsym_sq, hskew_sq, tridiagShift_def, max_eq_right harg_nn] at hbd
    exact hbd
  exact le_min h1 h2

end NonzeroDiag

end Papers.arxiv_2204_05812
