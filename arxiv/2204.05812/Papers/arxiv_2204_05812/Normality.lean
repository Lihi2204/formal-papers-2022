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
public import PaperLib.Analysis.Toeplitz.Normal
public import PaperLib.Analysis.Toeplitz.PosSemidef
public import PaperLib.Analysis.Toeplitz.Symbol
public import PaperLib.Analysis.Toeplitz.Tridiagonal

import Mathlib.Tactic.NormNum

/-!
# Unstructured PSD Distance, Example 1, and Banded Toeplitz Distance to Normality

This module formalizes Sections 1 and 2 of Silvia Noschese and Lothar Reichel,
*On the banded Toeplitz structured distance to symmetric positive semidefiniteness*
(`arXiv:2204.05812v1`, *Electron. J. Linear Algebra* 38 (2022), pp. 260–273):

- **Banded Toeplitz matrices and unstructured PSD distance**: equivalence between
  `Matrix.psdDist A` and the infimum of `‖E‖_F` over
  positive semidefinite perturbations `A + E`, Higham's polar-factor representation
  `A_+ = (1 / 2) • (B + H)` with symmetric polar factor `H = Z * diagonal (|λ_i(B)|) * Zᵀ`,
  and the exact Frobenius norm formula
  `δ_F^+(A) = √(∑_{λ_i(B) < 0} λ_i(B)² + ‖C‖_F²)`.
- **Positive definite matrix with indefinite Toeplitz projection**: explicit
  `3 × 3` symmetric positive definite matrix `ex00Matrix` whose Frobenius-nearest Toeplitz
  (and tridiagonal Toeplitz) matrix `tridiagToeplitz 3 (199 / 4) 67 (199 / 4)` is symmetric
  indefinite.
- **Structured distance to normality (Theorem 2.1, Eq. (4), shift remark, Corollary 2.2)**:
  classification of normal `(2k + 1)`-banded Toeplitz matrices for `k ≤ ⌊n / 2⌋`, distance and
  projection formulas governed by `∑_{h=1}^k (n - h) σ_h τ_h`, diagonal-shift invariance of
  the structured normality distance, and tridiagonal specialization `k = 1`.

## Main declarations

- `Papers.arxiv_2204_05812.symPolarFactor`,
  `Papers.arxiv_2204_05812.symPolarFactor_eq_spectral`,
  `Papers.arxiv_2204_05812.unstructuredPsdDist_eq_inf_pert`,
  `Papers.arxiv_2204_05812.unstructuredPsdDist_eq_sqrt`,
  `Papers.arxiv_2204_05812.highamNearestPsd_eq_half_add_polar`,
  `Papers.arxiv_2204_05812.highamNearestPsd_optimality_unique`,
  `Papers.arxiv_2204_05812.unstructuredPsdDist_attained`,
  `Papers.arxiv_2204_05812.polarFactor_and_highamNearestPsd_not_toeplitz_not_banded`.
- `Papers.arxiv_2204_05812.ex00Matrix`, `Papers.arxiv_2204_05812.isSymm_ex00Matrix`,
  `Papers.arxiv_2204_05812.posDef_ex00Matrix`,
  `Papers.arxiv_2204_05812.toeplitzProj_ex00Matrix`,
  `Papers.arxiv_2204_05812.bandedToeplitzProj_ex00Matrix`,
  `Papers.arxiv_2204_05812.indefinite_toeplitzProj_ex00Matrix`.
- `Papers.arxiv_2204_05812.bandedToeplitz_normal_iff`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_iff_isSymm_or_isShiftedSkewSymm`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normalDist_sq`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_proj_of_corr_pos`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_proj_of_corr_neg`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_proj_of_corr_zero`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normalDist_sub_diag`,
  `Papers.arxiv_2204_05812.tridiag_normalDist_sq`,
  `Papers.arxiv_2204_05812.tridiag_normalDist_sq_eq_min`,
  `Papers.arxiv_2204_05812.tridiag_closest_normal_symm_of_mul_nonneg`,
  `Papers.arxiv_2204_05812.tridiag_closest_normal_skew_of_mul_nonpos`.

## Source correspondence

Corresponds to `paperfinal.tex`, Sections 1 and 2:
- Section 1 (Eq. (1)): `Matrix.bandedToeplitz`.
- Section 1 (Eq. (2)): `Papers.arxiv_2204_05812.unstructuredPsdDist_eq_inf_pert`,
  `Papers.arxiv_2204_05812.unstructuredPsdDist_attained`.
- Section 1 (Eq. (3)) and polar-factor formula (lines 160–167):
  `Papers.arxiv_2204_05812.symPolarFactor`,
  `Papers.arxiv_2204_05812.symPolarFactor_eq_spectral`,
  `Papers.arxiv_2204_05812.unstructuredPsdDist_eq_sqrt`,
  `Papers.arxiv_2204_05812.highamNearestPsd_eq_half_add_polar`,
  `Papers.arxiv_2204_05812.highamNearestPsd_optimality_unique`,
  `Papers.arxiv_2204_05812.polarFactor_and_highamNearestPsd_not_toeplitz_not_banded`.
- Section 1 (Example 1): `Papers.arxiv_2204_05812.ex00Matrix`,
  `Papers.arxiv_2204_05812.isSymm_ex00Matrix`, `Papers.arxiv_2204_05812.posDef_ex00Matrix`,
  `Papers.arxiv_2204_05812.toeplitzProj_ex00Matrix`,
  `Papers.arxiv_2204_05812.bandedToeplitzProj_ex00Matrix`,
  `Papers.arxiv_2204_05812.indefinite_toeplitzProj_ex00Matrix`.
- Section 2 (Theorem 2.1 and Eq. (4)):
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_iff`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_iff_isSymm_or_isShiftedSkewSymm`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normalDist_sq`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_proj_of_corr_pos`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_proj_of_corr_neg`,
  `Papers.arxiv_2204_05812.bandedToeplitz_normal_proj_of_corr_zero`.
- Section 2 diagonal-shift remark (lines 240–244):
  `Papers.arxiv_2204_05812.bandedToeplitz_normalDist_sub_diag`.
- Section 2 (Corollary 2.2): `Papers.arxiv_2204_05812.tridiag_normalDist_sq`,
  `Papers.arxiv_2204_05812.tridiag_normalDist_sq_eq_min`,
  `Papers.arxiv_2204_05812.tridiag_closest_normal_symm_of_mul_nonneg`,
  `Papers.arxiv_2204_05812.tridiag_closest_normal_skew_of_mul_nonpos`.

## Formalization Notes

Corollary 2.2 (`tridiag_normalDist_sq`, `tridiag_normalDist_sq_eq_min`,
`tridiag_closest_normal_symm_of_mul_nonneg`, `tridiag_closest_normal_skew_of_mul_nonpos`)
explicitly records `2 ≤ n`, matching `k = 1 ≤ ⌊n / 2⌋` from Theorem 2.1
(`paperfinal.tex:212`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_05812

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Unstructured PSD Distance and Higham's Polar-Factor Formula -/

section UnstructuredPSD

/-- The symmetric polar factor `H = Z * diagonal (|λ_i(B)|) * Zᵀ` of the symmetric part
`B = Matrix.symPart A` of a real square matrix `A`. -/
@[expose] def symPolarFactor {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    Matrix n n ℝ :=
  (isHermitian_symPart A).cfc abs

theorem symPolarFactor_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    symPolarFactor A = (isHermitian_symPart A).cfc abs := rfl

/-- Spectral factorization `H = Z * diagonal (|λ_i(B)|) * Zᵀ` of the symmetric polar factor,
where `Z = (isHermitian_symPart A).eigenvectorUnitary` is orthogonal. -/
theorem symPolarFactor_eq_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    symPolarFactor A =
      (isHermitian_symPart A).eigenvectorUnitary *
        diagonal (fun i : n ↦ |(isHermitian_symPart A).eigenvalues i|) *
        ((isHermitian_symPart A).eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
  rw [symPolarFactor_def, IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  simp only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id,
    Function.comp_def, id_eq]

/-- Perturbation formulation of the unstructured Frobenius PSD distance:
`δ_F^+(A) = inf { ‖E‖_F : (A + E).PosSemidef }`. -/
theorem unstructuredPsdDist_eq_inf_pert {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    psdDist A =
      sInf ((fun E ↦ ‖E‖) '' {E : Matrix n n ℝ | (A + E).PosSemidef}) := by
  rw [psdDist_def]
  have himg :
      ((fun X ↦ ‖A - X‖) '' {X : Matrix n n ℝ | X.PosSemidef}) =
        ((fun E ↦ ‖E‖) '' {E : Matrix n n ℝ | (A + E).PosSemidef}) := by
    ext r
    constructor
    · rintro ⟨X, hX, rfl⟩
      refine ⟨X - A, ?_, ?_⟩
      · simpa only [Set.mem_ofPred_eq, add_sub_cancel] using hX
      · exact norm_sub_rev X A
    · rintro ⟨E, hE, rfl⟩
      refine ⟨A + E, hE, ?_⟩
      simpa only [sub_add_cancel_left] using norm_neg E
  rw [himg]

/-- Exact Frobenius-norm formula for the unstructured PSD distance:
`δ_F^+(A) = √(∑_{λ_i(B) < 0} λ_i(B)² + ‖C‖_F²)`. -/
theorem unstructuredPsdDist_eq_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    psdDist A =
      √((∑ i ∈ Finset.univ.filter (fun i : n ↦ (isHermitian_symPart A).eigenvalues i < 0),
          (isHermitian_symPart A).eigenvalues i ^ 2) + ‖skewPart A‖ ^ 2) := by
  rw [← psdDist_sq_eq A, Real.sqrt_sq (psdDist_nonneg A)]

/-- Polar-factor realization of Higham's nearest PSD matrix:
`A_+ = (1 / 2) • (symPart A + symPolarFactor A) = (isHermitian_symPart A).posSemidefPart`. -/
theorem highamNearestPsd_eq_half_add_polar {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    (1 / 2 : ℝ) • (symPart A + symPolarFactor A) =
      (isHermitian_symPart A).posSemidefPart := by
  set hB := isHermitian_symPart A
  rw [symPolarFactor_eq_spectral, hB.posSemidefPart_eq_conjStarAlgAut,
    Unitary.conjStarAlgAut_apply]
  have hspec : symPart A =
      (hB.eigenvectorUnitary : Matrix n n ℝ) * diagonal hB.eigenvalues *
        (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ := by
    simpa only [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.comp_def,
      id_eq] using hB.spectral_theorem
  conv_lhs =>
    arg 2
    arg 1
    rw [hspec]
  have hconj_id : (hB.eigenvectorUnitary : Matrix n n ℝ)ᵀ =
      star (hB.eigenvectorUnitary : Matrix n n ℝ) := by
    rw [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  rw [hconj_id, ← Matrix.add_mul, ← Matrix.mul_add]
  have hsmul : (1 / 2 : ℝ) •
      ((hB.eigenvectorUnitary : Matrix n n ℝ) *
        (diagonal hB.eigenvalues + diagonal fun i ↦ |hB.eigenvalues i|) *
        star (hB.eigenvectorUnitary : Matrix n n ℝ)) =
      (hB.eigenvectorUnitary : Matrix n n ℝ) *
        ((1 / 2 : ℝ) • (diagonal hB.eigenvalues + diagonal fun i ↦ |hB.eigenvalues i|)) *
        star (hB.eigenvectorUnitary : Matrix n n ℝ) := by
    rw [← smul_mul_assoc, ← mul_smul_comm]
  rw [hsmul]
  congr 2
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.add_apply, diagonal_apply_eq, smul_eq_mul,
      Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq]
    rcases le_total (hB.eigenvalues i) 0 with hle | hge
    · rw [abs_of_nonpos hle, max_eq_right hle]; ring
    · rw [abs_of_nonneg hge, max_eq_left hge]; ring
  · simp [hij]

/-- Optimality and uniqueness of Higham's nearest PSD matrix `(1 / 2) • (B + H)`:
it is positive semidefinite and uniquely minimizes `‖A - X‖_F` over all `X.PosSemidef`. -/
theorem highamNearestPsd_optimality_unique {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) :
    let Aplus := (1 / 2 : ℝ) • (symPart A + symPolarFactor A)
    Aplus.PosSemidef ∧
      ∀ X : Matrix n n ℝ, X.PosSemidef →
        ‖A - Aplus‖ ≤ ‖A - X‖ ∧ (‖A - X‖ = ‖A - Aplus‖ ↔ X = Aplus) := by
  intro Aplus
  have hEq : Aplus = (isHermitian_symPart A).posSemidefPart :=
    highamNearestPsd_eq_half_add_polar A
  rw [hEq]
  refine ⟨(isHermitian_symPart A).posSemidef_posSemidefPart, fun X hX ↦ ?_⟩
  exact ⟨frobenius_norm_sub_posSemidefPart_symPart_le A hX,
    frobenius_norm_sub_posSemidefPart_symPart_eq_iff A hX⟩

/-- Attainment of the unstructured Frobenius PSD distance minimum: `E = A_+ - A` satisfies
`(A + E).PosSemidef`, `‖E‖_F = δ_F^+(A)`, and `‖E‖_F ≤ ‖F‖_F` for every `F` with
`(A + F).PosSemidef`. -/
theorem unstructuredPsdDist_attained {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    let E := (1 / 2 : ℝ) • (symPart A + symPolarFactor A) - A;
    (A + E).PosSemidef ∧ ‖E‖ = psdDist A ∧ ∀ F : Matrix n n ℝ, (A + F).PosSemidef → ‖E‖ ≤ ‖F‖ := by
  intro E
  obtain ⟨hAplus_psd, hopt⟩ := highamNearestPsd_optimality_unique A
  set Aplus := (1 / 2 : ℝ) • (symPart A + symPolarFactor A)
  have hAE : A + E = Aplus := add_sub_cancel A Aplus
  have hnormE : ‖E‖ = ‖A - Aplus‖ := norm_sub_rev Aplus A
  have hmin : ∀ F : Matrix n n ℝ, (A + F).PosSemidef → ‖E‖ ≤ ‖F‖ := by
    intro F hF
    rw [hnormE]
    have hle := (hopt (A + F) hF).1
    simpa only [sub_add_cancel_left, norm_neg] using hle
  have hdist : ‖E‖ = psdDist A := by
    rw [psdDist_def, hnormE]
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨‖A - Aplus‖, Aplus, hAplus_psd, rfl⟩ ?_
      rintro _ ⟨X, hX, rfl⟩
      exact (hopt X hX).1
    · refine csInf_le ⟨0, ?_⟩ ⟨Aplus, hAplus_psd, rfl⟩
      rintro _ ⟨X, _, rfl⟩
      exact norm_nonneg _
  exact ⟨hAE ▸ hAplus_psd, hdist, hmin⟩

/-- Explicit `3 × 3` symmetric tridiagonal Toeplitz witness `T = (3; 1; 1, 0, 1)` for which
neither its symmetric polar factor `H = (1 / √2) • T²` nor Higham's nearest PSD matrix
`T_+ = (1 / 2) • (T + H)` is Toeplitz or `3`-banded. -/
theorem polarFactor_and_highamNearestPsd_not_toeplitz_not_banded :
    let T : Matrix (Fin 3) (Fin 3) ℝ := tridiagToeplitz 3 1 0 1
    let H := symPolarFactor T
    let Tplus := (isHermitian_symPart T).posSemidefPart
    ¬ H.IsToeplitz ∧ ¬ H.IsBanded 1 ∧ ¬ Tplus.IsToeplitz ∧ ¬ Tplus.IsBanded 1 := by
  intro T H Tplus
  let X : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (T + (1 / √2 : ℝ) • (T * T))
  have hT_sym : symPart T = T := by
    have h1 : T = bandedToeplitz 3 1 (fun _ ↦ (1 : ℝ)) 0 (fun _ ↦ 1) := rfl
    rw [h1, symPart_bandedToeplitz, bandedToeplitzSymPart_def]
    congr 1 <;> ext _ <;> ring
  have hT_herm : (symPart T).IsHermitian := isHermitian_symPart T
  have hX_sym : X.IsSymm := by
    refine IsSymm.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [X, T, Matrix.mul_apply, Fin.sum_univ_three, tridiagToeplitz_def,
        bandedToeplitz_def]
  have hX_psd : X.PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, hX_sym.eq]
    · simp only [star_trivial]
      have hquad : dotProduct x (X *ᵥ x) =
          (1 / (2 * √2)) * (x 0 + √2 * x 1 + x 2) ^ 2 := by
        have hsqrt : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
        simp only [dotProduct, mulVec, Fin.sum_univ_three, X, T, Matrix.smul_apply,
          Matrix.add_apply, Matrix.mul_apply, smul_eq_mul, tridiagToeplitz_def, bandedToeplitz_def,
          of_apply]
        norm_num
        field_simp
        ring_nf
        rw [hsqrt]
        ring
      rw [hquad]
      positivity
  have hTX_sq : ‖T - X‖ ^ 2 = 2 := by
    have hfro : ‖T - X‖ ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (T i j - X i j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.sub_apply, sq]
    rw [hfro, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, X, T, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply,
      smul_eq_mul, tridiagToeplitz_def, bandedToeplitz_def, of_apply]
    norm_num
    have hsqrt : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
    field_simp
    ring_nf
    rw [hsqrt]
    norm_num
  have hTplus_sq : ‖T - Tplus‖ ^ 2 = 2 := by
    have h1 : T = tridiagToeplitz 3 1 0 1 := rfl
    have heig : (isHermitian_symPart T).eigenvalues =
        (isHermitian_tridiagToeplitz_symm 3 1 0).eigenvalues := by
      congr 1
    calc ‖T - Tplus‖ ^ 2
        = ‖symPart T - Tplus‖ ^ 2 := by rw [hT_sym]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ hT_herm.eigenvalues i < 0),
            hT_herm.eigenvalues i ^ 2 := frobenius_norm_sq_sub_posSemidefPart hT_herm
      _ = ∑ i ∈ Finset.univ.filter
            (fun i : Fin 3 ↦ (isHermitian_tridiagToeplitz_symm 3 1 0).eigenvalues i < 0),
            (isHermitian_tridiagToeplitz_symm 3 1 0).eigenvalues i ^ 2 := by
          simp only [heig]
      _ = 2 := by
          rw [sum_neg_sq_eigenvalues_tridiagToeplitz_zero_diag]
          norm_num
  have hnorm_eq : ‖T - X‖ = ‖T - Tplus‖ := by
    refine le_antisymm
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
      (le_of_sq_le_sq (by linarith) (norm_nonneg _))
  have hXTplus : X = Tplus := by
    have h' : ‖symPart T - X‖ = ‖symPart T - Tplus‖ := by simpa only [hT_sym] using hnorm_eq
    exact (hT_herm.frobenius_norm_sub_posSemidefPart_eq_iff hX_psd).mp h'
  have hH_eq : H = (1 / √2 : ℝ) • (T * T) := by
    have hhalf := highamNearestPsd_eq_half_add_polar T
    change (1 / 2 : ℝ) • (symPart T + H) = Tplus at hhalf
    rw [hT_sym, ← hXTplus] at hhalf
    have h2 : T + H = T + (1 / √2 : ℝ) • (T * T) := by
      have h := congrArg ((2 : ℝ) • ·) hhalf
      simpa [X, smul_smul] using h
    exact add_left_cancel h2
  have hH_not_toep : ¬ H.IsToeplitz := by
    intro htoep
    have heq := htoep 0 0 1 1 rfl
    rw [hH_eq] at heq
    simp only [T, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three,
      tridiagToeplitz_def, bandedToeplitz_def, of_apply] at heq
    norm_num at heq
  have hH_not_band : ¬ H.IsBanded 1 := by
    intro hband
    have h0 := hband 0 2 (Or.inl (by decide))
    rw [hH_eq] at h0
    simp only [T, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_three,
      tridiagToeplitz_def, bandedToeplitz_def, of_apply] at h0
    norm_num at h0
  have hTplus_not_toep : ¬ Tplus.IsToeplitz := by
    intro htoep
    have heq := htoep 0 0 1 1 rfl
    rw [← hXTplus] at heq
    simp only [X, T, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul,
      Fin.sum_univ_three, tridiagToeplitz_def, bandedToeplitz_def, of_apply] at heq
    norm_num at heq
  have hTplus_not_band : ¬ Tplus.IsBanded 1 := by
    intro hband
    have h0 := hband 0 2 (Or.inl (by decide))
    rw [← hXTplus] at h0
    simp only [X, T, Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul,
      Fin.sum_univ_three, tridiagToeplitz_def, bandedToeplitz_def, of_apply] at h0
    norm_num at h0
  exact ⟨hH_not_toep, hH_not_band, hTplus_not_toep, hTplus_not_band⟩

end UnstructuredPSD

/-! ### 2. SPD Matrix with Indefinite Toeplitz Projection -/

section Example1

/-- Concrete `3 × 3` symmetric positive definite matrix with entries `100, 99, 1/2, 1` whose
nearest Toeplitz projection is indefinite. -/
@[expose] def ex00Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 100
    | 0, 1 => 99
    | 1, 0 => 99
    | 1, 1 => 100
    | 1, 2 => 1 / 2
    | 2, 1 => 1 / 2
    | 2, 2 => 1
    | _, _ => 0

theorem ex00Matrix_def :
    ex00Matrix = Matrix.of fun i j : Fin 3 ↦
      match i.1, j.1 with
      | 0, 0 => 100
      | 0, 1 => 99
      | 1, 0 => 99
      | 1, 1 => 100
      | 1, 2 => 1 / 2
      | 2, 1 => 1 / 2
      | 2, 2 => 1
      | _, _ => 0 := rfl

/-- Symmetry of `ex00Matrix`. -/
@[simp] theorem isSymm_ex00Matrix : ex00Matrix.IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> rfl

/-- `ex00Matrix` is symmetric positive definite. -/
theorem posDef_ex00Matrix : ex00Matrix.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, isSymm_ex00Matrix.eq]
  · simp only [star_trivial]
    have hquad : dotProduct x (ex00Matrix *ᵥ x) =
        100 * (x 0 + (99 / 100 : ℝ) * x 1) ^ 2 + (87 / 50 : ℝ) * x 1 ^ 2 +
          ((1 / 2 : ℝ) * x 1 + x 2) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_three, ex00Matrix_def, of_apply]
      norm_num
      ring
    rw [hquad]
    by_contra hle
    push Not at hle
    have hx1 : x 1 = 0 := by
      have hsq1 : (87 / 50 : ℝ) * x 1 ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x 0 + (99 / 100 : ℝ) * x 1), sq_nonneg ((1 / 2 : ℝ) * x 1 + x 2)]
      nlinarith
    have hx0 : x 0 = 0 := by
      have hsq0 : 100 * (x 0 + (99 / 100 : ℝ) * x 1) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x 1), sq_nonneg ((1 / 2 : ℝ) * x 1 + x 2)]
      rw [hx1, mul_zero, add_zero] at hsq0
      nlinarith
    have hx2 : x 2 = 0 := by
      have hsq2 : ((1 / 2 : ℝ) * x 1 + x 2) ^ 2 ≤ 0 := by
        nlinarith [sq_nonneg (x 0 + (99 / 100 : ℝ) * x 1), sq_nonneg (x 1)]
      rw [hx1, mul_zero, zero_add] at hsq2
      nlinarith
    apply hx
    ext i
    fin_cases i <;> assumption

/-- The Frobenius-nearest Toeplitz matrix to `ex00Matrix` is `(3; 1; 49.75, 67, 49.75)`. -/
theorem toeplitzProj_ex00Matrix :
    toeplitzProj ex00Matrix = tridiagToeplitz 3 (199 / 4) 67 (199 / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toeplitzProj_apply, toeplitzDiagAvg_def, ex00Matrix_def, tridiagToeplitz_def,
      bandedToeplitz_def, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three] <;>
    norm_num

/-- The Frobenius-nearest tridiagonal Toeplitz matrix to `ex00Matrix` coincides with
`toeplitzProj ex00Matrix`. -/
theorem bandedToeplitzProj_ex00Matrix :
    bandedToeplitzProj 1 ex00Matrix = tridiagToeplitz 3 (199 / 4) 67 (199 / 4) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bandedToeplitzProj_apply, toeplitzDiagAvg_def, ex00Matrix_def, tridiagToeplitz_def,
      bandedToeplitz_def, Finset.sum_filter, Fintype.sum_prod_type, Fin.sum_univ_three] <;>
    norm_num

/-- The nearest Toeplitz matrix `T = toeplitzProj ex00Matrix` to the SPD matrix `ex00Matrix` is
symmetric indefinite (taking negative quadratic value `-332 / 25` at `(1, -7 / 5, 1)` and positive
value `400` at `(1, 1, 1)`). -/
theorem indefinite_toeplitzProj_ex00Matrix :
    let T := toeplitzProj ex00Matrix
    T.IsSymm ∧
      dotProduct (![1, -7 / 5, 1] : Fin 3 → ℝ) (T *ᵥ ![1, -7 / 5, 1]) < 0 ∧
      0 < dotProduct (![1, 1, 1] : Fin 3 → ℝ) (T *ᵥ ![1, 1, 1]) ∧
      ¬ T.PosSemidef := by
  intro T
  have hT : T = tridiagToeplitz 3 (199 / 4) 67 (199 / 4) := toeplitzProj_ex00Matrix
  have hneg : dotProduct (![1, -7 / 5, 1] : Fin 3 → ℝ) (T *ᵥ ![1, -7 / 5, 1]) < 0 := by
    rw [hT]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, tridiagToeplitz_def, bandedToeplitz_def,
      of_apply]
    norm_num
  have hpos : 0 < dotProduct (![1, 1, 1] : Fin 3 → ℝ) (T *ᵥ ![1, 1, 1]) := by
    rw [hT]
    simp only [dotProduct, mulVec, Fin.sum_univ_three, tridiagToeplitz_def, bandedToeplitz_def,
      of_apply]
    norm_num
  refine ⟨?_, hneg, hpos, fun hpsd ↦ ?_⟩
  · rw [hT]; exact isSymm_tridiagToeplitz_symm 3 (199 / 4) 67
  · have hnn := hpsd.dotProduct_mulVec_nonneg (![1, -7 / 5, 1] : Fin 3 → ℝ)
    simp only [star_trivial] at hnn
    linarith

end Example1

/-! ### 3. Banded Toeplitz Distance to Normality -/

section Section2

/-- Characterization of normality: for `k ≤ ⌊n / 2⌋`, `(n; k; σ, δ, τ)` is normal
(`Tᵀ * T = T * Tᵀ`) iff `σ = τ` or `σ = -τ`. -/
theorem bandedToeplitz_normal_iff {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    (bandedToeplitz n k σ δ τ)ᵀ * bandedToeplitz n k σ δ τ =
        bandedToeplitz n k σ δ τ * (bandedToeplitz n k σ δ τ)ᵀ ↔
      σ = τ ∨ σ = -τ :=
  isNormal_bandedToeplitz_iff hk σ δ τ

/-- Structural characterization of normality: for `k ≤ ⌊n / 2⌋`,
`T_{(k)} = (n; k; σ, δ, τ)` is normal (`Tᵀ * T = T * Tᵀ`) iff it is symmetric or shifted
skew-symmetric. -/
theorem bandedToeplitz_normal_iff_isSymm_or_isShiftedSkewSymm {n k : ℕ} (hk : k ≤ n / 2)
    (σ : Fin k → ℝ) (δ : ℝ) (τ : Fin k → ℝ) :
    (bandedToeplitz n k σ δ τ)ᵀ * bandedToeplitz n k σ δ τ =
        bandedToeplitz n k σ δ τ * (bandedToeplitz n k σ δ τ)ᵀ ↔
      (bandedToeplitz n k σ δ τ).IsSymm ∨
        IsShiftedSkewSymm (bandedToeplitz n k σ δ τ) := by
  rw [isNormal_bandedToeplitz_iff hk, isSymm_bandedToeplitz_iff hk,
    isShiftedSkewSymm_bandedToeplitz_iff hk]

/-- Squared `(2k + 1)`-banded Toeplitz structured distance to normality for `k ≤ ⌊n / 2⌋`:
`Δ_F(T_{(k)})² = (1 / 2) min { ∑ (n - j - 1)(σ_j - τ_j)², ∑ (n - j - 1)(σ_j + τ_j)² }`. -/
theorem bandedToeplitz_normalDist_sq {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) ^ 2 =
      (1 / 2 : ℝ) * min (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j - τ j) ^ 2)
        (∑ j : Fin k, ((n - (j.1 + 1) : ℕ) : ℝ) * (σ j + τ j) ^ 2) :=
  bandedToeplitzNormalDist_sq_eq hk σ δ τ

/-- Positive-correlation branch for `k ≤ ⌊n / 2⌋`: when `0 < bandedToeplitzNormPairCorr n k σ τ`,
`T_{1,(k)}^*` is the unique closest normal `(2k + 1)`-banded Toeplitz matrix. -/
theorem bandedToeplitz_normal_proj_of_corr_pos {n k : ℕ} (hk : k ≤ n / 2) {σ : Fin k → ℝ}
    (δ : ℝ) {τ : Fin k → ℝ} (hcorr : 0 < bandedToeplitzNormPairCorr n k σ τ) :
    bandedToeplitzSymPart n k σ δ τ ∈ bandedToeplitzNormalSet n k ∧
      ∀ N ∈ bandedToeplitzNormalSet n k,
        ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ≤
          ‖bandedToeplitz n k σ δ τ - N‖ ∧
        (‖bandedToeplitz n k σ δ τ - N‖ =
            ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ ↔
          N = bandedToeplitzSymPart n k σ δ τ) :=
  ⟨bandedToeplitzSymPart_mem_bandedToeplitzNormalSet n k σ δ τ, fun _N hN ↦
    ⟨frobenius_norm_sub_bandedToeplitzSymPart_le_of_isNormal hk δ hcorr.le hN,
      frobenius_norm_sub_bandedToeplitzSymPart_eq_iff_of_pos hk δ hcorr hN⟩⟩

/-- Negative-correlation branch for `k ≤ ⌊n / 2⌋`: when `bandedToeplitzNormPairCorr n k σ τ < 0`,
`T_{2,(k)}^*` is the unique closest normal `(2k + 1)`-banded Toeplitz matrix. -/
theorem bandedToeplitz_normal_proj_of_corr_neg {n k : ℕ} (hk : k ≤ n / 2) {σ : Fin k → ℝ}
    (δ : ℝ) {τ : Fin k → ℝ} (hcorr : bandedToeplitzNormPairCorr n k σ τ < 0) :
    bandedToeplitzSkewPart n k σ δ τ ∈ bandedToeplitzNormalSet n k ∧
      ∀ N ∈ bandedToeplitzNormalSet n k,
        ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ≤
          ‖bandedToeplitz n k σ δ τ - N‖ ∧
        (‖bandedToeplitz n k σ δ τ - N‖ =
            ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ ↔
          N = bandedToeplitzSkewPart n k σ δ τ) :=
  ⟨bandedToeplitzSkewPart_mem_bandedToeplitzNormalSet n k σ δ τ, fun _N hN ↦
    ⟨frobenius_norm_sub_bandedToeplitzSkewPart_le_of_isNormal hk δ hcorr.le hN,
      frobenius_norm_sub_bandedToeplitzSkewPart_eq_iff_of_neg hk δ hcorr hN⟩⟩

/-- Zero-correlation branch for `k ≤ ⌊n / 2⌋`: when `bandedToeplitzNormPairCorr n k σ τ = 0`,
both `T_{1,(k)}^*` and `T_{2,(k)}^*` attain `bandedToeplitzNormalDist n k T_{(k)}`. -/
theorem bandedToeplitz_normal_proj_of_corr_zero {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ)
    (δ : ℝ) (τ : Fin k → ℝ) (hcorr : bandedToeplitzNormPairCorr n k σ τ = 0) :
    ‖bandedToeplitz n k σ δ τ - bandedToeplitzSymPart n k σ δ τ‖ =
        bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) ∧
      ‖bandedToeplitz n k σ δ τ - bandedToeplitzSkewPart n k σ δ τ‖ =
        bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) :=
  frobenius_norm_sub_symPart_eq_skewPart_of_corr_zero hk σ δ τ hcorr

/-- Diagonal-shift invariance for `k ≤ ⌊n / 2⌋`: `T_{(k)} - δ I` and `T_{(k)}` share the same
banded Toeplitz structured distance to normality while their symmetric and shifted skew-symmetric
projections lie at Frobenius distance `√n |δ|`. -/
theorem bandedToeplitz_normalDist_sub_diag {n k : ℕ} (hk : k ≤ n / 2) (σ : Fin k → ℝ) (δ : ℝ)
    (τ : Fin k → ℝ) :
    bandedToeplitzNormalDist n k (bandedToeplitz n k σ 0 τ) =
        bandedToeplitzNormalDist n k (bandedToeplitz n k σ δ τ) ∧
      ‖bandedToeplitzSymPart n k σ δ τ - bandedToeplitzSymPart n k σ 0 τ‖ = √(n : ℝ) * |δ| ∧
      ‖bandedToeplitzSkewPart n k σ δ τ - bandedToeplitzSkewPart n k σ 0 τ‖ = √(n : ℝ) * |δ| :=
  bandedToeplitzNormalDist_sub_diag hk σ δ τ

/-- Tridiagonal squared normality distance (`k = 1`, `2 ≤ n`):
`Δ_F(T_{(1)})² = ((n - 1) / 2)(|σ₁| - |τ₁|)²`. -/
theorem tridiag_normalDist_sq {n : ℕ} (hn : 2 ≤ n) (σ τ : Fin 1 → ℝ) (δ : ℝ) :
    bandedToeplitzNormalDist n 1 (bandedToeplitz n 1 σ δ τ) ^ 2 =
      ((n - 1 : ℕ) : ℝ) / 2 * (|σ 0| - |τ 0|) ^ 2 :=
  bandedToeplitzNormalDist_tridiag_sq hn σ τ δ

/-- Explicit two-step equality for the tridiagonal squared normality distance (`k = 1`, `2 ≤ n`):
`Δ_F(T_{(1)})² = ((n - 1) / 2) min { (σ₁ - τ₁)², (σ₁ + τ₁)² } = ((n - 1) / 2)(|σ₁| - |τ₁|)²`. -/
theorem tridiag_normalDist_sq_eq_min {n : ℕ} (hn : 2 ≤ n) (σ τ : Fin 1 → ℝ) (δ : ℝ) :
    bandedToeplitzNormalDist n 1 (bandedToeplitz n 1 σ δ τ) ^ 2 =
      ((n - 1 : ℕ) : ℝ) / 2 * min ((σ 0 - τ 0) ^ 2) ((σ 0 + τ 0) ^ 2) ∧
    ((n - 1 : ℕ) : ℝ) / 2 * min ((σ 0 - τ 0) ^ 2) ((σ 0 + τ 0) ^ 2) =
      ((n - 1 : ℕ) : ℝ) / 2 * (|σ 0| - |τ 0|) ^ 2 := by
  have h1 :
      bandedToeplitzNormalDist n 1 (bandedToeplitz n 1 σ δ τ) ^ 2 =
        ((n - 1 : ℕ) : ℝ) / 2 * min ((σ 0 - τ 0) ^ 2) ((σ 0 + τ 0) ^ 2) := by
    rw [bandedToeplitz_normalDist_sq (by omega : 1 ≤ n / 2)]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    rw [← mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    ring
  exact ⟨h1, h1.symm.trans (tridiag_normalDist_sq hn σ τ δ)⟩

/-- Tridiagonal symmetric normality projection (`2 ≤ n`): when `0 ≤ σ 0 * τ 0`,
`T_{1,(1)}^*` is a closest normal tridiagonal Toeplitz matrix. -/
theorem tridiag_closest_normal_symm_of_mul_nonneg {n : ℕ} (hn : 2 ≤ n) {σ : Fin 1 → ℝ}
    (δ : ℝ) {τ : Fin 1 → ℝ} (hmul : 0 ≤ σ 0 * τ 0) :
    bandedToeplitzSymPart n 1 σ δ τ ∈ bandedToeplitzNormalSet n 1 ∧
      ∀ N ∈ bandedToeplitzNormalSet n 1,
        ‖bandedToeplitz n 1 σ δ τ - bandedToeplitzSymPart n 1 σ δ τ‖ ≤
          ‖bandedToeplitz n 1 σ δ τ - N‖ := by
  have hk : 1 ≤ n / 2 := by omega
  have hcorr : 0 ≤ bandedToeplitzNormPairCorr n 1 σ τ := by
    rw [bandedToeplitzNormPairCorr_def]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    exact mul_nonneg (Nat.cast_nonneg _) hmul
  exact ⟨bandedToeplitzSymPart_mem_bandedToeplitzNormalSet n 1 σ δ τ, fun _N hN ↦
    frobenius_norm_sub_bandedToeplitzSymPart_le_of_isNormal hk δ hcorr hN⟩

/-- Tridiagonal shifted skew-symmetric normality projection (`2 ≤ n`): when `σ 0 * τ 0 ≤ 0`,
`T_{2,(1)}^*` is a closest normal tridiagonal Toeplitz matrix. -/
theorem tridiag_closest_normal_skew_of_mul_nonpos {n : ℕ} (hn : 2 ≤ n) {σ : Fin 1 → ℝ}
    (δ : ℝ) {τ : Fin 1 → ℝ} (hmul : σ 0 * τ 0 ≤ 0) :
    bandedToeplitzSkewPart n 1 σ δ τ ∈ bandedToeplitzNormalSet n 1 ∧
      ∀ N ∈ bandedToeplitzNormalSet n 1,
        ‖bandedToeplitz n 1 σ δ τ - bandedToeplitzSkewPart n 1 σ δ τ‖ ≤
          ‖bandedToeplitz n 1 σ δ τ - N‖ := by
  have hk : 1 ≤ n / 2 := by omega
  have hcorr : bandedToeplitzNormPairCorr n 1 σ τ ≤ 0 := by
    rw [bandedToeplitzNormPairCorr_def]
    simp only [Fin.sum_univ_one, Fin.val_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hmul
  exact ⟨bandedToeplitzSkewPart_mem_bandedToeplitzNormalSet n 1 σ δ τ, fun _N hN ↦
    frobenius_norm_sub_bandedToeplitzSkewPart_le_of_isNormal hk δ hcorr hN⟩

end Section2

end Papers.arxiv_2204_05812
