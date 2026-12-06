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
public import Mathlib.Analysis.RCLike.Sqrt
public import Papers.arxiv_2209_02873.Defs
public import Papers.arxiv_2209_02873.SpecialPDEs

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Constant-Coefficient Spectral Analysis and Toeplitz Eigenvalue Positivity

Formalization of the complex square-root identity, tridiagonal Toeplitz
determinant spectral lemma over `ℂ`, unconditional invertibility of `constMatX1`, and positive real
parts for every complex eigenvalue of `W₁` and `W̃₁` from Section 3
of `arXiv:2209.02873v1`.

## Main declarations (in `Papers.arxiv_2209_02873`)

* `eq_lemma_1_trig`, `existsUnique_angle_cos_sq_eq`, `eq_lemma_1_general`, `eq_lemma_1_of_nonneg`.
* `tridiagonalMatrix_const_det_eq_zero_or_cos_sq`,
  `exists_mem_Icc_sq_sub_four_mul_eq_zero_of_det_tridiagonalMatrix_eq_zero`.
* `constY1_eq_d_form`, `constY2_eq_d_form`, `constY3_eq_d_form`.
* `constMatX1`, `constMatY1`, `constMatW1`, `constMatYTilde1`, `constMatWTilde1`.
* `det_constMatX1_ne_zero`, `isUnit_constMatX1`, `constMatX1_mul_constMatW1`,
  `constMatX1_mul_constMatWTilde1`.
* `re_pos_of_mem_spectrum_constMatW1`,
  `re_pos_of_mem_spectrum_constMatWTilde1`.

## Source correspondence

* `revision_1.tex` (`arXiv:2209.02873v1`), Section 3:
  - Eq. (44) -> `eq_lemma_1_trig`, `existsUnique_angle_cos_sq_eq`,
    `eq_lemma_1_general`, `eq_lemma_1_of_nonneg`
  - Theorem 10 -> `re_pos_of_mem_spectrum_constMatW1`

## Formalization Notes

See `ConstantCoeffStability.lean` for Section 3 counterexamples (Eq. (44) when
`B < 0`, non-diagonally-dominant `X₁` for `dz ≥ 10`, and `A = B = 0` eigenvalue solutions).
-/

public section

namespace Papers.arxiv_2209_02873

open ComplexOrder
open scoped Matrix

/-! ### 1. Complex square-root trigonometric identity -/

section Lemma1

/-- Trigonometric complex-square-root identity for `φ ∈ [0, π]`:
`2 cos²(φ/2) - 1 + 2 cos(φ/2) √(-sin²(φ/2)) = cos φ + i sin φ`. -/
theorem eq_lemma_1_trig {φ : ℝ} (hφ : φ ∈ Set.Icc 0 Real.pi) :
    2 * (Real.cos (φ / 2) : ℂ) ^ 2 - 1 +
        2 * (Real.cos (φ / 2) : ℂ) * Complex.sqrt (-((Real.sin (φ / 2) : ℂ) ^ 2)) =
      (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
  have hsin : 0 ≤ Real.sin (φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2, Real.pi_pos])
  have hsq : (0 : ℂ) ≤ ((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast sq_nonneg (Real.sin (φ / 2))
  have hneg : -((Real.sin (φ / 2) : ℂ) ^ 2) = -((Real.sin (φ / 2) ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hneg, Complex.sqrt_neg_of_nonneg hsq, Complex.sqrt_of_nonneg hsq]
  simp only [Complex.ofReal_re, Real.sqrt_sq hsin]
  have hcos : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    simpa [show 2 * (φ / 2) = φ by ring] using Real.cos_two_mul (φ / 2)
  have hsin' : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [show 2 * (φ / 2) = φ by ring] using Real.sin_two_mul (φ / 2)
  rw [hcos, hsin']; push_cast; ring

/-- For every `r ∈ [0, 1]`, there exists a unique angle `φ ∈ [0, π]` with `cos²(φ / 2) = r`. -/
theorem existsUnique_angle_cos_sq_eq {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    ∃! φ : ℝ, φ ∈ Set.Icc 0 Real.pi ∧ Real.cos (φ / 2) ^ 2 = r := by
  refine ⟨2 * Real.arccos (Real.sqrt r), ⟨⟨by linarith [Real.arccos_nonneg (Real.sqrt r)], ?_⟩,
      ?_⟩, ?_⟩
  · have hle : Real.arccos (Real.sqrt r) ≤ Real.pi / 2 := by
      rw [← Real.arccos_zero]; exact Real.arccos_le_arccos (Real.sqrt_nonneg r)
    linarith
  · rw [show 2 * Real.arccos (Real.sqrt r) / 2 = Real.arccos (Real.sqrt r) by ring,
      Real.cos_arccos (by linarith [Real.sqrt_nonneg r]) (Real.sqrt_le_one.mpr hr.2),
      Real.sq_sqrt hr.1]
  · rintro ψ ⟨⟨hψ0, hψπ⟩, hcosψ⟩
    have hcos_nonneg : 0 ≤ Real.cos (ψ / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
    have hsqrt : Real.cos (ψ / 2) = Real.sqrt r := by rw [← Real.sqrt_sq hcos_nonneg, hcosψ]
    have harc := congrArg Real.arccos hsqrt
    rw [Real.arccos_cos (by linarith) (by linarith)] at harc; linarith

/-- Sign-general form of the complex-square-root trigonometric identity for real `A, B, C` with
`A * C ≠ 0` and `cos²(φ / 2) = B² / (4AC)` (`φ ∈ [0, π]`): the quotient
`(2B² - 4AC + 2B√(B² - 4AC)) / (4AC)` equals `cos φ + i sin φ` when `0 ≤ B` and
`cos φ - i sin φ` when `B < 0`. -/
theorem eq_lemma_1_general {A B C φ : ℝ} (hAC : A * C ≠ 0) (hφ : φ ∈ Set.Icc 0 Real.pi)
    (hcos : Real.cos (φ / 2) ^ 2 = B ^ 2 / (4 * A * C)) :
    ((2 * (B : ℂ) ^ 2 - 4 * A * C + 2 * B * Complex.sqrt ((B : ℂ) ^ 2 - 4 * A * C)) /
        (4 * A * C)) =
      (Real.cos φ : ℂ) + (if 0 ≤ B then (1 : ℂ) else -1) * Complex.I * (Real.sin φ : ℂ) := by
  have h4AC_ne_r : 4 * A * C ≠ 0 := by rw [mul_assoc]; exact mul_ne_zero (by norm_num) hAC
  have h4AC_ne : (4 * A * C : ℂ) ≠ 0 := by exact_mod_cast h4AC_ne_r
  have hsin_nonneg : 0 ≤ Real.sin (φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2, Real.pi_pos])
  have hcos_nonneg : 0 ≤ Real.cos (φ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
  have hcos_id : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
    simpa [show 2 * (φ / 2) = φ by ring] using Real.cos_two_mul (φ / 2)
  have hsin_id : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [show 2 * (φ / 2) = φ by ring] using Real.sin_two_mul (φ / 2)
  by_cases hB0 : B = 0
  · subst hB0
    have hcos0 : Real.cos (φ / 2) = 0 := sq_eq_zero_iff.mp (by simpa using hcos)
    rw [hcos_id, hsin_id, hcos0]
    simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_sub, zero_mul, add_zero]
    rw [neg_div, div_self h4AC_ne]; norm_num
  · have hBsq_pos : 0 < B ^ 2 := sq_pos_of_ne_zero hB0
    have h4AC_pos : 0 < 4 * A * C := (div_pos_iff_of_pos_left hBsq_pos).mp
      (lt_of_le_of_ne (hcos ▸ sq_nonneg _) (div_ne_zero hBsq_pos.ne' h4AC_ne_r).symm)
    have hdiff_nonneg : 0 ≤ 4 * A * C - B ^ 2 :=
      sub_nonneg.mpr ((div_le_one h4AC_pos).mp (hcos ▸ Real.cos_sq_le_one _))
    have hdiff_c : (0 : ℂ) ≤ ((4 * A * C - B ^ 2 : ℝ) : ℂ) := by exact_mod_cast hdiff_nonneg
    have hneg_c : (B : ℂ) ^ 2 - 4 * A * C = -((4 * A * C - B ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hneg_c, Complex.sqrt_neg_of_nonneg hdiff_c, Complex.sqrt_of_nonneg hdiff_c]
    simp only [Complex.ofReal_re]
    have hroot_B : B / Real.sqrt (4 * A * C) =
        (if 0 ≤ B then (1 : ℝ) else -1) * Real.cos (φ / 2) := by
      have hsqrt_sq : Real.sqrt (B ^ 2 / (4 * A * C)) = Real.cos (φ / 2) := by
        rw [← hcos, Real.sqrt_sq hcos_nonneg]
      rw [← hsqrt_sq, Real.sqrt_div (sq_nonneg B)]
      by_cases hBpos : 0 ≤ B
      · simp only [hBpos, ↓reduceIte, one_mul, Real.sqrt_sq hBpos]
      · simp only [hBpos, ↓reduceIte, neg_one_mul, Real.sqrt_sq_eq_abs,
          abs_of_neg (lt_of_not_ge hBpos)]; ring
    have hroot_sin : Real.sqrt (4 * A * C - B ^ 2) / Real.sqrt (4 * A * C) = Real.sin (φ / 2) := by
      have hsin_sq : (4 * A * C - B ^ 2) / (4 * A * C) = Real.sin (φ / 2) ^ 2 := by
        rw [sub_div, div_self h4AC_pos.ne', ← hcos]; linarith [Real.sin_sq_add_cos_sq (φ / 2)]
      rw [← Real.sqrt_div hdiff_nonneg, hsin_sq, Real.sqrt_sq hsin_nonneg]
    have hre : (2 * B ^ 2 - 4 * A * C) / (4 * A * C) = Real.cos φ := by
      rw [hcos_id, hcos]; field_simp [left_ne_zero_of_mul hAC, right_ne_zero_of_mul hAC]
    have him : 2 * B * Real.sqrt (4 * A * C - B ^ 2) / (4 * A * C) =
        (if 0 ≤ B then (1 : ℝ) else -1) * Real.sin φ := by
      calc 2 * B * Real.sqrt (4 * A * C - B ^ 2) / (4 * A * C)
          = (2 * B * Real.sqrt (4 * A * C - B ^ 2)) /
              (Real.sqrt (4 * A * C) * Real.sqrt (4 * A * C)) := by
            rw [Real.mul_self_sqrt h4AC_pos.le]
        _ = 2 * (B / Real.sqrt (4 * A * C)) *
              (Real.sqrt (4 * A * C - B ^ 2) / Real.sqrt (4 * A * C)) := by ring
        _ = (if 0 ≤ B then (1 : ℝ) else -1) * Real.sin φ := by
              rw [hroot_B, hroot_sin, hsin_id]; ring
    have hsplit :
        (2 * (B : ℂ) ^ 2 - 4 * A * C + 2 * B * (Complex.I * Real.sqrt (4 * A * C - B ^ 2))) /
            (4 * A * C) =
          (((2 * B ^ 2 - 4 * A * C) / (4 * A * C) : ℝ) : ℂ) +
            ((2 * B * Real.sqrt (4 * A * C - B ^ 2) / (4 * A * C) : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [h4AC_ne]
    rw [hsplit, hre, him]
    by_cases hBpos : 0 ≤ B
    · simp only [hBpos, ↓reduceIte, one_mul]; ring
    · simp only [hBpos, ↓reduceIte, neg_one_mul, Complex.ofReal_neg]; ring

/-- Exact identity for real `A, B, C` with `A * C ≠ 0`, `0 ≤ B`, and
`cos²(φ / 2) = B² / (4AC)` (`φ ∈ [0, π]`): `(2B² - 4AC + 2B√(B² - 4AC)) / (4AC)` equals
`2 cos²(φ/2) - 1 + 2 cos(φ/2) √(-sin²(φ/2))` and `cos φ + i sin φ`. -/
theorem eq_lemma_1_of_nonneg {A B C φ : ℝ} (hAC : A * C ≠ 0) (hB : 0 ≤ B)
    (hφ : φ ∈ Set.Icc 0 Real.pi) (hcos : Real.cos (φ / 2) ^ 2 = B ^ 2 / (4 * A * C)) :
    ((2 * (B : ℂ) ^ 2 - 4 * A * C + 2 * B * Complex.sqrt ((B : ℂ) ^ 2 - 4 * A * C)) /
        (4 * A * C)) =
      2 * (Real.cos (φ / 2) : ℂ) ^ 2 - 1 +
        2 * (Real.cos (φ / 2) : ℂ) * Complex.sqrt (-((Real.sin (φ / 2) : ℂ) ^ 2)) ∧
    2 * (Real.cos (φ / 2) : ℂ) ^ 2 - 1 +
        2 * (Real.cos (φ / 2) : ℂ) * Complex.sqrt (-((Real.sin (φ / 2) : ℂ) ^ 2)) =
      (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ) := by
  have htrig := eq_lemma_1_trig hφ
  have hgen := eq_lemma_1_general hAC hφ hcos
  simp only [hB, ↓reduceIte, one_mul] at hgen
  exact ⟨hgen.trans htrig.symm, htrig⟩

end Lemma1

/-! ### 2. Tridiagonal Toeplitz determinant spectral lemma over `ℂ` -/

section ToeplitzSpectral

private lemma det_tridiagonalMatrix_const_mul_sub (C B A r₁ r₂ : ℂ)
    (hsum : r₁ + r₂ = B) (hmul : r₁ * r₂ = A * C) (m : ℕ) :
    (Matrix.tridiagonalMatrix (fun _ ↦ C) (fun _ ↦ B) (fun _ ↦ A) m).det * (r₁ - r₂) =
      r₁ ^ (m + 1) - r₂ ^ (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [Matrix.det_tridiagonalMatrix_zero]; ring
  | one => rw [Matrix.det_tridiagonalMatrix_one, ← hsum]; ring
  | more k ih0 ih1 =>
    rw [Matrix.det_tridiagonalMatrix_add_two]
    calc (B * (Matrix.tridiagonalMatrix (fun _ ↦ C) (fun _ ↦ B) (fun _ ↦ A) (k + 1)).det -
            C * A * (Matrix.tridiagonalMatrix (fun _ ↦ C) (fun _ ↦ B) (fun _ ↦ A) k).det) *
            (r₁ - r₂)
        = B * ((Matrix.tridiagonalMatrix (fun _ ↦ C) (fun _ ↦ B) (fun _ ↦ A) (k + 1)).det *
            (r₁ - r₂)) -
          (A * C) * ((Matrix.tridiagonalMatrix (fun _ ↦ C) (fun _ ↦ B) (fun _ ↦ A) k).det *
            (r₁ - r₂)) := by ring
      _ = (r₁ + r₂) * (r₁ ^ (k + 2) - r₂ ^ (k + 2)) -
          (r₁ * r₂) * (r₁ ^ (k + 1) - r₂ ^ (k + 1)) := by rw [ih1, ih0, hsum, hmul]
      _ = r₁ ^ (k + 3) - r₂ ^ (k + 3) := by ring

/-- Spectral characterization of singular tridiagonal Toeplitz matrices over `ℂ`: if the
`(N - 1) × (N - 1)` tridiagonal Toeplitz matrix with constant subdiagonal `C`, diagonal `B`,
and superdiagonal `A` (`2 ≤ N`) has determinant zero, then either `B² - 4AC = 0` or
`B² - 4AC cos²(kπ / N) = 0` for some `1 ≤ k ≤ N - 1`. -/
theorem tridiagonalMatrix_const_det_eq_zero_or_cos_sq (C B A : ℂ) {N : ℕ} (hN : 2 ≤ N)
    (hdet : (Matrix.tridiagonalMatrix (fun _ ↦ C) (fun _ ↦ B) (fun _ ↦ A) (N - 1)).det = 0) :
    B ^ 2 - 4 * A * C = 0 ∨
      ∃ k : ℕ, 1 ≤ k ∧ k ≤ N - 1 ∧
        B ^ 2 - 4 * A * C * ((Real.cos ((k : ℝ) * Real.pi / N) ^ 2 : ℝ) : ℂ) = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (B ^ 2 - 4 * A * C) Nat.zero_lt_two
  let r₁ : ℂ := (B + d) / 2
  let r₂ : ℂ := (B - d) / 2
  have hsum : r₁ + r₂ = B := by dsimp [r₁, r₂]; ring
  have hmul : r₁ * r₂ = A * C := by dsimp [r₁, r₂]; linear_combination -hd / 4
  have hdiff : r₁ - r₂ = d := by dsimp [r₁, r₂]; ring
  by_cases hd0 : d = 0
  · left; rw [← hd, hd0]; ring
  · right
    have hr₁₂ : r₁ ≠ r₂ := fun h ↦ hd0 (by rw [← hdiff, h, sub_self])
    have hrec := det_tridiagonalMatrix_const_mul_sub C B A r₁ r₂ hsum hmul (N - 1)
    rw [hdet, zero_mul, Nat.sub_add_cancel (by omega : 1 ≤ N)] at hrec
    have hpow : r₁ ^ N = r₂ ^ N := sub_eq_zero.mp hrec.symm
    have hr₂ : r₂ ≠ 0 := fun hz ↦ hr₁₂ <| by
      rw [hz, zero_pow (by omega : N ≠ 0)] at hpow
      exact ((pow_eq_zero_iff (by omega : N ≠ 0)).mp hpow).trans hz.symm
    let ζ : ℂ := r₁ / r₂
    have hζ_pow : ζ ^ N = 1 := by dsimp [ζ]; rw [div_pow, hpow, div_self (pow_ne_zero N hr₂)]
    have hζ_ne_one : ζ ≠ 1 := fun h ↦ hr₁₂ ((div_eq_one_iff_eq hr₂).mp h)
    have : NeZero N := ⟨by omega⟩
    obtain ⟨k, hk_lt, hk_pow⟩ :=
      (Complex.isPrimitiveRoot_exp N (by omega : N ≠ 0)).eq_pow_of_pow_eq_one hζ_pow
    refine ⟨k, Nat.pos_of_ne_zero fun hk0 ↦ hζ_ne_one (by simpa [hk0] using hk_pow.symm),
      Nat.le_pred_of_lt hk_lt, ?_⟩
    let θ : ℝ := (k : ℝ) * Real.pi / N
    have hζ_exp : ζ = Complex.exp ((2 * θ : ℂ) * Complex.I) := by
      rw [← hk_pow, ← Complex.exp_nat_mul]; congr 1; dsimp [θ]; push_cast; ring
    have hζ_inv : ζ⁻¹ = Complex.exp (-(2 * θ : ℂ) * Complex.I) := by
      rw [hζ_exp, ← Complex.exp_neg]; congr 1; ring
    have hζ_ne0 : ζ ≠ 0 := hζ_exp ▸ Complex.exp_ne_zero _
    have hcos_rel : (ζ + 1) ^ 2 = 4 * ζ * ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
      have htwo_cos : ζ + ζ⁻¹ = 2 * Complex.cos (2 * θ : ℂ) := by
        rw [hζ_inv, hζ_exp, Complex.two_cos]
      have hcos2 : Complex.cos (2 * θ : ℂ) = 2 * ((Real.cos θ ^ 2 : ℝ) : ℂ) - 1 := by
        have hre : Complex.cos (2 * θ : ℂ) = (Real.cos (2 * θ) : ℂ) := by norm_cast
        rw [hre, Real.cos_two_mul]; push_cast; ring
      have hmul_id : (ζ + 1) ^ 2 = ζ * (ζ + ζ⁻¹ + 2) := by field_simp [hζ_ne0]; ring
      rw [hmul_id, htwo_cos, hcos2]; ring
    have hB_eq : B = r₂ * (ζ + 1) := by dsimp [ζ]; rw [← hsum]; field_simp [hr₂]
    have hAC_eq : A * C = r₂ ^ 2 * ζ := by dsimp [ζ]; rw [← hmul]; field_simp [hr₂]
    calc B ^ 2 - 4 * A * C * ((Real.cos θ ^ 2 : ℝ) : ℂ)
        = (r₂ * (ζ + 1)) ^ 2 - 4 * (r₂ ^ 2 * ζ) * ((Real.cos θ ^ 2 : ℝ) : ℂ) := by
            rw [hB_eq, mul_assoc 4 A C, hAC_eq]
      _ = r₂ ^ 2 * ((ζ + 1) ^ 2 - 4 * ζ * ((Real.cos θ ^ 2 : ℝ) : ℂ)) := by ring
      _ = 0 := by rw [hcos_rel, sub_self, mul_zero]

/-- Unified interval form of `tridiagonalMatrix_const_det_eq_zero_or_cos_sq`: whenever the
`(N - 1) × (N - 1)` tridiagonal Toeplitz matrix with entries `(C, B, A)` (`2 ≤ N`) is singular
over `ℂ`, there exists `φ ∈ [0, 1]` such that `B² - 4AC φ = 0`. -/
theorem exists_mem_Icc_sq_sub_four_mul_eq_zero_of_det_tridiagonalMatrix_eq_zero (C B A : ℂ)
    {N : ℕ} (hN : 2 ≤ N)
    (hdet : (Matrix.tridiagonalMatrix (fun _ ↦ C) (fun _ ↦ B) (fun _ ↦ A) (N - 1)).det = 0) :
    ∃ φ ∈ Set.Icc (0 : ℝ) 1, B ^ 2 - 4 * A * C * (φ : ℂ) = 0 := by
  rcases tridiagonalMatrix_const_det_eq_zero_or_cos_sq C B A hN hdet with hdeg | ⟨k, _, _, hk⟩
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hdeg⟩
  · exact ⟨Real.cos ((k : ℝ) * Real.pi / N) ^ 2, ⟨sq_nonneg _, Real.cos_sq_le_one _⟩, hk⟩

end ToeplitzSpectral

/-! ### 3. Constant-coefficient compact scheme quantities and matrices -/

section Defs

/-- Alternative mesh-ratio form of `constY1` with `d = δv / δz²`. -/
theorem constY1_eq_d_form {c dz dv : ℝ} (hdz : dz ≠ 0) (hdv : dv ≠ 0) :
    constY1 c dz = (-c / (2 * dv)) * ((2 + dz) * (dv / dz ^ 2) + dv / 6) := by
  rw [constY1_def]; field_simp; ring

/-- Alternative mesh-ratio form of `constY2` with `d = δv / δz²`. -/
theorem constY2_eq_d_form {c dz dv : ℝ} (hdz : dz ≠ 0) (hdv : dv ≠ 0) :
    constY2 c dz = (c / dv) * (2 * (dv / dz ^ 2) + dv / 6) := by
  rw [constY2_def]; field_simp; ring

/-- Alternative mesh-ratio form of `constY3` with `d = δv / δz²`. -/
theorem constY3_eq_d_form {c dz dv : ℝ} (hdz : dz ≠ 0) (hdv : dv ≠ 0) :
    constY3 c dz = (-c / (2 * dv)) * ((2 - dz) * (dv / dz ^ 2) + dv / 6) := by
  rw [constY3_def]; field_simp; ring

/-- Abbreviation aligning `constMatX1 dz dv N` with `constCompactMatX N dz dv`. -/
noncomputable abbrev constMatX1 (dz dv : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  constCompactMatX N dz dv

/-- Abbreviation aligning `constMatY1 c dz N` with `constCompactMatY N c dz`. -/
noncomputable abbrev constMatY1 (c dz : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  constCompactMatY N c dz

/-- Abbreviation aligning `constMatW1 c dz dv N` with `constCompactMatW N c dz dv`. -/
noncomputable abbrev constMatW1 (c dz dv : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  constCompactMatW N c dz dv

/-- Abbreviation aligning `constMatYTilde1 c dz N` with `constCompactMatYTilde N c dz`. -/
noncomputable abbrev constMatYTilde1 (c dz : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  constCompactMatYTilde N c dz

/-- Abbreviation aligning `constMatWTilde1 c dz dv N` with `constCompactMatWTilde N c dz dv`. -/
noncomputable abbrev constMatWTilde1 (c dz dv : ℝ) (N : ℕ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  constCompactMatWTilde N c dz dv

/-- Definitional unfolding of `Papers.arxiv_2209_02873.constMatX1`. -/
theorem constMatX1_def (dz dv : ℝ) (N : ℕ) :
    constMatX1 dz dv N = Matrix.tridiagonalMatrix (fun _ ↦ constC1 dz dv)
      (fun _ ↦ constC2 dv) (fun _ ↦ constC3 dz dv) (N - 1) := by
  rw [constMatX1, constCompactMatX_def]

/-- Definitional unfolding of `Papers.arxiv_2209_02873.constMatY1`. -/
theorem constMatY1_def (c dz : ℝ) (N : ℕ) :
    constMatY1 c dz N = Matrix.tridiagonalMatrix (fun _ ↦ constY1 c dz)
      (fun _ ↦ constY2 c dz) (fun _ ↦ constY3 c dz) (N - 1) := by
  rw [constMatY1, constCompactMatY_def]

/-- Definitional unfolding of `Papers.arxiv_2209_02873.constMatW1`. -/
theorem constMatW1_def (c dz dv : ℝ) (N : ℕ) :
    constMatW1 c dz dv N = (constMatX1 dz dv N)⁻¹ * constMatY1 c dz N := by
  rw [constMatW1, constCompactMatW_def]

/-- Definitional unfolding of `Papers.arxiv_2209_02873.constMatYTilde1`. -/
theorem constMatYTilde1_def (c dz : ℝ) (N : ℕ) :
    constMatYTilde1 c dz N = (1 / 2 : ℝ) • constMatY1 c dz N := by
  rw [constMatYTilde1, constCompactMatYTilde_def]

/-- Entrywise evaluation of `Papers.arxiv_2209_02873.constMatYTilde1`. -/
theorem constMatYTilde1_apply (c dz : ℝ) {N : ℕ} (i j : Fin (N - 1)) :
    constMatYTilde1 c dz N i j =
      if (i : ℕ) = j then (1 / 2 : ℝ) * constY2 c dz
      else if (i : ℕ) + 1 = j then (1 / 2 : ℝ) * constY3 c dz
      else if (i : ℕ) = (j : ℕ) + 1 then (1 / 2 : ℝ) * constY1 c dz else 0 := by
  rw [constMatYTilde1_def, Matrix.smul_apply, constMatY1, constCompactMatY_apply, smul_eq_mul]
  split_ifs <;> simp

/-- Definitional unfolding of `Papers.arxiv_2209_02873.constMatWTilde1`. -/
theorem constMatWTilde1_def (c dz dv : ℝ) (N : ℕ) :
    constMatWTilde1 c dz dv N = (constMatX1 dz dv N)⁻¹ * constMatYTilde1 c dz N := by
  rw [constMatWTilde1, constCompactMatWTilde_def]

/-- `constMatWTilde1` equals `(1 / 2 : ℝ) • constMatW1`. -/
theorem constMatWTilde1_eq_half_smul (c dz dv : ℝ) (N : ℕ) :
    constMatWTilde1 c dz dv N = (1 / 2 : ℝ) • constMatW1 c dz dv N :=
  constCompactMatWTilde_eq_half_mul N c dz dv

end Defs

/-! ### 4. Invertibility of `constMatX1` and quadratic coefficient positivity -/

section CoefficientsAndX1

/-- Exact simplified formula for `c₂² - 4 c₁ c₃ φ`. -/
theorem constC2_sq_sub_four_constC1_constC3_eq {dz dv φ : ℝ} (hdv : dv ≠ 0) :
    constC2 dv ^ 2 - 4 * constC1 dz dv * constC3 dz dv * φ =
      (25 - φ + dz ^ 2 * φ / 4) / (36 * dv ^ 2) := by
  rw [constC1_def, constC2_def, constC3_def]; field_simp; ring

/-- For all `0 < dv`, `dz : ℝ`, and `φ ∈ [0, 1]`, `0 < c₂² - 4 c₁ c₃ φ`. -/
theorem constC2_sq_sub_four_constC1_constC3_pos {dz dv φ : ℝ} (hdv : 0 < dv)
    (hφ : φ ∈ Set.Icc 0 1) :
    0 < constC2 dv ^ 2 - 4 * constC1 dz dv * constC3 dz dv * φ := by
  rw [constC2_sq_sub_four_constC1_constC3_eq hdv.ne']
  have h1 : 0 ≤ dz ^ 2 * φ / 4 := mul_nonneg (mul_nonneg (sq_nonneg dz) hφ.1) (by norm_num)
  exact div_pos (by linarith [hφ.2]) (by positivity)

/-- `constMatX1 dz dv N` has nonzero determinant for every `0 < dv`, `dz : ℝ`, and `N : ℕ`. -/
theorem det_constMatX1_ne_zero {dz dv : ℝ} (hdv : 0 < dv) (N : ℕ) :
    (constMatX1 dz dv N).det ≠ 0 := by
  by_cases hN : 2 ≤ N
  · intro hdet
    have hdetℂ :
        (Matrix.tridiagonalMatrix (fun _ ↦ (constC1 dz dv : ℂ)) (fun _ ↦ (constC2 dv : ℂ))
          (fun _ ↦ (constC3 dz dv : ℂ)) (N - 1)).det = 0 := by
      have hmap : ((constMatX1 dz dv N).map Complex.ofRealHom).det = 0 := by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet, map_zero]
      rwa [constMatX1_def, Matrix.map_tridiagonalMatrix] at hmap
    obtain ⟨φ, hφ, hroot⟩ :=
      exists_mem_Icc_sq_sub_four_mul_eq_zero_of_det_tridiagonalMatrix_eq_zero
        (constC1 dz dv : ℂ) (constC2 dv : ℂ) (constC3 dz dv : ℂ) hN hdetℂ
    have hreal : constC2 dv ^ 2 - 4 * constC1 dz dv * constC3 dz dv * φ = 0 := by
      exact_mod_cast (show (constC2 dv : ℂ) ^ 2 - 4 * constC1 dz dv * constC3 dz dv * φ = 0 by
        linear_combination hroot)
    exact (constC2_sq_sub_four_constC1_constC3_pos hdv hφ).ne' hreal
  · have hN0 : N - 1 = 0 := by omega
    rw [constMatX1_def, hN0, Matrix.det_tridiagonalMatrix_zero]; exact one_ne_zero

/-- `constMatX1 dz dv N` is invertible (`IsUnit`) for every `0 < dv`, `dz : ℝ`, and `N : ℕ`. -/
theorem isUnit_constMatX1 {dz dv : ℝ} (hdv : 0 < dv) (N : ℕ) :
    IsUnit (constMatX1 dz dv N) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit (det_constMatX1_ne_zero hdv N))

/-- Product relation `X₁ * W₁ = Y₁` when `0 < dv`. -/
theorem constMatX1_mul_constMatW1 (c dz : ℝ) {dv : ℝ} (hdv : 0 < dv) (N : ℕ) :
    constMatX1 dz dv N * constMatW1 c dz dv N = constMatY1 c dz N := by
  rw [constMatW1_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_constMatX1 hdv N)),
    Matrix.one_mul]

/-- Product relation `X₁ * W̃₁ = Ỹ₁` when `0 < dv`. -/
theorem constMatX1_mul_constMatWTilde1 (c dz : ℝ) {dv : ℝ} (hdv : 0 < dv) (N : ℕ) :
    constMatX1 dz dv N * constMatWTilde1 c dz dv N = constMatYTilde1 c dz N := by
  rw [constMatWTilde1_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_constMatX1 hdv N)),
    Matrix.one_mul]

/-- Exact simplified formula for `2 c₂ y₂ - 4 (c₁ y₃ + c₃ y₁) φ`. -/
theorem const_quad_a1_eq {c dz dv φ : ℝ} (hdz : dz ≠ 0) (hdv : dv ≠ 0) :
    2 * constC2 dv * constY2 c dz - 4 * constC1 dz dv * constY3 c dz * φ -
        4 * constC3 dz dv * constY1 c dz * φ =
      (2 * c / (3 * dv)) * ((5 + φ) / dz ^ 2 + 5 / 12 - φ / 6) := by
  rw [constC1_def, constC2_def, constC3_def, constY1_def, constY2_def, constY3_def]
  field_simp; ring

/-- Positivity of `2 c₂ y₂ - 4 (c₁ y₃ + c₃ y₁) φ` for `c, dz, dv > 0` and `φ ∈ [0, 1]`. -/
theorem const_quad_a1_pos {c dz dv φ : ℝ} (hc : 0 < c) (hdz : 0 < dz) (hdv : 0 < dv)
    (hφ : φ ∈ Set.Icc 0 1) :
    0 < 2 * constC2 dv * constY2 c dz - 4 * constC1 dz dv * constY3 c dz * φ -
      4 * constC3 dz dv * constY1 c dz * φ := by
  rw [const_quad_a1_eq hdz.ne' hdv.ne']
  have h1 : 0 < 2 * c / (3 * dv) := by positivity
  have h2 : 0 < (5 + φ) / dz ^ 2 := div_pos (by linarith [hφ.1]) (sq_pos_of_pos hdz)
  exact mul_pos h1 (by linarith [hφ.2])

/-- Exact simplified formula for `y₂² - 4 y₁ y₃ φ`. -/
theorem const_quad_a0_eq {c dz φ : ℝ} (hdz : dz ≠ 0) :
    constY2 c dz ^ 2 - 4 * constY1 c dz * constY3 c dz * φ =
      c ^ 2 * (4 * (1 - φ) * (1 / dz ^ 2 + 1 / 12) ^ 2 + φ / dz ^ 2) := by
  rw [constY1_def, constY2_def, constY3_def]; field_simp; ring

/-- Positivity of `y₂² - 4 y₁ y₃ φ` for `c, dz > 0` and `φ ∈ [0, 1]`. -/
theorem const_quad_a0_pos {c dz φ : ℝ} (hc : 0 < c) (hdz : 0 < dz) (hφ : φ ∈ Set.Icc 0 1) :
    0 < constY2 c dz ^ 2 - 4 * constY1 c dz * constY3 c dz * φ := by
  rw [const_quad_a0_eq hdz.ne']
  have h1 : 0 ≤ 4 * (1 - φ) * (1 / dz ^ 2 + 1 / 12) ^ 2 := by
    have := sub_nonneg.mpr hφ.2; positivity
  have hsum : 0 < 4 * (1 - φ) * (1 / dz ^ 2 + 1 / 12) ^ 2 + φ / dz ^ 2 := by
    by_cases hφ0 : φ = 0
    · subst hφ0; rw [zero_div, add_zero]; positivity
    · have : 0 < φ / dz ^ 2 := div_pos (lt_of_le_of_ne hφ.1 (Ne.symm hφ0)) (sq_pos_of_pos hdz)
      linarith
  exact mul_pos (sq_pos_of_pos hc) hsum

end CoefficientsAndX1

/-! ### 5. Positive real part of eigenvalues of `W₁` and `W̃₁` -/

section Eigenvalues

private lemma re_pos_of_real_quadratic_eq_zero {a₂ a₁ a₀ : ℝ} {z : ℂ}
    (ha₂ : 0 < a₂) (ha₁ : 0 < a₁) (ha₀ : 0 < a₀)
    (hz : (a₂ : ℂ) * z ^ 2 - (a₁ : ℂ) * z + (a₀ : ℂ) = 0) : 0 < z.re := by
  have him : z.im * (2 * a₂ * z.re - a₁) = 0 := by
    have h := congrArg Complex.im hz
    simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, sq, Complex.mul_re] at h
    linarith
  rcases mul_eq_zero.mp him with hy0 | hx
  · have hre : a₂ * z.re ^ 2 - a₁ * z.re + a₀ = 0 := by
      have h := congrArg Complex.re hz
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, sq, Complex.mul_im, hy0] at h
      linarith
    by_contra! hx_le
    have h1 : 0 ≤ a₂ * z.re ^ 2 := mul_nonneg ha₂.le (sq_nonneg _)
    have h2 : 0 ≤ -a₁ * z.re := by nlinarith
    linarith
  · have h2a : 0 < 2 * a₂ := by linarith
    have hre_eq : z.re = a₁ / (2 * a₂) := by field_simp [h2a.ne']; linarith
    rw [hre_eq]; exact div_pos ha₁ h2a

/-- Every complex eigenvalue `λ` of the constant-coefficient matrix `W₁ = X₁⁻¹ Y₁` has strictly
positive real part (`0 < λ.re`), for all `c > 0`, `dz > 0`, `dv > 0`, and `2 ≤ N`. -/
theorem re_pos_of_mem_spectrum_constMatW1 {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((constMatW1 c dz dv N).map Complex.ofRealHom)) : 0 < lam.re := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hlam
  obtain ⟨v, hv_ne, hv_eq⟩ := hlam
  let Xℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (constMatX1 dz dv N).map Complex.ofRealHom
  let Yℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (constMatY1 c dz N).map Complex.ofRealHom
  let Wℂ : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ := (constMatW1 c dz dv N).map Complex.ofRealHom
  have hXW : Xℂ * Wℂ = Yℂ := by
    simpa [Xℂ, Wℂ, Yℂ, map_mul] using
      congrArg Complex.ofRealHom.mapMatrix (constMatX1_mul_constMatW1 c dz hdv N)
  have hdiff_v : (Yℂ - lam • Xℂ) *ᵥ v = 0 := by
    have h1 : Yℂ *ᵥ v = Xℂ *ᵥ (Wℂ *ᵥ v) := by rw [Matrix.mulVec_mulVec, hXW]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, h1, hv_eq, Matrix.mulVec_smul, sub_self]
  have hdet0 : (Yℂ - lam • Xℂ).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hdiff_v⟩
  have htri : Yℂ - lam • Xℂ = Matrix.tridiagonalMatrix
      (fun _ ↦ (constY1 c dz : ℂ) - lam * (constC1 dz dv : ℂ))
      (fun _ ↦ (constY2 c dz : ℂ) - lam * (constC2 dv : ℂ))
      (fun _ ↦ (constY3 c dz : ℂ) - lam * (constC3 dz dv : ℂ)) (N - 1) := by
    ext i j
    simp only [Yℂ, Xℂ, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, constCompactMatY_apply, constCompactMatX_apply, Matrix.tridiagonalMatrix_apply]
    split_ifs <;> simp
  rw [htri] at hdet0
  obtain ⟨φ, hφ, hquad⟩ :=
    exists_mem_Icc_sq_sub_four_mul_eq_zero_of_det_tridiagonalMatrix_eq_zero _ _ _ hN hdet0
  let a₂ : ℝ := constC2 dv ^ 2 - 4 * constC1 dz dv * constC3 dz dv * φ
  let a₁ : ℝ := 2 * constC2 dv * constY2 c dz - 4 * constC1 dz dv * constY3 c dz * φ -
    4 * constC3 dz dv * constY1 c dz * φ
  let a₀ : ℝ := constY2 c dz ^ 2 - 4 * constY1 c dz * constY3 c dz * φ
  have hquad' : (a₂ : ℂ) * lam ^ 2 - (a₁ : ℂ) * lam + (a₀ : ℂ) = 0 := by
    dsimp [a₂, a₁, a₀]; push_cast; linear_combination hquad
  exact re_pos_of_real_quadratic_eq_zero (constC2_sq_sub_four_constC1_constC3_pos hdv hφ)
    (const_quad_a1_pos hc hdz hdv hφ) (const_quad_a0_pos hc hdz hφ) hquad'

/-- Every complex eigenvalue `λ` of the Crank–Nicolson matrix `W̃₁ = (1/2) W₁` has strictly
positive real part (`0 < λ.re`). -/
theorem re_pos_of_mem_spectrum_constMatWTilde1 {c dz dv : ℝ} (hc : 0 < c) (hdz : 0 < dz)
    (hdv : 0 < dv) {N : ℕ} (hN : 2 ≤ N) {lam : ℂ}
    (hlam : lam ∈ spectrum ℂ ((constMatWTilde1 c dz dv N).map Complex.ofRealHom)) : 0 < lam.re := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hlam
  obtain ⟨v, hv_ne, hv_eq⟩ := hlam
  have hW_mul : ((constMatW1 c dz dv N).map Complex.ofRealHom) *ᵥ v = (2 * lam) • v := by
    have hmap : (constMatW1 c dz dv N).map Complex.ofRealHom =
        (2 : ℂ) • ((constMatWTilde1 c dz dv N).map Complex.ofRealHom) := by
      ext i j; simp [constMatWTilde1_eq_half_smul]
    rw [hmap, Matrix.smul_mulVec, hv_eq, smul_smul]
  have hre := re_pos_of_mem_spectrum_constMatW1 hc hdz hdv hN
    (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hW_mul⟩)
  simpa using hre

end Eigenvalues

end Papers.arxiv_2209_02873
