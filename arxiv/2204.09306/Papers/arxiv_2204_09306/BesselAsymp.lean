module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
R. B. Paris, "On the nu-zeros of the Bessel functions of purely imaginary order",
arXiv:2204.09306 (staged 2022-04-20, corresponding to v1), https://arxiv.org/abs/2204.09306.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2204_09306.Connection
public import Papers.arxiv_2204_09306.HypergeomAsymp
public import Papers.arxiv_2204_09306.TanInversion

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Real Bessel Large-Order Asymptotic Expansions and Cauchy Derivative Bounds

Normalized real companion Bessel functions (`besselLNorm`, `besselKNorm`, `besselFNorm`,
`besselGNorm`), Cauchy derivative bounds (`O(ν⁻⁸)` on the asymptotic error) for large imaginary
order `ν`, and the Section 2–3 real asymptotic expansions for `L_{iν}(x)`, `K_{iν}(x)`,
`F_{iν}(x)`, and `G_{iν}(x)`.

## Main declarations

* `Papers.arxiv_2204_09306.besselLNorm`, `Papers.arxiv_2204_09306.besselLNorm_def`,
  `Papers.arxiv_2204_09306.besselKNorm`, `Papers.arxiv_2204_09306.besselKNorm_def`,
  `Papers.arxiv_2204_09306.besselFNorm`, `Papers.arxiv_2204_09306.besselFNorm_def`,
  `Papers.arxiv_2204_09306.besselGNorm`, `Papers.arxiv_2204_09306.besselGNorm_def`: normalized
  real functions, real/imaginary-part identities, and zero characterizations.
* `Papers.arxiv_2204_09306.exists_besselLNorm_asymp_bounds`,
  `Papers.arxiv_2204_09306.exists_besselKNorm_asymp_bounds`,
  `Papers.arxiv_2204_09306.exists_besselFNorm_asymp_bounds`,
  `Papers.arxiv_2204_09306.exists_neg_besselGNorm_asymp_bounds`: normalized real asymptotic and
  Cauchy derivative bounds matching `existsUnique_branch_zero_of_cos_asymp` and
  `existsUnique_branch_zero_of_sin_asymp`.
* `Papers.arxiv_2204_09306.exists_abs_besselLImag_sub_le`,
  `Papers.arxiv_2204_09306.exists_abs_besselKImagConn_sub_le`,
  `Papers.arxiv_2204_09306.exists_abs_besselKImag_sub_le`,
  `Papers.arxiv_2204_09306.exists_abs_cosh_mul_besselFImag_sub_le`,
  `Papers.arxiv_2204_09306.exists_abs_sinh_mul_besselGImag_sub_le`: un-normalized Section 2–3
  real asymptotic expansions.

## Source correspondence

* `main.tex` (`arXiv:2204.09306v1`):
  - Section 2: `exists_besselLNorm_asymp_bounds`,
    `exists_besselKNorm_asymp_bounds`, `exists_abs_besselLImag_sub_le`,
    `exists_abs_besselKImagConn_sub_le`, `exists_abs_besselKImag_sub_le`.
  - Section 3 (lines 267 and 270): `exists_besselFNorm_asymp_bounds`,
    `exists_neg_besselGNorm_asymp_bounds`, `exists_abs_cosh_mul_besselFImag_sub_le`,
    `exists_abs_sinh_mul_besselGImag_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09306

/-! ### Normalized real functions and zero characterizations -/

/-- Normalized companion modified Bessel function
`(sinh (π ν) / π) * (√(2πν) / e^{πν/2}) L_{iν}(x)`. -/
def besselLNorm (x ν : ℝ) : ℝ :=
  (Real.sinh (Real.pi * ν) / Real.pi) *
    (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselLImag ν x

/-- Definitional unfolding of `besselLNorm`. -/
theorem besselLNorm_def (x ν : ℝ) :
    besselLNorm x ν =
      (Real.sinh (Real.pi * ν) / Real.pi) *
        (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselLImag ν x := by
  rfl

/-- Normalized Macdonald function `(sinh (π ν) / π) * (√(2πν) / e^{πν/2}) K_{iν}(x)`. -/
def besselKNorm (x ν : ℝ) : ℝ :=
  (Real.sinh (Real.pi * ν) / Real.pi) *
    (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselKImagConn ν x

/-- Definitional unfolding of `besselKNorm`. -/
theorem besselKNorm_def (x ν : ℝ) :
    besselKNorm x ν =
      (Real.sinh (Real.pi * ν) / Real.pi) *
        (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselKImagConn ν x := by
  rfl

/-- Normalized ordinary Bessel combination `cosh (π ν / 2) * (√(2πν) / e^{πν/2}) F_{iν}(x)`. -/
def besselFNorm (x ν : ℝ) : ℝ :=
  Real.cosh (Real.pi * ν / 2) *
    (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselFImag ν x

/-- Definitional unfolding of `besselFNorm`. -/
theorem besselFNorm_def (x ν : ℝ) :
    besselFNorm x ν =
      Real.cosh (Real.pi * ν / 2) *
        (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselFImag ν x := by
  rfl

/-- Normalized ordinary Bessel combination `sinh (π ν / 2) * (√(2πν) / e^{πν/2}) G_{iν}(x)`. -/
def besselGNorm (x ν : ℝ) : ℝ :=
  Real.sinh (Real.pi * ν / 2) *
    (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselGImag ν x

/-- Definitional unfolding of `besselGNorm`. -/
theorem besselGNorm_def (x ν : ℝ) :
    besselGNorm x ν =
      Real.sinh (Real.pi * ν / 2) *
        (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * besselGImag ν x := by
  rfl

/-- Real-part representation of `besselLNorm x ν` for `0 ≤ x`. -/
theorem besselLNorm_eq {x ν : ℝ} (hx : 0 ≤ x) :
    besselLNorm x ν =
      (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) *
        (Complex.besselI (Complex.I * ν) x).re := by
  rw [besselLNorm_def, besselLImag_eq_re_div ν hx]
  by_cases hν : ν = 0
  · subst hν; simp
  · have hs : Real.sinh (Real.pi * ν) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)
    field_simp [hs, Real.pi_ne_zero]

/-- Imaginary-part representation of `besselKNorm x ν` for `0 ≤ x`. -/
theorem besselKNorm_eq {x ν : ℝ} (hx : 0 ≤ x) :
    besselKNorm x ν =
      -((Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) *
        (Complex.besselI (Complex.I * ν) x).im) := by
  rw [besselKNorm_def, besselKImagConn_eq_neg_im_div ν hx]
  by_cases hν : ν = 0
  · subst hν; simp
  · have hs : Real.sinh (Real.pi * ν) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hν)
    field_simp [hs, Real.pi_ne_zero]

/-- Integral representation of `besselKNorm x ν` via `Real.besselKImag` for `ν ≠ 0` and `0 < x`. -/
theorem besselKNorm_eq_besselKImag {x ν : ℝ} (hν : ν ≠ 0) (hx : 0 < x) :
    besselKNorm x ν =
      (Real.sinh (Real.pi * ν) / Real.pi) *
        (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * Real.besselKImag ν x := by
  rw [besselKNorm_def, besselKImagConn_eq_besselKImag hν hx]

/-- Real-part representation of `besselFNorm x ν` for `0 ≤ x`. -/
theorem besselFNorm_eq {x ν : ℝ} (hx : 0 ≤ x) :
    besselFNorm x ν =
      (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) *
        (Complex.besselJ (Complex.I * ν) x).re := by
  rw [besselFNorm_def, besselFImag_eq_re_div ν hx]
  field_simp [(Real.cosh_pos (Real.pi * ν / 2)).ne']

/-- Imaginary-part representation of `besselGNorm x ν` for `0 ≤ x`. -/
theorem besselGNorm_eq {x ν : ℝ} (hx : 0 ≤ x) :
    besselGNorm x ν =
      (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) *
        (Complex.besselJ (Complex.I * ν) x).im := by
  rw [besselGNorm_def, besselGImag_eq_im_div ν hx]
  by_cases hν : ν = 0
  · subst hν; simp
  · have hs : Real.sinh (Real.pi * ν / 2) ≠ 0 :=
      Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_ne_zero hν) two_ne_zero)
    field_simp [hs]

private lemma normFactor_pos {ν : ℝ} (hν : 0 < ν) :
    0 < Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2) :=
  div_pos (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hν)) (Real.exp_pos _)

/-- Zero equivalence between `besselLNorm x ν` and `besselLImag ν x` for `0 < ν`. -/
theorem besselLNorm_eq_zero_iff {x ν : ℝ} (hν : 0 < ν) :
    besselLNorm x ν = 0 ↔ besselLImag ν x = 0 := by
  have hs : Real.sinh (Real.pi * ν) / Real.pi ≠ 0 :=
    (div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hν)) Real.pi_pos).ne'
  rw [besselLNorm_def]
  simp [hs, (normFactor_pos hν).ne']

/-- Zero equivalence between `besselLNorm x ν` and `(besselI (I * ν) x).re` for `0 < ν` and
`0 ≤ x`. -/
theorem besselLNorm_eq_zero_iff_re {x ν : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    besselLNorm x ν = 0 ↔ (Complex.besselI (Complex.I * ν) x).re = 0 :=
  (besselLNorm_eq_zero_iff hν).trans (besselLImag_eq_zero_iff hν.ne' hx)

/-- Zero equivalence between `besselKNorm x ν` and `besselKImagConn ν x` for `0 < ν`. -/
theorem besselKNorm_eq_zero_iff_conn {x ν : ℝ} (hν : 0 < ν) :
    besselKNorm x ν = 0 ↔ besselKImagConn ν x = 0 := by
  have hs : Real.sinh (Real.pi * ν) / Real.pi ≠ 0 :=
    (div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hν)) Real.pi_pos).ne'
  rw [besselKNorm_def]
  simp [hs, (normFactor_pos hν).ne']

/-- Zero equivalence between `besselKNorm x ν` and `Real.besselKImag ν x` for `0 < ν` and
`0 < x`. -/
theorem besselKNorm_eq_zero_iff {x ν : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    besselKNorm x ν = 0 ↔ Real.besselKImag ν x = 0 := by
  rw [besselKNorm_eq_zero_iff_conn hν, besselKImagConn_eq_besselKImag hν.ne' hx]

/-- Zero equivalence between `besselKNorm x ν` and `(besselI (I * ν) x).im` for `0 < ν` and
`0 ≤ x`. -/
theorem besselKNorm_eq_zero_iff_im {x ν : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    besselKNorm x ν = 0 ↔ (Complex.besselI (Complex.I * ν) x).im = 0 :=
  (besselKNorm_eq_zero_iff_conn hν).trans (besselKImagConn_eq_zero_iff hν.ne' hx)

/-- Zero equivalence between `Real.besselKImag ν x` and `(besselI (I * ν) x).im` for `ν ≠ 0` and
`0 < x`. -/
theorem besselKImag_eq_zero_iff {ν x : ℝ} (hν : ν ≠ 0) (hx : 0 < x) :
    Real.besselKImag ν x = 0 ↔ (Complex.besselI (Complex.I * ν) x).im = 0 := by
  rw [← besselKImagConn_eq_besselKImag hν hx, besselKImagConn_eq_zero_iff hν hx.le]

/-- Zero equivalence between `besselFNorm x ν` and `besselFImag ν x` for `0 < ν`. -/
theorem besselFNorm_eq_zero_iff {x ν : ℝ} (hν : 0 < ν) :
    besselFNorm x ν = 0 ↔ besselFImag ν x = 0 := by
  rw [besselFNorm_def]
  simp [(Real.cosh_pos (Real.pi * ν / 2)).ne', (normFactor_pos hν).ne']

/-- Zero equivalence between `besselFNorm x ν` and `(besselJ (I * ν) x).re` for `0 < ν` and
`0 ≤ x`. -/
theorem besselFNorm_eq_zero_iff_re {x ν : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    besselFNorm x ν = 0 ↔ (Complex.besselJ (Complex.I * ν) x).re = 0 :=
  (besselFNorm_eq_zero_iff hν).trans (besselFImag_eq_zero_iff hx)

/-- Zero equivalence between `besselGNorm x ν` and `besselGImag ν x` for `0 < ν`. -/
theorem besselGNorm_eq_zero_iff {x ν : ℝ} (hν : 0 < ν) :
    besselGNorm x ν = 0 ↔ besselGImag ν x = 0 := by
  have hs : Real.sinh (Real.pi * ν / 2) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (div_pos (mul_pos Real.pi_pos hν) two_pos)).ne'
  rw [besselGNorm_def]
  simp [hs, (normFactor_pos hν).ne']

/-- Zero equivalence between `-besselGNorm x ν` and `besselGImag ν x` for `0 < ν`. -/
theorem neg_besselGNorm_eq_zero_iff {x ν : ℝ} (hν : 0 < ν) :
    -besselGNorm x ν = 0 ↔ besselGImag ν x = 0 := by
  rw [neg_eq_zero, besselGNorm_eq_zero_iff hν]

/-- Zero equivalence between `besselGNorm x ν` and `(besselJ (I * ν) x).im` for `0 < ν` and
`0 ≤ x`. -/
theorem besselGNorm_eq_zero_iff_im {x ν : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    besselGNorm x ν = 0 ↔ (Complex.besselJ (Complex.I * ν) x).im = 0 :=
  (besselGNorm_eq_zero_iff hν).trans (besselGImag_eq_zero_iff hν.ne' hx)

/-! ### Cauchy derivative estimates and Section 2–3 real asymptotic expansions -/

private lemma besselAsympSum_six_I_mul (u : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    besselAsympSum u 6 (Complex.I * (ν : ℂ)) =
      (evenSeriesPoly (besselAsympCoeff · u) ν : ℂ) -
        Complex.I * (oddSeriesPoly (besselAsympCoeff · u) ν : ℂ) := by
  rw [besselAsympSum_def, evenSeriesPoly_def, oddSeriesPoly_def]
  iterate 6 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_one, besselAsympCoeff_zero]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hI2]; ring
  have hI5 : Complex.I ^ 5 = Complex.I := by rw [pow_succ, hI4]; ring
  have hI6 : Complex.I ^ 6 = -1 := by rw [pow_succ, hI5, Complex.I_mul_I]
  simp only [pow_zero, pow_one, mul_pow, hI2, hI3, hI4, hI5, hI6]
  simp only [div_eq_mul_inv, mul_inv, inv_neg, Complex.inv_I]
  push_cast
  field_simp [hν]
  ring

private lemma exp_neg_I_mul_besselAsympSum (u ν x : ℝ) (hν : ν ≠ 0) :
    Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * besselAsympSum u 6 (Complex.I * (ν : ℂ)) =
      ((Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν -
          Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν : ℝ) : ℂ) -
        Complex.I *
          ((Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν +
            Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν : ℝ) : ℂ) := by
  have hexp : Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) =
      (Real.cos (phaseFn ν x) : ℂ) - Complex.I * (Real.sin (phaseFn ν x) : ℂ) := by
    rw [show -Complex.I * (phaseFn ν x : ℂ) = ((-phaseFn ν x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp, besselAsympSum_six_I_mul u hν]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc ((Real.cos (phaseFn ν x) : ℂ) - Complex.I * (Real.sin (phaseFn ν x) : ℂ)) *
        ((evenSeriesPoly (besselAsympCoeff · u) ν : ℂ) -
          Complex.I * (oddSeriesPoly (besselAsympCoeff · u) ν : ℂ))
      = (Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν : ℂ) +
          (Complex.I * Complex.I) *
            (Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν : ℂ) -
          Complex.I * (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν +
            Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν : ℂ) := by
        push_cast; ring
    _ = _ := by rw [hI2]; push_cast; ring

private lemma neg_I_mul_deriv_exp_neg_I (Φ Φ' : ℝ) :
    -Complex.I * (Φ' : ℂ) * Complex.exp (-Complex.I * (Φ : ℂ)) =
      ((-Real.sin Φ * Φ' : ℝ) : ℂ) - Complex.I * ((Real.cos Φ * Φ' : ℝ) : ℂ) := by
  have hexp : Complex.exp (-Complex.I * (Φ : ℂ)) =
      (Real.cos Φ : ℂ) - Complex.I * (Real.sin Φ : ℂ) := by
    rw [show -Complex.I * (Φ : ℂ) = ((-Φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  rw [hexp]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc -Complex.I * (Φ' : ℂ) * ((Real.cos Φ : ℂ) - Complex.I * (Real.sin Φ : ℂ))
      = (Complex.I * Complex.I) * ((Real.sin Φ : ℂ) * (Φ' : ℂ)) -
          Complex.I * ((Real.cos Φ : ℂ) * (Φ' : ℂ)) := by ring
    _ = _ := by rw [hI2]; push_cast; ring

private lemma hasDerivAt_besselAsympSum_I_mul (u : ℝ) {ν : ℝ} (hν : ν ≠ 0) :
    HasDerivAt (fun μ : ℂ ↦ besselAsympSum u 6 (Complex.I * μ))
      (∑ k ∈ Finset.range 7,
        -(k : ℂ) * ((besselAsympCoeff k u : ℂ) / Complex.I ^ k) / (ν : ℂ) ^ (k + 1))
      (ν : ℂ) := by
  have hνc : (ν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hν
  have heq : (fun μ : ℂ ↦ besselAsympSum u 6 (Complex.I * μ)) = fun μ : ℂ ↦
      ∑ k ∈ Finset.range 7,
        ((besselAsympCoeff k u : ℂ) / Complex.I ^ k) * (μ ^ k)⁻¹ := by
    ext μ
    rw [besselAsympSum_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, div_eq_mul_inv, mul_inv]; ring
  rw [heq]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hpow : HasDerivAt (fun μ : ℂ ↦ (μ ^ k)⁻¹)
      (-((k : ℂ) * (ν : ℂ) ^ (k - 1)) / ((ν : ℂ) ^ k) ^ 2) (ν : ℂ) :=
    (hasDerivAt_pow k (ν : ℂ)).inv (pow_ne_zero k hνc)
  refine (hpow.const_mul ((besselAsympCoeff k u : ℂ) / Complex.I ^ k)).congr_deriv ?_
  rcases k with _ | k
  · simp
  · have hpk : (ν : ℂ) ^ k * (ν : ℂ) ^ (k + 1 + 1) = ((ν : ℂ) ^ (k + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]; congr 1; omega
    simp only [Nat.succ_sub_one]
    have hpow2 : ((ν : ℂ) ^ (k + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero (k + 1) hνc)
    have hpowk2 : (ν : ℂ) ^ (k + 1 + 1) ≠ 0 := pow_ne_zero _ hνc
    field_simp [hνc, Complex.I_ne_zero]
    rw [← hpk]; ring

private lemma norm_deriv_err_asymp_le {q err : ℂ → ℂ} {u R₀ C₀ ν : ℝ}
    (hC₀ : 0 ≤ C₀) (hbd : ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
      ‖q μ - besselAsympSum u 6 (Complex.I * μ)‖ ≤ C₀ / ‖μ‖ ^ 7)
    (herr_eq : err = fun μ ↦ q μ - besselAsympSum u 6 (Complex.I * μ))
    (herr_diff : DifferentiableOn ℂ err {μ : ℂ | 0 < μ.re})
    (hν_pos : 0 < ν) (hν_2R₀ : 2 * R₀ ≤ ν) :
    ‖err (ν : ℂ)‖ ≤ C₀ / ν ^ 7 ∧ ‖deriv err (ν : ℂ)‖ ≤ 512 * C₀ / ν ^ 8 := by
  subst herr_eq
  have hν_norm : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_of_nonneg hν_pos.le]
  have hν_re : 0 < (ν : ℂ).re := by simpa using hν_pos
  have hν_im : |(ν : ℂ).im| ≤ (ν : ℂ).re / 2 := by
    simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re]
    exact div_nonneg hν_pos.le zero_le_two
  have herr_ν : ‖q (ν : ℂ) - besselAsympSum u 6 (Complex.I * (ν : ℂ))‖ ≤ C₀ / ν ^ 7 := by
    simpa only [hν_norm] using hbd (ν : ℂ) (by linarith) hν_re hν_im
  let S : Set ℂ := {μ : ℂ | 0 < μ.re}
  have hcb_sub : Metric.closedBall (ν : ℂ) (ν / 4) ⊆ S := fun μ hμ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hμ
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm _).trans hμ)).1
    simp only [Complex.sub_re, Complex.ofReal_re] at hre_diff
    change 0 < μ.re; linarith
  have hcb_sector : ∀ μ ∈ Metric.closedBall (ν : ℂ) (ν / 4),
      R₀ ≤ ‖μ‖ ∧ 0 < μ.re ∧ |μ.im| ≤ μ.re / 2 ∧ ν / 2 ≤ ‖μ‖ := fun μ hμ ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hμ
    have hre_diff := (abs_le.mp ((Complex.abs_re_le_norm _).trans hμ)).1
    have him_diff := (Complex.abs_im_le_norm (μ - (ν : ℂ))).trans hμ
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
      sub_zero] at hre_diff him_diff
    have hμ_re : (3 / 4 : ℝ) * ν ≤ μ.re := by linarith
    have hμ_norm : ν / 2 ≤ ‖μ‖ := by
      have h1 := norm_add_le μ ((ν : ℂ) - μ)
      rw [add_sub_cancel, hν_norm, norm_sub_rev] at h1
      linarith
    exact ⟨by linarith, by linarith, by linarith, hμ_norm⟩
  have hdiffCont : DiffContOnCl ℂ (fun μ ↦ q μ - besselAsympSum u 6 (Complex.I * μ))
      (Metric.ball (ν : ℂ) (ν / 4)) :=
    ⟨herr_diff.mono (Metric.ball_subset_closedBall.trans hcb_sub),
      herr_diff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hcb_sub)⟩
  have hsphere : ∀ μ ∈ Metric.sphere (ν : ℂ) (ν / 4),
      ‖q μ - besselAsympSum u 6 (Complex.I * μ)‖ ≤ 128 * C₀ / ν ^ 7 := fun μ hμ ↦ by
    obtain ⟨hRμ, hreμ, himμ, hnormμ⟩ := hcb_sector μ (Metric.sphere_subset_closedBall hμ)
    calc ‖q μ - besselAsympSum u 6 (Complex.I * μ)‖ ≤ C₀ / ‖μ‖ ^ 7 := hbd μ hRμ hreμ himμ
      _ ≤ C₀ / (ν / 2) ^ 7 := div_le_div_of_nonneg_left hC₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) hnormμ 7)
      _ = 128 * C₀ / ν ^ 7 := by rw [div_pow]; ring
  exact ⟨herr_ν, (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < ν / 4)
    hdiffCont hsphere).trans_eq (by ring)⟩

private lemma norm_q_sub_one_and_deriv_le {B : ℂ → ℂ} {x u R₀ C₀ ν : ℝ} (hx : 0 < x)
    (hC₀ : 0 ≤ C₀) (hB_diff : Differentiable ℂ B)
    (hbd : ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re → |μ.im| ≤ μ.re / 2 →
      ‖B μ / besselPrefactor μ x - besselAsympSum u 6 (Complex.I * μ)‖ ≤ C₀ / ‖μ‖ ^ 7)
    (hν2 : 2 ≤ ν) (hν_2R₀ : 2 * R₀ ≤ ν)
    (hν_M₁ : 8 * (C₀ + ∑ k ∈ Finset.Icc 1 6, |besselAsympCoeff k u|) ≤ ν)
    (hν_M₂ : 8 * (512 * C₀ + ∑ k ∈ Finset.range 7, (k : ℝ) * |besselAsympCoeff k u|) ≤ ν) :
    let q : ℂ → ℂ := fun μ ↦ B μ / besselPrefactor μ x
    DifferentiableAt ℂ q (ν : ℂ) ∧
    ‖q (ν : ℂ) - besselAsympSum u 6 (Complex.I * (ν : ℂ))‖ ≤ C₀ / ν ^ 7 ∧
    ‖q (ν : ℂ) - 1‖ ≤ 1 / 8 ∧ ‖deriv q (ν : ℂ)‖ ≤ 1 / 8 := by
  let q : ℂ → ℂ := fun μ ↦ B μ / besselPrefactor μ x
  let err : ℂ → ℂ := fun μ ↦ q μ - besselAsympSum u 6 (Complex.I * μ)
  let S : Set ℂ := {μ : ℂ | 0 < μ.re}
  have hS_open : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hq_diff : DifferentiableOn ℂ q S :=
    hB_diff.differentiableOn.div (differentiableOn_besselPrefactor hx)
      fun _ _ ↦ besselPrefactor_ne_zero
  have hsum_diff : DifferentiableOn ℂ (fun μ : ℂ ↦ besselAsympSum u 6 (Complex.I * μ)) S := by
    intro μ hμ
    have hμ0 : μ ≠ 0 := fun h ↦ by
      have h0 : (0 : ℂ) ∈ S := h ▸ hμ
      simp [S] at h0
    have hs0 : Complex.I * μ ≠ 0 := mul_ne_zero Complex.I_ne_zero hμ0
    have hsum_eq : (fun z : ℂ ↦ besselAsympSum u 6 (Complex.I * z)) = fun z : ℂ ↦
        ∑ k ∈ Finset.range 7, (besselAsympCoeff k u : ℂ) / (Complex.I * z) ^ k :=
      funext fun z ↦ besselAsympSum_def u 6 (Complex.I * z)
    rw [hsum_eq]
    refine (DifferentiableAt.fun_sum fun k _ ↦ ?_).differentiableWithinAt
    exact (differentiableAt_const _).div
      (((differentiableAt_id (𝕜 := ℂ)).const_mul Complex.I).pow k) (pow_ne_zero k hs0)
  have herr_diff : DifferentiableOn ℂ err S := hq_diff.sub hsum_diff
  have hν_pos : 0 < ν := by linarith
  have hν_norm : ‖(ν : ℂ)‖ = ν := by rw [Complex.norm_real, Real.norm_of_nonneg hν_pos.le]
  have hν_mem : (ν : ℂ) ∈ S := by simpa [S] using hν_pos
  have hq_at : DifferentiableAt ℂ q (ν : ℂ) := hq_diff.differentiableAt (hS_open.mem_nhds hν_mem)
  have herr_at : DifferentiableAt ℂ err (ν : ℂ) :=
    herr_diff.differentiableAt (hS_open.mem_nhds hν_mem)
  have hsum_at : DifferentiableAt ℂ (fun μ : ℂ ↦ besselAsympSum u 6 (Complex.I * μ)) (ν : ℂ) :=
    hsum_diff.differentiableAt (hS_open.mem_nhds hν_mem)
  obtain ⟨herr_ν, hderiv_err⟩ :=
    norm_deriv_err_asymp_le hC₀ hbd rfl herr_diff hν_pos hν_2R₀
  let M_a : ℝ := ∑ k ∈ Finset.Icc 1 6, |besselAsympCoeff k u|
  let M_d : ℝ := ∑ k ∈ Finset.range 7, (k : ℝ) * |besselAsympCoeff k u|
  have hderiv_sum : ‖deriv (fun μ : ℂ ↦ besselAsympSum u 6 (Complex.I * μ)) (ν : ℂ)‖ ≤
      M_d / ν ^ 2 := by
    rw [(hasDerivAt_besselAsympSum_I_mul u hν_pos.ne').deriv]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range 7, ‖-(k : ℂ) * ((besselAsympCoeff k u : ℂ) / Complex.I ^ k) /
            (ν : ℂ) ^ (k + 1)‖
        ≤ ∑ k ∈ Finset.range 7, (k : ℝ) * |besselAsympCoeff k u| / ν ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [norm_div, norm_mul, norm_neg, Complex.norm_natCast, norm_div, Complex.norm_real,
            Real.norm_eq_abs, norm_pow, Complex.norm_I, one_pow, div_one, norm_pow, hν_norm]
          rcases k with _ | k
          · simp
          · refine (div_le_div_of_nonneg_right le_rfl (by positivity)).trans ?_
            exact div_le_div_of_nonneg_left (by positivity) (by positivity)
              (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ ν) (by omega))
      _ = M_d / ν ^ 2 := (Finset.sum_div _ _ _).symm
  have hderiv_q : ‖deriv q (ν : ℂ)‖ ≤ 1 / 8 := by
    have hq_eq : deriv q (ν : ℂ) =
        deriv err (ν : ℂ) + deriv (fun μ : ℂ ↦ besselAsympSum u 6 (Complex.I * μ)) (ν : ℂ) := by
      have hadd := herr_at.hasDerivAt.fun_add hsum_at.hasDerivAt
      have heq_fun : (fun μ ↦ err μ + besselAsympSum u 6 (Complex.I * μ)) = q :=
        funext fun μ ↦ sub_add_cancel _ _
      rw [heq_fun] at hadd; exact hadd.deriv
    have hν1 : 1 ≤ ν := by linarith
    have h1 : 512 * C₀ / ν ^ 8 ≤ 512 * C₀ / ν :=
      div_le_div_of_nonneg_left (by positivity) hν_pos (le_self_pow₀ hν1 (by norm_num))
    have h2 : M_d / ν ^ 2 ≤ M_d / ν :=
      div_le_div_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ by positivity) hν_pos
        (le_self_pow₀ hν1 (by norm_num))
    calc ‖deriv q (ν : ℂ)‖
        ≤ ‖deriv err (ν : ℂ)‖ +
            ‖deriv (fun μ : ℂ ↦ besselAsympSum u 6 (Complex.I * μ)) (ν : ℂ)‖ := by
          rw [hq_eq]; exact norm_add_le _ _
      _ ≤ 512 * C₀ / ν ^ 8 + M_d / ν ^ 2 := add_le_add hderiv_err hderiv_sum
      _ ≤ (512 * C₀ + M_d) / ν := by rw [add_div]; linarith
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ hν_pos (by norm_num)]; linarith
  have hq_sub_one : ‖q (ν : ℂ) - 1‖ ≤ 1 / 8 := by
    have hasymp_sub : ‖besselAsympSum u 6 (Complex.I * (ν : ℂ)) - 1‖ ≤ M_a / ν := by
      rw [besselAsympSum_def, ← Nat.Ico_zero_eq_range,
        Finset.sum_eq_sum_Ico_succ_bot (by norm_num : 0 < 7), pow_zero, besselAsympCoeff_zero,
        Complex.ofReal_one, div_one, add_sub_cancel_left]
      have hIco : Finset.Ico 1 7 = Finset.Icc 1 6 := by decide
      rw [hIco]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k ∈ Finset.Icc 1 6, ‖(besselAsympCoeff k u : ℂ) / (Complex.I * (ν : ℂ)) ^ k‖
          ≤ ∑ k ∈ Finset.Icc 1 6, |besselAsympCoeff k u| / ν := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            rw [norm_div, Complex.norm_real, Real.norm_eq_abs, norm_pow, norm_mul, Complex.norm_I,
              one_mul, hν_norm]
            exact div_le_div_of_nonneg_left (abs_nonneg _) hν_pos
              (le_self_pow₀ (by linarith) (by omega : k ≠ 0))
        _ = M_a / ν := (Finset.sum_div _ _ _).symm
    have hC₀_div : C₀ / ν ^ 7 ≤ C₀ / ν :=
      div_le_div_of_nonneg_left hC₀ hν_pos (le_self_pow₀ (by linarith) (by norm_num))
    calc ‖q (ν : ℂ) - 1‖
        = ‖err (ν : ℂ) + (besselAsympSum u 6 (Complex.I * (ν : ℂ)) - 1)‖ := by
          dsimp only [err]; ring_nf
      _ ≤ ‖err (ν : ℂ)‖ + ‖besselAsympSum u 6 (Complex.I * (ν : ℂ)) - 1‖ := norm_add_le _ _
      _ ≤ C₀ / ν ^ 7 + M_a / ν := add_le_add herr_ν hasymp_sub
      _ ≤ (C₀ + M_a) / ν := by rw [add_div]; linarith
      _ ≤ 1 / 8 := by rw [div_le_div_iff₀ hν_pos (by norm_num)]; linarith
  exact ⟨hq_at, herr_ν, hq_sub_one, hderiv_q⟩

private lemma exists_complex_asymp_and_deriv {B : ℂ → ℂ} {x u : ℝ} (hx : 0 < x)
    (hB_diff : Differentiable ℂ B)
    (hB_asymp : ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re →
      |μ.im| ≤ μ.re / 2 →
      ‖B μ / besselPrefactor μ x - besselAsympSum u 6 (Complex.I * μ)‖ ≤ C / ‖μ‖ ^ 7) :
    ∃ R₁ ≥ max 2 (x / 2 + 1), ∃ C₀ ≥ (0 : ℝ),
      let q : ℂ → ℂ := fun μ ↦ B μ / besselPrefactor μ x
      let g : ℝ → ℂ := fun ν ↦ Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * q (ν : ℂ)
      ∃ g' : ℝ → ℂ, ∀ ν : ℝ, R₁ ≤ ν →
        HasDerivAt g (g' ν) ν ∧
        ‖g ν - Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) *
            besselAsympSum u 6 (Complex.I * (ν : ℂ))‖ ≤ C₀ / ν ^ 7 ∧
        ‖g' ν - (-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (phaseFn ν x : ℂ)))‖ ≤
          (1 / 4) * (1 + Real.log (phaseParam x * ν)) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := hB_asymp
  let q : ℂ → ℂ := fun μ ↦ B μ / besselPrefactor μ x
  let M₁ : ℝ := C₀ + ∑ k ∈ Finset.Icc 1 6, |besselAsympCoeff k u|
  let M₂ : ℝ := 512 * C₀ + ∑ k ∈ Finset.range 7, (k : ℝ) * |besselAsympCoeff k u|
  let R₁ : ℝ :=
    max (max 2 (x / 2 + 1)) (max (2 * R₀) (max (phaseParam x)⁻¹ (max (8 * M₁) (8 * M₂))))
  have hR₁_base : max 2 (x / 2 + 1) ≤ R₁ := le_max_left _ _
  have hR₁_rest : max (2 * R₀) (max (phaseParam x)⁻¹ (max (8 * M₁) (8 * M₂))) ≤ R₁ :=
    le_max_right _ _
  refine ⟨R₁, hR₁_base, C₀, hC₀, ?_⟩
  let g : ℝ → ℂ := fun ν ↦ Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * q (ν : ℂ)
  let g' : ℝ → ℂ := fun ν ↦
    (-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) * q (ν : ℂ) +
      Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * deriv q (ν : ℂ)
  refine ⟨g', fun ν hν ↦ ?_⟩
  have hν_2 : 2 ≤ ν := ((le_max_left 2 (x / 2 + 1)).trans hR₁_base).trans hν
  have hν_pos : 0 < ν := by linarith
  have hν_2R₀ : 2 * R₀ ≤ ν := (le_max_left _ _).trans (hR₁_rest.trans hν)
  have hν_lam : (phaseParam x)⁻¹ ≤ ν :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (hR₁_rest.trans hν))
  have hν_M₁ : 8 * M₁ ≤ ν := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (hR₁_rest.trans hν)))
  have hν_M₂ : 8 * M₂ ≤ ν := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (hR₁_rest.trans hν)))
  obtain ⟨hq_at, herr_ν, hq_sub_one, hderiv_q⟩ :=
    norm_q_sub_one_and_deriv_le hx hC₀ hB_diff hbd hν_2 hν_2R₀ hν_M₁ hν_M₂
  have hg_deriv : HasDerivAt g (g' ν) ν := by
    have hph : HasDerivAt (fun t : ℝ ↦ (phaseFn t x : ℂ))
        ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) ν :=
      (hasDerivAt_phaseFn hx hν_pos).ofReal_comp
    have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (phaseFn t x : ℂ)))
        (-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) ν :=
      ((hph.const_mul (-Complex.I)).cexp).congr_deriv (by ring)
    exact hexp.mul hq_at.hasDerivAt.comp_ofReal
  have hexp_norm : ‖Complex.exp (-Complex.I * (phaseFn ν x : ℂ))‖ = 1 := by
    rw [show -Complex.I * (phaseFn ν x : ℂ) = ((-phaseFn ν x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hval_bd : ‖g ν - Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) *
      besselAsympSum u 6 (Complex.I * (ν : ℂ))‖ ≤ C₀ / ν ^ 7 := by
    rw [show g ν - Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) *
        besselAsympSum u 6 (Complex.I * (ν : ℂ)) =
      Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) *
        (q (ν : ℂ) - besselAsympSum u 6 (Complex.I * (ν : ℂ))) by dsimp only [g]; ring,
      norm_mul, hexp_norm, one_mul]
    exact herr_ν
  have hlog_ge : 1 ≤ 1 + Real.log (phaseParam x * ν) := by
    have h1 : 1 ≤ phaseParam x * ν := by rwa [← div_le_iff₀' (phaseParam_pos hx), one_div]
    linarith [Real.log_nonneg h1]
  have hdiff_id :
      g' ν - (-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) =
        (-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) * (q (ν : ℂ) - 1) +
          Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * deriv q (ν : ℂ) := by
    dsimp only [g']; ring
  have hL_norm : ‖-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (phaseFn ν x : ℂ))‖ = 1 + Real.log (phaseParam x * ν) := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, hexp_norm, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hnorm_t1 :
      ‖(-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) * (q (ν : ℂ) - 1)‖ =
        (1 + Real.log (phaseParam x * ν)) * ‖q (ν : ℂ) - 1‖ := by
    rw [norm_mul, hL_norm]
  have hnorm_t2 : ‖Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * deriv q (ν : ℂ)‖ =
      ‖deriv q (ν : ℂ)‖ := by
    rw [norm_mul, hexp_norm, one_mul]
  refine ⟨hg_deriv, hval_bd, ?_⟩
  rw [hdiff_id]
  calc ‖(-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) * (q (ν : ℂ) - 1) +
          Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * deriv q (ν : ℂ)‖
      ≤ (1 + Real.log (phaseParam x * ν)) * ‖q (ν : ℂ) - 1‖ + ‖deriv q (ν : ℂ)‖ := by
        simpa only [hnorm_t1, hnorm_t2] using norm_add_le
          ((-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) * (q (ν : ℂ) - 1))
          (Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * deriv q (ν : ℂ))
    _ ≤ (1 + Real.log (phaseParam x * ν)) * (1 / 8) + (1 / 8) := by gcongr
    _ ≤ (1 / 4) * (1 + Real.log (phaseParam x * ν)) := by linarith

private lemma exists_branch_asymp_bounds {x u : ℝ} {B : ℂ → ℂ} {f : ℝ → ℝ} (useCos : Bool)
    (hx : 0 < x) (hB_diff : Differentiable ℂ B)
    (hB_asymp : ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ μ : ℂ, R₀ ≤ ‖μ‖ → 0 < μ.re →
      |μ.im| ≤ μ.re / 2 →
      ‖B μ / besselPrefactor μ x - besselAsympSum u 6 (Complex.I * μ)‖ ≤ C / ‖μ‖ ^ 7)
    (hf_eq : ∀ ν : ℝ, 0 < ν →
      let z :=
        Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * (B (ν : ℂ) / besselPrefactor (ν : ℂ) x)
      f ν = if useCos then z.re else -z.im) :
    ∃ R₀ ≥ max 2 (x / 2 + 1), ∃ C₀ ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      HasDerivAt f (deriv f ν) ν ∧
      (if useCos then
          |f ν - (Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν -
            Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν)|
        else
          |f ν - (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν +
            Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν)|) ≤ C₀ / ν ^ 7 ∧
      |deriv f ν - ((if useCos then -Real.sin (phaseFn ν x) else Real.cos (phaseFn ν x)) *
          (1 + Real.log (phaseParam x * ν)))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν)) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, g', hg⟩ := exists_complex_asymp_and_deriv hx hB_diff hB_asymp
  refine ⟨R₀, hR₀, C₀, hC₀, fun ν hν ↦ ?_⟩
  obtain ⟨hg_deriv, hval_bd, hder_bd⟩ := hg ν hν
  have hν_pos : 0 < ν := by
    have h2 : (2 : ℝ) ≤ R₀ := (le_max_left _ _).trans hR₀
    linarith
  let L : ℂ →L[ℝ] ℝ := if useCos then Complex.reCLM else -Complex.imCLM
  have hev : f =ᶠ[𝓝 ν] fun t : ℝ ↦
      L (Complex.exp (-Complex.I * (phaseFn t x : ℂ)) *
        (B (t : ℂ) / besselPrefactor (t : ℂ) x)) := by
    filter_upwards [eventually_gt_nhds hν_pos] with t ht
    have hL : L (Complex.exp (-Complex.I * (phaseFn t x : ℂ)) *
        (B (t : ℂ) / besselPrefactor (t : ℂ) x)) =
        if useCos then
          (Complex.exp (-Complex.I * (phaseFn t x : ℂ)) *
            (B (t : ℂ) / besselPrefactor (t : ℂ) x)).re
        else
          -(Complex.exp (-Complex.I * (phaseFn t x : ℂ)) *
            (B (t : ℂ) / besselPrefactor (t : ℂ) x)).im := by
      cases useCos <;> simp [L]
    rw [hL, hf_eq t ht]
  have hf_deriv : HasDerivAt f (L (g' ν)) ν :=
    (L.hasFDerivAt.comp_hasDerivAt ν hg_deriv).congr_of_eventuallyEq hev
  have hL_norm : ∀ z : ℂ, |L z| ≤ ‖z‖ := fun z ↦ by
    cases useCos
    · simpa [L] using Complex.abs_im_le_norm z
    · simpa [L] using Complex.abs_re_le_norm z
  have hL_val : L (Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) *
      (B (ν : ℂ) / besselPrefactor (ν : ℂ) x)) = f ν := by
    have h := hf_eq ν hν_pos
    cases useCos <;> simpa [L] using h.symm
  have hL_asymp := exp_neg_I_mul_besselAsympSum u ν x hν_pos.ne'
  have hL_der := neg_I_mul_deriv_exp_neg_I (phaseFn ν x) (1 + Real.log (phaseParam x * ν))
  refine ⟨hf_deriv.deriv ▸ hf_deriv, ?_, ?_⟩
  · cases useCos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hL_t : L (Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) *
          besselAsympSum u 6 (Complex.I * (ν : ℂ))) =
          Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν +
            Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν := by
        rw [hL_asymp]
        simp only [L, Bool.false_eq_true, ↓reduceIte, FunLike.coe_neg, Pi.neg_apply,
          Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [← hL_val, ← hL_t, ← map_sub]
      exact (hL_norm _).trans hval_bd
    · simp only [↓reduceIte]
      have hL_t : L (Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) *
          besselAsympSum u 6 (Complex.I * (ν : ℂ))) =
          Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · u) ν -
            Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · u) ν := by
        rw [hL_asymp]
        simp only [L, ↓reduceIte, Complex.reCLM_apply, Complex.sub_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [← hL_val, ← hL_t, ← map_sub]
      exact (hL_norm _).trans hval_bd
  · rw [hf_deriv.deriv]
    cases useCos
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hL_t : L (-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) =
          Real.cos (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)) := by
        rw [hL_der]
        simp only [L, Bool.false_eq_true, ↓reduceIte, FunLike.coe_neg, Pi.neg_apply,
          Complex.imCLM_apply, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [← hL_t, ← map_sub]
      exact (hL_norm _).trans hder_bd
    · simp only [↓reduceIte]
      have hL_t : L (-Complex.I * ((1 + Real.log (phaseParam x * ν) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (phaseFn ν x : ℂ))) =
          -Real.sin (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)) := by
        rw [hL_der]
        simp only [L, ↓reduceIte, Complex.reCLM_apply, Complex.sub_re, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      rw [← hL_t, ← map_sub]
      exact (hL_norm _).trans hder_bd

private lemma exp_neg_I_mul_div_besselPrefactor (z : ℂ) {x ν : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) * (z / besselPrefactor (ν : ℂ) x) =
      ((Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2) : ℝ) : ℂ) * z := by
  rw [besselPrefactor_ofReal hν hx]
  have hexp_ne : Complex.exp (-Complex.I * (phaseFn ν x : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hE_ne : (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν) : ℝ) ≠ 0 :=
    div_ne_zero (Real.exp_pos _).ne'
      (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos Real.pi_pos) hν)).ne'
  push_cast
  field_simp [hexp_ne, Complex.ofReal_ne_zero.mpr hE_ne]

private lemma besselI_I_mul_differentiable {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun μ : ℂ ↦ Complex.besselI (Complex.I * μ) (x : ℂ)) :=
  (differentiable_besselI_order hx).comp (differentiable_id.const_mul Complex.I)

private lemma besselJ_I_mul_differentiable {x : ℝ} (hx : 0 < x) :
    Differentiable ℂ (fun μ : ℂ ↦ Complex.besselJ (Complex.I * μ) (x : ℂ)) :=
  (differentiable_besselJ_order hx).comp (differentiable_id.const_mul Complex.I)

/-- Real asymptotic expansion and Cauchy derivative bound for `besselLNorm x`, matching the
hypotheses of `existsUnique_branch_zero_of_cos_asymp`. -/
theorem exists_besselLNorm_asymp_bounds {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ max 2 (x / 2 + 1), ∃ C₀ ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      HasDerivAt (besselLNorm x) (deriv (besselLNorm x) ν) ν ∧
      |besselLNorm x ν -
          (Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν -
            Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν)| ≤
        C₀ / ν ^ 7 ∧
      |deriv (besselLNorm x) ν - (-Real.sin (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν)) := by
  refine exists_branch_asymp_bounds true hx (besselI_I_mul_differentiable hx)
    (exists_norm_besselI_div_besselPrefactor_sub_le hx) fun ν hν ↦ ?_
  dsimp only
  rw [exp_neg_I_mul_div_besselPrefactor _ hν hx, Complex.re_ofReal_mul, besselLNorm_eq hx.le]
  rfl

/-- Real asymptotic expansion and Cauchy derivative bound for `besselKNorm x`, matching the
hypotheses of `existsUnique_branch_zero_of_sin_asymp`. -/
theorem exists_besselKNorm_asymp_bounds {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ max 2 (x / 2 + 1), ∃ C₀ ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      HasDerivAt (besselKNorm x) (deriv (besselKNorm x) ν) ν ∧
      |besselKNorm x ν -
          (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν +
            Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν)| ≤
        C₀ / ν ^ 7 ∧
      |deriv (besselKNorm x) ν - (Real.cos (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν)) := by
  refine exists_branch_asymp_bounds false hx (besselI_I_mul_differentiable hx)
    (exists_norm_besselI_div_besselPrefactor_sub_le hx) fun ν hν ↦ ?_
  dsimp only
  rw [exp_neg_I_mul_div_besselPrefactor _ hν hx, Complex.im_ofReal_mul, besselKNorm_eq hx.le]
  rfl

/-- Real asymptotic expansion and Cauchy derivative bound for `besselFNorm x`, matching the
hypotheses of `existsUnique_branch_zero_of_cos_asymp`. -/
theorem exists_besselFNorm_asymp_bounds {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ max 2 (x / 2 + 1), ∃ C₀ ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      HasDerivAt (besselFNorm x) (deriv (besselFNorm x) ν) ν ∧
      |besselFNorm x ν -
          (Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν -
            Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν)| ≤
        C₀ / ν ^ 7 ∧
      |deriv (besselFNorm x) ν - (-Real.sin (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν)) := by
  refine exists_branch_asymp_bounds true hx (besselJ_I_mul_differentiable hx)
    (exists_norm_besselJ_div_besselPrefactor_sub_le hx) fun ν hν ↦ ?_
  dsimp only
  rw [exp_neg_I_mul_div_besselPrefactor _ hν hx, Complex.re_ofReal_mul, besselFNorm_eq hx.le]
  rfl

/-- Real asymptotic expansion and Cauchy derivative bound for `fun ν ↦ -besselGNorm x ν`, matching
the hypotheses of `existsUnique_branch_zero_of_sin_asymp`. -/
theorem exists_neg_besselGNorm_asymp_bounds {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ max 2 (x / 2 + 1), ∃ C₀ ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      HasDerivAt (fun ν : ℝ ↦ -besselGNorm x ν) (deriv (fun ν : ℝ ↦ -besselGNorm x ν) ν) ν ∧
      |-besselGNorm x ν -
          (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν +
            Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν)| ≤
        C₀ / ν ^ 7 ∧
      |deriv (fun ν : ℝ ↦ -besselGNorm x ν) ν -
          (Real.cos (phaseFn ν x) * (1 + Real.log (phaseParam x * ν)))| ≤
        (1 / 4) * (1 + Real.log (phaseParam x * ν)) := by
  refine exists_branch_asymp_bounds false hx (besselJ_I_mul_differentiable hx)
    (exists_norm_besselJ_div_besselPrefactor_sub_le hx) fun ν hν ↦ ?_
  dsimp only
  rw [exp_neg_I_mul_div_besselPrefactor _ hν hx, Complex.im_ofReal_mul, besselGNorm_eq hx.le]
  rfl

private lemma abs_unnorm_of_norm_le {s g target err : ℝ} (hs : 0 < s)
    (hbd : |s * g - target| ≤ err) :
    |g - s⁻¹ * target| ≤ s⁻¹ * err := by
  have heq : g - s⁻¹ * target = s⁻¹ * (s * g - target) := by field_simp [hs.ne']
  rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hs)]
  exact mul_le_mul_of_nonneg_left hbd (inv_pos.mpr hs).le

private lemma abs_unnorm_sinh_pi_mul_le {fVal targetVal : ℝ} {C₀ ν : ℝ} (hν_pos : 0 < ν)
    (hbd : |(Real.sinh (Real.pi * ν) / Real.pi) *
        (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)) * fVal - targetVal| ≤
      C₀ / ν ^ 7) :
    |fVal - (Real.pi / Real.sinh (Real.pi * ν)) *
        (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) * targetVal| ≤
      (Real.pi / Real.sinh (Real.pi * ν)) *
        (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) * (C₀ / ν ^ 7) := by
  let s : ℝ := (Real.sinh (Real.pi * ν) / Real.pi) *
    (Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2))
  have hs_pos : 0 < s :=
    mul_pos (div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hν_pos)) Real.pi_pos)
      (normFactor_pos hν_pos)
  have hs_inv : s⁻¹ = (Real.pi / Real.sinh (Real.pi * ν)) *
      (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) := by
    dsimp only [s]; rw [mul_inv, inv_div, inv_div]
  simpa only [hs_inv] using abs_unnorm_of_norm_le hs_pos hbd

/-- Un-normalized large-order expansion  for `besselLImag ν x`. -/
theorem exists_abs_besselLImag_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      |besselLImag ν x -
          (Real.pi / Real.sinh (Real.pi * ν)) *
            (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) *
            (Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν -
              Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν)| ≤
        (Real.pi / Real.sinh (Real.pi * ν)) *
          (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) * (C / ν ^ 7) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselLNorm_asymp_bounds hx
  refine ⟨R₀, (le_max_left 2 (x / 2 + 1)).trans hR₀, C₀, hC₀, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith [(le_max_left 2 (x / 2 + 1)).trans hR₀]
  have hval := (hbd ν hν).2.1
  rw [besselLNorm_def] at hval
  exact abs_unnorm_sinh_pi_mul_le hν_pos hval

/-- Un-normalized large-order expansion  for `besselKImagConn ν x`. -/
theorem exists_abs_besselKImagConn_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      |besselKImagConn ν x -
          (Real.pi / Real.sinh (Real.pi * ν)) *
            (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) *
            (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν +
              Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν)| ≤
        (Real.pi / Real.sinh (Real.pi * ν)) *
          (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) * (C / ν ^ 7) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselKNorm_asymp_bounds hx
  refine ⟨R₀, (le_max_left 2 (x / 2 + 1)).trans hR₀, C₀, hC₀, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith [(le_max_left 2 (x / 2 + 1)).trans hR₀]
  have hval := (hbd ν hν).2.1
  rw [besselKNorm_def] at hval
  exact abs_unnorm_sinh_pi_mul_le hν_pos hval

/-- Un-normalized large-order expansion  for `Real.besselKImag ν x`. -/
theorem exists_abs_besselKImag_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      |Real.besselKImag ν x -
          (Real.pi / Real.sinh (Real.pi * ν)) *
            (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) *
            (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν +
              Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (x ^ 2 / 4)) ν)| ≤
        (Real.pi / Real.sinh (Real.pi * ν)) *
          (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) * (C / ν ^ 7) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_abs_besselKImagConn_sub_le hx
  refine ⟨R₀, hR₀, C₀, hC₀, fun ν hν ↦ ?_⟩
  rw [← besselKImagConn_eq_besselKImag (by linarith : ν ≠ 0) hx]
  exact hbd ν hν

/-- Section 3 large-order asymptotic expansion (line 267) for `cosh (πν/2) * F_{iν}(x)`. -/
theorem exists_abs_cosh_mul_besselFImag_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      |Real.cosh (Real.pi * ν / 2) * besselFImag ν x -
          (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) *
            (Real.cos (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν -
              Real.sin (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν)| ≤
        (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) * (C / ν ^ 7) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_besselFNorm_asymp_bounds hx
  refine ⟨R₀, (le_max_left 2 (x / 2 + 1)).trans hR₀, C₀, hC₀, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith [(le_max_left 2 (x / 2 + 1)).trans hR₀]
  let w : ℝ := Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)
  have hw_pos : 0 < w := normFactor_pos hν_pos
  have hw_inv : w⁻¹ = Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν) := by
    dsimp only [w]; rw [inv_div]
  have hval := (hbd ν hν).2.1
  rw [besselFNorm_def, mul_comm (Real.cosh (Real.pi * ν / 2)) w, mul_assoc] at hval
  simpa only [hw_inv] using abs_unnorm_of_norm_le hw_pos hval

/-- Section 3 large-order asymptotic expansion (line 270) for `sinh (πν/2) * G_{iν}(x)`. -/
theorem exists_abs_sinh_mul_besselGImag_sub_le {x : ℝ} (hx : 0 < x) :
    ∃ R₀ ≥ (2 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ν : ℝ, R₀ ≤ ν →
      |Real.sinh (Real.pi * ν / 2) * besselGImag ν x -
          (-(Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) *
            (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν +
              Real.cos (phaseFn ν x) *
                oddSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν))| ≤
        (Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν)) * (C / ν ^ 7) := by
  obtain ⟨R₀, hR₀, C₀, hC₀, hbd⟩ := exists_neg_besselGNorm_asymp_bounds hx
  refine ⟨R₀, (le_max_left 2 (x / 2 + 1)).trans hR₀, C₀, hC₀, fun ν hν ↦ ?_⟩
  have hν_pos : 0 < ν := by linarith [(le_max_left 2 (x / 2 + 1)).trans hR₀]
  let w : ℝ := Real.sqrt (2 * Real.pi * ν) / Real.exp (Real.pi * ν / 2)
  have hw_pos : 0 < w := normFactor_pos hν_pos
  have hw_inv : w⁻¹ = Real.exp (Real.pi * ν / 2) / Real.sqrt (2 * Real.pi * ν) := by
    dsimp only [w]; rw [inv_div]
  have hval := (hbd ν hν).2.1
  rw [show -besselGNorm x ν -
      (Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν +
        Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν) =
      -(besselGNorm x ν -
        (-(Real.sin (phaseFn ν x) * evenSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν +
          Real.cos (phaseFn ν x) * oddSeriesPoly (besselAsympCoeff · (-(x ^ 2 / 4))) ν))) by ring,
    abs_neg, besselGNorm_def, mul_comm (Real.sinh (Real.pi * ν / 2)) w, mul_assoc] at hval
  have hres := abs_unnorm_of_norm_le hw_pos hval
  rw [hw_inv, mul_neg] at hres
  simpa only [← neg_mul] using hres

end Papers.arxiv_2204_09306

end
