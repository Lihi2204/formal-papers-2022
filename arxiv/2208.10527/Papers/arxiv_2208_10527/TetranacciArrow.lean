module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico G. Leumer, "On symmetric Tetranacci
   polynomials in mathematics and physics", arXiv:2208.10527, https://arxiv.org/abs/2208.10527,
   DOI: https://doi.org/10.1088/1751-8121/acfbcd. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10527.LatticeModel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Rayleigh Spectral Enclosure, Tetranacci Arrow, and Complex Wavevectors

Formalizes the spectral enclosure and wavevector-reality geometry of the open tight-binding chain
with nearest- and next-nearest-neighbor hopping.

## Main declarations

- `boundaryDet_parabola_pos`, `nnnChainMatrix_eigenvalue_ne_parabola`: strict positivity of
  `boundaryDet` on the double-root parabola `ζ = -2 - η^2 / 4`.
- `nnnChainMatrix_rayleigh_enclosure`, `nnnChainMatrix_spectrum_enclosure`,
  `nnnChainMatrix_spectrum_between_dispersion_bounds`: strict Parseval-Rayleigh spectral enclosure
  within the bulk dispersion band.
- `InTetranacciArrow`, `inTetranacciArrow_iff_exists_real_wavevectors`,
  `inTetranacciArrow_tip_and_flanks`: characterization and geometry of the Tetranacci arrow.
- `outside_tetranacciArrow_exists_real_and_complex_wavevector`,
  `nnnChainMatrix_spectrum_outside_arrow_of_large_t1`: existence of one real and one strictly
  complex wavevector outside the arrow (including all eigenvalues for `|t₁| > 4 |t₂|`).

## Source correspondence

- `Tetranacci.tex` (`arXiv:2208.10527`, Section 4.4, Fig. 4,
  L889–910): spectral enclosure, Tetranacci arrow boundaries, and complex wavevectors.

## Formalization Notes

None in the results of this module.
-/

public section

namespace Papers.arxiv_2208_10527

open Polynomial
open scoped Matrix

private lemma map_basicTetranacci {R T : Type*} [CommRing R] [CommRing T] (f : R →+* T)
    (ζ η : R) (i j : ℤ) : f (basicTetranacci ζ η i j) = basicTetranacci (f ζ) (f η) i j := by
  have h1 : IsSymTetranacci (f ζ) (f η) (fun k ↦ f (basicTetranacci ζ η i k)) := by
    rw [isSymTetranacci_iff]; intro k
    simpa [map_add, map_sub, map_mul] using congrArg f (basicTetranacci_add_two ζ η i k)
  exact h1.eq_of_eq_init (basicTetranacci_isSymTetranacci (f ζ) (f η) i)
    (by simp [apply_ite f]) (by simp [apply_ite f]) (by simp [apply_ite f])
    (by simp [apply_ite f]) j


private lemma complex_double_root_trig_formula {ζ η S θ : ℂ} (hη : 2 * S = η)
    (hS : S ^ 2 - η * S - ζ - 2 = 0) (hcos : 2 * Complex.cos θ = S) (j : ℤ) :
    -2 * Complex.sin θ ^ 3 * basicTetranacci ζ η (-2) j =
      Complex.cos θ * Complex.sin ((j : ℂ) * θ) -
        (j : ℂ) * Complex.sin θ * Complex.cos ((j : ℂ) * θ) := by
  have hsq := congrArg (Complex.sin θ * ·) (sq_sub_four_mul_basicTetranacci_neg_two hη hS j)
  have hSsq : S ^ 2 - 4 = -4 * Complex.sin θ ^ 2 := by
    rw [← hcos]; linear_combination 4 * Complex.sin_sq_add_cos_sq θ
  have hp := genFibPoly_two_mul_complex_cos_mul_sin θ (j + 1)
  have hm := genFibPoly_two_mul_complex_cos_mul_sin θ (j - 1)
  rw [hcos, show (((j + 1 : ℤ) : ℂ) * θ) = (j : ℂ) * θ + θ by push_cast; ring,
    Complex.sin_add] at hp
  rw [hcos, show (((j - 1 : ℤ) : ℂ) * θ) = (j : ℂ) * θ - θ by push_cast; ring,
    Complex.sin_sub] at hm
  rw [hSsq] at hsq
  linear_combination (hsq + (1 - (j : ℂ)) * hp + (1 + (j : ℂ)) * hm) / 2


/-! ### Rayleigh Spectral Enclosure, Tetranacci Arrow, and Complex Wavevectors -/

section TetranacciArrowAndEnclosure

private lemma abs_sin_nat_mul_lt {M : ℕ} (hM : 2 ≤ M) {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    |Real.sin ((M : ℝ) * θ)| < (M : ℝ) * |Real.sin θ| := by
  have hcos_sq : Real.cos θ ^ 2 < 1 := by
    nlinarith [Real.sin_sq_add_cos_sq θ, sq_pos_of_ne_zero hsin]
  have hcos_lt : |Real.cos θ| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hspos : 0 < |Real.sin θ| := abs_pos.mpr hsin
  induction M, hM using Nat.le_induction with
  | base =>
    rw [Nat.cast_ofNat, Real.sin_two_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  | succ k hk ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    have h1 := abs_add_le (Real.sin ((k : ℝ) * θ) * Real.cos θ)
      (Real.cos ((k : ℝ) * θ) * Real.sin θ)
    rw [abs_mul, abs_mul] at h1
    nlinarith [hcos_lt.le, Real.abs_cos_le_one ((k : ℝ) * θ), abs_nonneg (Real.sin ((k : ℝ) * θ))]

private lemma sinh_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh t := by
  rw [Real.sinh_eq]
  have h1 : 1 < Real.exp t := Real.one_lt_exp_iff.mpr ht
  have h2 : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith

private lemma nat_mul_sinh_lt {M : ℕ} (hM : 2 ≤ M) {t : ℝ} (ht : 0 < t) :
    (M : ℝ) * Real.sinh t < Real.sinh ((M : ℝ) * t) := by
  have hspos : 0 < Real.sinh t := sinh_pos_of_pos ht
  have hcgt : 1 < Real.cosh t := by nlinarith [Real.cosh_sq_sub_sinh_sq t, Real.cosh_pos t]
  induction M, hM using Nat.le_induction with
  | base => rw [Nat.cast_ofNat, Real.sinh_two_mul]; nlinarith
  | succ k hk ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul, one_mul, Real.sinh_add]
    have hsk : 0 < Real.sinh ((k : ℝ) * t) :=
      sinh_pos_of_pos (mul_pos (Nat.cast_pos.mpr (by omega)) ht)
    have hc1 : 1 ≤ Real.cosh ((k : ℝ) * t) := by
      nlinarith [Real.cosh_sq_sub_sinh_sq ((k : ℝ) * t), Real.cosh_pos ((k : ℝ) * t),
        sq_nonneg (Real.sinh ((k : ℝ) * t))]
    nlinarith

private lemma boundaryDet_neg_eta {R : Type*} [CommRing R] (ζ η : R) (N : ℕ) :
    boundaryDet ζ (-η) N = boundaryDet ζ η N := by
  have hneg (j : ℤ) : basicTetranacci ζ (-η) (-2) j =
      ((j.negOnePow : ℤ) : R) * basicTetranacci ζ η (-2) j := by
    have h1 : IsSymTetranacci ζ (-η)
        (fun k : ℤ ↦ ((k.negOnePow : ℤ) : R) * basicTetranacci ζ η (-2) k) := by
      rw [isSymTetranacci_iff]; intro k
      have hk := basicTetranacci_add_two ζ η (-2) k
      have e2 : (k + 2).negOnePow = k.negOnePow := by
        rw [Int.negOnePow_add]; simp [Int.negOnePow_even]
      have em2 : (k - 2).negOnePow = k.negOnePow := by
        rw [sub_eq_add_neg, Int.negOnePow_add]; simp [Int.negOnePow_even]
      have e1 : (k + 1).negOnePow = -k.negOnePow := by rw [Int.negOnePow_add]; simp
      have em1 : (k - 1).negOnePow = -k.negOnePow := by
        rw [sub_eq_add_neg, Int.negOnePow_add]; simp
      rw [e2, em2, e1, em1]; push_cast; linear_combination ((k.negOnePow : ℤ) : R) * hk
    exact (basicTetranacci_isSymTetranacci ζ (-η) (-2)).eq_of_eq_init h1
      (by simp [Int.negOnePow_even]) (by simp) (by simp) (by simp) j
  have hsq (k : ℤ) : ((k.negOnePow : ℤ) : R) ^ 2 = 1 := by
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simp [Int.negOnePow_even]
    · simp [Int.negOnePow_odd]
  have hp3 : (((N : ℤ) + 3).negOnePow : R) = (((N : ℤ) + 1).negOnePow : R) := by
    rw [show (N : ℤ) + 3 = ((N : ℤ) + 1) + 2 by ring, Int.negOnePow_add]
    simp [Int.negOnePow_even]
  rw [boundaryDet_eq, boundaryDet_eq, hneg, hneg, hneg, hp3, mul_pow, hsq, one_mul]
  linear_combination -(basicTetranacci ζ η (-2) ((N : ℤ) + 1) *
    basicTetranacci ζ η (-2) ((N : ℤ) + 3)) * hsq ((N : ℤ) + 1)

/-- Strict positivity of `boundaryDet` along the entire lower parabola `ζ = -2 - η^2 / 4` for
every `N ≥ 1` and `η : ℝ`. -/
theorem boundaryDet_parabola_pos {N : ℕ} (hN : 1 ≤ N) (η : ℝ) :
    0 < boundaryDet (-2 - η ^ 2 / 4) η N := by
  set ζ := -2 - η ^ 2 / 4; set S := η / 2; set M : ℝ := (N : ℝ) + 2
  have hη : 2 * S = η := by dsimp [S]; ring
  have hS : S ^ 2 - η * S - ζ - 2 = 0 := by dsimp [S, ζ]; ring
  have hM3 : 3 ≤ M := by dsimp [M]; exact_mod_cast (by omega : 3 ≤ N + 2)
  rcases lt_trichotomy |η| 4 with hlt | heq | hgt
  · have habs : |η / 4| < 1 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
    set θ := Real.arccos (η / 4)
    have hcos : 2 * Real.cos θ = S := by
      rw [Real.cos_arccos (by linarith [(abs_lt.mp habs).1]) (by linarith [(abs_lt.mp habs).2])]
      dsimp [S]; ring
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi
      (Real.arccos_pos.mpr (abs_lt.mp habs).2) (Real.arccos_lt_pi.mpr (abs_lt.mp habs).1)
    have hB (j : ℤ) : -2 * Real.sin θ ^ 3 * basicTetranacci ζ η (-2) j =
        Real.cos θ * Real.sin ((j : ℝ) * θ) - (j : ℝ) * Real.sin θ * Real.cos ((j : ℝ) * θ) := by
      have hc := complex_double_root_trig_formula (ζ := (ζ : ℂ)) (η := (η : ℂ)) (S := (S : ℂ))
        (θ := (θ : ℂ)) (by exact_mod_cast hη) (by exact_mod_cast hS) (by exact_mod_cast hcos) j
      change -2 * Complex.sin (θ : ℂ) ^ 3 *
        basicTetranacci (Complex.ofRealHom ζ) (Complex.ofRealHom η) (-2) j = _ at hc
      rw [← map_basicTetranacci Complex.ofRealHom] at hc
      simp only [Complex.ofRealHom_eq_coe] at hc
      exact_mod_cast hc
    have h1 := hB ((N : ℤ) + 1); have h2 := hB ((N : ℤ) + 2); have h3 := hB ((N : ℤ) + 3)
    rw [show (((N : ℤ) + 1 : ℤ) : ℝ) = M - 1 by push_cast; simp [M]; ring,
      sub_one_mul, Real.sin_sub, Real.cos_sub] at h1
    rw [show (((N : ℤ) + 2 : ℤ) : ℝ) = M by push_cast; simp [M]] at h2
    rw [show (((N : ℤ) + 3 : ℤ) : ℝ) = M + 1 by push_cast; simp [M]; ring,
      add_one_mul, Real.sin_add, Real.cos_add] at h3
    have hsc := Real.sin_sq_add_cos_sq θ; have hscM := Real.sin_sq_add_cos_sq (M * θ)
    have e1 : -2 * Real.sin θ ^ 3 * basicTetranacci ζ η (-2) ((N : ℤ) + 1) =
        (1 - M * Real.sin θ ^ 2) * Real.sin (M * θ) -
          M * Real.cos θ * Real.sin θ * Real.cos (M * θ) := by
      linear_combination h1 + Real.sin (M * θ) * hsc
    have e3 : -2 * Real.sin θ ^ 3 * basicTetranacci ζ η (-2) ((N : ℤ) + 3) =
        (1 + M * Real.sin θ ^ 2) * Real.sin (M * θ) -
          M * Real.cos θ * Real.sin θ * Real.cos (M * θ) := by
      linear_combination h3 + Real.sin (M * θ) * hsc
    have hid : 4 * Real.sin θ ^ 6 * boundaryDet ζ η N =
        Real.sin θ ^ 2 * (M ^ 2 * Real.sin θ ^ 2 - Real.sin (M * θ) ^ 2) := by
      rw [boundaryDet_eq]
      calc 4 * Real.sin θ ^ 6 * (basicTetranacci ζ η (-2) ((N : ℤ) + 2) ^ 2 -
            basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η (-2) ((N : ℤ) + 3))
          = (-2 * Real.sin θ ^ 3 * basicTetranacci ζ η (-2) ((N : ℤ) + 2)) ^ 2 -
            (-2 * Real.sin θ ^ 3 * basicTetranacci ζ η (-2) ((N : ℤ) + 1)) *
              (-2 * Real.sin θ ^ 3 * basicTetranacci ζ η (-2) ((N : ℤ) + 3)) := by ring
        _ = (Real.cos θ * Real.sin (M * θ) - M * Real.sin θ * Real.cos (M * θ)) ^ 2 -
            ((1 - M * Real.sin θ ^ 2) * Real.sin (M * θ) -
              M * Real.cos θ * Real.sin θ * Real.cos (M * θ)) *
            ((1 + M * Real.sin θ ^ 2) * Real.sin (M * θ) -
              M * Real.cos θ * Real.sin θ * Real.cos (M * θ)) := by rw [h2, e1, e3]
        _ = Real.sin θ ^ 2 * (M ^ 2 * Real.sin θ ^ 2 - Real.sin (M * θ) ^ 2) := by
            linear_combination Real.sin (M * θ) ^ 2 * hsc -
              M ^ 2 * Real.sin θ ^ 2 * Real.cos (M * θ) ^ 2 * hsc +
              M ^ 2 * Real.sin θ ^ 4 * hscM
    have hlt_sin : |Real.sin (M * θ)| < M * |Real.sin θ| := by
      simpa [M] using abs_sin_nat_mul_lt (M := N + 2) (by omega) hsin_pos.ne'
    have hsq_pos : 0 < M ^ 2 * Real.sin θ ^ 2 - Real.sin (M * θ) ^ 2 := by
      have : Real.sin (M * θ) ^ 2 < (M * |Real.sin θ|) ^ 2 := by
        rw [← sq_abs (Real.sin (M * θ))]
        exact sq_lt_sq' (by linarith [abs_nonneg (Real.sin (M * θ))]) hlt_sin
      rw [mul_pow, sq_abs] at this; linarith
    exact pos_of_mul_pos_right (by rw [hid]; exact mul_pos (sq_pos_of_pos hsin_pos) hsq_pos)
      (by positivity)
  · have hS4 : S ^ 2 = 4 := by
      have : η ^ 2 = 16 := by rw [← sq_abs, heq]; norm_num
      dsimp [S]; linarith
    have hhalf : (S / 2) ^ 2 = 1 := by linarith
    have hhalf_ne : S / 2 ≠ 0 := fun h ↦ by rw [h] at hhalf; norm_num at hhalf
    have hT (j : ℤ) : 12 * basicTetranacci ζ η (-2) j =
        2 * (j : ℝ) * (1 - (j : ℝ) ^ 2) * (S / 2) ^ (j + 2) := by
      rw [twelve_mul_basicTetranacci_neg_two hη hS hS4 j,
        genFibPoly_eq_degenerate_of_sq two_ne_zero hS4 j, zpow_add_one₀ hhalf_ne]
      conv_rhs => rw [zpow_add₀ hhalf_ne, zpow_ofNat, hhalf, mul_one]
      linear_combination (j : ℝ) * (1 - (j : ℝ) ^ 2) * (S / 2) ^ j / 2 * hS4
    have hpow_sq (k : ℤ) : ((S / 2) ^ k) ^ 2 = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hhalf, one_zpow]
    have hpow_prod : (S / 2) ^ ((N : ℤ) + 1 + 2) * (S / 2) ^ ((N : ℤ) + 3 + 2) = 1 := by
      rw [← zpow_add₀ hhalf_ne,
        show (N : ℤ) + 1 + 2 + ((N : ℤ) + 3 + 2) = (2 : ℕ) * ((N : ℤ) + 4) by push_cast; ring,
        zpow_mul, zpow_natCast, hhalf, one_zpow]
    have h144 : 144 * boundaryDet ζ η N = 12 * M ^ 2 * (M ^ 2 - 1) := by
      rw [boundaryDet_eq]
      have e1 := hT ((N : ℤ) + 1); have e2 := hT ((N : ℤ) + 2); have e3 := hT ((N : ℤ) + 3)
      rw [show (((N : ℤ) + 1 : ℤ) : ℝ) = M - 1 by push_cast; simp [M]; ring] at e1
      rw [show (((N : ℤ) + 2 : ℤ) : ℝ) = M by push_cast; simp [M]] at e2
      rw [show (((N : ℤ) + 3 : ℤ) : ℝ) = M + 1 by push_cast; simp [M]; ring] at e3
      calc 144 * (basicTetranacci ζ η (-2) ((N : ℤ) + 2) ^ 2 -
            basicTetranacci ζ η (-2) ((N : ℤ) + 1) * basicTetranacci ζ η (-2) ((N : ℤ) + 3))
          = (12 * basicTetranacci ζ η (-2) ((N : ℤ) + 2)) ^ 2 -
            (12 * basicTetranacci ζ η (-2) ((N : ℤ) + 1)) *
              (12 * basicTetranacci ζ η (-2) ((N : ℤ) + 3)) := by ring
        _ = (2 * M * (1 - M ^ 2)) ^ 2 * ((S / 2) ^ ((N : ℤ) + 2 + 2)) ^ 2 -
            4 * (M - 1) * (1 - (M - 1) ^ 2) * (M + 1) * (1 - (M + 1) ^ 2) *
              ((S / 2) ^ ((N : ℤ) + 1 + 2) * (S / 2) ^ ((N : ℤ) + 3 + 2)) := by
            rw [e1, e2, e3]; ring
        _ = 12 * M ^ 2 * (M ^ 2 - 1) := by rw [hpow_sq, hpow_prod]; ring
    have hM2 : 9 ≤ M ^ 2 := by nlinarith
    nlinarith
  · suffices hpos_case : ∀ η' : ℝ, 4 < η' → 0 < boundaryDet (-2 - η' ^ 2 / 4) η' N by
      rcases le_or_gt 0 η with h0 | h0
      · exact hpos_case η (by rwa [abs_of_nonneg h0] at hgt)
      · have := hpos_case (-η) (by rwa [abs_of_neg h0] at hgt)
        rwa [neg_sq, boundaryDet_neg_eta] at this
    intro η' hη'; set ζ' := -2 - η' ^ 2 / 4; set S' := η' / 2
    have hη'_eq : 2 * S' = η' := by dsimp [S']; ring
    have hS'_eq : S' ^ 2 - η' * S' - ζ' - 2 = 0 := by dsimp [S', ζ']; ring
    have hsqrt_pos : 0 < Real.sqrt (S' ^ 2 - 4) := Real.sqrt_pos.mpr (by dsimp [S']; nlinarith)
    have hsqrt_sq : Real.sqrt (S' ^ 2 - 4) ^ 2 = S' ^ 2 - 4 :=
      Real.sq_sqrt (by dsimp [S']; nlinarith)
    set r := (S' + Real.sqrt (S' ^ 2 - 4)) / 2
    have hr_gt : 1 < r := by dsimp [r, S']; linarith
    set t := Real.log r; have ht_pos : 0 < t := Real.log_pos hr_gt
    have hcosh : 2 * Real.cosh t = S' := by
      rw [Real.cosh_eq, Real.exp_log (by linarith), Real.exp_neg, Real.exp_log (by linarith)]
      have hmul : r * ((S' - Real.sqrt (S' ^ 2 - 4)) / 2) = 1 := by
        dsimp [r]; linear_combination -hsqrt_sq / 4
      rw [(eq_inv_of_mul_eq_one_right hmul).symm]; dsimp [r]; ring
    have hsinh_pos : 0 < Real.sinh t := sinh_pos_of_pos ht_pos
    have hBh (j : ℤ) : 2 * Real.sinh t ^ 3 * basicTetranacci ζ' η' (-2) j =
        Real.cosh t * Real.sinh ((j : ℝ) * t) -
          (j : ℝ) * Real.sinh t * Real.cosh ((j : ℝ) * t) := by
      have hsq := congrArg (Real.sinh t * ·)
        (sq_sub_four_mul_basicTetranacci_neg_two hη'_eq hS'_eq j)
      have hSsq : S' ^ 2 - 4 = 4 * Real.sinh t ^ 2 := by
        rw [← hcosh]; linear_combination 4 * Real.cosh_sq_sub_sinh_sq t
      have hp := genFibPoly_two_mul_real_cosh_mul_sinh t (j + 1)
      have hm := genFibPoly_two_mul_real_cosh_mul_sinh t (j - 1)
      rw [hcosh, show (((j + 1 : ℤ) : ℝ) * t) = (j : ℝ) * t + t by push_cast; ring,
        Real.sinh_add] at hp
      rw [hcosh, show (((j - 1 : ℤ) : ℝ) * t) = (j : ℝ) * t - t by push_cast; ring,
        Real.sinh_sub] at hm
      rw [hSsq] at hsq
      linear_combination (hsq + (1 - (j : ℝ)) * hp + (1 + (j : ℝ)) * hm) / 2
    have h1 := hBh ((N : ℤ) + 1); have h2 := hBh ((N : ℤ) + 2); have h3 := hBh ((N : ℤ) + 3)
    rw [show (((N : ℤ) + 1 : ℤ) : ℝ) = M - 1 by push_cast; simp [M]; ring,
      sub_one_mul, Real.sinh_sub, Real.cosh_sub] at h1
    rw [show (((N : ℤ) + 2 : ℤ) : ℝ) = M by push_cast; simp [M]] at h2
    rw [show (((N : ℤ) + 3 : ℤ) : ℝ) = M + 1 by push_cast; simp [M]; ring,
      add_one_mul, Real.sinh_add, Real.cosh_add] at h3
    have hcs := Real.cosh_sq_sub_sinh_sq t; have hcsM := Real.cosh_sq_sub_sinh_sq (M * t)
    have e1 : 2 * Real.sinh t ^ 3 * basicTetranacci ζ' η' (-2) ((N : ℤ) + 1) =
        (1 + M * Real.sinh t ^ 2) * Real.sinh (M * t) -
          M * Real.cosh t * Real.sinh t * Real.cosh (M * t) := by
      linear_combination h1 + Real.sinh (M * t) * hcs
    have e3 : 2 * Real.sinh t ^ 3 * basicTetranacci ζ' η' (-2) ((N : ℤ) + 3) =
        (1 - M * Real.sinh t ^ 2) * Real.sinh (M * t) -
          M * Real.cosh t * Real.sinh t * Real.cosh (M * t) := by
      linear_combination h3 + Real.sinh (M * t) * hcs
    have hid : 4 * Real.sinh t ^ 6 * boundaryDet ζ' η' N =
        Real.sinh t ^ 2 * (Real.sinh (M * t) ^ 2 - M ^ 2 * Real.sinh t ^ 2) := by
      rw [boundaryDet_eq]
      calc 4 * Real.sinh t ^ 6 * (basicTetranacci ζ' η' (-2) ((N : ℤ) + 2) ^ 2 -
            basicTetranacci ζ' η' (-2) ((N : ℤ) + 1) * basicTetranacci ζ' η' (-2) ((N : ℤ) + 3))
          = (2 * Real.sinh t ^ 3 * basicTetranacci ζ' η' (-2) ((N : ℤ) + 2)) ^ 2 -
            (2 * Real.sinh t ^ 3 * basicTetranacci ζ' η' (-2) ((N : ℤ) + 1)) *
              (2 * Real.sinh t ^ 3 * basicTetranacci ζ' η' (-2) ((N : ℤ) + 3)) := by ring
        _ = (Real.cosh t * Real.sinh (M * t) - M * Real.sinh t * Real.cosh (M * t)) ^ 2 -
            ((1 + M * Real.sinh t ^ 2) * Real.sinh (M * t) -
              M * Real.cosh t * Real.sinh t * Real.cosh (M * t)) *
            ((1 - M * Real.sinh t ^ 2) * Real.sinh (M * t) -
              M * Real.cosh t * Real.sinh t * Real.cosh (M * t)) := by rw [h2, e1, e3]
        _ = Real.sinh t ^ 2 * (Real.sinh (M * t) ^ 2 - M ^ 2 * Real.sinh t ^ 2) := by
            linear_combination Real.sinh (M * t) ^ 2 * hcs -
              M ^ 2 * Real.sinh t ^ 2 * Real.cosh (M * t) ^ 2 * hcs -
              M ^ 2 * Real.sinh t ^ 4 * hcsM
    have hlt_sinh : M * Real.sinh t < Real.sinh (M * t) := by
      simpa [M] using nat_mul_sinh_lt (M := N + 2) (by omega) ht_pos
    have hpos : 0 < 4 * Real.sinh t ^ 6 * boundaryDet ζ' η' N := by
      rw [hid]
      exact mul_pos (sq_pos_of_pos hsinh_pos)
        (by nlinarith [mul_pos (show 0 < M by linarith) hsinh_pos])
    exact pos_of_mul_pos_right hpos (by positivity)

/-- No eigenvalue of `nnnChainMatrix N μ t₁ t₂` (`N ≥ 1`, `t₂ ≠ 0`) lies on the lower parabola
`ζ = -2 - η^2 / 4`. -/
theorem nnnChainMatrix_eigenvalue_ne_parabola {N : ℕ} (hN : 1 ≤ N) {μ t₁ t₂ E : ℝ}
    (ht₂ : t₂ ≠ 0) (hE : E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂)) :
    -(E + μ) / t₂ ≠ -2 - (-t₁ / t₂) ^ 2 / 4 := by
  intro heq
  have hdet := (nnnChainMatrix_mem_spectrum_iff_boundaryDet_eq_zero hN ht₂).mp hE
  rw [heq] at hdet; exact (boundaryDet_parabola_pos hN (-t₁ / t₂)).ne' hdet

private lemma integral_cos_int_mul_neg_pi_pi (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm; simp; ring
  · have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hm', integral_cos,
      mul_neg, Real.sin_neg, Real.sin_int_mul_pi]
    simp

private lemma continuous_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_cont {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hc1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hc2 : Continuous fun x ↦ ∑ j ∈ s, f j x :=
      continuous_finset_sum_real s f fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma integral_cos_mul_two_cos (m : ℤ) (k : ℕ) :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos ((m : ℝ) * θ) * (2 * Real.cos ((k : ℝ) * θ)) =
      (if m + k = 0 then 2 * Real.pi else 0) + (if m - k = 0 then 2 * Real.pi else 0) := by
  have hfn : (fun θ : ℝ ↦ Real.cos ((m : ℝ) * θ) * (2 * Real.cos ((k : ℝ) * θ))) =
      fun θ ↦ Real.cos (((m + k : ℤ) : ℝ) * θ) + Real.cos (((m - k : ℤ) : ℝ) * θ) := by
    funext θ
    rw [show (((m + k : ℤ) : ℝ) * θ) = (m : ℝ) * θ + (k : ℝ) * θ by push_cast; ring,
      show (((m - k : ℤ) : ℝ) * θ) = (m : ℝ) * θ - (k : ℝ) * θ by push_cast; ring,
      Real.cos_add, Real.cos_sub]; ring
  rw [hfn, intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_int_mul_neg_pi_pi, integral_cos_int_mul_neg_pi_pi]

private lemma fourier_sq_eq_double_sum {N : ℕ} (ψ : Fin N → ℝ) (θ : ℝ) :
    (∑ j : Fin N, ψ j * Real.cos ((j.1 : ℝ) * θ)) ^ 2 +
        (∑ j : Fin N, ψ j * Real.sin ((j.1 : ℝ) * θ)) ^ 2 =
      ∑ i : Fin N, ∑ j : Fin N, ψ i * ψ j * Real.cos ((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) * θ) := by
  simp only [sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show ((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) * θ) = (j.1 : ℝ) * θ - (i.1 : ℝ) * θ by
    push_cast; ring, Real.cos_sub]; ring

private lemma parseval_nnnChain_identities {N : ℕ} (μ t₁ : ℝ) {t₂ : ℝ} (ht₂ : t₂ ≠ 0)
    (ψ : Fin N → ℝ) :
    let P : ℝ → ℝ := fun θ ↦
      (∑ j : Fin N, ψ j * Real.cos ((j.1 : ℝ) * θ)) ^ 2 +
        (∑ j : Fin N, ψ j * Real.sin ((j.1 : ℝ) * θ)) ^ 2
    (∫ θ in (-Real.pi)..Real.pi, P θ) = 2 * Real.pi * dotProduct ψ ψ ∧
      (∫ θ in (-Real.pi)..Real.pi,
        P θ * (4 * Real.cos θ ^ 2 - 2 * (-t₁ / t₂) * Real.cos θ - 2)) =
        2 * Real.pi *
          (-(dotProduct ψ (nnnChainMatrix N μ t₁ t₂ *ᵥ ψ) + μ * dotProduct ψ ψ) / t₂) := by
  intro P
  set η := -t₁ / t₂
  have hP_int : ∫ θ in (-Real.pi)..Real.pi, P θ = 2 * Real.pi * dotProduct ψ ψ := by
    simp_rw [P, fourier_sq_eq_double_sum]
    rw [integral_finset_sum_cont _ _ _ _ fun i _ ↦ by fun_prop]
    have hrow (i : Fin N) :
        ∫ θ in (-Real.pi)..Real.pi, ∑ j : Fin N,
          ψ i * ψ j * Real.cos ((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) * θ) =
        2 * Real.pi * (ψ i * ψ i) := by
      rw [integral_finset_sum_cont _ _ _ _ fun j _ ↦ by fun_prop]
      simp_rw [intervalIntegral.integral_const_mul, integral_cos_int_mul_neg_pi_pi]
      refine (Finset.sum_eq_single i (fun j _ hji ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hji, mul_zero])
        (absurd (Finset.mem_univ _))).trans (by simp; ring)
    simp_rw [hrow, ← Finset.mul_sum, dotProduct]
  have hQ_int : ∫ θ in (-Real.pi)..Real.pi,
      P θ * (4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2) =
      2 * Real.pi *
        (-(dotProduct ψ (nnnChainMatrix N μ t₁ t₂ *ᵥ ψ) + μ * dotProduct ψ ψ) / t₂) := by
    have hq_id (θ : ℝ) : 4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2 =
        2 * Real.cos ((2 : ℕ) * θ) - η * (2 * Real.cos ((1 : ℕ) * θ)) := by
      push_cast; rw [one_mul, Real.cos_two_mul]; ring
    simp_rw [P, fourier_sq_eq_double_sum, hq_id, Finset.sum_mul]
    rw [integral_finset_sum_cont _ _ _ _ fun i _ ↦ by fun_prop]
    have hrow (i : Fin N) :
        ∫ θ in (-Real.pi)..Real.pi, ∑ j : Fin N,
          ψ i * ψ j * Real.cos ((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) * θ) *
            (2 * Real.cos ((2 : ℕ) * θ) - η * (2 * Real.cos ((1 : ℕ) * θ))) =
        2 * Real.pi * ∑ j : Fin N, ψ i * ψ j *
          ((if j.1 + 2 = i.1 then 1 else 0) + (if i.1 + 2 = j.1 then 1 else 0) -
            η * ((if j.1 + 1 = i.1 then 1 else 0) + (if i.1 + 1 = j.1 then 1 else 0))) := by
      rw [integral_finset_sum_cont _ _ _ _ fun j _ ↦ by fun_prop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsplit : (fun θ : ℝ ↦ ψ i * ψ j *
            Real.cos ((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) * θ) *
            (2 * Real.cos ((2 : ℕ) * θ) - η * (2 * Real.cos ((1 : ℕ) * θ)))) =
          fun θ ↦ (ψ i * ψ j) * (Real.cos ((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) * θ) *
            (2 * Real.cos ((2 : ℕ) * θ))) - (ψ i * ψ j * η) *
            (Real.cos ((((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℝ) * θ) * (2 * Real.cos ((1 : ℕ) * θ))) := by
        funext θ; ring
      rw [hsplit, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_mul_two_cos, integral_cos_mul_two_cos]
      have c1 : ((j.1 : ℤ) - (i.1 : ℤ) + (2 : ℕ) = 0) ↔ j.1 + 2 = i.1 := by omega
      have c2 : ((j.1 : ℤ) - (i.1 : ℤ) - (2 : ℕ) = 0) ↔ i.1 + 2 = j.1 := by omega
      have c3 : ((j.1 : ℤ) - (i.1 : ℤ) + (1 : ℕ) = 0) ↔ j.1 + 1 = i.1 := by omega
      have c4 : ((j.1 : ℤ) - (i.1 : ℤ) - (1 : ℕ) = 0) ↔ i.1 + 1 = j.1 := by omega
      simp only [c1, c2, c3, c4]; split_ifs <;> ring
    simp_rw [hrow, ← Finset.mul_sum]; congr 1
    have hdot : dotProduct ψ (nnnChainMatrix N μ t₁ t₂ *ᵥ ψ) + μ * dotProduct ψ ψ =
        -t₂ * ∑ i : Fin N, ∑ j : Fin N, ψ i * ψ j *
          ((if j.1 + 2 = i.1 then 1 else 0) + (if i.1 + 2 = j.1 then 1 else 0) -
            η * ((if j.1 + 1 = i.1 then 1 else 0) + (if i.1 + 1 = j.1 then 1 else 0))) := by
      simp only [dotProduct, Matrix.mulVec_apply_eq_sum, nnnChainMatrix_apply, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiag : μ * (ψ i * ψ i) = ∑ j : Fin N, if i = j then μ * (ψ i * ψ j) else 0 := by
        simp
      rw [hdiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp [η]; split_ifs <;> field_simp [ht₂] <;> ring
    rw [hdot]; field_simp [ht₂]
  exact ⟨hP_int, hQ_int⟩

private lemma exists_good_angle_for_parseval {N : ℕ} (η : ℝ) {ψ : Fin N → ℝ} (hψ0 : ψ ≠ 0) :
    let P : ℝ → ℝ := fun θ ↦
      (∑ j : Fin N, ψ j * Real.cos ((j.1 : ℝ) * θ)) ^ 2 +
        (∑ j : Fin N, ψ j * Real.sin ((j.1 : ℝ) * θ)) ^ 2
    let L : ℝ := if |η| ≤ 4 then -2 - η ^ 2 / 4 else 2 - 2 * |η|
    ∃ θ₀ ∈ Set.Ioo (0 : ℝ) Real.pi,
      0 < P θ₀ ∧ L < 4 * Real.cos θ₀ ^ 2 - 2 * η * Real.cos θ₀ - 2 ∧
        4 * Real.cos θ₀ ^ 2 - 2 * η * Real.cos θ₀ - 2 < 2 + 2 * |η| := by
  intro P L
  obtain ⟨j₀, hj₀⟩ : ∃ j : Fin N, ψ j ≠ 0 := by
    by_contra h; push Not at h; exact hψ0 (_root_.funext h)
  let p : ℂ[X] := ∑ j : Fin N, C (ψ j : ℂ) * X ^ j.1
  have hp0 : p ≠ 0 := fun h ↦ by
    have hc : p.coeff j₀.1 = (ψ j₀ : ℂ) := by
      dsimp [p]; change (Polynomial.lcoeff ℂ j₀.1) _ = _; rw [map_sum]
      refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ by
        simp only [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]
        exact ite_eq_right_iff.mpr fun heq ↦ absurd (Fin.ext heq.symm) hj)
        (absurd (Finset.mem_univ _))).trans (by simp)
    rw [h, coeff_zero] at hc
    exact Complex.ofReal_ne_zero.mpr hj₀ hc.symm
  have hcos_inj : Set.InjOn Real.cos (Set.Ioo (0 : ℝ) Real.pi) :=
    Real.strictAntiOn_cos.injOn.mono Set.Ioo_subset_Icc_self
  have hexp_inj : Set.InjOn (fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ)))
      (Set.Ioo (0 : ℝ) Real.pi) := fun a ha b hb h ↦ hcos_inj ha hb <| by
    have hre := congrArg Complex.re h
    simp only [mul_comm Complex.I, Complex.exp_mul_I, Complex.add_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero] at hre
    exact hre
  have hZ1 : ({θ ∈ Set.Ioo (0 : ℝ) Real.pi | P θ = 0}).Finite := by
    refine Set.Finite.of_finite_image (f := fun θ : ℝ ↦ Complex.exp (Complex.I * (θ : ℂ))) ?_
      (hexp_inj.mono fun _ h ↦ h.1)
    refine (p.roots.toFinset.finite_toSet).subset ?_
    rintro _ ⟨θ, ⟨_, hP0⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0, Polynomial.IsRoot.def]
    have hre0 : ∑ j : Fin N, ψ j * Real.cos ((j.1 : ℝ) * θ) = 0 := by
      dsimp [P] at hP0; nlinarith [sq_nonneg (∑ j : Fin N, ψ j * Real.sin ((j.1 : ℝ) * θ))]
    have him0 : ∑ j : Fin N, ψ j * Real.sin ((j.1 : ℝ) * θ) = 0 := by
      dsimp [P] at hP0; nlinarith [sq_nonneg (∑ j : Fin N, ψ j * Real.cos ((j.1 : ℝ) * θ))]
    dsimp [p]
    change (Polynomial.evalRingHom (Complex.exp (Complex.I * (θ : ℂ)))) _ = 0
    rw [map_sum]; simp only [Polynomial.coe_evalRingHom]
    have hterm (j : Fin N) : (C (ψ j : ℂ) * X ^ j.1).eval (Complex.exp (Complex.I * (θ : ℂ))) =
        ((ψ j * Real.cos ((j.1 : ℝ) * θ) : ℝ) : ℂ) +
          Complex.I * ((ψ j * Real.sin ((j.1 : ℝ) * θ) : ℝ) : ℂ) := by
      rw [eval_mul, eval_C, eval_pow, eval_X, ← Complex.exp_nat_mul,
        show (j.1 : ℂ) * (Complex.I * (θ : ℂ)) = (((j.1 : ℝ) * θ : ℝ) : ℂ) * Complex.I by
          push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.ofReal_sum, hre0, him0]
    simp
  have hZ2 : ({θ ∈ Set.Ioo (0 : ℝ) Real.pi |
      4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2 = L}).Finite := by
    refine Set.Finite.of_finite_image (f := Real.cos) ?_ (hcos_inj.mono fun _ h ↦ h.1)
    refine (Set.finite_singleton (η / 4)).subset ?_
    rintro _ ⟨θ, ⟨hθ, hq⟩, rfl⟩
    have hc_sq : Real.cos θ ^ 2 < 1 := by
      have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
      nlinarith [Real.sin_sq_add_cos_sq θ]
    have hc_lt1 : |Real.cos θ| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
    have hc_bounds := abs_lt.mp hc_lt1
    dsimp [L] at hq
    split_ifs at hq with h4
    · simp only [Set.mem_singleton_iff]
      nlinarith [sq_nonneg (2 * Real.cos θ - η / 2)]
    · exfalso
      rcases le_or_gt 0 η with h0 | h0
      · rw [abs_of_nonneg h0] at h4 hq; nlinarith
      · rw [abs_of_neg h0] at h4 hq; nlinarith
  have hinf : (Set.Ioo (0 : ℝ) Real.pi \
      ({θ ∈ Set.Ioo (0 : ℝ) Real.pi | P θ = 0} ∪
       {θ ∈ Set.Ioo (0 : ℝ) Real.pi |
         4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2 = L})).Infinite :=
    (Set.Ioo_infinite Real.pi_pos).sdiff (hZ1.union hZ2)
  obtain ⟨θ₀, hθ₀, hnot⟩ := hinf.nonempty
  have hP_ne : P θ₀ ≠ 0 := fun h ↦ hnot (Or.inl ⟨hθ₀, h⟩)
  have hq_ne : 4 * Real.cos θ₀ ^ 2 - 2 * η * Real.cos θ₀ - 2 ≠ L := fun h ↦ hnot (Or.inr ⟨hθ₀, h⟩)
  have hP_pos : 0 < P θ₀ := lt_of_le_of_ne (by dsimp [P]; positivity) hP_ne.symm
  have hc_sq : Real.cos θ₀ ^ 2 < 1 := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hθ₀.1 hθ₀.2
    nlinarith [Real.sin_sq_add_cos_sq θ₀]
  have hc_lt1 : |Real.cos θ₀| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  have hc_b := abs_lt.mp hc_lt1
  have hq_ge : L ≤ 4 * Real.cos θ₀ ^ 2 - 2 * η * Real.cos θ₀ - 2 := by
    dsimp [L]; split_ifs with h4
    · nlinarith [sq_nonneg (2 * Real.cos θ₀ - η / 2)]
    · rcases le_or_gt 0 η with h0 | h0
      · rw [abs_of_nonneg h0] at h4 ⊢; nlinarith
      · rw [abs_of_neg h0] at h4 ⊢; nlinarith
  have hq_lt : 4 * Real.cos θ₀ ^ 2 - 2 * η * Real.cos θ₀ - 2 < 2 + 2 * |η| := by
    rcases le_or_gt 0 η with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_neg h0]; nlinarith
  exact ⟨θ₀, hθ₀, hP_pos, lt_of_le_of_ne hq_ge hq_ne.symm, hq_lt⟩

/-- Parseval-Rayleigh strict enclosure for any nonzero real vector `ψ : Fin N → ℝ` (`t₂ ≠ 0`). -/
theorem nnnChainMatrix_rayleigh_enclosure {N : ℕ} (μ t₁ : ℝ) {t₂ : ℝ} (ht₂ : t₂ ≠ 0)
    {ψ : Fin N → ℝ} (hψ0 : ψ ≠ 0) :
    let η := -t₁ / t₂
    let qψ := -(dotProduct ψ (nnnChainMatrix N μ t₁ t₂ *ᵥ ψ) + μ * dotProduct ψ ψ) /
      (t₂ * dotProduct ψ ψ)
    (if |η| ≤ 4 then -2 - η ^ 2 / 4 else 2 - 2 * |η|) < qψ ∧ qψ < 2 + 2 * |η| := by
  intro η qψ
  set L : ℝ := if |η| ≤ 4 then -2 - η ^ 2 / 4 else 2 - 2 * |η|
  set U : ℝ := 2 + 2 * |η|
  let P : ℝ → ℝ := fun θ ↦
    (∑ j : Fin N, ψ j * Real.cos ((j.1 : ℝ) * θ)) ^ 2 +
      (∑ j : Fin N, ψ j * Real.sin ((j.1 : ℝ) * θ)) ^ 2
  let q : ℝ → ℝ := fun θ ↦ 4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2
  obtain ⟨hP_int, hQ_int⟩ := parseval_nnnChain_identities μ t₁ ht₂ ψ
  obtain ⟨θ₀, hθ₀, hP0, hL0, hU0⟩ := exists_good_angle_for_parseval η hψ0
  have hdot_pos : 0 < dotProduct ψ ψ := by
    obtain ⟨k, hk⟩ : ∃ k : Fin N, ψ k ≠ 0 := by
      by_contra h; push Not at h; exact hψ0 (_root_.funext h)
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (ψ i))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hq_lo (θ : ℝ) : L ≤ q θ := by
    dsimp [L, q]; split_ifs with h4
    · nlinarith [sq_nonneg (2 * Real.cos θ - η / 2)]
    · have hc1 := Real.neg_one_le_cos θ; have hc2 := Real.cos_le_one θ
      rcases le_or_gt 0 η with h0 | h0
      · rw [abs_of_nonneg h0] at h4 ⊢; nlinarith
      · rw [abs_of_neg h0] at h4 ⊢; nlinarith
  have hq_hi (θ : ℝ) : q θ ≤ U := by
    dsimp [U, q]; have hc1 := Real.neg_one_le_cos θ; have hc2 := Real.cos_le_one θ
    rcases le_or_gt 0 η with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_neg h0]; nlinarith
  have hθ₀_mem : θ₀ ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [hθ₀.1, Real.pi_pos], hθ₀.2.le⟩
  have hlo_int : 0 < ∫ θ in (-Real.pi)..Real.pi, P θ * (q θ - L) :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (Continuous.continuousOn (by fun_prop))
      (fun θ _ ↦ mul_nonneg (by dsimp [P]; positivity) (sub_nonneg.mpr (hq_lo θ)))
      ⟨θ₀, hθ₀_mem, mul_pos hP0 (sub_pos.mpr hL0)⟩
  have hhi_int : 0 < ∫ θ in (-Real.pi)..Real.pi, P θ * (U - q θ) :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos])
      (Continuous.continuousOn (by fun_prop))
      (fun θ _ ↦ mul_nonneg (by dsimp [P]; positivity) (sub_nonneg.mpr (hq_hi θ)))
      ⟨θ₀, hθ₀_mem, mul_pos hP0 (sub_pos.mpr hU0)⟩
  have h1 : ∫ θ in (-Real.pi)..Real.pi, P θ * (q θ - L) =
      2 * Real.pi * dotProduct ψ ψ * (qψ - L) := by
    have hfn : (fun θ ↦ P θ * (q θ - L)) = fun θ ↦ P θ * q θ - L * P θ := by funext θ; ring
    rw [hfn, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, hQ_int, hP_int]
    dsimp [qψ]; field_simp [ht₂, hdot_pos.ne']
  have h2 : ∫ θ in (-Real.pi)..Real.pi, P θ * (U - q θ) =
      2 * Real.pi * dotProduct ψ ψ * (U - qψ) := by
    have hfn : (fun θ ↦ P θ * (U - q θ)) = fun θ ↦ U * P θ - P θ * q θ := by funext θ; ring
    rw [hfn, intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, hQ_int, hP_int]
    dsimp [qψ]; field_simp [ht₂, hdot_pos.ne']
  rw [h1] at hlo_int; rw [h2] at hhi_int
  have hfac : 0 < 2 * Real.pi * dotProduct ψ ψ := by positivity
  exact ⟨sub_pos.mp (pos_of_mul_pos_right hlo_int hfac.le),
    sub_pos.mp (pos_of_mul_pos_right hhi_int hfac.le)⟩

/-- Every eigenvalue `E` of `nnnChainMatrix N μ t₁ t₂` (`t₂ ≠ 0`) lies strictly inside the bulk
spectral enclosure in `(η, ζ)` coordinates. -/
theorem nnnChainMatrix_spectrum_enclosure {N : ℕ} {μ t₁ t₂ E : ℝ} (ht₂ : t₂ ≠ 0)
    (hE : E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂)) :
    let η := -t₁ / t₂
    let ζ := -(E + μ) / t₂
    (if |η| ≤ 4 then -2 - η ^ 2 / 4 else 2 - 2 * |η|) < ζ ∧ ζ < 2 + 2 * |η| := by
  intro η ζ
  obtain ⟨ψ, hψ0, hψ⟩ := (nnnChainMatrix_mem_spectrum_iff_exists_eigenvector N μ t₁ t₂ E).mp hE
  have hray := nnnChainMatrix_rayleigh_enclosure μ t₁ ht₂ hψ0
  have hdot : 0 < dotProduct ψ ψ := by
    obtain ⟨k, hk⟩ : ∃ k : Fin N, ψ k ≠ 0 := by
      by_contra h; push Not at h; exact hψ0 (_root_.funext h)
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (ψ i))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
  have hq : -(dotProduct ψ (nnnChainMatrix N μ t₁ t₂ *ᵥ ψ) + μ * dotProduct ψ ψ) /
      (t₂ * dotProduct ψ ψ) = ζ := by
    rw [hψ, dotProduct_smul, smul_eq_mul]; dsimp [ζ]; field_simp [ht₂, hdot.ne']
  simpa only [hq] using hray

/-- Every eigenvalue `E` of `nnnChainMatrix N μ t₁ t₂` (`t₂ ≠ 0`) lies strictly between the
infimum and supremum of the bulk dispersion relation `dispersionRelR μ t₁ t₂ 1`. -/
theorem nnnChainMatrix_spectrum_between_dispersion_bounds {N : ℕ} {μ t₁ t₂ E : ℝ}
    (ht₂ : t₂ ≠ 0) (hE : E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂)) :
    sInf (Set.range (dispersionRelR μ t₁ t₂ 1)) < E ∧
      E < sSup (Set.range (dispersionRelR μ t₁ t₂ 1)) := by
  set η := -t₁ / t₂; set ζ := -(E + μ) / t₂
  set L := if |η| ≤ 4 then -2 - η ^ 2 / 4 else 2 - 2 * |η|; set U := 2 + 2 * |η|
  obtain ⟨hL, hU⟩ := nnnChainMatrix_spectrum_enclosure ht₂ hE
  have hdisp (θ : ℝ) : dispersionRelR μ t₁ t₂ 1 θ =
      -μ - t₂ * (4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2) := by
    rw [dispersionRelR_def, mul_one, mul_one, Real.cos_two_mul]; dsimp [η]; field_simp [ht₂]; ring
  have hq_lo (θ : ℝ) : L ≤ 4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2 := by
    dsimp [L]; split_ifs with h
    · nlinarith [sq_nonneg (2 * Real.cos θ - η / 2)]
    · have hc1 := Real.neg_one_le_cos θ; have hc2 := Real.cos_le_one θ
      rcases le_or_gt 0 η with h0 | h0
      · rw [abs_of_nonneg h0] at h ⊢; nlinarith
      · rw [abs_of_neg h0] at h ⊢; nlinarith
  have hq_hi (θ : ℝ) : 4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2 ≤ U := by
    dsimp [U]; have hc1 := Real.neg_one_le_cos θ; have hc2 := Real.cos_le_one θ
    rcases le_or_gt 0 η with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith
    · rw [abs_of_neg h0]; nlinarith
  have hL_att : ∃ θ : ℝ, 4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2 = L := by
    dsimp [L]; split_ifs with h
    · refine ⟨Real.arccos (η / 4), ?_⟩
      have habs : |η / 4| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      rw [Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]; ring
    · rcases le_or_gt 0 η with h0 | h0
      · exact ⟨0, by rw [Real.cos_zero, abs_of_nonneg h0]; ring⟩
      · exact ⟨Real.pi, by rw [Real.cos_pi, abs_of_neg h0]; ring⟩
  have hU_att : ∃ θ : ℝ, 4 * Real.cos θ ^ 2 - 2 * η * Real.cos θ - 2 = U := by
    dsimp [U]; rcases le_or_gt 0 η with h0 | h0
    · exact ⟨Real.pi, by rw [Real.cos_pi, abs_of_nonneg h0]; ring⟩
    · exact ⟨0, by rw [Real.cos_zero, abs_of_neg h0]; ring⟩
  have hE_eq : E = -μ - t₂ * ζ := by dsimp [ζ]; field_simp [ht₂]; ring
  rcases lt_or_gt_of_ne ht₂ with ht_neg | ht_pos
  · have hinf : sInf (Set.range (dispersionRelR μ t₁ t₂ 1)) ≤ -μ - t₂ * L := by
      obtain ⟨θ, hθ⟩ := hL_att
      exact csInf_le ⟨-μ - t₂ * L, by rintro _ ⟨ϕ, rfl⟩; rw [hdisp]; nlinarith [hq_lo ϕ]⟩
        ⟨θ, by rw [hdisp, hθ]⟩
    have hsup : -μ - t₂ * U ≤ sSup (Set.range (dispersionRelR μ t₁ t₂ 1)) := by
      obtain ⟨θ, hθ⟩ := hU_att
      exact le_csSup ⟨-μ - t₂ * U, by rintro _ ⟨ϕ, rfl⟩; rw [hdisp]; nlinarith [hq_hi ϕ]⟩
        ⟨θ, by rw [hdisp, hθ]⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · have hinf : sInf (Set.range (dispersionRelR μ t₁ t₂ 1)) ≤ -μ - t₂ * U := by
      obtain ⟨θ, hθ⟩ := hU_att
      exact csInf_le ⟨-μ - t₂ * U, by rintro _ ⟨ϕ, rfl⟩; rw [hdisp]; nlinarith [hq_hi ϕ]⟩
        ⟨θ, by rw [hdisp, hθ]⟩
    have hsup : -μ - t₂ * L ≤ sSup (Set.range (dispersionRelR μ t₁ t₂ 1)) := by
      obtain ⟨θ, hθ⟩ := hL_att
      exact le_csSup ⟨-μ - t₂ * L, by rintro _ ⟨ϕ, rfl⟩; rw [hdisp]; nlinarith [hq_lo ϕ]⟩
        ⟨θ, by rw [hdisp, hθ]⟩
    exact ⟨by nlinarith, by nlinarith⟩

/-- The closed Tetranacci arrow region in `(η, ζ)` parameter space where both characteristic
wavevectors are real: `|η| ≤ 4`, `-2 - η^2 / 4 ≤ ζ ≤ 2 - 2 |η|`. -/
def InTetranacciArrow (η ζ : ℝ) : Prop :=
  |η| ≤ 4 ∧ -2 - η ^ 2 / 4 ≤ ζ ∧ ζ ≤ 2 - 2 * |η|

theorem inTetranacciArrow_def (η ζ : ℝ) :
    InTetranacciArrow η ζ ↔ |η| ≤ 4 ∧ -2 - η ^ 2 / 4 ≤ ζ ∧ ζ ≤ 2 - 2 * |η| := Iff.rfl

@[simp]
theorem inTetranacciArrow_iff (η ζ : ℝ) :
    InTetranacciArrow η ζ ↔ |η| ≤ 4 ∧ -2 - η ^ 2 / 4 ≤ ζ ∧ ζ ≤ 2 - 2 * |η| := Iff.rfl

/-- Exact algebraic characterization of `InTetranacciArrow`: `(η, ζ)` lies in the Tetranacci arrow
iff the reduced quadratic has two real roots `S₁, S₂ ∈ [-2, 2]`. -/
theorem inTetranacciArrow_iff_exists_real_roots (η ζ : ℝ) :
    InTetranacciArrow η ζ ↔
      ∃ S₁ S₂ : ℝ, S₁ + S₂ = η ∧ S₁ * S₂ = -(ζ + 2) ∧ |S₁| ≤ 2 ∧ |S₂| ≤ 2 := by
  rw [inTetranacciArrow_iff]
  constructor
  · rintro ⟨hη, hlo, hhi⟩
    set d := Real.sqrt (η ^ 2 + 4 * (ζ + 2))
    have hd_sq : d ^ 2 = η ^ 2 + 4 * (ζ + 2) := Real.sq_sqrt (by linarith)
    have hd_le : d ≤ 4 - |η| := by nlinarith [Real.sqrt_nonneg (η ^ 2 + 4 * (ζ + 2)), sq_abs η]
    refine ⟨(η + d) / 2, (η - d) / 2, by ring, by linear_combination -hd_sq / 4, ?_, ?_⟩
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le η d, abs_of_nonneg (Real.sqrt_nonneg (η ^ 2 + 4 * (ζ + 2)))]
    · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub η d, abs_of_nonneg (Real.sqrt_nonneg (η ^ 2 + 4 * (ζ + 2)))]
  · rintro ⟨S₁, S₂, hadd, hmul, h1, h2⟩
    obtain ⟨hd, hp, hm⟩ := vieta_quad_factors hadd hmul
    have h1' := abs_le.mp h1; have h2' := abs_le.mp h2
    refine ⟨by rw [← hadd]; linarith [abs_add_le S₁ S₂], by nlinarith [sq_nonneg (S₁ - S₂)], ?_⟩
    have h2p : 0 ≤ 2 - 2 * η - ζ := by rw [← hp]; nlinarith
    have h2m : 0 ≤ 2 + 2 * η - ζ := by rw [← hm]; nlinarith
    rcases le_or_gt 0 η with h0 | h0
    · rw [abs_of_nonneg h0]; linarith
    · rw [abs_of_neg h0]; linarith

/-- Exact trigonometric characterization of `InTetranacciArrow`: `(η, ζ)` lies in the Tetranacci
arrow iff there exist real wavevectors `k₁, k₂ : ℝ` solving the Vieta relations. -/
theorem inTetranacciArrow_iff_exists_real_wavevectors (η ζ : ℝ) :
    InTetranacciArrow η ζ ↔
      ∃ k₁ k₂ : ℝ, 2 * Real.cos k₁ + 2 * Real.cos k₂ = η ∧
        (2 * Real.cos k₁) * (2 * Real.cos k₂) = -(ζ + 2) := by
  rw [inTetranacciArrow_iff_exists_real_roots]
  constructor
  · rintro ⟨S₁, S₂, hadd, hmul, h1, h2⟩
    have c1 : 2 * Real.cos (Real.arccos (S₁ / 2)) = S₁ := by
      have := abs_le.mp h1; rw [Real.cos_arccos (by linarith) (by linarith)]; ring
    have c2 : 2 * Real.cos (Real.arccos (S₂ / 2)) = S₂ := by
      have := abs_le.mp h2; rw [Real.cos_arccos (by linarith) (by linarith)]; ring
    exact ⟨Real.arccos (S₁ / 2), Real.arccos (S₂ / 2), by rwa [c1, c2], by rwa [c1, c2]⟩
  · rintro ⟨k₁, k₂, hadd, hmul⟩
    refine ⟨2 * Real.cos k₁, 2 * Real.cos k₂, hadd, hmul, ?_, ?_⟩
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.abs_cos_le_one k₁]
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [Real.abs_cos_le_one k₂]

/-- Geometry of the Tetranacci arrow: upper tip at `(0, 2)` and linear flanking boundaries
`ζ = 2 - 2 * η` (`η ≥ 0`) and `ζ = 2 + 2 * η` (`η ≤ 0`). -/
theorem inTetranacciArrow_tip_and_flanks (η ζ : ℝ) :
    (InTetranacciArrow η ζ → ζ ≤ 2) ∧
      (InTetranacciArrow η 2 ↔ η = 0) ∧
      (0 ≤ η → (InTetranacciArrow η ζ ↔ η ≤ 4 ∧ -2 - η ^ 2 / 4 ≤ ζ ∧ ζ ≤ 2 - 2 * η)) ∧
      (η ≤ 0 → (InTetranacciArrow η ζ ↔ -4 ≤ η ∧ -2 - η ^ 2 / 4 ≤ ζ ∧ ζ ≤ 2 + 2 * η)) := by
  refine ⟨fun h ↦ by linarith [h.2.2, abs_nonneg η],
    ⟨fun h ↦ abs_eq_zero.mp (by linarith [h.2.2, abs_nonneg η]), fun h ↦ by subst h; norm_num⟩,
    fun h0 ↦ by rw [inTetranacciArrow_iff, abs_of_nonneg h0],
    fun h0 ↦ by rw [inTetranacciArrow_iff, abs_of_nonpos h0]; constructor <;> intro h <;>
      exact ⟨by linarith, h.2.1, by linarith⟩⟩

/-- Every point strictly inside the spectral enclosure but outside the Tetranacci arrow has one
real wavevector (`|S₁| < 2`) and one strictly complex wavevector (`2 < |S₂|`, forcing `k₂.im ≠ 0`
for every complex solution of `2 cos k₂ = S₂`). -/
theorem outside_tetranacciArrow_exists_real_and_complex_wavevector {η ζ : ℝ}
    (hlo : (if |η| ≤ 4 then -2 - η ^ 2 / 4 else 2 - 2 * |η|) < ζ)
    (hhi : ζ < 2 + 2 * |η|) (hout : ¬ InTetranacciArrow η ζ) :
    ∃ S₁ S₂ : ℝ, S₁ + S₂ = η ∧ S₁ * S₂ = -(ζ + 2) ∧
      |S₁| < 2 ∧ (∃ k₁ : ℝ, 2 * Real.cos k₁ = S₁) ∧
      2 < |S₂| ∧ ∀ k₂ : ℂ, 2 * Complex.cos k₂ = (S₂ : ℂ) → k₂.im ≠ 0 := by
  have hgt : 2 - 2 * |η| < ζ := by
    by_cases h4 : |η| ≤ 4
    · simp only [h4, ↓reduceIte] at hlo
      by_contra hle; push Not at hle; exact hout ⟨h4, hlo.le, hle⟩
    · simpa only [h4, ↓reduceIte] using hlo
  have hdisc_pos : 0 < η ^ 2 + 4 * (ζ + 2) := by nlinarith [sq_nonneg (|η| - 4), sq_abs η]
  set d := Real.sqrt (η ^ 2 + 4 * (ζ + 2))
  have hd_pos : 0 < d := Real.sqrt_pos.mpr hdisc_pos
  have hd_sq : d ^ 2 = η ^ 2 + 4 * (ζ + 2) := Real.sq_sqrt hdisc_pos.le
  have hmk (S₁ S₂ : ℝ) (hadd : S₁ + S₂ = η) (hmul : S₁ * S₂ = -(ζ + 2))
      (h1 : |S₁| < 2) (h2 : 2 < |S₂|) :
      ∃ S₁' S₂' : ℝ, S₁' + S₂' = η ∧ S₁' * S₂' = -(ζ + 2) ∧
        |S₁'| < 2 ∧ (∃ k₁ : ℝ, 2 * Real.cos k₁ = S₁') ∧
        2 < |S₂'| ∧ ∀ k₂ : ℂ, 2 * Complex.cos k₂ = (S₂' : ℂ) → k₂.im ≠ 0 := by
    refine ⟨S₁, S₂, hadd, hmul, h1, ⟨Real.arccos (S₁ / 2), ?_⟩, h2, fun k₂ hk₂ him ↦ ?_⟩
    · have := abs_lt.mp h1; rw [Real.cos_arccos (by linarith) (by linarith)]; ring
    · have hk_real : k₂ = (k₂.re : ℂ) := Complex.ext rfl (by simp [him])
      rw [hk_real, ← Complex.ofReal_cos] at hk₂
      have hS2_eq : 2 * Real.cos k₂.re = S₂ := Complex.ofReal_injective (by simpa using hk₂)
      have hle2 : |S₂| ≤ 2 := by
        rw [← hS2_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [Real.abs_cos_le_one k₂.re]
      linarith
  rcases le_or_gt 0 η with h0 | h0
  · rw [abs_of_nonneg h0] at hgt hhi
    set S₁ := (η - d) / 2; set S₂ := (η + d) / 2
    have hadd : S₁ + S₂ = η := by dsimp [S₁, S₂]; ring
    have hmul : S₁ * S₂ = -(ζ + 2) := by dsimp [S₁, S₂]; linear_combination -hd_sq / 4
    obtain ⟨_, hp, hm⟩ := vieta_quad_factors hadd hmul
    have hS1_lt_S2 : S₁ < S₂ := by dsimp [S₁, S₂]; linarith
    have hp_neg : (S₁ - 2) * (S₂ - 2) < 0 := by rw [hp]; linarith
    have hm_pos : 0 < (S₁ + 2) * (S₂ + 2) := by rw [hm]; linarith
    exact hmk S₁ S₂ hadd hmul (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)
      (by rw [abs_of_pos (by nlinarith)]; nlinarith)
  · rw [abs_of_neg h0] at hgt hhi
    set S₁ := (η + d) / 2; set S₂ := (η - d) / 2
    have hadd : S₁ + S₂ = η := by dsimp [S₁, S₂]; ring
    have hmul : S₁ * S₂ = -(ζ + 2) := by dsimp [S₁, S₂]; linear_combination -hd_sq / 4
    obtain ⟨_, hp, hm⟩ := vieta_quad_factors hadd hmul
    have hS2_lt_S1 : S₂ < S₁ := by dsimp [S₁, S₂]; linarith
    have hm_neg : (S₁ + 2) * (S₂ + 2) < 0 := by rw [hm]; linarith
    have hp_pos : 0 < (S₁ - 2) * (S₂ - 2) := by rw [hp]; linarith
    exact hmk S₁ S₂ hadd hmul (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩)
      (by rw [abs_of_neg (by nlinarith)]; nlinarith)

/-- Whenever `|t₁| > 4 |t₂|` (`t₂ ≠ 0`), every eigenvalue of `nnnChainMatrix N μ t₁ t₂` lies
outside the Tetranacci arrow and possesses one real wavevector and one strictly complex
wavevector. -/
theorem nnnChainMatrix_spectrum_outside_arrow_of_large_t1 {N : ℕ} {μ t₁ t₂ E : ℝ}
    (ht₂ : t₂ ≠ 0) (hlarge : 4 * |t₂| < |t₁|) (hE : E ∈ spectrum ℝ (nnnChainMatrix N μ t₁ t₂)) :
    let η := -t₁ / t₂
    let ζ := -(E + μ) / t₂
    ¬ InTetranacciArrow η ζ ∧
      ∃ S₁ S₂ : ℝ, S₁ + S₂ = η ∧ S₁ * S₂ = -(ζ + 2) ∧
        |S₁| < 2 ∧ (∃ k₁ : ℝ, 2 * Real.cos k₁ = S₁) ∧
        2 < |S₂| ∧ ∀ k₂ : ℂ, 2 * Complex.cos k₂ = (S₂ : ℂ) → k₂.im ≠ 0 := by
  intro η ζ
  have hη4 : 4 < |η| := by
    dsimp [η]; rw [abs_div, abs_neg, lt_div_iff₀ (abs_pos.mpr ht₂)]; exact hlarge
  have hout : ¬ InTetranacciArrow η ζ := fun h ↦ by linarith [h.1]
  obtain ⟨hlo, hhi⟩ := nnnChainMatrix_spectrum_enclosure ht₂ hE
  exact ⟨hout, outside_tetranacciArrow_exists_real_and_complex_wavevector hlo hhi hout⟩

end TetranacciArrowAndEnclosure

end Papers.arxiv_2208_10527
