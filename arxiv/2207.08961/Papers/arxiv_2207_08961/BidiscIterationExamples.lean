module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.IteratedScaling

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Algebra.MvPolynomial.Degrees

/-!
# Bidisc Iteration Examples (`c = -1` and `c = 1`)

This module formalizes both parts of the Section 3 bidisc example on
`bidiscExampleDenom = 2 - z₁ - z₂`:

1. For `c = -1`, every iterate `N ≥ 1` experiences a polydegree drop
   (`(1 - z₁) ^ (N - 1)` cancels from both numerator and denominator), reducing to the bidegree
   `(1, 1)` rational inner function with denominator
   `bidiscNegIterDenom N = 2^N - z₁ - (2^N - 1)z₂`.
2. For `c = 1`, the base rational inner function has local and global $z_2$-derivative
   integrability index `3 / 2` at `(1, 1)`, and its `2`-fold iterate has full polydegree `(2, 1)`
   with scaled integrability index `5 / 4` (`L^q` iff `q < 5 / 4`).

All declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* `bidiscNegIterDenom`, `bidiscNegIterDenom_def`,
  `sliceMatrixPoly_bidiscExampleDenom_neg_one_pow`, `iteratedSliceFun_bidiscExample_neg_one_eq`,
  `degreeOf_bidiscNegIterDenom_zero`, `degreeOf_bidiscNegIterDenom_one`,
  `isStableOnPolydisc_bidiscNegIterDenom`, `isAtoral_bidiscNegIterDenom`,
  `not_hasFullPolydegree_bidiscExample_neg_one`, `iteratedNum_bidiscExample_one_two`,
  `iteratedDenom_bidiscExample_one_two`, `hasFullPolydegree_bidiscExample_one_two`,
  `isGlobalLpDeriv_bidiscExample_one_iff`, `localDerivIntegrabilityIndex_bidiscExample_one`,
  `localDerivIntegrabilityIndex_bidiscExample_one_iter_two`,
  `isGlobalLpDeriv_bidiscExample_one_iter_two_iff`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Section 3 Example (`main.tex:225-231`): `bidiscNegIterDenom`,
  `iteratedSliceFun_bidiscExample_neg_one_eq`, `not_hasFullPolydegree_bidiscExample_neg_one`,
  `iteratedNum_bidiscExample_one_two`, `iteratedDenom_bidiscExample_one_two`,
  `hasFullPolydegree_bidiscExample_one_two`, `isGlobalLpDeriv_bidiscExample_one_iff`,
  `localDerivIntegrabilityIndex_bidiscExample_one`,
  `localDerivIntegrabilityIndex_bidiscExample_one_iter_two`,
  `isGlobalLpDeriv_bidiscExample_one_iter_two_iff`.
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

section BidiscExamples

private lemma star_mul_eq_one_of_norm_eq_one''' {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

private lemma finSuccEquiv'_last_rename_castSucc' {m : ℕ} (a : MvPolynomial (Fin m) ℂ) :
    finSuccEquiv' ℂ (Fin.last m) (rename Fin.castSucc a) = Polynomial.C a := by
  have h : rename Fin.castSucc a = (finSuccEquiv' ℂ (Fin.last m)).symm (Polynomial.C a) := by
    rw [finSuccEquiv'_symm_C, Fin.succAbove_last]
  rw [h, AlgEquiv.apply_symm_apply]

private lemma snoc_polydiscChar_zero_one :
    Fin.snoc (polydiscChar (0 : Fin 1 → AddCircle (1 : ℝ))) (1 : ℂ) =
      fun _ : Fin 2 ↦ (1 : ℂ) := by
  ext i
  cases i using Fin.lastCases with
  | last => exact Fin.snoc_last _ _
  | cast j => simp

private lemma degreeOf_bidiscExampleDenom_zero : bidiscExampleDenom.degreeOf 0 = 1 := by
  have hle : bidiscExampleDenom.degreeOf 0 ≤ 1 := by
    rw [bidiscExampleDenom_def]
    refine (degreeOf_sub_le 0 _ _).trans (max_le ((degreeOf_sub_le 0 _ _).trans ?_) ?_)
    · rw [degreeOf_C, degreeOf_X]; simp
    · rw [degreeOf_X_of_ne (by decide)]; simp
  have hge : 1 ≤ bidiscExampleDenom.degreeOf 0 := by
    have hcoeff : bidiscExampleDenom.coeff (Finsupp.single 0 1) = -1 := by
      rw [bidiscExampleDenom_def, coeff_sub, coeff_sub, coeff_C, coeff_X, coeff_X]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have hs1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro h; exact h10 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
      have h0s : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [h0s, hs1]
    calc (1 : ℕ) = (Finsupp.single (0 : Fin 2) 1) 0 := by simp
      _ ≤ bidiscExampleDenom.degreeOf 0 :=
        monomial_le_degreeOf 0 (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
  exact le_antisymm hle hge

private lemma slicePoly₁_bidiscExampleDenom :
    slicePoly₁ bidiscExampleDenom = C 2 - X 0 := by
  have heq : bidiscExampleDenom =
      rename Fin.castSucc (C 2 - X 0) + X (Fin.last 1) * rename Fin.castSucc (-1) := by
    rw [bidiscExampleDenom_def, show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp; ring
  rw [heq]; exact slicePoly₁_rename_add_X_mul_rename _ _

private lemma slicePoly₂_bidiscExampleDenom :
    slicePoly₂ bidiscExampleDenom = -1 := by
  have heq : bidiscExampleDenom =
      rename Fin.castSucc (C 2 - X 0) + X (Fin.last 1) * rename Fin.castSucc (-1) := by
    rw [bidiscExampleDenom_def, show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp; ring
  rw [heq]; exact slicePoly₂_rename_add_X_mul_rename _ _

private lemma sliceRefl₁_bidiscExampleDenom :
    sliceRefl₁ bidiscExampleDenom = C 2 * X 0 - 1 := by
  have h1 : bidiscExampleDenom.reflection =
      rename Fin.castSucc (sliceRefl₂ bidiscExampleDenom) +
        X (Fin.last 1) * rename Fin.castSucc (sliceRefl₁ bidiscExampleDenom) :=
    reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁
      isFiniteSingularityPoly_bidiscExampleDenom.2.2.2.1
  have h2 : bidiscExampleDenom.reflection =
      rename Fin.castSucc (-X 0) + X (Fin.last 1) * rename Fin.castSucc (C 2 * X 0 - 1) := by
    rw [reflection_bidiscExampleDenom, show (1 : Fin 2) = Fin.last 1 from rfl,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl]
    simp only [map_neg, map_sub, map_mul, map_one, rename_X, rename_C]
    ring
  have h := congrArg slicePoly₂ (h1.symm.trans h2)
  rwa [slicePoly₂_rename_add_X_mul_rename, slicePoly₂_rename_add_X_mul_rename] at h

private lemma sliceRefl₂_bidiscExampleDenom :
    sliceRefl₂ bidiscExampleDenom = -X 0 := by
  have h1 : bidiscExampleDenom.reflection =
      rename Fin.castSucc (sliceRefl₂ bidiscExampleDenom) +
        X (Fin.last 1) * rename Fin.castSucc (sliceRefl₁ bidiscExampleDenom) :=
    reflection_eq_sliceRefl₂_add_X_mul_sliceRefl₁
      isFiniteSingularityPoly_bidiscExampleDenom.2.2.2.1
  have h2 : bidiscExampleDenom.reflection =
      rename Fin.castSucc (-X 0) + X (Fin.last 1) * rename Fin.castSucc (C 2 * X 0 - 1) := by
    rw [reflection_bidiscExampleDenom, show (1 : Fin 2) = Fin.last 1 from rfl,
      show (0 : Fin 2) = Fin.castSucc 0 from rfl]
    simp only [map_neg, map_sub, map_mul, map_one, rename_X, rename_C]
    ring
  have h := congrArg slicePoly₁ (h1.symm.trans h2)
  rwa [slicePoly₁_rename_add_X_mul_rename, slicePoly₁_rename_add_X_mul_rename] at h

/-- The reduced bidegree `(1, 1)` denominator `2^N - z₀ - (2^N - 1) z₁` for the $N$-fold
iterate of `ratInner bidiscExampleDenom (-1) 0`. -/
noncomputable def bidiscNegIterDenom (N : ℕ) : MvPolynomial (Fin 2) ℂ :=
  C ((2 : ℂ) ^ N) - X 0 - C ((2 : ℂ) ^ N - 1) * X 1

theorem bidiscNegIterDenom_def (N : ℕ) :
    bidiscNegIterDenom N = C ((2 : ℂ) ^ N) - X 0 - C ((2 : ℂ) ^ N - 1) * X 1 := by rfl

/-- Exact factored matrix power for `sliceMatrixPoly bidiscExampleDenom (-1)`:
for all `k : ℕ`, `(sliceMatrixPoly bidiscExampleDenom (-1)) ^ (k + 1)` carries the common
factor `(1 - X 0) ^ k` across all four entries. -/
theorem sliceMatrixPoly_bidiscExampleDenom_neg_one_pow (k : ℕ) :
    sliceMatrixPoly bidiscExampleDenom (-1) ^ (k + 1) =
      (1 - X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) ^ k •
        (Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => 1 - C ((2 : ℂ) ^ (k + 1)) * X 0
          | 0, 1 => C ((2 : ℂ) ^ (k + 1) - 1) * X 0
          | 1, 0 => -C ((2 : ℂ) ^ (k + 1) - 1)
          | 1, 1 => C ((2 : ℂ) ^ (k + 1)) - X 0) :
          Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 1) ℂ)) := by
  induction k with
  | zero =>
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.of_apply, slicePoly₁_bidiscExampleDenom,
        slicePoly₂_bidiscExampleDenom, sliceRefl₁_bidiscExampleDenom,
        sliceRefl₂_bidiscExampleDenom, map_ofNat] <;> ring
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ', ih, mul_smul_comm,
      pow_succ (1 - X (0 : Fin 1) : MvPolynomial (Fin 1) ℂ) k, mul_smul]
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      smul_eq_mul, smul_eq_mul]
    congr 1
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, sliceMatrixPoly_zero_zero, sliceMatrixPoly_zero_one,
        sliceMatrixPoly_one_zero, sliceMatrixPoly_one_one, slicePoly₁_bidiscExampleDenom,
        slicePoly₂_bidiscExampleDenom, sliceRefl₁_bidiscExampleDenom,
        sliceRefl₂_bidiscExampleDenom, map_neg, map_one, map_sub,
        map_pow, map_ofNat] <;> ring

private lemma reflection_bidiscNegIterDenom {N : ℕ} (hN : 1 ≤ N) :
    (bidiscNegIterDenom N).reflection =
      C ((2 : ℂ) ^ N) * X 0 * X 1 - C ((2 : ℂ) ^ N - 1) * X 0 - X 1 := by
  have h2N : (2 : ℂ) ^ N - 1 ≠ 0 := by
    intro h0
    have hnorm : ‖(2 : ℂ) ^ N‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
    rw [norm_pow, Complex.norm_ofNat] at hnorm
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
    linarith
  have hd0 : (bidiscNegIterDenom N).degreeOf 0 = 1 := by
    have hle : (bidiscNegIterDenom N).degreeOf 0 ≤ 1 := by
      rw [bidiscNegIterDenom_def]
      refine (degreeOf_sub_le 0 _ _).trans (max_le ((degreeOf_sub_le 0 _ _).trans ?_) ?_)
      · rw [degreeOf_C, degreeOf_X]; simp
      · exact (degreeOf_mul_le 0 _ _).trans
          (by rw [degreeOf_C, degreeOf_X_of_ne (by decide)]; simp)
    have hge : 1 ≤ (bidiscNegIterDenom N).degreeOf 0 := by
      have hcoeff : (bidiscNegIterDenom N).coeff (Finsupp.single 0 1) = -1 := by
        rw [bidiscNegIterDenom_def, coeff_sub, coeff_sub, coeff_C, coeff_X, coeff_C_mul, coeff_X]
        have h01 : (1 : Fin 2) ≠ 0 := by decide
        have hs1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
          intro h; exact h01 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
        have h0s : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        simp [h0s, hs1]
      calc (1 : ℕ) = (Finsupp.single (0 : Fin 2) 1) 0 := by simp
        _ ≤ (bidiscNegIterDenom N).degreeOf 0 :=
          monomial_le_degreeOf 0 (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
    exact le_antisymm hle hge
  have hd1 : (bidiscNegIterDenom N).degreeOf 1 = 1 := by
    have hle : (bidiscNegIterDenom N).degreeOf 1 ≤ 1 := by
      rw [bidiscNegIterDenom_def]
      refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans ?_) ?_)
      · rw [degreeOf_C, degreeOf_X_of_ne (by decide)]; simp
      · exact (degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp)
    have hge : 1 ≤ (bidiscNegIterDenom N).degreeOf 1 := by
      have hcoeff : (bidiscNegIterDenom N).coeff (Finsupp.single 1 1) = -((2 : ℂ) ^ N - 1) := by
        rw [bidiscNegIterDenom_def, coeff_sub, coeff_sub, coeff_C, coeff_X, coeff_C_mul, coeff_X]
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        have hs0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h; exact h01 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)
        have h0s : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
        simp [h0s, hs0]
      calc (1 : ℕ) = (Finsupp.single (1 : Fin 2) 1) 1 := by simp
        _ ≤ (bidiscNegIterDenom N).degreeOf 1 :=
          monomial_le_degreeOf 1 (mem_support_iff.mpr (by rw [hcoeff]; exact neg_ne_zero.mpr h2N))
    exact le_antisymm hle hge
  refine eq_of_eval_eq_on_polytorus fun ζ hζ ↦ ?_
  have h0c := star_mul_eq_one_of_norm_eq_one''' (mem_polytorus_iff.mp hζ 0)
  have h1c := star_mul_eq_one_of_norm_eq_one''' (mem_polytorus_iff.mp hζ 1)
  rw [eval_reflection_polytorus _ hζ, Fin.prod_univ_two, hd0, hd1, pow_one, pow_one,
    bidiscNegIterDenom_def]
  simp only [map_sub, map_mul, eval_C, eval_X, star_sub, star_mul', star_pow, star_ofNat, star_one]
  linear_combination -(ζ 1 * ((2 : ℂ) ^ N - 1) * ζ 0 * h1c) - ζ 0 * ζ 1 * h0c +
    (ζ 1 * ((2 : ℂ) ^ N - 1) * ζ 0 * h1c + ζ 0 * ζ 1 * h0c) -
    ζ 1 * h0c - ((2 : ℂ) ^ N - 1) * ζ 0 * h1c

/-- For every `N`, `bidiscNegIterDenom N` has degree `1` in variable `0`. -/
theorem degreeOf_bidiscNegIterDenom_zero (N : ℕ) :
    (bidiscNegIterDenom N).degreeOf 0 = 1 := by
  have hle : (bidiscNegIterDenom N).degreeOf 0 ≤ 1 := by
    rw [bidiscNegIterDenom_def]
    refine (degreeOf_sub_le 0 _ _).trans (max_le ((degreeOf_sub_le 0 _ _).trans ?_) ?_)
    · rw [degreeOf_C, degreeOf_X]; simp
    · exact (degreeOf_mul_le 0 _ _).trans
        (by rw [degreeOf_C, degreeOf_X_of_ne (by decide)]; simp)
  have hge : 1 ≤ (bidiscNegIterDenom N).degreeOf 0 := by
    have hcoeff : (bidiscNegIterDenom N).coeff (Finsupp.single 0 1) = -1 := by
      rw [bidiscNegIterDenom_def, coeff_sub, coeff_sub, coeff_C, coeff_X, coeff_C_mul, coeff_X]
      have h01 : (1 : Fin 2) ≠ 0 := by decide
      have hs1 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 1 := by
        intro h; exact h01 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h)
      have h0s : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [h0s, hs1]
    calc (1 : ℕ) = (Finsupp.single (0 : Fin 2) 1) 0 := by simp
      _ ≤ (bidiscNegIterDenom N).degreeOf 0 :=
        monomial_le_degreeOf 0 (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
  exact le_antisymm hle hge

/-- For every `N ≥ 1`, `bidiscNegIterDenom N` has degree `1` in variable `1`. -/
theorem degreeOf_bidiscNegIterDenom_one {N : ℕ} (hN : 1 ≤ N) :
    (bidiscNegIterDenom N).degreeOf 1 = 1 := by
  have h2N : (2 : ℂ) ^ N - 1 ≠ 0 := by
    intro h0
    have hnorm : ‖(2 : ℂ) ^ N‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
    rw [norm_pow, Complex.norm_ofNat] at hnorm
    have hge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
    linarith
  have hle : (bidiscNegIterDenom N).degreeOf 1 ≤ 1 := by
    rw [bidiscNegIterDenom_def]
    refine (degreeOf_sub_le 1 _ _).trans (max_le ((degreeOf_sub_le 1 _ _).trans ?_) ?_)
    · rw [degreeOf_C, degreeOf_X_of_ne (by decide)]; simp
    · exact (degreeOf_mul_le 1 _ _).trans (by rw [degreeOf_C, degreeOf_X]; simp)
  have hge : 1 ≤ (bidiscNegIterDenom N).degreeOf 1 := by
    have hcoeff : (bidiscNegIterDenom N).coeff (Finsupp.single 1 1) = -((2 : ℂ) ^ N - 1) := by
      rw [bidiscNegIterDenom_def, coeff_sub, coeff_sub, coeff_C, coeff_X, coeff_C_mul, coeff_X]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hs0 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
        intro h; exact h01 (by simpa using congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h)
      have h0s : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      simp [h0s, hs0]
    calc (1 : ℕ) = (Finsupp.single (1 : Fin 2) 1) 1 := by simp
      _ ≤ (bidiscNegIterDenom N).degreeOf 1 :=
        monomial_le_degreeOf 1 (mem_support_iff.mpr (by rw [hcoeff]; exact neg_ne_zero.mpr h2N))
  exact le_antisymm hle hge

/-- For every `N ≥ 1`, `bidiscNegIterDenom N` is polydisc-stable. -/
theorem isStableOnPolydisc_bidiscNegIterDenom {N : ℕ} (hN : 1 ≤ N) :
    (bidiscNegIterDenom N).IsStableOnPolydisc := by
  intro z hz h0
  rw [bidiscNegIterDenom_def] at h0
  simp only [map_sub, map_mul, eval_C, eval_X] at h0
  have h0_lt : ‖z 0‖ < 1 := mem_unitPolydisc_iff.mp hz 0
  have h1_lt : ‖z 1‖ < 1 := mem_unitPolydisc_iff.mp hz 1
  have h2N_ge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
  have hsum : (2 : ℂ) ^ N = z 0 + ((2 : ℂ) ^ N - 1) * z 1 := by linear_combination h0
  have hnorm_lhs : ‖(2 : ℂ) ^ N‖ = (2 : ℝ) ^ N := by rw [norm_pow, Complex.norm_ofNat]
  have hnorm_sub : ‖(2 : ℂ) ^ N - 1‖ = (2 : ℝ) ^ N - 1 := by
    have hcast : ((2 : ℂ) ^ N - 1) = (((2 : ℝ) ^ N - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have htri : ‖(2 : ℂ) ^ N‖ ≤ ‖z 0‖ + ‖((2 : ℂ) ^ N - 1) * z 1‖ := by
    have hnorm_eq : ‖(2 : ℂ) ^ N‖ = ‖z 0 + ((2 : ℂ) ^ N - 1) * z 1‖ := congrArg norm hsum
    exact hnorm_eq.trans_le (norm_add_le _ _)
  rw [hnorm_lhs, norm_mul, hnorm_sub] at htri
  nlinarith [h0_lt, h1_lt, h2N_ge]

/-- For every `N ≥ 1`, `bidiscNegIterDenom N` is atoral. -/
theorem isAtoral_bidiscNegIterDenom {N : ℕ} (hN : 1 ≤ N) :
    (bidiscNegIterDenom N).IsAtoral := by
  have h2N_ge : (2 : ℝ) ≤ (2 : ℝ) ^ N := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN
  have h2N_ne : (2 : ℂ) ^ N - 1 ≠ 0 := by
    intro h0
    have hn : ‖(2 : ℂ) ^ N‖ = 1 := by rw [sub_eq_zero.mp h0, norm_one]
    rw [norm_pow, Complex.norm_ofNat] at hn; linarith
  let e := finSuccEquiv' ℂ (Fin.last 1)
  have hQ : e (bidiscNegIterDenom N) =
      Polynomial.C (C ((2 : ℂ) ^ N) - X 0) +
        Polynomial.C (-C ((2 : ℂ) ^ N - 1)) * Polynomial.X := by
    have heq : bidiscNegIterDenom N = rename Fin.castSucc (C ((2 : ℂ) ^ N) - X 0) +
        X (Fin.last 1) * rename Fin.castSucc (-C ((2 : ℂ) ^ N - 1)) := by
      rw [bidiscNegIterDenom_def, show (Fin.last 1 : Fin 2) = 1 from rfl]
      simp; ring
    rw [heq, map_add, map_mul, finSuccEquiv'_last_rename_castSucc',
      finSuccEquiv'_last_rename_castSucc', finSuccEquiv'_X_self]; ring
  have hdegQ : (e (bidiscNegIterDenom N)).natDegree = 1 := by
    have hlead : (-C ((2 : ℂ) ^ N - 1) : MvPolynomial (Fin 1) ℂ) ≠ 0 :=
      neg_ne_zero.mpr (C_ne_zero.mpr h2N_ne)
    rw [hQ, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ hlead
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ hlead]; exact zero_lt_one
  have hlead_unit : IsUnit (e (bidiscNegIterDenom N)).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hdegQ, hQ]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, one_ne_zero,
      ↓reduceIte, zero_add]
    refine isUnit_iff_exists_inv.mpr ⟨C (-((2 : ℂ) ^ N - 1)⁻¹), ?_⟩
    rw [map_neg, neg_mul_neg, ← map_mul, mul_inv_cancel₀ h2N_ne, map_one]
  intro g hg_den hg_refl
  have hG_dvd : e g ∣ e (bidiscNegIterDenom N) := map_dvd e hg_den
  obtain ⟨H, hH⟩ := hG_dvd
  have hG0 : e g ≠ 0 := fun h0 ↦
    (isStableOnPolydisc_bidiscNegIterDenom hN).ne_zero (e.injective (by simp [hH, h0]))
  have hH0 : H ≠ 0 := fun h0 ↦
    (isStableOnPolydisc_bidiscNegIterDenom hN).ne_zero (e.injective (by simp [hH, h0]))
  have hdeg_sum : (e g).natDegree + H.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hG0 hH0, ← hH, hdegQ]
  have hlead_mul :
      (e g).leadingCoeff * H.leadingCoeff = (e (bidiscNegIterDenom N)).leadingCoeff := by
    rw [← Polynomial.leadingCoeff_mul, ← hH]
  rcases (by omega : (e g).natDegree = 0 ∨ H.natDegree = 0) with hG_deg | hH_deg
  · have hGC : e g = Polynomial.C (e g).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hG_deg]; exact Polynomial.eq_C_of_natDegree_eq_zero hG_deg
    have hGu : IsUnit (e g) := by
      rw [hGC]
      exact (isUnit_of_mul_isUnit_left (hlead_mul.symm ▸ hlead_unit)).map Polynomial.C
    simpa using hGu.map e.symm
  · exfalso
    have hHC : H = Polynomial.C H.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hH_deg]; exact Polynomial.eq_C_of_natDegree_eq_zero hH_deg
    have hu : IsUnit H := by
      rw [hHC]
      exact (isUnit_of_mul_isUnit_right (hlead_mul.symm ▸ hlead_unit)).map Polynomial.C
    have hdvd_refl : bidiscNegIterDenom N ∣ (bidiscNegIterDenom N).reflection := by
      have hdg : bidiscNegIterDenom N ∣ g := by
        obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hu
        refine ⟨e.symm u, e.injective ?_⟩
        rw [map_mul, AlgEquiv.apply_symm_apply, hH, mul_assoc, hu', mul_one]
      exact hdg.trans hg_refl
    let z : Fin 2 → ℂ := ![((2 : ℂ) ^ N), 0]
    have hz_den : eval z (bidiscNegIterDenom N) = 0 := by
      simp [bidiscNegIterDenom_def, z]
    have hz_refl : eval z (bidiscNegIterDenom N).reflection = 0 := by
      obtain ⟨k, hk⟩ := hdvd_refl
      rw [hk, map_mul, hz_den, zero_mul]
    rw [reflection_bidiscNegIterDenom hN] at hz_refl
    simp only [map_sub, map_mul, eval_C, eval_X, z, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_sub, sub_zero] at hz_refl
    have hprod0 : ((2 : ℂ) ^ N - 1) * (2 : ℂ) ^ N = 0 := neg_eq_zero.mp hz_refl
    exact (mul_eq_zero.mp hprod0).elim h2N_ne (pow_ne_zero N two_ne_zero)

/-- **Section 3 Example (first part)**: for `c = -1`, every iterate `N ≥ 1` of
`ratInner bidiscExampleDenom (-1) 0` reduces on `unitPolydisc 2` to the bidegree `(1, 1)`
rational inner function `ratInner (bidiscNegIterDenom N) (-1) 0`. -/
theorem iteratedSliceFun_bidiscExample_neg_one_eq {N : ℕ} (hN : 1 ≤ N)
    {z : Fin 2 → ℂ} (hz : z ∈ unitPolydisc 2) :
    iteratedSliceFun (ratInner bidiscExampleDenom (-1) 0) N z =
      ratInner (bidiscNegIterDenom N) (-1) 0 z := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hM := sliceMatrixPoly_bidiscExampleDenom_neg_one_pow k
  have hden : iteratedDenom bidiscExampleDenom (-1) (k + 1) =
      (1 - X 0) ^ k * bidiscNegIterDenom (k + 1) := by
    rw [iteratedDenom_def, hM, show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, map_mul, map_pow, map_sub,
      map_neg, map_one, rename_X, bidiscNegIterDenom_def, Fin.castSucc_zero, map_ofNat]
    ring
  have hnum : iteratedNum bidiscExampleDenom (-1) (k + 1) =
      (1 - X 0) ^ k * (C (-1) * (bidiscNegIterDenom (k + 1)).reflection) := by
    rw [iteratedNum_def, hM, reflection_bidiscNegIterDenom (Nat.succ_pos k),
      show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, map_mul, map_pow, map_sub,
      map_neg, map_one, rename_X, Fin.castSucc_zero, map_ofNat, Nat.succ_eq_add_one]
    ring
  have hfac_ne : eval z ((1 - X 0 : MvPolynomial (Fin 2) ℂ) ^ k) ≠ 0 := by
    rw [map_pow]
    refine pow_ne_zero k fun h0 ↦ ?_
    simp only [map_sub, map_one, eval_X] at h0
    have hnorm : ‖z 0‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    linarith [mem_unitPolydisc_iff.mp hz 0]
  rw [iteratedSliceFun_eq_eval_div_of_mem_unitPolydisc isFiniteSingularityPoly_bidiscExampleDenom
      (by norm_num) (k + 1) hz, hnum, hden,
    map_mul (eval z) ((1 - X 0) ^ k), map_mul (eval z) ((1 - X 0) ^ k),
    mul_div_mul_left _ _ hfac_ne, ratInner_apply, map_mul, eval_C]
  simp

/-- For `c = -1` and every `N ≥ 2`, `bidiscExampleDenom` experiences a polydegree drop
(`¬ HasFullPolydegree bidiscExampleDenom (-1) N`). -/
theorem not_hasFullPolydegree_bidiscExample_neg_one {N : ℕ} (hN : 2 ≤ N) :
    ¬ HasFullPolydegree bidiscExampleDenom (-1) N := by
  intro hfull
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hM := sliceMatrixPoly_bidiscExampleDenom_neg_one_pow (k + 1)
  have hden : iteratedDenom bidiscExampleDenom (-1) (k + 2) =
      (1 - X 0) ^ (k + 1) * bidiscNegIterDenom (k + 2) := by
    rw [iteratedDenom_def, hM, show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, map_mul, map_pow, map_sub,
      map_neg, map_one, rename_X, bidiscNegIterDenom_def, Fin.castSucc_zero, map_ofNat]
    ring
  have hnum : iteratedNum bidiscExampleDenom (-1) (k + 2) =
      (1 - X 0) ^ (k + 1) * (C (-1) * (bidiscNegIterDenom (k + 2)).reflection) := by
    rw [iteratedNum_def, hM, reflection_bidiscNegIterDenom (by omega),
      show (Fin.last 1 : Fin 2) = 1 from rfl]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, map_mul, map_pow, map_sub,
      map_neg, map_one, rename_X, Fin.castSucc_zero, map_ofNat]
    ring
  have hdvd_num :
      (1 - X 0 : MvPolynomial (Fin 2) ℂ) ∣ iteratedNum bidiscExampleDenom (-1) (k + 2) := by
    rw [hnum, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hdvd_den :
      (1 - X 0 : MvPolynomial (Fin 2) ℂ) ∣ iteratedDenom bidiscExampleDenom (-1) (k + 2) := by
    rw [hden, pow_succ']; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hu : IsUnit (1 - X 0 : MvPolynomial (Fin 2) ℂ) :=
    (hasFullPolydegree_iff.mp hfull).1 hdvd_num hdvd_den
  have h0 : eval (fun _ : Fin 2 ↦ (1 : ℂ)) (1 - X 0 : MvPolynomial (Fin 2) ℂ) = 0 := by simp
  exact not_isUnit_zero (h0 ▸ hu.map (eval _))

/-- Exact polynomial numerator of the $2$-fold iterate of `ratInner bidiscExampleDenom 1 0`. -/
theorem iteratedNum_bidiscExample_one_two :
    iteratedNum bidiscExampleDenom 1 2 =
      C 4 * X 0 ^ 2 * X 1 - X 0 ^ 2 - C 3 * X 0 * X 1 - X 0 + X 1 := by
  rw [iteratedNum_def, sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    show (Fin.last 1 : Fin 2) = 1 from rfl]
  simp only [Fin.isValue, sliceMatrixPoly_zero_zero, sliceMatrixPoly_zero_one,
    sliceMatrixPoly_one_zero, sliceMatrixPoly_one_one, slicePoly₁_bidiscExampleDenom,
    slicePoly₂_bidiscExampleDenom, sliceRefl₁_bidiscExampleDenom,
    sliceRefl₂_bidiscExampleDenom, map_add, map_mul, map_sub, map_neg, map_one, rename_X,
    Fin.castSucc_zero, map_ofNat]
  ring

/-- Exact polynomial denominator of the $2$-fold iterate of `ratInner bidiscExampleDenom 1 0`. -/
theorem iteratedDenom_bidiscExample_one_two :
    iteratedDenom bidiscExampleDenom 1 2 =
      C 4 - C 3 * X 0 - X 1 - X 0 * X 1 + X 0 ^ 2 := by
  rw [iteratedDenom_def, sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two,
    show (Fin.last 1 : Fin 2) = 1 from rfl]
  simp only [Fin.isValue, sliceMatrixPoly_zero_zero, sliceMatrixPoly_zero_one,
    sliceMatrixPoly_one_zero, sliceMatrixPoly_one_one, slicePoly₁_bidiscExampleDenom,
    slicePoly₂_bidiscExampleDenom, sliceRefl₁_bidiscExampleDenom,
    sliceRefl₂_bidiscExampleDenom, map_add, map_mul, map_sub, map_neg, map_one, rename_X,
    Fin.castSucc_zero, map_ofNat]
  ring

/-- The $2$-fold iterate of `ratInner bidiscExampleDenom 1 0` has full polydegree `(2, 1)`. -/
theorem hasFullPolydegree_bidiscExample_one_two :
    HasFullPolydegree bidiscExampleDenom 1 2 := by
  have hX01 : (X (0 : Fin 2) * X 1 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 := by
    simp only [X, monomial_mul_monomial, one_mul]
  have hX02 : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 2) 1 := by
    rw [sq]
    simp only [X, monomial_mul_monomial, one_mul, ← Finsupp.single_add]
  have hd0 : (iteratedDenom bidiscExampleDenom 1 2).degreeOf 0 = 2 := by
    refine le_antisymm ?_ ?_
    · simpa [degreeOf_bidiscExampleDenom_zero] using
        degreeOf_iteratedDenom_castSucc_le bidiscExampleDenom 1 2 0
    · have hcoeff : (iteratedDenom bidiscExampleDenom 1 2).coeff (Finsupp.single 0 2) = 1 := by
        rw [iteratedDenom_bidiscExample_one_two, hX01, hX02]
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_C, coeff_C_mul,
          coeff_X, coeff_monomial]
        have h1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        have h2 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
        have h3 : Finsupp.single (1 : Fin 2) 1 ≠ Finsupp.single 0 2 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
        have h4 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 0 2 := by
          intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
        simp [h1, h2, h3, h4]
      calc (2 : ℕ) = (Finsupp.single (0 : Fin 2) 2) 0 := by simp
        _ ≤ (iteratedDenom bidiscExampleDenom 1 2).degreeOf 0 :=
          monomial_le_degreeOf 0 (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
  have hd1 : (iteratedDenom bidiscExampleDenom 1 2).degreeOf (Fin.last 1) = 1 := by
    refine le_antisymm (degreeOf_iteratedDenom_last_le _ _ _) ?_
    have hcoeff : (iteratedDenom bidiscExampleDenom 1 2).coeff (Finsupp.single 1 1) = -1 := by
      rw [iteratedDenom_bidiscExample_one_two, hX01, hX02]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_sub, coeff_C, coeff_C_mul,
        coeff_X, coeff_monomial]
      have h1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 1) h; simp at this
      have h2 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have h4 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      have h5 : Finsupp.single (0 : Fin 2) 2 ≠ Finsupp.single 1 1 := by
        intro h; have := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h; simp at this
      simp [h1, h2, h4, h5]
    calc (1 : ℕ) = (Finsupp.single (1 : Fin 2) 1) 1 := by simp
      _ ≤ (iteratedDenom bidiscExampleDenom 1 2).degreeOf 1 :=
        monomial_le_degreeOf 1 (mem_support_iff.mpr (by rw [hcoeff]; norm_num))
  rw [hasFullPolydegree_iff]
  refine ⟨?_, fun i ↦ by fin_cases i; simpa [degreeOf_bidiscExampleDenom_zero] using hd0, hd1⟩
  let e := finSuccEquiv' ℂ (Fin.last 1)
  let a : MvPolynomial (Fin 1) ℂ := -X 0 - 1
  let b : MvPolynomial (Fin 1) ℂ := X 0 ^ 2 - C 3 * X 0 + C 4
  have hbez : (X 0 - C 4) * a + b = C 8 := by
    dsimp [a, b]; simp only [map_ofNat]; ring
  have hQ : e (iteratedDenom bidiscExampleDenom 1 2) =
      Polynomial.C b + Polynomial.C a * Polynomial.X := by
    have heq : iteratedDenom bidiscExampleDenom 1 2 =
        rename Fin.castSucc b + X (Fin.last 1) * rename Fin.castSucc a := by
      rw [iteratedDenom_bidiscExample_one_two, show (Fin.last 1 : Fin 2) = 1 from rfl]
      dsimp [a, b]
      simp [Fin.castSucc_zero]; ring
    rw [heq, map_add, map_mul, finSuccEquiv'_last_rename_castSucc',
      finSuccEquiv'_last_rename_castSucc', finSuccEquiv'_X_self]; ring
  have ha_ne : a ≠ 0 := fun h0 ↦ by
    have := congrArg (eval 0) h0; simp [a] at this
  have hdegQ : (e (iteratedDenom bidiscExampleDenom 1 2)).natDegree = 1 := by
    rw [hQ, add_comm, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact Polynomial.natDegree_C_mul_X _ ha_ne
    · rw [Polynomial.natDegree_C, Polynomial.natDegree_C_mul_X _ ha_ne]; exact zero_lt_one
  have hdvd_C8_of_C {h : MvPolynomial (Fin 1) ℂ}
      (hdvd : Polynomial.C h ∣ e (iteratedDenom bidiscExampleDenom 1 2)) : IsUnit h := by
    obtain ⟨K, hK⟩ := hdvd
    have hca : h ∣ a := ⟨K.coeff 1, by
      have h1 := congrArg (fun P : Polynomial (MvPolynomial (Fin 1) ℂ) ↦ P.coeff 1) hK
      rw [hQ] at h1; simpa using h1⟩
    have hcb : h ∣ b := ⟨K.coeff 0, by
      have h0 := congrArg (fun P : Polynomial (MvPolynomial (Fin 1) ℂ) ↦ P.coeff 0) hK
      rw [hQ] at h0; simpa using h0⟩
    have h8 : h ∣ C 8 := by
      rw [← hbez]; exact dvd_add (dvd_mul_of_dvd_right hca _) hcb
    exact isUnit_of_dvd_unit h8
      (isUnit_iff_exists_inv.mpr ⟨C (1 / 8), by rw [← map_mul]; norm_num⟩)
  intro g hg_num hg_den
  obtain ⟨H, hH⟩ := map_dvd e hg_den
  have hQ_ne : e (iteratedDenom bidiscExampleDenom 1 2) ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.natDegree_zero] at hdegQ; exact one_ne_zero hdegQ.symm
  have hG0 : e g ≠ 0 := fun h0 ↦ hQ_ne (by rw [hH, h0, zero_mul])
  have hH0 : H ≠ 0 := fun h0 ↦ hQ_ne (by rw [hH, h0, mul_zero])
  have hdeg_sum : (e g).natDegree + H.natDegree = 1 := by
    rw [← Polynomial.natDegree_mul hG0 hH0, ← hH, hdegQ]
  rcases (by omega : (e g).natDegree = 0 ∨ H.natDegree = 0) with hG_deg | hH_deg
  · have hGC : e g = Polynomial.C (e g).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hG_deg]; exact Polynomial.eq_C_of_natDegree_eq_zero hG_deg
    have hu : IsUnit (e g).leadingCoeff := hdvd_C8_of_C ⟨H, by rw [← hGC]; exact hH⟩
    have hGu : IsUnit (e g) := hGC ▸ hu.map Polynomial.C
    simpa using hGu.map e.symm
  · exfalso
    have hHC : H = Polynomial.C H.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hH_deg]; exact Polynomial.eq_C_of_natDegree_eq_zero hH_deg
    have hu : IsUnit H.leadingCoeff := hdvd_C8_of_C ⟨e g, by rw [← hHC, mul_comm]; exact hH⟩
    have hHu : IsUnit H := hHC ▸ hu.map Polynomial.C
    have hdvd_num :
        iteratedDenom bidiscExampleDenom 1 2 ∣ iteratedNum bidiscExampleDenom 1 2 := by
      have hdg : iteratedDenom bidiscExampleDenom 1 2 ∣ g := by
        obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.mp hHu
        refine ⟨e.symm u, e.injective ?_⟩
        rw [map_mul, AlgEquiv.apply_symm_apply, hH, mul_assoc, hu', mul_one]
      exact hdg.trans hg_num
    let z : Fin 2 → ℂ := ![0, 4]
    have hz_den : eval z (iteratedDenom bidiscExampleDenom 1 2) = 0 := by
      rw [iteratedDenom_bidiscExample_one_two]; simp [z]
    have hz_num : eval z (iteratedNum bidiscExampleDenom 1 2) = 0 := by
      obtain ⟨k, hk⟩ := hdvd_num
      rw [hk, map_mul, hz_den, zero_mul]
    rw [iteratedNum_bidiscExample_one_two] at hz_num
    simp [z] at hz_num

private lemma bidiscExample_sliceDet_lower_bound (t : ℝ) (ht : |t| ≤ 1 / 2) :
    32 * |t| ^ 2 ≤
      ‖sliceDet bidiscExampleDenom 1 (polydiscChar fun _ : Fin 1 ↦ (t : AddCircle (1 : ℝ)))‖ := by
  have hnorm := norm_sliceDet_eq_polytorus_of_isStable isStableOnPolydisc_bidiscExampleDenom
    isFiniteSingularityPoly_bidiscExampleDenom.2.2.2.1.le 1
    (polydiscChar_mem_polytorus fun _ : Fin 1 ↦ (t : AddCircle (1 : ℝ)))
  rw [norm_one, one_mul, norm_eval_sliceRefl₁_polytorus _ (polydiscChar_mem_polytorus _),
    norm_eval_sliceRefl₂_polytorus _ (polydiscChar_mem_polytorus _),
    slicePoly₁_bidiscExampleDenom, slicePoly₂_bidiscExampleDenom] at hnorm
  rw [hnorm]
  simp only [map_sub, map_neg, map_one, eval_C, eval_X, polydiscChar_apply,
    PolydiscHardyCore.circleChar_coe_real, norm_neg, norm_one, one_pow]
  have hcos : ‖(2 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ ^ 2 - 1 =
      8 * (Real.sin (Real.pi * t)) ^ 2 := by
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
        ((Real.cos (2 * Real.pi * t) : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * (t : ℂ) =
            ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    have hre : ((2 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))).re =
        2 - Real.cos (2 * Real.pi * t) := by
      rw [hexp]
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
      norm_num
    have him : ((2 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))).im =
        -Real.sin (2 * Real.pi * t) := by
      rw [hexp]
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]
      norm_num
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    have htrig := Real.sin_sq_add_cos_sq (2 * Real.pi * t)
    have hdbl : Real.cos (2 * Real.pi * t) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      rw [show 2 * Real.pi * t = 2 * (Real.pi * t) by ring, Real.cos_two_mul']
      linarith [Real.sin_sq_add_cos_sq (Real.pi * t)]
    nlinarith
  rw [hcos]
  have hjordan : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have ht_bounds := abs_le.mp ht
    have hx0 : 0 ≤ Real.pi * |t| := mul_nonneg hpi.le (abs_nonneg t)
    have hx1 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith
    have hle := Real.mul_le_sin hx0 hx1
    have hlhs : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp [hpi.ne']
    have hsin_abs : Real.sin (Real.pi * |t|) = |Real.sin (Real.pi * t)| := by
      rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by positivity) (by nlinarith [ht_bounds.2]))]
      · have hpos_sin : 0 ≤ Real.sin (Real.pi * (-t)) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith [ht_bounds.1])
        have hneg_sin : Real.sin (Real.pi * t) = -Real.sin (Real.pi * (-t)) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [abs_of_nonpos ht0, hneg_sin, abs_neg, abs_of_nonneg hpos_sin]
    linarith
  have hsq : (2 * |t|) ^ 2 ≤ (Real.sin (Real.pi * t)) ^ 2 := by
    have := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr hjordan
    simpa [sq_abs] using this
  nlinarith

private lemma isLocalLpDerivAt_bidiscExample_one_of_lt {q : ℝ} (hq1 : 1 ≤ q) (hq : q < 3 / 2) :
    IsLocalLpDerivAt (ratInner bidiscExampleDenom 1 0) (fun _ : Fin 2 ↦ (1 : ℂ)) q := by
  have hp := isFiniteSingularityPoly_bidiscExampleDenom
  have hz1 : eval (Fin.snoc (polydiscChar (0 : Fin 1 → AddCircle (1 : ℝ))) (1 : ℂ))
      bidiscExampleDenom = 0 := by
    rw [snoc_polydiscChar_zero_one]; simp [bidiscExampleDenom_def]; norm_num
  rw [← snoc_polydiscChar_zero_one,
    isLocalLpDerivAt_iff_exists_open_lintegral_sliceDet_lt_top hp norm_one 0 norm_one hz1 hq1]
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
  rw [Measure.restrict_univ]
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let T : ℝ → Fin 1 → AddCircle (1 : ℝ) := fun t _ ↦ (t : AddCircle (1 : ℝ))
  have hmp : MeasurePreserving T ((volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))
      (polydiscTorusMeasure 1) := by
    have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
      rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
    have hmk : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
        ((volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2)))
        (AddCircle.haarAddCircle (T := 1)) := by
      rw [← hvol]
      have hm := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)
      rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hm
    have heq : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) (AddCircle (1 : ℝ))).symm
        (AddCircle.haarAddCircle (T := 1)) (polydiscTorusMeasure 1) := by
      rw [polydiscTorusMeasure_def]
      exact (MeasureTheory.measurePreserving_funUnique
        (AddCircle.haarAddCircle (T := 1)) (Fin 1)).symm
    exact heq.comp hmk
  have hmeas_det : Measurable (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦
      ENNReal.ofReal ‖sliceDet bidiscExampleDenom 1 (polydiscChar θ')‖ ^ (1 - q)) := by
    have hcont : Continuous (fun θ' : Fin 1 → AddCircle (1 : ℝ) ↦
        ‖sliceDet bidiscExampleDenom 1 (polydiscChar θ')‖) := by
      simp_rw [← eval_sliceDetPoly]
      exact ((continuous_eval _).comp (continuous_polydiscChar 1)).norm
    exact (ENNReal.continuous_ofReal.comp hcont).measurable.pow_const (1 - q)
  rw [← hmp.lintegral_comp hmeas_det]
  have hdom : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))),
      ENNReal.ofReal ‖sliceDet bidiscExampleDenom 1 (polydiscChar (T t))‖ ^ (1 - q) ≤
        ENNReal.ofReal (|t| ^ (2 * (1 - q))) := by
    have hne0 : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne0] with t ht ht0
    have habs : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
    have hlb := bidiscExample_sliceDet_lower_bound t habs
    have hsq_pos : 0 < |t| ^ 2 := sq_pos_of_pos (abs_pos.mpr ht0)
    have hge : |t| ^ 2 ≤ ‖sliceDet bidiscExampleDenom 1 (polydiscChar (T t))‖ := by linarith
    have hrpow : (|t| ^ 2) ^ (1 - q) = |t| ^ (2 * (1 - q)) := by
      rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t)]; norm_num
    rw [ENNReal.ofReal_rpow_of_pos (lt_of_lt_of_le hsq_pos hge)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hrpow]
    exact Real.rpow_le_rpow_of_nonpos hsq_pos hge (by linarith)
  refine lt_of_le_of_lt (lintegral_mono_ae hdom) ?_
  have hint_pos : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * (1 - q))) volume 0 (1 / 2) :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hIoc_pos : IntegrableOn (fun t : ℝ ↦ |t| ^ (2 * (1 - q))) (Set.Ioc 0 (1 / 2)) volume := by
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hint_pos).congr_fun
      (fun t ht ↦ by rw [abs_of_pos ht.1]) measurableSet_Ioc
  let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (|t| ^ (2 * (1 - q)))
  have hg_meas : Measurable g :=
    ENNReal.continuous_ofReal.measurable.comp (continuous_abs.measurable.pow_const (2 * (1 - q)))
  have hlt_pos : ∫⁻ t in Set.Ioc (0 : ℝ) (1 / 2), g t ∂volume < ⊤ := by
    have hlt := hIoc_pos.hasFiniteIntegral
    rw [HasFiniteIntegral] at hlt
    refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_) hlt
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  have hlt_neg : ∫⁻ t in Set.Ioo (-1 / 2 : ℝ) 0, g t ∂volume < ⊤ := by
    have hpre : Neg.neg ⁻¹' Set.Ioo (0 : ℝ) (1 / 2) = Set.Ioo (-1 / 2) 0 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hmp_neg :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage
        (s := Set.Ioo (0 : ℝ) (1 / 2)) measurableSet_Ioo hg_meas
    rw [hpre] at hmp_neg
    have hfun : (fun x : ℝ ↦ g (-x)) = g := by ext x; simp [g, abs_neg]
    rw [hfun] at hmp_neg
    rw [hmp_neg]
    exact lt_of_le_of_lt (lintegral_mono_set Set.Ioo_subset_Ioc_self) hlt_pos
  have hlt_zero : ∫⁻ t in ({0} : Set ℝ), g t ∂volume < ⊤ := by
    rw [setLIntegral_measure_zero ({0} : Set ℝ) g Real.volume_singleton]
    exact ENNReal.zero_lt_top
  have hsub : Set.Ioc (-1 / 2 : ℝ) (1 / 2) ⊆
      (Set.Ioo (-1 / 2) 0 ∪ {0}) ∪ Set.Ioc 0 (1 / 2) := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨ht.1, hlt⟩)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr ⟨hgt, ht.2⟩
  exact lt_of_le_of_lt (lintegral_mono_set hsub)
    (lt_of_le_of_lt (lintegral_union_le _ _ _)
      (ENNReal.add_lt_top.mpr ⟨lt_of_le_of_lt (lintegral_union_le _ _ _)
        (ENNReal.add_lt_top.mpr ⟨hlt_neg, hlt_zero⟩), hlt_pos⟩))

/-- **Section 3 Example (base RIF)**: for `1 ≤ q`, `ratInner bidiscExampleDenom 1 0` has global
$L^q(\mathbb{T}^2)$ $z_2$-derivative if and only if `q < 3 / 2`. -/
theorem isGlobalLpDeriv_bidiscExample_one_iff {q : ℝ} (hq : 1 ≤ q) :
    IsGlobalLpDeriv (ratInner bidiscExampleDenom 1 0) q ↔ q < 3 / 2 := by
  have hp := isFiniteSingularityPoly_bidiscExampleDenom
  have hsing_eq : polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) =
      {(fun _ : Fin 2 ↦ (1 : ℂ))} := by
    rw [← polydiscSingularitySet_bidiscExampleFun]
    refine polydiscSingularitySet_congr fun z _ ↦ ?_
    rw [ratInner_apply, reflection_bidiscExampleDenom]
    simp [bidiscExampleFun_apply, bidiscExampleDenom_def]
  have hz1 : eval (Fin.snoc (polydiscChar (0 : Fin 1 → AddCircle (1 : ℝ))) (1 : ℂ))
      bidiscExampleDenom = 0 := by
    rw [snoc_polydiscChar_zero_one]; simp [bidiscExampleDenom_def]; norm_num
  rw [isGlobalLpDeriv_iff_forall_isLocalLpDerivAt]
  constructor
  · intro hglob
    by_contra hge; push Not at hge
    have hloc := hglob (fun _ ↦ 1) (mem_polytorus_iff.mpr fun _ ↦ norm_one)
    rw [← snoc_polydiscChar_zero_one] at hloc
    exact not_isLocalLpDerivAt_of_singularity hp norm_one 0 norm_one hz1
      (by norm_num; linarith) hloc
  · intro hlt ζ hζ
    by_cases hζ1 : ζ = fun _ : Fin 2 ↦ (1 : ℂ)
    · subst hζ1; exact isLocalLpDerivAt_bidiscExample_one_of_lt hq hlt
    · refine isLocalLpDerivAt_of_eval_ne_zero 1 (fun h0 ↦ hζ1 ?_) q
      have hmem : ζ ∈ polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) := by
        rw [hp.singularitySet_eq norm_one]; exact ⟨hζ, h0⟩
      rw [hsing_eq] at hmem; exact hmem

/-- **Section 3 Example (base RIF index)**: the local $z_2$-derivative integrability index of
`ratInner bidiscExampleDenom 1 0` at `(1, 1)` is `3 / 2`. -/
theorem localDerivIntegrabilityIndex_bidiscExample_one :
    localDerivIntegrabilityIndex (ratInner bidiscExampleDenom 1 0) (fun _ : Fin 2 ↦ (1 : ℂ)) =
      ((3 / 2 : ℝ) : EReal) := by
  have hp := isFiniteSingularityPoly_bidiscExampleDenom
  rw [localDerivIntegrabilityIndex_eq_coe_iff (isLocalLpDerivAt_one_of_isFiniteSingularity hp
    norm_one _)]
  refine ⟨fun q hq1 hq_lt ↦ isLocalLpDerivAt_bidiscExample_one_of_lt hq1 hq_lt,
    fun q hq_gt hloc ↦ ?_⟩
  have hz1 : eval (Fin.snoc (polydiscChar (0 : Fin 1 → AddCircle (1 : ℝ))) (1 : ℂ))
      bidiscExampleDenom = 0 := by
    rw [snoc_polydiscChar_zero_one]; simp [bidiscExampleDenom_def]; norm_num
  rw [← snoc_polydiscChar_zero_one] at hloc
  exact not_isLocalLpDerivAt_of_singularity hp norm_one 0 norm_one hz1
    (by norm_num; linarith) hloc

/-- **Section 3 Example (second iterate index)**: the local $z_2$-derivative integrability index
of `iteratedSliceFun (ratInner bidiscExampleDenom 1 0) 2` at `(1, 1)` is `5 / 4`. -/
theorem localDerivIntegrabilityIndex_bidiscExample_one_iter_two :
    localDerivIntegrabilityIndex (iteratedSliceFun (ratInner bidiscExampleDenom 1 0) 2)
        (fun _ : Fin 2 ↦ (1 : ℂ)) = ((5 / 4 : ℝ) : EReal) := by
  have hp := isFiniteSingularityPoly_bidiscExampleDenom
  have hsing : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈
      polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) := by
    rw [hp.singularitySet_eq norm_one]
    exact ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, by simp [bidiscExampleDenom_def]; norm_num⟩
  have hidx : localDerivIntegrabilityIndex (ratInner bidiscExampleDenom 1 0) (fun _ ↦ 1) =
      ((1 + (1 / 2 : ℝ) : ℝ) : EReal) := by
    rw [localDerivIntegrabilityIndex_bidiscExample_one, EReal.coe_eq_coe_iff]; norm_num
  have hres := localDerivIntegrabilityIndex_iteratedSliceFun_bidisc hp norm_one (by decide : 1 ≤ 2)
    hasFullPolydegree_bidiscExample_one_two hsing (by norm_num : (0 : ℝ) ≤ 1 / 2) hidx
  rw [hres, EReal.coe_eq_coe_iff]
  norm_num

/-- **Section 3 Example (second iterate global characterization)**: for `1 ≤ q`,
`iteratedSliceFun (ratInner bidiscExampleDenom 1 0) 2` has global $L^q(\mathbb{T}^2)$
$z_2$-derivative if and only if `q < 5 / 4`. -/
theorem isGlobalLpDeriv_bidiscExample_one_iter_two_iff {q : ℝ} (hq : 1 ≤ q) :
    IsGlobalLpDeriv (iteratedSliceFun (ratInner bidiscExampleDenom 1 0) 2) q ↔ q < 5 / 4 := by
  have hp := isFiniteSingularityPoly_bidiscExampleDenom
  have hfull := hasFullPolydegree_bidiscExample_one_two
  have hsing1 : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈
      polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) := by
    rw [hp.singularitySet_eq norm_one]
    exact ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, by simp [bidiscExampleDenom_def]; norm_num⟩
  have hsing_eq : polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) =
      {(fun _ : Fin 2 ↦ (1 : ℂ))} := by
    rw [← polydiscSingularitySet_bidiscExampleFun]
    refine polydiscSingularitySet_congr fun z _ ↦ ?_
    rw [ratInner_apply, reflection_bidiscExampleDenom]
    simp [bidiscExampleFun_apply, bidiscExampleDenom_def]
  have hloc_iff : IsLocalLpDerivAt (iteratedSliceFun (ratInner bidiscExampleDenom 1 0) 2)
      (fun _ ↦ 1) q ↔ q < 5 / 4 := by
    rw [isLocalLpDerivAt_iteratedSliceFun_iff hp norm_one (by decide : 1 ≤ 2) hfull
      (fun ζ _ ↦ sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc hfull (Fin.init ζ))
      hsing1 hq]
    have hq_sc : 1 ≤ 1 + ((2 : ℕ) : ℝ) * (q - 1) := by norm_num; linarith
    constructor
    · intro hloc
      by_contra hge; push Not at hge
      have hz1 : eval (Fin.snoc (polydiscChar (0 : Fin 1 → AddCircle (1 : ℝ))) (1 : ℂ))
          bidiscExampleDenom = 0 := by
        rw [snoc_polydiscChar_zero_one]; simp [bidiscExampleDenom_def]; norm_num
      rw [← snoc_polydiscChar_zero_one] at hloc
      exact not_isLocalLpDerivAt_of_singularity hp norm_one 0 norm_one hz1
        (by norm_num; linarith) hloc
    · intro hlt
      exact isLocalLpDerivAt_bidiscExample_one_of_lt hq_sc (by norm_num; linarith)
  rw [isGlobalLpDeriv_iff_forall_isLocalLpDerivAt]
  constructor
  · intro hglob
    exact hloc_iff.mp (hglob (fun _ ↦ 1) (mem_polytorus_iff.mpr fun _ ↦ norm_one))
  · intro hlt ζ hζ
    by_cases hζ1 : ζ = fun _ : Fin 2 ↦ (1 : ℂ)
    · subst hζ1; exact hloc_iff.mpr hlt
    · rw [isLocalLpDerivAt_iteratedSliceFun_iff_ratInner hp norm_one hfull]
      refine isLocalLpDerivAt_of_eval_ne_zero (1 ^ 2) (fun h0 ↦ hζ1 ?_) q
      have hp0 : eval ζ bidiscExampleDenom = 0 :=
        (eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus hp norm_one (by decide : 1 ≤ 2)
          hfull (fun ξ _ ↦ sliceMatrix_pow_ne_zero_of_hasFullPolydegree_bidisc hfull (Fin.init ξ))
          hζ).mp h0
      have hmem : ζ ∈ polydiscSingularitySet (ratInner bidiscExampleDenom 1 0) := by
        rw [hp.singularitySet_eq norm_one]; exact ⟨hζ, hp0⟩
      rw [hsing_eq] at hmem; exact hmem

end BidiscExamples

end Papers.arxiv_2207_08961
