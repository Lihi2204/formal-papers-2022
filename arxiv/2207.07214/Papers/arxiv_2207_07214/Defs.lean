module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Xiong, Gui-Xian Tian, Shu-Yu Cui, "More
   on minors of Hermitian (quasi-)Laplacian matrix of the second kind for mixed graphs",
   arXiv:2207.07214, https://arxiv.org/abs/2207.07214. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MixedGraph.HermitianSpectrum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-!
# Sixth-Root-of-Unity Algebra and Hermitian (Quasi-)Laplacian Matrices of the Second Kind

Core definitions for `arXiv:2207.07214` on canonical `MixedGraph` carriers
(`PaperLib.Combinatorics.MixedGraph.Basic`), strictly inside
`namespace Papers.arxiv_2207_07214`:

1. **Sixth-root-of-unity algebra**: `omega2 = (1 + √3 i) / 2`, powers, conjugation, modulus,
   and exact order characterizations.
2. **Hermitian (quasi-)Laplacian matrices of the second kind**: `hermitianAdjSecond`,
   `hermitianLapSecond` (`L = D - N`), `hermitianQuasiLapSecond` (`Q = D + N`), Hermiticity,
   and diagonal/off-diagonal entry characterizations.

## Main declarations

- `omega2`, `omega2_def`, `star_omega2`, `omega2_mul_star`, `norm_omega2`,
  `omega2_pow_three`, `omega2_pow_six`, `omega2_zpow_eq_mod_six`, `star_omega2_zpow`,
  `neg_omega2_zpow_eq_mod_three`, `omega2_zpow_eq_one_iff`,
  `neg_one_pow_mul_neg_omega2_zpow_eq_one_iff`
- `hermitianAdjSecond`, `hermitianLapSecond`, `hermitianQuasiLapSecond`,
  `isHermitian_hermitianAdjSecond`, `isHermitian_hermitianLapSecond`,
  `isHermitian_hermitianQuasiLapSecond`, `hermitianLapSecond_diag`,
  `hermitianQuasiLapSecond_diag`, `hermitianLapSecond_apply_of_ne`,
  `hermitianQuasiLapSecond_apply_of_ne`

## Source correspondence

- `Hermitian__quasi-_Laplacian_matrix_of_the_second_kind.tex`:
  - Section 1 (lines 48–59): `omega2`, `hermitianAdjSecond`, `hermitianLapSecond`,
    `hermitianQuasiLapSecond`.

## Formalization Notes

None for the definitions in this module.
-/

public section

open SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2207_07214

/-! ### 1. The Primitive Sixth Root of Unity `omega2` -/

/-- The primitive sixth root of unity `(1 + √3 i) / 2` used in the Hermitian adjacency,
Laplacian, and quasi-Laplacian matrices of the second kind. -/
noncomputable def omega2 : ℂ := ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) / 2

/-- Definitional expansion of `omega2`. -/
theorem omega2_def : omega2 = ((1 : ℂ) + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by rfl

@[simp] theorem omega2_re : omega2.re = 1 / 2 := by
  rw [omega2_def]; simp

@[simp] theorem omega2_im : omega2.im = Real.sqrt 3 / 2 := by
  rw [omega2_def]; simp

/-- Complex conjugate of `omega2` is `(1 - √3 i) / 2`. -/
theorem star_omega2 : star omega2 = ((1 : ℂ) - (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
  apply Complex.ext <;> simp [omega2_def]

/-- Real part of `star omega2` is `1 / 2`. -/
theorem star_omega2_re : (star omega2).re = 1 / 2 := by simp

/-- Imaginary part of `star omega2` is `-√3 / 2`. -/
theorem star_omega2_im : (star omega2).im = -(Real.sqrt 3 / 2) := by simp

/-- `omega2 * star omega2 = 1`. -/
theorem omega2_mul_star : omega2 * star omega2 = 1 := by
  apply Complex.ext
  · simp only [Complex.mul_re, omega2_re, star_omega2_re, omega2_im, star_omega2_im,
      Complex.one_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [Complex.mul_im, omega2_re, star_omega2_re, omega2_im, star_omega2_im,
      Complex.one_im]
    ring

/-- `star omega2 * omega2 = 1`. -/
theorem star_mul_omega2 : star omega2 * omega2 = 1 := by
  rw [mul_comm, omega2_mul_star]

/-- `omega2 * (starRingEnd ℂ) omega2 = 1`. -/
@[simp] theorem omega2_mul_conj : omega2 * (starRingEnd ℂ) omega2 = 1 := omega2_mul_star

/-- `(starRingEnd ℂ) omega2 * omega2 = 1`. -/
@[simp] theorem conj_mul_omega2 : (starRingEnd ℂ) omega2 * omega2 = 1 := star_mul_omega2

/-- `omega2` has unit complex norm `‖omega2‖ = 1`. -/
@[simp] theorem norm_omega2 : ‖omega2‖ = 1 := by
  have hsq : ‖omega2‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, omega2_re, omega2_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg omega2]

/-- `star omega2` has unit complex norm `‖star omega2‖ = 1`. -/
theorem norm_star_omega2 : ‖star omega2‖ = 1 := by
  rw [norm_star, norm_omega2]

/-- `omega2 ≠ 0`. -/
@[simp] theorem omega2_ne_zero : omega2 ≠ 0 := by
  intro h; have := norm_omega2; simp [h] at this

/-- `star omega2 ≠ 0`. -/
theorem star_omega2_ne_zero : star omega2 ≠ 0 := by
  intro h; have := norm_star_omega2; simp [h] at this

/-- `omega2⁻¹ = star omega2`. -/
@[simp] theorem inv_omega2 : omega2⁻¹ = star omega2 :=
  inv_eq_of_mul_eq_one_right omega2_mul_star

/-- `(star omega2)⁻¹ = omega2`. -/
theorem inv_star_omega2 : (star omega2)⁻¹ = omega2 :=
  inv_eq_of_mul_eq_one_right star_mul_omega2

/-- `((starRingEnd ℂ) omega2)⁻¹ = omega2`. -/
@[simp] theorem inv_conj_omega2 : ((starRingEnd ℂ) omega2)⁻¹ = omega2 := inv_star_omega2

/-- `omega2 ^ 2 = -star omega2 = (-1 + √3 i) / 2`. -/
theorem omega2_sq : omega2 ^ 2 = -star omega2 := by
  apply Complex.ext
  · simp only [sq, Complex.mul_re, omega2_re, omega2_im, Complex.neg_re, star_omega2_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp only [sq, Complex.mul_im, omega2_re, omega2_im, Complex.neg_im, star_omega2_im]
    ring

/-- `omega2 ^ 3 = -1`. -/
@[simp] theorem omega2_pow_three : omega2 ^ 3 = -1 := by
  calc omega2 ^ 3 = omega2 ^ 2 * omega2 := by ring
    _ = -star omega2 * omega2 := by rw [omega2_sq]
    _ = -(star omega2 * omega2) := by ring
    _ = -1 := by rw [star_mul_omega2]

/-- `omega2 ^ 4 = -omega2`. -/
theorem omega2_pow_four : omega2 ^ 4 = -omega2 := by
  calc omega2 ^ 4 = omega2 ^ 3 * omega2 := by ring
    _ = -omega2 := by rw [omega2_pow_three]; ring

/-- `omega2 ^ 5 = star omega2`. -/
theorem omega2_pow_five : omega2 ^ 5 = star omega2 := by
  calc omega2 ^ 5 = omega2 ^ 3 * omega2 ^ 2 := by ring
    _ = -1 * -star omega2 := by rw [omega2_pow_three, omega2_sq]
    _ = star omega2 := by ring

/-- `omega2 ^ 6 = 1`. -/
@[simp] theorem omega2_pow_six : omega2 ^ 6 = 1 := by
  calc omega2 ^ 6 = (omega2 ^ 3) ^ 2 := by ring
    _ = 1 := by rw [omega2_pow_three]; ring

/-- `(star omega2) ^ 3 = -1`. -/
theorem star_omega2_pow_three : (star omega2) ^ 3 = -1 := by
  rw [← star_pow, omega2_pow_three, star_neg, star_one]

/-- `(star omega2) ^ 6 = 1`. -/
theorem star_omega2_pow_six : (star omega2) ^ 6 = 1 := by
  rw [← star_pow, omega2_pow_six, star_one]

/-- `(starRingEnd ℂ) omega2 ^ 3 = -1`. -/
@[simp] theorem conj_omega2_pow_three : (starRingEnd ℂ) omega2 ^ 3 = -1 := star_omega2_pow_three

/-- `(starRingEnd ℂ) omega2 ^ 6 = 1`. -/
@[simp] theorem conj_omega2_pow_six : (starRingEnd ℂ) omega2 ^ 6 = 1 := star_omega2_pow_six

/-- `(-omega2) ^ 3 = 1`. -/
@[simp] theorem neg_omega2_pow_three : (-omega2) ^ 3 = 1 := by
  calc (-omega2) ^ 3 = -(omega2 ^ 3) := by ring
    _ = 1 := by rw [omega2_pow_three]; ring

/-- `(-star omega2) ^ 3 = 1`. -/
theorem neg_star_omega2_pow_three : (-star omega2) ^ 3 = 1 := by
  calc (-star omega2) ^ 3 = -((star omega2) ^ 3) := by ring
    _ = 1 := by rw [star_omega2_pow_three]; ring

/-- `(-(starRingEnd ℂ) omega2) ^ 3 = 1`. -/
@[simp] theorem neg_conj_omega2_pow_three : (-(starRingEnd ℂ) omega2) ^ 3 = 1 :=
  neg_star_omega2_pow_three

/-- `omega2 ^ z = omega2 ^ (z % 6).toNat` for every integer `z`. -/
theorem omega2_zpow_eq_mod_six (z : ℤ) : omega2 ^ z = omega2 ^ (z % 6).toNat := by
  have hdiv : z = 6 * (z / 6) + z % 6 := by omega
  have hnn : 0 ≤ z % 6 := Int.emod_nonneg z (by norm_num)
  conv_lhs => rw [hdiv]
  rw [zpow_add₀ omega2_ne_zero, zpow_mul, zpow_ofNat, omega2_pow_six, one_zpow, one_mul,
    ← zpow_natCast, Int.toNat_of_nonneg hnn]

/-- `(star omega2) ^ z = omega2 ^ (-z)` for every integer `z`. -/
theorem star_omega2_zpow (z : ℤ) : (star omega2) ^ z = omega2 ^ (-z) := by
  rw [← inv_omega2, inv_zpow, zpow_neg]

/-- `(-omega2) ^ z = (-omega2) ^ (z % 3).toNat` for every integer `z`. -/
theorem neg_omega2_zpow_eq_mod_three (z : ℤ) : (-omega2) ^ z = (-omega2) ^ (z % 3).toNat := by
  have hne : -omega2 ≠ 0 := neg_ne_zero.mpr omega2_ne_zero
  have hdiv : z = 3 * (z / 3) + z % 3 := by omega
  have hnn : 0 ≤ z % 3 := Int.emod_nonneg z (by norm_num)
  conv_lhs => rw [hdiv]
  rw [zpow_add₀ hne, zpow_mul, zpow_ofNat, neg_omega2_pow_three, one_zpow, one_mul,
    ← zpow_natCast, Int.toNat_of_nonneg hnn]

/-- `omega2 ^ z = 1 ↔ z % 6 = 0`. -/
theorem omega2_zpow_eq_one_iff (z : ℤ) : omega2 ^ z = 1 ↔ z % 6 = 0 := by
  rw [omega2_zpow_eq_mod_six]
  have hlt : (z % 6).toNat < 6 := by
    have h1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 6)
    have h2 := Int.emod_nonneg z (by norm_num : (6 : ℤ) ≠ 0)
    omega
  have hnn : 0 ≤ z % 6 := Int.emod_nonneg z (by norm_num)
  have hval : ((z % 6).toNat : ℤ) = z % 6 := Int.toNat_of_nonneg hnn
  interval_cases h : (z % 6).toNat
  · simp [← hval]
  · simp only [pow_one, ← hval, Nat.cast_one, one_ne_zero, iff_false]
    intro heq; have := congrArg Complex.re heq; simp at this
  · rw [omega2_sq]
    simp only [← hval, Nat.cast_ofNat, OfNat.ofNat_ne_zero, iff_false]
    intro heq; have := congrArg Complex.re heq; simp at this; norm_num at this
  · rw [omega2_pow_three]
    simp only [← hval, Nat.cast_ofNat, OfNat.ofNat_ne_zero, iff_false]; norm_num
  · rw [omega2_pow_four]
    simp only [← hval, Nat.cast_ofNat, OfNat.ofNat_ne_zero, iff_false]
    intro heq; have := congrArg Complex.re heq; simp at this; norm_num at this
  · rw [omega2_pow_five]
    simp only [← hval, Nat.cast_ofNat, OfNat.ofNat_ne_zero, iff_false]
    intro heq; have := congrArg Complex.re heq; simp at this

/-- `(-1) ^ c * (-omega2) ^ z = 1 ↔ z % 3 = 0 ∧ Even c`. -/
theorem neg_one_pow_mul_neg_omega2_zpow_eq_one_iff (c : ℕ) (z : ℤ) :
    (-1 : ℂ) ^ c * (-omega2) ^ z = 1 ↔ z % 3 = 0 ∧ Even c := by
  rw [neg_omega2_zpow_eq_mod_three]
  have hlt : (z % 3).toNat < 3 := by
    have h1 := Int.emod_lt_of_pos z (by norm_num : (0 : ℤ) < 3)
    have h2 := Int.emod_nonneg z (by norm_num : (3 : ℤ) ≠ 0)
    omega
  have hnn : 0 ≤ z % 3 := Int.emod_nonneg z (by norm_num)
  have hval : ((z % 3).toNat : ℤ) = z % 3 := Int.toNat_of_nonneg hnn
  have hsq : (-omega2) ^ 2 = -star omega2 := by rw [neg_sq, omega2_sq]
  rcases Nat.even_or_odd c with hc | hc
  · rw [hc.neg_one_pow, one_mul]
    interval_cases h : (z % 3).toNat
    · simp [← hval, hc]
    · simp only [pow_one, ← hval, Nat.cast_one, one_ne_zero, false_and, iff_false]
      intro heq; have := congrArg Complex.re heq; simp at this; norm_num at this
    · rw [hsq]
      simp only [← hval, Nat.cast_ofNat, OfNat.ofNat_ne_zero, false_and, iff_false]
      intro heq; have := congrArg Complex.re heq; simp at this; norm_num at this
  · have hne : ¬ Even c := Nat.not_even_iff_odd.mpr hc
    rw [hc.neg_one_pow]
    simp only [hne, and_false, iff_false]
    interval_cases h : (z % 3).toNat
    · simp only [pow_zero, mul_one]; norm_num
    · simp only [pow_one, neg_one_mul, neg_neg]
      intro heq; have := congrArg Complex.re heq; simp at this
    · rw [hsq]
      simp only [neg_one_mul, neg_neg]
      intro heq; have := congrArg Complex.re heq; simp at this

/-! ### 2. Hermitian (Quasi-)Laplacian Matrices of the Second Kind -/

section Matrices

variable {V : Type*}

/-- The Hermitian adjacency matrix of the second kind `N(M_G)` of a mixed graph `X`, defined as
`X.hermitianAdjMatrix omega2`. -/
noncomputable def hermitianAdjSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] : Matrix V V ℂ :=
  X.hermitianAdjMatrix omega2

/-- Definitional expansion of `hermitianAdjSecond`. -/
theorem hermitianAdjSecond_def (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    hermitianAdjSecond X = X.hermitianAdjMatrix omega2 := by rfl

@[simp] theorem hermitianAdjSecond_apply (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (u v : V) :
    hermitianAdjSecond X u v =
      if X.digon.Adj u v then 1
      else if X.arc u v then omega2
      else if X.arc v u then star omega2
      else 0 := by rfl

/-- `hermitianAdjSecond X` is Hermitian. -/
theorem isHermitian_hermitianAdjSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    (hermitianAdjSecond X).IsHermitian :=
  X.isHermitian_hermitianAdjMatrix omega2

variable [Fintype V] [DecidableEq V]

/-- The Hermitian Laplacian matrix of the second kind `L(M_G) = D(M_G) - N(M_G)`. -/
noncomputable def hermitianLapSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] : Matrix V V ℂ :=
  X.underlyingGraph.degMatrix ℂ - hermitianAdjSecond X

/-- Definitional expansion of `hermitianLapSecond`. -/
theorem hermitianLapSecond_def (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    hermitianLapSecond X = X.underlyingGraph.degMatrix ℂ - hermitianAdjSecond X := by rfl

@[simp] theorem hermitianLapSecond_apply (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (u v : V) :
    hermitianLapSecond X u v =
      (if u = v then (X.underlyingGraph.degree u : ℂ) else 0) - hermitianAdjSecond X u v := by
  simp [hermitianLapSecond_def, SimpleGraph.degMatrix, Matrix.diagonal_apply]

/-- The Hermitian quasi-Laplacian matrix of the second kind `Q(M_G) = D(M_G) + N(M_G)`. -/
noncomputable def hermitianQuasiLapSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] : Matrix V V ℂ :=
  X.underlyingGraph.degMatrix ℂ + hermitianAdjSecond X

/-- Definitional expansion of `hermitianQuasiLapSecond`. -/
theorem hermitianQuasiLapSecond_def (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    hermitianQuasiLapSecond X = X.underlyingGraph.degMatrix ℂ + hermitianAdjSecond X := by rfl

@[simp] theorem hermitianQuasiLapSecond_apply (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (u v : V) :
    hermitianQuasiLapSecond X u v =
      (if u = v then (X.underlyingGraph.degree u : ℂ) else 0) + hermitianAdjSecond X u v := by
  simp [hermitianQuasiLapSecond_def, SimpleGraph.degMatrix, Matrix.diagonal_apply]

/-- `hermitianLapSecond X` is Hermitian. -/
theorem isHermitian_hermitianLapSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    (hermitianLapSecond X).IsHermitian :=
  (X.underlyingGraph.isHermitian_degMatrix ℂ).sub (isHermitian_hermitianAdjSecond X)

/-- `hermitianQuasiLapSecond X` is Hermitian. -/
theorem isHermitian_hermitianQuasiLapSecond (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] :
    (hermitianQuasiLapSecond X).IsHermitian :=
  (X.underlyingGraph.isHermitian_degMatrix ℂ).add (isHermitian_hermitianAdjSecond X)

/-- Diagonal entries of `hermitianLapSecond X` equal the underlying graph degree. -/
theorem hermitianLapSecond_diag (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (v : V) :
    hermitianLapSecond X v v = (X.underlyingGraph.degree v : ℂ) := by
  simp

/-- Diagonal entries of `hermitianQuasiLapSecond X` equal the underlying graph degree. -/
theorem hermitianQuasiLapSecond_diag (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] (v : V) :
    hermitianQuasiLapSecond X v v = (X.underlyingGraph.degree v : ℂ) := by
  simp

/-- Off-diagonal entries of `hermitianLapSecond X` equal `-hermitianAdjSecond X u v`. -/
theorem hermitianLapSecond_apply_of_ne (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V} (h : u ≠ v) :
    hermitianLapSecond X u v = -hermitianAdjSecond X u v := by
  simp [h]

/-- Off-diagonal entries of `hermitianQuasiLapSecond X` equal `hermitianAdjSecond X u v`. -/
theorem hermitianQuasiLapSecond_apply_of_ne (X : MixedGraph V)
    [DecidableRel X.digon.Adj] [DecidableRel X.arc] {u v : V} (h : u ≠ v) :
    hermitianQuasiLapSecond X u v = hermitianAdjSecond X u v := by
  simp [h]

end Matrices

end Papers.arxiv_2207_07214
