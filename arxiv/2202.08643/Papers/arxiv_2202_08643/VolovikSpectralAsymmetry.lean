module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. R. Horsley, "Tutorial: Topology,
   waves, and the refractive index", arXiv:2202.08643 (v1), https://arxiv.org/abs/2202.08643,
   DOI: https://doi.org/10.1007/s10773-023-05368-y. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2202_08643.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volovik Spectral Asymmetry and First-Order Moyal Green Expansion

Formalization of Volovik's spectral asymmetry, the bilinear resolvent expansion, the first-order
Wigner-gradient Green expansion, and the massive 2D Dirac spectral asymmetry integral from
Section VI of S. A. R. Horsley, *Tutorial: Topology, waves, and
the refractive index* (`arXiv:2202.08643v1`), under standard Lean axioms.

## Main declarations

* Resolvent spectral asymmetry, eigenbasis expansion, and mode-crossing counts:
  `sub_I_mul_ne_zero`, `normSq_sub_I_mul`, `integrable_inv_sq_add_sq`, `integrable_div_sq_add_sq`,
  `integral_spectralAsymmetry_scalar`, `integral_div_sq_add_sq_eq`, `integral_odd_real`,
  `eigenbasisMatrix`, `eigenbasisMatrix_conjTranspose_mul`, `eigenbasisMatrix_mul_conjTranspose`,
  `resolvent_eq_eigenbasis_diagonal`, `bilinear_resolvent_expansion`,
  `integral_resolvent_trace_re_eq_spectralAsymmetrySum`,
  `spectralAsymmetrySum_sub_eq_signedCrossingCount`,
  `resolvent_spectralAsymmetry_modeCrossingCount`,
  `exists_zero_crossing_of_spectralAsymmetrySum_ne`.
* Zeroth- and first-order Wigner-gradient Green matrices:
  `zerothGreen`, `firstOrderGreen`, `mul_firstOrderGreen_eq`, `firstOrderGreen_trace_re`,
  `firstOrderGreen_trace_im_eq_neg_re_three_deriv`.
* Massive 2D Dirac model verification: `dirac2DMassiveGreen0`,
  `dirac2DMassiveGreen0_eq_zerothGreen`, `dirac2DMassive_three_deriv_trace_im_eq_zero`,
  `dirac2DMassive_spectralAsymmetry_integral`.

## Source correspondence

Corresponds to `topology-book.tex` (`arXiv:2202.08643v1`),
Section VI:
* , ,
  : `bilinear_resolvent_expansion`,
  `integral_spectralAsymmetry_scalar`, `integral_resolvent_trace_re_eq_spectralAsymmetrySum`.
* , :
  `spectralAsymmetrySum_sub_eq_signedCrossingCount`,
  `resolvent_spectralAsymmetry_modeCrossingCount`,
  `exists_zero_crossing_of_spectralAsymmetrySum_ne`.
* , , :
  `zerothGreen`, `firstOrderGreen`, `mul_firstOrderGreen_eq`,
  `firstOrderGreen_trace_re`, `firstOrderGreen_trace_im_eq_neg_re_three_deriv`,
  `dirac2DMassive_three_deriv_trace_im_eq_zero`, `dirac2DMassive_spectralAsymmetry_integral`.

## Formalization Notes

1. In  (lines 544–545), inserting
   $\partial_\lambda (L - i\lambda I) = -i I$ multiplies the trace by $+i$, changing
   $\mathrm{Im}\,\mathrm{tr}[\cdots]$ to $-\mathrm{Re}\,\mathrm{tr}[\cdots]$; on
   $L(X, k_x) = X\sigma_x + k_x\sigma_y + m\sigma_z$ ($m \neq 0$), the literal imaginary part
   vanishes identically whereas line 544 and the repaired $-\mathrm{Re}$ integral equal
   $\frac{1}{2}\mathrm{sign}(m) \neq 0$.
-/

public section

namespace Papers.arxiv_2202_08643

open Complex Matrix MeasureTheory Filter
open scoped Matrix Topology

/-- For a nonzero real eigenvalue $a$, $a - i\lambda \neq 0$ for all $\lambda \in \mathbb{R}$. -/
lemma sub_I_mul_ne_zero {a : ℝ} (ha : a ≠ 0) (lam : ℝ) :
    (a : ℂ) - Complex.I * (lam : ℂ) ≠ 0 := fun h ↦ ha (by simpa using congrArg Complex.re h)

/-- Squared modulus $|a - i\lambda|^2 = a^2 + \lambda^2$ for real $a$ and $\lambda$. -/
lemma normSq_sub_I_mul (a lam : ℝ) :
    Complex.normSq ((a : ℂ) - Complex.I * (lam : ℂ)) = a ^ 2 + lam ^ 2 := by
  rw [Complex.normSq_apply]; simp [sq]

/-- Integrability of $\lambda \mapsto (a^2 + \lambda^2)^{-1}$ on $\mathbb{R}$ for $a \neq 0$. -/
lemma integrable_inv_sq_add_sq {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun lam : ℝ ↦ (a ^ 2 + lam ^ 2)⁻¹) := by
  refine ((integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha)).const_mul (a ^ 2)⁻¹).congr
    (Filter.Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  have h : a ^ 2 * (1 + (a⁻¹ * lam) ^ 2) = a ^ 2 + lam ^ 2 := by
    calc a ^ 2 * (1 + (a⁻¹ * lam) ^ 2) = a ^ 2 + (a * a⁻¹) ^ 2 * lam ^ 2 := by ring
      _ = a ^ 2 + lam ^ 2 := by rw [mul_inv_cancel₀ ha]; ring
  rw [← h, mul_inv]

/-- Integrability of $\lambda \mapsto a / (a^2 + \lambda^2)$ on $\mathbb{R}$ for $a \neq 0$. -/
lemma integrable_div_sq_add_sq {a : ℝ} (ha : a ≠ 0) :
    Integrable (fun lam : ℝ ↦ a / (a ^ 2 + lam ^ 2)) := by
  simpa [div_eq_mul_inv] using (integrable_inv_sq_add_sq ha).const_mul a

/-- Exact Lebesgue integral identity $\int_{\mathbb{R}} \frac{d\lambda}{2\pi}
\frac{a}{a^2 + \lambda^2} = \frac{1}{2}\mathrm{sign}(a)$ for any nonzero real eigenvalue $a$. -/
theorem integral_spectralAsymmetry_scalar {a : ℝ} (ha : a ≠ 0) :
    (∫ lam : ℝ, (2 * Real.pi)⁻¹ * (a / (a ^ 2 + lam ^ 2))) = (1 / 2 : ℝ) * realSign a := by
  have hrew : ∀ lam : ℝ, (2 * Real.pi)⁻¹ * (a / (a ^ 2 + lam ^ 2)) =
      (2 * Real.pi)⁻¹ * a⁻¹ * (1 + (a⁻¹ * lam) ^ 2)⁻¹ := fun lam ↦ by
    have h : a ^ 2 * (1 + (a⁻¹ * lam) ^ 2) = a ^ 2 + lam ^ 2 := by
      calc a ^ 2 * (1 + (a⁻¹ * lam) ^ 2) = a ^ 2 + (a * a⁻¹) ^ 2 * lam ^ 2 := by ring
        _ = a ^ 2 + lam ^ 2 := by rw [mul_inv_cancel₀ ha]; ring
    rw [← h]; field_simp [ha]
  simp_rw [hrew]
  rw [integral_const_mul, integral_univ_inv_one_add_mul_sq]
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [realSign_of_neg hneg, abs_of_neg (inv_lt_zero.mpr hneg)]
    field_simp [ha, Real.pi_ne_zero]
  · rw [realSign_of_pos hpos, abs_of_pos (inv_pos.mpr hpos)]
    field_simp [ha, Real.pi_ne_zero]

/-- Integral identity $\int_{\mathbb{R}} \frac{a}{a^2 + \lambda^2}\,d\lambda =
\pi\,\mathrm{sign}(a)$ for $a \neq 0$. -/
lemma integral_div_sq_add_sq_eq {a : ℝ} (ha : a ≠ 0) :
    (∫ lam : ℝ, a / (a ^ 2 + lam ^ 2)) = Real.pi * realSign a := by
  have hs := integral_spectralAsymmetry_scalar ha
  rw [integral_const_mul] at hs
  have hmul := congrArg (fun t ↦ 2 * Real.pi * t) hs
  field_simp [Real.pi_ne_zero] at hmul ⊢
  linarith

/-- Vanishing of the Lebesgue integral of an odd real-valued function on $\mathbb{R}$. -/
lemma integral_odd_real {f : ℝ → ℝ} (hodd : ∀ x : ℝ, f (-x) = -f x) :
    (∫ x : ℝ, f x) = 0 := by
  have h1 : (∫ x : ℝ, f (-x)) = ∫ x : ℝ, f x := MeasureTheory.integral_neg_eq_self f volume
  have h2 : (∫ x : ℝ, f (-x)) = -(∫ x : ℝ, f x) := by simp_rw [hodd]; exact integral_neg f
  linarith

private lemma integral_inv_sq_add_pos_sq {A : ℝ} (hA : 0 < A) :
    (∫ x : ℝ, ((x ^ 2 + A ^ 2) ^ 2)⁻¹) = Real.pi / (2 * A ^ 3) := by
  have hprim : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t / (2 * A ^ 2 * (t ^ 2 + A ^ 2)))
      ((A ^ 2 - x ^ 2) / (2 * A ^ 2 * (x ^ 2 + A ^ 2) ^ 2)) x := fun x ↦ by
    have hden : 2 * A ^ 2 * (x ^ 2 + A ^ 2) ≠ 0 := by positivity
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + A ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (A ^ 2)
    have hd := (hasDerivAt_id x).div (hsq.const_mul (2 * A ^ 2)) hden
    exact hd.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ rfl) |>.congr_deriv
      (by field_simp [hA.ne', hden]; simp only [id_eq]; ring)
  have hcomb : ∀ x : ℝ, ((x ^ 2 + A ^ 2) ^ 2)⁻¹ =
      (A ^ 2 - x ^ 2) / (2 * A ^ 2 * (x ^ 2 + A ^ 2) ^ 2) +
        (2 * A ^ 2)⁻¹ * (A ^ 2 + x ^ 2)⁻¹ := fun x ↦ by
    have h1 : 0 < x ^ 2 + A ^ 2 := by positivity
    have h2 : 0 < A ^ 2 + x ^ 2 := by positivity
    field_simp [hA.ne', h1.ne', h2.ne']; ring
  have hint1 : Integrable (fun x : ℝ ↦ ((x ^ 2 + A ^ 2) ^ 2)⁻¹) :=
    ((integrable_inv_sq_add_sq hA.ne').const_mul (A ^ 2)⁻¹).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        have hle : (A ^ 2 + x ^ 2) * A ^ 2 ≤ (x ^ 2 + A ^ 2) ^ 2 := by nlinarith
        simpa [mul_inv] using inv_anti₀ (by positivity) hle)
  have hint2 : Integrable (fun x : ℝ ↦ (2 * A ^ 2)⁻¹ * (A ^ 2 + x ^ 2)⁻¹) :=
    (integrable_inv_sq_add_sq hA.ne').const_mul _
  have hint0 : Integrable (fun x : ℝ ↦ (A ^ 2 - x ^ 2) / (2 * A ^ 2 * (x ^ 2 + A ^ 2) ^ 2)) :=
    (hint1.sub hint2).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [Pi.sub_apply]; linarith [hcomb x])
  have htop : Tendsto (fun t : ℝ ↦ t / (2 * A ^ 2 * (t ^ 2 + A ^ 2))) atTop (𝓝 0) :=
    squeeze_zero_norm' (a := fun t : ℝ ↦ (2 * A ^ 2 * t)⁻¹)
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
          rw [Real.norm_of_nonneg (by positivity)]
          calc t / (2 * A ^ 2 * (t ^ 2 + A ^ 2)) ≤ t / (2 * A ^ 2 * t ^ 2) :=
                div_le_div_of_nonneg_left ht.le (by positivity) (by nlinarith)
            _ = (2 * A ^ 2 * t)⁻¹ := by field_simp [hA.ne', ht.ne'])
      (tendsto_inv_atTop_zero.comp (Tendsto.const_mul_atTop (by positivity) tendsto_id))
  have hbot : Tendsto (fun t : ℝ ↦ t / (2 * A ^ 2 * (t ^ 2 + A ^ 2))) atBot (𝓝 0) := by
    have hneg : (fun t : ℝ ↦ t / (2 * A ^ 2 * (t ^ 2 + A ^ 2))) =
        fun t : ℝ ↦ -((-t) / (2 * A ^ 2 * ((-t) ^ 2 + A ^ 2))) := by ext t; ring
    rw [hneg]; simpa using (htop.comp tendsto_neg_atBot_atTop).neg
  have h0 := integral_of_hasDerivAt_of_tendsto hprim hint0 hbot htop
  have hbase : (∫ x : ℝ, (A ^ 2 + x ^ 2)⁻¹) = Real.pi / A := by
    have h := integral_div_sq_add_sq_eq hA.ne'
    rw [realSign_of_pos hA, mul_one] at h
    have hp : (∫ x : ℝ, A / (A ^ 2 + x ^ 2)) = A * ∫ x : ℝ, (A ^ 2 + x ^ 2)⁻¹ := by
      simp_rw [div_eq_mul_inv]; exact integral_const_mul A _
    rw [hp] at h; field_simp [hA.ne'] at h ⊢; linarith
  simp_rw [hcomb]
  rw [integral_add hint0 hint2, h0, sub_self, zero_add, integral_const_mul, hbase]
  field_simp [hA.ne']

/-- Unitary eigenbasis matrix whose $n$-th column is the eigenvector $v_n$. -/
@[expose] def eigenbasisMatrix {N : ℕ} (v : Fin N → Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i n ↦ v n i

lemma eigenbasisMatrix_def {N : ℕ} (v : Fin N → Fin N → ℂ) :
    eigenbasisMatrix v = Matrix.of fun i n ↦ v n i := by rfl

@[simp, grind =]
lemma eigenbasisMatrix_apply {N : ℕ} (v : Fin N → Fin N → ℂ) (i n : Fin N) :
    eigenbasisMatrix v i n = v n i := by rfl

/-- Left unitarity $U^\dagger U = I$ for `eigenbasisMatrix v` of an orthonormal family $v$. -/
lemma eigenbasisMatrix_conjTranspose_mul {N : ℕ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0) :
    (eigenbasisMatrix v)ᴴ * eigenbasisMatrix v = 1 := by
  ext m n
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa [eigenbasisMatrix, Matrix.conjTranspose_apply, hermitianInner_apply] using hortho m n

/-- Right unitarity $U U^\dagger = I$ for `eigenbasisMatrix v` of an orthonormal family $v$. -/
lemma eigenbasisMatrix_mul_conjTranspose {N : ℕ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0) :
    eigenbasisMatrix v * (eigenbasisMatrix v)ᴴ = 1 :=
  mul_eq_one_comm.mpr (eigenbasisMatrix_conjTranspose_mul hortho)

/-- Diagonalization $(L - z I)^{-1} = U \mathrm{diag}((\lambda_n - z)^{-1}) U^\dagger$
in an orthonormal eigenbasis. -/
lemma resolvent_eq_eigenbasis_diagonal {N : ℕ} {L : Matrix (Fin N) (Fin N) ℂ}
    {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ} {z : ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, L *ᵥ v n = (eig n : ℂ) • v n)
    (hz : ∀ n : Fin N, (eig n : ℂ) - z ≠ 0) :
    (L - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      eigenbasisMatrix v * Matrix.diagonal (fun n ↦ ((eig n : ℂ) - z)⁻¹) *
        (eigenbasisMatrix v)ᴴ := by
  set U := eigenbasisMatrix v
  set D := Matrix.diagonal (fun n ↦ ((eig n : ℂ) - z)⁻¹)
  apply Matrix.inv_eq_right_inv
  have hLU : (L - z • (1 : Matrix (Fin N) (Fin N) ℂ)) * U =
      U * Matrix.diagonal (fun n ↦ (eig n : ℂ) - z) := by
    ext i n
    have hmul : (L * U) i n = (eig n : ℂ) * U i n := by
      calc (L * U) i n = (L *ᵥ v n) i := by
            simp [U, eigenbasisMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
        _ = (eig n : ℂ) * U i n := by simp [heig n, U, eigenbasisMatrix]
    rw [Matrix.sub_mul, Matrix.sub_apply, hmul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_apply, smul_eq_mul, Matrix.mul_diagonal]
    ring
  calc (L - z • (1 : Matrix (Fin N) (Fin N) ℂ)) * (U * D * Uᴴ)
      = ((L - z • (1 : Matrix (Fin N) (Fin N) ℂ)) * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun n ↦ (eig n : ℂ) - z) * D) * Uᴴ := by
        rw [hLU, Matrix.mul_assoc U]
    _ = U * 1 * Uᴴ := by
        congr 2; ext m n
        by_cases hmn : m = n
        · subst hmn; simp [D, mul_inv_cancel₀ (hz m)]
        · simp [D, hmn]
    _ = 1 := by rw [Matrix.mul_one]; exact eigenbasisMatrix_mul_conjTranspose hortho

/-- Bilinear eigenmode expansion $(L - z I)^{-1} = \sum_n (\lambda_n - z)^{-1}
|v_n\rangle\langle v_n|$ of the matrix Green function in an orthonormal eigenbasis. -/
theorem bilinear_resolvent_expansion {N : ℕ} {L : Matrix (Fin N) (Fin N) ℂ}
    {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ} {z : ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, L *ᵥ v n = (eig n : ℂ) • v n)
    (hz : ∀ n : Fin N, (eig n : ℂ) - z ≠ 0) :
    (L - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      ∑ n : Fin N, ((eig n : ℂ) - z)⁻¹ • Matrix.vecMulVec (v n) (star (v n)) := by
  rw [resolvent_eq_eigenbasis_diagonal hortho heig hz]
  ext i j
  simp [eigenbasisMatrix, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, mul_assoc, mul_left_comm]

/-- Spectral asymmetry formula $\mathrm{Re} \int_{\mathbb{R}} \frac{d\lambda}{2\pi}
\mathrm{tr}[(L - i\lambda I)^{-1}] = \frac{1}{2}\sum_n \mathrm{sign}(\lambda_n)$. -/
theorem integral_resolvent_trace_re_eq_spectralAsymmetrySum {N : ℕ}
    {L : Matrix (Fin N) (Fin N) ℂ} {eig : Fin N → ℝ} {v : Fin N → Fin N → ℂ}
    (hortho : ∀ m n : Fin N, hermitianInner (v m) (v n) = if m = n then 1 else 0)
    (heig : ∀ n : Fin N, L *ᵥ v n = (eig n : ℂ) • v n)
    (hnz : ∀ n : Fin N, eig n ≠ 0) :
    (∫ lam : ℝ, (2 * Real.pi)⁻¹ *
      (((L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace).re) =
      spectralAsymmetrySum eig := by
  have hpt : ∀ lam : ℝ,
      (((L - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace).re =
        ∑ n : Fin N, eig n / (eig n ^ 2 + lam ^ 2) := fun lam ↦ by
    rw [resolvent_eq_eigenbasis_diagonal hortho heig (fun n ↦ sub_I_mul_ne_zero (hnz n) lam),
      Matrix.trace_mul_cycle, eigenbasisMatrix_conjTranspose_mul hortho, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Complex.inv_re, normSq_sub_I_mul]; simp
  simp_rw [hpt, Finset.mul_sum]
  rw [MeasureTheory.integral_finsetSum _ fun n _ ↦ (integrable_div_sq_add_sq (hnz n)).const_mul _,
    spectralAsymmetrySum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ integral_spectralAsymmetry_scalar (hnz n)

/-- Signed zero-crossing count formula: for gapped spectra $\lambda_n^{\pm} \neq 0$, the
change in spectral asymmetry $\nu_+ - \nu_-$ equals the signed integer count of modes crossing
zero energy from negative to positive minus those crossing from positive to negative. -/
theorem spectralAsymmetrySum_sub_eq_signedCrossingCount {N : ℕ}
    {eigMinus eigPlus : Fin N → ℝ}
    (hnzMinus : ∀ n : Fin N, eigMinus n ≠ 0)
    (hnzPlus : ∀ n : Fin N, eigPlus n ≠ 0) :
    spectralAsymmetrySum eigPlus - spectralAsymmetrySum eigMinus =
      (((Finset.univ.filter (fun n : Fin N ↦ eigMinus n < 0 ∧ 0 < eigPlus n)).card : ℤ) -
        ((Finset.univ.filter (fun n : Fin N ↦ eigPlus n < 0 ∧ 0 < eigMinus n)).card : ℤ) :
          ℝ) := by
  rw [spectralAsymmetrySum_apply, spectralAsymmetrySum_apply, ← mul_sub, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  have hterm : ∀ n : Fin N,
      (1 / 2 : ℝ) * (realSign (eigPlus n) - realSign (eigMinus n)) =
        (if eigMinus n < 0 ∧ 0 < eigPlus n then (1 : ℝ) else 0) -
          (if eigPlus n < 0 ∧ 0 < eigMinus n then (1 : ℝ) else 0) := fun n ↦ by
    rcases lt_or_gt_of_ne (hnzMinus n) with hMneg | hMpos <;>
      rcases lt_or_gt_of_ne (hnzPlus n) with hPneg | hPpos
    · rw [realSign_of_neg hPneg, realSign_of_neg hMneg]
      have hc1 : ¬(eigMinus n < 0 ∧ 0 < eigPlus n) := fun h ↦ lt_asymm hPneg h.2
      have hc2 : ¬(eigPlus n < 0 ∧ 0 < eigMinus n) := fun h ↦ lt_asymm hMneg h.2
      simp only [hc1, hc2, ite_false]; norm_num
    · rw [realSign_of_pos hPpos, realSign_of_neg hMneg]
      have hc1 : eigMinus n < 0 ∧ 0 < eigPlus n := ⟨hMneg, hPpos⟩
      have hc2 : ¬(eigPlus n < 0 ∧ 0 < eigMinus n) := fun h ↦ lt_asymm hPpos h.1
      simp only [hc1, hc2, ite_false]; norm_num
    · rw [realSign_of_neg hPneg, realSign_of_pos hMpos]
      have hc1 : ¬(eigMinus n < 0 ∧ 0 < eigPlus n) := fun h ↦ lt_asymm hMpos h.1
      have hc2 : eigPlus n < 0 ∧ 0 < eigMinus n := ⟨hPneg, hMpos⟩
      simp only [hc1, hc2, ite_false]; norm_num
    · rw [realSign_of_pos hPpos, realSign_of_pos hMpos]
      have hc1 : ¬(eigMinus n < 0 ∧ 0 < eigPlus n) := fun h ↦ lt_asymm hMpos h.1
      have hc2 : ¬(eigPlus n < 0 ∧ 0 < eigMinus n) := fun h ↦ lt_asymm hPpos h.1
      simp only [hc1, hc2, ite_false]; norm_num
  rw [Finset.sum_congr rfl fun n _ ↦ hterm n, Finset.sum_sub_distrib, Finset.sum_boole,
    Finset.sum_boole]
  push_cast
  rfl

/-- Resolvent mode-crossing count identity: for two gapped operators $L_-, L_+$, the difference of
their Cauchy resolvent spectral-asymmetry integrals equals the signed integer count of modes
crossing zero energy. -/
theorem resolvent_spectralAsymmetry_modeCrossingCount {N : ℕ}
    {LMinus LPlus : Matrix (Fin N) (Fin N) ℂ}
    {eigMinus eigPlus : Fin N → ℝ} {vMinus vPlus : Fin N → Fin N → ℂ}
    (horthoMinus : ∀ m n : Fin N, hermitianInner (vMinus m) (vMinus n) = if m = n then 1 else 0)
    (heigMinus : ∀ n : Fin N, LMinus *ᵥ vMinus n = (eigMinus n : ℂ) • vMinus n)
    (hnzMinus : ∀ n : Fin N, eigMinus n ≠ 0)
    (horthoPlus : ∀ m n : Fin N, hermitianInner (vPlus m) (vPlus n) = if m = n then 1 else 0)
    (heigPlus : ∀ n : Fin N, LPlus *ᵥ vPlus n = (eigPlus n : ℂ) • vPlus n)
    (hnzPlus : ∀ n : Fin N, eigPlus n ≠ 0) :
    (∫ lam : ℝ, (2 * Real.pi)⁻¹ *
      (((LPlus - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace).re) -
      (∫ lam : ℝ, (2 * Real.pi)⁻¹ *
        (((LMinus - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace).re) =
      (((Finset.univ.filter (fun n : Fin N ↦ eigMinus n < 0 ∧ 0 < eigPlus n)).card : ℤ) -
        ((Finset.univ.filter (fun n : Fin N ↦ eigPlus n < 0 ∧ 0 < eigMinus n)).card : ℤ) :
          ℝ) := by
  rw [integral_resolvent_trace_re_eq_spectralAsymmetrySum horthoPlus heigPlus hnzPlus,
    integral_resolvent_trace_re_eq_spectralAsymmetrySum horthoMinus heigMinus hnzMinus,
    spectralAsymmetrySum_sub_eq_signedCrossingCount hnzMinus hnzPlus]

/-- Intermediate-value mode-crossing theorem: if the continuous eigenvalues $\lambda_n(k)$ are
nonzero at the endpoints $\pm K$ and $\nu(K) \neq \nu(-K)$, then at least one branch vanishes at
some $k$ in `Set.uIcc (-K) K`. -/
theorem exists_zero_crossing_of_spectralAsymmetrySum_ne {N : ℕ}
    {eig : ℝ → Fin N → ℝ} {K : ℝ}
    (heig_cont : ∀ n : Fin N, ContinuousOn (fun k ↦ eig k n) (Set.uIcc (-K) K))
    (hnzMinus : ∀ n : Fin N, eig (-K) n ≠ 0)
    (hnzPlus : ∀ n : Fin N, eig K n ≠ 0)
    (hne : spectralAsymmetrySum (eig K) ≠ spectralAsymmetrySum (eig (-K))) :
    ∃ n : Fin N, ∃ k ∈ Set.uIcc (-K) K, eig k n = 0 := by
  have hsub : spectralAsymmetrySum (eig K) - spectralAsymmetrySum (eig (-K)) ≠ 0 :=
    sub_ne_zero.mpr hne
  rw [spectralAsymmetrySum_sub_eq_signedCrossingCount hnzMinus hnzPlus] at hsub
  by_cases h1 : (Finset.univ.filter (fun n : Fin N ↦ eig (-K) n < 0 ∧ 0 < eig K n)).Nonempty
  · rcases h1 with ⟨n, hn⟩
    have hn' := (Finset.mem_filter.mp hn).2
    have h0 : (0 : ℝ) ∈ Set.Icc (eig (-K) n) (eig K n) := ⟨hn'.1.le, hn'.2.le⟩
    rcases isPreconnected_uIcc.intermediate_value Set.left_mem_uIcc Set.right_mem_uIcc
        (heig_cont n) h0 with ⟨k, hk, hkz⟩
    exact ⟨n, k, hk, hkz⟩
  · by_cases h2 : (Finset.univ.filter (fun n : Fin N ↦ eig K n < 0 ∧ 0 < eig (-K) n)).Nonempty
    · rcases h2 with ⟨n, hn⟩
      have hn' := (Finset.mem_filter.mp hn).2
      have h0 : (0 : ℝ) ∈ Set.Icc (eig K n) (eig (-K) n) := ⟨hn'.1.le, hn'.2.le⟩
      rcases isPreconnected_uIcc.intermediate_value Set.right_mem_uIcc Set.left_mem_uIcc
          (heig_cont n) h0 with ⟨k, hk, hkz⟩
      exact ⟨n, k, hk, hkz⟩
    · exfalso
      rw [Finset.not_nonempty_iff_eq_empty.mp h1, Finset.not_nonempty_iff_eq_empty.mp h2] at hsub
      simp at hsub

private example :
    spectralAsymmetrySum (![1, 1] : Fin 2 → ℝ) -
        spectralAsymmetrySum (![-1, 1] : Fin 2 → ℝ) = 1 ∧
      spectralAsymmetrySum (![-1, -2] : Fin 2 → ℝ) -
        spectralAsymmetrySum (![1, 2] : Fin 2 → ℝ) = -2 ∧
      (∫ lam : ℝ, (2 * Real.pi)⁻¹ *
        (((Matrix.diagonal ![(1 : ℂ), 1] -
          (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹).trace).re) -
        (∫ lam : ℝ, (2 * Real.pi)⁻¹ *
          (((Matrix.diagonal ![(-1 : ℂ), 1] -
            (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹).trace).re) = 1 ∧
      (∃ n : Fin 2, ∃ k ∈ Set.uIcc (-1 : ℝ) 1, (![k, 1] : Fin 2 → ℝ) n = 0) ∧
      (∃ n : Fin 2, ∃ k ∈ Set.uIcc (-1 : ℝ) 1, (![-k, -(2 * k)] : Fin 2 → ℝ) n = 0) := by
  have h1 :
      spectralAsymmetrySum (![1, 1] : Fin 2 → ℝ) -
        spectralAsymmetrySum (![-1, 1] : Fin 2 → ℝ) = 1 := by
    rw [spectralAsymmetrySum_sub_eq_signedCrossingCount
      (by intro n; fin_cases n <;> norm_num) (by intro n; fin_cases n <;> norm_num)]
    have hf1 :
        Finset.univ.filter (fun n : Fin 2 ↦
          (![-1, 1] : Fin 2 → ℝ) n < 0 ∧ 0 < (![1, 1] : Fin 2 → ℝ) n) = {0} := by
      ext n; fin_cases n <;> simp
    have hf2 :
        Finset.univ.filter (fun n : Fin 2 ↦
          (![1, 1] : Fin 2 → ℝ) n < 0 ∧ 0 < (![-1, 1] : Fin 2 → ℝ) n) = ∅ := by
      ext n; fin_cases n <;> simp
    rw [hf1, hf2]; norm_num
  have h2 :
      spectralAsymmetrySum (![-1, -2] : Fin 2 → ℝ) -
        spectralAsymmetrySum (![1, 2] : Fin 2 → ℝ) = -2 := by
    rw [spectralAsymmetrySum_sub_eq_signedCrossingCount
      (by intro n; fin_cases n <;> norm_num) (by intro n; fin_cases n <;> norm_num)]
    have hf1 :
        Finset.univ.filter (fun n : Fin 2 ↦
          (![1, 2] : Fin 2 → ℝ) n < 0 ∧ 0 < (![-1, -2] : Fin 2 → ℝ) n) = ∅ := by
      ext n; fin_cases n <;> simp
    have hf2 :
        Finset.univ.filter (fun n : Fin 2 ↦
          (![-1, -2] : Fin 2 → ℝ) n < 0 ∧ 0 < (![1, 2] : Fin 2 → ℝ) n) = Finset.univ := by
      ext n; fin_cases n <;> simp
    rw [hf1, hf2]; norm_num
  refine ⟨h1, h2, ?_, ?_, ?_⟩
  · let v : Fin 2 → Fin 2 → ℂ := ![ ![1, 0], ![0, 1] ]
    have hortho : ∀ m n : Fin 2, hermitianInner (v m) (v n) = if m = n then 1 else 0 :=
      fun m n ↦ by fin_cases m <;> fin_cases n <;> simp [v, hermitianInner_apply]
    have hM : ∀ n : Fin 2,
        Matrix.diagonal ![(-1 : ℂ), 1] *ᵥ v n = ((![(-1 : ℝ), 1] n : ℝ) : ℂ) • v n :=
      fun n ↦ by fin_cases n <;> ext i <;> fin_cases i <;> simp [v, Matrix.mulVec, dotProduct]
    have hP : ∀ n : Fin 2,
        Matrix.diagonal ![(1 : ℂ), 1] *ᵥ v n = ((![(1 : ℝ), 1] n : ℝ) : ℂ) • v n :=
      fun n ↦ by fin_cases n <;> ext i <;> fin_cases i <;> simp [v, Matrix.mulVec, dotProduct]
    rw [resolvent_spectralAsymmetry_modeCrossingCount hortho hM
      (by intro n; fin_cases n <;> norm_num) hortho hP (by intro n; fin_cases n <;> norm_num)]
    rw [← spectralAsymmetrySum_sub_eq_signedCrossingCount
      (by intro n; fin_cases n <;> norm_num) (by intro n; fin_cases n <;> norm_num)]
    exact h1
  · refine exists_zero_crossing_of_spectralAsymmetrySum_ne (eig := fun k ↦ ![k, 1]) (K := 1)
      (fun n ↦ by fin_cases n <;> fun_prop) (by intro n; fin_cases n <;> norm_num)
      (by intro n; fin_cases n <;> norm_num) ?_
    exact fun h ↦ by linarith
  · refine exists_zero_crossing_of_spectralAsymmetrySum_ne
      (eig := fun k ↦ ![-k, -(2 * k)]) (K := 1)
      (fun n ↦ by fin_cases n <;> fun_prop) (by intro n; fin_cases n <;> norm_num)
      (by intro n; fin_cases n <;> norm_num) ?_
    have hL : (![(-1 : ℝ), -(2 * 1)] : Fin 2 → ℝ) = ![-1, -2] := by
      ext n; fin_cases n <;> norm_num
    have hR : (![-(-1 : ℝ), -(2 * (-1))] : Fin 2 → ℝ) = ![1, 2] := by
      ext n; fin_cases n <;> norm_num
    rw [hL, hR]
    exact fun h ↦ by linarith

/-- Zeroth-order local homogeneous Green matrix $G_0(z) = (L - z I)^{-1}$. -/
noncomputable def zerothGreen {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    Matrix (Fin N) (Fin N) ℂ := (L - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹

lemma zerothGreen_def {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    zerothGreen L z = (L - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by rfl

@[simp, grind =]
lemma zerothGreen_apply {N : ℕ} (L : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :
    zerothGreen L z = (L - z • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by rfl

/-- First-order Wigner-gradient Green correction
$G_1 = -\frac{i}{2} G_0 (\partial_X L \, \partial_{k_x} G_0 - \partial_{k_x} L \, \partial_X G_0)$.
-/
noncomputable def firstOrderGreen {N : ℕ}
    (G0 dX_L dkx_L dX_G0 dkx_G0 : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  -((Complex.I / 2 : ℂ)) • (G0 * (dX_L * dkx_G0 - dkx_L * dX_G0))

lemma firstOrderGreen_def {N : ℕ} (G0 dX_L dkx_L dX_G0 dkx_G0 : Matrix (Fin N) (Fin N) ℂ) :
    firstOrderGreen G0 dX_L dkx_L dX_G0 dkx_G0 =
      -((Complex.I / 2 : ℂ)) • (G0 * (dX_L * dkx_G0 - dkx_L * dX_G0)) := by rfl

@[simp, grind =]
lemma firstOrderGreen_apply {N : ℕ} (G0 dX_L dkx_L dX_G0 dkx_G0 : Matrix (Fin N) (Fin N) ℂ) :
    firstOrderGreen G0 dX_L dkx_L dX_G0 dkx_G0 =
      -((Complex.I / 2 : ℂ)) • (G0 * (dX_L * dkx_G0 - dkx_L * dX_G0)) := by rfl

/-- First-order inhomogeneous Green equation $(L - z I) G_1 = -\frac{i}{2}
(\partial_X L \, \partial_{k_x} G_0 - \partial_{k_x} L \, \partial_X G_0)$. -/
theorem mul_firstOrderGreen_eq {N : ℕ} {L G0 dX_L dkx_L dX_G0 dkx_G0 : Matrix (Fin N) (Fin N) ℂ}
    {z : ℂ} (hG0 : (L - z • (1 : Matrix (Fin N) (Fin N) ℂ)) * G0 = 1) :
    (L - z • (1 : Matrix (Fin N) (Fin N) ℂ)) * firstOrderGreen G0 dX_L dkx_L dX_G0 dkx_G0 =
      -((Complex.I / 2 : ℂ)) • (dX_L * dkx_G0 - dkx_L * dX_G0) := by
  rw [firstOrderGreen_def, Matrix.mul_smul, ← Matrix.mul_assoc, hG0, Matrix.one_mul]

/-- Trace real-part identity $\mathrm{Re}\,\mathrm{tr}[G_1] = \frac{1}{2}\mathrm{Im}\,\mathrm{tr}
[G_0 \partial_X L \partial_{k_x} G_0 - G_0 \partial_{k_x} L \partial_X G_0]$. -/
theorem firstOrderGreen_trace_re {N : ℕ}
    (G0 dX_L dkx_L dX_G0 dkx_G0 : Matrix (Fin N) (Fin N) ℂ) :
    (firstOrderGreen G0 dX_L dkx_L dX_G0 dkx_G0).trace.re =
      (1 / 2 : ℝ) * (G0 * dX_L * dkx_G0 - G0 * dkx_L * dX_G0).trace.im := by
  rw [firstOrderGreen_def, Matrix.mul_sub]
  simp [Matrix.mul_assoc, Complex.mul_re, div_eq_mul_inv, mul_comm]

/-- Repaired three-derivative Green trace identity converting $\mathrm{Im}\,\mathrm{tr}[\cdots]$
into $-\mathrm{Re}\,\mathrm{tr}[\cdots]$ upon inserting $\partial_\lambda (L - i\lambda I) =
-i I$. -/
theorem firstOrderGreen_trace_im_eq_neg_re_three_deriv {N : ℕ}
    (G0 dX_L dkx_L : Matrix (Fin N) (Fin N) ℂ) :
    let dX_G0 := -(G0 * dX_L * G0)
    let dkx_G0 := -(G0 * dkx_L * G0)
    let dlam_G0Inv := -Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)
    (G0 * dX_L * dkx_G0 - G0 * dkx_L * dX_G0).trace.im =
      -(G0 * dX_L * G0 * dkx_L * G0 * dlam_G0Inv -
          G0 * dkx_L * G0 * dX_L * G0 * dlam_G0Inv).trace.re := by
  dsimp only
  have hmat :
      G0 * dX_L * G0 * dkx_L * G0 * (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) -
        G0 * dkx_L * G0 * dX_L * G0 * (-Complex.I • (1 : Matrix (Fin N) (Fin N) ℂ)) =
      Complex.I • (G0 * dX_L * -(G0 * dkx_L * G0) - G0 * dkx_L * -(G0 * dX_L * G0)) := by
    simp [Matrix.mul_assoc, sub_eq_add_neg, add_comm]
  rw [hmat, Matrix.trace_smul, smul_eq_mul]; simp [Complex.mul_re]

/-- Zeroth-order Green matrix $(X\sigma_x + k_x\sigma_y + m\sigma_z - i\lambda I)^{-1}$ for the
two-dimensional massive Dirac operator. -/
noncomputable def dirac2DMassiveGreen0 (m lam X kx : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
    (TauCeti.pauli ![X, kx, m] + (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ))

lemma dirac2DMassiveGreen0_def (m lam X kx : ℝ) :
    dirac2DMassiveGreen0 m lam X kx =
      ((X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2 : ℝ) : ℂ)⁻¹ •
        (TauCeti.pauli ![X, kx, m] +
          (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by rfl

/-- Exact inverse verification $(L(X, k_x) - i\lambda I) G_0 = I$ for the massive two-dimensional
Dirac Green matrix whenever $m \neq 0$. -/
theorem dirac2DMassiveGreen0_eq_zerothGreen {m : ℝ} (hm : m ≠ 0) (lam X kx : ℝ) :
    dirac2DMassiveGreen0 m lam X kx =
      zerothGreen (TauCeti.pauli ![X, kx, m]) (Complex.I * (lam : ℂ)) := by
  rw [zerothGreen_def]; symm; apply Matrix.inv_eq_right_inv
  rw [dirac2DMassiveGreen0_def, Matrix.mul_smul]
  set P := TauCeti.pauli ![X, kx, m]
  have hP2 : P * P = ((X ^ 2 + kx ^ 2 + m ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [TauCeti.pauli_mul_self]; congr 1; simp [Fin.sum_univ_three, dotProduct, sq]
  have hprod : (P - (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (P + (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, hP2]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring_nf <;> simp [Complex.I_sq]
  rw [hprod, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_smul]

private lemma dirac2DMassive_three_deriv_trace_eq (m lam X kx : ℝ) :
    let G0 := dirac2DMassiveGreen0 m lam X kx
    let dX_L := TauCeti.pauli ![1, 0, 0]
    let dkx_L := TauCeti.pauli ![0, 1, 0]
    let dlam_G0Inv := -Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (G0 * dX_L * G0 * dkx_L * G0 * dlam_G0Inv -
      G0 * dkx_L * G0 * dX_L * G0 * dlam_G0Inv).trace =
      ((-4 * m / (X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2) ^ 2 : ℝ) : ℂ) := by
  dsimp only
  by_cases hS : X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2 = 0
  · have hG0 : dirac2DMassiveGreen0 m lam X kx = 0 := by rw [dirac2DMassiveGreen0_def, hS]; simp
    have hm0 : m = 0 := by nlinarith
    rw [hG0, hm0]; simp
  · have hSc : ((X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hS
    set S : ℂ := ((X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2 : ℝ) : ℂ)
    set Q : Matrix (Fin 2) (Fin 2) ℂ :=
      TauCeti.pauli ![X, kx, m] + (Complex.I * (lam : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    set σ₁ := TauCeti.pauli ![1, 0, 0]
    set σ₂ := TauCeti.pauli ![0, 1, 0]
    have hfac :
        dirac2DMassiveGreen0 m lam X kx * σ₁ * dirac2DMassiveGreen0 m lam X kx * σ₂ *
            dirac2DMassiveGreen0 m lam X kx * (-Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
          dirac2DMassiveGreen0 m lam X kx * σ₂ * dirac2DMassiveGreen0 m lam X kx * σ₁ *
            dirac2DMassiveGreen0 m lam X kx * (-Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        (S⁻¹ ^ 3 * (-Complex.I)) • (Q * σ₁ * Q * σ₂ * Q - Q * σ₂ * Q * σ₁ * Q) := by
      have hG : dirac2DMassiveGreen0 m lam X kx = S⁻¹ • Q := rfl
      rw [hG]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, ← smul_sub, smul_smul]
      rw [show -Complex.I * (S⁻¹ * (S⁻¹ * S⁻¹)) = S⁻¹ ^ 3 * (-Complex.I) by ring]
    have hQ : (Q * σ₁ * Q * σ₂ * Q - Q * σ₂ * Q * σ₁ * Q).trace =
        -4 * Complex.I * (m : ℂ) * S := by
      set a : ℂ := (m : ℂ) + Complex.I * (lam : ℂ)
      set b : ℂ := (X : ℂ) - Complex.I * (kx : ℂ)
      set c : ℂ := (X : ℂ) + Complex.I * (kx : ℂ)
      set d : ℂ := -(m : ℂ) + Complex.I * (lam : ℂ)
      have hPQ : Q = Matrix.of ![![a, b], ![c, d]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q, TauCeti.pauli_apply, a, b, c, d] <;> ring
      have hσ1 : σ₁ = Matrix.of ![![0, 1], ![1, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ₁, TauCeti.pauli_apply]
      have hσ2 : σ₂ = Matrix.of ![![0, -Complex.I], ![Complex.I, 0]] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σ₂, TauCeti.pauli_apply]
      have hM : σ₁ * Q * σ₂ - σ₂ * Q * σ₁ =
          Matrix.of ![![2 * Complex.I * d, 0], ![0, -2 * Complex.I * a]] := by
        rw [hPQ, hσ1, hσ2]
        ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring
      have htr : (Q * σ₁ * Q * σ₂ * Q - Q * σ₂ * Q * σ₁ * Q).trace =
          ((σ₁ * Q * σ₂ - σ₂ * Q * σ₁) * (Q * Q)).trace := by
        have h1 : Q * σ₁ * Q * σ₂ * Q - Q * σ₂ * Q * σ₁ * Q =
            Q * ((σ₁ * Q * σ₂ - σ₂ * Q * σ₁) * Q) := by
          simp [Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
        rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc]
      have hQQ0 : (Q * Q) 0 0 = a * a + b * c := by
        rw [hPQ]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hQQ1 : (Q * Q) 1 1 = c * b + d * d := by
        rw [hPQ]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      have htrM : ∀ K : Matrix (Fin 2) (Fin 2) ℂ,
          (Matrix.of ![![2 * Complex.I * d, 0], ![0, -2 * Complex.I * a]] * K).trace =
            2 * Complex.I * (d * K 0 0 - a * K 1 1) := fun K ↦ by
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [htr, hM, htrM (Q * Q), hQQ0, hQQ1]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have had : a - d = 2 * (m : ℂ) := by dsimp [a, d]; ring
      have hdet : a * d - b * c = -S := by
        dsimp [a, b, c, d, S]; push_cast; ring_nf; rw [hI2]; ring
      linear_combination 2 * Complex.I * (a * d - b * c) * had +
        2 * Complex.I * (2 * (m : ℂ)) * hdet
    rw [hfac, Matrix.trace_smul, smul_eq_mul, hQ]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [Complex.ofReal_div, Complex.ofReal_pow]
    have hnum : ((-4 * m : ℝ) : ℂ) = (-4 : ℂ) * (m : ℂ) := by push_cast; ring
    have hden : ((X ^ 2 + kx ^ 2 + m ^ 2 + lam ^ 2 : ℝ) : ℂ) ^ 2 = S ^ 2 := rfl
    rw [hnum, hden]
    field_simp [hSc]
    rw [hI2]; ring

/-- Counterexample to the literal imaginary-part formula for the three-derivative Green trace:
on $L(X, k_x) = X\sigma_x + k_x\sigma_y + m\sigma_z$, the imaginary part vanishes identically. -/
theorem dirac2DMassive_three_deriv_trace_im_eq_zero (m lam X kx : ℝ) :
    let G0 := dirac2DMassiveGreen0 m lam X kx
    let dX_L := TauCeti.pauli ![1, 0, 0]
    let dkx_L := TauCeti.pauli ![0, 1, 0]
    let dlam_G0Inv := -Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (G0 * dX_L * G0 * dkx_L * G0 * dlam_G0Inv -
      G0 * dkx_L * G0 * dX_L * G0 * dlam_G0Inv).trace.im = 0 := by
  dsimp only; rw [dirac2DMassive_three_deriv_trace_eq]; exact Complex.ofReal_im _

private lemma rpow_three_halves_eq {y : ℝ} (hy : 0 < y) :
    y ^ (3 / 2 : ℝ) = y * Real.sqrt y := by
  rw [Real.sqrt_eq_rpow, show (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) by norm_num,
    Real.rpow_add hy, Real.rpow_one]

private lemma integral_inv_sq_add_rpow_three_halves {A : ℝ} (hA : 0 < A) :
    (∫ x : ℝ, (x ^ 2 + A ^ 2) ^ (-(3 / 2 : ℝ))) = 2 / A ^ 2 := by
  have hprim : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t / (A ^ 2 * Real.sqrt (t ^ 2 + A ^ 2)))
      ((x ^ 2 + A ^ 2) ^ (-(3 / 2 : ℝ))) x := fun x ↦ by
    have hpos : 0 < x ^ 2 + A ^ 2 := by positivity
    have hsp : 0 < Real.sqrt (x ^ 2 + A ^ 2) := Real.sqrt_pos.mpr hpos
    have hbase : HasDerivAt (fun t : ℝ ↦ t ^ 2 + A ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (A ^ 2)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + A ^ 2))
        (x / Real.sqrt (x ^ 2 + A ^ 2)) x :=
      ((Real.hasDerivAt_sqrt hpos.ne').comp x hbase).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by field_simp [hsp.ne'])
    refine ((hasDerivAt_id x).div (hsqrt.const_mul (A ^ 2)) (by positivity)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    rw [Real.rpow_neg hpos.le, rpow_three_halves_eq hpos]
    have hsq := Real.sq_sqrt hpos.le
    simp only [id_eq]
    field_simp [hA.ne', hpos.ne', hsp.ne']; nlinarith
  have hcont : Continuous (fun x : ℝ ↦ (x ^ 2 + A ^ 2) ^ (-(3 / 2 : ℝ))) :=
    Continuous.rpow_const (by fun_prop) fun x ↦ Or.inl (by positivity)
  have hint : Integrable (fun x : ℝ ↦ (x ^ 2 + A ^ 2) ^ (-(3 / 2 : ℝ))) :=
    ((integrable_inv_sq_add_sq hA.ne').const_mul A⁻¹).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        have hpos : 0 < x ^ 2 + A ^ 2 := by positivity
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.rpow_neg hpos.le,
          rpow_three_halves_eq hpos]
        have hAge : A ≤ Real.sqrt (x ^ 2 + A ^ 2) := by
          have := Real.sqrt_le_sqrt (show A ^ 2 ≤ x ^ 2 + A ^ 2 by nlinarith)
          rwa [Real.sqrt_sq hA.le] at this
        have hle : (A ^ 2 + x ^ 2) * A ≤ (x ^ 2 + A ^ 2) * Real.sqrt (x ^ 2 + A ^ 2) := by
          nlinarith
        simpa [mul_inv] using inv_anti₀ (by positivity) hle)
  have htop : Tendsto (fun t : ℝ ↦ t / (A ^ 2 * Real.sqrt (t ^ 2 + A ^ 2)))
      atTop (𝓝 (1 / A ^ 2)) := by
    have hrew : ∀ᶠ t : ℝ in atTop,
        t / (A ^ 2 * Real.sqrt (t ^ 2 + A ^ 2)) = (A ^ 2 * Real.sqrt (1 + A ^ 2 / t ^ 2))⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hsq : Real.sqrt (t ^ 2 + A ^ 2) = t * Real.sqrt (1 + A ^ 2 / t ^ 2) := by
        calc Real.sqrt (t ^ 2 + A ^ 2)
            = Real.sqrt (t ^ 2 * (1 + A ^ 2 / t ^ 2)) := by congr 1; field_simp [ht.ne']
          _ = Real.sqrt (t ^ 2) * Real.sqrt (1 + A ^ 2 / t ^ 2) := Real.sqrt_mul (sq_nonneg t) _
          _ = t * Real.sqrt (1 + A ^ 2 / t ^ 2) := by rw [Real.sqrt_sq ht.le]
      rw [hsq]; field_simp [ht.ne', hA.ne']
    rw [tendsto_congr' hrew]
    have ht0 : Tendsto (fun t : ℝ ↦ A ^ 2 / t ^ 2) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (A ^ 2)
    have h1 : Tendsto (fun t : ℝ ↦ Real.sqrt (1 + A ^ 2 / t ^ 2)) atTop (𝓝 1) := by
      have hc : ContinuousAt Real.sqrt 1 := Real.continuous_sqrt.continuousAt
      have hadd : Tendsto (fun t : ℝ ↦ 1 + A ^ 2 / t ^ 2) atTop (𝓝 1) := by
        simpa using ht0.const_add 1
      have hcomp := hc.tendsto.comp hadd
      simpa [Function.comp_def, Real.sqrt_one] using hcomp
    have h2 : Tendsto (fun t : ℝ ↦ A ^ 2 * Real.sqrt (1 + A ^ 2 / t ^ 2)) atTop (𝓝 (A ^ 2)) := by
      simpa using h1.const_mul (A ^ 2)
    simpa [one_div] using h2.inv₀ (by positivity)
  have hbot : Tendsto (fun t : ℝ ↦ t / (A ^ 2 * Real.sqrt (t ^ 2 + A ^ 2)))
      atBot (𝓝 (-(1 / A ^ 2))) := by
    have hneg : (fun t : ℝ ↦ t / (A ^ 2 * Real.sqrt (t ^ 2 + A ^ 2))) =
        fun t : ℝ ↦ -((-t) / (A ^ 2 * Real.sqrt ((-t) ^ 2 + A ^ 2))) := by
      ext t; ring_nf
    rw [hneg]; exact (htop.comp tendsto_neg_atBot_atTop).neg
  rw [integral_of_hasDerivAt_of_tendsto hprim hint hbot htop]; ring_nf

/-- Exact three-dimensional spectral asymmetry integral on the massive two-dimensional Dirac
operator ($m \neq 0$), evaluating to $\frac{1}{2}\mathrm{sign}(m) \neq 0$. -/
theorem dirac2DMassive_spectralAsymmetry_integral {m : ℝ} (hm : m ≠ 0) :
    let dX_L := TauCeti.pauli ![1, 0, 0]
    let dkx_L := TauCeti.pauli ![0, 1, 0]
    let dlam_G0Inv := -Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)
    (8 * Real.pi ^ 2)⁻¹ *
      (∫ lam : ℝ, ∫ kx : ℝ, ∫ X : ℝ,
        -((dirac2DMassiveGreen0 m lam X kx * dX_L * dirac2DMassiveGreen0 m lam X kx *
            dkx_L * dirac2DMassiveGreen0 m lam X kx * dlam_G0Inv -
          dirac2DMassiveGreen0 m lam X kx * dkx_L * dirac2DMassiveGreen0 m lam X kx *
            dX_L * dirac2DMassiveGreen0 m lam X kx * dlam_G0Inv).trace.re)) =
      (1 / 2 : ℝ) * realSign m ∧ (1 / 2 : ℝ) * realSign m ≠ 0 := by
  dsimp only
  have hpt : ∀ lam kx X : ℝ,
      -((dirac2DMassiveGreen0 m lam X kx * TauCeti.pauli ![1, 0, 0] *
          dirac2DMassiveGreen0 m lam X kx * TauCeti.pauli ![0, 1, 0] *
          dirac2DMassiveGreen0 m lam X kx * (-Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ)) -
        dirac2DMassiveGreen0 m lam X kx * TauCeti.pauli ![0, 1, 0] *
          dirac2DMassiveGreen0 m lam X kx * TauCeti.pauli ![1, 0, 0] *
          dirac2DMassiveGreen0 m lam X kx * (-Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))).trace.re)
        = (4 * m) * ((X ^ 2 + (Real.sqrt (kx ^ 2 + m ^ 2 + lam ^ 2)) ^ 2) ^ 2)⁻¹ :=
    fun lam kx X ↦ by
      rw [dirac2DMassive_three_deriv_trace_eq, Complex.ofReal_re, Real.sq_sqrt (by positivity)]
      ring
  simp_rw [hpt]
  have hX : ∀ lam kx : ℝ,
      (∫ X : ℝ, (4 * m) * ((X ^ 2 + (Real.sqrt (kx ^ 2 + m ^ 2 + lam ^ 2)) ^ 2) ^ 2)⁻¹) =
        (2 * Real.pi * m) * (kx ^ 2 + (Real.sqrt (m ^ 2 + lam ^ 2)) ^ 2) ^ (-(3 / 2 : ℝ)) :=
    fun lam kx ↦ by
      have hpos : 0 < kx ^ 2 + m ^ 2 + lam ^ 2 := by positivity
      rw [integral_const_mul, integral_inv_sq_add_pos_sq (Real.sqrt_pos.mpr hpos),
        Real.sq_sqrt (by positivity), Real.rpow_neg (by positivity)]
      have hpow : (Real.sqrt (kx ^ 2 + m ^ 2 + lam ^ 2)) ^ 3 =
          (kx ^ 2 + (m ^ 2 + lam ^ 2)) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_eq (by positivity), pow_succ, Real.sq_sqrt hpos.le]; ring_nf
      rw [hpow]; ring
  simp_rw [hX]
  have hkx : ∀ lam : ℝ, (∫ kx : ℝ, (2 * Real.pi * m) *
      (kx ^ 2 + (Real.sqrt (m ^ 2 + lam ^ 2)) ^ 2) ^ (-(3 / 2 : ℝ))) =
      (4 * Real.pi) * (m / (m ^ 2 + lam ^ 2)) := fun lam ↦ by
    have hBp : 0 < Real.sqrt (m ^ 2 + lam ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [integral_const_mul, integral_inv_sq_add_rpow_three_halves hBp,
      Real.sq_sqrt (by positivity)]; ring
  simp_rw [hkx]
  rw [integral_const_mul, integral_div_sq_add_sq_eq hm]
  refine ⟨by field_simp [Real.pi_ne_zero]; ring, ?_⟩
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · rw [realSign_of_neg hneg]; norm_num
  · rw [realSign_of_pos hpos]; norm_num

end Papers.arxiv_2202_08643
