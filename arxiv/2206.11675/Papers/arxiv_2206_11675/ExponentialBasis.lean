module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael V. Klibanov, Jingzhi Li, Loc H.
   Nguyen, Zhipeng Yang, "Convexification Numerical Method for a Coefficient Inverse Problem for
   the Radiative Transport Equation", arXiv:2206.11675v1, https://arxiv.org/abs/2206.11675.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.KlibanovBasis
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Matrix.Normed

/-!
# Exponential-Polynomial Orthonormal Basis and Derivative Matrix Invertibility

This module specializes the canonical `PaperLib` Klibanov basis
(`PaperLib.Analysis.OrthogonalPolynomials.KlibanovBasis`) to the symmetric source interval
$(-d, d)$ ($d > 0$), where the midpoint vanishes and
$\Psi_s(\alpha) = P_s(\alpha) e^\alpha$ ($s \ge 0$) forms a complete orthonormal basis of
$L^2(-d, d)$. It exposes the truncated $N \times N$ derivative inner-product matrix
$M_N = \bigl(\int_{-d}^d \Psi_s'(\alpha)\Psi_k(\alpha)\,d\alpha\bigr)_{0 \le s, k < N}$
as the transpose of `Polynomial.klibanovDerivMatrix (-d) d N`, verifies Remark 3.1 (singularity
when the zeroth basis function is constant), and proves Lemma 4.1 (Euclidean coercivity of
invertible real matrices) together with quantitative small-perturbation inverse bounds.

## Main declarations

* `klibanovWeight`, `klibanovPoly`, `natDegree_klibanovPoly`,
  `klibanovPoly_ne_zero`, `leadingCoeff_klibanovPoly_ne_zero`:
  specialization of `Polynomial.klibanovWeight` and `Polynomial.klibanovBasisPoly` to $(-d, d)$.
* `klibanovBasis`, `contDiff_klibanovBasis`, `hasDerivAt_klibanovBasis`,
  `deriv_klibanovBasis`, `setIntegral_Ioo_klibanovBasis_mul`,
  `intervalIntegral_klibanovBasis_mul`: specialization of `Polynomial.klibanovBasisFun` to
  $(-d, d)$.
* `klibanovHilbertBasis`, `klibanovBasisLp`, `orthonormal_klibanovBasisLp`,
  `klibanovBasisLp_complete`, `eq_zero_of_forall_inner_klibanovBasisLp_eq_zero`:
  specialization of `Polynomial.klibanovHilbertBasis ℝ` to $(-d, d)$.
* `klibanovDerivMatrix`, `klibanovDerivMatrix_apply_diag`,
  `klibanovDerivMatrix_apply_eq_zero_of_lt`, `det_klibanovDerivMatrix`,
  `det_transpose_klibanovDerivMatrix`, `isUnit_klibanovDerivMatrix`,
  `isUnit_transpose_klibanovDerivMatrix`: lower triangularity, unit diagonal, unit determinant,
  and invertibility of $M_N$ and $M_N^T$.
* `det_derivInnerMatrix_eq_zero_of_const_zero`,
  `not_isUnit_derivInnerMatrix_of_const_zero`: Remark 3.1.
* `exists_pos_forall_norm_mulVec_sq_ge`, `exists_perturbation_inv_bound`: Lemma 4.1 and
  perturbation stability for `(3.28)`--`(3.29)`.

## Source correspondence

`TRv4.tex` (`arXiv:2206.11675v1`):
* Section 3.2 (`\label{sec:3.2}`), equation `\label{3.100}`: `klibanovWeight`, `klibanovPoly`,
  `natDegree_klibanovPoly`, `klibanovBasis`, `intervalIntegral_klibanovBasis_mul`,
  `klibanovHilbertBasis`, `orthonormal_klibanovBasisLp`, `klibanovBasisLp_complete`,
  `eq_zero_of_forall_inner_klibanovBasisLp_eq_zero`.
* Section 3.2, equations `\label{3.11}`--`\label{3.13}`: `klibanovDerivMatrix`,
  `klibanovDerivMatrix_apply_diag`, `klibanovDerivMatrix_apply_eq_zero_of_lt`,
  `det_klibanovDerivMatrix`, `det_transpose_klibanovDerivMatrix`, `isUnit_klibanovDerivMatrix`,
  `isUnit_transpose_klibanovDerivMatrix`.
* Section 3.2, Remark 3.1: `det_derivInnerMatrix_eq_zero_of_const_zero`,
  `not_isUnit_derivInnerMatrix_of_const_zero`.
* Section 3.3, equations `\label{3.28}`--`\label{3.29}`: `exists_perturbation_inv_bound`.
* Section 4, Lemma 4.1: `exists_pos_forall_norm_mulVec_sq_ge`.
-/

public section

open Finset MeasureTheory
open scoped ENNReal Matrix NNReal Polynomial Topology

namespace Papers.arxiv_2206_11675

/-! ### Specialization of the canonical `PaperLib` Klibanov basis to `(-d, d)` -/

private lemma klibanovMidpoint_neg_self (d : ℝ) : Polynomial.klibanovMidpoint (-d) d = 0 := by
  rw [Polynomial.klibanovMidpoint_def]; ring

/-- The exponential weight function `w(α) = exp(2α)` on `ℝ`, realized as the symmetric
specialization of `Polynomial.klibanovWeight`. -/
noncomputable def klibanovWeight (α : ℝ) : ℝ := Polynomial.klibanovWeight 0 0 α

theorem klibanovWeight_def : klibanovWeight = fun α ↦ Polynomial.klibanovWeight 0 0 α := by rfl

@[simp, grind =] theorem klibanovWeight_apply (α : ℝ) : klibanovWeight α = Real.exp (2 * α) := by
  rw [klibanovWeight, Polynomial.klibanovWeight_def, Polynomial.klibanovMidpoint_def]
  simp

theorem klibanovWeight_eq_horizon (d α : ℝ) :
    klibanovWeight α = Polynomial.klibanovWeight (-d) d α := by
  rw [klibanovWeight_apply, Polynomial.klibanovWeight_def, klibanovMidpoint_neg_self, sub_zero]

/-- `klibanovWeight` is strictly positive everywhere on `ℝ`. -/
theorem klibanovWeight_pos (α : ℝ) : 0 < klibanovWeight α :=
  Polynomial.klibanovWeight_pos 0 0 α

/-- Factorization `klibanovWeight α = exp(α) * exp(α)`. -/
theorem klibanovWeight_eq_exp_mul_exp (α : ℝ) : klibanovWeight α = Real.exp α * Real.exp α := by
  rw [klibanovWeight_apply, two_mul, Real.exp_add]

/-- `klibanovWeight` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_klibanovWeight : Continuous klibanovWeight := by
  rw [show klibanovWeight = fun α ↦ Real.exp (2 * α) from _root_.funext klibanovWeight_apply]
  fun_prop

/-- The `s`-th normalized Klibanov orthogonal polynomial `P_s` on `(-d, d)` with respect to
`exp(2α)`, specializing `Polynomial.klibanovBasisPoly (-d) d s`. -/
noncomputable def klibanovPoly (d : ℝ) (s : ℕ) : Polynomial ℝ :=
  Polynomial.klibanovBasisPoly (-d) d s

theorem klibanovPoly_def (d : ℝ) (s : ℕ) :
    klibanovPoly d s = Polynomial.klibanovBasisPoly (-d) d s := by rfl

/-- For `0 < d`, `klibanovPoly d s` has exact polynomial degree `s`. -/
@[simp, grind =] theorem natDegree_klibanovPoly {d : ℝ} (hd : 0 < d) (s : ℕ) :
    (klibanovPoly d s).natDegree = s :=
  Polynomial.natDegree_klibanovBasisPoly (by linarith : -d < d) s

/-- For `0 < d`, every `klibanovPoly d s` is nonzero. -/
theorem klibanovPoly_ne_zero {d : ℝ} (hd : 0 < d) (s : ℕ) : klibanovPoly d s ≠ 0 := by
  intro h
  have hdeg := Polynomial.degree_klibanovBasisPoly (by linarith : -d < d) s
  rw [← klibanovPoly_def, h, Polynomial.degree_zero] at hdeg
  exact absurd hdeg (by simp)

/-- For `0 < d`, the leading coefficient of `klibanovPoly d s` is nonzero. -/
theorem leadingCoeff_klibanovPoly_ne_zero {d : ℝ} (hd : 0 < d) (s : ℕ) :
    (klibanovPoly d s).leadingCoeff ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.mpr (klibanovPoly_ne_zero hd s)

/-- The `s`-th exponential-polynomial basis function `Ψ_s(α) = P_s(α) exp(α)` on `(-d, d)`,
specializing `Polynomial.klibanovBasisFun (-d) d s`. -/
noncomputable def klibanovBasis (d : ℝ) (s : ℕ) (α : ℝ) : ℝ :=
  Polynomial.klibanovBasisFun (-d) d s α

theorem klibanovBasis_def (d : ℝ) (s : ℕ) :
    klibanovBasis d s = Polynomial.klibanovBasisFun (-d) d s := by rfl

@[grind =] theorem klibanovBasis_apply (d : ℝ) (s : ℕ) (α : ℝ) :
    klibanovBasis d s α = (klibanovPoly d s).eval α * Real.exp α := by
  rw [klibanovBasis, Polynomial.klibanovBasisFun_def, klibanovMidpoint_neg_self, sub_zero,
    klibanovPoly_def]

/-- Every basis function `klibanovBasis d s` is smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_klibanovBasis (d : ℝ) (s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (klibanovBasis d s) :=
  Polynomial.contDiff_klibanovBasisFun (-d) d s

/-- Every basis function `klibanovBasis d s` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_klibanovBasis (d : ℝ) (s : ℕ) : Continuous (klibanovBasis d s) :=
  (contDiff_klibanovBasis d s).continuous

/-- Every basis function `klibanovBasis d s` is differentiable on `ℝ`. -/
@[fun_prop] theorem differentiable_klibanovBasis (d : ℝ) (s : ℕ) :
    Differentiable ℝ (klibanovBasis d s) :=
  (contDiff_klibanovBasis d s).differentiable (by simp)

/-- Pointwise `HasDerivAt` formula for `klibanovBasis d s`:
`Ψ_s'(α) = Ψ_s(α) + P_s'(α) exp(α)`. -/
theorem hasDerivAt_klibanovBasis (d : ℝ) (s : ℕ) (α : ℝ) :
    HasDerivAt (klibanovBasis d s)
      (klibanovBasis d s α + (Polynomial.derivative (klibanovPoly d s)).eval α * Real.exp α)
      α := by
  have h := Polynomial.hasDerivAt_klibanovBasisFun (-d) d s α
  rw [klibanovMidpoint_neg_self, sub_zero] at h
  exact h.congr_deriv (by rw [klibanovBasis_apply, klibanovPoly_def]; ring)

/-- Pointwise derivative identity for `klibanovBasis d s`:
`deriv (klibanovBasis d s) α = klibanovBasis d s α + P_s'(α) exp(α)`. -/
theorem deriv_klibanovBasis (d : ℝ) (s : ℕ) (α : ℝ) :
    deriv (klibanovBasis d s) α =
      klibanovBasis d s α + (Polynomial.derivative (klibanovPoly d s)).eval α * Real.exp α :=
  (hasDerivAt_klibanovBasis d s α).deriv

private lemma contDiff_eval_poly (P : Polynomial ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun α ↦ P.eval α) := by
  rw [show (fun α ↦ P.eval α) =
      fun α ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * α ^ k from
    _root_.funext P.eval_eq_sum_range]
  induction Finset.range (P.natDegree + 1) using Finset.cons_induction with
  | empty => simpa using contDiff_const
  | cons k S _ ih =>
    simp only [Finset.sum_cons]; exact (contDiff_const.mul (contDiff_id.pow k)).add ih

/-- The derivative `deriv (klibanovBasis d s)` is smooth (`C^∞`) on `ℝ`. -/
@[fun_prop] theorem contDiff_deriv_klibanovBasis (d : ℝ) (s : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (klibanovBasis d s)) := by
  rw [_root_.funext (deriv_klibanovBasis d s)]
  exact (contDiff_klibanovBasis d s).add
    ((contDiff_eval_poly (Polynomial.derivative (klibanovPoly d s))).mul Real.contDiff_exp)

/-- The derivative `deriv (klibanovBasis d s)` is continuous on `ℝ`. -/
@[fun_prop] theorem continuous_deriv_klibanovBasis (d : ℝ) (s : ℕ) :
    Continuous (deriv (klibanovBasis d s)) :=
  (contDiff_deriv_klibanovBasis d s).continuous

/-- Orthonormality of `klibanovBasis d` as an interval integral on `(-d)..d` for `0 < d`. -/
theorem intervalIntegral_klibanovBasis_mul {d : ℝ} (hd : 0 < d) (s k : ℕ) :
    ∫ α in (-d)..d, klibanovBasis d s α * klibanovBasis d k α = if s = k then 1 else 0 :=
  Polynomial.intervalIntegral_klibanovBasisFun_mul (by linarith : -d < d) s k

/-- Orthonormality of `klibanovBasis d` on `Set.Ioo (-d) d` for `0 < d`. -/
theorem setIntegral_Ioo_klibanovBasis_mul {d : ℝ} (hd : 0 < d) (s k : ℕ) :
    ∫ α in Set.Ioo (-d) d, klibanovBasis d s α * klibanovBasis d k α =
      if s = k then 1 else 0 := by
  have h := intervalIntegral_klibanovBasis_mul hd s k
  rwa [intervalIntegral.integral_of_le (by linarith : -d ≤ d),
    MeasureTheory.integral_Ioc_eq_integral_Ioo] at h

/-- Complete orthonormal `HilbertBasis` of `L²(-d, d)` specializing
`Polynomial.klibanovHilbertBasis ℝ`. -/
noncomputable def klibanovHilbertBasis {d : ℝ} (hd : 0 < d) :
    HilbertBasis ℕ ℝ (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-d) d))) :=
  Polynomial.klibanovHilbertBasis ℝ (by linarith : -d < d)

theorem klibanovHilbertBasis_def {d : ℝ} (hd : 0 < d) :
    klibanovHilbertBasis hd = Polynomial.klibanovHilbertBasis ℝ (by linarith : -d < d) := by rfl

/-- The `s`-th exponential-polynomial basis element in `L²(-d, d)`. -/
noncomputable def klibanovBasisLp {d : ℝ} (hd : 0 < d) (s : ℕ) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-d) d)) :=
  klibanovHilbertBasis hd s

theorem klibanovBasisLp_def {d : ℝ} (hd : 0 < d) (s : ℕ) :
    klibanovBasisLp hd s = klibanovHilbertBasis hd s := by rfl

@[simp, grind =] theorem coe_klibanovHilbertBasis {d : ℝ} (hd : 0 < d) :
    ⇑(klibanovHilbertBasis hd) = klibanovBasisLp hd := by
  ext s; rw [klibanovBasisLp_def]

/-- `klibanovBasisLp hd s` agrees almost everywhere on `(-d, d)` with `klibanovBasis d s`. -/
theorem coeFn_klibanovBasisLp {d : ℝ} (hd : 0 < d) (s : ℕ) :
    (klibanovBasisLp hd s : ℝ → ℝ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (-d) d)]
      klibanovBasis d s := by
  simpa [klibanovBasisLp_def, klibanovHilbertBasis_def, klibanovBasis_def] using
    Polynomial.coeFn_klibanovHilbertBasis ℝ (by linarith : -d < d) s

/-- For `0 < d`, the sequence `klibanovBasisLp hd` is orthonormal in `L²(-d, d)`. -/
theorem orthonormal_klibanovBasisLp {d : ℝ} (hd : 0 < d) : Orthonormal ℝ (klibanovBasisLp hd) :=
  (klibanovHilbertBasis hd).orthonormal

/-- `L²(-d, d)` inner product of `klibanovBasisLp hd s` and `klibanovBasisLp hd k`. -/
@[simp, grind =] theorem inner_klibanovBasisLp {d : ℝ} (hd : 0 < d) (s k : ℕ) :
    inner ℝ (klibanovBasisLp hd s) (klibanovBasisLp hd k) = if s = k then 1 else 0 :=
  (orthonormal_iff_ite.mp (orthonormal_klibanovBasisLp hd)) s k

/-- Completeness of `klibanovBasisLp hd` in `L²(-d, d)` for `0 < d`: the `ℝ`-linear span of
`{klibanovBasisLp hd s : s ∈ ℕ}` is dense in `Lp ℝ 2 (volume.restrict (Set.Ioo (-d) d))`. -/
theorem klibanovBasisLp_complete {d : ℝ} (hd : 0 < d) :
    (Submodule.span ℝ (Set.range (klibanovBasisLp hd))).topologicalClosure = ⊤ :=
  (klibanovHilbertBasis hd).dense_span

/-- Orthogonal-complement completeness of `klibanovBasisLp hd` in `L²(-d, d)`: any `f` in
`L²(-d, d)` orthogonal to every `klibanovBasisLp hd s` (`s : ℕ`) is zero. -/
theorem eq_zero_of_forall_inner_klibanovBasisLp_eq_zero {d : ℝ} (hd : 0 < d)
    {f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioo (-d) d))}
    (hf : ∀ s : ℕ, inner ℝ f (klibanovBasisLp hd s) = 0) : f = 0 := by
  apply (klibanovHilbertBasis hd).repr.injective
  rw [map_zero]
  ext s
  rw [HilbertBasis.repr_apply_apply, lp.coeFn_zero, Pi.zero_apply, real_inner_comm]
  exact hf s

/-! ### Derivative inner-product matrix `M_N` and constant-zeroth-mode singularity -/

/-- The `N × N` derivative inner-product matrix `M_N` of `(3.11)` with entries
`a_{s, k} = ∫ α in (-d)..d, deriv (klibanovBasis d s) α * klibanovBasis d k α`, realized as the
transpose of `Polynomial.klibanovDerivMatrix (-d) d N`. -/
noncomputable def klibanovDerivMatrix (d : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  (Polynomial.klibanovDerivMatrix (-d) d N)ᵀ

theorem klibanovDerivMatrix_def (d : ℝ) (N : ℕ) :
    klibanovDerivMatrix d N = (Polynomial.klibanovDerivMatrix (-d) d N)ᵀ := by rfl

@[grind =] theorem klibanovDerivMatrix_apply (d : ℝ) (N : ℕ) (s k : Fin N) :
    klibanovDerivMatrix d N s k =
      ∫ α in (-d)..d, deriv (klibanovBasis d s) α * klibanovBasis d k α := by
  rw [klibanovDerivMatrix_def, Matrix.transpose_apply, Polynomial.klibanovDerivMatrix_apply,
    Polynomial.klibanovDerivEntry_def]
  congr 1; ext α; rw [mul_comm]; rfl

/-- For `0 < d` and natural indices `s ≤ k`, the derivative inner product
`∫ α in (-d)..d, deriv (klibanovBasis d s) α * klibanovBasis d k α` equals `1` if `s = k` and `0`
if `s < k`. -/
theorem intervalIntegral_deriv_klibanovBasis_mul_of_le {d : ℝ} (hd : 0 < d) {s k : ℕ}
    (hsk : s ≤ k) :
    ∫ α in (-d)..d, deriv (klibanovBasis d s) α * klibanovBasis d k α =
      if s = k then 1 else 0 := by
  have heq : ∫ α in (-d)..d, deriv (klibanovBasis d s) α * klibanovBasis d k α =
      Polynomial.klibanovDerivEntry (-d) d k s := by
    rw [Polynomial.klibanovDerivEntry_def]
    congr 1; ext α; rw [mul_comm]; rfl
  rw [heq]
  rcases hsk.eq_or_lt with rfl | hlt
  · simp [Polynomial.klibanovDerivEntry_self (by linarith : -d < d) s]
  · simp [hlt.ne, Polynomial.klibanovDerivEntry_of_lt (by linarith : -d < d) hlt]

/-- For `0 < d`, every diagonal entry of `klibanovDerivMatrix d N` equals `1`. -/
@[simp, grind =] theorem klibanovDerivMatrix_apply_diag {d : ℝ} {N : ℕ} (hd : 0 < d) (s : Fin N) :
    klibanovDerivMatrix d N s s = 1 :=
  Polynomial.klibanovDerivMatrix_diag (by linarith : -d < d) N s

/-- For `0 < d`, every strictly superdiagonal entry (`s < k`) of `klibanovDerivMatrix d N`
vanishes. -/
theorem klibanovDerivMatrix_apply_eq_zero_of_lt {d : ℝ} {N : ℕ} (hd : 0 < d) {s k : Fin N}
    (hsk : s < k) : klibanovDerivMatrix d N s k = 0 :=
  Polynomial.klibanovDerivMatrix_eq_zero_of_lt (by linarith : -d < d) N hsk

/-- For `0 < d`, `klibanovDerivMatrix d N` is lower triangular. -/
theorem isLowerTriangular_klibanovDerivMatrix {d : ℝ} (hd : 0 < d) (N : ℕ) :
    (klibanovDerivMatrix d N).IsLowerTriangular :=
  fun _ _ hsk ↦ klibanovDerivMatrix_apply_eq_zero_of_lt hd hsk

/-- For `0 < d`, `klibanovDerivMatrix d N` has determinant `1`. -/
@[simp, grind =] theorem det_klibanovDerivMatrix {d : ℝ} (hd : 0 < d) (N : ℕ) :
    (klibanovDerivMatrix d N).det = 1 := by
  rw [klibanovDerivMatrix_def, Matrix.det_transpose]
  exact Polynomial.det_klibanovDerivMatrix_eq_one (by linarith : -d < d) N

/-- For `0 < d`, the transpose `(klibanovDerivMatrix d N)ᵀ` has determinant `1`. -/
theorem det_transpose_klibanovDerivMatrix {d : ℝ} (hd : 0 < d) (N : ℕ) :
    (klibanovDerivMatrix d N)ᵀ.det = 1 := by
  rw [Matrix.det_transpose, det_klibanovDerivMatrix hd N]

/-- For `0 < d`, `klibanovDerivMatrix d N` is invertible (`IsUnit`). -/
theorem isUnit_klibanovDerivMatrix {d : ℝ} (hd : 0 < d) (N : ℕ) :
    IsUnit (klibanovDerivMatrix d N) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_klibanovDerivMatrix hd N]; exact isUnit_one

/-- For `0 < d`, `(klibanovDerivMatrix d N)ᵀ` is invertible (`IsUnit`). -/
theorem isUnit_transpose_klibanovDerivMatrix {d : ℝ} (hd : 0 < d) (N : ℕ) :
    IsUnit (klibanovDerivMatrix d N)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, det_transpose_klibanovDerivMatrix hd N]; exact isUnit_one

/-- Whenever a family `Φ : Fin N → ℝ → ℝ` (`1 ≤ N`) has a constant initial function `Φ ⟨0, hN⟩`,
the first row of the derivative inner-product matrix
`(∫ α in a..b, deriv (Φ s) α * Φ k α)_{s, k}` vanishes identically and its determinant is zero. -/
theorem det_derivInnerMatrix_eq_zero_of_const_zero {N : ℕ} (hN : 1 ≤ N) (a b : ℝ)
    (Φ : Fin N → ℝ → ℝ) (hc : ∃ c : ℝ, ∀ α, Φ ⟨0, hN⟩ α = c) :
    (Matrix.of fun s k : Fin N ↦ ∫ α in a..b, deriv (Φ s) α * Φ k α).det = 0 := by
  obtain ⟨c, hc⟩ := hc; have hfun : Φ ⟨0, hN⟩ = fun _ ↦ c := _root_.funext hc
  exact Matrix.det_eq_zero_of_row_eq_zero ⟨0, hN⟩ fun k ↦ by simp [hfun, deriv_const]

/-- Whenever `Φ : Fin N → ℝ → ℝ` (`1 ≤ N`) has a constant initial function `Φ ⟨0, hN⟩`, the
derivative inner-product matrix `(∫ α in a..b, deriv (Φ s) α * Φ k α)_{s, k}` is not invertible. -/
theorem not_isUnit_derivInnerMatrix_of_const_zero {N : ℕ} (hN : 1 ≤ N) (a b : ℝ)
    (Φ : Fin N → ℝ → ℝ) (hc : ∃ c : ℝ, ∀ α, Φ ⟨0, hN⟩ α = c) :
    ¬ IsUnit (Matrix.of fun s k : Fin N ↦ ∫ α in a..b, deriv (Φ s) α * Φ k α) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_derivInnerMatrix_eq_zero_of_const_zero hN a b Φ hc]
  exact not_isUnit_zero

/-! ### Euclidean coercivity and small-perturbation invertibility for square real matrices -/

private lemma toEuclideanLin_inv_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : IsUnit A)
    (x : EuclideanSpace ℝ (Fin N)) : Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A x) = x := by
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
    Matrix.toLpLin_one, LinearMap.id_apply]

private lemma norm_toEuclideanLin_sq_le_of_entry_bound {N : ℕ} (B : Matrix (Fin N) (Fin N) ℝ)
    {B₀ : ℝ} (hB : ∀ i j, |B i j| ≤ B₀) (y : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanLin B y‖ ^ 2 ≤ ((N : ℝ) * B₀) ^ 2 * ‖y‖ ^ 2 := by
  have hy_sq : ∑ j : Fin N, (y.ofLp j) ^ 2 = ‖y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i : Fin N,
      ((Matrix.toEuclideanLin B y).ofLp i) ^ 2 ≤ ((N : ℝ) * B₀ ^ 2) * ‖y‖ ^ 2 := fun i ↦ by
    have hval : (Matrix.toEuclideanLin B y).ofLp i = ∑ j : Fin N, B i j * y.ofLp j := by
      simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hval, ← hy_sq]
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ B i j) (fun j ↦ y.ofLp j)).trans ?_
    gcongr
    calc ∑ j : Fin N, (B i j) ^ 2 ≤ ∑ _ : Fin N, B₀ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB i j) 2
      _ = (N : ℝ) * B₀ ^ 2 := by simp
  rw [PiLp.norm_sq_eq_of_L2]
  calc ∑ i : Fin N, ‖(Matrix.toEuclideanLin B y).ofLp i‖ ^ 2
        = ∑ i : Fin N, ((Matrix.toEuclideanLin B y).ofLp i) ^ 2 := by
          simp [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ _ : Fin N, ((N : ℝ) * B₀ ^ 2) * ‖y‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = ((N : ℝ) * B₀) ^ 2 * ‖y‖ ^ 2 := by simp [mul_pow]; ring

/-- Every invertible `k × k` real matrix `A` admits a constant `μ > 0` such that
`μ * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2` for all `x ∈ ℝ^k` equipped with the Euclidean
norm. -/
theorem exists_pos_forall_norm_mulVec_sq_ge {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ)
    (hA : IsUnit A) :
    ∃ μ > 0, ∀ x : EuclideanSpace ℝ (Fin k), μ * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
  have hB₀_ex : ∃ B₀ ≥ 0, ∀ i j : Fin k, |A⁻¹ i j| ≤ B₀ :=
    ⟨∑ i : Fin k, ∑ j : Fin k, |A⁻¹ i j|,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun i j ↦
      (Finset.single_le_sum (fun b _ ↦ abs_nonneg (A⁻¹ i b)) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun b _ ↦ abs_nonneg (A⁻¹ a b))
          (Finset.mem_univ i))⟩
  obtain ⟨B₀, hB₀_nonneg, hentry⟩ := hB₀_ex
  let C : ℝ := (k : ℝ) * B₀ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨(C ^ 2)⁻¹, by positivity, fun x ↦ ?_⟩
  have hC_sq : ((k : ℝ) * B₀) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by dsimp [C]; linarith) 2
  have hsq : ‖x‖ ^ 2 ≤ C ^ 2 * ‖Matrix.toEuclideanLin A x‖ ^ 2 :=
    calc ‖x‖ ^ 2 = ‖Matrix.toEuclideanLin A⁻¹ (Matrix.toEuclideanLin A x)‖ ^ 2 := by
          rw [toEuclideanLin_inv_apply A hA x]
      _ ≤ ((k : ℝ) * B₀) ^ 2 * ‖Matrix.toEuclideanLin A x‖ ^ 2 :=
          norm_toEuclideanLin_sq_le_of_entry_bound A⁻¹ hentry _
      _ ≤ C ^ 2 * ‖Matrix.toEuclideanLin A x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hC_sq (sq_nonneg _)
  calc (C ^ 2)⁻¹ * ‖x‖ ^ 2 ≤ (C ^ 2)⁻¹ * (C ^ 2 * ‖Matrix.toEuclideanLin A x‖ ^ 2) := by gcongr
    _ = ‖Matrix.toEuclideanLin A x‖ ^ 2 := inv_mul_cancel_left₀ (pow_ne_zero 2 hC_pos.ne') _

section MatrixPerturbation
open scoped Matrix.Norms.Operator

private lemma norm_inv_le_two_of_val_eq_one_sub {R : Type*} [NormedRing R] [NormOneClass R]
    (v : Rˣ) (t : R) (hv : (v : R) = 1 - t) (ht : ‖t‖ ≤ 1 / 2) : ‖(↑v⁻¹ : R)‖ ≤ 2 := by
  have hv_id : (↑v⁻¹ : R) = 1 + t * (↑v⁻¹ : R) := by
    have h1 : (1 - t) * (↑v⁻¹ : R) = 1 := hv ▸ v.mul_inv
    calc (↑v⁻¹ : R) = (1 - t) * (↑v⁻¹ : R) + t * (↑v⁻¹ : R) := by noncomm_ring
      _ = 1 + t * (↑v⁻¹ : R) := by rw [h1]
  have h1 := norm_add_le (1 : R) (t * (↑v⁻¹ : R)); rw [← hv_id, norm_one] at h1
  linarith [norm_mul_le t (↑v⁻¹ : R), mul_le_mul_of_nonneg_right ht (norm_nonneg (↑v⁻¹ : R))]

private lemma exists_unit_add_of_norm_mul_le_half {R : Type*} [NormedRing R] [NormOneClass R]
    [HasSummableGeomSeries R] (u : Rˣ) (e : R) (he : ‖(↑u⁻¹ : R) * e‖ ≤ 1 / 2) :
    ∃ w : Rˣ, (w : R) = (u : R) + e ∧ ‖(↑w⁻¹ : R)‖ ≤ 2 * ‖(↑u⁻¹ : R)‖ := by
  let t : R := -((↑u⁻¹ : R) * e)
  have ht_half : ‖t‖ ≤ 1 / 2 := by simpa [t, norm_neg] using he
  have ht_lt_one : ‖t‖ < 1 := ht_half.trans_lt (by norm_num)
  let v : Rˣ := Units.oneSub t ht_lt_one
  refine ⟨u * v, ?_, ?_⟩
  · calc ((u * v : Rˣ) : R) = (u : R) * (1 - t) := by simp [v]
      _ = (u : R) + ((u : R) * (↑u⁻¹ : R)) * e := by dsimp [t]; noncomm_ring
      _ = (u : R) + e := by rw [u.mul_inv, one_mul]
  · have hvinv := norm_inv_le_two_of_val_eq_one_sub v t (Units.val_oneSub t ht_lt_one) ht_half
    calc ‖(↑(u * v)⁻¹ : R)‖ = ‖(↑v⁻¹ : R) * (↑u⁻¹ : R)‖ := by rw [mul_inv_rev, Units.val_mul]
      _ ≤ ‖(↑v⁻¹ : R)‖ * ‖(↑u⁻¹ : R)‖ := norm_mul_le _ _
      _ ≤ 2 * ‖(↑u⁻¹ : R)‖ := mul_le_mul_of_nonneg_right hvinv (norm_nonneg _)

private lemma linfty_opNorm_le_of_entry_bound {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hE : ∀ i j, |E i j| ≤ η) : ‖E‖ ≤ (N : ℝ) * η := by
  let η_nn : ℝ≥0 := ⟨η, hη⟩
  have hnn : ‖E‖₊ ≤ N • η_nn := by
    rw [Matrix.linfty_opNNNorm_def]; refine Finset.sup_le fun i _ ↦ ?_
    calc ∑ j : Fin N, ‖E i j‖₊ ≤ ∑ _ : Fin N, η_nn := Finset.sum_le_sum fun j _ ↦ by
            rw [← NNReal.coe_le_coe]; change ‖E i j‖ ≤ η; rw [Real.norm_eq_abs]; exact hE i j
      _ = N • η_nn := by simp
  have hcoe : (‖E‖₊ : ℝ) ≤ (N • η_nn : ℝ≥0) := NNReal.coe_le_coe.mpr hnn
  rwa [coe_nnNorm, NNReal.coe_nsmul, nsmul_eq_mul] at hcoe

private lemma exists_perturbation_entry_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hM : IsUnit M) :
    ∃ η > 0, ∃ B₀ ≥ 0, ∀ E : Matrix (Fin N) (Fin N) ℝ, (∀ i j, |E i j| ≤ η) →
      IsUnit (M + E) ∧ ∀ i j, |(M + E)⁻¹ i j| ≤ B₀ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨1, zero_lt_one, 0, le_rfl, fun E _ ↦ ⟨?_, fun i ↦ i.elim0⟩⟩
    rwa [Subsingleton.elim (M + E) M]
  · have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
    obtain ⟨u, rfl⟩ := hM
    obtain ⟨a, ha_eq⟩ : ∃ a : ℝ, ‖(↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ)‖ = a := ⟨_, rfl⟩
    have ha_nonneg : 0 ≤ a := ha_eq ▸ norm_nonneg _
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let η : ℝ := (2 * (N : ℝ) * (a + 1))⁻¹
    have hη_pos : 0 < η := by positivity
    refine ⟨η, hη_pos, 2 * a, by positivity, fun E hE ↦ ?_⟩
    have hE_norm : ‖E‖ ≤ (N : ℝ) * η := linfty_opNorm_le_of_entry_bound E hη_pos.le hE
    have hmul_half : ‖(↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ) * E‖ ≤ 1 / 2 := by
      have hden_pos : 0 < 2 * (N : ℝ) * (a + 1) := by positivity
      calc ‖(↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ) * E‖
            ≤ ‖(↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ)‖ * ‖E‖ := norm_mul_le _ _
        _ = a * ‖E‖ := by rw [ha_eq]
        _ ≤ a * ((N : ℝ) * η) := by gcongr
        _ = (a * (N : ℝ)) / (2 * (N : ℝ) * (a + 1)) := by dsimp [η]; ring
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ hden_pos two_pos]; nlinarith
    obtain ⟨w, hw_val, hwinv_norm⟩ := exists_unit_add_of_norm_mul_le_half u E hmul_half
    have hisUnit : IsUnit ((u : Matrix (Fin N) (Fin N) ℝ) + E) := hw_val ▸ w.isUnit
    have hinv_eq : ((u : Matrix (Fin N) (Fin N) ℝ) + E)⁻¹ = (↑w⁻¹ : Matrix (Fin N) (Fin N) ℝ) := by
      have hmul_one : ((u : Matrix (Fin N) (Fin N) ℝ) + E) *
          (↑w⁻¹ : Matrix (Fin N) (Fin N) ℝ) = 1 := hw_val ▸ w.mul_inv
      calc ((u : Matrix (Fin N) (Fin N) ℝ) + E)⁻¹
            = ((u : Matrix (Fin N) (Fin N) ℝ) + E)⁻¹ *
                (((u : Matrix (Fin N) (Fin N) ℝ) + E) * (↑w⁻¹ : Matrix (Fin N) (Fin N) ℝ)) := by
              rw [hmul_one, mul_one]
        _ = (((u : Matrix (Fin N) (Fin N) ℝ) + E)⁻¹ *
              ((u : Matrix (Fin N) (Fin N) ℝ) + E)) * (↑w⁻¹ : Matrix (Fin N) (Fin N) ℝ) := by
              rw [mul_assoc]
        _ = (↑w⁻¹ : Matrix (Fin N) (Fin N) ℝ) := by
              rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hisUnit), one_mul]
    refine ⟨hisUnit, fun i j ↦ ?_⟩
    calc |((u : Matrix (Fin N) (Fin N) ℝ) + E)⁻¹ i j|
          = ‖((u : Matrix (Fin N) (Fin N) ℝ) + E)⁻¹ i j‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖((u : Matrix (Fin N) (Fin N) ℝ) + E)⁻¹‖ := Matrix.norm_apply_le_linfty_opNorm _ i j
      _ = ‖(↑w⁻¹ : Matrix (Fin N) (Fin N) ℝ)‖ := by rw [hinv_eq]
      _ ≤ 2 * ‖(↑u⁻¹ : Matrix (Fin N) (Fin N) ℝ)‖ := hwinv_norm
      _ = 2 * a := by rw [ha_eq]

end MatrixPerturbation

/-- Quantitative perturbation stability of an invertible `N × N` real matrix `M`: there exist
`η > 0` and `C > 0` such that every matrix perturbation `E` with `|E i j| ≤ η` for all `i, j`
preserves invertibility (`IsUnit (M + E)`), satisfies the uniform entrywise inverse bound
`|(M + E)⁻¹ i j| ≤ C`, and satisfies the uniform Euclidean lower bound
`C⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2`. -/
theorem exists_perturbation_inv_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) (hM : IsUnit M) :
    ∃ η > 0, ∃ C > 0, ∀ E : Matrix (Fin N) (Fin N) ℝ, (∀ i j, |E i j| ≤ η) →
      IsUnit (M + E) ∧ (∀ i j, |(M + E)⁻¹ i j| ≤ C) ∧
      (∀ x : EuclideanSpace ℝ (Fin N),
        C⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2) := by
  obtain ⟨η, hη_pos, B₀, hB₀_nonneg, hpert⟩ := exists_perturbation_entry_bound M hM
  let C : ℝ := ((N : ℝ) + 1) * B₀ + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨η, hη_pos, C, hC_pos, fun E hE ↦ ?_⟩
  obtain ⟨hisUnit, hentry_B₀⟩ := hpert E hE
  have hB₀_le_C : B₀ ≤ C := by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hNB₀_sq : ((N : ℝ) * B₀) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) N]) 2
  refine ⟨hisUnit, fun i j ↦ (hentry_B₀ i j).trans hB₀_le_C, fun x ↦ ?_⟩
  have hsq_x : ‖x‖ ^ 2 ≤ C ^ 2 * ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2 :=
    calc ‖x‖ ^ 2 = ‖Matrix.toEuclideanLin (M + E)⁻¹ (Matrix.toEuclideanLin (M + E) x)‖ ^ 2 := by
          rw [toEuclideanLin_inv_apply (M + E) hisUnit x]
      _ ≤ ((N : ℝ) * B₀) ^ 2 * ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2 :=
          norm_toEuclideanLin_sq_le_of_entry_bound (M + E)⁻¹ hentry_B₀ _
      _ ≤ C ^ 2 * ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hNB₀_sq (sq_nonneg _)
  calc C⁻¹ ^ 2 * ‖x‖ ^ 2 ≤ C⁻¹ ^ 2 * (C ^ 2 * ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2) := by gcongr
    _ = (C⁻¹ * C) ^ 2 * ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2 := by ring
    _ = ‖Matrix.toEuclideanLin (M + E) x‖ ^ 2 := by
      rw [inv_mul_cancel₀ hC_pos.ne', one_pow, one_mul]

end Papers.arxiv_2206_11675
end
