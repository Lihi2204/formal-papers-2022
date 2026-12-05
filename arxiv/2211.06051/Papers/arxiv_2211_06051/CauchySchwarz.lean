module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Huhtanen, Olavi Nevanlinna,
   "Gradients of Quotients and Eigenvalue Problems", arXiv:2211.06051,
   https://arxiv.org/abs/2211.06051, DOI: https://doi.org/10.1007/s10543-025-01064-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Papers.arxiv_2211_06051.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Cauchy–Schwarz Quotients and Nonlinear Optimal Quotient Estimates

Formalization of Section 4 of Marko Huhtanen and Olavi Nevanlinna,
*"Gradients of Quotients and Eigenvalue Problems"* (`arXiv:2211.06051`,
BIT Numerical Mathematics, 2025), proved entirely under standard Lean axioms:

* Bounds and attainment characterization of the Cauchy–Schwarz quotient `cauchySchwarzQuotient`.
* Linear-system characterization of attaining one, a singular counterexample showing that
  attaining one for a single fixed right-hand side does not imply invertibility, and the
  universal characterization of matrix invertibility.
* Vanishing of the Cauchy–Schwarz quotient for the skew-symmetric antilinear operator
  `z ↦ T z̄`.
* Conjugate co-gradients for the linear Cauchy–Schwarz quotient, eigenvector preservation,
  and equivalence of the standard `N = 1` equation at `λ = 1` with the Rayleigh-quotient
  Hermitian reformulation.
* Optimal unit-direction maximization yielding the nonlinear optimal quotient
  `nonlinearOptimalQuotient`.
* Exactness of `nonlinearOptimalQuotient` at eigenvectors and first-order `O(ε)` perturbation
  estimates.
-/

namespace Papers.arxiv_2211_06051

open Complex Matrix Filter
open scoped ComplexConjugate Topology

public section

variable {n : ℕ}

/-! ### Cauchy–Schwarz quotient properties -/

/-- The Cauchy–Schwarz quotient is everywhere nonnegative. -/
theorem cauchySchwarzQuotient_nonneg
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    0 ≤ cauchySchwarzQuotient A B z := by
  rw [cauchySchwarzQuotient_def]
  positivity

/-- The Cauchy–Schwarz quotient is bounded above by one. -/
theorem cauchySchwarzQuotient_le_one
    (A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n))
    (z : EuclideanSpace ℂ (Fin n)) :
    cauchySchwarzQuotient A B z ≤ 1 := by
  rw [cauchySchwarzQuotient_def]
  by_cases hden : ‖A z‖ ^ 2 * ‖B z‖ ^ 2 = 0
  · rw [hden, div_zero]
    norm_num
  · have hpos : 0 < ‖A z‖ ^ 2 * ‖B z‖ ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [div_le_one hpos]
    have hcs : ‖cInner (A z) (B z)‖ ≤ ‖A z‖ * ‖B z‖ := norm_cInner_le (A z) (B z)
    have hsq : ‖cInner (A z) (B z)‖ ^ 2 ≤ (‖A z‖ * ‖B z‖) ^ 2 := by
      gcongr
    simpa [mul_pow] using hsq

/-- For nonzero `A z` and `B z`, the Cauchy–Schwarz quotient attains one if and only if
`A z = λ B z` for some nonzero complex scalar `λ`. -/
theorem cauchySchwarzQuotient_eq_one_iff
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {z : EuclideanSpace ℂ (Fin n)} (hA : A z ≠ 0) (hB : B z ≠ 0) :
    cauchySchwarzQuotient A B z = 1 ↔ ∃ lam : ℂ, lam ≠ 0 ∧ A z = lam • B z := by
  have hAn : ‖A z‖ ≠ 0 := norm_ne_zero_iff.mpr hA
  have hBn : ‖B z‖ ≠ 0 := norm_ne_zero_iff.mpr hB
  have hden : ‖A z‖ ^ 2 * ‖B z‖ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hAn) (pow_ne_zero 2 hBn)
  rw [cauchySchwarzQuotient_def, div_eq_one_iff_eq hden, ← mul_pow]
  have hsq_iff :
      ‖cInner (A z) (B z)‖ ^ 2 = (‖A z‖ * ‖B z‖) ^ 2 ↔
        ‖cInner (A z) (B z)‖ = ‖A z‖ * ‖B z‖ :=
    sq_eq_sq₀ (norm_nonneg _) (by positivity)
  rw [hsq_iff, norm_cInner_eq_iff (A z) (B z) hB]
  constructor
  · rintro ⟨lam, hlam⟩
    refine ⟨lam, ?_, hlam⟩
    intro h0
    rw [h0, zero_smul] at hlam
    exact hA hlam
  · rintro ⟨lam, _, hlam⟩
    exact ⟨lam, hlam⟩

/-! ### Linear systems and Cauchy–Schwarz attainment -/

/-- For a fixed nonzero right-hand side `b`, the Cauchy–Schwarz quotient for `M z = λ b` attains
one at some `z` with `M z ≠ 0` if and only if `M z = b` has a solution. -/
theorem example8_linear_system_cs_attains_one_iff (M : Matrix (Fin n) (Fin n) ℂ)
    {b : EuclideanSpace ℂ (Fin n)} (hb : b ≠ 0) :
    (∃ z, matMul M z ≠ 0 ∧ cauchySchwarzQuotient (matMul M) (fun _ ↦ b) z = 1) ↔
      ∃ z, matMul M z = b := by
  constructor
  · rintro ⟨z, hMz, hcs⟩
    obtain ⟨lam, hlam, hEq⟩ := (cauchySchwarzQuotient_eq_one_iff hMz hb).mp hcs
    refine ⟨lam⁻¹ • z, ?_⟩
    rw [matMul_smul, hEq, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  · rintro ⟨z, hEq⟩
    refine ⟨z, hEq ▸ hb, ?_⟩
    exact (cauchySchwarzQuotient_eq_one_iff (hEq ▸ hb) hb).mpr ⟨1, one_ne_zero, by simpa using hEq⟩

/-- A square complex matrix `M` is invertible if and only if for every nonzero vector `b` the
Cauchy–Schwarz quotient of `M z = λ b` attains one at some `z` with `M z ≠ 0`. -/
theorem example8_isUnit_iff_forall_cs_attains_one (M : Matrix (Fin n) (Fin n) ℂ) :
    IsUnit M ↔
      ∀ b : EuclideanSpace ℂ (Fin n), b ≠ 0 →
        ∃ z, matMul M z ≠ 0 ∧ cauchySchwarzQuotient (matMul M) (fun _ ↦ b) z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩ b hb
    rw [example8_linear_system_cs_attains_one_iff (u : Matrix (Fin n) (Fin n) ℂ) hb]
    refine ⟨matMul (↑u⁻¹) b, ?_⟩
    rw [← matMul_mul, Units.mul_inv, one_matMul]
  · intro hall
    have hsurj : ∀ b : EuclideanSpace ℂ (Fin n), ∃ z, matMul M z = b := by
      intro b
      by_cases hb : b = 0
      · exact ⟨0, by simp [hb]⟩
      · exact (example8_linear_system_cs_attains_one_iff M hb).mp (hall b hb)
    have hcol : ∀ j : Fin n, ∃ z : EuclideanSpace ℂ (Fin n),
        matMul M z = EuclideanSpace.single j (1 : ℂ) :=
      fun j ↦ hsurj (EuclideanSpace.single j (1 : ℂ))
    choose c hc using hcol
    let N : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ c j i
    have hMN : M * N = 1 := by
      ext i j
      have hci := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) (hc j)
      simpa [N, Matrix.mul_apply, matMul_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply, Pi.single_apply, eq_comm] using hci
    have hdet : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact (Matrix.isUnit_iff_isUnit_det M).mpr (isUnit_iff_exists_inv.mpr ⟨N.det, hdet⟩)

/-- Counterexample showing that attaining one for a single fixed nonzero right-hand side `b` does
not imply invertibility of `M`. -/
theorem erratum_example8_singular_attains_one :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
    let b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
    ¬ IsUnit M ∧ b ≠ 0 ∧
      ∃ z : EuclideanSpace ℂ (Fin 2),
        matMul M z ≠ 0 ∧ cauchySchwarzQuotient (matMul M) (fun _ ↦ b) z = 1 := by
  dsimp only
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
  set b : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 (1 : ℂ)
  have hb : b ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) h
    simp [b] at h0
  have hnotUnit : ¬ IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : M.det = 0 := by
      simp [M, Matrix.det_fin_two]
    rw [hdet]
    exact not_isUnit_zero
  have hMb : matMul M b = b := by
    ext i
    fin_cases i <;> simp [M, b, matMul_apply, Matrix.mulVec, dotProduct]
  exact ⟨hnotUnit, hb, (example8_linear_system_cs_attains_one_iff M hb).mpr ⟨b, hMb⟩⟩

/-! ### Skew-symmetric antilinear operator Cauchy–Schwarz bound -/

/-- For an invertible skew-symmetric complex matrix `T` (`Tᵀ = -T`), the Cauchy–Schwarz quotient
of `z ↦ T z̄` against `id` vanishes identically on nonzero vectors. -/
theorem example_paha_cs_zero_of_M_eq_zero {T : Matrix (Fin n) (Fin n) ℂ}
    (hT : Tᵀ = -T) (hT_unit : IsUnit T) {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    cauchySchwarzQuotient (fun y ↦ matMul T (WithLp.toLp 2 fun i ↦ star (y i))) id z = 0 := by
  set u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun i ↦ star (z i)
  have hu : u ≠ 0 := by
    intro h0
    apply hz
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) h0
    simpa [u] using hi
  have hTu : matMul T u ≠ 0 := by
    obtain ⟨U, rfl⟩ := hT_unit
    intro h0
    apply hu
    have h1 := congrArg (matMul (↑U⁻¹)) h0
    rw [← matMul_mul, Units.inv_mul, one_matMul, matMul_zero] at h1
    exact h1
  have hden : ‖matMul T u‖ ^ 2 * ‖id z‖ ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hTu))
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hinner : cInner (matMul T u) z = 0 := by
    have hsum :
        cInner (matMul T u) z =
          ∑ i : Fin n, ∑ j : Fin n, T i j * (conj (z j) * conj (z i)) := by
      rw [cInner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [matMul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, u]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (T i j * conj (z j)) * conj (z i) = T i j * (conj (z j) * conj (z i))
      ring
    have hneg : cInner (matMul T u) z = -cInner (matMul T u) z := by
      conv_lhs => rw [hsum, Finset.sum_comm]
      conv_rhs => rw [hsum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hTji : T j i = -T i j := by
        have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ ↦ A i j) hT
        simpa [Matrix.transpose_apply] using h
      rw [hTji]
      ring
    have htwo : (2 : ℂ) * cInner (matMul T u) z = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  rw [cauchySchwarzQuotient_def, div_eq_iff hden, zero_mul]
  change ‖cInner (matMul T u) z‖ ^ 2 = 0
  rw [hinner]
  simp

/-! ### Linear Cauchy–Schwarz conjugate co-gradient and Hermitian reformulation -/

/-- Conjugate co-gradients of the numerator `z ↦ |(M z, N z)|²` and denominator
`z ↦ ‖M z‖² ‖N z‖²` of the linear Cauchy–Schwarz quotient. -/
theorem example9_linear_cs_conjCoGrad (M N : Matrix (Fin n) (Fin n) ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    conjCoGrad (fun y ↦ ‖cInner (matMul M y) (matMul N y)‖ ^ 2) z =
      cInner (matMul M z) (matMul N z) • matMul (Mᴴ * N) z +
        cInner (matMul N z) (matMul M z) • matMul (Nᴴ * M) z ∧
    conjCoGrad (fun y ↦ ‖matMul M y‖ ^ 2 * ‖matMul N y‖ ^ 2) z =
      ((‖matMul M z‖ ^ 2 : ℝ) : ℂ) • matMul (Nᴴ * N) z +
        ((‖matMul N z‖ ^ 2 : ℝ) : ℂ) • matMul (Mᴴ * M) z := by
  constructor
  · let u : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun y ↦ (cInner (matMul M y) (matMul N y)).re
    let v : EuclideanSpace ℂ (Fin n) → ℝ :=
      fun y ↦ (cInner (matMul ((-Complex.I) • M) y) (matMul N y)).re
    have hv_eq : ∀ y, v y = (cInner (matMul M y) (matMul N y)).im := by
      intro y
      simp only [v, smul_matMul, cInner_smul_left, neg_mul, Complex.neg_re, Complex.I_mul_re,
        neg_neg]
    have hfun : (fun y ↦ ‖cInner (matMul M y) (matMul N y)‖ ^ 2) =
        fun y ↦ u y * u y + v y * v y := by
      ext y
      rw [hv_eq y, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [hfun]
    have hu := hasFDerivAt_re_cInner_matMul M N z
    have hv := hasFDerivAt_re_cInner_matMul ((-Complex.I) • M) N z
    have hf := (hu.mul hu).add (hv.mul hv)
    apply conjCoGrad_eq_of_fderiv hf.differentiableAt
    intro h
    rw [hf.fderiv]
    set w : ℂ := cInner (matMul M z) (matMul N z)
    set a : ℂ := cInner (matMul M h) (matMul N z)
    set b : ℂ := cInner (matMul M z) (matMul N h)
    have huL :
        (Complex.reCLM.comp
          (((innerSL ℂ (matMul N z)).comp
              (Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ +
            ((innerSL ℂ (matMul M z)).comp
              (Matrix.toEuclideanLin N).toContinuousLinearMap).restrictScalars ℝ)) h =
          a.re + b.re := by
      simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, FunLike.coe_add,
        Pi.add_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
        LinearMap.coe_toContinuousLinearMap', Complex.add_re]
      rw [← matMul_def, ← matMul_def, ← cInner_def, ← cInner_def]
      rw [← cInner_conj (matMul M z) (matMul N h), Complex.conj_re]
    have hvL :
        (Complex.reCLM.comp
          (((innerSL ℂ (matMul N z)).comp
              (Matrix.toEuclideanLin ((-Complex.I) • M)).toContinuousLinearMap).restrictScalars ℝ +
            ((innerSL ℂ (matMul ((-Complex.I) • M) z)).comp
              (Matrix.toEuclideanLin N).toContinuousLinearMap).restrictScalars ℝ)) h =
          a.im + b.im := by
      simp only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, FunLike.coe_add,
        Pi.add_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply,
        LinearMap.coe_toContinuousLinearMap', Complex.add_re]
      rw [← matMul_def, ← matMul_def, ← cInner_def, ← cInner_def]
      simp only [smul_matMul, cInner_smul_left, cInner_smul_right, map_neg, conj_I, neg_neg,
        neg_mul, Complex.neg_re, Complex.I_mul_re]
      rw [← cInner_conj (matMul M z) (matMul N h), Complex.conj_im]
      ring
    have hlhs :
        (u z • (Complex.reCLM.comp
            (((innerSL ℂ (matMul N z)).comp
                (Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ +
              ((innerSL ℂ (matMul M z)).comp
                (Matrix.toEuclideanLin N).toContinuousLinearMap).restrictScalars ℝ)) +
          u z • (Complex.reCLM.comp
            (((innerSL ℂ (matMul N z)).comp
                (Matrix.toEuclideanLin M).toContinuousLinearMap).restrictScalars ℝ +
              ((innerSL ℂ (matMul M z)).comp
                (Matrix.toEuclideanLin N).toContinuousLinearMap).restrictScalars ℝ)) +
          (v z • (Complex.reCLM.comp
            (((innerSL ℂ (matMul N z)).comp
                (Matrix.toEuclideanLin ((-Complex.I) • M)).toContinuousLinearMap).restrictScalars ℝ
              + ((innerSL ℂ (matMul ((-Complex.I) • M) z)).comp
                (Matrix.toEuclideanLin N).toContinuousLinearMap).restrictScalars ℝ)) +
          v z • (Complex.reCLM.comp
            (((innerSL ℂ (matMul N z)).comp
                (Matrix.toEuclideanLin ((-Complex.I) • M)).toContinuousLinearMap).restrictScalars ℝ
              + ((innerSL ℂ (matMul ((-Complex.I) • M) z)).comp
                (Matrix.toEuclideanLin N).toContinuousLinearMap).restrictScalars ℝ)))) h =
          2 * (w.re * (a.re + b.re) + w.im * (a.im + b.im)) := by
      simp only [FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul, huL, hvL, hv_eq z]
      change w.re * (a.re + b.re) + w.re * (a.re + b.re) +
        (w.im * (a.im + b.im) + w.im * (a.im + b.im)) = _
      ring
    rw [hlhs]
    have hterm1 : cInner (matMul (Mᴴ * N) z) h = conj a := by
      rw [matMul_mul, ← cInner_matMul_right, cInner_conj]
    have hterm2 : cInner (matMul (Nᴴ * M) z) h = b := by
      rw [matMul_mul, ← cInner_matMul_right]
    have hconj_w : cInner (matMul N z) (matMul M z) = conj w := (cInner_conj _ _).symm
    rw [cInner_add_left, cInner_smul_left, cInner_smul_left, hterm1, hterm2, hconj_w,
      Complex.add_re, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.conj_re, Complex.conj_im]
    ring
  · have hM_eq : (fun y ↦ ‖matMul M y‖ ^ 2) =
        fun y ↦ (cInner (matMul (Mᴴ * M) y) y).re := by
      ext y
      rw [matMul_mul, cInner_matMul_left, Matrix.conjTranspose_conjTranspose, cInner_self,
        Complex.ofReal_re]
    have hN_eq : (fun y ↦ ‖matMul N y‖ ^ 2) =
        fun y ↦ (cInner (matMul (Nᴴ * N) y) y).re := by
      ext y
      rw [matMul_mul, cInner_matMul_left, Matrix.conjTranspose_conjTranspose, cInner_self,
        Complex.ofReal_re]
    have hMd : DifferentiableAt ℝ (fun y ↦ ‖matMul M y‖ ^ 2) z := by
      rw [hM_eq]
      exact differentiable_hermitian_quadForm (Mᴴ * M) z
    have hNd : DifferentiableAt ℝ (fun y ↦ ‖matMul N y‖ ^ 2) z := by
      rw [hN_eq]
      exact differentiable_hermitian_quadForm (Nᴴ * N) z
    rw [conjCoGrad_mul hMd hNd, conjCoGrad_norm_sq_matMul M z, conjCoGrad_norm_sq_matMul N z]

/-- Any solution of `M z = λ₀ N z` satisfies the nonlinear Cauchy–Schwarz gradient eigenvalue
equation with eigenvalue `λ = 1`. -/
theorem example9_eigenvector_satisfies_cs_gradient_eq
    (M N : Matrix (Fin n) (Fin n) ℂ) {z : EuclideanSpace ℂ (Fin n)} {lam₀ : ℂ}
    (heig : matMul M z = lam₀ • matMul N z) :
    cInner (matMul M z) (matMul N z) • matMul (Mᴴ * N) z +
        cInner (matMul N z) (matMul M z) • matMul (Nᴴ * M) z =
      ((‖matMul M z‖ ^ 2 : ℝ) : ℂ) • matMul (Nᴴ * N) z +
        ((‖matMul N z‖ ^ 2 : ℝ) : ℂ) • matMul (Mᴴ * M) z := by
  have hMN : matMul (Mᴴ * M) z = lam₀ • matMul (Mᴴ * N) z := by
    rw [matMul_mul, matMul_mul, heig, matMul_smul]
  have hNM : matMul (Nᴴ * M) z = lam₀ • matMul (Nᴴ * N) z := by
    rw [matMul_mul, matMul_mul, heig, matMul_smul]
  rw [hMN, hNM, heig, cInner_smul_left, cInner_smul_right, cInner_self, norm_smul, mul_pow,
    Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, smul_smul, smul_smul,
    add_comm]
  congr 1 <;> congr 1 <;> ring

/-- For the standard problem `N = 1` and `z ≠ 0`, the `λ = 1` Cauchy–Schwarz gradient equation is
equivalent to the Hermitian Rayleigh-quotient equation
`(rq_{M,1}(z) Mᴴ + star (rq_{M,1}(z)) M - Mᴴ M) z = rq_{Mᴴ M,1}(z) z`. -/
theorem example9_standard_slor_eq (M : Matrix (Fin n) (Fin n) ℂ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ≠ 0) :
    (cInner (matMul M z) z • matMul Mᴴ z + cInner z (matMul M z) • matMul M z =
        ((‖matMul M z‖ ^ 2 : ℝ) : ℂ) • z + ((‖z‖ ^ 2 : ℝ) : ℂ) • matMul (Mᴴ * M) z) ↔
      matMul (rayleighQuotient M 1 z • Mᴴ + star (rayleighQuotient M 1 z) • M - Mᴴ * M) z =
        rayleighQuotient (Mᴴ * M) 1 z • z := by
  set r : ℂ := ((‖z‖ ^ 2 : ℝ) : ℂ)
  have hr : r ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hrqM : r * rayleighQuotient M 1 z = cInner (matMul M z) z := by
    rw [rayleighQuotient_def, one_matMul]
    exact mul_div_cancel₀ _ hr
  have hrqM_star : r * star (rayleighQuotient M 1 z) = cInner z (matMul M z) := by
    rw [rayleighQuotient_def, one_matMul]
    change r * conj (cInner (matMul M z) z / r) = cInner z (matMul M z)
    rw [map_div₀, cInner_conj]
    have hcr : conj r = r := Complex.conj_ofReal _
    rw [hcr]
    exact mul_div_cancel₀ _ hr
  have hrqMM : r * rayleighQuotient (Mᴴ * M) 1 z = ((‖matMul M z‖ ^ 2 : ℝ) : ℂ) := by
    rw [rayleighQuotient_def, one_matMul, matMul_mul, cInner_matMul_left,
      Matrix.conjTranspose_conjTranspose, cInner_self]
    exact mul_div_cancel₀ _ hr
  have hscale :
      (matMul (rayleighQuotient M 1 z • Mᴴ + star (rayleighQuotient M 1 z) • M - Mᴴ * M) z =
          rayleighQuotient (Mᴴ * M) 1 z • z) ↔
        r • matMul (rayleighQuotient M 1 z • Mᴴ + star (rayleighQuotient M 1 z) • M - Mᴴ * M) z =
          r • (rayleighQuotient (Mᴴ * M) 1 z • z) :=
    (smul_right_injective (EuclideanSpace ℂ (Fin n)) hr).eq_iff.symm
  rw [hscale]
  simp only [sub_matMul, add_matMul, smul_matMul, smul_sub, smul_add, smul_smul,
    hrqM, hrqM_star, hrqMM]
  constructor
  · intro h
    rw [h, add_sub_cancel_right]
  · intro h
    rw [sub_eq_iff_eq_add] at h
    exact h

/-! ### Optimal direction maximization and nonlinear optimal quotient -/

private lemma bessel_two_orthogonal {e₁ e₂ y : EuclideanSpace ℂ (Fin n)}
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (horth : cInner e₁ e₂ = 0) :
    ‖cInner y e₁‖ ^ 2 + ‖cInner y e₂‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  set a : ℂ := cInner y e₁
  set b : ℂ := cInner y e₂
  have hhorth' : cInner e₂ e₁ = 0 := by
    rw [← cInner_conj, horth, map_zero]
  have hrem : 0 ≤ ‖y - a • e₁ - b • e₂‖ ^ 2 := sq_nonneg _
  have hexp :
      cInner (y - a • e₁ - b • e₂) (y - a • e₁ - b • e₂) =
        ((‖y‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) := by
    simp only [cInner_sub_left, cInner_sub_right, cInner_smul_left, cInner_smul_right]
    simp only [cInner_self, he₁, he₂, horth, hhorth', one_pow, Complex.ofReal_one, mul_zero,
      mul_one]
    have ha : cInner e₁ y = conj a := (cInner_conj y e₁).symm
    have hb : cInner e₂ y = conj b := (cInner_conj y e₂).symm
    have ha2 : a * conj a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hb2 : b * conj b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [ha, hb]
    simp only [Complex.ofReal_sub]
    linear_combination -ha2 - hb2
  have hre := congrArg Complex.re ((cInner_self (y - a • e₁ - b • e₂)).symm.trans hexp)
  simp only [Complex.ofReal_re] at hre
  linarith

/-- For nonzero vectors `u` and `v` with `(u, v) ≠ 0`, the normalized bisecting direction
`w = (z₁ + α z₂) / ‖z₁ + α z₂‖` (where `z₁ = u / ‖u‖`, `z₂ = v / ‖v‖`,
`α = (z₁, z₂) / |(z₁, z₂)|`) is a unit vector maximizing `|(y, z₁)|² + |(y, z₂)|²` over the unit
sphere, and yields the nonlinear optimal quotient `(u, w) / (v, w) = ((u, v) / |(u, v)|)(‖u‖/‖v‖)`.
-/
theorem optimal_direction_max_and_quotient {u v : EuclideanSpace ℂ (Fin n)}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : cInner u v ≠ 0) :
    let z₁ : EuclideanSpace ℂ (Fin n) := (‖u‖ : ℂ)⁻¹ • u
    let z₂ : EuclideanSpace ℂ (Fin n) := (‖v‖ : ℂ)⁻¹ • v
    let α : ℂ := cInner z₁ z₂ / (‖cInner z₁ z₂‖ : ℂ)
    let w : EuclideanSpace ℂ (Fin n) := (‖z₁ + α • z₂‖ : ℂ)⁻¹ • (z₁ + α • z₂)
    ‖w‖ = 1 ∧
      (∀ y : EuclideanSpace ℂ (Fin n), ‖y‖ = 1 →
        ‖cInner y z₁‖ ^ 2 + ‖cInner y z₂‖ ^ 2 ≤ ‖cInner w z₁‖ ^ 2 + ‖cInner w z₂‖ ^ 2) ∧
      cInner u w / cInner v w =
        (cInner u v / (‖cInner u v‖ : ℂ)) * ((‖u‖ / ‖v‖ : ℝ) : ℂ) := by
  dsimp only
  set z₁ : EuclideanSpace ℂ (Fin n) := (‖u‖ : ℂ)⁻¹ • u
  set z₂ : EuclideanSpace ℂ (Fin n) := (‖v‖ : ℂ)⁻¹ • v
  set α : ℂ := cInner z₁ z₂ / (‖cInner z₁ z₂‖ : ℂ)
  set w : EuclideanSpace ℂ (Fin n) := (‖z₁ + α • z₂‖ : ℂ)⁻¹ • (z₁ + α • z₂)
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hunc : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hun
  have hvnc : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvn
  have hz₁_norm : ‖z₁‖ = 1 := by
    simp [z₁, norm_smul, inv_mul_cancel₀ hun]
  have hz₂_norm : ‖z₂‖ = 1 := by
    simp [z₂, norm_smul, inv_mul_cancel₀ hvn]
  have hz₁z₂_eq : cInner z₁ z₂ = ((‖u‖ : ℂ)⁻¹ * (‖v‖ : ℂ)⁻¹) * cInner u v := by
    simp only [z₁, z₂, cInner_smul_left, cInner_smul_right, map_inv₀, Complex.conj_ofReal]
    ring
  have hz₁z₂_ne : cInner z₁ z₂ ≠ 0 := by
    rw [hz₁z₂_eq]
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero hunc) (inv_ne_zero hvnc)) huv
  set c : ℝ := ‖cInner z₁ z₂‖
  have hc_pos : 0 < c := norm_pos_iff.mpr hz₁z₂_ne
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hcc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ne
  have hα_norm : ‖α‖ = 1 := by
    simp [α, c, div_self hc_ne]
  have hα_eq : α = cInner u v / (‖cInner u v‖ : ℂ) := by
    simp only [α, hz₁z₂_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)]
    push_cast
    field_simp [hunc, hvnc, Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr huv)]
  set e₂ : EuclideanSpace ℂ (Fin n) := α • z₂
  have he₂_norm : ‖e₂‖ = 1 := by
    simp [e₂, norm_smul, hα_norm, hz₂_norm]
  have hz₁e₂ : cInner z₁ e₂ = (c : ℂ) := by
    simp only [e₂, cInner_smul_right, α, map_div₀, Complex.conj_ofReal]
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    change ((c : ℂ) ^ 2) / (c : ℂ) = (c : ℂ)
    rw [sq, mul_div_cancel_right₀ _ hcc_ne]
  have he₂z₁ : cInner e₂ z₁ = (c : ℂ) := by
    rw [← cInner_conj, hz₁e₂, Complex.conj_ofReal]
  set p : EuclideanSpace ℂ (Fin n) := z₁ + e₂
  set q : EuclideanSpace ℂ (Fin n) := z₁ - e₂
  have hp_norm_sq : ‖p‖ ^ 2 = 2 * (1 + c) := by
    have h1 := cInner_self p
    have h2 : cInner p p = ((2 * (1 + c) : ℝ) : ℂ) := by
      change cInner (z₁ + e₂) (z₁ + e₂) = _
      rw [cInner_add_left, cInner_add_right, cInner_add_right]
      simp only [cInner_self, hz₁_norm, he₂_norm, hz₁e₂, he₂z₁, one_pow, Complex.ofReal_one]
      push_cast
      ring
    have hre := congrArg Complex.re (h1.symm.trans h2)
    simp only [Complex.ofReal_re] at hre
    exact hre
  have hq_norm_sq : ‖q‖ ^ 2 = 2 * (1 - c) := by
    have h1 := cInner_self q
    have h2 : cInner q q = ((2 * (1 - c) : ℝ) : ℂ) := by
      change cInner (z₁ - e₂) (z₁ - e₂) = _
      rw [cInner_sub_left, cInner_sub_right, cInner_sub_right]
      simp only [cInner_self, hz₁_norm, he₂_norm, hz₁e₂, he₂z₁, one_pow, Complex.ofReal_one]
      push_cast
      ring
    have hre := congrArg Complex.re (h1.symm.trans h2)
    simp only [Complex.ofReal_re] at hre
    exact hre
  have hp_pos : 0 < ‖p‖ := by
    have hsq : 0 < ‖p‖ ^ 2 := by linarith
    exact lt_of_le_of_ne (norm_nonneg p) (fun h ↦ by rw [← h] at hsq; norm_num at hsq)
  have hp_ne : ‖p‖ ≠ 0 := hp_pos.ne'
  have hpc_ne : (‖p‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp_ne
  have hw_eq : w = (‖p‖ : ℂ)⁻¹ • p := rfl
  have hw_norm : ‖w‖ = 1 := by
    rw [hw_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos,
      inv_mul_cancel₀ hp_ne]
  have hp_z₁ : cInner p z₁ = ((1 + c : ℝ) : ℂ) := by
    simp only [p, cInner_add_left, cInner_self, hz₁_norm, he₂z₁, one_pow, Complex.ofReal_one]
    push_cast
    ring
  have hp_e₂ : cInner p e₂ = ((1 + c : ℝ) : ℂ) := by
    simp only [p, cInner_add_left, cInner_self, he₂_norm, hz₁e₂, one_pow, Complex.ofReal_one]
    push_cast
    ring
  have hw_val : ‖cInner w z₁‖ ^ 2 + ‖cInner w z₂‖ ^ 2 = 1 + c := by
    have h1 : ‖cInner w z₁‖ = (1 + c) / ‖p‖ := by
      rw [hw_eq, cInner_smul_left, hp_z₁, norm_mul, norm_inv, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp_pos,
        abs_of_pos (by linarith), inv_mul_eq_div]
    have h2 : ‖cInner w z₂‖ = (1 + c) / ‖p‖ := by
      have hαc : ‖cInner w z₂‖ = ‖cInner w e₂‖ := by
        simp [e₂, cInner_smul_right, hα_norm]
      rw [hαc, hw_eq, cInner_smul_left, hp_e₂, norm_mul, norm_inv, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp_pos,
        abs_of_pos (by linarith), inv_mul_eq_div]
    rw [h1, h2, div_pow, hp_norm_sq]
    have h1c : (1 + c : ℝ) ≠ 0 := by linarith
    field_simp [h1c]
    ring
  refine ⟨hw_norm, ?_, ?_⟩
  · intro y hy
    rw [hw_val]
    have hy_e₂ : ‖cInner y z₂‖ = ‖cInner y e₂‖ := by
      simp [e₂, cInner_smul_right, hα_norm]
    rw [hy_e₂]
    have hpara :
        2 * (‖cInner y z₁‖ ^ 2 + ‖cInner y e₂‖ ^ 2) =
          ‖cInner y p‖ ^ 2 + ‖cInner y q‖ ^ 2 := by
      have hp_in : cInner y p = cInner y z₁ + cInner y e₂ := cInner_add_right y z₁ e₂
      have hq_in : cInner y q = cInner y z₁ - cInner y e₂ := cInner_sub_right y z₁ e₂
      rw [hp_in, hq_in]
      have hre := congrArg Complex.re (show
        ((‖cInner y z₁ + cInner y e₂‖ ^ 2 + ‖cInner y z₁ - cInner y e₂‖ ^ 2 : ℝ) : ℂ) =
          ((2 * (‖cInner y z₁‖ ^ 2 + ‖cInner y e₂‖ ^ 2) : ℝ) : ℂ) by
        simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
          ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_add, map_sub]
        ring)
      simp only [Complex.ofReal_re] at hre
      exact hre.symm
    have hpq_bound : ‖cInner y p‖ ^ 2 + ‖cInner y q‖ ^ 2 ≤ 2 * (1 + c) := by
      by_cases hq0 : q = 0
      · rw [hq0, cInner_zero_right, norm_zero, zero_pow two_ne_zero, add_zero]
        have hcs := norm_cInner_le y p
        have hsq : ‖cInner y p‖ ^ 2 ≤ (‖y‖ * ‖p‖) ^ 2 := by gcongr
        rw [hy, one_mul, hp_norm_sq] at hsq
        exact hsq
      · have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
        have hq_ne : ‖q‖ ≠ 0 := hq_pos.ne'
        set qhat : EuclideanSpace ℂ (Fin n) := (‖q‖ : ℂ)⁻¹ • q
        have hqhat_norm : ‖qhat‖ = 1 := by
          simp [qhat, norm_smul, inv_mul_cancel₀ hq_ne]
        have horth : cInner w qhat = 0 := by
          have hpq : cInner p q = 0 := by
            simp only [p, q, cInner_add_left, cInner_sub_right, cInner_self, hz₁_norm, he₂_norm,
              hz₁e₂, he₂z₁]
            ring
          simp [hw_eq, qhat, cInner_smul_left, cInner_smul_right, hpq]
        have hbes := bessel_two_orthogonal hw_norm hqhat_norm horth (y := y)
        rw [hy, one_pow] at hbes
        have hpw : ‖cInner y p‖ = ‖p‖ * ‖cInner y w‖ := by
          rw [hw_eq, cInner_smul_right, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
          field_simp [hp_ne]
        have hqq : ‖cInner y q‖ = ‖q‖ * ‖cInner y qhat‖ := by
          rw [cInner_smul_right, map_inv₀, Complex.conj_ofReal, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos]
          field_simp [hq_ne]
        rw [hpw, hqq, mul_pow, mul_pow, hp_norm_sq, hq_norm_sq]
        have hle : 2 * (1 - c) * ‖cInner y qhat‖ ^ 2 ≤ 2 * (1 + c) * ‖cInner y qhat‖ ^ 2 := by
          have : 2 * (1 - c) ≤ 2 * (1 + c) := by linarith
          exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
        nlinarith
    linarith
  · have hu_eq : u = (‖u‖ : ℂ) • z₁ := by
      simp [z₁, smul_smul, mul_inv_cancel₀ hunc]
    have hv_eq : v = (‖v‖ : ℂ) • z₂ := by
      simp [z₂, smul_smul, mul_inv_cancel₀ hvnc]
    have hz₁w : cInner z₁ w = (‖p‖ : ℂ)⁻¹ * ((1 + c : ℝ) : ℂ) := by
      rw [← cInner_conj w z₁, hw_eq, cInner_smul_left, hp_z₁, map_mul, map_inv₀,
        Complex.conj_ofReal, Complex.conj_ofReal]
    have hα_mul : conj α * α = 1 := by
      rw [Complex.conj_mul', hα_norm]
      simp
    have hz₂w : cInner z₂ w = (‖p‖ : ℂ)⁻¹ * conj α * ((1 + c : ℝ) : ℂ) := by
      have he₂w : cInner e₂ w = (‖p‖ : ℂ)⁻¹ * ((1 + c : ℝ) : ℂ) := by
        rw [← cInner_conj w e₂, hw_eq, cInner_smul_left, hp_e₂, map_mul, map_inv₀,
          Complex.conj_ofReal, Complex.conj_ofReal]
      have hz₂_eq : z₂ = conj α • e₂ := by
        simp [e₂, smul_smul, hα_mul]
      rw [hz₂_eq, cInner_smul_left, he₂w]
      ring
    have h1c_ne : ((1 + c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hα_ne : α ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hα_norm
      norm_num at hα_norm
    have hconjα_ne : conj α ≠ 0 := (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hα_ne
    have huw : cInner u w = (‖u‖ : ℂ) * cInner z₁ w := by
      conv_lhs => rw [hu_eq]
      exact cInner_smul_left _ _ _
    have hvw : cInner v w = (‖v‖ : ℂ) * cInner z₂ w := by
      conv_lhs => rw [hv_eq]
      exact cInner_smul_left _ _ _
    rw [huw, hvw, hz₁w, hz₂w, ← hα_eq, Complex.ofReal_div]
    field_simp [hunc, hvnc, hpc_ne, h1c_ne, hconjα_ne]
    linear_combination -hα_mul

/-! ### Perturbation estimate for the nonlinear optimal quotient -/

private lemma isBigO_sub_mul {𝕜 : Type*} [NormedField 𝕜]
    {f g : EuclideanSpace ℂ (Fin n) → 𝕜} {c d : 𝕜}
    (hf : (fun ε ↦ f ε - c) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _))
    (hg : (fun ε ↦ g ε - d) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _)) :
    (fun ε ↦ f ε * g ε - c * d) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) := by
  have hg_tend : Tendsto g (𝓝 0) (𝓝 d) := by
    have h0 : Tendsto (fun ε ↦ g ε - d) (𝓝 0) (𝓝 0) :=
      hg.trans_tendsto tendsto_id
    simpa using h0.add_const d
  obtain ⟨Cf, hCf⟩ := hf.bound
  obtain ⟨Cg, hCg⟩ := hg.bound
  have hg_bdd : ∀ᶠ ε in 𝓝 (0 : EuclideanSpace ℂ (Fin n)), ‖g ε‖ ≤ ‖d‖ + 1 := by
    filter_upwards [hg_tend.eventually (Metric.ball_mem_nhds d zero_lt_one)] with ε hε
    rw [dist_eq_norm] at hε
    have htri := norm_sub_norm_le (g ε) d
    linarith
  refine Asymptotics.IsBigO.of_bound (Cf * (‖d‖ + 1) + ‖c‖ * Cg) ?_
  filter_upwards [hCf, hCg, hg_bdd] with ε hεf hεg hgb
  simp only [id_eq] at hεf hεg ⊢
  have hsplit : f ε * g ε - c * d = (f ε - c) * g ε + c * (g ε - d) := by ring
  have hCf_nn : 0 ≤ Cf * ‖ε‖ := le_trans (norm_nonneg _) hεf
  rw [hsplit]
  calc ‖(f ε - c) * g ε + c * (g ε - d)‖
      ≤ ‖(f ε - c) * g ε‖ + ‖c * (g ε - d)‖ := norm_add_le _ _
    _ = ‖f ε - c‖ * ‖g ε‖ + ‖c‖ * ‖g ε - d‖ := by rw [norm_mul, norm_mul]
    _ ≤ (Cf * ‖ε‖) * (‖d‖ + 1) + ‖c‖ * (Cg * ‖ε‖) :=
        add_le_add (mul_le_mul hεf hgb (norm_nonneg _) hCf_nn)
          (mul_le_mul_of_nonneg_left hεg (norm_nonneg _))
    _ = (Cf * (‖d‖ + 1) + ‖c‖ * Cg) * ‖ε‖ := by ring

private lemma isBigO_sub_div {𝕜 : Type*} [NormedField 𝕜]
    {f g : EuclideanSpace ℂ (Fin n) → 𝕜} {c d : 𝕜} (hd : d ≠ 0)
    (hf : (fun ε ↦ f ε - c) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _))
    (hg : (fun ε ↦ g ε - d) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _)) :
    (fun ε ↦ f ε / g ε - c / d) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) := by
  have hg_tend : Tendsto g (𝓝 0) (𝓝 d) := by
    have h0 : Tendsto (fun ε ↦ g ε - d) (𝓝 0) (𝓝 0) :=
      hg.trans_tendsto tendsto_id
    simpa using h0.add_const d
  have hnum : (fun ε ↦ d * (f ε - c) - c * (g ε - d)) =O[𝓝 0]
      (id : EuclideanSpace ℂ (Fin n) → _) :=
    (hf.const_mul_left d).sub (hg.const_mul_left c)
  obtain ⟨C, hC⟩ := hnum.bound
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hg_lb : ∀ᶠ ε in 𝓝 (0 : EuclideanSpace ℂ (Fin n)), ‖d‖ / 2 ≤ ‖g ε‖ := by
    filter_upwards [hg_tend.eventually (Metric.ball_mem_nhds d (half_pos hd_pos))] with ε hε
    rw [dist_eq_norm] at hε
    have htri := norm_sub_norm_le d (g ε)
    rw [norm_sub_rev] at htri
    linarith
  refine Asymptotics.IsBigO.of_bound (C / (‖d‖ / 2 * ‖d‖)) ?_
  filter_upwards [hC, hg_lb] with ε hε hglb
  simp only [id_eq] at hε ⊢
  have hg_ne : g ε ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hglb
    linarith
  have hrew : f ε / g ε - c / d = (d * (f ε - c) - c * (g ε - d)) / (g ε * d) := by
    field_simp [hg_ne, hd]
    ring
  rw [hrew, norm_div, norm_mul]
  have hden_pos : 0 < ‖d‖ / 2 * ‖d‖ := by positivity
  have hden_le : ‖d‖ / 2 * ‖d‖ ≤ ‖g ε‖ * ‖d‖ :=
    mul_le_mul_of_nonneg_right hglb (norm_nonneg d)
  calc ‖d * (f ε - c) - c * (g ε - d)‖ / (‖g ε‖ * ‖d‖)
      ≤ (C * ‖ε‖) / (‖d‖ / 2 * ‖d‖) := by
        have h1 : ‖d * (f ε - c) - c * (g ε - d)‖ / (‖g ε‖ * ‖d‖) ≤
            (C * ‖ε‖) / (‖g ε‖ * ‖d‖) :=
          div_le_div_of_nonneg_right hε (by positivity)
        have hC_nonneg : 0 ≤ C * ‖ε‖ := le_trans (norm_nonneg _) hε
        have h2 : (C * ‖ε‖) / (‖g ε‖ * ‖d‖) ≤ (C * ‖ε‖) / (‖d‖ / 2 * ‖d‖) :=
          div_le_div_of_nonneg_left hC_nonneg hden_pos hden_le
        exact h1.trans h2
    _ = (C / (‖d‖ / 2 * ‖d‖)) * ‖ε‖ := by ring

private lemma isBigO_sub_cInner
    {u v : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {u₀ v₀ : EuclideanSpace ℂ (Fin n)}
    (hu : (fun ε ↦ u ε - u₀) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _))
    (hv : (fun ε ↦ v ε - v₀) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _)) :
    (fun ε ↦ cInner (u ε) (v ε) - cInner u₀ v₀) =O[𝓝 0]
      (id : EuclideanSpace ℂ (Fin n) → _) := by
  have hv_tend : Tendsto v (𝓝 0) (𝓝 v₀) := by
    have h0 : Tendsto (fun ε ↦ v ε - v₀) (𝓝 0) (𝓝 0) :=
      hv.trans_tendsto tendsto_id
    simpa using h0.add_const v₀
  obtain ⟨Cu, hCu⟩ := hu.bound
  obtain ⟨Cv, hCv⟩ := hv.bound
  have hv_bdd : ∀ᶠ ε in 𝓝 (0 : EuclideanSpace ℂ (Fin n)), ‖v ε‖ ≤ ‖v₀‖ + 1 := by
    filter_upwards [hv_tend.eventually (Metric.ball_mem_nhds v₀ zero_lt_one)] with ε hε
    rw [dist_eq_norm] at hε
    have htri := norm_sub_norm_le (v ε) v₀
    linarith
  refine Asymptotics.IsBigO.of_bound (Cu * (‖v₀‖ + 1) + ‖u₀‖ * Cv) ?_
  filter_upwards [hCu, hCv, hv_bdd] with ε hεu hεv hvb
  simp only [id_eq] at hεu hεv ⊢
  have hsplit : cInner (u ε) (v ε) - cInner u₀ v₀ =
      cInner (u ε - u₀) (v ε) + cInner u₀ (v ε - v₀) := by
    simp only [cInner_sub_left, cInner_sub_right]
    ring
  have hCu_nn : 0 ≤ Cu * ‖ε‖ := le_trans (norm_nonneg _) hεu
  rw [hsplit]
  calc ‖cInner (u ε - u₀) (v ε) + cInner u₀ (v ε - v₀)‖
      ≤ ‖cInner (u ε - u₀) (v ε)‖ + ‖cInner u₀ (v ε - v₀)‖ := norm_add_le _ _
    _ ≤ ‖u ε - u₀‖ * ‖v ε‖ + ‖u₀‖ * ‖v ε - v₀‖ :=
        add_le_add (norm_cInner_le _ _) (norm_cInner_le _ _)
    _ ≤ (Cu * ‖ε‖) * (‖v₀‖ + 1) + ‖u₀‖ * (Cv * ‖ε‖) :=
        add_le_add (mul_le_mul hεu hvb (norm_nonneg _) hCu_nn)
          (mul_le_mul_of_nonneg_left hεv (norm_nonneg _))
    _ = (Cu * (‖v₀‖ + 1) + ‖u₀‖ * Cv) * ‖ε‖ := by ring

private lemma isBigO_sub_norm {E : Type*} [SeminormedAddCommGroup E]
    {f : EuclideanSpace ℂ (Fin n) → E} {c : E}
    (hf : (fun ε ↦ f ε - c) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _)) :
    (fun ε ↦ ‖f ε‖ - ‖c‖) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with ε hε
  calc ‖‖f ε‖ - ‖c‖‖
      = |‖f ε‖ - ‖c‖| := Real.norm_eq_abs _
    _ ≤ ‖f ε - c‖ := abs_norm_sub_norm_le _ _
    _ ≤ C * ‖id ε‖ := hε

private lemma isBigO_sub_ofReal {f : EuclideanSpace ℂ (Fin n) → ℝ} {c : ℝ}
    (hf : (fun ε ↦ f ε - c) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _)) :
    (fun ε ↦ (f ε : ℂ) - (c : ℂ)) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) := by
  obtain ⟨C, hC⟩ := hf.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with ε hε
  simpa [← Complex.ofReal_sub, Complex.norm_real] using hε

/-- At an eigenvector `w` of `A(z) = λ B(z)` with `λ ≠ 0` and `B(w) ≠ 0`, the nonlinear optimal
quotient equals `λ`. -/
theorem nonlinearOptimalQuotient_eq_of_eigenvector
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {w : EuclideanSpace ℂ (Fin n)} {lam : ℂ}
    (heig : A w = lam • B w) (hlam : lam ≠ 0) (hBw : B w ≠ 0) :
    nonlinearOptimalQuotient A B w = lam := by
  have hlamn : (‖lam‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hlam)
  have hBwn : (‖B w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hBw)
  rw [nonlinearOptimalQuotient_def, heig, cInner_smul_left, cInner_self, norm_smul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖B w‖)]
  push_cast
  field_simp [hlamn, hBwn]

/-- If `w` is an eigenvector of `A(z) = λ B(z)` with `λ ≠ 0` and `B(w) ≠ 0`, and both `A` and `B`
satisfy first-order Lipschitz bounds `A(w + ε) - A(w) = O(ε)` and `B(w + ε) - B(w) = O(ε)` near
`ε = 0`, then `oq_{A,B}(w + ε) - λ = O(ε)`. -/
theorem nonlinearOptimalQuotient_isBigO
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {w : EuclideanSpace ℂ (Fin n)} {lam : ℂ}
    (heig : A w = lam • B w) (hlam : lam ≠ 0) (hBw : B w ≠ 0)
    (hA : (fun ε ↦ A (w + ε) - A w) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _))
    (hB : (fun ε ↦ B (w + ε) - B w) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _)) :
    (fun ε ↦ nonlinearOptimalQuotient A B (w + ε) - lam) =O[𝓝 0]
      (id : EuclideanSpace ℂ (Fin n) → _) := by
  have h_eq : nonlinearOptimalQuotient A B w = lam :=
    nonlinearOptimalQuotient_eq_of_eigenvector heig hlam hBw
  rw [← h_eq]
  have hAB_ne : cInner (A w) (B w) ≠ 0 := by
    rw [heig, cInner_smul_left, cInner_self]
    exact mul_ne_zero hlam (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hBw)))
  have hABn_ne : (‖cInner (A w) (B w)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hAB_ne)
  have hBn_ne : ‖B w‖ ≠ 0 := norm_ne_zero_iff.mpr hBw
  have hinner : (fun ε ↦ cInner (A (w + ε)) (B (w + ε)) - cInner (A w) (B w)) =O[𝓝 0]
      (id : EuclideanSpace ℂ (Fin n) → _) :=
    isBigO_sub_cInner hA hB
  have hinner_norm :
      (fun ε ↦ (‖cInner (A (w + ε)) (B (w + ε))‖ : ℂ) - (‖cInner (A w) (B w)‖ : ℂ)) =O[𝓝 0]
        (id : EuclideanSpace ℂ (Fin n) → _) :=
    isBigO_sub_ofReal (isBigO_sub_norm hinner)
  have hphase :
      (fun ε ↦ cInner (A (w + ε)) (B (w + ε)) / (‖cInner (A (w + ε)) (B (w + ε))‖ : ℂ) -
          cInner (A w) (B w) / (‖cInner (A w) (B w)‖ : ℂ)) =O[𝓝 0]
        (id : EuclideanSpace ℂ (Fin n) → _) :=
    isBigO_sub_div hABn_ne hinner hinner_norm
  have hnormA : (fun ε ↦ ‖A (w + ε)‖ - ‖A w‖) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) :=
    isBigO_sub_norm hA
  have hnormB : (fun ε ↦ ‖B (w + ε)‖ - ‖B w‖) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) :=
    isBigO_sub_norm hB
  have hratio :
      (fun ε ↦ ((‖A (w + ε)‖ / ‖B (w + ε)‖ : ℝ) : ℂ) - ((‖A w‖ / ‖B w‖ : ℝ) : ℂ)) =O[𝓝 0]
        (id : EuclideanSpace ℂ (Fin n) → _) :=
    isBigO_sub_ofReal (isBigO_sub_div hBn_ne hnormA hnormB)
  simpa only [nonlinearOptimalQuotient_def] using isBigO_sub_mul hphase hratio

/-- Corollary of the perturbation estimate when `A` and `B` are real-differentiable at the
eigenvector `w`. -/
theorem nonlinearOptimalQuotient_isBigO_of_differentiableAt
    {A B : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin n)}
    {w : EuclideanSpace ℂ (Fin n)} {lam : ℂ}
    (heig : A w = lam • B w) (hlam : lam ≠ 0) (hBw : B w ≠ 0)
    (hA : DifferentiableAt ℝ A w) (hB : DifferentiableAt ℝ B w) :
    (fun ε ↦ nonlinearOptimalQuotient A B (w + ε) - lam) =O[𝓝 0]
      (id : EuclideanSpace ℂ (Fin n) → _) := by
  have htend : Tendsto (fun ε : EuclideanSpace ℂ (Fin n) ↦ w + ε) (𝓝 0) (𝓝 w) := by
    have h0 : Tendsto (fun ε : EuclideanSpace ℂ (Fin n) ↦ w + ε) (𝓝 0) (𝓝 (w + 0)) :=
      tendsto_const_nhds.add tendsto_id
    simpa using h0
  have hAO : (fun ε ↦ A (w + ε) - A w) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) := by
    obtain ⟨C, hC⟩ := (hA.isBigO_sub.comp_tendsto htend).bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC] with ε hε
    simpa [Function.comp_def] using hε
  have hBO : (fun ε ↦ B (w + ε) - B w) =O[𝓝 0] (id : EuclideanSpace ℂ (Fin n) → _) := by
    obtain ⟨C, hC⟩ := (hB.isBigO_sub.comp_tendsto htend).bound
    refine Asymptotics.IsBigO.of_bound C ?_
    filter_upwards [hC] with ε hε
    simpa [Function.comp_def] using hε
  exact nonlinearOptimalQuotient_isBigO heig hlam hBw hAO hBO

end

end Papers.arxiv_2211_06051
