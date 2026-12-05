module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajit Desai, "Solving Stochastic PDEs Using
   FEniCS and UQtk", arXiv:2209.07882, https://arxiv.org/abs/2209.07882. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07882.IntrusiveSSFEM
public import Papers.arxiv_2209_07882.KarhunenLoeve
public import Papers.arxiv_2209_07882.PolynomialChaos

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Compiled-Source Discrepancy Witnesses for `arXiv:2209.07882`

This module provides compiling Lean counterexamples on genuine carriers for the mathematical
discrepancies identified in the compiled source `myArxivTemplate.tex`
(`arXiv:2209.07882`), alongside pointers to the repaired theorems in `KarhunenLoeve`,
`PolynomialChaos`, and `IntrusiveSSFEM`.

## Main declarations

* `Papers.arxiv_2209_07882.erratum_lognormal_gaussian_norm`: witnesses the omitted
  `(2π)^{-L/2}` Gaussian normalization factor in .
* `Papers.arxiv_2209_07882.erratum_lognormal_shift_sign`: witnesses the sign discrepancy
  `η_j = ξ_j - g_j` vs `ξ_j = η_j + g_j` in  and .
* `Papers.arxiv_2209_07882.erratum_logPCE2_finite_sum`: witnesses that the finite `L`-term
  partial sum in  strictly differs from `exp(μ_g + σ_g ξ)` whenever
  `σ_g ≠ 0`.
* `Papers.arxiv_2209_07882.erratum_intrusive_sum_index`: witnesses on a concrete 1-DOF
  two-mode PCE system that `\hat{u}_k` in  and  differs
  from the true Galerkin projection index `\hat{u}_j`.

## Source correspondence

* : `Papers.arxiv_2209_07882.table_eigen1D_i4_discrepancy` and
  `Papers.arxiv_2209_07882.exists_root_first_four` (in `KarhunenLoeve.lean`).
* : `erratum_lognormal_gaussian_norm` and
  `integral_lognormalProcess_mul_multiHermite_volume`.
* , : `erratum_lognormal_shift_sign` and
  `integral_multiHermite_add_gaussianPi`.
* : `erratum_logPCE2_finite_sum` and `hasSum_lognormal1DLp`.
* , : `erratum_intrusive_sum_index` and
  `galerkin_projection_iff_ssfemBlockMatrix`.

## Formalization Notes

See `README.md#formalization-notes` for full details.
-/

@[expose] public section

namespace Papers.arxiv_2209_07882

open MeasureTheory ProbabilityTheory
open scoped Nat BigOperators RealInnerProductSpace Matrix

/-- Counterexample for the omitted Gaussian normalization factor `(2π)^{-L/2}` in the lognormal
PCE numerator integral: at `L = 1`, `g₀ = 0`, `g = 0`, `α = 0`, the unnormalized Lebesgue
integral equals `√(2π) ≠ 1`, whereas normalizing by `(√(2π))⁻¹` yields `lognormalMean 0 0 = 1`. -/
theorem erratum_lognormal_gaussian_norm :
    (∫ ξ : Fin 1 → ℝ,
        lognormalProcess 0 (fun _ ↦ 0) ξ * multiHermite (fun _ ↦ 0) ξ *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin 1, ξ j ^ 2)
          ∂(Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))) =
      Real.sqrt (2 * Real.pi) ∧
      Real.sqrt (2 * Real.pi) ≠ lognormalMean 0 (fun _ : Fin 1 ↦ (0 : ℝ)) := by
  have hnorm := integral_lognormalProcess_mul_multiHermite_volume 0 (fun _ : Fin 1 ↦ (0 : ℝ))
    (fun _ : Fin 1 ↦ (0 : ℕ))
  have hrhs : lognormalMean 0 (fun _ : Fin 1 ↦ (0 : ℝ)) *
      ∫ η : Fin 1 → ℝ, multiHermite (fun _ ↦ 0) (η + fun _ ↦ 0) ∂(stdGaussianPi 1) = 1 := by
    simp [lognormalMean_def]
  rw [hrhs, pow_one] at hnorm
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)
  have hval :
      (∫ ξ : Fin 1 → ℝ,
        lognormalProcess 0 (fun _ ↦ 0) ξ * multiHermite (fun _ ↦ 0) ξ *
          Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin 1, ξ j ^ 2)
          ∂(Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))) =
        Real.sqrt (2 * Real.pi) := by
    calc
      _ = Real.sqrt (2 * Real.pi) *
            ((Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ ξ : Fin 1 → ℝ,
                lognormalProcess 0 (fun _ ↦ 0) ξ * multiHermite (fun _ ↦ 0) ξ *
                  Real.exp (-(1 / 2 : ℝ) * ∑ j : Fin 1, ξ j ^ 2)
                  ∂(Measure.pi fun _ : Fin 1 ↦ (volume : Measure ℝ))) := by
            rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul]
      _ = Real.sqrt (2 * Real.pi) * 1 := by rw [hnorm]
      _ = Real.sqrt (2 * Real.pi) := mul_one _
  refine ⟨hval, ?_⟩
  have h1 : (1 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have hmean : lognormalMean 0 (fun _ : Fin 1 ↦ (0 : ℝ)) = 1 := by
    simp [lognormalMean_def]
  rw [hmean]
  exact h1.ne'

/-- Counterexample for the shifted-variable sign `η = ξ - g`: for any nonzero coordinate `g k ≠ 0`,
the expectation of the first-order Hermite polynomial `Ψ_{e_k}` at `ξ - g` under `stdGaussianPi L`
equals `-g k ≠ g k`, whereas evaluating at `η + g` gives `+g k` and matches the lognormal
Galerkin numerator. -/
theorem erratum_lognormal_shift_sign {L : ℕ} (g : Fin L → ℝ) (k : Fin L) (hg : g k ≠ 0) :
    ∫ ξ : Fin L → ℝ, multiHermite (Pi.single k 1) (ξ - g) ∂(stdGaussianPi L) = -g k ∧
      ∫ ξ : Fin L → ℝ, multiHermite (Pi.single k 1) (ξ - g) ∂(stdGaussianPi L) ≠
        ∫ η : Fin L → ℝ, multiHermite (Pi.single k 1) (η + g) ∂(stdGaussianPi L) := by
  have hsub :
      ∫ ξ : Fin L → ℝ, multiHermite (Pi.single k 1) (ξ - g) ∂(stdGaussianPi L) = -g k := by
    have hrew : (fun ξ : Fin L → ℝ ↦ multiHermite (Pi.single k 1) (ξ - g)) =
        fun ξ : Fin L → ℝ ↦ multiHermite (Pi.single k 1) (ξ + (-g)) := by
      ext ξ
      rw [sub_eq_add_neg]
    rw [hrew, integral_multiHermite_add_gaussianPi,
      Finset.prod_eq_single k (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [Pi.single_eq_same]
  have hadd :
      ∫ η : Fin L → ℝ, multiHermite (Pi.single k 1) (η + g) ∂(stdGaussianPi L) = g k := by
    rw [integral_multiHermite_add_gaussianPi,
      Finset.prod_eq_single k (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi])
        (fun h ↦ absurd (Finset.mem_univ k) h)]
    simp [Pi.single_eq_same]
  refine ⟨hsub, ?_⟩
  rw [hsub, hadd]
  intro heq
  exact hg (by linarith)

/-- Counterexample for the finite upper summation bound in the 1D lognormal PCE expansion: for any
finite `L : ℕ` and `σ_g ≠ 0`, the `(L + 1)`-term partial sum in `Lp ℝ 2 (gaussianReal 0 1)` does
not equal `lognormal1DLp μ_g σ_g` because its `(L + 1)`-st Hermite coordinate is nonzero. -/
theorem erratum_logPCE2_finite_sum (μ_g σ_g : ℝ) (hσ : σ_g ≠ 0) (L : ℕ) :
    (∑ i ∈ Finset.range (L + 1),
        (Real.exp (μ_g + σ_g ^ 2 / 2) * (σ_g ^ i / (i ! : ℝ))) • hermiteℝLp i) ≠
      lognormal1DLp μ_g σ_g := by
  intro heq
  set b := TauCeti.gaussianHermiteHilbertBasis ℝ
  have hlhs :
      ⟪b (L + 1), ∑ i ∈ Finset.range (L + 1),
        (Real.exp (μ_g + σ_g ^ 2 / 2) * (σ_g ^ i / (i ! : ℝ))) • hermiteℝLp i⟫ = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [hermiteℝLp_eq_smul_basis i, inner_smul_right, inner_smul_right,
      b.orthonormal.inner_eq_zero (by omega), mul_zero, mul_zero]
  have hrhs :
      ⟪b (L + 1), lognormal1DLp μ_g σ_g⟫ =
        Real.exp (μ_g + σ_g ^ 2 / 2) * (σ_g ^ (L + 1) / Real.sqrt (((L + 1)! : ℝ))) := by
    rw [L2.inner_def]
    have hint :
        (∫ a : ℝ, ⟪(b (L + 1)) a, (lognormal1DLp μ_g σ_g) a⟫ ∂(gaussianReal 0 1)) =
          (Real.exp μ_g / Real.sqrt (((L + 1)! : ℝ))) *
            ∫ a : ℝ, Real.exp (σ_g * a) * (TauCeti.hermiteℝ (L + 1)).eval a
              ∂(gaussianReal 0 1) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.coeFn_gaussianHermiteHilbertBasis ℝ (L + 1),
        coeFn_lognormal1DLp μ_g σ_g] with a hb ha
      rw [hb, ha, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real, Algebra.algebraMap_self, RingHom.id_apply, TauCeti.eval_hermiteℝ,
        Real.exp_add]
      ring
    rw [hint, integral_exp_mul_hermiteℝ_gaussianReal, Real.exp_add]
    ring
  rw [heq, hrhs] at hlhs
  have hexp_ne : Real.exp (μ_g + σ_g ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hpow_ne : σ_g ^ (L + 1) ≠ 0 := pow_ne_zero (L + 1) hσ
  have hsq_ne : Real.sqrt (((L + 1)! : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (L + 1).factorial_pos)).ne'
  exact mul_ne_zero hexp_ne (div_ne_zero hpow_ne hsq_ne) hlhs

/-- Counterexample for the index `u_hat k` vs `u_hat j` in the intrusive SSFEM summation:
on a concrete 1-DOF two-mode system (`L = 1`, `PA = 2`, `Pu = 2`, `A_hat 0 = 2`, `A_hat 1 = 1`,
`f = 1`), the true Galerkin solution `u_hat 0 = 2 / 3`, `u_hat 1 = -1 / 3` satisfies the
intrusive system `𝒜 𝒰 = ℱ` while violating the mis-indexed formula
`(∑ j, ∑ i, C_{ijk} A_hat_i) u_hat_k = f_k` at `k = 1`. -/
theorem erratum_intrusive_sum_index :
    let αA : Fin 2 → Fin 1 → ℕ := fun i _ ↦ i.val
    let αu : Fin 2 → Fin 1 → ℕ := fun j _ ↦ j.val
    let A_hat : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i ↦ if i.val = 0 then Matrix.of (fun _ _ ↦ 2) else Matrix.of (fun _ _ ↦ 1)
    let f : Fin 1 → ℝ := fun _ ↦ 1
    let u_hat : Fin 2 → Fin 1 → ℝ := fun j _ ↦ if j.val = 0 then 2 / 3 else -1 / 3
    (∀ (k : Fin 2) (r : Fin 1),
      ∫ ξ : Fin 1 → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k) ξ
        ∂(stdGaussianPi 1) = 0) ∧
      (∑ j : Fin 2, ∑ i : Fin 2, cijk αA αu i j 1 • (A_hat i *ᵥ u_hat 1)) 0 ≠
        ssfemRhsBlock f αu 1 0 := by
  intro αA αu A_hat f u_hat
  have h111 : pceTripleMoment (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) = 0 := by
    rw [pceTripleMoment_eq_prod, Fin.prod_univ_one]
    have hrew :
        (fun t : ℝ ↦ (TauCeti.hermiteℝ 1).eval t * (TauCeti.hermiteℝ 1).eval t *
            (TauCeti.hermiteℝ 1).eval t) =
          fun t : ℝ ↦ (TauCeti.hermiteℝ 2).eval t * (TauCeti.hermiteℝ 1).eval t +
            (TauCeti.hermiteℝ 1).eval t := by
      ext t; simp [hermiteℝ_one, hermiteℝ_two]; ring
    rw [hrew, integral_add (integrable_hermiteℝ_mul_gaussianReal 2 1)
      (by simpa using integrable_hermiteℝ_mul_gaussianReal 1 0)]
    rw [integral_hermiteℝ_mul_gaussianReal 2 1]
    have h10 : ∫ t : ℝ, (TauCeti.hermiteℝ 1).eval t ∂(gaussianReal 0 1) = 0 := by
      simp
    rw [h10]; norm_num
  have hcijk (i j k : Fin 2) :
      cijk αA αu i j k =
        if (i.val + j.val + k.val) % 2 = 0 ∧ i.val + j.val + k.val ≤ 2 then 1 else 0 := by
    have hz : (fun _ : Fin 1 ↦ (0 : ℕ)) = (0 : Fin 1 → ℕ) := rfl
    have h01 : (0 : Fin 1 → ℕ) ≠ (fun _ ↦ 1) := fun h ↦ by
      have := congrFun h 0
      simp at this
    have h10 : (fun _ : Fin 1 ↦ (1 : ℕ)) ≠ (0 : Fin 1 → ℕ) := h01.symm
    rw [cijk_def]
    fin_cases i <;> fin_cases j <;> fin_cases k
    · simpa [αA, αu, hz] using pceTripleMoment_zero_left (0 : Fin 1 → ℕ) 0
    · simpa [αA, αu, hz, h01] using pceTripleMoment_zero_left (0 : Fin 1 → ℕ) (fun _ ↦ 1)
    · simpa [αA, αu, hz, h10] using pceTripleMoment_zero_left (fun _ : Fin 1 ↦ 1) 0
    · simpa [αA, αu, hz] using pceTripleMoment_zero_left (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    · simpa [αA, αu, hz, h10] using pceTripleMoment_zero_mid (fun _ : Fin 1 ↦ 1) 0
    · simpa [αA, αu, hz] using pceTripleMoment_zero_mid (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    · simpa [αA, αu, hz] using pceTripleMoment_zero_right (fun _ : Fin 1 ↦ 1) (fun _ ↦ 1)
    · simpa [αA, αu] using h111
  have hrhs0 : ssfemRhsBlock f αu 0 0 = 1 := by
    rw [ssfemRhsBlock_eq_ite]
    simp [αu, f]; rfl
  have hrhs1 : ssfemRhsBlock f αu 1 0 = 0 := by
    rw [ssfemRhsBlock_eq_ite]
    have hne : αu 1 ≠ 0 := fun h ↦ by
      have := congrFun h 0
      simp [αu] at this
    simp [hne]
  have hgal :
      ∀ (k : Fin 2) (r : Fin 1),
        ∫ ξ : Fin 1 → ℝ, ssfemResidual A_hat αA u_hat αu f ξ r * multiHermite (αu k) ξ
          ∂(stdGaussianPi 1) = 0 := by
    intro k r
    fin_cases r
    rw [integral_ssfemResidual_mul_multiHermite]
    fin_cases k
    · change (ssfemBlockMatrix A_hat αA αu *ᵥ Function.uncurry u_hat) (0, 0) -
          ssfemRhsBlock f αu 0 0 = 0
      rw [hrhs0]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair,
        ssfemBlockMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [hcijk, A_hat, u_hat]
      norm_num
    · change (ssfemBlockMatrix A_hat αA αu *ᵥ Function.uncurry u_hat) (1, 0) -
          ssfemRhsBlock f αu 1 0 = 0
      rw [hrhs1]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Function.uncurry_apply_pair,
        ssfemBlockMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_one]
      simp [hcijk, A_hat, u_hat]
      norm_num
  refine ⟨hgal, ?_⟩
  rw [hrhs1]
  simp only [Finset.sum_apply, Fin.sum_univ_two]
  simp [hcijk, A_hat, u_hat, Matrix.mulVec, dotProduct]
  norm_num

end Papers.arxiv_2209_07882
