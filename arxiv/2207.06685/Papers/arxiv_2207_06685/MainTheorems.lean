module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song He,
   "Spectral Radius of Biased Random Walks on Regular Trees", arXiv:2207.06685 (v1),
   https://arxiv.org/abs/2207.06685. Original paper copyright (c) 2022 Song He, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2207_06685.RadialCatalan

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Spectral Radius, Phase Transition, and Green Generating Function on Regular Trees

Formalization of Theorem 1.1 (`\eqref{U_regular_tree}`, `\eqref{G_regular_tree}`, exact critical
parameter $\lambda_c(\mathbb{T}_d) = d - 1$, and spectral radius $\rho_{\mathbb{T}_d}(\lambda)$),
Remarks 1.2 and 1.3 (continuity and strict monotonicity on $(0, d - 1]$ with the repaired
derivative formula), and the Darboux algebraic parameterization and partial-derivative identities
from Section 2 (lines 297–411) of Song He, *Spectral Radius of Biased Random Walks on Regular
Trees* (`arXiv:2207.06685v1`, `Spectral.tex`).

## Main declarations

- `Papers.arxiv_2207_06685.rhoTree`: explicit spectral-radius formula
  $\rho_{\mathbb{T}_d}(\lambda) = \frac{2\sqrt{(d - 1)\lambda}}{d - 1 + \lambda}$.
- `Papers.arxiv_2207_06685.firstReturnGenFun_biasedWalkKernel_eq`,
  `Papers.arxiv_2207_06685.firstReturnGenFunReal_biasedWalkKernel_eq`,
  `Papers.arxiv_2207_06685.firstReturnGenFunReal_biasedWalkKernel_one`,
  `Papers.arxiv_2207_06685.prob_return_biasedWalkKernel_eq`: exact closed form
    `\eqref{U_regular_tree}`
  and return probability $\mathbb{P}_o(\tau_o^+ < \infty) = \frac{\min(\lambda, d - 1)}{d - 1}$.
- `Papers.arxiv_2207_06685.isTransient_biasedWalkKernel_of_lt_sub_one`,
  `Papers.arxiv_2207_06685.isRecurrent_biasedWalkKernel_of_sub_one_le`,
  `Papers.arxiv_2207_06685.biasedCriticalParam_eq_of_isTree_isRegularOfDegree`: exact phase
  classification and $\lambda_c(\mathbb{T}_d) = d - 1$.
- `Papers.arxiv_2207_06685.greenGenFun_biasedWalkKernel_eq`,
  `Papers.arxiv_2207_06685.greenGenFunReal_biasedWalkKernel_eq`,
  `Papers.arxiv_2207_06685.greenGenFun_biasedWalkKernel_eq_of_lt`,
  `Papers.arxiv_2207_06685.greenGenFunReal_biasedWalkKernel_eq_of_lt`,
  `Papers.arxiv_2207_06685.spectralRadiusAt_biasedWalkKernel_of_le`,
  `Papers.arxiv_2207_06685.spectralRadius_biasedWalkKernel_of_le`: `\eqref{G_regular_tree}` and
  Theorem 1.1 identification of $\rho_{\mathbb{T}_d}(\lambda)$ and $R_{\mathbb{G}}(\lambda)$ for
  $\lambda \in (0, d - 1]$.
- `Papers.arxiv_2207_06685.spectralRadius_biasedWalkKernel_of_sub_one_le`,
  `Papers.arxiv_2207_06685.spectralRadius_biasedWalkKernel_critical`,
  `Papers.arxiv_2207_06685.continuousOn_spectralRadius_biasedWalkKernel`,
  `Papers.arxiv_2207_06685.hasDerivAt_rhoTree`,
  `Papers.arxiv_2207_06685.hasDerivAt_spectralRadius_biasedWalkKernel`,
  `Papers.arxiv_2207_06685.strictMonoOn_spectralRadius_biasedWalkKernel`: Remarks 1.2 and 1.3.
- `Papers.arxiv_2207_06685.rhoParamA`, `Papers.arxiv_2207_06685.rhoParamB`,
  `Papers.arxiv_2207_06685.darbouxPhi`,
  `Papers.arxiv_2207_06685.darbouxPsi`,
  `Papers.arxiv_2207_06685.greenGenFunReal_biasedWalkKernel_eq_div_param`,
  `Papers.arxiv_2207_06685.greenGenFunReal_biasedWalkKernel_eq_div_param_of_lt`,
  `Papers.arxiv_2207_06685.greenGenFunReal_biasedWalkKernel_inv_rhoTree`,
  `Papers.arxiv_2207_06685.greenGenFunReal_biasedWalkKernel_eq_darbouxPhi`,
  `Papers.arxiv_2207_06685.darbouxPsi_deriv_v_eq_zero`,
    `Papers.arxiv_2207_06685.darbouxPsi_secondDeriv_v_eq`,
  `Papers.arxiv_2207_06685.darbouxPsi_deriv_u_eq`,
  `Papers.arxiv_2207_06685.darbouxPsi_deriv_at_greenGenFunReal`: Section 2 Darboux functional
    equation
  and partial derivative identities.

## Source correspondence

Corresponds to Theorem 1.1, Remarks 1.2–1.3, and Section 2 (lines 297–411,
`\eqref{U_regular_tree}` and `\eqref{G_regular_tree}`) of
`Spectral.tex` (`arXiv:2207.06685v1`).

## Formalization Notes

- **Remark 1.3 (`Spectral.tex`, lines 239–244)**: the text swaps the factors $(d - 1 + \lambda)$ and
  $(d - 1 - \lambda)^2$ between numerator and denominator in $\rho_{\mathbb{T}_d}'(\lambda)$; the
  true derivative $\frac{\sqrt{(d - 1)/\lambda}\,(d - 1 - \lambda)}{(d - 1 + \lambda)^2}$ is
  proved in `Papers.arxiv_2207_06685.hasDerivAt_rhoTree` and
  `Papers.arxiv_2207_06685.hasDerivAt_spectralRadius_biasedWalkKernel`; strict monotonicity on
  $(0, d - 1]$ follows in `Papers.arxiv_2207_06685.strictMonoOn_spectralRadius_biasedWalkKernel`.
- Counterexamples to the uncorrected statements are isolated in
  `Papers.arxiv_2207_06685.ErrataCounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06685

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.Probability
open scoped ENNReal Topology BigOperators Asymptotics

/-! ### 1. The Regular-Tree Spectral-Radius Function `rhoTree` -/

section RhoTree

/-- Explicit regular-tree spectral-radius expression
$\rho_{\mathbb{T}_d}(\lambda) = \frac{2\sqrt{(d - 1)\lambda}}{d - 1 + \lambda}$. -/
noncomputable def rhoTree (d : ℕ) (lam : ℝ) : ℝ :=
  2 * √(((d : ℝ) - 1) * lam) / ((d : ℝ) - 1 + lam)

/-- Definitional unfolding of `Papers.arxiv_2207_06685.rhoTree`. -/
lemma rhoTree_def (d : ℕ) (lam : ℝ) :
    rhoTree d lam = 2 * √(((d : ℝ) - 1) * lam) / ((d : ℝ) - 1 + lam) := rfl

/-- Positivity of `rhoTree d lam` for `2 ≤ d` and `0 < lam`. -/
lemma rhoTree_pos {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam) :
    0 < rhoTree d lam := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [rhoTree_def]
  exact div_pos (mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hd1 hlam))) (add_pos hd1 hlam)

/-- Squared identity `(rhoTree d lam) ^ 2 = 4 * ((d - 1) * lam) / (d - 1 + lam) ^ 2`. -/
lemma rhoTree_sq {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam) :
    (rhoTree d lam) ^ 2 = 4 * (((d : ℝ) - 1) * lam) / ((d : ℝ) - 1 + lam) ^ 2 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [rhoTree_def, div_pow, mul_pow, Real.sq_sqrt (mul_pos hd1 hlam).le]
  ring

/-- At `lam = d - 1`, `rhoTree d ((d : ℝ) - 1) = 1`. -/
@[simp, grind =]
lemma rhoTree_sub_one {d : ℕ} (hd : 2 ≤ d) : rhoTree d ((d : ℝ) - 1) = 1 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [rhoTree_def, ← sq, Real.sqrt_sq hd1.le]
  field_simp [hd1.ne']
  ring

/-- Strictly away from `lam = d - 1`, `rhoTree d lam < 1`. -/
lemma rhoTree_lt_one {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (hne : lam ≠ (d : ℝ) - 1) : rhoTree d lam < 1 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have hsq : 0 < ((d : ℝ) - 1 - lam) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
  have hρ_sq : (rhoTree d lam) ^ 2 < 1 := by
    rw [rhoTree_sq hd hlam, div_lt_one (sq_pos_of_pos hden)]
    linarith
  nlinarith [rhoTree_pos hd hlam]

/-- For all `2 ≤ d` and `0 < lam`, `rhoTree d lam ≤ 1`. -/
lemma rhoTree_le_one {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam) :
    rhoTree d lam ≤ 1 := by
  by_cases h : lam = (d : ℝ) - 1
  · rw [h, rhoTree_sub_one hd]
  · exact (rhoTree_lt_one hd hlam h).le

/-- Reciprocal formula `(rhoTree d lam)⁻¹ = ((d - 1 + lam) / (2 * √((d - 1) * lam)))`. -/
lemma inv_rhoTree {d : ℕ} {lam : ℝ} :
    (rhoTree d lam)⁻¹ = ((d : ℝ) - 1 + lam) / (2 * √(((d : ℝ) - 1) * lam)) := by
  rw [rhoTree_def, inv_div]

end RhoTree

/-! ### 2. First-Return Generating Function (`\eqref{U_regular_tree}`) and Phase Classification -/

section FirstReturnAndPhase

private lemma hasSum_even_of_odd_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {a : ℕ → G} {L : G}
    (he : HasSum (fun k : ℕ ↦ a (2 * k)) L) (ho : ∀ k : ℕ, a (2 * k + 1) = 0) :
    HasSum a L := by
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1)) 0 := by
    simpa only [ho] using hasSum_zero
  simpa only [add_zero] using he.even_add_odd hodd

private lemma summable_even_of_odd_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {a : ℕ → G}
    (he : Summable (fun k : ℕ ↦ a (2 * k))) (ho : ∀ k : ℕ, a (2 * k + 1) = 0) :
    Summable a :=
  ⟨_, hasSum_even_of_odd_zero he.hasSum ho⟩

private lemma tsum_even_of_odd_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] {a : ℕ → G}
    (he : Summable (fun k : ℕ ↦ a (2 * k))) (ho : ∀ k : ℕ, a (2 * k + 1) = 0) :
    ∑' n : ℕ, a n = ∑' k : ℕ, a (2 * k) :=
  (hasSum_even_of_odd_zero he.hasSum ho).tsum_eq

private lemma complex_sqrt_ofReal_sq_mul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    Complex.sqrt (((c ^ 2 : ℝ) : ℂ) * w) = (c : ℂ) * Complex.sqrt w := by
  have hnorm : ‖((c ^ 2 : ℝ) : ℂ) * w‖ = c ^ 2 * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg c)]
  have hmul_re : (((c ^ 2 : ℝ) : ℂ) * w).re = c ^ 2 * w.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hmul_im : (((c ^ 2 : ℝ) : ℂ) * w).im = c ^ 2 * w.im := by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have him_iff : 0 ≤ c ^ 2 * w.im ↔ 0 ≤ w.im :=
    mul_nonneg_iff_of_pos_left (sq_pos_of_pos hc)
  rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite, hnorm, hmul_re, hmul_im]
  simp only [him_iff]
  have hsgn : (if 0 ≤ w.im then (1 : ℂ) else -1) =
      ((if 0 ≤ w.im then (1 : ℝ) else -1 : ℝ) : ℂ) := by
    split_ifs <;> simp
  rw [hsgn]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, mul_zero, sub_zero, Complex.I_im, zero_mul, Complex.mul_im]
    rw [show (c ^ 2 * ‖w‖ + c ^ 2 * w.re) / 2 = c ^ 2 * ((‖w‖ + w.re) / 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    ring
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      mul_zero, add_zero, Complex.I_im, mul_one, Complex.I_re, zero_add, Complex.mul_re, sub_zero]
    rw [show (c ^ 2 * ‖w‖ - c ^ 2 * w.re) / 2 = c ^ 2 * ((‖w‖ - w.re) / 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    ring

private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (√x : ℂ) := by
  apply Complex.ext
  · simp only [Complex.re_sqrt_ofReal, Complex.ofReal_re]
  · rw [Complex.sqrt_eq_real_add_ite, Complex.norm_real, Real.norm_of_nonneg hx]
    simp

private lemma firstReturnProb_biasedWalkKernel_two_mul_eq_catalan_term {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (z : ℂ) (k : ℕ) :
    (firstReturnProb (biasedWalkKernel T o lam) o (2 * (k + 1)) : ℂ) * z ^ (2 * (k + 1)) =
      (((lam / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) * z ^ 2) *
        ((catalan k : ℂ) *
          ((((((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2 : ℝ) : ℂ) * z ^ 2) ^ k)) := by
  rw [firstReturnProb_biasedWalkKernel_two_mul hTree hReg hd o hlam (Nat.succ_pos k)]
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
  have hfrac : (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) * (lam / ((d : ℝ) - 1 + lam)) =
      ((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2 := by
    rw [div_mul_div_comm, sq]
  have hreal : (catalan k : ℝ) * (((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) ^ k *
      (lam / ((d : ℝ) - 1 + lam)) ^ (k + 1) =
      (lam / ((d : ℝ) - 1 + lam)) *
        ((catalan k : ℝ) * (((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2) ^ k) := by
    rw [pow_succ', ← hfrac, mul_pow]
    ring
  rw [hreal]
  push_cast
  rw [mul_pow, ← pow_mul, show 2 * (k + 1) = 2 + 2 * k by ring, pow_add]
  ring

private lemma norm_catalan_arg_le {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    {z : ℂ} (hz : ‖z‖ ≤ (rhoTree d lam)⁻¹) :
    ‖((((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2 : ℝ) : ℂ) * z ^ 2‖ ≤ 4⁻¹ := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have hc_nn : 0 ≤ ((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2 := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_nn, norm_pow]
  have hz_sq : ‖z‖ ^ 2 ≤ ((rhoTree d lam)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hρ_sq : ((rhoTree d lam)⁻¹) ^ 2 =
      ((d : ℝ) - 1 + lam) ^ 2 / (4 * (((d : ℝ) - 1) * lam)) := by
    rw [inv_pow, rhoTree_sq hd hlam, inv_div]
  calc (((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2) * ‖z‖ ^ 2
      ≤ (((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2) * ((rhoTree d lam)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left hz_sq hc_nn
    _ = 4⁻¹ := by
        rw [hρ_sq]
        have hc_pos : 0 < ((d : ℝ) - 1) * lam := mul_pos hd1 hlam
        field_simp [hc_pos.ne', hden.ne']

/-- Absolute summability of the complex first-return generating series for `biasedWalkKernel` on
the closed disk `‖z‖ ≤ (rhoTree d lam)⁻¹`. -/
theorem summable_firstReturnGenFun_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {z : ℂ} (hz : ‖z‖ ≤ (rhoTree d lam)⁻¹) :
    Summable (fun n : ℕ ↦ (firstReturnProb (biasedWalkKernel T o lam) o n : ℂ) * z ^ n) := by
  let q : ℂ := ((((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2 : ℝ) : ℂ) * z ^ 2
  have hq : ‖q‖ ≤ 4⁻¹ := norm_catalan_arg_le hd hlam hz
  have hcat_sum : Summable (fun k : ℕ ↦ (catalan k : ℂ) * q ^ k) :=
    (summable_norm_catalan_mul_pow_le hq).of_norm
  have hshift : Summable (fun k : ℕ ↦
      (firstReturnProb (biasedWalkKernel T o lam) o (2 * (k + 1)) : ℂ) * z ^ (2 * (k + 1))) := by
    have hmul := hcat_sum.mul_left (((lam / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) * z ^ 2)
    refine hmul.congr fun k ↦ ?_
    exact (firstReturnProb_biasedWalkKernel_two_mul_eq_catalan_term hTree hReg hd o hlam z k).symm
  have heven : Summable (fun k : ℕ ↦
      (firstReturnProb (biasedWalkKernel T o lam) o (2 * k) : ℂ) * z ^ (2 * k)) := by
    rw [← summable_nat_add_iff 1]
    exact hshift
  refine summable_even_of_odd_zero heven fun k ↦ ?_
  rw [firstReturnProb_biasedWalkKernel_two_mul_add_one hTree hReg hd o hlam k]
  simp

/-- Absolute summability of the real first-return generating series for `biasedWalkKernel` on the
closed interval `|r| ≤ (rhoTree d lam)⁻¹`. -/
theorem summable_firstReturnGenFunReal_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : |r| ≤ (rhoTree d lam)⁻¹) :
    Summable (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o n * r ^ n) := by
  have hz : ‖(r : ℂ)‖ ≤ (rhoTree d lam)⁻¹ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  have hs := summable_firstReturnGenFun_biasedWalkKernel hTree hReg hd o hlam hz
  have hreal : (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o n * r ^ n) =
      fun n : ℕ ↦ Complex.re
        ((firstReturnProb (biasedWalkKernel T o lam) o n : ℂ) * (r : ℂ) ^ n) := by
    ext n
    norm_cast
  rw [hreal]
  exact Complex.reCLM.summable hs

/-- **Closed-form first-return generating function (`\eqref{U_regular_tree}`, complex form)**:
on any locally finite `d`-regular tree (`2 ≤ d`, `0 < lam`) and for `‖z‖ ≤ (rhoTree d lam)⁻¹`,
$$U_\lambda(o, o \mid z) = \frac{(d - 1 + \lambda) -
\sqrt{(d - 1 + \lambda)^2 - 4\lambda(d - 1)z^2}}{2(d - 1)}.$$ -/
theorem firstReturnGenFun_biasedWalkKernel_eq {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {z : ℂ} (hz : ‖z‖ ≤ (rhoTree d lam)⁻¹) :
    firstReturnGenFun (biasedWalkKernel T o lam) o z =
      ((((d : ℂ) - 1 + (lam : ℂ)) -
        Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
          4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2)) / (2 * ((d : ℂ) - 1))) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  let q : ℂ := ((((d : ℝ) - 1) * lam / ((d : ℝ) - 1 + lam) ^ 2 : ℝ) : ℂ) * z ^ 2
  have hq : ‖q‖ ≤ 4⁻¹ := norm_catalan_arg_le hd hlam hz
  have hcat_sum : Summable (fun k : ℕ ↦ (catalan k : ℂ) * q ^ k) :=
    (summable_norm_catalan_mul_pow_le hq).of_norm
  have hshift : Summable (fun k : ℕ ↦
      (firstReturnProb (biasedWalkKernel T o lam) o (2 * (k + 1)) : ℂ) * z ^ (2 * (k + 1))) := by
    have hmul := hcat_sum.mul_left (((lam / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) * z ^ 2)
    refine hmul.congr fun k ↦ ?_
    exact (firstReturnProb_biasedWalkKernel_two_mul_eq_catalan_term hTree hReg hd o hlam z k).symm
  have heven : Summable (fun k : ℕ ↦
      (firstReturnProb (biasedWalkKernel T o lam) o (2 * k) : ℂ) * z ^ (2 * k)) :=
    (summable_nat_add_iff 1).mp hshift
  rw [firstReturnGenFun_def, tsum_even_of_odd_zero heven (fun k ↦ by
    rw [firstReturnProb_biasedWalkKernel_two_mul_add_one hTree hReg hd o hlam k]; simp),
    heven.tsum_eq_zero_add]
  simp only [mul_zero, firstReturnProb_zero, Complex.ofReal_zero, pow_zero, mul_one,
    zero_add]
  have hseries :
      (∑' k : ℕ, (firstReturnProb (biasedWalkKernel T o lam) o (2 * (k + 1)) : ℂ) *
          z ^ (2 * (k + 1))) =
        (((lam / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) * z ^ 2) *
          ∑' k : ℕ, (catalan k : ℂ) * q ^ k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k ↦
      firstReturnProb_biasedWalkKernel_two_mul_eq_catalan_term hTree hReg hd o hlam z k
  have hcat_id := two_mul_mul_tsum_catalan_eq_complex hq
  have hsqrt_scale :
      ((d : ℂ) - 1 + (lam : ℂ)) * Complex.sqrt (1 - 4 * q) =
        Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
          4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2) := by
    have hc : (((d : ℝ) - 1 + lam : ℝ) : ℂ) = (d : ℂ) - 1 + (lam : ℂ) := by push_cast; ring
    rw [← hc, ← complex_sqrt_ofReal_sq_mul hden (1 - 4 * q)]
    congr 1
    dsimp only [q]
    push_cast
    have hden_c : ((d : ℂ) - 1 + (lam : ℂ)) ≠ 0 := by exact_mod_cast hden.ne'
    field_simp [hden_c]
  have hd1_c : (2 : ℂ) * ((d : ℂ) - 1) ≠ 0 := by exact_mod_cast (mul_pos two_pos hd1).ne'
  rw [eq_div_iff hd1_c, mul_comm, hseries]
  have hq_rel : (2 * ((d : ℂ) - 1)) * (((lam / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) * z ^ 2) =
      ((d : ℂ) - 1 + (lam : ℂ)) * (2 * q) := by
    dsimp only [q]
    push_cast
    have hden_c : ((d : ℂ) - 1 + (lam : ℂ)) ≠ 0 := by exact_mod_cast hden.ne'
    field_simp [hden_c]
  calc (2 * ((d : ℂ) - 1)) *
        ((((lam / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) * z ^ 2) * ∑' k : ℕ, (catalan k : ℂ) * q ^ k)
      = (2 * ((d : ℂ) - 1) * (((lam / ((d : ℝ) - 1 + lam) : ℝ) : ℂ) * z ^ 2)) *
          ∑' k : ℕ, (catalan k : ℂ) * q ^ k := by ring
    _ = ((d : ℂ) - 1 + (lam : ℂ)) * (2 * q * ∑' k : ℕ, (catalan k : ℂ) * q ^ k) := by
        rw [hq_rel, mul_assoc]
    _ = ((d : ℂ) - 1 + (lam : ℂ)) * (1 - Complex.sqrt (1 - 4 * q)) := by rw [hcat_id]
    _ = ((d : ℂ) - 1 + (lam : ℂ)) - ((d : ℂ) - 1 + (lam : ℂ)) * Complex.sqrt (1 - 4 * q) := by
        ring
    _ = ((d : ℂ) - 1 + (lam : ℂ)) -
          Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
            4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2) := by rw [hsqrt_scale]

private lemma disc_nonneg_of_abs_le {d : ℕ} {lam r : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (hr : |r| ≤ (rhoTree d lam)⁻¹) :
    0 ≤ ((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hr_sq : r ^ 2 ≤ ((rhoTree d lam)⁻¹) ^ 2 := by
    rw [← sq_abs r]
    exact pow_le_pow_left₀ (abs_nonneg r) hr 2
  have hρ_sq : ((rhoTree d lam)⁻¹) ^ 2 =
      ((d : ℝ) - 1 + lam) ^ 2 / (4 * (((d : ℝ) - 1) * lam)) := by
    rw [inv_pow, rhoTree_sq hd hlam, inv_div]
  have h4l : 0 < 4 * (((d : ℝ) - 1) * lam) := by positivity
  have hmul : 4 * lam * ((d : ℝ) - 1) * r ^ 2 ≤ ((d : ℝ) - 1 + lam) ^ 2 := by
    calc 4 * lam * ((d : ℝ) - 1) * r ^ 2
        = (4 * (((d : ℝ) - 1) * lam)) * r ^ 2 := by ring
      _ ≤ (4 * (((d : ℝ) - 1) * lam)) * (((d : ℝ) - 1 + lam) ^ 2 /
            (4 * (((d : ℝ) - 1) * lam))) :=
          mul_le_mul_of_nonneg_left (hρ_sq ▸ hr_sq) h4l.le
      _ = ((d : ℝ) - 1 + lam) ^ 2 := mul_div_cancel₀ _ h4l.ne'
  linarith

/-- **Real-variable closed form `\eqref{U_regular_tree}`**: for `|r| ≤ (rhoTree d lam)⁻¹`,
$$U_\lambda(o, o \mid r) = \frac{(d - 1 + \lambda) -
\sqrt{(d - 1 + \lambda)^2 - 4\lambda(d - 1)r^2}}{2(d - 1)}.$$ -/
theorem firstReturnGenFunReal_biasedWalkKernel_eq {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : |r| ≤ (rhoTree d lam)⁻¹) :
    firstReturnGenFunReal (biasedWalkKernel T o lam) o r =
      (((d : ℝ) - 1 + lam) - √(((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2)) /
        (2 * ((d : ℝ) - 1)) := by
  have hz : ‖(r : ℂ)‖ ≤ (rhoTree d lam)⁻¹ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  have hC := firstReturnGenFun_biasedWalkKernel_eq hTree hReg hd o hlam hz
  rw [firstReturnGenFun_ofReal_eq_ofReal] at hC
  have harg : ((d : ℂ) - 1 + (lam : ℂ)) ^ 2 - 4 * (lam : ℂ) * ((d : ℂ) - 1) * (r : ℂ) ^ 2 =
      ((((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, complex_sqrt_ofReal_nonneg (disc_nonneg_of_abs_le hd hlam hr)] at hC
  exact_mod_cast hC

/-- At `r = 1`, `firstReturnGenFunReal (biasedWalkKernel T o lam) o 1 = min lam (d - 1) / (d - 1)`.
-/
theorem firstReturnGenFunReal_biasedWalkKernel_one {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) :
    firstReturnGenFunReal (biasedWalkKernel T o lam) o 1 =
      min lam ((d : ℝ) - 1) / ((d : ℝ) - 1) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1_le : |(1 : ℝ)| ≤ (rhoTree d lam)⁻¹ := by
    rw [abs_one, one_le_inv₀ (rhoTree_pos hd hlam)]
    exact rhoTree_le_one hd hlam
  rw [firstReturnGenFunReal_biasedWalkKernel_eq hTree hReg hd o hlam h1_le, one_pow, mul_one,
    show ((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) = ((d : ℝ) - 1 - lam) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]
  rcases le_total lam ((d : ℝ) - 1) with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle), min_eq_left hle]
    field_simp [hd1.ne']
    ring
  · rw [abs_of_nonpos (sub_nonpos.mpr hge), min_eq_right hge]
    field_simp [hd1.ne']
    ring

/-- Return probability $\mathbb{P}_o(\tau_o^+ < \infty) = \frac{\min(\lambda, d - 1)}{d - 1}$ on
any locally finite $d$-regular tree (`2 ≤ d`, `0 < lam`). -/
theorem prob_return_biasedWalkKernel_eq {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) :
    (markovChainLaw (Measure.dirac o) (biasedWalkKernel T o lam)).real
        {ω | hittingAfter (fun k ω ↦ ω k) {o} 1 ω ≠ ⊤} =
      min lam ((d : ℝ) - 1) / ((d : ℝ) - 1) := by
  rw [← firstReturnGenFunReal_one]
  exact firstReturnGenFunReal_biasedWalkKernel_one hTree hReg hd o hlam

/-- Boundary value of `firstReturnGenFunReal` at `(rhoTree d lam)⁻¹`:
$$U_\lambda(o, o \mid \rho_{\mathbb{T}_d}(\lambda)^{-1}) = \frac{d - 1 + \lambda}{2(d - 1)}.$$ -/
theorem firstReturnGenFunReal_biasedWalkKernel_inv_rhoTree {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) :
    firstReturnGenFunReal (biasedWalkKernel T o lam) o (rhoTree d lam)⁻¹ =
      ((d : ℝ) - 1 + lam) / (2 * ((d : ℝ) - 1)) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hρ_pos : 0 < rhoTree d lam := rhoTree_pos hd hlam
  have hr : |(rhoTree d lam)⁻¹| ≤ (rhoTree d lam)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hρ_pos)]
  rw [firstReturnGenFunReal_biasedWalkKernel_eq hTree hReg hd o hlam hr, inv_pow,
    rhoTree_sq hd hlam, inv_div]
  have hc_ne : 4 * (((d : ℝ) - 1) * lam) ≠ 0 := by positivity
  have hzero : ((d : ℝ) - 1 + lam) ^ 2 -
      4 * lam * ((d : ℝ) - 1) * (((d : ℝ) - 1 + lam) ^ 2 / (4 * (((d : ℝ) - 1) * lam))) = 0 := by
    field_simp [hc_ne]
    ring
  rw [hzero, Real.sqrt_zero, sub_zero]

/-- For `0 < lam < d - 1`, `biasedWalkKernel T o lam` is transient at every vertex `x`. -/
theorem isTransient_biasedWalkKernel_of_lt_sub_one {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1) (x : V) :
    (biasedWalkKernel T o lam).IsTransient x := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hU1 : firstReturnGenFunReal (biasedWalkKernel T o lam) o 1 =
      lam / ((d : ℝ) - 1) := by
    rw [firstReturnGenFunReal_biasedWalkKernel_one hTree hReg hd o hlam, min_eq_left hlt.le]
  have hU1_lt : firstReturnGenFunReal (biasedWalkKernel T o lam) o 1 < 1 := by
    rw [hU1, div_lt_one hd1]
    exact hlt
  have hnot_rec : ¬ (biasedWalkKernel T o lam).IsRecurrent o := by
    rw [isRecurrent_iff_tsum_firstReturnProb_eq_one]
    intro heq
    rw [firstReturnGenFunReal_def] at hU1_lt
    simp only [one_pow, mul_one] at hU1_lt
    linarith
  have htrans_o : (biasedWalkKernel T o lam).IsTransient o :=
    Kernel.isTransient_iff.mpr hnot_rec
  have hcomm : (biasedWalkKernel T o lam).Communicates o x :=
    (Kernel.isIrreducible_count_iff_forall_communicates.mp
      (isIrreducible_biasedWalkKernel hTree.connected o hlam)) o x
  exact hcomm.isTransient_iff.mp htrans_o

/-- For `d - 1 ≤ lam` (including the critical boundary `lam = d - 1`), `biasedWalkKernel T o lam`
is recurrent at every vertex `x`. -/
theorem isRecurrent_biasedWalkKernel_of_sub_one_le {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hle : (d : ℝ) - 1 ≤ lam) (x : V) :
    (biasedWalkKernel T o lam).IsRecurrent x := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hlam : 0 < lam := hd1.trans_le hle
  have hrec_o : (biasedWalkKernel T o lam).IsRecurrent o := by
    rw [isRecurrent_iff_tsum_firstReturnProb_eq_one]
    have hU1 := firstReturnGenFunReal_biasedWalkKernel_one hTree hReg hd o hlam
    rw [firstReturnGenFunReal_def] at hU1
    simp only [one_pow, mul_one, min_eq_right hle, div_self hd1.ne'] at hU1
    exact hU1
  have _ : Kernel.IsIrreducible Measure.count (biasedWalkKernel T o lam) :=
    isIrreducible_biasedWalkKernel hTree.connected o hlam
  exact (Kernel.isRecurrent_iff_isRecurrent o x).mp hrec_o

/-- **Exact critical parameter $\lambda_c(\mathbb{T}_d) = d - 1$** for any locally finite
$d$-regular tree (`2 ≤ d`). -/
theorem biasedCriticalParam_eq_of_isTree_isRegularOfDegree {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V) :
    biasedCriticalParam T o = ENNReal.ofReal ((d : ℝ) - 1) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [biasedCriticalParam_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le ?_
    rintro r ⟨lam, hlam, rfl, htrans⟩
    by_contra hlt
    rw [not_le, ENNReal.ofReal_lt_ofReal_iff hlam] at hlt
    have hrec := isRecurrent_biasedWalkKernel_of_sub_one_le hTree hReg hd o hlt.le o
    exact Kernel.isTransient_iff.mp htrans hrec
  · refine le_of_forall_lt_imp_le_of_dense fun u hu ↦ ?_
    have hu_lt_top : u < ⊤ := hu.trans_le le_top
    have hu_real : u.toReal < (d : ℝ) - 1 := by
      have := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hu
      rwa [ENNReal.toReal_ofReal hd1.le] at this
    let lam : ℝ := (u.toReal + ((d : ℝ) - 1)) / 2
    have hlam0 : 0 < lam := by
      have : 0 ≤ u.toReal := ENNReal.toReal_nonneg
      dsimp only [lam]
      linarith
    have hlam_lt : lam < (d : ℝ) - 1 := by
      dsimp only [lam]
      linarith
    have hu_le_lam : u ≤ ENNReal.ofReal lam := by
      conv_lhs => rw [← ENNReal.ofReal_toReal hu_lt_top.ne]
      exact (ENNReal.ofReal_le_ofReal_iff hlam0.le).mpr (by dsimp only [lam]; linarith)
    exact hu_le_lam.trans (le_sSup ⟨lam, hlam0, rfl,
      isTransient_biasedWalkKernel_of_lt_sub_one hTree hReg hd o hlam0 hlam_lt o⟩)

end FirstReturnAndPhase

/-! ### 3. Green Function (`\eqref{G_regular_tree}`), Theorem 1.1, and Remarks 1.2–1.3 -/

section SpectralAndGreen

private lemma firstReturnGenFunReal_lt_one_of_norm_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < (rhoTree d lam)⁻¹) :
    firstReturnGenFunReal (biasedWalkKernel T o lam) o r < 1 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have habs : |r| ≤ (rhoTree d lam)⁻¹ := (abs_of_nonneg hr0).symm ▸ hr.le
  rw [firstReturnGenFunReal_biasedWalkKernel_eq hTree hReg hd o hlam habs]
  have hr_sq : r ^ 2 < ((rhoTree d lam)⁻¹) ^ 2 := pow_lt_pow_left₀ hr hr0 (by norm_num)
  have hρ_sq : ((rhoTree d lam)⁻¹) ^ 2 =
      ((d : ℝ) - 1 + lam) ^ 2 / (4 * (((d : ℝ) - 1) * lam)) := by
    rw [inv_pow, rhoTree_sq hd hlam, inv_div]
  have h4l : 0 < 4 * (((d : ℝ) - 1) * lam) := by positivity
  have hpos_disc : 0 < ((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2 := by
    have hmul : 4 * lam * ((d : ℝ) - 1) * r ^ 2 < ((d : ℝ) - 1 + lam) ^ 2 := by
      calc 4 * lam * ((d : ℝ) - 1) * r ^ 2
          = (4 * (((d : ℝ) - 1) * lam)) * r ^ 2 := by ring
        _ < (4 * (((d : ℝ) - 1) * lam)) * (((d : ℝ) - 1 + lam) ^ 2 /
              (4 * (((d : ℝ) - 1) * lam))) := mul_lt_mul_of_pos_left (hρ_sq ▸ hr_sq) h4l
        _ = ((d : ℝ) - 1 + lam) ^ 2 := mul_div_cancel₀ _ h4l.ne'
    linarith
  have hsqrt_pos : 0 < √(((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2) :=
    Real.sqrt_pos.mpr hpos_disc
  rw [div_lt_one (by positivity)]
  linarith

private lemma firstReturnGenFunReal_lt_one_of_norm_le_of_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (rhoTree d lam)⁻¹) :
    firstReturnGenFunReal (biasedWalkKernel T o lam) o r < 1 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have habs : |r| ≤ (rhoTree d lam)⁻¹ := (abs_of_nonneg hr0).symm ▸ hr
  rw [firstReturnGenFunReal_biasedWalkKernel_eq hTree hReg hd o hlam habs]
  have hsqrt_nn : 0 ≤ √(((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2) :=
    Real.sqrt_nonneg _
  rw [div_lt_one (by positivity)]
  linarith

private lemma greenGenFun_eq_of_firstReturn_lt_one {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {z : ℂ} (hz : ‖z‖ ≤ (rhoTree d lam)⁻¹)
    (hlt : firstReturnGenFunReal (biasedWalkKernel T o lam) o ‖z‖ < 1) :
    greenGenFun (biasedWalkKernel T o lam) o o z =
      (2 * ((d : ℂ) - 1)) /
        (2 * ((d : ℂ) - 1) - ((d : ℂ) - 1 + (lam : ℂ)) +
          Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
            4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2)) := by
  have hsf := summable_firstReturnGenFunReal_biasedWalkKernel hTree hReg hd o hlam
    (r := ‖z‖) (by rw [abs_norm]; exact hz)
  have hren := (greenGenFun_self_eq_inv_one_sub_firstReturnGenFun _ o hsf hlt).2
  have hU := firstReturnGenFun_biasedWalkKernel_eq hTree hReg hd o hlam hz
  rw [hren, hU]
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_c : (2 : ℂ) * ((d : ℂ) - 1) ≠ 0 := by exact_mod_cast (mul_pos two_pos hd1).ne'
  have hd1_c' : (d : ℂ) - 1 ≠ 0 := by exact_mod_cast hd1.ne'
  set w : ℂ := Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
    4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2)
  have h1sub : 1 - (((d : ℂ) - 1 + (lam : ℂ) - w) / (2 * ((d : ℂ) - 1))) =
      (2 * ((d : ℂ) - 1) - ((d : ℂ) - 1 + (lam : ℂ)) + w) / (2 * ((d : ℂ) - 1)) := by
    field_simp [hd1_c, hd1_c']
    ring
  rw [h1sub, inv_div]

private lemma greenGenFunReal_eq_of_greenGenFun_eq {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V}
    {d : ℕ} (hd : 2 ≤ d) (o : V) {lam : ℝ} (hlam : 0 < lam) {r : ℝ}
    (hr : |r| ≤ (rhoTree d lam)⁻¹)
    (hC : greenGenFun (biasedWalkKernel T o lam) o o (r : ℂ) =
      (2 * ((d : ℂ) - 1)) /
        (2 * ((d : ℂ) - 1) - ((d : ℂ) - 1 + (lam : ℂ)) +
          Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
            4 * (lam : ℂ) * ((d : ℂ) - 1) * (r : ℂ) ^ 2))) :
    greenGenFunReal (biasedWalkKernel T o lam) o o r =
      (2 * ((d : ℝ) - 1)) /
        (2 * ((d : ℝ) - 1) - ((d : ℝ) - 1 + lam) +
          √(((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2)) := by
  rw [greenGenFun_ofReal_eq_ofReal] at hC
  have harg : ((d : ℂ) - 1 + (lam : ℂ)) ^ 2 - 4 * (lam : ℂ) * ((d : ℂ) - 1) * (r : ℂ) ^ 2 =
      ((((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, complex_sqrt_ofReal_nonneg (disc_nonneg_of_abs_le hd hlam hr)] at hC
  exact_mod_cast hC

/-- Summability of the complex Green generating function for `biasedWalkKernel T o lam` when
`0 < lam ≤ d - 1` and `‖z‖ < (rhoTree d lam)⁻¹`. -/
theorem summable_greenGenFun_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1)
    {z : ℂ} (hz : ‖z‖ < (rhoTree d lam)⁻¹) :
    Summable (fun n : ℕ ↦ ((biasedWalkKernel T o lam).transProbPow n o o : ℂ) * z ^ n) := by
  have hsf := summable_firstReturnGenFunReal_biasedWalkKernel hTree hReg hd o hlam
    (r := ‖z‖) (by rw [abs_norm]; exact hz.le)
  have hlt := firstReturnGenFunReal_lt_one_of_norm_lt hTree hReg hd o hlam hle
    (norm_nonneg z) hz
  exact (greenGenFun_self_eq_inv_one_sub_firstReturnGenFun _ o hsf hlt).1

/-- **Closed-form Green function (`\eqref{G_regular_tree}`, complex form)**: for `0 < lam ≤ d - 1`
and `‖z‖ < (rhoTree d lam)⁻¹`,
$$\mathbb{G}_\lambda(o, o \mid z) = \frac{2(d - 1)}{2(d - 1) - (d - 1 + \lambda) +
\sqrt{(d - 1 + \lambda)^2 - 4\lambda(d - 1)z^2}}.$$ -/
theorem greenGenFun_biasedWalkKernel_eq {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1)
    {z : ℂ} (hz : ‖z‖ < (rhoTree d lam)⁻¹) :
    greenGenFun (biasedWalkKernel T o lam) o o z =
      (2 * ((d : ℂ) - 1)) /
        (2 * ((d : ℂ) - 1) - ((d : ℂ) - 1 + (lam : ℂ)) +
          Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
            4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2)) :=
  greenGenFun_eq_of_firstReturn_lt_one hTree hReg hd o hlam hz.le
    (firstReturnGenFunReal_lt_one_of_norm_lt hTree hReg hd o hlam hle (norm_nonneg z) hz)

/-- **Closed-form Green function on the closed disk** (`0 < lam < d - 1`, `‖z‖ ≤ (rhoTree d lam)⁻¹`,
`Spectral.tex` line 352). -/
theorem greenGenFun_biasedWalkKernel_eq_of_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1)
    {z : ℂ} (hz : ‖z‖ ≤ (rhoTree d lam)⁻¹) :
    greenGenFun (biasedWalkKernel T o lam) o o z =
      (2 * ((d : ℂ) - 1)) /
        (2 * ((d : ℂ) - 1) - ((d : ℂ) - 1 + (lam : ℂ)) +
          Complex.sqrt (((d : ℂ) - 1 + (lam : ℂ)) ^ 2 -
            4 * (lam : ℂ) * ((d : ℂ) - 1) * z ^ 2)) :=
  greenGenFun_eq_of_firstReturn_lt_one hTree hReg hd o hlam hz
    (firstReturnGenFunReal_lt_one_of_norm_le_of_lt hTree hReg hd o hlam hlt (norm_nonneg z) hz)

/-- Summability of the real Green generating function for `biasedWalkKernel T o lam` when
`0 < lam ≤ d - 1` and `|r| < (rhoTree d lam)⁻¹`. -/
theorem summable_greenGenFunReal_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1)
    {r : ℝ} (hr : |r| < (rhoTree d lam)⁻¹) :
    Summable (fun n : ℕ ↦ (biasedWalkKernel T o lam).transProbPow n o o * r ^ n) := by
  have hz : ‖(r : ℂ)‖ < (rhoTree d lam)⁻¹ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hr
  have hs := summable_greenGenFun_biasedWalkKernel hTree hReg hd o hlam hle hz
  have hreal : (fun n : ℕ ↦ (biasedWalkKernel T o lam).transProbPow n o o * r ^ n) =
      fun n : ℕ ↦ Complex.re
        (((biasedWalkKernel T o lam).transProbPow n o o : ℂ) * (r : ℂ) ^ n) := by
    ext n
    norm_cast
  rw [hreal]
  exact Complex.reCLM.summable hs

/-- **Real-variable closed form `\eqref{G_regular_tree}`**: for `0 < lam ≤ d - 1` and
`|r| < (rhoTree d lam)⁻¹`,
$$\mathbb{G}_\lambda(o, o \mid r) = \frac{2(d - 1)}{2(d - 1) - (d - 1 + \lambda) +
\sqrt{(d - 1 + \lambda)^2 - 4\lambda(d - 1)r^2}}.$$ -/
theorem greenGenFunReal_biasedWalkKernel_eq {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1)
    {r : ℝ} (hr : |r| < (rhoTree d lam)⁻¹) :
    greenGenFunReal (biasedWalkKernel T o lam) o o r =
      (2 * ((d : ℝ) - 1)) /
        (2 * ((d : ℝ) - 1) - ((d : ℝ) - 1 + lam) +
          √(((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2)) :=
  greenGenFunReal_eq_of_greenGenFun_eq hd o hlam hr.le
    (greenGenFun_biasedWalkKernel_eq hTree hReg hd o hlam hle
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hr))

/-- **Real-variable closed form on the closed interval** (`0 < lam < d - 1`,
`|r| ≤ (rhoTree d lam)⁻¹`, `Spectral.tex` line 352). -/
theorem greenGenFunReal_biasedWalkKernel_eq_of_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1)
    {r : ℝ} (hr : |r| ≤ (rhoTree d lam)⁻¹) :
    greenGenFunReal (biasedWalkKernel T o lam) o o r =
      (2 * ((d : ℝ) - 1)) /
        (2 * ((d : ℝ) - 1) - ((d : ℝ) - 1 + lam) +
          √(((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2)) :=
  greenGenFunReal_eq_of_greenGenFun_eq hd o hlam hr
    (greenGenFun_biasedWalkKernel_eq_of_lt hTree hReg hd o hlam hlt
      (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hr))

private lemma firstReturnProb_le_transProbPow {V : Type*} [MeasurableSpace V]
    [MeasurableSingletonClass V] (κ : Kernel V V) [IsMarkovKernel κ] (x : V) (n : ℕ) :
    firstReturnProb κ x n ≤ κ.transProbPow n x x := by
  cases n with
  | zero =>
    rw [firstReturnProb_zero]
    exact κ.transProbPow_nonneg 0 x x
  | succ m =>
    have hrec := transProbPow_succ_self_eq_sum_firstReturnProb κ x m
    have h1 := Finset.single_le_sum
      (f := fun k ↦ firstReturnProb κ x (k + 1) * κ.transProbPow (m - k) x x)
      (fun k _ ↦ mul_nonneg (firstReturnProb_nonneg _ _ _) (κ.transProbPow_nonneg _ _ _))
      (Finset.mem_range.mpr (Nat.lt_succ_self m))
    have hzero : κ.transProbPow (m - m) x x = 1 := by
      classical
      rw [Nat.sub_self, Kernel.transProbPow_zero]
      simp
    rw [hzero, mul_one] at h1
    exact h1.trans hrec.symm.le

/-- Divergence of the Green generating series strictly outside `(rhoTree d lam)⁻¹`: for all
`2 ≤ d`, `0 < lam`, and `(rhoTree d lam)⁻¹ < r`,
`¬ Summable (fun n ↦ (biasedWalkKernel T o lam).transProbPow n o o * r ^ n)`. -/
theorem not_summable_transProbPow_mul_pow_of_inv_rhoTree_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) {r : ℝ} (hr : (rhoTree d lam)⁻¹ < r) :
    ¬ Summable (fun n : ℕ ↦ (biasedWalkKernel T o lam).transProbPow n o o * r ^ n) := by
  intro hsum
  have hr_pos : 0 < r := (inv_pos.mpr (rhoTree_pos hd hlam)).trans hr
  have hev_p : Tendsto
      (fun n : ℕ ↦ (biasedWalkKernel T o lam).transProbPow (2 * n) o o * r ^ (2 * n))
      atTop (𝓝 0) :=
    (hsum.comp_injective (mul_right_injective₀ two_ne_zero)).tendsto_atTop_zero
  have hle : ∀ n : ℕ,
      firstReturnProb (biasedWalkKernel T o lam) o (2 * n) * r ^ (2 * n) ≤
        (biasedWalkKernel T o lam).transProbPow (2 * n) o o * r ^ (2 * n) := fun n ↦
    mul_le_mul_of_nonneg_right (firstReturnProb_le_transProbPow _ o (2 * n))
      (pow_nonneg hr_pos.le _)
  have hev_f0 : Tendsto
      (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o (2 * n) * r ^ (2 * n))
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hev_p
      (fun n ↦ mul_nonneg (firstReturnProb_nonneg _ _ _) (pow_nonneg hr_pos.le _)) hle
  have heq := (isEquivalent_firstReturnProb_biasedWalkKernel_two_mul hTree hReg hd o hlam).mul
    (Asymptotics.IsEquivalent.refl (u := fun n : ℕ ↦ r ^ (2 * n)))
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let c : ℝ := ((d : ℝ) - 1 + lam) / (4 * ((d : ℝ) - 1) * √Real.pi)
  let a : ℝ := (rhoTree d lam * r) ^ 2
  have hc_pos : 0 < c := by positivity
  have hρr : 1 < rhoTree d lam * r := by
    rw [mul_comm]
    exact (inv_lt_iff_one_lt_mul₀ (rhoTree_pos hd hlam)).mp hr
  have ha : 1 < a := one_lt_pow₀ hρr (by norm_num)
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hexp_atTop : Tendsto (fun n : ℕ ↦ c * (a ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))))
      atTop atTop := by
    have hbase := (tendsto_exp_mul_div_rpow_atTop (3 / 2 : ℝ) (Real.log a) hlog).comp
      tendsto_natCast_atTop_atTop
    have hcongr : (fun n : ℕ ↦ Real.exp (Real.log a * (n : ℝ)) / (n : ℝ) ^ (3 / 2 : ℝ)) =ᶠ[atTop]
        fun n : ℕ ↦ a ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [mul_comm (Real.log a) (n : ℝ), Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans ha),
        Real.rpow_neg hn_pos.le, div_eq_mul_inv]
    exact (hbase.congr' hcongr).const_mul_atTop hc_pos
  have heq_sim : (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o (2 * n) * r ^ (2 * n))
      ~[atTop] fun n : ℕ ↦ c * (a ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    refine heq.trans (Filter.EventuallyEq.isEquivalent (Eventually.of_forall fun n ↦ ?_))
    dsimp only [Pi.mul_apply, c, a]
    rw [← rhoTree_def, mul_pow, pow_mul]
    ring
  have h_atTop : Tendsto
      (fun n : ℕ ↦ firstReturnProb (biasedWalkKernel T o lam) o (2 * n) * r ^ (2 * n))
      atTop atTop := by
    have h1 : ∀ᶠ n : ℕ in atTop,
        (1 / 2 : ℝ) * (c * (a ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)))) ≤
          firstReturnProb (biasedWalkKernel T o lam) o (2 * n) * r ^ (2 * n) := by
      have hratio := (Asymptotics.isEquivalent_iff_tendsto_one (by
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hpow_pos : 0 < a ^ n := pow_pos (zero_lt_one.trans ha) n
        have hrpow_pos : 0 < (n : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hn_pos _
        positivity)).mp heq_sim
      have hge := hratio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
      filter_upwards [hge, eventually_ge_atTop 1] with n hgn hn
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hpos : 0 < c * (a ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by positivity
      exact (le_div_iff₀ hpos).mp hgn.le
    exact tendsto_atTop_mono' atTop h1 (hexp_atTop.const_mul_atTop (by norm_num))
  exact not_tendsto_nhds_of_tendsto_atTop h_atTop 0 hev_f0

/-- **Theorem 1.1 (`\label{thm1.1}`, directional form)**: for any locally finite `d`-regular tree
(`2 ≤ d`), any `0 < lam ≤ d - 1`, and any endpoints `x y : V`,
$$\limsup_{n \to \infty} p_\lambda^{(n)}(x, y)^{1/n} = \rho_{\mathbb{T}_d}(\lambda)
\qquad\text{and}\qquad
R_{\mathbb{G}}(\lambda) = \rho_{\mathbb{T}_d}(\lambda)^{-1}.$$ -/
theorem spectralRadiusAt_biasedWalkKernel_of_le {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1) (x y : V) :
    spectralRadiusAt (biasedWalkKernel T o lam) x y = rhoTree d lam ∧
      greenConvRadius (biasedWalkKernel T o lam) x y = ENNReal.ofReal (rhoTree d lam)⁻¹ := by
  have _ : Kernel.IsIrreducible Measure.count (biasedWalkKernel T o lam) :=
    isIrreducible_biasedWalkKernel hTree.connected o hlam
  have hR_pos : 0 < (rhoTree d lam)⁻¹ := inv_pos.mpr (rhoTree_pos hd hlam)
  have hmain := spectralRadiusAt_eq_of_forall_lt_forall_gt
    (biasedWalkKernel T o lam) o o hR_pos
    (fun r hr ↦ summable_greenGenFunReal_biasedWalkKernel hTree hReg hd o hlam hle
      (by rw [abs_of_pos hr.1]; exact hr.2))
    (fun r hr ↦ not_summable_transProbPow_mul_pow_of_inv_rhoTree_lt hTree hReg hd o hlam hr)
  rw [inv_inv] at hmain
  rw [spectralRadiusAt_eq_of_isIrreducible (biasedWalkKernel T o lam) x y o o,
    greenConvRadius_eq_of_isIrreducible (biasedWalkKernel T o lam) x y o o]
  exact hmain

/-- **Theorem 1.1 (`\label{thm1.1}`, spectral radius)**: for any locally finite `d`-regular tree
(`2 ≤ d`), `0 < lam ≤ d - 1`, and any vertex `x : V`,
$$\rho_{\mathbb{T}_d}(\lambda) = \frac{2\sqrt{(d - 1)\lambda}}{d - 1 + \lambda}.$$ -/
theorem spectralRadius_biasedWalkKernel_of_le {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1) (x : V) :
    spectralRadius (biasedWalkKernel T o lam) x = rhoTree d lam :=
  (spectralRadiusAt_biasedWalkKernel_of_le hTree hReg hd o hlam hle x x).1

/-- **Remark 1.2 (supercritical & critical spectral radius)**: for `d - 1 ≤ lam` (including the
critical parameter `lam = d - 1`), `spectralRadius (biasedWalkKernel T o lam) x = 1`. -/
theorem spectralRadius_biasedWalkKernel_of_sub_one_le {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hle : (d : ℝ) - 1 ≤ lam) (x : V) :
    spectralRadius (biasedWalkKernel T o lam) x = 1 :=
  spectralRadius_eq_one_of_isRecurrent _ x
    (isRecurrent_biasedWalkKernel_of_sub_one_le hTree hReg hd o hle x)

/-- **Remark 1.2 (value at $\lambda_c(\mathbb{T}_d)$)**: at
`lam = (biasedCriticalParam T o).toReal`, the spectral radius equals `1`. -/
theorem spectralRadius_biasedWalkKernel_critical {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o x : V) :
    spectralRadius (biasedWalkKernel T o (biasedCriticalParam T o).toReal) x = 1 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [biasedCriticalParam_eq_of_isTree_isRegularOfDegree hTree hReg hd o,
    ENNReal.toReal_ofReal hd1.le]
  exact spectralRadius_biasedWalkKernel_of_sub_one_le hTree hReg hd o le_rfl x

private lemma continuousOn_rhoTree {d : ℕ} (hd : 2 ≤ d) :
    ContinuousOn (rhoTree d) (Set.Ioi 0) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  intro lam hlam
  have hnum : ContinuousAt (fun t : ℝ ↦ 2 * √(((d : ℝ) - 1) * t)) lam :=
    continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).sqrt)
  have hden : ContinuousAt (fun t : ℝ ↦ (d : ℝ) - 1 + t) lam :=
    continuousAt_const.add continuousAt_id
  have hden_ne : (d : ℝ) - 1 + lam ≠ 0 := (add_pos hd1 hlam).ne'
  exact (hnum.div hden hden_ne).continuousWithinAt

/-- **Remark 1.2 (continuity)**: the spectral radius $\lambda \mapsto \rho_{\mathbb{T}_d}(\lambda)$
is continuous on $(0, \infty)$. -/
theorem continuousOn_spectralRadius_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o x : V) :
    ContinuousOn (fun lam : ℝ ↦ spectralRadius (biasedWalkKernel T o lam) x) (Set.Ioi 0) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let f : ℝ → ℝ := fun lam ↦ spectralRadius (biasedWalkKernel T o lam) x
  have hf_le : ∀ lam : ℝ, 0 < lam → rhoTree d lam ≤ f lam ∧ f lam ≤ 1 := fun lam hlam ↦ by
    by_cases h : lam ≤ (d : ℝ) - 1
    · have hfx := spectralRadius_biasedWalkKernel_of_le hTree hReg hd o hlam h x
      change f lam = rhoTree d lam at hfx
      rw [hfx]
      exact ⟨le_rfl, rhoTree_le_one hd hlam⟩
    · have hgt : (d : ℝ) - 1 ≤ lam := (not_le.mp h).le
      have hfx := spectralRadius_biasedWalkKernel_of_sub_one_le hTree hReg hd o hgt x
      change f lam = 1 at hfx
      rw [hfx]
      exact ⟨rhoTree_le_one hd hlam, le_rfl⟩
  intro lam hlam
  rcases lt_trichotomy lam ((d : ℝ) - 1) with hlt | rfl | hgt
  · have hnhds : Set.Ioo 0 ((d : ℝ) - 1) ∈ 𝓝 lam :=
      isOpen_Ioo.mem_nhds ⟨hlam, hlt⟩
    have hcongr : f =ᶠ[𝓝 lam] rhoTree d :=
      Filter.eventually_of_mem hnhds fun t ht ↦
        spectralRadius_biasedWalkKernel_of_le hTree hReg hd o ht.1 ht.2.le x
    have hcont : ContinuousAt (rhoTree d) lam :=
      ((continuousOn_rhoTree hd).continuousAt (isOpen_Ioi.mem_nhds hlam))
    exact (hcont.congr hcongr.symm).continuousWithinAt
  · have hcont_rho : ContinuousAt (rhoTree d) ((d : ℝ) - 1) :=
      (continuousOn_rhoTree hd).continuousAt (isOpen_Ioi.mem_nhds hd1)
    have hlim_rho : Tendsto (rhoTree d) (𝓝 ((d : ℝ) - 1)) (𝓝 1) := by
      simpa only [rhoTree_sub_one hd] using hcont_rho.tendsto
    have hev_le : ∀ᶠ t : ℝ in 𝓝 ((d : ℝ) - 1), rhoTree d t ≤ f t :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hd1) fun t ht ↦ (hf_le t ht).1
    have hev_ge : ∀ᶠ t : ℝ in 𝓝 ((d : ℝ) - 1), f t ≤ (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hd1) fun t ht ↦ (hf_le t ht).2
    have hlim : Tendsto f (𝓝 ((d : ℝ) - 1)) (𝓝 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_rho tendsto_const_nhds hev_le hev_ge
    have hfx : f ((d : ℝ) - 1) = 1 :=
      spectralRadius_biasedWalkKernel_of_sub_one_le hTree hReg hd o le_rfl x
    change Tendsto f (𝓝[Set.Ioi 0] ((d : ℝ) - 1)) (𝓝 (f ((d : ℝ) - 1)))
    rw [hfx]
    exact hlim.mono_left nhdsWithin_le_nhds
  · have hnhds : Set.Ioi ((d : ℝ) - 1) ∈ 𝓝 lam := isOpen_Ioi.mem_nhds hgt
    have hcongr : f =ᶠ[𝓝 lam] fun _ ↦ (1 : ℝ) :=
      Filter.eventually_of_mem hnhds fun t ht ↦
        spectralRadius_biasedWalkKernel_of_sub_one_le hTree hReg hd o ht.le x
    exact (continuousAt_const.congr hcongr.symm).continuousWithinAt

/-- **Repaired derivative of $\rho_{\mathbb{T}_d}(\lambda)$ (Remark 1.3)**: for `2 ≤ d` and
`0 < lam`,
$$\rho_{\mathbb{T}_d}'(\lambda) =
\frac{\sqrt{(d - 1) / \lambda}\,(d - 1 - \lambda)}{(d - 1 + \lambda)^2}.$$ -/
theorem hasDerivAt_rhoTree {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam) :
    HasDerivAt (rhoTree d)
      (√(((d : ℝ) - 1) / lam) * ((d : ℝ) - 1 - lam) / ((d : ℝ) - 1 + lam) ^ 2) lam := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have hprod_pos : 0 < ((d : ℝ) - 1) * lam := mul_pos hd1 hlam
  have harg : HasDerivAt (fun t : ℝ ↦ ((d : ℝ) - 1) * t) ((d : ℝ) - 1) lam := by
    simpa only [mul_one] using (hasDerivAt_id' lam).const_mul ((d : ℝ) - 1)
  have hnum : HasDerivAt (fun t : ℝ ↦ 2 * √(((d : ℝ) - 1) * t))
      (2 * (((d : ℝ) - 1) / (2 * √(((d : ℝ) - 1) * lam)))) lam :=
    (harg.sqrt hprod_pos.ne').const_mul 2
  have hden_d : HasDerivAt (fun t : ℝ ↦ (d : ℝ) - 1 + t) 1 lam := by
    simpa only [zero_add] using (hasDerivAt_id' lam).const_add ((d : ℝ) - 1)
  have hdiv := hnum.div hden_d hden.ne'
  change HasDerivAt (rhoTree d) _ lam at hdiv
  convert hdiv using 1
  have hsqrt_div : √(((d : ℝ) - 1) / lam) = √((d : ℝ) - 1) / √lam := Real.sqrt_div hd1.le lam
  have hsqrt_mul : √(((d : ℝ) - 1) * lam) = √((d : ℝ) - 1) * √lam := Real.sqrt_mul hd1.le lam
  have hsq1 : √((d : ℝ) - 1) ^ 2 = (d : ℝ) - 1 := Real.sq_sqrt hd1.le
  have hsq2 : √lam ^ 2 = lam := Real.sq_sqrt hlam.le
  rw [hsqrt_div, hsqrt_mul]
  have hs1_ne : √((d : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hd1).ne'
  have hs2_ne : √lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  field_simp [hs1_ne, hs2_ne, hden.ne']
  rw [hsq1, hsq2]
  ring

/-- **Remark 1.3 (repaired derivative of $\rho_{\mathbb{T}_d}$)**: on any locally finite
`d`-regular tree (`2 ≤ d`) and for `0 < lam < d - 1`,
`lam ↦ spectralRadius (biasedWalkKernel T o lam) x` has derivative
$\frac{\sqrt{(d - 1) / \lambda}\,(d - 1 - \lambda)}{(d - 1 + \lambda)^2} > 0$. -/
theorem hasDerivAt_spectralRadius_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o x : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1) :
    HasDerivAt (fun t : ℝ ↦ spectralRadius (biasedWalkKernel T o t) x)
      (√(((d : ℝ) - 1) / lam) * ((d : ℝ) - 1 - lam) / ((d : ℝ) - 1 + lam) ^ 2) lam ∧
      0 < √(((d : ℝ) - 1) / lam) * ((d : ℝ) - 1 - lam) / ((d : ℝ) - 1 + lam) ^ 2 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hnhds : Set.Ioo 0 ((d : ℝ) - 1) ∈ 𝓝 lam := isOpen_Ioo.mem_nhds ⟨hlam, hlt⟩
  have hcongr : (fun t : ℝ ↦ spectralRadius (biasedWalkKernel T o t) x) =ᶠ[𝓝 lam] rhoTree d :=
    Filter.eventually_of_mem hnhds fun t ht ↦
      spectralRadius_biasedWalkKernel_of_le hTree hReg hd o ht.1 ht.2.le x
  refine ⟨(hasDerivAt_rhoTree hd hlam).congr_of_eventuallyEq hcongr, ?_⟩
  exact div_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hd1 hlam)) (sub_pos.mpr hlt))
    (sq_pos_of_pos (add_pos hd1 hlam))

/-- **Remark 1.3 (strict monotonicity)**: on any locally finite `d`-regular tree (`2 ≤ d`),
`lam ↦ spectralRadius (biasedWalkKernel T o lam) x` is strictly increasing on `(0, d - 1]`. -/
theorem strictMonoOn_spectralRadius_biasedWalkKernel {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o x : V) :
    StrictMonoOn (fun lam : ℝ ↦ spectralRadius (biasedWalkKernel T o lam) x)
      (Set.Ioc 0 ((d : ℝ) - 1)) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hrho_mono : StrictMonoOn (rhoTree d) (Set.Ioc 0 ((d : ℝ) - 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ((d : ℝ) - 1)) ?_ ?_
    · exact (continuousOn_rhoTree hd).mono (fun _ h ↦ h.1)
    · intro lam hlam
      rw [interior_Ioc] at hlam
      rw [(hasDerivAt_rhoTree hd hlam.1).deriv]
      have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam.1
      have hnum1 : 0 < √(((d : ℝ) - 1) / lam) := Real.sqrt_pos.mpr (div_pos hd1 hlam.1)
      have hnum2 : 0 < (d : ℝ) - 1 - lam := sub_pos.mpr hlam.2
      exact div_pos (mul_pos hnum1 hnum2) (sq_pos_of_pos hden)
  intro lam₁ h₁ lam₂ h₂ hlt
  dsimp only
  rw [spectralRadius_biasedWalkKernel_of_le hTree hReg hd o h₁.1 h₁.2 x,
    spectralRadius_biasedWalkKernel_of_le hTree hReg hd o h₂.1 h₂.2 x]
  exact hrho_mono h₁ h₂ hlt

end SpectralAndGreen

/-! ### 4. Section 2 Darboux Parameterization and Partial Derivatives (`a, b, Φ, Ψ`) -/

section DarbouxAlgebra

/-- Section 2 parameter $a(\lambda) = \frac{2(d - 1)}{d - 1 + \lambda}$ (`Spectral.tex`, line 352).
-/
noncomputable def rhoParamA (d : ℕ) (lam : ℝ) : ℝ :=
  2 * ((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)

/-- Definitional unfolding of `Papers.arxiv_2207_06685.rhoParamA`. -/
lemma rhoParamA_def (d : ℕ) (lam : ℝ) :
    rhoParamA d lam = 2 * ((d : ℝ) - 1) / ((d : ℝ) - 1 + lam) := rfl

/-- Section 2 parameter $b(\lambda) = \frac{d - 1 - \lambda}{d - 1 + \lambda}$ (`Spectral.tex`,
line 352). -/
noncomputable def rhoParamB (d : ℕ) (lam : ℝ) : ℝ :=
  ((d : ℝ) - 1 - lam) / ((d : ℝ) - 1 + lam)

/-- Definitional unfolding of `Papers.arxiv_2207_06685.rhoParamB`. -/
lemma rhoParamB_def (d : ℕ) (lam : ℝ) :
    rhoParamB d lam = ((d : ℝ) - 1 - lam) / ((d : ℝ) - 1 + lam) := rfl

/-- Section 2 algebraic function $\Phi_\lambda(t)$ (`Spectral.tex`, line 366). -/
noncomputable def darbouxPhi (d : ℕ) (lam t : ℝ) : ℝ :=
  (-rhoParamA d lam * rhoParamB d lam +
    √((rhoParamA d lam) ^ 2 + (rhoTree d lam) ^ 2 * (1 - (rhoParamB d lam) ^ 2) * t ^ 2)) /
    (1 - (rhoParamB d lam) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2207_06685.darbouxPhi`. -/
lemma darbouxPhi_def (d : ℕ) (lam t : ℝ) :
    darbouxPhi d lam t =
      (-rhoParamA d lam * rhoParamB d lam +
        √((rhoParamA d lam) ^ 2 + (rhoTree d lam) ^ 2 * (1 - (rhoParamB d lam) ^ 2) * t ^ 2)) /
        (1 - (rhoParamB d lam) ^ 2) := rfl

/-- Section 2 bivariate Darboux function $\Psi(u, v) = \Phi_\lambda(u v) - v$ (`Spectral.tex`,
line 381). -/
noncomputable def darbouxPsi (d : ℕ) (lam u v : ℝ) : ℝ :=
  darbouxPhi d lam (u * v) - v

/-- Definitional unfolding of `Papers.arxiv_2207_06685.darbouxPsi`. -/
lemma darbouxPsi_def (d : ℕ) (lam u v : ℝ) :
    darbouxPsi d lam u v = darbouxPhi d lam (u * v) - v := rfl

private lemma one_sub_rhoParamB_sq {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam) :
    1 - (rhoParamB d lam) ^ 2 = (rhoTree d lam) ^ 2 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  rw [rhoParamB_def, rhoTree_sq hd hlam]
  field_simp [hden.ne']
  ring

private lemma div_param_of_greenGenFunReal_eq {d : ℕ} (hd : 2 ≤ d) {lam r : ℝ} (hlam : 0 < lam)
    (hr : |r| ≤ (rhoTree d lam)⁻¹) :
    (2 * ((d : ℝ) - 1)) /
        (2 * ((d : ℝ) - 1) - ((d : ℝ) - 1 + lam) +
          √(((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2)) =
      rhoParamA d lam / (rhoParamB d lam + √(1 - (rhoTree d lam) ^ 2 * r ^ 2)) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  rw [rhoParamA_def, rhoParamB_def]
  have hr_sq_le : (rhoTree d lam) ^ 2 * r ^ 2 ≤ 1 := by
    have hr_sq : r ^ 2 ≤ ((rhoTree d lam)⁻¹) ^ 2 := by
      rw [← sq_abs r]
      exact pow_le_pow_left₀ (abs_nonneg r) hr 2
    calc (rhoTree d lam) ^ 2 * r ^ 2
        ≤ (rhoTree d lam) ^ 2 * ((rhoTree d lam)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left hr_sq (sq_nonneg _)
      _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ (rhoTree_pos hd hlam).ne', one_pow]
  have hdisc_eq : ((d : ℝ) - 1 + lam) ^ 2 - 4 * lam * ((d : ℝ) - 1) * r ^ 2 =
      ((d : ℝ) - 1 + lam) ^ 2 * (1 - (rhoTree d lam) ^ 2 * r ^ 2) := by
    rw [rhoTree_sq hd hlam]
    field_simp [hden.ne']
  rw [hdisc_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hden.le]
  have hden_eq : 2 * ((d : ℝ) - 1) - ((d : ℝ) - 1 + lam) +
      ((d : ℝ) - 1 + lam) * √(1 - (rhoTree d lam) ^ 2 * r ^ 2) =
      ((d : ℝ) - 1 + lam) *
        (((d : ℝ) - 1 - lam) / ((d : ℝ) - 1 + lam) + √(1 - (rhoTree d lam) ^ 2 * r ^ 2)) := by
    field_simp [hden.ne']
    ring
  have hnum_eq : 2 * ((d : ℝ) - 1) =
      ((d : ℝ) - 1 + lam) * (2 * ((d : ℝ) - 1) / ((d : ℝ) - 1 + lam)) := by
    field_simp [hden.ne']
  rw [hden_eq]
  conv_lhs => rw [hnum_eq]
  rw [mul_div_mul_left _ _ hden.ne']

/-- Rewriting `\eqref{G_regular_tree}` in Section 2 parameters `rhoParamA` and `rhoParamB` for
`0 < lam ≤ d - 1` and `|r| < (rhoTree d lam)⁻¹` (`Spectral.tex`, lines 354–358). -/
theorem greenGenFunReal_biasedWalkKernel_eq_div_param {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hle : lam ≤ (d : ℝ) - 1)
    {r : ℝ} (hr : |r| < (rhoTree d lam)⁻¹) :
    greenGenFunReal (biasedWalkKernel T o lam) o o r =
      rhoParamA d lam / (rhoParamB d lam + √(1 - (rhoTree d lam) ^ 2 * r ^ 2)) :=
  (greenGenFunReal_biasedWalkKernel_eq hTree hReg hd o hlam hle hr).trans
    (div_param_of_greenGenFunReal_eq hd hlam hr.le)

/-- Parameterized `\eqref{G_regular_tree}` on the closed interval `|r| ≤ (rhoTree d lam)⁻¹`
for `0 < lam < d - 1` (`Spectral.tex`, lines 352–358). -/
theorem greenGenFunReal_biasedWalkKernel_eq_div_param_of_lt {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1)
    {r : ℝ} (hr : |r| ≤ (rhoTree d lam)⁻¹) :
    greenGenFunReal (biasedWalkKernel T o lam) o o r =
      rhoParamA d lam / (rhoParamB d lam + √(1 - (rhoTree d lam) ^ 2 * r ^ 2)) :=
  (greenGenFunReal_biasedWalkKernel_eq_of_lt hTree hReg hd o hlam hlt hr).trans
    (div_param_of_greenGenFunReal_eq hd hlam hr)

/-- Boundary value of `greenGenFunReal` at `(rhoTree d lam)⁻¹` for `0 < lam < d - 1`
(`Spectral.tex`, lines 388–410):
$$\mathbb{G}_\lambda(o, o \mid \rho_{\mathbb{T}_d}(\lambda)^{-1}) =
\frac{a(\lambda)}{b(\lambda)}.$$ -/
theorem greenGenFunReal_biasedWalkKernel_inv_rhoTree {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1) :
    greenGenFunReal (biasedWalkKernel T o lam) o o (rhoTree d lam)⁻¹ =
      rhoParamA d lam / rhoParamB d lam := by
  have hρ_pos : 0 < rhoTree d lam := rhoTree_pos hd hlam
  have hr : |(rhoTree d lam)⁻¹| ≤ (rhoTree d lam)⁻¹ := by
    rw [abs_of_pos (inv_pos.mpr hρ_pos)]
  rw [greenGenFunReal_biasedWalkKernel_eq_div_param_of_lt hTree hReg hd o hlam hlt hr,
    inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 hρ_pos.ne'), sub_self, Real.sqrt_zero, add_zero]

/-- Functional equation
$\mathbb{G}_\lambda(o, o \mid r) = \Phi_\lambda(r\,\mathbb{G}_\lambda(o, o \mid r))$
for `0 < lam < d - 1` and `|r| ≤ (rhoTree d lam)⁻¹` (`Spectral.tex`, lines 370–375). -/
theorem greenGenFunReal_biasedWalkKernel_eq_darbouxPhi {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1)
    {r : ℝ} (hr : |r| ≤ (rhoTree d lam)⁻¹) :
    greenGenFunReal (biasedWalkKernel T o lam) o o r =
      darbouxPhi d lam (r * greenGenFunReal (biasedWalkKernel T o lam) o o r) := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  set g : ℝ := greenGenFunReal (biasedWalkKernel T o lam) o o r
  set a : ℝ := rhoParamA d lam
  set b : ℝ := rhoParamB d lam
  set ρ : ℝ := rhoTree d lam
  have ha_pos : 0 < a := div_pos (mul_pos two_pos hd1) hden
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hlt) hden
  have hρ_pos : 0 < ρ := rhoTree_pos hd hlam
  have h1b : 1 - b ^ 2 = ρ ^ 2 := one_sub_rhoParamB_sq hd hlam
  have h1b_pos : 0 < 1 - b ^ 2 := h1b ▸ sq_pos_of_pos hρ_pos
  have hg_eq := greenGenFunReal_biasedWalkKernel_eq_div_param_of_lt hTree hReg hd o hlam hlt hr
  change g = a / (b + √(1 - ρ ^ 2 * r ^ 2)) at hg_eq
  have hdisc_nn : 0 ≤ 1 - ρ ^ 2 * r ^ 2 := by
    have hr_sq : r ^ 2 ≤ (ρ⁻¹) ^ 2 := by
      rw [← sq_abs r]
      exact pow_le_pow_left₀ (abs_nonneg r) hr 2
    have hmul : ρ ^ 2 * r ^ 2 ≤ 1 := by
      calc ρ ^ 2 * r ^ 2
          ≤ ρ ^ 2 * (ρ⁻¹) ^ 2 := mul_le_mul_of_nonneg_left hr_sq (sq_nonneg ρ)
        _ = 1 := by rw [← mul_pow, mul_inv_cancel₀ hρ_pos.ne', one_pow]
    linarith
  have hs_nn : 0 ≤ √(1 - ρ ^ 2 * r ^ 2) := Real.sqrt_nonneg _
  have hden_pos : 0 < b + √(1 - ρ ^ 2 * r ^ 2) := add_pos_of_pos_of_nonneg hb_pos hs_nn
  have hg_pos : 0 < g := by
    rw [hg_eq]
    exact div_pos ha_pos hden_pos
  have hmul_eq : g * (b + √(1 - ρ ^ 2 * r ^ 2)) = a := by
    rw [hg_eq, div_mul_cancel₀ _ hden_pos.ne']
  have hg_sqrt : g * √(1 - ρ ^ 2 * r ^ 2) = a - b * g := by linarith
  have hg_sq : g ^ 2 * (1 - ρ ^ 2 * r ^ 2) = (a - b * g) ^ 2 := by
    calc g ^ 2 * (1 - ρ ^ 2 * r ^ 2)
        = (g * √(1 - ρ ^ 2 * r ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hdisc_nn]
      _ = (a - b * g) ^ 2 := by rw [hg_sqrt]
  have hquad : ((1 - b ^ 2) * g + a * b) ^ 2 =
      a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * (r * g) ^ 2 := by
    linear_combination (1 - b ^ 2) * hg_sq
  have hlhs_pos : 0 ≤ (1 - b ^ 2) * g + a * b := by positivity
  have hsqrt_eq : √(a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * (r * g) ^ 2) =
      (1 - b ^ 2) * g + a * b := by
    rw [← hquad, Real.sqrt_sq hlhs_pos]
  rw [darbouxPhi_def]
  change g = (-a * b + √(a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * (r * g) ^ 2)) / (1 - b ^ 2)
  rw [hsqrt_eq]
  field_simp [h1b_pos.ne']
  ring

private lemma hasDerivAt_darbouxPhi {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (hlt : lam < (d : ℝ) - 1) (t : ℝ) :
    HasDerivAt (darbouxPhi d lam)
      ((rhoTree d lam) ^ 2 * t /
        √((rhoParamA d lam) ^ 2 + (rhoTree d lam) ^ 2 * (1 - (rhoParamB d lam) ^ 2) * t ^ 2))
      t := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  set a : ℝ := rhoParamA d lam
  set b : ℝ := rhoParamB d lam
  set ρ : ℝ := rhoTree d lam
  have ha_pos : 0 < a := div_pos (mul_pos two_pos hd1) hden
  have h1b : 1 - b ^ 2 = ρ ^ 2 := one_sub_rhoParamB_sq hd hlam
  have h1b_pos : 0 < 1 - b ^ 2 := h1b ▸ sq_pos_of_pos (rhoTree_pos hd hlam)
  have hD_pos : 0 < a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * t ^ 2 := by positivity
  have hsq_t : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hD_deriv : HasDerivAt (fun s : ℝ ↦ a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * s ^ 2)
      (ρ ^ 2 * (1 - b ^ 2) * (2 * t)) t :=
    (hsq_t.const_mul (ρ ^ 2 * (1 - b ^ 2))).const_add (a ^ 2)
  have hsqrt_deriv := (hD_deriv.sqrt hD_pos.ne').const_add (-a * b)
  have hphi_fun : (fun s : ℝ ↦ (-a * b + √(a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * s ^ 2)) / (1 - b ^ 2)) =
      darbouxPhi d lam := by
    ext s
    rw [darbouxPhi_def]
  have hdiv_deriv := hsqrt_deriv.div_const (1 - b ^ 2)
  rw [hphi_fun] at hdiv_deriv
  convert hdiv_deriv using 1
  field_simp [h1b_pos.ne', (Real.sqrt_pos.mpr hD_pos).ne']

private lemma darboux_radical_at_critical {d : ℕ} {lam : ℝ} (hd : 2 ≤ d) (hlam : 0 < lam)
    (hlt : lam < (d : ℝ) - 1) :
    √((rhoParamA d lam) ^ 2 + (rhoTree d lam) ^ 2 * (1 - (rhoParamB d lam) ^ 2) *
        ((rhoTree d lam)⁻¹ * (rhoParamA d lam / rhoParamB d lam)) ^ 2) =
      rhoParamA d lam / rhoParamB d lam := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have ha_pos : 0 < rhoParamA d lam := div_pos (mul_pos two_pos hd1) hden
  have hb_pos : 0 < rhoParamB d lam := div_pos (sub_pos.mpr hlt) hden
  have hρ_pos : 0 < rhoTree d lam := rhoTree_pos hd hlam
  have h1b : 1 - (rhoParamB d lam) ^ 2 = (rhoTree d lam) ^ 2 := one_sub_rhoParamB_sq hd hlam
  have heq : (rhoParamA d lam) ^ 2 + (rhoTree d lam) ^ 2 * (1 - (rhoParamB d lam) ^ 2) *
      ((rhoTree d lam)⁻¹ * (rhoParamA d lam / rhoParamB d lam)) ^ 2 =
      (rhoParamA d lam / rhoParamB d lam) ^ 2 := by
    rw [h1b]
    field_simp [hρ_pos.ne', hb_pos.ne']
    rw [← h1b]
    ring
  rw [heq, Real.sqrt_sq (div_pos ha_pos hb_pos).le]

/-- First partial derivative of `darbouxPsi` with respect to `v` vanishes at
`(u₀, v₀) = ((rhoTree d lam)⁻¹, rhoParamA d lam / rhoParamB d lam)` (`Spectral.tex`, lines 387–389).
-/
theorem darbouxPsi_deriv_v_eq_zero {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hlt : lam < (d : ℝ) - 1) :
    HasDerivAt (fun v : ℝ ↦ darbouxPsi d lam (rhoTree d lam)⁻¹ v) 0
      (rhoParamA d lam / rhoParamB d lam) := by
  set u₀ : ℝ := (rhoTree d lam)⁻¹
  set v₀ : ℝ := rhoParamA d lam / rhoParamB d lam
  have hlin : HasDerivAt (fun v : ℝ ↦ u₀ * v) u₀ v₀ := by
    simpa only [mul_one] using (hasDerivAt_id' v₀).const_mul u₀
  have hcomp := ((hasDerivAt_darbouxPhi hd hlam hlt (u₀ * v₀)).comp v₀ hlin).sub
    (hasDerivAt_id' v₀)
  change HasDerivAt (fun v : ℝ ↦ darbouxPsi d lam u₀ v) _ v₀ at hcomp
  convert hcomp using 1
  have hrad := darboux_radical_at_critical hd hlam hlt
  change 0 = (rhoTree d lam) ^ 2 * (u₀ * v₀) /
      √((rhoParamA d lam) ^ 2 + (rhoTree d lam) ^ 2 * (1 - (rhoParamB d lam) ^ 2) *
        (u₀ * v₀) ^ 2) * u₀ - 1
  rw [hrad]
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  have ha_ne : rhoParamA d lam ≠ 0 := (div_pos (mul_pos two_pos hd1) hden).ne'
  have hb_ne : rhoParamB d lam ≠ 0 := (div_pos (sub_pos.mpr hlt) hden).ne'
  have hρ_ne : rhoTree d lam ≠ 0 := (rhoTree_pos hd hlam).ne'
  dsimp only [u₀, v₀]
  field_simp [hρ_ne, ha_ne, hb_ne]
  ring

/-- Second partial derivative `c₁(λ)` of `darbouxPsi` with respect to `v` at
`(u₀, v₀) = ((rhoTree d lam)⁻¹, rhoParamA d lam / rhoParamB d lam)` (`Spectral.tex`, lines 393–400):
$$c_1(\lambda) = \frac{(d - 1 - \lambda)^3}{2(d - 1)(d - 1 + \lambda)^2} \neq 0.$$ -/
theorem darbouxPsi_secondDeriv_v_eq {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hlt : lam < (d : ℝ) - 1) :
    HasDerivAt (fun v : ℝ ↦ deriv (fun w : ℝ ↦ darbouxPsi d lam (rhoTree d lam)⁻¹ w) v)
      (((d : ℝ) - 1 - lam) ^ 3 / (2 * ((d : ℝ) - 1) * ((d : ℝ) - 1 + lam) ^ 2))
      (rhoParamA d lam / rhoParamB d lam) ∧
      ((d : ℝ) - 1 - lam) ^ 3 / (2 * ((d : ℝ) - 1) * ((d : ℝ) - 1 + lam) ^ 2) ≠ 0 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  set u₀ : ℝ := (rhoTree d lam)⁻¹
  set v₀ : ℝ := rhoParamA d lam / rhoParamB d lam
  set a : ℝ := rhoParamA d lam
  set b : ℝ := rhoParamB d lam
  set ρ : ℝ := rhoTree d lam
  have ha_pos : 0 < a := div_pos (mul_pos two_pos hd1) hden
  have hb_pos : 0 < b := div_pos (sub_pos.mpr hlt) hden
  have hρ_pos : 0 < ρ := rhoTree_pos hd hlam
  have h1b : 1 - b ^ 2 = ρ ^ 2 := one_sub_rhoParamB_sq hd hlam
  have hderiv_fun : (fun v : ℝ ↦ deriv (fun w : ℝ ↦ darbouxPsi d lam u₀ w) v) =
      fun v : ℝ ↦ ρ ^ 2 * u₀ ^ 2 * v / √(a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * (u₀ * v) ^ 2) - 1 := by
    ext v
    have hlin : HasDerivAt (fun w : ℝ ↦ u₀ * w) u₀ v := by
      simpa only [mul_one] using (hasDerivAt_id' v).const_mul u₀
    have hcomp := ((hasDerivAt_darbouxPhi hd hlam hlt (u₀ * v)).comp v hlin).sub
      (hasDerivAt_id' v)
    change HasDerivAt (fun w : ℝ ↦ darbouxPsi d lam u₀ w) _ v at hcomp
    rw [hcomp.deriv]
    ring
  rw [hderiv_fun]
  let D : ℝ → ℝ := fun v ↦ a ^ 2 + ρ ^ 2 * (1 - b ^ 2) * (u₀ * v) ^ 2
  have hD_pos : 0 < D v₀ := by
    dsimp only [D]
    have h1b_pos : 0 < 1 - b ^ 2 := h1b ▸ sq_pos_of_pos hρ_pos
    positivity
  have hD_deriv : HasDerivAt D (2 * ρ ^ 2 * (1 - b ^ 2) * u₀ ^ 2 * v₀) v₀ := by
    have hsq : HasDerivAt (fun v : ℝ ↦ (u₀ * v) ^ 2) (2 * (u₀ * v₀) * u₀) v₀ := by
      have hl : HasDerivAt (fun v : ℝ ↦ u₀ * v) u₀ v₀ := by
        simpa only [mul_one] using (hasDerivAt_id' v₀).const_mul u₀
      simpa [Function.comp_def] using (hasDerivAt_pow 2 (u₀ * v₀)).comp v₀ hl
    have hD' := (hsq.const_mul (ρ ^ 2 * (1 - b ^ 2))).const_add (a ^ 2)
    convert hD' using 1
    ring
  have hnum_deriv : HasDerivAt (fun v : ℝ ↦ ρ ^ 2 * u₀ ^ 2 * v) (ρ ^ 2 * u₀ ^ 2) v₀ := by
    simpa only [mul_one] using (hasDerivAt_id' v₀).const_mul (ρ ^ 2 * u₀ ^ 2)
  have hden_deriv : HasDerivAt (fun v : ℝ ↦ √(D v))
      ((2 * ρ ^ 2 * (1 - b ^ 2) * u₀ ^ 2 * v₀) / (2 * √(D v₀))) v₀ :=
    hD_deriv.sqrt hD_pos.ne'
  have hq := (hnum_deriv.div hden_deriv (Real.sqrt_pos.mpr hD_pos).ne').sub_const 1
  refine ⟨?_, div_ne_zero (pow_ne_zero 3 (sub_pos.mpr hlt).ne')
    (mul_ne_zero (mul_ne_zero two_ne_zero hd1.ne') (pow_ne_zero 2 hden.ne'))⟩
  convert hq using 1
  have hrad : √(D v₀) = a / b := darboux_radical_at_critical hd hlam hlt
  rw [hrad]
  have hρu : ρ * u₀ = 1 := mul_inv_cancel₀ hρ_pos.ne'
  have hρu_sq : ρ ^ 2 * u₀ ^ 2 = 1 := by rw [← mul_pow, hρu, one_pow]
  have hstep1 : (ρ ^ 2 * u₀ ^ 2 * (a / b) -
      ρ ^ 2 * u₀ ^ 2 * v₀ * (2 * ρ ^ 2 * (1 - b ^ 2) * u₀ ^ 2 * v₀ / (2 * (a / b)))) /
      (a / b) ^ 2 = b ^ 3 / a := by
    simp only [hρu_sq, one_mul]
    rw [show 2 * ρ ^ 2 * (1 - b ^ 2) * u₀ ^ 2 = 2 * (1 - b ^ 2) * (ρ ^ 2 * u₀ ^ 2) by ring,
      hρu_sq, mul_one]
    dsimp only [v₀]
    change (a / b - (a / b) * (2 * (1 - b ^ 2) * (a / b) / (2 * (a / b)))) / (a / b) ^ 2 =
      b ^ 3 / a
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  rw [hstep1]
  dsimp only [a, b]
  rw [rhoParamA_def, rhoParamB_def]
  have hsub_ne : (d : ℝ) - 1 - lam ≠ 0 := (sub_pos.mpr hlt).ne'
  field_simp [hd1.ne', hden.ne', hsub_ne]

/-- First partial derivative `c₂(λ)` of `darbouxPsi` with respect to `u` at
`(u₀, v₀) = ((rhoTree d lam)⁻¹, rhoParamA d lam / rhoParamB d lam)` (`Spectral.tex`, lines 403–410):
$$c_2(\lambda) = \frac{2\rho_{\mathbb{T}_d}(\lambda)(d - 1)}{d - 1 - \lambda} \neq 0.$$ -/
theorem darbouxPsi_deriv_u_eq {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hlam : 0 < lam)
    (hlt : lam < (d : ℝ) - 1) :
    HasDerivAt (fun u : ℝ ↦ darbouxPsi d lam u (rhoParamA d lam / rhoParamB d lam))
      (2 * rhoTree d lam * ((d : ℝ) - 1) / ((d : ℝ) - 1 - lam)) (rhoTree d lam)⁻¹ ∧
      2 * rhoTree d lam * ((d : ℝ) - 1) / ((d : ℝ) - 1 - lam) ≠ 0 := by
  have hd1 : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hden : 0 < (d : ℝ) - 1 + lam := add_pos hd1 hlam
  set u₀ : ℝ := (rhoTree d lam)⁻¹
  set v₀ : ℝ := rhoParamA d lam / rhoParamB d lam
  have hlin : HasDerivAt (fun u : ℝ ↦ u * v₀) v₀ u₀ := by
    simpa only [one_mul] using (hasDerivAt_id' u₀).mul_const v₀
  have hcomp := ((hasDerivAt_darbouxPhi hd hlam hlt (u₀ * v₀)).comp u₀ hlin).sub_const v₀
  change HasDerivAt (fun u : ℝ ↦ darbouxPsi d lam u v₀) _ u₀ at hcomp
  refine ⟨?_, div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (rhoTree_pos hd hlam).ne')
    hd1.ne') (sub_pos.mpr hlt).ne'⟩
  convert hcomp using 1
  have hrad := darboux_radical_at_critical hd hlam hlt
  change 2 * rhoTree d lam * ((d : ℝ) - 1) / ((d : ℝ) - 1 - lam) =
      (rhoTree d lam) ^ 2 * (u₀ * v₀) /
        √((rhoParamA d lam) ^ 2 + (rhoTree d lam) ^ 2 * (1 - (rhoParamB d lam) ^ 2) *
          (u₀ * v₀) ^ 2) * v₀
  rw [hrad]
  dsimp only [u₀, v₀]
  rw [rhoParamA_def, rhoParamB_def]
  have hsub_ne : (d : ℝ) - 1 - lam ≠ 0 := (sub_pos.mpr hlt).ne'
  field_simp [(rhoTree_pos hd hlam).ne', hd1.ne', hden.ne', hsub_ne]

/-- Darboux critical partial derivatives evaluated directly at
`((rhoTree d lam)⁻¹, greenGenFunReal (biasedWalkKernel T o lam) o o (rhoTree d lam)⁻¹)`
(`Spectral.tex`, lines 387–411). -/
theorem darbouxPsi_deriv_at_greenGenFunReal {V : Type*} [Countable V]
    [MeasurableSpace V] [MeasurableSingletonClass V] {T : SimpleGraph V} [T.LocallyFinite]
    (hTree : T.IsTree) {d : ℕ} (hReg : T.IsRegularOfDegree d) (hd : 2 ≤ d) (o : V)
    {lam : ℝ} (hlam : 0 < lam) (hlt : lam < (d : ℝ) - 1) :
    let u₀ := (rhoTree d lam)⁻¹
    let v₀ := greenGenFunReal (biasedWalkKernel T o lam) o o u₀
    HasDerivAt (fun v : ℝ ↦ darbouxPsi d lam u₀ v) 0 v₀ ∧
      HasDerivAt (fun v : ℝ ↦ deriv (fun w : ℝ ↦ darbouxPsi d lam u₀ w) v)
        (((d : ℝ) - 1 - lam) ^ 3 / (2 * ((d : ℝ) - 1) * ((d : ℝ) - 1 + lam) ^ 2)) v₀ ∧
      HasDerivAt (fun u : ℝ ↦ darbouxPsi d lam u v₀)
        (2 * rhoTree d lam * ((d : ℝ) - 1) / ((d : ℝ) - 1 - lam)) u₀ := by
  dsimp only
  rw [greenGenFunReal_biasedWalkKernel_inv_rhoTree hTree hReg hd o hlam hlt]
  exact ⟨darbouxPsi_deriv_v_eq_zero hd hlam hlt,
    (darbouxPsi_secondDeriv_v_eq hd hlam hlt).1,
    (darbouxPsi_deriv_u_eq hd hlam hlt).1⟩

end DarbouxAlgebra

end Papers.arxiv_2207_06685

end
