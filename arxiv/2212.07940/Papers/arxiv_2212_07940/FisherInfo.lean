module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beenu Thomas, V. M. Chacko, "A
   Stress-Strength Reliability Model using Exponential-Gamma(3,$\lambda$) Distribution",
   arXiv:2212.07940 (v1), https://arxiv.org/abs/2212.07940. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2212_07940.MaximumLikelihood

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Fisher Information and Bartlett Identities for $EGD(3, \lambda)$

This file formalizes the Fisher information matrix, positive definiteness, Bartlett identities,
and uniform local Lipschitz continuity of the negative second log-likelihood derivative for the
two-sample Exponential-Gamma$(3, \lambda)$ stress-strength model in Section 3 of Thomas and
Chacko (2022).

## Main declarations

- `Papers.«arxiv-2212.07940».egdFisherInfo`, `Papers.«arxiv-2212.07940».egdSampleFisherMatrix`,
  `Papers.«arxiv-2212.07940».egdAsympFisherMatrix`,
  `Papers.«arxiv-2212.07940».egdAsympCovMatrix`: single-observation Fisher information,
  finite-sample Fisher information matrix, asymptotic per-observation Fisher information matrix,
  and asymptotic covariance matrix.
- `Papers.«arxiv-2212.07940».integrable_egdNegHessTerm`,
  `Papers.«arxiv-2212.07940».egdFisherInfo_pos`,
  `Papers.«arxiv-2212.07940».continuous_egdFisherInfo_on_Ioi`: integrability, strict positivity,
  and continuity of `egdFisherInfo` on `(0, ∞)`.
- `Papers.«arxiv-2212.07940».posDef_egdSampleFisherMatrix`,
  `Papers.«arxiv-2212.07940».posDef_egdAsympFisherMatrix`,
  `Papers.«arxiv-2212.07940».posDef_egdAsympCovMatrix`,
  `Papers.«arxiv-2212.07940».egdAsympFisherMatrix_inv`: positive definiteness and explicit matrix
  inverse for the diagonal Fisher information and asymptotic covariance matrices.
- `Papers.«arxiv-2212.07940».integral_egdScoreTerm_eq_zero`,
  `Papers.«arxiv-2212.07940».integral_egdScoreTerm_sq_eq_fisherInfo`: first and second Bartlett
  identities for the $EGD(3, r)$ score function.
- `Papers.«arxiv-2212.07940».abs_egdNegHessTerm_sub_le`: uniform Lipschitz bound on
  `egdNegHessTerm` away from zero.

## Source correspondence

- `main.tex` (`arXiv:2212.07940v1`):
  - Section 3 (lines 141–148): `egdFisherInfo`, `egdSampleFisherMatrix`, `egdAsympFisherMatrix`,
    `egdAsympCovMatrix`, `egdAsympFisherMatrix_inv`.
-/

namespace Papers.arxiv_2212_07940

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped Matrix

public section

/-- Single-observation Fisher information $I_1(r) = \mathbb{E}_r[-\partial^2 \ell / \partial r^2]$
for the $EGD(3, r)$ distribution. -/
noncomputable def egdFisherInfo (r : ℝ) : ℝ :=
  ∫ x, egdNegHessTerm r x ∂egdMeasure r

lemma egdFisherInfo_def (r : ℝ) :
    egdFisherInfo r = ∫ x, egdNegHessTerm r x ∂egdMeasure r := by
  rfl

/-- Two-sample Fisher information matrix $I(\lambda_1, \lambda_2) = \mathrm{diag}(n I_1(\lambda_1),
m I_1(\lambda_2))$ for independent samples of sizes `n` and `m`. -/
noncomputable def egdSampleFisherMatrix (n m : ℕ) (l1 l2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(n : ℝ) * egdFisherInfo l1, 0; 0, (m : ℝ) * egdFisherInfo l2]

lemma egdSampleFisherMatrix_def (n m : ℕ) (l1 l2 : ℝ) :
    egdSampleFisherMatrix n m l1 l2 =
      !![(n : ℝ) * egdFisherInfo l1, 0; 0, (m : ℝ) * egdFisherInfo l2] := by
  rfl

/-- Asymptotic per-observation Fisher information matrix
$\mathrm{diag}(p I_1(\lambda_1), (1 - p) I_1(\lambda_2))$ under limiting sample proportion `p`. -/
noncomputable def egdAsympFisherMatrix (p l1 l2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p * egdFisherInfo l1, 0; 0, (1 - p) * egdFisherInfo l2]

lemma egdAsympFisherMatrix_def (p l1 l2 : ℝ) :
    egdAsympFisherMatrix p l1 l2 =
      !![p * egdFisherInfo l1, 0; 0, (1 - p) * egdFisherInfo l2] := by
  rfl

/-- Asymptotic covariance matrix $\mathrm{diag}((p I_1(\lambda_1))^{-1},
((1 - p) I_1(\lambda_2))^{-1})$ of the two-sample MLE. -/
noncomputable def egdAsympCovMatrix (p l1 l2 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(p * egdFisherInfo l1)⁻¹, 0; 0, ((1 - p) * egdFisherInfo l2)⁻¹]

lemma egdAsympCovMatrix_def (p l1 l2 : ℝ) :
    egdAsympCovMatrix p l1 l2 =
      !![(p * egdFisherInfo l1)⁻¹, 0; 0, ((1 - p) * egdFisherInfo l2)⁻¹] := by
  rfl

private lemma measurable_egdNegHessTerm (r : ℝ) : Measurable (egdNegHessTerm r) := by
  have hfun : egdNegHessTerm r =
      fun x ↦ 2 / r ^ 2 - 1 / (1 + r) ^ 2 + x ^ 4 / (4 * (1 + r / 2 * x ^ 2) ^ 2) :=
    funext (egdNegHessTerm_def r)
  rw [hfun]
  fun_prop

private lemma egdNegHessTerm_le_three_div_sq {r : ℝ} (hr : 0 < r) (x : ℝ) :
    egdNegHessTerm r x ≤ 3 / r ^ 2 := by
  rw [egdNegHessTerm_def]
  have h1 : 0 ≤ 1 / (1 + r) ^ 2 := by positivity
  have h2 : x ^ 4 / (4 * (1 + r / 2 * x ^ 2) ^ 2) ≤ 1 / r ^ 2 := by
    have hden : 0 < 4 * (1 + r / 2 * x ^ 2) ^ 2 := by positivity
    rw [div_le_div_iff₀ hden (by positivity)]
    have hsq : 0 ≤ r / 2 * x ^ 2 := by positivity
    have hexpand : (1 + r / 2 * x ^ 2) ^ 2 = 1 + r * x ^ 2 + r ^ 2 * x ^ 4 / 4 := by ring
    nlinarith [sq_nonneg x]
  have h3 : 3 / r ^ 2 = 2 / r ^ 2 + 1 / r ^ 2 := by ring
  linarith

/-- Integrability of `egdNegHessTerm r` under `egdMeasure r` for `r > 0`. -/
theorem integrable_egdNegHessTerm {r : ℝ} (hr : 0 < r) :
    Integrable (egdNegHessTerm r) (egdMeasure r) := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  refine Integrable.of_bound (measurable_egdNegHessTerm r).aestronglyMeasurable (3 / r ^ 2) ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (egdNegHessTerm_pos hr x)]
  exact egdNegHessTerm_le_three_div_sq hr x

/-- Strict positivity of the single-observation Fisher information `egdFisherInfo r` for `r > 0`. -/
theorem egdFisherInfo_pos {r : ℝ} (hr : 0 < r) : 0 < egdFisherInfo r := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  rw [egdFisherInfo_def]
  have hle : 1 / r ^ 2 ≤ ∫ x, egdNegHessTerm r x ∂egdMeasure r := by
    have hconst : ∫ _ : ℝ, (1 / r ^ 2 : ℝ) ∂egdMeasure r = 1 / r ^ 2 := by simp
    rw [← hconst]
    exact integral_mono (integrable_const _) (integrable_egdNegHessTerm hr)
      fun x ↦ (one_div_sq_lt_egdNegHessTerm hr x).le
  exact lt_of_lt_of_le (by positivity) hle

private lemma integrable_egdPDFReal_of_pos {r : ℝ} (hr : 0 < r) : Integrable (egdPDFReal r) := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have hint1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (egdMeasure r) := integrable_const (1 : ℝ)
  simpa [smul_eq_mul, mul_one] using
    (integrable_egdMeasure_iff hr (g := fun _ ↦ (1 : ℝ))).mp hint1

/-- Continuity of `egdFisherInfo` on `(0, ∞)`. -/
theorem continuous_egdFisherInfo_on_Ioi : ContinuousOn egdFisherInfo (Set.Ioi 0) := by
  intro r0 hr0
  have hr0_pos : 0 < r0 := hr0
  let a : ℝ := r0 / 2
  let b : ℝ := r0 + 1
  have ha_pos : 0 < a := by positivity
  have hab : a < b := by dsimp [a, b]; linarith
  have hnhds : Set.Ioo a b ∈ 𝓝[Set.Ioi 0] r0 :=
    mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith))
  let C : ℝ := (3 / a ^ 2) * (b ^ 3 * (1 + a) / a ^ 3)
  have hC_nonneg : 0 ≤ C := by positivity
  have h_eq : ∀ r ∈ Set.Ioi (0 : ℝ),
      egdFisherInfo r = ∫ x, egdNegHessTerm r x * egdPDFReal r x := by
    intro r hr
    rw [egdFisherInfo_def, integral_egdMeasure_eq hr]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [smul_eq_mul, mul_comm]
  have h_tendsto : Tendsto (fun r ↦ ∫ x, egdNegHessTerm r x * egdPDFReal r x)
      (𝓝[Set.Ioi 0] r0) (𝓝 (∫ x, egdNegHessTerm r0 x * egdPDFReal r0 x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ C * egdPDFReal a x) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun r ↦ ?_
      exact ((measurable_egdNegHessTerm r).mul (measurable_egdPDFReal r)).aestronglyMeasurable
    · refine Filter.eventually_of_mem hnhds fun r hr ↦ ae_of_all _ fun x ↦ ?_
      have hr_pos : 0 < r := lt_trans ha_pos hr.1
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (egdNegHessTerm_pos hr_pos x).le (egdPDFReal_nonneg hr_pos x))]
      by_cases hx : 0 ≤ x
      · have h1 : egdNegHessTerm r x ≤ 3 / a ^ 2 := by
          refine (egdNegHessTerm_le_three_div_sq hr_pos x).trans ?_
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (pow_le_pow_left₀ ha_pos.le hr.1.le 2)
        have h2 : egdPDFReal r x ≤ (b ^ 3 * (1 + a) / a ^ 3) * egdPDFReal a x := by
          rw [egdPDFReal_of_nonneg hx, egdPDFReal_of_nonneg hx]
          have hnum : r ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hr_pos.le hr.2.le 2
          have hden : 1 ≤ 1 + r := by linarith
          have hfrac : r ^ 2 / (1 + r) ≤ b ^ 2 :=
            (div_le_self (by positivity) hden).trans hnum
          have hpoly : 1 + r / 2 * x ^ 2 ≤ (b / a) * (1 + a / 2 * x ^ 2) := by
            have hba : 1 ≤ b / a := (one_le_div ha_pos).mpr hab.le
            have hr_le_b : r ≤ b := hr.2.le
            have h2' : r / 2 * x ^ 2 ≤ (b / a) * (a / 2 * x ^ 2) := by
              have hcancel : (b / a) * (a / 2 * x ^ 2) = b / 2 * x ^ 2 := by
                field_simp [ha_pos.ne']
              rw [hcancel]
              gcongr
            linarith
          have hexp : Real.exp (-(r * x)) ≤ Real.exp (-(a * x)) := by
            refine Real.exp_le_exp.mpr ?_
            nlinarith [hr.1]
          have hprod : r ^ 2 / (1 + r) * (1 + r / 2 * x ^ 2) * Real.exp (-(r * x)) ≤
              b ^ 2 * ((b / a) * (1 + a / 2 * x ^ 2)) * Real.exp (-(a * x)) := by
            have hlhs1 : 0 ≤ r ^ 2 / (1 + r) * (1 + r / 2 * x ^ 2) := by positivity
            have hrhs1 : 0 ≤ b ^ 2 * ((b / a) * (1 + a / 2 * x ^ 2)) := by positivity
            exact mul_le_mul (mul_le_mul hfrac hpoly (by positivity) (by positivity))
              hexp (Real.exp_nonneg _) hrhs1
          refine hprod.trans_eq ?_
          field_simp [ha_pos.ne', show (1 + a : ℝ) ≠ 0 by linarith]
        calc egdNegHessTerm r x * egdPDFReal r x
            ≤ (3 / a ^ 2) * ((b ^ 3 * (1 + a) / a ^ 3) * egdPDFReal a x) :=
              mul_le_mul h1 h2 (egdPDFReal_nonneg hr_pos x) (by positivity)
          _ = C * egdPDFReal a x := by dsimp [C]; ring
      · have hlt := not_le.mp hx
        simp [egdPDFReal_of_neg hlt]
    · exact (integrable_egdPDFReal_of_pos ha_pos).const_mul C
    · refine ae_of_all _ fun x ↦ ?_
      refine ContinuousAt.continuousWithinAt ?_
      by_cases hx : 0 ≤ x
      · have hfun : (fun r ↦ egdNegHessTerm r x * egdPDFReal r x) =
            (fun r ↦ (2 / r ^ 2 - 1 / (1 + r) ^ 2 + x ^ 4 / (4 * (1 + r / 2 * x ^ 2) ^ 2)) *
              (r ^ 2 / (1 + r) * (1 + r / 2 * x ^ 2) * Real.exp (-(r * x)))) := by
          ext r
          rw [egdNegHessTerm_def, egdPDFReal_of_nonneg hx]
        rw [hfun]
        have hr0_ne : r0 ≠ 0 := hr0_pos.ne'
        have hr0_sq_ne : r0 ^ 2 ≠ 0 := pow_ne_zero 2 hr0_ne
        have hr01_ne : 1 + r0 ≠ 0 := by linarith
        have hr01_sq_ne : (1 + r0) ^ 2 ≠ 0 := pow_ne_zero 2 hr01_ne
        have hq0_ne : 4 * (1 + r0 / 2 * x ^ 2) ^ 2 ≠ 0 := by positivity
        fun_prop (disch := assumption)
      · have hlt := not_le.mp hx
        have hfun : (fun r ↦ egdNegHessTerm r x * egdPDFReal r x) = fun _ ↦ (0 : ℝ) := by
          ext r; simp [egdPDFReal_of_neg hlt]
        rw [hfun]
        exact continuousAt_const
  rw [ContinuousWithinAt, h_eq r0 hr0]
  refine h_tendsto.congr' ?_
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun r hr ↦ (h_eq r hr).symm

private lemma posDef_diag_two {d0 d1 : ℝ} (hd0 : 0 < d0) (hd1 : 0 < d1) :
    (!![d0, 0; 0, d1] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · intro x hx
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two,
      Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [Fin.sum_univ_two, star_trivial, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> simp [h.1, h.2]
    rcases hne with h0 | h1
    · have h0_sq : 0 < x 0 * d0 * x 0 := by nlinarith [sq_pos_of_ne_zero h0]
      have h1_sq : 0 ≤ x 1 * d1 * x 1 := by nlinarith [sq_nonneg (x 1)]
      linarith
    · have h0_sq : 0 ≤ x 0 * d0 * x 0 := by nlinarith [sq_nonneg (x 0)]
      have h1_sq : 0 < x 1 * d1 * x 1 := by nlinarith [sq_pos_of_ne_zero h1]
      linarith

/-- Positive definiteness of the two-sample Fisher information matrix for positive sample sizes
and positive rate parameters. -/
theorem posDef_egdSampleFisherMatrix {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {l1 l2 : ℝ} (hl1 : 0 < l1) (hl2 : 0 < l2) :
    (egdSampleFisherMatrix n m l1 l2).PosDef := by
  rw [egdSampleFisherMatrix_def]
  exact posDef_diag_two (mul_pos (Nat.cast_pos.mpr hn) (egdFisherInfo_pos hl1))
    (mul_pos (Nat.cast_pos.mpr hm) (egdFisherInfo_pos hl2))

/-- Positive definiteness of the asymptotic per-observation Fisher information matrix for
`0 < p < 1` and `l1, l2 > 0`. -/
theorem posDef_egdAsympFisherMatrix {p l1 l2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hl1 : 0 < l1) (hl2 : 0 < l2) :
    (egdAsympFisherMatrix p l1 l2).PosDef := by
  rw [egdAsympFisherMatrix_def]
  exact posDef_diag_two (mul_pos hp0 (egdFisherInfo_pos hl1))
    (mul_pos (sub_pos.mpr hp1) (egdFisherInfo_pos hl2))

/-- Positive definiteness of the asymptotic covariance matrix for `0 < p < 1` and `l1, l2 > 0`. -/
theorem posDef_egdAsympCovMatrix {p l1 l2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hl1 : 0 < l1) (hl2 : 0 < l2) :
    (egdAsympCovMatrix p l1 l2).PosDef := by
  rw [egdAsympCovMatrix_def]
  exact posDef_diag_two (inv_pos.mpr (mul_pos hp0 (egdFisherInfo_pos hl1)))
    (inv_pos.mpr (mul_pos (sub_pos.mpr hp1) (egdFisherInfo_pos hl2)))

/-- Matrix product identity `egdAsympFisherMatrix p l1 l2 * egdAsympCovMatrix p l1 l2 = 1`. -/
theorem egdAsympFisherMatrix_mul_cov {p l1 l2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hl1 : 0 < l1) (hl2 : 0 < l2) :
    egdAsympFisherMatrix p l1 l2 * egdAsympCovMatrix p l1 l2 = 1 := by
  have hd1 : p * egdFisherInfo l1 ≠ 0 := (mul_pos hp0 (egdFisherInfo_pos hl1)).ne'
  have hd2 : (1 - p) * egdFisherInfo l2 ≠ 0 :=
    (mul_pos (sub_pos.mpr hp1) (egdFisherInfo_pos hl2)).ne'
  have hf1 : egdFisherInfo l1 ≠ 0 := (egdFisherInfo_pos hl1).ne'
  have hf2 : egdFisherInfo l2 ≠ 0 := (egdFisherInfo_pos hl2).ne'
  rw [egdAsympFisherMatrix_def, egdAsympCovMatrix_def]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hd1, hd2]

/-- Explicit inverse formula `(egdAsympFisherMatrix p l1 l2)⁻¹ = egdAsympCovMatrix p l1 l2`. -/
theorem egdAsympFisherMatrix_inv {p l1 l2 : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hl1 : 0 < l1) (hl2 : 0 < l2) :
    (egdAsympFisherMatrix p l1 l2)⁻¹ = egdAsympCovMatrix p l1 l2 := by
  have hmul := egdAsympFisherMatrix_mul_cov hp0 hp1 hl1 hl2
  have hcmul : egdAsympCovMatrix p l1 l2 * egdAsympFisherMatrix p l1 l2 = 1 := by
    have hd1 : p * egdFisherInfo l1 ≠ 0 := (mul_pos hp0 (egdFisherInfo_pos hl1)).ne'
    have hd2 : (1 - p) * egdFisherInfo l2 ≠ 0 :=
      (mul_pos (sub_pos.mpr hp1) (egdFisherInfo_pos hl2)).ne'
    have hf1 : egdFisherInfo l1 ≠ 0 := (egdFisherInfo_pos hl1).ne'
    have hf2 : egdFisherInfo l2 ≠ 0 := (egdFisherInfo_pos hl2).ne'
    rw [egdAsympFisherMatrix_def, egdAsympCovMatrix_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> field_simp [hd1, hd2]
  refine Matrix.mul_right_injective_of_inv (egdAsympCovMatrix p l1 l2)
    (egdAsympFisherMatrix p l1 l2) hcmul ?_
  dsimp only
  rw [Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_of_right_inverse hmul), hmul]

private lemma measurable_egdScoreTerm (r : ℝ) : Measurable (egdScoreTerm r) := by
  have hfun : egdScoreTerm r =
      fun x ↦ 2 / r - 1 / (1 + r) - x + x ^ 2 / (2 * (1 + r / 2 * x ^ 2)) :=
    funext (egdScoreTerm_def r)
  rw [hfun]
  fun_prop

private lemma abs_egdScoreTerm_le {r : ℝ} (hr : 0 < r) (x : ℝ) :
    |egdScoreTerm r x| ≤ 4 / r + |x| := by
  rw [egdScoreTerm_def]
  have h1 : |2 / r| = 2 / r := abs_of_pos (by positivity)
  have h2 : |1 / (1 + r)| ≤ 1 / r := by
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le hr (by linarith)
  have h3 : |x ^ 2 / (2 * (1 + r / 2 * x ^ 2))| ≤ 1 / r := by
    rw [abs_of_nonneg (by positivity)]
    have hden : 0 < 2 * (1 + r / 2 * x ^ 2) := by positivity
    rw [div_le_div_iff₀ hden hr]
    nlinarith [sq_nonneg x]
  have htri1 : |2 / r - 1 / (1 + r) - x + x ^ 2 / (2 * (1 + r / 2 * x ^ 2))| ≤
      |2 / r - 1 / (1 + r) - x| + |x ^ 2 / (2 * (1 + r / 2 * x ^ 2))| := abs_add_le _ _
  have htri2 : |2 / r - 1 / (1 + r) - x| ≤ |2 / r - 1 / (1 + r)| + |x| := abs_sub _ _
  have htri3 : |2 / r - 1 / (1 + r)| ≤ |2 / r| + |1 / (1 + r)| := abs_sub _ _
  have h4 : 4 / r = 2 / r + 1 / r + 1 / r := by ring
  linarith

/-- Integrability of the single-observation score `egdScoreTerm r` under `egdMeasure r`. -/
theorem integrable_egdScoreTerm {r : ℝ} (hr : 0 < r) :
    Integrable (egdScoreTerm r) (egdMeasure r) := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have hbound : Integrable (fun x : ℝ ↦ 4 / r + |x|) (egdMeasure r) :=
    (integrable_const (4 / r)).add (integrable_pow_egdMeasure hr 1 |>.norm.congr
      (ae_of_all _ fun x ↦ by simp))
  refine hbound.mono' (measurable_egdScoreTerm r).aestronglyMeasurable ?_
  exact ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using abs_egdScoreTerm_le hr x

/-- Integrability of the squared score `(egdScoreTerm r x) ^ 2` under `egdMeasure r`. -/
theorem integrable_egdScoreTerm_sq {r : ℝ} (hr : 0 < r) :
    Integrable (fun x ↦ egdScoreTerm r x ^ 2) (egdMeasure r) := by
  have : IsProbabilityMeasure (egdMeasure r) := isProbabilityMeasure_egdMeasure hr
  have hbound : Integrable (fun x : ℝ ↦ 2 * (4 / r) ^ 2 + 2 * x ^ 2) (egdMeasure r) :=
    (integrable_const (2 * (4 / r) ^ 2)).add ((integrable_pow_egdMeasure hr 2).const_mul 2)
  refine hbound.mono' ((measurable_egdScoreTerm r).pow_const 2).aestronglyMeasurable ?_
  refine ae_of_all _ fun x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
  have habs := abs_egdScoreTerm_le hr x
  have hsq1 : |egdScoreTerm r x| ^ 2 ≤ (4 / r + |x|) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : (4 / r + |x|) ^ 2 ≤ 2 * (4 / r) ^ 2 + 2 * x ^ 2 := by
    have hnonneg : 0 ≤ (4 / r - |x|) ^ 2 := sq_nonneg _
    have hsqx : |x| ^ 2 = x ^ 2 := sq_abs x
    nlinarith
  exact hsq1.trans hsq2

private lemma integral_egdMeasure_eq_expMeasure {r : ℝ} (hr : 0 < r) (g : ℝ → ℝ) :
    ∫ x, g x ∂egdMeasure r =
      ∫ x, (r / (1 + r)) * (1 + r / 2 * x ^ 2) * g x ∂expMeasure r := by
  rw [integral_egdMeasure_eq hr, TauCeti.Probability.integral_expMeasure_eq hr]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [smul_eq_mul]
  by_cases hx : 0 ≤ x
  · have hexp : exponentialPDFReal r x = r * Real.exp (-(r * x)) := by
      simp [exponentialPDFReal, hx]
    rw [egdPDFReal_of_nonneg hx, hexp]
    have hr1 : 1 + r ≠ 0 := by linarith
    field_simp [hr1]
  · have hlt := not_le.mp hx
    have hexp : exponentialPDFReal r x = 0 := by
      rw [exponentialPDFReal, gammaPDFReal, ite_eq_right_iff]
      intro h; exact absurd h hx
    rw [egdPDFReal_of_neg hlt, hexp]
    ring

/-- **First Bartlett identity**: the expected score under `egdMeasure r` vanishes for `r > 0`. -/
theorem integral_egdScoreTerm_eq_zero {r : ℝ} (hr : 0 < r) :
    ∫ x, egdScoreTerm r x ∂egdMeasure r = 0 := by
  rw [integral_egdMeasure_eq_expMeasure hr]
  let c0 : ℝ := (r / (1 + r)) * (2 / r - 1 / (1 + r))
  let c1 : ℝ := (r / (1 + r)) * (-1)
  let c2 : ℝ := (r / (1 + r)) * ((2 / r - 1 / (1 + r)) * (r / 2) + 1 / 2)
  let c3 : ℝ := (r / (1 + r)) * (-(r / 2))
  have hpoly : (fun x : ℝ ↦ (r / (1 + r)) * (1 + r / 2 * x ^ 2) * egdScoreTerm r x) =
      (fun x : ℝ ↦ c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2 + c3 * x ^ 3) := by
    ext x
    dsimp [c0, c1, c2, c3]
    rw [egdScoreTerm_def]
    have hr0 : r ≠ 0 := hr.ne'
    have hr1 : 1 + r ≠ 0 := by linarith
    have hq : 1 + r / 2 * x ^ 2 ≠ 0 := by positivity
    field_simp [hr0, hr1, hq]
    ring
  have hint0 : Integrable (fun x : ℝ ↦ c0 * x ^ 0) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 0).const_mul c0
  have hint1 : Integrable (fun x : ℝ ↦ c1 * x ^ 1) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).const_mul c1
  have hint2 : Integrable (fun x : ℝ ↦ c2 * x ^ 2) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 2).const_mul c2
  have hint3 : Integrable (fun x : ℝ ↦ c3 * x ^ 3) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 3).const_mul c3
  have hint01 : Integrable (fun x : ℝ ↦ c0 * x ^ 0 + c1 * x ^ 1) (expMeasure r) :=
    hint0.add hint1
  have hint012 : Integrable (fun x : ℝ ↦ c0 * x ^ 0 + c1 * x ^ 1 + c2 * x ^ 2) (expMeasure r) :=
    hint01.add hint2
  rw [hpoly,
    integral_add hint012 hint3,
    integral_add hint01 hint2,
    integral_add hint0 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    TauCeti.Probability.integral_pow_expMeasure hr 0,
    TauCeti.Probability.integral_pow_expMeasure hr 1,
    TauCeti.Probability.integral_pow_expMeasure hr 2,
    TauCeti.Probability.integral_pow_expMeasure hr 3]
  simp only [Nat.factorial, Nat.mul_one, Nat.cast_one, pow_zero, pow_one, div_one]
  dsimp [c0, c1, c2, c3]
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  field_simp [hr0, hr1]
  ring

/-- **Second Bartlett identity**: the second moment of the score equals the Fisher information
under `egdMeasure r` for `r > 0`. -/
theorem integral_egdScoreTerm_sq_eq_fisherInfo {r : ℝ} (hr : 0 < r) :
    ∫ x, egdScoreTerm r x ^ 2 ∂egdMeasure r = egdFisherInfo r := by
  rw [egdFisherInfo_def, ← sub_eq_zero,
    ← integral_sub (integrable_egdScoreTerm_sq hr) (integrable_egdNegHessTerm hr),
    integral_egdMeasure_eq_expMeasure hr]
  let A : ℝ := 2 / r - 1 / (1 + r)
  let B : ℝ := 2 / r ^ 2 - 1 / (1 + r) ^ 2
  let d0 : ℝ := (r / (1 + r)) * (A ^ 2 - B)
  let d1 : ℝ := (r / (1 + r)) * (-2 * A)
  let d2 : ℝ := (r / (1 + r)) * (1 + (r / 2) * (A ^ 2 - B) + A)
  let d3 : ℝ := (r / (1 + r)) * (-r * A - 1)
  let d4 : ℝ := (r / (1 + r)) * (r / 2)
  have hpoly : (fun x : ℝ ↦ (r / (1 + r)) * (1 + r / 2 * x ^ 2) *
      (egdScoreTerm r x ^ 2 - egdNegHessTerm r x)) =
      (fun x : ℝ ↦ d0 * x ^ 0 + d1 * x ^ 1 + d2 * x ^ 2 + d3 * x ^ 3 + d4 * x ^ 4) := by
    ext x
    dsimp [d0, d1, d2, d3, d4, A, B]
    rw [egdScoreTerm_def, egdNegHessTerm_def]
    have hr0 : r ≠ 0 := hr.ne'
    have hr1 : 1 + r ≠ 0 := by linarith
    have hq : 1 + r / 2 * x ^ 2 ≠ 0 := by positivity
    field_simp [hr0, hr1, hq]
    ring
  have hint0 : Integrable (fun x : ℝ ↦ d0 * x ^ 0) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 0).const_mul d0
  have hint1 : Integrable (fun x : ℝ ↦ d1 * x ^ 1) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 1).const_mul d1
  have hint2 : Integrable (fun x : ℝ ↦ d2 * x ^ 2) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 2).const_mul d2
  have hint3 : Integrable (fun x : ℝ ↦ d3 * x ^ 3) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 3).const_mul d3
  have hint4 : Integrable (fun x : ℝ ↦ d4 * x ^ 4) (expMeasure r) :=
    (TauCeti.Probability.integrable_pow_expMeasure hr 4).const_mul d4
  have hint01 : Integrable (fun x : ℝ ↦ d0 * x ^ 0 + d1 * x ^ 1) (expMeasure r) :=
    hint0.add hint1
  have hint012 : Integrable (fun x : ℝ ↦ d0 * x ^ 0 + d1 * x ^ 1 + d2 * x ^ 2) (expMeasure r) :=
    hint01.add hint2
  have hint0123 :
      Integrable (fun x : ℝ ↦ d0 * x ^ 0 + d1 * x ^ 1 + d2 * x ^ 2 + d3 * x ^ 3) (expMeasure r) :=
    hint012.add hint3
  rw [hpoly,
    integral_add hint0123 hint4,
    integral_add hint012 hint3,
    integral_add hint01 hint2,
    integral_add hint0 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    TauCeti.Probability.integral_pow_expMeasure hr 0,
    TauCeti.Probability.integral_pow_expMeasure hr 1,
    TauCeti.Probability.integral_pow_expMeasure hr 2,
    TauCeti.Probability.integral_pow_expMeasure hr 3,
    TauCeti.Probability.integral_pow_expMeasure hr 4]
  simp only [Nat.factorial, Nat.mul_one, Nat.cast_one, pow_zero, pow_one, div_one]
  dsimp [d0, d1, d2, d3, d4, A, B]
  have hr0 : r ≠ 0 := hr.ne'
  have hr1 : 1 + r ≠ 0 := by linarith
  field_simp [hr0, hr1]
  ring

private lemma hasDerivAt_egdNegHessTerm (x : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun t : ℝ ↦ egdNegHessTerm t x)
      (-(4 / r ^ 3) + 2 / (1 + r) ^ 3 - x ^ 6 / (4 * (1 + r / 2 * x ^ 2) ^ 3)) r := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hr1_ne : 1 + r ≠ 0 := by linarith
  have hq_ne : 1 + r / 2 * x ^ 2 ≠ 0 := by positivity
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 / t ^ 2) (-(4 / r ^ 3)) r := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have hinv := (hpow.inv (pow_ne_zero 2 hr_ne)).const_mul 2
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp; ring
    · field_simp [hr_ne]; norm_num
  have hd2 : HasDerivAt (fun t : ℝ ↦ 1 / (1 + t) ^ 2) (-(2 / (1 + r) ^ 3)) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 r :=
      ((hasDerivAt_const r (1 : ℝ)).fun_add (hasDerivAt_id r)).congr_deriv (by simp)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + r)) r := by
      simpa using hlin.fun_pow 2
    have hinv := hpow.inv (pow_ne_zero 2 hr1_ne)
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp; exact one_div ((1 + t) ^ 2)
    · field_simp [hr1_ne]
  have hd3 : HasDerivAt (fun t : ℝ ↦ x ^ 4 / (4 * (1 + t / 2 * x ^ 2) ^ 2))
      (-(x ^ 6 / (4 * (1 + r / 2 * x ^ 2) ^ 3))) r := by
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + t / 2 * x ^ 2) (x ^ 2 / 2) r := by
      refine ((hasDerivAt_const r (1 : ℝ)).fun_add
        (((hasDerivAt_id r).div_const 2).mul_const (x ^ 2))).congr_deriv ?_
      ring
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 + t / 2 * x ^ 2) ^ 2)
        (2 * (1 + r / 2 * x ^ 2) * (x ^ 2 / 2)) r := by
      simpa using hlin.fun_pow 2
    have hden := hpow.const_mul 4
    have hden_ne : 4 * (1 + r / 2 * x ^ 2) ^ 2 ≠ 0 := by positivity
    have hinv := (hden.inv hden_ne).const_mul (x ^ 4)
    refine hinv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
    · dsimp; ring
    · field_simp [hq_ne]
  have hcomb := (hd1.fun_sub hd2).fun_add hd3
  refine hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
  · exact egdNegHessTerm_def t x
  · ring

/-- Uniform local Lipschitz bound for `egdNegHessTerm · x` on `[r0 / 2, ∞)`. -/
theorem abs_egdNegHessTerm_sub_le {r0 r1 r2 : ℝ} (hr0 : 0 < r0) (hr1 : r0 / 2 ≤ r1)
    (hr2 : r0 / 2 ≤ r2) (x : ℝ) :
    |egdNegHessTerm r1 x - egdNegHessTerm r2 x| ≤ (64 / r0 ^ 3) * |r1 - r2| := by
  let g' : ℝ → ℝ := fun r ↦
    -(4 / r ^ 3) + 2 / (1 + r) ^ 3 - x ^ 6 / (4 * (1 + r / 2 * x ^ 2) ^ 3)
  have hbound : ∀ r ∈ Set.Ici (r0 / 2), ‖g' r‖ ≤ 64 / r0 ^ 3 := by
    intro r hr
    have hr_pos : 0 < r := lt_of_lt_of_le (by positivity) hr
    rw [Real.norm_eq_abs]
    have h1 : |-(4 / r ^ 3)| = 4 / r ^ 3 := by
      rw [abs_neg, abs_of_pos (by positivity)]
    have h2 : |2 / (1 + r) ^ 3| ≤ 2 / r ^ 3 := by
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ hr_pos.le (by linarith) 3)
    have h3 : |x ^ 6 / (4 * (1 + r / 2 * x ^ 2) ^ 3)| ≤ 2 / r ^ 3 := by
      have hx6 : 0 ≤ x ^ 6 := by
        have : x ^ 6 = (x ^ 2) ^ 3 := by ring
        rw [this]; positivity
      rw [abs_of_nonneg (by positivity)]
      have hden : 0 < 4 * (1 + r / 2 * x ^ 2) ^ 3 := by positivity
      rw [div_le_div_iff₀ hden (by positivity)]
      have hsub : r / 2 * x ^ 2 ≤ 1 + r / 2 * x ^ 2 := by linarith
      have hcub : (r / 2 * x ^ 2) ^ 3 ≤ (1 + r / 2 * x ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hsub 3
      have hcub' : (r / 2 * x ^ 2) ^ 3 = r ^ 3 * x ^ 6 / 8 := by ring
      linarith
    have htri1 : |g' r| ≤ |-(4 / r ^ 3) + 2 / (1 + r) ^ 3| +
        |x ^ 6 / (4 * (1 + r / 2 * x ^ 2) ^ 3)| := abs_sub _ _
    have htri2 : |-(4 / r ^ 3) + 2 / (1 + r) ^ 3| ≤ |-(4 / r ^ 3)| + |2 / (1 + r) ^ 3| :=
      abs_add_le _ _
    have hsum : |g' r| ≤ 8 / r ^ 3 := by
      have h8 : 8 / r ^ 3 = 4 / r ^ 3 + 2 / r ^ 3 + 2 / r ^ 3 := by ring
      linarith
    have hmono : 8 / r ^ 3 ≤ 64 / r0 ^ 3 := by
      have hcub : (r0 / 2) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hr 3
      have hle : 8 / r ^ 3 ≤ 8 / (r0 / 2) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hcub
      refine hle.trans_eq ?_
      field_simp [hr0.ne']
      ring
    exact hsum.trans hmono
  have hlip := (convex_Ici (r0 / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r hr ↦ (hasDerivAt_egdNegHessTerm x (lt_of_lt_of_le (by positivity) hr)).hasDerivWithinAt)
    hbound hr2 hr1
  simpa only [Real.norm_eq_abs] using hlip

end

end Papers.arxiv_2212_07940
