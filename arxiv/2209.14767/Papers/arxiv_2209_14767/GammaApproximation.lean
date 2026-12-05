/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Haichuan Ding, Shaodan Ma,
   Kam-Weng Tam, "Analysis of HARQ-IR over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.14767 (v1), https://arxiv.org/abs/2209.14767. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_14767.ChannelModel
public import Papers.arxiv_2209_14767.OrthogonalPolyFit
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
public import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Gamma Basis, Orthogonal Polynomial CDF Expansion, and Adaptive Degree Selection

This module formalizes the moment-matched Gamma basis distribution, orthogonal polynomial density
and CDF expansion into Gamma mixture CDFs $W_i(x)$, adaptive degree selection rule
(`\ref{eqn:N_app}`), and approximate LTAT rate-optimization objective (`\ref{eqn_op2}`) of Zheng
Shi, Haichuan Ding, Shaodan Ma, and Kam-Weng Tam, *Analysis of HARQ-IR over Time-Correlated
Rayleigh Fading Channels* (`arXiv:2209.14767v1`,
`gamma_based_approximation.tex`).

## Main declarations

* `gammaBasisPDF`, `gammaShape`, `gammaScale`, `gammaMoment`, `hasPositivePolyWeight_gammaBasisPDF`,
  `integral_id_mul_matchedGammaBasisPDF_eq`, `integral_sq_mul_matchedGammaBasisPDF_eq`:
  Gamma basis PDF $\varphi(x)$, moment-matched $(\zeta, \theta)$, moments $\nu_n$, and weight
  admissibility (`\ref{eqn_log_gamma}`–`\ref{eqn_theta}`, `\ref{eqn:deter_mom}`).
* `gammaOrthoPoly`, `gammaOrthoNormSq`, `isMonicOrthogonalOn_gammaOrthoPoly`,
  `gammaOptimalEtaSeq`, `approxMutualInfoPDF`, `integral_approxMutualInfoPDF_eq_one`,
  `gammaMixBasisCDF`, `gammaMixWeight`, `approxMutualInfoCDF`,
  `approxMutualInfoCDF_eq_sum_kappa_mul_W`, `sum_gammaMixWeight_eq_one`,
  `tendsto_approxMutualInfoCDF_atTop`, `approxMutualInfoCDF_zero`:
  orthogonal expansion of $f_{I_K^{IR}}$ and Gamma-mixture CDF expansion (`\ref{eqn:appro_pdf_exp}`–
  `\ref{eqn:appro_acmu}`).
* `gammaMseReduction`, `gammaMseReduction_one_eq_zero`, `gammaMseReduction_two_eq_zero`,
  `not_eqn_vec_b_rew1_entry_one`, `normMseReduction`, `selectedPolyDegree`,
  `selectedPolyDegree_stopping`, `approxAvgTransmissions`, `approxLTAT`, `approxIsFeasibleRate`,
  `approxOptimalLTAT`, `approxIsFeasibleRate_zero`: MSE reduction, $\Delta_1 = \Delta_2 = 0$,
  counterexample to the printed second entry of Eq. `\ref{eqn:vec_b_rew1}`, stopping criterion
  (`\ref{eqn:N_app}`), and approximate rate design (`\ref{eqn_op2}`).

## Source correspondence

`gamma_based_approximation.tex` (`arXiv:2209.14767v1`):
* `\label{eqn:relation_f_phi}`, `\label{eqn_log_gamma}`, `\label{eqn_k}`, `\label{eqn_theta}`:
  Section 1 (`gammaBasisPDF`, `gammaShape`, `gammaScale`).
* `\label{eqn:deter_mom}`, `\label{eqn_orth_coeff}`–`\label{eqn:eta_exp}`: Section 2.
* `\label{eqn:appro_pdf_exp}`–`\label{eqn:appro_acmu}`: Section 2 (`approxMutualInfoPDF`,
  `gammaMixBasisCDF`, `gammaMixWeight`, `approxMutualInfoCDF`).
* `\label{eqn:impro_orth_polys}`, `\label{eqn:N_app}`, `\label{eqn_op2}`: Section 3.

## Formalization notes

* Eq. `\ref{eqn:vec_b_rew1}` (`gamma_based_approximation.tex:316`) prints `C_{0,k}` instead of
  `C_{1,k}` in the second entry of `\mathbf{b}` (`not_eqn_vec_b_rew1_entry_one`).
* Eq. `\ref{eqn_op2}` (`gamma_based_approximation.tex:578-585`) prints `\min_{\mathcal{R}}`
  instead of `\max_{\mathcal{R}}` (`approxIsFeasibleRate`, `approxOptimalLTAT`,
  `approxIsFeasibleRate_zero`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Polynomial
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2209_14767

/-! ### 1. Gamma Basis PDF, Moment Matching, and Weight Admissibility -/

section GammaBasis

/-- Gamma basis PDF `φ(x) = x^(ζ - 1) * exp(-x / θ) / (θ^ζ * Γ(ζ))` on `x ≥ 0`. -/
def gammaBasisPDF (ζ θ x : ℝ) : ℝ :=
  ProbabilityTheory.gammaPDFReal ζ θ⁻¹ x

/-- Definitional unfolding of `gammaBasisPDF`. -/
theorem gammaBasisPDF_def (ζ θ x : ℝ) :
    gammaBasisPDF ζ θ x = ProbabilityTheory.gammaPDFReal ζ θ⁻¹ x := by rfl

/-- Closed-form expression `\ref{eqn_log_gamma}` for `gammaBasisPDF ζ θ x` on `0 ≤ x`, `0 < θ`. -/
theorem gammaBasisPDF_eq_of_nonneg {ζ θ x : ℝ} (hθ : 0 < θ) (hx : 0 ≤ x) :
    gammaBasisPDF ζ θ x =
      x ^ (ζ - 1) * Real.exp (-x / θ) / (θ ^ ζ * Real.Gamma ζ) := by
  rw [gammaBasisPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg hx, Real.inv_rpow hθ.le]
  ring_nf

/-- Nonnegativity of `gammaBasisPDF ζ θ x` for `0 < ζ` and `0 < θ`. -/
theorem gammaBasisPDF_nonneg {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (x : ℝ) :
    0 ≤ gammaBasisPDF ζ θ x :=
  ProbabilityTheory.gammaPDFReal_nonneg hζ (inv_pos.mpr hθ) x

/-- Strict positivity of `gammaBasisPDF ζ θ x` for `0 < ζ`, `0 < θ`, and `0 < x`. -/
theorem gammaBasisPDF_pos {ζ θ x : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (hx : 0 < x) :
    0 < gammaBasisPDF ζ θ x :=
  ProbabilityTheory.gammaPDFReal_pos hζ (inv_pos.mpr hθ) hx

/-- Borel measurability of `gammaBasisPDF ζ θ`. -/
@[fun_prop]
theorem measurable_gammaBasisPDF (ζ θ : ℝ) : Measurable (gammaBasisPDF ζ θ) :=
  ProbabilityTheory.measurable_gammaPDFReal ζ θ⁻¹

/-- Moment-matched Gamma shape parameter `ζ = ℳ(1)² / (ℳ(2) - ℳ(1)²)` (Eq. `\ref{eqn_k}`). -/
def gammaShape {K : ℕ} (σ lam P noise : Fin K → ℝ) : ℝ :=
  (accumMutualInfoMoment K σ lam P noise 1) ^ 2 /
    (accumMutualInfoMoment K σ lam P noise 2 - (accumMutualInfoMoment K σ lam P noise 1) ^ 2)

/-- Definitional unfolding of `gammaShape`. -/
theorem gammaShape_def {K : ℕ} (σ lam P noise : Fin K → ℝ) :
    gammaShape σ lam P noise =
      (accumMutualInfoMoment K σ lam P noise 1) ^ 2 /
        (accumMutualInfoMoment K σ lam P noise 2 -
          (accumMutualInfoMoment K σ lam P noise 1) ^ 2) := by rfl

/-- Moment-matched Gamma scale parameter `θ = (ℳ(2) - ℳ(1)²) / ℳ(1)` (Eq. `\ref{eqn_theta}`). -/
def gammaScale {K : ℕ} (σ lam P noise : Fin K → ℝ) : ℝ :=
  (accumMutualInfoMoment K σ lam P noise 2 - (accumMutualInfoMoment K σ lam P noise 1) ^ 2) /
    accumMutualInfoMoment K σ lam P noise 1

/-- Definitional unfolding of `gammaScale`. -/
theorem gammaScale_def {K : ℕ} (σ lam P noise : Fin K → ℝ) :
    gammaScale σ lam P noise =
      (accumMutualInfoMoment K σ lam P noise 2 - (accumMutualInfoMoment K σ lam P noise 1) ^ 2) /
        accumMutualInfoMoment K σ lam P noise 1 := by rfl

/-- Strict positivity of `gammaShape` for `K ≥ 1` and valid channel parameters. -/
theorem gammaShape_pos {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) : 0 < gammaShape σ lam P noise := by
  rw [gammaShape_def]
  exact div_pos (sq_pos_of_pos (accumMutualInfoMoment_pos hK hσ hlam hP hN 1))
    (accumMutualInfo_variance_pos hK hσ hlam hP hN)

/-- Strict positivity of `gammaScale` for `K ≥ 1` and valid channel parameters. -/
theorem gammaScale_pos {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k)
    (hN : ∀ k, 0 < noise k) : 0 < gammaScale σ lam P noise := by
  rw [gammaScale_def]
  exact div_pos (accumMutualInfo_variance_pos hK hσ hlam hP hN)
    (accumMutualInfoMoment_pos hK hσ hlam hP hN 1)

/-- Closed-form `n`-th raw moment `ν_n = θ^n * Γ(n + ζ) / Γ(ζ)` of `gammaBasisPDF ζ θ`
(Eq. `\ref{eqn:deter_mom}`). -/
def gammaMoment (ζ θ : ℝ) (n : ℕ) : ℝ :=
  θ ^ n * Real.Gamma ((n : ℝ) + ζ) / Real.Gamma ζ

/-- Definitional unfolding of `gammaMoment`. -/
theorem gammaMoment_def (ζ θ : ℝ) (n : ℕ) :
    gammaMoment ζ θ n = θ ^ n * Real.Gamma ((n : ℝ) + ζ) / Real.Gamma ζ := by rfl

/-- Normalization `gammaMoment ζ θ 0 = 1` when `0 < ζ`. -/
@[simp, grind =]
theorem gammaMoment_zero {ζ : ℝ} (hζ : 0 < ζ) (θ : ℝ) : gammaMoment ζ θ 0 = 1 := by
  rw [gammaMoment_def, pow_zero, Nat.cast_zero, zero_add, one_mul,
    div_self (Real.Gamma_pos_of_pos hζ).ne']

/-- First Gamma moment `gammaMoment ζ θ 1 = ζ * θ` when `0 < ζ`. -/
theorem gammaMoment_one {ζ : ℝ} (hζ : 0 < ζ) (θ : ℝ) : gammaMoment ζ θ 1 = ζ * θ := by
  rw [gammaMoment_def, pow_one, Nat.cast_one, add_comm 1 ζ, Real.Gamma_add_one hζ.ne']
  field_simp [(Real.Gamma_pos_of_pos hζ).ne']

/-- Second Gamma moment `gammaMoment ζ θ 2 = ζ * (ζ + 1) * θ ^ 2` when `0 < ζ`. -/
theorem gammaMoment_two {ζ : ℝ} (hζ : 0 < ζ) (θ : ℝ) :
    gammaMoment ζ θ 2 = ζ * (ζ + 1) * θ ^ 2 := by
  rw [gammaMoment_def, show ((2 : ℕ) : ℝ) + ζ = (ζ + 1) + 1 by norm_num; ring,
    Real.Gamma_add_one (by linarith), Real.Gamma_add_one hζ.ne']
  field_simp [(Real.Gamma_pos_of_pos hζ).ne']

/-- Monomial moment integrability on `Set.Ioi 0` for `gammaBasisPDF ζ θ`. -/
theorem integrableOn_pow_mul_gammaBasisPDF {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * gammaBasisPDF ζ θ x) (Set.Ioi 0) := by
  have hint := (TauCeti.Probability.integrable_pow_gammaMeasure hζ (inv_pos.mpr hθ) n)
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hζ (inv_pos.mpr hθ)]
    at hint
  refine hint.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [smul_eq_mul, gammaBasisPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
  ring

/-- Evaluation of `∫ x in Set.Ioi 0, x ^ n * gammaBasisPDF ζ θ x` (Eq. `\ref{eqn:deter_mom}`). -/
theorem integral_pow_mul_gammaBasisPDF_eq {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (n : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ n * gammaBasisPDF ζ θ x = gammaMoment ζ θ n := by
  have h := TauCeti.Probability.integral_pow_gammaMeasure hζ (inv_pos.mpr hθ) n
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hζ (inv_pos.mpr hθ)] at h
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), x ^ n * gammaBasisPDF ζ θ x =
      ∫ x in Set.Ioi (0 : ℝ),
        ((θ⁻¹) ^ ζ / Real.Gamma ζ * x ^ (ζ - 1) * Real.exp (-(θ⁻¹ * x))) • x ^ n :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [smul_eq_mul, gammaBasisPDF_def, TauCeti.Probability.gammaPDFReal_of_nonneg hx.le]
      ring
  rw [hcongr, h, gammaMoment_def, inv_pow, div_eq_mul_inv, mul_inv, inv_inv, add_comm (n : ℝ) ζ]
  ring

/-- Every `gammaBasisPDF ζ θ` with `0 < ζ` and `0 < θ` satisfies `HasPositivePolyWeight`. -/
theorem hasPositivePolyWeight_gammaBasisPDF {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) :
    HasPositivePolyWeight (gammaBasisPDF ζ θ) := by
  rw [hasPositivePolyWeight_iff]
  refine ⟨gammaBasisPDF_nonneg hζ hθ, ?_, integrableOn_pow_mul_gammaBasisPDF hζ hθ, fun Q hQ ↦ ?_⟩
  · simpa [gammaMoment_zero hζ] using integral_pow_mul_gammaBasisPDF_eq hζ hθ 0
  · let f : ℝ → ℝ := fun x ↦ (Q.eval x) ^ 2 * gammaBasisPDF ζ θ x
    have hf_int : IntegrableOn f (Set.Ioi 0) := by
      rw [show f = fun x ↦ ∑ k ∈ Finset.range ((Q ^ 2).natDegree + 1),
          (Q ^ 2).coeff k * (x ^ k * gammaBasisPDF ζ θ x) by
        ext x; dsimp only [f]
        rw [← eval_pow, (Q ^ 2).eval_eq_sum_range, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
        (integrableOn_pow_mul_gammaBasisPDF hζ hθ k).const_mul _
    have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] f :=
      ae_of_all _ fun x ↦ mul_nonneg (sq_nonneg _) (gammaBasisPDF_nonneg hζ hθ x)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hf_nn hf_int]
    have hsub : Set.Ioi (0 : ℝ) \ (Q.roots.toFinset : Set ℝ) ⊆
        Function.support f ∩ Set.Ioi (0 : ℝ) := fun x ⟨hx0, hxR⟩ ↦ by
      have hQx : Q.eval x ≠ 0 := fun hev ↦ hxR (by simp [Multiset.mem_toFinset, mem_roots hQ, hev])
      exact ⟨(mul_pos (sq_pos_of_ne_zero hQx) (gammaBasisPDF_pos hζ hθ hx0)).ne', hx0⟩
    have htop : volume (Set.Ioi (0 : ℝ) \ (Q.roots.toFinset : Set ℝ)) = ⊤ := by
      rw [measure_sdiff_null (Q.roots.toFinset.finite_toSet.measure_zero _), Real.volume_Ioi]
    exact lt_of_lt_of_le (by rw [htop]; exact ENNReal.zero_lt_top) (measure_mono hsub)

/-- First-moment matching identity `\int_0^∞ x φ(x) dx = ℳ(1)`
(Eqs. `\ref{eqn_k}`–`\ref{eqn_theta}`). -/
theorem integral_id_mul_matchedGammaBasisPDF_eq {K : ℕ} (hK : 0 < K)
    {σ lam P noise : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1)
    (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    ∫ x in Set.Ioi (0 : ℝ),
        x * gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x =
      accumMutualInfoMoment K σ lam P noise 1 := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  have h1 := integral_pow_mul_gammaBasisPDF_eq hζ hθ 1
  simp only [pow_one, gammaMoment_one hζ] at h1
  rw [h1, gammaShape_def, gammaScale_def]
  have hm1 := (accumMutualInfoMoment_pos hK hσ hlam hP hN 1).ne'
  have hvar := (accumMutualInfo_variance_pos hK hσ hlam hP hN).ne'
  field_simp [hm1, hvar]

/-- Second-moment matching identity `\int_0^∞ x² φ(x) dx = ℳ(2)`
(Eqs. `\ref{eqn_k}`–`\ref{eqn_theta}`). -/
theorem integral_sq_mul_matchedGammaBasisPDF_eq {K : ℕ} (hK : 0 < K)
    {σ lam P noise : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1)
    (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    ∫ x in Set.Ioi (0 : ℝ),
        x ^ 2 * gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x =
      accumMutualInfoMoment K σ lam P noise 2 := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  have h2 := integral_pow_mul_gammaBasisPDF_eq hζ hθ 2
  rw [h2, gammaMoment_two hζ, gammaShape_def, gammaScale_def]
  have hm1 := (accumMutualInfoMoment_pos hK hσ hlam hP hN 1).ne'
  have hvar := (accumMutualInfo_variance_pos hK hσ hlam hP hN).ne'
  field_simp [hm1, hvar]
  ring

end GammaBasis

/-! ### 2. Gamma Orthogonal Polynomials and Mixture CDF Expansion -/

section OrthogonalExpansion

/-- Monic orthogonal polynomials `P_n` on `(0, ∞)` with respect to `gammaBasisPDF ζ θ`. -/
def gammaOrthoPoly (ζ θ : ℝ) : ℕ → ℝ[X] :=
  Polynomial.gramSchmidtMonicPoly (Set.Ioi 0) (gammaBasisPDF ζ θ)

/-- Definitional unfolding of `gammaOrthoPoly`. -/
theorem gammaOrthoPoly_def (ζ θ : ℝ) :
    gammaOrthoPoly ζ θ = Polynomial.gramSchmidtMonicPoly (Set.Ioi 0) (gammaBasisPDF ζ θ) := by rfl

/-- Squared norms `D_n = ∫_0^∞ P_n(x)² φ(x) dx` of `gammaOrthoPoly ζ θ`. -/
def gammaOrthoNormSq (ζ θ : ℝ) : ℕ → ℝ :=
  Polynomial.gramSchmidtNormSq (Set.Ioi 0) (gammaBasisPDF ζ θ)

/-- Definitional unfolding of `gammaOrthoNormSq`. -/
theorem gammaOrthoNormSq_def (ζ θ : ℝ) :
    gammaOrthoNormSq ζ θ = Polynomial.gramSchmidtNormSq (Set.Ioi 0) (gammaBasisPDF ζ θ) := by rfl

/-- `gammaOrthoPoly ζ θ` and `gammaOrthoNormSq ζ θ` form a monic orthogonal polynomial system on
`(0, ∞)` whenever `0 < ζ` and `0 < θ`. -/
theorem isMonicOrthogonalOn_gammaOrthoPoly {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) :
    Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) (gammaBasisPDF ζ θ)
      (gammaOrthoPoly ζ θ) (gammaOrthoNormSq ζ θ) :=
  let hφ := hasPositivePolyWeight_gammaBasisPDF hζ hθ
  Polynomial.isMonicOrthogonalOn_gramSchmidt (Set.Ioi 0) (gammaBasisPDF ζ θ)
    hφ.integrableOn_pow_mul (fun _ hQ ↦ hφ.integral_sq_mul_pos hQ)

/-- Degree-zero Gamma orthogonal polynomial `P_0 = 1`. -/
@[simp, grind =]
theorem gammaOrthoPoly_zero (ζ θ : ℝ) : gammaOrthoPoly ζ θ 0 = 1 :=
  Polynomial.gramSchmidtMonicPoly_zero (Set.Ioi 0) (gammaBasisPDF ζ θ)

/-- Each `gammaOrthoPoly ζ θ n` is monic. -/
theorem gammaOrthoPoly_monic (ζ θ : ℝ) (n : ℕ) : (gammaOrthoPoly ζ θ n).Monic :=
  Polynomial.gramSchmidtMonicPoly_monic (Set.Ioi 0) (gammaBasisPDF ζ θ) n

/-- Degree of `gammaOrthoPoly ζ θ n` equals `n`. -/
theorem gammaOrthoPoly_natDegree (ζ θ : ℝ) (n : ℕ) : (gammaOrthoPoly ζ θ n).natDegree = n :=
  Polynomial.gramSchmidtMonicPoly_natDegree (Set.Ioi 0) (gammaBasisPDF ζ θ) n

/-- Degree-zero squared norm `D_0 = 1` when `0 < ζ` and `0 < θ`. -/
theorem gammaOrthoNormSq_zero {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) :
    gammaOrthoNormSq ζ θ 0 = 1 :=
  normSq_zero_eq_one (hasPositivePolyWeight_gammaBasisPDF hζ hθ)
    (isMonicOrthogonalOn_gammaOrthoPoly hζ hθ)

/-- Optimal polynomial coefficient sequence `η_n = (∑_{k ≤ n} C_{n,k} ℳ(k)) / D_n`
(Eq. `\ref{eqn:eta_exp}`). -/
def gammaOptimalEtaSeq {K : ℕ} (σ lam P noise : Fin K → ℝ) (n : ℕ) : ℝ :=
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  (∑ k ∈ Finset.range (n + 1),
      (gammaOrthoPoly ζ θ n).coeff k * accumMutualInfoMoment K σ lam P noise k) /
    gammaOrthoNormSq ζ θ n

/-- Definitional unfolding of `gammaOptimalEtaSeq`. -/
theorem gammaOptimalEtaSeq_def {K : ℕ} (σ lam P noise : Fin K → ℝ) (n : ℕ) :
    gammaOptimalEtaSeq σ lam P noise n =
      (∑ k ∈ Finset.range (n + 1),
          (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).coeff k *
            accumMutualInfoMoment K σ lam P noise k) /
        gammaOrthoNormSq (gammaShape σ lam P noise) (gammaScale σ lam P noise) n := by rfl

/-- Identification of `kktOptimalEta` on the Gamma orthogonal basis with `gammaOptimalEtaSeq`. -/
theorem kktOptimalEta_gammaOrthoPoly_eq {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (N : ℕ) (i : Fin (N + 1)) :
    kktOptimalEta (gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise))
        (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise))
        (accumMutualInfoMoment K σ lam P noise) N i =
      gammaOptimalEtaSeq σ lam P noise i.1 := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  exact kktOptimalEta_eq (hasPositivePolyWeight_gammaBasisPDF hζ hθ) N
    (isMonicOrthogonalOn_gammaOrthoPoly hζ hθ) (accumMutualInfoMoment_zero hσ hlam hP hN) i

/-- Leading coefficient `η_0 = 1` for `K ≥ 1` and valid channel parameters. -/
theorem gammaOptimalEtaSeq_zero {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    gammaOptimalEtaSeq σ lam P noise 0 = 1 := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  rw [gammaOptimalEtaSeq_def, Finset.range_one, Finset.sum_singleton, gammaOrthoPoly_zero,
    show (1 : ℝ[X]).coeff 0 = 1 by simp, one_mul,
    accumMutualInfoMoment_zero hσ hlam hP hN, gammaOrthoNormSq_zero hζ hθ, div_one]

/-- Degree-`N` polynomial-corrected Gamma PDF approximation
`f_{γ, N}^{IR}(x) = φ(x) ∑_{n=0}^N η_n P_n(x)`
(Eqs. `\ref{eqn:reulst_PDF}`, `\ref{eqn:appro_pdf_exp}`). -/
def approxMutualInfoPDF (K : ℕ) (σ lam P noise : Fin K → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  gammaBasisPDF ζ θ x *
    ∑ n ∈ Finset.range (N + 1), gammaOptimalEtaSeq σ lam P noise n * (gammaOrthoPoly ζ θ n).eval x

/-- Definitional unfolding of `approxMutualInfoPDF`. -/
theorem approxMutualInfoPDF_def (K : ℕ) (σ lam P noise : Fin K → ℝ) (N : ℕ) (x : ℝ) :
    approxMutualInfoPDF K σ lam P noise N x =
      gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x *
        ∑ n ∈ Finset.range (N + 1),
          gammaOptimalEtaSeq σ lam P noise n *
            (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).eval x := by
  rfl

/-- Explicit monomial expansion `\ref{eqn:appro_pdf_exp}` of `approxMutualInfoPDF`. -/
theorem approxMutualInfoPDF_eq_double_sum (K : ℕ) (σ lam P noise : Fin K → ℝ) (N : ℕ) (x : ℝ) :
    approxMutualInfoPDF K σ lam P noise N x =
      gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x *
        ∑ n ∈ Finset.range (N + 1), gammaOptimalEtaSeq σ lam P noise n *
          ∑ i ∈ Finset.range (n + 1),
            (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).coeff i *
              x ^ i := by
  rw [approxMutualInfoPDF_def]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [eval_eq_sum_range, gammaOrthoPoly_natDegree]

/-- Unit-mass normalization `\ref{eqn:norm_app_PDF_1}`: `∫_0^∞ f_{γ, N}^{IR}(x) dx = 1`. -/
theorem integral_approxMutualInfoPDF_eq_one {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (N : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), approxMutualInfoPDF K σ lam P noise N x = 1 := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  let ζ := gammaShape σ lam P noise; let θ := gammaScale σ lam P noise
  let φ := gammaBasisPDF ζ θ; let P_poly := gammaOrthoPoly ζ θ
  have hφ := hasPositivePolyWeight_gammaBasisPDF hζ hθ
  have hfun : (fun x ↦ approxMutualInfoPDF K σ lam P noise N x) = fun x ↦
      φ x * ∑ i : Fin (N + 1),
        kktOptimalEta φ P_poly (accumMutualInfoMoment K σ lam P noise) N i *
          (P_poly i.1).eval x := by
    ext x; rw [approxMutualInfoPDF_def]; congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun n ↦ gammaOptimalEtaSeq σ lam P noise n *
      (P_poly n).eval x)]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [kktOptimalEta_gammaOrthoPoly_eq hK hσ hlam hP hN N i]
  rw [hfun, integral_mul_sum_eval_eq_dot_normD hφ P_poly N]
  exact (kktOptimalEta_satisfies_kkt hφ (accumMutualInfoMoment K σ lam P noise)
    (fun n _ ↦ ⟨gammaOrthoPoly_monic _ _ n, gammaOrthoPoly_natDegree _ _ n⟩)).2

/-- Degree-`0` specialization `approxMutualInfoPDF K σ lam P noise 0 x = φ(x)`. -/
theorem approxMutualInfoPDF_zero {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (x : ℝ) :
    approxMutualInfoPDF K σ lam P noise 0 x =
      gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x := by
  rw [approxMutualInfoPDF_def, Finset.range_one, Finset.sum_singleton,
    gammaOptimalEtaSeq_zero hK hσ hlam hP hN, gammaOrthoPoly_zero, eval_one, mul_one, mul_one]

/-- Gamma mixture basis CDF `W_i(x) = γ(i + ζ, x / θ) / Γ(i + ζ)` (Eq. `\ref{eqn_W_i}`). -/
def gammaMixBasisCDF (ζ θ : ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  TauCeti.regularizedGamma ((i : ℝ) + ζ) (x / θ)

/-- Definitional unfolding of `gammaMixBasisCDF`. -/
theorem gammaMixBasisCDF_def (ζ θ : ℝ) (i : ℕ) (x : ℝ) :
    gammaMixBasisCDF ζ θ i x = TauCeti.regularizedGamma ((i : ℝ) + ζ) (x / θ) := by rfl

/-- Identification of `gammaMixBasisCDF ζ θ i` with the Gamma distribution CDF of shape `i + ζ`
and rate `θ⁻¹`. -/
theorem gammaMixBasisCDF_eq_gammaMeasure_cdf {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (i : ℕ)
    (x : ℝ) :
    gammaMixBasisCDF ζ θ i x =
      ProbabilityTheory.cdf (ProbabilityTheory.gammaMeasure ((i : ℝ) + ζ) θ⁻¹) x := by
  rw [gammaMixBasisCDF_def,
    TauCeti.Probability.cdf_gammaMeasure_eq (by positivity) (inv_pos.mpr hθ), inv_mul_eq_div]

/-- Integral representation `W_i(x) = ν_i⁻¹ ∫_0^x t^i φ(t) dt` for `0 ≤ x` (Eq. `\ref{eqn_W_i}`). -/
theorem gammaMixBasisCDF_eq_integral {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (i : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    gammaMixBasisCDF ζ θ i x =
      (gammaMoment ζ θ i)⁻¹ * ∫ t in (0 : ℝ)..x, t ^ i * gammaBasisPDF ζ θ t := by
  have h1 : TauCeti.lowerIncompleteGamma ((i : ℝ) + ζ) (x / θ) =
      ∫ u in (0 : ℝ)..x / θ, u ^ ((i : ℝ) + ζ - 1) * Real.exp (-u) :=
    TauCeti.lowerIncompleteGamma_eq_integral (div_nonneg hx hθ.le)
  have hsubst : ∫ t in (0 : ℝ)..x, (t / θ) ^ ((i : ℝ) + ζ - 1) * Real.exp (-(t / θ)) =
      θ * ∫ u in (0 : ℝ)..x / θ, u ^ ((i : ℝ) + ζ - 1) * Real.exp (-u) := by
    have hs := intervalIntegral.integral_comp_mul_left (a := 0) (b := x) (c := θ⁻¹)
      (fun u : ℝ ↦ u ^ ((i : ℝ) + ζ - 1) * Real.exp (-u)) (inv_ne_zero hθ.ne')
    simp only [mul_zero, smul_eq_mul, inv_inv, ← div_eq_inv_mul] at hs
    exact hs
  have hcongr : ∫ t in (0 : ℝ)..x, t ^ i * gammaBasisPDF ζ θ t =
      (θ ^ i / (θ * Real.Gamma ζ)) *
        ∫ t in (0 : ℝ)..x, (t / θ) ^ ((i : ℝ) + ζ - 1) * Real.exp (-(t / θ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ ?_)
    rw [Set.uIoc_of_le hx] at ht
    have ht_pos : 0 < t := ht.1
    rw [gammaBasisPDF_eq_of_nonneg hθ ht_pos.le, Real.div_rpow ht_pos.le hθ.le,
      Real.rpow_sub hθ, Real.rpow_add hθ, Real.rpow_natCast, Real.rpow_one,
      show (i : ℝ) + ζ - 1 = (ζ - 1) + (i : ℝ) by ring, Real.rpow_add ht_pos, Real.rpow_natCast]
    field_simp [hθ.ne', (Real.Gamma_pos_of_pos hζ).ne', (Real.rpow_pos_of_pos hθ ζ).ne']
  have hsubst_div :
      ∫ u in (0 : ℝ)..x / θ, u ^ ((i : ℝ) + ζ - 1) * Real.exp (-u) =
        (∫ t in (0 : ℝ)..x, (t / θ) ^ ((i : ℝ) + ζ - 1) * Real.exp (-(t / θ))) / θ :=
    eq_div_of_mul_eq hθ.ne' (by linarith)
  rw [gammaMixBasisCDF_def, TauCeti.regularizedGamma_eq_div, h1, hsubst_div, hcongr,
    gammaMoment_def]
  have hΓ0 : Real.Gamma ζ ≠ 0 := (Real.Gamma_pos_of_pos hζ).ne'
  have hΓi : Real.Gamma ((i : ℝ) + ζ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  field_simp [hθ.ne', hΓ0, hΓi]

/-- Limiting normalization `lim_{x → ∞} W_i(x) = 1` when `0 < ζ` and `0 < θ`. -/
theorem tendsto_gammaMixBasisCDF_atTop {ζ θ : ℝ} (hζ : 0 < ζ) (hθ : 0 < θ) (i : ℕ) :
    Tendsto (gammaMixBasisCDF ζ θ i) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / θ) atTop atTop :=
    Tendsto.atTop_div_const hθ tendsto_id
  exact (TauCeti.tendsto_regularizedGamma_atTop (by positivity)).comp hdiv

/-- Gamma mixture weights `κ_i = ν_i ∑_{n=i}^N η_n C_{n,i}` (Eq. `\ref{eqn_k_i}`). -/
def gammaMixWeight {K : ℕ} (σ lam P noise : Fin K → ℝ) (N i : ℕ) : ℝ :=
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  gammaMoment ζ θ i * ∑ n ∈ Finset.Ico i (N + 1),
    gammaOptimalEtaSeq σ lam P noise n * (gammaOrthoPoly ζ θ n).coeff i

/-- Definitional unfolding of `gammaMixWeight`. -/
theorem gammaMixWeight_def {K : ℕ} (σ lam P noise : Fin K → ℝ) (N i : ℕ) :
    gammaMixWeight σ lam P noise N i =
      gammaMoment (gammaShape σ lam P noise) (gammaScale σ lam P noise) i *
        ∑ n ∈ Finset.Ico i (N + 1),
          gammaOptimalEtaSeq σ lam P noise n *
            (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).coeff i := by
  rfl

/-- Approximated CDF `F_{γ, N}^{IR}(x) = ∫_0^x f_{γ, N}^{IR}(t) dt` for `x ≥ 0`, `0` otherwise
(Eq. `\ref{eqn_exp_cdf}`). -/
def approxMutualInfoCDF (K : ℕ) (σ lam P noise : Fin K → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then ∫ t in (0 : ℝ)..x, approxMutualInfoPDF K σ lam P noise N t else 0

/-- Definitional unfolding of `approxMutualInfoCDF`. -/
theorem approxMutualInfoCDF_def (K : ℕ) (σ lam P noise : Fin K → ℝ) (N : ℕ) (x : ℝ) :
    approxMutualInfoCDF K σ lam P noise N x =
      if 0 ≤ x then ∫ t in (0 : ℝ)..x, approxMutualInfoPDF K σ lam P noise N t else 0 := by
  rfl

/-- Closed-form Gamma-mixture CDF expansion `\ref{eqn_CDF_final}` / `\ref{eqn:appro_acmu}`:
`approxMutualInfoCDF K σ lam P noise N x = ∑ i ∈ range (N + 1), κ_i * W_i(x)`. -/
theorem approxMutualInfoCDF_eq_sum_kappa_mul_W {K : ℕ} (hK : 0 < K)
    {σ lam P noise : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1)
    (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) (N : ℕ) (x : ℝ) :
    approxMutualInfoCDF K σ lam P noise N x =
      ∑ i ∈ Finset.range (N + 1),
        gammaMixWeight σ lam P noise N i *
          gammaMixBasisCDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) i x := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  let ζ := gammaShape σ lam P noise; let θ := gammaScale σ lam P noise
  let φ := gammaBasisPDF ζ θ; let P_poly := gammaOrthoPoly ζ θ
  let η := gammaOptimalEtaSeq σ lam P noise
  by_cases hx : 0 ≤ x
  · rw [approxMutualInfoCDF_def, ite_eq_left hx]
    have hint_pow : ∀ i : ℕ, IntervalIntegrable (fun t : ℝ ↦ t ^ i * φ t) volume 0 x := fun i ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
        ((integrableOn_pow_mul_gammaBasisPDF hζ hθ i).mono_set Set.Ioc_subset_Ioi_self)
    have hsplit : (fun t : ℝ ↦ approxMutualInfoPDF K σ lam P noise N t) = fun t ↦
        ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1),
          (η n * (P_poly n).coeff i) * (t ^ i * φ t) := by
      ext t; rw [approxMutualInfoPDF_eq_double_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit, intervalIntegral.integral_finsetSum
      (f := fun n t ↦ ∑ i ∈ Finset.range (n + 1), (η n * (P_poly n).coeff i) * (t ^ i * φ t))
      fun n _ ↦ by
        rw [← Finset.sum_fn]
        exact IntervalIntegrable.sum _ fun i _ ↦ (hint_pow i).const_mul _]
    have hswap1 :
        ∑ n ∈ Finset.range (N + 1), ∫ t in (0 : ℝ)..x, ∑ i ∈ Finset.range (n + 1),
            (η n * (P_poly n).coeff i) * (t ^ i * φ t) =
          ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1),
            (η n * (P_poly n).coeff i) * ∫ t in (0 : ℝ)..x, t ^ i * φ t := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum
        (f := fun i t ↦ (η n * (P_poly n).coeff i) * (t ^ i * φ t))
        fun i _ ↦ (hint_pow i).const_mul _]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hswap1]
    have hsigma :
        ∑ n ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (n + 1),
            (η n * (P_poly n).coeff i) * ∫ t in (0 : ℝ)..x, t ^ i * φ t =
          ∑ i ∈ Finset.range (N + 1), ∑ n ∈ Finset.Ico i (N + 1),
            (η n * (P_poly n).coeff i) * ∫ t in (0 : ℝ)..x, t ^ i * φ t := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1⟩) (fun p hp ↦ ?_)
        (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun p _ ↦ rfl)
      · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
        exact ⟨Nat.lt_of_lt_of_le hp.2 hp.1, Nat.le_of_lt_succ hp.2, hp.1⟩
      · cases p₁; cases p₂; cases h; rfl
      · simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hq ⊢
        exact ⟨⟨q.2, q.1⟩, ⟨hq.2.2, Nat.lt_succ_of_le hq.2.1⟩, rfl⟩
    rw [hsigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, gammaMixWeight_def, gammaMixBasisCDF_eq_integral hζ hθ i hx]
    have hΓpos : 0 < gammaMoment ζ θ i := by
      rw [gammaMoment_def]
      exact div_pos (mul_pos (pow_pos hθ i) (Real.Gamma_pos_of_pos (by positivity)))
        (Real.Gamma_pos_of_pos hζ)
    dsimp only [ζ, θ, φ, P_poly, η] at hΓpos ⊢
    field_simp [hΓpos.ne']
  · rw [approxMutualInfoCDF_def, ite_eq_right hx]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [gammaMixBasisCDF_def, TauCeti.regularizedGamma_eq_zero_of_nonpos_right _
      (div_nonpos_of_nonpos_of_nonneg (not_le.mp hx).le hθ.le), mul_zero]

/-- Conservation identity `\ref{eqn:sum_kappa}`: `∑_{i=0}^N κ_i = 1`. -/
theorem sum_gammaMixWeight_eq_one {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), gammaMixWeight σ lam P noise N i = 1 := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  have hlim1 : Tendsto (approxMutualInfoCDF K σ lam P noise N) atTop (𝓝 1) := by
    have hpdf_int : IntegrableOn (approxMutualInfoPDF K σ lam P noise N) (Set.Ioi 0) := by
      let φ := gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise)
      let P_poly := gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise)
      have hφ := hasPositivePolyWeight_gammaBasisPDF hζ hθ
      rw [show approxMutualInfoPDF K σ lam P noise N = fun x ↦
          ∑ n ∈ Finset.range (N + 1),
            gammaOptimalEtaSeq σ lam P noise n * (φ x * (P_poly n).eval x) by
        ext x; rw [approxMutualInfoPDF_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      exact MeasureTheory.integrable_finsetSum _ fun n _ ↦
        (hφ.integrableOn_mul_eval (P_poly n)).const_mul _
    have ht := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hpdf_int tendsto_id
    simp only [id_eq] at ht
    rw [integral_approxMutualInfoPDF_eq_one hK hσ hlam hP hN N] at ht
    refine ht.congr' (Eventually.mono (Ici_mem_atTop 0) fun x (hx : 0 ≤ x) ↦ ?_)
    rw [approxMutualInfoCDF_def, ite_eq_left hx]
  have hlim2 : Tendsto (approxMutualInfoCDF K σ lam P noise N) atTop
      (𝓝 (∑ i ∈ Finset.range (N + 1), gammaMixWeight σ lam P noise N i)) := by
    rw [show approxMutualInfoCDF K σ lam P noise N = fun x ↦
        ∑ i ∈ Finset.range (N + 1), gammaMixWeight σ lam P noise N i *
          gammaMixBasisCDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) i x by
      ext x; exact approxMutualInfoCDF_eq_sum_kappa_mul_W hK hσ hlam hP hN N x]
    simpa only [mul_one] using tendsto_finsetSum _ fun i _ ↦
      tendsto_const_nhds.mul (tendsto_gammaMixBasisCDF_atTop hζ hθ i)
  exact tendsto_nhds_unique hlim2 hlim1

/-- Limiting CDF normalization `lim_{x → ∞} F_{γ, N}^{IR}(x) = 1`. -/
theorem tendsto_approxMutualInfoCDF_atTop {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (N : ℕ) :
    Tendsto (approxMutualInfoCDF K σ lam P noise N) atTop (𝓝 1) := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  rw [show approxMutualInfoCDF K σ lam P noise N = fun x ↦
      ∑ i ∈ Finset.range (N + 1), gammaMixWeight σ lam P noise N i *
        gammaMixBasisCDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) i x by
    ext x; exact approxMutualInfoCDF_eq_sum_kappa_mul_W hK hσ hlam hP hN N x]
  rw [← sum_gammaMixWeight_eq_one hK hσ hlam hP hN N]
  simpa only [mul_one] using tendsto_finsetSum _ fun i _ ↦
    tendsto_const_nhds.mul (tendsto_gammaMixBasisCDF_atTop hζ hθ i)

/-- At `N = 0`, `approxMutualInfoCDF` reduces to the single moment-matched Gamma CDF `W_0(x)`. -/
theorem approxMutualInfoCDF_zero {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (x : ℝ) :
    approxMutualInfoCDF K σ lam P noise 0 x =
      gammaMixBasisCDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) 0 x := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  rw [approxMutualInfoCDF_eq_sum_kappa_mul_W hK hσ hlam hP hN 0 x, Finset.range_one,
    Finset.sum_singleton, gammaMixWeight_def, Nat.Ico_zero_eq_range, Finset.range_one,
    Finset.sum_singleton, gammaMoment_zero hζ, one_mul, gammaOptimalEtaSeq_zero hK hσ hlam hP hN,
    gammaOrthoPoly_zero, show (1 : ℝ[X]).coeff 0 = 1 by simp, mul_one, one_mul]

end OrthogonalExpansion

/-! ### 3. MSE Reduction, Adaptive Degree Selection, and Approximate Rate Design -/

section MSEReductionAndRateDesign

/-- Orthogonal-series MSE reduction `Δ_N = ∑_{n=1}^N D_n⁻¹ (∑_{k=0}^n C_{n,k} ℳ(k))²`
relative to degree `0` (Eq. `\ref{eqn:impro_orth_polys}`). -/
def gammaMseReduction {K : ℕ} (σ lam P noise : Fin K → ℝ) (N : ℕ) : ℝ :=
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  ∑ n ∈ Finset.Ico 1 (N + 1),
    (gammaOrthoNormSq ζ θ n)⁻¹ *
      (∑ k ∈ Finset.range (n + 1),
        (gammaOrthoPoly ζ θ n).coeff k * accumMutualInfoMoment K σ lam P noise k) ^ 2

/-- Definitional unfolding of `gammaMseReduction`. -/
theorem gammaMseReduction_def {K : ℕ} (σ lam P noise : Fin K → ℝ) (N : ℕ) :
    gammaMseReduction σ lam P noise N =
      ∑ n ∈ Finset.Ico 1 (N + 1),
        (gammaOrthoNormSq (gammaShape σ lam P noise) (gammaScale σ lam P noise) n)⁻¹ *
          (∑ k ∈ Finset.range (n + 1),
            (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).coeff k *
              accumMutualInfoMoment K σ lam P noise k) ^ 2 := by
  rfl

/-- At degree `0`, `gammaMseReduction σ lam P noise 0 = 0`. -/
@[simp, grind =]
theorem gammaMseReduction_zero {K : ℕ} (σ lam P noise : Fin K → ℝ) :
    gammaMseReduction σ lam P noise 0 = 0 := by
  rw [gammaMseReduction_def, zero_add, Finset.Ico_self, Finset.sum_empty]

/-- Step identity relating `gammaMseReduction ... (N + 1)` and `gammaMseReduction ... N`. -/
theorem gammaMseReduction_succ {K : ℕ} (σ lam P noise : Fin K → ℝ) (N : ℕ) :
    gammaMseReduction σ lam P noise (N + 1) =
      gammaMseReduction σ lam P noise N +
        (gammaOrthoNormSq (gammaShape σ lam P noise) (gammaScale σ lam P noise) (N + 1))⁻¹ *
          (∑ k ∈ Finset.range (N + 2),
            (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise)
              (N + 1)).coeff k * accumMutualInfoMoment K σ lam P noise k) ^ 2 := by
  rw [gammaMseReduction_def, gammaMseReduction_def,
    Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le N))]

/-- Nonnegativity of `gammaMseReduction` for `K ≥ 1` and valid channel parameters. -/
theorem gammaMseReduction_nonneg {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (N : ℕ) : 0 ≤ gammaMseReduction σ lam P noise N := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  have hO := isMonicOrthogonalOn_gammaOrthoPoly hζ hθ
  rw [gammaMseReduction_def]
  exact Finset.sum_nonneg fun n _ ↦
    mul_nonneg (inv_nonneg.mpr (hO.normSq_pos n).le) (sq_nonneg _)

/-- Monotonicity `N ↦ gammaMseReduction σ lam P noise N` for `K ≥ 1` and valid parameters. -/
theorem gammaMseReduction_monotone {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    Monotone (gammaMseReduction σ lam P noise) := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  have hO := isMonicOrthogonalOn_gammaOrthoPoly hζ hθ
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [gammaMseReduction_succ]
  exact le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr (hO.normSq_pos (N + 1)).le)
    (sq_nonneg _))

private lemma sum_coeff_mul_moment_eq_zero_of_le_two {K : ℕ} (hK : 0 < K)
    {σ lam P noise : Fin K → ℝ} (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1)
    (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2) :
    ∑ k ∈ Finset.range (n + 1),
      (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).coeff k *
        accumMutualInfoMoment K σ lam P noise k = 0 := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  let ζ := gammaShape σ lam P noise
  let θ := gammaScale σ lam P noise
  let φ := gammaBasisPDF ζ θ
  let P_poly := gammaOrthoPoly ζ θ
  have hO := isMonicOrthogonalOn_gammaOrthoPoly hζ hθ
  have hφ := hasPositivePolyWeight_gammaBasisPDF hζ hθ
  have hmatch : ∀ k ≤ 2,
      accumMutualInfoMoment K σ lam P noise k = ∫ x in Set.Ioi (0 : ℝ), x ^ k * φ x := by
    intro k hk
    interval_cases k
    · rw [accumMutualInfoMoment_zero hσ hlam hP hN,
        integral_pow_mul_gammaBasisPDF_eq hζ hθ 0, gammaMoment_zero hζ]
    · simpa only [pow_one] using (integral_id_mul_matchedGammaBasisPDF_eq hK hσ hlam hP hN).symm
    · exact (integral_sq_mul_matchedGammaBasisPDF_eq hK hσ hlam hP hN).symm
  have hint0 := hO.integral_mul_eq_zero (Nat.ne_of_lt hn1)
  dsimp only [ζ, θ, φ, P_poly] at hint0 hmatch hφ ⊢
  rw [show (fun x ↦ (gammaOrthoPoly (gammaShape σ lam P noise)
          (gammaScale σ lam P noise) 0).eval x *
        (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).eval x *
        gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x) = fun x ↦
      ∑ k ∈ Finset.range (n + 1),
        (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) n).coeff k *
          (x ^ k * gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x) by
    ext x
    rw [gammaOrthoPoly_zero, eval_one, one_mul, eval_eq_sum_range, gammaOrthoPoly_natDegree,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    MeasureTheory.integral_finsetSum _ fun k _ ↦ (hφ.integrableOn_pow_mul k).const_mul _] at hint0
  rw [← hint0]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    hmatch k (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hn2)]

/-- Degree-`1` vanishing `Δ_1 = 0` by first-moment matching and polynomial orthogonality. -/
theorem gammaMseReduction_one_eq_zero {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    gammaMseReduction σ lam P noise 1 = 0 := by
  rw [gammaMseReduction_succ, gammaMseReduction_zero, zero_add,
    sum_coeff_mul_moment_eq_zero_of_le_two hK hσ hlam hP hN le_rfl (by omega), sq, zero_mul,
    mul_zero]

/-- Degree-`2` vanishing `Δ_2 = 0` by second-moment matching and polynomial orthogonality. -/
theorem gammaMseReduction_two_eq_zero {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k) :
    gammaMseReduction σ lam P noise 2 = 0 := by
  rw [gammaMseReduction_succ, gammaMseReduction_one_eq_zero hK hσ hlam hP hN, zero_add,
    sum_coeff_mul_moment_eq_zero_of_le_two hK hσ hlam hP hN (by omega) le_rfl, sq, zero_mul,
    mul_zero]

/-- Disproof of the literal `C_{0,k}` misprint in the second entry of Eq. `\ref{eqn:vec_b_rew1}`
(`gamma_based_approximation.tex:316`): for any `K ≥ 1`, valid channel parameters, and `1 ≤ N`,
the true second entry `rhsB ... ⟨1, _⟩` (computed using `C_{1,k}`) equals `0`, whereas the printed
formula `∑ k ∈ range 2, (gammaOrthoPoly ζ θ 0).coeff k * ℳ(k)` evaluates to `1`. -/
theorem not_eqn_vec_b_rew1_entry_one {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    {N : ℕ} (hN1 : 1 ≤ N) :
    let ζ := gammaShape σ lam P noise
    let θ := gammaScale σ lam P noise
    let P_poly := gammaOrthoPoly ζ θ
    let M := accumMutualInfoMoment K σ lam P noise
    rhsB M P_poly N ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_ne_zero (Nat.ne_of_gt hN1))⟩ = 0 ∧
      ∑ k ∈ Finset.range 2, (P_poly 0).coeff k * M k = 1 ∧
      rhsB M P_poly N ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_ne_zero (Nat.ne_of_gt hN1))⟩ ≠
        ∑ k ∈ Finset.range 2, (P_poly 0).coeff k * M k := by
  dsimp only
  have hb1 :
      rhsB (accumMutualInfoMoment K σ lam P noise)
          (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise)) N
          ⟨1, Nat.succ_lt_succ (Nat.zero_lt_of_ne_zero (Nat.ne_of_gt hN1))⟩ = 0 := by
    rw [vec_b_rew1 _ (gammaOrthoPoly_natDegree _ _ 1).le]
    exact sum_coeff_mul_moment_eq_zero_of_le_two hK hσ hlam hP hN (n := 1) le_rfl (by decide)
  have hmis :
      ∑ k ∈ Finset.range 2,
          (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise) 0).coeff k *
            accumMutualInfoMoment K σ lam P noise k = 1 := by
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, gammaOrthoPoly_zero,
      show (1 : ℝ[X]).coeff 0 = 1 by simp,
      show (1 : ℝ[X]).coeff 1 = 0 by rw [coeff_one]; simp, zero_mul, add_zero,
      one_mul, accumMutualInfoMoment_zero hσ hlam hP hN]
  exact ⟨hb1, hmis, by rw [hb1, hmis]; norm_num⟩

/-- Identification of `gammaMseReduction` with `mseReduction` whenever an exact density ratio
`ψ ∈ L²(φ)` exists matching `f_{I_K^{IR}} = φ * ψ`. -/
theorem gammaMseReduction_eq_mseReduction {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (N : ℕ) {ψ : ℝ → ℝ}
    (hM_int : ∀ k : ℕ, IntegrableOn
      (fun x ↦ x ^ k * (gammaBasisPDF (gammaShape σ lam P noise)
        (gammaScale σ lam P noise) x * ψ x)) (Set.Ioi 0))
    (hM_eq : ∀ k : ℕ, accumMutualInfoMoment K σ lam P noise k =
      ∫ x in Set.Ioi (0 : ℝ), x ^ k * (gammaBasisPDF (gammaShape σ lam P noise)
        (gammaScale σ lam P noise) x * ψ x))
    (hψ2 : IntegrableOn
      (fun x ↦ gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise) x * ψ x ^ 2)
      (Set.Ioi 0)) :
    gammaMseReduction σ lam P noise N =
      mseReduction (gammaBasisPDF (gammaShape σ lam P noise) (gammaScale σ lam P noise))
        (gammaOrthoPoly (gammaShape σ lam P noise) (gammaScale σ lam P noise))
        ψ (accumMutualInfoMoment K σ lam P noise) N := by
  have hζ := gammaShape_pos hK hσ hlam hP hN
  have hθ := gammaScale_pos hK hσ hlam hP hN
  rw [gammaMseReduction_def]
  exact (mseReduction_eq (hasPositivePolyWeight_gammaBasisPDF hζ hθ) N
    (isMonicOrthogonalOn_gammaOrthoPoly hζ hθ) (accumMutualInfoMoment_zero hσ hlam hP hN)
    hM_int hM_eq hψ2).symm

/-- Normalized incremental MSE reduction `r_n = (Δ_n - Δ_{n-1}) / Δ_n` in Eq. `\ref{eqn:N_app}`. -/
def normMseReduction {K : ℕ} (σ lam P noise : Fin K → ℝ) (n : ℕ) : ℝ :=
  (gammaMseReduction σ lam P noise n - gammaMseReduction σ lam P noise (n - 1)) /
    gammaMseReduction σ lam P noise n

/-- Definitional unfolding of `normMseReduction`. -/
theorem normMseReduction_def {K : ℕ} (σ lam P noise : Fin K → ℝ) (n : ℕ) :
    normMseReduction σ lam P noise n =
      (gammaMseReduction σ lam P noise n - gammaMseReduction σ lam P noise (n - 1)) /
        gammaMseReduction σ lam P noise n := by
  rfl

/-- Nonnegativity of `normMseReduction` for `K ≥ 1` and valid channel parameters. -/
theorem normMseReduction_nonneg {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (n : ℕ) : 0 ≤ normMseReduction σ lam P noise n := by
  rw [normMseReduction_def]
  have hmono := gammaMseReduction_monotone hK hσ hlam hP hN (Nat.sub_le n 1)
  have hnn := gammaMseReduction_nonneg hK hσ hlam hP hN n
  exact div_nonneg (sub_nonneg.mpr hmono) hnn

/-- Unit upper bound `normMseReduction σ lam P noise n ≤ 1` for `K ≥ 1` and valid parameters. -/
theorem normMseReduction_le_one {K : ℕ} (hK : 0 < K) {σ lam P noise : Fin K → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    (n : ℕ) : normMseReduction σ lam P noise n ≤ 1 := by
  rw [normMseReduction_def]
  have hnn_prev := gammaMseReduction_nonneg hK hσ hlam hP hN (n - 1)
  have hnn := gammaMseReduction_nonneg hK hσ hlam hP hN n
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · exact (div_le_one hpos).mpr (sub_le_self _ hnn_prev)

/-- Adaptive polynomial degree selection rule (Eq. `\ref{eqn:N_app}`):
`N = min { min { n ≥ 3 | 0 < Δ_n ∧ r_n ≤ ε }, Nhat }`. Requiring `3 ≤ n` and `0 < Δ_n` excludes
the vacuous `n = 0, 1, 2` indices where `Δ_n = 0` (`Δ_1 = Δ_2 = 0`). -/
def selectedPolyDegree {K : ℕ} (σ lam P noise : Fin K → ℝ) (Nhat : ℕ) (ε : ℝ) : ℕ :=
  let S := (Finset.Icc 3 Nhat).filter fun n ↦
    0 < gammaMseReduction σ lam P noise n ∧ normMseReduction σ lam P noise n ≤ ε
  if h : S.Nonempty then S.min' h else Nhat

/-- Definitional unfolding of `selectedPolyDegree`. -/
theorem selectedPolyDegree_def {K : ℕ} (σ lam P noise : Fin K → ℝ) (Nhat : ℕ) (ε : ℝ) :
    selectedPolyDegree σ lam P noise Nhat ε =
      let S := (Finset.Icc 3 Nhat).filter fun n ↦
        0 < gammaMseReduction σ lam P noise n ∧ normMseReduction σ lam P noise n ≤ ε
      if h : S.Nonempty then S.min' h else Nhat := by
  rfl

/-- `selectedPolyDegree` never exceeds `Nhat`. -/
theorem selectedPolyDegree_le {K : ℕ} (σ lam P noise : Fin K → ℝ) (Nhat : ℕ) (ε : ℝ) :
    selectedPolyDegree σ lam P noise Nhat ε ≤ Nhat := by
  rw [selectedPolyDegree_def]
  dsimp only
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).2
  · exact le_rfl

/-- Lower bound `3 ≤ selectedPolyDegree` whenever `3 ≤ Nhat`. -/
theorem three_le_selectedPolyDegree {K : ℕ} (σ lam P noise : Fin K → ℝ) {Nhat : ℕ}
    (hNhat : 3 ≤ Nhat) (ε : ℝ) :
    3 ≤ selectedPolyDegree σ lam P noise Nhat ε := by
  rw [selectedPolyDegree_def]
  dsimp only
  split_ifs with h
  · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.min'_mem _ h)).1).1
  · exact hNhat

/-- Stopping-criterion optimality for `selectedPolyDegree` (`\ref{eqn:N_app}`): whenever the
tolerance `ε` is met by some `n ≤ Nhat` with `3 ≤ n` and `0 < Δ_n`, the selected degree `N`
lies in `[3, Nhat]`, satisfies `0 < Δ_N` and `r_N ≤ ε`, and is the minimal such degree. -/
theorem selectedPolyDegree_stopping {K : ℕ} (σ lam P noise : Fin K → ℝ) (Nhat : ℕ) (ε : ℝ)
    (hEx : ∃ n ≤ Nhat, 3 ≤ n ∧ 0 < gammaMseReduction σ lam P noise n ∧
      normMseReduction σ lam P noise n ≤ ε) :
    let N := selectedPolyDegree σ lam P noise Nhat ε
    3 ≤ N ∧ N ≤ Nhat ∧ 0 < gammaMseReduction σ lam P noise N ∧
      normMseReduction σ lam P noise N ≤ ε ∧
      ∀ m, 3 ≤ m → m < N → 0 < gammaMseReduction σ lam P noise m →
        ε < normMseReduction σ lam P noise m := by
  classical
  let S := (Finset.Icc 3 Nhat).filter fun n ↦
    0 < gammaMseReduction σ lam P noise n ∧ normMseReduction σ lam P noise n ≤ ε
  obtain ⟨n₀, hn0_le, hn0_ge, hΔ0, hr0⟩ := hEx
  have hS : S.Nonempty := ⟨n₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn0_ge, hn0_le⟩,
    hΔ0, hr0⟩⟩
  have hN_eq : selectedPolyDegree σ lam P noise Nhat ε = S.min' hS := by
    rw [selectedPolyDegree_def, dite_eq_left hS]
  have hmem := Finset.mem_filter.mp (Finset.min'_mem S hS)
  have hIcc := Finset.mem_Icc.mp hmem.1
  refine ⟨hN_eq ▸ hIcc.1, hN_eq ▸ hIcc.2, hN_eq ▸ hmem.2.1, hN_eq ▸ hmem.2.2,
    fun m hm3 hm_lt hΔm ↦ ?_⟩
  by_contra hle
  push Not at hle
  have hm_mem : m ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨hm3, hm_lt.le.trans (hN_eq ▸ hIcc.2)⟩, hΔm, hle⟩
  have hmin_le : S.min' hS ≤ m := Finset.min'_le S m hm_mem
  omega

/-- Gamma-polynomial approximated CDF satisfies `approxMutualInfoCDF M σ lam P noise N R = 0`
for every `R ≤ 0`. -/
theorem approxMutualInfoCDF_nonpos {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) {R : ℝ}
    (hR : R ≤ 0) : approxMutualInfoCDF M σ lam P noise N R = 0 := by
  rw [approxMutualInfoCDF_def]
  rcases hR.eq_or_lt with rfl | hlt
  · simp
  · rw [ite_eq_right (not_le.mpr hlt)]

/-- Gamma-polynomial approximation to the average number of HARQ transmissions `𝓝̄_N`
(Eqs. `\ref{eqn_mean_trans_num}`, `\ref{eqn:appro_acmu}`). -/
def approxAvgTransmissions {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (R : ℝ) : ℝ :=
  1 + ∑ K ∈ Finset.range (M - 1),
    if h : K + 1 ≤ M then
      approxMutualInfoCDF (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
        (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) N R
    else 0

/-- Definitional unfolding of `approxAvgTransmissions`. -/
theorem approxAvgTransmissions_def {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (R : ℝ) :
    approxAvgTransmissions σ lam P noise N R =
      1 + ∑ K ∈ Finset.range (M - 1),
        if h : K + 1 ≤ M then
          approxMutualInfoCDF (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
            (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) N R
        else 0 := by
  rfl

/-- For `M = 1`, `approxAvgTransmissions` equals `1`. -/
theorem approxAvgTransmissions_finOne_eq_one (σ lam P noise : Fin 1 → ℝ) (N : ℕ) (R : ℝ) :
    approxAvgTransmissions σ lam P noise N R = 1 := by
  rw [approxAvgTransmissions_def]
  simp

/-- Gamma-polynomial approximation to the long term average throughput (LTAT)
`R̄_N = R * (1 - F_{γ,N}^{IR}(R)) / 𝓝̄_N` (Eqs. `\ref{eqn_ltat_asym}`, `\ref{eqn_op2}`). -/
def approxLTAT {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (R : ℝ) : ℝ :=
  R * (1 - approxMutualInfoCDF M σ lam P noise N R) /
    approxAvgTransmissions σ lam P noise N R

/-- Definitional unfolding of `approxLTAT`. -/
theorem approxLTAT_def {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (R : ℝ) :
    approxLTAT σ lam P noise N R =
      R * (1 - approxMutualInfoCDF M σ lam P noise N R) /
        approxAvgTransmissions σ lam P noise N R := by
  rfl

/-- At `R = 0`, `approxLTAT σ lam P noise N 0 = 0`. -/
theorem approxLTAT_zero {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) :
    approxLTAT σ lam P noise N 0 = 0 := by
  rw [approxLTAT_def, zero_mul, zero_div]

/-- Feasibility predicate for the Gamma-approximated rate design problem (Section V-C,
Eq. `\ref{eqn_op2}` repaired to maximization): `R ≥ 0` and `F_{γ,N}^{IR}(R) ≤ ε`. -/
def approxIsFeasibleRate {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (ε R : ℝ) : Prop :=
  0 ≤ R ∧ approxMutualInfoCDF M σ lam P noise N R ≤ ε

/-- Unfolding characterization of `approxIsFeasibleRate`. -/
@[simp, grind =]
theorem approxIsFeasibleRate_iff {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (ε R : ℝ) :
    approxIsFeasibleRate σ lam P noise N ε R ↔
      0 ≤ R ∧ approxMutualInfoCDF M σ lam P noise N R ≤ ε :=
  Iff.rfl

/-- Optimum Gamma-approximated LTAT `sup_{R ≥ 0, F_{γ,N}^{IR}(R) ≤ ε} approxLTAT(R)`. -/
def approxOptimalLTAT {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (ε : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ R : ℝ, approxIsFeasibleRate σ lam P noise N ε R ∧
    v = approxLTAT σ lam P noise N R}

/-- Definitional unfolding of `approxOptimalLTAT`. -/
theorem approxOptimalLTAT_def {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) (ε : ℝ) :
    approxOptimalLTAT σ lam P noise N ε =
      sSup {v : ℝ | ∃ R : ℝ, approxIsFeasibleRate σ lam P noise N ε R ∧
        v = approxLTAT σ lam P noise N R} := by
  rfl

/-- Under `ε ≥ 0`, `R = 0` is feasible with `approxLTAT = 0`, showing why minimizing `approxLTAT`
(as misprinted in Eq. `\ref{eqn_op2}`) trivially returns `0`. -/
theorem approxIsFeasibleRate_zero {M : ℕ} (σ lam P noise : Fin M → ℝ) (N : ℕ) {ε : ℝ}
    (hε : 0 ≤ ε) :
    approxIsFeasibleRate σ lam P noise N ε 0 ∧ approxLTAT σ lam P noise N 0 = 0 := by
  refine ⟨⟨le_rfl, ?_⟩, approxLTAT_zero σ lam P noise N⟩
  rw [approxMutualInfoCDF_nonpos σ lam P noise N le_rfl]
  exact hε

/-- For `N = 0`, `M ≥ 1`, valid parameters, and `R > 0`, `approxLTAT σ lam P noise 0 R > 0`. -/
theorem approxLTAT_N_zero_pos {M : ℕ} (hM : 0 < M) {σ lam P noise : Fin M → ℝ}
    (hσ : ∀ k, 0 < σ k) (hlam : ∀ k, |lam k| < 1) (hP : ∀ k, 0 < P k) (hN : ∀ k, 0 < noise k)
    {R : ℝ} (hR : 0 < R) : 0 < approxLTAT σ lam P noise 0 R := by
  rw [approxLTAT_def]
  have hcdf_lt : approxMutualInfoCDF M σ lam P noise 0 R < 1 := by
    rw [approxMutualInfoCDF_zero hM hσ hlam hP hN R, gammaMixBasisCDF_def]
    exact TauCeti.regularizedGamma_lt_one _ _
  have havg_pos : 0 < approxAvgTransmissions σ lam P noise 0 R := by
    rw [approxAvgTransmissions_def]
    have hsum : 0 ≤ ∑ K ∈ Finset.range (M - 1),
        if h : K + 1 ≤ M then
          approxMutualInfoCDF (K + 1) (fun k ↦ σ (Fin.castLE h k)) (fun k ↦ lam (Fin.castLE h k))
            (fun k ↦ P (Fin.castLE h k)) (fun k ↦ noise (Fin.castLE h k)) 0 R
        else 0 := by
      refine Finset.sum_nonneg fun K _ ↦ ?_
      split_ifs with h
      · rw [approxMutualInfoCDF_zero (Nat.succ_pos K) (fun k ↦ hσ _) (fun k ↦ hlam _)
          (fun k ↦ hP _) (fun k ↦ hN _) R, gammaMixBasisCDF_def]
        exact TauCeti.regularizedGamma_nonneg _ _
      · exact le_rfl
    linarith
  exact div_pos (mul_pos hR (sub_pos.mpr hcdf_lt)) havg_pos

end MSEReductionAndRateDesign

end Papers.arxiv_2209_14767

end
