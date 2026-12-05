module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zheng Shi, Shaodan Ma, Fen Hou, Kam-Weng Tam, and Yik-Chung Wu, "Optimal Power Allocation for HARQ
Schemes over Time-Correlated Nakagami-m Fading Channels", arXiv:2209.14768 (v1),
https://arxiv.org/abs/2209.14768. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2209_14768.IROutage
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Counterexample to Unqualified Residue Formulas for Non-Integer Fading Order $m$

This module formalizes a genuine-carrier counterexample demonstrating that Theorem 2
(Eq. (11)), Theorem 3 (Eq. (15)), and Appendix A (Eq. (31)) of
`arXiv:2209.14768v1` (`power_allocation.tex`) require the tacit
assumption that the Nakagami-$m$ fading parameter $m \in \mathbb{N}_+$ is a positive integer:

1. In Section 2 (Eq. (2)), $m > 0$ is a general positive real parameter (e.g.,
   $m = 3/2$).
2. For `erratumChannel` ($m = 3/2$, $l = 1$, $\rho = 0$, $\delta = 1$, $\Omega_1 = 1$, $P_1 = 1$),
   the pole multiplicity is $q_1 = 1$, so the inner summation bound $m q_1 = 3/2$ and the
   factorials $(m q_\kappa - \varsigma)!$ in Eq. (11), Eq. (15), and Eq. (31) are not integers.
3. Moreover, at target rate $R = \log_2(10/9) > 0$ (where $2^R - 1 = 1/9$), the exact HARQ-CC
   outage probability and HARQ-IR lower bound satisfy
   $$p_{out,1}^{CC} = p_{out,1}^{IR,lower} = F_{\mathrm{Gamma}(3/2, 3/2)}(1/9) < \frac{1}{12}
   < \frac{1}{7} < 1 - e^{-(3/2)(1/9)},$$
   so even truncating the inner sum at $\lfloor m q_1 \rfloor = 1$ with unit exponential residue
   yields a strictly wrong value.

## Main declarations

- `Papers.«arxiv-2209.14768».erratumChannel`: genuine `NakagamiChannel` with non-integer fading
  order $m = 3/2$.
- `Papers.«arxiv-2209.14768».erratumRate`: positive target rate $R = \log_2(10/9)$ with
  $2^R - 1 = 1/9$.
- `Papers.«arxiv-2209.14768».erratumChannel_m_not_nat`: proof that $m = 3/2 \notin \mathbb{N}$.
- `Papers.«arxiv-2209.14768».erratumChannel_ccOutage_ne_trunc_residue`: strict inequality
  $p_{out,1}^{CC} \neq 1 - \exp(-\lambda_1 (2^R - 1))$ at $m = 3/2$.
- `Papers.«arxiv-2209.14768».erratumChannel_irOutageLower_ne_trunc_residue`: strict inequality
  $p_{out,1}^{IR,lower} \neq 1 - \exp(-\lambda_1 (2^R - 1))$ at $m = 3/2$.

## Source correspondence

- Documents the implicit $m \in \mathbb{N}_+$ hypothesis in Theorem 2 (Eq. (11)),
  Theorem 3 (Eq. (15)), and Appendix A (Eq. (31)); see `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2209_14768

/-- Genuine single-round Nakagami-$m$ channel with non-integer fading order $m = 3/2$,
$\rho = 0$, $\delta = 1$, and $\Omega_1 = 1$. -/
def erratumChannel : NakagamiChannel where
  m := 3 / 2
  m_pos := by norm_num
  rho := 0
  rho_nonneg := le_rfl
  rho_lt_one := zero_lt_one
  delta := 1
  delta_pos := zero_lt_one
  omega := fun _ ↦ 1
  omega_pos := fun _ ↦ zero_lt_one

/-- Positive target rate $R = \log_2(10/9)$ satisfying $2^R - 1 = 1/9$. -/
def erratumRate : ℝ :=
  Real.log (10 / 9) / Real.log 2

/-- Strict positivity of `erratumRate`. -/
lemma erratumRate_pos : 0 < erratumRate := by
  rw [erratumRate]
  exact div_pos (Real.log_pos (by norm_num)) (Real.log_pos one_lt_two)

/-- Evaluation $2^{\text{erratumRate}} - 1 = 1/9$. -/
lemma two_rpow_erratumRate_sub_one : (2 : ℝ) ^ erratumRate - 1 = 1 / 9 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [erratumRate, Real.rpow_def_of_pos zero_lt_two,
    mul_div_cancel₀ _ hlog2, Real.exp_log (by norm_num)]
  norm_num

/-- Non-integrality of the fading order $m = 3/2$ of `erratumChannel`: the upper summation
limit $m q_1 = 3/2$ in Eq. (11) and Eq. (15)
is not a natural number. -/
theorem erratumChannel_m_not_nat : ¬ ∃ n : ℕ, erratumChannel.m = n := by
  rintro ⟨n, hn⟩
  have h2 : (3 : ℝ) = 2 * (n : ℝ) := by
    dsimp [erratumChannel] at hn
    linarith
  have hnat : 3 = 2 * n := by exact_mod_cast h2
  omega

private lemma erratumChannel_ccEigenvalue_zero :
    erratumChannel.ccEigenvalues 1 (fun _ : Fin 1 ↦ (1 : ℝ)) 0 = 2 / 3 := by
  have hP : ∀ ι : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) ι := fun _ ↦ zero_lt_one
  have hdet_eq : (erratumChannel.ccCovMatrix 1 (fun _ : Fin 1 ↦ (1 : ℝ))).det =
      ∏ ι : Fin 1, erratumChannel.ccEigenvalues 1 (fun _ : Fin 1 ↦ (1 : ℝ)) ι :=
    (erratumChannel.isHermitian_ccCovMatrix 1 (fun _ : Fin 1 ↦ (1 : ℝ))).det_eq_prod_eigenvalues
  rw [Fin.prod_univ_one] at hdet_eq
  rw [← hdet_eq, erratumChannel.det_ccCovMatrix 1]
  · simp [erratumChannel]
  · intro ι
    fin_cases ι
    simp

private lemma erratumChannel_ccLaw_eq_gamma :
    erratumChannel.ccLaw 1 (fun _ : Fin 1 ↦ (1 : ℝ)) =
      gammaMeasure (3 / 2) (3 / 2) := by
  have hP : ∀ ι : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) ι := fun _ ↦ zero_lt_one
  rw [erratumChannel.ccLaw_eq_map_sum_gamma 1 hP]
  have hm_eq : erratumChannel.m = 3 / 2 := rfl
  have hm_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have _ : IsProbabilityMeasure (gammaMeasure (3 / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hm_pos zero_lt_one
  have hm_embed : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
    Measurable.of_eval fun _ ↦ measurable_id
  have hpi : (Measure.pi fun _ : Fin 1 ↦ gammaMeasure (3 / 2) 1) =
      (gammaMeasure (3 / 2) 1).map (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) := by
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [Measure.map_apply hm_embed (MeasurableSet.univ_pi hs), Fin.prod_univ_one]
    congr 1
    ext x
    simp
  rw [hm_eq, hpi, Measure.map_map (by fun_prop) hm_embed]
  have hcomp : ((fun z : Fin 1 → ℝ ↦
        ∑ ι : Fin 1, erratumChannel.ccEigenvalues 1 (fun _ : Fin 1 ↦ (1 : ℝ)) ι * z ι) ∘
      (fun x : ℝ ↦ fun _ : Fin 1 ↦ x)) = fun x : ℝ ↦ (2 / 3) * x := by
    ext x
    simp [erratumChannel_ccEigenvalue_zero]
  rw [hcomp, TauCeti.Probability.gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 2 / 3)]
  norm_num

private lemma cdf_gamma_three_halves_lt_one_ninth :
    ProbabilityTheory.cdf (gammaMeasure (3 / 2) (3 / 2)) (1 / 9) < 1 / 9 := by
  have hm_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have hβ_pos : (0 : ℝ) < 3 / 2 := by norm_num
  have h16_pos : (0 : ℝ) < 1 / 6 := by norm_num
  rw [TauCeti.Probability.cdf_gammaMeasure_eq hm_pos hβ_pos (1 / 9)]
  have harg : (3 : ℝ) / 2 * (1 / 9) = 1 / 6 := by norm_num
  rw [harg, TauCeti.regularizedGamma_eq_div, TauCeti.lowerIncompleteGamma_eq_integral h16_pos.le]
  have hgamma_val : Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi := by
    have h1 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have hsqrt_pi_gt : 3 / 2 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith [Real.pi_gt_three]
  have hgamma_gt : 3 / 4 < Real.Gamma (3 / 2) := by
    rw [hgamma_val]
    linarith
  have hpointwise : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 6),
      t ^ ((3 : ℝ) / 2 - 1) * Real.exp (-t) ≤ 1 / 2 := by
    intro t ht
    have hsub : (3 : ℝ) / 2 - 1 = 1 / 2 := by norm_num
    rw [hsub, ← Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt t ≤ 1 / 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      linarith [ht.2]
    have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
    calc Real.sqrt t * Real.exp (-t) ≤ (1 / 2) * 1 :=
          mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le (by norm_num)
      _ = 1 / 2 := mul_one _
  have hint_mono :
      (∫ t in (0 : ℝ)..(1 / 6), t ^ ((3 : ℝ) / 2 - 1) * Real.exp (-t)) ≤
      ∫ _t in (0 : ℝ)..(1 / 6), (1 / 2 : ℝ) := by
    refine intervalIntegral.integral_mono_on h16_pos.le ?_ intervalIntegrable_const hpointwise
    exact (intervalIntegral.intervalIntegrable_rpow'
      (by norm_num : (-1 : ℝ) < 3 / 2 - 1)).mul_continuousOn (by fun_prop)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_mono
  have hint_lt : (∫ t in (0 : ℝ)..(1 / 6), t ^ ((3 : ℝ) / 2 - 1) * Real.exp (-t)) ≤ 1 / 12 := by
    linarith
  have hdiv_lt :
      (∫ t in (0 : ℝ)..(1 / 6), t ^ ((3 : ℝ) / 2 - 1) * Real.exp (-t)) / Real.Gamma (3 / 2) <
        (1 / 12) / (3 / 4) := by
    have hnum_nn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 6), t ^ ((3 : ℝ) / 2 - 1) * Real.exp (-t) :=
      intervalIntegral.integral_nonneg h16_pos.le fun t ht ↦
        mul_nonneg (Real.rpow_nonneg ht.1 _) (Real.exp_pos _).le
    rw [div_lt_div_iff₀ (Real.Gamma_pos_of_pos hm_pos) (by norm_num)]
    nlinarith
  linarith

/-- Strict discrepancy between `erratumChannel.ccOutage 1 P erratumRate` and the unit-residue
exponential expression $1 - \exp(-\lambda_1 (2^R - 1))$ at non-integer fading order $m = 3/2$. -/
theorem erratumChannel_ccOutage_ne_trunc_residue :
    erratumChannel.ccOutage 1 (fun _ : Fin 1 ↦ (1 : ℝ)) erratumRate ≠
      1 - Real.exp (-erratumChannel.ccEigenRecip 1 (fun _ : Fin 1 ↦ (1 : ℝ)) 0 *
        ((2 : ℝ) ^ erratumRate - 1)) := by
  have hP : ∀ ι : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) ι := fun _ ↦ zero_lt_one
  rw [erratumChannel.ccOutage_eq_cdf 1 hP erratumRate_pos,
    two_rpow_erratumRate_sub_one, erratumChannel_ccLaw_eq_gamma,
    NakagamiChannel.ccEigenRecip_def, erratumChannel_ccEigenvalue_zero]
  have hexp_bound : Real.exp (-(2 / 3 : ℝ)⁻¹ * (1 / 9)) ≤ 6 / 7 := by
    have harg : -(2 / 3 : ℝ)⁻¹ * (1 / 9) = -(1 / 6 : ℝ) := by norm_num
    rw [harg, Real.exp_neg]
    have hadd : (7 : ℝ) / 6 ≤ Real.exp (1 / 6) := by
      linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 6) hadd
    norm_num at hinv
    exact hinv
  linarith [cdf_gamma_three_halves_lt_one_ninth]

/-- Strict discrepancy between `erratumChannel.irOutageLower 1 P erratumRate` and the unit-residue
exponential expression $1 - \exp(-\lambda_1 (2^R - 1))$ at non-integer fading order $m = 3/2$. -/
theorem erratumChannel_irOutageLower_ne_trunc_residue :
    erratumChannel.irOutageLower 1 (fun _ : Fin 1 ↦ (1 : ℝ)) erratumRate ≠
      1 - Real.exp (-erratumChannel.ccEigenRecip 1 (fun _ : Fin 1 ↦ (1 : ℝ)) 0 *
        (1 * ((2 : ℝ) ^ erratumRate - 1))) := by
  have hP : ∀ ι : Fin 1, 0 < (fun _ : Fin 1 ↦ (1 : ℝ)) ι := fun _ ↦ zero_lt_one
  rw [erratumChannel.irOutageLower_eq_cdf_ccLaw zero_lt_one hP erratumRate,
    Nat.cast_one, div_one, two_rpow_erratumRate_sub_one, one_mul,
    erratumChannel_ccLaw_eq_gamma,
    NakagamiChannel.ccEigenRecip_def, erratumChannel_ccEigenvalue_zero]
  have hexp_bound : Real.exp (-(2 / 3 : ℝ)⁻¹ * (1 / 9)) ≤ 6 / 7 := by
    have harg : -(2 / 3 : ℝ)⁻¹ * (1 / 9) = -(1 / 6 : ℝ) := by norm_num
    rw [harg, Real.exp_neg]
    have hadd : (7 : ℝ) / 6 ≤ Real.exp (1 / 6) := by
      linarith [Real.add_one_le_exp (1 / 6 : ℝ)]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 6) hadd
    norm_num at hinv
    exact hinv
  linarith [cdf_gamma_three_halves_lt_one_ninth]

end Papers.arxiv_2209_14768
