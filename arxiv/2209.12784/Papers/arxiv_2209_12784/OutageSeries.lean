module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
   "Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
   arXiv:2209.12784, https://arxiv.org/abs/2209.12784. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Kam-Weng Tam,
"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels",
arXiv:2209.12784 (v1), https://arxiv.org/abs/2209.12784.
Original paper copyright (c) 2022 the author(s), licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12784.FadingDistribution
public import Papers.arxiv_2209_12784.FadingSpace
public import Papers.arxiv_2209_12784.GammaMixture
public import Papers.arxiv_2209_12784.SystemModel
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Infinite Series Representation and Truncation Analysis for Type I HARQ Outage Probability

This module formalizes the joint SNR cumulative distribution function series expansion
(Section III-A, Theorem 1 `\label{the:joint_CDF_mix}`, Eq. (8) `\label{eqn:joint_CDF_of_snrs_the}`),
its proof via Fubini's theorem, confluent hypergeometric series expansion, and Gradshteyn & Ryzhik
incomplete Gamma and Laplace integrals (Appendix A `\label{app:proof_of_the_cdf}`, Eqs. (24)–(27)),
the exact infinite series representation of the $K$-round Type I HARQ outage probability
(Section III-A, Eq. (11) `\label{eqn:out_prob_fina}`), and the degree-truncated outage probability
approximation with its exponential truncation error bound (Section III-B, Eqs. (12)–(15)
`\label{eqn:out_prob_truncated}`–`\label{eqn:trun_err_upp_fur}`), bridged to genuine probability
spaces via `FadingDistribution.lean`, from: Zheng Shi, Shaodan Ma, and Kam-Weng Tam,
*"Outage Analysis on Type I HARQ over Time-Correlated Rayleigh Fading Channels"*,
`arXiv:2209.12784v1`.

## Main declarations

* `Papers.«arxiv-2209.12784».setIntegral_pow_mul_exp_neg_div_Ioc`: Gradshteyn & Ryzhik 3.381.1
  incomplete Gamma integral identity
  $\int_0^z r^n e^{-r / c} \, dr = c^{n + 1} \Upsilon(n + 1, z / c)$.
* `Papers.«arxiv-2209.12784».setIntegral_pow_mul_exp_neg_mul_Ioi`: Gradshteyn & Ryzhik 3.381.4
  Gamma Laplace integral identity $\int_0^\infty t^m e^{-a t} \, dt = m! / a^{m + 1}$.
* `Papers.«arxiv-2209.12784».hasSum_setIntegral_snrCondPdf_Ioc`,
  `Papers.«arxiv-2209.12784».setIntegral_snrCondPdf_Ioc_eq_tsum`: per-round conditional SNR CDF
  series expansion and term-by-term integral (Appendix A, Eq. (26)).
* `Papers.«arxiv-2209.12784».snrJointCdf_eq_setIntegral_prod_setIntegral`: Fubini reduction of the
  $K$-fold joint SNR CDF integral to a 1D integral over $t \in (0, \infty)$ of the product of
  per-round inner integrals (Appendix A, Eq. (25)).
* `Papers.«arxiv-2209.12784».snrJointCdf_eq_prod_mul_integral_prod_setIntegral_tsum`: Appendix A,
  Eq. (26) series expansion inside the per-round integrals.
* `Papers.«arxiv-2209.12784».snrJointCdf_term_eq_mixtureWeight_mul_indepGammaJointCdf`: evaluation
  of each multi-indexed term in Appendix A, Eq. (27) as
  $W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(z)$.
* `Papers.«arxiv-2209.12784».hasSum_snrJointCdf`,
  `Papers.«arxiv-2209.12784».snrJointCdf_eq_tsum`,
  `Papers.«arxiv-2209.12784».hasSum_measureReal_receivedSnr_lt`,
  `Papers.«arxiv-2209.12784».measureReal_receivedSnr_lt_eq_tsum`: Theorem 1
  (`\label{the:joint_CDF_mix}`, Eq. (8)), both analytically and directly on any probability space,
  together with `Papers.«arxiv-2209.12784».tendsto_snrJointCdf_atTop` and
  `Papers.«arxiv-2209.12784».tendsto_snrJointCdf_pi_atTop` (Appendix A, line 276).
* `Papers.«arxiv-2209.12784».hasSum_outageProb`,
  `Papers.«arxiv-2209.12784».outageProb_eq_tsum`,
  `Papers.«arxiv-2209.12784».hasSum_measureReal_outageEvent`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_eq_tsum`: exact series representation of the
  $K$-round Type I HARQ outage probability $\mathcal{P}_{\mathrm{out}}(K)$ (Section III-A,
  Eq. (11)).
* `Papers.«arxiv-2209.12784».truncatedOutageProb`,
  `Papers.«arxiv-2209.12784».outageTruncationError`: the order-$N$ truncated outage probability
  $\tilde{\mathcal{P}}_{\mathrm{out}}(K)$ (Eq. (12)) and truncation error $\varepsilon$ (Eq. (13)).
* `Papers.«arxiv-2209.12784».outageTruncationError_eq_tsum_tail`,
  `Papers.«arxiv-2209.12784».outageTruncationError_le_iSup_mul_tsum_tail`,
  `Papers.«arxiv-2209.12784».outageTruncationError_le_pow`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_sub_truncatedOutageProb_le_pow`: tail series
  representation (Eq. (13)), supremum upper bound (Eq. (14)), and closed-form exponential decay
  bound (Eq. (15)), with convergence theorems
  `Papers.«arxiv-2209.12784».tendsto_outageTruncationError_atTop` and
  `Papers.«arxiv-2209.12784».tendsto_truncatedOutageProb_atTop`.

## Source correspondence

* Section III-A, Theorem 1, Eq. (8) (`\label{the:joint_CDF_mix}`,
  `\label{eqn:joint_CDF_of_snrs_the}`) ↔ `Papers.«arxiv-2209.12784».hasSum_snrJointCdf`,
  `Papers.«arxiv-2209.12784».snrJointCdf_eq_tsum`,
  `Papers.«arxiv-2209.12784».hasSum_measureReal_receivedSnr_lt`,
  `Papers.«arxiv-2209.12784».measureReal_receivedSnr_lt_eq_tsum`
* Section III-A, Eq. (11) (`\label{eqn:out_prob_fina}`) ↔
  `Papers.«arxiv-2209.12784».hasSum_outageProb`, `Papers.«arxiv-2209.12784».outageProb_eq_tsum`,
  `Papers.«arxiv-2209.12784».hasSum_measureReal_outageEvent`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_eq_tsum`
* Section III-B, Eq. (12) (`\label{eqn:out_prob_truncated}`) ↔
  `Papers.«arxiv-2209.12784».truncatedOutageProb`,
  `Papers.«arxiv-2209.12784».truncatedOutageProb_def`
* Section III-B, Eq. (13) (`\label{eqn:trun_erro_def}`) ↔
  `Papers.«arxiv-2209.12784».outageTruncationError`,
  `Papers.«arxiv-2209.12784».outageTruncationError_def`,
  `Papers.«arxiv-2209.12784».outageTruncationError_eq_tsum_tail`
* Section III-B, Eq. (14) (`\label{eqn:truncate_err_upper}`) ↔
  `Papers.«arxiv-2209.12784».outageTruncationError_le_iSup_mul_tsum_tail`
* Section III-B, Eq. (15) (`\label{eqn:trun_err_upp_fur}`) ↔
  `Papers.«arxiv-2209.12784».outageTruncationError_le_pow`,
  `Papers.«arxiv-2209.12784».measureReal_outageEvent_sub_truncatedOutageProb_le_pow`,
  `Papers.«arxiv-2209.12784».tendsto_outageTruncationError_atTop`,
  `Papers.«arxiv-2209.12784».tendsto_truncatedOutageProb_atTop`
* Appendix A, Eq. (25) (`\label{eqn:cdf_der_from_lemma_1}`) ↔
  `Papers.«arxiv-2209.12784».snrJointCdf_eq_setIntegral_prod_setIntegral`
* Appendix A, Eq. (26) (`\label{eqn:cdf_der_serie_exp}`) ↔
  `Papers.«arxiv-2209.12784».hasSum_setIntegral_snrCondPdf_Ioc`,
  `Papers.«arxiv-2209.12784».setIntegral_snrCondPdf_Ioc_eq_tsum`,
  `Papers.«arxiv-2209.12784».snrJointCdf_eq_prod_mul_integral_prod_setIntegral_tsum`
* Appendix A, Eq. (27) (`\label{eqn:cdf_exchan_order_give}`) ↔
  `Papers.«arxiv-2209.12784».setIntegral_pow_mul_exp_neg_div_Ioc`,
  `Papers.«arxiv-2209.12784».setIntegral_pow_mul_exp_neg_mul_Ioi`,
  `Papers.«arxiv-2209.12784».snrJointCdf_term_eq_mixtureWeight_mul_indepGammaJointCdf`,
  `Papers.«arxiv-2209.12784».snrJointCdf_eq_tsum_expanded`
* Appendix A, line 276 (`\lim_{z_1,\dots,z_K \to \infty} F_{\gamma_1,\dots,\gamma_K} = 1`) ↔
  `Papers.«arxiv-2209.12784».tendsto_snrJointCdf_atTop`,
  `Papers.«arxiv-2209.12784».tendsto_snrJointCdf_pi_atTop`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Nat NNReal ENNReal Topology

namespace Papers.arxiv_2209_12784

variable {K : ℕ}

/-! ### 1. Gradshteyn & Ryzhik Integral Identities (Appendix A, Eq. (27)) -/

/-- Gradshteyn & Ryzhik 3.381.1 lower incomplete Gamma integral identity: for $n \in \mathbb{N}$,
$c > 0$, and $z \ge 0$,
$\int_{r \in (0, z]} r^n \exp(-r / c) \, dr = c^{n + 1} \Upsilon(n + 1, z / c)$. -/
theorem setIntegral_pow_mul_exp_neg_div_Ioc (n : ℕ) {c z : ℝ} (hc : 0 < c) (hz : 0 ≤ z) :
    (∫ r in Set.Ioc (0 : ℝ) z, r ^ n * Real.exp (-(r / c))) =
      c ^ (n + 1) * TauCeti.lowerIncompleteGamma ((n : ℝ) + 1) (z / c) := by
  rw [← intervalIntegral.integral_of_le hz,
    lowerIncompleteGamma_nat_add_one_eq_integral n (div_nonneg hz hc.le)]
  have hcomp := intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := z) (c := c)
    (fun u : ℝ ↦ u ^ n * Real.exp (-u)) hc.ne'
  simp only [zero_div, smul_eq_mul] at hcomp
  have hrew : (∫ r in (0 : ℝ)..z, r ^ n * Real.exp (-(r / c))) =
      c ^ n * ∫ r in (0 : ℝ)..z, (r / c) ^ n * Real.exp (-(r / c)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    rw [div_pow, ← mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hc.ne')]
  rw [hrew, hcomp, ← mul_assoc, ← pow_succ]

/-- Gradshteyn & Ryzhik 3.381.4 Gamma Laplace integral identity: for $m \in \mathbb{N}$ and
$a > 0$, $\int_{t \in (0, \infty)} t^m \exp(-(a t)) \, dt = m! / a^{m + 1}$. -/
theorem setIntegral_pow_mul_exp_neg_mul_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a * t))) = (m.factorial : ℝ) / a ^ (m + 1) := by
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hm ha
  have hcongr : (∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a * t))) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ (((m : ℝ) + 1) - 1) * Real.exp (-(a * t)) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [add_sub_cancel_right, Real.rpow_natCast]
  rw [hcongr, h, Real.Gamma_nat_eq_factorial, ← Nat.cast_add_one, Real.rpow_natCast,
    one_div, inv_pow, inv_mul_eq_div]

/-- For $m \in \mathbb{N}$ and $a > 0$, $t \mapsto t^m \exp(-(a t))$ is integrable on
$(0, \infty)$. -/
theorem integrableOn_pow_mul_exp_neg_mul_Ioi (m : ℕ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ m * Real.exp (-(a * t))) (Set.Ioi (0 : ℝ)) := by
  by_contra hnot
  have hzero : (∫ t in Set.Ioi (0 : ℝ), t ^ m * Real.exp (-(a * t))) = 0 := integral_undef hnot
  rw [setIntegral_pow_mul_exp_neg_mul_Ioi m ha] at hzero
  have hpos : 0 < (m.factorial : ℝ) / a ^ (m + 1) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) (pow_pos ha (m + 1))
  linarith

/-! ### 2. Per-Round Conditional SNR CDF Series Expansion (Appendix A, Eq. (26)) -/

/-- Pointwise series expansion of the smooth conditional SNR PDF kernel `snrCondPdfKernel`. -/
theorem hasSum_snrCondPdfKernel (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K) (r_k : ℝ) :
    HasSum
      (fun n_k : ℕ ↦
        (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
          Real.exp (-((r_k + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
            (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
          ((ρ ^ (2 * roundDelayExp δ k) * t * r_k /
            (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ n_k /
            ((n_k.factorial : ℝ) ^ 2)))
      (snrCondPdfKernel ρ δ P σ t k r_k) := by
  rw [snrCondPdfKernel_def]
  exact (hasSum_hypergeom0F1One _).mul_left _

/-- Pointwise series expansion of the conditional SNR PDF factor `snrCondPdf` on `0 < r_k`. -/
theorem hasSum_snrCondPdf (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K)
    {r_k : ℝ} (hr : 0 < r_k) :
    HasSum
      (fun n_k : ℕ ↦
        (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
          Real.exp (-((r_k + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * t) /
            (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
          ((ρ ^ (2 * roundDelayExp δ k) * t * r_k /
            (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ n_k /
            ((n_k.factorial : ℝ) ^ 2)))
      (snrCondPdf ρ δ P σ t k r_k) := by
  rw [snrCondPdf_of_pos ρ δ P σ t k hr]
  exact hasSum_snrCondPdfKernel ρ δ P σ t k r_k

/-- Continuity of the conditional SNR PDF kernel `(t, r_k) ↦ snrCondPdfKernel ρ δ P σ t k r_k`. -/
@[fun_prop]
theorem continuous_snrCondPdfKernel_uncurry (ρ δ : ℝ) (P σ : Fin K → ℝ) (k : Fin K) :
    Continuous (fun p : ℝ × ℝ ↦ snrCondPdfKernel ρ δ P σ p.1 k p.2) := by
  have h : (fun p : ℝ × ℝ ↦ snrCondPdfKernel ρ δ P σ p.1 k p.2) = fun p : ℝ × ℝ ↦
      (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
        Real.exp (-((p.2 + P k * (σ k) ^ 2 * ρ ^ (2 * roundDelayExp δ k) * p.1) /
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
        hypergeom0F1One (ρ ^ (2 * roundDelayExp δ k) * p.1 * p.2 /
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) := by
    ext p; rw [snrCondPdfKernel_def]
  rw [h]; fun_prop

/-- Continuity of `r_k ↦ snrCondPdfKernel ρ δ P σ t k r_k` for fixed `t`. -/
@[fun_prop]
theorem continuous_snrCondPdfKernel (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K) :
    Continuous (snrCondPdfKernel ρ δ P σ t k) :=
  (continuous_snrCondPdfKernel_uncurry ρ δ P σ k).comp (continuous_const.prodMk continuous_id)

/-- Continuity of `r_k ↦ snrCondPdf ρ δ P σ t k r_k` on the positive half-line `(0, ∞)`. -/
theorem continuousOn_snrCondPdf (ρ δ : ℝ) (P σ : Fin K → ℝ) (t : ℝ) (k : Fin K) :
    ContinuousOn (snrCondPdf ρ δ P σ t k) (Set.Ioi (0 : ℝ)) :=
  (continuous_snrCondPdfKernel ρ δ P σ t k).continuousOn.congr fun _ hr ↦
    snrCondPdf_of_pos ρ δ P σ t k (mem_Ioi.mp hr)

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, $t \ge 0$, and $z_k \ge 0$,
integrating the hypergeometric series expansion of `snrCondPdf` term-by-term over $(0, z_k]$ yields
the incomplete Gamma series of the per-round conditional SNR CDF. -/
theorem hasSum_setIntegral_snrCondPdf_Ioc {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (k : Fin K)
    (hP : 0 < P k) (hσ : σ k ≠ 0) {z_k : ℝ} (hz : 0 ≤ z_k) :
    HasSum
      (fun n_k : ℕ ↦
        Real.exp (-((ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) * t)) *
          (((ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) * t) ^ n_k /
            (n_k.factorial : ℝ)) *
          (TauCeti.lowerIncompleteGamma ((n_k : ℝ) + 1)
            (z_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) /
            (n_k.factorial : ℝ)))
      (∫ r_k in Set.Ioc (0 : ℝ) z_k, snrCondPdf ρ δ P σ t k r_k) := by
  set q := ρ ^ (2 * roundDelayExp δ k)
  set omq := 1 - q
  set c := P k * (σ k) ^ 2 * omq
  set u := q / omq
  have hq : 0 ≤ q := rpow_two_mul_roundDelayExp_nonneg hρ0 δ k
  have homq : 0 < omq := one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hc : 0 < c := mul_pos (mul_pos hP (sq_pos_of_ne_zero hσ)) homq
  have hu : 0 ≤ u := div_nonneg hq homq.le
  let F : ℕ → ℝ → ℝ := fun n_k r_k ↦
    (1 / c) * Real.exp (-((r_k + P k * (σ k) ^ 2 * q * t) / c)) *
      ((q * t * r_k / (P k * (σ k) ^ 2 * omq ^ 2)) ^ n_k / ((n_k.factorial : ℝ) ^ 2))
  have hF_nonneg : ∀ n_k : ℕ, ∀ r_k ∈ Set.Ioc (0 : ℝ) z_k, 0 ≤ F n_k r_k := fun n_k r_k hr ↦ by
    have hr0 : 0 ≤ r_k := hr.1.le; dsimp [F]; positivity
  have hkernel_eq :
      (∫ r_k in Set.Ioc (0 : ℝ) z_k, snrCondPdf ρ δ P σ t k r_k) =
        ∫ r_k in Set.Ioc (0 : ℝ) z_k, snrCondPdfKernel ρ δ P σ t k r_k :=
    setIntegral_congr_fun measurableSet_Ioc fun r_k hr ↦
      snrCondPdf_of_pos ρ δ P σ t k hr.1
  have hF_int : HasSum (fun n_k : ℕ ↦ ∫ r_k in Set.Ioc (0 : ℝ) z_k, F n_k r_k)
      (∫ r_k in Set.Ioc (0 : ℝ) z_k, snrCondPdfKernel ρ δ P σ t k r_k) := by
    refine hasSum_integral_of_dominated_convergence F
      (fun n_k ↦ (by fun_prop : Continuous (F n_k)).aestronglyMeasurable)
      (fun n_k ↦ ?_) ?_ ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r_k hr
      rw [Real.norm_of_nonneg (hF_nonneg n_k r_k hr)]
    · exact ae_of_all _ fun r_k ↦ (hasSum_snrCondPdfKernel ρ δ P σ t k r_k).summable
    · have htsum_eq :
          (fun r_k : ℝ ↦ ∑' n_k : ℕ, F n_k r_k) = snrCondPdfKernel ρ δ P σ t k :=
        funext fun r_k ↦ (hasSum_snrCondPdfKernel ρ δ P σ t k r_k).tsum_eq
      rw [htsum_eq]; exact (continuous_snrCondPdfKernel ρ δ P σ t k).integrableOn_Ioc
    · exact ae_of_all _ fun r_k ↦ hasSum_snrCondPdfKernel ρ δ P σ t k r_k
  rw [← hkernel_eq] at hF_int
  refine hF_int.congr_fun fun n_k ↦ ?_
  have hF_rw : ∀ r_k : ℝ, F n_k r_k =
      ((1 / c) * Real.exp (-(u * t)) * ((u * t / c) ^ n_k / ((n_k.factorial : ℝ) ^ 2))) *
        (r_k ^ n_k * Real.exp (-(r_k / c))) := fun r_k ↦ by
    have hP_ne : P k ≠ 0 := hP.ne'
    have hσ_ne : (σ k) ^ 2 ≠ 0 := pow_ne_zero 2 hσ
    have homq_ne : omq ≠ 0 := homq.ne'
    have hexp : -((r_k + P k * (σ k) ^ 2 * q * t) / c) = -(u * t) + -(r_k / c) := by
      dsimp [c, u]; field_simp; ring
    have hbase : q * t * r_k / (P k * (σ k) ^ 2 * omq ^ 2) = (u * t / c) * r_k := by
      dsimp [c, u]; field_simp
    dsimp [F]; rw [hexp, Real.exp_add, hbase, mul_pow]; ring
  simp_rw [hF_rw, integral_const_mul, setIntegral_pow_mul_exp_neg_div_Ioc n_k hc hz]
  have hc_ne : c ≠ 0 := hc.ne'
  have hfac_ne : (n_k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n_k)
  rw [div_pow, pow_succ]; field_simp; ring

/-- Closed-form series expansion of the per-round conditional SNR CDF
$\int_0^{z_k} \mathrm{snrCondPdf}(\rho, \delta, P, \sigma, t, k, r_k) \, dr_k$. -/
theorem setIntegral_snrCondPdf_Ioc_eq_tsum {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (k : Fin K)
    (hP : 0 < P k) (hσ : σ k ≠ 0) {z_k : ℝ} (hz : 0 ≤ z_k) :
    (∫ r_k in Set.Ioc (0 : ℝ) z_k, snrCondPdf ρ δ P σ t k r_k) =
      ∑' n_k : ℕ,
        Real.exp (-((ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) * t)) *
          (((ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) * t) ^ n_k /
            (n_k.factorial : ℝ)) *
          (TauCeti.lowerIncompleteGamma ((n_k : ℝ) + 1)
            (z_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) /
            (n_k.factorial : ℝ)) :=
  (hasSum_setIntegral_snrCondPdf_Ioc hρ0 hρ1 hδ ht k hP hσ hz).tsum_eq.symm

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, and $t \ge 0$,
the per-round conditional SNR CDF integral over $(0, z_k]$ is nonnegative. -/
theorem setIntegral_snrCondPdf_Ioc_nonneg {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (k : Fin K)
    (hP : 0 < P k) (z_k : ℝ) :
    0 ≤ ∫ r_k in Set.Ioc (0 : ℝ) z_k, snrCondPdf ρ δ P σ t k r_k :=
  setIntegral_nonneg measurableSet_Ioc fun r _ ↦
    snrCondPdf_nonneg hρ0 hρ1 hδ P σ ht k hP.le r

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, $t \ge 0$, and $z_k \ge 0$,
the per-round conditional SNR CDF integral over $(0, z_k]$ is bounded above by $1$. -/
theorem setIntegral_snrCondPdf_Ioc_le_one {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) {t : ℝ} (ht : 0 ≤ t) (k : Fin K)
    (hP : 0 < P k) (hσ : σ k ≠ 0) {z_k : ℝ} (hz : 0 ≤ z_k) :
    (∫ r_k in Set.Ioc (0 : ℝ) z_k, snrCondPdf ρ δ P σ t k r_k) ≤ 1 := by
  set u := (ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) * t
  have hq : 0 ≤ ρ ^ (2 * roundDelayExp δ k) := rpow_two_mul_roundDelayExp_nonneg hρ0 δ k
  have homq : 0 < 1 - ρ ^ (2 * roundDelayExp δ k) :=
    one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hu : 0 ≤ u := mul_nonneg (div_nonneg hq homq.le) ht
  have hsum1 : HasSum (fun n_k : ℕ ↦ Real.exp (-u) * (u ^ n_k / (n_k.factorial : ℝ))) 1 := by
    have hexp := (NormedSpace.expSeries_div_hasSum_exp u).mul_left (Real.exp (-u))
    rwa [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hexp
  refine hasSum_le (fun n_k ↦ ?_)
    (hasSum_setIntegral_snrCondPdf_Ioc hρ0 hρ1 hδ ht k hP hσ hz) hsum1
  have hreg_le : TauCeti.lowerIncompleteGamma ((n_k : ℝ) + 1)
      (z_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) /
      (n_k.factorial : ℝ) ≤ 1 := by
    rw [← Real.Gamma_nat_eq_factorial, ← TauCeti.regularizedGamma_eq_div]
    exact TauCeti.regularizedGamma_le_one _ _
  exact mul_le_of_le_one_right (by positivity) hreg_le

/-! ### 3. Fubini Reduction and Series Expansion of the Joint SNR CDF (Appendix A, Eqs. (25)–(27)
and Theorem 1, Eq. (8)) -/

/-- Fubini–Tonelli reduction of the $K$-dimensional joint SNR CDF integral `snrJointCdf` to a 1D
integral over $t \in (0, \infty)$ of the product of per-round inner integrals over
$r_k \in (0, z_k]$ (Appendix A, Eq. (25)). -/
theorem snrJointCdf_eq_setIntegral_prod_setIntegral {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    snrJointCdf ρ δ P σ z =
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t) *
          ∏ k : Fin K, ∫ r_k in Set.Ioc (0 : ℝ) (z k), snrCondPdf ρ δ P σ t k r_k := by
  rw [snrJointCdf_eq_kernel_integral]
  let S : Set (Fin K → ℝ) := Set.pi Set.univ (fun k : Fin K ↦ Set.Ioc (0 : ℝ) (z k))
  let μ : Measure (Fin K → ℝ) := volume.restrict S
  let ν : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let f : (Fin K → ℝ) → ℝ → ℝ :=
    fun r t ↦ Real.exp (-t) * ∏ k : Fin K, snrCondPdfKernel ρ δ P σ t k (r k)
  have hμ_eq : μ = Measure.pi (fun k : Fin K ↦ volume.restrict (Set.Ioc (0 : ℝ) (z k))) :=
    Measure.restrict_pi_pi (fun _ : Fin K ↦ (volume : Measure ℝ))
      (fun k : Fin K ↦ Set.Ioc (0 : ℝ) (z k))
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hf_cont : Continuous (Function.uncurry f) := by
    have h : Function.uncurry f = fun p : (Fin K → ℝ) × ℝ ↦
        Real.exp (-p.2) * ∏ k : Fin K, snrCondPdfKernel ρ δ P σ p.2 k (p.1 k) := by
      ext p; rfl
    rw [h]
    refine Continuous.mul (by fun_prop) (continuous_finsetProd Finset.univ fun k _ ↦ ?_)
    exact (continuous_snrCondPdfKernel_uncurry ρ δ P σ k).comp
      (continuous_snd.prodMk ((continuous_apply k).comp continuous_fst))
  have hf_inner_int : ∀ t : ℝ, Integrable (fun r ↦ f r t) μ := fun t ↦ by
    rw [hμ_eq]
    refine (Integrable.fintype_prod (f := fun k r_k ↦ snrCondPdfKernel ρ δ P σ t k r_k)
      fun k ↦ (continuous_snrCondPdfKernel ρ δ P σ t k).integrableOn_Ioc).const_mul
        (Real.exp (-t))
  have hf_inner_eq : ∀ t : ℝ, (∫ r, f r t ∂μ) = Real.exp (-t) *
      ∏ k : Fin K, ∫ r_k in Set.Ioc (0 : ℝ) (z k), snrCondPdf ρ δ P σ t k r_k := fun t ↦ by
    dsimp [f]
    rw [integral_const_mul, hμ_eq,
      integral_fintype_prod_eq_prod (fun k r_k ↦ snrCondPdfKernel ρ δ P σ t k r_k)]
    congr 1
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    exact setIntegral_congr_fun measurableSet_Ioc fun r_k hr ↦
      (snrCondPdf_of_pos ρ δ P σ t k hr.1).symm
  have hf_prod_int : Integrable (Function.uncurry f) (μ.prod ν) := by
    rw [integrable_prod_iff' hf_cont.aestronglyMeasurable]
    refine ⟨ae_of_all _ hf_inner_int, ?_⟩
    have hexp_int : Integrable (fun t : ℝ ↦ Real.exp (-t)) ν := by
      have h0 := integrableOn_pow_mul_exp_neg_mul_Ioi 0 zero_lt_one
      simp only [pow_zero, one_mul] at h0; exact h0
    refine hexp_int.mono'
      hf_cont.norm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
    have hnorm_eq : (∫ r, ‖Function.uncurry f (r, t)‖ ∂μ) = ∫ r, f r t ∂μ := by
      refine setIntegral_congr_fun hS_meas fun r hr ↦ Real.norm_of_nonneg ?_
      exact mul_nonneg (Real.exp_nonneg _) (Finset.prod_nonneg fun k _ ↦
        snrCondPdfKernel_nonneg hρ0 hρ1 hδ P σ ht0 k (hP k).le (hr k (mem_univ k)).1.le)
    rw [Real.norm_of_nonneg (integral_nonneg fun r ↦ norm_nonneg _), hnorm_eq, hf_inner_eq t]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) (Finset.prod_le_one₀
      (fun k _ ↦ setIntegral_snrCondPdf_Ioc_nonneg hρ0 hρ1 hδ ht0 k (hP k) (z k))
      (fun k _ ↦ setIntegral_snrCondPdf_Ioc_le_one hρ0 hρ1 hδ ht0 k (hP k) (hσ k) (hz k)))
  rw [integral_integral_swap hf_prod_int]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hf_inner_eq t

/-- Expansion of the joint SNR CDF after substituting the series representation of
${}_0F_1(; 1; \cdot)$ inside each per-round integral and factoring out
$\prod_{k=1}^K \frac{1}{P_k \sigma_k^2 (1 - \rho^{2(k+\delta-1)})}$ and
$\exp\left(-(1 + \sum_{k=1}^K \frac{\rho^{2(k+\delta-1)}}{1 - \rho^{2(k+\delta-1)}}) t\right)$
(Appendix A, Eq. (26)). -/
theorem snrJointCdf_eq_prod_mul_integral_prod_setIntegral_tsum {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    snrJointCdf ρ δ P σ z =
      (∏ k : Fin K, (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
        ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-((1 + corrRatioSum ρ δ K) * t)) *
            ∏ k : Fin K,
              ∫ r_k in Set.Ioc (0 : ℝ) (z k),
                Real.exp (-(r_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
                  ∑' n_k : ℕ,
                    ((ρ ^ (2 * roundDelayExp δ k) * t * r_k /
                      (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ n_k /
                      ((n_k.factorial : ℝ) ^ 2)) := by
  rw [snrJointCdf_eq_setIntegral_prod_setIntegral hP hσ hρ0 hρ1 hδ hz, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hinner : ∀ k : Fin K,
      (∫ r_k in Set.Ioc (0 : ℝ) (z k), snrCondPdf ρ δ P σ t k r_k) =
        (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) *
          Real.exp (-((ρ ^ (2 * roundDelayExp δ k) /
            (1 - ρ ^ (2 * roundDelayExp δ k))) * t)) *
          ∫ r_k in Set.Ioc (0 : ℝ) (z k),
            Real.exp (-(r_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
              ∑' n_k : ℕ,
                ((ρ ^ (2 * roundDelayExp δ k) * t * r_k /
                  (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ n_k /
                  ((n_k.factorial : ℝ) ^ 2)) := fun k ↦ by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r_k hr ↦ ?_
    rw [snrCondPdf_of_pos ρ δ P σ t k hr.1, snrCondPdfKernel_def,
      ← (hasSum_hypergeom0F1One _).tsum_eq]
    set q := ρ ^ (2 * roundDelayExp δ k)
    set omq := 1 - q
    have hPσ : P k * (σ k) ^ 2 ≠ 0 := mul_ne_zero (hP k).ne' (pow_ne_zero 2 (hσ k))
    have hexp : -((r_k + P k * (σ k) ^ 2 * q * t) / (P k * (σ k) ^ 2 * omq)) =
        -((q / omq) * t) + -(r_k / (P k * (σ k) ^ 2 * omq)) := by
      rw [add_div, mul_assoc (P k * (σ k) ^ 2), mul_div_mul_left (q * t) omq hPσ,
        div_mul_eq_mul_div, neg_add, add_comm]
    rw [hexp, Real.exp_add]; ring
  simp_rw [hinner, Finset.prod_mul_distrib, ← Real.exp_sum]
  have hsum_exp : Real.exp (-t) *
      Real.exp (∑ k : Fin K,
        -((ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) * t)) =
      Real.exp (-((1 + corrRatioSum ρ δ K) * t)) := by
    rw [← Real.exp_add]; congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    have hS : (∑ k : Fin K,
        ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) =
        corrRatioSum ρ δ K := by
      rw [corrRatioSum_def]; simp_rw [roundDelayExp_def]
    rw [hS]; ring
  rw [← hsum_exp]; ring

private lemma hasSum_mul_of_nonneg {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ} {a b : ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hg0 : ∀ j, 0 ≤ g j) (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × κ ↦ f p.1 * g p.2) (a * b) :=
  hf.mul hg (Summable.mul_of_nonneg hf.summable hg.summable (Pi.le_def.mpr hf0) (Pi.le_def.mpr hg0))

private lemma hasSum_pi_prod_of_nonneg {K : ℕ} {f : Fin K → ℕ → ℝ} {a : Fin K → ℝ}
    (hf0 : ∀ k n, 0 ≤ f k n) (hf : ∀ k, HasSum (f k) (a k)) :
    HasSum (fun n : Fin K → ℕ ↦ ∏ k : Fin K, f k (n k)) (∏ k : Fin K, a k) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have ih' := ih (f := fun k ↦ f k.succ) (a := fun k ↦ a k.succ)
      (fun k n ↦ hf0 k.succ n) (fun k ↦ hf k.succ)
    have hmul := hasSum_mul_of_nonneg (hf0 0)
      (fun n ↦ Finset.prod_nonneg fun k _ ↦ hf0 k.succ (n k)) (hf 0) ih'
    let e : ℕ × (Fin K → ℕ) ≃ (Fin (K + 1) → ℕ) := Fin.consEquiv (fun _ : Fin (K + 1) ↦ ℕ)
    rw [← e.hasSum_iff, Fin.prod_univ_succ]
    refine hmul.congr_fun fun p ↦ ?_
    dsimp [e]; rw [Fin.prod_univ_succ, Fin.cons_zero]; simp

/-- For each multi-index $\mathbf{n} \in \mathbb{N}^K$, evaluating the $t$-integral via
Gradshteyn & Ryzhik 3.381.4 and the $K$ inner $r_k$-integrals via Gradshteyn & Ryzhik 3.381.1
yields $W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ (Appendix A, Eq. (27)). -/
theorem snrJointCdf_term_eq_mixtureWeight_mul_indepGammaJointCdf {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    (∏ k : Fin K, (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
      (∏ k : Fin K,
        ((ρ ^ (2 * roundDelayExp δ k) /
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ (n k) /
          (((n k).factorial : ℝ) ^ 2))) *
      (∫ t in Set.Ioi (0 : ℝ),
        t ^ (∑ k : Fin K, n k) * Real.exp (-((1 + corrRatioSum ρ δ K) * t))) *
      (∏ k : Fin K,
        ∫ r_k in Set.Ioc (0 : ℝ) (z k),
          r_k ^ (n k) *
            Real.exp (-(r_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))))) =
      mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z := by
  have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  rw [setIntegral_pow_mul_exp_neg_mul_Ioi (∑ k : Fin K, n k) h1S]
  have hinner : ∀ k : Fin K,
      (∫ r_k in Set.Ioc (0 : ℝ) (z k),
        r_k ^ (n k) *
          Real.exp (-(r_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))))) =
        (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))) ^ (n k + 1) *
          TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1)
            (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) := fun k ↦
    setIntegral_pow_mul_exp_neg_div_Ioc (n k)
      (mul_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k)))
        (one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k)) (hz k)
  simp_rw [hinner, Finset.prod_mul_distrib]
  rw [mixtureWeight_def, indepGammaJointCdf_def]
  simp_rw [← roundDelayExp_def]
  have h1S_pow : (1 + corrRatioSum ρ δ K) ^ (∑ k : Fin K, n k + 1) =
      (1 + corrRatioSum ρ δ K) * ∏ k : Fin K, (1 + corrRatioSum ρ δ K) ^ (n k) := by
    rw [pow_succ', Finset.prod_pow_eq_pow_sum]
  rw [h1S_pow]
  have hprod_cancel :
      (∏ k : Fin K, (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
        (∏ k : Fin K, ((ρ ^ (2 * roundDelayExp δ k) /
          (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ (n k) /
          (((n k).factorial : ℝ) ^ 2))) *
        (∏ k : Fin K, (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))) ^ (n k + 1)) =
        (∏ k : Fin K,
            (ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))) ^ (n k)) /
          ((∏ k : Fin K, ((n k).factorial : ℝ)) * (∏ k : Fin K, ((n k).factorial : ℝ))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
      ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    set q := ρ ^ (2 * roundDelayExp δ k)
    set omq := 1 - q
    set c := P k * (σ k) ^ 2 * omq
    have homq : 0 < omq := one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
    have hc : 0 < c := mul_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k))) homq
    have hc_ne : c ≠ 0 := hc.ne'
    have homq_ne : omq ≠ 0 := homq.ne'
    have hfac_ne : ((n k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n k))
    have hdenom : P k * (σ k) ^ 2 * omq ^ 2 = c * omq := by dsimp [c]; ring
    rw [hdenom, pow_succ c, div_pow, div_pow, mul_pow, sq ((n k).factorial : ℝ)]
    field_simp
  set A := ∏ k : Fin K, (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))
  set B := ∏ k : Fin K, ((ρ ^ (2 * roundDelayExp δ k) /
    (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ (n k) /
    (((n k).factorial : ℝ) ^ 2))
  set C := ∏ k : Fin K, (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))) ^ (n k + 1)
  have hassoc : A * B * (((∑ k : Fin K, n k).factorial : ℝ) /
      ((1 + corrRatioSum ρ δ K) * ∏ k : Fin K, (1 + corrRatioSum ρ δ K) ^ (n k))) *
      (C * ∏ k : Fin K, TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1)
        (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) =
    (A * B * C) * (((∑ k : Fin K, n k).factorial : ℝ) /
      ((1 + corrRatioSum ρ δ K) * ∏ k : Fin K, (1 + corrRatioSum ρ δ K) ^ (n k))) *
      ∏ k : Fin K, TauCeti.lowerIncompleteGamma ((n k : ℝ) + 1)
        (z k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))) := by ring
  rw [hassoc, hprod_cancel]
  simp only [div_pow, Finset.prod_div_distrib]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Theorem 1 (`\label{the:joint_CDF_mix}`, Eq. (8))**: the joint CDF
$F_{\gamma_1, \dots, \gamma_K}(z_1, \dots, z_K)$ of the received SNRs is the sum of the convergent
negative-multinomial series
$\sum_{\mathbf{n} \in \mathbb{N}^K} W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$. -/
theorem hasSum_snrJointCdf {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    HasSum (fun n : Fin K → ℕ ↦ mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z)
      (snrJointCdf ρ δ P σ z) := by
  rw [snrJointCdf_eq_setIntegral_prod_setIntegral hP hσ hρ0 hρ1 hδ hz]
  let u : Fin K → ℝ := fun k ↦
    ρ ^ (2 * roundDelayExp δ k) / (1 - ρ ^ (2 * roundDelayExp δ k))
  let c : Fin K → ℝ := fun k ↦ P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))
  let g : Fin K → ℕ → ℝ := fun k m ↦
    TauCeti.lowerIncompleteGamma ((m : ℝ) + 1) (z k / c k) / (m.factorial : ℝ)
  let F : (Fin K → ℕ) → ℝ → ℝ := fun n t ↦
    (∏ k : Fin K, ((u k) ^ (n k) * g k (n k) / ((n k).factorial : ℝ))) *
      (t ^ (∑ k : Fin K, n k) * Real.exp (-((1 + corrRatioSum ρ δ K) * t)))
  have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  have hu : ∀ k, 0 ≤ u k := fun k ↦ div_nonneg (rpow_two_mul_roundDelayExp_nonneg hρ0 δ k)
    (one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k).le
  have hg : ∀ k m, 0 ≤ g k m := fun k m ↦
    div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _) (by positivity)
  have hF_nonneg : ∀ n : Fin K → ℕ, ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ F n t := fun n t ht ↦ by
    have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le; dsimp [F]
    refine mul_nonneg (Finset.prod_nonneg fun k _ ↦ ?_) (by positivity)
    exact div_nonneg (mul_nonneg (pow_nonneg (hu k) _) (hg k (n k))) (by positivity)
  have hF_int : ∀ n : Fin K → ℕ, IntegrableOn (F n) (Set.Ioi (0 : ℝ)) := fun n ↦
    (integrableOn_pow_mul_exp_neg_mul_Ioi (∑ k : Fin K, n k) h1S).const_mul _
  have hF_eval : ∀ n : Fin K → ℕ, (∫ t in Set.Ioi (0 : ℝ), F n t) =
      mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z := fun n ↦ by
    dsimp only [F]
    rw [integral_const_mul, setIntegral_pow_mul_exp_neg_mul_Ioi (∑ k : Fin K, n k) h1S]
    have hmw : mixtureWeight ρ δ n = (1 / (1 + corrRatioSum ρ δ K)) *
        (((∑ k : Fin K, n k).factorial : ℝ) / (∏ k : Fin K, ((n k).factorial : ℝ))) *
        ∏ k : Fin K, (u k / (1 + corrRatioSum ρ δ K)) ^ (n k) := by
      rw [mixtureWeight_def]; simp_rw [← roundDelayExp_def]; rfl
    have hcdf : indepGammaJointCdf ρ δ P σ n z = ∏ k : Fin K, g k (n k) := by
      rw [indepGammaJointCdf_def]; simp_rw [← roundDelayExp_def]; rfl
    rw [hmw, hcdf, pow_succ', ← Finset.prod_pow_eq_pow_sum]
    simp only [div_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hF_norm_eval : ∀ n : Fin K → ℕ, (∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) =
      mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z := fun n ↦ by
    rw [← hF_eval n]
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ Real.norm_of_nonneg (hF_nonneg n t ht)
  have hF_sum : Summable (fun n : Fin K → ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    simp_rw [hF_norm_eval]
    exact (summable_mixtureWeight hρ0 hρ1 hδ).of_nonneg_of_le
      (fun n ↦ mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
        (indepGammaJointCdf_nonneg ρ δ P σ n z))
      (fun n ↦ mul_le_of_le_one_right (mixtureWeight_nonneg hρ0 hρ1 hδ n)
        (indepGammaJointCdf_le_one ρ δ P σ n z))
  have hhasSum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  simp_rw [hF_eval] at hhasSum
  convert hhasSum using 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 ≤ t := (mem_Ioi.mp ht).le
  have hpt : HasSum (fun n : Fin K → ℕ ↦ F n t)
      (Real.exp (-t) *
        ∏ k : Fin K, ∫ r_k in Set.Ioc (0 : ℝ) (z k), snrCondPdf ρ δ P σ t k r_k) := by
    have hprod_sum := hasSum_pi_prod_of_nonneg
      (f := fun k m ↦ Real.exp (-(u k * t)) * ((u k * t) ^ m / (m.factorial : ℝ)) * g k m)
      (a := fun k ↦ ∫ r_k in Set.Ioc (0 : ℝ) (z k), snrCondPdf ρ δ P σ t k r_k)
      (fun k m ↦ by have := hu k; have := hg k m; positivity)
      (fun k ↦ hasSum_setIntegral_snrCondPdf_Ioc hρ0 hρ1 hδ ht0 k (hP k) (hσ k) (hz k))
    refine (hprod_sum.mul_left (Real.exp (-t))).congr_fun fun n ↦ ?_
    dsimp only [F]
    have hexp_sum : Real.exp (-t) * (∏ k : Fin K, Real.exp (-(u k * t))) =
        Real.exp (-((1 + corrRatioSum ρ δ K) * t)) := by
      rw [← Real.exp_sum, ← Real.exp_add]; congr 1
      rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
      have hS : (∑ k : Fin K, u k) = corrRatioSum ρ δ K := by
        dsimp [u]; rw [corrRatioSum_def]; simp_rw [roundDelayExp_def]
      rw [hS]; ring
    have ht_pow : (∏ k : Fin K, t ^ (n k)) = t ^ (∑ k : Fin K, n k) :=
      Finset.prod_pow_eq_pow_sum Finset.univ n t
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_div_distrib]
    rw [ht_pow, ← hexp_sum]; ring
  exact hpt.tsum_eq.symm

/-- Infinite series representation of the joint SNR CDF
$F_{\gamma_1, \dots, \gamma_K}(z) = \sum_{\mathbf{n} \in \mathbb{N}^K}
  W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(z)$ (Theorem 1, Eq. (8)). -/
theorem snrJointCdf_eq_tsum {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    snrJointCdf ρ δ P σ z =
      ∑' n : Fin K → ℕ, mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z :=
  (hasSum_snrJointCdf hP hσ hρ0 hρ1 hδ hz).tsum_eq.symm

/-- **Theorem 1 (probability-space form, Eq. (8))**: on any probability space carrying jointly
independent `h₀, w₁, ..., w_K ~ CN(0, 1)`, the joint SNR probability
`P(∀ k, γ_k < z_k)` has convergent Gamma mixture series
`∑' n, W_n F_{A_n}(z₁, ..., z_K)`. -/
theorem hasSum_measureReal_receivedSnr_lt {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    HasSum (fun n : Fin K → ℕ ↦ mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z)
      (P_meas.real {ω | ∀ k : Fin K,
        receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k < z k}) := by
  rw [measureReal_receivedSnr_lt_eq_snrJointCdf hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind z]
  exact hasSum_snrJointCdf hP hσ hρ0 hρ1 hδ hz

/-- Closed-form series expansion on any probability space carrying `h₀, w ~ i.i.d. CN(0, 1)` for
`P(∀ k, γ_k < z_k)` (Theorem 1, Eq. (8)). -/
theorem measureReal_receivedSnr_lt_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    P_meas.real {ω | ∀ k : Fin K,
        receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k < z k} =
      ∑' n : Fin K → ℕ, mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z :=
  (hasSum_measureReal_receivedSnr_lt hP hσ hρ0 hρ1 hδ hh₀ hw hind hz).tsum_eq.symm

/-- Expanded series representation of $F_{\gamma_1, \dots, \gamma_K}(z_1, \dots, z_K)$ after
exchanging the order of summation, multiplication, and integration (Appendix A, Eq. (27)). -/
theorem snrJointCdf_eq_tsum_expanded {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    snrJointCdf ρ δ P σ z =
      (∏ k : Fin K, (1 / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k))))) *
        ∑' n : Fin K → ℕ,
          (∏ k : Fin K,
            ((ρ ^ (2 * roundDelayExp δ k) /
              (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)) ^ 2)) ^ (n k) /
              (((n k).factorial : ℝ) ^ 2))) *
          (∫ t in Set.Ioi (0 : ℝ),
            t ^ (∑ k : Fin K, n k) * Real.exp (-((1 + corrRatioSum ρ δ K) * t))) *
          (∏ k : Fin K,
            ∫ r_k in Set.Ioc (0 : ℝ) (z k),
              r_k ^ (n k) *
                Real.exp (-(r_k / (P k * (σ k) ^ 2 * (1 - ρ ^ (2 * roundDelayExp δ k)))))) := by
  rw [snrJointCdf_eq_tsum hP hσ hρ0 hρ1 hδ hz, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [← mul_assoc, ← mul_assoc,
    snrJointCdf_term_eq_mixtureWeight_mul_indepGammaJointCdf hP hσ hρ0 hρ1 hδ n hz]

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and $z_k \ge 0$, the joint SNR
CDF $F_{\gamma_1, \dots, \gamma_K}(z_1, \dots, z_K)$ is nonnegative. -/
theorem snrJointCdf_nonneg {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    0 ≤ snrJointCdf ρ δ P σ z :=
  (hasSum_snrJointCdf hP hσ hρ0 hρ1 hδ hz).nonneg fun n ↦
    mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n) (indepGammaJointCdf_nonneg ρ δ P σ n z)

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and $z_k \ge 0$, the joint SNR
CDF $F_{\gamma_1, \dots, \gamma_K}(z_1, \dots, z_K)$ is at most $1$. -/
theorem snrJointCdf_le_one {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 ≤ z k) :
    snrJointCdf ρ δ P σ z ≤ 1 := by
  refine hasSum_le (fun n ↦ ?_) (hasSum_snrJointCdf hP hσ hρ0 hρ1 hδ hz)
    (hasSum_mixtureWeight hρ0 hρ1 hδ)
  exact mul_le_of_le_one_right (mixtureWeight_nonneg hρ0 hρ1 hδ n)
    (indepGammaJointCdf_le_one ρ δ P σ n z)

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and strictly positive
thresholds $z_k > 0$, the joint SNR CDF $F_{\gamma_1, \dots, \gamma_K}(z_1, \dots, z_K)$ is
strictly positive. -/
theorem snrJointCdf_pos {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {z : Fin K → ℝ} (hz : ∀ k, 0 < z k) :
    0 < snrJointCdf ρ δ P σ z := by
  have hz0 : ∀ k, 0 ≤ z k := fun k ↦ (hz k).le
  have hsum := hasSum_snrJointCdf hP hσ hρ0 hρ1 hδ hz0
  rw [snrJointCdf_eq_tsum hP hσ hρ0 hρ1 hδ hz0]
  refine hsum.summable.tsum_pos
    (fun n ↦ mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
      (indepGammaJointCdf_nonneg ρ δ P σ n z)) (0 : Fin K → ℕ) ?_
  have hw0 : 0 < mixtureWeight ρ δ (0 : Fin K → ℕ) := by
    rw [mixtureWeight_zero]; exact div_pos one_pos (one_add_corrRatioSum_pos hρ0 hρ1 hδ K)
  exact mul_pos hw0 (indepGammaJointCdf_pos hP hσ hρ0 hρ1 hδ 0 hz)

/-- As all coordinates $z_1, \dots, z_K \to \infty$ independently along `Filter.pi`, the
independent Gamma joint CDF $F_{\mathbf{A}_{\mathbf{n}}}(z_1, \dots, z_K)$ converges to $1$
(Appendix A, line 276). -/
theorem tendsto_indepGammaJointCdf_pi_atTop {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (n : Fin K → ℕ) :
    Tendsto (fun z : Fin K → ℝ ↦ indepGammaJointCdf ρ δ P σ n z)
      (Filter.pi fun _ : Fin K ↦ atTop) (𝓝 1) := by
  simp_rw [indepGammaJointCdf_eq_prod_regularizedGamma]
  have h1 : (1 : ℝ) = ∏ _k ∈ (Finset.univ : Finset (Fin K)), (1 : ℝ) := by simp
  conv_rhs => rw [h1]
  refine tendsto_finsetProd Finset.univ fun k _ ↦ ?_
  have hshape : 0 < (n k : ℝ) + 1 := by positivity
  have h1m : 0 < 1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1)) := by
    rw [← roundDelayExp_def]
    exact one_sub_rpow_two_mul_roundDelayExp_pos hρ0 hρ1 hδ k
  have hdenom : 0 < P k * (σ k) ^ 2 * (1 - ρ ^ (2 * (((k : ℕ) : ℝ) + 1 + δ - 1))) :=
    mul_pos (mul_pos (hP k) (sq_pos_of_ne_zero (hσ k))) h1m
  exact (TauCeti.tendsto_regularizedGamma_atTop hshape).comp
    ((tendsto_id.atTop_div_const hdenom).comp (Filter.tendsto_eval_pi _ k))

/-- As all thresholds $z_1, \dots, z_K \to \infty$ independently along `Filter.pi`, the joint SNR
CDF $F_{\gamma_1, \dots, \gamma_K}(z_1, \dots, z_K)$ converges to $1$ (Appendix A, line 276). -/
theorem tendsto_snrJointCdf_pi_atTop {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    Tendsto (fun z : Fin K → ℝ ↦ snrJointCdf ρ δ P σ z)
      (Filter.pi fun _ : Fin K ↦ atTop) (𝓝 1) := by
  have hlim : Tendsto (fun z : Fin K → ℝ ↦ ∑' n : Fin K → ℕ,
      mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n z)
      (Filter.pi fun _ : Fin K ↦ atTop) (𝓝 (∑' n : Fin K → ℕ, mixtureWeight ρ δ n)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_mixtureWeight hρ0 hρ1 hδ)
      (fun n ↦ ?_) ?_
    · simpa using (tendsto_indepGammaJointCdf_pi_atTop hP hσ hρ0 hρ1 hδ n).const_mul
        (mixtureWeight ρ δ n)
    · refine Eventually.of_forall fun z n ↦ ?_
      rw [Real.norm_of_nonneg (mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
        (indepGammaJointCdf_nonneg ρ δ P σ n z))]
      exact mul_le_of_le_one_right (mixtureWeight_nonneg hρ0 hρ1 hδ n)
        (indepGammaJointCdf_le_one ρ δ P σ n z)
  rw [tsum_mixtureWeight_eq_one hρ0 hρ1 hδ] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_pi fun _ : Fin K ↦ eventually_ge_atTop (0 : ℝ)] with z hz
  exact (snrJointCdf_eq_tsum hP hσ hρ0 hρ1 hδ hz).symm

/-- As the common SNR threshold $z_0 \to \infty$, the joint SNR CDF
$F_{\gamma_1, \dots, \gamma_K}(z_0, \dots, z_0)$ converges to $1$ (diagonal specialization). -/
theorem tendsto_snrJointCdf_atTop {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) :
    Tendsto (fun z₀ : ℝ ↦ snrJointCdf ρ δ P σ (fun _ ↦ z₀)) atTop (𝓝 1) :=
  (tendsto_snrJointCdf_pi_atTop hP hσ hρ0 hρ1 hδ).comp
    (Filter.tendsto_pi.mpr fun _ ↦ tendsto_id)

/-! ### 4. Series Representation of the Outage Probability $\mathcal{P}_{\mathrm{out}}(K)$
(Section III-A, Eq. (11)) -/

/-- The $K$-round Type I HARQ outage probability $\mathcal{P}_{\mathrm{out}}(K)$ is the sum of the
infinite series
$\sum_{\mathbf{n} \in \mathbb{N}^K} W_{\mathbf{n}}
  F_{\mathbf{A}_{\mathbf{n}}}(2^R - 1, \dots, 2^R - 1)$ (Eq. (11)). -/
theorem hasSum_outageProb {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) :
    HasSum
      (fun n : Fin K → ℕ ↦
        mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R))
      (outageProb ρ δ P σ R) := by
  rw [outageProb_def]
  exact hasSum_snrJointCdf hP hσ hρ0 hρ1 hδ (fun _ ↦ snrThreshold_nonneg hR)

/-- Infinite series representation of the $K$-round Type I HARQ outage probability
$\mathcal{P}_{\mathrm{out}}(K) = \sum_{\mathbf{n} \in \mathbb{N}^K}
  W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(2^R - 1, \dots, 2^R - 1)$ (Eq. (11)). -/
theorem outageProb_eq_tsum {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) :
    outageProb ρ δ P σ R =
      ∑' n : Fin K → ℕ,
        mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) :=
  (hasSum_outageProb hP hσ hρ0 hρ1 hδ hR).tsum_eq.symm

/-- **Eq. (11) (probability-space form)**: on any probability space carrying jointly independent
`h₀, w₁, ..., w_K ~ CN(0, 1)`, the outage probability `P(∀ k, I_k < R)` has convergent series
`∑' n, W_n F_{A_n}(2^R - 1, ..., 2^R - 1)`. -/
theorem hasSum_measureReal_outageEvent {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    {R : ℝ} (hR : 0 ≤ R) :
    HasSum
      (fun n : Fin K → ℕ ↦
        mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R))
      (P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo (receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R}) := by
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind R]
  exact hasSum_outageProb hP hσ hρ0 hρ1 hδ hR

/-- Infinite series evaluation of `P(∀ k, I_k < R)` on any probability space carrying
`h₀, w ~ i.i.d. CN(0, 1)` (Eq. (11)). -/
theorem measureReal_outageEvent_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {ρ δ : ℝ} {P σ : Fin K → ℝ} (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    {R : ℝ} (hR : 0 ≤ R) :
    P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo (receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} =
      ∑' n : Fin K → ℕ,
        mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) :=
  (hasSum_measureReal_outageEvent hP hσ hρ0 hρ1 hδ hh₀ hw hind hR).tsum_eq.symm

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and $R \ge 0$, the outage
probability $\mathcal{P}_{\mathrm{out}}(K)$ is nonnegative. -/
theorem outageProb_nonneg {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ outageProb ρ δ P σ R := by
  rw [outageProb_def]; exact snrJointCdf_nonneg hP hσ hρ0 hρ1 hδ (fun _ ↦ snrThreshold_nonneg hR)

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and $R \ge 0$, the outage
probability $\mathcal{P}_{\mathrm{out}}(K)$ is at most $1$. -/
theorem outageProb_le_one {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) :
    outageProb ρ δ P σ R ≤ 1 := by
  rw [outageProb_def]; exact snrJointCdf_le_one hP hσ hρ0 hρ1 hδ (fun _ ↦ snrThreshold_nonneg hR)

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and positive transmission rate
$R > 0$, the outage probability $\mathcal{P}_{\mathrm{out}}(K)$ is strictly positive. -/
theorem outageProb_pos {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 < R) :
    0 < outageProb ρ δ P σ R := by
  rw [outageProb_def]; exact snrJointCdf_pos hP hσ hρ0 hρ1 hδ (fun _ ↦ snrThreshold_pos hR)

/-! ### 5. Truncated Outage Probability and Exponential Truncation Error Bound
(Section III-B, Eqs. (12)–(15)) -/

/-- The order-$N$ degree-truncated Type I HARQ outage probability
$\tilde{\mathcal{P}}_{\mathrm{out}}(K) = \sum_{t = 0}^N \sum_{n_1 + \dots + n_K = t}
  W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(2^R - 1, \dots, 2^R - 1)$ (Eq. (12)). -/
def truncatedOutageProb (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) (N : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (N + 1),
    ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t,
      mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R)

/-- Definitional expansion of `truncatedOutageProb`. -/
theorem truncatedOutageProb_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) (N : ℕ) :
    truncatedOutageProb ρ δ P σ R N =
      ∑ t ∈ Finset.range (N + 1),
        ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t,
          mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) :=
  (rfl)

/-- At truncation order $N = 0$, the truncated outage probability reduces to the
$\mathbf{n} = \mathbf{0}$ term
$W_{\mathbf{0}} F_{\mathbf{A}_{\mathbf{0}}}(2^R - 1, \dots, 2^R - 1)$. -/
@[simp]
theorem truncatedOutageProb_zero (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) :
    truncatedOutageProb ρ δ P σ R 0 =
      mixtureWeight ρ δ (0 : Fin K → ℕ) *
        indepGammaJointCdf ρ δ P σ (0 : Fin K → ℕ) (fun _ ↦ snrThreshold R) := by
  simp [truncatedOutageProb]

/-- Recurrence relation for `truncatedOutageProb` at order $N + 1$. -/
theorem truncatedOutageProb_succ (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) (N : ℕ) :
    truncatedOutageProb ρ δ P σ R (N + 1) =
      truncatedOutageProb ρ δ P σ R N +
        ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (N + 1),
          mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) := by
  rw [truncatedOutageProb_def, Finset.sum_range_succ, ← truncatedOutageProb_def]

/-- For $0 \le \rho < 1$ and $\delta > 0$, the truncated outage probability
$\tilde{\mathcal{P}}_{\mathrm{out}}(K)$ is nonnegative. -/
theorem truncatedOutageProb_nonneg {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (R : ℝ) (N : ℕ) :
    0 ≤ truncatedOutageProb ρ δ P σ R N := by
  rw [truncatedOutageProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
      (indepGammaJointCdf_nonneg ρ δ P σ n (fun _ ↦ snrThreshold R))

/-- For $0 \le \rho < 1$ and $\delta > 0$, the truncated outage probability
`truncatedOutageProb ρ δ P σ R` is monotone nondecreasing in the truncation order $N$. -/
theorem truncatedOutageProb_mono {ρ δ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    (P σ : Fin K → ℝ) (R : ℝ) :
    Monotone (truncatedOutageProb ρ δ P σ R) := by
  refine monotone_nat_of_le_succ fun N ↦ ?_
  rw [truncatedOutageProb_succ]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
      (indepGammaJointCdf_nonneg ρ δ P σ n (fun _ ↦ snrThreshold R)))

/-- The degree-$t$ slice series of the outage probability terms converges to
$\mathcal{P}_{\mathrm{out}}(K)$. -/
theorem hasSum_degree_outageProb {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) :
    HasSum
      (fun t : ℕ ↦
        ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t,
          mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R))
      (outageProb ρ δ P σ R) := by
  let g : (Fin K → ℕ) → ℝ := fun n ↦
    mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R)
  let s : ℕ → Set (Fin K → ℕ) := fun t ↦ ↑(Finset.piAntidiag (Finset.univ : Finset (Fin K)) t)
  have hs : ∀ n : Fin K → ℕ, ∃! t : ℕ, n ∈ s t := fun n ↦
    ⟨∑ k : Fin K, n k, by simp [s], fun t ht ↦ by simpa [s, eq_comm] using ht⟩
  have hsigma :
      HasSum (fun x : Σ t : ℕ, s t ↦ g (Set.sigmaEquiv s hs x)) (outageProb ρ δ P σ R) :=
    (Set.sigmaEquiv s hs).hasSum_iff.mpr (hasSum_outageProb hP hσ hρ0 hρ1 hδ hR)
  refine hsigma.sigma fun t ↦ ?_
  have hfin := hasSum_fintype (fun n : s t ↦ g (n : Fin K → ℕ))
  rwa [Finset.sum_finset_coe] at hfin

/-- The truncation error
$\varepsilon = \mathcal{P}_{\mathrm{out}}(K) - \tilde{\mathcal{P}}_{\mathrm{out}}(K)$
at truncation order $N$ (Eq. (13)). -/
def outageTruncationError (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) (N : ℕ) : ℝ :=
  outageProb ρ δ P σ R - truncatedOutageProb ρ δ P σ R N

/-- Definitional expansion of `outageTruncationError`. -/
theorem outageTruncationError_def (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) (N : ℕ) :
    outageTruncationError ρ δ P σ R N =
      outageProb ρ δ P σ R - truncatedOutageProb ρ δ P σ R N :=
  (rfl)

/-- The truncation error
$\varepsilon = \mathcal{P}_{\mathrm{out}}(K) - \tilde{\mathcal{P}}_{\mathrm{out}}(K)$ equals the
degree-tail series $\sum_{t = N + 1}^\infty \sum_{n_1 + \dots + n_K = t}
  W_{\mathbf{n}} F_{\mathbf{A}_{\mathbf{n}}}(2^R - 1, \dots, 2^R - 1)$ (Eq. (13)). -/
theorem outageTruncationError_eq_tsum_tail {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    outageTruncationError ρ δ P σ R N =
      ∑' t : ℕ,
        ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (t + (N + 1)),
          mixtureWeight ρ δ n * indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) := by
  rw [outageTruncationError_def, truncatedOutageProb_def]
  have hdeg := hasSum_degree_outageProb hP hσ hρ0 hρ1 hδ hR
  rw [← hdeg.tsum_eq, ← hdeg.summable.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and $R \ge 0$, the truncation
error `outageTruncationError ρ δ P σ R N` is nonnegative. -/
theorem outageTruncationError_nonneg {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    0 ≤ outageTruncationError ρ δ P σ R N := by
  rw [outageTruncationError_eq_tsum_tail hP hσ hρ0 hρ1 hδ hR N]
  exact tsum_nonneg fun _ ↦ Finset.sum_nonneg fun n _ ↦
    mul_nonneg (mixtureWeight_nonneg hρ0 hρ1 hδ n)
      (indepGammaJointCdf_nonneg ρ δ P σ n (fun _ ↦ snrThreshold R))

/-- For $0 \le \rho < 1$, $\delta > 0$, $P_k > 0$, $\sigma_k \ne 0$, and $R \ge 0$, the truncated
outage probability $\tilde{\mathcal{P}}_{\mathrm{out}}(K)$ never exceeds the exact outage
probability $\mathcal{P}_{\mathrm{out}}(K)$. -/
theorem truncatedOutageProb_le_outageProb {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    truncatedOutageProb ρ δ P σ R N ≤ outageProb ρ δ P σ R :=
  sub_nonneg.mp (outageTruncationError_nonneg hP hσ hρ0 hρ1 hδ hR N)

private lemma ciSup_prop_le {p : Prop} {x c : ℝ} (hc : 0 ≤ c) (hx : p → x ≤ c) :
    (⨆ (_ : p), x) ≤ c := by
  change sSup (Set.range fun _ : p ↦ x) ≤ c
  refine Real.sSup_le ?_ hc
  rintro _ ⟨hp, rfl⟩
  exact hx hp

private lemma ciSup_indepGammaJointCdf_tail_le_one (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ)
    (N : ℕ) :
    (⨆ (n : Fin K → ℕ) (_ : N < ∑ k : Fin K, n k),
      indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R)) ≤ 1 := by
  change sSup (Set.range fun n : Fin K → ℕ ↦
    ⨆ (_ : N < ∑ k : Fin K, n k),
      indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R)) ≤ 1
  refine Real.sSup_le ?_ zero_le_one
  rintro _ ⟨n, rfl⟩
  exact ciSup_prop_le zero_le_one fun _ ↦
    indepGammaJointCdf_le_one ρ δ P σ n (fun _ ↦ snrThreshold R)

private lemma le_ciSup_indepGammaJointCdf_tail (ρ δ : ℝ) (P σ : Fin K → ℝ) (R : ℝ) (N : ℕ)
    {n : Fin K → ℕ} (hn : N < ∑ k : Fin K, n k) :
    indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) ≤
      ⨆ (n' : Fin K → ℕ) (_ : N < ∑ k : Fin K, n' k),
        indepGammaJointCdf ρ δ P σ n' (fun _ ↦ snrThreshold R) := by
  have h1 : indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) ≤
      ⨆ (_ : N < ∑ k : Fin K, n k),
        indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) := by
    change indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R) ≤
      sSup (Set.range fun _ : N < ∑ k : Fin K, n k ↦
        indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R))
    exact le_csSup
      ⟨indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R),
        by rintro _ ⟨_, rfl⟩; exact le_rfl⟩
      ⟨hn, rfl⟩
  have h2 : (⨆ (_ : N < ∑ k : Fin K, n k),
        indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R)) ≤
      ⨆ (n' : Fin K → ℕ) (_ : N < ∑ k : Fin K, n' k),
        indepGammaJointCdf ρ δ P σ n' (fun _ ↦ snrThreshold R) := by
    change (⨆ (_ : N < ∑ k : Fin K, n k),
        indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R)) ≤
      sSup (Set.range fun n' : Fin K → ℕ ↦
        ⨆ (_ : N < ∑ k : Fin K, n' k),
          indepGammaJointCdf ρ δ P σ n' (fun _ ↦ snrThreshold R))
    exact le_csSup
      ⟨1, by rintro _ ⟨n', rfl⟩; exact ciSup_prop_le zero_le_one fun _ ↦
        indepGammaJointCdf_le_one ρ δ P σ n' (fun _ ↦ snrThreshold R)⟩
      ⟨n, rfl⟩
  exact h1.trans h2

private lemma summable_nat_add_of_summable {f : ℕ → ℝ} (k : ℕ) (hf : Summable f) :
    Summable (fun t : ℕ ↦ f (t + k)) :=
  (summable_nat_add_iff k).mpr hf

/-- Supremum upper bound on the truncation error (Eq. (14)):
$$\varepsilon \le
  \left(\sup_{\sum_{k=1}^K n_k > N} F_{\mathbf{A}_{\mathbf{n}}}(2^R - 1, \dots, 2^R - 1)\right)
  \sum_{t = N + 1}^\infty \sum_{n_1 + \dots + n_K = t} W_{\mathbf{n}}.$$ -/
theorem outageTruncationError_le_iSup_mul_tsum_tail {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    outageTruncationError ρ δ P σ R N ≤
      (⨆ (n : Fin K → ℕ) (_ : N < ∑ k : Fin K, n k),
        indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R)) *
      ∑' t : ℕ,
        ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) (t + (N + 1)),
          mixtureWeight ρ δ n := by
  rw [outageTruncationError_eq_tsum_tail hP hσ hρ0 hρ1 hδ hR N, ← tsum_mul_left]
  have hsum_err := summable_nat_add_of_summable (N + 1)
    (hasSum_degree_outageProb hP hσ hρ0 hρ1 hδ hR).summable
  have hsum_w_base : Summable (fun t : ℕ ↦
      ∑ n ∈ Finset.piAntidiag (Finset.univ : Finset (Fin K)) t, mixtureWeight ρ δ n) := by
    simp_rw [sum_mixtureWeight_degree_eq]
    have hS0 : 0 ≤ corrRatioSum ρ δ K := corrRatioSum_nonneg hρ0 hρ1 hδ K
    have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
    exact (summable_geometric_of_lt_one (div_nonneg hS0 h1S.le)
      ((div_lt_one h1S).mpr (by linarith))).mul_left _
  have hsum_w := (summable_nat_add_of_summable (N + 1) hsum_w_base).mul_left
    (⨆ (n : Fin K → ℕ) (_ : N < ∑ k : Fin K, n k),
      indepGammaJointCdf ρ δ P σ n (fun _ ↦ snrThreshold R))
  refine Summable.tsum_le_tsum (fun t ↦ ?_) hsum_err hsum_w
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  rw [mul_comm _ (mixtureWeight ρ δ n)]
  refine mul_le_mul_of_nonneg_left (le_ciSup_indepGammaJointCdf_tail ρ δ P σ R N ?_)
    (mixtureWeight_nonneg hρ0 hρ1 hδ n)
  rw [(Finset.mem_piAntidiag.mp hn).1]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (Nat.le_add_left (N + 1) t)

/-- Closed-form exponential upper bound on the truncation error (Eq. (15)):
$\varepsilon \le \left(\frac{\mathrm{corrRatioSum}(\rho, \delta, K)}
  {1 + \mathrm{corrRatioSum}(\rho, \delta, K)}\right)^{N + 1}$. -/
theorem outageTruncationError_le_pow {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    outageTruncationError ρ δ P σ R N ≤
      (corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)) ^ (N + 1) := by
  have h1 := outageTruncationError_le_iSup_mul_tsum_tail hP hσ hρ0 hρ1 hδ hR N
  rw [tsum_tail_degree_mixtureWeight_eq hρ0 hρ1 hδ N] at h1
  have hpow_nonneg : 0 ≤ (corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)) ^ (N + 1) :=
    pow_nonneg (div_nonneg (corrRatioSum_nonneg hρ0 hρ1 hδ K)
      (one_add_corrRatioSum_pos hρ0 hρ1 hδ K).le) (N + 1)
  exact h1.trans (mul_le_of_le_one_left hpow_nonneg
    (ciSup_indepGammaJointCdf_tail_le_one ρ δ P σ R N))

/-- **Eq. (15) (probability-space form)**: on any probability space carrying jointly independent
`h₀, w₁, ..., w_K ~ CN(0, 1)`, the truncation error between the exact mutual-information outage
probability `P(∀ k, I_k < R)` and `truncatedOutageProb` satisfies
`0 ≤ ε ≤ (S / (1 + S))^(N + 1)`. -/
theorem measureReal_outageEvent_sub_truncatedOutageProb_le_pow {Ω : Type*} [MeasurableSpace Ω]
    {P_meas : Measure Ω} {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {h₀ : Ω → ℂ} {w : Ω → Fin K → ℂ}
    (hh₀ : HasLaw h₀ stdComplexGaussianMeasure P_meas)
    (hw : ∀ k : Fin K, HasLaw (fun ω ↦ w ω k) stdComplexGaussianMeasure P_meas)
    (hind : iIndepFun (fun (i : Option (Fin K)) (ω : Ω) ↦ i.elim (h₀ ω) (w ω)) P_meas)
    {R : ℝ} (hR : 0 ≤ R) (N : ℕ) :
    0 ≤ P_meas.real {ω | ∀ k : Fin K,
        roundMutualInfo (receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} -
        truncatedOutageProb ρ δ P σ R N ∧
      P_meas.real {ω | ∀ k : Fin K,
          roundMutualInfo (receivedSnr P (fadingChannelCoeff ρ δ σ (h₀ ω) (w ω)) k) < R} -
          truncatedOutageProb ρ δ P σ R N ≤
        (corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)) ^ (N + 1) := by
  rw [measureReal_outageEvent_fadingChannelCoeff_eq_outageProb hρ0 hρ1 hδ P σ hP hσ hh₀ hw hind R,
    ← outageTruncationError_def]
  exact ⟨outageTruncationError_nonneg hP hσ hρ0 hρ1 hδ hR N,
    outageTruncationError_le_pow hP hσ hρ0 hρ1 hδ hR N⟩

/-- As the truncation order $N \to \infty$, the truncation error
`outageTruncationError ρ δ P σ R N` decays exponentially to $0$. -/
theorem tendsto_outageTruncationError_atTop {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (outageTruncationError ρ δ P σ R) atTop (𝓝 0) := by
  have hS0 : 0 ≤ corrRatioSum ρ δ K := corrRatioSum_nonneg hρ0 hρ1 hδ K
  have h1S : 0 < 1 + corrRatioSum ρ δ K := one_add_corrRatioSum_pos hρ0 hρ1 hδ K
  have hpow : Tendsto (fun N : ℕ ↦ (corrRatioSum ρ δ K / (1 + corrRatioSum ρ δ K)) ^ (N + 1))
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hS0 h1S.le)
      ((div_lt_one h1S).mpr (by linarith))).comp (tendsto_add_atTop_nat 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (outageTruncationError_nonneg hP hσ hρ0 hρ1 hδ hR)
    (outageTruncationError_le_pow hP hσ hρ0 hρ1 hδ hR)

/-- As the truncation order $N \to \infty$, the truncated outage probability
$\tilde{\mathcal{P}}_{\mathrm{out}}(K)$ converges to the exact outage probability
$\mathcal{P}_{\mathrm{out}}(K)$. -/
theorem tendsto_truncatedOutageProb_atTop {ρ δ : ℝ} {P σ : Fin K → ℝ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hδ : 0 < δ)
    {R : ℝ} (hR : 0 ≤ R) :
    Tendsto (truncatedOutageProb ρ δ P σ R) atTop (𝓝 (outageProb ρ δ P σ R)) := by
  have hsub := tendsto_const_nhds.sub (tendsto_outageTruncationError_atTop hP hσ hρ0 hρ1 hδ hR)
    (a := outageProb ρ δ P σ R)
  rw [sub_zero] at hsub
  refine hsub.congr fun N ↦ ?_
  rw [outageTruncationError_def, sub_sub_cancel]

end Papers.arxiv_2209_12784

end
