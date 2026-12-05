module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Cao, Huan Zhang, Zheng Shi, Hong Wang,
   Yaru Fu, Guanghua Yang, Shaodan Ma, "Outage Performance Analysis of HARQ-Aided Multi-RIS
   Systems", arXiv:2209.11501 (v1), https://arxiv.org/abs/2209.11501. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2209_11501.Defs
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Cdf

/-!
# System Model Properties, CDF Series Bridges, and Benchmark Instantiation

This module establishes the algebraic decompositions, outage event equivalences, noncentral
chi-squared bridges, analytical CDF properties, and Section V numerical benchmark instantiation for
`Papers.arxiv_2209_11501.MultiRISNetwork` from Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu,
Guanghua Yang, and Shaodan Ma, *Outage Performance Analysis of HARQ-Aided Multi-RIS Systems*
(`arXiv:2209.11501v1`).

## Main declarations

* `Papers.arxiv_2209_11501.MultiRISNetwork.norm_channelSR`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.norm_sq_channelSR`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.equivChannel_eq_losMean_add_nlosComponent`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGLoS_nonneg`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGLoS_eq`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGNLoS_pos`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGNLoS_eq_double_sum`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.psiGNLoS_mono_N`: Exact link norms, LoS/NLoS
  decomposition of the equivalent channel $h_l$, strict positivity $\Psi_{gNLoS} > 0$, and
  monotonicity of $\Psi_{gNLoS}$ in the element counts $N_k$.
* `Papers.arxiv_2209_11501.avgSNR_pos`, `Papers.arxiv_2209_11501.outageThreshold_pos`,
  `Papers.arxiv_2209_11501.outageThreshold_nonneg`,
  `Papers.arxiv_2209_11501.mutualInfoTypeI_lt_iff`,
  `Papers.arxiv_2209_11501.mutualInfoCC_lt_iff`,
  `Papers.arxiv_2209_11501.mutualInfoTypeI_le_mutualInfoCC`,
  `Papers.arxiv_2209_11501.mutualInfoTypeI_one_eq_mutualInfoCC`: Positivity and equivalence of
  Type-I HARQ and HARQ-CC mutual information outage events to threshold inequalities, together with
  $\mathcal{I}^{\mathrm{Type\text{-}I}} \le \mathcal{I}^{\mathrm{CC}}$.
* `Papers.arxiv_2209_11501.MultiRISNetwork.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasSum_totalGainCDF`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.hasSum_channelGainCDF`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.channelGainCDF_eq_integral_tsum`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.strictMonoOn_channelGainCDF`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.strictMonoOn_totalGainCDF`: Exact bridges identifying
  the closed-form CDF series with `TauCeti.Probability.noncentralChiSquaredMeasure`, unconditional
  convergence (`HasSum`), bounds in $[0, 1)$, strict positivity for $x > 0$, and strict
  monotonicity on $[0, \infty)$.
* `Papers.arxiv_2209_11501.distPathLoss_pos`,
  `Papers.arxiv_2209_11501.sec5BenchmarkNetwork`,
  `Papers.arxiv_2209_11501.sec5BenchmarkPhaseShift`,
  `Papers.arxiv_2209_11501.feasiblePhaseShift_sec5BenchmarkPhaseShift`,
  `Papers.arxiv_2209_11501.psiGLoS_sec5Benchmark_pos`: Section V 3-RIS numerical benchmark
  network ($K = 3$, $N_k = 4$, $d_0 = 20\text{ m}$, $d_{sd} = 70\text{ m}$,
  $d_{sr_k} = 50\text{ m}$, $d_{r_kd} = 40\text{ m}$, $\kappa^{(s,d)} = -5\text{ dB}$,
  $\kappa_k^{(r,d)} = 0.4\text{ dB}$) with benchmark phase shift
  $\boldsymbol{\theta}_k = (0, \pi/6, \pi/4, \pi/3)$.

## Source correspondence

* `HARQ_RIS.tex`, Section II,
  lines 108–153:
  * Eq. (1) (`\label{eqn:hsr}`, line 120): `MultiRISNetwork.norm_channelSR`,
    `MultiRISNetwork.norm_sq_channelSR`.
  * Eqs. (2)–(4) (`\label{eqn:hsd}`, lines
    126–137): `MultiRISNetwork.equivChannel_eq_losMean_add_nlosComponent`.
  * Eqs. (5)–(6) (`\label{Type_I}`, lines 145–152): `avgSNR_pos`,
    `mutualInfoTypeI_lt_iff`, `mutualInfoCC_lt_iff`, `mutualInfoTypeI_le_mutualInfoCC`,
    `mutualInfoTypeI_one_eq_mutualInfoCC`.
* `HARQ_RIS.tex`, Section III, lines 155–266 and Appendix A,
  lines 438–450:
  * Theorem 1 (`\label{Theorem_I}`, Eq. (8) `\label{eqn:PDF_h_l}`, lines 165–179;
    `\label{eqn:Pout_I}`, line 190): `MultiRISNetwork.psiGLoS_eq`, `MultiRISNetwork.psiGNLoS_pos`,
    `MultiRISNetwork.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure`,
    `MultiRISNetwork.hasSum_channelGainCDF`, `MultiRISNetwork.channelGainCDF_eq_integral_tsum`,
    `MultiRISNetwork.strictMonoOn_channelGainCDF`.
  * Theorem 2 (`\label{Theorem_II}`, Eq. (12) `\label{eqn:CDF_CC}`, lines 250–255;
    `\label{Pout_CC}`, line 263):
    `MultiRISNetwork.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure`,
    `MultiRISNetwork.hasSum_totalGainCDF`, `MultiRISNetwork.strictMonoOn_totalGainCDF`.
* `HARQ_RIS.tex`, Section V, lines 375–385:
  `distPathLoss_pos`, `sec5BenchmarkNetwork`, `sec5BenchmarkPhaseShift`,
  `feasiblePhaseShift_sec5BenchmarkPhaseShift`, `psiGLoS_sec5Benchmark_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace Papers.arxiv_2209_11501

namespace MultiRISNetwork

variable {K : ℕ}

/-! ### Link Norms, Channel Decomposition, and LoS/NLoS Parameters -/

/-- The modulus of the pure LoS S–RIS channel $h_{k,n}^{(s,r)}$ equals $\sqrt{\beta_k^{(s,r)}}$. -/
@[simp, grind =]
theorem norm_channelSR (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) :
    ‖net.channelSR k n‖ = Real.sqrt (net.betaSR k) := by
  rw [channelSR_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    net.norm_losSR k n, mul_one]

/-- The squared modulus $|h_{k,n}^{(s,r)}|^2$ of the S–RIS channel equals $\beta_k^{(s,r)}$. -/
@[grind =]
theorem norm_sq_channelSR (net : MultiRISNetwork K) (k : Fin K) (n : Fin (net.N k)) :
    ‖net.channelSR k n‖ ^ 2 = net.betaSR k := by
  rw [norm_channelSR, Real.sq_sqrt (net.betaSR_pos k).le]

/-- Exact decomposition of the equivalent composite channel `equivChannel` into its deterministic
LoS mean `losMean` and its zero-mean NLoS component `nlosComponent`. -/
theorem equivChannel_eq_losMean_add_nlosComponent (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (hTildeSD : ℂ) (hTildeRD : ∀ k : Fin K, Fin (net.N k) → ℂ) :
    net.equivChannel θ hTildeSD hTildeRD =
      net.losMean θ + net.nlosComponent θ hTildeSD hTildeRD := by
  rw [equivChannel_def, losMean_def, nlosComponent_def, channelSD_def]
  have hsd_los :
      Real.sqrt net.betaSD * Real.sqrt (net.kappaSD / (net.kappaSD + 1)) =
        Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) := by
    rw [← Real.sqrt_mul net.betaSD_pos.le, mul_div_assoc']
  have hsd_nlos :
      Real.sqrt net.betaSD * Real.sqrt (1 / (net.kappaSD + 1)) =
        Real.sqrt (net.betaSD / (net.kappaSD + 1)) := by
    rw [← Real.sqrt_mul net.betaSD_pos.le, mul_one_div]
  have hsd :
      (Real.sqrt net.betaSD : ℂ) *
        ((Real.sqrt (net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
          (Real.sqrt (1 / (net.kappaSD + 1)) : ℂ) * hTildeSD) =
      (Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
        (Real.sqrt (net.betaSD / (net.kappaSD + 1)) : ℂ) * hTildeSD := by
    rw [← hsd_los, ← hsd_nlos]
    push_cast
    ring
  have hsum :
      (∑ k : Fin K, ∑ n : Fin (net.N k),
        net.channelRD k n (hTildeRD k n) *
          Complex.exp (Complex.I * (θ k n : ℂ)) * net.channelSR k n) =
      (∑ k : Fin K, ∑ n : Fin (net.N k),
        (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
          net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n) +
      (∑ k : Fin K, ∑ n : Fin (net.N k),
        (Real.sqrt (net.betaRD k * net.betaSR k / (net.kappaRD k + 1)) : ℂ) *
          hTildeRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [channelRD_def, channelSR_def]
    have hrd_los :
        Real.sqrt (net.betaRD k) * Real.sqrt (net.kappaRD k / (net.kappaRD k + 1)) *
            Real.sqrt (net.betaSR k) =
          Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) := by
      have h1 : 0 ≤ net.betaRD k * (net.kappaRD k / (net.kappaRD k + 1)) :=
        mul_nonneg (net.betaRD_pos k).le
          (div_nonneg (net.kappaRD_nonneg k) (net.kappaRD_add_one_pos k).le)
      rw [← Real.sqrt_mul (net.betaRD_pos k).le, ← Real.sqrt_mul h1]
      congr 1
      ring
    have hrd_nlos :
        Real.sqrt (net.betaRD k) * Real.sqrt (1 / (net.kappaRD k + 1)) *
            Real.sqrt (net.betaSR k) =
          Real.sqrt (net.betaRD k * net.betaSR k / (net.kappaRD k + 1)) := by
      have h1 : 0 ≤ net.betaRD k * (1 / (net.kappaRD k + 1)) :=
        mul_nonneg (net.betaRD_pos k).le (one_div_nonneg.mpr (net.kappaRD_add_one_pos k).le)
      rw [← Real.sqrt_mul (net.betaRD_pos k).le, ← Real.sqrt_mul h1]
      congr 1
      ring
    rw [← hrd_los, ← hrd_nlos]
    push_cast
    ring
  rw [hsd, hsum]
  ring

/-- The LoS power $\Psi_{gLoS}(\boldsymbol{\theta})$ is always nonnegative. -/
theorem psiGLoS_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    0 ≤ net.psiGLoS θ := by
  rw [psiGLoS_def]
  exact sq_nonneg _

/-- Explicit expanded formula for $\Psi_{gLoS}(\boldsymbol{\theta})$. -/
theorem psiGLoS_eq (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    net.psiGLoS θ =
      ‖(Real.sqrt (net.betaSD * net.kappaSD / (net.kappaSD + 1)) : ℂ) * net.losSD +
        ∑ k : Fin K, ∑ n : Fin (net.N k),
          (Real.sqrt (net.betaRD k * net.betaSR k * net.kappaRD k / (net.kappaRD k + 1)) : ℂ) *
            net.losRD k n * Complex.exp (Complex.I * (θ k n : ℂ)) * net.losSR k n‖ ^ 2 := by
  rw [psiGLoS_def, losMean_def]

/-- The total NLoS variance $\Psi_{gNLoS}$ is strictly positive because the direct S–D NLoS
variance is strictly positive and all reflected NLoS variances are nonnegative. -/
theorem psiGNLoS_pos (net : MultiRISNetwork K) : 0 < net.psiGNLoS := by
  rw [psiGNLoS_def]
  refine add_pos_of_pos_of_nonneg (div_pos net.betaSD_pos net.kappaSD_add_one_pos) ?_
  refine Finset.sum_nonneg fun k _ ↦ ?_
  exact div_nonneg
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (net.betaRD_pos k).le) (net.betaSR_pos k).le)
    (net.kappaRD_add_one_pos k).le

/-- Double-sum representation of $\Psi_{gNLoS}$ as the sum of the direct S–D variance and all
per-element reflected NLoS variances. -/
theorem psiGNLoS_eq_double_sum (net : MultiRISNetwork K) :
    net.psiGNLoS =
      net.betaSD / (net.kappaSD + 1) +
        ∑ k : Fin K, ∑ _n : Fin (net.N k),
          net.betaRD k * net.betaSR k / (net.kappaRD k + 1) := by
  rw [psiGNLoS_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Increasing the RIS element counts $N_k$ with fixed path losses and Rician factors increases the
total NLoS variance $\Psi_{gNLoS}$. -/
theorem psiGNLoS_mono_N {net₁ net₂ : MultiRISNetwork K} (hN : ∀ k, net₁.N k ≤ net₂.N k)
    (hbetaSD : net₁.betaSD = net₂.betaSD) (hbetaSR : net₁.betaSR = net₂.betaSR)
    (hbetaRD : net₁.betaRD = net₂.betaRD) (hkappaSD : net₁.kappaSD = net₂.kappaSD)
    (hkappaRD : net₁.kappaRD = net₂.kappaRD) :
    net₁.psiGNLoS ≤ net₂.psiGNLoS := by
  rw [psiGNLoS_def, psiGNLoS_def, hbetaSD, hbetaSR, hbetaRD, hkappaSD, hkappaRD]
  refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) _
  refine div_le_div_of_nonneg_right ?_ (net₂.kappaRD_add_one_pos k).le
  have hcast : (net₁.N k : ℝ) ≤ (net₂.N k : ℝ) := Nat.cast_le.mpr (hN k)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcast (net₂.betaRD_pos k).le) (net₂.betaSR_pos k).le

/-- The noncentrality ratio parameter $\xi = L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}$ is
always nonnegative. -/
theorem xiParam_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) :
    0 ≤ net.xiParam θ L := by
  rw [xiParam_def]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg L) (net.psiGLoS_nonneg θ)) net.psiGNLoS_pos.le

end MultiRISNetwork

/-! ### SNR Positivity, Thresholds, and HARQ Mutual Information Equivalences -/

/-- For positive transmit power $P > 0$ and noise variance $\sigma^2 > 0$, the average SNR
$\rho = P / \sigma^2$ is strictly positive. -/
theorem avgSNR_pos {P sigmaSq : ℝ} (hP : 0 < P) (hsigma : 0 < sigmaSq) :
    0 < avgSNR P sigmaSq := by
  rw [avgSNR_def]
  exact div_pos hP hsigma

/-- For positive target transmission rate $R > 0$ and positive average SNR $\rho > 0$, the outage
threshold $\psi = (2^R - 1) / \rho$ is strictly positive. -/
theorem outageThreshold_pos {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    0 < outageThreshold R rho := by
  rw [outageThreshold_def]
  refine div_pos (sub_pos.mpr ?_) hrho
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR

/-- For nonnegative target transmission rate $R \ge 0$ and positive average SNR $\rho > 0$, the
outage threshold $\psi = (2^R - 1) / \rho$ is nonnegative. -/
theorem outageThreshold_nonneg {R rho : ℝ} (hR : 0 ≤ R) (hrho : 0 < rho) :
    0 ≤ outageThreshold R rho := by
  rw [outageThreshold_def]
  refine div_nonneg (sub_nonneg.mpr ?_) hrho.le
  simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hR

/-- For $\rho > 0$, the Type-I HARQ outage event $\mathcal{I}^{\mathrm{Type\text{-}I}} < R$ holds if
and only if the channel gain $|h_l|^2$ in every round $l \in \{1, \dots, L\}$ falls below the
outage threshold $\psi = (2^R - 1) / \rho$. -/
theorem mutualInfoTypeI_lt_iff {L : ℕ} [NeZero L] {rho R : ℝ} (hrho : 0 < rho)
    (h : Fin L → ℂ) :
    mutualInfoTypeI rho h < R ↔ ∀ l : Fin L, ‖h l‖ ^ 2 < outageThreshold R rho := by
  rw [mutualInfoTypeI_def, Finset.sup'_lt_iff]
  refine ⟨fun hlt l ↦ ?_, fun hlt l _ ↦ ?_⟩
  · have hl := hlt l (Finset.mem_univ l)
    have hpos : 0 < 1 + rho * ‖h l‖ ^ 2 := by positivity
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos] at hl
    rw [outageThreshold_def, lt_div_iff₀ hrho, mul_comm]
    linarith
  · have hl := hlt l
    rw [outageThreshold_def, lt_div_iff₀ hrho, mul_comm] at hl
    have hpos : 0 < 1 + rho * ‖h l‖ ^ 2 := by positivity
    rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos]
    linarith

/-- For $\rho > 0$, the HARQ-CC outage event $\mathcal{I}^{\mathrm{CC}} < R$ holds if and only if
the accumulated channel gain $G = \sum_{l=1}^L |h_l|^2$ falls below the outage threshold
$\psi = (2^R - 1) / \rho$. -/
theorem mutualInfoCC_lt_iff {L : ℕ} {rho R : ℝ} (hrho : 0 < rho) (h : Fin L → ℂ) :
    mutualInfoCC rho h < R ↔ ∑ l : Fin L, ‖h l‖ ^ 2 < outageThreshold R rho := by
  rw [mutualInfoCC_def]
  have hsum_nonneg : 0 ≤ ∑ l : Fin L, rho * ‖h l‖ ^ 2 :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg hrho.le (sq_nonneg _)
  have hpos : 0 < 1 + ∑ l : Fin L, rho * ‖h l‖ ^ 2 := by linarith
  rw [Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos, ← Finset.mul_sum,
    outageThreshold_def, lt_div_iff₀ hrho, mul_comm]
  exact ⟨fun hlt ↦ by linarith, fun hlt ↦ by linarith⟩

/-- Chase combining never yields less accumulated mutual information than independent Type-I
decoding: $\mathcal{I}^{\mathrm{Type\text{-}I}} \le \mathcal{I}^{\mathrm{CC}}$ for $\rho \ge 0$. -/
theorem mutualInfoTypeI_le_mutualInfoCC {L : ℕ} [NeZero L] {rho : ℝ} (hrho : 0 ≤ rho)
    (h : Fin L → ℂ) :
    mutualInfoTypeI rho h ≤ mutualInfoCC rho h := by
  rw [mutualInfoTypeI_def, mutualInfoCC_def, Finset.sup'_le_iff]
  intro l hl
  have hpos : 0 < 1 + rho * ‖h l‖ ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hrho (sq_nonneg _))
  refine Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos ?_
  have hle : rho * ‖h l‖ ^ 2 ≤ ∑ i : Fin L, rho * ‖h i‖ ^ 2 :=
    Finset.single_le_sum (f := fun i : Fin L ↦ rho * ‖h i‖ ^ 2)
      (fun i _ ↦ mul_nonneg hrho (sq_nonneg _)) hl
  linarith

/-- For a single transmission round ($L = 1$), Type-I HARQ and HARQ-CC have identical accumulated
mutual information. -/
theorem mutualInfoTypeI_one_eq_mutualInfoCC (rho : ℝ) (h : Fin 1 → ℂ) :
    mutualInfoTypeI rho h = mutualInfoCC rho h := by
  simp [mutualInfoTypeI_def, mutualInfoCC_def]

/-! ### Closed-Form CDF Series Properties and Noncentral Chi-Squared Bridges -/

namespace MultiRISNetwork

variable {K : ℕ}

/-- For a single round ($L = 1$), the accumulated channel gain CDF `totalGainCDF` reduces to the
single-round channel gain CDF `channelGainCDF`. -/
theorem totalGainCDF_one_eq_channelGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    net.totalGainCDF θ 1 x = net.channelGainCDF θ x := by
  simp [totalGainCDF_def, channelGainCDF_def, totalGainCDFTerm_def, channelGainCDFTerm_def,
    xiParam_def]

/-- For a single round ($L = 1$), the HARQ-CC outage probability coincides with the Type-I HARQ
outage probability. -/
theorem outageProbCC_one_eq_outageProbTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (R rho : ℝ) :
    net.outageProbCC θ 1 R rho = net.outageProbTypeI θ 1 R rho := by
  rw [outageProbCC_def, outageProbTypeI_def, pow_one, totalGainCDF_one_eq_channelGainCDF]

/-- Exact bridge identifying `totalGainCDF` for $L \ge 1$ rounds with the CDF of
`TauCeti.Probability.noncentralChiSquaredMeasure` with $2L$ degrees of freedom and noncentrality
parameter $2\xi = 2 L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}$, evaluated at
$x / (\Psi_{gNLoS} / 2)$. -/
theorem totalGainCDF_eq_cdf_noncentralChiSquaredMeasure (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) (x : ℝ) :
    net.totalGainCDF θ L x =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (L : ℝ))
        (Real.toNNReal (2 * net.xiParam θ L))) (x / (net.psiGNLoS / 2)) := by
  have hk : 0 < (2 * (L : ℝ)) := by positivity
  have hxi : 0 ≤ 2 * net.xiParam θ L := mul_nonneg zero_le_two (net.xiParam_nonneg θ L)
  rw [TauCeti.Probability.cdf_noncentralChiSquaredMeasure_eq hk, totalGainCDF_def, ← tsum_mul_left]
  refine tsum_congr fun i ↦ ?_
  rw [totalGainCDFTerm_def, ← TauCeti.regularizedGamma_eq_div, Real.coe_toNNReal _ hxi]
  have hdeg : (2 * (L : ℝ) + 2 * (i : ℝ)) / 2 = (L : ℝ) + (i : ℝ) := by ring
  have harg : x / (net.psiGNLoS / 2) / 2 = x / net.psiGNLoS := by ring
  have hrate : (2 * net.xiParam θ L) / 2 = net.xiParam θ L := by ring
  have hneg : -(2 * net.xiParam θ L) / 2 = -net.xiParam θ L := by ring
  rw [hdeg, harg, hrate, hneg]
  ring

/-- Exact bridge identifying `channelGainCDF` with the CDF of
`TauCeti.Probability.noncentralChiSquaredMeasure` with $2$ degrees of freedom and noncentrality
parameter $2 \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}$, evaluated at
$x / (\Psi_{gNLoS} / 2)$. -/
theorem channelGainCDF_eq_cdf_noncentralChiSquaredMeasure (net : MultiRISNetwork K)
    (θ : net.PhaseShift) (x : ℝ) :
    net.channelGainCDF θ x =
      cdf (TauCeti.Probability.noncentralChiSquaredMeasure 2
        (Real.toNNReal (2 * net.psiGLoS θ / net.psiGNLoS))) (x / (net.psiGNLoS / 2)) := by
  rw [← net.totalGainCDF_one_eq_channelGainCDF θ x,
    net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ Nat.one_pos x]
  simp [xiParam_def, mul_div_assoc]

/-- The Poisson-weighted incomplete-gamma series defining `totalGainCDF` converges unconditionally
(`HasSum`) to `net.totalGainCDF θ L x` for every $L \ge 1$ and $x \in \mathbb{R}$. -/
theorem hasSum_totalGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L)
    (x : ℝ) :
    HasSum (fun i : ℕ ↦ Real.exp (-net.xiParam θ L) * net.totalGainCDFTerm θ L x i)
      (net.totalGainCDF θ L x) := by
  have hk : 0 ≤ (2 * (L : ℝ)) := by positivity
  have hxi : 0 ≤ 2 * net.xiParam θ L := mul_nonneg zero_le_two (net.xiParam_nonneg θ L)
  have hsum := TauCeti.Probability.hasSum_cdf_noncentralChiSquaredMeasure hk
    (Real.toNNReal (2 * net.xiParam θ L)) (x / (net.psiGNLoS / 2))
  rw [net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL x]
  refine hsum.congr_fun fun i ↦ ?_
  have hdeg_pos : 0 < 2 * (L : ℝ) + 2 * (i : ℝ) := by positivity
  rw [TauCeti.Probability.cdf_chiSquaredMeasure_eq hdeg_pos, totalGainCDFTerm_def,
    ← TauCeti.regularizedGamma_eq_div, Real.coe_toNNReal _ hxi]
  have hdeg : (2 * (L : ℝ) + 2 * (i : ℝ)) / 2 = (L : ℝ) + (i : ℝ) := by ring
  have harg : x / (net.psiGNLoS / 2) / 2 = x / net.psiGNLoS := by ring
  have hrate : (2 * net.xiParam θ L) / 2 = net.xiParam θ L := by ring
  have hneg : -(2 * net.xiParam θ L) / 2 = -net.xiParam θ L := by ring
  rw [hdeg, harg, hrate, hneg]
  ring

/-- The Poisson-weighted incomplete-gamma series defining `channelGainCDF` converges
unconditionally (`HasSum`) to `net.channelGainCDF θ x` for every $x \in \mathbb{R}$. -/
theorem hasSum_channelGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    HasSum (fun i : ℕ ↦
      Real.exp (-(net.psiGLoS θ / net.psiGNLoS)) * net.channelGainCDFTerm θ x i)
      (net.channelGainCDF θ x) := by
  rw [← net.totalGainCDF_one_eq_channelGainCDF θ x]
  refine (net.hasSum_totalGainCDF θ Nat.one_pos x).congr_fun fun i ↦ ?_
  simp [totalGainCDFTerm_def, channelGainCDFTerm_def, xiParam_def]

/-- Explicit integral representation of the single-round channel gain CDF series `channelGainCDF`
for $x \ge 0$, expanding each lower incomplete gamma function as Euler's truncated integral. -/
theorem channelGainCDF_eq_integral_tsum (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {x : ℝ} (hx : 0 ≤ x) :
    net.channelGainCDF θ x =
      Real.exp (-(net.psiGLoS θ / net.psiGNLoS)) *
        ∑' i : ℕ,
          ((net.psiGLoS θ / net.psiGNLoS) ^ i / (i.factorial : ℝ)) *
            ((∫ t in (0 : ℝ)..(x / net.psiGNLoS), t ^ i * Real.exp (-t)) /
              Real.Gamma (1 + (i : ℝ))) := by
  rw [channelGainCDF_def]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [channelGainCDFTerm_def,
    TauCeti.lowerIncompleteGamma_eq_integral (div_nonneg hx net.psiGNLoS_pos.le)]
  congr 2
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun t _ ↦ ?_)
  rw [show (1 + (i : ℝ)) - 1 = (i : ℝ) by ring, Real.rpow_natCast]

/-- Each term `channelGainCDFTerm` of the single-round CDF series is nonnegative. -/
theorem channelGainCDFTerm_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ)
    (i : ℕ) :
    0 ≤ net.channelGainCDFTerm θ x i := by
  rw [channelGainCDFTerm_def]
  have h1 : 0 ≤ net.psiGLoS θ / net.psiGNLoS :=
    div_nonneg (net.psiGLoS_nonneg θ) net.psiGNLoS_pos.le
  exact mul_nonneg (div_nonneg (pow_nonneg h1 i) (Nat.cast_nonneg _))
    (div_nonneg (TauCeti.lowerIncompleteGamma_nonneg _ _)
      (Real.Gamma_pos_of_pos (by positivity : 0 < 1 + (i : ℝ))).le)

/-- The unweighted single-round CDF series `channelGainCDFTerm` is summable for all $x$. -/
theorem summable_channelGainCDFTerm (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    Summable (net.channelGainCDFTerm θ x) :=
  (summable_mul_left_iff (Real.exp_ne_zero _)).mp (net.hasSum_channelGainCDF θ x).summable

/-- The single-round channel gain CDF `channelGainCDF` is always nonnegative. -/
theorem channelGainCDF_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    0 ≤ net.channelGainCDF θ x := by
  rw [net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ x]
  exact cdf_nonneg _ _

/-- The single-round channel gain CDF `channelGainCDF` is strictly less than $1$ everywhere. -/
theorem channelGainCDF_lt_one (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    net.channelGainCDF θ x < 1 := by
  rw [net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ x]
  exact TauCeti.Probability.cdf_noncentralChiSquaredMeasure_lt_one zero_le_two
    (Or.inl two_ne_zero) _

/-- The single-round channel gain CDF `channelGainCDF` is strictly positive for $x > 0$. -/
theorem channelGainCDF_pos (net : MultiRISNetwork K) (θ : net.PhaseShift) {x : ℝ}
    (hx : 0 < x) :
    0 < net.channelGainCDF θ x := by
  rw [net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ x]
  exact TauCeti.Probability.cdf_noncentralChiSquaredMeasure_pos _
    (div_pos hx (half_pos net.psiGNLoS_pos))

/-- Strict monotonicity of the single-round channel gain CDF `channelGainCDF` on $[0, \infty)$. -/
theorem strictMonoOn_channelGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) :
    StrictMonoOn (net.channelGainCDF θ) (Ici 0) := by
  intro x hx y hy hxy
  rw [net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ x,
    net.channelGainCDF_eq_cdf_noncentralChiSquaredMeasure θ y]
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  exact TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure
    zero_le_two (Or.inl two_ne_zero)
    (div_nonneg hx hv_pos.le) (div_nonneg hy hv_pos.le)
    (div_lt_div_of_pos_right hxy hv_pos)

/-- For any positive threshold $x > 0$, $F_{|h_l|^2}(x / 2) < F_{|h_l|^2}(x)$. -/
theorem channelGainCDF_half_lt (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {x : ℝ} (hx : 0 < x) :
    net.channelGainCDF θ (x / 2) < net.channelGainCDF θ x :=
  net.strictMonoOn_channelGainCDF θ (half_pos hx).le hx.le (half_lt_self hx)

/-- Each term `totalGainCDFTerm` of the HARQ-CC channel gain CDF series is nonnegative for all
$L \in \mathbb{N}$, $x \in \mathbb{R}$, and $i \in \mathbb{N}$. -/
theorem totalGainCDFTerm_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (x : ℝ)
    (i : ℕ) :
    0 ≤ net.totalGainCDFTerm θ L x i := by
  rw [totalGainCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
  exact mul_nonneg (div_nonneg (pow_nonneg (net.xiParam_nonneg θ L) i) (Nat.cast_nonneg _))
    (TauCeti.regularizedGamma_nonneg _ _)

/-- The unweighted HARQ-CC series `totalGainCDFTerm` is summable for all $L \ge 1$ and $x$. -/
theorem summable_totalGainCDFTerm (net : MultiRISNetwork K) (θ : net.PhaseShift) {L : ℕ}
    (hL : 0 < L) (x : ℝ) :
    Summable (net.totalGainCDFTerm θ L x) :=
  (summable_mul_left_iff (Real.exp_ne_zero _)).mp (net.hasSum_totalGainCDF θ hL x).summable

/-- The accumulated channel gain CDF `totalGainCDF` is always nonnegative. -/
theorem totalGainCDF_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (x : ℝ) :
    0 ≤ net.totalGainCDF θ L x := by
  rw [totalGainCDF_def]
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg (net.totalGainCDFTerm_nonneg θ L x))

/-- For $L \ge 1$, the accumulated channel gain CDF `totalGainCDF` is strictly less than $1$. -/
theorem totalGainCDF_lt_one (net : MultiRISNetwork K) (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L)
    (x : ℝ) :
    net.totalGainCDF θ L x < 1 := by
  rw [net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL x]
  exact TauCeti.Probability.cdf_noncentralChiSquaredMeasure_lt_one (by positivity)
    (Or.inl (by positivity)) _

/-- For $L \ge 1$ and $x > 0$, the accumulated channel gain CDF `totalGainCDF` is strictly
positive. -/
theorem totalGainCDF_pos (net : MultiRISNetwork K) (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L)
    {x : ℝ} (hx : 0 < x) :
    0 < net.totalGainCDF θ L x := by
  rw [net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL x]
  exact TauCeti.Probability.cdf_noncentralChiSquaredMeasure_pos _
    (div_pos hx (half_pos net.psiGNLoS_pos))

/-- Strict monotonicity of the accumulated channel gain CDF `totalGainCDF` on $[0, \infty)$ for
$L \ge 1$. -/
theorem strictMonoOn_totalGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) {L : ℕ}
    (hL : 0 < L) :
    StrictMonoOn (net.totalGainCDF θ L) (Ici 0) := by
  intro x hx y hy hxy
  rw [net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL x,
    net.totalGainCDF_eq_cdf_noncentralChiSquaredMeasure θ hL y]
  have hv_pos : 0 < net.psiGNLoS / 2 := half_pos net.psiGNLoS_pos
  exact TauCeti.Probability.strictMonoOn_cdf_noncentralChiSquaredMeasure
    (by positivity) (Or.inl (by positivity))
    (div_nonneg hx hv_pos.le) (div_nonneg hy hv_pos.le)
    (div_lt_div_of_pos_right hxy hv_pos)

end MultiRISNetwork

/-! ### Section V Numerical Benchmark Network -/

/-- For positive distance $d > 0$ and reference distance $d_0 > 0$, the distance-dependent path
loss $(d / d_0)^{-\alpha}$ is strictly positive. -/
theorem distPathLoss_pos {d d0 : ℝ} (hd : 0 < d) (hd0 : 0 < d0) (alpha : ℝ) :
    0 < distPathLoss d d0 alpha := by
  rw [distPathLoss_def]
  exact Real.rpow_pos_of_pos (div_pos hd hd0) (-alpha)

/-- Concrete 3-RIS Section V numerical benchmark network: $K = 3$, $N_k = 4$, $d_0 = 20\text{ m}$,
$d_{sd} = 70\text{ m}$, $d_{sr_k} = 50\text{ m}$, $d_{r_kd} = 40\text{ m}$, $\alpha_{sd} = 2.5$,
$\alpha_{sr_k} = 2$, $\alpha_{r_kd} = 2.2$, $\kappa^{(s,d)} = 10^{-5/10}$,
$\kappa_k^{(r,d)} = 10^{0.4/10}$, and unit LoS components. -/
def sec5BenchmarkNetwork : MultiRISNetwork 3 where
  N := fun _ ↦ 4
  betaSD := distPathLoss 70 20 (5 / 2)
  betaSR := fun _ ↦ distPathLoss 50 20 2
  betaRD := fun _ ↦ distPathLoss 40 20 (11 / 5)
  kappaSD := (10 : ℝ) ^ (-(5 : ℝ) / 10)
  kappaRD := fun _ ↦ (10 : ℝ) ^ ((2 : ℝ) / 50)
  losSD := 1
  losSR := fun _ _ ↦ 1
  losRD := fun _ _ ↦ 1
  betaSD_pos := distPathLoss_pos (by norm_num) (by norm_num) _
  betaSR_pos := fun _ ↦ distPathLoss_pos (by norm_num) (by norm_num) _
  betaRD_pos := fun _ ↦ distPathLoss_pos (by norm_num) (by norm_num) _
  kappaSD_nonneg := Real.rpow_nonneg (by norm_num) _
  kappaRD_nonneg := fun _ ↦ Real.rpow_nonneg (by norm_num) _
  norm_losSD := norm_one
  norm_losSR := fun _ _ ↦ norm_one
  norm_losRD := fun _ _ ↦ norm_one

/-- Element count $N_k = 4$ of `sec5BenchmarkNetwork`. -/
@[simp]
theorem sec5BenchmarkNetwork_N (k : Fin 3) : sec5BenchmarkNetwork.N k = 4 := (rfl)

/-- Direct S–D path loss of `sec5BenchmarkNetwork`. -/
theorem sec5BenchmarkNetwork_betaSD :
    sec5BenchmarkNetwork.betaSD = distPathLoss 70 20 (5 / 2) := (rfl)

/-- S–RIS path loss of `sec5BenchmarkNetwork`. -/
theorem sec5BenchmarkNetwork_betaSR (k : Fin 3) :
    sec5BenchmarkNetwork.betaSR k = distPathLoss 50 20 2 := (rfl)

/-- RIS–D path loss of `sec5BenchmarkNetwork`. -/
theorem sec5BenchmarkNetwork_betaRD (k : Fin 3) :
    sec5BenchmarkNetwork.betaRD k = distPathLoss 40 20 (11 / 5) := (rfl)

/-- Direct S–D Rician factor of `sec5BenchmarkNetwork`. -/
theorem sec5BenchmarkNetwork_kappaSD :
    sec5BenchmarkNetwork.kappaSD = (10 : ℝ) ^ (-(5 : ℝ) / 10) := (rfl)

/-- RIS–D Rician factor of `sec5BenchmarkNetwork`. -/
theorem sec5BenchmarkNetwork_kappaRD (k : Fin 3) :
    sec5BenchmarkNetwork.kappaRD k = (10 : ℝ) ^ ((2 : ℝ) / 50) := (rfl)

/-- Direct S–D LoS component of `sec5BenchmarkNetwork`. -/
@[simp]
theorem sec5BenchmarkNetwork_losSD : sec5BenchmarkNetwork.losSD = 1 := (rfl)

/-- S–RIS LoS component of `sec5BenchmarkNetwork`. -/
@[simp]
theorem sec5BenchmarkNetwork_losSR (k : Fin 3) (n : Fin (sec5BenchmarkNetwork.N k)) :
    sec5BenchmarkNetwork.losSR k n = 1 := (rfl)

/-- RIS–D LoS component of `sec5BenchmarkNetwork`. -/
@[simp]
theorem sec5BenchmarkNetwork_losRD (k : Fin 3) (n : Fin (sec5BenchmarkNetwork.N k)) :
    sec5BenchmarkNetwork.losRD k n = 1 := (rfl)

/-- Concrete Section V phase-shift configuration $\boldsymbol{\theta}_k = (0, \pi/6, \pi/4, \pi/3)$
on each of the $K = 3$ RISs. -/
def sec5BenchmarkPhaseShift : sec5BenchmarkNetwork.PhaseShift :=
  fun _ n ↦ ![0, Real.pi / 6, Real.pi / 4, Real.pi / 3] n

/-- Defining formula for `sec5BenchmarkPhaseShift`. -/
theorem sec5BenchmarkPhaseShift_apply (k : Fin 3) (n : Fin (sec5BenchmarkNetwork.N k)) :
    sec5BenchmarkPhaseShift k n =
      ![0, Real.pi / 6, Real.pi / 4, Real.pi / 3] (Fin.cast (sec5BenchmarkNetwork_N k) n) :=
  (rfl)

/-- The Section V benchmark phase-shift vector lies in $[0, 2\pi]$ at every element. -/
theorem feasiblePhaseShift_sec5BenchmarkPhaseShift :
    sec5BenchmarkNetwork.FeasiblePhaseShift sec5BenchmarkPhaseShift := by
  rw [MultiRISNetwork.feasiblePhaseShift_iff]
  intro k n
  have hpi : 0 < Real.pi := Real.pi_pos
  change Fin 4 at n
  fin_cases n <;>
    · dsimp [sec5BenchmarkPhaseShift]
      constructor <;> linarith

/-- The LoS power $\Psi_{gLoS}(\boldsymbol{\theta})$ of `sec5BenchmarkNetwork` under
`sec5BenchmarkPhaseShift` is strictly positive because every real term satisfies $\cos \theta_{k,n}
> 0$. -/
theorem psiGLoS_sec5Benchmark_pos :
    0 < sec5BenchmarkNetwork.psiGLoS sec5BenchmarkPhaseShift := by
  rw [MultiRISNetwork.psiGLoS_def]
  refine sq_pos_of_pos (norm_pos_iff.mpr ?_)
  intro hzero
  have hre : 0 < (sec5BenchmarkNetwork.losMean sec5BenchmarkPhaseShift).re := by
    rw [MultiRISNetwork.losMean_def, add_re, re_sum]
    have hsd :
        0 < ((Real.sqrt (sec5BenchmarkNetwork.betaSD * sec5BenchmarkNetwork.kappaSD /
          (sec5BenchmarkNetwork.kappaSD + 1)) : ℂ) * sec5BenchmarkNetwork.losSD).re := by
      simp only [sec5BenchmarkNetwork, mul_one, ofReal_re]
      refine Real.sqrt_pos.mpr (div_pos (mul_pos ?_ ?_) ?_)
      · exact distPathLoss_pos (by norm_num) (by norm_num) _
      · exact Real.rpow_pos_of_pos (by norm_num) _
      · exact add_pos (Real.rpow_pos_of_pos (by norm_num) _) one_pos
    refine add_pos_of_pos_of_nonneg hsd ?_
    refine Finset.sum_nonneg fun k _ ↦ ?_
    rw [re_sum]
    refine Finset.sum_nonneg fun n _ ↦ ?_
    have hterm :
        ((Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
            sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) : ℂ) *
          sec5BenchmarkNetwork.losRD k n *
          Complex.exp (Complex.I * (sec5BenchmarkPhaseShift k n : ℂ)) *
          sec5BenchmarkNetwork.losSR k n).re =
        Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
            sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) *
          Real.cos (sec5BenchmarkPhaseShift k n) := by
      have hlosRD : sec5BenchmarkNetwork.losRD k n = 1 := rfl
      have hlosSR : sec5BenchmarkNetwork.losSR k n = 1 := rfl
      rw [hlosRD, hlosSR, mul_one, mul_one, mul_comm Complex.I, Complex.exp_mul_I]
      simp [mul_add, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    rw [hterm]
    refine mul_nonneg (Real.sqrt_nonneg _) ?_
    have hpi : 0 < Real.pi := Real.pi_pos
    change Fin 4 at n
    fin_cases n <;>
      · dsimp [sec5BenchmarkPhaseShift]
        refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩ <;> linarith
  rw [hzero, zero_re] at hre
  exact lt_irrefl 0 hre

end Papers.arxiv_2209_11501
