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

public import Papers.arxiv_2209_11501.OutageAnalysis
public import Papers.arxiv_2209_11501.Asymptotics

/-!
# Formalization Notes Formalization and Concrete Counterexamples

This module formalizes the three quantitative mathematical discrepancies identified in
`HARQ_RIS.tex` (`arXiv:2209.11501v1`), proves exact counterexample
and characterization theorems under standard Lean axioms, instantiates them on the Section V
benchmark network `sec5BenchmarkNetwork` and explicit 1-RIS networks, and establishes joint
standing-hypothesis non-vacuity.

## Main declarations

* `MultiRISNetwork.measureReal_sum_mul_norm_sq_le_lt_totalGainCDF`,
  `MultiRISNetwork.totalGainCDF_lt_measureReal_sum_mul_norm_sq_le`,
  `MultiRISNetwork.measureReal_sum_mul_norm_sq_le_ne_totalGainCDF`,
  `MultiRISNetwork.measureReal_sum_mul_norm_sq_lt_ne_totalGainCDF`,
  `MultiRISNetwork.measureReal_sum_mul_norm_sq_le_eq_totalGainCDF_iff`,
  `sec5Benchmark_sum_mul_norm_sq_le_lt_totalGainCDF`,
  `sec5Benchmark_sum_mul_norm_sq_le_ne_totalGainCDF`: Disproof of the unrescaled equality
  $\Pr(\sum_{l=1}^L \rho |h_l|^2 \le y) = F_G(y)$ in Section III-B (`\label{Theorem_II}`, lines
  249–255) for all $\rho \ne 1$, $y > 0$, $L \ge 1$.
* `MultiRISNetwork.printedSquaredLoSCDFTerm`,
  `MultiRISNetwork.printedSquaredLoSCDF`,
  `MultiRISNetwork.printedTypeIDioWithFactorial`,
  `MultiRISNetwork.printedTypeIDioWithFactorial_eq_pow`,
  `MultiRISNetwork.printedSquaredLoSCDF_lt_channelGainCDF`,
  `MultiRISNetwork.channelGainCDF_lt_printedSquaredLoSCDF`,
  `MultiRISNetwork.printedTypeIDioWithFactorial_ne_outageProbTypeI`,
  `MultiRISNetwork.printedTypeIDioWithFactorial_eq_outageProbTypeI_iff`,
  `one_lt_psiGLoS_sec5Benchmark`,
  `sec5Benchmark_printedTypeIDioWithFactorial_ne_outageProbTypeI`,
  `errataWitnessNetwork`, `errataSubunitLoSNetwork`: Disproof of the printed squared-LoS
  multi-index Type-I outage series in Section IV-A (`\label{eqn:pout_I_dio}`, lines 292–295)
  whenever $\Psi_{gLoS}(\boldsymbol{\theta}) \notin \{0, 1\}$, $L \ge 1$, $R > 0$, $\rho > 0$.
* `MultiRISNetwork.printedPhaseShiftImpactFactor`,
  `MultiRISNetwork.printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor`,
  `MultiRISNetwork.printedPhaseShiftImpactFactor_eq_iff`,
  `MultiRISNetwork.printedAsympOutageTypeI_ne_asympOutageTypeI`,
  `MultiRISNetwork.printedAsympOutageCC_ne_asympOutageCC`,
  `sec5Benchmark_psiGNLoS_lt_one`,
  `sec5Benchmark_printedPhaseShiftImpactFactor_ne`: Disproof of the lowercase round exponent
  $\Psi_{gNLoS}^{-l}$ printed in Section IV-B1 (`\label{Impact_Phase}`, line 315) whenever
  $\Psi_{gNLoS} \ne 1$ and $l \ne L$.
* `errata_standing_hypotheses_nonvacuous`: Joint standing-hypothesis non-vacuity witnessing all
  standing assumptions and all three errata disproofs simultaneously on `sec5BenchmarkNetwork`.

## Source correspondence

* `HARQ_RIS.tex`:
  * Section III-B (`\label{Theorem_II}`, lines 249–255).
  * Section IV-A (`\label{eqn:pout_I_dio}`, lines 291–295).
  * Section IV-B1 (`\label{Impact_Phase}`, line 315).
  * Section V (`\label{sec:num}`, lines 375–385): `sec5BenchmarkNetwork`,
    `sec5BenchmarkPhaseShift`.

## Formalization Notes

* Section III-B, lines 249–255: defines
  $G \triangleq \sum_{l=1}^L \rho |h_l|^2$ while printing $F_G(x)$ with argument $x / \Psi_{gNLoS}$
  instead of $x / (\rho \Psi_{gNLoS})$.
* Section IV-A, lines 292–295: prints
  $\Psi_{gLoS}^2(\boldsymbol{\theta})$ in place of $\Psi_{gLoS}(\boldsymbol{\theta})$ and $i_l$
  in place of $i_l!$.
* Section IV-B1, line 315: prints $\Psi_{gNLoS}^{-l}$ with lowercase $l$
  in place of $\Psi_{gNLoS}^{-L}$.
-/

public section

noncomputable section

open Complex Finset MeasureTheory ProbabilityTheory Real Set

namespace Papers.arxiv_2209_11501

namespace MultiRISNetwork

variable {K : ℕ}

/-! ### Erratum 1: Unrescaled SNR in Section III-B -/

/-- When $\rho > 1$, $L \ge 1$, and $y > 0$, the true CDF of the SNR-scaled sum
$G = \sum_{l=1}^L \rho |h_l|^2$ at $y$ is strictly smaller than the unrescaled printed formula
`totalGainCDF θ L y`. -/
theorem measureReal_sum_mul_norm_sq_le_lt_totalGainCDF (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω]
    {h : Fin L → Ω → ℂ} {P : Measure Ω} (hindep : iIndepFun h P)
    (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) {rho y : ℝ} (hrho : 1 < rho)
    (hy : 0 < y) :
    P.real {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 ≤ y} < net.totalGainCDF θ L y := by
  have hrho_pos : 0 < rho := zero_lt_one.trans hrho
  rw [net.measureReal_sum_mul_norm_sq_le θ hL hindep hlaw hrho_pos y]
  exact net.strictMonoOn_totalGainCDF θ hL (div_nonneg hy.le hrho_pos.le) hy.le
    (div_lt_self hy hrho)

/-- When $0 < \rho < 1$, $L \ge 1$, and $y > 0$, the unrescaled printed formula
`totalGainCDF θ L y` is strictly smaller than the true CDF of $G = \sum_{l=1}^L \rho |h_l|^2$ at
$y$. -/
theorem totalGainCDF_lt_measureReal_sum_mul_norm_sq_le (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω]
    {h : Fin L → Ω → ℂ} {P : Measure Ω} (hindep : iIndepFun h P)
    (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) {rho y : ℝ} (hrho_pos : 0 < rho)
    (hrho_lt : rho < 1) (hy : 0 < y) :
    net.totalGainCDF θ L y < P.real {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 ≤ y} := by
  rw [net.measureReal_sum_mul_norm_sq_le θ hL hindep hlaw hrho_pos y]
  have hy_lt : y < y / rho := (lt_div_iff₀ hrho_pos).mpr (mul_lt_of_lt_one_right hy hrho_lt)
  exact net.strictMonoOn_totalGainCDF θ hL hy.le (div_nonneg hy.le hrho_pos.le) hy_lt

/-- Disproof of the unrescaled CDF identity $\Pr(\sum_{l=1}^L \rho |h_l|^2 \le y) = F_G(y)$
whenever $L \ge 1$, $\rho > 0$, $\rho \ne 1$, and $y > 0$. -/
theorem measureReal_sum_mul_norm_sq_le_ne_totalGainCDF (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω]
    {h : Fin L → Ω → ℂ} {P : Measure Ω} (hindep : iIndepFun h P)
    (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) {rho y : ℝ} (hrho_pos : 0 < rho)
    (hrho_ne : rho ≠ 1) (hy : 0 < y) :
    P.real {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 ≤ y} ≠ net.totalGainCDF θ L y := by
  rcases lt_or_gt_of_ne hrho_ne with hlt | hgt
  · exact (net.totalGainCDF_lt_measureReal_sum_mul_norm_sq_le θ hL hindep hlaw hrho_pos hlt hy).ne'
  · exact (net.measureReal_sum_mul_norm_sq_le_lt_totalGainCDF θ hL hindep hlaw hgt hy).ne

/-- Strict-inequality event variant of `measureReal_sum_mul_norm_sq_le_ne_totalGainCDF`:
$\Pr(\sum_{l=1}^L \rho |h_l|^2 < y) \ne F_G(y)$ whenever $L \ge 1$, $\rho > 0$, $\rho \ne 1$, and
$y > 0$. -/
theorem measureReal_sum_mul_norm_sq_lt_ne_totalGainCDF (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω]
    {h : Fin L → Ω → ℂ} {P : Measure Ω} (hindep : iIndepFun h P)
    (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) {rho y : ℝ} (hrho_pos : 0 < rho)
    (hrho_ne : rho ≠ 1) (hy : 0 < y) :
    P.real {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 < y} ≠ net.totalGainCDF θ L y := by
  rw [net.measureReal_sum_mul_norm_sq_lt θ hL hindep hlaw hrho_pos y,
    ← net.measureReal_sum_mul_norm_sq_le θ hL hindep hlaw hrho_pos y]
  exact net.measureReal_sum_mul_norm_sq_le_ne_totalGainCDF θ hL hindep hlaw hrho_pos hrho_ne hy

/-- Necessary and sufficient condition for the unrescaled equality
$\Pr(\sum_{l=1}^L \rho |h_l|^2 \le y) = F_G(y)$ when $L \ge 1$, $\rho > 0$, and $y > 0$:
it holds if and only if $\rho = 1$. -/
theorem measureReal_sum_mul_norm_sq_le_eq_totalGainCDF_iff (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L) {Ω : Type*} [MeasurableSpace Ω]
    {h : Fin L → Ω → ℂ} {P : Measure Ω} (hindep : iIndepFun h P)
    (hlaw : ∀ l : Fin L, net.HasEquivChannelLaw θ (h l) P) {rho y : ℝ} (hrho_pos : 0 < rho)
    (hy : 0 < y) :
    P.real {ω | ∑ l : Fin L, rho * ‖h l ω‖ ^ 2 ≤ y} = net.totalGainCDF θ L y ↔ rho = 1 := by
  refine ⟨fun heq ↦ ?_, fun h1 ↦ ?_⟩
  · by_contra hne
    exact net.measureReal_sum_mul_norm_sq_le_ne_totalGainCDF θ hL hindep hlaw hrho_pos hne hy heq
  · rw [net.measureReal_sum_mul_norm_sq_le θ hL hindep hlaw hrho_pos y, h1, div_one]

/-! ### Erratum 2: Printed Squared-LoS Type-I Series (Section IV-A) -/

/-- The $i$-th single-round series term with factorial denominator $i!$ and the printed squared
LoS numerator $\Psi_{gLoS}^2(\boldsymbol{\theta})$. -/
def printedSquaredLoSCDFTerm (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ)
    (i : ℕ) : ℝ :=
  (((net.psiGLoS θ) ^ 2 / net.psiGNLoS) ^ i / (i.factorial : ℝ)) *
    (TauCeti.lowerIncompleteGamma (1 + (i : ℝ)) (x / net.psiGNLoS) / Real.Gamma (1 + (i : ℝ)))

/-- Defining formula for `printedSquaredLoSCDFTerm`. -/
theorem printedSquaredLoSCDFTerm_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ)
    (i : ℕ) :
    net.printedSquaredLoSCDFTerm θ x i =
      (((net.psiGLoS θ) ^ 2 / net.psiGNLoS) ^ i / (i.factorial : ℝ)) *
        (TauCeti.lowerIncompleteGamma (1 + (i : ℝ)) (x / net.psiGNLoS) /
          Real.Gamma (1 + (i : ℝ))) :=
  (rfl)

/-- Single-round CDF-like series formed with the outer exponential weight
$e^{-\Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}}$ and `printedSquaredLoSCDFTerm`. -/
def printedSquaredLoSCDF (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) : ℝ :=
  Real.exp (-(net.psiGLoS θ / net.psiGNLoS)) * ∑' i : ℕ, net.printedSquaredLoSCDFTerm θ x i

/-- Defining formula for `printedSquaredLoSCDF`. -/
theorem printedSquaredLoSCDF_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    net.printedSquaredLoSCDF θ x =
      Real.exp (-(net.psiGLoS θ / net.psiGNLoS)) * ∑' i : ℕ, net.printedSquaredLoSCDFTerm θ x i :=
  (rfl)

/-- Multi-index Type-I outage series from Section IV-A with factorial denominator $i_l!$ restored
while retaining the printed squared LoS numerator $\Psi_{gLoS}^2(\boldsymbol{\theta})$. -/
def printedTypeIDioWithFactorial (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (R rho : ℝ) : ℝ :=
  ∑' i : Fin L → ℕ,
    Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
      ∏ l : Fin L, net.printedSquaredLoSCDFTerm θ (outageThreshold R rho) (i l)

/-- Defining formula for `printedTypeIDioWithFactorial`. -/
theorem printedTypeIDioWithFactorial_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (R rho : ℝ) :
    net.printedTypeIDioWithFactorial θ L R rho =
      ∑' i : Fin L → ℕ,
        Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
          ∏ l : Fin L, net.printedSquaredLoSCDFTerm θ (outageThreshold R rho) (i l) :=
  (rfl)

/-- Each term `printedSquaredLoSCDFTerm` is nonnegative. -/
theorem printedSquaredLoSCDFTerm_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ)
    (i : ℕ) :
    0 ≤ net.printedSquaredLoSCDFTerm θ x i := by
  rw [printedSquaredLoSCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
  refine mul_nonneg (div_nonneg (pow_nonneg ?_ _) (Nat.cast_nonneg _))
    (TauCeti.regularizedGamma_nonneg _ _)
  exact div_nonneg (sq_nonneg _) net.psiGNLoS_pos.le

/-- The series `printedSquaredLoSCDFTerm` is unconditionally summable. -/
theorem summable_printedSquaredLoSCDFTerm (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (x : ℝ) :
    Summable (net.printedSquaredLoSCDFTerm θ x) := by
  refine Summable.of_nonneg_of_le (net.printedSquaredLoSCDFTerm_nonneg θ x) (fun i ↦ ?_)
    (Real.summable_pow_div_factorial ((net.psiGLoS θ) ^ 2 / net.psiGNLoS))
  rw [printedSquaredLoSCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
  refine mul_le_of_le_one_right (div_nonneg (pow_nonneg ?_ _) (Nat.cast_nonneg _))
    (TauCeti.regularizedGamma_le_one _ _)
  exact div_nonneg (sq_nonneg _) net.psiGNLoS_pos.le

/-- The printed single-round series `printedSquaredLoSCDF` is always nonnegative. -/
theorem printedSquaredLoSCDF_nonneg (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    0 ≤ net.printedSquaredLoSCDF θ x := by
  rw [printedSquaredLoSCDF_def]
  exact mul_nonneg (Real.exp_pos _).le (tsum_nonneg (net.printedSquaredLoSCDFTerm_nonneg θ x))

/-- At index $i = 0$, `printedSquaredLoSCDFTerm` coincides with `channelGainCDFTerm`. -/
@[simp]
theorem printedSquaredLoSCDFTerm_zero (net : MultiRISNetwork K) (θ : net.PhaseShift) (x : ℝ) :
    net.printedSquaredLoSCDFTerm θ x 0 = net.channelGainCDFTerm θ x 0 := by
  simp [printedSquaredLoSCDFTerm_def, channelGainCDFTerm_def]

/-- Product-sum factorization lemma for nonnegative summable sequences `f : ℕ → ℝ`. -/
private theorem summable_and_tsum_pi_prod {f : ℕ → ℝ} (hf_nonneg : ∀ n, 0 ≤ f n)
    (hf_sum : Summable f) (L : ℕ) :
    Summable (fun i : Fin L → ℕ ↦ ∏ l : Fin L, f (i l)) ∧
      (∑' i : Fin L → ℕ, ∏ l : Fin L, f (i l)) = (∑' n : ℕ, f n) ^ L := by
  induction L with
  | zero =>
    refine ⟨Summable.of_finite, ?_⟩
    rw [tsum_fintype, pow_zero]
    simp
  | succ L ih =>
    rcases ih with ⟨hsumL, htsumL⟩
    have hprod_nonneg : ∀ i : Fin L → ℕ, 0 ≤ ∏ l : Fin L, f (i l) :=
      fun i ↦ Finset.prod_nonneg fun l _ ↦ hf_nonneg (i l)
    let e : ℕ × (Fin L → ℕ) ≃ (Fin (L + 1) → ℕ) :=
      Fin.consEquiv (fun _ : Fin (L + 1) ↦ ℕ)
    have hcomp :
        (fun i : Fin (L + 1) → ℕ ↦ ∏ l : Fin (L + 1), f (i l)) ∘ e =
          fun p : ℕ × (Fin L → ℕ) ↦ f p.1 * ∏ l : Fin L, f (p.2 l) := by
      ext ⟨n, i⟩
      simp [e, Fin.prod_univ_succ]
    have hmul_sum :
        Summable (fun p : ℕ × (Fin L → ℕ) ↦ f p.1 * ∏ l : Fin L, f (p.2 l)) :=
      Summable.mul_of_nonneg hf_sum hsumL hf_nonneg hprod_nonneg
    have hsum_succ : Summable (fun i : Fin (L + 1) → ℕ ↦ ∏ l : Fin (L + 1), f (i l)) := by
      rw [← e.summable_iff, hcomp]
      exact hmul_sum
    refine ⟨hsum_succ, ?_⟩
    rw [← e.tsum_eq]
    change (∑' c : ℕ × (Fin L → ℕ),
      ((fun i : Fin (L + 1) → ℕ ↦ ∏ l : Fin (L + 1), f (i l)) ∘ e) c) = _
    rw [hcomp, ← hf_sum.tsum_mul_tsum hsumL hmul_sum, htsumL, pow_succ']

/-- The multi-index series in `printedTypeIDioWithFactorial` is unconditionally summable. -/
theorem summable_printedTypeIDioWithFactorial (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) (R rho : ℝ) :
    Summable (fun i : Fin L → ℕ ↦
      Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
        ∏ l : Fin L, net.printedSquaredLoSCDFTerm θ (outageThreshold R rho) (i l)) :=
  (summable_and_tsum_pi_prod
    (net.printedSquaredLoSCDFTerm_nonneg θ (outageThreshold R rho))
    (net.summable_printedSquaredLoSCDFTerm θ (outageThreshold R rho)) L).1.mul_left _

/-- Exact $L$-th power factorization of `printedTypeIDioWithFactorial`. -/
theorem printedTypeIDioWithFactorial_eq_pow (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (R rho : ℝ) :
    net.printedTypeIDioWithFactorial θ L R rho =
      (net.printedSquaredLoSCDF θ (outageThreshold R rho)) ^ L := by
  rw [printedTypeIDioWithFactorial_def, tsum_mul_left,
    (summable_and_tsum_pi_prod
      (net.printedSquaredLoSCDFTerm_nonneg θ (outageThreshold R rho))
      (net.summable_printedSquaredLoSCDFTerm θ (outageThreshold R rho)) L).2,
    printedSquaredLoSCDF_def, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- When $0 < \Psi_{gLoS}(\boldsymbol{\theta}) < 1$ and $x > 0$, `printedSquaredLoSCDF θ x` is
strictly smaller than `channelGainCDF θ x`. -/
theorem printedSquaredLoSCDF_lt_channelGainCDF (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {x : ℝ} (hx : 0 < x) (hpos : 0 < net.psiGLoS θ) (hlt : net.psiGLoS θ < 1) :
    net.printedSquaredLoSCDF θ x < net.channelGainCDF θ x := by
  rw [printedSquaredLoSCDF_def, channelGainCDF_def]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have hsq_lt : (net.psiGLoS θ) ^ 2 < net.psiGLoS θ := by nlinarith
  have hdiv_lt : (net.psiGLoS θ) ^ 2 / net.psiGNLoS < net.psiGLoS θ / net.psiGNLoS :=
    div_lt_div_of_pos_right hsq_lt net.psiGNLoS_pos
  have hdiv_nonneg : 0 ≤ (net.psiGLoS θ) ^ 2 / net.psiGNLoS :=
    div_nonneg (sq_nonneg _) net.psiGNLoS_pos.le
  refine (net.summable_printedSquaredLoSCDFTerm θ x).tsum_lt_tsum (i := 1) (fun i ↦ ?_) ?_
    (net.summable_channelGainCDFTerm θ x)
  · rw [printedSquaredLoSCDFTerm_def, channelGainCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
    refine mul_le_mul_of_nonneg_right ?_ (TauCeti.regularizedGamma_nonneg _ _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hdiv_nonneg hdiv_lt.le i)
      (Nat.cast_nonneg _)
  · rw [printedSquaredLoSCDFTerm_def, channelGainCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    refine mul_lt_mul_of_pos_right hdiv_lt ?_
    exact TauCeti.regularizedGamma_pos (by positivity) (div_pos hx net.psiGNLoS_pos)

/-- When $1 < \Psi_{gLoS}(\boldsymbol{\theta})$ and $x > 0$, `channelGainCDF θ x` is strictly
smaller than `printedSquaredLoSCDF θ x`. -/
theorem channelGainCDF_lt_printedSquaredLoSCDF (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {x : ℝ} (hx : 0 < x) (hgt : 1 < net.psiGLoS θ) :
    net.channelGainCDF θ x < net.printedSquaredLoSCDF θ x := by
  rw [channelGainCDF_def, printedSquaredLoSCDF_def]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have hlt_sq : net.psiGLoS θ < (net.psiGLoS θ) ^ 2 := by nlinarith
  have hdiv_lt : net.psiGLoS θ / net.psiGNLoS < (net.psiGLoS θ) ^ 2 / net.psiGNLoS :=
    div_lt_div_of_pos_right hlt_sq net.psiGNLoS_pos
  have hdiv_nonneg : 0 ≤ net.psiGLoS θ / net.psiGNLoS :=
    div_nonneg (net.psiGLoS_nonneg θ) net.psiGNLoS_pos.le
  refine (net.summable_channelGainCDFTerm θ x).tsum_lt_tsum (i := 1) (fun i ↦ ?_) ?_
    (net.summable_printedSquaredLoSCDFTerm θ x)
  · rw [channelGainCDFTerm_def, printedSquaredLoSCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
    refine mul_le_mul_of_nonneg_right ?_ (TauCeti.regularizedGamma_nonneg _ _)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hdiv_nonneg hdiv_lt.le i)
      (Nat.cast_nonneg _)
  · rw [channelGainCDFTerm_def, printedSquaredLoSCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
    simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
    refine mul_lt_mul_of_pos_right hdiv_lt ?_
    exact TauCeti.regularizedGamma_pos (by positivity) (div_pos hx net.psiGNLoS_pos)

/-- When $\Psi_{gLoS}(\boldsymbol{\theta}) \in \{0, 1\}$, `printedSquaredLoSCDF` equals
`channelGainCDF`. -/
theorem printedSquaredLoSCDF_eq_channelGainCDF_of_eq_zero_or_one (net : MultiRISNetwork K)
    (θ : net.PhaseShift) (h : net.psiGLoS θ = 0 ∨ net.psiGLoS θ = 1) (x : ℝ) :
    net.printedSquaredLoSCDF θ x = net.channelGainCDF θ x := by
  have hsq : (net.psiGLoS θ) ^ 2 = net.psiGLoS θ := by
    rcases h with h0 | h1
    · rw [h0, zero_pow two_ne_zero]
    · rw [h1, one_pow]
  simp only [printedSquaredLoSCDF_def, channelGainCDF_def, printedSquaredLoSCDFTerm_def,
    channelGainCDFTerm_def, hsq]

/-- When $0 < \Psi_{gLoS}(\boldsymbol{\theta}) < 1$, $L > 0$, $R > 0$, and $\rho > 0$,
`printedTypeIDioWithFactorial` is strictly smaller than `outageProbTypeI`. -/
theorem printedTypeIDioWithFactorial_lt_outageProbTypeI (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} {R rho : ℝ} (hL : 0 < L) (hR : 0 < R) (hrho : 0 < rho)
    (hpos : 0 < net.psiGLoS θ) (hlt : net.psiGLoS θ < 1) :
    net.printedTypeIDioWithFactorial θ L R rho < net.outageProbTypeI θ L R rho := by
  rw [printedTypeIDioWithFactorial_eq_pow, outageProbTypeI_def]
  exact pow_lt_pow_left₀
    (net.printedSquaredLoSCDF_lt_channelGainCDF θ (outageThreshold_pos hR hrho) hpos hlt)
    (net.printedSquaredLoSCDF_nonneg θ _) hL.ne'

/-- When $1 < \Psi_{gLoS}(\boldsymbol{\theta})$, $L > 0$, $R > 0$, and $\rho > 0$,
`outageProbTypeI` is strictly smaller than `printedTypeIDioWithFactorial`. -/
theorem outageProbTypeI_lt_printedTypeIDioWithFactorial (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} {R rho : ℝ} (hL : 0 < L) (hR : 0 < R) (hrho : 0 < rho)
    (hgt : 1 < net.psiGLoS θ) :
    net.outageProbTypeI θ L R rho < net.printedTypeIDioWithFactorial θ L R rho := by
  rw [outageProbTypeI_def, printedTypeIDioWithFactorial_eq_pow]
  exact pow_lt_pow_left₀
    (net.channelGainCDF_lt_printedSquaredLoSCDF θ (outageThreshold_pos hR hrho) hgt)
    (net.channelGainCDF_nonneg θ _) hL.ne'

/-- Disproof of the printed squared-LoS multi-index series whenever
$\Psi_{gLoS}(\boldsymbol{\theta}) \notin \{0, 1\}$, $L > 0$, $R > 0$, and $\rho > 0$. -/
theorem printedTypeIDioWithFactorial_ne_outageProbTypeI (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} {R rho : ℝ} (h0 : net.psiGLoS θ ≠ 0) (h1 : net.psiGLoS θ ≠ 1)
    (hL : 0 < L) (hR : 0 < R) (hrho : 0 < rho) :
    net.printedTypeIDioWithFactorial θ L R rho ≠ net.outageProbTypeI θ L R rho := by
  have hpos : 0 < net.psiGLoS θ := lt_of_le_of_ne (net.psiGLoS_nonneg θ) h0.symm
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact (net.printedTypeIDioWithFactorial_lt_outageProbTypeI θ hL hR hrho hpos hlt).ne
  · exact (net.outageProbTypeI_lt_printedTypeIDioWithFactorial θ hL hR hrho hgt).ne'

/-- Necessary and sufficient condition for `printedTypeIDioWithFactorial` to match
`outageProbTypeI` when $L > 0$, $R > 0$, $\rho > 0$. -/
theorem printedTypeIDioWithFactorial_eq_outageProbTypeI_iff (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L : ℕ} {R rho : ℝ} (hL : 0 < L) (hR : 0 < R) (hrho : 0 < rho) :
    net.printedTypeIDioWithFactorial θ L R rho = net.outageProbTypeI θ L R rho ↔
      net.psiGLoS θ = 0 ∨ net.psiGLoS θ = 1 := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact net.printedTypeIDioWithFactorial_ne_outageProbTypeI θ hne.1 hne.2 hL hR hrho heq
  · rw [printedTypeIDioWithFactorial_eq_pow, outageProbTypeI_def,
      net.printedSquaredLoSCDF_eq_channelGainCDF_of_eq_zero_or_one θ h]

/-! ### Erratum 3: Printed Impact Factor Exponent `-l` vs `-L` (Section IV-B1) -/

/-- Phase-shift, LoS, and NLoS impact factor with the lowercase round index `l` printed in
Section IV-B1: $e^{-L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}} \Psi_{gNLoS}^{-l}$. -/
def printedPhaseShiftImpactFactor (net : MultiRISNetwork K) (θ : net.PhaseShift) (L l : ℕ) : ℝ :=
  Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) * net.psiGNLoS ^ (-(l : ℝ))

/-- Defining formula for `printedPhaseShiftImpactFactor`. -/
theorem printedPhaseShiftImpactFactor_def (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L l : ℕ) :
    net.printedPhaseShiftImpactFactor θ L l =
      Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) * net.psiGNLoS ^ (-(l : ℝ)) :=
  (rfl)

/-- Disproof of the printed lowercase-$l$ impact factor whenever $\Psi_{gNLoS} \ne 1$ and
$l \ne L$. -/
theorem printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor (net : MultiRISNetwork K)
    (θ : net.PhaseShift) {L l : ℕ} (hpsi : net.psiGNLoS ≠ 1) (hl : l ≠ L) :
    net.printedPhaseShiftImpactFactor θ L l ≠ net.phaseShiftImpactFactor θ L := by
  rw [printedPhaseShiftImpactFactor_def, phaseShiftImpactFactor_def]
  intro heq
  have hpow := mul_left_cancel₀ (Real.exp_ne_zero _) heq
  have hlog := (Real.rpow_right_inj net.psiGNLoS_pos hpsi).mp hpow
  exact hl (Nat.cast_injective (neg_inj.mp hlog))

/-- Necessary and sufficient condition for `printedPhaseShiftImpactFactor` to equal
`phaseShiftImpactFactor`. -/
theorem printedPhaseShiftImpactFactor_eq_iff (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L l : ℕ) :
    net.printedPhaseShiftImpactFactor θ L l = net.phaseShiftImpactFactor θ L ↔
      net.psiGNLoS = 1 ∨ l = L := by
  refine ⟨fun heq ↦ ?_, fun h ↦ ?_⟩
  · by_contra hne
    rw [not_or] at hne
    exact net.printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor θ hne.1 hne.2 heq
  · rcases h with h1 | rfl
    · simp [printedPhaseShiftImpactFactor_def, phaseShiftImpactFactor_def, h1]
    · rw [printedPhaseShiftImpactFactor_def, phaseShiftImpactFactor_def]

/-- Using `printedPhaseShiftImpactFactor` inside the asymptotic factorization formula produces an
incorrect asymptotic Type-I HARQ outage approximation whenever $\Psi_{gNLoS} \ne 1$, $l \ne L$,
$R > 0$, and $\rho > 0$. -/
theorem printedAsympOutageTypeI_ne_asympOutageTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L l : ℕ} {R rho : ℝ} (hpsi : net.psiGNLoS ≠ 1) (hl : l ≠ L) (hR : 0 < R) (hrho : 0 < rho) :
    net.printedPhaseShiftImpactFactor θ L l *
        (codingGainTypeI R * rho) ^ (-(diversityOrderTypeI L : ℝ)) ≠
      net.asympOutageTypeI θ L R rho := by
  rw [net.asympOutageTypeI_eq_factorization θ L hR hrho]
  have hpow_ne : (codingGainTypeI R * rho) ^ (-(diversityOrderTypeI L : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (codingGainTypeI_pos hR) hrho) _).ne'
  exact fun heq ↦
    net.printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor θ hpsi hl
      (mul_right_cancel₀ hpow_ne heq)

/-- Using `printedPhaseShiftImpactFactor` inside the asymptotic factorization formula produces an
incorrect asymptotic HARQ-CC outage approximation whenever $\Psi_{gNLoS} \ne 1$, $l \ne L$,
$L \ge 1$, $R > 0$, and $\rho > 0$. -/
theorem printedAsympOutageCC_ne_asympOutageCC (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L l : ℕ} (hL : 0 < L) {R rho : ℝ} (hpsi : net.psiGNLoS ≠ 1) (hl : l ≠ L) (hR : 0 < R)
    (hrho : 0 < rho) :
    net.printedPhaseShiftImpactFactor θ L l *
        (codingGainCC L R * rho) ^ (-(diversityOrderCC L : ℝ)) ≠
      net.asympOutageCC θ L R rho := by
  rw [net.asympOutageCC_eq_factorization θ hL hR hrho]
  have hpow_ne : (codingGainCC L R * rho) ^ (-(diversityOrderCC L : ℝ)) ≠ 0 :=
    (Real.rpow_pos_of_pos (mul_pos (codingGainCC_pos L hR) hrho) _).ne'
  exact fun heq ↦
    net.printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor θ hpsi hl
      (mul_right_cancel₀ hpow_ne heq)

end MultiRISNetwork

/-! ### Section V Counterexamples Across All Three Errata -/

/-- On `sec5BenchmarkNetwork` with `sec5BenchmarkPhaseShift`, the true SNR-rescaled cumulative
channel gain CDF $\Pr(\sum_{l=1}^L \rho |h_l|^2 \le y)$ is strictly smaller than the unrescaled
printed formula `totalGainCDF` for all $L \ge 1$, $\rho > 1$, and $y > 0$. -/
theorem sec5Benchmark_sum_mul_norm_sq_le_lt_totalGainCDF {L : ℕ} (hL : 0 < L) {rho y : ℝ}
    (hrho : 1 < rho) (hy : 0 < y) :
    (sec5BenchmarkNetwork.multiRoundFadingMeasure L).real
        {ω | ∑ l : Fin L, rho * ‖sec5BenchmarkNetwork.canonicalMultiRoundChannel
          sec5BenchmarkPhaseShift L l ω‖ ^ 2 ≤ y} <
      sec5BenchmarkNetwork.totalGainCDF sec5BenchmarkPhaseShift L y :=
  sec5BenchmarkNetwork.measureReal_sum_mul_norm_sq_le_lt_totalGainCDF sec5BenchmarkPhaseShift hL
    (sec5BenchmarkNetwork.iIndepFun_canonicalMultiRoundChannel sec5BenchmarkPhaseShift L)
    (sec5BenchmarkNetwork.hasEquivChannelLaw_canonicalMultiRoundChannel sec5BenchmarkPhaseShift L)
    hrho hy

/-- Concrete Section V refutation of Erratum 1 at $L = 4$, $\rho = 10$,
and $y = 1$. -/
theorem sec5Benchmark_sum_mul_norm_sq_le_ne_totalGainCDF :
    (sec5BenchmarkNetwork.multiRoundFadingMeasure 4).real
        {ω | ∑ l : Fin 4, (10 : ℝ) * ‖sec5BenchmarkNetwork.canonicalMultiRoundChannel
          sec5BenchmarkPhaseShift 4 l ω‖ ^ 2 ≤ 1} ≠
      sec5BenchmarkNetwork.totalGainCDF sec5BenchmarkPhaseShift 4 1 :=
  (sec5Benchmark_sum_mul_norm_sq_le_lt_totalGainCDF (by decide : 0 < 4)
    (by norm_num : (1 : ℝ) < 10) zero_lt_one).ne

/-- On `sec5BenchmarkNetwork` under `sec5BenchmarkPhaseShift`, the LoS power satisfies
$\Psi_{gLoS}(\boldsymbol{\theta}) > 1$. -/
theorem one_lt_psiGLoS_sec5Benchmark :
    1 < sec5BenchmarkNetwork.psiGLoS sec5BenchmarkPhaseShift := by
  have hre_gt_one : 1 < (sec5BenchmarkNetwork.losMean sec5BenchmarkPhaseShift).re := by
    rw [MultiRISNetwork.losMean_def, add_re, re_sum]
    have hsd :
        0 ≤ ((Real.sqrt (sec5BenchmarkNetwork.betaSD * sec5BenchmarkNetwork.kappaSD /
          (sec5BenchmarkNetwork.kappaSD + 1)) : ℂ) * sec5BenchmarkNetwork.losSD).re := by
      rw [sec5BenchmarkNetwork_losSD, mul_one, ofReal_re]
      exact Real.sqrt_nonneg _
    have hbetaRD : ∀ k : Fin 3, (1 / 5 : ℝ) ≤ sec5BenchmarkNetwork.betaRD k := by
      intro k
      rw [sec5BenchmarkNetwork_betaRD, distPathLoss_def]
      have hpow :
          ((1 / 5 : ℝ)) ^ (5 : ℕ) ≤ (((40 : ℝ) / 20) ^ (-(11 / 5 : ℝ))) ^ (5 : ℕ) := by
        rw [← Real.rpow_natCast (((40 : ℝ) / 20) ^ (-(11 / 5 : ℝ))) 5,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 40 / 20)]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow
    have hbetaSR : ∀ k : Fin 3, sec5BenchmarkNetwork.betaSR k = 4 / 25 := by
      intro k
      rw [sec5BenchmarkNetwork_betaSR, distPathLoss_def]
      norm_num
    have hkappaRD : ∀ k : Fin 3,
        (1 / 2 : ℝ) ≤
          sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1) := by
      intro k
      have hk1 : (1 : ℝ) ≤ sec5BenchmarkNetwork.kappaRD k := by
        rw [sec5BenchmarkNetwork_kappaRD]
        exact Real.one_le_rpow (by norm_num) (by norm_num)
      rw [div_le_div_iff₀ (by norm_num) (sec5BenchmarkNetwork.kappaRD_add_one_pos k)]
      linarith
    have hrd_coeff : ∀ k : Fin 3,
        (3 / 25 : ℝ) ≤
          Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
            sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) := by
      intro k
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := hbetaRD k
      have h2 := hbetaSR k
      have h3 := hkappaRD k
      have hprod :
          (1 / 5 : ℝ) * (4 / 25) * (1 / 2) ≤
            sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
              (sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) := by
        rw [h2]
        refine mul_le_mul (mul_le_mul_of_nonneg_right h1 (by norm_num)) h3 (by norm_num) ?_
        exact mul_nonneg (sec5BenchmarkNetwork.betaRD_pos k).le (by norm_num)
      have h4 :
          sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
            (sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) =
          sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
            sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1) := by ring
      linarith
    have hcos_sum : ∀ k : Fin 3,
        (3 : ℝ) ≤ ∑ n : Fin (sec5BenchmarkNetwork.N k),
          Real.cos (sec5BenchmarkPhaseShift k n) := by
      intro k
      let e : Fin (sec5BenchmarkNetwork.N k) ≃ Fin 4 :=
        (Fin.castOrderIso (sec5BenchmarkNetwork_N k)).toEquiv
      have hsum :
          ∑ n : Fin (sec5BenchmarkNetwork.N k), Real.cos (sec5BenchmarkPhaseShift k n) =
            ∑ n : Fin 4, Real.cos (![0, Real.pi / 6, Real.pi / 4, Real.pi / 3] n) := by
        refine Fintype.sum_equiv e _ _ fun n ↦ ?_
        rw [sec5BenchmarkPhaseShift_apply]
        rfl
      rw [hsum, Fin.sum_univ_four]
      have h0 : ![0, Real.pi / 6, Real.pi / 4, Real.pi / 3] 0 = 0 := rfl
      have h1 : ![0, Real.pi / 6, Real.pi / 4, Real.pi / 3] 1 = Real.pi / 6 := rfl
      have h2 : ![0, Real.pi / 6, Real.pi / 4, Real.pi / 3] 2 = Real.pi / 4 := rfl
      have h3 : ![0, Real.pi / 6, Real.pi / 4, Real.pi / 3] 3 = Real.pi / 3 := rfl
      rw [h0, h1, h2, h3, Real.cos_zero, Real.cos_pi_div_six, Real.cos_pi_div_four,
        Real.cos_pi_div_three]
      have hsqrt3 : (17 / 10 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      have hsqrt2 : (7 / 5 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    have hris_sum :
        (27 / 25 : ℝ) ≤
          ∑ k : Fin 3,
            (∑ n : Fin (sec5BenchmarkNetwork.N k),
              ((Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
                  sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) : ℂ) *
                sec5BenchmarkNetwork.losRD k n *
                Complex.exp (Complex.I * (sec5BenchmarkPhaseShift k n : ℂ)) *
                sec5BenchmarkNetwork.losSR k n)).re := by
      have hper_k : ∀ k : Fin 3,
          (9 / 25 : ℝ) ≤
            (∑ n : Fin (sec5BenchmarkNetwork.N k),
              ((Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
                  sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) : ℂ) *
                sec5BenchmarkNetwork.losRD k n *
                Complex.exp (Complex.I * (sec5BenchmarkPhaseShift k n : ℂ)) *
                sec5BenchmarkNetwork.losSR k n)).re := by
        intro k
        rw [re_sum]
        have hterm : ∀ n : Fin (sec5BenchmarkNetwork.N k),
            ((Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
                sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) : ℂ) *
              sec5BenchmarkNetwork.losRD k n *
              Complex.exp (Complex.I * (sec5BenchmarkPhaseShift k n : ℂ)) *
              sec5BenchmarkNetwork.losSR k n).re =
            Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
                sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) *
              Real.cos (sec5BenchmarkPhaseShift k n) := by
          intro n
          rw [sec5BenchmarkNetwork_losRD, sec5BenchmarkNetwork_losSR, mul_one, mul_one,
            mul_comm Complex.I, Complex.exp_mul_I]
          simp [mul_add, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
        simp_rw [hterm, ← Finset.mul_sum]
        calc (9 / 25 : ℝ) = (3 / 25 : ℝ) * 3 := by norm_num
          _ ≤ Real.sqrt (sec5BenchmarkNetwork.betaRD k * sec5BenchmarkNetwork.betaSR k *
                sec5BenchmarkNetwork.kappaRD k / (sec5BenchmarkNetwork.kappaRD k + 1)) *
              ∑ n : Fin (sec5BenchmarkNetwork.N k), Real.cos (sec5BenchmarkPhaseShift k n) :=
            mul_le_mul (hrd_coeff k) (hcos_sum k) (by norm_num) (Real.sqrt_nonneg _)
      calc (27 / 25 : ℝ) = ∑ _k : Fin 3, (9 / 25 : ℝ) := by norm_num
        _ ≤ _ := Finset.sum_le_sum fun k _ ↦ hper_k k
    linarith
  have hnorm_gt_one : 1 < ‖sec5BenchmarkNetwork.losMean sec5BenchmarkPhaseShift‖ :=
    hre_gt_one.trans_le (Complex.re_le_norm _)
  rw [MultiRISNetwork.psiGLoS_def]
  nlinarith

/-- On `sec5BenchmarkNetwork` with `sec5BenchmarkPhaseShift`, the true Type-I HARQ outage
probability is strictly less than `printedTypeIDioWithFactorial` for all $L > 0$, $R > 0$,
$\rho > 0$. -/
theorem sec5Benchmark_outageProbTypeI_lt_printedTypeIDioWithFactorial {L : ℕ} {R rho : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hrho : 0 < rho) :
    sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkPhaseShift L R rho <
      sec5BenchmarkNetwork.printedTypeIDioWithFactorial sec5BenchmarkPhaseShift L R rho :=
  sec5BenchmarkNetwork.outageProbTypeI_lt_printedTypeIDioWithFactorial sec5BenchmarkPhaseShift
    hL hR hrho one_lt_psiGLoS_sec5Benchmark

/-- Concrete Section V refutation of Erratum 2 at $L = 4$, $R = 4$,
$\rho = 1$. -/
theorem sec5Benchmark_printedTypeIDioWithFactorial_ne_outageProbTypeI :
    sec5BenchmarkNetwork.printedTypeIDioWithFactorial sec5BenchmarkPhaseShift 4 4 1 ≠
      sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkPhaseShift 4 4 1 :=
  (sec5Benchmark_outageProbTypeI_lt_printedTypeIDioWithFactorial
    (by decide : 0 < 4) (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 1)).ne'

/-- On `sec5BenchmarkNetwork`, the total NLoS variance satisfies $\Psi_{gNLoS} < 1$. -/
theorem sec5Benchmark_psiGNLoS_lt_one : sec5BenchmarkNetwork.psiGNLoS < 1 := by
  rw [MultiRISNetwork.psiGNLoS_def]
  have hbetaSD_lt : sec5BenchmarkNetwork.betaSD < 4 / 49 := by
    rw [sec5BenchmarkNetwork_betaSD, distPathLoss_def]
    have hpow :
        (((70 : ℝ) / 20) ^ (-(5 / 2 : ℝ))) ^ (2 : ℕ) < (4 / 49 : ℝ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (((70 : ℝ) / 20) ^ (-(5 / 2 : ℝ))) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 70 / 20)]
      norm_num
    exact (pow_lt_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      two_ne_zero).mp hpow
  have hsd_lt : sec5BenchmarkNetwork.betaSD / (sec5BenchmarkNetwork.kappaSD + 1) < 4 / 49 := by
    have hge1 : 1 ≤ sec5BenchmarkNetwork.kappaSD + 1 := by
      linarith [sec5BenchmarkNetwork.kappaSD_nonneg]
    exact (div_le_self sec5BenchmarkNetwork.betaSD_pos.le hge1).trans_lt hbetaSD_lt
  have hbetaSR : ∀ k : Fin 3, sec5BenchmarkNetwork.betaSR k = 4 / 25 := fun k ↦ by
    rw [sec5BenchmarkNetwork_betaSR, distPathLoss_def]
    norm_num
  have hbetaRD_lt : ∀ k : Fin 3, sec5BenchmarkNetwork.betaRD k < 1 / 4 := fun k ↦ by
    rw [sec5BenchmarkNetwork_betaRD, distPathLoss_def]
    have hlt : ((40 : ℝ) / 20) ^ (-(11 / 5 : ℝ)) < ((40 : ℝ) / 20) ^ (-2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 40 / 20) (by norm_num)
    have hval : ((40 : ℝ) / 20) ^ (-2 : ℝ) = 1 / 4 := by norm_num
    linarith
  have hterm_le : ∀ k : Fin 3,
      (sec5BenchmarkNetwork.N k : ℝ) * sec5BenchmarkNetwork.betaRD k *
        sec5BenchmarkNetwork.betaSR k / (sec5BenchmarkNetwork.kappaRD k + 1) ≤ 4 / 25 := by
    intro k
    have hge1 : 1 ≤ sec5BenchmarkNetwork.kappaRD k + 1 := by
      linarith [sec5BenchmarkNetwork.kappaRD_nonneg k]
    have hnum_nonneg :
        0 ≤ (sec5BenchmarkNetwork.N k : ℝ) * sec5BenchmarkNetwork.betaRD k *
          sec5BenchmarkNetwork.betaSR k :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sec5BenchmarkNetwork.betaRD_pos k).le)
        (sec5BenchmarkNetwork.betaSR_pos k).le
    calc
      (sec5BenchmarkNetwork.N k : ℝ) * sec5BenchmarkNetwork.betaRD k *
          sec5BenchmarkNetwork.betaSR k / (sec5BenchmarkNetwork.kappaRD k + 1)
        ≤ (sec5BenchmarkNetwork.N k : ℝ) * sec5BenchmarkNetwork.betaRD k *
            sec5BenchmarkNetwork.betaSR k := div_le_self hnum_nonneg hge1
      _ = 4 * sec5BenchmarkNetwork.betaRD k * (4 / 25) := by
          rw [sec5BenchmarkNetwork_N, hbetaSR k]
          norm_num
      _ ≤ 4 * (1 / 4) * (4 / 25) := by
          have := (hbetaRD_lt k).le
          linarith
      _ = 4 / 25 := by norm_num
  have hsum_le :
      ∑ k : Fin 3,
        (sec5BenchmarkNetwork.N k : ℝ) * sec5BenchmarkNetwork.betaRD k *
          sec5BenchmarkNetwork.betaSR k / (sec5BenchmarkNetwork.kappaRD k + 1) ≤ 12 / 25 := by
    calc
      ∑ k : Fin 3,
        (sec5BenchmarkNetwork.N k : ℝ) * sec5BenchmarkNetwork.betaRD k *
          sec5BenchmarkNetwork.betaSR k / (sec5BenchmarkNetwork.kappaRD k + 1)
        ≤ ∑ _k : Fin 3, (4 / 25 : ℝ) := Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = 12 / 25 := by norm_num
  linarith

/-- Concrete Section V refutation of Erratum 3: for any round index
$l \ne 4$, `printedPhaseShiftImpactFactor` disagrees with `phaseShiftImpactFactor` at $L = 4$. -/
theorem sec5Benchmark_printedPhaseShiftImpactFactor_ne {l : ℕ} (hl : l ≠ 4) :
    sec5BenchmarkNetwork.printedPhaseShiftImpactFactor sec5BenchmarkPhaseShift 4 l ≠
      sec5BenchmarkNetwork.phaseShiftImpactFactor sec5BenchmarkPhaseShift 4 :=
  sec5BenchmarkNetwork.printedPhaseShiftImpactFactor_ne_phaseShiftImpactFactor
    sec5BenchmarkPhaseShift sec5Benchmark_psiGNLoS_lt_one.ne hl

/-! ### Explicit 1-RIS 1-Element Witness Networks for Both Type-I Regimes -/

/-- Simple 1-RIS, 1-element network with $\beta^{(s,d)} = 4$,
$\beta_1^{(s,r)} = \beta_1^{(r,d)} = 1$, $\kappa^{(s,d)} = 1$, $\kappa_1^{(r,d)} = 0$, and unit
LoS components, whose LoS power is $\Psi_{gLoS}(\boldsymbol{\theta}) = 2 > 1$. -/
def errataWitnessNetwork : MultiRISNetwork 1 where
  N := ![1]
  betaSD := 4
  betaSR := ![1]
  betaRD := ![1]
  kappaSD := 1
  kappaRD := ![0]
  losSD := 1
  losSR := fun _ _ ↦ 1
  losRD := fun _ _ ↦ 1
  betaSD_pos := by norm_num
  betaSR_pos := fun k ↦ by fin_cases k; norm_num
  betaRD_pos := fun k ↦ by fin_cases k; norm_num
  kappaSD_nonneg := by norm_num
  kappaRD_nonneg := fun k ↦ by fin_cases k; norm_num
  norm_losSD := norm_one
  norm_losSR := fun _ _ ↦ norm_one
  norm_losRD := fun _ _ ↦ norm_one

/-- For `errataWitnessNetwork`, the LoS power equals $2$ for any phase-shift configuration. -/
theorem psiGLoS_errataWitnessNetwork (θ : errataWitnessNetwork.PhaseShift) :
    errataWitnessNetwork.psiGLoS θ = 2 := by
  rw [MultiRISNetwork.psiGLoS_def, MultiRISNetwork.losMean_def]
  simp [errataWitnessNetwork, div_pow, sq_abs]
  norm_num

/-- For `errataWitnessNetwork`, `outageProbTypeI` is strictly smaller than
`printedTypeIDioWithFactorial` for all $L > 0$, $R > 0$, $\rho > 0$. -/
theorem errataWitnessNetwork_outageProbTypeI_lt_printedTypeIDioWithFactorial {L : ℕ} {R rho : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hrho : 0 < rho) :
    errataWitnessNetwork.outageProbTypeI (fun _ _ ↦ 0) L R rho <
      errataWitnessNetwork.printedTypeIDioWithFactorial (fun _ _ ↦ 0) L R rho := by
  refine errataWitnessNetwork.outageProbTypeI_lt_printedTypeIDioWithFactorial (fun _ _ ↦ 0)
    hL hR hrho ?_
  rw [psiGLoS_errataWitnessNetwork]
  norm_num

/-- Simple 1-RIS, 1-element network with $\beta^{(s,d)} = 1$,
$\beta_1^{(s,r)} = \beta_1^{(r,d)} = 1$, $\kappa^{(s,d)} = 1$, $\kappa_1^{(r,d)} = 0$, and unit
LoS components, whose LoS power is $\Psi_{gLoS}(\boldsymbol{\theta}) = 1 / 2 \in (0, 1)$. -/
def errataSubunitLoSNetwork : MultiRISNetwork 1 where
  N := ![1]
  betaSD := 1
  betaSR := ![1]
  betaRD := ![1]
  kappaSD := 1
  kappaRD := ![0]
  losSD := 1
  losSR := fun _ _ ↦ 1
  losRD := fun _ _ ↦ 1
  betaSD_pos := by norm_num
  betaSR_pos := fun k ↦ by fin_cases k; norm_num
  betaRD_pos := fun k ↦ by fin_cases k; norm_num
  kappaSD_nonneg := by norm_num
  kappaRD_nonneg := fun k ↦ by fin_cases k; norm_num
  norm_losSD := norm_one
  norm_losSR := fun _ _ ↦ norm_one
  norm_losRD := fun _ _ ↦ norm_one

/-- For `errataSubunitLoSNetwork`, the LoS power equals $1 / 2$ for any phase-shift
configuration. -/
theorem psiGLoS_errataSubunitLoSNetwork (θ : errataSubunitLoSNetwork.PhaseShift) :
    errataSubunitLoSNetwork.psiGLoS θ = 1 / 2 := by
  rw [MultiRISNetwork.psiGLoS_def, MultiRISNetwork.losMean_def]
  simp [errataSubunitLoSNetwork]
  norm_num

/-- For `errataSubunitLoSNetwork`, `printedTypeIDioWithFactorial` is strictly smaller than
`outageProbTypeI` for all $L > 0$, $R > 0$, $\rho > 0$. -/
theorem errataSubunitLoSNetwork_printedTypeIDioWithFactorial_lt_outageProbTypeI {L : ℕ}
    {R rho : ℝ} (hL : 0 < L) (hR : 0 < R) (hrho : 0 < rho) :
    errataSubunitLoSNetwork.printedTypeIDioWithFactorial (fun _ _ ↦ 0) L R rho <
      errataSubunitLoSNetwork.outageProbTypeI (fun _ _ ↦ 0) L R rho := by
  refine errataSubunitLoSNetwork.printedTypeIDioWithFactorial_lt_outageProbTypeI (fun _ _ ↦ 0)
    hL hR hrho ?_ ?_ <;>
    · rw [psiGLoS_errataSubunitLoSNetwork]
      norm_num

/-! ### Standing-Hypothesis Joint Non-Vacuity -/

/-- Joint non-vacuity witness showing that all standing assumptions of the paper (strictly positive
RIS element counts, feasible phase shifts, canonical $L$-round independent complex Gaussian fading
measure, $L \ge 1$, $R > 0$, $\rho > 0$) are jointly satisfiable together with all three errata
disproofs simultaneously on `sec5BenchmarkNetwork` (`L = 4`, `R = 4`, `rho = 10`, `y = 1`,
`l = 1`). -/
theorem errata_standing_hypotheses_nonvacuous :
    (∀ k : Fin 3, 0 < sec5BenchmarkNetwork.N k) ∧
      sec5BenchmarkNetwork.FeasiblePhaseShift sec5BenchmarkPhaseShift ∧
      IsProbabilityMeasure (sec5BenchmarkNetwork.multiRoundFadingMeasure 4) ∧
      (sec5BenchmarkNetwork.multiRoundFadingMeasure 4).real
          {ω | ∑ l : Fin 4, (10 : ℝ) * ‖sec5BenchmarkNetwork.canonicalMultiRoundChannel
            sec5BenchmarkPhaseShift 4 l ω‖ ^ 2 ≤ 1} ≠
        sec5BenchmarkNetwork.totalGainCDF sec5BenchmarkPhaseShift 4 1 ∧
      sec5BenchmarkNetwork.printedTypeIDioWithFactorial sec5BenchmarkPhaseShift 4 4 10 ≠
        sec5BenchmarkNetwork.outageProbTypeI sec5BenchmarkPhaseShift 4 4 10 ∧
      sec5BenchmarkNetwork.printedPhaseShiftImpactFactor sec5BenchmarkPhaseShift 4 1 ≠
        sec5BenchmarkNetwork.phaseShiftImpactFactor sec5BenchmarkPhaseShift 4 := by
  refine ⟨fun k ↦ by rw [sec5BenchmarkNetwork_N]; decide,
    feasiblePhaseShift_sec5BenchmarkPhaseShift, inferInstance,
    sec5Benchmark_sum_mul_norm_sq_le_ne_totalGainCDF, ?_, ?_⟩
  · exact (sec5Benchmark_outageProbTypeI_lt_printedTypeIDioWithFactorial
      (by decide : 0 < 4) (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 10)).ne'
  · exact sec5Benchmark_printedPhaseShiftImpactFactor_ne (by decide : 1 ≠ 4)

end Papers.arxiv_2209_11501
