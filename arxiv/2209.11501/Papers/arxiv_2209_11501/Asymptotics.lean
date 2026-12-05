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

public import Papers.arxiv_2209_11501.SystemModel
public import PaperLib.Analysis.SpecialFunctions.IncompleteGammaSeries
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# High-SNR Asymptotic Outage Analysis, Coding Gain, and Diversity Order

This module formalizes the high-SNR asymptotic analysis in Section IV of
Qi Cao, Huan Zhang, Zheng Shi, Hong Wang, Yaru Fu, Guanghua Yang, and Shaodan Ma, *Outage
Performance Analysis of HARQ-Aided Multi-RIS Systems* (`arXiv:2209.11501v1`), consuming the
reusable incomplete gamma alternating series and small-argument bounds in
`PaperLib.Analysis.SpecialFunctions.IncompleteGammaSeries`.

## Main declarations

* `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbTypeI_eq_tsum_prod_channelGainCDFTerm`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.outageProbTypeI_eq_tsum_prod`: Repaired $L$-fold
  product series expansion of $P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}$.
* `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageTypeI`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageTypeI_sub_isBigO_add_one`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageTypeI_sub_isLittleO`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageTypeI_sub_isBigO`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.tendsto_outageProbTypeI_div_asympOutageTypeI`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC_sub_isBigO_add_one`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC_sub_isLittleO`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC_sub_isBigO`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.tendsto_outageProbCC_div_asympOutageCC`: High-SNR
  asymptotic outage probabilities $P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}}$ and
  $P_{\mathrm{out},\infty}^{\mathrm{CC}}$, sharp $\mathcal{O}(\rho^{-(L+1)})$,
  $o(\rho^{-L})$, and $\mathcal{O}(\rho^{-L})$ remainder bounds, and ratio convergence
  $P_{\mathrm{out}} / P_{\mathrm{out},\infty} \to 1$ as $\rho \to \infty$.
* `Papers.arxiv_2209_11501.MultiRISNetwork.phaseShiftImpactFactor`,
  `Papers.arxiv_2209_11501.codingGainTypeI`,
  `Papers.arxiv_2209_11501.codingGainCC`,
  `Papers.arxiv_2209_11501.diversityOrderTypeI`,
  `Papers.arxiv_2209_11501.diversityOrderCC`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageTypeI_eq_factorization`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC_eq_factorization`,
  `Papers.arxiv_2209_11501.codingGainTypeI_lt_codingGainCC`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.asympOutageCC_lt_asympOutageTypeI`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.tendsto_neg_log_outageProbTypeI_div_log`,
  `Papers.arxiv_2209_11501.MultiRISNetwork.tendsto_neg_log_outageProbCC_div_log`: Canonical
  factorization $P_{\mathrm{out},\infty} = \mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}}
  (\mathcal{C}(R) \rho)^{-d}$, strict coding-gain comparison for $L \ge 2$, and high-SNR
  log-log diversity order $d = L$.

## Source correspondence

* `HARQ_RIS.tex`, Section IV,
  lines 288–346:
  * Repaired Eq. (14) (`\label{eqn:pout_I_dio}`, lines 292–295) and Gradshteyn–Ryzhik Eq. 8.351.1
    (line 296): `MultiRISNetwork.outageProbTypeI_eq_tsum_prod` and
    `Real.hasSum_lowerIncompleteGamma` (from
    `PaperLib.Analysis.SpecialFunctions.IncompleteGammaSeries`).
  * Eqs. (15)–(16) (`\label{eqn:pout_I_asy}`, lines 298–304):
    `MultiRISNetwork.asympOutageTypeI`, `MultiRISNetwork.asympOutageCC`,
    `MultiRISNetwork.asympOutageTypeI_sub_isBigO_add_one`,
    `MultiRISNetwork.asympOutageTypeI_sub_isLittleO`,
    `MultiRISNetwork.asympOutageTypeI_sub_isBigO`,
    `MultiRISNetwork.tendsto_outageProbTypeI_div_asympOutageTypeI`,
    `MultiRISNetwork.asympOutageCC_sub_isBigO_add_one`,
    `MultiRISNetwork.asympOutageCC_sub_isLittleO`,
    `MultiRISNetwork.asympOutageCC_sub_isBigO`,
    `MultiRISNetwork.tendsto_outageProbCC_div_asympOutageCC`.
  * Eqs. (17)–(18) (`\label{re_asy}`, lines 309–315):
    `MultiRISNetwork.phaseShiftImpactFactor`,
    `MultiRISNetwork.asympOutageTypeI_eq_factorization`,
    `MultiRISNetwork.asympOutageCC_eq_factorization`.
  * Eqs. (19)–(21) (`\label{MCG_typeI}`, lines 333–345) and Section V
    (line 387): `codingGainTypeI`, `codingGainCC`, `codingGainTypeI_lt_codingGainCC`,
    `diversityOrderTypeI`, `diversityOrderCC`, `MultiRISNetwork.asympOutageCC_lt_asympOutageTypeI`,
    `MultiRISNetwork.tendsto_neg_log_outageProbTypeI_div_log`,
    `MultiRISNetwork.tendsto_neg_log_outageProbCC_div_log`.

## Formalization Notes

* Section IV-A (`\label{eqn:pout_I_dio}`, lines 292–295) prints $\Psi_{gLoS}^2(\boldsymbol{\theta})$
  in place of $\Psi_{gLoS}(\boldsymbol{\theta})$ and $i_l$ in place of $i_l!$; the repaired identity
  is `MultiRISNetwork.outageProbTypeI_eq_tsum_prod`, and the printed formula is disproved in
  `Papers/arxiv_2209_11501/Errata.lean`.
* Section IV-B1 (`\label{Impact_Phase}`, line 315) prints lowercase exponent $\Psi_{gNLoS}^{-l}$ in
  place of $\Psi_{gNLoS}^{-L}$; the sharp formula `MultiRISNetwork.phaseShiftImpactFactor` uses
  exponent $-L$, and the printed typo is refuted in `Papers/arxiv_2209_11501/Errata.lean`.
-/

public section

noncomputable section

open Asymptotics Filter Finset Real Set
open scoped Topology

namespace Papers.arxiv_2209_11501

/-! ### Repaired Multi-Index Product Series Expansion of Type-I HARQ Outage Probability -/

/-- For any nonnegative summable sequence $a : \mathbb{N} \to \mathbb{R}$ and $L \in \mathbb{N}$,
the $L$-fold product over `idx : Fin L → ℕ` is summable and sums to
$(\sum_{i=0}^\infty a_i)^L$. -/
private theorem hasSum_prod_fin_of_nonneg {a : ℕ → ℝ} (ha : Summable a)
    (ha_nonneg : ∀ i, 0 ≤ a i) (L : ℕ) :
    HasSum (fun idx : Fin L → ℕ ↦ ∏ l : Fin L, a (idx l)) ((∑' i : ℕ, a i) ^ L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprod_nonneg : ∀ idx : Fin L → ℕ, 0 ≤ ∏ l : Fin L, a (idx l) :=
      fun idx ↦ Finset.prod_nonneg fun l _ ↦ ha_nonneg (idx l)
    have hsum_prod : Summable (fun p : ℕ × (Fin L → ℕ) ↦ a p.1 * ∏ l : Fin L, a (p.2 l)) := by
      refine (summable_prod_of_nonneg
        (fun p ↦ mul_nonneg (ha_nonneg p.1) (hprod_nonneg p.2))).mpr
        ⟨fun i ↦ ih.summable.mul_left (a i), ?_⟩
      simp_rw [tsum_mul_left]
      exact ha.mul_right _
    have hmul := ha.hasSum.mul ih hsum_prod
    let e : (ℕ × (Fin L → ℕ)) ≃ (Fin (L + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    rw [pow_succ', ← e.hasSum_iff]
    refine hmul.congr_fun fun p ↦ ?_
    change ∏ l : Fin (L + 1), a (e p l) = a p.1 * ∏ l : Fin L, a (p.2 l)
    rw [Fin.prod_univ_succ]
    rfl

namespace MultiRISNetwork

variable {K : ℕ}

/-- Repaired $L$-fold product series representation of `outageProbTypeI` in terms of
`channelGainCDFTerm`. -/
theorem outageProbTypeI_eq_tsum_prod_channelGainCDFTerm (net : MultiRISNetwork K)
    (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) :
    net.outageProbTypeI θ L R rho = ∑' idx : Fin L → ℕ,
      Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
        ∏ l : Fin L, net.channelGainCDFTerm θ (outageThreshold R rho) (idx l) := by
  rw [outageProbTypeI_def, channelGainCDF_def, mul_pow, ← Real.exp_nat_mul, tsum_mul_left,
    show (L : ℝ) * -(net.psiGLoS θ / net.psiGNLoS) =
      -(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS) by ring]
  congr 1
  exact (hasSum_prod_fin_of_nonneg (net.summable_channelGainCDFTerm θ (outageThreshold R rho))
    (net.channelGainCDFTerm_nonneg θ (outageThreshold R rho)) L).tsum_eq.symm

/-- Repaired multi-index product series representation of the Type-I HARQ outage probability
$P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}$ with unsquared LoS power
$\Psi_{gLoS}(\boldsymbol{\theta})$ and factorial denominator $i_l!$. -/
theorem outageProbTypeI_eq_tsum_prod (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    (R rho : ℝ) :
    net.outageProbTypeI θ L R rho = ∑' idx : Fin L → ℕ,
      Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
        ∏ l : Fin L, ((net.psiGLoS θ / net.psiGNLoS) ^ (idx l) / ((idx l).factorial : ℝ)) *
          (TauCeti.lowerIncompleteGamma (1 + (idx l : ℝ))
            (outageThreshold R rho / net.psiGNLoS) / Real.Gamma (1 + (idx l : ℝ))) := by
  simpa [channelGainCDFTerm_def] using
    net.outageProbTypeI_eq_tsum_prod_channelGainCDFTerm θ L R rho

/-! ### High-SNR Asymptotic Outage Probabilities and Remainder Estimates -/

/-- Leading high-SNR asymptotic Type-I HARQ outage probability
$P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}} =
e^{-L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}} (\psi / \Psi_{gNLoS})^L$. -/
def asympOutageTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) : ℝ :=
  Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
    (outageThreshold R rho / net.psiGNLoS) ^ L

/-- Defining formula for `asympOutageTypeI`. -/
theorem asympOutageTypeI_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) :
    net.asympOutageTypeI θ L R rho =
      Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
        (outageThreshold R rho / net.psiGNLoS) ^ L :=
  (rfl)

/-- For positive target rate $R > 0$ and average SNR $\rho > 0$, `asympOutageTypeI` is strictly
positive. -/
theorem asympOutageTypeI_pos (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    0 < net.asympOutageTypeI θ L R rho := by
  rw [asympOutageTypeI_def]
  exact mul_pos (Real.exp_pos _)
    (pow_pos (div_pos (outageThreshold_pos hR hrho) net.psiGNLoS_pos) L)

/-- Leading high-SNR asymptotic HARQ-CC outage probability
$P_{\mathrm{out},\infty}^{\mathrm{CC}} =
\frac{e^{-L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}}}{\Gamma(L + 1)}
(\psi / \Psi_{gNLoS})^L$. -/
def asympOutageCC (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) : ℝ :=
  (Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) / Real.Gamma ((L : ℝ) + 1)) *
    (outageThreshold R rho / net.psiGNLoS) ^ L

/-- Defining formula for `asympOutageCC`. -/
theorem asympOutageCC_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) (R rho : ℝ) :
    net.asympOutageCC θ L R rho =
      (Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) / Real.Gamma ((L : ℝ) + 1)) *
        (outageThreshold R rho / net.psiGNLoS) ^ L :=
  (rfl)

/-- Relation between `asympOutageCC` and `asympOutageTypeI`:
$P_{\mathrm{out},\infty}^{\mathrm{CC}} =
P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}} / \Gamma(L + 1)$. -/
theorem asympOutageCC_eq_asympOutageTypeI_div_Gamma (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) (R rho : ℝ) :
    net.asympOutageCC θ L R rho = net.asympOutageTypeI θ L R rho / Real.Gamma ((L : ℝ) + 1) := by
  rw [asympOutageCC_def, asympOutageTypeI_def, div_mul_eq_mul_div]

/-- For a single round ($L = 1$), `asympOutageCC` and `asympOutageTypeI` coincide. -/
theorem asympOutageCC_one_eq_asympOutageTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (R rho : ℝ) :
    net.asympOutageCC θ 1 R rho = net.asympOutageTypeI θ 1 R rho := by
  rw [asympOutageCC_eq_asympOutageTypeI_div_Gamma, Nat.cast_one,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one]

/-- The $L$-round asymptotic Type-I HARQ outage probability is the $L$-th power of the
single-round asymptotic HARQ-CC (or Type-I) outage probability. -/
theorem asympOutageTypeI_eq_asympOutageCC_one_pow (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) (R rho : ℝ) :
    net.asympOutageTypeI θ L R rho = (net.asympOutageCC θ 1 R rho) ^ L := by
  rw [asympOutageCC_one_eq_asympOutageTypeI, asympOutageTypeI_def, asympOutageTypeI_def,
    Nat.cast_one, neg_one_mul, pow_one, mul_pow, ← Real.exp_nat_mul]
  congr 2
  ring

/-- For positive target rate $R > 0$ and average SNR $\rho > 0$, `asympOutageCC` is strictly
positive. -/
theorem asympOutageCC_pos (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    0 < net.asympOutageCC θ L R rho := by
  rw [asympOutageCC_eq_asympOutageTypeI_div_Gamma]
  exact div_pos (net.asympOutageTypeI_pos θ L hR hrho) (Real.Gamma_pos_of_pos (by positivity))

/-- Pointwise upper bound on the $i$-th term of `totalGainCDFTerm` for $L \ge 1$ and $x \ge 0$:
$\mathrm{totalGainCDFTerm}(i) \le
\frac{\xi^i}{i!} \frac{(x / \Psi_{gNLoS})^{L+i}}{\Gamma(L + 1)}$. -/
theorem totalGainCDFTerm_le (net : MultiRISNetwork K) (θ : net.PhaseShift) {L : ℕ} (hL : 0 < L)
    {x : ℝ} (hx : 0 ≤ x) (i : ℕ) :
    net.totalGainCDFTerm θ L x i ≤
      ((net.xiParam θ L) ^ i / (i.factorial : ℝ)) *
        ((x / net.psiGNLoS) ^ (L + i) / Real.Gamma ((L : ℝ) + 1)) := by
  rw [totalGainCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
  have hy : 0 ≤ x / net.psiGNLoS := div_nonneg hx net.psiGNLoS_pos.le
  have hLi : 0 < (L : ℝ) + (i : ℝ) := by positivity
  have hreg := Real.regularizedGamma_le_rpow_div_Gamma_add_one hLi hy
  have hpow : (x / net.psiGNLoS) ^ ((L : ℝ) + (i : ℝ)) = (x / net.psiGNLoS) ^ (L + i) := by
    rw [← Nat.cast_add, Real.rpow_natCast]
  have hGamma_le : Real.Gamma ((L : ℝ) + 1) ≤ Real.Gamma ((L : ℝ) + (i : ℝ) + 1) := by
    rw [← Nat.cast_add, Real.Gamma_nat_eq_factorial L, Real.Gamma_nat_eq_factorial (L + i)]
    exact Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_right L i))
  have hGamma_pos : 0 < Real.Gamma ((L : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (pow_nonneg (net.xiParam_nonneg θ L) i) (Nat.cast_nonneg _))
  calc
    TauCeti.regularizedGamma ((L : ℝ) + (i : ℝ)) (x / net.psiGNLoS)
      ≤ (x / net.psiGNLoS) ^ ((L : ℝ) + (i : ℝ)) / Real.Gamma ((L : ℝ) + (i : ℝ) + 1) := hreg
    _ = (x / net.psiGNLoS) ^ (L + i) / Real.Gamma ((L : ℝ) + (i : ℝ) + 1) := by rw [hpow]
    _ ≤ (x / net.psiGNLoS) ^ (L + i) / Real.Gamma ((L : ℝ) + 1) :=
        div_le_div_of_nonneg_left (pow_nonneg hy _) hGamma_pos hGamma_le

/-- Non-asymptotic two-sided error bound on `totalGainCDF` around its leading polynomial term
$\frac{e^{-\xi}}{\Gamma(L + 1)} (x / \Psi_{gNLoS})^L$ for $L \ge 1$ and $x \ge 0$. -/
theorem abs_totalGainCDF_sub_leading_le (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {x : ℝ} (hx : 0 ≤ x) :
    |net.totalGainCDF θ L x -
        (Real.exp (-net.xiParam θ L) / Real.Gamma ((L : ℝ) + 1)) * (x / net.psiGNLoS) ^ L| ≤
      (Real.exp (-net.xiParam θ L) / Real.Gamma ((L : ℝ) + 1)) *
        (1 + net.xiParam θ L * Real.exp (net.xiParam θ L * (x / net.psiGNLoS))) *
        (x / net.psiGNLoS) ^ (L + 1) := by
  have hξ : 0 ≤ net.xiParam θ L := net.xiParam_nonneg θ L
  have hy : 0 ≤ x / net.psiGNLoS := div_nonneg hx net.psiGNLoS_pos.le
  have hL_pos : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  have hGamma_pos : 0 < Real.Gamma ((L : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hsum := net.summable_totalGainCDFTerm θ hL x
  have hsplit : ∑' i : ℕ, net.totalGainCDFTerm θ L x i =
      net.totalGainCDFTerm θ L x 0 + ∑' i : ℕ, net.totalGainCDFTerm θ L x (i + 1) :=
    hsum.tsum_eq_zero_add
  have hterm0 :
      net.totalGainCDFTerm θ L x 0 = TauCeti.regularizedGamma (L : ℝ) (x / net.psiGNLoS) := by
    simp [totalGainCDFTerm_def, ← TauCeti.regularizedGamma_eq_div]
  have htail_nonneg : 0 ≤ ∑' i : ℕ, net.totalGainCDFTerm θ L x (i + 1) :=
    tsum_nonneg fun i ↦ net.totalGainCDFTerm_nonneg θ L x (i + 1)
  have hreg_low :
      (x / net.psiGNLoS) ^ L / Real.Gamma ((L : ℝ) + 1) -
          (x / net.psiGNLoS) ^ (L + 1) / Real.Gamma ((L : ℝ) + 1) ≤
        TauCeti.regularizedGamma (L : ℝ) (x / net.psiGNLoS) := by
    have h1 := Real.rpow_div_Gamma_add_one_sub_regularizedGamma_le hL_pos hy
    have hpL : (x / net.psiGNLoS) ^ (L : ℝ) = (x / net.psiGNLoS) ^ L := Real.rpow_natCast _ L
    have hpL1 : (x / net.psiGNLoS) ^ ((L : ℝ) + 1) = (x / net.psiGNLoS) ^ (L + 1) := by
      rw [← Nat.cast_succ, Real.rpow_natCast]
    rw [hpL, hpL1] at h1
    linarith
  have htail_term_le : ∀ i : ℕ, net.totalGainCDFTerm θ L x (i + 1) ≤
      ((x / net.psiGNLoS) ^ (L + 1) / Real.Gamma ((L : ℝ) + 1)) * net.xiParam θ L *
        ((net.xiParam θ L * (x / net.psiGNLoS)) ^ i / (i.factorial : ℝ)) := fun i ↦ by
    have hle := net.totalGainCDFTerm_le θ hL hx (i + 1)
    have hfac : (i.factorial : ℝ) ≤ ((i + 1).factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le (Nat.le_succ i))
    have hfac_pos : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
    have h1 :
        ((net.xiParam θ L) ^ (i + 1) / ((i + 1).factorial : ℝ)) *
            ((x / net.psiGNLoS) ^ (L + (i + 1)) / Real.Gamma ((L : ℝ) + 1)) ≤
          ((net.xiParam θ L) ^ (i + 1) / (i.factorial : ℝ)) *
            ((x / net.psiGNLoS) ^ (L + (i + 1)) / Real.Gamma ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (pow_nonneg hξ _) hfac_pos hfac)
        (div_nonneg (pow_nonneg hy _) hGamma_pos.le)
    have h2 :
        ((net.xiParam θ L) ^ (i + 1) / (i.factorial : ℝ)) *
            ((x / net.psiGNLoS) ^ (L + (i + 1)) / Real.Gamma ((L : ℝ) + 1)) =
          ((x / net.psiGNLoS) ^ (L + 1) / Real.Gamma ((L : ℝ) + 1)) * net.xiParam θ L *
            ((net.xiParam θ L * (x / net.psiGNLoS)) ^ i / (i.factorial : ℝ)) := by
      rw [show L + (i + 1) = (L + 1) + i by omega, pow_add _ (L + 1) i,
        pow_succ' (net.xiParam θ L) i, mul_pow]
      ring
    exact hle.trans (h1.trans_eq h2)
  have htail_le : ∑' i : ℕ, net.totalGainCDFTerm θ L x (i + 1) ≤
      ((x / net.psiGNLoS) ^ (L + 1) / Real.Gamma ((L : ℝ) + 1)) * net.xiParam θ L *
        Real.exp (net.xiParam θ L * (x / net.psiGNLoS)) := by
    let z := net.xiParam θ L * (x / net.psiGNLoS)
    have hsum_exp : Summable (fun i : ℕ ↦ z ^ i / (i.factorial : ℝ)) :=
      Real.summable_pow_div_factorial z
    have htsum_exp : (∑' i : ℕ, z ^ i / (i.factorial : ℝ)) = Real.exp z := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp z).tsum_eq
    calc
      ∑' i : ℕ, net.totalGainCDFTerm θ L x (i + 1)
        ≤ ∑' i : ℕ, ((x / net.psiGNLoS) ^ (L + 1) / Real.Gamma ((L : ℝ) + 1)) *
            net.xiParam θ L * (z ^ i / (i.factorial : ℝ)) :=
          ((hsum.comp_injective (add_left_injective 1)).tsum_le_tsum htail_term_le
            (hsum_exp.mul_left _))
      _ = ((x / net.psiGNLoS) ^ (L + 1) / Real.Gamma ((L : ℝ) + 1)) * net.xiParam θ L *
            Real.exp z := by rw [tsum_mul_left, htsum_exp]
  have hreg_high : TauCeti.regularizedGamma (L : ℝ) (x / net.psiGNLoS) ≤
      (x / net.psiGNLoS) ^ L / Real.Gamma ((L : ℝ) + 1) := by
    simpa [Real.rpow_natCast] using Real.regularizedGamma_le_rpow_div_Gamma_add_one hL_pos hy
  rw [totalGainCDF_def, hsplit, hterm0, abs_le]
  set ξ := net.xiParam θ L
  set y := x / net.psiGNLoS
  have hexp_pos : 0 < Real.exp (-ξ) := Real.exp_pos _
  constructor
  · have hlow_sum : y ^ L / Real.Gamma ((L : ℝ) + 1) - y ^ (L + 1) / Real.Gamma ((L : ℝ) + 1) ≤
        TauCeti.regularizedGamma (L : ℝ) y + ∑' i : ℕ, net.totalGainCDFTerm θ L x (i + 1) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlow_sum hexp_pos.le
    have hfac_nonneg : 0 ≤ (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) *
        (ξ * Real.exp (ξ * y)) * y ^ (L + 1) := by positivity
    calc
      -((Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * (1 + ξ * Real.exp (ξ * y)) * y ^ (L + 1))
        = -((Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ (L + 1)) -
            (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * (ξ * Real.exp (ξ * y)) * y ^ (L + 1) := by
          ring
      _ ≤ -((Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ (L + 1)) := by linarith
      _ = Real.exp (-ξ) *
            (y ^ L / Real.Gamma ((L : ℝ) + 1) - y ^ (L + 1) / Real.Gamma ((L : ℝ) + 1)) -
          (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ L := by ring
      _ ≤ Real.exp (-ξ) *
            (TauCeti.regularizedGamma (L : ℝ) y + ∑' i : ℕ, net.totalGainCDFTerm θ L x (i + 1)) -
          (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ L := sub_le_sub_right hmul _
  · have hmul := mul_le_mul_of_nonneg_left (add_le_add hreg_high htail_le) hexp_pos.le
    have hfac_nonneg :
        0 ≤ (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ (L + 1) := by positivity
    calc
      Real.exp (-ξ) *
          (TauCeti.regularizedGamma (L : ℝ) y + ∑' i : ℕ, net.totalGainCDFTerm θ L x (i + 1)) -
        (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ L
        ≤ Real.exp (-ξ) *
            (y ^ L / Real.Gamma ((L : ℝ) + 1) +
              (y ^ (L + 1) / Real.Gamma ((L : ℝ) + 1)) * ξ * Real.exp (ξ * y)) -
          (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ L := sub_le_sub_right hmul _
      _ = (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * (ξ * Real.exp (ξ * y)) * y ^ (L + 1) := by
          ring
      _ ≤ (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) *
            (1 + ξ * Real.exp (ξ * y)) * y ^ (L + 1) := by
          have : (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) *
              (1 + ξ * Real.exp (ξ * y)) * y ^ (L + 1) =
            (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * y ^ (L + 1) +
              (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * (ξ * Real.exp (ξ * y)) *
                y ^ (L + 1) := by ring
          linarith

/-- Helper lemma rewriting $\rho^{-k} = (\rho^{-1})^k$ for $\rho \ge 0$ and $k \in \mathbb{N}$. -/
private theorem rpow_neg_natCast {rho : ℝ} (hrho : 0 ≤ rho) (k : ℕ) :
    rho ^ (-(k : ℝ)) = (rho⁻¹) ^ k := by
  rw [Real.rpow_neg hrho, Real.rpow_natCast, inv_pow]

/-- Factorization of $(\psi / \Psi_{gNLoS})^L$ into
$((2^R - 1) / \Psi_{gNLoS})^L (\rho^{-1})^L$. -/
private theorem outageThreshold_div_psiGNLoS_pow (net : MultiRISNetwork K) (L : ℕ) (R rho : ℝ) :
    (outageThreshold R rho / net.psiGNLoS) ^ L =
      (((2 : ℝ) ^ R - 1) / net.psiGNLoS) ^ L * (rho⁻¹) ^ L := by
  rw [outageThreshold_def, div_div, mul_comm rho, ← div_div, div_eq_mul_inv _ rho, mul_pow]

/-- Sharp high-SNR remainder bound for HARQ-CC:
$P_{\mathrm{out}}^{\mathrm{CC}} - P_{\mathrm{out},\infty}^{\mathrm{CC}} =
\mathcal{O}(\rho^{-(L + 1)})$ as $\rho \to \infty$ for $L \ge 1$ and $R > 0$. -/
theorem asympOutageCC_sub_isBigO_add_one (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    (fun rho : ℝ ↦ net.outageProbCC θ L R rho - net.asympOutageCC θ L R rho) =O[Filter.atTop]
      (fun rho : ℝ ↦ rho ^ (-((L + 1 : ℕ) : ℝ))) := by
  let a := ((2 : ℝ) ^ R - 1) / net.psiGNLoS
  let ξ := net.xiParam θ L
  let C := (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * (1 + ξ * Real.exp (ξ * a)) * a ^ (L + 1)
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with rho hrho
  have hrho_pos : 0 < rho := lt_of_lt_of_le one_pos hrho
  have hx : 0 ≤ outageThreshold R rho := (outageThreshold_pos hR hrho_pos).le
  have hy_eq : outageThreshold R rho / net.psiGNLoS = a * rho⁻¹ := by
    rw [outageThreshold_def]
    dsimp only [a]
    ring
  have ha_pos : 0 < a :=
    div_pos (sub_pos.mpr (by simpa using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR)) net.psiGNLoS_pos
  have hy_le : outageThreshold R rho / net.psiGNLoS ≤ a := by
    rw [hy_eq]
    exact mul_le_of_le_one_right ha_pos.le (inv_le_one_of_one_le₀ hrho)
  have hlead : (Real.exp (-net.xiParam θ L) / Real.Gamma ((L : ℝ) + 1)) *
      (outageThreshold R rho / net.psiGNLoS) ^ L = net.asympOutageCC θ L R rho := by
    rw [asympOutageCC_def, xiParam_def]
    ring_nf
  have habs := net.abs_totalGainCDF_sub_leading_le θ hL hx
  rw [outageProbCC_def, ← hlead, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hrho_pos.le _), rpow_neg_natCast hrho_pos.le (L + 1)]
  have hξ_nonneg : 0 ≤ ξ := net.xiParam_nonneg θ L
  have hexp_le :
      1 + ξ * Real.exp (ξ * (outageThreshold R rho / net.psiGNLoS)) ≤ 1 + ξ * Real.exp (ξ * a) := by
    have := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_le hξ_nonneg)) hξ_nonneg
    linarith
  have hcoeff_nonneg : 0 ≤ Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1) :=
    div_nonneg (Real.exp_pos _).le (Real.Gamma_pos_of_pos (by positivity : 0 < (L : ℝ) + 1)).le
  have hpow_nonneg : 0 ≤ (outageThreshold R rho / net.psiGNLoS) ^ (L + 1) :=
    pow_nonneg (div_nonneg hx net.psiGNLoS_pos.le) (L + 1)
  calc
    |net.totalGainCDF θ L (outageThreshold R rho) -
        (Real.exp (-net.xiParam θ L) / Real.Gamma ((L : ℝ) + 1)) *
          (outageThreshold R rho / net.psiGNLoS) ^ L|
      ≤ (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) *
          (1 + ξ * Real.exp (ξ * (outageThreshold R rho / net.psiGNLoS))) *
          (outageThreshold R rho / net.psiGNLoS) ^ (L + 1) := habs
    _ ≤ (Real.exp (-ξ) / Real.Gamma ((L : ℝ) + 1)) * (1 + ξ * Real.exp (ξ * a)) *
          (outageThreshold R rho / net.psiGNLoS) ^ (L + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hcoeff_nonneg) hpow_nonneg
    _ = C * (rho⁻¹) ^ (L + 1) := by
        rw [hy_eq, mul_pow]
        dsimp [C]
        ring

/-- For any $L \in \mathbb{N}$, $\rho^{-(L + 1)} = o(\rho^{-L})$ as $\rho \to \infty$. -/
private theorem isLittleO_rpow_neg_add_one (L : ℕ) :
    (fun rho : ℝ ↦ rho ^ (-((L + 1 : ℕ) : ℝ))) =o[Filter.atTop]
      (fun rho : ℝ ↦ rho ^ (-(L : ℝ))) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · refine tendsto_inv_atTop_zero.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with rho hrho
    rw [rpow_neg_natCast hrho.le (L + 1), rpow_neg_natCast hrho.le L, pow_succ']
    exact (mul_div_cancel_right₀ (rho⁻¹) (pow_ne_zero L (inv_ne_zero hrho.ne'))).symm
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with rho hrho hzero
    exact absurd hzero (Real.rpow_pos_of_pos hrho _).ne'

/-- Small-$o$ high-SNR remainder bound for HARQ-CC:
$P_{\mathrm{out}}^{\mathrm{CC}} - P_{\mathrm{out},\infty}^{\mathrm{CC}} = o(\rho^{-L})$ as
$\rho \to \infty$ for $L \ge 1$ and $R > 0$. -/
theorem asympOutageCC_sub_isLittleO (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    (fun rho : ℝ ↦ net.outageProbCC θ L R rho - net.asympOutageCC θ L R rho) =o[Filter.atTop]
      (fun rho : ℝ ↦ rho ^ (-(L : ℝ))) :=
  (net.asympOutageCC_sub_isBigO_add_one θ hL hR).trans_isLittleO (isLittleO_rpow_neg_add_one L)

/-- Big-$\mathcal{O}$ high-SNR remainder bound for HARQ-CC:
$P_{\mathrm{out}}^{\mathrm{CC}} - P_{\mathrm{out},\infty}^{\mathrm{CC}} = \mathcal{O}(\rho^{-L})$
as $\rho \to \infty$ for $L \ge 1$ and $R > 0$. -/
theorem asympOutageCC_sub_isBigO (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    (fun rho : ℝ ↦ net.outageProbCC θ L R rho - net.asympOutageCC θ L R rho) =O[Filter.atTop]
      (fun rho : ℝ ↦ rho ^ (-(L : ℝ))) :=
  (net.asympOutageCC_sub_isLittleO θ hL hR).isBigO

/-- High-SNR asymptotic equivalence of the exact and asymptotic HARQ-CC outage probabilities:
$P_{\mathrm{out}}^{\mathrm{CC}} / P_{\mathrm{out},\infty}^{\mathrm{CC}} \to 1$ as $\rho \to \infty$
for $L \ge 1$ and $R > 0$. -/
theorem tendsto_outageProbCC_div_asympOutageCC (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto (fun rho : ℝ ↦ net.outageProbCC θ L R rho / net.asympOutageCC θ L R rho)
      Filter.atTop (𝓝 1) := by
  let c := (Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) /
    Real.Gamma ((L : ℝ) + 1)) * (((2 : ℝ) ^ R - 1) / net.psiGNLoS) ^ L
  have hc_pos : 0 < c := by
    dsimp [c]
    refine mul_pos (div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (sub_pos.mpr ?_) net.psiGNLoS_pos) L)
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR
  have ho :
      (fun rho : ℝ ↦ net.outageProbCC θ L R rho - net.asympOutageCC θ L R rho) =o[Filter.atTop]
        (fun rho : ℝ ↦ net.asympOutageCC θ L R rho) := by
    refine (net.asympOutageCC_sub_isLittleO θ hL hR).trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound c⁻¹ ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with rho hrho
    have heq : net.asympOutageCC θ L R rho = c * rho ^ (-(L : ℝ)) := by
      rw [asympOutageCC_def, net.outageThreshold_div_psiGNLoS_pow,
        rpow_neg_natCast hrho.le L, ← mul_assoc]
    rw [heq, Real.norm_of_nonneg (Real.rpow_nonneg hrho.le _),
      Real.norm_of_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hrho.le _)),
      inv_mul_cancel_left₀ hc_pos.ne']
  have hadd := ho.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with rho hrho
  rw [sub_div, div_self (net.asympOutageCC_pos θ L hR hrho).ne', sub_add_cancel]

/-- Elementary Lipschitz bound for powers on $[0, B]$:
$|u^L - v^L| \le L B^{L - 1} |u - v|$ for $0 \le u \le B$ and $0 \le v \le B$. -/
private theorem abs_pow_sub_pow_le {u v B : ℝ} (hu0 : 0 ≤ u) (huB : u ≤ B) (hv0 : 0 ≤ v)
    (hvB : v ≤ B) (L : ℕ) :
    |u ^ L - v ^ L| ≤ (L : ℝ) * B ^ (L - 1) * |u - v| := by
  have hB : 0 ≤ B := hu0.trans huB
  induction L with
  | zero => simp
  | succ L ih =>
    rcases eq_or_ne L 0 with rfl | hL
    · simp
    · have hsplit : u ^ (L + 1) - v ^ (L + 1) = (u - v) * u ^ L + v * (u ^ L - v ^ L) := by ring
      have hpow_u : u ^ L ≤ B ^ L := pow_le_pow_left₀ hu0 huB L
      have hB_pow : B * B ^ (L - 1) = B ^ L := by
        rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hL)]
      calc
        |u ^ (L + 1) - v ^ (L + 1)|
          = |(u - v) * u ^ L + v * (u ^ L - v ^ L)| := by rw [hsplit]
        _ ≤ |(u - v) * u ^ L| + |v * (u ^ L - v ^ L)| := abs_add_le _ _
        _ = |u - v| * u ^ L + v * |u ^ L - v ^ L| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hu0 L), abs_of_nonneg hv0]
        _ ≤ |u - v| * B ^ L + B * ((L : ℝ) * B ^ (L - 1) * |u - v|) := by gcongr
        _ = ((L + 1 : ℕ) : ℝ) * B ^ L * |u - v| := by
            push_cast
            calc
              |u - v| * B ^ L + B * ((L : ℝ) * B ^ (L - 1) * |u - v|)
                = |u - v| * B ^ L + (L : ℝ) * (B * B ^ (L - 1)) * |u - v| := by ring
              _ = |u - v| * B ^ L + (L : ℝ) * B ^ L * |u - v| := by rw [hB_pow]
              _ = ((L : ℝ) + 1) * B ^ L * |u - v| := by ring

/-- Sharp high-SNR remainder bound for Type-I HARQ:
$P_{\mathrm{out}}^{\mathrm{Type\text{-}I}} - P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}} =
\mathcal{O}(\rho^{-(L + 1)})$ as $\rho \to \infty$ for $R > 0$. -/
theorem asympOutageTypeI_sub_isBigO_add_one (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) {R : ℝ} (hR : 0 < R) :
    (fun rho : ℝ ↦ net.outageProbTypeI θ L R rho - net.asympOutageTypeI θ L R rho) =O[Filter.atTop]
      (fun rho : ℝ ↦ rho ^ (-((L + 1 : ℕ) : ℝ))) := by
  rcases eq_or_ne L 0 with rfl | hL_ne
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with rho _
    simp [outageProbTypeI_def, asympOutageTypeI_def]
  · obtain ⟨C₁, hC₁⟩ := (net.asympOutageCC_sub_isBigO_add_one θ Nat.one_pos hR).bound
    let a := ((2 : ℝ) ^ R - 1) / net.psiGNLoS
    let ξ₁ := net.xiParam θ 1
    let M := a + (1 + ξ₁ * Real.exp (ξ₁ * a)) * a ^ 2
    refine Asymptotics.IsBigO.of_bound ((L : ℝ) * M ^ (L - 1) * max C₁ 0) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ), hC₁] with rho hrho hbound₁
    have hrho_pos : 0 < rho := lt_of_lt_of_le one_pos hrho
    have hx : 0 ≤ outageThreshold R rho := (outageThreshold_pos hR hrho_pos).le
    have ha_pos : 0 < a :=
      div_pos (sub_pos.mpr (by simpa using
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR)) net.psiGNLoS_pos
    have hξ₁ : 0 ≤ ξ₁ := net.xiParam_nonneg θ 1
    have hM_nonneg : 0 ≤ M := by
      dsimp [M]
      positivity
    have hu_eq : net.outageProbTypeI θ L R rho = (net.outageProbCC θ 1 R rho) ^ L := by
      rw [outageProbTypeI_def, outageProbCC_def, totalGainCDF_one_eq_channelGainCDF]
    have hv_eq : net.asympOutageTypeI θ L R rho = (net.asympOutageCC θ 1 R rho) ^ L :=
      net.asympOutageTypeI_eq_asympOutageCC_one_pow θ L R rho
    have hu_nonneg : 0 ≤ net.outageProbCC θ 1 R rho := by
      rw [outageProbCC_def]
      exact net.totalGainCDF_nonneg θ 1 _
    have hv_nonneg : 0 ≤ net.asympOutageCC θ 1 R rho := (net.asympOutageCC_pos θ 1 hR hrho_pos).le
    have hy_eq : outageThreshold R rho / net.psiGNLoS = a * rho⁻¹ := by
      rw [outageThreshold_def]
      dsimp only [a]
      ring
    have hy_le : outageThreshold R rho / net.psiGNLoS ≤ a := by
      rw [hy_eq]
      exact mul_le_of_le_one_right ha_pos.le (inv_le_one_of_one_le₀ hrho)
    have hvy : net.asympOutageCC θ 1 R rho ≤ a * rho⁻¹ := by
      rw [asympOutageCC_def, Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two,
        div_one, pow_one, hy_eq]
      refine mul_le_of_le_one_left (mul_nonneg ha_pos.le (inv_nonneg.mpr hrho_pos.le)) ?_
      rw [Real.exp_le_one_iff]
      have := div_nonneg (net.psiGLoS_nonneg θ) net.psiGNLoS_pos.le
      linarith
    have hv_le : net.asympOutageCC θ 1 R rho ≤ M * rho⁻¹ := by
      have h2 : a ≤ M := by
        dsimp [M]
        have : 0 ≤ (1 + ξ₁ * Real.exp (ξ₁ * a)) * a ^ 2 := by positivity
        linarith
      exact hvy.trans (mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hrho_pos.le))
    have hu_le : net.outageProbCC θ 1 R rho ≤ M * rho⁻¹ := by
      have habs₁ := net.abs_totalGainCDF_sub_leading_le θ Nat.one_pos hx
      have hlead₁ :
          (Real.exp (-net.xiParam θ 1) / Real.Gamma (((1 : ℕ) : ℝ) + 1)) *
            (outageThreshold R rho / net.psiGNLoS) ^ 1 = net.asympOutageCC θ 1 R rho := by
        rw [asympOutageCC_def, xiParam_def]
        ring_nf
      rw [outageProbCC_def]
      have hup := (abs_le.mp habs₁).2
      rw [hlead₁] at hup
      have hexp_le : Real.exp (-ξ₁) / Real.Gamma (((1 : ℕ) : ℝ) + 1) ≤ 1 := by
        rw [Nat.cast_one, show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one,
          Real.exp_le_one_iff]
        linarith
      have hrem :
          (Real.exp (-ξ₁) / Real.Gamma (((1 : ℕ) : ℝ) + 1)) *
            (1 + ξ₁ * Real.exp (ξ₁ * (outageThreshold R rho / net.psiGNLoS))) *
            (outageThreshold R rho / net.psiGNLoS) ^ (1 + 1) ≤
          (1 + ξ₁ * Real.exp (ξ₁ * a)) * a ^ 2 * rho⁻¹ := by
        have h1' :
            1 + ξ₁ * Real.exp (ξ₁ * (outageThreshold R rho / net.psiGNLoS)) ≤
              1 + ξ₁ * Real.exp (ξ₁ * a) := by
          have := mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_le hξ₁)) hξ₁
          linarith
        have h2' : (outageThreshold R rho / net.psiGNLoS) ^ (1 + 1) ≤ a ^ 2 * rho⁻¹ := by
          change (outageThreshold R rho / net.psiGNLoS) ^ 2 ≤ a ^ 2 * rho⁻¹
          rw [hy_eq, mul_pow, sq (rho⁻¹)]
          have hinv : rho⁻¹ * rho⁻¹ ≤ rho⁻¹ :=
            mul_le_of_le_one_right (inv_nonneg.mpr hrho_pos.le) (inv_le_one_of_one_le₀ hrho)
          nlinarith
        have hcoeff_le :
            (Real.exp (-ξ₁) / Real.Gamma (((1 : ℕ) : ℝ) + 1)) *
                (1 + ξ₁ * Real.exp (ξ₁ * (outageThreshold R rho / net.psiGNLoS))) ≤
              1 * (1 + ξ₁ * Real.exp (ξ₁ * a)) :=
          mul_le_mul hexp_le h1' (by positivity) zero_le_one
        have hy_pow_nonneg : 0 ≤ (outageThreshold R rho / net.psiGNLoS) ^ (1 + 1) :=
          pow_nonneg (div_nonneg hx net.psiGNLoS_pos.le) (1 + 1)
        calc
          (Real.exp (-ξ₁) / Real.Gamma (((1 : ℕ) : ℝ) + 1)) *
              (1 + ξ₁ * Real.exp (ξ₁ * (outageThreshold R rho / net.psiGNLoS))) *
              (outageThreshold R rho / net.psiGNLoS) ^ (1 + 1)
            ≤ 1 * (1 + ξ₁ * Real.exp (ξ₁ * a)) * (a ^ 2 * rho⁻¹) :=
              mul_le_mul hcoeff_le h2' hy_pow_nonneg (by positivity)
          _ = (1 + ξ₁ * Real.exp (ξ₁ * a)) * a ^ 2 * rho⁻¹ := by ring
      have hM_eq : M * rho⁻¹ = a * rho⁻¹ + (1 + ξ₁ * Real.exp (ξ₁ * a)) * a ^ 2 * rho⁻¹ := by
        dsimp [M]
        ring
      change net.totalGainCDF θ 1 (outageThreshold R rho) - net.asympOutageCC θ 1 R rho ≤
        (Real.exp (-ξ₁) / Real.Gamma (((1 : ℕ) : ℝ) + 1)) *
          (1 + ξ₁ * Real.exp (ξ₁ * (outageThreshold R rho / net.psiGNLoS))) *
          (outageThreshold R rho / net.psiGNLoS) ^ (1 + 1) at hup
      linarith
    rw [hu_eq, hv_eq, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hrho_pos.le _), rpow_neg_natCast hrho_pos.le (L + 1)]
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hrho_pos.le _), rpow_neg_natCast hrho_pos.le 2] at hbound₁
    have hbound₁' : |net.outageProbCC θ 1 R rho - net.asympOutageCC θ 1 R rho| ≤
        max C₁ 0 * (rho⁻¹) ^ 2 :=
      hbound₁.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (pow_nonneg (by positivity) 2))
    have hpow_comb : (rho⁻¹) ^ (L - 1) * (rho⁻¹) ^ 2 = (rho⁻¹) ^ (L + 1) := by
      rw [← pow_add, show L - 1 + 2 = L + 1 by omega]
    calc
      |(net.outageProbCC θ 1 R rho) ^ L - (net.asympOutageCC θ 1 R rho) ^ L|
        ≤ (L : ℝ) * (M * rho⁻¹) ^ (L - 1) *
            |net.outageProbCC θ 1 R rho - net.asympOutageCC θ 1 R rho| :=
          abs_pow_sub_pow_le hu_nonneg hu_le hv_nonneg hv_le L
      _ ≤ (L : ℝ) * (M * rho⁻¹) ^ (L - 1) * (max C₁ 0 * (rho⁻¹) ^ 2) :=
          mul_le_mul_of_nonneg_left hbound₁' (by positivity)
      _ = (L : ℝ) * M ^ (L - 1) * max C₁ 0 * ((rho⁻¹) ^ (L - 1) * (rho⁻¹) ^ 2) := by
          rw [mul_pow]
          ring
      _ = (L : ℝ) * M ^ (L - 1) * max C₁ 0 * (rho⁻¹) ^ (L + 1) := by rw [hpow_comb]

/-- Small-$o$ high-SNR remainder bound for Type-I HARQ:
$P_{\mathrm{out}}^{\mathrm{Type\text{-}I}} - P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}} =
o(\rho^{-L})$ as $\rho \to \infty$ for $R > 0$. -/
theorem asympOutageTypeI_sub_isLittleO (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) {R : ℝ} (hR : 0 < R) :
    (fun rho : ℝ ↦ net.outageProbTypeI θ L R rho - net.asympOutageTypeI θ L R rho) =o[Filter.atTop]
      (fun rho : ℝ ↦ rho ^ (-(L : ℝ))) :=
  (net.asympOutageTypeI_sub_isBigO_add_one θ L hR).trans_isLittleO (isLittleO_rpow_neg_add_one L)

/-- Big-$\mathcal{O}$ high-SNR remainder bound for Type-I HARQ:
$P_{\mathrm{out}}^{\mathrm{Type\text{-}I}} - P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}} =
\mathcal{O}(\rho^{-L})$ as $\rho \to \infty$ for $R > 0$. -/
theorem asympOutageTypeI_sub_isBigO (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) {R : ℝ} (hR : 0 < R) :
    (fun rho : ℝ ↦ net.outageProbTypeI θ L R rho - net.asympOutageTypeI θ L R rho) =O[Filter.atTop]
      (fun rho : ℝ ↦ rho ^ (-(L : ℝ))) :=
  (net.asympOutageTypeI_sub_isLittleO θ L hR).isBigO

/-- High-SNR asymptotic equivalence of the exact and asymptotic Type-I HARQ outage probabilities:
$P_{\mathrm{out}}^{\mathrm{Type\text{-}I}} / P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}} \to 1$
as $\rho \to \infty$ for $R > 0$. -/
theorem tendsto_outageProbTypeI_div_asympOutageTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto
      (fun rho : ℝ ↦ net.outageProbTypeI θ L R rho / net.asympOutageTypeI θ L R rho)
      Filter.atTop (𝓝 1) := by
  have h1 := (net.tendsto_outageProbCC_div_asympOutageCC θ Nat.one_pos hR).pow L
  rw [one_pow] at h1
  refine h1.congr fun rho ↦ ?_
  rw [outageProbTypeI_def, asympOutageTypeI_eq_asympOutageCC_one_pow,
    ← totalGainCDF_one_eq_channelGainCDF, ← outageProbCC_def, div_pow]

/-! ### Phase-Shift Impact Factor, Modulation and Coding Gain, and Diversity Order -/

/-- Phase-shift, LoS, and NLoS impact factor
$\mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}}^{\mathrm{Type\text{-}I}} =
\mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}}^{\mathrm{CC}} =
e^{-L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}} \Psi_{gNLoS}^{-L}$. -/
def phaseShiftImpactFactor (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) : ℝ :=
  Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) * (net.psiGNLoS) ^ (-(L : ℝ))

/-- Defining formula for `phaseShiftImpactFactor`. -/
theorem phaseShiftImpactFactor_def (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) :
    net.phaseShiftImpactFactor θ L =
      Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) * (net.psiGNLoS) ^ (-(L : ℝ)) :=
  (rfl)

/-- Equivalent division form of `phaseShiftImpactFactor`:
$\mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}} =
e^{-L \Psi_{gLoS}(\boldsymbol{\theta}) / \Psi_{gNLoS}} / \Psi_{gNLoS}^L$. -/
theorem phaseShiftImpactFactor_eq_div (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) :
    net.phaseShiftImpactFactor θ L =
      Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) / (net.psiGNLoS) ^ L := by
  rw [phaseShiftImpactFactor_def, Real.rpow_neg net.psiGNLoS_pos.le, Real.rpow_natCast,
    ← div_eq_mul_inv]

/-- The impact factor `phaseShiftImpactFactor` is always strictly positive. -/
theorem phaseShiftImpactFactor_pos (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ) :
    0 < net.phaseShiftImpactFactor θ L :=
  mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos net.psiGNLoS_pos _)

end MultiRISNetwork

/-- Modulation and coding gain $\mathcal{C}^{\mathrm{Type\text{-}I}}(R) = (2^R - 1)^{-1}$ of the
Type-I HARQ scheme. -/
def codingGainTypeI (R : ℝ) : ℝ := ((2 : ℝ) ^ R - 1)⁻¹

/-- Defining formula for `codingGainTypeI`. -/
@[simp, grind =]
theorem codingGainTypeI_def (R : ℝ) : codingGainTypeI R = ((2 : ℝ) ^ R - 1)⁻¹ :=
  (rfl)

/-- For positive target rate $R > 0$, `codingGainTypeI R` is strictly positive. -/
theorem codingGainTypeI_pos {R : ℝ} (hR : 0 < R) : 0 < codingGainTypeI R := by
  rw [codingGainTypeI_def, inv_pos, sub_pos]
  simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR

/-- Modulation and coding gain $\mathcal{C}^{\mathrm{CC}}(R) = (\Gamma(L + 1))^{1/L} (2^R - 1)^{-1}$
of the HARQ-CC scheme after $L$ rounds. -/
def codingGainCC (L : ℕ) (R : ℝ) : ℝ :=
  (Real.Gamma ((L : ℝ) + 1)) ^ (1 / (L : ℝ)) * ((2 : ℝ) ^ R - 1)⁻¹

/-- Defining formula for `codingGainCC`. -/
@[simp, grind =]
theorem codingGainCC_def (L : ℕ) (R : ℝ) :
    codingGainCC L R = (Real.Gamma ((L : ℝ) + 1)) ^ (1 / (L : ℝ)) * ((2 : ℝ) ^ R - 1)⁻¹ :=
  (rfl)

/-- For any $L \in \mathbb{N}$ and positive target rate $R > 0$, `codingGainCC L R` is strictly
positive. -/
theorem codingGainCC_pos (L : ℕ) {R : ℝ} (hR : 0 < R) : 0 < codingGainCC L R :=
  mul_pos (Real.rpow_pos_of_pos (Real.Gamma_pos_of_pos (by positivity)) _) (codingGainTypeI_pos hR)

/-- Diversity order $d^{\mathrm{Type\text{-}I}} = L$ of the Type-I HARQ scheme after $L$ rounds. -/
def diversityOrderTypeI (L : ℕ) : ℕ := L

/-- Defining formula for `diversityOrderTypeI`. -/
@[simp, grind =]
theorem diversityOrderTypeI_def (L : ℕ) : diversityOrderTypeI L = L :=
  (rfl)

/-- Diversity order $d^{\mathrm{CC}} = L$ of the HARQ-CC scheme after $L$ rounds. -/
def diversityOrderCC (L : ℕ) : ℕ := L

/-- Defining formula for `diversityOrderCC`. -/
@[simp, grind =]
theorem diversityOrderCC_def (L : ℕ) : diversityOrderCC L = L :=
  (rfl)

/-- Both Type-I HARQ and HARQ-CC achieve the same full diversity order
$d^{\mathrm{Type\text{-}I}} = d^{\mathrm{CC}} = L$, independent of the number of RISs $K$ and
reflecting elements $N_k$. -/
theorem diversityOrderTypeI_eq_diversityOrderCC (L : ℕ) :
    diversityOrderTypeI L = diversityOrderCC L :=
  (rfl)

/-- For $L \ge 2$ rounds and $R > 0$, the HARQ-CC modulation and coding gain strictly exceeds the
Type-I HARQ modulation and coding gain:
$\mathcal{C}^{\mathrm{Type\text{-}I}}(R) < \mathcal{C}^{\mathrm{CC}}(R)$. -/
theorem codingGainTypeI_lt_codingGainCC {L : ℕ} (hL : 2 ≤ L) {R : ℝ} (hR : 0 < R) :
    codingGainTypeI R < codingGainCC L R := by
  rw [codingGainCC_def, ← codingGainTypeI_def]
  have hGamma_gt : 1 < Real.Gamma ((L : ℝ) + 1) := by
    rw [Real.Gamma_nat_eq_factorial L]
    have hfac : 2 ≤ L.factorial := Nat.factorial_le hL
    exact_mod_cast (by omega : 1 < L.factorial)
  exact lt_mul_of_one_lt_left (codingGainTypeI_pos hR)
    (Real.one_lt_rpow hGamma_gt (by positivity : 0 < 1 / (L : ℝ)))

namespace MultiRISNetwork

variable {K : ℕ}

/-- Factorization of the leading asymptotic Type-I HARQ outage probability into the canonical
high-SNR form $P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}} =
\mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}}^{\mathrm{Type\text{-}I}}
(\mathcal{C}^{\mathrm{Type\text{-}I}}(R) \rho)^{-d^{\mathrm{Type\text{-}I}}}$ for $R > 0$ and
$\rho > 0$. -/
theorem asympOutageTypeI_eq_factorization (net : MultiRISNetwork K) (θ : net.PhaseShift) (L : ℕ)
    {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.asympOutageTypeI θ L R rho =
      net.phaseShiftImpactFactor θ L *
        (codingGainTypeI R * rho) ^ (-(diversityOrderTypeI L : ℝ)) := by
  have hpsi_pos : 0 < outageThreshold R rho := outageThreshold_pos hR hrho
  have hcg : codingGainTypeI R * rho = (outageThreshold R rho)⁻¹ := by
    rw [codingGainTypeI_def, outageThreshold_def, inv_div]
    ring
  rw [asympOutageTypeI_def, phaseShiftImpactFactor_eq_div, diversityOrderTypeI_def, hcg,
    rpow_neg_natCast (inv_nonneg.mpr hpsi_pos.le) L, inv_inv, div_pow]
  ring

/-- Factorization of the leading asymptotic HARQ-CC outage probability into the canonical high-SNR
form $P_{\mathrm{out},\infty}^{\mathrm{CC}} =
\mathcal{S}_{\mathrm{LoS},\mathrm{NLoS}}^{\mathrm{CC}}
(\mathcal{C}^{\mathrm{CC}}(R) \rho)^{-d^{\mathrm{CC}}}$ for $L \ge 1$, $R > 0$, and
$\rho > 0$. -/
theorem asympOutageCC_eq_factorization (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.asympOutageCC θ L R rho =
      net.phaseShiftImpactFactor θ L *
        (codingGainCC L R * rho) ^ (-(diversityOrderCC L : ℝ)) := by
  have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  have hGamma_pos : 0 < Real.Gamma ((L : ℝ) + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hpsi_pos : 0 < outageThreshold R rho := outageThreshold_pos hR hrho
  have hcg : codingGainCC L R * rho =
      (Real.Gamma ((L : ℝ) + 1)) ^ (1 / (L : ℝ)) * (outageThreshold R rho)⁻¹ := by
    rw [codingGainCC_def, outageThreshold_def, inv_div]
    ring
  have hexp_mul : 1 / (L : ℝ) * -(L : ℝ) = -1 := by
    rw [one_div_mul_eq_div, neg_div, div_self hL_ne]
  have hpow_Gamma : ((Real.Gamma ((L : ℝ) + 1)) ^ (1 / (L : ℝ))) ^ (-(L : ℝ)) =
      (Real.Gamma ((L : ℝ) + 1))⁻¹ := by
    rw [← Real.rpow_mul hGamma_pos.le, hexp_mul, Real.rpow_neg_one]
  rw [asympOutageCC_def, phaseShiftImpactFactor_eq_div, diversityOrderCC_def, hcg,
    Real.mul_rpow (Real.rpow_nonneg hGamma_pos.le _) (inv_nonneg.mpr hpsi_pos.le),
    hpow_Gamma, rpow_neg_natCast (inv_nonneg.mpr hpsi_pos.le) L, inv_inv, div_pow]
  ring

/-- For $L \ge 2$ rounds, $R > 0$, and $\rho > 0$, the asymptotic HARQ-CC outage probability is
strictly smaller than the asymptotic Type-I HARQ outage probability:
$P_{\mathrm{out},\infty}^{\mathrm{CC}} < P_{\mathrm{out},\infty}^{\mathrm{Type\text{-}I}}$. -/
theorem asympOutageCC_lt_asympOutageTypeI (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 2 ≤ L) {R rho : ℝ} (hR : 0 < R) (hrho : 0 < rho) :
    net.asympOutageCC θ L R rho < net.asympOutageTypeI θ L R rho := by
  rw [asympOutageCC_eq_asympOutageTypeI_div_Gamma]
  have hGamma_gt : 1 < Real.Gamma ((L : ℝ) + 1) := by
    rw [Real.Gamma_nat_eq_factorial L]
    have hfac : 2 ≤ L.factorial := Nat.factorial_le hL
    exact_mod_cast (by omega : 1 < L.factorial)
  exact div_lt_self (net.asympOutageTypeI_pos θ L hR hrho) hGamma_gt

/-- General log-log slope theorem: if $f(\rho) / (c \rho^{-L}) \to 1$ as $\rho \to \infty$ with
$c > 0$, then $-\log f(\rho) / \log \rho \to L$ as $\rho \to \infty$. -/
private theorem tendsto_neg_log_div_log_of_tendsto_div {f g : ℝ → ℝ} {c : ℝ} {L : ℕ}
    (hc : 0 < c) (hg : ∀ {rho : ℝ}, g rho = c * (rho⁻¹) ^ L)
    (htend : Filter.Tendsto (fun rho : ℝ ↦ f rho / g rho) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun rho : ℝ ↦ -Real.log (f rho) / Real.log rho) Filter.atTop (𝓝 (L : ℝ)) := by
  have hlog_ratio : Filter.Tendsto (fun rho : ℝ ↦ Real.log (f rho / g rho) + Real.log c)
      Filter.atTop (𝓝 (0 + Real.log c)) := by
    simpa [Real.log_one] using ((Real.continuousAt_log one_ne_zero).tendsto.comp htend).add
      (tendsto_const_nhds (x := Real.log c))
  have hsub := tendsto_const_nhds (x := (L : ℝ)).sub (hlog_ratio.div_atTop Real.tendsto_log_atTop)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    htend.eventually (eventually_gt_nhds zero_lt_one)] with rho hrho hratio_pos
  have hrho_pos : 0 < rho := zero_lt_one.trans hrho
  have hlog_rho_pos : 0 < Real.log rho := Real.log_pos hrho
  have hg_pos : 0 < g rho := by
    rw [hg]
    exact mul_pos hc (pow_pos (inv_pos.mpr hrho_pos) L)
  have hf_eq : f rho = (f rho / g rho) * c * (rho⁻¹) ^ L := by
    rw [mul_assoc, ← hg, div_mul_cancel₀ _ hg_pos.ne']
  have hlog_f :
      Real.log (f rho) = Real.log (f rho / g rho) + Real.log c - (L : ℝ) * Real.log rho := by
    refine (congr_arg Real.log hf_eq).trans ?_
    rw [Real.log_mul (mul_pos hratio_pos hc).ne' (pow_pos (inv_pos.mpr hrho_pos) L).ne',
      Real.log_mul hratio_pos.ne' hc.ne', Real.log_pow, Real.log_inv]
    ring
  rw [hlog_f]
  have hlog_ne : Real.log rho ≠ 0 := hlog_rho_pos.ne'
  field_simp
  ring

/-- High-SNR log-log diversity order of the exact Type-I HARQ outage probability:
$\lim_{\rho \to \infty} -\frac{\log P_{\mathrm{out}}^{\mathrm{Type\text{-}I}}}{\log \rho} = L$
for $R > 0$. -/
theorem tendsto_neg_log_outageProbTypeI_div_log (net : MultiRISNetwork K) (θ : net.PhaseShift)
    (L : ℕ) {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto
      (fun rho : ℝ ↦ -Real.log (net.outageProbTypeI θ L R rho) / Real.log rho)
      Filter.atTop (𝓝 (L : ℝ)) := by
  let c := Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) *
    (((2 : ℝ) ^ R - 1) / net.psiGNLoS) ^ L
  have hc : 0 < c := by
    dsimp [c]
    refine mul_pos (Real.exp_pos _) (pow_pos (div_pos (sub_pos.mpr ?_) net.psiGNLoS_pos) L)
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR
  refine tendsto_neg_log_div_log_of_tendsto_div hc (fun {_} ↦ ?_)
    (net.tendsto_outageProbTypeI_div_asympOutageTypeI θ L hR)
  rw [asympOutageTypeI_def, net.outageThreshold_div_psiGNLoS_pow, ← mul_assoc]

/-- High-SNR log-log diversity order of the exact HARQ-CC outage probability:
$\lim_{\rho \to \infty} -\frac{\log P_{\mathrm{out}}^{\mathrm{CC}}}{\log \rho} = L$ for
$L \ge 1$ and $R > 0$. -/
theorem tendsto_neg_log_outageProbCC_div_log (net : MultiRISNetwork K) (θ : net.PhaseShift)
    {L : ℕ} (hL : 0 < L) {R : ℝ} (hR : 0 < R) :
    Filter.Tendsto
      (fun rho : ℝ ↦ -Real.log (net.outageProbCC θ L R rho) / Real.log rho)
      Filter.atTop (𝓝 (L : ℝ)) := by
  let c := (Real.exp (-(L : ℝ) * (net.psiGLoS θ / net.psiGNLoS)) /
    Real.Gamma ((L : ℝ) + 1)) * (((2 : ℝ) ^ R - 1) / net.psiGNLoS) ^ L
  have hc : 0 < c := by
    dsimp [c]
    refine mul_pos (div_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos (by positivity)))
      (pow_pos (div_pos (sub_pos.mpr ?_) net.psiGNLoS_pos) L)
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hR
  refine tendsto_neg_log_div_log_of_tendsto_div hc (fun {_} ↦ ?_)
    (net.tendsto_outageProbCC_div_asympOutageCC θ hL hR)
  rw [asympOutageCC_def, net.outageThreshold_div_psiGNLoS_pow, ← mul_assoc]

end MultiRISNetwork

end Papers.arxiv_2209_11501
