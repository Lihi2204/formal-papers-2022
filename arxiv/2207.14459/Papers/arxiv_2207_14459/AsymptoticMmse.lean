module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vu-Duc Ngo, Thien Van Luong, Nguyen Cong Luong, Minh-Tuan Le, Thi Thanh Huyen Le, and
Xuan-Nam Tran, "Generalized BER of MCIK-OFDM with Imperfect CSI: Selection combining GD versus
ML receivers", arXiv:2207.14459 (v1, 2022), https://arxiv.org/abs/2207.14459.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2207_14459.AsymptoticPerfect
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Asymptotic BER Analysis under MMSE Variable CSI, Theorem 3, and Benchmarks

This module formalizes the MMSE variable CSI error variance, high-SNR asymptotic bit error rate
(BER) limits, strict degradation relative to perfect CSI, ML coding gain loss, coding gain
$\Delta_2$, Theorem 3, and Section V concrete benchmark configurations for post-combining
maximum-likelihood (ML) and greedy detector (GD) receivers in MCIK-OFDM-SC from Section IV-C and
Section V of `arXiv:2207.14459v1`, using standard Lean axioms.

## Main declarations

- MMSE variable CSI variance: `mmseEpsSq`, `mmseEpsSq_pos`, `mmseEpsSq_lt_one`,
  `mmseEpsSq_strictAntiOn`, `tendsto_mmseEpsSq_atTop_nhds_zero`.
- MMSE asymptotic BERs and ML coding gain loss: `psiLowerParam`, `psiLowerParam_pos`,
  `omegaLowerParam_le_psiLowerParam`, `asympBerMlMmse`, `asympBerGdMmse`, `asympBerMlMmse_pos`,
  `asympBerMlMmse_lt_asympBerGdMmse`, `asympBerMlPerfect_lt_asympBerMlMmse`,
  `asympBerGdPerfect_lt_asympBerGdMmse`, `tendsto_mul_pow_berMl_mmse_atTop`,
  `tendsto_mul_pow_berGd_mmse_atTop`, `mlMmseCodingGainLossDb`,
  `asympBerMlMmse_eq_mul_asympBerMlPerfect`, `mlMmseCodingGainLossDb_eq_logb_rpow`.
- Coding gain $\Delta_2$, Theorem 3, and erratum witnesses: `eta2Param`, `eta2Param_pos`,
  `delta2CodingGain`, `psiLowerApprox`, `beta2Param`, `beta2Param_strictMono`,
  `beta2Param_lt_succ_example`, `exists_eta1Param_lt_one_ge_four`, `lambda2Param`, `eta2Approx`,
  `delta2Approx`, `asympBerGdMmse_div_asympBerMlMmse_eq`, `delta2CodingGain_eq_logb_rpow`,
  `tendsto_psiLowerParam_div_psiLowerApprox_atTop`, `tendsto_eta2Param_div_eta2Approx_atTop`,
  `theorem3_ge_four_lambda2_lt_one`, `theorem3_ge_four_eta2Approx_tendsto_zero`,
  `theorem3_ge_four_eta2_tendsto_zero`, `theorem3_ge_four_delta2_tendsto_zero`,
  `theorem3_bpsk_approx_tendsto`, `theorem3_bpsk_coding_gain_tendsto`,
  `theorem3_bpsk_limit_lt_one_point_five`, `ten_mul_logb_three_halves_bounds`,
  `theorem3_bpsk_limit_lt_theorem1_limit`.
- Section V benchmark configurations: `benchmark_N4_K1_M4_L2`, `benchmark_N4_K2_M4_L3`,
  `benchmark_N2_K1_M2_L8`, `benchmark_N4_K3_M4_L8`, `benchmark_N4_K2_M8_L4`.

## Source correspondence

- Section IV-C (`MCIK_SC.tex`, lines 658–730): Eqs. `\label{eq:mmse}`, ML coding gain loss
  (lines 683–686), Theorem 3,
  and Remark 5.
- Section V (`MCIK_SC.tex`, lines 732–873): concrete simulation benchmark configurations.

## Formalization Notes

- In the proof of Theorem 3 (`MCIK_SC.tex`, lines 714–715), the paper states that
  $\beta_2 = 6(\eta p_1 + m)(N - K) / (\xi \Omega (2 + N / K))$ is a decreasing function of $L$.
  Because $\Omega(L) = 1 + 3^{L+1} / 4^L$ is strictly decreasing in $L$ and appears in the
  denominator, `beta2Param N K M` is strictly increasing in $L$ (`beta2Param_strictMono`,
  witnessed by `beta2Param_lt_succ_example`) while bounded above by its finite positive limit;
  Theorem 3 itself remains unaffected.
- In the proof of Theorem 1 (`MCIK_SC.tex`, line 604), the paper writes $1 < \eta_1 \le 1 + \beta_1$
  for $M \ge 4$ instead of $1 < 1 + \eta_1 \le 1 + \beta_1$; indeed $\eta_1$ can be strictly less
  than $1$ for $M \ge 4$ (witnessed by `exists_eta1Param_lt_one_ge_four`), while Theorem 1 itself
  remains unaffected.
-/

public section

namespace Papers.arxiv_2207_14459

/-! ### MMSE Variable CSI Error Variance -/

/-- MMSE channel estimation error variance $\epsilon^2 = 1 / (1 + \gamma_0)$. -/
noncomputable def mmseEpsSq (gamma0 : ℝ) : ℝ := 1 / (1 + gamma0)
/-- Definitional expansion of `mmseEpsSq`. -/
theorem mmseEpsSq_def (gamma0 : ℝ) : mmseEpsSq gamma0 = 1 / (1 + gamma0) := by rfl
/-- For $\gamma_0 \ge 0$, the MMSE CSI error variance $\epsilon^2 = 1 / (1 + \gamma_0) > 0$. -/
theorem mmseEpsSq_pos {gamma0 : ℝ} (hg : 0 ≤ gamma0) : 0 < mmseEpsSq gamma0 := by
  rw [mmseEpsSq_def]; positivity
/-- For $\gamma_0 > 0$, the MMSE CSI error variance satisfies $\epsilon^2 < 1$. -/
theorem mmseEpsSq_lt_one {gamma0 : ℝ} (hg : 0 < gamma0) : mmseEpsSq gamma0 < 1 := by
  rw [mmseEpsSq_def, div_lt_one (by linarith)]; linarith
/-- The MMSE CSI error variance $\epsilon^2(\gamma_0)$ is strictly decreasing on $[0, \infty)$. -/
theorem mmseEpsSq_strictAntiOn : StrictAntiOn mmseEpsSq (Set.Ici 0) := fun a ha _ _ hab ↦ by
  rw [mmseEpsSq_def, mmseEpsSq_def]; have ha0 : (0 : ℝ) ≤ a := ha
  exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

private lemma tendsto_one_div_atTop_nhds_zero :
    Filter.Tendsto (fun g : ℝ ↦ (1 : ℝ) / g) Filter.atTop (nhds 0) := by
  simpa [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
/-- As $\gamma_0 \to \infty$, the MMSE CSI error variance $\epsilon^2(\gamma_0) \to 0$. -/
theorem tendsto_mmseEpsSq_atTop_nhds_zero :
    Filter.Tendsto mmseEpsSq Filter.atTop (nhds 0) := by
  have hnum := tendsto_one_div_atTop_nhds_zero
  have hden : Filter.Tendsto (fun g : ℝ ↦ (1 : ℝ) / g + 1) Filter.atTop (nhds 1) := by
    simpa using hnum.add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun g : ℝ ↦ (1 / g) / (1 / g + 1)) Filter.atTop (nhds (0 / 1)) :=
    Filter.Tendsto.div hnum hden one_ne_zero
  rw [zero_div] at hdiv; refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
  rw [mmseEpsSq_def]; have hg0 : g ≠ 0 := hg.ne'; field_simp [hg0]
private lemma tendsto_mmseEpsSq_mul_activeSnr (N K : ℕ) :
    Filter.Tendsto (fun g : ℝ ↦ mmseEpsSq g * activeSnr N K g)
      Filter.atTop (nhds ((N : ℝ) / (K : ℝ))) := by
  have hden : Filter.Tendsto (fun g : ℝ ↦ (1 : ℝ) / g + 1) Filter.atTop (nhds 1) := by
    simpa using tendsto_one_div_atTop_nhds_zero.add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun g : ℝ ↦ ((N : ℝ) / (K : ℝ)) / ((1 : ℝ) / g + 1))
      Filter.atTop (nhds (((N : ℝ) / (K : ℝ)) / 1)) :=
    Filter.Tendsto.div tendsto_const_nhds hden one_ne_zero
  rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with g hg
  rw [mmseEpsSq_def, activeSnr_def, powerAllocRatio_def]
  have hg0 : g ≠ 0 := hg.ne'; have h1g0 : 1 + g ≠ 0 := by linarith
  field_simp [hg0, h1g0]

/-! ### Asymptotic BERs under MMSE Variable CSI Uncertainty -/

/-- Combinatorial sum
$\psi = \sum_{i=1}^{N-K} (-1)^{i+1} \binom{N-K}{i} (i + 1 + i N / K)^{L-1} / i^L$ under MMSE CSI. -/
noncomputable def psiLowerParam (N K L : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (N - K), (-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) *
    ((i : ℝ) + 1 + (i : ℝ) * (N : ℝ) / (K : ℝ)) ^ (L - 1) / ((i : ℝ) ^ L)
/-- Definitional expansion of `psiLowerParam`. -/
theorem psiLowerParam_def (N K L : ℕ) :
    psiLowerParam N K L = ∑ i ∈ Finset.Icc 1 (N - K),
      (-1 : ℝ) ^ (i + 1) * (Nat.choose (N - K) i : ℝ) *
        ((i : ℝ) + 1 + (i : ℝ) * (N : ℝ) / (K : ℝ)) ^ (L - 1) / ((i : ℝ) ^ L) := by rfl
/-- When $1 \le K < N$ and $L \ge 1$, the MMSE combinatorial sum $\psi$ is strictly positive. -/
theorem psiLowerParam_pos {N K L : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hL : 1 ≤ L) :
    0 < psiLowerParam N K L := by
  rw [psiLowerParam_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h := alternating_sum_pos (m := N - K) (L := L) (a := 1 + (N : ℝ) / (K : ℝ))
    (Nat.sub_pos_of_lt hKN) hL (by positivity)
  exact lt_of_lt_of_eq h (Finset.sum_congr rfl fun i _ ↦ by ring)
/-- For $1 \le K \le N$ and $L \ge 1$, the perfect-CSI combinatorial sum $\omega$ is bounded above
by the MMSE combinatorial sum $\psi$. -/
theorem omegaLowerParam_le_psiLowerParam {N K L : ℕ} (hK : 1 ≤ K) (hKN : K ≤ N) (hL : 1 ≤ L) :
    omegaLowerParam N K L ≤ psiLowerParam N K L := by
  rcases eq_or_lt_of_le hKN with rfl | hlt
  · simp [omegaLowerParam_def, psiLowerParam_def]
  · rw [omegaLowerParam_def, psiLowerParam_def]
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
    have hab : (1 : ℝ) ≤ 1 + (N : ℝ) / (K : ℝ) := by
      linarith [show (0 : ℝ) ≤ (N : ℝ) / (K : ℝ) by positivity]
    have h := alternating_sum_le_of_le (m := N - K) (L := L)
      (Nat.sub_pos_of_lt hlt) hL zero_le_one hab
    convert h using 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- High-SNR asymptotic BER $\Upsilon (\xi \Omega (1 + N/K)^L / (6 \rho^L)) \gamma_0^{-L}$ for ML
under MMSE variable CSI uncertainty. -/
noncomputable def asympBerMlMmse (N K M L : ℕ) (gamma0 : ℝ) : ℝ :=
  upsilonParam N K M L *
    (xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L / (6 * rhoParam M ^ L)) *
    (1 / gamma0 ^ L)
/-- High-SNR asymptotic BER
$\Upsilon (\psi (\eta p_1 + m) + \xi \Omega (1 + N/K)^L / (6 \rho^L)) \gamma_0^{-L}$ for GD under
MMSE variable CSI uncertainty. -/
noncomputable def asympBerGdMmse (N K M L : ℕ) (gamma0 : ℝ) : ℝ :=
  upsilonParam N K M L *
    (psiLowerParam N K L * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) +
      xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L / (6 * rhoParam M ^ L)) *
    (1 / gamma0 ^ L)
/-- Definitional expansion of `asympBerMlMmse`. -/
theorem asympBerMlMmse_def (N K M L : ℕ) (gamma0 : ℝ) :
    asympBerMlMmse N K M L gamma0 = upsilonParam N K M L *
      (xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L / (6 * rhoParam M ^ L)) *
      (1 / gamma0 ^ L) := by rfl
/-- Definitional expansion of `asympBerGdMmse`. -/
theorem asympBerGdMmse_def (N K M L : ℕ) (gamma0 : ℝ) :
    asympBerGdMmse N K M L gamma0 = upsilonParam N K M L *
      (psiLowerParam N K L * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) +
        xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L / (6 * rhoParam M ^ L)) *
      (1 / gamma0 ^ L) := by rfl

private lemma eta_mul_indexBits_add_modBits_pos_mmse {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    0 < etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ) := by
  have hp1 : (0 : ℝ) < (indexBits N K : ℝ) := by exact_mod_cast indexBits_pos hK hKN
  have hm : (0 : ℝ) < (modBits M : ℝ) := by exact_mod_cast modBits_pos hM
  have heta : 0 < etaParam N := etaParam_pos N; positivity

/-- The MMSE-CSI asymptotic ML BER is strictly positive for $N \ge 1$, $K \ge 1$, $M \ge 2$,
and $\gamma_0 > 0$. -/
theorem asympBerMlMmse_pos {N K M L : ℕ} {gamma0 : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hg : 0 < gamma0) :
    0 < asympBerMlMmse N K M L gamma0 := by
  rw [asympBerMlMmse_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hups := upsilonParam_pos (L := L) hN hK hM; have hxi := xiParam_pos M
  have homega := omegaCapParam_pos L; have hrho := rhoParam_pos hM; positivity

/-- Under MMSE variable CSI with $1 \le K < N$, $M \ge 2$, $L \ge 1$, and $\gamma_0 > 0$, the
asymptotic ML BER is strictly lower than the asymptotic GD BER. -/
theorem asympBerMlMmse_lt_asympBerGdMmse {N K M L : ℕ} {gamma0 : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (hL : 1 ≤ L) (hg : 0 < gamma0) :
    asympBerMlMmse N K M L gamma0 < asympBerGdMmse N K M L gamma0 := by
  rw [asympBerMlMmse_def, asympBerGdMmse_def]
  have hups := upsilonParam_pos (L := L) (by omega : 1 ≤ N) hK hM
  have hpsi := psiLowerParam_pos hK hKN hL
  have hbits := eta_mul_indexBits_add_modBits_pos_mmse hK hKN hM
  refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hups) (by positivity)
  linarith [mul_pos hpsi hbits]

/-- Under MMSE variable CSI, the asymptotic ML BER equals $(1 + N / K)^L$ times the perfect-CSI
asymptotic ML BER. -/
theorem asympBerMlMmse_eq_mul_asympBerMlPerfect (N K M L : ℕ) (gamma0 : ℝ) :
    asympBerMlMmse N K M L gamma0 =
      (1 + (N : ℝ) / (K : ℝ)) ^ L * asympBerMlPerfect N K M L gamma0 := by
  rw [asympBerMlMmse_def, asympBerMlPerfect_def]; ring

/-- Under MMSE variable CSI, the asymptotic ML BER is strictly greater than under perfect CSI
for $N \ge 1$, $K \ge 1$, $M \ge 2$, $L \ge 1$, and $\gamma_0 > 0$. -/
theorem asympBerMlPerfect_lt_asympBerMlMmse {N K M L : ℕ} {gamma0 : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) (hg : 0 < gamma0) :
    asympBerMlPerfect N K M L gamma0 < asympBerMlMmse N K M L gamma0 := by
  rw [asympBerMlMmse_eq_mul_asympBerMlPerfect]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpow : 1 < (1 + (N : ℝ) / (K : ℝ)) ^ L :=
    one_lt_pow₀ (by linarith [div_pos hN_pos hK_pos]) (by omega)
  have hperf := asympBerMlPerfect_pos (L := L) hN hK hM hg; nlinarith

/-- Under MMSE variable CSI, the asymptotic GD BER is strictly greater than under perfect CSI
for $1 \le K \le N$, $M \ge 2$, $L \ge 1$, and $\gamma_0 > 0$. -/
theorem asympBerGdPerfect_lt_asympBerGdMmse {N K M L : ℕ} {gamma0 : ℝ}
    (hK : 1 ≤ K) (hKN : K ≤ N) (hM : 2 ≤ M) (hL : 1 ≤ L) (hg : 0 < gamma0) :
    asympBerGdPerfect N K M L gamma0 < asympBerGdMmse N K M L gamma0 := by
  rw [asympBerGdPerfect_def, asympBerGdMmse_def]
  have hN : 1 ≤ N := le_trans hK hKN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hups := upsilonParam_pos (L := L) hN hK hM
  refine mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ?_ hups) (by positivity)
  have hbits_nonneg : 0 ≤ etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ) := by
    have heta := etaParam_pos N; positivity
  have hterm1 :
      (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * omegaLowerParam N K L ≤
        psiLowerParam N K L * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) := by
    rw [mul_comm (psiLowerParam N K L)]
    exact mul_le_mul_of_nonneg_left (omegaLowerParam_le_psiLowerParam hK hKN hL) hbits_nonneg
  have hpow : 1 < (1 + (N : ℝ) / (K : ℝ)) ^ L :=
    one_lt_pow₀ (by linarith [div_pos hN_pos hK_pos]) (by omega)
  have hml_coeff : 0 < xiParam M * omegaCapParam L / (6 * rhoParam M ^ L) := by
    have hxi := xiParam_pos M; have homega := omegaCapParam_pos L
    have hrho := rhoParam_pos hM; positivity
  have hterm2 :
      xiParam M * omegaCapParam L / (6 * rhoParam M ^ L) <
        xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L / (6 * rhoParam M ^ L) := by
    have hmul : xiParam M * omegaCapParam L / (6 * rhoParam M ^ L) <
        (xiParam M * omegaCapParam L / (6 * rhoParam M ^ L)) * (1 + (N : ℝ) / (K : ℝ)) ^ L := by
      nlinarith
    simpa only [div_mul_eq_mul_div] using hmul
  linarith

/-- Under MMSE variable CSI uncertainty, $\gamma_0^L P_{b_1}(\epsilon^2, \bar{\gamma})$ converges as
$\gamma_0 \to \infty$ to $\Upsilon (\xi \Omega (1 + N/K)^L / (6 \rho^L))$. -/
theorem tendsto_mul_pow_berMl_mmse_atTop {N K M L : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    Filter.Tendsto
      (fun gamma0 : ℝ ↦ gamma0 ^ L * berMl N K M L (mmseEpsSq gamma0) (activeSnr N K gamma0))
      Filter.atTop (nhds (upsilonParam N K M L *
        (xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L / (6 * rhoParam M ^ L)))) :=
  tendsto_mul_pow_berMl_of_eps_tendsto hN hK hM hL (by positivity)
    tendsto_mmseEpsSq_atTop_nhds_zero (tendsto_mmseEpsSq_mul_activeSnr N K)

/-- Under MMSE variable CSI uncertainty, $\gamma_0^L P_{b_2}(\epsilon^2, \bar{\gamma})$ converges as
$\gamma_0 \to \infty$ to $\Upsilon (\psi (\eta p_1 + m) + \xi \Omega (1 + N/K)^L / (6 \rho^L))$. -/
theorem tendsto_mul_pow_berGd_mmse_atTop {N K M L : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    Filter.Tendsto
      (fun gamma0 : ℝ ↦ gamma0 ^ L * berGd N K M L (mmseEpsSq gamma0) (activeSnr N K gamma0))
      Filter.atTop (nhds (upsilonParam N K M L *
        (psiLowerParam N K L * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) +
          xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L / (6 * rhoParam M ^ L)))) := by
  have h := tendsto_mul_pow_berGd_of_eps_tendsto (N := N) (K := K) (M := M) (L := L)
    hN hK hM hL (by positivity)
    tendsto_mmseEpsSq_atTop_nhds_zero (tendsto_mmseEpsSq_mul_activeSnr N K)
  convert h using 4; rw [mul_comm (psiLowerParam N K L), psiLowerParam_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- High-SNR coding gain loss $10 \log_{10}(1 + N / K)$ (in dB) of ML under MMSE vs. perfect CSI. -/
noncomputable def mlMmseCodingGainLossDb (N K : ℕ) : ℝ :=
  10 * Real.logb 10 (1 + (N : ℝ) / (K : ℝ))
/-- Definitional expansion of `mlMmseCodingGainLossDb`. -/
theorem mlMmseCodingGainLossDb_def (N K : ℕ) :
    mlMmseCodingGainLossDb N K = 10 * Real.logb 10 (1 + (N : ℝ) / (K : ℝ)) := by rfl

/-- The ML coding gain loss $10 \log_{10}(1 + N / K)$ equals
$10 \log_{10}((P_{b_1,\mathrm{MMSE}} / P_{b_1,\mathrm{perfect}})^{1/L})$. -/
theorem mlMmseCodingGainLossDb_eq_logb_rpow {N K M L : ℕ} {gamma0 : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hL : 1 ≤ L) (hg : 0 < gamma0) :
    mlMmseCodingGainLossDb N K =
      10 * Real.logb 10
        ((asympBerMlMmse N K M L gamma0 / asympBerMlPerfect N K M L gamma0) ^ (1 / (L : ℝ))) := by
  rw [asympBerMlMmse_eq_mul_asympBerMlPerfect,
    mul_div_cancel_right₀ _ (asympBerMlPerfect_pos (L := L) hN hK hM hg).ne',
    mlMmseCodingGainLossDb_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_one_div_cancel hL0, Real.rpow_one]

/-! ### Coding Gain $\Delta_2$, Erratum Witnesses, and Theorem 3 -/

/-- Relative BER excess ratio $\eta_2 = 6 \psi (\eta p_1 + m) \rho^L / (\xi \Omega (1 + N/K)^L)$
under MMSE variable CSI uncertainty. -/
noncomputable def eta2Param (N K M L : ℕ) : ℝ :=
  6 * psiLowerParam N K L * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
    rhoParam M ^ L / (xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L)
/-- High-SNR coding gain $\Delta_2 = (10 / L) \log_{10}(1 + \eta_2)$ (in dB) under MMSE CSI. -/
noncomputable def delta2CodingGain (N K M L : ℕ) : ℝ :=
  (10 / (L : ℝ)) * Real.logb 10 (1 + eta2Param N K M L)
/-- Large-$L$ leading-term approximation $\psi \approx (N - K)(2 + N / K)^{L-1}$ of $\psi$. -/
noncomputable def psiLowerApprox (N K L : ℕ) : ℝ :=
  ((N : ℝ) - (K : ℝ)) * (2 + (N : ℝ) / (K : ℝ)) ^ (L - 1)
/-- Large-$L$ prefactor $\beta_2 = 6 (\eta p_1 + m)(N - K) / (\xi \Omega (2 + N / K))$ in
$\eta_2 \approx \beta_2 \lambda_2^L$. -/
noncomputable def beta2Param (N K M L : ℕ) : ℝ :=
  6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * ((N : ℝ) - (K : ℝ)) /
    (xiParam M * omegaCapParam L * (2 + (N : ℝ) / (K : ℝ)))
/-- Base ratio $\lambda_2 = \rho (1 + K / (N + K))$ under MMSE variable CSI uncertainty. -/
noncomputable def lambda2Param (N K M : ℕ) : ℝ :=
  rhoParam M * (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)))
/-- Large-$L$ leading-term approximation $\beta_2 \lambda_2^L$ of $\eta_2$. -/
noncomputable def eta2Approx (N K M L : ℕ) : ℝ := beta2Param N K M L * lambda2Param N K M ^ L
/-- Leading-term coding gain $(10 / L) \log_{10}(1 + \beta_2 \lambda_2^L)$ under MMSE CSI. -/
noncomputable def delta2Approx (N K M L : ℕ) : ℝ :=
  (10 / (L : ℝ)) * Real.logb 10 (1 + eta2Approx N K M L)

/-- Definitional expansion of `eta2Param`. -/
theorem eta2Param_def (N K M L : ℕ) :
    eta2Param N K M L = 6 * psiLowerParam N K L *
      (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) * rhoParam M ^ L /
      (xiParam M * omegaCapParam L * (1 + (N : ℝ) / (K : ℝ)) ^ L) := by rfl
/-- Definitional expansion of `delta2CodingGain`. -/
theorem delta2CodingGain_def (N K M L : ℕ) :
    delta2CodingGain N K M L = (10 / (L : ℝ)) * Real.logb 10 (1 + eta2Param N K M L) := by rfl
/-- Definitional expansion of `psiLowerApprox`. -/
theorem psiLowerApprox_def (N K L : ℕ) :
    psiLowerApprox N K L = ((N : ℝ) - (K : ℝ)) * (2 + (N : ℝ) / (K : ℝ)) ^ (L - 1) := by rfl
/-- Definitional expansion of `beta2Param`. -/
theorem beta2Param_def (N K M L : ℕ) :
    beta2Param N K M L = 6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
      ((N : ℝ) - (K : ℝ)) / (xiParam M * omegaCapParam L * (2 + (N : ℝ) / (K : ℝ))) := by rfl
/-- Definitional expansion of `lambda2Param`. -/
theorem lambda2Param_def (N K M : ℕ) :
    lambda2Param N K M = rhoParam M * (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ))) := by rfl
/-- Definitional expansion of `eta2Approx`. -/
theorem eta2Approx_def (N K M L : ℕ) :
    eta2Approx N K M L = beta2Param N K M L * lambda2Param N K M ^ L := by rfl
/-- Definitional expansion of `delta2Approx`. -/
theorem delta2Approx_def (N K M L : ℕ) :
    delta2Approx N K M L = (10 / (L : ℝ)) * Real.logb 10 (1 + eta2Approx N K M L) := by rfl

/-- When $1 \le K < N$, $M \ge 2$, and $L \ge 1$, the MMSE BER excess ratio $\eta_2$ is strictly
positive. -/
theorem eta2Param_pos {N K M L : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (hL : 1 ≤ L) :
    0 < eta2Param N K M L := by
  rw [eta2Param_def]; have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hpsi := psiLowerParam_pos hK hKN hL
  have hbits := eta_mul_indexBits_add_modBits_pos_mmse hK hKN hM
  have hrho := rhoParam_pos hM; have hxi := xiParam_pos M
  have hOm := omegaCapParam_pos L; positivity

/-- The ratio of the MMSE asymptotic GD and ML bit error rates equals $1 + \eta_2$. -/
theorem asympBerGdMmse_div_asympBerMlMmse_eq {N K M L : ℕ} {gamma0 : ℝ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (hM : 2 ≤ M) (hg : 0 < gamma0) :
    asympBerGdMmse N K M L gamma0 / asympBerMlMmse N K M L gamma0 = 1 + eta2Param N K M L := by
  rw [asympBerGdMmse_def, asympBerMlMmse_def, eta2Param_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hups : upsilonParam N K M L ≠ 0 := (upsilonParam_pos hN hK hM).ne'
  have hxi : xiParam M ≠ 0 := (xiParam_pos M).ne'
  have homega : omegaCapParam L ≠ 0 := (omegaCapParam_pos L).ne'
  have hrho : rhoParam M ^ L ≠ 0 := pow_ne_zero L (rhoParam_pos hM).ne'
  have hNK : (1 + (N : ℝ) / (K : ℝ)) ^ L ≠ 0 := pow_ne_zero L (by positivity)
  have hgL : gamma0 ^ L ≠ 0 := pow_ne_zero L hg.ne'
  field_simp [hups, hxi, homega, hrho, hNK, hgL]; ring

/-- The coding gain $\Delta_2$ equals $10 \log_{10}((P_{b_2} / P_{b_1})^{1/L})$ for the
MMSE asymptotic BER expressions. -/
theorem delta2CodingGain_eq_logb_rpow {N K M L : ℕ} {gamma0 : ℝ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) (hL : 1 ≤ L) (hg : 0 < gamma0) :
    delta2CodingGain N K M L =
      10 * Real.logb 10
        ((asympBerGdMmse N K M L gamma0 / asympBerMlMmse N K M L gamma0) ^ (1 / (L : ℝ))) := by
  rw [asympBerGdMmse_div_asympBerMlMmse_eq (by omega) hK hM hg, delta2CodingGain_def]
  have hpos : 0 < 1 + eta2Param N K M L := by linarith [eta2Param_pos hK hKN hM hL]
  rw [Real.logb, Real.logb, Real.log_rpow hpos]; ring

/-- Because $\Omega(L) = 1 + 3^{L+1} / 4^L$ strictly decreases with $L$, the prefactor
$\beta_2(L) = 6(\eta p_1 + m)(N - K) / (\xi \Omega(L)(2 + N / K))$ is strictly increasing in $L$
for $1 \le K < N$ and $M \ge 2$. -/
theorem beta2Param_strictMono {N K M : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    StrictMono (beta2Param N K M) := by
  intro a b hab; rw [beta2Param_def, beta2Param_def]
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hbits := eta_mul_indexBits_add_modBits_pos_mmse hK hKN hM
  have hNK : (0 : ℝ) < (N : ℝ) - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hKN)
  have hxi := xiParam_pos M; have h2NK : (0 : ℝ) < 2 + (N : ℝ) / (K : ℝ) := by positivity
  have hOm_b := omegaCapParam_pos b
  exact div_lt_div_of_pos_left (by positivity) (by positivity)
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (omegaCapParam_strictAnti hab) hxi) h2NK)

/-- Concrete monotonicity witness at $(N, K, M) = (4, 2, 4)$ confirming
$\beta_2(1) < \beta_2(2)$. -/
theorem beta2Param_lt_succ_example : beta2Param 4 2 4 1 < beta2Param 4 2 4 2 :=
  beta2Param_strictMono (by decide) (by decide) (by decide) (by decide)

/-- Witness that for $M \ge 4$ under perfect CSI, $\eta_1$ can fall strictly below $1$, confirming
that the intermediate lower bound in the proof of Theorem 1 applies to $1 + \eta_1$ rather than
$\eta_1$. -/
theorem exists_eta1Param_lt_one_ge_four : ∃ L : ℕ, 1 ≤ L ∧ eta1Param 4 2 8 L < 1 := by
  have ht := theorem1_ge_eight_eta1_tendsto_zero (N := 4) (K := 2) (M := 8)
    (by decide) (by decide) le_rfl
  obtain ⟨L, hlt, hL⟩ :=
    ((ht.eventually (gt_mem_nhds zero_lt_one)).and (Filter.eventually_ge_atTop 1)).exists
  exact ⟨L, hL, hlt⟩

/-- As $L \to \infty$, the ratio of $\psi$ to $(N - K)(2 + N / K)^{L-1}$ converges to $1$. -/
theorem tendsto_psiLowerParam_div_psiLowerApprox_atTop {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    Filter.Tendsto (fun L : ℕ ↦ psiLowerParam N K L / psiLowerApprox N K L)
      Filter.atTop (nhds 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine (tendsto_alternating_sum_div_leading_atTop (Nat.sub_pos_of_lt hKN)
    (by positivity : (0 : ℝ) < 1 + (N : ℝ) / (K : ℝ))).congr (fun L ↦ ?_)
  rw [psiLowerParam_def, psiLowerApprox_def, Nat.cast_sub hKN.le]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by ring
  · ring

/-- When $1 \le K < N$ and $M \ge 2$, $\eta_2 / (\beta_2 \lambda_2^L) \to 1$ as $L \to \infty$. -/
theorem tendsto_eta2Param_div_eta2Approx_atTop {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta2Param N K M L / eta2Approx N K M L)
      Filter.atTop (nhds 1) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine (tendsto_psiLowerParam_div_psiLowerApprox_atTop hK hKN).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with L hL
  rw [eta2Param_def, eta2Approx_def, beta2Param_def, lambda2Param_def, psiLowerApprox_def]
  have hbase : 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) =
      (2 + (N : ℝ) / (K : ℝ)) / (1 + (N : ℝ) / (K : ℝ)) := by
    have hK0 : (K : ℝ) ≠ 0 := hK_pos.ne'
    have hNK0 : (N : ℝ) + (K : ℝ) ≠ 0 := by positivity
    have h1NK0 : 1 + (N : ℝ) / (K : ℝ) ≠ 0 := by positivity
    field_simp [hK0, hNK0, h1NK0]; ring
  have h2L : (2 + (N : ℝ) / (K : ℝ)) ^ L =
      (2 + (N : ℝ) / (K : ℝ)) ^ (L - 1) * (2 + (N : ℝ) / (K : ℝ)) := by
    rw [← pow_succ, Nat.sub_add_cancel hL]
  rw [hbase, mul_pow, div_pow, h2L]
  have hbits : etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ) ≠ 0 :=
    (eta_mul_indexBits_add_modBits_pos_mmse hK hKN hM).ne'
  have hNK : (N : ℝ) - (K : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hKN.ne')
  have hxi : xiParam M ≠ 0 := (xiParam_pos M).ne'
  have homega : omegaCapParam L ≠ 0 := (omegaCapParam_pos L).ne'
  have hrho : rhoParam M ^ L ≠ 0 := pow_ne_zero L (rhoParam_pos hM).ne'
  have h1NK : (1 + (N : ℝ) / (K : ℝ)) ^ L ≠ 0 := pow_ne_zero L (by positivity)
  have h2NK0 : 2 + (N : ℝ) / (K : ℝ) ≠ 0 := by positivity
  have h2NK : (2 + (N : ℝ) / (K : ℝ)) ^ (L - 1) ≠ 0 := pow_ne_zero (L - 1) h2NK0
  field_simp [hbits, hNK, hxi, homega, hrho, h1NK, h2NK0, h2NK]

private lemma beta2Param_pos {N K M : ℕ} (L : ℕ) (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    0 < beta2Param N K M L := by
  rw [beta2Param_def]; have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hbits := eta_mul_indexBits_add_modBits_pos_mmse hK hKN hM
  have hNK : (0 : ℝ) < (N : ℝ) - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hKN)
  have hxi := xiParam_pos M; have homega := omegaCapParam_pos L; positivity

private lemma beta2_limit_pos {N K M : ℕ} (hK : 1 ≤ K) (hKN : K < N) (hM : 2 ≤ M) :
    0 < 6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
      ((N : ℝ) - (K : ℝ)) / (xiParam M * (2 + (N : ℝ) / (K : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hbits := eta_mul_indexBits_add_modBits_pos_mmse hK hKN hM
  have hNK : (0 : ℝ) < (N : ℝ) - (K : ℝ) := sub_pos.mpr (by exact_mod_cast hKN)
  have hxi := xiParam_pos M; positivity

private lemma tendsto_beta2Param_atTop {N K M : ℕ} (hK : 1 ≤ K) :
    Filter.Tendsto (fun L : ℕ ↦ beta2Param N K M L) Filter.atTop
      (nhds (6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
        ((N : ℝ) - (K : ℝ)) / (xiParam M * (2 + (N : ℝ) / (K : ℝ))))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have h2NK_pos : 0 < 2 + (N : ℝ) / (K : ℝ) := by positivity
  have h1 : Filter.Tendsto
      (fun L : ℕ ↦ xiParam M * omegaCapParam L * (2 + (N : ℝ) / (K : ℝ)))
      Filter.atTop (nhds (xiParam M * 1 * (2 + (N : ℝ) / (K : ℝ)))) :=
    (tendsto_const_nhds.mul tendsto_omegaCapParam_atTop_nhds_one).mul tendsto_const_nhds
  have h2 : Filter.Tendsto (fun L : ℕ ↦ beta2Param N K M L) Filter.atTop
      (nhds (6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
        ((N : ℝ) - (K : ℝ)) / (xiParam M * 1 * (2 + (N : ℝ) / (K : ℝ))))) :=
    Filter.Tendsto.div tendsto_const_nhds h1 (by simp [(xiParam_pos M).ne', h2NK_pos.ne'])
  simpa using h2

private lemma tendsto_eta2Approx_div_lambda2_pow (N K M : ℕ) (hK : 1 ≤ K) (hM : 2 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta2Approx N K M L / lambda2Param N K M ^ L) Filter.atTop
      (nhds (6 * (etaParam N * (indexBits N K : ℝ) + (modBits M : ℝ)) *
        ((N : ℝ) - (K : ℝ)) / (xiParam M * (2 + (N : ℝ) / (K : ℝ))))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hrho_pos : 0 < rhoParam M := rhoParam_pos hM
  have hlam : 0 < lambda2Param N K M := by rw [lambda2Param_def]; positivity
  refine (tendsto_beta2Param_atTop hK).congr (fun L ↦ ?_)
  rw [eta2Approx_def, mul_div_cancel_right₀ _ (pow_ne_zero L hlam.ne')]

/-- For $M \ge 4$ and $1 \le K < N$, $\lambda_2 = \rho (1 + K / (N + K))$ satisfies
$0 < \lambda_2 < 1$. -/
theorem theorem3_ge_four_lambda2_lt_one {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 4 ≤ M) :
    0 < lambda2Param N K M ∧ lambda2Param N K M < 1 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKN_real : (K : ℝ) < (N : ℝ) := by exact_mod_cast hKN
  have hrho_pos : 0 < rhoParam M := rhoParam_pos (by omega)
  refine ⟨by rw [lambda2Param_def]; positivity, ?_⟩; rw [lambda2Param_def]
  have hrho_le : rhoParam M ≤ 1 / 2 := by
    have hle := rhoParam_antitoneOn (by simp) (by simp; omega) hM; rwa [rhoParam_four] at hle
  have hfrac_lt : 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) < 2 := by
    have : (K : ℝ) / ((N : ℝ) + (K : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  nlinarith
/-- For $M \ge 4$ under MMSE variable CSI with $1 \le K < N$, $\beta_2 \lambda_2^L \to 0$ as
$L \to \infty$. -/
theorem theorem3_ge_four_eta2Approx_tendsto_zero {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 4 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta2Approx N K M L) Filter.atTop (nhds 0) := by
  obtain ⟨hlam_pos, hlam_lt⟩ := theorem3_ge_four_lambda2_lt_one hK hKN hM
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt
  simpa [eta2Approx_def] using (tendsto_beta2Param_atTop (N := N) (M := M) hK).mul hpow
/-- For $M \ge 4$ under MMSE variable CSI with $1 \le K < N$, $\eta_2 \to 0$ as $L \to \infty$. -/
theorem theorem3_ge_four_eta2_tendsto_zero {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 4 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ eta2Param N K M L) Filter.atTop (nhds 0) := by
  obtain ⟨hlam_pos, _⟩ := theorem3_ge_four_lambda2_lt_one hK hKN hM
  have hmul := (tendsto_eta2Param_div_eta2Approx_atTop hK hKN (by omega : 2 ≤ M)).mul
    (theorem3_ge_four_eta2Approx_tendsto_zero hK hKN hM)
  rw [mul_zero] at hmul; refine hmul.congr (fun L ↦ div_mul_cancel₀ _ ?_); rw [eta2Approx_def]
  exact mul_ne_zero (beta2Param_pos L hK hKN (by omega : 2 ≤ M)).ne' (pow_ne_zero L hlam_pos.ne')
/-- For $M \ge 4$ under MMSE variable CSI with $1 \le K < N$, $\Delta_2 \to 0$ as $L \to \infty$. -/
theorem theorem3_ge_four_delta2_tendsto_zero {N K M : ℕ}
    (hK : 1 ≤ K) (hKN : K < N) (hM : 4 ≤ M) :
    Filter.Tendsto (fun L : ℕ ↦ delta2CodingGain N K M L) Filter.atTop (nhds 0) := by
  obtain ⟨hlam_pos, hlam_lt⟩ := theorem3_ge_four_lambda2_lt_one hK hKN hM
  have hquot := tendsto_div_pow_of_div_tendsto_one
    (tendsto_eta2Param_div_eta2Approx_atTop hK hKN (by omega : 2 ≤ M))
    (tendsto_eta2Approx_div_lambda2_pow N K M hK (by omega : 2 ≤ M))
    (fun L ↦ by
      rw [eta2Approx_def]
      exact mul_ne_zero (beta2Param_pos L hK hKN (by omega : 2 ≤ M)).ne'
        (pow_ne_zero L hlam_pos.ne'))
  exact tendsto_ten_div_mul_logb_zero_of_le_one hlam_pos hlam_lt.le
    (beta2_limit_pos hK hKN (by omega : 2 ≤ M)) hquot
/-- For BPSK ($M = 2$) under MMSE variable CSI with $1 \le K < N$, the leading-term coding gain
$(10 / L) \log_{10}(1 + \beta_2 \lambda_2^L)$ converges as $L \to \infty$ to
$10 \log_{10}(1 + K / (N + K))$. -/
theorem theorem3_bpsk_approx_tendsto {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    Filter.Tendsto (fun L : ℕ ↦ delta2Approx N K 2 L)
      Filter.atTop (nhds (10 * Real.logb 10 (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ))))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlam : lambda2Param N K 2 = 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) := by
    rw [lambda2Param_def, rhoParam_two, one_mul]
  have hr : 1 < 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) := by
    linarith [show 0 < (K : ℝ) / ((N : ℝ) + (K : ℝ)) by positivity]
  have hquot := tendsto_eta2Approx_div_lambda2_pow N K 2 hK (by decide); rw [hlam] at hquot
  exact tendsto_ten_div_mul_logb_of_div_pow_tendsto hr (beta2_limit_pos hK hKN (by decide)) hquot
/-- For BPSK ($M = 2$) under MMSE variable CSI with $1 \le K < N$, the exact coding gain
$\Delta_2 = (10 / L) \log_{10}(1 + \eta_2)$ converges as $L \to \infty$ to
$10 \log_{10}(1 + K / (N + K))$. -/
theorem theorem3_bpsk_coding_gain_tendsto {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    Filter.Tendsto (fun L : ℕ ↦ delta2CodingGain N K 2 L)
      Filter.atTop (nhds (10 * Real.logb 10 (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ))))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hlam : lambda2Param N K 2 = 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) := by
    rw [lambda2Param_def, rhoParam_two, one_mul]
  have hr : 1 < 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) := by
    linarith [show 0 < (K : ℝ) / ((N : ℝ) + (K : ℝ)) by positivity]
  have hquot := tendsto_div_pow_of_div_tendsto_one
    (tendsto_eta2Param_div_eta2Approx_atTop hK hKN (by decide))
    (tendsto_eta2Approx_div_lambda2_pow N K 2 hK (by decide))
    (fun L ↦ by
      rw [eta2Approx_def, hlam]
      exact mul_ne_zero (beta2Param_pos L hK hKN (by decide)).ne' (by positivity))
  rw [hlam] at hquot
  exact tendsto_ten_div_mul_logb_of_div_pow_tendsto hr (beta2_limit_pos hK hKN (by decide)) hquot
/-- For BPSK ($M = 2$) with $1 \le K < N$, the MMSE large-$L$ coding gain limit satisfies
$0 < 10 \log_{10}(1 + K / (N + K)) < 10 \log_{10}(3 / 2) < 10 \log_{10} 2$. -/
theorem theorem3_bpsk_limit_lt_one_point_five {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    0 < 10 * Real.logb 10 (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ))) ∧
      10 * Real.logb 10 (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ))) < 10 * Real.logb 10 (3 / 2) ∧
      10 * Real.logb 10 (3 / 2) < 10 * Real.logb 10 2 := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hKN_real : (K : ℝ) < (N : ℝ) := by exact_mod_cast hKN
  have h1_lt : 1 < 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) := by
    linarith [show 0 < (K : ℝ) / ((N : ℝ) + (K : ℝ)) by positivity]
  have h_lt32 : 1 + (K : ℝ) / ((N : ℝ) + (K : ℝ)) < 3 / 2 := by
    have hfrac : (K : ℝ) / ((N : ℝ) + (K : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog32_lt : Real.log (3 / 2 : ℝ) < Real.log 2 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨by rw [Real.logb]; have := Real.log_pos h1_lt; positivity, ?_, ?_⟩
  · rw [Real.logb, Real.logb]
    linarith [div_lt_div_of_pos_right (Real.log_lt_log (by linarith) h_lt32) hlog10]
  · rw [Real.logb, Real.logb]
    linarith [div_lt_div_of_pos_right hlog32_lt hlog10]
/-- Certified numerical bounds $1.76 < 10 \log_{10}(3 / 2) < 1.77$ for the MMSE BPSK coding gain
upper bound. -/
theorem ten_mul_logb_three_halves_bounds :
    176 / 100 < 10 * Real.logb 10 (3 / 2) ∧ 10 * Real.logb 10 (3 / 2) < 177 / 100 := by
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlow : Real.log ((10 : ℝ) ^ 22) < Real.log ((3 / 2 : ℝ) ^ 125) :=
    Real.log_lt_log (by positivity) (by norm_num)
  have hhigh : Real.log ((3 / 2 : ℝ) ^ 17) < Real.log ((10 : ℝ) ^ 3) :=
    Real.log_lt_log (by positivity) (by norm_num)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlow hhigh
  rw [Real.logb]; refine ⟨?_, ?_⟩
  · rw [mul_div_assoc', lt_div_iff₀ hlog10]; linarith
  · rw [mul_div_assoc', div_lt_iff₀ hlog10]; linarith
/-- For BPSK ($M = 2$) with $1 \le K < N$, the MMSE large-$L$ coding gain limit
$10 \log_{10}(1 + K / (N + K))$ lies strictly between $0$ and $10 \log_{10} 2$. -/
theorem theorem3_bpsk_limit_lt_theorem1_limit {N K : ℕ} (hK : 1 ≤ K) (hKN : K < N) :
    0 < 10 * Real.logb 10 (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ))) ∧
      10 * Real.logb 10 (1 + (K : ℝ) / ((N : ℝ) + (K : ℝ))) < 10 * Real.logb 10 2 := by
  obtain ⟨h1, h2, h3⟩ := theorem3_bpsk_limit_lt_one_point_five hK hKN
  exact ⟨h1, lt_trans h2 h3⟩

/-! ### Section V: Simulation Benchmark Configurations and Non-Vacuity Witnesses -/

/-- Benchmark $(N, K, M, L) = (4, 1, 4, 2)$ (QPSK): bit allocations and large-$L$ coding gain
convergence to $0$ under perfect and MMSE CSI. -/
theorem benchmark_N4_K1_M4_L2 :
    indexBits 4 1 = 2 ∧ modBits 4 = 2 ∧ totalBits 4 1 4 = 4 ∧
      powerAllocRatio 4 1 = 4 ∧ lambda1Param 4 = 1 ∧ lambda2Param 4 1 4 = 3 / 5 ∧
      Filter.Tendsto (fun L : ℕ ↦ delta1CodingGain 4 1 4 L) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L : ℕ ↦ delta2CodingGain 4 1 4 L) Filter.atTop (nhds 0) :=
  ⟨by rw [indexBits_def]; decide, by rw [modBits_def]; decide,
   by rw [totalBits_def, indexBits_def, symbolBits_def, modBits_def]; decide,
   by rw [powerAllocRatio_def]; norm_num, by rw [lambda1Param_def, rhoParam_four]; norm_num,
   by rw [lambda2Param_def, rhoParam_four]; norm_num,
   theorem1_ge_four_coding_gain_tendsto_zero (by decide) (by decide) (by decide),
   theorem3_ge_four_delta2_tendsto_zero (by decide) (by decide) (by decide)⟩
/-- Benchmark $(N, K, M, L) = (4, 2, 4, 3)$ (QPSK): bit allocations and large-$L$ coding gain
convergence to $0$. -/
theorem benchmark_N4_K2_M4_L3 :
    indexBits 4 2 = 2 ∧ modBits 4 = 2 ∧ totalBits 4 2 4 = 6 ∧
      powerAllocRatio 4 2 = 2 ∧ lambda1Param 4 = 1 ∧ lambda2Param 4 2 4 = 2 / 3 ∧
      Filter.Tendsto (fun L : ℕ ↦ delta1CodingGain 4 2 4 L) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L : ℕ ↦ delta2CodingGain 4 2 4 L) Filter.atTop (nhds 0) :=
  ⟨by rw [indexBits_def]; decide, by rw [modBits_def]; decide,
   by rw [totalBits_def, indexBits_def, symbolBits_def, modBits_def]; decide,
   by rw [powerAllocRatio_def]; norm_num, by rw [lambda1Param_def, rhoParam_four]; norm_num,
   by rw [lambda2Param_def, rhoParam_four]; norm_num,
   theorem1_ge_four_coding_gain_tendsto_zero (by decide) (by decide) (by decide),
   theorem3_ge_four_delta2_tendsto_zero (by decide) (by decide) (by decide)⟩
/-- Benchmark $(N, K, M, L) = (2, 1, 2, 8)$ (BPSK): bit allocations and positive large-$L$ coding
gains $10 \log_{10} 2$ (perfect CSI) and $10 \log_{10}(4 / 3)$ (MMSE CSI). -/
theorem benchmark_N2_K1_M2_L8 :
    indexBits 2 1 = 1 ∧ modBits 2 = 1 ∧ totalBits 2 1 2 = 2 ∧
      powerAllocRatio 2 1 = 2 ∧ lambda1Param 2 = 2 ∧ lambda2Param 2 1 2 = 4 / 3 ∧
      Filter.Tendsto (fun L : ℕ ↦ delta1CodingGain 2 1 2 L)
        Filter.atTop (nhds (10 * Real.logb 10 2)) ∧
      Filter.Tendsto (fun L : ℕ ↦ delta2CodingGain 2 1 2 L)
        Filter.atTop (nhds (10 * Real.logb 10 (4 / 3))) := by
  refine ⟨by rw [indexBits_def]; decide, by rw [modBits_def]; decide,
    by rw [totalBits_def, indexBits_def, symbolBits_def, modBits_def]; decide,
    by rw [powerAllocRatio_def]; norm_num, by rw [lambda1Param_def, rhoParam_two]; norm_num,
    by rw [lambda2Param_def, rhoParam_two]; norm_num,
    theorem1_bpsk_coding_gain_tendsto (by decide) (by decide), ?_⟩
  convert theorem3_bpsk_coding_gain_tendsto (N := 2) (K := 1) (by decide) (by decide) using 3
  norm_num
/-- Benchmark $(N, K, M, L) = (4, 3, 4, 8)$ (QPSK): bit allocations and large-$L$ convergence of
$\eta_2$ and $\Delta_2$ to $0$. -/
theorem benchmark_N4_K3_M4_L8 :
    indexBits 4 3 = 2 ∧ modBits 4 = 2 ∧ totalBits 4 3 4 = 8 ∧ lambda2Param 4 3 4 = 5 / 7 ∧
      Filter.Tendsto (fun L : ℕ ↦ eta2Param 4 3 4 L) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L : ℕ ↦ delta2CodingGain 4 3 4 L) Filter.atTop (nhds 0) :=
  ⟨by rw [indexBits_def]; decide, by rw [modBits_def]; decide,
   by rw [totalBits_def, indexBits_def, symbolBits_def, modBits_def]; decide,
   by rw [lambda2Param_def, rhoParam_four]; norm_num,
   theorem3_ge_four_eta2_tendsto_zero (by decide) (by decide) (by decide),
   theorem3_ge_four_delta2_tendsto_zero (by decide) (by decide) (by decide)⟩
/-- Benchmark $(N, K, M, L) = (4, 2, 8, 4)$ (8-PSK): bit allocations and large-$L$ convergence of
$\eta_1$ and $\eta_2$ to $0$. -/
theorem benchmark_N4_K2_M8_L4 :
    indexBits 4 2 = 2 ∧ modBits 8 = 3 ∧ totalBits 4 2 8 = 8 ∧ lambda1Param 8 < 3 / 10 ∧
      Filter.Tendsto (fun L : ℕ ↦ eta1Param 4 2 8 L) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (fun L : ℕ ↦ eta2Param 4 2 8 L) Filter.atTop (nhds 0) := by
  obtain ⟨hle, hlt⟩ := theorem1_ge_eight_lambda1_bound (M := 8) le_rfl
  exact ⟨by rw [indexBits_def]; decide, by rw [modBits_def]; decide,
    by rw [totalBits_def, indexBits_def, symbolBits_def, modBits_def]; decide,
    lt_of_le_of_lt hle hlt,
    theorem1_ge_eight_eta1_tendsto_zero (by decide) (by decide) le_rfl,
    theorem3_ge_four_eta2_tendsto_zero (by decide) (by decide) (by decide)⟩

end Papers.arxiv_2207_14459

end
