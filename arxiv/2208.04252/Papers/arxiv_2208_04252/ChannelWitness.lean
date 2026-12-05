module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Hao Xu, Xujie Zang,
   Hongwen Yang, "Capacity Scaling Law in Massive MIMO with Antenna Selection", arXiv:2208.04252
   (v1), https://arxiv.org/abs/2208.04252. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2208_04252.CapacityScalingLaw
public import Papers.arxiv_2208_04252.GaussianApproximation
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Exact Eq. (17) Mean Convergence and Complex Nakagami-$m$ MIMO Channel Witness

This module completes the formalization of Chongjun Ouyang, Hao Xu, Xujie Zang, and Hongwen Yang,
*Capacity Scaling Law in Massive MIMO with Antenna Selection* (`arXiv:2208.04252v1`) in two ways:

1. **Unconditional Proof of Section III-B Equation (17)**:
   Lines 180–183 of `conference_101719.tex` state
   $\lim_{N \to \infty} \mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} =$
   $\mathbb{E}\{\mathcal{R}_{\mathrm{a}}\}$ by invoking Lemma 1. Using exact incomplete-Gamma tail
   bounds and block-partition concentration on the true Nakagami-$m$ / $\mathrm{Gamma}(m_k, m_k)$
   order statistics, we prove unconditionally
   that $\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} - \bar{\mathcal{R}}(N) \to 0$
   (`tendsto_expectation_capacityUpperBound_sub_deterministicEquivalent`), and combine this with
   `tendsto_gaussianApproxMean_sub_deterministicEquivalent` to prove both
   $\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} - \mathbb{E}\{\mathcal{R}_{\mathrm{a}}\} \to 0$
   (`tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean`) and
   $\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} / \mathbb{E}\{\mathcal{R}_{\mathrm{a}}\} \to 1$
   (`tendsto_expectation_capacityUpperBound_div_gaussianApproxMean`).
2. **Polar Complex Nakagami-$m$ + Uniform $[0, 2\pi)$ Phase + AWGN MIMO Channel Witness**:
   Constructs the full canonical probability space `mimoSampleSpace K` with independent polar
   fading coefficients $h_{n,k} = R_{n,k} \exp(\mathrm{i}\Theta_{n,k})$ where
   $R_{n,k} \sim \mathrm{Nakagami}(m_k, 1)$ and $\Theta_{n,k} \sim \mathrm{Uniform}[0, 2\pi)$
   independently across all $(n, k) \in \mathbb{N} \times \mathrm{Fin}\,K$, couples it with
   circularly symmetric complex Gaussian inputs $\mathbf{x} \sim \mathcal{CN}(\mathbf{0},
   \mathbf{I}_K)$ and AWGN $\mathbf{n} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_N)$ on
   `uplinkSampleSpace K N`, and instantiates all scaling laws in `mimo_capacity_scaling_witness`
   and `mimo_benchmark_K4_L8`.

## Main declarations

- `tendsto_integral_userCapacityBound_sub_userDeterministicEquivalent`,
  `tendsto_expectation_capacityUpperBound_sub_deterministicEquivalent`,
  `tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean`,
  `tendsto_expectation_capacityUpperBound_div_gaussianApproxMean`: exact Eq. (17) mean
  convergence $\mathbb{E}\{\mathcal{R}_{\mathrm{u}}\} - \mathbb{E}\{\mathcal{R}_{\mathrm{a}}\}
  \to 0$ and ratio limit $1$.
- `mimoSampleSpace`, `mimoMeasure`, `isProbabilityMeasure_mimoMeasure`, `mimoFadingProcess`,
  `hasLaw_norm_mimoFadingProcess`, `hasLaw_phase_mimoFadingProcess`,
  `ae_phase_mem_Ico_mimoFadingProcess`, `hasLaw_normSq_mimoFadingProcess`,
  `indepFun_mag_phase_mimoFadingProcess`, `iIndepFun_mimoFadingProcess`,
  `iIndepFun_normSq_mimoFadingProcess`: polar complex Nakagami-$m$ channel process.
- `uplinkSampleSpace`, `uplinkChannelMeasure`, `isProbabilityMeasure_uplinkChannelMeasure`,
  `hasLaw_uplinkInput_snd`, `hasLaw_uplinkNoise_snd`, `integral_uplinkInput_snd_mul_conj`,
  `integral_uplinkNoise_snd_mul_conj`, `integral_uplinkSignal_witness_eq_zero`: full uplink
  system-model witness (Section II-A Eqs. (1)–(3)).
- `mimo_capacity_scaling_witness`, `mimo_benchmark_K4_L8`: multiuser capacity scaling witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti Asymptotics Matrix
open scoped Topology ENNReal Matrix

namespace Papers.arxiv_2208_04252

/-! ### Section 1: Exact Mean Convergence for Section III-B Equation (17) -/

private lemma tendsto_log_log_div_log_zero :
    Tendsto (fun N : ℕ ↦ log (log (N : ℝ)) / log (N : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ log x ^ 1 / (1 * x + 0)) atTop (𝓝 0) :=
    Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
    h1.comp tendsto_log_natCast_atTop

private lemma log_one_add_le_self_real {u : ℝ} (hu : 0 ≤ u) : log (1 + u) ≤ u := by
  simpa only [log_exp] using
    log_le_log (by linarith) (by linarith [Real.add_one_le_exp u] : 1 + u ≤ exp u)

/-- Unconditional single-user deterministic-equivalent mean convergence: for `0 < m_k`,
`0 < ρ_u`, `0 < β_k`, `0 < L`, and an i.i.d. sequence `X n ~ gammaMeasure m_k m_k`,
`E[userCapacityBound ρ_u β_k (X ↾ Fin N) L] - userDeterministicEquivalent ρ_u β_k m_k L N → 0`
as `N → ∞`. -/
theorem tendsto_integral_userCapacityBound_sub_userDeterministicEquivalent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {m_k ρ_u β_k : ℝ} (hm_k : 0 < m_k) (hρ : 0 < ρ_u) (hβ_k : 0 < β_k)
    (hindep : iIndepFun X P) (hX : ∀ n : ℕ, HasLaw (X n) (gammaMeasure m_k m_k) P)
    {L : ℕ} (hL : 0 < L) :
    Tendsto (fun N : ℕ ↦
        (∫ ω, userCapacityBound ρ_u β_k (fun i : Fin N ↦ X i ω) L ∂P) -
          userDeterministicEquivalent ρ_u β_k m_k L N)
      atTop (𝓝 0) := by
  let a : ℝ := ρ_u * β_k
  let c : ℝ := a * ((L : ℝ) / m_k)
  have ha : 0 < a := mul_pos hρ hβ_k
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.2 hL
  have hc : 0 < c := mul_pos ha (div_pos hL_pos hm_k)
  have hG_pos : 0 < Gamma m_k := Gamma_pos_of_pos hm_k
  let D (N : ℕ) : ℝ := userDeterministicEquivalent ρ_u β_k m_k L N
  -- Upper threshold `t N` with `m_k * t N = log N + (m_k + 1) * log (log N)`
  let y (N : ℕ) : ℝ := log (N : ℝ) + (m_k + 1) * log (log (N : ℝ))
  let t (N : ℕ) : ℝ := y N / m_k
  let Z (N : ℕ) (ω : Ω) : ℝ :=
    max (topLSum (fun i : Fin N ↦ X i ω) L - (L : ℝ) * t N) 0 / ((L : ℝ) * t N * log 2)
  have hy_div : Tendsto (fun N : ℕ ↦ y N / log (N : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun N : ℕ ↦ 1 + (m_k + 1) * (log (log (N : ℝ)) / log (N : ℝ)))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := m_k + 1)).mul tendsto_log_log_div_log_zero)
    refine hlim.congr' ?_
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with N hN
    have hlog_ne : log (N : ℝ) ≠ 0 := (zero_lt_one.trans hN).ne'
    dsimp only [y]; field_simp [hlog_ne]
  have hy_atTop : Tendsto y atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_log_natCast_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
      hy_div.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hlogN hdiv
    have hlog_pos : 0 < log (N : ℝ) := zero_lt_one.trans hlogN
    exact ((lt_div_iff₀ hlog_pos).1 hdiv).le
  have ht_atTop : Tendsto t atTop atTop := hy_atTop.atTop_div_const hm_k
  have hdiff_up : Tendsto (fun N : ℕ ↦ logb 2 (1 + a * ((L : ℝ) * t N)) - D N) atTop (𝓝 0) := by
    have hu : Tendsto (fun N : ℕ ↦ (a * ((L : ℝ) * t N)) / (c * log (N : ℝ))) atTop (𝓝 1) := by
      refine hy_div.congr' ?_
      filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with N hN
      have hlog_ne : log (N : ℝ) ≠ 0 := (zero_lt_one.trans hN).ne'
      dsimp only [t, c]; field_simp [ha.ne', hL_pos.ne', hm_k.ne', hlog_ne]
    exact (tendsto_logb_one_add_sub_of_tendsto_div hc hu).congr fun N ↦ by
      simp only [D, userDeterministicEquivalent_def, a, c]
  have hZ_tend : Tendsto (fun N : ℕ ↦ ∫ ω, Z N ω ∂P) atTop (𝓝 0) := by
    let C_up : ℝ := 2 * (2 : ℝ) ^ m_k / (m_k * Gamma m_k)
    have hC_up_tend : Tendsto (fun N : ℕ ↦ C_up / log (N : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := C_up)).div_atTop tendsto_log_natCast_atTop
    have hden_atTop : Tendsto (fun N : ℕ ↦ (L : ℝ) * t N * log 2) atTop atTop :=
      (ht_atTop.const_mul_atTop hL_pos).atTop_mul_const (log_pos one_lt_two)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_up_tend ?_ ?_
    · filter_upwards [ht_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N htN
      exact integral_nonneg fun ω ↦ div_nonneg (le_max_right _ _) (by positivity)
    · filter_upwards [eventually_gt_atTop 1,
        tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
        hy_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        hy_div.eventually (eventually_lt_nhds one_lt_two),
        ((tendsto_upperIncompleteGamma_div_rpow_mul_exp_neg_atTop (m_k + 1)).comp
          hy_atTop).eventually (eventually_lt_nhds one_lt_two),
        hden_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
        with N hN1 hlog1 hy0 hy2 hgam hden1
      dsimp [Function.comp_def] at hgam
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hN1)
      have hlog_pos : 0 < log (N : ℝ) := zero_lt_one.trans hlog1
      have htN : 0 < t N := div_pos hy0 hm_k
      have h1 := (integral_max_topLSum_sub_le hm_k htN.le hX N L).1
      have hm_t : m_k * t N = y N := by dsimp only [t]; field_simp [hm_k.ne']
      rw [hm_t] at h1
      have hgam_den : 0 < (y N) ^ m_k * exp (-y N) :=
        mul_pos (rpow_pos_of_pos hy0 _) (exp_pos _)
      have hgam_le : upperIncompleteGamma (m_k + 1) (y N) ≤ 2 * (y N) ^ m_k * exp (-y N) := by
        rw [add_sub_cancel_right] at hgam
        exact ((div_lt_iff₀ hgam_den).1 hgam).le.trans_eq (by ring)
      have hy_le_2log : y N ≤ 2 * log (N : ℝ) := by linarith [(div_lt_iff₀ hlog_pos).1 hy2]
      have hrpow_le : (y N) ^ m_k ≤ (2 : ℝ) ^ m_k * (log (N : ℝ)) ^ m_k := by
        calc
          (y N) ^ m_k ≤ (2 * log (N : ℝ)) ^ m_k := rpow_le_rpow hy0.le hy_le_2log hm_k.le
          _ = (2 : ℝ) ^ m_k * (log (N : ℝ)) ^ m_k := mul_rpow zero_le_two hlog_pos.le
      have hexp_eq : exp (-y N) = (N : ℝ)⁻¹ * (log (N : ℝ)) ^ (-(m_k + 1)) := by
        have h1' : -y N = -log (N : ℝ) + log (log (N : ℝ)) * -(m_k + 1) := by dsimp [y]; ring
        rw [h1', exp_add, exp_neg, exp_log hN_pos, rpow_def_of_pos hlog_pos]
      have hprod_le : (N : ℝ) * upperIncompleteGamma (m_k + 1) (y N) ≤
          2 * (2 : ℝ) ^ m_k / log (N : ℝ) := by
        have hpow_simp : (log (N : ℝ)) ^ m_k * (log (N : ℝ)) ^ (-(m_k + 1)) =
            (log (N : ℝ))⁻¹ := by
          rw [← rpow_add hlog_pos, show m_k + -(m_k + 1) = -1 by ring, rpow_neg_one]
        calc
          (N : ℝ) * upperIncompleteGamma (m_k + 1) (y N) ≤
              (N : ℝ) * (2 * ((2 : ℝ) ^ m_k * (log (N : ℝ)) ^ m_k) *
                ((N : ℝ)⁻¹ * (log (N : ℝ)) ^ (-(m_k + 1)))) := by
            refine mul_le_mul_of_nonneg_left (hgam_le.trans ?_) hN_pos.le
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le zero_le_two) hexp_eq.le
              (exp_nonneg _) (by positivity)
          _ = 2 * (2 : ℝ) ^ m_k * ((N : ℝ) * (N : ℝ)⁻¹) *
                ((log (N : ℝ)) ^ m_k * (log (N : ℝ)) ^ (-(m_k + 1))) := by ring
          _ = 2 * (2 : ℝ) ^ m_k / log (N : ℝ) := by
            rw [mul_inv_cancel₀ hN_pos.ne', mul_one, hpow_simp, div_eq_mul_inv]
      dsimp only [Z]; rw [integral_div]
      refine (div_le_div_of_nonneg_right h1 (by positivity)).trans ?_
      have hdiv_le1 : (N : ℝ) * (upperIncompleteGamma (m_k + 1) (y N) / (m_k * Gamma m_k)) ≤
          C_up / log (N : ℝ) := by
        rw [← mul_div_assoc]
        refine (div_le_div_of_nonneg_right hprod_le (mul_pos hm_k hG_pos).le).trans_eq ?_
        dsimp only [C_up]; ring
      exact div_le_of_le_mul₀ (zero_le_one.trans hden1) (by positivity)
        (hdiv_le1.trans (le_mul_of_one_le_right (by positivity) hden1))
  -- Lower threshold `s N` with `m_k * s N = log N + (m_k - 2) * log (log N)`
  let y' (N : ℕ) : ℝ := log (N : ℝ) + (m_k - 2) * log (log (N : ℝ))
  let s (N : ℕ) : ℝ := y' N / m_k
  let p_bad (N : ℕ) : ℝ := P.real {ω | topLSum (fun i : Fin N ↦ X i ω) L ≤ (L : ℝ) * s N}
  have hy'_div : Tendsto (fun N : ℕ ↦ y' N / log (N : ℝ)) atTop (𝓝 1) := by
    have hlim : Tendsto (fun N : ℕ ↦ 1 + (m_k - 2) * (log (log (N : ℝ)) / log (N : ℝ)))
        atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := m_k - 2)).mul tendsto_log_log_div_log_zero)
    refine hlim.congr' ?_
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with N hN
    have hlog_ne : log (N : ℝ) ≠ 0 := (zero_lt_one.trans hN).ne'
    dsimp only [y']; field_simp [hlog_ne]
  have hy'_atTop : Tendsto y' atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_log_natCast_atTop.const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
      hy'_div.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with N hlogN hdiv
    have hlog_pos : 0 < log (N : ℝ) := zero_lt_one.trans hlogN
    exact ((lt_div_iff₀ hlog_pos).1 hdiv).le
  have hdiff_low : Tendsto (fun N : ℕ ↦ logb 2 (1 + a * ((L : ℝ) * s N)) - D N) atTop (𝓝 0) := by
    have hu : Tendsto (fun N : ℕ ↦ (a * ((L : ℝ) * s N)) / (c * log (N : ℝ))) atTop (𝓝 1) := by
      refine hy'_div.congr' ?_
      filter_upwards [tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ))] with N hN
      have hlog_ne : log (N : ℝ) ≠ 0 := (zero_lt_one.trans hN).ne'
      dsimp only [s, c]; field_simp [ha.ne', hL_pos.ne', hm_k.ne', hlog_ne]
    exact (tendsto_logb_one_add_sub_of_tendsto_div hc hu).congr fun N ↦ by
      simp only [D, userDeterministicEquivalent_def, a, c]
  have hblock_ratio : Tendsto
      (fun N : ℕ ↦ ((N / L : ℕ) : ℝ) * regularizedUpperGamma m_k (y' N) / log (N : ℝ))
      atTop (𝓝 (1 / ((L : ℝ) * Gamma m_k))) := by
    have hfac1 : Tendsto (fun N : ℕ ↦
        regularizedUpperGamma m_k (y' N) / ((y' N) ^ (m_k - 1) * exp (-y' N) / Gamma m_k))
        atTop (𝓝 1) := (tendsto_regularizedUpperGamma_div_atTop hm_k).comp hy'_atTop
    have hfac2 : Tendsto (fun N : ℕ ↦ (y' N / log (N : ℝ)) ^ (m_k - 1)) atTop (𝓝 1) := by
      simpa using hy'_div.rpow_const (Or.inl one_ne_zero)
    have hfac3 : Tendsto (fun N : ℕ ↦ ((N / L : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (L : ℝ))) := by
      have hlow : Tendsto (fun N : ℕ ↦ 1 / (L : ℝ) - 1 / (N : ℝ)) atTop (𝓝 (1 / (L : ℝ))) := by
        simpa using (tendsto_const_nhds (x := 1 / (L : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
        have hmod : N % L < L := Nat.mod_lt N hL
        have hdecomp : N = (N / L) * L + N % L := (Nat.div_add_mod' N L).symm
        have hreal : (N : ℝ) < ((N / L : ℕ) : ℝ) * (L : ℝ) + (L : ℝ) := by
          exact_mod_cast (by omega : N < (N / L) * L + L)
        rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hL_pos hN_pos]
        linarith
      · filter_upwards [eventually_gt_atTop 0] with N hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
        have hmul_le : ((N / L : ℕ) : ℝ) * (L : ℝ) ≤ (N : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self N L
        rw [div_le_div_iff₀ hN_pos hL_pos]; linarith
    have hprod := (((hfac1.mul hfac2).mul hfac3).mul (tendsto_const_nhds (x := (Gamma m_k)⁻¹)))
    have hlim_eq : 1 * 1 * (1 / (L : ℝ)) * (Gamma m_k)⁻¹ = 1 / ((L : ℝ) * Gamma m_k) := by ring
    rw [hlim_eq] at hprod; refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 1,
      tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
      hy'_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N hN1 hlog1 hy0
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (zero_lt_one.trans hN1)
    have hlog_pos : 0 < log (N : ℝ) := zero_lt_one.trans hlog1
    have hpow_pos : 0 < (y' N) ^ (m_k - 1) := rpow_pos_of_pos hy0 _
    have hexp_pos : 0 < exp (-y' N) := exp_pos _
    have hlog_pow_pos : 0 < (log (N : ℝ)) ^ (m_k - 1) := rpow_pos_of_pos hlog_pos _
    have hexp_eq : exp (-y' N) = (N : ℝ)⁻¹ * (log (N : ℝ)) ^ (-(m_k - 2)) := by
      have h1' : -y' N = -log (N : ℝ) + log (log (N : ℝ)) * -(m_k - 2) := by dsimp [y']; ring
      rw [h1', exp_add, exp_neg, exp_log hN_pos, rpow_def_of_pos hlog_pos]
    have hcancel : (N : ℝ) * (log (N : ℝ)) ^ (m_k - 1) * exp (-y' N) = log (N : ℝ) := by
      rw [hexp_eq]
      calc
        (N : ℝ) * (log (N : ℝ)) ^ (m_k - 1) * ((N : ℝ)⁻¹ * (log (N : ℝ)) ^ (-(m_k - 2))) =
            ((N : ℝ) * (N : ℝ)⁻¹) *
              ((log (N : ℝ)) ^ (m_k - 1) * (log (N : ℝ)) ^ (-(m_k - 2))) := by ring
        _ = 1 * (log (N : ℝ)) ^ (1 : ℝ) := by
          rw [mul_inv_cancel₀ hN_pos.ne', ← rpow_add hlog_pos,
            show (m_k - 1) + -(m_k - 2) = 1 by ring]
        _ = log (N : ℝ) := by rw [one_mul, rpow_one]
    rw [div_rpow hy0.le hlog_pos.le]
    calc
      regularizedUpperGamma m_k (y' N) / ((y' N) ^ (m_k - 1) * exp (-y' N) / Gamma m_k) *
          ((y' N) ^ (m_k - 1) / (log (N : ℝ)) ^ (m_k - 1)) *
          (((N / L : ℕ) : ℝ) / (N : ℝ)) * (Gamma m_k)⁻¹ =
          ((N / L : ℕ) : ℝ) * regularizedUpperGamma m_k (y' N) /
            ((N : ℝ) * (log (N : ℝ)) ^ (m_k - 1) * exp (-y' N)) := by
        field_simp [hG_pos.ne', hpow_pos.ne', hexp_pos.ne', hlog_pow_pos.ne', hN_pos.ne']
      _ = ((N / L : ℕ) : ℝ) * regularizedUpperGamma m_k (y' N) / log (N : ℝ) := by rw [hcancel]
  let c₀ : ℝ := 1 / (2 * (L : ℝ) * Gamma m_k)
  have hc₀ : 0 < c₀ := by positivity
  have hp_err_tend :
      Tendsto (fun N : ℕ ↦ p_bad N * logb 2 (1 + a * ((L : ℝ) * s N))) atTop (𝓝 0) := by
    let C_low : ℝ := (L : ℝ) * (2 * a * (L : ℝ) / (m_k * log 2))
    have hC_low_tend : Tendsto (fun N : ℕ ↦ C_low * (log (N : ℝ) * exp (-(c₀ * log (N : ℝ)))))
        atTop (𝓝 0) := by
      have hlog_exp :
          Tendsto (fun N : ℕ ↦ log (N : ℝ) * exp (-(c₀ * log (N : ℝ)))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, rpow_one, neg_mul] using
          (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c₀ hc₀).comp tendsto_log_natCast_atTop
      simpa using (tendsto_const_nhds (x := C_low)).mul hlog_exp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_low_tend ?_ ?_
    · filter_upwards [hy'_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N hy0
      have hs0 : 0 ≤ s N := (div_pos hy0 hm_k).le
      exact mul_nonneg measureReal_nonneg
        (logb_nonneg one_lt_two (by linarith [mul_nonneg ha.le (mul_nonneg hL_pos.le hs0)]))
    · filter_upwards [eventually_gt_atTop 1,
        tendsto_log_natCast_atTop.eventually (eventually_gt_atTop (1 : ℝ)),
        hy'_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        hy'_div.eventually (eventually_lt_nhds one_lt_two),
        hblock_ratio.eventually (eventually_gt_nhds (show c₀ < 1 / ((L : ℝ) * Gamma m_k) by
          dsimp only [c₀]
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith [hL_pos, hG_pos]))]
        with N hN1 hlog1 hy0 hy2 hc₀N
      have hlog_pos : 0 < log (N : ℝ) := zero_lt_one.trans hlog1
      have hs0 : 0 < s N := div_pos hy0 hm_k
      have hmb := (measureReal_topLSum_le_block_bound hm_k hindep hX hL N (s N))
      have hm_s : m_k * s N = y' N := by dsimp only [s]; field_simp [hm_k.ne']
      have hp_le1 : p_bad N ≤
          (L : ℝ) * exp (-((N / L : ℕ) : ℝ) * regularizedUpperGamma m_k (y' N)) := by
        have h1 := hmb.1.trans hmb.2
        rwa [hm_s] at h1
      have hc₀_le : c₀ * log (N : ℝ) ≤ ((N / L : ℕ) : ℝ) * regularizedUpperGamma m_k (y' N) :=
        ((lt_div_iff₀ hlog_pos).1 hc₀N).le
      have hp_le : p_bad N ≤ (L : ℝ) * exp (-(c₀ * log (N : ℝ))) := by
        refine hp_le1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hL_pos.le)
        linarith
      have hlogb_le : logb 2 (1 + a * ((L : ℝ) * s N)) ≤
          (2 * a * (L : ℝ) / (m_k * log 2)) * log (N : ℝ) := by
        have hy_le : y' N ≤ 2 * log (N : ℝ) := by linarith [(div_lt_iff₀ hlog_pos).1 hy2]
        have hs_le : s N ≤ 2 * log (N : ℝ) / m_k := by
          dsimp only [s]; exact div_le_div_of_nonneg_right hy_le hm_k.le
        have h1 : log (1 + a * ((L : ℝ) * s N)) ≤ a * ((L : ℝ) * s N) :=
          log_one_add_le_self_real (by positivity)
        have h2 : logb 2 (1 + a * ((L : ℝ) * s N)) ≤ (a * ((L : ℝ) * s N)) / log 2 :=
          div_le_div_of_nonneg_right h1 (log_pos one_lt_two).le
        refine h2.trans ?_
        calc
          (a * ((L : ℝ) * s N)) / log 2 ≤
              (a * ((L : ℝ) * (2 * log (N : ℝ) / m_k))) / log 2 := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hs_le hL_pos.le) ha.le) (log_pos one_lt_two).le
          _ = (2 * a * (L : ℝ) / (m_k * log 2)) * log (N : ℝ) := by ring
      have hlogb_nonneg : 0 ≤ logb 2 (1 + a * ((L : ℝ) * s N)) :=
        logb_nonneg one_lt_two (by linarith [mul_nonneg ha.le (mul_nonneg hL_pos.le hs0.le)])
      exact (mul_le_mul hp_le hlogb_le hlogb_nonneg (by positivity)).trans_eq (by
        dsimp only [C_low]; ring)
  have hlow_tend : Tendsto (fun N : ℕ ↦ logb 2 (1 + a * ((L : ℝ) * s N)) * (1 - p_bad N) - D N)
      atTop (𝓝 0) := by
    simpa only [sub_zero] using (hdiff_low.sub hp_err_tend).congr fun N ↦ by ring
  have hup_tend : Tendsto (fun N : ℕ ↦ (logb 2 (1 + a * ((L : ℝ) * t N)) - D N) + ∫ ω, Z N ω ∂P)
      atTop (𝓝 0) := by
    simpa only [add_zero] using hdiff_up.add hZ_tend
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tend hup_tend ?_ ?_
  · filter_upwards [hy'_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N hy0
    have hsN : 0 ≤ s N := (div_pos hy0 hm_k).le
    exact sub_le_sub_right (le_integral_userCapacityBound hm_k hρ.le hβ_k.le hsN hX N L) (D N)
  · filter_upwards [ht_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with N htN
    have hub := (integral_userCapacityBound_le_and_sq_le hm_k hρ.le hβ_k.le htN hX N hL).1
    linarith

/-- Unconditional multiuser deterministic-equivalent mean convergence: for `0 < ρ_u`,
`∀ k, 0 < β k`, `∀ k, 0 < m k`, `0 < L`, and independent gamma fading power gains
`Complex.normSq (H n k ·) ~ gammaMeasure (m k) (m k)`,
`E[capacityUpperBound ρ_u (H_N) β L] - deterministicEquivalent ρ_u β m L N → 0` as `N → ∞`. -/
theorem tendsto_expectation_capacityUpperBound_sub_deterministicEquivalent
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) :
    Tendsto (fun N : ℕ ↦
        (∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P) -
          deterministicEquivalent ρ_u β m L N)
      atTop (𝓝 0) := by
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin K)) fun k _ ↦
    tendsto_integral_userCapacityBound_sub_userDeterministicEquivalent
      (hm k) hρ (hβ k) (hindep k) (hH k) hL
  simp only [Finset.sum_const, smul_zero] at hsum
  refine hsum.congr fun N ↦ ?_
  have hint : ∀ k : Fin K, Integrable (fun ω ↦ userCapacityBound ρ_u (β k)
      (fun i : Fin N ↦ Complex.normSq (H i k ω)) L) P := fun k ↦
    (memLp_userCapacityBound (hm k) hρ.le (hβ k).le (hH k) N L).integrable one_le_two
  have hcap : (fun ω ↦ capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L) =
      fun ω ↦ ∑ k : Fin K, userCapacityBound ρ_u (β k)
        (fun i : Fin N ↦ Complex.normSq (H i k ω)) L := by
    ext ω; simp [capacityUpperBound_def, userChannelGainSq_def]
  rw [hcap, integral_finsetSum Finset.univ fun k _ ↦ hint k, deterministicEquivalent_def,
    ← Finset.sum_sub_distrib]

/-- **Mean difference convergence of the sum-rate capacity upper bound and Gaussian
approximation**: for `0 < ρ_u`, `∀ k, 0 < β k`, `∀ k, 0 < m k`, `0 < L`, and independent
Nakagami-$m$ channel entries, `E[capacityUpperBound ρ_u (H_N) β L] - gaussianApproxMean ρ_u β m L N
→ 0` as `N → ∞`. -/
theorem tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) :
    Tendsto (fun N : ℕ ↦
        (∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P) -
          gaussianApproxMean ρ_u β m L N)
      atTop (𝓝 0) := by
  have hdiff :=
    (tendsto_expectation_capacityUpperBound_sub_deterministicEquivalent hρ hβ hm hL hindep hH).sub
      (tendsto_gaussianApproxMean_sub_deterministicEquivalent hL hρ hβ hm)
  simpa only [sub_zero] using hdiff.congr fun N ↦ by ring

/-- **Mean ratio convergence of the sum-rate capacity upper bound and Gaussian approximation**:
for `0 < K`, `0 < L`, `0 < ρ_u`, `∀ k, 0 < β k`, `∀ k, 0 < m k`, and independent Nakagami-$m$
channel entries, `E[capacityUpperBound ρ_u (H_N) β L] / gaussianApproxMean ρ_u β m L N → 1` as
`N → ∞`. -/
theorem tendsto_expectation_capacityUpperBound_div_gaussianApproxMean
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {K : ℕ} [NeZero K] {H : ℕ → Fin K → Ω → ℂ} {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L)
    (hindep : ∀ k : Fin K, iIndepFun (fun n ω ↦ Complex.normSq (H n k ω)) P)
    (hH : ∀ (k : Fin K) (n : ℕ),
      HasLaw (fun ω ↦ Complex.normSq (H n k ω)) (gammaMeasure (m k) (m k)) P) :
    Tendsto (fun N : ℕ ↦
        (∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P) /
          gaussianApproxMean ρ_u β m L N)
      atTop (𝓝 1) := by
  have hK : 0 < K := NeZero.pos K
  have hRu_div : Tendsto (fun N : ℕ ↦
        (∫ ω, capacityUpperBound ρ_u (of fun (i : Fin N) k ↦ H i k ω) β L ∂P) /
          deterministicEquivalent ρ_u β m L N) atTop (𝓝 1) := by
    refine (tendsto_expectation_capacityUpperBound_div hρ hβ hm hL hindep hH).congr fun N ↦ ?_
    congr 1; rw [deterministicEquivalent_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [userDeterministicEquivalent_def]; congr 3; ring
  have hRa_div := tendsto_gaussianApproxMean_div_deterministicEquivalent hK hL hρ hβ hm
  have hquot := hRu_div.div hRa_div one_ne_zero
  rw [div_one] at hquot; refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with N hN
  have hD_ne : deterministicEquivalent ρ_u β m L N ≠ 0 :=
    (deterministicEquivalent_pos hK hρ hβ hm hL hN).ne'
  dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hD_ne]

/-! ### Section 2: Polar Complex Nakagami-$m$ + Uniform $[0, 2\pi)$ Phase + AWGN Witness -/

/-- Canonical infinite-array multiuser sample space `(ℕ × Fin K) → ℝ × ℝ`, pairing a Nakagami-$m$
fading magnitude coordinate with a uniform `[0, 2π)` phase coordinate at every antenna-user pair
`(n, k)`. -/
abbrev mimoSampleSpace (K : ℕ) : Type := (ℕ × Fin K) → ℝ × ℝ

/-- Canonical infinite-product probability measure on `mimoSampleSpace K` whose `(n, k)` factor is
the product of `nakagamiMeasure (m k) 1` and `uniformMeasure 0 (2 * π)`. -/
def mimoMeasure {K : ℕ} (m : Fin K → ℝ) : Measure (mimoSampleSpace K) :=
  Measure.infinitePi fun p : ℕ × Fin K ↦
    (TauCeti.Probability.nakagamiMeasure (m p.2) 1).prod
      (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))

/-- Definitional expansion of `mimoMeasure`. -/
theorem mimoMeasure_def {K : ℕ} (m : Fin K → ℝ) :
    mimoMeasure m = Measure.infinitePi fun p : ℕ × Fin K ↦
      (TauCeti.Probability.nakagamiMeasure (m p.2) 1).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) := by rfl

private lemma instIsProbabilityMeasure_mimoFactor {K : ℕ} {m : Fin K → ℝ}
    (hm : ∀ k, 0 < m k) (p : ℕ × Fin K) :
    IsProbabilityMeasure ((TauCeti.Probability.nakagamiMeasure (m p.2) 1).prod
      (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hm p.2) zero_lt_one
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by positivity : (0 : ℝ) < 2 * Real.pi)
  infer_instance

/-- For positive Nakagami-$m$ shape parameters `∀ k, 0 < m k`, `mimoMeasure m` is a probability
measure on `mimoSampleSpace K`. -/
theorem isProbabilityMeasure_mimoMeasure {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k) :
    IsProbabilityMeasure (mimoMeasure m) := by
  let _ := instIsProbabilityMeasure_mimoFactor hm
  rw [mimoMeasure_def]; infer_instance

/-- Canonical polar complex small-scale fast-fading process
$h_{n,k}(\omega) = R_{n,k}(\omega)\exp(\mathrm{i}\Theta_{n,k}(\omega))$ on `mimoSampleSpace K`,
where $R_{n,k}(\omega) = (\omega(n, k))_1$ and $\Theta_{n,k}(\omega) = (\omega(n, k))_2$. -/
def mimoFadingProcess (K : ℕ) (n : ℕ) (k : Fin K) (ω : mimoSampleSpace K) : ℂ :=
  ((ω (n, k)).1 : ℂ) * Complex.exp (Complex.I * ((ω (n, k)).2 : ℂ))

/-- Definitional expansion of `mimoFadingProcess`. -/
theorem mimoFadingProcess_def (K : ℕ) (n : ℕ) (k : Fin K) (ω : mimoSampleSpace K) :
    mimoFadingProcess K n k ω =
      ((ω (n, k)).1 : ℂ) * Complex.exp (Complex.I * ((ω (n, k)).2 : ℂ)) := by rfl

/-- Measurability of `mimoFadingProcess K n k`. -/
@[fun_prop]
theorem measurable_mimoFadingProcess (K : ℕ) (n : ℕ) (k : Fin K) :
    Measurable (mimoFadingProcess K n k) := by
  rw [funext (mimoFadingProcess_def K n k)]; fun_prop

/-- Squared magnitude of `mimoFadingProcess`: $|h_{n,k}(\omega)|^2 = R_{n,k}(\omega)^2$. -/
@[simp, grind =]
theorem normSq_mimoFadingProcess (K : ℕ) (n : ℕ) (k : Fin K) (ω : mimoSampleSpace K) :
    Complex.normSq (mimoFadingProcess K n k ω) = ((ω (n, k)).1) ^ 2 := by
  rw [mimoFadingProcess_def, map_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    mul_comm Complex.I ((ω (n, k)).2 : ℂ), Complex.norm_exp_ofReal_mul_I, one_pow, mul_one, ← sq]

/-- Euclidean modulus of `mimoFadingProcess`: $\|h_{n,k}(\omega)\| = |R_{n,k}(\omega)|$. -/
theorem norm_mimoFadingProcess_eq_abs (K : ℕ) (n : ℕ) (k : Fin K) (ω : mimoSampleSpace K) :
    ‖mimoFadingProcess K n k ω‖ = |(ω (n, k)).1| := by
  rw [mimoFadingProcess_def, norm_mul, Complex.norm_real,
    mul_comm Complex.I ((ω (n, k)).2 : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs]

private lemma hasLaw_eval_mimoMeasure {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (n : ℕ) (k : Fin K) :
    HasLaw (fun ω : mimoSampleSpace K ↦ ω (n, k))
      ((TauCeti.Probability.nakagamiMeasure (m k) 1).prod
        (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (mimoMeasure m) := by
  let _ := instIsProbabilityMeasure_mimoFactor hm
  rw [mimoMeasure_def]
  exact (measurePreserving_eval_infinitePi
    (fun p : ℕ × Fin K ↦ (TauCeti.Probability.nakagamiMeasure (m p.2) 1).prod
      (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi))) (n, k)).hasLaw

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the radial coordinate `(ω (n, k)).1` has law
`nakagamiMeasure (m k) 1`. -/
theorem hasLaw_mag_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (k : Fin K) (n : ℕ) :
    HasLaw (fun ω : mimoSampleSpace K ↦ (ω (n, k)).1)
      (TauCeti.Probability.nakagamiMeasure (m k) 1) (mimoMeasure m) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hm k) zero_lt_one
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by positivity : (0 : ℝ) < 2 * Real.pi)
  exact measurePreserving_fst.fun_comp_hasLaw (hasLaw_eval_mimoMeasure hm n k)

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the fading amplitude `‖mimoFadingProcess K n k ω‖`
has law `nakagamiMeasure (m k) 1`. -/
theorem hasLaw_norm_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (k : Fin K) (n : ℕ) :
    HasLaw (fun ω : mimoSampleSpace K ↦ ‖mimoFadingProcess K n k ω‖)
      (TauCeti.Probability.nakagamiMeasure (m k) 1) (mimoMeasure m) := by
  have hmag := hasLaw_mag_mimoFadingProcess hm k n
  refine hmag.congr ?_
  have hae_pos : ∀ᵐ ω ∂(mimoMeasure m), 0 < (ω (n, k)).1 :=
    (hmag.ae_iff (measurable_const.lt measurable_id)).2
      (TauCeti.Probability.ae_pos_nakagamiMeasure (m k) 1)
  filter_upwards [hae_pos] with ω hω
  rw [norm_mimoFadingProcess_eq_abs, abs_of_pos hω]

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the phase coordinate `(ω (n, k)).2` has law
`uniformMeasure 0 (2 * π)`. -/
theorem hasLaw_phase_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (k : Fin K) (n : ℕ) :
    HasLaw (fun ω : mimoSampleSpace K ↦ (ω (n, k)).2)
      (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) (mimoMeasure m) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hm k) zero_lt_one
  let _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure
    (by positivity : (0 : ℝ) < 2 * Real.pi)
  exact measurePreserving_snd.fun_comp_hasLaw (hasLaw_eval_mimoMeasure hm n k)

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the phase coordinate `(ω (n, k)).2` lies almost surely
in the half-open interval `[0, 2π)`. -/
theorem ae_phase_mem_Ico_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (k : Fin K) (n : ℕ) :
    ∀ᵐ ω ∂(mimoMeasure m), (ω (n, k)).2 ∈ Set.Ico 0 (2 * Real.pi) := by
  have hlaw := hasLaw_phase_mimoFadingProcess hm k n
  have hae_ioc : ∀ᵐ θ ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi),
      θ ∈ Set.Ioc 0 (2 * Real.pi) :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  have hnull : TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) {2 * Real.pi} = 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply]
    have hvol : volume ({2 * Real.pi} ∩ Set.Ioc 0 (2 * Real.pi)) = 0 :=
      le_antisymm ((measure_mono Set.inter_subset_left).trans_eq Real.volume_singleton)
        zero_le
    rw [hvol, mul_zero]
  have hae_ne : ∀ᵐ θ ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi), θ ≠ 2 * Real.pi := by
    rw [ae_iff]; simpa only [not_not, Set.ofPred_eq_eq_singleton] using hnull
  have hae_ico : ∀ᵐ θ ∂TauCeti.Probability.uniformMeasure 0 (2 * Real.pi),
      θ ∈ Set.Ico 0 (2 * Real.pi) := by
    filter_upwards [hae_ioc, hae_ne] with θ hθ hne
    exact ⟨hθ.1.le, lt_of_le_of_ne hθ.2 hne⟩
  rw [← hlaw.map_eq] at hae_ico
  exact ae_of_ae_map hlaw.aemeasurable hae_ico

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the squared magnitude
`Complex.normSq (mimoFadingProcess K n k ω)` has law `gammaMeasure (m k) (m k)`. -/
theorem hasLaw_normSq_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (k : Fin K) (n : ℕ) :
    HasLaw (fun ω : mimoSampleSpace K ↦ Complex.normSq (mimoFadingProcess K n k ω))
      (gammaMeasure (m k) (m k)) (mimoMeasure m) := by
  have hsq : HasLaw (fun ω : mimoSampleSpace K ↦ ((ω (n, k)).1) ^ 2)
      (gammaMeasure (m k) (m k)) (mimoMeasure m) := by
    simpa only [div_one] using
      TauCeti.Probability.hasLaw_gammaMeasure_of_hasLaw_nakagamiMeasure
        (hm k) zero_lt_one (hasLaw_mag_mimoFadingProcess hm k n)
  exact hsq.congr (ae_of_all _ fun ω ↦ normSq_mimoFadingProcess K n k ω)

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the Nakagami-$m_k$ fading magnitude `(ω (n, k)).1`
and the uniform `[0, 2π)` phase `(ω (n, k)).2` at entry `(n, k)` are independent. -/
theorem indepFun_mag_phase_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (k : Fin K) (n : ℕ) :
    IndepFun (fun ω : mimoSampleSpace K ↦ (ω (n, k)).1) (fun ω ↦ (ω (n, k)).2)
      (mimoMeasure m) := by
  let _ : IsProbabilityMeasure (mimoMeasure m) := isProbabilityMeasure_mimoMeasure hm
  exact (indepFun_iff_hasLaw_prodMk_prod (hasLaw_mag_mimoFadingProcess hm k n)
    (hasLaw_phase_mimoFadingProcess hm k n)).2 (hasLaw_eval_mimoMeasure hm n k)

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the full family of complex channel entries
`mimoFadingProcess K p.1 p.2` is mutually independent across all `(n, k) : ℕ × Fin K`. -/
theorem iIndepFun_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k) :
    iIndepFun (fun p : ℕ × Fin K ↦ fun ω : mimoSampleSpace K ↦ mimoFadingProcess K p.1 p.2 ω)
      (mimoMeasure m) := by
  let _ := instIsProbabilityMeasure_mimoFactor hm
  rw [mimoMeasure_def]
  exact iIndepFun_infinitePi
    (X := fun (_ : ℕ × Fin K) (z : ℝ × ℝ) ↦ (z.1 : ℂ) * Complex.exp (Complex.I * (z.2 : ℂ)))
    (fun _ ↦ by fun_prop)

/-- Under `mimoMeasure m` (`∀ k, 0 < m k`), the fading power sequence
`n ↦ Complex.normSq (mimoFadingProcess K n k ω)` is mutually independent across antennas `n : ℕ`
for every user `k : Fin K`. -/
theorem iIndepFun_normSq_mimoFadingProcess {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (k : Fin K) :
    iIndepFun (fun n (ω : mimoSampleSpace K) ↦ Complex.normSq (mimoFadingProcess K n k ω))
      (mimoMeasure m) := by
  have hsq : iIndepFun (fun p : ℕ × Fin K ↦
      fun ω : mimoSampleSpace K ↦ Complex.normSq (mimoFadingProcess K p.1 p.2 ω))
      (mimoMeasure m) :=
    (iIndepFun_mimoFadingProcess hm).comp (fun _ ↦ Complex.normSq) (fun _ ↦ by fun_prop)
  have hinj : Function.Injective (fun n : ℕ ↦ (n, k)) := fun _ _ h ↦ (Prod.ext_iff.1 h).1
  exact hsq.precomp hinj

/-- Full uplink sample space `mimoSampleSpace K × (Fin K → ℂ) × (Fin N → ℂ)` combining the
small-scale Nakagami-$m$ fading array, the transmitted symbol vector $\mathbf{x} \in \mathbb{C}^K$,
and the receive AWGN vector $\mathbf{n} \in \mathbb{C}^N$. -/
abbrev uplinkSampleSpace (K N : ℕ) : Type := mimoSampleSpace K × (Fin K → ℂ) × (Fin N → ℂ)

/-- Canonical product probability measure `(mimoMeasure m).prod ((uplinkInputMeasure K).prod
(uplinkNoiseMeasure N σ_sq))` on `uplinkSampleSpace K N`. -/
def uplinkChannelMeasure {K : ℕ} (m : Fin K → ℝ) (N : ℕ) (σ_sq : ℝ) :
    Measure (uplinkSampleSpace K N) :=
  (mimoMeasure m).prod ((uplinkInputMeasure K).prod (uplinkNoiseMeasure N σ_sq))

/-- Definitional expansion of `uplinkChannelMeasure`. -/
theorem uplinkChannelMeasure_def {K : ℕ} (m : Fin K → ℝ) (N : ℕ) (σ_sq : ℝ) :
    uplinkChannelMeasure m N σ_sq =
      (mimoMeasure m).prod ((uplinkInputMeasure K).prod (uplinkNoiseMeasure N σ_sq)) := by rfl

/-- For positive Nakagami-$m$ shape parameters `∀ k, 0 < m k`, `uplinkChannelMeasure m N σ_sq`
is a probability measure on `uplinkSampleSpace K N`. -/
theorem isProbabilityMeasure_uplinkChannelMeasure {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (N : ℕ) (σ_sq : ℝ) :
    IsProbabilityMeasure (uplinkChannelMeasure m N σ_sq) := by
  let _ : IsProbabilityMeasure (mimoMeasure m) := isProbabilityMeasure_mimoMeasure hm
  rw [uplinkChannelMeasure_def]; infer_instance

/-- On `uplinkSampleSpace K N` with `uplinkChannelMeasure m N σ_sq`, the transmitted symbol vector
`ω ↦ ω.2.1` has law `uplinkInputMeasure K`. -/
theorem hasLaw_uplinkInput_snd {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k) (N : ℕ) (σ_sq : ℝ) :
    HasLaw (fun ω : uplinkSampleSpace K N ↦ ω.2.1) (uplinkInputMeasure K)
      (uplinkChannelMeasure m N σ_sq) := by
  let _ : IsProbabilityMeasure (mimoMeasure m) := isProbabilityMeasure_mimoMeasure hm
  rw [uplinkChannelMeasure_def]
  exact (measurePreserving_fst.comp measurePreserving_snd).hasLaw

/-- On `uplinkSampleSpace K N` with `uplinkChannelMeasure m N σ_sq`, the AWGN vector
`ω ↦ ω.2.2` has law `uplinkNoiseMeasure N σ_sq`. -/
theorem hasLaw_uplinkNoise_snd {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k) (N : ℕ) (σ_sq : ℝ) :
    HasLaw (fun ω : uplinkSampleSpace K N ↦ ω.2.2) (uplinkNoiseMeasure N σ_sq)
      (uplinkChannelMeasure m N σ_sq) := by
  let _ : IsProbabilityMeasure (mimoMeasure m) := isProbabilityMeasure_mimoMeasure hm
  rw [uplinkChannelMeasure_def]
  exact (measurePreserving_snd.comp measurePreserving_snd).hasLaw

/-- On `uplinkSampleSpace K N`, the transmitted symbol vector has identity covariance matrix
$\mathbb{E}[\mathbf{x}\mathbf{x}^{\mathsf{H}}] = \mathbf{I}_K$. -/
theorem integral_uplinkInput_snd_mul_conj {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (N : ℕ) (σ_sq : ℝ) (i j : Fin K) :
    ∫ ω : uplinkSampleSpace K N, ω.2.1 i * star (ω.2.1 j) ∂uplinkChannelMeasure m N σ_sq =
      (1 : Matrix (Fin K) (Fin K) ℂ) i j :=
  integral_mul_conj_of_hasLaw_uplinkInput (hasLaw_uplinkInput_snd hm N σ_sq) i j

/-- On `uplinkSampleSpace K N` with $\sigma^2 \ge 0$, the AWGN vector has covariance matrix
$\mathbb{E}[\mathbf{n}\mathbf{n}^{\mathsf{H}}] = \sigma^2 \mathbf{I}_N$. -/
theorem integral_uplinkNoise_snd_mul_conj {K : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (N : ℕ) {σ_sq : ℝ} (hσ : 0 ≤ σ_sq) (i j : Fin N) :
    ∫ ω : uplinkSampleSpace K N, ω.2.2 i * star (ω.2.2 j) ∂uplinkChannelMeasure m N σ_sq =
      ((σ_sq : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) i j :=
  integral_mul_conj_of_hasLaw_uplinkNoise hσ (hasLaw_uplinkNoise_snd hm N σ_sq) i j

/-- Conditional on any fixed channel matrix `H : Matrix (Fin N) (Fin K) ℂ`, the received uplink
signal `uplinkSignal p_u (channelMatrix H β) ω.2.1 ω.2.2` on `uplinkSampleSpace K N` has
mean `0`. -/
theorem integral_uplinkSignal_witness_eq_zero {K N : ℕ} {m : Fin K → ℝ} (hm : ∀ k, 0 < m k)
    (p_u σ_sq : ℝ) (H : Matrix (Fin N) (Fin K) ℂ) (β : Fin K → ℝ) :
    ∫ ω : uplinkSampleSpace K N,
        uplinkSignal p_u (channelMatrix H β) ω.2.1 ω.2.2 ∂uplinkChannelMeasure m N σ_sq = 0 :=
  integral_uplinkSignal_eq_zero p_u σ_sq (channelMatrix H β)
    (hasLaw_uplinkInput_snd hm N σ_sq) (hasLaw_uplinkNoise_snd hm N σ_sq)

/-- **Unconditional Multiuser Massive MIMO Capacity Scaling Witness** on the polar complex
Nakagami-$m$ + uniform `[0, 2π)` phase channel space `mimoSampleSpace K`, establishing the
probability law, full complex entrywise independence, Nakagami-$m_k$ magnitudes, uniform `[0, 2π)`
phases, mean ratio and SCV limits, difference and ratio convergence to `gaussianApproxMean`,
almost-sure deterministic equivalent, and $\mathcal{O}(\log\log N)$ scaling laws. -/
theorem mimo_capacity_scaling_witness {K : ℕ} [NeZero K] {m β : Fin K → ℝ} {ρ_u : ℝ} {L : ℕ}
    (hρ : 0 < ρ_u) (hβ : ∀ k, 0 < β k) (hm : ∀ k, 0 < m k) (hL : 0 < L) :
    let P := mimoMeasure m
    let H_N : (N : ℕ) → mimoSampleSpace K → Matrix (Fin N) (Fin K) ℂ :=
      fun N ω ↦ of fun (i : Fin N) k ↦ mimoFadingProcess K i k ω
    IsProbabilityMeasure P ∧
    iIndepFun (fun p : ℕ × Fin K ↦ fun ω ↦ mimoFadingProcess K p.1 p.2 ω) P ∧
    (∀ (n : ℕ) (k : Fin K), HasLaw (fun ω ↦ ‖mimoFadingProcess K n k ω‖)
      (TauCeti.Probability.nakagamiMeasure (m k) 1) P) ∧
    (∀ (n : ℕ) (k : Fin K),
      HasLaw (fun ω ↦ (ω (n, k)).2) (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)) P ∧
      (∀ᵐ ω ∂P, (ω (n, k)).2 ∈ Set.Ico 0 (2 * Real.pi))) ∧
    Tendsto (fun N : ℕ ↦ (∫ ω, capacityUpperBound ρ_u (H_N N ω) β L ∂P) /
          (∑ k : Fin K, logb 2 (1 + (L : ℝ) * (ρ_u * β k / m k) * log (N : ℝ)))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ ↦ variance (fun ω ↦ capacityUpperBound ρ_u (H_N N ω) β L) P /
          (∫ ω, capacityUpperBound ρ_u (H_N N ω) β L ∂P) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ (∫ ω, capacityUpperBound ρ_u (H_N N ω) β L ∂P) -
          gaussianApproxMean ρ_u β m L N) atTop (𝓝 0) ∧
    Tendsto (fun N : ℕ ↦ (∫ ω, capacityUpperBound ρ_u (H_N N ω) β L ∂P) /
          gaussianApproxMean ρ_u β m L N) atTop (𝓝 1) ∧
    (∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ capacityUpperBound ρ_u (H_N N ω) β L -
          ∑ k : Fin K, logb 2 (1 + ρ_u * β k * ((L : ℝ) / m k) * log (N : ℝ))) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, (fun N : ℕ ↦ optimalSelectionCapacity ρ_u (channelMatrix (H_N N ω) β) L)
        =O[atTop] (fun N : ℕ ↦ log (log (N : ℝ)))) ∧
    ((fun N : ℕ ↦ ∫ ω, optimalSelectionCapacity ρ_u (channelMatrix (H_N N ω) β) L ∂P)
      =O[atTop] (fun N : ℕ ↦ log (log (N : ℝ)))) := by
  let _ : IsProbabilityMeasure (mimoMeasure m) := isProbabilityMeasure_mimoMeasure hm
  have hindep := iIndepFun_normSq_mimoFadingProcess hm
  have hH := hasLaw_normSq_mimoFadingProcess hm
  exact ⟨inferInstance, iIndepFun_mimoFadingProcess hm,
    fun n k ↦ hasLaw_norm_mimoFadingProcess hm k n,
    fun n k ↦ ⟨hasLaw_phase_mimoFadingProcess hm k n, ae_phase_mem_Ico_mimoFadingProcess hm k n⟩,
    tendsto_expectation_capacityUpperBound_div hρ hβ hm hL hindep hH,
    tendsto_scv_capacityUpperBound_zero hρ hβ hm hL hindep hH,
    tendsto_expectation_capacityUpperBound_sub_gaussianApproxMean hρ hβ hm hL hindep hH,
    tendsto_expectation_capacityUpperBound_div_gaussianApproxMean hρ hβ hm hL hindep hH,
    ae_tendsto_capacityUpperBound_sub_zero hρ hβ hm hL hindep hH,
    ae_optimalSelectionCapacity_isBigO_log_log hρ hβ hm hL hindep hH,
    expectation_optimalSelectionCapacity_isBigO_log_log hρ hβ hm hL hindep hH⟩

/-- Concrete benchmark instantiation for $K = 4$ users, $L = 8$ selected receive antennas, Rayleigh
fading ($m_k = 1$), unit SNR ($\rho_u = 1$), and unit large-scale fading ($\beta_k = 1$). -/
theorem mimo_benchmark_K4_L8 :
    let P := mimoMeasure (fun _ : Fin 4 ↦ (1 : ℝ))
    let H_N : (N : ℕ) → mimoSampleSpace 4 → Matrix (Fin N) (Fin 4) ℂ :=
      fun N ω ↦ of fun (i : Fin N) k ↦ mimoFadingProcess 4 i k ω
    Tendsto (fun N : ℕ ↦ (∫ ω, capacityUpperBound 1 (H_N N ω) (fun _ ↦ 1) 8 ∂P) /
          (4 * logb 2 (1 + 8 * log (N : ℝ)))) atTop (𝓝 1) ∧
    Tendsto (fun N : ℕ ↦ variance (fun ω ↦ capacityUpperBound 1 (H_N N ω) (fun _ ↦ 1) 8) P /
          (∫ ω, capacityUpperBound 1 (H_N N ω) (fun _ ↦ 1) 8 ∂P) ^ 2) atTop (𝓝 0) ∧
    (∀ᵐ ω ∂P, (fun N : ℕ ↦ optimalSelectionCapacity 1 (channelMatrix (H_N N ω) (fun _ ↦ 1)) 8)
        =O[atTop] (fun N : ℕ ↦ log (log (N : ℝ)))) := by
  have hw := mimo_capacity_scaling_witness (K := 4) (m := fun _ ↦ (1 : ℝ))
    (β := fun _ ↦ (1 : ℝ)) (ρ_u := 1) (L := 8) zero_lt_one (fun _ ↦ zero_lt_one)
    (fun _ ↦ zero_lt_one) (by decide)
  refine ⟨hw.2.2.2.2.1.congr fun N ↦ ?_, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1⟩
  congr 1; simp [nsmul_eq_mul]

end Papers.arxiv_2208_04252

end
