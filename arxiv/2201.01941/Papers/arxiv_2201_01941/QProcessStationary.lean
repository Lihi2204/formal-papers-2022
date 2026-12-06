module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Azam Imomov, "On conditioned limit
   structure of the Markov branching process without finite second moment", arXiv:2201.01941v1,
   https://arxiv.org/abs/2201.01941. Original paper copyright (c) 2021 Imomov A.A, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import «Papers».arxiv_2201_01941.QProcessErgodicity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.Asymptotics.Karamata
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood

/-!
# Stationary Distributions, Explosive Scaling Limits, and Local Limits of the MQP

This module formalizes Theorems 16, 17, 18, and 19 (`main.tex` lines 1315–1434, Eqs. (4.17)–(4.23))
of Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching Process without
finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».theorem16`, `Papers.«arxiv-2201.01941».theorem18`: restrictive
  stationary generating function $\mathcal{U}(s)$ (Eq. (4.17)), Schröder invariance equation,
  invariant distribution $\{u_j\}$, and local limit for $\mathcal{Q}_{i1}(t)$.
- `Papers.«arxiv-2201.01941».mqpExplosiveLimitPGF_eq`, `Papers.«arxiv-2201.01941».theorem17`,
  `Papers.«arxiv-2201.01941».theorem19`: explosive generating-function scaling limits
  (Eqs. (4.18), (4.22)–(4.23)), invariant measure $\{\pi_j\}$, Hardy–Littlewood–Karamata
  partial-sum asymptotic (Eq. (4.19)), and explosive local limit for $\mathcal{Q}_{i1}(t)$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4.2:
  - Theorems 16 & 18, Eq. (4.17) (`lines 1315–1347`, `1418–1424`): `theorem16`, `theorem18`.
  - Theorems 17 & 19, Eqs. (4.18)–(4.23) (`lines 1349–1411`, `1426–1434`):
    `mqpExplosiveLimitPGF_eq`, `theorem17`, `theorem19`.

## Formalization notes

- In `main.tex` line 1432, the display of Theorem 19 reuses the equation number `(2.16)` (which
  originally labeled Theorem 2 on line 525) and writes $Q_{i1}(t)$ in place of
  $\mathcal{Q}_{i1}(t)$ (`mqpTransitionProb a i 1 t`, formalized in `theorem19`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Theorems 16 & 18: Restrictive Stationary Distribution and Local Limit -/

section TheoremsSixteenAndEighteen

private lemma mbpAsymptoticFactor_zero_mul_rpow_mbpIntegralTransform {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpAsymptoticFactor a 0 * mbpDecayBase a ^ mbpIntegralTransform a (mbpExtinctionProb a * s) =
      mbpAsymptoticFactor a (mbpExtinctionProb a * s) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  let w : ℝ := q * s
  have hw0 : 0 ≤ w := mul_nonneg hq0.le hs0
  have hwq : w < q := mul_lt_of_lt_one_right hq0 hs1
  have hfq_eq : mbpInfinitesimalPGFDeriv a q = Real.log (mbpDecayBase a) := by
    rw [mbpDecayBase_def, Real.log_exp]
  let g : ℝ → ℝ := fun u ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u
  have hg_int : IntegrableOn g (Ioo 0 q) volume :=
    (integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition ha hnc).mpr hlog
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hw0).mpr
      (hg_int.mono_set (Ioo_subset_Ioo_right hwq.le)))
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hwq.le).mpr
      (hg_int.mono_set (Ioo_subset_Ioo_left hw0)))
  have hint_0w : ∫ u in (0 : ℝ)..w, g u =
      Real.log (1 - s) - Real.log (mbpDecayBase a) * mbpIntegralTransform a w := by
    have hcont1 : ContinuousOn (fun u : ℝ ↦ 1 / (u - q)) (Icc 0 w) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun u (hu : u ∈ Icc 0 w) ↦
        sub_ne_zero.mpr (hu.2.trans_lt hwq).ne
    have hcont2 : ContinuousOn (fun u : ℝ ↦ mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u)
        (Icc 0 w) :=
      continuousOn_const.div ((continuousOn_mbpInfinitesimalPGF har).mono
        fun u (hu : u ∈ Icc 0 w) ↦
          ⟨by linarith [hu.1], (hu.2.trans_lt hwq).le.trans (mbpExtinctionProb_le_one har)⟩)
        fun u (hu : u ∈ Icc 0 w) ↦
          (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1 (hu.2.trans_lt hwq)).ne'
    have hlog_ftc : ∫ u in (0 : ℝ)..w, 1 / (u - q) = Real.log (1 - s) := by
      have hc : ContinuousOn (fun u : ℝ ↦ Real.log ((q - u) / q)) (Icc 0 w) :=
        ((continuousOn_const.sub continuousOn_id).div_const q).log fun u (hu : u ∈ Icc 0 w) ↦
          (div_pos (sub_pos.mpr (hu.2.trans_lt hwq)) hq0).ne'
      have hd : ∀ u ∈ Ioo (0 : ℝ) w,
          HasDerivAt (fun z : ℝ ↦ Real.log ((q - z) / q)) (1 / (u - q)) u := fun u hu ↦ by
        have h1 : HasDerivAt (fun z : ℝ ↦ (q - z) / q) (-1 / q) u :=
          (((hasDerivAt_id' u).const_sub q).div_const q).congr_deriv (by ring)
        refine (h1.log (div_pos (sub_pos.mpr (hu.2.trans hwq)) hq0).ne').congr_deriv ?_
        have huq : u - q ≠ 0 := sub_ne_zero.mpr (hu.2.trans hwq).ne
        have hqu : q - u ≠ 0 := sub_ne_zero.mpr (hu.2.trans hwq).ne'
        field_simp [hq0.ne', huq, hqu]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw0 hc hd
        (hcont1.intervalIntegrable_of_Icc hw0)]
      simp only [sub_zero, div_self hq0.ne', Real.log_one]
      congr 1; dsimp only [w]; field_simp [hq0.ne']
    have hmul_int : (∫ u in (0 : ℝ)..w, mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u) =
        mbpInfinitesimalPGFDeriv a q * ∫ u in (0 : ℝ)..w, 1 / mbpInfinitesimalPGF a u := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u _ ↦ by ring)
    dsimp only [g]
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable_of_Icc hw0)
      (hcont2.intervalIntegrable_of_Icc hw0), hlog_ftc, hmul_int, hfq_eq, mbpIntegralTransform_def]
  rw [mbpAsymptoticFactor_def, mbpAsymptoticFactor_def, sub_zero, ← hsplit, hint_0w,
    Real.exp_add, Real.exp_sub, Real.exp_log (sub_pos.mpr hs1),
    Real.rpow_def_of_pos (mbpDecayBase_pos a)]
  have hexp_ne : Real.exp (Real.log (mbpDecayBase a) * mbpIntegralTransform a w) ≠ 0 :=
    (Real.exp_pos _).ne'
  change q * ((1 - s) / Real.exp (Real.log (mbpDecayBase a) * mbpIntegralTransform a w) *
      Real.exp (∫ u in w..q, g u)) *
      Real.exp (Real.log (mbpDecayBase a) * mbpIntegralTransform a w) =
    (q - w) * Real.exp (∫ u in w..q, g u)
  dsimp only [w]; field_simp [hexp_ne]

/-- Theorem 16: if the MQP is restrictive ($\beta < 1$) and satisfies condition (4.16), then
1. $G_i(t; s) \to \mathcal{U}(s)$ and $G_i(t; s) \sim \mathcal{U}(s)$ as $t \to +\infty$ for all
   $i \ge 1$ and $s \in [0, 1)$, where
   $\mathcal{U}(s) = s \frac{|\ln \beta|}{f(qs)} \mathcal{A}(qs)$;
2. $\mathcal{U}(s) = \sum_{j=0}^\infty u_j s^j$ for all $s \in [0, 1)$;
3. $\mathcal{U}(s) \widehat{F}(\tau; s) = G(\tau; s) \mathcal{U}(\widehat{F}(\tau; s))$ for all
   $\tau \ge 0$ and $s \in [0, 1)$ (Schröder invariance);
4. $\{u_j\}$ is an invariant probability distribution for the MQP (`IsMQPInvariantDist`). -/
theorem theorem16 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hres : IsRestrictiveMQP a) (hlog : HasMQPLogCondition a) :
    (∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ mqpPGF a i t s) atTop (𝓝 (mqpStationaryPGF a s)) ∧
        (fun t : ℝ ↦ mqpPGF a i t s) ~[atTop] (fun _ : ℝ ↦ mqpStationaryPGF a s)) ∧
    (∀ s ∈ Ico (0 : ℝ) 1,
      HasSum (fun j : ℕ ↦ mqpStationaryDist a j * s ^ j) (mqpStationaryPGF a s)) ∧
    (∀ τ ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      mqpStationaryPGF a s * mbpScaledPGF a τ s =
        mqpSinglePGF a τ s * mqpStationaryPGF a (mbpScaledPGF a τ s)) ∧
    IsMQPInvariantDist a (mqpStationaryDist a) := by
  have har := ha.isMarkovBranchingRates
  have hnc : ¬ IsCriticalMBP a := (isRestrictiveMQP_iff_not_isCriticalMBP ha).mp hres
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  have hlogβ_neg : Real.log (mbpDecayBase a) < 0 :=
    Real.log_neg (mbpDecayBase_pos a) ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
  have hfq_eq : mbpInfinitesimalPGFDeriv a q = Real.log (mbpDecayBase a) := by
    rw [mbpDecayBase_def, Real.log_exp]
  have hpart1 : ∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ mqpPGF a i t s) atTop (𝓝 (mqpStationaryPGF a s)) ∧
        (fun t : ℝ ↦ mqpPGF a i t s) ~[atTop] (fun _ : ℝ ↦ mqpStationaryPGF a s) := by
    intro i hi s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have h0 : (fun t : ℝ ↦ mqpPGF a i t 0) = fun _ : ℝ ↦ mqpStationaryPGF a 0 := by ext t; simp
      rw [h0]; exact ⟨tendsto_const_nhds, Asymptotics.IsEquivalent.refl⟩
    · let w : ℝ := q * s
      have hw0 : 0 < w := mul_pos hq0 hs_pos
      have hwq : w < q := mul_lt_of_lt_one_right hq0 hs.2
      have hw1 : w < 1 := hwq.trans_le hq1
      have hfw_pos : 0 < mbpInfinitesimalPGF a w :=
        mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hw0.le hwq
      have hAw_pos : 0 < mbpAsymptoticFactor a w :=
        (mbpAsymptoticFactor_pos ha hnc hlog hw0.le hwq).2
      have hU_pos : 0 < mqpStationaryPGF a s := by
        rw [mqpStationaryPGF_def]
        exact mul_pos (div_pos (mul_pos hs_pos (abs_pos.mpr hlogβ_neg.ne)) hfw_pos) hAw_pos
      have hF_w : Tendsto (fun t : ℝ ↦ mbpPGF a t w) atTop (𝓝[Icc (-1 : ℝ) 1 \ {q}] q) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_mbpPGF_atTop ha hw0.le hw1)
          (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
            obtain ⟨hm, hne⟩ := mbpPGF_mem_Ico_and_ne_extinctionProb ha ht hw0.le hw1 hwq.ne
            exact ⟨⟨by linarith [hm.1], hm.2.le⟩, hne⟩)
      have hneg_slope : Tendsto (fun t : ℝ ↦ -(mbpInfinitesimalPGF a (mbpPGF a t w) /
          (mbpPGF a t w - q))) atTop (𝓝 |Real.log (mbpDecayBase a)|) := by
        have h := ((tendsto_mbpInfinitesimalPGF_div_sub ha).comp hF_w).neg
        rwa [hfq_eq, ← abs_of_neg hlogβ_neg] at h
      have hrem_lim : Tendsto (fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpRemainder a t w)
          atTop (𝓝 (mbpAsymptoticFactor a w)) := by
        refine (tendsto_mbpAsymptoticFactorTime ha hnc hlog hw0.le hw1).congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [lemma1_noncritical ha ht hw0.le hw1, ← mul_assoc, mul_comm (mbpDecayBase a ^ (-t)),
          mul_assoc, ← Real.rpow_add (mbpDecayBase_pos a), neg_add_cancel, Real.rpow_zero, mul_one]
      have hprod := ((tendsto_mbpScaledPGF_pow_pred ha i hs.1 hs.2).mul
        ((hneg_slope.const_mul (s / mbpInfinitesimalPGF a w)).mul hrem_lim))
      have htarget : 1 * (s / mbpInfinitesimalPGF a w * |Real.log (mbpDecayBase a)| *
          mbpAsymptoticFactor a w) = mqpStationaryPGF a s := by
        rw [mqpStationaryPGF_def]; dsimp only [w]; ring
      rw [htarget] at hprod
      have hG_lim : Tendsto (fun t : ℝ ↦ mqpPGF a i t s) atTop (𝓝 (mqpStationaryPGF a s)) := by
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hd := (hasDerivAt_mbpPGF_right ha ht hw0.le hw1 hwq.ne).deriv
        have hFq_ne : mbpPGF a t w - q ≠ 0 :=
          sub_ne_zero.mpr (mbpPGF_mem_Ico_and_ne_extinctionProb ha ht hw0.le hw1 hwq.ne).2
        have hβt_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
        have hfw_ne : mbpInfinitesimalPGF a w ≠ 0 := hfw_pos.ne'
        rw [mqpPGF_eq ha hi ht ⟨hs.1, hs.2.le⟩, mqpSinglePGF_eq ha ht hs]
        dsimp only [w, q] at hd hfw_ne hFq_ne ⊢
        rw [show deriv (mbpPGF a t) (mbpExtinctionProb a * s) = _ from hd,
          Real.rpow_neg (mbpDecayBase_pos a).le t,
          show mbpRemainder a t (mbpExtinctionProb a * s) =
            -(mbpPGF a t (mbpExtinctionProb a * s) - mbpExtinctionProb a) by
            rw [mbpRemainder_def]; ring]
        have hFq_ne' : mbpPGF a t (s * mbpExtinctionProb a) - mbpExtinctionProb a ≠ 0 := by
          rwa [mul_comm]
        have hfw_ne' : mbpInfinitesimalPGF a (s * mbpExtinctionProb a) ≠ 0 := by
          rwa [mul_comm]
        field_simp [hfw_ne, hFq_ne, hfw_ne', hFq_ne', hβt_ne]
      exact ⟨hG_lim, (Asymptotics.isEquivalent_const_iff_tendsto hU_pos.ne').mpr hG_lim⟩
  have hpart2 : ∀ s ∈ Ico (0 : ℝ) 1,
      HasSum (fun j : ℕ ↦ mqpStationaryDist a j * s ^ j) (mqpStationaryPGF a s) := by
    intro s hs
    let w : ℝ := q * s
    have hw_abs : |w| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hq0.le hs.1)]
      exact (mul_lt_of_lt_one_right hq0 hs.2).trans_le hq1
    have hw0 : 0 ≤ w := mul_nonneg hq0.le hs.1
    have hwq : w < q := mul_lt_of_lt_one_right hq0 hs.2
    obtain ⟨hsumm_d, hd_tsum⟩ := hasDerivAt_mbpRatioPGF_tsum ha hw_abs
    have htsum_eq : (∑' j : ℕ, (j : ℝ) * mbpRatioLimit a j * w ^ (j - 1)) =
        a 0 / mbpInfinitesimalPGF a w * mbpDecayBase a ^ mbpIntegralTransform a w :=
      hd_tsum.unique (hasDerivAt_mbpRatioPGF ha hw0 hwq)
    let c : ℝ := s * (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0)
    have hmul := (htsum_eq ▸ hsumm_d.hasSum).mul_left c
    have hsum_val : c * (a 0 / mbpInfinitesimalPGF a w *
        mbpDecayBase a ^ mbpIntegralTransform a w) = mqpStationaryPGF a s := by
      dsimp only [c, w]
      have hA_rel := mbpAsymptoticFactor_zero_mul_rpow_mbpIntegralTransform ha hnc hlog hs.1 hs.2
      rw [mqpStationaryPGF_def]
      calc s * (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0) *
            (a 0 / mbpInfinitesimalPGF a (mbpExtinctionProb a * s) *
              mbpDecayBase a ^ mbpIntegralTransform a (mbpExtinctionProb a * s))
          = s * |Real.log (mbpDecayBase a)| / mbpInfinitesimalPGF a (mbpExtinctionProb a * s) *
              (mbpAsymptoticFactor a 0 *
                mbpDecayBase a ^ mbpIntegralTransform a (mbpExtinctionProb a * s)) := by
            field_simp [har.a_zero_pos.ne',
              (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hw0 hwq).ne']
        _ = s * |Real.log (mbpDecayBase a)| / mbpInfinitesimalPGF a (mbpExtinctionProb a * s) *
              mbpAsymptoticFactor a (mbpExtinctionProb a * s) := by rw [hA_rel]
    rw [hsum_val] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    rcases j with _ | m
    · simp
    · rw [mqpStationaryDist_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m))]
      simp only [Nat.add_sub_cancel]
      dsimp only [c, w]; rw [mul_pow, pow_succ s m]; ring
  have hpart3 : ∀ τ ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      mqpStationaryPGF a s * mbpScaledPGF a τ s =
        mqpSinglePGF a τ s * mqpStationaryPGF a (mbpScaledPGF a τ s) := by
    intro τ hτ s hs
    have hsc : mbpScaledPGF a τ s ∈ Ico (0 : ℝ) 1 := by
      refine ⟨mbpScaledPGF_nonneg har τ ⟨hs.1, hs.2.le⟩, ?_⟩
      rw [mbpScaledPGF_apply, div_lt_one hq0]
      exact mbpPGF_lt_extinctionProb ha hτ (mul_nonneg hq0.le hs.1)
        (mul_lt_of_lt_one_right hq0 hs.2)
    have hcomp_eq : ∀ t ≥ 0, mqpSinglePGF a (t + τ) s * mbpScaledPGF a τ s =
        mqpSinglePGF a τ s * mqpSinglePGF a t (mbpScaledPGF a τ s) := fun t ht ↦ by
      by_cases hF : mbpScaledPGF a τ s = 0
      · have hτ0 : τ = 0 := by
          by_contra hne
          have hF0 : 0 < mbpPGF a τ (q * s) := by
            have hp0 := mbpTransitionProb_pos ha le_rfl 0 (lt_of_le_of_ne hτ (Ne.symm hne))
            rw [← mbpPGF_zero_right a τ] at hp0
            exact hp0.trans_le (monotoneOn_mbpPGF har τ ⟨le_rfl, zero_le_one⟩
              ⟨mul_nonneg hq0.le hs.1, (mul_lt_of_lt_one_right hq0 hs.2).le.trans hq1⟩
              (mul_nonneg hq0.le hs.1))
          exact (div_pos hF0 hq0).ne' (mbpScaledPGF_apply a τ s ▸ hF)
        have hs0 : s = 0 := by
          subst hτ0
          rwa [mbpScaledPGF_apply, mbpPGF_zero_time, mul_div_cancel_left₀ _ hq0.ne'] at hF
        subst hτ0 hs0; simp
      · rw [mqpSinglePGF_add ha ht hτ hs hF]; field_simp [hF]
    have hlhs : Tendsto (fun t : ℝ ↦ mqpSinglePGF a (t + τ) s * mbpScaledPGF a τ s)
        atTop (𝓝 (mqpStationaryPGF a s * mbpScaledPGF a τ s)) := by
      have h := ((hpart1 1 le_rfl s hs).1.comp
        (tendsto_atTop_add_const_right atTop τ tendsto_id)).mul_const (mbpScaledPGF a τ s)
      simpa only [mqpSinglePGF_def, Function.comp_apply, id_eq] using h
    have hrhs : Tendsto (fun t : ℝ ↦ mqpSinglePGF a τ s * mqpSinglePGF a t (mbpScaledPGF a τ s))
        atTop (𝓝 (mqpSinglePGF a τ s * mqpStationaryPGF a (mbpScaledPGF a τ s))) := by
      simpa only [mqpSinglePGF_def] using
        (hpart1 1 le_rfl (mbpScaledPGF a τ s) hsc).1.const_mul (mqpSinglePGF a τ s)
    exact tendsto_nhds_unique (hlhs.congr' (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ))
      fun t ht ↦ hcomp_eq t ht)) hrhs
  have hinv_meas : IsMQPInvariantMeasure a (mqpStationaryDist a) := by
    let c : ℝ := (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactor a 0
    have hc : 0 ≤ c := mul_nonneg (div_nonneg (abs_nonneg _) har.a_zero_pos.le)
      (mbpAsymptoticFactor_zero_pos ha hnc hlog).2.le
    have heq : mqpStationaryDist a = fun j : ℕ ↦
        if j = 0 then 0 else c * (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpRatioLimit a j := by
      ext j; rw [mqpStationaryDist_def]; dsimp only [c]; split_ifs <;> ring
    rw [heq]
    exact isMQPInvariantMeasure_const_mul_nat_mul_pow_mul_mbpRatioLimit ha hc
  have hU_lim1 : Tendsto (mqpStationaryPGF a) (𝓝[<] 1) (𝓝 1) := by
    have hq_map : Tendsto (fun s : ℝ ↦ q * s) (𝓝[<] 1) (𝓝[<] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_const_mul q).tendsto 1).mono_left nhdsWithin_le_nhds)
        (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
          mul_lt_of_lt_one_right hq0 hs.2)
    have hA_lim := (tendsto_mbpAsymptoticFactor_div_sub_nhdsLT ha hnc hlog).comp hq_map
    have hid_lim : Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝 1) :=
      (continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds
    have hquot := (hid_lim.const_mul |Real.log (mbpDecayBase a)|).div
      (tendsto_mbpInfinitesimalPGF_mul_extinctionProb_div ha hnc) (abs_pos.mpr hlogβ_neg.ne).ne'
    have hprod := hquot.mul hA_lim
    have hval1 : |Real.log (mbpDecayBase a)| * 1 / |Real.log (mbpDecayBase a)| * 1 = 1 := by
      field_simp [(abs_pos.mpr hlogβ_neg.ne).ne']
    rw [hval1] at hprod
    refine hprod.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hq1s : q * (1 - s) ≠ 0 := mul_ne_zero hq0.ne' (sub_pos.mpr hs.2).ne'
    have hfq_pos : 0 < mbpInfinitesimalPGF a (q * s) :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har (mul_nonneg hq0.le hs.1.le)
        (mul_lt_of_lt_one_right hq0 hs.2)
    simp only [Pi.div_apply, Function.comp_apply]
    rw [mqpStationaryPGF_def,
      show mbpExtinctionProb a - q * s = q * (1 - s) by dsimp only [q]; ring]
    change |Real.log (mbpDecayBase a)| * s / (mbpInfinitesimalPGF a (q * s) / (q * (1 - s))) *
      (mbpAsymptoticFactor a (q * s) / (q * (1 - s))) =
      s * |Real.log (mbpDecayBase a)| / mbpInfinitesimalPGF a (q * s) *
        mbpAsymptoticFactor a (q * s)
    field_simp [hq1s, (sub_pos.mpr hs.2).ne', hfq_pos.ne']
  have hu_nn : ∀ j : ℕ, 0 ≤ mqpStationaryDist a j := fun j ↦ by
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hm := hinv_meas; rw [isMQPInvariantMeasure_iff] at hm
      exact hm.2.1 j (Nat.one_le_iff_ne_zero.mpr hj)
  have hfin_le : ∀ F : Finset ℕ, ∑ j ∈ F, mqpStationaryDist a j ≤ 1 := fun F ↦ by
    have hlim_F : Tendsto (fun s : ℝ ↦ ∑ j ∈ F, mqpStationaryDist a j * s ^ j) (𝓝[<] 1)
        (𝓝 (∑ j ∈ F, mqpStationaryDist a j)) := by
      have hc : Continuous (fun s : ℝ ↦ ∑ j ∈ F, mqpStationaryDist a j * s ^ j) :=
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow j)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hlim_F hU_lim1 ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    exact sum_le_hasSum F (fun j _ ↦ mul_nonneg (hu_nn j) (pow_nonneg hs.1.le j))
      (hpart2 s ⟨hs.1.le, hs.2⟩)
  have hsumm_u : Summable (mqpStationaryDist a) := summable_of_sum_le hu_nn hfin_le
  have hle_tsum : 1 ≤ ∑' j : ℕ, mqpStationaryDist a j := by
    refine le_of_tendsto hU_lim1 ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [← (hpart2 s ⟨hs.1.le, hs.2⟩).tsum_eq]
    exact (hpart2 s ⟨hs.1.le, hs.2⟩).summable.tsum_le_tsum
      (fun j ↦ mul_le_of_le_one_right (hu_nn j) (pow_le_one₀ hs.1.le hs.2.le)) hsumm_u
  have hhas_u : HasSum (mqpStationaryDist a) 1 :=
    (le_antisymm (hsumm_u.tsum_le_of_sum_le hfin_le) hle_tsum) ▸ hsumm_u.hasSum
  rw [isMQPInvariantDist_iff]
  exact ⟨hpart1, hpart2, hpart3, hinv_meas, hhas_u⟩

/-- Theorem 18: if the MQP is restrictive ($\beta < 1$) and satisfies condition (4.16), then for
every $i \ge 1$, $\mathcal{Q}_{i1}(t) \to \frac{|\ln \beta|}{a_0} \mathcal{A}(0)$ as
$t \to +\infty$. -/
theorem theorem18 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hres : IsRestrictiveMQP a) (hlog : HasMQPLogCondition a) {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun t : ℝ ↦ mqpTransitionProb a i 1 t) atTop
      (𝓝 (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0)) := by
  have hlim := (theorem15_positive ha hres hlog).2.2.2.1 i hi 1 le_rfl
  have hu1 :
      mqpStationaryDist a 1 = |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0 := by
    rw [mqpStationaryDist_def]; simp [mbpRatioLimit_one ha]
  rwa [hu1] at hlim

end TheoremsSixteenAndEighteen

/-! ### 2. Theorems 17 & 19: Explosive Scaling Limit, Tauberian Asymptotics, and Local Limit -/

section TheoremsSeventeenAndNineteen

/-- Explicit generating-function identity for the explosive MQP invariant measure $\{\pi_j\}$
(Eq. (4.23)): under `HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`, for all
$s \in [0, 1)$, $\sum_{j=0}^\infty \pi_j s^j = \frac{s}{f(s)} =
\frac{s}{(1 - s)^{1 + \nu} L(1 / (1 - s))}$. -/
theorem mqpExplosiveLimitPGF_eq {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun j : ℕ ↦ mqpExplosiveLimitCoeff a j * s ^ j)
      (s / mbpInfinitesimalPGF a s) ∧
    mqpExplosiveLimitPGF a s = s / ((1 - s) ^ (1 + ν) * L (1 / (1 - s))) ∧
    mqpExplosiveLimitPGF a s = s / (1 - s) ^ (1 + ν) * mbpInvSlowlyVarying L (1 / (1 - s)) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, hcrit⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hβ1 : mbpDecayBase a = 1 :=
    (mbpDecayBase_eq_one_iff ha).mpr hcrit.branchingMean_eq_zero
  have hf_rep := ((hasCriticalRegularVariation_iff a ν L).mp hrv).2.2.2.2 s ⟨hs0, hs1⟩
  have hs_abs : |s| < 1 := by rwa [abs_of_nonneg hs0]
  obtain ⟨hsumm_d, hd_tsum⟩ := hasDerivAt_mbpRatioPGF_tsum ha hs_abs
  have hd_val := hasDerivAt_mbpRatioPGF ha hs0 (hq1 ▸ hs1)
  have htsum_eq : (∑' j : ℕ, (j : ℝ) * mbpRatioLimit a j * s ^ (j - 1)) =
      a 0 / mbpInfinitesimalPGF a s := by
    simpa [hβ1] using hd_tsum.unique hd_val
  have hhas : HasSum (fun j : ℕ ↦ mqpExplosiveLimitCoeff a j * s ^ j)
      (s / mbpInfinitesimalPGF a s) := by
    have hmul := (htsum_eq ▸ hsumm_d.hasSum).mul_left (s / a 0)
    have hval : s / a 0 * (a 0 / mbpInfinitesimalPGF a s) = s / mbpInfinitesimalPGF a s := by
      field_simp [har.a_zero_pos.ne']
    rw [hval] at hmul
    refine hmul.congr_fun fun j ↦ ?_
    rcases j with _ | m
    · simp
    · simp only [mqpExplosiveLimitCoeff_def, Nat.add_sub_cancel, pow_succ s m]; ring
  have hpgf_eq : mqpExplosiveLimitPGF a s = s / ((1 - s) ^ (1 + ν) * L (1 / (1 - s))) := by
    rw [mqpExplosiveLimitPGF_def, hhas.tsum_eq, hf_rep]
  refine ⟨hhas, hpgf_eq, ?_⟩
  rw [hpgf_eq, mbpInvSlowlyVarying_def]; ring

/-- Theorem 17: if the MQP is explosive ($\beta = 1$) with critical regular variation (1.7) and
norming function $\mathcal{N}(t)$ satisfying (2.3), then for all $i \ge 1$:
1. $\frac{(\nu t)^{1 + 1/\nu}}{\mathcal{N}(t)} G_i(t; s) \to \pi(s)$ as $t \to +\infty$ for
   all $s \in [0, 1)$ (Eq. (4.18));
2. $G_i(t; s) \sim \frac{\mathcal{N}(t)}{(\nu t)^{1 + 1/\nu}}
   \frac{\pi(s)}{(1 + \mathcal{M}(s)/t)^{1 + 1/\nu}}$ as $t \to +\infty$ for all $s \in (0, 1)$
   (Eq. (4.22));
3. $\{\pi_j\}$ is an invariant measure for the MQP;
4. $L_\pi(n) L(n) \to 1$ and
   $\sum_{j=1}^n \pi_j \sim \frac{1}{\Gamma(2 + \nu)} n^{1 + \nu} L_\pi(n)$ as $n \to \infty$
   (Eq. (4.19)), with exact equality for a slowly varying $L_\pi$ satisfying
   $L_\pi(x) L(x) \to 1$. -/
theorem theorem17 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hexp : IsExplosiveMQP a)
    (hrv : HasCriticalRegularVariation a ν L) (hN : IsCriticalNormingSeq L ν N) :
    (∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) / N t * mqpPGF a i t s) atTop
        (𝓝 (mqpExplosiveLimitPGF a s))) ∧
    (∀ i ≥ 1, ∀ s ∈ Ioo (0 : ℝ) 1,
      (fun t : ℝ ↦ mqpPGF a i t s) ~[atTop]
        (fun t : ℝ ↦ N t / (ν * t) ^ (1 + 1 / ν) * mqpExplosiveLimitPGF a s /
          (1 + mbpIntegralTransform a s / t) ^ (1 + 1 / ν))) ∧
    IsMQPInvariantMeasure a (mqpExplosiveLimitCoeff a) ∧
    (Tendsto (fun n : ℕ ↦ mbpInvSlowlyVarying L n * L n) atTop (𝓝 1) ∧
      ((fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mqpExplosiveLimitCoeff a j) ~[atTop]
        (fun n : ℕ ↦ 1 / Real.Gamma (2 + ν) * (n : ℝ) ^ (1 + ν) *
          mbpInvSlowlyVarying L n)) ∧
      ∃ L_π : ℝ → ℝ, Asymptotics.IsSlowlyVarying L_π ∧
        Tendsto (fun x : ℝ ↦ L_π x * L x) atTop (𝓝 1) ∧
        ∀ n ≥ 1, ∑ j ∈ Finset.Icc 1 n, mqpExplosiveLimitCoeff a j =
          1 / Real.Gamma (2 + ν) * (n : ℝ) ^ (1 + ν) * L_π n) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hβ1 : mbpDecayBase a = 1 := (isExplosiveMQP_iff a).mp hexp
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, hf_rep⟩
  have hN_pos : ∀ᶠ t : ℝ in atTop, 0 < N t := (isCriticalNormingSeq_iff L ν N |>.mp hN).1
  have hpart2 : ∀ i ≥ 1, ∀ s ∈ Ioo (0 : ℝ) 1,
      (fun t : ℝ ↦ mqpPGF a i t s) ~[atTop]
        (fun t : ℝ ↦ N t / (ν * t) ^ (1 + 1 / ν) * mqpExplosiveLimitPGF a s /
          (1 + mbpIntegralTransform a s / t) ^ (1 + 1 / ν)) := by
    intro i hi s hs
    have hM_nn : 0 ≤ mbpIntegralTransform a s :=
      (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hs.1.le (hq1 ▸ hs.2)).1
    have h1 := tendsto_mbpRemainder_rpow_mul_slowlyVarying ha hrv hs.1.le hs.2
    have h2_lim := (Asymptotics.isEquivalent_iff_tendsto_one
      ((hN_pos.and (eventually_gt_atTop (0 : ℝ))).mono fun t ⟨hNt, ht⟩ ↦
        mul_ne_zero (div_ne_zero hNt.ne' (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν)).ne')
          (Real.rpow_pos_of_pos (by positivity) (-(1 / ν))).ne')).mp
      (lemma1_critical ha hrv hN hs.1.le hs.2)
    have hπ_eq : mqpExplosiveLimitPGF a s = s / mbpInfinitesimalPGF a s := by
      rw [mqpExplosiveLimitPGF_def, (mqpExplosiveLimitPGF_eq ha hrv hs.1.le hs.2).1.tsum_eq]
    have hfs_pos : 0 < mbpInfinitesimalPGF a s :=
      mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hs.1.le (hq1 ▸ hs.2)
    have hπ_pos : 0 < mqpExplosiveLimitPGF a s := by rw [hπ_eq]; exact div_pos hs.1 hfs_pos
    have h_tot := ((tendsto_mbpScaledPGF_pow_pred ha i hs.1.le hs.2).mul h1).mul h2_lim
    rw [one_mul, one_mul] at h_tot
    refine Asymptotics.isEquivalent_of_tendsto_one (h_tot.congr' ?_)
    filter_upwards [hN_pos, eventually_gt_atTop (0 : ℝ)] with t hNt ht
    have hνt : 0 < ν * t := mul_pos hν0 ht
    have hR_pos : 0 < mbpRemainder a t s := by
      rw [mbpRemainder_def, hq1]
      exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht.le hs.1.le hs.2)
    have hd := (hasDerivAt_mbpPGF_right ha ht.le hs.1.le hs.2 (hq1 ▸ hs.2.ne)).deriv
    have hG_eq : mqpPGF a i t s = (mbpScaledPGF a t s) ^ (i - 1) *
        (s / mbpInfinitesimalPGF a s) *
        mbpRemainder a t s ^ (1 + ν) * L (1 / mbpRemainder a t s) := by
      rw [mqpPGF_eq ha hi ht.le ⟨hs.1.le, hs.2.le⟩, mqpSinglePGF_eq ha ht.le ⟨hs.1.le, hs.2⟩]
      rw [hq1, one_mul, hβ1, Real.one_rpow, div_one, hd,
        hf_rep (mbpPGF a t s) ⟨mbpPGF_nonneg har t ⟨hs.1.le, hs.2.le⟩,
          mbpPGF_lt_one_of_lt_one ha ht.le hs.1.le hs.2⟩,
        ← show mbpRemainder a t s = 1 - mbpPGF a t s by rw [mbpRemainder_def, hq1]]
      ring
    have hbase_pos : 0 < 1 + mbpIntegralTransform a s / t := by positivity
    have hνt_split : (ν * t) ^ (1 + 1 / ν) = ν * t * (ν * t) ^ (1 / ν) := by
      rw [Real.rpow_add hνt, Real.rpow_one]
    have hbase_split : (1 + mbpIntegralTransform a s / t) ^ (1 + 1 / ν) =
        (1 + mbpIntegralTransform a s / t) * (1 + mbpIntegralTransform a s / t) ^ (1 / ν) := by
      rw [Real.rpow_add hbase_pos, Real.rpow_one]
    have hR_split : mbpRemainder a t s ^ (1 + ν) =
        mbpRemainder a t s ^ ν * mbpRemainder a t s := by
      rw [add_comm, Real.rpow_add hR_pos, Real.rpow_one]
    have hνt_sum : ν * (t + mbpIntegralTransform a s) =
        ν * t * (1 + mbpIntegralTransform a s / t) := by
      field_simp [ht.ne']
    simp only [Pi.div_apply]
    rw [hG_eq, hπ_eq, hνt_split, hbase_split, hR_split, hνt_sum, Real.rpow_neg hbase_pos.le]
    field_simp [hNt.ne', hνt.ne', (Real.rpow_pos_of_pos hνt (1 / ν)).ne',
      hbase_pos.ne', (Real.rpow_pos_of_pos hbase_pos (1 / ν)).ne', hs.1.ne', hfs_pos.ne']
  have hpart1 : ∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) / N t * mqpPGF a i t s) atTop
        (𝓝 (mqpExplosiveLimitPGF a s)) := by
    intro i hi s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · have h0 : (fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) / N t * mqpPGF a i t 0) =
          fun _ : ℝ ↦ mqpExplosiveLimitPGF a 0 := by ext t; simp
      rw [h0]; exact tendsto_const_nhds
    · have hπ_eq : mqpExplosiveLimitPGF a s = s / mbpInfinitesimalPGF a s := by
        rw [mqpExplosiveLimitPGF_def, (mqpExplosiveLimitPGF_eq ha hrv hs.1 hs.2).1.tsum_eq]
      have hπ_pos : 0 < mqpExplosiveLimitPGF a s := by
        rw [hπ_eq]
        exact div_pos hs_pos
          (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hs.1 (hq1 ▸ hs.2))
      have hbase : Tendsto (fun t : ℝ ↦ 1 + mbpIntegralTransform a s / t) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := mbpIntegralTransform a s)).div_atTop tendsto_id)
      have hpow := (Real.continuousAt_rpow_const (1 : ℝ) (1 + 1 / ν)
        (Or.inl one_ne_zero)).tendsto.comp hbase
      rw [Real.one_rpow] at hpow
      have h_rhs_lim : Tendsto (fun t : ℝ ↦ mqpExplosiveLimitPGF a s /
          (1 + mbpIntegralTransform a s / t) ^ (1 + 1 / ν)) atTop
          (𝓝 (mqpExplosiveLimitPGF a s)) := by
        have h := (tendsto_const_nhds (x := mqpExplosiveLimitPGF a s)).div hpow one_ne_zero
        rw [div_one] at h
        exact h.congr fun _ ↦ rfl
      have hM_nn : 0 ≤ mbpIntegralTransform a s :=
        (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hs.1 (hq1 ▸ hs.2)).1
      have h_ne : ∀ᶠ t : ℝ in atTop,
          N t / (ν * t) ^ (1 + 1 / ν) * mqpExplosiveLimitPGF a s /
            (1 + mbpIntegralTransform a s / t) ^ (1 + 1 / ν) ≠ 0 := by
        filter_upwards [hN_pos, eventually_gt_atTop (0 : ℝ)] with t hNt ht
        exact div_ne_zero (mul_ne_zero
          (div_ne_zero hNt.ne' (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 + 1 / ν)).ne') hπ_pos.ne')
          (Real.rpow_pos_of_pos (by positivity) (1 + 1 / ν)).ne'
      have h_lim1 := ((Asymptotics.isEquivalent_iff_tendsto_one h_ne).mp
        (hpart2 i hi s ⟨hs_pos, hs.2⟩)).mul h_rhs_lim
      rw [one_mul] at h_lim1
      refine h_lim1.congr' ?_
      filter_upwards [hN_pos, eventually_gt_atTop (0 : ℝ)] with t hNt ht
      have hνt_ne := (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 + 1 / ν)).ne'
      have hbase_ne := (Real.rpow_pos_of_pos (by positivity : 0 < 1 + mbpIntegralTransform a s / t)
        (1 + 1 / ν)).ne'
      simp only [Pi.div_apply]
      field_simp [hNt.ne', hνt_ne, hπ_pos.ne', hbase_ne]
  have hpart3 : IsMQPInvariantMeasure a (mqpExplosiveLimitCoeff a) := by
    have heq : mqpExplosiveLimitCoeff a = fun j : ℕ ↦
        if j = 0 then 0 else (1 / a 0) * (j : ℝ) * mbpExtinctionProb a ^ (j - 1) *
          mbpRatioLimit a j := by
      ext j
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · rw [mqpExplosiveLimitCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
          hq1, one_pow, mul_one]; ring
    rw [heq]
    exact isMQPInvariantMeasure_const_mul_nat_mul_pow_mul_mbpRatioLimit ha
      (div_nonneg zero_le_one har.a_zero_pos.le)
  have h_prod_one : Tendsto (fun x : ℝ ↦ mbpInvSlowlyVarying L x * L x) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL_sv.eventually_ne_zero] with x hx
    rw [mbpInvSlowlyVarying_def, inv_mul_cancel₀ hx]
  have h_prod_nat : Tendsto (fun n : ℕ ↦ mbpInvSlowlyVarying L n * L n) atTop (𝓝 1) :=
    h_prod_one.comp tendsto_natCast_atTop_atTop
  have h_π_hl : (fun r : ℝ ↦ ∑' j : ℕ, mqpExplosiveLimitCoeff a j * r ^ j) ~[𝓝[<] (1 : ℝ)]
      (fun r : ℝ ↦ 1 * (1 - r) ^ (-(1 + ν)) * (L (1 - r)⁻¹)⁻¹) := by
    have h_lhs : (fun r : ℝ ↦ ∑' j : ℕ, mqpExplosiveLimitCoeff a j * r ^ j) =
        mqpExplosiveLimitPGF a := by ext r; rw [mqpExplosiveLimitPGF_def]
    have h_rhs : (fun r : ℝ ↦ r / ((1 - r) ^ (1 + ν) * L (1 / (1 - r)))) ~[𝓝[<] (1 : ℝ)]
        (fun r : ℝ ↦ 1 * (1 - r) ^ (-(1 + ν)) * (L (1 - r)⁻¹)⁻¹) := by
      refine Asymptotics.isEquivalent_of_tendsto_one ?_
      have h_inv_top : Tendsto (fun r : ℝ ↦ (1 - r)⁻¹) (𝓝[<] 1) atTop := by
        refine tendsto_inv_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (eventually_mem_nhdsWithin.mono fun r (hr : r < 1) ↦ sub_pos.mpr hr))
        have h0 : Tendsto (fun r : ℝ ↦ (1 : ℝ) - r) (𝓝[<] 1) (𝓝 (1 - 1)) :=
          tendsto_const_nhds.sub ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds)
        rwa [sub_self] at h0
      refine ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one, h_inv_top.eventually hL_sv.eventually_ne_zero]
        with r hr hLr
      have h1r : 0 < 1 - r := sub_pos.mpr hr.2
      simp only [id_eq, Pi.div_apply]
      rw [one_div (1 - r), Real.rpow_neg h1r.le]
      field_simp [(Real.rpow_pos_of_pos h1r (1 + ν)).ne', hLr]
    rw [h_lhs]
    exact (EventuallyEq.isEquivalent (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one)
      fun r hr ↦ (mqpExplosiveLimitPGF_eq ha hrv hr.1.le hr.2).2.1)).trans h_rhs
  have hπ_nn : ∀ j : ℕ, 0 ≤ mqpExplosiveLimitCoeff a j := fun j ↦ by
    rw [mqpExplosiveLimitCoeff_def]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg j) (mbpRatioLimit_nonneg ha j)) har.a_zero_pos.le
  have h_hl := hL_sv.inv.isEquivalent_sum_range_of_isEquivalent_powerSeries hL_meas.inv
    (by linarith : 0 ≤ 1 + ν) zero_lt_one hπ_nn
    (fun r hr ↦ (mqpExplosiveLimitPGF_eq ha hrv hr.1.le hr.2).1.summable) h_π_hl
  have h_sv_succ : Tendsto (fun n : ℕ ↦ L (n + 1 : ℕ) / L n) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hL_sv.tendstoUniformlyOn_div_mul_right hL_meas zero_lt_one (b := 2)) ε hε)
    refine ⟨max 1 ⌈X⌉₊, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_left 1 ⌈X⌉₊).trans hn
    have hc : ((n + 1 : ℕ) : ℝ) / n ∈ Icc (1 : ℝ) 2 :=
      ⟨(one_le_div hn_pos).mpr (by exact_mod_cast n.le_succ), (div_le_iff₀ hn_pos).mpr
        (by exact_mod_cast (by have := (le_max_left 1 ⌈X⌉₊).trans hn; omega : n + 1 ≤ 2 * n))⟩
    have hstep := hX n
      ((Nat.le_ceil X).trans (by exact_mod_cast (le_max_right 1 ⌈X⌉₊).trans hn)) _ hc
    rwa [mul_div_cancel₀ _ hn_pos.ne', dist_comm] at hstep
  have h_shift1 : (fun n : ℕ ↦ (1 / Real.Gamma ((1 + ν) + 1)) *
      ((n + 1 : ℕ) : ℝ) ^ (1 + ν) * (L (n + 1 : ℕ))⁻¹) ~[atTop]
      (fun n : ℕ ↦ 1 / Real.Gamma (2 + ν) * (n : ℝ) ^ (1 + ν) * mbpInvSlowlyVarying L n) := by
    have hΓ_pos : 0 < Real.Gamma (2 + ν) := Real.Gamma_pos_of_pos (by linarith)
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have h1n : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1n
    have h_rat := (h1n.rpow_const (p := 1 + ν) (Or.inl one_ne_zero)).div h_sv_succ one_ne_zero
    rw [Real.one_rpow, div_one] at h_rat
    refine h_rat.congr' ?_
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually hL_sv.eventually_ne_zero,
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
        hL_sv.eventually_ne_zero] with n hn hLn hLn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ((n + 1 : ℕ) : ℝ) / n = 1 + (n : ℝ)⁻¹ := by push_cast; field_simp [hn_pos.ne']
    simp only [Pi.div_apply, Function.comp_apply] at hLn1 ⊢
    rw [← h1, Real.div_rpow (by positivity) hn_pos.le, show (1 + ν) + 1 = 2 + ν by ring,
      mbpInvSlowlyVarying_def]
    field_simp [hΓ_pos.ne', (Real.rpow_pos_of_pos hn_pos (1 + ν)).ne', hLn, hLn1]
  have h_Icc_eq : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mqpExplosiveLimitCoeff a j) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), mqpExplosiveLimitCoeff a j := by
    ext n
    have h_bot := Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n) (mqpExplosiveLimitCoeff a)
    rw [Finset.range_eq_Ico, h_bot, mqpExplosiveLimitCoeff_zero, zero_add]
    congr 1
  have h_sum_asymp : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mqpExplosiveLimitCoeff a j) ~[atTop]
      (fun n : ℕ ↦ 1 / Real.Gamma (2 + ν) * (n : ℝ) ^ (1 + ν) * mbpInvSlowlyVarying L n) := by
    rw [h_Icc_eq]; exact (h_hl.comp_tendsto (tendsto_add_atTop_nat 1)).trans h_shift1
  let c : ℝ := 1 / Real.Gamma (2 + ν)
  have hc_pos : 0 < c := div_pos zero_lt_one (Real.Gamma_pos_of_pos (by linarith))
  let L_π : ℝ → ℝ := fun x ↦
    if 1 ≤ x then (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, mqpExplosiveLimitCoeff a j) / (c * x ^ (1 + ν)) else
      mbpInvSlowlyVarying L x
  have hL_π_eq : L_π ~[atTop] mbpInvSlowlyVarying L := by
    have h_fl_top : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
    have h_rat1 : Tendsto (fun x : ℝ ↦ (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, mqpExplosiveLimitCoeff a j) /
        (c * (⌊x⌋₊ : ℝ) ^ (1 + ν) * mbpInvSlowlyVarying L ⌊x⌋₊)) atTop (𝓝 1) := by
      have hne : ∀ᶠ n : ℕ in atTop,
          c * (n : ℝ) ^ (1 + ν) * mbpInvSlowlyVarying L n ≠ 0 := by
        filter_upwards [eventually_gt_atTop 0,
          tendsto_natCast_atTop_atTop.eventually hL_sv.eventually_ne_zero] with n hn hLn
        rw [mbpInvSlowlyVarying_def]
        exact mul_ne_zero (mul_ne_zero hc_pos.ne'
          (Real.rpow_pos_of_pos (by exact_mod_cast hn) (1 + ν)).ne') (inv_ne_zero hLn)
      exact ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp h_sum_asymp).comp h_fl_top
    have h_rat2 : Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ : ℝ) / x) ^ (1 + ν)) atTop (𝓝 1) := by
      have h_div : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) := by
        have h_low : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_low tendsto_const_nhds ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          have hx_pos : 0 < x := zero_lt_one.trans_le hx
          rw [one_sub_div hx_pos.ne']
          exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor x).le hx_pos.le
        · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
          exact (div_le_one (zero_lt_one.trans_le hx)).mpr (Nat.floor_le (by linarith))
      have hpow :=
        (Real.continuousAt_rpow_const (1 : ℝ) (1 + ν) (Or.inl one_ne_zero)).tendsto.comp h_div
      rwa [Real.one_rpow] at hpow
    have h_rat3 : Tendsto (fun x : ℝ ↦ mbpInvSlowlyVarying L ⌊x⌋₊ / mbpInvSlowlyVarying L x)
        atTop (𝓝 1) := by
      have hunif := Metric.tendstoUniformlyOn_iff.mp
        (hL_sv.inv.tendstoUniformlyOn_div hL_meas.inv (a := 1) (b := 2) zero_lt_one)
      have hlim_inv : Tendsto (fun x : ℝ ↦
          mbpInvSlowlyVarying L x / mbpInvSlowlyVarying L ⌊x⌋₊) atTop (𝓝 1) := by
        rw [Metric.tendsto_atTop]; intro ε' hε'
        obtain ⟨X', hX'⟩ := eventually_atTop.mp (hunif ε' hε')
        obtain ⟨T', hT'⟩ := eventually_atTop.mp (h_fl_top.eventually_ge_atTop (max 1 ⌈X'⌉₊))
        refine ⟨max 1 T', fun x hx ↦ ?_⟩
        have hfl_ge := hT' x ((le_max_right _ _).trans hx)
        have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hfl_ge
        have hc_mem : x / (⌊x⌋₊ : ℝ) ∈ Icc (1 : ℝ) 2 := by
          refine ⟨(one_le_div hfl_pos).mpr
              (Nat.floor_le (by linarith [(le_max_left _ _).trans hx])),
            (div_le_iff₀ hfl_pos).mpr ?_⟩
          have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
          have h1_fl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hfl_ge
          linarith
        have hstep := hX' (⌊x⌋₊ : ℝ) ((Nat.le_ceil X').trans
          (by exact_mod_cast (le_max_right 1 _).trans hfl_ge)) (x / (⌊x⌋₊ : ℝ)) hc_mem
        rw [div_mul_cancel₀ _ hfl_pos.ne', ← mbpInvSlowlyVarying_def, ← mbpInvSlowlyVarying_def,
          dist_comm] at hstep
        exact hstep
      simpa using (hlim_inv.inv₀ one_ne_zero).congr fun x ↦ by simp
    refine Asymptotics.isEquivalent_of_tendsto_one ?_
    have hprod := (h_rat1.mul h_rat2).mul h_rat3
    rw [mul_one, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      h_fl_top.eventually (tendsto_natCast_atTop_atTop.eventually hL_sv.eventually_ne_zero),
      hL_sv.eventually_ne_zero] with x hx hLfl hLx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
    simp only [Pi.div_apply]
    dsimp only [L_π]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Real.div_rpow hfl_pos.le hx_pos.le,
      mbpInvSlowlyVarying_def, mbpInvSlowlyVarying_def]
    field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hx_pos (1 + ν)).ne',
      (Real.rpow_pos_of_pos hfl_pos (1 + ν)).ne', hLfl, hLx]
  have hL_π_inv : L_π ~[atTop] fun x : ℝ ↦ (L x)⁻¹ := by
    rw [← funext (mbpInvSlowlyVarying_def L)]; exact hL_π_eq
  have hL_π_sv : Asymptotics.IsSlowlyVarying L_π := hL_sv.inv.of_isEquivalent hL_π_inv
  have h_prod_π : Tendsto (fun x : ℝ ↦ L_π x * L x) atTop (𝓝 1) := by
    have hmul := ((Asymptotics.isEquivalent_iff_tendsto_one
      (hL_sv.inv.eventually_ne_zero)).mp hL_π_inv).mul h_prod_one
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [hL_sv.eventually_ne_zero] with x hx
    simp only [Pi.div_apply]
    rw [mbpInvSlowlyVarying_def]
    field_simp [hx]
  refine ⟨hpart1, hpart2, hpart3, h_prod_nat, h_sum_asymp, L_π, hL_π_sv, h_prod_π,
    fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcx_ne : c * (n : ℝ) ^ (1 + ν) ≠ 0 :=
    mul_ne_zero hc_pos.ne' (Real.rpow_pos_of_pos (by positivity) (1 + ν)).ne'
  dsimp only [L_π]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h), Nat.floor_natCast]
  exact (mul_div_cancel₀ _ hcx_ne).symm

/-- Theorem 19: if the MQP is explosive ($\beta = 1$) with critical regular variation (1.7) and
norming function $\mathcal{N}(t)$ satisfying (2.3), then for every $i \ge 1$,
$(\nu t)^{1 + 1/\nu} \mathcal{Q}_{i1}(t) \sim \frac{\mathcal{N}(t)}{a_0}$ as $t \to +\infty$. -/
theorem theorem19 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hexp : IsExplosiveMQP a)
    (hrv : HasCriticalRegularVariation a ν L) (hN : IsCriticalNormingSeq L ν N)
    {i : ℕ} (hi : 1 ≤ i) :
    (fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) * mqpTransitionProb a i 1 t) ~[atTop]
      (fun t : ℝ ↦ N t / a 0) := by
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hβ1 : mbpDecayBase a = 1 := (isExplosiveMQP_iff a).mp hexp
  have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hrat_lim : Tendsto (fun t : ℝ ↦ (1 / (i : ℝ)) *
      (mbpTransitionProb a i 1 t / mbpTransitionProb a 1 1 t)) atTop (𝓝 1) := by
    have h := (tendsto_mbpTransitionProb_div_one_one ha hi le_rfl).const_mul (1 / (i : ℝ))
    rwa [hq1, one_pow, mul_one, mbpRatioLimit_one ha, mul_one, one_div_mul_cancel hi0] at h
  have hrat_eq : (fun t : ℝ ↦ (1 / (i : ℝ)) *
      (mbpTransitionProb a i 1 t / mbpTransitionProb a 1 1 t)) ~[atTop] (fun _ : ℝ ↦ (1 : ℝ)) :=
    (Asymptotics.isEquivalent_const_iff_tendsto one_ne_zero).mpr hrat_lim
  have hlhs_ev : (fun t : ℝ ↦ ((1 / (i : ℝ)) *
      (mbpTransitionProb a i 1 t / mbpTransitionProb a 1 1 t)) *
      ((ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a 1 1 t)) =ᶠ[atTop]
      fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) * mqpTransitionProb a i 1 t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hp11_ne : mbpTransitionProb a 1 1 t ≠ 0 := (mbpTransitionProb_pos ha le_rfl 1 ht).ne'
    rw [mqpTransitionProb_of_pos a hi le_rfl t, hq1, hβ1, one_zpow, Real.one_rpow, mul_one, mul_one]
    field_simp [hi0, hp11_ne]; simp
  have hrhs_ev : (fun t : ℝ ↦ (1 : ℝ) * (N t / a 0)) =ᶠ[atTop] fun t : ℝ ↦ N t / a 0 :=
    Filter.Eventually.of_forall fun _ ↦ one_mul _
  exact hlhs_ev.symm.isEquivalent.trans
    ((hrat_eq.mul (theorem2 ha hrv hN)).trans hrhs_ev.isEquivalent)

end TheoremsSeventeenAndNineteen

end Papers.arxiv_2201_01941
