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

public import «Papers».arxiv_2201_01941.LocalReturnLimits
public import «Papers».arxiv_2201_01941.LambdaInvariance
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.Asymptotics.Karamata
import PaperLib.Analysis.Asymptotics.Tauberian.HardyLittlewood

/-!
# General Local Limits, Explicit Ratio Generating Functions, and $\lambda$-Positivity

This module formalizes Theorems 3, 4, 6, 7, 8, and 9, the $\sum_{j \ge 1} \mu_j$
convergence/divergence trichotomy, and Eq. (3.8) of Sections 2.2 and 3 (`main.tex` lines
559–718) of Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching
Process without finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_01941.theorem3`, `Papers.arxiv_2201_01941.theorem4`: general local limit
  theorems for $P_{ij}(t)$ in the non-critical and critical regularly varying regimes.
- `Papers.arxiv_2201_01941.mbpRatioPGF_eq_of_not_isCriticalMBP_lt_extinctionProb`,
  `Papers.arxiv_2201_01941.mbpAsymptoticFactor_div_zero_eq_rpow_mbpIntegralTransform`,
  `Papers.arxiv_2201_01941.theorem6_of_hasMQPLogCondition`,
  `Papers.arxiv_2201_01941.theorem6`,
  `Papers.arxiv_2201_01941.mbpRatioPGF_extinctionProb_of_isSupercriticalMBP`,
  `Papers.arxiv_2201_01941.mbpRatioPGF_eq_of_isCriticalMBP`,
  `Papers.arxiv_2201_01941.theorem7`: explicit generating function formulas for
  $\mathbf{M}(s)$ (Eqs. (3.4)–(3.7)).
- `Papers.arxiv_2201_01941.hasSum_mbpRatioLimit_of_isSubcriticalMBP`,
  `Papers.arxiv_2201_01941.not_summable_mbpRatioLimit_of_isSupercriticalMBP`,
  `Papers.arxiv_2201_01941.not_summable_mbpRatioLimit_of_isCriticalMBP`: convergence/divergence
  trichotomy for $\sum_{j=1}^\infty \mu_j$.
- `Papers.arxiv_2201_01941.isEquivalent_mbpRatioPGF_nhdsLT_one`,
  `Papers.arxiv_2201_01941.theorem8`: Eq. (3.8) and Tauberian partial-sum asymptotic.
- `Papers.arxiv_2201_01941.theorem9`: decay parameter $\lambda_{\mathcal{S}} = |\ln \beta|$,
  $\lambda_{\mathcal{S}}$-positivity/recurrence, and $\lambda_{\mathcal{S}}$-invariant uniqueness.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`):
  - Section 2, Theorems 3–4 (lines 562–580): `theorem3`, `theorem4`.
  - Section 3, Theorems 6–7 & Eqs. (3.4)–(3.7) (lines 629–663):
    `mbpRatioPGF_eq_of_not_isCriticalMBP_lt_extinctionProb`,
    `mbpAsymptoticFactor_div_zero_eq_rpow_mbpIntegralTransform`,
    `theorem6_of_hasMQPLogCondition`, `theorem6`,
    `mbpRatioPGF_extinctionProb_of_isSupercriticalMBP`, `mbpRatioPGF_eq_of_isCriticalMBP`,
    `theorem7`.
  - Section 3, $\sum_{j \ge 1} \mu_j$ dichotomy, Eq. (3.8), & Theorem 8 (lines 665–686):
    `hasSum_mbpRatioLimit_of_isSubcriticalMBP`,
    `not_summable_mbpRatioLimit_of_isSupercriticalMBP`,
    `not_summable_mbpRatioLimit_of_isCriticalMBP`, `isEquivalent_mbpRatioPGF_nhdsLT_one`,
    `theorem8`.
  - Section 3, Theorem 9 (lines 687–709): `theorem9`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. General multi-ancestor local limit theorems (Theorems 3 & 4) -/

section GeneralLocalLimits

/-- Non-critical multi-ancestor local limit theorem (Theorem 3): under
`HasFiniteBranchingMean a` and `¬ IsCriticalMBP a`, for all $i, j \ge 1$,
$\beta^{-t} P_{ij}(t) \sim i q^{i - 1} \mu_j \frac{|\ln \beta|}{a_0} \mathcal{A}(t; 0)$
as $t \to +\infty$, and under `HasXLogXCondition a`,
$\mathcal{A}(t; 0) \to \mathcal{A}(0) > 0$ and
$\beta^{-t} P_{ij}(t) \to i q^{i - 1} \mu_j \frac{|\ln \beta|}{a_0} \mathcal{A}(0)$. -/
theorem theorem3 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    ((fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpTransitionProb a i j t) ~[atTop]
      (fun t : ℝ ↦ (i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j *
        (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactorTime a t 0)) ∧
    (HasXLogXCondition a →
      Tendsto (fun t : ℝ ↦ mbpAsymptoticFactorTime a t 0) atTop (𝓝 (mbpAsymptoticFactor a 0)) ∧
        0 < mbpAsymptoticFactor a 0 ∧
        Tendsto (fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpTransitionProb a i j t) atTop
          (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j *
            (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactor a 0))) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hthm1, hthm1_x⟩ := theorem1 ha hnc
  let c : ℝ := (i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (by positivity) (pow_pos (mbpExtinctionProb_pos har) _))
      (mbpRatioLimit_pos ha hj)
  have hrat := (Asymptotics.isEquivalent_const_iff_tendsto hc_pos.ne').mpr
    (tendsto_mbpTransitionProb_div_one_one ha hi hj)
  have hlhs : (fun t : ℝ ↦ (mbpTransitionProb a i j t / mbpTransitionProb a 1 1 t) *
      (mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t)) =ᶠ[atTop]
      fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpTransitionProb a i j t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [(mbpTransitionProb_pos ha le_rfl 1 ht).ne']
  have hrhs : (fun t : ℝ ↦ c * (|Real.log (mbpDecayBase a)| / a 0 *
      mbpAsymptoticFactorTime a t 0)) =ᶠ[atTop] fun t : ℝ ↦
      c * (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactorTime a t 0 :=
    Filter.Eventually.of_forall fun _ ↦ by ring
  have hpart1 : (fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpTransitionProb a i j t) ~[atTop]
      (fun t : ℝ ↦ c * (|Real.log (mbpDecayBase a)| / a 0) * mbpAsymptoticFactorTime a t 0) :=
    hlhs.symm.isEquivalent.trans ((hrat.mul hthm1).trans hrhs.isEquivalent)
  refine ⟨hpart1, fun hx ↦ ?_⟩
  obtain ⟨hA_lim, hA_pos, _⟩ := hthm1_x hx
  exact ⟨hA_lim, hA_pos, hpart1.symm.tendsto_nhds (tendsto_const_nhds.mul hA_lim)⟩

/-- Critical multi-ancestor local limit theorem (Theorem 4): under `HasFiniteBranchingMean a`,
`HasCriticalRegularVariation a ν L`, and `IsCriticalNormingSeq L ν N`, for all $i, j \ge 1$,
$(\nu t)^{1 + 1/\nu} P_{ij}(t) \sim \frac{i \mu_j}{a_0} \mathcal{N}(t)$ as $t \to +\infty$. -/
theorem theorem4 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    (hN : IsCriticalNormingSeq L ν N) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    (fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a i j t) ~[atTop]
      (fun t : ℝ ↦ (i : ℝ) * mbpRatioLimit a j / a 0 * N t) := by
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  let c : ℝ := (i : ℝ) * mbpRatioLimit a j
  have hc_pos : 0 < c := mul_pos (by positivity) (mbpRatioLimit_pos ha hj)
  have hrat := (Asymptotics.isEquivalent_const_iff_tendsto hc_pos.ne').mpr (by
    have h := tendsto_mbpTransitionProb_div_one_one ha hi hj
    rwa [hq1, one_pow, mul_one] at h)
  have hlhs : (fun t : ℝ ↦ (mbpTransitionProb a i j t / mbpTransitionProb a 1 1 t) *
      ((ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a 1 1 t)) =ᶠ[atTop]
      fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a i j t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [(mbpTransitionProb_pos ha le_rfl 1 ht).ne']
  have hrhs : (fun t : ℝ ↦ c * (N t / a 0)) =ᶠ[atTop] fun t : ℝ ↦ c / a 0 * N t :=
    Filter.Eventually.of_forall fun _ ↦ by ring
  exact hlhs.symm.isEquivalent.trans
    ((hrat.mul (theorem2 ha hrv hN)).trans hrhs.isEquivalent)

end GeneralLocalLimits

/-! ### 2. Explicit formulas for $\mathbf{M}(s)$ (Theorems 6 & 7) -/

section ExplicitRatioPGF

/-- Explicit formula for $\mathbf{M}(s)$ on $[0, q)$ without logarithmic moment hypotheses: under
`HasFiniteBranchingMean a` and `¬ IsCriticalMBP a`, for every $0 \le s < q$,
$\mathbf{M}(s) = \frac{a_0}{|f'(q)|}(1 - \beta^{\mathcal{M}(s)})$. -/
theorem mbpRatioPGF_eq_of_not_isCriticalMBP_lt_extinctionProb {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) {s : ℝ} (hs0 : 0 ≤ s)
    (hsq : s < mbpExtinctionProb a) :
    mbpRatioPGF a s = a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| *
      (1 - mbpDecayBase a ^ mbpIntegralTransform a s) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hfq_neg : mbpInfinitesimalPGFDeriv a q < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      fun h0 ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, h0⟩)
  have hβ0 : 0 < mbpDecayBase a := mbpDecayBase_pos a
  let g : ℝ → ℝ := fun u ↦ a 0 / (-mbpInfinitesimalPGFDeriv a q) *
    (1 - mbpDecayBase a ^ mbpIntegralTransform a u)
  have hcont_M : ContinuousOn (mbpIntegralTransform a) (Icc 0 s) := fun u hu ↦
    (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hu.1
      (hu.2.trans_lt hsq)).2.1.continuousAt.continuousWithinAt
  have hcont_g : ContinuousOn g (Icc 0 s) := ContinuousOn.mul continuousOn_const
    (continuousOn_const.sub (continuousOn_const.rpow hcont_M fun _ _ ↦ Or.inl hβ0.ne'))
  have hd_g : ∀ u ∈ Ioo (0 : ℝ) s,
      HasDerivAt g (a 0 / mbpInfinitesimalPGF a u *
        mbpDecayBase a ^ mbpIntegralTransform a u) u := fun u hu ↦ by
    have hM := (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hu.1.le (hu.2.trans hsq)).2.1
    refine (((hasDerivAt_const u (1 : ℝ)).sub (hM.const_rpow hβ0)).const_mul
      (a 0 / (-mbpInfinitesimalPGFDeriv a q))).congr_deriv ?_
    rw [mbpDecayBase_def, Real.log_exp]; field_simp [hfq_neg.ne]; ring
  have hcont_Ψ : ContinuousOn (fun u : ℝ ↦ a 0 / mbpInfinitesimalPGF a u *
      mbpDecayBase a ^ mbpIntegralTransform a u) (Icc 0 s) :=
    (ContinuousOn.div continuousOn_const
      ((continuousOn_mbpInfinitesimalPGF har).mono fun u (hu : u ∈ Icc 0 s) ↦
        ⟨by linarith [hu.1], (hu.2.trans_lt hsq).le.trans (mbpExtinctionProb_le_one har)⟩)
      fun u (hu : u ∈ Icc 0 s) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1
        (hu.2.trans_lt hsq)).ne').mul
      (continuousOn_const.rpow hcont_M fun _ _ ↦ Or.inl hβ0.ne')
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0 hcont_g hd_g
    (hcont_Ψ.intervalIntegrable_of_Icc hs0)
  rw [show g 0 = 0 by simp [g], sub_zero, ← mbpRatioPGF_eq_integral ha hs0 hsq] at hftc
  rwa [abs_of_neg hfq_neg]

/-- Explicit exponential-integral identity $\mathcal{A}(s) / \mathcal{A}(0) =
\beta^{\mathcal{M}(s)}$ on $[0, q)$ under `HasMQPLogCondition a`. -/
theorem mbpAsymptoticFactor_div_zero_eq_rpow_mbpIntegralTransform {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a)
    {s : ℝ} (hs0 : 0 ≤ s) (hsq : s < mbpExtinctionProb a) :
    mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0 =
      mbpDecayBase a ^ mbpIntegralTransform a s := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  let g : ℝ → ℝ := fun u ↦ 1 / (u - q) - mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u
  have hg_int : IntegrableOn g (Ioo 0 q) volume :=
    (integrableOn_mbpAsymptoticIntegrand_iff_hasMQPLogCondition ha hnc).mpr hlog
  have hA_split : mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0 =
      ((q - s) / q) * Real.exp (-(∫ u in (0 : ℝ)..s, g u)) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hs0).mpr
        (hg_int.mono_set (Ioo_subset_Ioo_right hsq.le)))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hsq.le).mpr
        (hg_int.mono_set (Ioo_subset_Ioo_left hs0)))
    rw [mbpAsymptoticFactor_def, mbpAsymptoticFactor_def, sub_zero, mul_div_mul_comm,
      ← Real.exp_sub, show (∫ u in s..q, g u) - ∫ u in (0 : ℝ)..q, g u =
        -(∫ u in (0 : ℝ)..s, g u) by linarith]
  have h1_int : IntervalIntegrable (fun u : ℝ ↦ 1 / (u - q)) volume 0 s :=
    (ContinuousOn.div continuousOn_const (continuousOn_id.sub continuousOn_const)
      fun u (hu : u ∈ Icc 0 s) ↦ sub_ne_zero.mpr (hu.2.trans_lt hsq).ne).intervalIntegrable_of_Icc
        hs0
  have h2_int : IntervalIntegrable
      (fun u : ℝ ↦ mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u) volume 0 s :=
    (ContinuousOn.div continuousOn_const
      ((continuousOn_mbpInfinitesimalPGF har).mono fun u (hu : u ∈ Icc 0 s) ↦
        ⟨by linarith [hu.1], (hu.2.trans_lt hsq).le.trans (mbpExtinctionProb_le_one har)⟩)
      fun u (hu : u ∈ Icc 0 s) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1
        (hu.2.trans_lt hsq)).ne').intervalIntegrable_of_Icc hs0
  have h1_eval : ∫ u in (0 : ℝ)..s, 1 / (u - q) = Real.log ((q - s) / q) := by
    have hcont_log : ContinuousOn (fun u : ℝ ↦ Real.log (q - u)) (Icc 0 s) :=
      ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        fun u (hu : u ∈ Icc 0 s) ↦ sub_ne_zero.mpr (hu.2.trans_lt hsq).ne'
    have hderiv_log : ∀ u ∈ Ioo (0 : ℝ) s,
        HasDerivAt (fun x : ℝ ↦ Real.log (q - x)) (1 / (u - q)) u := fun u hu ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ q - x) (-1) u :=
        ((hasDerivAt_const u q).sub (hasDerivAt_id' u)).congr_deriv (by ring)
      refine (h1.log (sub_pos.mpr (hu.2.trans hsq)).ne').congr_deriv ?_
      rw [neg_div, one_div, ← inv_neg, neg_sub, ← one_div]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs0 hcont_log hderiv_log h1_int,
      sub_zero, ← Real.log_div (sub_pos.mpr hsq).ne' hq0.ne']
  have h2_eval : ∫ u in (0 : ℝ)..s, mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a u =
      mbpInfinitesimalPGFDeriv a q * mbpIntegralTransform a s := by
    simp only [div_eq_mul_inv, intervalIntegral.integral_const_mul, mbpIntegralTransform_def,
      one_mul]
  rw [hA_split, intervalIntegral.integral_sub h1_int h2_int, h1_eval, h2_eval, neg_sub,
    Real.exp_sub, Real.exp_log (div_pos (sub_pos.mpr hsq) hq0),
    mul_div_cancel₀ _ (div_pos (sub_pos.mpr hsq) hq0).ne',
    ← Real.log_exp (mbpInfinitesimalPGFDeriv a q), ← mbpDecayBase_def,
    ← Real.rpow_def_of_pos (mbpDecayBase_pos a)]

/-- Explicit formula for $\mathbf{M}(s)$ for all $s \in [0, 1)$ in the non-critical regime
(Theorem 6) under `HasMQPLogCondition a`:
$\mathbf{M}(s) = \frac{a_0}{|f'(q)|} (1 - \mathcal{A}(s) / \mathcal{A}(0))$. -/
theorem theorem6_of_hasMQPLogCondition {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hlog : HasMQPLogCondition a) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s < 1) :
    mbpRatioPGF a s = a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| *
      (1 - mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0) := by
  have har := ha.isMarkovBranchingRates
  have hfq_neg : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      fun h0 ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, h0⟩)
  have hA0_pos : 0 < mbpAsymptoticFactor a 0 := (mbpAsymptoticFactor_zero_pos ha hnc hlog).2
  have hlogβ :
      |Real.log (mbpDecayBase a)| = -mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by
    rw [abs_of_neg (Real.log_neg (mbpDecayBase_pos a)
      ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)), mbpDecayBase_def, Real.log_exp]
  have hA_lim0 := tendsto_mbpAsymptoticFactorTime ha hnc hlog le_rfl zero_lt_one
  have hP11_lim := (theorem1 ha hnc).1.symm.tendsto_nhds (tendsto_const_nhds.mul hA_lim0)
  have h_quot_lim := (hA_lim0.sub (tendsto_mbpAsymptoticFactorTime ha hnc hlog hs0 hs1)).div
    hP11_lim (mul_pos (div_pos (hlogβ ▸ neg_pos.mpr hfq_neg) har.a_zero_pos) hA0_pos).ne'
  have h_ev : (fun t : ℝ ↦
      (mbpAsymptoticFactorTime a t 0 - mbpAsymptoticFactorTime a t s) /
        (mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t)) =ᶠ[atTop]
      fun t : ℝ ↦ mbpRatioPGFTime a 1 t s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h0 := lemma1_noncritical ha ht.le le_rfl zero_lt_one
    have hs' := lemma1_noncritical ha ht.le hs0 hs1
    rw [mbpRemainder_def] at h0 hs'
    rw [(mbpRatioPGFTime_one_eq ha ht hs0 hs1).1, show mbpPGF a t s - mbpPGF a t 0 =
      (mbpAsymptoticFactorTime a t 0 - mbpAsymptoticFactorTime a t s) * mbpDecayBase a ^ t by
        linarith, Real.rpow_neg (mbpDecayBase_pos a).le t]
    field_simp [(Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne']
  have heq :=
    tendsto_nhds_unique (h_quot_lim.congr' h_ev) (tendsto_mbpRatioPGFTime_one ha hs0 hs1)
  rw [← heq, abs_of_neg hfq_neg, ← hlogβ]
  field_simp [har.a_zero_pos.ne', hA0_pos.ne', (hlogβ ▸ neg_pos.mpr hfq_neg).ne']

/-- Explicit formula for $\mathbf{M}(s)$ for all $s \in [0, 1)$ in the non-critical regime
(Theorem 6) under `HasXLogXCondition a`:
$\mathbf{M}(s) = \frac{a_0}{|f'(q)|} (1 - \mathcal{A}(s) / \mathcal{A}(0))$. -/
theorem theorem6 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a)
    (hx : HasXLogXCondition a) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRatioPGF a s = a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| *
      (1 - mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0) :=
  theorem6_of_hasMQPLogCondition ha hnc
    (hasMQPLogCondition_of_hasXLogXCondition ha.isMarkovBranchingRates hx) hs0 hs1

/-- Value of $\mathbf{M}(q)$ in the supercritical case: when `IsSupercriticalMBP a`,
$\mathbf{M}(q) = \frac{a_0}{|f'(q)|}$. -/
theorem mbpRatioPGF_extinctionProb_of_isSupercriticalMBP {a : ℕ → ℝ}
    (hsup : IsSupercriticalMBP a) :
    mbpRatioPGF a (mbpExtinctionProb a) =
      a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| := by
  have ha := hsup.hasFiniteBranchingMean
  have hnc : ¬ IsCriticalMBP a := fun hc ↦ hsup.branchingMean_pos.ne' hc.branchingMean_eq_zero
  simpa [mbpAsymptoticFactor_extinctionProb] using theorem6_of_hasMQPLogCondition ha hnc
    (hasMQPLogCondition_of_isSupercriticalMBP hsup)
    (mbpExtinctionProb_pos ha.isMarkovBranchingRates).le
    ((mbpExtinctionProb_lt_one_iff ha).mpr hsup.branchingMean_pos)

/-- Critical ratio generating function identity: under `IsCriticalMBP a`, for every
$s \in [0, 1)$, $\mathbf{M}(s) = a_0 \mathcal{M}(s)$. -/
theorem mbpRatioPGF_eq_of_isCriticalMBP {a : ℕ → ℝ} (hcrit : IsCriticalMBP a) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRatioPGF a s = a 0 * mbpIntegralTransform a s := by
  have ha := hcrit.hasFiniteBranchingMean
  have hq1 : mbpExtinctionProb a = 1 :=
    (mbpExtinctionProb_eq_one_iff ha).mpr hcrit.branchingMean_eq_zero.le
  rw [mbpRatioPGF_eq_integral ha hs0 (hq1 ▸ hs1)]
  simp only [(mbpDecayBase_eq_one_iff ha).mpr hcrit.branchingMean_eq_zero, Real.one_rpow, mul_one,
    div_eq_mul_inv, intervalIntegral.integral_const_mul, mbpIntegralTransform_def, one_mul]

/-- Critical ratio generating function identity (Theorem 7): under `HasFiniteBranchingMean a`
and `HasCriticalRegularVariation a ν L`, for every $s \in [0, 1)$,
$\mathbf{M}(s) = a_0 \mathcal{M}(s)$. -/
theorem theorem7 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} (ha : HasFiniteBranchingMean a)
    (hrv : HasCriticalRegularVariation a ν L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRatioPGF a s = a 0 * mbpIntegralTransform a s := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hν0 : 0 < ν := ((hasCriticalRegularVariation_iff a ν L).mp hrv).1
  have hthm2 := theorem2 ha hrv (isCriticalNormingSeq_mbpCriticalNorming ha hrv)
  have hq_pos : ∀ t ≥ 0, 0 < mbpSurvivalProb a t := fun t ht ↦ by
    rw [mbpSurvivalProb_def, hq1]
    exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht le_rfl zero_lt_one)
  have hN_ne : ∀ᶠ t : ℝ in atTop, mbpCriticalNorming a ν t / a 0 ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [mbpCriticalNorming_def]
    exact div_ne_zero (mul_pos (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν))
      (hq_pos t ht.le)).ne' har.a_zero_pos.ne'
  have hq_div_P11 : Tendsto (fun t : ℝ ↦ mbpSurvivalProb a t /
      ((ν * t) * mbpTransitionProb a 1 1 t)) atTop (𝓝 (a 0)) := by
    have h2 := (((Asymptotics.isEquivalent_iff_tendsto_one hN_ne).mp hthm2).inv₀
      one_ne_zero).const_mul (a 0)
    rw [inv_one, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hνt : 0 < ν * t := mul_pos hν0 ht
    change a 0 * (((ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a 1 1 t) /
      (mbpCriticalNorming a ν t / a 0))⁻¹ =
      mbpSurvivalProb a t / ((ν * t) * mbpTransitionProb a 1 1 t)
    rw [mbpCriticalNorming_def, Real.rpow_add hνt, Real.rpow_one]
    field_simp [har.a_zero_pos.ne', hνt.ne',
      (mbpTransitionProb_pos ha le_rfl 1 ht).ne', (Real.rpow_pos_of_pos hνt (1 / ν)).ne']
  have hM_lim := (tendsto_critical_remainder_ratio_sub ha hrv hs0 hs1).mul hq_div_P11
  have heq : (fun t : ℝ ↦ ν * t * (1 - mbpRemainder a t s / mbpSurvivalProb a t) *
      (mbpSurvivalProb a t / (ν * t * mbpTransitionProb a 1 1 t))) =ᶠ[atTop]
      fun t : ℝ ↦ mbpRatioPGFTime a 1 t s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hsub : mbpPGF a t s - mbpPGF a t 0 = mbpSurvivalProb a t - mbpRemainder a t s := by
      rw [mbpSurvivalProb_def, mbpRemainder_def]; ring
    rw [(mbpRatioPGFTime_one_eq ha ht hs0 hs1).1, hsub]
    field_simp [(hq_pos t ht.le).ne', (mul_pos hν0 ht).ne',
      (mbpTransitionProb_pos ha le_rfl 1 ht).ne']
  rw [mul_comm] at hM_lim
  exact tendsto_nhds_unique (tendsto_mbpRatioPGFTime_one ha hs0 hs1) (hM_lim.congr' heq)

end ExplicitRatioPGF

/-! ### 3. Convergence/divergence of $\sum \mu_j$, Eq. (3.8), and Theorem 8 -/

section SumDichotomyAndTheorem8

private lemma tendsto_one_sub_nhdsLT_one :
    Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
    (eventually_mem_nhdsWithin.mono fun _ h ↦ sub_pos.mpr h)
  simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds)

private lemma tendsto_mbpIntegralTransform_nhdsLT_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hq1 : mbpExtinctionProb a = 1) :
    Tendsto (mbpIntegralTransform a) (𝓝[<] 1) atTop := by
  have har := ha.isMarkovBranchingRates
  let C : ℝ := ∑' j : ℕ, |(j : ℝ) * a j|
  have hC_pos : 0 < C := by
    have h1 : 0 < |((1 : ℕ) : ℝ) * a 1| := by
      rw [Nat.cast_one, one_mul, abs_of_neg har.a_one_lt_zero]; exact har.neg_a_one_pos
    exact h1.trans_le (ha.summable_abs_mul.le_tsum 1 fun _ _ ↦ abs_nonneg _)
  have h_log_lim : Tendsto (fun s : ℝ ↦ -Real.log (1 - s) / C) (𝓝[<] 1) atTop :=
    (tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one)).atTop_div_const hC_pos
  refine tendsto_atTop_mono' (𝓝[<] 1) ?_ h_log_lim
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  have hcont_log : ContinuousOn (fun u : ℝ ↦ -Real.log (1 - u) / C) (Icc 0 s) :=
    ((ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun u hu ↦
      sub_ne_zero.mpr (hu.2.trans_lt hs.2).ne').neg).div_const C
  have hd_log : ∀ u ∈ Ioo (0 : ℝ) s,
      HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x) / C) (1 / (C * (1 - u))) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id' u)).congr_deriv (by ring)
    refine (((h1.log (sub_pos.mpr (hu.2.trans hs.2)).ne').neg).div_const C).congr_deriv ?_
    field_simp [hC_pos.ne', (sub_pos.mpr (hu.2.trans hs.2)).ne']
  have h_int1 : IntervalIntegrable (fun u : ℝ ↦ 1 / (C * (1 - u))) volume 0 s :=
    (ContinuousOn.div continuousOn_const
      (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
      fun u (hu : u ∈ Icc 0 s) ↦ mul_ne_zero hC_pos.ne'
        (sub_pos.mpr (hu.2.trans_lt hs.2)).ne').intervalIntegrable_of_Icc hs.1.le
  have h_int2 : IntervalIntegrable (fun u : ℝ ↦ 1 / mbpInfinitesimalPGF a u) volume 0 s :=
    (ContinuousOn.div continuousOn_const
      ((continuousOn_mbpInfinitesimalPGF har).mono fun u (hu : u ∈ Icc 0 s) ↦
        ⟨by linarith [hu.1], (hu.2.trans_lt hs.2).le⟩)
      fun u (hu : u ∈ Icc 0 s) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1
        (hq1 ▸ (hu.2.trans_lt hs.2))).ne').intervalIntegrable_of_Icc hs.1.le
  have hftc :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1.le hcont_log hd_log h_int1
  simp only [sub_zero, Real.log_one, neg_zero, zero_div] at hftc
  rw [← hftc, mbpIntegralTransform_def]
  refine intervalIntegral.integral_mono_on hs.1.le h_int1 h_int2 fun u hu ↦ ?_
  have hfu_pos := mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hu.1
    (hq1 ▸ (hu.2.trans_lt hs.2))
  have hlip := abs_mbpInfinitesimalPGF_sub_le ha (x := u) (y := 1)
    ⟨by linarith [hu.1], (hu.2.trans_lt hs.2).le⟩ ⟨by norm_num, le_rfl⟩
  rw [mbpInfinitesimalPGF_one har, sub_zero, abs_of_pos hfu_pos,
    abs_of_neg (sub_neg.mpr (hu.2.trans_lt hs.2)), neg_sub] at hlip
  exact one_div_le_one_div_of_le hfu_pos hlip

/-- Convergence of $\sum_{j=1}^\infty \mu_j$ in the subcritical regime ($a < 0$):
$\sum_{j=0}^\infty \mu_j = \frac{a_0}{|a|}$ without any $x \log x$ condition. -/
theorem hasSum_mbpRatioLimit_of_isSubcriticalMBP {a : ℕ → ℝ} (hsub : IsSubcriticalMBP a) :
    HasSum (mbpRatioLimit a) (a 0 / |branchingMean a|) ∧ Summable (mbpRatioLimit a) := by
  have ha := hsub.hasFiniteBranchingMean
  have har := ha.isMarkovBranchingRates
  have hnc : ¬ IsCriticalMBP a := fun hc ↦ hsub.branchingMean_lt_zero.ne hc.branchingMean_eq_zero
  have hq1 : mbpExtinctionProb a = 1 :=
    (mbpExtinctionProb_eq_one_iff ha).mpr hsub.branchingMean_lt_zero.le
  have hM_le : ∀ s ∈ Ico (0 : ℝ) 1, mbpRatioPGF a s ≤ a 0 / |branchingMean a| := fun s hs ↦ by
    rw [mbpRatioPGF_eq_of_not_isCriticalMBP_lt_extinctionProb ha hnc hs.1 (hq1 ▸ hs.2),
      hq1, mbpInfinitesimalPGFDeriv_one ha]
    have hM_nn := (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hs.1 (hq1 ▸ hs.2)).1
    have hβ_le := Real.rpow_le_one (mbpDecayBase_pos a).le (mbpDecayBase_le_one ha) hM_nn
    have hβ_nn := Real.rpow_nonneg (mbpDecayBase_pos a).le (mbpIntegralTransform a s)
    exact mul_le_of_le_one_right (div_nonneg har.a_zero_pos.le (abs_nonneg _)) (by linarith)
  have hfin_le : ∀ u : Finset ℕ,
      ∑ j ∈ u, mbpRatioLimit a j ≤ a 0 / |branchingMean a| := fun u ↦ by
    have hlim : Tendsto (fun s : ℝ ↦ ∑ j ∈ u, mbpRatioLimit a j * s ^ j) (𝓝[<] 1)
        (𝓝 (∑ j ∈ u, mbpRatioLimit a j)) := by
      have hc : Continuous (fun s : ℝ ↦ ∑ j ∈ u, mbpRatioLimit a j * s ^ j) :=
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_pow j)
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    have hs_sum := (summable_mbpRatioLimit_mul_pow ha hs.1.le hs.2).sum_le_tsum u
      fun j _ ↦ mul_nonneg (mbpRatioLimit_nonneg ha j) (pow_nonneg hs.1.le j)
    exact (mbpRatioPGF_def a s ▸ hs_sum).trans (hM_le s ⟨hs.1.le, hs.2⟩)
  have hsumm : Summable (mbpRatioLimit a) := summable_of_sum_le (mbpRatioLimit_nonneg ha) hfin_le
  have hM_lim : Tendsto (mbpRatioPGF a) (𝓝[<] 1) (𝓝 (a 0 / |branchingMean a|)) := by
    have hlogβ_neg :=
      Real.log_neg (mbpDecayBase_pos a) ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
    have hpow_lim : Tendsto (fun s : ℝ ↦ mbpDecayBase a ^ mbpIntegralTransform a s)
        (𝓝[<] 1) (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp
        ((tendsto_mbpIntegralTransform_nhdsLT_one ha hq1).atTop_mul_const_of_neg
          hlogβ_neg)).congr fun s ↦ by
        change Real.exp (mbpIntegralTransform a s * Real.log (mbpDecayBase a)) = _
        rw [Real.rpow_def_of_pos (mbpDecayBase_pos a), mul_comm]
    have hlim_rhs : Tendsto (fun s : ℝ ↦ a 0 / |branchingMean a| *
        (1 - mbpDecayBase a ^ mbpIntegralTransform a s)) (𝓝[<] 1)
        (𝓝 (a 0 / |branchingMean a|)) := by
      simpa using (tendsto_const_nhds (x := a 0 / |branchingMean a|)).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_lim)
    refine hlim_rhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [mbpRatioPGF_eq_of_not_isCriticalMBP_lt_extinctionProb ha hnc hs.1.le (hq1 ▸ hs.2),
      hq1, mbpInfinitesimalPGFDeriv_one ha]
  have hle_tsum : a 0 / |branchingMean a| ≤ ∑' j : ℕ, mbpRatioLimit a j := by
    refine le_of_tendsto hM_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [mbpRatioPGF_def]
    exact (summable_mbpRatioLimit_mul_pow ha hs.1.le hs.2).tsum_le_tsum
      (fun j ↦ mul_le_of_le_one_right (mbpRatioLimit_nonneg ha j) (pow_le_one₀ hs.1.le hs.2.le))
      hsumm
  exact ⟨(le_antisymm (hsumm.tsum_le_of_sum_le hfin_le) hle_tsum) ▸ hsumm.hasSum, hsumm⟩

/-- Divergence of $\sum_{j=1}^\infty \mu_j$ in the supercritical regime ($a > 0$). -/
theorem not_summable_mbpRatioLimit_of_isSupercriticalMBP {a : ℕ → ℝ}
    (hsup : IsSupercriticalMBP a) : ¬ Summable (mbpRatioLimit a) := by
  intro hsumm
  have ha := hsup.hasFiniteBranchingMean
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq1 : q < 1 := (mbpExtinctionProb_lt_one_iff ha).mpr hsup.branchingMean_pos
  let S : ℝ := ∑' j : ℕ, mbpRatioLimit a j
  have hle_S : ∀ t > 0, (1 - mbpPGF a t 0) / mbpTransitionProb a 1 1 t ≤ S := fun t ht ↦ by
    have hp11_pos := mbpTransitionProb_pos ha le_rfl 1 ht
    have hrow_sum : Summable (fun j : ℕ ↦ mbpTransitionProb a 1 j t) := by
      have := isProbabilityMeasure_mbpTransitionMeasure ha 1 ht.le
      simpa [mbpTransitionProb_def] using
        (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a 1 t) (t := 1)
          (by norm_num)).summable
    have htsum_1 : ∑' j : ℕ, (if j = 0 then (0 : ℝ) else mbpTransitionProb a 1 j t) =
        1 - mbpPGF a t 0 := by
      have h0 : Summable (fun j : ℕ ↦ if j = 0 then mbpTransitionProb a 1 0 t else 0) :=
        summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by simp at hj; simp [hj]
      rw [show (fun j : ℕ ↦ if j = 0 then (0 : ℝ) else mbpTransitionProb a 1 j t) =
        fun j : ℕ ↦ mbpTransitionProb a 1 j t -
          (if j = 0 then mbpTransitionProb a 1 0 t else 0) from
            funext fun j ↦ by by_cases hj : j = 0 <;> simp [hj],
        hrow_sum.tsum_sub h0, tsum_ite_eq, tsum_mbpTransitionProb ha 1 ht.le, mbpPGF_zero_right]
    have hsplit : (∑' j : ℕ, if j = 0 then 0 else mbpTransitionProb a 1 j t /
        mbpTransitionProb a 1 1 t) = (1 - mbpPGF a t 0) / mbpTransitionProb a 1 1 t := by
      rw [← htsum_1, ← tsum_div_const]
      exact tsum_congr fun j ↦ by by_cases hj : j = 0 <;> simp [hj]
    have hs_if : Summable (fun j : ℕ ↦ if j = 0 then (0 : ℝ) else
        mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) :=
      Summable.of_nonneg_of_le (fun j ↦ by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (mbpTransitionProb_nonneg a 1 j t) hp11_pos.le) (fun j ↦ by
        split_ifs
        · exact div_nonneg (mbpTransitionProb_nonneg a 1 j t) hp11_pos.le
        · exact le_rfl) (hrow_sum.div_const (mbpTransitionProb a 1 1 t))
    refine hsplit ▸ hs_if.tsum_le_tsum (fun j ↦ ?_) hsumm
    by_cases hj : j = 0
    · simp [hj]
    · simpa [hj] using
        mbpTransitionProb_div_one_one_le_mbpRatioLimit ha (Nat.one_le_iff_ne_zero.mpr hj) ht
  have hF_lim : Tendsto (fun t : ℝ ↦ 1 - mbpPGF a t 0) atTop (𝓝 (1 - q)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_mbpPGF_atTop ha le_rfl zero_lt_one)
  have hP11_lim : Tendsto (fun t : ℝ ↦ mbpTransitionProb a 1 1 t) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Filter.mem_of_superset (eventually_gt_atTop (0 : ℝ)) fun t ht ↦
        mbpTransitionProb_pos ha le_rfl 1 ht)
    have hF_w : Tendsto (fun t : ℝ ↦ mbpPGF a t 0) atTop (𝓝[Icc (-1 : ℝ) 1] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_mbpPGF_atTop ha le_rfl zero_lt_one)
        (Filter.Eventually.of_forall fun t ↦
          ⟨by linarith [mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩],
            mbpPGF_le_one har t ⟨le_rfl, zero_le_one⟩⟩)
    have hf_lim :
        Tendsto (fun t : ℝ ↦ mbpInfinitesimalPGF a (mbpPGF a t 0) / a 0) atTop (𝓝 0) := by
      have h := (((continuousOn_mbpInfinitesimalPGF har q
        ⟨by linarith [mbpExtinctionProb_pos har], hq1.le⟩).tendsto).comp hF_w).div_const (a 0)
      rwa [show mbpInfinitesimalPGF a q / a 0 = 0 by
        rw [show q = mbpExtinctionProb a from rfl, mbpInfinitesimalPGF_mbpExtinctionProb har,
          zero_div]] at h
    exact hf_lim.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (mbpTransitionProb_one_one_eq ha ht).symm)
  obtain ⟨t, ht_pos, ht_gt⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((Filter.Tendsto.pos_mul_atTop (sub_pos.mpr hq1) hF_lim
      (tendsto_inv_nhdsGT_zero.comp hP11_lim)).eventually_gt_atTop S)).exists
  exact (hle_S t ht_pos).not_gt ht_gt

/-- Divergence of $\sum_{j=1}^\infty \mu_j$ in the critical regime ($a = 0$). -/
theorem not_summable_mbpRatioLimit_of_isCriticalMBP {a : ℕ → ℝ} (hcrit : IsCriticalMBP a) :
    ¬ Summable (mbpRatioLimit a) := by
  intro hsumm
  have ha := hcrit.hasFiniteBranchingMean
  have har := ha.isMarkovBranchingRates
  let S : ℝ := ∑' j : ℕ, mbpRatioLimit a j
  have hM_top : Tendsto (mbpRatioPGF a) (𝓝[<] 1) atTop :=
    ((tendsto_mbpIntegralTransform_nhdsLT_one ha ((mbpExtinctionProb_eq_one_iff ha).mpr
      hcrit.branchingMean_eq_zero.le)).const_mul_atTop har.a_zero_pos).congr'
      (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦
        (mbpRatioPGF_eq_of_isCriticalMBP hcrit hs.1.le hs.2).symm)
  obtain ⟨s, hs_mem, hs_gt⟩ := Filter.nonempty_of_mem
    (Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one) (hM_top.eventually_gt_atTop S))
  have hle : mbpRatioPGF a s ≤ S := mbpRatioPGF_def a s ▸
    (summable_mbpRatioLimit_mul_pow ha hs_mem.1.le hs_mem.2).tsum_le_tsum
      (fun j ↦ mul_le_of_le_one_right (mbpRatioLimit_nonneg ha j)
        (pow_le_one₀ hs_mem.1.le hs_mem.2.le)) hsumm
  exact hle.not_gt hs_gt

/-- Local asymptotic of $\mathbf{M}(s)$ as $s \uparrow 1$ (Eq. (3.8)): under
`HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`,
$L(x) L_\mu(x) \to 1$ as $x \to +\infty$ and
$\mathbf{M}(s) \sim \frac{a_0}{\nu (1 - s)^\nu} L_\mu\left(\frac{1}{1 - s}\right)$ as
$s \uparrow 1$. -/
theorem isEquivalent_mbpRatioPGF_nhdsLT_one {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L) :
    Tendsto (fun x : ℝ ↦ L x * mbpInvSlowlyVarying L x) atTop (𝓝 1) ∧
      mbpRatioPGF a ~[𝓝[<] (1 : ℝ)]
        (fun s : ℝ ↦ a 0 / (ν * (1 - s) ^ ν) * mbpInvSlowlyVarying L (1 / (1 - s))) := by
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, _hf_rep⟩
  have h_prod_one : Tendsto (fun x : ℝ ↦ L x * mbpInvSlowlyVarying L x) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hL_sv.eventually_ne_zero] with x hx
    rw [mbpInvSlowlyVarying_def, mul_inv_cancel₀ hx]
  have h_rpow_inv : ∀ {u : ℝ}, 0 < u → (u ^ (1 - ν) * L u)⁻¹ = u ^ (ν - 1) * (L u)⁻¹ :=
    fun {u} hu ↦ by rw [mul_inv, ← Real.rpow_neg hu.le]; congr 2; ring
  have hloc : LocallyIntegrableOn (fun u : ℝ ↦ u ^ (ν - 1) * (L u)⁻¹) (Ici 1) volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff isClosed_Ici.isLocallyClosed]; intro K hK hKc
    obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : ℝ)
    have hint := (intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left 1 B)).mp
      (intervalIntegrable_rpow_mul_slowlyVarying_inv ha hrv le_rfl (le_max_left 1 B))
    exact (hint.mono_set fun x hx ↦ ⟨hK hx, ((le_abs_self x).trans
      (by simpa [Real.dist_eq] using hB hx)).trans (le_max_right _ _)⟩).congr_fun
      (fun u hu ↦ h_rpow_inv (zero_lt_one.trans_le (hK hu))) hKc.measurableSet
  have h_kar := hL_sv.inv.isEquivalent_integral_rpow_mul hL_meas.inv (by linarith : -1 < ν - 1)
    zero_lt_one hloc
  have h_asymp : (fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, (u ^ (1 - ν) * L u)⁻¹) ~[atTop]
      (fun x : ℝ ↦ x ^ ν * mbpInvSlowlyVarying L x / ν) := by
    have heq1 : (fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, (u ^ (1 - ν) * L u)⁻¹) =ᶠ[atTop]
        fun x : ℝ ↦ ∫ u in (1 : ℝ)..x, u ^ (ν - 1) * (L u)⁻¹ :=
      eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ intervalIntegral.integral_congr fun u hu ↦
        h_rpow_inv (zero_lt_one.trans_le ((uIcc_of_le hx ▸ hu).1))
    have h_alg : (fun x : ℝ ↦ x ^ (ν - 1 + 1) * (L x)⁻¹ / (ν - 1 + 1)) =
        fun x : ℝ ↦ x ^ ν * mbpInvSlowlyVarying L x / ν := by
      ext x; rw [mbpInvSlowlyVarying_def]; ring_nf
    exact heq1.isEquivalent.trans (h_alg ▸ h_kar)
  have h_inv_top : Tendsto (fun s : ℝ ↦ 1 / (1 - s)) (𝓝[<] 1) atTop := by
    simpa [Function.comp_def, one_div] using
      tendsto_inv_nhdsGT_zero.comp tendsto_one_sub_nhdsLT_one
  have h_M_asymp : (fun s : ℝ ↦ a 0 * ∫ u in (1 : ℝ)..(1 / (1 - s)), (u ^ (1 - ν) * L u)⁻¹)
      ~[𝓝[<] (1 : ℝ)]
      (fun s : ℝ ↦ a 0 * ((1 / (1 - s)) ^ ν * mbpInvSlowlyVarying L (1 / (1 - s)) / ν)) :=
    Asymptotics.IsEquivalent.refl.mul (h_asymp.comp_tendsto h_inv_top)
  have h_lhs_ev : (fun s : ℝ ↦ mbpRatioPGF a s) =ᶠ[𝓝[<] (1 : ℝ)]
      fun s : ℝ ↦ a 0 * ∫ u in (1 : ℝ)..(1 / (1 - s)), (u ^ (1 - ν) * L u)⁻¹ := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [theorem7 ha hrv hs.1.le hs.2, mbpIntegralTransform_eq_integral_rpow hrv hs.1.le hs.2]
  have h_rhs_ev :
      (fun s : ℝ ↦ a 0 * ((1 / (1 - s)) ^ ν * mbpInvSlowlyVarying L (1 / (1 - s)) / ν))
      =ᶠ[𝓝[<] (1 : ℝ)]
      fun s : ℝ ↦ a 0 / (ν * (1 - s) ^ ν) * mbpInvSlowlyVarying L (1 / (1 - s)) := by
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [one_div (1 - s), Real.inv_rpow (sub_pos.mpr hs.2).le, ← one_div ((1 - s) ^ ν), one_div]
    ring
  exact ⟨h_prod_one, h_lhs_ev.isEquivalent.trans (h_M_asymp.trans h_rhs_ev.isEquivalent)⟩

/-- Critical partial-sum asymptotic for $\{\mu_j\}$ (Theorem 8): under
`HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`,
$\sum_{j=1}^n \mu_j \sim \frac{a_0}{\nu^2 \Gamma(\nu)} n^\nu L_\mu(n)$ as $n \to \infty$,
and there exists a slowly varying function $L_\mu$ satisfying $L(x) L_\mu(x) \to 1$ as
$x \to +\infty$ and $\sum_{j=1}^n \mu_j = \frac{a_0}{\nu^2 \Gamma(\nu)} n^\nu L_\mu(n)$
for all $n \ge 1$. -/
theorem theorem8 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L) :
    Tendsto (fun x : ℝ ↦ L x * mbpInvSlowlyVarying L x) atTop (𝓝 1) ∧
      ((fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mbpRatioLimit a j) ~[atTop]
        (fun n : ℕ ↦ a 0 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * mbpInvSlowlyVarying L n)) ∧
      ∃ L_μ : ℝ → ℝ, Asymptotics.IsSlowlyVarying L_μ ∧
        Tendsto (fun x : ℝ ↦ L x * L_μ x) atTop (𝓝 1) ∧
        ∀ n ≥ 1, ∑ j ∈ Finset.Icc 1 n, mbpRatioLimit a j =
          a 0 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * L_μ n := by
  have har := ha.isMarkovBranchingRates
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, _hf_rep⟩
  obtain ⟨h_prod_one, h_M_eq⟩ := isEquivalent_mbpRatioPGF_nhdsLT_one ha hrv
  have h_M_hl : (fun r : ℝ ↦ ∑' j : ℕ, mbpRatioLimit a j * r ^ j) ~[𝓝[<] (1 : ℝ)]
      (fun r : ℝ ↦ (a 0 / ν) * (1 - r) ^ (-ν) * (L (1 - r)⁻¹)⁻¹) := by
    have h_lhs : (fun r : ℝ ↦ ∑' j : ℕ, mbpRatioLimit a j * r ^ j) = mbpRatioPGF a := by
      ext r; rw [mbpRatioPGF_def]
    have h_rhs : (fun r : ℝ ↦ a 0 / (ν * (1 - r) ^ ν) * mbpInvSlowlyVarying L (1 / (1 - r)))
        =ᶠ[𝓝[<] (1 : ℝ)]
        fun r : ℝ ↦ (a 0 / ν) * (1 - r) ^ (-ν) * (L (1 - r)⁻¹)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
      rw [mbpInvSlowlyVarying_def, one_div (1 - r), Real.rpow_neg (sub_pos.mpr hr.2).le]; ring
    exact h_lhs ▸ h_M_eq.trans h_rhs.isEquivalent
  have h_hl := hL_sv.inv.isEquivalent_sum_range_of_isEquivalent_powerSeries hL_meas.inv
    hν0.le (div_pos har.a_zero_pos hν0) (mbpRatioLimit_nonneg ha)
    (fun r hr ↦ summable_mbpRatioLimit_mul_pow ha hr.1.le hr.2) h_M_hl
  have h_sv_succ : Tendsto (fun n : ℕ ↦ L (n + 1 : ℕ) / L n) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
      (hL_sv.tendstoUniformlyOn_div_mul_right hL_meas zero_lt_one (b := 2)) ε hε)
    refine ⟨max 1 ⌈X⌉₊, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (le_max_left 1 ⌈X⌉₊).trans hn
    have hstep := hX n ((Nat.le_ceil X).trans
      (by exact_mod_cast (le_max_right 1 ⌈X⌉₊).trans hn)) (((n + 1 : ℕ) : ℝ) / n)
      ⟨(one_le_div hn_pos).mpr (by exact_mod_cast n.le_succ), (div_le_iff₀ hn_pos).mpr
        (by exact_mod_cast (by have := (le_max_left 1 ⌈X⌉₊).trans hn; omega : n + 1 ≤ 2 * n))⟩
    rwa [mul_div_cancel₀ _ hn_pos.ne', dist_comm] at hstep
  have h_shift1 : (fun n : ℕ ↦ ((a 0 / ν) / Real.Gamma (ν + 1)) *
      ((n + 1 : ℕ) : ℝ) ^ ν * (L (n + 1 : ℕ))⁻¹) ~[atTop]
      (fun n : ℕ ↦ a 0 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * mbpInvSlowlyVarying L n) := by
    have hΓ := Real.Gamma_add_one hν0.ne'
    have hΓ_pos := Real.Gamma_pos_of_pos hν0
    have h1n : Tendsto (fun n : ℕ ↦ 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    rw [add_zero] at h1n
    have h_rat := (h1n.rpow_const (p := ν) (Or.inl one_ne_zero)).div h_sv_succ one_ne_zero
    rw [Real.one_rpow, div_one] at h_rat
    refine Asymptotics.isEquivalent_of_tendsto_one (h_rat.congr' ?_)
    filter_upwards [eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually hL_sv.eventually_ne_zero,
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
        hL_sv.eventually_ne_zero] with n hn hLn hLn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : ((n + 1 : ℕ) : ℝ) / n = 1 + (n : ℝ)⁻¹ := by push_cast; field_simp [hn_pos.ne']
    change (1 + (n : ℝ)⁻¹) ^ ν / (L (n + 1 : ℕ) / L n) =
      (((a 0 / ν) / Real.Gamma (ν + 1)) * ((n + 1 : ℕ) : ℝ) ^ ν * (L (n + 1 : ℕ))⁻¹) /
        (a 0 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * mbpInvSlowlyVarying L n)
    rw [← h1, Real.div_rpow (by positivity) hn_pos.le, hΓ, mbpInvSlowlyVarying_def]
    field_simp [har.a_zero_pos.ne', hν0.ne', hΓ_pos.ne',
      (Real.rpow_pos_of_pos hn_pos ν).ne', hLn, hLn1]
  have h_Icc_eq : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mbpRatioLimit a j) =
      fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), mbpRatioLimit a j := by
    ext n
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n) (mbpRatioLimit a),
      mbpRatioLimit_zero, zero_add, show Finset.Icc 1 n = Finset.Ico (0 + 1) (n + 1) by
        ext j; simp]
  have h_part2 : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mbpRatioLimit a j) ~[atTop]
      (fun n : ℕ ↦ a 0 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * mbpInvSlowlyVarying L n) :=
    h_Icc_eq ▸ (h_hl.comp_tendsto (tendsto_add_atTop_nat 1)).trans h_shift1
  refine ⟨h_prod_one, h_part2, ?_⟩
  let c : ℝ := a 0 / (ν ^ 2 * Real.Gamma ν)
  have hc_pos : 0 < c := div_pos har.a_zero_pos (mul_pos (sq_pos_of_pos hν0)
    (Real.Gamma_pos_of_pos hν0))
  let L_μ : ℝ → ℝ := fun x ↦
    if 1 ≤ x then (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, mbpRatioLimit a j) / (c * x ^ ν) else
      mbpInvSlowlyVarying L x
  have hL_μ_eq : L_μ ~[atTop] mbpInvSlowlyVarying L := by
    have h_fl_top : Tendsto (fun x : ℝ ↦ ⌊x⌋₊) atTop atTop := tendsto_nat_floor_atTop
    have h_rat1 : Tendsto (fun x : ℝ ↦ (∑ j ∈ Finset.Icc 1 ⌊x⌋₊, mbpRatioLimit a j) /
        (c * (⌊x⌋₊ : ℝ) ^ ν * mbpInvSlowlyVarying L ⌊x⌋₊)) atTop (𝓝 1) := by
      have hne : ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ ν * mbpInvSlowlyVarying L n ≠ 0 := by
        filter_upwards [eventually_gt_atTop 0,
          tendsto_natCast_atTop_atTop.eventually hL_sv.eventually_ne_zero] with n hn hLn
        rw [mbpInvSlowlyVarying_def]
        exact mul_ne_zero (mul_ne_zero hc_pos.ne'
          (Real.rpow_pos_of_pos (by exact_mod_cast hn) ν).ne') (inv_ne_zero hLn)
      exact ((Asymptotics.isEquivalent_iff_tendsto_one hne).mp h_part2).comp h_fl_top
    have h_rat2 : Tendsto (fun x : ℝ ↦ ((⌊x⌋₊ : ℝ) / x) ^ ν) atTop (𝓝 1) := by
      have hlim_lo : Tendsto (fun x : ℝ ↦ 1 - 1 / x) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      have h_div : Tendsto (fun x : ℝ ↦ (⌊x⌋₊ : ℝ) / x) atTop (𝓝 1) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds
          (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
              have hx_pos := zero_lt_one.trans_le hx
              rw [one_sub_div hx_pos.ne']
              exact div_le_div_of_nonneg_right (Nat.sub_one_lt_floor x).le hx_pos.le)
          (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
              exact (div_le_one (zero_lt_one.trans_le hx)).mpr (Nat.floor_le (by linarith)))
      have hpow :=
        (Real.continuousAt_rpow_const (1 : ℝ) ν (Or.inl one_ne_zero)).tendsto.comp h_div
      rwa [Real.one_rpow] at hpow
    have h_rat3 : Tendsto (fun x : ℝ ↦ mbpInvSlowlyVarying L ⌊x⌋₊ / mbpInvSlowlyVarying L x)
        atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨X, hX⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
        (hL_sv.tendstoUniformlyOn_div hL_meas (a := 1) (b := 2) zero_lt_one) ε hε)
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hL_sv.eventually_ne_zero
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
        (h_fl_top.eventually_ge_atTop (max 1 (max ⌈X⌉₊ ⌈T₀⌉₊)))
      refine ⟨max 1 (max T₀ T₁), fun x hx ↦ ?_⟩
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hfl_ge := hT₁ x (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
      have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hfl_ge
      have hstep := hX (⌊x⌋₊ : ℝ) ((Nat.le_ceil X).trans (by
        exact_mod_cast ((le_max_left _ _).trans (le_max_right 1 _)).trans hfl_ge))
        (x / (⌊x⌋₊ : ℝ)) ⟨(one_le_div hfl_pos).mpr (Nat.floor_le (by linarith)),
          (div_le_iff₀ hfl_pos).mpr (by
            have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
            have h1_fl : (1 : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast (le_max_left 1 _).trans hfl_ge
            linarith)⟩
      rw [div_mul_cancel₀ _ hfl_pos.ne'] at hstep
      have hLx := hT₀ x (((le_max_left _ _).trans (le_max_right _ _)).trans hx)
      have hLfl := hT₀ (⌊x⌋₊ : ℝ) ((Nat.le_ceil T₀).trans
        (by exact_mod_cast ((le_max_right _ _).trans (le_max_right 1 _)).trans hfl_ge))
      rwa [show mbpInvSlowlyVarying L ⌊x⌋₊ / mbpInvSlowlyVarying L x = L x / L ⌊x⌋₊ by
        rw [mbpInvSlowlyVarying_def, mbpInvSlowlyVarying_def]; field_simp [hLx, hLfl], dist_comm]
    have hprod := (h_rat1.mul h_rat2).mul h_rat3
    rw [mul_one, mul_one] at hprod
    refine Asymptotics.isEquivalent_of_tendsto_one (hprod.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      h_fl_top.eventually (tendsto_natCast_atTop_atTop.eventually hL_sv.eventually_ne_zero),
      hL_sv.eventually_ne_zero] with x hx hLfl hLx
    have hx_pos := zero_lt_one.trans_le hx
    have hfl_pos : (0 : ℝ) < (⌊x⌋₊ : ℝ) := by exact_mod_cast Nat.floor_pos.mpr hx
    change ((∑ j ∈ Finset.Icc 1 ⌊x⌋₊, mbpRatioLimit a j) /
        (c * (⌊x⌋₊ : ℝ) ^ ν * mbpInvSlowlyVarying L ⌊x⌋₊)) *
        ((⌊x⌋₊ : ℝ) / x) ^ ν * (mbpInvSlowlyVarying L ⌊x⌋₊ / mbpInvSlowlyVarying L x) =
      L_μ x / mbpInvSlowlyVarying L x
    dsimp only [L_μ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), Real.div_rpow hfl_pos.le hx_pos.le,
      mbpInvSlowlyVarying_def, mbpInvSlowlyVarying_def]
    field_simp [hc_pos.ne', (Real.rpow_pos_of_pos hx_pos ν).ne',
      (Real.rpow_pos_of_pos hfl_pos ν).ne', hLfl, hLx]
  have hL_μ_inv : L_μ ~[atTop] fun x : ℝ ↦ (L x)⁻¹ := by
    rw [← funext (mbpInvSlowlyVarying_def L)]; exact hL_μ_eq
  have h_prod_μ : Tendsto (fun x : ℝ ↦ L x * L_μ x) atTop (𝓝 1) := by
    have hmul := h_prod_one.mul ((Asymptotics.isEquivalent_iff_tendsto_one
      hL_sv.inv.eventually_ne_zero).mp hL_μ_inv)
    rw [mul_one] at hmul
    refine hmul.congr' (hL_sv.eventually_ne_zero.mono fun x hx ↦ ?_)
    dsimp only [Pi.div_apply]
    rw [mbpInvSlowlyVarying_def]; field_simp [hx]
  refine ⟨L_μ, hL_sv.inv.of_isEquivalent hL_μ_inv, h_prod_μ, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  dsimp only [L_μ]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn1 h), Nat.floor_natCast]
  exact (mul_div_cancel₀ _ (mul_ne_zero hc_pos.ne'
    (Real.rpow_pos_of_pos (by positivity) ν).ne')).symm

end SumDichotomyAndTheorem8

/-! ### 4. $\lambda_{\mathcal{S}}$-positivity, recurrence, and invariant measure uniqueness -/

section TheoremNine

/-- Non-critical $\lambda_{\mathcal{S}}$-positivity, $\lambda_{\mathcal{S}}$-recurrence,
and uniqueness of the $\lambda_{\mathcal{S}}$-invariant measure $\{\mu_j\}$ (Theorem 9):
under `HasFiniteBranchingMean a`, `¬ IsCriticalMBP a`, and `HasXLogXCondition a`:
1. $\lambda_{\mathcal{S}} = |\ln \beta| > 0$;
2. $-\frac{\ln P_{ii}(t)}{t} \to \lambda_{\mathcal{S}}$ as $t \to +\infty$ for every $i \ge 1$;
3. for every $i \ge 1$, $\lim_{t \to +\infty} e^{\lambda_{\mathcal{S}} t} P_{ii}(t) = c_i > 0$
   ($\lambda_{\mathcal{S}}$-positivity) and $t \mapsto e^{\lambda_{\mathcal{S}} t} P_{ii}(t)$ is
   not integrable on $[0, \infty)$ ($\lambda_{\mathcal{S}}$-recurrence);
4. $\{\mu_j\}$ is a $\lambda_{\mathcal{S}}$-invariant measure with generating function (3.4), and
   every $\lambda_{\mathcal{S}}$-invariant measure $\{m_j\}$ is a positive constant multiple of
   $\{\mu_j\}$. -/
theorem theorem9 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a)
    (hx : HasXLogXCondition a) :
    (mbpStateDecayParam a = |Real.log (mbpDecayBase a)| ∧ 0 < mbpStateDecayParam a) ∧
      (∀ i ≥ 1, Tendsto (fun t : ℝ ↦ -Real.log (mbpTransitionProb a i i t) / t) atTop
        (𝓝 (mbpStateDecayParam a))) ∧
      (∀ i ≥ 1,
        (∃ c > 0, Tendsto (fun t : ℝ ↦ Real.exp (mbpStateDecayParam a * t) *
            mbpTransitionProb a i i t) atTop (𝓝 c)) ∧
          ¬ IntegrableOn (fun t : ℝ ↦ Real.exp (mbpStateDecayParam a * t) *
            mbpTransitionProb a i i t) (Ici 0) volume) ∧
      IsLambdaInvariantMeasure a (mbpStateDecayParam a) (mbpRatioLimit a) ∧
      (∀ s ∈ Ico (0 : ℝ) 1, mbpRatioPGF a s =
        a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| *
          (1 - mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0)) ∧
      (∀ m : ℕ → ℝ, IsLambdaInvariantMeasure a (mbpStateDecayParam a) m →
        ∃ c > 0, ∀ j : ℕ, m j = c * mbpRatioLimit a j) := by
  have har := ha.isMarkovBranchingRates
  have hβ_pos := mbpDecayBase_pos a
  have hlogβ_neg := Real.log_neg hβ_pos ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
  have hlam_pos : 0 < mbpStateDecayParam a := by
    rw [mbpStateDecayParam_def]; exact abs_pos.mpr hlogβ_neg.ne
  have hexp_lam : ∀ t : ℝ,
      Real.exp (mbpStateDecayParam a * t) = mbpDecayBase a ^ (-t) := fun t ↦ by
    rw [mbpStateDecayParam_def, abs_of_neg hlogβ_neg, Real.rpow_def_of_pos hβ_pos]; ring_nf
  have h_pos_lim : ∀ i ≥ 1, ∃ c > 0,
      Tendsto (fun t : ℝ ↦ Real.exp (mbpStateDecayParam a * t) * mbpTransitionProb a i i t)
        atTop (𝓝 c) := fun i hi ↦ by
    obtain ⟨_, hA0_pos, hP_lim⟩ := (theorem3 ha hnc hi hi).2 hx
    exact ⟨_, mul_pos (mul_pos (mul_pos (mul_pos (by positivity)
      (pow_pos (mbpExtinctionProb_pos har) _)) (mbpRatioLimit_pos ha hi))
      (div_pos (abs_pos.mpr hlogβ_neg.ne) har.a_zero_pos)) hA0_pos,
      hP_lim.congr fun t ↦ by rw [hexp_lam t]⟩
  refine ⟨⟨mbpStateDecayParam_def a, hlam_pos⟩, fun i hi ↦ ?_, fun i hi ↦ ?_,
    isLambdaInvariantMeasure_mbpRatioLimit ha, fun s hs ↦ theorem6 ha hnc hx hs.1 hs.2,
    fun m hm ↦ ⟨m 1, eq_const_mul_mbpRatioLimit_of_isLambdaInvariantMeasure ha hm⟩⟩
  · obtain ⟨c, hc_pos, hlim⟩ := h_pos_lim i hi
    have h_sub := (tendsto_const_nhds (x := mbpStateDecayParam a)).sub
      (((Real.continuousAt_log hc_pos.ne').tendsto.comp hlim).div_atTop tendsto_id)
    rw [sub_zero] at h_sub
    refine h_sub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    change mbpStateDecayParam a - Real.log (Real.exp (mbpStateDecayParam a * t) *
      mbpTransitionProb a i i t) / t = -Real.log (mbpTransitionProb a i i t) / t
    rw [Real.log_mul (Real.exp_pos _).ne' (mbpTransitionProb_pos ha hi i ht).ne', Real.log_exp]
    field_simp [ht.ne']; ring
  · obtain ⟨c, hc_pos, hlim⟩ := h_pos_lim i hi
    refine ⟨⟨c, hc_pos, hlim⟩, fun hint ↦ ?_⟩
    obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (le_mem_nhds (half_lt_self hc_pos)))
    have h_const_int : IntegrableOn (fun _ : ℝ ↦ c / 2) (Ici (max 0 T)) volume := by
      refine (hint.mono_set (Ici_subset_Ici.mpr (le_max_left 0 T))).mono'
        aestronglyMeasurable_const ?_
      filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
      rw [Real.norm_of_nonneg (half_pos hc_pos).le]
      exact hT t ((le_max_right 0 T).trans ht)
    rw [integrableOn_const_iff, Real.volume_Ici] at h_const_int
    simp [(half_pos hc_pos).ne'] at h_const_int

end TheoremNine

end Papers.arxiv_2201_01941
