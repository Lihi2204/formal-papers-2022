module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.NoBatteryMaskCoding

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Zero-Battery Case ($B_{\max} = 0$): State Amplification, Masking, and Age of Information

Formalization of Section IV (*No Battery Case: $B_{\max} = 0$*) of Omur Ozel, Aylin Yener, and
Sennur Ulukus, *"State Amplification and Masking While Timely Updating"* (`arXiv:2202.11682v1`),
built on the canonical causal-state carriers and operational definitions in
`Papers.arxiv_2202_11682.NoBatteryCoding` and `Papers.arxiv_2202_11682.NoBatteryMaskCoding`:

1. **Zero-battery regions, randomized-encoder bridge, and rate optimization (Eqs. (17)–(18))**:
   single-letter characterization `inCausalMaskRegion_zeroBatteryRandEncoder_iff` for
   `zeroBatteryRandEncoder α₁`, boundary/positivity/vanishing lemmas for `zeroBatteryMaxRate`, the
   closed-form rate-maximizing transmission probability
   $p^*(q) = \frac{1}{q(1 + 2^{H_b(q)/q})}$ (`zeroBatteryOptProb`), strict monotonicity and
   antitonicity on $[0, p^*(q)]$ and $[p^*(q), 1]$, and unique global optimality on $[0, 1]$.
2. **Zero-battery peak and average AoI, renewal bridges, and trade-offs (Eq. (19))**:
   average AoI $A_a = \frac{2 - p q}{2 p q}$ (`zeroBatteryAvgAoI`), minimum zero-battery values
   $A_p^{\min, 0} = \frac{1}{q}$ (`minPeakAoIZero`) and $A_a^{\min, 0} = \frac{2 - q}{2 q}$
   (`minAvgAoIZero`) attained uniquely at $p = 1$, exact affine relation $A_a = A_p - \frac{1}{2}$,
   identifications with `geomInterUpdatePMF (p * q)` and `RenewalAoI` limit theorems, and the
   age-rate trade-off `minPeakAoIZero_lt_of_pos_rate`.
3. **Operational Section IV synthesis, Eq. (18) stochastic-vs-deterministic separation, and joint
   non-vacuity**:
   operational age penalty (`minPeakAoIZero_lt_of_pos_rate_operational`,
   `minPeakAoIZero_lt_of_detPeakMask_pos_rate`), three strict separation theorems proving that
   randomized causal zero-battery encoders `zeroBatteryRandEncoder` outperform the deterministic
   Eq. (18) region both in single-letter `InCausalMaskRegion` and operationally in
   `IsZeroBatteryPeakMaskAchievable` / `IsZeroBatteryMaskAchievable` (`c_p = 3, q = 1/2, R = 0`,
   `c_p = 3, q = 1/2, R > 0`, and unconstrained `c_p = ∞, q = 1/2, R > 0`), and the joint
   operational non-vacuity witness `exists_zeroBatteryCoding_nonvacuity_witness`.

All proofs use standard Lean axioms only.

## Main declarations

- `inCausalMaskRegion_zeroBatteryRandEncoder_iff`, `zeroBatteryMaxRate_zero_right`,
  `zeroBatteryMaxRate_one_right`, `zeroBatteryMaxRate_zero_left`,
  `zeroBatteryMaxRate_one_left`, `zeroBatteryMaxRate_pos`, `zeroBatteryMaxRate_eq_zero_iff`.
- `zeroBatteryOptProb`, `zeroBatteryOptProb_def`, `zeroBatteryOptProb_half`,
  `zeroBatteryOptProb_pos`, `zeroBatteryOptProb_lt_one`, `strictMonoOn_zeroBatteryMaxRate`,
  `strictAntiOn_zeroBatteryMaxRate`, `zeroBatteryMaxRate_lt_opt`, `zeroBatteryMaxRate_le_opt`.
- `zeroBatteryAvgAoI`, `zeroBatteryAvgAoI_def`, `minPeakAoIZero`, `minPeakAoIZero_def`,
  `minAvgAoIZero`, `minAvgAoIZero_def`, `zeroBatteryPeakAoI_one`, `zeroBatteryAvgAoI_one`,
  `zeroBatteryAvgAoI_eq_peakAoI_sub_half`, `zeroBatteryAvgAoI_le_iff_peakAoI_le`,
  `zeroBatteryPeakAoI_le_iff`, `minPeakAoIZero_le_zeroBatteryPeakAoI`,
  `minAvgAoIZero_le_zeroBatteryAvgAoI`, `zeroBatteryPeakAoI_eq_minPeakAoIZero_iff`,
  `zeroBatteryAvgAoI_eq_minAvgAoIZero_iff`, `minPeakAoIZero_lt_of_pos_rate`.
- `zeroBatteryPeakAoI_eq_geomInterUpdatePMF_peakAoI`,
  `zeroBatteryAvgAoI_eq_geomInterUpdatePMF_avgAoI`, `tendsto_integral_avgPeakAoI_zeroBattery`,
  `ae_tendsto_sampleAvgAoI_zeroBattery`, `tendsto_integral_sampleAvgAoI_zeroBattery`.
- `minPeakAoIZero_lt_of_pos_rate_operational`, `minPeakAoIZero_lt_of_detPeakMask_pos_rate`,
  `eq18_stochastic_vs_det_peak_zero_rate`, `eq18_stochastic_vs_det_peak_pos_rate`,
  `eq18_stochastic_vs_det_unconstrained_pos_rate`, `exists_zeroBatteryCoding_nonvacuity_witness`.

## Source correspondence

Corresponds to `isit_final.tex`, Section IV (,
ll. 222–241):
- Single-letter Eq. and Eq. rate optimization
  (ll. 224–235): `inCausalMaskRegion_zeroBatteryRandEncoder_iff`, `zeroBatteryMaxRate_pos`,
  `zeroBatteryMaxRate_eq_zero_iff`, `zeroBatteryOptProb`, `strictMonoOn_zeroBatteryMaxRate`,
  `strictAntiOn_zeroBatteryMaxRate`, `zeroBatteryMaxRate_le_opt`.
- Zero-battery peak and average AoI Eq. (19), renewal limits, and positive-rate age penalty
  (ll. 236–241): `zeroBatteryAvgAoI`, `minPeakAoIZero`, `minAvgAoIZero`,
  `zeroBatteryPeakAoI_eq_geomInterUpdatePMF_peakAoI`,
  `zeroBatteryAvgAoI_eq_geomInterUpdatePMF_avgAoI`, `tendsto_integral_avgPeakAoI_zeroBattery`,
  `ae_tendsto_sampleAvgAoI_zeroBattery`, `tendsto_integral_sampleAvgAoI_zeroBattery`,
  `minPeakAoIZero_lt_of_pos_rate`, `minPeakAoIZero_lt_of_pos_rate_operational`,
  `minPeakAoIZero_lt_of_detPeakMask_pos_rate`.
- Deterministic vs. stochastic zero-battery state masking comparison at
  Eq.: `eq18_stochastic_vs_det_peak_zero_rate`,
  `eq18_stochastic_vs_det_peak_pos_rate`, `eq18_stochastic_vs_det_unconstrained_pos_rate`,
  `exists_zeroBatteryCoding_nonvacuity_witness`.

## Formalization Notes

- In `isit_final.tex`, lines 230–234 ( of
  `arXiv:2202.11682v1`), the paper writes the zero-battery state masking region as
  $R \le H_b(p q) - p H_b(q)$, $\Delta_m \ge p H_b(q)$ (`InZeroBatteryMaskRegion`), obtained from
  deterministic energy-causal mappings $U \in \{(0, 0), (0, 1)\}$ ($X = U \land E$). As shown in
  `Papers.arxiv_2202_11682.NoBatteryMaskCoding` (`isZeroBatteryDetMaskAchievable_iff` and
  `isZeroBatteryDetPeakMaskAchievable_iff`), Eq. (18) characterizes **deterministic** causal
  zero-battery block codes exactly. However, when stochastic zero-battery causal encoders
  `zeroBatteryRandEncoder α₁` are allowed (transmitting with probability $\alpha_1 \in (0, 1)$
  when $U = S = 1$, which remains zero-battery energy-causal $X_t \le E_t$), the conditional state
  leakage drops to $p(H_b(q \alpha_1) - q H_b(\alpha_1))$, strictly beating Eq. (18) both with
  peak-AoI constraint (`eq18_stochastic_vs_det_peak_zero_rate`,
  `eq18_stochastic_vs_det_peak_pos_rate`) and without AoI constraint
  (`eq18_stochastic_vs_det_unconstrained_pos_rate`). By contrast, Eq. (17)
  (`InZeroBatteryAmpRegion`) is exact for both deterministic and stochastic zero-battery causal
  codes (`isZeroBatteryAmpAchievable_iff`, `isZeroBatteryDetAmpAchievable_iff`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2202_11682

/-! ### 1. Randomized-Encoder Masking Bridge and Zero-Battery Rate Optimization -/

section ZeroBatteryRegionsAndRate

/-- Equivalence between `InformationTheory.InCausalMaskRegion` for the stochastic zero-battery
encoder `zeroBatteryRandEncoder α₁` and the closed-form randomized single-letter inequalities. -/
theorem inCausalMaskRegion_zeroBatteryRandEncoder_iff
    {q p α₁ : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hα0 : 0 ≤ α₁) (hα1 : α₁ ≤ 1) (R Δ_m : ℝ) :
    InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p)
        (zeroBatteryRandEncoder α₁) noiselessBinaryChannel R Δ_m ↔
      0 ≤ R ∧
      R ≤ InformationTheory.realBinaryEntropyBits (p * q * α₁) -
        p * InformationTheory.realBinaryEntropyBits (q * α₁) ∧
      p * (InformationTheory.realBinaryEntropyBits (q * α₁) -
        q * InformationTheory.realBinaryEntropyBits α₁) ≤ Δ_m := by
  rw [InformationTheory.inCausalMaskRegion_iff,
    causalMessageMutualInfoBits_zeroBatteryRandEncoder hq0 hq1 hp0 hp1 hα0 hα1,
    causalCondStateMutualInfoBits_zeroBatteryRandEncoder hq0 hq1 hp0 hp1 hα0 hα1]

/-- At transmission probability $p = 0$, the zero-battery maximum message rate vanishes. -/
@[simp, grind =] theorem zeroBatteryMaxRate_zero_right (q : ℝ) :
    zeroBatteryMaxRate q 0 = 0 := by
  simp [zeroBatteryMaxRate_def, InformationTheory.realBinaryEntropyBits_zero]

/-- At transmission probability $p = 1$, the zero-battery maximum message rate vanishes. -/
@[simp, grind =] theorem zeroBatteryMaxRate_one_right (q : ℝ) :
    zeroBatteryMaxRate q 1 = 0 := by
  simp [zeroBatteryMaxRate_def]

/-- At energy arrival rate $q = 0$, the zero-battery maximum message rate vanishes. -/
@[simp, grind =] theorem zeroBatteryMaxRate_zero_left (p : ℝ) :
    zeroBatteryMaxRate 0 p = 0 := by
  simp [zeroBatteryMaxRate_def, InformationTheory.realBinaryEntropyBits_zero]

/-- At energy arrival rate $q = 1$, the zero-battery maximum message rate is $H_b(p)$. -/
@[simp, grind =] theorem zeroBatteryMaxRate_one_left (p : ℝ) :
    zeroBatteryMaxRate 1 p = InformationTheory.realBinaryEntropyBits p := by
  simp [zeroBatteryMaxRate_def, InformationTheory.realBinaryEntropyBits_one]

/-- The zero-battery maximum message rate $H_b(p q) - p H_b(q)$ is strictly positive for all
$q, p \in (0, 1)$. -/
theorem zeroBatteryMaxRate_pos {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    0 < zeroBatteryMaxRate q p := by
  rw [zeroBatteryMaxRate_def, sub_pos]
  have hconc := InformationTheory.strictConcaveOn_realBinaryEntropyBits.2
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc 0 1) (⟨hq0.le, hq1.le⟩ : q ∈ Icc 0 1)
    hq0.ne (sub_pos.mpr hp1) hp0 (sub_add_cancel 1 p)
  simpa [smul_eq_mul, InformationTheory.realBinaryEntropyBits_zero] using hconc

/-- For $q \in (0, 1)$ and $p \in [0, 1]$, `zeroBatteryMaxRate q p = 0` if and only if
$p = 0$ or $p = 1$. -/
theorem zeroBatteryMaxRate_eq_zero_iff {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    zeroBatteryMaxRate q p = 0 ↔ p = 0 ∨ p = 1 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases hp0.eq_or_lt with rfl | hp0'
  · exact Or.inl rfl
  · rcases hp1.eq_or_lt with rfl | hp1'
    · exact Or.inr rfl
    · exact False.elim ((zeroBatteryMaxRate_pos hq0 hq1 hp0' hp1').ne' h)

/-- Closed-form rate-maximizing transmission probability
$p^*(q) = \frac{1}{q(1 + 2^{H_b(q)/q})}$ for `zeroBatteryMaxRate q`. -/
def zeroBatteryOptProb (q : ℝ) : ℝ :=
  1 / (q * (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q)))

/-- Definitional unfolding of `zeroBatteryOptProb`. -/
lemma zeroBatteryOptProb_def (q : ℝ) :
    zeroBatteryOptProb q =
      1 / (q * (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q))) := by rfl

/-- At energy arrival rate $q = 1 / 2$, the rate-maximizing transmission probability is
$p^*(1/2) = 2 / 5$. -/
theorem zeroBatteryOptProb_half : zeroBatteryOptProb (1 / 2) = 2 / 5 := by
  rw [zeroBatteryOptProb_def, InformationTheory.realBinaryEntropyBits_half]
  norm_num

/-- For $q > 0$, the rate-maximizing transmission probability `zeroBatteryOptProb q` is strictly
positive. -/
theorem zeroBatteryOptProb_pos {q : ℝ} (hq0 : 0 < q) : 0 < zeroBatteryOptProb q := by
  rw [zeroBatteryOptProb_def]
  have hpow : 0 < (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) :=
    Real.rpow_pos_of_pos zero_lt_two _
  positivity

/-- For $0 < q \le 1$, the rate-maximizing transmission probability satisfies
`zeroBatteryOptProb q < 1`. -/
theorem zeroBatteryOptProb_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    zeroBatteryOptProb q < 1 := by
  rw [zeroBatteryOptProb_def]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hneg1 : Real.negMulLog q = -q * Real.log q := rfl
  have hneg2 : 0 ≤ Real.negMulLog (1 - q) :=
    Real.negMulLog_nonneg (sub_nonneg.mpr hq1) (sub_le_self 1 hq0.le)
  have hlog_le : Real.log (q⁻¹) ≤
      Real.log 2 * (InformationTheory.realBinaryEntropyBits q / q) := by
    rw [Real.log_inv, realBinaryEntropyBits_eq_negMulLog, hneg1]
    rw [mul_div_assoc', mul_div_cancel₀ _ hlog2.ne']
    rw [le_div_iff₀ hq0]
    linarith
  have hexp : q⁻¹ ≤ (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) := by
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log (inv_pos.mpr hq0)]
    exact Real.exp_le_exp.mpr hlog_le
  have hq_pow : 1 ≤ q * (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) := by
    calc (1 : ℝ) = q * q⁻¹ := (mul_inv_cancel₀ hq0.ne').symm
      _ ≤ q * (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) :=
        mul_le_mul_of_nonneg_left hexp hq0.le
  have hdenom : 1 < q * (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q)) := by
    linarith
  exact (div_lt_one (zero_lt_one.trans hdenom)).mpr hdenom

private lemma deriv_zeroBatteryMaxRate {q p : ℝ} (hq0 : 0 < q) (hp0 : 0 < p) (hpq1 : p * q < 1) :
    deriv (zeroBatteryMaxRate q) p =
      ((Real.log (1 - p * q) - Real.log (p * q)) * q) / Real.log 2 -
        InformationTheory.realBinaryEntropyBits q := by
  have hfun : zeroBatteryMaxRate q = fun x ↦
      InformationTheory.realBinaryEntropyBits (x * q) -
        x * InformationTheory.realBinaryEntropyBits q := funext (zeroBatteryMaxRate_def q)
  rw [hfun]
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have h1 : HasDerivAt (fun x : ℝ ↦ x * q) q p := by
    simpa using (hasDerivAt_id p).mul_const q
  have h2 : HasDerivAt (fun x : ℝ ↦ InformationTheory.realBinaryEntropyBits (x * q))
      (Real.logb 2 ((1 - p * q) / (p * q)) * q) p :=
    (InformationTheory.hasDerivAt_realBinaryEntropyBits hpq0 hpq1).comp p h1
  have hderiv_eq : Real.logb 2 ((1 - p * q) / (p * q)) * q =
      ((Real.log (1 - p * q) - Real.log (p * q)) * q) / Real.log 2 := by
    rw [Real.logb, Real.log_div (sub_pos.mpr hpq1).ne' hpq0.ne']
    ring
  have h3 : HasDerivAt (fun x : ℝ ↦ InformationTheory.realBinaryEntropyBits (x * q))
      (((Real.log (1 - p * q) - Real.log (p * q)) * q) / Real.log 2) p :=
    hderiv_eq ▸ h2
  have h4 : HasDerivAt (fun x : ℝ ↦ x * InformationTheory.realBinaryEntropyBits q)
      (InformationTheory.realBinaryEntropyBits q) p := by
    simpa using (hasDerivAt_id p).mul_const (InformationTheory.realBinaryEntropyBits q)
  exact (h3.sub h4).deriv

/-- For $0 < q \le 1$, `zeroBatteryMaxRate q` is strictly increasing on
$[0, p^*(q)]$. -/
theorem strictMonoOn_zeroBatteryMaxRate {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    StrictMonoOn (zeroBatteryMaxRate q) (Set.Icc 0 (zeroBatteryOptProb q)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (zeroBatteryOptProb q))
    (continuous_zeroBatteryMaxRate q).continuousOn fun p hp ↦ ?_
  rw [interior_Icc] at hp
  have hp0 : 0 < p := hp.1
  have hp_opt : p < zeroBatteryOptProb q := hp.2
  have hopt_lt_one : zeroBatteryOptProb q < 1 := zeroBatteryOptProb_lt_one hq0 hq1
  have hp1 : p < 1 := hp_opt.trans hopt_lt_one
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q < 1 := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_pos : 0 < (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hdenom_pos : 0 < q * (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q)) := by
    positivity
  have hp_ineq : p * (q * (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q))) < 1 := by
    rw [zeroBatteryOptProb_def, lt_div_iff₀ hdenom_pos] at hp_opt
    exact hp_opt
  have hratio :
      (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) < (1 - p * q) / (p * q) := by
    rw [lt_div_iff₀ hpq0]
    linarith
  have hlog_lt : (InformationTheory.realBinaryEntropyBits q / q) * Real.log 2 <
      Real.log (1 - p * q) - Real.log (p * q) := by
    rw [← Real.log_rpow zero_lt_two, ← Real.log_div (sub_pos.mpr hpq1).ne' hpq0.ne']
    exact Real.log_lt_log hA_pos hratio
  rw [deriv_zeroBatteryMaxRate hq0 hp0 hpq1, sub_pos, lt_div_iff₀ hlog2]
  have hmul := mul_lt_mul_of_pos_right hlog_lt hq0
  have hcancel : (InformationTheory.realBinaryEntropyBits q / q) * Real.log 2 * q =
      InformationTheory.realBinaryEntropyBits q * Real.log 2 := by
    calc (InformationTheory.realBinaryEntropyBits q / q) * Real.log 2 * q
      _ = (InformationTheory.realBinaryEntropyBits q / q) * q * Real.log 2 := by ring
      _ = InformationTheory.realBinaryEntropyBits q * Real.log 2 := by
        rw [div_mul_cancel₀ _ hq0.ne']
  linarith

/-- For $0 < q \le 1$, `zeroBatteryMaxRate q` is strictly decreasing on
$[p^*(q), 1]$. -/
theorem strictAntiOn_zeroBatteryMaxRate {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    StrictAntiOn (zeroBatteryMaxRate q) (Set.Icc (zeroBatteryOptProb q) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (zeroBatteryOptProb q) 1)
    (continuous_zeroBatteryMaxRate q).continuousOn fun p hp ↦ ?_
  rw [interior_Icc] at hp
  have hp_opt : zeroBatteryOptProb q < p := hp.1
  have hp1 : p < 1 := hp.2
  have hp0 : 0 < p := (zeroBatteryOptProb_pos hq0).trans hp_opt
  have hpq0 : 0 < p * q := mul_pos hp0 hq0
  have hpq1 : p * q < 1 := by nlinarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hA_pos : 0 < (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) :=
    Real.rpow_pos_of_pos zero_lt_two _
  have hdenom_pos : 0 < q * (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q)) := by
    positivity
  have hp_ineq : 1 < p * (q * (1 + (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q))) := by
    rw [zeroBatteryOptProb_def, div_lt_iff₀ hdenom_pos] at hp_opt
    exact hp_opt
  have hratio :
      (1 - p * q) / (p * q) < (2 : ℝ) ^ (InformationTheory.realBinaryEntropyBits q / q) := by
    rw [div_lt_iff₀ hpq0]
    linarith
  have hlog_lt : Real.log (1 - p * q) - Real.log (p * q) <
      (InformationTheory.realBinaryEntropyBits q / q) * Real.log 2 := by
    rw [← Real.log_rpow zero_lt_two, ← Real.log_div (sub_pos.mpr hpq1).ne' hpq0.ne']
    exact Real.log_lt_log (div_pos (sub_pos.mpr hpq1) hpq0) hratio
  rw [deriv_zeroBatteryMaxRate hq0 hp0 hpq1, sub_neg, div_lt_iff₀ hlog2]
  have hmul := mul_lt_mul_of_pos_right hlog_lt hq0
  have hcancel : (InformationTheory.realBinaryEntropyBits q / q) * Real.log 2 * q =
      InformationTheory.realBinaryEntropyBits q * Real.log 2 := by
    calc (InformationTheory.realBinaryEntropyBits q / q) * Real.log 2 * q
      _ = (InformationTheory.realBinaryEntropyBits q / q) * q * Real.log 2 := by ring
      _ = InformationTheory.realBinaryEntropyBits q * Real.log 2 := by
        rw [div_mul_cancel₀ _ hq0.ne']
  linarith

/-- For $0 < q \le 1$, any $p \in [0, 1]$ with $p \ne p^*(q)$ achieves strictly smaller
zero-battery message rate than $p^*(q)$. -/
theorem zeroBatteryMaxRate_lt_opt {q p : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hne : p ≠ zeroBatteryOptProb q) :
    zeroBatteryMaxRate q p < zeroBatteryMaxRate q (zeroBatteryOptProb q) := by
  have hopt0 : 0 ≤ zeroBatteryOptProb q := (zeroBatteryOptProb_pos hq0).le
  have hopt1 : zeroBatteryOptProb q ≤ 1 := (zeroBatteryOptProb_lt_one hq0 hq1).le
  rcases hne.lt_or_gt with hlt | hgt
  · exact strictMonoOn_zeroBatteryMaxRate hq0 hq1 ⟨hp0, hlt.le⟩ ⟨hopt0, le_rfl⟩ hlt
  · exact strictAntiOn_zeroBatteryMaxRate hq0 hq1 ⟨le_rfl, hopt1⟩ ⟨hgt.le, hp1⟩ hgt

/-- For $0 < q \le 1$ and $p \in [0, 1]$, `zeroBatteryOptProb q` globally maximizes
`zeroBatteryMaxRate q` on $[0, 1]$. -/
theorem zeroBatteryMaxRate_le_opt {q p : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    zeroBatteryMaxRate q p ≤ zeroBatteryMaxRate q (zeroBatteryOptProb q) := by
  rcases eq_or_ne p (zeroBatteryOptProb q) with rfl | hne
  · exact le_rfl
  · exact (zeroBatteryMaxRate_lt_opt hq0 hq1 hp0 hp1 hne).le

end ZeroBatteryRegionsAndRate

/-! ### 2. Zero-Battery Peak and Average AoI, Geometric Renewal Bridges & Trade-off (Eq. (19)) -/

section ZeroBatteryAoI

/-- Zero-battery stationary average Age of Information $A_a = \frac{2 - p q}{2 p q}$ (Section IV,
Eq. (19)). -/
def zeroBatteryAvgAoI (q p : ℝ) : ℝ :=
  (2 - p * q) / (2 * (p * q))

/-- Definitional unfolding of `zeroBatteryAvgAoI`. -/
lemma zeroBatteryAvgAoI_def (q p : ℝ) :
    zeroBatteryAvgAoI q p = (2 - p * q) / (2 * (p * q)) := by rfl

/-- Minimum zero-battery average peak Age of Information $A_p^{\min, 0} = \frac{1}{q}$. -/
def minPeakAoIZero (q : ℝ) : ℝ :=
  1 / q

/-- Definitional unfolding of `minPeakAoIZero`. -/
lemma minPeakAoIZero_def (q : ℝ) :
    minPeakAoIZero q = 1 / q := by rfl

/-- Minimum zero-battery average Age of Information $A_a^{\min, 0} = \frac{2 - q}{2 q}$. -/
def minAvgAoIZero (q : ℝ) : ℝ :=
  (2 - q) / (2 * q)

/-- Definitional unfolding of `minAvgAoIZero`. -/
lemma minAvgAoIZero_def (q : ℝ) :
    minAvgAoIZero q = (2 - q) / (2 * q) := by rfl

/-- Transmitting at every energy arrival ($p = 1$) achieves `minPeakAoIZero q`. -/
@[simp, grind =] theorem zeroBatteryPeakAoI_one (q : ℝ) :
    zeroBatteryPeakAoI q 1 = minPeakAoIZero q := by
  simp [zeroBatteryPeakAoI_def, minPeakAoIZero_def]

/-- Transmitting at every energy arrival ($p = 1$) achieves `minAvgAoIZero q`. -/
@[simp, grind =] theorem zeroBatteryAvgAoI_one (q : ℝ) :
    zeroBatteryAvgAoI q 1 = minAvgAoIZero q := by
  simp [zeroBatteryAvgAoI_def, minAvgAoIZero_def]

/-- In the zero-battery case, the average AoI and peak AoI are related by the affine identity
$A_a = A_p - \frac{1}{2}$ for $q \ne 0$ and $p \ne 0$. -/
theorem zeroBatteryAvgAoI_eq_peakAoI_sub_half {q p : ℝ} (hq : q ≠ 0) (hp : p ≠ 0) :
    zeroBatteryAvgAoI q p = zeroBatteryPeakAoI q p - 1 / 2 := by
  rw [zeroBatteryAvgAoI_def, zeroBatteryPeakAoI_def]
  have hpq : p * q ≠ 0 := mul_ne_zero hp hq
  field_simp

/-- In the zero-battery case, an average AoI constraint $A_a \le c_a$ is equivalent to the peak AoI
constraint $A_p \le c_a + \frac{1}{2}$ (Section V, l. 255). -/
theorem zeroBatteryAvgAoI_le_iff_peakAoI_le {q p c_a : ℝ} (hq : q ≠ 0) (hp : p ≠ 0) :
    zeroBatteryAvgAoI q p ≤ c_a ↔ zeroBatteryPeakAoI q p ≤ c_a + 1 / 2 := by
  rw [zeroBatteryAvgAoI_eq_peakAoI_sub_half hq hp, sub_le_iff_le_add]

/-- In the zero-battery case with $q > 0$, $p > 0$, and $c_p > 0$, the peak AoI constraint
$A_p \le c_p$ is equivalent to the lower bound $\frac{1}{q c_p} \le p$ on the transmission
probability (Section V, l. 255). -/
theorem zeroBatteryPeakAoI_le_iff {q p c_p : ℝ} (hq0 : 0 < q) (hp0 : 0 < p) (hc : 0 < c_p) :
    zeroBatteryPeakAoI q p ≤ c_p ↔ 1 / (q * c_p) ≤ p := by
  rw [zeroBatteryPeakAoI_def, div_le_iff₀ (mul_pos hp0 hq0), div_le_iff₀ (mul_pos hq0 hc)]
  constructor <;> intro h <;> nlinarith

/-- For $q > 0$ and $p \in (0, 1]$, `minPeakAoIZero q` is a global lower bound on
`zeroBatteryPeakAoI q p`. -/
theorem minPeakAoIZero_le_zeroBatteryPeakAoI {q p : ℝ} (hq0 : 0 < q)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    minPeakAoIZero q ≤ zeroBatteryPeakAoI q p := by
  rw [minPeakAoIZero_def, zeroBatteryPeakAoI_def]
  exact one_div_le_one_div_of_le (mul_pos hp0 hq0) (mul_le_of_le_one_left hq0.le hp1)

/-- For $q > 0$ and $p \in (0, 1]$, `minAvgAoIZero q` is a global lower bound on
`zeroBatteryAvgAoI q p`. -/
theorem minAvgAoIZero_le_zeroBatteryAvgAoI {q p : ℝ} (hq0 : 0 < q)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    minAvgAoIZero q ≤ zeroBatteryAvgAoI q p := by
  have hpeak := minPeakAoIZero_le_zeroBatteryPeakAoI hq0 hp0 hp1
  have h1 := zeroBatteryAvgAoI_eq_peakAoI_sub_half hq0.ne' hp0.ne'
  have h2 := zeroBatteryAvgAoI_eq_peakAoI_sub_half hq0.ne' one_ne_zero
  rw [zeroBatteryAvgAoI_one, zeroBatteryPeakAoI_one] at h2
  linarith

/-- For $q > 0$ and $p \in (0, 1]$, `zeroBatteryPeakAoI q p = minPeakAoIZero q` if and only if
$p = 1$. -/
theorem zeroBatteryPeakAoI_eq_minPeakAoIZero_iff {q p : ℝ} (hq0 : 0 < q)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    zeroBatteryPeakAoI q p = minPeakAoIZero q ↔ p = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [zeroBatteryPeakAoI_def, minPeakAoIZero_def,
    div_eq_div_iff (mul_ne_zero hp0.ne' hq0.ne') hq0.ne'] at h
  nlinarith

/-- For $q > 0$ and $p \in (0, 1]$, `zeroBatteryAvgAoI q p = minAvgAoIZero q` if and only if
$p = 1$. -/
theorem zeroBatteryAvgAoI_eq_minAvgAoIZero_iff {q p : ℝ} (hq0 : 0 < q)
    (hp0 : 0 < p) (hp1 : p ≤ 1) :
    zeroBatteryAvgAoI q p = minAvgAoIZero q ↔ p = 1 := by
  have h1 := zeroBatteryAvgAoI_eq_peakAoI_sub_half hq0.ne' hp0.ne'
  have h2 := zeroBatteryAvgAoI_eq_peakAoI_sub_half hq0.ne' one_ne_zero
  rw [zeroBatteryAvgAoI_one, zeroBatteryPeakAoI_one] at h2
  rw [h1, h2, sub_left_inj]
  exact zeroBatteryPeakAoI_eq_minPeakAoIZero_iff hq0 hp0 hp1

/-- Fundamental zero-battery age-rate trade-off (Section IV, ll. 239–240): any positive message
rate $R > 0$ in `InZeroBatteryAmpRegion q p R Δ_a` forces randomized transmission ($p < 1$) and
therefore strictly exceeds both the minimum peak AoI $A_p^{\min, 0}$ and the minimum average AoI
$A_a^{\min, 0}$. -/
theorem minPeakAoIZero_lt_of_pos_rate {q p R Δ_a : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hR : 0 < R) (hamp : InZeroBatteryAmpRegion q p R Δ_a) :
    minPeakAoIZero q < zeroBatteryPeakAoI q p ∧ minAvgAoIZero q < zeroBatteryAvgAoI q p := by
  have hamp' := (inZeroBatteryAmpRegion_iff q p R Δ_a).mp hamp
  have hp_ne_one : p ≠ 1 := by
    intro hp_eq
    have hzero : zeroBatteryMaxRate q p = 0 :=
      (zeroBatteryMaxRate_eq_zero_iff hq0 hq1 hp0.le hp1).mpr (Or.inr hp_eq)
    linarith [hamp'.2.2.1]
  refine ⟨lt_of_le_of_ne (minPeakAoIZero_le_zeroBatteryPeakAoI hq0 hp0 hp1) fun h ↦
    hp_ne_one ((zeroBatteryPeakAoI_eq_minPeakAoIZero_iff hq0 hp0 hp1).mp h.symm),
    lt_of_le_of_ne (minAvgAoIZero_le_zeroBatteryAvgAoI hq0 hp0 hp1) fun h ↦
    hp_ne_one ((zeroBatteryAvgAoI_eq_minAvgAoIZero_iff hq0 hp0 hp1).mp h.symm)⟩

/-- Identification of `zeroBatteryPeakAoI q p` with `(geomInterUpdatePMF (p * q) ...).peakAoI`. -/
theorem zeroBatteryPeakAoI_eq_geomInterUpdatePMF_peakAoI {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (geomInterUpdatePMF (p * q) (mul_pos hp0 hq0)
      ((mul_le_of_le_one_left hq0.le hp1).trans hq1)).peakAoI =
      zeroBatteryPeakAoI q p := by
  rw [peakAoI_geomInterUpdatePMF, zeroBatteryPeakAoI_def]

/-- Identification of `zeroBatteryAvgAoI q p` with `(geomInterUpdatePMF (p * q) ...).avgAoI`. -/
theorem zeroBatteryAvgAoI_eq_geomInterUpdatePMF_avgAoI {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    (geomInterUpdatePMF (p * q) (mul_pos hp0 hq0)
      ((mul_le_of_le_one_left hq0.le hp1).trans hq1)).avgAoI =
      zeroBatteryAvgAoI q p := by
  rw [avgAoI_geomInterUpdatePMF, zeroBatteryAvgAoI_def]

/-- Renewal convergence of the finite-horizon expected average peak AoI under the geometric
inter-update distribution `geomInterUpdatePMF (p * q)` to `zeroBatteryPeakAoI q p - 1`. -/
theorem tendsto_integral_avgPeakAoI_zeroBattery {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) *
        (∫ ω, (∑ i ∈ Finset.range n, interUpdateRV i ω) ∂interUpdateSeqMeasure
          (geomInterUpdatePMF (p * q) (mul_pos hp0 hq0)
            ((mul_le_of_le_one_left hq0.le hp1).trans hq1))) - 1)
      atTop (𝓝 (zeroBatteryPeakAoI q p - 1)) := by
  rw [← zeroBatteryPeakAoI_eq_geomInterUpdatePMF_peakAoI hq0 hq1 hp0 hp1]
  exact tendsto_integral_avgPeakAoI _

/-- Almost-sure convergence of the empirical average AoI `sampleAvgAoI n` under
`geomInterUpdatePMF (p * q)` to `zeroBatteryAvgAoI q p`. -/
theorem ae_tendsto_sampleAvgAoI_zeroBattery {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ ω ∂interUpdateSeqMeasure (geomInterUpdatePMF (p * q) (mul_pos hp0 hq0)
        ((mul_le_of_le_one_left hq0.le hp1).trans hq1)),
      Tendsto (fun n : ℕ ↦ sampleAvgAoI n ω) atTop (𝓝 (zeroBatteryAvgAoI q p)) := by
  rw [← zeroBatteryAvgAoI_eq_geomInterUpdatePMF_avgAoI hq0 hq1 hp0 hp1]
  exact ae_tendsto_sampleAvgAoI _

/-- Renewal convergence of the expected empirical average AoI under `geomInterUpdatePMF (p * q)`
to `zeroBatteryAvgAoI q p`. -/
theorem tendsto_integral_sampleAvgAoI_zeroBattery {q p : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ ↦ ∫ ω, sampleAvgAoI n ω ∂interUpdateSeqMeasure
        (geomInterUpdatePMF (p * q) (mul_pos hp0 hq0)
          ((mul_le_of_le_one_left hq0.le hp1).trans hq1)))
      atTop (𝓝 (zeroBatteryAvgAoI q p)) := by
  rw [← zeroBatteryAvgAoI_eq_geomInterUpdatePMF_avgAoI hq0 hq1 hp0 hp1]
  exact tendsto_integral_sampleAvgAoI _

end ZeroBatteryAoI

/-! ### 3. Operational Section IV Synthesis & Case-1 Counterexamples for Eq. (18) -/

section OperationalSynthesisAndEq18

/-- Operational zero-battery age-rate trade-off for state amplification: any operationally
achievable positive rate `0 < R` under `IsZeroBatteryAmpAchievable q R Δ_a` forces an interior
single-letter transmission probability `p ∈ (0, 1)` strictly exceeding both `minPeakAoIZero q` and
`minAvgAoIZero q`. -/
theorem minPeakAoIZero_lt_of_pos_rate_operational {q R Δ_a : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hR : 0 < R)
    (hamp : IsZeroBatteryAmpAchievable q R Δ_a) :
    ∃ p ∈ Set.Ioo (0 : ℝ) 1,
      InZeroBatteryAmpRegion q p R Δ_a ∧
      minPeakAoIZero q < zeroBatteryPeakAoI q p ∧
      minAvgAoIZero q < zeroBatteryAvgAoI q p := by
  obtain ⟨p, ⟨hp0, hp1⟩, hreg⟩ := (isZeroBatteryAmpAchievable_iff hq0.le hq1.le).mp hamp
  have hreg' := (inZeroBatteryAmpRegion_iff q p R Δ_a).mp hreg
  have hne : ¬ (p = 0 ∨ p = 1) := by
    intro h
    have hzero : zeroBatteryMaxRate q p = 0 :=
      (zeroBatteryMaxRate_eq_zero_iff hq0 hq1 hp0 hp1).mpr h
    linarith [hreg'.2.2.1]
  rw [not_or] at hne
  have hp0' : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hne.1)
  have hp1' : p < 1 := lt_of_le_of_ne hp1 hne.2
  have hlt := minPeakAoIZero_lt_of_pos_rate hq0 hq1 hp0' hp1 hR hreg
  exact ⟨p, ⟨hp0', hp1'⟩, hreg, hlt.1, hlt.2⟩

/-- Operational zero-battery age-rate trade-off for peak-AoI-constrained deterministic state
masking: any operationally achievable positive rate `0 < R` under
`IsZeroBatteryDetPeakMaskAchievable c_p q R Δ_m` forces `minPeakAoIZero q < c_p`. -/
theorem minPeakAoIZero_lt_of_detPeakMask_pos_rate {c_p q R Δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hcp : 0 < c_p) (hR : 0 < R)
    (hmask : IsZeroBatteryDetPeakMaskAchievable c_p q R Δ_m) :
    minPeakAoIZero q < c_p := by
  obtain ⟨p, ⟨hp0, hp1⟩, hreg, hpeak⟩ :=
    (isZeroBatteryDetPeakMaskAchievable_iff hq0 hq1.le hcp).mp hmask
  have hreg' := (inZeroBatteryMaskRegion_iff q p R Δ_m).mp hreg
  have hp_ne_one : p ≠ 1 := by
    intro hp_eq
    have hzero : zeroBatteryMaxRate q p = 0 :=
      (zeroBatteryMaxRate_eq_zero_iff hq0 hq1 hp0.le hp1).mpr (Or.inr hp_eq)
    linarith [hreg'.2.1]
  have hlt : minPeakAoIZero q < zeroBatteryPeakAoI q p :=
    lt_of_le_of_ne (minPeakAoIZero_le_zeroBatteryPeakAoI hq0 hp0 hp1) fun h ↦
      hp_ne_one ((zeroBatteryPeakAoI_eq_minPeakAoIZero_iff hq0 hp0 hp1).mp h.symm)
  exact hlt.trans_le hpeak

private lemma log_div_gt_of_exp_bound' {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {n : ℕ} (hn : 0 < n)
    (hbd : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      x ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ)) < a / b) :
    x < Real.log (a / b) := by
  have hexp : Real.exp x < a / b := (Real.exp_bound' hx0 hx1 hn).trans_lt hbd
  exact (Real.lt_log_iff_exp_lt (div_pos ha hb)).mpr hexp

private lemma log_div_lt_of_sum_le_exp {a b x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx0 : 0 ≤ x) (n : ℕ) (hbd : a / b < ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ)) :
    Real.log (a / b) < x := by
  have hexp : a / b < Real.exp x := hbd.trans_le (Real.sum_le_exp_of_nonneg hx0 n)
  exact (Real.log_lt_iff_lt_exp (div_pos ha hb)).mpr hexp

/-- Stochastic-vs-deterministic Eq. (18) separation (Case (a), peak-AoI `c_p = 3`, `q = 1/2`,
`R = 0`): the randomized encoder `zeroBatteryRandEncoder (2/3)` with `p = 1` achieves
`Δ_m = (1/2) * H_b(1/3) < 2/3` both single-letter and operationally, whereas no deterministic
zero-battery causal code can achieve `(0, Δ_m)` under `c_p = 3`. -/
theorem eq18_stochastic_vs_det_peak_zero_rate :
    let Δ_m : ℝ := (1 / 2) * InformationTheory.realBinaryEntropyBits (1 / 3)
    Δ_m < 2 / 3 ∧
    InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF (1 / 2))
      (zeroBatteryStrategyPMF 1) (zeroBatteryRandEncoder (2 / 3))
      noiselessBinaryChannel 0 Δ_m ∧
    (¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      InZeroBatteryMaskRegion (1 / 2) p 0 Δ_m ∧ zeroBatteryPeakAoI (1 / 2) p ≤ 3) ∧
    IsZeroBatteryPeakMaskAchievable 3 (1 / 2) 0 Δ_m ∧
    ¬ IsZeroBatteryDetPeakMaskAchievable 3 (1 / 2) 0 Δ_m := by
  dsimp only
  set Δ_m : ℝ := (1 / 2) * InformationTheory.realBinaryEntropyBits (1 / 3)
  have hΔ_lt : Δ_m < 2 / 3 := by
    have hle : InformationTheory.realBinaryEntropyBits (1 / 3) ≤ 1 :=
      InformationTheory.realBinaryEntropyBits_le_one (1 / 3)
    dsimp only [Δ_m]
    linarith
  have hreg : InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF (1 / 2))
      (zeroBatteryStrategyPMF 1) (zeroBatteryRandEncoder (2 / 3))
      noiselessBinaryChannel 0 Δ_m := by
    rw [inCausalMaskRegion_zeroBatteryRandEncoder_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hsym : InformationTheory.realBinaryEntropyBits (2 / 3) =
        InformationTheory.realBinaryEntropyBits (1 / 3) := by
      rw [← InformationTheory.realBinaryEntropyBits_one_sub (2 / 3)]
      norm_num
    refine ⟨le_rfl, ?_, ?_⟩
    · norm_num
    · have hmul1 : (1 / 2 : ℝ) * (2 / 3) = 1 / 3 := by norm_num
      rw [hmul1, hsym]
      dsimp only [Δ_m]
      linarith
  have hno_det_single : ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      InZeroBatteryMaskRegion (1 / 2) p 0 Δ_m ∧ zeroBatteryPeakAoI (1 / 2) p ≤ 3 := by
    rintro ⟨p, ⟨hp0, _⟩, hmask, hpeak⟩
    have hp_ge : 2 / 3 ≤ p := by
      have hiff := (zeroBatteryPeakAoI_le_iff (q := 1 / 2) (p := p) (c_p := 3)
        (by norm_num) hp0 (by norm_num)).mp hpeak
      linarith
    have hmask_le : p ≤ Δ_m := by
      have hm := ((inZeroBatteryMaskRegion_iff (1 / 2) p 0 Δ_m).mp hmask).2.2
      rw [zeroBatteryMinMask_def, InformationTheory.realBinaryEntropyBits_half, mul_one] at hm
      exact hm
    linarith
  have hach : IsZeroBatteryPeakMaskAchievable 3 (1 / 2) 0 Δ_m := by
    refine isZeroBatteryPeakMaskAchievable_of_randParams (q := 1 / 2) (p := 1) (α₁ := 2 / 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hreg
    rw [zeroBatteryPeakAoI_def]
    norm_num
  have hnot_det : ¬ IsZeroBatteryDetPeakMaskAchievable 3 (1 / 2) 0 Δ_m := by
    rw [isZeroBatteryDetPeakMaskAchievable_iff (by norm_num) (by norm_num) (by norm_num)]
    exact hno_det_single
  exact ⟨hΔ_lt, hreg, hno_det_single, hach, hnot_det⟩

/-- Stochastic-vs-deterministic Eq. (18) separation (Case (b), peak-AoI `c_p = 3`, `q = 1/2`,
`R > 0`): at `p = 3/4`, `α₁ = 8/9`, the randomized encoder `zeroBatteryRandEncoder (8/9)` achieves
strictly positive rate `R > 0` with masking leakage `Δ_m < 2/3` and peak AoI `≤ 3`, beating all
deterministic zero-battery causal codes. -/
theorem eq18_stochastic_vs_det_peak_pos_rate :
    let R : ℝ := InformationTheory.realBinaryEntropyBits (1 / 3) -
      (3 / 4) * InformationTheory.realBinaryEntropyBits (4 / 9)
    let Δ_m : ℝ := (3 / 4) * (InformationTheory.realBinaryEntropyBits (4 / 9) -
      (1 / 2) * InformationTheory.realBinaryEntropyBits (8 / 9))
    0 < R ∧
    Δ_m < 2 / 3 ∧
    InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF (1 / 2))
      (zeroBatteryStrategyPMF (3 / 4)) (zeroBatteryRandEncoder (8 / 9))
      noiselessBinaryChannel R Δ_m ∧
    (¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      InZeroBatteryMaskRegion (1 / 2) p R Δ_m ∧ zeroBatteryPeakAoI (1 / 2) p ≤ 3) ∧
    IsZeroBatteryPeakMaskAchievable 3 (1 / 2) R Δ_m ∧
    ¬ IsZeroBatteryDetPeakMaskAchievable 3 (1 / 2) R Δ_m := by
  dsimp only
  set R : ℝ := InformationTheory.realBinaryEntropyBits (1 / 3) -
    (3 / 4) * InformationTheory.realBinaryEntropyBits (4 / 9)
  set Δ_m : ℝ := (3 / 4) * (InformationTheory.realBinaryEntropyBits (4 / 9) -
    (1 / 2) * InformationTheory.realBinaryEntropyBits (8 / 9))
  have hR_pos : 0 < R := by
    have hpos := zeroBatteryMaxRate_pos (q := 4 / 9) (p := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [zeroBatteryMaxRate_def] at hpos
    have hmul : (3 / 4 : ℝ) * (4 / 9) = 1 / 3 := by norm_num
    rwa [hmul] at hpos
  have hΔ_lt : Δ_m < 2 / 3 := by
    have hup : InformationTheory.realBinaryEntropyBits (4 / 9) ≤ 1 :=
      InformationTheory.realBinaryEntropyBits_le_one (4 / 9)
    have hlow : 4 * (8 / 9 : ℝ) * (1 - 8 / 9) ≤ InformationTheory.realBinaryEntropyBits (8 / 9) :=
      InformationTheory.four_mul_self_mul_one_sub_le_realBinaryEntropyBits
        (by norm_num) (by norm_num)
    dsimp only [Δ_m]
    linarith
  have hreg : InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF (1 / 2))
      (zeroBatteryStrategyPMF (3 / 4)) (zeroBatteryRandEncoder (8 / 9))
      noiselessBinaryChannel R Δ_m := by
    rw [inCausalMaskRegion_zeroBatteryRandEncoder_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have h1 : (3 / 4 : ℝ) * (1 / 2) * (8 / 9) = 1 / 3 := by norm_num
    have h2 : (1 / 2 : ℝ) * (8 / 9) = 4 / 9 := by norm_num
    rw [h1, h2]
    exact ⟨hR_pos.le, le_rfl, le_rfl⟩
  have hno_det_single : ¬ ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      InZeroBatteryMaskRegion (1 / 2) p R Δ_m ∧ zeroBatteryPeakAoI (1 / 2) p ≤ 3 := by
    rintro ⟨p, ⟨hp0, _⟩, hmask, hpeak⟩
    have hp_ge : 2 / 3 ≤ p := by
      have hiff := (zeroBatteryPeakAoI_le_iff (q := 1 / 2) (p := p) (c_p := 3)
        (by norm_num) hp0 (by norm_num)).mp hpeak
      linarith
    have hmask_le : p ≤ Δ_m := by
      have hm := ((inZeroBatteryMaskRegion_iff (1 / 2) p R Δ_m).mp hmask).2.2
      rw [zeroBatteryMinMask_def, InformationTheory.realBinaryEntropyBits_half, mul_one] at hm
      exact hm
    linarith
  have hach : IsZeroBatteryPeakMaskAchievable 3 (1 / 2) R Δ_m := by
    refine isZeroBatteryPeakMaskAchievable_of_randParams (q := 1 / 2) (p := 3 / 4) (α₁ := 8 / 9)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ hreg
    rw [zeroBatteryPeakAoI_def]
    norm_num
  have hnot_det : ¬ IsZeroBatteryDetPeakMaskAchievable 3 (1 / 2) R Δ_m := by
    rw [isZeroBatteryDetPeakMaskAchievable_iff (by norm_num) (by norm_num) (by norm_num)]
    exact hno_det_single
  exact ⟨hR_pos, hΔ_lt, hreg, hno_det_single, hach, hnot_det⟩

/-- Stochastic-vs-deterministic Eq. (18) separation (Case (c), unconstrained AoI `c_p = ∞`,
`q = 1/2`, `R > 0`): at `p = 1/10`, `α₁ = 4/5`, `zeroBatteryRandEncoder (4/5)` achieves `(R, Δ_m)`
with `0 < R` and `Δ_m < 1/15`, whereas every deterministic zero-battery causal code with masking
leakage `≤ Δ_m` has rate at most `zeroBatteryMaxRate (1/2) (1/15) < R`. -/
theorem eq18_stochastic_vs_det_unconstrained_pos_rate :
    let R : ℝ := InformationTheory.realBinaryEntropyBits (1 / 25) -
      (1 / 10) * InformationTheory.realBinaryEntropyBits (2 / 5)
    let Δ_m : ℝ := (1 / 10) * (InformationTheory.realBinaryEntropyBits (2 / 5) -
      (1 / 2) * InformationTheory.realBinaryEntropyBits (4 / 5))
    0 < R ∧
    Δ_m < 1 / 15 ∧
    InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF (1 / 2))
      (zeroBatteryStrategyPMF (1 / 10)) (zeroBatteryRandEncoder (4 / 5))
      noiselessBinaryChannel R Δ_m ∧
    (¬ ∃ p ∈ Set.Icc (0 : ℝ) 1, InZeroBatteryMaskRegion (1 / 2) p R Δ_m) ∧
    IsZeroBatteryMaskAchievable (1 / 2) R Δ_m ∧
    ¬ IsZeroBatteryDetMaskAchievable (1 / 2) R Δ_m := by
  dsimp only
  set R : ℝ := InformationTheory.realBinaryEntropyBits (1 / 25) -
    (1 / 10) * InformationTheory.realBinaryEntropyBits (2 / 5)
  set Δ_m : ℝ := (1 / 10) * (InformationTheory.realBinaryEntropyBits (2 / 5) -
    (1 / 2) * InformationTheory.realBinaryEntropyBits (4 / 5))
  have hR_pos : 0 < R := by
    have hpos := zeroBatteryMaxRate_pos (q := 2 / 5) (p := 1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [zeroBatteryMaxRate_def] at hpos
    have hmul : (1 / 10 : ℝ) * (2 / 5) = 1 / 25 := by norm_num
    rwa [hmul] at hpos
  have hΔ_lt : Δ_m < 1 / 15 := by
    have hup : InformationTheory.realBinaryEntropyBits (2 / 5) ≤
        1 - (2 / Real.log 2) * (2 / 5 - 1 / 2) ^ 2 :=
      InformationTheory.realBinaryEntropyBits_le_one_sub_two_div_log_two_mul_sq
        (by norm_num) (by norm_num)
    have hlow : 4 * (4 / 5 : ℝ) * (1 - 4 / 5) ≤ InformationTheory.realBinaryEntropyBits (4 / 5) :=
      InformationTheory.four_mul_self_mul_one_sub_le_realBinaryEntropyBits
        (by norm_num) (by norm_num)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    have htwo_div : 2 < 2 / Real.log 2 := (lt_div_iff₀ hlog2_pos).mpr (by linarith)
    dsimp only [Δ_m]
    nlinarith
  have hrate_gap : zeroBatteryMaxRate (1 / 2) (1 / 15) < R := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [zeroBatteryMaxRate_def, InformationTheory.realBinaryEntropyBits_half, mul_one]
    have hmul1 : (1 / 15 : ℝ) * (1 / 2) = 1 / 30 := by norm_num
    rw [hmul1]
    suffices h : InformationTheory.realBinaryEntropy (1 / 30) - (1 / 15) * Real.log 2 <
        InformationTheory.realBinaryEntropy (1 / 25) -
          (1 / 10) * InformationTheory.realBinaryEntropy (2 / 5) by
      have h1 : InformationTheory.realBinaryEntropyBits (1 / 30) =
          InformationTheory.realBinaryEntropy (1 / 30) / Real.log 2 :=
        InformationTheory.realBinaryEntropyBits_def (1 / 30)
      have h2 : InformationTheory.realBinaryEntropyBits (1 / 25) =
          InformationTheory.realBinaryEntropy (1 / 25) / Real.log 2 :=
        InformationTheory.realBinaryEntropyBits_def (1 / 25)
      have h3 : InformationTheory.realBinaryEntropyBits (2 / 5) =
          InformationTheory.realBinaryEntropy (2 / 5) / Real.log 2 :=
        InformationTheory.realBinaryEntropyBits_def (2 / 5)
      dsimp only [R]
      rw [h1, h2, h3]
      have hdiv := div_lt_div_of_pos_right h hlog2_pos
      have hL : (InformationTheory.realBinaryEntropy (1 / 30) - (1 / 15) * Real.log 2) /
            Real.log 2 =
          InformationTheory.realBinaryEntropy (1 / 30) / Real.log 2 - 1 / 15 := by
        field_simp [hlog2_pos.ne']
      have hR' : (InformationTheory.realBinaryEntropy (1 / 25) -
            (1 / 10) * InformationTheory.realBinaryEntropy (2 / 5)) / Real.log 2 =
          InformationTheory.realBinaryEntropy (1 / 25) / Real.log 2 -
            (1 / 10) * (InformationTheory.realBinaryEntropy (2 / 5) / Real.log 2) := by
        ring
      linarith
    have hE30 : InformationTheory.realBinaryEntropy (1 / 30) =
        (1 / 30) * (Real.log 2 + Real.log 3 + Real.log 5) + (29 / 30) * Real.log (30 / 29) := by
      rw [InformationTheory.realBinaryEntropy_def, Real.negMulLog_def]
      dsimp only
      have h1 : 1 - (1 / 30 : ℝ) = 29 / 30 := by norm_num
      have h2 : Real.log (1 / 30 : ℝ) = -(Real.log 2 + Real.log 3 + Real.log 5) := by
        rw [one_div, Real.log_inv, show (30 : ℝ) = 2 * 3 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
      have h3 : Real.log (29 / 30 : ℝ) = -Real.log (30 / 29) := by
        rw [← Real.log_inv, inv_div]
      rw [h1, h2, h3]
      ring
    have hE25 : InformationTheory.realBinaryEntropy (1 / 25) =
        (2 / 25) * Real.log 5 + (24 / 25) * Real.log (25 / 24) := by
      rw [InformationTheory.realBinaryEntropy_def, Real.negMulLog_def]
      dsimp only
      have h1 : 1 - (1 / 25 : ℝ) = 24 / 25 := by norm_num
      have h2 : Real.log (1 / 25 : ℝ) = -(2 * Real.log 5) := by
        rw [one_div, Real.log_inv, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.log_pow]
        ring
      have h3 : Real.log (24 / 25 : ℝ) = -Real.log (25 / 24) := by
        rw [← Real.log_inv, inv_div]
      rw [h1, h2, h3]
      ring
    have hE25' : InformationTheory.realBinaryEntropy (2 / 5) =
        Real.log 5 - (2 / 5) * Real.log 2 - (3 / 5) * Real.log 3 := by
      rw [InformationTheory.realBinaryEntropy_def, Real.negMulLog_def]
      dsimp only
      have h1 : 1 - (2 / 5 : ℝ) = 3 / 5 := by norm_num
      have h2 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 :=
        Real.log_div (by norm_num) (by norm_num)
      have h3 : Real.log (3 / 5 : ℝ) = Real.log 3 - Real.log 5 :=
        Real.log_div (by norm_num) (by norm_num)
      rw [h1, h2, h3]
      ring
    have hlog32 : (2 / 5 : ℝ) < Real.log (3 / 2) := by
      refine log_div_gt_of_exp_bound' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (n := 5) (by decide) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hlog54 : Real.log (5 / 4) < 2233 / 10000 := by
      refine log_div_lt_of_sum_le_exp (by norm_num) (by norm_num) (by norm_num) 4 ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hlog2524 : (4081 / 100000 : ℝ) < Real.log (25 / 24) := by
      refine log_div_gt_of_exp_bound' (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (n := 3) (by decide) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hlog3029 : Real.log (30 / 29) < 3391 / 100000 := by
      refine log_div_lt_of_sum_le_exp (by norm_num) (by norm_num) (by norm_num) 3 ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have hlog3_eq : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [Real.log_div (by norm_num) (by norm_num)]
      ring
    have hlog5_eq : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
      rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      ring
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    rw [hE30, hE25, hE25', hlog3_eq, hlog5_eq]
    linarith
  have hreg : InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF (1 / 2))
      (zeroBatteryStrategyPMF (1 / 10)) (zeroBatteryRandEncoder (4 / 5))
      noiselessBinaryChannel R Δ_m := by
    rw [inCausalMaskRegion_zeroBatteryRandEncoder_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have h1 : (1 / 10 : ℝ) * (1 / 2) * (4 / 5) = 1 / 25 := by norm_num
    have h2 : (1 / 2 : ℝ) * (4 / 5) = 2 / 5 := by norm_num
    rw [h1, h2]
    exact ⟨hR_pos.le, le_rfl, le_rfl⟩
  have hno_det_single : ¬ ∃ p ∈ Set.Icc (0 : ℝ) 1, InZeroBatteryMaskRegion (1 / 2) p R Δ_m := by
    rintro ⟨p, ⟨hp0, _⟩, hmask⟩
    have hm := (inZeroBatteryMaskRegion_iff (1 / 2) p R Δ_m).mp hmask
    have hp_le_Δ : p ≤ Δ_m := by
      have hm' := hm.2.2
      rw [zeroBatteryMinMask_def, InformationTheory.realBinaryEntropyBits_half, mul_one] at hm'
      exact hm'
    have h15_le_opt : (1 / 15 : ℝ) ≤ zeroBatteryOptProb (1 / 2) := by
      rw [zeroBatteryOptProb_half]
      norm_num
    have hp_lt_15 : p < 1 / 15 := hp_le_Δ.trans_lt hΔ_lt
    have hmono : zeroBatteryMaxRate (1 / 2) p ≤ zeroBatteryMaxRate (1 / 2) (1 / 15) :=
      (strictMonoOn_zeroBatteryMaxRate (q := 1 / 2) (by norm_num) (by norm_num)).monotoneOn
        ⟨hp0, hp_lt_15.le.trans h15_le_opt⟩ ⟨by norm_num, h15_le_opt⟩ hp_lt_15.le
    linarith [hm.2.1]
  have hach : IsZeroBatteryMaskAchievable (1 / 2) R Δ_m :=
    isZeroBatteryMaskAchievable_of_randParams (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hreg
  have hnot_det : ¬ IsZeroBatteryDetMaskAchievable (1 / 2) R Δ_m := by
    rw [isZeroBatteryDetMaskAchievable_iff (by norm_num) (by norm_num)]
    exact hno_det_single
  exact ⟨hR_pos, hΔ_lt, hreg, hno_det_single, hach, hnot_det⟩

/-- Concrete joint operational non-vacuity witness at `q = 1/2`, `p = 4/5` (deterministic) and
`p = 3/4, α₁ = 8/9` (randomized), `c_p = 3`, simultaneously inhabiting
`IsZeroBatteryDetAmpAchievable`, `IsZeroBatteryDetPeakMaskAchievable`, and
`IsZeroBatteryPeakMaskAchievable` with strictly positive rates and masking leakage below `2/3`. -/
theorem exists_zeroBatteryCoding_nonvacuity_witness :
    ∃ (c_p q R Δ_a R' Δ_m R'' Δ_m' : ℝ),
      0 < q ∧ q < 1 ∧ 0 < c_p ∧ 0 < R ∧ 0 < Δ_a ∧ 0 < R' ∧ 0 < R'' ∧ Δ_m' < 2 / 3 ∧
      IsZeroBatteryDetAmpAchievable q R Δ_a ∧
      IsZeroBatteryDetPeakMaskAchievable c_p q R' Δ_m ∧
      IsZeroBatteryPeakMaskAchievable c_p q R'' Δ_m' := by
  let R : ℝ := zeroBatteryMaxRate (1 / 2) (4 / 5)
  let Δ_a : ℝ := (4 / 5 : ℝ)
  let R'' : ℝ := InformationTheory.realBinaryEntropyBits (1 / 3) -
    (3 / 4) * InformationTheory.realBinaryEntropyBits (4 / 9)
  let Δ_m' : ℝ := (3 / 4) * (InformationTheory.realBinaryEntropyBits (4 / 9) -
    (1 / 2) * InformationTheory.realBinaryEntropyBits (8 / 9))
  have hR_pos : 0 < R :=
    zeroBatteryMaxRate_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hdetAmp : IsZeroBatteryDetAmpAchievable (1 / 2) R Δ_a := by
    rw [isZeroBatteryDetAmpAchievable_iff (by norm_num) (by norm_num)]
    refine ⟨4 / 5, ⟨by norm_num, by norm_num⟩, (inZeroBatteryAmpRegion_iff _ _ _ _).mpr ?_⟩
    refine ⟨hR_pos.le, by norm_num, le_rfl, ?_, ?_⟩
    · rw [InformationTheory.realBinaryEntropyBits_half]
      norm_num
    · dsimp only [R, Δ_a]
      rw [zeroBatteryMaxRate_def, InformationTheory.realBinaryEntropyBits_half]
      linarith
  have hdetPeak : IsZeroBatteryDetPeakMaskAchievable 3 (1 / 2) R Δ_a := by
    rw [isZeroBatteryDetPeakMaskAchievable_iff (by norm_num) (by norm_num) (by norm_num)]
    refine ⟨4 / 5, ⟨by norm_num, by norm_num⟩, (inZeroBatteryMaskRegion_iff _ _ _ _).mpr ?_, ?_⟩
    · refine ⟨hR_pos.le, le_rfl, ?_⟩
      rw [zeroBatteryMinMask_def, InformationTheory.realBinaryEntropyBits_half, mul_one]
    · rw [zeroBatteryPeakAoI_def]
      norm_num
  obtain ⟨hR''_pos, hΔ_lt, _, _, hrandPeak, _⟩ := eq18_stochastic_vs_det_peak_pos_rate
  exact ⟨3, 1 / 2, R, Δ_a, R, Δ_a, R'', Δ_m',
    by norm_num, by norm_num, by norm_num, hR_pos, by norm_num, hR_pos, hR''_pos, hΔ_lt,
    hdetAmp, hdetPeak, hrandPeak⟩

end OperationalSynthesisAndEq18

end Papers.arxiv_2202_11682

end
