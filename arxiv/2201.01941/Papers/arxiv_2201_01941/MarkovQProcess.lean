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

public import «Papers».arxiv_2201_01941.ProcessDefs

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Construction, Semigroup Regularity, and Generator of the Markov Q-Process

This module formalizes Section 4 (up to Section 4.1, Theorems 12–13, Eqs. (4.1)–(4.8)) of
Azam A. Imomov's paper *"On conditioned limit structure of the Markov Branching Process without
finite second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».tendsto_remoteExtinctProb_eq_mqpTransitionProb`,
  `Papers.«arxiv-2201.01941».isExplosiveMQP_iff_isCriticalMBP`,
  `Papers.«arxiv-2201.01941».isRestrictiveMQP_iff_not_isCriticalMBP`.
- `Papers.«arxiv-2201.01941».hasSum_mqpIntensity_ge_two`,
  `Papers.«arxiv-2201.01941».mqpIntensity_one_lt_zero`,
  `Papers.«arxiv-2201.01941».tsum_mqpIntensity`,
  `Papers.«arxiv-2201.01941».mqpInfinitesimalPGF_eq`.
- `Papers.«arxiv-2201.01941».hasSum_mqpTransitionProb`,
  `Papers.«arxiv-2201.01941».mqpSinglePGF_eq`, `Papers.«arxiv-2201.01941».mqpPGF_eq`,
  `Papers.«arxiv-2201.01941».mqpTransitionProb_add`,
  `Papers.«arxiv-2201.01941».uniformContinuousOn_mqpTransitionProb`,
  `Papers.«arxiv-2201.01941».theorem12`.
- `Papers.«arxiv-2201.01941».hasDerivWithinAt_mqpTransitionProb_Ici`,
  `Papers.«arxiv-2201.01941».hasDerivWithinAt_mqpTransitionProb_zero`,
  `Papers.«arxiv-2201.01941».tendsto_mqpTransitionProb_atTop_zero`,
  `Papers.«arxiv-2201.01941».deriv_mqpTransitionProb_add`, `Papers.«arxiv-2201.01941».theorem13`,
  `Papers.«arxiv-2201.01941».theorem13_offdiag_formula_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 4 / Section 4.1:
  - Eq. (4.1): `mbpDecayBase_pos_and_le_one`, `mbpDecayBase_eq_one_iff_isCriticalMBP`,
    `isExplosiveMQP_iff_isCriticalMBP`, `isRestrictiveMQP_iff_not_isCriticalMBP`,
    `tendsto_remoteExtinctProb_eq_mqpTransitionProb`.
  - Eqs. (4.2)–(4.3): `mqpIntensity_nonneg_of_ne_one`, `hasSum_mqpIntensity_ge_two`,
    `mqpIntensity_one_lt_zero`, `summable_mqpIntensity`, `tsum_mqpIntensity`,
    `hasSum_mqpReducedInfinitesimalPGF`, `mqpInfinitesimalPGF_eq`, `mqpInfinitesimalPGF_one`.
  - Theorem 12 and Eq. (4.5): `mqpTransitionProb_nonneg`, `mqpTransitionProb_zero_time`,
    `mqpTransitionProb_pos`, `hasSum_mqpTransitionProb`, `summable_mqpTransitionProb`,
    `tsum_mqpTransitionProb`, `mqpTransitionProb_le_one`,
    `isProbabilityMeasure_mqpTransitionMeasure`, `summable_mqpPGF`, `mqpSinglePGF_eq`,
    `mqpPGF_eq`, `mqpTransitionProb_add`, `tendsto_tsum_abs_mqpTransitionProb_sub_ite`,
    `abs_mqpTransitionProb_add_sub_le`, `uniformContinuousOn_mqpTransitionProb`, `theorem12`.
  - Theorem 13 and Eqs. (4.6)–(4.8): `hasDerivWithinAt_mbpTransitionProb_Ici`,
    `hasDerivWithinAt_mqpTransitionProb_Ici`, `differentiableOn_mqpTransitionProb_Ici`,
    `continuousOn_derivWithin_mqpTransitionProb_Ici`, `hasDerivWithinAt_mqpTransitionProb_zero`,
    `mqpQMatrix_diag_lt_zero`, `mqpQMatrix_nonneg_of_ne`, `tendsto_mqpTransitionProb_atTop_zero`,
    `deriv_mqpTransitionProb_add`, `deriv_mqpTransitionProb_eq_tsum_mqpQMatrix_mul`, `theorem13`,
    `theorem13_offdiag_formula_counterexample`.

## Formalization notes

- In Theorem 13, Eq. (4.6), $q_{ij} = \frac{j \lambda_{j - i + 1}}{j - i + 1}$ holds only for
  $j > i$: at $j = i - 1$ ($i \ge 2$), $j - i + 1 = 0$ makes the denominator vanish (with
  $\lambda_0 = 0$), whereas line 1078 of the proof gives $q_{i, i - 1} = (i - 1) q^{-1} a_0 > 0$
  (witnessed on `binaryMBPRates 2 1` at $i = 2, j = 1$ in
  `theorem13_offdiag_formula_counterexample`), and for $j + 1 < i$ the rate is $0$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Decay base classification and remote-extinction limit -/

private lemma log_mbpDecayBase (a : ℕ → ℝ) :
    Real.log (mbpDecayBase a) = mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) := by
  rw [mbpDecayBase_def, Real.log_exp]

private lemma zpow_sub_eq_div_pow {q : ℝ} (hq : 0 < q) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    q ^ ((j : ℤ) - (i : ℤ)) = q ^ (j - 1) / q ^ (i - 1) := by
  rw [show (j : ℤ) - (i : ℤ) = ((j - 1 : ℕ) : ℤ) - ((i - 1 : ℕ) : ℤ) by omega,
    zpow_sub₀ hq.ne', zpow_natCast, zpow_natCast]

private lemma mbpTransitionProb_le_one_all {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i j : ℕ) (t : ℝ) : mbpTransitionProb a i j t ≤ 1 := by
  have : IsProbabilityMeasure (mbpTransitionMeasure a i t) := by
    by_cases ht : 0 ≤ t; · exact isProbabilityMeasure_mbpTransitionMeasure ha i ht
    rw [mbpTransitionMeasure_def, mbpSingleMeasure_of_nonpos a (not_le.mp ht).le]; infer_instance
  rw [mbpTransitionProb_def]; exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ

private lemma summable_mbpTransitionProb_row {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) : Summable (fun j : ℕ ↦ mbpTransitionProb a i j t) := by
  have := isProbabilityMeasure_mbpTransitionMeasure ha i ht
  simpa [mbpTransitionProb_def] using
    (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) (t := 1) (by norm_num)).summable

private lemma abs_tsum_mul_sub_le {p v : ℕ → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : HasSum p 1)
    (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) (i : ℕ) :
    |(∑' k : ℕ, p k * v k) - v i| ≤ 1 - p i := by
  have hpv := Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp0 k) (hv0 k))
    (fun k ↦ mul_le_of_le_one_right (hp0 k) (hv1 k)) hp1.summable
  have hdiff := hpv.hasSum.sub (hp1.mul_right (v i)); simp_rw [← mul_sub, one_mul] at hdiff
  have hoff := hp1.sub (hasSum_ite_eq i (p i))
  have hterm : ∀ k, ‖p k * (v k - v i)‖ ≤ p k - if k = i then p i else 0 := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp0 k)]
    by_cases hki : k = i; · subst hki; simp
    simpa [hki] using mul_le_of_le_one_right (hp0 k)
      (abs_le.mpr ⟨by linarith [hv0 k, hv1 i], by linarith [hv1 k, hv0 i]⟩)
  have hnorm := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hoff.summable
  rw [← hdiff.tsum_eq, ← hoff.tsum_eq, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hnorm).trans (hnorm.tsum_le_tsum hterm hoff.summable)

private lemma uniformContinuousOn_Ici_of_add_sub_le {f g : ℝ → ℝ} (hg0 : g 0 = 0)
    (hgc : ContinuousWithinAt g (Ici 0) 0)
    (hstep : ∀ t ≥ 0, ∀ ε ≥ 0, |f (t + ε) - f t| ≤ g ε) : UniformContinuousOn f (Ici 0) := by
  rw [Metric.uniformContinuousOn_iff]; intro η hη
  rw [ContinuousWithinAt, hg0, Metric.tendsto_nhdsWithin_nhds] at hgc
  obtain ⟨δ, hδ, hb⟩ := hgc η hη; refine ⟨δ, hδ, fun x hx y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  wlog hle : x ≤ y generalizing x y
  · rw [abs_sub_comm] at hxy ⊢; exact this y hy x hx hxy (le_of_not_ge hle)
  have hε0 : 0 ≤ y - x := sub_nonneg.mpr hle
  have hs := hstep x hx (y - x) hε0; rw [add_sub_cancel] at hs
  have hd := hb hε0 (by rw [Real.dist_eq, sub_zero]; rwa [abs_sub_comm] at hxy)
  rw [Real.dist_eq, sub_zero] at hd; rw [abs_sub_comm]
  exact hs.trans_lt ((le_abs_self _).trans_lt hd)

/-- Under `HasFiniteBranchingMean a`, the decay base satisfies $0 < \beta \le 1$. -/
theorem mbpDecayBase_pos_and_le_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    0 < mbpDecayBase a ∧ mbpDecayBase a ≤ 1 := ⟨mbpDecayBase_pos a, mbpDecayBase_le_one ha⟩

/-- Under `HasFiniteBranchingMean a`, $\beta = 1$ holds if and only if the MBP is critical. -/
theorem mbpDecayBase_eq_one_iff_isCriticalMBP {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mbpDecayBase a = 1 ↔ IsCriticalMBP a := by
  rw [mbpDecayBase_eq_one_iff ha, isCriticalMBP_iff]; exact ⟨fun h ↦ ⟨ha, h⟩, And.right⟩

/-- Under `HasFiniteBranchingMean a`, the MQP is explosive iff the MBP is critical. -/
theorem isExplosiveMQP_iff_isCriticalMBP {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    IsExplosiveMQP a ↔ IsCriticalMBP a := by
  rw [isExplosiveMQP_iff, mbpDecayBase_eq_one_iff_isCriticalMBP ha]

/-- Under `HasFiniteBranchingMean a`, the MQP is restrictive iff the MBP is non-critical. -/
theorem isRestrictiveMQP_iff_not_isCriticalMBP {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    IsRestrictiveMQP a ↔ ¬ IsCriticalMBP a := by
  rw [isRestrictiveMQP_iff, mbpDecayBase_lt_one_iff ha, isCriticalMBP_iff]; tauto

private lemma sub_pow_eq_sub_mul_geom_sum (q x : ℝ) (m : ℕ) :
    q ^ m - x ^ m = (q - x) * ∑ r ∈ Finset.range m, q ^ r * x ^ (m - 1 - r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : ∑ r ∈ Finset.range (m + 1), q ^ r * x ^ (m - r) =
        x * (∑ r ∈ Finset.range m, q ^ r * x ^ (m - 1 - r)) + q ^ m := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
      refine congrArg (· + q ^ m) (Finset.sum_congr rfl fun r hr ↦ ?_)
      rw [Finset.mem_range] at hr; rw [show m - r = (m - 1 - r) + 1 by omega, pow_succ]; ring
    simp only [Nat.add_sub_cancel]
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (q - x) x, mul_assoc, ← ih]; ring

private lemma tendsto_geom_sum_pow {ι : Type*} {l : Filter ι} {f : ι → ℝ} (q : ℝ) (m : ℕ)
    (hf : Tendsto f l (𝓝 q)) :
    Tendsto (fun τ ↦ ∑ r ∈ Finset.range m, q ^ r * f τ ^ (m - 1 - r))
      l (𝓝 ((m : ℝ) * q ^ (m - 1))) := by
  have hlim := ((by fun_prop : Continuous fun x : ℝ ↦
    ∑ r ∈ Finset.range m, q ^ r * x ^ (m - 1 - r)).tendsto q).comp hf
  have hcongr : ∑ r ∈ Finset.range m, q ^ r * q ^ (m - 1 - r) =
      ∑ _r ∈ Finset.range m, q ^ (m - 1) := Finset.sum_congr rfl fun r hr ↦ by
    rw [Finset.mem_range] at hr; rw [← pow_add, show r + (m - 1 - r) = m - 1 by omega]
  rwa [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlim

private lemma mbpTransitionProb_zero_right_eq_pow {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (m : ℕ) {u : ℝ} (hu : 0 ≤ u) : mbpTransitionProb a m 0 u = (mbpPGF a u 0) ^ m := by
  have h := tsum_mbpTransitionProb_mul_pow ha m hu (s := 0) (by norm_num)
  rw [tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])] at h; simpa using h

/-- Remote-extinction conditioning limit $\lim_{\tau \to +\infty}
\frac{P_{ij}(t)(q^j - P_{j0}(\tau))}{q^i - P_{i0}(t + \tau)} = \mathcal{Q}_{ij}(t)$. -/
theorem tendsto_remoteExtinctProb_eq_mqpTransitionProb {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun τ : ℝ ↦
      mbpTransitionProb a i j t * (mbpExtinctionProb a ^ j - mbpTransitionProb a j 0 τ) /
        (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 (t + τ)))
      atTop (𝓝 (mqpTransitionProb a i j t)) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hβ0 : 0 < mbpDecayBase a ^ t := Real.rpow_pos_of_pos (mbpDecayBase_pos a) t
  have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  let u : ℝ → ℝ := fun τ ↦ mbpPGF a τ 0
  have hu_tendsto : Tendsto u atTop (𝓝 q) := tendsto_mbpPGF_atTop ha le_rfl zero_lt_one
  have hut_tendsto : Tendsto (fun τ : ℝ ↦ mbpPGF a (t + τ) 0) atTop (𝓝 q) :=
    hu_tendsto.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have hu_within : Tendsto u atTop (𝓝[Icc 0 q \ {q}] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_tendsto <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
      have hlt : u τ < q := mbpPGF_lt_extinctionProb ha hτ le_rfl hq0
      exact ⟨⟨mbpPGF_nonneg har τ ⟨le_rfl, zero_le_one⟩, hlt.le⟩, hlt.ne⟩
  have hslope : Tendsto (fun τ ↦ slope (mbpPGF a t) q (u τ)) atTop (𝓝 (mbpDecayBase a ^ t)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp
      (hasDerivWithinAt_mbpPGF_right_extinctionProb ha ht)).comp hu_within
  have hqi : mbpExtinctionProb a ^ (i - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hcomb := ((tendsto_const_nhds (x := mbpTransitionProb a i j t)).mul
    (tendsto_geom_sum_pow q j hu_tendsto)).div
    (hslope.mul (tendsto_geom_sum_pow q i hut_tendsto))
    (mul_ne_zero hβ0.ne' (mul_ne_zero hi_pos.ne' hqi))
  have hval : mbpTransitionProb a i j t * ((j : ℝ) * q ^ (j - 1)) /
      (mbpDecayBase a ^ t * ((i : ℝ) * q ^ (i - 1))) = mqpTransitionProb a i j t := by
    rw [mqpTransitionProb_of_pos a hi hj t, zpow_sub_eq_div_pow hq0 hi hj]
    dsimp only [q]; field_simp [hqi, hi_pos.ne', hβ0.ne']
  rw [← hval]; refine hcomb.congr' ?_; filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  have hqu_ne : q - u τ ≠ 0 := sub_ne_zero.mpr (mbpPGF_lt_extinctionProb ha hτ le_rfl hq0).ne'
  have hslope_eq : slope (mbpPGF a t) q (u τ) = (q - mbpPGF a (t + τ) 0) / (q - u τ) := by
    rw [slope_def_field]; dsimp only [q]
    rw [mbpPGF_mbpExtinctionProb ha ht, ← mbpPGF_add ha ht hτ ⟨by norm_num, zero_le_one⟩,
      show u τ - mbpExtinctionProb a = -(mbpExtinctionProb a - u τ) by ring,
      show mbpPGF a (t + τ) 0 - mbpExtinctionProb a =
        -(mbpExtinctionProb a - mbpPGF a (t + τ) 0) by ring, neg_div_neg_eq]
  dsimp only [Pi.div_apply]; rw [mbpTransitionProb_zero_right_eq_pow ha j hτ,
    mbpTransitionProb_zero_right_eq_pow ha i (add_nonneg ht hτ),
    sub_pow_eq_sub_mul_geom_sum q (u τ) j, sub_pow_eq_sub_mul_geom_sum q (mbpPGF a (t + τ) 0) i,
    hslope_eq]; field_simp [hqu_ne]

/-! ### 2. Evolution intensities and infinitesimal generating functions -/

/-- Off-diagonal evolution intensities of the MQP satisfy $\lambda_j \ge 0$ for $j \ne 1$. -/
theorem mqpIntensity_nonneg_of_ne_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {j : ℕ}
    (hj : j ≠ 1) : 0 ≤ mqpIntensity a j := by
  have har := ha.isMarkovBranchingRates; rcases eq_or_ne j 0 with rfl | hj0; · simp
  rw [mqpIntensity_of_ge_two a (by omega)]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (pow_nonneg (mbpExtinctionProb_pos har).le _))
    (har.nonneg_of_ne_one hj)

/-- Conservation identity $\sum_{j \ge 2} \lambda_j = -\lambda_1$ for the MQP intensities. -/
theorem hasSum_mqpIntensity_ge_two {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    HasSum (fun j : ℕ ↦ if j < 2 then 0 else mqpIntensity a j) (-mqpIntensity a 1) := by
  have har := ha.isMarkovBranchingRates
  have hq_abs : |mbpExtinctionProb a| ≤ 1 :=
    abs_le.mpr ⟨by linarith [mbpExtinctionProb_pos har], mbpExtinctionProb_le_one har⟩
  have hderiv : HasSum (fun j : ℕ ↦ (j : ℝ) * a j * mbpExtinctionProb a ^ (j - 1))
      (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)) := by
    rw [mbpInfinitesimalPGFDeriv_apply]
    exact (summable_mbpInfinitesimalPGFDeriv ha hq_abs).hasSum
  have hsub := hderiv.sub (hasSum_ite_eq (1 : ℕ) (a 1))
  rw [show mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) - a 1 = -mqpIntensity a 1 by
    rw [mqpIntensity_one, log_mbpDecayBase]; ring] at hsub
  refine hsub.congr_fun fun j ↦ ?_; rcases j with _ | _ | m; · simp
  · simp
  · simp only [show ¬ m + 2 < 2 by omega, show m + 2 ≠ 1 by omega, ↓reduceIte, sub_zero,
      mqpIntensity_of_ge_two a (by omega : 2 ≤ m + 2)]; ring

/-- Strict negativity $\lambda_1 = a_1 - \ln \beta < 0$ of the diagonal MQP intensity. -/
theorem mqpIntensity_one_lt_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mqpIntensity a 1 < 0 := by
  have har := ha.isMarkovBranchingRates; have hq0 := mbpExtinctionProb_pos har
  have hlt := strictMonoOn_mbpInfinitesimalPGFDeriv_Icc ha ⟨le_rfl, zero_le_one⟩
    ⟨hq0.le, mbpExtinctionProb_le_one har⟩ hq0
  rw [mbpInfinitesimalPGFDeriv_zero] at hlt; rw [mqpIntensity_one, log_mbpDecayBase]; linarith

private lemma hasSum_mqpIntensity_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    HasSum (mqpIntensity a) 0 := by
  have h := (hasSum_ite_eq (1 : ℕ) (mqpIntensity a 1)).add (hasSum_mqpIntensity_ge_two ha)
  rw [add_neg_cancel] at h; refine h.congr_fun fun j ↦ ?_; rcases j with _ | _ | m; · simp
  · simp
  · simp [show ¬ m + 2 < 2 by omega]

/-- Summability of the MQP evolution intensity sequence `mqpIntensity a`. -/
theorem summable_mqpIntensity {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    Summable (mqpIntensity a) := (hasSum_mqpIntensity_zero ha).summable

/-- Total sum $\sum_{j = 0}^\infty \lambda_j = 0$ of the MQP evolution intensities. -/
theorem tsum_mqpIntensity {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    ∑' j : ℕ, mqpIntensity a j = 0 := (hasSum_mqpIntensity_zero ha).tsum_eq

/-- Power-series identity $h(s) = \sum_{j = 1}^\infty \lambda_j s^{j - 1}$ on $[-1, 1]$. -/
theorem hasSum_mqpReducedInfinitesimalPGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    HasSum (fun j : ℕ ↦ mqpIntensity a j * s ^ (j - 1)) (mqpReducedInfinitesimalPGF a s) := by
  have har := ha.isMarkovBranchingRates
  have hqs_abs : |mbpExtinctionProb a * s| ≤ 1 := by
    rw [abs_mul, abs_of_pos (mbpExtinctionProb_pos har)]
    exact (mul_le_of_le_one_left (abs_nonneg s) (mbpExtinctionProb_le_one har)).trans
      (abs_le.mpr hs)
  have hderiv : HasSum (fun j : ℕ ↦ (j : ℝ) * a j * (mbpExtinctionProb a * s) ^ (j - 1))
      (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s)) := by
    rw [mbpInfinitesimalPGFDeriv_apply]
    exact (summable_mbpInfinitesimalPGFDeriv ha hqs_abs).hasSum
  have hcomb := (hasSum_ite_eq (1 : ℕ) (mqpIntensity a 1)).add
    (hderiv.sub (hasSum_ite_eq (1 : ℕ) (a 1)))
  rw [show mqpIntensity a 1 + (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s) - a 1) =
      mqpReducedInfinitesimalPGF a s by
    rw [mqpIntensity_one, log_mbpDecayBase, mqpReducedInfinitesimalPGF_def]; ring] at hcomb
  refine hcomb.congr_fun fun j ↦ ?_; rcases j with _ | _ | m; · simp
  · simp
  · simp only [show m + 2 ≠ 1 by omega, ↓reduceIte, zero_add, sub_zero,
      mqpIntensity_of_ge_two a (by omega : 2 ≤ m + 2)]
    rw [show m + 2 - 1 = m + 1 by omega, mul_pow]; ring

/-- Closed-form representation $g(s) = s (f'(qs) - f'(q)) = s h(s)$ on $[-1, 1]$. -/
theorem mqpInfinitesimalPGF_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    mqpInfinitesimalPGF a s =
      s * (mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a * s) -
        mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)) ∧
      mqpInfinitesimalPGF a s = s * mqpReducedInfinitesimalPGF a s := by
  have hmul : HasSum (fun j : ℕ ↦ mqpIntensity a j * s ^ j)
      (mqpReducedInfinitesimalPGF a s * s) :=
    ((hasSum_mqpReducedInfinitesimalPGF ha hs).mul_right s).congr_fun fun j ↦ by
      rcases j with _ | m; · simp
      rw [Nat.add_sub_cancel, pow_succ]; ring
  have heq : mqpInfinitesimalPGF a s = s * mqpReducedInfinitesimalPGF a s := by
    rw [mqpInfinitesimalPGF_def, hmul.tsum_eq, mul_comm]
  exact ⟨by rwa [mqpReducedInfinitesimalPGF_def] at heq, heq⟩

/-- Infinitesimal normalization $g(1) = 0$ of `mqpInfinitesimalPGF`. -/
theorem mqpInfinitesimalPGF_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    mqpInfinitesimalPGF a 1 = 0 := by
  rw [(mqpInfinitesimalPGF_eq ha ⟨by norm_num, le_rfl⟩).2, mqpReducedInfinitesimalPGF_one,
    mul_zero]

/-! ### 3. Honesty, generating functions, semigroup regularity, and Theorem 12 -/

/-- Nonnegativity $\mathcal{Q}_{ij}(t) \ge 0$ of the MQP transition probabilities. -/
theorem mqpTransitionProb_nonneg {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i j : ℕ)
    (t : ℝ) : 0 ≤ mqpTransitionProb a i j t := by
  rw [mqpTransitionProb_def]; split_ifs; · exact le_rfl
  exact mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg j)
    (zpow_nonneg (mbpExtinctionProb_pos ha.isMarkovBranchingRates).le _))
    (mul_nonneg (Nat.cast_nonneg i) (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).le))
    (mbpTransitionProb_nonneg a i j t)

/-- Initial condition $\mathcal{Q}_{ij}(0) = \delta_{ij}$ for $i \ge 1$. -/
theorem mqpTransitionProb_zero_time (a : ℕ → ℝ) {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    mqpTransitionProb a i j 0 = if i = j then 1 else 0 := by
  rcases eq_or_ne j 0 with rfl | hj0; · simp [show i ≠ 0 by omega]
  rw [mqpTransitionProb_of_pos a hi (by omega) 0, mbpTransitionProb_zero_time]
  split_ifs with hij
  · subst hij; simp [show (i : ℝ) ≠ 0 by exact_mod_cast (by omega : i ≠ 0)]
  · simp

/-- Strict positivity $\mathcal{Q}_{ij}(t) > 0$ for $i, j \ge 1$ and $t > 0$. -/
theorem mqpTransitionProb_pos {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {t : ℝ} (ht : 0 < t) : 0 < mqpTransitionProb a i j t := by
  rw [mqpTransitionProb_of_pos a hi hj t]
  exact mul_pos (div_pos (mul_pos (by exact_mod_cast hj)
    (zpow_pos (mbpExtinctionProb_pos ha.isMarkovBranchingRates) _))
    (mul_pos (by exact_mod_cast hi) (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t)))
    (mbpTransitionProb_pos ha hi j ht)

private lemma hasSum_mul_pow_mbpTransitionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun j : ℕ ↦ (j : ℝ) * mbpExtinctionProb a ^ (j - 1) * mbpTransitionProb a i j t)
      ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpDecayBase a ^ t) := by
  have har := ha.isMarkovBranchingRates
  have := isFiniteMeasure_mbpTransitionMeasure har i t
  let q : ℝ := mbpExtinctionProb a
  have hq0 : 0 < q := mbpExtinctionProb_pos har
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  let u : ℕ → ℝ := fun n ↦ q * (1 - ((n : ℝ) + 1)⁻¹)
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg hq0.le (sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
  have hu_lt : ∀ n, u n < q := fun n ↦ mul_lt_of_lt_one_right hq0 (sub_lt_self 1 (by positivity))
  have hu_mono : Monotone u := fun _ _ hnm ↦ mul_le_mul_of_nonneg_left (sub_le_sub_left
    (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)) 1) hq0.le
  have hu_lim : Tendsto u atTop (𝓝 q) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa using (tendsto_const_nhds (x := q)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  let g : ℕ → ℕ → ℝ := fun n j ↦
    mbpTransitionProb a i j t * ∑ r ∈ Finset.range j, q ^ r * (u n) ^ (j - 1 - r)
  have hg_nn : ∀ n j, 0 ≤ g n j := fun n j ↦ mul_nonneg (mbpTransitionProb_nonneg a i j t)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hq0.le _) (pow_nonneg (hu_nn n) _))
  have hg_mono : ∀ j, Monotone (fun n ↦ g n j) := fun j _ _ hnm ↦
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hu_nn _) (hu_mono hnm) _) (pow_nonneg hq0.le _))
      (mbpTransitionProb_nonneg a i j t)
  let f : ℕ → ℝ := fun j ↦ (j : ℝ) * q ^ (j - 1) * mbpTransitionProb a i j t
  have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg j)
    (pow_nonneg hq0.le _)) (mbpTransitionProb_nonneg a i j t)
  have hg_iSup : ∀ j, (⨆ n : ℕ, ENNReal.ofReal (g n j)) = ENNReal.ofReal (f j) := fun j ↦
    tendsto_nhds_unique
      (tendsto_atTop_iSup fun _ _ hnm ↦ ENNReal.ofReal_le_ofReal (hg_mono j hnm))
      ((ENNReal.continuous_ofReal.tendsto _).comp (by
        simpa only [g, f, mul_comm (mbpTransitionProb a i j t)] using
          (tendsto_const_nhds (x := mbpTransitionProb a i j t)).mul
            (tendsto_geom_sum_pow q j hu_lim)))
  have hg_sum : ∀ n, HasSum (g n) ((q ^ i - (mbpPGF a t (u n)) ^ i) / (q - u n)) := fun n ↦ by
    have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
    have hu_abs : |u n| ≤ 1 := abs_le.mpr ⟨by linarith [hu_nn n], (hu_lt n).le.trans hq1⟩
    have hsq := TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) hq_abs
    rw [pgf_mbpTransitionMeasure ha i ht hq_abs, mbpPGF_mbpExtinctionProb ha ht] at hsq
    have hsu := TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) hu_abs
    rw [pgf_mbpTransitionMeasure ha i ht hu_abs] at hsu
    simp_rw [← mbpTransitionProb_def] at hsq hsu
    refine ((hsq.sub hsu).div_const (q - u n)).congr_fun fun j ↦ ?_; dsimp only [g]
    rw [← mul_sub, sub_pow_eq_sub_mul_geom_sum q (u n) j, ← mul_assoc,
      mul_comm (mbpTransitionProb a i j t) (q - u n), mul_assoc,
      mul_div_cancel_left₀ _ (sub_ne_zero.mpr (hu_lt n).ne')]
  have hd_lim : Tendsto (fun n ↦ ∑' j : ℕ, ENNReal.ofReal (g n j)) atTop
      (𝓝 (ENNReal.ofReal ((i : ℝ) * q ^ (i - 1) * mbpDecayBase a ^ t))) := by
    have hpow_deriv : HasDerivWithinAt (fun x ↦ (mbpPGF a t x) ^ i)
        ((i : ℝ) * q ^ (i - 1) * mbpDecayBase a ^ t) (Icc 0 q) q := by
      have hp := (hasDerivWithinAt_mbpPGF_right_extinctionProb ha ht).pow i
      rwa [mbpPGF_mbpExtinctionProb ha ht] at hp
    have hsl := (hasDerivWithinAt_iff_tendsto_slope.mp hpow_deriv).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
        (Filter.Eventually.of_forall fun n ↦ ⟨⟨hu_nn n, (hu_lt n).le⟩, (hu_lt n).ne⟩))
    refine ((ENNReal.continuous_ofReal.tendsto _).comp hsl).congr fun n ↦ ?_
    dsimp only [Function.comp_apply]; rw [slope_def_field]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hg_nn n) (hg_sum n).summable, (hg_sum n).tsum_eq]
    dsimp only [q]; rw [mbpPGF_mbpExtinctionProb ha ht,
      show u n - mbpExtinctionProb a = -(mbpExtinctionProb a - u n) by ring,
      show (mbpPGF a t (u n)) ^ i - mbpExtinctionProb a ^ i =
        -(mbpExtinctionProb a ^ i - (mbpPGF a t (u n)) ^ i) by ring, neg_div_neg_eq]
  have htsum_enn : (∑' j : ℕ, ENNReal.ofReal (f j)) =
      ENNReal.ofReal ((i : ℝ) * q ^ (i - 1) * mbpDecayBase a ^ t) := by
    simp_rw [← hg_iSup, ← MeasureTheory.lintegral_count]
    rw [MeasureTheory.lintegral_iSup (fun _ ↦ measurable_of_countable _)
      (fun _ _ hnm j ↦ ENNReal.ofReal_le_ofReal (hg_mono j hnm))]
    simp_rw [MeasureTheory.lintegral_count]
    exact tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ hnm ↦
      tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal (hg_mono j hnm)) hd_lim
  have hsumm_f : Summable f := (NNReal.summable_coe.mpr
    (ENNReal.tsum_coe_ne_top_iff_summable.mp (htsum_enn ▸ ENNReal.ofReal_ne_top))).congr
    fun j ↦ Real.coe_toNNReal (f j) (hf_nn j)
  rw [← ENNReal.ofReal_tsum_of_nonneg hf_nn hsumm_f] at htsum_enn
  have htr := congrArg ENNReal.toReal htsum_enn
  rw [ENNReal.toReal_ofReal (tsum_nonneg hf_nn), ENNReal.toReal_ofReal (mul_nonneg
    (mul_nonneg (Nat.cast_nonneg i) (pow_nonneg hq0.le _))
    (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).le)] at htr
  exact htr ▸ hsumm_f.hasSum

/-- Honesty of the MQP transition matrix: $\sum_{j = 0}^\infty \mathcal{Q}_{ij}(t) = 1$ for
$i \ge 1$ and $t \ge 0$. -/
theorem hasSum_mqpTransitionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) : HasSum (fun j : ℕ ↦ mqpTransitionProb a i j t) 1 := by
  have hq0 := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  have hβ0 := Real.rpow_pos_of_pos (mbpDecayBase_pos a) t
  have hi0 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
  have hqi : mbpExtinctionProb a ^ (i - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
  let C : ℝ := (i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpDecayBase a ^ t
  have hdiv := (hasSum_mul_pow_mbpTransitionProb ha i ht).div_const C
  rw [div_self (mul_ne_zero (mul_ne_zero hi0.ne' hqi) hβ0.ne')] at hdiv
  refine hdiv.congr_fun fun j ↦ ?_; rcases eq_or_ne j 0 with rfl | hj0; · simp
  have hj1 : 1 ≤ j := by omega
  rw [mqpTransitionProb_of_pos a hi hj1 t, zpow_sub_eq_div_pow hq0 hi hj1]
  dsimp only [C]; field_simp [hqi, hi0.ne', hβ0.ne']

/-- Summability of $j \mapsto \mathcal{Q}_{ij}(t)$ for $i \ge 1$ and $t \ge 0$. -/
theorem summable_mqpTransitionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun j : ℕ ↦ mqpTransitionProb a i j t) :=
  (hasSum_mqpTransitionProb ha hi ht).summable

/-- Row-sum normalization $\sum_{j = 0}^\infty \mathcal{Q}_{ij}(t) = 1$ for $i \ge 1, t \ge 0$. -/
theorem tsum_mqpTransitionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    ∑' j : ℕ, mqpTransitionProb a i j t = 1 := (hasSum_mqpTransitionProb ha hi ht).tsum_eq

/-- Probability upper bound $\mathcal{Q}_{ij}(t) \le 1$ for $i \ge 1$ and $t \ge 0$. -/
theorem mqpTransitionProb_le_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) : mqpTransitionProb a i j t ≤ 1 :=
  tsum_mqpTransitionProb ha hi ht ▸ (summable_mqpTransitionProb ha hi ht).le_tsum j
    fun k _ ↦ mqpTransitionProb_nonneg ha i k t

/-- For $i \ge 1$ and $t \ge 0$, `mqpTransitionMeasure a i t` is a probability measure. -/
theorem isProbabilityMeasure_mqpTransitionMeasure {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    IsProbabilityMeasure (mqpTransitionMeasure a i t) := ⟨by
  rw [mqpTransitionMeasure_def, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg (mqpTransitionProb_nonneg ha i · t)
      (summable_mqpTransitionProb ha hi ht), tsum_mqpTransitionProb ha hi ht,
    ENNReal.ofReal_one]⟩

/-- Summability of $\sum_{j = 0}^\infty \mathcal{Q}_{ij}(t) s^j$ for $i \ge 1$, $t \ge 0$, and
$|s| \le 1$. -/
theorem summable_mqpPGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i)
    {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    Summable (fun j : ℕ ↦ mqpTransitionProb a i j t * s ^ j) := by
  refine Summable.of_norm_bounded (summable_mqpTransitionProb ha hi ht) fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mqpTransitionProb_nonneg ha i j t), abs_pow]
  exact mul_le_of_le_one_right (mqpTransitionProb_nonneg ha i j t) (pow_le_one₀ (abs_nonneg s) hs)

private lemma hasDerivAt_mbpPGF_pow_eq_tsum {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t x : ℝ} (ht : 0 ≤ t) (hx : |x| < 1) :
    HasDerivAt (fun z : ℝ ↦ (mbpPGF a t z) ^ i)
      (∑' j : ℕ, (j : ℝ) * mbpTransitionProb a i j t * x ^ (j - 1)) x ∧
    Summable (fun j : ℕ ↦ (j : ℝ) * mbpTransitionProb a i j t * x ^ (j - 1)) := by
  let r : ℝ := (|x| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; dsimp only [r]; linarith
  have hmem : x ∈ Ioo (-r) r := abs_lt.mp (by dsimp only [r]; linarith)
  have hu := (summable_pow_mul_geometric_of_norm_lt_one 1 hr1).mul_left r⁻¹
  have hbound : ∀ (j : ℕ) (y : ℝ), y ∈ Ioo (-r) r →
      ‖(j : ℝ) * mbpTransitionProb a i j t * y ^ (j - 1)‖ ≤ r⁻¹ * ((j : ℝ) ^ 1 * r ^ j) :=
    fun j y hy ↦ by
      rcases j with _ | m; · simp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (mbpTransitionProb_nonneg a i (m + 1) t), abs_pow, Nat.add_sub_cancel,
        pow_one]
      have hpow : |y| ^ m ≤ r⁻¹ * r ^ (m + 1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
        exact pow_le_pow_left₀ (abs_nonneg y) (abs_lt.mpr hy).le m
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (mbpTransitionProb_le_one_all ha i (m + 1) t)
        (Nat.cast_nonneg _)) hpow (pow_nonneg (abs_nonneg y) m) (by positivity)).trans_eq
        (by ring)
  have hsumm_fx : Summable (fun j : ℕ ↦ mbpTransitionProb a i j t * x ^ j) := by
    have := isFiniteMeasure_mbpTransitionMeasure ha.isMarkovBranchingRates i t
    simpa [mbpTransitionProb_def] using
      (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) hx.le).summable
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun j y _ ↦
      ((hasDerivAt_pow j y).const_mul (mbpTransitionProb a i j t)).congr_deriv (by ring))
    hbound hmem hsumm_fx hmem
  have hev : (fun z : ℝ ↦ ∑' j : ℕ, mbpTransitionProb a i j t * z ^ j) =ᶠ[𝓝 x]
      fun z : ℝ ↦ (mbpPGF a t z) ^ i := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hx)] with z hz
    exact tsum_mbpTransitionProb_mul_pow ha i ht (abs_lt.mpr hz).le
  exact ⟨hd_tsum.congr_of_eventuallyEq hev.symm, Summable.of_norm_bounded hu (hbound · x hmem)⟩

/-- Spatial-derivative formula $G(t; s) = \frac{s}{\beta^t} \partial_x F(t; qs)$ on $[0, 1)$. -/
theorem mqpSinglePGF_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ} (ht : 0 ≤ t)
    (hs : s ∈ Ico (0 : ℝ) 1) :
    mqpSinglePGF a t s =
      s / mbpDecayBase a ^ t * deriv (mbpPGF a t) (mbpExtinctionProb a * s) := by
  have har := ha.isMarkovBranchingRates; have hq0 := mbpExtinctionProb_pos har
  have hqs_lt : |mbpExtinctionProb a * s| < 1 := by
    rw [abs_of_nonneg (mul_nonneg hq0.le hs.1)]
    exact (mul_lt_of_lt_one_right hq0 hs.2).trans_le (mbpExtinctionProb_le_one har)
  obtain ⟨hd1, hsumm1⟩ := hasDerivAt_mbpPGF_pow_eq_tsum ha 1 ht hqs_lt; simp only [pow_one] at hd1
  rw [mqpSinglePGF_def, mqpPGF_def, hd1.deriv,
    ← (hsumm1.hasSum.mul_left (s / mbpDecayBase a ^ t)).tsum_eq]
  refine tsum_congr fun j ↦ ?_; rcases j with _ | m; · simp
  rw [mqpTransitionProb_of_pos a le_rfl (by omega : 1 ≤ m + 1) t,
    zpow_sub_eq_div_pow hq0 le_rfl (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, Nat.sub_self,
    pow_zero, div_one, mul_pow, pow_succ]
  have hβ0 : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
  norm_num; field_simp [hβ0]

/-- Generating-function factorization $G_i(t; s) = \widehat{F}(t; s)^{i - 1} G(t; s)$ on
$[0, 1]$. -/
theorem mqpPGF_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i) {t s : ℝ}
    (ht : 0 ≤ t) (hs : s ∈ Icc (0 : ℝ) 1) :
    mqpPGF a i t s = (mbpScaledPGF a t s) ^ (i - 1) * mqpSinglePGF a t s := by
  rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
  · have hone : ∀ k ≥ 1, mqpPGF a k t 1 = 1 := fun k hk ↦ by
      rw [mqpPGF_def]; simpa using tsum_mqpTransitionProb ha hk ht
    rw [hone i hi, mbpScaledPGF_one ha ht, mqpSinglePGF_def, hone 1 le_rfl, one_pow, mul_one]
  · have har := ha.isMarkovBranchingRates; have hq0 := mbpExtinctionProb_pos har
    have hi0 : (0 : ℝ) < (i : ℝ) := by exact_mod_cast hi
    have hβ0 : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
    have hqi : mbpExtinctionProb a ^ (i - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqs_lt : |mbpExtinctionProb a * s| < 1 := by
      rw [abs_of_nonneg (mul_nonneg hq0.le hs.1)]
      exact (mul_lt_of_lt_one_right hq0 hs_lt).trans_le (mbpExtinctionProb_le_one har)
    obtain ⟨hd1, _⟩ := hasDerivAt_mbpPGF_pow_eq_tsum ha 1 ht hqs_lt; simp only [pow_one] at hd1
    obtain ⟨hdi, hsumm_i⟩ := hasDerivAt_mbpPGF_pow_eq_tsum ha i ht hqs_lt
    have hchain := (hd1.differentiableAt.hasDerivAt.pow i).unique hdi
    have hmul : HasSum (fun j : ℕ ↦ mqpTransitionProb a i j t * s ^ j)
        (s / ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpDecayBase a ^ t) *
          ∑' j : ℕ, (j : ℝ) * mbpTransitionProb a i j t * (mbpExtinctionProb a * s) ^ (j - 1)) :=
      (hsumm_i.hasSum.mul_left
        (s / ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpDecayBase a ^ t))).congr_fun fun j ↦ by
        rcases j with _ | m; · simp
        rw [mqpTransitionProb_of_pos a hi (by omega : 1 ≤ m + 1) t,
          zpow_sub_eq_div_pow hq0 hi (by omega : 1 ≤ m + 1), Nat.add_sub_cancel, mul_pow,
          pow_succ]
        field_simp [hqi, hi0.ne', hβ0]
    rw [mqpPGF_def, hmul.tsum_eq, ← hchain, mbpScaledPGF_apply,
      mqpSinglePGF_eq ha ht ⟨hs.1, hs_lt⟩, div_pow]; field_simp [hqi, hi0.ne', hβ0]

/-- Chapman–Kolmogorov equation $\mathcal{Q}_{ij}(t + \tau) = \sum_k \mathcal{Q}_{ik}(t)
\mathcal{Q}_{kj}(\tau)$ for $i, j \ge 1$ and $t, \tau \ge 0$. -/
theorem mqpTransitionProb_add {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    mqpTransitionProb a i j (t + τ) =
      ∑' k : ℕ, mqpTransitionProb a i k t * mqpTransitionProb a k j τ := by
  have hq0 := mbpExtinctionProb_pos ha.isMarkovBranchingRates
  have hβ_pos := mbpDecayBase_pos a
  have hβt : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos hβ_pos t).ne'
  have hβτ : mbpDecayBase a ^ τ ≠ 0 := (Real.rpow_pos_of_pos hβ_pos τ).ne'
  have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hck := mbpTransitionProb_eq_tsum_mul ha i j ht (le_add_of_nonneg_right hτ)
  rw [add_sub_cancel_left] at hck
  rw [mqpTransitionProb_of_pos a hi hj (t + τ), hck, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [mbpTransitionProb_zero_left]; simp [show j ≠ 0 by omega]
  have hk1 : 1 ≤ k := by omega
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
  rw [mqpTransitionProb_of_pos a hi hk1 t, mqpTransitionProb_of_pos a hk1 hj τ,
    Real.rpow_add hβ_pos t τ, show mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) =
      mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) * mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) by
      rw [← zpow_add₀ hq0.ne']; congr 1; ring]; field_simp [hi0, hk_ne, hβt, hβτ]

private lemma continuousWithinAt_mqpTransitionProb_diag_zero {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {i : ℕ} (hi : 1 ≤ i) :
    ContinuousWithinAt (mqpTransitionProb a i i) (Ici 0) 0 := by
  have har := ha.isMarkovBranchingRates
  rw [ContinuousWithinAt, mqpTransitionProb_zero_time a hi i]; simp only [↓reduceIte]
  have hf_lim : Tendsto (fun ε : ℝ ↦ (Real.exp (a 1 * ε)) ^ i) (𝓝[≥] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using
      (by fun_prop : Continuous fun ε : ℝ ↦ (Real.exp (a 1 * ε)) ^ i).continuousWithinAt
        (s := Ici (0 : ℝ)) (x := 0)
  have hp_tendsto : Tendsto (mbpTransitionProb a i i) (𝓝[≥] (0 : ℝ)) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hf_lim tendsto_const_nhds ?_
      (Filter.Eventually.of_forall fun ε ↦ mbpTransitionProb_le_one_all ha i i ε)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h11 : Real.exp (a 1 * ε) ≤ mbpTransitionProb a 1 1 ε := by
      rw [mbpTransitionProb_one_ancestor har]
      have h0 := mbpDuhamelSeq_le_mbpSingleProb har 0 ε 1
      rw [mbpDuhamelSeq_zero, max_eq_left hε] at h0; simpa using h0
    rw [mbpTransitionProb_eq_sum_antidiagonalTuple har i i ε]
    have hx₀ : (fun _ : Fin i ↦ 1) ∈ Finset.Nat.antidiagonalTuple i i := by
      rw [Finset.Nat.mem_antidiagonalTuple]; simp
    have hprod : (mbpTransitionProb a 1 1 ε) ^ i = ∏ _r : Fin i, mbpTransitionProb a 1 1 ε := by
      simp
    exact ((pow_le_pow_left₀ (Real.exp_pos _).le h11 i).trans_eq hprod).trans
      (Finset.single_le_sum (f := fun x : Fin i → ℕ ↦ ∏ r : Fin i, mbpTransitionProb a 1 (x r) ε)
        (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ mbpTransitionProb_nonneg a 1 _ ε) hx₀)
  have hβ_lim : Tendsto (fun ε : ℝ ↦ mbpDecayBase a ^ ε) (𝓝[≥] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using
      (continuous_const.rpow continuous_id
        (fun _ ↦ Or.inl (mbpDecayBase_pos a).ne')).continuousWithinAt (s := Ici (0 : ℝ)) (x := 0)
  have hdiv := hp_tendsto.div hβ_lim one_ne_zero; rw [div_one] at hdiv; refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  dsimp only [Pi.div_apply]; rw [mqpTransitionProb_of_pos a hi hi ε]
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hβ_ne : mbpDecayBase a ^ ε ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) ε).ne'
  simp only [sub_self, zpow_zero, mul_one]; field_simp [hi_ne, hβ_ne]

/-- Standardness $\lim_{\varepsilon \downarrow 0} \sum_j |\mathcal{Q}_{ij}(\varepsilon) -
\delta_{ij}| = 0$ in $\ell^1(\mathbb{N})$ for $i \ge 1$. -/
theorem tendsto_tsum_abs_mqpTransitionProb_sub_ite {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) :
    Tendsto (fun ε : ℝ ↦ ∑' j : ℕ, |mqpTransitionProb a i j ε - if i = j then 1 else 0|)
      (𝓝[>] 0) (𝓝 0) := by
  have hdiag : Tendsto (mqpTransitionProb a i i) (𝓝[>] 0) (𝓝 1) := by
    have h := (continuousWithinAt_mqpTransitionProb_diag_zero ha hi).mono Ioi_subset_Ici_self
    rw [ContinuousWithinAt, mqpTransitionProb_zero_time a hi i] at h; simpa using h
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * (1 - mqpTransitionProb a i i ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiag)
  refine hlim.congr' ?_; filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε0 : 0 ≤ ε := hε.out.le
  have hsum : HasSum (fun j : ℕ ↦ |mqpTransitionProb a i j ε - if i = j then 1 else 0|)
      (1 + (1 - 2 * mqpTransitionProb a i i ε)) :=
    ((hasSum_mqpTransitionProb ha hi hε0).add
      (hasSum_ite_eq i (1 - 2 * mqpTransitionProb a i i ε))).congr_fun fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]
        rw [abs_of_nonpos (sub_nonpos.mpr (mqpTransitionProb_le_one ha hi j hε0))]; ring
      · simp [hji, Ne.symm hji, abs_of_nonneg (mqpTransitionProb_nonneg ha i j ε)]
  rw [hsum.tsum_eq]; ring

/-- Uniform step bound $|\mathcal{Q}_{ij}(t + \varepsilon) - \mathcal{Q}_{ij}(t)| \le
1 - \mathcal{Q}_{ii}(\varepsilon)$ for $i, j \ge 1$ and $t, \varepsilon \ge 0$. -/
theorem abs_mqpTransitionProb_add_sub_le {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {t ε : ℝ} (ht : 0 ≤ t) (hε : 0 ≤ ε) :
    |mqpTransitionProb a i j (t + ε) - mqpTransitionProb a i j t| ≤
      1 - mqpTransitionProb a i i ε := by
  rw [add_comm t ε, mqpTransitionProb_add ha hi hj hε ht]
  exact abs_tsum_mul_sub_le (mqpTransitionProb_nonneg ha i · ε)
    (hasSum_mqpTransitionProb ha hi hε) (mqpTransitionProb_nonneg ha · j t)
    (fun k ↦ by rcases eq_or_ne k 0 with rfl | hk0; · simp
                · exact mqpTransitionProb_le_one ha (by omega) j ht) i

/-- Uniform continuity of $t \mapsto \mathcal{Q}_{ij}(t)$ on $[0, \infty)$ for $i, j \ge 1$. -/
theorem uniformContinuousOn_mqpTransitionProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    UniformContinuousOn (fun t : ℝ ↦ mqpTransitionProb a i j t) (Ici 0) :=
  uniformContinuousOn_Ici_of_add_sub_le (by simp [mqpTransitionProb_zero_time a hi i])
    (continuousWithinAt_const.sub (continuousWithinAt_mqpTransitionProb_diag_zero ha hi))
    (fun _ ht _ hε ↦ abs_mqpTransitionProb_add_sub_le ha hi hj ht hε)

/-- Standardness, honesty, strict positivity, and uniform continuity of the MQP transition
matrix. -/
theorem theorem12 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    (∀ i ≥ 1, ∀ j : ℕ, mqpTransitionProb a i j 0 = if i = j then 1 else 0) ∧
    (∀ i ≥ 1, Tendsto (fun ε : ℝ ↦ ∑' j : ℕ, |mqpTransitionProb a i j ε - if i = j then 1 else 0|)
      (𝓝[>] 0) (𝓝 0)) ∧
    (∀ i ≥ 1, ∀ t ≥ 0, HasSum (fun j : ℕ ↦ mqpTransitionProb a i j t) 1) ∧
    (∀ i ≥ 1, ∀ j ≥ 1, ∀ t > 0, 0 < mqpTransitionProb a i j t) ∧
    (∀ i ≥ 1, ∀ j ≥ 1, UniformContinuousOn (fun t : ℝ ↦ mqpTransitionProb a i j t) (Ici 0)) :=
  ⟨fun _ hi j ↦ mqpTransitionProb_zero_time a hi j,
    fun _ hi ↦ tendsto_tsum_abs_mqpTransitionProb_sub_ite ha hi,
    fun _ hi _ ht ↦ hasSum_mqpTransitionProb ha hi ht,
    fun _ hi _ hj _ ht ↦ mqpTransitionProb_pos ha hi hj ht,
    fun _ hi _ hj ↦ uniformContinuousOn_mqpTransitionProb ha hi hj⟩

/-! ### 4. Differentiability, q-matrix, Feller property, backward Kolmogorov, and Theorem 13 -/

private lemma continuousOn_mbpTransitionProb_Ici {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i j : ℕ) : ContinuousOn (fun t : ℝ ↦ mbpTransitionProb a i j t) (Ici 0) := by
  have har := ha.isMarkovBranchingRates
  have h1 : ∀ m : ℕ, Continuous (fun t : ℝ ↦ mbpTransitionProb a 1 m (max t 0)) := fun m ↦ by
    have huc := uniformContinuousOn_Ici_of_add_sub_le (f := fun t ↦ mbpTransitionProb a 1 m t)
      (g := fun ε ↦ 1 - Real.exp (a 1 * ε)) (by simp)
      ((by fun_prop : Continuous fun ε : ℝ ↦ 1 - Real.exp (a 1 * ε)).continuousWithinAt)
      fun t ht ε hε ↦ by
        have hck := mbpTransitionProb_eq_tsum_mul ha 1 m hε (le_add_of_nonneg_left ht)
        rw [add_sub_cancel_right] at hck; rw [hck]
        have hrow1 : HasSum (fun k : ℕ ↦ mbpTransitionProb a 1 k ε) 1 :=
          tsum_mbpTransitionProb ha 1 hε ▸ (summable_mbpTransitionProb_row ha 1 hε).hasSum
        have h11 : Real.exp (a 1 * ε) ≤ mbpTransitionProb a 1 1 ε := by
          rw [mbpTransitionProb_one_ancestor har]
          have h0 := mbpDuhamelSeq_le_mbpSingleProb har 0 ε 1
          rw [mbpDuhamelSeq_zero, max_eq_left hε] at h0; simpa using h0
        exact (abs_tsum_mul_sub_le (mbpTransitionProb_nonneg a 1 · ε) hrow1
          (mbpTransitionProb_nonneg a · m t) (mbpTransitionProb_le_one_all ha · m t) 1).trans
          (by linarith)
    exact huc.continuousOn.comp_continuous (continuous_id.max continuous_const)
      fun x ↦ le_max_right x 0
  have hc : Continuous (fun t : ℝ ↦ ∑ x ∈ Finset.Nat.antidiagonalTuple i j,
      ∏ r : Fin i, mbpTransitionProb a 1 (x r) (max t 0)) := by fun_prop
  refine hc.continuousOn.congr fun t ht ↦ ?_
  rw [mbpTransitionProb_eq_sum_antidiagonalTuple har i j t]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by rw [max_eq_left ht]

private lemma mbpTransitionProb_add_ancestors {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (r s j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mbpTransitionProb a (r + s) j t =
      ∑ m ∈ Finset.range (j + 1),
        mbpTransitionProb a r m t * mbpTransitionProb a s (j - m) t := by
  let c : ℕ → ℝ := fun n ↦
    ∑ m ∈ Finset.range (n + 1), mbpTransitionProb a r m t * mbpTransitionProb a s (n - m) t
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ Finset.sum_nonneg fun m _ ↦
    mul_nonneg (mbpTransitionProb_nonneg a r m t) (mbpTransitionProb_nonneg a s (n - m) t)
  have hnr0 := (summable_mbpTransitionProb_row ha r ht).norm
  have hns0 := (summable_mbpTransitionProb_row ha s ht).norm
  let ν : Measure ℕ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (c n) • Measure.dirac n
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hc_nn
        (hasSum_sum_range_mul_of_summable_norm hnr0 hns0).summable, ENNReal.ofReal_lt_top]⟩
  have hν_real : ∀ n : ℕ, ν.real {n} = c n := fun n ↦ by
    rw [measureReal_def, Measure.sum_apply _ (measurableSet_singleton n), tsum_eq_single n]
    · simp [Measure.dirac_apply_of_mem (mem_singleton n), ENNReal.toReal_ofReal (hc_nn n)]
    · intro k hkn; simp [Measure.dirac_apply' _ (measurableSet_singleton n), Ne.symm hkn]
  have := isFiniteMeasure_mbpTransitionMeasure ha.isMarkovBranchingRates (r + s) t
  have heq : mbpTransitionMeasure a (r + s) t = ν :=
    TauCeti.Probability.measure_eq_of_pgf_eqOn fun z hz ↦ by
      have habs : |z| ≤ 1 := (abs_lt.mpr hz).le
      have hnorm : ∀ {k}, Summable (fun m : ℕ ↦ ‖mbpTransitionProb a k m t‖) →
          Summable (fun m : ℕ ↦ ‖mbpTransitionProb a k m t * z ^ m‖) := fun hk ↦
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ by
          rw [norm_mul, norm_pow, Real.norm_eq_abs z]
          exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg z) habs)) hk
      rw [pgf_mbpTransitionMeasure ha (r + s) ht habs, pow_add,
        ← tsum_mbpTransitionProb_mul_pow ha r ht habs,
        ← tsum_mbpTransitionProb_mul_pow ha s ht habs,
        tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hnorm hnr0) (hnorm hns0),
        TauCeti.Probability.pgf_eq_tsum ν habs]
      refine tsum_congr fun n ↦ ?_; rw [hν_real n]; dsimp only [c]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [Finset.mem_range] at hm
        rw [mul_mul_mul_comm, ← pow_add, show m + (n - m) = n by omega]
  rw [mbpTransitionProb_def, heq, hν_real j]

/-- Generator derivative $P'_{ij}(t) = i \sum_{m = 0}^\infty a_m P_{m + i - 1, j}(t)$ on
$[0, \infty)$ for $i \ge 1$ and $t \ge 0$. -/
theorem hasDerivWithinAt_mbpTransitionProb_Ici {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ mbpTransitionProb a i j u)
      ((i : ℝ) * ∑' m : ℕ, a m * mbpTransitionProb a (m + i - 1) j t) (Ici 0) t := by
  have har := ha.isMarkovBranchingRates
  have hsumm_a : ∀ r n : ℕ, ∀ u : ℝ,
      Summable (fun m : ℕ ↦ a m * mbpTransitionProb a (m + r) n u) :=
    fun r n u ↦ Summable.of_norm_bounded har.summable_abs fun m ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpTransitionProb_nonneg a (m + r) n u)]
      exact mul_le_of_le_one_right (abs_nonneg _) (mbpTransitionProb_le_one_all ha (m + r) n u)
  have hbase : ∀ n : ℕ, ∀ v ≥ 0, HasDerivWithinAt (fun u : ℝ ↦ mbpTransitionProb a 1 n u)
      (∑' m : ℕ, a m * mbpTransitionProb a m n v) (Ici 0) v := fun n v hv ↦ by
    let φ : ℝ → ℝ := fun u ↦ (∑' m : ℕ, a m * mbpTransitionProb a m n (max u 0)) -
      a 1 * mbpTransitionProb a 1 n (max u 0)
    have hmp_cont : ∀ m, Continuous (fun u : ℝ ↦ mbpTransitionProb a m n (max u 0)) := fun m ↦
      (continuousOn_mbpTransitionProb_Ici ha m n).comp_continuous
        (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
    have hφ_cont : Continuous φ :=
      (continuous_tsum (f := fun m u ↦ a m * mbpTransitionProb a m n (max u 0))
        (fun m ↦ continuous_const.mul (hmp_cont m)) har.summable_abs fun m u ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpTransitionProb_nonneg a m n _)]
          exact mul_le_of_le_one_right (abs_nonneg _)
            (mbpTransitionProb_le_one_all ha m n _)).sub (continuous_const.mul (hmp_cont 1))
    let g : ℝ → ℝ := fun u ↦ Real.exp (-a 1 * u) * φ u
    have hg_cont : Continuous g := (by fun_prop : Continuous fun u ↦ Real.exp (-a 1 * u)).mul
      hφ_cont
    let F : ℝ → ℝ := fun x ↦ Real.exp (a 1 * x) *
      ((if n = 1 then (1 : ℝ) else 0) + ∫ u in (0 : ℝ)..x, g u)
    have hF_eq : ∀ x ≥ 0, F x = mbpTransitionProb a 1 n x := fun x hx ↦ by
      rw [mbpTransitionProb_one_eq_duhamel har hx n]; dsimp only [F, g]
      rw [mul_add, ← intervalIntegral.integral_const_mul, show Real.exp (a 1 * x) *
        (if n = 1 then (1 : ℝ) else 0) = if n = 1 then Real.exp (a 1 * x) else 0 by
        split_ifs <;> ring]; congr 1
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le hx] at hu; have hu0 := hu.1.le
      have hall : HasSum (fun m : ℕ ↦ a m * mbpTransitionProb a m n u)
          (∑' m : ℕ, a m * mbpTransitionProb a m n u) := by simpa using (hsumm_a 0 n u).hasSum
      have htail : HasSum (fun k : ℕ ↦ if k < 2 then 0 else a k * mbpTransitionProb a k n u)
          ((∑' m : ℕ, a m * mbpTransitionProb a m n u) - (if n = 0 then a 0 else 0) -
            a 1 * mbpTransitionProb a 1 n u) :=
        ((hall.sub (hasSum_ite_eq 0 (if n = 0 then a 0 else 0))).sub
          (hasSum_ite_eq 1 (a 1 * mbpTransitionProb a 1 n u))).congr_fun fun m ↦ by
          rcases m with _ | _ | m'
          · rw [mbpTransitionProb_zero_left]
            simp only [↓reduceIte, Nat.zero_ne_one, sub_zero, show 0 < 2 by decide]
            split_ifs <;> ring
          · simp
          · simp only [show m' + 2 ≠ 0 by omega, show m' + 2 ≠ 1 by omega,
              show ¬ m' + 2 < 2 by omega, ↓reduceIte, sub_zero]
      dsimp only [φ]; rw [max_eq_left hu0, htail.tsum_eq, ← mul_assoc, ← Real.exp_add]
      exact congrArg₂ (· * ·) (congrArg Real.exp (by ring)) (by ring)
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (a 1 * x)) (a 1 * Real.exp (a 1 * v)) v :=
      (((hasDerivAt_id' v).const_mul (a 1)).exp).congr_deriv (by ring)
    have hd_int : HasDerivAt (fun x : ℝ ↦ (if n = 1 then (1 : ℝ) else 0) + ∫ u in (0 : ℝ)..x, g u)
        (g v) v := (intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 v)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt).const_add _
    have hd_F := (hd_exp.mul hd_int).hasDerivWithinAt (s := Ici (0 : ℝ))
    have hval : a 1 * Real.exp (a 1 * v) *
        ((if n = 1 then (1 : ℝ) else 0) + ∫ u in (0 : ℝ)..v, g u) +
        Real.exp (a 1 * v) * g v = ∑' m : ℕ, a m * mbpTransitionProb a m n v := by
      have hexp : Real.exp (a 1 * v) * g v = φ v := by
        dsimp only [g]; rw [← mul_assoc, ← Real.exp_add]; simp
      have hFv : Real.exp (a 1 * v) * ((if n = 1 then (1 : ℝ) else 0) + ∫ u in (0 : ℝ)..v, g u) =
          mbpTransitionProb a 1 n v := hF_eq v hv
      rw [mul_assoc (a 1), hFv, hexp]; dsimp only [φ]; rw [max_eq_left hv]; ring
    exact (hd_F.congr_deriv hval).congr (fun x hx ↦ (hF_eq x hx).symm) (hF_eq v hv).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi; rw [Nat.add_comm 1 d] at *; clear hi
  induction d generalizing j with
  | zero => simpa using hbase j t ht
  | succ d ih =>
    have hd_sum : HasDerivWithinAt (fun u : ℝ ↦ mbpTransitionProb a (d + 1 + 1) j u)
        (∑ m ∈ Finset.range (j + 1),
          ((((d + 1 : ℕ) : ℝ) * ∑' k : ℕ, a k * mbpTransitionProb a (k + (d + 1) - 1) m t) *
            mbpTransitionProb a 1 (j - m) t +
          mbpTransitionProb a (d + 1) m t *
            (∑' k : ℕ, a k * mbpTransitionProb a k (j - m) t))) (Ici 0) t :=
      (HasDerivWithinAt.sum (u := Finset.range (j + 1))
        (A := fun m u ↦ mbpTransitionProb a (d + 1) m u * mbpTransitionProb a 1 (j - m) u)
        fun m _ ↦ (ih m).mul (hbase (j - m) t ht)).congr
        (fun u hu ↦ by
          simp only [Finset.sum_apply, mbpTransitionProb_add_ancestors ha (d + 1) 1 j hu])
        (by simp only [Finset.sum_apply, mbpTransitionProb_add_ancestors ha (d + 1) 1 j ht])
    refine hd_sum.congr_deriv ?_
    simp_rw [show ∀ k : ℕ, k + (d + 1) - 1 = k + d by omega,
      show ∀ m : ℕ, m + (d + 1 + 1) - 1 = m + (d + 1) by omega, Finset.sum_add_distrib]
    have hleft : ∑ m ∈ Finset.range (j + 1),
        (((d + 1 : ℕ) : ℝ) * ∑' k : ℕ, a k * mbpTransitionProb a (k + d) m t) *
          mbpTransitionProb a 1 (j - m) t =
        ((d + 1 : ℕ) : ℝ) * ∑' k : ℕ, a k * mbpTransitionProb a (k + (d + 1)) j t := by
      have h1 : ∀ m ∈ Finset.range (j + 1),
          (((d + 1 : ℕ) : ℝ) * ∑' k : ℕ, a k * mbpTransitionProb a (k + d) m t) *
            mbpTransitionProb a 1 (j - m) t =
          ∑' k : ℕ, ((d + 1 : ℕ) : ℝ) * ((a k *
            mbpTransitionProb a (k + d) m t) * mbpTransitionProb a 1 (j - m) t) := fun _ _ ↦ by
        rw [mul_assoc, ← tsum_mul_right, ← tsum_mul_left]
      rw [Finset.sum_congr rfl h1,
        ← Summable.tsum_finsetSum (fun m _ ↦ ((hsumm_a d m t).mul_right _).mul_left _),
        ← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        simp_rw [mul_assoc (a k), ← Finset.mul_sum,
          ← mbpTransitionProb_add_ancestors ha (k + d) 1 j ht, Nat.add_assoc]
    have hright : ∑ m ∈ Finset.range (j + 1),
        mbpTransitionProb a (d + 1) m t * (∑' k : ℕ, a k * mbpTransitionProb a k (j - m) t) =
        ∑' k : ℕ, a k * mbpTransitionProb a (k + (d + 1)) j t := by
      have h2 : ∀ m ∈ Finset.range (j + 1),
          mbpTransitionProb a (d + 1) m t * (∑' k : ℕ, a k * mbpTransitionProb a k (j - m) t) =
          ∑' k : ℕ, mbpTransitionProb a (d + 1) m t *
            (a k * mbpTransitionProb a k (j - m) t) := fun _ _ ↦ (tsum_mul_left).symm
      rw [Finset.sum_congr rfl h2, ← Summable.tsum_finsetSum (fun m _ ↦ by
        simpa using (hsumm_a 0 (j - m) t).mul_left (mbpTransitionProb a (d + 1) m t))]
      exact tsum_congr fun k ↦ by
        simp_rw [mul_left_comm (mbpTransitionProb a (d + 1) _ t) (a k), ← Finset.mul_sum,
          ← mbpTransitionProb_add_ancestors ha (d + 1) k j ht, Nat.add_comm (d + 1) k]
    rw [hleft, hright]; push_cast; ring

private lemma derivWithin_mbpTransitionProb_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) (j : ℕ) :
    derivWithin (mbpTransitionProb a i j) (Ici 0) 0 =
      if j + 1 < i then 0 else (i : ℝ) * a (j + 1 - i) := by
  rw [(hasDerivWithinAt_mbpTransitionProb_Ici ha hi j le_rfl).derivWithin
    (uniqueDiffWithinAt_Ici 0)]; simp_rw [mbpTransitionProb_zero_time]
  by_cases hij : j + 1 < i
  · simp only [hij, ↓reduceIte]
    simp_rw [show ∀ m : ℕ, a m * (if m + i - 1 = j then (1 : ℝ) else 0) = 0 from fun m ↦ by
      simp [show m + i - 1 ≠ j by omega], tsum_zero, mul_zero]
  · simp only [hij, ↓reduceIte]
    rw [tsum_eq_single (j + 1 - i) (fun m hm ↦ by simp [show m + i - 1 ≠ j by omega])]
    simp [show j + 1 - i + i - 1 = j by omega]

/-- Right-differentiability of $\mathcal{Q}_{ij}(t)$ on $[0, \infty)$ with formula
$\mathcal{Q}'_{ij}(t) = \frac{j q^{j - i}}{i \beta^t} (P'_{ij}(t) - P_{ij}(t) \ln \beta)$. -/
theorem hasDerivWithinAt_mqpTransitionProb_Ici {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (mqpTransitionProb a i j)
      ((j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) / ((i : ℝ) * mbpDecayBase a ^ t) *
        (derivWithin (mbpTransitionProb a i j) (Ici 0) t -
          mbpTransitionProb a i j t * Real.log (mbpDecayBase a))) (Ici 0) t := by
  have hβ_pos := mbpDecayBase_pos a
  have hβt : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos hβ_pos t).ne'
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  have hd_p := hasDerivWithinAt_mbpTransitionProb_Ici ha hi j ht
  rw [← hd_p.derivWithin (uniqueDiffOn_Ici 0 t ht)] at hd_p
  let c : ℝ := (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) / (i : ℝ)
  have hd_inv : HasDerivWithinAt (fun u : ℝ ↦ (mbpDecayBase a ^ u)⁻¹)
      (-Real.log (mbpDecayBase a) * (mbpDecayBase a ^ t)⁻¹) (Ici 0) t := by
    have heq : (fun u : ℝ ↦ (mbpDecayBase a ^ u)⁻¹) =
        fun u : ℝ ↦ Real.exp (-Real.log (mbpDecayBase a) * u) := by
      ext u; rw [Real.rpow_def_of_pos hβ_pos, ← Real.exp_neg]; congr 1; ring
    rw [heq]
    refine ((((hasDerivAt_id' t).const_mul (-Real.log (mbpDecayBase a))).exp).hasDerivWithinAt
      (s := Ici (0 : ℝ))).congr_deriv ?_
    rw [Real.rpow_def_of_pos hβ_pos, ← Real.exp_neg]; ring_nf
  exact (((hd_inv.mul hd_p).const_mul c).congr
    (fun u _ ↦ by rw [mqpTransitionProb_of_pos a hi hj u]; dsimp only [Pi.mul_apply, c]; ring)
    (by rw [mqpTransitionProb_of_pos a hi hj t]; dsimp only [Pi.mul_apply, c]; ring)).congr_deriv
    (by dsimp only [c]; field_simp [hi_ne, hβt]; ring)

/-- Differentiability of $t \mapsto \mathcal{Q}_{ij}(t)$ on $[0, \infty)$ for all $i, j$. -/
theorem differentiableOn_mqpTransitionProb_Ici {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i j : ℕ) : DifferentiableOn ℝ (mqpTransitionProb a i j) (Ici 0) := by
  by_cases h0 : i = 0 ∨ j = 0
  · rcases h0 with rfl | rfl
    · rw [funext (mqpTransitionProb_zero_left a j)]; exact differentiableOn_const 0
    · rw [funext (mqpTransitionProb_zero_right a i)]; exact differentiableOn_const 0
  · push Not at h0; intro t ht
    exact (hasDerivWithinAt_mqpTransitionProb_Ici ha (by omega) (by omega)
      ht).differentiableWithinAt

/-- Continuity of $t \mapsto \mathcal{Q}'_{ij}(t)$ on $[0, \infty)$ for all $i, j$. -/
theorem continuousOn_derivWithin_mqpTransitionProb_Ici {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (i j : ℕ) :
    ContinuousOn (derivWithin (mqpTransitionProb a i j) (Ici 0)) (Ici 0) := by
  have har := ha.isMarkovBranchingRates; by_cases h0 : i = 0 ∨ j = 0
  · rcases h0 with rfl | rfl
    · rw [funext (mqpTransitionProb_zero_left a j)]
      exact continuousOn_const.congr fun t ht ↦
        (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht)
    · rw [funext (mqpTransitionProb_zero_right a i)]
      exact continuousOn_const.congr fun t ht ↦
        (hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).derivWithin (uniqueDiffOn_Ici 0 t ht)
  · push Not at h0
    have hi : 1 ≤ i := by omega
    have hj : 1 ≤ j := by omega
    have hcont_dp : ContinuousOn (fun t : ℝ ↦ (i : ℝ) * ∑' m : ℕ,
        a m * mbpTransitionProb a (m + i - 1) j t) (Ici 0) :=
      continuousOn_const.mul (continuousOn_tsum
        (fun m ↦ continuousOn_const.mul (continuousOn_mbpTransitionProb_Ici ha (m + i - 1) j))
        har.summable_abs fun m t _ ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mbpTransitionProb_nonneg a _ j t)]
          exact mul_le_of_le_one_right (abs_nonneg _) (mbpTransitionProb_le_one_all ha _ j t))
    have hcont_β : ContinuousOn (fun t : ℝ ↦ (i : ℝ) * mbpDecayBase a ^ t) (Ici 0) :=
      (continuous_const.mul (continuous_const.rpow continuous_id
        (fun _ ↦ Or.inl (mbpDecayBase_pos a).ne'))).continuousOn
    have hcont_f : ContinuousOn (fun t : ℝ ↦
        (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) / ((i : ℝ) * mbpDecayBase a ^ t) *
          ((i : ℝ) * (∑' m : ℕ, a m * mbpTransitionProb a (m + i - 1) j t) -
            mbpTransitionProb a i j t * Real.log (mbpDecayBase a))) (Ici 0) :=
      (continuousOn_const.div hcont_β fun t _ ↦ mul_ne_zero (by exact_mod_cast h0.1)
        (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne').mul
        (hcont_dp.sub ((continuousOn_mbpTransitionProb_Ici ha i j).mul continuousOn_const))
    exact hcont_f.congr fun t ht ↦ by
      rw [(hasDerivWithinAt_mqpTransitionProb_Ici ha hi hj ht).derivWithin
        (uniqueDiffOn_Ici 0 t ht),
        (hasDerivWithinAt_mbpTransitionProb_Ici ha hi j ht).derivWithin (uniqueDiffOn_Ici 0 t ht)]

/-- Generator derivative at zero: $\mathcal{Q}'_{ij}(0^+) = q_{ij}$ for all $i, j \ge 1$. -/
theorem hasDerivWithinAt_mqpTransitionProb_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    HasDerivWithinAt (mqpTransitionProb a i j) (mqpQMatrix a i j) (Ici 0) 0 := by
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  refine (hasDerivWithinAt_mqpTransitionProb_Ici ha hi hj le_rfl).congr_deriv ?_
  rw [derivWithin_mbpTransitionProb_zero ha hi j, mbpTransitionProb_zero_time, Real.rpow_zero,
    mul_one]
  by_cases hlt : j + 1 < i; · simp [hlt, show i ≠ j by omega, mqpQMatrix_of_add_one_lt a hlt]
  by_cases hsub : j + 1 = i
  · have hj_eq : j = i - 1 := by omega
    subst hj_eq
    simp only [hlt, show i ≠ i - 1 by omega, ↓reduceIte, zero_mul, sub_zero,
      show i - 1 + 1 - i = 0 by omega]
    rw [mqpQMatrix_subdiag a (by omega : 2 ≤ i),
      show ((i - 1 : ℕ) : ℤ) - (i : ℤ) = -1 by omega, zpow_neg_one]; field_simp [hi_ne]
  · by_cases heq : i = j
    · subst heq
      simp only [hlt, ↓reduceIte, one_mul, sub_self, zpow_zero, mul_one, Nat.add_sub_cancel_left]
      rw [mqpQMatrix_diag a hi, mqpIntensity_one, Nat.cast_sub hi, Nat.cast_one]
      field_simp [hi_ne]; ring
    · have hk_ne : ((j - i + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : j - i + 1 ≠ 0)
      simp only [hlt, heq, ↓reduceIte, zero_mul, sub_zero]
      rw [mqpQMatrix_of_gt a hi (by omega), mqpIntensity_of_ge_two a (by omega),
        show j + 1 - i = j - i + 1 by omega, show j - i + 1 - 1 = j - i by omega,
        show (j : ℤ) - (i : ℤ) = ((j - i : ℕ) : ℤ) by omega, zpow_natCast]
      field_simp [hi_ne, hk_ne]

/-- Strict negativity $q_{ii} < 0$ of the diagonal MQP generator entries for $i \ge 1$. -/
theorem mqpQMatrix_diag_lt_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i : ℕ}
    (hi : 1 ≤ i) : mqpQMatrix a i i < 0 := by
  rw [mqpQMatrix_diag a hi]
  have h1 := mul_neg_of_pos_of_neg (by exact_mod_cast hi : (0 : ℝ) < i)
    (mqpIntensity_one_lt_zero ha)
  have h2 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (i - 1))
    (Real.log_nonpos (mbpDecayBase_pos a).le (mbpDecayBase_le_one ha))
  linarith

/-- Off-diagonal nonnegativity $q_{ij} \ge 0$ of the MQP generator for $i \ne j$. -/
theorem mqpQMatrix_nonneg_of_ne {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i j : ℕ}
    (hij : i ≠ j) : 0 ≤ mqpQMatrix a i j := by
  have har := ha.isMarkovBranchingRates; rw [mqpQMatrix_def]
  by_cases h0 : i = 0 ∨ j = 0; · simp [h0]
  simp only [h0, ↓reduceIte, hij]; split_ifs with hlt hsub
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (inv_nonneg.mpr (mbpExtinctionProb_pos har).le)) har.a_zero_pos.le
  · push Not at h0; exact div_nonneg (mul_nonneg (Nat.cast_nonneg j)
      (mqpIntensity_nonneg_of_ne_one ha (by omega))) (Nat.cast_nonneg _)

/-- Feller property $\lim_{i \to \infty} \mathcal{Q}_{ij}(t) = 0$ for $j \in \mathbb{N}$ and
$t \ge 0$. -/
theorem tendsto_mqpTransitionProb_atTop_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (j : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun i : ℕ ↦ mqpTransitionProb a i j t) atTop (𝓝 0) := by
  have har := ha.isMarkovBranchingRates; have hq0 := mbpExtinctionProb_pos har
  have hsc_lt : mbpScaledPGF a t (1 / 2) < 1 :=
    (mbpScaledPGF_apply a t (1 / 2)).symm ▸ (div_lt_one hq0).mpr
      (mbpPGF_lt_extinctionProb ha ht (by positivity) (by linarith))
  have hpow0 := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mbpScaledPGF_nonneg har t ⟨by norm_num, by norm_num⟩) hsc_lt).comp (tendsto_sub_atTop_nat 1)
  have hub_lim : Tendsto (fun i : ℕ ↦ ((1 / 2 : ℝ) ^ j)⁻¹ * mqpSinglePGF a t (1 / 2) *
      (mbpScaledPGF a t (1 / 2)) ^ (i - 1)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ((1 / 2 : ℝ) ^ j)⁻¹ *
      mqpSinglePGF a t (1 / 2))).mul hpow0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hub_lim
    (Filter.Eventually.of_forall fun i ↦ mqpTransitionProb_nonneg ha i j t) ?_
  filter_upwards [eventually_ge_atTop 1] with i hi
  have hle_pgf : mqpTransitionProb a i j t * (1 / 2 : ℝ) ^ j ≤ mqpPGF a i t (1 / 2) := by
    rw [mqpPGF_def]
    exact (summable_mqpPGF ha hi ht (by norm_num)).le_tsum j fun k _ ↦
      mul_nonneg (mqpTransitionProb_nonneg ha i k t) (by positivity)
  rw [mqpPGF_eq ha hi ht ⟨by norm_num, by norm_num⟩] at hle_pgf
  have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
  exact (by field_simp [hpow_pos.ne'] : mqpTransitionProb a i j t =
      ((1 / 2 : ℝ) ^ j)⁻¹ * (mqpTransitionProb a i j t * (1 / 2 : ℝ) ^ j)).trans_le
    ((mul_le_mul_of_nonneg_left hle_pgf (inv_nonneg.mpr hpow_pos.le)).trans_eq (by ring))

private lemma hasSum_tsum_bilinear {c v : ℕ → ℝ} {P : ℕ → ℕ → ℝ}
    (hc : Summable (fun m ↦ |c m|)) (hP0 : ∀ m k, 0 ≤ P m k) (hP1 : ∀ m, HasSum (P m) 1)
    (hv0 : ∀ k, 0 ≤ v k) (hv1 : ∀ k, v k ≤ 1) :
    HasSum (fun k : ℕ ↦ (∑' m : ℕ, c m * P m k) * v k)
      (∑' m : ℕ, c m * ∑' k : ℕ, P m k * v k) := by
  have hle : ∀ m k, |c m * P m k * v k| ≤ |c m| * P m k := fun m k ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (hP0 m k), abs_of_nonneg (hv0 k)]
    exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (hP0 m k)) (hv1 k)
  have hrow_abs : ∀ m, Summable (fun k : ℕ ↦ |c m * P m k * v k|) := fun m ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (hle m) ((hP1 m).summable.mul_left _)
  have habs : Summable (fun p : ℕ × ℕ ↦ |c p.1 * P p.1 p.2 * v p.2|) :=
    (summable_prod_of_nonneg fun _ ↦ abs_nonneg _).mpr ⟨hrow_abs,
      Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ abs_nonneg _) (fun m ↦
        (hasSum_le (hle m) (hrow_abs m).hasSum ((hP1 m).mul_left |c m|)).trans_eq (mul_one _)) hc⟩
  have hcol : ∀ k, Summable (fun m : ℕ ↦ c m * P m k * v k) := fun k ↦
    habs.of_abs.comp_injective (Prod.mk_left_injective k)
  have hrow : ∀ m, Summable (fun k : ℕ ↦ c m * P m k * v k) := fun m ↦
    habs.of_abs.comp_injective (Prod.mk_right_injective m)
  have hsk : HasSum (fun k : ℕ ↦ ∑' m : ℕ, c m * P m k * v k)
      (∑' m : ℕ, ∑' k : ℕ, c m * P m k * v k) := by
    rw [← Summable.tsum_comm' habs.of_abs hrow hcol]
    exact (habs.prod_symm.of_abs.hasSum.prod_fiberwise fun k ↦ (hcol k).hasSum).summable.hasSum
  simp_rw [tsum_mul_right, mul_assoc, tsum_mul_left] at hsk; exact hsk

private lemma hasSum_derivWithin_mqpTransitionProb_mul {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    HasSum (fun k : ℕ ↦
      derivWithin (mqpTransitionProb a i k) (Ici 0) τ * mqpTransitionProb a k j t)
      (derivWithin (mqpTransitionProb a i j) (Ici 0) (t + τ)) := by
  have hbil := hasSum_tsum_bilinear (c := fun m ↦ (i : ℝ) * a m)
    (P := fun m k ↦ mbpTransitionProb a (m + i - 1) k τ) (v := fun k ↦ mbpTransitionProb a k j t)
    ((ha.isMarkovBranchingRates.summable_abs.mul_left |(i : ℝ)|).congr fun m ↦ (abs_mul _ _).symm)
    (fun m k ↦ mbpTransitionProb_nonneg a (m + i - 1) k τ)
    (fun m ↦ tsum_mbpTransitionProb ha (m + i - 1) hτ ▸
      (summable_mbpTransitionProb_row ha (m + i - 1) hτ).hasSum)
    (fun k ↦ mbpTransitionProb_nonneg a k j t) (fun k ↦ mbpTransitionProb_le_one_all ha k j t)
  have hrhs : (∑' m : ℕ, (i : ℝ) * a m *
      ∑' k : ℕ, mbpTransitionProb a (m + i - 1) k τ * mbpTransitionProb a k j t) =
      derivWithin (mbpTransitionProb a i j) (Ici 0) (t + τ) := by
    rw [(hasDerivWithinAt_mbpTransitionProb_Ici ha hi j (add_nonneg ht hτ)).derivWithin
      (uniqueDiffOn_Ici 0 (t + τ) (add_nonneg ht hτ)), ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    have hck := mbpTransitionProb_eq_tsum_mul ha (m + i - 1) j hτ (le_add_of_nonneg_left ht)
    rw [add_sub_cancel_right] at hck; rw [hck, mul_assoc]
  rw [hrhs] at hbil
  have hs_dp : HasSum (fun k : ℕ ↦ derivWithin (mbpTransitionProb a i k) (Ici 0) τ *
      mbpTransitionProb a k j t) (derivWithin (mbpTransitionProb a i j) (Ici 0) (t + τ)) :=
    hbil.congr_fun fun k ↦ by
      rw [(hasDerivWithinAt_mbpTransitionProb_Ici ha hi k hτ).derivWithin
        (uniqueDiffOn_Ici 0 τ hτ), ← tsum_mul_left]; simp_rw [mul_assoc]
  have hs_p : HasSum (fun k : ℕ ↦ mbpTransitionProb a i k τ * mbpTransitionProb a k j t)
      (mbpTransitionProb a i j (t + τ)) := by
    have hck := mbpTransitionProb_eq_tsum_mul ha i j hτ (le_add_of_nonneg_left ht)
    rw [add_sub_cancel_right] at hck
    exact hck ▸ (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (mbpTransitionProb_nonneg a i k τ) (mbpTransitionProb_nonneg a k j t))
      (fun k ↦ mul_le_of_le_one_right (mbpTransitionProb_nonneg a i k τ)
        (mbpTransitionProb_le_one_all ha k j t)) (summable_mbpTransitionProb_row ha i hτ)).hasSum
  have hq0 := mbpExtinctionProb_pos ha.isMarkovBranchingRates; have hβ_pos := mbpDecayBase_pos a
  have hβt := (Real.rpow_pos_of_pos hβ_pos t).ne'; have hβτ := (Real.rpow_pos_of_pos hβ_pos τ).ne'
  have hi_ne : (i : ℝ) ≠ 0 := by exact_mod_cast (by omega : i ≠ 0)
  let C : ℝ := (j : ℝ) * mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) /
    ((i : ℝ) * mbpDecayBase a ^ (t + τ))
  have hcomb : HasSum (fun k : ℕ ↦
      derivWithin (mqpTransitionProb a i k) (Ici 0) τ * mqpTransitionProb a k j t)
      (C * (derivWithin (mbpTransitionProb a i j) (Ici 0) (t + τ) -
        mbpTransitionProb a i j (t + τ) * Real.log (mbpDecayBase a))) :=
    ((hs_dp.sub (hs_p.mul_right (Real.log (mbpDecayBase a)))).mul_left C).congr_fun fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [mbpTransitionProb_zero_left]; simp [show j ≠ 0 by omega]
      · have hk1 : 1 ≤ k := by omega
        have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk0
        rw [(hasDerivWithinAt_mqpTransitionProb_Ici ha hi hk1 hτ).derivWithin
          (uniqueDiffOn_Ici 0 τ hτ), mqpTransitionProb_of_pos a hk1 hj t]; dsimp only [C]
        rw [Real.rpow_add hβ_pos t τ, show mbpExtinctionProb a ^ ((j : ℤ) - (i : ℤ)) =
          mbpExtinctionProb a ^ ((k : ℤ) - (i : ℤ)) * mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) by
          rw [← zpow_add₀ hq0.ne']; congr 1; ring]; field_simp [hi_ne, hk_ne, hβt, hβτ]
  rwa [← (hasDerivWithinAt_mqpTransitionProb_Ici ha hi hj (add_nonneg ht hτ)).derivWithin
    (uniqueDiffOn_Ici 0 (t + τ) (add_nonneg ht hτ))] at hcomb

/-- Backward Kolmogorov identity $\mathcal{Q}'_{ij}(t + \tau) = \sum_k \mathcal{Q}'_{ik}(\tau)
\mathcal{Q}_{kj}(t)$ for $i, j \ge 1$ and $t, \tau \ge 0$. -/
theorem deriv_mqpTransitionProb_add {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {i j : ℕ}
    (hi : 1 ≤ i) (hj : 1 ≤ j) {t τ : ℝ} (ht : 0 ≤ t) (hτ : 0 ≤ τ) :
    derivWithin (mqpTransitionProb a i j) (Ici 0) (t + τ) =
      ∑' k : ℕ, derivWithin (mqpTransitionProb a i k) (Ici 0) τ * mqpTransitionProb a k j t :=
  (hasSum_derivWithin_mqpTransitionProb_mul ha hi hj ht hτ).tsum_eq.symm

/-- Backward Kolmogorov system $\mathcal{Q}'_{ij}(t) = \sum_k q_{ik} \mathcal{Q}_{kj}(t)$ at
$\tau = 0$, with summability. -/
theorem deriv_mqpTransitionProb_eq_tsum_mqpQMatrix_mul {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun k : ℕ ↦ mqpQMatrix a i k * mqpTransitionProb a k j t) ∧
    derivWithin (mqpTransitionProb a i j) (Ici 0) t =
      ∑' k : ℕ, mqpQMatrix a i k * mqpTransitionProb a k j t := by
  have hs := hasSum_derivWithin_mqpTransitionProb_mul ha hi hj ht le_rfl; rw [add_zero] at hs
  have hs' : HasSum (fun k : ℕ ↦ mqpQMatrix a i k * mqpTransitionProb a k j t)
      (derivWithin (mqpTransitionProb a i j) (Ici 0) t) :=
    hs.congr_fun fun k ↦ by
      rcases eq_or_ne k 0 with rfl | hk0; · simp
      rw [(hasDerivWithinAt_mqpTransitionProb_zero ha hi (by omega)).derivWithin
        (uniqueDiffWithinAt_Ici 0)]
  exact ⟨hs'.summable, hs'.tsum_eq.symm⟩

/-- Stability, Feller property, continuous differentiability, q-matrix characterization, sign
structure, and backward Kolmogorov system of the Markov Q-process. -/
theorem theorem13 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    (∀ i ≥ 1, ∀ j ≥ 1, HasDerivWithinAt (mqpTransitionProb a i j) (mqpQMatrix a i j) (Ici 0) 0) ∧
    (∀ i ≥ 1, mqpQMatrix a i i < 0) ∧
    (∀ i j : ℕ, i ≠ j → 0 ≤ mqpQMatrix a i j) ∧
    (∀ j ≥ 1, ∀ t ≥ 0, Tendsto (fun i : ℕ ↦ mqpTransitionProb a i j t) atTop (𝓝 0)) ∧
    (∀ i j : ℕ, DifferentiableOn ℝ (mqpTransitionProb a i j) (Ici 0) ∧
      ContinuousOn (derivWithin (mqpTransitionProb a i j) (Ici 0)) (Ici 0)) ∧
    (∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0, ∀ τ ≥ 0,
      derivWithin (mqpTransitionProb a i j) (Ici 0) (t + τ) =
        ∑' k : ℕ, derivWithin (mqpTransitionProb a i k) (Ici 0) τ * mqpTransitionProb a k j t) ∧
    (∀ i ≥ 1, ∀ j ≥ 1, ∀ t ≥ 0,
      derivWithin (mqpTransitionProb a i j) (Ici 0) t =
        ∑' k : ℕ, mqpQMatrix a i k * mqpTransitionProb a k j t) :=
  ⟨fun _ hi _ hj ↦ hasDerivWithinAt_mqpTransitionProb_zero ha hi hj,
    fun _ hi ↦ mqpQMatrix_diag_lt_zero ha hi,
    fun _ _ hij ↦ mqpQMatrix_nonneg_of_ne ha hij,
    fun j _ _ ht ↦ tendsto_mqpTransitionProb_atTop_zero ha j ht,
    fun i j ↦ ⟨differentiableOn_mqpTransitionProb_Ici ha i j,
      continuousOn_derivWithin_mqpTransitionProb_Ici ha i j⟩,
    fun _ hi _ hj _ ht _ hτ ↦ deriv_mqpTransitionProb_add ha hi hj ht hτ,
    fun _ hi _ hj _ ht ↦ (deriv_mqpTransitionProb_eq_tsum_mqpQMatrix_mul ha hi hj ht).2⟩

/-- Counterexample on `binaryMBPRates 2 1` at $i = 2, j = 1$ ($i \ne j$): the shifted index
$j + 1 - i = 0$ makes the literal off-diagonal quotient vanish, whereas
$\mathcal{Q}'_{2, 1}(0^+) = 2 > 0$. -/
theorem theorem13_offdiag_formula_counterexample :
    let a := binaryMBPRates 2 1
    HasFiniteBranchingMean a ∧ ((1 : ℤ) - (2 : ℤ) + 1 = 0) ∧ mqpIntensity a (1 + 1 - 2) = 0 ∧
    mqpQMatrix a 2 1 = 2 ∧ HasDerivWithinAt (mqpTransitionProb a 2 1) 2 (Ici 0) 0 ∧
    ¬ HasDerivWithinAt (mqpTransitionProb a 2 1) 0 (Ici 0) 0 := by
  dsimp only
  have ha : HasFiniteBranchingMean (binaryMBPRates 2 1) :=
    hasFiniteBranchingMean_binaryMBPRates (by norm_num) (by norm_num)
  have hq : mbpExtinctionProb (binaryMBPRates 2 1) = 1 := by
    rw [mbpExtinctionProb_binaryMBPRates (by norm_num) (by norm_num)]; norm_num
  have hqmat : mqpQMatrix (binaryMBPRates 2 1) 2 1 = 2 := by
    simpa [hq, binaryMBPRates_zero] using mqpQMatrix_subdiag (binaryMBPRates 2 1) (le_rfl : 2 ≤ 2)
  have hd : HasDerivWithinAt (mqpTransitionProb (binaryMBPRates 2 1) 2 1) 2 (Ici 0) 0 :=
    (hasDerivWithinAt_mqpTransitionProb_zero ha (by norm_num) (by norm_num)).congr_deriv hqmat
  refine ⟨ha, by norm_num, by simp, hqmat, hd, fun hd0 ↦ ?_⟩
  have h20 : (2 : ℝ) = 0 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hd hd0; norm_num at h20

end Papers.arxiv_2201_01941
