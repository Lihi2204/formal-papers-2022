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

public import «Papers».arxiv_2201_01941.AuxiliaryAsymptotics

import PaperLib.Probability.Distributions.CountConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Spatial-Derivative Asymptotics, Local Return Probabilities, and Remainder Differences

This module formalizes the first-moment formula $\mathbb{E}_i Z(t) = i e^{at}$, the spatial
derivative representations and asymptotics of $R(t; s)$, the local return probability limit
theorems for $P_{11}(t)$, and the critical remainder ratio difference asymptotic of Sections 1,
2.1, and 3 (line 160, Lemma 2, Eqs. (2.13)–(2.16), Theorems 1–2, and Eq. (3.7)) of Azam A.
Imomov's paper *"On conditioned limit structure of the Markov Branching Process without finite
second moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_01941.hasDerivWithinAt_mbpPGF_right_one`,
  `Papers.arxiv_2201_01941.tsum_mul_mbpTransitionProb_eq`: left-hand spatial derivative
  $\partial_s F(t; 1^-) = e^{at}$ and exact MBP mean formula
  $\sum_{j=0}^\infty j P_{ij}(t) = i e^{at}$.
- `Papers.arxiv_2201_01941.hasDerivAt_mbpRemainder_right`,
  `Papers.arxiv_2201_01941.hasDerivWithinAt_mbpRemainder_right_extinctionProb`,
  `Papers.arxiv_2201_01941.lemma2_noncritical`,
  `Papers.arxiv_2201_01941.lemma2_noncritical_counterexample_at_extinctionProb`,
  `Papers.arxiv_2201_01941.lemma2_critical`: Lemma 2(i)–(ii) (Eqs. (2.13)–(2.15)) and
  supercritical boundary counterexample at $s = q$.
- `Papers.arxiv_2201_01941.theorem1`,
  `Papers.arxiv_2201_01941.theorem2`: Theorems 1 and 2 (Eq. (2.16)) for $P_{11}(t)$.
- `Papers.arxiv_2201_01941.tendsto_critical_remainder_ratio_sub`,
  `Papers.arxiv_2201_01941.isEquivalent_critical_remainder_ratio_sub`: Eq. (3.7) critical
  remainder ratio difference asymptotic.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`):
  - Section 1, line 160 ($\mathbb{E}_i Z(t) = i e^{at}$): `hasDerivWithinAt_mbpPGF_right_one`,
    `tsum_mul_mbpTransitionProb_eq`.
  - Section 2, Lemma 2 & Theorems 1–2, Eqs. (2.13)–(2.16): `hasDerivAt_mbpRemainder_right`,
    `hasDerivWithinAt_mbpRemainder_right_extinctionProb`, `lemma2_noncritical`,
    `lemma2_noncritical_counterexample_at_extinctionProb`, `lemma2_critical`, `theorem1`,
    `theorem2`.
  - Section 3, Eq. (3.7): `tendsto_critical_remainder_ratio_sub`,
    `isEquivalent_critical_remainder_ratio_sub`.

## Formalization notes

- In Lemma 2(i) (Eq. (2.13)), the statement quantifies over all $0 \le s < 1$, which in the
  supercritical case ($a > 0$) includes $s = q \in (0, 1)$ where $f(q) = 0$ and
  $\mathcal{A}(t; q) = 0$ while $\partial_s R(t; q) = -\beta^t < 0$; Eq. (2.13) holds on
  $[0, 1) \setminus \{q\}$ (`lemma2_noncritical`, counterexample
  `lemma2_noncritical_counterexample_at_extinctionProb`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

/-! ### 1. Left-hand derivative at $s = 1$ and exact MBP first-moment formula -/

section MeanFormula

/-- Left-hand spatial derivative of $F(t; s)$ at $s = 1$: for all $t \ge 0$ under
`HasFiniteBranchingMean a`, $\partial_s F(t; 1^-) = \exp(\mathrm{branchingMean}(a)\, t)$. -/
theorem hasDerivWithinAt_mbpPGF_right_one {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ mbpPGF a t u) (Real.exp (branchingMean a * t))
      (Iic (1 : ℝ)) 1 := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hq1 : q ≤ 1 := mbpExtinctionProb_le_one har
  let r : ℝ := if q < 1 then q else 0
  have hr0 : 0 ≤ r := by
    dsimp only [r]; split_ifs
    · exact (mbpExtinctionProb_pos har).le
    · exact le_rfl
  have hr1 : r < 1 := by
    dsimp only [r]; split_ifs with h
    · exact h
    · exact zero_lt_one
  have hv_neq : ∀ v ∈ Ioo r 1, v ≠ q := fun v hv ↦ by
    dsimp only [r] at hv; split_ifs at hv with h
    · exact hv.1.ne'
    · rw [eq_of_le_of_not_lt hq1 h]; exact hv.2.ne
  have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure har t
  have hcont_F : ContinuousOn (fun u : ℝ ↦ mbpPGF a t u) (Icc r 1) := by
    have hc := ProbabilityTheory.continuousOn_pgf_Icc (mbpSingleMeasure a t)
    simpa [mbpPGF_def] using hc.mono (Icc_subset_Icc (by linarith) le_rfl)
  let g : ℝ → ℝ := fun u ↦
    Real.exp (∫ τ in (0 : ℝ)..t, mbpInfinitesimalPGFDeriv a (mbpPGF a τ u))
  have hg_one : g 1 = Real.exp (branchingMean a * t) := by
    have hcongr : ∀ τ ∈ uIoc (0 : ℝ) t,
        mbpInfinitesimalPGFDeriv a (mbpPGF a τ 1) = branchingMean a := fun τ hτ ↦ by
      rw [uIoc_of_le ht] at hτ
      rw [mbpPGF_one ha hτ.1.le, mbpInfinitesimalPGFDeriv_one ha]
    dsimp only [g]
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ hcongr),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  have hcont_g : ContinuousOn g (Icc r 1) := by
    intro u hu
    rw [ContinuousWithinAt]
    refine (Real.continuous_exp.tendsto _).comp ?_
    let M : ℝ := ∑' j : ℕ, |(j : ℝ) * a j|
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ ↦ M) ?_ ?_
      (Continuous.intervalIntegrable (continuous_const : Continuous fun _ : ℝ ↦ M) 0 t) ?_
    · filter_upwards [self_mem_nhdsWithin] with v hv
      have hv_Icc : v ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hr0, hv.1], hv.2⟩
      have hc : ContinuousOn (fun τ : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpPGF a τ v))
          (Icc 0 t) := by
        refine (continuousOn_mbpInfinitesimalPGFDeriv ha).comp
          ((continuousOn_mbpPGF_Ici har hv_Icc).mono fun _ hτ ↦ hτ.1) fun τ hτ ↦ ?_
        exact ⟨by linarith [mbpPGF_nonneg har τ ⟨hr0.trans hv.1, hv.2⟩],
          mbpPGF_le_one har τ ⟨hr0.trans hv.1, hv.2⟩⟩
      exact (hc.mono (by rw [uIoc_of_le ht]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
    · filter_upwards [self_mem_nhdsWithin] with v hv
      refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have hF_mem : mbpPGF a τ v ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [mbpPGF_nonneg har τ ⟨hr0.trans hv.1, hv.2⟩],
          mbpPGF_le_one har τ ⟨hr0.trans hv.1, hv.2⟩⟩
      have hsz := summable_mbpInfinitesimalPGFDeriv ha (abs_le.mpr hF_mem)
      rw [mbpInfinitesimalPGFDeriv_apply]
      refine (norm_tsum_le_tsum_norm hsz.norm).trans
        (hsz.norm.tsum_le_tsum (fun j ↦ ?_) ha.summable_abs_mul)
      rw [Real.norm_eq_abs, abs_mul ((j : ℝ) * a j), abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_le.mpr hF_mem))
    · refine ae_of_all _ fun τ hτ ↦ ?_
      rw [uIoc_of_le ht] at hτ
      have : IsFiniteMeasure (mbpSingleMeasure a τ) := isFiniteMeasure_mbpSingleMeasure har τ
      have hcont_τ : ContinuousOn (fun v : ℝ ↦ mbpPGF a τ v) (Icc r 1) := by
        have hc := ProbabilityTheory.continuousOn_pgf_Icc (mbpSingleMeasure a τ)
        simpa [mbpPGF_def] using hc.mono (Icc_subset_Icc (by linarith) le_rfl)
      have hF_within : Tendsto (fun v : ℝ ↦ mbpPGF a τ v) (𝓝[Icc r 1] u)
          (𝓝[Icc (-1 : ℝ) 1] (mbpPGF a τ u)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hcont_τ u hu)
          (Filter.mem_of_superset self_mem_nhdsWithin fun v hv ↦
            ⟨by linarith [mbpPGF_nonneg har τ ⟨hr0.trans hv.1, hv.2⟩],
              mbpPGF_le_one har τ ⟨hr0.trans hv.1, hv.2⟩⟩)
      have hu_mem : mbpPGF a τ u ∈ Icc (-1 : ℝ) 1 :=
        ⟨by linarith [mbpPGF_nonneg har τ ⟨hr0.trans hu.1, hu.2⟩],
          mbpPGF_le_one har τ ⟨hr0.trans hu.1, hu.2⟩⟩
      exact ((continuousOn_mbpInfinitesimalPGFDeriv ha (mbpPGF a τ u) hu_mem).tendsto).comp
        hF_within
  have hd_Icc : HasDerivWithinAt (fun u : ℝ ↦ mbpPGF a t u) (Real.exp (branchingMean a * t))
      (Icc r 1) 1 := by
    rw [← hg_one]
    exact TauCeti.hasDerivWithinAt_Icc_of_continuousOn hcont_F hcont_g
      (fun v hv ↦ hasDerivAt_mbpPGF_right_eq_exp ha ht (hr0.trans hv.1.le) hv.2 (hv_neq v hv))
      ⟨hr1.le, le_rfl⟩
  exact hd_Icc.mono_of_mem_nhdsWithin
    (mem_nhdsWithin.mpr ⟨Ioi r, isOpen_Ioi, hr1, fun _ hx ↦ ⟨hx.1.le, hx.2⟩⟩)

/-- First-moment formula for a finite-mean Markov branching process: for all $i \in \mathbb{N}$
and $t \ge 0$, $\sum_{j=0}^\infty j P_{ij}(t)$ is summable and equals
$i \exp(\mathrm{branchingMean}(a)\, t)$. -/
theorem tsum_mul_mbpTransitionProb_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (i : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun j : ℕ ↦ (j : ℝ) * mbpTransitionProb a i j t) ∧
      (∑' j : ℕ, (j : ℝ) * mbpTransitionProb a i j t) =
        (i : ℝ) * Real.exp (branchingMean a * t) := by
  let p : ℕ → ℝ := fun j ↦ mbpTransitionProb a i j t
  have hp_nn : ∀ j : ℕ, 0 ≤ p j := fun j ↦ mbpTransitionProb_nonneg a i j t
  have hp_sum : Summable p := by
    have : IsProbabilityMeasure (mbpTransitionMeasure a i t) :=
      isProbabilityMeasure_mbpTransitionMeasure ha i ht
    simpa [p, mbpTransitionProb_def] using
      (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) (t := 1)
        (by norm_num)).summable
  have hd_pow : HasDerivWithinAt (fun u : ℝ ↦ mbpPGF a t u ^ i)
      ((i : ℝ) * Real.exp (branchingMean a * t)) (Iic (1 : ℝ)) 1 := by
    have hp := (hasDerivWithinAt_mbpPGF_right_one ha ht).pow i
    rw [mbpPGF_one ha ht, one_pow, mul_one] at hp
    exact hp
  have hslope_lim : Tendsto (fun s : ℝ ↦ (1 - mbpPGF a t s ^ i) / (1 - s)) (𝓝[<] 1)
      (𝓝 ((i : ℝ) * Real.exp (branchingMean a * t))) := by
    have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd_pow
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝[Iic (1 : ℝ) \ {1}] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.tendsto 1).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun s (hs : s < 1) ↦ ⟨hs.le, hs.ne⟩)
    refine (hs.comp hid).congr' (eventually_mem_nhdsWithin.mono fun s (hs : s < 1) ↦ ?_)
    change slope (fun u : ℝ ↦ mbpPGF a t u ^ i) 1 s = (1 - mbpPGF a t s ^ i) / (1 - s)
    rw [slope_def_field, mbpPGF_one ha ht, one_pow]
    field_simp [sub_ne_zero.mpr hs.ne, (sub_pos.mpr hs).ne']; ring
  have hquot_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
      Summable (fun j : ℕ ↦ p j * ∑ m ∈ Finset.range j, s ^ m) ∧
        (1 - mbpPGF a t s ^ i) / (1 - s) =
          ∑' j : ℕ, p j * ∑ m ∈ Finset.range j, s ^ m := fun s hs ↦ by
    have habs : |s| ≤ 1 := by rw [abs_of_pos hs.1]; exact hs.2.le
    have hps_sum : Summable (fun j : ℕ ↦ p j * s ^ j) := by
      have : IsProbabilityMeasure (mbpTransitionMeasure a i t) :=
        isProbabilityMeasure_mbpTransitionMeasure ha i ht
      simpa [p, mbpTransitionProb_def] using
        (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) habs).summable
    have hsub_sum := (hp_sum.sub hps_sum).div_const (1 - s)
    have hcongr : (fun j : ℕ ↦ (p j - p j * s ^ j) / (1 - s)) =
        fun j : ℕ ↦ p j * ∑ m ∈ Finset.range j, s ^ m := by
      ext j
      have hg := geom_sum_mul s j
      have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      have hdiv : (1 - s ^ j) / (1 - s) = ∑ m ∈ Finset.range j, s ^ m := by
        rw [div_eq_iff h1s]; linarith
      rw [← hdiv]; ring
    refine ⟨hcongr ▸ hsub_sum, ?_⟩
    conv_lhs =>
      rw [← tsum_mbpTransitionProb_mul_pow ha i ht habs]
      arg 1; arg 1; rw [← tsum_mbpTransitionProb ha i ht]
    change (∑' j : ℕ, p j - ∑' j : ℕ, p j * s ^ j) / (1 - s) = _
    rw [← hp_sum.tsum_sub hps_sum, ← tsum_div_const, hcongr]
  have hfin_le : ∀ u : Finset ℕ,
      ∑ j ∈ u, (j : ℝ) * p j ≤ (i : ℝ) * Real.exp (branchingMean a * t) := fun u ↦ by
    have hfin_lim : Tendsto (fun s : ℝ ↦ ∑ j ∈ u, p j * ∑ m ∈ Finset.range j, s ^ m) (𝓝[<] 1)
        (𝓝 (∑ j ∈ u, (j : ℝ) * p j)) := by
      have hc : Continuous (fun s : ℝ ↦ ∑ j ∈ u, p j * ∑ m ∈ Finset.range j, s ^ m) :=
        continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_finsetSum _ fun m _ ↦ continuous_pow m)
      have heval : (∑ j ∈ u, p j * ∑ _m ∈ Finset.range j, (1 : ℝ) ^ _m) =
          ∑ j ∈ u, (j : ℝ) * p j := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [mul_comm]
      rw [← heval]
      exact (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hfin_lim hslope_lim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
    rw [(hquot_eq s hs).2]
    exact sum_le_hasSum u
      (fun j _ ↦ mul_nonneg (hp_nn j) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1.le _))
      (hquot_eq s hs).1.hasSum
  have hsumm : Summable (fun j : ℕ ↦ (j : ℝ) * p j) :=
    summable_of_sum_le (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hp_nn j)) hfin_le
  refine ⟨hsumm, le_antisymm (hsumm.tsum_le_of_sum_le hfin_le) ?_⟩
  refine le_of_tendsto hslope_lim ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
  rw [(hquot_eq s hs).2]
  refine (hquot_eq s hs).1.tsum_le_tsum (fun j ↦ ?_) hsumm
  have hgeom_le : ∑ m ∈ Finset.range j, s ^ m ≤ (j : ℝ) := by
    calc ∑ m ∈ Finset.range j, s ^ m
        ≤ ∑ _m ∈ Finset.range j, (1 : ℝ) :=
          Finset.sum_le_sum fun m _ ↦ pow_le_one₀ hs.1.le hs.2.le
      _ = (j : ℝ) := by simp
  linarith [mul_le_mul_of_nonneg_left hgeom_le (hp_nn j)]

end MeanFormula

/-! ### 2. Spatial derivative asymptotics and local return limits -/

section LemmaTwoAndTheoremsOneTwo

/-- Spatial derivative of $R(t; s)$ on $[0, 1) \setminus \{q\}$: for $t \ge 0$ and
$s \in [0, 1) \setminus \{q\}$, $\partial_s R(t; s) = -f(F(t; s)) / f(s)$. -/
theorem hasDerivAt_mbpRemainder_right {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) {t s : ℝ}
    (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) (hsq : s ≠ mbpExtinctionProb a) :
    HasDerivAt (fun u : ℝ ↦ mbpRemainder a t u)
      (-mbpInfinitesimalPGF a (mbpPGF a t s) / mbpInfinitesimalPGF a s) s :=
  (((hasDerivAt_mbpPGF_right ha ht hs0 hs1 hsq).const_sub
    (mbpExtinctionProb a)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ mbpRemainder_def a t u)).congr_deriv (by ring)

/-- Left-hand spatial derivative of $R(t; s)$ at $s = q$: $\partial_s R(t; q^-) = -\beta^t$. -/
theorem hasDerivWithinAt_mbpRemainder_right_extinctionProb {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u : ℝ ↦ mbpRemainder a t u) (-(mbpDecayBase a ^ t))
      (Icc (0 : ℝ) (mbpExtinctionProb a)) (mbpExtinctionProb a) :=
  ((hasDerivWithinAt_mbpPGF_right_extinctionProb ha ht).const_sub (mbpExtinctionProb a)).congr
    (fun u _ ↦ mbpRemainder_def a t u) (mbpRemainder_def a t _)

/-- Non-critical spatial derivative asymptotic: under `HasFiniteBranchingMean a` and
`¬ IsCriticalMBP a`, for every $s \in [0, 1) \setminus \{q\}$,
$\partial_s R(t; s) \sim \frac{f'(q)}{f(s)} \mathcal{A}(t; s) \beta^t$ as $t \to +\infty$. -/
theorem lemma2_noncritical {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hsq : s ≠ mbpExtinctionProb a) :
    (fun t : ℝ ↦ deriv (fun u : ℝ ↦ mbpRemainder a t u) s) ~[atTop]
      (fun t : ℝ ↦ mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a s *
        mbpAsymptoticFactorTime a t s * mbpDecayBase a ^ t) := by
  have har := ha.isMarkovBranchingRates
  let q : ℝ := mbpExtinctionProb a
  have hfq_neg : mbpInfinitesimalPGFDeriv a q < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      fun h0 ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, h0⟩)
  have hfs_ne : mbpInfinitesimalPGF a s ≠ 0 :=
    mbpInfinitesimalPGF_ne_zero_of_ne_extinctionProb har hs0 hs1 hsq
  have hslope_lim : Tendsto (fun y : ℝ ↦ mbpInfinitesimalPGF a y / (y - q))
      (𝓝[Icc (-1 : ℝ) 1 \ {q}] q) (𝓝 (mbpInfinitesimalPGFDeriv a q)) := by
    have hd := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_mbpInfinitesimalPGF_Icc ha
      ⟨by linarith [mbpExtinctionProb_pos har], mbpExtinctionProb_le_one har⟩)
    refine hd.congr' (eventually_mem_nhdsWithin.mono fun y _ ↦ ?_)
    change slope (mbpInfinitesimalPGF a) q y = mbpInfinitesimalPGF a y / (y - q)
    rw [slope_def_field, mbpInfinitesimalPGF_mbpExtinctionProb har, sub_zero]
  have hF_w : Tendsto (fun t : ℝ ↦ mbpPGF a t s) atTop (𝓝[Icc (-1 : ℝ) 1 \ {q}] q) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_mbpPGF_atTop ha hs0 hs1)
      (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦ by
        obtain ⟨hm, hne⟩ := mbpPGF_mem_Ico_and_ne_extinctionProb ha ht hs0 hs1 hsq
        exact ⟨⟨by linarith [hm.1], hm.2.le⟩, hne⟩)
  have hratio : Tendsto
      (fun t : ℝ ↦ (mbpInfinitesimalPGF a (mbpPGF a t s) / (mbpPGF a t s - q)) /
        mbpInfinitesimalPGFDeriv a q) atTop (𝓝 1) := by
    simpa [div_self hfq_neg.ne] using
      (hslope_lim.comp hF_w).div_const (mbpInfinitesimalPGFDeriv a q)
  refine Asymptotics.isEquivalent_of_tendsto_one (hratio.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hFq_ne : mbpPGF a t s - q ≠ 0 :=
    sub_ne_zero.mpr (mbpPGF_mem_Ico_and_ne_extinctionProb ha ht hs0 hs1 hsq).2
  change (mbpInfinitesimalPGF a (mbpPGF a t s) / (mbpPGF a t s - q)) /
      mbpInfinitesimalPGFDeriv a q =
    deriv (fun u : ℝ ↦ mbpRemainder a t u) s /
      (mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a s *
        mbpAsymptoticFactorTime a t s * mbpDecayBase a ^ t)
  rw [(hasDerivAt_mbpRemainder_right ha ht hs0 hs1 hsq).deriv,
    mul_assoc (mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a s),
    ← lemma1_noncritical ha ht hs0 hs1,
    show mbpRemainder a t s = -(mbpPGF a t s - q) by rw [mbpRemainder_def]; ring]
  field_simp [hfs_ne, hfq_neg.ne, hFq_ne]

/-- Supercritical boundary counterexample at $s = q = 1/2$ for `binaryMBPRates 1 2`:
$\frac{f'(q)}{f(q)} \mathcal{A}(t; q) \beta^t = 0$, whereas $\partial_s R(t; q) = -e^{-t} \ne 0$. -/
theorem lemma2_noncritical_counterexample_at_extinctionProb :
    let a : ℕ → ℝ := binaryMBPRates 1 2
    let q : ℝ := mbpExtinctionProb a
    IsSupercriticalMBP a ∧ q = 1 / 2 ∧ q ∈ Ico (0 : ℝ) 1 ∧
      ∀ t ≥ 0,
        mbpInfinitesimalPGFDeriv a q / mbpInfinitesimalPGF a q *
            mbpAsymptoticFactorTime a t q * mbpDecayBase a ^ t = 0 ∧
          HasDerivAt (fun u : ℝ ↦ mbpRemainder a t u) (-Real.exp (-t)) q ∧
          -Real.exp (-t) ≠ 0 := by
  intro a q
  have hsup := isSupercriticalMBP_binaryMBPRates zero_lt_one two_pos one_lt_two
  have ha := hsup.hasFiniteBranchingMean; have har := ha.isMarkovBranchingRates
  have hq : q = 1 / 2 := by
    dsimp only [q, a]; rw [mbpExtinctionProb_binaryMBPRates zero_lt_one two_pos]; norm_num
  have hfq : mbpInfinitesimalPGFDeriv a q = -1 := by
    have hd1 := hasDerivAt_mbpInfinitesimalPGF har (s := q) (by rw [hq]; norm_num)
    have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - 3 * s + 2 * s ^ 2) (-3 + 4 * q) q :=
      (((hasDerivAt_const q (1 : ℝ)).sub ((hasDerivAt_id' q).const_mul 3)).add
        ((hasDerivAt_pow 2 q).const_mul 2)).congr_deriv (by ring)
    have heq : mbpInfinitesimalPGF a = fun s : ℝ ↦ 1 - 3 * s + 2 * s ^ 2 := by
      ext s; dsimp only [a]; rw [mbpInfinitesimalPGF_binaryMBPRates]; ring
    rw [heq] at hd1; have hval := hd1.unique hd2; rw [hq] at hval ⊢; linarith
  refine ⟨hsup, hq, ⟨by rw [hq]; norm_num, by rw [hq]; norm_num⟩, fun t ht ↦ ?_⟩
  have hβt : mbpDecayBase a ^ t = Real.exp (-t) := by
    rw [mbpDecayBase_def, hfq, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
  have hderiv_at : HasDerivAt (fun u : ℝ ↦ mbpRemainder a t u) (-Real.exp (-t)) q := by
    have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure har t
    have hdiff : HasDerivAt (fun u : ℝ ↦ mbpPGF a t u)
        (deriv (fun u : ℝ ↦ mbpPGF a t u) q) q := by
      simpa [mbpPGF_def] using
        (TauCeti.Probability.analyticOnNhd_pgf (mbpSingleMeasure a t) q
          (by rw [hq]; norm_num)).differentiableAt.hasDerivAt
    have hud := (uniqueDiffOn_Icc (mbpExtinctionProb_pos har)) q
      ⟨(mbpExtinctionProb_pos har).le, le_rfl⟩
    have huniq : deriv (fun u : ℝ ↦ mbpPGF a t u) q = mbpDecayBase a ^ t := by
      rw [← hdiff.differentiableAt.derivWithin hud,
        (hasDerivWithinAt_mbpPGF_right_extinctionProb ha ht).derivWithin hud]
    rw [huniq, hβt] at hdiff
    exact (hdiff.const_sub q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by dsimp only [q]; exact mbpRemainder_def a t u)
  exact ⟨by rw [mbpInfinitesimalPGF_mbpExtinctionProb har, div_zero, zero_mul, zero_mul],
    hderiv_at, neg_ne_zero.mpr (Real.exp_pos _).ne'⟩

/-- Exact spatial derivative identity in the critical regularly varying regime: for all $t \ge 0$
and $s \in [0, 1)$,
$\partial_s R(t; s) = -\left(\frac{R(t; s)}{1 - s}\right)^{1 + \nu}
\frac{L(1 / R(t; s))}{L(1 / (1 - s))}$. -/
theorem lemma2_critical {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasDerivAt (fun u : ℝ ↦ mbpRemainder a t u)
      (-((mbpRemainder a t s / (1 - s)) ^ (1 + ν) *
        (L (1 / mbpRemainder a t s) / L (1 / (1 - s))))) s := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  rw [hasCriticalRegularVariation_iff] at hrv
  rcases hrv with ⟨_hν0, _hν1, _hL_sv, _hL_meas, hf_rep⟩
  have hF_lt1 := mbpPGF_lt_one_of_lt_one ha ht hs0 hs1
  have hR_eq : mbpRemainder a t s = 1 - mbpPGF a t s := by rw [mbpRemainder_def, hq1]
  refine (hasDerivAt_mbpRemainder_right ha ht hs0 hs1 (by rw [hq1]; exact hs1.ne)).congr_deriv ?_
  rw [hf_rep (mbpPGF a t s) ⟨mbpPGF_nonneg har t ⟨hs0, hs1.le⟩, hF_lt1⟩, hf_rep s ⟨hs0, hs1⟩,
    ← hR_eq, Real.div_rpow (by rw [hR_eq]; exact sub_nonneg.mpr hF_lt1.le)
      (sub_nonneg.mpr hs1.le)]
  ring

/-- Non-critical local return probability limit theorem: under `HasFiniteBranchingMean a` and
`¬ IsCriticalMBP a`, $\beta^{-t} P_{11}(t) \sim \frac{|\ln \beta|}{a_0} \mathcal{A}(t; 0)$, and
under `HasXLogXCondition a`, $\mathcal{A}(t; 0) \to \mathcal{A}(0) > 0$ and
$\beta^{-t} P_{11}(t) \to \frac{|\ln \beta|}{a_0} \mathcal{A}(0)$. -/
theorem theorem1 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) :
    ((fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t) ~[atTop]
      (fun t : ℝ ↦ |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0)) ∧
    (HasXLogXCondition a →
      Tendsto (fun t : ℝ ↦ mbpAsymptoticFactorTime a t 0) atTop (𝓝 (mbpAsymptoticFactor a 0)) ∧
        0 < mbpAsymptoticFactor a 0 ∧
        Tendsto (fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t) atTop
          (𝓝 (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0))) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hβ0 : 0 < mbpDecayBase a := mbpDecayBase_pos a
  have hlog_eq :
      -mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) = |Real.log (mbpDecayBase a)| := by
    rw [abs_of_neg (Real.log_neg hβ0 ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)),
      mbpDecayBase_def, Real.log_exp]
  have hpart1 : (fun t : ℝ ↦ mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t) ~[atTop]
      (fun t : ℝ ↦ |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0) := by
    have hlhs : (fun t : ℝ ↦ deriv (fun u : ℝ ↦ mbpRemainder a t u) 0) =ᶠ[atTop]
        fun t : ℝ ↦ -mbpTransitionProb a 1 1 t := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [(hasDerivAt_mbpRemainder_right ha ht le_rfl zero_lt_one hq0.ne).deriv,
        mbpInfinitesimalPGF_zero, mbpTransitionProb_one_one_eq ha ht, neg_div]
    have hneg_neg : (fun t : ℝ ↦ mbpTransitionProb a 1 1 t) =ᶠ[atTop]
        fun t : ℝ ↦ -(-mbpTransitionProb a 1 1 t) :=
      Filter.Eventually.of_forall fun _ ↦ (neg_neg _).symm
    have hrhs_eq : (fun t : ℝ ↦
        -(mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) / mbpInfinitesimalPGF a 0 *
          mbpAsymptoticFactorTime a t 0 * mbpDecayBase a ^ t)) =ᶠ[atTop]
        fun t : ℝ ↦ |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0 *
          mbpDecayBase a ^ t :=
      Filter.Eventually.of_forall fun t ↦ by rw [mbpInfinitesimalPGF_zero, ← hlog_eq]; ring
    have hP11 : (fun t : ℝ ↦ mbpTransitionProb a 1 1 t) ~[atTop]
        (fun t : ℝ ↦ |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0 *
          mbpDecayBase a ^ t) :=
      hneg_neg.isEquivalent.trans
        (((hlhs.symm.isEquivalent.trans
          (lemma2_noncritical ha hnc le_rfl zero_lt_one hq0.ne)).neg).trans hrhs_eq.isEquivalent)
    have hcan_eq : (fun t : ℝ ↦ mbpDecayBase a ^ (-t) *
        (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0 *
          mbpDecayBase a ^ t)) =ᶠ[atTop]
        fun t : ℝ ↦ |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0 :=
      Filter.Eventually.of_forall fun t ↦ by
        have hc : mbpDecayBase a ^ (-t) * mbpDecayBase a ^ t = 1 := by
          rw [← Real.rpow_add hβ0, neg_add_cancel, Real.rpow_zero]
        calc mbpDecayBase a ^ (-t) * (|Real.log (mbpDecayBase a)| / a 0 *
                mbpAsymptoticFactorTime a t 0 * mbpDecayBase a ^ t)
            = (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0) *
                (mbpDecayBase a ^ (-t) * mbpDecayBase a ^ t) := by ring
          _ = |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactorTime a t 0 := by
              rw [hc, mul_one]
    exact (Asymptotics.IsEquivalent.refl.mul hP11).trans hcan_eq.isEquivalent
  refine ⟨hpart1, fun hx ↦ ?_⟩
  have hA := tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition ha hnc hx le_rfl zero_lt_one
  exact ⟨hA, (mbpAsymptoticFactor_zero_pos ha hnc
      (hasMQPLogCondition_of_hasXLogXCondition har hx)).2,
    hpart1.symm.tendsto_nhds (tendsto_const_nhds.mul hA)⟩

/-- Critical local return probability limit theorem: under `HasFiniteBranchingMean a`,
`HasCriticalRegularVariation a ν L`, and `IsCriticalNormingSeq L ν N`,
$(\nu t)^{1 + 1/\nu} P_{11}(t) \sim \frac{\mathcal{N}(t)}{a_0}$ as $t \to +\infty$. -/
theorem theorem2 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ} {N : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    (hN : IsCriticalNormingSeq L ν N) :
    (fun t : ℝ ↦ (ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a 1 1 t) ~[atTop]
      (fun t : ℝ ↦ N t / a 0) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, _hL_sv, _hL_meas, hf_rep⟩
  have h1 := tendsto_mbpRemainder_rpow_mul_slowlyVarying ha hrv le_rfl zero_lt_one
  simp only [mbpIntegralTransform_zero, add_zero] at h1
  have h2 := lemma1_critical ha hrv hN le_rfl zero_lt_one
  simp only [mbpIntegralTransform_zero, zero_div, add_zero, Real.one_rpow, mul_one] at h2
  rw [isCriticalNormingSeq_iff] at hN
  have h2_lim := (Asymptotics.isEquivalent_iff_tendsto_one
    (hN.1.and (eventually_gt_atTop (0 : ℝ)) |>.mono fun t ⟨hNt, ht⟩ ↦
      div_ne_zero hNt.ne' (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν)).ne')).mp h2
  have hprod := h1.mul h2_lim; rw [mul_one] at hprod
  refine Asymptotics.isEquivalent_of_tendsto_one (hprod.congr' ?_)
  filter_upwards [hN.1, eventually_gt_atTop (0 : ℝ)] with t hNt ht
  have hR0 : 0 < mbpRemainder a t 0 := by
    rw [mbpRemainder_def, hq1]
    exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht.le le_rfl zero_lt_one)
  have hνt : 0 < ν * t := mul_pos hν0 ht
  have hP11 : mbpTransitionProb a 1 1 t =
      mbpRemainder a t 0 ^ (1 + ν) * L (1 / mbpRemainder a t 0) / a 0 := by
    rw [mbpTransitionProb_one_one_eq ha ht.le,
      hf_rep (mbpPGF a t 0) ⟨mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩,
        mbpPGF_lt_one_of_lt_one ha ht.le le_rfl zero_lt_one⟩,
      ← show mbpRemainder a t 0 = 1 - mbpPGF a t 0 by rw [mbpRemainder_def, hq1]]
  change mbpRemainder a t 0 ^ ν * L (1 / mbpRemainder a t 0) * (ν * t) *
      (mbpRemainder a t 0 / (N t / (ν * t) ^ (1 / ν))) =
    ((ν * t) ^ (1 + 1 / ν) * mbpTransitionProb a 1 1 t) / (N t / a 0)
  rw [hP11, Real.rpow_add hνt, Real.rpow_one, Real.rpow_add hR0, Real.rpow_one]
  field_simp [har.a_zero_pos.ne', hNt.ne', (Real.rpow_pos_of_pos hνt (1 / ν)).ne']

end LemmaTwoAndTheoremsOneTwo

/-! ### 3. Critical remainder ratio difference asymptotic -/

section CriticalRemainderDifference

private lemma mbpIntegralTransform_pos {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a)
    {s : ℝ} (hs0 : 0 < s) (hsq : s < mbpExtinctionProb a) : 0 < mbpIntegralTransform a s := by
  have hle : ∀ x ∈ Icc (0 : ℝ) s, 1 / a 0 ≤ 1 / mbpInfinitesimalPGF a x := fun x hx ↦ by
    have hfx := mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha hx.1 (hx.2.trans_lt hsq)
    have hle_a0 : mbpInfinitesimalPGF a x ≤ a 0 := by
      rw [← mbpInfinitesimalPGF_zero a]
      exact (strictAntiOn_mbpInfinitesimalPGF_Icc_mbpExtinctionProb ha).antitoneOn
        ⟨le_rfl, (mbpExtinctionProb_pos ha).le⟩ ⟨hx.1, (hx.2.trans_lt hsq).le⟩ hx.1
    exact one_div_le_one_div_of_le hfx hle_a0
  have hint : IntervalIntegrable (fun x : ℝ ↦ 1 / mbpInfinitesimalPGF a x) volume 0 s :=
    (ContinuousOn.div continuousOn_const
      ((continuousOn_mbpInfinitesimalPGF ha).mono fun x hx ↦
        ⟨by linarith [hx.1], (hx.2.trans_lt hsq).le.trans (mbpExtinctionProb_le_one ha)⟩)
      fun x (hx : x ∈ Icc 0 s) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb ha hx.1
        (hx.2.trans_lt hsq)).ne').intervalIntegrable_of_Icc hs0.le
  rw [mbpIntegralTransform_def]
  have hmono := intervalIntegral.integral_mono_on hs0.le
    (Continuous.intervalIntegrable continuous_const 0 s) hint hle
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  exact (mul_pos hs0 (one_div_pos.mpr ha.a_zero_pos)).trans_le hmono

private lemma mbpRemainder_lt_survivalProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t s : ℝ} (ht : 0 ≤ t) (hs0 : 0 < s) (hs1 : s < 1) :
    mbpRemainder a t s < mbpSurvivalProb a t := by
  have har := ha.isMarkovBranchingRates
  rw [mbpRemainder_def, mbpSurvivalProb_def]
  suffices mbpPGF a t 0 < mbpPGF a t s by linarith
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa [mbpPGF_zero_time] using hs0
  · have : IsFiniteMeasure (mbpSingleMeasure a t) := isFiniteMeasure_mbpSingleMeasure har t
    have habs : |s| ≤ 1 := by rw [abs_of_pos hs0]; exact hs1.le
    rw [mbpPGF_eq_tsum har t (by norm_num), mbpPGF_eq_tsum har t habs]
    have hsum : ∀ x, |x| ≤ 1 → Summable (fun j : ℕ ↦ mbpTransitionProb a 1 j t * x ^ j) :=
      fun x hx ↦ by
        simpa [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor] using
          (TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) hx).summable
    exact (hsum 0 (by norm_num)).tsum_lt_tsum (i := 1) (fun j ↦ by
      rcases j with _ | k
      · simp
      · rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
        exact mul_nonneg (mbpTransitionProb_nonneg a 1 _ t) (pow_nonneg hs0.le _))
      (by simp [mul_pos (mbpTransitionProb_pos ha le_rfl 1 ht_pos) hs0]) (hsum s habs)

/-- Critical remainder ratio difference limit: under `HasFiniteBranchingMean a` and
`HasCriticalRegularVariation a ν L`, for every $s \in [0, 1)$,
$\nu t \left(1 - \frac{R(t; s)}{q(t)}\right) \to \mathcal{M}(s)$ as $t \to +\infty$. -/
theorem tendsto_critical_remainder_ratio_sub {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    Tendsto (fun t : ℝ ↦ ν * t * (1 - mbpRemainder a t s / mbpSurvivalProb a t)) atTop
      (𝓝 (mbpIntegralTransform a s)) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hrv' := hrv; rw [hasCriticalRegularVariation_iff] at hrv'
  rcases hrv' with ⟨hν0, _hν1, hL_sv, hL_meas, _hf_rep⟩
  have hq_pos : ∀ t ≥ 0, 0 < mbpSurvivalProb a t := fun t ht ↦ by
    rw [mbpSurvivalProb_def, hq1]
    exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht le_rfl zero_lt_one)
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [mbpIntegralTransform_zero]
    refine tendsto_const_nhds.congr' (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ))
      fun t ht ↦ ?_)
    change 0 = ν * t * (1 - mbpRemainder a t 0 / mbpSurvivalProb a t)
    rw [show mbpRemainder a t 0 = mbpSurvivalProb a t by
        rw [mbpRemainder_def, mbpSurvivalProb_def],
      div_self (hq_pos t ht).ne', sub_self, mul_zero]
  · have hR_pos : ∀ t ≥ 0, 0 < mbpRemainder a t s := fun t ht ↦ by
      rw [mbpRemainder_def, hq1]; exact sub_pos.mpr (mbpPGF_lt_one_of_lt_one ha ht hs0 hs1)
    have hA_top : Tendsto (fun t : ℝ ↦ 1 / mbpSurvivalProb a t) atTop atTop := by
      simpa [Function.comp_def, one_div, mbpSurvivalProb_def, mbpRemainder_def] using
        tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_mbpRemainder_atTop ha le_rfl zero_lt_one)
          (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t (ht : 0 ≤ t) ↦ by
            change 0 < mbpRemainder a t 0
            rw [mbpRemainder_def, ← mbpSurvivalProb_def]; exact hq_pos t ht))
    have hratio_lim : Tendsto (fun t : ℝ ↦ mbpRemainder a t s / mbpSurvivalProb a t) atTop
        (𝓝 1) := by
      have hN := isCriticalNormingSeq_mbpCriticalNorming ha hrv
      have hL1 := lemma1_critical ha hrv hN hs0 hs1
      have hfac : (fun t : ℝ ↦ (1 + mbpIntegralTransform a s / t) ^ (-(1 / ν))) ~[atTop]
          fun _ : ℝ ↦ (1 : ℝ) := by
        have hbase : Tendsto (fun t : ℝ ↦ 1 + mbpIntegralTransform a s / t) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := mbpIntegralTransform a s)).div_atTop tendsto_id)
        refine Asymptotics.isEquivalent_of_tendsto_one ?_
        have hpow := (Real.continuousAt_rpow_const (1 : ℝ) (-(1 / ν))
          (Or.inl one_ne_zero)).tendsto.comp hbase
        rw [Real.one_rpow] at hpow
        simpa [Function.comp_def, Pi.div_def] using hpow
      have h0_simp : (fun t : ℝ ↦ mbpCriticalNorming a ν t / (ν * t) ^ (1 / ν)) =ᶠ[atTop]
          fun t : ℝ ↦ mbpSurvivalProb a t := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [mbpCriticalNorming_def, mul_div_cancel_left₀ _
          (Real.rpow_pos_of_pos (mul_pos hν0 ht) (1 / ν)).ne']
      have hmul1 : (fun t : ℝ ↦ mbpCriticalNorming a ν t / (ν * t) ^ (1 / ν) * 1) =ᶠ[atTop]
          fun t : ℝ ↦ mbpCriticalNorming a ν t / (ν * t) ^ (1 / ν) :=
        Filter.Eventually.of_forall fun _ ↦ mul_one _
      have h_eq := hL1.trans ((Asymptotics.IsEquivalent.refl.mul hfac).trans
        (hmul1.isEquivalent.trans h0_simp.isEquivalent))
      exact (Asymptotics.isEquivalent_iff_tendsto_one
        (Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ))
          fun t ht ↦ (hq_pos t ht).ne')).mp h_eq
    have h_diff_int : ∀ t ≥ 0,
        ∫ x in (1 / mbpSurvivalProb a t)..(1 / mbpRemainder a t s), (x ^ (1 - ν) * L x)⁻¹ =
          mbpIntegralTransform a s := fun t ht ↦ by
      have h1 := integral_rpow_mbpRemainder_eq ha hrv ht hs0 hs1
      have h0 := integral_rpow_mbpRemainder_eq ha hrv ht le_rfl zero_lt_one
      rw [mbpIntegralTransform_zero, add_zero,
        show mbpRemainder a t 0 = mbpSurvivalProb a t by
          rw [mbpRemainder_def, mbpSurvivalProb_def]] at h0
      have hA1 : 1 ≤ 1 / mbpSurvivalProb a t := by
        rw [one_le_div (hq_pos t ht), mbpSurvivalProb_def, hq1]
        linarith [mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩]
      have hB1 : 1 ≤ 1 / mbpRemainder a t s := by
        rw [one_le_div (hR_pos t ht), mbpRemainder_def, hq1]
        linarith [mbpPGF_nonneg har t ⟨hs0, hs1.le⟩]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_rpow_mul_slowlyVarying_inv ha hrv le_rfl hA1)
        (intervalIntegrable_rpow_mul_slowlyVarying_inv ha hrv hA1 hB1)]
    have h_inv_lim :
        Tendsto (fun t : ℝ ↦ mbpSurvivalProb a t / mbpRemainder a t s) atTop (𝓝 1) := by
      simpa [inv_one] using (hratio_lim.inv₀ one_ne_zero).congr fun t ↦ inv_div _ _
    have hM_pos : 0 < mbpIntegralTransform a s :=
      mbpIntegralTransform_pos har hs_pos (by rwa [hq1])
    have h_pow_diff : Tendsto (fun t : ℝ ↦
        ((1 / mbpRemainder a t s) ^ ν - (1 / mbpSurvivalProb a t) ^ ν) /
          (ν * L (1 / mbpSurvivalProb a t))) atTop (𝓝 (mbpIntegralTransform a s)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      let δ : ℝ := min (1 / 2) (ε / (2 * mbpIntegralTransform a s))
      have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
      have hunif := Metric.tendstoUniformlyOn_iff.mp
        (hL_sv.tendstoUniformlyOn_div hL_meas (a := 1) (b := 2) zero_lt_one) δ hδ
      obtain ⟨T, hT⟩ := eventually_atTop.mp ((eventually_ge_atTop (0 : ℝ)).and
        ((hA_top.eventually (hunif.and hL_sv.eventually_pos)).and
          (h_inv_lim.eventually
            (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))))
      refine ⟨T, fun t ht ↦ ?_⟩
      obtain ⟨ht0, ⟨hU, hLA_pos⟩, ⟨_, hr_lt2⟩⟩ := hT t ht
      let A : ℝ := 1 / mbpSurvivalProb a t; let B : ℝ := 1 / mbpRemainder a t s
      have hA_pos : 0 < A := one_div_pos.mpr (hq_pos t ht0)
      have hAB : A ≤ B := one_div_le_one_div_of_le (hR_pos t ht0)
        (mbpRemainder_lt_survivalProb ha ht0 hs_pos hs1).le
      have hA1 : 1 ≤ A := by
        rw [one_le_div (hq_pos t ht0), mbpSurvivalProb_def, hq1]
        linarith [mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩]
      have hL_close : ∀ x ∈ Icc A B, (1 - δ) * L A ≤ L x ∧ L x ≤ (1 + δ) * L A ∧ 0 < L x :=
        fun x hx ↦ by
          have hc2 : x / A ≤ 2 := (div_le_div_of_nonneg_right hx.2 hA_pos.le).trans (by
            have hBA : B / A = mbpSurvivalProb a t / mbpRemainder a t s := by
              dsimp only [A, B]; field_simp [(hq_pos t ht0).ne', (hR_pos t ht0).ne']
            linarith)
          have hstep := hU (x / A) ⟨(one_le_div hA_pos).mpr hx.1, hc2⟩
          rw [div_mul_cancel₀ _ hA_pos.ne', Real.dist_eq, abs_sub_comm, abs_lt] at hstep
          have h1 := (lt_div_iff₀ hLA_pos).mp (by linarith : 1 - δ < L x / L A)
          have h2 := (div_lt_iff₀ hLA_pos).mp (by linarith : L x / L A < 1 + δ)
          have hδ1 : 0 < 1 - δ := by
            linarith [min_le_left (1 / 2 : ℝ) (ε / (2 * mbpIntegralTransform a s))]
          exact ⟨h1.le, h2.le, (mul_pos hδ1 hLA_pos).trans h1⟩
      have hpt : ∀ x ∈ Icc A B, (1 - δ) * (x ^ (1 - ν) * L x)⁻¹ ≤ x ^ (ν - 1) / L A ∧
          x ^ (ν - 1) / L A ≤ (1 + δ) * (x ^ (1 - ν) * L x)⁻¹ := fun x hx ↦ by
        obtain ⟨hL_ge, hL_le, hLx_pos⟩ := hL_close x hx
        have hx_pos : 0 < x := hA_pos.trans_le hx.1
        have hpow : (x ^ (1 - ν))⁻¹ = x ^ (ν - 1) := by
          rw [← Real.rpow_neg hx_pos.le]; congr 1; ring
        rw [mul_inv, hpow]
        have hpos_f : 0 ≤ x ^ (ν - 1) / L x :=
          div_nonneg (Real.rpow_nonneg hx_pos.le _) hLx_pos.le
        have hcan : x ^ (ν - 1) / L x * L x = x ^ (ν - 1) := div_mul_cancel₀ _ hLx_pos.ne'
        refine ⟨(le_div_iff₀ hLA_pos).mpr ?_, (div_le_iff₀ hLA_pos).mpr ?_⟩
        · change (1 - δ) * (x ^ (ν - 1) * (L x)⁻¹) * L A ≤ x ^ (ν - 1)
          have h1 := mul_le_mul_of_nonneg_left hL_ge hpos_f
          rw [hcan] at h1; linarith [show (1 - δ) * (x ^ (ν - 1) * (L x)⁻¹) * L A =
            x ^ (ν - 1) / L x * ((1 - δ) * L A) by ring]
        · change x ^ (ν - 1) ≤ (1 + δ) * (x ^ (ν - 1) * (L x)⁻¹) * L A
          have h1 := mul_le_mul_of_nonneg_left hL_le hpos_f
          rw [hcan] at h1; linarith [show (1 + δ) * (x ^ (ν - 1) * (L x)⁻¹) * L A =
            x ^ (ν - 1) / L x * ((1 + δ) * L A) by ring]
      have hint_AB := intervalIntegrable_rpow_mul_slowlyVarying_inv ha hrv hA1 (hA1.trans hAB)
      have hint_pow : IntervalIntegrable (fun x : ℝ ↦ x ^ (ν - 1) / L A) volume A B :=
        ((ContinuousOn.rpow_const continuousOn_id fun x (hx : x ∈ Icc A B) ↦
          Or.inl (hA_pos.trans_le hx.1).ne').div_const (L A)).intervalIntegrable_of_Icc hAB
      have h_pow_int : ∫ x in A..B, x ^ (ν - 1) = (B ^ ν - A ^ ν) / ν := by
        simpa [sub_add_cancel] using
          integral_rpow (a := A) (b := B) (r := ν - 1) (Or.inl (by linarith))
      have h_lo := intervalIntegral.integral_mono_on hAB (hint_AB.const_mul (1 - δ)) hint_pow
        fun x hx ↦ (hpt x hx).1
      have h_hi := intervalIntegral.integral_mono_on hAB hint_pow (hint_AB.const_mul (1 + δ))
        fun x hx ↦ (hpt x hx).2
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, h_pow_int,
        h_diff_int t ht0] at h_lo h_hi
      have hδM : δ * mbpIntegralTransform a s < ε := by
        have h1 : δ * mbpIntegralTransform a s ≤ ε / 2 :=
          (mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le).trans_eq
            (by field_simp [hM_pos.ne'])
        linarith
      rw [Real.dist_eq, show (B ^ ν - A ^ ν) / (ν * L A) = (B ^ ν - A ^ ν) / ν / L A by ring,
        abs_lt]
      exact ⟨by linarith, by linarith⟩
    have h_norm0 : Tendsto (fun t : ℝ ↦ mbpSurvivalProb a t ^ ν * L (1 / mbpSurvivalProb a t) *
        (ν * t)) atTop (𝓝 1) := by
      have h := tendsto_mbpRemainder_rpow_mul_slowlyVarying ha hrv le_rfl zero_lt_one
      simp only [mbpIntegralTransform_zero, add_zero] at h
      exact h.congr fun t ↦ by rw [mbpSurvivalProb_def, mbpRemainder_def]
    have h_alg : Tendsto (fun t : ℝ ↦ (1 - mbpRemainder a t s / mbpSurvivalProb a t) /
        (((mbpSurvivalProb a t / mbpRemainder a t s) ^ ν - 1) / ν)) atTop (𝓝 1) := by
      have hslope := hasDerivAt_iff_tendsto_slope.mp
        (by simpa [Real.one_rpow] using Real.hasDerivAt_rpow_const (Or.inl one_ne_zero) (p := -ν))
      have hne1 : ∀ᶠ t : ℝ in atTop, mbpRemainder a t s / mbpSurvivalProb a t ≠ 1 :=
        Filter.mem_of_superset (eventually_ge_atTop (0 : ℝ)) fun t ht ↦
          ((div_lt_one (hq_pos t ht)).mpr (mbpRemainder_lt_survivalProb ha ht hs_pos hs1)).ne
      have hdiv := (tendsto_const_nhds (x := -ν)).div
        (hslope.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hratio_lim hne1))
        (neg_ne_zero.mpr hν0.ne')
      rw [div_self (neg_ne_zero.mpr hν0.ne')] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ), hne1] with t ht hne
      have hr0 := div_pos (hR_pos t ht) (hq_pos t ht)
      change -ν / slope (fun x : ℝ ↦ x ^ (-ν)) 1 (mbpRemainder a t s / mbpSurvivalProb a t) =
        (1 - mbpRemainder a t s / mbpSurvivalProb a t) /
          (((mbpSurvivalProb a t / mbpRemainder a t s) ^ ν - 1) / ν)
      rw [slope_def_field, Real.one_rpow, Real.rpow_neg hr0.le, ← Real.inv_rpow hr0.le, inv_div]
      have hpow_ne := sub_ne_zero.mpr (Real.one_lt_rpow ((one_lt_div (hR_pos t ht)).mpr
        (mbpRemainder_lt_survivalProb ha ht hs_pos hs1)) hν0).ne'
      field_simp [hν0.ne', hpow_ne, sub_ne_zero.mpr hne]; ring
    have hfinal := (h_pow_diff.mul h_norm0).mul h_alg
    rw [mul_one, mul_one] at hfinal
    refine hfinal.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hA_top.eventually hL_sv.eventually_ne_zero] with t ht hLA_ne
    have hq_t := hq_pos t ht.le; have hR_t := hR_pos t ht.le
    have hsub_ne := sub_ne_zero.mpr (Real.one_lt_rpow ((one_lt_div hR_t).mpr
      (mbpRemainder_lt_survivalProb ha ht.le hs_pos hs1)) hν0).ne'
    have hpf : ((1 / mbpRemainder a t s) ^ ν - (1 / mbpSurvivalProb a t) ^ ν) *
        mbpSurvivalProb a t ^ ν = (mbpSurvivalProb a t / mbpRemainder a t s) ^ ν - 1 := by
      rw [sub_mul, one_div, one_div, Real.inv_rpow hR_t.le, Real.inv_rpow hq_t.le,
        inv_mul_cancel₀ (Real.rpow_pos_of_pos hq_t ν).ne', Real.div_rpow hq_t.le hR_t.le,
        div_eq_inv_mul]
    calc ((1 / mbpRemainder a t s) ^ ν - (1 / mbpSurvivalProb a t) ^ ν) /
            (ν * L (1 / mbpSurvivalProb a t)) *
          (mbpSurvivalProb a t ^ ν * L (1 / mbpSurvivalProb a t) * (ν * t)) *
          ((1 - mbpRemainder a t s / mbpSurvivalProb a t) /
            (((mbpSurvivalProb a t / mbpRemainder a t s) ^ ν - 1) / ν))
        = (((1 / mbpRemainder a t s) ^ ν - (1 / mbpSurvivalProb a t) ^ ν) *
            mbpSurvivalProb a t ^ ν) /
            ((mbpSurvivalProb a t / mbpRemainder a t s) ^ ν - 1) *
          (ν * t * (1 - mbpRemainder a t s / mbpSurvivalProb a t)) := by
            field_simp [hν0.ne', hLA_ne, hsub_ne]
      _ = ν * t * (1 - mbpRemainder a t s / mbpSurvivalProb a t) := by
            rw [hpf, div_self hsub_ne, one_mul]

/-- Asymptotic equivalence form of the critical remainder ratio difference: for $0 < s < 1$ under
`HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`,
$1 - \frac{R(t; s)}{q(t)} \sim \frac{\mathcal{M}(s)}{\nu t}$ as $t \to +\infty$. -/
theorem isEquivalent_critical_remainder_ratio_sub {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (fun t : ℝ ↦ 1 - mbpRemainder a t s / mbpSurvivalProb a t) ~[atTop]
      (fun t : ℝ ↦ mbpIntegralTransform a s / (ν * t)) := by
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hν0 : 0 < ν := ((hasCriticalRegularVariation_iff a ν L).mp hrv).1
  have hM_pos := mbpIntegralTransform_pos ha.isMarkovBranchingRates hs0 (by rwa [hq1])
  have hlim := (tendsto_critical_remainder_ratio_sub ha hrv hs0.le hs1).div_const
    (mbpIntegralTransform a s)
  rw [div_self hM_pos.ne'] at hlim
  refine Asymptotics.isEquivalent_of_tendsto_one (hlim.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  change ν * t * (1 - mbpRemainder a t s / mbpSurvivalProb a t) / mbpIntegralTransform a s =
    (1 - mbpRemainder a t s / mbpSurvivalProb a t) / (mbpIntegralTransform a s / (ν * t))
  field_simp [hM_pos.ne', (mul_pos hν0 ht).ne']

end CriticalRemainderDifference

end Papers.arxiv_2201_01941
