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


public import «Papers».arxiv_2201_01941.YaglomLimit
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Yaglom Mean/Invariance Laws and Critical Conditioned Extinction Limit

This module formalizes the conditioned-mean convergence, Yaglom $\beta^t$-invariance equation,
Eq. (3.12), and Theorem 11 (`main.tex` lines 786–839, Eqs. (3.12)–(3.14)) of Azam A. Imomov's
paper *"On conditioned limit structure of the Markov Branching Process without finite second
moment"* (`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2201_01941.tendsto_tsum_mul_mbpCondExtinctProb`: conditioned mean convergence
  $\sum_j j \widetilde{P}_{ij}(t) \to q / \mathcal{A}(0)$, $\mathcal{V}'(1^-)$, and
  $\sum_j j \nu_j$.
- `Papers.arxiv_2201_01941.mbpYaglomPGF_invariance_eq`: generating-function invariance, dual-MBP
  $\beta^t$-invariance of $\{\nu_j\}$, and uniqueness up to a positive constant.
- `Papers.arxiv_2201_01941.isEquivalent_mbpCondExtinctPGF_critical`: critical asymptotic Eq.
  (3.12) $\mathcal{V}_i(t; s) \sim 1 - R(t; s) / q(t)$.
- `Papers.arxiv_2201_01941.mbpIntegralTransformCoeff_eq`,
  `Papers.arxiv_2201_01941.hasSum_mbpIntegralTransformCoeff`,
  `Papers.arxiv_2201_01941.theorem11`: Taylor coefficient relation $\mathbf{m}_j = \mu_j / a_0$
  and Theorem 11 (Eqs. (3.13)–(3.14)).

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 3 (`lines 786–839`):
  - Remark (`lines 786–803`): `tendsto_tsum_mul_mbpCondExtinctProb`, `mbpYaglomPGF_invariance_eq`.
  - Eq. (3.12) & Theorem 11 (`lines 812–838`, Eqs. (3.13)–(3.14)):
    `isEquivalent_mbpCondExtinctPGF_critical`, `mbpIntegralTransformCoeff_eq`,
    `hasSum_mbpIntegralTransformCoeff`, `theorem11`.

-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics ContDiff

namespace Papers.arxiv_2201_01941

/-! ### 1. Yaglom conditioned mean convergence and invariance -/

section YaglomMeanAndInvariance

private lemma pow_sub_pow_eq_mul_sum_ce (x y : ℝ) : ∀ i : ℕ,
    x ^ i - y ^ i = (x - y) * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)
  | 0 => by simp
  | i + 1 => by
    rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have hcongr : ∑ r ∈ Finset.range i, x ^ r * y ^ (i - r) =
        y * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [show i - r = (i - 1 - r) + 1 by omega, pow_succ]; ring
    rw [hcongr]
    have ih := pow_sub_pow_eq_mul_sum_ce x y i
    calc x ^ (i + 1) - y ^ (i + 1)
        = y * (x ^ i - y ^ i) + (x - y) * x ^ i := by ring
      _ = y * ((x - y) * ∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)) + (x - y) * x ^ i := by
          rw [ih]
      _ = (x - y) * (y * (∑ r ∈ Finset.range i, x ^ r * y ^ (i - 1 - r)) + x ^ i) := by ring

private lemma mbpTransitionProb_zero_right_eq_pow_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    mbpTransitionProb a i 0 t = (mbpPGF a t 0) ^ i := by
  have h := tsum_mbpTransitionProb_mul_pow ha i ht (by norm_num : |(0 : ℝ)| ≤ 1)
  rw [tsum_eq_single 0] at h
  · simpa using h
  · intro j hj; simp [zero_pow hj]

private lemma mbpExtinctionProb_pow_sub_gt_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {i : ℕ} (hi : 1 ≤ i) {t : ℝ} (ht : 0 ≤ t) :
    0 < mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t := by
  have har := ha.isMarkovBranchingRates
  have hF0_nn : 0 ≤ mbpPGF a t 0 := mbpPGF_nonneg har t ⟨le_rfl, zero_le_one⟩
  have hF0_ltq : mbpPGF a t 0 < mbpExtinctionProb a :=
    mbpPGF_lt_extinctionProb ha ht le_rfl (mbpExtinctionProb_pos har)
  rw [mbpTransitionProb_zero_right_eq_pow_ce ha i ht]
  exact sub_pos.mpr (pow_lt_pow_left₀ hF0_ltq hF0_nn (by omega))

private lemma summable_mbpTransitionProb_mul_pow_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) {t s : ℝ} (ht : 0 ≤ t) (hs : |s| ≤ 1) :
    Summable (fun j : ℕ ↦ mbpTransitionProb a i j t * s ^ j) := by
  have := isProbabilityMeasure_mbpTransitionMeasure ha i ht
  simpa [mbpTransitionProb_def] using
    (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a i t) hs).summable

private lemma tendsto_sum_const_pow_range_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (i : ℕ) :
    Tendsto
      (fun t : ℝ ↦ ∑ r ∈ Finset.range i, mbpExtinctionProb a ^ r * (mbpPGF a t 0) ^ (i - 1 - r))
      atTop (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ (i - 1))) := by
  have h1 := tendsto_finsetSum (Finset.range i) fun r _ ↦
    (tendsto_const_nhds (x := mbpExtinctionProb a ^ r)).mul
      ((tendsto_mbpPGF_atTop ha le_rfl zero_lt_one).pow (i - 1 - r))
  have hlim_eq : (∑ r ∈ Finset.range i,
      mbpExtinctionProb a ^ r * mbpExtinctionProb a ^ (i - 1 - r)) =
      (i : ℝ) * mbpExtinctionProb a ^ (i - 1) := by
    have hcongr : ∑ r ∈ Finset.range i,
        mbpExtinctionProb a ^ r * mbpExtinctionProb a ^ (i - 1 - r) =
        ∑ _r ∈ Finset.range i, mbpExtinctionProb a ^ (i - 1) :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [Finset.mem_range] at hr
        rw [← pow_add, show r + (i - 1 - r) = i - 1 by omega]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rwa [hlim_eq] at h1

/-- Convergence of the conditioned mean (`main.tex` lines 786–792): under
`HasFiniteBranchingMean a`, `¬ IsCriticalMBP a`, and `HasXLogXCondition a`,
$\sum_{j = 1}^\infty j \widetilde{P}_{ij}(t) \to \frac{q}{\mathcal{A}(0)}$ as $t \to +\infty$,
and $\mathcal{V}'(1^-) = \frac{q}{\mathcal{A}(0)} = \sum_{j = 1}^\infty j \nu_j$. -/
theorem tendsto_tsum_mul_mbpCondExtinctProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hx : HasXLogXCondition a) :
    (∀ i ≥ 1, Tendsto (fun t : ℝ ↦ ∑' j : ℕ, (j : ℝ) * mbpCondExtinctProb a i j t) atTop
        (𝓝 (mbpExtinctionProb a / mbpAsymptoticFactor a 0))) ∧
      HasDerivWithinAt (mbpYaglomPGF a) (mbpExtinctionProb a / mbpAsymptoticFactor a 0)
        (Iic (1 : ℝ)) 1 ∧
      HasSum (fun j : ℕ ↦ (j : ℝ) * mbpYaglomProb a j)
        (mbpExtinctionProb a / mbpAsymptoticFactor a 0) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq1 : mbpExtinctionProb a ≤ 1 := mbpExtinctionProb_le_one har
  have hA0_pos : 0 < mbpAsymptoticFactor a 0 :=
    (mbpAsymptoticFactor_zero_pos ha hnc (hasMQPLogCondition_of_hasXLogXCondition har hx)).2
  have hA_lim0 := tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition ha hnc hx le_rfl zero_lt_one
  have hmean_cond : ∀ i ≥ 1, ∀ t ≥ 0,
      Summable (fun j : ℕ ↦ (j : ℝ) * mbpCondExtinctProb a i j t) ∧
        (∑' j : ℕ, (j : ℝ) * mbpCondExtinctProb a i j t) =
          (i : ℝ) * mbpExtinctionProb a ^ i * mbpDecayBase a ^ t /
            (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) := by
    intro i hi t ht
    have hi0 : i ≠ 0 := by omega
    have hden_pos := mbpExtinctionProb_pow_sub_gt_zero ha hi ht
    have hd_pow : HasDerivWithinAt (fun u : ℝ ↦ (mbpPGF a t u) ^ i)
        ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpDecayBase a ^ t)
        (Icc (0 : ℝ) (mbpExtinctionProb a)) (mbpExtinctionProb a) := by
      have hp := (hasDerivWithinAt_mbpPGF_right_extinctionProb ha ht).pow i
      rw [mbpPGF_mbpExtinctionProb ha ht] at hp
      exact hp.congr_deriv (by ring)
    have hslope_lim : Tendsto
        (fun u : ℝ ↦ (mbpExtinctionProb a ^ i - (mbpPGF a t u) ^ i) / (mbpExtinctionProb a - u))
        (𝓝[<] (mbpExtinctionProb a))
        (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpDecayBase a ^ t)) := by
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp hd_pow
      have hid : Tendsto (fun u : ℝ ↦ u) (𝓝[<] (mbpExtinctionProb a))
          (𝓝[Icc (0 : ℝ) (mbpExtinctionProb a) \ {mbpExtinctionProb a}] (mbpExtinctionProb a)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((continuous_id.tendsto _).mono_left nhdsWithin_le_nhds)
          (Filter.mem_of_superset (Ioo_mem_nhdsLT hq0) fun u hu ↦ ⟨⟨hu.1.le, hu.2.le⟩, hu.2.ne⟩)
      refine (hs.comp hid).congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT hq0) fun u hu ↦ ?_)
      change slope (fun w : ℝ ↦ (mbpPGF a t w) ^ i) (mbpExtinctionProb a) u =
        (mbpExtinctionProb a ^ i - (mbpPGF a t u) ^ i) / (mbpExtinctionProb a - u)
      rw [slope_def_field, mbpPGF_mbpExtinctionProb ha ht]
      field_simp [(sub_pos.mpr hu.2).ne', sub_ne_zero.mpr hu.2.ne]; ring
    have h_quot_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
        Summable (fun j : ℕ ↦ mbpTransitionProb a i j t * mbpExtinctionProb a ^ j *
            ∑ m ∈ Finset.range j, s ^ m) ∧
          (mbpExtinctionProb a ^ i - (mbpPGF a t (mbpExtinctionProb a * s)) ^ i) /
            (1 - s) =
            ∑' j : ℕ, mbpTransitionProb a i j t * mbpExtinctionProb a ^ j *
              ∑ m ∈ Finset.range j, s ^ m := fun s hs ↦ by
      have hq_abs : |mbpExtinctionProb a| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
      have hqs_abs : |mbpExtinctionProb a * s| ≤ 1 := by
        rw [abs_mul, abs_of_pos hq0, abs_of_pos hs.1]
        exact (mul_le_of_le_one_right hq0.le hs.2.le).trans hq1
      have h1 := summable_mbpTransitionProb_mul_pow_ce ha i ht hq_abs
      have h2 := summable_mbpTransitionProb_mul_pow_ce ha i ht hqs_abs
      have hsub_s := (h1.sub h2).div_const (1 - s)
      have hcongr : (fun j : ℕ ↦ (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j -
          mbpTransitionProb a i j t * (mbpExtinctionProb a * s) ^ j) / (1 - s)) =
          fun j : ℕ ↦ mbpTransitionProb a i j t * mbpExtinctionProb a ^ j *
            ∑ m ∈ Finset.range j, s ^ m := by
        ext j
        have hgeom : (1 - s ^ j) / (1 - s) = ∑ m ∈ Finset.range j, s ^ m := by
          rw [div_eq_iff (sub_pos.mpr hs.2).ne']; linarith [geom_sum_mul s j]
        calc (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j -
              mbpTransitionProb a i j t * (mbpExtinctionProb a * s) ^ j) / (1 - s)
            = mbpTransitionProb a i j t * mbpExtinctionProb a ^ j * ((1 - s ^ j) / (1 - s)) := by
                rw [mul_pow]; ring
          _ = _ := by rw [hgeom]
      have hsumm_term : Summable (fun j : ℕ ↦ mbpTransitionProb a i j t * mbpExtinctionProb a ^ j *
          ∑ m ∈ Finset.range j, s ^ m) := hcongr ▸ hsub_s
      refine ⟨hsumm_term, ?_⟩
      calc (mbpExtinctionProb a ^ i - (mbpPGF a t (mbpExtinctionProb a * s)) ^ i) / (1 - s)
          = ((∑' j : ℕ, mbpTransitionProb a i j t * mbpExtinctionProb a ^ j) -
              (∑' j : ℕ, mbpTransitionProb a i j t * (mbpExtinctionProb a * s) ^ j)) / (1 - s) := by
              rw [tsum_mbpTransitionProb_mul_pow ha i ht hq_abs,
                tsum_mbpTransitionProb_mul_pow ha i ht hqs_abs, mbpPGF_mbpExtinctionProb ha ht]
        _ = (∑' j : ℕ, (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j -
              mbpTransitionProb a i j t * (mbpExtinctionProb a * s) ^ j)) / (1 - s) := by
              rw [h1.tsum_sub h2]
        _ = ∑' j : ℕ, (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j -
              mbpTransitionProb a i j t * (mbpExtinctionProb a * s) ^ j) / (1 - s) :=
              tsum_div_const.symm
        _ = _ := by rw [hcongr]
    have hslope_s : Tendsto (fun s : ℝ ↦
        (mbpExtinctionProb a ^ i - (mbpPGF a t (mbpExtinctionProb a * s)) ^ i) / (1 - s))
        (𝓝[<] 1) (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ i * mbpDecayBase a ^ t)) := by
      have hmap : Tendsto (fun s : ℝ ↦ mbpExtinctionProb a * s) (𝓝[<] 1)
          (𝓝[<] (mbpExtinctionProb a)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa using (tendsto_const_nhds (x := mbpExtinctionProb a)).mul
            ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
        · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
          exact mul_lt_of_lt_one_right hq0 hs
      have hprod := (hslope_lim.comp hmap).const_mul (mbpExtinctionProb a)
      have hval : mbpExtinctionProb a *
            ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpDecayBase a ^ t) =
          (i : ℝ) * mbpExtinctionProb a ^ i * mbpDecayBase a ^ t := by
        have hi_eq : mbpExtinctionProb a ^ i =
            mbpExtinctionProb a * mbpExtinctionProb a ^ (i - 1) := by
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
        rw [hi_eq]; ring
      rw [hval] at hprod
      refine hprod.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ ?_)
      change mbpExtinctionProb a *
          ((mbpExtinctionProb a ^ i - (mbpPGF a t (mbpExtinctionProb a * s)) ^ i) /
            (mbpExtinctionProb a - mbpExtinctionProb a * s)) = _
      have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
      field_simp [hq0.ne', h1s]
    have hfin_le : ∀ F : Finset ℕ,
        ∑ j ∈ F, (j : ℝ) * (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j) ≤
          (i : ℝ) * mbpExtinctionProb a ^ i * mbpDecayBase a ^ t := fun F ↦ by
      have hlim : Tendsto (fun s : ℝ ↦ ∑ j ∈ F,
          mbpTransitionProb a i j t * mbpExtinctionProb a ^ j *
            ∑ m ∈ Finset.range j, s ^ m) (𝓝[<] 1)
          (𝓝 (∑ j ∈ F, (j : ℝ) * (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j))) := by
        have hc : Continuous (fun s : ℝ ↦ ∑ j ∈ F,
            mbpTransitionProb a i j t * mbpExtinctionProb a ^ j *
              ∑ m ∈ Finset.range j, s ^ m) :=
          continuous_finsetSum F fun j _ ↦
            continuous_const.mul (continuous_finsetSum _ fun m _ ↦ continuous_pow m)
        have heval : (∑ j ∈ F, mbpTransitionProb a i j t * mbpExtinctionProb a ^ j *
            ∑ _m ∈ Finset.range j, (1 : ℝ) ^ _m) =
            ∑ j ∈ F, (j : ℝ) * (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j) :=
          Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
        rw [← heval]
        exact (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hlim hslope_s ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [(h_quot_eq s hs).2]
      exact (h_quot_eq s hs).1.sum_le_tsum F fun j _ ↦
        mul_nonneg (mul_nonneg (mbpTransitionProb_nonneg _ _ _ _) (pow_nonneg hq0.le j))
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1.le _)
    have hsumm_num : Summable (fun j : ℕ ↦
        (j : ℝ) * (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j)) :=
      summable_of_sum_le (fun j ↦ mul_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (mbpTransitionProb_nonneg _ _ _ _) (pow_nonneg hq0.le j))) hfin_le
    have htsum_num : (∑' j : ℕ, (j : ℝ) * (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j)) =
        (i : ℝ) * mbpExtinctionProb a ^ i * mbpDecayBase a ^ t := by
      refine le_antisymm (hsumm_num.tsum_le_of_sum_le hfin_le) ?_
      refine le_of_tendsto hslope_s ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [(h_quot_eq s hs).2]
      refine (h_quot_eq s hs).1.tsum_le_tsum (fun j ↦ ?_) hsumm_num
      have hgeom_le : ∑ m ∈ Finset.range j, s ^ m ≤ (j : ℝ) := by
        calc ∑ m ∈ Finset.range j, s ^ m
            ≤ ∑ _m ∈ Finset.range j, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ pow_le_one₀ hs.1.le hs.2.le
          _ = (j : ℝ) := by simp
      linarith [mul_le_mul_of_nonneg_left hgeom_le
        (mul_nonneg (mbpTransitionProb_nonneg a i j t) (pow_nonneg hq0.le j))]
    have hcongr_cond : (fun j : ℕ ↦ (j : ℝ) * mbpCondExtinctProb a i j t) =
        fun j : ℕ ↦ ((j : ℝ) * (mbpTransitionProb a i j t * mbpExtinctionProb a ^ j)) /
          (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) := by
      ext j; rcases eq_or_ne j 0 with rfl | hj
      · simp
      · simp only [mbpCondExtinctProb_def, hi0, hj, or_self, ↓reduceIte]; ring
    rw [hcongr_cond]
    refine ⟨hsumm_num.div_const _, ?_⟩
    rw [tsum_div_const, htsum_num]
  have hcond_lim : ∀ i ≥ 1, Tendsto
      (fun t : ℝ ↦ ∑' j : ℕ, (j : ℝ) * mbpCondExtinctProb a i j t) atTop
      (𝓝 (mbpExtinctionProb a / mbpAsymptoticFactor a 0)) := by
    intro i hi
    have hi0 : i ≠ 0 := by omega
    have hden_lim :=
      (tendsto_const_nhds (x := (i : ℝ) * mbpExtinctionProb a ^ i)).div
        (hA_lim0.mul (tendsto_sum_const_pow_range_ce ha i))
        (mul_ne_zero hA0_pos.ne' (mul_ne_zero (Nat.cast_ne_zero.mpr hi0) (pow_ne_zero _ hq0.ne')))
    have hval : ((i : ℝ) * mbpExtinctionProb a ^ i) /
          (mbpAsymptoticFactor a 0 * ((i : ℝ) * mbpExtinctionProb a ^ (i - 1))) =
        mbpExtinctionProb a / mbpAsymptoticFactor a 0 := by
      have hiq : mbpExtinctionProb a ^ i =
          mbpExtinctionProb a ^ (i - 1) * mbpExtinctionProb a := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      rw [hiq]
      field_simp [Nat.cast_ne_zero.mpr hi0, pow_ne_zero (i - 1) hq0.ne', hA0_pos.ne']
    rw [hval] at hden_lim
    refine hden_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(hmean_cond i hi t ht).2]
    have h0 := lemma1_noncritical ha ht le_rfl zero_lt_one
    rw [mbpRemainder_def] at h0
    rw [mbpTransitionProb_zero_right_eq_pow_ce ha i ht,
      pow_sub_pow_eq_mul_sum_ce (mbpExtinctionProb a) (mbpPGF a t 0) i,
      show mbpExtinctionProb a - mbpPGF a t 0 =
        mbpAsymptoticFactorTime a t 0 * mbpDecayBase a ^ t by linarith]
    have hβ_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
    simp only [Pi.div_apply]
    field_simp [hβ_ne]
  have hd_V1 : HasDerivWithinAt (mbpYaglomPGF a) (mbpExtinctionProb a / mbpAsymptoticFactor a 0)
      (Iic (1 : ℝ)) 1 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hlog := hasMQPLogCondition_of_hasXLogXCondition har hx
    have hdiv := (tendsto_mbpAsymptoticFactor_div_sub_nhdsLT ha hnc hlog).const_mul
      (mbpExtinctionProb a / mbpAsymptoticFactor a 0)
    rw [mul_one] at hdiv
    have hmap : Tendsto (fun s : ℝ ↦ mbpExtinctionProb a * s) (𝓝[<] 1)
        (𝓝[<] (mbpExtinctionProb a)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using (tendsto_const_nhds (x := mbpExtinctionProb a)).mul
          ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
      · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 1)
        exact mul_lt_of_lt_one_right hq0 hs
    have hcomp := hdiv.comp hmap
    have hV1 : mbpYaglomPGF a 1 = 1 := (hasSum_mbpYaglomProb ha hnc hx).2
    have hT10_V := (theorem10 ha hnc hx).2.2.1
    rw [show (𝓝[Iic (1 : ℝ) \ {1}] (1 : ℝ)) = 𝓝[<] (1 : ℝ) by
      congr 1; ext s; simp [lt_iff_le_and_ne]]
    refine hcomp.congr' (Filter.mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun s hs ↦ ?_)
    change mbpExtinctionProb a / mbpAsymptoticFactor a 0 *
        (mbpAsymptoticFactor a (mbpExtinctionProb a * s) /
          (mbpExtinctionProb a - mbpExtinctionProb a * s)) =
      slope (mbpYaglomPGF a) 1 s
    rw [slope_def_field, hV1, hT10_V s ⟨hs.1.le, hs.2⟩]
    have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs.2).ne'
    have hq1s : mbpExtinctionProb a - mbpExtinctionProb a * s = mbpExtinctionProb a * (1 - s) := by
      ring
    rw [hq1s]
    field_simp [hq0.ne', hA0_pos.ne', h1s, sub_ne_zero.mpr hs.2.ne]
    ring
  have hhasSum_mean : HasSum (fun j : ℕ ↦ (j : ℝ) * mbpYaglomProb a j)
      (mbpExtinctionProb a / mbpAsymptoticFactor a 0) := by
    have hν_nn : ∀ j : ℕ, 0 ≤ mbpYaglomProb a j := fun j ↦ by
      rw [mbpYaglomProb_def]
      exact div_nonneg (mul_nonneg (mbpRatioLimit_nonneg ha j) (pow_nonneg hq0.le j))
        (mbpRatioPGF_extinctionProb_eq ha hnc hx).2.le
    have hslope_V := hasDerivWithinAt_iff_tendsto_slope.mp hd_V1
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[<] 1) (𝓝[Iic (1 : ℝ) \ {1}] 1) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun s (hs : s < 1) ↦ ⟨hs.le, hs.ne⟩)
    have hslope_lt : Tendsto (fun s : ℝ ↦ (1 - mbpYaglomPGF a s) / (1 - s)) (𝓝[<] 1)
        (𝓝 (mbpExtinctionProb a / mbpAsymptoticFactor a 0)) := by
      refine (hslope_V.comp hid).congr' (eventually_mem_nhdsWithin.mono fun s (hs : s < 1) ↦ ?_)
      change slope (mbpYaglomPGF a) 1 s = (1 - mbpYaglomPGF a s) / (1 - s)
      rw [slope_def_field, (hasSum_mbpYaglomProb ha hnc hx).2]
      field_simp [sub_ne_zero.mpr hs.ne]; ring
    have hquot_eq : ∀ s ∈ Ioo (0 : ℝ) 1,
        Summable (fun j : ℕ ↦ mbpYaglomProb a j * ∑ m ∈ Finset.range j, s ^ m) ∧
          (1 - mbpYaglomPGF a s) / (1 - s) =
            ∑' j : ℕ, mbpYaglomProb a j * ∑ m ∈ Finset.range j, s ^ m := fun s hs ↦ by
      have h1 := (hasSum_mbpYaglomProb ha hnc hx).1
      have hs' := (theorem10 ha hnc hx).2.1 s ⟨hs.1.le, hs.2.le⟩
      have hsub := (h1.summable.sub hs'.summable).div_const (1 - s)
      have hcongr : (fun j : ℕ ↦ (mbpYaglomProb a j - mbpYaglomProb a j * s ^ j) / (1 - s)) =
          fun j : ℕ ↦ mbpYaglomProb a j * ∑ m ∈ Finset.range j, s ^ m := by
        ext j
        have hgeom : (1 - s ^ j) / (1 - s) = ∑ m ∈ Finset.range j, s ^ m := by
          rw [div_eq_iff (sub_pos.mpr hs.2).ne']; linarith [geom_sum_mul s j]
        calc (mbpYaglomProb a j - mbpYaglomProb a j * s ^ j) / (1 - s)
            = mbpYaglomProb a j * ((1 - s ^ j) / (1 - s)) := by ring
          _ = _ := by rw [hgeom]
      refine ⟨hcongr ▸ hsub, ?_⟩
      calc (1 - mbpYaglomPGF a s) / (1 - s)
          = ((∑' j : ℕ, mbpYaglomProb a j) - ∑' j : ℕ, mbpYaglomProb a j * s ^ j) / (1 - s) := by
              rw [h1.tsum_eq, hs'.tsum_eq]
        _ = (∑' j : ℕ, (mbpYaglomProb a j - mbpYaglomProb a j * s ^ j)) / (1 - s) := by
              rw [h1.summable.tsum_sub hs'.summable]
        _ = ∑' j : ℕ, (mbpYaglomProb a j - mbpYaglomProb a j * s ^ j) / (1 - s) :=
              tsum_div_const.symm
        _ = _ := by rw [hcongr]
    have hfin_le : ∀ F : Finset ℕ,
        ∑ j ∈ F, (j : ℝ) * mbpYaglomProb a j ≤
          mbpExtinctionProb a / mbpAsymptoticFactor a 0 := fun F ↦ by
      have hlim : Tendsto (fun s : ℝ ↦ ∑ j ∈ F, mbpYaglomProb a j * ∑ m ∈ Finset.range j, s ^ m)
          (𝓝[<] 1) (𝓝 (∑ j ∈ F, (j : ℝ) * mbpYaglomProb a j)) := by
        have hc : Continuous (fun s : ℝ ↦ ∑ j ∈ F,
            mbpYaglomProb a j * ∑ m ∈ Finset.range j, s ^ m) :=
          continuous_finsetSum F fun j _ ↦
            continuous_const.mul (continuous_finsetSum _ fun m _ ↦ continuous_pow m)
        have heval : (∑ j ∈ F, mbpYaglomProb a j * ∑ _m ∈ Finset.range j, (1 : ℝ) ^ _m) =
            ∑ j ∈ F, (j : ℝ) * mbpYaglomProb a j :=
          Finset.sum_congr rfl fun j _ ↦ by simp [mul_comm]
        rw [← heval]
        exact (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hlim hslope_lt ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [(hquot_eq s hs).2]
      exact (hquot_eq s hs).1.sum_le_tsum F fun j _ ↦
        mul_nonneg (hν_nn j) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hs.1.le _)
    have hsumm : Summable (fun j : ℕ ↦ (j : ℝ) * mbpYaglomProb a j) :=
      summable_of_sum_le (fun j ↦ mul_nonneg (Nat.cast_nonneg _) (hν_nn j)) hfin_le
    have htsum_eq : (∑' j : ℕ, (j : ℝ) * mbpYaglomProb a j) =
        mbpExtinctionProb a / mbpAsymptoticFactor a 0 := by
      refine le_antisymm (hsumm.tsum_le_of_sum_le hfin_le) ?_
      refine le_of_tendsto hslope_lt ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [(hquot_eq s hs).2]
      refine (hquot_eq s hs).1.tsum_le_tsum (fun j ↦ ?_) hsumm
      have hgeom_le : ∑ m ∈ Finset.range j, s ^ m ≤ (j : ℝ) := by
        calc ∑ m ∈ Finset.range j, s ^ m
            ≤ ∑ _m ∈ Finset.range j, (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ pow_le_one₀ hs.1.le hs.2.le
          _ = (j : ℝ) := by simp
      linarith [mul_le_mul_of_nonneg_left hgeom_le (hν_nn j)]
    exact htsum_eq ▸ hsumm.hasSum
  exact ⟨hcond_lim, hd_V1, hhasSum_mean⟩

/-- Invariance of the Yaglom limit (`main.tex` lines 794–803):
1. Generating-function invariance: for all $t \ge 0$ and $s \in [0, 1)$,
   $\beta^t \mathcal{V}(s) = \mathcal{V}(F(t; qs) / q) - \mathcal{V}(F(t; 0) / q)$;
2. Dual-MBP $\beta^t$-invariance of $\{\nu_j\}$: for all $t \ge 0$ and $j \ge 1$,
   $\beta^t \nu_j = \sum_{k=1}^\infty \nu_k q^{j - k} P_{kj}(t)$;
3. Uniqueness up to a multiplicative constant among $\beta^t$-invariant non-negative measures
   with non-zero support on $\mathcal{S} = \{1, 2, \dots\}$ for the dual MBP. -/
theorem mbpYaglomPGF_invariance_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hx : HasXLogXCondition a) :
    (∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      mbpDecayBase a ^ t * mbpYaglomPGF a s =
        mbpYaglomPGF a (mbpPGF a t (mbpExtinctionProb a * s) / mbpExtinctionProb a) -
          mbpYaglomPGF a (mbpPGF a t 0 / mbpExtinctionProb a)) ∧
      (∀ t ≥ 0, ∀ j : ℕ, 1 ≤ j →
        Summable (fun k : ℕ ↦ mbpYaglomProb a k *
          (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t)) ∧
        mbpDecayBase a ^ t * mbpYaglomProb a j =
          ∑' k : ℕ, mbpYaglomProb a k *
            (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t)) ∧
      (∀ u : ℕ → ℝ, u 0 = 0 → (∀ j : ℕ, 1 ≤ j → 0 ≤ u j) → (∃ j : ℕ, 1 ≤ j ∧ 0 < u j) →
        (∀ t ≥ 0, ∀ j : ℕ, 1 ≤ j →
          Summable (fun k : ℕ ↦ u k *
            (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t)) ∧
          mbpDecayBase a ^ t * u j =
            ∑' k : ℕ, u k *
              (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t)) →
        ∃ c > 0, ∀ j : ℕ, u j = c * mbpYaglomProb a j) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq1 : mbpExtinctionProb a ≤ 1 := mbpExtinctionProb_le_one har
  have hMq_pos : 0 < mbpRatioPGF a (mbpExtinctionProb a) :=
    (mbpRatioPGF_extinctionProb_eq ha hnc hx).2
  have hfeq_V : ∀ t ≥ 0, ∀ s ∈ Ico (0 : ℝ) 1,
      mbpDecayBase a ^ t * mbpYaglomPGF a s =
        mbpYaglomPGF a (mbpPGF a t (mbpExtinctionProb a * s) / mbpExtinctionProb a) -
          mbpYaglomPGF a (mbpPGF a t 0 / mbpExtinctionProb a) := by
    intro t ht s hs
    have hqs_nn : 0 ≤ mbpExtinctionProb a * s := mul_nonneg hq0.le hs.1
    have hqs_lt1 : mbpExtinctionProb a * s < 1 :=
      (mul_lt_of_lt_one_right hq0 hs.2).trans_le hq1
    have h5 := theorem5_functional_eq ha ht hqs_nn hqs_lt1
    rw [mbpYaglomPGF_def, mbpYaglomPGF_def, mbpYaglomPGF_def,
      mul_div_cancel₀ _ hq0.ne', mul_div_cancel₀ _ hq0.ne', h5]
    ring
  have hinv_ν : ∀ t ≥ 0, ∀ j : ℕ, 1 ≤ j →
      Summable (fun k : ℕ ↦ mbpYaglomProb a k *
        (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t)) ∧
      mbpDecayBase a ^ t * mbpYaglomProb a j =
        ∑' k : ℕ, mbpYaglomProb a k *
          (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t) := by
    intro t ht j hj
    have h5 := theorem5_invariant_eq ha ht hj
    have hcongr : (fun k : ℕ ↦ mbpYaglomProb a k *
        (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t)) =
        fun k : ℕ ↦ (mbpExtinctionProb a ^ j / mbpRatioPGF a (mbpExtinctionProb a)) *
          (mbpRatioLimit a k * mbpTransitionProb a k j t) := by
      ext k
      rw [mbpYaglomProb_def, zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast]
      field_simp [hq0.ne', hMq_pos.ne']
    rw [hcongr]
    refine ⟨h5.1.mul_left _, ?_⟩
    rw [tsum_mul_left, ← h5.2, mbpYaglomProb_def]
    ring
  refine ⟨hfeq_V, hinv_ν, fun u hu0 hu_nn ⟨j₀, hj₀, hj₀_pos⟩ hu_inv ↦ ?_⟩
  let m : ℕ → ℝ := fun j ↦ u j * (mbpExtinctionProb a)⁻¹ ^ j
  have hm_lam : IsLambdaInvariantMeasure a (mbpStateDecayParam a) m := by
    rw [isLambdaInvariantMeasure_iff]
    refine ⟨by simp [m, hu0],
      fun j hj ↦ mul_nonneg (hu_nn j hj) (pow_nonneg (inv_nonneg.mpr hq0.le) j),
      ⟨j₀, hj₀, mul_pos hj₀_pos (pow_pos (inv_pos.mpr hq0) j₀)⟩, fun t ht j hj ↦ ?_⟩
    have hlog_nonpos : Real.log (mbpDecayBase a) ≤ 0 :=
      Real.log_nonpos (mbpDecayBase_pos a).le (mbpDecayBase_le_one ha)
    have hexp_lam : Real.exp (-mbpStateDecayParam a * t) = mbpDecayBase a ^ t := by
      rw [mbpStateDecayParam_def, abs_of_nonpos hlog_nonpos, neg_neg,
        Real.rpow_def_of_pos (mbpDecayBase_pos a)]
    have hcongr : (fun k : ℕ ↦ m k * mbpTransitionProb a k j t) =
        fun k : ℕ ↦ (mbpExtinctionProb a)⁻¹ ^ j *
          (u k * (mbpExtinctionProb a ^ ((j : ℤ) - (k : ℤ)) * mbpTransitionProb a k j t)) := by
      ext k
      dsimp only [m]
      rw [zpow_sub₀ hq0.ne', zpow_natCast, zpow_natCast, inv_pow, inv_pow]
      field_simp [hq0.ne']
    have hi := hu_inv t ht j hj
    rw [hcongr, hexp_lam]
    refine ⟨hi.1.mul_left _, ?_⟩
    rw [tsum_mul_left, ← hi.2]
    dsimp only [m]; ring
  obtain ⟨hm1_pos, hm_eq⟩ := eq_const_mul_mbpRatioLimit_of_isLambdaInvariantMeasure ha hm_lam
  refine ⟨m 1 * mbpRatioPGF a (mbpExtinctionProb a), mul_pos hm1_pos hMq_pos, fun j ↦ ?_⟩
  have heq := hm_eq j
  dsimp only [m] at heq
  rw [mbpYaglomProb_def]
  have h1 : u j = (m 1 * mbpRatioLimit a j) * mbpExtinctionProb a ^ j := by
    have := congrArg (· * mbpExtinctionProb a ^ j) heq
    rwa [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero j hq0.ne'), mul_one] at this
  rw [h1]
  field_simp [hMq_pos.ne']

end YaglomMeanAndInvariance

/-! ### 4. Eq. (3.12) & Theorem 11 (Critical conditioned finite-extinction limit) -/

section CriticalConditionedExtinction

/-- Critical conditioned finite-extinction asymptotic (Eq. (3.12)): under
`HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`, for every $i \ge 1$ and
$s \in (0, 1)$, $\mathcal{V}_i(t; s) \sim 1 - \frac{R(t; s)}{q(t)}$ as $t \to +\infty$. -/
theorem isEquivalent_mbpCondExtinctPGF_critical {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {i : ℕ} (hi : 1 ≤ i) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (fun t : ℝ ↦ mbpCondExtinctPGF a i t s) ~[atTop]
      (fun t : ℝ ↦ 1 - mbpRemainder a t s / mbpSurvivalProb a t) := by
  obtain ⟨hq1, _⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith, hs1.le⟩
  have hsum_num : Tendsto (fun t : ℝ ↦
      ∑ r ∈ Finset.range i, (mbpPGF a t s) ^ r * (mbpPGF a t 0) ^ (i - 1 - r))
      atTop (𝓝 (i : ℝ)) := by
    have h1 := tendsto_finsetSum (Finset.range i) fun r _ ↦
      ((tendsto_mbpPGF_atTop ha hs0.le hs1).pow r).mul
        ((tendsto_mbpPGF_atTop ha le_rfl zero_lt_one).pow (i - 1 - r))
    simpa [hq1] using h1
  have hsum_den : Tendsto (fun t : ℝ ↦
      ∑ r ∈ Finset.range i, (mbpPGF a t 0) ^ r)
      atTop (𝓝 (i : ℝ)) := by
    have h1 := tendsto_finsetSum (Finset.range i) fun r _ ↦
      (tendsto_mbpPGF_atTop ha le_rfl zero_lt_one).pow r
    simpa [hq1] using h1
  have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_lim : Tendsto (fun t : ℝ ↦
      (∑ r ∈ Finset.range i, (mbpPGF a t s) ^ r * (mbpPGF a t 0) ^ (i - 1 - r)) /
        (∑ r ∈ Finset.range i, (mbpPGF a t 0) ^ r)) atTop (𝓝 1) := by
    have hdiv := hsum_num.div hsum_den hi_ne
    rw [div_self hi_ne] at hdiv
    exact hdiv
  refine Asymptotics.isEquivalent_of_tendsto_one (hfac_lim.congr' ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  simp only [Pi.div_apply]
  rw [(mbpCondExtinctPGF_eq ha hi ht.le habs).1, hq1, one_mul, one_pow]
  have hpow_fac : ∀ k : ℕ, ∀ x y : ℝ, x ^ k - y ^ k =
      (x - y) * ∑ r ∈ Finset.range k, x ^ r * y ^ (k - 1 - r) := by
    intro k; induction k with
    | zero => intro x y; simp
    | succ m ih =>
      intro x y
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      have hcongr : ∑ r ∈ Finset.range m, x ^ r * y ^ (m - r) =
          y * ∑ r ∈ Finset.range m, x ^ r * y ^ (m - 1 - r) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_range] at hr
        rw [show m - r = (m - 1 - r) + 1 by omega, pow_succ]; ring
      rw [hcongr]
      have ihm := ih x y
      calc x ^ (m + 1) - y ^ (m + 1)
          = y * (x ^ m - y ^ m) + (x - y) * x ^ m := by ring
        _ = y * ((x - y) * ∑ r ∈ Finset.range m, x ^ r * y ^ (m - 1 - r)) + (x - y) * x ^ m := by
            rw [ihm]
        _ = (x - y) * (y * (∑ r ∈ Finset.range m, x ^ r * y ^ (m - 1 - r)) + x ^ m) := by ring
  have hden_fac : (1 : ℝ) - (mbpPGF a t 0) ^ i =
      (1 - mbpPGF a t 0) * ∑ r ∈ Finset.range i, (mbpPGF a t 0) ^ r := by
    have h := hpow_fac i (mbpPGF a t 0) 1
    simp_rw [one_pow, mul_one] at h
    linear_combination -h
  have hF0_lt1 : mbpPGF a t 0 < 1 := mbpPGF_lt_one_of_lt_one ha ht.le le_rfl zero_lt_one
  have hF0_nn : 0 ≤ mbpPGF a t 0 := mbpPGF_nonneg ha.isMarkovBranchingRates t ⟨le_rfl, zero_le_one⟩
  have hFs_gt0 : mbpPGF a t 0 < mbpPGF a t s := by
    have := isFiniteMeasure_mbpSingleMeasure ha.isMarkovBranchingRates t
    rw [mbpPGF_eq_tsum ha.isMarkovBranchingRates t (by norm_num),
      mbpPGF_eq_tsum ha.isMarkovBranchingRates t habs]
    have hsum : ∀ x, |x| ≤ 1 → Summable (fun j : ℕ ↦ mbpTransitionProb a 1 j t * x ^ j) :=
      fun x hx ↦ by
        simpa [mbpTransitionProb_def, mbpTransitionMeasure_one_ancestor] using
          (TauCeti.Probability.hasSum_pgf (mbpSingleMeasure a t) hx).summable
    exact (hsum 0 (by norm_num)).tsum_lt_tsum (i := 1) (fun j ↦ by
      rcases j with _ | k
      · simp
      · rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
        exact mul_nonneg (mbpTransitionProb_nonneg a 1 _ t) (pow_nonneg hs0.le _))
      (by simp [mul_pos (mbpTransitionProb_pos ha le_rfl 1 ht) hs0]) (hsum s habs)
  have hq_pos : 0 < mbpSurvivalProb a t := by rw [mbpSurvivalProb_def, hq1]; linarith
  have h1s_pos : 0 < 1 - mbpRemainder a t s / mbpSurvivalProb a t := by
    rw [sub_pos, div_lt_one hq_pos, mbpRemainder_def, mbpSurvivalProb_def, hq1]
    linarith
  have hsum0_pos : 0 < ∑ r ∈ Finset.range i, (mbpPGF a t 0) ^ r := by
    refine Finset.sum_pos' (fun r _ ↦ pow_nonneg hF0_nn r)
      ⟨0, Finset.mem_range.mpr hi, by simp⟩
  have hnum_diff : mbpPGF a t s - mbpPGF a t 0 =
      mbpSurvivalProb a t * (1 - mbpRemainder a t s / mbpSurvivalProb a t) := by
    rw [mbpSurvivalProb_def, mbpRemainder_def, hq1]
    field_simp [hq_pos.ne']; ring
  have hdiff_pos : 0 < mbpSurvivalProb a t - mbpRemainder a t s := by
    rw [mbpSurvivalProb_def, mbpRemainder_def, hq1]; linarith
  rw [hpow_fac i, hden_fac, hnum_diff]
  have h1F0 : 1 - mbpPGF a t 0 = mbpSurvivalProb a t := by rw [mbpSurvivalProb_def, hq1]
  rw [h1F0]
  field_simp [hq_pos.ne', h1s_pos.ne', hsum0_pos.ne', hdiff_pos.ne']

private lemma hasFPowerSeriesOnBall_mbpRatioPGF {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) :
    HasFPowerSeriesOnBall (mbpRatioPGF a) (FormalMultilinearSeries.ofScalars ℝ (mbpRatioLimit a))
      0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℝ (mbpRatioLimit a)
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt1 : (r : ℝ) < 1 := by exact_mod_cast hr
    refine p.le_radius_of_summable_norm ?_
    refine (summable_mbpRatioLimit_mul_pow ha r.2 hr_lt1).congr fun j ↦ ?_
    simp [p, Real.norm_of_nonneg (mbpRatioLimit_nonneg ha j)]
  refine ⟨hp_rad, one_pos, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, ENNReal.ofReal_lt_one] at hy
  have habs : Summable (fun j : ℕ ↦ ‖mbpRatioLimit a j * y ^ j‖) := by
    have hsm := summable_mbpRatioLimit_mul_pow ha (abs_nonneg y) hy
    refine hsm.congr fun j ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (mbpRatioLimit_nonneg ha j)]
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
    mbpRatioPGF_def, mul_comm] using habs.of_norm.hasSum

private lemma analyticAt_mbpInfinitesimalPGF {a : ℕ → ℝ} (ha : IsMarkovBranchingRates a) :
    AnalyticAt ℝ (mbpInfinitesimalPGF a) 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hp_rad : (1 : ℝ≥0∞) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hr_abs : |(r : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (NNReal.coe_nonneg r)]; exact hr_lt1.le
    refine p.le_radius_of_summable_norm ?_
    have hsum := summable_mbpInfinitesimalPGF ha (s := (r : ℝ)) hr_abs
    refine hsum.abs.congr fun j ↦ ?_
    simp [p, abs_mul, abs_pow]
  have hfps : HasFPowerSeriesOnBall (mbpInfinitesimalPGF a) p 0 1 := by
    refine ⟨hp_rad, one_pos, fun {y} hy ↦ ?_⟩
    rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs,
      ENNReal.ofReal_lt_one] at hy
    simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add,
      mbpInfinitesimalPGF_apply, mul_comm] using (summable_mbpInfinitesimalPGF ha hy.le).hasSum
  exact ⟨p, 1, hfps⟩

private lemma contDiffAt_mbpIntegralTransform_zero {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (n : ℕ) : ContDiffAt ℝ (n : ℕ∞ω) (mbpIntegralTransform a) 0 := by
  have har := ha.isMarkovBranchingRates
  let g : ℝ → ℝ := fun x ↦ 1 / mbpInfinitesimalPGF a x
  have hana_inv : AnalyticAt ℝ g 0 :=
    ((analyticAt_mbpInfinitesimalPGF har).inv
      (by rw [mbpInfinitesimalPGF_zero]; exact har.a_zero_pos.ne')).congr
      (Filter.Eventually.of_forall fun x ↦ (one_div _).symm)
  have hc_inv : ContDiffAt ℝ (n : ℕ∞ω) g 0 := hana_inv.contDiffAt.of_le le_top
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff.mp (hc_inv.eventually (by simp))
  have hcont_f : ContinuousAt (mbpInfinitesimalPGF a) 0 :=
    (continuousOn_mbpInfinitesimalPGF har).continuousAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨r₂, hr₂_pos, hr₂_ne⟩ := Metric.eventually_nhds_iff.mp
    (hcont_f.eventually_ne (by rw [mbpInfinitesimalPGF_zero]; exact har.a_zero_pos.ne'))
  let ε : ℝ := min r r₂
  have hε_pos : 0 < ε := lt_min hr_pos hr₂_pos
  have hcont_g : ContinuousOn g (Ioo (-ε) ε) :=
    fun x hx ↦ (hr_ball (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_le
        (min_le_left _ _))).continuousAt.continuousWithinAt
  have hd_on : ∀ x ∈ Ioo (-ε) ε, HasDerivAt (mbpIntegralTransform a) (g x) x := fun x hx ↦ by
    have huIcc : uIcc (0 : ℝ) x ⊆ Ioo (-ε) ε := by
      intro u hu
      rcases le_total 0 x with hx0 | hx0
      · rw [uIcc_of_le hx0] at hu
        exact ⟨by linarith [hu.1], hu.2.trans_lt hx.2⟩
      · rw [uIcc_of_ge hx0] at hu
        exact ⟨hx.1.trans_le hu.1, by linarith [hu.2]⟩
    have hint : IntervalIntegrable g volume 0 x := (hcont_g.mono huIcc).intervalIntegrable
    have hdr := intervalIntegral.integral_hasDerivAt_right hint
      (hcont_g.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hcont_g.continuousAt (isOpen_Ioo.mem_nhds hx))
    exact hdr.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ mbpIntegralTransform_def a u)
  have hdiff : DifferentiableOn ℝ (mbpIntegralTransform a) (Ioo (-ε) ε) :=
    fun x hx ↦ (hd_on x hx).differentiableAt.differentiableWithinAt
  have hderiv_eq : EqOn (deriv (mbpIntegralTransform a)) g (Ioo (-ε) ε) :=
    fun x hx ↦ (hd_on x hx).deriv
  have hcd_on : ContDiffOn ℝ (n : ℕ∞ω) (mbpIntegralTransform a) (Ioo (-ε) ε) := by
    cases n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hdiff.continuousOn
    | succ m =>
      rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
      refine ⟨hdiff, fun hm ↦ by simp at hm, ?_⟩
      refine ContDiffOn.congr (fun x hx ↦ (hr_ball (by
        rw [Real.dist_eq, sub_zero]
        exact (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans_le
          (min_le_left _ _))).of_le (by exact_mod_cast Nat.le_succ m) |>.contDiffWithinAt)
        hderiv_eq
  exact hcd_on.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith, hε_pos⟩)

/-- Taylor coefficient relation (`main.tex` Eq. (3.13) / (2.4)): under
`HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`, for every $j \in \mathbb{N}$,
$\mathbf{m}_j = \mu_j / a_0$, and $\sum_{j=0}^\infty \mathbf{m}_j s^j = \mathcal{M}(s)$ for all
$s \in [0, 1)$. -/
theorem mbpIntegralTransformCoeff_eq {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L) :
    (∀ j : ℕ, mbpIntegralTransformCoeff a j = mbpRatioLimit a j / a 0) ∧
      ∀ s ∈ Ico (0 : ℝ) 1,
        HasSum (fun j : ℕ ↦ mbpIntegralTransformCoeff a j * s ^ j) (mbpIntegralTransform a s) := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨_hq1, hcrit⟩ :=
    mbpExtinctionProb_eq_one_and_isCriticalMBP_of_hasCriticalRegularVariation ha hrv
  have hfps := hasFPowerSeriesOnBall_mbpRatioPGF ha
  have hana : AnalyticAt ℝ (mbpRatioPGF a) 0 := ⟨_, 1, hfps⟩
  have hp_eq := hana.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps.hasFPowerSeriesAt
  have hM_eq_on : EqOn (mbpRatioPGF a) (fun s : ℝ ↦ a 0 * mbpIntegralTransform a s) (Ico 0 1) :=
    fun s hs ↦ theorem7 ha hrv hs.1 hs.2
  have hcoeff : ∀ j : ℕ, mbpIntegralTransformCoeff a j = mbpRatioLimit a j / a 0 := by
    intro j
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hid_rat : iteratedDeriv j (mbpRatioPGF a) 0 =
          (j.factorial : ℝ) * mbpRatioLimit a j := by
        have h1 := congrArg (fun p ↦ (p j) (fun _ : Fin j ↦ (1 : ℝ))) hp_eq
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one] at h1
        exact ((div_eq_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))).mp h1).trans
          (mul_comm _ _)
      have hcd_rat : ContDiffAt ℝ (j : ℕ∞ω) (mbpRatioPGF a) 0 := hana.contDiffAt.of_le le_top
      have hcd_M : ContDiffAt ℝ (j : ℕ∞ω) (mbpIntegralTransform a) 0 :=
        contDiffAt_mbpIntegralTransform_zero ha j
      have hcd_aM : ContDiffAt ℝ (j : ℕ∞ω) (fun s : ℝ ↦ a 0 * mbpIntegralTransform a s) 0 :=
        contDiffAt_const.mul hcd_M
      have hiter_eq : iteratedDeriv j (mbpRatioPGF a) 0 =
          a 0 * iteratedDeriv j (mbpIntegralTransform a) 0 := by
        rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico (0 : ℝ) 1) hcd_rat
              ⟨le_rfl, zero_lt_one⟩,
          iteratedDerivWithin_congr hM_eq_on ⟨le_rfl, zero_lt_one⟩,
          iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ico (0 : ℝ) 1) hcd_aM
              ⟨le_rfl, zero_lt_one⟩,
          iteratedDeriv_const_mul (a 0) hcd_M]
      have h_eq : a 0 * iteratedDeriv j (mbpIntegralTransform a) 0 =
          (j.factorial : ℝ) * mbpRatioLimit a j := hiter_eq.symm.trans hid_rat
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      rw [mbpIntegralTransformCoeff_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hj),
        div_eq_div_iff hj_ne har.a_zero_pos.ne']
      linarith
  refine ⟨hcoeff, fun s hs ↦ ?_⟩
  have hhas := ((summable_mbpRatioLimit_mul_pow ha hs.1 hs.2).hasSum).div_const (a 0)
  rw [← mbpRatioPGF_def, theorem7 ha hrv hs.1 hs.2,
    mul_div_cancel_left₀ _ har.a_zero_pos.ne'] at hhas
  refine hhas.congr_fun fun j ↦ ?_
  rw [hcoeff j]; ring

/-- Alias for the power-series half of `mbpIntegralTransformCoeff_eq`. -/
theorem hasSum_mbpIntegralTransformCoeff {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    HasSum (fun j : ℕ ↦ mbpIntegralTransformCoeff a j * s ^ j) (mbpIntegralTransform a s) :=
  (mbpIntegralTransformCoeff_eq ha hrv).2 s ⟨hs0, hs1⟩

/-- Theorem 11 (`main.tex` lines 820–838, Eqs. (3.13)–(3.14)): under
`HasFiniteBranchingMean a` and `HasCriticalRegularVariation a ν L`:
1. (Eq. (3.13)) For all $i \ge 1$ and $s \in [0, 1)$,
   $\nu t \cdot \mathcal{V}_i(t; s) \to \mathcal{M}(s)$ as $t \to +\infty$;
2. For all $s \in [0, 1)$, $\sum_{j=0}^\infty \mathbf{m}_j s^j = \mathcal{M}(s)$;
3. (Eq. (3.14)) $L(x) L_\mu(x) \to 1$ as $x \to +\infty$ and
   $\sum_{j=1}^n \mathbf{m}_j \sim \frac{1}{\nu^2 \Gamma(\nu)} n^\nu L_\mu(n)$ as
   $n \to \infty$, and there exists a slowly varying function $L_{\mu}$ satisfying
   $L(x) L_{\mu}(x) \to 1$ and $\sum_{j=1}^n \mathbf{m}_j =
   \frac{1}{\nu^2 \Gamma(\nu)} n^\nu L_{\mu}(n)$ for all $n \ge 1$. -/
theorem theorem11 {a : ℕ → ℝ} {ν : ℝ} {L : ℝ → ℝ}
    (ha : HasFiniteBranchingMean a) (hrv : HasCriticalRegularVariation a ν L) :
    (∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ ν * t * mbpCondExtinctPGF a i t s) atTop
        (𝓝 (mbpIntegralTransform a s))) ∧
      (∀ s ∈ Ico (0 : ℝ) 1,
        HasSum (fun j : ℕ ↦ mbpIntegralTransformCoeff a j * s ^ j)
          (mbpIntegralTransform a s)) ∧
      Tendsto (fun x : ℝ ↦ L x * mbpInvSlowlyVarying L x) atTop (𝓝 1) ∧
      ((fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mbpIntegralTransformCoeff a j) ~[atTop]
        (fun n : ℕ ↦ 1 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * mbpInvSlowlyVarying L n)) ∧
      ∃ L_μ : ℝ → ℝ, Asymptotics.IsSlowlyVarying L_μ ∧
        Tendsto (fun x : ℝ ↦ L x * L_μ x) atTop (𝓝 1) ∧
        ∀ n ≥ 1, ∑ j ∈ Finset.Icc 1 n, mbpIntegralTransformCoeff a j =
          1 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * L_μ n := by
  have har := ha.isMarkovBranchingRates
  obtain ⟨hcoeff, hhasSum⟩ := mbpIntegralTransformCoeff_eq ha hrv
  obtain ⟨hprod, hT8_asymp, L_μ, hL_μ_sv, hL_μ_prod, hL_μ_eq⟩ := theorem8 ha hrv
  have hpart1 : ∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ ν * t * mbpCondExtinctPGF a i t s) atTop
        (𝓝 (mbpIntegralTransform a s)) := by
    intro i hi s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · simp only [mbpCondExtinctPGF_zero_right, mul_zero, mbpIntegralTransform_zero]
      exact tendsto_const_nhds
    · have h1 := (Asymptotics.IsEquivalent.refl (u := fun t : ℝ ↦ ν * t)).mul
        (isEquivalent_mbpCondExtinctPGF_critical ha hrv hi hs_pos hs.2)
      have h2 := tendsto_critical_remainder_ratio_sub ha hrv hs.1 hs.2
      exact h1.symm.tendsto_nhds h2
  have hsum_eq : (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 n, mbpIntegralTransformCoeff a j) =
      fun n : ℕ ↦ (a 0)⁻¹ * ∑ j ∈ Finset.Icc 1 n, mbpRatioLimit a j := by
    ext n
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hcoeff j, inv_mul_eq_div]
  have hrhs_eq : (fun n : ℕ ↦ 1 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν * mbpInvSlowlyVarying L n) =
      fun n : ℕ ↦ (a 0)⁻¹ * (a 0 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν *
        mbpInvSlowlyVarying L n) := by
    ext n; field_simp [har.a_zero_pos.ne']
  have hT11_asymp := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ ↦ (a 0)⁻¹)).mul hT8_asymp
  change (fun n : ℕ ↦ (a 0)⁻¹ * ∑ j ∈ Finset.Icc 1 n, mbpRatioLimit a j) ~[atTop]
      (fun n : ℕ ↦ (a 0)⁻¹ * (a 0 / (ν ^ 2 * Real.Gamma ν) * (n : ℝ) ^ ν *
        mbpInvSlowlyVarying L n)) at hT11_asymp
  rw [← hsum_eq, ← hrhs_eq] at hT11_asymp
  refine ⟨hpart1, hhasSum, hprod, hT11_asymp, L_μ, hL_μ_sv, hL_μ_prod, fun n hn ↦ ?_⟩
  have hsum_n := congrFun hsum_eq n
  rw [hsum_n, hL_μ_eq n hn]
  field_simp [har.a_zero_pos.ne']

end CriticalConditionedExtinction

end Papers.arxiv_2201_01941
