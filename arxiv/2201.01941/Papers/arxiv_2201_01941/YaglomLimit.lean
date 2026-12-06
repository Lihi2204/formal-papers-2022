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


public import «Papers».arxiv_2201_01941.ConditionedExtinction

/-!
# Non-Critical Yaglom Limit Theorem and Sevastyanov's Formula

This module formalizes Theorem 10, Sevastyanov's formula Eq. (1.6), and the honesty of the
Yaglom limiting distribution (`main.tex` lines 765–784, Eq. (3.11)) of Azam A. Imomov's paper
*"On conditioned limit structure of the Markov Branching Process without finite second moment"*
(`arXiv:2201.01941v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2201.01941».mbpRatioPGF_eq_of_not_isCriticalMBP`,
  `Papers.«arxiv-2201.01941».summable_mbpRatioLimit_mul_extinctionProb_pow`,
  `Papers.«arxiv-2201.01941».mbpRatioPGF_extinctionProb_eq`: explicit non-critical formulas for
  $\mathbf{M}(s)$ and $\mathbf{M}(q)$ under `HasXLogXCondition`.
- `Papers.«arxiv-2201.01941».theorem10`: Theorem 10 (Eq. (3.11)).
- `Papers.«arxiv-2201.01941».mbpYaglomPGF_eq_sevastyanov_of_isSubcriticalMBP`: Sevastyanov's
  formula (Eq. (1.6)) for subcritical MBPs without $x \log x$ hypotheses.
- `Papers.«arxiv-2201.01941».hasSum_mbpYaglomProb`: honesty $\sum_{j=0}^\infty \nu_j = 1$.

## Source correspondence

- `main.tex` (`arXiv:2201.01941v1`), Section 3 (`lines 765–784`):
  `mbpRatioPGF_eq_of_not_isCriticalMBP`, `summable_mbpRatioLimit_mul_extinctionProb_pow`,
  `mbpRatioPGF_extinctionProb_eq`, `theorem10`, `mbpYaglomPGF_eq_sevastyanov_of_isSubcriticalMBP`,
  `hasSum_mbpYaglomProb`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Asymptotics

namespace Papers.arxiv_2201_01941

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

/-! ### 3. Theorem 10 & Remark: Non-critical Yaglom limit and Sevastyanov's formula -/

section TheoremTenAndSevastyanov

private lemma abs_log_mbpDecayBase_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) :
    |Real.log (mbpDecayBase a)| = |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| := by
  have hfq_neg : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      fun h0 ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, h0⟩)
  rw [mbpDecayBase_def, Real.log_exp]

private lemma mbpRatioPGFTime_one_one_eq_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {t : ℝ} (ht : 0 < t) :
    mbpRatioPGFTime a 1 t 1 = (1 - mbpPGF a t 0) / mbpTransitionProb a 1 1 t := by
  have har := ha.isMarkovBranchingRates
  have hrow : Summable (fun j : ℕ ↦ mbpTransitionProb a 1 j t) := by
    have := isProbabilityMeasure_mbpTransitionMeasure ha 1 ht.le
    simpa [mbpTransitionProb_def] using
      (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a 1 t) (t := 1) (by norm_num)).summable
  have h0 : HasSum (fun j : ℕ ↦ if j = 0 then mbpTransitionProb a 1 0 t else 0) (mbpPGF a t 0) := by
    rw [mbpPGF_zero_right]; exact hasSum_ite_eq 0 (mbpTransitionProb a 1 0 t)
  have h1 : HasSum (fun j : ℕ ↦ mbpTransitionProb a 1 j t) 1 := by
    rw [← tsum_mbpTransitionProb ha 1 ht.le]; exact hrow.hasSum
  have hdiff := (h1.sub h0).div_const (mbpTransitionProb a 1 1 t)
  rw [mbpRatioPGFTime_def]
  refine (hdiff.congr_fun fun j ↦ ?_).tsum_eq
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  · simp [hj0]

/-- Explicit generating-function formula $\mathbf{M}(s) = \frac{a_0}{|f'(q)|}(1 -
\mathcal{A}(s) / \mathcal{A}(0))$ for $s \in [0, 1)$ in the non-critical regime under
`HasXLogXCondition a` (Eq. (3.4)). -/
theorem mbpRatioPGF_eq_of_not_isCriticalMBP {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hx : HasXLogXCondition a) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpRatioPGF a s = a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| *
      (1 - mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0) := by
  have har := ha.isMarkovBranchingRates
  have hfq_neg : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      fun h0 ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, h0⟩)
  have hA0_pos : 0 < mbpAsymptoticFactor a 0 :=
    (mbpAsymptoticFactor_zero_pos ha hnc (hasMQPLogCondition_of_hasXLogXCondition har hx)).2
  have hA_lim0 := tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition ha hnc hx le_rfl zero_lt_one
  have hA_lims := tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition ha hnc hx hs0 hs1
  have hP11_lim := ((theorem1 ha hnc).2 hx).2.2
  have hlog_neg : Real.log (mbpDecayBase a) < 0 :=
    Real.log_neg (mbpDecayBase_pos a) ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
  have hden_pos : 0 < |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0 :=
    mul_pos (div_pos (abs_pos.mpr hlog_neg.ne) har.a_zero_pos) hA0_pos
  have h_quot_lim := (hA_lim0.sub hA_lims).div hP11_lim hden_pos.ne'
  have h_ev : (fun t : ℝ ↦
      (mbpAsymptoticFactorTime a t 0 - mbpAsymptoticFactorTime a t s) /
        (mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t)) =ᶠ[atTop]
      fun t : ℝ ↦ mbpRatioPGFTime a 1 t s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h0 := lemma1_noncritical ha ht.le le_rfl zero_lt_one
    have hs' := lemma1_noncritical ha ht.le hs0 hs1
    rw [mbpRemainder_def] at h0 hs'
    rw [(mbpRatioPGFTime_one_eq ha ht hs0 hs1).1,
      show mbpPGF a t s - mbpPGF a t 0 =
        (mbpAsymptoticFactorTime a t 0 - mbpAsymptoticFactorTime a t s) * mbpDecayBase a ^ t by
          linarith,
      Real.rpow_neg (mbpDecayBase_pos a).le t]
    field_simp [(Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne']
  have heq :=
    tendsto_nhds_unique (h_quot_lim.congr' h_ev) (tendsto_mbpRatioPGFTime_one ha hs0 hs1)
  rw [← heq, ← abs_log_mbpDecayBase_eq ha hnc]
  field_simp [har.a_zero_pos.ne', hA0_pos.ne', hfq_neg.ne, (abs_log_mbpDecayBase_eq ha hnc).symm ▸
    abs_ne_zero.mpr hfq_neg.ne]

/-- Summability of $\sum_{j = 0}^\infty \mu_j q^j$ in both the subcritical ($q = 1$) and
supercritical ($q < 1$) non-critical regimes under `HasXLogXCondition a`. -/
theorem summable_mbpRatioLimit_mul_extinctionProb_pow {a : ℕ → ℝ}
    (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a) (hx : HasXLogXCondition a) :
    Summable (fun j : ℕ ↦ mbpRatioLimit a j * mbpExtinctionProb a ^ j) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq1 : mbpExtinctionProb a ≤ 1 := mbpExtinctionProb_le_one har
  rcases lt_or_eq_of_le hq1 with hq_lt1 | hq_eq1
  · exact summable_mbpRatioLimit_mul_pow ha hq0.le hq_lt1
  · rw [hq_eq1]
    simp only [one_pow, mul_one]
    have hfq_neg : mbpInfinitesimalPGFDeriv a 1 < 0 := by
      have h := (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
        (fun hm ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, hm⟩))
      rwa [hq_eq1] at h
    have hA_lim := tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition ha hnc hx le_rfl zero_lt_one
    have hP11_lim := ((theorem1 ha hnc).2 hx).2.2
    have hlog_neg : Real.log (mbpDecayBase a) < 0 :=
      Real.log_neg (mbpDecayBase_pos a) ((mbpDecayBase_lt_one_iff_not_isCriticalMBP ha).mpr hnc)
    have hlog := hasMQPLogCondition_of_hasXLogXCondition har hx
    have hA0_pos : 0 < mbpAsymptoticFactor a 0 :=
      (mbpAsymptoticFactor_zero_pos ha hnc hlog).2
    have hden_pos : 0 < |Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0 :=
      mul_pos (div_pos (abs_pos.mpr hlog_neg.ne) har.a_zero_pos) hA0_pos
    have hM1_lim : Tendsto (fun t : ℝ ↦ mbpRatioPGFTime a 1 t 1) atTop
        (𝓝 (a 0 / |mbpInfinitesimalPGFDeriv a 1|)) := by
      have hdiv := hA_lim.div hP11_lim hden_pos.ne'
      have hval : mbpAsymptoticFactor a 0 /
          (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0) =
          a 0 / |mbpInfinitesimalPGFDeriv a 1| := by
        have hA0_ne : mbpAsymptoticFactor a 0 ≠ 0 := hA0_pos.ne'
        have hf1 : |Real.log (mbpDecayBase a)| = |mbpInfinitesimalPGFDeriv a 1| := by
          rw [abs_log_mbpDecayBase_eq ha hnc, hq_eq1]
        rw [hf1]
        field_simp [hA0_ne, har.a_zero_pos.ne', hfq_neg.ne]
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hrem := lemma1_noncritical ha ht.le le_rfl zero_lt_one
      rw [mbpRemainder_def, hq_eq1] at hrem
      change mbpAsymptoticFactorTime a t 0 / (mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t) =
        mbpRatioPGFTime a 1 t 1
      rw [mbpRatioPGFTime_one_one_eq_ce ha ht, hrem, Real.rpow_neg (mbpDecayBase_pos a).le t]
      field_simp [(Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne']
    refine summable_of_sum_le (c := a 0 / |mbpInfinitesimalPGFDeriv a 1|)
      (mbpRatioLimit_nonneg ha) fun F ↦ ?_
    have hfin_lim : Tendsto (fun t : ℝ ↦ ∑ j ∈ F,
        (if j = 0 then 0 else mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t))
        atTop (𝓝 (∑ j ∈ F, mbpRatioLimit a j)) := by
      refine tendsto_finsetSum F fun j _ ↦ ?_
      rcases eq_or_ne j 0 with rfl | hj
      · simp
      · simp only [hj, ↓reduceIte]
        exact (lemma3 ha (Nat.one_le_iff_ne_zero.mpr hj)).2.2.2
    refine le_of_tendsto_of_tendsto hfin_lim hM1_lim ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hrow : Summable (fun j : ℕ ↦ mbpTransitionProb a 1 j t) := by
      have := isProbabilityMeasure_mbpTransitionMeasure ha 1 ht.le
      simpa [mbpTransitionProb_def] using
        (TauCeti.Probability.hasSum_pgf (mbpTransitionMeasure a 1 t) (t := 1)
          (by norm_num)).summable
    have hs_if : Summable (fun j : ℕ ↦
        if j = 0 then 0 else mbpTransitionProb a 1 j t / mbpTransitionProb a 1 1 t) := by
      refine Summable.of_nonneg_of_le (fun j ↦ ?_) (fun j ↦ ?_)
        (hrow.div_const (mbpTransitionProb a 1 1 t))
      · split_ifs
        · exact le_rfl
        · exact div_nonneg (mbpTransitionProb_nonneg a 1 j t) (mbpTransitionProb_nonneg a 1 1 t)
      · split_ifs
        · exact div_nonneg (mbpTransitionProb_nonneg a 1 j t) (mbpTransitionProb_nonneg a 1 1 t)
        · exact le_rfl
    have hle := hs_if.sum_le_tsum F fun j _ ↦ by
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mbpTransitionProb_nonneg a 1 j t) (mbpTransitionProb_nonneg a 1 1 t)
    simpa [mbpRatioPGFTime_def] using hle

/-- Exact value $\mathbf{M}(q) = \frac{a_0}{|f'(q)|} > 0$ in both the subcritical ($q = 1$) and
supercritical ($q < 1$) non-critical regimes under `HasXLogXCondition a`. -/
theorem mbpRatioPGF_extinctionProb_eq {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hx : HasXLogXCondition a) :
    mbpRatioPGF a (mbpExtinctionProb a) =
        a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| ∧
      0 < mbpRatioPGF a (mbpExtinctionProb a) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq1 : mbpExtinctionProb a ≤ 1 := mbpExtinctionProb_le_one har
  have hfq_neg : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      fun h0 ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, h0⟩)
  have hval_pos : 0 < a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| :=
    div_pos har.a_zero_pos (abs_pos.mpr hfq_neg.ne)
  suffices h : mbpRatioPGF a (mbpExtinctionProb a) =
      a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| from ⟨h, h ▸ hval_pos⟩
  rcases lt_or_eq_of_le hq1 with hq_lt1 | hq_eq1
  · simpa [mbpAsymptoticFactor_extinctionProb] using
      mbpRatioPGF_eq_of_not_isCriticalMBP ha hnc hx hq0.le hq_lt1
  · have hsumm := summable_mbpRatioLimit_mul_extinctionProb_pow ha hnc hx
    rw [hq_eq1] at hsumm ⊢
    simp only [one_pow, mul_one] at hsumm
    have hM_le : ∀ s ∈ Ico (0 : ℝ) 1,
        mbpRatioPGF a s ≤ a 0 / |mbpInfinitesimalPGFDeriv a 1| := fun s hs ↦ by
      rw [mbpRatioPGF_eq_of_not_isCriticalMBP ha hnc hx hs.1 hs.2, hq_eq1]
      have hlog := hasMQPLogCondition_of_hasXLogXCondition har hx
      have hA_nn : 0 ≤ mbpAsymptoticFactor a s :=
        (mbpAsymptoticFactor_pos ha hnc hlog hs.1 (hq_eq1.symm ▸ hs.2)).2.le
      have hA0_pos : 0 < mbpAsymptoticFactor a 0 :=
        (mbpAsymptoticFactor_zero_pos ha hnc hlog).2
      have hfrac_nn : 0 ≤ mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0 :=
        div_nonneg hA_nn hA0_pos.le
      exact mul_le_of_le_one_right (div_nonneg har.a_zero_pos.le (abs_nonneg _)) (by linarith)
    have hle1 : mbpRatioPGF a 1 ≤ a 0 / |mbpInfinitesimalPGFDeriv a 1| := by
      rw [mbpRatioPGF_def]
      simp only [one_pow, mul_one]
      refine hsumm.tsum_le_of_sum_le fun F ↦ ?_
      have hlim : Tendsto (fun s : ℝ ↦ ∑ j ∈ F, mbpRatioLimit a j * s ^ j) (𝓝[<] 1)
          (𝓝 (∑ j ∈ F, mbpRatioLimit a j)) := by
        simpa only [one_pow, mul_one] using ((continuous_finsetSum F fun j _ ↦
          (continuous_pow j).const_mul (mbpRatioLimit a j)).tendsto
          (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      have hsm := (summable_mbpRatioLimit_mul_pow ha hs.1.le hs.2).sum_le_tsum F
        fun j _ ↦ mul_nonneg (mbpRatioLimit_nonneg ha j) (pow_nonneg hs.1.le j)
      rw [← mbpRatioPGF_def] at hsm
      exact hsm.trans (hM_le s ⟨hs.1.le, hs.2⟩)
    have hA_lim1 : Tendsto (mbpAsymptoticFactor a) (𝓝[<] 1) (𝓝 0) := by
      have hlog := hasMQPLogCondition_of_hasXLogXCondition har hx
      have hdiv := tendsto_mbpAsymptoticFactor_div_sub_nhdsLT ha hnc hlog
      rw [hq_eq1] at hdiv
      have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[<] 1) (𝓝 0) := by
        simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
      have hmul := hdiv.mul hsub
      rw [one_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      exact div_mul_cancel₀ _ (sub_pos.mpr hs.2).ne'
    have hM_lim1 : Tendsto (mbpRatioPGF a) (𝓝[<] 1)
        (𝓝 (a 0 / |mbpInfinitesimalPGFDeriv a 1|)) := by
      have hlim : Tendsto (fun s : ℝ ↦ a 0 / |mbpInfinitesimalPGFDeriv a 1| *
          (1 - mbpAsymptoticFactor a s / mbpAsymptoticFactor a 0)) (𝓝[<] 1)
          (𝓝 (a 0 / |mbpInfinitesimalPGFDeriv a 1|)) := by
        simpa using (tendsto_const_nhds (x := a 0 / |mbpInfinitesimalPGFDeriv a 1|)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub (hA_lim1.div_const (mbpAsymptoticFactor a 0)))
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [mbpRatioPGF_eq_of_not_isCriticalMBP ha hnc hx hs.1.le hs.2, hq_eq1]
    have hge1 : a 0 / |mbpInfinitesimalPGFDeriv a 1| ≤ mbpRatioPGF a 1 := by
      refine le_of_tendsto hM_lim1 ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
      rw [mbpRatioPGF_def, mbpRatioPGF_def]
      simpa only [one_pow, mul_one] using
        (summable_mbpRatioLimit_mul_pow ha hs.1.le hs.2).tsum_le_tsum
          (fun j ↦ mul_le_of_le_one_right (mbpRatioLimit_nonneg ha j) (pow_le_one₀ hs.1.le hs.2.le))
          hsumm
    exact le_antisymm hle1 hge1

private lemma tendsto_sum_pow_range_ce {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (i : ℕ) :
    Tendsto (fun t : ℝ ↦ ∑ r ∈ Finset.range i, (mbpPGF a t x) ^ r * (mbpPGF a t 0) ^ (i - 1 - r))
      atTop (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ (i - 1))) := by
  have h1 := tendsto_finsetSum (Finset.range i) fun r _ ↦
    ((tendsto_mbpPGF_atTop ha hx0 hx1).pow r).mul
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

/-- Theorem 10 (`main.tex` lines 765–775, Eq. (3.11)): under `HasFiniteBranchingMean a`,
`¬ IsCriticalMBP a`, and `HasXLogXCondition a`:
1. $\widetilde{P}_{ij}(t) \to \nu_j$ as $t \to +\infty$ for all $i, j \ge 1$;
2. $\sum_{j=0}^\infty \nu_j s^j = \mathcal{V}(s)$ for all $s \in [0, 1]$;
3. $\mathcal{V}(s) = 1 - \frac{\mathcal{A}(qs)}{\mathcal{A}(0)}$ and
   $\mathcal{V}_i(t; s) \to \mathcal{V}(s)$ as $t \to +\infty$ for all $i \ge 1$ and
   $s \in [0, 1)$. -/
theorem theorem10 {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a) (hnc : ¬ IsCriticalMBP a)
    (hx : HasXLogXCondition a) :
    (∀ i ≥ 1, ∀ j ≥ 1,
      Tendsto (fun t : ℝ ↦ mbpCondExtinctProb a i j t) atTop (𝓝 (mbpYaglomProb a j))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1,
        HasSum (fun j : ℕ ↦ mbpYaglomProb a j * s ^ j) (mbpYaglomPGF a s)) ∧
      (∀ s ∈ Ico (0 : ℝ) 1,
        mbpYaglomPGF a s = 1 - mbpAsymptoticFactor a (mbpExtinctionProb a * s) /
          mbpAsymptoticFactor a 0) ∧
      (∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
        Tendsto (fun t : ℝ ↦ mbpCondExtinctPGF a i t s) atTop (𝓝 (mbpYaglomPGF a s))) := by
  have har := ha.isMarkovBranchingRates
  have hq0 : 0 < mbpExtinctionProb a := mbpExtinctionProb_pos har
  have hq1 : mbpExtinctionProb a ≤ 1 := mbpExtinctionProb_le_one har
  have hA0_pos : 0 < mbpAsymptoticFactor a 0 :=
    (mbpAsymptoticFactor_zero_pos ha hnc (hasMQPLogCondition_of_hasXLogXCondition har hx)).2
  obtain ⟨hMq_eq, _⟩ := mbpRatioPGF_extinctionProb_eq ha hnc hx
  have hfq_neg : mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a) < 0 :=
    (mbpInfinitesimalPGFDeriv_mbpExtinctionProb_lt_zero_iff ha).mpr
      fun h0 ↦ hnc ((isCriticalMBP_iff a).mpr ⟨ha, h0⟩)
  have hA_lim0 := tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition ha hnc hx le_rfl zero_lt_one
  have hP11_lim := ((theorem1 ha hnc).2 hx).2.2
  have hpt : ∀ i ≥ 1, ∀ j ≥ 1,
      Tendsto (fun t : ℝ ↦ mbpCondExtinctProb a i j t) atTop (𝓝 (mbpYaglomProb a j)) := by
    intro i hi j hj
    have hi0 : i ≠ 0 := by omega
    have hj0 : j ≠ 0 := by omega
    have hnum :=
      ((tendsto_mbpTransitionProb_div_one_one ha hi hj).mul hP11_lim).const_mul
        (mbpExtinctionProb a ^ j)
    have hden_ev : (fun t : ℝ ↦
        (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) / mbpDecayBase a ^ t) =ᶠ[atTop]
        fun t : ℝ ↦ (∑ r ∈ Finset.range i,
          mbpExtinctionProb a ^ r * (mbpPGF a t 0) ^ (i - 1 - r)) *
          mbpAsymptoticFactorTime a t 0 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h0 := lemma1_noncritical ha ht le_rfl zero_lt_one
      rw [mbpRemainder_def] at h0
      rw [mbpTransitionProb_zero_right_eq_pow_ce ha i ht,
        pow_sub_pow_eq_mul_sum_ce (mbpExtinctionProb a) (mbpPGF a t 0) i,
        show mbpExtinctionProb a - mbpPGF a t 0 =
          mbpAsymptoticFactorTime a t 0 * mbpDecayBase a ^ t by linarith]
      field_simp [(Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne']
    have hden_lim : Tendsto (fun t : ℝ ↦
        (mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) / mbpDecayBase a ^ t)
        atTop (𝓝 ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpAsymptoticFactor a 0)) :=
      ((tendsto_sum_const_pow_range_ce ha i).mul hA_lim0).congr' hden_ev.symm
    have hden_lim_ne : (i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpAsymptoticFactor a 0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hi0) (pow_ne_zero _ hq0.ne')) hA0_pos.ne'
    have hquot := hnum.div hden_lim hden_lim_ne
    have hval_lim : (mbpExtinctionProb a ^ j *
          ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpRatioLimit a j *
            (|Real.log (mbpDecayBase a)| / a 0 * mbpAsymptoticFactor a 0))) /
          ((i : ℝ) * mbpExtinctionProb a ^ (i - 1) * mbpAsymptoticFactor a 0) =
        mbpYaglomProb a j := by
      rw [mbpYaglomProb_def, hMq_eq, abs_log_mbpDecayBase_eq ha hnc]
      field_simp [Nat.cast_ne_zero.mpr hi0, pow_ne_zero (i - 1) hq0.ne', hA0_pos.ne',
        har.a_zero_pos.ne', hfq_neg.ne]
    rw [hval_lim] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hp11_ne : mbpTransitionProb a 1 1 t ≠ 0 := (mbpTransitionProb_pos ha le_rfl 1 ht).ne'
    have hβ_ne : mbpDecayBase a ^ t ≠ 0 := (Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne'
    have hden_ne : mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t ≠ 0 :=
      (mbpExtinctionProb_pow_sub_gt_zero ha hi ht.le).ne'
    change (mbpExtinctionProb a ^ j *
        (mbpTransitionProb a i j t / mbpTransitionProb a 1 1 t *
          (mbpDecayBase a ^ (-t) * mbpTransitionProb a 1 1 t))) /
        ((mbpExtinctionProb a ^ i - mbpTransitionProb a i 0 t) / mbpDecayBase a ^ t) =
      mbpCondExtinctProb a i j t
    rw [mbpCondExtinctProb_def]
    simp only [hi0, hj0, or_self, ↓reduceIte]
    rw [Real.rpow_neg (mbpDecayBase_pos a).le t]
    field_simp [hp11_ne, hβ_ne, hden_ne]
  have hhasSum : ∀ s ∈ Icc (0 : ℝ) 1,
      HasSum (fun j : ℕ ↦ mbpYaglomProb a j * s ^ j) (mbpYaglomPGF a s) := by
    intro s hs
    have hq_abs : Summable (fun j : ℕ ↦ mbpRatioLimit a j * mbpExtinctionProb a ^ j) :=
      summable_mbpRatioLimit_mul_extinctionProb_pow ha hnc hx
    have hsum_s : Summable (fun j : ℕ ↦ mbpRatioLimit a j * (mbpExtinctionProb a * s) ^ j) := by
      refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (mbpRatioLimit_nonneg ha j)
        (pow_nonneg (mul_nonneg hq0.le hs.1) j)) (fun j ↦ ?_) hq_abs
      rw [mul_pow, ← mul_assoc]
      exact mul_le_of_le_one_right
        (mul_nonneg (mbpRatioLimit_nonneg ha j) (pow_nonneg hq0.le j))
        (pow_le_one₀ hs.1 hs.2)
    have h_div := hsum_s.hasSum.div_const (mbpRatioPGF a (mbpExtinctionProb a))
    rw [← mbpRatioPGF_def, ← mbpYaglomPGF_def] at h_div
    refine h_div.congr_fun fun j ↦ ?_
    rw [mbpYaglomProb_def, mul_pow]
    ring
  have hV_eq : ∀ s ∈ Ico (0 : ℝ) 1,
      mbpYaglomPGF a s =
        1 - mbpAsymptoticFactor a (mbpExtinctionProb a * s) / mbpAsymptoticFactor a 0 := by
    intro s hs
    have hqs_nn : 0 ≤ mbpExtinctionProb a * s := mul_nonneg hq0.le hs.1
    have hqs_lt1 : mbpExtinctionProb a * s < 1 :=
      (mul_lt_of_lt_one_right hq0 hs.2).trans_le hq1
    have hval_ne : a 0 / |mbpInfinitesimalPGFDeriv a (mbpExtinctionProb a)| ≠ 0 :=
      (div_pos har.a_zero_pos (abs_pos.mpr hfq_neg.ne)).ne'
    rw [mbpYaglomPGF_def, mbpRatioPGF_eq_of_not_isCriticalMBP ha hnc hx hqs_nn hqs_lt1, hMq_eq]
    field_simp [har.a_zero_pos.ne', abs_ne_zero.mpr hfq_neg.ne, hA0_pos.ne']
  have hpgf_lim : ∀ i ≥ 1, ∀ s ∈ Ico (0 : ℝ) 1,
      Tendsto (fun t : ℝ ↦ mbpCondExtinctPGF a i t s) atTop (𝓝 (mbpYaglomPGF a s)) := by
    intro i hi s hs
    have habs : |s| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1], hs.2.le⟩
    have hqs_nn : 0 ≤ mbpExtinctionProb a * s := mul_nonneg hq0.le hs.1
    have hqs_lt1 : mbpExtinctionProb a * s < 1 :=
      (mul_lt_of_lt_one_right hq0 hs.2).trans_le hq1
    have hA_qs := tendsto_mbpAsymptoticFactorTime_of_hasXLogXCondition ha hnc hx hqs_nn hqs_lt1
    have hV_lim : Tendsto (fun t : ℝ ↦
        ((mbpAsymptoticFactorTime a t 0 - mbpAsymptoticFactorTime a t (mbpExtinctionProb a * s)) *
          ∑ r ∈ Finset.range i,
            (mbpPGF a t (mbpExtinctionProb a * s)) ^ r * (mbpPGF a t 0) ^ (i - 1 - r)) /
          (mbpAsymptoticFactorTime a t 0 *
            ∑ r ∈ Finset.range i, mbpExtinctionProb a ^ r * (mbpPGF a t 0) ^ (i - 1 - r)))
        atTop (𝓝 (1 - mbpAsymptoticFactor a (mbpExtinctionProb a * s) /
          mbpAsymptoticFactor a 0)) := by
      have hi0 : i ≠ 0 := by omega
      have hci_ne : (i : ℝ) * mbpExtinctionProb a ^ (i - 1) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hi0) (pow_ne_zero _ hq0.ne')
      have hq := ((hA_lim0.sub hA_qs).mul (tendsto_sum_pow_range_ce ha hqs_nn hqs_lt1 i)).div
        (hA_lim0.mul (tendsto_sum_const_pow_range_ce ha i)) (mul_ne_zero hA0_pos.ne' hci_ne)
      have hval : ((mbpAsymptoticFactor a 0 - mbpAsymptoticFactor a (mbpExtinctionProb a * s)) *
            ((i : ℝ) * mbpExtinctionProb a ^ (i - 1))) /
            (mbpAsymptoticFactor a 0 * ((i : ℝ) * mbpExtinctionProb a ^ (i - 1))) =
          1 - mbpAsymptoticFactor a (mbpExtinctionProb a * s) / mbpAsymptoticFactor a 0 := by
        field_simp [hA0_pos.ne', hci_ne]
      rwa [hval] at hq
    rw [hV_eq s hs]
    refine hV_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [(mbpCondExtinctPGF_eq ha hi ht habs).1]
    have h0 := lemma1_noncritical ha ht le_rfl zero_lt_one
    have hs' := lemma1_noncritical ha ht hqs_nn hqs_lt1
    rw [mbpRemainder_def] at h0 hs'
    rw [pow_sub_pow_eq_mul_sum_ce (mbpPGF a t (mbpExtinctionProb a * s)) (mbpPGF a t 0) i,
      pow_sub_pow_eq_mul_sum_ce (mbpExtinctionProb a) (mbpPGF a t 0) i,
      show mbpPGF a t (mbpExtinctionProb a * s) - mbpPGF a t 0 =
        (mbpAsymptoticFactorTime a t 0 - mbpAsymptoticFactorTime a t (mbpExtinctionProb a * s)) *
          mbpDecayBase a ^ t by linarith,
      show mbpExtinctionProb a - mbpPGF a t 0 =
        mbpAsymptoticFactorTime a t 0 * mbpDecayBase a ^ t by linarith]
    field_simp [(Real.rpow_pos_of_pos (mbpDecayBase_pos a) t).ne']
  exact ⟨hpt, hhasSum, hV_eq, hpgf_lim⟩

private lemma mbpRatioPGF_eq_subcritical_ce {a : ℕ → ℝ} (hsub : IsSubcriticalMBP a)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    mbpRatioPGF a u =
      a 0 / |branchingMean a| * (1 - mbpDecayBase a ^ mbpIntegralTransform a u) := by
  have ha := hsub.hasFiniteBranchingMean
  have har := ha.isMarkovBranchingRates
  have hq1 : mbpExtinctionProb a = 1 :=
    (mbpExtinctionProb_eq_one_iff ha).mpr hsub.branchingMean_lt_zero.le
  have hβ0 : 0 < mbpDecayBase a := mbpDecayBase_pos a
  have hlogβ : Real.log (mbpDecayBase a) = branchingMean a := by
    rw [mbpDecayBase_def, Real.log_exp, hq1, mbpInfinitesimalPGFDeriv_one ha]
  let g : ℝ → ℝ :=
    fun w ↦ a 0 / (-branchingMean a) * (1 - mbpDecayBase a ^ mbpIntegralTransform a w)
  have hcont_g : ContinuousOn g (Icc 0 u) := by
    refine ContinuousOn.mul continuousOn_const (continuousOn_const.sub ?_)
    refine continuousOn_const.rpow (fun w hw ↦ ?_) (fun _ _ ↦ Or.inl hβ0.ne')
    exact (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hw.1
      (hq1 ▸ (hw.2.trans_lt hu1))).2.1.continuousAt.continuousWithinAt
  have hd_g : ∀ w ∈ Ioo (0 : ℝ) u,
      HasDerivAt g (a 0 / mbpInfinitesimalPGF a w * mbpDecayBase a ^ mbpIntegralTransform a w) w :=
    fun w hw ↦ by
      have hM := (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hw.1.le
        (hq1 ▸ (hw.2.trans hu1))).2.1
      refine (((hasDerivAt_const w (1 : ℝ)).sub (hM.const_rpow hβ0)).const_mul
        (a 0 / (-branchingMean a))).congr_deriv ?_
      rw [hlogβ]; field_simp [hsub.branchingMean_lt_zero.ne]; ring
  have hcont_Ψ : ContinuousOn (fun w : ℝ ↦ a 0 / mbpInfinitesimalPGF a w *
      mbpDecayBase a ^ mbpIntegralTransform a w) (Icc 0 u) := by
    refine (ContinuousOn.div continuousOn_const
      ((continuousOn_mbpInfinitesimalPGF har).mono fun w (hw : w ∈ Icc 0 u) ↦
        ⟨by linarith [hw.1], (hw.2.trans_lt hu1).le⟩)
      fun w (hw : w ∈ Icc 0 u) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hw.1
        (hq1 ▸ (hw.2.trans_lt hu1))).ne').mul ?_
    refine continuousOn_const.rpow (fun w (hw : w ∈ Icc 0 u) ↦ ?_) (fun _ _ ↦ Or.inl hβ0.ne')
    exact (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hw.1
      (hq1 ▸ (hw.2.trans_lt hu1))).2.1.continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu0 hcont_g hd_g
    (hcont_Ψ.intervalIntegrable_of_Icc hu0)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, ← mbpRatioPGF_eq_integral ha hu0 (hq1 ▸ hu1)] at hftc
  rw [abs_of_neg hsub.branchingMean_lt_zero]
  exact hftc

/-- Sevastyanov's formula (Eq. (1.6)): in the subcritical case (`IsSubcriticalMBP a`), for all
$s \in [0, 1)$, $\mathcal{V}(s) = 1 - \exp\left(a \int_0^s \frac{dx}{f(x)}\right)$
(holding without any $x \log x$ assumption). -/
theorem mbpYaglomPGF_eq_sevastyanov_of_isSubcriticalMBP {a : ℕ → ℝ}
    (hsub : IsSubcriticalMBP a) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    mbpYaglomPGF a s =
      1 - Real.exp (branchingMean a * ∫ x in (0 : ℝ)..s, 1 / mbpInfinitesimalPGF a x) := by
  have ha := hsub.hasFiniteBranchingMean
  have har := ha.isMarkovBranchingRates
  have hq1 : mbpExtinctionProb a = 1 :=
    (mbpExtinctionProb_eq_one_iff ha).mpr hsub.branchingMean_lt_zero.le
  have hβ0 : 0 < mbpDecayBase a := mbpDecayBase_pos a
  have hlogβ : Real.log (mbpDecayBase a) = branchingMean a := by
    rw [mbpDecayBase_def, Real.log_exp, hq1, mbpInfinitesimalPGFDeriv_one ha]
  have hMs := mbpRatioPGF_eq_subcritical_ce hsub hs0 hs1
  have hM_top : Tendsto (mbpIntegralTransform a) (𝓝[<] 1) atTop := by
    let C : ℝ := ∑' j : ℕ, |(j : ℝ) * a j|
    have hC_pos : 0 < C := by
      have h1_le : |((1 : ℕ) : ℝ) * a 1| ≤ C :=
        ha.summable_abs_mul.le_tsum 1 fun _ _ ↦ abs_nonneg _
      have ha1_pos : 0 < |((1 : ℕ) : ℝ) * a 1| := by
        rw [Nat.cast_one, one_mul, abs_of_neg har.a_one_lt_zero]
        exact har.neg_a_one_pos
      exact ha1_pos.trans_le h1_le
    have h_lower : ∀ u ∈ Ioo (0 : ℝ) 1, -Real.log (1 - u) / C ≤ mbpIntegralTransform a u := by
      intro u hu
      have hcont_log : ContinuousOn (fun w : ℝ ↦ -Real.log (1 - w) / C) (Icc 0 u) :=
        ((ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun w hw ↦
          sub_ne_zero.mpr (hw.2.trans_lt hu.2).ne').neg).div_const C
      have hd_log : ∀ w ∈ Ioo (0 : ℝ) u,
          HasDerivAt (fun x : ℝ ↦ -Real.log (1 - x) / C) (1 / (C * (1 - w))) w := fun w hw ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) w :=
          ((hasDerivAt_const w (1 : ℝ)).sub (hasDerivAt_id' w)).congr_deriv (by ring)
        refine (((h1.log (sub_pos.mpr (hw.2.trans hu.2)).ne').neg).div_const C).congr_deriv ?_
        field_simp [hC_pos.ne', (sub_pos.mpr (hw.2.trans hu.2)).ne']
      have h_int1 : IntervalIntegrable (fun w : ℝ ↦ 1 / (C * (1 - w))) volume 0 u :=
        (ContinuousOn.div continuousOn_const
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
          fun w (hw : w ∈ Icc 0 u) ↦ mul_ne_zero hC_pos.ne'
            (sub_pos.mpr (hw.2.trans_lt hu.2)).ne').intervalIntegrable_of_Icc hu.1.le
      have h_int2 : IntervalIntegrable (fun w : ℝ ↦ 1 / mbpInfinitesimalPGF a w) volume 0 u :=
        (ContinuousOn.div continuousOn_const
          ((continuousOn_mbpInfinitesimalPGF har).mono fun w (hw : w ∈ Icc 0 u) ↦
            ⟨by linarith [hw.1], (hw.2.trans_lt hu.2).le⟩)
          fun w (hw : w ∈ Icc 0 u) ↦ (mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hw.1
            (hq1 ▸ (hw.2.trans_lt hu.2))).ne').intervalIntegrable_of_Icc hu.1.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le
        hcont_log hd_log h_int1
      simp only [sub_zero, Real.log_one, neg_zero, zero_div] at hftc
      rw [← hftc, mbpIntegralTransform_def]
      refine intervalIntegral.integral_mono_on hu.1.le h_int1 h_int2 fun w hw ↦ ?_
      have hfw_pos : 0 < mbpInfinitesimalPGF a w :=
        mbpInfinitesimalPGF_pos_of_lt_mbpExtinctionProb har hw.1 (hq1 ▸ (hw.2.trans_lt hu.2))
      have hlip := abs_mbpInfinitesimalPGF_sub_le ha (x := w) (y := 1)
        ⟨by linarith [hw.1], (hw.2.trans_lt hu.2).le⟩ ⟨by norm_num, le_rfl⟩
      rw [mbpInfinitesimalPGF_one har, sub_zero, abs_of_pos hfw_pos,
        abs_of_neg (sub_neg.mpr (hw.2.trans_lt hu.2)), neg_sub] at hlip
      exact one_div_le_one_div_of_le hfw_pos hlip
    have h_sub_pos : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (eventually_mem_nhdsWithin.mono fun u (hu : u < 1) ↦ sub_pos.mpr hu)
      simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((continuous_id.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds)
    have h_log_lim : Tendsto (fun u : ℝ ↦ -Real.log (1 - u) / C) (𝓝[<] 1) atTop :=
      (tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h_sub_pos)).atTop_div_const
        hC_pos
    refine tendsto_atTop_mono' (𝓝[<] 1) ?_ h_log_lim
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu using h_lower u hu
  have hM1 : mbpRatioPGF a 1 = a 0 / |branchingMean a| := by
    have h_le : ∀ u ∈ Ico (0 : ℝ) 1, mbpRatioPGF a u ≤ a 0 / |branchingMean a| := fun u hu ↦ by
      rw [mbpRatioPGF_eq_subcritical_ce hsub hu.1 hu.2]
      have hM_nn := (hasDerivAt_and_mbpPGF_mbpIntegralTransform ha hu.1 (hq1 ▸ hu.2)).1
      have hβ_le := Real.rpow_le_one hβ0.le (mbpDecayBase_le_one ha) hM_nn
      have hβ_nn := Real.rpow_nonneg hβ0.le (mbpIntegralTransform a u)
      exact mul_le_of_le_one_right (div_nonneg har.a_zero_pos.le (abs_nonneg _)) (by linarith)
    have hfin_le : ∀ F : Finset ℕ, ∑ j ∈ F, mbpRatioLimit a j ≤ a 0 / |branchingMean a| := by
      intro F
      have hlim : Tendsto (fun u : ℝ ↦ ∑ j ∈ F, mbpRatioLimit a j * u ^ j) (𝓝[<] 1)
          (𝓝 (∑ j ∈ F, mbpRatioLimit a j)) := by
        simpa only [one_pow, mul_one] using ((continuous_finsetSum F fun j _ ↦
          (continuous_pow j).const_mul (mbpRatioLimit a j)).tendsto
          (1 : ℝ)).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      have hsm := (summable_mbpRatioLimit_mul_pow ha hu.1.le hu.2).sum_le_tsum F
        fun j _ ↦ mul_nonneg (mbpRatioLimit_nonneg ha j) (pow_nonneg hu.1.le j)
      rw [← mbpRatioPGF_def] at hsm
      exact hsm.trans (h_le u ⟨hu.1.le, hu.2⟩)
    have hsumm : Summable (mbpRatioLimit a) := summable_of_sum_le (mbpRatioLimit_nonneg ha) hfin_le
    have hle1 : mbpRatioPGF a 1 ≤ a 0 / |branchingMean a| := by
      rw [mbpRatioPGF_def]
      simp only [one_pow, mul_one]
      exact hsumm.tsum_le_of_sum_le hfin_le
    have hpow_lim : Tendsto (fun u : ℝ ↦ mbpDecayBase a ^ mbpIntegralTransform a u)
        (𝓝[<] 1) (𝓝 0) := by
      refine (Real.tendsto_exp_atBot.comp
        (hM_top.atTop_mul_const_of_neg (hlogβ ▸ hsub.branchingMean_lt_zero))).congr fun u ↦ ?_
      change Real.exp (mbpIntegralTransform a u * Real.log (mbpDecayBase a)) =
        mbpDecayBase a ^ mbpIntegralTransform a u
      rw [Real.rpow_def_of_pos hβ0, mul_comm]
    have hM_lim : Tendsto (mbpRatioPGF a) (𝓝[<] 1) (𝓝 (a 0 / |branchingMean a|)) := by
      have hlim : Tendsto (fun u : ℝ ↦ a 0 / |branchingMean a| *
          (1 - mbpDecayBase a ^ mbpIntegralTransform a u)) (𝓝[<] 1)
          (𝓝 (a 0 / |branchingMean a|)) := by
        simpa using (tendsto_const_nhds (x := a 0 / |branchingMean a|)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow_lim)
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      exact (mbpRatioPGF_eq_subcritical_ce hsub hu.1.le hu.2).symm
    have hge1 : a 0 / |branchingMean a| ≤ mbpRatioPGF a 1 := by
      refine le_of_tendsto hM_lim ?_
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      rw [mbpRatioPGF_def, mbpRatioPGF_def]
      simpa only [one_pow, mul_one] using
        (summable_mbpRatioLimit_mul_pow ha hu.1.le hu.2).tsum_le_tsum
          (fun j ↦ mul_le_of_le_one_right (mbpRatioLimit_nonneg ha j) (pow_le_one₀ hu.1.le hu.2.le))
          hsumm
    exact le_antisymm hle1 hge1
  have hratio_ne : a 0 / |branchingMean a| ≠ 0 :=
    (div_pos har.a_zero_pos (abs_pos.mpr hsub.branchingMean_lt_zero.ne)).ne'
  rw [mbpYaglomPGF_def, hq1, one_mul, hMs, hM1, mul_div_cancel_left₀ _ hratio_ne,
    Real.rpow_def_of_pos hβ0, hlogβ, mbpIntegralTransform_def]

/-- Honesty of the Yaglom limiting distribution (`main.tex` lines 781–784):
$\sum_{j=0}^\infty \nu_j = 1$ and $\mathcal{V}(1) = 1$. -/
theorem hasSum_mbpYaglomProb {a : ℕ → ℝ} (ha : HasFiniteBranchingMean a)
    (hnc : ¬ IsCriticalMBP a) (hx : HasXLogXCondition a) :
    HasSum (mbpYaglomProb a) 1 ∧ mbpYaglomPGF a 1 = 1 := by
  have h1 := (theorem10 ha hnc hx).2.1 1 ⟨zero_le_one, le_rfl⟩
  have hV1 : mbpYaglomPGF a 1 = 1 := by
    rw [mbpYaglomPGF_def, mul_one,
      div_self (mbpRatioPGF_extinctionProb_eq ha hnc hx).2.ne']
  rw [hV1] at h1
  exact ⟨by simpa only [one_pow, mul_one] using h1, hV1⟩

end TheoremTenAndSevastyanov

end Papers.arxiv_2201_01941
