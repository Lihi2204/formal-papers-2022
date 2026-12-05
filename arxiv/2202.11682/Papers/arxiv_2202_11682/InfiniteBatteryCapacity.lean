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

public import Papers.arxiv_2202_11682.InfiniteBattery
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Infinite-Battery Age-Constrained Capacity, Regions, Truncation, and Continuity

Formalization of Sections III-A (second part), III-B, and III-C of Omur Ozel, Aylin Yener, and
Sennur Ulukus, *"State Amplification and Masking While Timely Updating"* (`arXiv:2202.11682v1`),
with finite-support truncation and upper semicontinuity bridges for operational coding proofs:
1. Age-feasible set and single-letter capacity (`IsAgeFeasible`, `ageFeasibleSet`,
   `ageConstrainedCapacity`, `peakOnlyCapacity`, `peakOnlyAlpha`, Theorem 1, Eq. (9)–(10)).
2. State amplification and masking regions (`InInfBatteryAmpRegion`, `InInfBatteryMaskRegion`,
   Theorem 2, Eq. (11), l. 176).
3. Fixed-mean convex decomposition (`fixedMeanFeasibleSet`, `fixedMeanCapacity`, Eq. (12)).
4. Finite-support truncation (`exists_finiteSupport_interUpdatePMF`,
   `exists_finiteSupport_interUpdatePMF_of_mem_ageFeasibleSet`) and upper semicontinuity
   (`ageConstrainedCapacity_upperSemicontinuous`).

## Formalization Notes

- In `isit_final.tex`, line 157, $\alpha$ in
  $C(c_p, \infty, q) = H_b(\alpha)$ is given for $c_p > 2$ and $c_p < 2$, omitting $c_p = 2$
  (where both agree at $1 / 2$ when $q \ge 1 / 2$); `peakOnlyAlpha` uses `2 ≤ c_p`.
- In `isit_final.tex`, lines 183–185, Eq. (`\`)
  switches constraint symbols from $c_p, c_a$ to $a_p, a_a$; we keep uniform $c_p, c_a$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2202_11682

open InterUpdatePMF

/-! ### 1. Age-Feasible Set and Single-Letter Channel Capacity (Theorem 1, Eq. (9)–(10)) -/

section AgeConstrainedCapacity

/-- Single-letter AoI and energy-causality feasibility predicate (Theorem 1, Eq. (9)): $0 < q$,
$\mathbb{E}[V^2] \le 2 c_a \mathbb{E}[V]$, and $\frac{1}{q} \le \mathbb{E}[V] \le c_p$. -/
def IsAgeFeasible (c_p c_a q : ℝ) (V : InterUpdatePMF) : Prop :=
  0 < q ∧ V.secondMoment ≤ 2 * c_a * V.firstMoment ∧
    1 / q ≤ V.firstMoment ∧ V.firstMoment ≤ c_p

/-- Definitional unfolding of `IsAgeFeasible`. -/
lemma isAgeFeasible_def (c_p c_a q : ℝ) (V : InterUpdatePMF) :
    IsAgeFeasible c_p c_a q V =
      (0 < q ∧ V.secondMoment ≤ 2 * c_a * V.firstMoment ∧
        1 / q ≤ V.firstMoment ∧ V.firstMoment ≤ c_p) :=
  by rfl

@[simp, grind =] theorem isAgeFeasible_iff {c_p c_a q : ℝ} {V : InterUpdatePMF} :
    IsAgeFeasible c_p c_a q V ↔
      0 < q ∧ V.secondMoment ≤ 2 * c_a * V.firstMoment ∧
        1 / q ≤ V.firstMoment ∧ V.firstMoment ≤ c_p :=
  by rfl

/-- Set of inter-update distributions satisfying $0 < q$, peak AoI `c_p`, average AoI `c_a`, and
energy causality `1 / q ≤ E[V]`. -/
def ageFeasibleSet (c_p c_a q : ℝ) : Set InterUpdatePMF := {V | IsAgeFeasible c_p c_a q V}

/-- Definitional unfolding of `ageFeasibleSet`. -/
lemma ageFeasibleSet_def (c_p c_a q : ℝ) :
    ageFeasibleSet c_p c_a q = {V | IsAgeFeasible c_p c_a q V} := by rfl

@[simp, grind =] theorem mem_ageFeasibleSet_iff {c_p c_a q : ℝ} {V : InterUpdatePMF} :
    V ∈ ageFeasibleSet c_p c_a q ↔
      0 < q ∧ V.secondMoment ≤ 2 * c_a * V.firstMoment ∧
        1 / q ≤ V.firstMoment ∧ V.firstMoment ≤ c_p :=
  by rfl

/-- Whenever $A_a^{\min,\infty} \le c_a$ and $1 / q \le c_p$, `optimalPeriodicPMF` belongs to
`ageFeasibleSet c_p c_a q`. -/
theorem optimalPeriodicPMF_mem_ageFeasibleSet {c_p c_a q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hca : minAvgAoIInf q ≤ c_a) (hcp : 1 / q ≤ c_p) :
    optimalPeriodicPMF q hq0 hq1 ∈ ageFeasibleSet c_p c_a q := by
  rw [mem_ageFeasibleSet_iff, ← avgAoI_le_iff, avgAoI_optimalPeriodicPMF,
    firstMoment_optimalPeriodicPMF]
  exact ⟨hq0, hca, le_rfl, hcp⟩

/-- Exact feasibility threshold (Section III-A, l. 137): `ageFeasibleSet c_p c_a q` is nonempty
iff $A_a^{\min,\infty} \le c_a$ and $1 / q \le c_p$. -/
theorem ageFeasibleSet_nonempty_iff {c_p c_a q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (ageFeasibleSet c_p c_a q).Nonempty ↔ minAvgAoIInf q ≤ c_a ∧ 1 / q ≤ c_p :=
  ⟨fun ⟨V, _, hsec, hq_le, hle_cp⟩ ↦
      ⟨(minAvgAoIInf_le_avgAoI hq0 hq1 hq_le).trans ((V.avgAoI_le_iff c_a).mpr hsec),
        hq_le.trans hle_cp⟩,
    fun ⟨hca, hcp⟩ ↦ ⟨optimalPeriodicPMF q hq0 hq1,
      optimalPeriodicPMF_mem_ageFeasibleSet hq0 hq1 hca hcp⟩⟩

/-- Single-letter channel capacity $C(c_p, c_a, q)$ under peak AoI `c_p` and average AoI `c_a`
(Theorem 1, Eq. (9)). -/
def ageConstrainedCapacity (c_p c_a q : ℝ) : ℝ := sSup (timingRate '' ageFeasibleSet c_p c_a q)

/-- Definitional unfolding of `ageConstrainedCapacity`. -/
lemma ageConstrainedCapacity_def (c_p c_a q : ℝ) :
    ageConstrainedCapacity c_p c_a q = sSup (timingRate '' ageFeasibleSet c_p c_a q) := by rfl

/-- Any age-feasible distribution has timing rate at most `ageConstrainedCapacity c_p c_a q`. -/
theorem timingRate_le_ageConstrainedCapacity {c_p c_a q : ℝ} {V : InterUpdatePMF}
    (hV : V ∈ ageFeasibleSet c_p c_a q) : V.timingRate ≤ ageConstrainedCapacity c_p c_a q :=
  le_csSup (bddAbove_image_timingRate _) (Set.mem_image_of_mem _ hV)

/-- The age-constrained channel capacity $C(c_p, c_a, q)$ is nonnegative. -/
theorem ageConstrainedCapacity_nonneg (c_p c_a q : ℝ) : 0 ≤ ageConstrainedCapacity c_p c_a q := by
  rw [ageConstrainedCapacity_def]
  exact Real.sSup_nonneg (by rintro _ ⟨V, _, rfl⟩; exact V.timingRate_nonneg)

/-- The age-constrained channel capacity $C(c_p, c_a, q)$ is at most $1$ bit per channel use. -/
theorem ageConstrainedCapacity_le_one (c_p c_a q : ℝ) : ageConstrainedCapacity c_p c_a q ≤ 1 := by
  rw [ageConstrainedCapacity_def]
  rcases (timingRate '' ageFeasibleSet c_p c_a q).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · exact csSup_le hne (by rintro _ ⟨V, _, rfl⟩; exact timingRate_le_one V)

/-- For $0 < q \le 1 / 2$, `ageConstrainedCapacity c_p c_a q ≤ realBinaryEntropyBits q`. -/
theorem ageConstrainedCapacity_le_realBinaryEntropyBits_of_le_half {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1 / 2) :
    ageConstrainedCapacity c_p c_a q ≤ InformationTheory.realBinaryEntropyBits q := by
  rw [ageConstrainedCapacity_def]
  rcases (timingRate '' ageFeasibleSet c_p c_a q).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, Real.sSup_empty]
    exact InformationTheory.realBinaryEntropyBits_nonneg hq0.le (hq1.trans (by norm_num))
  · refine csSup_le hne ?_; rintro _ ⟨V, hV, rfl⟩; rw [mem_ageFeasibleSet_iff] at hV
    have hqV : 1 / V.firstMoment ≤ q := by
      rw [div_le_iff₀ V.firstMoment_pos]; have h := (div_le_iff₀ hq0).mp hV.2.2.1; linarith
    exact (timingRate_le_realBinaryEntropyBits V).trans
      (InformationTheory.strictMonoOn_realBinaryEntropyBits.monotoneOn
        ⟨(one_div_pos.mpr V.firstMoment_pos).le, hqV.trans hq1⟩ ⟨hq0.le, hq1⟩ hqV)

/-- Feasible set under $0 < q$, peak AoI `c_p`, and energy causality `1 / q ≤ E[V]`
($c_a = \infty$). -/
def peakOnlyFeasibleSet (c_p q : ℝ) : Set InterUpdatePMF :=
  {V | 0 < q ∧ 1 / q ≤ V.firstMoment ∧ V.firstMoment ≤ c_p}

/-- Definitional unfolding of `peakOnlyFeasibleSet`. -/
lemma peakOnlyFeasibleSet_def (c_p q : ℝ) :
    peakOnlyFeasibleSet c_p q =
      {V | 0 < q ∧ 1 / q ≤ V.firstMoment ∧ V.firstMoment ≤ c_p} := by rfl

@[simp, grind =] theorem mem_peakOnlyFeasibleSet_iff {c_p q : ℝ} {V : InterUpdatePMF} :
    V ∈ peakOnlyFeasibleSet c_p q ↔
      0 < q ∧ 1 / q ≤ V.firstMoment ∧ V.firstMoment ≤ c_p := by rfl

/-- Peak-AoI-only capacity $C(c_p, \infty, q)$ (Section III-A, Eq. (10)). -/
def peakOnlyCapacity (c_p q : ℝ) : ℝ := sSup (timingRate '' peakOnlyFeasibleSet c_p q)

/-- Definitional unfolding of `peakOnlyCapacity`. -/
lemma peakOnlyCapacity_def (c_p q : ℝ) :
    peakOnlyCapacity c_p q = sSup (timingRate '' peakOnlyFeasibleSet c_p q) := by rfl

/-- Optimal geometric transmission parameter $\alpha$ for $C(c_p, \infty, q) = H_b(\alpha)$
(Eq. (10)): $\min(q, 1 / 2)$ if $2 \le c_p$, else $1 / c_p$. -/
def peakOnlyAlpha (c_p q : ℝ) : ℝ := if 2 ≤ c_p then min q (1 / 2) else 1 / c_p

/-- Definitional unfolding of `peakOnlyAlpha`. -/
lemma peakOnlyAlpha_def (c_p q : ℝ) :
    peakOnlyAlpha c_p q = if 2 ≤ c_p then min q (1 / 2) else 1 / c_p := by rfl

/-- For $0 < q \le 1$ and $1 / q \le c_p$, `peakOnlyAlpha c_p q` is strictly positive. -/
theorem peakOnlyAlpha_pos {c_p q : ℝ} (hq0 : 0 < q) (hcp : 1 / q ≤ c_p) :
    0 < peakOnlyAlpha c_p q := by
  rw [peakOnlyAlpha_def]; split_ifs
  · exact lt_min hq0 (by positivity)
  · exact one_div_pos.mpr ((one_div_pos.mpr hq0).trans_le hcp)

/-- For $0 < q \le 1$ and $1 / q \le c_p$, `peakOnlyAlpha c_p q ≤ 1`. -/
theorem peakOnlyAlpha_le_one {c_p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hcp : 1 / q ≤ c_p) :
    peakOnlyAlpha c_p q ≤ 1 := by
  rw [peakOnlyAlpha_def]; split_ifs
  · exact (min_le_right q (1 / 2)).trans (by norm_num)
  · exact div_le_one_of_le₀ ((one_le_one_div hq0 hq1).trans hcp)
      ((one_div_pos.mpr hq0).trans_le hcp).le

/-- The geometric distribution at `peakOnlyAlpha c_p q` lies in `peakOnlyFeasibleSet c_p q`. -/
theorem geomInterUpdatePMF_mem_peakOnlyFeasibleSet {c_p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hcp : 1 / q ≤ c_p) :
    geomInterUpdatePMF (peakOnlyAlpha c_p q) (peakOnlyAlpha_pos hq0 hcp)
      (peakOnlyAlpha_le_one hq0 hq1 hcp) ∈ peakOnlyFeasibleSet c_p q := by
  rw [mem_peakOnlyFeasibleSet_iff, firstMoment_geomInterUpdatePMF, peakOnlyAlpha_def]
  split_ifs
  · rcases le_total q (1 / 2) with hqhalf | hhalfq
    · rw [min_eq_left hqhalf]; exact ⟨hq0, le_rfl, hcp⟩
    · rw [min_eq_right hhalfq, one_div_one_div]
      exact ⟨hq0, by rw [div_le_iff₀ hq0]; linarith, ‹2 ≤ c_p›⟩
  · rw [one_div_one_div]; exact ⟨hq0, hcp, le_rfl⟩

/-- Closed-form peak-AoI-only capacity (Eq. (10)):
`peakOnlyCapacity c_p q = InformationTheory.realBinaryEntropyBits (peakOnlyAlpha c_p q)`. -/
theorem peakOnlyCapacity_eq_realBinaryEntropyBits {c_p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hcp : 1 / q ≤ c_p) :
    peakOnlyCapacity c_p q = InformationTheory.realBinaryEntropyBits (peakOnlyAlpha c_p q) := by
  have hmem := geomInterUpdatePMF_mem_peakOnlyFeasibleSet hq0 hq1 hcp
  refine le_antisymm ?_ ?_
  · rw [peakOnlyCapacity_def]; refine csSup_le ⟨_, Set.mem_image_of_mem _ hmem⟩ ?_
    rintro _ ⟨V, hV, rfl⟩; rw [mem_peakOnlyFeasibleSet_iff] at hV
    have hV_rate := timingRate_le_realBinaryEntropyBits V
    have hβ_le_q : 1 / V.firstMoment ≤ q := by
      rw [div_le_iff₀ V.firstMoment_pos]; have h := (div_le_iff₀ hq0).mp hV.2.1; linarith
    have hcp_pos : 0 < c_p := (one_div_pos.mpr hq0).trans_le hcp
    have hcp_le_β : 1 / c_p ≤ 1 / V.firstMoment :=
      one_div_le_one_div_of_le V.firstMoment_pos hV.2.2
    rw [peakOnlyAlpha_def]; split_ifs with h2
    · rcases le_total q (1 / 2) with hqhalf | hhalfq
      · rw [min_eq_left hqhalf]
        exact hV_rate.trans (InformationTheory.strictMonoOn_realBinaryEntropyBits.monotoneOn
          ⟨(one_div_pos.mpr V.firstMoment_pos).le, hβ_le_q.trans hqhalf⟩
          ⟨hq0.le, hqhalf⟩ hβ_le_q)
      · rw [min_eq_right hhalfq, InformationTheory.realBinaryEntropyBits_half]
        exact timingRate_le_one V
    · have hhalf_lt : 1 / 2 < 1 / c_p := one_div_lt_one_div_of_lt hcp_pos (not_le.mp h2)
      exact hV_rate.trans (InformationTheory.strictAntiOn_realBinaryEntropyBits.antitoneOn
        ⟨hhalf_lt.le, div_le_one_of_le₀ ((one_le_one_div hq0 hq1).trans hcp) hcp_pos.le⟩
        ⟨(hhalf_lt.trans_le hcp_le_β).le,
          div_le_one_of_le₀ V.one_le_firstMoment V.firstMoment_pos.le⟩ hcp_le_β)
  · rw [← timingRate_geomInterUpdatePMF (peakOnlyAlpha c_p q) (peakOnlyAlpha_pos hq0 hcp)
      (peakOnlyAlpha_le_one hq0 hq1 hcp), peakOnlyCapacity_def]
    exact le_csSup (bddAbove_image_timingRate _) (Set.mem_image_of_mem _ hmem)

/-- The geometric distribution at `peakOnlyAlpha c_p q` attains `peakOnlyCapacity c_p q`. -/
theorem geomInterUpdatePMF_attains_peakOnlyCapacity {c_p q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hcp : 1 / q ≤ c_p) :
    (geomInterUpdatePMF (peakOnlyAlpha c_p q) (peakOnlyAlpha_pos hq0 hcp)
      (peakOnlyAlpha_le_one hq0 hq1 hcp)).timingRate = peakOnlyCapacity c_p q := by
  rw [timingRate_geomInterUpdatePMF, peakOnlyCapacity_eq_realBinaryEntropyBits hq0 hq1 hcp]

end AgeConstrainedCapacity

/-! ### 2. State Amplification and Masking under AoI Constraints (Section III-B, Theorem 2) -/

section StateAmplificationAndMasking

/-- Infinite-battery state amplification region (Theorem 2, Eq. (11)):
$0 \le R$, $0 \le \Delta_a \le H_b(q)$, and $R + \Delta_a \le C(c_p, c_a, q)$. -/
def InInfBatteryAmpRegion (c_p c_a q R Δ_a : ℝ) : Prop :=
  0 ≤ R ∧ 0 ≤ Δ_a ∧ Δ_a ≤ InformationTheory.realBinaryEntropyBits q ∧
    R + Δ_a ≤ ageConstrainedCapacity c_p c_a q

/-- Definitional unfolding of `InInfBatteryAmpRegion`. -/
lemma inInfBatteryAmpRegion_def (c_p c_a q R Δ_a : ℝ) :
    InInfBatteryAmpRegion c_p c_a q R Δ_a =
      (0 ≤ R ∧ 0 ≤ Δ_a ∧ Δ_a ≤ InformationTheory.realBinaryEntropyBits q ∧
        R + Δ_a ≤ ageConstrainedCapacity c_p c_a q) := by rfl

@[simp, grind =] theorem inInfBatteryAmpRegion_iff {c_p c_a q R Δ_a : ℝ} :
    InInfBatteryAmpRegion c_p c_a q R Δ_a ↔
      0 ≤ R ∧ 0 ≤ Δ_a ∧ Δ_a ≤ InformationTheory.realBinaryEntropyBits q ∧
        R + Δ_a ≤ ageConstrainedCapacity c_p c_a q := by rfl

/-- For $0 < q \le 1 / 2$, $\Delta_a \le H_b(q)$ in Theorem 2 is redundant (l. 174). -/
theorem inInfBatteryAmpRegion_iff_of_le_half {c_p c_a q R Δ_a : ℝ}
    (hq0 : 0 < q) (hqhalf : q ≤ 1 / 2) :
    InInfBatteryAmpRegion c_p c_a q R Δ_a ↔
      0 ≤ R ∧ 0 ≤ Δ_a ∧ R + Δ_a ≤ ageConstrainedCapacity c_p c_a q := by
  rw [inInfBatteryAmpRegion_iff]
  refine ⟨fun ⟨hR, hΔ, _, hsum⟩ ↦ ⟨hR, hΔ, hsum⟩, fun ⟨hR, hΔ, hsum⟩ ↦ ⟨hR, hΔ, ?_, hsum⟩⟩
  linarith [ageConstrainedCapacity_le_realBinaryEntropyBits_of_le_half
    (c_p := c_p) (c_a := c_a) hq0 hqhalf]

/-- Infinite-battery state masking region (Section III-B, l. 176):
$0 \le R \le C(c_p, c_a, q)$ and $0 \le \Delta_m$. -/
def InInfBatteryMaskRegion (c_p c_a q R Δ_m : ℝ) : Prop :=
  0 ≤ R ∧ R ≤ ageConstrainedCapacity c_p c_a q ∧ 0 ≤ Δ_m

/-- Definitional unfolding of `InInfBatteryMaskRegion`. -/
lemma inInfBatteryMaskRegion_def (c_p c_a q R Δ_m : ℝ) :
    InInfBatteryMaskRegion c_p c_a q R Δ_m =
      (0 ≤ R ∧ R ≤ ageConstrainedCapacity c_p c_a q ∧ 0 ≤ Δ_m) := by rfl

@[simp, grind =] theorem inInfBatteryMaskRegion_iff {c_p c_a q R Δ_m : ℝ} :
    InInfBatteryMaskRegion c_p c_a q R Δ_m ↔
      0 ≤ R ∧ R ≤ ageConstrainedCapacity c_p c_a q ∧ 0 ≤ Δ_m := by rfl

/-- Perfect state masking $(C(c_p, c_a, q), 0) \in \mathrm{InInfBatteryMaskRegion}$ (l. 176). -/
theorem capacity_zero_mem_infBatteryMaskRegion (c_p c_a q : ℝ) :
    InInfBatteryMaskRegion c_p c_a q (ageConstrainedCapacity c_p c_a q) 0 :=
  ⟨ageConstrainedCapacity_nonneg c_p c_a q, le_rfl, le_rfl⟩

end StateAmplificationAndMasking

/-! ### 3. Fixed-Mean Convex Optimization Decomposition (Section III-C, Eq. (12)) -/

section FixedMeanDecomposition

/-- Fixed-mean slice of distributions with $\mathbb{E}[V] = K$ and
$\mathbb{E}[V^2] \le 2 c_a \mathbb{E}[V]$ (Eq. (12)). -/
def fixedMeanFeasibleSet (K c_a : ℝ) : Set InterUpdatePMF :=
  {V | V.secondMoment ≤ 2 * c_a * V.firstMoment ∧ V.firstMoment = K}

/-- Definitional unfolding of `fixedMeanFeasibleSet`. -/
lemma fixedMeanFeasibleSet_def (K c_a : ℝ) :
    fixedMeanFeasibleSet K c_a =
      {V | V.secondMoment ≤ 2 * c_a * V.firstMoment ∧ V.firstMoment = K} := by rfl

@[simp, grind =] theorem mem_fixedMeanFeasibleSet_iff {K c_a : ℝ} {V : InterUpdatePMF} :
    V ∈ fixedMeanFeasibleSet K c_a ↔
      V.secondMoment ≤ 2 * c_a * V.firstMoment ∧ V.firstMoment = K := by rfl

/-- Maximum timing rate on the fixed-mean slice $\mathbb{E}[V] = K$ (Eq. (12)). -/
def fixedMeanCapacity (K c_a : ℝ) : ℝ := sSup (timingRate '' fixedMeanFeasibleSet K c_a)

/-- Definitional unfolding of `fixedMeanCapacity`. -/
lemma fixedMeanCapacity_def (K c_a : ℝ) :
    fixedMeanCapacity K c_a = sSup (timingRate '' fixedMeanFeasibleSet K c_a) := by rfl

/-- Convexity of `fixedMeanFeasibleSet K c_a` under `mixInterUpdatePMF` (Section III-C, l. 188). -/
theorem mixInterUpdatePMF_mem_fixedMeanFeasibleSet {a b : ℝ≥0} (hab : a + b = 1)
    {K c_a : ℝ} {V₁ V₂ : InterUpdatePMF}
    (h₁ : V₁ ∈ fixedMeanFeasibleSet K c_a) (h₂ : V₂ ∈ fixedMeanFeasibleSet K c_a) :
    mixInterUpdatePMF hab V₁ V₂ ∈ fixedMeanFeasibleSet K c_a := by
  have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have ha0 : 0 ≤ (a : ℝ) := NNReal.coe_nonneg a; have hb0 : 0 ≤ (b : ℝ) := NNReal.coe_nonneg b
  rw [mem_fixedMeanFeasibleSet_iff] at h₁ h₂ ⊢
  exact ⟨by
      rw [secondMoment_mixInterUpdatePMF, firstMoment_mixInterUpdatePMF]
      nlinarith [h₁.1, h₂.1],
    by rw [firstMoment_mixInterUpdatePMF, h₁.2, h₂.2]; linear_combination K * hab'⟩

/-- Concavity of timing rate on any fixed-mean slice $\mathbb{E}[V] = K$ (l. 188). -/
theorem add_mul_timingRate_le_mixInterUpdatePMF_of_fixedMean {a b : ℝ≥0} (hab : a + b = 1)
    {K : ℝ} {V₁ V₂ : InterUpdatePMF} (h₁ : V₁.firstMoment = K) (h₂ : V₂.firstMoment = K) :
    (a : ℝ) * V₁.timingRate + (b : ℝ) * V₂.timingRate ≤
      (mixInterUpdatePMF hab V₁ V₂).timingRate := by
  have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  have hmix_first : (mixInterUpdatePMF hab V₁ V₂).firstMoment = K := by
    rw [firstMoment_mixInterUpdatePMF, h₁, h₂]; linear_combination K * hab'
  have hK : 0 < K := h₁ ▸ V₁.firstMoment_pos
  rw [timingRate_def, timingRate_def, timingRate_def, h₁, h₂, hmix_first, ← mul_div_assoc,
    ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (add_mul_entropyBits_le_mixInterUpdatePMF hab V₁ V₂) hK.le

private lemma fixedMeanCapacity_le_one (K c_a : ℝ) : fixedMeanCapacity K c_a ≤ 1 := by
  rw [fixedMeanCapacity_def]
  rcases (timingRate '' fixedMeanFeasibleSet K c_a).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · exact csSup_le hne (by rintro _ ⟨V, _, rfl⟩; exact timingRate_le_one V)

/-- Two-stage fixed-mean decomposition of `ageConstrainedCapacity` (Section III-C, Eq. (12)). -/
theorem ageConstrainedCapacity_eq_sSup_fixedMeanCapacity {c_p c_a q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hcp : 1 / q ≤ c_p) (hca : minAvgAoIInf q ≤ c_a) :
    ageConstrainedCapacity c_p c_a q =
      sSup ((fun K ↦ fixedMeanCapacity K c_a) '' Set.Icc (1 / q) c_p) := by
  have hbdd : BddAbove ((fun K ↦ fixedMeanCapacity K c_a) '' Set.Icc (1 / q) c_p) :=
    ⟨1, by rintro _ ⟨K, _, rfl⟩; exact fixedMeanCapacity_le_one K c_a⟩
  have hopt := optimalPeriodicPMF_mem_ageFeasibleSet hq0 hq1 hca hcp
  refine le_antisymm ?_ ?_
  · rw [ageConstrainedCapacity_def]; refine csSup_le ⟨_, Set.mem_image_of_mem _ hopt⟩ ?_
    rintro _ ⟨V, hV, rfl⟩; rw [mem_ageFeasibleSet_iff] at hV
    exact (le_csSup (bddAbove_image_timingRate _)
      (Set.mem_image_of_mem _ (⟨hV.2.1, rfl⟩ : V ∈ fixedMeanFeasibleSet V.firstMoment c_a))).trans
      (le_csSup hbdd (Set.mem_image_of_mem _ (⟨hV.2.2.1, hV.2.2.2⟩ : _ ∈ Set.Icc _ _)))
  · refine csSup_le ⟨_, Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr hcp)⟩ ?_
    rintro _ ⟨K, hK, rfl⟩; dsimp only; rw [fixedMeanCapacity_def]
    rcases (timingRate '' fixedMeanFeasibleSet K c_a).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Real.sSup_empty]; exact ageConstrainedCapacity_nonneg c_p c_a q
    · refine csSup_le hne ?_; rintro _ ⟨V, hV, rfl⟩; rw [mem_fixedMeanFeasibleSet_iff] at hV
      exact timingRate_le_ageConstrainedCapacity (mem_ageFeasibleSet_iff.mpr
        ⟨hq0, hV.1, hV.2 ▸ hK.1, hV.2 ▸ hK.2⟩)

end FixedMeanDecomposition

/-! ### 4. Finite-Support Approximation and Upper Semicontinuity -/

section FiniteSupportAndUpperSemicontinuity

private def tailTruncReal (p : ℕ → ℝ) (K₀ m : ℕ) (a b : ℝ) (v : ℕ) : ℝ :=
  if v ≤ K₀ then p v else if v = m then a else if v = m + 1 then b else 0

private lemma tailTruncReal_nn {p : ℕ → ℝ} (hp : ∀ v, 0 ≤ p v) {K₀ m : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (v : ℕ) : 0 ≤ tailTruncReal p K₀ m a b v := by
  dsimp only [tailTruncReal]
  split_ifs <;> first | exact hp v | exact ha | exact hb | exact le_rfl

private lemma tailTruncReal_out {p : ℕ → ℝ} {K₀ m : ℕ} (hKm : K₀ + 1 ≤ m) {a b : ℝ}
    {v : ℕ} (hv : v ∉ Finset.range (m + 2)) : tailTruncReal p K₀ m a b v = 0 := by
  rw [Finset.mem_range, not_lt] at hv
  simp [tailTruncReal, show ¬ v ≤ K₀ by omega, show v ≠ m by omega, show v ≠ m + 1 by omega]

private lemma sum_tailTruncReal {K₀ m : ℕ} (hKm : K₀ + 1 ≤ m) (p : ℕ → ℝ) (a b : ℝ)
    (f : ℕ → ℝ) :
    (∑ v ∈ Finset.range (m + 2), tailTruncReal p K₀ m a b v * f v) =
      (∑ v ∈ Finset.range (K₀ + 1), p v * f v) + a * f m + b * f (m + 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico _ hKm]
  have h1 : ∑ v ∈ Finset.range (K₀ + 1), tailTruncReal p K₀ m a b v * f v =
      ∑ v ∈ Finset.range (K₀ + 1), p v * f v := Finset.sum_congr rfl fun v hv ↦ by
    simp [tailTruncReal, Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)]
  have h2 : ∑ v ∈ Finset.Ico (K₀ + 1) m, tailTruncReal p K₀ m a b v * f v = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by
      rw [Finset.mem_Ico] at hv
      simp [tailTruncReal, show ¬ v ≤ K₀ by omega, hv.2.ne, show v ≠ m + 1 by omega]
  rw [h1, h2, add_zero]
  simp [tailTruncReal, show ¬ m ≤ K₀ by omega, show ¬ m + 1 ≤ K₀ by omega]

private def tailTruncPMF (p : ℕ → ℝ) (hp0 : p 0 = 0) (hp_nn : ∀ v, 0 ≤ p v) (K₀ m : ℕ)
    (hKm : K₀ + 1 ≤ m) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsum : ∑ v ∈ Finset.range (m + 2), tailTruncReal p K₀ m a b v = 1) : InterUpdatePMF :=
  have hhas : HasSum (fun v ↦ ENNReal.ofReal (tailTruncReal p K₀ m a b v)) 1 := by
    rw [CompleteLattice.summable.hasSum_iff,
      tsum_eq_sum (s := Finset.range (m + 2)) fun v hv ↦ by simp [tailTruncReal_out hKm hv],
      ← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ tailTruncReal_nn hp_nn ha hb v),
      hsum, ENNReal.ofReal_one]
  { pmf := ⟨fun v ↦ ENNReal.ofReal (tailTruncReal p K₀ m a b v), hhas⟩
    apply_zero := by
      change ENNReal.ofReal (tailTruncReal p K₀ m a b 0) = 0; simp [tailTruncReal, hp0]
    summable_firstMoment := summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun v hv ↦ by
      change (ENNReal.ofReal _).toReal * _ = 0; simp [tailTruncReal_out hKm hv]
    summable_secondMoment := summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun v hv ↦ by
      change (ENNReal.ofReal _).toReal * _ = 0; simp [tailTruncReal_out hKm hv]
    summable_entropy := summable_of_ne_finset_zero (s := Finset.range (m + 2)) fun v hv ↦ by
      change Real.negMulLog (ENNReal.ofReal _).toReal = 0; simp [tailTruncReal_out hKm hv] }

/-- Mean-preserving, second-moment non-increasing finite-support truncation of any
`InterUpdatePMF`: given `V` and `ε > 0`, replacing the tail above a cutoff by `{m, m + 1}`
preserves `firstMoment`, does not increase `secondMoment`, and loses at most `ε` in
`timingRate`. -/
theorem exists_finiteSupport_interUpdatePMF (V : InterUpdatePMF) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (V' : InterUpdatePMF),
      1 ≤ K ∧ (∀ v : ℕ, K < v → V'.pmf v = 0) ∧
        V'.firstMoment = V.firstMoment ∧ V'.secondMoment ≤ V.secondMoment ∧
        V.timingRate - ε ≤ V'.timingRate := by
  let p : ℕ → ℝ := fun v ↦ (V.pmf v).toReal
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp V.summable_entropy.hasSum.tendsto_sum_nat
    (ε * V.firstMoment * Real.log 2) (mul_pos (mul_pos hε V.firstMoment_pos) hlog2)
  have hhead_ent : (∑' v : ℕ, Real.negMulLog (p v)) - ε * V.firstMoment * Real.log 2 ≤
      ∑ v ∈ Finset.range (K₀ + 1), Real.negMulLog (p v) := by
    have hd := hK₀ (K₀ + 1) (Nat.le_succ K₀); rw [Real.dist_eq, abs_sub_lt_iff] at hd; linarith
  let tailP : ℝ := ∑' k : ℕ, p (k + (K₀ + 1))
  have hsum_p := (summable_nat_add_iff (K₀ + 1)).mpr (summable_toReal_pmf V.pmf)
  have h_p_split : (∑ v ∈ Finset.range (K₀ + 1), p v) + tailP = 1 := by
    simpa [tailP, p, tsum_toReal_pmf] using
      (summable_toReal_pmf V.pmf).sum_add_tsum_nat_add (K₀ + 1)
  have htailP_nn : 0 ≤ tailP := tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg
  by_cases htail0 : tailP = 0
  · refine ⟨max K₀ 1, V, le_max_right K₀ 1, fun v hv ↦ ?_, rfl, le_rfl, sub_le_self _ hε.le⟩
    have hle : p ((v - (K₀ + 1)) + (K₀ + 1)) ≤ 0 :=
      (hsum_p.le_tsum (v - (K₀ + 1)) fun _ _ ↦ ENNReal.toReal_nonneg).trans htail0.le
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt (lt_of_le_of_lt (le_max_left K₀ 1) hv))] at hle
    exact (ENNReal.toReal_eq_zero_iff (V.pmf v)).mp
      (le_antisymm hle ENNReal.toReal_nonneg) |>.resolve_right (V.pmf.apply_ne_top v)
  · have htail_pos : 0 < tailP := lt_of_le_of_ne htailP_nn (Ne.symm htail0)
    let tailM1 : ℝ := ∑' k : ℕ, p (k + (K₀ + 1)) * ((k + (K₀ + 1) : ℕ) : ℝ)
    let tailM2 : ℝ := ∑' k : ℕ, p (k + (K₀ + 1)) * ((k + (K₀ + 1) : ℕ) : ℝ) ^ 2
    have hsum_m1 := (summable_nat_add_iff (K₀ + 1)).mpr V.summable_firstMoment
    have hsum_m2 := (summable_nat_add_iff (K₀ + 1)).mpr V.summable_secondMoment
    have hm1_split : (∑ v ∈ Finset.range (K₀ + 1), p v * (v : ℝ)) + tailM1 = V.firstMoment := by
      simpa [tailM1, p, firstMoment_def] using
        V.summable_firstMoment.sum_add_tsum_nat_add (K₀ + 1)
    have hm2_split :
        (∑ v ∈ Finset.range (K₀ + 1), p v * (v : ℝ) ^ 2) + tailM2 = V.secondMoment := by
      simpa [tailM2, p, secondMoment_def] using
        V.summable_secondMoment.sum_add_tsum_nat_add (K₀ + 1)
    have htail_lb : ((K₀ + 1 : ℕ) : ℝ) * tailP ≤ tailM1 := by
      rw [← tsum_mul_left]; refine (hsum_p.mul_left _).tsum_le_tsum (fun k ↦ ?_) hsum_m1
      rw [mul_comm ((K₀ + 1 : ℕ) : ℝ)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_add_left (K₀ + 1) k)
        ENNReal.toReal_nonneg
    let μ : ℝ := tailM1 / tailP
    have hμ_ge : ((K₀ + 1 : ℕ) : ℝ) ≤ μ := (le_div_iff₀ htail_pos).mpr (by linarith)
    let m : ℕ := ⌊μ⌋₊; have hKm : K₀ + 1 ≤ m := Nat.le_floor hμ_ge
    have hm_le : (m : ℝ) ≤ μ := Nat.floor_le ((Nat.cast_nonneg (K₀ + 1)).trans hμ_ge)
    have hlt_m : μ < (m : ℝ) + 1 := Nat.lt_floor_add_one μ
    let a : ℝ := ((m : ℝ) + 1 - μ) * tailP; let b : ℝ := (μ - (m : ℝ)) * tailP
    have ha0 : 0 ≤ a := mul_nonneg (by linarith) htailP_nn
    have hb0 : 0 ≤ b := mul_nonneg (by linarith) htailP_nn
    have ha_eq : a = ((m : ℝ) + 1) * tailP - tailM1 := by
      dsimp [a, μ]; have := htail_pos.ne'; field_simp
    have hb_eq : b = tailM1 - (m : ℝ) * tailP := by
      dsimp [b, μ]; have := htail_pos.ne'; field_simp
    have hsum1 : ∑ v ∈ Finset.range (m + 2), tailTruncReal p K₀ m a b v = 1 := by
      have h := sum_tailTruncReal hKm p a b (fun _ ↦ 1); simp only [mul_one] at h
      rw [h, ha_eq, hb_eq]; linarith
    let V' := tailTruncPMF p V.toReal_apply_zero (fun _ ↦ ENNReal.toReal_nonneg)
      K₀ m hKm a b ha0 hb0 hsum1
    have hV'_tr : ∀ v : ℕ, (V'.pmf v).toReal = tailTruncReal p K₀ m a b v := fun v ↦
      ENNReal.toReal_ofReal (tailTruncReal_nn (fun _ ↦ ENNReal.toReal_nonneg) ha0 hb0 v)
    have htsum_mul : ∀ f : ℕ → ℝ, (∑' v : ℕ, (V'.pmf v).toReal * f v) =
        (∑ v ∈ Finset.range (K₀ + 1), p v * f v) + a * f m + b * f (m + 1) := fun f ↦ by
      rw [tsum_eq_sum (s := Finset.range (m + 2)) fun v hv ↦ by
        rw [hV'_tr v, tailTruncReal_out hKm hv, zero_mul]]
      simp_rw [hV'_tr]; exact sum_tailTruncReal hKm p a b f
    have hm1_eq : V'.firstMoment = V.firstMoment := by
      rw [firstMoment_def, htsum_mul, ha_eq, hb_eq]; push_cast; linarith
    have hm2_le : V'.secondMoment ≤ V.secondMoment := by
      have hsec_tail : a * (m : ℝ) ^ 2 + b * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ tailM2 := by
        have hfun : (fun k : ℕ ↦ p (k + (K₀ + 1)) * ((2 * (m : ℝ) + 1) *
            ((k + (K₀ + 1) : ℕ) : ℝ) - (m : ℝ) * ((m : ℝ) + 1))) = fun k ↦
            (2 * (m : ℝ) + 1) * (p (k + (K₀ + 1)) * ((k + (K₀ + 1) : ℕ) : ℝ)) -
              (m : ℝ) * ((m : ℝ) + 1) * p (k + (K₀ + 1)) := by ext k; ring
        rw [show a * (m : ℝ) ^ 2 + b * ((m + 1 : ℕ) : ℝ) ^ 2 =
            (2 * (m : ℝ) + 1) * tailM1 - (m : ℝ) * ((m : ℝ) + 1) * tailP by
              rw [ha_eq, hb_eq]; push_cast; ring,
          show (2 * (m : ℝ) + 1) * tailM1 - (m : ℝ) * ((m : ℝ) + 1) * tailP =
            ∑' k : ℕ, p (k + (K₀ + 1)) * ((2 * (m : ℝ) + 1) * ((k + (K₀ + 1) : ℕ) : ℝ) -
              (m : ℝ) * ((m : ℝ) + 1)) by
            rw [hfun, (hsum_m1.mul_left _).tsum_sub (hsum_p.mul_left _), tsum_mul_left,
              tsum_mul_left]]
        exact ((hsum_m1.mul_left _).sub (hsum_p.mul_left _)).congr (fun k ↦ (congrFun hfun k).symm)
          |>.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
            (nat_sq_ge_linear m (k + (K₀ + 1))) ENNReal.toReal_nonneg) hsum_m2
      rw [secondMoment_def, htsum_mul]; linarith
    have hent_ge : V.entropyBits - ε * V.firstMoment ≤ V'.entropyBits := by
      have hsum_ent : ∑ v ∈ Finset.range (K₀ + 1), Real.negMulLog (p v) ≤
          ∑ v ∈ Finset.range (m + 2), Real.negMulLog (V'.pmf v).toReal :=
        (Finset.sum_congr rfl fun v hv ↦ by
          rw [hV'_tr v, tailTruncReal, ite_eq_left_iff.mpr (by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv); omega)]).trans_le
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun v _ _ ↦
            Real.negMulLog_nonneg ENNReal.toReal_nonneg
              (ENNReal.toReal_mono ENNReal.one_ne_top (V'.pmf.coe_le_one v)))
      have hV'_ent : V'.entropyBits * Real.log 2 =
          ∑ v ∈ Finset.range (m + 2), Real.negMulLog (V'.pmf v).toReal := by
        rw [entropyBits_def, div_mul_cancel₀ _ hlog2.ne', tsum_eq_sum (s := Finset.range (m + 2))
          fun v hv ↦ by rw [hV'_tr v, tailTruncReal_out hKm hv, Real.negMulLog_zero]]
      have hV_ent : V.entropyBits * Real.log 2 = ∑' v : ℕ, Real.negMulLog (p v) := by
        rw [entropyBits_def, div_mul_cancel₀ _ hlog2.ne']
      rw [sub_le_iff_le_add]; exact le_of_mul_le_mul_right (by linarith) hlog2
    have hrate_ge : V.timingRate - ε ≤ V'.timingRate := by
      rw [timingRate_def, timingRate_def, hm1_eq]
      have hd := div_le_div_of_nonneg_right hent_ge V.firstMoment_pos.le
      rwa [sub_div, mul_div_cancel_right₀ _ V.firstMoment_pos.ne'] at hd
    refine ⟨m + 1, V', by omega, fun v hv ↦ ?_, hm1_eq, hm2_le, hrate_ge⟩
    exact (ENNReal.toReal_eq_zero_iff (V'.pmf v)).mp
      (by rw [hV'_tr v, tailTruncReal_out hKm (by rw [Finset.mem_range]; omega)])
      |>.resolve_right (V'.pmf.apply_ne_top v)

/-- Finite-support truncation restricted to `ageFeasibleSet c_p c_a q`. -/
theorem exists_finiteSupport_interUpdatePMF_of_mem_ageFeasibleSet {c_p c_a q : ℝ}
    {V : InterUpdatePMF} (hV : V ∈ ageFeasibleSet c_p c_a q) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (V' : InterUpdatePMF),
      1 ≤ K ∧ (∀ v : ℕ, K < v → V'.pmf v = 0) ∧
        V' ∈ ageFeasibleSet c_p c_a q ∧
        V'.firstMoment = V.firstMoment ∧ V'.secondMoment ≤ V.secondMoment ∧
        V.timingRate - ε ≤ V'.timingRate := by
  obtain ⟨K, V', hK, hsupp, hm1, hm2, hrate⟩ := exists_finiteSupport_interUpdatePMF V hε
  rw [mem_ageFeasibleSet_iff] at hV
  exact ⟨K, V', hK, hsupp, mem_ageFeasibleSet_iff.mpr
    ⟨hV.1, hm1 ▸ hm2.trans hV.2.1, hm1 ▸ hV.2.2.1, hm1 ▸ hV.2.2.2⟩, hm1, hm2, hrate⟩

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma interUpdatePMF_negMulLog_le_bound (V : InterUpdatePMF) {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hsec : V.secondMoment ≤ M₂) (v : ℕ) :
    Real.negMulLog (V.pmf v).toReal ≤ 4 * M₂ ^ (3 / 4 : ℝ) * ((v : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [V.toReal_apply_zero]
  · have h_rpow : ∀ {p : ℝ}, 0 ≤ p → Real.negMulLog p ≤ 4 * p ^ (3 / 4 : ℝ) := fun {p} hp ↦ by
      rcases hp.eq_or_lt with rfl | hp'
      · simp
      · have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp' (-(1 / 4 : ℝ)))
        rw [Real.log_rpow hp'] at hlog
        have hmul := mul_le_mul_of_nonneg_left
          (by linarith : -(1 / 4 : ℝ) * Real.log p ≤ p ^ (-(1 / 4 : ℝ)))
          (by positivity : 0 ≤ 4 * p)
        have hlhs : 4 * p * (-(1 / 4 : ℝ) * Real.log p) = Real.negMulLog p := by
          rw [Real.negMulLog]; ring
        have hrhs : 4 * p * p ^ (-(1 / 4 : ℝ)) = 4 * p ^ (3 / 4 : ℝ) := by
          rw [mul_assoc]; nth_rw 1 [← Real.rpow_one p]; rw [← Real.rpow_add hp']; norm_num
        linarith
    have hvpos : (0 : ℝ) < (v : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)
    have hterm : (V.pmf v).toReal * (v : ℝ) ^ 2 ≤ M₂ := by
      have h := V.summable_secondMoment.le_tsum v
        fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
      rw [← secondMoment_def] at h; exact h.trans hsec
    have hrpow := Real.rpow_le_rpow ENNReal.toReal_nonneg
      ((le_div_iff₀ (sq_pos_of_pos hvpos)).mpr hterm) (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have hdiv_rpow : (M₂ / (v : ℝ) ^ 2) ^ (3 / 4 : ℝ) =
        M₂ ^ (3 / 4 : ℝ) * ((v : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      rw [Real.div_rpow hM₂ (sq_nonneg _), ← Real.rpow_natCast (v : ℝ) 2,
        ← Real.rpow_mul hvpos.le,
        show ((2 : ℕ) : ℝ) * (3 / 4 : ℝ) = 3 / 2 by norm_num, div_eq_mul_inv]
    rw [hdiv_rpow] at hrpow
    exact (h_rpow ENNReal.toReal_nonneg).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hrpow (by norm_num))

private lemma interUpdatePMF_tail_bounds (V : InterUpdatePMF) {M₂ : ℝ}
    (hsec : V.secondMoment ≤ M₂) {M : ℕ} (hM : 1 ≤ M) :
    1 - ∑ v ∈ Finset.range M, (V.pmf v).toReal ≤ M₂ / (M : ℝ) ^ 2 ∧
      V.firstMoment - ∑ v ∈ Finset.range M, (V.pmf v).toReal * (v : ℝ) ≤ M₂ / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hsp := V.summable_secondMoment.sum_add_tsum_nat_add M; rw [← secondMoment_def] at hsp
  have hhead : 0 ≤ ∑ v ∈ Finset.range M, (V.pmf v).toReal * (v : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum_m2 := (summable_nat_add_iff M).mpr V.summable_secondMoment
  have hsplit_p := (summable_toReal_pmf V.pmf).sum_add_tsum_nat_add M
  rw [tsum_toReal_pmf] at hsplit_p
  have hsplit_m1 := V.summable_firstMoment.sum_add_tsum_nat_add M
  rw [← firstMoment_def] at hsplit_m1
  refine ⟨(le_div_iff₀ (sq_pos_of_pos hMpos)).mpr ?_, (le_div_iff₀ hMpos).mpr ?_⟩
  · have hmul : (M : ℝ) ^ 2 * (∑' k : ℕ, (V.pmf (k + M)).toReal) ≤ M₂ := by
      rw [← tsum_mul_left]
      refine ((((summable_nat_add_iff M).mpr (summable_toReal_pmf V.pmf)).mul_left _).tsum_le_tsum
        (fun k ↦ ?_) hsum_m2).trans (by linarith)
      rw [mul_comm ((M : ℝ) ^ 2) _]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith)
        (by exact_mod_cast Nat.le_add_left M k)) ENNReal.toReal_nonneg
    rw [show 1 - ∑ v ∈ Finset.range M, (V.pmf v).toReal =
      ∑' k : ℕ, (V.pmf (k + M)).toReal by linarith, mul_comm]
    exact hmul
  · have hmul : (M : ℝ) * (∑' k : ℕ, (V.pmf (k + M)).toReal * ((k + M : ℕ) : ℝ)) ≤ M₂ := by
      rw [← tsum_mul_left]
      refine ((((summable_nat_add_iff M).mpr V.summable_firstMoment).mul_left _).tsum_le_tsum
        (fun k ↦ ?_) hsum_m2).trans (by linarith)
      have hMk : (M : ℝ) ≤ ((k + M : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left M k
      have hnn : 0 ≤ (V.pmf (k + M)).toReal * ((k + M : ℕ) : ℝ) :=
        mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      calc (M : ℝ) * ((V.pmf (k + M)).toReal * ((k + M : ℕ) : ℝ))
          ≤ ((k + M : ℕ) : ℝ) * ((V.pmf (k + M)).toReal * ((k + M : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hMk hnn
        _ = (V.pmf (k + M)).toReal * ((k + M : ℕ) : ℝ) ^ 2 := by ring
    rw [show V.firstMoment - ∑ v ∈ Finset.range M, (V.pmf v).toReal * (v : ℝ) =
      ∑' k : ℕ, (V.pmf (k + M)).toReal * ((k + M : ℕ) : ℝ) by linarith, mul_comm]
    exact hmul

private lemma exists_subseq_limit_interUpdatePMF (V : ℕ → InterUpdatePMF) {M₂ : ℝ} (hM₂ : 0 < M₂)
    (hsec : ∀ n, (V n).secondMoment ≤ M₂) :
    ∃ (φ : ℕ → ℕ) (Vstar : InterUpdatePMF), StrictMono φ ∧
      (∀ v : ℕ, Tendsto (fun k ↦ ((V (φ k)).pmf v).toReal) atTop (𝓝 (Vstar.pmf v).toReal)) ∧
      Vstar.secondMoment ≤ M₂ ∧
      Tendsto (fun k ↦ (V (φ k)).firstMoment) atTop (𝓝 Vstar.firstMoment) ∧
      Tendsto (fun k ↦ (V (φ k)).timingRate) atTop (𝓝 Vstar.timingRate) := by
  let x : ℕ → (ℕ → Set.Icc (0 : ℝ) 1) := fun n v ↦
    ⟨((V n).pmf v).toReal, ENNReal.toReal_nonneg,
      ENNReal.toReal_mono ENNReal.one_ne_top ((V n).pmf.coe_le_one v)⟩
  obtain ⟨p_lim, _, φ, hφ_mono, hφ_conv⟩ :=
    isCompact_univ.isSeqCompact (fun n ↦ Set.mem_univ (x n))
  let pStar : ℕ → ℝ := fun v ↦ (p_lim v : ℝ)
  have hp_t : ∀ v : ℕ, Tendsto (fun k ↦ ((V (φ k)).pmf v).toReal) atTop (𝓝 (pStar v)) :=
    fun v ↦ (continuous_subtype_val.continuousAt.tendsto).comp (tendsto_pi_nhds.mp hφ_conv v)
  have hp_nn : ∀ v : ℕ, 0 ≤ pStar v := fun v ↦ (p_lim v).2.1
  have hp_range : ∀ M : ℕ, 1 ≤ M → 1 - M₂ / (M : ℝ) ^ 2 ≤ ∑ v ∈ Finset.range M, pStar v ∧
      ∑ v ∈ Finset.range M, pStar v ≤ 1 := fun M hM ↦ by
    have ht := tendsto_finset_sum_real (Finset.range M) fun v _ ↦ hp_t v
    refine ⟨ge_of_tendsto ht (Eventually.of_forall fun k ↦ by
        linarith [(interUpdatePMF_tail_bounds (V (φ k)) (hsec (φ k)) hM).1]),
      le_of_tendsto ht (Eventually.of_forall fun k ↦ ?_)⟩
    have hsp := (summable_toReal_pmf (V (φ k)).pmf).sum_add_tsum_nat_add M
    have ht0 : 0 ≤ ∑' m : ℕ, ((V (φ k)).pmf (m + M)).toReal :=
      tsum_nonneg fun _ ↦ ENNReal.toReal_nonneg
    rw [tsum_toReal_pmf] at hsp; linarith
  have hsum_pStar : Summable pStar := summable_of_sum_range_le (c := 1) hp_nn fun M ↦
    if hM : M = 0 then by simp [hM] else (hp_range M (Nat.pos_of_ne_zero hM)).2
  have htsum_pStar : ∑' v : ℕ, pStar v = 1 := by
    have hdiv : Tendsto (fun M : ℕ ↦ 1 - M₂ / (M : ℝ) ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (((tendsto_const_nhds (x := M₂)).div_atTop
        tendsto_natCast_atTop_atTop).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)) |>.congr
        fun M ↦ by ring
    exact tendsto_nhds_unique hsum_pStar.hasSum.tendsto_sum_nat
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' hdiv tendsto_const_nhds
        (eventually_atTop.mpr ⟨1, fun M hM ↦ (hp_range M hM).1⟩)
        (eventually_atTop.mpr ⟨1, fun M hM ↦ (hp_range M hM).2⟩))
  have hhasSum_pStar : HasSum (fun v ↦ ENNReal.ofReal (pStar v)) 1 := by
    rw [CompleteLattice.summable.hasSum_iff, ← ENNReal.ofReal_tsum_of_nonneg hp_nn hsum_pStar,
      htsum_pStar, ENNReal.ofReal_one]
  have hsum_m2 : Summable (fun v : ℕ ↦ pStar v * (v : ℝ) ^ 2) :=
    summable_of_sum_range_le (c := M₂) (fun v ↦ mul_nonneg (hp_nn v) (sq_nonneg _)) fun M ↦
      le_of_tendsto (tendsto_finset_sum_real (Finset.range M) fun v _ ↦
        (hp_t v).mul tendsto_const_nhds) (Eventually.of_forall fun k ↦ by
          have hle := (V (φ k)).summable_secondMoment.sum_le_tsum (Finset.range M)
            fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
          rw [← secondMoment_def] at hle; exact hle.trans (hsec (φ k)))
  have hsum_m1 : Summable (fun v : ℕ ↦ pStar v * (v : ℝ)) :=
    Summable.of_nonneg_of_le (fun v ↦ mul_nonneg (hp_nn v) (Nat.cast_nonneg _))
      (fun v ↦ mul_le_mul_of_nonneg_left
        (by exact_mod_cast Nat.le_self_pow two_ne_zero v) (hp_nn v)) hsum_m2
  let bound : ℕ → ℝ := fun v ↦ 4 * M₂ ^ (3 / 4 : ℝ) * ((v : ℝ) ^ (3 / 2 : ℝ))⁻¹
  have hsum_bound : Summable bound :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _
  have h_ent_b : ∀ k v : ℕ, Real.negMulLog ((V (φ k)).pmf v).toReal ≤ bound v :=
    fun k v ↦ interUpdatePMF_negMulLog_le_bound (V (φ k)) hM₂.le (hsec (φ k)) v
  have hsum_ent : Summable (fun v : ℕ ↦ Real.negMulLog (pStar v)) :=
    Summable.of_nonneg_of_le (fun v ↦ Real.negMulLog_nonneg (hp_nn v) (p_lim v).2.2)
      (fun v ↦ le_of_tendsto ((Real.continuous_negMulLog.continuousAt.tendsto).comp (hp_t v))
        (Eventually.of_forall fun k ↦ h_ent_b k v)) hsum_bound
  let pPMF : PMF ℕ := ⟨fun v ↦ ENNReal.ofReal (pStar v), hhasSum_pStar⟩
  have htr : ∀ v : ℕ, (pPMF v).toReal = pStar v := fun v ↦ ENNReal.toReal_ofReal (hp_nn v)
  let Vstar : InterUpdatePMF :=
    { pmf := pPMF
      apply_zero := by
        change ENNReal.ofReal (pStar 0) = 0
        have hp0 : pStar 0 = 0 := tendsto_nhds_unique (hp_t 0)
          (by simp_rw [InterUpdatePMF.toReal_apply_zero]; exact tendsto_const_nhds)
        simp [hp0]
      summable_firstMoment := by simpa [htr] using hsum_m1
      summable_secondMoment := by simpa [htr] using hsum_m2
      summable_entropy := by simpa [htr] using hsum_ent }
  have hVstar_sec : Vstar.secondMoment ≤ M₂ := by
    rw [secondMoment_def]
    refine Real.tsum_le_of_sum_le (fun v ↦ mul_nonneg (by simp [Vstar, htr, hp_nn])
      (sq_nonneg _)) fun s ↦ le_of_tendsto (tendsto_finset_sum_real s fun v _ ↦ by
        simp only [Vstar, htr]; exact (hp_t v).mul tendsto_const_nhds)
        (Eventually.of_forall fun k ↦ by
          have hle := (V (φ k)).summable_secondMoment.sum_le_tsum s
            fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
          rw [← secondMoment_def] at hle; exact hle.trans (hsec (φ k)))
  have hm1_tendsto : Tendsto (fun k ↦ (V (φ k)).firstMoment) atTop (𝓝 Vstar.firstMoment) := by
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨M, hM_ge⟩ := exists_nat_gt (3 * M₂ / η)
    have hM1 : 1 ≤ M := by
      exact_mod_cast Nat.succ_le_of_lt
        (Nat.cast_pos.mp ((by positivity : 0 < 3 * M₂ / η).trans hM_ge))
    have hM_tail : M₂ / (M : ℝ) < η / 3 := by
      rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hM1) (by norm_num : (0 : ℝ) < 3)]
      rw [div_lt_iff₀ hη] at hM_ge; linarith
    have hfin_t : Tendsto (fun k ↦ ∑ v ∈ Finset.range M, ((V (φ k)).pmf v).toReal * (v : ℝ))
        atTop (𝓝 (∑ v ∈ Finset.range M, (Vstar.pmf v).toReal * (v : ℝ))) :=
      tendsto_finset_sum_real (Finset.range M) fun v _ ↦ by
        change Tendsto _ _ (𝓝 ((pPMF v).toReal * (v : ℝ)))
        rw [htr v]; exact (hp_t v).mul tendsto_const_nhds
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hfin_t (η / 3) (by positivity)
    refine ⟨K, fun k hk ↦ ?_⟩
    have h1 := (interUpdatePMF_tail_bounds (V (φ k)) (hsec (φ k)) hM1).2
    have h2 := (interUpdatePMF_tail_bounds Vstar hVstar_sec hM1).2
    have hsub_nn : ∀ W : InterUpdatePMF,
        0 ≤ W.firstMoment - ∑ v ∈ Finset.range M, (W.pmf v).toReal * (v : ℝ) := fun W ↦
      sub_nonneg.mpr (by
        rw [firstMoment_def]
        exact W.summable_firstMoment.sum_le_tsum (Finset.range M)
          (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)))
    have h3 := hK k hk; rw [Real.dist_eq, abs_lt] at h3 ⊢
    have := hsub_nn (V (φ k)); have := hsub_nn Vstar; constructor <;> linarith
  have hent_tendsto : Tendsto (fun k ↦ (V (φ k)).entropyBits) atTop (𝓝 Vstar.entropyBits) := by
    have htsum_t : Tendsto (fun k ↦ ∑' v : ℕ, Real.negMulLog ((V (φ k)).pmf v).toReal) atTop
        (𝓝 (∑' v : ℕ, Real.negMulLog (Vstar.pmf v).toReal)) :=
      tendsto_tsum_of_dominated_convergence hsum_bound (fun v ↦ by
        change Tendsto _ _ (𝓝 (Real.negMulLog (pPMF v).toReal))
        rw [htr v]; exact (Real.continuous_negMulLog.continuousAt.tendsto).comp (hp_t v))
        (Eventually.of_forall fun k v ↦ by
          rw [Real.norm_of_nonneg (Real.negMulLog_nonneg ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((V (φ k)).pmf.coe_le_one v)))]
          exact h_ent_b k v)
    simpa [entropyBits_def] using htsum_t.div_const (Real.log 2)
  exact ⟨φ, Vstar, hφ_mono,
    fun v ↦ by change Tendsto _ _ (𝓝 (pPMF v).toReal); rw [htr v]; exact hp_t v,
    hVstar_sec, hm1_tendsto, by
      simp_rw [timingRate_def]; exact hent_tendsto.div hm1_tendsto Vstar.firstMoment_pos.ne'⟩

/-- Sequential upper semicontinuity of `ageConstrainedCapacity c_p c_a q` at any `q > 0`:
if `c_p' → c_p`, `c_a' → c_a`, `q' → q`, and `δ → 0` with
`∀ᶠ n in atTop, R ≤ ageConstrainedCapacity (c_p' n) (c_a' n) (q' n) + δ n`, then
`R ≤ ageConstrainedCapacity c_p c_a q`. -/
theorem ageConstrainedCapacity_upperSemicontinuous
    {c_p c_a q : ℝ} (hq : 0 < q) {c_p' c_a' q' δ : ℕ → ℝ}
    (hcp' : Tendsto c_p' atTop (𝓝 c_p)) (hca' : Tendsto c_a' atTop (𝓝 c_a))
    (hq' : Tendsto q' atTop (𝓝 q)) (hδ : Tendsto δ atTop (𝓝 0)) {R : ℝ}
    (hR : ∀ᶠ n in atTop, R ≤ ageConstrainedCapacity (c_p' n) (c_a' n) (q' n) + δ n) :
    R ≤ ageConstrainedCapacity c_p c_a q := by
  by_cases hR0 : R ≤ 0
  · exact hR0.trans (ageConstrainedCapacity_nonneg c_p c_a q)
  have hR_pos : 0 < R := lt_of_not_ge hR0
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp <|
    hR.and ((hδ.eventually (gt_mem_nhds hR_pos)).and ((hq'.eventually (lt_mem_nhds hq)).and
      ((hcp'.eventually (gt_mem_nhds
        (show c_p < max c_p 0 + 1 by linarith [le_max_left c_p 0]))).and
      (hca'.eventually (gt_mem_nhds
        (show c_a < max c_a 0 + 1 by linarith [le_max_left c_a 0]))))))
  have hchoice : ∀ n : ℕ, ∃ V : InterUpdatePMF,
      V ∈ ageFeasibleSet (c_p' (N₀ + n)) (c_a' (N₀ + n)) (q' (N₀ + n)) ∧
      R - δ (N₀ + n) - 1 / ((n : ℝ) + 1) ≤ V.timingRate := fun n ↦ by
    let cp := c_p' (N₀ + n); let ca := c_a' (N₀ + n); let qn := q' (N₀ + n)
    have hn := hN₀ (N₀ + n) (Nat.le_add_right N₀ n)
    have hne : (timingRate '' ageFeasibleSet cp ca qn).Nonempty := by
      by_contra hemp
      have h0 : ageConstrainedCapacity cp ca qn = 0 := by
        rw [ageConstrainedCapacity_def, Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty]
      linarith [hn.1, hn.2.1]
    have hlt : ageConstrainedCapacity cp ca qn - 1 / ((n : ℝ) + 1) <
        sSup (timingRate '' ageFeasibleSet cp ca qn) := by
      rw [← ageConstrainedCapacity_def]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    obtain ⟨_, ⟨V, hV, rfl⟩, hV_rate⟩ := (lt_csSup_iff (bddAbove_image_timingRate _) hne).mp hlt
    exact ⟨V, hV, by linarith [hn.1, hV_rate]⟩
  choose V hV_mem hV_rate using hchoice
  have hV_sec : ∀ n : ℕ, (V n).secondMoment ≤ 2 * (max c_a 0 + 1) * (max c_p 0 + 1) := fun n ↦ by
    have hn := hN₀ (N₀ + n) (Nat.le_add_right N₀ n)
    have hfeas := mem_ageFeasibleSet_iff.mp (hV_mem n)
    exact hfeas.2.1.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn.2.2.2.2.le zero_le_two)
      (hfeas.2.2.2.trans hn.2.2.2.1.le) (V n).firstMoment_pos.le (by positivity))
  obtain ⟨φ, Vstar, hφ_mono, hp_tendsto, _, hm1_tendsto, hrate_tendsto⟩ :=
    exists_subseq_limit_interUpdatePMF V (by positivity) hV_sec
  have hshift : Tendsto (fun k ↦ N₀ + φ k) atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_left (φ k) N₀) hφ_mono.tendsto_atTop
  have hVstar_q : 1 / q ≤ Vstar.firstMoment :=
    le_of_tendsto_of_tendsto' (tendsto_const_nhds.div (hq'.comp hshift) hq.ne') hm1_tendsto
      fun k ↦ (mem_ageFeasibleSet_iff.mp (hV_mem (φ k))).2.2.1
  have hVstar_cp : Vstar.firstMoment ≤ c_p :=
    le_of_tendsto_of_tendsto' hm1_tendsto (hcp'.comp hshift)
      fun k ↦ (mem_ageFeasibleSet_iff.mp (hV_mem (φ k))).2.2.2
  have hVstar_sec : Vstar.secondMoment ≤ 2 * c_a * Vstar.firstMoment := by
    rw [secondMoment_def]
    refine Real.tsum_le_of_sum_le (fun v ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
      fun s ↦ le_of_tendsto_of_tendsto'
        (tendsto_finset_sum_real s fun v _ ↦
          (hp_tendsto v).mul (tendsto_const_nhds (x := (v : ℝ) ^ 2)))
        (((tendsto_const_nhds (x := (2 : ℝ))).mul (hca'.comp hshift)).mul hm1_tendsto)
        fun k ↦ by
          have hle := (V (φ k)).summable_secondMoment.sum_le_tsum s
            fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
          rw [← secondMoment_def] at hle
          exact hle.trans (mem_ageFeasibleSet_iff.mp (hV_mem (φ k))).2.1
  have hlhs_t : Tendsto (fun k ↦ R - δ (N₀ + φ k) - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 R) := by
    simpa using (tendsto_const_nhds.sub (hδ.comp hshift)).sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
  exact (le_of_tendsto_of_tendsto' hlhs_t hrate_tendsto fun k ↦ hV_rate (φ k)).trans
    (timingRate_le_ageConstrainedCapacity (mem_ageFeasibleSet_iff.mpr
      ⟨hq, hVstar_sec, hVstar_q, hVstar_cp⟩))

end FiniteSupportAndUpperSemicontinuity

end Papers.arxiv_2202_11682

end
