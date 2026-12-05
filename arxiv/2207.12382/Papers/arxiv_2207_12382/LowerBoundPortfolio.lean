module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Jon Ryu, Alankrita Bhatt, "On Confidence
   Sequences for Bounded Random Processes via Universal Gambling Strategies", arXiv:2207.12382,
   https://arxiv.org/abs/2207.12382, DOI: https://doi.org/10.1109/tit.2024.3448461. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_12382.LBUPPrior
public import Papers.arxiv_2207_12382.MixtureConfidenceSequence
public import Papers.arxiv_2207_12382.PinskerAndAsymptotics

import Papers.arxiv_2207_12382.AchievableWealth
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Lower-Bound Universal Portfolio Confidence Sequences and Hybrid Switching

This module formalizes the order-`n` lower-bound universal portfolio (LBUP) mixture bridge,
mid-interval confidence sequences around the empirical mean, boundary counterexamples at `t = 1`
and `δ = 1`, and the hybrid UP–LBUP switching strategy and its strict-inequality counterexamples
from `arXiv:2207.12382`, proved under standard Lean axioms.

## Main declarations

* `lbupWealthBound_le_upNormalizedWealth`, `lbup_mixturePortfolioWealth_ge`,
  `lbupWealthBound_iSup_ge_le`, `lbupWealthBound_exists_ge_le`, `lbupSublevelSet`, `lbupLower`,
  `lbupUpper`, `isOpen_lbupSublevelSet`, `sampleMean_mem_lbupInterval_and_max`,
  `lbup_interval_coverage_on_interior`, `lbup_interval_coverage`,
  `bernoulliQuarter_no_lbup_open_interval_at_one`,
  `not_sampleMean_mem_lbupSublevelSet_at_delta_one`
* `hybridUPPriorMeasure`, `hybridUPWealthBound`, `hybridUPCausalStrategy`,
  `measurable_hybridUPCausalStrategy`, `hybridUPWealthBound_le_gamblingWealth`,
  `hybridUPWealthBound_le_twoHorseWealthProcess`, `hybridUP_exists_ge_le`,
  `hybridUPWealthBound_lt_exact_at_one`, `not_exists_causalStrategy_wealth_eq_hybridUPWealthBound`

## Source correspondence (`arXiv:2207.12382`)

* `\label{thm:lbup}`, `\eqref{eq:lbup_wealth}` (`main_text.tex:925–954`) —
  `lbupWealthBound_le_upNormalizedWealth`, `lbup_mixturePortfolioWealth_ge`
* `\label{cor:lbup_interval}`, `\eqref{eq:largest_mid_interval}` (`main_text.tex:978–1009`) —
  `lbupWealthBound_iSup_ge_le`, `lbupWealthBound_exists_ge_le`, `lbupSublevelSet`, `lbupLower`,
  `lbupUpper`, `isOpen_lbupSublevelSet`, `sampleMean_mem_lbupInterval_and_max`,
  `lbup_interval_coverage_on_interior`, `lbup_interval_coverage`
* `\label{cor:hybridup}`, `\eqref{eq:hybrid_lbup_prior}`, `\eqref{eq:hybrid_wealth}`
  (`main_text.tex:1053–1071`) — `hybridUPPriorMeasure`, `hybridUPWealthBound`,
  `hybridUPCausalStrategy`, `measurable_hybridUPCausalStrategy`,
  `hybridUPWealthBound_le_gamblingWealth`, `hybridUPWealthBound_le_twoHorseWealthProcess`,
  `hybridUP_exists_ge_le`

## Formalization Notes (`arXiv:2207.12382`)

* **`\label{cor:lbup_interval}` (`main_text.tex:978–1004`)**: `\hat{\mu}_t \in
  (\breve{\mu}_t^\low, \breve{\mu}_t^\up) \subseteq (0, 1)` fails when `\hat{\mu}_t \in \{0, 1\}`
  (`bernoulliQuarter_no_lbup_open_interval_at_one`) and at `\delta = 1`
  (`not_sampleMean_mem_lbupSublevelSet_at_delta_one`); repaired for `\delta \in (0, 1)` in
  `lbup_interval_coverage_on_interior` and `lbup_interval_coverage`.
* **`\label{cor:hybridup}`, `\eqref{eq:hybrid_wealth}` (`main_text.tex:1053–1071`)**: the hybrid
  strategy strictly exceeds `\eqref{eq:hybrid_wealth}` (`hybridUPWealthBound_lt_exact_at_one`,
  `not_exists_causalStrategy_wealth_eq_hybridUPWealthBound`); proved as `≤` in
  `hybridUPWealthBound_le_twoHorseWealthProcess`.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_12382

open Filter Function MeasureTheory ProbabilityTheory Set Convexity
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

/-! ### Section 1: LBUP Mixture Normalized-Wealth and Portfolio-Wealth Bridges -/

/-- Order-`n` LBUP lower bound on `upNormalizedWealth` under `lbupPriorMeasure` on `[0, 1]^t`. -/
theorem lbupWealthBound_le_upNormalizedWealth {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    {t : ℕ} (y : Fin t → ℝ) (hy : ∀ i, y i ∈ Set.Icc 0 1) (ρ₀₁ : Fin (2 * n - 1) → ℝ)
    {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁) (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) :
    lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ ≤
      upNormalizedWealth (lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) m y := by
  let π := lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂
  have := isProbabilityMeasure_lbupPriorMeasure n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂
  rw [upNormalizedWealth_eq_integral_constBettorWealth π
    ((ae_mem_Ioo_lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂).mono fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩) m y]
  simpa only [one_mul] using
    lbupWealthBound_le_integral_constBettorWealth hn hm y hy ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ zero_le_one

/-- Normalized portfolio-wealth ratio form of the order-`n` LBUP lower bound for `0 < w₀`. -/
theorem lbup_mixturePortfolioWealth_ge {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    {t : ℕ} (y : Fin t → ℝ) (hy : ∀ i, y i ∈ Set.Icc 0 1) (ρ₀₁ : Fin (2 * n - 1) → ℝ)
    {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁) (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂)
    {w₀ : ℝ} (hw₀ : 0 < w₀) :
    lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ ≤
      mixturePortfolioWealth (lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) w₀ (1 / m) (1 / (1 - m)) y /
        w₀ :=
  (le_div_iff₀' hw₀).mpr (mixturePortfolioWealth_def _ _ _ _ _ ▸
    lbupWealthBound_le_integral_constBettorWealth hn hm y hy ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ hw₀.le)

/-! ### Section 2: LBUP Maximal Inequalities, Confidence Intervals, and Counterexamples -/

/-- Time-uniform `ℝ≥0∞`-supremum maximal inequality for `lbupWealthBound` on `[0, 1]` processes. -/
theorem lbupWealthBound_iSup_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ENNReal.ofReal (1 / δ) ≤ ⨆ t : {t : ℕ // 1 ≤ t},
      ENNReal.ofReal (lbupWealthBound n μ (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂)} ≤ δ := by
  have := isProbabilityMeasure_lbupPriorMeasure n hμ ρ₀₁ hη₀₁ ρ₀₂ hη₀₂
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (upNormalizedWealth_iSup_ge_le _
    (ae_mem_Ioo_lbupPriorMeasure n μ ρ₀₁ η₀₁ ρ₀₂ η₀₂) hY_meas hY_mem hμ hY_mean hδ)
  intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (iSup_mono fun t ↦ ENNReal.ofReal_le_ofReal
    (lbupWealthBound_le_upNormalizedWealth hn hμ _ (fun i ↦ hY_mem i.val ω) ρ₀₁ hη₀₁ ρ₀₂ hη₀₂))

/-- Time-uniform existential maximal inequality for `lbupWealthBound` on `[0, 1]` processes. -/
theorem lbupWealthBound_exists_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ t ≥ 1,
      1 / δ ≤ lbupWealthBound n μ (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂} ≤ δ := by
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    (lbupWealthBound_iSup_ge_le hn hY_meas hY_mem hμ hY_mean ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ hδ)
  rintro ω ⟨t, ht, hle⟩
  exact (ENNReal.ofReal_le_ofReal hle).trans (le_iSup
    (fun s : {s : ℕ // 1 ≤ s} ↦
      ENNReal.ofReal (lbupWealthBound n μ (fun i : Fin s ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂)) ⟨t, ht⟩)

/-- Strict sublevel set `{m ∈ Set.Ioo 0 1 | lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ < 1 / δ}`. -/
def lbupSublevelSet (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ δ : ℝ) : Set ℝ :=
  {m ∈ Set.Ioo 0 1 | lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ < 1 / δ}
/-- Definitional formula for `lbupSublevelSet`. -/
theorem lbupSublevelSet_def (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ δ : ℝ) : lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ =
      {m ∈ Set.Ioo 0 1 | lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ < 1 / δ} := by rfl
/-- Membership characterization for `lbupSublevelSet`. -/
@[simp, grind =] theorem mem_lbupSublevelSet_iff {n t : ℕ} {y : Fin t → ℝ}
    {ρ₀₁ : Fin (2 * n - 1) → ℝ} {η₀₁ : ℝ} {ρ₀₂ : Fin (2 * n - 1) → ℝ} {η₀₂ δ m : ℝ} :
    m ∈ lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ ↔
      m ∈ Set.Ioo 0 1 ∧ lbupWealthBound n m y ρ₀₁ η₀₁ ρ₀₂ η₀₂ < 1 / δ := Iff.rfl

/-- Lower endpoint of the largest open interval around `sampleMean y` in `lbupSublevelSet`. -/
def lbupLower (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ δ : ℝ) : ℝ :=
  sInf {l ∈ Set.Icc 0 (sampleMean y) |
    Set.Ioc l (sampleMean y) ⊆ lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ}
/-- Definitional formula for `lbupLower`. -/
theorem lbupLower_def (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ δ : ℝ) : lbupLower n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ = sInf
      {l ∈ Set.Icc 0 (sampleMean y) |
        Set.Ioc l (sampleMean y) ⊆ lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ} := by rfl

/-- Upper endpoint of the largest open interval around `sampleMean y` in `lbupSublevelSet`. -/
def lbupUpper (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ δ : ℝ) : ℝ :=
  sSup {u ∈ Set.Icc (sampleMean y) 1 |
    Set.Ico (sampleMean y) u ⊆ lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ}
/-- Definitional formula for `lbupUpper`. -/
theorem lbupUpper_def (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ δ : ℝ) : lbupUpper n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ = sSup
      {u ∈ Set.Icc (sampleMean y) 1 |
        Set.Ico (sampleMean y) u ⊆ lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ} := by rfl

/-- Openness of `lbupSublevelSet` whenever `-1 < η₀₁` and `-1 < η₀₂`. -/
theorem isOpen_lbupSublevelSet (n : ℕ) {t : ℕ} (y : Fin t → ℝ) (ρ₀₁ : Fin (2 * n - 1) → ℝ)
    {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁) (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) (δ : ℝ) :
    IsOpen (lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) := by
  rw [isOpen_iff_mem_nhds]; intro m hm; rw [mem_lbupSublevelSet_iff] at hm
  have hcont := (continuousOn_lbupWealthBound n y ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).continuousAt
    (Ioo_mem_nhds hm.1.1 hm.1.2)
  filter_upwards [Ioo_mem_nhds hm.1.1 hm.1.2, hcont.eventually (gt_mem_nhds hm.2)] with x hxI hlt
  exact mem_lbupSublevelSet_iff.mpr ⟨hxI, hlt⟩

private lemma lbupLower_eq_and_lbupUpper_eq_of_notMem {n t : ℕ} {y : Fin t → ℝ}
    (hμ_Icc : sampleMean y ∈ Set.Icc 0 1) {ρ₀₁ : Fin (2 * n - 1) → ℝ} {η₀₁ : ℝ}
    {ρ₀₂ : Fin (2 * n - 1) → ℝ} {η₀₂ δ : ℝ}
    (hnot : sampleMean y ∉ lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) :
    lbupLower n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ = sampleMean y ∧
      lbupUpper n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ = sampleMean y := by
  set μ := sampleMean y; set S := lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ
  have hL : {l ∈ Set.Icc 0 μ | Set.Ioc l μ ⊆ S} = {μ} := Set.ext fun l ↦
    ⟨fun ⟨⟨_, hlμ⟩, hsub⟩ ↦ hlμ.eq_or_lt.resolve_right fun hlt ↦ hnot (hsub ⟨hlt, le_rfl⟩),
      by rintro ⟨⟩; exact ⟨⟨hμ_Icc.1, le_rfl⟩, by simp⟩⟩
  have hU : {u ∈ Set.Icc μ 1 | Set.Ico μ u ⊆ S} = {μ} := Set.ext fun u ↦
    ⟨fun ⟨⟨hμu, _⟩, hsub⟩ ↦ (hμu.eq_or_lt.resolve_right fun hlt ↦ hnot (hsub ⟨le_rfl, hlt⟩)).symm,
      by rintro ⟨⟩; exact ⟨⟨le_rfl, hμ_Icc.2⟩, by simp⟩⟩
  rw [lbupLower_def, lbupUpper_def]
  change sInf {l ∈ Set.Icc 0 μ | Set.Ioc l μ ⊆ S} = μ ∧
    sSup {u ∈ Set.Icc μ 1 | Set.Ico μ u ⊆ S} = μ
  rw [hL, hU, csInf_singleton, csSup_singleton]; exact ⟨rfl, rfl⟩

/-- When `1 ≤ n`, `-1 < η₀₁, η₀₂`, `y i ∈ Set.Icc 0 1`, `sampleMean y ∈ Set.Ioo 0 1`, and
`δ ∈ Set.Ioo 0 1`, `Set.Ioo (lbupLower ...) (lbupUpper ...)` contains `sampleMean y`, lies inside
`lbupSublevelSet` and `Set.Ioo 0 1`, is the largest open interval around `sampleMean y` inside
`lbupSublevelSet`, and contains the conjugate-mixture sublevel set. -/
theorem sampleMean_mem_lbupInterval_and_max {n : ℕ} (hn : 1 ≤ n) {t : ℕ}
    {y : Fin t → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) (hmean : sampleMean y ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    sampleMean y ∈ Set.Ioo (lbupLower n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)
        (lbupUpper n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) ∧
      Set.Ioo (lbupLower n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) (lbupUpper n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) ⊆
        lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ ∧
      Set.Ioo (lbupLower n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) (lbupUpper n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) ⊆ Set.Ioo 0 1 ∧
      (∀ l u : ℝ, sampleMean y ∈ Set.Ioo l u →
        Set.Ioo l u ⊆ lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ →
        Set.Ioo l u ⊆
          Set.Ioo (lbupLower n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) (lbupUpper n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)) ∧
      {m ∈ Set.Ioo 0 1 |
        upNormalizedWealth (lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) m y < 1 / δ} ⊆
        Set.Ioo (lbupLower n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) (lbupUpper n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) := by
  set μ := sampleMean y; set S := lbupSublevelSet n y ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ
  let Lset : Set ℝ := {l ∈ Set.Icc 0 μ | Set.Ioc l μ ⊆ S}
  let Uset : Set ℝ := {u ∈ Set.Icc μ 1 | Set.Ico μ u ⊆ S}
  let Mset : Set ℝ :=
    {m ∈ Set.Ioo 0 1 | upNormalizedWealth (lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) m y < 1 / δ}
  have hL_bdd : BddBelow Lset := ⟨0, fun _ hl ↦ hl.1.1⟩
  have hU_bdd : BddAbove Uset := ⟨1, fun _ hu ↦ hu.1.2⟩
  have hL_ne : Lset.Nonempty := ⟨μ, ⟨hmean.1.le, le_rfl⟩, by simp⟩
  have hU_ne : Uset.Nonempty := ⟨μ, ⟨le_rfl, hmean.2.le⟩, by simp⟩
  have hM_sub_S : Mset ⊆ S := fun m hm ↦ mem_lbupSublevelSet_iff.mpr
    ⟨hm.1, (lbupWealthBound_le_upNormalizedWealth hn hm.1 y hy ρ₀₁ hη₀₁ ρ₀₂ hη₀₂).trans_lt hm.2⟩
  have hμ_M : μ ∈ Mset :=
    have := isProbabilityMeasure_lbupPriorMeasure n hmean ρ₀₁ hη₀₁ ρ₀₂ hη₀₂
    sampleMean_mem_upSingleStepSet _ (ae_mem_Ioo_lbupPriorMeasure n μ ρ₀₁ η₀₁ ρ₀₂ η₀₂)
      hy hδ hmean
  have hS_open : IsOpen S := isOpen_lbupSublevelSet n y ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ δ
  have hM_conv : Convex ℝ Mset := by
    have heq : Mset = {m ∈ Set.Ioo (0 : ℝ) 1 |
        (∫ b, constBettorWealth 1 b (1 / m) (1 / (1 - m)) y
          ∂lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂) < 1 / δ} := Set.ext fun m ↦
      and_congr_right fun hm ↦ by
        have := isProbabilityMeasure_lbupPriorMeasure n hm ρ₀₁ hη₀₁ ρ₀₂ hη₀₂
        rw [upNormalizedWealth_eq_integral_constBettorWealth _
          ((ae_mem_Ioo_lbupPriorMeasure n m ρ₀₁ η₀₁ ρ₀₂ η₀₂).mono fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩)]
    exact heq ▸
      convex_sublevel_integral_constBettorWealth_lbupPriorMeasure n y hy ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ _
  have hL_lt : ∀ m ∈ Mset, m ≤ μ → sInf Lset < m := fun m hm hmμ ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_open m (hM_sub_S hm)
    refine (csInf_le hL_bdd (a := max 0 (m - r / 2)) ⟨⟨le_max_left _ _,
      max_le hmean.1.le (by linarith)⟩, fun z hz ↦ ?_⟩).trans_lt (max_lt hm.1.1 (by linarith))
    rcases le_or_gt z m with hzm | hmz
    · refine hball ?_; rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [(le_max_right 0 (m - r / 2)).trans_lt hz.1]
    · exact hM_sub_S (hM_conv.ordConnected.out hm hμ_M ⟨hmz.le, hz.2⟩)
  have hU_gt : ∀ m ∈ Mset, μ ≤ m → m < sSup Uset := fun m hm hμm ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hS_open m (hM_sub_S hm)
    refine (lt_min hm.1.2 (by linarith)).trans_le (le_csSup hU_bdd (a := min 1 (m + r / 2))
      ⟨⟨le_min hmean.2.le (by linarith), min_le_left _ _⟩, fun z hz ↦ ?_⟩)
    rcases lt_or_ge z m with hzm | hmz
    · exact hM_sub_S (hM_conv.ordConnected.out hμ_M hm ⟨hz.1, hzm.le⟩)
    · refine hball ?_; rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [hz.2.trans_le (min_le_right 1 (m + r / 2))]
  have hμ_in_Ioo : μ ∈ Set.Ioo (sInf Lset) (sSup Uset) := ⟨hL_lt μ hμ_M le_rfl, hU_gt μ hμ_M le_rfl⟩
  have hIoo_sub_S : Set.Ioo (sInf Lset) (sSup Uset) ⊆ S := fun z ⟨hzl, hzu⟩ ↦ by
    rcases lt_or_ge z μ with hzμ | hμz
    · obtain ⟨l, hlL, hlz⟩ := exists_lt_of_csInf_lt hL_ne hzl; exact hlL.2 ⟨hlz, hzμ.le⟩
    · obtain ⟨u, huU, hzu'⟩ := (lt_csSup_iff hU_bdd hU_ne).mp hzu; exact huU.2 ⟨hμz, hzu'⟩
  have hmax : ∀ l u : ℝ, μ ∈ Set.Ioo l u → Set.Ioo l u ⊆ S →
      Set.Ioo l u ⊆ Set.Ioo (sInf Lset) (sSup Uset) := fun l u hμlu hsub ↦ by
    have hl0 : 0 ≤ l := by
      by_contra hlt; push Not at hlt
      linarith [(mem_lbupSublevelSet_iff.mp
        (hsub (a := l / 2) ⟨by linarith, by linarith [hmean.1, hμlu.2]⟩)).1.1]
    have hu1 : u ≤ 1 := by
      by_contra hgt; push Not at hgt
      linarith [(mem_lbupSublevelSet_iff.mp
        (hsub (a := (1 + u) / 2) ⟨by linarith [hmean.2, hμlu.1], by linarith⟩)).1.2]
    have hlL : l ∈ Lset := ⟨⟨hl0, hμlu.1.le⟩, fun z hz ↦ hsub ⟨hz.1, hz.2.trans_lt hμlu.2⟩⟩
    have huU : u ∈ Uset := ⟨⟨hμlu.2.le, hu1⟩, fun z hz ↦ hsub ⟨hμlu.1.trans_le hz.1, hz.2⟩⟩
    exact fun z hz ↦ ⟨(csInf_le hL_bdd hlL).trans_lt hz.1, hz.2.trans_le (le_csSup hU_bdd huU)⟩
  have hM_sub_Ioo : Mset ⊆ Set.Ioo (sInf Lset) (sSup Uset) := fun m hm ↦ by
    rcases le_total m μ with hmμ | hμm
    · exact ⟨hL_lt m hm hmμ, hmμ.trans_lt hμ_in_Ioo.2⟩
    · exact ⟨hμ_in_Ioo.1.trans_le hμm, hU_gt m hm hμm⟩
  rw [lbupLower_def, lbupUpper_def]
  exact ⟨hμ_in_Ioo, hIoo_sub_S, fun _ hz ↦ (mem_lbupSublevelSet_iff.mp (hIoo_sub_S hz)).1,
    hmax, hM_sub_Ioo⟩

/-- Time-uniform `1 - δ` confidence-interval coverage on the interior `sampleMean ∈ (0, 1)`. -/
theorem lbup_interval_coverage_on_interior {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | ∃ t ≥ 1, sampleMean (fun i : Fin t ↦ Y i.val ω) ∈ Set.Ioo 0 1 ∧
      μ ∉ Set.Ioo (lbupLower n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)
        (lbupUpper n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)} ≤ δ := by
  have := isProbabilityMeasure_lbupPriorMeasure n hμ ρ₀₁ hη₀₁ ρ₀₂ hη₀₂
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (upNormalizedWealth_exists_ge_le _
    (ae_mem_Ioo_lbupPriorMeasure n μ ρ₀₁ η₀₁ ρ₀₂ η₀₂) hY_meas hY_mem hμ hY_mean ⟨hδ.1, hδ.2.le⟩)
  rintro ω ⟨t, ht, hmean, hnot⟩; refine ⟨t, ht, ?_⟩; by_contra hlt; push Not at hlt
  exact hnot ((sampleMean_mem_lbupInterval_and_max hn (fun i ↦ hY_mem i.val ω) hmean
    ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ hδ).2.2.2.2 ⟨hμ, hlt⟩)

/-- Time-uniform `1 - δ` confidence-interval coverage when `sampleMean ∈ (0, 1)` a.s. -/
theorem lbup_interval_coverage {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {Y : ℕ → Ω → ℝ} (hY_meas : ∀ t, Measurable (Y t))
    (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1) {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    (hmean_ae : ∀ t, 1 ≤ t → ∀ᵐ ω ∂P, sampleMean (fun i : Fin t ↦ Y i.val ω) ∈ Set.Ioo 0 1)
    (ρ₀₁ : Fin (2 * n - 1) → ℝ) {η₀₁ : ℝ} (hη₀₁ : -1 < η₀₁)
    (ρ₀₂ : Fin (2 * n - 1) → ℝ) {η₀₂ : ℝ} (hη₀₂ : -1 < η₀₂) {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) :
    P.real {ω | ∃ t ≥ 1,
      μ ∉ Set.Ioo (lbupLower n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)
        (lbupUpper n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)} ≤ δ := by
  let G : Set Ω := {ω | ∀ t, 1 ≤ t → sampleMean (fun i : Fin t ↦ Y i.val ω) ∈ Set.Ioo 0 1}
  have hPGc : P Gᶜ = 0 := ae_iff.mp (ae_all_iff.mpr fun t ↦
    if ht : 1 ≤ t then (hmean_ae t ht).mono fun _ h _ ↦ h
    else Filter.Eventually.of_forall fun _ h ↦ absurd h ht)
  let E_int : Set Ω := {ω | ∃ t ≥ 1, sampleMean (fun i : Fin t ↦ Y i.val ω) ∈ Set.Ioo 0 1 ∧
    μ ∉ Set.Ioo (lbupLower n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)
      (lbupUpper n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)}
  have hsub : {ω | ∃ t ≥ 1,
      μ ∉ Set.Ioo (lbupLower n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)
        (lbupUpper n (fun i : Fin t ↦ Y i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ)} ⊆ E_int ∪ Gᶜ := by
    rintro ω ⟨t, ht, hnot⟩
    by_cases hωG : ω ∈ G <;> [exact Or.inl ⟨t, ht, hωG t ht, hnot⟩; exact Or.inr hωG]
  have hP_le := (measure_mono hsub).trans
    ((measure_union_le E_int Gᶜ).trans_eq (by rw [hPGc, add_zero]))
  exact (ENNReal.toReal_mono (measure_ne_top P E_int) hP_le).trans
    (lbup_interval_coverage_on_interior hn hY_meas hY_mem hμ hY_mean ρ₀₁ hη₀₁ ρ₀₂ hη₀₂ hδ)

/-- Counterexample on `(ℕ → Bool, bernoulliQuarterIIDMeasure)` with `bernoulliQuarterIIDProcess`:
at `t = 1`, `sampleMean ∈ {0, 1}` on every `ω`, so no open interval `(l, u)` satisfies
`sampleMean ∈ Set.Ioo l u ⊆ lbupSublevelSet`, and `Set.Ioo (lbupLower ...) (lbupUpper ...)`
misses `1 / 4` with probability `1` at `δ = 1 / 2`. -/
theorem bernoulliQuarter_no_lbup_open_interval_at_one (n : ℕ) :
    (∀ (ρ₀₁ : Fin (2 * n - 1) → ℝ) (η₀₁ : ℝ) (ρ₀₂ : Fin (2 * n - 1) → ℝ) (η₀₂ δ : ℝ)
        (ω : ℕ → Bool),
      ¬ ∃ l u : ℝ,
        sampleMean (fun i : Fin 1 ↦ bernoulliQuarterIIDProcess i.val ω) ∈ Set.Ioo l u ∧
          Set.Ioo l u ⊆ lbupSublevelSet n
            (fun i : Fin 1 ↦ bernoulliQuarterIIDProcess i.val ω) ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ) ∧
      bernoulliQuarterIIDMeasure.real {ω | ∃ t ≥ 1,
        (1 / 4 : ℝ) ∉ Set.Ioo
          (lbupLower n (fun i : Fin t ↦ bernoulliQuarterIIDProcess i.val ω) 0 0 0 0 (1 / 2))
          (lbupUpper n (fun i : Fin t ↦ bernoulliQuarterIIDProcess i.val ω) 0 0 0 0 (1 / 2))} =
        1 := by
  have hnot_Ioo : ∀ ω : ℕ → Bool,
      sampleMean (fun i : Fin 1 ↦ bernoulliQuarterIIDProcess i.val ω) ∉ Set.Ioo (0 : ℝ) 1 :=
    fun ω ↦ by cases h : ω 0 <;> simp [sampleMean_apply, h]
  refine ⟨fun ρ₀₁ η₀₁ ρ₀₂ η₀₂ δ ω ⟨l, u, hmem, hsub⟩ ↦
    hnot_Ioo ω (mem_lbupSublevelSet_iff.mp (hsub hmem)).1, ?_⟩
  have huniv : {ω : ℕ → Bool | ∃ t ≥ 1,
      (1 / 4 : ℝ) ∉ Set.Ioo
        (lbupLower n (fun i : Fin t ↦ bernoulliQuarterIIDProcess i.val ω) 0 0 0 0 (1 / 2))
        (lbupUpper n (fun i : Fin t ↦ bernoulliQuarterIIDProcess i.val ω) 0 0 0 0 (1 / 2))} =
      Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; refine ⟨1, le_rfl, ?_⟩
    have hy_Icc : ∀ i : Fin 1, bernoulliQuarterIIDProcess i.val ω ∈ Set.Icc (0 : ℝ) 1 :=
      fun i ↦ by fin_cases i; dsimp only; cases h : ω 0 <;> simp [h]
    obtain ⟨hL, hU⟩ := lbupLower_eq_and_lbupUpper_eq_of_notMem (sampleMean_mem_Icc le_rfl hy_Icc)
      fun h ↦ hnot_Ioo ω (mem_lbupSublevelSet_iff.mp h).1
    rw [hL, hU]; simp
  rw [huniv, probReal_univ]

/-- Boundary counterexample at `δ = 1 ∈ Set.Ioc 0 1` for `1 ≤ n` on `Y ≡ 1 / 2` under
`Measure.dirac ()`: `sampleMean = 1 / 2 ∈ Set.Ioo 0 1` and conditional mean `1 / 2` hold
everywhere, yet `1 / 2 ∉ lbupSublevelSet` at `δ = 1`. -/
theorem not_sampleMean_mem_lbupSublevelSet_at_delta_one {n : ℕ} (hn : 1 ≤ n) :
    let P : Measure Unit := Measure.dirac ()
    let Y : ℕ → Unit → ℝ := fun _ _ ↦ 1 / 2
    let hY_meas : ∀ t, Measurable (Y t) := fun _ ↦ measurable_const
    IsProbabilityMeasure P ∧ (∀ t ω, Y t ω ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ)) ∧
      sampleMean (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 ∧
      sampleMean (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) ∉
        lbupSublevelSet n (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) 0 0 0 0 1 := by
  intro P Y hY_meas
  have hce (t : ℕ) : P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ (1 / 2 : ℝ) :=
    Filter.Eventually.of_forall fun _ ↦
      congrFun (condExp_const ((prefixFiltration Y hY_meas).le t) (1 / 2 : ℝ)) ()
  have hmean : sampleMean (fun _ : Fin 1 ↦ (1 / 2 : ℝ)) = 1 / 2 := by simp [sampleMean_apply]
  have hm_Ioo : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨inferInstance, fun _ _ ↦ ⟨by norm_num [Y], by norm_num [Y]⟩, hce, by rwa [hmean], ?_⟩
  rw [hmean, mem_lbupSublevelSet_iff,
    lbupWealthBound_self_const hn hm_Ioo 1 0 neg_one_lt_zero 0 neg_one_lt_zero]; norm_num

/-! ### Section 3: Hybrid UP–LBUP Switching Strategy and Counterexamples -/

/-- Data-induced conjugate exponential-family prior on `(0, 1)` from prefix `y_pre`. -/
def hybridUPPriorMeasure (n : ℕ) (m : ℝ) {t_UP : ℕ} (y_pre : Fin t_UP → ℝ) : Measure ℝ :=
  lbupPriorMeasure n m (lbupRho n y_pre m) (lbupEta n y_pre m)
    (lbupRho n (fun i ↦ 1 - y_pre i) (1 - m)) (lbupEta n (fun i ↦ 1 - y_pre i) (1 - m))
/-- Definitional formula for `hybridUPPriorMeasure`. -/
theorem hybridUPPriorMeasure_def (n : ℕ) (m : ℝ) {t_UP : ℕ} (y_pre : Fin t_UP → ℝ) :
    hybridUPPriorMeasure n m y_pre = lbupPriorMeasure n m (lbupRho n y_pre m) (lbupEta n y_pre m)
      (lbupRho n (fun i ↦ 1 - y_pre i) (1 - m)) (lbupEta n (fun i ↦ 1 - y_pre i) (1 - m)) := by rfl
/-- At `t_UP = 0`, `hybridUPPriorMeasure` reduces to `ProbabilityTheory.betaMeasure 1 1`. -/
@[simp, grind =] theorem hybridUPPriorMeasure_zero (n : ℕ) (m : ℝ) (y_pre : Fin 0 → ℝ) :
    hybridUPPriorMeasure n m y_pre = ProbabilityTheory.betaMeasure 1 1 := by
  rw [hybridUPPriorMeasure_def, lbupRho_zero, lbupEta_zero, lbupRho_zero, lbupEta_zero,
    lbupPriorMeasure_zero_eq_betaMeasure_one_one]

/-- Hybrid UP–LBUP cumulative wealth lower bound at horizon `t ≥ t_UP`. -/
def hybridUPWealthBound (π_UP : Measure ℝ) (n : ℕ) (m w₀ : ℝ) (t_UP : ℕ) {t : ℕ} (ht : t_UP ≤ t)
    (y : Fin t → ℝ) : ℝ :=
  let y_pre : Fin t_UP → ℝ := fun i ↦ y ⟨i.val, i.isLt.trans_le ht⟩
  mixturePortfolioWealth π_UP w₀ (1 / m) (1 / (1 - m)) y_pre *
    (((1 - m) * expFamilyNorm n (lbupRho n y m) (lbupEta n y m) +
        m * expFamilyNorm n (lbupRho n (fun i ↦ 1 - y i) (1 - m))
          (lbupEta n (fun i ↦ 1 - y i) (1 - m))) /
      lbupPriorDenom n m (lbupRho n y_pre m) (lbupEta n y_pre m)
        (lbupRho n (fun i ↦ 1 - y_pre i) (1 - m)) (lbupEta n (fun i ↦ 1 - y_pre i) (1 - m)))
/-- Definitional formula for `hybridUPWealthBound`. -/
theorem hybridUPWealthBound_def (π_UP : Measure ℝ) (n : ℕ) (m w₀ : ℝ) (t_UP : ℕ) {t : ℕ}
    (ht : t_UP ≤ t) (y : Fin t → ℝ) : hybridUPWealthBound π_UP n m w₀ t_UP ht y =
      let y_pre : Fin t_UP → ℝ := fun i ↦ y ⟨i.val, i.isLt.trans_le ht⟩
      mixturePortfolioWealth π_UP w₀ (1 / m) (1 / (1 - m)) y_pre *
        (((1 - m) * expFamilyNorm n (lbupRho n y m) (lbupEta n y m) +
            m * expFamilyNorm n (lbupRho n (fun i ↦ 1 - y i) (1 - m))
              (lbupEta n (fun i ↦ 1 - y i) (1 - m))) /
          lbupPriorDenom n m (lbupRho n y_pre m) (lbupEta n y_pre m)
            (lbupRho n (fun i ↦ 1 - y_pre i) (1 - m))
            (lbupEta n (fun i ↦ 1 - y_pre i) (1 - m))) := by rfl

/-- Hybrid causal strategy switching from `upCausalStrategy π_UP` at `t_UP` to the data-induced
prior `hybridUPPriorMeasure` when `m ∈ Set.Ioo 0 1`. -/
def hybridUPCausalStrategy (π_UP : Measure ℝ) (n : ℕ) (m : ℝ) (t_UP s : ℕ)
    (x : Fin s → Fin 2 → ℝ) : StdSimplex ℝ (Fin 2) :=
  if ht : t_UP ≤ s then
    if m ∈ Set.Ioo (0 : ℝ) 1 then
      upCausalStrategy
        (hybridUPPriorMeasure n m fun i ↦ max 0 (min 1 (m * x ⟨i.val, i.isLt.trans_le ht⟩ 0)))
        (s - t_UP) (fun j ↦ x ⟨t_UP + j.val, by omega⟩)
    else upCausalStrategy π_UP s x
  else upCausalStrategy π_UP s x
/-- Definitional formula for `hybridUPCausalStrategy`. -/
theorem hybridUPCausalStrategy_def (π_UP : Measure ℝ) (n : ℕ) (m : ℝ) (t_UP s : ℕ)
    (x : Fin s → Fin 2 → ℝ) : hybridUPCausalStrategy π_UP n m t_UP s x =
      if ht : t_UP ≤ s then
        if m ∈ Set.Ioo (0 : ℝ) 1 then
          upCausalStrategy
            (hybridUPPriorMeasure n m fun i ↦ max 0 (min 1 (m * x ⟨i.val, i.isLt.trans_le ht⟩ 0)))
            (s - t_UP) (fun j ↦ x ⟨t_UP + j.val, by omega⟩)
        else upCausalStrategy π_UP s x
      else upCausalStrategy π_UP s x := by rfl

private lemma measurable_expFamilyKernel_joint {α : Type*} [MeasurableSpace α] (n : ℕ)
    {ρ : α → Fin (2 * n - 1) → ℝ} (hρ : Measurable ρ) {η : α → ℝ} (hη : Measurable η)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable fun p : ℝ × α ↦ expFamilyKernel n (ρ p.2) (η p.2) (φ p.1) := by
  simp_rw [expFamilyKernel_def]
  refine ((hφ.comp measurable_fst).pow (hη.comp measurable_snd)).mul (Real.measurable_exp.comp ?_)
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (((measurable_const.sub (hφ.comp measurable_fst)).pow_const (k.val + 1)).div_const
      (k.val + 1 : ℝ)).mul ((measurable_pi_apply k).comp (hρ.comp measurable_snd))

/-- Measurability of `hybridUPCausalStrategy π_UP n m t_UP s` for any `SFinite` prior `π_UP`. -/
theorem measurable_hybridUPCausalStrategy (π_UP : Measure ℝ) [SFinite π_UP] (n : ℕ) (m : ℝ)
    (t_UP s : ℕ) : Measurable (hybridUPCausalStrategy π_UP n m t_UP s) := by
  by_cases hcond : t_UP ≤ s ∧ m ∈ Set.Ioo (0 : ℝ) 1
  · rcases hcond with ⟨ht, hm⟩
    rw [show hybridUPCausalStrategy π_UP n m t_UP s = fun x : Fin s → Fin 2 → ℝ ↦
        upCausalStrategy (hybridUPPriorMeasure n m
          (fun i ↦ max 0 (min 1 (m * x ⟨i.val, i.isLt.trans_le ht⟩ 0))))
          (s - t_UP) (fun j ↦ x ⟨t_UP + j.val, by omega⟩) by
      funext x; simp [hybridUPCausalStrategy_def, ht, hm],
      StdSimplex.measurable_iff_toFun_comp_weights]
    let y_pre : (Fin s → Fin 2 → ℝ) → Fin t_UP → ℝ :=
      fun x i ↦ max 0 (min 1 (m * x ⟨i.val, i.isLt.trans_le ht⟩ 0))
    let y_bar : (Fin s → Fin 2 → ℝ) → Fin t_UP → ℝ := fun x i ↦ 1 - y_pre x i
    have hρη {g : (Fin s → Fin 2 → ℝ) → Fin t_UP → ℝ} (hg : Continuous g) (c : ℝ) :
        Continuous (fun x ↦ lbupRho n (g x) c) ∧ Continuous (fun x ↦ lbupEta n (g x) c) :=
      ⟨continuous_pi_iff.mpr fun k ↦ by simp_rw [lbupRho_apply]; fun_prop,
        by simp_rw [lbupEta_def]; fun_prop⟩
    obtain ⟨hρ₁, hη₁⟩ := hρη (g := y_pre) (by dsimp [y_pre]; fun_prop) m
    obtain ⟨hρ₂, hη₂⟩ := hρη (g := y_bar) (by dsimp [y_pre, y_bar]; fun_prop) (1 - m)
    have hden_cont : Continuous (fun x ↦ lbupPriorDenom n m (lbupRho n (y_pre x) m)
        (lbupEta n (y_pre x) m) (lbupRho n (y_bar x) (1 - m)) (lbupEta n (y_bar x) (1 - m))) := by
      simp_rw [lbupPriorDenom_def]
      exact (continuous_const.mul (continuous_expFamilyNorm hρ₁ hη₁ fun x ↦
          lt_of_lt_of_le neg_one_lt_zero (lbupEta_nonneg n (y_pre x) m))).add
        (continuous_const.mul (continuous_expFamilyNorm hρ₂ hη₂ fun x ↦
          lt_of_lt_of_le neg_one_lt_zero (lbupEta_nonneg n (y_bar x) (1 - m))))
    have hind {f : ℝ × (Fin s → Fin 2 → ℝ) → ℝ} {A : Set ℝ} (hA : MeasurableSet A)
        (hf : Measurable f) :
        Measurable fun p : ℝ × (Fin s → Fin 2 → ℝ) ↦ A.indicator (fun b' ↦ f (b', p.2)) p.1 := by
      convert hf.indicator (hA.prod MeasurableSet.univ) using 1
      ext ⟨b, _⟩; by_cases hb : b ∈ A <;> simp [hb]
    have hdens : Measurable fun p : ℝ × (Fin s → Fin 2 → ℝ) ↦ lbupPriorDensity n m
        (lbupRho n (y_pre p.2) m) (lbupEta n (y_pre p.2) m)
        (lbupRho n (y_bar p.2) (1 - m)) (lbupEta n (y_bar p.2) (1 - m)) p.1 := by
      simp_rw [lbupPriorDensity_apply, lbupPriorUnnorm_apply]
      exact ((hind measurableSet_Ioo (measurable_expFamilyKernel_joint n hρ₁.measurable
          hη₁.measurable (φ := fun b ↦ (1 - b) / (1 - m)) (by fun_prop))).add
        (hind measurableSet_Ioc (measurable_expFamilyKernel_joint n hρ₂.measurable
          hη₂.measurable (φ := fun b ↦ b / m) (by fun_prop)))).div
        (hden_cont.measurable.comp measurable_snd)
    have hprod : Measurable fun p : ℝ × (Fin s → Fin 2 → ℝ) ↦
        ∏ r : Fin (s - t_UP), (p.1 * p.2 ⟨t_UP + r.val, by omega⟩ 0 +
          (1 - p.1) * p.2 ⟨t_UP + r.val, by omega⟩ 1) := by fun_prop
    let μ_Ioo : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let Dfn : (Fin s → Fin 2 → ℝ) → ℝ := fun x ↦ ∫ b, (∏ r : Fin (s - t_UP),
      (b * x ⟨t_UP + r.val, by omega⟩ 0 + (1 - b) * x ⟨t_UP + r.val, by omega⟩ 1))
      ∂hybridUPPriorMeasure n m (y_pre x)
    let Nfn : (Fin s → Fin 2 → ℝ) → ℝ := fun x ↦ ∫ b, b * (∏ r : Fin (s - t_UP),
      (b * x ⟨t_UP + r.val, by omega⟩ 0 + (1 - b) * x ⟨t_UP + r.val, by omega⟩ 1))
      ∂hybridUPPriorMeasure n m (y_pre x)
    have hD : Measurable Dfn := by
      dsimp [Dfn]; simp_rw [hybridUPPriorMeasure_def, integral_lbupPriorMeasure_eq n hm]
      exact ((hdens.mul hprod).stronglyMeasurable.integral_prod_left (μ := μ_Ioo)).measurable
    have hN : Measurable Nfn := by
      dsimp [Nfn]; simp_rw [hybridUPPriorMeasure_def, integral_lbupPriorMeasure_eq n hm]
      exact ((hdens.mul (measurable_fst.mul hprod)).stronglyMeasurable.integral_prod_left
        (μ := μ_Ioo)).measurable
    have hp₀ : Measurable (fun x ↦ if 0 < Dfn x then min 1 (max 0 (Nfn x / Dfn x)) else 1 / 2) :=
      Measurable.ite (measurableSet_lt measurable_const hD)
        (measurable_const.min (measurable_const.max (hN.div hD))) measurable_const
    refine Measurable.of_eval fun j ↦ ?_; simp_rw [upCausalStrategy_def]
    fin_cases j <;> [exact hp₀; exact measurable_const.fun_sub hp₀]
  · rw [show hybridUPCausalStrategy π_UP n m t_UP s = upCausalStrategy π_UP s by
      funext x; rw [hybridUPCausalStrategy_def]; split_ifs with ht hm <;>
        first | rfl | exact absurd ⟨ht, hm⟩ hcond]
    exact measurable_upCausalStrategy π_UP s

private lemma prod_fin_split_mul {M : Type*} [CommMonoid M] {t_UP t : ℕ} (ht : t_UP ≤ t)
    (F : Fin t → M) : (∏ i : Fin t, F i) = (∏ i : Fin t_UP, F ⟨i.val, i.isLt.trans_le ht⟩) *
      ∏ j : Fin (t - t_UP), F ⟨t_UP + j.val, by omega⟩ := by
  rw [← (Fin.castOrderIso (Nat.add_sub_of_le ht)).toEquiv.prod_comp F, Fin.prod_univ_add]; rfl

private lemma sum_fin_split_add {t_UP t : ℕ} (ht : t_UP ≤ t) (F : Fin t → ℝ) :
    (∑ i : Fin t, F i) = (∑ i : Fin t_UP, F ⟨i.val, i.isLt.trans_le ht⟩) +
      ∑ j : Fin (t - t_UP), F ⟨t_UP + j.val, by omega⟩ := by
  rw [← (Fin.castOrderIso (Nat.add_sub_of_le ht)).toEquiv.sum_comp F, Fin.sum_univ_add]; rfl

private lemma upCausalStrategy_congr (π : Measure ℝ) {s₁ s₂ : ℕ} (hs : s₁ = s₂)
    {x₁ : Fin s₁ → Fin 2 → ℝ} {x₂ : Fin s₂ → Fin 2 → ℝ}
    (hx : ∀ r : Fin s₁, x₁ r = x₂ ⟨r.val, r.isLt.trans_eq hs⟩) :
    upCausalStrategy π s₁ x₁ = upCausalStrategy π s₂ x₂ := by
  subst hs; congr; ext r j; exact congrFun (hx r) j

private lemma gamblingWealth_hybridUPCausalStrategy_split (π_UP : Measure ℝ) (n : ℕ) {m : ℝ}
    (hm : m ∈ Set.Ioo 0 1) (w₀ : ℝ) {t_UP t : ℕ} (ht : t_UP ≤ t) (x : Fin t → Fin 2 → ℝ) :
    gamblingWealth (hybridUPCausalStrategy π_UP n m t_UP) w₀ t x =
      gamblingWealth (upCausalStrategy π_UP) w₀ t_UP (fun i ↦ x ⟨i.val, i.isLt.trans_le ht⟩) *
        gamblingWealth (upCausalStrategy (hybridUPPriorMeasure n m
          (fun i ↦ max 0 (min 1 (m * x ⟨i.val, i.isLt.trans_le ht⟩ 0))))) 1 (t - t_UP)
          (fun j ↦ x ⟨t_UP + j.val, by omega⟩) := by
  rw [gamblingWealth_def, gamblingWealth_def, gamblingWealth_def, one_mul,
    prod_fin_split_mul ht, mul_assoc]
  congr 1; congr 1
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [hybridUPCausalStrategy_def, not_le_of_gt i.isLt, ↓reduceDIte]
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [hybridUPCausalStrategy_def, Nat.le_add_right t_UP j.val, ↓reduceDIte, hm, ↓reduceIte]
    rw [upCausalStrategy_congr _ (Nat.add_sub_cancel_left t_UP j.val) (x₂ := fun r : Fin j.val ↦
      x ⟨t_UP + r.val, by have := r.isLt; have := j.isLt; omega⟩) fun _ ↦ rfl]

private lemma hybridUPWealthBound_eq_mul_lbupWealthBound (π_UP : Measure ℝ) (n : ℕ) (m w₀ : ℝ)
    {t_UP t : ℕ} (ht : t_UP ≤ t) (y : Fin t → ℝ) :
    let y_pre : Fin t_UP → ℝ := fun i ↦ y ⟨i.val, i.isLt.trans_le ht⟩
    hybridUPWealthBound π_UP n m w₀ t_UP ht y =
      mixturePortfolioWealth π_UP w₀ (1 / m) (1 / (1 - m)) y_pre *
        lbupWealthBound n m (fun j : Fin (t - t_UP) ↦ y ⟨t_UP + j.val, by omega⟩)
          (lbupRho n y_pre m) (lbupEta n y_pre m) (lbupRho n (fun i ↦ 1 - y_pre i) (1 - m))
          (lbupEta n (fun i ↦ 1 - y_pre i) (1 - m)) := by
  intro y_pre
  have hrho (z : Fin t → ℝ) (c : ℝ) : lbupRho n z c =
      lbupRho n (fun j : Fin (t - t_UP) ↦ z ⟨t_UP + j.val, by omega⟩) c +
        lbupRho n (fun i : Fin t_UP ↦ z ⟨i.val, i.isLt.trans_le ht⟩) c := by
    ext k; simp only [lbupRho_apply, Pi.add_apply]; rw [sum_fin_split_add ht, add_comm]
  have heta (z : Fin t → ℝ) (c : ℝ) : lbupEta n z c =
      lbupEta n (fun j : Fin (t - t_UP) ↦ z ⟨t_UP + j.val, by omega⟩) c +
        lbupEta n (fun i : Fin t_UP ↦ z ⟨i.val, i.isLt.trans_le ht⟩) c := by
    simp only [lbupEta_def, sum_fin_split_add ht, add_comm]
  rw [hybridUPWealthBound_def, lbupWealthBound_def, hrho y m, heta y m,
    hrho (fun i ↦ 1 - y i) (1 - m), heta (fun i ↦ 1 - y i) (1 - m)]

/-- Deterministic cumulative-wealth lower bound for `hybridUPCausalStrategy` on `[0, 1]^t`. -/
theorem hybridUPWealthBound_le_gamblingWealth (π_UP : Measure ℝ) [IsProbabilityMeasure π_UP]
    (hπ_UP : ∀ᵐ b ∂π_UP, b ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) {m : ℝ}
    (hm : m ∈ Set.Ioo 0 1) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {t_UP t : ℕ} (ht : t_UP ≤ t)
    {y : Fin t → ℝ} (hy : ∀ i, y i ∈ Set.Icc 0 1) :
    hybridUPWealthBound π_UP n m w₀ t_UP ht y ≤
      gamblingWealth (hybridUPCausalStrategy π_UP n m t_UP) w₀ t
        (fun i ↦ twoHorseOddsVec (y i) m) := by
  let y_pre : Fin t_UP → ℝ := fun i ↦ y ⟨i.val, i.isLt.trans_le ht⟩
  let y_suf : Fin (t - t_UP) → ℝ := fun j ↦ y ⟨t_UP + j.val, by omega⟩
  have hy_pre : ∀ i, y_pre i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ hy ⟨i.val, i.isLt.trans_le ht⟩
  have hy_suf : ∀ j, y_suf j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ hy ⟨t_UP + j.val, by omega⟩
  have hrec : (fun i : Fin t_UP ↦ max 0 (min 1 (m * twoHorseOddsVec (y_pre i) m 0))) = y_pre := by
    ext i; simp only [twoHorseOddsVec_zero, mul_div_cancel₀ _ hm.1.ne',
      min_eq_right (hy_pre i).2, max_eq_right (hy_pre i).1]
  have ho₁ : 0 ≤ 1 / m := one_div_nonneg.mpr hm.1.le
  have ho₂ : 0 ≤ 1 / (1 - m) := one_div_nonneg.mpr (sub_pos.mpr hm.2).le
  have hvec {k : ℕ} (z : Fin k → ℝ) : (fun i ↦ twoHorseOddsVec (z i) m) =
      fun i ↦ ![(1 / m) * z i, (1 / (1 - m)) * (1 - z i)] := by
    ext i j; fin_cases j <;> simp [div_eq_inv_mul]
  have hη₁ : -1 < lbupEta n y_pre m := lt_of_lt_of_le neg_one_lt_zero (lbupEta_nonneg n y_pre m)
  have hη₂ : -1 < lbupEta n (fun i ↦ 1 - y_pre i) (1 - m) :=
    lt_of_lt_of_le neg_one_lt_zero (lbupEta_nonneg n (fun i ↦ 1 - y_pre i) (1 - m))
  have hprob_post : IsProbabilityMeasure (hybridUPPriorMeasure n m y_pre) :=
    (hybridUPPriorMeasure_def n m y_pre).symm ▸
      isProbabilityMeasure_lbupPriorMeasure n hm _ hη₁ _ hη₂
  have hπ_post : ∀ᵐ b ∂hybridUPPriorMeasure n m y_pre, b ∈ Set.Icc (0 : ℝ) 1 :=
    (hybridUPPriorMeasure_def n m y_pre).symm ▸
      ((ae_mem_Ioo_lbupPriorMeasure n m _ _ _ _).mono fun _ hb ↦ ⟨hb.1.le, hb.2.le⟩)
  rw [gamblingWealth_hybridUPCausalStrategy_split π_UP n hm w₀ ht,
    hybridUPWealthBound_eq_mul_lbupWealthBound]
  dsimp only [y_pre, y_suf] at hrec hy_pre hy_suf hη₁ hη₂ hprob_post hπ_post ⊢
  rw [hrec, hvec, gamblingWealth_upCausalStrategy_constBettor π_UP hπ_UP w₀ ho₁ ho₂ hy_pre,
    hvec, gamblingWealth_upCausalStrategy_constBettor _ hπ_post 1 ho₁ ho₂ hy_suf]
  have hmix_nn : 0 ≤ mixturePortfolioWealth π_UP w₀ (1 / m) (1 / (1 - m))
      (fun i : Fin t_UP ↦ y ⟨i.val, i.isLt.trans_le ht⟩) := by
    rw [← gamblingWealth_upCausalStrategy_constBettor π_UP hπ_UP w₀ ho₁ ho₂ hy_pre, ← hvec]
    exact gamblingWealth_nonneg _ hw₀ fun i j ↦ twoHorseOddsVec_nonneg (hy_pre i) hm j
  refine mul_le_mul_of_nonneg_left ?_ hmix_nn
  rw [mixturePortfolioWealth_def, hybridUPPriorMeasure_def]
  simpa only [one_mul] using lbupWealthBound_le_integral_constBettorWealth hn hm _ hy_suf _ hη₁ _
    hη₂ zero_le_one

/-- Pathwise lower bound on `twoHorseWealthProcess (hybridUPCausalStrategy ...)` for `t ≥ t_UP`. -/
theorem hybridUPWealthBound_le_twoHorseWealthProcess {Ω : Type*} (π_UP : Measure ℝ)
    [IsProbabilityMeasure π_UP] (hπ_UP : ∀ᵐ b ∂π_UP, b ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n)
    {m : ℝ} (hm : m ∈ Set.Ioo 0 1) {w₀ : ℝ} (hw₀ : 0 ≤ w₀) {t_UP t : ℕ} (ht : t_UP ≤ t)
    {Y : ℕ → Ω → ℝ} (hY_mem : ∀ s ω, Y s ω ∈ Set.Icc 0 1) (ω : Ω) :
    hybridUPWealthBound π_UP n m w₀ t_UP ht (fun i : Fin t ↦ Y i.val ω) ≤
      twoHorseWealthProcess (hybridUPCausalStrategy π_UP n m t_UP) w₀ Y m t ω := by
  rw [twoHorseWealthProcess_def, gamblingWealthProcess_def]
  exact hybridUPWealthBound_le_gamblingWealth π_UP hπ_UP hn hm hw₀ ht fun i ↦ hY_mem i.val ω

/-- Time-uniform Ville maximal inequality for `hybridUPWealthBound` across `t ≥ max 1 t_UP`. -/
theorem hybridUP_exists_ge_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (π_UP : Measure ℝ) [IsProbabilityMeasure π_UP]
    (hπ_UP : ∀ᵐ b ∂π_UP, b ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : 1 ≤ n) (t_UP : ℕ)
    {Y : ℕ → Ω → ℝ} (hY_meas : ∀ t, Measurable (Y t)) (hY_mem : ∀ t ω, Y t ω ∈ Set.Icc 0 1)
    {μ : ℝ} (hμ : μ ∈ Set.Ioo 0 1)
    (hY_mean : ∀ t, P[Y t | (prefixFiltration Y hY_meas) t] =ᵐ[P] fun _ ↦ μ)
    {δ : ℝ} (hδ : δ ∈ Set.Ioc 0 1) :
    P.real {ω | ∃ (t : ℕ) (ht : max 1 t_UP ≤ t),
      1 / δ ≤ hybridUPWealthBound π_UP n μ 1 t_UP ((le_max_right 1 t_UP).trans ht)
        (fun i : Fin t ↦ Y i.val ω)} ≤ δ := by
  let b := hybridUPCausalStrategy π_UP n μ t_UP
  have hmart := martingale_twoHorseWealthProcess_of_eq hY_meas hY_mem hμ hY_mean
    (measurable_hybridUPCausalStrategy π_UP n μ t_UP) 1
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (ville_exists_div_ge hmart.supermartingale
    (twoHorseWealthProcess_nonneg b zero_le_one hY_mem hμ) (fun _ ↦ by simp) hδ.1)
  rintro ω ⟨t, ht, hge⟩; refine ⟨t, (le_max_left 1 t_UP).trans ht, ?_⟩
  rw [twoHorseWealthProcess_zero, div_one]
  exact hge.trans (hybridUPWealthBound_le_twoHorseWealthProcess π_UP hπ_UP hn hμ zero_le_one
    ((le_max_right 1 t_UP).trans ht) hY_mem ω)

private lemma exp_two_lt_nine : Real.exp 2 < 9 := by
  have hpow : (5 / 6 : ℝ) ^ 12 ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]) 12
  rw [← Real.exp_nat_mul, show (12 : ℕ) * -(1 / 6 : ℝ) = -2 by norm_num] at hpow
  have hgt : (1 : ℝ) < 9 * Real.exp (-2) :=
    (by norm_num : (1 : ℝ) < 9 * (5 / 6 : ℝ) ^ 12).trans_le (by linarith)
  have hprod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  nlinarith [mul_lt_mul_of_pos_left hgt (Real.exp_pos 2)]

private lemma hybridUPWealthBound_eval_at_zero_or_one (a : ℝ) (ha : a = 0 ∨ a = 1) :
    hybridUPWealthBound (ProbabilityTheory.betaMeasure 1 1) 1 (1 / 2) 1 0 (Nat.zero_le 1)
      (![a] : Fin 1 → ℝ) = (Real.exp 2 - 1) / 8 := by
  have := ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have hint_e : expFamilyNorm 1 (fun _ ↦ 2) 1 = (Real.exp 2 - 3) / 4 := by
    rw [expFamilyNorm_eq_intervalIntegral, intervalIntegral.integral_congr
      (g := fun x : ℝ ↦ x * Real.exp (2 - 2 * x)) fun x _ ↦ by
        rw [expFamilyKernel_def, Real.rpow_one, Fin.sum_univ_one]
        simp only [Fin.val_zero, zero_add, pow_one, Nat.cast_zero, div_one]; congr 2; ring]
    let F : ℝ → ℝ := fun x ↦ -(1 / 4 : ℝ) * (2 * x + 1) * Real.exp (2 - 2 * x)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (x * Real.exp (2 - 2 * x)) x :=
      fun x _ ↦ ((((((hasDerivAt_id x).const_mul 2).add_const 1).const_mul (-(1 / 4 : ℝ))).mul
        (((hasDerivAt_const x (2 : ℝ)).fun_sub ((hasDerivAt_id x).const_mul 2)).exp))).congr_deriv
        (by dsimp only [id]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]; dsimp only [F]; norm_num; ring
  have hzero := expFamilyNorm_one_zero_left (η := 1) (by norm_num)
  have h0ρ : lbupRho 1 (![0] : Fin 1 → ℝ) (1 / 2) = 0 := by ext k; fin_cases k; simp [lbupRho_apply]
  have h0η : lbupEta 1 (![0] : Fin 1 → ℝ) (1 / 2) = 1 := by simp [lbupEta_def]
  have h1ρ : lbupRho 1 (![1] : Fin 1 → ℝ) (1 / 2) = fun _ ↦ 2 := by
    ext k; fin_cases k; simp [lbupRho_apply]; norm_num
  have h1η : lbupEta 1 (![1] : Fin 1 → ℝ) (1 / 2) = 1 := by simp [lbupEta_def]; norm_num
  rw [hybridUPWealthBound_def]; dsimp only
  rw [mixturePortfolioWealth_zero, one_mul, lbupRho_zero, lbupEta_zero, lbupRho_zero, lbupEta_zero,
    lbupPriorDenom_zero, div_one, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  rcases ha with rfl | rfl
  · rw [show (fun i : Fin 1 ↦ 1 - (![0] : Fin 1 → ℝ) i) = ![1] by ext i; fin_cases i; norm_num,
      h0ρ, h0η, h1ρ, h1η, hzero, hint_e]; ring
  · rw [show (fun i : Fin 1 ↦ 1 - (![1] : Fin 1 → ℝ) i) = ![0] by ext i; fin_cases i; norm_num,
      h1ρ, h1η, h0ρ, h0η, hzero, hint_e]; ring

/-- Concrete strict-inequality witness at `t_UP = 0, t = 1, n = 1, m = 1 / 2, w₀ = 1, y = ![0]`:
`hybridUPWealthBound` equals `(Real.exp 2 - 1) / 8`, strictly below the exact wealth `1` of
`hybridUPCausalStrategy` under `ProbabilityTheory.betaMeasure 1 1`. -/
theorem hybridUPWealthBound_lt_exact_at_one :
    hybridUPWealthBound (ProbabilityTheory.betaMeasure 1 1) 1 (1 / 2) 1 0 (Nat.zero_le 1)
        (![0] : Fin 1 → ℝ) = (Real.exp 2 - 1) / 8 ∧
      hybridUPWealthBound (ProbabilityTheory.betaMeasure 1 1) 1 (1 / 2) 1 0 (Nat.zero_le 1)
          (![0] : Fin 1 → ℝ) <
        twoHorseWealthProcess
          (hybridUPCausalStrategy (ProbabilityTheory.betaMeasure 1 1) 1 (1 / 2) 0) 1
          (fun _ (_ : Unit) ↦ 0) (1 / 2) 1 () := by
  have heval := hybridUPWealthBound_eval_at_zero_or_one 0 (Or.inl rfl)
  refine ⟨heval, ?_⟩
  have := ProbabilityTheory.isProbabilityMeasureBeta zero_lt_one zero_lt_one
  have hπ := TauCeti.Probability.ae_mem_Icc_betaMeasure 1 1
  have hm : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hexact : twoHorseWealthProcess
      (hybridUPCausalStrategy (ProbabilityTheory.betaMeasure 1 1) 1 (1 / 2) 0) 1
      (fun _ (_ : Unit) ↦ 0) (1 / 2) 1 () = 1 := by
    rw [twoHorseWealthProcess_def, gamblingWealthProcess_def,
      gamblingWealth_hybridUPCausalStrategy_split (ProbabilityTheory.betaMeasure 1 1) 1 hm 1
        (Nat.zero_le 1), gamblingWealth_zero, one_mul, hybridUPPriorMeasure_zero,
      show (fun _ : Fin (1 - 0) ↦ twoHorseOddsVec (0 : ℝ) (1 / 2)) =
        fun i : Fin 1 ↦ ![(1 / (1 / 2 : ℝ)) * (![0] : Fin 1 → ℝ) i,
          (1 / (1 - 1 / 2 : ℝ)) * (1 - (![0] : Fin 1 → ℝ) i)] by
        ext i j; fin_cases i; fin_cases j <;> norm_num,
      gamblingWealth_upCausalStrategy_constBettor (ProbabilityTheory.betaMeasure 1 1) hπ 1
        (by norm_num) (by norm_num) (c := ![0]) (fun i ↦ by fin_cases i; simp),
      mixturePortfolioWealth_def]
    simp_rw [show ∀ b : ℝ,
        constBettorWealth 1 b (1 / (1 / 2 : ℝ)) (1 / (1 - 1 / 2 : ℝ)) (![0] : Fin 1 → ℝ) =
          2 * (1 - b) from fun b ↦ by rw [constBettorWealth_def, Fin.prod_univ_one]; norm_num]
    rw [integral_const_mul, integral_sub (integrable_const 1)
      ((TauCeti.Probability.integrable_pow_betaMeasure zero_lt_one zero_lt_one 1).congr
        (Filter.Eventually.of_forall fun b ↦ pow_one b)),
      integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_id_betaMeasure zero_lt_one zero_lt_one]; norm_num
  rw [heval, hexact]; linarith [exp_two_lt_nine]

/-- No causal betting strategy attains `hybridUPWealthBound (ProbabilityTheory.betaMeasure 1 1) 1
(1 / 2) 1 0` with exact pathwise equality across all `t` and `y ∈ [0, 1]^t`. -/
theorem not_exists_causalStrategy_wealth_eq_hybridUPWealthBound :
    ¬ ∃ b : (s : ℕ) → (Fin s → Fin 2 → ℝ) → StdSimplex ℝ (Fin 2),
      ∀ (t : ℕ) (y : Fin t → ℝ), (∀ i, y i ∈ Set.Icc 0 1) →
        gamblingWealth b 1 t (fun i ↦ twoHorseOddsVec (y i) (1 / 2)) =
          hybridUPWealthBound (ProbabilityTheory.betaMeasure 1 1) 1 (1 / 2) 1 0
            (Nat.zero_le t) y := by
  rintro ⟨b, hb⟩; let o : Fin 2 → ℝ := ![2, 2]
  let M : Set (Fin 2 → ℝ) := {v | ∃ y ∈ Set.Icc (0 : ℝ) 1, v = twoHorseOddsVec y (1 / 2)}
  let Ψ : (t : ℕ) → (Fin t → Fin 2 → ℝ) → ℝ := fun t x ↦
    hybridUPWealthBound (ProbabilityTheory.betaMeasure 1 1) 1 (1 / 2) 1 0 (Nat.zero_le t)
      (fun i ↦ (1 / 2 : ℝ) * x i 0)
  have ho_pos : ∀ j : Fin 2, 0 < o j := fun j ↦ by fin_cases j <;> norm_num [o]
  have ho_mem : ∀ j : Fin 2, basisOddsVec o j ∈ M := fun j ↦ by
    fin_cases j
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩; ext k; fin_cases k <;> norm_num [o]
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩; ext k; fin_cases k <;> norm_num [o]
  have h_eq : ∀ t (x : Fin t → Fin 2 → ℝ), (∀ i, x i ∈ M) →
      gamblingWealth b 1 t x = 1 * Ψ t x := fun t x hx ↦ by
    rw [one_mul]; let y : Fin t → ℝ := fun i ↦ (1 / 2 : ℝ) * x i 0
    have hy_spec : ∀ i, y i ∈ Set.Icc (0 : ℝ) 1 ∧ x i = twoHorseOddsVec (y i) (1 / 2) := fun i ↦ by
      obtain ⟨yi, hyi, hxi⟩ := hx i
      have heq : y i = yi := by dsimp [y]; rw [hxi, twoHorseOddsVec_zero]; ring
      exact ⟨heq ▸ hyi, heq ▸ hxi⟩
    conv_lhs => rw [funext fun i ↦ (hy_spec i).2]
    exact hb t y fun i ↦ (hy_spec i).1
  obtain ⟨hinit, hA1, _⟩ :=
    achievable_wealth_eq_init_and_consistency_and_convexity ho_pos ho_mem zero_lt_one h_eq
  have hstep := hA1 0 Fin.elim0 fun i ↦ Fin.elim0 i
  rw [hinit, Fin.sum_univ_two] at hstep
  have hΨ0 : Ψ 1 (Fin.snoc Fin.elim0 (basisOddsVec o 0)) = (Real.exp 2 - 1) / 8 := by
    dsimp only [Ψ]; rw [show (fun i : Fin 1 ↦ (1 / 2 : ℝ) * (Fin.snoc Fin.elim0 (basisOddsVec o 0) :
        Fin 1 → Fin 2 → ℝ) i 0) = ![1] by ext i; fin_cases i; simp [Fin.snoc, o]]
    exact hybridUPWealthBound_eval_at_zero_or_one 1 (Or.inr rfl)
  have hΨ1 : Ψ 1 (Fin.snoc Fin.elim0 (basisOddsVec o 1)) = (Real.exp 2 - 1) / 8 := by
    dsimp only [Ψ]; rw [show (fun i : Fin 1 ↦ (1 / 2 : ℝ) * (Fin.snoc Fin.elim0 (basisOddsVec o 1) :
        Fin 1 → Fin 2 → ℝ) i 0) = ![0] by ext i; fin_cases i; simp [Fin.snoc, o]]
    exact hybridUPWealthBound_eval_at_zero_or_one 0 (Or.inl rfl)
  rw [show o 0 = 2 from rfl, show o 1 = 2 from rfl, hΨ0, hΨ1] at hstep
  linarith [exp_two_lt_nine]

end Papers.arxiv_2207_12382

end
