module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexandra Rodkina,
   "Stabilizing multiple equilibria and cycles with noisy prediction-based control",
   arXiv:2208.08980 (v1), https://arxiv.org/abs/2208.08980, DOI:
   https://doi.org/10.3934/dcdsb.2021281. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_08980.BlockStochastic
public import Papers.arxiv_2208_08980.Examples

import Papers.arxiv_2208_08980.BlockStochWitness

/-!
# Exact 2-Cycle Threshold and Stochastic Active-Noise Window for Example 4.3

This module completes the analysis of the piecewise smooth infinite-derivative circulation block
`infDerivExampleMap` (`\label{ex:infder}`, `\eqref{ex:1}`) from Section 4 of Elena Braverman and
Alexandra Rodkina, *Stabilizing multiple equilibria and cycles with noisy prediction-based control*
(`arXiv:2208.08980v1`, `2_DCDS-B_201105_for_arXiv.tex`), proved
under standard Lean axioms:

1. **Exact critical 2-cycle threshold**: defines $\beta_{\mathrm{crit}} = 1 - 7\sqrt{2}/25 \in
   (0.604, 0.6041)$, exhibits the exact tangential period-$2$ cycle $\{19/20, 27/20\}$ at
   $\beta = \beta_{\mathrm{crit}}$, constructs two distinct period-$2$ cycles on
   $[29/50, \beta_{\mathrm{crit}})$, and rules out all period-$2$ cycles in
   $[0, 1) \times (6/5, 41/14)$ for $\beta \in (\beta_{\mathrm{crit}}, 1)$.
2. **Exact deterministic threshold $\beta_1$**: deduces finite stopping $k_0(\beta) < \top$ for all
   $\beta \in (\beta_{\mathrm{crit}}, 1)$, evaluates $\beta_1 = \beta_{\mathrm{crit}}$, and
   instantiates deterministic stabilization for every $\alpha_* \in (\beta_{\mathrm{crit}}, 1)$.
3. **Stochastic circulation block, active window, and active-noise regime**: establishes
   `IsStochCirculationBlock`, `HasBlockCirculation`, exact lower window thresholds
   $\beta_{21} = \beta_{23} = \underline{\beta}_2 = 27/50$, `HasActiveBeta2Window` with
   $65/100 \le \bar{\beta}_2$, exact active-noise threshold $\beta_3 = \beta_{\mathrm{crit}}$,
   existence of admissible sub-threshold controls $(\alpha, \ell)$ with $\alpha < \beta_3$, and
   probability-one stochastic stabilization on $(0, 41/14)$.

## Main declarations

* `Papers.«arxiv-2208.08980».infDerivBetaCrit`,
  `Papers.«arxiv-2208.08980».infDerivBetaCrit_bounds`,
  `Papers.«arxiv-2208.08980».two_cycle_infDerivExampleMap_at_betaCrit`,
  `Papers.«arxiv-2208.08980».exists_two_distinct_two_cycles_infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».no_two_cycle_infDerivExampleMap_of_gt_betaCrit`.
* `Papers.«arxiv-2208.08980».blockKZero_lt_top_infDerivExampleMap_of_gt_betaCrit`,
  `Papers.«arxiv-2208.08980».blockBetaOne_infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».blockBetaOne_infDerivExampleMap_bounds`,
  `Papers.«arxiv-2208.08980».infDerivExampleMap_tendsto_of_gt_betaCrit`.
* `Papers.«arxiv-2208.08980».isStochCirculationBlock_infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».hasBlockCirculation_infDerivExampleMap`,
  `Papers.«arxiv-2208.08980».infDeriv_beta2_and_activeWindow`,
  `Papers.«arxiv-2208.08980».infDeriv_beta3_and_activeNoise`,
  `Papers.«arxiv-2208.08980».infDerivExampleMap_prob_tendsto_eq_one_of_stochPBC`.

## Source correspondence

* `2_DCDS-B_201105_for_arXiv.tex` (`arXiv:2208.08980v1`):
  * `\label{ex:infder}` and `\eqref{ex:1}` (lines 773--847): `infDerivBetaCrit`,
    `infDerivBetaCrit_bounds`, `two_cycle_infDerivExampleMap_at_betaCrit`,
    `exists_two_distinct_two_cycles_infDerivExampleMap`,
    `no_two_cycle_infDerivExampleMap_of_gt_betaCrit`,
    `blockKZero_lt_top_infDerivExampleMap_of_gt_betaCrit`, `blockBetaOne_infDerivExampleMap`,
    `blockBetaOne_infDerivExampleMap_bounds`, `infDerivExampleMap_tendsto_of_gt_betaCrit`,
    `isStochCirculationBlock_infDerivExampleMap`, `hasBlockCirculation_infDerivExampleMap`,
    `infDeriv_beta2_and_activeWindow`, `infDeriv_beta3_and_activeNoise`,
    `infDerivExampleMap_prob_tendsto_eq_one_of_stochPBC`.
-/

public section

namespace Papers.arxiv_2208_08980

/-! ### 1. Piecewise Formulas and Elementary Helpers -/

private lemma sqrt_one_tenth_mul_sqrt_ten :
    Real.sqrt (1 / 10 : ℝ) * Real.sqrt 10 = 1 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt_three_tenths_mul_sqrt_ten :
    Real.sqrt (3 / 10 : ℝ) * Real.sqrt 10 = Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma infDeriv_eq_Icc_0_9 {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (9 / 10)) :
    infDerivExampleMap x = (163 / 63) * x := by
  rw [infDerivExampleMap_apply]
  rcases eq_or_lt_of_le hx.1 with rfl | hpos
  · simp
  · split_ifs <;> linarith [hx.2]

private lemma infDeriv_eq_Icc_9_1 {x : ℝ} (hx : x ∈ Set.Icc (9 / 10 : ℝ) 1) :
    infDerivExampleMap x = x + (10 / 7) * Real.sqrt 10 * Real.sqrt (1 - x) := by
  have hs1 : Real.sqrt (1 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [infDeriv_eq_Icc_0_9 ⟨by norm_num, le_rfl⟩, show (1 : ℝ) - 9 / 10 = 1 / 10 by norm_num]
    have hmul : Real.sqrt 10 * Real.sqrt (1 / 10 : ℝ) = 1 := by
      rw [mul_comm, sqrt_one_tenth_mul_sqrt_ten]
    rw [mul_assoc, hmul]; ring
  · rw [infDerivExampleMap_apply]
    split_ifs <;> try linarith [hx.2]
    have hcoef : (6 / 10 : ℝ) / ((42 / 100) * Real.sqrt (1 / 10)) = (10 / 7) * Real.sqrt 10 := by
      have h1 := sqrt_one_tenth_mul_sqrt_ten
      field_simp [hs1]; nlinarith [h1]
    rw [hcoef]

private lemma infDeriv_eq_Icc_65_32 {x : ℝ} (hx : x ∈ Set.Icc (6 / 5 : ℝ) (3 / 2)) :
    infDerivExampleMap x =
      x - (10 / 7) * Real.sqrt 10 / Real.sqrt 3 * Real.sqrt (x - 6 / 5) := by
  have hs3 : Real.sqrt (3 / 10 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt (3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · have hfix : infDerivExampleMap (6 / 5) = 6 / 5 :=
      (isFixedPt_infDerivExampleMap_iff (6 / 5)).mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [hfix]; simp
  · rw [infDerivExampleMap_apply]
    split_ifs <;> try linarith [hx.2]
    have hcoef : (6 / 10 : ℝ) / ((42 / 100) * Real.sqrt (3 / 10)) =
        (10 / 7) * Real.sqrt 10 / Real.sqrt 3 := by
      have h1 := sqrt_three_tenths_mul_sqrt_ten
      field_simp [hs3, hsq3]; nlinarith [h1]
    rw [hcoef]

private lemma infDeriv_eq_Icc_32_41 {x : ℝ} (hx : x ∈ Set.Icc (3 / 2 : ℝ) (41 / 14)) :
    infDerivExampleMap x = 2 * x - 41 / 14 := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [infDeriv_eq_Icc_65_32 ⟨by norm_num, le_rfl⟩,
      show (3 / 2 : ℝ) - 6 / 5 = 3 / 10 by norm_num]
    have hsq3 : Real.sqrt (3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h1 := sqrt_three_tenths_mul_sqrt_ten
    field_simp [hsq3]; nlinarith [h1]
  · rw [infDerivExampleMap_apply]; split_ifs <;> linarith [hx.2]

private lemma pbcMap_infDeriv_Icc_9_1 (β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (9 / 10 : ℝ) 1) :
    pbcMap infDerivExampleMap β x =
      1 - Real.sqrt (1 - x) ^ 2 +
        ((1 - β) * (10 / 7) * Real.sqrt 10) * Real.sqrt (1 - x) := by
  rw [pbcMap_apply, infDeriv_eq_Icc_9_1 hx, Real.sq_sqrt (by linarith [hx.2])]; ring

private lemma pbcMap_infDeriv_Icc_65_32 (β : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (6 / 5 : ℝ) (3 / 2)) :
    pbcMap infDerivExampleMap β x =
      6 / 5 + Real.sqrt (x - 6 / 5) ^ 2 -
        ((1 - β) * (10 / 7) * Real.sqrt 10 / Real.sqrt 3) * Real.sqrt (x - 6 / 5) := by
  rw [pbcMap_apply, infDeriv_eq_Icc_65_32 hx, Real.sq_sqrt (by linarith [hx.1])]; ring

private lemma pbcMap_infDeriv_9_10 (β : ℝ) :
    pbcMap infDerivExampleMap β (9 / 10) = 9 / 10 + (1 - β) * (10 / 7) := by
  rw [pbcMap_apply, infDeriv_eq_Icc_0_9 ⟨by norm_num, le_rfl⟩]; ring

private lemma pbcMap_infDeriv_3_2 (β : ℝ) :
    pbcMap infDerivExampleMap β (3 / 2) = 3 / 2 - (1 - β) * (10 / 7) := by
  rw [pbcMap_apply, infDeriv_eq_Icc_32_41 ⟨le_rfl, by norm_num⟩]; ring

private lemma pbcTraj_two_cycle_not_tendsto {g : ℝ → ℝ} {β a b : ℝ} (hne : a ≠ b)
    (hab : pbcMap g β a = b) (hba : pbcMap g β b = a) :
    ∀ xLim : ℝ, ¬ Filter.Tendsto (pbcTraj g (fun _ ↦ β) a) Filter.atTop (nhds xLim) := by
  have h2 : ∀ n : ℕ, pbcTraj g (fun _ ↦ β) a (2 * n) = a ∧
      pbcTraj g (fun _ ↦ β) a (2 * n + 1) = b := fun n ↦ by
    induction n with
    | zero =>
      refine ⟨pbcTraj_zero _ _ _, ?_⟩
      change pbcTraj g (fun _ ↦ β) a (0 + 1) = b
      rw [pbcTraj_succ, pbcTraj_zero, hab]
    | succ n ih =>
      have he : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      have h_even : pbcTraj g (fun _ ↦ β) a (2 * (n + 1)) = a := by
        rw [he, pbcTraj_succ, ih.2, hba]
      exact ⟨h_even, by rw [pbcTraj_succ, h_even, hab]⟩
  intro xLim hlim
  have hsub_e : Filter.Tendsto (fun n : ℕ ↦ 2 * n) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun n hn ↦ by omega⟩
  have hsub_o : Filter.Tendsto (fun n : ℕ ↦ 2 * n + 1) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop.mpr fun B ↦ Filter.eventually_atTop.mpr ⟨B, fun n hn ↦ by omega⟩
  have ha : Filter.Tendsto (fun n : ℕ ↦ pbcTraj g (fun _ ↦ β) a (2 * n))
      Filter.atTop (nhds a) :=
    (tendsto_const_nhds (x := a)).congr fun n ↦ ((h2 n).1).symm
  have hb : Filter.Tendsto (fun n : ℕ ↦ pbcTraj g (fun _ ↦ β) a (2 * n + 1))
      Filter.atTop (nhds b) :=
    (tendsto_const_nhds (x := b)).congr fun n ↦ ((h2 n).2).symm
  exact hne ((tendsto_nhds_unique ha (hlim.comp hsub_e)).trans
    (tendsto_nhds_unique (hlim.comp hsub_o) hb))

private lemma blockUpperCapReal_infDeriv_gt :
    (3 / 2 : ℝ) <
      blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) := by
  have hgmax_ge : (163 / 70 : ℝ) ≤ blockGMax infDerivExampleMap 0 infDerivK := by
    have hg9 : infDerivExampleMap (9 / 10) = 163 / 70 := by
      rw [infDeriv_eq_Icc_0_9 ⟨by norm_num, le_rfl⟩]; norm_num
    rw [← hg9]
    exact (blockGMax_bounds isCirculationBlock_infDerivExampleMap).2 (9 / 10)
      ⟨by rw [infDerivK_apply]; norm_num, by rw [infDerivK_apply]; norm_num⟩
  refine WithTop.coe_lt_coe.mp ?_
  rw [coe_blockUpperCapReal, blockUpperCap_apply]
  exact lt_min (WithTop.coe_lt_coe.mpr (by linarith)) (WithTop.coe_lt_coe.mpr (by norm_num))

/-! ### 2. Exact Critical 2-Cycle Threshold $\beta_{\mathrm{crit}} = 1 - 7\sqrt{2}/25$ -/

/-- Exact critical 2-cycle threshold $\beta_{\mathrm{crit}} = 1 - 7\sqrt{2} / 25 \approx 0.60402$
for `infDerivExampleMap`. -/
noncomputable def infDerivBetaCrit : ℝ := 1 - 7 * Real.sqrt 2 / 25

/-- Definitional unfolding of `infDerivBetaCrit`. -/
lemma infDerivBetaCrit_def : infDerivBetaCrit = 1 - 7 * Real.sqrt 2 / 25 := by rfl

/-- Tight numerical bracketing $604 / 1000 < \beta_{\mathrm{crit}} < 6041 / 10000$. -/
theorem infDerivBetaCrit_bounds :
    604 / 1000 < infDerivBetaCrit ∧ infDerivBetaCrit < 6041 / 10000 := by
  rw [infDerivBetaCrit_def]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith only [hs2, hnn]

/-- At $\beta = \beta_{\mathrm{crit}}$, $\{19 / 20, 27 / 20\}$ ($\{0.95, 1.35\}$) is an exact
period-$2$ cycle of `pbcMap infDerivExampleMap infDerivBetaCrit`. -/
theorem two_cycle_infDerivExampleMap_at_betaCrit :
    pbcMap infDerivExampleMap infDerivBetaCrit (19 / 20) = 27 / 20 ∧
    pbcMap infDerivExampleMap infDerivBetaCrit (27 / 20) = 19 / 20 := by
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt (3 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h10_20 : Real.sqrt 10 * Real.sqrt (1 / 20 : ℝ) = Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (10 : ℝ) * (1 / 20) = 2 / 4 by norm_num,
      Real.sqrt_div (by norm_num), hs4]
  have h10_320 : Real.sqrt 10 * Real.sqrt (3 / 20 : ℝ) = Real.sqrt 3 * Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_mul (by norm_num), show (10 : ℝ) * (3 / 20) = 3 * (2 / 4) by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_div (by norm_num), hs4]; ring
  constructor
  · rw [pbcMap_infDeriv_Icc_9_1 _ ⟨by norm_num, by norm_num⟩, infDerivBetaCrit_def,
      show (1 : ℝ) - 19 / 20 = 1 / 20 by norm_num, Real.sq_sqrt (by norm_num)]
    have hmul : (1 - (1 - 7 * Real.sqrt 2 / 25)) * (10 / 7) * Real.sqrt 10 *
        Real.sqrt (1 / 20) = 2 / 5 := by
      calc (1 - (1 - 7 * Real.sqrt 2 / 25)) * (10 / 7) * Real.sqrt 10 * Real.sqrt (1 / 20)
          = (2 * Real.sqrt 2 / 5) * (Real.sqrt 10 * Real.sqrt (1 / 20)) := by ring
        _ = (2 * Real.sqrt 2 / 5) * (Real.sqrt 2 / 2) := by rw [h10_20]
        _ = Real.sqrt 2 ^ 2 / 5 := by ring
        _ = 2 / 5 := by rw [hs2_sq]
    linarith [hmul]
  · rw [pbcMap_infDeriv_Icc_65_32 _ ⟨by norm_num, by norm_num⟩, infDerivBetaCrit_def,
      show (27 / 20 : ℝ) - 6 / 5 = 3 / 20 by norm_num, Real.sq_sqrt (by norm_num)]
    have hmul : (1 - (1 - 7 * Real.sqrt 2 / 25)) * (10 / 7) * Real.sqrt 10 / Real.sqrt 3 *
        Real.sqrt (3 / 20) = 2 / 5 := by
      calc (1 - (1 - 7 * Real.sqrt 2 / 25)) * (10 / 7) * Real.sqrt 10 / Real.sqrt 3 *
            Real.sqrt (3 / 20)
          = (2 * Real.sqrt 2 / 5) * (Real.sqrt 10 * Real.sqrt (3 / 20)) / Real.sqrt 3 := by ring
        _ = (2 * Real.sqrt 2 / 5) * (Real.sqrt 3 * Real.sqrt 2 / 2) / Real.sqrt 3 := by
            rw [h10_320]
        _ = Real.sqrt 2 ^ 2 / 5 := by field_simp [hs3_ne]
        _ = 2 / 5 := by rw [hs2_sq]
    linarith [hmul]

/-- For every $\beta \in [29 / 50, \beta_{\mathrm{crit}})$, `pbcMap infDerivExampleMap β` admits
two distinct period-$2$ cycles $(x_1, y_1)$ and $(x_2, y_2)$ in
$[9 / 10, 1) \times (6 / 5, 3 / 2]$. -/
theorem exists_two_distinct_two_cycles_infDerivExampleMap {β : ℝ}
    (hβ : β ∈ Set.Ico (29 / 50 : ℝ) infDerivBetaCrit) :
    ∃ x₁ y₁ x₂ y₂ : ℝ,
      x₁ ∈ Set.Ico (9 / 10 : ℝ) 1 ∧ y₁ ∈ Set.Ioc (6 / 5 : ℝ) (3 / 2) ∧
      x₂ ∈ Set.Ico (9 / 10 : ℝ) 1 ∧ y₂ ∈ Set.Ioc (6 / 5 : ℝ) (3 / 2) ∧
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧
      pbcMap infDerivExampleMap β x₁ = y₁ ∧ pbcMap infDerivExampleMap β y₁ = x₁ ∧
      pbcMap infDerivExampleMap β x₂ = y₂ ∧ pbcMap infDerivExampleMap β y₂ = x₂ := by
  set C := (1 - β) * (10 / 7) * Real.sqrt 10 with hC_def
  have hs10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1β_gt : 7 * Real.sqrt 2 / 25 < 1 - β := by
    have := hβ.2; rw [infDerivBetaCrit_def] at this; linarith
  have h1β_le : 1 - β ≤ 21 / 50 := by linarith [hβ.1]
  have hC_pos : 0 < C := mul_pos
    (mul_pos (by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]) (by norm_num)) hs10_pos
  have hC_sq_gt : 16 / 5 < C ^ 2 := by
    have hsq_lt : (7 * Real.sqrt 2 / 25) ^ 2 < (1 - β) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) h1β_gt
    have hC_sq : C ^ 2 = (1 - β) ^ 2 * (1000 / 49) := by
      rw [hC_def]; nlinarith only [hs10_sq]
    nlinarith only [hsq_lt, hs2_sq, hC_sq]
  have hC_le : C ≤ (3 / 5) * Real.sqrt 10 := by
    rw [hC_def]; nlinarith only [h1β_le, hs10_pos]
  set D := Real.sqrt (C ^ 2 - 16 / 5)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr (sub_pos.mpr hC_sq_gt)
  have hD_sq : D ^ 2 = C ^ 2 - 16 / 5 := Real.sq_sqrt (by linarith)
  have hD_lt_C : D < C := by nlinarith only [hD_pos, hC_pos, hD_sq]
  have hC_add_D_le : C + D ≤ (4 / 5) * Real.sqrt 10 := by
    have hrem : 0 ≤ (4 / 5) * Real.sqrt 10 - C := by linarith [hC_le, hs10_pos]
    have hmul : C * Real.sqrt 10 ≤ 6 := by nlinarith only [hC_le, hs10_sq, hs10_pos]
    have hsq : D ^ 2 ≤ ((4 / 5) * Real.sqrt 10 - C) ^ 2 := by nlinarith only [hD_sq, hs10_sq, hmul]
    nlinarith only [hD_pos, hrem, hsq]
  set u₁ := (C - D) / 8 with hu₁_def
  set u₂ := (C + D) / 8 with hu₂_def
  have hu₁_pos : 0 < u₁ := by linarith [hu₁_def, hD_lt_C]
  have hu₁_lt : u₁ < u₂ := by linarith [hu₁_def, hu₂_def, hD_pos]
  have hu₂_le : u₂ ^ 2 ≤ 1 / 10 := by
    have hsq : (C + D) ^ 2 ≤ ((4 / 5) * Real.sqrt 10) ^ 2 :=
      sq_le_sq' (by linarith [hC_pos, hD_pos, hs10_pos]) hC_add_D_le
    rw [hu₂_def]; nlinarith only [hsq, hs10_sq]
  have hmk : ∀ u : ℝ, 0 < u → u ^ 2 ≤ 1 / 10 → 4 * u ^ 2 - C * u + 1 / 5 = 0 →
      (1 - u ^ 2) ∈ Set.Ico (9 / 10 : ℝ) 1 ∧ (6 / 5 + 3 * u ^ 2) ∈ Set.Ioc (6 / 5 : ℝ) (3 / 2) ∧
      pbcMap infDerivExampleMap β (1 - u ^ 2) = 6 / 5 + 3 * u ^ 2 ∧
      pbcMap infDerivExampleMap β (6 / 5 + 3 * u ^ 2) = 1 - u ^ 2 := by
    intro u hu_pos hu_sq hquad
    have hx_mem : (1 - u ^ 2) ∈ Set.Ico (9 / 10 : ℝ) 1 :=
      ⟨by linarith, by nlinarith only [hu_pos]⟩
    have hy_mem : (6 / 5 + 3 * u ^ 2) ∈ Set.Ioc (6 / 5 : ℝ) (3 / 2) :=
      ⟨by nlinarith only [hu_pos], by linarith⟩
    refine ⟨hx_mem, hy_mem, ?_, ?_⟩
    · rw [pbcMap_infDeriv_Icc_9_1 β ⟨hx_mem.1, hx_mem.2.le⟩, ← hC_def,
        show 1 - (1 - u ^ 2) = u ^ 2 by ring, Real.sqrt_sq hu_pos.le]
      linarith
    · rw [pbcMap_infDeriv_Icc_65_32 β ⟨hy_mem.1.le, hy_mem.2⟩, ← hC_def,
        show 6 / 5 + 3 * u ^ 2 - 6 / 5 = (Real.sqrt 3 * u) ^ 2 by nlinarith only [hs3_sq],
        Real.sqrt_sq (mul_nonneg hs3_pos.le hu_pos.le)]
      have hterm : C / Real.sqrt 3 * (Real.sqrt 3 * u) = C * u := by field_simp [hs3_pos.ne']
      have hsq_term : (Real.sqrt 3 * u) ^ 2 = 3 * u ^ 2 := by nlinarith only [hs3_sq]
      rw [hsq_term, hterm]; linarith
  have hq₁ : 4 * u₁ ^ 2 - C * u₁ + 1 / 5 = 0 := by rw [hu₁_def]; nlinarith only [hD_sq]
  have hq₂ : 4 * u₂ ^ 2 - C * u₂ + 1 / 5 = 0 := by rw [hu₂_def]; nlinarith only [hD_sq]
  have hsq_lt : u₁ ^ 2 < u₂ ^ 2 := by nlinarith only [hu₁_pos, hu₁_lt]
  obtain ⟨hx₁, hy₁, hp₁, hq₁'⟩ := hmk u₁ hu₁_pos (by linarith) hq₁
  obtain ⟨hx₂, hy₂, hp₂, hq₂'⟩ := hmk u₂ (lt_trans hu₁_pos hu₁_lt) hu₂_le hq₂
  exact ⟨1 - u₁ ^ 2, 6 / 5 + 3 * u₁ ^ 2, 1 - u₂ ^ 2, 6 / 5 + 3 * u₂ ^ 2,
    hx₁, hy₁, hx₂, hy₂, by linarith, by linarith, hp₁, hq₁', hp₂, hq₂'⟩

/-- Above the critical threshold $\beta \in (\beta_{\mathrm{crit}}, 1)$, `pbcMap infDerivExampleMap`
at $\beta$ has no period-$2$ cycle $(d, c)$ with $d \in [0, 1)$ and $c \in (6 / 5, 41 / 14)$. -/
theorem no_two_cycle_infDerivExampleMap_of_gt_betaCrit {β : ℝ}
    (hβ : β ∈ Set.Ioo infDerivBetaCrit 1) :
    ∀ d c : ℝ, d ∈ Set.Icc (0 : ℝ) 1 → d < 1 → c ∈ Set.Ioo (6 / 5 : ℝ) (41 / 14) →
      pbcMap infDerivExampleMap β d = c → pbcMap infDerivExampleMap β c = d → False := by
  intro d c hd_Icc hd_lt1 hc_Ioo hGd hGc
  set t := (1 - β) * (10 / 7) with ht_def
  set C := t * Real.sqrt 10 with hC_def
  have hs10_pos : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  have hs10_sq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1β_pos : 0 < 1 - β := sub_pos.mpr hβ.2
  have h1β_lt : 1 - β < 7 * Real.sqrt 2 / 25 := by
    have := hβ.1; rw [infDerivBetaCrit_def] at this; linarith
  have ht_pos : 0 < t := mul_pos h1β_pos (by norm_num)
  have ht_lt : t < 2 * Real.sqrt 2 / 5 := by linarith [ht_def, h1β_lt]
  have ht_lt_35 : t < 3 / 5 := by nlinarith only [ht_lt, hs2_sq, Real.sqrt_nonneg 2]
  have hC_pos : 0 < C := mul_pos ht_pos hs10_pos
  have hC_sq_lt : C ^ 2 < 16 / 5 := by
    have htsq : t ^ 2 < (2 * Real.sqrt 2 / 5) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) ht_lt
    have hC_sq : C ^ 2 = 10 * t ^ 2 := by rw [hC_def]; nlinarith only [hs10_sq]
    nlinarith only [htsq, hs2_sq, hC_sq]
  have hC_eq : (1 - β) * (10 / 7) * Real.sqrt 10 = C := by rw [hC_def, ht_def]
  have hc_lt_32 : c < 3 / 2 := by
    rw [← hGd]
    rcases le_or_gt d (9 / 10) with hd9 | hd9
    · rw [pbcMap_apply, infDeriv_eq_Icc_0_9 ⟨hd_Icc.1, hd9⟩]
      have hlin : (1 - β) * ((163 / 63) * d) + β * d = d + (1 - β) * ((100 / 63) * d) := by ring
      rw [hlin]
      have hmul : (1 - β) * ((100 / 63) * d) ≤ t := by rw [ht_def]; nlinarith only [h1β_pos, hd9]
      linarith
    · rw [pbcMap_infDeriv_Icc_9_1 β ⟨hd9.le, hd_Icc.2⟩, hC_eq]
      set u := Real.sqrt (1 - d)
      have hu_le : u ≤ Real.sqrt (1 / 10) := Real.sqrt_le_sqrt (by linarith)
      have hs1_sq : Real.sqrt (1 / 10 : ℝ) ^ 2 = 1 / 10 := Real.sq_sqrt (by norm_num)
      have hCs1 : C * Real.sqrt (1 / 10) = t := by
        rw [hC_def, mul_assoc, mul_comm (Real.sqrt 10), sqrt_one_tenth_mul_sqrt_ten, mul_one]
      rcases le_or_gt (2 * Real.sqrt (1 / 10)) C with hCge | hClt
      · have hdiff : 1 - u ^ 2 + C * u ≤ 1 - Real.sqrt (1 / 10) ^ 2 + C * Real.sqrt (1 / 10) := by
          nlinarith only [hu_le, hCge]
        linarith [hdiff, hs1_sq, hCs1, ht_lt_35]
      · have hCsq25 : C ^ 2 < 2 / 5 := by
          have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 / 10 : ℝ)]) hClt
          nlinarith only [hsq, hs1_sq]
        have hcomp : 1 - u ^ 2 + C * u ≤ 1 + C ^ 2 / 4 := by
          nlinarith only [sq_nonneg (u - C / 2)]
        linarith [hcomp, hCsq25]
  have hd_gt_910 : 9 / 10 < d := by
    rw [← hGc, pbcMap_infDeriv_Icc_65_32 β ⟨hc_Ioo.1.le, hc_lt_32.le⟩, hC_eq]
    set v := Real.sqrt (c - 6 / 5)
    have hexp : (v - C / (2 * Real.sqrt 3)) ^ 2 = v ^ 2 - C / Real.sqrt 3 * v + C ^ 2 / 12 := by
      field_simp [hs3_pos.ne']; nlinarith only [hs3_sq]
    linarith [sq_nonneg (v - C / (2 * Real.sqrt 3)), hexp, hC_sq_lt]
  set u := Real.sqrt (1 - d)
  set v := Real.sqrt (c - 6 / 5)
  have hu_sq : u ^ 2 = 1 - d := Real.sq_sqrt (by linarith)
  have hv_sq : v ^ 2 = c - 6 / 5 := Real.sq_sqrt (by linarith [hc_Ioo.1])
  have hGd' : 1 - u ^ 2 + C * u = 6 / 5 + v ^ 2 := by
    have h := pbcMap_infDeriv_Icc_9_1 β ⟨hd_gt_910.le, hd_Icc.2⟩
    rw [hC_eq] at h; linarith [h, hGd, hu_sq, hv_sq]
  have hGc' : 6 / 5 + v ^ 2 - C / Real.sqrt 3 * v = 1 - u ^ 2 := by
    have h := pbcMap_infDeriv_Icc_65_32 β ⟨hc_Ioo.1.le, hc_lt_32.le⟩
    rw [hC_eq] at h; linarith [h, hGc, hu_sq, hv_sq]
  have hCv : C * u = C / Real.sqrt 3 * v := by linarith
  have hv_eq : v = Real.sqrt 3 * u := by
    have h1 : u = v / Real.sqrt 3 := by
      apply mul_left_cancel₀ hC_pos.ne'
      rw [hCv]; ring
    rw [h1]; field_simp [hs3_pos.ne']
  have hv_sq' : v ^ 2 = 3 * u ^ 2 := by rw [hv_eq]; nlinarith only [hs3_sq]
  have hquad : 4 * u ^ 2 + 1 / 5 = C * u := by linarith
  nlinarith only [sq_nonneg (4 * u - C / 2), hquad, hC_sq_lt]

/-! ### 3. Exact Deterministic Threshold $\beta_1 = \beta_{\mathrm{crit}}$ and Stabilization -/

/-- Finite stopping $k_0(\beta) < \top$ for every $\beta \in (\beta_{\mathrm{crit}}, 1)$ on
`infDerivExampleMap`. -/
theorem blockKZero_lt_top_infDerivExampleMap_of_gt_betaCrit {β : ℝ}
    (hβ : β ∈ Set.Ioo infDerivBetaCrit 1) :
    blockKZero infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) β < ⊤ := by
  by_contra hnot
  have htop : blockKZero infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) β = ⊤ :=
    top_unique (not_lt.mp hnot)
  have hblk := isCirculationBlock_infDerivExampleMap
  obtain ⟨_, hGd, hGc, _, _, _⟩ := isPeriodicPt_two_of_blockKZero_eq_top hblk htop
  obtain ⟨_, _, _, _, _, _, hdLim_Icc, hcLim_Icc⟩ := blockDCSeq_monotone_and_tendsto hblk β
  set d := blockDLim infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) β
  set c := blockCLim infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) β
  have hd_ge0 : (0 : ℝ) ≤ d :=
    le_trans (by simpa [infDerivK_apply] using (blockLowerKappa_spec hblk β).1.1) hdLim_Icc.1
  have hd_le1 : d ≤ 1 := by simpa [infDerivK_apply] using hdLim_Icc.2
  have hc_ge65 : (6 / 5 : ℝ) ≤ c := by simpa [infDerivK_apply] using hcLim_Icc.1
  have hd_lt1 : d < 1 := lt_of_le_of_ne hd_le1 fun heq ↦ by
    have hfix1 : pbcMap infDerivExampleMap β 1 = 1 :=
      pbcMap_of_isFixedPt ((isFixedPt_infDerivExampleMap_iff 1).mpr (Or.inr (Or.inl rfl))) β
    linarith [heq ▸ hGd, hfix1]
  have hc_gt65 : 6 / 5 < c := lt_of_le_of_ne hc_ge65 fun heq ↦ by
    have hfix65 : pbcMap infDerivExampleMap β (6 / 5) = 6 / 5 :=
      pbcMap_of_isFixedPt ((isFixedPt_infDerivExampleMap_iff (6 / 5)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) β
    linarith [heq ▸ hGc, hfix65]
  have hc_le41 : c ≤ 41 / 14 := by
    have hcap_le : blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ) ≤
        41 / 14 := by
      refine WithTop.coe_le_coe.mp ?_
      rw [coe_blockUpperCapReal, blockUpperCap_apply]
      exact min_le_right _ _
    have hκU := (blockUpperKappa_spec hblk β).1.2
    have hmax_le : max (infDerivK (2 * 0 + 3))
        (blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)) ≤
        41 / 14 := max_le (by rw [infDerivK_apply]; norm_num) hcap_le
    exact le_trans hcLim_Icc.2 (le_trans hκU hmax_le)
  have hc_lt41 : c < 41 / 14 := lt_of_le_of_ne hc_le41 fun heq ↦ by
    have hfix41 : pbcMap infDerivExampleMap β (41 / 14) = 41 / 14 :=
      pbcMap_of_isFixedPt ((isFixedPt_infDerivExampleMap_iff (41 / 14)).mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) β
    linarith [heq ▸ hGc, hfix41]
  exact no_two_cycle_infDerivExampleMap_of_gt_betaCrit hβ d c ⟨hd_ge0, hd_le1⟩ hd_lt1
    ⟨hc_gt65, hc_lt41⟩ hGd hGc

/-- Exact evaluation $\beta_1 = \beta_{\mathrm{crit}} = 1 - 7\sqrt{2} / 25$ for
`infDerivExampleMap` on $[0, 41 / 14]$. -/
theorem blockBetaOne_infDerivExampleMap :
    blockBetaOne infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = infDerivBetaCrit := by
  have hblk := isCirculationBlock_infDerivExampleMap
  have hbd := infDerivBetaCrit_bounds
  refine le_antisymm ?_ ?_
  · refine blockBetaOne_le_of_forall_kZero_lt_top hblk ?_ fun β hβ ↦
      blockKZero_lt_top_infDerivExampleMap_of_gt_betaCrit hβ
    rw [blockBetaZero_infDerivExampleMap.2]; linarith [hbd.1]
  · by_contra hlt; push Not at hlt
    obtain ⟨hc1, hc2⟩ := two_cycle_infDerivExampleMap_at_betaCrit
    have hnot := pbcTraj_two_cycle_not_tendsto (by norm_num : (19 / 20 : ℝ) ≠ 27 / 20) hc1 hc2
    obtain ⟨⟨xLim, _, _, hlim⟩, _⟩ := tendsto_of_gt_blockBetaOne_Ico hblk
      ⟨hlt, by linarith [hbd.2]⟩ ⟨le_rfl, by linarith [hbd.2]⟩
      (fun _ ↦ ⟨le_rfl, le_rfl⟩) (isPBCSolution_pbcTraj _ _ (19 / 20))
      (by rw [pbcTraj_zero, upperIoo_coe, infDerivK_apply]; norm_num)
    exact hnot xLim hlim

/-- Numerical bracketing $604 / 1000 < \beta_1 < 6041 / 10000$ for `infDerivExampleMap`. -/
theorem blockBetaOne_infDerivExampleMap_bounds :
    604 / 1000 < blockBetaOne infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus ∧
    blockBetaOne infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus < 6041 / 10000 :=
  blockBetaOne_infDerivExampleMap.symm ▸ infDerivBetaCrit_bounds

/-- Deterministic stabilization on $(0, 41 / 14)$ for `infDerivExampleMap` whenever
$\alpha_* \in (\beta_{\mathrm{crit}}, 1)$ (in particular $\alpha_* \ge 6041 / 10000$). -/
theorem infDerivExampleMap_tendsto_of_gt_betaCrit {αStar αTop : ℝ} {αSeq x : ℕ → ℝ}
    (hαStar : αStar ∈ Set.Ioo infDerivBetaCrit 1) (hαTop : αTop ∈ Set.Ico αStar 1)
    (hαSeq : ∀ n : ℕ, αSeq n ∈ Set.Icc αStar αTop)
    (hx : IsPBCSolution infDerivExampleMap αSeq x)
    (hx0 : x 0 ∈ Set.Ioo (0 : ℝ) (41 / 14)) :
    ∃ xLim ∈ Set.Ioo (0 : ℝ) (41 / 14),
      (xLim = 1 ∨ xLim = 11 / 10 ∨ xLim = 6 / 5) ∧
      Function.IsFixedPt infDerivExampleMap xLim ∧
      Filter.Tendsto x Filter.atTop (nhds xLim) := by
  have hαStar' : αStar ∈ Set.Ioo (blockBetaOne infDerivExampleMap 0 2 infDerivK
      ((41 / 14 : ℝ) : WithTop ℝ) infDerivLminus infDerivLplus) 1 := by
    rwa [blockBetaOne_infDerivExampleMap]
  have hx0' : x 0 ∈ upperIoo (infDerivK 0) ((41 / 14 : ℝ) : WithTop ℝ) := by
    rw [upperIoo_coe, infDerivK_apply]; simpa using hx0
  obtain ⟨⟨xLim, hxLim_mem, hfix, hlim⟩, _⟩ :=
    tendsto_of_gt_blockBetaOne_Ico isCirculationBlock_infDerivExampleMap
      hαStar' hαTop hαSeq hx hx0'
  rw [upperIoo_coe, infDerivK_apply] at hxLim_mem
  have hxLim_Ioo : xLim ∈ Set.Ioo (0 : ℝ) (41 / 14) := by simpa using hxLim_mem
  have hmem : xLim = 1 ∨ xLim = 11 / 10 ∨ xLim = 6 / 5 := by
    rcases (isFixedPt_infDerivExampleMap_iff xLim).mp hfix with
      rfl | rfl | rfl | rfl | rfl | rfl
    · linarith [hxLim_Ioo.1]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · linarith [hxLim_Ioo.2]
    · linarith [hxLim_Ioo.2]
  exact ⟨xLim, hxLim_Ioo, hmem, hfix, hlim⟩

/-! ### 4. Stochastic Circulation Block, Active Window, and Active-Noise Regime -/

/-- `infDerivExampleMap` satisfies `IsStochCirculationBlock` on $[0, 41 / 14]$ with
$m = 0, r = 2$. -/
theorem isStochCirculationBlock_infDerivExampleMap :
    IsStochCirculationBlock infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus := by
  refine isStochCirculationBlock_iff.mpr ⟨isCirculationBlock_infDerivExampleMap, fun p hp x hx ↦ ?_⟩
  intro hfix
  have hcases := (isFixedPt_infDerivExampleMap_iff x).mp hfix
  rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with rfl | rfl | rfl | rfl
  · rw [segIoo_of_add_one_lt (by omega)] at hx
    simp only [infDerivK_apply, Set.mem_Ioo] at hx; norm_num at hx
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [hx.1, hx.2]
  · rw [segIoo_of_add_one_lt (by omega)] at hx
    simp only [infDerivK_apply, Set.mem_Ioo] at hx; norm_num at hx
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [hx.1, hx.2]
  · rw [segIoo_of_add_one_lt (by omega)] at hx
    simp only [infDerivK_apply, Set.mem_Ioo] at hx; norm_num at hx
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [hx.1, hx.2]
  · rw [segIoo_of_le_add_one (by omega), upperIoo_coe] at hx
    simp only [infDerivK_apply, Set.mem_Ioo] at hx; norm_num at hx
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> linarith [hx.1, hx.2]

/-- Two-sided circulation overshoot `HasBlockCirculation` for `infDerivExampleMap` at
$\beta_0 = 27 / 50$. -/
theorem hasBlockCirculation_infDerivExampleMap :
    HasBlockCirculation infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus := by
  have hblk := isCirculationBlock_infDerivExampleMap
  rw [hasBlockCirculation_iff, blockBetaZero_infDerivExampleMap.2]
  constructor
  · rw [(blockLowerKappa_spec hblk (27 / 50)).2]
    have hbdd : BddAbove (pbcMap infDerivExampleMap (27 / 50) '' Set.Icc (infDerivK 0)
        (infDerivK (2 * 0 + 1))) :=
      (isCompact_Icc.image (continuous_pbcMap continuous_infDerivExampleMap _)).bddAbove
    have h9 : pbcMap infDerivExampleMap (27 / 50) (9 / 10) ≤
        sSup (pbcMap infDerivExampleMap (27 / 50) '' Set.Icc (infDerivK 0)
          (infDerivK (2 * 0 + 1))) :=
      le_csSup hbdd ⟨9 / 10,
        ⟨by rw [infDerivK_apply]; norm_num, by rw [infDerivK_apply]; norm_num⟩, rfl⟩
    rw [pbcMap_infDeriv_9_10] at h9
    have hK3 : infDerivK (2 * 0 + 3) = 6 / 5 := by rw [infDerivK_apply]; norm_num
    linarith
  · rw [(blockUpperKappa_spec hblk (27 / 50)).2]
    have hbdd : BddBelow (pbcMap infDerivExampleMap (27 / 50) ''
        Set.Icc (infDerivK (2 * 0 + 3))
          (max (infDerivK (2 * 0 + 3))
            (blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)))) :=
      (isCompact_Icc.image (continuous_pbcMap continuous_infDerivExampleMap _)).bddBelow
    have h32_mem : (3 / 2 : ℝ) ∈ Set.Icc (infDerivK (2 * 0 + 3))
        (max (infDerivK (2 * 0 + 3))
          (blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ))) :=
      ⟨by rw [infDerivK_apply]; norm_num,
        le_trans blockUpperCapReal_infDeriv_gt.le (le_max_right _ _)⟩
    have h32 : sInf (pbcMap infDerivExampleMap (27 / 50) ''
        Set.Icc (infDerivK (2 * 0 + 3))
          (max (infDerivK (2 * 0 + 3))
            (blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)))) ≤
        pbcMap infDerivExampleMap (27 / 50) (3 / 2) :=
      csInf_le hbdd ⟨3 / 2, h32_mem, rfl⟩
    rw [pbcMap_infDeriv_3_2] at h32
    have hK1 : infDerivK (2 * 0 + 1) = 1 := by rw [infDerivK_apply]; norm_num
    linarith

/-- Exact lower stochastic window thresholds $\beta_{21} = \beta_{23} = \underline{\beta}_2 =
27 / 50$, active window `HasActiveBeta2Window`, and upper window bounds
$65 / 100 \le \beta_{22}, \beta_{24}, \bar{\beta}_2$ for `infDerivExampleMap`. -/
theorem infDeriv_beta2_and_activeWindow :
    beta21 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 27 / 50 ∧
    beta23 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 27 / 50 ∧
    underBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 27 / 50 ∧
    HasActiveBeta2Window infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus ∧
    65 / 100 ≤ beta22 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus ∧
    65 / 100 ≤ beta24 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus ∧
    65 / 100 ≤ barBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus := by
  have hblk := isCirculationBlock_infDerivExampleMap
  have hcirc := hasBlockCirculation_infDerivExampleMap
  have hτ : blockTau infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 0 :=
    Nat.eq_zero_of_le_zero (blockTau_spec hblk hcirc).1
  have hθ : blockTheta infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 1 := by
    have := blockTheta_spec hblk hcirc; omega
  have hgL : ∀ x ∈ Set.Icc (infDerivK 0) (infDerivK 1),
      (infDerivExampleMap x : WithTop ℝ) ≤
        equilAt infDerivK 4 ((41 / 14 : ℝ) : WithTop ℝ) 4 := by
    intro x hx
    rw [equilAt_of_ge le_rfl]
    refine WithTop.coe_le_coe.mpr ?_
    have hx' : x ∈ Set.Icc (0 : ℝ) 1 := by simpa [infDerivK_apply] using hx
    rcases le_or_gt x (9 / 10) with h9 | h9
    · rw [infDeriv_eq_Icc_0_9 ⟨hx'.1, h9⟩]; linarith
    · rw [infDeriv_eq_Icc_9_1 ⟨h9.le, hx'.2⟩]
      have hsq : Real.sqrt (1 - x) ≤ Real.sqrt (1 / 10) := Real.sqrt_le_sqrt (by linarith)
      have hmul : Real.sqrt 10 * Real.sqrt (1 - x) ≤ 1 := by
        calc Real.sqrt 10 * Real.sqrt (1 - x)
            ≤ Real.sqrt 10 * Real.sqrt (1 / 10) :=
              mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg 10)
          _ = 1 := by rw [mul_comm, sqrt_one_tenth_mul_sqrt_ten]
      linarith [hx'.2, hmul]
  have hgR : ∀ x ∈ upperIcc (infDerivK 3) (equilAt infDerivK 4 ((41 / 14 : ℝ) : WithTop ℝ) 4),
      infDerivK 0 ≤ infDerivExampleMap x := by
    intro x hx
    rw [equilAt_of_ge le_rfl, upperIcc_coe] at hx
    have hx' : x ∈ Set.Icc (6 / 5 : ℝ) (41 / 14) := by simpa [infDerivK_apply] using hx
    rw [infDerivK_apply]; simp only [↓reduceIte]
    rcases le_or_gt x (3 / 2) with h32 | h32
    · rw [infDeriv_eq_Icc_65_32 ⟨hx'.1, h32⟩]
      set v := Real.sqrt (x - 6 / 5)
      set s := Real.sqrt (3 / 10 : ℝ)
      have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
      have hv_le : v ≤ s := Real.sqrt_le_sqrt (by linarith)
      have hs_sq : s ^ 2 = 3 / 10 := Real.sq_sqrt (by norm_num)
      have hv_sq : v ^ 2 = x - 6 / 5 := Real.sq_sqrt (by linarith [hx'.1])
      have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      have hcoef : (10 / 7 : ℝ) * Real.sqrt 10 / Real.sqrt 3 = (100 / 21) * s := by
        have h1 : s * Real.sqrt 10 = Real.sqrt 3 := sqrt_three_tenths_mul_sqrt_ten
        field_simp [hs3_pos.ne']
        rw [← h1, show 7 * (s * Real.sqrt 10) * 100 * s = 700 * s ^ 2 * Real.sqrt 10 by ring,
          hs_sq]
        ring
      rw [hcoef]
      have hfac : x - (100 / 21) * s * v - 1 / 14 = (s - v) * ((79 / 21) * s - v) := by
        nlinarith only [hs_sq, hv_sq]
      have hpos : 0 ≤ (79 / 21) * s - v := by linarith [hs_nn, hv_le]
      linarith [mul_nonneg (sub_nonneg.mpr hv_le) hpos]
    · rw [infDeriv_eq_Icc_32_41 ⟨h32.le, hx'.2⟩]; linarith
  obtain ⟨hb21, hb23, hunder, hwin⟩ :=
    beta21_eq_and_beta23_eq_blockBetaZero_of_m0_r2 hblk hcirc hgL hgR
  rw [blockBetaZero_infDerivExampleMap.2] at hb21 hb23 hunder
  have hb22_ge : 65 / 100 ≤ beta22 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus := by
    by_contra hlt; push Not at hlt
    set β := max (28 / 50 : ℝ) ((beta22 infDerivExampleMap 0 2 infDerivK
      ((41 / 14 : ℝ) : WithTop ℝ) infDerivLminus infDerivLplus + 65 / 100) / 2)
    have hβ_gt : 27 / 50 < β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hβ_lt : β < 65 / 100 := max_lt (by norm_num) (by linarith)
    have hβ_gt_b22 : beta22 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus < β :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hmem : β ∈ beta22Set infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
      rw [mem_beta22Set, hb21, hτ, hθ]
      refine ⟨⟨hβ_gt, by linarith⟩, ?_⟩
      have hbdd : BddAbove (pbcMap infDerivExampleMap β '' Set.Icc (infDerivK 0) (infDerivK 1)) :=
        (isCompact_Icc.image (continuous_pbcMap continuous_infDerivExampleMap _)).bddAbove
      have h9 : pbcMap infDerivExampleMap β (9 / 10) ≤
          sSup (pbcMap infDerivExampleMap β '' Set.Icc (infDerivK 0) (infDerivK 1)) :=
        le_csSup hbdd ⟨9 / 10,
          ⟨by rw [infDerivK_apply]; norm_num, by rw [infDerivK_apply]; norm_num⟩, rfl⟩
      rw [pbcMap_infDeriv_9_10] at h9
      have hK3 : infDerivK (2 * 1 + 1) = 6 / 5 := by rw [infDerivK_apply]; norm_num
      linarith
    have hle : β ≤ beta22 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
      rw [beta22_def]
      exact le_csSup ⟨1, fun z hz ↦ (mem_beta22Set.mp hz).1.2.le⟩ hmem
    linarith
  have hb24_ge : 65 / 100 ≤ beta24 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus := by
    by_contra hlt; push Not at hlt
    set β := max (28 / 50 : ℝ) ((beta24 infDerivExampleMap 0 2 infDerivK
      ((41 / 14 : ℝ) : WithTop ℝ) infDerivLminus infDerivLplus + 65 / 100) / 2)
    have hβ_gt : 27 / 50 < β := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hβ_lt : β < 65 / 100 := max_lt (by norm_num) (by linarith)
    have hβ_gt_b24 : beta24 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus < β :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hmem : β ∈ beta24Set infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
      rw [mem_beta24Set, hb23, hτ, hθ, show 2 * (0 + 2) = 4 by norm_num,
        show 2 * 1 + 2 = 4 by norm_num, equilAt_of_ge le_rfl, upperIcc_coe]
      refine ⟨⟨hβ_gt, by linarith⟩, ?_⟩
      have hbdd : BddBelow (pbcMap infDerivExampleMap β '' Set.Icc (infDerivK 3) (41 / 14)) :=
        (isCompact_Icc.image (continuous_pbcMap continuous_infDerivExampleMap _)).bddBelow
      have h32 : sInf (pbcMap infDerivExampleMap β '' Set.Icc (infDerivK 3) (41 / 14)) ≤
          pbcMap infDerivExampleMap β (3 / 2) :=
        csInf_le hbdd ⟨3 / 2, ⟨by rw [infDerivK_apply]; norm_num, by norm_num⟩, rfl⟩
      rw [pbcMap_infDeriv_3_2] at h32
      have hK1 : infDerivK (2 * 0 + 1) = 1 := by rw [infDerivK_apply]; norm_num
      linarith
    have hle : β ≤ beta24 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
      rw [beta24_def]
      exact le_csSup ⟨1, fun z hz ↦ (mem_beta24Set.mp hz).1.2.le⟩ hmem
    linarith
  exact ⟨hb21, hb23, hunder, hwin, hb22_ge, hb24_ge,
    by rw [barBeta2_def]; exact le_min hb22_ge hb24_ge⟩

/-- Exact active-noise threshold $\beta_3 = \beta_{\mathrm{crit}} = 1 - 7\sqrt{2}/25$, strict
separation $\underline{\beta}_2 = 27 / 50 < \beta_3$, and existence of admissible active-noise
controls $(\alpha, \ell)$ with $\alpha < \beta_3$ for `infDerivExampleMap`. -/
theorem infDeriv_beta3_and_activeNoise :
    (beta3Set infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus).Nonempty ∧
    beta3 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = infDerivBetaCrit ∧
    underBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus <
      beta3 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus ∧
    ∃ α ℓ : ℝ,
      IsAdmissibleBlockNoiseControl infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus α ℓ ∧
      α < beta3 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
  have hblk := isCirculationBlock_infDerivExampleMap
  have hcirc := hasBlockCirculation_infDerivExampleMap
  obtain ⟨_, _, hunder, hwin, _, _, hbar_ge⟩ := infDeriv_beta2_and_activeWindow
  have hτ : blockTau infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 0 :=
    Nat.eq_zero_of_le_zero (blockTau_spec hblk hcirc).1
  have hθ : blockTheta infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = 1 := by
    have := blockTheta_spec hblk hcirc; omega
  have hsub : ∀ β, β ∈ blockBetaOneSet infDerivExampleMap 0 2 infDerivK
        ((41 / 14 : ℝ) : WithTop ℝ) infDerivLminus infDerivLplus →
      β < barBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus →
      β ∈ beta3Set infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
    intro β hβ_b1 hβ_bar
    obtain ⟨hβ_Ioo, hdisj⟩ := mem_blockBetaOneSet.mp hβ_b1
    rw [blockBetaZero_infDerivExampleMap.2] at hβ_Ioo
    rw [mem_beta3Set, hτ, hθ]
    refine ⟨⟨by rw [hunder]; exact hβ_Ioo.1, hβ_bar⟩, ?_⟩
    rcases hdisj with hsup_lt | ⟨_, hinf_gt⟩
    · left
      have hle : sSup (pbcMap infDerivExampleMap β '' Set.Ioo (infDerivK 0) (infDerivK 1)) ≤
          sSup (pbcMap infDerivExampleMap β '' Set.Icc (infDerivK 0) (infDerivK 1)) :=
        csSup_le_csSup
          ((isCompact_Icc.image (continuous_pbcMap continuous_infDerivExampleMap β)).bddAbove)
          ((Set.nonempty_Ioo.mpr (by rw [infDerivK_apply, infDerivK_apply]; norm_num)).image _)
          (Set.image_mono Set.Ioo_subset_Icc_self)
      exact lt_of_le_of_lt hle hsup_lt
    · right
      rw [segIoo_of_le_add_one (by omega), upperIoo_coe]
      set u := blockUpperCapReal infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      have h32_lt_u : (3 / 2 : ℝ) < u := blockUpperCapReal_infDeriv_gt
      have hbdd_u : BddBelow (pbcMap infDerivExampleMap β ''
          upperIoo (infDerivK 3)
            (blockUpperCap infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ))) := by
        refine ((isCompact_Icc (a := (6 / 5 : ℝ)) (b := u)).image
          (continuous_pbcMap continuous_infDerivExampleMap β)).bddBelow.mono
          (Set.image_mono fun x hx ↦ ?_)
        rw [← coe_blockUpperCapReal, upperIoo_coe] at hx
        exact ⟨by simpa [infDerivK_apply] using hx.1.le, hx.2.le⟩
      have hle_inf : sInf (pbcMap infDerivExampleMap β ''
            upperIoo (infDerivK 3)
              (blockUpperCap infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ))) ≤
          sInf (pbcMap infDerivExampleMap β '' Set.Ioo (infDerivK 3) (41 / 14)) := by
        refine le_csInf
          ((Set.nonempty_Ioo.mpr (by rw [infDerivK_apply]; norm_num)).image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx' : x ∈ Set.Ioo (6 / 5 : ℝ) (41 / 14) := by simpa [infDerivK_apply] using hx
        rcases le_or_gt x (3 / 2) with hx32 | hx32
        · refine csInf_le hbdd_u ⟨x, ?_, rfl⟩
          rw [← coe_blockUpperCapReal, upperIoo_coe]
          exact ⟨by simpa [infDerivK_apply] using hx'.1, lt_of_le_of_lt hx32 h32_lt_u⟩
        · have h32_mem : (3 / 2 : ℝ) ∈ upperIoo (infDerivK 3)
              (blockUpperCap infDerivExampleMap 0 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)) := by
            rw [← coe_blockUpperCapReal, upperIoo_coe]
            exact ⟨by rw [infDerivK_apply]; norm_num, h32_lt_u⟩
          have hmono : pbcMap infDerivExampleMap β (3 / 2) ≤ pbcMap infDerivExampleMap β x := by
            rw [pbcMap_infDeriv_3_2, pbcMap_apply, infDeriv_eq_Icc_32_41 ⟨hx32.le, hx'.2.le⟩]
            nlinarith only [hβ_Ioo.2, hx32]
          exact le_trans (csInf_le hbdd_u ⟨3 / 2, h32_mem, rfl⟩) hmono
      exact lt_of_lt_of_le hinf_gt hle_inf
  have hcrit_lt_bar : infDerivBetaCrit <
      barBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus :=
    lt_of_lt_of_le (lt_trans infDerivBetaCrit_bounds.2 (by norm_num)) hbar_ge
  have hb1_ne : (blockBetaOneSet infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus).Nonempty := (blockBetaOne_bounds hblk).1
  have hne : (beta3Set infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus).Nonempty := by
    have hlt : sInf (blockBetaOneSet infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus) <
        barBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
          infDerivLminus infDerivLplus := by
      rwa [← blockBetaOne_def, blockBetaOne_infDerivExampleMap]
    obtain ⟨β, hβ_b1, hβ_lt⟩ := exists_lt_of_csInf_lt hb1_ne hlt
    exact ⟨β, hsub β hβ_b1 hβ_lt⟩
  have hb3_eq : beta3 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus = infDerivBetaCrit := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      set t := min (infDerivBetaCrit + ε)
        (barBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
          infDerivLminus infDerivLplus)
      have ht_gt : infDerivBetaCrit < t := lt_min (by linarith) hcrit_lt_bar
      have hlt : sInf (blockBetaOneSet infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
          infDerivLminus infDerivLplus) < t := by
        rwa [← blockBetaOne_def, blockBetaOne_infDerivExampleMap]
      obtain ⟨β, hβ_b1, hβ_lt⟩ := exists_lt_of_csInf_lt hb1_ne hlt
      have hβ_mem : β ∈ beta3Set infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
          infDerivLminus infDerivLplus :=
        hsub β hβ_b1 (lt_of_lt_of_le hβ_lt (min_le_right _ _))
      have hle : beta3 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
          infDerivLminus infDerivLplus ≤ β := by
        rw [(beta3_bounds_of_nonempty hne).1]
        exact csInf_le ⟨underBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
          infDerivLminus infDerivLplus, fun _ hz ↦ (mem_beta3Set.mp hz).1.1.le⟩ hβ_mem
      exact lt_of_le_of_lt hle (lt_of_lt_of_le hβ_lt (min_le_left _ _))
    · rw [← blockBetaOne_infDerivExampleMap]
      refine blockBetaOne_le_of_forall_kZero_lt_top hblk ?_ fun β hβ ↦
        blockKZero_lt_top_of_gt_beta3 hblk hcirc hwin hne hβ
      rw [blockBetaZero_infDerivExampleMap.2, ← hunder]
      exact (beta3_bounds_of_nonempty hne).2.1
  have hunder_lt : underBeta2 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
      infDerivLminus infDerivLplus <
      beta3 infDerivExampleMap 0 2 infDerivK ((41 / 14 : ℝ) : WithTop ℝ)
        infDerivLminus infDerivLplus := by
    rw [hunder, hb3_eq]; linarith [infDerivBetaCrit_bounds.1]
  exact ⟨hne, hb3_eq, hunder_lt, exists_isAdmissibleBlockNoiseControl_lt_beta3 hne hunder_lt⟩

/-- Total-probability-one stochastic stabilization on $(0, 41 / 14)$ for `infDerivExampleMap`
under any admissible noisy prediction-based control $(\alpha, \ell)$ (including active-noise
controls with $\alpha < \beta_3 = \beta_{\mathrm{crit}}$). -/
theorem infDerivExampleMap_prob_tendsto_eq_one_of_stochPBC {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {ξ x : ℕ → Ω → ℝ} {α ℓ x₀ : ℝ}
    (hξ : IsBoundedIIDNoise P ξ)
    (hc : IsAdmissibleBlockNoiseControl infDerivExampleMap 0 2 infDerivK
      ((41 / 14 : ℝ) : WithTop ℝ) infDerivLminus infDerivLplus α ℓ)
    (hx : IsStochPBCSolution infDerivExampleMap α ℓ ξ x)
    (hx0_eq : ∀ ω : Ω, x 0 ω = x₀) (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) (41 / 14)) :
    P {ω : Ω | ∃ j : ℕ, 0 < j ∧ j < 4 ∧ Function.IsFixedPt infDerivExampleMap (infDerivK j) ∧
      Filter.Tendsto (fun k ↦ x k ω) Filter.atTop (nhds (infDerivK j))} = 1 :=
  isStochCirculationBlock_infDerivExampleMap.prob_tendsto_grid_eq_one_of_stochPBC
    hasBlockCirculation_infDerivExampleMap infDeriv_beta2_and_activeWindow.2.2.2.1
    hξ hc hx hx0_eq (by rw [upperIoo_coe, infDerivK_apply]; simpa using hx₀)

end Papers.arxiv_2208_08980
