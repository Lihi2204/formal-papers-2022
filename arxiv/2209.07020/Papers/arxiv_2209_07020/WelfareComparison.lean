module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "Quantification of Market Power Mitigation via Efficient Aggregation of Distributed
   Energy Resources", arXiv:2209.07020, https://arxiv.org/abs/2209.07020. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_07020.Basic
public import Papers.arxiv_2209_07020.FullParticipation
public import Papers.arxiv_2209_07020.NoParticipationUtility
public import Papers.arxiv_2209_07020.NoParticipationStrategic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Welfare Comparison and Market Power Mitigation (`arxiv-2209.07020`, Sections II & V)

Formalization of Section V (Discussion: reference-welfare decompositions, strategic price-gap
formulas, and explicit pairwise welfare differences in Figure 3) and Section II (Theorem 1, Main
Result) of `arXiv:2209.07020`.

## Main declarations

- Proposition 5 (`\label{prop:usingsw0}`): `PowerMarket.prop_usingsw0_WT`,
  `PowerMarket.prop_usingsw0_WS`, `PowerMarket.prop_usingsw0_WTN`,
  `PowerMarket.prop_usingsw0_WSN`, and `PowerMarket.prop_usingsw0`.
- Strategic price-gap identities (`\label{eq:delta}`, `\label{eq:deltaN}`):
  `PowerMarket.priceGapFull_eq_two_mul_a_mul_sub`,
  `PowerMarket.sum_zStrategicFull_eq_ratio_mul_sum_zTruthfulFull`,
  `PowerMarket.priceGapFull_eq_sum_diff`, `PowerMarket.priceGapFull_eq_formula`,
  `PowerMarket.zStrategicNoPart_sub_zTruthfulFull_of_active`,
  `PowerMarket.priceGapNoPart_eq_two_mul_a_mul_sub_of_active`,
  `PowerMarket.sum_zStrategicNoPart_active_eq`, `PowerMarket.priceGapNoPart_eq_sum_diff`,
  and `PowerMarket.priceGapNoPart_eq_formula`.
- Prosumer regime sets and Figure 3 (`\label{fig:Thm1}`):
  `PowerMarket.nonParticipatingTruthful`, `PowerMarket.pricedOutStrategicNoPart`,
  `PowerMarket.activeStrategicNoPart`, `PowerMarket.fig_Thm1_TTN`, `PowerMarket.fig_Thm1_TS`,
  `PowerMarket.fig_Thm1_TNSN`, `PowerMarket.fig_Thm1_final`, `PowerMarket.fig_Thm1_SSN`,
  and `PowerMarket.fig_Thm1`.
- Theorem 1 (`\label{thm:power}`): `PowerMarket.thm_power`, `PowerMarket.thm_power_exists`,
  and concrete multi-equilibrium verification
  `PowerMarket.erratumStrategicNoPartMarket_thm_power_both_fixedPoints`.

## Source correspondence

- `\label{thm:power}`, `\label{eq:thm1a}`, `\label{eq:thm1b}`, `\label{eq:thm1c}`
  (`CDC22-arXiv.tex:141-150`): `PowerMarket.thm_power`, `PowerMarket.thm_power_exists`.
- `\label{fig:Thm1}`, `\label{eq:TTN}`, `\label{eq:SSN}`, `\label{eq:TS}`, `\label{eq:TNSN}`,
  `\label{eq:final}` (`CDC22-arXiv.tex:574-591`): `PowerMarket.fig_Thm1_TTN`,
  `PowerMarket.fig_Thm1_SSN`, `PowerMarket.fig_Thm1_TS`, `PowerMarket.fig_Thm1_TNSN`,
  `PowerMarket.fig_Thm1_final`, `PowerMarket.fig_Thm1`.
- `\label{prop:usingsw0}`, `\label{eq:WT}`, `\label{eq:WS}`, `\label{eq:WTN}`, `\label{eq:WSN}`
  (`CDC22-arXiv.tex:601-609`): `PowerMarket.prop_usingsw0_WT`, `PowerMarket.prop_usingsw0_WS`,
  `PowerMarket.prop_usingsw0_WTN`, `PowerMarket.prop_usingsw0_WSN`, `PowerMarket.prop_usingsw0`.
- `\label{eq:delta}`, `\label{eq:deltaN}` (`CDC22-arXiv.tex:610-630`):
  `PowerMarket.priceGapFull_eq_sum_diff`, `PowerMarket.priceGapFull_eq_formula`,
  `PowerMarket.zStrategicNoPart_sub_zTruthfulFull_of_active`,
  `PowerMarket.sum_zStrategicNoPart_active_eq`, `PowerMarket.priceGapNoPart_eq_sum_diff`,
  `PowerMarket.priceGapNoPart_eq_formula`.
-/

namespace Papers.arxiv_2209_07020

public section

noncomputable section

open scoped BigOperators

namespace PowerMarket

variable {n N : ℕ} (M : PowerMarket n N)

/-! ### 1. Reference-Welfare Decompositions (`\label{prop:usingsw0}`) -/

private lemma prosumerUtility_add_eq_of_compl (i : Fin n) (z lam : ℝ)
    (hcompl : (2 * M.a i * (M.C i + z) + M.b i - lam) * z = 0) :
    M.prosumerUtility i (M.C i + z) =
      M.prosumerUtility i (M.C i) - M.a i * z ^ 2 + lam * z := by
  rw [prosumerUtility_apply, prosumerUtility_apply]
  have hring :
      M.a i * (M.C i + z) ^ 2 + M.b i * (M.C i + z) -
          (M.a i * M.C i ^ 2 + M.b i * M.C i - M.a i * z ^ 2 + lam * z) =
        (2 * M.a i * (M.C i + z) + M.b i - lam) * z := by ring
  linarith

private lemma socialWelfare_eq_welfareZero_sub (z : Fin n → ℝ) (y : Fin N → ℝ) (lam : ℝ)
    (hcompl : ∀ i : Fin n, (2 * M.a i * (M.C i + z i) + M.b i - lam) * z i = 0)
    (hyz : ∑ j : Fin N, y j = ∑ i : Fin n, z i) :
    M.socialWelfare z y =
      M.welfareZero - ∑ i : Fin n, M.a i * (z i) ^ 2 +
        (lam - M.α) * ∑ i : Fin n, z i := by
  have hi (i : Fin n) : M.prosumerUtility i (M.C i + z i) =
      M.prosumerUtility i (M.C i) - M.a i * (z i) ^ 2 + lam * z i :=
    M.prosumerUtility_add_eq_of_compl i (z i) lam (hcompl i)
  rw [socialWelfare_apply, totalProsumerUtility_apply, totalGeneratorCost_apply, welfareZero_def]
  simp_rw [hi, generatorCost_apply]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hyz]
  ring

/-- Full-participation truthful social welfare decomposed relative to the autarky benchmark
`welfareZero`. -/
theorem prop_usingsw0_WT (h : M.IsAdmissible) :
    M.welfareTruthfulFull =
      M.welfareZero - ∑ i : Fin n, M.a i * (M.zTruthfulFull i) ^ 2 := by
  rw [welfareTruthfulFull_def]
  have hsw := M.socialWelfare_eq_welfareZero_sub M.zTruthfulFull M.yTruthfulFull M.α
    (fun i ↦ by
      have ha : M.a i ≠ 0 := h.a_ne_zero i
      rw [zTruthfulFull_apply]
      have hstat :
          2 * M.a i * (M.C i + (-M.C i + (M.α - M.b i) / (2 * M.a i))) + M.b i - M.α = 0 := by
        field_simp [ha]; ring
      rw [hstat, zero_mul])
    (by rw [M.sum_yTruthfulFull h.N_pos, M.sum_zTruthfulFull])
  linarith

/-- Full-participation strategic social welfare decomposed relative to the autarky benchmark
`welfareZero` and the strategic price gap `priceGapFull`. -/
theorem prop_usingsw0_WS (h : M.IsAdmissible) :
    M.welfareStrategicFull =
      M.welfareZero +
        ∑ i : Fin n,
          (-M.a i * (M.zStrategicFull i) ^ 2 + M.priceGapFull * M.zStrategicFull i) := by
  rw [welfareStrategicFull_def]
  have hsw := M.socialWelfare_eq_welfareZero_sub M.zStrategicFull M.yStrategicFull
    M.priceStrategicFull
    (fun i ↦ by
      have ha : M.a i ≠ 0 := h.a_ne_zero i
      rw [zStrategicFull_apply]
      have hstat :
          2 * M.a i * (M.C i + (-M.C i + (M.priceStrategicFull - M.b i) / (2 * M.a i))) +
            M.b i - M.priceStrategicFull = 0 := by
        field_simp [ha]; ring
      rw [hstat, zero_mul])
    (by rw [M.sum_yStrategicFull, M.sum_zStrategicFull h])
  have hgap : M.priceStrategicFull - M.α = M.priceGapFull := by
    rw [priceGapFull_def, priceTruthful_def]
  rw [hsw, hgap, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hneg :
      ∑ i : Fin n, -M.a i * (M.zStrategicFull i) ^ 2 =
        -(∑ i : Fin n, M.a i * (M.zStrategicFull i) ^ 2) := by
    simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]
  linarith

/-- No-participation truthful social welfare decomposed relative to `welfareZero`, expressed both
over all prosumers via `zTruthfulNoPart` and over active buyers via `zTruthfulFull`. -/
theorem prop_usingsw0_WTN (h : M.IsAdmissible) :
    M.welfareTruthfulNoPart =
      M.welfareZero - ∑ i : Fin n, M.a i * (M.zTruthfulNoPart i) ^ 2 ∧
    M.welfareTruthfulNoPart =
      M.welfareZero -
        ∑ i ∈ M.activeProsumersAtPrice M.α, M.a i * (M.zTruthfulFull i) ^ 2 := by
  have hfirst :
      M.welfareTruthfulNoPart =
        M.welfareZero - ∑ i : Fin n, M.a i * (M.zTruthfulNoPart i) ^ 2 := by
    rw [welfareTruthfulNoPart_def]
    have hsw := M.socialWelfare_eq_welfareZero_sub M.zTruthfulNoPart M.yTruthfulNoPart M.α
      (fun i ↦ by
        rw [zTruthfulNoPart_apply]
        rcases le_or_gt (M.zTruthfulFull i) 0 with hle | hgt
        · rw [max_eq_right hle, mul_zero]
        · rw [max_eq_left (le_of_lt hgt), zTruthfulFull_apply]
          have ha : M.a i ≠ 0 := h.a_ne_zero i
          have hstat :
              2 * M.a i * (M.C i + (-M.C i + (M.α - M.b i) / (2 * M.a i))) +
                M.b i - M.α = 0 := by field_simp [ha]; ring
          rw [hstat, zero_mul])
      (by rw [M.sum_yTruthfulNoPart h.N_pos, M.totalSupplyTruthfulNoPart_def])
    linarith
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hsum :
      ∑ i ∈ M.activeProsumersAtPrice M.α, M.a i * (M.zTruthfulFull i) ^ 2 =
        ∑ i : Fin n, M.a i * (M.zTruthfulNoPart i) ^ 2 := by
    calc
      ∑ i ∈ M.activeProsumersAtPrice M.α, M.a i * (M.zTruthfulFull i) ^ 2 =
          ∑ i ∈ M.activeProsumersAtPrice M.α, M.a i * (M.zTruthfulNoPart i) ^ 2 := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hpos : 0 < M.zTruthfulFull i :=
          (M.zTruthfulFull_pos_iff (h.a_neg i)).mpr
            ((M.mem_activeProsumersAtPrice_iff M.α i).mp hi)
        rw [zTruthfulNoPart_apply, max_eq_left (le_of_lt hpos)]
      _ = ∑ i : Fin n, M.a i * (M.zTruthfulNoPart i) ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦ ?_
        have hnp : ¬ 0 < M.zTruthfulFull i := fun hpos ↦
          hni ((M.mem_activeProsumersAtPrice_iff M.α i).mpr
            ((M.zTruthfulFull_pos_iff (h.a_neg i)).mp hpos))
        rw [zTruthfulNoPart_apply, max_eq_right (not_lt.mp hnp)]; ring
  rw [hsum]

/-- No-participation strategic social welfare at any positive fixed point `ySN` decomposed
relative to `welfareZero` and the strategic price gap `priceGapNoPart ySN`. -/
theorem prop_usingsw0_WSN (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareStrategicNoPart ySN =
      M.welfareZero - ∑ i : Fin n, M.a i * (M.zStrategicNoPart ySN i) ^ 2 +
        M.priceGapNoPart ySN * ∑ i : Fin n, M.zStrategicNoPart ySN i := by
  rw [welfareStrategicNoPart_def]
  have hsw := M.socialWelfare_eq_welfareZero_sub (M.zStrategicNoPart ySN)
    (M.yStrategicNoPart ySN) (M.priceStrategicNoPart ySN)
    (fun i ↦ by
      by_cases hi : i ∈ M.activeProsumers ySN
      · rw [M.zStrategicNoPart_eq_formula_of_mem h hy hi]
        have ha : M.a i ≠ 0 := h.a_ne_zero i
        have hstat :
            2 * M.a i *
                (M.C i + (-M.C i + (M.priceStrategicNoPart ySN - M.b i) / (2 * M.a i))) +
              M.b i - M.priceStrategicNoPart ySN = 0 := by field_simp [ha]; ring
        rw [hstat, zero_mul]
      · rw [M.zStrategicNoPart_eq_zero_of_notMem h hy hi, mul_zero])
    (by rw [M.sum_yStrategicNoPart ySN h.N_pos, M.sum_zStrategicNoPart h hy])
  have hgap : M.priceStrategicNoPart ySN - M.α = M.priceGapNoPart ySN := by
    rw [priceGapNoPart_def, priceTruthful_def]
  rw [hsw, hgap]

/-- Combined reference-welfare decomposition across all four market regimes. -/
theorem prop_usingsw0 (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareTruthfulFull =
        M.welfareZero - ∑ i : Fin n, M.a i * (M.zTruthfulFull i) ^ 2 ∧
      M.welfareStrategicFull =
        M.welfareZero +
          ∑ i : Fin n,
            (-M.a i * (M.zStrategicFull i) ^ 2 + M.priceGapFull * M.zStrategicFull i) ∧
      M.welfareTruthfulNoPart =
        M.welfareZero - ∑ i : Fin n, M.a i * (M.zTruthfulNoPart i) ^ 2 ∧
      M.welfareTruthfulNoPart =
        M.welfareZero -
          ∑ i ∈ M.activeProsumersAtPrice M.α, M.a i * (M.zTruthfulFull i) ^ 2 ∧
      M.welfareStrategicNoPart ySN =
        M.welfareZero - ∑ i : Fin n, M.a i * (M.zStrategicNoPart ySN i) ^ 2 +
          M.priceGapNoPart ySN * ∑ i : Fin n, M.zStrategicNoPart ySN i :=
  ⟨M.prop_usingsw0_WT h, M.prop_usingsw0_WS h, (M.prop_usingsw0_WTN h).1,
    (M.prop_usingsw0_WTN h).2, M.prop_usingsw0_WSN h hy⟩

/-! ### 2. Marginal-Utility and Price-Gap Identities (`\label{eq:delta}`, `\label{eq:deltaN}`) -/

/-- Under admissibility, each prosumer's marginal consumption utility at the full-participation
truthful dispatch equals the marginal generation cost `α`. -/
theorem marginalUtility_zTruthfulFull (h : M.IsAdmissible) (i : Fin n) :
    2 * M.a i * (M.C i + M.zTruthfulFull i) + M.b i = M.α := by
  have ha : M.a i ≠ 0 := h.a_ne_zero i
  rw [zTruthfulFull_apply]; field_simp [ha]; ring

/-- Under admissibility, each prosumer's marginal consumption utility at the full-participation
strategic dispatch equals `priceStrategicFull = α + priceGapFull`. -/
theorem marginalUtility_zStrategicFull (h : M.IsAdmissible) (i : Fin n) :
    2 * M.a i * (M.C i + M.zStrategicFull i) + M.b i = M.priceStrategicFull ∧
      M.priceStrategicFull = M.α + M.priceGapFull := by
  refine ⟨?_, by rw [priceGapFull_def, priceTruthful_def]; ring⟩
  have ha : M.a i ≠ 0 := h.a_ne_zero i
  rw [zStrategicFull_apply]; field_simp [ha]; ring

/-- Pointwise relation `priceGapFull = 2 * a_i * (z_i^S - z_i^T)` between the full-participation
price rise and prosumer trade reduction. -/
theorem priceGapFull_eq_two_mul_a_mul_sub (h : M.IsAdmissible) (i : Fin n) :
    M.priceGapFull = 2 * M.a i * (M.zStrategicFull i - M.zTruthfulFull i) := by
  linarith [M.marginalUtility_zTruthfulFull h i, (M.marginalUtility_zStrategicFull h i).1,
    (M.marginalUtility_zStrategicFull h i).2]

/-- Total net prosumer trade under strategic full participation equals `N / (N + 1)` times total
net trade under truthful full participation. -/
theorem sum_zStrategicFull_eq_ratio_mul_sum_zTruthfulFull (h : M.IsAdmissible) :
    ∑ i : Fin n, M.zStrategicFull i =
      ((N : ℝ) / ((N : ℝ) + 1)) * ∑ i : Fin n, M.zTruthfulFull i := by
  rw [M.sum_zStrategicFull h, totalSupplyStrategicFull_def, M.sum_zTruthfulFull]; ring

/-- Full-participation price gap expressed as aggregate net-trade difference divided by the sum
of inverse curvature weights `1 / (2 a_i)`. -/
theorem priceGapFull_eq_sum_diff (h : M.IsAdmissible) :
    M.priceGapFull =
      (∑ i : Fin n, (M.zStrategicFull i - M.zTruthfulFull i)) /
        (∑ i : Fin n, 1 / (2 * M.a i)) := by
  have hsum :
      ∑ i : Fin n, (M.zStrategicFull i - M.zTruthfulFull i) =
        M.priceGapFull * ∑ i : Fin n, 1 / (2 * M.a i) := by
    calc
      ∑ i : Fin n, (M.zStrategicFull i - M.zTruthfulFull i) =
          ∑ i : Fin n, M.priceGapFull * (1 / (2 * M.a i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [M.zStrategicFull_sub_zTruthfulFull i]; ring
      _ = M.priceGapFull * ∑ i : Fin n, 1 / (2 * M.a i) := by rw [← Finset.mul_sum]
  rw [hsum, mul_div_cancel_right₀ _ h.sum_inv_two_mul_a_ne_zero]

/-- Closed-form expression for `priceGapFull` in terms of `∑_i z_i^T` and `∑_i 1 / (2 a_i)`. -/
theorem priceGapFull_eq_formula (h : M.IsAdmissible) :
    M.priceGapFull =
      (-(1 / ((N : ℝ) + 1)) * ∑ i : Fin n, M.zTruthfulFull i) /
        (∑ i : Fin n, 1 / (2 * M.a i)) := by
  rw [M.priceGapFull_eq_sum_diff h]
  congr 1
  rw [Finset.sum_sub_distrib, M.sum_zStrategicFull_eq_ratio_mul_sum_zTruthfulFull h]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]; ring

/-- Every prosumer active in the strategic no-participation regime also has identical truthful
no-participation and truthful full-participation demand `z_i^{TN} = z_i^T`. -/
theorem zTruthfulNoPart_eq_zTruthfulFull_of_active (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) {i : Fin n} (hi : i ∈ M.activeProsumers ySN) :
    M.zTruthfulNoPart i = M.zTruthfulFull i := by
  have hpos := M.zTruthfulFull_pos_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hi
  rw [zTruthfulNoPart_apply, max_eq_left (le_of_lt hpos)]

/-- Marginal consumption utility of any active buyer in the strategic no-participation regime
equals `priceStrategicNoPart ySN = α + priceGapNoPart ySN`. -/
theorem marginalUtility_zStrategicNoPart_of_active (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) {i : Fin n} (hi : i ∈ M.activeProsumers ySN) :
    2 * M.a i * (M.C i + M.zStrategicNoPart ySN i) + M.b i = M.priceStrategicNoPart ySN ∧
      M.priceStrategicNoPart ySN = M.α + M.priceGapNoPart ySN := by
  refine ⟨?_, by rw [priceGapNoPart_def, priceTruthful_def]; ring⟩
  have ha : M.a i ≠ 0 := h.a_ne_zero i
  rw [M.zStrategicNoPart_eq_formula_of_mem h hy hi]; field_simp [ha]; ring

/-- Marginal consumption utility of any prosumer with strictly positive truthful no-participation
purchase equals `α`. -/
theorem marginalUtility_zTruthfulNoPart_of_pos (h : M.IsAdmissible) {i : Fin n}
    (hpos : 0 < M.zTruthfulNoPart i) :
    2 * M.a i * (M.C i + M.zTruthfulNoPart i) + M.b i = M.α := by
  have hzpos : 0 < M.zTruthfulFull i := by
    by_contra hle
    rw [zTruthfulNoPart_apply, max_eq_right (not_lt.mp hle)] at hpos
    exact lt_irrefl 0 hpos
  rw [zTruthfulNoPart_apply, max_eq_left (le_of_lt hzpos)]
  exact M.marginalUtility_zTruthfulFull h i

/-- For every active buyer `i ∈ activeProsumers ySN`, the demand reduction from truthful full
participation to strategic no-participation equals `priceGapNoPart ySN / (2 * a_i)`. -/
theorem zStrategicNoPart_sub_zTruthfulFull_of_active (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) {i : Fin n} (hi : i ∈ M.activeProsumers ySN) :
    M.zStrategicNoPart ySN i - M.zTruthfulFull i =
      M.priceGapNoPart ySN / (2 * M.a i) := by
  rw [M.zStrategicNoPart_eq_formula_of_mem h hy hi, zTruthfulFull_apply, priceGapNoPart_def,
    priceTruthful_def]
  ring

/-- Pointwise no-participation price-gap identities `δ^N = 2 a_i (z_i^{SN} - z_i^{TN}) =
2 a_i (z_i^{SN} - z_i^T)` for active buyers `i ∈ activeProsumers ySN`. -/
theorem priceGapNoPart_eq_two_mul_a_mul_sub_of_active (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) {i : Fin n} (hi : i ∈ M.activeProsumers ySN) :
    M.priceGapNoPart ySN =
        2 * M.a i * (M.zStrategicNoPart ySN i - M.zTruthfulNoPart i) ∧
      M.priceGapNoPart ySN =
        2 * M.a i * (M.zStrategicNoPart ySN i - M.zTruthfulFull i) := by
  have h1 := M.marginalUtility_zTruthfulFull h i
  have h2 := M.marginalUtility_zStrategicNoPart_of_active h hy hi
  have hTN := M.zTruthfulNoPart_eq_zTruthfulFull_of_active h hy hi
  have hfull :
      M.priceGapNoPart ySN = 2 * M.a i * (M.zStrategicNoPart ySN i - M.zTruthfulFull i) := by
    linarith [h1, h2.1, h2.2]
  exact ⟨by rw [hTN]; exact hfull, hfull⟩

/-- Aggregate strategic no-participation purchase over `activeProsumers ySN` equals `N / (N + 1)`
times the aggregate truthful full-participation demand over the same active set. -/
theorem sum_zStrategicNoPart_active_eq (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    ∑ i ∈ M.activeProsumers ySN, M.zStrategicNoPart ySN i =
      ((N : ℝ) / ((N : ℝ) + 1)) * ∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i := by
  have hrhs :
      ∑ i ∈ M.activeProsumers ySN, ((M.α - M.b i) / (2 * M.a i) - M.C i) =
        ∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [zTruthfulFull_apply]; ring
  calc
    ∑ i ∈ M.activeProsumers ySN, M.zStrategicNoPart ySN i =
        ∑ i : Fin n, M.zStrategicNoPart ySN i :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hni ↦
        M.zStrategicNoPart_eq_zero_of_notMem h hy hni
    _ = ySN := M.sum_zStrategicNoPart h hy
    _ = (N : ℝ) * M.noPartFixedPointRHS ySN := hy.eq
    _ = ((N : ℝ) / ((N : ℝ) + 1)) * ∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i := by
      rw [noPartFixedPointRHS_def, hrhs]; ring

/-- No-participation strategic price gap expressed via active-buyer demand differences. -/
theorem priceGapNoPart_eq_sum_diff (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    M.priceGapNoPart ySN =
      (∑ i ∈ M.activeProsumers ySN, (-M.zStrategicNoPart ySN i + M.zTruthfulFull i)) /
        (-(∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i))) := by
  have hsum :
      ∑ i ∈ M.activeProsumers ySN, (-M.zStrategicNoPart ySN i + M.zTruthfulFull i) =
        M.priceGapNoPart ySN * (-(∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i))) := by
    calc
      ∑ i ∈ M.activeProsumers ySN, (-M.zStrategicNoPart ySN i + M.zTruthfulFull i) =
          ∑ i ∈ M.activeProsumers ySN, -(M.priceGapNoPart ySN * (1 / (2 * M.a i))) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsub := M.zStrategicNoPart_sub_zTruthfulFull_of_active h hy hi
        linarith [show M.priceGapNoPart ySN / (2 * M.a i) =
            M.priceGapNoPart ySN * (1 / (2 * M.a i)) by ring]
      _ = M.priceGapNoPart ySN * (-(∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i))) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
  have hne : -(∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i)) ≠ 0 :=
    neg_ne_zero.mpr (h.sum_active_inv_ne_zero hy.pos)
  rw [hsum, mul_div_cancel_right₀ _ hne]

/-- Closed-form expression for `priceGapNoPart ySN` in terms of active-buyer truthful demands. -/
theorem priceGapNoPart_eq_formula (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    M.priceGapNoPart ySN =
      ((1 / ((N : ℝ) + 1)) * ∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i) /
        (-(∑ i ∈ M.activeProsumers ySN, 1 / (2 * M.a i))) := by
  rw [M.priceGapNoPart_eq_sum_diff h hy]
  congr 1
  have hsplit :
      ∑ i ∈ M.activeProsumers ySN, (-M.zStrategicNoPart ySN i + M.zTruthfulFull i) =
        -(∑ i ∈ M.activeProsumers ySN, M.zStrategicNoPart ySN i) +
          ∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hsplit, M.sum_zStrategicNoPart_active_eq h hy]
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hN1]; ring

/-! ### 3. Prosumer Regime Partition and Pairwise Welfare Differences (`\label{fig:Thm1}`) -/

/-- Prosumers with nonpositive full-participation truthful net trade (`z_i^T ≤ 0`), who would
sell or abstain under full participation and have zero trade without participation. -/
def nonParticipatingTruthful : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ M.zTruthfulFull i ≤ 0) (Classical.decPred _) Finset.univ

theorem nonParticipatingTruthful_def :
    M.nonParticipatingTruthful =
      @Finset.filter (Fin n) (fun i ↦ M.zTruthfulFull i ≤ 0) (Classical.decPred _)
        Finset.univ := by rfl

@[simp]
theorem mem_nonParticipatingTruthful_iff (i : Fin n) :
    i ∈ M.nonParticipatingTruthful ↔ M.zTruthfulFull i ≤ 0 := by
  classical simp [nonParticipatingTruthful_def]

/-- Prosumers priced out exclusively by strategic generator bidding (`z_i^{SN} = 0` while
`0 < z_i^T`). -/
def pricedOutStrategicNoPart (ySN : ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ M.zStrategicNoPart ySN i = 0 ∧ 0 < M.zTruthfulFull i)
    (Classical.decPred _) Finset.univ

theorem pricedOutStrategicNoPart_def (ySN : ℝ) :
    M.pricedOutStrategicNoPart ySN =
      @Finset.filter (Fin n) (fun i ↦ M.zStrategicNoPart ySN i = 0 ∧ 0 < M.zTruthfulFull i)
        (Classical.decPred _) Finset.univ := by rfl

@[simp]
theorem mem_pricedOutStrategicNoPart_iff (ySN : ℝ) (i : Fin n) :
    i ∈ M.pricedOutStrategicNoPart ySN ↔
      M.zStrategicNoPart ySN i = 0 ∧ 0 < M.zTruthfulFull i := by
  classical simp [pricedOutStrategicNoPart_def]

/-- Prosumers with strictly positive strategic no-participation purchase (`0 < z_i^{SN}`). -/
def activeStrategicNoPart (ySN : ℝ) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun i ↦ 0 < M.zStrategicNoPart ySN i) (Classical.decPred _) Finset.univ

theorem activeStrategicNoPart_def (ySN : ℝ) :
    M.activeStrategicNoPart ySN =
      @Finset.filter (Fin n) (fun i ↦ 0 < M.zStrategicNoPart ySN i) (Classical.decPred _)
        Finset.univ := by rfl

@[simp]
theorem mem_activeStrategicNoPart_iff (ySN : ℝ) (i : Fin n) :
    i ∈ M.activeStrategicNoPart ySN ↔ 0 < M.zStrategicNoPart ySN i := by
  classical simp [activeStrategicNoPart_def]

/-- `nonParticipatingTruthful` coincides with the complement of `activeProsumersAtPrice α`. -/
theorem nonParticipatingTruthful_eq_sdiff (h : M.IsAdmissible) :
    M.nonParticipatingTruthful = Finset.univ \ M.activeProsumersAtPrice M.α := by
  ext i
  simp only [mem_nonParticipatingTruthful_iff, Finset.mem_sdiff, Finset.mem_univ, true_and,
    mem_activeProsumersAtPrice_iff, ← M.zTruthfulFull_pos_iff (h.a_neg i), not_lt]

/-- At any positive fixed point `ySN`, `activeStrategicNoPart ySN` coincides with
`activeProsumers ySN`. -/
theorem activeStrategicNoPart_eq_activeProsumers (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    M.activeStrategicNoPart ySN = M.activeProsumers ySN := by
  ext i
  simp only [mem_activeStrategicNoPart_iff, M.zStrategicNoPart_pos_iff h hy i]

/-- `pricedOutStrategicNoPart ySN` coincides with the set difference
`activeProsumersAtPrice α \ activeProsumers ySN`. -/
theorem pricedOutStrategicNoPart_eq_sdiff (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    M.pricedOutStrategicNoPart ySN = M.activeProsumersAtPrice M.α \ M.activeProsumers ySN := by
  ext i
  simp only [mem_pricedOutStrategicNoPart_iff, Finset.mem_sdiff, mem_activeProsumersAtPrice_iff,
    ← M.zTruthfulFull_pos_iff (h.a_neg i), ← M.zStrategicNoPart_pos_iff h hy i]
  have hnn : 0 ≤ M.zStrategicNoPart ySN i := M.zStrategicNoPart_nonneg ySN i
  exact ⟨fun ⟨hz0, hpos⟩ ↦ ⟨hpos, by linarith⟩,
    fun ⟨hpos, hnlt⟩ ↦ ⟨le_antisymm (not_lt.mp hnlt) hnn, hpos⟩⟩

private lemma sum_univ_eq_sum_regimes (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      (∑ i ∈ M.activeProsumers ySN, f i) +
        (∑ i ∈ M.pricedOutStrategicNoPart ySN, f i) +
        ∑ i ∈ M.nonParticipatingTruthful, f i := by
  have hsub : M.activeProsumers ySN ⊆ M.activeProsumersAtPrice M.α := fun i hi ↦ by
    rw [mem_activeProsumersAtPrice_iff, ← M.zTruthfulFull_pos_iff (h.a_neg i)]
    exact M.zTruthfulFull_pos_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hi
  rw [M.pricedOutStrategicNoPart_eq_sdiff h hy, M.nonParticipatingTruthful_eq_sdiff h]
  have h1 := Finset.sum_sdiff hsub (f := f)
  have h2 := Finset.sum_sdiff (Finset.subset_univ (M.activeProsumersAtPrice M.α)) (f := f)
  linarith

/-- Explicit formula and nonnegativity of the welfare gain `W^T - W^{TN}` from allowing prosumer
participation under truthful generator bidding. -/
theorem fig_Thm1_TTN (h : M.IsAdmissible) :
    M.welfareTruthfulFull - M.welfareTruthfulNoPart =
      -(∑ i ∈ M.nonParticipatingTruthful, M.a i * (M.zTruthfulFull i) ^ 2) ∧
    0 ≤ M.welfareTruthfulFull - M.welfareTruthfulNoPart := by
  have hdiff :
      M.welfareTruthfulFull - M.welfareTruthfulNoPart =
        -(∑ i ∈ M.nonParticipatingTruthful, M.a i * (M.zTruthfulFull i) ^ 2) := by
    rw [M.prop_usingsw0_WT h, (M.prop_usingsw0_WTN h).2, M.nonParticipatingTruthful_eq_sdiff h]
    have hsdiff := Finset.sum_sdiff (Finset.subset_univ (M.activeProsumersAtPrice M.α))
      (f := fun i ↦ M.a i * (M.zTruthfulFull i) ^ 2)
    linarith
  refine ⟨hdiff, ?_⟩
  rw [hdiff, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hneg : 0 ≤ -M.a i := by linarith [h.a_neg i]
  nlinarith [sq_nonneg (M.zTruthfulFull i)]

private lemma sum_inv_neg_a_eq_two_mul_sum_sensitivity (S : Finset (Fin n)) :
    ∑ i ∈ S, 1 / (-M.a i) = 2 * ∑ i ∈ S, M.sensitivity i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sensitivity_apply]; ring

private lemma sum_inv_two_mul_a_eq_neg_half_sum_inv_neg_a (S : Finset (Fin n)) :
    ∑ i ∈ S, 1 / (2 * M.a i) = -(1 / 2) * ∑ i ∈ S, 1 / (-M.a i) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit formula and nonnegativity of the welfare loss `W^T - W^S` due to strategic generator
bidding under full prosumer participation. -/
theorem fig_Thm1_TS (h : M.IsAdmissible) :
    M.welfareTruthfulFull - M.welfareStrategicFull =
      ((∑ i : Fin n, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
        (1 / (∑ i : Fin n, 1 / (-M.a i))) ∧
    0 ≤ M.welfareTruthfulFull - M.welfareStrategicFull := by
  have hA_pos : 0 < ∑ i : Fin n, 1 / (-M.a i) := by
    rw [M.sum_inv_neg_a_eq_two_mul_sum_sensitivity Finset.univ]
    linarith [h.sum_sensitivity_pos]
  have hA_ne : ∑ i : Fin n, 1 / (-M.a i) ≠ 0 := ne_of_gt hA_pos
  have hterm (i : Fin n) :
      -M.a i * (M.zTruthfulFull i) ^ 2 -
          (-M.a i * (M.zStrategicFull i) ^ 2 + M.priceGapFull * M.zStrategicFull i) =
        (M.priceGapFull ^ 2 / 4) * (1 / (-M.a i)) := by
    have ha : M.a i ≠ 0 := h.a_ne_zero i
    have hsub : M.zStrategicFull i = M.zTruthfulFull i + M.priceGapFull / (2 * M.a i) := by
      linarith [M.zStrategicFull_sub_zTruthfulFull i]
    rw [hsub]; field_simp [ha]; ring
  have hdiff :
      M.welfareTruthfulFull - M.welfareStrategicFull =
        ((∑ i : Fin n, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
          (1 / (∑ i : Fin n, 1 / (-M.a i))) := by
    have h1 :
        M.welfareTruthfulFull - M.welfareStrategicFull =
          ∑ i : Fin n,
            (-M.a i * (M.zTruthfulFull i) ^ 2 -
              (-M.a i * (M.zStrategicFull i) ^ 2 + M.priceGapFull * M.zStrategicFull i)) := by
      rw [M.prop_usingsw0_WT h, M.prop_usingsw0_WS h, Finset.sum_sub_distrib]
      have hneg :
          ∑ i : Fin n, -M.a i * (M.zTruthfulFull i) ^ 2 =
            -(∑ i : Fin n, M.a i * (M.zTruthfulFull i) ^ 2) := by
        simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]
      linarith
    rw [h1]
    simp_rw [hterm]
    rw [← Finset.mul_sum, M.priceGapFull_eq_formula h,
      M.sum_inv_two_mul_a_eq_neg_half_sum_inv_neg_a Finset.univ]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hA_ne, hN1]; ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff]; positivity

/-- Under admissibility, strategic bidding strictly reduces full-participation social welfare. -/
theorem welfareStrategicFull_lt_welfareTruthfulFull (h : M.IsAdmissible) :
    M.welfareStrategicFull < M.welfareTruthfulFull := by
  have hA_pos : 0 < ∑ i : Fin n, 1 / (-M.a i) := by
    rw [M.sum_inv_neg_a_eq_two_mul_sum_sensitivity Finset.univ]
    linarith [h.sum_sensitivity_pos]
  have hZ_pos : 0 < ∑ i : Fin n, M.zTruthfulFull i := by
    rw [M.sum_zTruthfulFull]; exact h.totalSupplyTruthfulFull_pos
  have hpos : 0 < M.welfareTruthfulFull - M.welfareStrategicFull := by
    rw [(M.fig_Thm1_TS h).1]; positivity
  linarith

/-- Explicit formula and nonnegativity of the welfare loss `W^{TN} - W^{SN}` due to strategic
generator bidding when prosumers cannot sell into the market. -/
theorem fig_Thm1_TNSN (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN =
      ∑ i ∈ M.pricedOutStrategicNoPart ySN, (-M.a i) * (M.zTruthfulFull i) ^ 2 +
        ((∑ i ∈ M.activeStrategicNoPart ySN, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
          (1 / (∑ i ∈ M.activeStrategicNoPart ySN, 1 / (-M.a i))) ∧
    0 ≤ M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN := by
  have hAS_pos : 0 < ∑ i ∈ M.activeProsumers ySN, 1 / (-M.a i) := by
    rw [M.sum_inv_neg_a_eq_two_mul_sum_sensitivity (M.activeProsumers ySN)]
    linarith [h.sum_active_sensitivity_pos hy.pos]
  have hAS_ne : ∑ i ∈ M.activeProsumers ySN, 1 / (-M.a i) ≠ 0 := ne_of_gt hAS_pos
  have hraw :
      M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN =
        ∑ i : Fin n,
          (-M.a i * (M.zTruthfulNoPart i) ^ 2 + M.a i * (M.zStrategicNoPart ySN i) ^ 2 -
            M.priceGapNoPart ySN * M.zStrategicNoPart ySN i) := by
    rw [(M.prop_usingsw0_WTN h).1, M.prop_usingsw0_WSN h hy, Finset.mul_sum,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hneg :
        ∑ i : Fin n, -M.a i * (M.zTruthfulNoPart i) ^ 2 =
          -(∑ i : Fin n, M.a i * (M.zTruthfulNoPart i) ^ 2) := by
      simp_rw [neg_mul]; rw [Finset.sum_neg_distrib]
    linarith
  have hS :
      ∑ i ∈ M.activeProsumers ySN,
          (-M.a i * (M.zTruthfulNoPart i) ^ 2 + M.a i * (M.zStrategicNoPart ySN i) ^ 2 -
            M.priceGapNoPart ySN * M.zStrategicNoPart ySN i) =
        ((∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
          (1 / (∑ i ∈ M.activeProsumers ySN, 1 / (-M.a i))) := by
    have hterm : ∀ i ∈ M.activeProsumers ySN,
        -M.a i * (M.zTruthfulNoPart i) ^ 2 + M.a i * (M.zStrategicNoPart ySN i) ^ 2 -
            M.priceGapNoPart ySN * M.zStrategicNoPart ySN i =
          ((M.priceGapNoPart ySN) ^ 2 / 4) * (1 / (-M.a i)) := fun i hi ↦ by
      have ha : M.a i ≠ 0 := h.a_ne_zero i
      have hTN := M.zTruthfulNoPart_eq_zTruthfulFull_of_active h hy hi
      have hsub :
          M.zStrategicNoPart ySN i =
            M.zTruthfulFull i + M.priceGapNoPart ySN / (2 * M.a i) := by
        linarith [M.zStrategicNoPart_sub_zTruthfulFull_of_active h hy hi]
      rw [hTN, hsub]; field_simp [ha]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, M.priceGapNoPart_eq_formula h hy,
      M.sum_inv_two_mul_a_eq_neg_half_sum_inv_neg_a (M.activeProsumers ySN)]
    have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hAS_ne, hN1]; ring
  have hM :
      ∑ i ∈ M.pricedOutStrategicNoPart ySN,
          (-M.a i * (M.zTruthfulNoPart i) ^ 2 + M.a i * (M.zStrategicNoPart ySN i) ^ 2 -
            M.priceGapNoPart ySN * M.zStrategicNoPart ySN i) =
        ∑ i ∈ M.pricedOutStrategicNoPart ySN, (-M.a i) * (M.zTruthfulFull i) ^ 2 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rcases (M.mem_pricedOutStrategicNoPart_iff ySN i).mp hi with ⟨hz0, hzpos⟩
    rw [hz0, zTruthfulNoPart_apply, max_eq_left (le_of_lt hzpos)]; ring
  have hZ :
      ∑ i ∈ M.nonParticipatingTruthful,
          (-M.a i * (M.zTruthfulNoPart i) ^ 2 + M.a i * (M.zStrategicNoPart ySN i) ^ 2 -
            M.priceGapNoPart ySN * M.zStrategicNoPart ySN i) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hzle : M.zTruthfulFull i ≤ 0 := (M.mem_nonParticipatingTruthful_iff i).mp hi
    have hni : i ∉ M.activeProsumers ySN := fun hmem ↦
      not_lt_of_ge hzle
        (M.zTruthfulFull_pos_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hmem)
    rw [M.zStrategicNoPart_eq_zero_of_notMem h hy hni, zTruthfulNoPart_apply, max_eq_right hzle]
    ring
  have hdiff :
      M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN =
        ∑ i ∈ M.pricedOutStrategicNoPart ySN, (-M.a i) * (M.zTruthfulFull i) ^ 2 +
          ((∑ i ∈ M.activeStrategicNoPart ySN, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
            (1 / (∑ i ∈ M.activeStrategicNoPart ySN, 1 / (-M.a i))) := by
    rw [hraw, M.sum_univ_eq_sum_regimes h hy, hS, hM, hZ,
      M.activeStrategicNoPart_eq_activeProsumers h hy]
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff, M.activeStrategicNoPart_eq_activeProsumers h hy]
  have hM_nonneg :
      0 ≤ ∑ i ∈ M.pricedOutStrategicNoPart ySN, (-M.a i) * (M.zTruthfulFull i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hneg : 0 ≤ -M.a i := by linarith [h.a_neg i]
    nlinarith [sq_nonneg (M.zTruthfulFull i)]
  have hS_nonneg :
      0 ≤ ((∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
          (1 / (∑ i ∈ M.activeProsumers ySN, 1 / (-M.a i))) := by positivity
  linarith

/-- At every positive strategic no-participation fixed point, strategic bidding strictly lowers
social welfare relative to truthful no-participation dispatch. -/
theorem welfareStrategicNoPart_lt_welfareTruthfulNoPart (h : M.IsAdmissible) {ySN : ℝ}
    (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareStrategicNoPart ySN < M.welfareTruthfulNoPart := by
  have hAS_pos : 0 < ∑ i ∈ M.activeProsumers ySN, 1 / (-M.a i) := by
    rw [M.sum_inv_neg_a_eq_two_mul_sum_sensitivity (M.activeProsumers ySN)]
    linarith [h.sum_active_sensitivity_pos hy.pos]
  have hXS_pos : 0 < ∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i :=
    Finset.sum_pos
      (fun i hi ↦ M.zTruthfulFull_pos_of_mem_activeProsumers_of_isNoPartFixedPoint h hy hi)
      (h.activeProsumers_nonempty hy.pos)
  have hM_nonneg :
      0 ≤ ∑ i ∈ M.pricedOutStrategicNoPart ySN, (-M.a i) * (M.zTruthfulFull i) ^ 2 := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hneg : 0 ≤ -M.a i := by linarith [h.a_neg i]
    nlinarith [sq_nonneg (M.zTruthfulFull i)]
  have hS_pos :
      0 < ((∑ i ∈ M.activeProsumers ySN, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
          (1 / (∑ i ∈ M.activeProsumers ySN, 1 / (-M.a i))) := by positivity
  have hdiff := (M.fig_Thm1_TNSN h hy).1
  rw [M.activeStrategicNoPart_eq_activeProsumers h hy] at hdiff
  linarith

private lemma sq_sum_div_two_mul_sum_sensitivity_le (h : M.IsAdmissible) (Mset : Finset (Fin n))
    (hM : Mset.Nonempty) :
    (∑ i ∈ Mset, M.zTruthfulFull i) ^ 2 / (2 * ∑ i ∈ Mset, M.sensitivity i) ≤
      ∑ i ∈ Mset, (-M.a i) * (M.zTruthfulFull i) ^ 2 := by
  set XM : ℝ := ∑ i ∈ Mset, M.zTruthfulFull i
  set SM : ℝ := ∑ i ∈ Mset, M.sensitivity i
  have hSM_pos : 0 < SM := Finset.sum_pos (fun i _ ↦ M.sensitivity_pos (h.a_neg i)) hM
  have hSM_ne : SM ≠ 0 := ne_of_gt hSM_pos
  set t : ℝ := XM / SM
  have hpt : ∀ i ∈ Mset,
      0 ≤ (-M.a i) * (M.zTruthfulFull i) ^ 2 - t * M.zTruthfulFull i +
          (t ^ 2 / 2) * M.sensitivity i := fun i _ ↦ by
    have ha_neg : M.a i < 0 := h.a_neg i
    have ha_ne : M.a i ≠ 0 := ne_of_lt ha_neg
    have hsq_id :
        (-M.a i) * (M.zTruthfulFull i - t * M.sensitivity i) ^ 2 =
          (-M.a i) * (M.zTruthfulFull i) ^ 2 - t * M.zTruthfulFull i +
            (t ^ 2 / 2) * M.sensitivity i := by
      rw [sensitivity_apply]; field_simp [ha_ne]; ring
    rw [← hsq_id]
    have hna : 0 ≤ -M.a i := by linarith
    nlinarith [sq_nonneg (M.zTruthfulFull i - t * M.sensitivity i)]
  have hsum := Finset.sum_nonneg hpt
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  change 0 ≤ (∑ i ∈ Mset, (-M.a i) * (M.zTruthfulFull i) ^ 2) - t * XM + (t ^ 2 / 2) * SM at hsum
  have ht_simp : t * XM - (t ^ 2 / 2) * SM = XM ^ 2 / (2 * SM) := by
    dsimp [t]; field_simp [hSM_ne]; ring
  linarith

private lemma mitigation_sum_of_squares_le {SS SM XS XM : ℝ} (hSS : 0 < SS) (hSM : 0 < SM) :
    (XS + XM) ^ 2 / (2 * ((N : ℝ) + 1) ^ 2 * (SS + SM)) ≤
      XM ^ 2 / (2 * SM) + XS ^ 2 / (2 * ((N : ℝ) + 1) ^ 2 * SS) := by
  set K : ℝ := ((N : ℝ) + 1) ^ 2
  have hK1 : 1 ≤ K := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    dsimp [K]; nlinarith
  have hK_pos : 0 < K := by linarith
  have hSS_SM_pos : 0 < SS + SM := by linarith
  have hdenL : 0 < 2 * K * (SS + SM) := by positivity
  have hdenR1 : (2 * SM) ≠ 0 := ne_of_gt (by positivity)
  have hdenR2 : 2 * K * SS ≠ 0 := ne_of_gt (by positivity)
  have hdenR : 0 < 2 * K * SS * SM := by positivity
  have hrhs_eq :
      XM ^ 2 / (2 * SM) + XS ^ 2 / (2 * K * SS) =
        (K * SS * XM ^ 2 + SM * XS ^ 2) / (2 * K * SS * SM) := by
    field_simp [hdenR1, hdenR2]
  rw [hrhs_eq, div_le_div_iff₀ hdenL hdenR]
  have hsos :
      (K * SS * XM ^ 2 + SM * XS ^ 2) * (2 * K * (SS + SM)) -
          (XS + XM) ^ 2 * (2 * K * SS * SM) =
        2 * K * ((SM * XS - SS * XM) ^ 2 + (K - 1) * SS * (SS + SM) * XM ^ 2) := by ring
  have hKm1 : 0 ≤ K - 1 := by linarith
  have hnonneg :
      0 ≤ 2 * K * ((SM * XS - SS * XM) ^ 2 + (K - 1) * SS * (SS + SM) * XM ^ 2) := by positivity
  linarith

/-- Prosumer participation mitigates the social-welfare loss caused by strategic generator
bidding: `W^T - W^S ≤ W^{TN} - W^{SN}`. -/
theorem fig_Thm1_final (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareTruthfulFull - M.welfareStrategicFull ≤
      M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN := by
  set S : Finset (Fin n) := M.activeProsumers ySN
  set Mset : Finset (Fin n) := M.pricedOutStrategicNoPart ySN
  set Zset : Finset (Fin n) := M.nonParticipatingTruthful
  set XS : ℝ := ∑ i ∈ S, M.zTruthfulFull i
  set XM : ℝ := ∑ i ∈ Mset, M.zTruthfulFull i
  set XZ : ℝ := ∑ i ∈ Zset, M.zTruthfulFull i
  set SS : ℝ := ∑ i ∈ S, M.sensitivity i
  set SM : ℝ := ∑ i ∈ Mset, M.sensitivity i
  set SZ : ℝ := ∑ i ∈ Zset, M.sensitivity i
  have hSS_pos : 0 < SS := h.sum_active_sensitivity_pos hy.pos
  have hSM_nonneg : 0 ≤ SM :=
    Finset.sum_nonneg fun i _ ↦ le_of_lt (M.sensitivity_pos (h.a_neg i))
  have hSZ_nonneg : 0 ≤ SZ :=
    Finset.sum_nonneg fun i _ ↦ le_of_lt (M.sensitivity_pos (h.a_neg i))
  have hXZ_nonpos : XZ ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ (M.mem_nonParticipatingTruthful_iff i).mp hi
  have hX_sum : ∑ i : Fin n, M.zTruthfulFull i = XS + XM + XZ :=
    M.sum_univ_eq_sum_regimes h hy M.zTruthfulFull
  have hS_sum : ∑ i : Fin n, M.sensitivity i = SS + SM + SZ :=
    M.sum_univ_eq_sum_regimes h hy M.sensitivity
  have hX_pos : 0 < XS + XM + XZ := by
    rw [← hX_sum, M.sum_zTruthfulFull]; exact h.totalSupplyTruthfulFull_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hLHS_eq :
      M.welfareTruthfulFull - M.welfareStrategicFull =
        (XS + XM + XZ) ^ 2 / (2 * ((N : ℝ) + 1) ^ 2 * (SS + SM + SZ)) := by
    rw [(M.fig_Thm1_TS h).1, hX_sum, M.sum_inv_neg_a_eq_two_mul_sum_sensitivity Finset.univ,
      hS_sum]
    have hden : SS + SM + SZ ≠ 0 := ne_of_gt (by linarith)
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1_pos
    field_simp [hden, hN1_ne]
  have hRHS_eq :
      M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN =
        (∑ i ∈ Mset, (-M.a i) * (M.zTruthfulFull i) ^ 2) +
          XS ^ 2 / (2 * ((N : ℝ) + 1) ^ 2 * SS) := by
    rw [(M.fig_Thm1_TNSN h hy).1, M.activeStrategicNoPart_eq_activeProsumers h hy,
      M.sum_inv_neg_a_eq_two_mul_sum_sensitivity S]
    congr 1
    change (XS / ((N : ℝ) + 1)) ^ 2 * (1 / (2 * SS)) =
      XS ^ 2 / (2 * ((N : ℝ) + 1) ^ 2 * SS)
    have hSS_ne : SS ≠ 0 := ne_of_gt hSS_pos
    have hN1_ne : (N : ℝ) + 1 ≠ 0 := ne_of_gt hN1_pos
    field_simp [hSS_ne, hN1_ne]
  rw [hLHS_eq, hRHS_eq]
  have hstep1 :
      (XS + XM + XZ) ^ 2 / (2 * ((N : ℝ) + 1) ^ 2 * (SS + SM + SZ)) ≤
        (XS + XM) ^ 2 / (2 * ((N : ℝ) + 1) ^ 2 * (SS + SM)) := by
    have hden1 : 0 < 2 * ((N : ℝ) + 1) ^ 2 * (SS + SM + SZ) := by positivity
    have hden2 : 0 < 2 * ((N : ℝ) + 1) ^ 2 * (SS + SM) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hsq_le : (XS + XM + XZ) ^ 2 ≤ (XS + XM) ^ 2 := by
      have hle : XS + XM + XZ ≤ XS + XM := by linarith
      nlinarith
    have hden_le :
        2 * ((N : ℝ) + 1) ^ 2 * (SS + SM) ≤ 2 * ((N : ℝ) + 1) ^ 2 * (SS + SM + SZ) := by
      have hK_pos : 0 ≤ 2 * ((N : ℝ) + 1) ^ 2 := by positivity
      nlinarith
    exact le_trans
      (mul_le_mul_of_nonneg_right hsq_le (le_of_lt hden2))
      (mul_le_mul_of_nonneg_left hden_le (sq_nonneg _))
  refine le_trans hstep1 ?_
  rcases Mset.eq_empty_or_nonempty with hM_empty | hM_ne
  · have hXM0 : XM = 0 := by simp [XM, hM_empty]
    have hSM0 : SM = 0 := by simp [SM, hM_empty]
    have hsum0 : ∑ i ∈ Mset, (-M.a i) * (M.zTruthfulFull i) ^ 2 = 0 := by simp [hM_empty]
    rw [hXM0, hSM0, hsum0, add_zero, add_zero, zero_add]
  · have hSM_pos : 0 < SM :=
      Finset.sum_pos (fun i _ ↦ M.sensitivity_pos (h.a_neg i)) hM_ne
    have hcs : XM ^ 2 / (2 * SM) ≤ ∑ i ∈ Mset, (-M.a i) * (M.zTruthfulFull i) ^ 2 :=
      M.sq_sum_div_two_mul_sum_sensitivity_le h Mset hM_ne
    have hsos := mitigation_sum_of_squares_le (N := N) (XS := XS) (XM := XM) hSS_pos hSM_pos
    linarith

/-- Explicit formula and nonnegativity of the welfare gain `W^S - W^{SN}` from allowing prosumer
participation when generators bid strategically. -/
theorem fig_Thm1_SSN (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareStrategicFull - M.welfareStrategicNoPart ySN =
      ∑ i : Fin n, (-M.a i * (M.zStrategicFull i) ^ 2 + M.priceGapFull * M.zStrategicFull i) +
        ∑ i : Fin n, M.a i * (M.zStrategicNoPart ySN i) ^ 2 -
        M.priceGapNoPart ySN * ∑ i : Fin n, M.zStrategicNoPart ySN i ∧
    0 ≤ M.welfareStrategicFull - M.welfareStrategicNoPart ySN := by
  refine ⟨by rw [M.prop_usingsw0_WS h, M.prop_usingsw0_WSN h hy]; ring,
    by linarith [(M.fig_Thm1_TTN h).2, M.fig_Thm1_final h hy]⟩

/-- Complete bundle of all five explicit pairwise social-welfare identities and inequalities. -/
theorem fig_Thm1 (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    (M.welfareTruthfulFull - M.welfareTruthfulNoPart =
        -(∑ i ∈ M.nonParticipatingTruthful, M.a i * (M.zTruthfulFull i) ^ 2) ∧
      0 ≤ M.welfareTruthfulFull - M.welfareTruthfulNoPart) ∧
    (M.welfareStrategicFull - M.welfareStrategicNoPart ySN =
        ∑ i : Fin n, (-M.a i * (M.zStrategicFull i) ^ 2 + M.priceGapFull * M.zStrategicFull i) +
          ∑ i : Fin n, M.a i * (M.zStrategicNoPart ySN i) ^ 2 -
          M.priceGapNoPart ySN * ∑ i : Fin n, M.zStrategicNoPart ySN i ∧
      0 ≤ M.welfareStrategicFull - M.welfareStrategicNoPart ySN) ∧
    (M.welfareTruthfulFull - M.welfareStrategicFull =
        ((∑ i : Fin n, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
          (1 / (∑ i : Fin n, 1 / (-M.a i))) ∧
      0 ≤ M.welfareTruthfulFull - M.welfareStrategicFull) ∧
    (M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN =
        ∑ i ∈ M.pricedOutStrategicNoPart ySN, (-M.a i) * (M.zTruthfulFull i) ^ 2 +
          ((∑ i ∈ M.activeStrategicNoPart ySN, M.zTruthfulFull i) / ((N : ℝ) + 1)) ^ 2 *
            (1 / (∑ i ∈ M.activeStrategicNoPart ySN, 1 / (-M.a i))) ∧
      0 ≤ M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN) ∧
    M.welfareTruthfulFull - M.welfareStrategicFull ≤
      M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN :=
  ⟨M.fig_Thm1_TTN h, M.fig_Thm1_SSN h hy, M.fig_Thm1_TS h, M.fig_Thm1_TNSN h hy,
    M.fig_Thm1_final h hy⟩

/-! ### 4. Main Welfare-Comparison Theorem (`\label{thm:power}`) -/

/-- Under admissibility, at every positive strategic no-participation fixed point `ySN`:
1. Prosumer participation weakly increases social welfare under both truthful (`W^{TN} ≤ W^T`)
   and strategic (`W^{SN} ≤ W^S`) generator bidding;
2. Truthful generator bidding yields higher social welfare than strategic generator bidding both
   with (`W^S ≤ W^T`) and without (`W^{SN} ≤ W^{TN}`) prosumer participation;
3. Prosumer participation mitigates generator market power, reducing the welfare loss from
   strategic bidding (`W^T - W^S ≤ W^{TN} - W^{SN}`). -/
theorem thm_power (h : M.IsAdmissible) {ySN : ℝ} (hy : M.IsNoPartFixedPoint ySN) :
    M.welfareTruthfulNoPart ≤ M.welfareTruthfulFull ∧
      M.welfareStrategicNoPart ySN ≤ M.welfareStrategicFull ∧
      M.welfareStrategicFull ≤ M.welfareTruthfulFull ∧
      M.welfareStrategicNoPart ySN ≤ M.welfareTruthfulNoPart ∧
      M.welfareTruthfulFull - M.welfareStrategicFull ≤
        M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN :=
  ⟨by linarith [(M.fig_Thm1_TTN h).2],
    by linarith [(M.fig_Thm1_SSN h hy).2],
    by linarith [(M.fig_Thm1_TS h).2],
    by linarith [(M.fig_Thm1_TNSN h hy).2],
    M.fig_Thm1_final h hy⟩

/-- Unconditional existence-and-comparison form of the main theorem under `IsAdmissible`: there
exists a positive fixed point `ySN > 0` of the strategic no-participation supply equation such
that all four allocations solve their respective system-operator welfare-maximization problems
and all five pairwise social-welfare and market-power-mitigation inequalities hold. -/
theorem thm_power_exists (h : M.IsAdmissible) :
    ∃ ySN : ℝ,
      0 < ySN ∧
      M.IsNoPartFixedPoint ySN ∧
      M.IsTruthfulFullOptimal M.zTruthfulFull M.yTruthfulFull ∧
      ((M.zStrategicFull, M.yStrategicFull) ∈ M.fullFeasibleSet ∧
        (∀ j, 0 < M.yStrategicFull j) ∧
        IsMaxOn (fun p ↦ M.apparentSocialWelfareFull (fun _ ↦ M.strategicFullBid) p.1 p.2)
          M.fullFeasibleSet (M.zStrategicFull, M.yStrategicFull)) ∧
      (M.IsTruthfulNoPartFeasible M.zTruthfulNoPart M.yTruthfulNoPart ∧
        IsMaxOn (fun p : (Fin n → ℝ) × (Fin N → ℝ) ↦ M.socialWelfare p.1 p.2)
          {p | M.IsTruthfulNoPartFeasible p.1 p.2} (M.zTruthfulNoPart, M.yTruthfulNoPart)) ∧
      (M.IsTruthfulNoPartFeasible (M.zStrategicNoPart ySN) (M.yStrategicNoPart ySN) ∧
        (∀ j, 0 < M.yStrategicNoPart ySN j) ∧
        IsMaxOn
          (fun p : (Fin n → ℝ) × (Fin N → ℝ) ↦
            M.apparentSocialWelfareNoPart (fun _ ↦ M.strategicNoPartBid ySN) p.1 p.2)
          {p | M.IsTruthfulNoPartFeasible p.1 p.2}
          (M.zStrategicNoPart ySN, M.yStrategicNoPart ySN)) ∧
      (M.welfareTruthfulNoPart ≤ M.welfareTruthfulFull ∧
        M.welfareStrategicNoPart ySN ≤ M.welfareStrategicFull ∧
        M.welfareStrategicFull ≤ M.welfareTruthfulFull ∧
        M.welfareStrategicNoPart ySN ≤ M.welfareTruthfulNoPart ∧
        M.welfareTruthfulFull - M.welfareStrategicFull ≤
          M.welfareTruthfulNoPart - M.welfareStrategicNoPart ySN) := by
  obtain ⟨ySN, hy⟩ := M.exists_isNoPartFixedPoint_pos h
  exact ⟨ySN, hy.pos, hy, M.prop_power1_optimal h,
    M.prop_power2_so_optimal h (fun _ _ ↦ rfl),
    ⟨M.truthfulNoPart_feasible h, M.truthfulNoPart_isMaxOn h⟩,
    M.prop_power2n_so_optimal h hy (fun _ _ ↦ rfl),
    M.thm_power h hy⟩

/-- Concrete non-vacuity and multi-equilibrium verification: on the two-prosumer admissible
market `erratumStrategicNoPartMarket`, all five welfare inequalities hold simultaneously at both
distinct strategic no-participation fixed points `ySN = 6` and `ySN = 206`. -/
theorem erratumStrategicNoPartMarket_thm_power_both_fixedPoints :
    (erratumStrategicNoPartMarket.welfareTruthfulNoPart ≤
        erratumStrategicNoPartMarket.welfareTruthfulFull ∧
      erratumStrategicNoPartMarket.welfareStrategicNoPart 6 ≤
        erratumStrategicNoPartMarket.welfareStrategicFull ∧
      erratumStrategicNoPartMarket.welfareStrategicFull ≤
        erratumStrategicNoPartMarket.welfareTruthfulFull ∧
      erratumStrategicNoPartMarket.welfareStrategicNoPart 6 ≤
        erratumStrategicNoPartMarket.welfareTruthfulNoPart ∧
      erratumStrategicNoPartMarket.welfareTruthfulFull -
          erratumStrategicNoPartMarket.welfareStrategicFull ≤
        erratumStrategicNoPartMarket.welfareTruthfulNoPart -
          erratumStrategicNoPartMarket.welfareStrategicNoPart 6) ∧
    (erratumStrategicNoPartMarket.welfareTruthfulNoPart ≤
        erratumStrategicNoPartMarket.welfareTruthfulFull ∧
      erratumStrategicNoPartMarket.welfareStrategicNoPart 206 ≤
        erratumStrategicNoPartMarket.welfareStrategicFull ∧
      erratumStrategicNoPartMarket.welfareStrategicFull ≤
        erratumStrategicNoPartMarket.welfareTruthfulFull ∧
      erratumStrategicNoPartMarket.welfareStrategicNoPart 206 ≤
        erratumStrategicNoPartMarket.welfareTruthfulNoPart ∧
      erratumStrategicNoPartMarket.welfareTruthfulFull -
          erratumStrategicNoPartMarket.welfareStrategicFull ≤
        erratumStrategicNoPartMarket.welfareTruthfulNoPart -
          erratumStrategicNoPartMarket.welfareStrategicNoPart 206) :=
  ⟨erratumStrategicNoPartMarket.thm_power erratumStrategicNoPartMarket_isAdmissible
      erratumStrategicNoPartMarket_isNoPartFixedPoint_six,
    erratumStrategicNoPartMarket.thm_power erratumStrategicNoPartMarket_isAdmissible
      erratumStrategicNoPartMarket_isNoPartFixedPoint_twoHundredSix⟩

end PowerMarket

end

end

end Papers.arxiv_2209_07020
