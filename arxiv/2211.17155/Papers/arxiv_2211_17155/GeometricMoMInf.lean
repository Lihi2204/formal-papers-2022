module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ho Yun, Byeong U. Park, "Exponential
   concentration for geometric-median-of-means in non-positive curvature spaces",
   arXiv:2211.17155, https://arxiv.org/abs/2211.17155, DOI: https://doi.org/10.3150/22-bej1569.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_17155.BlockTournament
public import Papers.arxiv_2211_17155.Defs
public import Papers.arxiv_2211_17155.EmpiricalChaining
public import Papers.arxiv_2211_17155.GeometricMoM
public import PaperLib.Probability.GaussianTail.SudakovMinoration
public import TauCeti.Topology.MetricSpace.CATZero

import Papers.arxiv_2211_17155.Considerations
import Papers.arxiv_2211_17155.EmpiricalMeans
import Papers.arxiv_2211_17155.HilbertExamples
import Papers.arxiv_2211_17155.MetricEntropy
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Infinite-Dimensional Exponential Concentration for Quadratic Geometric-Median-of-Means

This module formalizes the infinite-dimensional exponential concentration bounds for the quadratic
geometric-median-of-means estimator (`IsGeometricMoM` with $\eta = d^2$) under curvature entropy
`(B2)` from Section 5.1 of Ho Yun and Byeong U. Park, *Exponential concentration for
geometric-median-of-means in non-positive curvature spaces* (`arXiv:2211.17155`), together with
the latent condition remark and an intended-domain joint non-vacuity witness, under standard Lean
axioms.

## Main declarations

- `thm_inf_mom_of_blockCount`, `cor_inf_mom_of_blockCount`, `thm_inf_mom_of_blockCount_log`,
  `cor_inf_mom_of_blockCount_log`, `thm_inf_mom`, `cor_inf_mom`, `thm_inf_mom_log`,
  `cor_inf_mom_log`, `thm_inf_mom_of_eq`, `cor_inf_mom_of_eq`: infinite-dimensional quadratic
  geometric-MoM exponential concentration under `(B2)` for $\zeta \ge 1$.
- `blockCount_le_n_iff_exp_le`: equivalence $\lceil \log(1 / \Delta) / (2 q^2) \rceil \le n
  \iff e^{-2 q^2 n} \le \Delta$.
- `geometricMoM_joint_nonvacuity`: concrete joint non-vacuity witness on $\mathbb{R}$ with
  Rademacher distribution verifying all standing and local hypotheses of `thm_fin_mom`,
  `cor_fin_mom`, `thm_inf_mom`, and `cor_inf_mom`.

## Source correspondence

In `Med-Mean-arXiv.tex`, Section 5.1 and Appendix A.2:
- Theorem 4: `thm_inf_mom_of_blockCount`, `thm_inf_mom_of_blockCount_log`,
  `thm_inf_mom`, `thm_inf_mom_log`, `thm_inf_mom_of_eq`.
- Corollary 2: `cor_inf_mom_of_blockCount`, `cor_inf_mom_of_blockCount_log`,
  `cor_inf_mom`, `cor_inf_mom_log`, `cor_inf_mom_of_eq`.
- Latent sample-size remark (`Med-Mean-arXiv.tex:946-948`): `blockCount_le_n_iff_exp_le`.

## Formalization Notes

When $\zeta = 1$, `Med-Mean-arXiv.tex:968` states $\log n$ rather than $\max(1, \log n)$, which
would yield a degenerate radius $0$ at $n = 1$; here `thm_inf_mom` and `cor_inf_mom` use
$\max(1, \log n)$ for all $n \ge 1$, while `thm_inf_mom_log` and `cor_inf_mom_log` recover
exact $\log n$ for all $n \ge 3$.
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Infinite-Dimensional Quadratic Geometric-Median-of-Means Concentration (`thm_inf_mom`,
`cor_inf_mom`) -/

section InfiniteDimMoM

private lemma inv_sqrt_delta0 {q : ℝ} (hq : 0 < 1 - 2 * q) :
    1 / √((1 - 2 * q) / 2) = √2 / √(1 - 2 * q) := by
  rw [Real.sqrt_div hq.le, one_div_div]

private lemma curvatureRate_one_block_le {n k m : ℕ} (hk : 0 < k) (hm_pos : 0 < m)
    (hmn : m ≤ n) (hm_ge : (n : ℝ) / k ≤ m) :
    curvatureRate 1 m ≤ max 1 (Real.log n) * √((k : ℝ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hm_pos hmn)
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hk_real : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [curvatureRate_one]
  have hmax : max 1 (Real.log m) ≤ max 1 (Real.log n) :=
    max_le_max le_rfl (Real.log_le_log hm_real (Nat.cast_le.mpr hmn))
  have hdiv_le : 1 / √(m : ℝ) ≤ √((k : ℝ) / n) := by
    rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
    exact Real.sqrt_le_sqrt <| (one_div_le_one_div_of_le (div_pos hn_pos hk_real) hm_ge).trans_eq
      (one_div_div _ _)
  calc max 1 (Real.log m) / √(m : ℝ)
      = max 1 (Real.log m) * (1 / √(m : ℝ)) := by rw [div_eq_mul_one_div]
    _ ≤ max 1 (Real.log n) * √((k : ℝ) / n) :=
        mul_le_mul hmax hdiv_le (by positivity) (by positivity)

private lemma curvatureRate_gt_one_block_le {ζ : ℝ} (hζ : 1 < ζ) {n k m : ℕ}
    (hk : 0 < k) (hn : 0 < n) (hm_pos : 0 < m) (hm_ge : (n : ℝ) / k ≤ m) :
    curvatureRate ζ m ≤ ((k : ℝ) / n) ^ (1 / (2 * ζ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hζ_pos : 0 < ζ := zero_lt_one.trans hζ
  rw [curvatureRate_gt_one hζ]
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hkn_pos : 0 < (k : ℝ) / n := div_pos hk_pos hn_pos
  have hinv_le : (m : ℝ)⁻¹ ≤ (k : ℝ) / n := by
    calc (m : ℝ)⁻¹ = 1 / (m : ℝ) := (one_div _).symm
      _ ≤ 1 / ((n : ℝ) / k) := one_div_le_one_div_of_le (div_pos hn_pos hk_pos) hm_ge
      _ = (k : ℝ) / n := one_div_div _ _
  rw [Real.rpow_neg hm_real.le, ← Real.inv_rpow hm_real.le]
  exact Real.rpow_le_rpow (inv_nonneg.mpr hm_real.le) hinv_le (by positivity)

private lemma one_le_log_of_three_le {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ Real.log n := by
  have hb := Real.exp_bound (x := (1 : ℝ)) (by norm_num) (n := 3) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 3, (1 : ℝ) ^ m / m.factorial) = 5 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  rw [hsum] at hb
  have hexp3 : Real.exp 1 ≤ 3 := by
    have := (abs_sub_le_iff.mp hb).1; norm_num at this; linarith
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast hn3
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (hexp3.trans hn)

private lemma thm_inf_mom_of_rad_le {M : Type*} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ}
    (B : BlockPartition n k) (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A ζ Δ q R : ℝ} (hζ : 1 ≤ ζ) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A ζ)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k)
    (hR : (2 * infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
        (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
          else ((k : ℝ) / n) ^ (1 / (2 * ζ))) ≤ R) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, R < dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  obtain ⟨hk_pos, hn_pos⟩ := ceil_mom_pos_and_le_n B hΔ hq hk
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  obtain ⟨hA1, hA2, hm⟩ := dist_sq_catZero_setup hxStar
  have hΔ₀ : (1 - 2 * q) / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hq.2], by linarith [hq.1]⟩
  let rate : ℝ := if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
    else ((k : ℝ) / n) ^ (1 / (2 * ζ))
  let ε : ℝ := (infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar * rate
  have hinf_pos := infConvConst_pos hB2'.1 hB2'.2.1
  have hε_nn : 0 ≤ ε := by
    have : 0 < 1 - 2 * q := by linarith [hq.2]
    have := frechetStdDev_nonneg P xStar
    dsimp only [ε, rate]; split_ifs <;> positivity
  have hmaj : 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, 2 * ε < dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
    refine block_hoeffding_catZero_majority B hΔ hq hk fun j ↦ ?_
    have : NeZero (B.blocks j).card := ⟨(B.card_pos j).ne'⟩
    obtain ⟨E_j, hEm, hEp, hEb⟩ := thm_inf_conv_event_div_sqrt_two hP2 hA1 hA2 le_rfl hxStar hB2 hm
      (B.blocks j).card hΔ₀
    refine ⟨E_j, hEm, (by linarith : 1 / 2 + q ≤ 1 - (1 - 2 * q) / 2).trans hEp, fun Y hY x hx ↦ ?_⟩
    have hmn : (B.blocks j).card ≤ n :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans B.sum_card_le
    have hrate_le : curvatureRate ζ (B.blocks j).card ≤ rate := by
      dsimp only [rate]
      rcases eq_or_lt_of_le hζ with rfl | hζ_gt
      · simp only [ite_true]
        exact curvatureRate_one_block_le hk_pos (B.card_pos j) hmn (hcard j)
      · simp only [hζ_gt.ne', ite_false]
        exact curvatureRate_gt_one_block_le hζ_gt hk_pos hn_pos (B.card_pos j) (hcard j)
    have hεj_le : infConvConst A ζ / √2 * curvatureRate ζ (B.blocks j).card *
        (frechetStdDev P xStar / √((1 - 2 * q) / 2)) ≤ ε := by
      have hq_pos : 0 < 1 - 2 * q := by linarith [hq.2]
      have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      rw [div_eq_mul_inv (frechetStdDev P xStar), ← one_div, inv_sqrt_delta0 hq_pos]
      have hfac_nn : 0 ≤ infConvConst A ζ * (frechetStdDev P xStar / √(1 - 2 * q)) := by
        have := frechetStdDev_nonneg P xStar; positivity
      calc infConvConst A ζ / √2 * curvatureRate ζ (B.blocks j).card *
              (frechetStdDev P xStar * (√2 / √(1 - 2 * q)))
          = infConvConst A ζ * (frechetStdDev P xStar / √(1 - 2 * q)) *
              curvatureRate ζ (B.blocks j).card := by field_simp [h2_ne]
        _ ≤ infConvConst A ζ * (frechetStdDev P xStar / √(1 - 2 * q)) * rate :=
            mul_le_mul_of_nonneg_left hrate_le hfac_nn
        _ = ε := by dsimp only [ε]; ring
    have hbound : ∀ z : M, empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar -
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) z ≤ ε ^ 2 := fun z ↦ by
      have hz := (hEb Y hY).1 z
      rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.one_rpow, one_mul,
        show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_two] at hz
      have hnn : 0 ≤ infConvConst A ζ / √2 * curvatureRate ζ (B.blocks j).card *
          (frechetStdDev P xStar / √((1 - 2 * q) / 2)) := by
        have := hinf_pos.le; have := curvatureRate_pos hB2'.2.1 (B.blocks j).card
        have := frechetStdDev_nonneg P xStar; positivity
      exact hz.trans (pow_le_pow_left₀ hnn hεj_le 2)
    have hx' : empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar <
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) x := by
      let γ : M := TauCeti.catZeroGeodesic xStar x (1 / 2)
      have hcn_sum : ∑ i : Fin (B.blocks j).card, dist γ (Y i) ^ 2 ≤
          (1 / 2 : ℝ) * ∑ i : Fin (B.blocks j).card, dist xStar (Y i) ^ 2 +
            (1 / 2 : ℝ) * ∑ i : Fin (B.blocks j).card, dist x (Y i) ^ 2 -
            ((B.blocks j).card : ℝ) * (dist xStar x ^ 2 / 4) := by
        have hpt : ∀ i : Fin (B.blocks j).card, dist γ (Y i) ^ 2 ≤
            (1 / 2 : ℝ) * dist xStar (Y i) ^ 2 + (1 / 2 : ℝ) * dist x (Y i) ^ 2 -
              dist xStar x ^ 2 / 4 := fun i ↦ by
          have h := catZero_cn_inequality_catZeroGeodesic xStar x (Y i)
            (t := 1 / 2) ⟨by norm_num, by norm_num⟩
          linarith
        calc ∑ i : Fin (B.blocks j).card, dist γ (Y i) ^ 2
            ≤ ∑ i : Fin (B.blocks j).card,
                ((1 / 2 : ℝ) * dist xStar (Y i) ^ 2 + (1 / 2 : ℝ) * dist x (Y i) ^ 2 -
                  dist xStar x ^ 2 / 4) := Finset.sum_le_sum fun i _ ↦ hpt i
          _ = (1 / 2 : ℝ) * ∑ i : Fin (B.blocks j).card, dist xStar (Y i) ^ 2 +
                (1 / 2 : ℝ) * ∑ i : Fin (B.blocks j).card, dist x (Y i) ^ 2 -
                ((B.blocks j).card : ℝ) * (dist xStar x ^ 2 / 4) := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_pos : (0 : ℝ) < (B.blocks j).card := Nat.cast_pos.mpr (B.card_pos j)
      have hcn_obj : empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) γ ≤
          (1 / 2 : ℝ) * empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar +
            (1 / 2 : ℝ) * empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) x -
            dist xStar x ^ 2 / 4 := by
        simp only [empiricalFrechetObjective_apply, empiricalExpectation_def, Fintype.card_fin]
        have hmul := mul_le_mul_of_nonneg_left hcn_sum (inv_nonneg.mpr hm_pos.le)
        refine hmul.trans_eq ?_
        have hm_ne : ((B.blocks j).card : ℝ) ≠ 0 := hm_pos.ne'
        field_simp
      have hgap := hbound γ
      have hsq_gt : 4 * ε ^ 2 < dist xStar x ^ 2 := by
        rw [dist_comm]; nlinarith [sq_nonneg (dist x xStar - 2 * ε)]
      linarith
    exact hx'
  have h2ε : 2 * ε = (2 * infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
      rate := by dsimp only [ε]; ring
  exact hmaj.trans (measureReal_mono fun X hX x hx ↦ hX x (h2ε ▸ hR.trans_lt hx))

private lemma inf_mom_radius_of_k_le {M : Type*} [MeasurableSpace M] [PseudoMetricSpace M]
    (P : Measure M) (xStar : M) {A ζ Δ q : ℝ} {n k : ℕ}
    (hA : 0 < A) (hζ : 1 ≤ ζ) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn : 0 < n) {c : ℝ} (hc_ge1 : 1 ≤ c) (hc_le2 : c ≤ 2)
    (hk_le : (k : ℝ) ≤ c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) :
    (2 * infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
        (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
          else ((k : ℝ) / n) ^ (1 / (2 * ζ))) ≤
      momInfConst A ζ q * frechetStdDev P xStar *
        (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
          else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc_ge1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : 0 < q := hq.1
  have h1_2q : 0 < 1 - 2 * q := by linarith [hq.2]
  have hinf_pos := infConvConst_pos hA (zero_lt_one.trans_le hζ)
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h12q_ne : √(1 - 2 * q) ≠ 0 := (Real.sqrt_pos.mpr h1_2q).ne'
  have hdiv_le : (k : ℝ) / n ≤ (c / (2 * q ^ 2)) * (Real.log (1 / Δ) / n) := by
    calc (k : ℝ) / n ≤ (c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) / n :=
          div_le_div_of_nonneg_right hk_le hn_pos.le
      _ = (c / (2 * q ^ 2)) * (Real.log (1 / Δ) / n) := by ring
  have hc_div : √c / (√2 * q) ≤ 1 / q := by
    have hsqc : √c ≤ √2 := Real.sqrt_le_sqrt hc_le2
    calc √c / (√2 * q) ≤ √2 / (√2 * q) := div_le_div_of_nonneg_right hsqc (by positivity)
      _ = 1 / q := by field_simp [h2_ne, hq_pos.ne']
  have hbase : (2 * infConvConst A ζ / √(1 - 2 * q)) *
        (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
          else ((k : ℝ) / n) ^ (1 / (2 * ζ))) ≤
      momInfConst A ζ q *
        (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
          else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) := by
    rcases eq_or_lt_of_le hζ with rfl | hζ_gt
    · simp only [ite_true]
      have hsqrt_le : √((k : ℝ) / n) ≤ (1 / q) * √(Real.log (1 / Δ) / n) := by
        refine (Real.sqrt_le_sqrt hdiv_le).trans ?_
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div hc_pos.le, Real.sqrt_mul zero_le_two,
          Real.sqrt_sq hq_pos.le]
        exact mul_le_mul_of_nonneg_right hc_div (Real.sqrt_nonneg _)
      have hfac_nn : 0 ≤ (2 * infConvConst A 1 / √(1 - 2 * q)) * max 1 (Real.log n) := by
        positivity
      calc (2 * infConvConst A 1 / √(1 - 2 * q)) * (max 1 (Real.log n) * √((k : ℝ) / n))
          = (2 * infConvConst A 1 / √(1 - 2 * q)) * max 1 (Real.log n) *
              √((k : ℝ) / n) := by ring
        _ ≤ (2 * infConvConst A 1 / √(1 - 2 * q)) * max 1 (Real.log n) *
              ((1 / q) * √(Real.log (1 / Δ) / n)) :=
            mul_le_mul_of_nonneg_left hsqrt_le hfac_nn
        _ = momInfConst A 1 q * (max 1 (Real.log n) * √(Real.log (1 / Δ) / n)) := by
            rw [momInfConst_def]; field_simp [h12q_ne, hq_pos.ne']
    · simp only [hζ_gt.ne', ite_false]
      have hζ_pos : 0 < ζ := zero_lt_one.trans hζ_gt
      have hlog_nn : 0 ≤ Real.log (1 / Δ) / n :=
        div_nonneg (Real.log_pos ((one_lt_div hΔ.1).mpr hΔ.2)).le hn_pos.le
      have hpow_le : ((k : ℝ) / n) ^ (1 / (2 * ζ)) ≤
          (c / (2 * q ^ 2)) ^ (1 / (2 * ζ)) * (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)) :=
        (Real.rpow_le_rpow (by positivity) hdiv_le (by positivity)).trans_eq
          (Real.mul_rpow (by positivity) hlog_nn)
      have hc_base_ge1 : 1 ≤ c / (2 * q ^ 2) := by
        rw [one_le_div (by positivity)]
        have hq_sq : q ^ 2 < 1 / 4 := by nlinarith [hq.1, hq.2]
        linarith
      have hc_rpow_le : (c / (2 * q ^ 2)) ^ (1 / (2 * ζ)) ≤ 1 / q := by
        calc (c / (2 * q ^ 2)) ^ (1 / (2 * ζ))
            ≤ (c / (2 * q ^ 2)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hc_base_ge1
                (one_div_le_one_div_of_le two_pos (by linarith))
          _ = √(c / (2 * q ^ 2)) := (Real.sqrt_eq_rpow _).symm
          _ = √c / (√2 * q) := by
              rw [Real.sqrt_div hc_pos.le, Real.sqrt_mul zero_le_two, Real.sqrt_sq hq_pos.le]
          _ ≤ 1 / q := hc_div
      have hfac_nn : 0 ≤ (2 * infConvConst A ζ / √(1 - 2 * q)) *
          (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)) := by positivity
      calc (2 * infConvConst A ζ / √(1 - 2 * q)) * ((k : ℝ) / n) ^ (1 / (2 * ζ))
          ≤ (2 * infConvConst A ζ / √(1 - 2 * q)) *
              ((c / (2 * q ^ 2)) ^ (1 / (2 * ζ)) * (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = (2 * infConvConst A ζ / √(1 - 2 * q)) *
              (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)) * (c / (2 * q ^ 2)) ^ (1 / (2 * ζ)) := by ring
        _ ≤ (2 * infConvConst A ζ / √(1 - 2 * q)) *
              (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)) * (1 / q) :=
            mul_le_mul_of_nonneg_left hc_rpow_le hfac_nn
        _ = momInfConst A ζ q * (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)) := by
            rw [momInfConst_def]; field_simp [h12q_ne, hq_pos.ne']
  calc (2 * infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
        (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
          else ((k : ℝ) / n) ^ (1 / (2 * ζ)))
      = (2 * infConvConst A ζ / √(1 - 2 * q)) *
          (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
            else ((k : ℝ) / n) ^ (1 / (2 * ζ))) * frechetStdDev P xStar := by ring
    _ ≤ momInfConst A ζ q *
          (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
            else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) * frechetStdDev P xStar :=
        mul_le_mul_of_nonneg_right hbase (frechetStdDev_nonneg P xStar)
    _ = momInfConst A ζ q * frechetStdDev P xStar *
          (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
            else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) := by ring

/-- **Theorem 4 (`\label{thm_inf_mom}`, general block-count form)**: exponential concentration of
the majority tournament around $x^*$ on any separable $\mathrm{CAT}(0)$ space under `(B2)` for
$\zeta \ge 1$. -/
theorem thm_inf_mom_of_blockCount {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A ζ Δ q : ℝ} (hζ : 1 ≤ ζ) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A ζ)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        (2 * infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
            (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
              else ((k : ℝ) / n) ^ (1 / (2 * ζ))) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} :=
  thm_inf_mom_of_rad_le B hcard hζ hP2 hxStar hB2 hΔ hq hk le_rfl

/-- **Corollary 2 (`\label{cor_inf_mom}`, general block-count form)**: exponential concentration of
any quadratic geometric-median-of-means estimator $x_{MM}$ around $x^*$ under `(B2)` for
$\zeta \ge 1$. -/
theorem cor_inf_mom_of_blockCount {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A ζ Δ q : ℝ} (hζ : 1 ≤ ζ) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A ζ)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k)
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        (2 * infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
          (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
            else ((k : ℝ) / n) ^ (1 / (2 * ζ)))} := by
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  have hinf_pos := infConvConst_pos hB2'.1 hB2'.2.1
  have : 0 < 1 - 2 * q := by linarith [hq.2]
  have := frechetStdDev_nonneg P xStar
  have hR_nn : 0 ≤ (2 * infConvConst A ζ / √(1 - 2 * q)) * frechetStdDev P xStar *
      (if ζ = 1 then max 1 (Real.log n) * √((k : ℝ) / n)
        else ((k : ℝ) / n) ^ (1 / (2 * ζ))) := by split_ifs <;> positivity
  exact cor_of_defeats_prob B (ceil_mom_pos_and_le_n B hΔ hq hk).1 xMM hxMM hR_nn
    (thm_inf_mom_of_blockCount B hcard hζ hP2 hxStar hB2 hΔ hq hk)

/-- Specialization of `thm_inf_mom_of_blockCount` at $\zeta = 1$ and $n \ge 3$, exposing the
explicit $\log n \cdot \sqrt{k / n}$ rate factor. -/
theorem thm_inf_mom_of_blockCount_log {M : Type*} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ}
    (B : BlockPartition n k) (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A Δ q : ℝ} (hn3 : 3 ≤ n) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A 1)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        (2 * infConvConst A 1 / √(1 - 2 * q)) * frechetStdDev P xStar *
            (Real.log n * √((k : ℝ) / n)) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  simpa only [ite_true, max_eq_right (one_le_log_of_three_le hn3)] using
    thm_inf_mom_of_blockCount B hcard le_rfl hP2 hxStar hB2 hΔ hq hk

/-- Specialization of `cor_inf_mom_of_blockCount` at $\zeta = 1$ and $n \ge 3$. -/
theorem cor_inf_mom_of_blockCount_log {M : Type*} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ}
    (B : BlockPartition n k) (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A Δ q : ℝ} (hn3 : 3 ≤ n) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A 1)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k)
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        (2 * infConvConst A 1 / √(1 - 2 * q)) * frechetStdDev P xStar *
          (Real.log n * √((k : ℝ) / n))} := by
  simpa only [ite_true, max_eq_right (one_le_log_of_three_le hn3)] using
    cor_inf_mom_of_blockCount B hcard le_rfl hP2 hxStar hB2 hΔ hq hk xMM hxMM

/-- **Theorem 4**: exponential concentration of the majority tournament
around $x^*$ on any separable $\mathrm{CAT}(0)$ space under `(B2)` for $\zeta \ge 1$ with
$k = \lceil \log(1/\Delta) / (2 q^2) \rceil$ and $\Delta \le e^{-2 q^2}$. -/
theorem thm_inf_mom {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A ζ Δ q : ℝ} (hζ : 1 ≤ ζ) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A ζ)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        momInfConst A ζ q * frechetStdDev P xStar *
            (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
              else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := hk_eq.symm.le
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  exact thm_inf_mom_of_rad_le B hcard hζ hP2 hxStar hB2 hΔ hq hk_ge
    (inf_mom_radius_of_k_le P xStar hB2'.1 hζ hΔ hq
      (ceil_mom_pos_and_le_n B hΔ hq hk_ge).2 one_le_two le_rfl
      (ceil_blockCount_le_two_mul hΔ.1 hΔ_le hq hk_eq))

/-- **Corollary 2**: exponential concentration of any quadratic
geometric-median-of-means estimator $x_{MM}$ around $x^*$ under `(B2)` for $\zeta \ge 1$. -/
theorem cor_inf_mom {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A ζ Δ q : ℝ} (hζ : 1 ≤ ζ) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A ζ)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊)
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        momInfConst A ζ q * frechetStdDev P xStar *
          (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
            else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)))} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := hk_eq.symm.le
  obtain ⟨hk_pos, hn_pos⟩ := ceil_mom_pos_and_le_n B hΔ hq hk_ge
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  have hinf_pos := infConvConst_pos hB2'.1 hB2'.2.1
  have : 0 < 1 - 2 * q := by linarith [hq.2]
  have : 0 ≤ Real.log (1 / Δ) := (Real.log_pos ((one_lt_div hΔ.1).mpr hΔ.2)).le
  have := hq.1; have := frechetStdDev_nonneg P xStar
  have hR_nn : 0 ≤ momInfConst A ζ q * frechetStdDev P xStar *
      (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
        else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) := by
    rw [momInfConst_def]; split_ifs <;> positivity
  exact cor_of_defeats_prob B hk_pos xMM hxMM hR_nn
    (thm_inf_mom B hcard hζ hP2 hxStar hB2 hΔ hΔ_le hq hk_eq)

/-- Specialization of `thm_inf_mom` at $\zeta = 1$ and $n \ge 3$ exposing the explicit
$\log n \cdot \sqrt{\log(1/\Delta) / n}$ rate. -/
theorem thm_inf_mom_log {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A Δ q : ℝ} (hn3 : 3 ≤ n) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A 1)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        momInfConst A 1 q * frechetStdDev P xStar *
            (Real.log n * √(Real.log (1 / Δ) / n)) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  simpa only [ite_true, max_eq_right (one_le_log_of_three_le hn3)] using
    thm_inf_mom B hcard le_rfl hP2 hxStar hB2 hΔ hΔ_le hq hk_eq

/-- Specialization of `cor_inf_mom` at $\zeta = 1$ and $n \ge 3$. -/
theorem cor_inf_mom_log {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A Δ q : ℝ} (hn3 : 3 ≤ n) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A 1)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊)
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        momInfConst A 1 q * frechetStdDev P xStar *
          (Real.log n * √(Real.log (1 / Δ) / n))} := by
  simpa only [ite_true, max_eq_right (one_le_log_of_three_le hn3)] using
    cor_inf_mom B hcard le_rfl hP2 hxStar hB2 hΔ hΔ_le hq hk_eq xMM hxMM

/-- Exact-integer-ceiling specialization of `thm_inf_mom` when
$(k : \mathbb{R}) = (1 / (2 q^2)) \log(1 / \Delta)$, recovering the exact radius $R_{q, \zeta}$
of `\eqref{mmbound2}`. -/
theorem thm_inf_mom_of_eq {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A ζ Δ q : ℝ} (hζ : 1 ≤ ζ) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A ζ)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        momInfConst A ζ q * frechetStdDev P xStar *
            (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
              else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := Nat.ceil_le.mpr hk_eq.ge
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  have hrad := inf_mom_radius_of_k_le P xStar hB2'.1 hζ hΔ hq
    (ceil_mom_pos_and_le_n B hΔ hq hk_ge).2 le_rfl one_le_two (by rw [one_mul]; exact hk_eq.le)
  exact thm_inf_mom_of_rad_le B hcard hζ hP2 hxStar hB2 hΔ hq hk_ge hrad

/-- Exact-integer-ceiling specialization of `cor_inf_mom` when
$(k : \mathbb{R}) = (1 / (2 q^2)) \log(1 / \Delta)$, recovering the exact radius $R_{q, \zeta}$
of `\eqref{mmbound2}`. -/
theorem cor_inf_mom_of_eq {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A ζ Δ q : ℝ} (hζ : 1 ≤ ζ) (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A ζ)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ))
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        momInfConst A ζ q * frechetStdDev P xStar *
          (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
            else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ)))} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := Nat.ceil_le.mpr hk_eq.ge
  obtain ⟨hk_pos, hn_pos⟩ := ceil_mom_pos_and_le_n B hΔ hq hk_ge
  have hB2' := hasCurvatureEntropy_iff.mp hB2
  have hinf_pos := infConvConst_pos hB2'.1 hB2'.2.1
  have : 0 < 1 - 2 * q := by linarith [hq.2]
  have : 0 ≤ Real.log (1 / Δ) := (Real.log_pos ((one_lt_div hΔ.1).mpr hΔ.2)).le
  have := hq.1; have := frechetStdDev_nonneg P xStar
  have hR_nn : 0 ≤ momInfConst A ζ q * frechetStdDev P xStar *
      (if ζ = 1 then max 1 (Real.log n) * √(Real.log (1 / Δ) / n)
        else (Real.log (1 / Δ) / n) ^ (1 / (2 * ζ))) := by
    rw [momInfConst_def]; split_ifs <;> positivity
  exact cor_of_defeats_prob B hk_pos xMM hxMM hR_nn
    (thm_inf_mom_of_eq B hcard hζ hP2 hxStar hB2 hΔ hq hk_eq)

/-- Latent condition remark (`Med-Mean-arXiv.tex:946-948`): for $q > 0$ and $\Delta \in (0, 1)$,
$\lceil \log(1 / \Delta) / (2 q^2) \rceil \le n$ if and only if $e^{-2 q^2 n} \le \Delta$. -/
theorem blockCount_le_n_iff_exp_le (n : ℕ) {q Δ : ℝ} (hq : 0 < q) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ n ↔ Real.exp (-2 * q ^ 2 * n) ≤ Δ := by
  have hq2 : 0 < 2 * q ^ 2 := mul_pos two_pos (sq_pos_of_pos hq)
  rw [Nat.ceil_le, one_div_mul_eq_div, div_le_iff₀' hq2,
    show Real.log (1 / Δ) = -Real.log Δ by rw [one_div, Real.log_inv], neg_le,
    show -(2 * q ^ 2 * (n : ℝ)) = -2 * q ^ 2 * (n : ℝ) by ring]
  calc -2 * q ^ 2 * (n : ℝ) ≤ Real.log Δ
      ↔ Real.exp (-2 * q ^ 2 * n) ≤ Real.exp (Real.log Δ) := Real.exp_le_exp.symm
    _ ↔ Real.exp (-2 * q ^ 2 * n) ≤ Δ := by rw [Real.exp_log hΔ.1]

/-- Intended-domain joint non-vacuity witness for `thm_fin_mom`, `cor_fin_mom`, `thm_inf_mom`, and
`cor_inf_mom`: on $\mathbb{R}$ with Rademacher measure $P = \frac{1}{2}(\delta_{-1} + \delta_1)$,
$x^* = 0$, $\sigma_X = 1$, $n = 100$, $k = 10$, $q = 1/4$, $\Delta = e^{-5/4}$, and the
canonical uniform partition `canonicalBlockPartition 10 10`, all standing hypotheses and
measurable `xMM` existence hold jointly with a nontrivial concentration bound. -/
theorem geometricMoM_joint_nonvacuity :
    let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let B : BlockPartition 100 10 := canonicalBlockPartition 10 10
    let q : ℝ := 1 / 4
    let Δ : ℝ := Real.exp (-(5 / 4 : ℝ))
    let xStar : ℝ := 0
    IsProbabilityMeasure P ∧
      HasFiniteDistanceMoment 2 P ∧
      IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar ∧
      frechetStdDev P xStar = 1 ∧
      HasMetricBallEntropy xStar 4 1 ∧
      HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 4 1 ∧
      HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1
        (1 / ProbabilityTheory.sudakovConst ^ 2) 1 ∧
      Δ ∈ Set.Ioo (0 : ℝ) 1 ∧
      Δ ≤ Real.exp (-2 * q ^ 2) ∧
      q ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      10 = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ∧
      (∀ j : Fin 10, (100 : ℝ) / 10 ≤ ((B.blocks j).card : ℝ)) ∧
      1 - Δ ≤ (Measure.pi fun _ : Fin 100 ↦ P).real
        {X : Fin 100 → ℝ |
          dist (Classical.choose (exists_isGeometricMoM_of_properSpace B (by norm_num : 0 < 10) X))
              xStar ≤
            momFinConst 4 1 q * frechetStdDev P xStar * √(Real.log (1 / Δ) / 100)} ∧
      1 - Δ ≤ (Measure.pi fun _ : Fin 100 ↦ P).real
        {X : Fin 100 → ℝ |
          dist (Classical.choose (exists_isGeometricMoM_of_properSpace B (by norm_num : 0 < 10) X))
              xStar ≤
            momInfConst (1 / ProbabilityTheory.sudakovConst ^ 2) 1 q *
              frechetStdDev P xStar * (Real.log 100 * √(Real.log (1 / Δ) / 100))} := by
  classical
  dsimp only
  let P : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let B : BlockPartition 100 10 := canonicalBlockPartition 10 10
  let q : ℝ := 1 / 4
  let Δ : ℝ := Real.exp (-(5 / 4 : ℝ))
  let xStar : ℝ := 0
  have hint_id : ∫ y : ℝ, y ∂P = 0 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
  have hint_sq : ∫ y : ℝ, dist xStar y ^ 2 ∂P = 1 := by
    rw [TauCeti.Probability.integral_rademacherMeasure]
    simp [xStar, Real.dist_eq]; norm_num
  have hP2 : HasFiniteDistanceMoment 2 P :=
    hasFiniteDistanceMoment_two_iff.mpr ⟨0, TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar := by
    simpa only [xStar, hint_id] using hilb_isGeneralFrechetMean_bochnerMean hP2
  have hσ : frechetStdDev P xStar = 1 := by
    rw [frechetStdDev_def, frechetVariance_def, hint_sq, Real.sqrt_one]
  have hB1' : HasMetricBallEntropy xStar 4 1 := by
    rw [hasMetricBallEntropy_iff]
    refine ⟨by norm_num, one_pos, fun r τ hτ hτr ↦ ?_⟩
    have hr0 : 0 ≤ r := hτ.le.trans hτr
    have hsub : Metric.closedBall xStar r ⊆
        Metric.closedBall xStar (Real.toNNReal r : ℝ) := by
      simp [Real.coe_toNNReal r hr0]
    have hfin := TauCeti.coveringNumber_le_of_subset_closedBall (E := ℝ)
      (A := Metric.closedBall xStar r) (x := xStar) (r := Real.toNNReal r)
      (ε := Real.toNNReal τ) (Real.toNNReal_pos.mpr hτ).ne' hsub
    rw [Module.finrank_self ℝ, pow_one] at hfin
    have hcov_lt_top : Metric.coveringNumber (Real.toNNReal τ)
        (Metric.closedBall xStar r) ≠ ⊤ := fun htop ↦ by
      rw [htop] at hfin
      have htop_eq : ((⊤ : ℕ∞) : ℝ≥0∞) = ⊤ := rfl
      rw [htop_eq, top_le_iff] at hfin
      exact (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,
        ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top)
          (ENNReal.coe_ne_zero.mpr (Real.toNNReal_pos.mpr hτ).ne')⟩) hfin
    obtain ⟨hne, hnat⟩ := enat_ne_top_and_toNat_le_of_le
      (Metric.externalCoveringNumber_le_coveringNumber (Real.toNNReal τ)
        (Metric.closedBall xStar r))
      hcov_lt_top
    have hcov_le : ((Metric.coveringNumber (Real.toNNReal τ)
        (Metric.closedBall xStar r)).toNat : ℝ) ≤ 1 + 2 * r / τ := by
      have hrhs : (1 + 2 * (r.toNNReal : ℝ≥0∞) / (τ.toNNReal : ℝ≥0∞)) =
          ENNReal.ofReal (1 + 2 * r / τ) := by
        have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal 1 := by norm_num
        have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
          Real.coe_toNNReal r hr0, Real.coe_toNNReal τ hτ.le,
          h1, h2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_div_of_pos hτ,
          ← ENNReal.ofReal_add zero_le_one (by positivity)]
      have hcoe : ENNReal.ofReal (((Metric.coveringNumber (Real.toNNReal τ)
          (Metric.closedBall xStar r)).toNat : ℝ)) ≤ ENNReal.ofReal (1 + 2 * r / τ) := by
        rw [ENNReal.ofReal_natCast, ← hrhs]
        calc (((Metric.coveringNumber (Real.toNNReal τ)
              (Metric.closedBall xStar r)).toNat : ℕ∞) : ℝ≥0∞)
            = ↑(Metric.coveringNumber (Real.toNNReal τ) (Metric.closedBall xStar r)) := by
              rw [ENat.natCast_toNat hcov_lt_top]
          _ ≤ 1 + 2 * (r.toNNReal : ℝ≥0∞) / (τ.toNNReal : ℝ≥0∞) := hfin
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcoe
    have h1r : 1 ≤ r / τ := (one_le_div hτ).mpr hτr
    exact ⟨hne, hnat.trans (hcov_le.trans (by
      rw [Real.rpow_one, mul_div_assoc, mul_div_assoc]; linarith))⟩
  have hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 4 1 :=
    prop_npc_cover_dist_sq hP2 hxStar hB1'
  have hB2 : HasCurvatureEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1
      (1 / ProbabilityTheory.sudakovConst ^ 2) 1 := by
    simpa only [xStar, hint_id] using prop_hilb_cover_empirical hP2
  have hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2) :=
    Real.exp_le_exp.mpr (by dsimp only [q]; norm_num)
  have hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
  have hk_eq : 10 = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ := by
    have hval : (1 / (2 * q ^ 2)) * Real.log (1 / Δ) = (10 : ℝ) := by
      dsimp only [q, Δ]
      rw [one_div (Real.exp _), Real.log_inv, Real.log_exp]; norm_num
    rw [hval]; norm_num
  have hcard : ∀ j : Fin 10, (100 : ℝ) / 10 ≤ ((B.blocks j).card : ℝ) :=
    uniform_card_ge_div (by norm_num) (isUniformBlockPartition_canonicalBlockPartition 10 10)
  let xMM : (Fin 100 → ℝ) → ℝ := fun X ↦
    Classical.choose (exists_isGeometricMoM_of_properSpace B (by norm_num : 0 < 10) X)
  have hxMM : ∀ X : Fin 100 → ℝ, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X) := fun X ↦
    Classical.choose_spec (exists_isGeometricMoM_of_properSpace B (by norm_num : 0 < 10) X)
  exact ⟨inferInstance, hP2, hxStar, hσ, hB1', hB1, hB2, hΔ, hΔ_le, hq, hk_eq, hcard,
    cor_fin_mom B hcard hP2 hxStar hB1 hΔ hΔ_le hq hk_eq xMM hxMM,
    cor_inf_mom_log B hcard (by norm_num) hP2 hxStar hB2 hΔ hΔ_le hq hk_eq xMM hxMM⟩

end InfiniteDimMoM

end Papers.arxiv_2211_17155

end
