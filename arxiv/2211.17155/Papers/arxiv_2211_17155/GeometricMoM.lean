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
public import TauCeti.Topology.MetricSpace.CATZero

import Papers.arxiv_2211_17155.Considerations
import Papers.arxiv_2211_17155.EmpiricalMeans

/-!
# Finite-Dimensional Exponential Concentration for Quadratic Geometric-Median-of-Means

This module formalizes the concentration constants, deterministic tournament-to-estimator bridge,
and finite-dimensional exponential concentration theorems for the quadratic
geometric-median-of-means estimator (`IsGeometricMoM` with $\eta = d^2$) from Section 5.1 of
Ho Yun and Byeong U. Park, *Exponential concentration for geometric-median-of-means in non-positive
curvature spaces* (`arXiv:2211.17155`), under standard Lean axioms.

## Main declarations

- `momFinConst`, `momInfConst`: constants $C_q$ and $c_{q, \zeta}$ from `\eqref{mmbound}` and
  `\eqref{mmbound2}`.
- `dist_le_of_defeats_and_not_defeats`: deterministic implication from majority defeat outside a
  radius $R$ to $d(x_{MM}, x^*) \le R$.
- `thm_fin_mom_of_blockCount`, `cor_fin_mom_of_blockCount`, `thm_fin_mom_of_uniform`,
  `cor_fin_mom_of_uniform`, `thm_fin_mom`, `cor_fin_mom`, `thm_fin_mom_of_eq`, `cor_fin_mom_of_eq`:
  finite-dimensional quadratic geometric-MoM exponential concentration under `(B1)`.

## Source correspondence

In `Med-Mean-arXiv.tex`, Section 5.1 and Appendix A.2:
- Theorem 3: `thm_fin_mom_of_blockCount`, `thm_fin_mom_of_uniform`,
  `thm_fin_mom`, `thm_fin_mom_of_eq`.
- Corollary 1: `cor_fin_mom_of_blockCount`, `cor_fin_mom_of_uniform`,
  `cor_fin_mom`, `cor_fin_mom_of_eq`.

## Formalization Notes

Because $k = \lceil \log(1 / \Delta) / (2 q^2) \rceil$ is an integer ceiling, the bound
$k \le 2 \cdot \log(1 / \Delta) / (2 q^2)$ requires $\Delta \le e^{-2 q^2}$ (without which literal
Theorem 3 and Corollary 1 fail, see `not_thm_fin_mom_without_delta_upper` in
`Counterexamples.lean`); using the sharper `16`-factor per-block peeling event
(`thm_fin_conv_event_half`), `thm_fin_mom` and `cor_fin_mom` recover the exact constant
`momFinConst` ($C_q$) without any extra $\sqrt{2}$ factor (`thm_fin_mom_of_eq` and
`cor_fin_mom_of_eq` also cover exact divisibility $(k : \mathbb{R}) = \log(1/\Delta)/(2 q^2)$).
-/

public section

namespace Papers.arxiv_2211_17155

open Filter MeasureTheory Metric ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

/-! ### Concentration Constants and Shared CAT(0) Tournament Helpers -/

section MomHelpers

/-- Finite-dimensional geometric-MoM concentration constant
$C_q = \frac{32 \sqrt{2}}{q} \left(24 \sqrt{A D} + \frac{2}{\sqrt{1 - 2q}}\right)$ from
`\eqref{mmbound}`. -/
noncomputable def momFinConst (A D q : ℝ) : ℝ :=
  32 * √2 / q * (24 * √(A * D) + 2 / √(1 - 2 * q))

/-- Definitional expansion of `momFinConst`. -/
theorem momFinConst_def (A D q : ℝ) :
    momFinConst A D q = 32 * √2 / q * (24 * √(A * D) + 2 / √(1 - 2 * q)) := by rfl

/-- Infinite-dimensional geometric-MoM concentration constant
$c_{q, \zeta} = \frac{2 C_{A, \zeta}}{q \sqrt{1 - 2q}}$ from `\eqref{mmbound2}`. -/
noncomputable def momInfConst (A ζ q : ℝ) : ℝ :=
  2 * infConvConst A ζ / (q * √(1 - 2 * q))

/-- Definitional expansion of `momInfConst`. -/
theorem momInfConst_def (A ζ q : ℝ) :
    momInfConst A ζ q = 2 * infConvConst A ζ / (q * √(1 - 2 * q)) := by rfl

/-- Deterministic implication from majority defeat outside a radius `R` to `dist xMM xStar ≤ R`. -/
theorem dist_le_of_defeats_and_not_defeats {M : Type*} [PseudoMetricSpace M] {n k : ℕ}
    {B : BlockPartition n k} {X : Fin n → M} {η : M → M → ℝ} {xStar xMM : M} {R : ℝ}
    (hR : 0 ≤ R)
    (hwin : ∀ x : M, R < dist x xStar → Defeats B X η xStar x ∧ ¬ Defeats B X η x xStar)
    (hbdd : Bornology.IsBounded (defeatingRegion B X η 1 xStar))
    (hxMM : IsGeometricMoM B X η xMM) :
    dist xMM xStar ≤ R := by
  by_contra hlt
  push Not at hlt
  obtain ⟨hdef, _⟩ := hwin xMM hlt
  have hstar_in : xStar ∈ defeatingRegion B X η 1 xMM := by
    rw [mem_defeatingRegion, ← defeats_def]; exact hdef
  have hrmm_gt : R < defeatingRadius B X η 1 xMM :=
    hlt.trans_le (dist_le_defeatingRadius_of_mem_defeatingRegion B X η 1
      (isGeometricMoM_iff.mp hxMM).1 hstar_in)
  have hrstar_le : defeatingRadius B X η 1 xStar ≤ R := by
    refine (defeatingRadius_le_iff_of_isBounded B X η 1 xStar hbdd hR).mpr fun a ha ↦ ?_
    by_contra hadist
    push Not at hadist
    rw [dist_comm] at hadist
    rw [mem_defeatingRegion, ← defeats_def] at ha
    exact (hwin a hadist).2 ha
  have hmin := (isGeometricMoM_iff.mp hxMM).2 xStar hbdd
  linarith

private lemma empiricalFrechetObjective_lt_of_excess_le_catZero {M : Type*} [MetricSpace M]
    [TauCeti.IsCATZeroSpace M] {m : ℕ} [NeZero m] (Y : Fin m → M)
    {xStar : M} {ε : ℝ} (_hε : 0 ≤ ε)
    (hbound : ∀ x : M,
      empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar -
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) x ≤ ε ^ 2)
    {x : M} (hx : 2 * ε < dist x xStar) :
    empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar <
      empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) x := by
  let γ : M := TauCeti.catZeroGeodesic xStar x (1 / 2)
  have hcn_sum : ∑ i : Fin m, dist γ (Y i) ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin m, dist xStar (Y i) ^ 2 +
        (1 / 2 : ℝ) * ∑ i : Fin m, dist x (Y i) ^ 2 -
        (m : ℝ) * (dist xStar x ^ 2 / 4) := by
    have hpt : ∀ i : Fin m, dist γ (Y i) ^ 2 ≤
        (1 / 2 : ℝ) * dist xStar (Y i) ^ 2 + (1 / 2 : ℝ) * dist x (Y i) ^ 2 -
          dist xStar x ^ 2 / 4 := fun i ↦ by
      have h := catZero_cn_inequality_catZeroGeodesic xStar x (Y i)
        (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      linarith
    calc ∑ i : Fin m, dist γ (Y i) ^ 2
        ≤ ∑ i : Fin m,
            ((1 / 2 : ℝ) * dist xStar (Y i) ^ 2 + (1 / 2 : ℝ) * dist x (Y i) ^ 2 -
              dist xStar x ^ 2 / 4) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (1 / 2 : ℝ) * ∑ i : Fin m, dist xStar (Y i) ^ 2 +
            (1 / 2 : ℝ) * ∑ i : Fin m, dist x (Y i) ^ 2 -
            (m : ℝ) * (dist xStar x ^ 2 / 4) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hcn_obj : empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) γ ≤
      (1 / 2 : ℝ) * empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar +
        (1 / 2 : ℝ) * empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) x -
        dist xStar x ^ 2 / 4 := by
    simp only [empiricalFrechetObjective_apply, empiricalExpectation_def, Fintype.card_fin]
    have hmul := mul_le_mul_of_nonneg_left hcn_sum (inv_nonneg.mpr hm_pos.le)
    refine hmul.trans_eq ?_
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
  have hgap : empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar -
      empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) γ ≤ ε ^ 2 := hbound γ
  have hsq_gt : 4 * ε ^ 2 < dist xStar x ^ 2 := by
    rw [dist_comm]
    nlinarith [sq_nonneg (dist x xStar - 2 * ε)]
  linarith

private lemma majority_defeats_of_block_event {M : Type*} [MetricSpace M]
    {n k : ℕ} (B : BlockPartition n k) {X : Fin n → M} {xStar : M} {R : ℝ}
    (E : ∀ j : Fin k, Set (Fin (B.blocks j).card → M))
    (hE_win : ∀ (j : Fin k) (Y : Fin (B.blocks j).card → M), Y ∈ E j →
      ∀ x : M, R < dist x xStar →
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar <
          empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) x)
    (hmaj : (k : ℝ) / 2 < ((@Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
      (Classical.decPred _) Finset.univ).card : ℝ))
    {x : M} (hx : R < dist x xStar) :
    Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
      ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar := by
  classical
  let S : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦ blockSample B j X ∈ E j
  have hcard_eq : (@Finset.filter (Fin k) (fun j ↦ blockSample B j X ∈ E j)
      (Classical.decPred _) Finset.univ).card = S.card := by
    congr 1
  rw [hcard_eq] at hmaj
  have hSk : k < 2 * S.card := by
    rw [div_lt_iff₀ zero_lt_two] at hmaj
    have : (k : ℝ) < (2 * S.card : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have hlt_S : ∀ j ∈ S,
      blockObjective B X (fun u v ↦ dist u v ^ 2) j xStar <
        blockObjective B X (fun u v ↦ dist u v ^ 2) j x := fun j hj ↦ by
    rw [blockObjective_eq_empiricalFrechetObjective_blockSample,
      blockObjective_eq_empiricalFrechetObjective_blockSample]
    exact hE_win j (blockSample B j X) (Finset.mem_filter.mp hj).2 x hx
  refine ⟨?_, ?_⟩
  · rw [defeats_iff_nat]
    refine lt_of_lt_of_le hSk (Nat.mul_le_mul_left 2 (Finset.card_le_card fun j hj ↦ ?_))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (hlt_S j hj).le⟩
  · rw [defeats_iff_nat, not_lt]
    let T : Finset (Fin k) := Finset.univ.filter fun j : Fin k ↦
      blockObjective B X (fun u v ↦ dist u v ^ 2) j x ≤
        blockObjective B X (fun u v ↦ dist u v ^ 2) j xStar
    have hdisj : Disjoint S T := by
      rw [Finset.disjoint_left]
      intro j hjS hjT
      exact absurd ((Finset.mem_filter.mp hjT).2.trans_lt (hlt_S j hjS)) (lt_irrefl _)
    have hsum : S.card + T.card ≤ k := by
      calc S.card + T.card = (S ∪ T).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = k := Fintype.card_fin k
    change 2 * T.card ≤ k
    omega

/-- Bound $1 / |\mathcal{B}_j| \le k / n$ when each block has cardinality at least $n / k$. -/
theorem block_card_inv_le {n k : ℕ} (B : BlockPartition n k) (j : Fin k)
    (hcard : (n : ℝ) / k ≤ ((B.blocks j).card : ℝ)) :
    1 / ((B.blocks j).card : ℝ) ≤ (k : ℝ) / n := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd j.isLt (Nat.not_lt_zero _)
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (hk.trans_le B.le_n)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    calc 1 / ((B.blocks j).card : ℝ) ≤ 1 / ((n : ℝ) / k) :=
          one_div_le_one_div_of_le (div_pos hn_pos hk_pos) hcard
      _ = (k : ℝ) / n := by rw [one_div_div]

/-- Ceiling upper bound $k \le 2 \cdot \log(1 / \Delta) / (2 q^2)$ when
$k = \lceil \log(1 / \Delta) / (2 q^2) \rceil$ and $\Delta \le e^{-2 q^2}$. -/
theorem ceil_blockCount_le_two_mul {Δ q : ℝ} {k : ℕ}
    (hΔ_pos : 0 < Δ) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2)) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    (k : ℝ) ≤ 2 * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ)) := by
  have hq2_pos : 0 < 2 * q ^ 2 := mul_pos two_pos (sq_pos_of_pos hq.1)
  have hlog_ge : 2 * q ^ 2 ≤ Real.log (1 / Δ) := by
    have hinv : Real.exp (2 * q ^ 2) ≤ 1 / Δ := by
      have hneg : Δ ≤ (Real.exp (2 * q ^ 2))⁻¹ := by
        simpa only [show (-2 * q ^ 2 : ℝ) = -(2 * q ^ 2) by ring, Real.exp_neg] using hΔ_le
      calc Real.exp (2 * q ^ 2) = (Real.exp (2 * q ^ 2))⁻¹⁻¹ := (inv_inv _).symm
        _ ≤ Δ⁻¹ := inv_anti₀ hΔ_pos hneg
        _ = 1 / Δ := (one_div Δ).symm
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hinv
  have hx_ge1 : 1 ≤ (1 / (2 * q ^ 2)) * Real.log (1 / Δ) := by
    calc (1 : ℝ) = (1 / (2 * q ^ 2)) * (2 * q ^ 2) := (one_div_mul_cancel hq2_pos.ne').symm
      _ ≤ (1 / (2 * q ^ 2)) * Real.log (1 / Δ) :=
          mul_le_mul_of_nonneg_left hlog_ge (one_div_nonneg.mpr hq2_pos.le)
  have hceil_lt := Nat.ceil_lt_add_one (zero_le_one.trans hx_ge1)
  rw [← hk_eq] at hceil_lt
  linarith

/-- Package of `(A1)`, `(A2)`, measurability, and continuity for $\eta = d^2$ on a $\mathrm{CAT}(0)$
space. -/
theorem dist_sq_catZero_setup {M : Type*} [MetricSpace M] [TauCeti.IsCATZeroSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar) :
    HasQuadrupleInequality (fun u v : M ↦ dist u v ^ 2) dist ∧
      HasVarianceInequality P (fun u v ↦ dist u v ^ 2) dist xStar 1 1 ∧
      (∀ x : M, Measurable fun y ↦ dist x y ^ 2) :=
  ⟨catZero_hasQuadrupleInequality_dist_sq, catZero_hasVarianceInequality_dist_sq hxStar,
    fun _ ↦ (continuous_const.dist continuous_id).measurable.pow_const 2⟩

/-- Hoeffding majority aggregation of per-block `CAT(0)` tournament separation events. -/
theorem block_hoeffding_catZero_majority {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k) {Δ q : ℝ}
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) {xStar : M} {R : ℝ}
    (hblock : ∀ j : Fin k, ∃ E_j : Set (Fin (B.blocks j).card → M),
      MeasurableSet E_j ∧ 1 / 2 + q ≤ (Measure.pi fun _ : Fin (B.blocks j).card ↦ P).real E_j ∧
      ∀ Y ∈ E_j, ∀ x : M, R < dist x xStar →
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar <
          empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) x) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, R < dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  choose E hEm hEp hE_win using hblock
  obtain ⟨_, _, _, hGp⟩ := block_hoeffding_delta P B hΔ hq hk E hEm hEp
  exact hGp.trans (measureReal_mono fun X hX x hx ↦
    majority_defeats_of_block_event B E hE_win hX hx)

/-- Bridge from majority quadratic tournament probability to `IsGeometricMoM` concentration. -/
theorem cor_of_defeats_prob {M : Type*} [MetricSpace M]
    [MeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P]
    {n k : ℕ} (B : BlockPartition n k) (hk : 0 < k) {xStar : M} (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X))
    {R p : ℝ} (hR : 0 ≤ R)
    (hprob : p ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, R < dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar}) :
    p ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤ R} :=
  hprob.trans (measureReal_mono fun X hX ↦ dist_le_of_defeats_and_not_defeats hR hX
    (isBounded_defeatingRegion_dist_sq B X hk 1 xStar) (hxMM X))

/-- Positivity bounds for the block-count `k ≥ ⌈log(1 / Δ) / (2 q^2)⌉`. -/
theorem ceil_mom_pos_and_le_n {n k : ℕ} (B : BlockPartition n k) {Δ q : ℝ}
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) : 0 < k ∧ 0 < n := by
  have hlog : 0 < Real.log (1 / Δ) := Real.log_pos ((one_lt_div hΔ.1).mpr hΔ.2)
  have hq2 : 0 < 2 * q ^ 2 := mul_pos two_pos (sq_pos_of_pos hq.1)
  have hk_pos : 0 < k := lt_of_lt_of_le (Nat.ceil_pos.mpr (mul_pos (one_div_pos.mpr hq2) hlog)) hk
  exact ⟨hk_pos, hk_pos.trans_le B.le_n⟩

/-- Uniform partition block-cardinality lower bound `(n : ℝ) / k ≤ (B.blocks j).card`. -/
theorem uniform_card_ge_div {n k m : ℕ} {B : BlockPartition n k} (hk : 0 < k)
    (hB : IsUniformBlockPartition B m) (j : Fin k) :
    (n : ℝ) / k ≤ ((B.blocks j).card : ℝ) := by
  rw [(isUniformBlockPartition_iff.mp hB).1 j, ← hB.mul_eq, Nat.cast_mul,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hk.ne')]

end MomHelpers

/-! ### Finite-Dimensional Quadratic Geometric-Median-of-Means Concentration (`thm_fin_mom`,
`cor_fin_mom`) -/

section FiniteDimMoM

private lemma delta0_mem_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (1 - 2 * q) / 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨by linarith [hq.2], by linarith [hq.1]⟩

private lemma sqrt_two_div_delta0 {q : ℝ} :
    √(2 / ((1 - 2 * q) / 2)) = 2 / √(1 - 2 * q) := by
  rw [div_div_eq_mul_div, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
    Real.sqrt_sq zero_le_two]

private lemma thm_fin_mom_of_rad_le {M : Type*} [MetricSpace M]
    [TopologicalSpace.SeparableSpace M] [TauCeti.IsCATZeroSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] {P : Measure M} [IsProbabilityMeasure P] {n k : ℕ}
    (B : BlockPartition n k) (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A D Δ q R : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k)
    (hR : 32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n) ≤ R) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, R < dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  have hB1' := hasWeakVCEntropy_iff.mp hB1
  obtain ⟨hA1, hA2, hm⟩ := dist_sq_catZero_setup hxStar
  have hΔ₀ := delta0_mem_Ioo hq
  let ε : ℝ := 16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) *
    (frechetStdDev P xStar * √((k : ℝ) / n))
  have hε_nn : 0 ≤ ε := by
    have := hB1'.1; have := hB1'.2.1; have := hΔ₀.1
    have := frechetStdDev_nonneg P xStar; positivity
  have hmaj : 1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M, 2 * ε < dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
    refine block_hoeffding_catZero_majority B hΔ hq hk fun j ↦ ?_
    have : NeZero (B.blocks j).card := ⟨(B.card_pos j).ne'⟩
    obtain ⟨E_j, hEm, hEp, hEb⟩ := thm_fin_conv_event_half hP2 hA1 hA2 le_rfl hxStar hB1 hm
      (B.blocks j).card hΔ₀
    refine ⟨E_j, hEm, (by linarith : 1 / 2 + q ≤ 1 - (1 - 2 * q) / 2).trans hEp, fun Y hY x hx ↦ ?_⟩
    have hinv_m : 1 / √((B.blocks j).card : ℝ) ≤ √((k : ℝ) / n) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]
      exact Real.sqrt_le_sqrt (block_card_inv_le B j (hcard j))
    have hεj_le : 16 * (24 * √(A * D) + √(2 / ((1 - 2 * q) / 2))) *
        (frechetStdDev P xStar / √((B.blocks j).card : ℝ)) ≤ ε := by
      rw [sqrt_two_div_delta0, div_eq_mul_inv (frechetStdDev P xStar), ← one_div]
      have hfac_nn : 0 ≤ 16 * (24 * √(A * D) + 2 / √(1 - 2 * q)) := by
        have := hB1'.1; have := hB1'.2.1; have := hΔ₀.1; positivity
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinv_m (frechetStdDev_nonneg P xStar)) hfac_nn
    have hbound : ∀ z : M, empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) xStar -
        empiricalFrechetObjective Y (fun u v ↦ dist u v ^ 2) z ≤ ε ^ 2 := fun z ↦ by
      have hz := (hEb Y hY).1 z
      rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.one_rpow, one_mul,
        show (2 : ℝ) / 1 = 2 by norm_num, Real.rpow_two] at hz
      have hnn : 0 ≤ 16 * (24 * √(A * D) + √(2 / ((1 - 2 * q) / 2))) *
          (frechetStdDev P xStar / √((B.blocks j).card : ℝ)) := by
        have := hB1'.1; have := hB1'.2.1; have := hΔ₀.1
        have := frechetStdDev_nonneg P xStar; positivity
      exact hz.trans (pow_le_pow_left₀ hnn hεj_le 2)
    exact empiricalFrechetObjective_lt_of_excess_le_catZero Y hε_nn hbound hx
  have h2ε : 2 * ε = 32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar *
      √((k : ℝ) / n) := by dsimp only [ε]; ring
  exact hmaj.trans (measureReal_mono fun X hX x hx ↦ hX x (h2ε ▸ hR.trans_lt hx))

private lemma fin_mom_radius_of_k_le {M : Type*} [MeasurableSpace M] [PseudoMetricSpace M]
    (P : Measure M) (xStar : M) {A D Δ q : ℝ} {n k : ℕ}
    (_hA : 0 < A) (_hD : 0 < D) (_hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hn : 0 < n) {c : ℝ} (hc : 0 < c) (hc_le : c ≤ 2)
    (hk_le : (k : ℝ) ≤ c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) :
    32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n) ≤
      momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_pos : 0 < q := hq.1
  have h2_ne : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hdiv_le : (k : ℝ) / n ≤ c / (2 * q ^ 2) * (Real.log (1 / Δ) / n) := by
    calc (k : ℝ) / n ≤ (c * ((1 / (2 * q ^ 2)) * Real.log (1 / Δ))) / n :=
          div_le_div_of_nonneg_right hk_le hn_pos.le
      _ = c / (2 * q ^ 2) * (Real.log (1 / Δ) / n) := by ring
  have hsqrt_le : √((k : ℝ) / n) ≤ (1 / q) * √(Real.log (1 / Δ) / n) := by
    refine (Real.sqrt_le_sqrt hdiv_le).trans ?_
    rw [Real.sqrt_mul (by positivity), Real.sqrt_div hc.le, Real.sqrt_mul zero_le_two,
      Real.sqrt_sq hq_pos.le]
    have hsqc : √c / (√2 * q) ≤ 1 / q := by
      calc √c / (√2 * q) ≤ √2 / (√2 * q) :=
            div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hc_le) (by positivity)
        _ = 1 / q := by field_simp [h2_ne, hq_pos.ne']
    exact mul_le_mul_of_nonneg_right hsqc (Real.sqrt_nonneg _)
  have hfac_nn : 0 ≤ 32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) := by
    have := hq.2; positivity
  have h12 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have hbase : 32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * √((k : ℝ) / n) ≤
      momFinConst A D q * √(Real.log (1 / Δ) / n) := by
    refine (mul_le_mul_of_nonneg_left hsqrt_le hfac_nn).trans ?_
    rw [momFinConst_def]
    calc 32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * ((1 / q) * √(Real.log (1 / Δ) / n))
        = (32 * 1 / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) * √(Real.log (1 / Δ) / n) := by ring
      _ ≤ (32 * √2 / q * (24 * √(A * D) + 2 / √(1 - 2 * q))) * √(Real.log (1 / Δ) / n) := by
          gcongr
  calc 32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n)
      = 32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * √((k : ℝ) / n) *
          frechetStdDev P xStar := by ring
    _ ≤ momFinConst A D q * √(Real.log (1 / Δ) / n) * frechetStdDev P xStar :=
        mul_le_mul_of_nonneg_right hbase (frechetStdDev_nonneg P xStar)
    _ = momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n) := by ring

/-- **Theorem 3 (`\label{thm_fin_mom}`, general block-count form)**: exponential concentration of
the majority tournament around $x^*$ on any separable $\mathrm{CAT}(0)$ space under `(B1)` with
radius $32 (24\sqrt{AD} + 2/\sqrt{1-2q})\sigma_X \sqrt{k/n}$, whenever each block has size at least
$n/k$ and $k \ge \lceil \log(1/\Delta) / (2 q^2) \rceil$. -/
theorem thm_fin_mom_of_blockCount {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} :=
  thm_fin_mom_of_rad_le B hcard hP2 hxStar hB1 hΔ hq hk le_rfl

/-- **Corollary 1 (`\label{cor_fin_mom}`, general block-count form)**: exponential concentration of
any quadratic geometric-median-of-means estimator $x_{MM}$ around $x^*$ with radius
$32 (24\sqrt{AD} + 2/\sqrt{1-2q})\sigma_X \sqrt{k/n}$. -/
theorem cor_fin_mom_of_blockCount {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k)
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n)} := by
  have hB1' := hasWeakVCEntropy_iff.mp hB1
  have := hB1'.1; have := hB1'.2.1; have := hq.2; have := frechetStdDev_nonneg P xStar
  exact cor_of_defeats_prob B (ceil_mom_pos_and_le_n B hΔ hq hk).1 xMM hxMM (by positivity)
    (thm_fin_mom_of_blockCount B hcard hP2 hxStar hB1 hΔ hq hk)

/-- Uniform-partition specialization of `thm_fin_mom_of_blockCount` (`IsUniformBlockPartition B m`).
-/
theorem thm_fin_mom_of_uniform {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k m : ℕ} (B : BlockPartition n k)
    (hB : IsUniformBlockPartition B m) {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} :=
  thm_fin_mom_of_blockCount B
    (uniform_card_ge_div (ceil_mom_pos_and_le_n B hΔ hq hk).1 hB) hP2 hxStar hB1 hΔ hq hk

/-- Uniform-partition specialization of `cor_fin_mom_of_blockCount` (`IsUniformBlockPartition B m`).
-/
theorem cor_fin_mom_of_uniform {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k m : ℕ} (B : BlockPartition n k)
    (hB : IsUniformBlockPartition B m) {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k)
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        32 * (24 * √(A * D) + 2 / √(1 - 2 * q)) * frechetStdDev P xStar * √((k : ℝ) / n)} :=
  cor_fin_mom_of_blockCount B
    (uniform_card_ge_div (ceil_mom_pos_and_le_n B hΔ hq hk).1 hB) hP2 hxStar hB1 hΔ hq hk xMM hxMM

/-- **Theorem 3**: exponential concentration of the majority tournament
around $x^*$ on any separable $\mathrm{CAT}(0)$ space under `(B1)` with
$k = \lceil \log(1/\Delta) / (2 q^2) \rceil$ and $\Delta \le e^{-2 q^2}$, giving exact radius
$C_q \sigma_X \sqrt{\log(1/\Delta) / n}$ (`momFinConst`). -/
theorem thm_fin_mom {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n) <
          dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := hk_eq.symm.le
  have hB1' := hasWeakVCEntropy_iff.mp hB1
  exact thm_fin_mom_of_rad_le B hcard hP2 hxStar hB1 hΔ hq hk_ge
    (fin_mom_radius_of_k_le P xStar hB1'.1 hB1'.2.1 hΔ hq
      (ceil_mom_pos_and_le_n B hΔ hq hk_ge).2 zero_lt_two le_rfl
      (ceil_blockCount_le_two_mul hΔ.1 hΔ_le hq hk_eq))

/-- **Corollary 1**: exponential concentration of any quadratic
geometric-median-of-means estimator $x_{MM}$ around $x^*$ with exact radius
$C_q \sigma_X \sqrt{\log(1/\Delta) / n}$. -/
theorem cor_fin_mom {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hΔ_le : Δ ≤ Real.exp (-2 * q ^ 2))
    (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : k = ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊)
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n)} := by
  have hB1' := hasWeakVCEntropy_iff.mp hB1; rw [momFinConst_def]
  have := hB1'.1; have := hB1'.2.1; have := hq.1; have := hq.2
  have := frechetStdDev_nonneg P xStar
  refine cor_of_defeats_prob B (ceil_mom_pos_and_le_n B hΔ hq hk_eq.symm.le).1 xMM hxMM
    (by positivity) ?_
  rw [← momFinConst_def]
  exact thm_fin_mom B hcard hP2 hxStar hB1 hΔ hΔ_le hq hk_eq

/-- Exact-integer-ceiling specialization of `thm_fin_mom` when
$(k : \mathbb{R}) = (1 / (2 q^2)) \log(1 / \Delta)$, recovering the exact radius
$C_q \sigma_X \sqrt{\log(1 / \Delta) / n}$ of `\eqref{mmbound}`. -/
theorem thm_fin_mom_of_eq {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | ∀ x : M,
        momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n) < dist x xStar →
        Defeats B X (fun u v ↦ dist u v ^ 2) xStar x ∧
          ¬ Defeats B X (fun u v ↦ dist u v ^ 2) x xStar} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := Nat.ceil_le.mpr hk_eq.ge
  have hB1' := hasWeakVCEntropy_iff.mp hB1
  have hrad := fin_mom_radius_of_k_le P xStar hB1'.1 hB1'.2.1 hΔ hq
    (ceil_mom_pos_and_le_n B hΔ hq hk_ge).2 zero_lt_one one_le_two (by linarith)
  exact thm_fin_mom_of_rad_le B hcard hP2 hxStar hB1 hΔ hq hk_ge hrad

/-- Exact-integer-ceiling specialization of `cor_fin_mom` when
$(k : \mathbb{R}) = (1 / (2 q^2)) \log(1 / \Delta)$, recovering the exact radius
$C_q \sigma_X \sqrt{\log(1 / \Delta) / n}$ of `\eqref{mmbound}`. -/
theorem cor_fin_mom_of_eq {M : Type*} [MetricSpace M] [TopologicalSpace.SeparableSpace M]
    [TauCeti.IsCATZeroSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {P : Measure M}
    [IsProbabilityMeasure P] {n k : ℕ} (B : BlockPartition n k)
    (hcard : ∀ j : Fin k, (n : ℝ) / k ≤ ((B.blocks j).card : ℝ))
    {A D Δ q : ℝ} (hP2 : HasFiniteDistanceMoment 2 P)
    {xStar : M} (hxStar : IsGeneralFrechetMean P (fun u v ↦ dist u v ^ 2) xStar)
    (hB1 : HasWeakVCEntropy P (fun u v ↦ dist u v ^ 2) xStar 1 1 A D)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hk_eq : (k : ℝ) = (1 / (2 * q ^ 2)) * Real.log (1 / Δ))
    (xMM : (Fin n → M) → M)
    (hxMM : ∀ X : Fin n → M, IsGeometricMoM B X (fun u v ↦ dist u v ^ 2) (xMM X)) :
    1 - Δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {X : Fin n → M | dist (xMM X) xStar ≤
        momFinConst A D q * frechetStdDev P xStar * √(Real.log (1 / Δ) / n)} := by
  have hk_ge : ⌈(1 / (2 * q ^ 2)) * Real.log (1 / Δ)⌉₊ ≤ k := Nat.ceil_le.mpr hk_eq.ge
  have hB1' := hasWeakVCEntropy_iff.mp hB1; rw [momFinConst_def]
  have := hB1'.1; have := hB1'.2.1; have := hq.1; have := hq.2
  have := frechetStdDev_nonneg P xStar
  refine cor_of_defeats_prob B (ceil_mom_pos_and_le_n B hΔ hq hk_ge).1 xMM hxMM (by positivity) ?_
  rw [← momFinConst_def]
  exact thm_fin_mom_of_eq B hcard hP2 hxStar hB1 hΔ hq hk_eq

end FiniteDimMoM

end Papers.arxiv_2211_17155

end
