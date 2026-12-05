module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Du, Xin Yang Lu, Chong Wang, "The
   Average Distance Problem with Perimeter-to-Area Ratio Penalization", arXiv:2201.10100,
   https://arxiv.org/abs/2201.10100, DOI: https://doi.org/10.1137/21m1422987. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10100.ChordOscillation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2201_10100.Existence
import Papers.arxiv_2201_10100.Scaling

/-!
# $C^{1,1}$-Regularity of Energy Minimizers, Second-Difference Bounds, and Main Theorem

One-dimensional Campanato telescoping from cubic $L^2$ tangent oscillation to global Lipschitz
regularity of `deriv γ`, centered second-difference curvature bounds (`\eqref{C11}`) with explicit
`Filter.IsBoundedUnder` and `Filter.IsCoboundedUnder` guards on `𝓝[≠] (0 : ℝ)`, $C^{1,1}$-regularity
of energy minimizers, and the full three-part main theorem
(`ratio.tex`, `arXiv:2201.10100`).

## Main declarations

- `lipschitzWith_deriv_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`,
  `norm_secondDiff_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`
- `isCoboundedUnder_secondDiffQuotient`,
  `isBoundedUnder_secondDiffQuotient_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`,
  `limsup_secondDiffQuotient_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer`,
  `isBoundedUnder_secondDiffQuotient_of_isArcLengthParam_of_isEnergyMinimizer`,
  `limsup_secondDiffQuotient_le_of_isArcLengthParam_of_isEnergyMinimizer`
- `isC11RegularPlanarSet_of_isEnergyMinimizer`,
  `exists_and_c11Regular_and_perimeterAreaRatio_of_penalizedAvgDistEnergy`

## Source correspondence

- Section 1 (Theorem , items (1)–(3), lines 306–314)
- Section 4 (Lemma , `\eqref{C11}`, lines 1073–1241)

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2201_10100

open Convex

private lemma sq_intervalIntegral_le {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    (∫ ξ in a..b, g ξ) ^ 2 ≤ (b - a) * ∫ ξ in a..b, g ξ ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · set L : ℝ := b - a
    have hL_pos : 0 < L := sub_pos.mpr hlt
    set I₁ : ℝ := ∫ ξ in a..b, g ξ
    set μ : ℝ := L⁻¹ * I₁
    have hint_g : IntervalIntegrable g volume a b := hg.intervalIntegrable a b
    have hint_g2 : IntervalIntegrable (fun ξ ↦ g ξ ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable a b
    have hnn : 0 ≤ ∫ ξ in a..b, (g ξ - μ) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun ξ _ ↦ sq_nonneg _
    have hexp : ∀ ξ : ℝ, (g ξ - μ) ^ 2 = g ξ ^ 2 - (2 * μ * g ξ - μ ^ 2) := fun ξ ↦ by ring
    simp_rw [hexp] at hnn
    rw [intervalIntegral.integral_sub hint_g2
      ((hint_g.const_mul (2 * μ)).sub intervalIntegrable_const),
      intervalIntegral.integral_sub (hint_g.const_mul (2 * μ)) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hnn
    have hcalc : 2 * μ * I₁ - L * μ ^ 2 = L⁻¹ * I₁ ^ 2 := by
      dsimp only [μ]; have := hL_pos.ne'; field_simp; ring
    change 0 ≤ (∫ ξ in a..b, g ξ ^ 2) - (2 * μ * I₁ - L * μ ^ 2) at hnn
    rw [hcalc, sub_nonneg] at hnn
    have hmul := mul_le_mul_of_nonneg_left hnn hL_pos.le
    rwa [mul_inv_cancel_left₀ hL_pos.ne'] at hmul


/-! ### 3. One-Dimensional Campanato Telescoping and Global Derivative Lipschitzness -/

section Campanato

private noncomputable def intervalMean (G : ℝ → EuclideanSpace ℝ (Fin 2)) (a r : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  r⁻¹ • ∫ s in a..(a + r), G s

private lemma integral_norm_sub_intervalMean_sq_le {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : Continuous G) (a : ℝ) {r : ℝ} (hr : 0 < r) (v : EuclideanSpace ℝ (Fin 2)) :
    ∫ s in a..(a + r), ‖G s - intervalMean G a r‖ ^ 2 ≤
      ∫ s in a..(a + r), ‖G s - v‖ ^ 2 := by
  set m : EuclideanSpace ℝ (Fin 2) := intervalMean G a r
  have hint_sub_m : (∫ s in a..(a + r), (G s - m)) = 0 := by
    rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      add_sub_cancel_left]
    dsimp only [m, intervalMean]; rw [smul_inv_smul₀ hr.ne', sub_self]
  have hinter_zero : (∫ s in a..(a + r), ⟪m - v, G s - m⟫) = 0 := by
    have hsub_int : IntervalIntegrable (fun s ↦ G s - m) volume a (a + r) :=
      (hG.sub continuous_const).intervalIntegrable a (a + r)
    have hclm := (innerSL ℝ (m - v)).intervalIntegral_comp_comm hsub_int
    simpa only [innerSL_apply_apply, ContinuousLinearMap.coe_coe, Function.comp_apply,
      hint_sub_m, inner_zero_right] using hclm
  have hpt : ∀ s : ℝ, ‖G s - v‖ ^ 2 =
      (‖G s - m‖ ^ 2 + 2 * ⟪m - v, G s - m⟫) + ‖m - v‖ ^ 2 := fun s ↦ by
    have hsplit : G s - v = (G s - m) + (m - v) := by abel
    rw [hsplit, norm_add_sq_real, real_inner_comm]
  have hint1 : IntervalIntegrable (fun s ↦ ‖G s - m‖ ^ 2) volume a (a + r) :=
    ((hG.sub continuous_const).norm.pow 2).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s ↦ 2 * ⟪m - v, G s - m⟫) volume a (a + r) :=
    ((continuous_const.inner (hG.sub continuous_const)).const_mul 2).intervalIntegrable _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_add (hint1.add hint2) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hinter_zero,
    mul_zero, add_zero, intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]
  linarith [mul_nonneg hr.le (sq_nonneg ‖m - v‖)]

private lemma norm_intervalMean_half_sub_le {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : Continuous G) {a a' r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (ha' : a ≤ a') (ha'_end : a' + r / 2 ≤ a + r)
    (hosc : ∫ s in a..(a + r), ‖G s - intervalMean G a r‖ ^ 2 ≤ B ^ 2 * r ^ 3) :
    ‖intervalMean G a' (r / 2) - intervalMean G a r‖ ≤ √2 * B * r := by
  set m : EuclideanSpace ℝ (Fin 2) := intervalMean G a r
  have hr2_pos : 0 < r / 2 := half_pos hr
  have hdiff : intervalMean G a' (r / 2) - m =
      (r / 2)⁻¹ • ∫ s in a'..(a' + r / 2), (G s - m) := by
    dsimp only [intervalMean]
    rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
      add_sub_cancel_left, smul_sub, inv_smul_smul₀ hr2_pos.ne']
  have hnorm_int : ‖∫ s in a'..(a' + r / 2), (G s - m)‖ ≤
      ∫ s in a'..(a' + r / 2), ‖G s - m‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hcs := sq_intervalIntegral_le (g := fun s ↦ ‖G s - m‖)
    ((hG.sub continuous_const).norm) (a := a') (b := a' + r / 2) (by linarith)
  rw [add_sub_cancel_left] at hcs
  have hmono : (∫ s in a'..(a' + r / 2), ‖G s - m‖ ^ 2) ≤
      ∫ s in a..(a + r), ‖G s - m‖ ^ 2 :=
    intervalIntegral.integral_mono_interval ha' (by linarith) ha'_end
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (((hG.sub continuous_const).norm.pow 2).intervalIntegrable _ _)
  have hsq : ‖intervalMean G a' (r / 2) - m‖ ^ 2 ≤ (√2 * B * r) ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr2_pos.le), mul_pow]
    have hint_sq : ‖∫ s in a'..(a' + r / 2), (G s - m)‖ ^ 2 ≤
        (r / 2) * (B ^ 2 * r ^ 3) :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2).trans
        (hcs.trans (mul_le_mul_of_nonneg_left (hmono.trans hosc) hr2_pos.le))
    calc (r / 2)⁻¹ ^ 2 * ‖∫ s in a'..(a' + r / 2), (G s - m)‖ ^ 2
        ≤ (r / 2)⁻¹ ^ 2 * ((r / 2) * (B ^ 2 * r ^ 3)) :=
          mul_le_mul_of_nonneg_left hint_sq (sq_nonneg _)
      _ = 2 * B ^ 2 * r ^ 2 := by have := hr.ne'; field_simp
      _ = √2 ^ 2 * B ^ 2 * r ^ 2 := by rw [Real.sq_sqrt zero_le_two]
      _ = (√2 * B * r) ^ 2 := by ring
  exact le_of_sq_le_sq hsq (by positivity)

private lemma sum_inv_two_pow_le_two (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 / 2 : ℝ) ^ k) ≤ 2 := by
  have heq : ∀ n : ℕ, ∑ k ∈ Finset.range n, ((1 / 2 : ℝ) ^ k) = 2 - 2 * (1 / 2 : ℝ) ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq K]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) K]

private lemma norm_sub_intervalMean_le_of_dyadic {G : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hG : Continuous G) {h B t_star : ℝ} (hh : 0 < h) (hB : 0 ≤ B)
    (aseq : ℕ → ℝ) (ht_mem : ∀ k : ℕ, t_star ∈ Icc (aseq k) (aseq k + h / 2 ^ k))
    (hnest : ∀ k : ℕ, aseq k ≤ aseq (k + 1) ∧
      aseq (k + 1) + (h / 2 ^ k) / 2 ≤ aseq k + h / 2 ^ k)
    (hosc : ∀ k : ℕ, ∫ s in (aseq k)..(aseq k + h / 2 ^ k),
      ‖G s - intervalMean G (aseq k) (h / 2 ^ k)‖ ^ 2 ≤ B ^ 2 * (h / 2 ^ k) ^ 3) :
    ‖G t_star - intervalMean G (aseq 0) h‖ ≤ 2 * √2 * B * h := by
  let rseq : ℕ → ℝ := fun k ↦ h / 2 ^ k
  have hr_pos : ∀ k : ℕ, 0 < rseq k := fun k ↦ div_pos hh (pow_pos zero_lt_two k)
  have hr_succ : ∀ k : ℕ, rseq (k + 1) = rseq k / 2 := fun k ↦ by
    dsimp only [rseq]; rw [pow_succ]; ring
  have hstep : ∀ k : ℕ,
      ‖intervalMean G (aseq (k + 1)) (rseq (k + 1)) - intervalMean G (aseq k) (rseq k)‖ ≤
        √2 * B * h * (1 / 2 : ℝ) ^ k := fun k ↦ by
    rw [hr_succ k]
    calc ‖intervalMean G (aseq (k + 1)) (rseq k / 2) - intervalMean G (aseq k) (rseq k)‖
        ≤ √2 * B * rseq k :=
          norm_intervalMean_half_sub_le hG (hr_pos k) hB (hnest k).1 (hnest k).2 (hosc k)
      _ = √2 * B * h * (1 / 2 : ℝ) ^ k := by dsimp only [rseq]; rw [div_eq_mul_inv, ← inv_pow]; ring
  have htele : ∀ K : ℕ,
      ‖intervalMean G (aseq K) (rseq K) - intervalMean G (aseq 0) h‖ ≤
        2 * √2 * B * h := by
    have htel_sum : ∀ K : ℕ,
        ‖intervalMean G (aseq K) (rseq K) - intervalMean G (aseq 0) (rseq 0)‖ ≤
          ∑ k ∈ Finset.range K,
            ‖intervalMean G (aseq (k + 1)) (rseq (k + 1)) -
              intervalMean G (aseq k) (rseq k)‖ := by
      intro K; induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ]
        calc ‖intervalMean G (aseq (K + 1)) (rseq (K + 1)) - intervalMean G (aseq 0) (rseq 0)‖
            = ‖(intervalMean G (aseq K) (rseq K) - intervalMean G (aseq 0) (rseq 0)) +
                (intervalMean G (aseq (K + 1)) (rseq (K + 1)) -
                  intervalMean G (aseq K) (rseq K))‖ := by congr 1; abel
          _ ≤ ‖intervalMean G (aseq K) (rseq K) - intervalMean G (aseq 0) (rseq 0)‖ +
                ‖intervalMean G (aseq (K + 1)) (rseq (K + 1)) -
                  intervalMean G (aseq K) (rseq K)‖ := norm_add_le _ _
          _ ≤ _ := add_le_add_left ih _
    intro K
    have hr0 : rseq 0 = h := by simp [rseq]
    simpa only [hr0] using (htel_sum K).trans <|
      (Finset.sum_le_sum fun k _ ↦ hstep k).trans <|
        (Finset.mul_sum _ _ _).symm.le.trans <|
          (mul_le_mul_of_nonneg_left (sum_inv_two_pow_le_two K) (by positivity)).trans_eq (by ring)
  have htend_mean : Tendsto (fun k ↦ intervalMean G (aseq k) (rseq k)) atTop (𝓝 (G t_star)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp (hG.continuousAt (x := t_star)) (ε / 2) (half_pos hε)
    have hr_tend : Tendsto rseq atTop (𝓝 0) := by
      have hp2 := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
        (by norm_num) (by norm_num)
      simpa [rseq, div_eq_mul_inv, inv_pow] using hp2.const_mul h
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hr_tend.eventually (gt_mem_nhds hδ_pos))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hrk_lt : rseq k < δ := hN k hk
    have hdiff_G : intervalMean G (aseq k) (rseq k) - G t_star =
        (rseq k)⁻¹ • ∫ s in (aseq k)..(aseq k + rseq k), (G s - G t_star) := by
      dsimp only [intervalMean]
      rw [intervalIntegral.integral_sub (hG.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const,
        add_sub_cancel_left, smul_sub, inv_smul_smul₀ (hr_pos k).ne']
    have hbound_s : ∀ s ∈ uIoc (aseq k) (aseq k + rseq k), ‖G s - G t_star‖ ≤ ε / 2 := by
      intro s hs; rw [uIoc_of_le (by linarith [hr_pos k])] at hs; have htk := ht_mem k
      have hdist_s : dist s t_star < δ := (Real.dist_eq s t_star).symm ▸
        abs_lt.mpr ⟨by linarith [hs.1, htk.2], by linarith [hs.2, htk.1]⟩
      exact dist_eq_norm (G s) (G t_star) ▸ (hδ_ball hdist_s).le
    rw [dist_eq_norm, hdiff_G, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos k).le)]
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
    rw [add_sub_cancel_left, abs_of_pos (hr_pos k)] at hint_le
    have hle_half : (rseq k)⁻¹ * ‖∫ s in (aseq k)..(aseq k + rseq k), (G s - G t_star)‖ ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (hr_pos k).le)).trans_eq
        (by rw [mul_comm (ε / 2), inv_mul_cancel_left₀ (hr_pos k).ne'])
    linarith [half_lt_self hε]
  exact le_of_tendsto (htend_mean.sub tendsto_const_nhds).norm (Eventually.of_forall htele)

private lemma lipschitzWith_of_campanato {G : ℝ → EuclideanSpace ℝ (Fin 2)} (hG : Continuous G)
    {B L₀ : ℝ} (hB : 0 ≤ B) (hL₀ : 0 < L₀)
    (hosc : ∀ (a r : ℝ), 0 < r → r < L₀ →
      ∃ v : EuclideanSpace ℝ (Fin 2), ∫ s in a..(a + r), ‖G s - v‖ ^ 2 ≤ B ^ 2 * r ^ 3) :
    LipschitzWith (Real.toNNReal (4 * √2 * B)) G := by
  have hmean_osc : ∀ (a r : ℝ), 0 < r → r < L₀ →
      ∫ s in a..(a + r), ‖G s - intervalMean G a r‖ ^ 2 ≤ B ^ 2 * r ^ 3 := fun a r hr hr_lt ↦ by
    obtain ⟨v, hv⟩ := hosc a r hr hr_lt
    exact (integral_norm_sub_intervalMean_sq_le hG a hr v).trans hv
  have hloc : ∀ (a h : ℝ), 0 < h → h < L₀ → ‖G (a + h) - G a‖ ≤ (4 * √2 * B) * h :=
    fun a h hh hh_lt ↦ by
      have hrk_lt : ∀ k : ℕ, h / 2 ^ k < L₀ := fun k ↦
        (div_le_self hh.le (one_le_pow₀ (by norm_num))).trans_lt hh_lt
      have hrk_pos : ∀ k : ℕ, 0 < h / 2 ^ k := fun k ↦ div_pos hh (pow_pos zero_lt_two k)
      have hleft := norm_sub_intervalMean_le_of_dyadic (t_star := a) hG hh hB (fun _ ↦ a)
        (fun k ↦ ⟨le_rfl, by linarith [hrk_pos k]⟩) (fun k ↦ ⟨le_rfl, by linarith [hrk_pos k]⟩)
        (fun k ↦ hmean_osc a (h / 2 ^ k) (hrk_pos k) (hrk_lt k))
      let aR : ℕ → ℝ := fun k ↦ a + h - h / 2 ^ k
      have haR0 : aR 0 = a := by simp [aR]
      have hright := norm_sub_intervalMean_le_of_dyadic (t_star := a + h) hG hh hB aR
        (fun k ↦ ⟨by dsimp only [aR]; linarith [hrk_pos k], by dsimp only [aR]; linarith⟩)
        (fun k ↦ by
          have hstep_eq : h / 2 ^ (k + 1) = (h / 2 ^ k) / 2 := by rw [pow_succ]; ring
          exact ⟨by dsimp only [aR]; rw [hstep_eq]; linarith [hrk_pos k],
                 by dsimp only [aR]; rw [hstep_eq]; linarith⟩)
        (fun k ↦ hmean_osc (aR k) (h / 2 ^ k) (hrk_pos k) (hrk_lt k))
      rw [haR0] at hright
      calc ‖G (a + h) - G a‖
          = ‖(G (a + h) - intervalMean G a h) - (G a - intervalMean G a h)‖ := by congr 1; abel
        _ ≤ ‖G (a + h) - intervalMean G a h‖ + ‖G a - intervalMean G a h‖ := norm_sub_le _ _
        _ ≤ 2 * √2 * B * h + 2 * √2 * B * h := add_le_add hright hleft
        _ = (4 * √2 * B) * h := by ring
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  wlog ht : t₁ ≤ t₂ generalizing t₁ t₂
  · simpa only [dist_comm] using this t₂ t₁ (le_of_not_ge ht)
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · obtain ⟨N, hN⟩ := exists_nat_gt ((t₂ - t₁) / L₀)
    have hN_pos_real : 0 < (N : ℝ) := (div_pos (sub_pos.mpr hlt) hL₀).trans hN
    set δ : ℝ := (t₂ - t₁) / (N : ℝ)
    have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlt) hN_pos_real
    have hδ_lt : δ < L₀ := (div_lt_iff₀ hN_pos_real).mpr
      (((div_lt_iff₀ hL₀).mp hN).trans_eq (mul_comm (N : ℝ) L₀))
    let x : ℕ → ℝ := fun j ↦ t₁ + (j : ℝ) * δ
    have hx_tel : ∀ m : ℕ, ‖G (x m) - G t₁‖ ≤ (m : ℝ) * ((4 * √2 * B) * δ) := by
      intro m; induction m with
      | zero => simp [x]
      | succ m ih =>
        rw [show x (m + 1) = x m + δ by dsimp only [x]; push_cast; ring, Nat.cast_succ]
        calc ‖G (x m + δ) - G t₁‖
            = ‖(G (x m + δ) - G (x m)) + (G (x m) - G t₁)‖ := by congr 1; abel
          _ ≤ ‖G (x m + δ) - G (x m)‖ + ‖G (x m) - G t₁‖ := norm_add_le _ _
          _ ≤ (4 * √2 * B) * δ + (m : ℝ) * ((4 * √2 * B) * δ) :=
              add_le_add (hloc (x m) δ hδ_pos hδ_lt) ih
          _ = ((m : ℝ) + 1) * ((4 * √2 * B) * δ) := by ring
    have hxN : x N = t₂ := by
      dsimp only [x, δ]; rw [mul_div_cancel₀ _ hN_pos_real.ne', add_sub_cancel]
    have hmain := hx_tel N
    rw [hxN, show (N : ℝ) * ((4 * √2 * B) * δ) = (4 * √2 * B) * (t₂ - t₁) by
      dsimp only [δ]; rw [← mul_assoc, mul_comm (N : ℝ), mul_assoc,
        mul_div_cancel₀ _ hN_pos_real.ne']] at hmain
    rw [dist_comm (G t₁), dist_eq_norm, Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
    exact hmain

/-- **Global Lipschitz regularity of the unit-speed tangent**: for `0 ≤ p`,
`0 < lam`, any minimizer `Ω` of `penalizedAvgDistEnergy p lam`, and any periodic arc-length
parameterization `γ` of `frontier Ω`, `deriv γ` is globally Lipschitz on `ℝ` with Lipschitz
constant `c11CurvatureBoundConst p lam`. -/
theorem lipschitzWith_deriv_of_isPeriodicArcLengthParam_of_isEnergyMinimizer
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) :
    LipschitzWith
      ⟨c11CurvatureBoundConst p lam, (c11CurvatureBoundConst_pos hp hlam).le⟩
      (deriv γ) := by
  have hΩ : Ω ∈ planarAdmissibleSet := hmin.mem_planarAdmissibleSet
  have hP_pos : 0 < (μHE[1] (frontier Ω)).toReal := perimeter_pos_of_mem_planarAdmissibleSet hΩ
  obtain ⟨σ, hσ_sign, hderiv, hderiv_val, -, hcd⟩ :=
    contDiff_one_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ
  have hderiv_cont : Continuous (deriv γ) := hcd.continuous_deriv le_rfl
  have hB_nn : 0 ≤ 4 * ratioUpperBoundConst p lam := by
    have := ratioUpperBoundConst_pos hp hlam; positivity
  have hconst_eq : 4 * √2 * (4 * ratioUpperBoundConst p lam) = c11CurvatureBoundConst p lam := by
    rw [c11CurvatureBoundConst_def]; ring
  rcases hσ_sign with rfl | rfl
  · have hderiv1 : ∀ t, HasDerivAt γ
        (perpUnit ((toPlanarConvexBody hΩ).outerNormal
          (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) (γ t))) t :=
      fun t ↦ by simpa only [one_smul] using hderiv t
    have hlip := lipschitzWith_of_campanato hderiv_cont hB_nn (half_pos hP_pos)
      fun t₀ h hh_pos hh_lt ↦ chordOscillation_integral_le_of_pos_orientation hp hlam hmin hγ
        hderiv1 hderiv_cont ⟨hh_pos, hh_lt⟩
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    change dist (deriv γ t₁) (deriv γ t₂) ≤ c11CurvatureBoundConst p lam * dist t₁ t₂
    have hd := hlip.dist_le_mul t₁ t₂
    rwa [Real.coe_toNNReal _ (by positivity), hconst_eq] at hd
  · let negF : ℝ → ℝ := fun t ↦ -t
    let γ_neg : ℝ → EuclideanSpace ℝ (Fin 2) := γ ∘ negF
    have hγ_neg : IsPeriodicArcLengthParam Ω γ_neg := hγ.comp_neg
    have hderiv_neg : ∀ t, HasDerivAt γ_neg
        (perpUnit ((toPlanarConvexBody hΩ).outerNormal
          (isSmooth_toPlanarConvexBody_of_isEnergyMinimizer hp hlam hmin) (γ_neg t))) t := fun t ↦
      ((hderiv (negF t)).scomp t (hasDerivAt_id' t).neg).congr_deriv (by simp [γ_neg])
    have hderiv_neg_eq : deriv γ_neg = fun t ↦ -deriv γ (-t) := funext fun t ↦ by
      rw [(hderiv_neg t).deriv, hderiv_val (-t), neg_one_smul, neg_neg]; rfl
    have hderiv_neg_cont : Continuous (deriv γ_neg) := by
      rw [hderiv_neg_eq]; exact (hderiv_cont.comp continuous_neg).neg
    have hlip_neg := lipschitzWith_of_campanato hderiv_neg_cont hB_nn (half_pos hP_pos)
      fun t₀ h hh_pos hh_lt ↦ chordOscillation_integral_le_of_pos_orientation hp hlam hmin hγ_neg
        hderiv_neg hderiv_neg_cont ⟨hh_pos, hh_lt⟩
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    change dist (deriv γ t₁) (deriv γ t₂) ≤ c11CurvatureBoundConst p lam * dist t₁ t₂
    have hrel : ∀ t : ℝ, deriv γ t = -deriv γ_neg (-t) := fun t ↦ by rw [hderiv_neg_eq]; simp
    have hd := hlip_neg.dist_le_mul (-t₁) (-t₂)
    rw [Real.coe_toNNReal _ (by positivity), hconst_eq] at hd
    calc dist (deriv γ t₁) (deriv γ t₂)
        = dist (deriv γ_neg (-t₁)) (deriv γ_neg (-t₂)) := by rw [hrel t₁, hrel t₂, dist_neg_neg]
      _ ≤ c11CurvatureBoundConst p lam * dist (-t₁) (-t₂) := hd
      _ = c11CurvatureBoundConst p lam * dist t₁ t₂ := by rw [dist_neg_neg]

end Campanato

/-! ### 4. Second-Difference Bounds, `Filter.limsup` Curvature Estimate, and Main Theorem -/

section SecondDifferenceAndMain

/-- **Global centered second-difference bound**: for `0 ≤ p`, `0 < lam`, any minimizer `Ω` of
`penalizedAvgDistEnergy p lam`, any periodic arc-length parameterization `γ` of `frontier Ω`, and
all `t, h ∈ ℝ`,
`‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ ≤ 4 * c11CurvatureBoundConst p lam * h ^ 2`. -/
theorem norm_secondDiff_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) (t h : ℝ) :
    ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ ≤ 4 * c11CurvatureBoundConst p lam * h ^ 2 := by
  wlog hh : 0 ≤ h generalizing h
  · have hneg := this (-h) (by linarith)
    have hsymm : γ (t + 2 * -h) - 2 • γ t + γ (t - 2 * -h) =
        γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h) := by
      rw [show t + 2 * -h = t - 2 * h by ring, show t - 2 * -h = t + 2 * h by ring]; abel
    rwa [hsymm, neg_sq] at hneg
  obtain ⟨_, -, hderiv, hderiv_val, -, hcd⟩ :=
    contDiff_one_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ
  have hderiv_cont : Continuous (deriv γ) := hcd.continuous_deriv le_rfl
  have hlip := lipschitzWith_deriv_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ
  have hγ_hd : ∀ s : ℝ, HasDerivAt γ (deriv γ s) s :=
    fun s ↦ (hderiv s).congr_deriv (hderiv_val s).symm
  let sh₁ : ℝ → ℝ := fun u ↦ t + u; let sh₂ : ℝ → ℝ := fun u ↦ t - 2 * h + u
  have hint_u1 : IntervalIntegrable (fun u ↦ deriv γ (sh₁ u)) volume 0 (2 * h) :=
    (hderiv_cont.comp (continuous_const.add continuous_id')).intervalIntegrable _ _
  have hint_u2 : IntervalIntegrable (fun u ↦ deriv γ (sh₂ u)) volume 0 (2 * h) :=
    (hderiv_cont.comp (continuous_const.add continuous_id')).intervalIntegrable _ _
  have hint1 : (∫ u in (0 : ℝ)..(2 * h), deriv γ (sh₁ u)) = γ (t + 2 * h) - γ t := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) (2 * h), HasDerivAt (γ ∘ sh₁) (deriv γ (sh₁ u)) u := fun u _ ↦
      ((hγ_hd (sh₁ u)).scomp u ((hasDerivAt_id' u).const_add t)).congr_deriv (one_smul _ _)
    simpa [sh₁] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_u1
  have hint2 : (∫ u in (0 : ℝ)..(2 * h), deriv γ (sh₂ u)) = γ t - γ (t - 2 * h) := by
    have hd : ∀ u ∈ uIcc (0 : ℝ) (2 * h), HasDerivAt (γ ∘ sh₂) (deriv γ (sh₂ u)) u := fun u _ ↦
      ((hγ_hd (sh₂ u)).scomp u ((hasDerivAt_id' u).const_add (t - 2 * h))).congr_deriv
        (one_smul _ _)
    simpa [sh₂, sub_add_cancel] using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint_u2
  have hdiff_eq : γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h) =
      ∫ u in (0 : ℝ)..(2 * h), (deriv γ (t + u) - deriv γ (t - 2 * h + u)) := by
    rw [intervalIntegral.integral_sub hint_u1 hint_u2, hint1, hint2, two_smul]; abel
  have hpt : ∀ u ∈ uIoc (0 : ℝ) (2 * h),
      ‖deriv γ (t + u) - deriv γ (t - 2 * h + u)‖ ≤
        c11CurvatureBoundConst p lam * (2 * h) := fun u _ ↦ by
    have hd := hlip.dist_le_mul (t + u) (t - 2 * h + u)
    change dist (deriv γ (t + u)) (deriv γ (t - 2 * h + u)) ≤
      c11CurvatureBoundConst p lam * dist (t + u) (t - 2 * h + u) at hd
    rwa [dist_eq_norm, Real.dist_eq, show (t + u) - (t - 2 * h + u) = 2 * h by ring,
      abs_of_nonneg (by positivity)] at hd
  rw [hdiff_eq]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg (by positivity)] at hb
  exact hb.trans_eq (by ring)

/-- The centered second-difference quotient `h ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2`
is cobounded from below (`Filter.IsCoboundedUnder (· ≤ ·)`) along `𝓝[≠] (0 : ℝ)` for every curve
`γ` and every `t : ℝ`. -/
theorem isCoboundedUnder_secondDiffQuotient
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ))
      (fun h : ℝ ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2) :=
  IsCoboundedUnder.of_frequently_ge (a := 0)
    (Eventually.of_forall fun _ ↦ div_nonneg (norm_nonneg _) (sq_nonneg _)).frequently

/-- Explicit upper-boundedness guard (`Filter.IsBoundedUnder (· ≤ ·)`) along `𝓝[≠] (0 : ℝ)` for the
centered second-difference quotient of any periodic arc-length parameterization `γ` of an energy
minimizer `Ω`. -/
theorem isBoundedUnder_secondDiffQuotient_of_isPeriodicArcLengthParam_of_isEnergyMinimizer
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) (t : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ))
      (fun h : ℝ ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2) := by
  refine ⟨4 * c11CurvatureBoundConst p lam, ?_⟩
  rw [eventually_map]
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  exact (div_le_iff₀ (sq_pos_of_ne_zero hh)).mpr
    (norm_secondDiff_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ t h)

/-- **Centered second-difference `Filter.limsup` curvature bound (periodic form)**:
for `0 ≤ p`, `0 < lam`, any minimizer `Ω` of `penalizedAvgDistEnergy p lam`, any periodic
arc-length parameterization `γ` of `frontier Ω`, and every `t : ℝ`,
`Filter.limsup (fun h ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2) (𝓝[≠] 0) ≤
  4 * c11CurvatureBoundConst p lam`. -/
theorem limsup_secondDiffQuotient_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsPeriodicArcLengthParam Ω γ) (t : ℝ) :
    Filter.limsup (fun h : ℝ ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2) (𝓝[≠] 0) ≤
      4 * c11CurvatureBoundConst p lam := by
  refine Filter.limsup_le_of_le (isCoboundedUnder_secondDiffQuotient γ t) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  exact (div_le_iff₀ (sq_pos_of_ne_zero hh)).mpr
    (norm_secondDiff_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ t h)

private lemma eventually_secondDiffQuotient_le_of_isArcLengthParam
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsArcLengthParam Ω γ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (μHE[1] (frontier Ω)).toReal) :
    ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2 ≤
        4 * c11CurvatureBoundConst p lam := by
  obtain ⟨γ_per, hγ_per, heqOn⟩ := hγ.exists_isPeriodicArcLengthParam_eqOn
  set L : ℝ := (μHE[1] (frontier Ω)).toReal
  set δ : ℝ := min (t / 2) ((L - t) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))
  have hmem_nhds : Ioo (-δ) δ ∈ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) hδ_pos)
  filter_upwards [hmem_nhds, self_mem_nhdsWithin] with h hh_Ioo (hh_ne : h ≠ 0)
  have hd1 : δ ≤ t / 2 := min_le_left _ _
  have hd2 : δ ≤ (L - t) / 2 := min_le_right _ _
  have h1 : t + 2 * h ∈ Icc 0 L := ⟨by linarith [hh_Ioo.1], by linarith [hh_Ioo.2]⟩
  have h2 : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  have h3 : t - 2 * h ∈ Icc 0 L := ⟨by linarith [hh_Ioo.2], by linarith [hh_Ioo.1]⟩
  rw [← heqOn h1, ← heqOn h2, ← heqOn h3]
  exact (div_le_iff₀ (sq_pos_of_ne_zero hh_ne)).mpr
    (norm_secondDiff_le_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ_per t h)

/-- Explicit upper-boundedness guard (`Filter.IsBoundedUnder (· ≤ ·)`) along `𝓝[≠] (0 : ℝ)` for the
centered second-difference quotient of any arc-length parameterization `γ` of an energy minimizer
`Ω` on `(0, ℋ¹(∂Ω))`. -/
theorem isBoundedUnder_secondDiffQuotient_of_isArcLengthParam_of_isEnergyMinimizer
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsArcLengthParam Ω γ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (μHE[1] (frontier Ω)).toReal) :
    Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] (0 : ℝ))
      (fun h : ℝ ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2) := by
  refine ⟨4 * c11CurvatureBoundConst p lam, ?_⟩
  rw [eventually_map]
  exact eventually_secondDiffQuotient_le_of_isArcLengthParam hp hlam hmin hγ ht

/-- **Centered second-difference `Filter.limsup` curvature bound (`[0, ℋ¹(∂Ω)]` form)**: for
`0 ≤ p`, `0 < lam`, any minimizer `Ω` of `penalizedAvgDistEnergy p lam`, any
arc-length parameterization `γ` of `frontier Ω`, and every `t ∈ (0, ℋ¹(∂Ω))`,
`Filter.limsup (fun h ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2) (𝓝[≠] 0) ≤
  4 * c11CurvatureBoundConst p lam`. -/
theorem limsup_secondDiffQuotient_le_of_isArcLengthParam_of_isEnergyMinimizer
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : IsArcLengthParam Ω γ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (μHE[1] (frontier Ω)).toReal) :
    Filter.limsup (fun h : ℝ ↦ ‖γ (t + 2 * h) - 2 • γ t + γ (t - 2 * h)‖ / h ^ 2) (𝓝[≠] 0) ≤
      4 * c11CurvatureBoundConst p lam :=
  Filter.limsup_le_of_le (isCoboundedUnder_secondDiffQuotient γ t)
    (eventually_secondDiffQuotient_le_of_isArcLengthParam hp hlam hmin hγ ht)

/-- **$C^{1,1}$-regularity of energy minimizers**: for all `0 ≤ p` and `0 < lam`,
every minimizer `Ω` of `penalizedAvgDistEnergy p lam` over `planarAdmissibleSet` is
$C^{1,1}$-regular (`IsC11RegularPlanarSet Ω`). -/
theorem isC11RegularPlanarSet_of_isEnergyMinimizer {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam)
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hmin : IsEnergyMinimizer p lam Ω) :
    IsC11RegularPlanarSet Ω := by
  have hΩ : Ω ∈ planarAdmissibleSet := hmin.mem_planarAdmissibleSet
  obtain ⟨γ, hγ⟩ := exists_isPeriodicArcLengthParam_of_mem_planarAdmissibleSet hΩ
  obtain ⟨-, -, -, -, hnorm, hcd⟩ :=
    contDiff_one_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ
  have hlip := lipschitzWith_deriv_of_isPeriodicArcLengthParam_of_isEnergyMinimizer hp hlam hmin hγ
  obtain ⟨hper, harc⟩ := isPeriodicArcLengthParam_iff.mp hγ
  obtain ⟨hL, -, -, hinj, -, -⟩ := isArcLengthParam_iff.mp harc
  rw [isC11RegularPlanarSet_iff]
  refine ⟨(μHE[1] (frontier Ω)).toReal,
    ⟨c11CurvatureBoundConst p lam, (c11CurvatureBoundConst_pos hp hlam).le⟩, γ, hL, hper, hcd,
    hlip, fun t h0 ↦ ?_, hinj, hγ.range_eq_frontier⟩
  have h := hnorm t; simp [h0] at h

/-- **Main existence, $C^{1,1}$-regularity, and scaling-ratio theorem** (for all `0 ≤ p` and
`0 < lam`):
1. `penalizedAvgDistEnergy p lam` admits at least one minimizer in `planarAdmissibleSet`;
2. every minimizer `Ω` is compact, convex, $C^{1,1}$-regular, and of Hausdorff dimension `2`;
3. every minimizer `Ω` has explicit perimeter-to-area ratio
   `perimeterAreaRatio Ω = (p + 2) / (lam * (p + 3)) * minPenalizedAvgDistEnergy p lam`. -/
theorem exists_and_c11Regular_and_perimeterAreaRatio_of_penalizedAvgDistEnergy
    {p lam : ℝ} (hp : 0 ≤ p) (hlam : 0 < lam) :
    (∃ Ω ∈ planarAdmissibleSet, IsEnergyMinimizer p lam Ω) ∧
    (∀ Ω, IsEnergyMinimizer p lam Ω →
      IsCompact Ω ∧ Convex ℝ Ω ∧ IsC11RegularPlanarSet Ω ∧ dimH Ω = 2) ∧
    (∀ Ω, IsEnergyMinimizer p lam Ω →
      perimeterAreaRatio Ω = (p + 2) / (lam * (p + 3)) * minPenalizedAvgDistEnergy p lam) := by
  refine ⟨?_, fun Ω hmin ↦ ?_, fun Ω hmin ↦ perimeterAreaRatio_eq_of_isEnergyMinimizer hp hlam hmin⟩
  · obtain ⟨Ω, hmin, -, -⟩ := exists_isEnergyMinimizer hp hlam
    exact ⟨Ω, hmin.mem_planarAdmissibleSet, hmin⟩
  · have hΩ : Ω ∈ planarAdmissibleSet := hmin.mem_planarAdmissibleSet
    exact ⟨isCompact_of_mem_planarAdmissibleSet hΩ, convex_of_mem_planarAdmissibleSet hΩ,
      isC11RegularPlanarSet_of_isEnergyMinimizer hp hlam hmin,
      dimH_eq_two_of_mem_planarAdmissibleSet hΩ⟩

end SecondDifferenceAndMain

end Papers.arxiv_2201_10100
