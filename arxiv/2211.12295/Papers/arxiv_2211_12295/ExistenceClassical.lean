module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Kitamura, "Semilinear wave
   equations of derivative type with characteristic weights in one space dimension",
   arXiv:2211.12295 (v2), https://arxiv.org/abs/2211.12295v2. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12295.PicardDerivCauchy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Classical `C²` Solution Existence (`arXiv:2211.12295v2`, Theorem 2.1, `1 < p`)

This module upgrades the uniform Picard limit `U` to `C¹(ℝ × [0, T])` for all `1 < p` using the
geometric Cauchy decay of `∂_x U_n` (`deriv_picardSeq_bound_and_cauchy`), integrates it via
`Proposition 2.1` (`classicalSolution_of_integralDerivSol`) to a `C²` classical solution of the
characteristic-weighted semilinear wave Cauchy problem, and proves **Theorem 2.1**
(`thm:lower-bound`) in full generality for all `1 < p`.

## Main results

* `Papers.arxiv_2211_12295.exists_classicalWaveSol_within_lifespan`: existence of a `C²`
  classical solution `w` supported in `|x| ≤ t + R` for all `1 < p` within the lower-bound
  lifespan.
* `Papers.arxiv_2211_12295.exists_solution_within_lifespan`: combined statement of
  **Theorem 2.1** (`thm:lower-bound`) for all `1 < p`.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 2 (Theorem 2.1)
  and Section 3 (`The convergence of the sequence {(U_j)_x}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. `C¹` regularity from continuous partial derivatives and uniform limits -/

section ClassicalRegularity

private lemma hasFDerivWithinAt_prod_univ_Icc_of_partials
    {T : ℝ} {F Fx Ft : ℝ × ℝ → ℝ}
    (hFx : ContinuousOn Fx (Set.univ ×ˢ Set.Icc 0 T))
    (hdx : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T, HasDerivAt (fun y ↦ F (y, p.2)) (Fx p) p.1)
    (hdt : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ F (p.1, r)) (Ft p) (Set.Icc 0 T) p.2)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Set.univ ×ˢ Set.Icc 0 T) :
    HasFDerivWithinAt F
      (Fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (Set.univ ×ˢ Set.Icc 0 T) p₀ := by
  let x₀ : ℝ := p₀.1
  let t₀ : ℝ := p₀.2
  rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hdt_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (Asymptotics.isLittleO_iff.mp (hasDerivWithinAt_iff_isLittleO.mp (hdt p₀ hp₀)) (half_pos hε))
  obtain ⟨δ₂, hδ₂, hFx_ball⟩ :=
    Metric.continuousWithinAt_iff.mp (hFx p₀ hp₀) (ε / 2) (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  rintro ⟨x, t⟩ hp_ball hp_mem
  have ht_mem : t ∈ Set.Icc 0 T := hp_mem.2
  have hx_dist : dist x x₀ < δ₂ :=
    ((le_max_left (dist x x₀) (dist t t₀)).trans_lt hp_ball).trans_le (min_le_right _ _)
  have ht_dist₂ : dist t t₀ < δ₂ :=
    ((le_max_right (dist x x₀) (dist t t₀)).trans_lt hp_ball).trans_le (min_le_right _ _)
  have ht_dist₁ : dist t t₀ < δ₁ :=
    ((le_max_right (dist x x₀) (dist t t₀)).trans_lt hp_ball).trans_le (min_le_left _ _)
  have htime : ‖F (x₀, t) - F p₀ - Ft p₀ * (t - t₀)‖ ≤ (ε / 2) * ‖t - t₀‖ := by
    simpa [x₀, t₀, smul_eq_mul, mul_comm] using hdt_ball ⟨ht_dist₁, ht_mem⟩
  have hspace : ‖F (x, t) - F (x₀, t) - Fx p₀ * (x - x₀)‖ ≤ (ε / 2) * ‖x - x₀‖ := by
    let φ : ℝ → ℝ := fun y ↦ F (y, t) - Fx p₀ * y
    have hφ_deriv : ∀ y ∈ Set.uIcc x₀ x,
        HasDerivWithinAt φ (Fx (y, t) - Fx p₀) (Set.uIcc x₀ x) y := by
      intro y _
      have hd2 : HasDerivAt (fun z : ℝ ↦ Fx p₀ * z) (Fx p₀) y := by
        simpa using (hasDerivAt_id y).const_mul (Fx p₀)
      exact ((hdx (y, t) ⟨Set.mem_univ y, ht_mem⟩).sub hd2).hasDerivWithinAt
    have hφ_bound : ∀ y ∈ Set.uIcc x₀ x, ‖Fx (y, t) - Fx p₀‖ ≤ ε / 2 := by
      intro y hy
      have hy_dist : dist y x₀ < δ₂ :=
        (abs_sub_left_of_mem_uIcc hy).trans_lt (Real.dist_eq x x₀ ▸ hx_dist)
      have hyt_dist : dist (y, t) p₀ < δ₂ := by
        rw [Prod.dist_eq]
        exact max_lt hy_dist ht_dist₂
      rw [← dist_eq_norm]
      exact (hFx_ball ⟨Set.mem_univ y, ht_mem⟩ hyt_dist).le
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ_deriv hφ_bound
      (convex_uIcc x₀ x) Set.left_mem_uIcc Set.right_mem_uIcc
    have hφ_eq : φ x - φ x₀ = F (x, t) - F (x₀, t) - Fx p₀ * (x - x₀) := by
      simp only [φ]
      ring
    rwa [hφ_eq] at hmvt
  have hL : (Fx p₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      ((x, t) - p₀) = Fx p₀ * (x - x₀) + Ft p₀ * (t - t₀) := by
    simp [x₀, t₀, smul_eq_mul]
  have hsplit : F (x, t) - F p₀ - (Fx p₀ * (x - x₀) + Ft p₀ * (t - t₀)) =
      (F (x, t) - F (x₀, t) - Fx p₀ * (x - x₀)) + (F (x₀, t) - F p₀ - Ft p₀ * (t - t₀)) := by
    ring
  rw [hL, hsplit]
  calc
    ‖(F (x, t) - F (x₀, t) - Fx p₀ * (x - x₀)) + (F (x₀, t) - F p₀ - Ft p₀ * (t - t₀))‖
      ≤ ‖F (x, t) - F (x₀, t) - Fx p₀ * (x - x₀)‖ + ‖F (x₀, t) - F p₀ - Ft p₀ * (t - t₀)‖ :=
        norm_add_le _ _
    _ ≤ (ε / 2) * ‖x - x₀‖ + (ε / 2) * ‖t - t₀‖ := add_le_add hspace htime
    _ ≤ (ε / 2) * ‖(x, t) - p₀‖ + (ε / 2) * ‖(x, t) - p₀‖ :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_fst_le ((x, t) - p₀)) (half_pos hε).le)
          (mul_le_mul_of_nonneg_left (norm_snd_le ((x, t) - p₀)) (half_pos hε).le)
    _ = ε * ‖(x, t) - p₀‖ := by ring

private lemma contDiffOn_one_of_partial_derivs_strip
    {T : ℝ} (hT : 0 < T) {F Fx Ft : ℝ × ℝ → ℝ}
    (hFx : ContinuousOn Fx (Set.univ ×ˢ Set.Icc 0 T))
    (hFt : ContinuousOn Ft (Set.univ ×ˢ Set.Icc 0 T))
    (hdx : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T, HasDerivAt (fun y ↦ F (y, p.2)) (Fx p) p.1)
    (hdt : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ F (p.1, r)) (Ft p) (Set.Icc 0 T) p.2) :
    ContDiffOn ℝ 1 F (Set.univ ×ˢ Set.Icc 0 T) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hderiv : ∀ p ∈ S,
      HasFDerivWithinAt F
        (Fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p • ContinuousLinearMap.snd ℝ ℝ ℝ) S p :=
    fun p hp ↦ hasFDerivWithinAt_prod_univ_Icc_of_partials hFx hdx hdt hp
  have hdiff : DifferentiableOn ℝ F S := fun p hp ↦ (hderiv p hp).differentiableWithinAt
  refine contDiffOn_succ_of_fderiv_apply (n := (0 : ℕ∞)) hdiff (by simp) fun v ↦ ?_
  have hcont_v : ContinuousOn (fun p : ℝ × ℝ ↦ Fx p * v.1 + Ft p * v.2) S :=
    (hFx.mul continuousOn_const).add (hFt.mul continuousOn_const)
  refine contDiffOn_zero.mpr (hcont_v.congr fun p hp ↦ ?_)
  rw [(hderiv p hp).fderivWithin (hS p hp)]
  simp [smul_eq_mul]

private lemma nat_succ_mul_pow_le_geometric {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ K r : ℝ, 0 < K ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℕ, (n + 1 : ℝ) * ρ ^ n ≤ K * r ^ n := by
  let r : ℝ := (1 + ρ) / 2
  have hr_gt : ρ < r := by dsimp only [r]; linarith
  have hr0 : 0 < r := hρ0.trans hr_gt
  have hr1 : r < 1 := by dsimp only [r]; linarith
  let δ : ℝ := r / ρ - 1
  have hδ : 0 < δ := by dsimp only [δ]; rw [sub_pos, one_lt_div hρ0]; exact hr_gt
  let K : ℝ := (min 1 δ)⁻¹
  have hm_pos : 0 < min 1 δ := lt_min zero_lt_one hδ
  have hK : 0 < K := inv_pos.mpr hm_pos
  refine ⟨K, r, hK, hr0, hr1, fun n ↦ ?_⟩
  have h1δ : 1 + δ = r / ρ := by dsimp only [δ]; ring
  have h_bern : 1 + (n : ℝ) * δ ≤ (1 + δ) ^ n := one_add_mul_le_pow (by linarith) n
  have h_lin : (n + 1 : ℝ) ≤ K * (1 + (n : ℝ) * δ) := by
    have hmul : min 1 δ * (n + 1 : ℝ) ≤ 1 + (n : ℝ) * δ := by
      calc min 1 δ * (n + 1 : ℝ) = min 1 δ * (n : ℝ) + min 1 δ * 1 := by ring
        _ ≤ δ * (n : ℝ) + 1 * 1 :=
          add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (Nat.cast_nonneg n))
            (mul_le_mul_of_nonneg_right (min_le_left _ _) zero_le_one)
        _ = 1 + (n : ℝ) * δ := by ring
    calc (n + 1 : ℝ) = K * (min 1 δ * (n + 1 : ℝ)) := by
          dsimp only [K]; rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
      _ ≤ K * (1 + (n : ℝ) * δ) := mul_le_mul_of_nonneg_left hmul hK.le
  calc (n + 1 : ℝ) * ρ ^ n
      ≤ (K * (1 + δ) ^ n) * ρ ^ n :=
        mul_le_mul_of_nonneg_right
          (h_lin.trans (mul_le_mul_of_nonneg_left h_bern hK.le)) (pow_nonneg hρ0.le n)
    _ = K * ((r / ρ) ^ n * ρ ^ n) := by rw [h1δ]; ring
    _ = K * r ^ n := by rw [← mul_pow, div_mul_cancel₀ r hρ0.ne']

private lemma picardSeq_limit_contDiffOn {p a b eps R T B₁ : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R) (heps : 0 ≤ eps) (hT : 0 < T) (hB₁ : 0 < B₁)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ}
    (hunif : TendstoUniformlyOn
      (fun n (q : ℝ × ℝ) ↦ picardSeq p a b eps f g n q.1 q.2)
      (Function.uncurry U) atTop (Set.univ ×ˢ Set.Icc 0 T))
    (hsol : IsIntegralDerivSol p a b eps R T f g (fun x t ↦ eps * freeWaveDt f g x t + U x t))
    (hUx_diff : ∀ n : ℕ,
      weightedNorm R a T
        ((fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g (n + 1) z t) x) -
          (fun x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x)) ≤
        ((n + 1 : ℝ) * (max (2⁻¹ : ℝ) (2 ^ (-(p - 1)))) ^ n) * (B₁ * eps ^ p)) :
    ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) := by
  have hp1 : 1 < p := hp
  have hp0 : 0 < p := by linarith
  let ρ : ℝ := max (2⁻¹ : ℝ) (2 ^ (-(p - 1)))
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hρ1 : ρ < 1 := by
    refine max_lt (by norm_num) ?_
    have hlt : (2 : ℝ) ^ (-(p - 1)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa only [Real.rpow_zero] using hlt
  obtain ⟨K, r, hK, hr0, hr1, hpow_geom⟩ := nat_succ_mul_pow_le_geometric hρ0 hρ1
  have hreg := picardSeq_contDiffOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  have hdreg := deriv_picardSeq_continuousOn_and_supp (p := p) (a := a) (b := b) (eps := eps)
    hp1 hT hf hg hf_supp hg_supp
  let Uxn : ℕ → ℝ → ℝ → ℝ := fun n x t ↦ deriv (fun z ↦ picardSeq p a b eps f g n z t) x
  obtain ⟨cw, _, hcw, _, hw_bnds⟩ := charNormWeight_bounds_on_cone (R := R) (a := a) hR hT.le
  let M_step : ℝ := K * cw⁻¹ * (B₁ * eps ^ p)
  have hM_step : 0 ≤ M_step := by positivity
  have hpt_step : ∀ n : ℕ, ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      dist (Uxn n q.1 q.2) (Uxn (n + 1) q.1 q.2) ≤ M_step * r ^ n := by
    intro n ⟨x, t⟩ hq
    rw [Real.dist_eq, abs_sub_comm]
    by_cases hcone : t + R < |x|
    · dsimp only [Uxn]
      rw [(hdreg (n + 1)).2 x t hq.2 hcone, (hdreg n).2 x t hq.2 hcone, sub_zero, abs_zero]
      positivity
    · push Not at hcone
      have hbdd := bddAbove_weightedNorm_set
        (U := Uxn (n + 1) - Uxn n) (a := a) hR hT.le
        ((hdreg (n + 1)).1.sub (hdreg n).1) fun y s hs hy ↦ by
          dsimp only [Pi.sub_apply, Uxn]
          rw [(hdreg (n + 1)).2 y s hs hy, (hdreg n).2 y s hs hy, sub_self]
      have hw_le : cw ≤ charNormWeight R a x t := (hw_bnds (x, t) ⟨hq.2, hcone⟩).1
      have h1 := abs_le_inv_charNormWeight_mul_weightedNorm hR hbdd x hq.2
      have hinv : (charNormWeight R a x t)⁻¹ ≤ cw⁻¹ := inv_anti₀ hcw hw_le
      calc
        |Uxn (n + 1) x t - Uxn n x t|
          ≤ (charNormWeight R a x t)⁻¹ * weightedNorm R a T (Uxn (n + 1) - Uxn n) := h1
        _ ≤ cw⁻¹ * (((n + 1 : ℝ) * ρ ^ n) * (B₁ * eps ^ p)) :=
            mul_le_mul hinv (hUx_diff n) (weightedNorm_nonneg _ _ _ _) (inv_nonneg.mpr hcw.le)
        _ ≤ cw⁻¹ * ((K * r ^ n) * (B₁ * eps ^ p)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hpow_geom n) (by positivity))
              (inv_nonneg.mpr hcw.le)
        _ = M_step * r ^ n := by dsimp only [M_step]; ring
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1r_inv : 0 < (1 - r)⁻¹ := inv_pos.mpr h1r
  have hgeom_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, r ^ i ≤ (1 - r)⁻¹ := by
    intro k
    rw [geom_sum_eq hr1.ne]
    calc (r ^ k - 1) / (r - 1)
        = (1 - r ^ k) / (1 - r) := by
          rw [show r ^ k - 1 = -(1 - r ^ k) by ring, show r - 1 = -(1 - r) by ring, neg_div_neg_eq]
      _ ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr0.le k)) h1r.le
      _ = (1 - r)⁻¹ := one_div _
  have hdist_le : ∀ m n : ℕ, m ≤ n → ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      dist (Uxn m q.1 q.2) (Uxn n q.1 q.2) ≤ (1 - r)⁻¹ * M_step * r ^ m := by
    intro m n hmn q hq
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    calc
      dist (Uxn m q.1 q.2) (Uxn (m + k) q.1 q.2)
        ≤ ∑ i ∈ Finset.range k, dist (Uxn (m + i) q.1 q.2) (Uxn (m + i + 1) q.1 q.2) :=
          dist_le_range_sum_dist (fun i ↦ Uxn (m + i) q.1 q.2) k
      _ ≤ ∑ i ∈ Finset.range k, M_step * r ^ (m + i) :=
          Finset.sum_le_sum fun i _ ↦ hpt_step (m + i) q hq
      _ = (M_step * r ^ m) * ∑ i ∈ Finset.range k, r ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [pow_add]; ring
      _ ≤ (M_step * r ^ m) * (1 - r)⁻¹ :=
          mul_le_mul_of_nonneg_left (hgeom_le k) (by positivity)
      _ = (1 - r)⁻¹ * M_step * r ^ m := by ring
  let C_u : ℝ := (1 - r)⁻¹ * M_step + 1
  have hC_u : 0 < C_u := by dsimp only [C_u]; positivity
  have hcauchy : UniformCauchySeqOn
      (fun n (q : ℝ × ℝ) ↦ Uxn n q.1 q.2) atTop (Set.univ ×ˢ Set.Icc 0 T) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro delta hdelta
    have htend : Tendsto (fun N : ℕ ↦ C_u * r ^ N) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul C_u
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) delta hdelta
    refine ⟨N, fun m hm n hn q hq ↦ ?_⟩
    have hN' : C_u * r ^ N < delta := by
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    rcases le_total m n with hmn | hnm
    · have hpow : r ^ m ≤ r ^ N := pow_le_pow_of_le_one hr0.le hr1.le hm
      calc
        dist (Uxn m q.1 q.2) (Uxn n q.1 q.2)
          ≤ (1 - r)⁻¹ * M_step * r ^ m := hdist_le m n hmn q hq
        _ ≤ (1 - r)⁻¹ * M_step * r ^ N :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg h1r_inv.le hM_step)
        _ ≤ C_u * r ^ N :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_u]; linarith) (pow_nonneg hr0.le N)
        _ < delta := hN'
    · have hpow : r ^ n ≤ r ^ N := pow_le_pow_of_le_one hr0.le hr1.le hn
      rw [dist_comm]
      calc
        dist (Uxn n q.1 q.2) (Uxn m q.1 q.2)
          ≤ (1 - r)⁻¹ * M_step * r ^ n := hdist_le n m hnm q hq
        _ ≤ (1 - r)⁻¹ * M_step * r ^ N :=
            mul_le_mul_of_nonneg_left hpow (mul_nonneg h1r_inv.le hM_step)
        _ ≤ C_u * r ^ N :=
            mul_le_mul_of_nonneg_right (by dsimp only [C_u]; linarith) (pow_nonneg hr0.le N)
        _ < delta := hN'
  obtain ⟨Ux, hUx_def⟩ : ∃ Ux : ℝ × ℝ → ℝ,
      ∀ q : ℝ × ℝ, Ux q = limUnder atTop (fun n ↦ Uxn n q.1 q.2) := ⟨_, fun _ ↦ rfl⟩
  have hunif_dx : TendstoUniformlyOn
      (fun n (q : ℝ × ℝ) ↦ Uxn n q.1 q.2) Ux atTop (Set.univ ×ˢ Set.Icc 0 T) := by
    refine hcauchy.tendstoUniformlyOn_of_tendsto fun q hq ↦ ?_
    simpa only [hUx_def q] using (hcauchy.cauchySeq hq).tendsto_limUnder
  have hUx_cont : ContinuousOn Ux (Set.univ ×ˢ Set.Icc 0 T) :=
    hunif_dx.continuousOn (Filter.Frequently.of_forall fun n ↦ (hdreg n).1)
  have hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) :=
    hunif.continuousOn (Filter.Frequently.of_forall fun n ↦ (hreg n).1.continuousOn)
  have hdx : ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      HasDerivAt (fun y ↦ Function.uncurry U (y, q.2)) (Ux q) q.1 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have hunif_slice : TendstoUniformlyOn
        (fun n (y : ℝ) ↦ Uxn n y t) (fun y ↦ Ux (y, t)) atTop Set.univ := by
      rw [Metric.tendstoUniformlyOn_iff] at hunif_dx ⊢
      intro d hd
      filter_upwards [hunif_dx d hd] with n hn y _
      exact hn (y, t) ⟨Set.mem_univ y, ht⟩
    have hderiv_slice : ∀ᶠ n in atTop, ∀ y : ℝ, y ∈ Set.univ →
        HasDerivAt (fun z ↦ picardSeq p a b eps f g n z t) (Uxn n y t) y := by
      refine Filter.Eventually.of_forall fun n y _ ↦ ?_
      have hline : HasFDerivWithinAt (fun z : ℝ ↦ (z, t))
          ((ContinuousLinearMap.id ℝ ℝ).prod 0) Set.univ y :=
        HasFDerivWithinAt.prodMk (hasFDerivWithinAt_id y Set.univ)
          (hasFDerivWithinAt_const t y Set.univ)
      have hcomp := HasFDerivWithinAt.comp y
        ((hreg n).1.differentiableOn one_ne_zero (y, t) ⟨Set.mem_univ y, ht⟩).hasFDerivWithinAt
        hline (fun z _ ↦ show (z, t) ∈ Set.univ ×ˢ Set.Icc 0 T from ⟨Set.mem_univ z, ht⟩)
      exact (hasDerivWithinAt_univ.mp hcomp.hasDerivWithinAt).differentiableAt.hasDerivAt
    have hlim_slice : ∀ y : ℝ, y ∈ Set.univ →
        Tendsto (fun n ↦ picardSeq p a b eps f g n y t) atTop (𝓝 (U y t)) :=
      fun y _ ↦ hunif.tendsto_at (x := (y, t)) ⟨Set.mem_univ y, ht⟩
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_univ hunif_slice hderiv_slice hlim_slice
      (Set.mem_univ x)
  have hU_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      U x t = duhamelDtOp a b (fun y s ↦ |U y s + eps * freeWaveDt f g y s| ^ p) x t := by
    intro x t ht
    have heq := ((isIntegralDerivSol_iff p a b eps R T f g
      (fun y s ↦ eps * freeWaveDt f g y s + U y s)).mp hsol).2.2 x t ht
    have hcomm : (fun y s ↦ |eps * freeWaveDt f g y s + U y s| ^ p) =
        fun y s ↦ |U y s + eps * freeWaveDt f g y s| ^ p := by
      ext y s; simp only [add_comm]
    rw [hcomm] at heq
    exact add_left_cancel heq
  let v : ℝ → ℝ → ℝ := fun y s ↦ |U y s + eps * freeWaveDt f g y s| ^ p
  let vx : ℝ → ℝ → ℝ := fun y s ↦
    p * (|U y s + eps * freeWaveDt f g y s| ^ (p - 2) * (U y s + eps * freeWaveDt f g y s)) *
      (Ux (y, s) + eps * freeWaveDtx f g y s)
  have hfw_cont := continuousOn_freeWaveDt_strip (T := T) hf.of_succ hg.continuous
  have hfwdx_cont := continuousOn_freeWaveDtx_strip (T := T) hf hg
  have hv_cont : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr hp0.le)).continuousOn.comp
      (hU_cont.add (hfw_cont.const_mul eps)) (fun _ _ ↦ Set.mem_univ _)
  have hvx_cont : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T) := by
    have hV_c : ContinuousOn (Function.uncurry fun y s ↦ U y s + eps * freeWaveDt f g y s)
        (Set.univ ×ˢ Set.Icc 0 T) := hU_cont.add (hfw_cont.const_mul eps)
    have hVx_c : ContinuousOn (Function.uncurry fun y s ↦ Ux (y, s) + eps * freeWaveDtx f g y s)
        (Set.univ ×ˢ Set.Icc 0 T) := hUx_cont.add (hfwdx_cont.const_mul eps)
    exact ((continuous_deriv_abs_rpow_of_one_lt hp1).continuousOn.comp
      hV_c (fun _ _ ↦ Set.mem_univ _)).mul hVx_c
  have hd_v : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y := by
    intro y s hs
    have hd_U : HasDerivAt (fun z ↦ U z s) (Ux (y, s)) y := hdx (y, s) ⟨Set.mem_univ y, hs⟩
    have hd_fw : HasDerivAt (fun z ↦ eps * freeWaveDt f g z s) (eps * freeWaveDtx f g y s) y :=
      (hasDerivAt_freeWaveDt_space hf hg y s).const_mul eps
    exact (hasDerivAt_abs_rpow_of_one_lt hp1 (U y s + eps * freeWaveDt f g y s)).comp
      y (hd_U.add hd_fw)
  let wp : ℝ → ℝ → ℝ :=
    fun y s ↦ v y s * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))
  let wm : ℝ → ℝ → ℝ :=
    fun y s ↦ v y s * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))
  have hwp_cont : ContinuousOn (Function.uncurry wp) (Set.univ ×ˢ Set.Icc 0 T) := by
    have hjb : Continuous (fun q : ℝ × ℝ ↦
        (q.1 / jBracket q.1) * ((q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1))) :=
      (continuous_fst.div ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)
        (fun _ ↦ jBracket_ne_zero _)).mul
        ((continuous_snd.add ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)).div
          ((contDiff_jBracket (n := 0)).continuous.comp
            (continuous_snd.add ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)))
          (fun _ ↦ jBracket_ne_zero _))
    have heq : Function.uncurry wp = fun q : ℝ × ℝ ↦ v q.1 q.2 *
        ((q.1 / jBracket q.1) * ((q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1))) := by
      ext ⟨y, s⟩; simp only [Function.uncurry_apply_pair, wp]; ring
    rw [heq]; exact hv_cont.mul hjb.continuousOn
  have hwm_cont : ContinuousOn (Function.uncurry wm) (Set.univ ×ˢ Set.Icc 0 T) := by
    have hjb : Continuous (fun q : ℝ × ℝ ↦
        (q.1 / jBracket q.1) * ((q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1))) :=
      (continuous_fst.div ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)
        (fun _ ↦ jBracket_ne_zero _)).mul
        ((continuous_snd.sub ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)).div
          ((contDiff_jBracket (n := 0)).continuous.comp
            (continuous_snd.sub ((contDiff_jBracket (n := 0)).continuous.comp continuous_fst)))
          (fun _ ↦ jBracket_ne_zero _))
    have heq : Function.uncurry wm = fun q : ℝ × ℝ ↦ v q.1 q.2 *
        ((q.1 / jBracket q.1) * ((q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1))) := by
      ext ⟨y, s⟩; simp only [Function.uncurry_apply_pair, wm]; ring
    rw [heq]; exact hv_cont.mul hjb.continuousOn
  let Ut : ℝ × ℝ → ℝ := fun q ↦
    v q.1 q.2 * charKernel a b q.1 q.2 + duhamelDxOp a b vx q.1 q.2 -
      (1 + a) * duhamelDxOp (a + 1) b wp q.1 q.2 +
      (1 + b) * duhamelDxOp a (b + 1) wm q.1 q.2
  have hUt_cont : ContinuousOn Ut (Set.univ ×ˢ Set.Icc 0 T) :=
    ((hv_cont.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn).add
      (continuousOn_duhamelDxOp hT.le hvx_cont)).sub
      (continuousOn_const.mul (continuousOn_duhamelDxOp hT.le hwp_cont)) |>.add
      (continuousOn_const.mul (continuousOn_duhamelDxOp hT.le hwm_cont))
  have hdt : ∀ q ∈ Set.univ ×ˢ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ Function.uncurry U (q.1, r)) (Ut q) (Set.Icc 0 T) q.2 := by
    rintro ⟨x, t⟩ ⟨_, ht⟩
    have hd_duh := hasDerivWithinAt_duhamelDtOp_time (a := a) (b := b) hT hv_cont hvx_cont hd_v x ht
    refine hd_duh.congr (fun r hr ↦ ?_) ?_
    · simp only [Function.uncurry_apply_pair]
      exact hU_eq x r hr
    · simp only [Function.uncurry_apply_pair]
      exact hU_eq x t ht
  exact contDiffOn_one_of_partial_derivs_strip hT hUx_cont hUt_cont hdx hdt

end ClassicalRegularity

/-! ### 2. Classical `C²` local existence (`Theorem 2.1`, `1 < p`) -/

section ClassicalExistence

/-- **Theorem 2.1** (`thm:lower-bound` in `arXiv:2211.12295v2`, all exponents `1 < p`):
for compactly supported initial data `(f, g) ∈ C²(ℝ) × C¹(ℝ)` with `tsupport f, tsupport g ⊆`
`[-R, R]` (`1 ≤ R`), there exist `ε₁ > 0` and `c > 0` independent of `ε` such that for every
`0 < ε ≤ ε₁` and every `0 < T` satisfying `WithinLifespanLowerBound p a b eps c T`, there exists a
`C²` classical solution `w` on `ℝ × [0, T]` supported in `|x| ≤ t + R`. -/
theorem exists_classicalWaveSol_within_lifespan {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∃ eps1 c : ℝ, 0 < eps1 ∧ 0 < c ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps1 → 0 < T →
        WithinLifespanLowerBound p a b eps c T →
        ∃ w : ℝ → ℝ → ℝ,
          IsClassicalWaveSol p a b eps T f g w ∧
            ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → w x t = 0 := by
  have hp1 : 1 < p := hp
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  obtain ⟨Mf₁0, hMf₁0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hf.of_succ.continuous_deriv_one.continuousOn
  obtain ⟨Mf₂0, hMf₂0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hf1.continuous_deriv_one.continuousOn
  obtain ⟨Mg₀0, hMg₀0⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨Mg₁0, hMg₁0⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn hg.continuous_deriv_one.continuousOn
  let Mf₁ : ℝ := max Mf₁0 0
  let Mf₂ : ℝ := max Mf₂0 0
  let Mg₀ : ℝ := max Mg₀0 0
  let Mg₁ : ℝ := max Mg₁0 0
  have hMf₁_le : ∀ z : ℝ, |deriv f z| ≤ Mf₁ := by
    intro z
    by_cases hz : z ∈ Set.Icc (-R) R
    · have h1 := hMf₁0 z hz
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hnot : z ∉ tsupport (deriv f) := fun h ↦ hz (tsupport_deriv_subset.trans hf_supp h)
      have hd0 : deriv f z = 0 := Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
      rw [hd0, abs_zero]
      exact le_max_right _ _
  have hMf₂_le : ∀ z : ℝ, |deriv (deriv f) z| ≤ Mf₂ := by
    intro z
    by_cases hz : z ∈ Set.Icc (-R) R
    · have h1 := hMf₂0 z hz
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hnot : z ∉ tsupport (deriv (deriv f)) :=
        fun h ↦ hz ((tsupport_deriv_subset.trans tsupport_deriv_subset).trans hf_supp h)
      have hd0 : deriv (deriv f) z = 0 :=
        Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
      rw [hd0, abs_zero]
      exact le_max_right _ _
  have hMg₀_le : ∀ z : ℝ, |g z| ≤ Mg₀ := by
    intro z
    by_cases hz : z ∈ Set.Icc (-R) R
    · have h1 := hMg₀0 z hz
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hnot : z ∉ tsupport g := fun h ↦ hz (hg_supp h)
      have hg0 : g z = 0 := Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
      rw [hg0, abs_zero]
      exact le_max_right _ _
  have hMg₁_le : ∀ z : ℝ, |deriv g z| ≤ Mg₁ := by
    intro z
    by_cases hz : z ∈ Set.Icc (-R) R
    · have h1 := hMg₁0 z hz
      rw [Real.norm_eq_abs] at h1
      exact h1.trans (le_max_left _ _)
    · have hnot : z ∉ tsupport (deriv g) := fun h ↦ hz (tsupport_deriv_subset.trans hg_supp h)
      have hd0 : deriv g z = 0 := Function.notMem_support.mp fun hs ↦ hnot (subset_tsupport _ hs)
      rw [hd0, abs_zero]
      exact le_max_right _ _
  obtain ⟨M_sm_d, _, B₁, hM_sm_d, _, hB₁, hd_cauchy⟩ :=
    deriv_picardSeq_bound_and_cauchy (p := p) (a := a) (b := b) hp hR
      (le_max_right Mf₁0 0) (le_max_right Mf₂0 0) (le_max_right Mg₀0 0) (le_max_right Mg₁0 0)
  obtain ⟨M_sm_i, _, hM_sm_i, _, hex_i⟩ :=
    exists_integralDerivSol_of_small_lifespan (p := p) (a := a) (b := b) hp1 hR
      (le_max_right Mf₁0 0) (le_max_right Mg₀0 0)
  let M_tot : ℝ := max M_sm_d M_sm_i
  have hM_tot : 0 < M_tot := lt_of_lt_of_le hM_sm_d (le_max_left _ _)
  obtain ⟨eps1, c, heps1, hc, hgrowth⟩ :=
    growth_products_le_one_of_withinLifespanLowerBound (p := p) (a := a) (b := b) hp1 hR hM_tot
  refine ⟨eps1, c, heps1, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
  obtain ⟨hsm_E, hsm_D⟩ := hgrowth heps heps_le hT hwithin
  have hE_pos : 0 < lifespanWeightE p a b R T := lifespanWeightE_pos hp1 hR hT.le
  have hD_pos : 0 < lifespanWeightD a R T := lifespanWeightD_pos hR hT.le
  have hd_E : M_sm_d * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps.le _))
      hE_pos.le).trans hsm_E
  have hd_D : M_sm_d * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg heps.le _))
      hD_pos.le).trans hsm_D
  have hi_E : M_sm_i * eps ^ (p * (p - 1)) * lifespanWeightE p a b R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg heps.le _))
      hE_pos.le).trans hsm_E
  have hi_D : M_sm_i * eps ^ (p - 1) * lifespanWeightD a R T ≤ 1 :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg heps.le _))
      hD_pos.le).trans hsm_D
  obtain ⟨_, _, hUx_diff⟩ := hd_cauchy heps.le hT hd_E hd_D hf hg hf_supp hg_supp
    hMf₁_le hMf₂_le hMg₀_le hMg₁_le
  obtain ⟨U, hsol, hunif, _⟩ := hex_i heps.le hT.le hi_E hi_D hf.of_succ hg.continuous
    hf_supp hg_supp hMf₁_le hMg₀_le
  have hU_cd := picardSeq_limit_contDiffOn hp hR heps.le hT hB₁ hf hg hf_supp hg_supp
    hunif hsol hUx_diff
  have hfw_cd : ContDiff ℝ 1 (Function.uncurry (freeWaveDt f g)) := by
    have heq : Function.uncurry (freeWaveDt f g) =
        fun q : ℝ × ℝ ↦ 2⁻¹ * (deriv f (q.1 + q.2) - deriv f (q.1 - q.2) +
          g (q.1 + q.2) + g (q.1 - q.2)) := by
      ext ⟨x, t⟩; exact freeWaveDt_def f g x t
    rw [heq]
    exact contDiff_const.mul
      ((((hf1.comp (contDiff_fst.add contDiff_snd)).sub
        (hf1.comp (contDiff_fst.sub contDiff_snd))).add
        (hg.comp (contDiff_fst.add contDiff_snd))).add
        (hg.comp (contDiff_fst.sub contDiff_snd)))
  let U_sol : ℝ → ℝ → ℝ := fun x t ↦ eps * freeWaveDt f g x t + U x t
  have hU_sol_cd : ContDiffOn ℝ 1 (Function.uncurry U_sol) (Set.univ ×ˢ Set.Icc 0 T) :=
    (contDiffOn_const.mul hfw_cd.contDiffOn).add hU_cd
  obtain ⟨_, hU_sol_supp, hU_sol_eq⟩ := (isIntegralDerivSol_iff p a b eps R T f g U_sol).mp hsol
  refine ⟨fun x t ↦ (∫ s in (0 : ℝ)..t, U_sol x s) + eps * f x,
    classicalSolution_of_integralDerivSol hp1 hT hf hg hU_sol_cd hU_sol_eq,
    classicalSolution_support_of_integralDerivSol hf_supp hU_sol_supp⟩

/-- **Theorem 2.1** (`thm:lower-bound` in `arXiv:2211.12295v2`, complete statement for all `1 < p`):
for compactly supported initial data `(f, g) ∈ C²(ℝ) × C¹(ℝ)` with `tsupport f, tsupport g ⊆`
`[-R, R]` (`1 ≤ R`), there exist `ε₁ > 0` and `c > 0` independent of `ε` such that for every
`0 < ε ≤ ε₁` and every `0 < T` satisfying `WithinLifespanLowerBound p a b eps c T`, there exist a
cone-supported solution `U` of the derivative integral equation (`IsIntegralDerivSol`) and a `C²`
classical solution `w` (`IsClassicalWaveSol`) supported in `|x| ≤ t + R`. -/
theorem exists_solution_within_lifespan {p a b R : ℝ}
    (hp : 1 < p) (hR : 1 ≤ R)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    (hf_supp : tsupport f ⊆ Set.Icc (-R) R) (hg_supp : tsupport g ⊆ Set.Icc (-R) R) :
    ∃ eps1 c : ℝ, 0 < eps1 ∧ 0 < c ∧
      ∀ {eps T : ℝ}, 0 < eps → eps ≤ eps1 → 0 < T →
        WithinLifespanLowerBound p a b eps c T →
        (∃ U : ℝ → ℝ → ℝ, IsIntegralDerivSol p a b eps R T f g U) ∧
          (∃ w : ℝ → ℝ → ℝ,
            IsClassicalWaveSol p a b eps T f g w ∧
              ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → w x t = 0) := by
  obtain ⟨eps1, c, heps1, hc, hex⟩ :=
    exists_classicalWaveSol_within_lifespan (p := p) (a := a) (b := b) (R := R)
      hp hR hf hg hf_supp hg_supp
  refine ⟨eps1, c, heps1, hc, fun {eps T} heps heps_le hT hwithin ↦ ?_⟩
  obtain ⟨w, hw, hw_supp⟩ := hex heps heps_le hT hwithin
  exact ⟨⟨fun x t ↦ derivWithin (fun s ↦ w x s) (Set.Icc 0 T) t,
    integralDerivSol_of_classicalSolution hp hT hf hg hw hw_supp⟩, ⟨w, hw, hw_supp⟩⟩

end ClassicalExistence

end Papers.arxiv_2211_12295

end
