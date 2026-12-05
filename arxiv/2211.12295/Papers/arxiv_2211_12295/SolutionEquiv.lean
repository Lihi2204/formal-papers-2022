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

public import Papers.arxiv_2211_12295.Calculus

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Power Regularity and Classical-Integral Solution Equivalence

This module proves `C¹` differentiability of `|z|^p` for `1 < p`, establishes `C¹` regularity and
the spatial derivative formula for `duhamelDtOp a b (|U|^p)`, and proves the equivalence between
`C¹` solutions of the derivative integral equation and `C²` classical solutions of the
characteristic-weighted semilinear wave Cauchy problem (`Proposition 2.1`).

## Main declarations

* `Papers.arxiv_2211_12295.hasDerivAt_abs_rpow_of_one_lt`,
  `Papers.arxiv_2211_12295.continuous_deriv_abs_rpow_of_one_lt`: continuous differentiability of
  `z ↦ |z|^p` on `ℝ` for `1 < p`.
* `Papers.arxiv_2211_12295.hasDerivAt_duhamelDtOp_rpow_space`,
  `Papers.arxiv_2211_12295.deriv_duhamelDtOp_rpow_space`,
  `Papers.arxiv_2211_12295.contDiffOn_duhamelDtOp`: `C¹` regularity and spatial derivative of
  `duhamelDtOp a b (|U|^p)` on `ℝ × [0, T]`.
* `Papers.arxiv_2211_12295.classicalSolution_of_integralDerivSol`,
  `Papers.arxiv_2211_12295.classicalSolution_support_of_integralDerivSol`,
  `Papers.arxiv_2211_12295.integralDerivSol_of_classicalSolution`: equivalence between `C¹`
  solutions of the derivative integral equation and `C²` classical solutions of the Cauchy
  problem, including finite-speed support propagation.

## Source correspondence

* Shunsuke Kitamura, "Semilinear wave equations of derivative type with characteristic weights
  in one space dimension", `arXiv:2211.12295v2`, Section 2, Proposition 2.1.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2211_12295

open Filter Function MeasureTheory Set Topology intervalIntegral
open scoped ContDiff

/-! ### 1. Power derivative and `C¹` regularity of `duhamelDtOp` -/

section PowerRegularity

/-- Derivative of `z ↦ |z| ^ p` on `ℝ` for `1 < p`:
`\frac{d}{dz} |z|^p = p |z|^{p - 2} z` everywhere, including at `z = 0`. -/
theorem hasDerivAt_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (fun z : ℝ ↦ |z| ^ p) (p * (|u| ^ (p - 2) * u)) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hneg : HasDerivAt (fun z : ℝ ↦ (-z) ^ p) (p * (-u) ^ (p - 1) * (-1)) u :=
      (HasDerivAt.rpow_const (hasDerivAt_neg u) (Or.inl (by linarith))).congr_deriv (by ring)
    have hev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[𝓝 u] fun z : ℝ ↦ (-z) ^ p := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with z hz
      rw [abs_of_neg hz]
    refine (hneg.congr_of_eventuallyEq hev).congr_deriv ?_
    have hpos : 0 < -u := by linarith
    rw [abs_of_neg hu]
    calc
      p * (-u) ^ (p - 1) * (-1) = -(p * (-u) ^ ((p - 2) + 1)) := by ring_nf
      _ = -(p * ((-u) ^ (p - 2) * (-u) ^ (1 : ℝ))) := by rw [Real.rpow_add hpos]
      _ = p * ((-u) ^ (p - 2) * u) := by rw [Real.rpow_one]; ring
  · simp only [abs_zero, mul_zero]
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hp1 : 0 < p - 1 := by linarith
    have hcont : ContinuousAt (fun z : ℝ ↦ |z| ^ (p - 1)) 0 :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr hp1.le)).continuousAt
    have hlim : Tendsto (fun z : ℝ ↦ |z| ^ (p - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp1.ne'] using hcont.tendsto
    filter_upwards [hlim (Metric.ball_mem_nhds 0 hε)] with z hz
    rw [Set.mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)] at hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · have hz_pos : 0 < |z| := abs_pos.mpr hz0
      calc
        ‖|z| ^ p - |0| ^ p - (z - 0) • (0 : ℝ)‖ = |z| ^ p := by
          rw [sub_zero, smul_zero, sub_zero, abs_zero, Real.zero_rpow (by linarith : p ≠ 0),
            sub_zero, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg z) _)]
        _ = |z| ^ ((p - 1) + 1) := by ring_nf
        _ = |z| ^ (p - 1) * |z| ^ (1 : ℝ) := Real.rpow_add hz_pos _ _
        _ = |z| ^ (p - 1) * |z| := by rw [Real.rpow_one]
        _ ≤ ε * |z| := mul_le_mul_of_nonneg_right hz.le (abs_nonneg z)
        _ = ε * ‖z - 0‖ := by simp
  · have hpos : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * u ^ (p - 1)) u := by
      simpa using (hasDerivAt_id u).rpow_const (Or.inl hu.ne')
    have hev : (fun z : ℝ ↦ |z| ^ p) =ᶠ[𝓝 u] fun z : ℝ ↦ z ^ p := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with z hz
      rw [abs_of_pos hz]
    refine (hpos.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [abs_of_pos hu]
    calc
      p * u ^ (p - 1) = p * u ^ ((p - 2) + 1) := by ring_nf
      _ = p * (u ^ (p - 2) * u ^ (1 : ℝ)) := by rw [Real.rpow_add hu]
      _ = p * (u ^ (p - 2) * u) := by rw [Real.rpow_one]

/-- Continuity of `u ↦ p * (|u| ^ (p - 2) * u)` on `ℝ` for `1 < p`. -/
theorem continuous_deriv_abs_rpow_of_one_lt {p : ℝ} (hp : 1 < p) :
    Continuous (fun u : ℝ ↦ p * (|u| ^ (p - 2) * u)) := by
  have hp1 : 0 ≤ p - 1 := by linarith
  have hp1_ne : p - 1 ≠ 0 := by linarith
  have h1 : ContinuousOn (fun u : ℝ ↦ |u| ^ (p - 2) * u) (Set.Ici 0) := by
    refine ((Real.continuous_rpow_const hp1).continuousOn).congr fun u hu ↦ ?_
    rcases eq_or_lt_of_le hu with rfl | hpos
    · simp [Real.zero_rpow hp1_ne]
    · rw [abs_of_pos hpos]
      calc
        u ^ (p - 2) * u = u ^ (p - 2) * u ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = u ^ ((p - 2) + 1) := (Real.rpow_add hpos (p - 2) 1).symm
        _ = u ^ (p - 1) := by ring_nf
  have h2 : ContinuousOn (fun u : ℝ ↦ |u| ^ (p - 2) * u) (Set.Iic 0) := by
    refine (((Real.continuous_rpow_const hp1).comp continuous_neg).neg.continuousOn).congr
      fun u hu ↦ ?_
    rcases lt_or_eq_of_le hu with hneg | rfl
    · have hpos : 0 < -u := by linarith
      rw [abs_of_neg hneg]
      calc
        (-u) ^ (p - 2) * u = -((-u) ^ (p - 2) * (-u) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = -((-u) ^ ((p - 2) + 1)) := by rw [← Real.rpow_add hpos]
        _ = -((-u) ^ (p - 1)) := by ring_nf
    · simp [Real.zero_rpow hp1_ne]
  have huniv : Continuous (fun u : ℝ ↦ |u| ^ (p - 2) * u) := by
    rw [← continuousOn_univ, ← Set.Ici_union_Iic (a := (0 : ℝ))]
    exact h1.union_of_isClosed h2 isClosed_Ici isClosed_Iic
  exact continuous_const.mul huniv

private lemma hasFDerivWithinAt_prod_univ_Icc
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

private lemma contDiffOn_succ_of_partial_derivs {T : ℝ} (hT : 0 < T) {n : ℕ}
    {F Fx Ft : ℝ × ℝ → ℝ}
    (hFx : ContDiffOn ℝ n Fx (Set.univ ×ˢ Set.Icc 0 T))
    (hFt : ContDiffOn ℝ n Ft (Set.univ ×ˢ Set.Icc 0 T))
    (hdx : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T, HasDerivAt (fun y ↦ F (y, p.2)) (Fx p) p.1)
    (hdt : ∀ p ∈ Set.univ ×ˢ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ F (p.1, r)) (Ft p) (Set.Icc 0 T) p.2) :
    ContDiffOn ℝ (n + 1) F (Set.univ ×ˢ Set.Icc 0 T) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hderiv : ∀ p ∈ S,
      HasFDerivWithinAt F
        (Fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + Ft p • ContinuousLinearMap.snd ℝ ℝ ℝ) S p :=
    fun p hp ↦ hasFDerivWithinAt_prod_univ_Icc hFx.continuousOn hdx hdt hp
  have hdiff : DifferentiableOn ℝ F S := fun p hp ↦ (hderiv p hp).differentiableWithinAt
  refine contDiffOn_succ_of_fderiv_apply hdiff (by simp) fun v ↦ ?_
  have hcont_v : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ Fx p * v.1 + Ft p * v.2) S :=
    (hFx.mul contDiffOn_const).add (hFt.mul contDiffOn_const)
  refine hcont_v.congr fun p hp ↦ ?_
  rw [(hderiv p hp).fderivWithin (hS p hp)]
  simp [smul_eq_mul]

private lemma partial_derivs_of_contDiffOn_one {T : ℝ} (hT : 0 < T)
    {U : ℝ → ℝ → ℝ}
    (hU : ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ U y p.2) p.1) (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ derivWithin (fun r ↦ U p.1 r) (Set.Icc 0 T) p.2)
        (Set.univ ×ˢ Set.Icc 0 T) ∧
      (∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ U z s) (deriv (fun z ↦ U z s) y) y) ∧
      (∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun r ↦ U x r)
          (derivWithin (fun r ↦ U x r) (Set.Icc 0 T) t) (Set.Icc 0 T) t) := by
  let S : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Icc 0 T
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hT)
  have hU_diff : DifferentiableOn ℝ (Function.uncurry U) S := hU.differentiableOn one_ne_zero
  have hDU_cont : ContinuousOn (fderivWithin ℝ (Function.uncurry U) S) S :=
    hU.continuousOn_fderivWithin hS le_rfl
  have hdx_eq : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun z ↦ U z s) (fderivWithin ℝ (Function.uncurry U) S (y, s) (1, 0)) y := by
    intro y s hs
    have hline : HasFDerivWithinAt (fun z : ℝ ↦ (z, s))
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) Set.univ y :=
      HasFDerivWithinAt.prodMk (hasFDerivWithinAt_id y Set.univ)
        (hasFDerivWithinAt_const s y Set.univ)
    have hcomp := HasFDerivWithinAt.comp y
      (hU_diff (y, s) ⟨Set.mem_univ y, hs⟩).hasFDerivWithinAt hline
      (fun z _ ↦ show (z, s) ∈ S from ⟨Set.mem_univ z, hs⟩)
    simpa [Function.comp_def] using hcomp.hasDerivWithinAt
  have hdt_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ U x r)
        (fderivWithin ℝ (Function.uncurry U) S (x, t) (0, 1)) (Set.Icc 0 T) t := by
    intro x t ht
    have hline : HasFDerivWithinAt (fun r : ℝ ↦ (x, r))
        ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) (Set.Icc 0 T) t :=
      HasFDerivWithinAt.prodMk (hasFDerivWithinAt_const x t (Set.Icc 0 T))
        (hasFDerivWithinAt_id t (Set.Icc 0 T))
    have hcomp := HasFDerivWithinAt.comp t
      (hU_diff (x, t) ⟨Set.mem_univ x, ht⟩).hasFDerivWithinAt hline
      (fun r hr ↦ show (x, r) ∈ S from ⟨Set.mem_univ x, hr⟩)
    simpa [Function.comp_def] using hcomp.hasDerivWithinAt
  refine ⟨hU.continuousOn, ?_, ?_, ?_, ?_⟩
  · refine (hDU_cont.clm_apply (continuousOn_const (c := ((1, 0) : ℝ × ℝ)))).congr ?_
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact (hdx_eq x t ht).deriv
  · refine (hDU_cont.clm_apply (continuousOn_const (c := ((0, 1) : ℝ × ℝ)))).congr ?_
    rintro ⟨x, t⟩ ⟨_, ht⟩
    exact (hdt_eq x t ht).derivWithin (uniqueDiffOn_Icc hT t ht)
  · intro y s hs
    have hd := hdx_eq y s hs
    rw [← hd.deriv] at hd
    exact hd
  · intro x t ht
    have hd := hdt_eq x t ht
    rw [← hd.derivWithin (uniqueDiffOn_Icc hT t ht)] at hd
    exact hd

private lemma power_deriv_data_of_contDiffOn {p T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {U : ℝ → ℝ → ℝ}
    (hU : ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun y s ↦ |U y s| ^ p) (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn
        (Function.uncurry fun y s ↦ p * (|U y s| ^ (p - 2) * U y s) * deriv (fun z ↦ U z s) y)
        (Set.univ ×ˢ Set.Icc 0 T) ∧
      (∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
        HasDerivAt (fun z ↦ |U z s| ^ p)
          (p * (|U y s| ^ (p - 2) * U y s) * deriv (fun z ↦ U z s) y) y) := by
  obtain ⟨hU_cont, hUx_cont, _, hUx_deriv, _⟩ := partial_derivs_of_contDiffOn_one hT hU
  have hv : ContinuousOn (Function.uncurry fun y s ↦ |U y s| ^ p) (Set.univ ×ˢ Set.Icc 0 T) :=
    (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn.comp
      hU_cont (fun _ _ ↦ Set.mem_univ _)
  have hvx : ContinuousOn
      (Function.uncurry fun y s ↦ p * (|U y s| ^ (p - 2) * U y s) * deriv (fun z ↦ U z s) y)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuous_deriv_abs_rpow_of_one_lt hp).continuousOn.comp
      hU_cont (fun _ _ ↦ Set.mem_univ _)).mul hUx_cont
  have hd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun z ↦ |U z s| ^ p)
        (p * (|U y s| ^ (p - 2) * U y s) * deriv (fun z ↦ U z s) y) y := by
    intro y s hs
    have hpow : HasDerivAt (fun z : ℝ ↦ |z| ^ p) (p * (|U y s| ^ (p - 2) * U y s)) (U y s) :=
      hasDerivAt_abs_rpow_of_one_lt hp (U y s)
    simpa [Function.comp_def] using HasDerivAt.comp y hpow (hUx_deriv y s hs)
  exact ⟨hv, hvx, hd⟩

/-- Spatial derivative of `duhamelDtOp a b (|U|^p)` on `ℝ × [0, T]` when `1 < p` and
`U` is `C¹` on `ℝ × [0, T]`. -/
theorem hasDerivAt_duhamelDtOp_rpow_space {p a b T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {U : ℝ → ℝ → ℝ}
    (hU : ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ duhamelDtOp a b (fun z s ↦ |U z s| ^ p) y t)
      (p * duhamelDtOp a b
        (fun y s ↦ |U y s| ^ (p - 2) * U y s * deriv (fun z ↦ U z s) y) x t -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y s ↦ |U y s| ^ p * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y s ↦ |U y s| ^ p * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t)
      x := by
  obtain ⟨hv, hvx, hd⟩ := power_deriv_data_of_contDiffOn hp hT hU
  refine (hasDerivAt_duhamelDtOp_space (a := a) (b := b) hv hvx hd x ht).congr_deriv ?_
  have heq : (fun y s ↦ p * (|U y s| ^ (p - 2) * U y s) * deriv (fun z ↦ U z s) y) =
      p • fun y s ↦ |U y s| ^ (p - 2) * U y s * deriv (fun z ↦ U z s) y := by
    ext y s
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, duhamelDtOp_smul]

/-- Explicit `deriv` formula for the spatial derivative of `duhamelDtOp a b (|U|^p)` on
`ℝ × [0, T]` when `1 < p` and `U` is `C¹` on `ℝ × [0, T]`. -/
theorem deriv_duhamelDtOp_rpow_space {p a b T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {U : ℝ → ℝ → ℝ}
    (hU : ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    deriv (fun y ↦ duhamelDtOp a b (fun z s ↦ |U z s| ^ p) y t) x =
      p * duhamelDtOp a b
        (fun y s ↦ |U y s| ^ (p - 2) * U y s * deriv (fun z ↦ U z s) y) x t -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y s ↦ |U y s| ^ p * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y s ↦ |U y s| ^ p * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t :=
  (hasDerivAt_duhamelDtOp_rpow_space hp hT hU x ht).deriv

private lemma continuousOn_duhamelWeights {T : ℝ} {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry fun y r ↦
        v y r * (y / jBracket y) * ((r + jBracket y) / jBracket (r + jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContinuousOn (Function.uncurry fun y r ↦
        v y r * (y / jBracket y) * ((r - jBracket y) / jBracket (r - jBracket y)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
  have hj : Continuous jBracket := (contDiff_jBracket (n := 0)).continuous
  have hjx : Continuous (fun q : ℝ × ℝ ↦ q.1 / jBracket q.1) :=
    continuous_fst.div (hj.comp continuous_fst) (fun _ ↦ jBracket_ne_zero _)
  have hjp : Continuous (fun q : ℝ × ℝ ↦ (q.2 + jBracket q.1) / jBracket (q.2 + jBracket q.1)) :=
    (continuous_snd.add (hj.comp continuous_fst)).div
      (hj.comp (continuous_snd.add (hj.comp continuous_fst))) (fun _ ↦ jBracket_ne_zero _)
  have hjm : Continuous (fun q : ℝ × ℝ ↦ (q.2 - jBracket q.1) / jBracket (q.2 - jBracket q.1)) :=
    (continuous_snd.sub (hj.comp continuous_fst)).div
      (hj.comp (continuous_snd.sub (hj.comp continuous_fst))) (fun _ ↦ jBracket_ne_zero _)
  exact ⟨(hv.mul hjx.continuousOn).mul hjp.continuousOn,
    (hv.mul hjx.continuousOn).mul hjm.continuousOn⟩

private lemma contDiffOn_duhamelOps {p a b T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {U : ℝ → ℝ → ℝ}
    (hU : ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContDiffOn ℝ 1 (Function.uncurry (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)))
        (Set.univ ×ˢ Set.Icc 0 T) ∧
      ContDiffOn ℝ 1 (Function.uncurry (duhamelDxOp a b (fun y s ↦ |U y s| ^ p)))
        (Set.univ ×ˢ Set.Icc 0 T) := by
  let v : ℝ → ℝ → ℝ := fun y s ↦ |U y s| ^ p
  let vx : ℝ → ℝ → ℝ := fun y s ↦ p * (|U y s| ^ (p - 2) * U y s) * deriv (fun z ↦ U z s) y
  let wp : ℝ → ℝ → ℝ :=
    fun y s ↦ v y s * (y / jBracket y) * ((s + jBracket y) / jBracket (s + jBracket y))
  let wm : ℝ → ℝ → ℝ :=
    fun y s ↦ v y s * (y / jBracket y) * ((s - jBracket y) / jBracket (s - jBracket y))
  have hdata := power_deriv_data_of_contDiffOn hp hT hU
  have hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) := hdata.1
  have hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T) := hdata.2.1
  have hd : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y := hdata.2.2
  obtain ⟨hwp, hwm⟩ := continuousOn_duhamelWeights hv
  have hDt_cont : ContinuousOn (Function.uncurry fun q1 q2 ↦
      duhamelDtOp a b vx q1 q2 - (1 + a) * duhamelDtOp (a + 1) b wp q1 q2 +
        (1 + b) * duhamelDtOp a (b + 1) wm q1 q2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuousOn_duhamelDtOp hT.le hvx).sub
      (continuousOn_const.mul (continuousOn_duhamelDtOp hT.le hwp))).add
      (continuousOn_const.mul (continuousOn_duhamelDtOp hT.le hwm))
  have hDx_cont : ContinuousOn (Function.uncurry fun q1 q2 ↦
      duhamelDxOp a b vx q1 q2 - (1 + a) * duhamelDxOp (a + 1) b wp q1 q2 +
        (1 + b) * duhamelDxOp a (b + 1) wm q1 q2)
      (Set.univ ×ˢ Set.Icc 0 T) :=
    ((continuousOn_duhamelDxOp hT.le hvx).sub
      (continuousOn_const.mul (continuousOn_duhamelDxOp hT.le hwp))).add
      (continuousOn_const.mul (continuousOn_duhamelDxOp hT.le hwm))
  have hDt_t_cont : ContinuousOn (Function.uncurry fun q1 q2 ↦
      v q1 q2 * charKernel a b q1 q2 + duhamelDxOp a b vx q1 q2 -
        (1 + a) * duhamelDxOp (a + 1) b wp q1 q2 +
        (1 + b) * duhamelDxOp a (b + 1) wm q1 q2)
      (Set.univ ×ˢ Set.Icc 0 T) := by
    have heq : (Function.uncurry fun q1 q2 ↦
        v q1 q2 * charKernel a b q1 q2 + duhamelDxOp a b vx q1 q2 -
          (1 + a) * duhamelDxOp (a + 1) b wp q1 q2 +
          (1 + b) * duhamelDxOp a (b + 1) wm q1 q2) =
        fun q : ℝ × ℝ ↦ v q.1 q.2 * charKernel a b q.1 q.2 +
          (duhamelDxOp a b vx q.1 q.2 -
            (1 + a) * duhamelDxOp (a + 1) b wp q.1 q.2 +
            (1 + b) * duhamelDxOp a (b + 1) wm q.1 q.2) := by
      ext ⟨q1, q2⟩
      simp only [Function.uncurry_apply_pair]
      ring
    rw [heq]
    exact (hv.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn).add hDx_cont
  exact ⟨contDiffOn_succ_of_partial_derivs hT (contDiffOn_zero.mpr hDt_cont)
      (contDiffOn_zero.mpr hDt_t_cont)
      (fun q hq ↦ hasDerivAt_duhamelDtOp_space hv hvx hd q.1 hq.2)
      (fun q hq ↦ hasDerivWithinAt_duhamelDtOp_time hT hv hvx hd q.1 hq.2),
    contDiffOn_succ_of_partial_derivs hT (contDiffOn_zero.mpr hDx_cont)
      (contDiffOn_zero.mpr hDt_cont)
      (fun q hq ↦ hasDerivAt_duhamelDxOp_space hv hvx hd q.1 hq.2)
      (fun q hq ↦ hasDerivWithinAt_duhamelDxOp_time hT hv hvx hd q.1 hq.2)⟩

/-- Continuous differentiability (`ContDiffOn ℝ 1`) of `duhamelDtOp a b (|U|^p)` on `ℝ × [0, T]`
when `1 < p` and `U` is `C¹` on `ℝ × [0, T]`. -/
theorem contDiffOn_duhamelDtOp {p a b T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {U : ℝ → ℝ → ℝ}
    (hU : ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T)) :
    ContDiffOn ℝ 1 (Function.uncurry (duhamelDtOp a b (fun y s ↦ |U y s| ^ p)))
      (Set.univ ×ˢ Set.Icc 0 T) :=
  (contDiffOn_duhamelOps hp hT hU).1

end PowerRegularity

/-! ### 2. Equivalence between integral derivative solutions and classical solutions -/

section SolutionEquivalence

private lemma contDiffOn_freeWaveDx {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) :
    ContDiff ℝ 1 (Function.uncurry (freeWaveDx f g)) := by
  have hf1 : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hadd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 + p.2) := contDiff_fst.add contDiff_snd
  have hsub : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.1 - p.2) := contDiff_fst.sub contDiff_snd
  have heq : Function.uncurry (freeWaveDx f g) =
      fun p : ℝ × ℝ ↦
        2⁻¹ * (deriv f (p.1 + p.2) + deriv f (p.1 - p.2) + g (p.1 + p.2) - g (p.1 - p.2)) := by
    ext ⟨x, t⟩
    rw [Function.uncurry_apply_pair, freeWaveDx_def]
  rw [heq]
  exact contDiff_const.mul
    ((((hf1.comp hadd).add (hf1.comp hsub)).add (hg.comp hadd)).sub (hg.comp hsub))

private lemma hasDerivAt_freeWaveDt_space {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    HasDerivAt (fun y ↦ freeWaveDt f g y t) (freeWaveDtx f g x t) x := by
  have hfd1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  simp_rw [freeWaveDt_def]
  have h1 := (hfd1 (x + t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)
  have h2 := (hfd1 (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)
  have h3 := (hgd (x + t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)
  have h4 := (hgd (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)
  refine (((h1.sub h2).add h3).add h4).const_mul 2⁻¹ |>.congr_deriv ?_
  rw [freeWaveDtx_def]
  ring

private lemma hasDerivAt_freeWaveDt_time {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    HasDerivAt (fun s ↦ freeWaveDt f g x s) (freeWaveDxx f g x t) t := by
  have hfd1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  simp_rw [freeWaveDt_def]
  have h1 := (hfd1 (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
  have h2 := (hfd1 (x - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub x)
  have h3 := (hgd (x + t)).hasDerivAt.comp t ((hasDerivAt_id t).const_add x)
  have h4 := (hgd (x - t)).hasDerivAt.comp t ((hasDerivAt_id t).const_sub x)
  refine (((h1.sub h2).add h3).add h4).const_mul 2⁻¹ |>.congr_deriv ?_
  rw [freeWaveDxx_def]
  ring

private lemma hasDerivAt_freeWaveDx_space {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g) (x t : ℝ) :
    HasDerivAt (fun y ↦ freeWaveDx f g y t) (freeWaveDxx f g x t) x := by
  have hfd1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
  have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
  simp_rw [freeWaveDx_def]
  have h1 := (hfd1 (x + t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)
  have h2 := (hfd1 (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)
  have h3 := (hgd (x + t)).hasDerivAt.comp x ((hasDerivAt_id x).add_const t)
  have h4 := (hgd (x - t)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const t)
  refine (((h1.add h2).add h3).sub h4).const_mul 2⁻¹ |>.congr_deriv ?_
  rw [freeWaveDxx_def]
  ring

private lemma hasDerivWithinAt_integral_time_add_const {T : ℝ} (hT : 0 < T)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T)) (c : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun r ↦ (∫ s in (0 : ℝ)..r, g s) + c) (g t) (Set.Icc 0 T) t := by
  have hF : ContinuousOn (Function.uncurry fun s (_ : ℝ) ↦ g s) (Set.Icc 0 T ×ˢ Set.Icc 0 T) :=
    hg.comp continuousOn_fst fun _ hq ↦ hq.1
  have hleib := intervalIntegral.hasDerivWithinAt_integral_upper_of_continuousOn
    (A := 0) (B := T) (t₁ := 0) (t₂ := T) (a := 0) (t₀ := t) (s := id) (s' := 1)
    hF continuousOn_const (fun s _ r _ ↦ (hasDerivAt_const r (g s)).hasDerivWithinAt)
    ⟨le_rfl, hT.le⟩ ht eventually_mem_nhdsWithin (hasDerivWithinAt_id t (Set.Icc 0 T))
  refine (hleib.add_const c).congr_deriv ?_
  simp

private lemma hasDerivAt_integral_timeSlice {T : ℝ} {U : ℝ → ℝ → ℝ}
    (hU_c0 : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hUx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ U y p.2) p.1)
      (Set.univ ×ˢ Set.Icc 0 T))
    (hUx_deriv : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T,
      HasDerivAt (fun z ↦ U z s) (deriv (fun z ↦ U z s) y) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..t, U y s)
      (∫ s in (0 : ℝ)..t, deriv (fun z ↦ U z s) x) x := by
  have hmap : ∀ y : ℝ, ContinuousOn (fun s : ℝ ↦ (y, s)) (Set.Icc 0 t) :=
    fun y ↦ (continuous_const.prodMk continuous_id).continuousOn
  have hI_cont : ∀ y : ℝ, ContinuousOn (fun s ↦ U y s) (Set.Icc 0 t) :=
    fun y ↦ hU_c0.comp (hmap y) fun s hs ↦ ⟨Set.mem_univ y, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hUx_box : ContinuousOn (Function.uncurry fun y s ↦ deriv (fun z ↦ U z s) y)
      (Set.Icc (x - 1) (x + 1) ×ˢ Set.Icc 0 t) :=
    hUx_cont.mono fun q hq ↦ ⟨Set.mem_univ q.1, ⟨hq.2.1, hq.2.2.trans ht.2⟩⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hUx_box
  have hUx_slice : ContinuousOn (fun s ↦ deriv (fun z ↦ U z s) x) (Set.Icc 0 t) :=
    hUx_cont.comp (hmap x) fun s hs ↦ ⟨Set.mem_univ x, ⟨hs.1, hs.2.trans ht.2⟩⟩
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := U) (F' := fun y s ↦ deriv (fun z ↦ U z s) y) (bound := fun _ ↦ C)
    (Icc_mem_nhds (show x - 1 < x by linarith) (show x < x + 1 by linarith))
    (Filter.Eventually.of_forall fun y ↦
      ((hI_cont y).mono
        (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le ht.1).subset)).aestronglyMeasurable
        (μ := volume) measurableSet_uIoc)
    ((hI_cont x).intervalIntegrable_of_Icc ht.1)
    ((hUx_slice.mono
      (Set.uIoc_subset_uIcc.trans (Set.uIcc_of_le ht.1).subset)).aestronglyMeasurable
      (μ := volume) measurableSet_uIoc)
    (Filter.Eventually.of_forall fun s hs y hy ↦ by
      rw [Set.uIoc_of_le ht.1] at hs
      exact hC (y, s) ⟨hy, Set.Ioc_subset_Icc_self hs⟩)
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun s hs y _ ↦ by
      rw [Set.uIoc_of_le ht.1] at hs
      exact hUx_deriv y s ⟨hs.1.le, hs.2.trans ht.2⟩)).2

private lemma integral_rayDeriv_eq_duhamelDxOp {a b T : ℝ} (hT : 0 < T) {v vx : ℝ → ℝ → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T))
    (hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T))
    (hd_v : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y)
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ s in (0 : ℝ)..t,
      (duhamelDtOp a b vx x s -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y r ↦ v y r * (y / jBracket y) *
            ((r + jBracket y) / jBracket (r + jBracket y))) x s +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y r ↦ v y r * (y / jBracket y) *
            ((r - jBracket y) / jBracket (r - jBracket y))) x s)) =
      duhamelDxOp a b v x t := by
  let wp : ℝ → ℝ → ℝ :=
    fun y r ↦ v y r * (y / jBracket y) * ((r + jBracket y) / jBracket (r + jBracket y))
  let wm : ℝ → ℝ → ℝ :=
    fun y r ↦ v y r * (y / jBracket y) * ((r - jBracket y) / jBracket (r - jBracket y))
  obtain ⟨hwp, hwm⟩ := continuousOn_duhamelWeights hv
  let ψ : ℝ → ℝ := fun s ↦
    duhamelDtOp a b vx x s - (1 + a) * duhamelDtOp (a + 1) b wp x s +
      (1 + b) * duhamelDtOp a (b + 1) wm x s
  have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
    ((continuousOn_duhamelDtOp_slice hT.le hvx x).sub
      (continuousOn_const.mul (continuousOn_duhamelDtOp_slice hT.le hwp x))).add
      (continuousOn_const.mul (continuousOn_duhamelDtOp_slice hT.le hwm x)) |>.mono
      (Set.Icc_subset_Icc_right ht.2)
  have hdx_cont : ContinuousOn (fun s ↦ duhamelDxOp a b v x s) (Set.Icc 0 t) :=
    (continuousOn_duhamelDxOp hT.le hv).comp (continuous_const.prodMk continuous_id).continuousOn
      fun s hs ↦ ⟨Set.mem_univ x, ⟨hs.1, hs.2.trans ht.2⟩⟩
  have hdx_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun q ↦ duhamelDxOp a b v x q) (ψ s) s := by
    intro s hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.le.trans ht.2⟩
    exact (hasDerivWithinAt_duhamelDxOp_time hT hv hvx hd_v x hsT).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hdx_cont hdx_deriv
    (hψ_cont.intervalIntegrable_of_Icc ht.1), duhamelDxOp_zero_time, sub_zero]

/-- Every `C¹` solution `U` on `ℝ × [0, T]` of the derivative integral equation
`U = eps * freeWaveDt f g + duhamelDtOp a b (|U|^p)` integrates to a `C²` classical solution
`w(x, t) = ∫_0^t U(x, s) ds + eps * f(x)` of the characteristic-weighted semilinear wave
Cauchy problem (`Proposition 2.1`). -/
theorem classicalSolution_of_integralDerivSol {p a b eps T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {U : ℝ → ℝ → ℝ}
    (hU_cont : ContDiffOn ℝ 1 (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T))
    (hU_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      U x t = eps * freeWaveDt f g x t + duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t) :
    IsClassicalWaveSol p a b eps T f g (fun x t ↦ (∫ s in (0 : ℝ)..t, U x s) + eps * f x) := by
  obtain ⟨hU_c0, hUx_cont, _, hUx_deriv, _⟩ := partial_derivs_of_contDiffOn_one hT hU_cont
  let v : ℝ → ℝ → ℝ := fun y s ↦ |U y s| ^ p
  let vx : ℝ → ℝ → ℝ := fun y s ↦ p * (|U y s| ^ (p - 2) * U y s) * deriv (fun z ↦ U z s) y
  have hdata := power_deriv_data_of_contDiffOn hp hT hU_cont
  have hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) := hdata.1
  have hvx : ContinuousOn (Function.uncurry vx) (Set.univ ×ˢ Set.Icc 0 T) := hdata.2.1
  have hd_v : ∀ y : ℝ, ∀ s ∈ Set.Icc 0 T, HasDerivAt (fun z ↦ v z s) (vx y s) y := hdata.2.2
  let w : ℝ → ℝ → ℝ := fun x t ↦ (∫ s in (0 : ℝ)..t, U x s) + eps * f x
  let Wx : ℝ → ℝ → ℝ := fun x t ↦ eps * freeWaveDx f g x t + duhamelDxOp a b v x t
  have hw_dt : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun r ↦ w x r) (U x t) (Set.Icc 0 T) t :=
    fun x t ht ↦ hasDerivWithinAt_integral_time_add_const hT
      (hU_c0.comp (continuousOn_const.prodMk continuousOn_id) fun _ hr ↦ ⟨Set.mem_univ x, hr⟩)
      (eps * f x) ht
  have hw_dx : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      HasDerivAt (fun y ↦ w y t) (Wx x t) x := by
    intro x t ht
    have hint_diff := hasDerivAt_integral_timeSlice hU_c0 hUx_cont hUx_deriv x ht
    have hf_d : HasDerivAt (fun y ↦ eps * f y) (eps * deriv f x) x :=
      (hf.differentiable two_ne_zero x).hasDerivAt.const_mul eps
    refine (hint_diff.add hf_d).congr_deriv ?_
    let ψ : ℝ → ℝ := fun s ↦
      duhamelDtOp a b vx x s -
        (1 + a) * duhamelDtOp (a + 1) b
          (fun y r ↦ v y r * (y / jBracket y) *
            ((r + jBracket y) / jBracket (r + jBracket y))) x s +
        (1 + b) * duhamelDtOp a (b + 1)
          (fun y r ↦ v y r * (y / jBracket y) *
            ((r - jBracket y) / jBracket (r - jBracket y))) x s
    have hUx_eq : ∀ s ∈ Set.Icc 0 t,
        deriv (fun z ↦ U z s) x = eps * freeWaveDtx f g x s + ψ s := by
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have heq_fn : (fun z ↦ U z s) =
          fun z ↦ eps * freeWaveDt f g z s + duhamelDtOp a b v z s :=
        funext fun z ↦ hU_eq z s hsT
      rw [heq_fn]
      have hd_duh := hasDerivAt_duhamelDtOp_space (a := a) (b := b) hv hvx hd_v x hsT
      exact (((hasDerivAt_freeWaveDt_space hf hg x s).const_mul eps).add hd_duh).deriv
    let wp : ℝ → ℝ → ℝ :=
      fun y r ↦ v y r * (y / jBracket y) * ((r + jBracket y) / jBracket (r + jBracket y))
    let wm : ℝ → ℝ → ℝ :=
      fun y r ↦ v y r * (y / jBracket y) * ((r - jBracket y) / jBracket (r - jBracket y))
    obtain ⟨hwp, hwm⟩ := continuousOn_duhamelWeights hv
    have hψ_cont : ContinuousOn ψ (Set.Icc 0 t) :=
      ((continuousOn_duhamelDtOp_slice hT.le hvx x).sub
        (continuousOn_const.mul (continuousOn_duhamelDtOp_slice hT.le hwp x))).add
        (continuousOn_const.mul (continuousOn_duhamelDtOp_slice hT.le hwm x)) |>.mono
        (Set.Icc_subset_Icc_right ht.2)
    have hfdtx_c : Continuous (fun s ↦ freeWaveDtx f g x s) := by
      have hf2 : Continuous (deriv (deriv f)) := hf.deriv'.continuous_deriv_one
      have hg1 : Continuous (deriv g) := hg.continuous_deriv_one
      simp_rw [freeWaveDtx_def]
      exact continuous_const.mul
        ((((hf2.comp (continuous_const.add continuous_id)).sub
          (hf2.comp (continuous_const.sub continuous_id))).add
          (hg1.comp (continuous_const.add continuous_id))).add
          (hg1.comp (continuous_const.sub continuous_id)))
    have hcongr : ∫ s in (0 : ℝ)..t, deriv (fun z ↦ U z s) x =
        ∫ s in (0 : ℝ)..t, (eps * freeWaveDtx f g x s + ψ s) :=
      intervalIntegral.integral_congr fun s hs ↦ hUx_eq s (Set.uIcc_of_le ht.1 ▸ hs)
    have hfdtx_eq : ∫ s in (0 : ℝ)..t, freeWaveDtx f g x s = freeWaveDx f g x t - deriv f x := by
      have hfd1 : Differentiable ℝ (deriv f) := hf.differentiable_deriv_two
      have hgd : Differentiable ℝ g := hg.differentiable one_ne_zero
      have hd_s : ∀ s ∈ Set.uIcc (0 : ℝ) t,
          HasDerivAt (fun r ↦ freeWaveDx f g x r) (freeWaveDtx f g x s) s := by
        intro s _
        simp_rw [freeWaveDx_def]
        have h1 := (hfd1 (x + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add x)
        have h2 := (hfd1 (x - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub x)
        have h3 := (hgd (x + s)).hasDerivAt.comp s ((hasDerivAt_id s).const_add x)
        have h4 := (hgd (x - s)).hasDerivAt.comp s ((hasDerivAt_id s).const_sub x)
        refine (((h1.add h2).add h3).sub h4).const_mul 2⁻¹ |>.congr_deriv ?_
        rw [freeWaveDtx_def]
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_s (hfdtx_c.intervalIntegrable 0 t),
        freeWaveDx_zero_time]
    rw [hcongr, intervalIntegral.integral_add
        ((hfdtx_c.const_mul eps).intervalIntegrable 0 t)
        (hψ_cont.intervalIntegrable_of_Icc ht.1),
      intervalIntegral.integral_const_mul, hfdtx_eq,
      integral_rayDeriv_eq_duhamelDxOp hT hv hvx hd_v x ht]
    simp only [Wx]
    ring
  have hWx_cont1 : ContDiffOn ℝ 1 (Function.uncurry Wx) (Set.univ ×ˢ Set.Icc 0 T) :=
    ((contDiff_const.mul (contDiffOn_freeWaveDx hf hg)).contDiffOn).add
      (contDiffOn_duhamelOps hp hT hU_cont).2
  have hw_c2 : ContDiffOn ℝ 2 (Function.uncurry w) (Set.univ ×ˢ Set.Icc 0 T) :=
    contDiffOn_succ_of_partial_derivs hT hWx_cont1 hU_cont
      (fun p hp_mem ↦ hw_dx p.1 p.2 hp_mem.2) (fun p hp_mem ↦ hw_dt p.1 p.2 hp_mem.2)
  refine ⟨hw_c2, ?_, ?_⟩
  · intro x t ht
    have ht_Icc : t ∈ Set.Icc 0 T := ⟨ht.1.le, ht.2.le⟩
    have hwt_eq : (fun s ↦ deriv (fun r ↦ w x r) s) =ᶠ[𝓝 t] fun s ↦ U x s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact ((hw_dt x s ⟨hs.1.le, hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
    have hU_eq_nhds : (fun s ↦ U x s) =ᶠ[𝓝 t]
        fun s ↦ eps * freeWaveDt f g x s + duhamelDtOp a b v x s := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact hU_eq x s hs
    have hd_dtOp :=
      (hasDerivWithinAt_duhamelDtOp_time (a := a) (b := b) hT hv hvx hd_v x ht_Icc).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hd_dxOp := hasDerivAt_duhamelDxOp_space (a := a) (b := b) hv hvx hd_v x ht_Icc
    let R_rhs : ℝ :=
      duhamelDxOp a b vx x t -
        (1 + a) * duhamelDxOp (a + 1) b
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s + jBracket y) / jBracket (s + jBracket y))) x t +
        (1 + b) * duhamelDxOp a (b + 1)
          (fun y s ↦ v y s * (y / jBracket y) *
            ((s - jBracket y) / jBracket (s - jBracket y))) x t
    have hw_tt : deriv (fun s ↦ deriv (fun r ↦ w x r) s) t =
        eps * freeWaveDxx f g x t + (v x t * charKernel a b x t + R_rhs) := by
      have hd_free := (hasDerivAt_freeWaveDt_time hf hg x t).const_mul eps
      have hd_sum : HasDerivAt (fun s ↦ eps * freeWaveDt f g x s + duhamelDtOp a b v x s)
          (eps * freeWaveDxx f g x t + (v x t * charKernel a b x t + R_rhs)) t :=
        hd_free.add (hd_dtOp.congr_deriv (by dsimp only [R_rhs]; ring))
      rw [hwt_eq.deriv_eq, (hd_sum.congr_of_eventuallyEq hU_eq_nhds).deriv]
    have hwx_eq : deriv (fun y ↦ w y t) = fun y ↦ Wx y t :=
      funext fun y ↦ (hw_dx y t ht_Icc).deriv
    have hw_xx : deriv (deriv (fun y ↦ w y t)) x = eps * freeWaveDxx f g x t + R_rhs := by
      have hd_sum : HasDerivAt (fun y ↦ eps * freeWaveDx f g y t + duhamelDxOp a b v y t)
          (eps * freeWaveDxx f g x t + R_rhs) x :=
        ((hasDerivAt_freeWaveDx_space hf hg x t).const_mul eps).add hd_dxOp
      rw [hwx_eq]
      exact hd_sum.deriv
    have hw_t : deriv (fun s ↦ w x s) t = U x t :=
      ((hw_dt x t ht_Icc).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
    rw [hw_tt, hw_xx, hw_t]
    simp only [v]
    ring
  · intro x
    refine ⟨?_, ?_⟩
    · dsimp only [w]
      simp
    · have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT.le⟩
      rw [(hw_dt x 0 h0).derivWithin (uniqueDiffOn_Icc hT 0 h0), hU_eq x 0 h0,
        freeWaveDt_zero_time, duhamelDtOp_zero_time, add_zero]

/-- Cone support propagation for integrated solutions: if `U` vanishes outside `|x| ≤ t + R`
on `ℝ × [0, T]` and `tsupport f ⊆ [-R, R]`, then `(∫ s in 0..t, U x s) + eps * f x` also
vanishes outside `|x| ≤ t + R`. -/
theorem classicalSolution_support_of_integralDerivSol {eps R T : ℝ}
    {f : ℝ → ℝ} (hf_supp : tsupport f ⊆ Set.Icc (-R) R)
    {U : ℝ → ℝ → ℝ}
    (hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0) :
    ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → (∫ s in (0 : ℝ)..t, U x s) + eps * f x = 0 := by
  intro x t ht hx
  have hf_not : x ∉ tsupport f := by
    intro hmem
    have hIcc := hf_supp hmem
    rw [Set.mem_Icc, ← abs_le] at hIcc
    linarith [ht.1]
  have hf0 : f x = 0 :=
    Function.notMem_support.mp fun hs ↦ hf_not (subset_tsupport f hs)
  have hint0 : ∫ s in (0 : ℝ)..t, U x s = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le ht.1] at hs
    exact hU_supp x s ⟨hs.1, hs.2.trans ht.2⟩ (by linarith [hs.2])
  rw [hint0, hf0, mul_zero, add_zero]

private lemma classicalSolution_integral_rep {p a b eps T : ℝ} (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {u U : ℝ → ℝ → ℝ} (hu : IsClassicalWaveSol p a b eps T f g u)
    (hU : ∀ x t, U x t = derivWithin (fun r ↦ u x r) (Set.Icc 0 T) t)
    (hv : ContinuousOn (Function.uncurry fun y s ↦ |U y s| ^ p) (Set.univ ×ˢ Set.Icc 0 T))
    (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u x t = eps * freeWave f g x t + duhamelOp a b (fun y s ↦ |U y s| ^ p) x t := by
  let v : ℝ → ℝ → ℝ := fun y s ↦ |U y s| ^ p
  let u_time : ℝ → ℝ → ℝ := fun s y ↦ u y s
  let w_time : ℝ → ℝ → ℝ := fun s y ↦ v y s * charKernel a b y s
  have hu_time : ContDiffOn ℝ 2 (Function.uncurry u_time) (Set.Ico 0 T ×ˢ Set.univ) :=
    hu.1.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn
      fun _ hq ↦ ⟨Set.mem_univ _, Set.Ico_subset_Icc_self hq.1⟩
  have hw_time : ContinuousOn (Function.uncurry w_time) (Set.Ico 0 T ×ˢ Set.univ) :=
    (hv.mul (contDiff_charKernel a b (n := 0)).continuous.continuousOn).comp
      (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ hq ↦ ⟨Set.mem_univ _, Set.Ico_subset_Icc_self hq.1⟩
  have hwave : ∀ s ∈ Set.Ioo 0 T, ∀ y : ℝ,
      deriv (fun q ↦ deriv (fun r ↦ u_time r y) q) s =
        deriv (deriv (u_time s)) y + w_time s y := by
    intro s hs y
    have hUs : U y s = deriv (fun r ↦ u y r) s :=
      (hU y s).trans (derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2))
    have hpde := hu.2.1 y s hs
    simp only [u_time, w_time, v]
    rw [hUs]
    linarith
  have hrep_Ico : ∀ r ∈ Set.Ico 0 T,
      u x r = eps * freeWave f g x r + duhamelOp a b v x r := by
    intro r hr
    have hrep := TauCeti.PDE.eq_dAlembert_add_waveDuhamel_of_Ico hu_time hw_time hwave hr x
    have hu0 : u_time 0 = eps • f := by
      ext y
      exact (hu.2.2 y).1
    have hg0 : (fun y ↦ derivWithin (fun s ↦ u_time s y) (Set.Ici 0) 0) = eps • g := by
      ext y
      have hnhds : Set.Icc (0 : ℝ) T ∈ 𝓝[Set.Ici 0] 0 :=
        (Set.Ici_inter_Iic (a := (0 : ℝ)) (b := T)).symm ▸
          inter_mem_nhdsWithin (Set.Ici 0) (Iic_mem_nhds hT)
      have hd_Icc : HasDerivWithinAt (fun s ↦ u y s) (eps * g y) (Set.Icc 0 T) 0 := by
        have h1 : ContDiffOn ℝ 1 (Function.uncurry u) (Set.univ ×ˢ Set.Icc 0 T) :=
          hu.1.of_le one_le_two
        have hdiff0 : DifferentiableWithinAt ℝ (fun s ↦ u y s) (Set.Icc 0 T) 0 :=
          (h1.differentiableOn one_ne_zero (y, 0) ⟨Set.mem_univ y, ⟨le_rfl, hT.le⟩⟩).comp
            (0 : ℝ)
            (differentiableAt_const y |>.prodMk differentiableAt_id).differentiableWithinAt
            (fun s hs ↦ show (y, s) ∈ Set.univ ×ˢ Set.Icc 0 T from ⟨Set.mem_univ y, hs⟩)
        rw [← (hu.2.2 y).2]
        exact hdiff0.hasDerivWithinAt
      exact (hd_Icc.mono_of_mem_nhdsWithin hnhds).derivWithin (uniqueDiffWithinAt_Ici 0)
    have hdal : TauCeti.PDE.dAlembert (eps • f) (eps • g) r x = eps * freeWave f g x r := by
      rw [TauCeti.PDE.dAlembert_def, freeWave_def, TauCeti.PDE.dAlembert_def]
      simp only [Pi.smul_apply, smul_eq_mul, intervalIntegral.integral_const_mul]
      ring
    have hduh : TauCeti.PDE.waveDuhamel w_time r x = duhamelOp a b v x r := by
      rw [duhamelOp_def]
    rwa [hu0, hg0, hdal, hduh] at hrep
  have hmap : ContinuousOn (fun r : ℝ ↦ (x, r)) (Set.Icc 0 T) :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hc1 : ContinuousOn (u x) (Set.Icc 0 T) :=
    hu.1.continuousOn.comp hmap fun r hr ↦ ⟨Set.mem_univ x, hr⟩
  have hdt_c : ContinuousOn (fun r ↦ duhamelDtOp a b v x r) (Set.Icc 0 T) :=
    continuousOn_duhamelDtOp_slice hT.le hv x
  have hdu_c : ContinuousOn (fun r ↦ duhamelOp a b v x r) (Set.Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_Icc
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (μ := volume) hT.le).mp
        (hdt_c.intervalIntegrable_of_Icc hT.le))
    refine hprim.congr fun r hr ↦ ?_
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.1,
      integral_duhamelDtOp_eq_duhamelOp_on hv x hr]
  have hfw_c : Continuous (fun r ↦ freeWave f g x r) :=
    (TauCeti.PDE.contDiff_dAlembert hf hg).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hc2 : ContinuousOn (fun r ↦ eps * freeWave f g x r + duhamelOp a b v x r)
      (Set.Icc 0 T) := (continuousOn_const.mul hfw_c.continuousOn).add hdu_c
  have hclos : Set.Icc 0 T ⊆ closure (Set.Ico 0 T) := by
    rw [closure_Ico hT.ne]
  exact Set.EqOn.of_subset_closure hrep_Ico hc1 hc2 Set.Ico_subset_Icc_self hclos ht

/-- Converse to `classicalSolution_of_integralDerivSol`: if `u` is a `C²` classical solution on
`ℝ × [0, T]` with cone support `|x| ≤ t + R`, then `U(x, t) := ∂_t u(x, t)` satisfies
`IsIntegralDerivSol p a b eps R T f g U`. -/
theorem integralDerivSol_of_classicalSolution {p a b eps R T : ℝ} (hp : 1 < p) (hT : 0 < T)
    {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 1 g)
    {u : ℝ → ℝ → ℝ} (hu : IsClassicalWaveSol p a b eps T f g u)
    (hu_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → u x t = 0) :
    IsIntegralDerivSol p a b eps R T f g
      (fun x t ↦ derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t) := by
  obtain ⟨U, hU_def⟩ : ∃ U : ℝ → ℝ → ℝ,
      ∀ x t, U x t = derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t := ⟨_, fun _ _ ↦ rfl⟩
  have hU_fn : (fun x t ↦ derivWithin (fun s ↦ u x s) (Set.Icc 0 T) t) = U :=
    funext₂ fun x t ↦ (hU_def x t).symm
  rw [hU_fn, isIntegralDerivSol_iff]
  obtain ⟨_, _, hU_cont_raw, _, _⟩ := partial_derivs_of_contDiffOn_one hT (hu.1.of_le one_le_two)
  have hU_cont : ContinuousOn (Function.uncurry U) (Set.univ ×ˢ Set.Icc 0 T) :=
    hU_cont_raw.congr fun q _ ↦ hU_def q.1 q.2
  have hU_supp : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T, t + R < |x| → U x t = 0 := by
    intro x t ht hx
    have hev : (fun s ↦ u x s) =ᶠ[𝓝[Set.Icc 0 T] t] 0 := by
      filter_upwards [inter_mem_nhdsWithin (Set.Icc 0 T)
        ((isOpen_Iio : IsOpen (Set.Iio (|x| - R))).mem_nhds (lt_sub_iff_add_lt.mpr hx))]
        with s hs
      exact hu_supp x s hs.1 (by linarith [Set.mem_Iio.mp hs.2])
    exact (hU_def x t).trans ((hev.derivWithin_eq (hu_supp x t ht hx)).trans (by simp))
  have hU_eq : ∀ x : ℝ, ∀ t ∈ Set.Icc 0 T,
      U x t = eps * freeWaveDt f g x t + duhamelDtOp a b (fun y s ↦ |U y s| ^ p) x t := by
    let v : ℝ → ℝ → ℝ := fun y s ↦ |U y s| ^ p
    have hv : ContinuousOn (Function.uncurry v) (Set.univ ×ˢ Set.Icc 0 T) :=
      (continuous_abs.rpow_const (fun _ ↦ Or.inr (by linarith))).continuousOn.comp
        hU_cont (fun _ _ ↦ Set.mem_univ _)
    intro x t ht
    have hdt_c : ContinuousOn (fun r ↦ duhamelDtOp a b v x r) (Set.Icc 0 T) :=
      continuousOn_duhamelDtOp_slice hT.le hv x
    have hfdt_c : Continuous (fun r ↦ freeWaveDt f g x r) := by
      have hf1 : Continuous (deriv f) := hf.continuous_deriv one_le_two
      have hg0 : Continuous g := hg.continuous
      simp_rw [freeWaveDt_def]
      exact continuous_const.mul
        ((((hf1.comp (continuous_const.add continuous_id)).sub
          (hf1.comp (continuous_const.sub continuous_id))).add
          (hg0.comp (continuous_const.add continuous_id))).add
          (hg0.comp (continuous_const.sub continuous_id)))
    have hint_sum : ContinuousOn
        (fun r ↦ eps * freeWaveDt f g x r + duhamelDtOp a b v x r) (Set.Icc 0 T) :=
      (continuousOn_const.mul hfdt_c.continuousOn).add hdt_c
    have hprim_deriv : HasDerivWithinAt
        (fun r ↦ (∫ s in (0 : ℝ)..r, (eps * freeWaveDt f g x s + duhamelDtOp a b v x s)) +
          eps * f x)
        (eps * freeWaveDt f g x t + duhamelDtOp a b v x t) (Set.Icc 0 T) t :=
      hasDerivWithinAt_integral_time_add_const hT hint_sum (eps * f x) ht
    have hu_eq_int : Set.EqOn (u x)
        (fun r ↦ (∫ s in (0 : ℝ)..r, (eps * freeWaveDt f g x s + duhamelDtOp a b v x s)) +
          eps * f x)
        (Set.Icc 0 T) := by
      intro r hr
      have i1 : IntervalIntegrable (fun s ↦ eps * freeWaveDt f g x s) volume 0 r :=
        (hfdt_c.const_mul eps).intervalIntegrable 0 r
      have i2 : IntervalIntegrable (fun s ↦ duhamelDtOp a b v x s) volume 0 r :=
        (hdt_c.mono (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
      have hrep := classicalSolution_integral_rep hT hf hg hu hU_def hv x hr
      have hsplit : (∫ s in (0 : ℝ)..r, (eps * freeWaveDt f g x s + duhamelDtOp a b v x s)) =
          (∫ s in (0 : ℝ)..r, eps * freeWaveDt f g x s) +
            ∫ s in (0 : ℝ)..r, duhamelDtOp a b v x s :=
        intervalIntegral.integral_add i1 i2
      dsimp only
      rw [hsplit, intervalIntegral.integral_const_mul,
        integral_freeWaveDt_eq_freeWave_sub (hf.of_le one_le_two) hg.continuous x r,
        integral_duhamelDtOp_eq_duhamelOp_on hv x hr, hrep]
      ring
    exact (hU_def x t).trans
      ((hprim_deriv.congr hu_eq_int (hu_eq_int ht)).derivWithin (uniqueDiffOn_Icc hT t ht))
  exact ⟨hU_cont, hU_supp, hU_eq⟩

end SolutionEquivalence

end Papers.arxiv_2211_12295

end
