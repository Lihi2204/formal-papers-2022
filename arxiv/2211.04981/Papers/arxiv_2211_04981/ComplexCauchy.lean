module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talya Eden, Shyam Narayanan, Jakub Tětek,
   "Sampling an Edge in Sublinear Time Exactly and Optimally", arXiv:2211.04981,
   https://arxiv.org/abs/2211.04981. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact

/-!
# Real-Analytic Holomorphic Extension and Discrete Cauchy Series

This module proves that any real-analytic function `f : ℝ → ℝ` on a compact interval `[u, v]`
extends holomorphically to a closed rectangular neighborhood `[u - δ, v + δ] × [-δ, δ] ⊂ ℂ` and
admits a globally convergent discrete Cauchy series
`f(p) = ∑_{j < L} ∑_{k = 0}^∞ A_{j,k} / (ζ_j - p)^{k + 1}` with arbitrary geometric decay rate
`c₀ / 2` and uniform contour separation `|ζ_j - p| ≥ δ`.

## Main results

* `Papers.arxiv_2211_04981.ComplexCauchy.real_analytic_cauchy_series`: discrete Cauchy series
  representation of a real-analytic function on a compact interval `[u, v]`.
-/

public section

open scoped BigOperators ENNReal NNReal Real Interval
open Filter Topology Finset Set Metric MeasureTheory intervalIntegral

namespace Papers.arxiv_2211_04981

namespace ComplexCauchy

/-! ### Part 1: Real-to-complex holomorphic extension on a rectangle -/

private theorem local_complex_extension {f : ℝ → ℝ} {x₀ : ℝ} (hf : AnalyticAt ℝ f x₀) :
    ∃ (ρ : ℝ) (F : ℂ → ℂ), 0 < ρ ∧
      AnalyticOnNhd ℂ F (Metric.ball (x₀ : ℂ) ρ) ∧
      ∀ t ∈ Metric.ball x₀ ρ, F (t : ℂ) = (f t : ℂ) := by
  obtain ⟨p, r, hball⟩ := hf
  have hr_pos : (0 : ℝ≥0∞) < r := hball.r_pos
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt⟩ : ∃ ρ₀ : ℝ≥0, 0 < ρ₀ ∧ (ρ₀ : ℝ≥0∞) < r := by
    rcases ENNReal.lt_iff_exists_nnreal_btwn.mp hr_pos with ⟨ρ₀, h0, hlt⟩
    exact ⟨ρ₀, ENNReal.coe_pos.mp h0, hlt⟩
  let c : ℕ → ℝ := fun n ↦ p n (fun _ ↦ 1)
  let q : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (c n : ℂ))
  have hc_le : ∀ n : ℕ, ‖q n‖ ≤ ‖p n‖ := by
    intro n
    rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
    have h1 := (p n).le_opNorm (fun _ : Fin n ↦ (1 : ℝ))
    simp only [norm_one, Finset.prod_const_one, mul_one] at h1
    exact h1
  have hρ₀_le_p : (ρ₀ : ℝ≥0∞) < p.radius := lt_of_lt_of_le hρ₀_lt hball.r_le
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ n : ℕ, ‖p n‖ * (ρ₀ : ℝ) ^ n ≤ C := by
    have hsumm : Summable fun n : ℕ ↦ ‖p n‖ * (ρ₀ : ℝ) ^ n :=
      p.summable_norm_mul_pow hρ₀_le_p
    obtain ⟨B, hB⟩ := hsumm.tendsto_atTop_zero.bddAbove_range
    exact ⟨B, fun n ↦ hB ⟨n, rfl⟩⟩
  have hq_rad : (ρ₀ : ℝ≥0∞) ≤ q.radius :=
    FormalMultilinearSeries.le_radius_of_bound q C fun n ↦
      le_trans (mul_le_mul_of_nonneg_right (hc_le n) (pow_nonneg ρ₀.2 n)) (hC n)
  have hq_pos : 0 < q.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hρ₀_pos) hq_rad
  let F : ℂ → ℂ := fun z ↦ q.sum (z - (x₀ : ℂ))
  refine ⟨(ρ₀ : ℝ), F, NNReal.coe_pos.mpr hρ₀_pos, ?_, ?_⟩
  · intro z hz
    have hz_mem : z - (x₀ : ℂ) ∈ Metric.eball (0 : ℂ) q.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      have hdist : ‖z - (x₀ : ℂ)‖ < (ρ₀ : ℝ) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h1 : ‖z - (x₀ : ℂ)‖ₑ < (ρ₀ : ℝ≥0∞) := by
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hρ₀_pos)).mpr hdist
      exact lt_of_lt_of_le h1 hq_rad
    have hsum_an : AnalyticAt ℂ q.sum (z - (x₀ : ℂ)) := q.analyticOnNhd _ hz_mem
    have hsub_an : AnalyticAt ℂ (fun w : ℂ ↦ w - (x₀ : ℂ)) z :=
      analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp (g := q.sum) (f := fun w : ℂ ↦ w - (x₀ : ℂ)) hsum_an hsub_an
  · intro t ht
    have hdt : dist t x₀ < (ρ₀ : ℝ) := Metric.mem_ball.mp ht
    have hdt_e : edist t x₀ < r := by
      have h1 : edist t x₀ < (ρ₀ : ℝ≥0∞) := by
        rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (NNReal.coe_pos.mpr hρ₀_pos)).mpr hdt
      exact lt_trans h1 hρ₀_lt
    have hhas := hball.hasSum (y := t - x₀) (by
      rw [Metric.mem_eball, edist_zero_right]
      simpa [eDist_eq_eNorm_sub] using hdt_e)
    have hadd : x₀ + (t - x₀) = t := by ring
    rw [hadd] at hhas
    have hp_eq : ∀ n : ℕ, p n (fun _ ↦ t - x₀) = c n * (t - x₀) ^ n := by
      intro n
      have hsmul : (fun _ : Fin n ↦ t - x₀) = fun _ : Fin n ↦ (t - x₀) • (1 : ℝ) := by
        ext; simp
      rw [hsmul, ContinuousMultilinearMap.map_smul_univ]
      simp [c, mul_comm]
    have hhas' : HasSum (fun n : ℕ ↦ c n * (t - x₀) ^ n) (f t) := by
      simpa [hp_eq] using hhas
    have hhasC : HasSum (fun n : ℕ ↦ ((c n * (t - x₀) ^ n : ℝ) : ℂ)) (f t : ℂ) :=
      Complex.ofRealCLM.hasSum hhas'
    have hq_eq : ∀ n : ℕ, q n (fun _ ↦ (t : ℂ) - (x₀ : ℂ)) = ((c n * (t - x₀) ^ n : ℝ) : ℂ) := by
      intro n
      dsimp [q]
      rw [FormalMultilinearSeries.ofScalars_apply_eq]
      simp [smul_eq_mul]
    dsimp [F, FormalMultilinearSeries.sum]
    simp_rw [hq_eq]
    exact hhasC.tsum_eq

private theorem analytic_rect_extension {u v : ℝ} {f : ℝ → ℝ}
    (huv : u ≤ v) (hf : AnalyticOnNhd ℝ f (Set.Icc u v)) :
    ∃ (δ : ℝ) (F : ℂ → ℂ), 0 < δ ∧
      DifferentiableOn ℂ F (Set.uIcc (u - δ) (v + δ) ×ℂ Set.uIcc (-δ) δ) ∧
      ContinuousOn F (Set.uIcc (u - δ) (v + δ) ×ℂ Set.uIcc (-δ) δ) ∧
      ∀ t ∈ Set.Icc u v, F (t : ℂ) = (f t : ℂ) := by
  have hloc : ∀ x ∈ Set.Icc u v, ∃ ρ : ℝ, ∃ F : ℂ → ℂ, 0 < ρ ∧
      AnalyticOnNhd ℂ F (Metric.ball (x : ℂ) ρ) ∧
      ∀ t ∈ Metric.ball x ρ, F (t : ℂ) = (f t : ℂ) :=
    fun x hx ↦ local_complex_extension (hf x hx)
  choose ρ F hρ_pos hF_an hF_eq using hloc
  have hcov : Set.Icc u v ⊆ ⋃ x : Set.Icc u v, Metric.ball x.1 (ρ x.1 x.2) := by
    intro t ht
    exact Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hρ_pos t ht)⟩
  obtain ⟨S, hS⟩ := isCompact_Icc.elim_finite_subcover
    (fun x : Set.Icc u v ↦ Metric.ball x.1 (ρ x.1 x.2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have hoverlap : ∀ (x₁ x₂ : Set.Icc u v) (z : ℂ),
      z ∈ Metric.ball (x₁.1 : ℂ) (ρ x₁.1 x₁.2) →
      z ∈ Metric.ball (x₂.1 : ℂ) (ρ x₂.1 x₂.2) →
      F x₁.1 x₁.2 z = F x₂.1 x₂.2 z := by
    intro x₁ x₂ z hz₁ hz₂
    set W : Set ℂ := Metric.ball (x₁.1 : ℂ) (ρ x₁.1 x₁.2) ∩ Metric.ball (x₂.1 : ℂ) (ρ x₂.1 x₂.2)
    have hW_conv : Convex ℝ W := (convex_ball _ _).inter (convex_ball _ _)
    have hW_conn : IsPreconnected W := hW_conv.isPreconnected
    have hre1 : |z.re - x₁.1| < ρ x₁.1 x₁.2 := by
      have h1 : ‖z - (x₁.1 : ℂ)‖ < ρ x₁.1 x₁.2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz₁
      have h2 : |z.re - x₁.1| ≤ ‖z - (x₁.1 : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (x₁.1 : ℂ))
      exact lt_of_le_of_lt h2 h1
    have hre2 : |z.re - x₂.1| < ρ x₂.1 x₂.2 := by
      have h1 : ‖z - (x₂.1 : ℂ)‖ < ρ x₂.1 x₂.2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz₂
      have h2 : |z.re - x₂.1| ≤ ‖z - (x₂.1 : ℂ)‖ := by
        simpa [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - (x₂.1 : ℂ))
      exact lt_of_le_of_lt h2 h1
    set z₀ : ℂ := (z.re : ℂ)
    have hz₀_W : z₀ ∈ W := by
      refine ⟨?_, ?_⟩
      · simpa [Metric.mem_ball, dist_eq_norm, z₀, ← Complex.ofReal_sub,
          Complex.norm_real] using hre1
      · simpa [Metric.mem_ball, dist_eq_norm, z₀, ← Complex.ofReal_sub,
          Complex.norm_real] using hre2
    have hF1_W : AnalyticOnNhd ℂ (F x₁.1 x₁.2) W := (hF_an x₁.1 x₁.2).mono Set.inter_subset_left
    have hF2_W : AnalyticOnNhd ℂ (F x₂.1 x₂.2) W := (hF_an x₂.1 x₂.2).mono Set.inter_subset_right
    have hz₀_cl : z₀ ∈ closure ({w : ℂ | F x₁.1 x₁.2 w = F x₂.1 x₂.2 w} \ {z₀}) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      set η := min (ε / 2) (min ((ρ x₁.1 x₁.2 - |z.re - x₁.1|) / 2)
        ((ρ x₂.1 x₂.2 - |z.re - x₂.1|) / 2))
      have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      refine ⟨((z.re + η : ℝ) : ℂ), ⟨?_, ?_⟩, ?_⟩
      · have hm1 : z.re + η ∈ Metric.ball x₁.1 (ρ x₁.1 x₁.2) := by
          rw [Metric.mem_ball, Real.dist_eq]
          have hle : η ≤ (ρ x₁.1 x₁.2 - |z.re - x₁.1|) / 2 :=
            le_trans (min_le_right _ _) (min_le_left _ _)
          calc |z.re + η - x₁.1| = |(z.re - x₁.1) + η| := by ring_nf
            _ ≤ |z.re - x₁.1| + |η| := abs_add_le _ _
            _ = |z.re - x₁.1| + η := by rw [abs_of_pos hη_pos]
            _ < ρ x₁.1 x₁.2 := by linarith
        have hm2 : z.re + η ∈ Metric.ball x₂.1 (ρ x₂.1 x₂.2) := by
          rw [Metric.mem_ball, Real.dist_eq]
          have hle : η ≤ (ρ x₂.1 x₂.2 - |z.re - x₂.1|) / 2 :=
            le_trans (min_le_right _ _) (min_le_right _ _)
          calc |z.re + η - x₂.1| = |(z.re - x₂.1) + η| := by ring_nf
            _ ≤ |z.re - x₂.1| + |η| := abs_add_le _ _
            _ = |z.re - x₂.1| + η := by rw [abs_of_pos hη_pos]
            _ < ρ x₂.1 x₂.2 := by linarith
        change F x₁.1 x₁.2 ((z.re + η : ℝ) : ℂ) = F x₂.1 x₂.2 ((z.re + η : ℝ) : ℂ)
        rw [hF_eq x₁.1 x₁.2 _ hm1, hF_eq x₂.1 x₂.2 _ hm2]
      · intro hmem
        have hEq : ((z.re + η : ℝ) : ℂ) = (z.re : ℂ) := hmem
        have hreal : z.re + η = z.re := Complex.ofReal_injective hEq
        linarith
      · rw [dist_eq_norm]
        have h1 : z₀ - ((z.re + η : ℝ) : ℂ) = ((-η : ℝ) : ℂ) := by
          dsimp [z₀]; push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hη_pos]
        have : η ≤ ε / 2 := min_le_left _ _
        linarith
    exact (hF1_W.eqOn_of_preconnected_of_mem_closure hF2_W hW_conn hz₀_W hz₀_cl) ⟨hz₁, hz₂⟩
  let U : Set ℂ := ⋃ x ∈ S, Metric.ball (x.1 : ℂ) (ρ x.1 x.2)
  classical
  let G : ℂ → ℂ := fun z ↦
    if h : ∃ x ∈ S, z ∈ Metric.ball (x.1 : ℂ) (ρ x.1 x.2) then
      F h.choose.1 h.choose.2 z
    else 0
  have hG_eq_F : ∀ x ∈ S, ∀ z ∈ Metric.ball (x.1 : ℂ) (ρ x.1 x.2), G z = F x.1 x.2 z := by
    intro x hx z hz
    have hex : ∃ y ∈ S, z ∈ Metric.ball (y.1 : ℂ) (ρ y.1 y.2) := ⟨x, hx, hz⟩
    dsimp [G]
    rw [dite_eq_left hex]
    exact hoverlap hex.choose x z hex.choose_spec.2 hz
  have hG_diff : DifferentiableOn ℂ G U := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨x, hx, hzx⟩
    have hdiff_F : DifferentiableAt ℂ (F x.1 x.2) z := (hF_an x.1 x.2 z hzx).differentiableAt
    have hev : G =ᶠ[𝓝 z] F x.1 x.2 :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzx) (hG_eq_F x hx)
    exact (hdiff_F.congr_of_eventuallyEq hev).differentiableWithinAt
  have hG_real : ∀ t ∈ Set.Icc u v, G (t : ℂ) = (f t : ℂ) := by
    intro t ht
    rcases Set.mem_iUnion₂.mp (hS ht) with ⟨x, hx, htx⟩
    have htxC : (t : ℂ) ∈ Metric.ball (x.1 : ℂ) (ρ x.1 x.2) := by
      simpa [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real] using htx
    rw [hG_eq_F x hx (t : ℂ) htxC, hF_eq x.1 x.2 t htx]
  have hrad : ∀ t ∈ Set.Icc u v, ∃ r > 0, Metric.ball (t : ℂ) (2 * r) ⊆ U := by
    intro t ht
    rcases Set.mem_iUnion₂.mp (hS ht) with ⟨x, hx, htx⟩
    have hdist : |t - x.1| < ρ x.1 x.2 := by simpa [Metric.mem_ball, Real.dist_eq] using htx
    refine ⟨(ρ x.1 x.2 - |t - x.1|) / 2, by linarith, fun z hz ↦ ?_⟩
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
    have htxC : ‖(t : ℂ) - (x.1 : ℂ)‖ = |t - x.1| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    calc
      ‖z - (x.1 : ℂ)‖ = ‖(z - (t : ℂ)) + ((t : ℂ) - (x.1 : ℂ))‖ := by ring_nf
      _ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ) - (x.1 : ℂ)‖ := norm_add_le _ _
      _ < 2 * ((ρ x.1 x.2 - |t - x.1|) / 2) + |t - x.1| := by rw [htxC]; linarith
      _ = ρ x.1 x.2 := by ring
  choose rT hrT_pos hrT_sub using hrad
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover
    (fun t : Set.Icc u v ↦ Metric.ball t.1 (rT t.1 t.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun t ht ↦ Set.mem_iUnion.mpr ⟨⟨t, ht⟩, Metric.mem_ball_self (hrT_pos t ht)⟩)
  have hTne : T.Nonempty := by
    rcases Set.mem_iUnion₂.mp (hT ⟨le_rfl, huv⟩) with ⟨t, ht, _⟩
    exact ⟨t, ht⟩
  let rmin : ℝ := T.inf' hTne (fun t ↦ rT t.1 t.2)
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff hTne).mpr fun t _ ↦ hrT_pos t.1 t.2
  let δ : ℝ := rmin / 4
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hrect_sub : Set.uIcc (u - δ) (v + δ) ×ℂ Set.uIcc (-δ) δ ⊆ U := by
    intro z hz
    have hre_mem : z.re ∈ Set.Icc (u - δ) (v + δ) := by
      simpa [Set.uIcc_of_le (by linarith : u - δ ≤ v + δ)] using hz.1
    have him_mem : z.im ∈ Set.Icc (-δ) δ := by
      simpa [Set.uIcc_of_le (by linarith : -δ ≤ δ)] using hz.2
    let p : ℝ := max u (min v z.re)
    have hp_mem : p ∈ Set.Icc u v := ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
    have hre_dist : |z.re - p| ≤ δ := by
      rw [abs_le]
      dsimp [p]
      cases le_total z.re v with
      | inl hzv =>
        rw [min_eq_right hzv]
        cases le_total u z.re with
        | inl huz => rw [max_eq_right huz]; constructor <;> linarith
        | inr hzu => rw [max_eq_left hzu]; constructor <;> linarith [hre_mem.1]
      | inr hvz =>
        rw [min_eq_left hvz, max_eq_right huv]
        constructor <;> linarith [hre_mem.2]
    have him_dist : |z.im| ≤ δ := abs_le.mpr him_mem
    have hzp_le : ‖z - (p : ℂ)‖ ≤ 2 * δ := by
      have h1 : ‖z - (p : ℂ)‖ ≤ |(z - (p : ℂ)).re| + |(z - (p : ℂ)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
        sub_zero] at h1
      linarith
    rcases Set.mem_iUnion₂.mp (hT hp_mem) with ⟨t, ht, hpt⟩
    have hpt_dist : |p - t.1| < rT t.1 t.2 := by simpa [Metric.mem_ball, Real.dist_eq] using hpt
    have hrmin_le : rmin ≤ rT t.1 t.2 := Finset.inf'_le _ ht
    have hzt : z ∈ Metric.ball (t.1 : ℂ) (2 * rT t.1 t.2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hptC : ‖(p : ℂ) - (t.1 : ℂ)‖ = |p - t.1| := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      calc
        ‖z - (t.1 : ℂ)‖ = ‖(z - (p : ℂ)) + ((p : ℂ) - (t.1 : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (p : ℂ)‖ + ‖(p : ℂ) - (t.1 : ℂ)‖ := norm_add_le _ _
        _ < 2 * δ + rT t.1 t.2 := by rw [hptC]; linarith
        _ ≤ 2 * rT t.1 t.2 := by dsimp [δ]; linarith
    exact hrT_sub t.1 t.2 hzt
  exact ⟨δ, G, hδ_pos, hG_diff.mono hrect_sub, (hG_diff.mono hrect_sub).continuousOn, hG_real⟩

/-! ### Part 2: Rectangle Cauchy integral formula -/

private noncomputable def rectBoundary (g : ℂ → ℂ) (a b h : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, g (x + (-h) * Complex.I)) -
  (∫ x : ℝ in a..b, g (x + h * Complex.I)) +
  Complex.I * (∫ y : ℝ in (-h)..h, g (b + y * Complex.I)) -
  Complex.I * (∫ y : ℝ in (-h)..h, g (a + y * Complex.I))

private theorem integral_inv_add_sq {h : ℝ} (hh : 0 < h) (a b : ℝ) :
    ∫ x : ℝ in a..b, h / (x ^ 2 + h ^ 2) = Real.arctan (b / h) - Real.arctan (a / h) := by
  have h1 : ∀ x : ℝ, h / (x ^ 2 + h ^ 2) = h⁻¹ * (1 + (x / h) ^ 2)⁻¹ := by
    intro x; field_simp [hh.ne']; ring
  simp_rw [h1]
  rw [intervalIntegral.integral_const_mul]
  have hcomp := intervalIntegral.integral_comp_mul_add (f := fun t : ℝ ↦ (1 + t ^ 2)⁻¹)
    (a := a) (b := b) (c := h⁻¹) (inv_ne_zero hh.ne') 0
  simp only [add_zero, smul_eq_mul, inv_inv] at hcomp
  have h2 : ∫ x : ℝ in a..b, (1 + (x / h) ^ 2)⁻¹ =
      h * (Real.arctan (b / h) - Real.arctan (a / h)) := by
    have hdiv : ∀ x : ℝ, h⁻¹ * x = x / h := fun x ↦ by ring
    simp_rw [← hdiv]
    rw [hcomp, hdiv a, hdiv b, integral_inv_one_add_sq]
  rw [h2]
  field_simp [hh.ne']

private theorem integral_odd_div_sq (c h : ℝ) :
    ∫ y : ℝ in (-h)..h, y / (c ^ 2 + y ^ 2) = 0 := by
  have hneg : ∫ y : ℝ in (-h)..h, (-y) / (c ^ 2 + (-y) ^ 2) =
      ∫ y : ℝ in (-h)..h, y / (c ^ 2 + y ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ y / (c ^ 2 + y ^ 2))
      (a := -h) (b := h)
    simpa [neg_neg] using this
  have hneg2 : (∫ y : ℝ in (-h)..h, (-y) / (c ^ 2 + (-y) ^ 2)) =
      -(∫ y : ℝ in (-h)..h, y / (c ^ 2 + y ^ 2)) := by
    simp_rw [neg_div, neg_sq]
    exact intervalIntegral.integral_neg
  linarith

private theorem integral_vert_inv {c h : ℝ} (hc : c ≠ 0) :
    ∫ y : ℝ in (-h)..h, ((c : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      ((2 * Real.arctan (h / c) : ℝ) : ℂ) := by
  have hden_pos : ∀ y : ℝ, 0 < c ^ 2 + y ^ 2 := fun y ↦ by nlinarith [sq_pos_of_ne_zero hc]
  have hsplit : ∀ y : ℝ, ((c : ℂ) + (y : ℂ) * Complex.I)⁻¹ =
      ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) + (-Complex.I) * ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) := by
    intro y
    apply Complex.ext
    · simp only [Complex.inv_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.normSq_apply, Complex.add_im, Complex.mul_im, zero_add, Complex.neg_re,
        Complex.neg_im, neg_zero]
      ring
    · simp only [Complex.inv_im, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.normSq_apply, Complex.add_im, Complex.mul_im, zero_add, Complex.neg_re,
        Complex.neg_im, neg_zero]
      ring
  simp_rw [hsplit]
  have hcont1 : Continuous fun y : ℝ ↦ c / (c ^ 2 + y ^ 2) :=
    continuous_const.div (continuous_const.add (continuous_pow 2)) fun y ↦ (hden_pos y).ne'
  have hcont2 : Continuous fun y : ℝ ↦ y / (c ^ 2 + y ^ 2) :=
    continuous_id.div (continuous_const.add (continuous_pow 2)) fun y ↦ (hden_pos y).ne'
  have hint1 : IntervalIntegrable (fun y : ℝ ↦ ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-h) h :=
    (Complex.continuous_ofReal.comp hcont1).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ (-Complex.I) * ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ))
      volume (-h) h :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hcont2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
  have hre_int : ∫ y : ℝ in (-h)..h, ((c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) =
      ((∫ y : ℝ in (-h)..h, c / (c ^ 2 + y ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm (hcont1.intervalIntegrable _ _)
  have him_int : ∫ y : ℝ in (-h)..h, ((y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) =
      ((∫ y : ℝ in (-h)..h, y / (c ^ 2 + y ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm (hcont2.intervalIntegrable _ _)
  rw [hre_int, him_int, integral_odd_div_sq c h, Complex.ofReal_zero, mul_zero, add_zero]
  congr 1
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hpos : 0 < -c := by linarith
    have heq : ∀ y : ℝ, c / (c ^ 2 + y ^ 2) = -((-c) / (y ^ 2 + (-c) ^ 2)) := by
      intro y; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_neg, integral_inv_add_sq hpos (-h) h]
    have h1 : h / (-c) = -(h / c) := by ring
    have h2 : (-h) / (-c) = h / c := by ring
    rw [h1, h2, Real.arctan_neg]; ring
  · have heq : ∀ y : ℝ, c / (c ^ 2 + y ^ 2) = c / (y ^ 2 + c ^ 2) := fun y ↦ by ring
    simp_rw [heq]
    rw [integral_inv_add_sq hc_pos (-h) h, neg_div, Real.arctan_neg]; ring

private theorem rectBoundary_inv_eq {a b h p : ℝ} (hap : a < p) (hpb : p < b) (hh : 0 < h) :
    rectBoundary (fun z ↦ (z - (p : ℂ))⁻¹) a b h = 2 * Real.pi * Complex.I := by
  dsimp [rectBoundary]
  have hden : ∀ x : ℝ, 0 < (x - p) ^ 2 + h ^ 2 := fun x ↦ by nlinarith [sq_pos_of_pos hh]
  have hbot_int : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (-(h : ℂ)) * Complex.I - p)⁻¹)
      volume a b := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_
    have him := congrArg Complex.im h0
    simp at him; linarith
  have htop_int : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) + (h : ℂ) * Complex.I - p)⁻¹)
      volume a b := by
    refine Continuous.intervalIntegrable ?_ _ _
    refine Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_
    have him := congrArg Complex.im h0
    simp at him; linarith
  rw [← intervalIntegral.integral_sub hbot_int htop_int]
  have hhor_eq : ∀ x : ℝ, ((x : ℂ) + (-(h : ℂ)) * Complex.I - p)⁻¹ -
      ((x : ℂ) + (h : ℂ) * Complex.I - p)⁻¹ =
      (2 * Complex.I) * ((h / ((x - p) ^ 2 + h ^ 2) : ℝ) : ℂ) := by
    intro x
    have h1 : (x : ℂ) + (-(h : ℂ)) * Complex.I - p ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have h2 : (x : ℂ) + (h : ℂ) * Complex.I - p ≠ 0 := fun h0 ↦ by
      have him := congrArg Complex.im h0; simp at him; linarith
    have h3 : (((x - p) ^ 2 + h ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (hden x).ne'
    have hprod : ((x : ℂ) + (-(h : ℂ)) * Complex.I - p) * ((x : ℂ) + (h : ℂ) * Complex.I - p) =
        (((x - p) ^ 2 + h ^ 2 : ℝ) : ℂ) := by
      push_cast; linear_combination -(h : ℂ) ^ 2 * Complex.I_sq
    rw [inv_sub_inv h1 h2, hprod]
    push_cast
    field_simp [h3]
    ring
  simp_rw [hhor_eq]
  rw [intervalIntegral.integral_const_mul]
  have hhor_cont : Continuous fun x : ℝ ↦ h / ((x - p) ^ 2 + h ^ 2) :=
    continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
      fun x ↦ (hden x).ne'
  have hhor_real : ∫ x : ℝ in a..b, ((h / ((x - p) ^ 2 + h ^ 2) : ℝ) : ℂ) =
      ((∫ x : ℝ in a..b, h / ((x - p) ^ 2 + h ^ 2) : ℝ) : ℂ) :=
    Complex.ofRealCLM.intervalIntegral_comp_comm (hhor_cont.intervalIntegrable _ _)
  rw [hhor_real]
  have hshift := intervalIntegral.integral_comp_add_right
    (f := fun t : ℝ ↦ h / (t ^ 2 + h ^ 2)) (a := a) (b := b) (-p)
  simp only [← sub_eq_add_neg] at hshift
  rw [hshift, integral_inv_add_sq hh (a - p) (b - p)]
  have hright : ∫ y : ℝ in (-h)..h, ((b : ℂ) + (y : ℂ) * Complex.I - p)⁻¹ =
      ((2 * Real.arctan (h / (b - p)) : ℝ) : ℂ) := by
    have : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * Complex.I - p)⁻¹ =
        (((b - p : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := fun y ↦ by push_cast; ring_nf
    simp_rw [this]
    exact integral_vert_inv (sub_ne_zero.mpr hpb.ne')
  have hleft : ∫ y : ℝ in (-h)..h, ((a : ℂ) + (y : ℂ) * Complex.I - p)⁻¹ =
      ((2 * Real.arctan (h / (a - p)) : ℝ) : ℂ) := by
    have : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * Complex.I - p)⁻¹ =
        (((a - p : ℝ) : ℂ) + (y : ℂ) * Complex.I)⁻¹ := fun y ↦ by push_cast; ring_nf
    simp_rw [this]
    exact integral_vert_inv (sub_ne_zero.mpr hap.ne)
  rw [hright, hleft]
  have hinv_b : Real.arctan (h / (b - p)) = Real.pi / 2 - Real.arctan ((b - p) / h) := by
    have := Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hpb) hh)
    simpa [inv_div] using this
  have hinv_a : Real.arctan (h / (a - p)) = -(Real.pi / 2) - Real.arctan ((a - p) / h) := by
    have h1 := Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hap) hh)
    have hne : a - p ≠ 0 := sub_ne_zero.mpr hap.ne
    have h2 : h / (a - p) = -(((p - a) / h)⁻¹) := by
      rw [inv_div]; field_simp [hh.ne', hne, (sub_pos.mpr hap).ne']; ring
    have h3 : (a - p) / h = -((p - a) / h) := by ring
    rw [h2, Real.arctan_neg, h1, h3, Real.arctan_neg]; ring
  rw [hinv_b, hinv_a]
  push_cast
  ring

private theorem cauchy_rect_formula {F : ℂ → ℂ} {a b h p : ℝ}
    (hap : a < p) (hpb : p < b) (hh : 0 < h)
    (hdiff : DifferentiableOn ℂ F (Set.uIcc a b ×ℂ Set.uIcc (-h) h)) :
    rectBoundary (fun z ↦ F z / (z - (p : ℂ))) a b h = 2 * Real.pi * Complex.I * F p := by
  have hab : a ≤ b := le_of_lt (lt_trans hap hpb)
  have hp_int : (p : ℂ) ∈ Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-h) h) (max (-h) h) := by
    rw [min_eq_left hab, max_eq_right hab, min_eq_left (by linarith), max_eq_right (by linarith)]
    exact ⟨⟨hap, hpb⟩, ⟨by simp [hh], by simp [hh]⟩⟩
  have hopen_int : IsOpen (Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-h) h) (max (-h) h)) :=
    isOpen_Ioo.reProdIm isOpen_Ioo
  have hint_sub : Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-h) h) (max (-h) h) ⊆
      Set.uIcc a b ×ℂ Set.uIcc (-h) h :=
    fun _ hz ↦ ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩
  have hFp_diff : DifferentiableAt ℂ F p :=
    hdiff.differentiableAt (Filter.mem_of_superset (hopen_int.mem_nhds hp_int) hint_sub)
  classical
  let g : ℂ → ℂ := fun z ↦ if z = p then deriv F p else (F z - F p) / (z - p)
  have hg_cont : ContinuousOn g (Set.uIcc a b ×ℂ Set.uIcc (-h) h) := by
    intro z hz
    by_cases hzp : z = p
    · subst hzp
      have hd := hFp_diff.hasDerivAt
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hslope : ContinuousAt g (p : ℂ) := by
        rw [ContinuousAt, Metric.tendsto_nhds_nhds]
        have hd' := Metric.tendsto_nhdsWithin_nhds.mp hd
        intro ε hε
        obtain ⟨δ', hδ', hball⟩ := hd' ε hε
        refine ⟨δ', hδ', fun w hw ↦ ?_⟩
        by_cases hwp : w = (p : ℂ)
        · subst hwp; simp [g, hε]
        · have h1 := hball hwp hw
          simpa [g, hwp, slope_def_field] using h1
      exact hslope.continuousWithinAt
    · have hF_cont : ContinuousWithinAt F (Set.uIcc a b ×ℂ Set.uIcc (-h) h) z :=
        hdiff.continuousOn z hz
      have hdiv_cont : ContinuousWithinAt (fun w ↦ (F w - F p) / (w - p))
          (Set.uIcc a b ×ℂ Set.uIcc (-h) h) z :=
        (hF_cont.sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzp)
      have hev : g =ᶠ[𝓝[Set.uIcc a b ×ℂ Set.uIcc (-h) h] z] fun w ↦ (F w - F p) / (w - p) :=
        Filter.eventually_of_mem
          (nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzp))
          (fun w hw ↦ ite_eq_right hw)
      exact hdiv_cont.congr_of_eventuallyEq hev (ite_eq_right hzp)
  have hg_diff : ∀ z ∈ (Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-h) h) (max (-h) h)) \
      {(p : ℂ)}, DifferentiableAt ℂ g z := by
    intro z hz
    have hzp : z ≠ (p : ℂ) := hz.2
    have hFz : DifferentiableAt ℂ F z :=
      hdiff.differentiableAt (Filter.mem_of_superset (hopen_int.mem_nhds hz.1) hint_sub)
    have hdiv : DifferentiableAt ℂ (fun w ↦ (F w - F p) / (w - p)) z :=
      (hFz.sub (differentiableAt_const _)).div
        (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hzp)
    have hev : g =ᶠ[𝓝 z] fun w ↦ (F w - F p) / (w - p) :=
      Filter.eventually_of_mem (isOpen_ne.mem_nhds hzp) (fun w hw ↦ ite_eq_right hw)
    exact hdiv.congr_of_eventuallyEq hev
  have hzero := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    g (⟨a, -h⟩ : ℂ) (⟨b, h⟩ : ℂ) {(p : ℂ)} (Set.countable_singleton _)
    (by simpa using hg_cont) (by simpa using hg_diff)
  simp only [smul_eq_mul, Complex.ofReal_neg] at hzero
  have hzero' : rectBoundary g a b h = 0 := by
    dsimp [rectBoundary]; exact hzero
  have hsub_side : ∀ (z₀ v : ℂ) (s t : ℝ),
      (∀ u ∈ Set.uIcc s t, z₀ + (u : ℂ) * v ≠ (p : ℂ)) →
      (∀ u ∈ Set.uIcc s t, z₀ + (u : ℂ) * v ∈ Set.uIcc a b ×ℂ Set.uIcc (-h) h) →
      (∫ u : ℝ in s..t, g (z₀ + (u : ℂ) * v)) =
        (∫ u : ℝ in s..t, F (z₀ + (u : ℂ) * v) / (z₀ + (u : ℂ) * v - p)) -
        F p * (∫ u : ℝ in s..t, (z₀ + (u : ℂ) * v - p)⁻¹) := by
    intro z₀ v s t hne hmem
    have hcongr : Set.EqOn (fun u : ℝ ↦ g (z₀ + (u : ℂ) * v))
        (fun u : ℝ ↦ F (z₀ + (u : ℂ) * v) / (z₀ + (u : ℂ) * v - p) -
          F p * (z₀ + (u : ℂ) * v - p)⁻¹) (Set.uIcc s t) := by
      intro u hu
      dsimp [g]
      rw [ite_eq_right (hne u hu), sub_div, div_eq_mul_inv (F p)]
    rw [intervalIntegral.integral_congr hcongr]
    have hcont_line : ContinuousOn (fun u : ℝ ↦ z₀ + (u : ℂ) * v) (Set.uIcc s t) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    have hintF : IntervalIntegrable
        (fun u : ℝ ↦ F (z₀ + (u : ℂ) * v) / (z₀ + (u : ℂ) * v - p)) volume s t := by
      refine ContinuousOn.intervalIntegrable ?_
      exact (hdiff.continuousOn.comp hcont_line hmem).div
        (hcont_line.sub continuousOn_const) (fun u hu ↦ sub_ne_zero.mpr (hne u hu))
    have hintInv : IntervalIntegrable
        (fun u : ℝ ↦ F p * (z₀ + (u : ℂ) * v - p)⁻¹) volume s t := by
      refine ContinuousOn.intervalIntegrable ?_
      exact continuousOn_const.mul
        ((hcont_line.sub continuousOn_const).inv₀ fun u hu ↦ sub_ne_zero.mpr (hne u hu))
    rw [intervalIntegral.integral_sub hintF hintInv, intervalIntegral.integral_const_mul]
  have h1 := hsub_side ((-(h : ℂ)) * Complex.I) 1 a b
    (fun x _ h0 ↦ by have him := congrArg Complex.im h0; simp at him; linarith)
    (fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩)
  have h2 := hsub_side ((h : ℂ) * Complex.I) 1 a b
    (fun x _ h0 ↦ by have him := congrArg Complex.im h0; simp at him; linarith)
    (fun x hx ↦ ⟨by simpa using hx, by simp [Set.right_mem_uIcc]⟩)
  have h3 := hsub_side b Complex.I (-h) h
    (fun y _ h0 ↦ by have hre := congrArg Complex.re h0; simp at hre; linarith)
    (fun y hy ↦ ⟨by simp [Set.right_mem_uIcc], by simpa using hy⟩)
  have h4 := hsub_side a Complex.I (-h) h
    (fun y _ h0 ↦ by have hre := congrArg Complex.re h0; simp at hre; linarith)
    (fun y hy ↦ ⟨by simp [Set.left_mem_uIcc], by simpa using hy⟩)
  have hcomm1 : ∀ x : ℝ, (x : ℂ) + (-(h : ℂ)) * Complex.I = (-(h : ℂ)) * Complex.I + (x : ℂ) * 1 :=
    fun x ↦ by ring
  have hcomm2 : ∀ x : ℝ, (x : ℂ) + (h : ℂ) * Complex.I = (h : ℂ) * Complex.I + (x : ℂ) * 1 :=
    fun x ↦ by ring
  have hsplit : rectBoundary g a b h =
      rectBoundary (fun z ↦ F z / (z - (p : ℂ))) a b h -
        F p * rectBoundary (fun z ↦ (z - (p : ℂ))⁻¹) a b h := by
    dsimp [rectBoundary]
    simp_rw [hcomm1, hcomm2]
    rw [h1, h2, h3, h4]
    ring
  rw [hsplit, rectBoundary_inv_eq hap hpb hh] at hzero'
  linear_combination hzero'

/-! ### Part 3: Segment power series and uniform subdivision -/

private theorem segment_cauchy_series {F : ℂ → ℂ} {m h : ℂ} {δ s M_F : ℝ}
    (hδ : 0 < δ) (hs : 0 < s) (hsδ : s ≤ δ / 2) (hh : ‖h‖ ≤ s)
    (hcont : ContinuousOn (fun t : ℝ ↦ F (m + (t : ℂ) * h)) (Set.Icc (-1 : ℝ) 1))
    (hbound : ∀ t : ℝ, t ∈ Set.Icc (-1 : ℝ) 1 → ‖F (m + (t : ℂ) * h)‖ ≤ M_F) (hMF : 0 ≤ M_F) :
    let A : ℕ → ℂ := fun k ↦
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ in (-1 : ℝ)..1, F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k
    (∀ k : ℕ, ‖A k‖ ≤ (M_F * s / Real.pi) * s ^ k) ∧
    (∀ p : ℝ, δ ≤ ‖m - (p : ℂ)‖ →
      (2 * Real.pi * Complex.I)⁻¹ *
        (∫ t : ℝ in (-1 : ℝ)..1, F (m + (t : ℂ) * h) * h / (m + (t : ℂ) * h - (p : ℂ))) =
        ∑' k : ℕ, A k / (m - (p : ℂ)) ^ (k + 1)) := by
  intro A
  constructor
  · intro k
    have hnorm_int : ‖∫ t : ℝ in (-1 : ℝ)..1,
        F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k‖ ≤ (M_F * s * s ^ k) * 2 := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
        (C := M_F * s * s ^ k) (f := fun t : ℝ ↦ F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k)
        (fun t ht ↦ by
          have htI : t ∈ Set.Icc (-1 : ℝ) 1 := by
            rw [Set.uIoc_of_le (by norm_num)] at ht; exact Set.Ioc_subset_Icc_self ht
          have ht1 : |t| ≤ 1 := abs_le.mpr htI
          have hth : ‖-(t : ℂ) * h‖ ≤ s := by
            rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
            exact le_trans (mul_le_mul_of_nonneg_right ht1 (norm_nonneg h)) (by simpa using hh)
          calc
            ‖F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k‖
                = ‖F (m + (t : ℂ) * h)‖ * ‖h‖ * ‖-(t : ℂ) * h‖ ^ k := by
                  rw [norm_mul, norm_mul, norm_pow]
            _ ≤ M_F * s * s ^ k :=
                  mul_le_mul (mul_le_mul (hbound t htI) hh (norm_nonneg _) hMF)
                    (pow_le_pow_left₀ (norm_nonneg _) hth k) (by positivity) (by positivity))
      rw [show |(1 : ℝ) - (-1)| = 2 by norm_num] at hle
      exact hle
    dsimp [A]
    rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      (2 * Real.pi)⁻¹ * ‖∫ t : ℝ in (-1 : ℝ)..1,
          F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k‖
          ≤ (2 * Real.pi)⁻¹ * ((M_F * s * s ^ k) * 2) :=
            mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = (M_F * s / Real.pi) * s ^ k := by field_simp [Real.pi_pos.ne']
  · intro p hp
    have hmp_ne : m - (p : ℂ) ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hp; linarith
    have hq_norm : ∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖-(t : ℂ) * h / (m - (p : ℂ))‖ ≤ 1 / 2 := by
      intro t ht
      have ht1 : |t| ≤ 1 := abs_le.mpr ht
      rw [norm_div, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      calc
        |t| * ‖h‖ / ‖m - (p : ℂ)‖ ≤ 1 * s / δ :=
          div_le_div₀ (by positivity) (mul_le_mul ht1 hh (norm_nonneg _) zero_le_one) hδ hp
        _ = s / δ := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hδ]; linarith
    have hptwise : ∀ t ∈ Set.Ioc (-1 : ℝ) 1,
        F (m + (t : ℂ) * h) * h / (m + (t : ℂ) * h - (p : ℂ)) =
          ∑' k : ℕ, (F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k) / (m - (p : ℂ)) ^ (k + 1) := by
      intro t ht
      have hlt : ‖-(t : ℂ) * h / (m - (p : ℂ))‖ < 1 :=
        lt_of_le_of_lt (hq_norm t (Set.Ioc_subset_Icc_self ht)) (by norm_num)
      have hgeom := tsum_geometric_of_norm_lt_one hlt
      have hdenom : 1 - (-(t : ℂ) * h / (m - (p : ℂ))) =
          (m + (t : ℂ) * h - (p : ℂ)) / (m - (p : ℂ)) := by
        field_simp [hmp_ne]; ring
      rw [hdenom, inv_div] at hgeom
      calc
        F (m + (t : ℂ) * h) * h / (m + (t : ℂ) * h - (p : ℂ))
            = (F (m + (t : ℂ) * h) * h / (m - (p : ℂ))) *
                ((m - (p : ℂ)) / (m + (t : ℂ) * h - (p : ℂ))) := by
              field_simp [hmp_ne]
        _ = (F (m + (t : ℂ) * h) * h / (m - (p : ℂ))) *
              ∑' k : ℕ, (-(t : ℂ) * h / (m - (p : ℂ))) ^ k := by rw [hgeom]
        _ = ∑' k : ℕ, (F (m + (t : ℂ) * h) * h / (m - (p : ℂ))) *
              (-(t : ℂ) * h / (m - (p : ℂ))) ^ k := tsum_mul_left.symm
        _ = ∑' k : ℕ, (F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k) /
              (m - (p : ℂ)) ^ (k + 1) := by
              refine tsum_congr fun k ↦ ?_
              rw [div_pow, pow_succ]; field_simp [hmp_ne]
    set μ : Measure ℝ := volume.restrict (Set.Ioc (-1 : ℝ) 1)
    have hμ_fin : IsFiniteMeasure μ := by
      dsimp [μ]; infer_instance
    set G : ℕ → ℝ → ℂ := fun k t ↦
      (F (m + (t : ℂ) * h) * h * (-(t : ℂ) * h) ^ k) / (m - (p : ℂ)) ^ (k + 1)
    have hG_int : ∀ k : ℕ, Integrable (G k) μ := by
      intro k
      have hcont_k : ContinuousOn (G k) (Set.Icc (-1 : ℝ) 1) := by
        refine ((hcont.mul continuousOn_const).mul ?_).div_const _
        exact ((continuous_neg.comp Complex.continuous_ofReal).mul continuous_const).pow k
          |>.continuousOn
      exact (hcont_k.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hG_norm_le : ∀ k : ℕ, ∫ t, ‖G k t‖ ∂μ ≤ (2 * M_F * s / δ) * (1 / 2 : ℝ) ^ k := by
      intro k
      have hpt : ∀ᵐ t ∂μ, ‖G k t‖ ≤ (M_F * s / δ) * (1 / 2 : ℝ) ^ k := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have htI := Set.Ioc_subset_Icc_self ht
        have hq := hq_norm t htI
        have hrewrite : G k t = (F (m + (t : ℂ) * h) * h / (m - (p : ℂ))) *
            (-(t : ℂ) * h / (m - (p : ℂ))) ^ k := by
          dsimp [G]; rw [div_pow, pow_succ]; field_simp [hmp_ne]
        rw [hrewrite, norm_mul, norm_div, norm_mul, norm_pow]
        exact mul_le_mul
          (div_le_div₀ (by positivity)
            (mul_le_mul (hbound t htI) hh (norm_nonneg _) hMF) hδ hp)
          (pow_le_pow_left₀ (norm_nonneg _) hq k) (by positivity) (by positivity)
      have h1 := MeasureTheory.integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
        (integrable_const _) hpt
      rw [MeasureTheory.integral_const] at h1
      have hvol : μ.real Set.univ = 2 := by
        simp [μ, Measure.real, Real.volume_Ioc]; norm_num
      rw [smul_eq_mul, hvol] at h1
      have h2 : 2 * (M_F * s / δ * (1 / 2 : ℝ) ^ k) = 2 * M_F * s / δ * (1 / 2 : ℝ) ^ k := by ring
      linarith
    have hG_sum : Summable fun k : ℕ ↦ ∫ t, ‖G k t‖ ∂μ :=
      Summable.of_nonneg_of_le (fun k ↦ MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _)
        hG_norm_le ((summable_geometric_two).mul_left _)
    have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
    have hleft_eq : ∫ t : ℝ in (-1 : ℝ)..1,
        F (m + (t : ℂ) * h) * h / (m + (t : ℂ) * h - (p : ℂ)) =
        ∫ t, ∑' k : ℕ, G k t ∂μ := by
      rw [intervalIntegral.integral_of_le (by norm_num)]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hptwise
    rw [hleft_eq, ← hswap, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    dsimp [A, G]
    rw [intervalIntegral.integral_of_le (by norm_num), MeasureTheory.integral_div]
    ring

private theorem interval_subdivide {g : ℝ → ℂ} {a b : ℝ} {N : ℕ} (hN : 0 < N)
    (hcont : ContinuousOn g (Set.uIcc a b)) :
    let step : ℝ := (b - a) / N
    ∫ x : ℝ in a..b, g x =
      ∑ i : Fin N, ∫ t : ℝ in (-1 : ℝ)..1,
        (step / 2 : ℂ) * g (a + ((i : ℝ) + 1 / 2) * step + t * (step / 2)) := by
  intro step
  let pts : ℕ → ℝ := fun k ↦ a + (k : ℝ) * step
  have hpts0 : pts 0 = a := by simp [pts]
  have hptsN : pts N = b := by
    dsimp [pts, step]
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hNne]; ring
  have hpts_sub : ∀ k < N, Set.uIcc (pts k) (pts (k + 1)) ⊆ Set.uIcc a b := by
    intro k hk x hx
    have hstep_sign : (a ≤ b → 0 ≤ step) ∧ (b ≤ a → step ≤ 0) :=
      ⟨fun hab ↦ div_nonneg (sub_nonneg.mpr hab) (by positivity),
       fun hba ↦ div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hba) (by positivity)⟩
    rcases le_total a b with hab | hba
    · have hs0 := hstep_sign.1 hab
      rw [Set.uIcc_of_le hab]
      have hk_le : pts k ≤ pts (k + 1) := by dsimp [pts]; push_cast; nlinarith
      rw [Set.uIcc_of_le hk_le] at hx
      have h1 : a ≤ pts k := by dsimp [pts]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : pts (k + 1) ≤ b := by
        rw [← hptsN]; dsimp [pts]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        nlinarith
      exact ⟨le_trans h1 hx.1, le_trans hx.2 h2⟩
    · have hs0 := hstep_sign.2 hba
      rw [Set.uIcc_of_ge hba]
      have hk_ge : pts (k + 1) ≤ pts k := by dsimp [pts]; push_cast; nlinarith
      rw [Set.uIcc_of_ge hk_ge] at hx
      have h1 : pts k ≤ a := by dsimp [pts]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have h2 : b ≤ pts (k + 1) := by
        rw [← hptsN]; dsimp [pts]
        have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
        nlinarith
      exact ⟨le_trans h2 hx.1, le_trans hx.2 h1⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := pts) (n := N)
    (f := fun x : ℝ ↦ g x) (fun k hk ↦ (hcont.mono (hpts_sub k hk)).intervalIntegrable)
  rw [hpts0, hptsN] at hsum
  rw [← hsum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases eq_or_ne (b - a) 0 with hba0 | hba_ne
  · have hstep0 : step = 0 := by dsimp [step]; rw [hba0, zero_div]
    simp [pts, hstep0]
  · have hstep_ne : step / 2 ≠ 0 := by
      dsimp [step]
      exact div_ne_zero (div_ne_zero hba_ne (Nat.cast_ne_zero.mpr hN.ne')) two_ne_zero
    have hcomp := intervalIntegral.integral_comp_mul_add
      (f := fun x : ℝ ↦ g x) (a := (-1 : ℝ)) (b := 1)
      (c := step / 2) hstep_ne (a + ((i : ℝ) + 1 / 2) * step)
    have hL : (step / 2) * (-1) + (a + ((i : ℝ) + 1 / 2) * step) = pts i := by
      dsimp [pts]; ring
    have hR : (step / 2) * 1 + (a + ((i : ℝ) + 1 / 2) * step) = pts (i + 1) := by
      dsimp [pts]; push_cast; ring
    rw [hL, hR] at hcomp
    have hmul : (step / 2 : ℂ) * ∫ t : ℝ in (-1 : ℝ)..1,
        g (a + ((i : ℝ) + 1 / 2) * step + t * (step / 2)) =
        ∫ x : ℝ in pts i..pts (i + 1), g x := by
      have hcomm : ∀ t : ℝ, a + ((i : ℝ) + 1 / 2) * step + t * (step / 2) =
          (step / 2) * t + (a + ((i : ℝ) + 1 / 2) * step) := fun t ↦ by ring
      simp_rw [hcomm]
      rw [hcomp, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hstep_ne, Complex.ofReal_one, one_mul]
    rw [intervalIntegral.integral_const_mul, hmul]

/-- Any real-analytic function `f : ℝ → ℝ` on a compact interval `[u, v]` admits a discrete Cauchy
series representation `f(p) = ∑_{j < L} ∑' k, A j k / (ζ j - p)^{k + 1}` with uniform contour
separation `δ > 0`, uniform coordinate bound `R ≥ 0`, and arbitrary geometric decay rate `c₀ / 2`.
-/
theorem real_analytic_cauchy_series {u v : ℝ} {f : ℝ → ℝ}
    (huv : u ≤ v) (hf : AnalyticOnNhd ℝ f (Set.Icc u v)) :
    ∃ (δ R : ℝ), 0 < δ ∧ 0 ≤ R ∧
      ∀ c₀ : ℝ, 0 < c₀ →
        ∃ (L : ℕ) (_ : 0 < L) (ζ : Fin L → ℂ) (A : Fin L → ℕ → ℂ) (M : ℝ),
          0 < M ∧
          (∀ j, |((ζ j).re)| ≤ R ∧ |((ζ j).im)| ≤ R) ∧
          (∀ j, ∀ p ∈ Set.Icc u v, δ ^ 2 ≤ ((ζ j).re - p) ^ 2 + (ζ j).im ^ 2) ∧
          (∀ j k, ‖A j k‖ ≤ M * (c₀ / 2) ^ k) ∧
          (∀ p ∈ Set.Icc u v,
            (f p : ℂ) = ∑ j : Fin L, ∑' k : ℕ, A j k / (ζ j - (p : ℂ)) ^ (k + 1)) := by
  obtain ⟨δ, F, hδ, hF_diff, hF_cont, hF_real⟩ := analytic_rect_extension huv hf
  let a : ℝ := u - δ
  let b : ℝ := v + δ
  let R : ℝ := max (max |a| |b|) δ
  have hR : 0 ≤ R := le_trans hδ.le (le_max_right _ _)
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hrect_cpt : IsCompact (Set.uIcc a b ×ℂ Set.uIcc (-δ) δ) :=
    isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M_F, hMF_bound⟩ : ∃ M_F : ℝ, 0 ≤ M_F ∧
      ∀ z ∈ Set.uIcc a b ×ℂ Set.uIcc (-δ) δ, ‖F z‖ ≤ M_F := by
    have hnorm_cont : ContinuousOn (fun z ↦ ‖F z‖) (Set.uIcc a b ×ℂ Set.uIcc (-δ) δ) :=
      continuous_norm.comp_continuousOn hF_cont
    obtain ⟨B, hB⟩ := (hrect_cpt.image_of_continuousOn hnorm_cont).isBounded.subset_closedBall 0
    refine ⟨max 0 B, le_max_left _ _, fun z hz ↦ ?_⟩
    have h1 : dist ‖F z‖ 0 ≤ B := Metric.mem_closedBall.mp (hB ⟨z, hz, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    exact le_trans h1 (le_max_right _ _)
  refine ⟨δ, R, hδ, hR, fun c₀ hc₀ ↦ ?_⟩
  let s : ℝ := min (c₀ / 2) (δ / 2)
  have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
  have hs_c₀ : s ≤ c₀ / 2 := min_le_left _ _
  have hs_δ : s ≤ δ / 2 := min_le_right _ _
  let N : ℕ := Nat.ceil (max (b - a) (2 * δ) / (2 * s)) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_ge : max (b - a) (2 * δ) / (2 * s) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast Nat.le_succ _)
  let stepX : ℝ := (b - a) / N
  let stepY : ℝ := (2 * δ) / N
  have hstepX_nn : 0 ≤ stepX := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hstepY_nn : 0 ≤ stepY := div_nonneg (by linarith) (by positivity)
  have hstepX_le : stepX / 2 ≤ s := by
    have h1 : b - a ≤ 2 * s * N := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * s)).mp hN_ge
      exact le_trans (le_max_left _ _) (by linarith)
    dsimp [stepX]
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  have hstepY_le : stepY / 2 ≤ s := by
    have h1 : 2 * δ ≤ 2 * s * N := by
      have := (div_le_iff₀ (by positivity : 0 < 2 * s)).mp hN_ge
      exact le_trans (le_max_right _ _) (by linarith)
    dsimp [stepY]
    rw [div_div, div_le_iff₀ (by positivity)]
    linarith
  let segM : Fin 4 → Fin N → ℂ := fun side i ↦
    match side with
    | ⟨0, _⟩ => ((a + ((i : ℝ) + 1 / 2) * stepX : ℝ) : ℂ) + ((-δ : ℝ) : ℂ) * Complex.I
    | ⟨1, _⟩ => ((a + ((i : ℝ) + 1 / 2) * stepX : ℝ) : ℂ) + ((δ : ℝ) : ℂ) * Complex.I
    | ⟨2, _⟩ => (b : ℂ) + (((-δ + ((i : ℝ) + 1 / 2) * stepY : ℝ) : ℂ)) * Complex.I
    | ⟨3, _⟩ => (a : ℂ) + (((-δ + ((i : ℝ) + 1 / 2) * stepY : ℝ) : ℂ)) * Complex.I
  let segH : Fin 4 → ℂ := fun side ↦
    match side with
    | ⟨0, _⟩ => ((stepX / 2 : ℝ) : ℂ)
    | ⟨1, _⟩ => ((stepX / 2 : ℝ) : ℂ)
    | ⟨2, _⟩ => ((stepY / 2 : ℝ) : ℂ) * Complex.I
    | ⟨3, _⟩ => ((stepY / 2 : ℝ) : ℂ) * Complex.I
  let segSign : Fin 4 → ℂ := fun side ↦
    match side with
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => -1
    | ⟨2, _⟩ => 1
    | ⟨3, _⟩ => -1
  let segCoeff : Fin 4 → Fin N → ℕ → ℂ := fun side i k ↦
    segSign side * ((2 * Real.pi * Complex.I)⁻¹ *
      ∫ t : ℝ in (-1 : ℝ)..1,
        F (segM side i + (t : ℂ) * segH side) * segH side * (-(t : ℂ) * segH side) ^ k)
  let e : Fin 4 × Fin N ≃ Fin (4 * N) := finProdFinEquiv
  let ζ : Fin (4 * N) → ℂ := fun j ↦ segM (e.symm j).1 (e.symm j).2
  let A : Fin (4 * N) → ℕ → ℂ := fun j k ↦ segCoeff (e.symm j).1 (e.symm j).2 k
  let M : ℝ := max 1 (M_F * s / Real.pi)
  have hseg_mem : ∀ (side : Fin 4) (i : Fin N) (t : ℝ), t ∈ Set.Icc (-1 : ℝ) 1 →
      segM side i + (t : ℂ) * segH side ∈ Set.uIcc a b ×ℂ Set.uIcc (-δ) δ := by
    intro side i t ht
    have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    have hi_lt : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.2
    have hX_mem : a + ((i : ℝ) + 1 / 2) * stepX + t * (stepX / 2) ∈ Set.uIcc a b := by
      rw [Set.uIcc_of_le hab]
      have h1 : 0 ≤ ((i : ℝ) + (1 + t) / 2) * stepX := mul_nonneg (by linarith [ht.1]) hstepX_nn
      have h2 : ((i : ℝ) + (1 + t) / 2) * stepX ≤ b - a := by
        have hle : (i : ℝ) + (1 + t) / 2 ≤ (N : ℝ) := by linarith [ht.2]
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        calc ((i : ℝ) + (1 + t) / 2) * stepX ≤ (N : ℝ) * stepX :=
              mul_le_mul_of_nonneg_right hle hstepX_nn
          _ = b - a := by dsimp [stepX]; field_simp [hNne]
      constructor <;> linarith
    have hY_mem : -δ + ((i : ℝ) + 1 / 2) * stepY + t * (stepY / 2) ∈ Set.uIcc (-δ) δ := by
      rw [Set.uIcc_of_le (by linarith : -δ ≤ δ)]
      have h1 : 0 ≤ ((i : ℝ) + (1 + t) / 2) * stepY := mul_nonneg (by linarith [ht.1]) hstepY_nn
      have h2 : ((i : ℝ) + (1 + t) / 2) * stepY ≤ 2 * δ := by
        have hle : (i : ℝ) + (1 + t) / 2 ≤ (N : ℝ) := by linarith [ht.2]
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
        calc ((i : ℝ) + (1 + t) / 2) * stepY ≤ (N : ℝ) * stepY :=
              mul_le_mul_of_nonneg_right hle hstepY_nn
          _ = 2 * δ := by dsimp [stepY]; field_simp [hNne]
      constructor <;> linarith
    fin_cases side
    · refine ⟨?_, ?_⟩
      · simpa [segM, segH] using hX_mem
      · simp [segM, segH, Set.left_mem_uIcc]
    · refine ⟨?_, ?_⟩
      · simpa [segM, segH] using hX_mem
      · simp [segM, segH, Set.right_mem_uIcc]
    · refine ⟨?_, ?_⟩
      · simp [segM, segH, Set.right_mem_uIcc]
      · simpa [segM, segH] using hY_mem
    · refine ⟨?_, ?_⟩
      · simp [segM, segH, Set.left_mem_uIcc]
      · simpa [segM, segH] using hY_mem
  have hsegH_le : ∀ side : Fin 4, ‖segH side‖ ≤ s := by
    intro side
    fin_cases side <;>
      simp [segH, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg, hstepX_nn, hstepY_nn,
        hstepX_le, hstepY_le]
  have hsegM_dist : ∀ (side : Fin 4) (i : Fin N) (p : ℝ), p ∈ Set.Icc u v →
      δ ^ 2 ≤ ((segM side i).re - p) ^ 2 + (segM side i).im ^ 2 := by
    intro side i p hp
    fin_cases side
    · simp only [segM, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      nlinarith
    · simp only [segM, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      nlinarith
    · simp only [segM, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      have : δ ≤ b - p := by dsimp [b]; linarith [hp.2]
      nlinarith
    · simp only [segM, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero,
        Complex.add_im, Complex.mul_im, zero_add]
      have : δ ≤ p - a := by dsimp [a]; linarith [hp.1]
      nlinarith
  refine ⟨4 * N, by positivity, ζ, A, M,
    lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_, ?_, ?_⟩
  · intro j
    have h0 := hseg_mem (e.symm j).1 (e.symm j).2 0 ⟨by norm_num, by norm_num⟩
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0
    have hre_Icc : (ζ j).re ∈ Set.Icc a b := by
      simpa [ζ, Set.uIcc_of_le hab] using h0.1
    have him_Icc : (ζ j).im ∈ Set.Icc (-δ) δ := by
      simpa [ζ, Set.uIcc_of_le (by linarith : -δ ≤ δ)] using h0.2
    refine ⟨?_, ?_⟩
    · rw [abs_le]
      have haR : |a| ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
      have hbR : |b| ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
      constructor <;> linarith [hre_Icc.1, hre_Icc.2, neg_abs_le a, le_abs_self b]
    · rw [abs_le]
      have hδR : δ ≤ R := le_max_right _ _
      constructor <;> linarith [him_Icc.1, him_Icc.2]
  · intro j p hp
    exact hsegM_dist (e.symm j).1 (e.symm j).2 p hp
  · intro j k
    have hsign_norm : ∀ s : Fin 4, ‖segSign s‖ = 1 := fun s ↦ by fin_cases s <;> simp [segSign]
    set side := (e.symm j).1
    set i := (e.symm j).2
    have hcont_seg : ContinuousOn (fun t : ℝ ↦ F (segM side i + (t : ℂ) * segH side))
        (Set.Icc (-1) 1) :=
      hF_cont.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
        (fun t ht ↦ hseg_mem side i t ht)
    have hspec := (segment_cauchy_series hδ hs_pos hs_δ (hsegH_le side) hcont_seg
      (fun t ht ↦ hMF_bound.2 _ (hseg_mem side i t ht)) hMF_bound.1).1 k
    dsimp [A, segCoeff]
    rw [norm_mul, hsign_norm side, one_mul]
    calc
      ‖(2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ in (-1 : ℝ)..1,
          F (segM side i + (t : ℂ) * segH side) * segH side * (-(t : ℂ) * segH side) ^ k‖
          ≤ (M_F * s / Real.pi) * s ^ k := hspec
      _ ≤ M * (c₀ / 2) ^ k :=
            mul_le_mul (le_max_right _ _) (pow_le_pow_left₀ hs_pos.le hs_c₀ k)
              (pow_nonneg hs_pos.le k) (le_trans zero_le_one (le_max_left _ _))
  · intro p hp
    have hap : a < p := by dsimp [a]; linarith [hp.1]
    have hpb : p < b := by dsimp [b]; linarith [hp.2]
    have hfc := cauchy_rect_formula hap hpb hδ hF_diff
    rw [hF_real p hp] at hfc
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_pos.ne', Complex.I_ne_zero]
    have hfp : (f p : ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
        rectBoundary (fun z ↦ F z / (z - (p : ℂ))) a b δ := by
      rw [hfc, inv_mul_cancel_left₀ h2pi_ne]
    have hside_sum : ∀ side : Fin 4,
        (∑ i : Fin N, ∑' k : ℕ, segCoeff side i k / (segM side i - (p : ℂ)) ^ (k + 1)) =
          segSign side * ((2 * Real.pi * Complex.I)⁻¹ *
            ∑ i : Fin N, ∫ t : ℝ in (-1 : ℝ)..1,
              F (segM side i + (t : ℂ) * segH side) * segH side /
                (segM side i + (t : ℂ) * segH side - (p : ℂ))) := by
      intro side
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      have hcont_seg : ContinuousOn (fun t : ℝ ↦ F (segM side i + (t : ℂ) * segH side))
          (Set.Icc (-1) 1) :=
        hF_cont.comp
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn)
          (fun t ht ↦ hseg_mem side i t ht)
      have hdist_p : δ ≤ ‖segM side i - (p : ℂ)‖ := by
        have hsq := hsegM_dist side i p hp
        have hnsq : ‖segM side i - (p : ℂ)‖ ^ 2 =
            ((segM side i).re - p) ^ 2 + (segM side i).im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
          ring
        nlinarith [norm_nonneg (segM side i - (p : ℂ))]
      have hser := (segment_cauchy_series hδ hs_pos hs_δ (hsegH_le side) hcont_seg
        (fun t ht ↦ hMF_bound.2 _ (hseg_mem side i t ht)) hMF_bound.1).2 p hdist_p
      rw [hser, ← tsum_mul_left]
      refine tsum_congr fun k ↦ ?_
      dsimp [segCoeff]; ring
    have hsub0 : ∫ x : ℝ in a..b, F ((x : ℂ) + (-(δ : ℂ)) * Complex.I) /
        ((x : ℂ) + (-(δ : ℂ)) * Complex.I - (p : ℂ)) =
        ∑ i : Fin N, ∫ t : ℝ in (-1 : ℝ)..1,
          F (segM 0 i + (t : ℂ) * segH 0) * segH 0 / (segM 0 i + (t : ℂ) * segH 0 - (p : ℂ)) := by
      have hcont0 : ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (-(δ : ℂ)) * Complex.I) /
          ((x : ℂ) + (-(δ : ℂ)) * Complex.I - (p : ℂ))) (Set.uIcc a b) := by
        refine (hF_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x hx ↦ ⟨by simpa using hx, by simp [Set.left_mem_uIcc]⟩).div
          ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
          fun x _ h0 ↦ ?_
        have him := congrArg Complex.im h0; simp at him; linarith
      have hs := interval_subdivide hN_pos hcont0
      dsimp only [stepX] at hs ⊢
      rw [hs]
      refine sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : ((a + ((i : ℝ) + 1 / 2) * stepX + t * (stepX / 2) : ℝ) : ℂ) +
          (-(δ : ℂ)) * Complex.I = segM 0 i + (t : ℂ) * segH 0 := by
        dsimp [segM, segH, stepX]; push_cast; ring
      rw [harg]
      dsimp [segH, stepX]; push_cast; ring
    have hsub1 : ∫ x : ℝ in a..b, F ((x : ℂ) + (δ : ℝ) * Complex.I) /
        ((x : ℂ) + (δ : ℝ) * Complex.I - (p : ℂ)) =
        ∑ i : Fin N, ∫ t : ℝ in (-1 : ℝ)..1,
          F (segM 1 i + (t : ℂ) * segH 1) * segH 1 / (segM 1 i + (t : ℂ) * segH 1 - (p : ℂ)) := by
      have hcont1 : ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (δ : ℝ) * Complex.I) /
          ((x : ℂ) + (δ : ℝ) * Complex.I - (p : ℂ))) (Set.uIcc a b) := by
        refine (hF_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun x hx ↦ ⟨by simpa using hx, by simp [Set.right_mem_uIcc]⟩).div
          ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
          fun x _ h0 ↦ ?_
        have him := congrArg Complex.im h0; simp at him; linarith
      have hs := interval_subdivide hN_pos hcont1
      dsimp only [stepX] at hs ⊢
      rw [hs]
      refine sum_congr rfl fun i _ ↦ intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : ((a + ((i : ℝ) + 1 / 2) * stepX + t * (stepX / 2) : ℝ) : ℂ) +
          (δ : ℝ) * Complex.I = segM 1 i + (t : ℂ) * segH 1 := by
        dsimp [segM, segH, stepX]; push_cast; ring
      rw [harg]
      dsimp [segH, stepX]; push_cast; ring
    have hsub2 : Complex.I * ∫ y : ℝ in (-δ)..δ, F ((b : ℂ) + (y : ℂ) * Complex.I) /
        ((b : ℂ) + (y : ℂ) * Complex.I - (p : ℂ)) =
        ∑ i : Fin N, ∫ t : ℝ in (-1 : ℝ)..1,
          F (segM 2 i + (t : ℂ) * segH 2) * segH 2 / (segM 2 i + (t : ℂ) * segH 2 - (p : ℂ)) := by
      have hcont2 : ContinuousOn (fun y : ℝ ↦ F ((b : ℂ) + (y : ℂ) * Complex.I) /
          ((b : ℂ) + (y : ℂ) * Complex.I - (p : ℂ))) (Set.uIcc (-δ) δ) := by
        refine (hF_cont.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy ↦ ⟨by simp [b, Set.right_mem_uIcc], by simpa using hy⟩).div
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
            continuous_const).continuousOn
          fun y _ h0 ↦ ?_
        have hre := congrArg Complex.re h0; simp at hre; linarith
      have hs := interval_subdivide hN_pos hcont2
      have h2δ : δ - (-δ) = 2 * δ := by ring
      rw [h2δ] at hs
      rw [hs, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : (b : ℂ) + (((-δ + ((i : ℝ) + 1 / 2) * stepY + t * (stepY / 2) : ℝ) : ℂ)) *
          Complex.I = segM 2 i + (t : ℂ) * segH 2 := by
        dsimp [segM, segH, stepY]; push_cast; ring
      rw [harg]
      dsimp [segH, stepY]; push_cast; ring
    have hsub3 : Complex.I * ∫ y : ℝ in (-δ)..δ, F ((a : ℂ) + (y : ℂ) * Complex.I) /
        ((a : ℂ) + (y : ℂ) * Complex.I - (p : ℂ)) =
        ∑ i : Fin N, ∫ t : ℝ in (-1 : ℝ)..1,
          F (segM 3 i + (t : ℂ) * segH 3) * segH 3 / (segM 3 i + (t : ℂ) * segH 3 - (p : ℂ)) := by
      have hcont3 : ContinuousOn (fun y : ℝ ↦ F ((a : ℂ) + (y : ℂ) * Complex.I) /
          ((a : ℂ) + (y : ℂ) * Complex.I - (p : ℂ))) (Set.uIcc (-δ) δ) := by
        refine (hF_cont.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
          fun y hy ↦ ⟨by simp [a, Set.left_mem_uIcc], by simpa using hy⟩).div
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub
            continuous_const).continuousOn
          fun y _ h0 ↦ ?_
        have hre := congrArg Complex.re h0; simp at hre; linarith
      have hs := interval_subdivide hN_pos hcont3
      have h2δ : δ - (-δ) = 2 * δ := by ring
      rw [h2δ] at hs
      rw [hs, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have harg : (a : ℂ) + (((-δ + ((i : ℝ) + 1 / 2) * stepY + t * (stepY / 2) : ℝ) : ℂ)) *
          Complex.I = segM 3 i + (t : ℂ) * segH 3 := by
        dsimp [segM, segH, stepY]; push_cast; ring
      rw [harg]
      dsimp [segH, stepY]; push_cast; ring
    have hreidx : ∑ j : Fin (4 * N), ∑' k : ℕ, A j k / (ζ j - (p : ℂ)) ^ (k + 1) =
        ∑ side : Fin 4, ∑ i : Fin N, ∑' k : ℕ,
          segCoeff side i k / (segM side i - (p : ℂ)) ^ (k + 1) := by
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
      refine sum_congr rfl fun x _ ↦ ?_
      simp [A, ζ]
    rw [hreidx, Fin.sum_univ_four, hside_sum 0, hside_sum 1, hside_sum 2, hside_sum 3]
    rw [← hsub0, ← hsub1, ← hsub2, ← hsub3, hfp]
    dsimp [rectBoundary, segSign]
    ring

end ComplexCauchy

end Papers.arxiv_2211_04981
