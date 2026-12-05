module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_01530.DomainGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform $C^1(\partial\Omega)$ Limit Criterion and Tangential Gradient Uniqueness

Establishes uniqueness of the tangential gradient field on `frontier Ω` for bounded $C^1$ domains
and proves a general uniform-convergence criterion for $C^1(\partial\Omega)$ regularity and
convergence (`isC1OnFrontier_of_uniform_tangentialGradient` and
`tendstoC1OnFrontier_of_uniform_tangentialGradient`).

## Main declarations

- `IsC1OnFrontier.unique`
- `isC1OnFrontier_of_uniform_tangentialGradient`
- `tendstoC1OnFrontier_of_uniform_tangentialGradient`

## Source correspondence

Formalizes the tangential $C^1(\partial\Omega)$ passage to the limit used after uniform tangential
gradient bounds in Lemma 2.1 (`lem:Figalli 2.1`), Section 3, and Section 4 of `arXiv:2212.01530`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter MeasureTheory Metric Set
open scoped ContDiff Gradient Topology

/-! ### Uniform $C^1(\partial\Omega)$ limit criterion and tangential gradient uniqueness -/

section FrontierLimit

variable {n : ℕ}

private lemma continuousOn_tangentialGradient_of_contDiff
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsC1BoundedOpen n Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 1 u) :
    ContinuousOn (tangentialGradient Ω u) (frontier Ω) := by
  have hgrad_cont : Continuous (gradient u) := by
    have hfd : Continuous (fderiv ℝ u) := (contDiff_one_iff_fderiv.mp hu).2
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp hfd
  have hν_cont := continuousOn_outwardNormal hΩ
  have heq : tangentialGradient Ω u =
      fun x ↦ gradient u x - (inner ℝ (gradient u x) (outwardNormal Ω x)) • outwardNormal Ω x := by
    ext x
    rw [tangentialGradient_def, projTan_def]
  rw [heq]
  exact hgrad_cont.continuousOn.sub
    ((hgrad_cont.continuousOn.inner (𝕜 := ℝ) hν_cont).smul hν_cont)

/-- Uniqueness of the tangential gradient field on `frontier Ω` for a bounded $C^1$ open set. -/
theorem IsC1OnFrontier.unique {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (h₁ : IsC1OnFrontier Ω u g₁) (h₂ : IsC1OnFrontier Ω u g₂)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ frontier Ω) : g₁ x = g₂ x := by
  rw [isC1OnFrontier_def] at h₁ h₂
  have horth : inner ℝ (g₁ x - g₂ x) (outwardNormal Ω x) = 0 := by
    rw [inner_sub_left, h₁.2.2.1 x hx, h₂.2.2.1 x hx, sub_self]
  obtain ⟨γ, hγ0, hγfr, hγd⟩ := exists_frontier_curve_with_velocity hΩ hx horth
  have hd₁ := h₁.2.2.2 γ (g₁ x - g₂ x) (hγ0 ▸ hx) hγfr hγd
  have hd₂ := h₂.2.2.2 γ (g₁ x - g₂ x) (hγ0 ▸ hx) hγfr hγd
  rw [hγ0] at hd₁ hd₂
  have heq : inner ℝ (g₁ x) (g₁ x - g₂ x) = inner ℝ (g₂ x) (g₁ x - g₂ x) := hd₁.unique hd₂
  have hself : inner ℝ (g₁ x - g₂ x) (g₁ x - g₂ x) = 0 := by
    rw [inner_sub_left, heq, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

private lemma exists_frontier_c1_path_of_chart {Ω U : Set (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ ν : EuclideanSpace ℝ (Fin n)} {c δ δ₁ δ₂ : ℝ}
    (hx₀ : x₀ ∈ frontier Ω) (hU : IsOpen U) (hx₀U : x₀ ∈ U) (hφcd : ContDiffOn ℝ 1 φ U)
    (hφlt : ∀ y ∈ U, y ∈ Ω ↔ φ y < 0) (hφeq : ∀ y ∈ U, y ∈ frontier Ω ↔ φ y = 0)
    (hν_eq : ν = outwardNormal Ω x₀) (hνnorm : ‖ν‖ = 1) (hc : 0 < c)
    (hgrad_cont : ContinuousOn (gradient φ) U)
    (hball_prop : ∀ q ∈ Metric.ball x₀ δ,
      q ∈ U ∧ c / 2 ≤ inner ℝ (gradient φ q) ν ∧ ‖gradient φ q‖ ≤ 2 * c)
    (hδ₁ : 0 < δ₁) (hδ₁_le : 4 * δ₁ ≤ δ) (hδ₂_le : δ₂ ≤ δ₁ / 2)
    (hballφ : ∀ ⦃x : EuclideanSpace ℝ (Fin n)⦄, dist x x₀ < δ₂ →
      dist (φ x) (φ x₀) < (c / 4) * δ₁)
    {y : EuclideanSpace ℝ (Fin n)} (hy_ball : y ∈ Metric.ball x₀ δ₂) (hy_fr : y ∈ frontier Ω) :
    ∃ (σ σ' : ℝ → EuclideanSpace ℝ (Fin n)),
      σ 0 = x₀ ∧ σ 1 = y ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, σ s ∈ frontier Ω) ∧
      ContinuousOn σ (Set.Icc 0 1) ∧ ContinuousOn σ' (Set.Icc 0 1) ∧
      (∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt σ (σ' s) s) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, inner ℝ (σ' s) (outwardNormal Ω (σ s)) = 0) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        projTan (outwardNormal Ω x₀) (σ' s) = projTan (outwardNormal Ω x₀) (y - x₀)) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖σ' s‖ ≤ 5 * ‖y - x₀‖ ∧ ‖σ s - x₀‖ ≤ 5 * ‖y - x₀‖) := by
  classical
  set w := projTan ν (y - x₀)
  have hw_lt : ‖w‖ < δ₂ := by
    rw [Metric.mem_ball, dist_eq_norm] at hy_ball
    exact lt_of_le_of_lt (norm_projTan_le hνnorm (y - x₀)) hy_ball
  have hw_le_yx : ‖w‖ ≤ ‖y - x₀‖ := norm_projTan_le hνnorm (y - x₀)
  have hmem_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (-δ₁) δ₁,
      x₀ + s • w + r • ν ∈ Metric.ball x₀ δ := by
    intro s hs r hr
    rw [Metric.mem_ball, dist_eq_norm]
    have hrew : x₀ + s • w + r • ν - x₀ = s • w + r • ν := by abel
    rw [hrew]
    calc ‖s • w + r • ν‖ ≤ ‖s • w‖ + ‖r • ν‖ := norm_add_le _ _
      _ = |s| * ‖w‖ + |r| * 1 := by rw [norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, hνnorm]
      _ ≤ 1 * δ₁ + δ₁ * 1 := by
          rw [abs_of_nonneg hs.1]
          have hr' : |r| ≤ δ₁ := abs_le.mpr hr
          have hw' : ‖w‖ ≤ δ₁ := hw_lt.le.trans (hδ₂_le.trans (by linarith))
          nlinarith [hs.2, norm_nonneg w]
      _ < δ := by linarith
  have hline_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r ∈ Set.Icc (-δ₁) δ₁,
      HasDerivAt (fun a : ℝ ↦ φ (x₀ + s • w + a • ν))
        (inner ℝ (gradient φ (x₀ + s • w + r • ν)) ν) r := by
    intro s hs r hr
    have hq := hmem_ball s hs r hr
    have hU_q := (hball_prop _ hq).1
    have hfd := hasGradientAt_iff_hasFDerivAt.mp
      ((hφcd.differentiableOn one_ne_zero _ hU_q).differentiableAt
        (hU.mem_nhds hU_q)).hasGradientAt
    have hlin : HasDerivAt (fun a : ℝ ↦ x₀ + s • w + a • ν) ν r := by
      simpa using ((hasDerivAt_id r).smul_const ν).const_add (x₀ + s • w)
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hfd.comp_hasDerivAt r hlin
  have hroot : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      ∃ r ∈ Set.Icc (-δ₁) δ₁, φ (x₀ + s • w + r • ν) = 0 := by
    intro s hs
    have hsw_lt : ‖s • w‖ < δ₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg w) hs.2).trans_lt hw_lt
    have hφsw : |φ (x₀ + s • w)| < (c / 4) * δ₁ := by
      have h1 := hballφ (show dist (x₀ + s • w) x₀ < δ₂ by
        simpa [dist_eq_norm] using hsw_lt)
      rwa [Real.dist_eq, (hφeq x₀ hx₀U).mp hx₀, sub_zero] at h1
    have hpos : 0 < φ (x₀ + s • w + δ₁ • ν) := by
      obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope (fun a : ℝ ↦ φ (x₀ + s • w + a • ν))
        (fun a ↦ inner ℝ (gradient φ (x₀ + s • w + a • ν)) ν) hδ₁
        (fun a ha ↦ (hline_deriv s hs a ⟨by linarith [ha.1], ha.2⟩).continuousAt.continuousWithinAt)
        (fun a ha ↦ hline_deriv s hs a ⟨by linarith [ha.1], ha.2.le⟩)
      have hlb := (hball_prop _ (hmem_ball s hs r ⟨by linarith [hr.1], hr.2.le⟩)).2.1
      rw [sub_zero, eq_div_iff hδ₁.ne'] at hslope
      simp only [zero_smul, add_zero] at hslope
      nlinarith [neg_abs_le (φ (x₀ + s • w))]
    have hneg : φ (x₀ + s • w + (-δ₁) • ν) < 0 := by
      obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope (fun a : ℝ ↦ φ (x₀ + s • w + a • ν))
        (fun a ↦ inner ℝ (gradient φ (x₀ + s • w + a • ν)) ν) (by linarith : -δ₁ < 0)
        (fun a ha ↦ (hline_deriv s hs a ⟨ha.1, by linarith [ha.2]⟩).continuousAt.continuousWithinAt)
        (fun a ha ↦ hline_deriv s hs a ⟨ha.1.le, by linarith [ha.2]⟩)
      have hlb := (hball_prop _ (hmem_ball s hs r ⟨hr.1.le, by linarith [hr.2]⟩)).2.1
      rw [zero_sub, neg_neg, eq_div_iff hδ₁.ne'] at hslope
      simp only [zero_smul, add_zero] at hslope
      nlinarith [le_abs_self (φ (x₀ + s • w))]
    have hcont : ContinuousOn (fun a : ℝ ↦ φ (x₀ + s • w + a • ν)) (Set.Icc (-δ₁) δ₁) :=
      fun a ha ↦ (hline_deriv s hs a ha).continuousAt.continuousWithinAt
    exact intermediate_value_Icc (by linarith) hcont ⟨hneg.le, hpos.le⟩
  let ρ : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) 1 then (hroot s hs).choose else 0
  have hρ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 1, ρ s ∈ Set.Icc (-δ₁) δ₁ := fun s hs ↦ by
    simp only [ρ, hs, ↓reduceDIte]; exact (hroot s hs).choose_spec.1
  have hρ_zero : ∀ s ∈ Set.Icc (0 : ℝ) 1, φ (x₀ + s • w + ρ s • ν) = 0 := fun s hs ↦ by
    simp only [ρ, hs, ↓reduceDIte]; exact (hroot s hs).choose_spec.2
  have huniq : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ r₁ ∈ Set.Icc (-δ₁) δ₁, ∀ r₂ ∈ Set.Icc (-δ₁) δ₁,
      φ (x₀ + s • w + r₁ • ν) = 0 → φ (x₀ + s • w + r₂ • ν) = 0 → r₁ = r₂ := by
    intro s hs r₁ hr₁ r₂ hr₂ h1 h2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope (fun a : ℝ ↦ φ (x₀ + s • w + a • ν))
        (fun a ↦ inner ℝ (gradient φ (x₀ + s • w + a • ν)) ν) hlt
        (fun a ha ↦ (hline_deriv s hs a ⟨hr₁.1.trans ha.1, ha.2.trans hr₂.2⟩).continuousAt
          |>.continuousWithinAt)
        (fun a ha ↦ hline_deriv s hs a ⟨hr₁.1.trans ha.1.le, ha.2.le.trans hr₂.2⟩)
      have hlb := (hball_prop _ (hmem_ball s hs r ⟨hr₁.1.trans hr.1.le, hr.2.le.trans hr₂.2⟩)).2.1
      rw [h1, h2, sub_self, zero_div] at hslope
      linarith
    · obtain ⟨r, hr, hslope⟩ := exists_hasDerivAt_eq_slope (fun a : ℝ ↦ φ (x₀ + s • w + a • ν))
        (fun a ↦ inner ℝ (gradient φ (x₀ + s • w + a • ν)) ν) hlt
        (fun a ha ↦ (hline_deriv s hs a ⟨hr₂.1.trans ha.1, ha.2.trans hr₁.2⟩).continuousAt
          |>.continuousWithinAt)
        (fun a ha ↦ hline_deriv s hs a ⟨hr₂.1.trans ha.1.le, ha.2.le.trans hr₁.2⟩)
      have hlb := (hball_prop _ (hmem_ball s hs r ⟨hr₂.1.trans hr.1.le, hr.2.le.trans hr₁.2⟩)).2.1
      rw [h1, h2, sub_self, zero_div] at hslope
      linarith
  have hmvt_pair : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      ∃ τ ∈ Set.Ioo (0 : ℝ) 1,
        let p := x₀ + ((1 - τ) * s₁ + τ * s₂) • w + ((1 - τ) * ρ s₁ + τ * ρ s₂) • ν
        p ∈ Metric.ball x₀ δ ∧
          ρ s₂ - ρ s₁ = -(s₂ - s₁) * (inner ℝ (gradient φ p) w / inner ℝ (gradient φ p) ν) := by
    intro s₁ hs₁ s₂ hs₂
    set seg : ℝ → EuclideanSpace ℝ (Fin n) := fun τ ↦
      x₀ + ((1 - τ) * s₁ + τ * s₂) • w + ((1 - τ) * ρ s₁ + τ * ρ s₂) • ν
    have hseg_ball : ∀ τ ∈ Set.Icc (0 : ℝ) 1, seg τ ∈ Metric.ball x₀ δ := fun τ hτ ↦ by
      refine hmem_ball ((1 - τ) * s₁ + τ * s₂) ⟨by nlinarith [hτ.1, hτ.2, hs₁.1, hs₂.1],
        by nlinarith [hτ.1, hτ.2, hs₁.2, hs₂.2]⟩
        ((1 - τ) * ρ s₁ + τ * ρ s₂)
        ⟨by nlinarith [hτ.1, hτ.2, (hρ_mem s₁ hs₁).1, (hρ_mem s₂ hs₂).1],
         by nlinarith [hτ.1, hτ.2, (hρ_mem s₁ hs₁).2, (hρ_mem s₂ hs₂).2]⟩
    have hseg_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ φ (seg t))
          (inner ℝ (gradient φ (seg τ)) ((s₂ - s₁) • w + (ρ s₂ - ρ s₁) • ν)) τ := by
      intro τ hτ
      have hU_q := (hball_prop _ (hseg_ball τ hτ)).1
      have hfd := hasGradientAt_iff_hasFDerivAt.mp
        ((hφcd.differentiableOn one_ne_zero _ hU_q).differentiableAt
          (hU.mem_nhds hU_q)).hasGradientAt
      have hlin : HasDerivAt seg ((s₂ - s₁) • w + (ρ s₂ - ρ s₁) • ν) τ := by
        have hrew : seg = fun t ↦ (x₀ + s₁ • w + ρ s₁ • ν) +
            t • ((s₂ - s₁) • w + (ρ s₂ - ρ s₁) • ν) := by
          funext t
          simp only [seg]
          module
        rw [hrew]
        simpa using ((hasDerivAt_id τ).smul_const ((s₂ - s₁) • w + (ρ s₂ - ρ s₁) • ν)).const_add
          (x₀ + s₁ • w + ρ s₁ • ν)
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd.comp_hasDerivAt τ hlin
    obtain ⟨τ, hτ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ φ (seg t))
      (fun t ↦ inner ℝ (gradient φ (seg t)) ((s₂ - s₁) • w + (ρ s₂ - ρ s₁) • ν)) zero_lt_one
      (fun t ht ↦ (hseg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hseg_deriv t ⟨ht.1.le, ht.2.le⟩)
    have h0 : φ (seg 0) = 0 := by simpa [seg] using hρ_zero s₁ hs₁
    have h1 : φ (seg 1) = 0 := by simpa [seg] using hρ_zero s₂ hs₂
    rw [h0, h1, sub_self, sub_zero, div_one] at hslope
    have hball_τ := hseg_ball τ ⟨hτ.1.le, hτ.2.le⟩
    have hden : 0 < inner ℝ (gradient φ (seg τ)) ν :=
      lt_of_lt_of_le (by linarith) (hball_prop _ hball_τ).2.1
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hslope
    refine ⟨τ, hτ, hball_τ, ?_⟩
    change ρ s₂ - ρ s₁ =
      -(s₂ - s₁) * (inner ℝ (gradient φ (seg τ)) w / inner ℝ (gradient φ (seg τ)) ν)
    rw [← mul_div_assoc, eq_div_iff hden.ne']
    linarith
  have hρ_lip : ∀ s₁ ∈ Set.Icc (0 : ℝ) 1, ∀ s₂ ∈ Set.Icc (0 : ℝ) 1,
      |ρ s₂ - ρ s₁| ≤ 4 * ‖w‖ * |s₂ - s₁| := by
    intro s₁ hs₁ s₂ hs₂
    obtain ⟨τ, _, hp_ball, heq⟩ := hmvt_pair s₁ hs₁ s₂ hs₂
    set p := x₀ + ((1 - τ) * s₁ + τ * s₂) • w + ((1 - τ) * ρ s₁ + τ * ρ s₂) • ν
    have hbp := hball_prop p hp_ball
    rw [heq, abs_mul, abs_neg, abs_div, abs_of_pos (lt_of_lt_of_le (by linarith) hbp.2.1)]
    have hnum : |inner ℝ (gradient φ p) w| ≤ (2 * c) * ‖w‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbp.2.2 (norm_nonneg w))
    have hquot : |inner ℝ (gradient φ p) w| / inner ℝ (gradient φ p) ν ≤ 4 * ‖w‖ := by
      rw [div_le_iff₀ (lt_of_lt_of_le (by linarith) hbp.2.1)]
      nlinarith [norm_nonneg w]
    calc |s₂ - s₁| * (|inner ℝ (gradient φ p) w| / inner ℝ (gradient φ p) ν)
        ≤ |s₂ - s₁| * (4 * ‖w‖) := mul_le_mul_of_nonneg_left hquot (abs_nonneg _)
      _ = 4 * ‖w‖ * |s₂ - s₁| := by ring
  set σ : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ x₀ + s • w + ρ s • ν
  set ρ' : ℝ → ℝ := fun s ↦ -(inner ℝ (gradient φ (σ s)) w / inner ℝ (gradient φ (σ s)) ν)
  set σ' : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ w + ρ' s • ν
  have hρ0 : ρ 0 = 0 :=
    huniq 0 ⟨le_rfl, zero_le_one⟩ (ρ 0) (hρ_mem 0 ⟨le_rfl, zero_le_one⟩) 0
      ⟨by linarith, hδ₁.le⟩ (hρ_zero 0 ⟨le_rfl, zero_le_one⟩)
      (by simpa using (hφeq x₀ hx₀U).mp hx₀)
  have hρ1 : ρ 1 = inner ℝ (y - x₀) ν := by
    have hr_le : |inner ℝ (y - x₀) ν| ≤ δ₁ := by
      rw [Metric.mem_ball, dist_eq_norm] at hy_ball
      have h1 : |inner ℝ (y - x₀) ν| ≤ ‖y - x₀‖ := by
        simpa [hνnorm] using abs_real_inner_le_norm (y - x₀) ν
      exact h1.trans (hy_ball.le.trans (hδ₂_le.trans (by linarith)))
    have hdecomp : x₀ + (1 : ℝ) • w + inner ℝ (y - x₀) ν • ν = y := by
      simp only [one_smul, w, projTan_def]; abel
    have hU_y : y ∈ U := (hball_prop y (Metric.ball_subset_ball (by linarith) hy_ball)).1
    exact huniq 1 ⟨zero_le_one, le_rfl⟩ (ρ 1) (hρ_mem 1 ⟨zero_le_one, le_rfl⟩)
      (inner ℝ (y - x₀) ν) (abs_le.mp hr_le) (hρ_zero 1 ⟨zero_le_one, le_rfl⟩)
      (by rw [hdecomp]; exact (hφeq y hU_y).mp hy_fr)
  have hρ_cont : ContinuousOn ρ (Set.Icc 0 1) := by
    intro s hs
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (4 * ‖w‖ + 1), by positivity, fun t ht hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip := hρ_lip s hs t ht
    calc |ρ t - ρ s| ≤ 4 * ‖w‖ * |t - s| := hlip
      _ < 4 * ‖w‖ * (ε / (4 * ‖w‖ + 1)) + ε / (4 * ‖w‖ + 1) := by
          have h1 : 4 * ‖w‖ * |t - s| ≤ 4 * ‖w‖ * (ε / (4 * ‖w‖ + 1)) :=
            mul_le_mul_of_nonneg_left hdist.le (by positivity)
          linarith [show 0 < ε / (4 * ‖w‖ + 1) by positivity]
      _ = ε := by
          have hden : (4 * ‖w‖ + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hden]
  have hσ_cont : ContinuousOn σ (Set.Icc 0 1) :=
    (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
      (hρ_cont.smul continuousOn_const)
  have hσ_ball : ∀ s ∈ Set.Icc (0 : ℝ) 1, σ s ∈ Metric.ball x₀ δ := fun s hs ↦
    hmem_ball s hs (ρ s) (hρ_mem s hs)
  have hρ'_cont : ContinuousOn ρ' (Set.Icc 0 1) := by
    have hgc : ContinuousOn (fun s ↦ gradient φ (σ s)) (Set.Icc 0 1) :=
      hgrad_cont.comp hσ_cont fun s hs ↦ (hball_prop _ (hσ_ball s hs)).1
    exact ((hgc.inner continuousOn_const).div (hgc.inner continuousOn_const) fun s hs ↦
      (lt_of_lt_of_le (by linarith) (hball_prop _ (hσ_ball s hs)).2.1).ne').neg
  have hρ_deriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt ρ (ρ' s) s := by
    intro s hs
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hratio_cont : ContinuousAt
        (fun q ↦ -(inner ℝ (gradient φ q) w / inner ℝ (gradient φ q) ν)) (σ s) := by
      have hU_s := (hball_prop _ (hσ_ball s ⟨hs.1.le, hs.2.le⟩)).1
      have hgc := hgrad_cont.continuousAt (hU.mem_nhds hU_s)
      exact ((hgc.inner continuousAt_const).div (hgc.inner continuousAt_const)
        (lt_of_lt_of_le (by linarith)
          (hball_prop _ (hσ_ball s ⟨hs.1.le, hs.2.le⟩)).2.1).ne').neg
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp hratio_cont ε hε
    set d := min (min s (1 - s)) (η / (5 * ‖w‖ + 1))
    have hd : 0 < d := lt_min (lt_min hs.1 (by linarith [hs.2])) (by positivity)
    refine ⟨d, hd, fun t ht htd ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    rw [Real.dist_eq] at htd
    have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
      have h1 : |t - s| < s := htd.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have h2 : |t - s| < 1 - s := htd.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      exact ⟨by linarith [neg_abs_le (t - s)], by linarith [le_abs_self (t - s)]⟩
    obtain ⟨τ, hτ, _, heq⟩ := hmvt_pair s ⟨hs.1.le, hs.2.le⟩ t ht_icc
    set p := x₀ + ((1 - τ) * s + τ * t) • w + ((1 - τ) * ρ s + τ * ρ t) • ν
    have hslope_eq : slope ρ s t = -(inner ℝ (gradient φ p) w / inner ℝ (gradient φ p) ν) := by
      rw [slope_def_field, heq]
      have hts : t - s ≠ 0 := sub_ne_zero.mpr ht
      field_simp [hts]
    rw [hslope_eq]
    refine hη_ball ?_
    rw [dist_eq_norm]
    have hp_sub : p - σ s = (τ * (t - s)) • w + (τ * (ρ t - ρ s)) • ν := by
      simp only [p, σ]; module
    rw [hp_sub]
    calc ‖(τ * (t - s)) • w + (τ * (ρ t - ρ s)) • ν‖
        ≤ ‖(τ * (t - s)) • w‖ + ‖(τ * (ρ t - ρ s)) • ν‖ := norm_add_le _ _
      _ = |τ| * |t - s| * ‖w‖ + |τ| * |ρ t - ρ s| := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            hνnorm, mul_one]
      _ ≤ 1 * |t - s| * ‖w‖ + 1 * (4 * ‖w‖ * |t - s|) := by
          rw [abs_of_pos hτ.1]
          have hlip := hρ_lip s ⟨hs.1.le, hs.2.le⟩ t ht_icc
          have h1 : τ * |t - s| * ‖w‖ ≤ 1 * |t - s| * ‖w‖ := by
            have htw : 0 ≤ |t - s| * ‖w‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
            nlinarith [hτ.2]
          have h2 : τ * |ρ t - ρ s| ≤ 1 * (4 * ‖w‖ * |t - s|) :=
            mul_le_mul hτ.2.le hlip (abs_nonneg _) zero_le_one
          linarith
      _ = (5 * ‖w‖) * |t - s| := by ring
      _ < η := by
          have h1 : |t - s| < η / (5 * ‖w‖ + 1) := htd.trans_le (min_le_right _ _)
          have h2 : (5 * ‖w‖) * |t - s| ≤ (5 * ‖w‖) * (η / (5 * ‖w‖ + 1)) :=
            mul_le_mul_of_nonneg_left h1.le (by positivity)
          have h3 : (5 * ‖w‖) * (η / (5 * ‖w‖ + 1)) < η := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith
          linarith
  refine ⟨σ, σ', ?_, ?_, ?_, hσ_cont, continuousOn_const.add (hρ'_cont.smul continuousOn_const),
    ?_, ?_, ?_, ?_⟩
  · simp [σ, hρ0]
  · simp only [σ, one_smul, hρ1, w, projTan_def]; abel
  · intro s hs
    exact (hφeq _ (hball_prop _ (hσ_ball s hs)).1).mpr (hρ_zero s hs)
  · intro s hs
    have h1 : HasDerivAt (fun t : ℝ ↦ x₀ + t • w) w s := by
      simpa using ((hasDerivAt_id s).smul_const w).const_add x₀
    exact h1.fun_add ((hρ_deriv s hs).smul_const ν)
  · intro s hs
    have hbp := hball_prop _ (hσ_ball s hs)
    have hne : gradient φ (σ s) ≠ 0 := fun h0 ↦ by
      have := hbp.2.1; rw [h0, inner_zero_left] at this; linarith
    have hσ_fr : σ s ∈ frontier Ω := (hφeq _ hbp.1).mpr (hρ_zero s hs)
    rw [outwardNormal_eq_of_defining_fn hσ_fr hU hbp.1 hφcd hφlt hφeq hne,
      real_inner_smul_right]
    suffices h0 : inner ℝ (σ' s) (gradient φ (σ s)) = 0 by rw [h0, mul_zero]
    rw [real_inner_comm, inner_add_right, real_inner_smul_right]
    have hden : inner ℝ (gradient φ (σ s)) ν ≠ 0 := (lt_of_lt_of_le (by linarith) hbp.2.1).ne'
    simp only [ρ']
    field_simp [hden]
    ring
  · intro s _
    rw [← hν_eq]
    change projTan ν (w + ρ' s • ν) = w
    have hw_orth : inner ℝ w ν = 0 := inner_projTan_self hνnorm (y - x₀)
    rw [projTan_def, inner_add_left, hw_orth, zero_add, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hνnorm, one_pow, mul_one, add_sub_cancel_right]
  · intro s hs
    have hbp := hball_prop _ (hσ_ball s hs)
    have hρ'_le : |ρ' s| ≤ 4 * ‖w‖ := by
      have hden_pos : 0 < inner ℝ (gradient φ (σ s)) ν := lt_of_lt_of_le (by linarith) hbp.2.1
      have hnum : |inner ℝ (gradient φ (σ s)) w| ≤ (2 * c) * ‖w‖ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbp.2.2 (norm_nonneg w))
      have hdiv : |inner ℝ (gradient φ (σ s)) w| / inner ℝ (gradient φ (σ s)) ν ≤ 4 * ‖w‖ := by
        rw [div_le_iff₀ hden_pos]
        nlinarith [hbp.2.1, norm_nonneg w]
      simpa only [ρ', abs_neg, abs_div, abs_of_pos hden_pos] using hdiv
    have hσ'_le : ‖σ' s‖ ≤ 5 * ‖y - x₀‖ := by
      have h1 : ‖w + ρ' s • ν‖ ≤ ‖w‖ + ‖ρ' s • ν‖ := norm_add_le w (ρ' s • ν)
      have h2 : ‖ρ' s • ν‖ = |ρ' s| := by rw [norm_smul, Real.norm_eq_abs, hνnorm, mul_one]
      have h3 : ‖σ' s‖ ≤ 5 * ‖w‖ := by linarith
      linarith
    have hσ_le : ‖σ s - x₀‖ ≤ 5 * ‖y - x₀‖ := by
      have hrew : σ s - x₀ = s • w + ρ s • ν := by simp only [σ]; abel
      have hρs_le : |ρ s| ≤ 4 * ‖w‖ := by
        have h1 := hρ_lip 0 ⟨le_rfl, zero_le_one⟩ s hs
        rw [hρ0, sub_zero, sub_zero, abs_of_nonneg hs.1] at h1
        have h2 : 4 * ‖w‖ * s ≤ 4 * ‖w‖ := by
          have := mul_le_mul_of_nonneg_left hs.2 (show (0 : ℝ) ≤ 4 * ‖w‖ by positivity)
          simpa [mul_one] using this
        exact h1.trans h2
      have h1 : ‖s • w + ρ s • ν‖ ≤ ‖s • w‖ + ‖ρ s • ν‖ := norm_add_le _ _
      have h2 : ‖s • w‖ = s * ‖w‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have h3 : ‖ρ s • ν‖ = |ρ s| := by rw [norm_smul, Real.norm_eq_abs, hνnorm, mul_one]
      have h4 : s * ‖w‖ ≤ ‖w‖ := by
        have := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg w)
        simpa [one_mul] using this
      rw [hrew]
      linarith
    exact ⟨hσ'_le, hσ_le⟩

private lemma exists_frontier_c1_path {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ δ₂ > 0, ∀ y ∈ Metric.ball x₀ δ₂ ∩ frontier Ω,
      ∃ (σ σ' : ℝ → EuclideanSpace ℝ (Fin n)),
        σ 0 = x₀ ∧ σ 1 = y ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, σ s ∈ frontier Ω) ∧
        ContinuousOn σ (Set.Icc 0 1) ∧ ContinuousOn σ' (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt σ (σ' s) s) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, inner ℝ (σ' s) (outwardNormal Ω (σ s)) = 0) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          projTan (outwardNormal Ω x₀) (σ' s) = projTan (outwardNormal Ω x₀) (y - x₀)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖σ' s‖ ≤ 5 * ‖y - x₀‖ ∧ ‖σ s - x₀‖ ≤ 5 * ‖y - x₀‖) := by
  have hnorm := hasOutwardUnitNormal_outwardNormal hΩ hx₀
  rw [hasOutwardUnitNormal_def] at hnorm
  obtain ⟨hνnorm, U, φ, hU, hx₀U, hφcd, hφlt, hφeq, hφne, hνeq⟩ := hnorm
  set ν := outwardNormal Ω x₀
  set c := ‖gradient φ x₀‖
  have hc : 0 < c := norm_pos_iff.mpr hφne
  have hg_eq : gradient φ x₀ = c • ν := by
    rw [hνeq, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hgrad_cont : ContinuousOn (gradient φ) U := by
    have hfd : ContinuousOn (fderiv ℝ φ) U :=
      (hφcd.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr fun y hy ↦
        (fderivWithin_of_isOpen hU hy).symm
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      hfd
  have hgrad_at : ContinuousAt (gradient φ) x₀ := hgrad_cont.continuousAt (hU.mem_nhds hx₀U)
  obtain ⟨δ₀, hδ₀, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀U
  obtain ⟨δg, hδg, hballg⟩ := Metric.continuousAt_iff.mp hgrad_at (c / 2) (by linarith)
  set δ := min δ₀ δg
  have hδ : 0 < δ := lt_min hδ₀ hδg
  have hball_prop : ∀ q ∈ Metric.ball x₀ δ,
      q ∈ U ∧ c / 2 ≤ inner ℝ (gradient φ q) ν ∧ ‖gradient φ q‖ ≤ 2 * c := by
    intro q hq
    have hq0 : q ∈ Metric.ball x₀ δ₀ := Metric.ball_subset_ball (min_le_left _ _) hq
    have hqg : dist (gradient φ q) (gradient φ x₀) < c / 2 :=
      hballg (Metric.ball_subset_ball (min_le_right _ _) hq)
    rw [dist_eq_norm] at hqg
    have hinner_diff : |inner ℝ (gradient φ q) ν - c| ≤ c / 2 := by
      have h1 : inner ℝ (gradient φ q) ν - c = inner ℝ (gradient φ q - gradient φ x₀) ν := by
        rw [inner_sub_left, hg_eq, real_inner_smul_left, real_inner_self_eq_norm_sq, hνnorm,
          one_pow, mul_one]
      rw [h1]
      exact ((abs_real_inner_le_norm _ _).trans (by rw [hνnorm, mul_one])).trans hqg.le
    refine ⟨hballU hq0, by linarith [neg_abs_le (inner ℝ (gradient φ q) ν - c)], ?_⟩
    have htr2 := abs_norm_sub_norm_le (gradient φ q) (gradient φ x₀)
    linarith [le_abs_self (‖gradient φ q‖ - c)]
  set δ₁ := δ / 4
  have hδ₁ : 0 < δ₁ := by positivity
  have hφ_cont : ContinuousAt φ x₀ := hφcd.continuousOn.continuousAt (hU.mem_nhds hx₀U)
  obtain ⟨δφ, hδφ, hballφ⟩ := Metric.continuousAt_iff.mp hφ_cont ((c / 4) * δ₁) (by positivity)
  set δ₂ := min (δ₁ / 2) δφ
  have hδ₂ : 0 < δ₂ := lt_min (by positivity) hδφ
  refine ⟨δ₂, hδ₂, fun y ⟨hy_ball, hy_fr⟩ ↦
    exists_frontier_c1_path_of_chart hx₀ hU hx₀U hφcd hφlt hφeq rfl hνnorm hc hgrad_cont hball_prop
      hδ₁ (show 4 * δ₁ ≤ δ by dsimp only [δ₁]; linarith) (min_le_left _ _)
      (fun x hx ↦ hballφ (hx.trans_le (min_le_right _ _))) hy_ball hy_fr⟩

/-- If `u_eps` are eventually $C^1(\mathbb{R}^n)$ as `ε → 0⁺`, converge uniformly on `frontier Ω`
to `u`, and their tangential gradients converge uniformly on `frontier Ω` to `g`, then
`IsC1OnFrontier Ω u g`. -/
theorem isC1OnFrontier_of_uniform_tangentialGradient {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {u_eps : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (u_eps ε))
    (hu : TendstoUniformlyOn u_eps u (𝓝[>] (0 : ℝ)) (frontier Ω))
    (hg : TendstoUniformlyOn (fun ε ↦ tangentialGradient Ω (u_eps ε)) g (𝓝[>] (0 : ℝ))
      (frontier Ω)) :
    IsC1OnFrontier Ω u g := by
  have hu_cont : ContinuousOn u (frontier Ω) :=
    hu.continuousOn (hcd.frequently.mono fun ε hε ↦ hε.continuous.continuousOn)
  have htg_cont :
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContinuousOn (tangentialGradient Ω (u_eps ε)) (frontier Ω) := by
    filter_upwards [hcd] with ε hε
    exact continuousOn_tangentialGradient_of_contDiff hΩ hε
  have hg_cont : ContinuousOn g (frontier Ω) := hg.continuousOn htg_cont.frequently
  have hg_orth : ∀ x ∈ frontier Ω, inner ℝ (g x) (outwardNormal Ω x) = 0 := by
    intro x hx
    have hpt : Tendsto (fun ε ↦ inner ℝ (tangentialGradient Ω (u_eps ε) x) (outwardNormal Ω x))
        (𝓝[>] (0 : ℝ)) (𝓝 (inner ℝ (g x) (outwardNormal Ω x))) :=
      (hg.tendsto_at hx).inner (𝕜 := ℝ) tendsto_const_nhds
    have hzero : (fun ε ↦ inner ℝ (tangentialGradient Ω (u_eps ε) x) (outwardNormal Ω x)) =
        fun _ ↦ (0 : ℝ) := by
      ext ε
      rw [tangentialGradient_def, inner_projTan_self (norm_outwardNormal hΩ hx)]
    rw [hzero] at hpt
    exact tendsto_nhds_unique hpt tendsto_const_nhds
  rw [isC1OnFrontier_def]
  refine ⟨hu_cont, hg_cont, hg_orth, fun γ v hx₀ hγfr hγd ↦ ?_⟩
  set x₀ := γ 0
  set ν := outwardNormal Ω x₀
  have hνnorm : ‖ν‖ = 1 := norm_outwardNormal hΩ hx₀
  have hv_orth : inner ℝ v ν = 0 := by
    have hnorm := hasOutwardUnitNormal_outwardNormal hΩ hx₀
    rw [hasOutwardUnitNormal_def] at hnorm
    obtain ⟨_, U, φ, hU, hx₀U, hφcd, _, hφeq, _, hνeq⟩ := hnorm
    have hev : (φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ (0 : ℝ) := by
      have hU_ev : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ U :=
        hγd.continuousAt.preimage_mem_nhds (hU.mem_nhds hx₀U)
      filter_upwards [hU_ev, hγfr] with t htU htfr
      exact (hφeq _ htU).mp htfr
    have hd0 : HasDerivAt (φ ∘ γ) 0 0 := (hasDerivAt_const (0 : ℝ) 0).congr_of_eventuallyEq hev
    have hfd := hasGradientAt_iff_hasFDerivAt.mp
      ((hφcd.differentiableOn one_ne_zero x₀ hx₀U).differentiableAt
        (hU.mem_nhds hx₀U)).hasGradientAt
    have hd1 : HasDerivAt (φ ∘ γ) (inner ℝ (gradient φ x₀) v) 0 := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hfd.comp_hasDerivAt 0 hγd
    have h0 : inner ℝ (gradient φ x₀) v = 0 := hd1.unique hd0
    have hνeq' : ν = ‖gradient φ x₀‖⁻¹ • gradient φ x₀ := hνeq
    rw [real_inner_comm, hνeq', real_inner_smul_left, h0, mul_zero]
  obtain ⟨δ₂, hδ₂, hpath⟩ := exists_frontier_c1_path hΩ hx₀
  have hint_id : ∀ y ∈ Metric.ball x₀ δ₂ ∩ frontier Ω,
      ∃ (σ σ' : ℝ → EuclideanSpace ℝ (Fin n)),
        (∀ s ∈ Set.Icc (0 : ℝ) 1, σ s ∈ frontier Ω) ∧
        ContinuousOn σ (Set.Icc 0 1) ∧ ContinuousOn σ' (Set.Icc 0 1) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1,
          projTan ν (σ' s) = projTan ν (y - x₀)) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖σ' s‖ ≤ 5 * ‖y - x₀‖ ∧ ‖σ s - x₀‖ ≤ 5 * ‖y - x₀‖) ∧
        u y - u x₀ = ∫ s in (0 : ℝ)..1, inner ℝ (g (σ s)) (σ' s) := by
    intro y hy
    obtain ⟨σ, σ', hσ0, hσ1, hσfr, hσc, hσ'c, hσd, hσ'orth, hproj, hbd⟩ := hpath y hy
    refine ⟨σ, σ', hσfr, hσc, hσ'c, hproj, hbd, ?_⟩
    have hftc_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        u_eps ε y - u_eps ε x₀ =
          ∫ s in (0 : ℝ)..1, inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s) := by
      filter_upwards [hcd] with ε hε
      have hfd_u : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (u_eps ε ∘ σ)
            (inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s)) s := by
        intro s hs
        have hgu := (hε.differentiable one_ne_zero (σ s)).hasGradientAt
        have hcomp : HasDerivAt (u_eps ε ∘ σ) (inner ℝ (gradient (u_eps ε) (σ s)) (σ' s)) s := by
          simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
            (hasGradientAt_iff_hasFDerivAt.mp hgu).comp_hasDerivAt s (hσd s hs)
        have htan_eq : inner ℝ (gradient (u_eps ε) (σ s)) (σ' s) =
            inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s) := by
          have horth' : inner ℝ (outwardNormal Ω (σ s)) (σ' s) = 0 := by
            rw [real_inner_comm]; exact hσ'orth s ⟨hs.1.le, hs.2.le⟩
          rw [tangentialGradient_def, projTan_def, inner_sub_left, real_inner_smul_left,
            horth', mul_zero, sub_zero]
        rwa [htan_eq] at hcomp
      have hcont_d : ContinuousOn
          (fun s ↦ inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s)) (Set.Icc 0 1) :=
        ((continuousOn_tangentialGradient_of_contDiff hΩ hε).comp hσc hσfr).inner hσ'c
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (hε.continuous.continuousOn.comp hσc fun _ _ ↦ Set.mem_univ _) hfd_u
        (hcont_d.intervalIntegrable_of_Icc zero_le_one)
      simpa [hσ0, hσ1] using hftc.symm
    have hlhs : Tendsto (fun ε ↦ u_eps ε y - u_eps ε x₀) (𝓝[>] (0 : ℝ)) (𝓝 (u y - u x₀)) :=
      (hu.tendsto_at hy.2).sub (hu.tendsto_at hx₀)
    have hrhs : Tendsto
        (fun ε ↦ ∫ s in (0 : ℝ)..1, inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s))
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in (0 : ℝ)..1, inner ℝ (g (σ s)) (σ' s))) := by
      rw [Metric.tendsto_nhds]
      intro η hη
      set B := 5 * ‖y - x₀‖ + 1
      have hB : 0 < B := by positivity
      have hunif := Metric.tendstoUniformlyOn_iff.mp hg (η / B) (by positivity)
      filter_upwards [hunif, hcd] with ε hε_u hε_cd
      rw [Real.dist_eq]
      have hcont_g : ContinuousOn (fun s ↦ inner ℝ (g (σ s)) (σ' s)) (Set.Icc 0 1) :=
        (hg_cont.comp hσc hσfr).inner hσ'c
      have hcont_e : ContinuousOn
          (fun s ↦ inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s)) (Set.Icc 0 1) :=
        ((continuousOn_tangentialGradient_of_contDiff hΩ hε_cd).comp hσc hσfr).inner hσ'c
      rw [← intervalIntegral.integral_sub (hcont_e.intervalIntegrable_of_Icc zero_le_one)
        (hcont_g.intervalIntegrable_of_Icc zero_le_one), ← Real.norm_eq_abs]
      calc ‖∫ s in (0 : ℝ)..1,
            (inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s) - inner ℝ (g (σ s)) (σ' s))‖
          ≤ ∫ s in (0 : ℝ)..1,
            ‖inner ℝ (tangentialGradient Ω (u_eps ε) (σ s)) (σ' s) -
              inner ℝ (g (σ s)) (σ' s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ _s in (0 : ℝ)..1, (η / B) * (5 * ‖y - x₀‖) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              ((hcont_e.sub hcont_g).norm.intervalIntegrable_of_Icc zero_le_one)
              (continuous_const.intervalIntegrable 0 1) fun s hs ↦ ?_
            rw [← inner_sub_left, Real.norm_eq_abs]
            have h1 := (hε_u (σ s) (hσfr s hs)).le
            rw [dist_comm, dist_eq_norm] at h1
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul h1 (hbd s hs).1 (norm_nonneg _) (by positivity))
        _ = (η / B) * (5 * ‖y - x₀‖) := by simp
        _ < η := by
            rw [div_mul_eq_mul_div, div_lt_iff₀ hB]
            nlinarith [norm_nonneg (y - x₀)]
    exact tendsto_nhds_unique hlhs (hrhs.congr' (hftc_eps.mono fun _ h ↦ h.symm))
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hM : 0 < 5 * (‖v‖ + 1) := by positivity
  obtain ⟨r₁, hr₁, hg_ball⟩ := Metric.continuousWithinAt_iff.mp (hg_cont x₀ hx₀)
    (ε / (2 * (5 * (‖v‖ + 1)))) (by positivity)
  have hγ_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hγd).bound
    (show 0 < min 1 (ε / (2 * (‖g x₀‖ + 1))) by positivity)
  have hγ_small : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ Metric.ball x₀ (min δ₂ (r₁ / 6)) :=
    hγd.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds x₀ (lt_min hδ₂ (by positivity)))
  filter_upwards [hγfr, hγ_o, hγ_small] with t htfr hto htsmall
  simp only [zero_add, Function.comp_apply, smul_eq_mul] at hto ⊢
  have hdist_lt : ‖γ t - x₀‖ < min δ₂ (r₁ / 6) := by
    simpa [Metric.mem_ball, dist_eq_norm] using htsmall
  obtain ⟨σ, σ', hσfr, hσc, hσ'c, hproj, hbd, hu_eq⟩ :=
    hint_id (γ t)
      ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hdist_lt.trans_le (min_le_left _ _)), htfr⟩
  have hdiff_le : ‖γ t - x₀ - t • v‖ ≤ min 1 (ε / (2 * (‖g x₀‖ + 1))) * |t| := by
    simpa [Real.norm_eq_abs, x₀] using hto
  have hγ_le : ‖γ t - x₀‖ ≤ (‖v‖ + 1) * |t| := by
    have h1 : ‖γ t - x₀‖ ≤ ‖γ t - x₀ - t • v‖ + ‖t • v‖ := by
      simpa [sub_add_cancel] using norm_add_le (γ t - x₀ - t • v) (t • v)
    have h2 : ‖γ t - x₀ - t • v‖ ≤ 1 * |t| :=
      hdiff_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _))
    rw [norm_smul, Real.norm_eq_abs] at h1
    linarith
  have hconst_t : t * inner ℝ (g x₀) v = ∫ _s in (0 : ℝ)..1, inner ℝ (g x₀) (t • v) := by
    simp [real_inner_smul_right]
  have hsub_t := intervalIntegral.integral_sub
    (a := (0 : ℝ)) (b := 1) (μ := volume)
    (f := fun s : ℝ ↦ inner ℝ (g (σ s)) (σ' s))
    (g := fun _s : ℝ ↦ inner ℝ (g x₀) (t • v))
    (((hg_cont.comp hσc hσfr).inner hσ'c).intervalIntegrable_of_Icc zero_le_one)
    (continuous_const.intervalIntegrable 0 1)
  rw [hu_eq, hconst_t, ← hsub_t, Real.norm_eq_abs]
  calc ‖∫ s in (0 : ℝ)..1, (inner ℝ (g (σ s)) (σ' s) - inner ℝ (g x₀) (t • v))‖
      ≤ ∫ s in (0 : ℝ)..1, ‖inner ℝ (g (σ s)) (σ' s) - inner ℝ (g x₀) (t • v)‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _s in (0 : ℝ)..1, ε * |t| := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((((hg_cont.comp hσc hσfr).inner hσ'c).sub
            continuousOn_const).norm.intervalIntegrable_of_Icc zero_le_one)
          (continuous_const.intervalIntegrable 0 1) fun s hs ↦ ?_
        have hsplit : inner ℝ (g (σ s)) (σ' s) - inner ℝ (g x₀) (t • v) =
            inner ℝ (g (σ s) - g x₀) (σ' s) + inner ℝ (g x₀) (σ' s - t • v) := by
          rw [inner_sub_left, inner_sub_right]; ring
        rw [Real.norm_eq_abs, hsplit]
        have hterm1 : |inner ℝ (g (σ s) - g x₀) (σ' s)| ≤ (ε / 2) * |t| := by
          have hσ_dist : dist (σ s) x₀ < r₁ := by
            rw [dist_eq_norm]
            have h1 := (hbd s hs).2
            have h2 : ‖γ t - x₀‖ < r₁ / 6 := hdist_lt.trans_le (min_le_right _ _)
            linarith
          have hg_le : ‖g (σ s) - g x₀‖ ≤ ε / (2 * (5 * (‖v‖ + 1))) := by
            have := (hg_ball (hσfr s hs) hσ_dist).le
            rwa [dist_eq_norm] at this
          have hσ'_le : ‖σ' s‖ ≤ 5 * (‖v‖ + 1) * |t| := by
            calc ‖σ' s‖ ≤ 5 * ‖γ t - x₀‖ := (hbd s hs).1
              _ ≤ 5 * ((‖v‖ + 1) * |t|) := by gcongr
              _ = 5 * (‖v‖ + 1) * |t| := by ring
          calc |inner ℝ (g (σ s) - g x₀) (σ' s)|
              ≤ ‖g (σ s) - g x₀‖ * ‖σ' s‖ := abs_real_inner_le_norm _ _
            _ ≤ (ε / (2 * (5 * (‖v‖ + 1)))) * (5 * (‖v‖ + 1) * |t|) :=
                mul_le_mul hg_le hσ'_le (norm_nonneg _) (by positivity)
            _ = (ε / 2) * |t| := by field_simp [hM.ne']
        have hterm2 : |inner ℝ (g x₀) (σ' s - t • v)| ≤ (ε / 2) * |t| := by
          have hinner_eq : inner ℝ (g x₀) (σ' s - t • v) =
              inner ℝ (g x₀) (projTan ν (γ t - x₀ - t • v)) := by
            have h1 : inner ℝ (g x₀) (σ' s) = inner ℝ (g x₀) (projTan ν (σ' s)) := by
              rw [projTan_def, inner_sub_right, real_inner_smul_right, hg_orth x₀ hx₀, mul_zero,
                sub_zero]
            have h2 : projTan ν (t • v) = t • v :=
              projTan_eq_self_of_inner_zero (by rw [real_inner_smul_left, hv_orth, mul_zero])
            have h3 : projTan ν (γ t - x₀ - t • v) = projTan ν (γ t - x₀) - projTan ν (t • v) := by
              simp only [projTan_def, inner_sub_left, sub_smul]; abel
            rw [inner_sub_right, h1, hproj s hs, h3, h2, inner_sub_right]
          rw [hinner_eq]
          have hdiff2 : ‖γ t - x₀ - t • v‖ ≤ (ε / (2 * (‖g x₀‖ + 1))) * |t| :=
            hdiff_le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _))
          calc |inner ℝ (g x₀) (projTan ν (γ t - x₀ - t • v))|
              ≤ ‖g x₀‖ * ‖projTan ν (γ t - x₀ - t • v)‖ := abs_real_inner_le_norm _ _
            _ ≤ ‖g x₀‖ * ‖γ t - x₀ - t • v‖ :=
                mul_le_mul_of_nonneg_left (norm_projTan_le hνnorm _) (norm_nonneg _)
            _ ≤ ‖g x₀‖ * ((ε / (2 * (‖g x₀‖ + 1))) * |t|) :=
                mul_le_mul_of_nonneg_left hdiff2 (norm_nonneg _)
            _ ≤ (‖g x₀‖ + 1) * ((ε / (2 * (‖g x₀‖ + 1))) * |t|) := by
                gcongr; linarith
            _ = (ε / 2) * |t| := by
                have hpos : (0 : ℝ) < ‖g x₀‖ + 1 := by positivity
                field_simp [hpos.ne']
        exact (abs_add_le _ _).trans (by linarith)
    _ = ε * |t| := by simp

/-- Reusable criterion for `TendstoC1OnFrontier Ω u_eps u` from uniform convergence of `u_eps`
and of its tangential gradients on `frontier Ω`. -/
theorem tendstoC1OnFrontier_of_uniform_tangentialGradient {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsC1BoundedOpen n Ω) {u_eps : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ContDiff ℝ 1 (u_eps ε))
    (hu : TendstoUniformlyOn u_eps u (𝓝[>] (0 : ℝ)) (frontier Ω))
    (hg : TendstoUniformlyOn (fun ε ↦ tangentialGradient Ω (u_eps ε)) g (𝓝[>] (0 : ℝ))
      (frontier Ω)) :
    TendstoC1OnFrontier Ω u_eps u := by
  rw [tendstoC1OnFrontier_def]
  exact ⟨g, isC1OnFrontier_of_uniform_tangentialGradient hΩ hcd hu hg, hcd, hu, hg⟩

end FrontierLimit

end Papers.arxiv_2212_01530
