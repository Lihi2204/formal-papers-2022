module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.ContinuityPDE

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Appendix A Calculus Identities and Divergence Nonnegativity

Wasserstein time-derivative formulas along a continuity equation for Rényi divergence, KL
divergence, and reverse KL divergence, together with Jensen nonnegativity proofs from Appendix A
of *Improved Stein Variational Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`,
Lukang Sun and Peter Richtárik), proved under standard Lean axioms.

## Main declarations

* `eventually_integrable_rpow_ratio_mul`: local integrability of $(\rho_t/\pi)^{\alpha-1}\rho_t$
  near $t_0$ from integrability at $t_0$ and a dominated derivative bound.
* `hasDerivAt_densityMeasure_integral_rpow`: time derivative of
  $\int (\rho_t/\pi)^{\alpha-1}\rho_t\, dx$ along a continuity equation.
* `hasDerivAt_renyiDiv_continuityEq`, `hasDerivAt_klDiv_continuityEq`,
  `hasDerivAt_revKlDiv_continuityEq`: Appendix A Wasserstein time-derivative identities for
  Rényi, KL, and reverse KL divergences.
* `renyiDiv_densityMeasure_nonneg_by_jensen`, `klDiv_densityMeasure_nonneg_by_jensen`:
  Jensen nonnegativity proofs for Rényi and KL divergences on smooth probability densities.

## Source correspondence

* `iclr2023_conference.tex:474-526` (`\label{apdx:calculus}`): Appendix A calculus identities
  and Jensen nonnegativity.
-/

public section

namespace Papers.arxiv_2210_00462

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal InnerProductSpace

/-! ### Appendix A Calculus Identities and Divergence Nonnegativity -/

section AppendixACalculus

private lemma eventually_aestronglyMeasurable_rpow_ratio_mul {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ α : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π) :
    ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ (ρ t x / π x) ^ (α - 1) * ρ t x) volume := by
  filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
  have hρt := hρ_prob t ht
  exact (((hρt.continuous.div hπ.continuous fun x ↦ (hπ.pos x).ne').rpow_const
    fun x ↦ Or.inl (div_pos (hρt.pos x) (hπ.pos x)).ne').mul
    hρt.continuous).aestronglyMeasurable

private lemma hasDerivAt_rpow_ratio_mul {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t α : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (ht : t ∈ Ioo a b)
    (hρ_prob : ∀ s ∈ Ioo a b, IsSmoothProbDensity (ρ s))
    (hπ : IsSmoothProbDensity π)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ)) :
    HasDerivAt (fun s ↦ (ρ s x / π x) ^ (α - 1) * ρ s x)
      (α * (ρ t x / π x) ^ (α - 1) * deriv (fun s ↦ ρ s x) t) t := by
  have hρt := hρ_prob t ht
  have hρ_d : HasDerivAt (fun u ↦ ρ u x) (deriv (fun u ↦ ρ u x) t) t :=
    hasDerivAt_uncurry_time ht hρ_diff
  have hpow : HasDerivAt (fun u ↦ (ρ u x / π x) ^ α)
      (α * (ρ t x / π x) ^ (α - 1) * (deriv (fun u ↦ ρ u x) t / π x)) t := by
    have hr := (hρ_d.div_const (π x)).rpow_const (p := α)
      (Or.inl (div_pos (hρt.pos x) (hπ.pos x)).ne')
    convert hr using 1; ring
  have hmul := hpow.mul_const (π x)
  have heq : (fun u ↦ (ρ u x / π x) ^ α * π x) =ᶠ[𝓝 t]
      fun u ↦ (ρ u x / π x) ^ (α - 1) * ρ u x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    have hρu := (hρ_prob u hu).pos x
    have hπx := hπ.pos x
    conv_lhs =>
      rw [show α = (α - 1) + 1 by ring, Real.rpow_add (div_pos hρu hπx), Real.rpow_one]
    field_simp [hπx.ne']
  refine (hmul.congr_of_eventuallyEq heq.symm).congr_deriv ?_
  field_simp [(hπ.pos x).ne']

/-- Local integrability of $x \mapsto (\rho_t(x)/\pi(x))^{\alpha - 1} \rho_t(x)$ near `t₀`
from integrability at `t₀` and a locally uniform integrable derivative bound. -/
theorem eventually_integrable_rpow_ratio_mul {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ α : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ (ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |α * (ρ t x / π x) ^ (α - 1) * deriv (fun s ↦ ρ s x) t| ≤ B x) :
    ∀ᶠ t in 𝓝 t₀, Integrable (fun x ↦ (ρ t x / π x) ^ (α - 1) * ρ t x) := by
  obtain ⟨s, B, hs_mem, hs_sub, hB_int, hB_le⟩ := hdom
  have hmeas : ∀ᶠ t in 𝓝 t₀,
      AEStronglyMeasurable (fun x ↦ (ρ t x / π x) ^ (α - 1) * ρ t x) volume :=
    eventually_aestronglyMeasurable_rpow_ratio_mul ht₀ hρ_prob hπ
  rcases Metric.mem_nhds_iff.1 hs_mem with ⟨δ, hδ_pos, hδ⟩
  filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos, hmeas] with t ht ht_m
  have hbd : ∀ x, ‖(ρ t x / π x) ^ (α - 1) * ρ t x‖ ≤
      ‖(ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x‖ + δ * B x := by
    intro x
    have hdiff_s : ∀ u ∈ Metric.ball t₀ δ,
        HasDerivAt (fun s ↦ (ρ s x / π x) ^ (α - 1) * ρ s x)
          (α * (ρ u x / π x) ^ (α - 1) * deriv (fun s ↦ ρ s x) u) u :=
      fun u hu ↦ hasDerivAt_rpow_ratio_mul (hs_sub (hδ hu)) hρ_prob hπ hρ_diff
    have hmvt := (convex_ball t₀ δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ (ρ s x / π x) ^ (α - 1) * ρ s x)
      (fun u hu ↦ (hdiff_s u hu).hasDerivWithinAt)
      (fun u hu ↦ by rw [Real.norm_eq_abs]; exact hB_le x u (hδ hu))
      (Metric.mem_ball_self hδ_pos) ht
    have hdist : ‖t - t₀‖ ≤ δ := by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (Metric.mem_ball.1 ht).le
    have htri := norm_le_norm_add_norm_sub'
      ((ρ t x / π x) ^ (α - 1) * ρ t x) ((ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x)
    have hBnn : 0 ≤ B x := (abs_nonneg _).trans (hB_le x t₀ (mem_of_mem_nhds hs_mem))
    nlinarith [mul_le_mul_of_nonneg_left hdist hBnn]
  exact (hF_int.norm.add (hB_int.const_mul δ)).mono' ht_m (ae_of_all _ hbd)

private lemma contDiff_slice_and_vel {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ)) :
    ContDiff ℝ 1 (ρ t₀) ∧ ContDiff ℝ 1 (v t₀) ∧
      Differentiable ℝ (fun y ↦ ρ t₀ y • v t₀ y) := by
  have hρt₀ : ContDiff ℝ 1 (ρ t₀) :=
    hρ_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x ↦ ⟨ht₀, mem_univ x⟩
  have hvt₀ : ContDiff ℝ 1 (v t₀) :=
    hv_diff.comp_contDiff (contDiff_const.prodMk contDiff_id) fun x ↦ ⟨ht₀, mem_univ x⟩
  exact ⟨hρt₀, hvt₀, (hρt₀.smul hvt₀).differentiable one_ne_zero⟩

/-- Time derivative of $\int (\rho_t/\pi)^{\alpha - 1} \rho_t\, dx$ along a continuity equation
$\partial_t \rho_t + \mathrm{div}(\rho_t v_t) = 0$ for $\alpha \in \mathbb{R}$. -/
theorem hasDerivAt_densityMeasure_integral_rpow {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ α : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hpde : ∀ t ∈ Ioo a b, ∀ x,
      deriv (fun s ↦ ρ s x) t + eucDiv (fun y ↦ ρ t y • v t y) x = 0)
    (hF_int : Integrable (fun x ↦ (ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |α * (ρ t x / π x) ^ (α - 1) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦
      ((ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x) • v t₀ x))
    (hdiv_int : Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x) • v t₀ x))) :
    HasDerivAt (fun t ↦ ∫ x, (ρ t x / π x) ^ (α - 1) * ρ t x)
      (α * (α - 1) * ∫ x, (ρ t₀ x / π x) ^ (α - 1) *
        ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ ∂(densityMeasure (ρ t₀))) t₀ := by
  obtain ⟨s, B, hs_mem, hs_sub, hB_int, hB_le⟩ := hdom
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (ρ t x / π x) ^ (α - 1) * ρ t x
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    α * (ρ t x / π x) ^ (α - 1) * deriv (fun u ↦ ρ u x) t
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume :=
    eventually_aestronglyMeasurable_rpow_ratio_mul ht₀ hρ_prob hπ
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have hρt₀ := hρ_prob t₀ ht₀
    have h1 : Continuous (fun x ↦ α * (ρ t₀ x / π x) ^ (α - 1)) :=
      continuous_const.mul ((hρt₀.continuous.div hπ.continuous
        fun x ↦ (hπ.pos x).ne').rpow_const
        fun x ↦ Or.inl (div_pos (hρt₀.pos x) (hπ.pos x)).ne')
    exact (h1.mul (continuous_deriv_uncurry_time ht₀ hρ_diff)).aestronglyMeasurable
  have h_diff : ∀ᵐ x, ∀ t ∈ s, HasDerivAt (F · x) (F' t x) t :=
    ae_of_all _ fun _ _ ht ↦ hasDerivAt_rpow_ratio_mul (hs_sub ht) hρ_prob hπ hρ_diff
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas
    hF_int hF'_meas (ae_of_all _ fun x t ht ↦ hB_le x t ht) hB_int h_diff
  have hρt₀ := hρ_prob t₀ ht₀
  obtain ⟨hρt₀_diff, hvt₀_diff, hρv_diff⟩ := contDiff_slice_and_vel ht₀ hρ_diff hv_diff
  have hratio_diff : ContDiff ℝ 1 (fun x ↦ (ρ t₀ x / π x) ^ (α - 1)) :=
    (hρt₀_diff.div hπ.contDiff fun x ↦ (hπ.pos x).ne').rpow_const_of_ne
      fun x ↦ (div_pos (hρt₀.pos x) (hπ.pos x)).ne'
  have hW_diff : ContDiff ℝ 1 (fun x ↦ ((ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x) • v t₀ x) :=
    (hratio_diff.mul hρt₀_diff).smul hvt₀_diff
  have hibp := integral_eucDiv_eq_zero hW_diff hvec_int hdiv_int
  have hgrad_pow : ∀ x,
      gradient (fun y ↦ (ρ t₀ y / π y) ^ (α - 1)) x =
        ((α - 1) * (ρ t₀ x / π x) ^ (α - 1)) • logRatioGrad (ρ t₀) π x := by
    intro x
    have hlog_d : DifferentiableAt ℝ (fun y ↦ Real.log (ρ t₀ y / π y)) x :=
      ((hρt₀_diff.div hπ.contDiff fun y ↦ (hπ.pos y).ne').differentiable one_ne_zero x).log
        (div_pos (hρt₀.pos x) (hπ.pos x)).ne'
    have hexp_eq : (fun y ↦ (ρ t₀ y / π y) ^ (α - 1)) =
        fun y ↦ Real.exp ((α - 1) * Real.log (ρ t₀ y / π y)) := by
      ext y
      rw [Real.rpow_def_of_pos (div_pos (hρt₀.pos y) (hπ.pos y)), mul_comm]
    have hg1 : HasGradientAt (fun y ↦ (α - 1) * Real.log (ρ t₀ y / π y))
        ((α - 1) • logRatioGrad (ρ t₀) π x) x := by
      have hgr : gradient (fun y ↦ (α - 1) * Real.log (ρ t₀ y / π y)) x =
          (α - 1) • logRatioGrad (ρ t₀) π x := by
        change gradient ((α - 1) • fun y ↦ Real.log (ρ t₀ y / π y)) x = _
        rw [TauCeti.gradient_const_smul, starRingEnd_apply, star_trivial, logRatioGrad_def]
      exact hgr ▸ (hlog_d.const_mul (α - 1)).hasGradientAt
    have hexp' : HasGradientAt (fun y ↦ Real.exp ((α - 1) * Real.log (ρ t₀ y / π y)))
        (Real.exp ((α - 1) * Real.log (ρ t₀ x / π x)) •
          ((α - 1) • logRatioGrad (ρ t₀) π x)) x :=
      (Real.hasDerivAt_exp ((α - 1) * Real.log (ρ t₀ x / π x))).comp_hasGradientAt
        (g := fun y ↦ (α - 1) * Real.log (ρ t₀ y / π y)) hg1
    rw [hexp_eq, hexp'.gradient, smul_smul,
      mul_comm (α - 1) (Real.log (ρ t₀ x / π x)),
      ← Real.rpow_def_of_pos (div_pos (hρt₀.pos x) (hπ.pos x)),
      mul_comm ((ρ t₀ x / π x) ^ (α - 1)) (α - 1)]
  have hprod : ∀ x,
      eucDiv (fun y ↦ ((ρ t₀ y / π y) ^ (α - 1) * ρ t₀ y) • v t₀ y) x =
      (ρ t₀ x / π x) ^ (α - 1) * eucDiv (fun y ↦ ρ t₀ y • v t₀ y) x +
        ((α - 1) * (ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x) *
          ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ := by
    intro x
    have hsm : (fun y ↦ ((ρ t₀ y / π y) ^ (α - 1) * ρ t₀ y) • v t₀ y) =
        fun y ↦ (ρ t₀ y / π y) ^ (α - 1) • (ρ t₀ y • v t₀ y) := by
      funext y; rw [mul_smul]
    rw [hsm, eucDiv_smul (hratio_diff.differentiable one_ne_zero x) (hρv_diff x),
      hgrad_pow, real_inner_smul_left, real_inner_smul_right]
    ring
  have hpde_sub : ∀ x,
      deriv (fun u ↦ ρ u x) t₀ = -eucDiv (fun y ↦ ρ t₀ y • v t₀ y) x := fun x ↦ by
    linarith [hpde t₀ ht₀ x]
  have hibp_eq : ∀ x,
      F' t₀ x =
        -(α * ((ρ t₀ x / π x) ^ (α - 1) * eucDiv (fun y ↦ ρ t₀ y • v t₀ y) x)) := fun x ↦ by
    dsimp [F']; rw [hpde_sub x]; ring
  have hfinal_pt : ∀ x,
      F' t₀ x +
        α * eucDiv (fun y ↦ ((ρ t₀ y / π y) ^ (α - 1) * ρ t₀ y) • v t₀ y) x =
      α * (α - 1) * (ρ t₀ x * ((ρ t₀ x / π x) ^ (α - 1) *
        ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ)) := fun x ↦ by
    rw [hprod x, hibp_eq x]; ring
  have hint_eq :
      ∫ x, F' t₀ x =
        α * (α - 1) * ∫ x, ρ t₀ x * ((ρ t₀ x / π x) ^ (α - 1) *
          ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ) := by
    have hsum := integral_add hF'_int (hdiv_int.const_mul α)
    rw [integral_const_mul, hibp, mul_zero, add_zero] at hsum
    rw [← hsum]
    have heq : (fun x ↦ F' t₀ x +
        α * eucDiv (fun y ↦ ((ρ t₀ y / π y) ^ (α - 1) * ρ t₀ y) • v t₀ y) x) =
        fun x ↦ (α * (α - 1)) * (ρ t₀ x * ((ρ t₀ x / π x) ^ (α - 1) *
          ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ)) := funext hfinal_pt
    rw [heq, integral_const_mul]
  have hI_eq :
      ∫ x, F' t₀ x =
        α * (α - 1) * ∫ x, (ρ t₀ x / π x) ^ (α - 1) *
          ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ ∂(densityMeasure (ρ t₀)) := by
    rw [integral_densityMeasure hρt₀.measurable (fun x ↦ (hρt₀.pos x).le)]
    simp_rw [smul_eq_mul]
    exact hint_eq
  exact hI_eq ▸ hderiv

private lemma integral_rpow_ratio_mul_pos {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hint : Integrable (fun x ↦ (ρ x / π x) ^ (α - 1) * ρ x)) :
    0 < ∫ x, (ρ x / π x) ^ (α - 1) * ρ x := by
  rw [integral_pos_iff_support_of_nonneg]
  · have hsupp : Function.support (fun x ↦ (ρ x / π x) ^ (α - 1) * ρ x) = univ := by
      ext x; simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (mul_pos (Real.rpow_pos_of_pos
        (div_pos (hρ.pos x) (hπ.pos x)) _) (hρ.pos x)).ne'
    rw [hsupp]
    exact isOpen_univ.measure_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) univ_nonempty
  · exact fun x ↦ mul_nonneg (Real.rpow_nonneg
      (div_pos (hρ.pos x) (hπ.pos x)).le _) (hρ.pos x).le
  · exact hint

/-- Appendix A (`\label{apdx:calculus}`, `iclr2023_conference.tex:474-483`): time derivative of
the Rényi divergence $D_\alpha(\rho_t \mid \pi)$ for $\alpha \in (0, 1) \cup (1, \infty)$ along a
continuity equation $\partial_t \rho_t + \mathrm{div}(\rho_t v_t) = 0$. -/
theorem hasDerivAt_renyiDiv_continuityEq {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ : ℝ} {α : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t)) v a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ (ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |α * (ρ t x / π x) ^ (α - 1) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦
      ((ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x) • v t₀ x))
    (hdiv_int : Integrable (eucDiv (fun x ↦
      ((ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x) • v t₀ x))) :
    HasDerivAt
      (fun t ↦ (InformationTheory.renyiDiv (ENNReal.ofReal α)
        (densityMeasure (ρ t)) (densityMeasure π)).toReal)
      (α * (∫ x, (ρ t₀ x / π x) ^ (α - 1) * ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ
        ∂(densityMeasure (ρ t₀))) /
        ∫ x, (ρ t₀ x / π x) ^ (α - 1) ∂(densityMeasure (ρ t₀))) t₀ := by
  have hpde := isContinuityEquation_implies_pde hce
    (fun t ht x ↦ ((hρ_prob t ht).pos x).le) hρ_diff hv_diff
  have hI_deriv := hasDerivAt_densityMeasure_integral_rpow ht₀ hρ_prob hπ hρ_diff
    hv_diff hpde hF_int hdom hvec_int hdiv_int
  have hI_pos := integral_rpow_ratio_mul_pos (hρ_prob t₀ ht₀) hπ hF_int
  have hlog := (hI_deriv.log hI_pos.ne').div_const (α - 1)
  have hI_ev := eventually_integrable_rpow_ratio_mul ht₀ hρ_prob hπ hρ_diff hF_int hdom
  have hF_loc : ∀ᶠ t in 𝓝 t₀,
      (InformationTheory.renyiDiv (ENNReal.ofReal α) (densityMeasure (ρ t))
        (densityMeasure π)).toReal =
      Real.log (∫ x, (ρ t x / π x) ^ (α - 1) * ρ t x) / (α - 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀, hI_ev] with t ht hint
    rw [show ENNReal.ofReal α = ENNReal.ofReal ((α - 1) + 1) by ring_nf,
      renyiDiv_densityMeasure_eq (hρ_prob t ht) hπ (by linarith) (sub_ne_zero.2 hα₁) hint]
  have hρt₀ := hρ_prob t₀ ht₀
  refine (hlog.congr_of_eventuallyEq hF_loc).congr_deriv ?_
  have hden : ∫ x, (ρ t₀ x / π x) ^ (α - 1) ∂(densityMeasure (ρ t₀)) =
      ∫ x, (ρ t₀ x / π x) ^ (α - 1) * ρ t₀ x := by
    rw [integral_densityMeasure hρt₀.measurable (fun x ↦ (hρt₀.pos x).le)]
    simp_rw [smul_eq_mul, mul_comm (ρ t₀ _)]
  have h1 : α - 1 ≠ 0 := sub_ne_zero.2 hα₁
  rw [hden]
  field_simp [h1]

/-- Appendix A (`\label{apdx:calculus}`, `iclr2023_conference.tex:485-492`): time derivative of
the KL divergence $\mathrm{KL}(\rho_t \mid \pi)$ along a continuity equation
$\partial_t \rho_t + \mathrm{div}(\rho_t v_t) = 0$. -/
theorem hasDerivAt_klDiv_continuityEq {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t)) v a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ Real.log (ρ t₀ x / π x) * ρ t₀ x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |(1 + Real.log (ρ t x / π x)) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦
      ((1 + Real.log (ρ t₀ x / π x)) * ρ t₀ x) • v t₀ x))
    (hdiv_int : Integrable (eucDiv (fun x ↦
      ((1 + Real.log (ρ t₀ x / π x)) * ρ t₀ x) • v t₀ x))) :
    HasDerivAt
      (fun t ↦ (InformationTheory.klDiv (densityMeasure (ρ t)) (densityMeasure π)).toReal)
      (∫ x, ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ ∂(densityMeasure (ρ t₀))) t₀ := by
  have hpde := isContinuityEquation_implies_pde hce
    (fun t ht x ↦ ((hρ_prob t ht).pos x).le) hρ_diff hv_diff
  obtain ⟨s, B, hs_mem, hs_sub, hB_int, hB_le⟩ := hdom
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ Real.log (ρ t x / π x) * ρ t x
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (1 + Real.log (ρ t x / π x)) * deriv (fun u ↦ ρ u x) t
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    have hρt := hρ_prob t ht
    exact ((hρt.continuous.div hπ.continuous fun x ↦ (hπ.pos x).ne').log
      (fun x ↦ (div_pos (hρt.pos x) (hπ.pos x)).ne') |>.mul
      hρt.continuous).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have hρt₀ := hρ_prob t₀ ht₀
    exact ((continuous_const.add ((hρt₀.continuous.div hπ.continuous
      fun x ↦ (hπ.pos x).ne').log fun x ↦ (div_pos (hρt₀.pos x) (hπ.pos x)).ne')).mul
      (continuous_deriv_uncurry_time ht₀ hρ_diff)).aestronglyMeasurable
  have h_diff : ∀ᵐ x, ∀ t ∈ s, HasDerivAt (F · x) (F' t x) t := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have htI := hs_sub ht
    have hρt := hρ_prob t htI
    have hρ_d : HasDerivAt (fun u ↦ ρ u x) (deriv (fun u ↦ ρ u x) t) t :=
      hasDerivAt_uncurry_time htI hρ_diff
    have hlog_d : HasDerivAt (fun u ↦ Real.log (ρ u x / π x))
        (deriv (fun u ↦ ρ u x) t / ρ t x) t := by
      convert (hρ_d.div_const (π x)).log (div_pos (hρt.pos x) (hπ.pos x)).ne' using 1
      field_simp [(hπ.pos x).ne', (hρt.pos x).ne']
    refine (hlog_d.mul hρ_d).congr_deriv ?_
    dsimp [F']; field_simp [(hρt.pos x).ne']
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas
    hF_int hF'_meas (ae_of_all _ fun x t ht ↦ hB_le x t ht) hB_int h_diff
  have hρt₀ := hρ_prob t₀ ht₀
  obtain ⟨hρt₀_diff, hvt₀_diff, hρv_diff⟩ := contDiff_slice_and_vel ht₀ hρ_diff hv_diff
  have hlog_diff : ContDiff ℝ 1 (fun y ↦ 1 + Real.log (ρ t₀ y / π y)) :=
    contDiff_const.add ((hρt₀_diff.div hπ.contDiff fun x ↦ (hπ.pos x).ne').log
      fun x ↦ (div_pos (hρt₀.pos x) (hπ.pos x)).ne')
  have hW_diff : ContDiff ℝ 1 (fun y ↦ ((1 + Real.log (ρ t₀ y / π y)) * ρ t₀ y) • v t₀ y) :=
    (hlog_diff.mul hρt₀_diff).smul hvt₀_diff
  have hibp := integral_eucDiv_eq_zero hW_diff hvec_int hdiv_int
  have hgrad_1log : ∀ x,
      gradient (fun y ↦ 1 + Real.log (ρ t₀ y / π y)) x = logRatioGrad (ρ t₀) π x := by
    intro x
    have hlog_d : DifferentiableAt ℝ (fun y ↦ Real.log (ρ t₀ y / π y)) x :=
      ((hρt₀_diff.div hπ.contDiff fun y ↦ (hπ.pos y).ne').differentiable one_ne_zero x).log
        (div_pos (hρt₀.pos x) (hπ.pos x)).ne'
    change gradient ((fun _ ↦ (1 : ℝ)) + fun y ↦ Real.log (ρ t₀ y / π y)) x = _
    have h0 : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 :=
      (hasGradientAt_const x (1 : ℝ)).gradient
    rw [TauCeti.gradient_add (differentiableAt_const _) hlog_d, h0, zero_add, logRatioGrad_def]
  have hprod : ∀ x,
      eucDiv (fun y ↦ ((1 + Real.log (ρ t₀ y / π y)) * ρ t₀ y) • v t₀ y) x =
      (1 + Real.log (ρ t₀ x / π x)) * eucDiv (fun y ↦ ρ t₀ y • v t₀ y) x +
        ρ t₀ x * ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ := by
    intro x
    have hsm : (fun y ↦ ((1 + Real.log (ρ t₀ y / π y)) * ρ t₀ y) • v t₀ y) =
        fun y ↦ (1 + Real.log (ρ t₀ y / π y)) • (ρ t₀ y • v t₀ y) := by
      funext y; rw [mul_smul]
    rw [hsm, eucDiv_smul (hlog_diff.differentiable one_ne_zero x) (hρv_diff x),
      hgrad_1log, real_inner_smul_right]
  have hsum := integral_add hF'_int hdiv_int
  have hpde_sub : ∀ x,
      F' t₀ x + eucDiv (fun y ↦ ((1 + Real.log (ρ t₀ y / π y)) * ρ t₀ y) • v t₀ y) x =
        ρ t₀ x * ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ := by
    intro x
    rw [hprod x]
    dsimp [F']
    have h0 : deriv (fun u ↦ ρ u x) t₀ = -eucDiv (fun y ↦ ρ t₀ y • v t₀ y) x := by
      linarith [hpde t₀ ht₀ x]
    rw [h0]
    ring
  rw [hibp, add_zero] at hsum
  have hI_eq :
      ∫ x, F' t₀ x =
        ∫ x, ⟪logRatioGrad (ρ t₀) π x, v t₀ x⟫_ℝ ∂(densityMeasure (ρ t₀)) := by
    rw [integral_densityMeasure hρt₀.measurable (fun x ↦ (hρt₀.pos x).le)]
    simp_rw [smul_eq_mul, ← hpde_sub]
    exact hsum.symm
  have hF_loc : ∀ᶠ t in 𝓝 t₀,
      (InformationTheory.klDiv (densityMeasure (ρ t)) (densityMeasure π)).toReal =
        ∫ x, F t x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    exact klDiv_densityMeasure_eq (hρ_prob t ht) hπ
  exact (hderiv.congr_of_eventuallyEq hF_loc).congr_deriv hI_eq

/-- Appendix A (`\label{apdx:calculus}`, `iclr2023_conference.tex:493-503`): time derivative of
the reverse KL divergence $\mathrm{KL}(\pi \mid \rho_t)$ along a continuity equation
$\partial_t \rho_t + \mathrm{div}(\rho_t v_t) = 0$. -/
theorem hasDerivAt_revKlDiv_continuityEq {d : ℕ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {π : EuclideanSpace ℝ (Fin d) → ℝ}
    {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b)
    (hρ_prob : ∀ t ∈ Ioo a b, IsSmoothProbDensity (ρ t))
    (hπ : IsSmoothProbDensity π)
    (hce : TauCeti.IsContinuityEquation (fun t ↦ densityMeasure (ρ t)) v a b)
    (hρ_diff : ContDiffOn ℝ 1 (Function.uncurry ρ) (Ioo a b ×ˢ univ))
    (hv_diff : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo a b ×ˢ univ))
    (hF_int : Integrable (fun x ↦ Real.log (π x / ρ t₀ x) * π x))
    (hdom : ∃ (s : Set ℝ) (B : EuclideanSpace ℝ (Fin d) → ℝ),
      s ∈ 𝓝 t₀ ∧ s ⊆ Ioo a b ∧ Integrable B ∧
      ∀ x, ∀ t ∈ s,
        |-(π x / ρ t x) * deriv (fun s ↦ ρ s x) t| ≤ B x)
    (hvec_int : Integrable (fun x ↦ π x • v t₀ x))
    (hdiv_int : Integrable (eucDiv (fun x ↦ π x • v t₀ x))) :
    HasDerivAt
      (fun t ↦ (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ t))).toReal)
      (∫ x, ⟪-gradient (fun y ↦ π y / ρ t₀ y) x, v t₀ x⟫_ℝ ∂(densityMeasure (ρ t₀))) t₀ := by
  have hpde := isContinuityEquation_implies_pde hce
    (fun t ht x ↦ ((hρ_prob t ht).pos x).le) hρ_diff hv_diff
  obtain ⟨s, B, hs_mem, hs_sub, hB_int, hB_le⟩ := hdom
  let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ Real.log (π x / ρ t x) * π x
  let F' : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    -(π x / ρ t x) * deriv (fun u ↦ ρ u x) t
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    have hρt := hρ_prob t ht
    exact ((hπ.continuous.div hρt.continuous fun x ↦ (hρt.pos x).ne').log
      (fun x ↦ (div_pos (hπ.pos x) (hρt.pos x)).ne') |>.mul
      hπ.continuous).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' t₀) volume := by
    have hρt₀ := hρ_prob t₀ ht₀
    exact ((hπ.continuous.div hρt₀.continuous
      fun x ↦ (hρt₀.pos x).ne').neg.mul
      (continuous_deriv_uncurry_time ht₀ hρ_diff)).aestronglyMeasurable
  have h_diff : ∀ᵐ x, ∀ t ∈ s, HasDerivAt (F · x) (F' t x) t := by
    refine ae_of_all _ fun x t ht ↦ ?_
    have htI := hs_sub ht
    have hρt := hρ_prob t htI
    have hρ_d : HasDerivAt (fun u ↦ ρ u x) (deriv (fun u ↦ ρ u x) t) t :=
      hasDerivAt_uncurry_time htI hρ_diff
    have hdiv_d : HasDerivAt (fun u ↦ π x / ρ u x)
        (-(π x * deriv (fun u ↦ ρ u x) t / (ρ t x) ^ 2)) t := by
      have hc := (hasDerivAt_const t (π x)).div hρ_d (hρt.pos x).ne'
      convert hc using 1; ring
    have hlog_d := hdiv_d.log (div_pos (hπ.pos x) (hρt.pos x)).ne'
    refine (hlog_d.mul_const (π x)).congr_deriv ?_
    dsimp [F']; field_simp [(hρt.pos x).ne', (hπ.pos x).ne']
  obtain ⟨hF'_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas
    hF_int hF'_meas (ae_of_all _ fun x t ht ↦ hB_le x t ht) hB_int h_diff
  have hρt₀ := hρ_prob t₀ ht₀
  obtain ⟨hρt₀_diff, hvt₀_diff, hρv_diff⟩ := contDiff_slice_and_vel ht₀ hρ_diff hv_diff
  have hq_diff : ContDiff ℝ 1 (fun y ↦ π y / ρ t₀ y) :=
    hπ.contDiff.div hρt₀_diff fun x ↦ (hρt₀.pos x).ne'
  have hW_diff : ContDiff ℝ 1 (fun y ↦ π y • v t₀ y) := hπ.contDiff.smul hvt₀_diff
  have hibp := integral_eucDiv_eq_zero hW_diff hvec_int hdiv_int
  have hprod : ∀ x,
      eucDiv (fun y ↦ π y • v t₀ y) x =
      (π x / ρ t₀ x) * eucDiv (fun y ↦ ρ t₀ y • v t₀ y) x +
        ρ t₀ x * ⟪gradient (fun y ↦ π y / ρ t₀ y) x, v t₀ x⟫_ℝ := by
    intro x
    have hsm : (fun y ↦ π y • v t₀ y) =
        fun y ↦ (π y / ρ t₀ y) • (ρ t₀ y • v t₀ y) := by
      funext y; rw [← mul_smul, div_mul_cancel₀ _ (hρt₀.pos y).ne']
    rw [hsm, eucDiv_smul (hq_diff.differentiable one_ne_zero x) (hρv_diff x),
      real_inner_smul_right]
  have hpde_sub : ∀ x,
      eucDiv (fun y ↦ π y • v t₀ y) x - F' t₀ x =
        ρ t₀ x * ⟪gradient (fun y ↦ π y / ρ t₀ y) x, v t₀ x⟫_ℝ := by
    intro x
    rw [hprod x]
    dsimp [F']
    have h0 : deriv (fun u ↦ ρ u x) t₀ = -eucDiv (fun y ↦ ρ t₀ y • v t₀ y) x := by
      linarith [hpde t₀ ht₀ x]
    rw [h0]; ring
  have hsub := integral_sub hdiv_int hF'_int
  rw [hibp, zero_sub] at hsub
  have hI_eq :
      ∫ x, F' t₀ x =
        ∫ x, ⟪-gradient (fun y ↦ π y / ρ t₀ y) x, v t₀ x⟫_ℝ ∂(densityMeasure (ρ t₀)) := by
    rw [integral_densityMeasure hρt₀.measurable (fun x ↦ (hρt₀.pos x).le)]
    simp_rw [smul_eq_mul, inner_neg_left, mul_neg, integral_neg]
    have hcongr : (fun x ↦ ρ t₀ x * ⟪gradient (fun y ↦ π y / ρ t₀ y) x, v t₀ x⟫_ℝ) =
        fun x ↦ eucDiv (fun y ↦ π y • v t₀ y) x - F' t₀ x :=
      funext fun x ↦ (hpde_sub x).symm
    rw [hcongr, hsub, neg_neg]
  have hF_loc : ∀ᶠ t in 𝓝 t₀,
      (InformationTheory.klDiv (densityMeasure π) (densityMeasure (ρ t))).toReal =
        ∫ x, F t x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht₀] with t ht
    exact klDiv_densityMeasure_eq hπ (hρ_prob t ht)
  exact (hderiv.congr_of_eventuallyEq hF_loc).congr_deriv hI_eq

private lemma ratio_densityMeasure_mem_and_integral {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π) :
    (∀ᵐ x ∂(densityMeasure π), ρ x / π x ∈ Set.Ici (0 : ℝ)) ∧
      Integrable (fun x ↦ ρ x / π x) (densityMeasure π) ∧
      ∫ x, ρ x / π x ∂(densityMeasure π) = 1 := by
  refine ⟨ae_of_all _ fun x ↦ (div_pos (hρ.pos x) (hπ.pos x)).le, ?_, ?_⟩
  · rw [integrable_densityMeasure_iff hπ.measurable (fun x ↦ (hπ.pos x).le)]
    refine hρ.integrable.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [smul_eq_mul, mul_div_cancel₀ _ (hπ.pos x).ne']
  · rw [integral_densityMeasure hπ.measurable (fun x ↦ (hπ.pos x).le)]
    refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hρ.integral_eq_one
    rw [smul_eq_mul, mul_div_cancel₀ _ (hπ.pos x).ne']

/-- Appendix A (`\label{apdx:calculus}`, `iclr2023_conference.tex:505-526`): Jensen's inequality
bounds for $\int (\rho/\pi)^{\alpha-1} \rho\, dx$ in both $\alpha > 1$ (convex) and
$\alpha \in (0, 1)$ (concave) regimes, implying nonnegativity and finiteness of
$D_\alpha(\rho \mid \pi)$ on smooth probability densities. -/
theorem renyiDiv_densityMeasure_nonneg_by_jensen {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1)
    (hint : Integrable (fun x ↦ (ρ x / π x) ^ (α - 1) * ρ x)) :
    (1 < α → 1 ≤ ∫ x, (ρ x / π x) ^ (α - 1) * ρ x) ∧
      (α < 1 → ∫ x, (ρ x / π x) ^ (α - 1) * ρ x ≤ 1) ∧
      0 ≤ Real.log (∫ x, (ρ x / π x) ^ (α - 1) * ρ x) / (α - 1) ∧
      (InformationTheory.renyiDiv (ENNReal.ofReal α)
        (densityMeasure ρ) (densityMeasure π)).toReal =
        Real.log (∫ x, (ρ x / π x) ^ (α - 1) * ρ x) / (α - 1) ∧
      InformationTheory.renyiDiv (ENNReal.ofReal α)
        (densityMeasure ρ) (densityMeasure π) ≠ ∞ := by
  have := hπ.isProbabilityMeasure
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ρ x / π x
  obtain ⟨hf_mem, hf_int, hf_exp⟩ := ratio_densityMeasure_mem_and_integral hρ hπ
  have hpow_int : Integrable (fun x ↦ f x ^ α) (densityMeasure π) := by
    rw [integrable_densityMeasure_iff hπ.measurable (fun x ↦ (hπ.pos x).le)]
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    have hr := hρ.pos x
    have hp := hπ.pos x
    conv_rhs =>
      rw [smul_eq_mul, show α = (α - 1) + 1 by ring, Real.rpow_add (div_pos hr hp),
        Real.rpow_one]
    field_simp [hp.ne']
  have hpow_eq : ∫ x, f x ^ α ∂(densityMeasure π) = ∫ x, (ρ x / π x) ^ (α - 1) * ρ x := by
    rw [integral_densityMeasure hπ.measurable (fun x ↦ (hπ.pos x).le)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]
    have hr := hρ.pos x
    have hp := hπ.pos x
    conv_lhs =>
      rw [smul_eq_mul, show α = (α - 1) + 1 by ring, Real.rpow_add (div_pos hr hp),
        Real.rpow_one]
    field_simp [hp.ne']
  have hcont : ContinuousOn (fun s : ℝ ↦ s ^ α) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα₀.le
  have hgt_bound : 1 < α → 1 ≤ ∫ x, (ρ x / π x) ^ (α - 1) * ρ x := by
    intro hgt
    have hj := (convexOn_rpow hgt.le).map_integral_le hcont isClosed_Ici hf_mem hf_int hpow_int
    rwa [hf_exp, Real.one_rpow, hpow_eq] at hj
  have hlt_bound : α < 1 → ∫ x, (ρ x / π x) ^ (α - 1) * ρ x ≤ 1 := by
    intro hlt
    have hconc : ConcaveOn ℝ (Set.Ici 0) (fun s : ℝ ↦ s ^ α) :=
      Real.concaveOn_rpow hα₀.le hlt.le
    have hj := hconc.le_map_integral hcont isClosed_Ici hf_mem hf_int hpow_int
    rwa [hf_exp, Real.one_rpow, hpow_eq] at hj
  have hnonneg : 0 ≤ Real.log (∫ x, (ρ x / π x) ^ (α - 1) * ρ x) / (α - 1) := by
    rcases hα₁.lt_or_gt with hlt | hgt
    · have hpos := integral_rpow_ratio_mul_pos hρ hπ hint
      have hlog := Real.log_nonpos hpos.le (hlt_bound hlt)
      exact div_nonneg_of_nonpos hlog (by linarith)
    · have hlog := Real.log_nonneg (hgt_bound hgt)
      exact div_nonneg hlog (by linarith)
  have heq := renyiDiv_densityMeasure_eq hρ hπ (by linarith : -1 < α - 1)
    (sub_ne_zero.2 hα₁) (by simpa [add_sub_cancel] using hint)
  have hne := renyiDiv_densityMeasure_ne_top hρ hπ (by linarith : -1 < α - 1)
    (sub_ne_zero.2 hα₁) (by simpa [add_sub_cancel] using hint)
  rw [sub_add_cancel] at heq hne
  exact ⟨hgt_bound, hlt_bound, hnonneg, heq, hne⟩

/-- Appendix A (`\label{apdx:calculus}`, `iclr2023_conference.tex:514-518`): Jensen's inequality
proof that $0 \le \int \log(\rho/\pi)\rho\, dx$ and $\mathrm{KL}(\rho \mid \pi)$ is finite and
equals $\int \log(\rho/\pi)\rho\, dx$ on smooth probability densities. -/
theorem klDiv_densityMeasure_nonneg_by_jensen {d : ℕ}
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hint : Integrable (fun x ↦ Real.log (ρ x / π x) * ρ x)) :
    0 ≤ ∫ x, Real.log (ρ x / π x) * ρ x ∧
      (InformationTheory.klDiv (densityMeasure ρ) (densityMeasure π)).toReal =
        ∫ x, Real.log (ρ x / π x) * ρ x ∧
      InformationTheory.klDiv (densityMeasure ρ) (densityMeasure π) ≠ ∞ := by
  have := hπ.isProbabilityMeasure
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ρ x / π x
  obtain ⟨hf_mem, hf_int, hf_exp⟩ := ratio_densityMeasure_mem_and_integral hρ hπ
  have hmul_int : Integrable (fun x ↦ f x * Real.log (f x)) (densityMeasure π) := by
    rw [integrable_densityMeasure_iff hπ.measurable (fun x ↦ (hπ.pos x).le)]
    refine hint.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [f]; rw [smul_eq_mul, mul_comm (Real.log _)]
    field_simp [(hπ.pos x).ne']
  have hcont : ContinuousOn (fun s : ℝ ↦ s * Real.log s) (Set.Ici 0) :=
    Real.continuous_mul_log.continuousOn
  have hj := Real.convexOn_mul_log.map_integral_le hcont isClosed_Ici hf_mem hf_int hmul_int
  rw [hf_exp, Real.log_one, mul_zero] at hj
  have hnonneg : 0 ≤ ∫ x, Real.log (ρ x / π x) * ρ x := by
    calc 0 ≤ ∫ x, f x * Real.log (f x) ∂(densityMeasure π) := hj
      _ = ∫ x, Real.log (ρ x / π x) * ρ x := by
          rw [integral_densityMeasure hπ.measurable (fun x ↦ (hπ.pos x).le)]
          refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only [f]; rw [smul_eq_mul]; field_simp [(hπ.pos x).ne']
  refine ⟨hnonneg, klDiv_densityMeasure_eq hρ hπ, ?_⟩
  have hac := densityMeasure_ac_of_pos (p := ρ) hπ.measurable hπ.pos
  refine InformationTheory.klDiv_ne_top hac ?_
  rw [integrable_densityMeasure_iff hρ.measurable (fun x ↦ (hρ.pos x).le)]
  have hae := llr_densityMeasure hρ.measurable hπ.measurable hρ.pos hπ.pos
  refine hint.congr ?_
  filter_upwards [hae] with x hx
  simp [hx, smul_eq_mul, mul_comm]

end AppendixACalculus

end Papers.arxiv_2210_00462
