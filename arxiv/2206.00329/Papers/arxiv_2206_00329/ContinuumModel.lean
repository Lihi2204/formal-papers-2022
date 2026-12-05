/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Degond, Angelika Manhart, Sara
   Merino-Aceituno, Diane Peurichard, Lorenzo Sala, "How environment affects active particle
   swarms: a case study", arXiv:2206.00329, https://arxiv.org/abs/2206.00329, DOI:
   https://doi.org/10.1098/rsos.220791. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00329.Dispersion

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuum Active-Particle Swarm Model: Closure, Scaling, and Steady States

This module proves the geometric and analytical properties of the discrete alignment dynamics,
von Mises orientation closure and macroscopic transport/viscosity coefficients (including existence
and positivity of the second closure coefficient `c₂ ∈ (0, 1)` and viscosity `γ_s > 0`),
parameter rescaling invariance, spatially uniform steady states, the formal `κ → ∞` obstacle-density
limit, and possible negativity of the truncated obstacle density for strictly positive smooth agent
densities from `arXiv:2206.00329v1` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2206_00329.norm_meanDirection`, `projPerpReal_smul_eq_tangential_gradient`,
  `norm_eq_one_of_hasDerivAt_projPerpReal`: unit-norm normalization, spherical gradient-flow
  identity, and unit-circle invariance along orthogonally projected trajectories.
* `Papers.arxiv_2206_00329.vonMisesPartition_pos`, `vonMisesDensity_pos`,
  `integral_vonMisesDensity`, `orientCoeff1_pos`, `orientCoeff1_lt_one`,
  `exists_orientClosureProfile_pos_coeff2`, `exists_orientClosureProfile_pos_coeff2_zero_endpoints`,
  `orientCoeff3_pos`,
  `transportCoeff_orientCoeff1_pos`, `transportCoeff_orientCoeff3_pos`, `viscosityCoeff_pos`,
  `viscosityCoeff_pos_of_closure`, `exists_orientClosureProfile_viscosityCoeff_pos`,
  `vonMisesPartition_rescale`, `vonMisesDensity_rescale`, `isOrientClosureProfile_rescale`,
  `orientCoeff1_rescale`, `orientCoeff2_rescale`, `orientCoeff3_rescale`,
  `viscosityCoeff_rescale`: closure bounds, explicit closure profile, and rescaling laws.
* `Papers.arxiv_2206_00329.obstacleDensity_const`, `tendsto_obstacleDensity_atTop`,
  `isContinuumSolution_const`, `exists_positive_density_negative_obstacleDensity`: uniform steady
  states, formal `κ → ∞` limit, and negativity witness.

## Source correspondence

* Source: `arXiv:2206.00329v1` (`main.tex`):
  * Section 2.1, `\eqref{eqn:meanDir}`, `\eqref{eqn:IBMorient}`, lines 180–199.
  * Section 2.2.2, `\eqref{viscocoeff}`, `\eqref{eq:dcoeff}`,
    `\eqref{eq:c_constants}`, Remark `\label{rem:validity_rho}`, and
    `\eqref{eq:rescaling_parameters}`, lines 279–318, 419, 902–905.
  * Section 4.1, Remark 2 (`κ → ∞`), line 537.
-/

public section

open MeasureTheory Complex Set Filter Function
open scoped RealInnerProductSpace Laplacian Topology ContDiff

namespace Papers.arxiv_2206_00329

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section DiscreteAlignment

/-- When the discrete neighbourhood orientation flux is nonzero, the normalized mean neighbour
direction has Euclidean norm equal to `1`. -/
theorem norm_meanDirection {M : ℕ} (Z α : Fin M → EuclideanSpace ℝ (Fin 2)) (r_A : ℝ)
    (k : Fin M) (hJ : meanFlux Z α r_A k ≠ 0) :
    ‖meanDirection Z α r_A k‖ = 1 := by
  rw [meanDirection_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hJ)

/-- Projecting the alignment vector `ν • αBar` onto the tangent line orthogonal to `α` agrees
with the tangential projection of the Euclidean gradient of `x ↦ ν * ⟪x, αBar⟫` at `α`. -/
theorem projPerpReal_smul_eq_tangential_gradient
    (α αBar : EuclideanSpace ℝ (Fin 2)) (ν : ℝ) :
    projPerpReal α (ν • αBar) =
      projPerpReal α (gradient (fun x : EuclideanSpace ℝ (Fin 2) ↦ ν * ⟪x, αBar⟫) α) := by
  have hfd : HasFDerivAt (fun x : E2 ↦ ν * ⟪x, αBar⟫)
      (InnerProductSpace.toDual ℝ E2 (ν • αBar)) α := by
    rw [show (fun x : E2 ↦ ν * ⟪x, αBar⟫) = ⇑(InnerProductSpace.toDual ℝ E2 (ν • αBar)) from
      funext fun x ↦ by simp [real_inner_comm]]
    exact (InnerProductSpace.toDual ℝ E2 (ν • αBar)).hasFDerivAt
  rw [(hasGradientAt_iff_hasFDerivAt.mpr hfd).gradient]

/-- Any differentiable planar trajectory `α : ℝ → ℝ²` driven by an orthogonally projected
continuous velocity field `t ↦ projPerpReal (α t) (v t)` and starting on the unit circle at
`t = 0` remains on the unit circle for all `t ∈ ℝ`. -/
theorem norm_eq_one_of_hasDerivAt_projPerpReal
    {α v : ℝ → EuclideanSpace ℝ (Fin 2)} (hv : Continuous v)
    (hα : ∀ t : ℝ, HasDerivAt α (projPerpReal (α t) (v t)) t)
    (hα0 : ‖α 0‖ = 1) (t : ℝ) : ‖α t‖ = 1 := by
  have hcont_α : Continuous α := continuous_iff_continuousAt.mpr fun s ↦ (hα s).continuousAt
  let φ : ℝ → ℝ := fun s ↦ ‖α s‖ ^ 2 - 1
  have hφ : ∀ s : ℝ, HasDerivAt φ (-2 * ⟪v s, α s⟫ * φ s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun τ : ℝ ↦ ‖α τ‖ ^ 2)
        (⟪α s, projPerpReal (α s) (v s)⟫ + ⟪projPerpReal (α s) (v s), α s⟫) s := by
      rw [funext fun τ ↦ (real_inner_self_eq_norm_sq (α τ)).symm]
      exact (hα s).inner ℝ (hα s)
    convert hd1.sub_const 1 using 1
    have hcomm : ⟪α s, v s⟫ = ⟪v s, α s⟫ := real_inner_comm _ _
    rw [projPerpReal_def, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hcomm]
    simp only [φ, starRingEnd_apply, star_trivial]; ring
  let q : ℝ → ℝ := fun s ↦ 2 * ⟪v s, α s⟫
  have hq : Continuous q := continuous_const.mul (hv.inner hcont_α)
  let Q : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, q τ
  have hQ : ∀ s : ℝ, HasDerivAt Q (q s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable 0 s)
      (hq.stronglyMeasurableAtFilter volume (𝓝 s)) hq.continuousAt
  let Ψ : ℝ → ℝ := fun s ↦ Real.exp (Q s) * φ s
  have hΨ : ∀ s : ℝ, HasDerivAt Ψ 0 s := fun s ↦ by
    convert ((hQ s).exp).mul (hφ s) using 1; simp only [q]; ring
  have hconst : Ψ t = Ψ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hΨ s).differentiableAt) (fun s ↦ (hΨ s).deriv) t 0
  have hφt : φ t = 0 :=
    (mul_eq_zero.mp (hconst.trans (by simp [Ψ, φ, hα0]))).resolve_left (Real.exp_ne_zero _)
  nlinarith [sub_eq_zero.mp hφt, norm_nonneg (α t)]

end DiscreteAlignment

section ContinuumClosureAndScaling

private theorem continuous_vonMisesDensity (ν d_s : ℝ) : Continuous (vonMisesDensity ν d_s) := by
  rw [funext (vonMisesDensity_def ν d_s)]; fun_prop

/-- The von Mises partition function is strictly positive for all real parameters `ν` and `d_s`. -/
theorem vonMisesPartition_pos (ν d_s : ℝ) : 0 < vonMisesPartition ν d_s := by
  rw [vonMisesPartition_def]
  exact intervalIntegral.integral_pos (by positivity) (by fun_prop)
    (fun θ _ ↦ Real.exp_nonneg _) ⟨0, left_mem_Icc.mpr (by positivity), Real.exp_pos _⟩

/-- The von Mises equilibrium angular density is strictly positive everywhere. -/
theorem vonMisesDensity_pos (ν d_s θ : ℝ) : 0 < vonMisesDensity ν d_s θ := by
  rw [vonMisesDensity_def]
  exact mul_pos (one_div_pos.mpr (vonMisesPartition_pos ν d_s)) (Real.exp_pos _)

/-- The von Mises angular density integrates to `1` over `[0, 2π]`. -/
theorem integral_vonMisesDensity (ν d_s : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), vonMisesDensity ν d_s θ) = 1 := by
  simp only [vonMisesDensity_def, intervalIntegral.integral_const_mul, ← vonMisesPartition_def]
  exact one_div_mul_cancel (vonMisesPartition_pos ν d_s).ne'

/-- When `ν > 0` and `d_s > 0`, the first orientation closure constant `c₁` is strictly positive. -/
theorem orientCoeff1_pos {ν d_s : ℝ} (hν : 0 < ν) (hd_s : 0 < d_s) : 0 < orientCoeff1 ν d_s := by
  set β : ℝ := ν / d_s
  have hβ : 0 < β := div_pos hν hd_s
  let f : ℝ → ℝ := fun θ ↦ Real.cos θ * Real.exp (β * Real.cos θ)
  have hf : Continuous f := by fun_prop
  rw [orientCoeff1_def,
    show (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * vonMisesDensity ν d_s θ) =
      (1 / vonMisesPartition ν d_s) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ ↦ by rw [vonMisesDensity_def]; simp [f, β]; ring]
  refine mul_pos (one_div_pos.mpr (vonMisesPartition_pos ν d_s)) ?_
  have hsplit1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), f θ) =
      (∫ θ in (0 : ℝ)..Real.pi, f θ) + ∫ θ in Real.pi..(2 * Real.pi), f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 Real.pi) (hf.intervalIntegrable Real.pi (2 * Real.pi))).symm
  have hrefl1 : (∫ θ in Real.pi..(2 * Real.pi), f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have hsub := intervalIntegral.integral_comp_sub_left f (2 * Real.pi) (a := 0) (b := Real.pi)
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring,
      show 2 * Real.pi - 0 = 2 * Real.pi by ring] at hsub
    exact hsub.symm.trans (intervalIntegral.integral_congr fun θ _ ↦ by simp [f])
  have hsplit2 : (∫ θ in (0 : ℝ)..Real.pi, f θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), f θ) + ∫ θ in (Real.pi / 2)..Real.pi, f θ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 (Real.pi / 2)) (hf.intervalIntegrable (Real.pi / 2) Real.pi)).symm
  have hrefl2 : (∫ θ in (Real.pi / 2)..Real.pi, f θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), -Real.cos θ * Real.exp (-(β * Real.cos θ)) := by
    have hsub := intervalIntegral.integral_comp_sub_left f Real.pi (a := 0) (b := Real.pi / 2)
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
      show Real.pi - 0 = Real.pi by ring] at hsub
    exact hsub.symm.trans
      (intervalIntegral.integral_congr fun θ _ ↦ by simp [f, Real.cos_pi_sub])
  have hcomb : (∫ θ in (0 : ℝ)..Real.pi, f θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ * (Real.exp (β * Real.cos θ) - Real.exp (-(β * Real.cos θ))) := by
    rw [hsplit2, hrefl2, ← intervalIntegral.integral_add (hf.intervalIntegrable 0 (Real.pi / 2))
      ((by fun_prop : Continuous fun θ ↦
        -Real.cos θ * Real.exp (-(β * Real.cos θ))).intervalIntegrable 0 (Real.pi / 2))]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [f]; ring
  have hhalf : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
      Real.cos θ * (Real.exp (β * Real.cos θ) - Real.exp (-(β * Real.cos θ))) := by
    refine intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun θ hθ ↦ ?_)
      ⟨0, left_mem_Icc.mpr (by positivity), by simp [sub_pos]; linarith⟩
    have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    exact mul_nonneg hcos (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith [hβ.le])))
  linarith [hsplit1, hrefl1, hcomb, hhalf]

/-- The first orientation closure constant satisfies `c₁ < 1` for all real `ν` and `d_s`. -/
theorem orientCoeff1_lt_one (ν d_s : ℝ) : orientCoeff1 ν d_s < 1 := by
  have hvm := continuous_vonMisesDensity ν d_s
  have hdiff : 1 - orientCoeff1 ν d_s =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos θ) * vonMisesDensity ν d_s θ := by
    nth_rw 1 [← integral_vonMisesDensity ν d_s]
    rw [orientCoeff1_def,
      ← intervalIntegral.integral_sub (f := vonMisesDensity ν d_s)
        (g := fun θ ↦ Real.cos θ * vonMisesDensity ν d_s θ)
        (hvm.intervalIntegrable 0 (2 * Real.pi))
        ((Real.continuous_cos.mul hvm).intervalIntegrable 0 (2 * Real.pi))]
    exact intervalIntegral.integral_congr fun θ _ ↦ by ring
  have hpos : 0 < ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (1 - Real.cos θ) * vonMisesDensity ν d_s θ :=
    intervalIntegral.integral_pos (by positivity)
      (((continuous_const.sub Real.continuous_cos).mul hvm).continuousOn)
      (fun θ _ ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one θ)) (vonMisesDensity_pos ν d_s θ).le)
      ⟨Real.pi, ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩,
        by rw [Real.cos_pi]; exact mul_pos (by norm_num) (vonMisesDensity_pos ν d_s Real.pi)⟩
  linarith

private theorem neg_on_Ioo_of_strictMonoOn_deriv {f f' : ℝ → ℝ} {a b : ℝ}
    (hf_cont : Continuous f) (hfa : f a = 0) (hfb : f b = 0)
    (hf_hd : ∀ x, HasDerivAt f (f' x) x) (hf'_mono : StrictMonoOn f' (Set.Icc a b)) :
    ∀ x ∈ Set.Ioo a b, f x < 0 := fun x hx ↦ by
  obtain ⟨c₁, hc₁, hs1⟩ := exists_hasDerivAt_eq_slope f f' hx.1
    (hf_cont.continuousOn.mono (Icc_subset_Icc_right hx.2.le)) (fun z _ ↦ hf_hd z)
  obtain ⟨c₂, hc₂, hs2⟩ := exists_hasDerivAt_eq_slope f f' hx.2
    (hf_cont.continuousOn.mono (Icc_subset_Icc_left hx.1.le)) (fun z _ ↦ hf_hd z)
  have hlt : f' c₁ < f' c₂ := hf'_mono ⟨hc₁.1.le, hc₁.2.le.trans hx.2.le⟩
    ⟨hx.1.le.trans hc₂.1.le, hc₂.2.le⟩ (hc₁.2.trans hc₂.1)
  rw [hs1, hs2, hfa, hfb, sub_zero, zero_sub,
    div_lt_div_iff₀ (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)] at hlt
  have hba : 0 < b - a := sub_pos.mpr (hx.1.trans hx.2)
  nlinarith

private theorem exists_orientClosureProfile_pos_coeff2_aux {ν d_s : ℝ}
    (hν : 0 < ν) (hd_s : 0 < d_s) :
    ∃ g h : ℝ → ℝ, IsOrientClosureProfile ν d_s g h ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      0 < orientCoeff2 ν d_s h ∧ orientCoeff2 ν d_s h < 1 := by
  set β : ℝ := ν / d_s
  have hβ : 0 < β := div_pos hν hd_s
  set Z : ℝ := vonMisesPartition ν d_s
  have hZ : 0 < Z := vonMisesPartition_pos ν d_s
  let w : ℝ → ℝ := fun s ↦ Real.exp (β * Real.cos s)
  have hw_cont : Continuous w := by fun_prop
  let F : ℝ → ℝ := fun θ ↦ ∫ s in (0 : ℝ)..θ, w s
  have hF_hd : ∀ θ : ℝ, HasDerivAt F (w θ) θ := fun θ ↦
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 θ)
      (hw_cont.stronglyMeasurableAtFilter volume (𝓝 θ)) hw_cont.continuousAt
  let C : ℝ := 2 * Real.pi / (β * Z)
  have hC : 0 < C := by positivity
  let g : ℝ → ℝ := fun θ ↦ θ / β - C * F θ
  let g' : ℝ → ℝ := fun θ ↦ 1 / β - C * w θ
  let h : ℝ → ℝ := fun θ ↦ g θ / Real.sin θ
  have hg_hd : ∀ θ : ℝ, HasDerivAt g (g' θ) θ := fun θ ↦
    ((hasDerivAt_id θ).div_const β).sub ((hF_hd θ).const_mul C)
  have hg_deriv : deriv g = g' := funext fun θ ↦ (hg_hd θ).deriv
  have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg_hd θ).continuousAt
  have hg'_cd : ContDiff ℝ 1 g' := by dsimp only [g', w]; fun_prop
  have hg_cd2 : ContDiff ℝ 2 g := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mpr
    ⟨fun θ ↦ (hg_hd θ).differentiableAt, fun h0 ↦ by simp at h0, by rwa [hg_deriv]⟩
  have hg'_hd : ∀ θ : ℝ, HasDerivAt g' ((2 * Real.pi / Z) * Real.sin θ * w θ) θ := fun θ ↦ by
    have hw_hd : HasDerivAt w (w θ * (β * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul β).exp
    refine ((hasDerivAt_const θ (1 / β)).sub (hw_hd.const_mul C)).congr_deriv ?_
    simp only [C, w]; field_simp [hβ.ne', hZ.ne']; ring
  have hprof : IsOrientClosureProfile ν d_s g h := by
    rw [isOrientClosureProfile_def]
    refine ⟨hg_cd2, fun θ _ ↦ ⟨?_, rfl⟩⟩
    rw [hg_deriv, (hg'_hd θ).deriv]
    simp only [g', β, C, w]; field_simp [hβ.ne', hZ.ne']; ring
  have hg0 : g 0 = 0 := by simp [g, F]
  have hFπ : F Real.pi = Z / 2 := by
    have hsplit : Z = F Real.pi + ∫ s in Real.pi..(2 * Real.pi), w s := by
      dsimp only [Z]; rw [vonMisesPartition_def]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hw_cont.intervalIntegrable 0 Real.pi)
        (hw_cont.intervalIntegrable Real.pi (2 * Real.pi))).symm
    have hrefl : (∫ s in Real.pi..(2 * Real.pi), w s) = F Real.pi := by
      have hsub := intervalIntegral.integral_comp_sub_left w (2 * Real.pi) (a := 0) (b := Real.pi)
      rw [show 2 * Real.pi - Real.pi = Real.pi by ring,
        show 2 * Real.pi - 0 = 2 * Real.pi by ring] at hsub
      exact hsub.symm.trans (intervalIntegral.integral_congr fun s _ ↦ by simp [w])
    linarith
  have hgπ : g Real.pi = 0 := by simp only [g, hFπ, C]; field_simp [hβ.ne', hZ.ne']; ring
  have hg'_mono : StrictMonoOn g' (Set.Icc 0 Real.pi) := fun a ha b hb hab ↦ by
    have hexp : w b < w a :=
      Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (Real.strictAntiOn_cos ha hb hab) hβ)
    dsimp only [g']; linarith [mul_lt_mul_of_pos_left hexp hC]
  have hg_neg : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, g θ < 0 :=
    neg_on_Ioo_of_strictMonoOn_deriv hg_cont hg0 hgπ hg_hd hg'_mono
  have hg_nonpos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, g θ ≤ 0 := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | h0; · simp [hg0]
    rcases eq_or_lt_of_le hθ.2 with rfl | hπ; · simp [hgπ]
    exact (hg_neg θ ⟨h0, hπ⟩).le
  let D : ℝ → ℝ := fun θ ↦ g (Real.pi - θ) - g θ
  let D' : ℝ → ℝ := fun θ ↦ -(g' (Real.pi - θ) + g' θ)
  have hD_hd : ∀ θ : ℝ, HasDerivAt D (D' θ) θ := fun θ ↦
    (((hg_hd (Real.pi - θ)).comp θ ((hasDerivAt_const θ Real.pi).sub (hasDerivAt_id θ))).sub
      (hg_hd θ)).congr_deriv (by simp only [D']; ring)
  have hD_cont : Continuous D :=
    (hg_cont.comp (continuous_const.sub continuous_id)).sub hg_cont
  have hD0 : D 0 = 0 := by simp [D, hgπ, hg0]
  have hDhalf : D (Real.pi / 2) = 0 := by
    simp only [D, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, sub_self]
  have hD'_anti : StrictAntiOn D' (Set.Icc 0 (Real.pi / 2)) := fun a ha b hb hab ↦ by
    have hpi : Real.pi / 2 ≤ Real.pi := by linarith [Real.pi_pos]
    have hcos_lt : Real.cos b < Real.cos a :=
      Real.strictAntiOn_cos ⟨ha.1, ha.2.trans hpi⟩ ⟨hb.1, hb.2.trans hpi⟩ hab
    have hcos_b_nn : 0 ≤ Real.cos b :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hb.1, Real.pi_pos], hb.2⟩
    let u : ℝ := Real.exp (β * Real.cos a)
    let v : ℝ := Real.exp (β * Real.cos b)
    have hv_ge : 1 ≤ v := Real.one_le_exp (mul_nonneg hβ.le hcos_b_nn)
    have huv : v < u := Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hcos_lt hβ)
    have hu_pos : 0 < u := Real.exp_pos _
    have hv_pos : 0 < v := Real.exp_pos _
    have hexp_lt : v + v⁻¹ < u + u⁻¹ := by
      have hdiff : (u + u⁻¹) - (v + v⁻¹) = (u - v) * (u * v - 1) / (u * v) := by
        field_simp [hu_pos.ne', hv_pos.ne']; ring
      have huv1 : 0 < u * v - 1 := by nlinarith
      linarith [div_pos (mul_pos (sub_pos.mpr huv) huv1) (mul_pos hu_pos hv_pos)]
    have hsum_a : g' (Real.pi - a) + g' a = 2 / β - C * (u + u⁻¹) := by
      simp only [g', w, Real.cos_pi_sub, mul_neg, Real.exp_neg, u]; ring
    have hsum_b : g' (Real.pi - b) + g' b = 2 / β - C * (v + v⁻¹) := by
      simp only [g', w, Real.cos_pi_sub, mul_neg, Real.exp_neg, v]; ring
    simp only [D', hsum_a, hsum_b]; linarith [mul_lt_mul_of_pos_left hexp_lt hC]
  have hD_pos : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < D θ := fun θ hθ ↦ neg_lt_zero.mp <|
    neg_on_Ioo_of_strictMonoOn_deriv (f := fun x ↦ -D x) (f' := fun x ↦ -D' x)
      hD_cont.neg (by simp [hD0]) (by simp [hDhalf]) (fun z ↦ (hD_hd z).neg)
      (fun a ha b hb hab ↦ neg_lt_neg (hD'_anti ha hb hab)) θ hθ
  have hD_nonneg : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ D θ := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | h0; · simp [hD0]
    rcases eq_or_lt_of_le hθ.2 with rfl | hhalf; · simp [hDhalf]
    exact (hD_pos θ ⟨h0, hhalf⟩).le
  set m : ℝ → ℝ := vonMisesDensity ν d_s
  have hm_cont : Continuous m := continuous_vonMisesDensity ν d_s
  have hnum_pt : ∀ θ : ℝ,
      Real.sin θ ^ 2 * Real.cos θ * m θ * h θ = Real.sin θ * Real.cos θ * m θ * g θ :=
    fun θ ↦ by by_cases hs : Real.sin θ = 0 <;> [simp [hs]; (simp only [h]; field_simp [hs])]
  have hden_pt : ∀ θ : ℝ,
      Real.sin θ ^ 2 * m θ * h θ = Real.sin θ * m θ * g θ :=
    fun θ ↦ by by_cases hs : Real.sin θ = 0 <;> [simp [hs]; (simp only [h]; field_simp [hs])]
  let num : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ * m θ * g θ
  let den : ℝ := ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * m θ * g θ
  have hc2_eq : orientCoeff2 ν d_s h = num / den := by
    rw [orientCoeff2_def,
      intervalIntegral.integral_congr fun θ _ ↦ hnum_pt θ,
      intervalIntegral.integral_congr fun θ _ ↦ hden_pt θ]
  have hden_neg : den < 0 := by
    have hpos_neg_den : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * m θ * (-g θ) := by
      refine intervalIntegral.integral_pos Real.pi_pos (by fun_prop) (fun θ hθ ↦ ?_)
        ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      · exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self hθ))
          (vonMisesDensity_pos ν d_s θ).le) (neg_nonneg.mpr (hg_nonpos θ (Ioc_subset_Icc_self hθ)))
      · rw [Real.sin_pi_div_two, one_mul]
        exact mul_pos (vonMisesDensity_pos ν d_s (Real.pi / 2))
          (neg_pos.mpr (hg_neg (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩))
    have hneg : -den = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * m θ * (-g θ) := by
      dsimp only [den]; rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    linarith
  have hnum_neg : num < 0 := by
    let p : ℝ → ℝ := fun θ ↦ Real.sin θ * Real.cos θ * m θ * g θ
    have hp_cont : Continuous p := by fun_prop
    have hsplit : num = (∫ θ in (0 : ℝ)..(Real.pi / 2), p θ) +
        ∫ θ in (Real.pi / 2)..Real.pi, p θ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hp_cont.intervalIntegrable 0 (Real.pi / 2))
        (hp_cont.intervalIntegrable (Real.pi / 2) Real.pi)).symm
    have hrefl : (∫ θ in (Real.pi / 2)..Real.pi, p θ) = ∫ θ in (0 : ℝ)..(Real.pi / 2),
        -Real.sin θ * Real.cos θ * m (Real.pi - θ) * g (Real.pi - θ) := by
      have hsub := intervalIntegral.integral_comp_sub_left p Real.pi (a := 0) (b := Real.pi / 2)
      rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
        show Real.pi - 0 = Real.pi by ring] at hsub
      exact hsub.symm.trans (intervalIntegral.integral_congr fun θ _ ↦ by
        simp only [p, Real.sin_pi_sub, Real.cos_pi_sub]; ring)
    have hneg_num : -num = ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ * Real.cos θ * (m θ * (-g θ) - m (Real.pi - θ) * (-g (Real.pi - θ))) := by
      rw [hsplit, hrefl, ← intervalIntegral.integral_add
        (hp_cont.intervalIntegrable 0 (Real.pi / 2))
        ((by fun_prop : Continuous fun θ ↦
          -Real.sin θ * Real.cos θ * m (Real.pi - θ) * g (Real.pi - θ)).intervalIntegrable 0
            (Real.pi / 2)),
        ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun θ _ ↦ by simp only [p]; ring
    have hpos_neg_num : 0 < ∫ θ in (0 : ℝ)..(Real.pi / 2),
        Real.sin θ * Real.cos θ * (m θ * (-g θ) - m (Real.pi - θ) * (-g (Real.pi - θ))) := by
      refine intervalIntegral.integral_pos (by positivity) (by fun_prop) (fun θ hθ ↦ ?_)
        ⟨Real.pi / 4, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      · have hθ_cc := Ioc_subset_Icc_self hθ
        have hsin : 0 ≤ Real.sin θ :=
          Real.sin_nonneg_of_mem_Icc ⟨hθ_cc.1, hθ_cc.2.trans (by linarith [Real.pi_pos])⟩
        have hcos : 0 ≤ Real.cos θ :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ_cc.1, Real.pi_pos], hθ_cc.2⟩
        have hm_le : m (Real.pi - θ) ≤ m θ := by
          simp only [m, vonMisesDensity_def, Real.cos_pi_sub]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by nlinarith [hβ.le])) (one_div_pos.mpr hZ).le
        have hg_le : -g (Real.pi - θ) ≤ -g θ := by
          have := hD_nonneg θ hθ_cc; dsimp only [D] at this; linarith
        have hprod_le : m (Real.pi - θ) * (-g (Real.pi - θ)) ≤ m θ * (-g θ) :=
          mul_le_mul hm_le hg_le (neg_nonneg.mpr
            (hg_nonpos _ ⟨by linarith [hθ_cc.2, Real.pi_pos], by linarith [hθ_cc.1]⟩))
            (vonMisesDensity_pos ν d_s θ).le
        exact mul_nonneg (mul_nonneg hsin hcos) (sub_nonneg.mpr hprod_le)
      · have hpi4 : Real.pi / 4 ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
          ⟨by positivity, by linarith [Real.pi_pos]⟩
        have hsin4 : 0 < Real.sin (Real.pi / 4) :=
          Real.sin_pos_of_pos_of_lt_pi hpi4.1 (by linarith [Real.pi_pos])
        have hcos4 : 0 < Real.cos (Real.pi / 4) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hpi4.2⟩
        have hm_lt : m (Real.pi - Real.pi / 4) < m (Real.pi / 4) := by
          simp only [m, vonMisesDensity_def, Real.cos_pi_sub]
          exact mul_lt_mul_of_pos_left
            (Real.exp_lt_exp.mpr (by nlinarith)) (one_div_pos.mpr hZ)
        have hg_lt : -g (Real.pi - Real.pi / 4) < -g (Real.pi / 4) := by
          have := hD_pos (Real.pi / 4) hpi4; dsimp only [D] at this; linarith
        have hgpos : 0 < -g (Real.pi - Real.pi / 4) :=
          neg_pos.mpr (hg_neg _ ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
        have hprod_lt : m (Real.pi - Real.pi / 4) * (-g (Real.pi - Real.pi / 4)) <
            m (Real.pi / 4) * (-g (Real.pi / 4)) :=
          mul_lt_mul hm_lt hg_lt.le hgpos (vonMisesDensity_pos ν d_s (Real.pi / 4)).le
        exact mul_pos (mul_pos hsin4 hcos4) (sub_pos.mpr hprod_lt)
    linarith
  have hden_lt_num : den < num := by
    have hsub : num - den =
        ∫ θ in (0 : ℝ)..Real.pi, (1 - Real.cos θ) * Real.sin θ * m θ * (-g θ) := by
      dsimp only [num, den]
      rw [← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun θ ↦
          Real.sin θ * Real.cos θ * m θ * g θ).intervalIntegrable 0 Real.pi)
        ((by fun_prop : Continuous fun θ ↦
          Real.sin θ * m θ * g θ).intervalIntegrable 0 Real.pi)]
      exact intervalIntegral.integral_congr fun θ _ ↦ by ring
    have hpos_sub : 0 < num - den := by
      rw [hsub]
      refine intervalIntegral.integral_pos Real.pi_pos (by fun_prop) (fun θ hθ ↦ ?_)
        ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      · exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one θ))
          (Real.sin_nonneg_of_mem_Icc (Ioc_subset_Icc_self hθ))) (vonMisesDensity_pos ν d_s θ).le)
          (neg_nonneg.mpr (hg_nonpos θ (Ioc_subset_Icc_self hθ)))
      · rw [Real.cos_pi_div_two, Real.sin_pi_div_two, sub_zero, one_mul, one_mul]
        exact mul_pos (vonMisesDensity_pos ν d_s (Real.pi / 2))
          (neg_pos.mpr (hg_neg (Real.pi / 2) ⟨by positivity, by linarith [Real.pi_pos]⟩))
    linarith
  exact ⟨g, h, hprof, hg0, hgπ, hc2_eq ▸ div_pos_of_neg_of_neg hnum_neg hden_neg,
    hc2_eq ▸ (div_lt_one_of_neg hden_neg).mpr hden_lt_num⟩

/-- Existence of a smooth solution `(g, h)` to the orientation closure ODE for `ν > 0` and
`d_s > 0` whose second closure constant satisfies `0 < c₂ < 1`. -/
theorem exists_orientClosureProfile_pos_coeff2 {ν d_s : ℝ} (hν : 0 < ν) (hd_s : 0 < d_s) :
    ∃ g h : ℝ → ℝ, IsOrientClosureProfile ν d_s g h ∧
      0 < orientCoeff2 ν d_s h ∧ orientCoeff2 ν d_s h < 1 := by
  obtain ⟨g, h, hprof, -, -, hc2, hc2'⟩ := exists_orientClosureProfile_pos_coeff2_aux hν hd_s
  exact ⟨g, h, hprof, hc2, hc2'⟩

/-- Existence of a smooth Dirichlet solution `(g, h)` to the orientation closure ODE for `ν > 0`
and `d_s > 0` satisfying `g 0 = 0`, `g π = 0`, and `0 < c₂ < 1`. -/
theorem exists_orientClosureProfile_pos_coeff2_zero_endpoints {ν d_s : ℝ}
    (hν : 0 < ν) (hd_s : 0 < d_s) :
    ∃ g h : ℝ → ℝ, IsOrientClosureProfile ν d_s g h ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      0 < orientCoeff2 ν d_s h ∧ orientCoeff2 ν d_s h < 1 :=
  exists_orientClosureProfile_pos_coeff2_aux hν hd_s

/-- When `ν > 0` and `d_s > 0`, `c₃ = d_s / ν` is strictly positive. -/
theorem orientCoeff3_pos {ν d_s : ℝ} (hν : 0 < ν) (hd_s : 0 < d_s) : 0 < orientCoeff3 ν d_s := by
  rw [orientCoeff3_def]; exact div_pos hd_s hν

/-- When `u₀ > 0`, `ν > 0`, and `d_s > 0`, the first transport speed `d₁ = u₀ c₁` is positive. -/
theorem transportCoeff_orientCoeff1_pos {u₀ ν d_s : ℝ}
    (hu₀ : 0 < u₀) (hν : 0 < ν) (hd_s : 0 < d_s) :
    0 < transportCoeff u₀ (orientCoeff1 ν d_s) := by
  rw [transportCoeff_def]; exact mul_pos hu₀ (orientCoeff1_pos hν hd_s)

/-- When `u₀ > 0`, `ν > 0`, and `d_s > 0`, the third transport speed `d₃ = u₀ c₃` is positive. -/
theorem transportCoeff_orientCoeff3_pos {u₀ ν d_s : ℝ}
    (hu₀ : 0 < u₀) (hν : 0 < ν) (hd_s : 0 < d_s) :
    0 < transportCoeff u₀ (orientCoeff3 ν d_s) := by
  rw [transportCoeff_def]; exact mul_pos hu₀ (orientCoeff3_pos hν hd_s)

/-- When `r_A ≠ 0` and `d_s / ν + c₂ > 0`, the orientation viscosity `γ_s` is strictly positive. -/
theorem viscosityCoeff_pos {r_A ν d_s c₂ : ℝ} (hr_A : r_A ≠ 0) (hc : 0 < d_s / ν + c₂) :
    0 < viscosityCoeff r_A ν d_s c₂ := by
  rw [viscosityCoeff_def]; exact mul_pos (div_pos (sq_pos_of_ne_zero hr_A) (by norm_num)) hc

/-- When `r_A ≠ 0`, `ν > 0`, `d_s > 0`, and `orientCoeff2 ν d_s h > 0`, the orientation viscosity
`γ_s` at `c₂ = orientCoeff2 ν d_s h` is strictly positive. -/
theorem viscosityCoeff_pos_of_closure {r_A ν d_s : ℝ} (hr_A : r_A ≠ 0)
    (hν : 0 < ν) (hd_s : 0 < d_s) {h : ℝ → ℝ} (hc₂ : 0 < orientCoeff2 ν d_s h) :
    0 < viscosityCoeff r_A ν d_s (orientCoeff2 ν d_s h) :=
  viscosityCoeff_pos hr_A (add_pos (div_pos hd_s hν) hc₂)

/-- When `r_A ≠ 0`, `ν > 0`, and `d_s > 0`, there exists a closure profile `(g, h)` yielding a
strictly positive orientation viscosity coefficient `γ_s`. -/
theorem exists_orientClosureProfile_viscosityCoeff_pos {r_A ν d_s : ℝ} (hr_A : r_A ≠ 0)
    (hν : 0 < ν) (hd_s : 0 < d_s) :
    ∃ g h : ℝ → ℝ, IsOrientClosureProfile ν d_s g h ∧
      0 < viscosityCoeff r_A ν d_s (orientCoeff2 ν d_s h) := by
  obtain ⟨g, h, hprof, hc2, _⟩ := exists_orientClosureProfile_pos_coeff2 hν hd_s
  exact ⟨g, h, hprof, viscosityCoeff_pos_of_closure hr_A hν hd_s hc2⟩

/-- Rescaling `(ν, d_s) ↦ (ν / ε, d_s / ε)` for `ε ≠ 0` leaves `vonMisesPartition` invariant. -/
theorem vonMisesPartition_rescale {ν d_s ε : ℝ} (hε : ε ≠ 0) :
    vonMisesPartition (ν / ε) (d_s / ε) = vonMisesPartition ν d_s := by
  rw [vonMisesPartition_def, vonMisesPartition_def, div_div_div_cancel_right₀ hε]

/-- Rescaling `(ν, d_s) ↦ (ν / ε, d_s / ε)` for `ε ≠ 0` leaves `vonMisesDensity` invariant. -/
theorem vonMisesDensity_rescale {ν d_s ε : ℝ} (hε : ε ≠ 0) (θ : ℝ) :
    vonMisesDensity (ν / ε) (d_s / ε) θ = vonMisesDensity ν d_s θ := by
  rw [vonMisesDensity_def, vonMisesDensity_def, vonMisesPartition_rescale hε,
    div_div_div_cancel_right₀ hε]

/-- Rescaling `(ν, d_s) ↦ (ν / ε, d_s / ε)` for `ε ≠ 0` leaves `IsOrientClosureProfile`
invariant. -/
theorem isOrientClosureProfile_rescale {ν d_s ε : ℝ} (hε : ε ≠ 0) (g h : ℝ → ℝ) :
    IsOrientClosureProfile (ν / ε) (d_s / ε) g h ↔ IsOrientClosureProfile ν d_s g h := by
  rw [isOrientClosureProfile_def, isOrientClosureProfile_def, div_div_div_cancel_right₀ hε]

/-- Rescaling `(ν, d_s) ↦ (ν / ε, d_s / ε)` for `ε ≠ 0` leaves `orientCoeff1` invariant. -/
theorem orientCoeff1_rescale {ν d_s ε : ℝ} (hε : ε ≠ 0) :
    orientCoeff1 (ν / ε) (d_s / ε) = orientCoeff1 ν d_s := by
  rw [orientCoeff1_def, orientCoeff1_def]
  exact intervalIntegral.integral_congr fun θ _ ↦ by rw [vonMisesDensity_rescale hε]

/-- Rescaling `(ν, d_s) ↦ (ν / ε, d_s / ε)` for `ε ≠ 0` leaves `orientCoeff2` invariant. -/
theorem orientCoeff2_rescale {ν d_s ε : ℝ} (hε : ε ≠ 0) (h : ℝ → ℝ) :
    orientCoeff2 (ν / ε) (d_s / ε) h = orientCoeff2 ν d_s h := by
  simp only [orientCoeff2_def, vonMisesDensity_rescale hε]

/-- Rescaling `(ν, d_s) ↦ (ν / ε, d_s / ε)` for `ε ≠ 0` leaves `orientCoeff3` invariant. -/
theorem orientCoeff3_rescale {ν d_s ε : ℝ} (hε : ε ≠ 0) :
    orientCoeff3 (ν / ε) (d_s / ε) = orientCoeff3 ν d_s := by
  rw [orientCoeff3_def, orientCoeff3_def, div_div_div_cancel_right₀ hε]

/-- Under `(r_A, d_s, ν) ↦ (√ε r_A, d_s / ε, ν / ε)` with `ε > 0`, `viscosityCoeff` scales
linearly with `ε`. -/
theorem viscosityCoeff_rescale {r_A ν d_s c₂ ε : ℝ} (hε : 0 < ε) :
    viscosityCoeff (Real.sqrt ε * r_A) (ν / ε) (d_s / ε) c₂ =
      ε * viscosityCoeff r_A ν d_s c₂ := by
  rw [viscosityCoeff_def, viscosityCoeff_def, div_div_div_cancel_right₀ hε.ne', mul_pow,
    Real.sq_sqrt hε.le]; ring

end ContinuumClosureAndScaling

section UniformStatesAndObstacleNegativity

private theorem spatialConvReal_eq_integral_sub
    (ρ : E2 → ℝ → ℝ) (ϕ : E2 → ℝ) (x : E2) (t : ℝ) :
    spatialConvReal ρ ϕ x t = ∫ w : E2, ρ (x - w) t * ϕ w := by
  rw [spatialConvReal_def, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  simpa [sub_sub_cancel] using
    integral_sub_left_eq_self (fun w : E2 ↦ ρ (x - w) t * ϕ w) x (μ := volume)

private theorem spatialConvReal_const (ρ₀ : ℝ) {ϕ : E2 → ℝ}
    (hϕ : Integrable ϕ volume) (x : E2) (t : ℝ) :
    spatialConvReal (fun _ _ ↦ ρ₀) ϕ x t = ρ₀ * ∫ z, ϕ z := by
  rw [spatialConvReal_def, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  exact ((ContinuousLinearMap.mul ℝ ℝ ρ₀).integral_comp_comm (hϕ.comp_sub_left x)).trans
    (by rw [integral_sub_left_eq_self]; rfl)

private theorem laplacian_const_vec {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (x : E2) : Δ (fun _ : E2 ↦ c) x = 0 := by
  rw [TauCeti.laplacian_eq_traceL]; simp

private theorem gradient_const_real (c : ℝ) (x : E2) : gradient (fun _ : E2 ↦ c) x = 0 := by
  have h0 : (InnerProductSpace.toDual ℝ E2) 0 = 0 := map_zero _
  exact (hasGradientAt_iff_hasFDerivAt.mpr (h0 ▸ hasFDerivAt_const c x)).gradient

/-- For any integrable interaction potential `ϕ` and constant agent density `ρ₀`, the truncated
obstacle density equals the uniform anchor density `1` everywhere. -/
theorem obstacleDensity_const (κ η ρ₀ : ℝ) {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hϕ : Integrable ϕ volume) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    obstacleDensity κ η ϕ (fun _ _ ↦ ρ₀) x t = 1 := by
  rw [obstacleDensity_def]
  have hconv : ∀ s : ℝ, (fun y ↦ spatialConvReal (fun _ _ ↦ ρ₀) ϕ y s) =
      fun _ ↦ ρ₀ * ∫ z, ϕ z := fun s ↦ funext fun y ↦ spatialConvReal_const ρ₀ hϕ y s
  simp [hconv, laplacian_const_vec, hessianDet_def]

/-- In the stiff-spring limit `κ → ∞`, the truncated obstacle density `obstacleDensity κ η ϕ ρ x t`
converges to the constant anchor density `1`. -/
theorem tendsto_obstacleDensity_atTop (η : ℝ) (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Filter.Tendsto (fun κ : ℝ ↦ obstacleDensity κ η ϕ ρ x t) Filter.atTop (𝓝 1) := by
  simp_rw [obstacleDensity_def]
  have hinv : Filter.Tendsto (fun κ : ℝ ↦ 1 / κ) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsq : Filter.Tendsto (fun κ : ℝ ↦ κ ^ 2) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop (by norm_num)
  have hinv2 : Filter.Tendsto (fun κ : ℝ ↦ 1 / κ ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hη2 : Filter.Tendsto (fun κ : ℝ ↦ η / κ ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.mul_const _)).add
    (hinv2.mul_const _)).sub (hη2.mul_const _)

/-- Every spatially and temporally constant state `(ρ₀, Ω₀)` with `‖Ω₀‖ = 1` and integrable
potential `ϕ` is a classical solution of the nonlinear continuum PDE system. -/
theorem isContinuumSolution_const (μ κ ζ η d₁ d₂ d₃ γ_s ρ₀ : ℝ)
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hΩ₀ : ‖Ω₀‖ = 1)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ : Integrable ϕ volume) :
    IsContinuumSolution μ κ ζ η d₁ d₂ d₃ γ_s ϕ (fun _ _ ↦ ρ₀) (fun _ _ ↦ Ω₀) := by
  rw [isContinuumSolution_def]
  have hobs : obstacleDensity κ η ϕ (fun _ _ ↦ ρ₀) = fun _ _ ↦ (1 : ℝ) :=
    funext fun x ↦ funext fun t ↦ obstacleDensity_const κ η ρ₀ hϕ x t
  have hobs_conv : ∀ t : ℝ,
      (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ (fun _ _ ↦ ρ₀)) ϕ y t) =
        fun _ ↦ (1 : ℝ) * ∫ z, ϕ z := fun t ↦ funext fun y ↦ by
    rw [hobs]; exact spatialConvReal_const 1 hϕ y t
  have hρ_conv : ∀ t : ℝ,
      (fun y ↦ spatialConvReal (fun _ _ ↦ ρ₀) ϕ y t) = fun _ ↦ ρ₀ * ∫ z, ϕ z :=
    fun t ↦ funext fun y ↦ spatialConvReal_const ρ₀ hϕ y t
  have hflux : ∀ c y t,
      fluxVelocity c μ κ ζ η ϕ (fun _ _ ↦ ρ₀) (fun _ _ ↦ Ω₀) y t = c • Ω₀ :=
    fun c y t ↦ by
      rw [fluxVelocity_def, hobs_conv t, gradient_const_real, gradient_const_real]; simp
  intro x t
  refine ⟨differentiableAt_const _, differentiableAt_const _, ?_, differentiableAt_const _,
    differentiableAt_const _, contDiffAt_const, ?_, ?_, ?_, ?_, ?_, hΩ₀⟩
  · simp_rw [hflux d₁ _ t]; exact differentiableAt_const _
  · rw [hρ_conv t]; exact contDiffAt_const
  · simp_rw [hρ_conv, laplacian_const_vec]; exact differentiableAt_const _
  · rw [hobs_conv t]; exact differentiableAt_const _
  · simp_rw [hflux d₁ _ t, spatialDivReal_def]; simp
  · rw [gradient_const_real, laplacian_const_vec]; simp [projPerpReal_def]

/-- For any `κ > 0` and `η ∈ ℝ`, there exist an integrable, non-negative, rotationally invariant
potential `ϕ` and a smooth, strictly positive agent density `ρ` whose truncated obstacle density
is strictly negative at `(0, 0)`. -/
theorem exists_positive_density_negative_obstacleDensity {κ : ℝ} (hκ : 0 < κ) (η : ℝ) :
    ∃ (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ) (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      Integrable ϕ volume ∧ (∀ x, 0 ≤ ϕ x) ∧ IsRotationallyInvariant ϕ ∧
      ContDiff ℝ ∞ (Function.uncurry ρ) ∧ (∀ x t, 0 < ρ x t) ∧
      obstacleDensity κ η ϕ ρ 0 0 < 0 := by
  have : ProperSpace E2 := FiniteDimensional.proper ℝ E2
  let ϕ : E2 → ℝ := obstacleRepulsionPotential 1 1
  have hϕ_nonneg : ∀ x, 0 ≤ ϕ x := fun x ↦ by
    dsimp only [ϕ]; rw [obstacleRepulsionPotential_def]; positivity
  have hϕ_cont : Continuous ϕ := by
    rw [show ϕ = _ from funext (obstacleRepulsionPotential_def 1 1)]; fun_prop
  have hϕ_supp : HasCompactSupport ϕ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 1) fun x hx ↦ ?_
    rw [Function.mem_support] at hx; dsimp only [ϕ] at hx; rw [obstacleRepulsionPotential_def] at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt; push Not at hlt; exact hx (by rw [max_eq_right (by linarith)]; ring)
  have hϕ_int : Integrable ϕ volume := hϕ_cont.integrable_of_hasCompactSupport hϕ_supp
  let L₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj 0
  let gcos : E2 → ℝ := fun z ↦ Real.cos (L₀ z) * ϕ z
  let gsin : E2 → ℝ := fun z ↦ Real.sin (L₀ z) * ϕ z
  have hgcos_cont : Continuous gcos := (Real.continuous_cos.comp L₀.continuous).mul hϕ_cont
  have hgcos_int : Integrable gcos volume :=
    hgcos_cont.integrable_of_hasCompactSupport hϕ_supp.mul_left
  have hgsin_int : Integrable gsin volume :=
    ((Real.continuous_sin.comp L₀.continuous).mul hϕ_cont).integrable_of_hasCompactSupport
      hϕ_supp.mul_left
  let Ic : ℝ := ∫ z, gcos z
  have hIc_pos : 0 < Ic := by
    have hpos0 : 0 < gcos 0 := by
      dsimp only [gcos, ϕ]; rw [map_zero, Real.cos_zero, one_mul, obstacleRepulsionPotential_def,
        norm_zero, zero_div, sub_zero, max_eq_left zero_le_one]; positivity
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hgcos_cont
      hϕ_supp.mul_left (fun z ↦ ?_) hpos0.ne'
    by_cases hz : ‖z‖ ≤ 1
    · have hz0 : |L₀ z| ≤ 1 := by
        simpa [L₀, Real.norm_eq_abs] using (PiLp.norm_apply_le z 0).trans hz
      refine mul_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) (hϕ_nonneg z) <;>
        linarith [(abs_le.mp hz0).1, (abs_le.mp hz0).2, Real.pi_gt_three]
    · push Not at hz
      have hzero : ϕ z = 0 := by
        dsimp only [ϕ]; rw [obstacleRepulsionPotential_def, max_eq_right (by linarith)]; ring
      simp [gcos, hzero]
  let A : ℝ := 2 * κ / Ic
  have hA_pos : 0 < A := div_pos (by positivity) hIc_pos
  let ρ : E2 → ℝ → ℝ := fun x _ ↦ A * (2 + Real.cos (L₀ x))
  refine ⟨ϕ, ρ, hϕ_int, hϕ_nonneg, isRotationallyInvariant_obstacleRepulsionPotential 1 1,
    contDiff_const.mul (contDiff_const.add (Real.contDiff_cos.comp
      ((L₀.comp (ContinuousLinearMap.fst ℝ E2 ℝ)).contDiff))),
    fun x _ ↦ mul_pos hA_pos (by linarith [Real.neg_one_le_cos (L₀ x)]), ?_⟩
  let u : ℝ → ℝ := fun r ↦
    2 * A * (∫ z, ϕ z) + A * Ic * Real.cos r + A * (∫ z, gsin z) * Real.sin r
  have hconv_eq : ∀ y s, spatialConvReal ρ ϕ y s = u (L₀ y) := fun y s ↦ by
    rw [spatialConvReal_eq_integral_sub]
    simp_rw [show ∀ w, ρ (y - w) s * ϕ w = (2 * A) * ϕ w +
        ((A * Real.cos (L₀ y)) * gcos w + (A * Real.sin (L₀ y)) * gsin w) from fun w ↦ by
      simp only [ρ, map_sub, Real.cos_sub, gcos, gsin]; ring]
    rw [integral_add (f := fun w ↦ (2 * A) * ϕ w)
        (g := fun w ↦ (A * Real.cos (L₀ y)) * gcos w + (A * Real.sin (L₀ y)) * gsin w)
        (hϕ_int.const_mul _) ((hgcos_int.const_mul _).add (hgsin_int.const_mul _)),
      integral_add (f := fun w ↦ (A * Real.cos (L₀ y)) * gcos w)
        (g := fun w ↦ (A * Real.sin (L₀ y)) * gsin w)
        (hgcos_int.const_mul _) (hgsin_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    simp only [u, Ic]; ring
  have hu_diff : ContDiff ℝ ∞ u := by simp only [u]; fun_prop
  have hfderiv_u : ∀ y, fderiv ℝ (u ∘ L₀) y = deriv u (L₀ y) • L₀ := fun y ↦
    (((hu_diff.differentiable (by simp) (L₀ y)).hasDerivAt.comp_hasFDerivAt y
      L₀.hasFDerivAt)).fderiv
  have he0 : L₀ (EuclideanSpace.single 0 1) = 1 := by simp [L₀]
  have he1 : L₀ (EuclideanSpace.single 1 1) = 0 := by simp [L₀]
  have hpart1 : (fun y ↦ fderiv ℝ (u ∘ L₀) y (EuclideanSpace.single 1 1)) = fun _ ↦ 0 :=
    funext fun y ↦ by simp [hfderiv_u y, he1]
  have hhess : hessianDet (u ∘ L₀) 0 = 0 := by rw [hessianDet_def, hpart1]; simp
  have hlap : Δ (u ∘ L₀) 0 = -A * Ic := by
    have hdiff2 : ContDiff ℝ 2 (u ∘ L₀) := (hu_diff.of_le (by simp)).comp L₀.contDiff
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ)
      ((hdiff2.contDiffAt.hasFDerivAt_fderiv le_rfl).differentiableAt), Fin.sum_univ_two]
    simp only [EuclideanSpace.basisFun_apply, hpart1, fderiv_const_apply, zero_apply, add_zero]
    rw [show (fun y ↦ fderiv ℝ (u ∘ L₀) y (EuclideanSpace.single 0 1)) = deriv u ∘ L₀ from
      funext fun y ↦ by simp [hfderiv_u y, he0]]
    let du : ℝ → ℝ := fun r ↦ -(A * Ic) * Real.sin r + A * (∫ z, gsin z) * Real.cos r
    have hdu : deriv u = du := funext fun r ↦ by
      have hd : HasDerivAt u (0 + A * Ic * (-Real.sin r) + A * (∫ z, gsin z) * Real.cos r) r := by
        dsimp only [u]
        exact (((hasDerivAt_const r (2 * A * ∫ z, ϕ z)).add
          ((Real.hasDerivAt_cos r).const_mul (A * Ic))).add
          ((Real.hasDerivAt_sin r).const_mul (A * ∫ z, gsin z)))
      rw [hd.deriv]; simp only [du]; ring
    have hddu : HasDerivAt du (-(A * Ic)) (L₀ (0 : E2)) := by
      rw [map_zero]
      have hd : HasDerivAt du (-(A * Ic) * Real.cos 0 + A * (∫ z, gsin z) * (-Real.sin 0)) 0 := by
        dsimp only [du]
        exact ((Real.hasDerivAt_sin 0).const_mul (-(A * Ic))).add
          ((Real.hasDerivAt_cos 0).const_mul (A * ∫ z, gsin z))
      convert hd using 1; simp
    rw [hdu, (hddu.comp_hasFDerivAt (0 : E2) L₀.hasFDerivAt).fderiv]
    simp [he0]
  rw [obstacleDensity_def]
  simp only [show ∀ s : ℝ, (fun y ↦ spatialConvReal ρ ϕ y s) = u ∘ L₀ from
    fun s ↦ funext fun y ↦ hconv_eq y s, hhess, hlap, deriv_const]
  have hcalc : 1 + 1 / κ * (-A * Ic) + 1 / κ ^ 2 * 0 - η / κ ^ 2 * 0 = -1 := by
    simp only [A]; field_simp [hκ.ne', hIc_pos.ne']; ring
  linarith

end UniformStatesAndObstacleNegativity

end Papers.arxiv_2206_00329
