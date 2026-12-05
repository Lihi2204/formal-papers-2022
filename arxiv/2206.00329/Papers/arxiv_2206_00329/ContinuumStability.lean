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

public import Papers.arxiv_2206_00329.ContinuumModel
public import Papers.arxiv_2206_00329.Linearization
public import Papers.arxiv_2206_00329.PlaneWaveStability
public import Papers.arxiv_2206_00329.RepulsionPotentials

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Continuum Closure Uniqueness, Theorem 1, Corollary 1, and Asymptotic Regimes

This module completes the continuum stability synthesis for `arXiv:2206.00329v1` under standard
Lean axioms:
- Uniqueness on `[0, π]` / `(0, π)` of the Dirichlet orientation closure ODE profile `(g, h)` and
  its second closure constant `c₂` from Section 2.2.2 (`\eqref{eq:c_constants}`).
- Reduction of the continuum transport velocity to the Self-Organised Hydrodynamics with Repulsion
  (SOHR) flux when obstacle forces vanish (`∇ ρ̄_f = 0` or `ϕ = 0`).
- Theorem 1 wired directly to the Section 2.2.2 orientation
  closure constants `(d₁, d₂, d₃, γ_s)`.
- Corollary 1 for both general absolutely continuous `L¹` potentials
  (`stabilityConst ϕ < μ κ` and sharp `IsLinearlyStable ↔ stabilityConst ϕ ≤ μ κ`) and the
  explicit compactly supported potential `obstacleRepulsionPotential C_ϕ τ` (independence of
  `c₀'`, exact threshold `bifurcationParam μ κ C_ϕ τ < 1`).
- Remark 2 (`κ → ∞` pillar-obstacle limit): decoupling of `fluxVelocity` toward SOHR and eventual
  strict linear stability as `κ → ∞`.
- Appendix C: orthogonal-projection cancellation of the relaxation source
  `(ρ / ε) (1 - ‖Ω‖²) Ω` from `\eqref{relaxmac}`.

## Main declarations

* `Papers.arxiv_2206_00329.eqOn_of_isOrientClosureProfile`,
  `existsUniqueOn_orientClosureProfile`: uniqueness and existence of the Dirichlet closure profile.
* `Papers.arxiv_2206_00329.sohrFluxVelocity`, `fluxVelocity_eq_sohrFluxVelocity`,
  `fluxVelocity_zero_potential`, `isStrictlyLinearlyStable_zero_potential`: SOHR limit.
* `Papers.arxiv_2206_00329.isLinearlyStable_iff`, `theorem1_linear_stability_closure`,
  `theorem1_linear_stability_exists_closure`: Theorem 1.
* `Papers.arxiv_2206_00329.cor_stability_general`, `cor_stability_obstacleRepulsionPotential`,
  `cor_stability_obstacleRepulsionPotential_closure`: Corollary 1.
* `Papers.arxiv_2206_00329.tendsto_fluxVelocity_atTop`,
  `eventually_isStrictlyLinearlyStable_atTop`,
  `eventually_isStrictlyLinearlyStable_obstacleRepulsionPotential_atTop`: Remark 2 (`κ → ∞`).
* `Papers.arxiv_2206_00329.relaxationSource_inner_rot90_eq_zero`,
  `projPerpReal_relaxationSource_eq_zero`, `orthProj_relaxationSource_eq_zero`: Appendix C.

## Source correspondence

* Source: `arXiv:2206.00329v1` (`main.tex`):
  * Section 2.2.2, `\eqref{eq:c_constants}`, SOHR limit
    (lines 303–314).
  * Section 4.1, Theorem 1 (`\label{th:linear_stability}`,
    `\eqref{eq:instability_condition}`), Corollary 1 (`\label{cor:stability}`, `\eqref{eq:c_0}`),
    Remark 2 (`κ → ∞`, lines 536–538), `\eqref{eq:bifurcation_parameter}`.
  * Appendix C, `\eqref{relaxmac}` (lines 1058–1071).

## Formalization notes

* Equation `\eqref{eq:c_0}` proof (`main.tex:531`) prints `C_ϕ² c_0 = max |k|² (φ̂_k)²` in place
  of `c_0 = C_ϕ² c_0'`; `cor_stability_obstacleRepulsionPotential` formalizes the correct
  relation `stabilityConst (obstacleRepulsionPotential C_ϕ τ) = C_ϕ ^ 2 * normalizedStabilityConst`.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace Laplacian

namespace Papers.arxiv_2206_00329

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section ClosureUniqueness

/-- Uniqueness of the Dirichlet orientation closure ODE solution `(g, h)` on `[0, π]` / `(0, π)`
and of the resulting second closure constant `orientCoeff2 ν d_s h`. -/
theorem eqOn_of_isOrientClosureProfile {ν d_s : ℝ} {g₁ h₁ g₂ h₂ : ℝ → ℝ}
    (hp₁ : IsOrientClosureProfile ν d_s g₁ h₁) (hp₂ : IsOrientClosureProfile ν d_s g₂ h₂)
    (hg₁0 : g₁ 0 = 0) (hg₁π : g₁ Real.pi = 0) (hg₂0 : g₂ 0 = 0) (hg₂π : g₂ Real.pi = 0) :
    Set.EqOn g₁ g₂ (Set.Icc 0 Real.pi) ∧ Set.EqOn h₁ h₂ (Set.Ioo 0 Real.pi) ∧
      orientCoeff2 ν d_s h₁ = orientCoeff2 ν d_s h₂ := by
  rw [isOrientClosureProfile_def] at hp₁ hp₂
  have h11 : ((1 : ℕ∞ω) + 1) = 2 := by norm_num
  have hg₁_cd : ContDiff ℝ ((1 : ℕ∞ω) + 1) g₁ := h11 ▸ hp₁.1
  have hg₂_cd : ContDiff ℝ ((1 : ℕ∞ω) + 1) g₂ := h11 ▸ hp₂.1
  obtain ⟨hg₁_diff, -, hdg₁_cd⟩ := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hg₁_cd
  obtain ⟨hg₂_diff, -, hdg₂_cd⟩ := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hg₂_cd
  let u : ℝ → ℝ := fun θ ↦ g₁ θ - g₂ θ
  have hu_cd : ContDiff ℝ ((1 : ℕ∞ω) + 1) u := hg₁_cd.sub hg₂_cd
  obtain ⟨hu_diff, -, hdu_cd⟩ := (contDiff_succ_iff_deriv (n := (1 : ℕ∞ω))).mp hu_cd
  have hdu_eq : ∀ θ, deriv u θ = deriv g₁ θ - deriv g₂ θ := fun θ ↦
    deriv_sub (hg₁_diff θ) (hg₂_diff θ)
  have hddu_eq : ∀ θ, deriv (deriv u) θ = deriv (deriv g₁) θ - deriv (deriv g₂) θ := fun θ ↦ by
    rw [show deriv u = fun x ↦ deriv g₁ x - deriv g₂ x from funext hdu_eq]
    exact deriv_sub (hdg₁_cd.differentiable one_ne_zero θ) (hdg₂_cd.differentiable one_ne_zero θ)
  set β : ℝ := ν / d_s
  have hode : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
      β * Real.sin θ * deriv u θ + deriv (deriv u) θ = 0 := fun θ hθ ↦ by
    have h1 := (hp₁.2 θ hθ).1
    have h2 := (hp₂.2 θ hθ).1
    rw [hdu_eq θ, hddu_eq θ]
    linarith
  let w : ℝ → ℝ := fun θ ↦ deriv u θ * Real.exp (-β * Real.cos θ)
  have hw_hd : ∀ θ, HasDerivAt w
      ((deriv (deriv u) θ + β * Real.sin θ * deriv u θ) * Real.exp (-β * Real.cos θ)) θ :=
    fun θ ↦ by
      have hd_du := (hdu_cd.differentiable one_ne_zero θ).hasDerivAt
      have hd_exp : HasDerivAt (fun x ↦ Real.exp (-β * Real.cos x))
          (Real.exp (-β * Real.cos θ) * (β * Real.sin θ)) θ := by
        convert ((Real.hasDerivAt_cos θ).const_mul (-β)).exp using 1
        ring
      convert hd_du.mul hd_exp using 1
      ring
  have hw_cont : Continuous w :=
    hdu_cd.continuous.mul (Real.continuous_exp.comp (continuous_const.mul Real.continuous_cos))
  have hw_const : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, w θ = w 0 := fun θ hθ ↦ by
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · rfl
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope w _ h0
        (hw_cont.continuousOn.mono (Icc_subset_Icc_right hθ.2)) (fun x _ ↦ hw_hd x)
      have hc_mem : c ∈ Set.Ioo (0 : ℝ) Real.pi := ⟨hc.1, hc.2.trans_le hθ.2⟩
      have hdz : deriv (deriv u) c + β * Real.sin c * deriv u c = 0 := by
        linarith [hode c hc_mem]
      rw [hdz, zero_mul, eq_comm, div_eq_zero_iff] at hslope
      rcases hslope with hsub | h0'
      · linarith
      · linarith
  have hdu_form : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, deriv u θ = w 0 * Real.exp (β * Real.cos θ) :=
    fun θ hθ ↦ by
      have h := hw_const θ hθ
      dsimp only [w] at h
      calc
        deriv u θ = (deriv u θ * Real.exp (-β * Real.cos θ)) * Real.exp (β * Real.cos θ) := by
          rw [mul_assoc, ← Real.exp_add]; simp
        _ = w 0 * Real.exp (β * Real.cos θ) := by rw [h]
  have hu0 : u 0 = 0 := by simp [u, hg₁0, hg₂0]
  have huπ : u Real.pi = 0 := by simp [u, hg₁π, hg₂π]
  have hint_u : (∫ θ in (0 : ℝ)..Real.pi, deriv u θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hu_cd.differentiable (by simp) θ).hasDerivAt)
      (hdu_cd.continuous.intervalIntegrable 0 Real.pi), huπ, hu0, sub_zero]
  have hint_rhs : (∫ θ in (0 : ℝ)..Real.pi, deriv u θ) =
      w 0 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      exact hdu_form θ hθ
  have hexp_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) :=
    intervalIntegral.integral_pos Real.pi_pos (by fun_prop) (fun θ _ ↦ Real.exp_pos _ |>.le)
      ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, Real.exp_pos _⟩
  have hw0 : w 0 = 0 := by
    have hmul : w 0 * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (β * Real.cos θ) = 0 :=
      hint_rhs.symm.trans hint_u
    exact (mul_eq_zero.mp hmul).resolve_right hexp_pos.ne'
  have hdu_zero : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, deriv u θ = 0 := fun θ hθ ↦ by
    rw [hdu_form θ hθ, hw0, zero_mul]
  have hu_eq : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, g₁ θ = g₂ θ := fun θ hθ ↦ by
    suffices u θ = 0 from sub_eq_zero.mp this
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · exact hu0
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u (deriv u) h0
        (hu_cd.continuous.continuousOn.mono (Icc_subset_Icc_right hθ.2))
        (fun x _ ↦ (hu_cd.differentiable (by simp) x).hasDerivAt)
      rw [hdu_zero c ⟨hc.1.le, hc.2.le.trans hθ.2⟩, hu0, sub_zero, eq_comm, div_eq_zero_iff]
        at hslope
      rcases hslope with h | h
      · exact h
      · linarith
  have hh_eq : Set.EqOn h₁ h₂ (Set.Ioo 0 Real.pi) := fun θ hθ ↦ by
    rw [(hp₁.2 θ hθ).2, (hp₂.2 θ hθ).2, hu_eq θ ⟨hθ.1.le, hθ.2.le⟩]
  have hc2_eq : orientCoeff2 ν d_s h₁ = orientCoeff2 ν d_s h₂ := by
    rw [orientCoeff2_def, orientCoeff2_def]
    have hnum : (∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ 2 * Real.cos θ * vonMisesDensity ν d_s θ * h₁ θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin θ ^ 2 * Real.cos θ * vonMisesDensity ν d_s θ * h₂ θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | h0
      · simp
      · rcases eq_or_lt_of_le hθ.2 with rfl | hπ
        · simp
        · rw [hh_eq ⟨h0, hπ⟩]
    have hden : (∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ 2 * vonMisesDensity ν d_s θ * h₁ θ) =
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin θ ^ 2 * vonMisesDensity ν d_s θ * h₂ θ := by
      refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      rcases eq_or_lt_of_le hθ.1 with rfl | h0
      · simp
      · rcases eq_or_lt_of_le hθ.2 with rfl | hπ
        · simp
        · rw [hh_eq ⟨h0, hπ⟩]
    rw [hnum, hden]
  exact ⟨hu_eq, hh_eq, hc2_eq⟩

/-- Existence and uniqueness (on `[0, π]` / `(0, π)`) of the Dirichlet orientation closure
profile `(g, h)` with `0 < orientCoeff2 ν d_s h < 1` for `ν > 0` and `d_s > 0`. -/
theorem existsUniqueOn_orientClosureProfile {ν d_s : ℝ} (hν : 0 < ν) (hd_s : 0 < d_s) :
    ∃ g h : ℝ → ℝ,
      IsOrientClosureProfile ν d_s g h ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      0 < orientCoeff2 ν d_s h ∧ orientCoeff2 ν d_s h < 1 ∧
      ∀ g' h' : ℝ → ℝ, IsOrientClosureProfile ν d_s g' h' → g' 0 = 0 → g' Real.pi = 0 →
        Set.EqOn g' g (Set.Icc 0 Real.pi) ∧ Set.EqOn h' h (Set.Ioo 0 Real.pi) ∧
          orientCoeff2 ν d_s h' = orientCoeff2 ν d_s h := by
  obtain ⟨g, h, hprof, hg0, hgπ, hc2_pos, hc2_lt⟩ :=
    exists_orientClosureProfile_pos_coeff2_zero_endpoints hν hd_s
  exact ⟨g, h, hprof, hg0, hgπ, hc2_pos, hc2_lt, fun g' h' hp' h'0 h'π ↦
    eqOn_of_isOrientClosureProfile hp' hprof h'0 h'π hg0 hgπ⟩

end ClosureUniqueness

section SOHRLimit

/-- Self-Organised Hydrodynamics with Repulsion (SOHR) transport velocity
`c Ω - (μ / ζ) ∇ ρ_g` obtained when obstacle forces vanish (`∇ ρ̄_f = 0`). -/
noncomputable def sohrFluxVelocity (c μ ζ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  c • Ω x t - (μ / ζ) • gradient (fun y ↦ ρ y t) x

theorem sohrFluxVelocity_def (c μ ζ : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sohrFluxVelocity c μ ζ ρ Ω x t =
      c • Ω x t - (μ / ζ) • gradient (fun y ↦ ρ y t) x := by
  rfl

/-- When `∇ ρ̄_f(x, t) = 0`, `fluxVelocity` coincides with `sohrFluxVelocity`. -/
theorem fluxVelocity_eq_sohrFluxVelocity (c μ κ ζ η : ℝ)
    (ϕ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (hobs : gradient (fun y ↦ spatialConvReal (obstacleDensity κ η ϕ ρ) ϕ y t) x = 0) :
    fluxVelocity c μ κ ζ η ϕ ρ Ω x t = sohrFluxVelocity c μ ζ ρ Ω x t := by
  rw [fluxVelocity_def, sohrFluxVelocity_def, hobs, smul_zero, sub_zero]

/-- In the absence of obstacle interaction (`ϕ = 0`), the obstacle density reduces identically to
`1`, `fluxVelocity` equals `sohrFluxVelocity`, and the continuum PDE reduces to the SOHR
system. -/
theorem fluxVelocity_zero_potential (c μ κ ζ η : ℝ)
    (ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ)
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    obstacleDensity κ η 0 ρ x t = 1 ∧
      fluxVelocity c μ κ ζ η 0 ρ Ω x t = sohrFluxVelocity c μ ζ ρ Ω x t := by
  have hconv0 : ∀ (F : E2 → ℝ → ℝ) (y : E2) (s : ℝ), spatialConvReal F 0 y s = 0 :=
    fun F y s ↦ by rw [spatialConvReal_def, MeasureTheory.convolution_def]; simp
  have hlap0 : ∀ (y : E2) (s : ℝ), Δ (fun z ↦ spatialConvReal ρ 0 z s) y = 0 := fun y s ↦ by
    simp only [hconv0 ρ _ s]
    rw [TauCeti.laplacian_eq_traceL]; simp
  have hhess0 : hessianDet (fun _ ↦ (0 : ℝ)) x = 0 := by rw [hessianDet_def]; simp
  have hobs : obstacleDensity κ η 0 ρ x t = 1 := by
    rw [obstacleDensity_def]
    simp_rw [hlap0, hconv0]
    simp [hhess0]
  have hgrad0 : gradient (fun y ↦ spatialConvReal (obstacleDensity κ η 0 ρ) 0 y t) x = 0 := by
    simp_rw [hconv0 _ _ t]
    exact (hasGradientAt_iff_hasFDerivAt.mpr
      ((map_zero (InnerProductSpace.toDual ℝ E2)) ▸ hasFDerivAt_const 0 x)).gradient
  exact ⟨hobs, fluxVelocity_eq_sohrFluxVelocity c μ κ ζ η 0 ρ Ω x t hgrad0⟩

/-- In the pure SOHR regime without obstacle interaction (`ϕ = 0`) and `μ > 0`, every uniform
state is strictly linearly stable. -/
theorem isStrictlyLinearlyStable_zero_potential {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hμ : 0 < μ) (hκ : 0 < κ)
    (hζ : 0 < ζ) (hη : 0 ≤ η) (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hγ_s : 0 < γ_s) :
    IsStrictlyLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ 0 ∧
      IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ 0 := by
  have hrot : IsRotationallyInvariant (0 : E2 → ℝ) := by
    rw [isRotationallyInvariant_def]; intro _ _ _; rfl
  refine isStrictlyLinearlyStable_of_forall_lt hρ₀ hΩ₀ hκ hζ hη hd₁ hd₃ hγ_s hrot
    (integrable_zero _ _ _) fun z _ ↦ ?_
  have hr : radialFourierTransform (0 : E2 → ℝ) z = 0 := by
    rw [radialFourierTransform_def, fourierTransform2D_def]; simp
  rw [hr]; nlinarith [mul_pos hμ hκ]

end SOHRLimit

section Theorem1AndCorollary1

/-- Linear stability equivalence for `IsLinearlyStable`: absence of unstable modes holds iff
`z ^ 2 * (radialFourierTransform ϕ z) ^ 2 ≤ μ * κ` for all `z > 0`. -/
theorem isLinearlyStable_iff {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hρ₀ : 0 < ρ₀)
    (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η) (hd₁ : 0 < d₁) (hd₃ : 0 < d₃)
    (hγ_s : 0 < γ_s) (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume) :
    IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ ↔
      ∀ z : ℝ, 0 < z → z ^ 2 * (radialFourierTransform ϕ z) ^ 2 ≤ μ * κ := by
  rw [isLinearlyStable_def,
    isLinearlyUnstable_iff (d₂ := d₂) hρ₀ hΩ₀ hκ hζ hη hd₁ hd₃ hγ_s hϕ_rot hϕ_int]
  push Not; rfl

/-- Theorem 1 wired to the Section 2.2.2 closure constants
`(d₁, d₂, d₃, γ_s)` generated by any positive closure profile `(g, h)` with
`orientCoeff2 ν d_s h > 0` (or Dirichlet boundary conditions `g 0 = 0`, `g π = 0`). -/
theorem theorem1_linear_stability_closure {ρ₀ μ κ ζ η u₀ r_A ν d_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} {g h : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hu₀ : 0 < u₀) (hr_A : r_A ≠ 0) (hν : 0 < ν) (hd_s : 0 < d_s)
    (hprof : IsOrientClosureProfile ν d_s g h) (hg0 : g 0 = 0) (hgπ : g Real.pi = 0)
    (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume) :
    IsLinearlyUnstable ρ₀ μ κ ζ η
        (transportCoeff u₀ (orientCoeff1 ν d_s))
        (transportCoeff u₀ (orientCoeff2 ν d_s h))
        (transportCoeff u₀ (orientCoeff3 ν d_s))
        (viscosityCoeff r_A ν d_s (orientCoeff2 ν d_s h)) Ω₀ ϕ ↔
      ∃ z : ℝ, 0 < z ∧ μ * κ < z ^ 2 * (radialFourierTransform ϕ z) ^ 2 := by
  obtain ⟨g₀, h₀, hp₀, hg₀0, hg₀π, hc2_pos, -⟩ :=
    exists_orientClosureProfile_pos_coeff2_zero_endpoints hν hd_s
  have hc2_eq : orientCoeff2 ν d_s h = orientCoeff2 ν d_s h₀ :=
    (eqOn_of_isOrientClosureProfile hprof hp₀ hg0 hgπ hg₀0 hg₀π).2.2
  exact isLinearlyUnstable_iff hρ₀ hΩ₀ hκ hζ hη
    (transportCoeff_orientCoeff1_pos hu₀ hν hd_s)
    (transportCoeff_orientCoeff3_pos hu₀ hν hd_s)
    (viscosityCoeff_pos_of_closure hr_A hν hd_s (hc2_eq ▸ hc2_pos))
    hϕ_rot hϕ_int

/-- Existential form of Theorem 1 producing the canonical
Dirichlet orientation closure profile `(g, h)` from physical parameters `u₀, ν, d_s > 0`,
`r_A ≠ 0`. -/
theorem theorem1_linear_stability_exists_closure {ρ₀ μ κ ζ η u₀ r_A ν d_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hu₀ : 0 < u₀) (hr_A : r_A ≠ 0) (hν : 0 < ν) (hd_s : 0 < d_s)
    (hϕ_rot : IsRotationallyInvariant ϕ) (hϕ_int : Integrable ϕ volume) :
    ∃ g h : ℝ → ℝ, IsOrientClosureProfile ν d_s g h ∧ g 0 = 0 ∧ g Real.pi = 0 ∧
      0 < orientCoeff2 ν d_s h ∧ orientCoeff2 ν d_s h < 1 ∧
      (IsLinearlyUnstable ρ₀ μ κ ζ η
          (transportCoeff u₀ (orientCoeff1 ν d_s))
          (transportCoeff u₀ (orientCoeff2 ν d_s h))
          (transportCoeff u₀ (orientCoeff3 ν d_s))
          (viscosityCoeff r_A ν d_s (orientCoeff2 ν d_s h)) Ω₀ ϕ ↔
        ∃ z : ℝ, 0 < z ∧ μ * κ < z ^ 2 * (radialFourierTransform ϕ z) ^ 2) := by
  obtain ⟨g, h, hprof, hg0, hgπ, hc2_pos, hc2_lt⟩ :=
    exists_orientClosureProfile_pos_coeff2_zero_endpoints hν hd_s
  exact ⟨g, h, hprof, hg0, hgπ, hc2_pos, hc2_lt,
    theorem1_linear_stability_closure hρ₀ hΩ₀ hκ hζ hη hu₀ hr_A hν hd_s hprof hg0 hgπ
      hϕ_rot hϕ_int⟩

/-- Corollary 1, general potential form: for a rotationally invariant
potential `ϕ ∈ L¹` with `∇ ϕ ∈ L¹`, almost everywhere differentiable and absolutely continuous on
slices, `stabilityConst ϕ` is an attained global maximum on `[0, ∞)`, `IsLinearlyStable` holds iff
`stabilityConst ϕ ≤ μ * κ`, and `stabilityConst ϕ < μ * κ` implies `IsStrictlyLinearlyStable`. -/
theorem cor_stability_general {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hγ_s : 0 < γ_s)
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume) (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b) :
    IsGreatest ((fun z : ℝ ↦ z ^ 2 * (radialFourierTransform ϕ z) ^ 2) '' Set.Ici (0 : ℝ))
        (stabilityConst ϕ) ∧
      (IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ ↔ stabilityConst ϕ ≤ μ * κ) ∧
      (stabilityConst ϕ < μ * κ →
        IsStrictlyLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ ∧
          IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ) := by
  have hgreat := isGreatest_stabilityConst hrot hint hgrad hdiff hac
  refine ⟨hgreat, ?_, fun hlt ↦ ?_⟩
  · rw [isLinearlyStable_iff (d₂ := d₂) hρ₀ hΩ₀ hκ hζ hη hd₁ hd₃ hγ_s hrot hint]
    constructor
    · intro hle
      obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := hgreat.1
      rw [← hz₀_eq]
      rcases eq_or_lt_of_le hz₀_mem with rfl | hz₀_pos
      · have h1 := hle 1 zero_lt_one
        have hnn : 0 ≤ (1 : ℝ) ^ 2 * (radialFourierTransform ϕ 1) ^ 2 := by positivity
        simpa using hnn.trans h1
      · exact hle z₀ hz₀_pos
    · intro hle z hz
      exact (hgreat.2 ⟨z, hz.le, rfl⟩).trans hle
  · exact isStrictlyLinearlyStable_of_forall_lt hρ₀ hΩ₀ hκ hζ hη hd₁ hd₃ hγ_s hrot hint
      fun z hz ↦ (hgreat.2 ⟨z, hz.le, rfl⟩).trans_lt hlt

/-- Corollary 1, explicit potential form (`obstacleRepulsionPotential`):
`normalizedStabilityConst C_ϕ τ` is positive and independent of `C_ϕ ≠ 0` and `τ > 0`,
`stabilityConst = C_ϕ² * normalizedStabilityConst`, `1 < bifurcationParam` implies strict linear
stability, and `bifurcationParam < 1 ↔ IsLinearlyUnstable`. -/
theorem cor_stability_obstacleRepulsionPotential {ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s C_ϕ τ : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ)
    (hη : 0 ≤ η) (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hγ_s : 0 < γ_s) (hC : C_ϕ ≠ 0) (hτ : 0 < τ) :
    0 < normalizedStabilityConst C_ϕ τ ∧
      normalizedStabilityConst C_ϕ τ = stabilityConst (obstacleRepulsionPotential 1 1) ∧
      stabilityConst (obstacleRepulsionPotential C_ϕ τ) =
        C_ϕ ^ 2 * normalizedStabilityConst C_ϕ τ ∧
      (1 < bifurcationParam μ κ C_ϕ τ →
        IsStrictlyLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ (obstacleRepulsionPotential C_ϕ τ) ∧
          IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ (obstacleRepulsionPotential C_ϕ τ)) ∧
      (bifurcationParam μ κ C_ϕ τ < 1 ↔
        IsLinearlyUnstable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ (obstacleRepulsionPotential C_ϕ τ)) := by
  have hrot := isRotationallyInvariant_obstacleRepulsionPotential C_ϕ τ
  have hint := integrable_obstacleRepulsionPotential (C_ϕ := C_ϕ) hτ
  have hgen := cor_stability_general (μ := μ) (d₂ := d₂) hρ₀ hΩ₀ hκ hζ hη hd₁ hd₃ hγ_s hrot hint
    (integrable_gradient_obstacleRepulsionPotential hτ)
    (ae_differentiableAt_obstacleRepulsionPotential hτ)
    (absolutelyContinuousOnInterval_slice_obstacleRepulsionPotential hτ)
  have hstab_eq : stabilityConst (obstacleRepulsionPotential C_ϕ τ) =
      C_ϕ ^ 2 * normalizedStabilityConst C_ϕ τ := by
    rw [stabilityConst_obstacleRepulsionPotential_eq hτ, normalizedStabilityConst_eq_unit hC hτ]
  have hc0_pos : 0 < normalizedStabilityConst C_ϕ τ := normalizedStabilityConst_pos hC hτ
  have hstab_pos : 0 < stabilityConst (obstacleRepulsionPotential C_ϕ τ) := by
    rw [hstab_eq]; exact mul_pos (sq_pos_of_ne_zero hC) hc0_pos
  refine ⟨hc0_pos, normalizedStabilityConst_eq_unit hC hτ, hstab_eq, ?_, ?_⟩
  · intro hbp
    rw [one_lt_bifurcationParam_iff_stabilityConst_lt hC hτ] at hbp
    exact hgen.2.2 hbp
  · rw [bifurcationParam_eq_div_stabilityConst hC hτ, div_lt_one hstab_pos,
      ← not_le, ← hgen.2.1, isLinearlyStable_def, not_not]

/-- Corollary 1 wired directly to the Section 2.2.2 closure constants
from `(u₀, r_A, ν, d_s)` for the explicit repulsion potential `obstacleRepulsionPotential C_ϕ τ`. -/
theorem cor_stability_obstacleRepulsionPotential_closure
    {ρ₀ μ κ ζ η u₀ r_A ν d_s C_ϕ τ : ℝ} {Ω₀ : EuclideanSpace ℝ (Fin 2)} {g h : ℝ → ℝ}
    (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hκ : 0 < κ) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hu₀ : 0 < u₀) (hr_A : r_A ≠ 0) (hν : 0 < ν) (hd_s : 0 < d_s)
    (hprof : IsOrientClosureProfile ν d_s g h) (hg0 : g 0 = 0) (hgπ : g Real.pi = 0)
    (hC : C_ϕ ≠ 0) (hτ : 0 < τ) :
    (1 < bifurcationParam μ κ C_ϕ τ →
      IsStrictlyLinearlyStable ρ₀ μ κ ζ η
        (transportCoeff u₀ (orientCoeff1 ν d_s))
        (transportCoeff u₀ (orientCoeff2 ν d_s h))
        (transportCoeff u₀ (orientCoeff3 ν d_s))
        (viscosityCoeff r_A ν d_s (orientCoeff2 ν d_s h))
        Ω₀ (obstacleRepulsionPotential C_ϕ τ) ∧
      IsLinearlyStable ρ₀ μ κ ζ η
        (transportCoeff u₀ (orientCoeff1 ν d_s))
        (transportCoeff u₀ (orientCoeff2 ν d_s h))
        (transportCoeff u₀ (orientCoeff3 ν d_s))
        (viscosityCoeff r_A ν d_s (orientCoeff2 ν d_s h))
        Ω₀ (obstacleRepulsionPotential C_ϕ τ)) ∧
    (bifurcationParam μ κ C_ϕ τ < 1 ↔
      IsLinearlyUnstable ρ₀ μ κ ζ η
        (transportCoeff u₀ (orientCoeff1 ν d_s))
        (transportCoeff u₀ (orientCoeff2 ν d_s h))
        (transportCoeff u₀ (orientCoeff3 ν d_s))
        (viscosityCoeff r_A ν d_s (orientCoeff2 ν d_s h))
        Ω₀ (obstacleRepulsionPotential C_ϕ τ)) := by
  obtain ⟨g₀, h₀, hp₀, hg₀0, hg₀π, hc2_pos, -⟩ :=
    exists_orientClosureProfile_pos_coeff2_zero_endpoints hν hd_s
  have hc2_eq : orientCoeff2 ν d_s h = orientCoeff2 ν d_s h₀ :=
    (eqOn_of_isOrientClosureProfile hprof hp₀ hg0 hgπ hg₀0 hg₀π).2.2
  have hcor := cor_stability_obstacleRepulsionPotential (μ := μ)
    (d₂ := transportCoeff u₀ (orientCoeff2 ν d_s h))
    hρ₀ hΩ₀ hκ hζ hη
    (transportCoeff_orientCoeff1_pos hu₀ hν hd_s)
    (transportCoeff_orientCoeff3_pos hu₀ hν hd_s)
    (viscosityCoeff_pos_of_closure hr_A hν hd_s (hc2_eq ▸ hc2_pos))
    hC hτ
  exact ⟨hcor.2.2.2.1, hcor.2.2.2.2⟩

end Theorem1AndCorollary1

section Remark2AndAppendixC

/-- Remark 2 (`κ → ∞` limit): for any smooth agent density `ρ` and continuous compactly
supported repulsion kernel `ϕ`, `fluxVelocity c μ κ ζ η ϕ ρ Ω x t` converges to the decoupled
SOHR transport velocity `sohrFluxVelocity c μ ζ ρ Ω x t` as `κ → +∞`. -/
theorem tendsto_fluxVelocity_atTop (c μ ζ η : ℝ)
    {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ} (hϕ_cont : Continuous ϕ) (hϕ_supp : HasCompactSupport ϕ)
    {ρ : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hρ : ContDiff ℝ ∞ (Function.uncurry ρ))
    (Ω : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    Tendsto (fun κ : ℝ ↦ fluxVelocity c μ κ ζ η ϕ ρ Ω x t) atTop
      (𝓝 (sohrFluxVelocity c μ ζ ρ Ω x t)) := by
  obtain ⟨g₁, g₂, g₃, hgrad⟩ := gradient_spatialConvReal_obstacleDensity_eq hϕ_cont hϕ_supp hρ x t
  have hinv : Tendsto (fun κ : ℝ ↦ 1 / κ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsq : Tendsto (fun κ : ℝ ↦ κ ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hinv2 : Tendsto (fun κ : ℝ ↦ 1 / κ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsq
  have hη2 : Tendsto (fun κ : ℝ ↦ -(η / κ ^ 2)) atTop (𝓝 0) := by
    simpa only [neg_zero] using
      (tendsto_const_nhds.div_atTop hsq : Tendsto (fun κ ↦ η / κ ^ 2) atTop (𝓝 0)).neg
  have hv1 : Tendsto (fun κ : ℝ ↦ (1 / κ) • g₁) atTop (𝓝 (0 : E2)) := by
    simpa only [zero_smul] using hinv.smul_const g₁
  have hv2 : Tendsto (fun κ : ℝ ↦ (1 / κ ^ 2) • g₂) atTop (𝓝 (0 : E2)) := by
    simpa only [zero_smul] using hinv2.smul_const g₂
  have hv3 : Tendsto (fun κ : ℝ ↦ (-(η / κ ^ 2)) • g₃) atTop (𝓝 (0 : E2)) := by
    simpa only [zero_smul] using hη2.smul_const g₃
  have hv : Tendsto (fun κ : ℝ ↦ (1 / κ) • g₁ + (1 / κ ^ 2) • g₂ + (-(η / κ ^ 2)) • g₃)
      atTop (𝓝 (0 : E2)) := by
    simpa only [add_zero] using (hv1.add hv2).add hv3
  have hobs_grad : Tendsto
      (fun κ : ℝ ↦ (1 / ζ) • ((1 / κ) • g₁ + (1 / κ ^ 2) • g₂ + (-(η / κ ^ 2)) • g₃))
      atTop (𝓝 (0 : E2)) := by
    simpa only [smul_zero] using (tendsto_const_nhds (x := (1 / ζ : ℝ))).smul hv
  have hflux_tend : Tendsto (fun κ : ℝ ↦
      c • Ω x t - (1 / ζ) • ((1 / κ) • g₁ + (1 / κ ^ 2) • g₂ + (-(η / κ ^ 2)) • g₃) -
        (μ / ζ) • gradient (fun y ↦ ρ y t) x) atTop (𝓝 (sohrFluxVelocity c μ ζ ρ Ω x t)) := by
    convert ((tendsto_const_nhds (x := c • Ω x t)).sub hobs_grad).sub
      (tendsto_const_nhds (x := (μ / ζ) • gradient (fun y ↦ ρ y t) x)) using 1
    rw [sohrFluxVelocity_def, sub_zero]
  refine hflux_tend.congr fun κ ↦ ?_
  rw [fluxVelocity_def, hgrad κ η]

/-- Remark 2 (`κ → ∞` limit): for `μ > 0` and any regular potential `ϕ`, uniform states become
strictly linearly stable for all sufficiently large obstacle spring stiffnesses `κ` (specifically
for all `κ > stabilityConst ϕ / μ`). -/
theorem eventually_isStrictlyLinearlyStable_atTop {ρ₀ μ ζ η d₁ d₂ d₃ γ_s : ℝ}
    {Ω₀ : EuclideanSpace ℝ (Fin 2)} {ϕ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hμ : 0 < μ) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hγ_s : 0 < γ_s)
    (hrot : IsRotationallyInvariant ϕ) (hint : Integrable ϕ volume)
    (hgrad : Integrable (gradient ϕ) volume) (hdiff : ∀ᵐ x ∂volume, DifferentiableAt ℝ ϕ x)
    (hac : ∀ (y a b : ℝ), a ≤ b →
      AbsolutelyContinuousOnInterval (fun t ↦ ϕ (WithLp.toLp 2 ![t, y])) a b) :
    ∀ᶠ κ in atTop,
      IsStrictlyLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ ∧
        IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ ϕ := by
  have hlt_ev : ∀ᶠ κ in atTop, stabilityConst ϕ / μ < κ :=
    eventually_gt_atTop (stabilityConst ϕ / μ)
  filter_upwards [hlt_ev, eventually_gt_atTop (0 : ℝ)] with κ hκ_gt hκ_pos
  have hlt : stabilityConst ϕ < μ * κ := by rwa [div_lt_iff₀ hμ, mul_comm] at hκ_gt
  exact (cor_stability_general hρ₀ hΩ₀ hκ_pos hζ hη hd₁ hd₃ hγ_s hrot hint hgrad hdiff hac).2.2 hlt

/-- Remark 2 (`κ → ∞` limit) specialized to `obstacleRepulsionPotential C_ϕ τ`. -/
theorem eventually_isStrictlyLinearlyStable_obstacleRepulsionPotential_atTop
    {ρ₀ μ ζ η d₁ d₂ d₃ γ_s C_ϕ τ : ℝ} {Ω₀ : EuclideanSpace ℝ (Fin 2)}
    (hρ₀ : 0 < ρ₀) (hΩ₀ : ‖Ω₀‖ = 1) (hμ : 0 < μ) (hζ : 0 < ζ) (hη : 0 ≤ η)
    (hd₁ : 0 < d₁) (hd₃ : 0 < d₃) (hγ_s : 0 < γ_s) (hτ : 0 < τ) :
    ∀ᶠ κ in atTop,
      IsStrictlyLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ (obstacleRepulsionPotential C_ϕ τ) ∧
        IsLinearlyStable ρ₀ μ κ ζ η d₁ d₂ d₃ γ_s Ω₀ (obstacleRepulsionPotential C_ϕ τ) :=
  eventually_isStrictlyLinearlyStable_atTop hρ₀ hΩ₀ hμ hζ hη hd₁ hd₃ hγ_s
    (isRotationallyInvariant_obstacleRepulsionPotential C_ϕ τ)
    (integrable_obstacleRepulsionPotential hτ)
    (integrable_gradient_obstacleRepulsionPotential hτ)
    (ae_differentiableAt_obstacleRepulsionPotential hτ)
    (absolutelyContinuousOnInterval_slice_obstacleRepulsionPotential hτ)

/-- Appendix C (`\eqref{relaxmac}`): the relaxation source vector `(ρ / ε) (1 - ‖Ω‖²) Ω` is
always orthogonal to `rot90 Ω` (i.e., parallel to `Ω`) for every `Ω ∈ ℝ²`. -/
theorem relaxationSource_inner_rot90_eq_zero (ρ ε : ℝ) (Ω : EuclideanSpace ℝ (Fin 2)) :
    ⟪((ρ / ε) * (1 - ‖Ω‖ ^ 2)) • Ω, rot90 Ω⟫ = 0 := by
  rw [inner_smul_left, inner_rot90_right, mul_zero]

/-- Appendix C (`\eqref{relaxmac}`): for any nonzero vector `Ω ≠ 0` (without requiring
`‖Ω‖ = 1`), the orthogonal projection `projPerpReal (‖Ω‖⁻¹ • Ω)` onto `Ω⊥` annihilates the
relaxation source `(ρ / ε) (1 - ‖Ω‖²) Ω`. -/
theorem projPerpReal_relaxationSource_eq_zero (ρ ε : ℝ) {Ω : EuclideanSpace ℝ (Fin 2)}
    (hΩ : Ω ≠ 0) :
    projPerpReal (‖Ω‖⁻¹ • Ω) (((ρ / ε) * (1 - ‖Ω‖ ^ 2)) • Ω) = 0 := by
  rw [projPerpReal_def, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq,
    smul_smul, sub_eq_zero]
  simp only [RCLike.conj_to_real]
  refine congrArg (fun r : ℝ ↦ r • Ω) ?_
  trans (ρ / ε) * (1 - ‖Ω‖ ^ 2) * (‖Ω‖⁻¹ * ‖Ω‖) ^ 2
  · rw [inv_mul_cancel₀ (norm_ne_zero_iff.mpr hΩ), one_pow, mul_one]
  · ring

private example :
    ∃ Ω : EuclideanSpace ℝ (Fin 2),
      Ω ≠ 0 ∧ ‖Ω‖ ≠ 1 ∧ (((1 / 1 : ℝ) * (1 - ‖Ω‖ ^ 2)) • Ω) ≠ 0 ∧
        projPerpReal (‖Ω‖⁻¹ • Ω) (((1 / 1 : ℝ) * (1 - ‖Ω‖ ^ 2)) • Ω) = 0 := by
  let Ω : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have h0 : Ω 0 = 2 := rfl
  have h1 : Ω 1 = 0 := rfl
  have hsq : ‖Ω‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1]
    simp only [Real.norm_eq_abs]
    norm_num
  have hnorm : ‖Ω‖ = 2 := by nlinarith [norm_nonneg Ω, hsq]
  have hΩ : Ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; norm_num)
  refine ⟨Ω, hΩ, by rw [hnorm]; norm_num, ?_, projPerpReal_relaxationSource_eq_zero 1 1 hΩ⟩
  rw [hsq]
  exact smul_ne_zero (by norm_num) hΩ

/-- Appendix C (`\eqref{relaxmac}`): for any nonzero vector `Ω ≠ 0`, the true orthogonal
projection `v - (⟪v, Ω⟫ / ‖Ω‖²) • Ω` onto `Ω⊥` annihilates the relaxation source
`v = (ρ / ε) (1 - ‖Ω‖²) Ω`. -/
theorem orthProj_relaxationSource_eq_zero (ρ ε : ℝ) {Ω : EuclideanSpace ℝ (Fin 2)}
    (hΩ : Ω ≠ 0) :
    let v := ((ρ / ε) * (1 - ‖Ω‖ ^ 2)) • Ω
    v - (⟪v, Ω⟫ / ‖Ω‖ ^ 2) • Ω = 0 := by
  dsimp only
  have hnorm2 : ‖Ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hΩ)
  rw [inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [RCLike.conj_to_real]
  rw [show ρ / ε * (1 - ‖Ω‖ ^ 2) * ‖Ω‖ ^ 2 / ‖Ω‖ ^ 2 = ρ / ε * (1 - ‖Ω‖ ^ 2) by
    field_simp [hnorm2], sub_self]

end Remark2AndAppendixC

end Papers.arxiv_2206_00329
