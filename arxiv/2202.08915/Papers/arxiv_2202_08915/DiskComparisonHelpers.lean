module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott W McCue, Bronwyn H Bradshaw-Hajek,
   Matthew J Simpson, "Exact time-dependent solutions of a Fisher-KPP-like equation obtained
   with nonclassical symmetry analysis", arXiv:2202.08915 (v1),
   https://arxiv.org/abs/2202.08915. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.BesselZero
public import Papers.arxiv_2202_08915.Defs
public import Papers.arxiv_2202_08915.NonclassicalSymmetry
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.SpecialFunctions.BesselIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# 2D Disk Nonlinear Kirchhoff Comparison & Extinction Helpers (`arxiv-2202.08915`)

Internal helper module proving the Kirchhoff-transformation comparison principle, uniform
exponential extinction `O(exp(-β t))`, and Bessel-weighted mass decay for general nonnegative
classical solutions of `∂_t u = div(D(u) ∇u) + R(u)` with `D(u) = β / (u + β)` and
`R(u) = β (1 - u) ln(1 + u / β)` on a 2D disk `B(0, L)` when `L < j_{0,1} / √(1 + β)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_08915

open Filter MeasureTheory Set
open scoped ContDiff Gradient InnerProductSpace Real Topology

/-- Exact 2D radial nonlinear-diffusivity comparison profile
`β (exp(ln(1 + u₀ / β) exp(-β t) J₀(√(1 + β) ‖p‖)) - 1)` on `ℝ²`. -/
@[expose] def diskBesselExact (β u₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
    Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p) - 1)

/-- Unapplied definitional equality for `diskBesselExact`. -/
theorem diskBesselExact_def (β u₀ : ℝ) :
    diskBesselExact β u₀ = fun p t ↦
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p) - 1) :=
  rfl

/-- Evaluation of `diskBesselExact`. -/
@[simp]
theorem diskBesselExact_apply (β u₀ : ℝ) (p : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    diskBesselExact β u₀ p t =
      β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * t) *
        Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p) - 1) :=
  rfl

private theorem unitDiskBesselCosMode_eq_besselJ (s : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    Real.unitDiskBesselCosMode 0 s p = Real.besselJ 0 (s * ‖p‖) := by
  rw [Real.unitDiskBesselCosMode_def, show (0 : ℝ) = ((0 : ℕ) : ℝ) by norm_num,
    Real.besselJ_natCast_eq_pow_mul_besselJReduced,
    show p 0 ^ 2 + p 1 ^ 2 = ‖p‖ ^ 2 by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp]
  simp [mul_pow]

/-- `diskBesselExact` agrees with `bFamilyAnsatzND` applied to `radialPsi2D`. -/
theorem diskBesselExact_eq_radial2D {β u₀ : ℝ} (hβ : 0 < β) (p : EuclideanSpace ℝ (Fin 2))
    (t : ℝ) :
    diskBesselExact β u₀ p t = bFamilyAnsatzND (1 + β) β (-β)
      (radialPsi2D (1 + β) (-β * Real.log (1 + u₀ / β))) p t := by
  rw [diskBesselExact_apply, unitDiskBesselCosMode_eq_besselJ, radial2D_eq_exactFormula hβ]

private theorem unitDiskBesselCosMode_pos_closedBall {L β : ℝ} (hβ : 0 < β)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L) :
    0 < Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p := by
  rw [Metric.mem_closedBall, dist_zero_right] at hp
  rw [unitDiskBesselCosMode_eq_besselJ]
  have hs_pos : 0 < Real.sqrt (1 + β) := Real.sqrt_pos.mpr (by linarith)
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · refine Real.besselJ_pos_of_pos_of_lt_first_zero (by norm_num)
      (mul_pos hs_pos (norm_pos_iff.mpr hp0)) ?_
    rw [Real.besselJOrderZero_zero_one_eq_besselJZero]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp hs_pos.le) ((lt_div_iff₀' hs_pos).mp hL)

private theorem besselJ_zero_abs_le_one (x : ℝ) : |Real.besselJ 0 x| ≤ 1 := by
  simpa using Real.abs_besselJ_int_le_one 0 x

/-- Existence of a radial exact Bessel profile `diskBesselExact β u₀ · 0` dominating any
continuous initial profile on `closedBall 0 L` when `L < j_{0,1} / √(1 + β)`. -/
theorem exists_diskBesselExact_initial_ge {L β : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β))
    {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : ContinuousOn g (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L)) :
    ∃ u₀ > 0, ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      g p ≤ diskBesselExact β u₀ p 0 := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β))
  have hφ_cont : Continuous φ :=
    (Real.contDiff_unitDiskBesselCosMode 0 (Real.sqrt (1 + β))).continuous
  have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L) :=
    isCompact_closedBall 0 L
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Metric.closedBall 0 L :=
    Metric.mem_closedBall_self hL0.le
  obtain ⟨pm, hpm, hmin⟩ := hK.exists_isMinOn ⟨0, h0_mem⟩ hφ_cont.continuousOn
  obtain ⟨pM, hpM, hmax⟩ := hK.exists_isMaxOn ⟨0, h0_mem⟩ hg_cont
  set m : ℝ := φ pm
  have hm_pos : 0 < m := unitDiskBesselCosMode_pos_closedBall hβ hL hpm
  set M : ℝ := max (g pM) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  set A : ℝ := Real.log (1 + M / β) + 1
  have hA_pos : 0 < A := by
    have : 0 ≤ Real.log (1 + M / β) := Real.log_nonneg (by linarith [div_nonneg hM_nn hβ.le])
    linarith
  set u₀ : ℝ := β * (Real.exp (A / m) - 1)
  have hu₀_pos : 0 < u₀ :=
    mul_pos hβ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hA_pos hm_pos)))
  refine ⟨u₀, hu₀_pos, fun p hp ↦ ?_⟩
  have hgp : g p ≤ M := (hmax hp).trans (le_max_left _ _)
  have hm_le : m ≤ φ p := hmin hp
  have hlog_u0 : Real.log (1 + u₀ / β) = A / m := by
    have h1 : 1 + u₀ / β = Real.exp (A / m) := by dsimp [u₀]; field_simp [hβ.ne']; ring
    rw [h1, Real.log_exp]
  have harg_ge : Real.log (1 + M / β) ≤ Real.log (1 + u₀ / β) * Real.exp (-β * 0) * φ p := by
    rw [mul_zero, Real.exp_zero, mul_one, hlog_u0]
    have h1 : A ≤ A / m * φ p := by
      have hdiv : 1 ≤ φ p / m := (one_le_div hm_pos).mpr hm_le
      calc A = A * 1 := (mul_one _).symm
        _ ≤ A * (φ p / m) := mul_le_mul_of_nonneg_left hdiv hA_pos.le
        _ = A / m * φ p := by ring
    linarith
  calc g p ≤ M := hgp
    _ = β * (Real.exp (Real.log (1 + M / β)) - 1) := by
        rw [Real.exp_log (by linarith [div_nonneg hM_nn hβ.le])]; field_simp [hβ.ne']; ring
    _ ≤ diskBesselExact β u₀ p 0 := by
        rw [diskBesselExact_apply]
        exact mul_le_mul_of_nonneg_left
          (sub_le_sub_right (Real.exp_le_exp.mpr harg_ge) 1) hβ.le

private theorem laplacian_nonpos_of_isLocalMax
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hmax : IsLocalMax f x) :
    Laplacian.laplacian f x ≤ 0 := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  exact Finset.sum_nonpos fun i _ ↦ TauCeti.fderiv_fderiv_self_nonpos_of_isLocalMax hf hmax _

/-- Kirchhoff-transformation parabolic comparison principle on the 2D disk `B(0, L)`
(`L < j_{0,1} / √(1 + β)`): any nonnegative classical solution of
`∂_t u = div(D(u) ∇u) + R(u)` (`D(u) = β / (u + β)`, `R(u) = β (1 - u) ln(1 + u / β)`)
vanishing on `∂B(0, L)` and initially bounded above by `diskBesselExact β u₀ · 0` remains bounded
by `diskBesselExact β u₀` throughout `closedBall 0 L × [0, t]`. -/
theorem disk_nonlin_dirichlet_comparison_helper {L β t u₀ : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (ht : 0 ≤ t) (hu₀ : 0 < u₀)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t, 0 ≤ u p s)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p s)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ s ∈ Icc 0 t, u p s = 0)
    (hu_c2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun p ↦ u p s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t))
    (hu_init : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      u p 0 ≤ diskBesselExact β u₀ p 0) :
    ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      u p s ≤ diskBesselExact β u₀ p s := by
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β))
  have hφ_cd : ContDiff ℝ ∞ φ := Real.contDiff_unitDiskBesselCosMode 0 (Real.sqrt (1 + β))
  have hφ_lap : ∀ p, Laplacian.laplacian φ p = -(1 + β) * φ p := fun p ↦ by
    have h := Real.laplacian_unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p
    rw [Real.sq_sqrt (by linarith)] at h
    exact h
  have hu_cb_nonneg : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      ∀ s ∈ Icc 0 t, 0 ≤ u p s := by
    intro p hp s hs
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    rcases eq_or_lt_of_le hp with hpeq | hplt
    · have hfr : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L) := by
        rw [frontier_ball 0 hL0.ne', Metric.mem_sphere, dist_zero_right]; exact hpeq
      rw [hu_bc p hfr s hs]
    · exact hu_nonneg p (by rw [Metric.mem_ball, dist_zero_right]; exact hplt) s hs
  let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun p s ↦ β * Real.log (1 + u p s / β)
  let V : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ :=
    fun p s ↦ β * Real.log (1 + u₀ / β) * Real.exp (-β * s) * φ p
  have hV_pos : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s, 0 < V p s := by
    intro p hp s
    have hlog : 0 < Real.log (1 + u₀ / β) := Real.log_pos (by linarith [div_pos hu₀ hβ])
    exact mul_pos (mul_pos (mul_pos hβ hlog) (Real.exp_pos _))
      (unitDiskBesselCosMode_pos_closedBall hβ hL hp)
  have hv_le_V_iff : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      u p s ≤ diskBesselExact β u₀ p s ↔ v p s ≤ V p s := by
    intro p hp s hs
    have hpos1 : 0 < 1 + u p s / β := by linarith [div_nonneg (hu_cb_nonneg p hp s hs) hβ.le]
    constructor
    · intro hle
      have h1 : 1 + u p s / β ≤ Real.exp (V p s / β) := by
        have hex : V p s / β = Real.log (1 + u₀ / β) * Real.exp (-β * s) * φ p := by
          dsimp [V]; field_simp [hβ.ne']
        rw [hex]
        calc 1 + u p s / β ≤ 1 + diskBesselExact β u₀ p s / β := by
              linarith [div_le_div_of_nonneg_right hle hβ.le]
          _ = Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * s) * φ p) := by
              rw [diskBesselExact_apply]; field_simp [hβ.ne']; ring
      have hlog : Real.log (1 + u p s / β) ≤ V p s / β :=
        (Real.log_le_iff_le_exp hpos1).mpr h1
      dsimp [v]; exact (le_div_iff₀' hβ).mp hlog
    · intro hle
      have hlog : Real.log (1 + u p s / β) ≤ V p s / β := (le_div_iff₀' hβ).mpr hle
      have hexp := Real.exp_le_exp.mpr hlog
      rw [Real.exp_log hpos1] at hexp
      have hex : V p s / β = Real.log (1 + u₀ / β) * Real.exp (-β * s) * φ p := by
        dsimp [V]; field_simp [hβ.ne']
      rw [hex] at hexp
      calc u p s = β * ((1 + u p s / β) - 1) := by field_simp [hβ.ne']; ring
        _ ≤ diskBesselExact β u₀ p s := by
            rw [diskBesselExact_apply]
            exact mul_le_mul_of_nonneg_left (sub_le_sub_right hexp 1) hβ.le
  suffices hv_le : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      ∀ s ∈ Icc 0 t, v p s ≤ V p s by
    intro p hp s hs
    exact (hv_le_V_iff p hp s hs).mpr (hv_le p hp s hs)
  by_contra! hnot
  rcases hnot with ⟨p₁, hp₁, s₁, hs₁, hgt₁⟩
  let d : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ Real.exp (-2 * q.2) * (v q.1 q.2 - V q.1 q.2)
  have hV_cont : Continuous (Function.uncurry V) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_snd))).mul
      (hφ_cd.continuous.comp continuous_fst))
  have hv_cont : ContinuousOn (Function.uncurry v)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t) := by
    refine continuousOn_const.mul
      (ContinuousOn.log (continuousOn_const.add (hu_cont.div_const β)) ?_)
    intro q hq
    have hpos : 0 < 1 + u q.1 q.2 / β := by
      linarith [div_nonneg (hu_cb_nonneg q.1 hq.1 q.2 hq.2) hβ.le]
    exact hpos.ne'
  have hd_cont : ContinuousOn d (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      (hv_cont.sub hV_cont.continuousOn)
  obtain ⟨⟨p₀, s₀⟩, hps₀, hmax_d⟩ :=
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) L).prod isCompact_Icc).exists_isMaxOn
      ⟨(p₁, s₁), ⟨hp₁, hs₁⟩⟩ hd_cont
  have hd_p1_pos : 0 < d (p₁, s₁) := mul_pos (Real.exp_pos _) (sub_pos.mpr hgt₁)
  have hd_pos : 0 < d (p₀, s₀) := lt_of_lt_of_le hd_p1_pos (hmax_d ⟨hp₁, hs₁⟩)
  have hp₀ : p₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L := hps₀.1
  have hs₀ : s₀ ∈ Icc 0 t := hps₀.2
  have hw_pos : 0 < v p₀ s₀ - V p₀ s₀ :=
    pos_of_mul_pos_right hd_pos (Real.exp_pos _).le
  have hs₀_ne : s₀ ≠ 0 := by
    intro hs₀_eq
    have hle0 := (hv_le_V_iff p₀ hp₀ 0 (left_mem_Icc.mpr ht)).mp (hu_init p₀ hp₀)
    rw [hs₀_eq] at hw_pos
    linarith
  have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀.1 hs₀_ne.symm
  have hp₀_ball : p₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L := by
    rw [Metric.mem_closedBall, dist_zero_right] at hp₀
    rcases eq_or_lt_of_le hp₀ with hpeq | hplt
    · exfalso
      have hfr : p₀ ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L) := by
        rw [frontier_ball 0 hL0.ne', Metric.mem_sphere, dist_zero_right]; exact hpeq
      have hu0 : u p₀ s₀ = 0 := hu_bc p₀ hfr s₀ hs₀
      have hv0 : v p₀ s₀ = 0 := by dsimp [v]; rw [hu0]; simp
      have hVp := hV_pos p₀ (by rw [Metric.mem_closedBall, dist_zero_right]; exact hp₀) s₀
      linarith
    · rw [Metric.mem_ball, dist_zero_right]; exact hplt
  have hpde := (satisfiesReactionDiffusionND_iff _ _ _ _ _).mp (hu_pde p₀ hp₀_ball s₀ hs₀)
  have hv_dt : HasDerivAt (fun r ↦ v p₀ r)
      (nonlinDiffusivity β (u p₀ s₀) * deriv (fun r ↦ u p₀ r) s₀) s₀ := by
    have hlog_in : HasDerivAt (fun r ↦ 1 + u p₀ r / β)
        (deriv (fun r ↦ u p₀ r) s₀ / β) s₀ := by
      have h := (hpde.1.hasDerivAt.div_const β).const_add 1
      exact h.congr_deriv (by ring)
    have hpos1 : 0 < 1 + u p₀ s₀ / β := by
      linarith [div_nonneg (hu_nonneg p₀ hp₀_ball s₀ hs₀) hβ.le]
    have hlog := (hlog_in.log hpos1.ne').const_mul β
    refine hlog.congr_deriv ?_
    rw [nonlinDiffusivity_apply]
    field_simp [hβ.ne']; ring
  have hV_dt : HasDerivAt (fun r ↦ V p₀ r) (-β * V p₀ s₀) s₀ := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -β * r) (-β) s₀ := by
      simpa using (hasDerivAt_id s₀).const_mul (-β)
    have h2 := (h1.exp.const_mul (β * Real.log (1 + u₀ / β))).mul_const (φ p₀)
    refine h2.congr_deriv ?_; dsimp [V]; ring
  have hd_dt : HasDerivAt (fun r ↦ d (p₀, r))
      (Real.exp (-2 * s₀) * (nonlinDiffusivity β (u p₀ s₀) * deriv (fun r ↦ u p₀ r) s₀ -
        (-β * V p₀ s₀) - 2 * (v p₀ s₀ - V p₀ s₀))) s₀ := by
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * r)) (-2 * Real.exp (-2 * s₀)) s₀ :=
      (((hasDerivAt_id s₀).const_mul (-2 : ℝ)).exp).congr_deriv (by simp [id]; ring)
    exact (hexp.mul (hv_dt.sub hV_dt)).congr_deriv (by dsimp [d]; ring)
  have hmax_t : IsLocalMaxOn (fun r ↦ d (p₀, r)) (Iic s₀) s₀ :=
    Filter.Eventually.mono (Icc_mem_nhdsLE hs₀_pos) fun r hr ↦
      hmax_d ⟨hp₀, ⟨hr.1, le_trans hr.2 hs₀.2⟩⟩
  have hdt_nonneg : 0 ≤ Real.exp (-2 * s₀) *
      (nonlinDiffusivity β (u p₀ s₀) * deriv (fun r ↦ u p₀ r) s₀ -
        (-β * V p₀ s₀) - 2 * (v p₀ s₀ - V p₀ s₀)) :=
    hmax_t.hasDerivWithinAt_Iic_nonneg hd_dt.hasDerivWithinAt
  have hv_c2_at : ContDiffAt ℝ 2 (fun p ↦ v p s₀) p₀ := by
    have h1 : ContDiffAt ℝ 2 (fun p ↦ 1 + u p s₀ / β) p₀ :=
      contDiffAt_const.add ((hu_c2 s₀ hs₀).contDiffAt.div_const β)
    have hpos1 : 1 + u p₀ s₀ / β ≠ 0 := by
      have : 0 < 1 + u p₀ s₀ / β := by linarith [div_nonneg (hu_nonneg p₀ hp₀_ball s₀ hs₀) hβ.le]
      exact this.ne'
    exact contDiffAt_const.mul (h1.log hpos1)
  have hV_c2_at : ContDiffAt ℝ 2 (fun p ↦ V p s₀) p₀ :=
    contDiffAt_const.mul (hφ_cd.contDiffAt.of_le (by norm_num))
  have hw_c2_at : ContDiffAt ℝ 2 (fun p ↦ v p s₀ - V p s₀) p₀ := hv_c2_at.sub hV_c2_at
  have hd_c2_at : ContDiffAt ℝ 2 (fun p ↦ d (p, s₀)) p₀ := by
    dsimp [d]; exact contDiffAt_const.mul hw_c2_at
  have hd_diff_nhds : ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℝ (fun q ↦ d (q, s₀)) p :=
    (hd_c2_at.eventually (by simp)).mono fun p hp ↦ hp.differentiableAt (by simp)
  have hmax_x : IsLocalMax (fun p ↦ d (p, s₀)) p₀ :=
    Filter.Eventually.mono (Metric.ball_mem_nhds p₀ (by
      rw [Metric.mem_ball, dist_zero_right] at hp₀_ball; exact sub_pos.mpr hp₀_ball))
      fun p hp ↦ by
        have hsub : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L := by
          rw [Metric.mem_closedBall, dist_zero_right]
          have h1 : ‖p - p₀‖ < L - ‖p₀‖ := by rw [dist_eq_norm] at hp; exact hp
          calc ‖p‖ = ‖(p - p₀) + p₀‖ := by simp
            _ ≤ ‖p - p₀‖ + ‖p₀‖ := norm_add_le _ _
            _ ≤ L := by linarith
        exact hmax_d ⟨hsub, hs₀⟩
  have hd_lap_nonpos : Laplacian.laplacian (fun p ↦ d (p, s₀)) p₀ ≤ 0 :=
    laplacian_nonpos_of_isLocalMax hd_diff_nhds hmax_x
  have hv_lap_eq : Laplacian.laplacian (fun p ↦ v p s₀) p₀ =
      divergenceFlux (nonlinDiffusivity β) (fun p ↦ u p s₀) p₀ := by
    have hfderiv_eq : fderiv ℝ (fun p ↦ v p s₀) =ᶠ[𝓝 p₀]
        fun p ↦ nonlinDiffusivity β (u p s₀) • fderiv ℝ (fun q ↦ u q s₀) p := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hp₀_ball] with p hp
      have hpos1 : 0 < 1 + u p s₀ / β := by
        linarith [div_nonneg (hu_nonneg p hp s₀ hs₀) hβ.le]
      have hu_df := ((hu_c2 s₀ hs₀).differentiable (by norm_num) p).hasFDerivAt
      have h1 : HasFDerivAt (fun q ↦ 1 + u q s₀ / β)
          ((1 / β) • fderiv ℝ (fun q ↦ u q s₀) p) p := by
        have h := (hu_df.const_smul (1 / β)).const_add (1 : ℝ)
        have hfun : (fun q ↦ 1 + ((1 / β) • fun r ↦ u r s₀) q) = fun q ↦ 1 + u q s₀ / β := by
          ext q; simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
        rwa [← hfun]
      have hlog := (h1.log hpos1.ne').const_mul β
      rw [hlog.fderiv]
      ext q
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nonlinDiffusivity_apply]
      field_simp [hβ.ne']; ring
    rw [TauCeti.laplacian_eq_traceL, divergenceFlux_def, hfderiv_eq.fderiv_eq]
  have hV_lap_eq : Laplacian.laplacian (fun p ↦ V p s₀) p₀ = -(1 + β) * V p₀ s₀ := by
    have hV_smul : (fun p ↦ V p s₀) =
        (β * Real.log (1 + u₀ / β) * Real.exp (-β * s₀)) • φ := by
      ext p; dsimp [V]
    rw [hV_smul, InnerProductSpace.laplacian_smul _ (hφ_cd.contDiffAt.of_le (by norm_num)),
      hφ_lap p₀, smul_eq_mul]
    dsimp [V]; ring
  have hd_lap_eq : Laplacian.laplacian (fun p ↦ d (p, s₀)) p₀ =
      Real.exp (-2 * s₀) * (Laplacian.laplacian (fun p ↦ v p s₀) p₀ -
        Laplacian.laplacian (fun p ↦ V p s₀) p₀) := by
    have hd_eq : (fun p ↦ d (p, s₀)) =
        Real.exp (-2 * s₀) • fun p ↦ v p s₀ - V p s₀ := by
      ext p; dsimp [d]
    rw [hd_eq, InnerProductSpace.laplacian_smul _ hw_c2_at]
    have hw_sub : Laplacian.laplacian (fun p ↦ v p s₀ - V p s₀) p₀ =
        Laplacian.laplacian (fun p ↦ v p s₀) p₀ - Laplacian.laplacian (fun p ↦ V p s₀) p₀ := by
      have hfderiv_sub : fderiv ℝ (fun p ↦ v p s₀ - V p s₀) =ᶠ[𝓝 p₀]
          fun p ↦ fderiv ℝ (fun q ↦ v q s₀) p - fderiv ℝ (fun q ↦ V q s₀) p := by
        filter_upwards [hv_c2_at.eventually (by simp), hV_c2_at.eventually (by simp)] with
          p hpv hpV
        exact fderiv_sub (hpv.differentiableAt (by simp)) (hpV.differentiableAt (by simp))
      have hfd1 : DifferentiableAt ℝ (fderiv ℝ (fun q ↦ v q s₀)) p₀ :=
        (hv_c2_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fun q ↦ V q s₀)) p₀ :=
        (hV_c2_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
      rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL,
        ← map_sub, hfderiv_sub.fderiv_eq]
      change TauCeti.traceL
          (fderiv ℝ ((fderiv ℝ fun q ↦ v q s₀) - (fderiv ℝ fun q ↦ V q s₀)) p₀) =
        TauCeti.traceL
          (fderiv ℝ (fderiv ℝ fun p ↦ v p s₀) p₀ - fderiv ℝ (fderiv ℝ fun p ↦ V p s₀) p₀)
      rw [fderiv_sub hfd1 hfd2]
    rw [hw_sub, smul_eq_mul]
  rw [hd_lap_eq] at hd_lap_nonpos
  have hdt_ineq : 2 * (v p₀ s₀ - V p₀ s₀) ≤
      nonlinDiffusivity β (u p₀ s₀) * deriv (fun r ↦ u p₀ r) s₀ - (-β * V p₀ s₀) := by
    have h := nonneg_of_mul_nonneg_right hdt_nonneg (Real.exp_pos _)
    linarith
  have hlap_ineq : Laplacian.laplacian (fun p ↦ v p s₀) p₀ -
      Laplacian.laplacian (fun p ↦ V p s₀) p₀ ≤ 0 :=
    nonpos_of_mul_nonpos_right hd_lap_nonpos (Real.exp_pos _)
  have hu_nn0 : 0 ≤ u p₀ s₀ := hu_nonneg p₀ hp₀_ball s₀ hs₀
  have hD_pos : 0 < nonlinDiffusivity β (u p₀ s₀) := nonlinDiffusivity_pos hβ (by linarith)
  have hD_le_one : nonlinDiffusivity β (u p₀ s₀) ≤ 1 := by
    rw [nonlinDiffusivity_apply]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hR_eq : nonlinReaction β (u p₀ s₀) = (1 - u p₀ s₀) * v p₀ s₀ := by
    rw [nonlinReaction_apply]; dsimp [v]; ring
  have hid : nonlinDiffusivity β (u p₀ s₀) * deriv (fun r ↦ u p₀ r) s₀ - (-β * V p₀ s₀) =
      nonlinDiffusivity β (u p₀ s₀) *
        (Laplacian.laplacian (fun p ↦ v p s₀) p₀ - Laplacian.laplacian (fun p ↦ V p s₀) p₀) +
      nonlinDiffusivity β (u p₀ s₀) * (1 - u p₀ s₀) * (v p₀ s₀ - V p₀ s₀) := by
    rw [hpde.2.2.2, ← hv_lap_eq, hR_eq, hV_lap_eq, nonlinDiffusivity_apply]
    have hden : u p₀ s₀ + β ≠ 0 := by linarith
    field_simp [hden]; ring
  have hD_lap_nonpos : nonlinDiffusivity β (u p₀ s₀) *
      (Laplacian.laplacian (fun p ↦ v p s₀) p₀ - Laplacian.laplacian (fun p ↦ V p s₀) p₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hD_pos.le hlap_ineq
  have hcoeff_le : nonlinDiffusivity β (u p₀ s₀) * (1 - u p₀ s₀) ≤ 1 := by
    by_cases h1 : 0 ≤ 1 - u p₀ s₀
    · calc nonlinDiffusivity β (u p₀ s₀) * (1 - u p₀ s₀)
          ≤ 1 * 1 := mul_le_mul hD_le_one (by linarith) h1 zero_le_one
        _ = 1 := one_mul 1
    · have h2 : nonlinDiffusivity β (u p₀ s₀) * (1 - u p₀ s₀) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hD_pos.le (by linarith)
      linarith
  have hterm_le : nonlinDiffusivity β (u p₀ s₀) * (1 - u p₀ s₀) * (v p₀ s₀ - V p₀ s₀) ≤
      1 * (v p₀ s₀ - V p₀ s₀) :=
    mul_le_mul_of_nonneg_right hcoeff_le hw_pos.le
  linarith

private theorem exp_sub_one_le_exp_mul {a y : ℝ} (hy0 : 0 ≤ y) (hya : y ≤ a) :
    Real.exp y - 1 ≤ Real.exp a * y := by
  let k : ℝ → ℝ := fun z ↦ Real.exp z - 1 - Real.exp a * z
  have hk_anti : AntitoneOn k (Icc 0 a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 a)
      (((Real.continuous_exp.sub continuous_const).sub
        (continuous_const.mul continuous_id)).continuousOn)
      (f' := fun z ↦ Real.exp z - Real.exp a) ?_ ?_
    · intro z _
      have hd := ((Real.hasDerivAt_exp z).sub_const 1).sub
        (((hasDerivAt_id z).const_mul (Real.exp a)).congr_deriv (mul_one _))
      exact hd.hasDerivWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact sub_nonpos.mpr (Real.exp_le_exp.mpr hz.2.le)
  have hle := hk_anti (left_mem_Icc.mpr (hy0.trans hya)) ⟨hy0, hya⟩ hy0
  dsimp [k] at hle
  simp only [Real.exp_zero, sub_self, mul_zero] at hle
  linarith

/-- Uniform exponential bound `diskBesselExact β u₀ p t ≤ (β + u₀) ln(1 + u₀/β) exp(-β t)`
on `closedBall 0 L` (`L < j_{0,1} / √(1 + β)`, `t ≥ 0`). -/
theorem diskBesselExact_le_mul_exp {L β u₀ t : ℝ} (hβ : 0 < β)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (hu₀ : 0 < u₀) (ht : 0 ≤ t)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L) :
    diskBesselExact β u₀ p t ≤ (β + u₀) * Real.log (1 + u₀ / β) * Real.exp (-β * t) := by
  have hφ_pos := unitDiskBesselCosMode_pos_closedBall hβ hL hp
  have hφ_le1 : Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p ≤ 1 := by
    rw [unitDiskBesselCosMode_eq_besselJ]
    exact (le_abs_self _).trans (besselJ_zero_abs_le_one _)
  set a : ℝ := Real.log (1 + u₀ / β)
  have ha_pos : 0 < a := Real.log_pos (by linarith [div_pos hu₀ hβ])
  set y : ℝ := a * Real.exp (-β * t) * Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p
  have hy0 : 0 ≤ y := mul_nonneg (mul_nonneg ha_pos.le (Real.exp_pos _).le) hφ_pos.le
  have hexp_le1 : Real.exp (-β * t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) ht)
  have hya : y ≤ a := by
    calc y ≤ a * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left hexp_le1 ha_pos.le)
          hφ_le1 hφ_pos.le (mul_nonneg ha_pos.le zero_le_one)
      _ = a := by ring
  have hsub := exp_sub_one_le_exp_mul hy0 hya
  have hexp_a : β * Real.exp a = β + u₀ := by
    dsimp [a]; rw [Real.exp_log (by linarith [div_pos hu₀ hβ])]; field_simp [hβ.ne']
  rw [diskBesselExact_apply]
  calc β * (Real.exp y - 1) ≤ β * (Real.exp a * y) := mul_le_mul_of_nonneg_left hsub hβ.le
    _ = (β * Real.exp a) * (a * Real.exp (-β * t) *
          Real.unitDiskBesselCosMode 0 (Real.sqrt (1 + β)) p) := by dsimp [y]; ring
    _ ≤ (β + u₀) * (a * Real.exp (-β * t) * 1) := by
        rw [hexp_a]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hφ_le1 (mul_nonneg ha_pos.le (Real.exp_pos _).le))
          (by linarith)
    _ = (β + u₀) * Real.log (1 + u₀ / β) * Real.exp (-β * t) := by ring

private theorem unitDiskBesselCosMode_ball_pos {L : ℝ} (hL : 0 < L)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L) :
    0 < Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) := by
  rw [Metric.mem_ball, dist_zero_right] at hp
  rw [unitDiskBesselCosMode_eq_besselJ]
  have hj_pos : 0 < Real.besselJZero 1 := Real.besselJZero_pos le_rfl
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  · refine Real.besselJ_pos_of_pos_of_lt_first_zero (by norm_num)
      (mul_pos hj_pos (norm_pos_iff.mpr (smul_ne_zero (one_div_ne_zero hL.ne') hp0))) ?_
    rw [Real.besselJOrderZero_zero_one_eq_besselJZero, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    have hlt : 1 / L * ‖p‖ < 1 := by calc
      1 / L * ‖p‖ = ‖p‖ / L := by ring
      _ < 1 := (div_lt_one hL).mpr hp
    exact mul_lt_of_lt_one_right hj_pos hlt

/-- Finite-time Bessel-weighted mass decay at rate `β` for nonnegative classical solutions of the
2D nonlinear-diffusivity PDE `∂_t u = div(D(u) ∇u) + R(u)` on `B(0, L) × [0, t]` when
`L < j_{0,1} / √(1 + β)` and `u(·, 0) ≤ diskBesselExact β u₀ · 0`. -/
theorem disk_nonlin_dirichlet_weighted_decay_of_u0 {L β t u₀ : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (ht : 0 ≤ t) (hu₀ : 0 < u₀)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t, 0 ≤ u p s)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p s)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ s ∈ Icc 0 t, u p s = 0)
    (hu_c2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun p ↦ u p s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t))
    (hu_init : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      u p 0 ≤ diskBesselExact β u₀ p 0) :
    ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
        u p t * Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) ≤
      ((β + u₀) * Real.log (1 + u₀ / β)) * Real.exp (-β * t) *
        ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
          Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) := by
  have hcomp := disk_nonlin_dirichlet_comparison_helper hβ hL0 hL ht hu₀
    hu_nonneg hu_pde hu_bc hu_c2 hu_cont hu_init
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 L
  let ψ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun p ↦ Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p)
  have hψ_cont : Continuous ψ :=
    (Real.contDiff_unitDiskBesselCosMode 0 (Real.besselJZero 1)).continuous.comp
      ((continuous_const (y := (1 / L : ℝ))).smul continuous_id)
  have hut_cont : ContinuousOn (fun p ↦ u p t) (Metric.closedBall 0 L) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hp, right_mem_Icc.mpr ht⟩
  have hi_lhs : IntegrableOn (fun p ↦ u p t * ψ p) Ω :=
    ((hut_cont.mul hψ_cont.continuousOn).integrableOn_compact
      (isCompact_closedBall 0 L)).mono_set Metric.ball_subset_closedBall
  have hi_ψ : IntegrableOn ψ Ω :=
    (hψ_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 L)).mono_set Metric.ball_subset_closedBall
  have hi_rhs : IntegrableOn
      (fun p ↦ ((β + u₀) * Real.log (1 + u₀ / β)) * Real.exp (-β * t) * ψ p) Ω :=
    hi_ψ.const_mul _
  calc ∫ p in Ω, u p t * ψ p
      ≤ ∫ p in Ω, ((β + u₀) * Real.log (1 + u₀ / β)) * Real.exp (-β * t) * ψ p := by
        refine setIntegral_mono_on hi_lhs hi_rhs measurableSet_ball fun p hp ↦ ?_
        have h1 : u p t ≤ (β + u₀) * Real.log (1 + u₀ / β) * Real.exp (-β * t) :=
          (hcomp p (Metric.ball_subset_closedBall hp) t (right_mem_Icc.mpr ht)).trans
            (diskBesselExact_le_mul_exp hβ hL hu₀ ht (Metric.ball_subset_closedBall hp))
        exact mul_le_mul_of_nonneg_right h1 (unitDiskBesselCosMode_ball_pos hL0 hp).le
    _ = ((β + u₀) * Real.log (1 + u₀ / β)) * Real.exp (-β * t) * ∫ p in Ω, ψ p :=
        integral_const_mul _ _

/-- Global nonlinear-diffusivity comparison, Bessel-weighted mass decay, and uniform extinction
on `closedBall 0 L` (`L < j_{0,1} / √(1 + β)`) for nonnegative classical solutions of
`∂_t u = div(D(u) ∇u) + R(u)` (`D(u) = β / (u + β)`, `R(u) = β (1 - u) ln(1 + u / β)`). -/
theorem disk_nonlin_dirichlet_extinction_helper {L β : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β))
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ t ≥ 0, 0 ≤ u p t)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ t ≥ 0,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p t)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ t ≥ 0, u p t = 0)
    (hu_c2 : ∀ t ≥ 0, ContDiff ℝ 2 (fun p ↦ u p t))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Ici 0)) :
    ∃ C ≥ 0,
      (∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ t ≥ 0,
        u p t ≤ C * Real.exp (-β * t)) ∧
      (∀ t ≥ 0, ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
          u p t * Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) ≤
        C * Real.exp (-β * t) * ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
          Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p)) ∧
      (∀ ε > 0, ∃ T ≥ 0, ∀ t ≥ T, ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
        |u p t| < ε) := by
  have hu0_cont : ContinuousOn (fun p ↦ u p 0) (Metric.closedBall 0 L) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun p hp ↦ ⟨hp, le_rfl⟩
  obtain ⟨u₀, hu₀, hinit⟩ := exists_diskBesselExact_initial_ge hβ hL0 hL hu0_cont
  set C : ℝ := (β + u₀) * Real.log (1 + u₀ / β)
  have hC_nn : 0 ≤ C := mul_nonneg (by linarith) (Real.log_pos (by linarith [div_pos hu₀ hβ])).le
  have hpt : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ t ≥ 0,
      u p t ≤ C * Real.exp (-β * t) := by
    intro p hp t ht
    have hcomp := disk_nonlin_dirichlet_comparison_helper hβ hL0 hL ht hu₀
      (fun q hq s hs ↦ hu_nonneg q hq s hs.1)
      (fun q hq s hs ↦ hu_pde q hq s hs.1)
      (fun q hq s hs ↦ hu_bc q hq s hs.1)
      (fun s hs ↦ hu_c2 s hs.1)
      (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
      hinit
    exact (hcomp p hp t (right_mem_Icc.mpr ht)).trans
      (diskBesselExact_le_mul_exp hβ hL hu₀ ht hp)
  have hmass : ∀ t ≥ 0, ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
      u p t * Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) ≤
      C * Real.exp (-β * t) * ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
        Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) := by
    intro t ht
    exact disk_nonlin_dirichlet_weighted_decay_of_u0 hβ hL0 hL ht hu₀
      (fun q hq s hs ↦ hu_nonneg q hq s hs.1)
      (fun q hq s hs ↦ hu_pde q hq s hs.1)
      (fun q hq s hs ↦ hu_bc q hq s hs.1)
      (fun s hs ↦ hu_c2 s hs.1)
      (hu_cont.mono (prod_mono_right Icc_subset_Ici_self))
      hinit
  refine ⟨C, hC_nn, hpt, hmass, fun ε hε ↦ ?_⟩
  have htend : Tendsto (fun t : ℝ ↦ C * Real.exp (-β * t)) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := C)).mul
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hβ) tendsto_id))
    simpa using h
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨T₀, hT₀⟩ := htend ε hε
  refine ⟨max T₀ 0, le_max_right _ _, fun t ht p hp ↦ ?_⟩
  have hbd : |C * Real.exp (-β * t)| < ε := by
    simpa [Real.dist_eq] using hT₀ t ((le_max_left _ _).trans ht)
  have he_lt : C * Real.exp (-β * t) < ε := (le_abs_self _).trans_lt hbd
  have hu_nn : 0 ≤ u p t := by
    rw [Metric.mem_closedBall, dist_zero_right] at hp
    rcases eq_or_lt_of_le hp with hpeq | hplt
    · have hfr : p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L) := by
        rw [frontier_ball 0 hL0.ne', Metric.mem_sphere, dist_zero_right]; exact hpeq
      rw [hu_bc p hfr t (le_trans (le_max_right _ _) ht)]
    · exact hu_nonneg p (by rw [Metric.mem_ball, dist_zero_right]; exact hplt) t
        (le_trans (le_max_right _ _) ht)
  rw [abs_of_nonneg hu_nn]
  exact (hpt p hp t (le_trans (le_max_right _ _) ht)).trans_lt he_lt

/-- Explicit `J₀(√(1 + β) ‖p‖)` comparison helper on `closedBall 0 L × [0, t]`. -/
theorem disk_nonlin_dirichlet_comparison_besselJ {L β t u₀ : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (ht : 0 ≤ t) (hu₀ : 0 < u₀)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t, 0 ≤ u p s)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p s)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ s ∈ Icc 0 t, u p s = 0)
    (hu_c2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun p ↦ u p s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t))
    (hu_init : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      u p 0 ≤ β * (Real.exp (Real.log (1 + u₀ / β) *
        Real.besselJ 0 (Real.sqrt (1 + β) * ‖p‖)) - 1)) :
    ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      u p s ≤ β * (Real.exp (Real.log (1 + u₀ / β) * Real.exp (-β * s) *
        Real.besselJ 0 (Real.sqrt (1 + β) * ‖p‖)) - 1) := by
  have hinit : ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L,
      u p 0 ≤ diskBesselExact β u₀ p 0 := fun p hp ↦ by
    rw [diskBesselExact_apply, unitDiskBesselCosMode_eq_besselJ, mul_zero, Real.exp_zero, mul_one]
    exact hu_init p hp
  have hcomp := disk_nonlin_dirichlet_comparison_helper hβ hL0 hL ht hu₀ hu_nonneg hu_pde
    hu_bc hu_c2 hu_cont hinit
  intro p hp s hs
  simpa [diskBesselExact_apply, unitDiskBesselCosMode_eq_besselJ] using hcomp p hp s hs

/-- Finite-time Bessel-weighted mass decay helper on `B(0, L) × [0, t]`. -/
theorem disk_nonlin_dirichlet_weighted_decay_helper {L β t : ℝ} (hβ : 0 < β) (hL0 : 0 < L)
    (hL : L < Real.besselJZero 1 / Real.sqrt (1 + β)) (ht : 0 ≤ t)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ}
    (hu_nonneg : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t, 0 ≤ u p s)
    (hu_pde : ∀ p ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L, ∀ s ∈ Icc 0 t,
      SatisfiesReactionDiffusionND (nonlinDiffusivity β) (nonlinReaction β) u p s)
    (hu_bc : ∀ p ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L),
      ∀ s ∈ Icc 0 t, u p s = 0)
    (hu_c2 : ∀ s ∈ Icc 0 t, ContDiff ℝ 2 (fun p ↦ u p s))
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) L ×ˢ Icc 0 t)) :
    ∃ C ≥ 0, ∀ s ∈ Icc 0 t,
      ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
          u p s * Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) ≤
        C * Real.exp (-β * s) * ∫ p in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) L,
          Real.unitDiskBesselCosMode 0 (Real.besselJZero 1) ((1 / L) • p) := by
  have hu0_cont : ContinuousOn (fun p ↦ u p 0) (Metric.closedBall 0 L) :=
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn
      fun p hp ↦ ⟨hp, left_mem_Icc.mpr ht⟩
  obtain ⟨u₀, hu₀, hinit⟩ := exists_diskBesselExact_initial_ge hβ hL0 hL hu0_cont
  refine ⟨(β + u₀) * Real.log (1 + u₀ / β), ?_, fun s hs ↦ ?_⟩
  · exact mul_nonneg (by linarith) (Real.log_nonneg (by linarith [div_pos hu₀ hβ]))
  · exact disk_nonlin_dirichlet_weighted_decay_of_u0 hβ hL0 hL hs.1 hu₀
      (fun p hp r hr ↦ hu_nonneg p hp r ⟨hr.1, hr.2.trans hs.2⟩)
      (fun p hp r hr ↦ hu_pde p hp r ⟨hr.1, hr.2.trans hs.2⟩)
      (fun p hp r hr ↦ hu_bc p hp r ⟨hr.1, hr.2.trans hs.2⟩)
      (fun r hr ↦ hu_c2 r ⟨hr.1, hr.2.trans hs.2⟩)
      (hu_cont.mono (prod_mono_right (Icc_subset_Icc le_rfl hs.2))) hinit

end Papers.arxiv_2202_08915

end
