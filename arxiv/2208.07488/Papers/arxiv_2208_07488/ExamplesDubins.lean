/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niles Armstrong, Jory Denny, Jeremy
   LeCrone, "Kinodynamic Control Systems and Discontinuities in Clearance", arXiv:2208.07488v1,
   https://arxiv.org/abs/2208.07488, DOI: https://doi.org/10.1137/22m1516221. Original paper
   Copyright © 2023 Niles Armstrong, Jory Denny, Jeremy LeCrone, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07488.Defs
public import Papers.arxiv_2208_07488.TrajectoryAPI
public import Papers.arxiv_2208_07488.CostCompactness
public import Papers.arxiv_2208_07488.WaveEnvelope
public import Papers.arxiv_2208_07488.EnvelopeGenerators
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Dubins' Car Sharp Corner Example for `arXiv:2208.07488`

Formalizes Example 4.14(b) (`ex`, L1522–1626) of *Kinodynamic Control Systems and
Discontinuities in Clearance* (`arXiv:2208.07488` v1): Dubins' car on `ℝ² × ℝ` covering
`ℝ² × ℝ/2πℤ` (`Real.Angle`) with sharp corner obstacle `(-∞, 0] × (-∞, 0] × ℝ`.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

private noncomputable abbrev E3 := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev p3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ## 1. Dubins' Car System, Corner Obstacle, and Flat-Torus Covering -/

section DubinsSystem

/-- Parameterized vector field for Dubins' car (`eqn:DubinsSystem`). -/
noncomputable def dubinsControl (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 3) := !₂[Real.cos (x 2), Real.sin (x 2), u]

theorem dubinsControl_def (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    dubinsControl x u = !₂[Real.cos (x 2), Real.sin (x 2), u] := (rfl)

@[simp] theorem dubinsControl_apply (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    dubinsControl x u = !₂[Real.cos (x 2), Real.sin (x 2), u] := by rfl

/-- Velocity multifunction for Dubins' car with control bounds `u ∈ [-1, 1]`. -/
noncomputable def dubinsF : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) :=
  paramVelocitySet dubinsControl (Set.Icc (-1) 1)

theorem dubinsF_def : dubinsF = paramVelocitySet dubinsControl (Set.Icc (-1) 1) := (rfl)

@[simp] theorem mem_dubinsF_iff {x v : EuclideanSpace ℝ (Fin 3)} : v ∈ dubinsF x ↔
    v 0 = Real.cos (x 2) ∧ v 1 = Real.sin (x 2) ∧ v 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [dubinsF_def, mem_paramVelocitySet_iff]
  exact ⟨fun ⟨u, hu, h⟩ ↦ by subst h; exact ⟨by simp, by simp, by simpa using hu⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨v 2, h2, by ext i; fin_cases i <;> simp [h0, h1]⟩⟩

/-- Sharp corner obstacle `(-∞, 0] × (-∞, 0] × ℝ` (`eqn:DubinsCorner`). -/
def dubinsObst : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ≤ 0 ∧ p 1 ≤ 0}

theorem dubinsObst_def : dubinsObst = {p : EuclideanSpace ℝ (Fin 3) | p 0 ≤ 0 ∧ p 1 ≤ 0} := (rfl)

@[simp] theorem mem_dubinsObst_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ dubinsObst ↔ p 0 ≤ 0 ∧ p 1 ≤ 0 := Iff.rfl

/-- Free space complementary to `dubinsObst`. -/
def dubinsFree : Set (EuclideanSpace ℝ (Fin 3)) := freeSpace dubinsObst

theorem dubinsFree_def : dubinsFree = freeSpace dubinsObst := (rfl)

@[simp] theorem mem_dubinsFree_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ dubinsFree ↔ 0 < p 0 ∨ 0 < p 1 := by
  rw [dubinsFree_def, mem_freeSpace_iff, mem_dubinsObst_iff, not_and_or, not_le, not_le]

theorem freeSpace_dubinsObst : freeSpace dubinsObst = dubinsFree := (rfl)

/-- `dubinsObst` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem dubinsObst_isClosed : IsClosed dubinsObst :=
  (isClosed_Iic.preimage (p3 0).continuous).inter (isClosed_Iic.preimage (p3 1).continuous)

private lemma abs_coord_le (x y : E3) (i : Fin 3) : |x i - y i| ≤ ‖x - y‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i

private lemma norm_le_sum_abs (x : E3) : ‖x‖ ≤ |x 0| + |x 1| + |x 2| :=
  le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)]
    nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), abs_nonneg (x 2)]

private lemma uIcc_sub {a b c d : ℝ} (hca : c ≤ a) (hab : a ≤ b) (hbd : b ≤ d) :
    Set.uIcc a b ⊆ Set.uIcc c d := by
  rw [uIcc_of_le hab, uIcc_of_le (hca.trans (hab.trans hbd))]; exact Set.Icc_subset_Icc hca hbd

/-- Characterization of `frontier dubinsObst`. -/
theorem mem_frontier_dubinsObst_iff {y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ frontier dubinsObst ↔ y 0 ≤ 0 ∧ y 1 ≤ 0 ∧ (y 0 = 0 ∨ y 1 = 0) := by
  rw [frontier_eq_closure_inter_closure, dubinsObst_isClosed.closure_eq]
  refine ⟨fun ⟨hy_o, hy_c⟩ ↦ ⟨hy_o.1, hy_o.2, by_contra fun hnot ↦ ?_⟩,
    fun ⟨hy0, hy1, hz⟩ ↦ ⟨⟨hy0, hy1⟩, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩⟩
  · rw [not_or] at hnot
    obtain ⟨z, hzU, hzc⟩ := mem_closure_iff_nhds.mp hy_c _
      (((isOpen_Iio.preimage (p3 0).continuous).inter
        (isOpen_Iio.preimage (p3 1).continuous)).mem_nhds
          ⟨lt_of_le_of_ne hy_o.1 hnot.1, lt_of_le_of_ne hy_o.2 hnot.2⟩)
    exact hzc ⟨hzU.1.le, hzU.2.le⟩
  · refine ⟨!₂[y 0 + ε / 3, y 1 + ε / 3, y 2], ?_, ?_⟩
    · simp only [mem_compl_iff, mem_dubinsObst_iff, not_and_or, not_le]
      rcases hz with h0 | h1 <;> [left; right] <;> simp [*, div_pos hε three_pos]
    · have hd : !₂[y 0 + ε / 3, y 1 + ε / 3, y 2] - y = !₂[ε / 3, ε / 3, 0] := by
        ext i; fin_cases i <;> simp
      rw [dist_eq_norm, norm_sub_rev, hd]; have hbd := norm_le_sum_abs !₂[ε / 3, ε / 3, 0]
      simp [abs_of_pos (div_pos hε three_pos)] at hbd; linarith

private lemma dubinsF_norm_le {x v : E3} (hv : v ∈ dubinsF x) : ‖v‖ ≤ 2 :=
  le_of_pow_le_pow_left₀ two_ne_zero zero_le_two <| by
    rw [mem_dubinsF_iff] at hv; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, hv.1, hv.2.1]
    have h2 : (v 2) ^ 2 ≤ 1 := by nlinarith [hv.2.2.1, hv.2.2.2]
    linarith [Real.sin_sq_add_cos_sq (x 2)]

private lemma abs_trig_sub_le {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |f' t| ≤ 1) (a b : ℝ) : |f a - f b| ≤ |a - b| := by
  have h := lipschitzWith_iff_dist_le_mul.mp (lipschitzWith_of_nnNorm_deriv_le (fun t ↦
    (hd t).differentiableAt) fun t ↦ by
      rw [(hd t).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one]
      exact hb t) a b
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h
  exact h

private lemma abs_cos_sub_le (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| :=
  abs_trig_sub_le Real.hasDerivAt_cos (fun t ↦ by simpa using Real.abs_sin_le_one t) a b

private lemma abs_sin_sub_le (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| :=
  abs_trig_sub_le Real.hasDerivAt_sin Real.abs_cos_le_one a b

/-- Standing hypotheses **(SH1)**–**(SH3)** hold for `dubinsF`. -/
theorem dubins_standingHypotheses : StandingHypotheses dubinsF := by
  refine ⟨⟨fun x ↦ ⟨!₂[Real.cos (x 2), Real.sin (x 2), 0], by simp⟩,
    fun x v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_, ?_,
    fun _ ↦ ⟨Set.univ, Filter.univ_mem, 2, fun _ _ _ ↦ dubinsF_norm_le⟩⟩,
    ⟨1, 2, zero_lt_one, two_pos, fun x _ hv ↦ by linarith [dubinsF_norm_le hv, norm_nonneg x]⟩,
    fun _ _ ↦ ⟨2, two_pos, fun x _ y _ v hv ↦ ?_⟩⟩
  · rw [mem_dubinsF_iff] at hv₁ hv₂ ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by rw [hv₁.1, hv₂.1]; linear_combination Real.cos (x 2) * hab,
      by rw [hv₁.2.1, hv₂.2.1]; linear_combination Real.sin (x 2) * hab,
      ⟨by nlinarith [hv₁.2.2.1, hv₂.2.2.1], by nlinarith [hv₁.2.2.2, hv₂.2.2.2]⟩⟩
  · rw [ODE.hasClosedGraphSetValued_iff, show {p : E3 × E3 | p.2 ∈ dubinsF p.1} =
      {p : E3 × E3 | p.2 0 = Real.cos (p.1 2)} ∩ {p : E3 × E3 | p.2 1 = Real.sin (p.1 2)} ∩
      ((fun p : E3 × E3 ↦ p.2 2) ⁻¹' Set.Icc (-1) 1) from by ext ⟨_, _⟩; simp [and_assoc]]
    exact ((isClosed_eq ((p3 0).continuous.comp continuous_snd)
      (Real.continuous_cos.comp ((p3 2).continuous.comp continuous_fst))).inter
      (isClosed_eq ((p3 1).continuous.comp continuous_snd)
        (Real.continuous_sin.comp ((p3 2).continuous.comp continuous_fst)))).inter
      (isClosed_Icc.preimage ((p3 2).continuous.comp continuous_snd))
  · have hv_mem : v ∈ dubinsF x := hv; rw [mem_dubinsF_iff] at hv
    let w : E3 := !₂[Real.cos (y 2), Real.sin (y 2), v 2]
    have hw : w ∈ dubinsF y :=
      mem_dubinsF_iff.mpr ⟨by simp [w], by simp [w], by simpa [w] using hv.2.2⟩
    rcases eq_or_ne x y with rfl | hne
    · exact Set.mem_add.mpr
        ⟨v, hv_mem, 0, ⟨0, Metric.mem_closedBall_self zero_le_one, smul_zero _⟩, add_zero v⟩
    · have hpos : 0 < 2 * ‖x - y‖ := mul_pos two_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have hvw : ‖v - w‖ ≤ 2 * ‖x - y‖ := by
        have h1 := norm_le_sum_abs (v - w); simp only [PiLp.sub_apply] at h1
        have h0c : |v 0 - w 0| ≤ |x 2 - y 2| := by simpa [w, hv.1] using abs_cos_sub_le (x 2) (y 2)
        have h1s : |v 1 - w 1| ≤ |x 2 - y 2| := by
          simpa [w, hv.2.1] using abs_sin_sub_le (x 2) (y 2)
        have h2z : |v 2 - w 2| = 0 := by simp [w]
        linarith [abs_coord_le x y 2]
      refine Set.mem_add.mpr
        ⟨w, hw, v - w, ⟨(2 * ‖x - y‖)⁻¹ • (v - w), ?_, ?_⟩, add_sub_cancel w v⟩
      · rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_le_one₀ hpos]; exact hvw
      · dsimp only; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Canonical flat-torus covering projection `ℝ² × ℝ → ℝ² × ℝ/2πℤ` (`Real.Angle`). -/
noncomputable def dubinsProj (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 2) × Real.Angle := (!₂[x 0, x 1], (x 2 : Real.Angle))

theorem dubinsProj_def (x : EuclideanSpace ℝ (Fin 3)) :
    dubinsProj x = (!₂[x 0, x 1], (x 2 : Real.Angle)) := (rfl)

/-- Continuity of the flat-torus covering projection `dubinsProj`. -/
theorem dubinsProj_continuous : Continuous dubinsProj :=
  ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact (p3 0).continuous; exact (p3 1).continuous])).prodMk
    (Real.Angle.continuous_coe.comp (p3 2).continuous)

/-- `2πℤ` deck-transformation invariance of `dubinsF` and `dubinsObst`. -/
theorem dubins_deck_periodic (x : EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    dubinsF (x + !₂[0, 0, (k : ℝ) * (2 * Real.pi)]) = dubinsF x ∧
      ((x + !₂[0, 0, (k : ℝ) * (2 * Real.pi)]) ∈ dubinsObst ↔ x ∈ dubinsObst) := by
  have h2 : (x + !₂[0, 0, (k : ℝ) * (2 * Real.pi)]) 2 = x 2 + (k : ℝ) * (2 * Real.pi) := by simp
  refine ⟨?_, by simp [mem_dubinsObst_iff]⟩
  ext v; simp only [mem_dubinsF_iff, h2, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- Fiber characterization of the flat-torus covering projection `dubinsProj`. -/
theorem dubinsProj_eq_iff {x y : EuclideanSpace ℝ (Fin 3)} :
    dubinsProj x = dubinsProj y ↔
      x 0 = y 0 ∧ x 1 = y 1 ∧ ∃ k : ℤ, y 2 - x 2 = (k : ℝ) * (2 * Real.pi) := by
  rw [dubinsProj_def, dubinsProj_def, Prod.ext_iff, Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  exact ⟨fun ⟨hxy, k, hk⟩ ↦
    ⟨by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hxy,
      by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hxy,
      -k, by push_cast; linarith⟩,
    fun ⟨h0, h1, k, hk⟩ ↦ ⟨by ext i; fin_cases i <;> simp [h0, h1], -k, by push_cast; linarith⟩⟩

end DubinsSystem

/-! ## 2. Wave-Envelope Discontinuity, Dubins Trajectories, and Affine Transport -/

section Helpers

private lemma exists_two_frontier_waveSet_of_mem_waveEnvelope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {Xobst : Set E} (ψ : E × E → ℝ) {x : E}
    (hx : x ∈ waveEnvelope F Xobst ψ) :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ ρ₁ < ρ₂ ∧
      x ∈ frontier (waveSet F Xobst ψ ρ₁) ∧ x ∈ frontier (waveSet F Xobst ψ ρ₂) := by
  obtain ⟨_, hlt⟩ := mem_waveEnvelope_iff.mp hx
  have hne : clearance F Xobst ψ x ≠ ⊤ := fun htop ↦ by
    rw [rhoMin_of_clearance_eq_top htop, rhoMax_of_clearance_eq_top htop] at hlt
    exact lt_irrefl _ hlt
  rw [rhoMin_def, rhoMax_def, ite_eq_right hne, ite_eq_right hne] at hlt
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  obtain ⟨_, ⟨ρ₁, hρ₁, rfl, hfr₁⟩, ham⟩ := sInf_lt_iff.mp hm1
  obtain ⟨_, ⟨ρ₂, hρ₂, rfl, hfr₂⟩, hmb⟩ := lt_sSup_iff.mp hm2
  exact ⟨ρ₁, ρ₂, hρ₁, (ENNReal.ofReal_lt_ofReal_iff hρ₂).mp (ham.trans hmb), hfr₁, hfr₂⟩

/-- Every state `x ∈ waveEnvelope F Xobst ψ` is a discontinuity of `clearance F Xobst ψ`,
assuming only `IsClosed Xobst` (no velocity convexity or standing hypotheses on `F`/`ψ`). -/
theorem not_continuousAt_clearance_of_mem_waveEnvelope {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {Xobst : Set E} (hX : IsClosed Xobst) (ψ : E × E → ℝ)
    {x : E} (hx : x ∈ waveEnvelope F Xobst ψ) :
    ¬ ContinuousAt (clearance F Xobst ψ) x := by
  intro hcont; obtain ⟨hx_free, _⟩ := mem_waveEnvelope_iff.mp hx
  obtain ⟨ρ₁, ρ₂, hρ₁, hlt, hfr₁, hfr₂⟩ := exists_two_frontier_waveSet_of_mem_waveEnvelope ψ hx
  rw [frontier_eq_closure_inter_closure] at hfr₁ hfr₂
  rcases lt_or_ge (ENNReal.ofReal ρ₁) (clearance F Xobst ψ x) with hgt | hle
  · obtain ⟨_, hz_n, hz_w⟩ := mem_closure_iff_nhds.mp hfr₁.1 _ (hcont.tendsto (Ioi_mem_nhds hgt))
    exact (not_le.mpr (mem_waveSet_iff.mp hz_w).2) hz_n.le
  · have hlt₂ : clearance F Xobst ψ x < ENNReal.ofReal ρ₂ :=
      hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hρ₁.trans hlt)).mpr hlt)
    obtain ⟨_, hz_n, hz_c⟩ := mem_closure_iff_nhds.mp hfr₂.2 _ (Filter.inter_mem
      ((isOpen_freeSpace hX).mem_nhds hx_free) (hcont.tendsto (Iio_mem_nhds hlt₂)))
    exact hz_c (mem_waveSet_iff.mpr hz_n)

private lemma dubins_norm_sub_le {x y : E3} {T a b : ℝ} {π : ℝ → E3}
    (hπ : IsUnconstrainedTraj dubinsF x y T π) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖π b - π a‖ ≤ 2 * (b - a) := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol; have hab_u := uIcc_sub ha hab hb
  rw [show π b - π a = ∫ s in a..b, v s by
    rw [hrep b ⟨ha.trans hab, hb⟩, hrep a ⟨ha, hab.trans hb⟩, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals
        (hv.mono_set (uIcc_sub le_rfl ha (hab.trans hb))) (hv.mono_set hab_u), add_sub_cancel_left]]
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
    (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_ae_restrict hab (hv.mono_set hab_u).norm
        intervalIntegrable_const ((ae_restrict_of_ae_restrict_of_subset
          (Set.Icc_subset_Icc ha hb) hae).mono fun _ hs ↦ dubinsF_norm_le hs))

private lemma dubins_cost_subinterval_ge {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {K : Set E3} {ψMin : ℝ} (hψ_bd : ∀ q ∈ K ×ˢ Metric.closedBall (0 : E3) 2, ψMin ≤ ψ q)
    {x y : E3} {T a b : ℝ} {π : ℝ → E3} (hπ : IsUnconstrainedTraj dubinsF x y T π)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) (hmem : ∀ s ∈ Set.Ioo a b, π s ∈ K) :
    ψMin * (b - a) ≤ trajCost ψ T π := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hint_c := hπ.intervalIntegrable_cost dubins_standingHypotheses hψ.continuous hv hrep hae
  have hha : trajCost ψ a π + ∫ s in a..b, ψ (π s, v s) = trajCost ψ b π := by
    rw [trajCost_eq_integral_vel_of_le ha (hab.trans hb) hv hrep hae,
      trajCost_eq_integral_vel_of_le (ha.trans hab) hb hv hrep hae]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hint_c.mono_set (uIcc_sub le_rfl ha (hab.trans hb))) (hint_c.mono_set (uIcc_sub ha hab hb))
  have hmid := intervalIntegral.integral_mono_ae_restrict hab intervalIntegrable_const
    (hint_c.mono_set (uIcc_sub ha hab hb)) (by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioo_subset_Icc_self.trans (Set.Icc_subset_Icc ha hb)) hae,
        ae_restrict_mem measurableSet_Ioo] with s hs hsI
      exact hψ_bd _ ⟨hmem s hsI,
        by simpa [Metric.mem_closedBall, dist_zero_right] using dubinsF_norm_le hs⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmid
  linarith [trajCost_nonneg (fun p ↦ (hψ.pos p).le) ha π,
    trajCost_mono dubins_standingHypotheses hψ.continuous (fun p ↦ (hψ.pos p).le)
      hπ (ha.trans hab) hb le_rfl]

private lemma dubins_traj_cost_le_of_mem {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {K : Set E3} {ψMax : ℝ} (hψ_bd : ∀ q ∈ K ×ˢ Metric.closedBall (0 : E3) 2, ψ q ≤ ψMax)
    {x y : E3} {T : ℝ} {π : ℝ → E3} (hπ : IsUnconstrainedTraj dubinsF x y T π)
    (hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ K) : trajCost ψ T π ≤ ψMax * T := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol; rw [trajCost_eq_integral_vel hπ.nonneg hv hrep hae]
  have h1 := intervalIntegral.integral_mono_ae_restrict hπ.nonneg
    (hπ.intervalIntegrable_cost dubins_standingHypotheses hψ.continuous hv hrep hae)
    intervalIntegrable_const (by
      filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
      exact hψ_bd _ ⟨hmem s hsI,
        by simpa [Metric.mem_closedBall, dist_zero_right] using dubinsF_norm_le hs⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h1; exact h1

private lemma dubins_mem_ball_of_cost_lt {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ : E3} {r₀ R ψMin : ℝ} (hψMin : 0 < ψMin)
    (hψ_bd : ∀ q ∈ Metric.closedBall y₀ R ×ˢ Metric.closedBall (0 : E3) 2, ψMin ≤ ψ q)
    {x y : E3} {T t₀ : ℝ} {π : ℝ → E3} (hπ : IsUnconstrainedTraj dubinsF x y T π)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hx₀ : π t₀ ∈ Metric.ball y₀ r₀)
    (hcost : trajCost ψ T π < ψMin * ((R - r₀) / 2)) :
    ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball y₀ R := fun t ht ↦ by_contra fun hnot ↦ by
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
  have hxt₀ : ‖π t₀ - y₀‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx₀
  obtain ⟨a, b, ha, hab, hb, hdiff, hmem⟩ :
      ∃ a b, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ R - r₀ ≤ ‖π b - π a‖ ∧
        ∀ s ∈ Set.Ioo a b, π s ∈ Metric.closedBall y₀ R := by
    rcases le_or_gt t₀ t with hle | hlt
    · let S := {s ∈ Set.Icc t₀ t | R ≤ ‖π s - y₀‖}; have hSb : BddBelow S := ⟨t₀, fun _ h ↦ h.1.1⟩
      have hs₀ := (((hπ.continuousOn.mono (Set.Icc_subset_Icc ht₀.1 ht.2)).sub
        continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
          ⟨t, ⟨hle, le_rfl⟩, hnot⟩ hSb
      have hge : R ≤ ‖π (sInf S) - y₀‖ := hs₀.2
      have htri := norm_sub_norm_le (π (sInf S) - y₀) (π t₀ - y₀)
      rw [sub_sub_sub_cancel_right] at htri
      exact ⟨t₀, sInf S, ht₀.1, hs₀.1.1, hs₀.1.2.trans ht.2, by linarith, fun s hs ↦
        Metric.ball_subset_closedBall (lt_of_not_ge fun h ↦
          (csInf_le hSb ⟨⟨hs.1.le, hs.2.le.trans hs₀.1.2⟩, h⟩).not_gt hs.2)⟩
    · let S := {s ∈ Set.Icc t t₀ | R ≤ ‖π s - y₀‖}; have hSb : BddAbove S := ⟨t₀, fun _ h ↦ h.1.2⟩
      have hs₀ := (((hπ.continuousOn.mono (Set.Icc_subset_Icc ht.1 ht₀.2)).sub
        continuousOn_const).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
          ⟨t, ⟨le_rfl, hlt.le⟩, hnot⟩ hSb
      have hge : R ≤ ‖π (sSup S) - y₀‖ := hs₀.2
      have htri := norm_sub_norm_le (π (sSup S) - y₀) (π t₀ - y₀)
      rw [sub_sub_sub_cancel_right, norm_sub_rev (π (sSup S)) (π t₀)] at htri
      exact ⟨sSup S, t₀, ht.1.trans hs₀.1.1, hs₀.1.2, ht₀.2, by linarith, fun s hs ↦
        Metric.ball_subset_closedBall (lt_of_not_ge fun h ↦
          (le_csSup hSb ⟨⟨hs₀.1.1.trans hs.1.le, hs.2.le⟩, h⟩).not_gt hs.1)⟩
  have hnorm_ab := dubins_norm_sub_le hπ ha hab hb
  have hcost_ge := dubins_cost_subinterval_ge hψ hψ_bd hπ ha hab hb hmem
  linarith [mul_le_mul_of_nonneg_left (show (R - r₀) / 2 ≤ b - a by linarith) hψMin.le]

private noncomputable def dubinsAngle (x₀ : E3) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ 2 + ∫ s in (0 : ℝ)..t, u s

private noncomputable def dubinsTraj (x₀ : E3) (u : ℝ → ℝ) (t : ℝ) : E3 :=
  !₂[x₀ 0 + ∫ s in (0 : ℝ)..t, Real.cos (dubinsAngle x₀ u s),
    x₀ 1 + ∫ s in (0 : ℝ)..t, Real.sin (dubinsAngle x₀ u s), dubinsAngle x₀ u t]

private noncomputable def dubinsVel (x₀ : E3) (u : ℝ → ℝ) (t : ℝ) : E3 :=
  !₂[Real.cos (dubinsAngle x₀ u t), Real.sin (dubinsAngle x₀ u t), u t]

private lemma dubinsAngle_const (x₀ : E3) (c t : ℝ) :
    dubinsAngle x₀ (fun _ ↦ c) t = x₀ 2 + t * c := by simp [dubinsAngle]

private lemma dubinsTraj_zero (z : E3) (t : ℝ) :
    dubinsTraj z (fun _ ↦ 0) t = !₂[z 0 + t * Real.cos (z 2), z 1 + t * Real.sin (z 2), z 2] := by
  ext i; fin_cases i <;> simp [dubinsTraj, dubinsAngle]

private lemma ii_smul_const {f : ℝ → ℝ} {a b : ℝ} (hf : IntervalIntegrable f volume a b) (c : E3) :
    IntervalIntegrable (fun t ↦ f t • c) volume a b := ⟨hf.1.smul_const c, hf.2.smul_const c⟩

private lemma dubins_traj_from_u (x₀ : E3) {T : ℝ} (hT : 0 ≤ T) (u : ℝ → ℝ)
    (hu_int : IntervalIntegrable u volume 0 T) (hu_bd : ∀ s, u s ∈ Set.Icc (-1 : ℝ) 1) :
    IsUnconstrainedTraj dubinsF x₀ (dubinsTraj x₀ u T) T (dubinsTraj x₀ u) ∧
      IntervalIntegrable (dubinsVel x₀ u) volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, dubinsTraj x₀ u t =
        dubinsTraj x₀ u 0 + ∫ s in (0 : ℝ)..t, dubinsVel x₀ u s) ∧
      (∀ s, dubinsVel x₀ u s ∈ dubinsF (dubinsTraj x₀ u s)) := by
  have hθ_cont : ContinuousOn (dubinsAngle x₀ u) (Set.uIcc 0 T) := continuousOn_const.add
    (intervalIntegral.continuousOn_primitive_interval (by
      rw [uIcc_of_le hT]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp hu_int))
  have hv_int : IntervalIntegrable (dubinsVel x₀ u) volume 0 T := by
    rw [show dubinsVel x₀ u = fun t ↦ Real.cos (dubinsAngle x₀ u t) • (!₂[1, 0, 0] : E3) +
        Real.sin (dubinsAngle x₀ u t) • (!₂[0, 1, 0] : E3) + u t • (!₂[0, 0, 1] : E3) from by
      ext t i; fin_cases i <;> simp [dubinsVel]]
    exact ((ii_smul_const (Real.continuous_cos.comp_continuousOn hθ_cont).intervalIntegrable _).add
      (ii_smul_const (Real.continuous_sin.comp_continuousOn hθ_cont).intervalIntegrable _)).add
      (ii_smul_const hu_int _)
  have hπ0 : dubinsTraj x₀ u 0 = x₀ := by ext j; fin_cases j <;> simp [dubinsTraj, dubinsAngle]
  have hrep : ∀ t ∈ Set.Icc 0 T, dubinsTraj x₀ u t =
      dubinsTraj x₀ u 0 + ∫ s in (0 : ℝ)..t, dubinsVel x₀ u s := fun t ht ↦ by
    ext i
    have hpi : (∫ s in (0 : ℝ)..t, dubinsVel x₀ u s).ofLp i =
        ∫ s in (0 : ℝ)..t, (dubinsVel x₀ u s).ofLp i := by
      simpa [p3, PiLp.proj_apply] using
        ((p3 i).intervalIntegral_comp_comm (hv_int.mono_set (uIcc_sub le_rfl ht.1 ht.2))).symm
    rw [PiLp.add_apply, hpi]; fin_cases i <;> simp [dubinsTraj, dubinsAngle, dubinsVel]
  have hvF : ∀ s, dubinsVel x₀ u s ∈ dubinsF (dubinsTraj x₀ u s) := fun s ↦
    mem_dubinsF_iff.mpr ⟨by simp [dubinsVel, dubinsTraj], by simp [dubinsVel, dubinsTraj],
      by simpa [dubinsVel] using hu_bd s⟩
  exact ⟨IsUnconstrainedTraj.mk hT hπ0 rfl ⟨dubinsVel x₀ u, hv_int, hrep, Eventually.of_forall hvF⟩,
    hv_int, hrep, hvF⟩

private lemma dubins_first_hit_admissible {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {x y : E3} (hx_free : x ∈ dubinsFree) {T : ℝ} {π : ℝ → E3}
    (hπ : IsUnconstrainedTraj dubinsF x y T π) (hhit : y ∈ dubinsObst) :
    ∃ τ ∈ Set.Ioc 0 T, π τ ∈ dubinsObst ∧ IsAdmissibleTraj dubinsF dubinsObst x (π τ) τ π ∧
      trajCost ψ τ π ≤ trajCost ψ T π := by
  let S_hit := {t ∈ Set.Icc 0 T | π t ∈ dubinsObst}
  have hS_bdd : BddBelow S_hit := ⟨0, fun _ h ↦ h.1.1⟩
  have hT_hit : sInf S_hit ∈ S_hit := (hπ.continuousOn.preimage_isClosed_of_isClosed
    isClosed_Icc dubinsObst_isClosed).csInf_mem
      ⟨T, ⟨hπ.nonneg, le_rfl⟩, show π T ∈ dubinsObst from hπ.end_eq ▸ hhit⟩ hS_bdd
  have hT_pos : 0 < sInf S_hit := lt_of_le_of_ne hT_hit.1.1 fun h0 ↦
    (mem_freeSpace_iff.mp hx_free) (by simpa [← h0, hπ.start_eq] using hT_hit.2)
  refine ⟨sInf S_hit, ⟨hT_pos, hT_hit.1.2⟩, hT_hit.2,
    IsAdmissibleTraj.mk (hπ.mono_right hT_pos.le hT_hit.1.2) fun t ht ↦ ?_,
    trajCost_mono dubins_standingHypotheses hψ.continuous (fun p ↦ (hψ.pos p).le)
      hπ hT_pos.le hT_hit.1.2 le_rfl⟩
  have hfree : ∀ u ∈ Set.Ico 0 (sInf S_hit), π u ∈ freeSpace dubinsObst := fun u hu ↦
    mem_freeSpace_iff.mpr fun h_ob ↦
      not_lt.mpr (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hT_hit.1.2⟩, h_ob⟩) hu.2
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact mem_closure_of_tendsto ((hπ.continuousOn (sInf S_hit) hT_hit.1).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun _ hs ↦
        ⟨hs.1.le, hs.2.le.trans hT_hit.1.2⟩)))
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hfree s ⟨hs.1.le, hs.2⟩)
  · exact subset_closure (hfree t ⟨ht.1, hlt⟩)

private lemma dubins_integral_pos_of_pos {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : ContinuousOn f (Set.Icc 0 T)) (hf_pos : ∀ s ∈ Set.Icc 0 T, 0 < f s) :
    0 < ∫ s in (0 : ℝ)..T, f s :=
  intervalIntegral.integral_pos hT hf_cont (fun s hs ↦ (hf_pos s (Set.Ioc_subset_Icc_self hs)).le)
    ⟨0, ⟨le_rfl, hT.le⟩, hf_pos 0 ⟨le_rfl, hT.le⟩⟩

private noncomputable def affineHomeo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E ≃ₗᵢ[ℝ] E) (c : E) : E ≃ₜ E where
  toFun x := L x + c
  invFun y := L.symm (y - c)
  left_inv x := by simp
  right_inv y := by simp
  continuous_toFun := L.continuous.add continuous_const
  continuous_invFun := L.symm.continuous.comp (continuous_id.sub continuous_const)

private lemma affine_transport_costDist_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → Set E} {Xobst : Set E} {ψ : E × E → ℝ}
    (L : E ≃ₗᵢ[ℝ] E) (c : E) (hF_eq : ∀ x v, v ∈ F x ↔ L v ∈ F (L x + c))
    (hX_eq : ∀ x, x ∈ Xobst ↔ L x + c ∈ Xobst) (x y : E) :
    costDist F Xobst (fun q : E × E ↦ ψ (L.symm (q.1 - c), L.symm q.2)) (L x + c) (L y + c) ≤
      costDist F Xobst ψ x y := by
  let Φh := affineHomeo L c; let ψ' : E × E → ℝ := fun q ↦ ψ (L.symm (q.1 - c), L.symm q.2)
  have himg : Φh '' freeSpace Xobst = freeSpace Xobst := by
    ext z; refine ⟨fun ⟨w, hw, heq⟩ ↦ ?_, fun hz ↦ ⟨Φh.symm z, ?_, Φh.apply_symm_apply z⟩⟩
    · rw [← heq]; change L w + c ∈ freeSpace Xobst
      rw [mem_freeSpace_iff, ← hX_eq w]; exact mem_freeSpace_iff.mp hw
    · change L.symm (z - c) ∈ freeSpace Xobst; rw [mem_freeSpace_iff, hX_eq]
      simpa [freeSpace_def, Φh, affineHomeo] using hz
  rw [costDist_def F Xobst ψ x y]; refine le_sInf ?_; rintro _ ⟨T, π, hπ, rfl⟩
  have hcost_eq : trajCost ψ' T (fun t ↦ Φh (π t)) = trajCost ψ T π := by
    rw [trajCost_def, trajCost_def]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have hderiv : deriv (fun s ↦ Φh (π s)) t = L (deriv π t) := by
      by_cases hd : DifferentiableAt ℝ π t
      · exact ((L.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).add_const c).deriv
      · have hnd : ¬ DifferentiableAt ℝ (fun s ↦ Φh (π s)) t := fun h ↦ hd <| by
          have h1 : (fun s ↦ L.symm (Φh (π s) - c)) = π := funext fun s ↦ Φh.left_inv (π s)
          rw [← h1]; exact L.symm.differentiableAt.comp t (h.sub_const c)
        rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd, map_zero]
    rw [hderiv]; simp [ψ', Φh, affineHomeo]
  obtain ⟨v, hv, hrep, hae⟩ := hπ.unconstrained.sol
  have hvL : IntervalIntegrable (fun t ↦ L (v t)) volume 0 T :=
    ⟨(L : E →L[ℝ] E).integrable_comp hv.1, (L : E →L[ℝ] E).integrable_comp hv.2⟩
  have hadm : IsAdmissibleTraj F Xobst (Φh x) (Φh y) T (fun t ↦ Φh (π t)) :=
    IsAdmissibleTraj.mk (IsUnconstrainedTraj.mk hπ.unconstrained.nonneg
      (by simp [hπ.unconstrained.start_eq]) (by simp [hπ.unconstrained.end_eq])
      ⟨fun t ↦ L (v t), hvL, fun t ht ↦ by
        have h1 := congrArg (fun z : E ↦ (L : E →L[ℝ] E) z + c) (hrep t ht)
        rw [map_add, ← (L : E →L[ℝ] E).intervalIntegral_comp_comm
          (hv.mono_set (uIcc_sub le_rfl ht.1 ht.2))] at h1
        simpa [Φh, affineHomeo, add_assoc, add_comm c, add_left_comm] using h1,
      hae.mono fun t ht ↦ (hF_eq _ _).mp ht⟩) fun t ht ↦ by
        have hz := hπ.mem_closure t ht; rw [← himg, ← Φh.image_closure]
        exact Set.mem_image_of_mem Φh hz
  rw [← hcost_eq]; exact costDist_le_of_isAdmissibleTraj hadm

private lemma isEnvelopeGenerator_affine_transport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → Set E} {Xobst : Set E} {ψ : E × E → ℝ}
    (L : E ≃ₗᵢ[ℝ] E) (c : E) (hF_eq : ∀ x v, v ∈ F x ↔ L v ∈ F (L x + c))
    (hX_eq : ∀ x, x ∈ Xobst ↔ L x + c ∈ Xobst) {y₀ : E}
    (hgen : IsEnvelopeGenerator F Xobst
      (fun q : E × E ↦ ψ (L.symm (q.1 - c), L.symm q.2)) (L y₀ + c)) :
    IsEnvelopeGenerator F Xobst ψ y₀ := by
  let Φ := affineHomeo L c; let ψ' : E × E → ℝ := fun q ↦ ψ (L.symm (q.1 - c), L.symm q.2)
  have hcostDist_eq : ∀ x y, costDist F Xobst ψ' (Φ x) (Φ y) = costDist F Xobst ψ x y :=
    fun x y ↦ le_antisymm (affine_transport_costDist_le L c hF_eq hX_eq x y) (by
      have hle := affine_transport_costDist_le (ψ := ψ') L.symm (-L.symm c)
        (fun a v ↦ by simpa [sub_eq_add_neg, map_add, map_neg] using
          (hF_eq (L.symm (a - c)) (L.symm v)).symm)
        (fun a ↦ by simpa [sub_eq_add_neg, map_add, map_neg] using
          (hX_eq (L.symm (a - c))).symm) (Φ x) (Φ y)
      have heq : (fun q : E × E ↦ ψ' (L.symm.symm (q.1 - -L.symm c), L.symm.symm q.2)) = ψ := by
        ext ⟨a, b⟩; simp [ψ', sub_eq_add_neg, map_add, map_neg]
      rw [heq] at hle; simpa [Φ, affineHomeo, sub_eq_add_neg, map_add, map_neg] using hle)
  have hclr_eq : ∀ x, clearance F Xobst ψ' (Φ x) = clearance F Xobst ψ x := fun x ↦ by
    rw [clearance_def, clearance_def]; refine le_antisymm
      (le_iInf fun ⟨y, hy⟩ ↦ (iInf_le (fun z : Xobst ↦ costDist F Xobst ψ' (Φ x) z)
        ⟨Φ y, (hX_eq y).mp hy⟩).trans (hcostDist_eq x y).le) (le_iInf fun ⟨w, hw⟩ ↦ by
      have h1 := iInf_le (fun z : Xobst ↦ costDist F Xobst ψ x z)
        ⟨Φ.symm w, (hX_eq (Φ.symm w)).mpr (by simp [Φ, affineHomeo, hw])⟩
      rwa [← hcostDist_eq x (Φ.symm w), Φ.apply_symm_apply] at h1)
  have hfree_eq : ∀ x, x ∈ freeSpace Xobst ↔ Φ x ∈ freeSpace Xobst := fun x ↦ by
    simp [Φ, affineHomeo, mem_freeSpace_iff, hX_eq x]
  have hwave_fr : ∀ ρ x, x ∈ frontier (waveSet F Xobst ψ ρ) ↔
      Φ x ∈ frontier (waveSet F Xobst ψ' ρ) := fun ρ x ↦ by
    have hpre : Φ ⁻¹' waveSet F Xobst ψ' ρ = waveSet F Xobst ψ ρ := by
      ext z; simp [mem_waveSet_iff, hfree_eq z, hclr_eq z]
    rw [← hpre, ← Φ.preimage_frontier]; rfl
  have hrhoMin_eq : ∀ x, rhoMin F Xobst ψ' (Φ x) = rhoMin F Xobst ψ x := fun x ↦ by
    simp only [rhoMin_def, hclr_eq, hwave_fr]
  have hrhoMax_eq : ∀ x, rhoMax F Xobst ψ' (Φ x) = rhoMax F Xobst ψ x := fun x ↦ by
    simp only [rhoMax_def, hclr_eq, hwave_fr]
  obtain ⟨hy_fr, x_seq, hx_env, hx_lim, hrho_lim⟩ := isEnvelopeGenerator_iff.mp hgen
  refine isEnvelopeGenerator_iff.mpr ⟨?_, fun n ↦ Φ.symm (x_seq n), fun n ↦ ?_, ?_, ?_⟩
  · have hX_pre : Φ ⁻¹' Xobst = Xobst := by ext z; exact (hX_eq z).symm
    rw [← hX_pre, ← Φ.preimage_frontier]; exact hy_fr
  · obtain ⟨hxf, hxlt⟩ := mem_waveEnvelope_iff.mp (hx_env n)
    refine mem_waveEnvelope_iff.mpr ⟨(hfree_eq _).mpr (by simpa using hxf), ?_⟩
    rwa [← hrhoMin_eq, ← hrhoMax_eq, Φ.apply_symm_apply]
  · change Tendsto x_seq atTop (𝓝 (Φ y₀)) at hx_lim
    simpa [Function.comp_def, Φ.left_inv y₀] using (Φ.symm.continuous.continuousAt.tendsto.comp
      hx_lim)
  · exact hrho_lim.congr fun n ↦ by rw [← hrhoMin_eq (Φ.symm (x_seq n)), Φ.apply_symm_apply]

end Helpers

/-! ## 3. Non-Generator Regions: Quadrants I and III -/

section NonGeneratorQuadrants

private lemma dubins_disp01_eq {x y : E3} {T : ℝ} {π : ℝ → E3} (hT : 0 < T)
    (hπ : IsUnconstrainedTraj dubinsF x y T π) :
    y 0 - x 0 = ∫ s in (0 : ℝ)..T, Real.cos (π s 2) ∧
      y 1 - x 1 = ∫ s in (0 : ℝ)..T, Real.sin (π s 2) := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol; rw [ae_restrict_iff' measurableSet_Icc] at hae
  have hp : ∀ i : Fin 3, y i - x i = ∫ s in (0 : ℝ)..T, v s i := fun i ↦ by
    have h1 := congrArg (p3 i) (hrep T ⟨hT.le, le_rfl⟩)
    rw [hπ.start_eq, hπ.end_eq, map_add, ← (p3 i).intervalIntegral_comp_comm hv] at h1
    simp only [p3, PiLp.proj_apply] at h1; linarith
  exact ⟨(hp 0).trans (intervalIntegral.integral_congr_ae <| hae.mono fun s hs hm ↦ by
      rw [uIoc_of_le hT.le] at hm; exact (mem_dubinsF_iff.mp (hs ⟨hm.1.le, hm.2⟩)).1),
    (hp 1).trans (intervalIntegral.integral_congr_ae <| hae.mono fun s hs hm ↦ by
      rw [uIoc_of_le hT.le] at hm; exact (mem_dubinsF_iff.mp (hs ⟨hm.1.le, hm.2⟩)).2.1)⟩

private lemma dubins_reverseReach_ball_prop {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ y : E3} {r₀ R ψMin : ℝ} (hr : r₀ < R) (hψMin : 0 < ψMin) (hy : y ∈ Metric.ball y₀ r₀)
    (hy_fr : y ∈ frontier dubinsObst)
    (hpMin : ∀ q ∈ Metric.closedBall y₀ R ×ˢ Metric.closedBall (0 : E3) 2, ψMin ≤ ψ q)
    (hsin : ∀ z ∈ Metric.ball y₀ R, 0 < Real.sin (z 2)) {x : E3}
    (hx : x ∈ reverseReach dubinsF dubinsObst ψ y (ψMin * ((R - r₀) / 3)) ∩ dubinsFree) :
    ∃ T > (0 : ℝ), ∃ π : ℝ → E3, IsAdmissibleTraj dubinsF dubinsObst x y T π ∧
      (∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball y₀ R) ∧ x 1 < y 1 := by
  obtain ⟨T, π, hπ, hcost_lt⟩ :=
    exists_isAdmissibleTraj_of_costDist_lt (mem_reverseReach_iff.mp hx.1)
  have hcost_real : trajCost ψ T π < ψMin * ((R - r₀) / 2) :=
    ((ENNReal.ofReal_lt_ofReal_iff (mul_pos hψMin (by linarith))).mp hcost_lt).trans
      (mul_lt_mul_of_pos_left (by linarith) hψMin)
  have hball := dubins_mem_ball_of_cost_lt hψ hψMin hpMin hπ.unconstrained
    ⟨hπ.unconstrained.nonneg, le_rfl⟩ (by simpa [hπ.unconstrained.end_eq] using hy) hcost_real
  have hT_pos : 0 < T := hπ.unconstrained.nonneg.lt_of_ne' fun h0 ↦ (mem_freeSpace_iff.mp hx.2)
    ((by rw [← hπ.unconstrained.start_eq, ← hπ.unconstrained.end_eq, h0] : x = y) ▸
      dubinsObst_isClosed.frontier_subset hy_fr)
  have hsin_pos : 0 < ∫ s in (0 : ℝ)..T, Real.sin (π s 2) := dubins_integral_pos_of_pos hT_pos
    ((Real.continuous_sin.comp (p3 2).continuous).comp_continuousOn hπ.continuousOn)
    fun s hs ↦ hsin (π s) (hball s hs)
  exact ⟨T, hT_pos, π, hπ, hball, by linarith [(dubins_disp01_eq hT_pos hπ.unconstrained).2]⟩

private lemma mem_shelfSet_of_y1_eq_zero {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ) {y : E3}
    (hy0 : y 0 < 0) (hy1 : y 1 = 0) (hy2 : y 2 ∈ Set.Ioo 0 Real.pi) :
    y ∈ shelfSet dubinsF dubinsObst ψ := by
  have hy_fr : y ∈ frontier dubinsObst :=
    mem_frontier_dubinsObst_iff.mpr ⟨hy0.le, hy1.le, Or.inr hy1⟩
  let r := min (-y 0 / 2) (min (y 2 / 2) ((Real.pi - y 2) / 2))
  have hr : 0 < r := lt_min (by linarith) (lt_min (half_pos hy2.1) (by linarith [hy2.2]))
  obtain ⟨pMin, _, hpMin⟩ :=
    ((isCompact_closedBall y r).prod (isCompact_closedBall (0 : E3) 2)).exists_isMinOn
      ⟨(y, 0), Metric.mem_closedBall_self hr.le, Metric.mem_closedBall_self zero_le_two⟩
      hψ.continuous.continuousOn
  refine mem_shelfSet_iff.mpr ⟨hy_fr, ψ pMin * ((r - r / 2) / 3),
    mul_pos (hψ.pos pMin) (by linarith), Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  obtain ⟨T, _, π, hπ, hball, hx1_lt⟩ := dubins_reverseReach_ball_prop hψ (half_lt_self hr)
    (hψ.pos pMin) (Metric.mem_ball_self (half_pos hr)) hy_fr (fun _ hq ↦ hpMin hq) (fun z hz ↦ by
      have hz' : ‖z - y‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      have h2 := abs_lt.mp ((abs_coord_le z y 2).trans_lt hz')
      have hlo : r ≤ y 2 / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hhi : r ≤ (Real.pi - y 2) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)) hx
  have hxb : ‖x - y‖ < r := by
    simpa [hπ.unconstrained.start_eq, Metric.mem_ball, dist_eq_norm] using
      hball 0 ⟨le_rfl, hπ.unconstrained.nonneg⟩
  have hx0_neg : x 0 < 0 := by
    linarith [(abs_lt.mp ((abs_coord_le x y 0).trans_lt (hxb.trans_le (min_le_left _ _)))).2]
  exact (mem_freeSpace_iff.mp hx.2) (mem_dubinsObst_iff.mpr ⟨hx0_neg.le, by linarith⟩)

/-- **Quadrant I (`θ ∈ (0, π/2)`)**: `y₀ = (0, 0, θ)` is never an envelope generator for any
continuous positive running cost `HasPosRunningCost ψ` (`Ex 4.14(b)`, L1548–1555). -/
theorem dubins_not_isEnvelopeGenerator_of_Ioo_pos
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : HasPosRunningCost ψ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ¬ IsEnvelopeGenerator dubinsF dubinsObst ψ (!₂[0, 0, θ]) := by
  let y₀ : E3 := !₂[0, 0, θ]; let r := min (θ / 3) ((Real.pi / 2 - θ) / 3)
  have hr : 0 < r := lt_min (by linarith [hθ.1]) (by linarith [hθ.2])
  obtain ⟨pMin, _, hpMin⟩ := ((isCompact_closedBall y₀ (2 * r)).prod
    (isCompact_closedBall (0 : E3) 2)).exists_isMinOn
    ⟨(y₀, 0), Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self zero_le_two⟩
    hψ.continuous.continuousOn
  have hIoo : ∀ z ∈ Metric.ball y₀ (2 * r), z 2 ∈ Set.Ioo 0 (Real.pi / 2) := fun z hz ↦ by
    have h2 := abs_lt.mp
      ((abs_coord_le z y₀ 2).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
    have hlo : 2 * r ≤ (2 / 3 : ℝ) * θ := by linarith [min_le_left (θ / 3) ((Real.pi / 2 - θ) / 3)]
    have hhi : 2 * r ≤ (2 / 3 : ℝ) * (Real.pi / 2 - θ) := by
      linarith [min_le_right (θ / 3) ((Real.pi / 2 - θ) / 3)]
    have hy02 : y₀ 2 = θ := by simp [y₀]
    exact ⟨by linarith, by linarith⟩
  refine not_isEnvelopeGenerator_of_shelf_nhd dubins_standingHypotheses dubinsObst_isClosed hψ
    ⟨r, hr, ψ pMin * ((2 * r - r) / 3), mul_pos (hψ.pos pMin) (by linarith),
      fun y ⟨hy_ball, hy_fr⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
  obtain ⟨T, hT_pos, π, hπ, hball, hx1_lt⟩ := dubins_reverseReach_ball_prop hψ
    (by linarith : r < 2 * r) (hψ.pos pMin) hy_ball hy_fr (fun _ hq ↦ hpMin hq)
    (fun z hz ↦
      Real.sin_pos_of_pos_of_lt_pi (hIoo z hz).1 (by linarith [Real.pi_pos, (hIoo z hz).2])) hx
  have hcos_pos : 0 < ∫ s in (0 : ℝ)..T, Real.cos (π s 2) := dubins_integral_pos_of_pos hT_pos
    ((Real.continuous_cos.comp (p3 2).continuous).comp_continuousOn hπ.continuousOn) fun s hs ↦
      Real.cos_pos_of_mem_Ioo
        ⟨by linarith [Real.pi_pos, (hIoo (π s) (hball s hs)).1], (hIoo (π s) (hball s hs)).2⟩
  have hy_obst := mem_frontier_dubinsObst_iff.mp hy_fr
  exact (mem_freeSpace_iff.mp hx.2) (mem_dubinsObst_iff.mpr
    ⟨by linarith [(dubins_disp01_eq hT_pos hπ.unconstrained).1, hy_obst.1],
      by linarith [hy_obst.2.1]⟩)

private lemma dubins_Ioo_neg_clr_lt {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {pMax : E3 × E3} {z₀ : E3} {R c_vel ψMin ψMax δ : ℝ}
    (hy0 : z₀ 0 = 0 ∧ z₀ 1 = 0) (hR : 0 < R) (hc_vel : 0 < c_vel) (hψMin : 0 < ψMin)
    (hψMax : 0 < ψMax)
    (hpMax : IsMaxOn ψ (Metric.closedBall z₀ (4 * R) ×ˢ Metric.closedBall 0 2) pMax)
    (hψMax_eq : ψMax = ψ pMax) (hδ : 0 < δ) (hδR : δ ≤ R / 4)
    (hδ_le : δ ≤ c_vel * min (R / 4) (ψMin * R / (4 * ψMax)))
    (hvel : ∀ z ∈ Metric.closedBall z₀ (4 * R),
      Real.cos (z 2) ≤ -c_vel ∧ Real.sin (z 2) ≤ -c_vel)
    {z : E3} (hz : z ∈ Metric.ball z₀ δ ∩ dubinsFree) :
    clearance dubinsF dubinsObst ψ z < ENNReal.ofReal (ψMin * (R / 2)) := by
  let K := Metric.closedBall z₀ (4 * R)
  let T₀ := δ / c_vel; have hT₀_pos : 0 < T₀ := div_pos hδ hc_vel
  have hδ_le' : δ ≤ c_vel * (ψMin * R / (4 * ψMax)) :=
    hδ_le.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hc_vel.le)
  have hT₀_ψ : T₀ * ψMax ≤ ψMin * R / 4 :=
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ_le' hc_vel.le) hψMax.le).trans_eq
      (by field_simp [hc_vel.ne', hψMax.ne'])
  obtain ⟨hπ_sol, _, _, _⟩ := dubins_traj_from_u z hT₀_pos.le (fun _ ↦ 0)
    intervalIntegrable_const (fun _ ↦ by norm_num)
  let π := dubinsTraj z (fun _ ↦ 0)
  have hvel_z := hvel z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz.1))
  have hπT_obst : π T₀ ∈ dubinsObst := by
    have hzb : ‖z - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hz.1
    have hz0 := (abs_lt.mp ((abs_coord_le z z₀ 0).trans_lt hzb)).2
    have hz1 := (abs_lt.mp ((abs_coord_le z z₀ 1).trans_lt hzb)).2
    have hTc : T₀ * c_vel = δ := div_mul_cancel₀ δ hc_vel.ne'
    dsimp only [π]; rw [dubinsTraj_zero, mem_dubinsObst_iff]
    exact ⟨by simp only [Matrix.cons_val_zero]; nlinarith [hvel_z.1, hT₀_pos, hy0.1],
      by
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        nlinarith [hvel_z.2, hT₀_pos, hy0.2]⟩
  obtain ⟨τ, _, hτ_obst, hπ_adm, hcost_hit⟩ := dubins_first_hit_admissible hψ hz.2 hπ_sol hπT_obst
  have hπ_K : ∀ s ∈ Set.Icc 0 T₀, π s ∈ K := fun s hs ↦ by
    have hnz : ‖π s - z‖ ≤ 2 * s := by
      simpa [hπ_sol.start_eq, sub_zero] using dubins_norm_sub_le hπ_sol le_rfl hs.1 hs.2
    have hT₀_R : T₀ ≤ R / 4 := (div_le_iff₀ hc_vel).mpr <| hδ_le.trans (by
      rw [mul_comm (R / 4) c_vel]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc_vel.le)
    have hzy : ‖z - z₀‖ ≤ R / 4 := (Metric.mem_ball.mp hz.1).le.trans hδR
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ z _).trans (by nlinarith [hs.2])
  have hcost_T₀ := dubins_traj_cost_le_of_mem hψ (fun q hq ↦ hψMax_eq ▸ hpMax hq) hπ_sol hπ_K
  exact (clearance_def dubinsF dubinsObst ψ z ▸ iInf_le (fun w : dubinsObst ↦
    costDist dubinsF dubinsObst ψ z w) ⟨π τ, hτ_obst⟩).trans_lt
    ((costDist_le_of_isAdmissibleTraj hπ_adm).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith [hR, hψMin])))

private lemma dubins_Ioo_neg_usc_step {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {z₀ : E3} {R c_vel ψMin ψMax δ : ℝ} (hR : 0 < R) (hc_vel : 0 < c_vel) (hψMin : 0 < ψMin)
    (hψMax : 0 < ψMax)
    (hpMin : ∀ q ∈ Metric.closedBall z₀ (4 * R) ×ˢ Metric.closedBall (0 : E3) 2, ψMin ≤ ψ q)
    (hpMax : ∀ q ∈ Metric.closedBall z₀ (4 * R) ×ˢ Metric.closedBall (0 : E3) 2, ψ q ≤ ψMax)
    (hδ : 0 < δ) (hδR : δ ≤ R / 4)
    (hvel : ∀ z ∈ Metric.closedBall z₀ (4 * R),
      Real.cos (z 2) ≤ -c_vel ∧ Real.sin (z 2) ≤ -c_vel)
    (hclr_lt : ∀ z ∈ Metric.ball z₀ δ ∩ dubinsFree,
      clearance dubinsF dubinsObst ψ z < ENNReal.ofReal (ψMin * (R / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ {a b : E3}, a ∈ Metric.ball z₀ δ ∩ dubinsFree →
      b ∈ Metric.ball z₀ δ ∩ dubinsFree → dist a b < η →
      clearance dubinsF dubinsObst ψ b ≤ clearance dubinsF dubinsObst ψ a + ENNReal.ofReal ε := by
  let K := Metric.closedBall z₀ (4 * R)
  have hKc := (isCompact_closedBall z₀ (4 * R)).prod (isCompact_closedBall (0 : E3) 2)
  obtain ⟨η_ψ, hη_ψ, huc_ψ⟩ := Metric.uniformContinuousOn_iff.mp
    (hKc.uniformContinuousOn_of_continuous hψ.continuous.continuousOn)
    (ε / (2 * (2 * (R / 2 + 1)))) (by positivity)
  let C₁ : ℝ := 1 + R; let C₂ : ℝ := C₁ / c_vel
  let η : ℝ := min (R / (C₁ + 2 * C₂ + 1)) (min (η_ψ / (C₁ + 3)) (ε / (4 * (ψMax * C₂ + 1))))
  have hη : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨η, hη, fun {x x'} hx hx' hdist ↦ ?_⟩
  have hlt_min : clearance dubinsF dubinsObst ψ x <
      min (clearance dubinsF dubinsObst ψ x + ENNReal.ofReal (ε / 2))
        (ENNReal.ofReal (ψMin * (R / 2))) :=
    lt_min (ENNReal.lt_add_right ((hclr_lt x hx).trans ENNReal.ofReal_lt_top).ne
      (ENNReal.ofReal_pos.mpr (half_pos hε)).ne') (hclr_lt x hx)
  rw [clearance_def, iInf_lt_iff] at hlt_min; obtain ⟨⟨w, hw⟩, hw_lt⟩ := hlt_min
  obtain ⟨T, π, hπ, hc_lt⟩ := exists_isAdmissibleTraj_of_costDist_lt hw_lt
  have hcost : trajCost ψ T π < ψMin * (R / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp (hc_lt.trans_le (min_le_right _ _))
  rw [dist_comm] at hdist
  have hπ_ball : ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball z₀ (2 * R) :=
    dubins_mem_ball_of_cost_lt hψ hψMin (r₀ := R) (R := 2 * R)
      (fun q hq ↦ hpMin q ⟨Metric.closedBall_subset_closedBall (by linarith) hq.1, hq.2⟩)
      hπ.unconstrained ⟨le_rfl, hπ.unconstrained.nonneg⟩
      (by simpa [hπ.unconstrained.start_eq] using Metric.ball_subset_ball (by linarith) hx.1)
      (by simpa [show (2 * R - R) / 2 = R / 2 by ring] using hcost)
  have hT_lt : T < R / 2 := by
    have hge := dubins_cost_subinterval_ge hψ (fun q hq ↦ hpMin q hq) hπ.unconstrained
      le_rfl hπ.unconstrained.nonneg le_rfl fun s hs ↦ Metric.closedBall_subset_closedBall
        (by linarith) (Metric.ball_subset_closedBall (hπ_ball s (Set.Ioo_subset_Icc_self hs)))
    rw [sub_zero] at hge; exact lt_of_mul_lt_mul_left (hge.trans_lt hcost) hψMin.le
  obtain ⟨v, hv, hrep, hae⟩ := hπ.unconstrained.sol
  let u₀ : ℝ → ℝ := fun s ↦ max (-1) (min 1 (v s 2))
  have hu₀_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc 0 T)), u₀ s = v s 2 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with s hs hsI
    have h := mem_dubinsF_iff.mp (hs ⟨hsI.1.le, hsI.2⟩); simp [u₀, h.2.2.1, h.2.2.2]
  obtain ⟨hπ₁_sol, hv₁_int, hπ₁_rep, hv₁F⟩ := dubins_traj_from_u x' hπ.unconstrained.nonneg u₀
    (IntervalIntegrable.congr_ae ⟨(p3 2).integrable_comp hv.1, (p3 2).integrable_comp hv.2⟩
      ((uIoc_of_le hπ.unconstrained.nonneg).symm ▸ hu₀_ae.mono fun _ h ↦ h.symm))
    fun _ ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hdiff2 : ∀ t ∈ Set.Icc 0 T, dubinsTraj x' u₀ t 2 - π t 2 = x' 2 - x 2 := fun t ht ↦ by
    have hp2 := congrArg (p3 2) (hrep t ht)
    rw [hπ.unconstrained.start_eq, map_add, ← (p3 2).intervalIntegral_comp_comm
      (hv.mono_set (uIcc_sub le_rfl ht.1 ht.2))] at hp2
    have hcongr : ∫ s in (0 : ℝ)..t, u₀ s = ∫ s in (0 : ℝ)..t, v s 2 :=
      intervalIntegral.integral_congr_ae (by
        rw [uIoc_of_le ht.1]; filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hu₀_ae]
        intro s hs hm; exact hs ⟨hm.1, hm.2.trans ht.2⟩)
    dsimp [dubinsTraj, dubinsAngle]; simp only [p3, PiLp.proj_apply] at hp2
    rw [hcongr]; linarith
  have hdv_ae : ∀ {t : ℝ}, t ∈ Set.Icc 0 T → ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)),
      ‖dubinsVel x' u₀ s - v s‖ ≤ 2 * dist x' x := fun {t} ht ↦ by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae,
      ae_restrict_mem measurableSet_Icc] with s hs hsI
    have hvF := mem_dubinsF_iff.mp hs; have h2 := hdiff2 s ⟨hsI.1, hsI.2.trans ht.2⟩
    dsimp [dubinsTraj] at h2
    have hd2 : |x' 2 - x 2| ≤ dist x' x := by simpa [dist_eq_norm] using abs_coord_le x' x 2
    have h1 := norm_le_sum_abs (dubinsVel x' u₀ s - v s); simp only [PiLp.sub_apply] at h1
    have hc : |dubinsVel x' u₀ s 0 - v s 0| ≤ dist x' x := by
      simpa [dubinsVel, hvF.1] using
        (abs_cos_sub_le (dubinsAngle x' u₀ s) (π s 2)).trans (by rw [h2]; exact hd2)
    have hs' : |dubinsVel x' u₀ s 1 - v s 1| ≤ dist x' x := by
      simpa [dubinsVel, hvF.2.1] using
        (abs_sin_sub_le (dubinsAngle x' u₀ s) (π s 2)).trans (by rw [h2]; exact hd2)
    have hz' : |dubinsVel x' u₀ s 2 - v s 2| = 0 := by simp [dubinsVel, u₀, hvF.2.2.1, hvF.2.2.2]
    linarith
  have hnorm_π : ∀ t ∈ Set.Icc 0 T, ‖dubinsTraj x' u₀ t - π t‖ ≤ C₁ * dist x' x := fun t ht ↦ by
    have hv₁_sub := hv₁_int.mono_set (uIcc_sub le_rfl ht.1 ht.2)
    have hv_sub := hv.mono_set (uIcc_sub le_rfl ht.1 ht.2)
    have heq : dubinsTraj x' u₀ t - π t =
        (x' - x) + ∫ s in (0 : ℝ)..t, (dubinsVel x' u₀ s - v s) := by
      rw [hπ₁_rep t ht, hrep t ht, hπ₁_sol.start_eq, hπ.unconstrained.start_eq,
        intervalIntegral.integral_sub hv₁_sub hv_sub]; abel
    have hi : ∫ s in (0 : ℝ)..t, ‖dubinsVel x' u₀ s - v s‖ ≤ 2 * t * dist x' x := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_assoc] using
        intervalIntegral.integral_mono_ae_restrict ht.1 (hv₁_sub.sub hv_sub).norm
          intervalIntegrable_const (hdv_ae ht)
    have htri : ‖dubinsTraj x' u₀ t - π t‖ ≤
        dist x' x + ∫ s in (0 : ℝ)..t, ‖dubinsVel x' u₀ s - v s‖ := by
      rw [heq, dist_eq_norm]
      exact (norm_add_le _ _).trans (add_le_add le_rfl
        (intervalIntegral.norm_integral_le_integral_norm ht.1))
    dsimp [C₁]; nlinarith [ht.2, hT_lt, dist_nonneg (x := x') (y := x)]
  have hR_eta : (C₁ + 2 * C₂ + 1) * η ≤ R := (mul_le_mul_of_nonneg_left (min_le_left _ _)
    (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have hC₁_eta : C₁ * η ≤ R := by nlinarith [hR_eta, show (0 : ℝ) ≤ 2 * C₂ * η by positivity, hη]
  have h2C₂_eta : 2 * C₂ * η ≤ R := by nlinarith [hR_eta, show (0 : ℝ) ≤ C₁ * η by positivity, hη]
  have hπ₁_K : ∀ t ∈ Set.Icc 0 T, dubinsTraj x' u₀ t ∈ K := fun t ht ↦ by
    have h1 := (hnorm_π t ht).trans (mul_le_mul_of_nonneg_left hdist.le (by positivity))
    have h2 : ‖π t - z₀‖ < 2 * R := by simpa [Metric.mem_ball, dist_eq_norm] using hπ_ball t ht
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (π t) z₀).trans (by linarith)
  let ΔT := C₂ * dist x' x; have hΔT : 0 ≤ ΔT := mul_nonneg (by positivity) dist_nonneg
  obtain ⟨hπ₂_sol, _, _, _⟩ := dubins_traj_from_u (dubinsTraj x' u₀ T) hΔT (fun _ ↦ 0)
    intervalIntegrable_const (fun _ ↦ by norm_num)
  have hπ₂_K : ∀ s ∈ Set.Icc 0 ΔT, dubinsTraj (dubinsTraj x' u₀ T) (fun _ ↦ 0) s ∈ K :=
    fun s hs ↦ by
      have h1 := (hnorm_π T ⟨hπ.unconstrained.nonneg, le_rfl⟩).trans
        (mul_le_mul_of_nonneg_left hdist.le (by positivity))
      have h2 : ‖π T - z₀‖ < 2 * R := by
        simpa [Metric.mem_ball, dist_eq_norm] using hπ_ball T ⟨hπ.unconstrained.nonneg, le_rfl⟩
      have h3a :
          ‖dubinsTraj (dubinsTraj x' u₀ T) (fun _ ↦ 0) s - dubinsTraj x' u₀ T‖ ≤ 2 * s := by
        simpa [hπ₂_sol.start_eq, sub_zero] using dubins_norm_sub_le hπ₂_sol le_rfl hs.1 hs.2
      have h3b : 2 * s ≤ R := by
        linarith [hs.2, show ΔT ≤ C₂ * η from mul_le_mul_of_nonneg_left hdist.le (by positivity)]
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact ((norm_sub_le_norm_sub_add_norm_sub _ (dubinsTraj x' u₀ T) z₀).trans
        (add_le_add (h3a.trans h3b)
          (norm_sub_le_norm_sub_add_norm_sub _ (π T) z₀))).trans (by linarith)
  have hπ₂_hit : dubinsTraj (dubinsTraj x' u₀ T) (fun _ ↦ 0) ΔT ∈ dubinsObst := by
    have hb := hnorm_π T ⟨hπ.unconstrained.nonneg, le_rfl⟩
    have hπTw : π T = w := hπ.unconstrained.end_eq
    have hπT0 : dubinsTraj x' u₀ T 0 ≤ C₁ * dist x' x := by
      have hw0 := (mem_dubinsObst_iff.mp hw).1; rw [← hπTw] at hw0
      linarith [(abs_le.mp ((abs_coord_le (dubinsTraj x' u₀ T) (π T) 0).trans hb)).2]
    have hπT1 : dubinsTraj x' u₀ T 1 ≤ C₁ * dist x' x := by
      have hw1 := (mem_dubinsObst_iff.mp hw).2; rw [← hπTw] at hw1
      linarith [(abs_le.mp ((abs_coord_le (dubinsTraj x' u₀ T) (π T) 1).trans hb)).2]
    have hvel_T := hvel (dubinsTraj x' u₀ T) (hπ₁_K T ⟨hπ.unconstrained.nonneg, le_rfl⟩)
    have hΔc : ΔT * c_vel = C₁ * dist x' x := by dsimp [ΔT, C₂, C₁]; field_simp [hc_vel.ne']
    rw [dubinsTraj_zero, mem_dubinsObst_iff]
    exact ⟨by simp only [Matrix.cons_val_zero]; nlinarith [hvel_T.1, hΔT],
      by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; nlinarith [hvel_T.2, hΔT]⟩
  obtain ⟨τ, _, hτ_obst, hπ'_adm, hcost_hit⟩ :=
    dubins_first_hit_admissible hψ hx'.2 (hπ₁_sol.concat hπ₂_sol) hπ₂_hit
  have hcost_cat := trajCost_concat dubins_standingHypotheses hψ.continuous hπ₁_sol hπ₂_sol
  have htail_cost : trajCost ψ ΔT (dubinsTraj (dubinsTraj x' u₀ T) (fun _ ↦ 0)) ≤ ε / 4 := by
    have hle := dubins_traj_cost_le_of_mem hψ (fun q hq ↦ hpMax q hq) hπ₂_sol hπ₂_K
    have hbd : 4 * (ψMax * C₂ + 1) * η ≤ ε :=
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _))
        (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    have hΔ : ψMax * ΔT ≤ (ψMax * C₂ + 1) * η := by
      dsimp [ΔT]
      nlinarith [mul_le_mul_of_nonneg_left hdist.le (by positivity : 0 ≤ ψMax * C₂), hη]
    linarith
  have hhead_cost : trajCost ψ T (dubinsTraj x' u₀) ≤ trajCost ψ T π + ε / 4 := by
    have hint₁ := hπ₁_sol.intervalIntegrable_cost dubins_standingHypotheses hψ.continuous
      hv₁_int hπ₁_rep (Eventually.of_forall hv₁F)
    have hint :=
      hπ.unconstrained.intervalIntegrable_cost dubins_standingHypotheses hψ.continuous hv hrep hae
    have hη_ψ : (C₁ + 3) * η ≤ η_ψ := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
      (min_le_left _ _)) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
    have hC₁_ψ : C₁ * η < η_ψ := by linarith [show (0 : ℝ) < 3 * η by positivity]
    have h2_ψ : 2 * η < η_ψ := by nlinarith [show (0 : ℝ) < C₁ by dsimp [C₁]; positivity, hη]
    have hae_diff : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)),
        ψ (dubinsTraj x' u₀ s, dubinsVel x' u₀ s) - ψ (π s, v s) ≤
          ε / (2 * (2 * (R / 2 + 1))) := by
      filter_upwards [hdv_ae ⟨hπ.unconstrained.nonneg, le_rfl⟩, hae,
        ae_restrict_mem measurableSet_Icc] with s hdv hs hsI
      have hdist_prod : dist (dubinsTraj x' u₀ s, dubinsVel x' u₀ s) (π s, v s) < η_ψ := by
        have h1 := (hnorm_π s hsI).trans (mul_le_mul_of_nonneg_left hdist.le (by positivity))
        rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt (by linarith) (by linarith)
      have huc := huc_ψ (dubinsTraj x' u₀ s, dubinsVel x' u₀ s) ⟨hπ₁_K s hsI,
          by simpa [Metric.mem_closedBall, dist_zero_right] using dubinsF_norm_le (hv₁F s)⟩
        (π s, v s) ⟨Metric.closedBall_subset_closedBall (by linarith)
            (Metric.ball_subset_closedBall (hπ_ball s hsI)),
          by simpa [Metric.mem_closedBall, dist_zero_right] using dubinsF_norm_le hs⟩ hdist_prod
      rw [Real.dist_eq] at huc; exact (le_abs_self _).trans huc.le
    have hmono := intervalIntegral.integral_mono_ae_restrict hπ.unconstrained.nonneg
      (hint₁.sub hint) intervalIntegrable_const hae_diff
    rw [intervalIntegral.integral_sub hint₁ hint,
      ← trajCost_eq_integral_vel hπ₁_sol.nonneg hv₁_int hπ₁_rep (Eventually.of_forall hv₁F),
      ← trajCost_eq_integral_vel hπ.unconstrained.nonneg hv hrep hae,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    have hpos : 0 < R / 2 + 1 := by positivity
    have hT_bd : T * (ε / (2 * (2 * (R / 2 + 1)))) ≤ ε / 4 := (mul_le_mul_of_nonneg_right hT_lt.le
      (by positivity)).trans ((mul_le_mul_of_nonneg_right (by linarith : R / 2 ≤ R / 2 + 1)
        (by positivity)).trans_eq (by field_simp [hpos.ne']; ring))
    linarith
  let π' : ℝ → E3 := fun t ↦
    if t ≤ T then dubinsTraj x' u₀ t else dubinsTraj (dubinsTraj x' u₀ T) (fun _ ↦ 0) (t - T)
  have h1 : clearance dubinsF dubinsObst ψ x' ≤ ENNReal.ofReal (trajCost ψ τ π') :=
    (clearance_def dubinsF dubinsObst ψ x' ▸ iInf_le (fun u : dubinsObst ↦
      costDist dubinsF dubinsObst ψ x' u) ⟨_, hτ_obst⟩).trans
      (costDist_le_of_isAdmissibleTraj hπ'_adm)
  have h2 : ENNReal.ofReal (trajCost ψ τ π') ≤
      ENNReal.ofReal (trajCost ψ T π) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (trajCost_nonneg (fun p ↦ (hψ.pos p).le) hπ.unconstrained.nonneg π)
      (half_pos hε).le]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have h3 : ENNReal.ofReal (trajCost ψ T π) ≤
      clearance dubinsF dubinsObst ψ x + ENNReal.ofReal (ε / 2) := by
    rw [clearance_def]; exact (hc_lt.trans_le (min_le_left _ _)).le
  have hε_eq : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]
  exact h1.trans (h2.trans ((add_le_add h3 le_rfl).trans_eq (by rw [add_assoc, hε_eq])))

/-- **Quadrant III (`θ ∈ (-π, -π/2)`)**: `y₀ = (0, 0, θ)` is never an envelope generator for any
continuous positive running cost `HasPosRunningCost ψ` (`Ex 4.14(b)`, L1556–1562). -/
theorem dubins_not_isEnvelopeGenerator_of_Ioo_neg
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : HasPosRunningCost ψ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (-Real.pi) (-Real.pi / 2)) :
    ¬ IsEnvelopeGenerator dubinsF dubinsObst ψ (!₂[0, 0, θ]) := by
  let y₀ : E3 := !₂[0, 0, θ]; let R := min ((θ + Real.pi) / 8) ((-Real.pi / 2 - θ) / 8)
  have hR : 0 < R := lt_min (by linarith [hθ.1]) (by linarith [hθ.2])
  have hcb_Ioo : ∀ z ∈ Metric.closedBall y₀ (4 * R), z 2 ∈ Set.Ioo (-Real.pi) (-Real.pi / 2) :=
    fun z hz ↦ by
      have h2 := abs_le.mp
        ((abs_coord_le z y₀ 2).trans (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz))
      have hlo : 4 * R ≤ (θ + Real.pi) / 2 := by
        linarith [min_le_left ((θ + Real.pi) / 8) ((-Real.pi / 2 - θ) / 8)]
      have hhi : 4 * R ≤ (-Real.pi / 2 - θ) / 2 := by
        linarith [min_le_right ((θ + Real.pi) / 8) ((-Real.pi / 2 - θ) / 8)]
      have hy02 : y₀ 2 = θ := by simp [y₀]
      exact ⟨by linarith, by linarith⟩
  let K := Metric.closedBall y₀ (4 * R)
  obtain ⟨z_c, hzc, hzc_max⟩ := (isCompact_closedBall y₀ (4 * R)).exists_isMaxOn
    ⟨y₀, Metric.mem_closedBall_self (by positivity)⟩
    (Real.continuous_cos.comp (p3 2).continuous).continuousOn
  obtain ⟨z_s, hzs, hzs_max⟩ := (isCompact_closedBall y₀ (4 * R)).exists_isMaxOn
    ⟨y₀, Metric.mem_closedBall_self (by positivity)⟩
    (Real.continuous_sin.comp (p3 2).continuous).continuousOn
  have hcos_neg : Real.cos (z_c 2) < 0 := by
    rw [← Real.cos_neg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [(hcb_Ioo z_c hzc).2]) (by linarith [(hcb_Ioo z_c hzc).1, Real.pi_pos])
  have hsin_neg : Real.sin (z_s 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt
      (by linarith [(hcb_Ioo z_s hzs).2, Real.pi_pos]) (hcb_Ioo z_s hzs).1
  let c_vel := min (-Real.cos (z_c 2)) (-Real.sin (z_s 2))
  have hc_vel : 0 < c_vel := lt_min (neg_pos.mpr hcos_neg) (neg_pos.mpr hsin_neg)
  have hvel : ∀ z ∈ K, Real.cos (z 2) ≤ -c_vel ∧ Real.sin (z 2) ≤ -c_vel := fun z hz ↦ by
    have h1 : Real.cos (z 2) ≤ Real.cos (z_c 2) := hzc_max hz
    have h2 : Real.sin (z 2) ≤ Real.sin (z_s 2) := hzs_max hz
    exact ⟨h1.trans (by linarith [min_le_left (-Real.cos (z_c 2)) (-Real.sin (z_s 2))]),
      h2.trans (by linarith [min_le_right (-Real.cos (z_c 2)) (-Real.sin (z_s 2))])⟩
  have hKc := (isCompact_closedBall y₀ (4 * R)).prod (isCompact_closedBall (0 : E3) 2)
  have hKne : (K ×ˢ Metric.closedBall (0 : E3) 2).Nonempty :=
    ⟨(y₀, 0), Metric.mem_closedBall_self (by positivity), Metric.mem_closedBall_self zero_le_two⟩
  obtain ⟨pMin, _, hpMin⟩ := hKc.exists_isMinOn hKne hψ.continuous.continuousOn
  obtain ⟨pMax, _, hpMax⟩ := hKc.exists_isMaxOn hKne hψ.continuous.continuousOn
  let ψMin := ψ pMin; let ψMax := ψ pMax
  have hψMin : 0 < ψMin := hψ.pos pMin; have hψMax : 0 < ψMax := hψ.pos pMax
  let δ := min (R / 4) (c_vel * min (R / 4) (ψMin * R / (4 * ψMax)))
  have hδ : 0 < δ :=
    lt_min (by positivity) (mul_pos hc_vel (lt_min (by positivity) (by positivity)))
  have hclr_lt : ∀ z ∈ Metric.ball y₀ δ ∩ dubinsFree,
      clearance dubinsF dubinsObst ψ z < ENNReal.ofReal (ψMin * (R / 2)) :=
    fun z hz ↦ dubins_Ioo_neg_clr_lt hψ ⟨by simp [y₀], by simp [y₀]⟩ hR hc_vel hψMin hψMax
      hpMax rfl hδ (min_le_left _ _) (min_le_right _ _) hvel hz
  have hstep : ∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ {a b : E3}, a ∈ Metric.ball y₀ δ ∩ dubinsFree →
      b ∈ Metric.ball y₀ δ ∩ dubinsFree → dist a b < η →
      clearance dubinsF dubinsObst ψ b ≤ clearance dubinsF dubinsObst ψ a + ENNReal.ofReal ε :=
    fun _ hε ↦ dubins_Ioo_neg_usc_step hψ hR hc_vel hψMin hψMax (fun _ hq ↦ hpMin hq)
      (fun _ hq ↦ hpMax hq) hδ (min_le_left _ _) hvel hclr_lt hε
  intro hgen; obtain ⟨_, x_seq, hx_env, hx_lim, _⟩ := isEnvelopeGenerator_iff.mp hgen
  obtain ⟨n, hn⟩ := (hx_lim.eventually (Metric.ball_mem_nhds y₀ hδ)).exists
  have hxS : x_seq n ∈ Metric.ball y₀ δ ∩ dubinsFree := ⟨hn, (mem_waveEnvelope_iff.mp (hx_env n)).1⟩
  have hS_nhd : Metric.ball y₀ δ ∩ dubinsFree ∈ 𝓝 (x_seq n) :=
    (Metric.isOpen_ball.inter (isOpen_freeSpace dubinsObst_isClosed)).mem_nhds hxS
  obtain ⟨ρ₁, ρ₂, hρ₁, hlt, hfr₁, hfr₂⟩ :=
    exists_two_frontier_waveSet_of_mem_waveEnvelope ψ (hx_env n)
  obtain ⟨η, hη, hη_bd⟩ := hstep ((ρ₂ - ρ₁) / 2) (half_pos (sub_pos.mpr hlt))
  have hB : Metric.ball (x_seq n) (η / 2) ∩ (Metric.ball y₀ δ ∩ dubinsFree) ∈ 𝓝 (x_seq n) :=
    Filter.inter_mem (Metric.ball_mem_nhds _ (half_pos hη)) hS_nhd
  rw [frontier_eq_closure_inter_closure] at hfr₁ hfr₂
  obtain ⟨z₁, ⟨hz₁_b, hz₁_S⟩, hz₁_w⟩ := mem_closure_iff_nhds.mp hfr₁.1 _ hB
  obtain ⟨z₂, ⟨hz₂_b, hz₂_S⟩, hz₂_c⟩ := mem_closure_iff_nhds.mp hfr₂.2 _ hB
  have hdist : dist z₁ z₂ < η := (dist_triangle z₁ (x_seq n) z₂).trans_lt
    (by rw [dist_comm (x_seq n) z₂]; linarith [Metric.mem_ball.mp hz₁_b, Metric.mem_ball.mp hz₂_b])
  have hle₂ : ENNReal.ofReal ρ₂ ≤ clearance dubinsF dubinsObst ψ z₂ := by
    by_contra hnot; exact hz₂_c (mem_waveSet_iff.mpr ⟨hz₂_S.2, not_le.mp hnot⟩)
  have hbad : ENNReal.ofReal ρ₁ + ENNReal.ofReal ((ρ₂ - ρ₁) / 2) < ENNReal.ofReal ρ₂ := by
    rw [← ENNReal.ofReal_add hρ₁.le (half_pos (sub_pos.mpr hlt)).le]
    exact (ENNReal.ofReal_lt_ofReal_iff (hρ₁.trans hlt)).mpr (by linarith)
  exact lt_irrefl _ ((hle₂.trans (hη_bd hz₁_S hz₂_S hdist)).trans_lt
    ((ENNReal.add_lt_add_right ENNReal.ofReal_ne_top (mem_waveSet_iff.mp hz₁_w).2).trans hbad))

end NonGeneratorQuadrants

/-! ## 4. Envelope Generator Characterization on `(-π, π]` -/

section GeneratorQuadrants

private lemma dubins_const_traj_cost_lt {ψ : E3 × E3 → ℝ} (hψ : HasPosRunningCost ψ)
    {y₀ x₀ y : E3} {ψMax T ρ : ℝ} (hψMax : 0 < ψMax) (hρ : 0 < ρ)
    (hpMax : ∀ q ∈ Metric.closedBall y₀ 1 ×ˢ Metric.closedBall (0 : E3) 2, ψ q ≤ ψMax)
    {π : ℝ → E3} (hπ : IsUnconstrainedTraj dubinsF x₀ y T π)
    (hT1 : T ≤ 1 / 2) (hTρ : T ≤ ρ / (2 * ψMax)) (hend : x₀ = y₀ ∨ y = y₀) :
    trajCost ψ T π < ρ := by
  have hmem : ∀ s ∈ Set.Icc 0 T, π s ∈ Metric.closedBall y₀ 1 := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    rcases hend with rfl | rfl
    · have h1 : ‖π s - x₀‖ ≤ 2 * s := by
        simpa [hπ.start_eq, sub_zero] using dubins_norm_sub_le hπ le_rfl hs.1 hs.2
      exact h1.trans (by nlinarith [hs.2])
    · have h1 : ‖π s - y‖ ≤ 2 * (T - s) := by
        rw [← hπ.end_eq, norm_sub_rev]; exact dubins_norm_sub_le hπ hs.1 hs.2 le_rfl
      exact h1.trans (by nlinarith [hs.1])
  have hle := dubins_traj_cost_le_of_mem hψ hpMax hπ hmem
  linarith [mul_le_mul_of_nonneg_left hTρ hψMax.le,
    show ψMax * (ρ / (2 * ψMax)) = ρ / 2 by field_simp [hψMax.ne']]

/-- **Quadrant II (`θ ∈ [π/2, π)`)**: `y₀ = (0, 0, θ)` is an envelope generator for every
convex-in-velocity uniformly positive running cost `HasConvexVelRunningCost ψ`
(`Ex 4.14(b)`, L1582–1609). -/
theorem dubins_isEnvelopeGenerator_of_Ico_top
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : HasConvexVelRunningCost ψ)
    {θ : ℝ} (hθ : θ ∈ Set.Ico (Real.pi / 2) Real.pi) :
    IsEnvelopeGenerator dubinsF dubinsObst ψ (!₂[0, 0, θ]) := by
  let y₀ : E3 := !₂[0, 0, θ]; let ξ : E3 := !₂[Real.cos θ, Real.sin θ, 0]
  have hy₀_fr : y₀ ∈ frontier dubinsObst :=
    mem_frontier_dubinsObst_iff.mpr ⟨le_rfl, le_rfl, Or.inl rfl⟩
  have hξ_norm : ‖ξ‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [ξ]
  have hham : 0 < minimalHamiltonian dubinsF y₀ ξ := by
    suffices h1 : 1 ≤ minimalHamiltonian dubinsF y₀ ξ by linarith
    refine (le_minimalHamiltonian_iff dubins_standingHypotheses.marchaud).mpr fun v hv ↦ ?_
    rw [mem_dubinsF_iff] at hv; have hy02 : y₀ 2 = θ := by simp [y₀]
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp [ξ, hv.1, hv.2.1, hy02]; nlinarith [Real.cos_sq_add_sin_sq θ]
  let rStar := min ((Real.pi - θ) / 3) (Real.pi / 4)
  have hrStar : 0 < rStar := lt_min (by linarith [hθ.2]) (by positivity)
  have hH1 : EnvGenH1At dubinsF dubinsObst ψ y₀ ξ rStar := by
    refine envGenH1At_iff.mpr ⟨hy₀_fr, hrStar, hham, fun y ⟨hy_ball, hy_fr⟩ ↦ ?_⟩
    rw [hξ_norm, div_one, Metric.mem_ball, dist_eq_norm] at hy_ball
    have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2
    have hy_obst := mem_frontier_dubinsObst_iff.mp hy_fr
    have hy0_ne : y 0 ≠ 0 := fun h0 ↦ by
      have hsq1 : (rStar * Real.cos θ) ^ 2 ≤ (y 0 - (y₀ + rStar • ξ) 0) ^ 2 := by simp [y₀, ξ, h0]
      have hsq2 : (rStar * Real.sin θ) ^ 2 ≤ (y 1 - (y₀ + rStar • ξ) 1) ^ 2 := by
        rw [show (y₀ + rStar • ξ) 1 = rStar * Real.sin θ by simp [y₀, ξ]]
        nlinarith [hy_obst.2.1, mul_pos hrStar hsin_pos]
      have hnorm_sq : rStar ^ 2 ≤ ‖y - (y₀ + rStar • ξ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
        have htri : rStar ^ 2 = (rStar * Real.cos θ) ^ 2 + (rStar * Real.sin θ) ^ 2 := by
          linear_combination -(rStar ^ 2) * Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (y 2 - (y₀ + rStar • ξ) 2)]
      exact (pow_lt_pow_left₀ hy_ball (norm_nonneg _) two_ne_zero).not_ge hnorm_sq
    have hy2_bd := abs_lt.mp ((abs_coord_le y (y₀ + rStar • ξ) 2).trans_lt hy_ball)
    have hcen2 : (y₀ + rStar • ξ) 2 = θ := by simp [y₀, ξ]
    have hr4 : rStar ≤ Real.pi / 4 := min_le_right _ _
    have hr3 : rStar ≤ (Real.pi - θ) / 3 := min_le_left _ _
    exact mem_shelfSet_of_y1_eq_zero hψ.unifPos.hasPosRunningCost
      (lt_of_le_of_ne hy_obst.1 hy0_ne) (hy_obst.2.2.resolve_left hy0_ne)
      ⟨by linarith [hθ.1], by linarith⟩
  have hH2 : EnvGenH2 dubinsObst y₀ := by
    refine envGenH2_iff.mpr ⟨1, zero_lt_one, fun r hr ↦ ?_⟩
    have hAB : Metric.ball y₀ r ∩ freeSpace dubinsObst =
        (Metric.ball y₀ r ∩ {p | 0 < p 0}) ∪ (Metric.ball y₀ r ∩ {p | 0 < p 1}) := by
      ext z; simp [freeSpace_dubinsObst, mem_dubinsFree_iff]; tauto
    have hconv : ∀ i : Fin 3, Convex ℝ (Metric.ball y₀ r ∩ {p : E3 | 0 < p i}) := fun i ↦
      (convex_ball y₀ r).inter fun x hx y hy a b ha hb hab ↦ by
        simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
        rcases ha.eq_or_lt with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
        · nlinarith [mul_pos ha_pos hx, mul_nonneg hb hy.le]
    let m : E3 := !₂[r / 2, r / 2, θ]
    have hm_ball : m ∈ Metric.ball y₀ r := by
      rw [Metric.mem_ball, dist_eq_norm]; refine lt_of_pow_lt_pow_left₀ 2 hr.1.le ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [m, y₀, div_pow, sq_abs]; nlinarith [hr.1]
    rw [hAB]; exact ⟨⟨m, Or.inl ⟨hm_ball, by simp [m, half_pos hr.1]⟩⟩,
      (hconv 0).isPreconnected.union m ⟨hm_ball, by simp [m, half_pos hr.1]⟩
        ⟨hm_ball, by simp [m, half_pos hr.1]⟩ (hconv 1).isPreconnected⟩
  have hψ_pos := hψ.unifPos.hasPosRunningCost
  obtain ⟨pMax, _, hpMax⟩ :=
    ((isCompact_closedBall y₀ 1).prod (isCompact_closedBall (0 : E3) 2)).exists_isMaxOn
      ⟨(y₀, 0), Metric.mem_closedBall_self zero_le_one, Metric.mem_closedBall_self zero_le_two⟩
      hψ_pos.continuous.continuousOn
  let ψMax := ψ pMax; have hψMax : 0 < ψMax := hψ_pos.pos pMax
  have hfwd : ∀ ρ > (0 : ℝ), (forwardReach dubinsF dubinsObst ψ y₀ ρ ∩ dubinsFree).Nonempty := by
    intro ρ hρ; let T := min (1 / 2) (min (Real.pi / 4) (ρ / (2 * ψMax)))
    have hT_pos : 0 < T := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    obtain ⟨hπ_sol, _, _, _⟩ := dubins_traj_from_u y₀ hT_pos.le (fun _ ↦ -1)
      intervalIntegrable_const (fun _ ↦ by norm_num)
    let π := dubinsTraj y₀ (fun _ ↦ -1)
    have hθ_lin : ∀ s, dubinsAngle y₀ (fun _ ↦ -1) s = θ - s := fun s ↦ by
      rw [dubinsAngle_const]; simp [y₀]; ring
    have hT4 : T ≤ Real.pi / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hsin_pos : ∀ s ∈ Set.Icc 0 T, 0 < Real.sin (θ - s) := fun s hs ↦
      Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hθ.1, hs.2, Real.pi_pos]) (by linarith [hθ.2, hs.1])
    have hfree_pos : ∀ t ∈ Set.Ioc 0 T, π t ∈ dubinsFree := fun t ht ↦ by
      rw [mem_dubinsFree_iff]; right
      simpa [π, dubinsTraj, hθ_lin, y₀] using dubins_integral_pos_of_pos ht.1
        (Real.continuous_sin.comp (continuous_const.sub continuous_id)).continuousOn
        fun s hs ↦ hsin_pos s ⟨hs.1, hs.2.trans ht.2⟩
    have hadm : IsAdmissibleTraj dubinsF dubinsObst y₀ (π T) T π :=
      IsAdmissibleTraj.mk hπ_sol fun t ht ↦ by
        rcases ht.1.eq_or_lt with rfl | hpos
        · change dubinsTraj y₀ (fun _ ↦ -1) 0 ∈ _; rw [hπ_sol.start_eq]
          rw [frontier_eq_closure_inter_closure] at hy₀_fr; simpa [freeSpace_def] using hy₀_fr.2
        · exact subset_closure (hfree_pos t ⟨hpos, ht.2⟩)
    have hcost_lt := dubins_const_traj_cost_lt hψ_pos hψMax hρ (fun _ hq ↦ hpMax hq) hπ_sol
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) (Or.inl rfl)
    exact ⟨π T, mem_forwardReach_iff.mpr ((costDist_le_of_isAdmissibleTraj hadm).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hcost_lt)), hfree_pos T ⟨hT_pos, le_rfl⟩⟩
  have hrev : ∀ ρ > (0 : ℝ), (reverseReach dubinsF dubinsObst ψ y₀ ρ ∩ dubinsFree).Nonempty := by
    intro ρ hρ; let T := min (1 / 2) (min ((Real.pi - θ) / 2) (ρ / (2 * ψMax)))
    have hT_pos : 0 < T := lt_min (by norm_num) (lt_min (by linarith [hθ.2]) (by positivity))
    let x₀ : E3 := !₂[-∫ s in (0 : ℝ)..T, Real.cos (θ + T - s),
      -∫ s in (0 : ℝ)..T, Real.sin (θ + T - s), θ + T]
    obtain ⟨hπ_sol, _, _, _⟩ := dubins_traj_from_u x₀ hT_pos.le (fun _ ↦ -1)
      intervalIntegrable_const (fun _ ↦ by norm_num)
    let π := dubinsTraj x₀ (fun _ ↦ -1)
    have hθ_lin : ∀ s, dubinsAngle x₀ (fun _ ↦ -1) s = θ + T - s := fun s ↦ by
      rw [dubinsAngle_const]; simp [x₀]; ring
    have hπT : π T = y₀ := by
      ext i; fin_cases i <;> (simp only [π, dubinsTraj, hθ_lin]; simp [x₀, y₀])
    have hπ_free : ∀ t ∈ Set.Ico 0 T, π t ∈ dubinsFree := fun t ht ↦ by
      rw [mem_dubinsFree_iff]; left
      have hint_c : IntervalIntegrable (fun s ↦ Real.cos (θ + T - s)) volume 0 T :=
        (Real.continuous_cos.comp (continuous_const.sub continuous_id)).intervalIntegrable 0 T
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hint_c.mono_set (uIcc_sub le_rfl ht.1 ht.2.le))
        (hint_c.mono_set (uIcc_sub ht.1 ht.2.le le_rfl))
      have hpi0 : π t 0 = ∫ s in t..T, -Real.cos (θ + T - s) := by
        have heq : π t 0 = -(∫ s in (0 : ℝ)..T, Real.cos (θ + T - s)) +
            ∫ s in (0 : ℝ)..t, Real.cos (θ + T - s) := by
          simp only [π, dubinsTraj, hθ_lin]; simp [x₀]
        rw [heq, ← hadj, intervalIntegral.integral_neg]; ring
      rw [hpi0]; have hT_ub : T ≤ (Real.pi - θ) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      refine intervalIntegral.integral_pos ht.2
        (Real.continuous_cos.neg.comp (continuous_const.sub continuous_id)).continuousOn
        (fun s hs ↦ ?_) ⟨t, ⟨le_rfl, ht.2.le⟩, by
          rw [neg_pos]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith [hθ.1, ht.2])
            (by linarith [hθ.2, ht.1, hT_ub, Real.pi_pos])⟩
      rw [neg_nonneg]
      rcases eq_or_lt_of_le (show Real.pi / 2 ≤ θ + T - s by linarith [hθ.1, hs.2]) with heq | hgt
      · rw [← heq, Real.cos_pi_div_two]
      · exact (Real.cos_neg_of_pi_div_two_lt_of_lt hgt
          (by linarith [hθ.2, hs.1, ht.1, hT_ub, Real.pi_pos])).le
    have hadm : IsAdmissibleTraj dubinsF dubinsObst x₀ y₀ T π := by
      rw [← hπT]; refine IsAdmissibleTraj.mk hπ_sol fun t ht ↦ ?_
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · rw [hπT]; rw [frontier_eq_closure_inter_closure] at hy₀_fr
        simpa [freeSpace_def] using hy₀_fr.2
      · exact subset_closure (hπ_free t ⟨ht.1, hlt⟩)
    have hcost_lt := dubins_const_traj_cost_lt hψ_pos hψMax hρ (fun _ hq ↦ hpMax hq) hπ_sol
      (min_le_left _ _) ((min_le_right _ _).trans (min_le_right _ _)) (Or.inr hπT)
    exact ⟨x₀, mem_reverseReach_iff.mpr ((costDist_le_of_isAdmissibleTraj hadm).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hcost_lt)),
      hπ_sol.start_eq ▸ hπ_free 0 ⟨le_rfl, hT_pos⟩⟩
  exact isEnvelopeGenerator_of_envGenH1_envGenH2 dubins_standingHypotheses dubinsObst_isClosed hψ
    (envGenH1_iff.mpr ⟨ξ, rStar, hH1⟩) hH2 hfwd hrev

/-- **Limit point `θ = π`**: `y₀ = (0, 0, π)` is an envelope generator as a limit of generators
`(0, 0, θₙ)` with `θₙ ∈ [π/2, π)` (`Ex 4.14(b)`, L1611–1624). -/
theorem dubins_isEnvelopeGenerator_pi
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : HasConvexVelRunningCost ψ) :
    IsEnvelopeGenerator dubinsF dubinsObst ψ (!₂[0, 0, Real.pi]) := by
  let y₀ : E3 := !₂[0, 0, Real.pi]
  have hstep : ∀ n : ℕ, ∃ x ∈ waveEnvelope dubinsF dubinsObst ψ,
      x ∈ Metric.ball y₀ (2 / ((n : ℝ) + 4)) ∧
      rhoMin dubinsF dubinsObst ψ x < ENNReal.ofReal (1 / ((n : ℝ) + 4)) := fun n ↦ by
    let θn := Real.pi - 1 / ((n : ℝ) + 4)
    have hn_pos : (0 : ℝ) < 1 / ((n : ℝ) + 4) := by positivity
    have hn4 : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hθn : θn ∈ Set.Ico (Real.pi / 2) Real.pi :=
      ⟨by dsimp [θn]; linarith [Real.two_le_pi, hn4], by dsimp [θn]; linarith [hn_pos]⟩
    obtain ⟨_, s, hs_env, hs_lim, hs_rho⟩ := isEnvelopeGenerator_iff.mp
      (dubins_isEnvelopeGenerator_of_Ico_top hψ hθn)
    obtain ⟨k, hk_b, hk_r⟩ := ((hs_lim.eventually (Metric.ball_mem_nhds (!₂[0, 0, θn]) hn_pos)).and
      (hs_rho.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hn_pos)))).exists
    have hdist : dist (!₂[0, 0, θn] : E3) y₀ = 1 / ((n : ℝ) + 4) :=
      (sq_eq_sq₀ dist_nonneg hn_pos.le).mp <| by
        rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [y₀, θn, sq_abs]
    refine ⟨s k, hs_env k, Metric.mem_ball.mpr ((dist_triangle (s k) (!₂[0, 0, θn]) y₀).trans_lt
      (by linarith [Metric.mem_ball.mp hk_b, hdist, show 1 / ((n : ℝ) + 4) + 1 / ((n : ℝ) + 4) =
        2 / ((n : ℝ) + 4) by ring])), hk_r⟩
  choose x_seq hx_env hx_ball hx_rho using hstep
  have hx_lim : Tendsto x_seq atTop (𝓝 y₀) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨N, fun n hn ↦ (Metric.mem_ball.mp (hx_ball n)).trans ?_⟩
    have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 4 := by exact_mod_cast (by omega : N + 1 ≤ n + 4)
    have h2 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (N : ℝ) + 1) h1
    linarith [hN, show (2 : ℝ) / ((n : ℝ) + 4) = 2 * (1 / ((n : ℝ) + 4)) by ring]
  have hrho_lim : Tendsto (fun n ↦ rhoMin dubinsF dubinsObst ψ (x_seq n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp
          (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)))
      (fun _ ↦ bot_le) fun n ↦ (hx_rho n).le
  exact isEnvelopeGenerator_iff.mpr
    ⟨mem_frontier_dubinsObst_iff.mpr ⟨le_rfl, le_rfl, Or.inl rfl⟩, x_seq, hx_env, hx_lim, hrho_lim⟩

private noncomputable def dubinsReflect : E3 ≃ₗᵢ[ℝ] E3 where
  toFun x := !₂[x 1, x 0, -x 2]; invFun x := !₂[x 1, x 0, -x 2]
  map_add' x y := by ext i; fin_cases i <;> simp; ring
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; ring)

@[simp] private lemma dubinsReflect_apply (x : E3) : dubinsReflect x = !₂[x 1, x 0, -x 2] := rfl

private lemma hasConvexVelRunningCost_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) (L : E ≃ₗᵢ[ℝ] E) (c : E) :
    HasConvexVelRunningCost (fun q : E × E ↦ ψ (L.symm (q.1 - c), L.symm q.2)) :=
  hasConvexVelRunningCost_iff.mpr ⟨hasUnifPosRunningCost_iff.mpr
    ⟨hψ.unifPos.continuous.comp ((L.symm.continuous.comp
      (continuous_fst.sub continuous_const)).prodMk (L.symm.continuous.comp continuous_snd)),
      let ⟨c₀, hc₀, hle⟩ := hψ.unifPos.exists_pos_le; ⟨c₀, hc₀, fun _ ↦ hle _⟩⟩,
    fun x ↦ (hψ.convexOn (L.symm (x - c))).comp_linearMap L.symm.toLinearMap⟩

/-- **Quadrant IV (`θ ∈ [-π/2, 0]`)**: `y₀ = (0, 0, θ)` is an envelope generator for every
`HasConvexVelRunningCost ψ` via the reflection symmetry `(x₀, x₁, θ) ↦ (x₁, x₀, π/2 - θ)`
(`Ex 4.14(b)`, L1626). -/
theorem dubins_isEnvelopeGenerator_of_Icc_neg
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : HasConvexVelRunningCost ψ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc (-Real.pi / 2) 0) :
    IsEnvelopeGenerator dubinsF dubinsObst ψ (!₂[0, 0, θ]) := by
  let c : E3 := !₂[0, 0, Real.pi / 2]
  have hF_eq : ∀ x v, v ∈ dubinsF x ↔ dubinsReflect v ∈ dubinsF (dubinsReflect x + c) := by
    intro x v; have h2 : (dubinsReflect x + c) 2 = Real.pi / 2 - x 2 := by simp [c]; ring
    have hv0 : (dubinsReflect v) 0 = v 1 := by simp
    have hv1 : (dubinsReflect v) 1 = v 0 := by simp
    have hv2 : (dubinsReflect v) 2 = -v 2 := by simp
    rw [mem_dubinsF_iff, mem_dubinsF_iff, h2, hv0, hv1, hv2,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, Set.mem_Icc, Set.mem_Icc]
    exact ⟨fun ⟨h0, h1, hlo, hhi⟩ ↦ ⟨h1, h0, by linarith, by linarith⟩,
      fun ⟨h0, h1, hlo, hhi⟩ ↦ ⟨h1, h0, by linarith, by linarith⟩⟩
  have hX_eq : ∀ x, x ∈ dubinsObst ↔ dubinsReflect x + c ∈ dubinsObst := fun x ↦ by
    simp only [mem_dubinsObst_iff, dubinsReflect_apply, PiLp.add_apply, c, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]; exact and_comm
  refine isEnvelopeGenerator_affine_transport dubinsReflect c hF_eq hX_eq ?_
  rw [show dubinsReflect (!₂[0, 0, θ]) + c = !₂[0, 0, Real.pi / 2 - θ] from by
    ext i; fin_cases i <;> simp [c]; ring]
  have hψ' := hasConvexVelRunningCost_affine hψ dubinsReflect c
  rcases eq_or_lt_of_le hθ.1 with rfl | hgt
  · convert dubins_isEnvelopeGenerator_pi hψ' using 2; ext i; fin_cases i <;> simp; ring
  · exact dubins_isEnvelopeGenerator_of_Ico_top hψ' ⟨by linarith [hθ.2], by linarith⟩

/-- Full characterization of Dubins' car envelope generators at `(0, 0, θ)` for `θ ∈ (-π, π]`
under `HasConvexVelRunningCost ψ` (`Ex 4.14(b)`, L1544–1626). -/
theorem dubins_isEnvelopeGenerator_iff
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : HasConvexVelRunningCost ψ)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    IsEnvelopeGenerator dubinsF dubinsObst ψ (!₂[0, 0, θ]) ↔
      θ ∈ Set.Icc (-Real.pi / 2) 0 ∪ Set.Icc (Real.pi / 2) Real.pi := by
  refine ⟨fun hgen ↦ by_contra fun hnot ↦ ?_, ?_⟩
  · simp only [Set.mem_union, Set.mem_Icc, not_or, not_and_or, not_le] at hnot
    have hpos_ψ := hψ.unifPos.hasPosRunningCost
    rcases hnot.1 with hlt | hgt
    · exact dubins_not_isEnvelopeGenerator_of_Ioo_neg hpos_ψ ⟨hθ.1, hlt⟩ hgen
    · rcases hnot.2 with hlt2 | hgt2
      · exact dubins_not_isEnvelopeGenerator_of_Ioo_pos hpos_ψ ⟨hgt, hlt2⟩ hgen
      · exact hgt2.not_ge hθ.2
  · rintro (hneg | hpos)
    · exact dubins_isEnvelopeGenerator_of_Icc_neg hψ hneg
    · rcases eq_or_lt_of_le hpos.2 with rfl | hlt
      · exact dubins_isEnvelopeGenerator_pi hψ
      · exact dubins_isEnvelopeGenerator_of_Ico_top hψ ⟨hpos.1, hlt⟩

/-- By `2π`-periodicity (`dubins_deck_periodic`), `y₀(-π) = (0, 0, -π)` is also an envelope
generator for any `HasConvexVelRunningCost ψ`. -/
theorem dubins_isEnvelopeGenerator_neg_pi
    {ψ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) → ℝ} (hψ : HasConvexVelRunningCost ψ) :
    IsEnvelopeGenerator dubinsF dubinsObst ψ (!₂[0, 0, -Real.pi]) := by
  let c : E3 := !₂[0, 0, 2 * Real.pi]; let L := LinearIsometryEquiv.refl ℝ E3
  have hF_eq : ∀ x v, v ∈ dubinsF x ↔ L v ∈ dubinsF (L x + c) := fun x v ↦ by
    have h := (dubins_deck_periodic x 1).1
    rw [show (1 : ℤ) * (2 * Real.pi) = 2 * Real.pi by norm_num] at h
    change v ∈ dubinsF x ↔ v ∈ dubinsF (x + c); rw [h]
  have hX_eq : ∀ x, x ∈ dubinsObst ↔ L x + c ∈ dubinsObst := fun x ↦ by
    have h := (dubins_deck_periodic x 1).2
    rw [show (1 : ℤ) * (2 * Real.pi) = 2 * Real.pi by norm_num] at h; exact h.symm
  refine isEnvelopeGenerator_affine_transport L c hF_eq hX_eq ?_
  rw [show L (!₂[0, 0, -Real.pi]) + c = !₂[0, 0, Real.pi] from by
    ext i; fin_cases i <;> simp [L, c]; ring]
  exact dubins_isEnvelopeGenerator_pi (hasConvexVelRunningCost_affine hψ L c)

end GeneratorQuadrants

end Papers.arxiv_2208_07488
