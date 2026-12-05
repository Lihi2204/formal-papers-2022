/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208,
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2208_09208.LongCoherenceContinuum
public import Papers.arxiv_2208_09208.VolterraScattering

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Accelerated Newtonian Trajectories and Quantum-Only Volterra Formulation (Section IV)

This module formalizes the alternative accelerated-trajectory Volterra integral formulation
discussed in Section IV (`main.tex`, lines 1079–1083) of
*Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v1`, Phys. Rev. A 106, 052213
(2022)) under standard Lean axioms:
* `IsAccelTrajectory`: Newtonian phase-space trajectories driven by `linearLorentzForce2D`,
  with global ODE uniqueness (`eq_of_isAccelTrajectory`) and zero-charge reduction to
  `freeTrajectoryPos`.
* `hasDerivAt_dampingFactor_mul_along_accelTrajectory`: exact chain rule relating time
  differentiation along an accelerated trajectory to `wignerLiouvilleOp` + `γ f_w`.
* `IsAcceleratedVolterraSolutionOn`, `isAcceleratedVolterraSolutionOn_of_lorentzForceWignerEq`,
  `isAcceleratedVolterraSolutionOn_iff_pde`, `quantumMagneticSemiDiscreteOp`, and
  `isAcceleratedVolterraSolutionOn_homogeneousMagnetic`: equivalence between `\eqref{lform}` and
  the accelerated-trajectory Volterra equation whose kernel contains only `quantumMagneticOp` and
  `γ f_w`, the finite-difference semi-discrete quantum-magnetic kernel without classical-force
  differences, and pure-transport reduction when `B₁ = 0` or `γ = 0`.
* `cyclotronTrajectoryPos`, `cyclotronTrajectoryMom`, `isAccelTrajectory_cyclotron`,
  `cyclotron_speed_sq_preserved`, `exists_nontrivial_cyclotron_witness`: explicit rotating
  cyclotron trajectory witness in a homogeneous magnetic field (`B₀ ≠ 0, B₁ = 0, Ex = Ey = 0`).

## Main declarations

* `Papers.arxiv_2208_09208.IsAccelTrajectory`,
  `Papers.arxiv_2208_09208.eq_of_isAccelTrajectory`,
  `Papers.arxiv_2208_09208.hasDerivAt_dampingFactor_mul_along_accelTrajectory`.
* `Papers.arxiv_2208_09208.IsAcceleratedVolterraSolutionOn`,
  `Papers.arxiv_2208_09208.isAcceleratedVolterraSolutionOn_of_lorentzForceWignerEq`,
  `Papers.arxiv_2208_09208.isAcceleratedVolterraSolutionOn_iff_pde`,
  `Papers.arxiv_2208_09208.quantumMagneticSemiDiscreteOp`,
  `Papers.arxiv_2208_09208.isAcceleratedVolterraSolutionOn_homogeneousMagnetic`.
* `Papers.arxiv_2208_09208.cyclotronTrajectoryPos`,
  `Papers.arxiv_2208_09208.cyclotronTrajectoryMom`,
  `Papers.arxiv_2208_09208.isAccelTrajectory_cyclotron`,
  `Papers.arxiv_2208_09208.cyclotron_speed_sq_preserved`,
  `Papers.arxiv_2208_09208.exists_nontrivial_cyclotron_witness`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v1`):
* Section IV (`main.tex:1079-1083`): transferring the classical Lorentz force term from the
  right-hand side of `\eqref{CLEE}` / `\eqref{lform}` onto accelerated Newtonian trajectories so
  that the remaining Volterra integral kernel contains only the quantum-magnetic operator and `γ`.

## Formalization Notes

None for the results in this module.
-/

public noncomputable section

open Complex MeasureTheory Real Set Filter Topology
open scoped BigOperators ContDiff Interval

namespace Papers.arxiv_2208_09208

/-! ### 1. Accelerated Newtonian Trajectories and ODE Uniqueness -/

section AcceleratedTrajectories

/-- Accelerated Newtonian phase-space trajectory `(X, Ptraj)` passing through `(x, P)` at time
`t` under the planar linear Lorentz force `linearLorentzForce2D` (`main.tex:1079-1082`):
`dX/dt' = Ptraj(t') / m`, `dPtraj/dt' = F(Ptraj(t'), X(t'))`. -/
def IsAccelTrajectory (e m Ex Ey B₀ B₁ : ℝ) (P x : Vec2) (t : ℝ)
    (X Ptraj : ℝ → Vec2) : Prop :=
  X t = x ∧ Ptraj t = P ∧ ∀ t' : ℝ,
    HasDerivAt X (fun i ↦ Ptraj t' i / m) t' ∧
    HasDerivAt Ptraj (linearLorentzForce2D e m Ex Ey B₀ B₁ (Ptraj t') (X t')) t'

theorem isAccelTrajectory_iff (e m Ex Ey B₀ B₁ : ℝ) (P x : Vec2) (t : ℝ)
    (X Ptraj : ℝ → Vec2) :
    IsAccelTrajectory e m Ex Ey B₀ B₁ P x t X Ptraj ↔
      X t = x ∧ Ptraj t = P ∧ ∀ t' : ℝ,
        HasDerivAt X (fun i ↦ Ptraj t' i / m) t' ∧
        HasDerivAt Ptraj (linearLorentzForce2D e m Ex Ey B₀ B₁ (Ptraj t') (X t')) t' :=
  Iff.rfl

/-- An accelerated trajectory passing through `(x, P)` at time `t` also satisfies
`IsAccelTrajectory` at any intermediate time `s` through `(X s, Ptraj s)`. -/
theorem isAccelTrajectory_at {e m Ex Ey B₀ B₁ : ℝ} {P x : Vec2} {t : ℝ}
    {X Ptraj : ℝ → Vec2} (htraj : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t X Ptraj) (s : ℝ) :
    IsAccelTrajectory e m Ex Ey B₀ B₁ (Ptraj s) (X s) s X Ptraj :=
  ⟨rfl, rfl, htraj.2.2⟩

/-- When the charge vanishes (`e = 0`), the free-streaming trajectory `freeTrajectoryPos` with
constant momentum satisfies `IsAccelTrajectory`. -/
theorem isAccelTrajectory_free_of_zero_charge (m Ex Ey B₀ B₁ : ℝ) (P x : Vec2) (t : ℝ) :
    IsAccelTrajectory 0 m Ex Ey B₀ B₁ P x t (freeTrajectoryPos m P x t) (fun _ ↦ P) := by
  refine ⟨freeTrajectoryPos_self m P x t, rfl, fun t' ↦ ?_⟩
  refine ⟨hasDerivAt_freeTrajectoryPos m P x t t', ?_⟩
  have hzero : linearLorentzForce2D 0 m Ex Ey B₀ B₁ P (freeTrajectoryPos m P x t t') = 0 := by
    ext i; fin_cases i <;> simp [linearLorentzForce2D_apply]
  rw [hzero]
  exact hasDerivAt_const t' P

private def lorentzFieldPair (e m Ex Ey B₀ B₁ : ℝ) (q : Vec2 × Vec2) : Vec2 × Vec2 :=
  (fun i ↦ q.2 i / m, linearLorentzForce2D e m Ex Ey B₀ B₁ q.2 q.1)

private lemma abs_lorentz_comp_diff_le (a b c : ℝ) {R D x₁ x₂ p₁ p₂ y₁ y₂ : ℝ}
    (hR : 0 ≤ R) (hD : 0 ≤ D) (hx : |x₁ - x₂| ≤ D) (hp : |p₁ - p₂| ≤ D)
    (hy : |y₁ - y₂| ≤ D) (hy₁ : |y₁| ≤ R) (hp₂ : |p₂| ≤ R) :
    |a * (x₁ - x₂) + b * (p₁ - p₂) + c * (p₁ * y₁ - p₂ * y₂)| ≤
      (|a| + |b| + |c| * (2 * R)) * D := by
  have hmul : |p₁ * y₁ - p₂ * y₂| ≤ 2 * R * D := by
    rw [show p₁ * y₁ - p₂ * y₂ = (p₁ - p₂) * y₁ + p₂ * (y₁ - y₂) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [mul_le_mul hp hy₁ (abs_nonneg _) hD, mul_le_mul hp₂ hy (abs_nonneg _) hR]
  have h1 : |a * (x₁ - x₂) + b * (p₁ - p₂)| ≤ |a| * D + |b| * D := by
    refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hx (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
  have h2 : |c * (p₁ * y₁ - p₂ * y₂)| ≤ |c| * (2 * R * D) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hmul (abs_nonneg _)
  linarith [abs_add_le (a * (x₁ - x₂) + b * (p₁ - p₂)) (c * (p₁ * y₁ - p₂ * y₂))]

private lemma lipschitzOnWith_lorentzFieldPair (e m Ex Ey B₀ B₁ : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K : NNReal, LipschitzOnWith K (lorentzFieldPair e m Ex Ey B₀ B₁)
      (Metric.closedBall (0 : Vec2 × Vec2) R) := by
  set M_b : ℝ := |e * Ex| + |e * Ey| + |e * B₀ / m| + |e * B₁ / m| * (2 * R)
  have hM0 : 0 ≤ M_b := by positivity
  refine ⟨⟨|m⁻¹| + M_b, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hx₁_bd : ∀ i, |z₁.1 i| ≤ R := fun i ↦ (Real.norm_eq_abs _ ▸
    (norm_le_pi_norm z₁.1 i).trans (norm_fst_le z₁)).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz₁)
  have hp₂_bd : ∀ i, |z₂.2 i| ≤ R := fun i ↦ (Real.norm_eq_abs _ ▸
    (norm_le_pi_norm z₂.2 i).trans (norm_snd_le z₂)).trans
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hz₂)
  have hx_diff : ∀ i, |z₁.1 i - z₂.1 i| ≤ dist z₁ z₂ := fun i ↦ by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (z₁.1 - z₂.1) i).trans (norm_fst_le (z₁ - z₂))
  have hp_diff : ∀ i, |z₁.2 i - z₂.2 i| ≤ dist z₁ z₂ := fun i ↦ by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm (z₁.2 - z₂.2) i).trans (norm_snd_le (z₁ - z₂))
  have h_pos : ‖(lorentzFieldPair e m Ex Ey B₀ B₁ z₁).1 -
      (lorentzFieldPair e m Ex Ey B₀ B₁ z₂).1‖ ≤ |m⁻¹| * dist z₁ z₂ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)]; intro i
    have heq : (lorentzFieldPair e m Ex Ey B₀ B₁ z₁).1 i -
        (lorentzFieldPair e m Ex Ey B₀ B₁ z₂).1 i = m⁻¹ * (z₁.2 i - z₂.2 i) := by
      simp [lorentzFieldPair]; ring
    rw [Real.norm_eq_abs, Pi.sub_apply, heq, abs_mul]
    exact mul_le_mul_of_nonneg_left (hp_diff i) (abs_nonneg _)
  have h_mom : ‖(lorentzFieldPair e m Ex Ey B₀ B₁ z₁).2 -
      (lorentzFieldPair e m Ex Ey B₀ B₁ z₂).2‖ ≤ M_b * dist z₁ z₂ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro i; fin_cases i <;> dsimp
    · have heq : (lorentzFieldPair e m Ex Ey B₀ B₁ z₁).2 0 -
          (lorentzFieldPair e m Ex Ey B₀ B₁ z₂).2 0 = (e * Ex) * (z₁.1 0 - z₂.1 0) +
          (e * B₀ / m) * (z₁.2 1 - z₂.2 1) +
          (e * B₁ / m) * (z₁.2 1 * z₁.1 1 - z₂.2 1 * z₂.1 1) := by
        simp [lorentzFieldPair, linearLorentzForce2D_apply, linearMagneticScalar_def]; ring
      rw [heq]
      refine (abs_lorentz_comp_diff_le (e * Ex) (e * B₀ / m) (e * B₁ / m) hR dist_nonneg
        (hx_diff 0) (hp_diff 1) (hx_diff 1) (hx₁_bd 1) (hp₂_bd 1)).trans ?_
      exact mul_le_mul_of_nonneg_right (by dsimp only [M_b]; linarith [abs_nonneg (e * Ey)])
        dist_nonneg
    · have heq : (lorentzFieldPair e m Ex Ey B₀ B₁ z₁).2 1 -
          (lorentzFieldPair e m Ex Ey B₀ B₁ z₂).2 1 = (e * Ey) * (z₁.1 1 - z₂.1 1) +
          (-(e * B₀ / m)) * (z₁.2 0 - z₂.2 0) +
          (-(e * B₁ / m)) * (z₁.2 0 * z₁.1 1 - z₂.2 0 * z₂.1 1) := by
        simp [lorentzFieldPair, linearLorentzForce2D_apply, linearMagneticScalar_def]; ring
      rw [heq]
      have hbd := abs_lorentz_comp_diff_le (e * Ey) (-(e * B₀ / m)) (-(e * B₁ / m)) hR dist_nonneg
        (hx_diff 1) (hp_diff 0) (hx_diff 1) (hx₁_bd 1) (hp₂_bd 0)
      simp only [abs_neg] at hbd
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (by dsimp only [M_b]; linarith [abs_nonneg (e * Ex)]) dist_nonneg)
  rw [dist_eq_norm]
  exact max_le (h_pos.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM0) dist_nonneg))
    (h_mom.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) dist_nonneg))

private lemma eq_on_Icc_of_isAccelTrajectory {e m Ex Ey B₀ B₁ : ℝ} {P x : Vec2} {t₀ : ℝ}
    {X₁ P₁ X₂ P₂ : ℝ → Vec2}
    (h₁ : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t₀ X₁ P₁)
    (h₂ : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t₀ X₂ P₂)
    {b : ℝ} (_hb : t₀ ≤ b) {s : ℝ} (hs : s ∈ Icc t₀ b) :
    X₁ s = X₂ s ∧ P₁ s = P₂ s := by
  let z₁ : ℝ → Vec2 × Vec2 := fun t ↦ (X₁ t, P₁ t)
  let z₂ : ℝ → Vec2 × Vec2 := fun t ↦ (X₂ t, P₂ t)
  have hz₁_cont : Continuous z₁ := continuous_iff_continuousAt.mpr fun t ↦
    ((h₁.2.2 t).1.continuousAt).prodMk ((h₁.2.2 t).2.continuousAt)
  have hz₂_cont : Continuous z₂ := continuous_iff_continuousAt.mpr fun t ↦
    ((h₂.2.2 t).1.continuousAt).prodMk ((h₂.2.2 t).2.continuousAt)
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz₁_cont.continuousOn (s := Icc t₀ b))
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hz₂_cont.continuousOn (s := Icc t₀ b))
  set R : ℝ := max (max R₁ R₂) 0
  obtain ⟨K, hK⟩ := lipschitzOnWith_lorentzFieldPair e m Ex Ey B₀ B₁ (le_max_right _ _)
  have hz₁_mem : ∀ t ∈ Ico t₀ b, z₁ t ∈ Metric.closedBall (0 : Vec2 × Vec2) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₁ t (Ico_subset_Icc_self ht)).trans ((le_max_left R₁ R₂).trans (le_max_left _ 0))
  have hz₂_mem : ∀ t ∈ Ico t₀ b, z₂ t ∈ Metric.closedBall (0 : Vec2 × Vec2) R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hR₂ t (Ico_subset_Icc_self ht)).trans ((le_max_right R₁ R₂).trans (le_max_left _ 0))
  have hz₁_deriv : ∀ t ∈ Ico t₀ b,
      HasDerivWithinAt z₁ (lorentzFieldPair e m Ex Ey B₀ B₁ (z₁ t)) (Ici t) t := fun t _ ↦
    ((h₁.2.2 t).1.prodMk (h₁.2.2 t).2).hasDerivWithinAt
  have hz₂_deriv : ∀ t ∈ Ico t₀ b,
      HasDerivWithinAt z₂ (lorentzFieldPair e m Ex Ey B₀ B₁ (z₂ t)) (Ici t) t := fun t _ ↦
    ((h₂.2.2 t).1.prodMk (h₂.2.2 t).2).hasDerivWithinAt
  have hz0 : z₁ t₀ = z₂ t₀ := Prod.ext (h₁.1.trans h₂.1.symm) (h₁.2.1.trans h₂.2.1.symm)
  have hdist := dist_le_of_trajectories_ODE_of_mem (s := fun _ ↦ Metric.closedBall 0 R)
    (fun _ _ ↦ hK) hz₁_cont.continuousOn hz₁_deriv hz₁_mem hz₂_cont.continuousOn hz₂_deriv
    hz₂_mem (by rw [hz0, dist_self]) s hs
  rw [zero_mul] at hdist
  have hpair : z₁ s = z₂ s := dist_eq_zero.mp (le_antisymm hdist dist_nonneg)
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- **Global uniqueness of accelerated Lorentz-force trajectories:** any two solutions of
`IsAccelTrajectory` passing through the same phase-space point `(x, P)` at time `t₀` coincide
identically for all times `t' : ℝ`. -/
theorem eq_of_isAccelTrajectory {e m Ex Ey B₀ B₁ : ℝ} {P x : Vec2} {t₀ : ℝ}
    {X₁ P₁ X₂ P₂ : ℝ → Vec2}
    (h₁ : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t₀ X₁ P₁)
    (h₂ : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t₀ X₂ P₂) (t' : ℝ) :
    X₁ t' = X₂ t' ∧ P₁ t' = P₂ t' := by
  by_cases ht : t₀ ≤ t'
  · exact eq_on_Icc_of_isAccelTrajectory h₁ h₂ ht ⟨ht, le_rfl⟩
  · have ht' : -t₀ ≤ -t' := by linarith
    have hneg {X Ptraj : ℝ → Vec2} (h : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t₀ X Ptraj) :
        IsAccelTrajectory e (-m) (-Ex) (-Ey) B₀ B₁ P x (-t₀)
          (fun τ ↦ X (-τ)) (fun τ ↦ Ptraj (-τ)) := by
      refine ⟨by simpa using h.1, by simpa using h.2.1, fun τ ↦ ?_⟩
      have hXeq : (-1 : ℝ) • (fun i ↦ Ptraj (-τ) i / m) = fun i ↦ Ptraj (-τ) i / (-m) := by
        funext i; simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hdX := (h.2.2 (-τ)).1.scomp τ (hasDerivAt_neg τ)
      rw [hXeq] at hdX
      have hPeq : (-1 : ℝ) • linearLorentzForce2D e m Ex Ey B₀ B₁ (Ptraj (-τ)) (X (-τ)) =
          linearLorentzForce2D e (-m) (-Ex) (-Ey) B₀ B₁ (Ptraj (-τ)) (X (-τ)) := by
        funext i; fin_cases i <;>
          simp [Pi.smul_apply, smul_eq_mul, linearLorentzForce2D_apply, linearMagneticScalar_def]
        all_goals ring
      have hdP := (h.2.2 (-τ)).2.scomp τ (hasDerivAt_neg τ)
      rw [hPeq] at hdP
      exact ⟨hdX, hdP⟩
    simpa using eq_on_Icc_of_isAccelTrajectory (hneg h₁) (hneg h₂) ht' ⟨ht', le_rfl⟩

end AcceleratedTrajectories

/-! ### 2. Chain Rule Along Accelerated Trajectories and Quantum-Only Volterra Equation -/

section AcceleratedVolterra

private lemma fderiv_prod_snd_left_apply {H : ℝ × Vec2 × Vec2 → ℂ} {t' : ℝ} {P' x' v : Vec2}
    (hH : DifferentiableAt ℝ H (t', P', x')) :
    fderiv ℝ (fun p : Vec2 ↦ H (t', p, x')) P' v = fderiv ℝ H (t', P', x') (0, v, 0) := by
  let D : Vec2 →L[ℝ] ℝ × Vec2 × Vec2 :=
    ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ Vec2) 0)
  have hcomp : HasFDerivAt (fun p : Vec2 ↦ H (t', p, x')) ((fderiv ℝ H (t', P', x')).comp D) P' :=
    hH.hasFDerivAt.comp P'
      ((hasFDerivAt_const t' P').prodMk ((hasFDerivAt_id P').prodMk (hasFDerivAt_const x' P')))
  rw [hcomp.fderiv]; rfl

private lemma fderiv_prod_snd_right_apply {H : ℝ × Vec2 × Vec2 → ℂ} {t' : ℝ} {P' x' v : Vec2}
    (hH : DifferentiableAt ℝ H (t', P', x')) :
    fderiv ℝ (fun y : Vec2 ↦ H (t', P', y)) x' v = fderiv ℝ H (t', P', x') (0, 0, v) := by
  let D : Vec2 →L[ℝ] ℝ × Vec2 × Vec2 :=
    ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ Vec2))
  have hcomp : HasFDerivAt (fun y : Vec2 ↦ H (t', P', y)) ((fderiv ℝ H (t', P', x')).comp D) x' :=
    hH.hasFDerivAt.comp x'
      ((hasFDerivAt_const t' x').prodMk ((hasFDerivAt_const P' x').prodMk (hasFDerivAt_id x')))
  rw [hcomp.fderiv]; rfl

/-- Chain rule along an accelerated trajectory `(X, Ptraj)`: for `C¹` `fw`, differentiating
`s ↦ fw s (Ptraj s) (X s)` equals the classical Wigner--Liouville operator `wignerLiouvilleOp`
evaluated at `(t', Ptraj t', X t')`. -/
theorem hasDerivAt_along_accelTrajectory {e m Ex Ey B₀ B₁ : ℝ} {P x : Vec2} {t : ℝ}
    {X Ptraj : ℝ → Vec2} (htraj : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t X Ptraj)
    {fw : ℝ → Vec2 → Vec2 → ℂ}
    (hfw : ContDiff ℝ 1 (fun q : ℝ × Vec2 × Vec2 ↦ fw q.1 q.2.1 q.2.2)) (t' : ℝ) :
    HasDerivAt (fun s ↦ fw s (Ptraj s) (X s))
      (wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t' (Ptraj t') (X t')) t' := by
  let G : ℝ × Vec2 × Vec2 → ℂ := fun q ↦ fw q.1 q.2.1 q.2.2
  set P' := Ptraj t'; set x' := X t'
  set vX : Vec2 := fun i ↦ P' i / m
  set vP : Vec2 := linearLorentzForce2D e m Ex Ey B₀ B₁ P' x'
  have hG_diff : DifferentiableAt ℝ G (t', P', x') :=
    (hfw.differentiable one_ne_zero) (t', P', x')
  have hcomp : HasDerivAt (fun s ↦ fw s (Ptraj s) (X s))
      (fderiv ℝ G (t', P', x') (1, vP, vX)) t' := by
    change HasDerivAt (G ∘ fun s ↦ (s, Ptraj s, X s)) _ t'
    exact hG_diff.hasFDerivAt.comp_hasDerivAt t'
      ((hasDerivAt_id t').prodMk ((htraj.2.2 t').2.prodMk (htraj.2.2 t').1))
  set L := fderiv ℝ G (t', P', x')
  have hvec : (1, vP, vX) = ((1 : ℝ), (0 : Vec2), (0 : Vec2)) +
      (vX 0 • ((0 : ℝ), (0 : Vec2), Pi.single 0 (1 : ℝ)) +
        vX 1 • ((0 : ℝ), (0 : Vec2), Pi.single 1 (1 : ℝ))) +
      (vP 0 • ((0 : ℝ), Pi.single 0 (1 : ℝ), (0 : Vec2)) +
        vP 1 • ((0 : ℝ), Pi.single 1 (1 : ℝ), (0 : Vec2))) := by
    refine Prod.ext (by simp) (Prod.ext ?_ ?_) <;> ext i <;> fin_cases i <;> simp
  have hL_t : L (1, 0, 0) = deriv (fun u ↦ fw u P' x') t' :=
    (hG_diff.hasFDerivAt.comp_hasDerivAt (l := G) t'
      ((hasDerivAt_id t').prodMk (hasDerivAt_const t' (P', x')))).deriv.symm
  have hL_x (i : Fin 2) : L (0, 0, Pi.single i 1) =
      fderiv ℝ (fun y ↦ fw t' P' y) x' (Pi.single i 1) := (fderiv_prod_snd_right_apply hG_diff).symm
  have hL_p (i : Fin 2) : L (0, Pi.single i 1, 0) =
      fderiv ℝ (fun p ↦ fw t' p x') P' (Pi.single i 1) := (fderiv_prod_snd_left_apply hG_diff).symm
  have hval : L (1, vP, vX) = wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t' P' x' := by
    rw [hvec, L.map_add, L.map_add, L.map_add, L.map_add, L.map_smul, L.map_smul, L.map_smul,
      L.map_smul, hL_t, hL_x 0, hL_x 1, hL_p 0, hL_p 1, wignerLiouvilleOp_def]
    simp only [Fin.sum_univ_two, Fin.isValue, Complex.real_smul, vX, vP]
  rwa [← hval]

/-- **Damped time derivative along an accelerated trajectory (`main.tex:1079-1082`):**
`d/dt' [exp(-∫_{t'}^t γ) fw(t', Ptraj(t'), X(t'))]` equals
`exp(-∫_{t'}^t γ) * (wignerLiouvilleOp + γ fw)`. -/
theorem hasDerivAt_dampingFactor_mul_along_accelTrajectory {γ : ℝ → ℝ} (hγ : Continuous γ)
    {e m Ex Ey B₀ B₁ : ℝ} {P x : Vec2} {t : ℝ} {X Ptraj : ℝ → Vec2}
    (htraj : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t X Ptraj)
    {fw : ℝ → Vec2 → Vec2 → ℂ}
    (hfw : ContDiff ℝ 1 (fun q : ℝ × Vec2 × Vec2 ↦ fw q.1 q.2.1 q.2.2)) (t' : ℝ) :
    HasDerivAt (fun s ↦ (dampingFactor γ s t : ℂ) * fw s (Ptraj s) (X s))
      ((dampingFactor γ t' t : ℂ) *
        (wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t' (Ptraj t') (X t') +
          (γ t' : ℂ) * fw t' (Ptraj t') (X t'))) t' := by
  have hdamp : HasDerivAt (fun s ↦ (dampingFactor γ s t : ℂ))
      (((γ t' * dampingFactor γ t' t : ℝ) : ℂ)) t' :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t' (hasDerivAt_dampingFactor hγ t' t)
  convert hdamp.mul (hasDerivAt_along_accelTrajectory htraj hfw t') using 1
  push_cast; ring

/-- Accelerated-trajectory Volterra integral equation (`main.tex:1079-1082`) for a trajectory
family `(Xtraj, Ptraj)`: the classical Lorentz-force term is absorbed into `(Xtraj, Ptraj)` so
the integral kernel contains only the quantum-magnetic operator `quantumMagneticOp` and `γ`. -/
def IsAcceleratedVolterraSolutionOn (B₁ ℏ e m : ℝ) (γ : ℝ → ℝ) (f₀ : Vec2 → Vec2 → ℂ)
    (Xtraj Ptraj : ℝ → Vec2 → Vec2 → ℝ → Vec2) (T : ℝ)
    (fw : ℝ → Vec2 → Vec2 → ℂ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2,
    fw t P x =
      (dampingFactor γ 0 t : ℂ) * f₀ (Ptraj t P x 0) (Xtraj t P x 0) +
        ∫ t' in (0 : ℝ)..t,
          (dampingFactor γ t' t : ℂ) *
            (quantumMagneticOp B₁ ℏ e m fw t' (Ptraj t P x t') (Xtraj t P x t') +
              (γ t' : ℂ) * fw t' (Ptraj t P x t') (Xtraj t P x t'))

theorem isAcceleratedVolterraSolutionOn_iff (B₁ ℏ e m : ℝ) (γ : ℝ → ℝ) (f₀ : Vec2 → Vec2 → ℂ)
    (Xtraj Ptraj : ℝ → Vec2 → Vec2 → ℝ → Vec2) (T : ℝ)
    (fw : ℝ → Vec2 → Vec2 → ℂ) :
    IsAcceleratedVolterraSolutionOn B₁ ℏ e m γ f₀ Xtraj Ptraj T fw ↔
      ∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2,
        fw t P x =
          (dampingFactor γ 0 t : ℂ) * f₀ (Ptraj t P x 0) (Xtraj t P x 0) +
            ∫ t' in (0 : ℝ)..t,
              (dampingFactor γ t' t : ℂ) *
                (quantumMagneticOp B₁ ℏ e m fw t' (Ptraj t P x t') (Xtraj t P x t') +
                  (γ t' : ℂ) * fw t' (Ptraj t P x t') (Xtraj t P x t')) :=
  Iff.rfl

private lemma continuous_quantumMagneticOp (B₁ ℏ e m : ℝ) {fw : ℝ → Vec2 → Vec2 → ℂ}
    (hfw : ContDiff ℝ 3 (fun q : ℝ × Vec2 × Vec2 ↦ fw q.1 q.2.1 q.2.2)) :
    Continuous (fun q : ℝ × Vec2 × Vec2 ↦ quantumMagneticOp B₁ ℏ e m fw q.1 q.2.1 q.2.2) := by
  let G : ℝ × Vec2 × Vec2 → ℂ := fun q ↦ fw q.1 q.2.1 q.2.2
  have hpart3 (i j k : Fin 2) : Continuous (fun q : ℝ × Vec2 × Vec2 ↦
      fderiv ℝ (fun p : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
        fderiv ℝ (fun y : Vec2 ↦ fw q.1 r y) q.2.2 (Pi.single i 1)) p (Pi.single j 1))
        q.2.1 (Pi.single k 1)) := by
    let G₁ : ℝ × Vec2 × Vec2 → ℂ := fun q ↦ fderiv ℝ G q (0, 0, Pi.single i 1)
    have hG₁ : ContDiff ℝ 2 G₁ := (hfw.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const
    let G₂ : ℝ × Vec2 × Vec2 → ℂ := fun q ↦ fderiv ℝ G₁ q (0, Pi.single j 1, 0)
    have hG₂ : ContDiff ℝ 1 G₂ := (hG₁.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
    have hG₃ : Continuous (fun q ↦ fderiv ℝ G₂ q (0, Pi.single k 1, 0)) :=
      ((hG₂.fderiv_right (m := 0) (by norm_num)).clm_apply contDiff_const).continuous
    refine hG₃.congr fun q ↦ ?_
    have h1 (t : ℝ) (r x : Vec2) :
        fderiv ℝ (fun y : Vec2 ↦ fw t r y) x (Pi.single i 1) = G₁ (t, r, x) :=
      fderiv_prod_snd_right_apply ((hfw.differentiable (by norm_num)) (t, r, x))
    have h2 (t : ℝ) (p x : Vec2) :
        fderiv ℝ (fun r : Vec2 ↦ fderiv ℝ (fun y : Vec2 ↦ fw t r y) x (Pi.single i 1)) p
          (Pi.single j 1) = G₂ (t, p, x) := by
      rw [show (fun r : Vec2 ↦ fderiv ℝ (fun y : Vec2 ↦ fw t r y) x (Pi.single i 1)) =
        fun r ↦ G₁ (t, r, x) from funext fun r ↦ h1 t r x]
      exact fderiv_prod_snd_left_apply ((hG₁.differentiable (by norm_num)) (t, p, x))
    rw [show (fun p : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
        fderiv ℝ (fun y : Vec2 ↦ fw q.1 r y) q.2.2 (Pi.single i 1)) p (Pi.single j 1)) =
      fun p ↦ G₂ (q.1, p, q.2.2) from funext fun p ↦ h2 q.1 p q.2.2]
    exact (fderiv_prod_snd_left_apply ((hG₂.differentiable (by norm_num)) (q.1, q.2.1, q.2.2))).symm
  rw [show (fun q : ℝ × Vec2 × Vec2 ↦ quantumMagneticOp B₁ ℏ e m fw q.1 q.2.1 q.2.2) =
      fun q ↦ ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) *
        (fderiv ℝ (fun p : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
          fderiv ℝ (fun y : Vec2 ↦ fw q.1 r y) q.2.2 (Pi.single 0 1)) p (Pi.single 1 1))
          q.2.1 (Pi.single 1 1) -
         fderiv ℝ (fun p : Vec2 ↦ fderiv ℝ (fun r : Vec2 ↦
          fderiv ℝ (fun y : Vec2 ↦ fw q.1 r y) q.2.2 (Pi.single 1 1)) p (Pi.single 0 1))
          q.2.1 (Pi.single 1 1)) from
    funext fun q ↦ quantumMagneticOp_def B₁ ℏ e m fw q.1 q.2.1 q.2.2]
  exact continuous_const.mul ((hpart3 0 1 1).sub (hpart3 1 0 1))

private lemma continuous_dampingFactor_left {γ : ℝ → ℝ} (hγ : Continuous γ) (t : ℝ) :
    Continuous (fun t' : ℝ ↦ dampingFactor γ t' t) := by
  have heq : (fun t' : ℝ ↦ dampingFactor γ t' t) = fun t' ↦ Real.exp (∫ τ in t..t', γ τ) :=
    funext fun t' ↦ by rw [dampingFactor_def, intervalIntegral.integral_symm, neg_neg]
  rw [heq]
  exact Real.continuous_exp.comp
    (intervalIntegral.continuous_primitive (fun a b ↦ hγ.intervalIntegrable a b) t)

private lemma continuous_quantum_plus_gamma (B₁ ℏ e m Ex Ey B₀ : ℝ) {γ : ℝ → ℝ}
    (hγ : Continuous γ) {P x : Vec2} {t : ℝ} {X Ptraj : ℝ → Vec2}
    (htraj : IsAccelTrajectory e m Ex Ey B₀ B₁ P x t X Ptraj) {fw : ℝ → Vec2 → Vec2 → ℂ}
    (hfw : ContDiff ℝ 3 (fun q : ℝ × Vec2 × Vec2 ↦ fw q.1 q.2.1 q.2.2)) :
    Continuous (fun t' : ℝ ↦
      quantumMagneticOp B₁ ℏ e m fw t' (Ptraj t') (X t') +
        (γ t' : ℂ) * fw t' (Ptraj t') (X t')) := by
  have hpath : Continuous (fun t' : ℝ ↦ (t', Ptraj t', X t')) := continuous_id.prodMk
    ((continuous_iff_continuousAt.mpr fun t' ↦ (htraj.2.2 t').2.continuousAt).prodMk
      (continuous_iff_continuousAt.mpr fun t' ↦ (htraj.2.2 t').1.continuousAt))
  exact ((continuous_quantumMagneticOp B₁ ℏ e m hfw).comp hpath).add
    ((Complex.continuous_ofReal.comp hγ).mul (hfw.continuous.comp hpath))

/-- **Forward PDE-to-integral theorem (`main.tex:1079-1082`):** any `C³` solution `fw` of the
Lorentz-force Wigner equation `lorentzForceWignerEq` with initial state `fw 0 = f₀` satisfies
`IsAcceleratedVolterraSolutionOn` along any family of accelerated trajectories `(Xtraj, Ptraj)`. -/
theorem isAcceleratedVolterraSolutionOn_of_lorentzForceWignerEq (B₁ ℏ e m Ex Ey B₀ : ℝ)
    {γ : ℝ → ℝ} (hγ : Continuous γ) (f₀ : Vec2 → Vec2 → ℂ)
    {Xtraj Ptraj : ℝ → Vec2 → Vec2 → ℝ → Vec2} {T : ℝ} (_hT : 0 < T)
    (htraj : ∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2,
      IsAccelTrajectory e m Ex Ey B₀ B₁ P x t (Xtraj t P x) (Ptraj t P x))
    {fw : ℝ → Vec2 → Vec2 → ℂ}
    (hfw : ContDiff ℝ 3 (fun q : ℝ × Vec2 × Vec2 ↦ fw q.1 q.2.1 q.2.2))
    (hinit : ∀ P x : Vec2, fw 0 P x = f₀ P x)
    (hpde : ∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2,
      lorentzForceWignerEq ℏ e m Ex Ey B₀ B₁ fw t P x) :
    IsAcceleratedVolterraSolutionOn B₁ ℏ e m γ f₀ Xtraj Ptraj T fw := by
  rw [isAcceleratedVolterraSolutionOn_iff]
  intro t ht P x
  have htr := htraj t ht P x
  have hd : ∀ t' ∈ [[(0 : ℝ), t]],
      HasDerivAt (fun s ↦ (dampingFactor γ s t : ℂ) * fw s (Ptraj t P x s) (Xtraj t P x s))
        ((dampingFactor γ t' t : ℂ) *
          (quantumMagneticOp B₁ ℏ e m fw t' (Ptraj t P x t') (Xtraj t P x t') +
            (γ t' : ℂ) * fw t' (Ptraj t P x t') (Xtraj t P x t'))) t' := by
    intro t' ht'
    have ht'_mem : t' ∈ Icc (0 : ℝ) T := by
      rw [uIcc_of_le ht.1] at ht'; exact ⟨ht'.1, ht'.2.trans ht.2⟩
    have h1 := hasDerivAt_dampingFactor_mul_along_accelTrajectory hγ htr
      (hfw.of_le (by norm_num)) t'
    rwa [(lorentzForceWignerEq_iff ℏ e m Ex Ey B₀ B₁ fw t' (Ptraj t P x t')
      (Xtraj t P x t')).mp (hpde t' ht'_mem _ _)] at h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((Complex.continuous_ofReal.comp (continuous_dampingFactor_left hγ t)).mul
      (continuous_quantum_plus_gamma B₁ ℏ e m Ex Ey B₀ hγ htr hfw)).intervalIntegrable 0 t)
  simp only [dampingFactor_self, Complex.ofReal_one, one_mul, htr.1, htr.2.1, hinit] at hftc
  rw [sub_eq_iff_eq_add.mp hftc.symm, add_comm]

/-- **Differential-to-integral equivalence (`main.tex:1079-1082`):** for `C³` `fw` and a
complete family of accelerated trajectories `(Xtraj, Ptraj)` on `[0, T]` (`T > 0`),
`IsAcceleratedVolterraSolutionOn` holds iff `fw 0 = f₀` and `fw` solves `lorentzForceWignerEq`
everywhere on `[0, T]`. -/
theorem isAcceleratedVolterraSolutionOn_iff_pde (B₁ ℏ e m Ex Ey B₀ : ℝ)
    {γ : ℝ → ℝ} (hγ : Continuous γ) (f₀ : Vec2 → Vec2 → ℂ)
    {Xtraj Ptraj : ℝ → Vec2 → Vec2 → ℝ → Vec2} {T : ℝ} (hT : 0 < T)
    (htraj : ∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2,
      IsAccelTrajectory e m Ex Ey B₀ B₁ P x t (Xtraj t P x) (Ptraj t P x))
    {fw : ℝ → Vec2 → Vec2 → ℂ}
    (hfw : ContDiff ℝ 3 (fun q : ℝ × Vec2 × Vec2 ↦ fw q.1 q.2.1 q.2.2)) :
    IsAcceleratedVolterraSolutionOn B₁ ℏ e m γ f₀ Xtraj Ptraj T fw ↔
      (∀ P x : Vec2, fw 0 P x = f₀ P x) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2,
        lorentzForceWignerEq ℏ e m Ex Ey B₀ B₁ fw t P x) := by
  constructor
  · intro hvol
    have hinit : ∀ P x : Vec2, fw 0 P x = f₀ P x := fun P x ↦ by
      have h0 := hvol 0 ⟨le_rfl, hT.le⟩ P x
      simp only [dampingFactor_self, Complex.ofReal_one, one_mul,
        intervalIntegral.integral_same, add_zero] at h0
      have htr0 := htraj 0 ⟨le_rfl, hT.le⟩ P x
      rwa [htr0.1, htr0.2.1] at h0
    refine ⟨hinit, fun t ht P x ↦ ?_⟩
    rw [lorentzForceWignerEq_iff]
    set X := Xtraj t P x; set P_c := Ptraj t P x
    have htr := htraj t ht P x
    have hflow : ∀ s ∈ Icc (0 : ℝ) T, ∀ t' : ℝ,
        Xtraj s (P_c s) (X s) t' = X t' ∧ Ptraj s (P_c s) (X s) t' = P_c t' := fun s hs t' ↦
      eq_of_isAccelTrajectory (htraj s hs (P_c s) (X s)) (isAccelTrajectory_at htr s) t'
    let E : ℝ → ℂ := fun s ↦ (Real.exp (∫ τ in (0 : ℝ)..s, γ τ) : ℂ)
    have hE_mul : ∀ t' s, E s * (dampingFactor γ t' s : ℂ) = E t' := fun t' s ↦ by
      dsimp only [E]; rw [dampingFactor_def, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2
      linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hγ.intervalIntegrable 0 t') (hγ.intervalIntegrable t' s)]
    let G : ℝ → ℂ := fun t' ↦
      E t' * (quantumMagneticOp B₁ ℏ e m fw t' (P_c t') (X t') + (γ t' : ℂ) * fw t' (P_c t') (X t'))
    have hG_cont : Continuous G :=
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (intervalIntegral.continuous_primitive (fun a b ↦ hγ.intervalIntegrable a b) 0))).mul
        (continuous_quantum_plus_gamma B₁ ℏ e m Ex Ey B₀ hγ htr hfw)
    have hΦ_eq : ∀ s ∈ Icc (0 : ℝ) T,
        E s * fw s (P_c s) (X s) = f₀ (P_c 0) (X 0) + ∫ t' in (0 : ℝ)..s, G t' := by
      intro s hs
      have hvs := hvol s hs (P_c s) (X s)
      rw [(hflow s hs 0).1, (hflow s hs 0).2] at hvs
      have hint_eq : ∀ t' ∈ [[(0 : ℝ), s]], (dampingFactor γ t' s : ℂ) *
          (quantumMagneticOp B₁ ℏ e m fw t' (Ptraj s (P_c s) (X s) t')
            (Xtraj s (P_c s) (X s) t') +
            (γ t' : ℂ) * fw t' (Ptraj s (P_c s) (X s) t') (Xtraj s (P_c s) (X s) t')) =
          (dampingFactor γ t' s : ℂ) *
            (quantumMagneticOp B₁ ℏ e m fw t' (P_c t') (X t') +
              (γ t' : ℂ) * fw t' (P_c t') (X t')) := fun t' _ ↦ by
        rw [(hflow s hs t').1, (hflow s hs t').2]
      rw [intervalIntegral.integral_congr hint_eq] at hvs
      have hmul := congrArg (E s * ·) hvs
      rw [mul_add, ← mul_assoc, hE_mul 0 s, show E 0 = 1 by simp [E], one_mul,
        ← intervalIntegral.integral_const_mul] at hmul
      rw [hmul]; congr 1
      exact intervalIntegral.integral_congr fun t' _ ↦ by
        dsimp only [G]; rw [← mul_assoc, hE_mul t' s]
    have hE_deriv : HasDerivAt E (((γ t * Real.exp (∫ τ in (0 : ℝ)..t, γ τ) : ℝ) : ℂ)) t := by
      have hi := intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable 0 t)
        hγ.stronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt
      have hre : HasDerivAt (fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, γ τ))
          (γ t * Real.exp (∫ τ in (0 : ℝ)..t, γ τ)) t := by simpa [mul_comm] using hi.exp
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre
    have hlhs_deriv : HasDerivWithinAt (fun s ↦ E s * fw s (P_c s) (X s))
        (E t * (wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t P x + (γ t : ℂ) * fw t P x))
        (Icc 0 T) t := by
      have hprod := (hE_deriv.mul (hasDerivAt_along_accelTrajectory htr
        (hfw.of_le (by norm_num)) t)).hasDerivWithinAt (s := Icc 0 T)
      rw [htr.1, htr.2.1] at hprod
      convert hprod using 1; dsimp only [E]; push_cast; ring
    have hrhs_deriv' : HasDerivWithinAt (fun s ↦ E s * fw s (P_c s) (X s)) (G t) (Icc 0 T) t :=
      (((intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 t)
        hG_cont.stronglyMeasurable.stronglyMeasurableAtFilter hG_cont.continuousAt).const_add
        (f₀ (P_c 0) (X 0))).hasDerivWithinAt).congr (fun s hs ↦ hΦ_eq s hs) (hΦ_eq t ht)
    have heq_deriv :
        E t * (wignerLiouvilleOp e m Ex Ey B₀ B₁ fw t P x + (γ t : ℂ) * fw t P x) = G t :=
      (hlhs_deriv.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
        (hrhs_deriv'.derivWithin (uniqueDiffOn_Icc hT t ht))
    have hGt : G t = E t * (quantumMagneticOp B₁ ℏ e m fw t P x + (γ t : ℂ) * fw t P x) := by
      dsimp only [G, P_c, X]; rw [htr.1, htr.2.1]
    rw [hGt] at heq_deriv
    exact add_right_cancel (mul_left_cancel₀ (by simp [E]) heq_deriv)
  · rintro ⟨hinit, hpde⟩
    exact isAcceleratedVolterraSolutionOn_of_lorentzForceWignerEq B₁ ℏ e m Ex Ey B₀ hγ f₀ hT
      htraj hfw hinit hpde

/-- Semi-discrete quantum-magnetic finite-difference operator on continuous phase-space
coordinates `(P, x)` for the accelerated-trajectory Volterra kernel (`main.tex:1080-1082`). Unlike
`discreteSemiLocalOp`, the classical force term `F · ∇_P f_w` is absent because it is absorbed
into the accelerated trajectories, leaving only the third-order quantum-magnetic finite-difference
operator plus `γ₀ f(P, x)`. -/
def quantumMagneticSemiDiscreteOp (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (γ₀ : ℝ)
    (f : Vec2 → Vec2 → ℂ) (P x : Vec2) : ℂ :=
  let ePx : Vec2 := ![ΔP 0, 0]
  let ePy : Vec2 := ![0, ΔP 1]
  let fdY (q y : Vec2) := (f (q + ePy) y - f (q - ePy) y) / ((2 * ΔP 1 : ℝ) : ℂ)
  let fdYY (y : Vec2) := (f (P + ePy) y - 2 * f P y + f (P - ePy) y) / (((ΔP 1) ^ 2 : ℝ) : ℂ)
  let fd3a := (fdYY (shiftVec2 x vecUnitX (Δx 0)) - fdYY (shiftVec2 x vecUnitX (-(Δx 0)))) /
    ((2 * Δx 0 : ℝ) : ℂ)
  let fd3b := ((fdY (P + ePx) (shiftVec2 x vecUnitY (Δx 1)) -
      fdY (P - ePx) (shiftVec2 x vecUnitY (Δx 1))) -
    (fdY (P + ePx) (shiftVec2 x vecUnitY (-(Δx 1))) -
      fdY (P - ePx) (shiftVec2 x vecUnitY (-(Δx 1))))) / ((4 * ΔP 0 * Δx 1 : ℝ) : ℂ)
  ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) * (fd3a - fd3b) + (γ₀ : ℂ) * f P x

theorem quantumMagneticSemiDiscreteOp_def (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (γ₀ : ℝ)
    (f : Vec2 → Vec2 → ℂ) (P x : Vec2) :
    quantumMagneticSemiDiscreteOp B₁ ℏ e m ΔP Δx γ₀ f P x =
      let ePx : Vec2 := ![ΔP 0, 0]
      let ePy : Vec2 := ![0, ΔP 1]
      let fdY (q y : Vec2) := (f (q + ePy) y - f (q - ePy) y) / ((2 * ΔP 1 : ℝ) : ℂ)
      let fdYY (y : Vec2) :=
        (f (P + ePy) y - 2 * f P y + f (P - ePy) y) / (((ΔP 1) ^ 2 : ℝ) : ℂ)
      let fd3a := (fdYY (shiftVec2 x vecUnitX (Δx 0)) - fdYY (shiftVec2 x vecUnitX (-(Δx 0)))) /
        ((2 * Δx 0 : ℝ) : ℂ)
      let fd3b := ((fdY (P + ePx) (shiftVec2 x vecUnitY (Δx 1)) -
          fdY (P - ePx) (shiftVec2 x vecUnitY (Δx 1))) -
        (fdY (P + ePx) (shiftVec2 x vecUnitY (-(Δx 1))) -
          fdY (P - ePx) (shiftVec2 x vecUnitY (-(Δx 1))))) / ((4 * ΔP 0 * Δx 1 : ℝ) : ℂ)
      ((B₁ * ℏ ^ 2 * e / (12 * m) : ℝ) : ℂ) * (fd3a - fd3b) + (γ₀ : ℂ) * f P x := by
  rw [quantumMagneticSemiDiscreteOp]

/-- In a homogeneous magnetic field (`B₁ = 0`), `quantumMagneticSemiDiscreteOp` reduces purely to
`(γ₀ : ℂ) * f P x`. -/
@[simp] theorem quantumMagneticSemiDiscreteOp_homogeneousMagnetic (ℏ e m : ℝ) (ΔP Δx : Vec2)
    (γ₀ : ℝ) (f : Vec2 → Vec2 → ℂ) (P x : Vec2) :
    quantumMagneticSemiDiscreteOp 0 ℏ e m ΔP Δx γ₀ f P x = (γ₀ : ℂ) * f P x := by
  simp [quantumMagneticSemiDiscreteOp_def]

private lemma modeUnitX_eq : modeUnitX = ![1, 0] := by
  have hmem : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 := eventually_mem_nhdsWithin
  have h0 : modeUnitX 0 = 1 := by
    let g : Vec2 → Vec2 → ℝ := fun P _ ↦ P 0
    have hd : HasDerivAt (fun s : ℝ ↦ g ![(0 : Vec2) 0 + s, (0 : Vec2) 1] 0) 1 0 := by
      simpa [g] using (hasDerivAt_id (0 : ℝ)).const_add (0 : ℝ)
    have hev : (fun h ↦ fdMomentumX ![h, 1] (sampleOnMomentumGrid ![h, 1] 0 g) 0 0) =ᶠ[𝓝[≠] 0]
        fun _ ↦ (modeUnitX 0 : ℝ) := hmem.mono fun h hh ↦ by
      dsimp only; rw [fdMomentumX_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def]
      simp [g]; field_simp [hh]; ring
    exact_mod_cast tendsto_nhds_unique tendsto_const_nhds
      ((tendsto_fdMomentumX (g := g) (P := 0) (x := 0) 1 hd).congr' hev)
  have h1 : modeUnitX 1 = 0 := by
    let g : Vec2 → Vec2 → ℝ := fun P _ ↦ P 1
    have hd : HasDerivAt (fun s : ℝ ↦ g ![(0 : Vec2) 0 + s, (0 : Vec2) 1] 0) 0 0 := by
      simpa [g] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have ht : Tendsto (fun h ↦ fdMomentumX ![h, 1] (sampleOnMomentumGrid ![h, 1] 0 g) 0 0 * h)
        (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_fdMomentumX (g := g) (P := 0) (x := 0) 1 hd).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hev : (fun h ↦ fdMomentumX ![h, 1] (sampleOnMomentumGrid ![h, 1] 0 g) 0 0 * h)
        =ᶠ[𝓝[≠] 0] fun _ ↦ (modeUnitX 1 : ℝ) := hmem.mono fun h hh ↦ by
      dsimp only; rw [fdMomentumX_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def]
      simp [g]; field_simp [hh]; ring
    exact_mod_cast tendsto_nhds_unique tendsto_const_nhds (ht.congr' hev)
  ext i; fin_cases i <;> simp [h0, h1]

private lemma modeUnitY_eq : modeUnitY = ![0, 1] := by
  have hmem : ∀ᶠ h : ℝ in 𝓝[≠] 0, h ≠ 0 := eventually_mem_nhdsWithin
  have h1 : modeUnitY 1 = 1 := by
    let g : Vec2 → Vec2 → ℝ := fun P _ ↦ P 1
    have hd : HasDerivAt (fun s : ℝ ↦ g ![(0 : Vec2) 0, (0 : Vec2) 1 + s] 0) 1 0 := by
      simpa [g] using (hasDerivAt_id (0 : ℝ)).const_add (0 : ℝ)
    have hev : (fun h ↦ fdMomentumY ![1, h] (sampleOnMomentumGrid ![1, h] 0 g) 0 0) =ᶠ[𝓝[≠] 0]
        fun _ ↦ (modeUnitY 1 : ℝ) := hmem.mono fun h hh ↦ by
      dsimp only; rw [fdMomentumY_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def]
      simp [g]; field_simp [hh]; ring
    exact_mod_cast tendsto_nhds_unique tendsto_const_nhds
      ((tendsto_fdMomentumY (g := g) (P := 0) (x := 0) 1 hd).congr' hev)
  have h0 : modeUnitY 0 = 0 := by
    let g : Vec2 → Vec2 → ℝ := fun P _ ↦ P 0
    have hd : HasDerivAt (fun s : ℝ ↦ g ![(0 : Vec2) 0, (0 : Vec2) 1 + s] 0) 0 0 := by
      simpa [g] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have ht : Tendsto (fun h ↦ fdMomentumY ![1, h] (sampleOnMomentumGrid ![1, h] 0 g) 0 0 * h)
        (𝓝[≠] 0) (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_fdMomentumY (g := g) (P := 0) (x := 0) 1 hd).mul
        (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hev : (fun h ↦ fdMomentumY ![1, h] (sampleOnMomentumGrid ![1, h] 0 g) 0 0 * h)
        =ᶠ[𝓝[≠] 0] fun _ ↦ (modeUnitY 0 : ℝ) := hmem.mono fun h hh ↦ by
      dsimp only; rw [fdMomentumY_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def]
      simp [g]; field_simp [hh]; ring
    exact_mod_cast tendsto_nhds_unique tendsto_const_nhds (ht.congr' hev)
  ext i; fin_cases i <;> simp [h0, h1]

private lemma discreteMomentum2D_add (ℏ : ℝ) (L : Vec2) (N M : Mode2) :
    discreteMomentum2D ℏ L (N + M) =
      fun i ↦ discreteMomentum2D ℏ L N i + (M i : ℝ) * discreteMomentumStep2D ℏ L i := by
  ext i; simp [discreteMomentum2D_def, add_mul]

private lemma discreteMomentum2D_sub (ℏ : ℝ) (L : Vec2) (N M : Mode2) :
    discreteMomentum2D ℏ L (N - M) =
      fun i ↦ discreteMomentum2D ℏ L N i - (M i : ℝ) * discreteMomentumStep2D ℏ L i := by
  ext i; simp [discreteMomentum2D_def, sub_mul]

/-- Restriction of `quantumMagneticSemiDiscreteOp` to the discrete momentum grid
`P_M = discreteMomentum2D ℏ L M` with step `ΔP = discreteMomentumStep2D ℏ L` coincides with
`discreteSemiLocalOpℂ` at zero force `F = 0`. -/
theorem quantumMagneticSemiDiscreteOp_eq_discreteSemiLocalOpℂ_zero_force (B₁ ℏ e m : ℝ)
    (L Δx : Vec2) (γ₀ : ℝ) (f : Vec2 → Vec2 → ℂ) (M : Mode2) (x : Vec2) :
    quantumMagneticSemiDiscreteOp B₁ ℏ e m (discreteMomentumStep2D ℏ L) Δx γ₀ f
        (discreteMomentum2D ℏ L M) x =
      discreteSemiLocalOpℂ B₁ ℏ e m (discreteMomentumStep2D ℏ L) Δx (fun _ _ ↦ 0) γ₀
        (fun N y ↦ f (discreteMomentum2D ℏ L N) y) M x := by
  have hpx (N : Mode2) : discreteMomentum2D ℏ L N + ![discreteMomentumStep2D ℏ L 0, 0] =
      discreteMomentum2D ℏ L (N + modeUnitX) := by
    rw [discreteMomentum2D_add]; ext i; fin_cases i <;> simp [modeUnitX_eq]
  have hmx (N : Mode2) : discreteMomentum2D ℏ L N - ![discreteMomentumStep2D ℏ L 0, 0] =
      discreteMomentum2D ℏ L (N - modeUnitX) := by
    rw [discreteMomentum2D_sub]; ext i; fin_cases i <;> simp [modeUnitX_eq]
  have hpy (N : Mode2) : discreteMomentum2D ℏ L N + ![0, discreteMomentumStep2D ℏ L 1] =
      discreteMomentum2D ℏ L (N + modeUnitY) := by
    rw [discreteMomentum2D_add]; ext i; fin_cases i <;> simp [modeUnitY_eq]
  have hmy (N : Mode2) : discreteMomentum2D ℏ L N - ![0, discreteMomentumStep2D ℏ L 1] =
      discreteMomentum2D ℏ L (N - modeUnitY) := by
    rw [discreteMomentum2D_sub]; ext i; fin_cases i <;> simp [modeUnitY_eq]
  rw [quantumMagneticSemiDiscreteOp_def, discreteSemiLocalOpℂ_def]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, hpx, hmx, hpy, hmy]

/-- **Homogeneous magnetic field reduction (`B₁ = 0`):** along accelerated trajectories,
`quantumMagneticOp` vanishes identically so `IsAcceleratedVolterraSolutionOn` reduces to pure
damped transport along `(Xtraj, Ptraj)`, and when `γ = 0` to exact conservation
`fw t P x = f₀ (Ptraj t P x 0) (Xtraj t P x 0)`. -/
theorem isAcceleratedVolterraSolutionOn_homogeneousMagnetic (ℏ e m : ℝ) (γ : ℝ → ℝ)
    (f₀ : Vec2 → Vec2 → ℂ) (Xtraj Ptraj : ℝ → Vec2 → Vec2 → ℝ → Vec2) (T : ℝ)
    (fw : ℝ → Vec2 → Vec2 → ℂ) :
    (IsAcceleratedVolterraSolutionOn 0 ℏ e m γ f₀ Xtraj Ptraj T fw ↔
      ∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2,
        fw t P x = (dampingFactor γ 0 t : ℂ) * f₀ (Ptraj t P x 0) (Xtraj t P x 0) +
          ∫ t' in (0 : ℝ)..t, (dampingFactor γ t' t : ℂ) *
            ((γ t' : ℂ) * fw t' (Ptraj t P x t') (Xtraj t P x t'))) ∧
    (IsAcceleratedVolterraSolutionOn 0 ℏ e m (fun _ ↦ 0) f₀ Xtraj Ptraj T fw ↔
      ∀ t ∈ Icc (0 : ℝ) T, ∀ P x : Vec2, fw t P x = f₀ (Ptraj t P x 0) (Xtraj t P x 0)) := by
  have hqm0 : ∀ t' P' x', quantumMagneticOp 0 ℏ e m fw t' P' x' = 0 :=
    fun t' P' x' ↦ by simp [quantumMagneticOp_def]
  exact ⟨by simp [isAcceleratedVolterraSolutionOn_iff, hqm0],
    by simp [isAcceleratedVolterraSolutionOn_iff, hqm0, dampingFactor_def]⟩

end AcceleratedVolterra

/-! ### 3. Cyclotron Circular-Orbit Witness (`Ex = Ey = 0, B₁ = 0`) -/

section CyclotronWitness

/-- Planar cyclotron momentum trajectory rotating at angular frequency `e * B₀ / m` and
passing through `P` at time `t`. -/
def cyclotronTrajectoryMom (e m B₀ : ℝ) (P : Vec2) (t t' : ℝ) : Vec2 :=
  let freq := e * B₀ / m
  ![P 0 * Real.cos (freq * (t' - t)) + P 1 * Real.sin (freq * (t' - t)),
    -P 0 * Real.sin (freq * (t' - t)) + P 1 * Real.cos (freq * (t' - t))]

theorem cyclotronTrajectoryMom_def (e m B₀ : ℝ) (P : Vec2) (t t' : ℝ) :
    cyclotronTrajectoryMom e m B₀ P t t' =
      let freq := e * B₀ / m
      ![P 0 * Real.cos (freq * (t' - t)) + P 1 * Real.sin (freq * (t' - t)),
        -P 0 * Real.sin (freq * (t' - t)) + P 1 * Real.cos (freq * (t' - t))] := by
  rw [cyclotronTrajectoryMom]

/-- Planar cyclotron spatial position trajectory passing through `x` at time `t` with tangent
velocity `cyclotronTrajectoryMom / m`. -/
def cyclotronTrajectoryPos (e m B₀ : ℝ) (P x : Vec2) (t t' : ℝ) : Vec2 :=
  let freq := e * B₀ / m
  ![x 0 + (P 0 * Real.sin (freq * (t' - t)) + P 1 * (1 - Real.cos (freq * (t' - t)))) / (e * B₀),
    x 1 + (-P 0 * (1 - Real.cos (freq * (t' - t))) + P 1 * Real.sin (freq * (t' - t))) / (e * B₀)]

theorem cyclotronTrajectoryPos_def (e m B₀ : ℝ) (P x : Vec2) (t t' : ℝ) :
    cyclotronTrajectoryPos e m B₀ P x t t' =
      let freq := e * B₀ / m
      ![x 0 + (P 0 * Real.sin (freq * (t' - t)) + P 1 * (1 - Real.cos (freq * (t' - t)))) /
          (e * B₀),
        x 1 + (-P 0 * (1 - Real.cos (freq * (t' - t))) + P 1 * Real.sin (freq * (t' - t))) /
          (e * B₀)] := by
  rw [cyclotronTrajectoryPos]

@[simp] theorem cyclotronTrajectoryMom_self (e m B₀ : ℝ) (P : Vec2) (t : ℝ) :
    cyclotronTrajectoryMom e m B₀ P t t = P := by
  ext i; fin_cases i <;> simp [cyclotronTrajectoryMom_def]

@[simp] theorem cyclotronTrajectoryPos_self (e m B₀ : ℝ) (P x : Vec2) (t : ℝ) :
    cyclotronTrajectoryPos e m B₀ P x t t = x := by
  ext i; fin_cases i <;> simp [cyclotronTrajectoryPos_def]

/-- In a nonzero homogeneous magnetic field (`e ≠ 0`, `B₀ ≠ 0`, `m ≠ 0`) with zero electric
field, `(cyclotronTrajectoryPos, cyclotronTrajectoryMom)` is an exact accelerated trajectory
satisfying `IsAccelTrajectory`. -/
theorem isAccelTrajectory_cyclotron {e m B₀ : ℝ} (he : e ≠ 0) (hm : m ≠ 0) (hB₀ : B₀ ≠ 0)
    (P x : Vec2) (t : ℝ) :
    IsAccelTrajectory e m 0 0 B₀ 0 P x t
      (cyclotronTrajectoryPos e m B₀ P x t) (cyclotronTrajectoryMom e m B₀ P t) := by
  refine ⟨cyclotronTrajectoryPos_self e m B₀ P x t,
    cyclotronTrajectoryMom_self e m B₀ P t, fun t' ↦ ?_⟩
  set freq := e * B₀ / m
  have hθ : HasDerivAt (fun u ↦ freq * (u - t)) freq t' := by
    simpa using ((hasDerivAt_id t').sub_const t).const_mul freq
  have hcos := hθ.cos; have hsin := hθ.sin
  have hdX : HasDerivAt (cyclotronTrajectoryPos e m B₀ P x t)
      (fun i ↦ cyclotronTrajectoryMom e m B₀ P t t' i / m) t' := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · change HasDerivAt (fun u ↦ cyclotronTrajectoryPos e m B₀ P x t u 0) _ t'
      rw [show (fun u ↦ cyclotronTrajectoryPos e m B₀ P x t u 0) = fun u ↦ x 0 + (P 0 * Real.sin
        (freq * (u - t)) + P 1 * (1 - Real.cos (freq * (u - t)))) / (e * B₀) from
        (funext fun u ↦ by simp [cyclotronTrajectoryPos_def, freq])]
      convert (((hsin.const_mul (P 0)).add
        (((hasDerivAt_const t' (1 : ℝ)).sub hcos).const_mul (P 1))).div_const
        (e * B₀)).const_add (x 0) using 1
      simp [cyclotronTrajectoryMom_def, freq]; field_simp [he, hm, hB₀]
    · change HasDerivAt (fun u ↦ cyclotronTrajectoryPos e m B₀ P x t u 1) _ t'
      rw [show (fun u ↦ cyclotronTrajectoryPos e m B₀ P x t u 1) = fun u ↦ x 1 + (-P 0 *
        (1 - Real.cos (freq * (u - t))) + P 1 * Real.sin (freq * (u - t))) / (e * B₀) from
        (funext fun u ↦ by simp [cyclotronTrajectoryPos_def, freq])]
      convert (((((hasDerivAt_const t' (1 : ℝ)).sub hcos).const_mul (-P 0)).add
        (hsin.const_mul (P 1))).div_const (e * B₀)).const_add (x 1) using 1
      simp [cyclotronTrajectoryMom_def, freq]; field_simp [he, hm, hB₀]
  have hdP : HasDerivAt (cyclotronTrajectoryMom e m B₀ P t)
      (linearLorentzForce2D e m 0 0 B₀ 0
        (cyclotronTrajectoryMom e m B₀ P t t') (cyclotronTrajectoryPos e m B₀ P x t t')) t' := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_; fin_cases i
    · change HasDerivAt (fun u ↦ cyclotronTrajectoryMom e m B₀ P t u 0) _ t'
      rw [show (fun u ↦ cyclotronTrajectoryMom e m B₀ P t u 0) = fun u ↦ P 0 * Real.cos
        (freq * (u - t)) + P 1 * Real.sin (freq * (u - t)) from
        (funext fun u ↦ by simp [cyclotronTrajectoryMom_def, freq])]
      convert (hcos.const_mul (P 0)).add (hsin.const_mul (P 1)) using 1
      simp [linearLorentzForce2D_apply, linearMagneticScalar_def, cyclotronTrajectoryMom_def, freq]
      ring
    · change HasDerivAt (fun u ↦ cyclotronTrajectoryMom e m B₀ P t u 1) _ t'
      rw [show (fun u ↦ cyclotronTrajectoryMom e m B₀ P t u 1) = fun u ↦ -P 0 * Real.sin
        (freq * (u - t)) + P 1 * Real.cos (freq * (u - t)) from
        (funext fun u ↦ by simp [cyclotronTrajectoryMom_def, freq])]
      convert (hsin.const_mul (-P 0)).add (hcos.const_mul (P 1)) using 1
      simp [linearLorentzForce2D_apply, linearMagneticScalar_def, cyclotronTrajectoryMom_def, freq]
      ring
  exact ⟨hdX, hdP⟩

/-- Conservation of kinetic momentum magnitude squared along a cyclotron trajectory:
`Ptraj(t')₀² + Ptraj(t')₁² = P₀² + P₁²`. -/
theorem cyclotron_speed_sq_preserved (e m B₀ : ℝ) (P : Vec2) (t t' : ℝ) :
    cyclotronTrajectoryMom e m B₀ P t t' 0 ^ 2 +
        cyclotronTrajectoryMom e m B₀ P t t' 1 ^ 2 = P 0 ^ 2 + P 1 ^ 2 := by
  rw [cyclotronTrajectoryMom_def]; set θ := e * B₀ / m * (t' - t)
  calc (P 0 * Real.cos θ + P 1 * Real.sin θ) ^ 2 + (-P 0 * Real.sin θ + P 1 * Real.cos θ) ^ 2
      = (P 0 ^ 2 + P 1 ^ 2) * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = P 0 ^ 2 + P 1 ^ 2 := by rw [Real.sin_sq_add_cos_sq θ, mul_one]

/-- Intended-domain non-vacuity witness for Section IV accelerated trajectories: in a
homogeneous magnetic field (`e ≠ 0, m ≠ 0, B₀ ≠ 0, B₁ = 0, Ex = Ey = 0`) with initial momentum
`P = ![1, 0]` and position `x = 0` at `t = 0`, the cyclotron orbit satisfies `IsAccelTrajectory`,
preserves `|P|² = 1`, and produces nontrivial momentum reversal and spatial displacement at
`t₁ = π / (e * B₀ / m)`. -/
theorem exists_nontrivial_cyclotron_witness {e m B₀ : ℝ} (he : e ≠ 0) (hm : m ≠ 0)
    (hB₀ : B₀ ≠ 0) :
    let P : Vec2 := ![1, 0]
    let x : Vec2 := 0
    let X := cyclotronTrajectoryPos e m B₀ P x 0
    let Ptraj := cyclotronTrajectoryMom e m B₀ P 0
    let t₁ := Real.pi / (e * B₀ / m)
    IsAccelTrajectory e m 0 0 B₀ 0 P x 0 X Ptraj ∧
      (∀ t', Ptraj t' 0 ^ 2 + Ptraj t' 1 ^ 2 = P 0 ^ 2 + P 1 ^ 2) ∧
      Ptraj t₁ ≠ P ∧ X t₁ ≠ x := by
  intro P x X Ptraj t₁
  have hfreq : e * B₀ / m ≠ 0 := div_ne_zero (mul_ne_zero he hB₀) hm
  have hθ : e * B₀ / m * (t₁ - 0) = Real.pi := by simp [t₁, mul_div_cancel₀ _ hfreq]
  refine ⟨isAccelTrajectory_cyclotron he hm hB₀ P x 0,
    fun t' ↦ cyclotron_speed_sq_preserved e m B₀ P 0 t', ?_, ?_⟩
  · intro hEq; have h0 := congrFun hEq 0
    have hval : Ptraj t₁ 0 = -1 := by
      dsimp only [Ptraj]; rw [cyclotronTrajectoryMom_def]; dsimp only; rw [hθ]; simp [P]
    rw [hval] at h0; norm_num [P] at h0
  · intro hEq; have h1 := congrFun hEq 1
    have hval : X t₁ 1 = -2 / (e * B₀) := by
      dsimp only [X]; rw [cyclotronTrajectoryPos_def]; dsimp only; rw [hθ]; simp [x, P]; ring
    rw [hval] at h1; simp only [x, Pi.zero_apply] at h1
    exact div_ne_zero (by norm_num) (mul_ne_zero he hB₀) h1

end CyclotronWitness

end Papers.arxiv_2208_09208
