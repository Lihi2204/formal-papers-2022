/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail Nedjalkov, Mauro Ballicchia, Robert
   Kosik, Josef Weinbub, "Gauge-Invariant Semi-Discrete Wigner Theory", arXiv:2208.09208 (v3),
   https://arxiv.org/abs/2208.09208, DOI: https://doi.org/10.1103/PhysRevA.106.052213. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09208.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Integral Representation, Stencils, and Free-Streaming Trajectories

This module formalizes Section III.C up to Eq. (27) of
*Gauge-Invariant Semi-Discrete Wigner Theory* (`arXiv:2208.09208v3`, Phys. Rev. A 106, 052213
(2022)) under standard Lean axioms. Global Volterra Neumann series solvability, canonical
`PaperLib.Analysis.IntegralEquation.Volterra` resolvent representation, scattering densities,
and Section IV accelerated trajectories are formalized in `VolterraScattering.lean`.

## Main declarations

* Finite-difference stencils and Section III.C.1 steps (i)–(iv):
  `Papers.arxiv_2208_09208.modeUnitX`, `Papers.arxiv_2208_09208.modeUnitX_def`,
  `Papers.arxiv_2208_09208.modeUnitY`, `Papers.arxiv_2208_09208.modeUnitY_def`,
  `Papers.arxiv_2208_09208.vecUnitX`, `Papers.arxiv_2208_09208.vecUnitX_def`,
  `Papers.arxiv_2208_09208.vecUnitY`, `Papers.arxiv_2208_09208.vecUnitY_def`,
  `Papers.arxiv_2208_09208.shiftVec2`, `Papers.arxiv_2208_09208.fdMomentumX`,
  `Papers.arxiv_2208_09208.fdMomentumY`, `Papers.arxiv_2208_09208.fdMomentumYY`,
  `Papers.arxiv_2208_09208.fdThirdPyyX`, `Papers.arxiv_2208_09208.fdThirdPxPyY`,
  `Papers.arxiv_2208_09208.discreteSemiLocalOp`,
  `Papers.arxiv_2208_09208.sampleOnMomentumGrid`,
  `Papers.arxiv_2208_09208.tendsto_fdMomentumX`,
  `Papers.arxiv_2208_09208.tendsto_fdMomentumY`,
  `Papers.arxiv_2208_09208.tendsto_fdMomentumYY`,
  `Papers.arxiv_2208_09208.tendsto_fdThirdPyyX`,
  `Papers.arxiv_2208_09208.tendsto_fdThirdPxPyY`,
  `Papers.arxiv_2208_09208.erratum4_kronecker_shift_counterexample`,
  `Papers.arxiv_2208_09208.kronecker_shift_repaired_neg`,
  `Papers.arxiv_2208_09208.kronecker_shift_repaired_sub`,
  `Papers.arxiv_2208_09208.semiLocalStencil`,
  `Papers.arxiv_2208_09208.semiLocalStencilWeight`,
  `Papers.arxiv_2208_09208.scaledShift`,
  `Papers.arxiv_2208_09208.discreteSemiLocalOp_eq_kronecker_sum`.
* Free-streaming trajectories Eq. (26), integrating factor, and integral equivalence
  Eq. (27):
  `Papers.arxiv_2208_09208.freeTrajectoryPos`, `Papers.arxiv_2208_09208.dampingFactor`,
  `Papers.arxiv_2208_09208.freeTrajectoryPos_comp`,
  `Papers.arxiv_2208_09208.freeTrajectoryPos_eq_sub_integral`,
  `Papers.arxiv_2208_09208.hasDerivAt_freeTrajectoryPos_coord`,
  `Papers.arxiv_2208_09208.hasDerivAt_freeTrajectoryPos`,
  `Papers.arxiv_2208_09208.dampingFactor_pos`,
  `Papers.arxiv_2208_09208.dampingFactor_mul`,
  `Papers.arxiv_2208_09208.hasDerivAt_dampingFactor`,
  `Papers.arxiv_2208_09208.hasDerivAt_dampingFactor_mul_along_freeTrajectory`,
  `Papers.arxiv_2208_09208.IsFreeVolterraSolutionOn`,
  `Papers.arxiv_2208_09208.isFreeVolterraSolutionOn_iff_pde`.

## Source correspondence

In `main.tex` (`arXiv:2208.09208v3`):
* Section III.C.1: finite-difference stencils, consistency limits, step (iv)
  Kronecker-delta convolution, and Erratum 4 counterexample and repair.
* Section III.C.2, Eq. (26), Eq. (27): free-streaming trajectory,
  integrating-factor identity, and differential-to-integral Volterra equivalence on `[0, T]`.

## Formalization Notes

* Erratum 4 (`main.tex` Section III.C.1 step (iv)): the printed identity
  $f_w(\mathbf{P}_{\mathbf{M}+\mathbf{Q}},\mathbf{x}) = \sum_{\mathbf{m}}
  \delta_{\mathbf{m},\mathbf{Q}} f(\mathbf{P}_{\mathbf{M}-\mathbf{m}},\mathbf{x})$ evaluates to
  $f_w(\mathbf{P}_{\mathbf{M}-\mathbf{Q}},\mathbf{x})$ rather than
  $f_w(\mathbf{P}_{\mathbf{M}+\mathbf{Q}},\mathbf{x})$. Counterexample in
  `erratum4_kronecker_shift_counterexample`; sharp repairs in `kronecker_shift_repaired_neg` and
  `kronecker_shift_repaired_sub`.
-/

public noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped BigOperators Nat Interval

namespace Papers.arxiv_2208_09208

/-! ### 1. Section III.C.1: Finite-Difference Stencils, Consistency, and Erratum 4 -/

section FiniteDifferences

/-- Unit momentum mode step in the $P_x$ direction, `e_0 = (1, 0)`. -/
def modeUnitX : Mode2 := ![1, 0]

/-- Definitional equation for `modeUnitX`. -/
theorem modeUnitX_def : modeUnitX = ![1, 0] := by rw [modeUnitX]

/-- Unit momentum mode step in the $P_y$ direction, `e_1 = (0, 1)`. -/
def modeUnitY : Mode2 := ![0, 1]

/-- Definitional equation for `modeUnitY`. -/
theorem modeUnitY_def : modeUnitY = ![0, 1] := by rw [modeUnitY]

/-- Unit spatial vector in the $x$ direction, `e_0 = (1, 0)`. -/
def vecUnitX : Vec2 := ![1, 0]

/-- Definitional equation for `vecUnitX`. -/
theorem vecUnitX_def : vecUnitX = ![1, 0] := by rw [vecUnitX]

/-- Unit spatial vector in the $y$ direction, `e_1 = (0, 1)`. -/
def vecUnitY : Vec2 := ![0, 1]

/-- Definitional equation for `vecUnitY`. -/
theorem vecUnitY_def : vecUnitY = ![0, 1] := by rw [vecUnitY]

/-- Spatial shift `x + δ • v` in `Vec2`. -/
def shiftVec2 (x v : Vec2) (δ : ℝ) : Vec2 :=
  fun i ↦ x i + δ * v i

@[simp] theorem shiftVec2_apply (x v : Vec2) (δ : ℝ) (i : Fin 2) :
    shiftVec2 x v δ i = x i + δ * v i := by
  rw [shiftVec2]

@[simp] theorem shiftVec2_zero (x v : Vec2) : shiftVec2 x v 0 = x := by
  ext i; simp

/-- Central first finite difference in $P_x$: `(f(M + e_0, x) - f(M - e_0, x)) / (2 ΔP_x)`. -/
def fdMomentumX (ΔP : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  (f (M + modeUnitX) x - f (M - modeUnitX) x) / (2 * ΔP 0)

theorem fdMomentumX_def (ΔP : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    fdMomentumX ΔP f M x = (f (M + modeUnitX) x - f (M - modeUnitX) x) / (2 * ΔP 0) := by
  rw [fdMomentumX]

/-- Central first finite difference in $P_y$: `(f(M + e_1, x) - f(M - e_1, x)) / (2 ΔP_y)`. -/
def fdMomentumY (ΔP : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  (f (M + modeUnitY) x - f (M - modeUnitY) x) / (2 * ΔP 1)

theorem fdMomentumY_def (ΔP : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    fdMomentumY ΔP f M x = (f (M + modeUnitY) x - f (M - modeUnitY) x) / (2 * ΔP 1) := by
  rw [fdMomentumY]

/-- Central second finite difference in $P_y$:
`(f(M + e_1, x) - 2 f(M, x) + f(M - e_1, x)) / ΔP_y^2`. -/
def fdMomentumYY (ΔP : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  (f (M + modeUnitY) x - 2 * f M x + f (M - modeUnitY) x) / (ΔP 1) ^ 2

theorem fdMomentumYY_def (ΔP : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    fdMomentumYY ΔP f M x =
      (f (M + modeUnitY) x - 2 * f M x + f (M - modeUnitY) x) / (ΔP 1) ^ 2 := by
  rw [fdMomentumYY]

/-- Mixed third-order central finite difference `Δ³ f / (ΔP_y² Δx)` appearing in Eq. (27). -/
def fdThirdPyyX (ΔP Δx : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  (fdMomentumYY ΔP f M (shiftVec2 x vecUnitX (Δx 0)) -
    fdMomentumYY ΔP f M (shiftVec2 x vecUnitX (-(Δx 0)))) / (2 * Δx 0)

theorem fdThirdPyyX_def (ΔP Δx : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    fdThirdPyyX ΔP Δx f M x =
      (fdMomentumYY ΔP f M (shiftVec2 x vecUnitX (Δx 0)) -
        fdMomentumYY ΔP f M (shiftVec2 x vecUnitX (-(Δx 0)))) / (2 * Δx 0) := by
  rw [fdThirdPyyX]

/-- Mixed third-order central finite difference `Δ³ f / (ΔP_x ΔP_y Δy)` appearing in
Eq. (27). -/
def fdThirdPxPyY (ΔP Δx : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  ((fdMomentumY ΔP f (M + modeUnitX) (shiftVec2 x vecUnitY (Δx 1)) -
      fdMomentumY ΔP f (M - modeUnitX) (shiftVec2 x vecUnitY (Δx 1))) -
    (fdMomentumY ΔP f (M + modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))) -
      fdMomentumY ΔP f (M - modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))))) /
    (4 * ΔP 0 * Δx 1)

theorem fdThirdPxPyY_def (ΔP Δx : Vec2) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    fdThirdPxPyY ΔP Δx f M x =
      ((fdMomentumY ΔP f (M + modeUnitX) (shiftVec2 x vecUnitY (Δx 1)) -
          fdMomentumY ΔP f (M - modeUnitX) (shiftVec2 x vecUnitY (Δx 1))) -
        (fdMomentumY ΔP f (M + modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))) -
          fdMomentumY ΔP f (M - modeUnitX) (shiftVec2 x vecUnitY (-(Δx 1))))) /
        (4 * ΔP 0 * Δx 1) := by
  rw [fdThirdPxPyY]

/-- Full semi-local finite-difference bracket operator in Eq. (27):
`(B₁ ℏ² e / (12 m)) * (Δ³ f / (ΔP_y² Δx) - Δ³ f / (ΔP_x ΔP_y Δy)) - F · (Δf / ΔP) + γ₀ f`. -/
def discreteSemiLocalOp (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2) (γ₀ : ℝ)
    (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  (B₁ * ℏ ^ 2 * e / (12 * m)) * (fdThirdPyyX ΔP Δx f M x - fdThirdPxPyY ΔP Δx f M x) -
    (F M x 0 * fdMomentumX ΔP f M x + F M x 1 * fdMomentumY ΔP f M x) + γ₀ * f M x

theorem discreteSemiLocalOp_def (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2) (γ₀ : ℝ)
    (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ f M x =
      (B₁ * ℏ ^ 2 * e / (12 * m)) * (fdThirdPyyX ΔP Δx f M x - fdThirdPxPyY ΔP Δx f M x) -
        (F M x 0 * fdMomentumX ΔP f M x + F M x 1 * fdMomentumY ΔP f M x) + γ₀ * f M x := by
  rw [discreteSemiLocalOp]

/-- Sample a continuous phase-space function `g : Vec2 → Vec2 → ℝ` onto the discrete momentum
lattice `P_M = (M_x ΔP_x, M_y ΔP_y)` centered at `P`. -/
def sampleOnMomentumGrid (ΔP P : Vec2) (g : Vec2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) : ℝ :=
  g (fun i ↦ P i + (M i : ℝ) * ΔP i) x

theorem sampleOnMomentumGrid_def (ΔP P : Vec2) (g : Vec2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    sampleOnMomentumGrid ΔP P g M x = g (fun i ↦ P i + (M i : ℝ) * ΔP i) x := by
  rw [sampleOnMomentumGrid]

private lemma tendsto_central_first_diff {g : ℝ → ℝ} {a d : ℝ} (hg : HasDerivAt g d a) :
    Tendsto (fun h : ℝ ↦ (g (a + h) - g (a - h)) / (2 * h)) (𝓝[≠] 0) (𝓝 d) := by
  have h1 : Tendsto (fun h : ℝ ↦ (g (a + h) - g a) / h) (𝓝[≠] 0) (𝓝 d) := by
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hg).congr'
      (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
    dsimp only [smul_eq_mul]
    ring
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun h hh ↦ neg_ne_zero.mpr hh)
  have h2 : Tendsto (fun h : ℝ ↦ (g (a - h) - g a) / (-h)) (𝓝[≠] 0) (𝓝 d) := by
    refine (h1.comp hneg).congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
    dsimp only [Function.comp_def]
    simp_rw [sub_eq_add_neg]
  have havg : Tendsto (fun h : ℝ ↦ ((g (a + h) - g a) / h + (g (a - h) - g a) / (-h)) / 2)
      (𝓝[≠] 0) (𝓝 d) := by
    simpa [add_halves] using (h1.add h2).div_const (2 : ℝ)
  refine havg.congr' (eventually_nhdsWithin_of_forall fun h hh ↦ ?_)
  field_simp [hh]
  ring

private lemma tendsto_central_second_diff {g g' : ℝ → ℝ} {a d₂ : ℝ}
    (h1 : ∀ x, HasDerivAt g (g' x) x) (h2 : HasDerivAt g' d₂ a) :
    Tendsto (fun h : ℝ ↦ (g (a + h) - 2 * g a + g (a - h)) / h ^ 2) (𝓝[≠] 0) (𝓝 d₂) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hslope := Metric.tendsto_nhds.mp (hasDerivAt_iff_tendsto_slope_zero.mp h2) (ε / 2)
    (half_pos hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope ⊢
  obtain ⟨δ, hδ, hball⟩ := hslope
  refine ⟨δ, hδ, fun h hh hne ↦ ?_⟩
  have hh_lt : |h| < δ := by simpa [Real.dist_eq] using hh
  have hne' : h ≠ 0 := hne
  let F : ℝ → ℝ := fun s ↦ g (a + s) - 2 * g a + g (a - s)
  let F' : ℝ → ℝ := fun s ↦ g' (a + s) - g' (a - s)
  have hF_cont : Continuous F := by
    have hg : Continuous g := continuous_iff_continuousAt.mpr fun x ↦ (h1 x).continuousAt
    exact ((hg.comp (continuous_const.add continuous_id)).sub continuous_const).add
      (hg.comp (continuous_const.sub continuous_id))
  have hF : ∀ s : ℝ, HasDerivAt F (F' s) s := fun s ↦ by
    have ha1 : HasDerivAt (fun u : ℝ ↦ g (a + u)) (g' (a + s)) s := by
      have hc := (h1 (a + s)).scomp s ((hasDerivAt_id s).const_add a)
      simpa [Function.comp_def] using hc
    have ha2 : HasDerivAt (fun u : ℝ ↦ g (a - u)) (-g' (a - s)) s := by
      have hc := (h1 (a - s)).scomp s ((hasDerivAt_id s).const_sub a)
      simpa [Function.comp_def] using hc
    have hsub : HasDerivAt (fun s : ℝ ↦ g (a + s) - 2 * g a + g (a - s))
        (g' (a + s) + -g' (a - s)) s := (ha1.sub_const (2 * g a)).add ha2
    simpa [F, F', ← sub_eq_add_neg] using hsub
  have hF0 : F 0 = 0 := by simp [F]; ring
  have hquot : ∃ c : ℝ, |c| < |h| ∧ c ≠ 0 ∧ F h / h ^ 2 = F' c / (2 * c) := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · have hcmvt := exists_ratio_hasDerivAt_eq_ratio_slope F F' hlt
        hF_cont.continuousOn (fun s _ ↦ hF s) (fun s ↦ s ^ 2) (fun s ↦ 2 * s)
        (continuous_pow 2).continuousOn
        (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      obtain ⟨c, hc, heq⟩ := hcmvt
      have hcne : c ≠ 0 := ne_of_lt hc.2
      have hcabs : |c| < |h| := by
        rw [abs_of_neg hc.2, abs_of_neg hlt]; linarith [hc.1]
      have hFsub : F 0 - F h = -F h := by rw [hF0]; ring
      have hratio : F h / h ^ 2 = F' c / (2 * c) := by
        rw [hFsub] at heq
        have h1' : (2 * c) * (-F h) = F' c * ((0 : ℝ) ^ 2 - h ^ 2) := by
          simpa [mul_comm] using heq.symm
        have h2' : F h * (2 * c) = F' c * h ^ 2 := by linarith
        field_simp [hne', hcne]
        linarith
      exact ⟨c, hcabs, hcne, hratio⟩
    · have hcmvt := exists_ratio_hasDerivAt_eq_ratio_slope F F' hgt
        hF_cont.continuousOn (fun s _ ↦ hF s) (fun s ↦ s ^ 2) (fun s ↦ 2 * s)
        (continuous_pow 2).continuousOn
        (fun s _ ↦ by simpa using hasDerivAt_pow 2 s)
      obtain ⟨c, hc, heq⟩ := hcmvt
      have hcne : c ≠ 0 := ne_of_gt hc.1
      have hcabs : |c| < |h| := by
        rw [abs_of_pos hc.1, abs_of_pos hgt]; exact hc.2
      have hFsub : F h - F 0 = F h := by rw [hF0]; ring
      have hratio : F h / h ^ 2 = F' c / (2 * c) := by
        rw [hFsub] at heq
        have h2' : F h * (2 * c) = F' c * h ^ 2 := by
          have : (h ^ 2 - (0 : ℝ) ^ 2) * F' c = F h * (2 * c) := by
            simpa [mul_comm] using heq
          linarith
        field_simp [hne', hcne]
        linarith
      exact ⟨c, hcabs, hcne, hratio⟩
  obtain ⟨c, hcabs, hcne, hratio⟩ := hquot
  have hc_mem : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero]; exact hcabs.trans hh_lt
  have hnc_mem : dist (-c) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg]; exact hcabs.trans hh_lt
  have hb1 := hball hc_mem hcne
  have hb2 := hball hnc_mem (neg_ne_zero.mpr hcne)
  rw [Real.dist_eq] at hb1 hb2 ⊢
  simp only [smul_eq_mul, inv_mul_eq_div] at hb1 hb2
  have hdecomp : F' c / (2 * c) - d₂ =
      (((g' (a + c) - g' a) / c - d₂) + ((g' (a + -c) - g' a) / -c - d₂)) / 2 := by
    dsimp [F']
    have heq1 : a + -c = a - c := by ring
    rw [heq1]
    field_simp [hcne]
    ring
  change |F h / h ^ 2 - d₂| < ε
  rw [hratio, hdecomp]
  calc |(((g' (a + c) - g' a) / c - d₂) + ((g' (a + -c) - g' a) / -c - d₂)) / 2|
      ≤ (|(g' (a + c) - g' a) / c - d₂| + |(g' (a + -c) - g' a) / -c - d₂|) / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ < (ε / 2 + ε / 2) / 2 := by linarith
    _ = ε / 2 := by ring
    _ < ε := half_lt_self hε

/-- Finite-difference consistency for `fdMomentumX` (Section III.C.1 step (iii)): on a function
differentiable in $P_x$, the central difference converges to $\partial_{P_x} g(P, x)$ as
$\Delta P_x \to 0$. -/
theorem tendsto_fdMomentumX {g : Vec2 → Vec2 → ℝ} {P x : Vec2} {dPx : ℝ} (ΔPy : ℝ)
    (hd : HasDerivAt (fun s : ℝ ↦ g ![P 0 + s, P 1] x) dPx 0) :
    Tendsto (fun h : ℝ ↦ fdMomentumX ![h, ΔPy] (sampleOnMomentumGrid ![h, ΔPy] P g) 0 x)
      (𝓝[≠] 0) (𝓝 dPx) := by
  have hlim := tendsto_central_first_diff hd
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
  dsimp only
  rw [fdMomentumX_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def]
  congr 1
  · congr 1
    · congr 1; ext i; fin_cases i <;> simp [modeUnitX]
    · congr 1; ext i; fin_cases i <;> simp [modeUnitX, sub_eq_add_neg]

/-- Finite-difference consistency for `fdMomentumY` (Section III.C.1 step (iii)): on a function
differentiable in $P_y$, the central difference converges to $\partial_{P_y} g(P, x)$ as
$\Delta P_y \to 0$. -/
theorem tendsto_fdMomentumY {g : Vec2 → Vec2 → ℝ} {P x : Vec2} {dPy : ℝ} (ΔPx : ℝ)
    (hd : HasDerivAt (fun s : ℝ ↦ g ![P 0, P 1 + s] x) dPy 0) :
    Tendsto (fun h : ℝ ↦ fdMomentumY ![ΔPx, h] (sampleOnMomentumGrid ![ΔPx, h] P g) 0 x)
      (𝓝[≠] 0) (𝓝 dPy) := by
  have hlim := tendsto_central_first_diff hd
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
  dsimp only
  rw [fdMomentumY_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def]
  congr 1
  · congr 1
    · congr 1; ext i; fin_cases i <;> simp [modeUnitY]
    · congr 1; ext i; fin_cases i <;> simp [modeUnitY, sub_eq_add_neg]

/-- Finite-difference consistency for `fdMomentumYY` (Section III.C.1 step (iii)): on a function
twice differentiable in $P_y$, the second central difference converges to
$\partial_{P_y}^2 g(P, x)$ as $\Delta P_y \to 0$. -/
theorem tendsto_fdMomentumYY {g : Vec2 → Vec2 → ℝ} {P x : Vec2} {dPy : ℝ → ℝ} {dPyy : ℝ}
    (ΔPx : ℝ)
    (hd1 : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ g ![P 0, P 1 + u] x) (dPy s) s)
    (hd2 : HasDerivAt dPy dPyy 0) :
    Tendsto (fun h : ℝ ↦ fdMomentumYY ![ΔPx, h] (sampleOnMomentumGrid ![ΔPx, h] P g) 0 x)
      (𝓝[≠] 0) (𝓝 dPyy) := by
  have hlim := tendsto_central_second_diff hd1 hd2
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun h _ ↦ ?_)
  dsimp only
  rw [fdMomentumYY_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def,
    sampleOnMomentumGrid_def]
  congr 1
  · congr 1
    · congr 1
      · congr 1; ext i; fin_cases i <;> simp [modeUnitY]
      · congr 1; congr 1; ext i; fin_cases i <;> simp
    · congr 1; ext i; fin_cases i <;> simp [modeUnitY, sub_eq_add_neg]

/-- Iterated consistency of the mixed third-order difference `fdThirdPyyX`: taking
$\Delta P_y \to 0$ first gives the central spatial difference of $\partial_{P_y}^2 g$, which then
converges to $\partial_x \partial_{P_y}^2 g(P, x)$ as $\Delta x \to 0$. -/
theorem tendsto_fdThirdPyyX {g : Vec2 → Vec2 → ℝ} {P x : Vec2}
    {dPy : ℝ → ℝ → ℝ} {dPyy : ℝ → ℝ} {dPyyX : ℝ} (ΔPx Δy : ℝ)
    (hd1 : ∀ ξ s : ℝ,
      HasDerivAt (fun u : ℝ ↦ g ![P 0, P 1 + u] (shiftVec2 x vecUnitX ξ)) (dPy ξ s) s)
    (hd2 : ∀ ξ : ℝ, HasDerivAt (dPy ξ) (dPyy ξ) 0)
    (hd3 : HasDerivAt dPyy dPyyX 0) :
    (∀ hx : ℝ, hx ≠ 0 →
      Tendsto (fun hy : ℝ ↦
        fdThirdPyyX ![ΔPx, hy] ![hx, Δy] (sampleOnMomentumGrid ![ΔPx, hy] P g) 0 x)
        (𝓝[≠] 0) (𝓝 ((dPyy hx - dPyy (-hx)) / (2 * hx)))) ∧
    Tendsto (fun hx : ℝ ↦ (dPyy hx - dPyy (-hx)) / (2 * hx)) (𝓝[≠] 0) (𝓝 dPyyX) := by
  refine ⟨fun hx _ ↦ ?_, by simpa using tendsto_central_first_diff hd3⟩
  have hp := tendsto_fdMomentumYY (g := g) (P := P) (x := shiftVec2 x vecUnitX hx) ΔPx
    (hd1 hx) (hd2 hx)
  have hm := tendsto_fdMomentumYY (g := g) (P := P) (x := shiftVec2 x vecUnitX (-hx)) ΔPx
    (hd1 (-hx)) (hd2 (-hx))
  simpa [fdThirdPyyX_def] using (hp.sub hm).div_const (2 * hx)

/-- Iterated consistency of the mixed third-order difference `fdThirdPxPyY`: taking
$\Delta P_y \to 0$, then $\Delta P_x \to 0$, then $\Delta y \to 0$ recovers
$\partial_y \partial_{P_x} \partial_{P_y} g(P, x)$. -/
theorem tendsto_fdThirdPxPyY {g : Vec2 → Vec2 → ℝ} {P x : Vec2}
    {dPy : ℝ → ℝ → ℝ} {dPxPy : ℝ → ℝ} {dPxPyY : ℝ} (Δx : ℝ)
    (hd1 : ∀ η ξ : ℝ,
      HasDerivAt (fun u : ℝ ↦ g ![P 0 + ξ, P 1 + u] (shiftVec2 x vecUnitY η)) (dPy η ξ) 0)
    (hd2 : ∀ η : ℝ, HasDerivAt (dPy η) (dPxPy η) 0)
    (hd3 : HasDerivAt dPxPy dPxPyY 0) :
    (∀ hx hy : ℝ, hx ≠ 0 → hy ≠ 0 →
      Tendsto (fun hPy : ℝ ↦
        fdThirdPxPyY ![hx, hPy] ![Δx, hy] (sampleOnMomentumGrid ![hx, hPy] P g) 0 x)
        (𝓝[≠] 0)
        (𝓝 (((dPy hy hx - dPy hy (-hx)) - (dPy (-hy) hx - dPy (-hy) (-hx))) / (4 * hx * hy)))) ∧
    (∀ hy : ℝ, hy ≠ 0 →
      Tendsto (fun hx : ℝ ↦
        ((dPy hy hx - dPy hy (-hx)) - (dPy (-hy) hx - dPy (-hy) (-hx))) / (4 * hx * hy))
        (𝓝[≠] 0) (𝓝 ((dPxPy hy - dPxPy (-hy)) / (2 * hy)))) ∧
    Tendsto (fun hy : ℝ ↦ (dPxPy hy - dPxPy (-hy)) / (2 * hy)) (𝓝[≠] 0) (𝓝 dPxPyY) := by
  refine ⟨fun hx hy _ _ ↦ ?_, fun hy hhy ↦ ?_, by simpa using tendsto_central_first_diff hd3⟩
  · have hstep (η : ℝ) (s : ℝ) (σ : Mode2) (hσ0 : (σ 0 : ℝ) * hx = s) (hσ1 : σ 1 = 0) :
        Tendsto (fun hPy : ℝ ↦
          fdMomentumY ![hx, hPy] (sampleOnMomentumGrid ![hx, hPy] P g) σ (shiftVec2 x vecUnitY η))
          (𝓝[≠] 0) (𝓝 (dPy η s)) := by
      have hlim := tendsto_central_first_diff (hd1 η s)
      refine hlim.congr' (eventually_nhdsWithin_of_forall fun hPy _ ↦ ?_)
      dsimp only
      rw [fdMomentumY_def, sampleOnMomentumGrid_def, sampleOnMomentumGrid_def]
      congr 1
      · congr 1
        · congr 1; ext i; fin_cases i
          · simp [modeUnitY, hσ0]
          · simp [modeUnitY, hσ1]
        · congr 1; ext i; fin_cases i
          · simp [modeUnitY, hσ0]
          · simp [modeUnitY, hσ1, sub_eq_add_neg]
    have hpp := hstep hy hx modeUnitX (by simp [modeUnitX]) (by simp [modeUnitX])
    have hpm := hstep hy (-hx) (-modeUnitX) (by simp [modeUnitX]) (by simp [modeUnitX])
    have hmp := hstep (-hy) hx modeUnitX (by simp [modeUnitX]) (by simp [modeUnitX])
    have hmm := hstep (-hy) (-hx) (-modeUnitX) (by simp [modeUnitX]) (by simp [modeUnitX])
    simpa [fdThirdPxPyY_def, zero_add, zero_sub] using
      ((hpp.sub hpm).sub (hmp.sub hmm)).div_const (4 * hx * hy)
  · have h1 := tendsto_central_first_diff (hd2 hy)
    have h2 := tendsto_central_first_diff (hd2 (-hy))
    have hsub := (h1.sub h2).div_const (2 * hy)
    refine hsub.congr' (eventually_nhdsWithin_of_forall fun hx hhx ↦ ?_)
    dsimp only
    simp only [zero_add, zero_sub]
    field_simp [hhx, hhy]
    ring

/-- **Erratum 4 counterexample** (`main.tex` Section III.C.1 step (iv)): the printed Kronecker
identity `f_w(P_{M + Q}, x) = ∑_m δ_{m, Q} f_w(P_{M - m}, x)` is false for non-even mode profiles
because the right-hand side evaluates to `f_w(P_{M - Q}, x)`. -/
theorem erratum4_kronecker_shift_counterexample :
    ∃ (f : Mode2 → Vec2 → ℝ) (M Q : Mode2) (x : Vec2),
      (∑' m : Mode2, if m = Q then f (M - m) x else 0) ≠ f (M + Q) x := by
  refine ⟨fun M _ ↦ (M 0 : ℝ), 0, modeUnitX, 0, ?_⟩
  rw [tsum_ite_eq]
  simp [modeUnitX]
  norm_num

/-- **Erratum 4 sharp repair (sign-flipped index)**: shifting by `+Q` requires `δ_{m, -Q}` inside
`∑_m δ_{m, -Q} f(M - m, x)`. -/
theorem kronecker_shift_repaired_neg (f : Mode2 → Vec2 → ℝ) (M Q : Mode2) (x : Vec2) :
    f (M + Q) x = ∑' m : Mode2, if m = -Q then f (M - m) x else 0 := by
  rw [tsum_ite_eq, sub_neg_eq_add]

/-- **Erratum 4 sharp repair (subtraction sign on LHS)**: with `δ_{m, Q}` on the RHS, the sum
recovers `f(M - Q, x)`. -/
theorem kronecker_shift_repaired_sub (f : Mode2 → Vec2 → ℝ) (M Q : Mode2) (x : Vec2) :
    f (M - Q) x = ∑' m : Mode2, if m = Q then f (M - m) x else 0 := by
  rw [tsum_ite_eq]

/-- Momentum-spatial stencil index for the Kronecker-delta convolution form (Section III.C.1
step (iv)) of `discreteSemiLocalOp`. -/
def semiLocalStencil : Finset (Mode2 × Vec2) :=
  let eX := modeUnitX
  let eY := modeUnitY
  let sx := vecUnitX
  let sy := vecUnitY
  {(0, 0), (-eX, 0), (eX, 0), (-eY, 0), (eY, 0),
    (-eY, sx), (0, sx), (eY, sx), (-eY, -sx), (0, -sx), (eY, -sx),
    (-(eX + eY), sy), (-(eX - eY), sy), (-(-eX + eY), sy), (-(-eX - eY), sy),
    (-(eX + eY), -sy), (-(eX - eY), -sy), (-(-eX + eY), -sy), (-(-eX - eY), -sy)}

/-- Convolution weight `c(M, x, Q, δ)` for the step (iv) Kronecker-delta expansion of
`discreteSemiLocalOp` evaluated at `f(M - Q, x + δ_x Δx)`. -/
def semiLocalStencilWeight (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2) (γ₀ : ℝ)
    (M : Mode2) (x : Vec2) (p : Mode2 × Vec2) : ℝ :=
  let cQ := B₁ * ℏ ^ 2 * e / (12 * m)
  let wY := cQ / (2 * Δx 0 * (ΔP 1) ^ 2)
  let wXY := cQ / (8 * ΔP 0 * ΔP 1 * Δx 1)
  (if p = (0, 0) then γ₀ else 0) +
  (if p = (-modeUnitX, 0) then -F M x 0 / (2 * ΔP 0) else 0) +
  (if p = (modeUnitX, 0) then F M x 0 / (2 * ΔP 0) else 0) +
  (if p = (-modeUnitY, 0) then -F M x 1 / (2 * ΔP 1) else 0) +
  (if p = (modeUnitY, 0) then F M x 1 / (2 * ΔP 1) else 0) +
  (if p = (-modeUnitY, vecUnitX) then wY else 0) +
  (if p = (0, vecUnitX) then -2 * wY else 0) +
  (if p = (modeUnitY, vecUnitX) then wY else 0) +
  (if p = (-modeUnitY, -vecUnitX) then -wY else 0) +
  (if p = (0, -vecUnitX) then 2 * wY else 0) +
  (if p = (modeUnitY, -vecUnitX) then -wY else 0) +
  (if p = (-(modeUnitX + modeUnitY), vecUnitY) then -wXY else 0) +
  (if p = (-(modeUnitX - modeUnitY), vecUnitY) then wXY else 0) +
  (if p = (-(-modeUnitX + modeUnitY), vecUnitY) then wXY else 0) +
  (if p = (-(-modeUnitX - modeUnitY), vecUnitY) then -wXY else 0) +
  (if p = (-(modeUnitX + modeUnitY), -vecUnitY) then wXY else 0) +
  (if p = (-(modeUnitX - modeUnitY), -vecUnitY) then -wXY else 0) +
  (if p = (-(-modeUnitX + modeUnitY), -vecUnitY) then -wXY else 0) +
  (if p = (-(-modeUnitX - modeUnitY), -vecUnitY) then wXY else 0)

/-- Defining formula for `semiLocalStencilWeight`. -/
theorem semiLocalStencilWeight_def (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ₀ : ℝ) (M : Mode2) (x : Vec2) (p : Mode2 × Vec2) :
    semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p =
      let cQ := B₁ * ℏ ^ 2 * e / (12 * m)
      let wY := cQ / (2 * Δx 0 * (ΔP 1) ^ 2)
      let wXY := cQ / (8 * ΔP 0 * ΔP 1 * Δx 1)
      (if p = (0, 0) then γ₀ else 0) +
      (if p = (-modeUnitX, 0) then -F M x 0 / (2 * ΔP 0) else 0) +
      (if p = (modeUnitX, 0) then F M x 0 / (2 * ΔP 0) else 0) +
      (if p = (-modeUnitY, 0) then -F M x 1 / (2 * ΔP 1) else 0) +
      (if p = (modeUnitY, 0) then F M x 1 / (2 * ΔP 1) else 0) +
      (if p = (-modeUnitY, vecUnitX) then wY else 0) +
      (if p = (0, vecUnitX) then -2 * wY else 0) +
      (if p = (modeUnitY, vecUnitX) then wY else 0) +
      (if p = (-modeUnitY, -vecUnitX) then -wY else 0) +
      (if p = (0, -vecUnitX) then 2 * wY else 0) +
      (if p = (modeUnitY, -vecUnitX) then -wY else 0) +
      (if p = (-(modeUnitX + modeUnitY), vecUnitY) then -wXY else 0) +
      (if p = (-(modeUnitX - modeUnitY), vecUnitY) then wXY else 0) +
      (if p = (-(-modeUnitX + modeUnitY), vecUnitY) then wXY else 0) +
      (if p = (-(-modeUnitX - modeUnitY), vecUnitY) then -wXY else 0) +
      (if p = (-(modeUnitX + modeUnitY), -vecUnitY) then wXY else 0) +
      (if p = (-(modeUnitX - modeUnitY), -vecUnitY) then -wXY else 0) +
      (if p = (-(-modeUnitX + modeUnitY), -vecUnitY) then -wXY else 0) +
      (if p = (-(-modeUnitX - modeUnitY), -vecUnitY) then wXY else 0) := by
  rw [semiLocalStencilWeight]

/-- Scaled spatial displacement `(δ_0 Δx_0, δ_1 Δx_1)` for a stencil direction `δ`. -/
def scaledShift (Δx : Vec2) (x δ : Vec2) : Vec2 :=
  fun i ↦ x i + δ i * Δx i

@[simp] theorem scaledShift_apply (Δx x δ : Vec2) (i : Fin 2) :
    scaledShift Δx x δ i = x i + δ i * Δx i := by
  rw [scaledShift]

@[simp] theorem scaledShift_zero (Δx x : Vec2) : scaledShift Δx x 0 = x := by
  ext i; simp

/-- Step (iv) Kronecker-delta convolution representation: `discreteSemiLocalOp` equals a finite
linear combination of shifted samples `∑_{p ∈ stencil} w(M, x, p) * f(M - p.1, x + p.2 ⊙ Δx)`. -/
theorem discreteSemiLocalOp_eq_kronecker_sum (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) (γ₀ : ℝ) (f : Mode2 → Vec2 → ℝ) (M : Mode2) (x : Vec2) :
    discreteSemiLocalOp B₁ ℏ e m ΔP Δx F γ₀ f M x =
      ∑ p ∈ semiLocalStencil,
        semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p *
          f (M - p.1) (scaledShift Δx x p.2) := by
  classical
  have hsum_ite : ∀ (q : Mode2 × Vec2) (a : ℝ), q ∈ semiLocalStencil →
      (∑ p ∈ semiLocalStencil, (if p = q then a else 0) * f (M - p.1) (scaledShift Δx x p.2)) =
        a * f (M - q.1) (scaledShift Δx x q.2) := by
    intro q a hq
    rw [Finset.sum_eq_single q]
    · simp
    · intro b _ hbq; simp [hbq]
    · intro hnq; exact absurd hq hnq
  have hsplit :
      (∑ p ∈ semiLocalStencil,
          semiLocalStencilWeight B₁ ℏ e m ΔP Δx F γ₀ M x p *
            f (M - p.1) (scaledShift Δx x p.2)) =
      γ₀ * f (M - 0) (scaledShift Δx x 0) +
      (-F M x 0 / (2 * ΔP 0)) * f (M - -modeUnitX) (scaledShift Δx x 0) +
      (F M x 0 / (2 * ΔP 0)) * f (M - modeUnitX) (scaledShift Δx x 0) +
      (-F M x 1 / (2 * ΔP 1)) * f (M - -modeUnitY) (scaledShift Δx x 0) +
      (F M x 1 / (2 * ΔP 1)) * f (M - modeUnitY) (scaledShift Δx x 0) +
      ((B₁ * ℏ ^ 2 * e / (12 * m)) / (2 * Δx 0 * (ΔP 1) ^ 2)) *
        f (M - -modeUnitY) (scaledShift Δx x vecUnitX) +
      (-2 * ((B₁ * ℏ ^ 2 * e / (12 * m)) / (2 * Δx 0 * (ΔP 1) ^ 2))) *
        f (M - 0) (scaledShift Δx x vecUnitX) +
      ((B₁ * ℏ ^ 2 * e / (12 * m)) / (2 * Δx 0 * (ΔP 1) ^ 2)) *
        f (M - modeUnitY) (scaledShift Δx x vecUnitX) +
      (-((B₁ * ℏ ^ 2 * e / (12 * m)) / (2 * Δx 0 * (ΔP 1) ^ 2))) *
        f (M - -modeUnitY) (scaledShift Δx x (-vecUnitX)) +
      (2 * ((B₁ * ℏ ^ 2 * e / (12 * m)) / (2 * Δx 0 * (ΔP 1) ^ 2))) *
        f (M - 0) (scaledShift Δx x (-vecUnitX)) +
      (-((B₁ * ℏ ^ 2 * e / (12 * m)) / (2 * Δx 0 * (ΔP 1) ^ 2))) *
        f (M - modeUnitY) (scaledShift Δx x (-vecUnitX)) +
      (-((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1))) *
        f (M - -(modeUnitX + modeUnitY)) (scaledShift Δx x vecUnitY) +
      ((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1)) *
        f (M - -(modeUnitX - modeUnitY)) (scaledShift Δx x vecUnitY) +
      ((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1)) *
        f (M - -(-modeUnitX + modeUnitY)) (scaledShift Δx x vecUnitY) +
      (-((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1))) *
        f (M - -(-modeUnitX - modeUnitY)) (scaledShift Δx x vecUnitY) +
      ((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1)) *
        f (M - -(modeUnitX + modeUnitY)) (scaledShift Δx x (-vecUnitY)) +
      (-((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1))) *
        f (M - -(modeUnitX - modeUnitY)) (scaledShift Δx x (-vecUnitY)) +
      (-((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1))) *
        f (M - -(-modeUnitX + modeUnitY)) (scaledShift Δx x (-vecUnitY)) +
      ((B₁ * ℏ ^ 2 * e / (12 * m)) / (8 * ΔP 0 * ΔP 1 * Δx 1)) *
        f (M - -(-modeUnitX - modeUnitY)) (scaledShift Δx x (-vecUnitY)) := by
    have hm1 : (0, 0) ∈ semiLocalStencil := by
      rw [semiLocalStencil]; exact Finset.mem_insert.2 (Or.inl rfl)
    have hm2 : (-modeUnitX, 0) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      exact Finset.mem_insert.2 (Or.inr (Finset.mem_insert.2 (Or.inl rfl)))
    have hm3 : (modeUnitX, 0) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 2 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm4 : (-modeUnitY, 0) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 3 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm5 : (modeUnitY, 0) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 4 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm6 : (-modeUnitY, vecUnitX) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 5 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm7 : (0, vecUnitX) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 6 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm8 : (modeUnitY, vecUnitX) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 7 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm9 : (-modeUnitY, -vecUnitX) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 8 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm10 : (0, -vecUnitX) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 9 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm11 : (modeUnitY, -vecUnitX) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 10 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm12 : (-(modeUnitX + modeUnitY), vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 11 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm13 : (-(modeUnitX - modeUnitY), vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 12 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm14 : (-(-modeUnitX + modeUnitY), vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 13 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm15 : (-(-modeUnitX - modeUnitY), vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 14 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm16 : (-(modeUnitX + modeUnitY), -vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 15 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm17 : (-(modeUnitX - modeUnitY), -vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 16 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm18 : (-(-modeUnitX + modeUnitY), -vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 17 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_insert.2 (Or.inl rfl)
    have hm19 : (-(-modeUnitX - modeUnitY), -vecUnitY) ∈ semiLocalStencil := by
      rw [semiLocalStencil]
      iterate 18 refine Finset.mem_insert.2 (Or.inr ?_)
      exact Finset.mem_singleton.2 rfl
    simp only [semiLocalStencilWeight, add_mul, Finset.sum_add_distrib]
    rw [hsum_ite _ _ hm1, hsum_ite _ _ hm2, hsum_ite _ _ hm3, hsum_ite _ _ hm4,
      hsum_ite _ _ hm5, hsum_ite _ _ hm6, hsum_ite _ _ hm7, hsum_ite _ _ hm8,
      hsum_ite _ _ hm9, hsum_ite _ _ hm10, hsum_ite _ _ hm11, hsum_ite _ _ hm12,
      hsum_ite _ _ hm13, hsum_ite _ _ hm14, hsum_ite _ _ hm15, hsum_ite _ _ hm16,
      hsum_ite _ _ hm17, hsum_ite _ _ hm18, hsum_ite _ _ hm19]
  rw [hsplit]
  have hs0 : scaledShift Δx x 0 = x := by ext i; simp
  have hsX : scaledShift Δx x vecUnitX = shiftVec2 x vecUnitX (Δx 0) := by
    ext i; fin_cases i <;> simp [vecUnitX]
  have hsmX : scaledShift Δx x (-vecUnitX) = shiftVec2 x vecUnitX (-(Δx 0)) := by
    ext i; fin_cases i <;> simp [vecUnitX]
  have hsY : scaledShift Δx x vecUnitY = shiftVec2 x vecUnitY (Δx 1) := by
    ext i; fin_cases i <;> simp [vecUnitY]
  have hsmY : scaledShift Δx x (-vecUnitY) = shiftVec2 x vecUnitY (-(Δx 1)) := by
    ext i; fin_cases i <;> simp [vecUnitY]
  have hm1 : M - -(modeUnitX + modeUnitY) = M + modeUnitX + modeUnitY := by abel
  have hm2 : M - -(modeUnitX - modeUnitY) = M + modeUnitX - modeUnitY := by abel
  have hm3 : M - -(-modeUnitX + modeUnitY) = M - modeUnitX + modeUnitY := by abel
  have hm4 : M - -(-modeUnitX - modeUnitY) = M - modeUnitX - modeUnitY := by abel
  simp only [hs0, hsX, hsmX, hsY, hsmY, hm1, hm2, hm3, hm4, sub_zero, sub_neg_eq_add]
  rw [discreteSemiLocalOp_def, fdThirdPyyX_def, fdThirdPxPyY_def, fdMomentumYY_def,
    fdMomentumYY_def, fdMomentumX_def, fdMomentumY_def, fdMomentumY_def, fdMomentumY_def,
    fdMomentumY_def, fdMomentumY_def]
  ring

end FiniteDifferences

/-! ### 2. Section III.C.2: Free-Streaming Trajectories, Integrating Factor, and Eq. (27) -/

section FreeTrajectoryAndEquivalence

/-- Free-streaming Newtonian trajectory Eq. (26) (`x(t') = x - (t - t') P / m`) initialized
at terminal condition `(P, x, t)`. -/
def freeTrajectoryPos (m : ℝ) (P x : Vec2) (t t' : ℝ) : Vec2 :=
  fun i ↦ x i - (t - t') * (P i / m)

@[simp] theorem freeTrajectoryPos_apply (m : ℝ) (P x : Vec2) (t t' : ℝ) (i : Fin 2) :
    freeTrajectoryPos m P x t t' i = x i - (t - t') * (P i / m) := by
  rw [freeTrajectoryPos]

@[simp] theorem freeTrajectoryPos_self (m : ℝ) (P x : Vec2) (t : ℝ) :
    freeTrajectoryPos m P x t t = x := by
  ext i; simp

/-- Group composition property of free-streaming characteristics. -/
theorem freeTrajectoryPos_comp (m : ℝ) (P x : Vec2) (t t' t'' : ℝ) :
    freeTrajectoryPos m P (freeTrajectoryPos m P x t t') t' t'' =
      freeTrajectoryPos m P x t t'' := by
  ext i; simp only [freeTrajectoryPos_apply]; ring

/-- Exact integral representation Eq. (26): `x(t') = x - ∫_{t'}^t (P / m) dτ`. -/
theorem freeTrajectoryPos_eq_sub_integral (m : ℝ) (P x : Vec2) (t t' : ℝ) (i : Fin 2) :
    freeTrajectoryPos m P x t t' i = x i - ∫ _τ in t'..t, P i / m := by
  rw [freeTrajectoryPos_apply, intervalIntegral.integral_const, smul_eq_mul]

/-- Time derivative of the free-streaming position trajectory: `dx/dt' = P / m`. -/
theorem hasDerivAt_freeTrajectoryPos_coord (m : ℝ) (P x : Vec2) (t t' : ℝ) (i : Fin 2) :
    HasDerivAt (fun s ↦ freeTrajectoryPos m P x t s i) (P i / m) t' := by
  have h : (fun s ↦ freeTrajectoryPos m P x t s i) = fun s ↦ x i - (t - s) * (P i / m) := rfl
  rw [h]
  have h1 : HasDerivAt (fun s ↦ (t - s) * (P i / m)) (-(P i / m)) t' := by
    simpa using ((hasDerivAt_id t').const_sub t).mul_const (P i / m)
  simpa using h1.const_sub (x i)

/-- Vector-valued time derivative of `freeTrajectoryPos`. -/
theorem hasDerivAt_freeTrajectoryPos (m : ℝ) (P x : Vec2) (t t' : ℝ) :
    HasDerivAt (fun s ↦ freeTrajectoryPos m P x t s) (fun i ↦ P i / m) t' :=
  hasDerivAt_pi.mpr fun i ↦ hasDerivAt_freeTrajectoryPos_coord m P x t t' i

/-- Integrating factor `exp (- ∫_{t'}^t γ(τ) dτ)` appearing in Section III.C.2 (Eq. (27)). -/
def dampingFactor (γ : ℝ → ℝ) (t' t : ℝ) : ℝ :=
  Real.exp (-∫ τ in t'..t, γ τ)

theorem dampingFactor_def (γ : ℝ → ℝ) (t' t : ℝ) :
    dampingFactor γ t' t = Real.exp (-∫ τ in t'..t, γ τ) := by
  rw [dampingFactor]

@[simp] theorem dampingFactor_self (γ : ℝ → ℝ) (t : ℝ) : dampingFactor γ t t = 1 := by
  simp [dampingFactor_def]

theorem dampingFactor_pos (γ : ℝ → ℝ) (t' t : ℝ) : 0 < dampingFactor γ t' t := by
  rw [dampingFactor_def]; exact Real.exp_pos _

/-- Multiplicative semigroup law for `dampingFactor` when `γ` is continuous. -/
theorem dampingFactor_mul {γ : ℝ → ℝ} (hγ : Continuous γ) (t₁ t₂ t₃ : ℝ) :
    dampingFactor γ t₁ t₂ * dampingFactor γ t₂ t₃ = dampingFactor γ t₁ t₃ := by
  rw [dampingFactor_def, dampingFactor_def, dampingFactor_def, ← Real.exp_add]
  congr 1
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hγ.intervalIntegrable t₁ t₂) (hγ.intervalIntegrable t₂ t₃)
  linarith

/-- Time derivative of the integrating factor:
`d/dt' [exp(-∫_{t'}^t γ)] = γ(t') exp(-∫_{t'}^t γ)`. -/
theorem hasDerivAt_dampingFactor {γ : ℝ → ℝ} (hγ : Continuous γ) (t' t : ℝ) :
    HasDerivAt (fun s ↦ dampingFactor γ s t) (γ t' * dampingFactor γ t' t) t' := by
  have hint : HasDerivAt (fun s ↦ -∫ τ in s..t, γ τ) (γ t') t' := by
    have hsw : (fun s ↦ -∫ τ in s..t, γ τ) = fun s ↦ ∫ τ in t..s, γ τ :=
      funext fun s ↦ by rw [intervalIntegral.integral_symm, neg_neg]
    rw [hsw]
    exact intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable t t')
      hγ.stronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt
  have hexp := hint.exp
  simpa [dampingFactor_def, mul_comm] using hexp

/-- Full time derivative identity (`main.tex:981-999`): differentiating
`exp(-∫_{t'}^t γ) * f(M, x(t'), t')` along the free-streaming characteristic `(P_M, x(t'), t')`
yields `exp(-∫_{t'}^t γ) * ((∂_t + (P_M / m)·∇_x + γ(t')) f)(M, x(t'), t')`. -/
theorem hasDerivAt_dampingFactor_mul_along_freeTrajectory
    {γ : ℝ → ℝ} (hγ : Continuous γ) (m : ℝ) (P x : Vec2)
    {f : Vec2 → ℝ → ℝ} (hf : ContDiff ℝ 1 (Function.uncurry f)) (t t' : ℝ) :
    HasDerivAt
      (fun s ↦ dampingFactor γ s t * f (freeTrajectoryPos m P x t s) s)
      (dampingFactor γ t' t *
        (fderiv ℝ (Function.uncurry f) (freeTrajectoryPos m P x t t', t')
            (fun i ↦ P i / m, 1) +
          γ t' * f (freeTrajectoryPos m P x t t') t')) t' := by
  let path : ℝ → Vec2 × ℝ := fun s ↦ (freeTrajectoryPos m P x t s, s)
  have hpath : HasDerivAt path (fun i ↦ P i / m, (1 : ℝ)) t' :=
    (hasDerivAt_freeTrajectoryPos m P x t t').prodMk (hasDerivAt_id t')
  have hf_diff : DifferentiableAt ℝ (Function.uncurry f) (path t') :=
    (hf.differentiable one_ne_zero) (path t')
  have hcomp : HasDerivAt (fun s ↦ f (freeTrajectoryPos m P x t s) s)
      (fderiv ℝ (Function.uncurry f) (path t') (fun i ↦ P i / m, 1)) t' :=
    hf_diff.hasFDerivAt.comp_hasDerivAt t' hpath
  have hprod := (hasDerivAt_dampingFactor hγ t' t).mul hcomp
  convert hprod using 1
  ring

/-- The Volterra integral equation Eq. (27) for `f : ℝ → Mode2 → Vec2 → ℝ` on `[0, T]` with
initial state `f₀ : Mode2 → Vec2 → ℝ`. -/
def IsFreeVolterraSolutionOn (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (f₀ : Mode2 → Vec2 → ℝ) (T : ℝ) (f : ℝ → Mode2 → Vec2 → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) T, ∀ (M : Mode2) (x : Vec2),
    f t M x =
      dampingFactor γ 0 t * f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) +
        ∫ t' in (0 : ℝ)..t,
          dampingFactor γ t' t *
            discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
              (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t')

theorem isFreeVolterraSolutionOn_iff (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2) (F : Mode2 → Vec2 → Vec2)
    (γ : ℝ → ℝ) (f₀ : Mode2 → Vec2 → ℝ) (T : ℝ) (f : ℝ → Mode2 → Vec2 → ℝ) :
    IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T f ↔
      ∀ t ∈ Icc (0 : ℝ) T, ∀ (M : Mode2) (x : Vec2),
        f t M x =
          dampingFactor γ 0 t * f₀ M (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t 0) +
            ∫ t' in (0 : ℝ)..t,
              dampingFactor γ t' t *
                discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
                  (freeTrajectoryPos m (discreteMomentum2D ℏ L M) x t t') :=
  Iff.rfl

private lemma continuous_discreteSemiLocalOp_uncurry (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (hF : ∀ M, Continuous (F M)) {f : ℝ → Mode2 → Vec2 → ℝ}
    (hcont_f : ∀ M, Continuous (fun p : Vec2 × ℝ ↦ f p.2 M p.1)) (M : Mode2) :
    Continuous (fun p : Vec2 × ℝ ↦
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (f p.2) M p.1) := by
  have hshift (N : Mode2) (δ : Vec2) :
      Continuous (fun p : Vec2 × ℝ ↦ f p.2 N (scaledShift Δx p.1 δ)) :=
    (hcont_f N).comp ((continuous_pi fun i ↦
      ((continuous_apply i).comp continuous_fst).add continuous_const).prodMk continuous_snd)
  have hF0 : Continuous (fun p : Vec2 × ℝ ↦ F M p.1 0) :=
    (continuous_apply 0).comp ((hF M).comp continuous_fst)
  have hF1 : Continuous (fun p : Vec2 × ℝ ↦ F M p.1 1) :=
    (continuous_apply 1).comp ((hF M).comp continuous_fst)
  have hfdX : Continuous (fun p : Vec2 × ℝ ↦ fdMomentumX ΔP (f p.2) M p.1) := by
    have heq : (fun p : Vec2 × ℝ ↦ fdMomentumX ΔP (f p.2) M p.1) =
        fun p ↦ (f p.2 (M + modeUnitX) p.1 - f p.2 (M - modeUnitX) p.1) / (2 * ΔP 0) :=
      funext fun p ↦ fdMomentumX_def ΔP (f p.2) M p.1
    rw [heq]; exact ((hcont_f (M + modeUnitX)).sub (hcont_f (M - modeUnitX))).div_const (2 * ΔP 0)
  have hfdY (N : Mode2) (δ : Vec2) :
      Continuous (fun p : Vec2 × ℝ ↦ fdMomentumY ΔP (f p.2) N (scaledShift Δx p.1 δ)) := by
    have heq : (fun p : Vec2 × ℝ ↦ fdMomentumY ΔP (f p.2) N (scaledShift Δx p.1 δ)) =
        fun p ↦ (f p.2 (N + modeUnitY) (scaledShift Δx p.1 δ) -
          f p.2 (N - modeUnitY) (scaledShift Δx p.1 δ)) / (2 * ΔP 1) :=
      funext fun p ↦ fdMomentumY_def ΔP (f p.2) N (scaledShift Δx p.1 δ)
    rw [heq]
    exact ((hshift (N + modeUnitY) δ).sub (hshift (N - modeUnitY) δ)).div_const (2 * ΔP 1)
  have hfdYY (δ : Vec2) :
      Continuous (fun p : Vec2 × ℝ ↦ fdMomentumYY ΔP (f p.2) M (scaledShift Δx p.1 δ)) := by
    have heq : (fun p : Vec2 × ℝ ↦ fdMomentumYY ΔP (f p.2) M (scaledShift Δx p.1 δ)) =
        fun p ↦ (f p.2 (M + modeUnitY) (scaledShift Δx p.1 δ) -
          2 * f p.2 M (scaledShift Δx p.1 δ) +
          f p.2 (M - modeUnitY) (scaledShift Δx p.1 δ)) / (ΔP 1) ^ 2 :=
      funext fun p ↦ fdMomentumYY_def ΔP (f p.2) M (scaledShift Δx p.1 δ)
    rw [heq]
    exact (((hshift (M + modeUnitY) δ).sub ((hshift M δ).const_mul 2)).add
      (hshift (M - modeUnitY) δ)).div_const ((ΔP 1) ^ 2)
  have h3a : Continuous (fun p : Vec2 × ℝ ↦ fdThirdPyyX ΔP Δx (f p.2) M p.1) := by
    have heq : (fun p : Vec2 × ℝ ↦ fdThirdPyyX ΔP Δx (f p.2) M p.1) =
        fun p ↦ (fdMomentumYY ΔP (f p.2) M (scaledShift Δx p.1 vecUnitX) -
          fdMomentumYY ΔP (f p.2) M (scaledShift Δx p.1 (-vecUnitX))) / (2 * Δx 0) := by
      ext p; rw [fdThirdPyyX_def]
      congr 1; congr 1
      · congr 1; ext i; fin_cases i <;> simp [vecUnitX]
      · congr 1; ext i; fin_cases i <;> simp [vecUnitX]
    rw [heq]; exact ((hfdYY vecUnitX).sub (hfdYY (-vecUnitX))).div_const (2 * Δx 0)
  have h3b : Continuous (fun p : Vec2 × ℝ ↦ fdThirdPxPyY ΔP Δx (f p.2) M p.1) := by
    have heq : (fun p : Vec2 × ℝ ↦ fdThirdPxPyY ΔP Δx (f p.2) M p.1) =
        fun p ↦ ((fdMomentumY ΔP (f p.2) (M + modeUnitX) (scaledShift Δx p.1 vecUnitY) -
            fdMomentumY ΔP (f p.2) (M - modeUnitX) (scaledShift Δx p.1 vecUnitY)) -
          (fdMomentumY ΔP (f p.2) (M + modeUnitX) (scaledShift Δx p.1 (-vecUnitY)) -
            fdMomentumY ΔP (f p.2) (M - modeUnitX) (scaledShift Δx p.1 (-vecUnitY)))) /
          (4 * ΔP 0 * Δx 1) := by
      ext p; rw [fdThirdPxPyY_def]
      congr 1; congr 1
      · congr 1
        · congr 1; ext i; fin_cases i <;> simp [vecUnitY]
        · congr 1; ext i; fin_cases i <;> simp [vecUnitY]
      · congr 1
        · congr 1; ext i; fin_cases i <;> simp [vecUnitY]
        · congr 1; ext i; fin_cases i <;> simp [vecUnitY]
    rw [heq]
    exact (((hfdY (M + modeUnitX) vecUnitY).sub (hfdY (M - modeUnitX) vecUnitY)).sub
      ((hfdY (M + modeUnitX) (-vecUnitY)).sub (hfdY (M - modeUnitX) (-vecUnitY)))).div_const _
  have hfdY0 : Continuous (fun p : Vec2 × ℝ ↦ fdMomentumY ΔP (f p.2) M p.1) := by
    have heq : (fun p : Vec2 × ℝ ↦ fdMomentumY ΔP (f p.2) M p.1) =
        fun p ↦ fdMomentumY ΔP (f p.2) M (scaledShift Δx p.1 0) :=
      funext fun p ↦ by rw [scaledShift_zero]
    rw [heq]; exact hfdY M 0
  have hγc : Continuous (fun p : Vec2 × ℝ ↦ γ p.2) := hγ.comp continuous_snd
  have htot : (fun p : Vec2 × ℝ ↦
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (f p.2) M p.1) =
      fun p ↦ (B₁ * ℏ ^ 2 * e / (12 * m)) *
          (fdThirdPyyX ΔP Δx (f p.2) M p.1 - fdThirdPxPyY ΔP Δx (f p.2) M p.1) -
        (F M p.1 0 * fdMomentumX ΔP (f p.2) M p.1 + F M p.1 1 * fdMomentumY ΔP (f p.2) M p.1) +
        γ p.2 * f p.2 M p.1 :=
    funext fun p ↦ discreteSemiLocalOp_def B₁ ℏ e m ΔP Δx F (γ p.2) (f p.2) M p.1
  rw [htot]
  exact ((((h3a.sub h3b).const_mul (B₁ * ℏ ^ 2 * e / (12 * m))).sub
    ((hF0.mul hfdX).add (hF1.mul hfdY0))).add (hγc.mul (hcont_f M)))

private lemma continuous_freeTrajectoryPos_prod (m : ℝ) (P x : Vec2) (t : ℝ) :
    Continuous (fun t' : ℝ ↦ (freeTrajectoryPos m P x t t', t')) := by
  have h1 : Continuous (fun t' : ℝ ↦ freeTrajectoryPos m P x t t') := by
    have heq : (fun t' : ℝ ↦ freeTrajectoryPos m P x t t') =
        fun t' i ↦ x i - (t - t') * (P i / m) := rfl
    rw [heq]
    exact continuous_pi fun i ↦
      continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
  exact h1.prodMk continuous_id

private lemma continuous_damping_mul_op_traj (B₁ ℏ e m : ℝ) (ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ)
    {f : ℝ → Mode2 → Vec2 → ℝ} (M : Mode2)
    (hcont_op : Continuous (fun p : Vec2 × ℝ ↦
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (f p.2) M p.1))
    (P x : Vec2) (t : ℝ) :
    Continuous (fun t' : ℝ ↦ Real.exp (∫ τ in (0 : ℝ)..t', γ τ) *
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M (freeTrajectoryPos m P x t t')) := by
  have hE_cont : Continuous (fun s : ℝ ↦ Real.exp (∫ τ in (0 : ℝ)..s, γ τ)) :=
    Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hγ.intervalIntegrable a b) 0)
  have hOp_cont : Continuous (fun t' : ℝ ↦
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
        (freeTrajectoryPos m P x t t')) := by
    have hcomp : Continuous (fun t' : ℝ ↦
        (fun p : Vec2 × ℝ ↦
          discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (f p.2) M p.1)
          (freeTrajectoryPos m P x t t', t')) :=
      hcont_op.comp (continuous_freeTrajectoryPos_prod m P x t)
    exact hcomp
  exact Continuous.mul hE_cont hOp_cont

/-- **Differential-to-integral equivalence (Eq. (27), `main.tex:981-1030`)**: for a `C¹`
phase-space trajectory `f`, satisfying the semi-discrete Liouville PDE with initial condition
`f(0, M, x) = f₀(M, x)` is equivalent to satisfying the Volterra integral equation Eq. (27)
on `[0, T]` (`T > 0`). -/
theorem isFreeVolterraSolutionOn_iff_pde (B₁ ℏ e m : ℝ) (L ΔP Δx : Vec2)
    (F : Mode2 → Vec2 → Vec2) {γ : ℝ → ℝ} (hγ : Continuous γ)
    (hF : ∀ M, Continuous (F M)) (f₀ : Mode2 → Vec2 → ℝ) {T : ℝ} (hT : 0 < T)
    {f : ℝ → Mode2 → Vec2 → ℝ}
    (hf : ∀ M, ContDiff ℝ 1 (fun p : Vec2 × ℝ ↦ f p.2 M p.1)) :
    IsFreeVolterraSolutionOn B₁ ℏ e m L ΔP Δx F γ f₀ T f ↔
      (∀ M x, f 0 M x = f₀ M x) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ (M : Mode2) (x : Vec2),
        fderiv ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t)
            (fun i ↦ discreteMomentum2D ℏ L M i / m, 1) + γ t * f t M x =
          discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t) (f t) M x) := by
  have hcont_op : ∀ M, Continuous (fun p : Vec2 × ℝ ↦
      discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ p.2) (f p.2) M p.1) :=
    fun M ↦ continuous_discreteSemiLocalOp_uncurry B₁ ℏ e m ΔP Δx F hγ hF
      (fun N ↦ (hf N).continuous) M
  constructor
  · intro hvol
    have hinit : ∀ M x, f 0 M x = f₀ M x := fun M x ↦ by
      have h0 := hvol 0 ⟨le_rfl, hT.le⟩ M x
      simp only [dampingFactor_self, one_mul, freeTrajectoryPos_self,
        intervalIntegral.integral_same, add_zero] at h0
      exact h0
    refine ⟨hinit, fun t ht M x ↦ ?_⟩
    let P := discreteMomentum2D ℏ L M
    let xF : ℝ → Vec2 := fun s i ↦ x i + (s - t) * (P i / m)
    have hxF_back : ∀ s t', freeTrajectoryPos m P (xF s) s t' = freeTrajectoryPos m P x t t' := by
      intro s t'; ext i; simp only [freeTrajectoryPos_apply, xF]; ring
    have hchar : ∀ s ∈ Icc (0 : ℝ) T,
        dampingFactor γ 0 s * f₀ M (freeTrajectoryPos m P x t 0) +
          ∫ t' in (0 : ℝ)..s,
            dampingFactor γ t' s *
              discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
                (freeTrajectoryPos m P x t t') =
        f s M (xF s) := by
      intro s hs
      have hv := hvol s hs M (xF s)
      simpa [P, hxF_back] using hv.symm
    let E : ℝ → ℝ := fun s ↦ Real.exp (∫ τ in (0 : ℝ)..s, γ τ)
    have hE_mul : ∀ t' s, E s * dampingFactor γ t' s = E t' := fun t' s ↦ by
      dsimp [E]; rw [dampingFactor_def, ← Real.exp_add]
      congr 1
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hγ.intervalIntegrable 0 t') (hγ.intervalIntegrable t' s)
      linarith
    let G : ℝ → ℝ := fun t' ↦
      E t' * discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M (freeTrajectoryPos m P x t t')
    have hG_cont : Continuous G :=
      continuous_damping_mul_op_traj B₁ ℏ e m ΔP Δx F hγ M (hcont_op M) P x t
    have hΦ_eq : ∀ s ∈ Icc (0 : ℝ) T,
        E s * f s M (xF s) = f₀ M (freeTrajectoryPos m P x t 0) + ∫ t' in (0 : ℝ)..s, G t' := by
      intro s hs
      have hmul : E s * f s M (xF s) =
          E s * (dampingFactor γ 0 s * f₀ M (freeTrajectoryPos m P x t 0) +
            ∫ t' in (0 : ℝ)..s,
              dampingFactor γ t' s *
                discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
                  (freeTrajectoryPos m P x t t')) :=
        congrArg (E s * ·) (hchar s hs).symm
      rw [hmul, mul_add, ← mul_assoc, hE_mul 0 s]
      have hE0 : E 0 = 1 := by simp [E]
      rw [hE0, one_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun t' _ ↦ ?_
      dsimp only [G]
      rw [← mul_assoc, hE_mul t' s]
    have hE_deriv : HasDerivAt E (γ t * E t) t := by
      have hi := intervalIntegral.integral_hasDerivAt_right (hγ.intervalIntegrable 0 t)
        hγ.stronglyMeasurable.stronglyMeasurableAtFilter hγ.continuousAt
      simpa [E, mul_comm] using hi.exp
    have hxF_deriv : HasDerivAt xF (fun i ↦ P i / m) t := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      have h1 : HasDerivAt (fun s ↦ (s - t) * (P i / m)) (P i / m) t := by
        simpa using ((hasDerivAt_id t).sub_const t).mul_const (P i / m)
      simpa [xF] using h1.const_add (x i)
    have hxFt : xF t = x := by ext i; simp [xF]
    have hf_deriv : HasDerivAt (fun s ↦ f s M (xF s))
        (fderiv ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t) (fun i ↦ P i / m, 1)) t := by
      have hdiffAt : DifferentiableAt ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t) :=
        (hf M).differentiable one_ne_zero (x, t)
      have hpath : HasDerivAt (fun s ↦ (xF s, s)) (fun i ↦ P i / m, (1 : ℝ)) t :=
        hxF_deriv.prodMk (hasDerivAt_id t)
      have hxFt_pair : (xF t, t) = (x, t) := Prod.ext hxFt rfl
      have hfdAt : HasFDerivAt (fun p : Vec2 × ℝ ↦ f p.2 M p.1)
          (fderiv ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t)) (xF t, t) := by
        rw [hxFt_pair]; exact hdiffAt.hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (xF s, s)) t hfdAt hpath
    have hlhs_deriv : HasDerivWithinAt (fun s ↦ E s * f s M (xF s))
        (E t * (fderiv ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t) (fun i ↦ P i / m, 1) +
          γ t * f t M x)) (Icc 0 T) t := by
      have h := (hE_deriv.mul hf_deriv).hasDerivWithinAt (s := Icc 0 T)
      rw [hxFt] at h
      have heq_val : γ t * E t * f t M x + E t *
          fderiv ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t) (fun i ↦ P i / m, 1) =
          E t * (fderiv ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t) (fun i ↦ P i / m, 1) +
            γ t * f t M x) := by ring
      rw [heq_val] at h
      exact h
    have hrhs_deriv : HasDerivWithinAt
        (fun s ↦ f₀ M (freeTrajectoryPos m P x t 0) + ∫ t' in (0 : ℝ)..s, G t')
        (G t) (Icc 0 T) t := by
      have h := (intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 t)
        hG_cont.stronglyMeasurable.stronglyMeasurableAtFilter hG_cont.continuousAt).const_add
        (f₀ M (freeTrajectoryPos m P x t 0))
      exact h.hasDerivWithinAt
    have hrhs_deriv' : HasDerivWithinAt (fun s ↦ E s * f s M (xF s)) (G t) (Icc 0 T) t :=
      hrhs_deriv.congr (fun s hs ↦ (hΦ_eq s hs)) (hΦ_eq t ht)
    have heq_deriv :
        E t * (fderiv ℝ (fun p : Vec2 × ℝ ↦ f p.2 M p.1) (x, t) (fun i ↦ P i / m, 1) +
          γ t * f t M x) = G t := by
      have h1 := hlhs_deriv.derivWithin (uniqueDiffOn_Icc hT t ht)
      have h2 := hrhs_deriv'.derivWithin (uniqueDiffOn_Icc hT t ht)
      exact h1.symm.trans h2
    have hEt_pos : 0 < E t := Real.exp_pos _
    have hGt : G t = E t * discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t) (f t) M x := by
      simp [G, P]
    rw [hGt] at heq_deriv
    exact mul_left_cancel₀ hEt_pos.ne' heq_deriv
  · rintro ⟨hinit, hpde⟩ t ht M x
    let P := discreteMomentum2D ℏ L M
    have hd : ∀ t' ∈ [[(0 : ℝ), t]],
        HasDerivAt (fun s ↦ dampingFactor γ s t * f s M (freeTrajectoryPos m P x t s))
          (dampingFactor γ t' t *
            discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
              (freeTrajectoryPos m P x t t')) t' := by
      intro t' ht'
      have ht'_mem : t' ∈ Icc (0 : ℝ) T := by
        rw [uIcc_of_le ht.1] at ht'
        exact ⟨ht'.1, ht'.2.trans ht.2⟩
      have h1 := hasDerivAt_dampingFactor_mul_along_freeTrajectory hγ m P x
        (f := fun y u ↦ f u M y) (hf M) t t'
      have hun : (Function.uncurry fun y u ↦ f u M y) = fun p : Vec2 × ℝ ↦ f p.2 M p.1 := by
        ext p; rfl
      rw [hun, hpde t' ht'_mem M (freeTrajectoryPos m P x t t')] at h1
      exact h1
    have hint : IntervalIntegrable
        (fun t' ↦ dampingFactor γ t' t *
          discreteSemiLocalOp B₁ ℏ e m ΔP Δx F (γ t') (f t') M
            (freeTrajectoryPos m P x t t')) volume 0 t := by
      have hd_cont : Continuous (fun t' ↦ dampingFactor γ t' t) := by
        have hsw : (fun t' ↦ dampingFactor γ t' t) = fun t' ↦ Real.exp (∫ τ in t..t', γ τ) :=
          funext fun t' ↦ by rw [dampingFactor_def, intervalIntegral.integral_symm, neg_neg]
        rw [hsw]
        exact Real.continuous_exp.comp
          (intervalIntegral.continuous_primitive (fun a b ↦ hγ.intervalIntegrable a b) t)
      have htr_pos : Continuous (fun t' : ℝ ↦ freeTrajectoryPos m P x t t') := by
        have heq : (fun t' : ℝ ↦ freeTrajectoryPos m P x t t') =
            fun t' i ↦ x i - (t - t') * (P i / m) := rfl
        rw [heq]
        refine continuous_pi fun i ↦
          continuous_const.sub ((continuous_const.sub continuous_id).mul continuous_const)
      have htr_cont : Continuous (fun t' : ℝ ↦ (freeTrajectoryPos m P x t t', t')) :=
        htr_pos.prodMk continuous_id
      exact (hd_cont.mul ((hcont_op M).comp htr_cont)).intervalIntegrable 0 t
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint
    simp only [dampingFactor_self, one_mul, freeTrajectoryPos_self, hinit] at hftc
    linarith

end FreeTrajectoryAndEquivalence

end Papers.arxiv_2208_09208
