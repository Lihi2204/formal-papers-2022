/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Filonov, Michael Levitin, Iosif
   Polterovich, David A. Sher, "Pólya’s conjecture for Euclidean balls", arXiv:2203.07696 (v4),
   https://arxiv.org/abs/2203.07696, DOI: https://doi.org/10.1007/s00222-023-01198-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_07696.SectorGeometry

import PaperLib.Analysis.SpecialFunctions.BesselPhaseBounds.NeumannBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2203_07696.BallAndConePolya
import Papers.arxiv_2203_07696.PhaseBounds
import Papers.arxiv_2203_07696.SectorAnalytic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Order.Northcott.Enumeration

/-!
# Dirichlet Spectrum and Pólya's Conjecture for Planar Circular Sectors
(`arXiv:2203.07696v4`, §1, §9)

Formalizes the Dirichlet separation-of-variables spectral identification and Dirichlet Pólya
theorems for planar open circular sectors $S_\alpha \subset \mathbb{R}^2$ ($0 < \alpha \le 2\pi$)
from Section 1 and Section 9 of N. Filonov, M. Levitin, I. Polterovich, and D. A. Sher,
*Pólya's conjecture for Euclidean balls* (`arXiv:2203.07696v4`):

1. **Dirichlet polar eigenmodes and weak eigenfunction identity on `sectorOpen α`**: constructs the
   extended continuous polar mode $w_{m, k}(x) = \sqrt{2/\alpha}\,\sin((m + 1)\pi\theta(x)/\alpha)\,
   \phi^{\mathrm{FB}}_{\nu_m, k}(\|x\|)$ on $S_\alpha$ (zero off $S_\alpha$) with
   $\nu_m = (m + 1)\pi / \alpha > 0$, proves $C^2$-regularity and the pointwise Helmholtz equation
   $\Delta w_{m, k} = -j_{\nu_m, k + 1}^2 w_{m, k}$ on $S_\alpha$, proves continuity up to
   $\overline{S_\alpha}$ with zero boundary values on $\partial S_\alpha$, and promotes each mode
   to a weak Dirichlet eigenfunction in $H^1_0(S_\alpha)$ via
   `TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq`.
2. **Exact Dirichlet spectral counting formulas on `sectorOpen α`**: combines the dependent polar
   Hilbert basis `exists_sector_polar_hilbertBasis` with `sectorSinHilbertBasis` and
   `Real.fourierBesselWeightedHilbertBasis` to identify the variational Dirichlet frequency counting
   function `dirichletFreqCounting (sectorOpen α) lam` for all $\lambda \in \mathbb{R}$ (in even
   $|\lambda|$ form) and for $\lambda \ge 0$, together with zero-frequency vanishing.
3. **Dirichlet Pólya conjecture for all planar circular sectors**: proves the strict positive-
   frequency Weyl upper bound $\mathcal{N}^{\mathrm{D}}_{S_\alpha}(\lambda) < \alpha \lambda^2 /
   (8\pi)$ first for half-disk-containing sectors $\alpha \in [\pi, 2\pi]$ via
   `sum_ncard_paperBesselZero_sector_lt`, then extends it to all $\alpha \in (0, 2\pi]$ via
   congruent sector tiling by $\ell = \lfloor 2\pi / \alpha \rfloor$ copies, yielding
   `SatisfiesPolyaDirichlet (sectorOpen α)` as well as the slit-disk ($\alpha = 2\pi$) bracketing
   comparison against `unitDiskOpen`.
4. **Source erratum witness**: exhibits `0 < dirichletFreqCounting (sectorOpen Real.pi) (-4)`,
   witnessing the omitted $\lambda \ge 0$ guard in the sector counting formula on line 1666 of the
   source paper.

## Main declarations

* `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_eq_abs`,
  `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_eq`,
  `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_zero`.
* `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_lt_of_pi_le`,
  `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_lt`,
  `Papers.«arxiv-2203.07696».satisfiesPolyaDirichlet_sectorOpen`.
* `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_two_pi_le_unitDiskOpen`,
  `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_two_pi_lt_of_bracketing`.
* `Papers.«arxiv-2203.07696».dirichletFreqCounting_sectorOpen_pi_neg_four_pos`.

## Source correspondence

Corresponds to `polya_balls_journal_arXiv_v4.tex`:
* Section 1 (`\label{thm:polyasector}`, Dirichlet inequality, lines 404–410):
  `dirichletFreqCounting_sectorOpen_lt`, `satisfiesPolyaDirichlet_sectorOpen`.
* Section 1 (Remark, Dirichlet part, line 412):
  `dirichletFreqCounting_sectorOpen_two_pi_le_unitDiskOpen`,
  `dirichletFreqCounting_sectorOpen_two_pi_lt_of_bracketing`.
* Section 9 (`\label{sec:sectors}`, Dirichlet formulas and proof, lines 1655–1696, 1735–1740):
  `dirichletFreqCounting_sectorOpen_eq_abs`, `dirichletFreqCounting_sectorOpen_eq`,
  `dirichletFreqCounting_sectorOpen_zero`, `dirichletFreqCounting_sectorOpen_lt_of_pi_le`,
  `dirichletFreqCounting_sectorOpen_lt`.

## Formalization notes

* **Missing $\lambda \ge 0$ guard in the sector Dirichlet counting formula
  (`polya_balls_journal_arXiv_v4.tex`, line 1666)**: as in Section 2 (`\eqref{eq:NDball}`), the
  variational frequency counting function $\mathcal{N}^{\mathrm{D}}_{S_\alpha}(\lambda) =
  \#\{n \ge 1 : \lambda_n(S_\alpha) \le \lambda^2\}$ is even in $\lambda \in \mathbb{R}$, whereas
  the right-hand side $\sum_{m = 1}^{\lfloor \alpha \lambda / \pi \rfloor} \#\{k \in \mathbb{N} :
  j_{m\pi/\alpha, k} \le \lambda\}$ vanishes for $\lambda < 0$. At $\alpha = \pi$ and
  $\lambda = -4$, `dirichletFreqCounting_sectorOpen_pi_neg_four_pos` shows
  $\mathcal{N}^{\mathrm{D}}_{S_\pi}(-4) > 0$. We include `0 ≤ lam` in
  `dirichletFreqCounting_sectorOpen_eq` and also provide the unconditional even formula
  `dirichletFreqCounting_sectorOpen_eq_abs` with `|lam|`.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_07696

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric PDE Set TauCeti TauCeti.PDE
  TopologicalSpace
open scoped BigOperators ContDiff ENNReal Gradient InnerProductSpace Real Topology

private abbrev Plane2 := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Dirichlet Polar Eigenmodes and Weak Eigenfunction Identity on `sectorOpen α` -/

section SectorDirichletModes

private def sectorDirichletOrder (α : ℝ) (m : ℕ) : ℝ :=
  ((m + 1 : ℕ) : ℝ) * Real.pi / α

private lemma sectorDirichletOrder_pos {α : ℝ} (hα : 0 < α) (m : ℕ) :
    0 < sectorDirichletOrder α m := by
  dsimp only [sectorDirichletOrder]
  positivity

private def sectorDirichletFreq (α : ℝ) (m k : ℕ) : ℝ :=
  Real.besselJOrderZero (sectorDirichletOrder α m) (k + 1)

private lemma sectorDirichletFreq_pos {α : ℝ} (hα : 0 < α) (m k : ℕ) :
    0 < sectorDirichletFreq α m k :=
  Real.besselJOrderZero_pos (by linarith [sectorDirichletOrder_pos hα m]) (Nat.succ_pos k)

private def sectorDirichletModeRaw (α : ℝ) (m k : ℕ) (x : Plane2) : ℝ :=
  Real.fourierBesselMode (sectorDirichletOrder α m) k ‖x‖ * sectorSinMode α m (sectorAngle x)

private def sectorDirichletModeExt (α : ℝ) (m k : ℕ) (x : Plane2) : ℝ :=
  Set.indicator (sectorOpen α : Set Plane2)
    (fun y ↦ sectorSinMode α m (sectorAngle y) *
      Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖) x

private lemma sectorDirichletModeExt_eq_raw_of_mem {α : ℝ} {m k : ℕ} {x : Plane2}
    (hx : x ∈ (sectorOpen α : Set Plane2)) :
    sectorDirichletModeExt α m k x = sectorDirichletModeRaw α m k x := by
  dsimp only [sectorDirichletModeExt, sectorDirichletModeRaw]
  rw [Set.indicator_of_mem hx, mul_comm]

private lemma sectorDirichletModeExt_eventuallyEq_raw {α : ℝ} (m k : ℕ) {x : Plane2}
    (hx : x ∈ (sectorOpen α : Set Plane2)) :
    sectorDirichletModeExt α m k =ᶠ[𝓝 x] sectorDirichletModeRaw α m k :=
  Filter.eventually_of_mem ((sectorOpen α).isOpen.mem_nhds hx)
    fun _ hy ↦ sectorDirichletModeExt_eq_raw_of_mem hy

private lemma ne_zero_of_mem_sectorOpen {α : ℝ} {x : Plane2}
    (hx : x ∈ (sectorOpen α : Set Plane2)) : x ≠ 0 := by
  have hxs := (mem_sectorOpen_iff.mp hx).2.1
  intro hx0; rw [hx0, map_zero, neg_zero] at hxs
  exact Complex.zero_notMem_slitPlane hxs

private lemma contDiff_sectorSinMode (α : ℝ) (m : ℕ) :
    ContDiff ℝ ∞ (sectorSinMode α m) := by
  rw [show sectorSinMode α m =
      fun θ ↦ √(2 / α) * Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α) from
    funext (sectorSinMode_def α m)]
  exact contDiff_const.mul (Real.contDiff_sin.comp
    ((contDiff_const.mul contDiff_id).div_const α))

private lemma deriv_deriv_sectorSinMode (α : ℝ) (m : ℕ) (θ : ℝ) :
    deriv (deriv (sectorSinMode α m)) θ =
      -(sectorDirichletOrder α m) ^ 2 * sectorSinMode α m θ := by
  set ν : ℝ := sectorDirichletOrder α m
  have hlin (t : ℝ) : ((m + 1 : ℕ) : ℝ) * Real.pi * t / α = ν * t := by
    dsimp only [ν, sectorDirichletOrder]; ring
  have hfun : sectorSinMode α m = fun t ↦ √(2 / α) * Real.sin (ν * t) := by
    ext t; rw [sectorSinMode_def, hlin]
  have hd1 (t : ℝ) :
      HasDerivAt (sectorSinMode α m) (√(2 / α) * ν * Real.cos (ν * t)) t := by
    rw [hfun]
    have harg : HasDerivAt (fun s : ℝ ↦ ν * s) ν t := by
      simpa using (hasDerivAt_id t).const_mul ν
    refine (((Real.hasDerivAt_sin (ν * t)).comp t harg).const_mul (√(2 / α))).congr_deriv ?_
    ring
  have hd1_eq : deriv (sectorSinMode α m) = fun t ↦ √(2 / α) * ν * Real.cos (ν * t) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv (sectorSinMode α m))
      (-ν ^ 2 * (√(2 / α) * Real.sin (ν * θ))) θ := by
    rw [hd1_eq]
    have harg : HasDerivAt (fun s : ℝ ↦ ν * s) ν θ := by
      simpa using (hasDerivAt_id θ).const_mul ν
    refine (((Real.hasDerivAt_cos (ν * θ)).comp θ harg).const_mul
      (√(2 / α) * ν)).congr_deriv ?_
    ring
  rw [hd2.deriv, hfun]

private lemma contDiffOn_sectorDirichletModeExt {α : ℝ} (hα : 0 < α) (m k : ℕ) :
    ContDiffOn ℝ 2 (sectorDirichletModeExt α m k) (sectorOpen α : Set Plane2) := by
  intro x hx
  have hx' := mem_sectorOpen_iff.mp hx
  have hx0 : x ≠ 0 := ne_zero_of_mem_sectorOpen hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hfb_cd : ContDiffAt ℝ 2 (Real.fourierBesselMode (sectorDirichletOrder α m) k) ‖x‖ :=
    ((Real.contDiffOn_fourierBesselMode (by linarith [sectorDirichletOrder_pos hα m]) k).of_le
      (by simp)).contDiffAt (isOpen_Ioi.mem_nhds hnorm_pos)
  have hrad_cd :
      ContDiffAt ℝ 2 (fun y : Plane2 ↦ Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖) x :=
    hfb_cd.comp x (contDiffAt_norm ℝ hx0)
  have hang_cd : ContDiffAt ℝ 2 (fun y : Plane2 ↦ sectorSinMode α m (sectorAngle y)) x :=
    ((contDiff_sectorSinMode α m).of_le (by simp)).contDiffAt.comp x
      ((contDiffAt_sectorAngle hx'.2.1).of_le (by simp))
  exact ((hrad_cd.mul hang_cd).congr_of_eventuallyEq
    (sectorDirichletModeExt_eventuallyEq_raw m k hx)).contDiffWithinAt

private lemma laplacian_sectorDirichletModeExt {α : ℝ} (hα : 0 < α) (m k : ℕ) {x : Plane2}
    (hx : x ∈ (sectorOpen α : Set Plane2)) :
    Δ (sectorDirichletModeExt α m k) x =
      -(sectorDirichletFreq α m k) ^ 2 * sectorDirichletModeExt α m k x := by
  have hx' := mem_sectorOpen_iff.mp hx
  have hx0 : x ≠ 0 := ne_zero_of_mem_sectorOpen hx
  have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hν_gt : -1 < sectorDirichletOrder α m := by linarith [sectorDirichletOrder_pos hα m]
  have hfb_cd : ContDiffAt ℝ 2 (Real.fourierBesselMode (sectorDirichletOrder α m) k) ‖x‖ :=
    ((Real.contDiffOn_fourierBesselMode hν_gt k).of_le (by simp)).contDiffAt
      (isOpen_Ioi.mem_nhds hnorm_pos)
  have hsin_cd : ContDiffAt ℝ 2 (sectorSinMode α m) (sectorAngle x) :=
    ((contDiff_sectorSinMode α m).of_le (by simp)).contDiffAt
  have hlap_congr : Δ (sectorDirichletModeExt α m k) x = Δ (sectorDirichletModeRaw α m k) x :=
    (laplacian_congr_nhds (sectorDirichletModeExt_eventuallyEq_raw m k hx)).self_of_nhds
  rw [hlap_congr, sectorDirichletModeExt_eq_raw_of_mem hx]
  change Δ (fun y : Plane2 ↦
      Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖ *
        sectorSinMode α m (sectorAngle y)) x =
    -(sectorDirichletFreq α m k) ^ 2 *
      (Real.fourierBesselMode (sectorDirichletOrder α m) k ‖x‖ *
        sectorSinMode α m (sectorAngle x))
  rw [laplacian_polarSeparable hx'.2.1 hfb_cd hsin_cd, deriv_deriv_sectorSinMode]
  have hode := Real.fourierBesselMode_ode hν_gt k hnorm_pos
  set ν := sectorDirichletOrder α m
  set f := Real.fourierBesselMode ν k
  set g := sectorSinMode α m (sectorAngle x)
  have hrne : ‖x‖ ≠ 0 := hnorm_pos.ne'
  dsimp only [sectorDirichletFreq]
  field_simp [hrne]
  linear_combination g * hode

private lemma abs_sectorSinMode_le (α : ℝ) (m : ℕ) (θ : ℝ) :
    |sectorSinMode α m θ| ≤ √(2 / α) := by
  rw [sectorSinMode_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc √(2 / α) * |Real.sin (((m + 1 : ℕ) : ℝ) * Real.pi * θ / α)|
      ≤ √(2 / α) * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.sqrt_nonneg _)
    _ = √(2 / α) := mul_one _

private lemma abs_sectorDirichletModeExt_le (α : ℝ) (m k : ℕ) (y : Plane2) :
    |sectorDirichletModeExt α m k y| ≤
      √(2 / α) * |Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖| := by
  by_cases hy : y ∈ (sectorOpen α : Set Plane2)
  · rw [sectorDirichletModeExt, Set.indicator_of_mem hy, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_sectorSinMode_le α m _) (abs_nonneg _)
  · rw [sectorDirichletModeExt, Set.indicator_of_notMem hy, abs_zero]
    positivity

private lemma sectorDirichletModeExt_eq_zero_of_mem_frontier {α : ℝ} (m k : ℕ) {x : Plane2}
    (hx : x ∈ frontier (sectorOpen α : Set Plane2)) :
    sectorDirichletModeExt α m k x = 0 := by
  have hnot : x ∉ (sectorOpen α : Set Plane2) := by
    have h := hx.2
    rwa [(sectorOpen α).isOpen.interior_eq] at h
  dsimp only [sectorDirichletModeExt]
  rw [Set.indicator_of_notMem hnot]

private lemma norm_le_one_of_mem_closure_sectorOpen {α : ℝ} {x : Plane2}
    (hx : x ∈ closure (sectorOpen α : Set Plane2)) : ‖x‖ ≤ 1 := by
  have hsub : closure (sectorOpen α : Set Plane2) ⊆ closedBall (0 : Plane2) 1 :=
    (closure_mono (SetLike.coe_subset_coe.mpr (sectorOpen_le_unitDiskOpen α))).trans
      (by rw [coe_unitBallOpen]; exact closure_ball_subset_closedBall)
  exact mem_closedBall_zero_iff.mp (hsub hx)

private lemma sectorAngle_le_of_mem_closure_sectorOpen {α : ℝ} {x : Plane2}
    (hx : x ∈ closure (sectorOpen α : Set Plane2))
    (hxs : -planeToComplex x ∈ Complex.slitPlane) :
    sectorAngle x ≤ α := by
  have hcont : ContinuousAt sectorAngle x :=
    (contDiffAt_sectorAngle hxs).continuousAt
  by_contra! hgt
  have hev : ∀ᶠ y in 𝓝 x, α < sectorAngle y :=
    hcont.tendsto.eventually (isOpen_Ioi.mem_nhds hgt)
  rw [mem_closure_iff_nhds] at hx
  obtain ⟨y, hy_gt, hy_mem⟩ := hx _ hev
  exact absurd (mem_sectorOpen_iff.mp hy_mem).2.2 (not_lt.mpr hy_gt.le)

private lemma tendsto_sectorSinMode_zero_of_tendsto_posReal {α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) (m : ℕ) {x : Plane2}
    (hx0 : 0 < x 0) (hx1 : x 1 = 0) :
    Tendsto (Set.indicator (sectorOpen α : Set Plane2) fun y : Plane2 ↦
        sectorSinMode α m (sectorAngle y))
      (𝓝 x) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hnorm_x : ‖x‖ = x 0 := by
    rw [← norm_planeToComplex, planeToComplex_def, Complex.norm_def, Complex.normSq_apply,
      hx1, mul_zero, add_zero, ← sq, Real.sqrt_sq hx0.le]
  have hcont_x0 : ContinuousAt (fun y : Plane2 ↦ y 0 / ‖y‖) x :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.div continuous_norm.continuousAt
      (by rw [hnorm_x]; exact hx0.ne')
  have hval_x0 : x 0 / ‖x‖ = 1 := by rw [hnorm_x, div_self hx0.ne']
  have hsin_cont : Continuous (sectorSinMode α m) := (contDiff_sectorSinMode α m).continuous
  have hsin0 : sectorSinMode α m 0 = 0 := by
    rw [sectorSinMode_def, mul_zero, zero_div, Real.sin_zero, mul_zero]
  have hsinα : sectorSinMode α m α = 0 := by
    rw [sectorSinMode_def, mul_div_cancel_right₀ _ hα.ne', Real.sin_nat_mul_pi, mul_zero]
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hsin_cont.continuousAt ε hε
  rw [hsin0] at hδ₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hsin_cont.continuousAt (x := α)) ε hε
  rw [hsinα] at hδ₁
  set δ : ℝ := min (min δ₀ δ₁) (Real.pi / 2)
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₀_pos hδ₁_pos) (by positivity)
  have hcos_lt : Real.cos δ < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hδ_pos.le, (min_le_right _ _).trans (by linarith [Real.pi_pos])⟩ hδ_pos
  have hev_cos : ∀ᶠ y in 𝓝 x, Real.cos δ < y 0 / ‖y‖ := by
    have ht := hcont_x0.tendsto
    rw [hval_x0] at ht
    exact ht.eventually (isOpen_Ioi.mem_nhds hcos_lt)
  by_cases hα_lt : α < 2 * Real.pi
  · set δ' : ℝ := min δ (2 * Real.pi - α)
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (by linarith)
    have hcos_lt' : Real.cos δ' < 1 := by
      rw [← Real.cos_zero]
      exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hδ'_pos.le, (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith [Real.pi_pos]))⟩
        hδ'_pos
    have hev_cos' : ∀ᶠ y in 𝓝 x, Real.cos δ' < y 0 / ‖y‖ := by
      have ht := hcont_x0.tendsto
      rw [hval_x0] at ht
      exact ht.eventually (isOpen_Ioi.mem_nhds hcos_lt')
    filter_upwards [hev_cos'] with y hy_cos
    by_cases hyS : y ∈ (sectorOpen α : Set Plane2)
    · rw [Set.indicator_of_mem hyS]
      have hy_ne : y ≠ 0 := ne_zero_of_mem_sectorOpen hyS
      have hynorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hy0_eq : y 0 / ‖y‖ = Real.cos (sectorAngle y) := by
        have h := sectorUnpolar_apply_zero (sectorPolar y)
        rw [sectorUnpolar_sectorPolar, sectorPolar_fst, sectorPolar_snd] at h
        rw [h, mul_div_cancel_left₀ _ hynorm_pos.ne']
      rw [hy0_eq] at hy_cos
      have hθ_mem := sectorAngle_mem_Ioo (mem_sectorOpen_iff.mp hyS).2.1
      have hθ_lt_α : sectorAngle y < α := (mem_sectorOpen_iff.mp hyS).2.2
      have hδ'_le_pi : δ' ≤ Real.pi :=
        (min_le_left _ _).trans ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
      have hθ_lt_δ' : sectorAngle y < δ' := by
        by_contra! hge
        rcases le_or_gt (sectorAngle y) Real.pi with hle_pi | hgt_pi
        · have hanti := Real.antitoneOn_cos ⟨hδ'_pos.le, hδ'_le_pi⟩ ⟨hθ_mem.1.le, hle_pi⟩ hge
          linarith
        · have h2pi_sub : 2 * Real.pi - sectorAngle y ∈ Set.Icc 0 Real.pi :=
            ⟨by linarith [hθ_mem.2], by linarith⟩
          have hge2 : δ' ≤ 2 * Real.pi - sectorAngle y := by
            have : δ' ≤ 2 * Real.pi - α := min_le_right _ _
            linarith
          have hanti := Real.antitoneOn_cos ⟨hδ'_pos.le, hδ'_le_pi⟩ h2pi_sub hge2
          rw [Real.cos_two_pi_sub] at hanti
          linarith
      have hdist : dist (sectorAngle y) 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hθ_mem.1]
        have hle : δ' ≤ δ₀ :=
          (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
        exact hθ_lt_δ'.trans_le hle
      exact hδ₀ hdist
    · simpa [Set.indicator_of_notMem hyS] using hε
  · have hα_eq : α = 2 * Real.pi := le_antisymm hα2 (not_lt.mp hα_lt)
    filter_upwards [hev_cos] with y hy_cos
    by_cases hyS : y ∈ (sectorOpen α : Set Plane2)
    · rw [Set.indicator_of_mem hyS]
      have hy_ne : y ≠ 0 := ne_zero_of_mem_sectorOpen hyS
      have hynorm_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
      have hy0_eq : y 0 / ‖y‖ = Real.cos (sectorAngle y) := by
        have h := sectorUnpolar_apply_zero (sectorPolar y)
        rw [sectorUnpolar_sectorPolar, sectorPolar_fst, sectorPolar_snd] at h
        rw [h, mul_div_cancel_left₀ _ hynorm_pos.ne']
      rw [hy0_eq] at hy_cos
      have hθ_mem := sectorAngle_mem_Ioo (mem_sectorOpen_iff.mp hyS).2.1
      rcases le_or_gt (sectorAngle y) Real.pi with hle_pi | hgt_pi
      · have hθ_lt_δ : sectorAngle y < δ := by
          by_contra! hge
          have hanti := Real.antitoneOn_cos
            ⟨hδ_pos.le, (min_le_right _ _).trans (by linarith [Real.pi_pos])⟩
            ⟨hθ_mem.1.le, hle_pi⟩ hge
          linarith
        have hdist : dist (sectorAngle y) 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hθ_mem.1]
          exact hθ_lt_δ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
        exact hδ₀ hdist
      · have hsub_lt_δ : 2 * Real.pi - sectorAngle y < δ := by
          by_contra! hge
          have hanti := Real.antitoneOn_cos
            ⟨hδ_pos.le, (min_le_right _ _).trans (by linarith [Real.pi_pos])⟩
            ⟨by linarith [hθ_mem.2], by linarith⟩ hge
          rw [Real.cos_two_pi_sub] at hanti
          linarith
        have hdist : dist (sectorAngle y) α < δ₁ := by
          rw [Real.dist_eq, hα_eq, abs_of_neg (by linarith [hθ_mem.2]), neg_sub]
          exact hsub_lt_δ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
        exact hδ₁ hdist
    · simpa [Set.indicator_of_notMem hyS] using hε

private lemma continuousOn_closure_sectorDirichletModeExt {α : ℝ} (hα : 0 < α)
    (hα2 : α ≤ 2 * Real.pi) (m k : ℕ) :
    ContinuousOn (sectorDirichletModeExt α m k) (closure (sectorOpen α : Set Plane2)) := by
  intro x hx
  by_cases hx_open : x ∈ (sectorOpen α : Set Plane2)
  · exact ((contDiffOn_sectorDirichletModeExt hα m k).continuousOn.continuousAt
      ((sectorOpen α).isOpen.mem_nhds hx_open)).continuousWithinAt
  · have hx_front : x ∈ frontier (sectorOpen α : Set Plane2) := by
      refine ⟨hx, ?_⟩
      rwa [(sectorOpen α).isOpen.interior_eq]
    have hx_zero : sectorDirichletModeExt α m k x = 0 :=
      sectorDirichletModeExt_eq_zero_of_mem_frontier m k hx_front
    rw [ContinuousWithinAt, hx_zero]
    suffices hfull : Tendsto (sectorDirichletModeExt α m k) (𝓝 x) (𝓝 0) from
      hfull.mono_left nhdsWithin_le_nhds
    have hν_pos : 0 < sectorDirichletOrder α m := sectorDirichletOrder_pos hα m
    have hfb_cont : Continuous (Real.fourierBesselMode (sectorDirichletOrder α m) k) :=
      Real.continuous_fourierBesselMode hν_pos.le k
    by_cases hx0 : x = 0
    · subst hx0
      have hfb0 : Real.fourierBesselMode (sectorDirichletOrder α m) k 0 = 0 := by
        rw [Real.fourierBesselMode_def, mul_zero, Real.besselJ_zero,
          ite_eq_right hν_pos.ne', zero_div]
      have ht_bound : Tendsto (fun y : Plane2 ↦
          √(2 / α) * |Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖|)
          (𝓝 (0 : Plane2)) (𝓝 0) := by
        have h := ((hfb_cont.comp (continuous_norm (E := Plane2))).abs.const_mul
          (√(2 / α))).continuousAt (x := (0 : Plane2))
        simpa [norm_zero, hfb0] using h.tendsto
      exact squeeze_zero_norm (fun y ↦ by
        rw [Real.norm_eq_abs]; exact abs_sectorDirichletModeExt_le α m k y) ht_bound
    · have hx_norm_le : ‖x‖ ≤ 1 := norm_le_one_of_mem_closure_sectorOpen hx
      rcases hx_norm_le.eq_or_lt with hnorm1 | hnorm_lt
      · have hfb1 : Real.fourierBesselMode (sectorDirichletOrder α m) k 1 = 0 :=
          Real.fourierBesselMode_one (by linarith) k
        have ht_bound : Tendsto (fun y : Plane2 ↦
            √(2 / α) * |Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖|)
            (𝓝 x) (𝓝 0) := by
          have h := ((hfb_cont.comp (continuous_norm (E := Plane2))).abs.const_mul
            (√(2 / α))).continuousAt (x := x)
          simpa [hnorm1, hfb1] using h.tendsto
        exact squeeze_zero_norm (fun y ↦ by
          rw [Real.norm_eq_abs]; exact abs_sectorDirichletModeExt_le α m k y) ht_bound
      · by_cases hxs : -planeToComplex x ∈ Complex.slitPlane
        · have hle : sectorAngle x ≤ α := sectorAngle_le_of_mem_closure_sectorOpen hx hxs
          have hnot_lt : ¬ sectorAngle x < α := fun hlt ↦
            hx_open (mem_sectorOpen_iff.mpr ⟨hnorm_lt, hxs, hlt⟩)
          have hθ_eq : sectorAngle x = α := le_antisymm hle (not_lt.mp hnot_lt)
          have hsinα : sectorSinMode α m (sectorAngle x) = 0 := by
            rw [hθ_eq, sectorSinMode_def, mul_div_cancel_right₀ _ hα.ne',
              Real.sin_nat_mul_pi, mul_zero]
          have ht_raw : Tendsto (fun y : Plane2 ↦
              |sectorSinMode α m (sectorAngle y) *
                Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖|) (𝓝 x) (𝓝 0) := by
            have hc1 : ContinuousAt (fun y : Plane2 ↦ sectorSinMode α m (sectorAngle y)) x :=
              (contDiff_sectorSinMode α m).continuous.continuousAt.comp
                (contDiffAt_sectorAngle hxs).continuousAt
            have hc2 : ContinuousAt
                (fun y : Plane2 ↦ Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖) x :=
              hfb_cont.continuousAt.comp continuous_norm.continuousAt
            simpa [hsinα] using (hc1.mul hc2).abs.tendsto
          exact squeeze_zero_norm (fun y ↦ by
            rw [Real.norm_eq_abs]
            by_cases hy : y ∈ (sectorOpen α : Set Plane2)
            · rw [sectorDirichletModeExt, Set.indicator_of_mem hy]
            · rw [sectorDirichletModeExt, Set.indicator_of_notMem hy, abs_zero]
              exact abs_nonneg _) ht_raw
        · rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, planeToComplex_re,
            planeToComplex_im, not_or, not_lt, not_ne_iff] at hxs
          have hx1 : x 1 = 0 := by linarith [hxs.2]
          have hx0_nonneg : 0 ≤ x 0 := by linarith [hxs.1]
          have hx0_pos : 0 < x 0 := lt_of_le_of_ne hx0_nonneg fun heq ↦ hx0 <| by
            ext i; fin_cases i
            · exact heq.symm
            · exact hx1
          have ht_ang := tendsto_sectorSinMode_zero_of_tendsto_posReal hα hα2 m hx0_pos hx1
          have ht_rad : Tendsto
              (fun y : Plane2 ↦ Real.fourierBesselMode (sectorDirichletOrder α m) k ‖y‖)
              (𝓝 x) (𝓝 (Real.fourierBesselMode (sectorDirichletOrder α m) k ‖x‖)) :=
            (hfb_cont.continuousAt.comp continuous_norm.continuousAt).tendsto
          have hprod := ht_ang.mul ht_rad
          rw [zero_mul] at hprod
          refine hprod.congr fun y ↦ ?_
          by_cases hy : y ∈ (sectorOpen α : Set Plane2)
          · simp [sectorDirichletModeExt, hy]
          · simp [sectorDirichletModeExt, hy]

private lemma exists_w1p0_sectorDirichletMode {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    (m k : ℕ) :
    ∃ u : W1p0 volume (sectorOpen α) 2,
      W1p.value (u : W1p volume (sectorOpen α) 2)
        =ᵐ[volume.restrict (sectorOpen α : Set Plane2)] sectorDirichletModeExt α m k ∧
      ∀ v : W1p0 volume (sectorOpen α) 2,
        dirichletBilin u v = (sectorDirichletFreq α m k) ^ 2 * dirichletL2Inner u v := by
  obtain ⟨u, hu_val, hu_eig⟩ := exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq
    (mu := volume) (Omega := sectorOpen α) (w := sectorDirichletModeExt α m k)
    (kappa := (sectorDirichletFreq α m k) ^ 2)
    (isBounded_sectorOpen α)
    (contDiffOn_sectorDirichletModeExt hα m k)
    (continuousOn_closure_sectorDirichletModeExt hα hα2 m k)
    (fun _ hx ↦ sectorDirichletModeExt_eq_zero_of_mem_frontier m k hx)
    (fun _ hx ↦ laplacian_sectorDirichletModeExt hα m k hx)
  refine ⟨u, hu_val, fun v ↦ ?_⟩
  rw [dirichletBilin_eq_energyFormH1, hu_eig v, dirichletL2Inner_def]

end SectorDirichletModes

/-! ### 2. Exact Dirichlet Spectral Counting Formulas on `sectorOpen α` -/

section SectorSpectralCounting

private lemma besselZero_index_sub_quarter_le_sector {ν R : ℝ} (hν : 0 ≤ ν) {k : ℕ} (hk1 : 1 ≤ k)
    (hle : paperBesselZero ν k ≤ R) : (k : ℝ) - 1 / 4 ≤ R := by
  rw [paperBesselZero_def] at hle
  have hw := Real.sqrt_sub_quarter_sq_add_sq_le_besselJOrderZero hν hk1
  have h1 : √(((k : ℝ) - 1 / 4) ^ 2) ≤ √(((k : ℝ) - 1 / 4) ^ 2 + ν ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [sq_nonneg ν])
  have hk_ge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  rw [Real.sqrt_sq (by linarith)] at h1
  exact (h1.trans hw).trans hle

private lemma finite_sectorDirichletFreq_sublevel {α : ℝ} (hα : 0 < α) (R : ℝ) :
    {p : ℕ × ℕ | (sectorDirichletFreq α p.1 p.2) ^ 2 ≤ R}.Finite := by
  set M : ℕ := ⌊α * √(max 0 R) / Real.pi⌋₊ + 1
  set K : ℕ := ⌊√(max 0 R) + 1⌋₊ + 1
  refine ((Set.finite_Iio M).prod (Set.finite_Iio K)).subset fun ⟨m, k⟩ hp ↦ ?_
  dsimp only [mem_ofPred_eq, sectorDirichletFreq] at hp
  rw [← paperBesselZero_def] at hp
  have hR_le : R ≤ max 0 R := le_max_right 0 R
  have hsq : paperBesselZero (sectorDirichletOrder α m) (k + 1) ≤ √(max 0 R) :=
    Real.le_sqrt_of_sq_le (hp.trans hR_le)
  have hν_nn : 0 ≤ sectorDirichletOrder α m := (sectorDirichletOrder_pos hα m).le
  have hm_lt : (m : ℝ) < α * √(max 0 R) / Real.pi := by
    have hlt := lt_paperBesselZero hν_nn (Nat.succ_pos k)
    have h1 : sectorDirichletOrder α m < √(max 0 R) := hlt.trans_le hsq
    dsimp only [sectorDirichletOrder] at h1
    have h2 : ((m + 1 : ℕ) : ℝ) * Real.pi < α * √(max 0 R) := by
      have := (div_lt_iff₀ hα).mp h1; linarith
    have h3 : ((m + 1 : ℕ) : ℝ) < α * √(max 0 R) / Real.pi := (lt_div_iff₀ Real.pi_pos).mpr h2
    push_cast at h3; linarith
  have hk_le : (k : ℝ) ≤ √(max 0 R) + 1 := by
    have hk1 := besselZero_index_sub_quarter_le_sector hν_nn (Nat.succ_pos k) hsq
    push_cast at hk1; linarith
  exact ⟨Nat.lt_succ_of_le (Nat.le_floor hm_lt.le), Nat.lt_succ_of_le (Nat.le_floor hk_le)⟩

/-- Unconditional even Bessel-zero formula for the Dirichlet frequency counting function
$\mathcal{N}^{\mathrm{D}}_{S_\alpha}(\lambda)$ on any open circular sector $S_\alpha$
($0 < \alpha \le 2\pi$) and every $\lambda \in \mathbb{R}$. -/
theorem dirichletFreqCounting_sectorOpen_eq_abs {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    (lam : ℝ) :
    dirichletFreqCounting (sectorOpen α) lam =
      ∑ m ∈ Finset.Icc 1 ⌊α * |lam| / Real.pi⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / α) k ≤ |lam|}.ncard := by
  let b₁ := sectorSinHilbertBasis hα0
  let b₂ : ℕ → HilbertBasis ℕ ℝ (Lp ℝ 2 Real.radialMeasure) :=
    fun m ↦ Real.fourierBesselWeightedHilbertBasis ℝ (sectorDirichletOrder_pos hα0 m).le
  obtain ⟨b, hb⟩ := exists_sector_polar_hilbertBasis hα2 b₁ b₂
  let uW : ℕ × ℕ → W1p0 volume (sectorOpen α) 2 :=
    fun p ↦ (exists_w1p0_sectorDirichletMode hα0 hα2 p.1 p.2).choose
  have huW_val (p : ℕ × ℕ) :
      W1p.value (uW p : W1p volume (sectorOpen α) 2) = b p := by
    refine Lp.ext ?_
    have h1 := (exists_w1p0_sectorDirichletMode hα0 hα2 p.1 p.2).choose_spec.1
    have h2 : (b p : Plane2 → ℝ) =ᵐ[volume.restrict (sectorOpen α : Set Plane2)]
        fun x ↦ sectorSinMode α p.1 (sectorAngle x) *
          Real.fourierBesselMode (sectorDirichletOrder α p.1) p.2 ‖x‖ := by
      rw [hb p]
      exact coeFn_compSectorPolar_prodMul hα2 (coeFn_sectorSinHilbertBasis hα0 p.1) (by
        rw [Real.coe_fourierBesselWeightedHilbertBasis]
        simpa [RCLike.algebraMap_eq_ofReal] using
          Real.coeFn_fourierBesselModeLp ℝ (sectorDirichletOrder_pos hα0 p.1).le p.2)
    filter_upwards [h1, h2, ae_restrict_mem (sectorOpen α).isOpen.measurableSet] with x hx1 hx2 hxS
    rw [hx1, hx2]
    dsimp only [sectorDirichletModeExt]
    rw [Set.indicator_of_mem hxS]
  have huW_eig (p : ℕ × ℕ) (v : W1p0 volume (sectorOpen α) 2) :
      dirichletBilin (uW p) v =
        (sectorDirichletFreq α p.1 p.2) ^ 2 * dirichletL2Inner (uW p) v :=
    (exists_w1p0_sectorDirichletMode hα0 hα2 p.1 p.2).choose_spec.2 v
  let κ₀ : ℕ × ℕ → ℝ := fun p ↦ (sectorDirichletFreq α p.1 p.2) ^ 2
  obtain ⟨e, he_mono⟩ := exists_equiv_monotone_comp_of_finite_setOf_le κ₀
    (finite_sectorDirichletFreq_sublevel hα0)
  have he_tend :=
    tendsto_comp_atTop_of_finite_setOf_le (finite_sectorDirichletFreq_sublevel hα0) e.injective
  let B : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (sectorOpen α : Set Plane2))) :=
    HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
      rw [e.surjective.range_comp]; exact b.dense_span.ge)
  have hB_apply (n : ℕ) : B n = b (e n) := by
    simp [B]
  have hident := dirichletVariationalEigenvalue_and_counting_of_hilbertBasis
    (Omega := sectorOpen α) (basis := B) he_mono he_tend (eigvec := uW ∘ e)
    (fun n ↦ (huW_val (e n)).trans (hB_apply n).symm)
    (fun n w ↦ huW_eig (e n) w)
  rw [dirichletFreqCounting_def, hident.2.2.1 (lam ^ 2),
    show ({n : ℕ | (κ₀ ∘ e) n ≤ lam ^ 2}).ncard = ({p : ℕ × ℕ | κ₀ p ≤ lam ^ 2}).ncard by
      rw [← Set.ncard_image_of_injective _ e.injective]; congr 1; ext p
      exact ⟨fun ⟨n, hn, hnp⟩ ↦ hnp ▸ hn,
        fun hp ↦ ⟨e.symm p, by simpa using hp, e.apply_symm_apply p⟩⟩]
  have hsq_iff (p : ℕ × ℕ) :
      κ₀ p ≤ lam ^ 2 ↔ paperBesselZero (((p.1 + 1 : ℕ) : ℝ) * Real.pi / α) (p.2 + 1) ≤ |lam| := by
    dsimp only [κ₀, sectorDirichletFreq, sectorDirichletOrder]
    rw [← paperBesselZero_def, sq_le_sq,
      abs_of_pos (paperBesselZero_pos (by positivity) (Nat.succ_pos p.2))]
  set M : ℕ := ⌊α * |lam| / Real.pi⌋₊
  let Sk : ℕ → Set ℕ := fun m ↦ {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / α) k ≤ |lam|}
  have hSk_fin (m : ℕ) : (Sk m).Finite := by
    set K : ℕ := ⌊|lam| + 1⌋₊ + 1
    refine (Set.finite_Iio K).subset fun k ⟨hk1, hkle⟩ ↦ ?_
    have h1 := besselZero_index_sub_quarter_le_sector
      (by positivity : 0 ≤ (m : ℝ) * Real.pi / α) hk1 hkle
    exact Nat.lt_succ_of_le (Nat.le_floor (by linarith))
  classical
  let Fset : Finset (ℕ × ℕ) :=
    (Finset.Icc 1 M).biUnion fun m ↦ (hSk_fin m).toFinset.image fun k ↦ (m - 1, k - 1)
  have hset_eq : {p : ℕ × ℕ | κ₀ p ≤ lam ^ 2} = (Fset : Set (ℕ × ℕ)) := by
    ext ⟨m0, k0⟩
    simp only [mem_ofPred_eq, hsq_iff, Fset, Finset.coe_biUnion, Finset.coe_image,
      Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe, Finset.mem_Icc, Set.mem_image, Sk]
    refine ⟨fun hle ↦ ?_, ?_⟩
    · have hm_lt : ((m0 + 1 : ℕ) : ℝ) < α * |lam| / Real.pi := by
        have hlt := lt_paperBesselZero (sectorDirichletOrder_pos hα0 m0).le (Nat.succ_pos k0)
        have h1 : ((m0 + 1 : ℕ) : ℝ) * Real.pi / α < |lam| := hlt.trans_le hle
        have h2 : ((m0 + 1 : ℕ) : ℝ) * Real.pi < α * |lam| := by
          have := (div_lt_iff₀ hα0).mp h1; linarith
        exact (lt_div_iff₀ Real.pi_pos).mpr h2
      refine ⟨m0 + 1, ⟨Nat.succ_pos m0, Nat.le_floor hm_lt.le⟩, k0 + 1, ⟨Nat.succ_pos k0, hle⟩, ?_⟩
      simp
    · rintro ⟨m, ⟨hm1, _⟩, k, ⟨hk1, hle⟩, hmk⟩
      injection hmk with hm_eq hk_eq
      have hm_eq' : m0 + 1 = m := by omega
      have hk_eq' : k0 + 1 = k := by omega
      rwa [hm_eq', hk_eq']
  rw [hset_eq, Set.ncard_coe_finset, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.card_image_of_injOn]
    · rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hk₁ hk₂
      have hsub : k₁ - 1 = k₂ - 1 := congrArg Prod.snd heq
      have h1 : 1 ≤ k₁ := hk₁.1
      have h2 : 1 ≤ k₂ := hk₂.1
      omega
  · intro m₁ hm₁ m₂ hm₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image, Set.Finite.mem_toFinset] at hp₁ hp₂
    rcases hp₁ with ⟨k₁, _, rfl⟩
    rcases hp₂ with ⟨k₂, _, heq⟩
    have hsub : m₂ - 1 = m₁ - 1 := congrArg Prod.fst heq
    have h1 := (Finset.mem_Icc.mp hm₁).1
    have h2 := (Finset.mem_Icc.mp hm₂).1
    exact hne (by omega)

/-- Exact Bessel-zero representation of the Dirichlet frequency counting function on any planar open
circular sector $S_\alpha$ ($0 < \alpha \le 2\pi$) for $\lambda \ge 0$. -/
theorem dirichletFreqCounting_sectorOpen_eq {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    dirichletFreqCounting (sectorOpen α) lam =
      ∑ m ∈ Finset.Icc 1 ⌊α * lam / Real.pi⌋₊,
        {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / α) k ≤ lam}.ncard := by
  rw [dirichletFreqCounting_sectorOpen_eq_abs hα0 hα2 lam, abs_of_nonneg hlam]

/-- Zero-frequency vanishing $\mathcal{N}^{\mathrm{D}}_{S_\alpha}(0) = 0$ on any planar open
circular sector $S_\alpha$ ($0 < \alpha \le 2\pi$). -/
@[simp, grind =]
theorem dirichletFreqCounting_sectorOpen_zero {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    dirichletFreqCounting (sectorOpen α) 0 = 0 := by
  rw [dirichletFreqCounting_sectorOpen_eq hα0 hα2 le_rfl, mul_zero, zero_div, Nat.floor_zero]
  simp

end SectorSpectralCounting

/-! ### 3. Dirichlet Pólya's Conjecture for Planar Circular Sectors -/

section SectorPolyaDirichlet

/-- **Strict Dirichlet Pólya inequality for sectors containing a half-disk**: for
$\alpha \in [\pi, 2\pi]$ and $\lambda > 0$,
$\mathcal{N}^{\mathrm{D}}_{S_\alpha}(\lambda) < \alpha \lambda^2 / (8\pi)$. -/
theorem dirichletFreqCounting_sectorOpen_lt_of_pi_le {α lam : ℝ} (hα1 : Real.pi ≤ α)
    (hα2 : α ≤ 2 * Real.pi) (hlam : 0 < lam) :
    (dirichletFreqCounting (sectorOpen α) lam : ℝ) < α * lam ^ 2 / (8 * Real.pi) := by
  rw [dirichletFreqCounting_sectorOpen_eq (Real.pi_pos.trans_le hα1) hα2 hlam.le]
  exact sum_ncard_paperBesselZero_sector_lt hα1 hlam

/-- **Strict Dirichlet Pólya inequality for arbitrary circular sectors**: for every aperture
$\alpha \in (0, 2\pi]$ and every $\lambda > 0$,
$\mathcal{N}^{\mathrm{D}}_{S_\alpha}(\lambda) < \alpha \lambda^2 / (8\pi)$. -/
theorem dirichletFreqCounting_sectorOpen_lt {α lam : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi)
    (hlam : 0 < lam) :
    (dirichletFreqCounting (sectorOpen α) lam : ℝ) < α * lam ^ 2 / (8 * Real.pi) := by
  rcases le_or_gt Real.pi α with hα1 | hα_lt
  · exact dirichletFreqCounting_sectorOpen_lt_of_pi_le hα1 hα2 hlam
  · set ℓ : ℕ := ⌊2 * Real.pi / α⌋₊
    have hdiv_gt2 : (2 : ℝ) < 2 * Real.pi / α := (lt_div_iff₀ hα0).mpr (by linarith)
    have hℓ_ge2 : 2 ≤ ℓ := Nat.le_floor hdiv_gt2.le
    have hℓ_ge1 : 1 ≤ ℓ := by omega
    have hℓα_le : (ℓ : ℝ) * α ≤ 2 * Real.pi :=
      (le_div_iff₀ hα0).mp (Nat.floor_le (by positivity))
    have hℓα_ge : Real.pi ≤ (ℓ : ℝ) * α := by
      have hlt_succ : 2 * Real.pi / α < (ℓ : ℝ) + 1 := Nat.lt_floor_add_one (2 * Real.pi / α)
      have h1 : 2 * Real.pi < ((ℓ : ℝ) + 1) * α := (div_lt_iff₀ hα0).mp hlt_succ
      linarith
    have htil := isCongruentOpenTiling_sectorOpen_mul hℓ_ge1 hℓα_le
    have hstrict := strict_freqPolyaDirichlet_of_isCongruentOpenTiling (by omega : 1 ≤ 2)
      (isBounded_sectorOpen ((ℓ : ℝ) * α))
      (fun μ hμ ↦ by
        rw [weylTerm_sectorOpen (Real.pi_pos.le.trans hℓα_ge) hℓα_le μ]
        exact dirichletFreqCounting_sectorOpen_lt_of_pi_le hℓα_ge hℓα_le hμ)
      htil lam hlam
    rwa [weylTerm_sectorOpen hα0.le hα2 lam] at hstrict

/-- Every open circular sector $S_\alpha$ with aperture $\alpha \in (0, 2\pi]$ satisfies Pólya's
conjecture for the Dirichlet Laplacian. -/
theorem satisfiesPolyaDirichlet_sectorOpen {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2 * Real.pi) :
    PDE.SatisfiesPolyaDirichlet (sectorOpen α) := by
  refine satisfiesPolyaDirichlet_of_strict_freqCounting (by omega : 1 ≤ 2)
    (nonempty_sectorOpen_iff.mpr hα0) (isBounded_sectorOpen α) fun lam hlam ↦ ?_
  rw [weylTerm_sectorOpen hα0.le hα2 lam]
  exact dirichletFreqCounting_sectorOpen_lt hα0 hα2 hlam

/-- Dirichlet bracketing comparison for the slit disk $S_{2\pi} \subset \mathbb{D}$:
$\mathcal{N}^{\mathrm{D}}_{S_{2\pi}}(\lambda) \le \mathcal{N}^{\mathrm{D}}_{\mathbb{D}}(\lambda)$
for every $\lambda \in \mathbb{R}$. -/
theorem dirichletFreqCounting_sectorOpen_two_pi_le_unitDiskOpen (lam : ℝ) :
    dirichletFreqCounting (sectorOpen (2 * Real.pi)) lam ≤
      dirichletFreqCounting unitDiskOpen lam := by
  have htil := isCongruentOpenTiling_sectorOpen_unitDiskOpen (le_rfl : 1 ≤ 1)
  rw [Nat.cast_one, div_one] at htil
  have h := mul_dirichletFreqCounting_le_of_isCongruentOpenTiling (by omega : 1 ≤ 2)
    (by rw [coe_unitBallOpen]; exact Metric.isBounded_ball) htil lam
  rw [Nat.cast_one, one_mul] at h
  exact_mod_cast h

/-- Direct Dirichlet-bracketing proof of the strict Dirichlet Pólya inequality on the slit disk
$S_{2\pi}$ from the strict Dirichlet Pólya inequality on the unit disk $\mathbb{D}$. -/
theorem dirichletFreqCounting_sectorOpen_two_pi_lt_of_bracketing {lam : ℝ} (hlam : 0 < lam) :
    (dirichletFreqCounting (sectorOpen (2 * Real.pi)) lam : ℝ) <
      2 * Real.pi * lam ^ 2 / (8 * Real.pi) := by
  have hle : (dirichletFreqCounting (sectorOpen (2 * Real.pi)) lam : ℝ) ≤
      (dirichletFreqCounting unitDiskOpen lam : ℝ) :=
    Nat.cast_le.mpr (dirichletFreqCounting_sectorOpen_two_pi_le_unitDiskOpen lam)
  have hlt := dirichletFreqCounting_unitBallOpen_lt_unitBallWeylTerm (le_rfl : 2 ≤ 2) hlam
  rw [unitBallWeylTerm_two] at hlt
  have hrhs : lam ^ 2 / 4 = 2 * Real.pi * lam ^ 2 / (8 * Real.pi) := by
    field_simp [Real.pi_pos.ne']; ring
  exact hle.trans_lt (hrhs ▸ hlt)

end SectorPolyaDirichlet

/-! ### 4. Source Erratum Counterexample -/

section ErrataCounterexample

/-- Counterexample to omitting $\lambda \ge 0$ in the sector Dirichlet Bessel-zero counting formula:
on the open half-disk $S_\pi$ at $\lambda = -4$,
$\mathcal{N}^{\mathrm{D}}_{S_\pi}(-4) = \mathcal{N}^{\mathrm{D}}_{S_\pi}(4) > 0$, whereas every
Bessel-zero count $\#\{k \ge 1 : j_{m\pi/\pi, k} \le -4\}$ vanishes since $j_{\nu, k} > 0$. -/
theorem dirichletFreqCounting_sectorOpen_pi_neg_four_pos :
    0 < dirichletFreqCounting (sectorOpen Real.pi) (-4) := by
  rw [dirichletFreqCounting_neg,
    dirichletFreqCounting_sectorOpen_eq Real.pi_pos (by linarith [Real.pi_pos])
      (by norm_num : (0 : ℝ) ≤ 4)]
  have h1_lt : paperBesselZero ((1 : ℕ) * Real.pi / Real.pi) 1 < 4 := by
    rw [mul_div_cancel_right₀ _ Real.pi_pos.ne', Nat.cast_one]
    have h := Real.besselJOrderZero_lt_add_half_sub_quarter_mul_pi
      (by norm_num : (1 / 2 : ℝ) < 1) (le_rfl : 1 ≤ 1)
    rw [paperBesselZero_def]; push_cast at h; linarith [Real.pi_lt_d2]
  have hfin : {k : ℕ | 1 ≤ k ∧ paperBesselZero (((1 : ℕ) : ℝ) * Real.pi / Real.pi) k ≤ 4}.Finite :=
    (Set.finite_Iio 6).subset fun k ⟨hk1, hk4⟩ ↦ by
      have hk_lt : (k : ℝ) < 6 := by
        linarith [besselZero_index_sub_quarter_le_sector (by positivity) hk1 hk4]
      exact_mod_cast hk_lt
  have hpos1 :
      0 < {k : ℕ | 1 ≤ k ∧ paperBesselZero (((1 : ℕ) : ℝ) * Real.pi / Real.pi) k ≤ 4}.ncard :=
    (Set.ncard_pos hfin).mpr ⟨1, le_rfl, h1_lt.le⟩
  have hmem : 1 ∈ Finset.Icc 1 ⌊Real.pi * 4 / Real.pi⌋₊ := by
    rw [Finset.mem_Icc, mul_div_cancel_left₀ _ Real.pi_pos.ne']
    exact ⟨le_rfl, Nat.le_floor (by norm_num)⟩
  exact hpos1.trans_le (Finset.single_le_sum
    (f := fun m : ℕ ↦ {k : ℕ | 1 ≤ k ∧ paperBesselZero ((m : ℝ) * Real.pi / Real.pi) k ≤ 4}.ncard)
    (fun _ _ ↦ Nat.zero_le _) hmem)

end ErrataCounterexample

end Papers.arxiv_2203_07696

end
