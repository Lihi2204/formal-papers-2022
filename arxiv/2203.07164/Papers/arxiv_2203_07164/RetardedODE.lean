/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanin Al Jebawy, Abdellatif Elbadia, Faouzi
   Triki, "Inverse moving point source problem for the wave equation", arXiv:2203.07164,
   https://arxiv.org/abs/2203.07164, DOI: https://doi.org/10.1088/1361-6420/ac9999. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Wave.LienardWiechert.Potential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Distribution.Support

/-!
# Boundary Wavefront Arrival, Retarded-Time ODE, and Erratum Disproofs

Sections 1–2 and post-wavefront bounds for `arXiv:2203.07164` on bounded open
$\Omega \subseteq \mathbb{R}^3$ containing $\overline{D}$ and subsonic $b : [0, S] \to D$:
geometry and horizons (`\eqref{T}`, `\eqref{T1}`), forward field (`\eqref{phi}`, `\eqref{sln}`),
wavefront arrival (`\eqref{tx}`, `\eqref{relationtx}`), $L^\infty$ bounds, Section 2 ODE
(`\eqref{ODE}`, Proposition 2.2), global integral equation for $\max(0, r(x, t))$, and
disproofs for the `\eqref{sln}` prefactor and wavefront $C^1$ regularity discrepancies.

## Main declarations

* `Papers.arxiv_2203_07164.boundarySourceDist`,
  `Papers.arxiv_2203_07164.propagationThreshold`,
  `Papers.arxiv_2203_07164.obsHorizon`, `Papers.arxiv_2203_07164.exitArrivalTime`,
  `Papers.arxiv_2203_07164.frontier_nonempty_of_open_bdd_nonempty`,
  `Papers.arxiv_2203_07164.boundarySourceDist_pos`,
  `Papers.arxiv_2203_07164.boundarySourceDist_le_norm_sub`,
  `Papers.arxiv_2203_07164.norm_sub_le_diam_of_frontier_mem`,
  `Papers.arxiv_2203_07164.propagationThreshold_pos`,
  `Papers.arxiv_2203_07164.div_boundarySourceDist_le_propagationThreshold`,
  `Papers.arxiv_2203_07164.propagationThreshold_le_diam_div`,
  `Papers.arxiv_2203_07164.div_norm_sub_le_propagationThreshold`,
  `Papers.arxiv_2203_07164.exitArrivalTime_le_obsHorizon`,
  `Papers.arxiv_2203_07164.add_sSup_frontier_le_obsHorizon`.
* `Papers.arxiv_2203_07164.nonneg_of_norm_derivWithin_le`,
  `Papers.arxiv_2203_07164.movingSourceField`, `Papers.arxiv_2203_07164.movingSourceDist`,
  `Papers.arxiv_2203_07164.wavefrontArrivalTime`,
  `Papers.arxiv_2203_07164.wavefrontArrivalTime_congr`,
  `Papers.arxiv_2203_07164.wavefrontArrivalTime_congr_Icc`,
  `Papers.arxiv_2203_07164.isVanishingOn_movingSourceDist_lt_zero`,
  `Papers.arxiv_2203_07164.waveOpDist_movingSourceDist`,
  `Papers.arxiv_2203_07164.waveOpDist_movingSourceDist_apply_Ioo`,
  `Papers.arxiv_2203_07164.isVanishingOn_sub_movingSourceDist_of_waveOpDist`,
  `Papers.arxiv_2203_07164.continuous_timeSlice_movingSourceField_memLp_two`.
* `Papers.arxiv_2203_07164.retardedTime_movingSource_mem_Icc`,
  `Papers.arxiv_2203_07164.dopplerFactorWithin_bounds_of_subsonic`,
  `Papers.arxiv_2203_07164.hasDerivWithinAt_retardedTime_movingSource`,
  `Papers.arxiv_2203_07164.derivWithin_retardedTime_movingSource`,
  `Papers.arxiv_2203_07164.contDiffOn_retardedTime_movingSource`,
  `Papers.arxiv_2203_07164.zeroSet_movingSourceField_Ioo`,
  `Papers.arxiv_2203_07164.wavefrontArrivalTime_movingSourceField`,
  `Papers.arxiv_2203_07164.norm_sub_zero_eq_mul_wavefrontArrivalTime`,
  `Papers.arxiv_2203_07164.wavefrontArrivalTime_mem_Ioo`,
  `Papers.arxiv_2203_07164.retardedTime_at_wavefrontArrivalTime`,
  `Papers.arxiv_2203_07164.movingSourceField_ge_of_mem_Icc`,
  `Papers.arxiv_2203_07164.movingSourceField_le_of_mem_Icc`,
  `Papers.arxiv_2203_07164.memLp_top_movingSourceField`.
* `Papers.arxiv_2203_07164.IsRetardedODESolOn`,
  `Papers.arxiv_2203_07164.isRetardedODESolOn_retardedTime_of_mem_Ioc`,
  `Papers.arxiv_2203_07164.isRetardedODESolOn_retardedTime`,
  `Papers.arxiv_2203_07164.isRetardedODESolOn_retardedTime_Icc`,
  `Papers.arxiv_2203_07164.eqOn_of_isRetardedODESolOn_of_continuousOn`,
  `Papers.arxiv_2203_07164.exists_isRetardedODESolOn`,
  `Papers.arxiv_2203_07164.eqOn_of_isRetardedODESolOn`,
  `Papers.arxiv_2203_07164.existsUnique_isRetardedODESolOn`,
  `Papers.arxiv_2203_07164.reconstructedRetardedTime`,
  `Papers.arxiv_2203_07164.lipschitzWith_reconstructedRetardedTime`,
  `Papers.arxiv_2203_07164.reconstructedRetardedTime_eq_integral`,
  `Papers.arxiv_2203_07164.paperTypoPotentialFun`,
  `Papers.arxiv_2203_07164.erratum1_sln_prefactor_disproof`,
  `Papers.arxiv_2203_07164.erratum1_wavefront_not_contDiffOn_disproof`.

## Source correspondence

* `main.tex` (`arXiv:2203.07164`): Sections 1–2
  (`\eqref{phi}`–Proposition 2.2) and Section 4 (lines 397, 415, 424).

## Formalization Notes

* `\eqref{sln}` (line 213) prints `4\pi c` instead of `4\pi`
  (`Papers.arxiv_2203_07164.erratum1_sln_prefactor_disproof`); lines 211 and 282 claim `C^1`
  regularity across the initial wavefront `t = t_x`
  (`Papers.arxiv_2203_07164.erratum1_wavefront_not_contDiffOn_disproof`).
-/

public section

noncomputable section

open Complex Distribution Filter Function LienardWiechert MeasureTheory Metric Set TauCeti
  TopologicalSpace Topology WithLp
open scoped ContDiff Distributions ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_07164

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "Spacetime3" => PaperLib.Spacetime 3

/-! ### Section 1: Domain geometry and observation horizons -/

/-- Euclidean distance $\mathrm{dist}(\partial\Omega, D)$ between `frontier Ω` and `D`. -/
def boundarySourceDist (Ω D : Set E3) : ℝ :=
  sInf {d : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ D, d = ‖x - y‖}

theorem boundarySourceDist_def (Ω D : Set E3) : boundarySourceDist Ω D = sInf
    {d : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ D, d = ‖x - y‖} := by rfl

/-- Maximal light-travel time
$T_0 = \sup_{x \in \partial\Omega,\, y \in D} \|x - y\| / c$. -/
def propagationThreshold (Ω D : Set E3) (c : ℝ) : ℝ :=
  sSup {s : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ D, s = ‖x - y‖ / c}

theorem propagationThreshold_def (Ω D : Set E3) (c : ℝ) : propagationThreshold Ω D c = sSup
    {s : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ D, s = ‖x - y‖ / c} := by rfl

/-- Extended boundary observation horizon $T_{\mathrm{obs}} = T + T_0$. -/
def obsHorizon (Ω D : Set E3) (T c : ℝ) : ℝ := T + propagationThreshold Ω D c

theorem obsHorizon_def (Ω D : Set E3) (T c : ℝ) :
    obsHorizon Ω D T c = T + propagationThreshold Ω D c := by rfl

@[grind =]
theorem obsHorizon_apply (Ω D : Set E3) (T c : ℝ) :
    obsHorizon Ω D T c = T + propagationThreshold Ω D c := by rfl

/-- Boundary arrival time $T_x = T + \|x - b(T)\| / c$ at `x` of the wave emitted at `T`. -/
def exitArrivalTime (c : ℝ) (b : ℝ → E3) (T : ℝ) (x : E3) : ℝ := T + ‖x - b T‖ / c

theorem exitArrivalTime_def (c : ℝ) (b : ℝ → E3) (T : ℝ) (x : E3) :
    exitArrivalTime c b T x = T + ‖x - b T‖ / c := by rfl

@[grind =]
theorem exitArrivalTime_apply (c : ℝ) (b : ℝ → E3) (T : ℝ) (x : E3) :
    exitArrivalTime c b T x = T + ‖x - b T‖ / c := by rfl

@[simp, grind =]
theorem exitArrivalTime_eq_arrivalTimeMap (c : ℝ) (b : ℝ → E3) (T : ℝ) (x : E3) :
    exitArrivalTime c b T x = arrivalTimeMap c b x T := by
  rw [exitArrivalTime_apply, arrivalTimeMap_apply]

/-- Nonempty bounded open `Ω ⊆ ℝ³` has nonempty `frontier Ω` and `0 < Metric.diam Ω`. -/
theorem frontier_nonempty_of_open_bdd_nonempty {Ω : Set E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_ne : Ω.Nonempty) :
    (frontier Ω).Nonempty ∧ 0 < Metric.diam Ω := by
  obtain ⟨p, hp⟩ := hΩ_ne; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open p hp
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall p; let u : E3 := EuclideanSpace.single 0 (1 : ℝ)
  have hu : ‖u‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have hhalf : p + (ε / 2) • u ∈ Ω := hball <| by
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, hu, mul_one,
      abs_of_nonneg (by positivity)]; linarith
  refine ⟨?_, (show 0 < dist (p + (ε / 2) • u) p by
    rw [dist_self_add_left, norm_smul, Real.norm_eq_abs, hu, mul_one, abs_of_pos (half_pos hε)]
    exact half_pos hε).trans_le (Metric.dist_le_diam_of_mem hΩ_bdd hhalf hp)⟩
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ p + s • u ∈ Ω}; let γ : ℝ → E3 := fun s ↦ p + s • u
  have hS_bdd : BddAbove S := ⟨R, fun s hs ↦ by
    have hd := mem_closedBall.mp (hR hs.2)
    rwa [dist_self_add_left, norm_smul, Real.norm_eq_abs, hu, mul_one, abs_of_nonneg hs.1] at hd⟩
  refine ⟨γ (sSup S), hΩ_open.frontier_eq ▸ ⟨closure_mono (by rintro _ ⟨s, hs, rfl⟩; exact hs.2)
    (mem_closure_image (by fun_prop : Continuous γ).continuousAt
      (csSup_mem_closure ⟨ε / 2, by positivity, hhalf⟩ hS_bdd)), fun hin ↦ ?_⟩⟩
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.isOpen_iff.mp hΩ_open (γ (sSup S)) hin
  have hs₀ : 0 ≤ sSup S := le_trans (by positivity) (le_csSup hS_bdd ⟨by positivity, hhalf⟩)
  have hδ_mem : γ (sSup S + δ / 2) ∈ Ω := hδ_ball <| by
    rw [mem_ball, dist_eq_norm, show γ (sSup S + δ / 2) - γ (sSup S) = (δ / 2) • u by
      simp only [γ, add_smul]; abel, norm_smul, Real.norm_eq_abs, hu, mul_one,
      abs_of_nonneg (by positivity)]; linarith
  linarith [le_csSup hS_bdd (⟨by linarith, hδ_mem⟩ : sSup S + δ / 2 ∈ S)]

/-- Any `x ∈ frontier Ω` of open `Ω` containing `closure D` is distinct from `y ∈ D`. -/
theorem ne_of_mem_frontier_of_mem {Ω D : Set E3} (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    {x y : E3} (hx : x ∈ frontier Ω) (hy : y ∈ D) : x ≠ y := fun hxy ↦
    (hΩ_open.frontier_eq ▸ (hxy ▸ hx)).2 (hD_sub (subset_closure hy))

/-- Strict positivity `0 <
    boundarySourceDist Ω D`. -/
theorem boundarySourceDist_pos {Ω D : Set E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hD_ne : D.Nonempty) : 0 <
    boundarySourceDist Ω D := by
  obtain ⟨⟨x₁, hx₁⟩, -⟩ := frontier_nonempty_of_open_bdd_nonempty hΩ_open hΩ_bdd
    (hD_ne.mono (subset_closure.trans hD_sub))
  obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E3); obtain ⟨y₁, hy₁⟩ := hD_ne
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.exists_pos_forall_lt_edist
    ((isCompact_closedBall (0 : E3) R).of_isClosed_subset isClosed_closure (hD_sub.trans hR))
    isClosed_frontier (Set.disjoint_left.mpr fun _ hyD hyF ↦
      (hΩ_open.frontier_eq ▸ hyF).2 (hD_sub hyD))
  refine (NNReal.coe_pos.mpr hr_pos).trans_le (le_csInf
    (s := {d : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ D, d = ‖x - y‖})
    ⟨‖x₁ - y₁‖, x₁, hx₁, y₁, hy₁, rfl⟩ fun _ ⟨x, hx, y, hy, h⟩ ↦ ?_)
  have hed : (r : ℝ≥0∞) < edist y x := hr_lt y (subset_closure hy) x hx
  by_contra! hle; rw [h, ← dist_eq_norm, dist_comm] at hle
  exact hed.not_ge ((edist_dist y x).symm ▸ (ENNReal.ofReal_le_ofReal hle.le).trans_eq
    ENNReal.ofReal_coe_nnreal)

/-- Lower bound `boundarySourceDist Ω D ≤ ‖x - y‖` for `x ∈ frontier Ω` and `y ∈ D`. -/
theorem boundarySourceDist_le_norm_sub {Ω D : Set E3} {x y : E3} (hx : x ∈ frontier Ω)
    (hy : y ∈ D) : boundarySourceDist Ω D ≤ ‖x - y‖ :=
  csInf_le ⟨0, by rintro _ ⟨_, _, _, _, rfl⟩; exact norm_nonneg _⟩ ⟨x, hx, y, hy, rfl⟩

/-- Diameter upper bound `‖x - y‖ ≤ Metric.diam Ω` for `x ∈ frontier Ω` and `y ∈ D`. -/
theorem norm_sub_le_diam_of_frontier_mem {Ω D : Set E3} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) {x y : E3} (hx : x ∈ frontier Ω) (hy : y ∈ D) :
    ‖x - y‖ ≤ Metric.diam Ω := by
  rw [← dist_eq_norm, ← Metric.diam_closure]
  exact Metric.dist_le_diam_of_mem hΩ_bdd.closure (frontier_subset_closure hx)
    (subset_closure (hD_sub (subset_closure hy)))

private lemma bddAbove_propagationThresholdSet {Ω D : Set E3} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) {c : ℝ} (hc : 0 < c) :
    BddAbove {s : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ D, s = ‖x - y‖ / c} :=
  ⟨Metric.diam Ω / c, fun _ ⟨_, hx, _, hy, h⟩ ↦
    h ▸ div_le_div_of_nonneg_right (norm_sub_le_diam_of_frontier_mem hΩ_bdd hD_sub hx hy) hc.le⟩

/-- Light-travel bound `‖x - y‖ / c ≤ propagationThreshold Ω D c`. -/
theorem div_norm_sub_le_propagationThreshold {Ω D : Set E3} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) {c : ℝ} (hc : 0 < c) {x y : E3} (hx : x ∈ frontier Ω) (hy : y ∈ D) :
    ‖x - y‖ / c ≤ propagationThreshold Ω D c :=
  le_csSup (bddAbove_propagationThresholdSet hΩ_bdd hD_sub hc) ⟨x, hx, y, hy, rfl⟩

/-- Lower bound `boundarySourceDist Ω D / c ≤ propagationThreshold Ω D c`. -/
theorem div_boundarySourceDist_le_propagationThreshold {Ω D : Set E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hD_ne : D.Nonempty) {c : ℝ}
    (hc : 0 < c) : boundarySourceDist Ω D / c ≤ propagationThreshold Ω D c := by
  obtain ⟨⟨x, hx⟩, -⟩ := frontier_nonempty_of_open_bdd_nonempty hΩ_open hΩ_bdd
    (hD_ne.mono (subset_closure.trans hD_sub))
  obtain ⟨y, hy⟩ := hD_ne
  exact (div_le_div_of_nonneg_right (boundarySourceDist_le_norm_sub hx hy) hc.le).trans
    (div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx hy)

/-- Strict positivity `0 < propagationThreshold Ω D c`. -/
theorem propagationThreshold_pos {Ω D : Set E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hD_ne : D.Nonempty) {c : ℝ}
    (hc : 0 < c) : 0 < propagationThreshold Ω D c :=
  (div_pos (boundarySourceDist_pos hΩ_open hΩ_bdd hD_sub hD_ne) hc).trans_le
    (div_boundarySourceDist_le_propagationThreshold hΩ_open hΩ_bdd hD_sub hD_ne hc)

/-- Diameter upper bound `propagationThreshold Ω D c ≤ Metric.diam Ω / c`. -/
theorem propagationThreshold_le_diam_div {Ω D : Set E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hD_ne : D.Nonempty) {c : ℝ}
    (hc : 0 < c) : propagationThreshold Ω D c ≤ Metric.diam Ω / c := by
  obtain ⟨⟨x₀, hx₀⟩, -⟩ := frontier_nonempty_of_open_bdd_nonempty hΩ_open hΩ_bdd
    (hD_ne.mono (subset_closure.trans hD_sub))
  obtain ⟨y₀, hy₀⟩ := hD_ne
  exact csSup_le (s := {s : ℝ | ∃ x ∈ frontier Ω, ∃ y ∈ D, s = ‖x - y‖ / c})
    ⟨‖x₀ - y₀‖ / c, x₀, hx₀, y₀, hy₀, rfl⟩ fun _ ⟨x, hx, y, hy, h⟩ ↦
      h ▸ div_le_div_of_nonneg_right (norm_sub_le_diam_of_frontier_mem hΩ_bdd hD_sub hx hy) hc.le

/-- Upper bound `exitArrivalTime c b T x ≤ obsHorizon Ω D T c` for `x ∈ frontier Ω` and
`b T ∈ D`. -/
theorem exitArrivalTime_le_obsHorizon {Ω D : Set E3} (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) {c : ℝ} (hc : 0 < c) {b : ℝ → E3} {T : ℝ} {x : E3}
    (hx : x ∈ frontier Ω) (hbT : b T ∈ D) : exitArrivalTime c b T x ≤ obsHorizon Ω D T c :=
  add_le_add_right (div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx hbT) T

/-- Uniform supremum form `T + sSup {‖x - b T‖ / c | x ∈ frontier Ω} ≤ obsHorizon Ω D T c`. -/
theorem add_sSup_frontier_le_obsHorizon {Ω D : Set E3} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) {c : ℝ} (hc : 0 < c)
    {b : ℝ → E3} (T : ℝ) (hbT : b T ∈ D) :
    T + sSup {s : ℝ | ∃ x ∈ frontier Ω, s = ‖x - b T‖ / c} ≤ obsHorizon Ω D T c := by
  obtain ⟨⟨x₀, hx₀⟩, -⟩ := frontier_nonempty_of_open_bdd_nonempty hΩ_open hΩ_bdd
    ⟨b T, hD_sub (subset_closure hbT)⟩
  exact add_le_add_right (csSup_le (s := {s : ℝ | ∃ x ∈ frontier Ω, s = ‖x - b T‖ / c})
    ⟨‖x₀ - b T‖ / c, x₀, hx₀, rfl⟩ fun _ ⟨x, hx, h⟩ ↦
      h ▸ div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx hbT) T

/-! ### Forward moving-source field, PDE characterization, and wavefront arrival -/

/-- Automatic nonnegativity `0 ≤ c₀` from a derivative bound on a nonempty closed interval. -/
theorem nonneg_of_norm_derivWithin_le {a b_hi c₀ : ℝ} {γ : ℝ → E3} (hab : a ≤ b_hi)
    (hderiv : ∀ s ∈ Set.Icc a b_hi, ‖derivWithin γ (Set.Icc a b_hi) s‖ ≤ c₀) : 0 ≤ c₀ :=
  (norm_nonneg _).trans (hderiv a ⟨le_rfl, hab⟩)

/-- Forward moving-source scalar field $\phi(x, t)$ radiated by `tangentExtendIcc 0 S b`. -/
def movingSourceField (c lam S : ℝ) (b : ℝ → E3) (x : E3) (t : ℝ) : ℝ :=
  lienardWiechertFun c lam (tangentExtendIcc 0 S b) (WithLp.toLp 2 (x, t))
theorem movingSourceField_def (c lam S : ℝ) (b : ℝ → E3) : movingSourceField c lam S b = fun x t ↦
    lienardWiechertFun c lam (tangentExtendIcc 0 S b) (WithLp.toLp 2 (x, t)) := by rfl
@[simp, grind =] theorem movingSourceField_apply (c lam S : ℝ) (b : ℝ → E3) (x : E3) (t : ℝ) :
    movingSourceField c lam S b x t = lienardWiechertFun c lam (tangentExtendIcc 0 S b)
    (WithLp.toLp 2 (x, t)) := by rfl

/-- Forward moving-source spacetime distribution associated with `tangentExtendIcc 0 S b`. -/
def movingSourceDist (c lam S : ℝ) (b : ℝ → E3) : 𝓓'((⊤ : Opens Spacetime3), ℂ) :=
  lienardWiechertDist c lam (tangentExtendIcc 0 S b)

theorem movingSourceDist_def (c lam S : ℝ) (b : ℝ → E3) :
    movingSourceDist c lam S b = lienardWiechertDist c lam (tangentExtendIcc 0 S b) := by rfl

/-- Wavefront arrival time $t_x = \sup \{t \in (0, S) \mid \varphi(x, t) = 0\}$. -/
def wavefrontArrivalTime (S : ℝ) (φ : E3 → ℝ → ℝ) (x : E3) : ℝ :=
  sSup {t : ℝ | t ∈ Set.Ioo 0 S ∧ φ x t = 0}

theorem wavefrontArrivalTime_def (S : ℝ) (φ : E3 → ℝ → ℝ) (x : E3) :
    wavefrontArrivalTime S φ x = sSup {t : ℝ | t ∈ Set.Ioo 0 S ∧ φ x t = 0} := by rfl

/-- Congruence of `wavefrontArrivalTime` under `Set.EqOn` on `(0, S)`. -/
theorem wavefrontArrivalTime_congr {S : ℝ} {φ₁ φ₂ : E3 → ℝ → ℝ} {x : E3}
    (h : Set.EqOn (φ₁ x) (φ₂ x) (Set.Ioo 0 S)) :
    wavefrontArrivalTime S φ₁ x = wavefrontArrivalTime S φ₂ x := by
  rw [wavefrontArrivalTime_def, wavefrontArrivalTime_def]; congr 1; ext t
  exact and_congr_right fun ht ↦ by rw [h ht]

/-- Congruence of `wavefrontArrivalTime` under `Set.EqOn` on `[0, S]`. -/
theorem wavefrontArrivalTime_congr_Icc {S : ℝ} {φ₁ φ₂ : E3 → ℝ → ℝ} {x : E3}
    (h : Set.EqOn (φ₁ x) (φ₂ x) (Set.Icc 0 S)) :
    wavefrontArrivalTime S φ₁ x = wavefrontArrivalTime S φ₂ x :=
  wavefrontArrivalTime_congr (h.mono Set.Ioo_subset_Icc_self)

section MovingSource
variable {Ω D : Set E3} {S c c₀ lam : ℝ} {b : ℝ → E3} {x : E3}

private lemma lip_ext (hS : 0 < S) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) :
    LipschitzWith ⟨c₀, nonneg_of_norm_derivWithin_le hS.le hderiv⟩ (tangentExtendIcc 0 S b) :=
  lipschitzWith_tangentExtendIcc hS (nonneg_of_norm_derivWithin_le hS.le hderiv) hb_c1 hderiv

private lemma le_exit_of_le (hc : 0 < c) {t : ℝ} (ht : t ≤ S) : t ≤ exitArrivalTime c b S x := by
  rw [exitArrivalTime_apply]; linarith [div_nonneg (norm_nonneg (x - b S)) hc.le]

/-- Causal past vanishing of `movingSourceDist` on `{z : Spacetime3 | z.snd < 0}`. -/
theorem isVanishingOn_movingSourceDist_lt_zero (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (lam : ℝ) :
    IsVanishingOn (movingSourceDist c lam S b) {z : Spacetime3 | z.snd < 0} :=
  isVanishingOn_lienardWiechertDist_lt_zero hc (lip_ext hS hb_c1 hderiv) hc₀c lam

/-- Fundamental distributional wave equation for `movingSourceDist`. -/
theorem waveOpDist_movingSourceDist (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (lam : ℝ) :
    waveOpDist c (movingSourceDist c lam S b) =
      movingPointSourceImpulse lam (tangentExtendIcc 0 S b) :=
  waveOpDist_lienardWiechertDist hc (lip_ext hS hb_c1 hderiv) hc₀c
    (contDiff_one_tangentExtendIcc hS hb_c1) lam

/-- On test functions supported in `ℝ³ × (0, S)`, `waveOpDist c (movingSourceDist c lam S b)`
agrees with `lam * δ(x - b(t))`. -/
theorem waveOpDist_movingSourceDist_apply_Ioo (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (lam : ℝ)
    {φ : 𝓓((⊤ : Opens Spacetime3), ℝ)} (hφ : tsupport φ ⊆ {z : Spacetime3 | z.snd ∈ Set.Ioo 0 S}) :
    waveOpDist c (movingSourceDist c lam S b) φ =
      ((lam * ∫ t in Set.Ioo 0 S, φ (toLp 2 (b t, t)) : ℝ) : ℂ) := by
  rw [waveOpDist_movingSourceDist hS hc hc₀c hb_c1 hderiv,
    movingPointSourceImpulse_apply_of_continuous (lip_ext hS hb_c1 hderiv).continuous]
  congr 2; rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioo 0 S
  · rw [indicator_of_mem ht.1.le, indicator_of_mem ht,
      eqOn_tangentExtendIcc 0 S b (Set.Ioo_subset_Icc_self ht)]
  · rw [indicator_of_notMem ht]
    by_cases hti : t ∈ Set.Ici (0 : ℝ)
    · rw [indicator_of_mem hti]; exact image_eq_zero_of_notMem_tsupport fun hm ↦ ht (hφ hm)
    · rw [indicator_of_notMem hti]

/-- Local-in-time causal uniqueness on `{z : Spacetime3 | z.snd < S}` for `movingSourceDist`. -/
theorem isVanishingOn_sub_movingSourceDist_of_waveOpDist (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (lam : ℝ)
    {U : 𝓓'((⊤ : Opens Spacetime3), ℂ)} (hU_past : IsVanishingOn U {z : Spacetime3 | z.snd < 0})
    (hU_wave : IsVanishingOn (waveOpDist c U -
        movingPointSourceImpulse lam (tangentExtendIcc 0 S b)) {z : Spacetime3 | z.snd < S}) :
    IsVanishingOn (U - movingSourceDist c lam S b) {z : Spacetime3 | z.snd < S} :=
  isVanishingOn_sub_lienardWiechertDist_of_waveOpDist hc (lip_ext hS hb_c1 hderiv) hc₀c
    (contDiff_one_tangentExtendIcc hS hb_c1) lam S hU_past hU_wave

/-- Continuity of `t ↦ movingSourceField c lam S b · t` into `L²(K_set)` on compact `K_set`. -/
theorem continuous_timeSlice_movingSourceField_memLp_two (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (lam : ℝ) {K_set : Set E3}
    (hK_set : IsCompact K_set) (t₀ : ℝ) :
    Tendsto (fun t ↦ eLpNorm (fun x ↦ movingSourceField c lam S b x t -
      movingSourceField c lam S b x t₀) 2 (volume.restrict K_set)) (𝓝 t₀) (𝓝 0) := by
  simpa only [movingSourceField_apply] using continuous_timeSlice_memLp_two hc
    (lip_ext hS hb_c1 hderiv) hc₀c (contDiff_one_tangentExtendIcc hS hb_c1) lam hK_set t₀

/-- Retarded times on `[‖x - b 0‖ / c, exitArrivalTime c b S x]` lie in `[0, S]`. -/
theorem retardedTime_movingSource_mem_Icc {t : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀)
    (ht : t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) :
    retardedTime c (tangentExtendIcc 0 S b) x t ∈ Set.Icc 0 S :=
  retardedTime_tangentExtendIcc_mem_Icc hS hc (nonneg_of_norm_derivWithin_le hS.le hderiv) hc₀c
    hb_c1 hderiv (by simpa only [arrivalTimeMap_zero, exitArrivalTime_eq_arrivalTimeMap] using ht)

/-- Uniform subsonic Doppler bounds `0 < 1 - c₀ / c ≤ dopplerFactorWithin c b (Icc 0 S) x r < 2`.
-/
theorem dopplerFactorWithin_bounds_of_subsonic (x : E3) {r : ℝ} (hc : 0 < c) (hc₀c : c₀ < c)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hr : r ∈ Set.Icc 0 S) :
    0 < 1 - c₀ / c ∧ 1 - c₀ / c ≤ dopplerFactorWithin c b (Set.Icc 0 S) x r ∧
      dopplerFactorWithin c b (Set.Icc 0 S) x r < 2 :=
  ⟨sub_pos.mpr ((div_lt_one hc).mpr hc₀c), dopplerFactorWithin_ge_of_norm_derivWithin_le hc
    (hderiv r hr), dopplerFactorWithin_lt_two_of_norm_derivWithin_lt hc
    ((hderiv r hr).trans_lt hc₀c)⟩

private lemma arrivalTime_zero_lt_exitArrivalTime (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) :
    ‖x - b 0‖ / c < exitArrivalTime c b S x := by
  have hlt := strictMono_arrivalTimeMap hc (lip_ext hS hb_c1 hderiv) hc₀c x hS
  rwa [arrivalTimeMap_apply, arrivalTimeMap_apply, eqOn_tangentExtendIcc 0 S b ⟨le_rfl, hS.le⟩,
    eqOn_tangentExtendIcc 0 S b ⟨hS.le, le_rfl⟩, zero_add] at hlt

/-- Within-interval derivative of `retardedTime` on `[‖x - b 0‖ / c, exitArrivalTime c b S x]`. -/
theorem hasDerivWithinAt_retardedTime_movingSource {t : ℝ} (hΩ_open : IsOpen Ω)
    (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (ht : t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) : HasDerivWithinAt
    (retardedTime c (tangentExtendIcc 0 S b) x)
    (dopplerFactorWithin c b (Set.Icc 0 S) x (retardedTime c (tangentExtendIcc 0 S b) x t))⁻¹
    (Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) t := by
  have hc₀ := nonneg_of_norm_derivWithin_le hS.le hderiv
  have hJ : Set.Icc (arrivalTimeMap c b x 0) (arrivalTimeMap c b x S) =
      Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x) := by
    rw [arrivalTimeMap_zero, exitArrivalTime_eq_arrivalTimeMap]
  have hcl := hasDerivWithinAt_retardedTime_clampIcc hS.le hc hc₀ hc₀c hb_c1 hderiv
    (fun s hs ↦ ne_of_mem_frontier_of_mem hΩ_open hD_sub hx (hbD hs)) (hJ ▸ ht)
  have hr_eq := retardedTime_tangentExtendIcc_eq_clampIcc hS hc hc₀ hc₀c hb_c1 hderiv (hJ ▸ ht)
  rw [hJ] at hcl; rw [← hr_eq] at hcl; exact hcl.congr (fun s hs ↦
    retardedTime_tangentExtendIcc_eq_clampIcc hS hc hc₀ hc₀c hb_c1 hderiv (hJ ▸ hs)) hr_eq

/-- Closed-interval `derivWithin` formula and positivity `\partial_t r = 1 / h > 0`. -/
theorem derivWithin_retardedTime_movingSource {t : ℝ} (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (ht : t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) : derivWithin
    (retardedTime c (tangentExtendIcc 0 S b) x) (Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x))
    t = (dopplerFactorWithin c b (Set.Icc 0 S) x (retardedTime c (tangentExtendIcc 0 S b) x t))⁻¹ ∧
    0 < derivWithin (retardedTime c (tangentExtendIcc 0 S b) x)
    (Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) t := by
  have hd := (hasDerivWithinAt_retardedTime_movingSource hΩ_open hD_sub hS hc hc₀c hb_c1 hbD
    hderiv hx ht).derivWithin (uniqueDiffOn_Icc (arrivalTime_zero_lt_exitArrivalTime hS hc hc₀c
      hb_c1 hderiv) t ht)
  have hκ := dopplerFactorWithin_bounds_of_subsonic x hc hc₀c hderiv
    (retardedTime_movingSource_mem_Icc hS hc hc₀c hb_c1 hderiv ht)
  exact ⟨hd, hd ▸ inv_pos.mpr (hκ.1.trans_le hκ.2.1)⟩

/-- $C^1$ regularity of `retardedTime` on `[‖x - b 0‖ / c, exitArrivalTime c b S x]`. -/
theorem contDiffOn_retardedTime_movingSource (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω) :
    ContDiffOn ℝ 1 (retardedTime c (tangentExtendIcc 0 S b) x)
      (Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) := by
  have hc₀ := nonneg_of_norm_derivWithin_le hS.le hderiv
  have hJ : Set.Icc (arrivalTimeMap c b x 0) (arrivalTimeMap c b x S) =
      Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x) := by
    rw [arrivalTimeMap_zero, exitArrivalTime_eq_arrivalTimeMap]
  have hcl := contDiffOn_retardedTime_clampIcc hS hc hc₀ hc₀c hb_c1 hderiv
    fun s hs ↦ ne_of_mem_frontier_of_mem hΩ_open hD_sub hx (hbD hs)
  rw [hJ] at hcl; exact hcl.congr fun _ ht ↦
    retardedTime_tangentExtendIcc_eq_clampIcc hS hc hc₀ hc₀c hb_c1 hderiv (hJ ▸ ht)

/-- Pre-wavefront vanishing of `movingSourceField` for `t < ‖x - b 0‖ / c`. -/
theorem movingSourceField_eq_zero_of_lt {t : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (lam : ℝ)
    (ht : t < ‖x - b 0‖ / c) : movingSourceField c lam S b x t = 0 :=
  lienardWiechertFun_eq_zero_of_lt_wavefront hc (lip_ext hS hb_c1 hderiv) hc₀c lam
    (z := toLp 2 (x, t)) (by rwa [eqOn_tangentExtendIcc 0 S b ⟨le_rfl, hS.le⟩])

/-- Explicit post-wavefront formula for `movingSourceField` on `[‖x - b 0‖ / c, T_x]`. -/
theorem movingSourceField_eq_of_mem_Icc {t : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (lam : ℝ)
    (ht : t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) :
    movingSourceField c lam S b x t = (lam / (4 * Real.pi)) /
      (‖x - b (retardedTime c (tangentExtendIcc 0 S b) x t)‖ *
        dopplerFactorWithin c b (Set.Icc 0 S) x (retardedTime c (tangentExtendIcc 0 S b) x t)) := by
  have hr := retardedTime_movingSource_mem_Icc hS hc hc₀c hb_c1 hderiv ht
  rw [movingSourceField_apply, lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd]
  simp only [hr.1, ↓reduceIte, eqOn_tangentExtendIcc 0 S b hr,
    dopplerFactor_tangentExtendIcc_eq_within c hS hb_c1 x hr]

/-- Post-wavefront lower bound `lam / (8π diam(Ω)) ≤ movingSourceField c lam S b x t`. -/
theorem movingSourceField_ge_of_mem_Icc {t : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c)
    (hc₀c : c₀ < c) (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (ht : t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) :
    lam / (8 * Real.pi * Metric.diam Ω) ≤ movingSourceField c lam S b x t := by
  have hr := retardedTime_movingSource_mem_Icc hS hc hc₀c hb_c1 hderiv ht
  have hdist_pos : 0 < ‖x - b (retardedTime c (tangentExtendIcc 0 S b) x t)‖ := norm_pos_iff.mpr
    (sub_ne_zero.mpr (ne_of_mem_frontier_of_mem hΩ_open hD_sub hx (hbD hr)))
  have hκ := dopplerFactorWithin_bounds_of_subsonic x hc hc₀c hderiv hr
  have hdiam_pos : 0 < Metric.diam Ω :=
    hdist_pos.trans_le (norm_sub_le_diam_of_frontier_mem hΩ_bdd hD_sub hx (hbD hr))
  rw [movingSourceField_eq_of_mem_Icc hS hc hc₀c hb_c1 hderiv lam ht]
  calc lam / (8 * Real.pi * Metric.diam Ω) = (lam / (4 * Real.pi)) / (2 * Metric.diam Ω) := by
        field_simp [Real.pi_ne_zero, hdiam_pos.ne']; ring
    _ ≤ (lam / (4 * Real.pi)) / _ := div_le_div_of_nonneg_left (by positivity)
      (mul_pos hdist_pos (hκ.1.trans_le hκ.2.1))
      (by nlinarith [hκ.2.2, norm_sub_le_diam_of_frontier_mem hΩ_bdd hD_sub hx (hbD hr)])

/-- Post-wavefront upper bound `movingSourceField ≤ lam / (4π dist(Γ, D) (1 - c₀ / c))`. -/
theorem movingSourceField_le_of_mem_Icc {t : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c)
    (hc₀c : c₀ < c) (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (ht : t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) : movingSourceField c lam S b x t ≤
    lam / (4 * Real.pi * boundarySourceDist Ω D * (1 - c₀ / c)) := by
  have hr := retardedTime_movingSource_mem_Icc hS hc hc₀c hb_c1 hderiv ht
  have hdist_pos := boundarySourceDist_pos hΩ_open hΩ_bdd hD_sub ⟨b 0, hbD ⟨le_rfl, hS.le⟩⟩
  have hκ := dopplerFactorWithin_bounds_of_subsonic x hc hc₀c hderiv hr
  rw [movingSourceField_eq_of_mem_Icc hS hc hc₀c hb_c1 hderiv lam ht]
  calc (lam / (4 * Real.pi)) / _
      ≤ (lam / (4 * Real.pi)) / (boundarySourceDist Ω D * (1 - c₀ / c)) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos hdist_pos hκ.1)
          (mul_le_mul (boundarySourceDist_le_norm_sub hx (hbD hr)) hκ.2.1 hκ.1.le (norm_nonneg _))
    _ = lam / (4 * Real.pi * boundarySourceDist Ω D * (1 - c₀ / c)) := by
      field_simp [Real.pi_ne_zero, hdist_pos.ne', hκ.1.ne']

/-- Global nonnegativity and sharp upper bound for `t ≤ exitArrivalTime c b S x`. -/
theorem movingSourceField_bounds_of_le_exitArrivalTime {t : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c)
    (hc₀c : c₀ < c) (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (ht : t ≤ exitArrivalTime c b S x) : 0 ≤ movingSourceField c lam S b x t ∧ movingSourceField c
    lam S b x t ≤ lam / (4 * Real.pi * boundarySourceDist Ω D * (1 - c₀ / c)) := by
  have hdist := boundarySourceDist_pos hΩ_open hΩ_bdd hD_sub ⟨b 0, hbD ⟨le_rfl, hS.le⟩⟩
  have h1c : 0 < 1 - c₀ / c := sub_pos.mpr ((div_lt_one hc).mpr hc₀c)
  rcases lt_or_ge t (‖x - b 0‖ / c) with hlt | hge
  · rw [movingSourceField_eq_zero_of_lt hS hc hc₀c hb_c1 hderiv lam hlt]
    exact ⟨le_rfl, by positivity⟩
  · have hdiam := (frontier_nonempty_of_open_bdd_nonempty hΩ_open hΩ_bdd
      ⟨b 0, hD_sub (subset_closure (hbD ⟨le_rfl, hS.le⟩))⟩).2
    exact ⟨le_trans (by positivity) (movingSourceField_ge_of_mem_Icc hΩ_open hΩ_bdd hD_sub hS hc
      hc₀c hlam hb_c1 hbD hderiv hx ⟨hge, ht⟩), movingSourceField_le_of_mem_Icc hΩ_open hΩ_bdd
      hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx ⟨hge, ht⟩⟩

/-- Post-wavefront positivity on `[‖x - b 0‖ / c, exitArrivalTime c b S x]`. -/
theorem movingSourceField_pos_of_mem_Icc {t : ℝ} (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (ht : t ∈ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) :
    0 < movingSourceField c lam S b x t := by
  have hr := retardedTime_movingSource_mem_Icc hS hc hc₀c hb_c1 hderiv ht
  have hκ := dopplerFactorWithin_bounds_of_subsonic x hc hc₀c hderiv hr
  rw [movingSourceField_eq_of_mem_Icc hS hc hc₀c hb_c1 hderiv lam ht]
  exact div_pos (by positivity) (mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
    (ne_of_mem_frontier_of_mem hΩ_open hD_sub hx (hbD hr)))) (hκ.1.trans_le hκ.2.1))

/-- Exact zero set `{t ∈ (0, S) | movingSourceField c lam S b x t = 0} = (0, ‖x - b 0‖ / c)`. -/
theorem zeroSet_movingSourceField_Ioo (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S)
    (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) : {t : ℝ | t ∈ Set.Ioo 0 S ∧ movingSourceField c lam S b x t = 0} =
    Set.Ioo 0 (‖x - b 0‖ / c) := by
  ext t; simp only [Set.mem_ofPred_eq, Set.mem_Ioo]
  refine ⟨fun ⟨⟨ht0, htS⟩, hφ0⟩ ↦ ⟨ht0, lt_of_not_ge fun hge ↦ ?_⟩, fun ⟨ht0, htx⟩ ↦
    ⟨⟨ht0, htx.trans_le htx_le⟩, movingSourceField_eq_zero_of_lt hS hc hc₀c hb_c1 hderiv lam htx⟩⟩
  linarith [movingSourceField_pos_of_mem_Icc hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx
    ⟨hge, le_exit_of_le hc htS.le⟩, hφ0]

/-- Wavefront arrival `wavefrontArrivalTime S (movingSourceField c lam S b) x = ‖x - b 0‖ / c`. -/
theorem wavefrontArrivalTime_movingSourceField (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) :
    wavefrontArrivalTime S (movingSourceField c lam S b) x = ‖x - b 0‖ / c := by
  rw [wavefrontArrivalTime_def,
    zeroSet_movingSourceField_Ioo hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx htx_le,
    csSup_Ioo (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_frontier_of_mem hΩ_open
      hD_sub hx (hbD ⟨le_rfl, hS.le⟩)))) hc)]

/-- Distance-to-wavefront identity `‖x - b 0‖ = c * t_x` for `x ∈ frontier Ω`. -/
theorem norm_sub_zero_eq_mul_wavefrontArrivalTime (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) :
    ‖x - b 0‖ = c * wavefrontArrivalTime S (movingSourceField c lam S b) x := by
  rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv
    hx htx_le, mul_div_cancel₀ _ hc.ne']

/-- Interior containment `t_x ∈ (0, S)` whenever `T₀ < S`. -/
theorem wavefrontArrivalTime_mem_Ioo (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (hT : propagationThreshold Ω D c < S) :
    wavefrontArrivalTime S (movingSourceField c lam S b) x ∈ Set.Ioo 0 S := by
  have hb0 := hbD ⟨le_rfl, hS.le⟩
  have hle := div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx hb0
  rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv
    hx (hle.trans hT.le)]
  exact ⟨div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ne_of_mem_frontier_of_mem hΩ_open hD_sub hx
    hb0))) hc, hle.trans_lt hT⟩

/-- At the wavefront arrival time `t_x`, `retardedTime` vanishes: `r(x, t_x) = 0`. -/
theorem retardedTime_at_wavefrontArrivalTime (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) : retardedTime c (tangentExtendIcc 0 S b) x
    (wavefrontArrivalTime S (movingSourceField c lam S b) x) = 0 := by
  rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv
    hx htx_le, ← eqOn_tangentExtendIcc 0 S b (⟨le_rfl, hS.le⟩ : (0 : ℝ) ∈ Set.Icc 0 S)]
  exact retardedTime_zero_arrival hc (lip_ext hS hb_c1 hderiv) hc₀c x

/-- Post-wavefront continuity of `movingSourceField` on `[‖x - b 0‖ / c, exitArrivalTime c b S x]`.
-/
theorem continuousOn_movingSourceField_postWavefront (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (lam : ℝ) : ContinuousOn (movingSourceField c lam S b x)
    (Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x)) := by
  set I := Set.Icc (0 : ℝ) S
  have hdisp : ContinuousOn (fun r ↦ x - b r) I := continuousOn_const.sub hb_c1.continuousOn
  have hx_ne : ∀ r ∈ I, x ≠ b r := fun r hr ↦ ne_of_mem_frontier_of_mem hΩ_open hD_sub hx (hbD hr)
  have hκ : ContinuousOn (dopplerFactorWithin c b I x) I := by
    rw [funext fun r ↦ dopplerFactorWithin_apply c b I x r]
    exact continuousOn_const.sub (((hb_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hS)
      le_rfl).inner hdisp).div (continuousOn_const.mul hdisp.norm) fun r hr ↦
        mul_ne_zero hc.ne' (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx_ne r hr))))
  exact ((continuousOn_const.div (hdisp.norm.mul hκ) fun r hr ↦ mul_ne_zero (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (hx_ne r hr))) (dopplerFactorWithin_pos_of_norm_derivWithin_lt hc
      ((hderiv r hr).trans_lt hc₀c)).ne').comp (continuous_retardedTime hc
    (lip_ext hS hb_c1 hderiv) hc₀c x).continuousOn fun _ ht ↦ retardedTime_movingSource_mem_Icc
      hS hc hc₀c hb_c1 hderiv ht).congr fun t ht ↦ movingSourceField_eq_of_mem_Icc hS hc hc₀c
        hb_c1 hderiv lam ht

/-- $L^\infty(0, S)$ membership and essential-supremum bound for `movingSourceField c lam S b x`. -/
theorem memLp_top_movingSourceField (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω) :
    MeasureTheory.MemLp (movingSourceField c lam S b x) ⊤
    (MeasureTheory.volume.restrict (Set.Ioo 0 S)) ∧ eLpNorm (movingSourceField c lam S b x) ⊤
    (MeasureTheory.volume.restrict (Set.Ioo 0 S)) ≤ ENNReal.ofReal
    (lam / (4 * Real.pi * boundarySourceDist Ω D * (1 - c₀ / c))) := by
  set t_x := ‖x - b 0‖ / c; set μ := MeasureTheory.volume.restrict (Set.Ioo 0 S)
  have hmeas_pre : AEStronglyMeasurable (movingSourceField c lam S b x)
      (μ.restrict (Set.Iio t_x)) :=
    ((continuousOn_const (c := (0 : ℝ))).aestronglyMeasurable measurableSet_Iio).congr <| by
      filter_upwards [ae_restrict_mem measurableSet_Iio] with t (ht : t < t_x)
      exact (movingSourceField_eq_zero_of_lt hS hc hc₀c hb_c1 hderiv lam ht).symm
  have hsub : Set.Ioo 0 S ∩ Set.Ici t_x ⊆ Set.Icc t_x (exitArrivalTime c b S x) :=
    fun _ ⟨htS, hge⟩ ↦ ⟨hge, le_exit_of_le hc htS.2.le⟩
  have hrest : μ.restrict (Set.Ici t_x) = (volume.restrict (Set.Icc t_x
      (exitArrivalTime c b S x))).restrict (Set.Ioo 0 S ∩ Set.Ici t_x) := by
    rw [Measure.restrict_restrict measurableSet_Ici, Measure.restrict_restrict
      (measurableSet_Ioo.inter measurableSet_Ici), Set.inter_comm (Set.Ici t_x),
      Set.inter_eq_left.mpr hsub]
  have hae : AEStronglyMeasurable (movingSourceField c lam S b x) μ := by
    rw [← Measure.restrict_add_restrict_compl (μ := μ) measurableSet_Iio, Set.compl_Iio]
    exact AEStronglyMeasurable.add_measure hmeas_pre (hrest ▸
      ((continuousOn_movingSourceField_postWavefront hΩ_open hD_sub hS hc hc₀c hb_c1 hbD hderiv hx
        lam).aestronglyMeasurable (μ := volume) measurableSet_Icc).restrict)
  have hbound : ∀ᵐ t ∂μ, ‖movingSourceField c lam S b x t‖ ≤
      lam / (4 * Real.pi * boundarySourceDist Ω D * (1 - c₀ / c)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hbds := movingSourceField_bounds_of_le_exitArrivalTime hΩ_open hΩ_bdd hD_sub hS hc hc₀c
      hlam hb_c1 hbD hderiv hx (le_exit_of_le hc ht.2.le)
    rw [Real.norm_of_nonneg hbds.1]; exact hbds.2
  exact ⟨memLp_top_of_bound hae _ hbound,
    (eLpNorm_exponent_top hae).le.trans (eLpNormEssSup_le_of_ae_bound hbound)⟩

/-! ### Retarded-time ODE, existence and uniqueness, and global integral equation -/

/-- Solution predicate for the linear retarded-time ODE
`r'(t) + (4π c φ_x(t) / λ) r(t) = (4π c φ_x(t) / λ) t` with `r(t_x) = 0` and `0 ≤ r(t)` on `J`. -/
def IsRetardedODESolOn (c lam : ℝ) (φ_x : ℝ → ℝ) (t_x : ℝ) (J : Set ℝ) (r : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 r J ∧ (∀ t ∈ J, 0 ≤ r t) ∧ r t_x = 0 ∧
    ∀ t ∈ J, derivWithin r J t + (4 * Real.pi * c * φ_x t / lam) * r t =
      (4 * Real.pi * c * φ_x t / lam) * t

theorem isRetardedODESolOn_def (c lam : ℝ) (φ_x : ℝ → ℝ) (t_x : ℝ) (J : Set ℝ) (r : ℝ → ℝ) :
    IsRetardedODESolOn c lam φ_x t_x J r ↔ ContDiffOn ℝ 1 r J ∧ (∀ t ∈ J, 0 ≤ r t) ∧ r t_x = 0 ∧ ∀ t
    ∈ J, derivWithin r J t + (4 * Real.pi * c * φ_x t / lam) * r t = (4 * Real.pi * c * φ_x t / lam)
    * t := by rfl

/-- On `[t_x, b_hi] ⊆ [t_x, exitArrivalTime c b S x]` (`t_x < b_hi`),
    `retardedTime` solves the ODE. -/
theorem isRetardedODESolOn_retardedTime_of_mem_Ioc {b_hi : ℝ}
    (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) (hb_hi : b_hi ∈ Set.Ioc (‖x - b 0‖ / c) (exitArrivalTime c b S x))
    : IsRetardedODESolOn c lam (movingSourceField c lam S b x)
    (wavefrontArrivalTime S (movingSourceField c lam S b) x)
    (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) x) b_hi)
    (retardedTime c (tangentExtendIcc 0 S b) x) := by
  have hb_lip := lip_ext hS hb_c1 hderiv
  rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx
    htx_le]
  set J := Set.Icc (‖x - b 0‖ / c) b_hi
  have hJ_sub : J ⊆ Set.Icc (‖x - b 0‖ / c) (exitArrivalTime c b S x) :=
    Set.Icc_subset_Icc_right hb_hi.2
  refine ⟨(contDiffOn_retardedTime_movingSource hΩ_open hD_sub hS hc hc₀c hb_c1 hbD hderiv
    hx).mono hJ_sub, fun _ ht ↦ (retardedTime_movingSource_mem_Icc hS hc hc₀c hb_c1 hderiv
      (hJ_sub ht)).1, ?_, fun t ht ↦ ?_⟩
  · rw [← eqOn_tangentExtendIcc 0 S b (⟨le_rfl, hS.le⟩ : (0 : ℝ) ∈ Set.Icc 0 S)]
    exact retardedTime_zero_arrival hc hb_lip hc₀c x
  · have hr := retardedTime_movingSource_mem_Icc hS hc hc₀c hb_c1 hderiv (hJ_sub ht)
    have hnorm : ‖x - b (retardedTime c (tangentExtendIcc 0 S b) x t)‖ =
        c * (t - retardedTime c (tangentExtendIcc 0 S b) x t) := by
      rw [← eqOn_tangentExtendIcc 0 S b hr]
      exact norm_sub_eq_mul_sub_retardedTime hc hb_lip hc₀c x t
    have htr_ne : t - retardedTime c (tangentExtendIcc 0 S b) x t ≠ 0 := fun h0 ↦
      ne_of_mem_frontier_of_mem hΩ_open hD_sub hx (hbD hr) <|
        sub_eq_zero.mp <| norm_eq_zero.mp <| by rw [hnorm, h0, mul_zero]
    rw [((hasDerivWithinAt_retardedTime_movingSource hΩ_open hD_sub hS hc hc₀c hb_c1 hbD
        hderiv hx (hJ_sub ht)).mono hJ_sub).derivWithin (uniqueDiffOn_Icc hb_hi.1 t ht),
      movingSourceField_eq_of_mem_Icc hS hc hc₀c hb_c1 hderiv lam (hJ_sub ht), hnorm]
    have hκ := dopplerFactorWithin_bounds_of_subsonic x hc hc₀c hderiv hr
    field_simp [hlam.ne', hc.ne', Real.pi_ne_zero, htr_ne, (hκ.1.trans_le hκ.2.1).ne']; ring

/-- On `[t_x, exitArrivalTime c b S x]`, `retardedTime` solves `IsRetardedODESolOn`. -/
theorem isRetardedODESolOn_retardedTime (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S)
    (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) : IsRetardedODESolOn c lam (movingSourceField c lam S b x)
    (wavefrontArrivalTime S (movingSourceField c lam S b) x)
    (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) x) (exitArrivalTime c b S x))
    (retardedTime c (tangentExtendIcc 0 S b) x) :=
  isRetardedODESolOn_retardedTime_of_mem_Ioc hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx
    htx_le ⟨arrivalTime_zero_lt_exitArrivalTime hS hc hc₀c hb_c1 hderiv, le_rfl⟩

/-- On `[t_x, S]` (for `‖x - b 0‖ / c < S`, e.g. `S = obsHorizon Ω D T c`), `retardedTime` solves
`IsRetardedODESolOn`. -/
theorem isRetardedODESolOn_retardedTime_Icc (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_lt : ‖x - b 0‖ / c < S) : IsRetardedODESolOn c lam (movingSourceField c lam S b x)
    (wavefrontArrivalTime S (movingSourceField c lam S b) x)
    (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) x) S)
    (retardedTime c (tangentExtendIcc 0 S b) x) :=
  isRetardedODESolOn_retardedTime_of_mem_Ioc hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx
    htx_lt.le ⟨htx_lt, le_exit_of_le hc le_rfl⟩

/-- Integrating-factor uniqueness for `IsRetardedODESolOn` when `φ_x` is continuous on `[a, b_hi]`.
-/
theorem eqOn_of_isRetardedODESolOn_of_continuousOn {c lam a b_hi : ℝ} {φ_x r₁ r₂ : ℝ → ℝ}
    (hab : a < b_hi) (hφ : ContinuousOn φ_x (Set.Icc a b_hi))
    (hr₁ : IsRetardedODESolOn c lam φ_x a (Set.Icc a b_hi) r₁)
    (hr₂ : IsRetardedODESolOn c lam φ_x a (Set.Icc a b_hi) r₂) :
    Set.EqOn r₁ r₂ (Set.Icc a b_hi) := by
  let q : ℝ → ℝ := fun t ↦ 4 * Real.pi * c * φ_x (max a (min b_hi t)) / lam
  have hq : Continuous q := ((continuousOn_const.mul hφ).div_const lam).comp_continuous
    (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  let E : ℝ → ℝ := fun t ↦ Real.exp (∫ s in a..t, q s)
  have hE : ∀ t, HasDerivAt E (q t * E t) t := fun t ↦ by simpa only [E, mul_comm] using
    (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a t)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).exp
  intro t ht
  have hwt := constant_of_has_deriv_right_zero
    ((continuous_iff_continuousAt.mpr fun t ↦ (hE t).continuousAt).continuousOn.mul
      (hr₁.1.continuousOn.sub hr₂.1.continuousOn)) (fun t ht ↦ by
    have hnh := Icc_mem_nhdsGE_of_mem ht
    refine ((hE t).hasDerivWithinAt.mul (((hr₁.1.differentiableOn one_ne_zero t
      (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt.mono_of_mem_nhdsWithin hnh).sub
      ((hr₂.1.differentiableOn one_ne_zero t
      (Set.mem_Icc_of_Ico ht)).hasDerivWithinAt.mono_of_mem_nhdsWithin hnh))).congr_deriv ?_
    have hqt : q t = 4 * Real.pi * c * φ_x t / lam := by simp only [q,
      min_eq_right (Set.mem_Icc_of_Ico ht).2, max_eq_right (Set.mem_Icc_of_Ico ht).1]
    change q t * E t * (r₁ t - r₂ t) + E t *
      (derivWithin r₁ (Set.Icc a b_hi) t - derivWithin r₂ (Set.Icc a b_hi) t) = 0
    rw [hqt]; linear_combination E t *
      (hr₁.2.2.2 t (Set.mem_Icc_of_Ico ht) - hr₂.2.2.2 t (Set.mem_Icc_of_Ico ht))) t ht
  have hwa : (E * (r₁ - r₂)) a = 0 := by simp [hr₁.2.2.1, hr₂.2.2.1]
  rw [hwa] at hwt
  exact sub_eq_zero.mp ((mul_eq_zero.mp hwt).resolve_left (Real.exp_pos _).ne')

/-- Existence of a $C^1$ nonnegative solution to the retarded-time ODE on `[t_x, T_x]`. -/
theorem exists_isRetardedODESolOn (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω) (hS : 0 < S)
    (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) : ∃ r : ℝ → ℝ, IsRetardedODESolOn c lam
    (movingSourceField c lam S b x) (wavefrontArrivalTime S (movingSourceField c lam S b) x)
    (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) x) (exitArrivalTime c b S x)) r
    :=
  ⟨retardedTime c (tangentExtendIcc 0 S b) x,
    isRetardedODESolOn_retardedTime hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx htx_le⟩

/-- Uniqueness on `[t_x, b_hi]` for solutions to the retarded-time ODE when
`b_hi ∈ (‖x - b 0‖ / c, exitArrivalTime c b S x]`. -/
theorem eqOn_of_isRetardedODESolOn {b_hi : ℝ} {r₁ r₂ : ℝ → ℝ} (hΩ_open : IsOpen Ω)
    (hD_sub : closure D ⊆ Ω) (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) (hb_hi : b_hi ∈ Set.Ioc (‖x - b 0‖ / c) (exitArrivalTime c b S x))
    (hr₁ : IsRetardedODESolOn c lam (movingSourceField c lam S b x)
      (wavefrontArrivalTime S (movingSourceField c lam S b) x)
      (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) x) b_hi) r₁)
    (hr₂ : IsRetardedODESolOn c lam (movingSourceField c lam S b x)
      (wavefrontArrivalTime S (movingSourceField c lam S b) x)
      (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) x) b_hi) r₂) :
    Set.EqOn r₁ r₂
      (Set.Icc (wavefrontArrivalTime S (movingSourceField c lam S b) x) b_hi) := by
  rw [wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv hx
    htx_le] at hr₁ hr₂ ⊢
  exact eqOn_of_isRetardedODESolOn_of_continuousOn hb_hi.1
    ((continuousOn_movingSourceField_postWavefront hΩ_open hD_sub hS hc hc₀c hb_c1 hbD hderiv hx
      lam).mono (Set.Icc_subset_Icc_right hb_hi.2)) hr₁ hr₂

/-- Existence and uniqueness of a $C^1$ nonnegative solution to the retarded-time ODE on
`[t_x, T_x]` under `0 < T` and `T₀ < T`. -/
theorem existsUnique_isRetardedODESolOn {T : ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω) (hT_pos : 0 < T)
    (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 T)) (hbD : Set.MapsTo b (Set.Icc 0 T) D)
    (hderiv : ∀ s ∈ Set.Icc 0 T, ‖derivWithin b (Set.Icc 0 T) s‖ ≤ c₀) (hx : x ∈ frontier Ω) : ∃ r :
    ℝ → ℝ, IsRetardedODESolOn c lam (movingSourceField c lam T b x)
    (wavefrontArrivalTime T (movingSourceField c lam T b) x)
    (Set.Icc (wavefrontArrivalTime T (movingSourceField c lam T b) x) (exitArrivalTime c b T x)) r ∧
    ∀ r' : ℝ → ℝ, IsRetardedODESolOn c lam (movingSourceField c lam T b x)
    (wavefrontArrivalTime T (movingSourceField c lam T b) x)
    (Set.Icc (wavefrontArrivalTime T (movingSourceField c lam T b) x) (exitArrivalTime c b T x)) r'
    → Set.EqOn r' r
    (Set.Icc (wavefrontArrivalTime T (movingSourceField c lam T b) x) (exitArrivalTime c b T x)) :=
    by
  have htx_le : ‖x - b 0‖ / c ≤ T :=
    (div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx (hbD ⟨le_rfl, hT_pos.le⟩)).trans hT.le
  exact ⟨retardedTime c (tangentExtendIcc 0 T b) x,
    isRetardedODESolOn_retardedTime hΩ_open hD_sub hT_pos hc hc₀c hlam hb_c1 hbD hderiv hx htx_le,
    fun r' hr' ↦ eqOn_of_isRetardedODESolOn hΩ_open hD_sub hT_pos hc hc₀c hlam hb_c1 hbD hderiv hx
      htx_le ⟨arrivalTime_zero_lt_exitArrivalTime hT_pos hc hc₀c hb_c1 hderiv, le_rfl⟩ hr'
      (isRetardedODESolOn_retardedTime hΩ_open hD_sub hT_pos hc hc₀c hlam hb_c1 hbD hderiv hx
        htx_le)⟩

/-! ### Global piecewise-`C¹` reconstructed retarded time on `[0, S]` -/

/-- Reconstructed causal retarded time `max 0 (retardedTime c (tangentExtendIcc 0 S b) x t)`. -/
def reconstructedRetardedTime (c S : ℝ) (b : ℝ → E3) (x : E3) (t : ℝ) : ℝ :=
  max 0 (retardedTime c (tangentExtendIcc 0 S b) x t)

theorem reconstructedRetardedTime_def (c S : ℝ) (b : ℝ → E3) (x : E3) :
    reconstructedRetardedTime c S b x =
      fun t ↦ max 0 (retardedTime c (tangentExtendIcc 0 S b) x t) := by rfl

@[simp, grind =]
theorem reconstructedRetardedTime_apply (c S : ℝ) (b : ℝ → E3) (x : E3) (t : ℝ) :
    reconstructedRetardedTime c S b x t =
      max 0 (retardedTime c (tangentExtendIcc 0 S b) x t) := by rfl

/-- Before or at `‖x - b 0‖ / c`, `reconstructedRetardedTime` equals `0`. -/
theorem reconstructedRetardedTime_eq_zero_of_le {t : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (ht : t ≤ ‖x - b 0‖ / c) :
    reconstructedRetardedTime c S b x t = 0 := by
  rw [reconstructedRetardedTime_apply, max_eq_left]
  rw [retardedTime_le_iff hc (lip_ext hS hb_c1 hderiv) hc₀c, arrivalTimeMap_zero,
    eqOn_tangentExtendIcc 0 S b ⟨le_rfl, hS.le⟩]; exact ht

/-- At or after `‖x - b 0‖ / c`, `reconstructedRetardedTime` equals `retardedTime`. -/
theorem reconstructedRetardedTime_eq_retardedTime_of_le {t : ℝ} (hS : 0 < S) (hc : 0 < c)
    (hc₀c : c₀ < c) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (ht : ‖x - b 0‖ / c ≤ t) :
    reconstructedRetardedTime c S b x t = retardedTime c (tangentExtendIcc 0 S b) x t := by
  rw [reconstructedRetardedTime_apply, max_eq_right]
  rwa [retardedTime_nonneg_iff hc (lip_ext hS hb_c1 hderiv) hc₀c,
    eqOn_tangentExtendIcc 0 S b ⟨le_rfl, hS.le⟩]

/-- For `t ∈ [0, S]`, `reconstructedRetardedTime c S b x t ∈ [0, S]`. -/
theorem reconstructedRetardedTime_mem_Icc {t : ℝ} (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (ht : t ∈ Set.Icc 0 S) :
    reconstructedRetardedTime c S b x t ∈ Set.Icc 0 S :=
  ⟨le_max_left _ _, max_le hS.le ((retardedTime_le_self hc (lip_ext hS hb_c1 hderiv)
    hc₀c x t).trans ht.2)⟩

/-- Global `(1 - c₀ / c)⁻¹`-Lipschitz regularity of `reconstructedRetardedTime` in `t`. -/
theorem lipschitzWith_reconstructedRetardedTime (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S))
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (x : E3) :
    LipschitzWith ⟨(1 - c₀ / c)⁻¹, inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hc).mpr hc₀c).le)⟩
      (reconstructedRetardedTime c S b x) := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  simp only [reconstructedRetardedTime_apply, Real.dist_eq]
  have hmax : |max (0 : ℝ) (retardedTime c (tangentExtendIcc 0 S b) x t₁) -
      max (0 : ℝ) (retardedTime c (tangentExtendIcc 0 S b) x t₂)| ≤
      |retardedTime c (tangentExtendIcc 0 S b) x t₁ -
        retardedTime c (tangentExtendIcc 0 S b) x t₂| := by
    simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (retardedTime c (tangentExtendIcc 0 S b) x t₁ -
        retardedTime c (tangentExtendIcc 0 S b) x t₂),
        neg_le_abs (retardedTime c (tangentExtendIcc 0 S b) x t₁ -
        retardedTime c (tangentExtendIcc 0 S b) x t₂)]
  exact hmax.trans (abs_retardedTime_sub_le_time hc (lip_ext hS hb_c1 hderiv) hc₀c x t₁ t₂)

/-- Exact integral ODE identity across all `t ∈ [0, S]` for `reconstructedRetardedTime`. -/
theorem reconstructedRetardedTime_eq_integral {t : ℝ} (hΩ_open : IsOpen Ω) (hD_sub : closure D ⊆ Ω)
    (hS : 0 < S) (hc : 0 < c) (hc₀c : c₀ < c) (hlam : 0 < lam)
    (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 S)) (hbD : Set.MapsTo b (Set.Icc 0 S) D)
    (hderiv : ∀ s ∈ Set.Icc 0 S, ‖derivWithin b (Set.Icc 0 S) s‖ ≤ c₀) (hx : x ∈ frontier Ω)
    (htx_le : ‖x - b 0‖ / c ≤ S) (ht : t ∈ Set.Icc 0 S) : reconstructedRetardedTime c S b x t = ∫ s
    in (wavefrontArrivalTime S (movingSourceField c lam S b) x)..t,
    (4 * Real.pi * c * movingSourceField c lam S b x s / lam) *
    (s - reconstructedRetardedTime c S b x s) := by
  set t_x := ‖x - b 0‖ / c
  have htx_eq := wavefrontArrivalTime_movingSourceField hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD
    hderiv hx htx_le
  rw [htx_eq]
  rcases le_or_gt t t_x with hle | hgt
  · rw [reconstructedRetardedTime_eq_zero_of_le hS hc hc₀c hb_c1 hderiv hle,
      intervalIntegral.integral_symm, eq_comm, neg_eq_zero, intervalIntegral.integral_of_le hle,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      rw [movingSourceField_eq_zero_of_lt hS hc hc₀c hb_c1 hderiv lam hs.2]; ring
  · have hode := isRetardedODESolOn_retardedTime hΩ_open hD_sub hS hc hc₀c hlam hb_c1 hbD hderiv
      hx htx_le
    rw [htx_eq] at hode; set J := Set.Icc t_x (exitArrivalTime c b S x)
    set r := retardedTime c (tangentExtendIcc 0 S b) x
    have hsub : Set.Icc t_x t ⊆ J := Set.Icc_subset_Icc_right (le_exit_of_le hc ht.2)
    let g : ℝ → ℝ := fun s ↦
      (4 * Real.pi * c * movingSourceField c lam S b x s / lam) * (s - r s)
    have hg : ContinuousOn g (Set.Icc t_x t) := (((continuousOn_const.mul
      ((continuousOn_movingSourceField_postWavefront hΩ_open hD_sub hS hc hc₀c hb_c1 hbD hderiv hx
        lam).mono hsub)).div_const lam).mul (continuousOn_id.sub (hode.1.continuousOn.mono hsub)))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hgt.le
      (hode.1.continuousOn.mono hsub) (fun s hs ↦ by
        have hsJ : s ∈ interior J := by
          rw [interior_Icc]; exact ⟨hs.1, hs.2.trans_le (le_exit_of_le hc ht.2)⟩
        have hda := (hode.1.differentiableOn one_ne_zero s (interior_subset hsJ)).hasDerivWithinAt
          |>.hasDerivAt (mem_interior_iff_mem_nhds.mp hsJ)
        have hd := hode.2.2.2 s (interior_subset hsJ)
        rw [hda.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (arrivalTime_zero_lt_exitArrivalTime
          hS hc hc₀c hb_c1 hderiv) s (interior_subset hsJ))] at hd
        exact hda.congr_deriv (show derivWithin r J s =
          (4 * Real.pi * c * movingSourceField c lam S b x s / lam) * (s - r s) by linarith))
      (hg.intervalIntegrable_of_Icc hgt.le)
    have hcongr : ∫ s in t_x..t,
        (4 * Real.pi * c * movingSourceField c lam S b x s / lam) *
          (s - reconstructedRetardedTime c S b x s) = ∫ s in t_x..t, g s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hgt.le] at hs
        dsimp only [g]
        rw [reconstructedRetardedTime_eq_retardedTime_of_le hS hc hc₀c hb_c1 hderiv hs.1]
    rw [hcongr, hftc, hode.2.2.1, sub_zero,
      reconstructedRetardedTime_eq_retardedTime_of_le hS hc hc₀c hb_c1 hderiv hgt.le]

end MovingSource

/-! ### Prefactor and wavefront-regularity disproofs -/

/-- Liénard–Wiechert potential scaled by an extraneous factor `c⁻¹`. -/
def paperTypoPotentialFun (c lam : ℝ) (b : ℝ → E3) (z : Spacetime3) : ℝ :=
  c⁻¹ * lienardWiechertFun c lam b z

theorem paperTypoPotentialFun_def (c lam : ℝ) (b : ℝ → E3) :
    paperTypoPotentialFun c lam b = fun z ↦ c⁻¹ * lienardWiechertFun c lam b z := by rfl

@[simp, grind =]
theorem paperTypoPotentialFun_apply (c lam : ℝ) (b : ℝ → E3) (z : Spacetime3) :
    paperTypoPotentialFun c lam b z = c⁻¹ * lienardWiechertFun c lam b z := by rfl

private lemma movingPointSourceImpulse_one_zero_ne_zero :
    movingPointSourceImpulse 1 (0 : ℝ → E3) ≠ 0 := by
  let z₀ : Spacetime3 := WithLp.toLp 2 ((0 : E3), (2 : ℝ))
  let B : ContDiffBump z₀ := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : 𝓓((⊤ : Opens Spacetime3), ℝ) := ⟨B, B.contDiff, B.hasCompactSupport, subset_univ _⟩
  have hnorm (t : ℝ) : ‖WithLp.toLp 2 ((0 : E3), t) - z₀‖ = |t - 2| := by
    have hsub : WithLp.toLp 2 ((0 : E3), t) - z₀ = WithLp.toLp 2 ((0 : E3), t - 2) := by
      apply WithLp.ofLp_injective; simp [z₀]
    rw [hsub, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs]
  intro himp0
  have hval := congrArg (fun T : 𝓓'((⊤ : Opens Spacetime3), ℂ) ↦ T ψ) himp0
  rw [show (0 : ℝ → E3) = fun _ ↦ 0 from rfl,
    movingPointSourceImpulse_apply_of_continuous continuous_const] at hval
  have h0 : ∫ t in Set.Ici (0 : ℝ), ψ (WithLp.toLp 2 ((0 : E3), t)) = 0 := by simpa using hval
  have hint : IntegrableOn (fun t : ℝ ↦ ψ (WithLp.toLp 2 ((0 : E3), t))) (Set.Ici 0) volume :=
    ((ψ.contDiff.continuous.comp ((WithLp.prodContinuousLinearEquiv 2 ℝ E3 ℝ).symm.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (2 : ℝ) 1)
        fun t ht ↦ mem_closedBall_iff_norm.mpr <| by
          have hmem : WithLp.toLp 2 ((0 : E3), t) ∈ Function.support B := by
            change B (WithLp.toLp 2 ((0 : E3), t)) ≠ 0; exact ht
          rw [B.support_eq, mem_ball, dist_eq_norm, hnorm] at hmem; exact hmem.le)).integrableOn
  have hpos : (1 : ℝ) ≤ ∫ t in Set.Ici (0 : ℝ), ψ (WithLp.toLp 2 ((0 : E3), t)) := calc
    (1 : ℝ) = ∫ _ in Set.Icc (3 / 2 : ℝ) (5 / 2), (1 : ℝ) := by
      simp [Real.volume_real_Icc]; norm_num
    _ ≤ ∫ t in Set.Icc (3 / 2 : ℝ) (5 / 2), ψ (WithLp.toLp 2 ((0 : E3), t)) :=
      setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
        (hint.mono_set (Set.Icc_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by norm_num))))
        measurableSet_Icc fun t ht ↦ (B.one_of_mem_closedBall <| by
          rw [mem_closedBall, dist_eq_norm, hnorm, show B.rIn = 1 / 2 from rfl, abs_le]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩).ge
    _ ≤ ∫ t in Set.Ici (0 : ℝ), ψ (WithLp.toLp 2 ((0 : E3), t)) :=
      setIntegral_mono_set hint (ae_of_all _ fun _ ↦ B.nonneg)
        (Eventually.of_forall fun _ ht ↦ le_trans (by norm_num) ht.1)
  linarith

/-- Prefactor disproof: for `c = 2`, `c₀ = 1`, `lam = 1`, `D = ball 0 1`, `Ω = ball 0 3`,
`T = 4`, `b = 0`, and `x = (3, 0, 0) ∈ frontier Ω`, `paperTypoPotentialFun` fails both
`□_2 U = δ(x - b(t))` and the retarded-time ODE for `r(t) = t - 3 / 2`. -/
theorem erratum1_sln_prefactor_disproof :
    let Ω : Set E3 := Metric.ball 0 3
    let D : Set E3 := Metric.ball 0 1
    let b : ℝ → E3 := 0
    let x : E3 := WithLp.toLp 2 ![3, 0, 0]
    let U : 𝓓'((⊤ : Opens Spacetime3), ℂ) :=
      Distribution.ofFun (⊤ : Opens Spacetime3)
        (fun z ↦ (paperTypoPotentialFun 2 1 b z : ℂ)) MeasureTheory.volume ⊤
    IsOpen Ω ∧ Bornology.IsBounded Ω ∧ closure D ⊆ Ω ∧ D.Nonempty ∧
      propagationThreshold Ω D 2 < 4 ∧ ContDiff ℝ 2 b ∧ Set.MapsTo b (Set.Icc 0 4) D ∧
      (∀ s ∈ Set.Icc (0 : ℝ) 4, ‖derivWithin b (Set.Icc 0 4) s‖ ≤ (1 : ℝ)) ∧ x ∈ frontier Ω ∧
      waveOpDist 2 U ≠ movingPointSourceImpulse 1 b ∧ ∀ t : ℝ, 3 / 2 < t →
        deriv (fun s : ℝ ↦ s - 3 / 2) t +
          (4 * Real.pi * 2 * paperTypoPotentialFun 2 1 b (WithLp.toLp 2 (x, t)) / 1) *
            (t - 3 / 2) ≠
          (4 * Real.pi * 2 * paperTypoPotentialFun 2 1 b (WithLp.toLp 2 (x, t)) / 1) * t := by
  intro Ω D b x U
  have hD_sub : closure D ⊆ Ω := by
    rw [closure_ball 0 one_ne_zero]; exact closedBall_subset_ball (by norm_num)
  have hD_ne : D.Nonempty := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hx_norm : ‖x‖ = 3 := by rw [EuclideanSpace.norm_eq]; simp [x, Fin.sum_univ_three]
  have hx_mem : x ∈ frontier Ω := by
    rw [frontier_ball 0 (by norm_num : (3 : ℝ) ≠ 0), Metric.mem_sphere, dist_zero_right]
    exact hx_norm
  have hT0 : propagationThreshold Ω D 2 < 4 := by
    refine (propagationThreshold_le_diam_div isOpen_ball isBounded_ball hD_sub hD_ne
      (by norm_num : (0 : ℝ) < 2)).trans_lt ?_
    have hdiam : Metric.diam Ω ≤ 6 :=
      (Metric.diam_ball (by norm_num : (0 : ℝ) ≤ 3)).trans_eq (by norm_num)
    linarith
  have hb_c2 : ContDiff ℝ 2 b := contDiff_const
  have hb_lip : LipschitzWith 0 b := LipschitzWith.const 0
  have hPDE_ne : waveOpDist 2 U ≠ movingPointSourceImpulse 1 b := by
    have hloc := locallyIntegrable_lienardWiechertFun (by norm_num : (0 : ℝ) < 2) hb_lip
      (by norm_num : ((0 : ℝ≥0) : ℝ) < 2) (hb_c2.of_le (by norm_num)) 1
    have hloc_typo : LocallyIntegrableOn (fun z : Spacetime3 ↦ (paperTypoPotentialFun 2 1 b z : ℂ))
        ((⊤ : Opens Spacetime3) : Set Spacetime3) volume := (locallyIntegrable_iff.mpr fun K hK ↦
      ((hloc.integrableOn_isCompact hK).const_mul (2 : ℂ)⁻¹).congr
        (ae_of_all _ fun z ↦ by simp [paperTypoPotentialFun_apply])).locallyIntegrableOn _
    have hU_eq : U = ((2 : ℂ)⁻¹) • lienardWiechertDist 2 1 b := by
      ext φ; rw [smul_apply, smul_eq_mul, Distribution.ofFun_apply hloc_typo,
        lienardWiechertDist_apply (by norm_num) hb_lip (by norm_num) (hb_c2.of_le (by norm_num)) 1]
      simp_rw [Complex.real_smul, paperTypoPotentialFun_apply, Complex.ofReal_mul,
        Complex.ofReal_inv, Complex.ofReal_ofNat]
      rw [show (fun z : Spacetime3 ↦ (φ z : ℂ) * ((2 : ℂ)⁻¹ * (lienardWiechertFun 2 1 b z : ℂ))) =
        fun z ↦ (2 : ℂ)⁻¹ * ((φ z : ℂ) * (lienardWiechertFun 2 1 b z : ℂ)) from funext fun z ↦
          by ring, integral_const_mul]
    intro heq
    rw [hU_eq, map_smul, waveOpDist_lienardWiechertDist (by norm_num) hb_lip (by norm_num)
      (hb_c2.of_le (by norm_num)) 1] at heq
    exact movingPointSourceImpulse_one_zero_ne_zero
      ((smul_eq_zero.mp (show ((2 : ℂ)⁻¹ - 1) • movingPointSourceImpulse 1 b = 0 by
        rw [sub_smul, one_smul, heq, sub_self])).resolve_left (by norm_num))
  refine ⟨isOpen_ball, isBounded_ball, hD_sub, hD_ne, hT0, hb_c2, fun _ _ ↦
    Metric.mem_ball_self zero_lt_one, fun _ _ ↦ by simp [b], hx_mem, hPDE_ne, fun t ht ↦ ?_⟩
  have hr : retardedTime 2 b x t = t - 3 / 2 := by
    symm; rw [eq_retardedTime_iff (by norm_num) hb_lip (by norm_num)]; simp [b, hx_norm]
  have hval : paperTypoPotentialFun 2 1 b (WithLp.toLp 2 (x, t)) = 1 / (24 * Real.pi) := by
    rw [paperTypoPotentialFun_apply, lienardWiechertFun_apply, WithLp.toLp_fst, WithLp.toLp_snd, hr]
    simp only [show (0 : ℝ) ≤ t - 3 / 2 by linarith, ↓reduceIte, dopplerFactor_apply,
      show deriv b (t - 3 / 2) = 0 from deriv_const _ (0 : E3)]
    simp only [b, Pi.zero_apply, inner_zero_left, zero_div, sub_zero, hx_norm, mul_one]
    field_simp [Real.pi_ne_zero]; norm_num
  rw [show deriv (fun s : ℝ ↦ s - 3 / 2) t = 1 from by simp, hval]; intro heq
  have hcoef : 4 * Real.pi * 2 * (1 / (24 * Real.pi)) / 1 = 1 / 3 := by
    field_simp [Real.pi_ne_zero]; norm_num
  rw [hcoef] at heq; linarith

/-- Wavefront regularity disproof: under `T₀ < T`, `movingSourceField c lam T b x` is neither
`ContinuousOn` nor `ContDiffOn ℝ 1` on `[0, T]` at any `x ∈ frontier Ω`. -/
theorem erratum1_wavefront_not_contDiffOn_disproof {Ω D : Set E3} {T c c₀ lam : ℝ} {b : ℝ → E3}
    {x : E3} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hD_sub : closure D ⊆ Ω)
    (hT_pos : 0 < T) (hT : propagationThreshold Ω D c < T) (hc : 0 < c) (hc₀c : c₀ < c)
    (hlam : 0 < lam) (hb_c1 : ContDiffOn ℝ 1 b (Set.Icc 0 T)) (hbD : Set.MapsTo b (Set.Icc 0 T) D)
    (hderiv : ∀ s ∈ Set.Icc 0 T, ‖derivWithin b (Set.Icc 0 T) s‖ ≤ c₀) (hx : x ∈ frontier Ω) : ¬
    ContinuousOn (movingSourceField c lam T b x) (Set.Icc 0 T) ∧ ¬ ContDiffOn ℝ 1
    (movingSourceField c lam T b x) (Set.Icc 0 T) := by
  have hb0 := hbD ⟨le_rfl, hT_pos.le⟩
  have hnot : ¬ ContinuousOn (movingSourceField c lam T b x) (Set.Icc 0 T) := fun hcont ↦ by
    have hca := hcont.continuousAt (Icc_mem_nhds (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr
      (ne_of_mem_frontier_of_mem hΩ_open hD_sub hx hb0))) hc)
      ((div_norm_sub_le_propagationThreshold hΩ_bdd hD_sub hc hx hb0).trans_lt hT))
    have hnot_ca := not_continuousAt_lienardWiechertFun_wavefront hc
      (lip_ext hT_pos hb_c1 hderiv) hc₀c hlam.ne' (x := x) (by
        rw [eqOn_tangentExtendIcc 0 T b ⟨le_rfl, hT_pos.le⟩]
        exact ne_of_mem_frontier_of_mem hΩ_open hD_sub hx hb0)
    rw [eqOn_tangentExtendIcc 0 T b ⟨le_rfl, hT_pos.le⟩] at hnot_ca; exact hnot_ca hca
  exact ⟨hnot, fun hc1 ↦ hnot hc1.continuousOn⟩

end Papers.arxiv_2203_07164
