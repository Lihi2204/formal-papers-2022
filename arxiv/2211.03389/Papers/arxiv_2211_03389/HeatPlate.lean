module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, "A role of potential on
   L^{2}-estimates for some evolution equations", arXiv:2211.03389,
   https://arxiv.org/abs/2211.03389. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03389.Defs

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-!
# Parabolic and Plate Evolution Estimates with Bounded Continuous Potentials (`arXiv:2211.03389v1`)

Global well-posedness, energy dissipation and conservation laws, time-primitive multiplier
identities, weighted Young absorption estimates, and global and localized `L²(ℝⁿ)` decay and
boundedness theorems for the parabolic heat equation `u_t - Δu + V(x) u = 0` and the biharmonic
plate equation `u_tt + Δ²u + V(x) u = 0` with bounded continuous potentials (`arXiv:2211.03389v1`),
together with concrete low-dimensional (`n = 1`) intended-domain non-vacuity witnesses, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_03389.existsUnique_heat_classical_solution`,
  `Papers.arxiv_2211_03389.heat_norm_sq_dissipation`,
  `Papers.arxiv_2211_03389.heat_norm_sq_antitoneOn`,
  `Papers.arxiv_2211_03389.heat_weighted_l2_le`,
  `Papers.arxiv_2211_03389.heat_timePrimitive_w22_identity`,
  `Papers.arxiv_2211_03389.heat_l2_decay_global`,
  `Papers.arxiv_2211_03389.heat_l2_decay_localized`,
  `Papers.arxiv_2211_03389.heat_l2_decay_localized_dsupport`: parabolic heat well-posedness,
  dissipation, time-primitive identity, and global/localized algebraic `L²` decay.
- `Papers.arxiv_2211_03389.plateTotalEnergy`,
  `Papers.arxiv_2211_03389.plate_energy_conservation`,
  `Papers.arxiv_2211_03389.existsUnique_plate_weak_solution`,
  `Papers.arxiv_2211_03389.plate_timePrimitive_energy_eq`,
  `Papers.arxiv_2211_03389.plate_l2_bound_global`,
  `Papers.arxiv_2211_03389.plate_l2_bound_localized`,
  `Papers.arxiv_2211_03389.plate_l2_bound_localized_dsupport`: biharmonic plate energy
  conservation, well-posedness, time-primitive estimates, and global/localized `L²` bounds.
- `Papers.arxiv_2211_03389.exists_heat_and_plate_global_nonvacuous_dim1`,
  `Papers.arxiv_2211_03389.exists_heat_and_plate_localized_nonvacuous_dim1`: concrete `n = 1`
  joint non-vacuity witnesses for both global and localized theorems.

## Source correspondence

- `main.tex` lines 181–255, 438–493 (labels `\label{h11}`, `\label{h-10}`–`\label{h-15}`):
  parabolic heat and
  biharmonic plate potential `L²` estimates.

## Formalization notes

- In `main.tex` line 448, the displayed heat-equation dissipation
  identity omits the factor `1 / 2` on `d/dt ‖u(t)‖²` (equivalently factor `2` on
  `‖∇u(t)‖² + ∫ V(x)|u(t,x)|² dx`); `heat_norm_sq_dissipation` proves the exact factor-`2`
  identity (and `BoundaryErrata.lean` refutes the literal factor-`1` display).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03389

open Filter InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Real RealInnerProductSpace Topology

/-! ### 1. Parabolic Heat Equations with Potential: Well-Posedness and Multiplier Estimates -/

/-- Global existence and uniqueness on `[0, ∞)` of classical `L²(ℝⁿ)` solutions to the potential
heat Cauchy problem `u_t - Δu + V(x) u = 0`, `u(0) = u₀` for every nonnegative bounded continuous
potential `V`. -/
theorem existsUnique_heat_classical_solution {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 ≤ V x) (u₀ : L2Space n) :
    ∃ u : ℝ → L2Space n, IsHeatClassicalSolution V u₀ u ∧
      ∀ v : ℝ → L2Space n, IsHeatClassicalSolution V u₀ v → Set.EqOn v u (Set.Ici 0) :=
  ⟨heatSolution V hV u₀, isHeatClassicalSolution_heatSolution hV u₀,
    fun _ hv ↦ hv.eq_on_Ici hV (isHeatClassicalSolution_heatSolution hV u₀)⟩

/-- Instantaneous `L²(ℝⁿ)` norm-squared dissipation identity along any classical solution of
`u_t - Δu + V(x) u = 0` on `(0, ∞)`. -/
theorem heat_norm_sq_dissipation {n : ℕ} {V : BoundedPotential n} {u₀ : L2Space n}
    {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) :
    ∃ uH2 : ℝ → H2Space n, ContinuousOn uH2 (Set.Ioi 0) ∧
      (∀ t > 0, SobolevGreen.w22ValueL2 (uH2 t) = u t) ∧
      ∀ t > 0, HasDerivAt (fun s ↦ ‖u s‖ ^ 2)
        (-2 * (‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖ ^ 2 +
          ∫ x, V x * |u t x| ^ 2)) t := by
  obtain ⟨_, _, hC1, uH2, huH2_cont, hval, hpde⟩ := (isHeatClassicalSolution_iff V u₀ u).mp hu
  refine ⟨uH2, huH2_cont, hval, fun t ht ↦ ?_⟩
  simpa only [SobolevGreen.inner_mulBoundedContL2_self] using
    PotentialParabolic.hasDerivAt_norm_sq hC1 hval hpde ht

/-- Nonpositivity of `d/dt ‖u(t)‖²` on `(0, ∞)` and monotonicity of `t ↦ ‖u(t)‖²` on `[0, ∞)` for
classical solutions of `u_t - Δu + V(x) u = 0` when `0 ≤ V`. -/
theorem heat_norm_sq_antitoneOn {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    {u₀ : L2Space n} {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) :
    (∀ t > 0, deriv (fun s ↦ ‖u s‖ ^ 2) t ≤ 0) ∧
      AntitoneOn (fun t ↦ ‖u t‖ ^ 2) (Set.Ici 0) := by
  obtain ⟨hcont, _, hC1, uH2, _, hval, hpde⟩ := (isHeatClassicalSolution_iff V u₀ u).mp hu
  have hderiv_nonpos : ∀ t > 0,
      -2 * (‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (u t), u t⟫_ℝ) ≤ 0 := fun t _ ↦ by
    have h1 := sq_nonneg ‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖
    have h2 := SobolevGreen.inner_mulBoundedContL2_self_nonneg hV (u t)
    linarith
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [(PotentialParabolic.hasDerivAt_norm_sq hC1 hval hpde ht).deriv]
    exact hderiv_nonpos t ht
  · refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ -2 * (‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p (uH2 t))‖ ^ 2 +
        ⟪SobolevGreen.mulBoundedContL2 V (u t), u t⟫_ℝ))
      (convex_Ici 0) ((hcont.norm).pow 2) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht
      exact (PotentialParabolic.hasDerivAt_norm_sq hC1 hval hpde ht).hasDerivWithinAt
    · rw [interior_Ici] at ht
      exact hderiv_nonpos t ht

/-- Linearly time-weighted `L²(ℝⁿ)` inequality `(1 + t) ‖u(t)‖² ≤ ‖u₀‖² + ∫₀ᵗ ‖u(s)‖² ds` for
classical solutions of `u_t - Δu + V(x) u = 0` when `0 ≤ V`. -/
theorem heat_weighted_l2_le {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    {u₀ : L2Space n} {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * ‖u t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2 :=
  PotentialParabolic.weighted_norm_sq_le hV (isHeatClassicalSolution_iff_potentialParabolic.mp hu)
    ht

/-- Time primitive `v(t) = ∫₀ᵗ u(s) ds` in `L²(ℝⁿ)` associated to a trajectory `u : ℝ → L²(ℝⁿ)`. -/
def heatTimePrimitive {n : ℕ} (u : ℝ → L2Space n) (t : ℝ) : L2Space n :=
  ∫ s in (0 : ℝ)..t, u s

/-- Unapplied definition of `heatTimePrimitive`. -/
theorem heatTimePrimitive_def {n : ℕ} (u : ℝ → L2Space n) :
    heatTimePrimitive u = fun t ↦ ∫ s in (0 : ℝ)..t, u s := by rfl

/-- Pointwise evaluation of `heatTimePrimitive` as a Bochner interval integral on `[0, t]`. -/
theorem heatTimePrimitive_apply {n : ℕ} (u : ℝ → L2Space n) (t : ℝ) :
    heatTimePrimitive u t = ∫ s in (0 : ℝ)..t, u s := by rfl

/-- Initial condition `heatTimePrimitive u 0 = 0`. -/
@[simp] theorem heatTimePrimitive_zero {n : ℕ} (u : ℝ → L2Space n) :
    heatTimePrimitive u 0 = 0 := by
  rw [heatTimePrimitive_apply, intervalIntegral.integral_same]

/-- Right-hand time derivative `v_t(t) = u(t)` of `heatTimePrimitive u` on `[0, ∞)` for any
classical solution of the potential heat equation. -/
theorem hasDerivWithinAt_heatTimePrimitive {n : ℕ} {V : BoundedPotential n} {u₀ : L2Space n}
    {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (heatTimePrimitive u) (u t) (Set.Ici 0) t := by
  have hu_cont : ContinuousOn u (Set.Ici 0) := ((isHeatClassicalSolution_iff V u₀ u).mp hu).1
  have heq : heatTimePrimitive u = SecondOrderEvolution.timePrimitive u := by
    ext s; rw [heatTimePrimitive_apply, SecondOrderEvolution.timePrimitive_def]
  rw [heq]
  exact SecondOrderEvolution.hasDerivWithinAt_timePrimitive hu_cont ht

/-- Interior time derivative `v_t(t) = u(t)` of `heatTimePrimitive u` on `(0, ∞)` for any classical
solution of the potential heat equation. -/
theorem hasDerivAt_heatTimePrimitive {n : ℕ} {V : BoundedPotential n} {u₀ : L2Space n}
    {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatTimePrimitive u) (u t) t :=
  (hasDerivWithinAt_heatTimePrimitive hu ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Time-primitive `H²(ℝⁿ)` regularity, integrated elliptic PDE `u(t) - Δv(t) + V v(t) = u₀`
(with `v_t(t) = u(t)`), and exact multiplier identity for any classical solution of
`u_t - Δu + V(x) u = 0`. -/
theorem heat_timePrimitive_w22_identity {n : ℕ} {V : BoundedPotential n} {u₀ : L2Space n}
    {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    ∃! vH2 : H2Space n,
      SobolevGreen.w22ValueL2 vH2 = heatTimePrimitive u t ∧
      u t - SobolevGreen.w22LaplacianL2 vH2 +
        SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t) = u₀ ∧
      (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) +
        (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p vH2)‖ ^ 2 +
        (1 / 2 : ℝ) *
          ⟪SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t),
            heatTimePrimitive u t⟫_ℝ =
        ⟪u₀, heatTimePrimitive u t⟫_ℝ := by
  obtain ⟨vH2, ⟨hv_val, hv_pde, hv_en⟩, hv_uniq⟩ :=
    PotentialParabolic.existsUnique_timePrimitive_w22
      (isHeatClassicalSolution_iff_potentialParabolic.mp hu) ht
  rw [← heatTimePrimitive_apply u t] at hv_val hv_pde hv_en
  have hpde' : u t - SobolevGreen.w22LaplacianL2 vH2 +
      SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t) = u₀ := by
    calc u t - SobolevGreen.w22LaplacianL2 vH2 +
          SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t)
        = u t + (-SobolevGreen.w22LaplacianL2 vH2 +
            SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t)) := by abel
      _ = u t + (u₀ - u t) := by rw [hv_pde]
      _ = u₀ := by abel
  refine ⟨vH2, ⟨hv_val, hpde', hv_en⟩, fun y ⟨hy_val, hy_pde, hy_en⟩ ↦ hv_uniq y ⟨?_, ?_, ?_⟩⟩
  · rwa [← heatTimePrimitive_apply u t]
  · rw [← heatTimePrimitive_apply u t]
    calc -SobolevGreen.w22LaplacianL2 y +
          SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t)
        = (u t - SobolevGreen.w22LaplacianL2 y +
            SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t)) - u t := by abel
      _ = u₀ - u t := by rw [hy_pde]
  · rwa [← heatTimePrimitive_apply u t]

/-- Time-primitive energy inequality `(∫₀ᵗ ‖u(s)‖² ds) + (1 / 2) ⟪V v(t), v(t)⟫ ≤ ⟪u₀, v(t)⟫`
obtained by dropping the nonnegative gradient norm term `‖∇v(t)‖²`. -/
theorem heat_timePrimitive_energy_le {n : ℕ} {V : BoundedPotential n} {u₀ : L2Space n}
    {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) +
      (1 / 2 : ℝ) *
        ⟪SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t),
          heatTimePrimitive u t⟫_ℝ ≤
      ⟪u₀, heatTimePrimitive u t⟫_ℝ := by
  obtain ⟨vH2, ⟨_, _, hv_en⟩, _⟩ := heat_timePrimitive_w22_identity hu ht
  have hgrad : 0 ≤ (1 / 2 : ℝ) * ‖SobolevGreen.w1pGradL2 (SobolevGreen.w22ToW1p vH2)‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  linarith

/-- Localized weighted Young absorption bound on `⟪u₀, heatTimePrimitive u t⟫_ℝ` when
`essSupportL2 u₀ ⊆ Ω` and `|u₀|² / V` is integrable on an open set `Ω` where `V > 0`. -/
theorem heat_inner_timePrimitive_le_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ : L2Space n} (hsupp : essSupportL2 u₀ ⊆ Ω)
    (hint : IntegrableOn (fun x ↦ |u₀ x| ^ 2 / V x) Ω volume) (u : ℝ → L2Space n) (t : ℝ) :
    ⟪u₀, heatTimePrimitive u t⟫_ℝ ≤
      invPotentialIntegral V Ω u₀ +
        (1 / 4 : ℝ) *
          ⟪SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t),
            heatTimePrimitive u t⟫_ℝ :=
  (le_abs_self _).trans <|
    abs_inner_le_invPotentialIntegral_add_quarter hV_nonneg hΩ.measurableSet hV_pos
      (ae_eq_zero_of_essSupportL2_subset hsupp) hint (heatTimePrimitive u t)

/-- Whole-space weighted Young absorption bound on `⟪u₀, heatTimePrimitive u t⟫_ℝ` when `V > 0`
everywhere and `|u₀|² / V` is integrable on `ℝⁿ`. -/
theorem heat_inner_timePrimitive_le_global {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 < V x)
    {u₀ : L2Space n} (hint : Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume)
    (u : ℝ → L2Space n) (t : ℝ) :
    ⟪u₀, heatTimePrimitive u t⟫_ℝ ≤
      invPotentialIntegral V Set.univ u₀ +
        (1 / 4 : ℝ) *
          ⟪SobolevGreen.mulBoundedContL2 V (heatTimePrimitive u t),
            heatTimePrimitive u t⟫_ℝ :=
  heat_inner_timePrimitive_le_localized isOpen_univ (fun x _ ↦ hV x) (fun x ↦ (hV x).le)
    (Set.subset_univ _) (integrableOn_univ.mpr hint) u t

/-- Localized space-time `L²` square-integrability bound `(∫₀ᵗ ‖u(s)‖² ds) ≤ ∫_Ω |u₀|² / V dx`
for classical solutions of `u_t - Δu + V(x) u = 0` when `essSupportL2 u₀ ⊆ Ω`. -/
theorem heat_integral_l2_sq_le_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ : L2Space n} (hsupp : essSupportL2 u₀ ⊆ Ω)
    (hint : IntegrableOn (fun x ↦ |u₀ x| ^ 2 / V x) Ω volume)
    {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤ invPotentialIntegral V Ω u₀ := by
  have h1 := heat_timePrimitive_energy_le hu ht
  have h2 := heat_inner_timePrimitive_le_localized hΩ hV_pos hV_nonneg hsupp hint u t
  have h3 := SobolevGreen.inner_mulBoundedContL2_self_nonneg hV_nonneg (heatTimePrimitive u t)
  linarith

/-- Whole-space space-time `L²` square-integrability bound `(∫₀ᵗ ‖u(s)‖² ds) ≤ ∫ |u₀|² / V dx`
for classical solutions of `u_t - Δu + V(x) u = 0` when `V > 0` everywhere on `ℝⁿ`. -/
theorem heat_integral_l2_sq_le_global {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 < V x)
    {u₀ : L2Space n} (hint : Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume)
    {u : ℝ → L2Space n} (hu : IsHeatClassicalSolution V u₀ u) {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤ invPotentialIntegral V Set.univ u₀ :=
  heat_integral_l2_sq_le_localized isOpen_univ (fun x _ ↦ hV x) (fun x ↦ (hV x).le)
    (Set.subset_univ _) (integrableOn_univ.mpr hint) hu ht

/-- Global algebraic `L²(ℝⁿ)` decay estimate `(1 + t) ‖u(t)‖² ≤ C (‖u₀‖² + ∫ |u₀|² / V dx)` for
classical solutions of `u_t - Δu + V(x) u = 0` under a strictly positive bounded continuous
potential `V`, with a uniform constant `C > 0` independent of `(u₀, u, t)`. -/
theorem heat_l2_decay_global {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 < V x) :
    ∃ C > 0, ∀ u₀ : L2Space n,
      Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume →
      ∀ u : ℝ → L2Space n, IsHeatClassicalSolution V u₀ u →
        ∀ t ≥ 0, (1 + t) * ‖u t‖ ^ 2 ≤
          C * (‖u₀‖ ^ 2 + invPotentialIntegral V Set.univ u₀) := by
  refine ⟨1, one_pos, fun u₀ hint u hu t ht ↦ ?_⟩
  linarith [heat_weighted_l2_le (fun x ↦ (hV x).le) hu ht,
    heat_integral_l2_sq_le_global hV hint hu ht]

/-- Explicit constant-`1` global `L²(ℝⁿ)` decay bound along the canonical solution trajectory
`heatSolution V hV_nonneg u₀` when `V > 0` everywhere on `ℝⁿ`. -/
theorem heatSolution_l2_decay_global {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 < V x)
    {u₀ : L2Space n} (hint : Integrable (fun x ↦ |u₀ x| ^ 2 / V x) volume)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * ‖heatSolution V (fun x ↦ (hV x).le) u₀ t‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + invPotentialIntegral V Set.univ u₀ := by
  have hsol := isHeatClassicalSolution_heatSolution (fun x ↦ (hV x).le) u₀
  linarith [heat_weighted_l2_le (fun x ↦ (hV x).le) hsol ht,
    heat_integral_l2_sq_le_global hV hint hsol ht]

/-- Localized algebraic `L²(ℝⁿ)` decay estimate `(1 + t) ‖u(t)‖² ≤ C (‖u₀‖² + ∫_Ω |u₀|² / V dx)`
for classical solutions of `u_t - Δu + V(x) u = 0` when `V ≥ 0` on `ℝⁿ`, `V > 0` on an open set
`Ω`, and `essSupportL2 u₀ ⊆ Ω`, with a uniform constant `C > 0` independent of `(u₀, u, t)`. -/
theorem heat_l2_decay_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ u₀ : L2Space n,
      essSupportL2 u₀ ⊆ Ω →
      IntegrableOn (fun x ↦ |u₀ x| ^ 2 / V x) Ω volume →
      ∀ u : ℝ → L2Space n, IsHeatClassicalSolution V u₀ u →
        ∀ t ≥ 0, (1 + t) * ‖u t‖ ^ 2 ≤
          C * (‖u₀‖ ^ 2 + invPotentialIntegral V Ω u₀) := by
  refine ⟨1, one_pos, fun u₀ hsupp hint u hu t ht ↦ ?_⟩
  linarith [heat_weighted_l2_le hV_nonneg hu ht,
    heat_integral_l2_sq_le_localized hΩ hV_pos hV_nonneg hsupp hint hu ht]

/-- Explicit constant-`1` localized `L²(ℝⁿ)` decay bound along the canonical solution trajectory
`heatSolution V hV_nonneg u₀` when `essSupportL2 u₀ ⊆ Ω`. -/
theorem heatSolution_l2_decay_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ : L2Space n} (hsupp : essSupportL2 u₀ ⊆ Ω)
    (hint : IntegrableOn (fun x ↦ |u₀ x| ^ 2 / V x) Ω volume) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * ‖heatSolution V hV_nonneg u₀ t‖ ^ 2 ≤
      ‖u₀‖ ^ 2 + invPotentialIntegral V Ω u₀ := by
  have hsol := isHeatClassicalSolution_heatSolution hV_nonneg u₀
  linarith [heat_weighted_l2_le hV_nonneg hsol ht,
    heat_integral_l2_sq_le_localized hΩ hV_pos hV_nonneg hsupp hint hsol ht]

/-- Distributional-support formulation of `heat_l2_decay_localized` using
`Distribution.dsupport (l2Distribution u₀) ⊆ Ω`. -/
theorem heat_l2_decay_localized_dsupport {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ u₀ : L2Space n,
      Distribution.dsupport (l2Distribution u₀) ⊆ Ω →
      IntegrableOn (fun x ↦ |u₀ x| ^ 2 / V x) Ω volume →
      ∀ u : ℝ → L2Space n, IsHeatClassicalSolution V u₀ u →
        ∀ t ≥ 0, (1 + t) * ‖u t‖ ^ 2 ≤
          C * (‖u₀‖ ^ 2 + invPotentialIntegral V Ω u₀) := by
  obtain ⟨C, hC, hbound⟩ := heat_l2_decay_localized hΩ hV_pos hV_nonneg
  refine ⟨C, hC, fun u₀ hdsupp hint u hu t ht ↦ hbound u₀ ?_ hint u hu t ht⟩
  rwa [← dsupport_l2Distribution_eq]

/-! ### 2. Plate Equations with Potential: Energy Conservation and Uniform `L²` Bounds -/

/-- Total mechanical energy `(1 / 2) * (‖v‖² + ‖Δu‖² + ∫ V(x) |u(x)|² dx)` of a state
`(u, v) ∈ H²(ℝⁿ) × L²(ℝⁿ)` for the potential plate equation `u_tt + Δ²u + V(x) u = 0`. -/
def plateTotalEnergy {n : ℕ} (V : BoundedPotential n) (u : H2Space n) (v : L2Space n) : ℝ :=
  (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖SobolevGreen.w22LaplacianL2 u‖ ^ 2 +
    ∫ x, V x * |SobolevGreen.w22ValueL2 u x| ^ 2)

/-- Unapplied definition of `plateTotalEnergy`. -/
theorem plateTotalEnergy_def {n : ℕ} (V : BoundedPotential n) :
    plateTotalEnergy V = fun (u : H2Space n) (v : L2Space n) ↦
      (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖SobolevGreen.w22LaplacianL2 u‖ ^ 2 +
        ∫ x, V x * |SobolevGreen.w22ValueL2 u x| ^ 2) := by rfl

/-- Pointwise formula for `plateTotalEnergy V u v`. -/
@[simp] theorem plateTotalEnergy_apply {n : ℕ} (V : BoundedPotential n) (u : H2Space n)
    (v : L2Space n) :
    plateTotalEnergy V u v = (1 / 2 : ℝ) * (‖v‖ ^ 2 + ‖SobolevGreen.w22LaplacianL2 u‖ ^ 2 +
      ∫ x, V x * |SobolevGreen.w22ValueL2 u x| ^ 2) := by rfl

/-- Agreement between `plateTotalEnergy` on `H²(ℝⁿ)` and `SecondOrderEvolution.totalEnergy` on
`LaplacianH2Space (Space n)` along `toWkpCLE.symm`. -/
theorem plateTotalEnergy_eq_secondOrder {n : ℕ} (V : BoundedPotential n) (u : H2Space n)
    (v : L2Space n) :
    plateTotalEnergy V u v = SecondOrderEvolution.totalEnergy SobolevGreen.h2ValueL2
      (wavePerturbation V) ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm u) v := by
  rw [plateTotalEnergy_apply, SecondOrderEvolution.totalEnergy_def,
    stiffnessForm_h2_wavePerturbation, SobolevGreen.h2LaplacianL2_apply,
    SobolevGreen.h2ValueL2_apply, TauCeti.LaplacianH2Space.toWkpCLE_symm_apply,
    real_inner_self_eq_norm_sq, SobolevGreen.inner_mulBoundedContL2_self]
  ring

/-- Nonnegativity of `plateTotalEnergy V u v` whenever `0 ≤ V` everywhere on `ℝⁿ`. -/
theorem plateTotalEnergy_nonneg {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 ≤ V x)
    (u : H2Space n) (v : L2Space n) : 0 ≤ plateTotalEnergy V u v := by
  rw [plateTotalEnergy_eq_secondOrder]
  refine SecondOrderEvolution.totalEnergy_nonneg ?_
  rw [stiffnessForm_h2_wavePerturbation, real_inner_self_eq_norm_sq]
  exact add_nonneg (sq_nonneg _) (SobolevGreen.inner_mulBoundedContL2_self_nonneg hV _)

/-- Conservation of total mechanical energy `plateTotalEnergy` on `[0, ∞)` along any weak solution
of the potential plate equation `u_tt + Δ²u + V(x) u = 0` in dimension `n ≥ 1`. -/
theorem plate_energy_conservation {n : ℕ} (hn : 1 ≤ n) {V : BoundedPotential n}
    {u₀ : H2Space n} {u₁ : L2Space n} {u : ℝ → H2Space n}
    (hu : IsPlateWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    plateTotalEnergy V (u t) (plateVelocity u t) = plateTotalEnergy V u₀ u₁ := by
  have hdiss := (isPlateWeakSolution_iff_secondOrder.mp hu).energy_dissipation
    SobolevGreen.injective_h2ValueL2 SobolevGreen.inner_shiftedBiharmonicPMap
    (surjective_shiftedBiharmonic_space hn) (wavePerturbation_symm V) ht
  simp only [zero_apply, inner_zero_left, intervalIntegral.integral_zero, add_zero] at hdiss
  rw [plateTotalEnergy_eq_secondOrder, plateTotalEnergy_eq_secondOrder,
    plateVelocity_eq_secondOrder]
  exact hdiss

/-- Global existence, total-energy conservation, and uniqueness on `[0, ∞)` of weak solutions to
`u_tt + Δ²u + V(x) u = 0` for arbitrary `(u₀, u₁) ∈ H²(ℝⁿ) × L²(ℝⁿ)` in dimension `n ≥ 1`. -/
theorem existsUnique_plate_weak_solution {n : ℕ} (hn : 1 ≤ n) (V : BoundedPotential n)
    (u₀ : H2Space n) (u₁ : L2Space n) :
    ∃ u : ℝ → H2Space n, IsPlateWeakSolution V u₀ u₁ u ∧
      (∀ t ≥ 0, plateTotalEnergy V (u t) (plateVelocity u t) = plateTotalEnergy V u₀ u₁) ∧
      ∀ v : ℝ → H2Space n, IsPlateWeakSolution V u₀ u₁ v → Set.EqOn v u (Set.Ici 0) :=
  ⟨plateSolution hn V u₀ u₁, isPlateWeakSolution_plateSolution hn V u₀ u₁,
    fun _ ht ↦ plate_energy_conservation hn (isPlateWeakSolution_plateSolution hn V u₀ u₁) ht,
    fun _ hv ↦ hv.eq_on_Ici hn (isPlateWeakSolution_plateSolution hn V u₀ u₁)⟩

/-- Time primitive `v(t) = ∫₀ᵗ u(s) ds` in `H²(ℝⁿ)` associated to a plate trajectory
`u : ℝ → H²(ℝⁿ)`. -/
def plateTimePrimitive {n : ℕ} (u : ℝ → H2Space n) (t : ℝ) : H2Space n :=
  ∫ s in (0 : ℝ)..t, u s

/-- Unapplied definition of `plateTimePrimitive`. -/
theorem plateTimePrimitive_def {n : ℕ} (u : ℝ → H2Space n) :
    plateTimePrimitive u = fun t ↦ ∫ s in (0 : ℝ)..t, u s := by rfl

/-- Pointwise evaluation of `plateTimePrimitive` as a Bochner interval integral in `H²(ℝⁿ)`. -/
theorem plateTimePrimitive_apply {n : ℕ} (u : ℝ → H2Space n) (t : ℝ) :
    plateTimePrimitive u t = ∫ s in (0 : ℝ)..t, u s := by rfl

/-- Initial condition `plateTimePrimitive u 0 = 0`. -/
@[simp] theorem plateTimePrimitive_zero {n : ℕ} (u : ℝ → H2Space n) :
    plateTimePrimitive u 0 = 0 := by
  rw [plateTimePrimitive_apply, intervalIntegral.integral_same]

private lemma toWkpCLE_symm_plateTimePrimitive {n : ℕ} {u : ℝ → H2Space n}
    (hu_cont : ContinuousOn u (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm (plateTimePrimitive u t) =
      SecondOrderEvolution.timePrimitive
        (fun s ↦ (TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm (u s)) t := by
  have hu_int : IntervalIntegrable u volume 0 t :=
    (hu_cont.mono (by rw [Set.uIcc_of_le ht]; exact Set.Icc_subset_Ici_self)).intervalIntegrable
  rw [plateTimePrimitive_apply, SecondOrderEvolution.timePrimitive_def]
  exact ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm.toContinuousLinearMap
    |>.intervalIntegral_comp_comm hu_int).symm

/-- Right-hand time derivative `v_t(t) = u(t)` in `H²(ℝⁿ)` of `plateTimePrimitive u` on `[0, ∞)`
for any weak solution of the potential plate equation. -/
theorem hasDerivWithinAt_plateTimePrimitive {n : ℕ} {V : BoundedPotential n} {u₀ : H2Space n}
    {u₁ : L2Space n} {u : ℝ → H2Space n} (hu : IsPlateWeakSolution V u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (plateTimePrimitive u) (u t) (Set.Ici 0) t := by
  set e := TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)
  have hu_cont : ContinuousOn u (Set.Ici 0) := (isPlateWeakSolution_iff.mp hu).1
  have hcont' : ContinuousOn (fun s ↦ e.symm (u s)) (Set.Ici 0) :=
    e.symm.continuous.comp_continuousOn hu_cont
  have hd := (e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t
    (SecondOrderEvolution.hasDerivWithinAt_timePrimitive hcont' ht)).congr_deriv
    (e.apply_symm_apply (u t))
  refine hd.congr_of_eventuallyEq
    (eventually_nhdsWithin_iff.mpr <| Eventually.of_forall fun s (hs : 0 ≤ s) ↦ ?_) ?_
  · simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [← toWkpCLE_symm_plateTimePrimitive hu_cont hs, e.apply_symm_apply]
  · simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [← toWkpCLE_symm_plateTimePrimitive hu_cont ht, e.apply_symm_apply]

/-- Time-integrated weak biharmonic-potential identity `⟪u_t(t), φ⟫ + ⟪Δv(t), Δφ⟫ + ⟪V v(t), φ⟫ =
⟪u₁, φ⟫` satisfied by `v(t) = plateTimePrimitive u t` on `[0, ∞)`. -/
theorem plate_timePrimitive_weak_eq {n : ℕ} {V : BoundedPotential n} {u₀ : H2Space n}
    {u₁ : L2Space n} {u : ℝ → H2Space n} (hu : IsPlateWeakSolution V u₀ u₁ u)
    (φ : H2Space n) {t : ℝ} (ht : 0 ≤ t) :
    ⟪plateVelocity u t, SobolevGreen.w22ValueL2 φ⟫_ℝ +
      ⟪SobolevGreen.w22LaplacianL2 (plateTimePrimitive u t),
        SobolevGreen.w22LaplacianL2 φ⟫_ℝ +
      ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 (plateTimePrimitive u t)),
        SobolevGreen.w22ValueL2 φ⟫_ℝ =
      ⟪u₁, SobolevGreen.w22ValueL2 φ⟫_ℝ := by
  have hval (w : H2Space n) :
      SobolevGreen.h2ValueL2 ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm w) =
        SobolevGreen.w22ValueL2 w := by
    rw [SobolevGreen.h2ValueL2_apply, TauCeti.LaplacianH2Space.toWkpCLE_symm_apply]
  have hlap (w : H2Space n) :
      SobolevGreen.h2LaplacianL2 ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm w) =
        SobolevGreen.w22LaplacianL2 w := by
    rw [SobolevGreen.h2LaplacianL2_apply, TauCeti.LaplacianH2Space.toWkpCLE_symm_apply]
  have hu_cont : ContinuousOn u (Set.Ici 0) := (isPlateWeakSolution_iff.mp hu).1
  have hu0 : SecondOrderEvolution.IsWeakSolution SobolevGreen.h2ValueL2 (wavePerturbation V)
      ((0 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n))
      ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm u₀) u₁
      (fun s ↦ (TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm (u s)) := by
    simpa only [zero_smul] using isPlateWeakSolution_iff_secondOrder.mp hu
  have hw := hu0.timePrimitive_weak_eq
    ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm φ) ht
  rw [← toWkpCLE_symm_plateTimePrimitive hu_cont ht, stiffnessForm_h2_wavePerturbation,
    ← plateVelocity_eq_secondOrder u t] at hw
  simp only [zero_mul, zero_smul, add_zero, hval, hlap] at hw
  linarith

/-- Exact time-primitive multiplier energy identity for weak solutions of `u_tt + Δ²u + V(x) u = 0`:
`(1 / 2) ‖u(t)‖² + (1 / 2) ‖Δv(t)‖² + (1 / 2) ⟪V v(t), v(t)⟫ = (1 / 2) ‖u₀‖² + ⟪u₁, v(t)⟫`
for `v(t) = ∫₀ᵗ u(s) ds`. -/
theorem plate_timePrimitive_energy_eq {n : ℕ} {V : BoundedPotential n} {u₀ : H2Space n}
    {u₁ : L2Space n} {u : ℝ → H2Space n} (hu : IsPlateWeakSolution V u₀ u₁ u)
    {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w22ValueL2 (u t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖SobolevGreen.w22LaplacianL2 (plateTimePrimitive u t)‖ ^ 2 +
      (1 / 2 : ℝ) *
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 (plateTimePrimitive u t)),
          SobolevGreen.w22ValueL2 (plateTimePrimitive u t)⟫_ℝ =
      (1 / 2 : ℝ) * ‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 +
        ⟪u₁, SobolevGreen.w22ValueL2 (plateTimePrimitive u t)⟫_ℝ := by
  have hval (w : H2Space n) :
      SobolevGreen.h2ValueL2 ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm w) =
        SobolevGreen.w22ValueL2 w := by
    rw [SobolevGreen.h2ValueL2_apply, TauCeti.LaplacianH2Space.toWkpCLE_symm_apply]
  have hlap (w : H2Space n) :
      SobolevGreen.h2LaplacianL2 ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm w) =
        SobolevGreen.w22LaplacianL2 w := by
    rw [SobolevGreen.h2LaplacianL2_apply, TauCeti.LaplacianH2Space.toWkpCLE_symm_apply]
  have hu_cont : ContinuousOn u (Set.Ici 0) := (isPlateWeakSolution_iff.mp hu).1
  have hu0 : SecondOrderEvolution.IsWeakSolution SobolevGreen.h2ValueL2 (wavePerturbation V)
      ((0 : ℝ) • ContinuousLinearMap.id ℝ (L2Space n))
      ((TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm u₀) u₁
      (fun s ↦ (TauCeti.LaplacianH2Space.toWkpCLE (E := Space n)).symm (u s)) := by
    simpa only [zero_smul] using isPlateWeakSolution_iff_secondOrder.mp hu
  have hen := hu0.timePrimitive_energy_eq (wavePerturbation_symm V) ht
  rw [← toWkpCLE_symm_plateTimePrimitive hu_cont ht, stiffnessForm_h2_wavePerturbation,
    real_inner_self_eq_norm_sq] at hen
  simp only [zero_mul, zero_smul, add_zero, hval, hlap] at hen
  linarith

/-- Localized time-primitive a priori absorption inequality for weak solutions of
`u_tt + Δ²u + V(x) u = 0` when `V ≥ 0` everywhere, `V > 0` on an open set `Ω`, and
`essSupportL2 u₁ ⊆ Ω`. -/
theorem plate_timePrimitive_apriori_le_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ : H2Space n} {u₁ : L2Space n} (hsupp : essSupportL2 u₁ ⊆ Ω)
    (hint : IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume)
    {u : ℝ → H2Space n} (hu : IsPlateWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w22ValueL2 (u t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖SobolevGreen.w22LaplacianL2 (plateTimePrimitive u t)‖ ^ 2 +
      (1 / 4 : ℝ) *
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 (plateTimePrimitive u t)),
          SobolevGreen.w22ValueL2 (plateTimePrimitive u t)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 + invPotentialIntegral V Ω u₁ := by
  have hen := plate_timePrimitive_energy_eq hu ht
  have habs := (le_abs_self _).trans <|
    abs_inner_le_invPotentialIntegral_add_quarter hV_nonneg hΩ.measurableSet hV_pos
      (ae_eq_zero_of_essSupportL2_subset hsupp) hint
      (SobolevGreen.w22ValueL2 (plateTimePrimitive u t))
  linarith

/-- Whole-space time-primitive a priori absorption inequality for weak solutions of
`u_tt + Δ²u + V(x) u = 0` when `V > 0` everywhere on `ℝⁿ`. -/
theorem plate_timePrimitive_apriori_le_global {n : ℕ} {V : BoundedPotential n}
    (hV : ∀ x, 0 < V x) {u₀ : H2Space n} {u₁ : L2Space n}
    (hint : Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume)
    {u : ℝ → H2Space n} (hu : IsPlateWeakSolution V u₀ u₁ u) {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2 : ℝ) * ‖SobolevGreen.w22ValueL2 (u t)‖ ^ 2 +
      (1 / 2 : ℝ) * ‖SobolevGreen.w22LaplacianL2 (plateTimePrimitive u t)‖ ^ 2 +
      (1 / 4 : ℝ) *
        ⟪SobolevGreen.mulBoundedContL2 V (SobolevGreen.w22ValueL2 (plateTimePrimitive u t)),
          SobolevGreen.w22ValueL2 (plateTimePrimitive u t)⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 + invPotentialIntegral V Set.univ u₁ :=
  plate_timePrimitive_apriori_le_localized isOpen_univ (fun x _ ↦ hV x) (fun x ↦ (hV x).le)
    (Set.subset_univ _) (integrableOn_univ.mpr hint) hu ht

/-- Global uniform-in-time `L²(ℝⁿ)` boundedness `‖u(t)‖² ≤ C (‖u₀‖² + ∫ |u₁|² / V dx)` for weak
solutions of `u_tt + Δ²u + V(x) u = 0` under a strictly positive bounded continuous potential `V`,
with a uniform constant `C > 0` independent of `(u₀, u₁, u, t)`. -/
theorem plate_l2_bound_global {n : ℕ} {V : BoundedPotential n} (hV : ∀ x, 0 < V x) :
    ∃ C > 0, ∀ (u₀ : H2Space n) (u₁ : L2Space n),
      Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume →
      ∀ u : ℝ → H2Space n, IsPlateWeakSolution V u₀ u₁ u →
        ∀ t ≥ 0, ‖SobolevGreen.w22ValueL2 (u t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 + invPotentialIntegral V Set.univ u₁) := by
  refine ⟨2, two_pos, fun u₀ u₁ hint u hu t ht ↦ ?_⟩
  have hap := plate_timePrimitive_apriori_le_global hV hint hu ht
  have hlap := sq_nonneg ‖SobolevGreen.w22LaplacianL2 (plateTimePrimitive u t)‖
  have hpot := SobolevGreen.inner_mulBoundedContL2_self_nonneg (fun x ↦ (hV x).le)
    (SobolevGreen.w22ValueL2 (plateTimePrimitive u t))
  have hu0_sq := sq_nonneg ‖SobolevGreen.w22ValueL2 u₀‖
  linarith

/-- Explicit constant-`2` global `L²(ℝⁿ)` bound along the canonical weak solution trajectory
`plateSolution hn V u₀ u₁` in dimension `n ≥ 1` when `V > 0` everywhere on `ℝⁿ`. -/
theorem plateSolution_l2_bound_global {n : ℕ} (hn : 1 ≤ n) {V : BoundedPotential n}
    (hV : ∀ x, 0 < V x) {u₀ : H2Space n} {u₁ : L2Space n}
    (hint : Integrable (fun x ↦ |u₁ x| ^ 2 / V x) volume) {t : ℝ} (ht : 0 ≤ t) :
    ‖SobolevGreen.w22ValueL2 (plateSolution hn V u₀ u₁ t)‖ ^ 2 ≤
      2 * (‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 + invPotentialIntegral V Set.univ u₁) := by
  have hap := plate_timePrimitive_apriori_le_global hV hint
    (isPlateWeakSolution_plateSolution hn V u₀ u₁) ht
  have hlap := sq_nonneg
    ‖SobolevGreen.w22LaplacianL2 (plateTimePrimitive (plateSolution hn V u₀ u₁) t)‖
  have hpot := SobolevGreen.inner_mulBoundedContL2_self_nonneg (fun x ↦ (hV x).le)
    (SobolevGreen.w22ValueL2 (plateTimePrimitive (plateSolution hn V u₀ u₁) t))
  have hu0_sq := sq_nonneg ‖SobolevGreen.w22ValueL2 u₀‖
  linarith

/-- Localized uniform-in-time `L²(ℝⁿ)` boundedness `‖u(t)‖² ≤ C (‖u₀‖² + ∫_Ω |u₁|² / V dx)` for
weak solutions of `u_tt + Δ²u + V(x) u = 0` when `V ≥ 0` on `ℝⁿ`, `V > 0` on an open set `Ω`, and
`essSupportL2 u₁ ⊆ Ω`, with a uniform constant `C > 0` independent of `(u₀, u₁, u, t)`. -/
theorem plate_l2_bound_localized {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H2Space n) (u₁ : L2Space n),
      essSupportL2 u₁ ⊆ Ω →
      IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume →
      ∀ u : ℝ → H2Space n, IsPlateWeakSolution V u₀ u₁ u →
        ∀ t ≥ 0, ‖SobolevGreen.w22ValueL2 (u t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 + invPotentialIntegral V Ω u₁) := by
  refine ⟨2, two_pos, fun u₀ u₁ hsupp hint u hu t ht ↦ ?_⟩
  have hap := plate_timePrimitive_apriori_le_localized hΩ hV_pos hV_nonneg hsupp hint hu ht
  have hlap := sq_nonneg ‖SobolevGreen.w22LaplacianL2 (plateTimePrimitive u t)‖
  have hpot := SobolevGreen.inner_mulBoundedContL2_self_nonneg hV_nonneg
    (SobolevGreen.w22ValueL2 (plateTimePrimitive u t))
  have hu0_sq := sq_nonneg ‖SobolevGreen.w22ValueL2 u₀‖
  linarith

/-- Explicit constant-`2` localized `L²(ℝⁿ)` bound along the canonical weak solution trajectory
`plateSolution hn V u₀ u₁` in dimension `n ≥ 1` when `essSupportL2 u₁ ⊆ Ω`. -/
theorem plateSolution_l2_bound_localized {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Space n)}
    (hΩ : IsOpen Ω) {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x)
    (hV_nonneg : ∀ x, 0 ≤ V x) {u₀ : H2Space n} {u₁ : L2Space n}
    (hsupp : essSupportL2 u₁ ⊆ Ω)
    (hint : IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume) {t : ℝ} (ht : 0 ≤ t) :
    ‖SobolevGreen.w22ValueL2 (plateSolution hn V u₀ u₁ t)‖ ^ 2 ≤
      2 * (‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 + invPotentialIntegral V Ω u₁) := by
  have hap := plate_timePrimitive_apriori_le_localized hΩ hV_pos hV_nonneg hsupp hint
    (isPlateWeakSolution_plateSolution hn V u₀ u₁) ht
  have hlap := sq_nonneg
    ‖SobolevGreen.w22LaplacianL2 (plateTimePrimitive (plateSolution hn V u₀ u₁) t)‖
  have hpot := SobolevGreen.inner_mulBoundedContL2_self_nonneg hV_nonneg
    (SobolevGreen.w22ValueL2 (plateTimePrimitive (plateSolution hn V u₀ u₁) t))
  have hu0_sq := sq_nonneg ‖SobolevGreen.w22ValueL2 u₀‖
  linarith

/-- Distributional-support formulation of `plate_l2_bound_localized` using
`Distribution.dsupport (l2Distribution u₁) ⊆ Ω`. -/
theorem plate_l2_bound_localized_dsupport {n : ℕ} {Ω : Set (Space n)} (hΩ : IsOpen Ω)
    {V : BoundedPotential n} (hV_pos : ∀ x ∈ Ω, 0 < V x) (hV_nonneg : ∀ x, 0 ≤ V x) :
    ∃ C > 0, ∀ (u₀ : H2Space n) (u₁ : L2Space n),
      Distribution.dsupport (l2Distribution u₁) ⊆ Ω →
      IntegrableOn (fun x ↦ |u₁ x| ^ 2 / V x) Ω volume →
      ∀ u : ℝ → H2Space n, IsPlateWeakSolution V u₀ u₁ u →
        ∀ t ≥ 0, ‖SobolevGreen.w22ValueL2 (u t)‖ ^ 2 ≤
          C * (‖SobolevGreen.w22ValueL2 u₀‖ ^ 2 + invPotentialIntegral V Ω u₁) := by
  obtain ⟨C, hC, hbound⟩ := plate_l2_bound_localized hΩ hV_pos hV_nonneg
  refine ⟨C, hC, fun u₀ u₁ hdsupp hint u hu t ht ↦ hbound u₀ u₁ ?_ hint u hu t ht⟩
  rwa [← dsupport_l2Distribution_eq]

/-! ### 3. Concrete Intended-Domain Non-Vacuity Witnesses in Dimension `n = 1` -/

private def dimOneGaussianPotential : BoundedPotential 1 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Space 1 ↦ Real.exp (-‖x‖ ^ 2))
    (Real.continuous_exp.comp (continuous_norm.pow 2).neg) 1 fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg ‖x‖))

private lemma dimOneGaussianPotential_apply (x : Space 1) :
    dimOneGaussianPotential x = Real.exp (-‖x‖ ^ 2) := rfl

private def dimOneCutoffPotential : BoundedPotential 1 :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : Space 1 ↦ max (0 : ℝ) (1 - ‖x‖ ^ 2))
    (continuous_const.max (continuous_const.sub (continuous_norm.pow 2))) 1 fun x ↦ by
      have h0 : 0 ≤ max (0 : ℝ) (1 - ‖x‖ ^ 2) := le_max_left 0 _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact max_le zero_le_one (by linarith [sq_nonneg ‖x‖])

private lemma dimOneCutoffPotential_apply (x : Space 1) :
    dimOneCutoffPotential x = max (0 : ℝ) (1 - ‖x‖ ^ 2) := rfl

private def dimOneHalfBallIndicatorL2 : L2Space 1 :=
  indicatorConstLp 2 (s := Metric.ball (0 : Space 1) (1 / 2)) Metric.isOpen_ball.measurableSet
    (measure_ball_lt_top.ne) (1 : ℝ)

private lemma dimOneHalfBallIndicatorL2_ne_zero : dimOneHalfBallIndicatorL2 ≠ 0 := by
  have hpos : 0 < (volume : Measure (Space 1)) (Metric.ball (0 : Space 1) (1 / 2)) :=
    Metric.measure_ball_pos volume (0 : Space 1) (by positivity)
  have hreal_pos : 0 < (volume : Measure (Space 1)).real (Metric.ball (0 : Space 1) (1 / 2)) :=
    ENNReal.toReal_pos hpos.ne' measure_ball_lt_top.ne
  have hnorm : 0 < ‖dimOneHalfBallIndicatorL2‖ := by
    dsimp only [dimOneHalfBallIndicatorL2]
    rw [norm_indicatorConstLp (by norm_num) (by simp), Real.norm_of_nonneg zero_le_one, one_mul]
    exact Real.rpow_pos_of_pos hreal_pos _
  exact norm_pos_iff.mp hnorm

private lemma dimOneHalfBallIndicatorL2_coeFn :
    (dimOneHalfBallIndicatorL2 : Space 1 → ℝ) =ᵐ[volume]
      (Metric.ball (0 : Space 1) (1 / 2)).indicator fun _ ↦ (1 : ℝ) :=
  indicatorConstLp_coeFn

private lemma essSupportL2_dimOneHalfBallIndicatorL2_subset :
    essSupportL2 dimOneHalfBallIndicatorL2 ⊆ Metric.ball (0 : Space 1) 1 := by
  have hsub : essSupportL2 dimOneHalfBallIndicatorL2 ⊆ Metric.closedBall (0 : Space 1) (1 / 2) := by
    refine essSupportL2_subset_of_isClosed Metric.isClosed_closedBall ?_
    filter_upwards [dimOneHalfBallIndicatorL2_coeFn] with x hx hx_not
    have hx_ball : x ∉ Metric.ball (0 : Space 1) (1 / 2) :=
      fun h ↦ hx_not (Metric.ball_subset_closedBall h)
    rw [hx, Set.indicator_of_notMem hx_ball]
  exact hsub.trans (Metric.closedBall_subset_ball (by norm_num))

private def dimOneGaussianInitialH2 : H2Space 1 :=
  TauCeti.LaplacianH2Space.toWkpCLE (TauCeti.LaplacianH2Space.gaussianH2 (E := Space 1))

private lemma dimOneGaussianInitialH2_ne_zero : dimOneGaussianInitialH2 ≠ 0 := by
  dsimp only [dimOneGaussianInitialH2]
  exact (TauCeti.LaplacianH2Space.toWkpCLE (E := Space 1)).map_ne_zero_iff.mpr
    (TauCeti.LaplacianH2Space.gaussianH2_ne_zero (E := Space 1))

/-- Concrete low-dimensional (`n = 1`) intended-domain non-vacuity witness for the global heat and
plate `L²` estimates: with the non-constant decaying Gaussian potential `V(x) = exp(-‖x‖²)` on
`ℝ¹`, nonzero compactly supported `u₀_heat = u₁_plate ∈ L²(ℝ¹)`, and nonzero Gaussian initial
displacement `u₀_plate ∈ H²(ℝ¹)`, all hypotheses hold simultaneously and yield nontrivial decay and
uniform `L²` bounds on `[0, ∞)`. -/
theorem exists_heat_and_plate_global_nonvacuous_dim1 :
    ∃ (V : BoundedPotential 1) (hV : ∀ x, 0 < V x) (u₀_heat : L2Space 1)
      (u₀_plate : H2Space 1) (u₁_plate : L2Space 1),
      V 0 = 1 ∧ (∃ x, V x < 1) ∧
      u₀_heat ≠ 0 ∧ u₀_plate ≠ 0 ∧ u₁_plate ≠ 0 ∧
      Integrable (fun x ↦ |u₀_heat x| ^ 2 / V x) volume ∧
      Integrable (fun x ↦ |u₁_plate x| ^ 2 / V x) volume ∧
      (∀ t ≥ 0, (1 + t) * ‖heatSolution V (fun x ↦ (hV x).le) u₀_heat t‖ ^ 2 ≤
        ‖u₀_heat‖ ^ 2 + invPotentialIntegral V Set.univ u₀_heat) ∧
      (∀ t ≥ 0, ‖SobolevGreen.w22ValueL2 (plateSolution le_rfl V u₀_plate u₁_plate t)‖ ^ 2 ≤
        2 * (‖SobolevGreen.w22ValueL2 u₀_plate‖ ^ 2 +
          invPotentialIntegral V Set.univ u₁_plate)) := by
  let V := dimOneGaussianPotential
  let f := dimOneHalfBallIndicatorL2
  let u₀p := dimOneGaussianInitialH2
  have hV_pos : ∀ x : Space 1, 0 < V x := fun x ↦ by
    rw [dimOneGaussianPotential_apply]; exact Real.exp_pos _
  have hV0 : V 0 = 1 := by
    rw [dimOneGaussianPotential_apply, norm_zero, sq, mul_zero, neg_zero, Real.exp_zero]
  have hV_lt : ∃ x : Space 1, V x < 1 := by
    let x₁ : Space 1 := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    refine ⟨x₁, ?_⟩
    have hx₁_ne : x₁ ≠ 0 := by
      intro h0
      have h := congrFun (congrArg WithLp.ofLp h0) ⟨0, Nat.zero_lt_one⟩
      norm_num [x₁] at h
    have hx₁_pos : 0 < ‖x₁‖ := norm_pos_iff.mpr hx₁_ne
    rw [dimOneGaussianPotential_apply]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos hx₁_pos))
  have hint_f : Integrable (fun x ↦ |f x| ^ 2 / V x) volume := by
    let B := Metric.ball (0 : Space 1) (1 / 2)
    have hdom : Integrable (B.indicator fun _ : Space 1 ↦ Real.exp 1) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const measure_ball_lt_top.ne)
    have haesm : AEStronglyMeasurable (fun x ↦ |f x| ^ 2 / V x) (volume : Measure (Space 1)) :=
      ((((Lp.aestronglyMeasurable f).aemeasurable.norm.pow_const 2).congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])).div
        V.continuous.measurable.aemeasurable).aestronglyMeasurable
    refine hdom.mono' haesm ?_
    filter_upwards [dimOneHalfBallIndicatorL2_coeFn] with x hx
    rw [show (f : Space 1 → ℝ) x = (dimOneHalfBallIndicatorL2 : Space 1 → ℝ) x from rfl, hx]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, abs_one, one_pow,
        dimOneGaussianPotential_apply, Real.norm_eq_abs,
        abs_of_pos (div_pos one_pos (Real.exp_pos _)), one_div, ← Real.exp_neg, neg_neg]
      have hx_norm : ‖x‖ < 1 := (mem_ball_zero_iff.mp hxB).trans (by norm_num)
      exact Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
      simp
  refine ⟨V, hV_pos, f, u₀p, f, hV0, hV_lt, dimOneHalfBallIndicatorL2_ne_zero,
    dimOneGaussianInitialH2_ne_zero, dimOneHalfBallIndicatorL2_ne_zero, hint_f, hint_f, ?_, ?_⟩
  · intro t ht
    exact heatSolution_l2_decay_global hV_pos hint_f ht
  · intro t ht
    exact plateSolution_l2_bound_global le_rfl hV_pos hint_f ht

/-- Concrete low-dimensional (`n = 1`) intended-domain non-vacuity witness for the localized heat
and plate `L²` estimates on `Ω = Metric.ball 0 1`: the potential `V(x) = max 0 (1 - ‖x‖²)` is
strictly positive on `Ω`, nonnegative on `ℝ¹`, and identically zero outside `Ω` (so the global
theorems do not apply), while nonzero initial data supported inside `Ω` satisfy all localized
hypotheses and obey the decay and boundedness conclusions on `[0, ∞)`. -/
theorem exists_heat_and_plate_localized_nonvacuous_dim1 :
    let Ω : Set (Space 1) := Metric.ball 0 1
    ∃ (V : BoundedPotential 1) (hV_nonneg : ∀ x, 0 ≤ V x) (u₀_heat : L2Space 1)
      (u₀_plate : H2Space 1) (u₁_plate : L2Space 1),
      IsOpen Ω ∧ (∀ x ∈ Ω, 0 < V x) ∧ (∀ x ∉ Ω, V x = 0) ∧
      u₀_heat ≠ 0 ∧ u₀_plate ≠ 0 ∧ u₁_plate ≠ 0 ∧
      essSupportL2 u₀_heat ⊆ Ω ∧ essSupportL2 u₁_plate ⊆ Ω ∧
      IntegrableOn (fun x ↦ |u₀_heat x| ^ 2 / V x) Ω volume ∧
      IntegrableOn (fun x ↦ |u₁_plate x| ^ 2 / V x) Ω volume ∧
      (∀ t ≥ 0, (1 + t) * ‖heatSolution V hV_nonneg u₀_heat t‖ ^ 2 ≤
        ‖u₀_heat‖ ^ 2 + invPotentialIntegral V Ω u₀_heat) ∧
      (∀ t ≥ 0, ‖SobolevGreen.w22ValueL2 (plateSolution le_rfl V u₀_plate u₁_plate t)‖ ^ 2 ≤
        2 * (‖SobolevGreen.w22ValueL2 u₀_plate‖ ^ 2 + invPotentialIntegral V Ω u₁_plate)) := by
  intro Ω
  let V := dimOneCutoffPotential
  let f := dimOneHalfBallIndicatorL2
  let u₀p := dimOneGaussianInitialH2
  have hV_pos : ∀ x ∈ Ω, 0 < V x := fun x hx ↦ by
    have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    rw [dimOneCutoffPotential_apply]
    exact lt_max_of_lt_right (by nlinarith [norm_nonneg x])
  have hV_nonneg : ∀ x : Space 1, 0 ≤ V x := fun x ↦ by
    rw [dimOneCutoffPotential_apply]; exact le_max_left 0 _
  have hV_out : ∀ x ∉ Ω, V x = 0 := fun x hx ↦ by
    have hx1 : 1 ≤ ‖x‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr hx)
    rw [dimOneCutoffPotential_apply]
    exact max_eq_left (by nlinarith)
  have hint_f : IntegrableOn (fun x ↦ |f x| ^ 2 / V x) Ω volume := by
    let B := Metric.ball (0 : Space 1) (1 / 2)
    have hdom : Integrable (B.indicator fun _ : Space 1 ↦ (2 : ℝ)) volume :=
      (integrable_indicator_iff Metric.isOpen_ball.measurableSet).mpr
        (integrableOn_const measure_ball_lt_top.ne)
    have haesm : AEStronglyMeasurable (fun x ↦ |f x| ^ 2 / V x) (volume : Measure (Space 1)) :=
      ((((Lp.aestronglyMeasurable f).aemeasurable.norm.pow_const 2).congr
        (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])).div
        V.continuous.measurable.aemeasurable).aestronglyMeasurable
    refine (hdom.mono' haesm ?_).integrableOn
    filter_upwards [dimOneHalfBallIndicatorL2_coeFn] with x hx
    rw [show (f : Space 1 → ℝ) x = (dimOneHalfBallIndicatorL2 : Space 1 → ℝ) x from rfl, hx]
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, Set.indicator_of_mem hxB, abs_one, one_pow]
      have hx_norm : ‖x‖ < 1 / 2 := mem_ball_zero_iff.mp hxB
      have hVx_ge : (3 / 4 : ℝ) ≤ V x := by
        rw [dimOneCutoffPotential_apply]
        exact le_trans (by nlinarith [norm_nonneg x]) (le_max_right 0 _)
      have hVx_pos : 0 < V x := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hVx_pos), div_le_iff₀ hVx_pos]
      linarith
    · rw [Set.indicator_of_notMem hxB, Set.indicator_of_notMem hxB]
      simp
  refine ⟨V, hV_nonneg, f, u₀p, f, Metric.isOpen_ball, hV_pos, hV_out,
    dimOneHalfBallIndicatorL2_ne_zero, dimOneGaussianInitialH2_ne_zero,
    dimOneHalfBallIndicatorL2_ne_zero, essSupportL2_dimOneHalfBallIndicatorL2_subset,
    essSupportL2_dimOneHalfBallIndicatorL2_subset, hint_f, hint_f, ?_, ?_⟩
  · intro t ht
    exact heatSolution_l2_decay_localized Metric.isOpen_ball hV_pos hV_nonneg
      essSupportL2_dimOneHalfBallIndicatorL2_subset hint_f ht
  · intro t ht
    exact plateSolution_l2_bound_localized le_rfl Metric.isOpen_ball hV_pos hV_nonneg
      essSupportL2_dimOneHalfBallIndicatorL2_subset hint_f ht

end Papers.arxiv_2211_03389

end
