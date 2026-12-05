/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murad Banaji, Balázs Boros, Josef Hofbauer,
   "The smallest bimolecular mass-action system with a vertical Andronov-Hopf bifurcation",
   arXiv:2210.06119, https://arxiv.org/abs/2210.06119, DOI:
   https://doi.org/10.1016/j.aml.2023.108671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.QuasiFejer
public import Papers.arxiv_2210_06119.BoundaryDynamics
public import Papers.arxiv_2210_06119.CenterManifold

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Topology.UniformSpace.Compact

/-!
# Main Theorems: Critical Dynamics and Boundary Intersection of the Center Manifold

Complete proofs of Theorem 1 and Theorem 2
of Murad Banaji, Balázs Boros, and Josef Hofbauer, *The smallest bimolecular mass-action system
with a vertical Andronov--Hopf bifurcation* (`arXiv:2210.06119`), formalized in Lean with standard
axioms:

- **Theorem 1(i) (`lyapunovV_origSemiflow`)**: at criticality `κ 0 = κ 1 + κ 2`,
  `V(x, y, z) = (\kappa_2 / 2)(x - y + z)^2 + 2 \kappa_2 x y - 2 \kappa_4 \log(x y)` is a constant
  of motion along every forward trajectory in `posOrthant3`.
- **Theorem 1(ii) (`stableManifold`, `tendsto_origSemiflow_posEquilibrium_iff`)**: the global
  stable manifold of `posEquilibrium κ` in `nonnegOrthant3` is
  `\{(x, y, z) \in \mathbb{R}^3_{\geq 0} \mid x - y + z = 0 \wedge x y = \kappa_4 / \kappa_2\}`.
- **Theorem 1(iii) (`omegaLimitSet_origSemiflow_dichotomy`, `theorem_main`)**: the global
  real-analytic two-dimensional center manifold `centerManifold κ ⊆ posOrthant3` is foliated by
  `posEquilibrium κ` and nonconstant periodic orbits `origPeriodicOrbit κ q` (`q > 0`), and the
  `\omega`-limit set (`ODE.omegaLimitSet`) of every trajectory starting in `posOrthant3` is either
  `{posEquilibrium κ}` or one of the periodic orbits `Set.range (origPeriodicOrbit κ q)`.
- **Theorem 2 (`closure_centerManifold_inter_xZeroFacet_nonempty`,
  `closure_centerManifold_inter_frontier_nonnegOrthant3`, `theorem_intersect_boundary`)**: the
  intersection `closure (centerManifold κ) ∩ frontier nonnegOrthant3` equals the explicit Gaussian
  parametric curve `Set.range (boundaryCurve κ)`, which is the unique complete solution of
  `verticalHopfField κ` on `frontier nonnegOrthant3` up to time rescaling
  `\tau = \sqrt{2 \kappa_3 \kappa_4} t + \tau_0`.

## Main declarations

- `Papers.arxiv_2210_06119.origSemiflow_mem_posOrthant3`,
  `Papers.arxiv_2210_06119.lyapunovV_origSemiflow`
- `Papers.arxiv_2210_06119.stableManifold`,
  `Papers.arxiv_2210_06119.posEquilibrium_mem_stableManifold`,
  `Papers.arxiv_2210_06119.origSemiflow_mem_stableManifold`,
  `Papers.arxiv_2210_06119.tendsto_origSemiflow_posEquilibrium_iff`
- `Papers.arxiv_2210_06119.omegaLimitSet_origSemiflow_eq_singleton_of_mem_stableManifold`,
  `Papers.arxiv_2210_06119.omegaLimitSet_origSemiflow_eq_periodicOrbit_of_not_mem_stableManifold`,
  `Papers.arxiv_2210_06119.omegaLimitSet_origSemiflow_dichotomy`,
  `Papers.arxiv_2210_06119.theorem_main`
- `Papers.arxiv_2210_06119.closure_centerManifold_inter_xZeroFacet_nonempty`,
  `Papers.arxiv_2210_06119.closure_centerManifold_inter_frontier_nonnegOrthant3`,
  `Papers.arxiv_2210_06119.theorem_intersect_boundary`

## Source correspondence

- `sections/3_analysis.tex`:
  - Theorem 1 (`lines 24–36`): `lyapunovV_origSemiflow`, `stableManifold`,
    `tendsto_origSemiflow_posEquilibrium_iff`, `omegaLimitSet_origSemiflow_dichotomy`,
    `theorem_main`.
  - Theorem 2 (`lines 120–127`):
    `closure_centerManifold_inter_xZeroFacet_nonempty`,
    `closure_centerManifold_inter_frontier_nonnegOrthant3`, `theorem_intersect_boundary`.
-/

public section

open Filter Function Metric ODE Set
open scoped Topology

namespace Papers.arxiv_2210_06119

/-! ## 1. Constant of Motion `V` (Theorem 1(i)) -/

/-- Forward invariance of `posOrthant3` under `origSemiflow κ` at criticality `κ 0 = κ 1 + κ 2`. -/
theorem origSemiflow_mem_posOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ posOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    origSemiflow κ t x ∈ posOrthant3 := by
  have hx_nn := posOrthant3_subset_nonnegOrthant3 hx
  have hsol := posOrthant3_along_verticalHopfField_Ici (hκ 3)
    (fun s hs ↦ (hasDerivAt_origSemiflow hκ hcrit hx_nn hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hasDerivAt_origSemiflow hκ hcrit hx_nn hs.le)
    (by rwa [origSemiflow_zero hκ hcrit hx_nn])
  exact hsol t ht

/-- **Theorem 1(i)**: At criticality `κ 0 = κ 1 + κ 2` with positive rate
constants, `lyapunovV κ` is constant along every forward trajectory `t ↦ origSemiflow κ t x` in
`posOrthant3`. -/
theorem lyapunovV_origSemiflow {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2)
    {x : Fin 3 → ℝ} (hx : x ∈ posOrthant3) {t : ℝ} (ht : 0 ≤ t) :
    lyapunovV κ (origSemiflow κ t x) = lyapunovV κ x := by
  have hx_nn := posOrthant3_subset_nonnegOrthant3 hx
  have hpos : ∀ s ∈ Ici (0 : ℝ), 0 < origSemiflow κ s x 0 * origSemiflow κ s x 1 := fun s hs ↦ by
    have hs_pos := origSemiflow_mem_posOrthant3 hκ hcrit hx hs
    exact mul_pos (hs_pos 0) (hs_pos 1)
  have hconst := lyapunovV_eq_const_Ici hcrit
    (fun s hs ↦ (hasDerivAt_origSemiflow hκ hcrit hx_nn hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hasDerivAt_origSemiflow hκ hcrit hx_nn hs.le) hpos t ht
  rwa [origSemiflow_zero hκ hcrit hx_nn] at hconst

/-! ## 2. Global Stable Manifold of `(x^*, y^*, z^*)` (Theorem 1(ii)) -/

/-- The global stable manifold
`W^s(x^*, y^*, z^*) = \{(x, y, z) \in \mathbb{R}^3_{\geq 0} \mid x - y + z = 0 \wedge`
`x y = \kappa_4 / \kappa_2\}` of `posEquilibrium κ` at criticality `κ 0 = κ 1 + κ 2`. -/
@[expose] def stableManifold (κ : Fin 4 → ℝ) : Set (Fin 3 → ℝ) :=
  {x ∈ nonnegOrthant3 | x 0 - x 1 + x 2 = 0 ∧ x 0 * x 1 = κ 3 / κ 1}

theorem stableManifold_def (κ : Fin 4 → ℝ) :
    stableManifold κ = {x ∈ nonnegOrthant3 | x 0 - x 1 + x 2 = 0 ∧ x 0 * x 1 = κ 3 / κ 1} := rfl

@[simp] theorem mem_stableManifold_iff {κ : Fin 4 → ℝ} {x : Fin 3 → ℝ} :
    x ∈ stableManifold κ ↔ x ∈ nonnegOrthant3 ∧ x 0 - x 1 + x 2 = 0 ∧ x 0 * x 1 = κ 3 / κ 1 :=
  Iff.rfl

private lemma mem_stableManifold_iff_xyPosSet_and_coordPsi {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {x : Fin 3 → ℝ} :
    x ∈ stableManifold κ ↔
      x ∈ nonnegOrthant3 ∧ x ∈ xyPosSet ∧ coordPsi κ x 0 = 0 ∧ coordPsi κ x 1 = 0 := by
  have h1 := hκ 1; have h3 := hκ 3
  have hratio : 0 < κ 3 / κ 1 := div_pos h3 h1
  refine ⟨fun ⟨hx_nn, hlin, hmul⟩ ↦ ?_, fun ⟨hx_nn, hx_xy, hp0, hq0⟩ ↦ ?_⟩
  · have hx01_pos : 0 < x 0 * x 1 := hmul ▸ hratio
    have hx0_pos : 0 < x 0 :=
      lt_of_le_of_ne (hx_nn 0) fun h0 ↦ by
        rw [← h0, zero_mul] at hx01_pos; exact lt_irrefl 0 hx01_pos
    have hx1_pos : 0 < x 1 :=
      lt_of_le_of_ne (hx_nn 1) fun h1' ↦ by
        rw [← h1', mul_zero] at hx01_pos; exact lt_irrefl 0 hx01_pos
    refine ⟨hx_nn, ⟨hx0_pos, hx1_pos⟩, hlin, ?_⟩
    simp only [coordPsi_apply_one, ← Real.log_mul hx0_pos.ne' hx1_pos.ne', hmul, sub_self]
  · refine ⟨hx_nn, hp0, ?_⟩
    simp only [coordPsi_apply_one, ← Real.log_mul hx_xy.1.ne' hx_xy.2.ne', sub_eq_zero] at hq0
    have hexp := congrArg Real.exp hq0
    rwa [Real.exp_log (mul_pos hx_xy.1 hx_xy.2), Real.exp_log hratio] at hexp

/-- `posEquilibrium κ` belongs to `stableManifold κ` when `∀ i, 0 < κ i` and `κ 0 = κ 1 + κ 2`. -/
theorem posEquilibrium_mem_stableManifold {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    posEquilibrium κ ∈ stableManifold κ := by
  have hx_pos := posEquilibrium_mem_posOrthant3 hκ
  have h0 := coordPsi_posEquilibrium_eq_zero hκ hcrit
  exact (mem_stableManifold_iff_xyPosSet_and_coordPsi hκ).mpr
    ⟨posOrthant3_subset_nonnegOrthant3 hx_pos, posOrthant3_subset_xyPosSet hx_pos,
      congrFun h0 0, congrFun h0 1⟩

/-- Forward invariance of `stableManifold κ` under `origSemiflow κ`. -/
theorem origSemiflow_mem_stableManifold {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ stableManifold κ) {t : ℝ}
    (ht : 0 ≤ t) : origSemiflow κ t x ∈ stableManifold κ := by
  obtain ⟨hx_nn, hx_xy, hp0, hq0⟩ := (mem_stableManifold_iff_xyPosSet_and_coordPsi hκ).mp hx
  have hw_eq : coordPsi κ x = ![0, 0, coordPsi κ x 2] := by
    ext i; fin_cases i <;> simp [hp0, hq0]
  rw [origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit hx_nn hx_xy ht]
  refine (mem_stableManifold_iff_xyPosSet_and_coordPsi hκ).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [← origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit hx_nn hx_xy ht]
    exact origSemiflow_mem_nonnegOrthant3 hκ hcrit hx_nn ht
  · exact coordPsiInv_mem_xyPosSet hκ _
  · rw [coordPsi_coordPsiInv hκ, hw_eq]
    exact (transformedSemiflow_rAxis_coords hκ ht (coordPsi κ x 2)).1
  · rw [coordPsi_coordPsiInv hκ, hw_eq]
    exact (transformedSemiflow_rAxis_coords hκ ht (coordPsi κ x 2)).2

/-- **Theorem 1(ii)**: At criticality `κ 0 = κ 1 + κ 2` under positive
rate constants, a trajectory `t ↦ origSemiflow κ t x` (`x ∈ nonnegOrthant3`) converges to
`posEquilibrium κ` as `t → ∞` if and only if `x ∈ stableManifold κ`. -/
theorem tendsto_origSemiflow_posEquilibrium_iff {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ nonnegOrthant3) :
    Tendsto (fun t ↦ origSemiflow κ t x) atTop (𝓝 (posEquilibrium κ)) ↔ x ∈ stableManifold κ := by
  refine ⟨fun htend ↦ ?_, fun hx_st ↦ ?_⟩
  · have hx0_pos : 0 < x 0 := by
      refine lt_of_le_of_ne (hx 0) fun hx0 ↦ ?_
      have hzero : ∀ t ≥ (0 : ℝ), origSemiflow κ t x 0 = 0 := fun t ht ↦
        (coord_zero_eq_zero_iff_forall_Icc (a := 0) (b := t)
          (fun s hs ↦ (hasDerivAt_origSemiflow hκ hcrit hx hs.1).continuousAt.continuousWithinAt)
          (fun s hs ↦ hasDerivAt_origSemiflow hκ hcrit hx hs.1.le)
          ⟨le_rfl, ht⟩).mp (by rw [origSemiflow_zero hκ hcrit hx]; exact hx0.symm) t ⟨ht, le_rfl⟩
      have hlim0 := ((continuous_apply 0).tendsto (posEquilibrium κ)).comp htend
      have hconst0 : Tendsto (fun t ↦ origSemiflow κ t x 0) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hzero t ht).symm)
      have heq0 : posEquilibrium κ 0 = 0 := tendsto_nhds_unique hlim0 hconst0
      exact (posEquilibrium_mem_posOrthant3 hκ 0).ne' heq0
    have hx1_pos : 0 < x 1 := by
      refine lt_of_le_of_ne (hx 1) fun hx1 ↦ ?_
      have hzero : ∀ t ≥ (0 : ℝ), origSemiflow κ t x 1 = 0 := fun t ht ↦
        (coord_one_eq_zero_iff_forall_Icc (a := 0) (b := t)
          (fun s hs ↦ (hasDerivAt_origSemiflow hκ hcrit hx hs.1).continuousAt.continuousWithinAt)
          (fun s hs ↦ hasDerivAt_origSemiflow hκ hcrit hx hs.1.le)
          ⟨le_rfl, ht⟩).mp (by rw [origSemiflow_zero hκ hcrit hx]; exact hx1.symm) t ⟨ht, le_rfl⟩
      have hlim1 := ((continuous_apply 1).tendsto (posEquilibrium κ)).comp htend
      have hconst1 : Tendsto (fun t ↦ origSemiflow κ t x 1) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ (hzero t ht).symm)
      have heq1 : posEquilibrium κ 1 = 0 := tendsto_nhds_unique hlim1 hconst1
      exact (posEquilibrium_mem_posOrthant3 hκ 1).ne' heq1
    have hx_xy : x ∈ xyPosSet := ⟨hx0_pos, hx1_pos⟩
    have hpsi_cont : ContinuousAt (coordPsi κ) (posEquilibrium κ) :=
      (analyticAt_coordPsi
        (posOrthant3_subset_xyPosSet (posEquilibrium_mem_posOrthant3 hκ))).continuousAt
    have htend_w : Tendsto (fun t ↦ transformedSemiflow κ t (coordPsi κ x)) atTop (𝓝 0) := by
      rw [← coordPsi_posEquilibrium_eq_zero hκ hcrit]
      refine (hpsi_cont.tendsto.comp htend).congr'
        (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ ?_)
      dsimp only [Function.comp_def]
      rw [origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit hx hx_xy ht,
        coordPsi_coordPsiInv hκ]
    obtain ⟨hp0, hq0⟩ := (tendsto_transformedSemiflow_zero_iff hκ (coordPsi κ x)).mp htend_w
    exact (mem_stableManifold_iff_xyPosSet_and_coordPsi hκ).mpr ⟨hx, hx_xy, hp0, hq0⟩
  · obtain ⟨hx_nn, hx_xy, hp0, hq0⟩ := (mem_stableManifold_iff_xyPosSet_and_coordPsi hκ).mp hx_st
    have htend_w : Tendsto (fun t ↦ transformedSemiflow κ t (coordPsi κ x)) atTop (𝓝 0) :=
      (tendsto_transformedSemiflow_zero_iff hκ (coordPsi κ x)).mpr ⟨hp0, hq0⟩
    have htend_x : Tendsto (fun t ↦ coordPsiInv κ (transformedSemiflow κ t (coordPsi κ x)))
        atTop (𝓝 (posEquilibrium κ)) := by
      rw [← coordPsiInv_zero_eq_posEquilibrium hκ hcrit]
      exact (analyticAt_coordPsiInv κ 0).continuousAt.tendsto.comp htend_w
    exact htend_x.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦
      (origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit hx_nn hx_xy ht).symm)

/-! ## 3. Omega-Limit Set Dichotomy in `posOrthant3` (Theorem 1(iii)) -/

/-- Every trajectory starting in `stableManifold κ` has singleton `\omega`-limit set
`{posEquilibrium κ}`. -/
theorem omegaLimitSet_origSemiflow_eq_singleton_of_mem_stableManifold {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ}
    (hx : x ∈ stableManifold κ) :
    ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x) = {posEquilibrium κ} :=
  ODE.omegaLimitSet_eq_singleton_of_tendsto
    ((tendsto_origSemiflow_posEquilibrium_iff hκ hcrit hx.1).mpr hx)

private lemma isCompact_cylinder_and_invariant {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    {L a b : ℝ} (ha : ∀ w : Fin 3 → ℝ, hamiltonianH κ ![w 0, w 1] ≤ L →
      w 2 < a → 0 < transformedField κ w 2)
    (hb : ∀ w : Fin 3 → ℝ, hamiltonianH κ ![w 0, w 1] ≤ L →
      b < w 2 → transformedField κ w 2 < 0) :
    IsCompact {w : Fin 3 → ℝ | hamiltonianH κ ![w 0, w 1] ≤ L ∧ w 2 ∈ Icc a b} ∧
    ∀ w₀ : Fin 3 → ℝ, hamiltonianH κ ![w₀ 0, w₀ 1] = L → w₀ 2 ∈ Icc a b →
      ∀ t ≥ (0 : ℝ),
        transformedSemiflow κ t w₀ ∈
          {w : Fin 3 → ℝ | hamiltonianH κ ![w 0, w 1] ≤ L ∧ w 2 ∈ Icc a b} := by
  let K : Set (Fin 3 → ℝ) := {w | hamiltonianH κ ![w 0, w 1] ≤ L ∧ w 2 ∈ Icc a b}
  have hK : IsCompact K := by
    let e : (Fin 3 → ℝ) ≃ₜ (Fin 2 → ℝ) × ℝ :=
      { toFun := fun w ↦ (![w 0, w 1], w 2)
        invFun := fun p ↦ ![p.1 0, p.1 1, p.2]
        left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ Prod.ext (by ext i; fin_cases i <;> rfl) rfl
        continuous_toFun := by
          refine Continuous.prodMk (continuous_pi ?_) (continuous_apply 2)
          exact Fin.forall_fin_two.mpr ⟨continuous_apply 0, continuous_apply 1⟩
        continuous_invFun := continuous_pi fun i ↦ by
          fin_cases i
          · exact (continuous_apply (0 : Fin 2)).comp continuous_fst
          · exact (continuous_apply (1 : Fin 2)).comp continuous_fst
          · exact continuous_snd }
    have hpre : K = e ⁻¹' ({pq : Fin 2 → ℝ | hamiltonianH κ pq ≤ L} ×ˢ Icc a b) := by
      ext w; simp [K, e]
    rw [hpre, ← e.isCompact_image, e.image_preimage]
    exact (isCompact_hamiltonianH_sublevel hκ L).prod isCompact_Icc
  refine ⟨hK, fun w₀ hHw₀ hw₀2 t ht ↦ ?_⟩
  have hH_const : ∀ s ≥ (0 : ℝ),
      hamiltonianH κ ![transformedSemiflow κ s w₀ 0, transformedSemiflow κ s w₀ 1] = L :=
    fun s hs ↦ by
      rw [transformedSemiflow_proj_planarFlow hκ hs w₀, hamiltonianH_planarFlow hκ, hHw₀]
  have hr_d_all : ∀ s ≥ (0 : ℝ), HasDerivAt (fun r ↦ transformedSemiflow κ r w₀ 2)
      (transformedField κ (transformedSemiflow κ s w₀) 2) s := fun s hs ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_transformedSemiflow hκ w₀ hs)
  have hr_cont : ContinuousOn (fun s ↦ transformedSemiflow κ s w₀ 2) (Ico 0 (t + 1)) := fun s hs ↦
    (hr_d_all s hs.1).continuousAt.continuousWithinAt
  have hr_d : ∀ s ∈ Ico 0 (t + 1),
      HasDerivWithinAt (fun r ↦ transformedSemiflow κ r w₀ 2)
        (transformedField κ (transformedSemiflow κ s w₀) 2) (Ici s) s := fun s hs ↦
    (hr_d_all s hs.1).hasDerivWithinAt
  have ht_mem : t ∈ Ico 0 (t + 1) := ⟨ht, lt_add_one t⟩
  have hle_b : transformedSemiflow κ t w₀ 2 ≤ b :=
    ODE.le_of_hasDerivWithinAt_nonpos_of_gt hr_cont hr_d
      (by rw [transformedSemiflow_zero hκ]; exact hw₀2.2)
      (fun s hs hgt ↦ (hb _ (hH_const s hs.1).le hgt).le) t ht_mem
  have hge_a : a ≤ transformedSemiflow κ t w₀ 2 := by
    have hneg := ODE.le_of_hasDerivWithinAt_nonpos_of_gt
      (y := fun s ↦ -transformedSemiflow κ s w₀ 2) (B := -a)
      hr_cont.neg (fun s hs ↦ (hr_d s hs).neg)
      (by rw [transformedSemiflow_zero hκ]; exact neg_le_neg hw₀2.1)
      (fun s hs hgt ↦ neg_nonpos.mpr (ha _ (hH_const s hs.1).le (by linarith)).le) t ht_mem
    linarith
  exact ⟨(hH_const t ht).le, ⟨hge_a, hle_b⟩⟩

private lemma tendsto_dist_origSemiflow_origPeriodicOrbit_zero {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ posOrthant3) {q s₀ : ℝ} (hq : 0 < q)
    (hflow : planarFlow κ s₀ ![0, q] = ![coordPsi κ x 0, coordPsi κ x 1]) :
    Tendsto (fun t ↦ dist (origSemiflow κ t x) (origPeriodicOrbit κ q (t + s₀))) atTop (𝓝 0) := by
  let w₀ : Fin 3 → ℝ := coordPsi κ x
  let w₁ : Fin 3 → ℝ := periodicOrbit3D κ q s₀
  let L : ℝ := hamiltonianH κ ![0, q]
  have hL_pos : 0 < L := by
    dsimp [L]; rw [hamiltonianH_def]
    simpa [potentialQ_zero] using strictMonoOn_potentialQ_Ici (hκ 3) le_rfl hq.le hq
  have hproj1 : ![w₁ 0, w₁ 1] = ![w₀ 0, w₀ 1] :=
    (periodicOrbit3D_proj_planarFlow hκ hq s₀).trans hflow
  have hw1_0 : w₁ 0 = w₀ 0 := congrFun hproj1 0
  have hw1_1 : w₁ 1 = w₀ 1 := congrFun hproj1 1
  have hH_w0 : hamiltonianH κ ![w₀ 0, w₀ 1] = L := by
    rw [← hw1_0, ← hw1_1, hproj1]
    change hamiltonianH κ ![coordPsi κ x 0, coordPsi κ x 1] = hamiltonianH κ ![0, q]
    rw [← hflow, hamiltonianH_planarFlow hκ]
  have hH_w1 : hamiltonianH κ ![w₁ 0, w₁ 1] = L := by rw [hw1_0, hw1_1, hH_w0]
  obtain ⟨r_low, r_high, _, _, hhigh, hlow⟩ := exists_cylinder_trapping hκ hL_pos.le
  let a : ℝ := min r_low (min (w₀ 2) (w₁ 2) - 1)
  let b : ℝ := max r_high (max (w₀ 2) (w₁ 2) + 1)
  have hw₀2_mem : w₀ 2 ∈ Icc a b := by
    dsimp [a, b]
    refine ⟨?_, ?_⟩
    · linarith [min_le_right r_low (min (w₀ 2) (w₁ 2) - 1), min_le_left (w₀ 2) (w₁ 2)]
    · linarith [le_max_right r_high (max (w₀ 2) (w₁ 2) + 1), le_max_left (w₀ 2) (w₁ 2)]
  have hw₁2_mem : w₁ 2 ∈ Icc a b := by
    dsimp [a, b]
    refine ⟨?_, ?_⟩
    · linarith [min_le_right r_low (min (w₀ 2) (w₁ 2) - 1), min_le_right (w₀ 2) (w₁ 2)]
    · linarith [le_max_right r_high (max (w₀ 2) (w₁ 2) + 1), le_max_right (w₀ 2) (w₁ 2)]
  obtain ⟨hK, hK_inv⟩ := isCompact_cylinder_and_invariant hκ
    (fun w hw hr ↦ hlow w hw (lt_of_lt_of_le hr (min_le_left _ _)))
    (fun w hw hr ↦ hhigh w hw (lt_of_le_of_lt (le_max_left _ _) hr))
  have hcont_inv : Continuous (coordPsiInv κ) :=
    continuous_iff_continuousAt.mpr fun w ↦ (analyticAt_coordPsiInv κ w).continuousAt
  have hunif : UniformContinuousOn (coordPsiInv κ)
      {w : Fin 3 → ℝ | hamiltonianH κ ![w 0, w 1] ≤ L ∧ w 2 ∈ Icc a b} :=
    hK.uniformContinuousOn_of_continuous hcont_inv.continuousOn
  have hw_dist_le : ∀ t ≥ (0 : ℝ),
      dist (transformedSemiflow κ t w₀) (transformedSemiflow κ t w₁) ≤
        Real.exp (-fiberDecayRate κ L * t) * |w₀ 2 - w₁ 2| := fun t ht ↦ by
    rw [dist_pi_le_iff (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))]
    have hproj_t := (transformedSemiflow_proj_planarFlow hκ ht w₀).trans
      ((congrArg (planarFlow κ t) hproj1.symm).trans
        (transformedSemiflow_proj_planarFlow hκ ht w₁).symm)
    have h0_eq : transformedSemiflow κ t w₀ 0 = transformedSemiflow κ t w₁ 0 := congrFun hproj_t 0
    have h1_eq : transformedSemiflow κ t w₀ 1 = transformedSemiflow κ t w₁ 1 := congrFun hproj_t 1
    intro i; fin_cases i
    · simp only [Fin.zero_eta]
      rw [Real.dist_eq, h0_eq, sub_self, abs_zero]
      exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    · simp only [Fin.mk_one]
      rw [Real.dist_eq, h1_eq, sub_self, abs_zero]
      exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    · simp only [Fin.reduceFinMk]
      rw [Real.dist_eq]
      have hw0_vec : w₀ = ![w₁ 0, w₁ 1, w₀ 2] := by ext j; fin_cases j <;> simp [hw1_0, hw1_1]
      have hw1_vec : w₁ = ![w₁ 0, w₁ 1, w₁ 2] := by ext j; fin_cases j <;> rfl
      rw [hw0_vec, hw1_vec]
      exact norm_sub_transformedSemiflow_two_le hκ hL_pos hH_w1 (w₁ 2) (w₀ 2) ht
  have hw_tend : Tendsto (fun t ↦ dist (transformedSemiflow κ t w₀) (transformedSemiflow κ t w₁))
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hw_dist_le t ht) ?_
    have hbot : Tendsto (fun t : ℝ ↦ (-fiberDecayRate κ L) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (fiberDecayRate_pos hκ L))
    simpa using (Real.tendsto_exp_atBot.comp hbot).mul_const |w₀ 2 - w₁ 2|
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (Metric.tendsto_nhds.mp hw_tend) δ hδ] with t ht hdt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hdt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hx_eq : origSemiflow κ t x = coordPsiInv κ (transformedSemiflow κ t w₀) :=
    origSemiflow_eq_coordPsiInv_transformedSemiflow hκ hcrit
      (posOrthant3_subset_nonnegOrthant3 hx) (posOrthant3_subset_xyPosSet hx) ht
  have horb_eq : origPeriodicOrbit κ q (t + s₀) = coordPsiInv κ (transformedSemiflow κ t w₁) := by
    rw [origPeriodicOrbit_def, periodicOrbit3D_add_eq_transformedSemiflow hκ hq ht s₀]
  rw [hx_eq, horb_eq]
  exact hδ_unif _ (hK_inv w₀ hH_w0 hw₀2_mem t ht) _ (hK_inv w₁ hH_w1 hw₁2_mem t ht) hdt

private lemma origPeriodicOrbit_add_nat_mul {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) (u : ℝ) (k : ℕ) :
    origPeriodicOrbit κ q (u + (k : ℝ) * planarPeriod κ q) = origPeriodicOrbit κ q u := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.cast_add_one, add_mul, one_mul, ← add_assoc]
      exact (origPeriodicOrbit_periodic hκ hq _).trans ih

private lemma origPeriodicOrbit_add_int_mul {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) {q : ℝ}
    (hq : 0 < q) (u : ℝ) (m : ℤ) :
    origPeriodicOrbit κ q (u + (m : ℝ) * planarPeriod κ q) = origPeriodicOrbit κ q u := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc]
      exact (origPeriodicOrbit_periodic hκ hq _).trans ih
  | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
      have hstep := origPeriodicOrbit_periodic hκ hq
        (u + (-(k : ℕ) : ℤ) * planarPeriod κ q - planarPeriod κ q)
      rw [sub_add_cancel] at hstep
      exact hstep.symm.trans ih

/-- Every trajectory starting in `posOrthant3 \ stableManifold κ` has `\omega`-limit set equal to
a unique periodic orbit `Set.range (origPeriodicOrbit κ q)` (`0 < q`) in `centerManifold κ`. -/
theorem omegaLimitSet_origSemiflow_eq_periodicOrbit_of_not_mem_stableManifold {κ : Fin 4 → ℝ}
    (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ posOrthant3)
    (hx_not : x ∉ stableManifold κ) :
    ∃ q > (0 : ℝ), ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x) =
      Set.range (origPeriodicOrbit κ q) := by
  let pq₀ : Fin 2 → ℝ := ![coordPsi κ x 0, coordPsi κ x 1]
  have hpq₀_ne : pq₀ ≠ 0 := fun hpq0 ↦ hx_not
    ((mem_stableManifold_iff_xyPosSet_and_coordPsi hκ).mpr
      ⟨posOrthant3_subset_nonnegOrthant3 hx, posOrthant3_subset_xyPosSet hx,
        congrFun hpq0 0, congrFun hpq0 1⟩)
  obtain ⟨q, ⟨hq, ⟨s₀, ⟨_, hs₀_flow⟩, -⟩⟩, -⟩ := existsUnique_planarFlow_orbit hκ hpq₀_ne
  refine ⟨q, hq, ?_⟩
  have hdist_tend := tendsto_dist_origSemiflow_origPeriodicOrbit_zero hκ hcrit hx hq hs₀_flow
  have hτ := planarPeriod_pos hκ hq
  have horb_cont : Continuous (origPeriodicOrbit κ q) :=
    continuous_iff_continuousAt.mpr fun s ↦
      (analyticOnNhd_origPeriodicOrbit hκ hq s (mem_univ s)).continuousAt
  ext y
  rw [ODE.mem_omegaLimitSet_iff_exists_seq]
  refine ⟨?_, ?_⟩
  · rintro ⟨t, ht_top, ht_lim⟩
    let r : ℕ → ℝ := fun k ↦ (t k + s₀) - ⌊(t k + s₀) / planarPeriod κ q⌋ * planarPeriod κ q
    have hr_icc : ∀ k : ℕ, r k ∈ Icc 0 (planarPeriod κ q) := fun k ↦
      ⟨by dsimp [r]; linarith [(le_div_iff₀ hτ).mp (Int.floor_le ((t k + s₀) / planarPeriod κ q))],
       by dsimp [r]
          linarith [(div_lt_iff₀ hτ).mp (Int.lt_floor_add_one ((t k + s₀) / planarPeriod κ q))]⟩
    obtain ⟨r_star, _, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hr_icc
    have horb_φ : Tendsto (fun k ↦ origPeriodicOrbit κ q (t (φ k) + s₀)) atTop
        (𝓝 (origPeriodicOrbit κ q r_star)) := by
      have h1 := (horb_cont.tendsto r_star).comp hφ_lim
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp_def, r]
      have hshift : t (φ k) + s₀ =
          ((t (φ k) + s₀) - ⌊(t (φ k) + s₀) / planarPeriod κ q⌋ * planarPeriod κ q) +
            (⌊(t (φ k) + s₀) / planarPeriod κ q⌋ : ℝ) * planarPeriod κ q := by ring
      conv_rhs => rw [hshift]
      exact (origPeriodicOrbit_add_int_mul hκ hq _ _).symm
    have hdist_φ : Tendsto
        (fun k ↦ dist (origSemiflow κ (t (φ k)) x) (origPeriodicOrbit κ q (t (φ k) + s₀)))
        atTop (𝓝 0) := hdist_tend.comp (ht_top.comp hφ_mono.tendsto_atTop)
    have hdist_y : Tendsto
        (fun k ↦ dist (origSemiflow κ (t (φ k)) x) (origPeriodicOrbit κ q (t (φ k) + s₀)))
        atTop (𝓝 (dist y (origPeriodicOrbit κ q r_star))) :=
      (ht_lim.comp hφ_mono.tendsto_atTop).dist horb_φ
    exact ⟨r_star, (dist_eq_zero.mp (tendsto_nhds_unique hdist_y hdist_φ)).symm⟩
  · rintro ⟨u, rfl⟩
    let t : ℕ → ℝ := fun k ↦ (u - s₀) + (k : ℝ) * planarPeriod κ q
    have ht_top : Tendsto t atTop atTop :=
      tendsto_atTop_add_const_left atTop (u - s₀)
        (tendsto_natCast_atTop_atTop.atTop_mul_const hτ)
    refine ⟨t, ht_top, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine (hdist_tend.comp ht_top).congr fun k ↦ ?_
    dsimp only [Function.comp_def, t]
    have hshift : (u - s₀) + (k : ℝ) * planarPeriod κ q + s₀ =
        u + (k : ℝ) * planarPeriod κ q := by ring
    rw [hshift, origPeriodicOrbit_add_nat_mul hκ hq u k]

/-- **Complete `\omega`-limit set dichotomy in `posOrthant3`**: at criticality `κ 0 = κ 1 + κ 2`
under positive rate constants, for every `x ∈ posOrthant3`, either
1. `x ∈ stableManifold κ` and `ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x) = {posEquilibrium κ}`,
   or
2. there exists `q > 0` such that `ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x)` equals the
   nonconstant periodic orbit `Set.range (origPeriodicOrbit κ q)` in `centerManifold κ`. -/
theorem omegaLimitSet_origSemiflow_dichotomy {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) {x : Fin 3 → ℝ} (hx : x ∈ posOrthant3) :
    (x ∈ stableManifold κ ∧
      ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x) = {posEquilibrium κ}) ∨
    (∃ q > (0 : ℝ),
      ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x) = Set.range (origPeriodicOrbit κ q) ∧
      Set.range (origPeriodicOrbit κ q) ⊆ centerManifold κ ∧
      Function.Periodic (origPeriodicOrbit κ q) (planarPeriod κ q) ∧
      0 < planarPeriod κ q ∧
      origPeriodicOrbit κ q (planarPeriod κ q / 2) ≠ origPeriodicOrbit κ q 0) := by
  by_cases hx_st : x ∈ stableManifold κ
  · exact Or.inl
      ⟨hx_st, omegaLimitSet_origSemiflow_eq_singleton_of_mem_stableManifold hκ hcrit hx_st⟩
  · obtain ⟨q, hq, homega⟩ :=
      omegaLimitSet_origSemiflow_eq_periodicOrbit_of_not_mem_stableManifold hκ hcrit hx hx_st
    exact Or.inr ⟨q, hq, homega,
      by rintro _ ⟨t, rfl⟩; exact origPeriodicOrbit_mem_centerManifold hq t,
      origPeriodicOrbit_periodic hκ hq, planarPeriod_pos hκ hq,
      origPeriodicOrbit_halfPeriod_ne_zero hκ hq⟩

/-- **Theorem 1**: For the mass-action system `verticalHopfField κ` with
`∀ i, 0 < κ i` and `κ 0 = κ 1 + κ 2`:
- **(i)** `lyapunovV κ` is a constant of motion along every forward trajectory in `posOrthant3`;
- **(ii)** the stable manifold of `posEquilibrium κ` in `nonnegOrthant3` is
  `\{x \in \mathbb{R}^3_{\geq 0} \mid x_0 - x_1 + x_2 = 0 \wedge x_0 x_1 = \kappa_4 / \kappa_2\}$;
- **(iii)** `centerManifold κ` is a two-dimensional real-analytic invariant submanifold of
  `posOrthant3` composed of `posEquilibrium κ` and nonconstant periodic orbits
  `origPeriodicOrbit κ q` (`0 < q`), and the `\omega`-limit set of any initial condition
  `x ∈ posOrthant3` is either `{posEquilibrium κ}` or one of the periodic orbits in
  `centerManifold κ`. -/
theorem theorem_main {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i) (hcrit : κ 0 = κ 1 + κ 2) :
    (∀ x ∈ posOrthant3, ∀ t ≥ (0 : ℝ), lyapunovV κ (origSemiflow κ t x) = lyapunovV κ x) ∧
    (∀ x ∈ nonnegOrthant3,
      Tendsto (fun t ↦ origSemiflow κ t x) atTop (𝓝 (posEquilibrium κ)) ↔
        x 0 - x 1 + x 2 = 0 ∧ x 0 * x 1 = κ 3 / κ 1) ∧
    (TauCeti.IsAnalyticSubmanifold 2 (centerManifold κ) ∧
      centerManifold κ ⊆ posOrthant3 ∧
      (∀ x ∈ centerManifold κ, ∀ t ≥ (0 : ℝ), origSemiflow κ t x ∈ centerManifold κ) ∧
      (∀ x ∈ posOrthant3,
        ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x) = {posEquilibrium κ} ∨
          ∃ q > (0 : ℝ),
            Set.range (origPeriodicOrbit κ q) ⊆ centerManifold κ ∧
            Function.Periodic (origPeriodicOrbit κ q) (planarPeriod κ q) ∧
            origPeriodicOrbit κ q (planarPeriod κ q / 2) ≠ origPeriodicOrbit κ q 0 ∧
            ODE.omegaLimitSet (fun t ↦ origSemiflow κ t x) =
              Set.range (origPeriodicOrbit κ q))) := by
  refine ⟨fun x hx t ht ↦ lyapunovV_origSemiflow hκ hcrit hx ht,
    fun x hx ↦ (tendsto_origSemiflow_posEquilibrium_iff hκ hcrit hx).trans
      ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩,
    isAnalyticSubmanifold_centerManifold hκ hcrit,
    centerManifold_subset_posOrthant3 hκ hcrit,
    fun x hx t ht ↦ origSemiflow_mem_centerManifold hκ hcrit hx ht,
    fun x hx ↦ ?_⟩
  rcases omegaLimitSet_origSemiflow_dichotomy hκ hcrit hx with ⟨_, hsing⟩ |
    ⟨q, hq, homega, hsub, hper, _, hnonconst⟩
  · exact Or.inl hsing
  · exact Or.inr ⟨q, hq, hsub, hper, hnonconst, homega⟩

/-! ## 4. Boundary Intersection of `\overline{\mathcal{M}}` (Theorem 2) -/

/-- Nonemptiness of `closure (centerManifold κ) ∩ xZeroFacet`: constructed along a sequence
`(x_n, y_n, z_n) = \Psi^{-1}(w_n)` on `centerManifold κ` with `p_n = -1` and
`q_n = -(n + 1) → -∞`. -/
theorem closure_centerManifold_inter_xZeroFacet_nonempty {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    (closure (centerManifold κ) ∩ xZeroFacet).Nonempty := by
  have h0 := hκ 0; have h1 := hκ 1; have h2 := hκ 2; have h3 := hκ 3
  have hex_seq : ∀ n : ℕ, ∃ q > (0 : ℝ), ∃ s : ℝ,
      planarFlow κ s ![0, q] = ![-1, -((n : ℝ) + 1)] := fun n ↦ by
    have hne : (![-1, -((n : ℝ) + 1)] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
      have h0' := congrFun h 0
      simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0'
      linarith
    obtain ⟨q, ⟨hq, ⟨s, ⟨_, hs⟩, -⟩⟩, -⟩ := existsUnique_planarFlow_orbit hκ hne
    exact ⟨q, hq, s, hs⟩
  choose q hq_pos s hs_flow using hex_seq
  let x : ℕ → Fin 3 → ℝ := fun n ↦ origPeriodicOrbit κ (q n) (s n)
  have hx_M : ∀ n : ℕ, x n ∈ centerManifold κ := fun n ↦
    origPeriodicOrbit_mem_centerManifold (hq_pos n) (s n)
  have hx_pos : ∀ n : ℕ, x n ∈ posOrthant3 := fun n ↦
    origPeriodicOrbit_mem_posOrthant3 hκ hcrit (hq_pos n) (s n)
  have hpsi_x : ∀ n : ℕ, coordPsi κ (x n) = periodicOrbit3D κ (q n) (s n) := fun n ↦ by
    dsimp only [x]; rw [origPeriodicOrbit_def]; exact coordPsi_coordPsiInv hκ _
  have hp_eq : ∀ n : ℕ, x n 0 - x n 1 + x n 2 = -1 := fun n ↦ by
    have h0 := congrFun (hpsi_x n) 0
    have hp0 :=
      congrFun ((periodicOrbit3D_proj_planarFlow hκ (hq_pos n) (s n)).trans (hs_flow n)) 0
    simp only [coordPsi_apply_zero, Matrix.cons_val_zero] at h0 hp0
    exact h0.trans hp0
  have hy_ge_one : ∀ n : ℕ, 1 ≤ x n 1 := fun n ↦ by
    have h0 := (hx_pos n 0).le; have h2' := (hx_pos n 2).le
    linarith [hp_eq n]
  have hxy_prod : ∀ n : ℕ, x n 0 * x n 1 = (κ 3 / κ 1) * Real.exp (-((n : ℝ) + 1)) := fun n ↦ by
    have hq1 :=
      congrFun ((periodicOrbit3D_proj_planarFlow hκ (hq_pos n) (s n)).trans (hs_flow n)) 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hq1
    have hinv0 : x n 0 = hopfAlpha κ / κ 0 * Real.exp (-periodicOrbit3D κ (q n) (s n) 2) := rfl
    have hinv1 : x n 1 =
        hopfAlpha κ / κ 2 * Real.exp (periodicOrbit3D κ (q n) (s n) 1 +
          periodicOrbit3D κ (q n) (s n) 2) := rfl
    rw [hinv0, hinv1, hq1]
    have hexp : Real.exp (-periodicOrbit3D κ (q n) (s n) 2) *
        Real.exp (-((n : ℝ) + 1) + periodicOrbit3D κ (q n) (s n) 2) =
          Real.exp (-((n : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have ha_mul : (hopfAlpha κ / κ 0) * (hopfAlpha κ / κ 2) = κ 3 / κ 1 := by
      rw [div_mul_div_comm, ← sq, hopfAlpha_sq (fun i ↦ (hκ i).le)]; field_simp
    calc (hopfAlpha κ / κ 0 * Real.exp (-periodicOrbit3D κ (q n) (s n) 2)) *
          (hopfAlpha κ / κ 2 * Real.exp (-((n : ℝ) + 1) + periodicOrbit3D κ (q n) (s n) 2))
      _ = ((hopfAlpha κ / κ 0) * (hopfAlpha κ / κ 2)) *
            (Real.exp (-periodicOrbit3D κ (q n) (s n) 2) *
              Real.exp (-((n : ℝ) + 1) + periodicOrbit3D κ (q n) (s n) 2)) := by ring
      _ = (κ 3 / κ 1) * Real.exp (-((n : ℝ) + 1)) := by rw [ha_mul, hexp]
  have hx0_le : ∀ n : ℕ, x n 0 ≤ (κ 3 / κ 1) * Real.exp (-((n : ℝ) + 1)) := fun n ↦ by
    calc x n 0 = x n 0 * 1 := (mul_one _).symm
      _ ≤ x n 0 * x n 1 := mul_le_mul_of_nonneg_left (hy_ge_one n) (hx_pos n 0).le
      _ = (κ 3 / κ 1) * Real.exp (-((n : ℝ) + 1)) := hxy_prod n
  have hyz_lt : ∀ n : ℕ, x n 1 * x n 2 < 2 * κ 3 / κ 2 := fun n ↦ by
    obtain ⟨γ, T, hT, hper, hγ0, hγ⟩ :=
      (centerManifold_invariant_and_periodic hκ hcrit (hx_M n)).2.1
    rw [← hγ0]
    exact mul_coords_one_two_lt_of_periodic hκ hcrit hT hper
      (fun t ↦ ⟨centerManifold_subset_posOrthant3 hκ hcrit (hγ t).1, (hγ t).2⟩) 0
  have hx2_le : ∀ n : ℕ, x n 2 ≤ 2 * κ 3 / κ 2 := fun n ↦ by
    calc x n 2 = 1 * x n 2 := (one_mul _).symm
      _ ≤ x n 1 * x n 2 := mul_le_mul_of_nonneg_right (hy_ge_one n) (hx_pos n 2).le
      _ ≤ 2 * κ 3 / κ 2 := (hyz_lt n).le
  let M_box : ℝ := κ 3 / κ 1 + 2 * κ 3 / κ 2 + 1
  let B : Set (Fin 3 → ℝ) := Set.univ.pi (fun _ : Fin 3 ↦ Icc 0 M_box)
  have hB_comp : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hx_mem_B : ∀ n : ℕ, x n ∈ B := fun n i _ ↦ by
    refine ⟨(hx_pos n i).le, ?_⟩
    have hexp_le : (κ 3 / κ 1) * Real.exp (-((n : ℝ) + 1)) ≤ κ 3 / κ 1 :=
      mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
    have hterm_pos : 0 < 2 * κ 3 / κ 2 := by positivity
    have hratio_pos : 0 < κ 3 / κ 1 := by positivity
    fin_cases i
    · change x n 0 ≤ M_box; dsimp [M_box]; linarith [hx0_le n, hexp_le]
    · change x n 1 ≤ M_box; dsimp [M_box]; linarith [hp_eq n, hx0_le n, hexp_le, hx2_le n]
    · change x n 2 ≤ M_box; dsimp [M_box]; linarith [hx2_le n]
  obtain ⟨x_star, hx_star_B, φ, hφ_mono, hφ_lim⟩ := hB_comp.tendsto_subseq hx_mem_B
  have hx_star_cl : x_star ∈ closure (centerManifold κ) :=
    mem_closure_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hx_M (φ k))
  have hx_star_nn : x_star ∈ nonnegOrthant3 := fun i ↦ (hx_star_B i (mem_univ i)).1
  have hx_star_0 : x_star 0 = 0 := by
    have hlim0 := ((continuous_apply 0).tendsto x_star).comp hφ_lim
    have hsq0 : Tendsto (fun k : ℕ ↦ x (φ k) 0) atTop (𝓝 0) := by
      refine squeeze_zero (fun k ↦ (hx_pos (φ k) 0).le) (fun k ↦ hx0_le (φ k)) ?_
      have hbot : Tendsto (fun k : ℕ ↦ -(((φ k : ℕ) : ℝ) + 1)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp
          (tendsto_atTop_add_const_right atTop 1
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
      simpa using (Real.tendsto_exp_atBot.comp hbot).const_mul (κ 3 / κ 1)
    exact tendsto_nhds_unique hlim0 hsq0
  exact ⟨x_star, hx_star_cl, hx_star_nn, hx_star_0⟩

/-- **Theorem 2, first statement**:
`closure (centerManifold κ) ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ)`. -/
theorem closure_centerManifold_inter_frontier_nonnegOrthant3 {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    closure (centerManifold κ) ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ) :=
  closure_inter_frontier_eq_range_boundaryCurve_of_periodic_surface hκ hcrit
    (centerManifold_subset_posOrthant3 hκ hcrit)
    (fun _ hx ↦ (centerManifold_invariant_and_periodic hκ hcrit hx).2.1)
    (closure_centerManifold_inter_xZeroFacet_nonempty hκ hcrit)

/-- **Theorem 2**: At criticality `κ 0 = κ 1 + κ 2` under
positive rate constants:
1. `closure (centerManifold κ) ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ)`, where
   `boundaryCurve κ τ` is given explicitly in terms of the standard normal density
   `\varphi(\tau) = (2\pi)^{-1/2} e^{-\tau^2/2}` and distribution function
   `\Phi(\tau) = \int_{-\infty}^\tau \varphi(s)\,ds`;
2. up to the time rescaling `\tau = \sqrt{2 \kappa_3 \kappa_4} t + \tau_0`, this curve is the
   unique complete solution of `verticalHopfField κ` on `frontier nonnegOrthant3`. -/
theorem theorem_intersect_boundary {κ : Fin 4 → ℝ} (hκ : ∀ i, 0 < κ i)
    (hcrit : κ 0 = κ 1 + κ 2) :
    closure (centerManifold κ) ∩ frontier nonnegOrthant3 = Set.range (boundaryCurve κ) ∧
    (∀ τ : ℝ, boundaryCurve κ τ = Real.sqrt (2 * κ 3 / κ 2) • ![0,
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2)) /
        (∫ s in Set.Iic τ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2)),
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-τ ^ 2 / 2)) /
        (∫ s in Set.Iic τ, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-s ^ 2 / 2)) + τ]) ∧
    ∀ γ : ℝ → Fin 3 → ℝ,
      ((∀ t : ℝ, HasDerivAt γ (verticalHopfField κ (γ t)) t) ∧
        (∀ t : ℝ, γ t ∈ frontier nonnegOrthant3)) ↔
        ∃! τ₀ : ℝ, ∀ t : ℝ, γ t = boundaryCurve κ (Real.sqrt (2 * κ 2 * κ 3) * t + τ₀) :=
  ⟨closure_centerManifold_inter_frontier_nonnegOrthant3 hκ hcrit,
   boundaryCurve_eq_explicit_gaussian_formula κ,
   fun _ ↦ unique_complete_solution_on_frontier_nonnegOrthant3 hκ⟩

end Papers.arxiv_2210_06119
