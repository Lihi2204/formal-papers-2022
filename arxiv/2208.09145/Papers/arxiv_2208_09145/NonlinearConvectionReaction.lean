module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gung-Min Gie, Youngjoon Hong, Chang-Yeol
   Jung, "Semi-analytic PINN methods for singularly perturbed boundary value problems",
   arXiv:2208.09145, https://arxiv.org/abs/2208.09145v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09145.LinearConvectionDiffusion

import PaperLib.Analysis.FixedPoint.SchaeferRetraction
import PaperLib.Analysis.ODE.DirichletBVP
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.UniformConvergence
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Enriched Two-Layer PINNs for Convection-Diffusion Equations with a Nonlinear Reaction

This module formalizes Subsection 3.1 of Gie, Hong, and Jung, *Semi-analytic PINN methods for
singularly perturbed boundary value problems* (`arXiv:2208.09145`), in Lean with standard axioms.

It develops:

1. **Singularly perturbed 1D semilinear convection-diffusion-reaction boundary value problem**:
   the cubic semilinear operator $N_\varepsilon u(x) = -\varepsilon u_{xx}(x) - u_x(x) + u(x)^3$
   (`nonlinConvReacOp`, `nonlinConvReacOp_def`, `nonlinConvReacOp_apply`,
   `nonlinConvReacOp_eq_convDiffOp_add_cube`), classical $C^2([0, 1])$ Dirichlet solutions
   (`IsNonlinConvReacSol`, `isNonlinConvReacSol_def`, `isNonlinConvReacSol_iff`), global comparison
   and uniqueness on $[0, 1]$ for all $\varepsilon > 0$ via the classical interior-extremum maximum
   principle and strict monotonicity of $u \mapsto u^3$ (`le_on_Icc_of_isNonlinConvReacSol`,
   `eqOn_of_isNonlinConvReacSol`), unconditional global classical existence via Schaefer's
   fixed-point theorem and Arzelà–Ascoli compactness on $C([0, 1], \mathbb{R})$
   (`exists_isNonlinConvReacSol`), the canonical solution selector `nonlinConvReacExactSol`
   (`nonlinConvReacExactSol_def`, `isNonlinConvReacSol_nonlinConvReacExactSol`,
   `eqOn_nonlinConvReacExactSol_of_isNonlinConvReacSol`, `abs_nonlinConvReacExactSol_le`), and
   instantiation on the constant-forcing benchmark $f \equiv 1$
   (`isNonlinConvReacSol_const_one`, `exists_mem_Ioo_nonlinConvReacExactSol_const_one_ne_zero`).
2. **Vanishing-diffusivity inflow limit problem**:
   classical $C^1([0, 1])$ solutions of $-u^0_x + (u^0)^3 = f(x)$ on $(0, 1)$ with $u^0(1) = 0$
   (`IsNonlinConvReacLimitSol`, `isNonlinConvReacLimitSol_def`, `isNonlinConvReacLimitSol_iff`),
   global uniqueness on $[0, 1]$ via backward energy monotonicity of $(u_1 - u_2)^2$
   (`eqOn_of_isNonlinConvReacLimitSol`), unconditional global existence via Schaefer's fixed-point
   theorem (`exists_isNonlinConvReacLimitSol`), the canonical limit selector
   `nonlinConvReacLimitSol` (`nonlinConvReacLimitSol_def`, `nonlinConvReacLimitSol_one`,
   `isNonlinConvReacLimitSol_nonlinConvReacLimitSol`,
   `eqOn_nonlinConvReacLimitSol_of_isNonlinConvReacLimitSol`, `abs_nonlinConvReacLimitSol_le`), and
   strict positivity of the outflow trace $u^0(0) > 0$ for $f \equiv 1$
   (`isNonlinConvReacLimitSol_const_one`, `nonlinConvReacLimitSol_const_one_zero_pos`).
3. **Linear outflow boundary-layer corrector**:
   $\varphi(x) = -u^0(0) e^{-x/\varepsilon}$ (`nonlinConvReacCorrector`,
   `nonlinConvReacCorrector_def`, `nonlinConvReacCorrector_apply`), smoothness
   (`contDiff_nonlinConvReacCorrector`), homogeneous linear convection-diffusion kernel property
   $-\varepsilon \varphi_{xx} - \varphi_x = 0$ (`convDiffOp_nonlinConvReacCorrector_eq_zero`),
   exact outflow trace `nonlinConvReacCorrector_zero`, exponentially small inflow tail bound
   `abs_nonlinConvReacCorrector_one_le`, $O(\varepsilon^{1/2})$ $L^2(0, 1)$ norm bound
   `l2NormUnit_nonlinConvReacCorrector_le`, and strict negativity at $x = 0$ on the $f \equiv 1$
   benchmark (`nonlinConvReacCorrector_const_one_zero_neg`).
4. **Semi-analytic enriched two-layer PINN, singular cancellation, and $\varepsilon$-uniform
   boundedness**:
   $\widetilde{u}(x;\theta) = (x - 1)(\hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\varepsilon})$
   (`enrichedNonlinConvReacPINN`, `enrichedNonlinConvReacPINN_def`,
   `enrichedNonlinConvReacPINN_apply`), agreement with `enrichedConvDiffPINN`
   (`enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN`), smoothness
   (`contDiff_enrichedNonlinConvReacPINN`), exact boundary traces `enrichedNonlinConvReacPINN_zero`
   and `enrichedNonlinConvReacPINN_one`, AD-free first and second derivatives
   (`deriv_enrichedNonlinConvReacPINN`, `iteratedDeriv_two_enrichedNonlinConvReacPINN`), exact
   singular-cancellation residual identity (`nonlinConvReacOp_enrichedNonlinConvReacPINN_sub`),
   interior collocation loss `enrichedNonlinConvReacLoss` (`enrichedNonlinConvReacLoss_def`,
   `enrichedNonlinConvReacLoss_nonneg`, `enrichedNonlinConvReacLoss_eq_zero_iff`,
   `dirichletBoundaryLoss_enrichedNonlinConvReacPINN_eq_zero`), and $\varepsilon$-uniform residual,
   $L^2(0, 1)$, and collocation-loss bounds for $\varepsilon \in (0, 1]$ and $x \in [0, 1]$
   (`exists_uniform_bound_nonlinConvReac_enriched_residual`,
   `exists_uniform_l2_bound_nonlinConvReac_enriched_residual`,
   `exists_uniform_bound_enrichedNonlinConvReacLoss`).

## Main declarations

- `Papers.arxiv_2208_09145.nonlinConvReacOp`,
  `Papers.arxiv_2208_09145.nonlinConvReacOp_eq_convDiffOp_add_cube`,
  `Papers.arxiv_2208_09145.IsNonlinConvReacSol`,
  `Papers.arxiv_2208_09145.le_on_Icc_of_isNonlinConvReacSol`,
  `Papers.arxiv_2208_09145.eqOn_of_isNonlinConvReacSol`,
  `Papers.arxiv_2208_09145.exists_isNonlinConvReacSol`,
  `Papers.arxiv_2208_09145.nonlinConvReacExactSol`,
  `Papers.arxiv_2208_09145.isNonlinConvReacSol_nonlinConvReacExactSol`,
  `Papers.arxiv_2208_09145.eqOn_nonlinConvReacExactSol_of_isNonlinConvReacSol`,
  `Papers.arxiv_2208_09145.abs_nonlinConvReacExactSol_le`,
  `Papers.arxiv_2208_09145.isNonlinConvReacSol_const_one`,
  `Papers.arxiv_2208_09145.exists_mem_Ioo_nonlinConvReacExactSol_const_one_ne_zero`.
- `Papers.arxiv_2208_09145.IsNonlinConvReacLimitSol`,
  `Papers.arxiv_2208_09145.eqOn_of_isNonlinConvReacLimitSol`,
  `Papers.arxiv_2208_09145.exists_isNonlinConvReacLimitSol`,
  `Papers.arxiv_2208_09145.nonlinConvReacLimitSol`,
  `Papers.arxiv_2208_09145.nonlinConvReacLimitSol_one`,
  `Papers.arxiv_2208_09145.isNonlinConvReacLimitSol_nonlinConvReacLimitSol`,
  `Papers.arxiv_2208_09145.eqOn_nonlinConvReacLimitSol_of_isNonlinConvReacLimitSol`,
  `Papers.arxiv_2208_09145.abs_nonlinConvReacLimitSol_le`,
  `Papers.arxiv_2208_09145.isNonlinConvReacLimitSol_const_one`,
  `Papers.arxiv_2208_09145.nonlinConvReacLimitSol_const_one_zero_pos`.
- `Papers.arxiv_2208_09145.nonlinConvReacCorrector`,
  `Papers.arxiv_2208_09145.contDiff_nonlinConvReacCorrector`,
  `Papers.arxiv_2208_09145.convDiffOp_nonlinConvReacCorrector_eq_zero`,
  `Papers.arxiv_2208_09145.nonlinConvReacCorrector_zero`,
  `Papers.arxiv_2208_09145.abs_nonlinConvReacCorrector_one_le`,
  `Papers.arxiv_2208_09145.l2NormUnit_nonlinConvReacCorrector_le`,
  `Papers.arxiv_2208_09145.nonlinConvReacCorrector_const_one_zero_neg`.
- `Papers.arxiv_2208_09145.enrichedNonlinConvReacPINN`,
  `Papers.arxiv_2208_09145.enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN`,
  `Papers.arxiv_2208_09145.contDiff_enrichedNonlinConvReacPINN`,
  `Papers.arxiv_2208_09145.enrichedNonlinConvReacPINN_zero`,
  `Papers.arxiv_2208_09145.enrichedNonlinConvReacPINN_one`,
  `Papers.arxiv_2208_09145.deriv_enrichedNonlinConvReacPINN`,
  `Papers.arxiv_2208_09145.iteratedDeriv_two_enrichedNonlinConvReacPINN`,
  `Papers.arxiv_2208_09145.nonlinConvReacOp_enrichedNonlinConvReacPINN_sub`,
  `Papers.arxiv_2208_09145.enrichedNonlinConvReacLoss`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_nonlinConvReac_enriched_residual`,
  `Papers.arxiv_2208_09145.exists_uniform_l2_bound_nonlinConvReac_enriched_residual`,
  `Papers.arxiv_2208_09145.exists_uniform_bound_enrichedNonlinConvReacLoss`.

## Source correspondence

From `ML_GHJ22.tex` (Section 3, Subsection 3.1, lines 1114–1296):

- Equation `(3.1)` and Figure 3.1:
  `nonlinConvReacOp`, `nonlinConvReacOp_eq_convDiffOp_add_cube`, `IsNonlinConvReacSol`,
  `le_on_Icc_of_isNonlinConvReacSol`, `eqOn_of_isNonlinConvReacSol`, `exists_isNonlinConvReacSol`,
  `nonlinConvReacExactSol`, `isNonlinConvReacSol_nonlinConvReacExactSol`,
  `eqOn_nonlinConvReacExactSol_of_isNonlinConvReacSol`, `abs_nonlinConvReacExactSol_le`,
  `isNonlinConvReacSol_const_one`, `exists_mem_Ioo_nonlinConvReacExactSol_const_one_ne_zero`.
- Equation `(3.2)`:
  `IsNonlinConvReacLimitSol`, `eqOn_of_isNonlinConvReacLimitSol`,
  `exists_isNonlinConvReacLimitSol`, `nonlinConvReacLimitSol`, `nonlinConvReacLimitSol_one`,
  `isNonlinConvReacLimitSol_nonlinConvReacLimitSol`,
  `eqOn_nonlinConvReacLimitSol_of_isNonlinConvReacLimitSol`, `abs_nonlinConvReacLimitSol_le`,
  `isNonlinConvReacLimitSol_const_one`, `nonlinConvReacLimitSol_const_one_zero_pos`.
- Equations `(3.3)`–`(3.4)`:
  `nonlinConvReacCorrector`, `contDiff_nonlinConvReacCorrector`,
  `convDiffOp_nonlinConvReacCorrector_eq_zero`, `nonlinConvReacCorrector_zero`,
  `abs_nonlinConvReacCorrector_one_le`, `l2NormUnit_nonlinConvReacCorrector_le`,
  `nonlinConvReacCorrector_const_one_zero_neg`.
- Equations `(3.5)`–`(3.7)`:
  `enrichedNonlinConvReacPINN`, `enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN`,
  `contDiff_enrichedNonlinConvReacPINN`, `enrichedNonlinConvReacPINN_zero`,
  `enrichedNonlinConvReacPINN_one`, `deriv_enrichedNonlinConvReacPINN`,
  `iteratedDeriv_two_enrichedNonlinConvReacPINN`,
  `nonlinConvReacOp_enrichedNonlinConvReacPINN_sub`, `enrichedNonlinConvReacLoss`,
  `enrichedNonlinConvReacLoss_nonneg`, `enrichedNonlinConvReacLoss_eq_zero_iff`,
  `dirichletBoundaryLoss_enrichedNonlinConvReacPINN_eq_zero`,
  `exists_uniform_bound_nonlinConvReac_enriched_residual`,
  `exists_uniform_l2_bound_nonlinConvReac_enriched_residual`,
  `exists_uniform_bound_enrichedNonlinConvReacLoss`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_09145

open scoped BigOperators ContDiff Topology

/-! ### Private Calculus, Integral, and Compactness Helpers on $[0, 1]$ -/

private def clampUnitNCR (x : ℝ) : Set.Icc (0 : ℝ) 1 :=
  ⟨max 0 (min x 1), le_max_left 0 (min x 1), max_le zero_le_one (min_le_right x 1)⟩

private lemma continuous_clampUnitNCR : Continuous clampUnitNCR :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma clampUnitNCR_coe_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    (clampUnitNCR x : ℝ) = x := by
  simp [clampUnitNCR, min_eq_left hx.2, max_eq_right hx.1]

private lemma clampUnitNCR_eq_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnitNCR x = ⟨x, hx⟩ :=
  Subtype.ext (clampUnitNCR_coe_of_mem hx)

private lemma continuous_comp_clampUnitNCR {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) :
    Continuous (fun s : ℝ ↦ g (clampUnitNCR s)) :=
  (hg.comp_continuous continuous_subtype_val fun t ↦ t.2).comp continuous_clampUnitNCR

private lemma hasDerivAt_intervalIntegral_of_continuous_ncr {g : ℝ → ℝ} (hg : Continuous g)
    (a x : ℝ) : HasDerivAt (fun y ↦ ∫ s in a..y, g s) (g x) x :=
  (intervalIntegral.integral_hasStrictDerivAt_right (hg.intervalIntegrable a x)
    (hg.stronglyMeasurableAtFilter MeasureTheory.volume (nhds x)) hg.continuousAt).hasDerivAt

private lemma integral_sub_of_continuous_ncr {g₁ g₂ : ℝ → ℝ} (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) (a b : ℝ) :
    (∫ s in a..b, g₁ s) - (∫ s in a..b, g₂ s) = ∫ s in a..b, (g₁ s - g₂ s) :=
  (intervalIntegral.integral_sub (hg₁.intervalIntegrable a b) (hg₂.intervalIntegrable a b)).symm

private lemma abs_integral_le_mul_of_le_ncr {g : ℝ → ℝ} (hg : Continuous g) {a b C : ℝ}
    (hab : a ≤ b) (hb_pt : ∀ s ∈ Set.Icc a b, |g s| ≤ C) :
    |∫ s in a..b, g s| ≤ (b - a) * C := by
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  refine (intervalIntegral.integral_mono_on hab (hg.abs.intervalIntegrable a b)
    (continuous_const.intervalIntegrable a b) hb_pt).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]

private lemma mul_le_integral_of_le_ncr {g : ℝ → ℝ} (hg : Continuous g) {a b c : ℝ}
    (hab : a ≤ b) (hb_pt : ∀ s ∈ Set.Icc a b, c ≤ g s) :
    (b - a) * c ≤ ∫ s in a..b, g s := by
  have hm := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hab
    (continuous_const.intervalIntegrable a b) (hg.intervalIntegrable a b) hb_pt
  rwa [intervalIntegral.integral_const, smul_eq_mul] at hm

private lemma contDiffOn_two_Icc_of_hasDerivWithinAt_ncr {u u' u'' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc 0 1) x)
    (hu' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Set.Icc 0 1) x)
    (hu'' : ContinuousOn u'' (Set.Icc 0 1)) :
    ContDiffOn ℝ 2 u (Set.Icc 0 1) := by
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  have hcd1 : ContDiffOn ℝ 1 u' (Set.Icc 0 1) :=
    (contDiffOn_one_iff_derivWithin hud).mpr
      ⟨fun _ hx ↦ (hu' _ hx).differentiableWithinAt,
       hu''.congr fun _ hx ↦ (hu' _ hx).derivWithin (hud _ hx)⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun _ hx ↦ (hu _ hx).differentiableWithinAt, fun htop ↦ by simp at htop,
    hcd1.congr fun _ hx ↦ (hu _ hx).derivWithin (hud _ hx)⟩

private lemma deriv_and_iteratedDeriv_two_Ioo_of_hasDerivWithinAt_ncr {u u' u'' : ℝ → ℝ}
    (hu : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u (u' x) (Set.Icc 0 1) x)
    (hu' : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Set.Icc 0 1) x)
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv u x = u' x ∧ iteratedDeriv 2 u x = u'' x := by
  have h1 : ∀ y ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt u (u' y) y := fun y hy ↦
    (hu y (Set.Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  have hev : deriv u =ᶠ[nhds x] u' :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (h1 y hy).deriv
  refine ⟨(h1 x hx).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
  exact ((hu' x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv

private lemma contDiffOn_two_hasDerivAt_Ioo_ncr {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt u (deriv u x) x :=
  ((hu.differentiableOn (by decide)).differentiableAt (Icc_mem_nhds hx.1 hx.2)).hasDerivAt

private lemma contDiffOn_two_deriv_hasDerivAt_Ioo_ncr {u : ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 u (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv u) (iteratedDeriv 2 u x) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact ((((hu.mono Set.Ioo_subset_Icc_self).deriv_of_isOpen (m := 1) isOpen_Ioo
    (by norm_num)).differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioo.mem_nhds hx)).hasDerivAt

private lemma sq_integral_abs_le_integral_sq_ncr {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ s in (0 : ℝ)..1, |g s|) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (g s) ^ 2 := by
  let A : ℝ := ∫ s in (0 : ℝ)..1, |g s|
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (|g s| - A) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
  have hi1 : IntervalIntegrable (fun s ↦ (g s) ^ 2 - 2 * A * |g s|) MeasureTheory.volume 0 1 :=
    ((hg.pow 2).sub (continuous_const.mul hg.abs)).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun _ : ℝ ↦ A ^ 2) MeasureTheory.volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  have hi3 : IntervalIntegrable (fun s ↦ (g s) ^ 2) MeasureTheory.volume 0 1 :=
    (hg.pow 2).intervalIntegrable 0 1
  have hi4 : IntervalIntegrable (fun s ↦ 2 * A * |g s|) MeasureTheory.volume 0 1 :=
    (continuous_const.mul hg.abs).intervalIntegrable 0 1
  have hfun : (fun s : ℝ ↦ (|g s| - A) ^ 2) = fun s ↦ ((g s) ^ 2 - 2 * A * |g s|) + A ^ 2 := by
    ext s; have hs : |g s| ^ 2 = (g s) ^ 2 := sq_abs (g s); ring_nf; linarith
  rw [hfun, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_sub hi3 hi4,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, one_smul] at hnonneg
  dsimp [A] at hnonneg; nlinarith

private lemma hasDerivAt_exp_neg_div_ncr (ε x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-y / ε)) (-(1 / ε) * Real.exp (-x / ε)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ -y / ε) (-(1 / ε)) x := by
    convert ((hasDerivAt_id' x).neg).div_const ε using 1; ring
  convert hlin.exp using 1; ring

private lemma cube_sub_pos_of_sub_pos {a b : ℝ} (h : 0 < a - b) : 0 < a ^ 3 - b ^ 3 := by
  have hfac : a ^ 3 - b ^ 3 = (a - b) * ((a + b / 2) ^ 2 + (3 / 4) * b ^ 2) := by ring
  have hq : 0 < (a + b / 2) ^ 2 + (3 / 4) * b ^ 2 := by
    by_contra hle; push Not at hle
    have hb : b = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
    have ha : a = 0 := by rw [hb] at hle; nlinarith [sq_nonneg a]
    linarith
  rw [hfac]
  exact mul_pos h hq

private lemma abs_cube_sub_le_ncr {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |a ^ 3 - b ^ 3| ≤ 3 * M ^ 2 * |a - b| := by
  have hid : a ^ 3 - b ^ 3 = (a ^ 2 + a * b + b ^ 2) * (a - b) := by ring
  have ha2 : a ^ 2 ≤ M ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb2 : b ^ 2 ≤ M ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hab : |a * b| ≤ M ^ 2 := by rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) hM
  have hq : |a ^ 2 + a * b + b ^ 2| ≤ 3 * M ^ 2 := by
    have h1 := abs_add_le (a ^ 2 + a * b) (b ^ 2)
    have h2 := abs_add_le (a ^ 2) (a * b)
    rw [abs_of_nonneg (sq_nonneg b)] at h1
    rw [abs_of_nonneg (sq_nonneg a)] at h2
    linarith
  rw [hid, abs_mul]
  exact mul_le_mul hq le_rfl (abs_nonneg _) (by positivity)

private lemma isCompact_closure_range_of_deriv_bound_ncr {ι : Type*}
    {T : ι → C(Set.Icc (0 : ℝ) 1, ℝ)} {F F' : ι → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hTF : ∀ i (t : Set.Icc (0 : ℝ) 1), T i t = F i t.1)
    (hd : ∀ i s, HasDerivAt (F i) (F' i s) s)
    (hb : ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) 1, |F' i s| ≤ L)
    (t₀ : Set.Icc (0 : ℝ) 1) (h0 : ∀ i, F i t₀.1 = 0) :
    IsCompact (closure (Set.range T)) := by
  let Kl : NNReal := ⟨L, hL⟩
  have hLip : ∀ i : ι, LipschitzWith Kl (T i) := fun i ↦
    LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, hTF i t₁, hTF i t₂]
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := F i) (f' := F' i) (C := L)
        (fun s _ ↦ (hd i s).hasDerivWithinAt)
        (fun s hs ↦ by rw [Real.norm_eq_abs]; exact hb i s hs)
        (convex_Icc 0 1) t₂.2 t₁.2
      rwa [Real.norm_eq_abs] at hmv
  have hpt : ∀ i : ι, ∀ t : Set.Icc (0 : ℝ) 1, |T i t| ≤ L := fun i t ↦ by
    have hd_le := (hLip i).dist_le_mul t t₀
    have ht₀_zero : T i t₀ = 0 := by rw [hTF i t₀, h0 i]
    have hdist_t : dist t t₀ ≤ 1 := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_le]
      exact ⟨by linarith [t.2.1, t₀.2.2], by linarith [t.2.2, t₀.2.1]⟩
    rw [Real.dist_eq, ht₀_zero, sub_zero] at hd_le
    exact hd_le.trans (mul_le_of_le_one_right hL hdist_t)
  exact ArzelaAscoli.isCompact_closure_range_of_equicontinuous
    (LipschitzWith.uniformEquicontinuous (fun i : ι ↦ ⇑(T i)) Kl hLip).equicontinuous
    fun t ↦ ⟨Metric.closedBall 0 L, isCompact_closedBall 0 L, fun i ↦
      mem_closedBall_zero_iff.mpr (by rw [Real.norm_eq_abs]; exact hpt i t)⟩

/-! ### 1. Singularly Perturbed Semilinear Convection-Diffusion-Reaction BVP -/

/-- Singularly perturbed 1D semilinear convection-diffusion-reaction differential operator
$N_\varepsilon u(x) = -\varepsilon u_{xx}(x) - u_x(x) + u(x)^3$. -/
noncomputable def nonlinConvReacOp (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -ε * iteratedDeriv 2 u x - deriv u x + (u x) ^ 3

/-- Definitional unfolding of `nonlinConvReacOp`. -/
lemma nonlinConvReacOp_def (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlinConvReacOp ε u x = -ε * iteratedDeriv 2 u x - deriv u x + (u x) ^ 3 := rfl

/-- Pointwise evaluation of `nonlinConvReacOp`. -/
@[simp, grind =]
lemma nonlinConvReacOp_apply (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlinConvReacOp ε u x = -ε * iteratedDeriv 2 u x - deriv u x + (u x) ^ 3 := rfl

/-- Decomposition of `nonlinConvReacOp ε` into the linear convection-diffusion operator
`convDiffOp ε` plus the cubic reaction term $u(x)^3$. -/
theorem nonlinConvReacOp_eq_convDiffOp_add_cube (ε : ℝ) (u : ℝ → ℝ) (x : ℝ) :
    nonlinConvReacOp ε u x = convDiffOp ε u x + (u x) ^ 3 := by
  rw [nonlinConvReacOp_apply, convDiffOp_apply]

/-- Classical $C^2([0, 1])$ solution predicate for the singularly perturbed semilinear
convection-diffusion-reaction Dirichlet problem
$-\varepsilon u_{xx} - u_x + u^3 = f(x)$ on $(0, 1)$ with $u(0) = u(1) = 0$. -/
def IsNonlinConvReacSol (ε : ℝ) (f u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, nonlinConvReacOp ε u x = f x) ∧
    u 0 = 0 ∧ u 1 = 0

/-- Definitional unfolding of `IsNonlinConvReacSol`. -/
lemma isNonlinConvReacSol_def (ε : ℝ) (f u : ℝ → ℝ) :
    IsNonlinConvReacSol ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, nonlinConvReacOp ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- Logical characterization of `IsNonlinConvReacSol`. -/
@[simp, grind =]
lemma isNonlinConvReacSol_iff (ε : ℝ) (f u : ℝ → ℝ) :
    IsNonlinConvReacSol ε f u ↔
      ContDiffOn ℝ 2 u (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, nonlinConvReacOp ε u x = f x) ∧
        u 0 = 0 ∧ u 1 = 0 := Iff.rfl

/-- **Comparison Principle for the Semilinear Convection-Diffusion-Reaction BVP**: for
$\varepsilon > 0$, if $u_1, u_2$ solve `IsNonlinConvReacSol ε f₁ u₁` and
`IsNonlinConvReacSol ε f₂ u₂` with $f_1 \le f_2$ on $(0, 1)$, then $u_1 \le u_2$ on $[0, 1]$. -/
theorem le_on_Icc_of_isNonlinConvReacSol {ε : ℝ} (hε : 0 < ε) {f₁ f₂ u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsNonlinConvReacSol ε f₁ u₁) (hu₂ : IsNonlinConvReacSol ε f₂ u₂)
    (hf : ∀ x ∈ Set.Ioo (0 : ℝ) 1, f₁ x ≤ f₂ x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ x ≤ u₂ x := by
  rcases hu₁ with ⟨hcd₁, hode₁, h0₁, h1₁⟩
  rcases hu₂ with ⟨hcd₂, hode₂, h0₂, h1₂⟩
  intro x hx
  by_contra hgt; push Not at hgt
  let z : ℝ → ℝ := fun y ↦ u₁ y - u₂ y
  have hz_cont : ContinuousOn z (Set.Icc 0 1) := hcd₁.continuousOn.sub hcd₂.continuousOn
  obtain ⟨x₀, hx₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hz_cont
  have hz_pos : 0 < z x₀ := lt_of_lt_of_le (sub_pos.mpr hgt) (hmax hx)
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by
       dsimp [z] at hz_pos; rw [← h, h0₁, h0₂, sub_self] at hz_pos; exact lt_irrefl 0 hz_pos,
     lt_of_le_of_ne hx₀.2 fun h ↦ by
       dsimp [z] at hz_pos; rw [h, h1₁, h1₂, sub_self] at hz_pos; exact lt_irrefl 0 hz_pos⟩
  have hloc : IsLocalMax z x₀ := hmax.isLocalMax (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)
  have hev : ∀ᶠ y in nhds x₀, HasDerivAt z (deriv u₁ y - deriv u₂ y) y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₀_Ioo] with y hy
    exact (contDiffOn_two_hasDerivAt_Ioo_ncr hcd₁ hy).sub
      (contDiffOn_two_hasDerivAt_Ioo_ncr hcd₂ hy)
  have hd2_at : HasDerivAt (fun y ↦ deriv u₁ y - deriv u₂ y)
      (iteratedDeriv 2 u₁ x₀ - iteratedDeriv 2 u₂ x₀) x₀ :=
    (contDiffOn_two_deriv_hasDerivAt_Ioo_ncr hcd₁ hx₀_Ioo).sub
      (contDiffOn_two_deriv_hasDerivAt_Ioo_ncr hcd₂ hx₀_Ioo)
  obtain ⟨hd1_zero, hd2_nonpos⟩ := ODE.deriv_eq_zero_and_deriv2_nonpos_of_isLocalMax hloc hev hd2_at
  have hcube_pos : 0 < (u₁ x₀) ^ 3 - (u₂ x₀) ^ 3 := cube_sub_pos_of_sub_pos hz_pos
  have eq₁ := hode₁ x₀ hx₀_Ioo
  have eq₂ := hode₂ x₀ hx₀_Ioo
  rw [nonlinConvReacOp_apply] at eq₁ eq₂
  have hle := hf x₀ hx₀_Ioo
  nlinarith

/-- **Global Uniqueness for the Semilinear Convection-Diffusion-Reaction BVP**: for every
$\varepsilon > 0$ and $f : \mathbb{R} \to \mathbb{R}$, any two classical solutions $u_1, u_2$ of
`IsNonlinConvReacSol ε f` agree identically on $[0, 1]$. -/
theorem eqOn_of_isNonlinConvReacSol {ε : ℝ} (hε : 0 < ε) {f u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsNonlinConvReacSol ε f u₁) (hu₂ : IsNonlinConvReacSol ε f u₂) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ x = u₂ x := fun x hx ↦
  le_antisymm
    (le_on_Icc_of_isNonlinConvReacSol hε hu₁ hu₂ (fun _ _ ↦ le_rfl) x hx)
    (le_on_Icc_of_isNonlinConvReacSol hε hu₂ hu₁ (fun _ _ ↦ le_rfl) x hx)

/-- **Global Classical Existence for the Semilinear Convection-Diffusion-Reaction BVP**: for every
$\varepsilon > 0$ and $f$ continuous on $[0, 1]$, there exists a classical solution $u$ of
`IsNonlinConvReacSol ε f u` satisfying the uniform $L^1$-data bound
$|u(x)| \le \frac{1}{\varepsilon}\int_0^1 |f(s)|\,ds$ for all $x \in [0, 1]$. -/
theorem exists_isNonlinConvReacSol {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u : ℝ → ℝ, IsNonlinConvReacSol ε f u ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ≤ (∫ s in (0 : ℝ)..1, |f s|) / ε := by
  let fExt : ℝ → ℝ := fun s ↦ f (clampUnitNCR s)
  have hfExt : Continuous fExt := continuous_comp_clampUnitNCR hf
  let If : ℝ := ∫ s in (0 : ℝ)..1, |f s|
  have hIf_eq : If = ∫ s in (0 : ℝ)..1, |fExt s| :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hs; simp [fExt, clampUnitNCR_coe_of_mem hs]
  have hIf_nn : 0 ≤ If := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  let R : ℝ := If / ε
  have hR_nn : 0 ≤ R := div_nonneg hIf_nn hε.le
  let J : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
    fun v s ↦ ∫ τ in (0 : ℝ)..s, ((v (clampUnitNCR τ)) ^ 3 - fExt τ)
  have hJ_ig_cont : ∀ v : C(Set.Icc (0 : ℝ) 1, ℝ),
      Continuous (fun τ ↦ (v (clampUnitNCR τ)) ^ 3 - fExt τ) := fun v ↦
    ((v.continuous.comp continuous_clampUnitNCR).pow 3).sub hfExt
  have hJ_deriv : ∀ v s, HasDerivAt (J v) ((v (clampUnitNCR s)) ^ 3 - fExt s) s := fun v s ↦
    hasDerivAt_intervalIntegral_of_continuous_ncr (hJ_ig_cont v) 0 s
  have hJ_cont : ∀ v, Continuous (J v) := fun v ↦
    continuous_iff_continuousAt.mpr fun s ↦ (hJ_deriv v s).continuousAt
  let q : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun v s ↦ -v (clampUnitNCR s) + J v s
  have hq_cont : ∀ v, Continuous (q v) := fun v ↦
    (v.continuous.comp continuous_clampUnitNCR).neg.add (hJ_cont v)
  let mBar : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ := fun v ↦ ∫ τ in (0 : ℝ)..1, q v τ
  let W : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
    fun v x ↦ (1 / ε) * ∫ s in (0 : ℝ)..x, (q v s - mBar v)
  have hqm_cont : ∀ v : C(Set.Icc (0 : ℝ) 1, ℝ), Continuous (fun s ↦ q v s - mBar v) := fun v ↦
    (hq_cont v).sub continuous_const
  have hW_deriv : ∀ v x, HasDerivAt (W v) ((1 / ε) * (q v x - mBar v)) x := fun v x ↦
    (hasDerivAt_intervalIntegral_of_continuous_ncr (hqm_cont v) 0 x).const_mul _
  have hW_cont : ∀ v, Continuous (W v) := fun v ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hW_deriv v x).continuousAt
  have hW0 : ∀ v, W v 0 = 0 := fun v ↦ by simp [W]
  have hW1 : ∀ v, W v 1 = 0 := fun v ↦ by
    dsimp [W]
    rw [← integral_sub_of_continuous_ncr (hq_cont v) continuous_const 0 1,
      intervalIntegral.integral_const]
    simp [mBar]
  let V : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun v ↦ ⟨fun t ↦ W v t.1, (hW_cont v).comp continuous_subtype_val⟩
  have hS : SchaeferBounded V R := by
    rw [schaeferBounded_iff]
    intro v θ hθ0 hθ1 hv
    let w : ℝ → ℝ := fun x ↦ θ * W v x
    let dw : ℝ → ℝ := fun x ↦ (θ / ε) * (q v x - mBar v)
    have hw_deriv : ∀ x : ℝ, HasDerivAt w (dw x) x := fun x ↦ by
      convert (hW_deriv v x).const_mul θ using 1; dsimp [dw]; ring
    have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun x ↦ (hw_deriv x).continuousAt
    have hdw_cont : Continuous dw := continuous_const.mul (hqm_cont v)
    have hw0 : w 0 = 0 := by simp [w, hW0]
    have hw1 : w 1 = 0 := by simp [w, hW1]
    have hv_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), v ⟨s, hs⟩ = w s := fun s hs ↦
      congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨s, hs⟩) hv
    let JSm : ℝ → ℝ := fun s ↦ ∫ τ in (0 : ℝ)..s, ((w τ) ^ 3 - fExt τ)
    have hJSm_deriv : ∀ x : ℝ, HasDerivAt JSm ((w x) ^ 3 - fExt x) x := fun x ↦
      hasDerivAt_intervalIntegral_of_continuous_ncr ((hw_cont.pow 3).sub hfExt) 0 x
    have hJSm_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, JSm s = J v s := fun s hs ↦
      intervalIntegral.integral_congr fun τ hτ ↦ by
        rw [Set.uIcc_of_le hs.1] at hτ
        have hτ_Icc : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hs.2⟩
        rw [clampUnitNCR_eq_of_mem hτ_Icc, hv_eq τ hτ_Icc]
    let dwSm : ℝ → ℝ := fun x ↦ (θ / ε) * (-w x + JSm x - mBar v)
    have hdwSm_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, dwSm s = dw s := fun s hs ↦ by
      dsimp [dwSm, dw, q]
      rw [clampUnitNCR_eq_of_mem hs, hv_eq s hs, hJSm_eq s hs]
    have hdwSm_deriv : ∀ x : ℝ,
        HasDerivAt dwSm ((θ / ε) * (-dw x + (w x) ^ 3 - fExt x)) x := fun x ↦ by
      convert ((((hw_deriv x).neg.add (hJSm_deriv x)).sub_const (mBar v)).const_mul (θ / ε)) using 1
      ring
    let H : ℝ → ℝ := fun x ↦ -ε * dwSm x * w x - (θ / 2) * (w x) ^ 2
    have hH_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt H (-ε * (dw x) ^ 2 - θ * (w x) ^ 4 + θ * fExt x * w x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx
      have h1 := ((hdwSm_deriv x).const_mul (-ε)).mul (hw_deriv x)
      have hp2 : HasDerivAt (fun y ↦ (θ / 2) * (w y) ^ 2) (θ * w x * dw x) x := by
        convert ((hw_deriv x).pow 2).const_mul (θ / 2) using 1; ring
      convert h1.sub hp2 using 1
      rw [hdwSm_eq x hx]; field_simp [hε.ne']; ring
    have hi_dw2 : IntervalIntegrable (fun s ↦ -ε * (dw s) ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hdw_cont.pow 2)).intervalIntegrable 0 1
    have hi_w4 : IntervalIntegrable (fun s ↦ θ * (w s) ^ 4) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hw_cont.pow 4)).intervalIntegrable 0 1
    have hi_fw : IntervalIntegrable (fun s ↦ θ * fExt s * w s) MeasureTheory.volume 0 1 :=
      ((continuous_const.mul hfExt).mul hw_cont).intervalIntegrable 0 1
    have hH_int :
        (∫ s in (0 : ℝ)..1, (-ε * (dw s) ^ 2 - θ * (w s) ^ 4 + θ * fExt s * w s)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv ((hi_dw2.sub hi_w4).add hi_fw)]
      simp [H, hw0, hw1]
    have hw4_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, θ * (w s) ^ 4 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ mul_nonneg hθ0 (by positivity)
    have henergy : ε * (∫ s in (0 : ℝ)..1, (dw s) ^ 2) ≤
        ∫ s in (0 : ℝ)..1, θ * fExt s * w s := by
      have hsplit1 := intervalIntegral.integral_add (hi_dw2.sub hi_w4) hi_fw
      have hsplit2 := intervalIntegral.integral_sub hi_dw2 hi_w4
      have hcm := intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) (-ε)
        (fun s ↦ (dw s) ^ 2) (a := 0) (b := 1)
      linarith
    have hrhs_le : (∫ s in (0 : ℝ)..1, θ * fExt s * w s) ≤ If * ‖v‖ := by
      rw [hIf_eq, ← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on zero_le_one hi_fw
        ((hfExt.abs.mul continuous_const).intervalIntegrable 0 1) fun s hs ↦ ?_
      have hws : |w s| ≤ ‖v‖ := by
        rw [← hv_eq s hs, ← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm v ⟨s, hs⟩
      have hprod : θ * fExt s * w s ≤ |fExt s| * |w s| := by
        calc
          θ * fExt s * w s ≤ |θ * fExt s * w s| := le_abs_self _
          _ = θ * (|fExt s| * |w s|) := by rw [abs_mul, abs_mul, abs_of_nonneg hθ0, mul_assoc]
          _ ≤ 1 * (|fExt s| * |w s|) :=
            mul_le_mul_of_nonneg_right hθ1 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          _ = |fExt s| * |w s| := one_mul _
      exact hprod.trans (mul_le_mul_of_nonneg_left hws (abs_nonneg _))
    let A : ℝ := ∫ s in (0 : ℝ)..1, |dw s|
    have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
    have hv_le_A : ‖v‖ ≤ A := by
      refine (ContinuousMap.norm_le v hA_nn).mpr fun t ↦ ?_
      rw [Real.norm_eq_abs, hv_eq t.1 t.2]
      have hftc : w t.1 = ∫ s in (0 : ℝ)..t.1, dw s := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hw_deriv s) (hdw_cont.intervalIntegrable 0 t.1)
        linarith [hw0]
      rw [hftc]
      have h1 : |∫ s in (0 : ℝ)..t.1, dw s| ≤ ∫ s in (0 : ℝ)..t.1, |dw s| :=
        intervalIntegral.abs_integral_le_integral_abs t.2.1
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hdw_cont.abs.intervalIntegrable 0 t.1) (hdw_cont.abs.intervalIntegrable t.1 1)
      have hrem : 0 ≤ ∫ s in t.1..1, |dw s| :=
        intervalIntegral.integral_nonneg t.2.2 fun _ _ ↦ abs_nonneg _
      dsimp [A]; linarith
    have hv_sq : ‖v‖ ^ 2 ≤ ∫ s in (0 : ℝ)..1, (dw s) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg v) hv_le_A 2).trans
        (sq_integral_abs_le_integral_sq_ncr hdw_cont)
    have hsq_bound : ε * ‖v‖ ^ 2 ≤ If * ‖v‖ := by
      linarith [mul_le_mul_of_nonneg_left hv_sq hε.le]
    have hdiv : ‖v‖ ^ 2 ≤ R * ‖v‖ := by
      dsimp [R]; rw [div_mul_eq_mul_div, le_div_iff₀ hε]; linarith
    by_contra hlt; push Not at hlt; nlinarith [norm_nonneg v]
  have hV_cont : Continuous V := by
    rw [Metric.continuous_iff]
    intro v₀ δ hδ
    let K₀ : ℝ := 1 + 3 * (‖v₀‖ + 1) ^ 2
    let C₀ : ℝ := (2 * K₀) / ε + 1
    have hC₀_pos : 0 < C₀ := by positivity
    refine ⟨min 1 (δ / C₀), lt_min zero_lt_one (div_pos hδ hC₀_pos), fun v hv ↦ ?_⟩
    have hv1 : dist v v₀ < 1 := lt_of_lt_of_le hv (min_le_left _ _)
    have hv2 : dist v v₀ < δ / C₀ := lt_of_lt_of_le hv (min_le_right _ _)
    have hv_norm : ‖v‖ ≤ ‖v₀‖ + 1 := by
      have hd : ‖v - v₀‖ < 1 := by rwa [← dist_eq_norm]
      have htri := norm_add_le (v - v₀) v₀; rw [sub_add_cancel] at htri; linarith
    have hcube_diff : ∀ τ : ℝ,
        |(v (clampUnitNCR τ)) ^ 3 - (v₀ (clampUnitNCR τ)) ^ 3| ≤
          3 * (‖v₀‖ + 1) ^ 2 * dist v v₀ := fun τ ↦ by
      have ha : |v (clampUnitNCR τ)| ≤ ‖v₀‖ + 1 := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousMap.norm_coe_le_norm v (clampUnitNCR τ)).trans hv_norm
      have hb : |v₀ (clampUnitNCR τ)| ≤ ‖v₀‖ + 1 := by
        rw [← Real.norm_eq_abs]
        exact (ContinuousMap.norm_coe_le_norm v₀ (clampUnitNCR τ)).trans (by linarith)
      have hab : |v (clampUnitNCR τ) - v₀ (clampUnitNCR τ)| ≤ dist v v₀ := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (v - v₀) (clampUnitNCR τ)
      exact (abs_cube_sub_le_ncr (by positivity) ha hb).trans
        (mul_le_mul_of_nonneg_left hab (by positivity))
    have hq_diff : ∀ s ∈ Set.Icc (0 : ℝ) 1, |q v s - q v₀ s| ≤ K₀ * dist v v₀ := fun s hs ↦ by
      have hpt : |v (clampUnitNCR s) - v₀ (clampUnitNCR s)| ≤ dist v v₀ := by
        rw [dist_eq_norm, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (v - v₀) (clampUnitNCR s)
      have hJ_diff : |J v s - J v₀ s| ≤ 3 * (‖v₀‖ + 1) ^ 2 * dist v v₀ := by
        dsimp [J]
        rw [integral_sub_of_continuous_ncr (hJ_ig_cont v) (hJ_ig_cont v₀) 0 s]
        refine (abs_integral_le_mul_of_le_ncr (C := 3 * (‖v₀‖ + 1) ^ 2 * dist v v₀)
          ((hJ_ig_cont v).sub (hJ_ig_cont v₀)) hs.1 fun τ _ ↦ ?_).trans ?_
        · change |((v (clampUnitNCR τ)) ^ 3 - fExt τ) -
              ((v₀ (clampUnitNCR τ)) ^ 3 - fExt τ)| ≤ 3 * (‖v₀‖ + 1) ^ 2 * dist v v₀
          have heq : ((v (clampUnitNCR τ)) ^ 3 - fExt τ) -
              ((v₀ (clampUnitNCR τ)) ^ 3 - fExt τ) =
              (v (clampUnitNCR τ)) ^ 3 - (v₀ (clampUnitNCR τ)) ^ 3 := by ring
          rw [heq]; exact hcube_diff τ
        · rw [sub_zero]; exact mul_le_of_le_one_left (by positivity) hs.2
      have hid : q v s - q v₀ s =
          -(v (clampUnitNCR s) - v₀ (clampUnitNCR s)) + (J v s - J v₀ s) := by dsimp [q]; ring
      rw [hid]
      have htri := abs_add_le (-(v (clampUnitNCR s) - v₀ (clampUnitNCR s))) (J v s - J v₀ s)
      rw [abs_neg] at htri
      dsimp [K₀]; linarith
    have hm_diff : |mBar v - mBar v₀| ≤ K₀ * dist v v₀ := by
      dsimp [mBar]
      rw [integral_sub_of_continuous_ncr (hq_cont v) (hq_cont v₀) 0 1]
      exact (abs_integral_le_mul_of_le_ncr ((hq_cont v).sub (hq_cont v₀)) zero_le_one
        hq_diff).trans (by simp)
    rw [dist_eq_norm]
    have hV_le : ‖V v - V v₀‖ ≤ ((2 * K₀) / ε) * dist v v₀ := by
      refine (ContinuousMap.norm_le (V v - V v₀) (by positivity)).mpr fun t ↦ ?_
      change |W v t.1 - W v₀ t.1| ≤ ((2 * K₀) / ε) * dist v v₀
      have hsub_W : W v t.1 - W v₀ t.1 =
          (1 / ε) * ∫ s in (0 : ℝ)..t.1, ((q v s - mBar v) - (q v₀ s - mBar v₀)) := by
        dsimp [W]
        rw [← mul_sub, integral_sub_of_continuous_ncr (hqm_cont v) (hqm_cont v₀) 0 t.1]
      rw [hsub_W, abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      have hint_le : |∫ s in (0 : ℝ)..t.1, ((q v s - mBar v) - (q v₀ s - mBar v₀))| ≤
          2 * K₀ * dist v v₀ := by
        refine (abs_integral_le_mul_of_le_ncr (C := 2 * K₀ * dist v v₀)
          ((hqm_cont v).sub (hqm_cont v₀)) t.2.1 fun s hs ↦ ?_).trans ?_
        · change |(q v s - mBar v) - (q v₀ s - mBar v₀)| ≤ 2 * K₀ * dist v v₀
          have heq : (q v s - mBar v) - (q v₀ s - mBar v₀) =
              (q v s - q v₀ s) - (mBar v - mBar v₀) := by ring
          rw [heq]
          linarith [abs_sub (q v s - q v₀ s) (mBar v - mBar v₀),
            hq_diff s ⟨hs.1, hs.2.trans t.2.2⟩]
        · rw [sub_zero]; exact mul_le_of_le_one_left (by positivity) t.2.2
      exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by ring)
    exact (hV_le.trans (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) dist_nonneg)).trans_lt
      ((lt_div_iff₀' hC₀_pos).mp hv2)
  let B : Set C(Set.Icc (0 : ℝ) 1, ℝ) := Metric.closedBall 0 (R + 1)
  let Mq : ℝ := (R + 1) + (R + 1) ^ 3 + If
  let LV : ℝ := (2 * Mq) / ε
  have hLV_nn : 0 ≤ LV := by positivity
  have hq_B : ∀ v ∈ B, ∀ s ∈ Set.Icc (0 : ℝ) 1, |q v s| ≤ Mq := fun v hv s hs ↦ by
    have hv_le : ‖v‖ ≤ R + 1 := mem_closedBall_zero_iff.mp hv
    have hpt : ∀ τ : ℝ, |v (clampUnitNCR τ)| ≤ R + 1 := fun τ ↦ by
      rw [← Real.norm_eq_abs]
      exact (ContinuousMap.norm_coe_le_norm v (clampUnitNCR τ)).trans hv_le
    have hJ_le : |J v s| ≤ (R + 1) ^ 3 + If := by
      dsimp [J]
      have hig : Continuous (fun τ ↦ (R + 1) ^ 3 + |fExt τ|) :=
        continuous_const.add hfExt.abs
      have h1 : |∫ τ in (0 : ℝ)..s, ((v (clampUnitNCR τ)) ^ 3 - fExt τ)| ≤
          ∫ τ in (0 : ℝ)..s, ((R + 1) ^ 3 + |fExt τ|) :=
        (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
          (intervalIntegral.integral_mono_on hs.1
            ((hJ_ig_cont v).abs.intervalIntegrable 0 s) (hig.intervalIntegrable 0 s) fun τ _ ↦ by
              have hc : |(v (clampUnitNCR τ)) ^ 3| ≤ (R + 1) ^ 3 := by
                rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hpt τ) 3
              linarith [abs_sub ((v (clampUnitNCR τ)) ^ 3) (fExt τ)])
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
        (hig.intervalIntegrable 0 s) (hig.intervalIntegrable s 1)
      have hrem : 0 ≤ ∫ τ in s..1, ((R + 1) ^ 3 + |fExt τ|) :=
        intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ by positivity
      have htot : (∫ τ in (0 : ℝ)..1, ((R + 1) ^ 3 + |fExt τ|)) = (R + 1) ^ 3 + If := by
        have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (R + 1) ^ 3) MeasureTheory.volume 0 1 :=
          continuous_const.intervalIntegrable 0 1
        have hc2 : IntervalIntegrable (fun τ ↦ |fExt τ|) MeasureTheory.volume 0 1 :=
          hfExt.abs.intervalIntegrable 0 1
        rw [intervalIntegral.integral_add hc1 hc2, intervalIntegral.integral_const, ← hIf_eq]
        simp
      linarith
    have htri := abs_add_le (-v (clampUnitNCR s)) (J v s)
    rw [abs_neg] at htri
    dsimp [Mq]; linarith [hpt s]
  have hW'_B : ∀ v : B, ∀ s ∈ Set.Icc (0 : ℝ) 1, |(1 / ε) * (q v.1 s - mBar v.1)| ≤ LV :=
    fun v s hs ↦ by
      have hm_le : |mBar v.1| ≤ Mq :=
        (abs_integral_le_mul_of_le_ncr (hq_cont v.1) zero_le_one (hq_B v.1 v.2)).trans (by simp)
      rw [abs_mul, abs_of_pos (one_div_pos.mpr hε)]
      have hsum : |q v.1 s - mBar v.1| ≤ 2 * Mq := by
        linarith [abs_sub (q v.1 s) (mBar v.1), hq_B v.1 v.2 s hs]
      exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp [LV]; ring)
  have hK : IsCompact (closure (Set.range fun v : B ↦ V v.1)) :=
    isCompact_closure_range_of_deriv_bound_ncr hLV_nn (fun _ _ ↦ rfl)
      (fun v s ↦ hW_deriv v.1 s) hW'_B ⟨0, le_rfl, zero_le_one⟩ (fun v ↦ hW0 v.1)
  obtain ⟨v, hv_mem, hv_fp⟩ := exists_fixed_point_of_schaeferBounded hR_nn hS hV_cont hK
    fun v hv ↦ subset_closure ⟨⟨v, hv⟩, rfl⟩
  let u : ℝ → ℝ := W v
  have hu_eq_v : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1), u x = v ⟨x, hx⟩ := fun x hx ↦
    congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨x, hx⟩) hv_fp
  let u' : ℝ → ℝ := fun x ↦ (1 / ε) * (q v x - mBar v)
  have hu_d1 : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ hW_deriv v x
  let u'' : ℝ → ℝ := fun x ↦ (1 / ε) * (-u' x + (u x) ^ 3 - f x)
  have hu'_d1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt u' (u'' x) (Set.Icc 0 1) x :=
    fun x hx ↦ by
      let qSm : ℝ → ℝ := fun y ↦ -u y + J v y
      have hqSm_d : HasDerivAt qSm (-u' x + ((v (clampUnitNCR x)) ^ 3 - fExt x)) x :=
        (hu_d1 x).neg.add (hJ_deriv v x)
      have hqSm_eq : ∀ y ∈ Set.Icc (0 : ℝ) 1,
          (1 / ε) * (qSm y - mBar v) = u' y := fun y hy ↦ by
        dsimp [qSm, u', q]
        rw [clampUnitNCR_eq_of_mem hy, ← hu_eq_v y hy]
      have hd_sm : HasDerivWithinAt (fun y ↦ (1 / ε) * (qSm y - mBar v))
          ((1 / ε) * (-u' x + ((v (clampUnitNCR x)) ^ 3 - fExt x))) (Set.Icc 0 1) x :=
        ((hqSm_d.sub_const (mBar v)).const_mul (1 / ε)).hasDerivWithinAt
      have hd_u' := hd_sm.congr (fun y hy ↦ (hqSm_eq y hy).symm) (hqSm_eq x hx).symm
      convert hd_u' using 1
      dsimp [u'', fExt]
      rw [clampUnitNCR_eq_of_mem hx, ← hu_eq_v x hx]
      ring
  have hu''_cont : ContinuousOn u'' (Set.Icc 0 1) := by
    have hu_cont : Continuous u := hW_cont v
    have hu'_cont : Continuous u' := continuous_const.mul (hqm_cont v)
    exact continuousOn_const.mul
      (((hu'_cont.neg.add (hu_cont.pow 3)).continuousOn).sub hf)
  refine ⟨u, ?_, fun x hx ↦ ?_⟩
  · rw [isNonlinConvReacSol_iff]
    refine ⟨contDiffOn_two_Icc_of_hasDerivWithinAt_ncr
      (fun x _ ↦ (hu_d1 x).hasDerivWithinAt) hu'_d1 hu''_cont,
      fun x hx ↦ ?_, hW0 v, hW1 v⟩
    obtain ⟨hd1_eq, hd2_eq⟩ := deriv_and_iteratedDeriv_two_Ioo_of_hasDerivWithinAt_ncr
      (fun y _ ↦ (hu_d1 y).hasDerivWithinAt) hu'_d1 hx
    rw [nonlinConvReacOp_apply, hd1_eq, hd2_eq]; dsimp [u'']; field_simp [hε.ne']; ring
  · rw [hu_eq_v x hx, ← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm v ⟨x, hx⟩).trans (mem_closedBall_zero_iff.mp hv_mem)

/-- Canonical classical solution selector $u^\varepsilon$ for the semilinear
convection-diffusion-reaction boundary value problem `IsNonlinConvReacSol ε f`, returning the
unique classical solution when $\varepsilon > 0$ and $f$ is continuous on $[0, 1]$, and `0` outside
that domain. -/
noncomputable def nonlinConvReacExactSol (ε : ℝ) (f : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (0 < ε ∧ ContinuousOn f (Set.Icc 0 1)) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (exists_isNonlinConvReacSol h.1 h.2)) (fun _ ↦ 0)

/-- Definitional unfolding of `nonlinConvReacExactSol`. -/
lemma nonlinConvReacExactSol_def (ε : ℝ) (f : ℝ → ℝ) :
    nonlinConvReacExactSol ε f =
      @dite _ (0 < ε ∧ ContinuousOn f (Set.Icc 0 1)) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (exists_isNonlinConvReacSol h.1 h.2)) (fun _ ↦ 0) := rfl

/-- For $\varepsilon > 0$ and $f$ continuous on $[0, 1]$, `nonlinConvReacExactSol ε f` is a
classical solution satisfying `IsNonlinConvReacSol ε f (nonlinConvReacExactSol ε f)`. -/
theorem isNonlinConvReacSol_nonlinConvReacExactSol {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsNonlinConvReacSol ε f (nonlinConvReacExactSol ε f) := by
  classical
  rw [nonlinConvReacExactSol_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_isNonlinConvReacSol h.1 h.2)).1
  · exact absurd ⟨hε, hf⟩ h

/-- Every classical solution $u$ of `IsNonlinConvReacSol ε f u` with $\varepsilon > 0$ and
$f$ continuous on $[0, 1]$ agrees with `nonlinConvReacExactSol ε f` on $[0, 1]$. -/
theorem eqOn_nonlinConvReacExactSol_of_isNonlinConvReacSol {ε : ℝ} (hε : 0 < ε) {f u : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hu : IsNonlinConvReacSol ε f u) :
    Set.EqOn u (nonlinConvReacExactSol ε f) (Set.Icc 0 1) :=
  eqOn_of_isNonlinConvReacSol hε hu (isNonlinConvReacSol_nonlinConvReacExactSol hε hf)

/-- Uniform $L^1$-data bound $|u^\varepsilon(x)| \le \frac{1}{\varepsilon}\int_0^1 |f(s)|\,ds$ on
$[0, 1]$ for `nonlinConvReacExactSol ε f`. -/
theorem abs_nonlinConvReacExactSol_le {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |nonlinConvReacExactSol ε f x| ≤ (∫ s in (0 : ℝ)..1, |f s|) / ε := by
  classical
  rw [nonlinConvReacExactSol_def]
  split_ifs with h
  · exact (Classical.choose_spec (exists_isNonlinConvReacSol h.1 h.2)).2 x hx
  · exact absurd ⟨hε, hf⟩ h

/-- Classical solvability of the constant-forcing benchmark $f \equiv 1$ for every
$\varepsilon > 0$. -/
theorem isNonlinConvReacSol_const_one {ε : ℝ} (hε : 0 < ε) :
    IsNonlinConvReacSol ε (fun _ ↦ 1) (nonlinConvReacExactSol ε (fun _ ↦ 1)) :=
  isNonlinConvReacSol_nonlinConvReacExactSol hε continuousOn_const

/-- Nontriviality of the exact benchmark solution `nonlinConvReacExactSol ε (fun _ ↦ 1)` on the
open unit interval $(0, 1)$ for every $\varepsilon > 0$. -/
theorem exists_mem_Ioo_nonlinConvReacExactSol_const_one_ne_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1, nonlinConvReacExactSol ε (fun _ ↦ 1) x ≠ 0 := by
  by_contra hzero; push Not at hzero
  have hsol := isNonlinConvReacSol_const_one hε
  rw [isNonlinConvReacSol_iff] at hsol
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have hev : nonlinConvReacExactSol ε (fun _ ↦ 1) =ᶠ[nhds (1 / 2)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hhalf] with y hy
    exact hzero y hy
  have hd1 : deriv (nonlinConvReacExactSol ε (fun _ ↦ 1)) (1 / 2) = 0 := by
    rw [hev.deriv_eq]; simp
  have hd2 : iteratedDeriv 2 (nonlinConvReacExactSol ε (fun _ ↦ 1)) (1 / 2) = 0 := by
    rw [hev.iteratedDeriv_eq 2]; simp
  have hode := hsol.2.1 (1 / 2) hhalf
  rw [nonlinConvReacOp_apply, hd1, hd2, hzero (1 / 2) hhalf] at hode
  norm_num at hode

/-! ### 2. Vanishing-Diffusivity Inflow Limit Problem -/

/-- Classical $C^1([0, 1])$ solution predicate for the vanishing-diffusivity inflow limit problem
$-u^0_x(x) + u^0(x)^3 = f(x)$ on $(0, 1)$ with inflow boundary value $u^0(1) = 0$. -/
def IsNonlinConvReacLimitSol (f u₀ : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u₀ (Set.Icc 0 1) ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv u₀ x + (u₀ x) ^ 3 = f x) ∧
    u₀ 1 = 0

/-- Definitional unfolding of `IsNonlinConvReacLimitSol`. -/
lemma isNonlinConvReacLimitSol_def (f u₀ : ℝ → ℝ) :
    IsNonlinConvReacLimitSol f u₀ ↔
      ContDiffOn ℝ 1 u₀ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv u₀ x + (u₀ x) ^ 3 = f x) ∧
        u₀ 1 = 0 := Iff.rfl

/-- Logical characterization of `IsNonlinConvReacLimitSol`. -/
@[simp, grind =]
lemma isNonlinConvReacLimitSol_iff (f u₀ : ℝ → ℝ) :
    IsNonlinConvReacLimitSol f u₀ ↔
      ContDiffOn ℝ 1 u₀ (Set.Icc 0 1) ∧
        (∀ x ∈ Set.Ioo (0 : ℝ) 1, -deriv u₀ x + (u₀ x) ^ 3 = f x) ∧
        u₀ 1 = 0 := Iff.rfl

/-- **Global Uniqueness for the Vanishing-Diffusivity Limit Problem**: for any
$f : \mathbb{R} \to \mathbb{R}$, any two classical solutions $u_1, u_2$ of
`IsNonlinConvReacLimitSol f` agree identically on $[0, 1]$. -/
theorem eqOn_of_isNonlinConvReacLimitSol {f u₁ u₂ : ℝ → ℝ}
    (hu₁ : IsNonlinConvReacLimitSol f u₁) (hu₂ : IsNonlinConvReacLimitSol f u₂) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, u₁ x = u₂ x := by
  rcases hu₁ with ⟨hcd₁, hode₁, h1₁⟩
  rcases hu₂ with ⟨hcd₂, hode₂, h1₂⟩
  intro x hx
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [h1₁, h1₂]
  · let φ : ℝ → ℝ := fun y ↦ (u₁ y - u₂ y) ^ 2
    let φ' : ℝ → ℝ := fun y ↦ 2 * (u₁ y - u₂ y) * (deriv u₁ y - deriv u₂ y)
    have hφ_cont : ContinuousOn φ (Set.Icc x 1) :=
      ((hcd₁.continuousOn.sub hcd₂.continuousOn).pow 2).mono (Set.Icc_subset_Icc_left hx.1)
    have hφ_deriv : ∀ y ∈ Set.Ioo x 1, HasDerivAt φ (φ' y) y := fun y hy ↦ by
      have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hy.1, hy.2⟩
      have hd₁ : HasDerivAt u₁ (deriv u₁ y) y :=
        ((hcd₁.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds hy01.1 hy01.2)).hasDerivAt
      have hd₂ : HasDerivAt u₂ (deriv u₂ y) y :=
        ((hcd₂.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds hy01.1 hy01.2)).hasDerivAt
      convert (hd₁.sub hd₂).pow 2 using 1; dsimp [φ']; ring
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hx_lt hφ_cont hφ_deriv
    have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx.1 hc.1, hc.2⟩
    have hdiff_c : deriv u₁ c - deriv u₂ c = (u₁ c) ^ 3 - (u₂ c) ^ 3 := by
      linarith [hode₁ c hc01, hode₂ c hc01]
    have hφ'_nn : 0 ≤ φ' c := by
      dsimp [φ']
      rw [hdiff_c]
      have hid : 2 * (u₁ c - u₂ c) * ((u₁ c) ^ 3 - (u₂ c) ^ 3) =
          2 * (u₁ c - u₂ c) ^ 2 * ((u₁ c + u₂ c / 2) ^ 2 + (3 / 4) * (u₂ c) ^ 2) := by ring
      rw [hid]; positivity
    have hφ1 : φ 1 = 0 := by simp [φ, h1₁, h1₂]
    rw [hφ1, zero_sub] at hslope
    rw [hslope] at hφ'_nn
    have hneg_nn : 0 ≤ -φ x := by
      have hpos : 0 < 1 - x := sub_pos.mpr hx_lt
      exact ((div_nonneg_iff.mp hφ'_nn).resolve_right fun h ↦ absurd h.2 (not_le_of_gt hpos)).1
    have hsq_zero : (u₁ x - u₂ x) ^ 2 = 0 :=
      le_antisymm (by dsimp [φ] at hneg_nn; linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- **Global Classical Existence for the Vanishing-Diffusivity Limit Problem**: for every $f$
continuous on $[0, 1]$, there exists a classical solution $u_0$ of
`IsNonlinConvReacLimitSol f u₀` satisfying $|u_0(x)| \le \sqrt{1 + \sup_{[0,1]} f^2}$ on
$[0, 1]$. -/
theorem exists_isNonlinConvReacLimitSol {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ u₀ : ℝ → ℝ, IsNonlinConvReacLimitSol f u₀ ∧
      ∀ M ≥ 0, (∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M) →
        ∀ x ∈ Set.Icc (0 : ℝ) 1, |u₀ x| ≤ Real.sqrt (1 + M ^ 2) := by
  let fExt : ℝ → ℝ := fun s ↦ f (clampUnitNCR s)
  have hfExt : Continuous fExt := continuous_comp_clampUnitNCR hf
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  let Mf : ℝ := max 0 Bf
  have hMf_nn : 0 ≤ Mf := le_max_left 0 Bf
  have hfExt_le : ∀ s : ℝ, |fExt s| ≤ Mf := fun s ↦ by
    dsimp [fExt]
    rw [← Real.norm_eq_abs]
    exact (hBf (clampUnitNCR s) (clampUnitNCR s).2).trans (le_max_right 0 Bf)
  let R : ℝ := Real.sqrt (1 + Mf ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  let W₀_ig : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ :=
    fun w s ↦ fExt s - (w (clampUnitNCR s)) ^ 3
  have hW₀_ig_cont : ∀ w : C(Set.Icc (0 : ℝ) 1, ℝ), Continuous (W₀_ig w) := fun w ↦
    hfExt.sub ((w.continuous.comp continuous_clampUnitNCR).pow 3)
  let W₀ : C(Set.Icc (0 : ℝ) 1, ℝ) → ℝ → ℝ := fun w x ↦ ∫ s in x..1, W₀_ig w s
  have hW₀_deriv : ∀ w x, HasDerivAt (W₀ w) ((w (clampUnitNCR x)) ^ 3 - fExt x) x := fun w x ↦ by
    have hsym : W₀ w = fun y ↦ -∫ s in (1 : ℝ)..y, W₀_ig w s :=
      funext fun y ↦ intervalIntegral.integral_symm 1 y
    rw [hsym]
    have hd := (hasDerivAt_intervalIntegral_of_continuous_ncr (hW₀_ig_cont w) 1 x).neg
    exact (show -(W₀_ig w x) = (w (clampUnitNCR x)) ^ 3 - fExt x by dsimp [W₀_ig]; ring) ▸ hd
  have hW₀_cont : ∀ w, Continuous (W₀ w) := fun w ↦
    continuous_iff_continuousAt.mpr fun x ↦ (hW₀_deriv w x).continuousAt
  have hW₀1 : ∀ w, W₀ w 1 = 0 := fun w ↦ by simp [W₀]
  let W : C(Set.Icc (0 : ℝ) 1, ℝ) → C(Set.Icc (0 : ℝ) 1, ℝ) :=
    fun w ↦ ⟨fun t ↦ W₀ w t.1, (hW₀_cont w).comp continuous_subtype_val⟩
  have hS : SchaeferBounded W R := by
    rw [schaeferBounded_iff]
    intro w θ hθ0 hθ1 hw
    let y : ℝ → ℝ := fun x ↦ θ * W₀ w x
    have hy_deriv : ∀ x : ℝ, HasDerivAt y (θ * ((w (clampUnitNCR x)) ^ 3 - fExt x)) x :=
      fun x ↦ (hW₀_deriv w x).const_mul θ
    have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun x ↦ (hy_deriv x).continuousAt
    have hy1 : y 1 = 0 := by simp [y, hW₀1]
    have hw_eq : ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), w ⟨s, hs⟩ = y s := fun s hs ↦
      congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨s, hs⟩) hw
    let E : ℝ → ℝ := fun x ↦ (y x) ^ 2 / 2
    let E' : ℝ → ℝ := fun x ↦ y x * (θ * ((w (clampUnitNCR x)) ^ 3 - fExt x))
    have hE_deriv : ∀ x : ℝ, HasDerivAt E (E' x) x := fun x ↦ by
      convert ((hy_deriv x).pow 2).div_const 2 using 1; dsimp [E']; ring
    have hE'_cont : Continuous E' :=
      hy_cont.mul (continuous_const.mul
        (((w.continuous.comp continuous_clampUnitNCR).pow 3).sub hfExt))
    refine (ContinuousMap.norm_le w hR_nn).mpr fun t ↦ ?_
    rw [Real.norm_eq_abs, hw_eq t.1 t.2]
    have hftc : (∫ s in t.1..1, E' s) = -(y t.1) ^ 2 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hE_deriv s)
        (hE'_cont.intervalIntegrable t.1 1)]
      dsimp [E]; rw [hy1]; ring
    have hE'_lb : ∀ s ∈ Set.Icc t.1 1, -(1 + Mf ^ 2) / 2 ≤ E' s := fun s hs ↦ by
      have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2.1.trans hs.1, hs.2⟩
      have hE's : E' s = θ * ((y s) ^ 4 - fExt s * y s) := by
        dsimp [E']; rw [clampUnitNCR_eq_of_mem hs01, hw_eq s hs01]; ring
      rw [hE's]
      have hf2 : (fExt s) ^ 2 ≤ Mf ^ 2 := by
        rw [← sq_abs (fExt s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hfExt_le s) 2
      have hbase : 0 ≤ (y s) ^ 4 - fExt s * y s + (1 + Mf ^ 2) / 2 := by
        have hid : (y s) ^ 4 - fExt s * y s + (1 + (fExt s) ^ 2) / 2 =
            ((y s) ^ 2 - 1 / 2) ^ 2 + (y s - fExt s) ^ 2 / 2 + (1 / 2) * (y s) ^ 2 + 1 / 4 := by
          ring
        nlinarith [sq_nonneg ((y s) ^ 2 - 1 / 2), sq_nonneg (y s - fExt s), sq_nonneg (y s)]
      have hcomb : θ * ((y s) ^ 4 - fExt s * y s + (1 + Mf ^ 2) / 2) +
          (1 - θ) * ((1 + Mf ^ 2) / 2) =
          θ * ((y s) ^ 4 - fExt s * y s) + (1 + Mf ^ 2) / 2 := by ring
      have hnn1 : 0 ≤ θ * ((y s) ^ 4 - fExt s * y s + (1 + Mf ^ 2) / 2) := mul_nonneg hθ0 hbase
      have hnn2 : 0 ≤ (1 - θ) * ((1 + Mf ^ 2) / 2) :=
        mul_nonneg (sub_nonneg.mpr hθ1) (by positivity)
      linarith
    have hint_lb : (1 - t.1) * (-(1 + Mf ^ 2) / 2) ≤ ∫ s in t.1..1, E' s :=
      mul_le_integral_of_le_ncr hE'_cont t.2.2 hE'_lb
    have hy_sq : (y t.1) ^ 2 ≤ 1 + Mf ^ 2 := by
      have hlen : (1 - t.1) * ((1 + Mf ^ 2) / 2) ≤ 1 * ((1 + Mf ^ 2) / 2) :=
        mul_le_mul_of_nonneg_right (by linarith [t.2.1]) (by positivity)
      linarith
    exact Real.abs_le_sqrt hy_sq
  have hW_cont : Continuous W := by
    rw [Metric.continuous_iff]
    intro w₀ δ hδ
    let C₀ : ℝ := 3 * (‖w₀‖ + 1) ^ 2 + 1
    have hC₀_pos : 0 < C₀ := by positivity
    refine ⟨min 1 (δ / C₀), lt_min zero_lt_one (div_pos hδ hC₀_pos), fun w hw ↦ ?_⟩
    have hw1 : dist w w₀ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : dist w w₀ < δ / C₀ := lt_of_lt_of_le hw (min_le_right _ _)
    have hw_norm : ‖w‖ ≤ ‖w₀‖ + 1 := by
      have hd : ‖w - w₀‖ < 1 := by rwa [← dist_eq_norm]
      have htri := norm_add_le (w - w₀) w₀; rw [sub_add_cancel] at htri; linarith
    rw [dist_eq_norm]
    have hW_le : ‖W w - W w₀‖ ≤ 3 * (‖w₀‖ + 1) ^ 2 * dist w w₀ := by
      refine (ContinuousMap.norm_le (W w - W w₀) (by positivity)).mpr fun t ↦ ?_
      change |W₀ w t.1 - W₀ w₀ t.1| ≤ 3 * (‖w₀‖ + 1) ^ 2 * dist w w₀
      dsimp [W₀]
      rw [integral_sub_of_continuous_ncr (hW₀_ig_cont w) (hW₀_ig_cont w₀) t.1 1]
      refine (abs_integral_le_mul_of_le_ncr (C := 3 * (‖w₀‖ + 1) ^ 2 * dist w w₀)
        ((hW₀_ig_cont w).sub (hW₀_ig_cont w₀)) t.2.2 fun s _ ↦ ?_).trans ?_
      · have ha : |w₀ (clampUnitNCR s)| ≤ ‖w₀‖ + 1 := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousMap.norm_coe_le_norm w₀ (clampUnitNCR s)).trans (by linarith)
        have hb : |w (clampUnitNCR s)| ≤ ‖w₀‖ + 1 := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousMap.norm_coe_le_norm w (clampUnitNCR s)).trans hw_norm
        have hab : |w₀ (clampUnitNCR s) - w (clampUnitNCR s)| ≤ dist w w₀ := by
          rw [abs_sub_comm, dist_eq_norm, ← Real.norm_eq_abs]
          exact ContinuousMap.norm_coe_le_norm (w - w₀) (clampUnitNCR s)
        have heq : W₀_ig w s - W₀_ig w₀ s =
            (w₀ (clampUnitNCR s)) ^ 3 - (w (clampUnitNCR s)) ^ 3 := by dsimp [W₀_ig]; ring
        change |W₀_ig w s - W₀_ig w₀ s| ≤ 3 * (‖w₀‖ + 1) ^ 2 * dist w w₀
        rw [heq]
        exact (abs_cube_sub_le_ncr (by positivity) ha hb).trans
          (mul_le_mul_of_nonneg_left hab (by positivity))
      · exact mul_le_of_le_one_left (by positivity) (by linarith [t.2.1])
    exact (hW_le.trans (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith) dist_nonneg)).trans_lt
      ((lt_div_iff₀' hC₀_pos).mp hw2)
  let B : Set C(Set.Icc (0 : ℝ) 1, ℝ) := Metric.closedBall 0 (R + 1)
  let LW : ℝ := (R + 1) ^ 3 + Mf
  have hLW_nn : 0 ≤ LW := by positivity
  have hW₀'_B : ∀ w : B, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |(w.1 (clampUnitNCR s)) ^ 3 - fExt s| ≤ LW := fun w s _ ↦ by
    have hw_le : ‖w.1‖ ≤ R + 1 := mem_closedBall_zero_iff.mp w.2
    have hpt : |w.1 (clampUnitNCR s)| ≤ R + 1 := by
      rw [← Real.norm_eq_abs]
      exact (ContinuousMap.norm_coe_le_norm w.1 (clampUnitNCR s)).trans hw_le
    have hc : |(w.1 (clampUnitNCR s)) ^ 3| ≤ (R + 1) ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hpt 3
    dsimp [LW]; linarith [abs_sub ((w.1 (clampUnitNCR s)) ^ 3) (fExt s), hfExt_le s]
  have hK : IsCompact (closure (Set.range fun w : B ↦ W w.1)) :=
    isCompact_closure_range_of_deriv_bound_ncr hLW_nn (fun _ _ ↦ rfl)
      (fun w s ↦ hW₀_deriv w.1 s) hW₀'_B ⟨1, zero_le_one, le_rfl⟩ (fun w ↦ hW₀1 w.1)
  obtain ⟨w, -, hw_fp⟩ := exists_fixed_point_of_schaeferBounded hR_nn hS hW_cont hK
    fun w hw ↦ subset_closure ⟨⟨w, hw⟩, rfl⟩
  let u₀ : ℝ → ℝ := W₀ w
  have hu₀_eq_w : ∀ x (hx : x ∈ Set.Icc (0 : ℝ) 1), u₀ x = w ⟨x, hx⟩ := fun x hx ↦
    congrArg (fun g : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ g ⟨x, hx⟩) hw_fp
  have hu₀_C1 : ContDiff ℝ 1 u₀ :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hW₀_deriv w x).differentiableAt,
      (funext fun x ↦ (hW₀_deriv w x).deriv) ▸
        (((w.continuous.comp continuous_clampUnitNCR).pow 3).sub hfExt)⟩
  have hsol : IsNonlinConvReacLimitSol f u₀ := by
    rw [isNonlinConvReacLimitSol_iff]
    refine ⟨hu₀_C1.contDiffOn, fun x hx ↦ ?_, hW₀1 w⟩
    have hx_Icc : x ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
    rw [(hW₀_deriv w x).deriv, clampUnitNCR_eq_of_mem hx_Icc, ← hu₀_eq_w x hx_Icc]
    dsimp [fExt]
    rw [clampUnitNCR_coe_of_mem hx_Icc]
    ring
  refine ⟨u₀, hsol, fun M hM hMf_custom x hx ↦ ?_⟩
  let E : ℝ → ℝ := fun s ↦ (u₀ s) ^ 2 / 2
  let E' : ℝ → ℝ := fun s ↦ u₀ s * ((w (clampUnitNCR s)) ^ 3 - fExt s)
  have hE_d : ∀ s : ℝ, HasDerivAt E (E' s) s := fun s ↦ by
    convert ((hW₀_deriv w s).pow 2).div_const 2 using 1; dsimp [E']; ring
  have hE'_c : Continuous E' :=
    hu₀_C1.continuous.mul (((w.continuous.comp continuous_clampUnitNCR).pow 3).sub hfExt)
  have hftc : (∫ s in x..1, E' s) = -(u₀ x) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hE_d s)
      (hE'_c.intervalIntegrable x 1)]
    dsimp [E]; rw [show u₀ 1 = 0 from hW₀1 w]; ring
  have hE'_lb : ∀ s ∈ Set.Icc x 1, -(1 + M ^ 2) / 2 ≤ E' s := fun s hs ↦ by
    have hs01 : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hx.1.trans hs.1, hs.2⟩
    have hE's : E' s = (u₀ s) ^ 4 - f s * u₀ s := by
      dsimp [E', fExt]
      rw [clampUnitNCR_eq_of_mem hs01, ← hu₀_eq_w s hs01]; ring
    rw [hE's]
    have hfs2 : (f s) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (f s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hMf_custom s hs01) 2
    have hid : (u₀ s) ^ 4 - f s * u₀ s + (1 + (f s) ^ 2) / 2 =
        ((u₀ s) ^ 2 - 1 / 2) ^ 2 + (u₀ s - f s) ^ 2 / 2 + (1 / 2) * (u₀ s) ^ 2 + 1 / 4 := by ring
    nlinarith [sq_nonneg ((u₀ s) ^ 2 - 1 / 2), sq_nonneg (u₀ s - f s), sq_nonneg (u₀ s)]
  have hint_lb : (1 - x) * (-(1 + M ^ 2) / 2) ≤ ∫ s in x..1, E' s :=
    mul_le_integral_of_le_ncr hE'_c hx.2 hE'_lb
  have hu₀_sq : (u₀ x) ^ 2 ≤ 1 + M ^ 2 := by
    have hlen : (1 - x) * ((1 + M ^ 2) / 2) ≤ 1 * ((1 + M ^ 2) / 2) :=
      mul_le_mul_of_nonneg_right (by linarith [hx.1]) (by positivity)
    linarith
  exact Real.abs_le_sqrt hu₀_sq

/-- Canonical classical solution selector $u^0$ for the vanishing-diffusivity inflow limit problem
`IsNonlinConvReacLimitSol f`, returning the unique $C^1([0, 1])$ solution when $f$ is continuous on
$[0, 1]$, and `0` outside that domain. -/
noncomputable def nonlinConvReacLimitSol (f : ℝ → ℝ) : ℝ → ℝ :=
  @dite _ (ContinuousOn f (Set.Icc 0 1)) (Classical.propDecidable _)
    (fun hf ↦ Classical.choose (exists_isNonlinConvReacLimitSol hf)) (fun _ ↦ 0)

/-- Definitional unfolding of `nonlinConvReacLimitSol`. -/
lemma nonlinConvReacLimitSol_def (f : ℝ → ℝ) :
    nonlinConvReacLimitSol f =
      @dite _ (ContinuousOn f (Set.Icc 0 1)) (Classical.propDecidable _)
        (fun hf ↦ Classical.choose (exists_isNonlinConvReacLimitSol hf)) (fun _ ↦ 0) := rfl

/-- For $f$ continuous on $[0, 1]$, `nonlinConvReacLimitSol f` is a classical solution satisfying
`IsNonlinConvReacLimitSol f (nonlinConvReacLimitSol f)`. -/
theorem isNonlinConvReacLimitSol_nonlinConvReacLimitSol {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    IsNonlinConvReacLimitSol f (nonlinConvReacLimitSol f) := by
  classical
  rw [nonlinConvReacLimitSol_def]
  split_ifs
  exact (Classical.choose_spec (exists_isNonlinConvReacLimitSol hf)).1

/-- Exact inflow boundary condition $u^0(1) = 0$ for `nonlinConvReacLimitSol f`. -/
@[grind =]
theorem nonlinConvReacLimitSol_one (f : ℝ → ℝ) :
    nonlinConvReacLimitSol f 1 = 0 := by
  classical
  by_cases hf : ContinuousOn f (Set.Icc 0 1)
  · exact (isNonlinConvReacLimitSol_nonlinConvReacLimitSol hf).2.2
  · rw [nonlinConvReacLimitSol_def]; split_ifs; rfl

/-- Every classical solution $u_0$ of `IsNonlinConvReacLimitSol f u₀` with $f$ continuous on
$[0, 1]$ agrees with `nonlinConvReacLimitSol f` on $[0, 1]$. -/
theorem eqOn_nonlinConvReacLimitSol_of_isNonlinConvReacLimitSol {f u₀ : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hu₀ : IsNonlinConvReacLimitSol f u₀) :
    Set.EqOn u₀ (nonlinConvReacLimitSol f) (Set.Icc 0 1) :=
  eqOn_of_isNonlinConvReacLimitSol hu₀ (isNonlinConvReacLimitSol_nonlinConvReacLimitSol hf)

/-- Quantitative pointwise bound $|u^0(x)| \le \sqrt{1 + M^2}$ on $[0, 1]$ whenever $|f| \le M$ on
$[0, 1]$ with $M \ge 0$. -/
theorem abs_nonlinConvReacLimitSol_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {M : ℝ} (hM : 0 ≤ M) (hfb : ∀ s ∈ Set.Icc (0 : ℝ) 1, |f s| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |nonlinConvReacLimitSol f x| ≤ Real.sqrt (1 + M ^ 2) := by
  classical
  rw [nonlinConvReacLimitSol_def]
  split_ifs
  exact (Classical.choose_spec (exists_isNonlinConvReacLimitSol hf)).2 M hM hfb x hx

/-- Classical solvability of the inflow limit problem for constant forcing $f \equiv 1$. -/
theorem isNonlinConvReacLimitSol_const_one :
    IsNonlinConvReacLimitSol (fun _ ↦ 1) (nonlinConvReacLimitSol (fun _ ↦ 1)) :=
  isNonlinConvReacLimitSol_nonlinConvReacLimitSol continuousOn_const

/-- For the constant-forcing benchmark $f \equiv 1$, the outflow trace $u^0(0)$ of
`nonlinConvReacLimitSol (fun _ ↦ 1)` is strictly positive, witnessing a genuine outflow boundary
discrepancy against $u^\varepsilon(0) = 0$. -/
theorem nonlinConvReacLimitSol_const_one_zero_pos :
    0 < nonlinConvReacLimitSol (fun _ ↦ 1) 0 := by
  let u₀ := nonlinConvReacLimitSol (fun _ ↦ 1)
  have hsol : IsNonlinConvReacLimitSol (fun _ ↦ 1) u₀ := isNonlinConvReacLimitSol_const_one
  rcases hsol with ⟨hcd, hode, h1⟩
  by_contra hle; push Not at hle
  have hcont0 : ContinuousWithinAt u₀ (Set.Icc 0 1) 0 :=
    hcd.continuousOn 0 ⟨le_rfl, zero_le_one⟩
  have hlt_half : u₀ 0 < 1 / 2 := by linarith
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.continuousWithinAt_iff.mp hcont0 (1 / 2 - u₀ 0)
    (sub_pos.mpr hlt_half)
  let δ : ℝ := min (1 / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hr_pos)
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hu₀_lt_half : ∀ y ∈ Set.Icc (0 : ℝ) δ, u₀ y < 1 / 2 := fun y hy ↦ by
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans hδ_lt1.le⟩
    have hyd : dist y 0 < r := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hy.1]
      exact lt_of_le_of_lt hy.2 (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr_pos))
    have hdist := hr_ball hy01 hyd
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  have hd_sub : ∀ y ∈ Set.Ioo (0 : ℝ) δ, HasDerivAt u₀ (deriv u₀ y) y := fun y hy ↦ by
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨hy.1, lt_trans hy.2 hδ_lt1⟩
    exact ((hcd.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hy01.1 hy01.2)).hasDerivAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u₀ (deriv u₀) hδ_pos
    (hcd.continuousOn.mono (Set.Icc_subset_Icc_right hδ_lt1.le)) hd_sub
  have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hc.1, lt_trans hc.2 hδ_lt1⟩
  have hc_lt : u₀ c < 1 / 2 := hu₀_lt_half c ⟨hc.1.le, hc.2.le⟩
  have hderiv_neg : deriv u₀ c < 0 := by
    have heq : deriv u₀ c = (u₀ c) ^ 3 - 1 := by linarith [hode c hc01]
    rw [heq]
    rcases le_or_gt (u₀ c) 0 with hc_np | hc_pos
    · have hc3 : (u₀ c) ^ 3 ≤ 0 := by nlinarith [sq_nonneg (u₀ c)]
      linarith
    · have hc3 : (u₀ c) ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ hc_lt hc_pos.le (by decide)
      norm_num at hc3; linarith
  have hu₀_δ_lt0 : u₀ δ < u₀ 0 := by
    rw [sub_zero] at hslope
    have hneg : u₀ δ - u₀ 0 < 0 := by
      have := mul_neg_of_pos_of_neg hδ_pos hderiv_neg
      rwa [hslope, mul_div_cancel₀ _ hδ_pos.ne'] at this
    linarith
  obtain ⟨x₀, hx₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn ⟨δ, hδ_pos.le, hδ_lt1.le⟩ hcd.continuousOn
  have hx₀_lt_δ : u₀ x₀ ≤ u₀ δ := hmin ⟨hδ_pos.le, hδ_lt1.le⟩
  have hx₀_neg : u₀ x₀ < 0 := by linarith
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀.1 fun h ↦ by rw [← h] at hx₀_lt_δ; linarith,
     lt_of_le_of_ne hx₀.2 fun h ↦ by rw [h, h1] at hx₀_neg; exact lt_irrefl 0 hx₀_neg⟩
  have hd_x₀ : HasDerivAt u₀ (deriv u₀ x₀) x₀ :=
    ((hcd.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)).hasDerivAt
  have hd_zero : deriv u₀ x₀ = 0 :=
    (hmin.isLocalMin (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)).hasDerivAt_eq_zero hd_x₀
  have hcube_neg : (u₀ x₀) ^ 3 < 0 := Odd.pow_neg (by decide) hx₀_neg
  linarith [hode x₀ hx₀_Ioo]

/-! ### 3. Outflow Boundary-Layer Corrector -/

/-- Outflow boundary-layer corrector $\varphi(x) = -u^0(0) e^{-x/\varepsilon}$ associated with an
outer limit profile $u^0$ near the outflow boundary $x = 0$. -/
noncomputable def nonlinConvReacCorrector (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -u₀ 0 * Real.exp (-x / ε)

/-- Definitional unfolding of `nonlinConvReacCorrector`. -/
lemma nonlinConvReacCorrector_def (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    nonlinConvReacCorrector ε u₀ x = -u₀ 0 * Real.exp (-x / ε) := rfl

/-- Pointwise evaluation of `nonlinConvReacCorrector`. -/
@[simp, grind =]
lemma nonlinConvReacCorrector_apply (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    nonlinConvReacCorrector ε u₀ x = -u₀ 0 * Real.exp (-x / ε) := rfl

/-- For every $\varepsilon \in \mathbb{R}$ and $u_0 : \mathbb{R} \to \mathbb{R}$, the corrector
`nonlinConvReacCorrector ε u₀` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_nonlinConvReacCorrector (ε : ℝ) (u₀ : ℝ → ℝ) :
    ContDiff ℝ ⊤ (nonlinConvReacCorrector ε u₀) := by
  rw [funext (nonlinConvReacCorrector_def ε u₀)]; fun_prop

private lemma hasDerivAt_nonlinConvReacCorrector (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (nonlinConvReacCorrector ε u₀)
      ((u₀ 0 / ε) * Real.exp (-x / ε)) x := by
  rw [funext (nonlinConvReacCorrector_def ε u₀)]
  convert (hasDerivAt_exp_neg_div_ncr ε x).const_mul (-u₀ 0) using 1; ring

private lemma hasDerivAt_deriv_nonlinConvReacCorrector (ε : ℝ) (u₀ : ℝ → ℝ) (x : ℝ) :
    HasDerivAt (deriv (nonlinConvReacCorrector ε u₀))
      (-(u₀ 0 / ε ^ 2) * Real.exp (-x / ε)) x := by
  rw [funext fun y ↦ (hasDerivAt_nonlinConvReacCorrector ε u₀ y).deriv]
  convert (hasDerivAt_exp_neg_div_ncr ε x).const_mul (u₀ 0 / ε) using 1; ring

/-- For $\varepsilon > 0$, `nonlinConvReacCorrector ε u₀` satisfies the homogeneous linear
convection-diffusion corrector equation $-\varepsilon \varphi_{xx}(x) - \varphi_x(x) = 0$ for all
$x \in \mathbb{R}$. -/
theorem convDiffOp_nonlinConvReacCorrector_eq_zero {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ → ℝ) (x : ℝ) :
    convDiffOp ε (nonlinConvReacCorrector ε u₀) x = 0 := by
  rw [convDiffOp_apply, (hasDerivAt_nonlinConvReacCorrector ε u₀ x).deriv,
    iteratedDeriv_succ, iteratedDeriv_one, (hasDerivAt_deriv_nonlinConvReacCorrector ε u₀ x).deriv]
  have hne : ε ≠ 0 := hε.ne'; field_simp [hne]; ring

/-- Exact outflow boundary trace $\varphi(0) = -u^0(0)$ cancelling the boundary discrepancy of
$u^0$ at $x = 0$. -/
@[grind =]
theorem nonlinConvReacCorrector_zero (ε : ℝ) (u₀ : ℝ → ℝ) :
    nonlinConvReacCorrector ε u₀ 0 = -u₀ 0 := by simp

/-- Exponentially small inflow trace bound $|\varphi(1)| \le |u^0(0)| e^{-1/\varepsilon}$ at
$x = 1$. -/
theorem abs_nonlinConvReacCorrector_one_le (ε : ℝ) (u₀ : ℝ → ℝ) :
    |nonlinConvReacCorrector ε u₀ 1| ≤ |u₀ 0| * Real.exp (-1 / ε) := by
  rw [nonlinConvReacCorrector_def, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]

/-- Sharp $L^2(0, 1)$ norm bound $\|\varphi\|_{L^2(0,1)} \le |u^0(0)| \sqrt{\varepsilon / 2}$ for
$\varepsilon > 0$. -/
theorem l2NormUnit_nonlinConvReacCorrector_le {ε : ℝ} (hε : 0 < ε) (u₀ : ℝ → ℝ) :
    l2NormUnit (nonlinConvReacCorrector ε u₀) ≤ |u₀ 0| * Real.sqrt (ε / 2) := by
  rw [funext (nonlinConvReacCorrector_def ε u₀), l2NormUnit_const_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (l2NormUnit_exp_neg_div_le hε) (abs_nonneg _)

/-- Non-degeneracy of the outflow boundary-layer corrector on the $f \equiv 1$ benchmark: at
$x = 0$, $\varphi(0) = -u^0(0) < 0$. -/
theorem nonlinConvReacCorrector_const_one_zero_neg (ε : ℝ) :
    nonlinConvReacCorrector ε (nonlinConvReacLimitSol (fun _ ↦ 1)) 0 < 0 := by
  rw [nonlinConvReacCorrector_zero]
  exact neg_neg_of_pos nonlinConvReacLimitSol_const_one_zero_pos

/-! ### 4. Semi-Analytic Enriched Two-Layer PINN, Cancellation, and $\varepsilon$-Uniform Bounds -/

/-- Corrector-enriched semi-analytic two-layer PINN ansatz
$\widetilde{u}(x;\theta) = (x - 1)(\hat{u}(x;\theta) - \hat{u}(0;\theta) e^{-x/\varepsilon})$ for
the singularly perturbed convection-diffusion equation with a nonlinear reaction. -/
noncomputable def enrichedNonlinConvReacPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁)
    (x : ℝ) : ℝ :=
  (x - 1) * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε))

/-- Definitional unfolding of `enrichedNonlinConvReacPINN`. -/
lemma enrichedNonlinConvReacPINN_def {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedNonlinConvReacPINN ε θ x =
      (x - 1) * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) := rfl

/-- Pointwise evaluation of `enrichedNonlinConvReacPINN`. -/
@[simp, grind =]
lemma enrichedNonlinConvReacPINN_apply {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    enrichedNonlinConvReacPINN ε θ x =
      (x - 1) * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) := rfl

/-- Because the outflow boundary-layer profile $e^{-x/\varepsilon}$ matches that of the linear
convection-diffusion equation, `enrichedNonlinConvReacPINN ε θ` coincides identically with
`enrichedConvDiffPINN ε θ`. -/
theorem enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN {N₁ : ℕ} (ε : ℝ)
    (θ : TwoLayerParams N₁) :
    enrichedNonlinConvReacPINN ε θ = enrichedConvDiffPINN ε θ :=
  funext fun x ↦ by rw [enrichedNonlinConvReacPINN_apply, enrichedConvDiffPINN_apply]

/-- Every enriched two-layer PINN `enrichedNonlinConvReacPINN ε θ` is smooth ($C^\infty$) on
$\mathbb{R}$. -/
theorem contDiff_enrichedNonlinConvReacPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    ContDiff ℝ ⊤ (enrichedNonlinConvReacPINN ε θ) := by
  rw [enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN]
  exact contDiff_enrichedConvDiffPINN ε θ

/-- Exact outflow Dirichlet boundary condition $\widetilde{u}(0;\theta) = 0$ enforced by
subtracting $\hat{u}(0;\theta) e^{-x/\varepsilon}$. -/
@[grind =]
theorem enrichedNonlinConvReacPINN_zero {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    enrichedNonlinConvReacPINN ε θ 0 = 0 := by simp

/-- Exact inflow Dirichlet boundary condition $\widetilde{u}(1;\theta) = 0$ enforced by the factor
$(x - 1)$. -/
@[grind =]
theorem enrichedNonlinConvReacPINN_one {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) :
    enrichedNonlinConvReacPINN ε θ 1 = 0 := by simp

/-- Analytical AD-free first derivative of `enrichedNonlinConvReacPINN ε θ`:
$$\frac{d}{dx}\widetilde{u}(x;\theta) =
  \bigl(\hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\varepsilon}\bigr) +
  (x - 1)\Bigl(\hat{u}_x(x;\theta) + \frac{1}{\varepsilon}\hat{u}(0;\theta)e^{-x/\varepsilon}
  \Bigr).$$ -/
theorem deriv_enrichedNonlinConvReacPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁) (x : ℝ) :
    deriv (enrichedNonlinConvReacPINN ε θ) x =
      (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) +
        (x - 1) * (deriv (twoLayerRaw θ) x +
          (1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) := by
  rw [enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN, deriv_enrichedConvDiffPINN]

/-- Analytical AD-free second derivative of `enrichedNonlinConvReacPINN ε θ`:
$$\frac{d^2}{dx^2}\widetilde{u}(x;\theta) =
  2\Bigl(\hat{u}_x(x;\theta) + \frac{1}{\varepsilon}\hat{u}(0;\theta)e^{-x/\varepsilon}\Bigr) +
  (x - 1)\Bigl(\hat{u}_{xx}(x;\theta) - \frac{1}{\varepsilon^2}\hat{u}(0;\theta)e^{-x/\varepsilon}
  \Bigr).$$ -/
theorem iteratedDeriv_two_enrichedNonlinConvReacPINN {N₁ : ℕ} (ε : ℝ) (θ : TwoLayerParams N₁)
    (x : ℝ) :
    iteratedDeriv 2 (enrichedNonlinConvReacPINN ε θ) x =
      2 * (deriv (twoLayerRaw θ) x + (1 / ε) * twoLayerRaw θ 0 * Real.exp (-x / ε)) +
        (x - 1) * (iteratedDeriv 2 (twoLayerRaw θ) x -
          (1 / ε ^ 2) * twoLayerRaw θ 0 * Real.exp (-x / ε)) := by
  rw [enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN, iteratedDeriv_two_enrichedConvDiffPINN]

/-- **Exact Singular-Cancellation Residual Identity**: for $\varepsilon > 0$, because
$e^{-x/\varepsilon}$ satisfies $-\varepsilon \varphi_{xx} - \varphi_x = 0$, all singular
$\varepsilon^{-1}$ and $\varepsilon^{-2}$ boundary-layer derivative terms cancel identically from
the semilinear PDE residual of `enrichedNonlinConvReacPINN ε θ`:
$$\begin{aligned}
  -\varepsilon \widetilde{u}_{xx}(x;\theta) - \widetilde{u}_x(x;\theta) +
  \widetilde{u}(x;\theta)^3 - f(x)
  &= -\varepsilon(x - 1)\hat{u}_{xx}(x;\theta) - (x - 1 + 2\varepsilon)\hat{u}_x(x;\theta)
     - \hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\varepsilon} \\
  &\quad + (x - 1)^3\bigl(\hat{u}(x;\theta) - \hat{u}(0;\theta)e^{-x/\varepsilon}\bigr)^3 - f(x).
\end{aligned}$$ -/
theorem nonlinConvReacOp_enrichedNonlinConvReacPINN_sub {N₁ : ℕ} {ε : ℝ} (hε : 0 < ε)
    (θ : TwoLayerParams N₁) (f : ℝ → ℝ) (x : ℝ) :
    nonlinConvReacOp ε (enrichedNonlinConvReacPINN ε θ) x - f x =
      -ε * (x - 1) * iteratedDeriv 2 (twoLayerRaw θ) x -
        (x - 1 + 2 * ε) * deriv (twoLayerRaw θ) x -
        twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε) +
        (x - 1) ^ 3 * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) ^ 3 - f x := by
  rw [nonlinConvReacOp_eq_convDiffOp_add_cube,
    enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN]
  have hlin := convDiffOp_enrichedConvDiffPINN_sub hε θ f x
  rw [enrichedConvDiffPINN_apply]
  have hcube : ((x - 1) * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε))) ^ 3 =
      (x - 1) ^ 3 * (twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)) ^ 3 := by ring
  linarith

/-- Mean-squared interior collocation loss $\mathcal{L}(\theta, \mathcal{T})$ of the enriched
two-layer PINN `enrichedNonlinConvReacPINN ε θ` on a finite interior collocation set `pts`. -/
noncomputable def enrichedNonlinConvReacLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) : ℝ :=
  NeuralNetwork.physicsLoss (nonlinConvReacOp ε) f pts (enrichedNonlinConvReacPINN ε θ)

/-- Definitional unfolding of `enrichedNonlinConvReacLoss`. -/
lemma enrichedNonlinConvReacLoss_def {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedNonlinConvReacLoss ε f pts θ =
      NeuralNetwork.physicsLoss (nonlinConvReacOp ε) f pts (enrichedNonlinConvReacPINN ε θ) := rfl

/-- `enrichedNonlinConvReacLoss` is always nonnegative. -/
theorem enrichedNonlinConvReacLoss_nonneg {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    0 ≤ enrichedNonlinConvReacLoss ε f pts θ :=
  NeuralNetwork.physicsLoss_nonneg (nonlinConvReacOp ε) f pts (enrichedNonlinConvReacPINN ε θ)

/-- On a nonempty finite collocation set, `enrichedNonlinConvReacLoss` vanishes if and only if the
semilinear convection-diffusion-reaction PDE residual vanishes at every collocation point. -/
theorem enrichedNonlinConvReacLoss_eq_zero_iff {ι : Type*} [Fintype ι] [Nonempty ι] {N₁ : ℕ}
    (ε : ℝ) (f : ℝ → ℝ) (pts : ι → ℝ) (θ : TwoLayerParams N₁) :
    enrichedNonlinConvReacLoss ε f pts θ = 0 ↔
      ∀ i, nonlinConvReacOp ε (enrichedNonlinConvReacPINN ε θ) (pts i) = f (pts i) :=
  NeuralNetwork.physicsLoss_eq_zero_iff (nonlinConvReacOp ε) f pts (enrichedNonlinConvReacPINN ε θ)

/-- Homogeneous Dirichlet boundary loss of `enrichedNonlinConvReacPINN ε θ` vanishes identically on
any boundary sample taking values in $\{0, 1\}$. -/
theorem dirichletBoundaryLoss_enrichedNonlinConvReacPINN_eq_zero {ι_b : Type*} [Fintype ι_b]
    {N₁ : ℕ} (ε : ℝ) {pts_b : ι_b → ℝ} (hb : ∀ j, pts_b j = 0 ∨ pts_b j = 1)
    (θ : TwoLayerParams N₁) :
    NeuralNetwork.dirichletBoundaryLoss (fun _ ↦ (0 : ℝ)) pts_b
      (enrichedNonlinConvReacPINN ε θ) = 0 := by
  rw [enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN]
  exact dirichletBoundaryLoss_enrichedConvDiffPINN_eq_zero ε hb θ

/-- **$\varepsilon$-Uniform Residual Boundedness of the Enriched Two-Layer PINN**: for every
parameter bundle $\theta : \mathrm{TwoLayerParams}\;N_1$ and every $f$ continuous on $[0, 1]$,
there exists a constant $C \ge 0$ independent of $\varepsilon$ such that
$|-\varepsilon \widetilde{u}_{xx}(x;\theta) - \widetilde{u}_x(x;\theta) +
\widetilde{u}(x;\theta)^3 - f(x)| \le C$ for all $\varepsilon \in (0, 1]$ and all
$x \in [0, 1]$. -/
theorem exists_uniform_bound_nonlinConvReac_enriched_residual {N₁ : ℕ} (θ : TwoLayerParams N₁)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ C ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |nonlinConvReacOp ε (enrichedNonlinConvReacPINN ε θ) x - f x| ≤ C := by
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_uniform_bound_convDiff_enriched_residual θ hf
  obtain ⟨B₀, hB₀⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn (contDiff_twoLayerRaw θ).continuous.continuousOn
  let M₀ : ℝ := max 0 B₀
  have hM₀_nn : 0 ≤ M₀ := le_max_left 0 B₀
  refine ⟨C₁ + (M₀ + |twoLayerRaw θ 0|) ^ 3, by positivity, fun ε hε x hx ↦ ?_⟩
  rw [nonlinConvReacOp_eq_convDiffOp_add_cube,
    enrichedNonlinConvReacPINN_eq_enrichedConvDiffPINN]
  have hlin := hC₁ ε hε x hx
  have hx0 : |twoLayerRaw θ x| ≤ M₀ := by
    rw [← Real.norm_eq_abs]; exact (hB₀ x hx).trans (le_max_right 0 B₀)
  have hexp : |twoLayerRaw θ 0 * Real.exp (-x / ε)| ≤ |twoLayerRaw θ 0| := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1) hε.1.le))
  have hxm1 : |x - 1| ≤ 1 := by
    rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1]
  have hu_le : |enrichedConvDiffPINN ε θ x| ≤ M₀ + |twoLayerRaw θ 0| := by
    rw [enrichedConvDiffPINN_apply, abs_mul]
    have hdiff : |twoLayerRaw θ x - twoLayerRaw θ 0 * Real.exp (-x / ε)| ≤
        M₀ + |twoLayerRaw θ 0| := by
      linarith [abs_sub (twoLayerRaw θ x) (twoLayerRaw θ 0 * Real.exp (-x / ε))]
    exact (mul_le_mul hxm1 hdiff (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hcube_le : |(enrichedConvDiffPINN ε θ x) ^ 3| ≤ (M₀ + |twoLayerRaw θ 0|) ^ 3 := by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hu_le 3
  have heq : convDiffOp ε (enrichedConvDiffPINN ε θ) x + (enrichedConvDiffPINN ε θ x) ^ 3 - f x =
      (convDiffOp ε (enrichedConvDiffPINN ε θ) x - f x) + (enrichedConvDiffPINN ε θ x) ^ 3 := by
    ring
  rw [heq]
  exact (abs_add_le _ _).trans (add_le_add hlin hcube_le)

/-- **$\varepsilon$-Uniform $L^2(0, 1)$ Residual Boundedness**: for any parameter bundle
$\theta : \mathrm{TwoLayerParams}\;N_1$ and continuous forcing $f$ on $[0, 1]$, the $L^2(0, 1)$
residual norm
$\|-\varepsilon \widetilde{u}_{xx} - \widetilde{u}_x + \widetilde{u}^3 - f\|_{L^2(0,1)}$
is uniformly bounded for all $\varepsilon \in (0, 1]$. -/
theorem exists_uniform_l2_bound_nonlinConvReac_enriched_residual {N₁ : ℕ} (θ : TwoLayerParams N₁)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    ∃ C ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1,
      l2NormUnit (fun x ↦ nonlinConvReacOp ε (enrichedNonlinConvReacPINN ε θ) x - f x) ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := exists_uniform_bound_nonlinConvReac_enriched_residual θ hf
  refine ⟨C, hC_nn, fun ε hε ↦ ?_⟩
  have hcont_res : ContinuousOn
      (fun x ↦ nonlinConvReacOp ε (enrichedNonlinConvReacPINN ε θ) x - f x) (Set.Icc 0 1) := by
    have hsm := contDiff_enrichedNonlinConvReacPINN ε θ
    have hc2 : Continuous (iteratedDeriv 2 (enrichedNonlinConvReacPINN ε θ)) :=
      hsm.continuous_iteratedDeriv 2 le_top
    have hc1 : Continuous (deriv (enrichedNonlinConvReacPINN ε θ)) :=
      hsm.continuous_deriv le_top
    have hc0 : Continuous (enrichedNonlinConvReacPINN ε θ) := hsm.continuous
    have hfun : (fun x ↦ nonlinConvReacOp ε (enrichedNonlinConvReacPINN ε θ) x - f x) =
        fun x ↦ (-ε * iteratedDeriv 2 (enrichedNonlinConvReacPINN ε θ) x -
          deriv (enrichedNonlinConvReacPINN ε θ) x +
          (enrichedNonlinConvReacPINN ε θ x) ^ 3) - f x :=
      funext fun x ↦ by rw [nonlinConvReacOp_apply]
    rw [hfun]
    exact ((((continuous_const.mul hc2).sub hc1).add (hc0.pow 3)).continuousOn).sub hf
  exact l2NormUnit_le_of_forall_abs_le hcont_res hC_nn fun x hx ↦ hC ε hε x hx

/-- **$\varepsilon$-Uniform Collocation Loss Boundedness**: for any parameter bundle
$\theta : \mathrm{TwoLayerParams}\;N_1$, continuous forcing $f$ on $[0, 1]$, and collocation grid
`pts` contained in $[0, 1]$, `enrichedNonlinConvReacLoss ε f pts θ` is uniformly bounded for all
$\varepsilon \in (0, 1]$. -/
theorem exists_uniform_bound_enrichedNonlinConvReacLoss {ι : Type*} [Fintype ι] {N₁ : ℕ}
    (θ : TwoLayerParams N₁) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {pts : ι → ℝ} (hpts : ∀ i, pts i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ K ≥ 0, ∀ ε ∈ Set.Ioc (0 : ℝ) 1, enrichedNonlinConvReacLoss ε f pts θ ≤ K := by
  obtain ⟨C, hC_nn, hC⟩ := exists_uniform_bound_nonlinConvReac_enriched_residual θ hf
  refine ⟨C ^ 2, sq_nonneg C, fun ε hε ↦ ?_⟩
  rw [enrichedNonlinConvReacLoss_def, NeuralNetwork.physicsLoss_def]
  by_cases hcard : Fintype.card ι = 0
  · rw [hcard, Nat.cast_zero, div_zero]; exact sq_nonneg C
  · have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    rw [div_le_iff₀ hpos]
    calc ∑ i : ι, ‖NeuralNetwork.physicsResidual (nonlinConvReacOp ε) f
          (enrichedNonlinConvReacPINN ε θ) (pts i)‖ ^ 2
        ≤ ∑ _i : ι, C ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [NeuralNetwork.physicsResidual_apply, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hC ε hε (pts i) (hpts i)) 2
      _ = C ^ 2 * (Fintype.card ι : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

end Papers.arxiv_2208_09145
