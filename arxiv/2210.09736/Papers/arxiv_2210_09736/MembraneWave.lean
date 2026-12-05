module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rundong Zhou, Nicolas Grisouard, "Spectral
   solver for Cauchy problems in polar coordinates using discrete Hankel transforms",
   arXiv:2210.09736 (v4), https://arxiv.org/abs/2210.09736. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Papers.arxiv_2210_09736.ErrorAndLaplacian

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# 2-D Circular Membrane Wave Equation and Boundary Convergence Regimes

Formalization of Section 3.1 (`\label{sec:membrane}`) of Rundong Zhou and Nicolas Grisouard,
*Spectral solver for Cauchy problems in polar coordinates using discrete Hankel transforms*
(`arXiv:2210.09736v4`).

## Main declarations

* `membraneWaveTrunc`, `membraneWaveTrunc_unit_circle`, `membraneWaveTrunc_zero`,
  `hasDerivAt_membraneWaveTrunc`, `deriv_membraneWaveTrunc_zero`, `contDiff_membraneWaveTrunc`,
  `membraneWaveTrunc_solves_wave`: truncated spectral solution to the 2-D circular membrane wave
  equation `\partial_t^2 u = c^2 \nabla^2 u` (`\label{eq:wave}`, `\label{eq:membrane_solution}`,
  `\label{eq:membrane_coefficient}`) with Dirichlet boundary vanishing and exact initial data.
* `membraneGaussianCore`, `membraneInitialDisp`, `membraneGaussianCore_origin`,
  `membraneGaussianCore_perp`, `membraneInitialDisp_linear_vanishes_zero`, `bumpPrefactor`,
  `iteratedDeriv_bumpPrefactor_one`, `membraneInitialDisp_bump_vanishes_all_orders`,
  `membraneInitialDisp_const_one`, `membraneTotalError`: two-Gaussian membrane test profile
  (`\label{eq:membrane_initial}`), boundary vanishing orders (`p = 0`, `p = ∞`, and Dirichlet
  failure), and total area error.

## Source correspondence

* `sections/example.tex` (`\label{sec:membrane}`, `\label{eq:wave}`,
  `\label{eq:membrane_solution}`, `\label{eq:membrane_coefficient}`, `\label{eq:membrane_initial}`).

## Axioms

All declarations are proved from standard Lean axioms.
-/

public section
noncomputable section

open Filter Set MeasureTheory
open scoped Real Topology ContDiff Laplacian InnerProductSpace

namespace Papers.arxiv_2210_09736

/-! ### 1. 2-D Circular Membrane Wave Equation -/

/-- Truncated spectral solution
`u_{M, N}(z, t) = ∑_{q = -M}^M ∑_{j = 1}^N`
`[a_{q, j} cos(c k_{q, j} t) + (b_{q, j} / (c k_{q, j})) sin(c k_{q, j} t)] Φ_{q, j}(z)`
to the 2-D circular membrane wave equation (`\label{eq:membrane_solution}`). -/
@[expose] def membraneWaveTrunc (M N : ℕ) (a b : ℤ → ℕ → ℂ) (c t : ℝ) (z : ℂ) : ℂ :=
  ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
    ∑ j ∈ Finset.Icc 1 N,
      (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
        (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
          Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
        diskEigenmode q j z

/-- Unapplied definition of `membraneWaveTrunc`. -/
theorem membraneWaveTrunc_def :
    membraneWaveTrunc = fun (M N : ℕ) (a b : ℤ → ℕ → ℂ) (c t : ℝ) (z : ℂ) ↦
      ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            diskEigenmode q j z :=
  rfl

/-- Evaluation of `membraneWaveTrunc`. -/
@[simp]
theorem membraneWaveTrunc_apply (M N : ℕ) (a b : ℤ → ℕ → ℂ) (c t : ℝ) (z : ℂ) :
    membraneWaveTrunc M N a b c t z =
      ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            diskEigenmode q j z :=
  rfl

/-- Homogeneous Dirichlet boundary condition `membraneWaveTrunc M N a b c t z = 0` on `‖z‖ = 1`
(`\label{sec:membrane}`). -/
theorem membraneWaveTrunc_unit_circle (M N : ℕ) (a b : ℤ → ℕ → ℂ) (c t : ℝ)
    {z : ℂ} (hz : ‖z‖ = 1) :
    membraneWaveTrunc M N a b c t z = 0 := by
  rw [membraneWaveTrunc_apply]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
  rw [diskEigenmode_unit_circle q (Finset.mem_Icc.mp hj).1 hz, mul_zero]

/-- Initial displacement identity at `t = 0`:
`u_{M, N}(z, 0) = ∑_{q = -M}^M ∑_{j = 1}^N a_{q, j} Φ_{q, j}(z)`
(`\label{eq:membrane_coefficient}`). -/
theorem membraneWaveTrunc_zero (M N : ℕ) (a b : ℤ → ℕ → ℂ) (c : ℝ) (z : ℂ) :
    membraneWaveTrunc M N a b c 0 z =
      ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N, a q j * diskEigenmode q j z := by
  rw [membraneWaveTrunc_apply]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma hasDerivAt_finset_sum_wave {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (f' : ι → ℂ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun u : ℝ ↦ ∑ i ∈ s, f i u) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℂ)
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma membrane_mode_hasDerivAt {c : ℝ} (hc : c ≠ 0) (q : ℤ) {j : ℕ} (hj : 1 ≤ j)
    (a b : ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        a * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (s : ℂ)) +
          (b / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
            Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (s : ℂ)))
      (-a * ((c : ℂ) * (besselZeroAbs q j : ℂ)) *
          Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
        b * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) t := by
  set om : ℂ := (c : ℂ) * (besselZeroAbs q j : ℂ)
  have hom : om ≠ 0 := by
    have hk : 0 < besselZeroAbs q j := Real.besselJNatZero_pos q.natAbs hj
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hc) (Complex.ofReal_ne_zero.mpr hk.ne')
  have hlin : HasDerivAt (fun s : ℝ ↦ om * (s : ℂ)) om t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul om
  have hcos : HasDerivAt (fun s : ℝ ↦ Complex.cos (om * (s : ℂ)))
      (-Complex.sin (om * (t : ℂ)) * om) t :=
    ((Complex.hasDerivAt_cos (om * (t : ℂ))).scomp (g₁ := Complex.cos) t hlin).congr_deriv
      (by simp [smul_eq_mul]; ring)
  have hsin : HasDerivAt (fun s : ℝ ↦ Complex.sin (om * (s : ℂ)))
      (Complex.cos (om * (t : ℂ)) * om) t :=
    ((Complex.hasDerivAt_sin (om * (t : ℂ))).scomp (g₁ := Complex.sin) t hlin).congr_deriv
      (by simp [smul_eq_mul]; ring)
  refine ((hcos.const_mul a).add (hsin.const_mul (b / om))).congr_deriv ?_
  have hdiv : (b / om) * (Complex.cos (om * (t : ℂ)) * om) =
      b * Complex.cos (om * (t : ℂ)) := by
    field_simp [hom]
  rw [hdiv]
  ring

/-- Exact first time derivative `\partial_t u_{M, N}(z, t)` of the spectral membrane solution
for nonzero wave speed `c ≠ 0` (`\label{eq:membrane_solution}`). -/
theorem hasDerivAt_membraneWaveTrunc (M N : ℕ) (a b : ℤ → ℕ → ℂ) {c : ℝ} (hc : c ≠ 0)
    (t : ℝ) (z : ℂ) :
    HasDerivAt (fun s ↦ membraneWaveTrunc M N a b c s z)
      (∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          (-a q j * ((c : ℂ) * (besselZeroAbs q j : ℂ)) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            b q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            diskEigenmode q j z) t := by
  have hrew : (fun s : ℝ ↦ membraneWaveTrunc M N a b c s z) =
      fun s : ℝ ↦ ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (s : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (s : ℂ))) *
            diskEigenmode q j z :=
    funext fun s ↦ membraneWaveTrunc_apply M N a b c s z
  rw [hrew]
  refine hasDerivAt_finset_sum_wave _ _ _ t fun q _ ↦ ?_
  refine hasDerivAt_finset_sum_wave _ _ _ t fun j hj ↦ ?_
  exact (membrane_mode_hasDerivAt hc q (Finset.mem_Icc.mp hj).1 (a q j) (b q j) t).mul_const
    (diskEigenmode q j z)

/-- Initial velocity identity at `t = 0`:
`\partial_t u_{M, N}(z, 0) = ∑_{q = -M}^M ∑_{j = 1}^N b_{q, j} Φ_{q, j}(z)`
(`\label{eq:membrane_coefficient}`). -/
theorem deriv_membraneWaveTrunc_zero (M N : ℕ) (a b : ℤ → ℕ → ℂ) {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    deriv (fun s ↦ membraneWaveTrunc M N a b c s z) 0 =
      ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N, b q j * diskEigenmode q j z := by
  rw [(hasDerivAt_membraneWaveTrunc M N a b hc 0 z).deriv]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp

private lemma contDiff_finset_sum_mem {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (fun z : ℂ ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [contDiff_const]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- Global `C^∞` spatial smoothness of `membraneWaveTrunc M N a b c t` on `ℂ`. -/
@[fun_prop]
theorem contDiff_membraneWaveTrunc (M N : ℕ) (a b : ℤ → ℕ → ℂ) (c t : ℝ) :
    ContDiff ℝ ∞ (membraneWaveTrunc M N a b c t) := by
  rw [membraneWaveTrunc_def]
  refine contDiff_finset_sum_mem _ _ fun q _ ↦ contDiff_finset_sum_mem _ _ fun j _ ↦ ?_
  exact contDiff_const.mul (contDiff_diskEigenmode q j)

/-- Exact 2-D circular wave PDE `\partial_t^2 u_{M, N}(z, t) = c^2 \nabla^2 u_{M, N}(z, t)`
for nonzero wave speed `c ≠ 0` (`\label{eq:wave}`, `\label{eq:membrane_solution}`). -/
theorem membraneWaveTrunc_solves_wave (M N : ℕ) (a b : ℤ → ℕ → ℂ) {c : ℝ} (hc : c ≠ 0)
    (t : ℝ) (z : ℂ) :
    deriv (deriv (fun s ↦ membraneWaveTrunc M N a b c s z)) t =
      (c : ℂ) ^ 2 * Δ (membraneWaveTrunc M N a b c t) z := by
  have hd1_eq : deriv (fun s ↦ membraneWaveTrunc M N a b c s z) =
      fun s : ℝ ↦ ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          (-a q j * ((c : ℂ) * (besselZeroAbs q j : ℂ)) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (s : ℂ)) +
            b q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (s : ℂ))) *
            diskEigenmode q j z :=
    funext fun s ↦ (hasDerivAt_membraneWaveTrunc M N a b hc s z).deriv
  have hd2 : HasDerivAt (deriv (fun s ↦ membraneWaveTrunc M N a b c s z))
      (∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          (-a q j * ((c : ℂ) * (besselZeroAbs q j : ℂ)) ^ 2 *
              Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) -
            b q j * ((c : ℂ) * (besselZeroAbs q j : ℂ)) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            diskEigenmode q j z) t := by
    rw [hd1_eq]
    refine hasDerivAt_finset_sum_wave _ _ _ t fun q _ ↦ ?_
    refine hasDerivAt_finset_sum_wave _ _ _ t fun j _ ↦ ?_
    set om : ℂ := (c : ℂ) * (besselZeroAbs q j : ℂ)
    have hlin : HasDerivAt (fun s : ℝ ↦ om * (s : ℂ)) om t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul om
    have hsin : HasDerivAt (fun s : ℝ ↦ Complex.sin (om * (s : ℂ)))
        (Complex.cos (om * (t : ℂ)) * om) t :=
      ((Complex.hasDerivAt_sin (om * (t : ℂ))).scomp (g₁ := Complex.sin) t hlin).congr_deriv
        (by simp [smul_eq_mul]; ring)
    have hcos : HasDerivAt (fun s : ℝ ↦ Complex.cos (om * (s : ℂ)))
        (-Complex.sin (om * (t : ℂ)) * om) t :=
      ((Complex.hasDerivAt_cos (om * (t : ℂ))).scomp (g₁ := Complex.cos) t hlin).congr_deriv
        (by simp [smul_eq_mul]; ring)
    have hmode := ((hsin.const_mul (-a q j * om)).add (hcos.const_mul (b q j))).mul_const
      (diskEigenmode q j z)
    refine hmode.congr_deriv ?_
    ring
  have h2le : (2 : WithTop ℕ∞) ≤ ∞ := by norm_num
  have hlap : Δ (membraneWaveTrunc M N a b c t) z =
      ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ j ∈ Finset.Icc 1 N,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            (-((besselZeroAbs q j : ℂ) ^ 2) * diskEigenmode q j z) := by
    have hrew : membraneWaveTrunc M N a b c t =
        fun w : ℂ ↦ ∑ q ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ∑ j ∈ Finset.Icc 1 N,
            (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
              (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
                Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
              diskEigenmode q j w :=
      funext fun w ↦ membraneWaveTrunc_apply M N a b c t w
    rw [hrew]
    have hsum1 : ∀ (s : Finset ℤ) (w : ℂ),
        Δ (fun u : ℂ ↦ ∑ q ∈ s, ∑ j ∈ Finset.Icc 1 N,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            diskEigenmode q j u) w =
        ∑ q ∈ s, Δ (fun u : ℂ ↦ ∑ j ∈ Finset.Icc 1 N,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            diskEigenmode q j u) w := by
      intro s w
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact congrFun InnerProductSpace.laplacian_const w
      | @insert q s hq ih =>
        have hsplit : (fun u : ℂ ↦ ∑ m ∈ insert q s, ∑ j ∈ Finset.Icc 1 N,
              (a m j * Complex.cos ((c : ℂ) * (besselZeroAbs m j : ℂ) * (t : ℂ)) +
                (b m j / ((c : ℂ) * (besselZeroAbs m j : ℂ))) *
                  Complex.sin ((c : ℂ) * (besselZeroAbs m j : ℂ) * (t : ℂ))) *
                diskEigenmode m j u) =
            (fun u : ℂ ↦ ∑ j ∈ Finset.Icc 1 N,
              (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
                (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
                  Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
                diskEigenmode q j u) +
            (fun u : ℂ ↦ ∑ m ∈ s, ∑ j ∈ Finset.Icc 1 N,
              (a m j * Complex.cos ((c : ℂ) * (besselZeroAbs m j : ℂ) * (t : ℂ)) +
                (b m j / ((c : ℂ) * (besselZeroAbs m j : ℂ))) *
                  Complex.sin ((c : ℂ) * (besselZeroAbs m j : ℂ) * (t : ℂ))) *
                diskEigenmode m j u) :=
          funext fun u ↦ Finset.sum_insert hq
        have hcd1 : ContDiff ℝ ∞ (fun u : ℂ ↦ ∑ j ∈ Finset.Icc 1 N,
            (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
              (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
                Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
              diskEigenmode q j u) :=
          contDiff_finset_sum_mem _ _ fun j _ ↦ contDiff_const.mul (contDiff_diskEigenmode q j)
        have hcd2 : ContDiff ℝ ∞ (fun u : ℂ ↦ ∑ m ∈ s, ∑ j ∈ Finset.Icc 1 N,
            (a m j * Complex.cos ((c : ℂ) * (besselZeroAbs m j : ℂ) * (t : ℂ)) +
              (b m j / ((c : ℂ) * (besselZeroAbs m j : ℂ))) *
                Complex.sin ((c : ℂ) * (besselZeroAbs m j : ℂ) * (t : ℂ))) *
              diskEigenmode m j u) :=
          contDiff_finset_sum_mem _ _ fun m _ ↦
            contDiff_finset_sum_mem _ _ fun j _ ↦ contDiff_const.mul (contDiff_diskEigenmode m j)
        rw [hsplit, (hcd1.contDiffAt.of_le h2le).laplacian_add (hcd2.contDiffAt.of_le h2le), ih,
          Finset.sum_insert hq]
    rw [hsum1]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hsum2 : ∀ (tset : Finset ℕ) (w : ℂ),
        Δ (fun u : ℂ ↦ ∑ j ∈ tset,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            diskEigenmode q j u) w =
        ∑ j ∈ tset,
          (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
            (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
              Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
            (-((besselZeroAbs q j : ℂ) ^ 2) * diskEigenmode q j w) := by
      intro tset w
      induction tset using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact congrFun InnerProductSpace.laplacian_const w
      | @insert j tset hj ih =>
        have hsplit : (fun u : ℂ ↦ ∑ k ∈ insert j tset,
              (a q k * Complex.cos ((c : ℂ) * (besselZeroAbs q k : ℂ) * (t : ℂ)) +
                (b q k / ((c : ℂ) * (besselZeroAbs q k : ℂ))) *
                  Complex.sin ((c : ℂ) * (besselZeroAbs q k : ℂ) * (t : ℂ))) *
                diskEigenmode q k u) =
            (fun u : ℂ ↦
              (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
                (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
                  Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
                diskEigenmode q j u) +
            (fun u : ℂ ↦ ∑ k ∈ tset,
              (a q k * Complex.cos ((c : ℂ) * (besselZeroAbs q k : ℂ) * (t : ℂ)) +
                (b q k / ((c : ℂ) * (besselZeroAbs q k : ℂ))) *
                  Complex.sin ((c : ℂ) * (besselZeroAbs q k : ℂ) * (t : ℂ))) *
                diskEigenmode q k u) :=
          funext fun u ↦ Finset.sum_insert hj
        have hcd1 : ContDiff ℝ ∞ (fun u : ℂ ↦
            (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
              (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
                Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
              diskEigenmode q j u) :=
          contDiff_const.mul (contDiff_diskEigenmode q j)
        have hcd2 : ContDiff ℝ ∞ (fun u : ℂ ↦ ∑ k ∈ tset,
            (a q k * Complex.cos ((c : ℂ) * (besselZeroAbs q k : ℂ) * (t : ℂ)) +
              (b q k / ((c : ℂ) * (besselZeroAbs q k : ℂ))) *
                Complex.sin ((c : ℂ) * (besselZeroAbs q k : ℂ) * (t : ℂ))) *
              diskEigenmode q k u) :=
          contDiff_finset_sum_mem _ _ fun k _ ↦ contDiff_const.mul (contDiff_diskEigenmode q k)
        have hsmul : (fun u : ℂ ↦
            (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
              (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
                Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) *
              diskEigenmode q j u) =
            (a q j * Complex.cos ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ)) +
              (b q j / ((c : ℂ) * (besselZeroAbs q j : ℂ))) *
                Complex.sin ((c : ℂ) * (besselZeroAbs q j : ℂ) * (t : ℂ))) •
              diskEigenmode q j :=
          funext fun _ ↦ rfl
        rw [hsplit, (hcd1.contDiffAt.of_le h2le).laplacian_add (hcd2.contDiffAt.of_le h2le), ih,
          Finset.sum_insert hj, hsmul,
          InnerProductSpace.laplacian_smul _ ((contDiff_diskEigenmode q j).contDiffAt.of_le h2le),
          laplacian_diskEigenmode]
        rfl
    exact hsum2 _ z
  rw [hd2.deriv, hlap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hk_ne : (besselZeroAbs q j : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.besselJNatZero_pos q.natAbs (Finset.mem_Icc.mp hj).1).ne'
  field_simp [hc_ne, hk_ne]
  ring

/-! ### 2. Two-Gaussian Membrane Initial Displacement and Boundary Orders -/

/-- Two off-centered Gaussian difference
`exp(-15 (r^2 + r_0^2 - 2 r r_0 cos(θ - θ_0))) - exp(-15 (r^2 + r_1^2 - 2 r r_1 cos(θ - θ_1)))`
(`\label{eq:membrane_initial}`). -/
@[expose] def membraneGaussianCore (r₀ θ₀ r₁ θ₁ r θ : ℝ) : ℝ :=
  Real.exp (-15 * (r ^ 2 + r₀ ^ 2 - 2 * r * r₀ * Real.cos (θ - θ₀))) -
    Real.exp (-15 * (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁)))

/-- Unapplied definition of `membraneGaussianCore`. -/
theorem membraneGaussianCore_def :
    membraneGaussianCore = fun (r₀ θ₀ r₁ θ₁ r θ : ℝ) ↦
      Real.exp (-15 * (r ^ 2 + r₀ ^ 2 - 2 * r * r₀ * Real.cos (θ - θ₀))) -
        Real.exp (-15 * (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁))) :=
  rfl

/-- Evaluation of `membraneGaussianCore`. -/
@[simp]
theorem membraneGaussianCore_apply (r₀ θ₀ r₁ θ₁ r θ : ℝ) :
    membraneGaussianCore r₀ θ₀ r₁ θ₁ r θ =
      Real.exp (-15 * (r ^ 2 + r₀ ^ 2 - 2 * r * r₀ * Real.cos (θ - θ₀))) -
        Real.exp (-15 * (r ^ 2 + r₁ ^ 2 - 2 * r * r₁ * Real.cos (θ - θ₁))) :=
  rfl

/-- Membrane initial displacement `u|_{t=0} = α(r) * membraneGaussianCore r₀ θ₀ r₁ θ₁ r θ`
(`\label{eq:membrane_initial}`). -/
@[expose] def membraneInitialDisp (α : ℝ → ℝ) (r₀ θ₀ r₁ θ₁ r θ : ℝ) : ℝ :=
  α r * membraneGaussianCore r₀ θ₀ r₁ θ₁ r θ

/-- Unapplied definition of `membraneInitialDisp`. -/
theorem membraneInitialDisp_def :
    membraneInitialDisp = fun (α : ℝ → ℝ) (r₀ θ₀ r₁ θ₁ r θ : ℝ) ↦
      α r * membraneGaussianCore r₀ θ₀ r₁ θ₁ r θ :=
  rfl

/-- Evaluation of `membraneInitialDisp`. -/
@[simp]
theorem membraneInitialDisp_apply (α : ℝ → ℝ) (r₀ θ₀ r₁ θ₁ r θ : ℝ) :
    membraneInitialDisp α r₀ θ₀ r₁ θ₁ r θ = α r * membraneGaussianCore r₀ θ₀ r₁ θ₁ r θ :=
  rfl

/-- For symmetric centers `r₀ = r₁`, the two-Gaussian core vanishes at the disk center `r = 0`. -/
theorem membraneGaussianCore_origin (r₀ θ₀ θ₁ θ : ℝ) :
    membraneGaussianCore r₀ θ₀ r₀ θ₁ 0 θ = 0 := by
  simp [membraneGaussianCore]

/-- For antipodal symmetric peaks `r₁ = r₀` and `θ₁ = θ₀ + π`, the two-Gaussian core vanishes
along the perpendicular symmetry diameter `θ = θ₀ + π / 2`. -/
theorem membraneGaussianCore_perp (r₀ θ₀ r : ℝ) :
    membraneGaussianCore r₀ θ₀ r₀ (θ₀ + Real.pi) r (θ₀ + Real.pi / 2) = 0 := by
  rw [membraneGaussianCore_apply]
  have h1 : θ₀ + Real.pi / 2 - θ₀ = Real.pi / 2 := by ring
  have h2 : θ₀ + Real.pi / 2 - (θ₀ + Real.pi) = -(Real.pi / 2) := by ring
  rw [h1, h2, Real.cos_neg, Real.cos_pi_div_two]
  ring

/-- For prefactor `α(r) = 1 - r`, `membraneInitialDisp` vanishes at `r = 1` (`p = 0` in
`\label{eq:p}`). -/
theorem membraneInitialDisp_linear_vanishes_zero (r₀ θ₀ r₁ θ₁ θ : ℝ) :
    VanishesToOrderAtOne 0 (fun r ↦ membraneInitialDisp (fun s ↦ 1 - s) r₀ θ₀ r₁ θ₁ r θ) := by
  intro m hm
  have hm0 : m = 0 := Nat.eq_zero_of_le_zero hm
  subst hm0
  simp [iteratedDeriv_zero]

/-- For prefactor `α(r) = 1`, `membraneInitialDisp` fails the homogeneous Dirichlet boundary
condition at `r = 1` whenever `membraneGaussianCore r₀ θ₀ r₁ θ₁ 1 θ ≠ 0`
(`\label{sec:membrane}`). -/
theorem membraneInitialDisp_const_one {r₀ θ₀ r₁ θ₁ θ : ℝ}
    (hcore : membraneGaussianCore r₀ θ₀ r₁ θ₁ 1 θ ≠ 0) :
    membraneInitialDisp (fun _ ↦ 1) r₀ θ₀ r₁ θ₁ 1 θ ≠ 0 := by
  simpa using hcore

/-- Smooth radial bump prefactor `α(r) = exp(-(1 - r^2)^{-1})` for `|r| < 1` and `0` for `|r| ≥ 1`
(`\label{sec:membrane}`). -/
@[expose] def bumpPrefactor (r : ℝ) : ℝ :=
  expNegInvGlue (1 - r ^ 2)

/-- Unapplied definition of `bumpPrefactor`. -/
theorem bumpPrefactor_def :
    bumpPrefactor = fun r : ℝ ↦ expNegInvGlue (1 - r ^ 2) :=
  rfl

/-- Evaluation of `bumpPrefactor`. -/
@[simp]
theorem bumpPrefactor_apply (r : ℝ) :
    bumpPrefactor r = expNegInvGlue (1 - r ^ 2) :=
  rfl

/-- Inside the open unit interval `|r| < 1`, `bumpPrefactor r = exp(-(1 - r^2)^{-1})`. -/
theorem bumpPrefactor_eq_exp {r : ℝ} (hr : |r| < 1) :
    bumpPrefactor r = Real.exp (-(1 - r ^ 2)⁻¹) := by
  rw [bumpPrefactor_apply]
  have habs := abs_lt.mp hr
  have hpos : 0 < 1 - r ^ 2 := by nlinarith
  rw [expNegInvGlue]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hpos (not_lt.mpr h)

/-- For `1 ≤ |r|`, `bumpPrefactor r = 0`. -/
theorem bumpPrefactor_eq_zero {r : ℝ} (hr : 1 ≤ |r|) :
    bumpPrefactor r = 0 := by
  rw [bumpPrefactor_apply]
  have hle : 1 - r ^ 2 ≤ 0 := by
    rcases le_abs.mp hr with h1 | h2 <;> nlinarith
  exact expNegInvGlue.zero_of_nonpos hle

/-- Global `C^∞` smoothness of `bumpPrefactor` on `ℝ`. -/
@[fun_prop]
theorem contDiff_bumpPrefactor : ContDiff ℝ ∞ bumpPrefactor := by
  rw [bumpPrefactor_def]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma iteratedDeriv_eq_zero_at_one_of_contDiff_of_Ioi {f : ℝ → ℝ}
    (hf_cd : ContDiff ℝ ∞ f) (hf_zero : ∀ r : ℝ, 1 < r → f r = 0) (m : ℕ) :
    iteratedDeriv m f 1 = 0 := by
  have hcont : Continuous (iteratedDeriv m f) :=
    hf_cd.continuous_iteratedDeriv m (by simp)
  have hlim_zero : Tendsto (iteratedDeriv m f) (𝓝[>] (1 : ℝ)) (𝓝 0) := by
    have hev : iteratedDeriv m f =ᶠ[𝓝[>] (1 : ℝ)] 0 := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hnhds : f =ᶠ[𝓝 r] 0 := by
        filter_upwards [Ioi_mem_nhds hr] with y hy
        exact hf_zero y hy
      rw [hnhds.iteratedDeriv_eq m]
      simp
    exact tendsto_const_nhds.congr' hev.symm
  have hlim_val : Tendsto (iteratedDeriv m f) (𝓝[>] (1 : ℝ)) (𝓝 (iteratedDeriv m f 1)) :=
    hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hlim_val hlim_zero

/-- All derivatives of `bumpPrefactor` vanish at `r = 1` (`p = ∞` in `\label{sec:membrane}`). -/
theorem iteratedDeriv_bumpPrefactor_one (m : ℕ) :
    iteratedDeriv m bumpPrefactor 1 = 0 :=
  iteratedDeriv_eq_zero_at_one_of_contDiff_of_Ioi contDiff_bumpPrefactor
    (fun r hr ↦ bumpPrefactor_eq_zero (hr.le.trans (le_abs_self r))) m

/-- With `bumpPrefactor`, `membraneInitialDisp` vanishes to every finite order `p` at `r = 1`
(`p = ∞` in `\label{sec:membrane}`). -/
theorem membraneInitialDisp_bump_vanishes_all_orders (r₀ θ₀ r₁ θ₁ θ : ℝ) (p : ℕ) :
    VanishesToOrderAtOne p (fun r ↦ membraneInitialDisp bumpPrefactor r₀ θ₀ r₁ θ₁ r θ) := by
  intro m _
  have hcd : ContDiff ℝ ∞ (fun r ↦ membraneInitialDisp bumpPrefactor r₀ θ₀ r₁ θ₁ r θ) := by
    have hcore : ContDiff ℝ ∞ (fun r ↦ membraneGaussianCore r₀ θ₀ r₁ θ₁ r θ) := by
      rw [membraneGaussianCore_def]
      fun_prop
    exact contDiff_bumpPrefactor.mul hcore
  refine iteratedDeriv_eq_zero_at_one_of_contDiff_of_Ioi hcd (fun r hr ↦ ?_) m
  rw [membraneInitialDisp_apply, bumpPrefactor_eq_zero (hr.le.trans (le_abs_self r)), zero_mul]

/-- Normalized integrated area error
`E_tot = ∫_{B_1(0)} ‖u_transformed(z) - u(z)‖ / (π u_max) d𝐚`
(`\label{sec:membrane}`). -/
@[expose] def membraneTotalError (u uTrans : ℂ → ℂ) (uMax : ℝ) : ℝ :=
  ∫ z in Metric.ball (0 : ℂ) 1, ‖uTrans z - u z‖ / (Real.pi * uMax)

/-- Unapplied definition of `membraneTotalError`. -/
theorem membraneTotalError_def :
    membraneTotalError = fun (u uTrans : ℂ → ℂ) (uMax : ℝ) ↦
      ∫ z in Metric.ball (0 : ℂ) 1, ‖uTrans z - u z‖ / (Real.pi * uMax) :=
  rfl

/-- Evaluation of `membraneTotalError`. -/
@[simp]
theorem membraneTotalError_apply (u uTrans : ℂ → ℂ) (uMax : ℝ) :
    membraneTotalError u uTrans uMax =
      ∫ z in Metric.ball (0 : ℂ) 1, ‖uTrans z - u z‖ / (Real.pi * uMax) :=
  rfl

/-- Nonnegativity of `membraneTotalError` when `0 ≤ uMax`. -/
theorem membraneTotalError_nonneg (u uTrans : ℂ → ℂ) {uMax : ℝ} (hu : 0 ≤ uMax) :
    0 ≤ membraneTotalError u uTrans uMax := by
  rw [membraneTotalError_apply]
  refine MeasureTheory.integral_nonneg fun z ↦ div_nonneg (norm_nonneg _) ?_
  exact mul_nonneg Real.pi_nonneg hu

end Papers.arxiv_2210_09736

end
