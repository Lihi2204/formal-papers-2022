module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Mathematical Formulation, Nondimensionalization, and ERA Kernel for Bi-Stable PWAs

This module formalizes Section 2 (governing Cummins and RL-circuit equations, Ogilvie radiation
kernel, Haskind wave-excitation relation, and Eigensystem Realization Algorithm state-space
kernel), Section 3.1 (nondimensionalization and intra-well coordinate shift), and the supporting
bi-stable potential-well geometry for Section 5.1 of Khasawneh and Daqaq (arXiv:2202.00351).

## Main declarations

* **Governing Cummins + RL circuit ODE**: `IsCumminsSol`, `isCumminsSol_def`, `isCumminsSol_iff`,
  `isCumminsSol_iff_deriv`.
* **Ogilvie radiation kernel and Riemann discretization**: `ogilvieKernel`, `ogilvieKernel_def`,
  `ogilvieKernel_apply`, `ogilvieKernel_zero`, `integrableOn_ogilvieIntegrand`,
  `abs_ogilvieKernel_le_of_nonneg`, `abs_ogilvieKernel_le_zero`, `ogilvieRiemannSum`,
  `ogilvieRiemannSum_def`, `ogilvieRiemannSum_apply`, `tendsto_ogilvieRiemannSum`,
  `tendsto_ogilvieRiemannSum_of_continuous`, `tendsto_ogilvieTruncated_atTop`.
* **Haskind excitation relation**: `haskindForceAmp`, `haskindForceAmp_def`,
  `haskindForceAmp_apply`, `dimlessHaskindForceAmp`, `dimlessHaskindForceAmp_def`,
  `dimlessHaskindForceAmp_apply`, `haskindForceAmp_div_eq_dimlessHaskindForceAmp`.
* **Nondimensional governing equations**: `IsDimlessAbsorberSol`, `isDimlessAbsorberSol_def`,
  `isDimlessAbsorberSol_iff`, `isCumminsSol_iff_isDimlessAbsorberSol`,
  `isCumminsSol_iff_isDimlessAbsorberSol_sqrtKernel`,
  `isCumminsSol_haskind_iff_isDimlessAbsorberSol`.
* **Bi-stable potential energy and well geometry**: `bistablePotential`, `bistablePotential_def`,
  `bistablePotential_apply`, `hasDerivAt_bistablePotential`, `deriv_bistablePotential`,
  `bistablePotential_criticalPoints_iff`, `bistablePotential_eq_min_add_sq`,
  `bistablePotential_at_pos_equilibrium`, `bistablePotential_at_neg_equilibrium`,
  `bistablePotential_ge_min`, `bistablePotential_strict_lt_of_ne_equilibria`,
  `isLocalMin_bistablePotential_pos_equilibrium`, `isLocalMin_bistablePotential_neg_equilibrium`,
  `bistablePotential_barrier_eq`, `strictAntiOn_potentialBarrierDepth`,
  `strictAntiOn_wellSeparation`.
* **Shifted intra-well equation**: `IsIntraWellSol`, `isIntraWellSol_def`, `isIntraWellSol_iff`,
  `convolution_shift_invariant`, `isDimlessAbsorberSol_sub_iff_isIntraWellSol`,
  `isDimlessAbsorberSol_add_iff_isIntraWellSol`.
* **State-space Duhamel representation**: `stateSpaceOutput_eq_duhamel_integral`.
* **Exact 3×3 ERA state-space kernel**: `eraBaseMatrix`, `eraBaseMatrix_def`, `eraMatrix`,
  `eraMatrix_def`, `eraMatrix_apply`, `eraB`, `eraB_def`, `eraC`, `eraC_def`,
  `eraBaseMatrix_charpoly`, `eraShiftMatrix_pow_three`,
  `eraExp`, `eraExp_def`, `eraExp_zero`, `hasDerivAt_eraExp`, `exp_smul_eraMatrix`,
  `eraKernelExact`, `eraKernelExact_def`, `eraKernelExact_apply`,
  `eraC_dotProduct_exp_eraMatrix_mulVec_eraB`, `eraKernelExact_eq`,
  `eraKernelTable1`, `eraKernelTable1_def`, `eraKernelTable1_apply`,
  `abs_eraKernelExact_sub_eraKernelTable1_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2202.00351`):
* `\label{eq:Commins}` (`\label{eq:Subeq1}`, `\label{eq:Subeq2}`): `IsCumminsSol`,
  `isCumminsSol_iff_deriv`.
* `\label{eq:Ogilive int}` and `\label{eq:ogilvie}`: `ogilvieKernel`, `ogilvieKernel_zero`,
  `abs_ogilvieKernel_le_of_nonneg`, `ogilvieRiemannSum`, `tendsto_ogilvieRiemannSum`,
  `tendsto_ogilvieTruncated_atTop`.
* `\label{eq:Haskind}`: `haskindForceAmp`, `dimlessHaskindForceAmp`,
  `haskindForceAmp_div_eq_dimlessHaskindForceAmp`.
* `\label{eq:state-space output}`, `\label{state-space}`, `\label{eq:h(t)=CexpAB}`,
  `\label{eq:state-transition}`, `\label{eq:h(t) analytical}`, and `\label{Table:h(t) constants}`:
  `stateSpaceOutput_eq_duhamel_integral`, `eraBaseMatrix`, `eraMatrix`, `eraB`, `eraC`,
  `eraBaseMatrix_charpoly`, `eraExp`, `exp_smul_eraMatrix`,
  `eraKernelExact`, `eraKernelExact_eq`, `eraKernelTable1`,
  `abs_eraKernelExact_sub_eraKernelTable1_le`.
* `\label{eq:ComminsWN}`: `IsDimlessAbsorberSol`, `isCumminsSol_iff_isDimlessAbsorberSol`,
  `isCumminsSol_haskind_iff_isDimlessAbsorberSol`.
* `\label{eq:Commins intra-well}`: `bistablePotential`, `IsIntraWellSol`,
  `convolution_shift_invariant`, `isDimlessAbsorberSol_sub_iff_isIntraWellSol`,
  `isDimlessAbsorberSol_add_iff_isIntraWellSol`.
-/

@[expose] public section

open Filter MeasureTheory Polynomial Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_00351

/-! ### 1. Governing Cummins and RL Circuit Equations -/

section GoverningODE

/-- Classical global solution `(y, V_L)` of the coupled Cummins heave-motion and RL harvesting
circuit equations:
`(m + mInf) * y''(t) + ∫₀ᵗ h(t - τ) * y'(τ) dτ + c * y'(t) + (kHys - k1) * y(t) + k3 * y(t)^3`
`= fWave * cos(ω * t)` and `V_L'(t) + (R_L / L) * V_L(t) = α * y'(t)`. -/
def IsCumminsSol (m mInf c kHys k1 k3 fWave ω R_L L α : ℝ) (h y V_L : ℝ → ℝ) : Prop :=
  ∃ y' y'' V_L' : ℝ → ℝ,
    (∀ t : ℝ, HasDerivAt y (y' t) t) ∧
    (∀ t : ℝ, HasDerivAt y' (y'' t) t) ∧
    (∀ t : ℝ, HasDerivAt V_L (V_L' t) t) ∧
    ∀ t : ℝ,
      (m + mInf) * y'' t + (∫ τ in (0 : ℝ)..t, h (t - τ) * y' τ) +
        c * y' t + (kHys - k1) * y t + k3 * (y t) ^ 3 = fWave * Real.cos (ω * t) ∧
      V_L' t + (R_L / L) * V_L t = α * y' t

/-- Definitional unfolding of `IsCumminsSol`. -/
theorem isCumminsSol_def :
    IsCumminsSol = fun (m mInf c kHys k1 k3 fWave ω R_L L α : ℝ) (h y V_L : ℝ → ℝ) ↦
      ∃ y' y'' V_L' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt y (y' t) t) ∧
        (∀ t : ℝ, HasDerivAt y' (y'' t) t) ∧
        (∀ t : ℝ, HasDerivAt V_L (V_L' t) t) ∧
        ∀ t : ℝ,
          (m + mInf) * y'' t + (∫ τ in (0 : ℝ)..t, h (t - τ) * y' τ) +
            c * y' t + (kHys - k1) * y t + k3 * (y t) ^ 3 = fWave * Real.cos (ω * t) ∧
          V_L' t + (R_L / L) * V_L t = α * y' t := rfl

/-- Characterization of `IsCumminsSol`. -/
@[simp, grind =]
theorem isCumminsSol_iff (m mInf c kHys k1 k3 fWave ω R_L L α : ℝ) (h y V_L : ℝ → ℝ) :
    IsCumminsSol m mInf c kHys k1 k3 fWave ω R_L L α h y V_L ↔
      ∃ y' y'' V_L' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt y (y' t) t) ∧
        (∀ t : ℝ, HasDerivAt y' (y'' t) t) ∧
        (∀ t : ℝ, HasDerivAt V_L (V_L' t) t) ∧
        ∀ t : ℝ,
          (m + mInf) * y'' t + (∫ τ in (0 : ℝ)..t, h (t - τ) * y' τ) +
            c * y' t + (kHys - k1) * y t + k3 * (y t) ^ 3 = fWave * Real.cos (ω * t) ∧
          V_L' t + (R_L / L) * V_L t = α * y' t := Iff.rfl

/-- Characterization of `IsCumminsSol` in terms of `Differentiable ℝ` and `deriv`. -/
theorem isCumminsSol_iff_deriv (m mInf c kHys k1 k3 fWave ω R_L L α : ℝ) (h y V_L : ℝ → ℝ) :
    IsCumminsSol m mInf c kHys k1 k3 fWave ω R_L L α h y V_L ↔
      Differentiable ℝ y ∧ Differentiable ℝ (deriv y) ∧ Differentiable ℝ V_L ∧
      ∀ t : ℝ,
        (m + mInf) * deriv (deriv y) t + (∫ τ in (0 : ℝ)..t, h (t - τ) * deriv y τ) +
          c * deriv y t + (kHys - k1) * y t + k3 * (y t) ^ 3 = fWave * Real.cos (ω * t) ∧
        deriv V_L t + (R_L / L) * V_L t = α * deriv y t := by
  constructor
  · rintro ⟨y', y'', V_L', hy, hy', hV, heq⟩
    have hy_eq : deriv y = y' := funext fun t ↦ (hy t).deriv
    have hy'_eq : deriv (deriv y) = y'' := funext fun t ↦ by
      rw [hy_eq]
      exact (hy' t).deriv
    have hV_eq : deriv V_L = V_L' := funext fun t ↦ (hV t).deriv
    refine ⟨fun t ↦ (hy t).differentiableAt, fun t ↦ ?_, fun t ↦ (hV t).differentiableAt, ?_⟩
    · rw [hy_eq]
      exact (hy' t).differentiableAt
    · intro t
      rw [hy'_eq, hy_eq, hV_eq]
      exact heq t
  · rintro ⟨hy, hy', hV, heq⟩
    exact ⟨deriv y, deriv (deriv y), deriv V_L,
      fun t ↦ (hy t).hasDerivAt, fun t ↦ (hy' t).hasDerivAt, fun t ↦ (hV t).hasDerivAt, heq⟩

end GoverningODE

/-! ### 2. Ogilvie Radiation Impulse-Response Kernel and Riemann Discretization -/

section OgilvieKernel

/-- Ogilvie's cosine-transform representation of the radiation impulse-response kernel:
`ogilvieKernel B t = (2 / π) * ∫ ω in (0, ∞), B(ω) * cos(ω * t)`. -/
noncomputable def ogilvieKernel (B : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 / Real.pi) * ∫ ω in Set.Ioi 0, B ω * Real.cos (ω * t)

/-- Definitional unfolding of `ogilvieKernel`. -/
theorem ogilvieKernel_def :
    ogilvieKernel = fun (B : ℝ → ℝ) (t : ℝ) ↦
      (2 / Real.pi) * ∫ ω in Set.Ioi 0, B ω * Real.cos (ω * t) := rfl

/-- Evaluation of `ogilvieKernel`. -/
@[simp, grind =]
theorem ogilvieKernel_apply (B : ℝ → ℝ) (t : ℝ) :
    ogilvieKernel B t = (2 / Real.pi) * ∫ ω in Set.Ioi 0, B ω * Real.cos (ω * t) := rfl

/-- At `t = 0`, Ogilvie's kernel equals `(2 / π) * ∫ ω in (0, ∞), B(ω)`. -/
theorem ogilvieKernel_zero (B : ℝ → ℝ) :
    ogilvieKernel B 0 = (2 / Real.pi) * ∫ ω in Set.Ioi 0, B ω := by
  simp

/-- Integrability of `ω ↦ B(ω) * cos(ω * t)` on `(0, ∞)` whenever `B` is integrable on `(0, ∞)`.
-/
theorem integrableOn_ogilvieIntegrand {B : ℝ → ℝ} (hB_int : IntegrableOn B (Set.Ioi 0)) (t : ℝ) :
    IntegrableOn (fun ω ↦ B ω * Real.cos (ω * t)) (Set.Ioi 0) := by
  refine hB_int.norm.mono'
    (hB_int.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- Uniform amplitude bound for Ogilvie's kernel when `B ≥ 0` on `(0, ∞)` and `B` is integrable:
`|ogilvieKernel B t| ≤ (2 / π) * ∫ ω in (0, ∞), B(ω)`. -/
theorem abs_ogilvieKernel_le_of_nonneg {B : ℝ → ℝ}
    (hB_nonneg : ∀ ω ∈ Set.Ioi 0, 0 ≤ B ω) (hB_int : IntegrableOn B (Set.Ioi 0)) (t : ℝ) :
    |ogilvieKernel B t| ≤ (2 / Real.pi) * ∫ ω in Set.Ioi 0, B ω := by
  rw [ogilvieKernel_apply, abs_mul, abs_of_pos (div_pos two_pos Real.pi_pos)]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_two Real.pi_pos.le)
  calc
    |∫ ω in Set.Ioi 0, B ω * Real.cos (ω * t)|
      = ‖∫ ω in Set.Ioi 0, B ω * Real.cos (ω * t)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω in Set.Ioi 0, ‖B ω * Real.cos (ω * t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ω in Set.Ioi 0, B ω := by
      refine setIntegral_mono_ae_restrict (integrableOn_ogilvieIntegrand hB_int t).norm hB_int ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ω hω
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hB_nonneg ω hω)]
      exact mul_le_of_le_one_right (hB_nonneg ω hω) (Real.abs_cos_le_one _)

/-- Corollary: for nonnegative integrable radiation damping `B`, `|ogilvieKernel B t|` is bounded
by its initial value `ogilvieKernel B 0`. -/
theorem abs_ogilvieKernel_le_zero {B : ℝ → ℝ}
    (hB_nonneg : ∀ ω ∈ Set.Ioi 0, 0 ≤ B ω) (hB_int : IntegrableOn B (Set.Ioi 0)) (t : ℝ) :
    |ogilvieKernel B t| ≤ ogilvieKernel B 0 := by
  rw [ogilvieKernel_zero]
  exact abs_ogilvieKernel_le_of_nonneg hB_nonneg hB_int t

/-- Right-endpoint Riemann sum approximation to Ogilvie's integral on `[0, Ωmax]` with `N` equal
frequency steps `δω = Ωmax / N` and nodes `ω_i = i * δω` (`i = 1, ..., N`). -/
noncomputable def ogilvieRiemannSum (B : ℝ → ℝ) (Ωmax : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  (2 / Real.pi) *
    ∑ k ∈ Finset.range N,
      B (((k : ℝ) + 1) * (Ωmax / N)) * Real.cos (((k : ℝ) + 1) * (Ωmax / N) * t) * (Ωmax / N)

/-- Definitional unfolding of `ogilvieRiemannSum`. -/
theorem ogilvieRiemannSum_def :
    ogilvieRiemannSum = fun (B : ℝ → ℝ) (Ωmax : ℝ) (N : ℕ) (t : ℝ) ↦
      (2 / Real.pi) *
        ∑ k ∈ Finset.range N,
          B (((k : ℝ) + 1) * (Ωmax / N)) *
            Real.cos (((k : ℝ) + 1) * (Ωmax / N) * t) * (Ωmax / N) := rfl

/-- Evaluation of `ogilvieRiemannSum`. -/
@[simp, grind =]
theorem ogilvieRiemannSum_apply (B : ℝ → ℝ) (Ωmax : ℝ) (N : ℕ) (t : ℝ) :
    ogilvieRiemannSum B Ωmax N t =
      (2 / Real.pi) *
        ∑ k ∈ Finset.range N,
          B (((k : ℝ) + 1) * (Ωmax / N)) *
            Real.cos (((k : ℝ) + 1) * (Ωmax / N) * t) * (Ωmax / N) := rfl

/-- Convergence of the `N`-panel Riemann sum `ogilvieRiemannSum B Ωmax N t` to the truncated
Ogilvie integral `(2 / π) * ∫ ω in 0..Ωmax, B(ω) * cos(ω * t)` as `N → ∞` for any `B` continuous
on `[0, Ωmax]` (`Ωmax ≥ 0`). -/
theorem tendsto_ogilvieRiemannSum {B : ℝ → ℝ} {Ωmax : ℝ} (hΩ : 0 ≤ Ωmax)
    (hB : ContinuousOn B (Set.Icc 0 Ωmax)) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ ogilvieRiemannSum B Ωmax N t) atTop
      (𝓝 ((2 / Real.pi) * ∫ ω in (0 : ℝ)..Ωmax, B ω * Real.cos (ω * t))) := by
  rcases eq_or_lt_of_le hΩ with rfl | hΩ_pos
  · simp [ogilvieRiemannSum]
  let g : ℝ → ℝ := fun ω ↦ B ω * Real.cos (ω * t)
  have hg_cont : ContinuousOn g (Set.Icc 0 Ωmax) :=
    hB.mul (Continuous.continuousOn (by fun_prop))
  have hg_uc : UniformContinuousOn g (Set.Icc 0 Ωmax) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpi : 0 < 2 / Real.pi := div_pos two_pos Real.pi_pos
  let ε' : ℝ := ε / (2 * (2 / Real.pi) * Ωmax)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hg_uc ε' hε'
  refine ⟨Nat.floor (Ωmax / δ) + 1, fun N hN ↦ ?_⟩
  have hN_pos : 0 < N := (Nat.succ_pos _).trans_le hN
  have hN_real : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let Δ : ℝ := Ωmax / N
  have hΔ_pos : 0 < Δ := div_pos hΩ_pos hN_real
  have hNΔ : (N : ℝ) * Δ = Ωmax := mul_div_cancel₀ _ hN_real.ne'
  have hsub_mem {k : ℕ} (hk : k ∈ Finset.range N) :
      Set.Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) ⊆ Set.Icc 0 Ωmax := by
    intro ω hω
    have hkN : k + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    have hle : ((k + 1 : ℕ) : ℝ) * Δ ≤ (N : ℝ) * Δ := by gcongr
    exact ⟨le_trans (by positivity) hω.1, hω.2.trans (hle.trans_eq hNΔ)⟩
  have hΔ_lt : Δ < δ := by
    have hlt : Ωmax / δ < N := by
      have h1 : Ωmax / δ < (Nat.floor (Ωmax / δ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nat.floor (Ωmax / δ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rw [div_lt_iff₀ hN_real]
    linarith [(div_lt_iff₀ hδ_pos).mp hlt]
  have hsplit :
      (∑ k ∈ Finset.range N, ∫ ω in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ), g ω) =
        ∫ ω in (0 : ℝ)..Ωmax, g ω := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := g) (a := fun k : ℕ ↦ (k : ℝ) * Δ) (n := N) fun k hk ↦
      (hg_cont.mono (hsub_mem (Finset.mem_range.mpr hk))).intervalIntegrable_of_Icc
        (μ := volume) (by push_cast; linarith)
    simpa [Δ, hNΔ] using hadj
  have hsum_const :
      (∑ k ∈ Finset.range N, g (((k : ℝ) + 1) * Δ) * Δ) =
        ∑ k ∈ Finset.range N, ∫ ω in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ),
          g (((k : ℝ) + 1) * Δ) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    push_cast
    ring
  have hdiff :
      dist (ogilvieRiemannSum B Ωmax N t) ((2 / Real.pi) * ∫ ω in (0 : ℝ)..Ωmax, g ω) =
        (2 / Real.pi) *
          ‖∑ k ∈ Finset.range N, ∫ ω in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ),
            (g (((k : ℝ) + 1) * Δ) - g ω)‖ := by
    rw [Real.dist_eq, ogilvieRiemannSum_apply, ← mul_sub, abs_mul, abs_of_pos hpi,
      ← Real.norm_eq_abs]
    congr 2
    rw [hsum_const, ← hsplit, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hint2 : IntervalIntegrable g volume ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
      (hg_cont.mono (hsub_mem hk)).intervalIntegrable_of_Icc (by push_cast; linarith)
    exact (intervalIntegral.integral_sub intervalIntegrable_const hint2).symm
  rw [hdiff]
  have hsum_bound :
      ‖∑ k ∈ Finset.range N, ∫ ω in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ),
        (g (((k : ℝ) + 1) * Δ) - g ω)‖ ≤ ε' * Ωmax := by
    calc
      ‖∑ k ∈ Finset.range N, ∫ ω in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ),
          (g (((k : ℝ) + 1) * Δ) - g ω)‖
        ≤ ∑ k ∈ Finset.range N, ‖∫ ω in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ),
            (g (((k : ℝ) + 1) * Δ) - g ω)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.range N, ε' * Δ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hle_end : (k : ℝ) * Δ ≤ ((k + 1 : ℕ) : ℝ) * Δ := by push_cast; linarith
        have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (k : ℝ) * Δ) (b := ((k + 1 : ℕ) : ℝ) * Δ) (C := ε')
          (f := fun ω ↦ g (((k : ℝ) + 1) * Δ) - g ω) ?_
        · have habs : |((k + 1 : ℕ) : ℝ) * Δ - (k : ℝ) * Δ| = Δ := by
            rw [abs_of_nonneg (sub_nonneg.mpr hle_end)]
            push_cast
            ring
          rwa [habs] at hbound
        · intro ω hω
          rw [Set.uIoc_of_le hle_end] at hω
          have hω_icc : ω ∈ Set.Icc ((k : ℝ) * Δ) (((k + 1 : ℕ) : ℝ) * Δ) :=
            Set.Ioc_subset_Icc_self hω
          have hnode_mem : ((k : ℝ) + 1) * Δ ∈ Set.Icc 0 Ωmax := by
            apply hsub_mem hk
            exact ⟨by linarith, by push_cast; exact le_rfl⟩
          have hdist : dist (((k : ℝ) + 1) * Δ) ω < δ := by
            rw [Real.dist_eq, abs_of_nonneg]
            · push_cast at hω_icc
              linarith [hω_icc.1]
            · push_cast at hω_icc
              linarith [hω_icc.2]
          rw [Real.norm_eq_abs, ← Real.dist_eq]
          exact (hδ _ hnode_mem _ (hsub_mem hk hω_icc) hdist).le
      _ = ε' * Ωmax := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, hNΔ]
  have hfinal : (2 / Real.pi) * (ε' * Ωmax) = ε / 2 := by
    dsimp [ε']
    field_simp [hpi.ne', hΩ_pos.ne']
  have hmul := mul_le_mul_of_nonneg_left hsum_bound hpi.le
  linarith

/-- Convergence of `ogilvieRiemannSum B Ωmax N t` for globally continuous `B : ℝ → ℝ`. -/
theorem tendsto_ogilvieRiemannSum_of_continuous {B : ℝ → ℝ} (hB : Continuous B)
    {Ωmax : ℝ} (hΩ : 0 ≤ Ωmax) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ ogilvieRiemannSum B Ωmax N t) atTop
      (𝓝 ((2 / Real.pi) * ∫ ω in (0 : ℝ)..Ωmax, B ω * Real.cos (ω * t))) :=
  tendsto_ogilvieRiemannSum hΩ hB.continuousOn t

/-- Convergence of the truncated Ogilvie integral `(2 / π) * ∫ ω in 0..Ωmax, B(ω) * cos(ω * t)`
to `ogilvieKernel B t` as the cutoff `Ωmax → ∞` whenever `B` is integrable on `(0, ∞)`. -/
theorem tendsto_ogilvieTruncated_atTop {B : ℝ → ℝ} (hB_int : IntegrableOn B (Set.Ioi 0))
    (t : ℝ) :
    Tendsto (fun Ωmax : ℝ ↦ (2 / Real.pi) * ∫ ω in (0 : ℝ)..Ωmax, B ω * Real.cos (ω * t))
      atTop (𝓝 (ogilvieKernel B t)) := by
  rw [ogilvieKernel_apply]
  exact (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_ogilvieIntegrand hB_int t) tendsto_id).const_mul (2 / Real.pi)

end OgilvieKernel

/-! ### 3. Haskind Wave-Excitation Force Relation -/

section HaskindRelation

/-- Dimensional Haskind wave-excitation force amplitude:
`haskindForceAmp A_wave ρ g ω B = A_wave * √((2 * ρ * g ^ 3 / ω ^ 3) * B)`. -/
noncomputable def haskindForceAmp (A_wave ρ g ω B : ℝ) : ℝ :=
  A_wave * Real.sqrt ((2 * ρ * g ^ 3 / ω ^ 3) * B)

/-- Definitional unfolding of `haskindForceAmp`. -/
theorem haskindForceAmp_def :
    haskindForceAmp = fun (A_wave ρ g ω B : ℝ) ↦
      A_wave * Real.sqrt ((2 * ρ * g ^ 3 / ω ^ 3) * B) := rfl

/-- Evaluation of `haskindForceAmp`. -/
@[simp, grind =]
theorem haskindForceAmp_apply (A_wave ρ g ω B : ℝ) :
    haskindForceAmp A_wave ρ g ω B = A_wave * Real.sqrt ((2 * ρ * g ^ 3 / ω ^ 3) * B) := rfl

/-- Dimensionless Haskind wave-excitation amplitude (with the corrected `1 / Ω` factor):
`(A_wave * M / (R * (m + mInf))) * (1 / Ω) * √(3 * B_bar / π)`. -/
noncomputable def dimlessHaskindForceAmp (A_wave M R m mInf Ω B_bar : ℝ) : ℝ :=
  (A_wave * M / (R * (m + mInf))) * (1 / Ω) * Real.sqrt (3 * B_bar / Real.pi)

/-- Definitional unfolding of `dimlessHaskindForceAmp`. -/
theorem dimlessHaskindForceAmp_def :
    dimlessHaskindForceAmp = fun (A_wave M R m mInf Ω B_bar : ℝ) ↦
      (A_wave * M / (R * (m + mInf))) * (1 / Ω) * Real.sqrt (3 * B_bar / Real.pi) := rfl

/-- Evaluation of `dimlessHaskindForceAmp`. -/
@[simp, grind =]
theorem dimlessHaskindForceAmp_apply (A_wave M R m mInf Ω B_bar : ℝ) :
    dimlessHaskindForceAmp A_wave M R m mInf Ω B_bar =
      (A_wave * M / (R * (m + mInf))) * (1 / Ω) * Real.sqrt (3 * B_bar / Real.pi) := rfl

/-- Algebraic identity connecting the dimensional and dimensionless Haskind wave-excitation
amplitudes under `M = (2 / 3) * π * R^3 * ρ`, `B = M * ω * B_bar`, and `Ω = ω / √(g / R)`. -/
theorem haskindForceAmp_div_eq_dimlessHaskindForceAmp
    {A_wave ρ g ω B M R m mInf Ω B_bar : ℝ}
    (hR : 0 < R) (hg : 0 < g) (hρ : 0 < ρ) (hω : 0 < ω) (hm : m + mInf ≠ 0)
    (hM : M = 2 / 3 * Real.pi * R ^ 3 * ρ)
    (hB : B = M * ω * B_bar)
    (hΩ : Ω = ω / Real.sqrt (g / R)) :
    haskindForceAmp A_wave ρ g ω B / ((m + mInf) * g) =
      dimlessHaskindForceAmp A_wave M R m mInf Ω B_bar := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_pos : 0 < M := by rw [hM]; positivity
  have hsqrt_gR : 0 < Real.sqrt (g / R) := Real.sqrt_pos.mpr (div_pos hg hR)
  have hΩ_pos : 0 < Ω := by rw [hΩ]; exact div_pos hω hsqrt_gR
  have hω_eq : ω = Ω * Real.sqrt (g / R) := by rw [hΩ, div_mul_cancel₀ _ hsqrt_gR.ne']
  have hω_sq : ω ^ 2 = Ω ^ 2 * (g / R) := by
    rw [hω_eq, mul_pow, Real.sq_sqrt (div_nonneg hg.le hR.le)]
  have hρ_eq : ρ = 3 * M / (2 * Real.pi * R ^ 3) := by
    rw [hM]; field_simp [hpi.ne', hR.ne']
  have hrad :
      (2 * ρ * g ^ 3 / ω ^ 3) * B = (M * g / (R * Ω)) ^ 2 * (3 * B_bar / Real.pi) := by
    rw [hB, hρ_eq]
    have h1 :
        (2 * (3 * M / (2 * Real.pi * R ^ 3)) * g ^ 3 / ω ^ 3) * (M * ω * B_bar) =
          (3 * M ^ 2 * g ^ 3 * B_bar) / (Real.pi * R ^ 3 * ω ^ 2) := by
      field_simp [hpi.ne', hR.ne', hω.ne']
    rw [h1, hω_sq]
    field_simp [hpi.ne', hR.ne', hg.ne', hΩ_pos.ne']
  have hcoeff_nonneg : 0 ≤ M * g / (R * Ω) := by positivity
  rw [haskindForceAmp_apply, dimlessHaskindForceAmp_apply, hrad,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff_nonneg]
  field_simp [hm, hg.ne', hR.ne', hΩ_pos.ne']

end HaskindRelation

/-! ### 4. Nondimensional Governing Equations and Equivalence -/

section Nondimensionalization

/-- Classical global solution `(Y, v)` of the nondimensional bi-stable point wave energy absorber
equations:
`Y''(t) + δ₁ * ∫₀ᵗ hBar(t - τ) * Y'(τ) dτ + δ₂ * Y'(t) - ωn^2 * Y(t) + γ * Y(t)^3`
`= gWave * cos(Ω * t)` and `v'(t) + θ * v(t) = Y'(t)`. -/
def IsDimlessAbsorberSol (δ₁ δ₂ ωn γ gWave Ω θ : ℝ) (hBar Y v : ℝ → ℝ) : Prop :=
  ∃ Y' Y'' v' : ℝ → ℝ,
    (∀ t : ℝ, HasDerivAt Y (Y' t) t) ∧
    (∀ t : ℝ, HasDerivAt Y' (Y'' t) t) ∧
    (∀ t : ℝ, HasDerivAt v (v' t) t) ∧
    ∀ t : ℝ,
      Y'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * Y' τ) +
        δ₂ * Y' t - ωn ^ 2 * Y t + γ * (Y t) ^ 3 = gWave * Real.cos (Ω * t) ∧
      v' t + θ * v t = Y' t

/-- Definitional unfolding of `IsDimlessAbsorberSol`. -/
theorem isDimlessAbsorberSol_def :
    IsDimlessAbsorberSol = fun (δ₁ δ₂ ωn γ gWave Ω θ : ℝ) (hBar Y v : ℝ → ℝ) ↦
      ∃ Y' Y'' v' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt Y (Y' t) t) ∧
        (∀ t : ℝ, HasDerivAt Y' (Y'' t) t) ∧
        (∀ t : ℝ, HasDerivAt v (v' t) t) ∧
        ∀ t : ℝ,
          Y'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * Y' τ) +
            δ₂ * Y' t - ωn ^ 2 * Y t + γ * (Y t) ^ 3 = gWave * Real.cos (Ω * t) ∧
          v' t + θ * v t = Y' t := rfl

/-- Characterization of `IsDimlessAbsorberSol`. -/
@[simp, grind =]
theorem isDimlessAbsorberSol_iff (δ₁ δ₂ ωn γ gWave Ω θ : ℝ) (hBar Y v : ℝ → ℝ) :
    IsDimlessAbsorberSol δ₁ δ₂ ωn γ gWave Ω θ hBar Y v ↔
      ∃ Y' Y'' v' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt Y (Y' t) t) ∧
        (∀ t : ℝ, HasDerivAt Y' (Y'' t) t) ∧
        (∀ t : ℝ, HasDerivAt v (v' t) t) ∧
        ∀ t : ℝ,
          Y'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * Y' τ) +
            δ₂ * Y' t - ωn ^ 2 * Y t + γ * (Y t) ^ 3 = gWave * Real.cos (Ω * t) ∧
          v' t + θ * v t = Y' t := Iff.rfl

private lemma hasDerivAt_rescaled {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ f (u * c)) (f' (t * c) * c) t :=
  (hf (t * c)).comp t (by simpa using (hasDerivAt_id t).mul_const c)

private lemma hasDerivAt_unscaled {f f' : ℝ → ℝ} {scale c : ℝ} (hscale : scale ≠ 0) (hc : c ≠ 0)
    (hf : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ scale * f (u * c)) (f' t) t) (s : ℝ) :
    HasDerivAt f (f' (s * c⁻¹) / (scale * c)) s := by
  have h1 := (hasDerivAt_rescaled (c := c⁻¹) hf s).const_mul scale⁻¹
  have hfun : (fun u : ℝ ↦ scale⁻¹ * (scale * f (u * c⁻¹ * c))) = f := by
    funext u
    rw [mul_assoc, inv_mul_cancel₀ hc, mul_one, inv_mul_cancel_left₀ hscale]
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  field_simp [hscale, hc]

private lemma convolution_rescale_direct {R g M : ℝ} (hR : 0 < R) (hg : 0 < g) (hM : M ≠ 0)
    (h Y' : ℝ → ℝ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, h (t - τ) * (R * Y' (τ * Real.sqrt (g / R)) * Real.sqrt (g / R))) =
      M * g * ∫ σ in (0 : ℝ)..(t * Real.sqrt (g / R)),
        ((h ((t * Real.sqrt (g / R) - σ) * Real.sqrt (R / g)) / M) * (R / g)) * Y' σ := by
  let ct : ℝ := Real.sqrt (g / R)
  change (∫ τ in (0 : ℝ)..t, h (t - τ) * (R * Y' (τ * ct) * ct)) =
    M * g * ∫ σ in (0 : ℝ)..(t * ct),
      ((h ((t * ct - σ) * Real.sqrt (R / g)) / M) * (R / g)) * Y' σ
  have hct_pos : 0 < ct := Real.sqrt_pos.mpr (div_pos hg hR)
  have hmul_rt : ct * Real.sqrt (R / g) = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hg.le hR.le), div_mul_div_cancel₀ hR.ne',
      div_self hg.ne', Real.sqrt_one]
  have hfun :
      (fun τ : ℝ ↦ h (t - τ) * (R * Y' (τ * ct) * ct)) =
        (fun τ : ℝ ↦
          (M * g * ct) *
            (((h ((t * ct - τ * ct) * Real.sqrt (R / g)) / M) * (R / g)) * Y' (τ * ct))) := by
    funext τ
    have harg : (t * ct - τ * ct) * Real.sqrt (R / g) = t - τ := by
      calc
        (t * ct - τ * ct) * Real.sqrt (R / g) = (t - τ) * (ct * Real.sqrt (R / g)) := by ring
        _ = t - τ := by rw [hmul_rt, mul_one]
    rw [harg]
    field_simp [hM, hg.ne', hR.ne']
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right
      (fun u ↦ ((h ((t * ct - u) * Real.sqrt (R / g)) / M) * (R / g)) * Y' u) hct_pos.ne']
  simp only [zero_mul, smul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel_right₀ hct_pos.ne']

private lemma convolution_rescale_id {R g M : ℝ} (hR : 0 < R) (hg : 0 < g) (hM : M ≠ 0)
    (h Y' : ℝ → ℝ) (t : ℝ) :
    (∫ τ in (0 : ℝ)..t, h (t - τ) * (R * Y' (τ * Real.sqrt (g / R)) * Real.sqrt (g / R))) =
      M * g * ∫ σ in (0 : ℝ)..(t * Real.sqrt (g / R)),
        ((h (σ * Real.sqrt (R / g)) / M) * (R / g)) * Y' (t * Real.sqrt (g / R) - σ) := by
  rw [convolution_rescale_direct hR hg hM h Y' t]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left (a := 0) (b := t * Real.sqrt (g / R))
    (fun σ ↦ ((h (σ * Real.sqrt (R / g)) / M) * (R / g)) * Y' (t * Real.sqrt (g / R) - σ))
    (t * Real.sqrt (g / R))
  simp only [sub_zero, sub_self, sub_sub_cancel] at hsub
  exact hsub

/-- Exact equivalence between the dimensional Cummins + RL circuit ODE (`IsCumminsSol`) and the
nondimensional absorber ODE (`IsDimlessAbsorberSol`) under `y(t) = R * Y(t * √(g / R))` and
`V_L(t) = α * R * v(t * √(g / R))`, with `δ₁ = M / (m + mInf)` and dimensionally consistent
kernel `hBar(s) = (h(s * √(R / g)) / M) * (R / g)`. -/
theorem isCumminsSol_iff_isDimlessAbsorberSol
    {R g M m mInf c kHys k1 k3 fWave ω R_L L α : ℝ}
    (hR : 0 < R) (hg : 0 < g) (hm : 0 < m + mInf) (hM : M ≠ 0) (hk : kHys ≤ k1) (hα : α ≠ 0)
    (h Y v : ℝ → ℝ) :
    IsCumminsSol m mInf c kHys k1 k3 fWave ω R_L L α h
        (fun t ↦ R * Y (t * Real.sqrt (g / R)))
        (fun t ↦ α * R * v (t * Real.sqrt (g / R))) ↔
      IsDimlessAbsorberSol
        (M / (m + mInf))
        ((c / (m + mInf)) * Real.sqrt (R / g))
        (Real.sqrt ((k1 - kHys) * R / ((m + mInf) * g)))
        (R ^ 3 * k3 / ((m + mInf) * g))
        (fWave / ((m + mInf) * g))
        (ω / Real.sqrt (g / R))
        ((R_L / L) * Real.sqrt (R / g))
        (fun s ↦ (h (s * Real.sqrt (R / g)) / M) * (R / g))
        Y v := by
  let ct : ℝ := Real.sqrt (g / R)
  let ctInv : ℝ := Real.sqrt (R / g)
  have hct_pos : 0 < ct := Real.sqrt_pos.mpr (div_pos hg hR)
  have hct_mul : ct * ctInv = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hg.le hR.le), div_mul_div_cancel₀ hR.ne',
      div_self hg.ne', Real.sqrt_one]
  have hctInv_eq : ctInv = ct⁻¹ := eq_inv_of_mul_eq_one_right hct_mul
  have hRct2 : R * ct ^ 2 = g := by
    rw [Real.sq_sqrt (div_nonneg hg.le hR.le)]
    field_simp [hR.ne']
  have hωn_sq :
      (Real.sqrt ((k1 - kHys) * R / ((m + mInf) * g))) ^ 2 =
        (k1 - kHys) * R / ((m + mInf) * g) := by
    refine Real.sq_sqrt ?_
    have hk_nonneg : 0 ≤ k1 - kHys := sub_nonneg.mpr hk
    positivity
  have hmg : (m + mInf) * g ≠ 0 := mul_ne_zero hm.ne' hg.ne'
  have hαR : α * R ≠ 0 := mul_ne_zero hα hR.ne'
  have hαRct : α * R * ct ≠ 0 := mul_ne_zero hαR hct_pos.ne'
  constructor
  · rintro ⟨y', y'', V_L', hy, hy', hV, heq⟩
    let Y' : ℝ → ℝ := fun s ↦ y' (s * ct⁻¹) / (R * ct)
    let Y'' : ℝ → ℝ := fun s ↦ y'' (s * ct⁻¹) / (R * ct ^ 2)
    let v' : ℝ → ℝ := fun s ↦ V_L' (s * ct⁻¹) / (α * R * ct)
    have hY : ∀ s : ℝ, HasDerivAt Y (Y' s) s :=
      hasDerivAt_unscaled hR.ne' hct_pos.ne' hy
    have hY' : ∀ s : ℝ, HasDerivAt Y' (Y'' s) s := by
      intro s
      refine ((hasDerivAt_rescaled (c := ct⁻¹) hy' s).div_const (R * ct)).congr_deriv ?_
      dsimp [Y'']
      ring
    have hv : ∀ s : ℝ, HasDerivAt v (v' s) s :=
      hasDerivAt_unscaled hαR hct_pos.ne' hV
    refine ⟨Y', Y'', v', hY, hY', hv, fun s ↦ ?_⟩
    let t : ℝ := s * ct⁻¹
    have hs_eq : t * ct = s := inv_mul_cancel_right₀ hct_pos.ne' s
    have hy'_fun : y' = fun τ ↦ R * Y' (τ * ct) * ct := by
      funext τ
      dsimp [Y']
      rw [mul_inv_cancel_right₀ hct_pos.ne']
      field_simp [hR.ne', hct_pos.ne']
    have hy'_pt : ∀ τ : ℝ, R * Y' (τ * ct) * ct = y' τ := fun τ ↦ by rw [hy'_fun]
    have hconv := convolution_rescale_direct hR hg hM h Y' t
    change (∫ τ in (0 : ℝ)..t, h (t - τ) * (R * Y' (τ * ct) * ct)) =
      M * g * ∫ σ in (0 : ℝ)..(t * ct),
        ((h ((t * ct - σ) * Real.sqrt (R / g)) / M) * (R / g)) * Y' σ at hconv
    simp_rw [hy'_pt] at hconv
    rw [hs_eq] at hconv
    obtain ⟨heq1, heq2⟩ := heq t
    have hy'_t : y' t = R * Y' s * ct := by
      rw [← hy'_pt t, hs_eq]
    have hy''_t : y'' t = g * Y'' s := by
      dsimp [Y'', t]
      rw [hRct2]
      field_simp [hg.ne']
    have hVL'_t : V_L' t = α * R * ct * v' s := by
      dsimp [v', t]
      field_simp [hαRct]
    have hsqrt_inv : Real.sqrt (R / g) = ct⁻¹ := hctInv_eq
    constructor
    · have hdiv := congrArg (fun z : ℝ ↦ z / ((m + mInf) * g)) heq1
      dsimp only at hdiv ⊢
      have harg : t * Real.sqrt (g / R) = s := hs_eq
      rw [hconv, hy''_t, hy'_t, harg] at hdiv
      have hcos_arg : ω * t = ω / Real.sqrt (g / R) * s := by
        change ω * t = ω / ct * s
        rw [← hs_eq]
        field_simp [hct_pos.ne']
      have hrhs :
          fWave * Real.cos (ω * t) / ((m + mInf) * g) =
            fWave / ((m + mInf) * g) * Real.cos (ω / Real.sqrt (g / R) * s) := by
        rw [hcos_arg]
        ring
      rw [hrhs] at hdiv
      rw [← hdiv, hωn_sq, hsqrt_inv, ← hRct2]
      field_simp [hm.ne', hR.ne', hct_pos.ne']
      ring
    · have hdiv := congrArg (fun z : ℝ ↦ z / (α * R * ct)) heq2
      dsimp only at hdiv ⊢
      have harg : t * Real.sqrt (g / R) = s := hs_eq
      rw [hVL'_t, harg, hy'_t] at hdiv
      have hrhs : α * (R * Y' s * ct) / (α * R * ct) = Y' s := by
        field_simp [hα, hR.ne', hct_pos.ne']
      rw [hrhs] at hdiv
      rw [← hdiv, hsqrt_inv]
      field_simp [hα, hR.ne', hct_pos.ne']
  · rintro ⟨Y', Y'', v', hY, hY', hv, heq⟩
    let y' : ℝ → ℝ := fun t ↦ R * Y' (t * ct) * ct
    let y'' : ℝ → ℝ := fun t ↦ g * Y'' (t * ct)
    let V_L' : ℝ → ℝ := fun t ↦ α * R * v' (t * ct) * ct
    have hy : ∀ t : ℝ, HasDerivAt (fun u ↦ R * Y (u * ct)) (y' t) t := fun t ↦
      ((hasDerivAt_rescaled hY t).const_mul R).congr_deriv (by dsimp [y']; ring)
    have hy' : ∀ t : ℝ, HasDerivAt y' (y'' t) t := fun t ↦
      (((hasDerivAt_rescaled hY' t).const_mul R).mul_const ct).congr_deriv
        (by dsimp [y'']; rw [← hRct2]; ring)
    have hV : ∀ t : ℝ, HasDerivAt (fun u ↦ α * R * v (u * ct)) (V_L' t) t := fun t ↦
      ((hasDerivAt_rescaled hv t).const_mul (α * R)).congr_deriv (by dsimp [V_L']; ring)
    refine ⟨y', y'', V_L', hy, hy', hV, fun t ↦ ?_⟩
    obtain ⟨heq1, heq2⟩ := heq (t * ct)
    have hconv := convolution_rescale_direct hR hg hM h Y' t
    change (∫ τ in (0 : ℝ)..t, h (t - τ) * (R * Y' (τ * ct) * ct)) =
      M * g * ∫ σ in (0 : ℝ)..(t * ct),
        ((h ((t * ct - σ) * Real.sqrt (R / g)) / M) * (R / g)) * Y' σ at hconv
    have hsqrt_inv : Real.sqrt (R / g) = ct⁻¹ := hctInv_eq
    have hct_raw : Real.sqrt (g / R) = ct := rfl
    constructor
    · have hmul := congrArg (fun z : ℝ ↦ (m + mInf) * g * z) heq1
      dsimp only at hmul ⊢
      have hcos_arg : ω / Real.sqrt (g / R) * (t * ct) = ω * t := by
        change ω / ct * (t * ct) = ω * t
        field_simp [hct_pos.ne']
      have hrhs :
          (m + mInf) * g *
              (fWave / ((m + mInf) * g) * Real.cos (ω / Real.sqrt (g / R) * (t * ct))) =
            fWave * Real.cos (ω * t) := by
        rw [hcos_arg]
        field_simp [hmg]
      rw [hrhs] at hmul
      rw [← hmul, hconv, hωn_sq, hsqrt_inv, hct_raw]
      simp only [y', y'']
      rw [← hRct2]
      field_simp [hm.ne', hR.ne', hct_pos.ne']
      ring
    · have hmul := congrArg (fun z : ℝ ↦ α * R * ct * z) heq2
      dsimp only at hmul ⊢
      have hrhs : α * R * ct * Y' (t * ct) = α * y' t := by
        simp only [y']
        ring
      rw [hrhs] at hmul
      rw [← hmul, hsqrt_inv, hct_raw]
      simp only [V_L']
      field_simp [hα, hR.ne', hct_pos.ne']

/-- Exact equivalence for the literal `√(R / g)`-scaled radiation kernel
`hBar(s) = (h(s * √(R / g)) / M) * √(R / g)`, where the radiation convolution coefficient is
`(M / (m + mInf)) * √(R / g)`. -/
theorem isCumminsSol_iff_isDimlessAbsorberSol_sqrtKernel
    {R g M m mInf c kHys k1 k3 fWave ω R_L L α : ℝ}
    (hR : 0 < R) (hg : 0 < g) (hm : 0 < m + mInf) (hM : M ≠ 0) (hk : kHys ≤ k1) (hα : α ≠ 0)
    (h Y v : ℝ → ℝ) :
    IsCumminsSol m mInf c kHys k1 k3 fWave ω R_L L α h
        (fun t ↦ R * Y (t * Real.sqrt (g / R)))
        (fun t ↦ α * R * v (t * Real.sqrt (g / R))) ↔
      IsDimlessAbsorberSol
        ((M / (m + mInf)) * Real.sqrt (R / g))
        ((c / (m + mInf)) * Real.sqrt (R / g))
        (Real.sqrt ((k1 - kHys) * R / ((m + mInf) * g)))
        (R ^ 3 * k3 / ((m + mInf) * g))
        (fWave / ((m + mInf) * g))
        (ω / Real.sqrt (g / R))
        ((R_L / L) * Real.sqrt (R / g))
        (fun s ↦ (h (s * Real.sqrt (R / g)) / M) * Real.sqrt (R / g))
        Y v := by
  rw [isCumminsSol_iff_isDimlessAbsorberSol hR hg hm hM hk hα h Y v]
  simp only [isDimlessAbsorberSol_iff]
  refine exists_congr fun Y' ↦ exists_congr fun Y'' ↦ exists_congr fun v' ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ and_congr_left fun _ ↦ ?_
  have hsq : Real.sqrt (R / g) * Real.sqrt (R / g) = R / g :=
    Real.mul_self_sqrt (div_nonneg hR.le hg.le)
  have hpos : Real.sqrt (R / g) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hR hg)).ne'
  have hinv : (Real.sqrt (R / g))⁻¹ * (R / g) = Real.sqrt (R / g) :=
    (congrArg ((Real.sqrt (R / g))⁻¹ * ·) hsq.symm).trans
      (inv_mul_cancel_left₀ hpos (Real.sqrt (R / g)))
  have hfun :
      (fun τ : ℝ ↦ h ((t - τ) * Real.sqrt (R / g)) / M * Real.sqrt (R / g) * Y' τ) =
        (fun τ : ℝ ↦
          (Real.sqrt (R / g))⁻¹ *
            (h ((t - τ) * Real.sqrt (R / g)) / M * (R / g) * Y' τ)) := by
    funext τ
    calc
      h ((t - τ) * Real.sqrt (R / g)) / M * Real.sqrt (R / g) * Y' τ
        = h ((t - τ) * Real.sqrt (R / g)) / M * ((Real.sqrt (R / g))⁻¹ * (R / g)) * Y' τ := by
          rw [hinv]
      _ = (Real.sqrt (R / g))⁻¹ * (h ((t - τ) * Real.sqrt (R / g)) / M * (R / g) * Y' τ) := by
          ring
  rw [hfun, intervalIntegral.integral_const_mul]
  have hcancel :
      M / (m + mInf) * Real.sqrt (R / g) *
          ((Real.sqrt (R / g))⁻¹ *
            ∫ τ in (0 : ℝ)..t, h ((t - τ) * Real.sqrt (R / g)) / M * (R / g) * Y' τ) =
        M / (m + mInf) *
          ∫ τ in (0 : ℝ)..t, h ((t - τ) * Real.sqrt (R / g)) / M * (R / g) * Y' τ := by
    field_simp [hpos]
  rw [hcancel]

/-- Combined equivalence substituting the Haskind excitation relation into
`isCumminsSol_iff_isDimlessAbsorberSol`, yielding the corrected dimensionless amplitude
`dimlessHaskindForceAmp` (with `1 / Ω`). -/
theorem isCumminsSol_haskind_iff_isDimlessAbsorberSol
    {R g ρ m mInf c kHys k1 k3 A_wave ω B M Ω B_bar R_L L α : ℝ}
    (hR : 0 < R) (hg : 0 < g) (hρ : 0 < ρ) (hω : 0 < ω)
    (hm : 0 < m + mInf) (hk : kHys ≤ k1) (hα : α ≠ 0)
    (hM : M = 2 / 3 * Real.pi * R ^ 3 * ρ)
    (hB : B = M * ω * B_bar)
    (hΩ : Ω = ω / Real.sqrt (g / R))
    (h Y v : ℝ → ℝ) :
    IsCumminsSol m mInf c kHys k1 k3 (haskindForceAmp A_wave ρ g ω B) ω R_L L α h
        (fun t ↦ R * Y (t * Real.sqrt (g / R)))
        (fun t ↦ α * R * v (t * Real.sqrt (g / R))) ↔
      IsDimlessAbsorberSol
        (M / (m + mInf))
        ((c / (m + mInf)) * Real.sqrt (R / g))
        (Real.sqrt ((k1 - kHys) * R / ((m + mInf) * g)))
        (R ^ 3 * k3 / ((m + mInf) * g))
        (dimlessHaskindForceAmp A_wave M R m mInf Ω B_bar)
        Ω
        ((R_L / L) * Real.sqrt (R / g))
        (fun s ↦ (h (s * Real.sqrt (R / g)) / M) * (R / g))
        Y v := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hM_ne : M ≠ 0 := by rw [hM]; positivity
  rw [isCumminsSol_iff_isDimlessAbsorberSol hR hg hm hM_ne hk hα h Y v,
    haskindForceAmp_div_eq_dimlessHaskindForceAmp hR hg hρ hω hm.ne' hM hB hΩ, ← hΩ]

end Nondimensionalization

/-! ### 5. Bi-Stable Potential Energy, Equilibria, and Barrier Geometry -/

section BistablePotential

/-- Dimensionless double-well (bi-stable) potential energy function:
`bistablePotential ωn γ Y = -(1 / 2) * ωn ^ 2 * Y ^ 2 + (1 / 4) * γ * Y ^ 4`. -/
noncomputable def bistablePotential (ωn γ Y : ℝ) : ℝ :=
  -(1 / 2) * ωn ^ 2 * Y ^ 2 + (1 / 4) * γ * Y ^ 4

/-- Definitional unfolding of `bistablePotential`. -/
theorem bistablePotential_def :
    bistablePotential = fun ωn γ Y : ℝ ↦
      -(1 / 2) * ωn ^ 2 * Y ^ 2 + (1 / 4) * γ * Y ^ 4 := rfl

/-- Evaluation of `bistablePotential`. -/
@[simp, grind =]
theorem bistablePotential_apply (ωn γ Y : ℝ) :
    bistablePotential ωn γ Y = -(1 / 2) * ωn ^ 2 * Y ^ 2 + (1 / 4) * γ * Y ^ 4 := rfl

/-- Derivative of `Y ↦ bistablePotential ωn γ Y` is the restoring force `-ωn ^ 2 * Y + γ * Y ^ 3`.
-/
theorem hasDerivAt_bistablePotential (ωn γ Y : ℝ) :
    HasDerivAt (bistablePotential ωn γ) (-ωn ^ 2 * Y + γ * Y ^ 3) Y := by
  have h1 := (hasDerivAt_pow 2 Y).const_mul (-(1 / 2) * ωn ^ 2)
  have h2 := (hasDerivAt_pow 4 Y).const_mul ((1 / 4) * γ)
  exact (h1.fun_add h2).congr_deriv (by norm_num; ring)

/-- `deriv` form of `hasDerivAt_bistablePotential`. -/
theorem deriv_bistablePotential (ωn γ Y : ℝ) :
    deriv (bistablePotential ωn γ) Y = -ωn ^ 2 * Y + γ * Y ^ 3 :=
  (hasDerivAt_bistablePotential ωn γ Y).deriv

/-- For `γ > 0`, the critical points of `bistablePotential ωn γ` are `0` and `±√(ωn ^ 2 / γ)`. -/
theorem bistablePotential_criticalPoints_iff {ωn γ : ℝ} (hγ : 0 < γ) (Y : ℝ) :
    -ωn ^ 2 * Y + γ * Y ^ 3 = 0 ↔
      Y = 0 ∨ Y = Real.sqrt (ωn ^ 2 / γ) ∨ Y = -Real.sqrt (ωn ^ 2 / γ) := by
  have hsq : (Real.sqrt (ωn ^ 2 / γ)) ^ 2 = ωn ^ 2 / γ :=
    Real.sq_sqrt (div_nonneg (sq_nonneg ωn) hγ.le)
  have hfac :
      -ωn ^ 2 * Y + γ * Y ^ 3 =
        γ * Y * (Y - Real.sqrt (ωn ^ 2 / γ)) * (Y + Real.sqrt (ωn ^ 2 / γ)) := by
    calc
      -ωn ^ 2 * Y + γ * Y ^ 3
        = γ * Y * (Y ^ 2 - ωn ^ 2 / γ) := by field_simp [hγ.ne']; ring
      _ = γ * Y * (Y ^ 2 - (Real.sqrt (ωn ^ 2 / γ)) ^ 2) := by rw [hsq]
      _ = γ * Y * (Y - Real.sqrt (ωn ^ 2 / γ)) * (Y + Real.sqrt (ωn ^ 2 / γ)) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero]
  simp only [hγ.ne', false_or, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc]

/-- Exact sum-of-squares decomposition of `bistablePotential ωn γ` around its well minima
`±√(ωn ^ 2 / γ)` for `γ > 0`. -/
theorem bistablePotential_eq_min_add_sq {ωn γ : ℝ} (hγ : 0 < γ) (Y : ℝ) :
    bistablePotential ωn γ Y =
      -ωn ^ 4 / (4 * γ) + (γ / 4) * (Y ^ 2 - (Real.sqrt (ωn ^ 2 / γ)) ^ 2) ^ 2 := by
  have hsq : (Real.sqrt (ωn ^ 2 / γ)) ^ 2 = ωn ^ 2 / γ :=
    Real.sq_sqrt (div_nonneg (sq_nonneg ωn) hγ.le)
  rw [bistablePotential_apply, hsq]
  field_simp [hγ.ne']
  ring

/-- Value of `bistablePotential ωn γ` at the positive equilibrium `√(ωn ^ 2 / γ)`. -/
theorem bistablePotential_at_pos_equilibrium {ωn γ : ℝ} (hγ : 0 < γ) :
    bistablePotential ωn γ (Real.sqrt (ωn ^ 2 / γ)) = -ωn ^ 4 / (4 * γ) := by
  rw [bistablePotential_eq_min_add_sq hγ]
  ring

/-- Value of `bistablePotential ωn γ` at the negative equilibrium `-√(ωn ^ 2 / γ)`. -/
theorem bistablePotential_at_neg_equilibrium {ωn γ : ℝ} (hγ : 0 < γ) :
    bistablePotential ωn γ (-Real.sqrt (ωn ^ 2 / γ)) = -ωn ^ 4 / (4 * γ) := by
  rw [bistablePotential_eq_min_add_sq hγ]
  ring

/-- Global lower bound: for `γ > 0`, `bistablePotential ωn γ Y ≥ -ωn ^ 4 / (4 * γ)` for all `Y`.
-/
theorem bistablePotential_ge_min {ωn γ : ℝ} (hγ : 0 < γ) (Y : ℝ) :
    -ωn ^ 4 / (4 * γ) ≤ bistablePotential ωn γ Y := by
  rw [bistablePotential_eq_min_add_sq hγ]
  have hnonneg : 0 ≤ (γ / 4) * (Y ^ 2 - (Real.sqrt (ωn ^ 2 / γ)) ^ 2) ^ 2 := by positivity
  linarith

/-- Strict global minimality away from `{±√(ωn ^ 2 / γ)}`. -/
theorem bistablePotential_strict_lt_of_ne_equilibria {ωn γ : ℝ} (hγ : 0 < γ) {Y : ℝ}
    (hne₁ : Y ≠ Real.sqrt (ωn ^ 2 / γ)) (hne₂ : Y ≠ -Real.sqrt (ωn ^ 2 / γ)) :
    -ωn ^ 4 / (4 * γ) < bistablePotential ωn γ Y := by
  rw [bistablePotential_eq_min_add_sq hγ]
  have hdiff : Y ^ 2 - (Real.sqrt (ωn ^ 2 / γ)) ^ 2 ≠ 0 := by
    intro h0
    have hsq : (Y - Real.sqrt (ωn ^ 2 / γ)) * (Y + Real.sqrt (ωn ^ 2 / γ)) = 0 := by
      linear_combination h0
    rcases mul_eq_zero.mp hsq with h | h
    · exact hne₁ (sub_eq_zero.mp h)
    · exact hne₂ (add_eq_zero_iff_eq_neg.mp h)
  have hpos : 0 < (γ / 4) * (Y ^ 2 - (Real.sqrt (ωn ^ 2 / γ)) ^ 2) ^ 2 :=
    mul_pos (by positivity) (sq_pos_of_ne_zero hdiff)
  linarith

/-- The positive equilibrium `√(ωn ^ 2 / γ)` is a local (in fact global) minimum of
`bistablePotential ωn γ` for `γ > 0`. -/
theorem isLocalMin_bistablePotential_pos_equilibrium {ωn γ : ℝ} (hγ : 0 < γ) :
    IsLocalMin (bistablePotential ωn γ) (Real.sqrt (ωn ^ 2 / γ)) := by
  refine Eventually.of_forall fun Y ↦ ?_
  rw [bistablePotential_at_pos_equilibrium hγ]
  exact bistablePotential_ge_min hγ Y

/-- The negative equilibrium `-√(ωn ^ 2 / γ)` is a local (in fact global) minimum of
`bistablePotential ωn γ` for `γ > 0`. -/
theorem isLocalMin_bistablePotential_neg_equilibrium {ωn γ : ℝ} (hγ : 0 < γ) :
    IsLocalMin (bistablePotential ωn γ) (-Real.sqrt (ωn ^ 2 / γ)) := by
  refine Eventually.of_forall fun Y ↦ ?_
  rw [bistablePotential_at_neg_equilibrium hγ]
  exact bistablePotential_ge_min hγ Y

/-- Potential barrier depth between the saddle at `Y = 0` and the stable equilibrium
`Y = ±√(ωn ^ 2 / γ)` equals `ωn ^ 4 / (4 * γ)` for `γ > 0`. -/
theorem bistablePotential_barrier_eq {ωn γ : ℝ} (hγ : 0 < γ) :
    bistablePotential ωn γ 0 - bistablePotential ωn γ (Real.sqrt (ωn ^ 2 / γ)) =
      ωn ^ 4 / (4 * γ) := by
  rw [bistablePotential_at_pos_equilibrium hγ, bistablePotential_apply]
  ring

/-- For `ωn ≠ 0`, the potential barrier depth `γ ↦ ωn ^ 4 / (4 * γ)` is strictly decreasing on
`γ ∈ (0, ∞)`. -/
theorem strictAntiOn_potentialBarrierDepth {ωn : ℝ} (hωn : ωn ≠ 0) :
    StrictAntiOn (fun γ : ℝ ↦ ωn ^ 4 / (4 * γ)) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have h1 : 0 < 4 * γ₁ := by linarith [hγ₁.out]
  have h2 : 4 * γ₁ < 4 * γ₂ := by linarith
  have hnum : 0 < ωn ^ 4 := by
    have : 0 < (ωn ^ 2) ^ 2 := sq_pos_of_ne_zero (pow_ne_zero 2 hωn)
    linarith
  exact div_lt_div_of_pos_left hnum h1 h2

/-- For `ωn ≠ 0`, the distance `γ ↦ 2 * √(ωn ^ 2 / γ)` between the two stable equilibria
`±√(ωn ^ 2 / γ)` is strictly decreasing on `γ ∈ (0, ∞)`. -/
theorem strictAntiOn_wellSeparation {ωn : ℝ} (hωn : ωn ≠ 0) :
    StrictAntiOn (fun γ : ℝ ↦ 2 * Real.sqrt (ωn ^ 2 / γ)) (Set.Ioi 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have hωn_sq : 0 < ωn ^ 2 := sq_pos_of_ne_zero hωn
  have hdiv : ωn ^ 2 / γ₂ < ωn ^ 2 / γ₁ := div_lt_div_of_pos_left hωn_sq hγ₁.out hlt
  have hsqrt : Real.sqrt (ωn ^ 2 / γ₂) < Real.sqrt (ωn ^ 2 / γ₁) :=
    Real.sqrt_lt_sqrt (div_nonneg hωn_sq.le hγ₂.out.le) hdiv
  linarith

end BistablePotential

/-! ### 6. Shifted Intra-Well Equation -/

section IntraWellShift

/-- Classical global solution `(z, v)` of the shifted intra-well equations:
`z''(t) + δ₁ * ∫₀ᵗ hBar(t - τ) * z'(τ) dτ + δ₂ * z'(t) + ω₀^2 * z(t) + η * z(t)^2 + γ * z(t)^3`
`= gWave * cos(Ω * t)` and `v'(t) + θ * v(t) = z'(t)`. -/
def IsIntraWellSol (δ₁ δ₂ ω₀ η γ gWave Ω θ : ℝ) (hBar z v : ℝ → ℝ) : Prop :=
  ∃ z' z'' v' : ℝ → ℝ,
    (∀ t : ℝ, HasDerivAt z (z' t) t) ∧
    (∀ t : ℝ, HasDerivAt z' (z'' t) t) ∧
    (∀ t : ℝ, HasDerivAt v (v' t) t) ∧
    ∀ t : ℝ,
      z'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * z' τ) +
        δ₂ * z' t + ω₀ ^ 2 * z t + η * (z t) ^ 2 + γ * (z t) ^ 3 =
        gWave * Real.cos (Ω * t) ∧
      v' t + θ * v t = z' t

/-- Definitional unfolding of `IsIntraWellSol`. -/
theorem isIntraWellSol_def :
    IsIntraWellSol = fun (δ₁ δ₂ ω₀ η γ gWave Ω θ : ℝ) (hBar z v : ℝ → ℝ) ↦
      ∃ z' z'' v' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt z (z' t) t) ∧
        (∀ t : ℝ, HasDerivAt z' (z'' t) t) ∧
        (∀ t : ℝ, HasDerivAt v (v' t) t) ∧
        ∀ t : ℝ,
          z'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * z' τ) +
            δ₂ * z' t + ω₀ ^ 2 * z t + η * (z t) ^ 2 + γ * (z t) ^ 3 =
            gWave * Real.cos (Ω * t) ∧
          v' t + θ * v t = z' t := rfl

/-- Characterization of `IsIntraWellSol`. -/
@[simp, grind =]
theorem isIntraWellSol_iff (δ₁ δ₂ ω₀ η γ gWave Ω θ : ℝ) (hBar z v : ℝ → ℝ) :
    IsIntraWellSol δ₁ δ₂ ω₀ η γ gWave Ω θ hBar z v ↔
      ∃ z' z'' v' : ℝ → ℝ,
        (∀ t : ℝ, HasDerivAt z (z' t) t) ∧
        (∀ t : ℝ, HasDerivAt z' (z'' t) t) ∧
        (∀ t : ℝ, HasDerivAt v (v' t) t) ∧
        ∀ t : ℝ,
          z'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * z' τ) +
            δ₂ * z' t + ω₀ ^ 2 * z t + η * (z t) ^ 2 + γ * (z t) ^ 3 =
            gWave * Real.cos (Ω * t) ∧
          v' t + θ * v t = z' t := Iff.rfl

/-- Exact invariance of the radiation convolution integral under a constant displacement shift
`z ↦ z - c`. -/
theorem convolution_shift_invariant {z z' : ℝ → ℝ} (hz : ∀ t : ℝ, HasDerivAt z (z' t) t)
    (hBar : ℝ → ℝ) (c t : ℝ) :
    (∫ τ in (0 : ℝ)..t, hBar (t - τ) * deriv (fun s ↦ z s - c) τ) =
      ∫ τ in (0 : ℝ)..t, hBar (t - τ) * z' τ := by
  have hderiv : deriv (fun s ↦ z s - c) = z' := funext fun s ↦ ((hz s).sub_const c).deriv
  rw [hderiv]

private lemma isDimlessAbsorberSol_shift_iff_isIntraWellSol
    {δ₁ δ₂ ωn γ gWave Ω θ Ys ω₀ η : ℝ}
    (hYs : γ * Ys ^ 2 = ωn ^ 2) (hω₀ : ω₀ ^ 2 = 2 * ωn ^ 2) (hη : η = -3 * γ * Ys)
    (hBar z v : ℝ → ℝ) :
    IsDimlessAbsorberSol δ₁ δ₂ ωn γ gWave Ω θ hBar (fun t ↦ z t - Ys) v ↔
      IsIntraWellSol δ₁ δ₂ ω₀ η γ gWave Ω θ hBar z v := by
  simp only [isDimlessAbsorberSol_iff, isIntraWellSol_iff]
  refine exists_congr fun z' ↦ exists_congr fun z'' ↦ exists_congr fun v' ↦ ?_
  have hshift_deriv :
      (∀ t : ℝ, HasDerivAt (fun s ↦ z s - Ys) (z' t) t) ↔ (∀ t : ℝ, HasDerivAt z (z' t) t) :=
    forall_congr' fun t ↦
      ⟨fun h ↦ by simpa using h.add_const Ys, fun h ↦ h.sub_const Ys⟩
  refine and_congr hshift_deriv (and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_)
  refine forall_congr' fun t ↦ and_congr_left fun _ ↦ ?_
  have hpoly :
      -ωn ^ 2 * (z t - Ys) + γ * (z t - Ys) ^ 3 =
        ω₀ ^ 2 * z t + η * (z t) ^ 2 + γ * (z t) ^ 3 := by
    rw [hω₀, hη]
    calc
      -ωn ^ 2 * (z t - Ys) + γ * (z t - Ys) ^ 3
        = (-ωn ^ 2 + 3 * (γ * Ys ^ 2)) * z t + (-3 * γ * Ys) * (z t) ^ 2 +
            γ * (z t) ^ 3 + Ys * (ωn ^ 2 - γ * Ys ^ 2) := by ring
      _ = 2 * ωn ^ 2 * z t + (-3 * γ * Ys) * (z t) ^ 2 + γ * (z t) ^ 3 := by
        rw [hYs]
        ring
  have hrew :
      z'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * z' τ) +
          δ₂ * z' t - ωn ^ 2 * (z t - Ys) + γ * (z t - Ys) ^ 3 =
        z'' t + δ₁ * (∫ τ in (0 : ℝ)..t, hBar (t - τ) * z' τ) +
          δ₂ * z' t + (-ωn ^ 2 * (z t - Ys) + γ * (z t - Ys) ^ 3) := by ring
  rw [hrew, hpoly]
  ring_nf

/-- Exact well-shift equivalence around the positive equilibrium `Y_s = √(ωn ^ 2 / γ)` via
`Y(t) = z(t) - √(ωn ^ 2 / γ)`, with `ω₀ = √2 * ωn` (so `ω₀ ^ 2 = 2 * ωn ^ 2`) and
`η = -3 * ωn * √γ`. -/
theorem isDimlessAbsorberSol_sub_iff_isIntraWellSol
    {δ₁ δ₂ ωn γ gWave Ω θ : ℝ} (hωn : 0 ≤ ωn) (hγ : 0 < γ) (hBar z v : ℝ → ℝ) :
    IsDimlessAbsorberSol δ₁ δ₂ ωn γ gWave Ω θ hBar
        (fun t ↦ z t - Real.sqrt (ωn ^ 2 / γ)) v ↔
      IsIntraWellSol δ₁ δ₂ (Real.sqrt 2 * ωn) (-3 * ωn * Real.sqrt γ) γ gWave Ω θ hBar z v := by
  have hYs_sq : γ * (Real.sqrt (ωn ^ 2 / γ)) ^ 2 = ωn ^ 2 := by
    rw [Real.sq_sqrt (div_nonneg (sq_nonneg ωn) hγ.le)]
    exact mul_div_cancel₀ _ hγ.ne'
  have hω₀_sq : (Real.sqrt 2 * ωn) ^ 2 = 2 * ωn ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hη_eq : -3 * ωn * Real.sqrt γ = -3 * γ * Real.sqrt (ωn ^ 2 / γ) := by
    rw [Real.sqrt_div (sq_nonneg ωn), Real.sqrt_sq hωn]
    have hsqrtγ : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ.le
    have hpos : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    calc
      -3 * ωn * Real.sqrt γ = -3 * (Real.sqrt γ) ^ 2 * (ωn / Real.sqrt γ) := by
        field_simp [hpos]
      _ = -3 * γ * (ωn / Real.sqrt γ) := by rw [hsqrtγ]
  exact isDimlessAbsorberSol_shift_iff_isIntraWellSol hYs_sq hω₀_sq hη_eq hBar z v

/-- Exact well-shift equivalence around the negative equilibrium `-√(ωn ^ 2 / γ)` via
`Y(t) = z(t) + √(ωn ^ 2 / γ)`, with `ω₀ = √2 * ωn` and `η = 3 * ωn * √γ`. -/
theorem isDimlessAbsorberSol_add_iff_isIntraWellSol
    {δ₁ δ₂ ωn γ gWave Ω θ : ℝ} (hωn : 0 ≤ ωn) (hγ : 0 < γ) (hBar z v : ℝ → ℝ) :
    IsDimlessAbsorberSol δ₁ δ₂ ωn γ gWave Ω θ hBar
        (fun t ↦ z t + Real.sqrt (ωn ^ 2 / γ)) v ↔
      IsIntraWellSol δ₁ δ₂ (Real.sqrt 2 * ωn) (3 * ωn * Real.sqrt γ) γ gWave Ω θ hBar z v := by
  have hYs_sq : γ * (-Real.sqrt (ωn ^ 2 / γ)) ^ 2 = ωn ^ 2 := by
    rw [neg_sq, Real.sq_sqrt (div_nonneg (sq_nonneg ωn) hγ.le)]
    exact mul_div_cancel₀ _ hγ.ne'
  have hω₀_sq : (Real.sqrt 2 * ωn) ^ 2 = 2 * ωn ^ 2 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two]
  have hη_eq : 3 * ωn * Real.sqrt γ = -3 * γ * (-Real.sqrt (ωn ^ 2 / γ)) := by
    rw [Real.sqrt_div (sq_nonneg ωn), Real.sqrt_sq hωn]
    have hsqrtγ : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ.le
    have hpos : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ).ne'
    calc
      3 * ωn * Real.sqrt γ = 3 * (Real.sqrt γ) ^ 2 * (ωn / Real.sqrt γ) := by
        field_simp [hpos]
      _ = -3 * γ * -(ωn / Real.sqrt γ) := by rw [hsqrtγ]; ring
  have hfun :
      (fun t : ℝ ↦ z t + Real.sqrt (ωn ^ 2 / γ)) =
        (fun t : ℝ ↦ z t - (-Real.sqrt (ωn ^ 2 / γ))) := by
    funext t
    ring
  rw [hfun]
  exact isDimlessAbsorberSol_shift_iff_isIntraWellSol hYs_sq hω₀_sq hη_eq hBar z v

end IntraWellShift

/-! ### 7. State-Space Duhamel Convolution Representation -/

section StateSpaceDuhamel

open scoped Matrix.Norms.Operator in
/-- **State-space Duhamel convolution theorem**: for any finite-dimensional linear state-space
system `x'(t) = A_r *ᵥ x(t) + u(t) • B_r` with zero initial state `x(0) = 0` and continuous scalar
input `u`, the scalar output `C_r ⬝ᵥ x(t)` equals the convolution integral
`∫ τ in 0..t, (C_r ⬝ᵥ (exp ((t - τ) • A_r) *ᵥ B_r)) * u(τ)`. -/
theorem stateSpaceOutput_eq_duhamel_integral {n : Type*} [Fintype n] [DecidableEq n]
    (A_r : Matrix n n ℝ) (B_r C_r : n → ℝ) {u : ℝ → ℝ} (hu : Continuous u)
    {x : ℝ → n → ℝ} (hx0 : x 0 = 0)
    (hx : ∀ t : ℝ, HasDerivAt x (A_r *ᵥ x t + u t • B_r) t) (t : ℝ) :
    C_r ⬝ᵥ x t =
      ∫ τ in (0 : ℝ)..t, (C_r ⬝ᵥ (NormedSpace.exp ((t - τ) • A_r) *ᵥ B_r)) * u τ := by
  let E : ℝ → Matrix n n ℝ := fun τ ↦ NormedSpace.exp ((t - τ) • A_r)
  have hE_deriv : ∀ τ : ℝ, HasDerivAt E (-(E τ * A_r)) τ := by
    intro τ
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub t
    have hexp := (hasDerivAt_exp_smul_const A_r (t - τ)).scomp τ hsub
    refine hexp.congr_deriv ?_
    simp [E]; rfl
  have hE_cont : Continuous E :=
    continuous_iff_continuousAt.mpr fun τ ↦ (hE_deriv τ).continuousAt
  let g : ℝ → ℝ := fun τ ↦ C_r ⬝ᵥ (E τ *ᵥ x τ)
  have hg_deriv :
      ∀ τ : ℝ, HasDerivAt g ((C_r ⬝ᵥ (E τ *ᵥ B_r)) * u τ) τ := by
    intro τ
    have hx_coord : ∀ j : n, HasDerivAt (fun s ↦ x s j) ((A_r *ᵥ x τ + u τ • B_r) j) τ :=
      fun j ↦ (ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ ↦ ℝ) j).hasFDerivAt
        |>.comp_hasDerivAt τ (hx τ)
    have hE_coord :
        ∀ i j : n, HasDerivAt (fun s ↦ E s i j) ((-(E τ * A_r)) i j) τ := by
      intro i j
      let pᵢ : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
        ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ ↦ n → ℝ) i
      let pⱼ : (n → ℝ) →L[ℝ] ℝ :=
        ContinuousLinearMap.proj (R := ℝ) (ι := n) (φ := fun _ ↦ ℝ) j
      exact (pⱼ.comp pᵢ).hasFDerivAt.comp_hasDerivAt τ (hE_deriv τ)
    have hvec_coord :
        ∀ i : n, HasDerivAt (fun s ↦ (E s *ᵥ x s) i)
          ((-(E τ * A_r) *ᵥ x τ + E τ *ᵥ (A_r *ᵥ x τ + u τ • B_r)) i) τ := by
      intro i
      have hsum :
          HasDerivAt (fun s ↦ ∑ j : n, E s i j * x s j)
            (∑ j : n, ((-(E τ * A_r)) i j * x τ j + E τ i j * (A_r *ᵥ x τ + u τ • B_r) j)) τ :=
        HasDerivAt.fun_sum fun j _ ↦ (hE_coord i j).fun_mul (hx_coord j)
      refine hsum.congr_deriv ?_
      simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
    have hdot :
        HasDerivAt (fun s ↦ ∑ i : n, C_r i * (E s *ᵥ x s) i)
          (∑ i : n, C_r i * ((-(E τ * A_r) *ᵥ x τ + E τ *ᵥ (A_r *ᵥ x τ + u τ • B_r)) i)) τ :=
      HasDerivAt.fun_sum fun i _ ↦ (hvec_coord i).const_mul (C_r i)
    refine hdot.congr_deriv ?_
    have hcancel :
        -(E τ * A_r) *ᵥ x τ + E τ *ᵥ (A_r *ᵥ x τ + u τ • B_r) = u τ • (E τ *ᵥ B_r) := by
      rw [Matrix.neg_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
      abel
    change C_r ⬝ᵥ (-(E τ * A_r) *ᵥ x τ + E τ *ᵥ (A_r *ᵥ x τ + u τ • B_r)) =
      (C_r ⬝ᵥ (E τ *ᵥ B_r)) * u τ
    rw [hcancel, dotProduct_smul, smul_eq_mul, mul_comm]
  have hint :
      IntervalIntegrable (fun τ : ℝ ↦ (C_r ⬝ᵥ (E τ *ᵥ B_r)) * u τ) volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    have hE_entry : ∀ i j : n, Continuous (fun τ : ℝ ↦ E τ i j) := by
      intro i j
      exact continuous_pi_iff.mp (continuous_pi_iff.mp hE_cont i) j
    have hdot_cont : Continuous (fun τ : ℝ ↦ C_r ⬝ᵥ (E τ *ᵥ B_r)) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hdot_cont.mul hu
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hg_deriv τ) hint
  have hgt : g t = C_r ⬝ᵥ x t := by
    simp [g, E]
  have hg0 : g 0 = 0 := by
    simp [g, hx0]
  linarith

end StateSpaceDuhamel

/-! ### 8. Exact 3×3 ERA State-Space Kernel and Table 1 Comparison -/

section ERAKernel

/-- Base `3 × 3` state matrix `A₀` of the Eigensystem Realization Algorithm (ERA) realization,
whose scaling `μ • A₀` (`μ = 0.8`) gives `A_r`. -/
def eraBaseMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![-1, 1, 1; -1, 0, 0; -1, 0, -2]

/-- Definitional unfolding of `eraBaseMatrix`. -/
theorem eraBaseMatrix_def :
    eraBaseMatrix = !![-1, 1, 1; -1, 0, 0; -1, 0, -2] := rfl

/-- Scaled `3 × 3` ERA state matrix `eraMatrix μ = μ • eraBaseMatrix`. -/
def eraMatrix (μ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  μ • eraBaseMatrix

/-- Definitional unfolding of `eraMatrix`. -/
theorem eraMatrix_def :
    eraMatrix = fun μ : ℝ ↦ μ • eraBaseMatrix := rfl

/-- Entrywise evaluation of `eraMatrix`. -/
@[simp, grind =]
theorem eraMatrix_apply (μ : ℝ) (i j : Fin 3) :
    eraMatrix μ i j = μ * eraBaseMatrix i j := rfl

/-- ERA input vector `B_r = ![-48/100, -2/100, -22/100]`. -/
noncomputable def eraB : Fin 3 → ℝ :=
  ![-48 / 100, -2 / 100, -22 / 100]

/-- Definitional unfolding of `eraB`. -/
theorem eraB_def :
    eraB = ![-48 / 100, -2 / 100, -22 / 100] := rfl

/-- ERA output vector `C_r = ![-46/100, 0, 18/100]`. -/
noncomputable def eraC : Fin 3 → ℝ :=
  ![-46 / 100, 0, 18 / 100]

/-- Definitional unfolding of `eraC`. -/
theorem eraC_def :
    eraC = ![-46 / 100, 0, 18 / 100] := rfl

/-- Exact characteristic polynomial of `eraBaseMatrix`:
`eraBaseMatrix.charpoly = (X + 1) * (X ^ 2 + 2 * X + 2)`. -/
theorem eraBaseMatrix_charpoly :
    eraBaseMatrix.charpoly = (X + 1) * (X ^ 2 + 2 * X + 2) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply_eq,
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 1),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 3) ≠ 2),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 0),
    Matrix.charmatrix_apply_ne _ _ _ (by decide : (2 : Fin 3) ≠ 1)]
  simp only [eraBaseMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num [map_ofNat]
  ring

/-- Shifted matrix `K = eraBaseMatrix + 1` satisfies the cubic minimal-polynomial relation
`K ^ 3 = -K`. -/
theorem eraShiftMatrix_pow_three :
    (eraBaseMatrix + 1) ^ 3 = -(eraBaseMatrix + 1) := by
  ext i j
  rw [pow_succ, sq]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.neg_apply, Matrix.add_apply,
    Matrix.one_apply, eraBaseMatrix]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Closed-form matrix exponential candidate for `t • eraMatrix μ`:
`Real.exp (-μ * t) • (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2)` where
`K = eraBaseMatrix + 1`. -/
noncomputable def eraExp (μ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.exp (-μ * t) •
    (1 + Real.sin (μ * t) • (eraBaseMatrix + 1) +
      (1 - Real.cos (μ * t)) • (eraBaseMatrix + 1) ^ 2)

/-- Definitional unfolding of `eraExp`. -/
theorem eraExp_def :
    eraExp = fun μ t : ℝ ↦
      Real.exp (-μ * t) •
        (1 + Real.sin (μ * t) • (eraBaseMatrix + 1) +
          (1 - Real.cos (μ * t)) • (eraBaseMatrix + 1) ^ 2) := rfl

/-- At `t = 0`, `eraExp μ 0` equals the identity matrix `1`. -/
theorem eraExp_zero (μ : ℝ) :
    eraExp μ 0 = 1 := by
  simp [eraExp]

open scoped Matrix.Norms.Operator in
/-- `eraExp μ` solves the matrix differential equation `Φ'(t) = eraMatrix μ * Φ(t)` everywhere on
`ℝ`. -/
theorem hasDerivAt_eraExp (μ t : ℝ) :
    HasDerivAt (eraExp μ) (eraMatrix μ * eraExp μ t) t := by
  set K : Matrix (Fin 3) (Fin 3) ℝ := eraBaseMatrix + 1
  have hK3 : K ^ 3 = -K := eraShiftMatrix_pow_three
  have hlin : HasDerivAt (fun s : ℝ ↦ μ * s) μ t := by
    simpa using (hasDerivAt_id t).const_mul μ
  have hneg_lin : HasDerivAt (fun s : ℝ ↦ -μ * s) (-μ) t := by
    simpa using (hasDerivAt_id t).const_mul (-μ)
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s)) (-μ * Real.exp (-μ * t)) t :=
    ((Real.hasDerivAt_exp (-μ * t)).comp t hneg_lin).congr_deriv (by ring)
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (μ * s)) (μ * Real.cos (μ * t)) t :=
    ((Real.hasDerivAt_sin (μ * t)).comp t hlin).congr_deriv (by ring)
  have hcos : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (μ * s)) (μ * Real.sin (μ * t)) t := by
    have hc : HasDerivAt (fun s : ℝ ↦ Real.cos (μ * s)) (-Real.sin (μ * t) * μ) t :=
      (Real.hasDerivAt_cos (μ * t)).comp t hlin
    exact ((hasDerivAt_const t (1 : ℝ)).fun_sub hc).congr_deriv (by ring)
  have hterm1 := hsin.smul_const K
  have hterm2 := hcos.smul_const (K ^ 2)
  have hpoly :=
    ((hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ)).fun_add hterm1).fun_add hterm2
  have hpoly' :
      HasDerivAt (fun s : ℝ ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) + Real.sin (μ * s) • K +
          (1 - Real.cos (μ * s)) • K ^ 2)
        ((μ * Real.cos (μ * t)) • K + (μ * Real.sin (μ * t)) • K ^ 2) t := by
    exact hpoly.congr_deriv (by simp)
  have hprod := hexp.fun_smul hpoly'
  refine hprod.congr_deriv ?_
  have hA : eraMatrix μ = μ • (K - 1) := by
    dsimp [eraMatrix, K]
    simp
  have halg :
      (K - 1) * (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2) =
        -1 + (Real.cos (μ * t) - Real.sin (μ * t)) • K +
          (Real.cos (μ * t) + Real.sin (μ * t) - 1) • K ^ 2 := by
    calc
      (K - 1) * (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2)
        = K + Real.sin (μ * t) • K ^ 2 + (1 - Real.cos (μ * t)) • K ^ 3 -
            (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2) := by
          rw [sub_mul, one_mul, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm,
            ← sq, ← pow_succ']
      _ = K + Real.sin (μ * t) • K ^ 2 + (1 - Real.cos (μ * t)) • (-K) -
            (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2) := by rw [hK3]
      _ = -1 + (Real.cos (μ * t) - Real.sin (μ * t)) • K +
            (Real.cos (μ * t) + Real.sin (μ * t) - 1) • K ^ 2 := by
          simp only [smul_neg, sub_smul, add_smul, one_smul]
          abel
  calc
    Real.exp (-μ * t) • ((μ * Real.cos (μ * t)) • K + (μ * Real.sin (μ * t)) • K ^ 2) +
        (-μ * Real.exp (-μ * t)) •
          (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2)
      = (μ * Real.exp (-μ * t)) • (Real.cos (μ * t) • K + Real.sin (μ * t) • K ^ 2) -
          (μ * Real.exp (-μ * t)) •
            (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2) := by
        have hneg : -μ * Real.exp (-μ * t) = -(μ * Real.exp (-μ * t)) := by ring
        rw [hneg, neg_smul, ← sub_eq_add_neg]
        congr 1
        simp only [smul_add, smul_smul]
        have hc1 : Real.exp (-μ * t) * (μ * Real.cos (μ * t)) =
            μ * Real.exp (-μ * t) * Real.cos (μ * t) := by ring
        have hs1 : Real.exp (-μ * t) * (μ * Real.sin (μ * t)) =
            μ * Real.exp (-μ * t) * Real.sin (μ * t) := by ring
        rw [hc1, hs1]
    _ = (μ * Real.exp (-μ * t)) •
          (-1 + (Real.cos (μ * t) - Real.sin (μ * t)) • K +
            (Real.cos (μ * t) + Real.sin (μ * t) - 1) • K ^ 2) := by
        rw [← smul_sub]
        congr 1
        simp only [sub_smul, add_smul, one_smul]
        abel
    _ = (μ * Real.exp (-μ * t)) •
          ((K - 1) * (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2)) := by
        rw [halg]
    _ = (μ • (K - 1)) *
          (Real.exp (-μ * t) •
            (1 + Real.sin (μ * t) • K + (1 - Real.cos (μ * t)) • K ^ 2)) := by
        rw [smul_mul_smul_comm]
    _ = eraMatrix μ * eraExp μ t := by
        rw [← hA]
        rfl

open scoped Matrix.Norms.Operator in
/-- Exact closed-form evaluation of the matrix exponential `NormedSpace.exp (t • eraMatrix μ)`. -/
theorem exp_smul_eraMatrix (μ t : ℝ) :
    NormedSpace.exp (t • eraMatrix μ) = eraExp μ t := by
  have huniq := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ : ℝ ↦ eraMatrix μ)
    continuous_const (fun s ↦ hasDerivAt_eraExp μ s) t
  rw [TauCeti.dysonSeriesLeft_const, eraExp_zero, mul_one] at huniq
  exact huniq.symm

/-- Exact dimensionless ERA impulse-response kernel `eraC ⬝ᵥ (exp (t • eraMatrix μ) *ᵥ eraB)`. -/
noncomputable def eraKernelExact (μ t : ℝ) : ℝ :=
  eraC ⬝ᵥ (NormedSpace.exp (t • eraMatrix μ) *ᵥ eraB)

/-- Definitional unfolding of `eraKernelExact`. -/
theorem eraKernelExact_def :
    eraKernelExact = fun μ t : ℝ ↦
      eraC ⬝ᵥ (NormedSpace.exp (t • eraMatrix μ) *ᵥ eraB) := rfl

/-- Evaluation of `eraKernelExact`. -/
@[simp, grind =]
theorem eraKernelExact_apply (μ t : ℝ) :
    eraKernelExact μ t = eraC ⬝ᵥ (NormedSpace.exp (t • eraMatrix μ) *ᵥ eraB) := rfl

private lemma eraC_dotProduct_basis :
    eraC ⬝ᵥ (1 *ᵥ eraB) = 453 / 2500 ∧
      eraC ⬝ᵥ ((eraBaseMatrix + 1) *ᵥ eraB) = 591 / 2500 ∧
      eraC ⬝ᵥ (((eraBaseMatrix + 1) ^ 2) *ᵥ eraB) = -1541 / 2500 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_three, eraC, eraB]
    norm_num
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply,
      eraC, eraB, eraBaseMatrix]
    norm_num
  · rw [sq]
    simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_three, Matrix.add_apply,
      Matrix.one_apply, eraC, eraB, eraBaseMatrix]
    norm_num

/-- Exact analytical formula for `eraC ⬝ᵥ (NormedSpace.exp (t • eraMatrix μ) *ᵥ eraB)` for all
`μ, t : ℝ`. -/
theorem eraC_dotProduct_exp_eraMatrix_mulVec_eraB (μ t : ℝ) :
    eraC ⬝ᵥ (NormedSpace.exp (t • eraMatrix μ) *ᵥ eraB) =
      Real.exp (-μ * t) *
        (-272 / 625 + (1541 / 2500) * Real.cos (μ * t) + (591 / 2500) * Real.sin (μ * t)) := by
  obtain ⟨hc0, hc1, hc2⟩ := eraC_dotProduct_basis
  rw [exp_smul_eraMatrix, eraExp_def]
  dsimp only
  rw [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, dotProduct_smul, dotProduct_add, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hc0, hc1, hc2]
  ring

/-- Analytical formula for `eraKernelExact μ t`. -/
theorem eraKernelExact_eq (μ t : ℝ) :
    eraKernelExact μ t =
      Real.exp (-μ * t) *
        (-272 / 625 + (1541 / 2500) * Real.cos (μ * t) + (591 / 2500) * Real.sin (μ * t)) :=
  eraC_dotProduct_exp_eraMatrix_mulVec_eraB μ t

/-- Rounded analytical ERA kernel with the two-decimal parameter values
`(λ₁, λ₂, λ₃) = (-44/100, 62/100, 24/100)` reported in the paper's parameter table:
`Real.exp (-μ * t) * (-44/100 + (62/100) * Real.cos (μ * t) + (24/100) * Real.sin (μ * t))`. -/
noncomputable def eraKernelTable1 (μ t : ℝ) : ℝ :=
  Real.exp (-μ * t) *
    (-44 / 100 + (62 / 100) * Real.cos (μ * t) + (24 / 100) * Real.sin (μ * t))

/-- Definitional unfolding of `eraKernelTable1`. -/
theorem eraKernelTable1_def :
    eraKernelTable1 = fun μ t : ℝ ↦
      Real.exp (-μ * t) *
        (-44 / 100 + (62 / 100) * Real.cos (μ * t) + (24 / 100) * Real.sin (μ * t)) := rfl

/-- Evaluation of `eraKernelTable1`. -/
@[simp, grind =]
theorem eraKernelTable1_apply (μ t : ℝ) :
    eraKernelTable1 μ t =
      Real.exp (-μ * t) *
        (-44 / 100 + (62 / 100) * Real.cos (μ * t) + (24 / 100) * Real.sin (μ * t)) := rfl

/-- Uniform exponential error bound between the exact matrix-exponential ERA kernel and the
rounded table approximation for all `μ, t : ℝ`:
`|eraKernelExact μ t - eraKernelTable1 μ t| ≤ (12 / 1000) * Real.exp (-μ * t)`. -/
theorem abs_eraKernelExact_sub_eraKernelTable1_le (μ t : ℝ) :
    |eraKernelExact μ t - eraKernelTable1 μ t| ≤ (12 / 1000) * Real.exp (-μ * t) := by
  rw [eraKernelExact_eq, eraKernelTable1_apply, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos (-μ * t)), mul_comm (Real.exp (-μ * t))]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos (-μ * t)).le
  have hdiff :
      (-272 / 625 + (1541 / 2500) * Real.cos (μ * t) + (591 / 2500) * Real.sin (μ * t)) -
          (-44 / 100 + (62 / 100) * Real.cos (μ * t) + (24 / 100) * Real.sin (μ * t)) =
        (12 / 2500) + (-9 / 2500) * Real.cos (μ * t) + (-9 / 2500) * Real.sin (μ * t) := by
    ring
  rw [hdiff]
  have hcos : |Real.cos (μ * t)| ≤ 1 := Real.abs_cos_le_one (μ * t)
  have hsin : |Real.sin (μ * t)| ≤ 1 := Real.abs_sin_le_one (μ * t)
  calc
    |(12 / 2500) + (-9 / 2500) * Real.cos (μ * t) + (-9 / 2500) * Real.sin (μ * t)|
      ≤ |(12 / 2500) + (-9 / 2500) * Real.cos (μ * t)| + |(-9 / 2500) * Real.sin (μ * t)| :=
        abs_add_le _ _
    _ ≤ (|12 / 2500| + |(-9 / 2500) * Real.cos (μ * t)|) + |(-9 / 2500) * Real.sin (μ * t)| := by
        gcongr
        exact abs_add_le _ _
    _ = 12 / 2500 + (9 / 2500) * |Real.cos (μ * t)| + (9 / 2500) * |Real.sin (μ * t)| := by
        rw [abs_mul, abs_mul]
        norm_num
    _ ≤ 12 / 2500 + (9 / 2500) * 1 + (9 / 2500) * 1 := by
        gcongr
    _ = 12 / 1000 := by norm_num

end ERAKernel

end Papers.arxiv_2202_00351
