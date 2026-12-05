module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PorousMedium.HelmholtzKernel
public import Mathlib.Analysis.Distribution.Distribution

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Arsinh
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Point-Source Distributional ODEs and Uniform Exponential-Envelope Bounds

Distributional ordinary differential equations for one-dimensional exponential point-source
kernels on `𝓓'(⊤, ℝ)` and uniform exponential-envelope approximation bounds, formalized from
Sections 2.3 and 3.3 of Richard V. Craster and Bryn Davies, *Asymptotic characterisation of
localised defect modes: Su-Schrieffer-Heeger and related models* (`arXiv:2202.07324v2`).

## Main declarations

- `Papers.arxiv_2202_07324.pointSourceExp`: two-sided exponential point-source kernel
  `(c / (2 * α)) * exp (-α * |η - k|)`, with evaluation API (`pointSourceExp_def`,
  `pointSourceExp_self`, `pointSourceExp_zero_strength`, `pointSourceExp_eq_mul_expGreenKernel`),
  continuity, local and global integrability, and decay at `±∞`.
- `Papers.arxiv_2202_07324.pointSourceExp_distributional_ode`,
  `Papers.arxiv_2202_07324.pointSourceExp_distributional_ode_const`,
  `Papers.arxiv_2202_07324.pointSourceExp_distributional_ode_of_continuous`: exact distributional
  Helmholtz solution identity `f'' - α² f + g(k) δ_k = 0` in `𝓓'(⊤, ℝ)`, deduced from
  `PorousMedium.integral_expGreenKernel_mul_helmholtz`.
- `Papers.arxiv_2202_07324.twoPointSourceExp_distributional_ode`: two-point-source distributional
  superposition solving `f'' - τ² f + cL δ₀ + cR δ_ε = 0` in `𝓓'(⊤, ℝ)` with decay at `±∞`.
- `Papers.arxiv_2202_07324.abs_exp_add_exp_sub_two_exp_midpoint_le`,
  `Papers.arxiv_2202_07324.abs_exp_add_exp_sub_two_exp_midpoint_le_two_mul`,
  `Papers.arxiv_2202_07324.abs_twoPointSourceExp_sub_midpoint_le`: symmetric midpoint expansion
  estimates around `η = ε / 2`.
- `Papers.arxiv_2202_07324.coupledPointSource_distributional_system`,
  `Papers.arxiv_2202_07324.coupledPointSource_consistency`,
  `Papers.arxiv_2202_07324.coupledPointSource_printed_swap_ne`: coupled two-component
  distributional system solution, consistency relation `p₁₂ * p₂₁ = 4 * τ²`, and counterexample to
  the swapped boundary factors in the proof of .
- `Papers.arxiv_2202_07324.abs_exp_neg_mul_sub_exp_neg_mul_le`,
  `Papers.arxiv_2202_07324.abs_pow_sub_exp_neg_mul_le`,
  `Papers.arxiv_2202_07324.abs_pow_natAbs_sub_exp_neg_mul_abs_le`,
  `Papers.arxiv_2202_07324.abs_halfShift_pow_sub_exp_le`,
  `Papers.arxiv_2202_07324.abs_sub_neg_log_hyperbolic_le`,
  `Papers.arxiv_2202_07324.abs_pow_natAbs_sub_exp_hyperbolic_le`,
  `Papers.arxiv_2202_07324.abs_halfShift_pow_sub_exp_hyperbolic_le`: uniform exponential-envelope
  approximation bounds linking transfer-matrix eigenvalue decay to homogenised exponential
  envelopes.

## Source correspondence

- `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`):
  - Lemma 4 (, lines 323–333): `pointSourceExp`,
    `tendsto_pointSourceExp_atTop`, `tendsto_pointSourceExp_atBot`,
    `pointSourceExp_distributional_ode`, `pointSourceExp_distributional_ode_of_continuous`.
  - Equations `\eqref{eq:general_f}` and `\eqref{f_gen_solution}` (lines 318–338):
    `twoPointSourceExp_distributional_ode`.
  - Symmetric midpoint expansion (line 352) and  (lines 342–355):
    `abs_exp_add_exp_sub_two_exp_midpoint_le`, `abs_halfShift_pow_sub_exp_le`,
    `abs_sub_neg_log_hyperbolic_le`.
  - Equation `\eqref{eq:general_f_half}` and  (lines 716–738):
    `coupledPointSource_distributional_system`, `coupledPointSource_consistency`,
    `coupledPointSource_printed_swap_ne`, `abs_pow_sub_exp_neg_mul_le`.

## Formalization notes

- In `SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`), in the proof of
   (lines 731–738), the displayed formulas for `f(\eta)` and
  `g(\eta)` swap `f(0)` and `g(0)` on the right-hand sides (`f(\eta)` is written with `g(0)` and
  `g(\eta)` with `f(0)`). Substituting each component's value at `0` from
  `\eqref{eq:general_f_half}` yields `f(0)` in the formula for `f(\eta)` and `g(0)` in the formula
  for `g(\eta)`, whereas the printed formula fails for `(τ, p₁₂, p₂₁, f₀, g₀) = (1, 4, 1, 2, 1)`
  (`coupledPointSource_printed_swap_ne`). The consistency relation
  `\T_f = \frac{1}{2}\sqrt{(P_0)_{12}(P_0)_{21}}` and theorem statement are unaffected.
-/

@[expose] public section

open Filter MeasureTheory Metric Real Set TopologicalSpace
open scoped ContDiff Distributions Topology

noncomputable section

namespace Papers.arxiv_2202_07324

/-! ### 1. Point-Source Exponential Kernel and Distributional ODE -/

section PointSource

/-- Two-sided exponential point-source kernel `(c / (2 * α)) * exp (-α * |η - k|)` centered at
`k` with decay rate `α` and source strength `c`. -/
def pointSourceExp (k α c : ℝ) (η : ℝ) : ℝ :=
  (c / (2 * α)) * Real.exp (-α * |η - k|)

theorem pointSourceExp_def (k α c η : ℝ) :
    pointSourceExp k α c η = (c / (2 * α)) * Real.exp (-α * |η - k|) := rfl

@[simp, grind =]
theorem pointSourceExp_self (k α c : ℝ) :
    pointSourceExp k α c k = c / (2 * α) := by
  simp [pointSourceExp_def]

@[simp, grind =]
theorem pointSourceExp_zero_strength (k α η : ℝ) :
    pointSourceExp k α 0 η = 0 := by
  simp [pointSourceExp_def]

@[simp]
theorem pointSourceExp_neg_strength (k α c η : ℝ) :
    pointSourceExp k α (-c) η = -pointSourceExp k α c η := by
  simp [pointSourceExp_def, neg_div]

/-- Additivity of `pointSourceExp` in the source strength parameter. -/
theorem pointSourceExp_add_strength (k α c₁ c₂ η : ℝ) :
    pointSourceExp k α (c₁ + c₂) η = pointSourceExp k α c₁ η + pointSourceExp k α c₂ η := by
  simp only [pointSourceExp_def, add_div]
  ring

/-- Scalar multiplicativity of `pointSourceExp` in the source strength parameter. -/
theorem pointSourceExp_mul_strength (k α a c η : ℝ) :
    pointSourceExp k α (a * c) η = a * pointSourceExp k α c η := by
  simp only [pointSourceExp_def]
  ring

/-- Reflection symmetry of `pointSourceExp` about its center `k`. -/
theorem pointSourceExp_symm (k α c δ : ℝ) :
    pointSourceExp k α c (k - δ) = pointSourceExp k α c (k + δ) := by
  simp only [pointSourceExp_def, sub_sub_cancel_left, add_sub_cancel_left, abs_neg]

/-- Nonnegativity of `pointSourceExp` for nonnegative strength `c` and rate `α`. -/
theorem pointSourceExp_nonneg_of_nonneg {α c : ℝ} (hα : 0 ≤ α) (hc : 0 ≤ c) (k η : ℝ) :
    0 ≤ pointSourceExp k α c η := by
  rw [pointSourceExp_def]
  positivity

/-- Representation of `pointSourceExp` in terms of `PorousMedium.expGreenKernel (α⁻¹ ^ 2)` for
`0 < α`. -/
theorem pointSourceExp_eq_mul_expGreenKernel {α : ℝ} (hα : 0 < α) (k c η : ℝ) :
    pointSourceExp k α c η = (c / α ^ 2) * PorousMedium.expGreenKernel (α⁻¹ ^ 2) (η - k) := by
  have hβ : 0 < α⁻¹ ^ 2 := by positivity
  rw [pointSourceExp_def, PorousMedium.expGreenKernel_of_pos hβ,
    Real.sqrt_sq (inv_nonneg.2 hα.le)]
  have hα0 : α ≠ 0 := hα.ne'
  rw [neg_div, div_inv_eq_mul, mul_comm |η - k| α, ← neg_mul]
  field_simp

/-- Continuity of `pointSourceExp k α c` on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_pointSourceExp (k α c : ℝ) : Continuous (pointSourceExp k α c) := by
  have heq : pointSourceExp k α c = fun η ↦ (c / (2 * α)) * Real.exp (-α * |η - k|) :=
    funext fun η ↦ pointSourceExp_def k α c η
  rw [heq]
  fun_prop

/-- Local integrability of `pointSourceExp k α c` with respect to Lebesgue measure on `ℝ`. -/
theorem locallyIntegrable_pointSourceExp (k α c : ℝ) :
    LocallyIntegrable (pointSourceExp k α c) volume :=
  (continuous_pointSourceExp k α c).locallyIntegrable

/-- Global `L¹(ℝ)` integrability of `pointSourceExp k α c` when `0 < α`. -/
theorem integrable_pointSourceExp {α : ℝ} (hα : 0 < α) (k c : ℝ) :
    Integrable (pointSourceExp k α c) volume := by
  have heq : pointSourceExp k α c = fun η ↦ (c / (2 * α)) * Real.exp (-(α * |η - k|)) := by
    ext η
    rw [pointSourceExp_def, neg_mul]
  rw [heq]
  exact ((TauCeti.integrable_exp_neg_mul_abs hα).comp_sub_right k).const_mul _

/-- Decay of `pointSourceExp k α c` at `+∞` when `0 < α`. -/
theorem tendsto_pointSourceExp_atTop {α : ℝ} (hα : 0 < α) (k c : ℝ) :
    Tendsto (pointSourceExp k α c) atTop (𝓝 0) := by
  have hsub : Tendsto (fun η : ℝ ↦ η - k) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-k) tendsto_id
  have habs : Tendsto (fun η : ℝ ↦ |η - k|) atTop atTop :=
    tendsto_abs_atTop_atTop.comp hsub
  have hmul : Tendsto (fun η : ℝ ↦ -(α * |η - k|)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (habs.const_mul_atTop hα)
  have hexp : Tendsto (fun η : ℝ ↦ Real.exp (-α * |η - k|)) atTop (𝓝 0) :=
    (Real.tendsto_exp_atBot.comp hmul).congr fun η ↦ by simp only [Function.comp_apply, neg_mul]
  have heq : pointSourceExp k α c = fun η ↦ (c / (2 * α)) * Real.exp (-α * |η - k|) :=
    funext fun η ↦ pointSourceExp_def k α c η
  rw [heq]
  simpa only [mul_zero] using (tendsto_const_nhds (x := c / (2 * α))).mul hexp

/-- Decay of `pointSourceExp k α c` at `-∞` when `0 < α`. -/
theorem tendsto_pointSourceExp_atBot {α : ℝ} (hα : 0 < α) (k c : ℝ) :
    Tendsto (pointSourceExp k α c) atBot (𝓝 0) := by
  have heq : pointSourceExp k α c = fun η ↦ pointSourceExp (-k) α c (-η) := by
    ext η
    simp only [pointSourceExp_def, sub_neg_eq_add]
    rw [show -η + k = -(η - k) by ring, abs_neg]
  rw [heq]
  exact (tendsto_pointSourceExp_atTop hα (-k) c).comp tendsto_neg_atBot_atTop

private lemma exists_radius_vanishing_of_testFunction (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    ∃ R > 0, ∀ x : ℝ, R ≤ |x| → φ x = 0 := by
  obtain ⟨C, hC⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  refine ⟨max C 0 + 1, by positivity, fun x hx ↦ ?_⟩
  apply image_eq_zero_of_notMem_tsupport
  intro hx_supp
  have hnorm : |x| ≤ C := by simpa [Real.norm_eq_abs] using hC x hx_supp
  linarith [le_max_left C 0]

/-- Distributional second-order ODE for a constant-strength exponential point source:
`∂²(pointSourceExp k α c) - α² · pointSourceExp k α c + c · δ_k = 0` in `𝓓'(⊤, ℝ)`. -/
theorem pointSourceExp_distributional_ode_const (k : ℝ) {α : ℝ} (hα : 0 < α) (c : ℝ) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[2]
        (Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp k α c) volume ⊤) -
      (α ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp k α c) volume ⊤ +
      c • Distribution.delta k = 0 := by
  ext φ
  have hloc : LocallyIntegrableOn (pointSourceExp k α c) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_pointSourceExp k α c).locallyIntegrableOn _
  simp only [add_apply, sub_apply, smul_apply, zero_apply,
    Distribution.iterate_lineDerivOp_apply_apply, Distribution.delta_apply]
  have hsign : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rw [hsign, one_smul, Distribution.ofFun_apply hloc, Distribution.ofFun_apply hloc]
  have hcoe2 : ∀ x : ℝ, ((LineDeriv.lineDerivOp (1 : ℝ))^[2] φ) x = deriv (deriv φ) x := by
    intro x
    have h := congrFun (TestFunction.coe_iterate_lineDerivOp_one φ 2) x
    simpa [Function.iterate_succ_apply'] using h
  simp_rw [smul_eq_mul, hcoe2]
  set ψ₂ : 𝓓((⊤ : Opens ℝ), ℝ) := (LineDeriv.lineDerivOp (1 : ℝ))^[2] φ
  have hcongr : (fun x ↦ deriv (deriv φ) x * pointSourceExp k α c x) =
      fun x ↦ ψ₂ x * pointSourceExp k α c x := funext fun x ↦ by rw [hcoe2 x]
  have hi2 : Integrable (fun x ↦ deriv (deriv φ) x * pointSourceExp k α c x) := by
    rw [hcongr]
    exact (ψ₂.continuous.mul (continuous_pointSourceExp k α c)).integrable_of_hasCompactSupport
      ψ₂.hasCompactSupport.mul_right
  have hi0 : Integrable (fun x ↦ α ^ 2 * (φ x * pointSourceExp k α c x)) :=
    ((φ.continuous.mul (continuous_pointSourceExp k α c)).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_right).const_mul (α ^ 2)
  have hcomb :
      (∫ x, deriv (deriv φ) x * pointSourceExp k α c x) -
          α ^ 2 * ∫ x, φ x * pointSourceExp k α c x =
        -(c * ∫ x, PorousMedium.expGreenKernel (α⁻¹ ^ 2) (x - k) *
          (φ x - α⁻¹ ^ 2 * deriv (deriv φ) x)) := by
    rw [← MeasureTheory.integral_const_mul (α ^ 2) (fun x ↦ φ x * pointSourceExp k α c x),
      ← integral_sub hi2 hi0, ← MeasureTheory.integral_const_mul c, ← integral_neg]
    refine MeasureTheory.integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [pointSourceExp_eq_mul_expGreenKernel hα k c x]
    have hα0 : α ≠ 0 := hα.ne'
    field_simp
    ring
  obtain ⟨R, hR, hsupp⟩ := exists_radius_vanishing_of_testFunction φ
  have hhelm := PorousMedium.integral_expGreenKernel_mul_helmholtz (α := α⁻¹ ^ 2)
    (by positivity) φ.contDiff hR hsupp k
  rw [hcomb, hhelm]
  ring

/-- Distributional second-order ODE for a point source of strength `g k` at `k`:
`∂²(pointSourceExp k α (g k)) - α² · pointSourceExp k α (g k) + g(k) · δ_k = 0` in `𝓓'(⊤, ℝ)`. -/
theorem pointSourceExp_distributional_ode (k : ℝ) {α : ℝ} (hα : 0 < α) (g : ℝ → ℝ) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[2]
        (Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp k α (g k)) volume ⊤) -
      (α ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp k α (g k)) volume ⊤ +
      (g k) • Distribution.delta k = 0 :=
  pointSourceExp_distributional_ode_const k hα (g k)

/-- Multiplication of the Dirac delta distribution at `k` by a continuous function `g` equals
`(g k) • Distribution.delta k` in `𝓓'(⊤, ℝ)`. -/
theorem ofFun_dirac_of_continuous (k : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    Distribution.ofFun (⊤ : Opens ℝ) g (Measure.dirac k) ⊤ = (g k) • Distribution.delta k := by
  ext φ
  have hloc : LocallyIntegrableOn g (⊤ : Opens ℝ) (Measure.dirac k) :=
    hg.locallyIntegrable.locallyIntegrableOn _
  rw [Distribution.ofFun_apply hloc, smul_apply, Distribution.delta_apply]
  have hsm : StronglyMeasurable (fun x ↦ φ x • g x) := (φ.continuous.smul hg).stronglyMeasurable
  rw [MeasureTheory.integral_dirac' _ k hsm]
  simp [smul_eq_mul, mul_comm]

/-- Full point-source solution statement for continuous `g`: `pointSourceExp k α (g k)` is
continuous, decays to `0` at `±∞`, and solves the distributional ODE with forcing
`Distribution.ofFun (⊤ : Opens ℝ) g (Measure.dirac k) ⊤` in `𝓓'(⊤, ℝ)`. -/
theorem pointSourceExp_distributional_ode_of_continuous (k : ℝ) {α : ℝ} (hα : 0 < α)
    {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (pointSourceExp k α (g k)) ∧
      Tendsto (pointSourceExp k α (g k)) atTop (𝓝 0) ∧
      Tendsto (pointSourceExp k α (g k)) atBot (𝓝 0) ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2]
          (Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp k α (g k)) volume ⊤) -
        (α ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp k α (g k)) volume ⊤ +
        Distribution.ofFun (⊤ : Opens ℝ) g (Measure.dirac k) ⊤ = 0 := by
  refine ⟨continuous_pointSourceExp k α (g k), tendsto_pointSourceExp_atTop hα k (g k),
    tendsto_pointSourceExp_atBot hα k (g k), ?_⟩
  rw [ofFun_dirac_of_continuous k hg]
  exact pointSourceExp_distributional_ode k hα g

end PointSource

/-! ### 2. Two-Point-Source Superposition, Midpoint Expansion, and Coupled System -/

section TwoPointSource

/-- Decay at `+∞` of the two-point-source superposition
`pointSourceExp 0 τ cL + pointSourceExp eps τ cR`. -/
theorem tendsto_twoPointSourceExp_atTop {τ : ℝ} (hτ : 0 < τ) (eps cL cR : ℝ) :
    Tendsto (fun η ↦ pointSourceExp 0 τ cL η + pointSourceExp eps τ cR η) atTop (𝓝 0) := by
  simpa only [add_zero] using
    (tendsto_pointSourceExp_atTop hτ 0 cL).add (tendsto_pointSourceExp_atTop hτ eps cR)

/-- Decay at `-∞` of the two-point-source superposition
`pointSourceExp 0 τ cL + pointSourceExp eps τ cR`. -/
theorem tendsto_twoPointSourceExp_atBot {τ : ℝ} (hτ : 0 < τ) (eps cL cR : ℝ) :
    Tendsto (fun η ↦ pointSourceExp 0 τ cL η + pointSourceExp eps τ cR η) atBot (𝓝 0) := by
  simpa only [add_zero] using
    (tendsto_pointSourceExp_atBot hτ 0 cL).add (tendsto_pointSourceExp_atBot hτ eps cR)

/-- Distributional superposition for two point sources at `0` and `eps`:
`f'' - τ² f + cL δ₀ + cR δ_eps = 0` in `𝓓'(⊤, ℝ)`. -/
theorem twoPointSourceExp_distributional_ode {τ : ℝ} (hτ : 0 < τ) (eps cL cR : ℝ) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[2]
        (Distribution.ofFun (⊤ : Opens ℝ)
          (fun η ↦ pointSourceExp 0 τ cL η + pointSourceExp eps τ cR η) volume ⊤) -
      (τ ^ 2) • Distribution.ofFun (⊤ : Opens ℝ)
        (fun η ↦ pointSourceExp 0 τ cL η + pointSourceExp eps τ cR η) volume ⊤ +
      cL • Distribution.delta 0 + cR • Distribution.delta eps = 0 := by
  set T₁ : 𝓓'((⊤ : Opens ℝ), ℝ) :=
    Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp 0 τ cL) volume ⊤
  set T₂ : 𝓓'((⊤ : Opens ℝ), ℝ) :=
    Distribution.ofFun (⊤ : Opens ℝ) (pointSourceExp eps τ cR) volume ⊤
  have hloc₁ : LocallyIntegrableOn (pointSourceExp 0 τ cL) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_pointSourceExp 0 τ cL).locallyIntegrableOn _
  have hloc₂ : LocallyIntegrableOn (pointSourceExp eps τ cR) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_pointSourceExp eps τ cR).locallyIntegrableOn _
  have hsum : Distribution.ofFun (⊤ : Opens ℝ)
      (fun η ↦ pointSourceExp 0 τ cL η + pointSourceExp eps τ cR η) volume ⊤ = T₁ + T₂ :=
    Distribution.ofFun_add hloc₁ hloc₂
  have hderiv_add :
      (LineDeriv.lineDerivOp (1 : ℝ))^[2] (T₁ + T₂) =
        (LineDeriv.lineDerivOp (1 : ℝ))^[2] T₁ + (LineDeriv.lineDerivOp (1 : ℝ))^[2] T₂ := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply,
      LineDerivAdd.lineDerivOp_add]
  rw [hsum, hderiv_add, smul_add]
  have h1 := pointSourceExp_distributional_ode_const 0 hτ cL
  have h2 := pointSourceExp_distributional_ode_const eps hτ cR
  calc
    (LineDeriv.lineDerivOp (1 : ℝ))^[2] T₁ + (LineDeriv.lineDerivOp (1 : ℝ))^[2] T₂ -
        (τ ^ 2 • T₁ + τ ^ 2 • T₂) + cL • Distribution.delta 0 + cR • Distribution.delta eps
      = ((LineDeriv.lineDerivOp (1 : ℝ))^[2] T₁ - τ ^ 2 • T₁ + cL • Distribution.delta 0) +
        ((LineDeriv.lineDerivOp (1 : ℝ))^[2] T₂ - τ ^ 2 • T₂ + cR • Distribution.delta eps) := by
        abel
    _ = 0 + 0 := by rw [h1, h2]
    _ = 0 := add_zero 0

private lemma abs_exp_sub_one_le {u M : ℝ} (hu : |u| ≤ M) :
    |Real.exp u - 1| ≤ M * Real.exp M := by
  have hM : 0 ≤ M := (abs_nonneg u).trans hu
  rcases le_total 0 u with hu0 | hu0
  · rw [abs_of_nonneg hu0] at hu
    have hexp_ge : 1 ≤ Real.exp u := Real.one_le_exp hu0
    rw [abs_of_nonneg (sub_nonneg.2 hexp_ge)]
    have h1 : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have h2 : Real.exp u - 1 = Real.exp u * (1 - Real.exp (-u)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [h2]
    calc Real.exp u * (1 - Real.exp (-u))
        ≤ Real.exp u * u := mul_le_mul_of_nonneg_left h1 (Real.exp_pos u).le
      _ ≤ Real.exp M * M := mul_le_mul (Real.exp_le_exp.2 hu) hu hu0 (Real.exp_pos M).le
      _ = M * Real.exp M := mul_comm _ _
  · have hexp_le : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 hu0
    rw [abs_of_nonpos (sub_nonpos.2 hexp_le), neg_sub]
    rw [abs_of_nonpos hu0] at hu
    have h1 : 1 - Real.exp u ≤ -u := by linarith [Real.add_one_le_exp u]
    have hMexp : 1 ≤ Real.exp M := Real.one_le_exp hM
    calc 1 - Real.exp u
        ≤ -u := h1
      _ ≤ M := hu
      _ ≤ M * Real.exp M := le_mul_of_one_le_right hM hMexp

private lemma abs_exp_sub_midpoint_half_le {τ ε : ℝ} (hτ : 0 ≤ τ)
    (a b : ℝ) (hab : |a - b| ≤ ε / 2) :
    |Real.exp (-τ * |a|) - Real.exp (-τ * |b|)| ≤
      (τ * ε / 2) * Real.exp (-τ * |b|) * Real.exp (τ * ε / 2) := by
  have hexp_diff : Real.exp (-τ * |a|) - Real.exp (-τ * |b|) =
      Real.exp (-τ * |b|) * (Real.exp (-τ * (|a| - |b|)) - 1) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [hexp_diff, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hu : |-τ * (|a| - |b|)| ≤ τ * ε / 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hτ]
    have htri : abs (|a| - |b|) ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
    calc τ * abs (|a| - |b|) ≤ τ * |a - b| := mul_le_mul_of_nonneg_left htri hτ
      _ ≤ τ * (ε / 2) := mul_le_mul_of_nonneg_left hab hτ
      _ = τ * ε / 2 := by ring
  have hbd := abs_exp_sub_one_le hu
  calc Real.exp (-τ * |b|) * |Real.exp (-τ * (|a| - |b|)) - 1|
      ≤ Real.exp (-τ * |b|) * ((τ * ε / 2) * Real.exp (τ * ε / 2)) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = (τ * ε / 2) * Real.exp (-τ * |b|) * Real.exp (τ * ε / 2) := by ring

/-- Symmetric midpoint expansion bound around `η = ε / 2` for a pair of unit-amplitude
exponential point sources at `0` and `ε`. -/
theorem abs_exp_add_exp_sub_two_exp_midpoint_le {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε) (η : ℝ) :
    |Real.exp (-τ * |η|) + Real.exp (-τ * |η - ε|) - 2 * Real.exp (-τ * |η - ε / 2|)| ≤
      (τ * ε) * Real.exp (-τ * |η - ε / 2|) * Real.exp (τ * ε / 2) := by
  have hsplit :
      Real.exp (-τ * |η|) + Real.exp (-τ * |η - ε|) - 2 * Real.exp (-τ * |η - ε / 2|) =
        (Real.exp (-τ * |η|) - Real.exp (-τ * |η - ε / 2|)) +
          (Real.exp (-τ * |η - ε|) - Real.exp (-τ * |η - ε / 2|)) := by ring
  have h1 := abs_exp_sub_midpoint_half_le hτ η (η - ε / 2) (by
    rw [show η - (η - ε / 2) = ε / 2 by ring, abs_of_nonneg (by positivity : 0 ≤ ε / 2)])
  have h2 := abs_exp_sub_midpoint_half_le hτ (η - ε) (η - ε / 2) (by
    rw [show (η - ε) - (η - ε / 2) = -(ε / 2) by ring, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ ε / 2)])
  rw [hsplit]
  calc
    |(Real.exp (-τ * |η|) - Real.exp (-τ * |η - ε / 2|)) +
        (Real.exp (-τ * |η - ε|) - Real.exp (-τ * |η - ε / 2|))|
      ≤ |Real.exp (-τ * |η|) - Real.exp (-τ * |η - ε / 2|)| +
          |Real.exp (-τ * |η - ε|) - Real.exp (-τ * |η - ε / 2|)| := abs_add_le _ _
    _ ≤ (τ * ε / 2) * Real.exp (-τ * |η - ε / 2|) * Real.exp (τ * ε / 2) +
          (τ * ε / 2) * Real.exp (-τ * |η - ε / 2|) * Real.exp (τ * ε / 2) := add_le_add h1 h2
    _ = (τ * ε) * Real.exp (-τ * |η - ε / 2|) * Real.exp (τ * ε / 2) := by ring

/-- Uniform `O(τ * ε)` midpoint expansion bound around `η = ε / 2` when `τ * ε ≤ 1`. -/
theorem abs_exp_add_exp_sub_two_exp_midpoint_le_two_mul {τ ε : ℝ} (hτ : 0 ≤ τ) (hε : 0 ≤ ε)
    (hτε : τ * ε ≤ 1) (η : ℝ) :
    |Real.exp (-τ * |η|) + Real.exp (-τ * |η - ε|) - 2 * Real.exp (-τ * |η - ε / 2|)| ≤
      2 * (τ * ε) := by
  have hbase := abs_exp_add_exp_sub_two_exp_midpoint_le hτ hε η
  have hexp_decay : Real.exp (-τ * |η - ε / 2|) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hτ) (abs_nonneg _))
  have hexp_half_sq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact Real.exp_one_lt_d9.trans (by norm_num)
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_τε : Real.exp (τ * ε / 2) ≤ 2 :=
    (Real.exp_le_exp.2 (by linarith)).trans hexp_half
  have hmul_le : (τ * ε) * Real.exp (-τ * |η - ε / 2|) * Real.exp (τ * ε / 2) ≤
      (τ * ε) * 1 * 2 := by
    have hnonneg : 0 ≤ (τ * ε) * Real.exp (-τ * |η - ε / 2|) :=
      mul_nonneg (mul_nonneg hτ hε) (Real.exp_pos _).le
    calc (τ * ε) * Real.exp (-τ * |η - ε / 2|) * Real.exp (τ * ε / 2)
        ≤ (τ * ε) * Real.exp (-τ * |η - ε / 2|) * 2 :=
          mul_le_mul_of_nonneg_left hexp_τε hnonneg
      _ ≤ (τ * ε) * 1 * 2 := by gcongr
  linarith

/-- Symmetric midpoint expansion bound for two equal-strength `pointSourceExp` kernels at `0`
and `ε` around `η = ε / 2`. -/
theorem abs_twoPointSourceExp_sub_midpoint_le {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 ≤ ε) (c η : ℝ) :
    |pointSourceExp 0 τ c η + pointSourceExp ε τ c η - 2 * pointSourceExp (ε / 2) τ c η| ≤
      (|c| * ε / 2) * Real.exp (-τ * |η - ε / 2|) * Real.exp (τ * ε / 2) := by
  have hfact :
      pointSourceExp 0 τ c η + pointSourceExp ε τ c η - 2 * pointSourceExp (ε / 2) τ c η =
        (c / (2 * τ)) *
          (Real.exp (-τ * |η|) + Real.exp (-τ * |η - ε|) - 2 * Real.exp (-τ * |η - ε / 2|)) := by
    simp only [pointSourceExp_def, sub_zero]
    ring
  rw [hfact, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * τ)]
  have hmid := abs_exp_add_exp_sub_two_exp_midpoint_le hτ.le hε η
  have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ |c| / (2 * τ))
  have hτ0 : τ ≠ 0 := hτ.ne'
  refine hmul.trans_eq ?_
  field_simp

/-- Coupled two-component distributional system solution from compatible boundary values
`2 * τ * f₀ = p₁₂ * g₀` and `2 * τ * g₀ = p₂₁ * f₀`. -/
theorem coupledPointSource_distributional_system_of_compat {τ p₁₂ p₂₁ f₀ g₀ : ℝ} (hτ : 0 < τ)
    (hf₀ : 2 * τ * f₀ = p₁₂ * g₀) (hg₀ : 2 * τ * g₀ = p₂₁ * f₀) :
    let f : ℝ → ℝ := pointSourceExp 0 τ (p₁₂ * g₀)
    let g : ℝ → ℝ := pointSourceExp 0 τ (p₂₁ * f₀)
    f 0 = f₀ ∧ g 0 = g₀ ∧
      Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2] (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤) -
          (τ ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ +
          (p₁₂ * g 0) • Distribution.delta 0 = 0 ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2] (Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤) -
          (τ ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤ +
          (p₂₁ * f 0) • Distribution.delta 0 = 0 := by
  intro f g
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hf_zero : f 0 = f₀ := by
    dsimp only [f]
    rw [pointSourceExp_self, ← hf₀]
    field_simp
  have hg_zero : g 0 = g₀ := by
    dsimp only [g]
    rw [pointSourceExp_self, ← hg₀]
    field_simp
  refine ⟨hf_zero, hg_zero,
    tendsto_pointSourceExp_atTop hτ 0 (p₁₂ * g₀),
    tendsto_pointSourceExp_atBot hτ 0 (p₁₂ * g₀),
    tendsto_pointSourceExp_atTop hτ 0 (p₂₁ * f₀),
    tendsto_pointSourceExp_atBot hτ 0 (p₂₁ * f₀), ?_, ?_⟩
  · rw [hg_zero]
    exact pointSourceExp_distributional_ode_const 0 hτ (p₁₂ * g₀)
  · rw [hf_zero]
    exact pointSourceExp_distributional_ode_const 0 hτ (p₂₁ * f₀)

/-- Coupled two-component distributional system solution under the spectral consistency relation
`p₁₂ * p₂₁ = 4 * τ ^ 2` and `2 * τ * f₀ = p₁₂ * g₀`. -/
theorem coupledPointSource_distributional_system {τ p₁₂ p₂₁ f₀ g₀ : ℝ} (hτ : 0 < τ)
    (hp : p₁₂ * p₂₁ = 4 * τ ^ 2) (hf₀ : 2 * τ * f₀ = p₁₂ * g₀) :
    let f : ℝ → ℝ := pointSourceExp 0 τ (p₁₂ * g₀)
    let g : ℝ → ℝ := pointSourceExp 0 τ (p₂₁ * f₀)
    f 0 = f₀ ∧ g 0 = g₀ ∧
      Tendsto f atTop (𝓝 0) ∧ Tendsto f atBot (𝓝 0) ∧
      Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2] (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤) -
          (τ ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ +
          (p₁₂ * g 0) • Distribution.delta 0 = 0 ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2] (Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤) -
          (τ ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤ +
          (p₂₁ * f 0) • Distribution.delta 0 = 0 := by
  have hp12 : p₁₂ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hp
    nlinarith
  have hg₀ : 2 * τ * g₀ = p₂₁ * f₀ := by
    apply mul_left_cancel₀ hp12
    calc p₁₂ * (2 * τ * g₀)
        = 2 * τ * (p₁₂ * g₀) := by ring
      _ = 2 * τ * (2 * τ * f₀) := by rw [hf₀]
      _ = (4 * τ ^ 2) * f₀ := by ring
      _ = (p₁₂ * p₂₁) * f₀ := by rw [hp]
      _ = p₁₂ * (p₂₁ * f₀) := by ring
  exact coupledPointSource_distributional_system_of_compat hτ hf₀ hg₀

/-- Consistency necessity for the coupled two-component point-source ansatz: any nontrivial
solution pair `(f, g)` satisfying `f 0 = f₀` and `g 0 = g₀` enforces `p₁₂ * p₂₁ = 4 * τ ^ 2`. -/
theorem coupledPointSource_consistency {τ p₁₂ p₂₁ f₀ g₀ : ℝ} (hτ : 0 < τ)
    (hf : pointSourceExp 0 τ (p₁₂ * g₀) 0 = f₀)
    (hg : pointSourceExp 0 τ (p₂₁ * f₀) 0 = g₀)
    (hne : f₀ ≠ 0 ∨ g₀ ≠ 0) :
    p₁₂ * p₂₁ = 4 * τ ^ 2 := by
  have hτ2 : 2 * τ ≠ 0 := by positivity
  rw [pointSourceExp_self, div_eq_iff hτ2] at hf hg
  rcases hne with hf0 | hg0
  · refine (mul_right_cancel₀ hf0 ?_).symm
    linear_combination -(2 * τ) * hf - p₁₂ * hg
  · refine (mul_right_cancel₀ hg0 ?_).symm
    linear_combination -(2 * τ) * hg - p₂₁ * hf

/-- Counterexample showing that the swapped boundary formulas
`(p₁₂ * p₂₁ * g₀ / (4 * τ²)) * e^(-τ |η|)` and `(p₁₂ * p₂₁ * f₀ / (4 * τ²)) * e^(-τ |η|)` from
the proof of  fail at `η = 0` for the valid coupled system
`(τ, p₁₂, p₂₁, f₀, g₀) = (1, 4, 1, 2, 1)`, whereas the unswapped coupled solution satisfies the
distributional ODEs and `f 0 = f₀`, `g 0 = g₀`. -/
theorem coupledPointSource_printed_swap_ne :
    let f : ℝ → ℝ := pointSourceExp 0 1 (4 * 1)
    let g : ℝ → ℝ := pointSourceExp 0 1 (1 * 2)
    f 0 = 2 ∧ g 0 = 1 ∧ (4 : ℝ) * 1 = 4 * (1 : ℝ) ^ 2 ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2] (Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤) -
        ((1 : ℝ) ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) f volume ⊤ +
        (4 * g 0) • Distribution.delta 0 = 0 ∧
      (LineDeriv.lineDerivOp (1 : ℝ))^[2] (Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤) -
        ((1 : ℝ) ^ 2) • Distribution.ofFun (⊤ : Opens ℝ) g volume ⊤ +
        (1 * f 0) • Distribution.delta 0 = 0 ∧
      ((4 : ℝ) * 1 * 1 / (4 * (1 : ℝ) ^ 2)) * Real.exp (-1 * |0|) ≠ f 0 ∧
      ((4 : ℝ) * 1 * 2 / (4 * (1 : ℝ) ^ 2)) * Real.exp (-1 * |0|) ≠ g 0 := by
  have hsys := coupledPointSource_distributional_system (τ := 1) (p₁₂ := 4) (p₂₁ := 1)
    (f₀ := 2) (g₀ := 1) zero_lt_one (by norm_num) (by norm_num)
  refine ⟨hsys.1, hsys.2.1, by norm_num, hsys.2.2.2.2.2.2.1, hsys.2.2.2.2.2.2.2, ?_, ?_⟩
  · rw [hsys.1]; norm_num
  · rw [hsys.2.1]; norm_num

end TwoPointSource

/-! ### 3. Uniform Exponential-Envelope Asymptotic Lemmas -/

section ExponentialEnvelope

/-- Uniform comparison between two decaying exponentials `exp (-a * x)` and `exp (-b * x)`
over all `x ≥ 0`. -/
theorem abs_exp_neg_mul_sub_exp_neg_mul_le {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 ≤ x) :
    |Real.exp (-a * x) - Real.exp (-b * x)| ≤ |a - b| / (Real.exp 1 * min a b) := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b, min_comm]
    exact this hb ha (le_of_not_ge hab)
  have hmin : min a b = a := min_eq_left hab
  have habs : |a - b| = b - a := by rw [abs_of_nonpos (sub_nonpos.2 hab), neg_sub]
  rw [hmin, habs]
  have hdiff_le : Real.exp (-b * x) ≤ Real.exp (-a * x) := Real.exp_le_exp.2 (by nlinarith)
  rw [abs_of_nonneg (sub_nonneg.2 hdiff_le)]
  have hfactor : Real.exp (-a * x) - Real.exp (-b * x) =
      Real.exp (-a * x) * (1 - Real.exp (-(b - a) * x)) := by
    rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
  have hexp1 : 1 - Real.exp (-(b - a) * x) ≤ (b - a) * x := by
    linarith [Real.add_one_le_exp (-(b - a) * x)]
  have hpeak : (a * x) * Real.exp (-(a * x)) ≤ (Real.exp 1)⁻¹ := by
    simpa [Real.exp_neg] using Real.mul_exp_neg_le_exp_neg_one (a * x)
  have ha0 : a ≠ 0 := ha.ne'
  calc Real.exp (-a * x) - Real.exp (-b * x)
      = Real.exp (-a * x) * (1 - Real.exp (-(b - a) * x)) := hfactor
    _ ≤ Real.exp (-a * x) * ((b - a) * x) := mul_le_mul_of_nonneg_left hexp1 (Real.exp_pos _).le
    _ = ((b - a) / a) * ((a * x) * Real.exp (-(a * x))) := by rw [neg_mul]; field_simp
    _ ≤ ((b - a) / a) * (Real.exp 1)⁻¹ :=
        mul_le_mul_of_nonneg_left hpeak (div_nonneg (sub_nonneg.2 hab) ha.le)
    _ = (b - a) / (Real.exp 1 * a) := by field_simp

/-- Uniform comparison between geometric decay `lam ^ n` (`0 < lam < 1`) and exponential decay
`exp (-r * n)` over all `n : ℕ`. -/
theorem abs_pow_sub_exp_neg_mul_le {lam r : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hr : 0 < r) (n : ℕ) :
    |lam ^ n - Real.exp (-r * n)| ≤ |-Real.log lam - r| / (Real.exp 1 * min (-Real.log lam) r) := by
  have ha : 0 < -Real.log lam := neg_pos.2 (Real.log_neg hlam_pos hlam_lt)
  have hpow : lam ^ n = Real.exp (-(-Real.log lam) * (n : ℝ)) := by
    conv_lhs => rw [← Real.exp_log hlam_pos]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hpow]
  exact abs_exp_neg_mul_sub_exp_neg_mul_le ha hr (Nat.cast_nonneg n)

/-- Uniform comparison between geometric decay `lam ^ n.natAbs` (`0 < lam < 1`) and two-sided
exponential decay `exp (-r * |n|)` over all `n : ℤ`. -/
theorem abs_pow_natAbs_sub_exp_neg_mul_abs_le {lam r : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hr : 0 < r) (n : ℤ) :
    |lam ^ n.natAbs - Real.exp (-r * |(n : ℝ)|)| ≤
      |-Real.log lam - r| / (Real.exp 1 * min (-Real.log lam) r) := by
  have hcast : |(n : ℝ)| = (n.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [hcast]
  exact abs_pow_sub_exp_neg_mul_le hlam_pos hlam_lt hr n.natAbs

/-- Uniform half-shifted comparison between `lam ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs)`
and `exp (-r * |n - 1 / 2|)` over all `n : ℤ`. -/
theorem abs_halfShift_pow_sub_exp_le {lam r : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hr : 0 < r) (n : ℤ) :
    |lam ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) - Real.exp (-r * |(n : ℝ) - 1 / 2|)| ≤
      r / 2 + |-Real.log lam - r| / (Real.exp 1 * min (-Real.log lam) r) := by
  set m : ℕ := if 1 ≤ n then n.natAbs - 1 else n.natAbs
  have hm_abs : |(n : ℝ) - 1 / 2| = (m : ℝ) + 1 / 2 := by
    by_cases hn : 1 ≤ n
    · have hnat_ge : 1 ≤ n.natAbs := by omega
      have hncast : (n : ℝ) = (n.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega : 0 ≤ n)]
      have hmcast : (m : ℝ) = (n : ℝ) - 1 := by
        rw [show m = n.natAbs - 1 by simp [m, hn], Nat.cast_sub hnat_ge, Nat.cast_one, hncast]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [abs_of_nonneg (by linarith), hmcast]
      ring
    · have hn_le : n ≤ 0 := by omega
      have hncast : (n : ℝ) = -(n.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos hn_le, Int.cast_neg, neg_neg]
      have hn0 : (n : ℝ) ≤ 0 := by exact_mod_cast hn_le
      rw [abs_of_nonpos (by linarith), show m = n.natAbs by simp [m, hn], hncast]
      ring
  have hexp_half : Real.exp (-r * |(n : ℝ) - 1 / 2|) =
      Real.exp (-r * (m : ℝ)) * Real.exp (-r / 2) := by
    rw [hm_abs, ← Real.exp_add]
    congr 1
    ring
  have h1 := abs_pow_sub_exp_neg_mul_le hlam_pos hlam_lt hr m
  have h2 : |Real.exp (-r * (m : ℝ)) - Real.exp (-r * (m : ℝ)) * Real.exp (-r / 2)| ≤ r / 2 := by
    rw [show Real.exp (-r * (m : ℝ)) - Real.exp (-r * (m : ℝ)) * Real.exp (-r / 2) =
        Real.exp (-r * (m : ℝ)) * (1 - Real.exp (-r / 2)) by ring]
    have hexp_half_le : Real.exp (-r / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hexp_half_le))]
    have hexp_le1 : Real.exp (-r * (m : ℝ)) ≤ 1 := Real.exp_le_one_iff.2
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hr.le) (Nat.cast_nonneg m))
    have h1_sub : 1 - Real.exp (-r / 2) ≤ r / 2 := by linarith [Real.add_one_le_exp (-r / 2)]
    exact (mul_le_mul hexp_le1 h1_sub (sub_nonneg.2 hexp_half_le) zero_le_one).trans_eq (one_mul _)
  have htri : |lam ^ m - Real.exp (-r * |(n : ℝ) - 1 / 2|)| ≤
      |lam ^ m - Real.exp (-r * (m : ℝ))| +
        |Real.exp (-r * (m : ℝ)) - Real.exp (-r * (m : ℝ)) * Real.exp (-r / 2)| := by
    rw [hexp_half]
    exact abs_sub_le _ _ _
  linarith

/-- Coarse half-shifted uniform comparison bound without the `Real.exp 1` factor. -/
theorem abs_halfShift_pow_sub_exp_le_add_div {lam r : ℝ} (hlam_pos : 0 < lam) (hlam_lt : lam < 1)
    (hr : 0 < r) (n : ℤ) :
    |lam ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) - Real.exp (-r * |(n : ℝ) - 1 / 2|)| ≤
      r / 2 + |-Real.log lam - r| / min (-Real.log lam) r := by
  have hsharp := abs_halfShift_pow_sub_exp_le hlam_pos hlam_lt hr n
  have ha : 0 < -Real.log lam := neg_pos.2 (Real.log_neg hlam_pos hlam_lt)
  have hmin : 0 < min (-Real.log lam) r := lt_min ha hr
  have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hdiv : |-Real.log lam - r| / (Real.exp 1 * min (-Real.log lam) r) ≤
      |-Real.log lam - r| / min (-Real.log lam) r := by
    gcongr
    exact le_mul_of_one_le_left hmin.le hexp1
  linarith

private lemma le_of_deriv_le_on_Ico {f f' B B' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hB : ∀ x, HasDerivAt B (B' x) x)
    (h0 : f 0 ≤ B 0) (hle : ∀ x ∈ Ico (0 : ℝ) b, f' x ≤ B' x) :
    f b ≤ B b :=
  image_le_of_deriv_right_le_deriv_boundary
    (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
    h0 (fun x _ ↦ (hB x).continuousAt.continuousWithinAt) (fun x _ ↦ (hB x).hasDerivWithinAt)
    hle (right_mem_Icc.2 hb)

/-- Hyperbolic decay-rate approximation lemma: for `1 < t`, letting `lam := t - √(t² - 1)` and
`μ := √(t² - 1)`, we have `0 < lam < 1`, `0 < μ`, `lam⁻¹ = t + μ`, and
`0 ≤ μ - (-log lam) ≤ μ³ / 6`. -/
theorem abs_sub_neg_log_hyperbolic_le {t : ℝ} (ht : 1 < t) :
    let lam := t - Real.sqrt (t ^ 2 - 1)
    let μ := Real.sqrt (t ^ 2 - 1)
    0 < lam ∧ lam < 1 ∧ 0 < μ ∧ lam⁻¹ = t + μ ∧
      0 ≤ μ - (-Real.log lam) ∧ μ - (-Real.log lam) ≤ μ ^ 3 / 6 := by
  intro lam μ
  have ht2 : 0 < t ^ 2 - 1 := by nlinarith
  have hμ_pos : 0 < μ := Real.sqrt_pos.2 ht2
  have hμ_sq : μ ^ 2 = t ^ 2 - 1 := Real.sq_sqrt ht2.le
  have hprod : lam * (t + μ) = 1 := by dsimp only [lam]; nlinarith [hμ_sq]
  have hlam_pos : 0 < lam := by nlinarith
  have hinv : lam⁻¹ = t + μ := inv_eq_of_mul_eq_one_right hprod
  have hlam_lt : lam < 1 := by rw [← inv_inv lam, hinv]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have ht_sqrt : t = Real.sqrt (1 + μ ^ 2) := by
    rw [show 1 + μ ^ 2 = t ^ 2 by linarith [hμ_sq], Real.sqrt_sq (by linarith)]
  have hlog : -Real.log lam = Real.arsinh μ := by
    rw [← Real.log_inv, hinv, ht_sqrt, add_comm (Real.sqrt _), ← Real.exp_arsinh μ, Real.log_exp]
  have hF_deriv : ∀ u : ℝ, HasDerivAt (fun x ↦ x - Real.arsinh x)
      (1 - (Real.sqrt (1 + u ^ 2))⁻¹) u := fun u ↦
    (hasDerivAt_id u).sub (Real.hasDerivAt_arsinh u)
  have hB_deriv : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ x ^ 3 / 6) (u ^ 2 / 2) u := fun u ↦ by
    convert ((hasDerivAt_pow 3 u).div_const 6) using 1
    ring
  have hlow_bound : 0 ≤ μ - Real.arsinh μ :=
    le_of_deriv_le_on_Ico hμ_pos.le (fun u ↦ hasDerivAt_const u 0) hF_deriv (by simp) fun u _ ↦ by
      have hge : 1 ≤ Real.sqrt (1 + u ^ 2) :=
        Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg u))
      linarith [inv_le_one_of_one_le₀ hge]
  have hupp_bound : μ - Real.arsinh μ ≤ μ ^ 3 / 6 :=
    le_of_deriv_le_on_Ico hμ_pos.le hF_deriv hB_deriv (by simp) fun u _ ↦ by
      have hge : 1 ≤ Real.sqrt (1 + u ^ 2) :=
        Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg u))
      have hsq : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
      have hsqrt_pos : 0 < Real.sqrt (1 + u ^ 2) := by positivity
      have hid : 1 - (Real.sqrt (1 + u ^ 2))⁻¹ =
          u ^ 2 / (Real.sqrt (1 + u ^ 2) * (Real.sqrt (1 + u ^ 2) + 1)) := by
        field_simp
        nlinarith [hsq]
      rw [hid]
      exact div_le_div_of_nonneg_left (sq_nonneg u) zero_lt_two (by nlinarith)
  rw [hlog]
  exact ⟨hlam_pos, hlam_lt, hμ_pos, hinv, hlow_bound, hupp_bound⟩

private lemma hyperbolic_log_ratio_le {t : ℝ} (ht : 1 < t)
    (hμ : Real.sqrt (t ^ 2 - 1) ^ 2 ≤ 3) :
    let lam := t - Real.sqrt (t ^ 2 - 1)
    let μ := Real.sqrt (t ^ 2 - 1)
    |-Real.log lam - μ| / min (-Real.log lam) μ ≤ μ ^ 2 / 3 := by
  intro lam μ
  obtain ⟨_, _, hμ_pos, _, hlow, hupp⟩ := abs_sub_neg_log_hyperbolic_le ht
  have hdiff_nonneg : 0 ≤ μ - (-Real.log lam) := hlow
  have hlog_ge : μ / 2 ≤ -Real.log lam := by
    have hcube : μ ^ 3 / 6 ≤ μ / 2 := by
      have : μ ^ 3 ≤ 3 * μ := by
        calc μ ^ 3 = μ * μ ^ 2 := by ring
          _ ≤ μ * 3 := mul_le_mul_of_nonneg_left hμ hμ_pos.le
          _ = 3 * μ := mul_comm _ _
      linarith
    linarith
  have hmin_ge : μ / 2 ≤ min (-Real.log lam) μ := le_min hlog_ge (by linarith)
  have habs_eq : |-Real.log lam - μ| = μ - (-Real.log lam) := by
    rw [abs_sub_comm, abs_of_nonneg hdiff_nonneg]
  rw [habs_eq]
  calc (μ - (-Real.log lam)) / min (-Real.log lam) μ
      ≤ (μ ^ 3 / 6) / (μ / 2) :=
        div_le_div₀ (by positivity) hupp (by positivity) hmin_ge
    _ = μ ^ 2 / 3 := by
        have hμ0 : μ ≠ 0 := hμ_pos.ne'
        field_simp
        ring

/-- Combined unshifted hyperbolic-rate uniform bound for `1 < t` with `t² - 1 ≤ 3`:
`|lam ^ n.natAbs - exp (-μ * |n|)| ≤ μ² / 3` uniformly in `n : ℤ`. -/
theorem abs_pow_natAbs_sub_exp_hyperbolic_le {t : ℝ} (ht : 1 < t)
    (hμ : Real.sqrt (t ^ 2 - 1) ^ 2 ≤ 3) (n : ℤ) :
    let lam := t - Real.sqrt (t ^ 2 - 1)
    let μ := Real.sqrt (t ^ 2 - 1)
    |lam ^ n.natAbs - Real.exp (-μ * |(n : ℝ)|)| ≤ μ ^ 2 / 3 := by
  intro lam μ
  obtain ⟨hlam_pos, hlam_lt, hμ_pos, _, _, _⟩ := abs_sub_neg_log_hyperbolic_le ht
  have hbd := abs_pow_natAbs_sub_exp_neg_mul_abs_le hlam_pos hlam_lt hμ_pos n
  have ha : 0 < -Real.log lam := neg_pos.2 (Real.log_neg hlam_pos hlam_lt)
  have hmin_pos : 0 < min (-Real.log lam) μ := lt_min ha hμ_pos
  have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hdiv : |-Real.log lam - μ| / (Real.exp 1 * min (-Real.log lam) μ) ≤
      |-Real.log lam - μ| / min (-Real.log lam) μ := by
    gcongr
    exact le_mul_of_one_le_left hmin_pos.le hexp1
  exact hbd.trans (hdiv.trans (hyperbolic_log_ratio_le ht hμ))

/-- Combined half-shifted hyperbolic-rate uniform bound for `1 < t` with `t² - 1 ≤ 3`:
`|lam ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) - exp (-μ * |n - 1 / 2|)| ≤ μ / 2 + μ² / 3`
uniformly in `n : ℤ`. -/
theorem abs_halfShift_pow_sub_exp_hyperbolic_le {t : ℝ} (ht : 1 < t)
    (hμ : Real.sqrt (t ^ 2 - 1) ^ 2 ≤ 3) (n : ℤ) :
    let lam := t - Real.sqrt (t ^ 2 - 1)
    let μ := Real.sqrt (t ^ 2 - 1)
    |lam ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) - Real.exp (-μ * |(n : ℝ) - 1 / 2|)| ≤
      μ / 2 + μ ^ 2 / 3 := by
  intro lam μ
  obtain ⟨hlam_pos, hlam_lt, hμ_pos, _, _, _⟩ := abs_sub_neg_log_hyperbolic_le ht
  have hbd := abs_halfShift_pow_sub_exp_le_add_div hlam_pos hlam_lt hμ_pos n
  linarith [hyperbolic_log_ratio_le ht hμ]

/-- Unconditional unshifted hyperbolic-rate uniform bound for all `1 < t`:
`|lam ^ n.natAbs - exp (-μ * |n|)| ≤ μ² / 3` uniformly in `n : ℤ`. -/
theorem abs_pow_natAbs_sub_exp_hyperbolic_le_of_one_lt {t : ℝ} (ht : 1 < t) (n : ℤ) :
    let lam := t - Real.sqrt (t ^ 2 - 1)
    let μ := Real.sqrt (t ^ 2 - 1)
    |lam ^ n.natAbs - Real.exp (-μ * |(n : ℝ)|)| ≤ μ ^ 2 / 3 := by
  intro lam μ
  by_cases hμ : μ ^ 2 ≤ 3
  · exact abs_pow_natAbs_sub_exp_hyperbolic_le ht hμ n
  · obtain ⟨hlam_pos, hlam_lt, hμ_pos, _, _, _⟩ := abs_sub_neg_log_hyperbolic_le ht
    have hpow0 : 0 ≤ lam ^ n.natAbs := pow_nonneg hlam_pos.le _
    have hpow1 : lam ^ n.natAbs ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt.le
    have hexp0 : 0 ≤ Real.exp (-μ * |(n : ℝ)|) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-μ * |(n : ℝ)|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hμ_pos.le) (abs_nonneg _))
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Unconditional half-shifted hyperbolic-rate uniform bound for all `1 < t`:
`|lam ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) - exp (-μ * |n - 1 / 2|)| ≤ μ / 2 + μ² / 3`
uniformly in `n : ℤ`. -/
theorem abs_halfShift_pow_sub_exp_hyperbolic_le_of_one_lt {t : ℝ} (ht : 1 < t) (n : ℤ) :
    let lam := t - Real.sqrt (t ^ 2 - 1)
    let μ := Real.sqrt (t ^ 2 - 1)
    |lam ^ (if 1 ≤ n then n.natAbs - 1 else n.natAbs) - Real.exp (-μ * |(n : ℝ) - 1 / 2|)| ≤
      μ / 2 + μ ^ 2 / 3 := by
  intro lam μ
  by_cases hμ : μ ^ 2 ≤ 3
  · exact abs_halfShift_pow_sub_exp_hyperbolic_le ht hμ n
  · obtain ⟨hlam_pos, hlam_lt, hμ_pos, _, _, _⟩ := abs_sub_neg_log_hyperbolic_le ht
    set m : ℕ := if 1 ≤ n then n.natAbs - 1 else n.natAbs
    have hpow0 : 0 ≤ lam ^ m := pow_nonneg hlam_pos.le _
    have hpow1 : lam ^ m ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt.le
    have hexp0 : 0 ≤ Real.exp (-μ * |(n : ℝ) - 1 / 2|) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-μ * |(n : ℝ) - 1 / 2|) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hμ_pos.le) (abs_nonneg _))
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

/-- Uniqueness of the decaying eigenvalue `|x| < 1` of a unimodular `2 × 2` matrix with trace
`2 * d` (`1 < |d|`): identifies both `x` (with its sign matching `d`) and `|x| = |d| - √(d² - 1)`.
-/
theorem unique_decaying_root_of_vieta {x y d : ℝ} (hd : 1 < |d|) (hx : |x| < 1)
    (hprod : x * y = 1) (hsum : x + y = 2 * d) :
    x = (if 0 < d then d - Real.sqrt (d ^ 2 - 1) else d + Real.sqrt (d ^ 2 - 1)) ∧
      |x| = |d| - Real.sqrt (d ^ 2 - 1) := by
  have hd_sq : 1 < d ^ 2 := by nlinarith [sq_abs d, abs_nonneg d]
  set μ := Real.sqrt (d ^ 2 - 1)
  have hμ_pos : 0 < μ := Real.sqrt_pos.2 (by linarith)
  have hμ_sq : μ ^ 2 = d ^ 2 - 1 := Real.sq_sqrt (by linarith)
  set r₁ := if 0 < d then d - μ else d + μ
  set r₂ := if 0 < d then d + μ else d - μ
  have hr_sum : r₁ + r₂ = 2 * d := by dsimp only [r₁, r₂]; split_ifs <;> ring
  have hr_prod : r₁ * r₂ = 1 := by
    dsimp only [r₁, r₂]; split_ifs <;> linear_combination -hμ_sq
  have hfac : (x - r₁) * (x - r₂) = 0 := by
    calc (x - r₁) * (x - r₂) = x ^ 2 - (r₁ + r₂) * x + r₁ * r₂ := by ring
      _ = x ^ 2 - (x + y) * x + x * y := by rw [hr_sum, hr_prod, hsum, hprod]
      _ = 0 := by ring
  have hr₂_gt : 1 < |r₂| := by
    by_cases hd0 : 0 < d
    · have hd1 : 1 < d := by rwa [abs_of_pos hd0] at hd
      have hr₂_pos : 1 < r₂ := by simp only [r₂, hd0, ↓reduceIte]; linarith
      exact hr₂_pos.trans_le (le_abs_self _)
    · have hd1 : d < -1 := by rw [abs_of_nonpos (le_of_not_gt hd0)] at hd; linarith
      have hr₂_neg : r₂ < -1 := by simp only [r₂, hd0, ↓reduceIte]; linarith
      rw [abs_of_neg (by linarith)]
      linarith
  have hx_eq : x = r₁ := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · exfalso; have : x = r₂ := sub_eq_zero.mp h2; subst this; linarith
  refine ⟨hx_eq, ?_⟩
  rw [hx_eq]
  obtain ⟨hpos, _, _, _, _, _⟩ := abs_sub_neg_log_hyperbolic_le hd
  rw [sq_abs] at hpos
  by_cases hd0 : 0 < d
  · simp only [r₁, hd0, ↓reduceIte, abs_of_pos hd0] at hpos ⊢
    exact abs_of_pos hpos
  · have hd_neg : d < 0 := lt_of_le_of_ne (le_of_not_gt hd0) (fun h ↦ by subst h; norm_num at hd)
    simp only [r₁, hd0, ↓reduceIte, abs_of_neg hd_neg] at hpos ⊢
    rw [show d + μ = -(-d - μ) by ring, abs_neg, abs_of_pos hpos]

end ExponentialEnvelope

end Papers.arxiv_2202_07324
