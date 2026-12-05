module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Monotone.Defs
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.FastTransient
public import Papers.arxiv_2210_14217.LinearExpCases
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.OuterVerification

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Low-O₂ Microfluidic Solutions and Wavefront Speed

Formalization in Lean with standard Lean axioms of Section 3.1.2 (low-O₂ excess-cells gradient and
symmetric configurations) and Section 4 (low-O₂ wavefront speed) of Ayensa-Jiménez, Doweidar,
Doblaré, and Gaffney (`arXiv:2210.14217`):
1. **Low-O₂ gradient configuration** (`vout3`, Section 3.1.2): separable chemotaxis
   `lowO2GradChemoSpace`, tangent parameter `lowO2GradS`, characteristic maps `lowO2GradF`,
   `lowO2GradG`, and wavefront `lowO2GradFront` (`eq:ex3a_1`–`eq:ex3a_3`), exact arctangent
   integral, bridge to `separableCharCond`, mutual inversion, time ODE `eq:cF1b_general`, growth
   kernel `lowO2GradK`, exact outer density `lowO2GradProfile` (repaired from `equfin`),
   source-printed `lowO2GradProfilePaper` (`equfin`), linear-growth FTC integral,
   `O(u₀²)` asymptotic profile `lowO2GradSmallU0Profile`, algebraic hyperbolic identity, and
   domain containment `x*(t) ≤ 1`.
2. **Low-O₂ symmetric configuration** (`vout4`, Section 3.1.2): separable chemotaxis
   `lowO2SymmChemoSpace`, inverse-hyperbolic-tangent characteristic maps `lowO2SymmF`,
   `lowO2SymmG`, and wavefront `lowO2SymmFront` (`eq:ex3b_1`–`eq:ex3b_3`), logarithmic `tanh`
   integral, bridge to `separableCharCond`, mutual inversion, time ODE `eq:cF1b_general`, growth
   kernel `lowO2SymmK`, exact outer density `lowO2SymmProfile` (repaired from `equfin`),
   source-printed `lowO2SymmProfilePaper` (`equfin`), linear-growth FTC integral, and `O(u₀²)`
   asymptotic profile `lowO2SymmSmallU0Profile`.
3. **Low-O₂ wavefront speed** (Section 4): exact time derivative `lowO2GradFrontSpeed` of
   `lowO2GradFront` and strict monotonicity in chemoattractant uptake `λ` at fixed amplitude `ψ`.

## Source correspondence

* `template_v1.2.tex`: Section 3.1.2 (`vout3`, `eq:ex3a_1`–
  `eq:ex3a_3`, `equfin`, L946–L954, `vout4`, `eq:ex3b_1`–`eq:ex3b_3`, L970–L974) and Section 4
  (L1021–L1022).

## Formalization notes

1. Lines 942 (`equfin`) and 968 place `K = m(v) - k v_{xx}` in both the exponential `p` slot and the
   logistic denominator `q` slot of `eq:u_sol`, whereas the outer PDE requires `q = β = m(v)`.
   `lowO2GradProfile` and `lowO2SymmProfile` use the exact `q = m(v)` denominator (verified to
   solve `IsOuterHyperbolicSol` in `LowO2Verification.lean`), while `lowO2GradProfilePaper` and
   `lowO2SymmProfilePaper` preserve the printed `equfin` expression.
2. Line 922 specifies `v(t, 1) = ψ(t)` (and `v(t, 0) = v(t, 1) = ψ(t)` for the symmetric case),
   whereas `vout3` (`L925`) and `vout4` (`L956`) omit the boundary normalizations `1 / sinh(√λ)` and
   `1 / cosh(√λ)`, and line 957 writes `β(t, x) = 1` instead of `m(v(t, x))` (`L970`). Under fixed
   `v(t, 1) = ψ₂(t)` (`L1019`), the initial front speed `k √λ ψ₂(0) / sinh(√λ)` strictly decreases
   with `λ` (`LowO2Verification.lean` and `Discrepancies.lean`).
3. Line 949 prints `u_0 (\cosh(\sqrt{\lambda} G(t;x)) / \cosh(\sqrt{\lambda} x))^{(m_0 - k\lambda) /
   (k\lambda)}` with the ratio inverted relative to the exact characteristic integral
   `\ln(\cosh(\sqrt{\lambda} x) / \cosh(\sqrt{\lambda} G(t;x)))`, inverting `9` vs `-9` in line 953.
4. Line 953 writes `\mathcal{T} \leq \tanh(1/2)` where `\mathcal{S}(t) \leq \tanh(\sqrt{\lambda}/2)`
   is required for `x^*(t) \leq 1`.
5. `eq:ex3b_1`–`eq:ex3b_2` (lines 961–962) print `\arctan` where `\mathrm{artanh}`
   (`Real.artanh`) is needed to invert `tanh` and solve `eq:x_sol` (`lowO2SymmFPaper` and
   `lowO2SymmGPaper` record the printed `\arctan` formulas).
6. Line 1021 prints `dx^*/dt = (\sqrt{\lambda} / \cos(k\lambda\mathcal{T})) \psi_2(t)`, omitting
   the chemotactic factor `k` in the numerator.
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

private lemma exp_sqrt_div_sqrt_log {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < y) :
    Real.exp (Real.sqrt lam * ((1 / Real.sqrt lam) * Real.log y)) = y := by
  have hκ : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [← mul_assoc, mul_one_div_cancel hκ, one_mul, Real.exp_log hy]

private lemma exp_neg_mul_sqrt_div_sqrt_log {lam y : ℝ} (hlam : 0 < lam) (hy : 0 < y) :
    Real.exp (-(((1 / Real.sqrt lam) * Real.log y) * Real.sqrt lam)) = y⁻¹ := by
  have hκ : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [show -(((1 / Real.sqrt lam) * Real.log y) * Real.sqrt lam) =
      -(Real.sqrt lam * ((1 / Real.sqrt lam) * Real.log y)) by ring,
    Real.exp_neg, exp_sqrt_div_sqrt_log hlam hy]

private lemma small_u0_approx_bound {u₀ E J : ℝ} (hsmall : |u₀ * J| ≤ 1 / 2) :
    |u₀ * E / (1 + u₀ * J) - u₀ * E| ≤ 2 * |E * J| * u₀ ^ 2 := by
  have hden : 0 < 1 + u₀ * J := by linarith [(abs_le.mp hsmall).1]
  have hdiff : u₀ * E / (1 + u₀ * J) - u₀ * E = -(E * J * u₀ ^ 2) / (1 + u₀ * J) := by
    field_simp [hden.ne']; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hden, abs_pow, sq_abs]
  calc |E * J| * u₀ ^ 2 / (1 + u₀ * J) ≤ |E * J| * u₀ ^ 2 / (1 / 2) := by
        gcongr; linarith [(abs_le.mp hsmall).1]
    _ = 2 * |E * J| * u₀ ^ 2 := by ring

private lemma small_u0_approx_isBigO (E J : ℝ) :
    (fun u₀ : ℝ ↦ u₀ * E / (1 + u₀ * J) - u₀ * E) =O[𝓝 (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦ u₀ * E / (1 + u₀ * J) - u₀ * E) =O[𝓝[>] (0 : ℝ)] (fun u₀ ↦ u₀ ^ 2) := by
  have hbound : ∀ᶠ u₀ in 𝓝 (0 : ℝ), ‖u₀ * E / (1 + u₀ * J) - u₀ * E‖ ≤
      (2 * |E * J|) * ‖u₀ ^ 2‖ := by
    have hlim : Tendsto (fun u₀ : ℝ ↦ |u₀ * J|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_id.mul continuous_const).abs.tendsto (0 : ℝ)
    filter_upwards [hlim (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with u₀ hu₀
    simpa [Real.norm_eq_abs, abs_pow] using small_u0_approx_bound hu₀
  have hO := Asymptotics.IsBigO.of_bound (2 * |E * J|) hbound
  exact ⟨hO, hO.mono nhdsWithin_le_nhds⟩

private lemma hasDerivAt_sinh_sqrt_mul (lam x : ℝ) :
    HasDerivAt (fun z ↦ Real.sinh (Real.sqrt lam * z))
      (Real.sqrt lam * Real.cosh (Real.sqrt lam * x)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt lam * z) (Real.sqrt lam) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.sqrt lam)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sinh (Real.sqrt lam * x)).comp x h1

private lemma hasDerivAt_cosh_sqrt_mul (lam x : ℝ) :
    HasDerivAt (fun z ↦ Real.cosh (Real.sqrt lam * z))
      (Real.sqrt lam * Real.sinh (Real.sqrt lam * x)) x := by
  have h1 : HasDerivAt (fun z : ℝ ↦ Real.sqrt lam * z) (Real.sqrt lam) x := by
    simpa using (hasDerivAt_id' x).const_mul (Real.sqrt lam)
  simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_cosh (Real.sqrt lam * x)).comp x h1

/-! ### 1. Low-O₂ gradient configuration (`vout3`, Section 3.1.2, lines 924–954) -/

section LowO2Gradient

/-- Spatial factor `f_grad(x) = k √λ cosh(√λ x)` of the separable chemotactic sensitivity
`α(t, x) = k v_x(t, x) = f_grad(x) ψ(t)` for `v(t, x) = ψ(t) sinh(√λ x)`. -/
noncomputable def lowO2GradChemoSpace (k lam x : ℝ) : ℝ :=
  k * Real.sqrt lam * Real.cosh (Real.sqrt lam * x)
theorem lowO2GradChemoSpace_def (k lam : ℝ) :
    lowO2GradChemoSpace k lam = fun x ↦ k * Real.sqrt lam * Real.cosh (Real.sqrt lam * x) := by rfl
@[simp, grind =] theorem lowO2GradChemoSpace_apply (k lam x : ℝ) :
    lowO2GradChemoSpace k lam x = k * Real.sqrt lam * Real.cosh (Real.sqrt lam * x) := by rfl

/-- Auxiliary tangent parameter `S(t) = tan(k λ T(t) / 2)` (L928). -/
noncomputable def lowO2GradS (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.tan (k * lam * calT ψ t / 2)
theorem lowO2GradS_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2GradS k lam ψ = fun t ↦ Real.tan (k * lam * calT ψ t / 2) := by rfl
@[simp, grind =] theorem lowO2GradS_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    lowO2GradS k lam ψ t = Real.tan (k * lam * calT ψ t / 2) := by rfl

/-- Characteristic map `F(t; s)` (`eq:ex3a_1`, L932) for the low-O₂ gradient configuration. -/
noncomputable def lowO2GradF (k lam : ℝ) (ψ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (1 / Real.sqrt lam) * Real.log
    ((1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t) /
      (Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t))
theorem lowO2GradF_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2GradF k lam ψ = fun t s ↦ (1 / Real.sqrt lam) * Real.log
      ((1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t) /
        (Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t)) := by rfl
@[simp, grind =] theorem lowO2GradF_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t s : ℝ) :
    lowO2GradF k lam ψ t s = (1 / Real.sqrt lam) * Real.log
      ((1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t) /
        (Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t)) := by rfl

/-- Spatial inverse `G(t; x)` (`eq:ex3a_2`, L933) for the low-O₂ gradient configuration. -/
noncomputable def lowO2GradG (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / Real.sqrt lam) * Real.log
    ((1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t) /
      (Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t))
theorem lowO2GradG_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2GradG k lam ψ = fun t x ↦ (1 / Real.sqrt lam) * Real.log
      ((1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t) /
        (Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t)) := by rfl
@[simp, grind =] theorem lowO2GradG_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2GradG k lam ψ t x = (1 / Real.sqrt lam) * Real.log
      ((1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t) /
        (Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t)) := by rfl

/-- Transition wavefront `x*(t)` (`eq:ex3a_3`, L934) for the low-O₂ gradient configuration. -/
noncomputable def lowO2GradFront (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / Real.sqrt lam) * Real.log ((1 + lowO2GradS k lam ψ t) / (1 - lowO2GradS k lam ψ t))
theorem lowO2GradFront_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2GradFront k lam ψ = fun t ↦
      (1 / Real.sqrt lam) * Real.log ((1 + lowO2GradS k lam ψ t) / (1 - lowO2GradS k lam ψ t)) := by
  rfl
@[simp, grind =] theorem lowO2GradFront_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    lowO2GradFront k lam ψ t =
      (1 / Real.sqrt lam) * Real.log ((1 + lowO2GradS k lam ψ t) / (1 - lowO2GradS k lam ψ t)) := by
  rfl

/-- Characteristic growth kernel `K(η, X) = m(v) - k λ v` for `v = outerSinhSol lam ψ` (L946). -/
noncomputable def lowO2GradK (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) : ℝ :=
  m (outerSinhSol lam ψ η X) - k * lam * outerSinhSol lam ψ η X
theorem lowO2GradK_def (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2GradK m k lam ψ = fun η X ↦
      m (outerSinhSol lam ψ η X) - k * lam * outerSinhSol lam ψ η X := by rfl
@[simp, grind =] theorem lowO2GradK_apply (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) :
    lowO2GradK m k lam ψ η X = m (outerSinhSol lam ψ η X) - k * lam * outerSinhSol lam ψ η X := by
  rfl

/-- Exact outer cell-density profile `u(x, t)` for the low-O₂ gradient case (repaired from
`equfin` L942: the logistic denominator factor is `β = m(v)`, not `K = m(v) - k v_{xx}`). -/
noncomputable def lowO2GradProfile (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u₀ (lowO2GradG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
    lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))) /
    (1 + u₀ (lowO2GradG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
      m (outerSinhSol lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x))) *
        Real.exp (∫ ξ in (0 : ℝ)..η,
          lowO2GradK m k lam ψ ξ (lowO2GradF k lam ψ ξ (lowO2GradG k lam ψ t x))))
theorem lowO2GradProfile_def (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) :
    lowO2GradProfile k lam m u₀ ψ = fun t x ↦
      (u₀ (lowO2GradG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))) /
        (1 + u₀ (lowO2GradG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          m (outerSinhSol lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x))) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2GradK m k lam ψ ξ (lowO2GradF k lam ψ ξ (lowO2GradG k lam ψ t x)))) := by rfl
@[simp, grind =] theorem lowO2GradProfile_apply (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2GradProfile k lam m u₀ ψ t x =
      (u₀ (lowO2GradG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))) /
        (1 + u₀ (lowO2GradG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          m (outerSinhSol lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x))) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2GradK m k lam ψ ξ (lowO2GradF k lam ψ ξ (lowO2GradG k lam ψ t x)))) := by rfl

/-- Source-printed outer cell-density profile (`equfin`, L942) for the low-O₂ gradient case,
putting `lowO2GradK` in both `p` and `q` slots of `charDensitySol`. -/
noncomputable def lowO2GradProfilePaper (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u₀ (lowO2GradG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
    lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))) /
    (1 + u₀ (lowO2GradG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
      lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)) *
        Real.exp (∫ ξ in (0 : ℝ)..η,
          lowO2GradK m k lam ψ ξ (lowO2GradF k lam ψ ξ (lowO2GradG k lam ψ t x))))
theorem lowO2GradProfilePaper_def (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) :
    lowO2GradProfilePaper k lam m u₀ ψ = fun t x ↦
      (u₀ (lowO2GradG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))) /
        (1 + u₀ (lowO2GradG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2GradK m k lam ψ ξ (lowO2GradF k lam ψ ξ (lowO2GradG k lam ψ t x)))) := by rfl
@[simp, grind =] theorem lowO2GradProfilePaper_apply (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2GradProfilePaper k lam m u₀ ψ t x =
      (u₀ (lowO2GradG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))) /
        (1 + u₀ (lowO2GradG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2GradK m k lam ψ ξ (lowO2GradF k lam ψ ξ (lowO2GradG k lam ψ t x)))) := by rfl

/-- Leading-order `O(u₀²)` outer density profile for linear growth `m(v) = m₀ v` and constant
initial data `u₀` in the low-O₂ gradient case (repaired ratio `cosh(√λ x) / cosh(√λ G)`). -/
noncomputable def lowO2GradSmallU0Profile (m₀ k lam u₀ : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  u₀ * (Real.cosh (Real.sqrt lam * x) /
    Real.cosh (Real.sqrt lam * lowO2GradG k lam ψ t x)) ^ ((m₀ - k * lam) / (k * lam))
theorem lowO2GradSmallU0Profile_def (m₀ k lam u₀ : ℝ) (ψ : ℝ → ℝ) :
    lowO2GradSmallU0Profile m₀ k lam u₀ ψ = fun t x ↦ u₀ * (Real.cosh (Real.sqrt lam * x) /
      Real.cosh (Real.sqrt lam * lowO2GradG k lam ψ t x)) ^ ((m₀ - k * lam) / (k * lam)) := by
  rfl
@[simp, grind =] theorem lowO2GradSmallU0Profile_apply (m₀ k lam u₀ : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2GradSmallU0Profile m₀ k lam u₀ ψ t x = u₀ * (Real.cosh (Real.sqrt lam * x) /
      Real.cosh (Real.sqrt lam * lowO2GradG k lam ψ t x)) ^ ((m₀ - k * lam) / (k * lam)) := by
  rfl

theorem deriv_outerSinhSol_eq (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    deriv (fun z ↦ k * outerSinhSol lam ψ t z) x = lowO2GradChemoSpace k lam x * ψ t := by
  have hd : HasDerivAt (fun z ↦ k * outerSinhSol lam ψ t z)
      (k * (ψ t * (Real.sqrt lam * Real.cosh (Real.sqrt lam * x)))) x := by
    simpa [outerSinhSol_apply] using ((hasDerivAt_sinh_sqrt_mul lam x).const_mul (ψ t)).const_mul k
  rw [hd.deriv, lowO2GradChemoSpace_apply]; ring

theorem deriv_lowO2GradChemo_eq {lam : ℝ} (hlam : 0 ≤ lam) (k : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) :
    deriv (fun z ↦ lowO2GradChemoSpace k lam z * ψ η) X =
      k * lam * outerSinhSol lam ψ η X := by
  have hd : HasDerivAt (fun z ↦ lowO2GradChemoSpace k lam z * ψ η)
      (k * Real.sqrt lam * (Real.sqrt lam * Real.sinh (Real.sqrt lam * X)) * ψ η) X := by
    simpa [lowO2GradChemoSpace_apply] using
      (((hasDerivAt_cosh_sqrt_mul lam X).const_mul (k * Real.sqrt lam)).mul_const (ψ η))
  rw [hd.deriv, outerSinhSol_apply]
  have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam
  calc k * Real.sqrt lam * (Real.sqrt lam * Real.sinh (Real.sqrt lam * X)) * ψ η
      = k * (Real.sqrt lam * Real.sqrt lam) * ψ η * Real.sinh (Real.sqrt lam * X) := by ring
    _ = k * lam * (ψ η * Real.sinh (Real.sqrt lam * X)) := by rw [hsq]; ring

theorem lowO2GradFront_eq_lowO2GradF_zero (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    lowO2GradFront k lam ψ t = lowO2GradF k lam ψ t 0 := by
  simp [lowO2GradFront_apply, lowO2GradF_apply]

/-- Exact arctangent spatial integral of `(k √λ cosh(√λ z))⁻¹`. -/
theorem integral_inv_lowO2GradChemo_eq {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) (s x : ℝ) :
    ∫ z in s..x, (lowO2GradChemoSpace k lam z)⁻¹ =
      (2 / (k * lam)) *
        (Real.arctan (Real.exp (Real.sqrt lam * x)) -
          Real.arctan (Real.exp (Real.sqrt lam * s))) := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hκ_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hder : ∀ z ∈ uIcc s x,
      HasDerivAt (fun w ↦ (2 / (k * lam)) * Real.arctan (Real.exp (Real.sqrt lam * w)))
        (lowO2GradChemoSpace k lam z)⁻¹ z := by
    intro z _
    have h1 : HasDerivAt (fun w : ℝ ↦ Real.exp (Real.sqrt lam * w))
        (Real.sqrt lam * Real.exp (Real.sqrt lam * z)) z := by
      simpa [mul_comm] using (((hasDerivAt_id' z).const_mul (Real.sqrt lam)).exp)
    have h2 := (Real.hasDerivAt_arctan (Real.exp (Real.sqrt lam * z))).comp z h1
    refine (h2.const_mul (2 / (k * lam))).congr_deriv ?_
    have hcosh : Real.cosh (Real.sqrt lam * z) =
        (Real.exp (Real.sqrt lam * z) + (Real.exp (Real.sqrt lam * z))⁻¹) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg]
    have hexp_ne : Real.exp (Real.sqrt lam * z) ≠ 0 := Real.exp_ne_zero _
    rw [lowO2GradChemoSpace_apply, hcosh]
    field_simp [hk, hκ_pos.ne', hexp_ne]
    rw [hκ_sq]; ring
  have hcont : Continuous (fun z ↦ (lowO2GradChemoSpace k lam z)⁻¹) :=
    ((continuous_const.mul (Real.continuous_cosh.comp
      (continuous_const.mul continuous_id)))).inv₀ fun z ↦
      mul_ne_zero (mul_ne_zero hk hκ_pos.ne') (Real.cosh_pos _).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hcont.intervalIntegrable s x), ← mul_sub]

/-- `lowO2GradF` solves the separable characteristic relation `separableCharCond` (`eq:x_sol`). -/
theorem separableCharCond_lowO2GradF {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) (ψ : ℝ → ℝ)
    {t s : ℝ} (hT : |k * lam * calT ψ t| < Real.pi)
    (hnum : 0 < 1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t)
    (hden : 0 < Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t) :
    separableCharCond (lowO2GradChemoSpace k lam) ψ s (lowO2GradF k lam ψ t s) t := by
  rw [separableCharCond_iff, integral_inv_lowO2GradChemo_eq hk hlam]
  let κ : ℝ := Real.sqrt lam
  let θ : ℝ := k * lam * calT ψ t / 2
  let S : ℝ := Real.tan θ
  let es : ℝ := Real.exp (κ * s)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlam
  have hes_pos : 0 < es := Real.exp_pos _
  have hinv_es : Real.exp (-s * κ) = es⁻¹ := by
    rw [show -s * κ = -(κ * s) by ring, Real.exp_neg]
  have hR_pos : 0 < (1 + Real.exp (-s * κ) * S) / (Real.exp (-s * κ) - S) :=
    div_pos hnum hden
  have hden2 : 0 < 1 - es * S := by
    have hmul : 0 < es * (Real.exp (-s * κ) - S) := mul_pos hes_pos hden
    rw [hinv_es] at hmul
    convert hmul using 1; field_simp [hes_pos.ne']
  have hexp_x : Real.exp (κ * lowO2GradF k lam ψ t s) = (es + S) / (1 - es * S) := by
    rw [lowO2GradF_apply]
    refine (exp_sqrt_div_sqrt_log hlam hR_pos).trans ?_
    have hden_inv : es⁻¹ - S ≠ 0 := hinv_es ▸ hden.ne'
    rw [hinv_es]; field_simp [hes_pos.ne', hden2.ne', hden_inv]
  have hθ_abs : |θ| < Real.pi / 2 := by
    change |k * lam * calT ψ t / 2| < Real.pi / 2
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hθ_Ioo : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp hθ_abs
  have hcosθ_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ_Ioo
  have htan_sum : Real.tan (Real.arctan es + θ) = (es + S) / (1 - es * S) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add, Real.sin_arctan, Real.cos_arctan]
    have hsq : 0 < Real.sqrt (1 + es ^ 2) := Real.sqrt_pos.mpr (by positivity)
    change (es / Real.sqrt (1 + es ^ 2) * Real.cos θ +
      1 / Real.sqrt (1 + es ^ 2) * Real.sin θ) /
      (1 / Real.sqrt (1 + es ^ 2) * Real.cos θ -
        es / Real.sqrt (1 + es ^ 2) * Real.sin θ) =
      (es + Real.tan θ) / (1 - es * Real.tan θ)
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hsq.ne', hcosθ_pos.ne', hden2.ne']
  have hcos_sum : 0 < Real.cos (Real.arctan es + θ) := by
    rw [Real.cos_add, Real.cos_arctan, Real.sin_arctan]
    have hsq : 0 < Real.sqrt (1 + es ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hrew : 1 / Real.sqrt (1 + es ^ 2) * Real.cos θ -
        es / Real.sqrt (1 + es ^ 2) * Real.sin θ =
        (Real.cos θ / Real.sqrt (1 + es ^ 2)) * (1 - es * Real.tan θ) := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hsq.ne', hcosθ_pos.ne']
    rw [hrew]
    exact mul_pos (div_pos hcosθ_pos hsq) hden2
  have hsum_Ioo : Real.arctan es + θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    have harc_pos : 0 < Real.arctan es := Real.arctan_pos.mpr hes_pos
    have harc_lt : Real.arctan es < Real.pi / 2 := Real.arctan_lt_pi_div_two es
    refine ⟨by linarith [hθ_Ioo.1], ?_⟩
    by_contra hge
    push Not at hge
    have hcos_nonpos : Real.cos (Real.arctan es + θ) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [harc_lt, hθ_Ioo.2])
    linarith
  have harc_eq : Real.arctan (Real.exp (κ * lowO2GradF k lam ψ t s)) = Real.arctan es + θ := by
    rw [hexp_x, ← htan_sum, Real.arctan_tan hsum_Ioo.1 hsum_Ioo.2]
  rw [harc_eq]
  change (2 / (k * lam)) * (Real.arctan es + k * lam * calT ψ t / 2 - Real.arctan es) =
    ∫ η in (0 : ℝ)..t, ψ η
  rw [calT_apply]; field_simp [hk, hlam.ne']; ring

/-- Left inverse identity `G(t; F(t; s)) = s` for the low-O₂ gradient characteristic maps. -/
theorem lowO2GradG_lowO2GradF {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ) {t s : ℝ}
    (hnum : 0 < 1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t)
    (hden : 0 < Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t) :
    lowO2GradG k lam ψ t (lowO2GradF k lam ψ t s) = s := by
  let κ : ℝ := Real.sqrt lam
  let S : ℝ := lowO2GradS k lam ψ t
  let E : ℝ := Real.exp (-s * κ)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlam
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_x : Real.exp (-(lowO2GradF k lam ψ t s) * κ) = (E - S) / (1 + E * S) := by
    rw [lowO2GradF_apply, show -(1 / Real.sqrt lam * Real.log
        ((1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t) /
          (Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t))) * κ =
      -(((1 / Real.sqrt lam) * Real.log
        ((1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t) /
          (Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t))) * Real.sqrt lam) by
        dsimp [κ]; ring]
    refine (exp_neg_mul_sqrt_div_sqrt_log hlam (div_pos hnum hden)).trans ?_
    rw [inv_div]
  rw [lowO2GradG_apply]
  change (1 / κ) * Real.log
      ((1 - Real.exp (-(lowO2GradF k lam ψ t s) * κ) * S) /
        (Real.exp (-(lowO2GradF k lam ψ t s) * κ) + S)) = s
  rw [hexp_x]
  have hrat : (1 - (E - S) / (1 + E * S) * S) / ((E - S) / (1 + E * S) + S) =
      Real.exp (κ * s) := by
    have hE_inv : Real.exp (κ * s) = E⁻¹ := by
      rw [show κ * s = -(-s * κ) by ring, Real.exp_neg]
    have h1ES : 1 + E * S ≠ 0 := hnum.ne'
    have hden_ne : (E - S) / (1 + E * S) + S ≠ 0 := by
      rw [div_add' _ _ _ h1ES]
      exact div_ne_zero (by nlinarith [sq_nonneg S]) h1ES
    rw [hE_inv, div_eq_iff hden_ne]
    field_simp [h1ES, hE_pos.ne']
    ring
  rw [hrat, Real.log_exp]
  field_simp [hκ_pos.ne']

/-- Right inverse identity `F(t; G(t; x)) = x` for the low-O₂ gradient characteristic maps. -/
theorem lowO2GradF_lowO2GradG {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ) {t x : ℝ}
    (hnum : 0 < 1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t)
    (hden : 0 < Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t) :
    lowO2GradF k lam ψ t (lowO2GradG k lam ψ t x) = x := by
  let κ : ℝ := Real.sqrt lam
  let S : ℝ := lowO2GradS k lam ψ t
  let E : ℝ := Real.exp (-x * κ)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlam
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_s : Real.exp (-(lowO2GradG k lam ψ t x) * κ) = (E + S) / (1 - E * S) := by
    rw [lowO2GradG_apply, show -(1 / Real.sqrt lam * Real.log
        ((1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t) /
          (Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t))) * κ =
      -(((1 / Real.sqrt lam) * Real.log
        ((1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t) /
          (Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t))) * Real.sqrt lam) by
        dsimp [κ]; ring]
    refine (exp_neg_mul_sqrt_div_sqrt_log hlam (div_pos hnum hden)).trans ?_
    rw [inv_div]
  rw [lowO2GradF_apply]
  change (1 / κ) * Real.log
      ((1 + Real.exp (-(lowO2GradG k lam ψ t x) * κ) * S) /
        (Real.exp (-(lowO2GradG k lam ψ t x) * κ) - S)) = x
  rw [hexp_s]
  have hrat : (1 + (E + S) / (1 - E * S) * S) / ((E + S) / (1 - E * S) - S) =
      Real.exp (κ * x) := by
    have hE_inv : Real.exp (κ * x) = E⁻¹ := by
      rw [show κ * x = -(-x * κ) by ring, Real.exp_neg]
    have h1ES : 1 - E * S ≠ 0 := hnum.ne'
    have hden_ne : (E + S) / (1 - E * S) - S ≠ 0 := by
      rw [div_sub' h1ES]
      exact div_ne_zero (by nlinarith [sq_nonneg S]) h1ES
    rw [hE_inv, div_eq_iff hden_ne]
    field_simp [h1ES, hE_pos.ne']
    ring
  rw [hrat, Real.log_exp]
  field_simp [hκ_pos.ne']

/-- Ahead of the transition wavefront (`x*(t) < x` with `0 ≤ S(t) < 1`), the initial coordinate
`G(t; x)` is strictly positive. -/
theorem lowO2GradG_pos_iff_lowO2GradFront_lt {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ)
    {t x : ℝ} (hS0 : 0 ≤ lowO2GradS k lam ψ t) (hS1 : lowO2GradS k lam ψ t < 1) :
    0 < lowO2GradG k lam ψ t x ↔ lowO2GradFront k lam ψ t < x := by
  let κ : ℝ := Real.sqrt lam
  let S : ℝ := lowO2GradS k lam ψ t
  let E : ℝ := Real.exp (-x * κ)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlam
  have hE_pos : 0 < E := Real.exp_pos _
  have hden_pos : 0 < E + S := by linarith
  have h1S : 0 < 1 - S := sub_pos.mpr hS1
  have h1pS : 0 < 1 + S := by linarith
  have hfront_lt : lowO2GradFront k lam ψ t < x ↔ E < (1 - S) / (1 + S) := by
    rw [lowO2GradFront_apply]
    change (1 / κ) * Real.log ((1 + S) / (1 - S)) < x ↔ E < (1 - S) / (1 + S)
    have hE_eq : E = (Real.exp (x * κ))⁻¹ := by
      dsimp [E]; rw [← Real.exp_neg]; congr 1; ring
    rw [one_div_mul_eq_div, div_lt_iff₀ hκ_pos,
      Real.log_lt_iff_lt_exp (div_pos h1pS h1S), hE_eq]
    constructor
    · intro h
      rw [inv_lt_comm₀ (Real.exp_pos _) (div_pos h1S h1pS), inv_div]
      exact h
    · intro h
      rw [inv_lt_comm₀ (Real.exp_pos _) (div_pos h1S h1pS), inv_div] at h
      exact h
  have hlog_pos : 0 < Real.log ((1 - E * S) / (E + S)) ↔ 1 < (1 - E * S) / (E + S) := by
    by_cases hnum : 0 < 1 - E * S
    · exact Real.log_pos_iff (div_nonneg hnum.le hden_pos.le)
    · push Not at hnum
      have hy_nonpos : (1 - E * S) / (E + S) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnum hden_pos.le
      have hy_gt_neg1 : -1 < (1 - E * S) / (E + S) := by
        rw [lt_div_iff₀ hden_pos]; nlinarith
      have hlog_le : Real.log ((1 - E * S) / (E + S)) ≤ 0 := by
        rw [← Real.log_neg_eq_log]
        exact Real.log_nonpos (by linarith) (by linarith)
      constructor <;> intro h <;> linarith
  have hG_pos : 0 < lowO2GradG k lam ψ t x ↔ E < (1 - S) / (1 + S) := by
    rw [lowO2GradG_apply, mul_pos_iff_of_pos_left (one_div_pos.mpr hκ_pos), hlog_pos,
      one_lt_div hden_pos, lt_div_iff₀ h1pS]
    constructor <;> intro h <;> linarith
  exact hG_pos.trans hfront_lt.symm

/-- Time derivative of `lowO2GradF` solving `eq:cF1b_general`:
`d/dt F(t; s) = k √λ cosh(√λ F(t; s)) ψ(t)`. -/
theorem hasDerivAt_lowO2GradF_time {lam : ℝ} (hlam : 0 < lam) (k : ℝ) {ψ : ℝ → ℝ} {t s : ℝ}
    (hT : HasDerivAt (calT ψ) (ψ t) t) (hcos : Real.cos (k * lam * calT ψ t / 2) ≠ 0)
    (hnum : 0 < 1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ t)
    (hden : 0 < Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ t) :
    HasDerivAt (fun τ ↦ lowO2GradF k lam ψ τ s)
      (lowO2GradChemoSpace k lam (lowO2GradF k lam ψ t s) * ψ t) t := by
  set S : ℝ := lowO2GradS k lam ψ t
  set E : ℝ := Real.exp (-s * Real.sqrt lam)
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hκ_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hS' : HasDerivAt (lowO2GradS k lam ψ)
      ((k * lam * ψ t / 2) * (1 / Real.cos (k * lam * calT ψ t / 2) ^ 2)) t := by
    have harg : HasDerivAt (fun τ ↦ k * lam * calT ψ τ / 2) (k * lam * ψ t / 2) t :=
      ((hT.const_mul (k * lam)).div_const 2).congr_deriv (by ring)
    exact ((Real.hasDerivAt_tan hcos).comp t harg).congr_deriv (by ring)
  have hnum_d : HasDerivAt (fun τ ↦ 1 + E * lowO2GradS k lam ψ τ)
      (E * ((k * lam * ψ t / 2) * (1 / Real.cos (k * lam * calT ψ t / 2) ^ 2))) t :=
    (hS'.const_mul E).const_add 1
  have hden_d : HasDerivAt (fun τ ↦ E - lowO2GradS k lam ψ τ)
      (-((k * lam * ψ t / 2) * (1 / Real.cos (k * lam * calT ψ t / 2) ^ 2))) t :=
    (hS'.const_sub E).congr_deriv (by ring)
  have hR_pos : 0 < (1 + E * S) / (E - S) := div_pos hnum hden
  have hlog := ((hnum_d.div hden_d hden.ne').log hR_pos.ne').const_mul (1 / Real.sqrt lam)
  refine hlog.congr_deriv ?_
  have hsec2 : 1 / Real.cos (k * lam * calT ψ t / 2) ^ 2 = 1 + S ^ 2 := by
    simp only [S, lowO2GradS_apply, Real.tan_eq_sin_div_cos]
    have htrig := Real.sin_sq_add_cos_sq (k * lam * calT ψ t / 2)
    field_simp [hcos]; linarith
  have hexp_pos : Real.exp (Real.sqrt lam * lowO2GradF k lam ψ t s) = (1 + E * S) / (E - S) := by
    rw [lowO2GradF_apply, exp_sqrt_div_sqrt_log hlam hR_pos]
  have hexp_neg : Real.exp (-(Real.sqrt lam * lowO2GradF k lam ψ t s)) = (E - S) / (1 + E * S) := by
    rw [Real.exp_neg, hexp_pos, inv_div]
  simp only [Pi.div_apply]
  change (1 / Real.sqrt lam) *
      ((E * (k * lam * ψ t / 2 * (1 / Real.cos (k * lam * calT ψ t / 2) ^ 2)) * (E - S) -
        (1 + E * S) * -(k * lam * ψ t / 2 * (1 / Real.cos (k * lam * calT ψ t / 2) ^ 2))) /
        (E - S) ^ 2 / ((1 + E * S) / (E - S))) =
    lowO2GradChemoSpace k lam (lowO2GradF k lam ψ t s) * ψ t
  rw [lowO2GradChemoSpace_apply, Real.cosh_eq, hexp_pos, hexp_neg, hsec2]
  field_simp [hκ_pos.ne', hnum.ne', hden.ne']
  rw [hκ_sq]; ring

/-- Explicit hyperbolic-sine expansion of `lowO2GradK` (L946). -/
theorem lowO2GradK_eq (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) :
    lowO2GradK m k lam ψ η X =
      m (ψ η * Real.sinh (Real.sqrt lam * X)) -
        k * lam * ψ η * Real.sinh (Real.sqrt lam * X) := by
  simp only [lowO2GradK_apply, outerSinhSol_apply]; ring

/-- Exact derivation of `lowO2GradProfile` from `charDensitySol`
(`eq:u_sol`, `p = K`, `q = m(v)`). -/
theorem lowO2GradProfile_eq_charDensitySol (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    charDensitySol (u₀ (lowO2GradG k lam ψ t x))
        (fun η ↦ lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))
        (fun η ↦ m (outerSinhSol lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))) t =
      lowO2GradProfile k lam m u₀ ψ t x := by
  simp only [charDensitySol_apply, lowO2GradProfile_apply]

/-- Source-printed `equfin` (`L942`) matches `charDensitySol` with `q = K` instead of `q = m(v)`. -/
theorem lowO2GradProfilePaper_eq_charDensitySol (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    charDensitySol (u₀ (lowO2GradG k lam ψ t x))
        (fun η ↦ lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x)))
        (fun η ↦ lowO2GradK m k lam ψ η (lowO2GradF k lam ψ η (lowO2GradG k lam ψ t x))) t =
      lowO2GradProfilePaper k lam m u₀ ψ t x := by
  simp only [charDensitySol_apply, lowO2GradProfilePaper_apply]

/-- Exact FTC characteristic integral for linear growth `m(v) = m₀ * v` along `F(η; s)`. -/
theorem integral_lowO2GradK_linear_eq {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) (m₀ : ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t s x : ℝ}
    (hF0 : lowO2GradF k lam ψ 0 s = s) (hFt : lowO2GradF k lam ψ t s = x)
    (hcos : ∀ η ∈ uIcc (0 : ℝ) t, Real.cos (k * lam * calT ψ η / 2) ≠ 0)
    (hnum : ∀ η ∈ uIcc (0 : ℝ) t,
      0 < 1 + Real.exp (-s * Real.sqrt lam) * lowO2GradS k lam ψ η)
    (hden : ∀ η ∈ uIcc (0 : ℝ) t,
      0 < Real.exp (-s * Real.sqrt lam) - lowO2GradS k lam ψ η) :
    ∫ η in (0 : ℝ)..t,
        lowO2GradK (fun v ↦ m₀ * v) k lam ψ η (lowO2GradF k lam ψ η s) =
      ((m₀ - k * lam) / (k * lam)) *
        Real.log (Real.cosh (Real.sqrt lam * x) / Real.cosh (Real.sqrt lam * s)) := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hκ_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hder : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ ((m₀ - k * lam) / (k * lam)) *
        Real.log (Real.cosh (Real.sqrt lam * lowO2GradF k lam ψ τ s)))
        (lowO2GradK (fun v ↦ m₀ * v) k lam ψ η (lowO2GradF k lam ψ η s)) η := by
    intro η hη
    have hF' := hasDerivAt_lowO2GradF_time hlam k
      (hasDerivAt_calT_of_continuous hψ η) (hcos η hη) (hnum η hη) (hden η hη)
    have hcosh' := (hasDerivAt_cosh_sqrt_mul lam (lowO2GradF k lam ψ η s)).comp η hF'
    have hlog' := (hcosh'.log (Real.cosh_pos _).ne').const_mul ((m₀ - k * lam) / (k * lam))
    refine hlog'.congr_deriv ?_
    have hcosh_ne : Real.cosh (Real.sqrt lam * lowO2GradF k lam ψ η s) ≠ 0 :=
      (Real.cosh_pos _).ne'
    have halg : ((m₀ - k * lam) / (k * lam)) *
        (Real.sqrt lam * Real.sinh (Real.sqrt lam * lowO2GradF k lam ψ η s) *
          (k * Real.sqrt lam * Real.cosh (Real.sqrt lam * lowO2GradF k lam ψ η s) * ψ η) /
          Real.cosh (Real.sqrt lam * lowO2GradF k lam ψ η s)) =
        m₀ * (ψ η * Real.sinh (Real.sqrt lam * lowO2GradF k lam ψ η s)) -
          k * lam * ψ η * Real.sinh (Real.sqrt lam * lowO2GradF k lam ψ η s) := by
      field_simp [hk, hκ_pos.ne', hcosh_ne]
      rw [hκ_sq]; ring
    rw [lowO2GradK_eq, lowO2GradChemoSpace_apply]
    exact halg
  have hint : IntervalIntegrable
      (fun η ↦ lowO2GradK (fun v ↦ m₀ * v) k lam ψ η (lowO2GradF k lam ψ η s)) volume 0 t := by
    have hF_cont : ContinuousOn (fun η ↦ lowO2GradF k lam ψ η s) (uIcc (0 : ℝ) t) :=
      fun η hη ↦ (hasDerivAt_lowO2GradF_time hlam k (hasDerivAt_calT_of_continuous hψ η)
        (hcos η hη) (hnum η hη) (hden η hη)).continuousAt.continuousWithinAt
    have hrew : (fun η ↦ lowO2GradK (fun v ↦ m₀ * v) k lam ψ η (lowO2GradF k lam ψ η s)) =
        fun η ↦ (m₀ - k * lam) * (ψ η * Real.sinh (Real.sqrt lam * lowO2GradF k lam ψ η s)) := by
      ext η; rw [lowO2GradK_eq]; ring
    rw [hrew]
    exact (continuousOn_const.mul (hψ.continuousOn.mul
      (Real.continuous_sinh.comp_continuousOn (continuousOn_const.mul hF_cont)))).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, hFt, hF0, ← mul_sub,
    ← Real.log_div (Real.cosh_pos _).ne' (Real.cosh_pos _).ne']

/-- `O(u₀²)` asymptotic outer density profile for linear growth `m(v) = m₀ * v` and constant
initial data `u₀` in the low-O₂ gradient case (L949, repaired ratio). -/
theorem lowO2Grad_linear_charDensitySol_small_u0_isBigO {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam)
    (m₀ : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t x : ℝ}
    (hnumG : 0 < 1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t)
    (hdenG : 0 < Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t)
    (hcos : ∀ η ∈ uIcc (0 : ℝ) t, Real.cos (k * lam * calT ψ η / 2) ≠ 0)
    (hnum : ∀ η ∈ uIcc (0 : ℝ) t,
      0 < 1 + Real.exp (-(lowO2GradG k lam ψ t x) * Real.sqrt lam) * lowO2GradS k lam ψ η)
    (hden : ∀ η ∈ uIcc (0 : ℝ) t,
      0 < Real.exp (-(lowO2GradG k lam ψ t x) * Real.sqrt lam) - lowO2GradS k lam ψ η) :
    (fun u₀ : ℝ ↦
        lowO2GradProfile k lam (fun v ↦ m₀ * v) (fun _ ↦ u₀) ψ t x -
          lowO2GradSmallU0Profile m₀ k lam u₀ ψ t x)
      =O[𝓝 (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        lowO2GradProfile k lam (fun v ↦ m₀ * v) (fun _ ↦ u₀) ψ t x -
          lowO2GradSmallU0Profile m₀ k lam u₀ ψ t x)
      =O[𝓝[>] (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) := by
  set s : ℝ := lowO2GradG k lam ψ t x
  set p : ℝ → ℝ := fun η ↦ lowO2GradK (fun v ↦ m₀ * v) k lam ψ η (lowO2GradF k lam ψ η s)
  set q : ℝ → ℝ := fun η ↦ m₀ * outerSinhSol lam ψ η (lowO2GradF k lam ψ η s)
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hF0 : lowO2GradF k lam ψ 0 s = s := by
    have hS0 : lowO2GradS k lam ψ 0 = 0 := by simp [lowO2GradS_apply]
    simp only [lowO2GradF_apply, hS0, mul_zero, add_zero, sub_zero, one_div, Real.log_inv,
      Real.log_exp]
    field_simp [hκ_pos.ne']
  have hFt : lowO2GradF k lam ψ t s = x := lowO2GradF_lowO2GradG hlam k ψ hnumG hdenG
  have hE_eq : Real.exp (∫ η in (0 : ℝ)..t, p η) =
      (Real.cosh (Real.sqrt lam * x) / Real.cosh (Real.sqrt lam * s)) ^
        ((m₀ - k * lam) / (k * lam)) := by
    rw [integral_lowO2GradK_linear_eq hk hlam m₀ hψ hF0 hFt hcos hnum hden, mul_comm,
      ← Real.rpow_def_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))]
  have hprof_eq : ∀ u₀ : ℝ,
      lowO2GradProfile k lam (fun v ↦ m₀ * v) (fun _ ↦ u₀) ψ t x -
        lowO2GradSmallU0Profile m₀ k lam u₀ ψ t x =
      u₀ * Real.exp (∫ η in (0 : ℝ)..t, p η) /
        (1 + u₀ * ∫ η in (0 : ℝ)..t, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) -
        u₀ * Real.exp (∫ η in (0 : ℝ)..t, p η) := by
    intro u₀
    simp only [lowO2GradProfile_apply, lowO2GradSmallU0Profile_apply, hE_eq, p, q, s]
  simpa only [hprof_eq] using small_u0_approx_isBigO (Real.exp (∫ η in (0 : ℝ)..t, p η))
    (∫ η in (0 : ℝ)..t, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ))

/-- Exact hyperbolic identity `cosh(√λ G(t; x)) / cosh(√λ x) = (1 + S(t)²) / ((1 - S(t)²) +
2 S(t) sinh(√λ x))` (L953). -/
theorem cosh_lowO2GradG_div_cosh_eq {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ) {t x : ℝ}
    (hnum : 0 < 1 - Real.exp (-x * Real.sqrt lam) * lowO2GradS k lam ψ t)
    (hden : 0 < Real.exp (-x * Real.sqrt lam) + lowO2GradS k lam ψ t) :
    Real.cosh (Real.sqrt lam * lowO2GradG k lam ψ t x) / Real.cosh (Real.sqrt lam * x) =
      (1 + (lowO2GradS k lam ψ t) ^ 2) /
        ((1 - (lowO2GradS k lam ψ t) ^ 2) +
          2 * lowO2GradS k lam ψ t * Real.sinh (Real.sqrt lam * x)) := by
  set κ : ℝ := Real.sqrt lam
  set S : ℝ := lowO2GradS k lam ψ t
  set E : ℝ := Real.exp (-x * κ)
  have hE_pos : 0 < E := Real.exp_pos _
  have hE_inv : Real.exp (κ * x) = E⁻¹ := by
    rw [show κ * x = -(-x * κ) by ring, Real.exp_neg]
  have hexp_G : Real.exp (κ * lowO2GradG k lam ψ t x) = (1 - E * S) / (E + S) := by
    rw [lowO2GradG_apply, exp_sqrt_div_sqrt_log hlam (div_pos hnum hden)]
  have hexp_neg_G : Real.exp (-(κ * lowO2GradG k lam ψ t x)) = (E + S) / (1 - E * S) := by
    rw [Real.exp_neg, hexp_G, inv_div]
  have hcosh_G : Real.cosh (κ * lowO2GradG k lam ψ t x) =
      ((1 - E * S) / (E + S) + (E + S) / (1 - E * S)) / 2 := by
    rw [Real.cosh_eq, hexp_G, hexp_neg_G]
  have hcosh_x : Real.cosh (κ * x) = (E⁻¹ + E) / 2 := by
    rw [Real.cosh_eq, Real.exp_neg, hE_inv, inv_inv]
  have hsinh_x : Real.sinh (κ * x) = (E⁻¹ - E) / 2 := by
    rw [Real.sinh_eq, Real.exp_neg, hE_inv, inv_inv]
  have hquad : (1 - S ^ 2) + 2 * S * Real.sinh (κ * x) = (1 - E * S) * (E + S) / E := by
    rw [hsinh_x]; field_simp [hE_pos.ne']; ring
  rw [hcosh_G, hquad, hcosh_x]
  have h1E : E⁻¹ + E ≠ 0 := by positivity
  field_simp [hnum.ne', hden.ne', hE_pos.ne', h1E]; ring

/-- Domain containment equivalence `x*(t) ≤ 1 ↔ S(t) ≤ tanh(√λ / 2)` for `0 < λ` and
`0 ≤ S(t) < 1` (L953–L954). -/
theorem lowO2GradFront_le_one_iff {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ) {t : ℝ}
    (hS0 : 0 ≤ lowO2GradS k lam ψ t) (hS1 : lowO2GradS k lam ψ t < 1) :
    lowO2GradFront k lam ψ t ≤ 1 ↔ lowO2GradS k lam ψ t ≤ Real.tanh (Real.sqrt lam / 2) := by
  set κ : ℝ := Real.sqrt lam
  set S : ℝ := lowO2GradS k lam ψ t
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr hlam
  have h1S : 0 < 1 - S := sub_pos.mpr hS1
  have h1pS : 0 < 1 + S := by linarith
  have htanh : Real.tanh (κ / 2) = (Real.exp κ - 1) / (Real.exp κ + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have he : Real.exp (-(κ / 2)) = (Real.exp (κ / 2))⁻¹ := Real.exp_neg _
    have hsq : Real.exp (κ / 2) * Real.exp (κ / 2) = Real.exp κ := by
      rw [← Real.exp_add]; congr 1; ring
    have hp : 0 < Real.exp (κ / 2) := Real.exp_pos _
    have hd : Real.exp (κ / 2) + (Real.exp (κ / 2))⁻¹ ≠ 0 := by positivity
    rw [he, div_div_div_cancel_right₀ two_ne_zero]
    rw [eq_div_iff (by positivity : Real.exp κ + 1 ≠ 0)]
    have hmul : (Real.exp (κ / 2) - (Real.exp (κ / 2))⁻¹) * (Real.exp κ + 1) =
        (Real.exp κ - 1) * (Real.exp (κ / 2) + (Real.exp (κ / 2))⁻¹) := by
      field_simp [hp.ne']
      rw [show Real.exp (κ / 2) ^ 2 = Real.exp (κ / 2) * Real.exp (κ / 2) from sq _, hsq]
    rw [div_mul_eq_mul_div, hmul, mul_div_cancel_right₀ _ hd]
  rw [lowO2GradFront_apply, one_div_mul_eq_div, div_le_one hκ_pos,
    Real.log_le_iff_le_exp (div_pos h1pS h1S), div_le_iff₀ h1S, htanh,
    le_div_iff₀ (by positivity : 0 < Real.exp κ + 1)]
  constructor <;> intro h <;> linarith

end LowO2Gradient

/-! ### 2. Low-O₂ symmetric configuration (`vout4`, Section 3.1.2, lines 955–975) -/

section LowO2Symmetric

/-- Spatial factor `f_symm(x) = k √λ sinh(√λ x)` of the separable chemotactic sensitivity
`α(t, x) = k v_x(t, x) = f_symm(x) ψ(t)` for `v(t, x) = ψ(t) cosh(√λ x)`. -/
noncomputable def lowO2SymmChemoSpace (k lam x : ℝ) : ℝ :=
  k * Real.sqrt lam * Real.sinh (Real.sqrt lam * x)
theorem lowO2SymmChemoSpace_def (k lam : ℝ) :
    lowO2SymmChemoSpace k lam = fun x ↦ k * Real.sqrt lam * Real.sinh (Real.sqrt lam * x) := by rfl
@[simp, grind =] theorem lowO2SymmChemoSpace_apply (k lam x : ℝ) :
    lowO2SymmChemoSpace k lam x = k * Real.sqrt lam * Real.sinh (Real.sqrt lam * x) := by rfl

/-- Exact characteristic map `F(t; s)` (`eq:ex3b_1`, using `Real.artanh`) for the low-O₂
symmetric configuration. -/
noncomputable def lowO2SymmF (k lam : ℝ) (ψ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (2 / Real.sqrt lam) * Real.artanh
    (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2))
theorem lowO2SymmF_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmF k lam ψ = fun t s ↦ (2 / Real.sqrt lam) * Real.artanh
      (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)) := by rfl
@[simp, grind =] theorem lowO2SymmF_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t s : ℝ) :
    lowO2SymmF k lam ψ t s = (2 / Real.sqrt lam) * Real.artanh
      (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)) := by rfl

/-- Exact spatial inverse `G(t; x)` (`eq:ex3b_2`, using `Real.artanh`) for the low-O₂
symmetric configuration. -/
noncomputable def lowO2SymmG (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (2 / Real.sqrt lam) * Real.artanh
    (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2))
theorem lowO2SymmG_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmG k lam ψ = fun t x ↦ (2 / Real.sqrt lam) * Real.artanh
      (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)) := by rfl
@[simp, grind =] theorem lowO2SymmG_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2SymmG k lam ψ t x = (2 / Real.sqrt lam) * Real.artanh
      (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)) := by rfl

/-- Source-printed characteristic map `F(t; s)` (`eq:ex3b_1`, L961) using `Real.arctan`. -/
noncomputable def lowO2SymmFPaper (k lam : ℝ) (ψ : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (2 / Real.sqrt lam) * Real.arctan
    (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2))
theorem lowO2SymmFPaper_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmFPaper k lam ψ = fun t s ↦ (2 / Real.sqrt lam) * Real.arctan
      (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)) := by rfl
@[simp, grind =] theorem lowO2SymmFPaper_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t s : ℝ) :
    lowO2SymmFPaper k lam ψ t s = (2 / Real.sqrt lam) * Real.arctan
      (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)) := by rfl

/-- Source-printed spatial inverse `G(t; x)` (`eq:ex3b_2`, L962) using `Real.arctan`. -/
noncomputable def lowO2SymmGPaper (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (2 / Real.sqrt lam) * Real.arctan
    (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2))
theorem lowO2SymmGPaper_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmGPaper k lam ψ = fun t x ↦ (2 / Real.sqrt lam) * Real.arctan
      (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)) := by rfl
@[simp, grind =] theorem lowO2SymmGPaper_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2SymmGPaper k lam ψ t x = (2 / Real.sqrt lam) * Real.arctan
      (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)) := by rfl

/-- Transition wavefront `x*(t) = 0` (`eq:ex3b_3`, L964) for the low-O₂ symmetric case. -/
def lowO2SymmFront (_k _lam : ℝ) (_ψ : ℝ → ℝ) (_t : ℝ) : ℝ := 0
theorem lowO2SymmFront_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmFront k lam ψ = fun _ ↦ 0 := by rfl
@[simp, grind =] theorem lowO2SymmFront_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    lowO2SymmFront k lam ψ t = 0 := by rfl

/-- Characteristic growth kernel `K(η, X) = m(v) - k λ v` for `v = outerCoshSol lam ψ` (L970). -/
noncomputable def lowO2SymmK (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) : ℝ :=
  m (outerCoshSol lam ψ η X) - k * lam * outerCoshSol lam ψ η X
theorem lowO2SymmK_def (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmK m k lam ψ = fun η X ↦
      m (outerCoshSol lam ψ η X) - k * lam * outerCoshSol lam ψ η X := by rfl
@[simp, grind =] theorem lowO2SymmK_apply (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) :
    lowO2SymmK m k lam ψ η X = m (outerCoshSol lam ψ η X) - k * lam * outerCoshSol lam ψ η X := by
  rfl

/-- Exact outer cell-density profile `u(x, t)` for the low-O₂ symmetric case (repaired from
`equfin` L968: the logistic denominator factor is `β = m(v)`, not `K = m(v) - k v_{xx}`). -/
noncomputable def lowO2SymmProfile (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u₀ (lowO2SymmG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
    lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))) /
    (1 + u₀ (lowO2SymmG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
      m (outerCoshSol lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x))) *
        Real.exp (∫ ξ in (0 : ℝ)..η,
          lowO2SymmK m k lam ψ ξ (lowO2SymmF k lam ψ ξ (lowO2SymmG k lam ψ t x))))
theorem lowO2SymmProfile_def (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) :
    lowO2SymmProfile k lam m u₀ ψ = fun t x ↦
      (u₀ (lowO2SymmG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))) /
        (1 + u₀ (lowO2SymmG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          m (outerCoshSol lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x))) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2SymmK m k lam ψ ξ (lowO2SymmF k lam ψ ξ (lowO2SymmG k lam ψ t x)))) := by rfl
@[simp, grind =] theorem lowO2SymmProfile_apply (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2SymmProfile k lam m u₀ ψ t x =
      (u₀ (lowO2SymmG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))) /
        (1 + u₀ (lowO2SymmG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          m (outerCoshSol lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x))) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2SymmK m k lam ψ ξ (lowO2SymmF k lam ψ ξ (lowO2SymmG k lam ψ t x)))) := by rfl

/-- Source-printed outer cell-density profile (`equfin`, L968) for the low-O₂ symmetric case,
putting `lowO2SymmK` in both `p` and `q` slots of `charDensitySol`. -/
noncomputable def lowO2SymmProfilePaper (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (u₀ (lowO2SymmG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
    lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))) /
    (1 + u₀ (lowO2SymmG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
      lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)) *
        Real.exp (∫ ξ in (0 : ℝ)..η,
          lowO2SymmK m k lam ψ ξ (lowO2SymmF k lam ψ ξ (lowO2SymmG k lam ψ t x))))
theorem lowO2SymmProfilePaper_def (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) :
    lowO2SymmProfilePaper k lam m u₀ ψ = fun t x ↦
      (u₀ (lowO2SymmG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))) /
        (1 + u₀ (lowO2SymmG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2SymmK m k lam ψ ξ (lowO2SymmF k lam ψ ξ (lowO2SymmG k lam ψ t x)))) := by rfl
@[simp, grind =] theorem lowO2SymmProfilePaper_apply (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2SymmProfilePaper k lam m u₀ ψ t x =
      (u₀ (lowO2SymmG k lam ψ t x) * Real.exp (∫ η in (0 : ℝ)..t,
        lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))) /
        (1 + u₀ (lowO2SymmG k lam ψ t x) * ∫ η in (0 : ℝ)..t,
          lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)) *
            Real.exp (∫ ξ in (0 : ℝ)..η,
              lowO2SymmK m k lam ψ ξ (lowO2SymmF k lam ψ ξ (lowO2SymmG k lam ψ t x)))) := by rfl

/-- Leading-order `O(u₀²)` outer density profile for linear growth `m(v) = m₀ v` and constant
initial data `u₀` in the low-O₂ symmetric case (L973). -/
noncomputable def lowO2SymmSmallU0Profile (m₀ k lam u₀ : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) : ℝ :=
  u₀ * (Real.sinh (Real.sqrt lam * x) /
    Real.sinh (Real.sqrt lam * lowO2SymmG k lam ψ t x)) ^ ((m₀ - k * lam) / (k * lam))
theorem lowO2SymmSmallU0Profile_def (m₀ k lam u₀ : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmSmallU0Profile m₀ k lam u₀ ψ = fun t x ↦ u₀ * (Real.sinh (Real.sqrt lam * x) /
      Real.sinh (Real.sqrt lam * lowO2SymmG k lam ψ t x)) ^ ((m₀ - k * lam) / (k * lam)) := by
  rfl
@[simp, grind =] theorem lowO2SymmSmallU0Profile_apply (m₀ k lam u₀ : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    lowO2SymmSmallU0Profile m₀ k lam u₀ ψ t x = u₀ * (Real.sinh (Real.sqrt lam * x) /
      Real.sinh (Real.sqrt lam * lowO2SymmG k lam ψ t x)) ^ ((m₀ - k * lam) / (k * lam)) := by
  rfl

theorem deriv_outerCoshSol_eq (k lam : ℝ) (ψ : ℝ → ℝ) (t x : ℝ) :
    deriv (fun z ↦ k * outerCoshSol lam ψ t z) x = lowO2SymmChemoSpace k lam x * ψ t := by
  have hd : HasDerivAt (fun z ↦ k * outerCoshSol lam ψ t z)
      (k * (ψ t * (Real.sqrt lam * Real.sinh (Real.sqrt lam * x)))) x := by
    simpa [outerCoshSol_apply] using ((hasDerivAt_cosh_sqrt_mul lam x).const_mul (ψ t)).const_mul k
  rw [hd.deriv, lowO2SymmChemoSpace_apply]; ring

theorem lowO2SymmF_zero (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    lowO2SymmF k lam ψ t 0 = 0 := by
  simp [lowO2SymmF_apply]

theorem lowO2SymmFront_eq_lowO2SymmF_zero (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    lowO2SymmFront k lam ψ t = lowO2SymmF k lam ψ t 0 := by
  simp [lowO2SymmFront_apply, lowO2SymmF_apply]

private lemma tanh_mul_sqrt_div_two_ne_zero {lam z : ℝ} (hlam : 0 < lam) (hz : z ≠ 0) :
    Real.tanh (z * Real.sqrt lam / 2) ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_ne_zero
    (Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero hz (Real.sqrt_pos.mpr hlam).ne') two_ne_zero))
    (Real.cosh_pos _).ne'

/-- Exact logarithmic spatial integral of `(k √λ sinh(√λ z))⁻¹` on same-sign intervals. -/
theorem integral_inv_lowO2SymmChemo_eq {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) {s x : ℝ}
    (hsx : 0 < s * x) :
    ∫ z in s..x, (lowO2SymmChemoSpace k lam z)⁻¹ =
      (1 / (k * lam)) *
        Real.log (Real.tanh (x * Real.sqrt lam / 2) / Real.tanh (s * Real.sqrt lam / 2)) := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hκ_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hz_ne : ∀ z ∈ uIcc s x, z ≠ 0 := by
    intro z hz h0; subst h0
    rcases mul_pos_iff.mp hsx with ⟨hs, hx⟩ | ⟨hs, hx⟩
    · have hmin : 0 < min s x := lt_min hs hx; linarith [hz.1]
    · have hmax : max s x < 0 := max_lt hs hx; linarith [hz.2]
  have hder : ∀ z ∈ uIcc s x,
      HasDerivAt (fun w ↦ (1 / (k * lam)) * Real.log (Real.tanh (w * Real.sqrt lam / 2)))
        (lowO2SymmChemoSpace k lam z)⁻¹ z := by
    intro z hz
    have ht_ne : Real.tanh (z * Real.sqrt lam / 2) ≠ 0 :=
      tanh_mul_sqrt_div_two_ne_zero hlam (hz_ne z hz)
    have h1 : HasDerivAt (fun w : ℝ ↦ w * Real.sqrt lam / 2) (Real.sqrt lam / 2) z := by
      simpa using ((hasDerivAt_id' z).mul_const (Real.sqrt lam)).div_const 2
    have h2 : HasDerivAt (Real.tanh ∘ fun w : ℝ ↦ w * Real.sqrt lam / 2)
        ((1 / Real.cosh (z * Real.sqrt lam / 2) ^ 2) * (Real.sqrt lam / 2)) z :=
      (Real.hasDerivAt_tanh (x := z * Real.sqrt lam / 2)).comp z h1
    have hsinh2 : Real.sinh (Real.sqrt lam * z) =
        2 * Real.sinh (z * Real.sqrt lam / 2) * Real.cosh (z * Real.sqrt lam / 2) := by
      rw [show Real.sqrt lam * z = 2 * (z * Real.sqrt lam / 2) by ring, Real.sinh_two_mul]
    have hsh_ne : Real.sinh (z * Real.sqrt lam / 2) ≠ 0 :=
      Real.sinh_ne_zero.mpr (div_ne_zero (mul_ne_zero (hz_ne z hz) hκ_pos.ne') two_ne_zero)
    have hch_ne : Real.cosh (z * Real.sqrt lam / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have halg : (1 / (k * lam)) *
        ((1 / Real.cosh (z * Real.sqrt lam / 2) ^ 2) * (Real.sqrt lam / 2) /
          Real.tanh (z * Real.sqrt lam / 2)) =
        (k * Real.sqrt lam *
          (2 * Real.sinh (z * Real.sqrt lam / 2) * Real.cosh (z * Real.sqrt lam / 2)))⁻¹ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      field_simp [hk, hκ_pos.ne', hsh_ne, hch_ne]
      exact hκ_sq
    rw [lowO2SymmChemoSpace_apply, hsinh2]
    exact ((h2.log ht_ne).const_mul (1 / (k * lam))).congr_deriv halg
  have hcont : ContinuousOn (fun z ↦ (lowO2SymmChemoSpace k lam z)⁻¹) (uIcc s x) :=
    ((continuous_const.mul (Real.continuous_sinh.comp
      (continuous_const.mul continuous_id))).continuousOn).inv₀ fun z hz ↦
      mul_ne_zero (mul_ne_zero hk hκ_pos.ne')
        (Real.sinh_ne_zero.mpr (mul_ne_zero hκ_pos.ne' (hz_ne z hz)))
  have hs_ne : Real.tanh (s * Real.sqrt lam / 2) ≠ 0 :=
    tanh_mul_sqrt_div_two_ne_zero hlam (hz_ne s left_mem_uIcc)
  have hx_ne : Real.tanh (x * Real.sqrt lam / 2) ≠ 0 :=
    tanh_mul_sqrt_div_two_ne_zero hlam (hz_ne x right_mem_uIcc)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont.intervalIntegrable, ← mul_sub,
    ← Real.log_div hx_ne hs_ne]

/-- `lowO2SymmF` solves the separable characteristic relation `separableCharCond` (`eq:x_sol`). -/
theorem separableCharCond_lowO2SymmF {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) (ψ : ℝ → ℝ)
    {t s : ℝ} (hs : s ≠ 0)
    (hdom : |Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)| < 1) :
    separableCharCond (lowO2SymmChemoSpace k lam) ψ s (lowO2SymmF k lam ψ t s) t := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have harg : lowO2SymmF k lam ψ t s * Real.sqrt lam / 2 =
      Real.artanh (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)) := by
    rw [lowO2SymmF_apply]; field_simp [hκ_pos.ne']
  have htanhF : Real.tanh (lowO2SymmF k lam ψ t s * Real.sqrt lam / 2) =
      Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2) := by
    rw [harg, Real.tanh_artanh (abs_lt.mp hdom)]
  have hs_tanh_ne : Real.tanh (s * Real.sqrt lam / 2) ≠ 0 :=
    tanh_mul_sqrt_div_two_ne_zero hlam hs
  have hsx : 0 < s * lowO2SymmF k lam ψ t s := by
    rcases lt_or_gt_of_ne hs with hs_neg | hs_pos
    · have ht_neg : Real.tanh (s * Real.sqrt lam / 2) < 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr
          (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hs_neg hκ_pos) two_pos)) (Real.cosh_pos _)
      have ha_neg : Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) ht_neg
      have hF_neg : lowO2SymmF k lam ψ t s < 0 := by
        rw [lowO2SymmF_apply]
        exact mul_neg_of_pos_of_neg (div_pos two_pos hκ_pos)
          (Real.artanh_neg ⟨(abs_lt.mp hdom).1, ha_neg⟩)
      exact mul_pos_of_neg_of_neg hs_neg hF_neg
    · have ht_pos : 0 < Real.tanh (s * Real.sqrt lam / 2) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr
          (div_pos (mul_pos hs_pos hκ_pos) two_pos)) (Real.cosh_pos _)
      have ha_pos : 0 < Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2) :=
        mul_pos (Real.exp_pos _) ht_pos
      have hF_pos : 0 < lowO2SymmF k lam ψ t s := by
        rw [lowO2SymmF_apply]
        exact mul_pos (div_pos two_pos hκ_pos)
          (Real.artanh_pos ⟨ha_pos, (abs_lt.mp hdom).2⟩)
      exact mul_pos hs_pos hF_pos
  rw [separableCharCond_iff, integral_inv_lowO2SymmChemo_eq hk hlam hsx, htanhF,
    mul_div_cancel_right₀ _ hs_tanh_ne, Real.log_exp]
  simp only [calT_apply]; field_simp [hk, hlam.ne']

/-- Left inverse identity `G(t; F(t; s)) = s` for the low-O₂ symmetric characteristic maps. -/
theorem lowO2SymmG_lowO2SymmF {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ) {t s : ℝ}
    (hdom : |Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)| < 1) :
    lowO2SymmG k lam ψ t (lowO2SymmF k lam ψ t s) = s := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have harg : lowO2SymmF k lam ψ t s * Real.sqrt lam / 2 =
      Real.artanh (Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)) := by
    rw [lowO2SymmF_apply]; field_simp [hκ_pos.ne']
  rw [lowO2SymmG_apply, harg, Real.tanh_artanh (abs_lt.mp hdom), ← mul_assoc, ← Real.exp_add,
    show -k * lam * calT ψ t + k * lam * calT ψ t = 0 by ring, Real.exp_zero, one_mul,
    Real.artanh_tanh]
  field_simp [hκ_pos.ne']

/-- Right inverse identity `F(t; G(t; x)) = x` for the low-O₂ symmetric characteristic maps. -/
theorem lowO2SymmF_lowO2SymmG {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ) {t x : ℝ}
    (hdom : |Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)| < 1) :
    lowO2SymmF k lam ψ t (lowO2SymmG k lam ψ t x) = x := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have harg : lowO2SymmG k lam ψ t x * Real.sqrt lam / 2 =
      Real.artanh (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)) := by
    rw [lowO2SymmG_apply]; field_simp [hκ_pos.ne']
  rw [lowO2SymmF_apply, harg, Real.tanh_artanh (abs_lt.mp hdom), ← mul_assoc, ← Real.exp_add,
    show k * lam * calT ψ t + -k * lam * calT ψ t = 0 by ring, Real.exp_zero, one_mul,
    Real.artanh_tanh]
  field_simp [hκ_pos.ne']

private lemma tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr hu) (Real.cosh_pos u)

private lemma arctan_lt_self_of_pos {x : ℝ} (hx : 0 < x) : Real.arctan x < x := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t - Real.arctan t) (Icc 0 x) :=
    (continuous_id.sub Real.continuous_arctan).continuousOn
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) x,
      HasDerivAt (fun w : ℝ ↦ w - Real.arctan w) (1 - 1 / (1 + t ^ 2)) t :=
    fun t _ ↦ (hasDerivAt_id t).sub (Real.hasDerivAt_arctan t)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t - Real.arctan t)
    (fun t : ℝ ↦ 1 - 1 / (1 + t ^ 2)) hx hcont hderiv
  have hc_pos : 0 < c := hc.1
  have hder_pos : 0 < 1 - 1 / (1 + c ^ 2) := by
    rw [sub_pos, div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos hc_pos]
  rw [Real.arctan_zero, sub_zero, sub_zero, sub_zero] at hslope
  have hpos : 0 < (x - Real.arctan x) / x := hslope ▸ hder_pos
  linarith [(div_pos_iff_of_pos_right hx).mp hpos]

private lemma tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  have hd : ∀ c ∈ Ici (0 : ℝ), HasDerivWithinAt Real.tanh (1 / Real.cosh c ^ 2) (Ici 0) c :=
    fun c _ ↦ (Real.hasDerivAt_tanh (x := c)).hasDerivWithinAt
  have hbd : ∀ c ∈ Ici (0 : ℝ), ‖(1 / Real.cosh c ^ 2 : ℝ)‖ ≤ 1 := by
    intro c _
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by nlinarith [Real.one_le_cosh c]) (by positivity)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbd (convex_Ici 0)
    (show (0 : ℝ) ∈ Ici 0 from le_rfl) hu
  have htnn : 0 ≤ Real.tanh u := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hu) (Real.cosh_pos u).le
  rw [Real.tanh_zero, sub_zero, sub_zero, one_mul, Real.norm_of_nonneg htnn,
    Real.norm_of_nonneg hu] at hmvt
  exact hmvt

/-- The printed `\arctan` formulas (`eq:ex3b_1`–`eq:ex3b_2`) fail mutual inversion even at
`t = 0`. -/
theorem lowO2SymmGPaper_lowO2SymmFPaper_ne {lam : ℝ} (hlam : 0 < lam) (k : ℝ) (ψ : ℝ → ℝ) :
    lowO2SymmGPaper k lam ψ 0 (lowO2SymmFPaper k lam ψ 0 1) ≠ 1 := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hu_pos : 0 < 1 * Real.sqrt lam / 2 := by positivity
  have h1 : Real.arctan (Real.tanh (1 * Real.sqrt lam / 2)) < Real.tanh (1 * Real.sqrt lam / 2) :=
    arctan_lt_self_of_pos (tanh_pos_of_pos hu_pos)
  have h2 : Real.tanh (1 * Real.sqrt lam / 2) ≤ 1 * Real.sqrt lam / 2 :=
    tanh_le_self_of_nonneg hu_pos.le
  have hF_lt : lowO2SymmFPaper k lam ψ 0 1 < 1 := by
    rw [lowO2SymmFPaper_apply, calT_zero, mul_zero, Real.exp_zero, one_mul,
      div_mul_eq_mul_div, div_lt_one hκ_pos]
    linarith
  have hF_pos : 0 < lowO2SymmFPaper k lam ψ 0 1 := by
    rw [lowO2SymmFPaper_apply, calT_zero, mul_zero, Real.exp_zero, one_mul]
    exact mul_pos (div_pos two_pos hκ_pos) (Real.arctan_pos.mpr (tanh_pos_of_pos hu_pos))
  intro heq
  have hv_pos : 0 < lowO2SymmFPaper k lam ψ 0 1 * Real.sqrt lam / 2 := by positivity
  have h3 : Real.arctan (Real.tanh (lowO2SymmFPaper k lam ψ 0 1 * Real.sqrt lam / 2)) <
      lowO2SymmFPaper k lam ψ 0 1 * Real.sqrt lam / 2 :=
    lt_of_lt_of_le (arctan_lt_self_of_pos (tanh_pos_of_pos hv_pos))
      (tanh_le_self_of_nonneg hv_pos.le)
  rw [lowO2SymmGPaper_apply, calT_zero, mul_zero, Real.exp_zero, one_mul] at heq
  have hmul := congrArg (fun z ↦ Real.sqrt lam * z) heq
  rw [← mul_assoc, mul_div_cancel₀ _ hκ_pos.ne', mul_one] at hmul
  linarith [mul_lt_mul_of_pos_right hF_lt hκ_pos]

/-- Time derivative of `lowO2SymmF` solving `eq:cF1b_general`:
`d/dt F(t; s) = k √λ sinh(√λ F(t; s)) ψ(t)`. -/
theorem hasDerivAt_lowO2SymmF_time {lam : ℝ} (hlam : 0 < lam) (k : ℝ) {ψ : ℝ → ℝ} {t s : ℝ}
    (hT : HasDerivAt (calT ψ) (ψ t) t)
    (hdom : |Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)| < 1) :
    HasDerivAt (fun τ ↦ lowO2SymmF k lam ψ τ s)
      (lowO2SymmChemoSpace k lam (lowO2SymmF k lam ψ t s) * ψ t) t := by
  set A : ℝ := Real.exp (k * lam * calT ψ t) * Real.tanh (s * Real.sqrt lam / 2)
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hκ_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hA' : HasDerivAt (fun τ ↦ Real.exp (k * lam * calT ψ τ) * Real.tanh (s * Real.sqrt lam / 2))
      (k * lam * ψ t * A) t := by
    have hE' : HasDerivAt (fun τ ↦ Real.exp (k * lam * calT ψ τ))
        (k * lam * ψ t * Real.exp (k * lam * calT ψ t)) t := by
      simpa [mul_comm] using ((hT.const_mul (k * lam)).exp)
    exact (hE'.mul_const (Real.tanh (s * Real.sqrt lam / 2))).congr_deriv (by simp only [A]; ring)
  have hart := (hA'.artanh (abs_lt.mp hdom)).const_mul (2 / Real.sqrt lam)
  change HasDerivAt
      (fun y ↦ 2 / Real.sqrt lam * Real.artanh
        (Real.exp (k * lam * calT ψ y) * Real.tanh (s * Real.sqrt lam / 2)))
      (2 / Real.sqrt lam * ((1 - A ^ 2)⁻¹ * (k * lam * ψ t * A))) t at hart
  refine hart.congr_deriv ?_
  have harg : lowO2SymmF k lam ψ t s * Real.sqrt lam / 2 = Real.artanh A := by
    rw [lowO2SymmF_apply]; field_simp [hκ_pos.ne']; congr 2; ring
  have hsinh2 : Real.sinh (Real.sqrt lam * lowO2SymmF k lam ψ t s) =
      2 * Real.sinh (lowO2SymmF k lam ψ t s * Real.sqrt lam / 2) *
        Real.cosh (lowO2SymmF k lam ψ t s * Real.sqrt lam / 2) := by
    rw [show Real.sqrt lam * lowO2SymmF k lam ψ t s =
      2 * (lowO2SymmF k lam ψ t s * Real.sqrt lam / 2) by ring, Real.sinh_two_mul]
  rw [lowO2SymmChemoSpace_apply, hsinh2]
  obtain ⟨u, hu⟩ : ∃ u, lowO2SymmF k lam ψ t s * Real.sqrt lam / 2 = u := ⟨_, rfl⟩
  rw [hu] at harg ⊢
  have hA_eq : A = Real.sinh u / Real.cosh u := by
    rw [← Real.tanh_eq_sinh_div_cosh, harg, Real.tanh_artanh (abs_lt.mp hdom)]
  have hcosh_ne : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hcosh2_ne : Real.cosh u ^ 2 ≠ 0 := pow_ne_zero 2 hcosh_ne
  have hid := Real.cosh_sq_sub_sinh_sq u
  have h1A2 : 1 - A ^ 2 ≠ 0 := by
    have hA1 : -1 < A := (abs_lt.mp hdom).1
    have hA2 : A < 1 := (abs_lt.mp hdom).2
    nlinarith
  rw [hA_eq]; field_simp [hκ_pos.ne', hcosh_ne, hcosh2_ne, h1A2]
  rw [hκ_sq, hid]; ring

/-- Explicit hyperbolic-cosine expansion of `lowO2SymmK` (L970). -/
theorem lowO2SymmK_eq (m : ℝ → ℝ) (k lam : ℝ) (ψ : ℝ → ℝ) (η X : ℝ) :
    lowO2SymmK m k lam ψ η X =
      m (ψ η * Real.cosh (Real.sqrt lam * X)) -
        k * lam * ψ η * Real.cosh (Real.sqrt lam * X) := by
  simp only [lowO2SymmK_apply, outerCoshSol_apply]; ring

/-- Exact derivation of `lowO2SymmProfile` from `charDensitySol`
(`eq:u_sol`, `p = K`, `q = m(v)`). -/
theorem lowO2SymmProfile_eq_charDensitySol (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    charDensitySol (u₀ (lowO2SymmG k lam ψ t x))
        (fun η ↦ lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))
        (fun η ↦ m (outerCoshSol lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))) t =
      lowO2SymmProfile k lam m u₀ ψ t x := by
  simp only [charDensitySol_apply, lowO2SymmProfile_apply]

/-- Source-printed `equfin` (`L968`) matches `charDensitySol` with `q = K` instead of `q = m(v)`. -/
theorem lowO2SymmProfilePaper_eq_charDensitySol (k lam : ℝ) (m u₀ ψ : ℝ → ℝ) (t x : ℝ) :
    charDensitySol (u₀ (lowO2SymmG k lam ψ t x))
        (fun η ↦ lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x)))
        (fun η ↦ lowO2SymmK m k lam ψ η (lowO2SymmF k lam ψ η (lowO2SymmG k lam ψ t x))) t =
      lowO2SymmProfilePaper k lam m u₀ ψ t x := by
  simp only [charDensitySol_apply, lowO2SymmProfilePaper_apply]

/-- Exact FTC characteristic integral for linear growth `m(v) = m₀ * v` along `F(η; s)`. -/
theorem integral_lowO2SymmK_linear_eq {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam) (m₀ : ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t s x : ℝ} (hs : s ≠ 0)
    (hF0 : lowO2SymmF k lam ψ 0 s = s) (hFt : lowO2SymmF k lam ψ t s = x)
    (hdom : ∀ η ∈ uIcc (0 : ℝ) t,
      |Real.exp (k * lam * calT ψ η) * Real.tanh (s * Real.sqrt lam / 2)| < 1) :
    ∫ η in (0 : ℝ)..t,
        lowO2SymmK (fun v ↦ m₀ * v) k lam ψ η (lowO2SymmF k lam ψ η s) =
      ((m₀ - k * lam) / (k * lam)) *
        Real.log (Real.sinh (Real.sqrt lam * x) / Real.sinh (Real.sqrt lam * s)) := by
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hκ_sq : Real.sqrt lam ^ 2 = lam := Real.sq_sqrt hlam.le
  have hF_ne : ∀ η ∈ uIcc (0 : ℝ) t, lowO2SymmF k lam ψ η s ≠ 0 := by
    intro η hη h0
    have hmul := congrArg (fun z ↦ Real.sqrt lam / 2 * z) h0
    rw [lowO2SymmF_apply, show Real.sqrt lam / 2 * ((2 / Real.sqrt lam) *
        Real.artanh (Real.exp (k * lam * calT ψ η) * Real.tanh (s * Real.sqrt lam / 2))) =
      Real.artanh (Real.exp (k * lam * calT ψ η) * Real.tanh (s * Real.sqrt lam / 2)) by
      field_simp [hκ_pos.ne'], mul_zero] at hmul
    have htanh0 := congrArg Real.tanh hmul
    rw [Real.tanh_artanh (abs_lt.mp (hdom η hη)), Real.tanh_zero, mul_eq_zero] at htanh0
    exact htanh0.elim (Real.exp_ne_zero _) (tanh_mul_sqrt_div_two_ne_zero hlam hs)
  have hder : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ ((m₀ - k * lam) / (k * lam)) *
        Real.log (Real.sinh (Real.sqrt lam * lowO2SymmF k lam ψ τ s)))
        (lowO2SymmK (fun v ↦ m₀ * v) k lam ψ η (lowO2SymmF k lam ψ η s)) η := by
    intro η hη
    have hF' := hasDerivAt_lowO2SymmF_time hlam k
      (hasDerivAt_calT_of_continuous hψ η) (hdom η hη)
    have hsinh' := (hasDerivAt_sinh_sqrt_mul lam (lowO2SymmF k lam ψ η s)).comp η hF'
    have hsinh_ne : Real.sinh (Real.sqrt lam * lowO2SymmF k lam ψ η s) ≠ 0 :=
      Real.sinh_ne_zero.mpr (mul_ne_zero hκ_pos.ne' (hF_ne η hη))
    have hlog' := (hsinh'.log hsinh_ne).const_mul ((m₀ - k * lam) / (k * lam))
    refine hlog'.congr_deriv ?_
    have halg : ((m₀ - k * lam) / (k * lam)) *
        (Real.sqrt lam * Real.cosh (Real.sqrt lam * lowO2SymmF k lam ψ η s) *
          (k * Real.sqrt lam * Real.sinh (Real.sqrt lam * lowO2SymmF k lam ψ η s) * ψ η) /
          Real.sinh (Real.sqrt lam * lowO2SymmF k lam ψ η s)) =
        m₀ * (ψ η * Real.cosh (Real.sqrt lam * lowO2SymmF k lam ψ η s)) -
          k * lam * ψ η * Real.cosh (Real.sqrt lam * lowO2SymmF k lam ψ η s) := by
      field_simp [hk, hκ_pos.ne', hsinh_ne]
      rw [hκ_sq]; ring
    rw [lowO2SymmK_eq, lowO2SymmChemoSpace_apply]
    exact halg
  have hint : IntervalIntegrable
      (fun η ↦ lowO2SymmK (fun v ↦ m₀ * v) k lam ψ η (lowO2SymmF k lam ψ η s)) volume 0 t := by
    have hF_cont : ContinuousOn (fun η ↦ lowO2SymmF k lam ψ η s) (uIcc (0 : ℝ) t) :=
      fun η hη ↦ (hasDerivAt_lowO2SymmF_time hlam k
        (hasDerivAt_calT_of_continuous hψ η) (hdom η hη)).continuousAt.continuousWithinAt
    have hrew : (fun η ↦ lowO2SymmK (fun v ↦ m₀ * v) k lam ψ η (lowO2SymmF k lam ψ η s)) =
        fun η ↦ (m₀ - k * lam) * (ψ η * Real.cosh (Real.sqrt lam * lowO2SymmF k lam ψ η s)) := by
      ext η; rw [lowO2SymmK_eq]; ring
    rw [hrew]
    exact (continuousOn_const.mul (hψ.continuousOn.mul
      (Real.continuous_cosh.comp_continuousOn (continuousOn_const.mul hF_cont)))).intervalIntegrable
  have hs_sinh_ne : Real.sinh (Real.sqrt lam * s) ≠ 0 :=
    Real.sinh_ne_zero.mpr (mul_ne_zero hκ_pos.ne' hs)
  have hx_sinh_ne : Real.sinh (Real.sqrt lam * x) ≠ 0 := by
    rw [← hFt]; exact Real.sinh_ne_zero.mpr (mul_ne_zero hκ_pos.ne' (hF_ne t right_mem_uIcc))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint, hFt, hF0, ← mul_sub,
    ← Real.log_div hx_sinh_ne hs_sinh_ne]

/-- `O(u₀²)` asymptotic outer density profile for linear growth `m(v) = m₀ * v` and constant
initial data `u₀` in the low-O₂ symmetric case (L973). -/
theorem lowO2Symm_linear_charDensitySol_small_u0_isBigO {k lam : ℝ} (hk : k ≠ 0) (hlam : 0 < lam)
    (m₀ : ℝ) {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t x : ℝ} (hx : x ≠ 0)
    (hdomG : |Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)| < 1)
    (hdom : ∀ η ∈ uIcc (0 : ℝ) t,
      |Real.exp (k * lam * calT ψ η) *
        Real.tanh (lowO2SymmG k lam ψ t x * Real.sqrt lam / 2)| < 1) :
    (fun u₀ : ℝ ↦
        lowO2SymmProfile k lam (fun v ↦ m₀ * v) (fun _ ↦ u₀) ψ t x -
          lowO2SymmSmallU0Profile m₀ k lam u₀ ψ t x)
      =O[𝓝 (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) ∧
    (fun u₀ : ℝ ↦
        lowO2SymmProfile k lam (fun v ↦ m₀ * v) (fun _ ↦ u₀) ψ t x -
          lowO2SymmSmallU0Profile m₀ k lam u₀ ψ t x)
      =O[𝓝[>] (0 : ℝ)] (fun u₀ : ℝ ↦ u₀ ^ 2) := by
  set s : ℝ := lowO2SymmG k lam ψ t x
  set p : ℝ → ℝ := fun η ↦ lowO2SymmK (fun v ↦ m₀ * v) k lam ψ η (lowO2SymmF k lam ψ η s)
  set q : ℝ → ℝ := fun η ↦ m₀ * outerCoshSol lam ψ η (lowO2SymmF k lam ψ η s)
  have hκ_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hs_ne : s ≠ 0 := by
    intro h0
    have hmul := congrArg (fun z ↦ Real.sqrt lam / 2 * z) h0
    dsimp only [s] at hmul
    rw [lowO2SymmG_apply, show Real.sqrt lam / 2 * ((2 / Real.sqrt lam) *
        Real.artanh (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2))) =
      Real.artanh (Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2)) by
      field_simp [hκ_pos.ne'], mul_zero] at hmul
    have htanh0 := congrArg Real.tanh hmul
    rw [Real.tanh_artanh (abs_lt.mp hdomG), Real.tanh_zero, mul_eq_zero] at htanh0
    exact htanh0.elim (Real.exp_ne_zero _) (tanh_mul_sqrt_div_two_ne_zero hlam hx)
  have hF0 : lowO2SymmF k lam ψ 0 s = s := by
    rw [lowO2SymmF_apply, calT_zero, mul_zero, Real.exp_zero, one_mul, Real.artanh_tanh]
    field_simp [hκ_pos.ne']
  have hFt : lowO2SymmF k lam ψ t s = x := lowO2SymmF_lowO2SymmG hlam k ψ hdomG
  have hsx_pos : 0 < Real.sinh (Real.sqrt lam * x) / Real.sinh (Real.sqrt lam * s) := by
    rcases lt_or_gt_of_ne hx with hx_neg | hx_pos
    · have ht_neg : Real.tanh (x * Real.sqrt lam / 2) < 0 := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_neg_of_neg_of_pos (Real.sinh_neg_iff.mpr
          (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hx_neg hκ_pos) two_pos)) (Real.cosh_pos _)
      have ha_neg : Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) ht_neg
      have hs_neg : s < 0 := by
        dsimp only [s]; rw [lowO2SymmG_apply]
        exact mul_neg_of_pos_of_neg (div_pos two_pos hκ_pos)
          (Real.artanh_neg ⟨(abs_lt.mp hdomG).1, ha_neg⟩)
      exact div_pos_of_neg_of_neg
        (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hκ_pos hx_neg))
        (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg hκ_pos hs_neg))
    · have ha_pos : 0 < Real.exp (-k * lam * calT ψ t) * Real.tanh (x * Real.sqrt lam / 2) :=
        mul_pos (Real.exp_pos _)
          (tanh_pos_of_pos (div_pos (mul_pos hx_pos hκ_pos) two_pos))
      have hs_pos : 0 < s := by
        dsimp only [s]; rw [lowO2SymmG_apply]
        exact mul_pos (div_pos two_pos hκ_pos)
          (Real.artanh_pos ⟨ha_pos, (abs_lt.mp hdomG).2⟩)
      exact div_pos
        (Real.sinh_pos_iff.mpr (mul_pos hκ_pos hx_pos))
        (Real.sinh_pos_iff.mpr (mul_pos hκ_pos hs_pos))
  have hE_eq : Real.exp (∫ η in (0 : ℝ)..t, p η) =
      (Real.sinh (Real.sqrt lam * x) / Real.sinh (Real.sqrt lam * s)) ^
        ((m₀ - k * lam) / (k * lam)) := by
    rw [integral_lowO2SymmK_linear_eq hk hlam m₀ hψ hs_ne hF0 hFt hdom, mul_comm,
      ← Real.rpow_def_of_pos hsx_pos]
  have hprof_eq : ∀ u₀ : ℝ,
      lowO2SymmProfile k lam (fun v ↦ m₀ * v) (fun _ ↦ u₀) ψ t x -
        lowO2SymmSmallU0Profile m₀ k lam u₀ ψ t x =
      u₀ * Real.exp (∫ η in (0 : ℝ)..t, p η) /
        (1 + u₀ * ∫ η in (0 : ℝ)..t, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ)) -
        u₀ * Real.exp (∫ η in (0 : ℝ)..t, p η) := by
    intro u₀
    simp only [lowO2SymmProfile_apply, lowO2SymmSmallU0Profile_apply, hE_eq, p, q, s]
  simpa only [hprof_eq] using small_u0_approx_isBigO (Real.exp (∫ η in (0 : ℝ)..t, p η))
    (∫ η in (0 : ℝ)..t, q η * Real.exp (∫ ξ in (0 : ℝ)..η, p ξ))

end LowO2Symmetric

/-! ### 3. Low-O₂ wavefront speed and monotonicity in `λ` (Section 4, lines 1021–1022) -/

section LowO2WavefrontSpeed

/-- Exact wavefront propagation speed `dx*/dt = k √λ ψ(t) / cos(k λ T(t))` in the low-O₂ gradient
configuration (repaired from L1021, which omits the factor `k` in the numerator). -/
noncomputable def lowO2GradFrontSpeed (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  k * Real.sqrt lam * ψ t / Real.cos (k * lam * calT ψ t)
theorem lowO2GradFrontSpeed_def (k lam : ℝ) (ψ : ℝ → ℝ) :
    lowO2GradFrontSpeed k lam ψ = fun t ↦
      k * Real.sqrt lam * ψ t / Real.cos (k * lam * calT ψ t) := by rfl
@[simp, grind =] theorem lowO2GradFrontSpeed_apply (k lam : ℝ) (ψ : ℝ → ℝ) (t : ℝ) :
    lowO2GradFrontSpeed k lam ψ t =
      k * Real.sqrt lam * ψ t / Real.cos (k * lam * calT ψ t) := by rfl

/-- Exact time derivative of `lowO2GradFront` when `0 < lam`, `Continuous ψ`, and
`|k * lam * calT ψ t| < π / 2` (Section 4, L1021). -/
theorem hasDerivAt_lowO2GradFront {lam : ℝ} (hlam : 0 < lam) (k : ℝ) {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) {t : ℝ} (hT : |k * lam * calT ψ t| < Real.pi / 2) :
    HasDerivAt (lowO2GradFront k lam ψ) (lowO2GradFrontSpeed k lam ψ t) t := by
  set θ : ℝ := k * lam * calT ψ t / 2
  have hθ_abs : |θ| < Real.pi / 4 := by
    rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith
  have hθ_Ioo : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [(abs_lt.mp hθ_abs).1, Real.pi_pos],
      by linarith [(abs_lt.mp hθ_abs).2, Real.pi_pos]⟩
  have hcos_θ : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hθ_Ioo).ne'
  have hS_abs : |lowO2GradS k lam ψ t| < 1 := by
    have hneg1 : (-1 : ℝ) = Real.tan (-(Real.pi / 4)) := by
      rw [Real.tan_neg, Real.tan_pi_div_four]
    rw [lowO2GradS_apply, abs_lt, hneg1, ← Real.tan_pi_div_four]
    rcases abs_lt.mp hθ_abs with ⟨hlo, hhi⟩
    exact ⟨Real.strictMonoOn_tan
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ_Ioo hlo,
      Real.strictMonoOn_tan
        hθ_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hhi⟩
  have hnum : 0 < 1 + Real.exp (-0 * Real.sqrt lam) * lowO2GradS k lam ψ t := by
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]; linarith [(abs_lt.mp hS_abs).1]
  have hden : 0 < Real.exp (-0 * Real.sqrt lam) - lowO2GradS k lam ψ t := by
    simp only [neg_zero, zero_mul, Real.exp_zero]; linarith [(abs_lt.mp hS_abs).2]
  have hder0 := hasDerivAt_lowO2GradF_time hlam k
    (hasDerivAt_calT_of_continuous hψ t) hcos_θ hnum hden
  have heq_fun : (fun τ ↦ lowO2GradF k lam ψ τ 0) = lowO2GradFront k lam ψ :=
    funext fun τ ↦ (lowO2GradFront_eq_lowO2GradF_zero k lam ψ τ).symm
  rw [heq_fun, ← lowO2GradFront_eq_lowO2GradF_zero] at hder0
  refine hder0.congr_deriv ?_
  set S : ℝ := lowO2GradS k lam ψ t
  have h1S : 0 < 1 - S := by linarith [(abs_lt.mp hS_abs).2]
  have h1pS : 0 < 1 + S := by linarith [(abs_lt.mp hS_abs).1]
  have hexp_x : Real.exp (Real.sqrt lam * lowO2GradFront k lam ψ t) = (1 + S) / (1 - S) := by
    rw [lowO2GradFront_apply, exp_sqrt_div_sqrt_log hlam (div_pos h1pS h1S)]
  have hexp_neg : Real.exp (-(Real.sqrt lam * lowO2GradFront k lam ψ t)) = (1 - S) / (1 + S) := by
    rw [Real.exp_neg, hexp_x, inv_div]
  have hcos_2θ : Real.cos (k * lam * calT ψ t) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [show k * lam * calT ψ t = 2 * θ by ring, Real.cos_two_mul']
  have hcos_2θ_ne : Real.cos (k * lam * calT ψ t) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (abs_lt.mp hT)).ne'
  have hdiff_ne : Real.cos θ ^ 2 - Real.sin θ ^ 2 ≠ 0 := hcos_2θ ▸ hcos_2θ_ne
  rw [lowO2GradChemoSpace_apply, lowO2GradFrontSpeed_apply, Real.cosh_eq, hexp_x, hexp_neg,
    hcos_2θ]
  simp only [S, lowO2GradS_apply, show k * lam * calT ψ t / 2 = θ by ring,
    Real.tan_eq_sin_div_cos]
  have htrig := Real.sin_sq_add_cos_sq θ
  have hsincos : ((1 + Real.sin θ / Real.cos θ) / (1 - Real.sin θ / Real.cos θ) +
      (1 - Real.sin θ / Real.cos θ) / (1 + Real.sin θ / Real.cos θ)) / 2 =
      1 / (Real.cos θ ^ 2 - Real.sin θ ^ 2) := by
    have hcm : Real.cos θ - Real.sin θ ≠ 0 := by
      intro h
      have : Real.cos θ ^ 2 - Real.sin θ ^ 2 =
          (Real.cos θ - Real.sin θ) * (Real.cos θ + Real.sin θ) := by ring
      rw [h, zero_mul] at this
      exact hdiff_ne this
    have hcp : Real.cos θ + Real.sin θ ≠ 0 := by
      intro h
      have : Real.cos θ ^ 2 - Real.sin θ ^ 2 =
          (Real.cos θ - Real.sin θ) * (Real.cos θ + Real.sin θ) := by ring
      rw [h, mul_zero] at this
      exact hdiff_ne this
    have hp : 1 + Real.sin θ / Real.cos θ = (Real.cos θ + Real.sin θ) / Real.cos θ :=
      one_add_div hcos_θ
    have hm : 1 - Real.sin θ / Real.cos θ = (Real.cos θ - Real.sin θ) / Real.cos θ :=
      one_sub_div hcos_θ
    rw [hp, hm, div_div_div_cancel_right₀ hcos_θ, div_div_div_cancel_right₀ hcos_θ,
      div_add_div _ _ hcm hcp]
    have hnum : (Real.cos θ + Real.sin θ) * (Real.cos θ + Real.sin θ) +
        (Real.cos θ - Real.sin θ) * (Real.cos θ - Real.sin θ) = 2 := by
      linear_combination 2 * htrig
    have hden' : (Real.cos θ - Real.sin θ) * (Real.cos θ + Real.sin θ) =
        Real.cos θ ^ 2 - Real.sin θ ^ 2 := by ring
    rw [hnum, hden', div_div, mul_comm, ← div_div, div_self two_ne_zero]
  rw [show (1 + Real.sin θ / Real.cos θ) / (1 - Real.sin θ / Real.cos θ) +
      (1 - Real.sin θ / Real.cos θ) / (1 + Real.sin θ / Real.cos θ) =
      2 * (1 / (Real.cos θ ^ 2 - Real.sin θ ^ 2)) by linarith [hsincos]]
  ring

/-- Strict monotonicity of the low-O₂ wavefront speed in chemoattractant uptake `λ` on
`0 < λ < π / (2 k T(t))` whenever `0 < k`, `0 < ψ(t)`, and `0 < T(t)` (Section 4, L1022). -/
theorem strictMonoOn_lowO2GradFrontSpeed_lam {k : ℝ} (hk : 0 < k) {ψ : ℝ → ℝ} {t : ℝ}
    (hψt : 0 < ψ t) (hTt : 0 < calT ψ t) :
    StrictMonoOn (fun lam ↦ lowO2GradFrontSpeed k lam ψ t)
      (Ioo 0 (Real.pi / (2 * k * calT ψ t))) := by
  intro lam₁ hlam₁ lam₂ hlam₂ hlt
  have hsqrt : Real.sqrt lam₁ < Real.sqrt lam₂ := Real.sqrt_lt_sqrt hlam₁.1.le hlt
  have hnum_lt : k * Real.sqrt lam₁ * ψ t < k * Real.sqrt lam₂ * ψ t :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsqrt hk) hψt
  have hnum2_pos : 0 < k * Real.sqrt lam₂ * ψ t := by
    have := Real.sqrt_pos.mpr hlam₂.1; positivity
  have harg1_nonneg : 0 ≤ k * lam₁ * calT ψ t := by positivity [hlam₁.1.le]
  have harg_lt : k * lam₁ * calT ψ t < k * lam₂ * calT ψ t :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hk) hTt
  have harg2_lt : k * lam₂ * calT ψ t < Real.pi / 2 := by
    have h2 : k * lam₂ * calT ψ t = (2 * k * calT ψ t) * lam₂ / 2 := by ring
    rw [h2, div_lt_div_iff_of_pos_right two_pos]
    exact (lt_div_iff₀' (by positivity)).mp hlam₂.2
  have hcos_lt : Real.cos (k * lam₂ * calT ψ t) < Real.cos (k * lam₁ * calT ψ t) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi_div_two harg1_nonneg harg2_lt.le harg_lt
  have hcos2_pos : 0 < Real.cos (k * lam₂ * calT ψ t) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, harg2_lt⟩
  simp only [lowO2GradFrontSpeed_apply]
  exact div_lt_div₀ hnum_lt hcos_lt.le hnum2_pos.le hcos2_pos

end LowO2WavefrontSpeed

end Papers.arxiv_2210_14217
