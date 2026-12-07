module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Blaschke, Ondřej Nicolas Karpíšek,
   "Mechanization of scalar field theory in 1+1 dimensions", arXiv:2202.05675 (v2),
   https://arxiv.org/abs/2202.05675. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.NumberTheory.ZetaValues

/-!
# Scalar Field Theory in 1+1 Dimensions and Collective Coordinate Models

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
continuum 1+1-dimensional scalar field theory foundations and benchmark collective coordinate
models from Section I of Filip Blaschke and Ondřej Nicolas Karpíšek, *"Mechanization of scalar
field theory in 1+1 dimensions"* (`arXiv:2202.05675v2`):

1. **Continuum 1+1D scalar field densities (`scalarLagrangianDensity`, `scalarEnergyDensity`,
   `scalarMomentumDensity`)**: canonical Lagrangian, energy, and momentum densities, algebraic
   identities, and the Bogomolny lower bound for static configurations.
2. **Double-well $\phi^4$ potential (`phi4Potential`, `phi4Primitive`)**: degenerate vacua at
   $\phi = \pm 1$, first and second derivatives (`iteratedDeriv 2 phi4Potential (±1) = 4`),
   nonnegativity, and exact primitive antiderivative.
3. **Exact static BPS kink (`bpsKink`)**: `Real.tanh x` satisfying the first-order BPS equation,
   the second-order static Euler–Lagrange equation, total rest mass `4 / 3`, and second energy
   moment `(Real.pi ^ 2 - 6) / 9`.
4. **Relativistic BPS kink collective coordinate model (`bpsKinkAnsatz`,
   `bpsKinkCCMLagrangian`)**: exact spatial integration of the two-modulus scaling-and-translation
   ansatz $\tanh(b(t)(x - a(t)))$ for $b(t) > 0$.
5. **Gaussian oscillon collective coordinate model (`gaussianOscillonAnsatz`,
   `gaussianOscillonReducedLag`)**: exact Gaussian-moment integration of the two-modulus
   amplitude-and-width ansatz $-1 + A(t) \exp(-x^2 / R(t)^2)$ for $R(t) > 0$.

## Main declarations

- `scalarLagrangianDensity`, `scalarEnergyDensity`, `scalarMomentumDensity`
- `phi4Potential`, `phi4Primitive`, `phi4Potential_neg_one`, `phi4Potential_one`,
  `deriv_phi4Potential_neg_one`, `deriv_phi4Potential_one`,
  `iteratedDeriv_two_phi4Potential_neg_one`, `iteratedDeriv_two_phi4Potential_one`,
  `hasDerivAt_phi4Primitive`, `phi4Potential_nonneg`
- `bpsKink`, `hasDerivAt_bpsKink`, `bpsKink_bps_eq`, `bpsKink_eulerLagrange`, `bpsKink_mass_eq`,
  `bpsKink_secondMoment_eq`
- `bpsKinkAnsatz`, `bpsKinkCCMLagrangian`, `integral_bpsKinkAnsatz_lagrangian`
- `gaussianOscillonAnsatz`, `gaussianOscillonReducedLag`,
  `integral_gaussianOscillonAnsatz_lagrangian`

## Source correspondence

- `master2.tex` (`arXiv:2202.05675v2`), Section I:
  - Double-well potential $V(\phi) = \tfrac{1}{2}(1 - \phi^2)^2$ and static kink
    $\phi_K(x) = \tanh(x)$ (`phi4Potential`, `bpsKink`);
  - Continuum Lagrangian, momentum, and energy densities (,
    `scalarLagrangianDensity`, `scalarMomentumDensity`, `scalarEnergyDensity`);
  - Relativistic BPS kink collective coordinate ansatz and effective Lagrangian
    (, `bpsKinkAnsatz`, `bpsKinkCCMLagrangian`,
    `integral_bpsKinkAnsatz_lagrangian`);
  - Gaussian oscillon collective coordinate ansatz and reduced effective Lagrangian
    (, `gaussianOscillonAnsatz`, `gaussianOscillonReducedLag`,
    `integral_gaussianOscillonAnsatz_lagrangian`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_05675

open Filter MeasureTheory
open scoped Topology

/-! ### 1. Continuum 1+1D scalar field densities -/

/-- Lagrangian density of a 1+1-dimensional real scalar field with potential `V`, field value `φ`,
time derivative `dtφ`, and spatial derivative `dxφ`. -/
noncomputable def scalarLagrangianDensity (V : ℝ → ℝ) (φ dtφ dxφ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dtφ ^ 2 - (1 / 2 : ℝ) * dxφ ^ 2 - V φ

/-- Definitional unfolding lemma for `scalarLagrangianDensity`. -/
theorem scalarLagrangianDensity_def (V : ℝ → ℝ) (φ dtφ dxφ : ℝ) :
    scalarLagrangianDensity V φ dtφ dxφ =
      (1 / 2 : ℝ) * dtφ ^ 2 - (1 / 2 : ℝ) * dxφ ^ 2 - V φ :=
  rfl

/-- Energy density of a 1+1-dimensional real scalar field with potential `V`, field value `φ`,
time derivative `dtφ`, and spatial derivative `dxφ`. -/
noncomputable def scalarEnergyDensity (V : ℝ → ℝ) (φ dtφ dxφ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dtφ ^ 2 + (1 / 2 : ℝ) * dxφ ^ 2 + V φ

/-- Definitional unfolding lemma for `scalarEnergyDensity`. -/
theorem scalarEnergyDensity_def (V : ℝ → ℝ) (φ dtφ dxφ : ℝ) :
    scalarEnergyDensity V φ dtφ dxφ =
      (1 / 2 : ℝ) * dtφ ^ 2 + (1 / 2 : ℝ) * dxφ ^ 2 + V φ :=
  rfl

/-- Canonical momentum density `-dtφ * dxφ` of a 1+1-dimensional real scalar field. -/
noncomputable def scalarMomentumDensity (dtφ dxφ : ℝ) : ℝ :=
  -(dtφ * dxφ)

/-- Definitional unfolding lemma for `scalarMomentumDensity`. -/
theorem scalarMomentumDensity_def (dtφ dxφ : ℝ) :
    scalarMomentumDensity dtφ dxφ = -(dtφ * dxφ) :=
  rfl

/-- The scalar energy density is nonnegative whenever `V φ ≥ 0`. -/
theorem scalarEnergyDensity_nonneg {V : ℝ → ℝ} {φ : ℝ} (hV : 0 ≤ V φ) (dtφ dxφ : ℝ) :
    0 ≤ scalarEnergyDensity V φ dtφ dxφ := by
  rw [scalarEnergyDensity_def]
  positivity

/-- Sum of the Lagrangian density and energy density equals `dtφ ^ 2`. -/
theorem scalarLagrangianDensity_add_scalarEnergyDensity (V : ℝ → ℝ) (φ dtφ dxφ : ℝ) :
    scalarLagrangianDensity V φ dtφ dxφ + scalarEnergyDensity V φ dtφ dxφ = dtφ ^ 2 := by
  rw [scalarLagrangianDensity_def, scalarEnergyDensity_def]
  ring

/-- Difference of the energy density and Lagrangian density equals `dxφ ^ 2 + 2 * V φ`. -/
theorem scalarEnergyDensity_sub_scalarLagrangianDensity (V : ℝ → ℝ) (φ dtφ dxφ : ℝ) :
    scalarEnergyDensity V φ dtφ dxφ - scalarLagrangianDensity V φ dtφ dxφ =
      dxφ ^ 2 + 2 * V φ := by
  rw [scalarEnergyDensity_def, scalarLagrangianDensity_def]
  ring

/-- Bogomolny identity decomposing the static scalar energy density when `0 ≤ V φ`. -/
theorem scalarEnergyDensity_static_eq_bps {V : ℝ → ℝ} {φ : ℝ} (hV : 0 ≤ V φ) (dxφ : ℝ) :
    scalarEnergyDensity V φ 0 dxφ =
      (1 / 2 : ℝ) * (dxφ - Real.sqrt (2 * V φ)) ^ 2 + dxφ * Real.sqrt (2 * V φ) := by
  rw [scalarEnergyDensity_def]
  have hsq : Real.sqrt (2 * V φ) ^ 2 = 2 * V φ := Real.sq_sqrt (by linarith)
  linear_combination -(1 / 2 : ℝ) * hsq

/-- Bogomolny lower bound on the static scalar energy density when `0 ≤ V φ`. -/
theorem scalarEnergyDensity_static_ge_bps {V : ℝ → ℝ} {φ : ℝ} (hV : 0 ≤ V φ) (dxφ : ℝ) :
    dxφ * Real.sqrt (2 * V φ) ≤ scalarEnergyDensity V φ 0 dxφ := by
  rw [scalarEnergyDensity_static_eq_bps hV dxφ]
  linarith [sq_nonneg (dxφ - Real.sqrt (2 * V φ))]

/-! ### 2. Double-well φ⁴ potential and primitive -/

/-- Double-well `φ⁴` potential `(1 / 2) * (1 - φ ^ 2) ^ 2` with degenerate vacua at `±1`. -/
noncomputable def phi4Potential (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - φ ^ 2) ^ 2

/-- Definitional unfolding lemma for `phi4Potential`. -/
theorem phi4Potential_def (φ : ℝ) :
    phi4Potential φ = (1 / 2 : ℝ) * (1 - φ ^ 2) ^ 2 :=
  rfl

/-- Polynomial primitive `(1 / 2) * (φ - (2 / 3) * φ ^ 3 + (1 / 5) * φ ^ 5)` of `phi4Potential`. -/
noncomputable def phi4Primitive (φ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (φ - (2 / 3 : ℝ) * φ ^ 3 + (1 / 5 : ℝ) * φ ^ 5)

/-- Definitional unfolding lemma for `phi4Primitive`. -/
theorem phi4Primitive_def (φ : ℝ) :
    phi4Primitive φ = (1 / 2 : ℝ) * (φ - (2 / 3 : ℝ) * φ ^ 3 + (1 / 5 : ℝ) * φ ^ 5) :=
  rfl

/-- The double-well `φ⁴` potential is everywhere nonnegative. -/
theorem phi4Potential_nonneg (φ : ℝ) : 0 ≤ phi4Potential φ := by
  rw [phi4Potential_def]
  positivity

/-- The vacuum `φ = -1` has zero potential energy. -/
theorem phi4Potential_neg_one : phi4Potential (-1) = 0 := by
  rw [phi4Potential_def]
  norm_num

/-- The vacuum `φ = 1` has zero potential energy. -/
theorem phi4Potential_one : phi4Potential 1 = 0 := by
  rw [phi4Potential_def]
  norm_num

/-- Explicit derivative of `phi4Potential` at `φ`. -/
theorem hasDerivAt_phi4Potential (φ : ℝ) :
    HasDerivAt phi4Potential (-2 * φ * (1 - φ ^ 2)) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 - x ^ 2) ^ 2)
      (2 * (1 - φ ^ 2) ^ 1 * (0 - 2 * φ ^ 1)) φ :=
    ((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_pow 2 φ)).pow 2
  refine (h1.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  ring

/-- Value of `deriv phi4Potential φ`. -/
theorem deriv_phi4Potential (φ : ℝ) :
    deriv phi4Potential φ = -2 * φ * (1 - φ ^ 2) :=
  (hasDerivAt_phi4Potential φ).deriv

/-- The vacuum `φ = -1` is a critical point of `phi4Potential`. -/
theorem deriv_phi4Potential_neg_one : deriv phi4Potential (-1) = 0 := by
  rw [deriv_phi4Potential]
  norm_num

/-- The vacuum `φ = 1` is a critical point of `phi4Potential`. -/
theorem deriv_phi4Potential_one : deriv phi4Potential 1 = 0 := by
  rw [deriv_phi4Potential]
  norm_num

/-- Explicit second derivative `iteratedDeriv 2 phi4Potential φ = 6 * φ ^ 2 - 2`. -/
theorem iteratedDeriv_two_phi4Potential (φ : ℝ) :
    iteratedDeriv 2 phi4Potential φ = 6 * φ ^ 2 - 2 := by
  have hfn : deriv phi4Potential = fun x : ℝ ↦ -2 * x * (1 - x ^ 2) :=
    funext deriv_phi4Potential
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfn]
  have h1 : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2 * 1) φ :=
    (hasDerivAt_id φ).const_mul (-2 : ℝ)
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) - x ^ 2) (0 - 2 * φ ^ 1) φ :=
    (hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_pow 2 φ)
  have hd : HasDerivAt (fun x : ℝ ↦ -2 * x * (1 - x ^ 2)) (6 * φ ^ 2 - 2) φ := by
    refine (h1.mul h2).congr_deriv ?_
    ring
  exact hd.deriv

/-- Curvature of `phi4Potential` at the vacuum `φ = -1` equals `4`. -/
theorem iteratedDeriv_two_phi4Potential_neg_one : iteratedDeriv 2 phi4Potential (-1) = 4 := by
  rw [iteratedDeriv_two_phi4Potential]
  norm_num

/-- Curvature of `phi4Potential` at the vacuum `φ = 1` equals `4`. -/
theorem iteratedDeriv_two_phi4Potential_one : iteratedDeriv 2 phi4Potential 1 = 4 := by
  rw [iteratedDeriv_two_phi4Potential]
  norm_num

/-- `phi4Primitive` is an everywhere-valid antiderivative of `phi4Potential`. -/
theorem hasDerivAt_phi4Primitive (φ : ℝ) :
    HasDerivAt phi4Primitive (phi4Potential φ) φ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x - (2 / 3 : ℝ) * x ^ 3)
      (1 - (2 / 3 : ℝ) * (3 * φ ^ 2)) φ :=
    (hasDerivAt_id φ).sub ((hasDerivAt_pow 3 φ).const_mul (2 / 3 : ℝ))
  have h2 : HasDerivAt (fun x : ℝ ↦ x - (2 / 3 : ℝ) * x ^ 3 + (1 / 5 : ℝ) * x ^ 5)
      ((1 - (2 / 3 : ℝ) * (3 * φ ^ 2)) + (1 / 5 : ℝ) * (5 * φ ^ 4)) φ :=
    h1.add ((hasDerivAt_pow 5 φ).const_mul (1 / 5 : ℝ))
  refine (h2.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [phi4Potential_def]
  ring

/-- Net integral of `phi4Potential` between the two vacua `-1` and `1` equals `8 / 15`. -/
theorem phi4Primitive_one_sub_neg_one : phi4Primitive 1 - phi4Primitive (-1) = 8 / 15 := by
  rw [phi4Primitive_def, phi4Primitive_def]
  norm_num

/-! ### 3. Exact static BPS kink and its moments -/

/-- Exact static BPS kink solution `Real.tanh x` interpolating between `-1` and `1`. -/
noncomputable def bpsKink (x : ℝ) : ℝ :=
  Real.tanh x

/-- Definitional unfolding lemma for `bpsKink`. -/
theorem bpsKink_def (x : ℝ) : bpsKink x = Real.tanh x :=
  rfl

private lemma one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x ^ 2 = 1 / Real.cosh x ^ 2 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  field_simp
  linear_combination Real.cosh_sq_sub_sinh_sq x

private lemma inv_cosh_le_two_mul_exp_neg (x : ℝ) :
    1 / Real.cosh x ≤ 2 * Real.exp (-x) := by
  rw [Real.cosh_eq]
  have hexp : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have hpos : 0 < Real.exp x + Real.exp (-x) := by positivity
  rw [one_div, inv_div, div_le_iff₀ hpos]
  calc
    2 = 2 * Real.exp (-x) * Real.exp x := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ 2 * Real.exp (-x) * (Real.exp x + Real.exp (-x)) := by
      gcongr
      linarith

private lemma inv_cosh_sq_le_four_mul_exp_neg (x : ℝ) :
    1 / Real.cosh x ^ 2 ≤ 4 * Real.exp (-2 * x) := by
  calc
    1 / Real.cosh x ^ 2 = (1 / Real.cosh x) ^ 2 := by ring
    _ ≤ (2 * Real.exp (-x)) ^ 2 := by gcongr; exact inv_cosh_le_two_mul_exp_neg x
    _ = 4 * Real.exp (-2 * x) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      ring_nf

/-- `bpsKink` has derivative `1 / Real.cosh x ^ 2` at every `x : ℝ`. -/
theorem hasDerivAt_bpsKink (x : ℝ) :
    HasDerivAt bpsKink (1 / Real.cosh x ^ 2) x := by
  have hfn : bpsKink = fun y : ℝ ↦ Real.sinh y / Real.cosh y := by
    ext y
    exact Real.tanh_eq_sinh_div_cosh y
  rw [hfn]
  have hdiv : HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  refine hdiv.congr_deriv ?_
  have hid : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
    linear_combination Real.cosh_sq_sub_sinh_sq x
  rw [hid]

/-- Spatial derivative of `bpsKink` equals `1 / Real.cosh x ^ 2`. -/
theorem deriv_bpsKink (x : ℝ) : deriv bpsKink x = 1 / Real.cosh x ^ 2 :=
  (hasDerivAt_bpsKink x).deriv

/-- The static BPS kink satisfies the first-order Bogomolny equation
`deriv bpsKink x = Real.sqrt (2 * phi4Potential (bpsKink x))`. -/
theorem bpsKink_bps_eq (x : ℝ) :
    deriv bpsKink x = Real.sqrt (2 * phi4Potential (bpsKink x)) := by
  rw [deriv_bpsKink, bpsKink_def, phi4Potential_def, one_sub_tanh_sq]
  have hEq : 2 * ((1 / 2 : ℝ) * (1 / Real.cosh x ^ 2) ^ 2) = (1 / Real.cosh x ^ 2) ^ 2 := by
    ring
  rw [hEq, Real.sqrt_sq (by positivity)]

/-- The static BPS kink satisfies the second-order static Euler–Lagrange equation. -/
theorem bpsKink_eulerLagrange (x : ℝ) :
    deriv (deriv bpsKink) x = deriv phi4Potential (bpsKink x) := by
  have hfn : deriv bpsKink = fun y : ℝ ↦ 1 / Real.cosh y ^ 2 := funext deriv_bpsKink
  rw [hfn, deriv_phi4Potential, bpsKink_def, one_sub_tanh_sq, Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hpow : HasDerivAt (fun y : ℝ ↦ Real.cosh y ^ 2) (2 * Real.cosh x ^ 1 * Real.sinh x) x :=
    (Real.hasDerivAt_cosh x).pow 2
  have hd : HasDerivAt (fun y : ℝ ↦ 1 / Real.cosh y ^ 2)
      (-2 * Real.sinh x / Real.cosh x ^ 3) x := by
    have hinv : HasDerivAt (fun y : ℝ ↦ (Real.cosh y ^ 2)⁻¹)
        (-(2 * Real.cosh x ^ 1 * Real.sinh x) / (Real.cosh x ^ 2) ^ 2) x :=
      hpow.fun_inv (pow_ne_zero 2 hcosh)
    have hinv' : HasDerivAt (fun y : ℝ ↦ 1 / Real.cosh y ^ 2)
        (-(2 * Real.cosh x ^ 1 * Real.sinh x) / (Real.cosh x ^ 2) ^ 2) x := by
      simpa only [one_div] using hinv
    refine hinv'.congr_deriv ?_
    field_simp
  rw [hd.deriv]
  field_simp

private lemma tendsto_inv_cosh_atTop :
    Tendsto (fun x : ℝ ↦ 1 / Real.cosh x) atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ ↦ 2 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul 2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun x ↦ by positivity) inv_cosh_le_two_mul_exp_neg

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have hfn : Real.tanh = fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)) := by
    ext x
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
    have h2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hA : Real.exp x * Real.exp (-x) ^ 2 = Real.exp (-x) := by
      calc
        Real.exp x * Real.exp (-x) ^ 2 = (Real.exp x * Real.exp (-x)) * Real.exp (-x) := by ring
        _ = 1 * Real.exp (-x) := by rw [h1]
        _ = Real.exp (-x) := one_mul _
    rw [h2]
    field_simp
    calc
      (Real.exp x - Real.exp (-x)) * (1 + Real.exp (-x) ^ 2) =
          Real.exp x + Real.exp x * Real.exp (-x) ^ 2 - Real.exp (-x) - Real.exp (-x) ^ 3 := by
        ring
      _ = Real.exp x + Real.exp (-x) - Real.exp (-x) - Real.exp (-x) ^ 3 := by rw [hA]
      _ = Real.exp x - Real.exp (-x) + Real.exp (-x) - Real.exp (-x) ^ 3 := by ring
      _ = Real.exp x - Real.exp x * Real.exp (-x) ^ 2 + Real.exp (-x) - Real.exp (-x) ^ 3 := by
        rw [hA]
      _ = (Real.exp x + Real.exp (-x)) * (1 - Real.exp (-x) ^ 2) := by ring
  rw [hfn]
  have hexp2 : Tendsto (fun x : ℝ ↦ Real.exp (-2 * x)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun x : ℝ ↦ Real.exp (-(2 * x))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
    simpa [neg_mul] using hcomp
  have hdiv : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / (1 + Real.exp (-2 * x)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    (tendsto_const_nhds.sub hexp2).div (tendsto_const_nhds.add hexp2) (by norm_num)
  simpa using hdiv

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have hfn : Real.tanh = fun x : ℝ ↦ -Real.tanh (-x) := by
    ext x
    rw [Real.tanh_neg, neg_neg]
  rw [hfn]
  simpa using (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg

/-- Asymptotic limit `bpsKink x → 1` as `x → +∞`. -/
theorem bpsKink_tendsto_atTop : Tendsto bpsKink atTop (𝓝 1) :=
  tendsto_tanh_atTop

/-- Asymptotic limit `bpsKink x → -1` as `x → -∞`. -/
theorem bpsKink_tendsto_atBot : Tendsto bpsKink atBot (𝓝 (-1)) :=
  tendsto_tanh_atBot

private lemma integrable_even_of_integrableOn_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hIoi : IntegrableOn f (Set.Ioi 0)) : Integrable f := by
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def, heven] using hIoi

private lemma integral_even_eq_two_mul_Ioi {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (hInt : Integrable f) : ∫ x : ℝ, f x = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hInt.integrableOn hInt.integrableOn]
  have hIic : ∫ x in Set.Iic (0 : ℝ), f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have hcomp : ∫ x in Set.Ioi (0 : ℝ), f (-x) = ∫ x in Set.Iic (0 : ℝ), f x := by
      simp
    rw [← hcomp]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x
  linarith

private lemma integral_odd_eq_zero {f : ℝ → ℝ} (hodd : ∀ x, f (-x) = -f x) :
    ∫ x : ℝ, f x = 0 := by
  have hneg : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := integral_neg_eq_self f volume
  have hneg2 : ∫ x : ℝ, f (-x) = -(∫ x : ℝ, f x) := by
    simp_rw [hodd, integral_neg]
  linarith

private lemma hasDerivAt_inv_cosh_cube_antideriv (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * Real.tanh y +
      (1 / 3 : ℝ) * (Real.sinh y / Real.cosh y ^ 3)) (1 / Real.cosh x ^ 4) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hd1 : HasDerivAt (fun y : ℝ ↦ (2 / 3 : ℝ) * Real.tanh y)
      ((2 / 3 : ℝ) * (1 / Real.cosh x ^ 2)) x :=
    (hasDerivAt_bpsKink x).const_mul (2 / 3 : ℝ)
  have hd2 : HasDerivAt (fun y : ℝ ↦ Real.sinh y / Real.cosh y ^ 3)
      ((Real.cosh x * Real.cosh x ^ 3 -
        Real.sinh x * (3 * Real.cosh x ^ 2 * Real.sinh x)) / (Real.cosh x ^ 3) ^ 2) x :=
    (Real.hasDerivAt_sinh x).div ((Real.hasDerivAt_cosh x).pow 3) (pow_ne_zero 3 hcosh)
  refine (hd1.add (hd2.const_mul (1 / 3 : ℝ))).congr_deriv ?_
  have hid : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
    linear_combination -(Real.cosh_sq_sub_sinh_sq x)
  field_simp
  rw [hid]
  ring

private lemma tendsto_inv_cosh_cube_antideriv :
    Tendsto (fun x : ℝ ↦ (2 / 3 : ℝ) * Real.tanh x +
      (1 / 3 : ℝ) * (Real.sinh x / Real.cosh x ^ 3)) atTop (𝓝 (2 / 3)) := by
  have hsec : Tendsto (fun x : ℝ ↦ Real.tanh x * (1 / Real.cosh x) ^ 2) atTop (𝓝 0) := by
    have hmul : Tendsto (fun x : ℝ ↦ Real.tanh x * (1 / Real.cosh x) ^ 2) atTop
        (𝓝 (1 * 0 ^ 2)) :=
      tendsto_tanh_atTop.mul (tendsto_inv_cosh_atTop.pow 2)
    have h0 : (1 : ℝ) * 0 ^ 2 = 0 := by norm_num
    rwa [h0] at hmul
  have hsec' : Tendsto (fun x : ℝ ↦ Real.sinh x / Real.cosh x ^ 3) atTop (𝓝 0) := by
    refine hsec.congr' (Eventually.of_forall fun x ↦ ?_)
    rw [Real.tanh_eq_sinh_div_cosh]
    ring
  have hsum : Tendsto (fun x : ℝ ↦ (2 / 3 : ℝ) * Real.tanh x +
      (1 / 3 : ℝ) * (Real.sinh x / Real.cosh x ^ 3)) atTop
      (𝓝 ((2 / 3 : ℝ) * 1 + (1 / 3 : ℝ) * 0)) :=
    (tendsto_tanh_atTop.const_mul (2 / 3 : ℝ)).add (hsec'.const_mul (1 / 3 : ℝ))
  simpa using hsum

/-- Total integral of `1 / Real.cosh x ^ 4` over the real line equals `4 / 3`. -/
theorem integral_inv_cosh_sq_sq : ∫ x : ℝ, 1 / Real.cosh x ^ 4 = 4 / 3 := by
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 : ℝ) / Real.cosh x ^ 4 := fun x _ ↦ by positivity
  have hIoi_int : IntegrableOn (fun x : ℝ ↦ 1 / Real.cosh x ^ 4) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_inv_cosh_cube_antideriv x) hpos
      tendsto_inv_cosh_cube_antideriv
  have hIoi_val : ∫ x in Set.Ioi (0 : ℝ), 1 / Real.cosh x ^ 4 = 2 / 3 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hasDerivAt_inv_cosh_cube_antideriv x)
      hpos tendsto_inv_cosh_cube_antideriv]
    simp
  have heven : ∀ x : ℝ, (1 : ℝ) / Real.cosh (-x) ^ 4 = 1 / Real.cosh x ^ 4 := by
    intro x
    rw [Real.cosh_neg]
  have hInt : Integrable (fun x : ℝ ↦ 1 / Real.cosh x ^ 4) :=
    integrable_even_of_integrableOn_Ioi heven hIoi_int
  rw [integral_even_eq_two_mul_Ioi heven hInt, hIoi_val]
  norm_num

/-- Total rest mass (static energy) of the BPS kink equals `4 / 3`. -/
theorem bpsKink_mass_eq :
    ∫ x : ℝ, ((1 / 2 : ℝ) * deriv bpsKink x ^ 2 + phi4Potential (bpsKink x)) = 4 / 3 := by
  have hcongr : (fun x : ℝ ↦ (1 / 2 : ℝ) * deriv bpsKink x ^ 2 + phi4Potential (bpsKink x)) =
      fun x : ℝ ↦ 1 / Real.cosh x ^ 4 := by
    ext x
    rw [deriv_bpsKink, bpsKink_def, phi4Potential_def, one_sub_tanh_sq]
    ring
  rw [hcongr, integral_inv_cosh_sq_sq]

private lemma integral_Ioi_pow_two_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * x)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-c * x) = 2 / c ^ 3 := by
  let g : ℝ → ℝ := fun x ↦ -((x ^ 2 / c + 2 * x / c ^ 2 + 2 / c ^ 3) * Real.exp (-c * x))
  have hderiv : ∀ x : ℝ, HasDerivAt g (x ^ 2 * Real.exp (-c * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 / c) (2 * x / c) x := by
      simpa using (hasDerivAt_pow 2 x).div_const c
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y / c ^ 2) (2 / c ^ 2) x := by
      simpa using ((hasDerivAt_id x).const_mul 2).div_const (c ^ 2)
    have hpoly : HasDerivAt (fun y : ℝ ↦ y ^ 2 / c + 2 * y / c ^ 2 + 2 / c ^ 3)
        (2 * x / c + 2 / c ^ 2) x :=
      (h1.add h2).add_const (2 / c ^ 3)
    have hlin : HasDerivAt (fun y : ℝ ↦ -c * y) (-c) x := by
      simpa using (hasDerivAt_id x).const_mul (-c)
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y)) (Real.exp (-c * x) * (-c)) x :=
      (Real.hasDerivAt_exp (-c * x)).comp x hlin
    refine (hpoly.mul hexp).neg.congr_deriv ?_
    have hc0 : c ≠ 0 := hc.ne'
    field_simp
    ring
  have htend : Tendsto g atTop (𝓝 0) := by
    have ht0 : Tendsto (fun x : ℝ ↦ Real.exp (-c * x)) atTop (𝓝 0) := by
      have hcomp : Tendsto (fun x : ℝ ↦ Real.exp (-(c * x))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hc)
      simpa [neg_mul] using hcomp
    have ht1 : Tendsto (fun x : ℝ ↦ x * Real.exp (-c * x)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ (1 / c) * ((c * x) ^ 1 * Real.exp (-(c * x))))
          atTop (𝓝 ((1 / c) * 0)) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop hc)).const_mul (1 / c)
      rw [mul_zero] at hsub
      refine hsub.congr (fun x ↦ ?_)
      have hc0 : c ≠ 0 := hc.ne'
      field_simp
    have ht2 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-c * x)) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ (1 / c ^ 2) * ((c * x) ^ 2 * Real.exp (-(c * x))))
          atTop (𝓝 ((1 / c ^ 2) * 0)) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (tendsto_id.const_mul_atTop hc)).const_mul (1 / c ^ 2)
      rw [mul_zero] at hsub
      refine hsub.congr (fun x ↦ ?_)
      have hc0 : c ≠ 0 := hc.ne'
      field_simp
    have hsum : Tendsto (fun x : ℝ ↦ -((1 / c) * (x ^ 2 * Real.exp (-c * x)) +
        (2 / c ^ 2) * (x * Real.exp (-c * x)) + (2 / c ^ 3) * Real.exp (-c * x)))
        atTop (𝓝 (-((1 / c) * 0 + (2 / c ^ 2) * 0 + (2 / c ^ 3) * 0))) :=
      (((ht2.const_mul (1 / c)).add (ht1.const_mul (2 / c ^ 2))).add
        (ht0.const_mul (2 / c ^ 3))).neg
    simp only [mul_zero, add_zero, neg_zero] at hsum
    refine hsum.congr (fun x ↦ ?_)
    dsimp [g]
    ring
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ x ^ 2 * Real.exp (-c * x) := fun x _ ↦ by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hderiv x) hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun x _ ↦ hderiv x) hpos htend]
  simp [g]

private lemma hasSum_inv_cosh_sq {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * 4 * ((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) * x))
      (1 / Real.cosh x ^ 2) := by
  set r : ℝ := -Real.exp (-2 * x)
  have hr_norm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hgeom : HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
  have hshift : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * r ^ (n + 1)) (r / (1 - r) ^ 2) := by
    have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ ↦ (n : ℝ) * r ^ n) 1).mpr hgeom
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hmul : HasSum (fun n : ℕ ↦ -4 * (((n : ℝ) + 1) * r ^ (n + 1)))
      (-4 * (r / (1 - r) ^ 2)) :=
    hshift.mul_left (-4 : ℝ)
  have hterm : (fun n : ℕ ↦ -4 * (((n : ℝ) + 1) * r ^ (n + 1))) =
      fun n : ℕ ↦ (-1 : ℝ) ^ n * 4 * ((n : ℝ) + 1) * Real.exp (-2 * ((n : ℝ) + 1) * x) := by
    ext n
    have hexp_pow : Real.exp (-2 * x) ^ (n + 1) = Real.exp (-2 * ((n : ℝ) + 1) * x) := by
      have hmul_exp : Real.exp (-2 * x) ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * (-2 * x)) :=
        (Real.exp_nat_mul (-2 * x) (n + 1)).symm
      rw [hmul_exp]
      congr 1
      push_cast
      ring
    dsimp only [r]
    rw [neg_pow, pow_succ, hexp_pow]
    ring
  have hval : -4 * (r / (1 - r) ^ 2) = 1 / Real.cosh x ^ 2 := by
    simp only [r, sub_neg_eq_add]
    rw [Real.cosh_eq]
    have hexp_pos : 0 < Real.exp (-2 * x) := Real.exp_pos _
    have hpos : 0 < 1 + Real.exp (-2 * x) := by positivity
    have hcosh : (Real.exp x + Real.exp (-x)) / 2 ≠ 0 := by positivity
    have h1 : Real.exp x * Real.exp (-x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h2 : Real.exp (-2 * x) = Real.exp (-x) ^ 2 := by
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [h2]
    field_simp
    have hsq : (Real.exp x + Real.exp (-x)) * Real.exp (-x) = 1 + Real.exp (-x) ^ 2 := by
      calc
        (Real.exp x + Real.exp (-x)) * Real.exp (-x) =
            Real.exp x * Real.exp (-x) + Real.exp (-x) ^ 2 := by ring
        _ = 1 + Real.exp (-x) ^ 2 := by rw [h1]
    calc
      4 * Real.exp (-x) ^ 2 * (Real.exp x + Real.exp (-x)) ^ 2 =
          4 * ((Real.exp x + Real.exp (-x)) * Real.exp (-x)) ^ 2 := by ring
      _ = 4 * (1 + Real.exp (-x) ^ 2) ^ 2 := by rw [hsq]
      _ = (1 + Real.exp (-x) ^ 2) ^ 2 * 2 ^ 2 := by ring
  rw [hterm, hval] at hmul
  exact hmul

private lemma hasSum_zeta_two_shifted :
    HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
  have hz : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hs : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)
      (Real.pi ^ 2 / 6 - ∑ i ∈ Finset.range 1, (1 : ℝ) / (i : ℝ) ^ 2) :=
    (hasSum_nat_add_iff' 1).mpr hz
  simpa [Nat.cast_add, Nat.cast_one] using hs

private lemma hasSum_alternating_inv_sq :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 12) := by
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two_shifted
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 2
  let f : ℕ → ℝ := fun n ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2
  have hg_sum : Summable g := hzeta.summable
  have he_sum : Summable (fun k : ℕ ↦ g (2 * k)) :=
    hg_sum.comp_injective (mul_right_injective₀ two_ne_zero)
  have ho_sum : Summable (fun k : ℕ ↦ g (2 * k + 1)) :=
    hg_sum.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have heo : ∑' k : ℕ, g (2 * k) + ∑' k : ℕ, g (2 * k + 1) = Real.pi ^ 2 / 6 :=
    (he_sum.hasSum.even_add_odd ho_sum.hasSum).unique hzeta
  have ho_eq : (fun k : ℕ ↦ g (2 * k + 1)) = fun k : ℕ ↦ (1 / 4 : ℝ) * g k := by
    ext k
    simp only [g]
    push_cast
    field_simp
    ring
  have ho_val' : HasSum (fun k : ℕ ↦ g (2 * k + 1)) (Real.pi ^ 2 / 24) := by
    rw [ho_eq]
    have hmul : HasSum (fun k : ℕ ↦ (1 / 4 : ℝ) * g k) ((1 / 4 : ℝ) * (Real.pi ^ 2 / 6)) :=
      hzeta.mul_left (1 / 4 : ℝ)
    convert hmul using 1
    ring
  have he_val : HasSum (fun k : ℕ ↦ g (2 * k)) (Real.pi ^ 2 / 8) := by
    have he_eq : ∑' k : ℕ, g (2 * k) = Real.pi ^ 2 / 8 := by
      have ho_tsum : ∑' k : ℕ, g (2 * k + 1) = Real.pi ^ 2 / 24 := ho_val'.tsum_eq
      linarith
    rw [← he_eq]
    exact he_sum.hasSum
  have hf_even : HasSum (fun k : ℕ ↦ f (2 * k)) (Real.pi ^ 2 / 8) := by
    have hfe : (fun k : ℕ ↦ f (2 * k)) = fun k : ℕ ↦ g (2 * k) := by
      ext k
      simp [f, g]
    rwa [hfe]
  have hf_odd : HasSum (fun k : ℕ ↦ f (2 * k + 1)) (-(Real.pi ^ 2 / 24)) := by
    have hfo : (fun k : ℕ ↦ f (2 * k + 1)) = fun k : ℕ ↦ -g (2 * k + 1) := by
      ext k
      simp only [f, g, pow_succ, pow_mul]
      ring
    rw [hfo]
    exact ho_val'.neg
  have hres := hf_even.even_add_odd hf_odd
  convert hres using 1
  ring

/-- Second moment `∫ x : ℝ, x ^ 2 * (1 / Real.cosh x ^ 2)` equals `Real.pi ^ 2 / 6`. -/
theorem integral_mul_sq_inv_cosh_sq :
    ∫ x : ℝ, x ^ 2 * (1 / Real.cosh x ^ 2) = Real.pi ^ 2 / 6 := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ := fun n x ↦
    (-1 : ℝ) ^ n * 4 * ((n : ℝ) + 1) * (x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x))
  have hF_base : ∀ n : ℕ,
      Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x)) μ ∧
        ∫ x : ℝ, x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x) ∂μ =
          1 / (4 * ((n : ℝ) + 1) ^ 3) := by
    intro n
    have hc : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
    obtain ⟨h1, h2⟩ := integral_Ioi_pow_two_mul_exp_neg hc
    have h1' : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x)) μ := by
      change IntegrableOn (fun x : ℝ ↦ x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x))
        (Set.Ioi 0) volume
      refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
      dsimp only
      ring_nf
    refine ⟨h1', ?_⟩
    have h2' : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x) =
        2 / (2 * ((n : ℝ) + 1)) ^ 3 := by
      rw [← h2]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      ring_nf
    change ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x) =
      1 / (4 * ((n : ℝ) + 1) ^ 3)
    rw [h2']
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hF_int : ∀ n : ℕ, Integrable (F n) μ :=
    fun n ↦ (hF_base n).1.const_mul ((-1 : ℝ) ^ n * 4 * ((n : ℝ) + 1))
  have hF_norm : ∀ n : ℕ, ∫ x : ℝ, ‖F n x‖ ∂μ = 1 / ((n : ℝ) + 1) ^ 2 := by
    intro n
    have hcongr : Set.EqOn (fun x : ℝ ↦ ‖F n x‖)
        (fun x : ℝ ↦ (4 * ((n : ℝ) + 1)) * (x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x)))
        (Set.Ioi 0) := by
      intro x hx
      have hx0 : 0 < x := hx
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_pos zero_lt_four, abs_of_pos (by positivity : 0 < (n : ℝ) + 1),
        abs_of_nonneg (by positivity : 0 ≤ x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x))]
    change (∫ x in Set.Ioi (0 : ℝ), ‖F n x‖) = 1 / ((n : ℝ) + 1) ^ 2
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    change (∫ x : ℝ, (4 * ((n : ℝ) + 1)) * (x ^ 2 * Real.exp (-2 * ((n : ℝ) + 1) * x)) ∂μ) =
      1 / ((n : ℝ) + 1) ^ 2
    rw [integral_const_mul, (hF_base n).2]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  have hF_sum : Summable (fun n : ℕ ↦ ∫ x : ℝ, ‖F n x‖ ∂μ) := by
    simp_rw [hF_norm]
    exact hasSum_zeta_two_shifted.summable
  have hsum_int : HasSum (fun n : ℕ ↦ ∫ x : ℝ, F n x ∂μ) (∫ x : ℝ, ∑' n : ℕ, F n x ∂μ) :=
    hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have h_term_int : (fun n : ℕ ↦ ∫ x : ℝ, F n x ∂μ) =
      fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ 2 := by
    ext n
    simp only [F, integral_const_mul, (hF_base n).2]
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  rw [h_term_int] at hsum_int
  have hIoi_eq : ∫ x : ℝ, ∑' n : ℕ, F n x ∂μ = Real.pi ^ 2 / 12 :=
    hsum_int.unique hasSum_alternating_inv_sq
  have hIoi_val : ∫ x in Set.Ioi (0 : ℝ), x ^ 2 * (1 / Real.cosh x ^ 2) = Real.pi ^ 2 / 12 := by
    have hcongr : Set.EqOn (fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x ^ 2))
        (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Set.Ioi 0) := by
      intro x hx
      have hxs : HasSum (fun n : ℕ ↦ F n x) (x ^ 2 * (1 / Real.cosh x ^ 2)) := by
        have hmul := (hasSum_inv_cosh_sq hx).mul_left (x ^ 2)
        convert hmul using 1
        ext n
        simp only [F]
        ring
      exact hxs.tsum_eq.symm
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    exact hIoi_eq
  have hIoi_int : IntegrableOn (fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x ^ 2)) (Set.Ioi 0) := by
    refine ((integral_Ioi_pow_two_mul_exp_neg zero_lt_two).1.const_mul 4).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq := inv_cosh_sq_le_four_mul_exp_neg x
    calc
      x ^ 2 * (1 / Real.cosh x ^ 2) ≤ x ^ 2 * (4 * Real.exp (-2 * x)) := by gcongr
      _ = 4 * (x ^ 2 * Real.exp (-(2 : ℝ) * x)) := by ring
  have heven : ∀ x : ℝ, (-x) ^ 2 * (1 / Real.cosh (-x) ^ 2) = x ^ 2 * (1 / Real.cosh x ^ 2) := by
    intro x
    rw [neg_sq, Real.cosh_neg]
  have hInt : Integrable (fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x ^ 2)) :=
    integrable_even_of_integrableOn_Ioi heven hIoi_int
  rw [integral_even_eq_two_mul_Ioi heven hInt, hIoi_val]
  ring

private lemma integrable_mul_sq_inv_cosh_sq :
    Integrable (fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x ^ 2)) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x ^ 2)) (Set.Ioi 0) := by
    refine ((integral_Ioi_pow_two_mul_exp_neg zero_lt_two).1.const_mul 4).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq := inv_cosh_sq_le_four_mul_exp_neg x
    calc
      x ^ 2 * (1 / Real.cosh x ^ 2) ≤ x ^ 2 * (4 * Real.exp (-2 * x)) := by gcongr
      _ = 4 * (x ^ 2 * Real.exp (-(2 : ℝ) * x)) := by ring
  exact integrable_even_of_integrableOn_Ioi (fun x ↦ by rw [neg_sq, Real.cosh_neg]) hIoi

private lemma integrable_mul_sq_inv_cosh_sq_sq :
    Integrable (fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x ^ 4)) := by
  refine integrable_mul_sq_inv_cosh_sq.mono' (by fun_prop) (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 ≤ Real.cosh x := Real.one_le_cosh x
  have h4 : Real.cosh x ^ 2 ≤ Real.cosh x ^ 4 := by
    calc
      Real.cosh x ^ 2 = Real.cosh x ^ 2 * 1 := by ring
      _ ≤ Real.cosh x ^ 2 * Real.cosh x ^ 2 := by gcongr; exact one_le_pow₀ h1
      _ = Real.cosh x ^ 4 := by ring
  gcongr

private lemma integrable_inv_cosh_sq_sq :
    Integrable (fun x : ℝ ↦ 1 / Real.cosh x ^ 4) := by
  have hpos : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ (1 : ℝ) / Real.cosh x ^ 4 := fun x _ ↦ by positivity
  exact integrable_even_of_integrableOn_Ioi (fun x ↦ by rw [Real.cosh_neg])
    (integrableOn_Ioi_deriv_of_nonneg' (fun x _ ↦ hasDerivAt_inv_cosh_cube_antideriv x)
      hpos tendsto_inv_cosh_cube_antideriv)

private lemma integrable_mul_inv_cosh_sq_sq :
    Integrable (fun x : ℝ ↦ x * (1 / Real.cosh x ^ 4)) := by
  refine (integrable_inv_cosh_sq_sq.add integrable_mul_sq_inv_cosh_sq_sq).mono' (by fun_prop)
    (Eventually.of_forall fun x ↦ ?_)
  have hnonneg : (0 : ℝ) ≤ 1 / Real.cosh x ^ 4 := by positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnonneg]
  have habs : |x| ≤ 1 + x ^ 2 := by
    nlinarith [sq_abs x, sq_nonneg (|x| - 1)]
  calc
    |x| * (1 / Real.cosh x ^ 4) ≤ (1 + x ^ 2) * (1 / Real.cosh x ^ 4) := by gcongr
    _ = 1 / Real.cosh x ^ 4 + x ^ 2 * (1 / Real.cosh x ^ 4) := by ring

private lemma integral_mul_inv_cosh_sq_sq :
    ∫ x : ℝ, x * (1 / Real.cosh x ^ 4) = 0 :=
  integral_odd_eq_zero (fun x ↦ by rw [Real.cosh_neg]; ring)

/-- Second moment `∫ x : ℝ, x ^ 2 * (1 / Real.cosh x ^ 4)` equals `(Real.pi ^ 2 - 6) / 9`. -/
theorem integral_mul_sq_inv_cosh_sq_sq :
    ∫ x : ℝ, x ^ 2 * (1 / Real.cosh x ^ 4) = (Real.pi ^ 2 - 6) / 9 := by
  let G : ℝ → ℝ := fun x ↦
    x ^ 2 * Real.sinh x / Real.cosh x ^ 3 + x / Real.cosh x ^ 2 - Real.tanh x
  have hderiv : ∀ x : ℝ,
      HasDerivAt G (3 * (x ^ 2 * (1 / Real.cosh x ^ 4)) - 2 * (x ^ 2 * (1 / Real.cosh x ^ 2)))
        x := by
    intro x
    have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
    have hnum1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.sinh y)
        (2 * x * Real.sinh x + x ^ 2 * Real.cosh x) x := by
      refine ((hasDerivAt_pow 2 x).mul (Real.hasDerivAt_sinh x)).congr_deriv ?_
      ring
    have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.sinh y / Real.cosh y ^ 3)
        (((2 * x * Real.sinh x + x ^ 2 * Real.cosh x) * Real.cosh x ^ 3 -
          (x ^ 2 * Real.sinh x) * (3 * Real.cosh x ^ 2 * Real.sinh x)) /
          (Real.cosh x ^ 3) ^ 2) x :=
      hnum1.div ((Real.hasDerivAt_cosh x).pow 3) (pow_ne_zero 3 hcosh)
    have hd2 : HasDerivAt (fun y : ℝ ↦ y / Real.cosh y ^ 2)
        ((1 * Real.cosh x ^ 2 - x * (2 * Real.cosh x ^ 1 * Real.sinh x)) /
          (Real.cosh x ^ 2) ^ 2) x :=
      (hasDerivAt_id x).div ((Real.hasDerivAt_cosh x).pow 2) (pow_ne_zero 2 hcosh)
    refine ((hd1.add hd2).sub (hasDerivAt_bpsKink x)).congr_deriv ?_
    have hid : Real.sinh x ^ 2 = Real.cosh x ^ 2 - 1 := by
      linear_combination -(Real.cosh_sq_sub_sinh_sq x)
    field_simp
    rw [hid]
    ring
  have hIntG' : Integrable (fun x : ℝ ↦
      3 * (x ^ 2 * (1 / Real.cosh x ^ 4)) - 2 * (x ^ 2 * (1 / Real.cosh x ^ 2))) :=
    (integrable_mul_sq_inv_cosh_sq_sq.const_mul 3).sub (integrable_mul_sq_inv_cosh_sq.const_mul 2)
  have h_lim_aux : Tendsto (fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x) ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ 4 * (x ^ 2 * Real.exp (-2 * x))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ (1 / 4 : ℝ) * ((2 * x) ^ 2 * Real.exp (-(2 * x))))
          atTop (𝓝 ((1 / 4 : ℝ) * 0)) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
          (tendsto_id.const_mul_atTop zero_lt_two)).const_mul (1 / 4 : ℝ)
      rw [mul_zero] at hsub
      simpa [mul_assoc] using (hsub.const_mul 4).congr (fun x ↦ by ring_nf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun x ↦ by positivity) (fun x ↦ ?_)
    have hsq := inv_cosh_sq_le_four_mul_exp_neg x
    calc
      x ^ 2 * (1 / Real.cosh x) ^ 2 = x ^ 2 * (1 / Real.cosh x ^ 2) := by ring
      _ ≤ x ^ 2 * (4 * Real.exp (-2 * x)) := by gcongr
      _ = 4 * (x ^ 2 * Real.exp (-2 * x)) := by ring
  have h_lim_lin : Tendsto (fun x : ℝ ↦ x / Real.cosh x ^ 2) atTop (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ 4 * (x * Real.exp (-2 * x))) atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ (1 / 2 : ℝ) * ((2 * x) ^ 1 * Real.exp (-(2 * x))))
          atTop (𝓝 ((1 / 2 : ℝ) * 0)) :=
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (tendsto_id.const_mul_atTop zero_lt_two)).const_mul (1 / 2 : ℝ)
      rw [mul_zero] at hsub
      simpa [mul_assoc] using (hsub.const_mul 4).congr (fun x ↦ by ring_nf)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      have hx0 : 0 ≤ x := hx
      positivity
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _
      have hsq := inv_cosh_sq_le_four_mul_exp_neg x
      calc
        x / Real.cosh x ^ 2 = x * (1 / Real.cosh x ^ 2) := by ring
        _ ≤ x * (4 * Real.exp (-2 * x)) := by gcongr
        _ = 4 * (x * Real.exp (-2 * x)) := by ring
  have htop : Tendsto G atTop (𝓝 (-1)) := by
    have hterm1 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.sinh x / Real.cosh x ^ 3) atTop (𝓝 0) := by
      have hprod : Tendsto (fun x : ℝ ↦ Real.tanh x * (x ^ 2 * (1 / Real.cosh x) ^ 2))
          atTop (𝓝 (1 * 0)) :=
        tendsto_tanh_atTop.mul h_lim_aux
      rw [mul_zero] at hprod
      refine hprod.congr (fun x ↦ ?_)
      rw [Real.tanh_eq_sinh_div_cosh]
      ring
    simpa using (hterm1.add h_lim_lin).sub tendsto_tanh_atTop
  have hbot : Tendsto G atBot (𝓝 1) := by
    have hodd : G = fun x : ℝ ↦ -G (-x) := by
      ext x
      simp only [G, neg_sq, Real.sinh_neg, Real.cosh_neg, Real.tanh_neg]
      ring
    rw [hodd]
    simpa using (htop.comp tendsto_neg_atBot_atTop).neg
  have hftc : ∫ x : ℝ, (3 * (x ^ 2 * (1 / Real.cosh x ^ 4)) -
      2 * (x ^ 2 * (1 / Real.cosh x ^ 2))) = -1 - 1 :=
    integral_of_hasDerivAt_of_tendsto hderiv hIntG' hbot htop
  have h_sub : ∫ x : ℝ, (3 * (x ^ 2 * (1 / Real.cosh x ^ 4)) -
      2 * (x ^ 2 * (1 / Real.cosh x ^ 2))) =
      (∫ x : ℝ, 3 * (x ^ 2 * (1 / Real.cosh x ^ 4))) -
        ∫ x : ℝ, 2 * (x ^ 2 * (1 / Real.cosh x ^ 2)) :=
    integral_sub (integrable_mul_sq_inv_cosh_sq_sq.const_mul 3)
      (integrable_mul_sq_inv_cosh_sq.const_mul 2)
  rw [h_sub, integral_const_mul, integral_const_mul, integral_mul_sq_inv_cosh_sq] at hftc
  linarith

/-- Second moment of the static BPS kink's gradient energy density equals
`(Real.pi ^ 2 - 6) / 9`. -/
theorem bpsKink_secondMoment_eq :
    ∫ x : ℝ, x ^ 2 * deriv bpsKink x ^ 2 = (Real.pi ^ 2 - 6) / 9 := by
  have hcongr : (fun x : ℝ ↦ x ^ 2 * deriv bpsKink x ^ 2) =
      fun x : ℝ ↦ x ^ 2 * (1 / Real.cosh x ^ 4) := by
    ext x
    rw [deriv_bpsKink]
    ring
  rw [hcongr, integral_mul_sq_inv_cosh_sq_sq]

/-! ### 4. Relativistic BPS kink collective coordinate ansatz -/

/-- Two-modulus relativistic BPS kink collective coordinate ansatz
`Real.tanh (b t * (x - a t))`. -/
noncomputable def bpsKinkAnsatz (a b : ℝ → ℝ) (t x : ℝ) : ℝ :=
  Real.tanh (b t * (x - a t))

/-- Definitional unfolding lemma for `bpsKinkAnsatz`. -/
theorem bpsKinkAnsatz_def (a b : ℝ → ℝ) (t x : ℝ) :
    bpsKinkAnsatz a b t x = Real.tanh (b t * (x - a t)) :=
  rfl

/-- Effective collective-coordinate Lagrangian for a relativistic BPS kink with mass `M`,
second moment `Q`, position `a`, inverse width `b`, and time derivatives `da`, `db`. -/
noncomputable def bpsKinkCCMLagrangian (M Q _a b da db : ℝ) : ℝ :=
  (1 / 2 : ℝ) * M * b * da ^ 2 + Q / (2 * b ^ 3) * db ^ 2 - (1 / 2 : ℝ) * M * (b + 1 / b)

/-- Definitional unfolding lemma for `bpsKinkCCMLagrangian`. -/
theorem bpsKinkCCMLagrangian_def (M Q a b da db : ℝ) :
    bpsKinkCCMLagrangian M Q a b da db =
      (1 / 2 : ℝ) * M * b * da ^ 2 + Q / (2 * b ^ 3) * db ^ 2 -
        (1 / 2 : ℝ) * M * (b + 1 / b) :=
  rfl

/-- Time derivative of `bpsKinkAnsatz a b t x` at fixed `x`. -/
theorem hasDerivAt_bpsKinkAnsatz_time {a b : ℝ → ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (x : ℝ) :
    HasDerivAt (fun s ↦ bpsKinkAnsatz a b s x)
      ((db * (x - a t) - b t * da) / Real.cosh (b t * (x - a t)) ^ 2) t := by
  have hsub : HasDerivAt (fun s ↦ x - a s) (-da) t := by
    convert (hasDerivAt_const t x).sub ha using 1
    ring
  have harg : HasDerivAt (fun s ↦ b s * (x - a s)) (db * (x - a t) - b t * da) t := by
    refine (hb.mul hsub).congr_deriv ?_
    ring
  have hcomp : HasDerivAt (fun s ↦ bpsKink (b s * (x - a s)))
      ((1 / Real.cosh (b t * (x - a t)) ^ 2) * (db * (x - a t) - b t * da)) t :=
    (hasDerivAt_bpsKink (b t * (x - a t))).comp t harg
  refine hcomp.congr_deriv ?_
  ring

/-- Spatial derivative of `bpsKinkAnsatz a b t x` at fixed `t`. -/
theorem hasDerivAt_bpsKinkAnsatz_space (a b : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (bpsKinkAnsatz a b t)
      (b t / Real.cosh (b t * (x - a t)) ^ 2) x := by
  have harg : HasDerivAt (fun y ↦ b t * (y - a t)) (b t) x := by
    simpa using ((hasDerivAt_id x).sub_const (a t)).const_mul (b t)
  have hcomp : HasDerivAt (fun y ↦ bpsKink (b t * (y - a t)))
      ((1 / Real.cosh (b t * (x - a t)) ^ 2) * b t) x :=
    (hasDerivAt_bpsKink (b t * (x - a t))).comp x harg
  refine hcomp.congr_deriv ?_
  ring

private lemma integral_comp_linear {g : ℝ → ℝ} {b a : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, g (b * (x - a)) = b⁻¹ * ∫ u : ℝ, g u := by
  have hshift : ∫ x : ℝ, g (b * (x - a)) = ∫ y : ℝ, g (b * y) := by
    simpa only [sub_eq_add_neg] using
      (integral_add_right_eq_self (fun y : ℝ ↦ g (b * y)) (-a))
  rw [hshift, Measure.integral_comp_mul_left g b, smul_eq_mul, abs_inv, abs_of_pos hb]

/-- Exact spatial integration of the 1+1D scalar field Lagrangian density on the relativistic
BPS kink collective-coordinate ansatz `bpsKinkAnsatz` yields `bpsKinkCCMLagrangian`. -/
theorem integral_bpsKinkAnsatz_lagrangian {a b : ℝ → ℝ} {t da db : ℝ}
    (hb : 0 < b t) (ha : HasDerivAt a da t) (hb' : HasDerivAt b db t) :
    ∫ x : ℝ, scalarLagrangianDensity phi4Potential (bpsKinkAnsatz a b t x)
      (deriv (fun s ↦ bpsKinkAnsatz a b s x) t) (deriv (bpsKinkAnsatz a b t) x) =
      bpsKinkCCMLagrangian (4 / 3) ((Real.pi ^ 2 - 6) / 9) (a t) (b t) da db := by
  let f0 : ℝ → ℝ := fun u ↦ 1 / Real.cosh u ^ 4
  let f1 : ℝ → ℝ := fun u ↦ u * (1 / Real.cosh u ^ 4)
  let f2 : ℝ → ℝ := fun u ↦ u ^ 2 * (1 / Real.cosh u ^ 4)
  let c2 : ℝ := (1 / 2 : ℝ) * (db / b t) ^ 2
  let c1 : ℝ := -(da * db)
  let c0 : ℝ := (1 / 2 : ℝ) * (b t ^ 2 * da ^ 2 - b t ^ 2 - 1)
  have hpoint : ∀ x : ℝ,
      scalarLagrangianDensity phi4Potential (bpsKinkAnsatz a b t x)
        (deriv (fun s ↦ bpsKinkAnsatz a b s x) t) (deriv (bpsKinkAnsatz a b t) x) =
        c2 * f2 (b t * (x - a t)) + c1 * f1 (b t * (x - a t)) +
          c0 * f0 (b t * (x - a t)) := by
    intro x
    rw [(hasDerivAt_bpsKinkAnsatz_time ha hb' x).deriv,
      (hasDerivAt_bpsKinkAnsatz_space a b t x).deriv,
      scalarLagrangianDensity_def, bpsKinkAnsatz_def, phi4Potential_def, one_sub_tanh_sq]
    set u : ℝ := b t * (x - a t)
    have hb0 : b t ≠ 0 := hb.ne'
    have hx : x - a t = u / b t := by
      dsimp [u]
      field_simp
    rw [hx]
    simp only [c2, c1, c0, f2, f1, f0]
    field_simp
    ring
  have hcomp_int : ∀ {g : ℝ → ℝ}, Integrable g → Integrable (fun x : ℝ ↦ g (b t * (x - a t))) := by
    intro g hg
    simpa only [sub_eq_add_neg] using (hg.comp_mul_left' hb.ne').comp_add_right (-a t)
  have hi2 : Integrable (fun x : ℝ ↦ c2 * f2 (b t * (x - a t))) :=
    (hcomp_int integrable_mul_sq_inv_cosh_sq_sq).const_mul c2
  have hi1 : Integrable (fun x : ℝ ↦ c1 * f1 (b t * (x - a t))) :=
    (hcomp_int integrable_mul_inv_cosh_sq_sq).const_mul c1
  have hi0 : Integrable (fun x : ℝ ↦ c0 * f0 (b t * (x - a t))) :=
    (hcomp_int integrable_inv_cosh_sq_sq).const_mul c0
  have hadd1 : ∫ x : ℝ, (c2 * f2 (b t * (x - a t)) + c1 * f1 (b t * (x - a t)) +
      c0 * f0 (b t * (x - a t))) =
      (∫ x : ℝ, (c2 * f2 (b t * (x - a t)) + c1 * f1 (b t * (x - a t)))) +
        ∫ x : ℝ, c0 * f0 (b t * (x - a t)) :=
    integral_add (hi2.add hi1) hi0
  have hadd2 : ∫ x : ℝ, (c2 * f2 (b t * (x - a t)) + c1 * f1 (b t * (x - a t))) =
      (∫ x : ℝ, c2 * f2 (b t * (x - a t))) + ∫ x : ℝ, c1 * f1 (b t * (x - a t)) :=
    integral_add hi2 hi1
  simp_rw [hpoint]
  rw [hadd1, hadd2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_comp_linear hb, integral_comp_linear hb, integral_comp_linear hb,
    integral_mul_sq_inv_cosh_sq_sq, integral_mul_inv_cosh_sq_sq, integral_inv_cosh_sq_sq,
    bpsKinkCCMLagrangian_def]
  have hb0 : b t ≠ 0 := hb.ne'
  dsimp only [c2, c1, c0]
  field_simp
  ring

/-! ### 5. Gaussian oscillon collective coordinate ansatz -/

/-- Two-modulus Gaussian oscillon collective coordinate ansatz
`-1 + A t * Real.exp (-(x ^ 2) / R t ^ 2)`. -/
noncomputable def gaussianOscillonAnsatz (A R : ℝ → ℝ) (t x : ℝ) : ℝ :=
  -1 + A t * Real.exp (-(x ^ 2) / R t ^ 2)

/-- Definitional unfolding lemma for `gaussianOscillonAnsatz`. -/
theorem gaussianOscillonAnsatz_def (A R : ℝ → ℝ) (t x : ℝ) :
    gaussianOscillonAnsatz A R t x = -1 + A t * Real.exp (-(x ^ 2) / R t ^ 2) :=
  rfl

/-- Reduced effective collective-coordinate Lagrangian for the Gaussian oscillon ansatz. -/
noncomputable def gaussianOscillonReducedLag (A R dA dR : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R * dA ^ 2 + (1 / 2 : ℝ) * A * dA * dR + (3 * dR ^ 2 * A ^ 2) / (8 * R) -
    A ^ 2 / (2 * R) - 2 * A ^ 2 * R + 2 * Real.sqrt (2 / 3) * A ^ 3 * R -
    A ^ 4 * R / (2 * Real.sqrt 2)

/-- Definitional unfolding lemma for `gaussianOscillonReducedLag`. -/
theorem gaussianOscillonReducedLag_def (A R dA dR : ℝ) :
    gaussianOscillonReducedLag A R dA dR =
      (1 / 2 : ℝ) * R * dA ^ 2 + (1 / 2 : ℝ) * A * dA * dR + (3 * dR ^ 2 * A ^ 2) / (8 * R) -
        A ^ 2 / (2 * R) - 2 * A ^ 2 * R + 2 * Real.sqrt (2 / 3) * A ^ 3 * R -
        A ^ 4 * R / (2 * Real.sqrt 2) :=
  rfl

/-- Time derivative of `gaussianOscillonAnsatz A R t x` at fixed `x`. -/
theorem hasDerivAt_gaussianOscillonAnsatz_time {A R : ℝ → ℝ} {t dA dR : ℝ}
    (hR_pos : 0 < R t) (hA : HasDerivAt A dA t) (hR : HasDerivAt R dR t) (x : ℝ) :
    HasDerivAt (fun s ↦ gaussianOscillonAnsatz A R s x)
      ((dA + 2 * A t * dR * x ^ 2 / R t ^ 3) * Real.exp (-(x ^ 2) / R t ^ 2)) t := by
  have hR0 : R t ≠ 0 := hR_pos.ne'
  have hR2 : HasDerivAt (fun s ↦ R s ^ 2) (2 * R t ^ 1 * dR) t := hR.pow 2
  have hquot : HasDerivAt (fun s ↦ -(x ^ 2) / R s ^ 2)
      ((0 * R t ^ 2 - (-(x ^ 2)) * (2 * R t ^ 1 * dR)) / (R t ^ 2) ^ 2) t :=
    (hasDerivAt_const t (-(x ^ 2))).div hR2 (pow_ne_zero 2 hR0)
  have hexp : HasDerivAt (fun s ↦ Real.exp (-(x ^ 2) / R s ^ 2))
      (Real.exp (-(x ^ 2) / R t ^ 2) *
        ((0 * R t ^ 2 - (-(x ^ 2)) * (2 * R t ^ 1 * dR)) / (R t ^ 2) ^ 2)) t :=
    (Real.hasDerivAt_exp _).comp t hquot
  have hmul : HasDerivAt (fun s ↦ A s * Real.exp (-(x ^ 2) / R s ^ 2))
      (dA * Real.exp (-(x ^ 2) / R t ^ 2) +
        A t * (Real.exp (-(x ^ 2) / R t ^ 2) *
          ((0 * R t ^ 2 - (-(x ^ 2)) * (2 * R t ^ 1 * dR)) / (R t ^ 2) ^ 2))) t :=
    hA.mul hexp
  refine (hmul.const_add (-1 : ℝ)).congr_deriv ?_
  field_simp
  ring

/-- Spatial derivative of `gaussianOscillonAnsatz A R t x` at fixed `t`. -/
theorem hasDerivAt_gaussianOscillonAnsatz_space (A R : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (gaussianOscillonAnsatz A R t)
      (-(2 * A t * x / R t ^ 2) * Real.exp (-(x ^ 2) / R t ^ 2)) x := by
  have hneg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := by
    convert (hasDerivAt_pow 2 x).neg using 1
    ring
  have harg : HasDerivAt (fun y : ℝ ↦ -(y ^ 2) / R t ^ 2) (-(2 * x) / R t ^ 2) x :=
    hneg.div_const (R t ^ 2)
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2) / R t ^ 2))
      (Real.exp (-(x ^ 2) / R t ^ 2) * (-(2 * x) / R t ^ 2)) x :=
    (Real.hasDerivAt_exp _).comp x harg
  refine ((hexp.const_mul (A t)).const_add (-1 : ℝ)).congr_deriv ?_
  ring

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable fun x : ℝ ↦ x ^ n * Real.exp (-b * x ^ 2) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * Real.exp (-b * x ^ 2)) (Set.Ioi 0) := by
    have hn : (-1 : ℝ) < (n : ℝ) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    refine (integrableOn_rpow_mul_exp_neg_mul_sq hb hn).congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
    dsimp only
    rw [Real.rpow_natCast]
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hIoi⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding, Set.neg_preimage, Set.neg_Iio, neg_zero]
  have hcongr : (fun x : ℝ ↦ (-x) ^ n * Real.exp (-b * (-x) ^ 2)) =
      fun x : ℝ ↦ (-1 : ℝ) ^ n * (x ^ n * Real.exp (-b * x ^ 2)) := by
    ext x
    rw [neg_pow, neg_sq]
    ring
  change IntegrableOn (fun x : ℝ ↦ (-x) ^ n * Real.exp (-b * (-x) ^ 2)) (Set.Ioi 0)
  rw [hcongr]
  exact hIoi.const_mul ((-1 : ℝ) ^ n)

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have hexp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
    intro x
    have hpow : HasDerivAt (fun y : ℝ ↦ -b * y ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    exact (Real.hasDerivAt_exp (-b * x ^ 2)).comp x hpow
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y * Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) x := by
    intro x
    refine ((hasDerivAt_id x).mul (hexp x)).congr_deriv ?_
    simp only [id_eq]
    ring
  have hInt1 : Integrable (fun x : ℝ ↦ Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hInt2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 2
  have hIntf : Integrable (fun x : ℝ ↦ x * Real.exp (-b * x ^ 2)) := by
    simpa using integrable_pow_mul_exp_neg_mul_sq hb 1
  have hzero : ∫ x : ℝ, (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hInt1.sub (hInt2.const_mul (2 * b))) hIntf
  have hsub : ∫ x : ℝ, (Real.exp (-b * x ^ 2) - 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2))) =
      (∫ x : ℝ, Real.exp (-b * x ^ 2)) - ∫ x : ℝ, 2 * b * (x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integral_sub hInt1 (hInt2.const_mul (2 * b))
  rw [hsub, integral_const_mul, integral_gaussian] at hzero
  have h1 : 2 * b * ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = Real.sqrt (Real.pi / b) := by
    linarith
  rw [← h1, one_div, inv_mul_cancel_left₀ (by positivity : (2 * b : ℝ) ≠ 0)]

private lemma integral_pow_four_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) =
      (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
  have hexp : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ Real.exp (-b * y ^ 2))
      (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
    intro x
    have hpow : HasDerivAt (fun y : ℝ ↦ -b * y ^ 2) (-b * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (-b)
    exact (Real.hasDerivAt_exp (-b * x ^ 2)).comp x hpow
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y ^ 3 * Real.exp (-b * y ^ 2))
      (3 * (x ^ 2 * Real.exp (-b * x ^ 2)) - 2 * b * (x ^ 4 * Real.exp (-b * x ^ 2))) x := by
    intro x
    refine ((hasDerivAt_pow 3 x).mul (hexp x)).congr_deriv ?_
    ring
  have hInt2 : Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 2
  have hInt4 : Integrable (fun x : ℝ ↦ x ^ 4 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 4
  have hIntf : Integrable (fun x : ℝ ↦ x ^ 3 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 3
  have hzero : ∫ x : ℝ,
      (3 * (x ^ 2 * Real.exp (-b * x ^ 2)) - 2 * b * (x ^ 4 * Real.exp (-b * x ^ 2))) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv
      ((hInt2.const_mul 3).sub (hInt4.const_mul (2 * b))) hIntf
  have hsub : ∫ x : ℝ,
      (3 * (x ^ 2 * Real.exp (-b * x ^ 2)) - 2 * b * (x ^ 4 * Real.exp (-b * x ^ 2))) =
      (∫ x : ℝ, 3 * (x ^ 2 * Real.exp (-b * x ^ 2))) -
        ∫ x : ℝ, 2 * b * (x ^ 4 * Real.exp (-b * x ^ 2)) :=
    integral_sub (hInt2.const_mul 3) (hInt4.const_mul (2 * b))
  rw [hsub, integral_const_mul, integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb] at hzero
  have h1 : 2 * b * ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) =
      3 * ((1 / (2 * b)) * Real.sqrt (Real.pi / b)) := by
    linarith
  have hb0 : b ≠ 0 := hb.ne'
  calc
    ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2) =
        (2 * b)⁻¹ * (2 * b * ∫ x : ℝ, x ^ 4 * Real.exp (-b * x ^ 2)) :=
      (inv_mul_cancel_left₀ (by positivity : (2 * b : ℝ) ≠ 0) _).symm
    _ = (2 * b)⁻¹ * (3 * ((1 / (2 * b)) * Real.sqrt (Real.pi / b))) := by rw [h1]
    _ = (3 / (4 * b ^ 2)) * Real.sqrt (Real.pi / b) := by
      field_simp
      ring

/-- Exact spatial integration of the 1+1D scalar field Lagrangian density on the Gaussian oscillon
collective-coordinate ansatz `gaussianOscillonAnsatz` yields
`Real.sqrt (Real.pi / 2) * gaussianOscillonReducedLag`. -/
theorem integral_gaussianOscillonAnsatz_lagrangian {A R : ℝ → ℝ} {t dA dR : ℝ}
    (hR_pos : 0 < R t) (hA : HasDerivAt A dA t) (hR : HasDerivAt R dR t) :
    ∫ x : ℝ, scalarLagrangianDensity phi4Potential (gaussianOscillonAnsatz A R t x)
      (deriv (fun s ↦ gaussianOscillonAnsatz A R s x) t)
      (deriv (gaussianOscillonAnsatz A R t) x) =
      Real.sqrt (Real.pi / 2) * gaussianOscillonReducedLag (A t) (R t) dA dR := by
  let b2 : ℝ := 2 / R t ^ 2
  let b3 : ℝ := 3 / R t ^ 2
  let b4 : ℝ := 4 / R t ^ 2
  have hb2 : 0 < b2 := by positivity
  have hb3 : 0 < b3 := by positivity
  have hb4 : 0 < b4 := by positivity
  let k0 : ℝ := (1 / 2 : ℝ) * dA ^ 2 - 2 * A t ^ 2
  let k2 : ℝ := 2 * A t * dA * dR / R t ^ 3 - 2 * A t ^ 2 / R t ^ 4
  let k4 : ℝ := 2 * A t ^ 2 * dR ^ 2 / R t ^ 6
  let m3 : ℝ := 2 * A t ^ 3
  let m4 : ℝ := -((1 / 2 : ℝ) * A t ^ 4)
  have hpoint : ∀ x : ℝ,
      scalarLagrangianDensity phi4Potential (gaussianOscillonAnsatz A R t x)
        (deriv (fun s ↦ gaussianOscillonAnsatz A R s x) t)
        (deriv (gaussianOscillonAnsatz A R t) x) =
        k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) +
          k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2)) + m3 * Real.exp (-b3 * x ^ 2) +
          m4 * Real.exp (-b4 * x ^ 2) := by
    intro x
    rw [(hasDerivAt_gaussianOscillonAnsatz_time hR_pos hA hR x).deriv,
      (hasDerivAt_gaussianOscillonAnsatz_space A R t x).deriv,
      scalarLagrangianDensity_def, gaussianOscillonAnsatz_def, phi4Potential_def]
    set E : ℝ := Real.exp (-(x ^ 2) / R t ^ 2)
    have hE2 : E ^ 2 = Real.exp (-b2 * x ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      simp only [b2]
      ring
    have hE3 : E ^ 3 = Real.exp (-b3 * x ^ 2) := by
      rw [pow_succ, hE2, ← Real.exp_add]
      congr 1
      simp only [b2, b3]
      ring
    have hE4 : E ^ 4 = Real.exp (-b4 * x ^ 2) := by
      rw [pow_succ, hE3, ← Real.exp_add]
      congr 1
      simp only [b3, b4]
      ring
    have hR0 : R t ≠ 0 := hR_pos.ne'
    calc
      (1 / 2 : ℝ) * ((dA + 2 * A t * dR * x ^ 2 / R t ^ 3) * E) ^ 2 -
          (1 / 2 : ℝ) * (-(2 * A t * x / R t ^ 2) * E) ^ 2 -
          (1 / 2 : ℝ) * (1 - (-1 + A t * E) ^ 2) ^ 2 =
          k0 * E ^ 2 + k2 * (x ^ 2 * E ^ 2) + k4 * (x ^ 4 * E ^ 2) +
            m3 * E ^ 3 + m4 * E ^ 4 := by
        simp only [k0, k2, k4, m3, m4]
        field_simp
        ring
      _ = k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) +
            k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2)) + m3 * Real.exp (-b3 * x ^ 2) +
            m4 * Real.exp (-b4 * x ^ 2) := by
        rw [hE2, hE3, hE4]
  have hi0 : Integrable (fun x : ℝ ↦ k0 * Real.exp (-b2 * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb2).const_mul k0
  have hi2 : Integrable (fun x : ℝ ↦ k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb2 2).const_mul k2
  have hi4 : Integrable (fun x : ℝ ↦ k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb2 4).const_mul k4
  have hm3 : Integrable (fun x : ℝ ↦ m3 * Real.exp (-b3 * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb3).const_mul m3
  have hm4 : Integrable (fun x : ℝ ↦ m4 * Real.exp (-b4 * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb4).const_mul m4
  have ha4 : ∫ x : ℝ, (k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) +
      k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2)) + m3 * Real.exp (-b3 * x ^ 2) +
      m4 * Real.exp (-b4 * x ^ 2)) =
      (∫ x : ℝ, (k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) +
        k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2)) + m3 * Real.exp (-b3 * x ^ 2))) +
        ∫ x : ℝ, m4 * Real.exp (-b4 * x ^ 2) :=
    integral_add (((hi0.add hi2).add hi4).add hm3) hm4
  have ha3 : ∫ x : ℝ, (k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) +
      k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2)) + m3 * Real.exp (-b3 * x ^ 2)) =
      (∫ x : ℝ, (k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) +
        k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2)))) +
        ∫ x : ℝ, m3 * Real.exp (-b3 * x ^ 2) :=
    integral_add ((hi0.add hi2).add hi4) hm3
  have ha2 : ∫ x : ℝ, (k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) +
      k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2))) =
      (∫ x : ℝ, (k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)))) +
        ∫ x : ℝ, k4 * (x ^ 4 * Real.exp (-b2 * x ^ 2)) :=
    integral_add (hi0.add hi2) hi4
  have ha1 : ∫ x : ℝ, (k0 * Real.exp (-b2 * x ^ 2) + k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2))) =
      (∫ x : ℝ, k0 * Real.exp (-b2 * x ^ 2)) + ∫ x : ℝ, k2 * (x ^ 2 * Real.exp (-b2 * x ^ 2)) :=
    integral_add hi0 hi2
  simp_rw [hpoint]
  rw [ha4, ha3, ha2, ha1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul,
    integral_gaussian, integral_sq_mul_exp_neg_mul_sq hb2,
    integral_pow_four_mul_exp_neg_mul_sq hb2, integral_gaussian, integral_gaussian,
    gaussianOscillonReducedLag_def]
  have hs2 : Real.sqrt (Real.pi / b2) = R t * Real.sqrt (Real.pi / 2) := by
    have harg : Real.pi / b2 = R t ^ 2 * (Real.pi / 2) := by
      simp only [b2]
      field_simp
    rw [harg, Real.sqrt_mul (sq_nonneg (R t)), Real.sqrt_sq hR_pos.le]
  have hs3 : Real.sqrt (Real.pi / b3) = R t * Real.sqrt (2 / 3) * Real.sqrt (Real.pi / 2) := by
    have harg1 : Real.pi / b3 = R t ^ 2 * (Real.pi / 3) := by
      simp only [b3]
      field_simp
    have harg2 : Real.pi / 3 = (2 / 3 : ℝ) * (Real.pi / 2) := by ring
    rw [harg1, harg2, Real.sqrt_mul (sq_nonneg (R t)), Real.sqrt_sq hR_pos.le,
      Real.sqrt_mul (by norm_num), mul_assoc]
  have hs4 : Real.sqrt (Real.pi / b4) = (R t / Real.sqrt 2) * Real.sqrt (Real.pi / 2) := by
    have harg1 : Real.pi / b4 = R t ^ 2 * (Real.pi / 4) := by
      simp only [b4]
      field_simp
    have harg2 : Real.pi / 4 = (1 / 2 : ℝ) * (Real.pi / 2) := by ring
    rw [harg1, harg2, Real.sqrt_mul (sq_nonneg (R t)), Real.sqrt_sq hR_pos.le,
      Real.sqrt_mul (by norm_num), Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  rw [hs2, hs3, hs4]
  have hR0 : R t ≠ 0 := hR_pos.ne'
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  simp only [b2, k0, k2, k4, m3, m4]
  field_simp
  ring

end Papers.arxiv_2202_05675

end
