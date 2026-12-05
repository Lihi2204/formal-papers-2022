module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Adam, K. Oles, T. Romanczukiewicz, A.
   Wereszczynski, "Moduli space with a boundary", arXiv:2210.09068 (v1),
   https://arxiv.org/abs/2210.09068, DOI: https://doi.org/10.1016/j.physletb.2022.137611.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09068.Generalizations
public import Papers.arxiv_2210_09068.ImpurityModel
public import Papers.arxiv_2210_09068.ModuliMetric
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Two-Scalar Chiral Bogomol'nyi Models (Section 5 Part 2)

This module formalizes the two-scalar chiral Bogomol'nyi models in Section 5
(`moduli_space_with_boundary.tex:313–326`, Eqs. (27)–(28)) of C. Adam, K. Oles,
T. Romanczukiewicz, and A. Wereszczynski, "Moduli space with a boundary" (`arXiv:2210.09068v1`):

1. **General two-scalar chiral model with prepotential `W`**: Lagrangian and static energy
   densities, exact algebraic and integral Bogomol'nyi bounds and saturation, variational and static
   Euler–Lagrange equations for both fields `φ` and `ψ`, and chirality/monotonicity for `W ≥ 0`.
2. **`φ^4`-type prepotential `W(ψ) = 1 - ψ^2` (Eqs. (27)–(28))**: explicit 2-parameter chiral
   kink (`s = -1`) and antikink (`s = +1`) BPS families solving Eq. (28) and both Euler–Lagrange
   equations.
3. **Non-negative quartic-square prepotential `W(ψ) = (1 - ψ^2)^2` (`prepotentialQuarticSq`)**:
   monotonicity, Euler–Lagrange satisfaction, and explicit global ODE non-vacuity witness on `ℝ`.
4. **`sG²` prepotential `W(ψ) = 1 - cos ψ`**: 2-parameter chiral BPS kink and antikink families
   `(±tanh(x - a₁), phiAKK (x - a₁) a₂)` with constant topological energy `4 / 3`, uniform and `L²`
   boundary convergence as `a₂ → -∞`, and parameter injectivity.

All results are proved under standard Lean axioms (`0` `sorry`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2210_09068

/-- Full Lagrangian density of the two-scalar chiral Bogomol'nyi model with prepotential `W`. -/
noncomputable def twoScalarChiralLagrangianDensity
    (W : ℝ → ℝ) (φt φx φ ψt ψx ψ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 +
    (1 / 2 : ℝ) * ψt ^ 2 - (1 / 2 : ℝ) * ψx ^ 2 - (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 + φ * W ψ * ψx

theorem twoScalarChiralLagrangianDensity_def :
    twoScalarChiralLagrangianDensity = fun W φt φx φ ψt ψx ψ ↦
      (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 +
        (1 / 2 : ℝ) * ψt ^ 2 - (1 / 2 : ℝ) * ψx ^ 2 - (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 +
        φ * W ψ * ψx := by rfl

@[simp]
theorem twoScalarChiralLagrangianDensity_apply (W : ℝ → ℝ) (φt φx φ ψt ψx ψ : ℝ) :
    twoScalarChiralLagrangianDensity W φt φx φ ψt ψx ψ =
      (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 +
        (1 / 2 : ℝ) * ψt ^ 2 - (1 / 2 : ℝ) * ψx ^ 2 - (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 +
        φ * W ψ * ψx := by rfl

/-- Static energy density of the two-scalar chiral Bogomol'nyi model. -/
noncomputable def twoScalarChiralEnergyDensity (W : ℝ → ℝ) (φ φx ψ ψx : ℝ) : ℝ :=
  (1 / 2 : ℝ) * φx ^ 2 + (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 + (1 / 2 : ℝ) * ψx ^ 2 +
    (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 - φ * W ψ * ψx

theorem twoScalarChiralEnergyDensity_def :
    twoScalarChiralEnergyDensity = fun W φ φx ψ ψx ↦
      (1 / 2 : ℝ) * φx ^ 2 + (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 + (1 / 2 : ℝ) * ψx ^ 2 +
        (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 - φ * W ψ * ψx := by rfl

@[simp]
theorem twoScalarChiralEnergyDensity_apply (W : ℝ → ℝ) (φ φx ψ ψx : ℝ) :
    twoScalarChiralEnergyDensity W φ φx ψ ψx =
      (1 / 2 : ℝ) * φx ^ 2 + (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 + (1 / 2 : ℝ) * ψx ^ 2 +
        (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 - φ * W ψ * ψx := by rfl

theorem twoScalarChiralEnergyDensity_eq_neg_staticLagrangian (W : ℝ → ℝ) (φ φx ψ ψx : ℝ) :
    twoScalarChiralEnergyDensity W φ φx ψ ψx =
      -twoScalarChiralLagrangianDensity W 0 φx φ 0 ψx ψ := by
  rw [twoScalarChiralEnergyDensity_apply, twoScalarChiralLagrangianDensity_apply]; ring

/-- Exact algebraic Bogomol'nyi completion for either sign `s` with `s ^ 2 = 1`. -/
theorem twoScalarChiralEnergyDensity_eq_bogomolnyi (W : ℝ → ℝ) {s : ℝ} (hs : s ^ 2 = 1)
    (φ φx ψ ψx : ℝ) :
    twoScalarChiralEnergyDensity W φ φx ψ ψx =
      (1 / 2 : ℝ) * (φx + s * (1 - φ ^ 2)) ^ 2 + (1 / 2 : ℝ) * (ψx - φ * W ψ) ^ 2 -
        s * (1 - φ ^ 2) * φx := by
  rw [twoScalarChiralEnergyDensity_apply]
  linear_combination -((1 / 2 : ℝ) * (1 - φ ^ 2) ^ 2 * hs)

theorem twoScalarChiral_bogomolnyi_pointwise (W : ℝ → ℝ) {s : ℝ} (hs : s ^ 2 = 1)
    (φ φx ψ ψx : ℝ) : -s * (1 - φ ^ 2) * φx ≤ twoScalarChiralEnergyDensity W φ φx ψ ψx := by
  rw [twoScalarChiralEnergyDensity_eq_bogomolnyi W hs]
  nlinarith [sq_nonneg (φx + s * (1 - φ ^ 2)), sq_nonneg (ψx - φ * W ψ)]

theorem twoScalarChiral_bogomolnyi_pointwise_eq_iff (W : ℝ → ℝ) {s : ℝ} (hs : s ^ 2 = 1)
    (φ φx ψ ψx : ℝ) :
    twoScalarChiralEnergyDensity W φ φx ψ ψx = -s * (1 - φ ^ 2) * φx ↔
      φx = -s * (1 - φ ^ 2) ∧ ψx = φ * W ψ := by
  rw [twoScalarChiralEnergyDensity_eq_bogomolnyi W hs]
  constructor
  · intro h
    have h1 : (φx + s * (1 - φ ^ 2)) ^ 2 = 0 := by
      nlinarith [sq_nonneg (φx + s * (1 - φ ^ 2)), sq_nonneg (ψx - φ * W ψ)]
    have h2 : (ψx - φ * W ψ) ^ 2 = 0 := by
      nlinarith [sq_nonneg (φx + s * (1 - φ ^ 2)), sq_nonneg (ψx - φ * W ψ)]
    exact ⟨by linarith [sq_eq_zero_iff.mp h1], sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨hφ, hψ⟩; rw [hφ, hψ]; ring

theorem twoScalarChiral_bogomolnyi_integral_le {W φ φx ψ ψx : ℝ → ℝ} {s : ℝ} (hs : s ^ 2 = 1)
    (hE : Integrable (fun x ↦ twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x)))
    (hT : Integrable (fun x ↦ -s * (1 - φ x ^ 2) * φx x)) :
    ∫ x : ℝ, -s * (1 - φ x ^ 2) * φx x ≤
      ∫ x : ℝ, twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x) :=
  integral_mono hT hE fun x ↦
    twoScalarChiral_bogomolnyi_pointwise W hs (φ x) (φx x) (ψ x) (ψx x)

theorem twoScalarChiral_topological_integral_eq {φ φx : ℝ → ℝ} {s φL φR : ℝ}
    (hφ : ∀ x : ℝ, HasDerivAt φ (φx x) x)
    (hbot : Tendsto φ atBot (𝓝 φL)) (htop : Tendsto φ atTop (𝓝 φR))
    (hT : Integrable (fun x ↦ -s * (1 - φ x ^ 2) * φx x)) :
    ∫ x : ℝ, -s * (1 - φ x ^ 2) * φx x = -s * ((φR - φR ^ 3 / 3) - (φL - φL ^ 3 / 3)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ -s * (φ y - φ y ^ 3 / 3))
      (-s * (1 - φ x ^ 2) * φx x) x := fun x ↦ by
    convert (((hφ x).sub (((hφ x).pow 3).div_const 3)).const_mul (-s)) using 1; ring
  rw [integral_of_hasDerivAt_of_tendsto hderiv hT
    (tendsto_const_nhds.mul (hbot.sub ((hbot.pow 3).div_const 3)))
    (tendsto_const_nhds.mul (htop.sub ((htop.pow 3).div_const 3)))]; ring

theorem twoScalarChiral_bogomolnyi_integral_bound {W φ φx ψ ψx : ℝ → ℝ} {s φL φR : ℝ}
    (hs : s ^ 2 = 1) (hφ : ∀ x : ℝ, HasDerivAt φ (φx x) x)
    (hbot : Tendsto φ atBot (𝓝 φL)) (htop : Tendsto φ atTop (𝓝 φR))
    (hE : Integrable (fun x ↦ twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x)))
    (hT : Integrable (fun x ↦ -s * (1 - φ x ^ 2) * φx x)) :
    -s * ((φR - φR ^ 3 / 3) - (φL - φL ^ 3 / 3)) ≤
      ∫ x : ℝ, twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x) := by
  rw [← twoScalarChiral_topological_integral_eq hφ hbot htop hT]
  exact twoScalarChiral_bogomolnyi_integral_le hs hE hT

theorem twoScalarChiral_bogomolnyi_integral_eq_iff {W φ φx ψ ψx : ℝ → ℝ} {s : ℝ}
    (hs : s ^ 2 = 1) (hW : Continuous W) (hφ : Continuous φ) (hφx : Continuous φx)
    (hψ : Continuous ψ) (hψx : Continuous ψx)
    (hE : Integrable (fun x ↦ twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x)))
    (hT : Integrable (fun x ↦ -s * (1 - φ x ^ 2) * φx x)) :
    (∫ x : ℝ, twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x)) =
        (∫ x : ℝ, -s * (1 - φ x ^ 2) * φx x) ↔
      ∀ x : ℝ, φx x = -s * (1 - φ x ^ 2) ∧ ψx x = φ x * W (ψ x) := by
  let g : ℝ → ℝ := fun x ↦
    twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x) - (-s * (1 - φ x ^ 2) * φx x)
  have hg_cont : Continuous g := by
    have heq : g = fun x ↦ (1 / 2 : ℝ) * (φx x + s * (1 - φ x ^ 2)) ^ 2 +
        (1 / 2 : ℝ) * (ψx x - φ x * W (ψ x)) ^ 2 := by
      funext x; dsimp [g]; rw [twoScalarChiralEnergyDensity_eq_bogomolnyi W hs]; ring
    rw [heq]; have hWψ : Continuous fun x ↦ W (ψ x) := hW.comp hψ; fun_prop
  constructor
  · intro heq
    have hint0 : ∫ x : ℝ, g x = 0 := by rw [← (integral_sub hE hT).symm, heq, sub_self]
    have hae := (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr
      (twoScalarChiral_bogomolnyi_pointwise W hs (φ x) (φx x) (ψ x) (ψx x)))
      (hE.sub hT)).mp hint0
    intro x
    rw [← twoScalarChiral_bogomolnyi_pointwise_eq_iff W hs (φ x) (φx x) (ψ x) (ψx x),
      ← sub_eq_zero]
    change g x = 0; by_contra hne
    have hpos : 0 < volume {y : ℝ | g y ≠ 0} :=
      (isOpen_ne.preimage hg_cont).measure_pos _ ⟨x, hne⟩
    rw [EventuallyEq, ae_iff] at hae; exact hpos.ne' hae
  · intro hsat
    rw [show (fun x : ℝ ↦ twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x)) =
      fun x ↦ -s * (1 - φ x ^ 2) * φx x from funext fun x ↦
      (twoScalarChiral_bogomolnyi_pointwise_eq_iff W hs (φ x) (φx x) (ψ x) (ψx x)).mpr (hsat x)]

theorem twoScalarChiral_bogomolnyi_integral_sector_eq_iff {W φ φx ψ ψx : ℝ → ℝ}
    {s φL φR : ℝ} (hs : s ^ 2 = 1) (hφ_d : ∀ x : ℝ, HasDerivAt φ (φx x) x)
    (hbot : Tendsto φ atBot (𝓝 φL)) (htop : Tendsto φ atTop (𝓝 φR))
    (hW : Continuous W) (hφx : Continuous φx) (hψ : Continuous ψ) (hψx : Continuous ψx)
    (hE : Integrable (fun x ↦ twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x)))
    (hT : Integrable (fun x ↦ -s * (1 - φ x ^ 2) * φx x)) :
    (∫ x : ℝ, twoScalarChiralEnergyDensity W (φ x) (φx x) (ψ x) (ψx x)) =
        -s * ((φR - φR ^ 3 / 3) - (φL - φL ^ 3 / 3)) ↔
      ∀ x : ℝ, φx x = -s * (1 - φ x ^ 2) ∧ ψx x = φ x * W (ψ x) := by
  rw [← twoScalarChiral_topological_integral_eq hφ_d hbot htop hT]
  exact twoScalarChiral_bogomolnyi_integral_eq_iff hs hW
    (continuous_iff_continuousAt.mpr fun x ↦ (hφ_d x).continuousAt) hφx hψ hψx hE hT

/-- Euler–Lagrange residual for the `φ` field of the two-scalar chiral model. -/
noncomputable def twoScalarChiralELPhi (W : ℝ → ℝ) (φtt φxx φ ψ ψx : ℝ) : ℝ :=
  -φtt + φxx - (2 * φ * (φ ^ 2 - 1) + φ * W ψ ^ 2 - W ψ * ψx)

theorem twoScalarChiralELPhi_def : twoScalarChiralELPhi = fun W φtt φxx φ ψ ψx ↦
    -φtt + φxx - (2 * φ * (φ ^ 2 - 1) + φ * W ψ ^ 2 - W ψ * ψx) := by rfl

@[simp]
theorem twoScalarChiralELPhi_apply (W : ℝ → ℝ) (φtt φxx φ ψ ψx : ℝ) :
    twoScalarChiralELPhi W φtt φxx φ ψ ψx =
      -φtt + φxx - (2 * φ * (φ ^ 2 - 1) + φ * W ψ ^ 2 - W ψ * ψx) := by rfl

/-- Euler–Lagrange residual for the `ψ` field of the two-scalar chiral model. -/
noncomputable def twoScalarChiralELPsi (W W' : ℝ → ℝ) (ψtt ψxx φ φx ψ : ℝ) : ℝ :=
  -ψtt + ψxx - (φx * W ψ + φ ^ 2 * W ψ * W' ψ)

theorem twoScalarChiralELPsi_def : twoScalarChiralELPsi = fun W W' ψtt ψxx φ φx ψ ↦
    -ψtt + ψxx - (φx * W ψ + φ ^ 2 * W ψ * W' ψ) := by rfl

@[simp]
theorem twoScalarChiralELPsi_apply (W W' : ℝ → ℝ) (ψtt ψxx φ φx ψ : ℝ) :
    twoScalarChiralELPsi W W' ψtt ψxx φ φx ψ =
      -ψtt + ψxx - (φx * W ψ + φ ^ 2 * W ψ * W' ψ) := by rfl

theorem hasDerivAt_twoScalarChiralLagrangianDensity_phi
    (W : ℝ → ℝ) (φt φx φ ψt ψx ψ : ℝ) :
    HasDerivAt (fun v ↦ twoScalarChiralLagrangianDensity W v φx φ ψt ψx ψ) φt φt ∧
      HasDerivAt (fun p ↦ twoScalarChiralLagrangianDensity W φt p φ ψt ψx ψ) (-φx) φx ∧
      HasDerivAt (fun u ↦ twoScalarChiralLagrangianDensity W φt φx u ψt ψx ψ)
        (-2 * φ * (φ ^ 2 - 1) - φ * W ψ ^ 2 + W ψ * ψx) φ := by
  refine ⟨?_, ?_, ?_⟩
  · let C := -(1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 + (1 / 2 : ℝ) * ψt ^ 2 -
      (1 / 2 : ℝ) * ψx ^ 2 - (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 + φ * W ψ * ψx
    convert ((hasDerivAt_pow 2 φt).const_mul (1 / 2 : ℝ)).add_const C using 1
    · funext v; rw [twoScalarChiralLagrangianDensity_apply]; dsimp [C]; ring
    · ring
  · let C := (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 + (1 / 2 : ℝ) * ψt ^ 2 -
      (1 / 2 : ℝ) * ψx ^ 2 - (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 + φ * W ψ * ψx
    convert ((hasDerivAt_pow 2 φx).const_mul (-(1 / 2 : ℝ))).add_const C using 1
    · funext p; rw [twoScalarChiralLagrangianDensity_apply]; dsimp [C]; ring
    · ring
  · let C := (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 + (1 / 2 : ℝ) * ψt ^ 2 -
      (1 / 2 : ℝ) * ψx ^ 2
    have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 - 1) (2 * φ) φ := by
      convert (hasDerivAt_pow 2 φ).sub_const (1 : ℝ) using 1; ring
    have ha := (h1.pow 2).const_mul (-(1 / 2 : ℝ))
    have hb := ((hasDerivAt_pow 2 φ).const_mul (1 / 2 : ℝ)).mul_const (W ψ ^ 2)
    have hc := ((hasDerivAt_id φ).mul_const (W ψ)).mul_const ψx
    convert ((ha.sub hb).add hc).add_const C using 1
    · funext u; rw [twoScalarChiralLagrangianDensity_apply]; dsimp [C]; ring
    · ring

theorem hasDerivAt_twoScalarChiralLagrangianDensity_psi_t (W : ℝ → ℝ) (φt φx φ ψt ψx ψ : ℝ) :
    HasDerivAt (fun v ↦ twoScalarChiralLagrangianDensity W φt φx φ v ψx ψ) ψt ψt := by
  let C := (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 -
    (1 / 2 : ℝ) * ψx ^ 2 - (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2 + φ * W ψ * ψx
  convert ((hasDerivAt_pow 2 ψt).const_mul (1 / 2 : ℝ)).add_const C using 1
  · funext v; rw [twoScalarChiralLagrangianDensity_apply]; dsimp [C]; ring
  · ring

theorem hasDerivAt_twoScalarChiralLagrangianDensity_psi_x (W : ℝ → ℝ) (φt φx φ ψt ψx ψ : ℝ) :
    HasDerivAt (fun p ↦ twoScalarChiralLagrangianDensity W φt φx φ ψt p ψ)
      (-ψx + φ * W ψ) ψx := by
  let C := (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 +
    (1 / 2 : ℝ) * ψt ^ 2 - (1 / 2 : ℝ) * φ ^ 2 * W ψ ^ 2
  have h1 := (hasDerivAt_pow 2 ψx).const_mul (-(1 / 2 : ℝ))
  convert (h1.add ((hasDerivAt_id ψx).const_mul (φ * W ψ))).add_const C using 1
  · funext p; rw [twoScalarChiralLagrangianDensity_apply]; dsimp [C]; ring
  · ring

theorem hasDerivAt_twoScalarChiralLagrangianDensity_psi
    {W W' : ℝ → ℝ} {ψ : ℝ} (hW : HasDerivAt W (W' ψ) ψ) (φt φx φ ψt ψx : ℝ) :
    HasDerivAt (fun u ↦ twoScalarChiralLagrangianDensity W φt φx φ ψt ψx u)
      (-φ ^ 2 * W ψ * W' ψ + φ * W' ψ * ψx) ψ := by
  let C := (1 / 2 : ℝ) * φt ^ 2 - (1 / 2 : ℝ) * φx ^ 2 - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 +
    (1 / 2 : ℝ) * ψt ^ 2 - (1 / 2 : ℝ) * ψx ^ 2
  convert (((hW.pow 2).const_mul (-(1 / 2 : ℝ) * φ ^ 2)).add
    ((hW.const_mul φ).mul_const ψx)).add_const C using 1
  · funext u; rw [twoScalarChiralLagrangianDensity_apply]; dsimp [C]; ring
  · ring

/-- Variational Euler–Lagrange identity for `φ` in `twoScalarChiralLagrangianDensity`. -/
theorem eulerLagrange_twoScalarChiral_phi_eq
    {W : ℝ → ℝ} {φ φt φx φtt φxx ψ ψt ψx : ℝ → ℝ → ℝ} {t x : ℝ}
    (hφtt : HasDerivAt (fun s ↦ φt s x) (φtt t x) t)
    (hφxx : HasDerivAt (fun y ↦ φx t y) (φxx t x) x) :
    deriv (fun s ↦ deriv (fun v ↦ twoScalarChiralLagrangianDensity W v
        (φx s x) (φ s x) (ψt s x) (ψx s x) (ψ s x)) (φt s x)) t +
      deriv (fun y ↦ deriv (fun p ↦ twoScalarChiralLagrangianDensity W (φt t y) p
        (φ t y) (ψt t y) (ψx t y) (ψ t y)) (φx t y)) x -
      deriv (fun u ↦ twoScalarChiralLagrangianDensity W (φt t x) (φx t x) u
        (ψt t x) (ψx t x) (ψ t x)) (φ t x) =
      -twoScalarChiralELPhi W (φtt t x) (φxx t x) (φ t x) (ψ t x) (ψx t x) := by
  have ht_eq : (fun s ↦ deriv (fun v ↦ twoScalarChiralLagrangianDensity W v (φx s x) (φ s x)
      (ψt s x) (ψx s x) (ψ s x)) (φt s x)) = fun s ↦ φt s x := funext fun s ↦
    (hasDerivAt_twoScalarChiralLagrangianDensity_phi W _ _ _ _ _ _).1.deriv
  have hx_eq : (fun y ↦ deriv (fun p ↦ twoScalarChiralLagrangianDensity W (φt t y) p (φ t y)
      (ψt t y) (ψx t y) (ψ t y)) (φx t y)) = fun y ↦ -φx t y := funext fun y ↦
    (hasDerivAt_twoScalarChiralLagrangianDensity_phi W _ _ _ _ _ _).2.1.deriv
  have hneg : HasDerivAt (fun y ↦ -φx t y) (-φxx t x) x := hφxx.neg
  rw [ht_eq, hx_eq, hφtt.deriv, hneg.deriv,
    (hasDerivAt_twoScalarChiralLagrangianDensity_phi W _ _ _ _ _ _).2.2.deriv,
    twoScalarChiralELPhi_apply]; ring

/-- Variational Euler–Lagrange identity for `ψ` in `twoScalarChiralLagrangianDensity`. -/
theorem eulerLagrange_twoScalarChiral_psi_eq
    {W W' : ℝ → ℝ} {φ φt φx ψ ψt ψx ψtt ψxx : ℝ → ℝ → ℝ} {t x : ℝ}
    (hψtt : HasDerivAt (fun s ↦ ψt s x) (ψtt t x) t)
    (hψxx : HasDerivAt (fun y ↦ ψx t y) (ψxx t x) x)
    (hφx : HasDerivAt (fun y ↦ φ t y) (φx t x) x)
    (hψx : HasDerivAt (fun y ↦ ψ t y) (ψx t x) x)
    (hW : HasDerivAt W (W' (ψ t x)) (ψ t x)) :
    deriv (fun s ↦ deriv (fun v ↦ twoScalarChiralLagrangianDensity W (φt s x)
        (φx s x) (φ s x) v (ψx s x) (ψ s x)) (ψt s x)) t +
      deriv (fun y ↦ deriv (fun p ↦ twoScalarChiralLagrangianDensity W (φt t y)
        (φx t y) (φ t y) (ψt t y) p (ψ t y)) (ψx t y)) x -
      deriv (fun u ↦ twoScalarChiralLagrangianDensity W (φt t x) (φx t x) (φ t x)
        (ψt t x) (ψx t x) u) (ψ t x) =
      -twoScalarChiralELPsi W W' (ψtt t x) (ψxx t x) (φ t x) (φx t x) (ψ t x) := by
  have ht_eq : (fun s ↦ deriv (fun v ↦ twoScalarChiralLagrangianDensity W (φt s x) (φx s x)
      (φ s x) v (ψx s x) (ψ s x)) (ψt s x)) = fun s ↦ ψt s x := funext fun s ↦
    (hasDerivAt_twoScalarChiralLagrangianDensity_psi_t W _ _ _ _ _ _).deriv
  have hx_eq : (fun y ↦ deriv (fun p ↦ twoScalarChiralLagrangianDensity W (φt t y) (φx t y)
      (φ t y) (ψt t y) p (ψ t y)) (ψx t y)) = fun y ↦ -ψx t y + φ t y * W (ψ t y) :=
    funext fun y ↦ (hasDerivAt_twoScalarChiralLagrangianDensity_psi_x W _ _ _ _ _ _).deriv
  have hdx : HasDerivAt (fun y ↦ -ψx t y + φ t y * W (ψ t y))
      (-ψxx t x + (φx t x * W (ψ t x) + φ t x * (W' (ψ t x) * ψx t x))) x :=
    hψxx.neg.add (hφx.mul (hW.comp x hψx))
  rw [ht_eq, hx_eq, hψtt.deriv, hdx.deriv,
    (hasDerivAt_twoScalarChiralLagrangianDensity_psi hW _ _ _ _ _).deriv,
    twoScalarChiralELPsi_apply]; ring

/-- Static Euler–Lagrange verification for `φ` along any chiral BPS solution. -/
theorem twoScalarChiral_bogomolnyi_solves_ELPhi
    {W φ φx ψ ψx : ℝ → ℝ} {s x : ℝ} (hs : s ^ 2 = 1)
    (hbogφ : ∀ᶠ y in 𝓝 x, HasDerivAt φ (φx y) y ∧ φx y = -s * (1 - φ y ^ 2))
    (hψx : ψx x = φ x * W (ψ x)) :
    HasDerivAt φx (2 * φ x * (φ x ^ 2 - 1)) x ∧
      twoScalarChiralELPhi W 0 (deriv φx x) (φ x) (ψ x) (ψx x) = 0 := by
  have hx := hbogφ.self_of_nhds
  have hd_rhs : HasDerivAt (fun y ↦ -s * (1 - φ y ^ 2)) (2 * s ^ 2 * φ x * (φ x ^ 2 - 1)) x := by
    have h1 : HasDerivAt (fun y ↦ 1 - φ y ^ 2) (0 - 2 * φ x * φx x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub (hx.1.pow 2) using 1; ring
    convert h1.const_mul (-s) using 1; rw [hx.2]; ring
  have hd_φx : HasDerivAt φx (2 * φ x * (φ x ^ 2 - 1)) x := by
    convert hd_rhs.congr_of_eventuallyEq (hbogφ.mono fun _ hy ↦ hy.2) using 1; rw [hs]; ring
  refine ⟨hd_φx, ?_⟩; rw [twoScalarChiralELPhi_apply, hd_φx.deriv, hψx]; ring

/-- Static Euler–Lagrange verification for `ψ` (both grouped variational and expanded forms). -/
theorem twoScalarChiral_bogomolnyi_solves_ELPsi
    {W W' φ φx ψ ψx : ℝ → ℝ} {x : ℝ}
    (hφ : HasDerivAt φ (φx x) x) (hW : HasDerivAt W (W' (ψ x)) (ψ x))
    (hbogψ : ∀ᶠ y in 𝓝 x, HasDerivAt ψ (ψx y) y ∧ ψx y = φ y * W (ψ y)) :
    deriv (fun y ↦ ψx y - φ y * W (ψ y)) x -
        (φ x ^ 2 * W (ψ x) * W' (ψ x) - φ x * W' (ψ x) * ψx x) = 0 ∧
      HasDerivAt ψx (φx x * W (ψ x) + φ x ^ 2 * W (ψ x) * W' (ψ x)) x ∧
      twoScalarChiralELPsi W W' 0 (deriv ψx x) (φ x) (φx x) (ψ x) = 0 := by
  have hx := hbogψ.self_of_nhds
  have hzero : (fun y ↦ ψx y - φ y * W (ψ y)) =ᶠ[𝓝 x] fun _ ↦ 0 :=
    hbogψ.mono fun y hy ↦ sub_eq_zero.mpr hy.2
  have hd_diff : deriv (fun y ↦ ψx y - φ y * W (ψ y)) x = 0 := by
    rw [hzero.deriv_eq, deriv_const']
  have hd_rhs : HasDerivAt (fun y ↦ φ y * W (ψ y))
      (φx x * W (ψ x) + φ x ^ 2 * W (ψ x) * W' (ψ x)) x := by
    convert hφ.fun_mul (hW.comp x hx.1) using 1
    · rfl
    · rw [hx.2]; simp only [Function.comp_apply]; ring
  have hd_ψx := hd_rhs.congr_of_eventuallyEq (hbogψ.mono fun _ hy ↦ hy.2)
  refine ⟨by rw [hd_diff, hx.2]; ring, hd_ψx, ?_⟩
  rw [twoScalarChiralELPsi_apply, hd_ψx.deriv]; ring

/-- The `φ^4`-type prepotential `W(ψ) = 1 - ψ^2` in Eqs. (27)–(28). -/
noncomputable def prepotentialPhi4 (ψ : ℝ) : ℝ := 1 - ψ ^ 2

theorem prepotentialPhi4_def : prepotentialPhi4 = fun ψ ↦ 1 - ψ ^ 2 := by rfl

@[simp]
theorem prepotentialPhi4_apply (ψ : ℝ) : prepotentialPhi4 ψ = 1 - ψ ^ 2 := by rfl

theorem hasDerivAt_prepotentialPhi4 (ψ : ℝ) : HasDerivAt prepotentialPhi4 (-2 * ψ) ψ := by
  rw [prepotentialPhi4_def]
  convert (hasDerivAt_const ψ (1 : ℝ)).sub (hasDerivAt_pow 2 ψ) using 1; ring

theorem twoScalarChiralLagrangianDensity_eq27 (φt φx φ ψt ψx ψ : ℝ) :
    twoScalarChiralLagrangianDensity prepotentialPhi4 φt φx φ ψt ψx ψ =
      (1 / 2 : ℝ) * (φt ^ 2 - φx ^ 2) - (1 / 2 : ℝ) * (φ ^ 2 - 1) ^ 2 +
        (1 / 2 : ℝ) * (ψt ^ 2 - ψx ^ 2) - (1 / 2 : ℝ) * φ ^ 2 * (ψ ^ 2 - 1) ^ 2 +
        φ * (1 - ψ ^ 2) * ψx := by
  rw [twoScalarChiralLagrangianDensity_apply, prepotentialPhi4_apply]; ring

private theorem hasDerivAt_tanh_sub (a₁ x : ℝ) :
    HasDerivAt (fun y ↦ Real.tanh (y - a₁)) (1 - Real.tanh (x - a₁) ^ 2) x := by
  have hd := (Real.hasDerivAt_tanh (x - a₁)).comp x ((hasDerivAt_id x).sub_const a₁)
  rwa [mul_one, ← Real.one_sub_tanh_sq (x - a₁)] at hd

/-- Explicit 2-parameter chiral BPS kink (`s = -1`) family for `W(ψ) = 1 - ψ^2` (Eq. (28)):
`(tanh(x - a₁), tanh(log(cosh(x - a₁)) - a₂))` solves Eq. (28) and both static EL eqs. -/
theorem twoScalarChiral_phi4_twoParam_family (a₁ a₂ : ℝ) :
    let φ : ℝ → ℝ := fun x ↦ Real.tanh (x - a₁)
    let ψ : ℝ → ℝ := fun x ↦ Real.tanh (Real.log (Real.cosh (x - a₁)) - a₂)
    (∀ x : ℝ, HasDerivAt φ (1 - φ x ^ 2) x) ∧
      (∀ x : ℝ, HasDerivAt ψ (φ x * (1 - ψ x ^ 2)) x) ∧
      (∀ x : ℝ, twoScalarChiralELPhi prepotentialPhi4 0 (deriv (deriv φ) x) (φ x) (ψ x)
        (deriv ψ x) = 0) ∧
      (∀ x : ℝ, twoScalarChiralELPsi prepotentialPhi4 (fun u ↦ -2 * u) 0
        (deriv (deriv ψ) x) (φ x) (deriv φ x) (ψ x) = 0) := by
  intro φ ψ
  have hφ : ∀ x : ℝ, HasDerivAt φ (1 - φ x ^ 2) x := hasDerivAt_tanh_sub a₁
  have hψ : ∀ x : ℝ, HasDerivAt ψ (φ x * (1 - ψ x ^ 2)) x := fun x ↦ by
    have harg : HasDerivAt (fun y ↦ Real.log (Real.cosh (y - a₁)) - a₂)
        (Real.tanh (x - a₁)) x := by
      have hc := ((Real.hasDerivAt_log_cosh (x - a₁)).comp x
        ((hasDerivAt_id x).sub_const a₁)).sub_const a₂
      rwa [mul_one] at hc
    have ht := (Real.hasDerivAt_tanh (Real.log (Real.cosh (x - a₁)) - a₂)).comp x harg
    refine ht.congr_deriv ?_
    rw [← Real.one_sub_tanh_sq (Real.log (Real.cosh (x - a₁)) - a₂)]; dsimp [φ, ψ]; ring
  exact ⟨hφ, hψ,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPhi (W := prepotentialPhi4) (φ := φ)
      (φx := deriv φ) (ψ := ψ) (ψx := deriv ψ) (s := -1) (x := x) (by norm_num)
      (Eventually.of_forall fun y ↦ ⟨(hφ y).deriv ▸ hφ y, by rw [(hφ y).deriv]; ring⟩)
      (by rw [(hψ x).deriv, prepotentialPhi4_apply])).2,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPsi (W := prepotentialPhi4)
      (W' := fun u ↦ -2 * u) (hφ := (hφ x).deriv ▸ hφ x)
      (hW := hasDerivAt_prepotentialPhi4 (ψ x))
      (hbogψ := Eventually.of_forall fun y ↦ ⟨(hψ y).deriv ▸ hψ y,
        by rw [(hψ y).deriv, prepotentialPhi4_apply]⟩)).2.2⟩

/-- Explicit 2-parameter chiral BPS antikink (`s = +1`) family for `W(ψ) = 1 - ψ^2` (Eq. (28)):
`(-tanh(x - a₁), -tanh(log(cosh(x - a₁)) - a₂))` solves `φ' + (1 - φ^2) = 0`,
`ψ' = φ * (1 - ψ^2)`, and both static EL eqs. -/
theorem twoScalarChiral_phi4_antikink_twoParam_family (a₁ a₂ : ℝ) :
    let φ : ℝ → ℝ := fun x ↦ -Real.tanh (x - a₁)
    let ψ : ℝ → ℝ := fun x ↦ -Real.tanh (Real.log (Real.cosh (x - a₁)) - a₂)
    (∀ x : ℝ, HasDerivAt φ (-(1 - φ x ^ 2)) x) ∧
      (∀ x : ℝ, HasDerivAt ψ (φ x * (1 - ψ x ^ 2)) x) ∧
      (∀ x : ℝ, twoScalarChiralELPhi prepotentialPhi4 0 (deriv (deriv φ) x) (φ x) (ψ x)
        (deriv ψ x) = 0) ∧
      (∀ x : ℝ, twoScalarChiralELPsi prepotentialPhi4 (fun u ↦ -2 * u) 0
        (deriv (deriv ψ) x) (φ x) (deriv φ x) (ψ x) = 0) := by
  intro φ ψ
  have hφ : ∀ x : ℝ, HasDerivAt φ (-(1 - φ x ^ 2)) x := fun x ↦ by
    convert (hasDerivAt_tanh_sub a₁ x).neg using 1
    dsimp [φ]; ring
  have hψ : ∀ x : ℝ, HasDerivAt ψ (φ x * (1 - ψ x ^ 2)) x := fun x ↦ by
    have harg : HasDerivAt (fun y ↦ Real.log (Real.cosh (y - a₁)) - a₂)
        (Real.tanh (x - a₁)) x := by
      have hc := ((Real.hasDerivAt_log_cosh (x - a₁)).comp x
        ((hasDerivAt_id x).sub_const a₁)).sub_const a₂
      rwa [mul_one] at hc
    have ht := ((Real.hasDerivAt_tanh (Real.log (Real.cosh (x - a₁)) - a₂)).comp x harg).neg
    refine ht.congr_deriv ?_
    rw [← Real.one_sub_tanh_sq (Real.log (Real.cosh (x - a₁)) - a₂)]; dsimp [φ, ψ]; ring
  exact ⟨hφ, hψ,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPhi (W := prepotentialPhi4) (φ := φ)
      (φx := deriv φ) (ψ := ψ) (ψx := deriv ψ) (s := 1) (x := x) (by norm_num)
      (Eventually.of_forall fun y ↦ ⟨(hφ y).deriv ▸ hφ y, by rw [(hφ y).deriv]; ring⟩)
      (by rw [(hψ x).deriv, prepotentialPhi4_apply])).2,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPsi (W := prepotentialPhi4)
      (W' := fun u ↦ -2 * u) (hφ := (hφ x).deriv ▸ hφ x)
      (hW := hasDerivAt_prepotentialPhi4 (ψ x))
      (hbogψ := Eventually.of_forall fun y ↦ ⟨(hψ y).deriv ▸ hψ y,
        by rw [(hψ y).deriv, prepotentialPhi4_apply]⟩)).2.2⟩

/-- Chirality/monotonicity of `ψ` in the two-scalar chiral model for any `W ≥ 0` and
`φ(x) = tanh(x - a₁)` solving the `s = -1` branch of Eq. (28) (line 323). -/
theorem twoScalarChiral_psi_monotone_of_nonneg {W ψ : ℝ → ℝ} (a₁ : ℝ)
    (hW : ∀ u : ℝ, 0 ≤ W u)
    (hψ : ∀ x : ℝ, HasDerivAt ψ (Real.tanh (x - a₁) * W (ψ x)) x) :
    AntitoneOn ψ (Iic a₁) ∧ MonotoneOn ψ (Ici a₁) ∧ ∀ x : ℝ, ψ a₁ ≤ ψ x :=
  antitoneOn_Iic_and_monotoneOn_Ici_of_bogomolnyi_at a₁ hW
    (fun x hx ↦ (lt_or_eq_of_le (sub_nonpos.mpr hx)).elim
      (fun h ↦ (Real.tanh_neg_iff.mpr h).le) (fun h ↦ by rw [h, Real.tanh_zero]))
    (fun _ hx ↦ Real.tanh_nonneg (sub_nonneg.mpr hx)) hψ

/-- Instantiation on `W(ψ) = (1 - ψ^2)^2` (`prepotentialQuarticSq`, line 323). -/
theorem twoScalarChiral_quarticSq_monotone_and_EL {ψ : ℝ → ℝ} (a₁ : ℝ)
    (hψ : ∀ x : ℝ, HasDerivAt ψ (Real.tanh (x - a₁) * prepotentialQuarticSq (ψ x)) x) :
    AntitoneOn ψ (Iic a₁) ∧ MonotoneOn ψ (Ici a₁) ∧ (∀ x : ℝ, ψ a₁ ≤ ψ x) ∧
      ∀ x : ℝ, twoScalarChiralELPsi prepotentialQuarticSq (fun u ↦ -4 * u * (1 - u ^ 2))
        0 (deriv (deriv ψ) x) (Real.tanh (x - a₁)) (1 - Real.tanh (x - a₁) ^ 2) (ψ x) = 0 := by
  have hm := twoScalarChiral_psi_monotone_of_nonneg a₁ prepotentialQuarticSq_nonneg hψ
  exact ⟨hm.1, hm.2.1, hm.2.2, fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPsi
    (W := prepotentialQuarticSq) (W' := fun u ↦ -4 * u * (1 - u ^ 2))
    (φ := fun y ↦ Real.tanh (y - a₁)) (φx := fun y ↦ 1 - Real.tanh (y - a₁) ^ 2)
    (hφ := hasDerivAt_tanh_sub a₁ x) (hW := hasDerivAt_prepotentialQuarticSq (ψ x))
    (hbogψ := Eventually.of_forall fun y ↦ ⟨(hψ y).deriv ▸ hψ y, (hψ y).deriv⟩)).2.2⟩

/-- Explicit global non-vacuity witness for `twoScalarChiral_quarticSq_monotone_and_EL`
constructed from `quarticSqBogomolnyiSol`. -/
theorem exists_twoScalarChiral_quarticSq_global (a₁ a₂ : ℝ) :
    let ψ : ℝ → ℝ := fun x ↦ quarticSqBogomolnyiSol a₂ (x - a₁)
    (∀ x : ℝ, ψ x ∈ Ioo (-1 : ℝ) 1) ∧
      (∀ x : ℝ, HasDerivAt ψ (Real.tanh (x - a₁) * prepotentialQuarticSq (ψ x)) x) ∧
      AntitoneOn ψ (Iic a₁) ∧ MonotoneOn ψ (Ici a₁) ∧ (∀ x : ℝ, ψ a₁ ≤ ψ x) ∧
      (∀ x : ℝ, twoScalarChiralELPsi prepotentialQuarticSq (fun u ↦ -4 * u * (1 - u ^ 2))
        0 (deriv (deriv ψ) x) (Real.tanh (x - a₁)) (1 - Real.tanh (x - a₁) ^ 2) (ψ x) = 0) := by
  intro ψ
  have hmem : ∀ x : ℝ, ψ x ∈ Ioo (-1 : ℝ) 1 := fun x ↦ quarticSqBogomolnyiSol_mem_Ioo a₂ (x - a₁)
  have hψ : ∀ x : ℝ, HasDerivAt ψ (Real.tanh (x - a₁) * prepotentialQuarticSq (ψ x)) x :=
    fun x ↦ by
      have hd := (hasDerivAt_quarticSqBogomolnyiSol a₂ (x - a₁)).comp x
        ((hasDerivAt_id x).sub_const a₁)
      rwa [mul_one] at hd
  have hres := twoScalarChiral_quarticSq_monotone_and_EL a₁ hψ
  exact ⟨hmem, hψ, hres.1, hres.2.1, hres.2.2.1, hres.2.2.2⟩

private theorem integrable_inv_cosh_sq_sq (a₁ : ℝ) :
    Integrable (fun x : ℝ ↦ (1 / Real.cosh (x - a₁) ^ 2) ^ 2) := by
  have hcosh_le : ∀ y : ℝ, (1 / Real.cosh y ^ 2) ^ 2 ≤ 16 * Real.exp (-2 * |y|) := fun y ↦ by
    have h1 : Real.exp |y| / 2 ≤ Real.cosh y := by
      rw [Real.cosh_eq]; linarith [Real.exp_abs_le y]
    have h2 : (1 / Real.cosh y) ≤ 2 * Real.exp (-|y|) := by
      rw [one_div, Real.exp_neg, ← div_eq_mul_inv]
      exact inv_le_of_inv_le₀ (by positivity) (by simpa [div_eq_mul_inv] using h1)
    have hp4 : Real.exp (-|y|) ^ 4 = Real.exp (-4 * |y|) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    calc (1 / Real.cosh y ^ 2) ^ 2 = (1 / Real.cosh y) ^ 4 := by ring
      _ ≤ (2 * Real.exp (-|y|)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ = 16 * Real.exp (-2 * |y|) * Real.exp (-2 * |y|) := by
          rw [mul_pow, hp4, show (-4 : ℝ) * |y| = -2 * |y| + -2 * |y| by ring, Real.exp_add]
          ring
      _ ≤ 16 * Real.exp (-2 * |y|) := by
          nlinarith [Real.exp_le_one_iff.mpr (by linarith [abs_nonneg y] : -2 * |y| ≤ 0),
            Real.exp_pos (-2 * |y|)]
  have hexp_int : Integrable (fun y : ℝ ↦ 16 * Real.exp (-2 * |y|)) := by
    refine Integrable.const_mul ?_ 16
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) 0).congr_fun
      (fun y hy ↦ by rw [abs_of_nonpos hy]; ring_nf) measurableSet_Iic |>.union
      ((integrableOn_exp_mul_Ioi (by norm_num : (-2 : ℝ) < 0) 0).congr_fun
        (fun y hy ↦ by rw [abs_of_pos hy]) measurableSet_Ioi)
  have hbase : Integrable (fun y : ℝ ↦ (1 / Real.cosh y ^ 2) ^ 2) :=
    hexp_int.mono' ((continuous_const.div (Real.continuous_cosh.pow 2)
      fun y ↦ pow_ne_zero 2 (Real.cosh_pos y).ne').pow 2).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hcosh_le y)
  exact hbase.comp_sub_right a₁

/-- Exact 2-parameter chiral BPS kink (`s = -1`) family for `W(ψ) = 1 - cos ψ =
prepotentialSG2 ψ` (Eq. (28), line 323): `(tanh(x - a₁), phiAKK (x - a₁) a₂)` solves Eq. (28),
both static EL eqs., has constant topological energy `4 / 3`, and converges uniformly and in `L²` to
`2 * π` as `a₂ → -∞`. -/
theorem twoScalarChiral_sG2_twoParam_family (a₁ a₂ : ℝ) :
    let φ : ℝ → ℝ := fun x ↦ Real.tanh (x - a₁)
    let ψ : ℝ → ℝ := fun x ↦ phiAKK (x - a₁) a₂
    (∀ x : ℝ, HasDerivAt φ (1 - φ x ^ 2) x) ∧
      (∀ x : ℝ, HasDerivAt ψ (φ x * (1 - Real.cos (ψ x))) x) ∧
      (∀ x : ℝ, twoScalarChiralELPhi prepotentialSG2 0 (deriv (deriv φ) x) (φ x) (ψ x)
        (deriv ψ x) = 0) ∧
      (∀ x : ℝ, twoScalarChiralELPsi prepotentialSG2 Real.sin 0 (deriv (deriv ψ) x) (φ x)
        (deriv φ x) (ψ x) = 0) ∧
      (AntitoneOn ψ (Iic a₁) ∧ MonotoneOn ψ (Ici a₁) ∧ ∀ x : ℝ, ψ a₁ ≤ ψ x) ∧
      (∫ x : ℝ, twoScalarChiralEnergyDensity prepotentialSG2 (φ x) (deriv φ x) (ψ x)
        (deriv ψ x)) = (4 / 3 : ℝ) ∧
      Tendsto (fun b : ℝ ↦ ⨆ x : ℝ, |phiAKK (x - a₁) b - 2 * Real.pi|) atBot (𝓝 0) ∧
      Tendsto (fun b : ℝ ↦ l2DistanceSq (fun x ↦ phiAKK (x - a₁) b) (fun _ ↦ 2 * Real.pi))
        atBot (𝓝 0) := by
  intro φ ψ
  have hφ : ∀ x : ℝ, HasDerivAt φ (1 - φ x ^ 2) x := hasDerivAt_tanh_sub a₁
  have hψ : ∀ x : ℝ, HasDerivAt ψ (φ x * prepotentialSG2 (ψ x)) x := fun x ↦ by
    have hd := (hasDerivAt_phiAKK_x_prepotential (x - a₁) a₂).comp x
      ((hasDerivAt_id x).sub_const a₁)
    rwa [mul_one] at hd
  have hE_eq : (fun x : ℝ ↦ twoScalarChiralEnergyDensity prepotentialSG2 (φ x) (deriv φ x)
      (ψ x) (deriv ψ x)) = fun x ↦ (1 - φ x ^ 2) * deriv φ x := funext fun x ↦ by
    simpa [neg_neg, one_mul] using (twoScalarChiral_bogomolnyi_pointwise_eq_iff prepotentialSG2
      (s := -1) (by norm_num) (φ x) (deriv φ x) (ψ x) (deriv ψ x)).mpr
      ⟨by rw [(hφ x).deriv]; ring, (hψ x).deriv⟩
  have hT_eq : (fun x : ℝ ↦ (1 - φ x ^ 2) * deriv φ x) =
      fun x ↦ (1 / Real.cosh (x - a₁) ^ 2) ^ 2 := funext fun x ↦ by
    rw [(hφ x).deriv, Real.one_sub_tanh_sq (x - a₁)]; ring
  have hT_int : Integrable (fun x : ℝ ↦ -(-1 : ℝ) * (1 - φ x ^ 2) * deriv φ x) := by
    refine (integrable_inv_cosh_sq_sq a₁).congr (Eventually.of_forall fun x ↦ ?_)
    have := congrFun hT_eq x; dsimp only at this ⊢; rw [← this]; ring
  have hE_val : (∫ x : ℝ, twoScalarChiralEnergyDensity prepotentialSG2 (φ x) (deriv φ x)
      (ψ x) (deriv ψ x)) = (4 / 3 : ℝ) := by
    have hbot : Tendsto φ atBot (𝓝 (-1 : ℝ)) := by
      simpa [φ, sub_eq_add_neg, Function.comp_def] using Real.tendsto_tanh_atBot.comp
        (tendsto_id.atBot_add (tendsto_const_nhds (x := -a₁)))
    have htop : Tendsto φ atTop (𝓝 (1 : ℝ)) := by
      simpa [φ, sub_eq_add_neg, Function.comp_def] using Real.tendsto_tanh_atTop.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a₁)))
    have htop_int := twoScalarChiral_topological_integral_eq (s := -1)
      (fun x ↦ (hφ x).deriv ▸ hφ x) hbot htop hT_int
    rw [hE_eq]
    calc ∫ x : ℝ, (1 - φ x ^ 2) * deriv φ x
        = ∫ x : ℝ, -(-1 : ℝ) * (1 - φ x ^ 2) * deriv φ x := by congr 1; funext x; ring
      _ = -(-1 : ℝ) * ((1 - 1 ^ 3 / 3) - (-1 - (-1) ^ 3 / 3)) := htop_int
      _ = (4 / 3 : ℝ) := by norm_num
  refine ⟨hφ, fun x ↦ by simpa only [prepotentialSG2_apply] using hψ x,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPhi (W := prepotentialSG2) (φ := φ)
      (φx := deriv φ) (ψ := ψ) (ψx := deriv ψ) (s := -1) (x := x) (by norm_num)
      (Eventually.of_forall fun y ↦ ⟨(hφ y).deriv ▸ hφ y, by rw [(hφ y).deriv]; ring⟩)
      (by rw [(hψ x).deriv])).2,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPsi (W := prepotentialSG2) (W' := Real.sin)
      (hφ := (hφ x).deriv ▸ hφ x) (hW := hasDerivAt_prepotentialSG2 (ψ x))
      (hbogψ := Eventually.of_forall fun y ↦ ⟨(hψ y).deriv ▸ hψ y, (hψ y).deriv⟩)).2.2,
    twoScalarChiral_psi_monotone_of_nonneg a₁ prepotentialSG2_nonneg hψ, hE_val, ?_, ?_⟩
  · simp_rw [show ∀ b : ℝ, (⨆ x : ℝ, |phiAKK (x - a₁) b - 2 * Real.pi|) =
      ⨆ y : ℝ, |phiAKK y b - 2 * Real.pi| from fun b ↦
        (Equiv.subRight a₁).iSup_congr fun _ ↦ rfl]
    exact tendsto_iSup_abs_phiAKK_sub_two_pi_atBot
  · simp_rw [show ∀ b : ℝ, l2DistanceSq (fun x ↦ phiAKK (x - a₁) b) (fun _ ↦ 2 * Real.pi) =
      l2DistanceSq (fun y ↦ phiAKK y b) (fun _ ↦ 2 * Real.pi) from fun b ↦ by
        simp only [l2DistanceSq_apply]
        exact integral_sub_right_eq_self (fun y ↦ (phiAKK y b - 2 * Real.pi) ^ 2) a₁]
    exact tendsto_l2DistanceSq_phiAKK_two_pi_atBot

/-- Exact 2-parameter chiral BPS antikink (`s = +1`) family for `W(ψ) = 1 - cos ψ =
prepotentialSG2 ψ` (Eq. (28), line 323): `(-tanh(x - a₁), 2π - phiAKK (x - a₁) a₂)` solves
`φ' + (1 - φ^2) = 0`, `ψ' = φ(1 - cos ψ)`, both static EL eqs., has reversed chirality (maximum
at `x = a₁`), constant topological energy `4 / 3`, and converges uniformly and in `L²` to `0` as
`a₂ → -∞`. -/
theorem twoScalarChiral_sG2_antikink_twoParam_family (a₁ a₂ : ℝ) :
    let φ : ℝ → ℝ := fun x ↦ -Real.tanh (x - a₁)
    let ψ : ℝ → ℝ := fun x ↦ 2 * Real.pi - phiAKK (x - a₁) a₂
    (∀ x : ℝ, HasDerivAt φ (-(1 - φ x ^ 2)) x) ∧
      (∀ x : ℝ, HasDerivAt ψ (φ x * (1 - Real.cos (ψ x))) x) ∧
      (∀ x : ℝ, twoScalarChiralELPhi prepotentialSG2 0 (deriv (deriv φ) x) (φ x) (ψ x)
        (deriv ψ x) = 0) ∧
      (∀ x : ℝ, twoScalarChiralELPsi prepotentialSG2 Real.sin 0 (deriv (deriv ψ) x) (φ x)
        (deriv φ x) (ψ x) = 0) ∧
      (MonotoneOn ψ (Iic a₁) ∧ AntitoneOn ψ (Ici a₁) ∧ ∀ x : ℝ, ψ x ≤ ψ a₁) ∧
      (∫ x : ℝ, twoScalarChiralEnergyDensity prepotentialSG2 (φ x) (deriv φ x) (ψ x)
        (deriv ψ x)) = (4 / 3 : ℝ) ∧
      Tendsto (fun b : ℝ ↦ ⨆ x : ℝ, |(2 * Real.pi - phiAKK (x - a₁) b) - 0|) atBot (𝓝 0) ∧
      Tendsto (fun b : ℝ ↦ l2DistanceSq (fun x ↦ 2 * Real.pi - phiAKK (x - a₁) b) (fun _ ↦ 0))
        atBot (𝓝 0) := by
  intro φ ψ
  have hφ : ∀ x : ℝ, HasDerivAt φ (-(1 - φ x ^ 2)) x := fun x ↦ by
    convert (hasDerivAt_tanh_sub a₁ x).neg using 1
    dsimp [φ]; ring
  have hψ_base : ∀ x : ℝ, HasDerivAt (fun y ↦ phiAKK (y - a₁) a₂)
      (Real.tanh (x - a₁) * prepotentialSG2 (phiAKK (x - a₁) a₂)) x := fun x ↦ by
    have hd := (hasDerivAt_phiAKK_x_prepotential (x - a₁) a₂).comp x
      ((hasDerivAt_id x).sub_const a₁)
    rwa [mul_one] at hd
  have hcos_eq : ∀ x : ℝ, 1 - Real.cos (ψ x) = 1 - Real.cos (phiAKK (x - a₁) a₂) := fun x ↦ by
    dsimp [ψ]
    rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    ring
  have hψ : ∀ x : ℝ, HasDerivAt ψ (φ x * prepotentialSG2 (ψ x)) x := fun x ↦ by
    convert (hasDerivAt_const x (2 * Real.pi)).sub (hψ_base x) using 1
    simp only [prepotentialSG2_apply, hcos_eq x, φ]
    ring
  have hE_eq : (fun x : ℝ ↦ twoScalarChiralEnergyDensity prepotentialSG2 (φ x) (deriv φ x)
      (ψ x) (deriv ψ x)) = fun x ↦ -(1 : ℝ) * (1 - φ x ^ 2) * deriv φ x := funext fun x ↦ by
    simpa using (twoScalarChiral_bogomolnyi_pointwise_eq_iff prepotentialSG2
      (s := 1) (by norm_num) (φ x) (deriv φ x) (ψ x) (deriv ψ x)).mpr
      ⟨by rw [(hφ x).deriv]; ring, (hψ x).deriv⟩
  have hT_eq : (fun x : ℝ ↦ -(1 : ℝ) * (1 - φ x ^ 2) * deriv φ x) =
      fun x ↦ (1 / Real.cosh (x - a₁) ^ 2) ^ 2 := funext fun x ↦ by
    rw [(hφ x).deriv, show 1 - φ x ^ 2 = 1 - Real.tanh (x - a₁) ^ 2 by dsimp [φ]; ring,
      Real.one_sub_tanh_sq (x - a₁)]
    ring
  have hT_int : Integrable (fun x : ℝ ↦ -(1 : ℝ) * (1 - φ x ^ 2) * deriv φ x) :=
    (integrable_inv_cosh_sq_sq a₁).congr (Eventually.of_forall fun x ↦ (congrFun hT_eq x).symm)
  have hE_val : (∫ x : ℝ, twoScalarChiralEnergyDensity prepotentialSG2 (φ x) (deriv φ x)
      (ψ x) (deriv ψ x)) = (4 / 3 : ℝ) := by
    have hbot : Tendsto φ atBot (𝓝 (1 : ℝ)) := by
      simpa [φ, sub_eq_add_neg, Function.comp_def] using (Real.tendsto_tanh_atBot.comp
        (tendsto_id.atBot_add (tendsto_const_nhds (x := -a₁)))).neg
    have htop : Tendsto φ atTop (𝓝 (-1 : ℝ)) := by
      simpa [φ, sub_eq_add_neg, Function.comp_def] using (Real.tendsto_tanh_atTop.comp
        (tendsto_id.atTop_add (tendsto_const_nhds (x := -a₁)))).neg
    have htop_int := twoScalarChiral_topological_integral_eq (s := 1)
      (fun x ↦ (hφ x).deriv ▸ hφ x) hbot htop hT_int
    rw [hE_eq, htop_int]
    norm_num
  have hmono_base := twoScalarChiral_psi_monotone_of_nonneg a₁ prepotentialSG2_nonneg hψ_base
  refine ⟨hφ, fun x ↦ by simpa only [prepotentialSG2_apply] using hψ x,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPhi (W := prepotentialSG2) (φ := φ)
      (φx := deriv φ) (ψ := ψ) (ψx := deriv ψ) (s := 1) (x := x) (by norm_num)
      (Eventually.of_forall fun y ↦ ⟨(hφ y).deriv ▸ hφ y, by rw [(hφ y).deriv]; ring⟩)
      (by rw [(hψ x).deriv])).2,
    fun x ↦ (twoScalarChiral_bogomolnyi_solves_ELPsi (W := prepotentialSG2) (W' := Real.sin)
      (hφ := (hφ x).deriv ▸ hφ x) (hW := hasDerivAt_prepotentialSG2 (ψ x))
      (hbogψ := Eventually.of_forall fun y ↦ ⟨(hψ y).deriv ▸ hψ y, (hψ y).deriv⟩)).2.2,
    ⟨fun x hx y hy hxy ↦ by linarith [hmono_base.1 hx hy hxy],
      fun x hx y hy hxy ↦ by linarith [hmono_base.2.1 hx hy hxy],
      fun x ↦ by linarith [hmono_base.2.2 x]⟩,
    hE_val, ?_, ?_⟩
  · simp_rw [show ∀ b : ℝ, (⨆ x : ℝ, |(2 * Real.pi - phiAKK (x - a₁) b) - 0|) =
      ⨆ y : ℝ, |phiAKK y b - 2 * Real.pi| from fun b ↦ by
        simp only [sub_zero, abs_sub_comm (2 * Real.pi)]
        exact (Equiv.subRight a₁).iSup_congr fun _ ↦ rfl]
    exact tendsto_iSup_abs_phiAKK_sub_two_pi_atBot
  · simp_rw [show ∀ b : ℝ,
      l2DistanceSq (fun x ↦ 2 * Real.pi - phiAKK (x - a₁) b) (fun _ ↦ 0) =
        l2DistanceSq (fun y ↦ phiAKK y b) (fun _ ↦ 2 * Real.pi) from fun b ↦ by
        simp only [l2DistanceSq_apply, sub_zero]
        rw [show (fun x : ℝ ↦ (2 * Real.pi - phiAKK (x - a₁) b) ^ 2) =
            fun x ↦ (phiAKK (x - a₁) b - 2 * Real.pi) ^ 2 by funext x; ring]
        exact integral_sub_right_eq_self (fun y ↦ (phiAKK y b - 2 * Real.pi) ^ 2) a₁]
    exact tendsto_l2DistanceSq_phiAKK_two_pi_atBot

/-- Faithful 2-parameter injectivity of `(a₁, a₂) ↦ (tanh(· - a₁), phiAKK (· - a₁) a₂)`. -/
theorem twoScalarChiral_sG2_twoParam_injective :
    Function.Injective (fun p : ℝ × ℝ ↦
      (fun x ↦ Real.tanh (x - p.1), fun x ↦ phiAKK (x - p.1) p.2)) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ h
  have hφ := congrFun (congrArg Prod.fst h) a₁
  have hψ := congrFun (congrArg Prod.snd h) a₁
  simp only [sub_self, Real.tanh_zero] at hφ
  have hsub : a₁ - b₁ = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [Real.tanh_neg_iff.mpr hlt]
    · linarith [show 0 < Real.tanh (a₁ - b₁) by simpa using Real.tanh_lt_tanh_iff.mpr hgt]
  obtain rfl : a₁ = b₁ := sub_eq_zero.mp hsub
  simp only [sub_self] at hψ; exact Prod.ext rfl ((strictAnti_phiAKK_right 0).injective hψ)

end Papers.arxiv_2210_09068
