module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas J. Bridges, Daniel J. Ratliff,
   "Reappraisal of Whitham's 1967 theory for wave-mean flow interaction in shallow water",
   arXiv:2203.04033 (v1), https://arxiv.org/abs/2203.04033. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Averaged Lagrangian and Stokes Wave Reduction

Formalization of Section 2 (, lines 189–322) of
`r_W67_b_goode.tex` (`arXiv:2203.04033v1`), covering:

- Luke's variational Lagrangian density `lukeDensity` (`(\ref{luke-density})`),
- the traveling wave phase `wavePhase` (`(\ref{eta-def})`),
- the Fourier expansions `stokesSurface`, `stokesSurface3` (`(\ref{N-eta})`), and
  `harmonicPotential1`, `harmonicPotential`, `harmonicPotential3`, `fullVelocityPotential`
  (`(\ref{phi-exp})`),
- the pre-averaged Lagrangian reduction `lukeDensity_fourier_reduction` (`(\ref{L-before-avg})`),
- the phase-averaging operator `phaseAvg` (`(\ref{f-avg})`), trigonometric orthogonality
  relations on `[0, 2π]`, and the averaged surface potential energy
  `phaseAvg_surface_potential_energy` (`(\ref{Lbar})`),
- the linear harmonic kinetic energy average `linear_harmonic_kinetic_avg` and velocity-potential
  elimination `linear_harmonic_lagrangian_reduction`,
- Whitham's reduced Lagrangian `whithamReducedLagrangian` (`(\ref{eqn-25-w67})`), the wave energy
  density `waveEnergyDensity` (`(\ref{E-def})`), the printed and classical Stokes coefficients
  `stokesD0` and `stokesD0Stokes` (`(\ref{D0-def})`), the small-mean-flow averaged Lagrangian
  `averagedLagrangian` (`(\ref{reduced-lagr})`), and the first-order `b`-expansion coefficient
  `whithamReducedLagrangian_linear_b_coeff`.

All results are proved under standard Lean axioms.

Source discrepancies: At `(\ref{D0-def})` (line 297), `D₀` is printed with denominator `9 T₁³`
rather than
the classical Whitham (1967) denominator `8 T₁³` (`stokesD0Stokes`) used downstream in Sections 4.1
and 6; formalized in `stokesD0_ne_stokesD0Stokes` and `stokesD0_tex_erratum`.
-/

public section

namespace Papers.arxiv_2203_04033

noncomputable section

open scoped BigOperators

/-! ### Luke's Lagrangian Density and Wave Expansions -/

/-- Luke's variational Lagrangian density `L(η, φ, g, h₀, x, t)` in two space dimensions and time
(`(\ref{luke-density})`, line 202 of `r_W67_b_goode.tex`). -/
def lukeDensity (η : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ)
    (g h₀ x t : ℝ) : ℝ :=
  ∫ y in (-h₀)..(η x t),
    (deriv (fun s ↦ φ x y s) t +
      (1 / 2 : ℝ) * (deriv (fun ξ ↦ φ ξ y t) x ^ 2 + deriv (fun ζ ↦ φ x ζ t) y ^ 2) +
      g * y)

theorem lukeDensity_def :
    lukeDensity = fun η φ g h₀ x t ↦
      ∫ y in (-h₀)..(η x t),
        (deriv (fun s ↦ φ x y s) t +
          (1 / 2 : ℝ) * (deriv (fun ξ ↦ φ ξ y t) x ^ 2 + deriv (fun ζ ↦ φ x ζ t) y ^ 2) +
          g * y) := by
  funext η φ g h₀ x t
  exact lukeDensity.eq_1 η φ g h₀ x t

@[simp]
theorem lukeDensity_apply (η : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ → ℝ) (g h₀ x t : ℝ) :
    lukeDensity η φ g h₀ x t =
      ∫ y in (-h₀)..(η x t),
        (deriv (fun s ↦ φ x y s) t +
          (1 / 2 : ℝ) * (deriv (fun ξ ↦ φ ξ y t) x ^ 2 + deriv (fun ζ ↦ φ x ζ t) y ^ 2) +
          g * y) :=
  lukeDensity.eq_1 η φ g h₀ x t

/-- Traveling wave phase `θ = k x - ω t` (`(\ref{eta-def})`, line 222 of `r_W67_b_goode.tex`). -/
def wavePhase (k ω x t : ℝ) : ℝ :=
  k * x - ω * t

theorem wavePhase_def : wavePhase = fun k ω x t ↦ k * x - ω * t := by
  funext k ω x t
  exact wavePhase.eq_1 k ω x t

@[simp]
theorem wavePhase_apply (k ω x t : ℝ) : wavePhase k ω x t = k * x - ω * t :=
  wavePhase.eq_1 k ω x t

/-- General `M`-harmonic partial Fourier sum for the free surface elevation
`N(θ) = b + ∑_{m=1}^M a_m cos(m θ)` (`(\ref{N-eta})`, line 216 of `r_W67_b_goode.tex`). -/
def stokesSurface (M : ℕ) (b : ℝ) (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  b + ∑ m ∈ Finset.Icc 1 M, a m * Real.cos ((m : ℝ) * θ)

theorem stokesSurface_def :
    stokesSurface = fun (M : ℕ) b a θ ↦
      b + ∑ m ∈ Finset.Icc 1 M, a m * Real.cos ((m : ℝ) * θ) := by
  funext M b a θ
  exact stokesSurface.eq_1 M b a θ

@[simp]
theorem stokesSurface_apply (M : ℕ) (b : ℝ) (a : ℕ → ℝ) (θ : ℝ) :
    stokesSurface M b a θ = b + ∑ m ∈ Finset.Icc 1 M, a m * Real.cos ((m : ℝ) * θ) :=
  stokesSurface.eq_1 M b a θ

/-- Third-order Stokes free-surface expansion `N(θ) = b + a cos θ + a₂ cos(2θ) + a₃ cos(3θ)`
(`(\ref{N-eta})`, lines 216 & 243 of `r_W67_b_goode.tex`). -/
def stokesSurface3 (b a a₂ a₃ θ : ℝ) : ℝ :=
  b + a * Real.cos θ + a₂ * Real.cos (2 * θ) + a₃ * Real.cos (3 * θ)

theorem stokesSurface3_def :
    stokesSurface3 = fun b a a₂ a₃ θ ↦
      b + a * Real.cos θ + a₂ * Real.cos (2 * θ) + a₃ * Real.cos (3 * θ) := by
  funext b a a₂ a₃ θ
  exact stokesSurface3.eq_1 b a a₂ a₃ θ

@[simp]
theorem stokesSurface3_apply (b a a₂ a₃ θ : ℝ) :
    stokesSurface3 b a a₂ a₃ θ =
      b + a * Real.cos θ + a₂ * Real.cos (2 * θ) + a₃ * Real.cos (3 * θ) :=
  stokesSurface3.eq_1 b a a₂ a₃ θ

theorem stokesSurface_three_eq (b : ℝ) (a : ℕ → ℝ) (θ : ℝ) :
    stokesSurface 3 b a θ = stokesSurface3 b (a 1) (a 2) (a 3) θ := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  simp [stokesSurface, stokesSurface3, hIcc]
  ring

/-- First-harmonic oscillatory velocity potential
`φ̂₁(A₁, k, h₀, θ, y) = A₁ cosh(k(h₀ + y)) sin θ` (`(\ref{phi-exp})`, line 249 of
`r_W67_b_goode.tex`). -/
def harmonicPotential1 (A₁ k h₀ θ y : ℝ) : ℝ :=
  A₁ * Real.cosh (k * (h₀ + y)) * Real.sin θ

theorem harmonicPotential1_def :
    harmonicPotential1 = fun A₁ k h₀ θ y ↦ A₁ * Real.cosh (k * (h₀ + y)) * Real.sin θ := by
  funext A₁ k h₀ θ y
  exact harmonicPotential1.eq_1 A₁ k h₀ θ y

@[simp]
theorem harmonicPotential1_apply (A₁ k h₀ θ y : ℝ) :
    harmonicPotential1 A₁ k h₀ θ y = A₁ * Real.cosh (k * (h₀ + y)) * Real.sin θ :=
  harmonicPotential1.eq_1 A₁ k h₀ θ y

/-- General `M`-harmonic oscillatory velocity potential
`φ̂(θ, y) = ∑_{m=1}^M (A_m / m) cosh(m k (h₀ + y)) sin(m θ)` (`(\ref{phi-exp})`, line 230 of
`r_W67_b_goode.tex`). -/
def harmonicPotential (M : ℕ) (A : ℕ → ℝ) (k h₀ θ y : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M,
    (A m / (m : ℝ)) * Real.cosh ((m : ℝ) * k * (h₀ + y)) * Real.sin ((m : ℝ) * θ)

theorem harmonicPotential_def :
    harmonicPotential = fun (M : ℕ) A k h₀ θ y ↦
      ∑ m ∈ Finset.Icc 1 M,
        (A m / (m : ℝ)) * Real.cosh ((m : ℝ) * k * (h₀ + y)) * Real.sin ((m : ℝ) * θ) := by
  funext M A k h₀ θ y
  exact harmonicPotential.eq_1 M A k h₀ θ y

@[simp]
theorem harmonicPotential_apply (M : ℕ) (A : ℕ → ℝ) (k h₀ θ y : ℝ) :
    harmonicPotential M A k h₀ θ y =
      ∑ m ∈ Finset.Icc 1 M,
        (A m / (m : ℝ)) * Real.cosh ((m : ℝ) * k * (h₀ + y)) * Real.sin ((m : ℝ) * θ) :=
  harmonicPotential.eq_1 M A k h₀ θ y

/-- Third-order oscillatory velocity potential
`A₁ cosh(k(h₀+y)) sin θ + (1/2) A₂ cosh(2k(h₀+y)) sin(2θ) + (1/3) A₃ cosh(3k(h₀+y)) sin(3θ)`
(`(\ref{phi-exp})`, lines 249–254 of `r_W67_b_goode.tex`). -/
def harmonicPotential3 (A₁ A₂ A₃ k h₀ θ y : ℝ) : ℝ :=
  A₁ * Real.cosh (k * (h₀ + y)) * Real.sin θ +
    (1 / 2 : ℝ) * A₂ * Real.cosh (2 * k * (h₀ + y)) * Real.sin (2 * θ) +
    (1 / 3 : ℝ) * A₃ * Real.cosh (3 * k * (h₀ + y)) * Real.sin (3 * θ)

theorem harmonicPotential3_def :
    harmonicPotential3 = fun A₁ A₂ A₃ k h₀ θ y ↦
      A₁ * Real.cosh (k * (h₀ + y)) * Real.sin θ +
        (1 / 2 : ℝ) * A₂ * Real.cosh (2 * k * (h₀ + y)) * Real.sin (2 * θ) +
        (1 / 3 : ℝ) * A₃ * Real.cosh (3 * k * (h₀ + y)) * Real.sin (3 * θ) := by
  funext A₁ A₂ A₃ k h₀ θ y
  exact harmonicPotential3.eq_1 A₁ A₂ A₃ k h₀ θ y

@[simp]
theorem harmonicPotential3_apply (A₁ A₂ A₃ k h₀ θ y : ℝ) :
    harmonicPotential3 A₁ A₂ A₃ k h₀ θ y =
      A₁ * Real.cosh (k * (h₀ + y)) * Real.sin θ +
        (1 / 2 : ℝ) * A₂ * Real.cosh (2 * k * (h₀ + y)) * Real.sin (2 * θ) +
        (1 / 3 : ℝ) * A₃ * Real.cosh (3 * k * (h₀ + y)) * Real.sin (3 * θ) :=
  harmonicPotential3.eq_1 A₁ A₂ A₃ k h₀ θ y

theorem harmonicPotential_three_eq (A : ℕ → ℝ) (k h₀ θ y : ℝ) :
    harmonicPotential 3 A k h₀ θ y = harmonicPotential3 (A 1) (A 2) (A 3) k h₀ θ y := by
  have hIcc : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
  simp [harmonicPotential, harmonicPotential3, hIcc]
  ring

/-- Full velocity potential `φ(x, y, t) = u x - γ t + φ̂(k x - ω t, y)` combining mean flow and
periodic wave motion (`(\ref{phi-exp})`, line 230 of `r_W67_b_goode.tex`). -/
def fullVelocityPotential (u γ k ω : ℝ) (φHat : ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  u * x - γ * t + φHat (wavePhase k ω x t) y

theorem fullVelocityPotential_def :
    fullVelocityPotential = fun u γ k ω φHat x y t ↦
      u * x - γ * t + φHat (wavePhase k ω x t) y := by
  funext u γ k ω φHat x y t
  exact fullVelocityPotential.eq_1 u γ k ω φHat x y t

@[simp]
theorem fullVelocityPotential_apply (u γ k ω : ℝ) (φHat : ℝ → ℝ → ℝ) (x y t : ℝ) :
    fullVelocityPotential u γ k ω φHat x y t =
      u * x - γ * t + φHat (wavePhase k ω x t) y :=
  fullVelocityPotential.eq_1 u γ k ω φHat x y t

/-! ### Substitution into Luke's Lagrangian Density (`(\ref{L-before-avg})`) -/

private theorem deriv_t_fullVelocityPotential {u γ k ω x y t : ℝ} {φHat : ℝ → ℝ → ℝ}
    (hθ : DifferentiableAt ℝ (fun s ↦ φHat s y) (wavePhase k ω x t)) :
    deriv (fun s ↦ fullVelocityPotential u γ k ω φHat x y s) t =
      -γ - ω * deriv (fun s ↦ φHat s y) (wavePhase k ω x t) := by
  have hlin : HasDerivAt (fun s ↦ k * x - ω * s) (-ω) t := by
    have h0 := (hasDerivAt_const t (k * x)).fun_sub ((hasDerivAt_id t).const_mul ω)
    simpa [sub_zero, zero_sub] using h0
  have hcomp : HasDerivAt (fun s ↦ φHat (k * x - ω * s) y)
      (deriv (fun s ↦ φHat s y) (wavePhase k ω x t) * (-ω)) t := by
    change HasDerivAt ((fun s ↦ φHat s y) ∘ fun s ↦ k * x - ω * s) _ t
    exact HasDerivAt.comp t hθ.hasDerivAt hlin
  have hmean : HasDerivAt (fun s ↦ u * x - γ * s) (-γ) t := by
    have h0 := (hasDerivAt_const t (u * x)).fun_sub ((hasDerivAt_id t).const_mul γ)
    simpa [sub_zero, zero_sub] using h0
  have htot : HasDerivAt (fun s ↦ fullVelocityPotential u γ k ω φHat x y s)
      (-γ + deriv (fun s ↦ φHat s y) (wavePhase k ω x t) * (-ω)) t := by
    simpa only [fullVelocityPotential_apply, wavePhase_apply] using hmean.fun_add hcomp
  rw [htot.deriv]
  ring

private theorem deriv_x_fullVelocityPotential {u γ k ω x y t : ℝ} {φHat : ℝ → ℝ → ℝ}
    (hθ : DifferentiableAt ℝ (fun s ↦ φHat s y) (wavePhase k ω x t)) :
    deriv (fun ξ ↦ fullVelocityPotential u γ k ω φHat ξ y t) x =
      u + k * deriv (fun s ↦ φHat s y) (wavePhase k ω x t) := by
  have hlin : HasDerivAt (fun ξ ↦ k * ξ - ω * t) k x := by
    have h0 := ((hasDerivAt_id x).const_mul k).fun_sub (hasDerivAt_const x (ω * t))
    simpa using h0
  have hcomp : HasDerivAt (fun ξ ↦ φHat (k * ξ - ω * t) y)
      (deriv (fun s ↦ φHat s y) (wavePhase k ω x t) * k) x := by
    change HasDerivAt ((fun s ↦ φHat s y) ∘ fun ξ ↦ k * ξ - ω * t) _ x
    exact HasDerivAt.comp x hθ.hasDerivAt hlin
  have hmean : HasDerivAt (fun ξ ↦ u * ξ - γ * t) u x := by
    have h0 := ((hasDerivAt_id x).const_mul u).fun_sub (hasDerivAt_const x (γ * t))
    simpa using h0
  have htot : HasDerivAt (fun ξ ↦ fullVelocityPotential u γ k ω φHat ξ y t)
      (u + deriv (fun s ↦ φHat s y) (wavePhase k ω x t) * k) x := by
    simpa only [fullVelocityPotential_apply, wavePhase_apply] using hmean.fun_add hcomp
  rw [htot.deriv]
  ring

private theorem deriv_y_fullVelocityPotential {u γ k ω x y t : ℝ} {φHat : ℝ → ℝ → ℝ}
    (hy : DifferentiableAt ℝ (fun ζ ↦ φHat (wavePhase k ω x t) ζ) y) :
    deriv (fun ζ ↦ fullVelocityPotential u γ k ω φHat x ζ t) y =
      deriv (fun ζ ↦ φHat (wavePhase k ω x t) ζ) y := by
  have htot : HasDerivAt (fun ζ ↦ fullVelocityPotential u γ k ω φHat x ζ t)
      (deriv (fun ζ ↦ φHat (wavePhase k ω x t) ζ) y) y := by
    simpa only [fullVelocityPotential_apply] using hy.hasDerivAt.const_add (u * x - γ * t)
  exact htot.deriv

/-- Pre-averaged reduction of Luke's Lagrangian density under the traveling-wave ansatz
`η(x, t) = N(k x - ω t)` and `φ(x, y, t) = u x - γ t + φ̂(k x - ω t, y)`
(`(\ref{L-before-avg})`, line 236 of `r_W67_b_goode.tex`). -/
theorem lukeDensity_fourier_reduction {N : ℝ → ℝ} {φHat : ℝ → ℝ → ℝ}
    {u γ k ω g h₀ x t : ℝ}
    (hdiffθ : ∀ y ∈ Set.uIcc (-h₀) (N (wavePhase k ω x t)),
      DifferentiableAt ℝ (fun s ↦ φHat s y) (wavePhase k ω x t))
    (hdiffy : ∀ y ∈ Set.uIcc (-h₀) (N (wavePhase k ω x t)),
      DifferentiableAt ℝ (fun ζ ↦ φHat (wavePhase k ω x t) ζ) y)
    (hintθ : IntervalIntegrable
      (fun y ↦ deriv (fun s ↦ φHat s y) (wavePhase k ω x t))
      MeasureTheory.volume (-h₀) (N (wavePhase k ω x t)))
    (hintkin : IntervalIntegrable
      (fun y ↦ (1 / 2 : ℝ) * k ^ 2 * deriv (fun s ↦ φHat s y) (wavePhase k ω x t) ^ 2 +
        (1 / 2 : ℝ) * deriv (fun ζ ↦ φHat (wavePhase k ω x t) ζ) y ^ 2)
      MeasureTheory.volume (-h₀) (N (wavePhase k ω x t))) :
    lukeDensity (fun x' t' ↦ N (wavePhase k ω x' t'))
      (fullVelocityPotential u γ k ω φHat) g h₀ x t =
      ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + N (wavePhase k ω x t)) +
        (1 / 2 : ℝ) * g * (N (wavePhase k ω x t) ^ 2 - h₀ ^ 2) -
        (ω - u * k) *
          (∫ y in (-h₀)..(N (wavePhase k ω x t)),
            deriv (fun s ↦ φHat s y) (wavePhase k ω x t)) +
        ∫ y in (-h₀)..(N (wavePhase k ω x t)),
          ((1 / 2 : ℝ) * k ^ 2 * deriv (fun s ↦ φHat s y) (wavePhase k ω x t) ^ 2 +
            (1 / 2 : ℝ) * deriv (fun ζ ↦ φHat (wavePhase k ω x t) ζ) y ^ 2) := by
  set θ := wavePhase k ω x t
  set bnd := N θ
  have hcongr :
      lukeDensity (fun x' t' ↦ N (wavePhase k ω x' t'))
        (fullVelocityPotential u γ k ω φHat) g h₀ x t =
      ∫ y in (-h₀)..bnd,
        ((((1 / 2 : ℝ) * u ^ 2 - γ) + g * y) +
          (-(ω - u * k) * deriv (fun s ↦ φHat s y) θ) +
          ((1 / 2 : ℝ) * k ^ 2 * deriv (fun s ↦ φHat s y) θ ^ 2 +
            (1 / 2 : ℝ) * deriv (fun ζ ↦ φHat θ ζ) y ^ 2)) := by
    rw [lukeDensity_apply]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [deriv_t_fullVelocityPotential (hdiffθ y hy),
      deriv_x_fullVelocityPotential (hdiffθ y hy),
      deriv_y_fullVelocityPotential (hdiffy y hy)]
    ring
  rw [hcongr]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 2 : ℝ) * u ^ 2 - γ)
      MeasureTheory.volume (-h₀) bnd := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun y : ℝ ↦ g * y)
      MeasureTheory.volume (-h₀) bnd := (continuous_const.mul continuous_id').intervalIntegrable _ _
  have hint3 : IntervalIntegrable
      (fun y ↦ -(ω - u * k) * deriv (fun s ↦ φHat s y) θ)
      MeasureTheory.volume (-h₀) bnd := hintθ.const_mul _
  have hi_sum1 :
      ∫ y in (-h₀)..bnd, ((1 / 2 : ℝ) * u ^ 2 - γ) =
        ((1 / 2 : ℝ) * u ^ 2 - γ) * (bnd - (-h₀)) := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hi_sum2 : ∫ y in (-h₀)..bnd, g * y = g * ((bnd ^ 2 - (-h₀) ^ 2) / 2) := by
    rw [intervalIntegral.integral_const_mul, integral_id]
  have hi_sum3 :
      ∫ y in (-h₀)..bnd, (-(ω - u * k) * deriv (fun s ↦ φHat s y) θ) =
        -(ω - u * k) * ∫ y in (-h₀)..bnd, deriv (fun s ↦ φHat s y) θ :=
    intervalIntegral.integral_const_mul _ _
  rw [intervalIntegral.integral_add ((hint1.add hint2).add hint3) hintkin,
    intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2,
    hi_sum1, hi_sum2, hi_sum3]
  ring

/-! ### Phase-Averaging Operator and Trigonometric Orthogonality -/

/-- Phase-averaging operator `f̄ = (1 / 2π) ∫_0^{2π} f(θ) dθ` (`(\ref{f-avg})`, line 260 of
`r_W67_b_goode.tex`). -/
def phaseAvg (f : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ

theorem phaseAvg_def :
    phaseAvg = fun f ↦ (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  funext f
  exact phaseAvg.eq_1 f

@[simp]
theorem phaseAvg_apply (f : ℝ → ℝ) :
    phaseAvg f = (1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ :=
  phaseAvg.eq_1 f

private theorem phaseAvg_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f MeasureTheory.volume 0 (2 * Real.pi))
    (hg : IntervalIntegrable g MeasureTheory.volume 0 (2 * Real.pi)) :
    phaseAvg (fun θ ↦ f θ + g θ) = phaseAvg f + phaseAvg g := by
  simp only [phaseAvg_apply]
  rw [intervalIntegral.integral_add hf hg, mul_add]

private theorem phaseAvg_const_mul (c : ℝ) (f : ℝ → ℝ) :
    phaseAvg (fun θ ↦ c * f θ) = c * phaseAvg f := by
  simp only [phaseAvg_apply]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- The phase average of a constant function is that constant. -/
theorem phaseAvg_const (c : ℝ) : phaseAvg (fun _ ↦ c) = c := by
  simp only [phaseAvg_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- For every nonzero natural harmonic `n ≠ 0`, `cos(n θ)` has zero phase average on `[0, 2π]`. -/
theorem phaseAvg_cos_nat (n : ℕ) (hn : n ≠ 0) :
    phaseAvg (fun θ ↦ Real.cos ((n : ℝ) * θ)) = 0 := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * s) / (n : ℝ)) (Real.cos ((n : ℝ) * θ)) θ := by
    intro θ _
    have hmul : HasDerivAt (fun s ↦ (n : ℝ) * s) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    have hsin : HasDerivAt (fun s ↦ Real.sin ((n : ℝ) * s))
        (Real.cos ((n : ℝ) * θ) * (n : ℝ)) θ := by
      change HasDerivAt (Real.sin ∘ fun s ↦ (n : ℝ) * s) _ θ
      exact HasDerivAt.comp θ (Real.hasDerivAt_sin ((n : ℝ) * θ)) hmul
    convert hsin.div_const (n : ℝ) using 1
    field_simp [hn_real]
  have hint : IntervalIntegrable (fun θ ↦ Real.cos ((n : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  simp only [phaseAvg_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pi : (n : ℝ) * (2 * Real.pi) = ((2 * n : ℕ) : ℝ) * Real.pi := by push_cast; ring
  have hsin2 : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    rw [h2pi]
    exact Real.sin_nat_mul_pi (2 * n)
  simp [hsin2]

/-- For every nonzero natural harmonic `n ≠ 0`, `sin(n θ)` has zero phase average on `[0, 2π]`. -/
theorem phaseAvg_sin_nat (n : ℕ) (hn : n ≠ 0) :
    phaseAvg (fun θ ↦ Real.sin ((n : ℝ) * θ)) = 0 := by
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ -Real.cos ((n : ℝ) * s) / (n : ℝ)) (Real.sin ((n : ℝ) * θ)) θ := by
    intro θ _
    have hmul : HasDerivAt (fun s ↦ (n : ℝ) * s) (n : ℝ) θ := by
      simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
    have hcos : HasDerivAt (fun s ↦ Real.cos ((n : ℝ) * s))
        (-Real.sin ((n : ℝ) * θ) * (n : ℝ)) θ := by
      change HasDerivAt (Real.cos ∘ fun s ↦ (n : ℝ) * s) _ θ
      exact HasDerivAt.comp θ (Real.hasDerivAt_cos ((n : ℝ) * θ)) hmul
    convert (hcos.fun_neg).div_const (n : ℝ) using 1
    field_simp [hn_real]
  have hint : IntervalIntegrable (fun θ ↦ Real.sin ((n : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  simp only [phaseAvg_apply]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [Real.cos_nat_mul_two_pi]

/-- For every nonzero natural harmonic `n ≠ 0`, `cos(n θ)^2` has phase average `1 / 2`. -/
theorem phaseAvg_cos_sq (n : ℕ) (hn : n ≠ 0) :
    phaseAvg (fun θ ↦ Real.cos ((n : ℝ) * θ) ^ 2) = 1 / 2 := by
  have hid : (fun θ ↦ Real.cos ((n : ℝ) * θ) ^ 2) =
      (fun θ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos (((2 * n : ℕ) : ℝ) * θ)) := by
    ext θ
    have h2 : (((2 * n : ℕ) : ℝ) * θ) = 2 * ((n : ℝ) * θ) := by push_cast; ring
    rw [h2, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
    linarith
  have hint : IntervalIntegrable (fun θ ↦ Real.cos (((2 * n : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  rw [hid, phaseAvg_add intervalIntegrable_const (hint.const_mul _),
    phaseAvg_const, phaseAvg_const_mul, phaseAvg_cos_nat (2 * n) (by omega)]
  ring

/-- For every nonzero natural harmonic `n ≠ 0`, `sin(n θ)^2` has phase average `1 / 2`. -/
theorem phaseAvg_sin_sq (n : ℕ) (hn : n ≠ 0) :
    phaseAvg (fun θ ↦ Real.sin ((n : ℝ) * θ) ^ 2) = 1 / 2 := by
  have hid : (fun θ ↦ Real.sin ((n : ℝ) * θ) ^ 2) =
      (fun θ ↦ (1 / 2 : ℝ) + (-(1 / 2 : ℝ)) * Real.cos (((2 * n : ℕ) : ℝ) * θ)) := by
    ext θ
    have h2 : (((2 * n : ℕ) : ℝ) * θ) = 2 * ((n : ℝ) * θ) := by push_cast; ring
    rw [h2, Real.cos_two_mul]
    have hsc := Real.sin_sq_add_cos_sq ((n : ℝ) * θ)
    linarith
  have hint : IntervalIntegrable (fun θ ↦ Real.cos (((2 * n : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  rw [hid, phaseAvg_add intervalIntegrable_const (hint.const_mul _),
    phaseAvg_const, phaseAvg_const_mul, phaseAvg_cos_nat (2 * n) (by omega)]
  ring

private theorem phaseAvg_cos_mul_cos_of_lt {m n : ℕ} (hmn : m < n) :
    phaseAvg (fun θ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) = 0 := by
  have hid : (fun θ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) =
      (fun θ ↦ (1 / 2 : ℝ) * Real.cos (((n + m : ℕ) : ℝ) * θ) +
        (1 / 2 : ℝ) * Real.cos (((n - m : ℕ) : ℝ) * θ)) := by
    ext θ
    have hadd : (((n + m : ℕ) : ℝ) * θ) = (n : ℝ) * θ + (m : ℝ) * θ := by push_cast; ring
    have hsub : (((n - m : ℕ) : ℝ) * θ) = (n : ℝ) * θ - (m : ℝ) * θ := by
      rw [Nat.cast_sub (le_of_lt hmn)]
      ring
    rw [hadd, hsub, Real.cos_add, Real.cos_sub]
    ring
  have hint1 : IntervalIntegrable (fun θ ↦ Real.cos (((n + m : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ ↦ Real.cos (((n - m : ℕ) : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  rw [hid, phaseAvg_add (hint1.const_mul _) (hint2.const_mul _),
    phaseAvg_const_mul, phaseAvg_const_mul,
    phaseAvg_cos_nat (n + m) (by omega), phaseAvg_cos_nat (n - m) (by omega)]
  ring

/-- Distinct cosine harmonics `cos(m θ)` and `cos(n θ)` (`m ≠ n`) are orthogonal on `[0, 2π]`. -/
theorem phaseAvg_cos_mul_cos_of_ne {m n : ℕ} (hmn : m ≠ n) :
    phaseAvg (fun θ ↦ Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ)) = 0 := by
  rcases lt_trichotomy m n with hlt | heq | hgt
  · exact phaseAvg_cos_mul_cos_of_lt hlt
  · exact False.elim (hmn heq)
  · simpa only [mul_comm] using phaseAvg_cos_mul_cos_of_lt hgt

/-- Phase-averaged free-surface elevation `N̄₃ = b` (`(\ref{Lbar})`, line 267 of
`r_W67_b_goode.tex`). -/
theorem phaseAvg_stokesSurface3 (b a a₂ a₃ : ℝ) :
    phaseAvg (stokesSurface3 b a a₂ a₃) = b := by
  have hc1 : IntervalIntegrable (fun θ ↦ Real.cos ((1 : ℕ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  have hc2 : IntervalIntegrable (fun θ ↦ Real.cos ((2 : ℕ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  have hc3 : IntervalIntegrable (fun θ ↦ Real.cos ((3 : ℕ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  have hfn : stokesSurface3 b a a₂ a₃ =
      fun θ ↦ b + a * Real.cos ((1 : ℕ) * θ) + a₂ * Real.cos ((2 : ℕ) * θ) +
        a₃ * Real.cos ((3 : ℕ) * θ) := by
    ext θ
    simp [stokesSurface3]
  rw [hfn, phaseAvg_add ((intervalIntegrable_const.add (hc1.const_mul _)).add (hc2.const_mul _))
      (hc3.const_mul _),
    phaseAvg_add (intervalIntegrable_const.add (hc1.const_mul _)) (hc2.const_mul _),
    phaseAvg_add intervalIntegrable_const (hc1.const_mul _),
    phaseAvg_const, phaseAvg_const_mul, phaseAvg_const_mul, phaseAvg_const_mul,
    phaseAvg_cos_nat 1 (by decide), phaseAvg_cos_nat 2 (by decide),
    phaseAvg_cos_nat 3 (by decide)]
  ring

/-- Phase-averaged gravitational potential energy `(1/2) g N₃(θ)^2` of the third-order Stokes
surface (`(\ref{Lbar})`, line 268 of `r_W67_b_goode.tex`):
`overline{(1/2) g N₃(θ)^2} = (1/2) g b^2 + (1/4) g (a^2 + a₂^2 + a₃^2)`. -/
theorem phaseAvg_surface_potential_energy (g b a a₂ a₃ : ℝ) :
    phaseAvg (fun θ ↦ (1 / 2 : ℝ) * g * stokesSurface3 b a a₂ a₃ θ ^ 2) =
      (1 / 2 : ℝ) * g * b ^ 2 + (1 / 4 : ℝ) * g * (a ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
  have hint_cos (k : ℕ) : IntervalIntegrable (fun θ ↦ Real.cos ((k : ℝ) * θ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id')).intervalIntegrable _ _
  have hint_cos_sq (k : ℕ) : IntervalIntegrable (fun θ ↦ Real.cos ((k : ℝ) * θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).pow 2).intervalIntegrable _ _
  have hint_cos_mul (j k : ℕ) :
      IntervalIntegrable (fun θ ↦ Real.cos ((j : ℝ) * θ) * Real.cos ((k : ℝ) * θ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id'))).intervalIntegrable _ _
  have hexp : (fun θ ↦ (1 / 2 : ℝ) * g * stokesSurface3 b a a₂ a₃ θ ^ 2) =
      (fun θ ↦
        ((((1 / 2 : ℝ) * g * b ^ 2 +
          ((1 / 2 : ℝ) * g * a ^ 2) * Real.cos ((1 : ℕ) * θ) ^ 2) +
          ((1 / 2 : ℝ) * g * a₂ ^ 2) * Real.cos ((2 : ℕ) * θ) ^ 2 +
          ((1 / 2 : ℝ) * g * a₃ ^ 2) * Real.cos ((3 : ℕ) * θ) ^ 2) +
          ((g * b * a) * Real.cos ((1 : ℕ) * θ) +
          (g * b * a₂) * Real.cos ((2 : ℕ) * θ) +
          (g * b * a₃) * Real.cos ((3 : ℕ) * θ))) +
          ((g * a * a₂) * (Real.cos ((1 : ℕ) * θ) * Real.cos ((2 : ℕ) * θ)) +
          (g * a * a₃) * (Real.cos ((1 : ℕ) * θ) * Real.cos ((3 : ℕ) * θ)) +
          (g * a₂ * a₃) * (Real.cos ((2 : ℕ) * θ) * Real.cos ((3 : ℕ) * θ)))) := by
    ext θ
    simp only [stokesSurface3_apply, Nat.cast_one, one_mul, Nat.cast_ofNat]
    ring
  have hi_diag : IntervalIntegrable (fun θ ↦
      (((1 / 2 : ℝ) * g * b ^ 2 +
        ((1 / 2 : ℝ) * g * a ^ 2) * Real.cos ((1 : ℕ) * θ) ^ 2) +
        ((1 / 2 : ℝ) * g * a₂ ^ 2) * Real.cos ((2 : ℕ) * θ) ^ 2 +
        ((1 / 2 : ℝ) * g * a₃ ^ 2) * Real.cos ((3 : ℕ) * θ) ^ 2))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((intervalIntegrable_const.add ((hint_cos_sq 1).const_mul _)).add
      ((hint_cos_sq 2).const_mul _)).add ((hint_cos_sq 3).const_mul _)
  have hi_lin : IntervalIntegrable (fun θ ↦
      ((g * b * a) * Real.cos ((1 : ℕ) * θ) +
        (g * b * a₂) * Real.cos ((2 : ℕ) * θ) +
        (g * b * a₃) * Real.cos ((3 : ℕ) * θ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (((hint_cos 1).const_mul _).add ((hint_cos 2).const_mul _)).add ((hint_cos 3).const_mul _)
  have hi_cross : IntervalIntegrable (fun θ ↦
      ((g * a * a₂) * (Real.cos ((1 : ℕ) * θ) * Real.cos ((2 : ℕ) * θ)) +
        (g * a * a₃) * (Real.cos ((1 : ℕ) * θ) * Real.cos ((3 : ℕ) * θ)) +
        (g * a₂ * a₃) * (Real.cos ((2 : ℕ) * θ) * Real.cos ((3 : ℕ) * θ))))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (((hint_cos_mul 1 2).const_mul _).add ((hint_cos_mul 1 3).const_mul _)).add
      ((hint_cos_mul 2 3).const_mul _)
  rw [hexp, phaseAvg_add (hi_diag.add hi_lin) hi_cross, phaseAvg_add hi_diag hi_lin]
  rw [phaseAvg_add ((intervalIntegrable_const.add ((hint_cos_sq 1).const_mul _)).add
      ((hint_cos_sq 2).const_mul _)) ((hint_cos_sq 3).const_mul _),
    phaseAvg_add (intervalIntegrable_const.add ((hint_cos_sq 1).const_mul _))
      ((hint_cos_sq 2).const_mul _),
    phaseAvg_add intervalIntegrable_const ((hint_cos_sq 1).const_mul _)]
  rw [phaseAvg_add (((hint_cos 1).const_mul _).add ((hint_cos 2).const_mul _))
      ((hint_cos 3).const_mul _),
    phaseAvg_add ((hint_cos 1).const_mul _) ((hint_cos 2).const_mul _)]
  rw [phaseAvg_add (((hint_cos_mul 1 2).const_mul _).add ((hint_cos_mul 1 3).const_mul _))
      ((hint_cos_mul 2 3).const_mul _),
    phaseAvg_add ((hint_cos_mul 1 2).const_mul _) ((hint_cos_mul 1 3).const_mul _)]
  simp only [phaseAvg_const, phaseAvg_const_mul,
    phaseAvg_cos_sq 1 (by decide), phaseAvg_cos_sq 2 (by decide), phaseAvg_cos_sq 3 (by decide),
    phaseAvg_cos_nat 1 (by decide), phaseAvg_cos_nat 2 (by decide), phaseAvg_cos_nat 3 (by decide),
    phaseAvg_cos_mul_cos_of_ne (by decide : (1 : ℕ) ≠ 2),
    phaseAvg_cos_mul_cos_of_ne (by decide : (1 : ℕ) ≠ 3),
    phaseAvg_cos_mul_cos_of_ne (by decide : (2 : ℕ) ≠ 3)]
  ring

/-! ### Linear Harmonic Reduction and Whitham's Reduced Lagrangian -/

/-- Wave energy density `E(g, a) = (1 / 2) g a^2` (`(\ref{E-def})`, line 291 of
`r_W67_b_goode.tex`). -/
def waveEnergyDensity (g a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g * a ^ 2

theorem waveEnergyDensity_def : waveEnergyDensity = fun g a ↦ (1 / 2 : ℝ) * g * a ^ 2 := by
  funext g a
  exact waveEnergyDensity.eq_1 g a

@[simp]
theorem waveEnergyDensity_apply (g a : ℝ) : waveEnergyDensity g a = (1 / 2 : ℝ) * g * a ^ 2 :=
  waveEnergyDensity.eq_1 g a

/-- Dimensionless Stokes amplitude-dispersion coefficient
`D₀(T₁) = (9 T₁^4 - 10 T₁^2 + 9) / (9 T₁^3)` (`(\ref{D0-def})`, line 297 of
`r_W67_b_goode.tex`). -/
def stokesD0 (T₁ : ℝ) : ℝ :=
  (9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9) / (9 * T₁ ^ 3)

theorem stokesD0_def : stokesD0 = fun T₁ ↦ (9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9) / (9 * T₁ ^ 3) := by
  funext T₁
  exact stokesD0.eq_1 T₁

@[simp]
theorem stokesD0_apply (T₁ : ℝ) : stokesD0 T₁ = (9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9) / (9 * T₁ ^ 3) :=
  stokesD0.eq_1 T₁

/-- Classical Whitham (1967, eq. (26)) Stokes amplitude-dispersion coefficient
`D₀^Stokes(T₁) = (9 T₁^4 - 10 T₁^2 + 9) / (8 T₁^3)` required for the exact determinant in Section
4.1 and the Benjamin–Feir threshold `k h₀ ≈ 1.363` in Section 6 (repaired from the denominator
`9 T₁^3` printed at `(\ref{D0-def})`, line 297 of `r_W67_b_goode.tex`). -/
def stokesD0Stokes (T₁ : ℝ) : ℝ :=
  (9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9) / (8 * T₁ ^ 3)

theorem stokesD0Stokes_def :
    stokesD0Stokes = fun T₁ ↦ (9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9) / (8 * T₁ ^ 3) := by
  funext T₁
  exact stokesD0Stokes.eq_1 T₁

@[simp]
theorem stokesD0Stokes_apply (T₁ : ℝ) :
    stokesD0Stokes T₁ = (9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9) / (8 * T₁ ^ 3) :=
  stokesD0Stokes.eq_1 T₁

/-- For every nonzero real `T₁ ≠ 0`, the printed coefficient `stokesD0 T₁` (with denominator
`9 T₁³`) differs strictly from the classical Whitham coefficient `stokesD0Stokes T₁` (with
denominator `8 T₁³`). -/
theorem stokesD0_ne_stokesD0Stokes {T₁ : ℝ} (hT₁ : T₁ ≠ 0) :
    stokesD0 T₁ ≠ stokesD0Stokes T₁ := by
  have hnum : 0 < 9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9 := by
    have hsq : 0 ≤ (3 * T₁ ^ 2 - 5 / 3 : ℝ) ^ 2 := sq_nonneg _
    nlinarith
  have hdiff : stokesD0Stokes T₁ - stokesD0 T₁ =
      (9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9) / (72 * T₁ ^ 3) := by
    simp only [stokesD0_apply, stokesD0Stokes_apply]
    field_simp [hT₁]
    ring
  intro heq
  rw [heq, sub_self] at hdiff
  have hzero : 9 * T₁ ^ 4 - 10 * T₁ ^ 2 + 9 = 0 := by
    have hden : 72 * T₁ ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hT₁)
    exact (div_eq_zero_iff.mp hdiff.symm).resolve_right hden
  linarith

/-- Concrete counterexample documenting the denominator discrepancy at `(\ref{D0-def})` (line 297
of `r_W67_b_goode.tex`): at the deep-water limit `T₁ = 1`, `stokesD0 1 = 8 / 9` whereas the
classical coefficient `stokesD0Stokes 1 = 1` (and at finite depth `T₁ = 1 / 2`,
`113 / 18 ≠ 113 / 16`). -/
theorem stokesD0_tex_erratum :
    stokesD0 1 = 8 / 9 ∧ stokesD0Stokes 1 = 1 ∧ stokesD0 1 ≠ stokesD0Stokes 1 ∧
      stokesD0 (1 / 2) = 113 / 18 ∧ stokesD0Stokes (1 / 2) = 113 / 16 ∧
      stokesD0 (1 / 2) ≠ stokesD0Stokes (1 / 2) := by
  simp only [stokesD0_apply, stokesD0Stokes_apply]
  norm_num

private theorem deriv_theta_harmonicPotential1 (A₁ k h₀ θ y : ℝ) :
    deriv (fun s ↦ harmonicPotential1 A₁ k h₀ s y) θ =
      A₁ * Real.cosh (k * (h₀ + y)) * Real.cos θ := by
  have hd : HasDerivAt (fun s ↦ harmonicPotential1 A₁ k h₀ s y)
      ((A₁ * Real.cosh (k * (h₀ + y))) * Real.cos θ) θ := by
    simpa only [harmonicPotential1_apply, mul_assoc] using
      (Real.hasDerivAt_sin θ).const_mul (A₁ * Real.cosh (k * (h₀ + y)))
  rw [hd.deriv]

private theorem deriv_y_harmonicPotential1 (A₁ k h₀ θ y : ℝ) :
    deriv (fun ζ ↦ harmonicPotential1 A₁ k h₀ θ ζ) y =
      A₁ * k * Real.sinh (k * (h₀ + y)) * Real.sin θ := by
  have hlin : HasDerivAt (fun ζ ↦ k * (h₀ + ζ)) k y := by
    have h1 : HasDerivAt (fun ζ ↦ h₀ + ζ) 1 y := (hasDerivAt_id y).const_add h₀
    simpa using h1.const_mul k
  have hcosh : HasDerivAt (fun ζ ↦ Real.cosh (k * (h₀ + ζ)))
      (Real.sinh (k * (h₀ + y)) * k) y := by
    change HasDerivAt (Real.cosh ∘ fun ζ ↦ k * (h₀ + ζ)) _ y
    exact HasDerivAt.comp y (Real.hasDerivAt_cosh (k * (h₀ + y))) hlin
  have hd : HasDerivAt (fun ζ ↦ harmonicPotential1 A₁ k h₀ θ ζ)
      ((A₁ * (Real.sinh (k * (h₀ + y)) * k)) * Real.sin θ) y := by
    simpa only [harmonicPotential1_apply] using (hcosh.const_mul A₁).mul_const (Real.sin θ)
  rw [hd.deriv]
  ring

private theorem integral_cosh_sq_bottom {k h₀ : ℝ} (hk : k ≠ 0) :
    ∫ y in (-h₀)..(0 : ℝ), Real.cosh (k * (h₀ + y)) ^ 2 =
      Real.sinh (k * h₀) * Real.cosh (k * h₀) / (2 * k) + h₀ / 2 := by
  let F : ℝ → ℝ := fun y ↦
    Real.sinh (k * (h₀ + y)) * Real.cosh (k * (h₀ + y)) / (2 * k) + y / 2
  have hderiv : ∀ y ∈ Set.uIcc (-h₀) (0 : ℝ),
      HasDerivAt F (Real.cosh (k * (h₀ + y)) ^ 2) y := by
    intro y _
    have hlin : HasDerivAt (fun ζ ↦ k * (h₀ + ζ)) k y := by
      simpa using ((hasDerivAt_id y).const_add h₀).const_mul k
    have hsinh : HasDerivAt (fun ζ ↦ Real.sinh (k * (h₀ + ζ)))
        (Real.cosh (k * (h₀ + y)) * k) y := by
      change HasDerivAt (Real.sinh ∘ fun ζ ↦ k * (h₀ + ζ)) _ y
      exact HasDerivAt.comp y (Real.hasDerivAt_sinh (k * (h₀ + y))) hlin
    have hcosh : HasDerivAt (fun ζ ↦ Real.cosh (k * (h₀ + ζ)))
        (Real.sinh (k * (h₀ + y)) * k) y := by
      change HasDerivAt (Real.cosh ∘ fun ζ ↦ k * (h₀ + ζ)) _ y
      exact HasDerivAt.comp y (Real.hasDerivAt_cosh (k * (h₀ + y))) hlin
    have hprod := (hsinh.fun_mul hcosh).div_const (2 * k)
    have hidy : HasDerivAt (fun ζ ↦ ζ / 2) (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id y).div_const (2 : ℝ)
    convert hprod.fun_add hidy using 1
    have h1 := Real.cosh_sq_sub_sinh_sq (k * (h₀ + y))
    field_simp [hk]
    linarith
  have hint : IntervalIntegrable (fun y ↦ Real.cosh (k * (h₀ + y)) ^ 2)
      MeasureTheory.volume (-h₀) 0 :=
    ((Real.continuous_cosh.comp (continuous_const.mul (continuous_const.add continuous_id'))).pow
      2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]
  ring

private theorem integral_sinh_sq_bottom {k h₀ : ℝ} (hk : k ≠ 0) :
    ∫ y in (-h₀)..(0 : ℝ), Real.sinh (k * (h₀ + y)) ^ 2 =
      Real.sinh (k * h₀) * Real.cosh (k * h₀) / (2 * k) - h₀ / 2 := by
  let F : ℝ → ℝ := fun y ↦
    Real.sinh (k * (h₀ + y)) * Real.cosh (k * (h₀ + y)) / (2 * k) - y / 2
  have hderiv : ∀ y ∈ Set.uIcc (-h₀) (0 : ℝ),
      HasDerivAt F (Real.sinh (k * (h₀ + y)) ^ 2) y := by
    intro y _
    have hlin : HasDerivAt (fun ζ ↦ k * (h₀ + ζ)) k y := by
      simpa using ((hasDerivAt_id y).const_add h₀).const_mul k
    have hsinh : HasDerivAt (fun ζ ↦ Real.sinh (k * (h₀ + ζ)))
        (Real.cosh (k * (h₀ + y)) * k) y := by
      change HasDerivAt (Real.sinh ∘ fun ζ ↦ k * (h₀ + ζ)) _ y
      exact HasDerivAt.comp y (Real.hasDerivAt_sinh (k * (h₀ + y))) hlin
    have hcosh : HasDerivAt (fun ζ ↦ Real.cosh (k * (h₀ + ζ)))
        (Real.sinh (k * (h₀ + y)) * k) y := by
      change HasDerivAt (Real.cosh ∘ fun ζ ↦ k * (h₀ + ζ)) _ y
      exact HasDerivAt.comp y (Real.hasDerivAt_cosh (k * (h₀ + y))) hlin
    have hprod := (hsinh.fun_mul hcosh).div_const (2 * k)
    have hidy : HasDerivAt (fun ζ ↦ ζ / 2) (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id y).div_const (2 : ℝ)
    convert hprod.fun_sub hidy using 1
    have h1 := Real.cosh_sq_sub_sinh_sq (k * (h₀ + y))
    field_simp [hk]
    linarith
  have hint : IntervalIntegrable (fun y ↦ Real.sinh (k * (h₀ + y)) ^ 2)
      MeasureTheory.volume (-h₀) 0 :=
    ((Real.continuous_sinh.comp (continuous_const.mul (continuous_const.add continuous_id'))).pow
      2).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]
  ring

/-- Phase-averaged quadratic kinetic energy over the undisturbed water column `y ∈ [-h₀, 0]`
for the first-harmonic potential `φ̂₁(A₁, k, h₀, θ, y)`:
`overline{∫_{-h₀}^0 ((1/2) k^2 (∂_θ φ̂₁)^2 + (1/2) (∂_y φ̂₁)^2) dy} =
(1/4) k A₁^2 sinh(k h₀) cosh(k h₀)`. -/
theorem linear_harmonic_kinetic_avg {A₁ k h₀ : ℝ} (hk : k ≠ 0) :
    phaseAvg (fun θ ↦ ∫ y in (-h₀)..(0 : ℝ),
      ((1 / 2 : ℝ) * k ^ 2 * deriv (fun s ↦ harmonicPotential1 A₁ k h₀ s y) θ ^ 2 +
        (1 / 2 : ℝ) * deriv (fun ζ ↦ harmonicPotential1 A₁ k h₀ θ ζ) y ^ 2)) =
      (1 / 4 : ℝ) * k * A₁ ^ 2 * Real.sinh (k * h₀) * Real.cosh (k * h₀) := by
  have hint_cosh : IntervalIntegrable (fun y ↦ Real.cosh (k * (h₀ + y)) ^ 2)
      MeasureTheory.volume (-h₀) 0 :=
    ((Real.continuous_cosh.comp (continuous_const.mul (continuous_const.add continuous_id'))).pow
      2).intervalIntegrable _ _
  have hint_sinh : IntervalIntegrable (fun y ↦ Real.sinh (k * (h₀ + y)) ^ 2)
      MeasureTheory.volume (-h₀) 0 :=
    ((Real.continuous_sinh.comp (continuous_const.mul (continuous_const.add continuous_id'))).pow
      2).intervalIntegrable _ _
  have hinner : (fun θ ↦ ∫ y in (-h₀)..(0 : ℝ),
      ((1 / 2 : ℝ) * k ^ 2 * deriv (fun s ↦ harmonicPotential1 A₁ k h₀ s y) θ ^ 2 +
        (1 / 2 : ℝ) * deriv (fun ζ ↦ harmonicPotential1 A₁ k h₀ θ ζ) y ^ 2)) =
      (fun θ ↦
        ((1 / 2 : ℝ) * k ^ 2 * A₁ ^ 2 *
          (Real.sinh (k * h₀) * Real.cosh (k * h₀) / (2 * k) + h₀ / 2)) *
          Real.cos ((1 : ℕ) * θ) ^ 2 +
        ((1 / 2 : ℝ) * k ^ 2 * A₁ ^ 2 *
          (Real.sinh (k * h₀) * Real.cosh (k * h₀) / (2 * k) - h₀ / 2)) *
          Real.sin ((1 : ℕ) * θ) ^ 2) := by
    ext θ
    have hcongr : ∫ y in (-h₀)..(0 : ℝ),
        ((1 / 2 : ℝ) * k ^ 2 * deriv (fun s ↦ harmonicPotential1 A₁ k h₀ s y) θ ^ 2 +
          (1 / 2 : ℝ) * deriv (fun ζ ↦ harmonicPotential1 A₁ k h₀ θ ζ) y ^ 2) =
        ∫ y in (-h₀)..(0 : ℝ),
          (((1 / 2 : ℝ) * k ^ 2 * A₁ ^ 2 * Real.cos θ ^ 2) * Real.cosh (k * (h₀ + y)) ^ 2 +
            ((1 / 2 : ℝ) * k ^ 2 * A₁ ^ 2 * Real.sin θ ^ 2) * Real.sinh (k * (h₀ + y)) ^ 2) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [deriv_theta_harmonicPotential1, deriv_y_harmonicPotential1]
      ring
    rw [hcongr, intervalIntegral.integral_add (hint_cosh.const_mul _) (hint_sinh.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cosh_sq_bottom hk, integral_sinh_sq_bottom hk]
    simp only [Nat.cast_one, one_mul]
    ring
  have hcos_sq : IntervalIntegrable (fun θ ↦ Real.cos ((1 : ℕ) * θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id')).pow 2).intervalIntegrable _ _
  have hsin_sq : IntervalIntegrable (fun θ ↦ Real.sin ((1 : ℕ) * θ) ^ 2)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id')).pow 2).intervalIntegrable _ _
  rw [hinner, phaseAvg_add (hcos_sq.const_mul _) (hsin_sq.const_mul _),
    phaseAvg_const_mul, phaseAvg_const_mul,
    phaseAvg_cos_sq 1 (by decide), phaseAvg_sin_sq 1 (by decide)]
  field_simp [hk]
  ring

/-- Eliminating the first-harmonic velocity potential amplitude `A₁ = (ω - u k) a / (k sinh(k h₀))`
from the quadratic wave Lagrangian `(1/4) g a^2 - (1/2)(ω - u k) a A₁ cosh(k h₀) +
(1/4) k A₁^2 sinh(k h₀) cosh(k h₀)` yields `(1/2) E (1 - (ω - u k)^2 / (g k tanh(k h₀)))`
with `E = (1/2) g a^2` (`(\ref{eqn-25-w67})`, line 283 of `r_W67_b_goode.tex`). -/
theorem linear_harmonic_lagrangian_reduction {g k h₀ ω u a A₁ : ℝ}
    (hg : g ≠ 0) (hk : k ≠ 0) (hh₀ : h₀ ≠ 0)
    (hA₁ : A₁ = (ω - u * k) * a / (k * Real.sinh (k * h₀))) :
    (1 / 4 : ℝ) * g * a ^ 2 -
      (1 / 2 : ℝ) * (ω - u * k) * a * A₁ * Real.cosh (k * h₀) +
      (1 / 4 : ℝ) * k * A₁ ^ 2 * Real.sinh (k * h₀) * Real.cosh (k * h₀) =
      (1 / 2 : ℝ) * waveEnergyDensity g a *
        (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h₀))) := by
  have hkh : k * h₀ ≠ 0 := mul_ne_zero hk hh₀
  have hsinh : Real.sinh (k * h₀) ≠ 0 := Real.sinh_ne_zero.mpr hkh
  have hcosh : Real.cosh (k * h₀) ≠ 0 := (Real.cosh_pos (k * h₀)).ne'
  rw [hA₁, waveEnergyDensity_apply, Real.tanh_eq_sinh_div_cosh]
  field_simp [hg, hk, hsinh, hcosh]
  ring

/-- Whitham's reduced averaged Lagrangian (`(\ref{eqn-25-w67})`, line 282 of `r_W67_b_goode.tex`)
with total mean depth `h = h₀ + b`, energy density `E = (1/2) g a^2`, and `T₁ = tanh(k h₀)`. -/
def whithamReducedLagrangian (a b ω k γ u g h₀ : ℝ) : ℝ :=
  let h := h₀ + b
  let E := waveEnergyDensity g a
  let T₁ := Real.tanh (k * h₀)
  ((1 / 2 : ℝ) * u ^ 2 - γ) * h + (1 / 2 : ℝ) * g * b ^ 2 +
    (1 / 2 : ℝ) * E * (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h))) +
    (1 / 2 : ℝ) * E ^ 2 * (k ^ 2 * stokesD0 T₁ / (g * T₁))

theorem whithamReducedLagrangian_def :
    whithamReducedLagrangian = fun a b ω k γ u g h₀ ↦
      let h := h₀ + b
      let E := waveEnergyDensity g a
      let T₁ := Real.tanh (k * h₀)
      ((1 / 2 : ℝ) * u ^ 2 - γ) * h + (1 / 2 : ℝ) * g * b ^ 2 +
        (1 / 2 : ℝ) * E * (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h))) +
        (1 / 2 : ℝ) * E ^ 2 * (k ^ 2 * stokesD0 T₁ / (g * T₁)) := by
  funext a b ω k γ u g h₀
  exact whithamReducedLagrangian.eq_1 a b ω k γ u g h₀

@[simp]
theorem whithamReducedLagrangian_apply (a b ω k γ u g h₀ : ℝ) :
    whithamReducedLagrangian a b ω k γ u g h₀ =
      ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
        (1 / 2 : ℝ) * waveEnergyDensity g a *
          (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * (h₀ + b)))) +
        (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 *
          (k ^ 2 * stokesD0 (Real.tanh (k * h₀)) / (g * Real.tanh (k * h₀))) :=
  whithamReducedLagrangian.eq_1 a b ω k γ u g h₀

/-- Leading-order averaged Lagrangian in `a` and `b` (`(\ref{reduced-lagr})`, line 306 of
`r_W67_b_goode.tex`) obtained by expanding `h = h₀ + b` to first order in `b` around `b = 0`. -/
def averagedLagrangian (a b ω k γ u g h₀ : ℝ) : ℝ :=
  let E := waveEnergyDensity g a
  let T₁ := Real.tanh (k * h₀)
  ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
    (1 / 2 : ℝ) * k * E * ((1 - T₁ ^ 2) / T₁) * b +
    (1 / 2 : ℝ) * E * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
    (1 / 2 : ℝ) * E ^ 2 * (k ^ 2 * stokesD0 T₁ / (g * T₁))

theorem averagedLagrangian_def :
    averagedLagrangian = fun a b ω k γ u g h₀ ↦
      let E := waveEnergyDensity g a
      let T₁ := Real.tanh (k * h₀)
      ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
        (1 / 2 : ℝ) * k * E * ((1 - T₁ ^ 2) / T₁) * b +
        (1 / 2 : ℝ) * E * (1 - (ω - u * k) ^ 2 / (g * k * T₁)) +
        (1 / 2 : ℝ) * E ^ 2 * (k ^ 2 * stokesD0 T₁ / (g * T₁)) := by
  funext a b ω k γ u g h₀
  exact averagedLagrangian.eq_1 a b ω k γ u g h₀

@[simp]
theorem averagedLagrangian_apply (a b ω k γ u g h₀ : ℝ) :
    averagedLagrangian a b ω k γ u g h₀ =
      ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b) + (1 / 2 : ℝ) * g * b ^ 2 +
        (1 / 2 : ℝ) * k * waveEnergyDensity g a *
          ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) * b +
        (1 / 2 : ℝ) * waveEnergyDensity g a *
          (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * h₀))) +
        (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 *
          (k ^ 2 * stokesD0 (Real.tanh (k * h₀)) / (g * Real.tanh (k * h₀))) :=
  averagedLagrangian.eq_1 a b ω k γ u g h₀

private theorem hasDerivAt_tanh_real (x : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh x ^ 2) x := by
  have hcosh : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hquot : HasDerivAt (fun s ↦ Real.sinh s / Real.cosh s)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / Real.cosh x ^ 2) x :=
    (Real.hasDerivAt_sinh x).fun_div (Real.hasDerivAt_cosh x) hcosh
  have hfun : Real.tanh = fun s ↦ Real.sinh s / Real.cosh s := by
    ext s
    exact Real.tanh_eq_sinh_div_cosh s
  rw [hfun]
  convert hquot using 1
  have h1 := Real.cosh_sq_sub_sinh_sq x
  field_simp [hcosh]

/-- First-order `b`-derivative of `whithamReducedLagrangian` at `b = 0` under the linear
dispersion relation `(ω - u k)^2 = g k tanh(k h₀)`, producing the wave-mean-flow coupling term
`+ (1/2) k E ((1 - T₁^2) / T₁) b` in `(\ref{reduced-lagr})` (line 308 of
`r_W67_b_goode.tex`). -/
theorem whithamReducedLagrangian_linear_b_coeff {a ω k γ u g h₀ : ℝ}
    (hg : g ≠ 0) (hk : k ≠ 0) (hh₀ : h₀ ≠ 0)
    (hdisp : (ω - u * k) ^ 2 = g * k * Real.tanh (k * h₀)) :
    deriv (fun b ↦ whithamReducedLagrangian a b ω k γ u g h₀) 0 =
      ((1 / 2 : ℝ) * u ^ 2 - γ) +
        (1 / 2 : ℝ) * k * waveEnergyDensity g a *
          ((1 - Real.tanh (k * h₀) ^ 2) / Real.tanh (k * h₀)) := by
  set T₁ := Real.tanh (k * h₀)
  have hkh : k * h₀ ≠ 0 := mul_ne_zero hk hh₀
  have hT₁ : T₁ ≠ 0 := by
    simp only [T₁, Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (Real.sinh_ne_zero.mpr hkh) (Real.cosh_pos (k * h₀)).ne'
  have hlin : HasDerivAt (fun b : ℝ ↦ k * (h₀ + b)) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add h₀).const_mul k
  have htanh : HasDerivAt (fun b : ℝ ↦ Real.tanh (k * (h₀ + b))) ((1 - T₁ ^ 2) * k) 0 := by
    change HasDerivAt (Real.tanh ∘ fun b : ℝ ↦ k * (h₀ + b)) _ 0
    have h0 := HasDerivAt.comp (0 : ℝ) (by simpa [T₁] using hasDerivAt_tanh_real (k * h₀)) hlin
    simpa using h0
  have hinv : HasDerivAt (fun b : ℝ ↦ (Real.tanh (k * (h₀ + b)))⁻¹)
      (-((1 - T₁ ^ 2) * k) / T₁ ^ 2) 0 := by
    have h0 := htanh.fun_inv (by simpa [T₁] using hT₁)
    simpa [T₁] using h0
  have ht1 : HasDerivAt (fun b : ℝ ↦ ((1 / 2 : ℝ) * u ^ 2 - γ) * (h₀ + b))
      ((1 / 2 : ℝ) * u ^ 2 - γ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add h₀).const_mul ((1 / 2 : ℝ) * u ^ 2 - γ)
  have ht2 : HasDerivAt (fun b : ℝ ↦ (1 / 2 : ℝ) * g * b ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul ((1 / 2 : ℝ) * g))
  have ht3_aux : (fun b : ℝ ↦
      (1 / 2 : ℝ) * waveEnergyDensity g a *
        (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * (h₀ + b))))) =
      (fun b : ℝ ↦
        (1 / 2 : ℝ) * waveEnergyDensity g a -
          ((1 / 2 : ℝ) * waveEnergyDensity g a * (ω - u * k) ^ 2 / (g * k)) *
            (Real.tanh (k * (h₀ + b)))⁻¹) := by
    ext b
    ring
  have ht3 : HasDerivAt (fun b : ℝ ↦
      (1 / 2 : ℝ) * waveEnergyDensity g a *
        (1 - (ω - u * k) ^ 2 / (g * k * Real.tanh (k * (h₀ + b)))))
      (0 - ((1 / 2 : ℝ) * waveEnergyDensity g a * (ω - u * k) ^ 2 / (g * k)) *
        (-((1 - T₁ ^ 2) * k) / T₁ ^ 2)) 0 := by
    rw [ht3_aux]
    exact (hasDerivAt_const (0 : ℝ) _).fun_sub (hinv.const_mul _)
  have ht4 : HasDerivAt (fun _ : ℝ ↦
      (1 / 2 : ℝ) * waveEnergyDensity g a ^ 2 *
        (k ^ 2 * stokesD0 T₁ / (g * T₁))) 0 0 :=
    hasDerivAt_const (0 : ℝ) _
  have htot : HasDerivAt (fun b ↦ whithamReducedLagrangian a b ω k γ u g h₀)
      (((1 / 2 : ℝ) * u ^ 2 - γ) + 0 +
        (0 - ((1 / 2 : ℝ) * waveEnergyDensity g a * (ω - u * k) ^ 2 / (g * k)) *
          (-((1 - T₁ ^ 2) * k) / T₁ ^ 2)) + 0) 0 := by
    have hsum := ((ht1.fun_add ht2).fun_add ht3).fun_add ht4
    simpa only [whithamReducedLagrangian_apply, T₁] using hsum
  rw [htot.deriv, hdisp]
  change ((1 / 2 : ℝ) * u ^ 2 - γ) + 0 +
    (0 - ((1 / 2 : ℝ) * waveEnergyDensity g a * (g * k * T₁) / (g * k)) *
      (-((1 - T₁ ^ 2) * k) / T₁ ^ 2)) + 0 =
    ((1 / 2 : ℝ) * u ^ 2 - γ) + (1 / 2 : ℝ) * k * waveEnergyDensity g a * ((1 - T₁ ^ 2) / T₁)
  field_simp [hg, hk, hT₁]
  ring

end

end Papers.arxiv_2203_04033
