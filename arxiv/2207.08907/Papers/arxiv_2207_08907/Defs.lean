module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriana C. Briozzo, Colin Rogers, Domingo
   A. Tarzia, "A Class of Moving Boundary Problems with a Source Term. Application of a
   Reciprocal Transformation", arXiv:2207.08907, https://arxiv.org/abs/2207.08907. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Moving Boundary Problems with a Source Term: Definitions and Transformations

This module formalizes the three coupled moving-boundary PDE problems and the integral
Hopf-Cole and reciprocal transformations introduced in Sections 2 and 3 of Briozzo, Rogers,
and Tarzia (`arXiv:2207.08907`).

## Main declarations

* `Papers.arxiv_2207_08907.InMovingDomain` and
  `Papers.arxiv_2207_08907.InClosedMovingDomain` — open and closed one-phase moving spatial
  domains `0 < y < S t` and `0 ≤ y ≤ S t` for `t > 0`.
* `Papers.arxiv_2207_08907.IsStefanSolution` — classical one-phase Stefan problem with
  time-dependent latent heat `L t` and phase-change temperature `Tm t`.
* `Papers.arxiv_2207_08907.IsBurgersMovingBoundarySolution` — moving-boundary problem for the
  Burgers equation associated via the Calogero-De Lillo integral Hopf-Cole transformation.
* `Papers.arxiv_2207_08907.evolutionSourceAux` and
  `Papers.arxiv_2207_08907.IsEvolutionSourceSolution` — two-free-boundary problem for the
  nonlinear evolution equation `Ψ_t = (Ψ_{x*} / Ψ^2)_{x*} + 2 δ` with source term.
* `Papers.arxiv_2207_08907.stefanCumulativeC`, `Papers.arxiv_2207_08907.hopfColePotential`,
  `Papers.arxiv_2207_08907.stefanToBurgers`, `Papers.arxiv_2207_08907.burgersToStefan`,
  `Papers.arxiv_2207_08907.reciprocalCoordinate`,
  `Papers.arxiv_2207_08907.reciprocalBoundaryS`, and
  `Papers.arxiv_2207_08907.stefanToEvolutionPsi` — integral Hopf-Cole and reciprocal maps.

## Source correspondence

* `main.tex`: equations `\eqref{b1}`–`\eqref{b9}` (Section 2) and
  `\eqref{C0}`–`\eqref{ache}`, `\eqref{trans}`, `\eqref{ese}`, `\eqref{ce}`, `\eqref{front}`
  (Section 3).

## Formalization notes

* `IsEvolutionSourceSolution` encodes the literal Section 3 system (`main.tex:184–199`) with lower
  integration limit `0` and initial factor `1`. `IsEvolutionSourceSolutionFrom` provides the
  positive-basepoint `t0 > 0` formulation retaining the initial exponential factor at `t0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_08907

open MeasureTheory Set

/-- Open spatial-temporal moving domain `0 < y < S t`, `t > 0`. -/
def InMovingDomain (S : ℝ → ℝ) (y t : ℝ) : Prop :=
  0 < t ∧ 0 < y ∧ y < S t

/-- Closed spatial-temporal moving domain `0 ≤ y ≤ S t`, `t > 0`. -/
def InClosedMovingDomain (S : ℝ → ℝ) (y t : ℝ) : Prop :=
  0 < t ∧ 0 ≤ y ∧ y ≤ S t

@[simp]
theorem inMovingDomain_iff (S : ℝ → ℝ) (y t : ℝ) :
    InMovingDomain S y t ↔ 0 < t ∧ 0 < y ∧ y < S t :=
  Iff.rfl

@[simp]
theorem inClosedMovingDomain_iff (S : ℝ → ℝ) (y t : ℝ) :
    InClosedMovingDomain S y t ↔ 0 < t ∧ 0 ≤ y ∧ y ≤ S t :=
  Iff.rfl

theorem InMovingDomain.toClosed {S : ℝ → ℝ} {y t : ℝ} (h : InMovingDomain S y t) :
    InClosedMovingDomain S y t :=
  ⟨h.1, h.2.1.le, h.2.2.le⟩

/-- Classical one-phase Stefan problem (`\eqref{b1}`) for the heat equation `T_t = T_{yy}` on
`0 < y < S t`, `t > 0`, with time-dependent latent heat `L t`, phase-change temperature `Tm t`,
and constant heat flux `-q` (`q > 0`) at `y = 0`. -/
structure IsStefanSolution (q : ℝ) (L Tm : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) : Prop where
  /-- Positivity of the fixed-face heat flux parameter `q > 0`. -/
  hq : 0 < q
  /-- Positivity of the free boundary `S t > 0` for `t > 0`. -/
  hS_pos : ∀ t, 0 < t → 0 < S t
  /-- Initial position `S 0 = 0` of the free boundary. -/
  hS0 : S 0 = 0
  /-- Differentiability of the free boundary `S` for `t > 0`. -/
  hS_diff : ∀ t, 0 < t → DifferentiableAt ℝ S t
  /-- First spatial differentiability of `T` on `[0, S t]` for `t > 0`. -/
  hTy_diff : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), DifferentiableAt ℝ (fun z ↦ T z t) y
  /-- Second spatial differentiability of `T` on `(0, S t)` for `t > 0`. -/
  hTyy_diff : ∀ t, 0 < t → ∀ y ∈ Ioo 0 (S t),
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ T w t) z) y
  /-- Temporal differentiability of `T` in the open moving domain. -/
  hTt_diff : ∀ y t, InMovingDomain S y t → DifferentiableAt ℝ (fun τ ↦ T y τ) t
  /-- Heat equation `T_t = T_{yy}` in `0 < y < S t`, `t > 0`. -/
  hpde : ∀ y t, InMovingDomain S y t →
    deriv (fun τ ↦ T y τ) t = deriv (fun z ↦ deriv (fun w ↦ T w t) z) y
  /-- Stefan energy balance `-T_y(S t, t) = L t * S'(t)` on the moving boundary. -/
  hStefan_flux : ∀ t, 0 < t → -deriv (fun z ↦ T z t) (S t) = L t * deriv S t
  /-- Phase-change temperature condition `T(S t, t) = Tm t` on the moving boundary. -/
  hStefan_temp : ∀ t, 0 < t → T (S t) t = Tm t
  /-- Fixed-face Neumann flux condition `T_y(0, t) = -q` at `y = 0`. -/
  hFixed_flux : ∀ t, 0 < t → deriv (fun z ↦ T z t) 0 = -q

/-- Moving-boundary problem (`\eqref{b4}`, `\eqref{b6}`–`\eqref{b9}`) for the Burgers equation
`x*_t = x*_{yy} - 2 δ x* x*_y` on `0 < y < S t`, `t > 0`, coupled to the auxiliary function
`C t` with `C t > 0` and `C 0 = 0`. -/
structure IsBurgersMovingBoundarySolution
    (δ q : ℝ) (L Tm C : ℝ → ℝ) (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) : Prop where
  /-- Positivity of the coupling parameter `δ > 0`. -/
  hδ : 0 < δ
  /-- Positivity of the flux parameter `q > 0`. -/
  hq : 0 < q
  /-- Positivity of the auxiliary function `C t > 0` for `t > 0`. -/
  hC_pos : ∀ t, 0 < t → 0 < C t
  /-- Initial condition `C 0 = 0`. -/
  hC0 : C 0 = 0
  /-- Differentiability of `C` for `t > 0`. -/
  hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t
  /-- Positivity of the moving boundary `S t > 0` for `t > 0`. -/
  hS_pos : ∀ t, 0 < t → 0 < S t
  /-- Initial condition `S 0 = 0`. -/
  hS0 : S 0 = 0
  /-- Differentiability of `S` for `t > 0`. -/
  hS_diff : ∀ t, 0 < t → DifferentiableAt ℝ S t
  /-- First spatial differentiability of `x*` on `[0, S t]` for `t > 0`. -/
  hx_y_diff : ∀ t, 0 < t → ∀ y ∈ Icc 0 (S t), DifferentiableAt ℝ (fun z ↦ xStar z t) y
  /-- Second spatial differentiability of `x*` on `(0, S t)` for `t > 0`. -/
  hx_yy_diff : ∀ t, 0 < t → ∀ y ∈ Ioo 0 (S t),
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ xStar w t) z) y
  /-- Temporal differentiability of `x*` in the open moving domain. -/
  hx_t_diff : ∀ y t, InMovingDomain S y t → DifferentiableAt ℝ (fun τ ↦ xStar y τ) t
  /-- Burgers equation `x*_t = x*_{yy} - 2 δ x* x*_y` (`\eqref{b4}`). -/
  hburgers : ∀ y t, InMovingDomain S y t →
    deriv (fun τ ↦ xStar y τ) t =
      deriv (fun z ↦ deriv (fun w ↦ xStar w t) z) y -
        2 * δ * xStar y t * deriv (fun z ↦ xStar z t) y
  /-- Evolution law `C'(t) = (L t - Tm t) * S'(t)` (`\eqref{b6}`). -/
  hC_ode : ∀ t, 0 < t → deriv C t = (L t - Tm t) * deriv S t
  /-- Moving-boundary flux condition at `y = S t` (`\eqref{b7}`). -/
  hbc_S_flux : ∀ t, 0 < t →
    deriv (fun z ↦ xStar z t) (S t) - δ * xStar (S t) t ^ 2 =
      -L t * deriv S t / (δ * C t)
  /-- Moving-boundary value condition `x*(S t, t) = Tm t / (δ C t)` (`\eqref{b8}`). -/
  hbc_S_val : ∀ t, 0 < t → xStar (S t) t = Tm t / (δ * C t)
  /-- Fixed-face boundary condition at `y = 0` (`\eqref{b9}`). -/
  hbc_zero : ∀ t, 0 < t →
    deriv (fun z ↦ xStar z t) 0 - δ * xStar 0 t ^ 2 =
      -q * Real.exp (δ * ∫ σ in S t..0, xStar σ t) / (δ * C t)

/-- Auxiliary boundary integrand `H(t)` defined in `\eqref{ache}` for the two-free-boundary
nonlinear evolution problem. -/
def evolutionSourceAux
    (δ : ℝ) (L Tm C : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Tm t ^ 3 / (L t * C t ^ 2)) + δ * (Tm t / L t) * (1 / Ψ (X1 t) t) -
    δ / Ψ (X1 t) t + Tm t ^ 2 / C t ^ 2 + δ / Ψ (X0 t) t - δ ^ 2 * X0 t ^ 2

theorem evolutionSourceAux_def
    (δ : ℝ) (L Tm C : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) :
    evolutionSourceAux δ L Tm C Ψ X0 X1 t =
      -(Tm t ^ 3 / (L t * C t ^ 2)) + δ * (Tm t / L t) * (1 / Ψ (X1 t) t) -
        δ / Ψ (X1 t) t + Tm t ^ 2 / C t ^ 2 + δ / Ψ (X0 t) t - δ ^ 2 * X0 t ^ 2 :=
  rfl

/-- Two-free-boundary problem (`\eqref{C}`, `\eqref{c4}`, `\eqref{c5}`, `\eqref{ache}`) for the
nonlinear evolution equation with source term `Ψ_t = (Ψ_{x*} / Ψ^2)_{x*} + 2 δ` on
`X0 t < x* < X1 t`, `t > 0`. -/
structure IsEvolutionSourceSolution
    (δ q : ℝ) (L Tm C : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) : Prop where
  /-- Positivity of the source parameter `δ > 0`. -/
  hδ : 0 < δ
  /-- Positivity of the flux parameter `q > 0`. -/
  hq : 0 < q
  /-- Positivity of the auxiliary function `C t > 0` for `t > 0`. -/
  hC_pos : ∀ t, 0 < t → 0 < C t
  /-- Differentiability of `C` for `t > 0`. -/
  hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t
  /-- Ordering `X0 t < X1 t` of the two moving boundaries for `t > 0`. -/
  hX_lt : ∀ t, 0 < t → X0 t < X1 t
  /-- Differentiability of the left moving boundary `X0` for `t > 0`. -/
  hX0_diff : ∀ t, 0 < t → DifferentiableAt ℝ X0 t
  /-- Differentiability of the right moving boundary `X1` for `t > 0`. -/
  hX1_diff : ∀ t, 0 < t → DifferentiableAt ℝ X1 t
  /-- Nonvanishing of `Ψ` on `[X0 t, X1 t]` for `t > 0`. -/
  hΨ_nonzero : ∀ t, 0 < t → ∀ xStar ∈ Icc (X0 t) (X1 t), Ψ xStar t ≠ 0
  /-- First spatial differentiability of `Ψ` on `[X0 t, X1 t]` for `t > 0`. -/
  hΨ_x_diff : ∀ t, 0 < t → ∀ xStar ∈ Icc (X0 t) (X1 t), DifferentiableAt ℝ (fun z ↦ Ψ z t) xStar
  /-- Spatial differentiability of the flux `Ψ_{x*} / Ψ^2` on `(X0 t, X1 t)` for `t > 0`. -/
  hΨ_flux_diff : ∀ t, 0 < t → ∀ xStar ∈ Ioo (X0 t) (X1 t),
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2) xStar
  /-- Temporal differentiability of `Ψ` on `X0 t < x* < X1 t`, `t > 0`. -/
  hΨ_t_diff : ∀ xStar t, 0 < t → X0 t < xStar → xStar < X1 t →
    DifferentiableAt ℝ (fun τ ↦ Ψ xStar τ) t
  /-- Nonlinear evolution PDE `Ψ_t = (Ψ_{x*} / Ψ^2)_{x*} + 2 δ` (`\eqref{C}`). -/
  hpde : ∀ xStar t, 0 < t → X0 t < xStar → xStar < X1 t →
    deriv (fun τ ↦ Ψ xStar τ) t =
      deriv (fun z ↦ deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2) xStar + 2 * δ
  /-- Boundary condition `(i)` at `x* = X1 t` (`\eqref{c4}(i)`). -/
  hbc_i : ∀ t, 0 < t →
    1 / Ψ (X1 t) t - δ * X1 t ^ 2 =
      -(L t / (δ * C t)) *
        (Ψ (X1 t) t * deriv X1 t +
          deriv (fun z ↦ Ψ z t) (X1 t) / Ψ (X1 t) t ^ 2 + 2 * δ * X1 t)
  /-- Boundary condition `(ii)` at `x* = X0 t` (`\eqref{c4}(ii)`). -/
  hbc_ii : ∀ t, 0 < t →
    1 / Ψ (X0 t) t - δ * X0 t ^ 2 =
      -q * Real.exp (∫ τ in (0 : ℝ)..t, evolutionSourceAux δ L Tm C Ψ X0 X1 τ) / (δ * C t)
  /-- Boundary condition `(iii)` for `C'(t)` (`\eqref{c4}(iii)`). -/
  hbc_iii : ∀ t, 0 < t →
    deriv C t =
      (L t - Tm t) *
        (Ψ (X1 t) t * deriv X1 t +
          deriv (fun z ↦ Ψ z t) (X1 t) / Ψ (X1 t) t ^ 2 + 2 * δ * X1 t)
  /-- Integral law for the left free boundary `X0 t` (`\eqref{c5}`). -/
  hX0_int : ∀ t, 0 < t →
    X0 t = -∫ τ in (0 : ℝ)..t,
      (deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ))
  /-- Algebraic law `X1 t = Tm t / (δ C t)` for the right free boundary (`\eqref{c5}`). -/
  hX1_eq : ∀ t, 0 < t → X1 t = Tm t / (δ * C t)

/-- Basepoint-`t0` (`t0 > 0`) formulation of the two-free-boundary nonlinear evolution problem
(`\eqref{C}`, `\eqref{c4}`, `\eqref{c5}`, `\eqref{ache}`), replacing the improper lower integration
limit `0` in `\eqref{c4}(ii)` and `\eqref{c5}` by an arbitrary positive basepoint `t0 > 0` so that
singular similarity boundaries `X0*(t) = C0 / (δ √t)` remain well-posed without blowing up at
`t = 0`. -/
structure IsEvolutionSourceSolutionFrom
    (t0 δ q : ℝ) (L Tm C : ℝ → ℝ) (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) : Prop where
  /-- Positivity of the basepoint `t0 > 0`. -/
  ht0 : 0 < t0
  /-- Positivity of the source parameter `δ > 0`. -/
  hδ : 0 < δ
  /-- Positivity of the flux parameter `q > 0`. -/
  hq : 0 < q
  /-- Positivity of the auxiliary function `C t > 0` for `t > 0`. -/
  hC_pos : ∀ t, 0 < t → 0 < C t
  /-- Differentiability of `C` for `t > 0`. -/
  hC_diff : ∀ t, 0 < t → DifferentiableAt ℝ C t
  /-- Ordering `X0 t < X1 t` of the two moving boundaries for `t > 0`. -/
  hX_lt : ∀ t, 0 < t → X0 t < X1 t
  /-- Differentiability of the left moving boundary `X0` for `t > 0`. -/
  hX0_diff : ∀ t, 0 < t → DifferentiableAt ℝ X0 t
  /-- Differentiability of the right moving boundary `X1` for `t > 0`. -/
  hX1_diff : ∀ t, 0 < t → DifferentiableAt ℝ X1 t
  /-- Nonvanishing of `Ψ` on `[X0 t, X1 t]` for `t > 0`. -/
  hΨ_nonzero : ∀ t, 0 < t → ∀ xStar ∈ Icc (X0 t) (X1 t), Ψ xStar t ≠ 0
  /-- First spatial differentiability of `Ψ` on `[X0 t, X1 t]` for `t > 0`. -/
  hΨ_x_diff : ∀ t, 0 < t → ∀ xStar ∈ Icc (X0 t) (X1 t), DifferentiableAt ℝ (fun z ↦ Ψ z t) xStar
  /-- Spatial differentiability of the flux `Ψ_{x*} / Ψ^2` on `(X0 t, X1 t)` for `t > 0`. -/
  hΨ_flux_diff : ∀ t, 0 < t → ∀ xStar ∈ Ioo (X0 t) (X1 t),
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2) xStar
  /-- Temporal differentiability of `Ψ` on `X0 t < x* < X1 t`, `t > 0`. -/
  hΨ_t_diff : ∀ xStar t, 0 < t → X0 t < xStar → xStar < X1 t →
    DifferentiableAt ℝ (fun τ ↦ Ψ xStar τ) t
  /-- Nonlinear evolution PDE `Ψ_t = (Ψ_{x*} / Ψ^2)_{x*} + 2 δ` (`\eqref{C}`). -/
  hpde : ∀ xStar t, 0 < t → X0 t < xStar → xStar < X1 t →
    deriv (fun τ ↦ Ψ xStar τ) t =
      deriv (fun z ↦ deriv (fun w ↦ Ψ w t) z / Ψ z t ^ 2) xStar + 2 * δ
  /-- Boundary condition `(i)` at `x* = X1 t` (`\eqref{c4}(i)`). -/
  hbc_i : ∀ t, 0 < t →
    1 / Ψ (X1 t) t - δ * X1 t ^ 2 =
      -(L t / (δ * C t)) *
        (Ψ (X1 t) t * deriv X1 t +
          deriv (fun z ↦ Ψ z t) (X1 t) / Ψ (X1 t) t ^ 2 + 2 * δ * X1 t)
  /-- Basepoint-`t0` boundary condition `(ii)` at `x* = X0 t` (`\eqref{c4}(ii)`). -/
  hbc_ii : ∀ t, 0 < t →
    1 / Ψ (X0 t) t - δ * X0 t ^ 2 =
      -q * Real.exp (-δ * (∫ σ in X0 t0..X1 t0, σ * Ψ σ t0) +
        ∫ τ in t0..t, evolutionSourceAux δ L Tm C Ψ X0 X1 τ) / (δ * C t)
  /-- Boundary condition `(iii)` for `C'(t)` (`\eqref{c4}(iii)`). -/
  hbc_iii : ∀ t, 0 < t →
    deriv C t =
      (L t - Tm t) *
        (Ψ (X1 t) t * deriv X1 t +
          deriv (fun z ↦ Ψ z t) (X1 t) / Ψ (X1 t) t ^ 2 + 2 * δ * X1 t)
  /-- Basepoint-`t0` integral law for the left free boundary `X0 t` (`\eqref{c5}`). -/
  hX0_int : ∀ t, 0 < t →
    X0 t - X0 t0 = -∫ τ in t0..t,
      (deriv (fun z ↦ Ψ z τ) (X0 τ) / Ψ (X0 τ) τ ^ 3 + 2 * δ * (X0 τ / Ψ (X0 τ) τ))
  /-- Algebraic law `X1 t = Tm t / (δ C t)` for the right free boundary (`\eqref{c5}`). -/
  hX1_eq : ∀ t, 0 < t → X1 t = Tm t / (δ * C t)

/-- Cumulative interface function `C(t) = ∫_0^t [L(τ) - Tm(τ)] S'(τ) dτ` (`\eqref{ce}`). -/
def stefanCumulativeC (L Tm S : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..t, (L τ - Tm τ) * deriv S τ

theorem stefanCumulativeC_def (L Tm S : ℝ → ℝ) (t : ℝ) :
    stefanCumulativeC L Tm S t = ∫ τ in (0 : ℝ)..t, (L τ - Tm τ) * deriv S τ :=
  rfl

@[simp]
theorem stefanCumulativeC_zero (L Tm S : ℝ → ℝ) :
    stefanCumulativeC L Tm S 0 = 0 := by
  simp [stefanCumulativeC]

/-- Heat-potential denominator `Φ(y, t) = C(t) - ∫_{S(t)}^y T(u, t) du` in the Calogero-De Lillo
integral Hopf-Cole representation (`\eqref{b2}`, `\eqref{front}`). -/
def hopfColePotential (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) : ℝ :=
  C t - ∫ u in S t..y, T u t

theorem hopfColePotential_def (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) :
    hopfColePotential C T S y t = C t - ∫ u in S t..y, T u t :=
  rfl

@[simp]
theorem hopfColePotential_self (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (t : ℝ) :
    hopfColePotential C T S (S t) t = C t := by
  simp [hopfColePotential]

/-- Forward Calogero-De Lillo integral Hopf-Cole map (`\eqref{b2}`, `\eqref{front}`) sending a
Stefan solution `(T, S)` to a Burgers solution `x*(y, t)`. -/
def stefanToBurgers (δ : ℝ) (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) : ℝ :=
  T y t / (δ * hopfColePotential C T S y t)

theorem stefanToBurgers_def (δ : ℝ) (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) :
    stefanToBurgers δ C T S y t = T y t / (δ * hopfColePotential C T S y t) :=
  rfl

@[simp]
theorem stefanToBurgers_self (δ : ℝ) (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (t : ℝ) :
    stefanToBurgers δ C T S (S t) t = T (S t) t / (δ * C t) := by
  simp [stefanToBurgers]

/-- Inverse Calogero-De Lillo integral Hopf-Cole map (`\eqref{b3}`) recovering the temperature
field `T(y, t)` from a Burgers solution `x*(y, t)`. -/
def burgersToStefan (δ : ℝ) (C : ℝ → ℝ) (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) : ℝ :=
  δ * C t * xStar y t * Real.exp (-δ * ∫ σ in S t..y, xStar σ t)

theorem burgersToStefan_def (δ : ℝ) (C : ℝ → ℝ) (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) :
    burgersToStefan δ C xStar S y t =
      δ * C t * xStar y t * Real.exp (-δ * ∫ σ in S t..y, xStar σ t) :=
  rfl

@[simp]
theorem burgersToStefan_self (δ : ℝ) (C : ℝ → ℝ) (xStar : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (t : ℝ) :
    burgersToStefan δ C xStar S (S t) t = δ * C t * xStar (S t) t := by
  simp [burgersToStefan]

/-- Reciprocal spatial coordinate `y(x*, t) = ∫_{X0(t)}^{x*} Ψ(σ, t) dσ` (`\eqref{trans}`). -/
def reciprocalCoordinate (Ψ : ℝ → ℝ → ℝ) (X0 : ℝ → ℝ) (xStar t : ℝ) : ℝ :=
  ∫ σ in X0 t..xStar, Ψ σ t

theorem reciprocalCoordinate_def (Ψ : ℝ → ℝ → ℝ) (X0 : ℝ → ℝ) (xStar t : ℝ) :
    reciprocalCoordinate Ψ X0 xStar t = ∫ σ in X0 t..xStar, Ψ σ t :=
  rfl

@[simp]
theorem reciprocalCoordinate_left (Ψ : ℝ → ℝ → ℝ) (X0 : ℝ → ℝ) (t : ℝ) :
    reciprocalCoordinate Ψ X0 (X0 t) t = 0 := by
  simp [reciprocalCoordinate]

/-- Reciprocal free boundary `S(t) = ∫_{X0(t)}^{X1(t)} Ψ(σ, t) dσ` (`\eqref{ese}`). -/
def reciprocalBoundaryS (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ σ in X0 t..X1 t, Ψ σ t

theorem reciprocalBoundaryS_def (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) :
    reciprocalBoundaryS Ψ X0 X1 t = ∫ σ in X0 t..X1 t, Ψ σ t :=
  rfl

theorem reciprocalBoundaryS_eq_reciprocalCoordinate
    (Ψ : ℝ → ℝ → ℝ) (X0 X1 : ℝ → ℝ) (t : ℝ) :
    reciprocalBoundaryS Ψ X0 X1 t = reciprocalCoordinate Ψ X0 (X1 t) t :=
  rfl

/-- Parametric formula (`\eqref{teoremaPsi}`) expressing `Ψ(x*(y, t), t)` directly in terms of
the Stefan solution `(T, S)` and `C(t)`. -/
def stefanToEvolutionPsi (δ : ℝ) (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) : ℝ :=
  δ * hopfColePotential C T S y t ^ 2 /
    (deriv (fun z ↦ T z t) y * hopfColePotential C T S y t + T y t ^ 2)

theorem stefanToEvolutionPsi_def
    (δ : ℝ) (C : ℝ → ℝ) (T : ℝ → ℝ → ℝ) (S : ℝ → ℝ) (y t : ℝ) :
    stefanToEvolutionPsi δ C T S y t =
      δ * hopfColePotential C T S y t ^ 2 /
        (deriv (fun z ↦ T z t) y * hopfColePotential C T S y t + T y t ^ 2) :=
  rfl

end Papers.arxiv_2207_08907
