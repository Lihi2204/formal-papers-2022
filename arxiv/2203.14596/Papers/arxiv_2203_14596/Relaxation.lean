module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémi Bourgeois, Pascal Tremblin, Samuel
   Kokh, Thomas Padioleau, "Recasting an operator splitting solver into a standard finite volume
   flux-based algorithm. The case of a Lagrange-Projection-type method for gas dynamics",
   arXiv:2203.14596v2, https://arxiv.org/abs/2203.14596v2. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Suliciu Relaxation Formulation and Quasilinear Off-Equilibrium Reduction

Formalization of the Suliciu-type relaxation formulation with separated acoustic/pressure and
advection operators and its conservative-to-quasilinear off-equilibrium ($\nu = 0$) PDE reduction
for 1D compressible Euler flows with gravitational potential source terms (`arXiv:2203.14596`,
Section 7 and Appendix D).

## Main declarations

* `Papers.«arxiv-2203.14596».relaxed_combined_mass`,
  `Papers.«arxiv-2203.14596».relaxed_combined_momentum`,
  `Papers.«arxiv-2203.14596».relaxed_combined_energy`,
  `Papers.«arxiv-2203.14596».relaxed_combined_pressure`,
  `Papers.«arxiv-2203.14596».relaxed_combined_tau`: pointwise `HasDerivAt` and `deriv`
  combination theorems deducing the $\alpha$-averaged relaxation equations from the
  $1/\alpha$-weighted pressure subsystem and $1/(1-\alpha)$-weighted advection subsystem.
* `Papers.«arxiv-2203.14596».relaxationState`,
  `Papers.«arxiv-2203.14596».relaxed_offEq_internal_energy`,
  `Papers.«arxiv-2203.14596».relaxed_offEq_stationary_invariants`,
  `Papers.«arxiv-2203.14596».relaxed_offEq_advection_transport`,
  `Papers.«arxiv-2203.14596».relaxed_offEq_stationary_tau_pi`,
  `Papers.«arxiv-2203.14596».relaxed_offEq_quasilinear`: 11-component off-equilibrium ($\nu = 0$)
  change of variables $\mathbf{W}$ and derivation of the quasilinear system
  $\partial_t \mathbf{W} + \mathbf{M}(\mathbf{W})\partial_x \mathbf{W} = 0$ from the conservative
  off-equilibrium PDEs.
* `Papers.«arxiv-2203.14596».relaxationMatrix`,
  `Papers.«arxiv-2203.14596».relaxationMatrix_half`: the $11 \times 11$ quasilinear matrix of the
  off-equilibrium ($\nu = 0$) system for general $\alpha \in (0, 1)$, matching the symmetric
  half-split matrix at $\alpha = 1/2$.

## Source correspondence

Corresponds to `main.tex`:
* Section 7 ("Flux-splitting as a relaxation approximation"): `relaxed_combined_mass`,
  `relaxed_combined_momentum`, `relaxed_combined_energy`, `relaxed_combined_pressure`, and
  `relaxed_combined_tau`.
* Appendix D ("Eigenstructure of the off-equilibrium system", `\label{eq: acoustic e eq}`,
  `\label{eq: acoustic stationnary eq}`, `\label{eq: acoustic part v1}`,
  `\label{eq: advection part v1}`, `\label{eq: overall system non-conservative}`):
  `relaxationState`, `relaxed_offEq_internal_energy`, `relaxed_offEq_stationary_invariants`,
  `relaxed_offEq_advection_transport`, `relaxed_offEq_stationary_tau_pi`,
  `relaxed_offEq_quasilinear`, `relaxationMatrix`, and `relaxationMatrix_half`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2203_14596

open Matrix

/-! ### 1. Relaxation PDE combination theorems (Section 7) -/

/-- Combining the $1/\alpha$-weighted pressure mass equation and the $1/(1-\alpha)$-weighted
advection mass equation yields the $\alpha$-averaged continuity equation. -/
theorem relaxed_combined_mass
    (α ν : ℝ) {x t dxFlux : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ρP ρA uP : ℝ → ℝ → ℝ}
    (hP : HasDerivAt (fun s ↦ ρP x s)
      (ν * (α * ρP x t + (1 - α) * ρA x t - ρP x t)) t)
    (hA : HasDerivAt (fun s ↦ ρA x s)
      (ν * (α * ρP x t + (1 - α) * ρA x t - ρA x t) - (1 / (1 - α)) * dxFlux) t)
    (hdx : HasDerivAt (fun y ↦ ρA y t * uP y t) dxFlux x) :
    HasDerivAt (fun s ↦ α * ρP x s + (1 - α) * ρA x s) (-dxFlux) t ∧
      deriv (fun s ↦ α * ρP x s + (1 - α) * ρA x s) t +
        deriv (fun y ↦ ρA y t * uP y t) x = 0 := by
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hcomb : HasDerivAt (fun s ↦ α * ρP x s + (1 - α) * ρA x s)
      (α * (ν * (α * ρP x t + (1 - α) * ρA x t - ρP x t)) +
        (1 - α) * (ν * (α * ρP x t + (1 - α) * ρA x t - ρA x t) -
          (1 / (1 - α)) * dxFlux)) t :=
    (hP.const_mul α).add (hA.const_mul (1 - α))
  have hval : α * (ν * (α * ρP x t + (1 - α) * ρA x t - ρP x t)) +
      (1 - α) * (ν * (α * ρP x t + (1 - α) * ρA x t - ρA x t) -
        (1 / (1 - α)) * dxFlux) = -dxFlux := by
    field_simp [h1α]
    ring
  rw [hval] at hcomb
  refine ⟨hcomb, ?_⟩
  rw [hcomb.deriv, hdx.deriv]
  ring

/-- Combining the $1/\alpha$-weighted pressure momentum equation and the $1/(1-\alpha)$-weighted
advection momentum equation yields the $\alpha$-averaged momentum equation with potential
source term $-\rho^P \partial_x \phi$. -/
theorem relaxed_combined_momentum
    (α ν : ℝ) {x t dxPiP dxAdv dφ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ρP ρA uP uA piP : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hP : HasDerivAt (fun s ↦ ρP x s * uP x s)
      (ν * (α * (ρP x t * uP x t) + (1 - α) * (ρA x t * uA x t) - ρP x t * uP x t) -
        (1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) t)
    (hA : HasDerivAt (fun s ↦ ρA x s * uA x s)
      (ν * (α * (ρP x t * uP x t) + (1 - α) * (ρA x t * uA x t) - ρA x t * uA x t) -
        (1 / (1 - α)) * dxAdv) t)
    (hdxPiP : HasDerivAt (fun y ↦ piP y t) dxPiP x)
    (hdxAdv : HasDerivAt (fun y ↦ ρA y t * uA y t * uP y t) dxAdv x)
    (hdxφ : HasDerivAt φ dφ x) :
    HasDerivAt (fun s ↦ α * (ρP x s * uP x s) + (1 - α) * (ρA x s * uA x s))
        (-(dxAdv + dxPiP) - ρP x t * dφ) t ∧
      HasDerivAt (fun y ↦ ρA y t * uA y t * uP y t + piP y t) (dxAdv + dxPiP) x ∧
      deriv (fun s ↦ α * (ρP x s * uP x s) + (1 - α) * (ρA x s * uA x s)) t +
        deriv (fun y ↦ ρA y t * uA y t * uP y t + piP y t) x = -(ρP x t * deriv φ x) := by
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hcomb : HasDerivAt (fun s ↦ α * (ρP x s * uP x s) + (1 - α) * (ρA x s * uA x s))
      (α * (ν * (α * (ρP x t * uP x t) + (1 - α) * (ρA x t * uA x t) - ρP x t * uP x t) -
          (1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) +
        (1 - α) * (ν * (α * (ρP x t * uP x t) + (1 - α) * (ρA x t * uA x t) - ρA x t * uA x t) -
          (1 / (1 - α)) * dxAdv)) t :=
    (hP.const_mul α).add (hA.const_mul (1 - α))
  have hval : α * (ν * (α * (ρP x t * uP x t) + (1 - α) * (ρA x t * uA x t) - ρP x t * uP x t) -
        (1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) +
      (1 - α) * (ν * (α * (ρP x t * uP x t) + (1 - α) * (ρA x t * uA x t) - ρA x t * uA x t) -
        (1 / (1 - α)) * dxAdv) = -(dxAdv + dxPiP) - ρP x t * dφ := by
    field_simp [hα0, h1α]
    ring
  rw [hval] at hcomb
  have hflux : HasDerivAt (fun y ↦ ρA y t * uA y t * uP y t + piP y t) (dxAdv + dxPiP) x :=
    hdxAdv.add hdxPiP
  refine ⟨hcomb, hflux, ?_⟩
  rw [hcomb.deriv, hflux.deriv, hdxφ.deriv]
  ring

/-- Combining the $1/\alpha$-weighted pressure total-energy equation and the $1/(1-\alpha)$-weighted
advection total-energy equation yields the $\alpha$-averaged total-energy equation with potential
work source $-\rho^P u^P \partial_x \phi$. -/
theorem relaxed_combined_energy
    (α ν : ℝ) {x t dxPiUP dxAdv dφ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ρP ρA uP EP EA piP : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hP : HasDerivAt (fun s ↦ ρP x s * EP x s)
      (ν * (α * (ρP x t * EP x t) + (1 - α) * (ρA x t * EA x t) - ρP x t * EP x t) -
        (1 / α) * dxPiUP - (1 / α) * (ρP x t * uP x t * dφ)) t)
    (hA : HasDerivAt (fun s ↦ ρA x s * EA x s)
      (ν * (α * (ρP x t * EP x t) + (1 - α) * (ρA x t * EA x t) - ρA x t * EA x t) -
        (1 / (1 - α)) * dxAdv) t)
    (hdxPiUP : HasDerivAt (fun y ↦ piP y t * uP y t) dxPiUP x)
    (hdxAdv : HasDerivAt (fun y ↦ ρA y t * EA y t * uP y t) dxAdv x)
    (hdxφ : HasDerivAt φ dφ x) :
    HasDerivAt (fun s ↦ α * (ρP x s * EP x s) + (1 - α) * (ρA x s * EA x s))
        (-(dxAdv + dxPiUP) - ρP x t * uP x t * dφ) t ∧
      HasDerivAt (fun y ↦ ρA y t * EA y t * uP y t + piP y t * uP y t) (dxAdv + dxPiUP) x ∧
      deriv (fun s ↦ α * (ρP x s * EP x s) + (1 - α) * (ρA x s * EA x s)) t +
        deriv (fun y ↦ ρA y t * EA y t * uP y t + piP y t * uP y t) x =
        -(ρP x t * uP x t * deriv φ x) := by
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hcomb : HasDerivAt (fun s ↦ α * (ρP x s * EP x s) + (1 - α) * (ρA x s * EA x s))
      (α * (ν * (α * (ρP x t * EP x t) + (1 - α) * (ρA x t * EA x t) - ρP x t * EP x t) -
          (1 / α) * dxPiUP - (1 / α) * (ρP x t * uP x t * dφ)) +
        (1 - α) * (ν * (α * (ρP x t * EP x t) + (1 - α) * (ρA x t * EA x t) - ρA x t * EA x t) -
          (1 / (1 - α)) * dxAdv)) t :=
    (hP.const_mul α).add (hA.const_mul (1 - α))
  have hval : α * (ν * (α * (ρP x t * EP x t) + (1 - α) * (ρA x t * EA x t) - ρP x t * EP x t) -
        (1 / α) * dxPiUP - (1 / α) * (ρP x t * uP x t * dφ)) +
      (1 - α) * (ν * (α * (ρP x t * EP x t) + (1 - α) * (ρA x t * EA x t) - ρA x t * EA x t) -
        (1 / (1 - α)) * dxAdv) = -(dxAdv + dxPiUP) - ρP x t * uP x t * dφ := by
    field_simp [hα0, h1α]
    ring
  rw [hval] at hcomb
  have hflux : HasDerivAt (fun y ↦ ρA y t * EA y t * uP y t + piP y t * uP y t)
      (dxAdv + dxPiUP) x :=
    hdxAdv.add hdxPiUP
  refine ⟨hcomb, hflux, ?_⟩
  rw [hcomb.deriv, hflux.deriv, hdxφ.deriv]
  ring

/-- Combining the $1/\alpha$-weighted pressure surrogate-pressure equation and the
$1/(1-\alpha)$-weighted advection surrogate-pressure equation yields the $\alpha$-averaged
surrogate-pressure relaxation equation. -/
theorem relaxed_combined_pressure
    (α ν a : ℝ) {x t dxAuP dxAdv : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ρP ρA uP uA EP EA piP piA : ℝ → ℝ → ℝ} (pEOS : ℝ → ℝ → ℝ)
    (hP : HasDerivAt (fun s ↦ ρP x s * piP x s)
      (ν * (pEOS (1 / ρP x t) (EP x t - uP x t ^ 2 / 2) - piP x t) - (1 / α) * dxAuP) t)
    (hA : HasDerivAt (fun s ↦ ρA x s * piA x s)
      (ν * (pEOS (1 / ρA x t) (EA x t - uA x t ^ 2 / 2) - piA x t) - (1 / (1 - α)) * dxAdv) t)
    (hdxAuP : HasDerivAt (fun y ↦ a ^ 2 * uP y t) dxAuP x)
    (hdxAdv : HasDerivAt (fun y ↦ ρA y t * piA y t * uP y t) dxAdv x) :
    HasDerivAt (fun s ↦ α * (ρP x s * piP x s) + (1 - α) * (ρA x s * piA x s))
        (ν * (α * pEOS (1 / ρP x t) (EP x t - uP x t ^ 2 / 2) +
            (1 - α) * pEOS (1 / ρA x t) (EA x t - uA x t ^ 2 / 2) -
            α * piP x t - (1 - α) * piA x t) - (dxAdv + dxAuP)) t ∧
      HasDerivAt (fun y ↦ ρA y t * piA y t * uP y t + a ^ 2 * uP y t) (dxAdv + dxAuP) x ∧
      deriv (fun s ↦ α * (ρP x s * piP x s) + (1 - α) * (ρA x s * piA x s)) t +
        deriv (fun y ↦ ρA y t * piA y t * uP y t + a ^ 2 * uP y t) x =
        ν * (α * pEOS (1 / ρP x t) (EP x t - uP x t ^ 2 / 2) +
          (1 - α) * pEOS (1 / ρA x t) (EA x t - uA x t ^ 2 / 2) -
          α * piP x t - (1 - α) * piA x t) := by
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hcomb : HasDerivAt (fun s ↦ α * (ρP x s * piP x s) + (1 - α) * (ρA x s * piA x s))
      (α * (ν * (pEOS (1 / ρP x t) (EP x t - uP x t ^ 2 / 2) - piP x t) - (1 / α) * dxAuP) +
        (1 - α) * (ν * (pEOS (1 / ρA x t) (EA x t - uA x t ^ 2 / 2) - piA x t) -
          (1 / (1 - α)) * dxAdv)) t :=
    (hP.const_mul α).add (hA.const_mul (1 - α))
  have hval :
      α * (ν * (pEOS (1 / ρP x t) (EP x t - uP x t ^ 2 / 2) - piP x t) - (1 / α) * dxAuP) +
        (1 - α) * (ν * (pEOS (1 / ρA x t) (EA x t - uA x t ^ 2 / 2) - piA x t) -
          (1 / (1 - α)) * dxAdv) =
      ν * (α * pEOS (1 / ρP x t) (EP x t - uP x t ^ 2 / 2) +
          (1 - α) * pEOS (1 / ρA x t) (EA x t - uA x t ^ 2 / 2) -
          α * piP x t - (1 - α) * piA x t) - (dxAdv + dxAuP) := by
    field_simp [hα0, h1α]
    ring
  rw [hval] at hcomb
  have hflux : HasDerivAt (fun y ↦ ρA y t * piA y t * uP y t + a ^ 2 * uP y t)
      (dxAdv + dxAuP) x :=
    hdxAdv.add hdxAuP
  refine ⟨hcomb, hflux, ?_⟩
  rw [hcomb.deriv, hflux.deriv]
  ring

/-- Combining the $1/\alpha$-weighted pressure specific-volume equation and the
$1/(1-\alpha)$-weighted advection specific-volume equation cancels the spatial flux $\partial_x u^P$
and yields the $\alpha$-averaged specific-volume relaxation equation. -/
theorem relaxed_combined_tau
    (α ν : ℝ) {x t dxNegU dxPosU : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {ρP ρA τP τA uP : ℝ → ℝ → ℝ}
    (hP : HasDerivAt (fun s ↦ ρP x s * τP x s)
      (ν * (1 - ρP x t * τP x t) - (1 / α) * dxNegU) t)
    (hA : HasDerivAt (fun s ↦ ρA x s * τA x s)
      (ν * (1 - ρA x t * τA x t) - (1 / (1 - α)) * dxPosU) t)
    (hdxNegU : HasDerivAt (fun y ↦ -uP y t) dxNegU x)
    (hdxPosU : HasDerivAt (fun y ↦ uP y t) dxPosU x) :
    HasDerivAt (fun s ↦ α * (ρP x s * τP x s) + (1 - α) * (ρA x s * τA x s))
        (ν * (1 - α * (ρP x t * τP x t) - (1 - α) * (ρA x t * τA x t))) t ∧
      deriv (fun s ↦ α * (ρP x s * τP x s) + (1 - α) * (ρA x s * τA x s)) t =
        ν * (1 - α * (ρP x t * τP x t) - (1 - α) * (ρA x t * τA x t)) := by
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hsum_zero : (fun y ↦ -uP y t + uP y t) = (fun _ ↦ (0 : ℝ)) := by
    ext y
    ring
  have hdx_sum : HasDerivAt (fun y ↦ -uP y t + uP y t) (dxNegU + dxPosU) x :=
    hdxNegU.add hdxPosU
  rw [hsum_zero] at hdx_sum
  have hcancel : dxNegU + dxPosU = 0 := hdx_sum.unique (hasDerivAt_const x (0 : ℝ))
  have hdxNeg : dxNegU = -dxPosU := eq_neg_of_add_eq_zero_left hcancel
  have hcomb : HasDerivAt (fun s ↦ α * (ρP x s * τP x s) + (1 - α) * (ρA x s * τA x s))
      (α * (ν * (1 - ρP x t * τP x t) - (1 / α) * dxNegU) +
        (1 - α) * (ν * (1 - ρA x t * τA x t) - (1 / (1 - α)) * dxPosU)) t :=
    (hP.const_mul α).add (hA.const_mul (1 - α))
  have hval : α * (ν * (1 - ρP x t * τP x t) - (1 / α) * dxNegU) +
      (1 - α) * (ν * (1 - ρA x t * τA x t) - (1 / (1 - α)) * dxPosU) =
      ν * (1 - α * (ρP x t * τP x t) - (1 - α) * (ρA x t * τA x t)) := by
    rw [hdxNeg]
    field_simp [hα0, h1α]
    ring
  rw [hval] at hcomb
  exact ⟨hcomb, hcomb.deriv⟩

/-- In the off-equilibrium ($\nu = 0$) system for general $\alpha \in (0, 1)$, the weighted
combination $(1 - \alpha)\rho^A \tau^A - \alpha \rho^P \Pi^P / a^2$ is stationary in time. -/
theorem relaxed_offEq_stationary_tau_pi
    (α a : ℝ) {x t dxAuP dxPosU : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ha : a ≠ 0)
    {ρP ρA τA piP uP : ℝ → ℝ → ℝ}
    (hPi : HasDerivAt (fun s ↦ ρP x s * piP x s) (-(1 / α) * dxAuP) t)
    (hτ : HasDerivAt (fun s ↦ ρA x s * τA x s) (-(1 / (1 - α)) * dxPosU) t)
    (hdxAuP : HasDerivAt (fun y ↦ a ^ 2 * uP y t) dxAuP x)
    (hdxPosU : HasDerivAt (fun y ↦ uP y t) dxPosU x) :
    HasDerivAt (fun s ↦ (1 - α) * (ρA x s * τA x s) - α * (ρP x s * piP x s / a ^ 2)) 0 t := by
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hdx_a : HasDerivAt (fun y ↦ a ^ 2 * uP y t) (a ^ 2 * dxPosU) x :=
    hdxPosU.const_mul (a ^ 2)
  have hAuP : dxAuP = a ^ 2 * dxPosU := hdxAuP.unique hdx_a
  have hPidiv : HasDerivAt (fun s ↦ ρP x s * piP x s / a ^ 2)
      ((-(1 / α) * dxAuP) / a ^ 2) t :=
    hPi.div_const (a ^ 2)
  have hcomb : HasDerivAt (fun s ↦ (1 - α) * (ρA x s * τA x s) - α * (ρP x s * piP x s / a ^ 2))
      ((1 - α) * (-(1 / (1 - α)) * dxPosU) - α * ((-(1 / α) * dxAuP) / a ^ 2)) t :=
    (hτ.const_mul (1 - α)).sub (hPidiv.const_mul α)
  have hval : (1 - α) * (-(1 / (1 - α)) * dxPosU) - α * ((-(1 / α) * dxAuP) / a ^ 2) = 0 := by
    rw [hAuP]
    field_simp [hα0, h1α, ha]
    ring
  rwa [hval] at hcomb

/-- Off-equilibrium ($\nu = 0$) acoustic internal-energy and surrogate-pressure identities:
combining the conservative equations for $\rho^P$, $\rho^P u^P$, $\rho^P E^P$, and $\rho^P \Pi^P$
yields $\partial_t(\rho^P e^P) + \frac{1}{\alpha}\Pi^P \partial_x u^P = 0$ (where
$e^P = E^P - (u^P)^2/2$) and $\partial_t(\rho^P \Pi^P / a^2) = -\frac{1}{\alpha}\partial_x u^P$. -/
theorem relaxed_offEq_internal_energy
    (α a : ℝ) {x t dxUP dxPiP dφ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    {ρP uP EP piP : ℝ → ℝ → ℝ} (hρP : ρP x t ≠ 0)
    (hMassP : HasDerivAt (fun s ↦ ρP x s) 0 t)
    (hMomP : HasDerivAt (fun s ↦ ρP x s * uP x s)
      (-(1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) t)
    (hEnP : HasDerivAt (fun s ↦ ρP x s * EP x s)
      (-(1 / α) * (dxPiP * uP x t + piP x t * dxUP) - (1 / α) * (ρP x t * uP x t * dφ)) t)
    (hPiP : HasDerivAt (fun s ↦ ρP x s * piP x s) (-(1 / α) * (a ^ 2 * dxUP)) t)
    (hdxUP : HasDerivAt (fun y ↦ uP y t) dxUP x) :
    HasDerivAt (fun s ↦ ρP x s * (EP x s - uP x s ^ 2 / 2)) (-(1 / α) * (piP x t * dxUP)) t ∧
      HasDerivAt (fun s ↦ ρP x s * piP x s / a ^ 2) (-(1 / α) * dxUP) t ∧
      deriv (fun s ↦ ρP x s * (EP x s - uP x s ^ 2 / 2)) t +
        (1 / α) * piP x t * deriv (fun y ↦ uP y t) x = 0 ∧
      deriv (fun s ↦ ρP x s * piP x s / a ^ 2) t = -(1 / α) * deriv (fun y ↦ uP y t) x := by
  have hInvρ : HasDerivAt (fun s ↦ (ρP x s)⁻¹) 0 t :=
    (hMassP.inv hρP).congr_deriv (by ring)
  have huP_t : HasDerivAt (fun s ↦ uP x s)
      ((-(1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) / ρP x t) t := by
    have hq : HasDerivAt (fun s ↦ (ρP x s * uP x s) * (ρP x s)⁻¹)
        ((-(1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) * (ρP x t)⁻¹ +
          (ρP x t * uP x t) * 0) t :=
      hMomP.mul hInvρ
    have hcongr : (fun s ↦ (ρP x s * uP x s) * (ρP x s)⁻¹) =ᶠ[nhds t] (fun s ↦ uP x s) := by
      filter_upwards [hMassP.continuousAt.tendsto.eventually_ne hρP] with s hs
      field_simp [hs]
    exact (hq.congr_of_eventuallyEq hcongr.symm).congr_deriv (by field_simp [hρP]; ring)
  have hKin : HasDerivAt (fun s ↦ ρP x s * (uP x s ^ 2 / 2))
      (uP x t * (-(1 / α) * dxPiP - (1 / α) * (ρP x t * dφ))) t := by
    have hsq : HasDerivAt (fun s ↦ uP x s ^ 2 / 2)
        (uP x t * ((-(1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) / ρP x t)) t := by
      have hp := (huP_t.pow 2).div_const 2
      exact hp.congr_deriv (by ring)
    have hprod := hMassP.mul hsq
    exact hprod.congr_deriv (by field_simp [hρP]; ring)
  have heP : HasDerivAt (fun s ↦ ρP x s * (EP x s - uP x s ^ 2 / 2))
      (-(1 / α) * (piP x t * dxUP)) t := by
    have hsub : HasDerivAt (fun s ↦ ρP x s * EP x s - ρP x s * (uP x s ^ 2 / 2)) _ t :=
      hEnP.sub hKin
    have hfun : (fun s ↦ ρP x s * EP x s - ρP x s * (uP x s ^ 2 / 2)) =
        (fun s ↦ ρP x s * (EP x s - uP x s ^ 2 / 2)) := by
      ext s; ring
    rw [hfun] at hsub
    exact hsub.congr_deriv (by field_simp [hα]; ring)
  have hPi_div : HasDerivAt (fun s ↦ ρP x s * piP x s / a ^ 2) (-(1 / α) * dxUP) t :=
    (hPiP.div_const (a ^ 2)).congr_deriv (by field_simp [hα, ha])
  refine ⟨heP, hPi_div, ?_, ?_⟩
  · rw [heP.deriv, hdxUP.deriv]; ring
  · rw [hPi_div.deriv, hdxUP.deriv]

/-- Stationary acoustic invariants in the off-equilibrium ($\nu = 0$) pressure subsystem:
$\partial_t [e^P - (\Pi^P)^2 / (2a^2)] = 0$ and $\partial_t [\mathcal{T}^P + \Pi^P / a^2] = 0$. -/
theorem relaxed_offEq_stationary_invariants
    (α a : ℝ) {x t dxUP dxPiP dφ : ℝ} (hα : α ≠ 0) (ha : a ≠ 0)
    {ρP uP EP piP τP : ℝ → ℝ → ℝ} (hρP : ρP x t ≠ 0)
    (hMassP : HasDerivAt (fun s ↦ ρP x s) 0 t)
    (hMomP : HasDerivAt (fun s ↦ ρP x s * uP x s)
      (-(1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) t)
    (hEnP : HasDerivAt (fun s ↦ ρP x s * EP x s)
      (-(1 / α) * (dxPiP * uP x t + piP x t * dxUP) - (1 / α) * (ρP x t * uP x t * dφ)) t)
    (hPiP : HasDerivAt (fun s ↦ ρP x s * piP x s) (-(1 / α) * (a ^ 2 * dxUP)) t)
    (hTauP : HasDerivAt (fun s ↦ ρP x s * τP x s) (-(1 / α) * (-dxUP)) t)
    (hdxUP : HasDerivAt (fun y ↦ uP y t) dxUP x) :
    HasDerivAt (fun s ↦ (EP x s - uP x s ^ 2 / 2) - piP x s ^ 2 / (2 * a ^ 2)) 0 t ∧
      HasDerivAt (fun s ↦ τP x s + piP x s / a ^ 2) 0 t ∧
      deriv (fun s ↦ (EP x s - uP x s ^ 2 / 2) - piP x s ^ 2 / (2 * a ^ 2)) t = 0 ∧
      deriv (fun s ↦ τP x s + piP x s / a ^ 2) t = 0 := by
  obtain ⟨hRhoE, _, _, _⟩ :=
    relaxed_offEq_internal_energy α a hα ha hρP hMassP hMomP hEnP hPiP hdxUP
  have hInvρ : HasDerivAt (fun s ↦ (ρP x s)⁻¹) 0 t :=
    (hMassP.inv hρP).congr_deriv (by ring)
  have he_t : HasDerivAt (fun s ↦ EP x s - uP x s ^ 2 / 2)
      (-(1 / α) * (piP x t * dxUP) / ρP x t) t := by
    have hq := hRhoE.mul hInvρ
    have hcongr : (fun s ↦ (ρP x s * (EP x s - uP x s ^ 2 / 2)) * (ρP x s)⁻¹) =ᶠ[nhds t]
        (fun s ↦ EP x s - uP x s ^ 2 / 2) := by
      filter_upwards [hMassP.continuousAt.tendsto.eventually_ne hρP] with s hs
      field_simp [hs]
    exact (hq.congr_of_eventuallyEq hcongr.symm).congr_deriv (by field_simp [hρP]; ring)
  have hpi_t : HasDerivAt (fun s ↦ piP x s) (-(a ^ 2 * dxUP) / (α * ρP x t)) t := by
    have hq := hPiP.mul hInvρ
    have hcongr : (fun s ↦ (ρP x s * piP x s) * (ρP x s)⁻¹) =ᶠ[nhds t] (fun s ↦ piP x s) := by
      filter_upwards [hMassP.continuousAt.tendsto.eventually_ne hρP] with s hs
      field_simp [hs]
    exact (hq.congr_of_eventuallyEq hcongr.symm).congr_deriv (by field_simp [hα, hρP]; ring)
  have htau_t : HasDerivAt (fun s ↦ τP x s) (dxUP / (α * ρP x t)) t := by
    have hq := hTauP.mul hInvρ
    have hcongr : (fun s ↦ (ρP x s * τP x s) * (ρP x s)⁻¹) =ᶠ[nhds t] (fun s ↦ τP x s) := by
      filter_upwards [hMassP.continuousAt.tendsto.eventually_ne hρP] with s hs
      field_simp [hs]
    exact (hq.congr_of_eventuallyEq hcongr.symm).congr_deriv (by field_simp [hα, hρP]; ring)
  have hpi_sq : HasDerivAt (fun s ↦ piP x s ^ 2 / (2 * a ^ 2))
      (-(1 / α) * (piP x t * dxUP) / ρP x t) t := by
    have hp := (hpi_t.pow 2).div_const (2 * a ^ 2)
    exact hp.congr_deriv (by field_simp [hα, ha, hρP]; ring)
  have hinv1 : HasDerivAt (fun s ↦ (EP x s - uP x s ^ 2 / 2) - piP x s ^ 2 / (2 * a ^ 2)) 0 t :=
    (he_t.sub hpi_sq).congr_deriv (by ring)
  have hinv2 : HasDerivAt (fun s ↦ τP x s + piP x s / a ^ 2) 0 t :=
    (htau_t.add (hpi_t.div_const (a ^ 2))).congr_deriv (by field_simp [hα, ha, hρP]; ring)
  exact ⟨hinv1, hinv2, hinv1.deriv, hinv2.deriv⟩

/-- Non-conservative transport reduction for any advected specific quantity $b^A$ (such as
$u^A, \Pi^A, E^A$) in the off-equilibrium ($\nu = 0$) advection subsystem:
combining $\partial_t \rho^A + \frac{1}{1-\alpha}\partial_x(\rho^A u^P) = 0$ and
$\partial_t(\rho^A b^A) + \frac{1}{1-\alpha}\partial_x(\rho^A b^A u^P) = 0$ gives
$\partial_t b^A + \frac{u^P}{1-\alpha}\partial_x b^A = 0$. -/
theorem relaxed_offEq_advection_transport
    (α : ℝ) {x t dxρA dxUP dxbA : ℝ} (h1α : 1 - α ≠ 0)
    {ρA uP bA : ℝ → ℝ → ℝ} (hρA : ρA x t ≠ 0)
    (hMassA : HasDerivAt (fun s ↦ ρA x s)
      (-(1 / (1 - α)) * (dxρA * uP x t + ρA x t * dxUP)) t)
    (hConsB : HasDerivAt (fun s ↦ ρA x s * bA x s)
      (-(1 / (1 - α)) *
        ((dxρA * bA x t + ρA x t * dxbA) * uP x t + ρA x t * bA x t * dxUP)) t)
    (hdxB : HasDerivAt (fun y ↦ bA y t) dxbA x) :
    HasDerivAt (fun s ↦ bA x s) (-(uP x t / (1 - α)) * dxbA) t ∧
      deriv (fun s ↦ bA x s) t + (uP x t / (1 - α)) * deriv (fun y ↦ bA y t) x = 0 := by
  have hInvρA : HasDerivAt (fun s ↦ (ρA x s)⁻¹)
      (-((-(1 / (1 - α)) * (dxρA * uP x t + ρA x t * dxUP))) / ρA x t ^ 2) t :=
    hMassA.inv hρA
  have hprod := hConsB.mul hInvρA
  have hcongr : (fun s ↦ (ρA x s * bA x s) * (ρA x s)⁻¹) =ᶠ[nhds t] (fun s ↦ bA x s) := by
    filter_upwards [hMassA.continuousAt.tendsto.eventually_ne hρA] with s hs
    field_simp [hs]
  have hb_t : HasDerivAt (fun s ↦ bA x s) (-(uP x t / (1 - α)) * dxbA) t :=
    (hprod.congr_of_eventuallyEq hcongr.symm).congr_deriv (by field_simp [h1α, hρA]; ring)
  refine ⟨hb_t, ?_⟩
  rw [hb_t.deriv, hdxB.deriv]
  ring

/-! ### 2. The 11-component quasilinear system and 11x11 matrix (Appendix D) -/

/-- Nonlinear change-of-variables vector $\mathbf{W} = (u^P, \Pi^P, \rho^P, \phi,
e^P - (\Pi^P)^2/(2a^2), \mathcal{T}^P + \Pi^P/a^2,
(1-\alpha)\rho^A\mathcal{T}^A - \alpha\rho^P\Pi^P/a^2, u^A, \Pi^A, E^A, \rho^A)^T$
transforming the off-equilibrium ($\nu = 0$) relaxation PDE into quasilinear form. -/
def relaxationState (α a ρP uP EP piP τP φ ρA uA EA piA τA : ℝ) : Fin 11 → ℝ := fun i ↦
  match i.1 with
  | 0 => uP
  | 1 => piP
  | 2 => ρP
  | 3 => φ
  | 4 => (EP - uP ^ 2 / 2) - piP ^ 2 / (2 * a ^ 2)
  | 5 => τP + piP / a ^ 2
  | 6 => (1 - α) * (ρA * τA) - α * (ρP * piP / a ^ 2)
  | 7 => uA
  | 8 => piA
  | 9 => EA
  | 10 => ρA
  | _ => 0

/-- Definitional entry lemma for `relaxationState`. -/
@[simp]
theorem relaxationState_apply (α a ρP uP EP piP τP φ ρA uA EA piA τA : ℝ) (i : Fin 11) :
    relaxationState α a ρP uP EP piP τP φ ρA uA EA piA τA i =
      match i.1 with
      | 0 => uP
      | 1 => piP
      | 2 => ρP
      | 3 => φ
      | 4 => (EP - uP ^ 2 / 2) - piP ^ 2 / (2 * a ^ 2)
      | 5 => τP + piP / a ^ 2
      | 6 => (1 - α) * (ρA * τA) - α * (ρP * piP / a ^ 2)
      | 7 => uA
      | 8 => piA
      | 9 => EA
      | 10 => ρA
      | _ => 0 :=
  rfl

/-- Quasilinear matrix $M(W)$ of the off-equilibrium ($\nu = 0$) relaxation system in the
variables $(u^P, \Pi^P, \rho^P, \phi, e^P - (\Pi^P)^2/(2a^2), \tau^P + \Pi^P/a^2,
(1-\alpha)\rho^A\tau^A - \alpha\rho^P\Pi^P/a^2, u^A, \Pi^A, E^A, \rho^A)^T$,
parametrized by $\alpha \in (0, 1)$. -/
def relaxationMatrix (α a ρP uP ρA : ℝ) : Matrix (Fin 11) (Fin 11) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 1 / (α * ρP)
    | 0, 3 => 1 / α
    | 1, 0 => a ^ 2 / (α * ρP)
    | 7, 7 => uP / (1 - α)
    | 8, 8 => uP / (1 - α)
    | 9, 9 => uP / (1 - α)
    | 10, 0 => ρA / (1 - α)
    | 10, 10 => uP / (1 - α)
    | _, _ => 0

/-- Definitional entry lemma for `relaxationMatrix`. -/
@[simp]
theorem relaxationMatrix_apply (α a ρP uP ρA : ℝ) (i j : Fin 11) :
    relaxationMatrix α a ρP uP ρA i j =
      match i.1, j.1 with
      | 0, 1 => 1 / (α * ρP)
      | 0, 3 => 1 / α
      | 1, 0 => a ^ 2 / (α * ρP)
      | 7, 7 => uP / (1 - α)
      | 8, 8 => uP / (1 - α)
      | 9, 9 => uP / (1 - α)
      | 10, 0 => ρA / (1 - α)
      | 10, 10 => uP / (1 - α)
      | _, _ => 0 :=
  rfl

/-- Equivalence reduction from the conservative off-equilibrium ($\nu = 0$) relaxation PDEs
to the 11-component quasilinear system $\partial_t \mathbf{W}_i +
(\mathbf{M}(\mathbf{W})\partial_x \mathbf{W})_i = 0$ for every component
$i \in \mathrm{Fin}\,11$. -/
theorem relaxed_offEq_quasilinear
    (α a : ℝ) {x t dxUP dxPiP dφ dxρA dxuA dxEA dxpiA : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (ha : a ≠ 0)
    {ρP uP EP piP τP ρA uA EA piA τA : ℝ → ℝ → ℝ} {φ : ℝ → ℝ}
    (hρP : ρP x t ≠ 0) (hρA : ρA x t ≠ 0)
    (hMassP : HasDerivAt (fun s ↦ ρP x s) 0 t)
    (hMomP : HasDerivAt (fun s ↦ ρP x s * uP x s)
      (-(1 / α) * dxPiP - (1 / α) * (ρP x t * dφ)) t)
    (hEnP : HasDerivAt (fun s ↦ ρP x s * EP x s)
      (-(1 / α) * (dxPiP * uP x t + piP x t * dxUP) - (1 / α) * (ρP x t * uP x t * dφ)) t)
    (hPiP : HasDerivAt (fun s ↦ ρP x s * piP x s) (-(1 / α) * (a ^ 2 * dxUP)) t)
    (hTauP : HasDerivAt (fun s ↦ ρP x s * τP x s) (-(1 / α) * (-dxUP)) t)
    (hMassA : HasDerivAt (fun s ↦ ρA x s)
      (-(1 / (1 - α)) * (dxρA * uP x t + ρA x t * dxUP)) t)
    (hMomA : HasDerivAt (fun s ↦ ρA x s * uA x s)
      (-(1 / (1 - α)) * ((dxρA * uA x t + ρA x t * dxuA) * uP x t + ρA x t * uA x t * dxUP)) t)
    (hEnA : HasDerivAt (fun s ↦ ρA x s * EA x s)
      (-(1 / (1 - α)) * ((dxρA * EA x t + ρA x t * dxEA) * uP x t + ρA x t * EA x t * dxUP)) t)
    (hPiA : HasDerivAt (fun s ↦ ρA x s * piA x s)
      (-(1 / (1 - α)) * ((dxρA * piA x t + ρA x t * dxpiA) * uP x t + ρA x t * piA x t * dxUP)) t)
    (hTauA : HasDerivAt (fun s ↦ ρA x s * τA x s) (-(1 / (1 - α)) * dxUP) t)
    (hdxUP : HasDerivAt (fun y ↦ uP y t) dxUP x)
    (hdxPiP : HasDerivAt (fun y ↦ piP y t) dxPiP x)
    (hdxφ : HasDerivAt φ dφ x)
    (hdxρA : HasDerivAt (fun y ↦ ρA y t) dxρA x)
    (hdxuA : HasDerivAt (fun y ↦ uA y t) dxuA x)
    (hdxEA : HasDerivAt (fun y ↦ EA y t) dxEA x)
    (hdxpiA : HasDerivAt (fun y ↦ piA y t) dxpiA x) :
    let W := fun y s ↦ relaxationState α a (ρP y s) (uP y s) (EP y s) (piP y s) (τP y s)
      (φ y) (ρA y s) (uA y s) (EA y s) (piA y s) (τA y s)
    let M := relaxationMatrix α a (ρP x t) (uP x t) (ρA x t)
    let dxW : Fin 11 → ℝ := fun j ↦ deriv (fun y ↦ W y t j) x
    ∀ i : Fin 11,
      HasDerivAt (fun s ↦ W x s i) (-(M *ᵥ dxW) i) t ∧
        deriv (fun s ↦ W x s i) t + (M *ᵥ dxW) i = 0 := by
  dsimp only
  let W := fun y s ↦ relaxationState α a (ρP y s) (uP y s) (EP y s) (piP y s) (τP y s)
    (φ y) (ρA y s) (uA y s) (EA y s) (piA y s) (τA y s)
  let M := relaxationMatrix α a (ρP x t) (uP x t) (ρA x t)
  let dxW : Fin 11 → ℝ := fun j ↦ deriv (fun y ↦ W y t j) x
  have hα0 : α ≠ 0 := ne_of_gt hα.1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
  have hdxW0 : dxW 0 = dxUP := by dsimp [dxW, W]; exact hdxUP.deriv
  have hdxW1 : dxW 1 = dxPiP := by dsimp [dxW, W]; exact hdxPiP.deriv
  have hdxW3 : dxW 3 = dφ := by dsimp [dxW, W]; exact hdxφ.deriv
  have hdxW7 : dxW 7 = dxuA := by dsimp [dxW, W]; exact hdxuA.deriv
  have hdxW8 : dxW 8 = dxpiA := by dsimp [dxW, W]; exact hdxpiA.deriv
  have hdxW9 : dxW 9 = dxEA := by dsimp [dxW, W]; exact hdxEA.deriv
  have hdxW10 : dxW 10 = dxρA := by dsimp [dxW, W]; exact hdxρA.deriv
  have hsum11 : ∀ f : Fin 11 → ℝ, ∑ j : Fin 11, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f ↦ by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 +
        (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + 0)))))))))) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10
    ring
  have hInvρP : HasDerivAt (fun s ↦ (ρP x s)⁻¹) 0 t :=
    (hMassP.inv hρP).congr_deriv (by ring)
  have huP_t : HasDerivAt (fun s ↦ uP x s)
      (-(1 / (α * ρP x t) * dxPiP + (1 / α) * dφ)) t := by
    have hq := hMomP.mul hInvρP
    have hcongr : (fun s ↦ (ρP x s * uP x s) * (ρP x s)⁻¹) =ᶠ[nhds t] (fun s ↦ uP x s) := by
      filter_upwards [hMassP.continuousAt.tendsto.eventually_ne hρP] with s hs
      field_simp [hs]
    exact (hq.congr_of_eventuallyEq hcongr.symm).congr_deriv (by field_simp [hα0, hρP]; ring)
  have hpiP_t : HasDerivAt (fun s ↦ piP x s) (-((a ^ 2 / (α * ρP x t)) * dxUP)) t := by
    have hq := hPiP.mul hInvρP
    have hcongr : (fun s ↦ (ρP x s * piP x s) * (ρP x s)⁻¹) =ᶠ[nhds t] (fun s ↦ piP x s) := by
      filter_upwards [hMassP.continuousAt.tendsto.eventually_ne hρP] with s hs
      field_simp [hs]
    exact (hq.congr_of_eventuallyEq hcongr.symm).congr_deriv (by field_simp [hα0, hρP]; ring)
  obtain ⟨hinv4, hinv5, _, _⟩ :=
    relaxed_offEq_stationary_invariants α a hα0 ha hρP hMassP hMomP hEnP hPiP hTauP hdxUP
  have hinv6 : HasDerivAt
      (fun s ↦ (1 - α) * (ρA x s * τA x s) - α * (ρP x s * piP x s / a ^ 2)) 0 t :=
    relaxed_offEq_stationary_tau_pi α a hα ha hPiP hTauA (hdxUP.const_mul (a ^ 2)) hdxUP
  have huA_t := (relaxed_offEq_advection_transport α h1α hρA hMassA hMomA hdxuA).1
  have hpiA_t := (relaxed_offEq_advection_transport α h1α hρA hMassA hPiA hdxpiA).1
  have hEA_t := (relaxed_offEq_advection_transport α h1α hρA hMassA hEnA hdxEA).1
  intro i
  suffices h : HasDerivAt (fun s ↦ W x s i) (-(M *ᵥ dxW) i) t by
    exact ⟨h, by rw [h.deriv]; ring⟩
  fin_cases i
  · exact huP_t.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply, hdxW1, hdxW3]
      norm_num)
  · exact hpiP_t.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply, hdxW0]
      norm_num)
  · exact hMassP.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply]
      norm_num)
  · exact (hasDerivAt_const t (φ x)).congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply]
      norm_num)
  · exact hinv4.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply]
      norm_num)
  · exact hinv5.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply]
      norm_num)
  · exact hinv6.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply]
      norm_num)
  · exact huA_t.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply, hdxW7]
      norm_num)
  · exact hpiA_t.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply, hdxW8]
      norm_num)
  · exact hEA_t.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply, hdxW9]
      norm_num)
  · exact hMassA.congr_deriv (by
      simp only [M, Matrix.mulVec, dotProduct, hsum11, relaxationMatrix_apply, hdxW0, hdxW10]
      norm_num; field_simp [h1α]; ring)

/-- At $\alpha = 1/2$, `relaxationMatrix` equals the symmetric off-equilibrium matrix
with $1/\alpha = 1/(1-\alpha) = 2$. -/
theorem relaxationMatrix_half (a ρP uP ρA : ℝ) :
    relaxationMatrix (1 / 2) a ρP uP ρA =
      Matrix.of fun i j : Fin 11 ↦
        match i.1, j.1 with
        | 0, 1 => 2 / ρP
        | 0, 3 => 2
        | 1, 0 => 2 * a ^ 2 / ρP
        | 7, 7 => 2 * uP
        | 8, 8 => 2 * uP
        | 9, 9 => 2 * uP
        | 10, 0 => 2 * ρA
        | 10, 10 => 2 * uP
        | _, _ => 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | (simp only [relaxationMatrix_apply, Matrix.of_apply, div_eq_mul_inv, mul_inv]
       norm_num
       first | done | ring)


end Papers.arxiv_2203_14596
