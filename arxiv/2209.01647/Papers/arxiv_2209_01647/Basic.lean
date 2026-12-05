module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Supersymmetry and
   Convection-Diffusion-Reaction equations", arXiv:2209.01647 (v1),
   https://arxiv.org/abs/2209.01647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.TimeDependentDarboux
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Convection–Diffusion–Reaction Equations and Time-Dependent Darboux Ansatz

Core `(1+1)`-dimensional Convection–Diffusion–Reaction (CDR) and Fokker–Planck PDE predicates,
the exponential prepotential transformation relating CDR equations to imaginary-time Schrödinger
equations, the general time-dependent Darboux partner CDR construction, and the phase reduction
for spatially homogeneous reaction coefficients.

## Main declarations

- `Papers.arxiv_2209_01647.IsGeneralCDRSolAt`, `IsGeneralCDRSolOn`: general `(1+1)`D CDR
  equation `∂_t P = -∂_x(C P) + ∂_x(D ∂_x P) + R(P, x, t)`.
- `Papers.arxiv_2209_01647.IsCDRSolAt`, `IsCDRSolOn`: unit-diffusion linear CDR equation
  (`D = 1`, `R = r P`).
- `Papers.arxiv_2209_01647.IsFPESolAt`, `IsFPESolOn`: Fokker–Planck equation (`r = 0`).
- `Papers.arxiv_2209_01647.prepotentialConvection`, `cdrPotential`,
  `isCDRSolAt_exp_neg_mul_iff`, `isImaginaryTimeSchrodingerAt_exp_mul_iff`.
- `Papers.arxiv_2209_01647.darbouxPartnerCDR`, `darbouxPartnerCDR_isCDRSolOn`.
- `Papers.arxiv_2209_01647.isCDRSolAt_exp_mul_iff_isFPESolAt`,
  `isCDRSolOn_exp_integral_iff_isFPESolOn`.

## Source correspondence

- `main.tex` (`arXiv:2209.01647v1`):
  - Section 1, Eq. (1) (`IsGeneralCDRSolAt`, `IsGeneralCDRSolOn`).
  - Section 2, Eqs. (2)–(9) (`IsCDRSolAt`, `prepotentialConvection`, `cdrPotential`,
    `isCDRSolAt_exp_neg_mul_iff`, `darbouxPartnerCDR_isCDRSolOn`).
  - Section 4, phase transformation for `r(x, t) = r(t)` (`isCDRSolAt_exp_mul_iff_isFPESolAt`,
    `isCDRSolOn_exp_integral_iff_isFPESolOn`).
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2209_01647

/-! ### CDR and Fokker–Planck PDE Predicates -/

section Equations

/-- General `(1+1)`-dimensional Convection–Diffusion–Reaction (CDR) equation at `(x, t)`:
`∂_t P = -∂_x (C P) + ∂_x (D ∂_x P) + R(P, x, t)`. -/
def IsGeneralCDRSolAt (P C D : ℝ → ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (x t : ℝ) : Prop :=
  PDE.timeDeriv P x t =
    -PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t +
      PDE.spaceDeriv (fun ξ τ ↦ D ξ τ * PDE.spaceDeriv P ξ τ) x t + R P x t

/-- Definitional formula for `IsGeneralCDRSolAt`. -/
theorem isGeneralCDRSolAt_def (P C D : ℝ → ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (x t : ℝ) :
    IsGeneralCDRSolAt P C D R x t =
      (PDE.timeDeriv P x t =
        -PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t +
          PDE.spaceDeriv (fun ξ τ ↦ D ξ τ * PDE.spaceDeriv P ξ τ) x t + R P x t) := by rfl

/-- Simplification lemma for `IsGeneralCDRSolAt`. -/
@[simp, grind =]
theorem isGeneralCDRSolAt_iff {P C D : ℝ → ℝ → ℝ} {R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {x t : ℝ} :
    IsGeneralCDRSolAt P C D R x t ↔
      PDE.timeDeriv P x t =
        -PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t +
          PDE.spaceDeriv (fun ξ τ ↦ D ξ τ * PDE.spaceDeriv P ξ τ) x t + R P x t := by
  exact Iff.rfl

/-- Domain-wide general `(1+1)`D CDR equation on `U ×ˢ T`. -/
def IsGeneralCDRSolOn (P C D : ℝ → ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (U T : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ T, IsGeneralCDRSolAt P C D R x t

/-- Definitional formula for `IsGeneralCDRSolOn`. -/
theorem isGeneralCDRSolOn_def (P C D : ℝ → ℝ → ℝ) (R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)
    (U T : Set ℝ) :
    IsGeneralCDRSolOn P C D R U T =
      (∀ x ∈ U, ∀ t ∈ T, IsGeneralCDRSolAt P C D R x t) := by rfl

/-- Simplification lemma for `IsGeneralCDRSolOn`. -/
@[simp, grind =]
theorem isGeneralCDRSolOn_iff {P C D : ℝ → ℝ → ℝ} {R : (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ}
    {U T : Set ℝ} :
    IsGeneralCDRSolOn P C D R U T ↔ ∀ x ∈ U, ∀ t ∈ T, IsGeneralCDRSolAt P C D R x t := by
  exact Iff.rfl

/-- Unit-diffusion linear `(1+1)`D CDR equation at `(x, t)`:
`∂_t P = -∂_x (C P) + ∂_x^2 P + r P`. -/
def IsCDRSolAt (P C r : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  PDE.timeDeriv P x t =
    -PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t + PDE.spaceSecondDeriv P x t +
      r x t * P x t

/-- Definitional formula for `IsCDRSolAt`. -/
theorem isCDRSolAt_def (P C r : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsCDRSolAt P C r x t =
      (PDE.timeDeriv P x t =
        -PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t + PDE.spaceSecondDeriv P x t +
          r x t * P x t) := by rfl

/-- Simplification lemma for `IsCDRSolAt`. -/
@[simp, grind =]
theorem isCDRSolAt_iff {P C r : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsCDRSolAt P C r x t ↔
      PDE.timeDeriv P x t =
        -PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t + PDE.spaceSecondDeriv P x t +
          r x t * P x t := by
  exact Iff.rfl

/-- Domain-wide unit-diffusion linear CDR equation on `U ×ˢ T`. -/
def IsCDRSolOn (P C r : ℝ → ℝ → ℝ) (U T : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ T, IsCDRSolAt P C r x t

/-- Definitional formula for `IsCDRSolOn`. -/
theorem isCDRSolOn_def (P C r : ℝ → ℝ → ℝ) (U T : Set ℝ) :
    IsCDRSolOn P C r U T = (∀ x ∈ U, ∀ t ∈ T, IsCDRSolAt P C r x t) := by rfl

/-- Simplification lemma for `IsCDRSolOn`. -/
@[simp, grind =]
theorem isCDRSolOn_iff {P C r : ℝ → ℝ → ℝ} {U T : Set ℝ} :
    IsCDRSolOn P C r U T ↔ ∀ x ∈ U, ∀ t ∈ T, IsCDRSolAt P C r x t := by
  exact Iff.rfl

/-- `IsCDRSolAt` coincides with `IsGeneralCDRSolAt` for `D ≡ 1` and `R(P, x, t) = r(x, t) P(x, t)`.
-/
theorem isCDRSolAt_iff_isGeneralCDRSolAt (P C r : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsCDRSolAt P C r x t ↔
      IsGeneralCDRSolAt P C (fun _ _ ↦ 1) (fun Q ξ τ ↦ r ξ τ * Q ξ τ) x t := by
  simp [isCDRSolAt_iff, isGeneralCDRSolAt_iff, PDE.spaceSecondDeriv_apply, PDE.spaceDeriv_apply]

/-- Fokker–Planck equation with unit diffusion and convection `C` (`r = 0`). -/
def IsFPESolAt (P C : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  IsCDRSolAt P C 0 x t

/-- Definitional formula for `IsFPESolAt`. -/
theorem isFPESolAt_def (P C : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsFPESolAt P C x t = IsCDRSolAt P C 0 x t := by rfl

/-- Simplification lemma for `IsFPESolAt`. -/
@[simp, grind =]
theorem isFPESolAt_iff {P C : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsFPESolAt P C x t ↔
      PDE.timeDeriv P x t =
        -PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * P ξ τ) x t + PDE.spaceSecondDeriv P x t := by
  simp [IsFPESolAt, isCDRSolAt_iff]

/-- Domain-wide Fokker–Planck equation on `U ×ˢ T`. -/
def IsFPESolOn (P C : ℝ → ℝ → ℝ) (U T : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ T, IsFPESolAt P C x t

/-- Definitional formula for `IsFPESolOn`. -/
theorem isFPESolOn_def (P C : ℝ → ℝ → ℝ) (U T : Set ℝ) :
    IsFPESolOn P C U T = (∀ x ∈ U, ∀ t ∈ T, IsFPESolAt P C x t) := by rfl

/-- Simplification lemma for `IsFPESolOn`. -/
@[simp, grind =]
theorem isFPESolOn_iff {P C : ℝ → ℝ → ℝ} {U T : Set ℝ} :
    IsFPESolOn P C U T ↔ ∀ x ∈ U, ∀ t ∈ T, IsFPESolAt P C x t := by
  exact Iff.rfl

/-- Prepotential convection coefficient `C(x, t) = -2 ∂_x W(x, t)`. -/
noncomputable def prepotentialConvection (W : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  -2 * PDE.spaceDeriv W x t

/-- Definitional formula for `prepotentialConvection`. -/
theorem prepotentialConvection_def (W : ℝ → ℝ → ℝ) :
    prepotentialConvection W = fun x t ↦ -2 * PDE.spaceDeriv W x t := by rfl

/-- Pointwise evaluation formula for `prepotentialConvection`. -/
@[simp, grind =]
theorem prepotentialConvection_apply (W : ℝ → ℝ → ℝ) (x t : ℝ) :
    prepotentialConvection W x t = -2 * PDE.spaceDeriv W x t := by rfl

/-- Schrödinger potential induced by prepotential `W` and reaction `r`:
`V = (∂_x W)^2 - ∂_x^2 W - ∂_t W - r`. -/
noncomputable def cdrPotential (W r : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t - PDE.timeDeriv W x t - r x t

/-- Definitional formula for `cdrPotential`. -/
theorem cdrPotential_def (W r : ℝ → ℝ → ℝ) :
    cdrPotential W r = fun x t ↦
      (PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t - PDE.timeDeriv W x t - r x t := by
  rfl

/-- Pointwise evaluation formula for `cdrPotential`. -/
@[simp, grind =]
theorem cdrPotential_apply (W r : ℝ → ℝ → ℝ) (x t : ℝ) :
    cdrPotential W r x t =
      (PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t - PDE.timeDeriv W x t - r x t := by
  rfl

end Equations

/-! ### Exponential Prepotential Ansatz and Darboux Partner CDR -/

section Ansatz

private lemma contDiffAt_two_deriv_of_slice {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ f ξ ∧ DifferentiableAt ℝ (deriv f) ξ := by
  have hf1 : ∀ᶠ ξ in 𝓝 x, ContDiffAt ℝ 2 f ξ := hf.eventually (by simp)
  refine hf1.mono fun ξ hξ ↦ ⟨hξ.differentiableAt (by norm_num), ?_⟩
  exact (hξ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma cdr_exp_neg_mul_lhs {W Ψ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_t : DifferentiableAt ℝ (fun τ ↦ W x τ) t)
    (hΨ_t : DifferentiableAt ℝ (fun τ ↦ Ψ x τ) t) :
    PDE.timeDeriv (fun ξ τ ↦ Real.exp (-W ξ τ) * Ψ ξ τ) x t =
      Real.exp (-W x t) * (-PDE.timeDeriv W x t * Ψ x t + PDE.timeDeriv Ψ x t) := by
  have h1 : HasDerivAt (fun τ ↦ Real.exp (-W x τ))
      (Real.exp (-W x t) * (-PDE.timeDeriv W x t)) t := by
    simpa [PDE.timeDeriv_apply, mul_comm] using (hW_t.hasDerivAt.neg).exp
  have h2 : HasDerivAt (fun τ ↦ Ψ x τ) (PDE.timeDeriv Ψ x t) t :=
    PDE.hasDerivAt_timeDeriv hΨ_t
  rw [PDE.timeDeriv_apply, (h1.fun_mul h2).deriv]
  ring

private lemma cdr_exp_neg_mul_rhs {W Ψ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun ξ ↦ W ξ t) x)
    (hΨ_x : ContDiffAt ℝ 2 (fun ξ ↦ Ψ ξ t) x) :
    -PDE.spaceDeriv (fun ξ τ ↦ prepotentialConvection W ξ τ * (Real.exp (-W ξ τ) * Ψ ξ τ)) x t +
        PDE.spaceSecondDeriv (fun ξ τ ↦ Real.exp (-W ξ τ) * Ψ ξ τ) x t =
      Real.exp (-W x t) *
        (PDE.spaceSecondDeriv Ψ x t +
          (PDE.spaceSecondDeriv W x t - (PDE.spaceDeriv W x t) ^ 2) * Ψ x t) := by
  have hW_ev := contDiffAt_two_deriv_of_slice hW_x
  have hΨ_ev := contDiffAt_two_deriv_of_slice hΨ_x
  have hd_prod : (fun ξ ↦ prepotentialConvection W ξ t * (Real.exp (-W ξ t) * Ψ ξ t)) =
      fun ξ ↦ -2 * PDE.spaceDeriv W ξ t * Real.exp (-W ξ t) * Ψ ξ t :=
    funext fun ξ ↦ by simp [prepotentialConvection_apply, mul_assoc]
  have hW0 := hW_ev.self_of_nhds
  have hΨ0 := hΨ_ev.self_of_nhds
  have hdiff_dW : DifferentiableAt ℝ (fun ξ ↦ PDE.spaceDeriv W ξ t) x := by
    simpa only [PDE.spaceDeriv_apply] using hW0.2
  have hdiff_dΨ : DifferentiableAt ℝ (fun ξ ↦ PDE.spaceDeriv Ψ ξ t) x := by
    simpa only [PDE.spaceDeriv_apply] using hΨ0.2
  have hdW1 : HasDerivAt (fun ξ ↦ PDE.spaceDeriv W ξ t) (PDE.spaceSecondDeriv W x t) x := by
    rw [PDE.spaceSecondDeriv_apply]
    exact hdiff_dW.hasDerivAt
  have hdΨ1 : HasDerivAt (fun ξ ↦ PDE.spaceDeriv Ψ ξ t) (PDE.spaceSecondDeriv Ψ x t) x := by
    rw [PDE.spaceSecondDeriv_apply]
    exact hdiff_dΨ.hasDerivAt
  have hdW0 : HasDerivAt (fun ξ ↦ W ξ t) (PDE.spaceDeriv W x t) x :=
    PDE.hasDerivAt_spaceDeriv hW0.1
  have hdΨ0 : HasDerivAt (fun ξ ↦ Ψ ξ t) (PDE.spaceDeriv Ψ x t) x :=
    PDE.hasDerivAt_spaceDeriv hΨ0.1
  have heW0 : HasDerivAt (fun ξ ↦ Real.exp (-W ξ t))
      (Real.exp (-W x t) * (-PDE.spaceDeriv W x t)) x := by
    simpa [mul_comm] using (hdW0.neg).exp
  have hconv_deriv :
      PDE.spaceDeriv (fun ξ τ ↦ prepotentialConvection W ξ τ * (Real.exp (-W ξ τ) * Ψ ξ τ)) x t =
        -2 * (PDE.spaceSecondDeriv W x t * Real.exp (-W x t) * Ψ x t +
          PDE.spaceDeriv W x t * (Real.exp (-W x t) * (-PDE.spaceDeriv W x t)) * Ψ x t +
          PDE.spaceDeriv W x t * Real.exp (-W x t) * PDE.spaceDeriv Ψ x t) := by
    rw [PDE.spaceDeriv_apply, hd_prod]
    have h1 := ((hdW1.const_mul (-2 : ℝ)).fun_mul heW0).fun_mul hdΨ0
    rw [h1.deriv]
    ring
  have hdx_ev : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ Real.exp (-W z τ) * Ψ z τ) ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ Real.exp (-W ξ t) * (-PDE.spaceDeriv W ξ t * Ψ ξ t + PDE.spaceDeriv Ψ ξ t) := by
    refine (hW_ev.and hΨ_ev).mono fun ξ ⟨⟨hWξ, _⟩, ⟨hΨξ, _⟩⟩ ↦ ?_
    have heξ : HasDerivAt (fun z ↦ Real.exp (-W z t))
        (Real.exp (-W ξ t) * (-PDE.spaceDeriv W ξ t)) ξ := by
      simpa [PDE.spaceDeriv_apply, mul_comm] using (hWξ.hasDerivAt.neg).exp
    have hΨξ' : HasDerivAt (fun z ↦ Ψ z t) (PDE.spaceDeriv Ψ ξ t) ξ :=
      PDE.hasDerivAt_spaceDeriv hΨξ
    dsimp only
    rw [PDE.spaceDeriv_apply, (heξ.fun_mul hΨξ').deriv]
    ring
  have hsec_deriv : PDE.spaceSecondDeriv (fun ξ τ ↦ Real.exp (-W ξ τ) * Ψ ξ τ) x t =
      Real.exp (-W x t) * (-PDE.spaceDeriv W x t) *
          (-PDE.spaceDeriv W x t * Ψ x t + PDE.spaceDeriv Ψ x t) +
        Real.exp (-W x t) *
          (-(PDE.spaceSecondDeriv W x t * Ψ x t + PDE.spaceDeriv W x t * PDE.spaceDeriv Ψ x t) +
            PDE.spaceSecondDeriv Ψ x t) := by
    rw [PDE.spaceSecondDeriv_apply, hdx_ev.deriv_eq]
    have hcomb : HasDerivAt
        (fun ξ ↦ Real.exp (-W ξ t) * (-PDE.spaceDeriv W ξ t * Ψ ξ t + PDE.spaceDeriv Ψ ξ t))
        (Real.exp (-W x t) * (-PDE.spaceDeriv W x t) *
            (-PDE.spaceDeriv W x t * Ψ x t + PDE.spaceDeriv Ψ x t) +
          Real.exp (-W x t) *
            (-(PDE.spaceSecondDeriv W x t * Ψ x t +
                PDE.spaceDeriv W x t * PDE.spaceDeriv Ψ x t) +
              PDE.spaceSecondDeriv Ψ x t)) x := by
      have hinner : HasDerivAt (fun ξ ↦ -PDE.spaceDeriv W ξ t * Ψ ξ t + PDE.spaceDeriv Ψ ξ t)
          (-(PDE.spaceSecondDeriv W x t * Ψ x t +
              PDE.spaceDeriv W x t * PDE.spaceDeriv Ψ x t) +
            PDE.spaceSecondDeriv Ψ x t) x :=
        (((hdW1.fun_neg).fun_mul hdΨ0).fun_add hdΨ1).congr_deriv (by ring)
      exact (heW0.fun_mul hinner).congr_deriv (by ring)
    exact hcomb.deriv
  rw [hconv_deriv, hsec_deriv]
  ring

/-- **Exponential prepotential ansatz equivalence**: `P(x, t) = exp(-W(x, t)) Ψ(x, t)` solves
the CDR equation with convection `-2 ∂_x W` and reaction `r` at `(x, t)` if and only if `Ψ`
solves the imaginary-time Schrödinger equation with potential `cdrPotential W r`. -/
theorem isCDRSolAt_exp_neg_mul_iff {W Ψ r : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun ξ ↦ W ξ t) x)
    (hΨ_x : ContDiffAt ℝ 2 (fun ξ ↦ Ψ ξ t) x)
    (hW_t : DifferentiableAt ℝ (fun τ ↦ W x τ) t)
    (hΨ_t : DifferentiableAt ℝ (fun τ ↦ Ψ x τ) t) :
    IsCDRSolAt (fun ξ τ ↦ Real.exp (-W ξ τ) * Ψ ξ τ) (prepotentialConvection W) r x t ↔
      PDE.IsImaginaryTimeSchrodingerAt (cdrPotential W r) Ψ x t := by
  rw [isCDRSolAt_iff, PDE.isImaginaryTimeSchrodingerAt_iff, cdrPotential_apply]
  rw [cdr_exp_neg_mul_lhs hW_t hΨ_t, cdr_exp_neg_mul_rhs hW_x hΨ_x]
  have hexp : Real.exp (-W x t) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h
    have hmul : Real.exp (-W x t) * (-PDE.timeDeriv Ψ x t) =
        Real.exp (-W x t) * (-PDE.spaceSecondDeriv Ψ x t +
          ((PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t -
            PDE.timeDeriv W x t - r x t) * Ψ x t) := by
      linarith [h]
    exact mul_left_cancel₀ hexp hmul
  · intro h
    have hmul : Real.exp (-W x t) * (-PDE.timeDeriv Ψ x t) =
        Real.exp (-W x t) * (-PDE.spaceSecondDeriv Ψ x t +
          ((PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t -
            PDE.timeDeriv W x t - r x t) * Ψ x t) :=
      congrArg (Real.exp (-W x t) * ·) h
    linarith [hmul]

/-- Reformulation of `isCDRSolAt_exp_neg_mul_iff` starting from `P`: `Ψ = exp(W) P` solves the
imaginary-time Schrödinger equation with potential `cdrPotential W r` if and only if `P` solves
the CDR equation with convection `-2 ∂_x W` and reaction `r`. -/
theorem isImaginaryTimeSchrodingerAt_exp_mul_iff {W P r : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun ξ ↦ W ξ t) x)
    (hP_x : ContDiffAt ℝ 2 (fun ξ ↦ P ξ t) x)
    (hW_t : DifferentiableAt ℝ (fun τ ↦ W x τ) t)
    (hP_t : DifferentiableAt ℝ (fun τ ↦ P x τ) t) :
    PDE.IsImaginaryTimeSchrodingerAt (cdrPotential W r)
        (fun ξ τ ↦ Real.exp (W ξ τ) * P ξ τ) x t ↔
      IsCDRSolAt P (prepotentialConvection W) r x t := by
  have hΨ_x : ContDiffAt ℝ 2 (fun ξ ↦ Real.exp (W ξ t) * P ξ t) x :=
    (hW_x.exp).mul hP_x
  have hΨ_t : DifferentiableAt ℝ (fun τ ↦ Real.exp (W x τ) * P x τ) t :=
    (hW_t.exp).mul hP_t
  have hiff := isCDRSolAt_exp_neg_mul_iff (W := W)
    (Ψ := fun ξ τ ↦ Real.exp (W ξ τ) * P ξ τ) (r := r) hW_x hΨ_x hW_t hΨ_t
  have hclean : (fun ξ τ ↦ Real.exp (-W ξ τ) * (Real.exp (W ξ τ) * P ξ τ)) = P := by
    ext ξ τ
    rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _), one_mul]
  simpa [hclean] using hiff.symm

/-- Darboux partner CDR solution generated from `P₀` via auxiliary function `ψ₀` and partner
prepotential `W₁`: `P₁(x, t) = exp(-W₁(x, t)) (∂_x - ∂_x ψ₀ / ψ₀)(exp(W₀) P₀)(x, t)`. -/
noncomputable def darbouxPartnerCDR (W₀ W₁ ψ₀ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-W₁ x t) * PDE.timeDepDarbouxTransform ψ₀ (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t

/-- Definitional formula for `darbouxPartnerCDR`. -/
theorem darbouxPartnerCDR_def (W₀ W₁ ψ₀ P₀ : ℝ → ℝ → ℝ) :
    darbouxPartnerCDR W₀ W₁ ψ₀ P₀ = fun x t ↦
      Real.exp (-W₁ x t) *
        PDE.timeDepDarbouxTransform ψ₀ (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t := by
  rfl

/-- Pointwise evaluation formula for `darbouxPartnerCDR`. -/
@[simp, grind =]
theorem darbouxPartnerCDR_apply (W₀ W₁ ψ₀ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    darbouxPartnerCDR W₀ W₁ ψ₀ P₀ x t =
      Real.exp (-W₁ x t) *
        PDE.timeDepDarbouxTransform ψ₀ (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t := by
  rfl

/-- **General time-dependent Darboux partner CDR theorem**: if `P₀` solves the CDR equation for
`(W₀, r₀)` on open `U ×ˢ T`, `ψ₀` is a nonvanishing `C^3` solution to the associated Schrödinger
equation with potential `cdrPotential W₀ r₀`, and `(W₁, r₁)` realizes the Darboux-transformed
potential `timeDepDarbouxPotential (cdrPotential W₀ r₀) ψ₀ = cdrPotential W₁ r₁`, then
`darbouxPartnerCDR W₀ W₁ ψ₀ P₀` solves the partner CDR equation for `(W₁, r₁)` on `U ×ˢ T`. -/
theorem darbouxPartnerCDR_isCDRSolOn
    {W₀ W₁ r₀ r₁ ψ₀ P₀ : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hW₀ : ContDiffOn ℝ 3 (Function.uncurry W₀) (U ×ˢ T))
    (hP₀ : ContDiffOn ℝ 3 (Function.uncurry P₀) (U ×ˢ T))
    (hψ₀ : ContDiffOn ℝ 3 (Function.uncurry ψ₀) (U ×ˢ T))
    (hW₁_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ W₁ ξ t) x)
    (hW₁_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W₁ x τ) t)
    (hne : ∀ x ∈ U, ∀ t ∈ T, ψ₀ x t ≠ 0)
    (hsol_P₀ : IsCDRSolOn P₀ (prepotentialConvection W₀) r₀ U T)
    (hsol_ψ₀ : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential W₀ r₀) ψ₀ U T)
    (hpot : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDepDarbouxPotential (cdrPotential W₀ r₀) ψ₀ x t = cdrPotential W₁ r₁ x t) :
    IsCDRSolOn (darbouxPartnerCDR W₀ W₁ ψ₀ P₀) (prepotentialConvection W₁) r₁ U T := by
  let Ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ
  let Ψ₁ : ℝ → ℝ → ℝ := PDE.timeDepDarbouxTransform ψ₀ Ψ₀
  have hUT : IsOpen (U ×ˢ T) := hU.prod hT
  have hΨ₀_cd : ContDiffOn ℝ 3 (Function.uncurry Ψ₀) (U ×ˢ T) := by
    have he : ContDiffOn ℝ 3 (fun p : ℝ × ℝ ↦ Real.exp (W₀ p.1 p.2)) (U ×ˢ T) := hW₀.exp
    exact he.mul hP₀
  have hΨ₀_sol : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential W₀ r₀) Ψ₀ U T := by
    rw [PDE.isImaginaryTimeSchrodingerOn_iff]
    intro x hx t ht
    have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
    have hW₀_at := hW₀.contDiffAt (hUT.mem_nhds hmem)
    have hP₀_at := hP₀.contDiffAt (hUT.mem_nhds hmem)
    exact (isImaginaryTimeSchrodingerAt_exp_mul_iff
      ((PDE.contDiffAt_spaceSlice hW₀_at).of_le (by norm_num))
      ((PDE.contDiffAt_spaceSlice hP₀_at).of_le (by norm_num))
      ((PDE.contDiffAt_timeSlice hW₀_at).differentiableAt (by norm_num))
      ((PDE.contDiffAt_timeSlice hP₀_at).differentiableAt (by norm_num))).mpr
      (hsol_P₀ x hx t ht)
  have hDarb := PDE.timeDepDarbouxTransform_isImaginaryTimeSchrodingerOn hU hT hψ₀ hΨ₀_cd hne
    hsol_ψ₀ hΨ₀_sol
  intro x hx t ht
  have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
  have hψ₀_at := hψ₀.contDiffAt (hUT.mem_nhds hmem)
  have hΨ₀_at := hΨ₀_cd.contDiffAt (hUT.mem_nhds hmem)
  have hΨ₁_x : ContDiffAt ℝ 2 (fun ξ ↦ Ψ₁ ξ t) x := by
    have hq : ContDiffAt ℝ 2 (fun ξ ↦ PDE.spaceDeriv ψ₀ ξ t / ψ₀ ξ t) x := by
      have hsd := PDE.contDiffAt_spaceDeriv hψ₀_at (m := 2) (by norm_num)
      exact (PDE.contDiffAt_spaceSlice hsd).div
        ((PDE.contDiffAt_spaceSlice hψ₀_at).of_le (by norm_num)) (hne x hx t ht)
    have hΨ₀dx := PDE.contDiffAt_spaceSlice (PDE.contDiffAt_spaceDeriv hΨ₀_at (m := 2)
      (by norm_num))
    have hΨ₀2 : ContDiffAt ℝ 2 (fun ξ ↦ Ψ₀ ξ t) x :=
      (PDE.contDiffAt_spaceSlice hΨ₀_at).of_le (by norm_num)
    have hev : (fun ξ ↦ Ψ₁ ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ PDE.spaceDeriv Ψ₀ ξ t - (PDE.spaceDeriv ψ₀ ξ t / ψ₀ ξ t) * Ψ₀ ξ t := by
      have hne_ev : ∀ᶠ ξ in 𝓝 x, ψ₀ ξ t ≠ 0 :=
        (PDE.contDiffAt_spaceSlice hψ₀_at).continuousAt.eventually_ne (hne x hx t ht)
      exact hne_ev.mono fun ξ hξ ↦ PDE.timeDepDarbouxTransform_eq_sub hξ
    exact (hΨ₀dx.sub (hq.mul hΨ₀2)).congr_of_eventuallyEq hev
  have hΨ₁_t : DifferentiableAt ℝ (fun τ ↦ Ψ₁ x τ) t := by
    have hψ₀_dx := (PDE.contDiffAt_timeSlice
      (PDE.contDiffAt_spaceDeriv hψ₀_at (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hψ₀_t := (PDE.contDiffAt_timeSlice hψ₀_at).differentiableAt (by norm_num)
    have hΨ₀_dx := (PDE.contDiffAt_timeSlice
      (PDE.contDiffAt_spaceDeriv hΨ₀_at (m := 1) (by norm_num))).differentiableAt one_ne_zero
    have hΨ₀_t := (PDE.contDiffAt_timeSlice hΨ₀_at).differentiableAt (by norm_num)
    have hev : (fun τ ↦ Ψ₁ x τ) =ᶠ[𝓝 t]
        fun τ ↦ PDE.spaceDeriv Ψ₀ x τ - (PDE.spaceDeriv ψ₀ x τ / ψ₀ x τ) * Ψ₀ x τ := by
      have hne_ev : ∀ᶠ τ in 𝓝 t, ψ₀ x τ ≠ 0 :=
        (PDE.contDiffAt_timeSlice hψ₀_at).continuousAt.eventually_ne (hne x hx t ht)
      exact hne_ev.mono fun τ hτ ↦ PDE.timeDepDarbouxTransform_eq_sub hτ
    exact ((hΨ₀_dx.sub ((hψ₀_dx.div hψ₀_t (hne x hx t ht)).mul hΨ₀_t))).congr_of_eventuallyEq
      hev
  have hDarb_pt : PDE.IsImaginaryTimeSchrodingerAt (cdrPotential W₁ r₁) Ψ₁ x t := by
    have hd := (PDE.isImaginaryTimeSchrodingerOn_iff.mp hDarb) x hx t ht
    rw [PDE.isImaginaryTimeSchrodingerAt_iff] at hd ⊢
    rw [← hpot x hx t ht]
    exact hd
  simpa [darbouxPartnerCDR_def, Ψ₀, Ψ₁] using
    (isCDRSolAt_exp_neg_mul_iff (hW₁_x x hx t ht) hΨ₁_x (hW₁_t x hx t ht) hΨ₁_t).mpr hDarb_pt

end Ansatz

/-! ### Phase Transformation for Spatially Homogeneous Reaction Coefficients -/

section PhaseTransform

/-- **Phase transformation for spatially homogeneous reactions**: for a spatially independent
reaction coefficient `r(x, t) = r_t(t)` and an antiderivative `A` with `A'(t) = r_t(t)`,
`P(x, t) = exp(A(t)) P_F(x, t)` solves the CDR equation with reaction `r_t` at `(x, t)` if and only
if `P_F` solves the Fokker–Planck equation at `(x, t)`. -/
theorem isCDRSolAt_exp_mul_iff_isFPESolAt {PF C : ℝ → ℝ → ℝ} {A r_t : ℝ → ℝ} {x t : ℝ}
    (hA : HasDerivAt A (r_t t) t)
    (hPF_t : DifferentiableAt ℝ (fun τ ↦ PF x τ) t) :
    IsCDRSolAt (fun ξ τ ↦ Real.exp (A τ) * PF ξ τ) C (fun _ τ ↦ r_t τ) x t ↔
      IsFPESolAt PF C x t := by
  have ht_deriv : PDE.timeDeriv (fun ξ τ ↦ Real.exp (A τ) * PF ξ τ) x t =
      Real.exp (A t) * (r_t t * PF x t + PDE.timeDeriv PF x t) := by
    have heA : HasDerivAt (fun τ ↦ Real.exp (A τ)) (Real.exp (A t) * r_t t) t := by
      simpa [mul_comm] using hA.exp
    have hPF_t' : HasDerivAt (fun τ ↦ PF x τ) (PDE.timeDeriv PF x t) t :=
      PDE.hasDerivAt_timeDeriv hPF_t
    rw [PDE.timeDeriv_apply, (heA.fun_mul hPF_t').deriv]
    ring
  have hconv : PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * (Real.exp (A τ) * PF ξ τ)) x t =
      Real.exp (A t) * PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * PF ξ τ) x t := by
    have hmul : (fun ξ ↦ C ξ t * (Real.exp (A t) * PF ξ t)) =
        fun ξ ↦ Real.exp (A t) * (C ξ t * PF ξ t) := funext fun ξ ↦ by ring
    rw [PDE.spaceDeriv_apply, hmul, deriv_const_mul_field]
    simp [PDE.spaceDeriv_apply]
  have hsec : PDE.spaceSecondDeriv (fun ξ τ ↦ Real.exp (A τ) * PF ξ τ) x t =
      Real.exp (A t) * PDE.spaceSecondDeriv PF x t := by
    have hd1 : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ Real.exp (A τ) * PF z τ) ξ t) =
        fun ξ ↦ Real.exp (A t) * PDE.spaceDeriv PF ξ t := funext fun ξ ↦ by
      rw [PDE.spaceDeriv_apply, deriv_const_mul_field, PDE.spaceDeriv_apply]
    rw [PDE.spaceSecondDeriv_apply, hd1, deriv_const_mul_field, PDE.spaceSecondDeriv_apply]
  have hexp : Real.exp (A t) ≠ 0 := Real.exp_ne_zero _
  rw [isCDRSolAt_iff, isFPESolAt_iff, ht_deriv, hconv, hsec]
  constructor
  · intro h
    have hmul : Real.exp (A t) * PDE.timeDeriv PF x t =
        Real.exp (A t) *
          (-PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * PF ξ τ) x t + PDE.spaceSecondDeriv PF x t) := by
      linarith [h]
    exact mul_left_cancel₀ hexp hmul
  · intro h
    have hmul : Real.exp (A t) * PDE.timeDeriv PF x t =
        Real.exp (A t) *
          (-PDE.spaceDeriv (fun ξ τ ↦ C ξ τ * PF ξ τ) x t + PDE.spaceSecondDeriv PF x t) :=
      congrArg (Real.exp (A t) * ·) h
    linarith [hmul]

/-- Integral antiderivative corollary of `isCDRSolAt_exp_mul_iff_isFPESolAt` on open intervals. -/
theorem isCDRSolOn_exp_integral_iff_isFPESolOn {PF C : ℝ → ℝ → ℝ} {r_t : ℝ → ℝ}
    {U T : Set ℝ} {t₀ : ℝ} (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T)
    (hr_cont : ContinuousOn r_t T)
    (hPF_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ PF x τ) t) :
    IsCDRSolOn (fun ξ τ ↦ Real.exp (∫ s in t₀..τ, r_t s) * PF ξ τ) C (fun _ τ ↦ r_t τ) U T ↔
      IsFPESolOn PF C U T := by
  have hA : ∀ t ∈ T, HasDerivAt (fun τ ↦ ∫ s in t₀..τ, r_t s) (r_t t) t := by
    intro t ht
    have hint : IntervalIntegrable r_t MeasureTheory.volume t₀ t :=
      (hr_cont.mono (hTc.uIcc_subset ht₀ ht)).intervalIntegrable
    have hct : ContinuousAt r_t t := hr_cont.continuousAt (hTo.mem_nhds ht)
    exact intervalIntegral.integral_hasDerivAt_right hint
      (hr_cont.stronglyMeasurableAtFilter hTo t ht) hct
  simp only [isCDRSolOn_iff, isFPESolOn_iff]
  constructor
  · intro h x hx t ht
    exact (isCDRSolAt_exp_mul_iff_isFPESolAt (hA t ht) (hPF_t x hx t ht)).mp (h x hx t ht)
  · intro h x hx t ht
    exact (isCDRSolAt_exp_mul_iff_isFPESolAt (hA t ht) (hPF_t x hx t ht)).mpr (h x hx t ht)

end PhaseTransform

end Papers.arxiv_2209_01647
