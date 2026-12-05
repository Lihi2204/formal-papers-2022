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

public import Papers.arxiv_2209_01647.Basic
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Case A and Case B Supersymmetric Hierarchies for CDR Equations

Formalization of Sections 2.1 and 2.2 of Choon-Lin Ho, *Supersymmetry and
Convection–Diffusion–Reaction equations*:

- **Section 2.1 (Case A, `r₀ = -2 ∂_x^2 W₀`)**: the Case A Schrödinger potential
  `caseAPotential`, auxiliary exponential eigenfunction `exp(W₀)`, generalized Riccati equation
  `IsCaseARiccatiPairAt` / `IsCaseARiccatiPairOn`, Darboux partner CDR solution
  `caseADarbouxPartner` (`caseADarbouxPartner_isCDRSolOn`), shape invariance
  `IsShapeInvariantAt` / `IsShapeInvariantOn`, and the iterated Case A SUSY hierarchy
  (`caseAHierarchyPrepotential`, `caseAHierarchySol`, `caseAHierarchySol_isCDRSolOn`).
- **Section 2.2 (Case B, `r₀ = -2 ∂_t W₀`)**: the Case B Schrödinger potential
  `caseBPotential`, auxiliary exponential eigenfunction `exp(-W₀)`, generalized Riccati equation
  `IsCaseBRiccatiPairAt` / `IsCaseBRiccatiPairOn`, Darboux partner CDR solution
  `caseBDarbouxPartner` (`caseBDarbouxPartner_isCDRSolOn`), and the iterated Case B SUSY hierarchy
  (`caseBHierarchyPrepotential`, `caseBHierarchySol`, `caseBHierarchySol_isCDRSolOn`).

All theorems in this module are proved under standard Lean axioms.

## Source correspondence

- `main.tex` (`arXiv:2209.01647v1`):
  - Section 2.1, `\label{P1a}` (`caseAPotential`,
    `exp_isImaginaryTimeSchrodingerAt_caseAPotential`, `IsCaseARiccatiPairAt`,
    `caseADarbouxPartner`, `caseADarbouxPartner_isCDRSolOn`).
  - Section 2.1, `\label{Pka}`
    (`IsShapeInvariantAt`, `caseAHierarchyPrepotential`,
    `caseAHierarchyPrepotential_isCaseARiccatiPairOn`, `caseAHierarchySol`,
    `caseAHierarchySol_isCDRSolOn`).
  - Section 2.2, and hierarchy equations
    (`caseBPotential`, `exp_neg_isImaginaryTimeSchrodingerAt_caseBPotential`,
    `IsCaseBRiccatiPairAt`, `caseBDarbouxPartner`, `caseBDarbouxPartner_isCDRSolOn`,
    `caseBHierarchyPrepotential`, `caseBHierarchyPrepotential_isCaseBRiccatiPairOn`,
    `caseBHierarchySol`, `caseBHierarchySol_isCDRSolOn`).

## Formalization Notes

- In `main.tex` (Section 2.2, line 271), substituting the
  shape-invariance relation `\label{SI-1}` into the Case B generalized Riccati equation
  `\label{R2}` erroneously prints `a_{n-1}(t)` on the right-hand side instead of `a_{n+1}(t)`,
  whereas lines 276, 280, and 286 use the correct `a_{n+1}(t)` and `a_{n+k}(t)` shifts. Theorem
  `caseBHierarchyPrepotential_isCaseBRiccatiPairOn` formalizes the corrected `a_{n+1}(t)`
  substitution matching `\label{SI-1}`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2209_01647

/-! ### Private Calculus and Integral Regularity Helpers -/

section Helpers

private lemma contDiffAt_two_slice_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ f ξ ∧ DifferentiableAt ℝ (deriv f) ξ := by
  have hf1 : ∀ᶠ ξ in 𝓝 x, ContDiffAt ℝ 2 f ξ := hf.eventually (by simp)
  refine hf1.mono fun ξ hξ ↦ ⟨hξ.differentiableAt (by norm_num), ?_⟩
  exact (hξ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

private lemma exp_timeDeriv {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_t : DifferentiableAt ℝ (fun τ ↦ W x τ) t) :
    PDE.timeDeriv (fun ξ τ ↦ Real.exp (W ξ τ)) x t = Real.exp (W x t) * PDE.timeDeriv W x t := by
  rw [PDE.timeDeriv_apply, (PDE.hasDerivAt_timeDeriv hW_t).exp.deriv]

private lemma exp_neg_timeDeriv {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_t : DifferentiableAt ℝ (fun τ ↦ W x τ) t) :
    PDE.timeDeriv (fun ξ τ ↦ Real.exp (-W ξ τ)) x t =
      Real.exp (-W x t) * (-PDE.timeDeriv W x t) := by
  rw [PDE.timeDeriv_apply, (PDE.hasDerivAt_timeDeriv hW_t).fun_neg.exp.deriv]

private lemma exp_spaceDeriv {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : DifferentiableAt ℝ (fun ξ ↦ W ξ t) x) :
    PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W ξ τ)) x t =
      Real.exp (W x t) * PDE.spaceDeriv W x t := by
  rw [PDE.spaceDeriv_apply, (PDE.hasDerivAt_spaceDeriv hW_x).exp.deriv]

private lemma exp_neg_spaceDeriv {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : DifferentiableAt ℝ (fun ξ ↦ W ξ t) x) :
    PDE.spaceDeriv (fun ξ τ ↦ Real.exp (-W ξ τ)) x t =
      Real.exp (-W x t) * (-PDE.spaceDeriv W x t) := by
  rw [PDE.spaceDeriv_apply, (PDE.hasDerivAt_spaceDeriv hW_x).fun_neg.exp.deriv]

private lemma exp_spaceSecondDeriv {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun ξ ↦ W ξ t) x) :
    PDE.spaceSecondDeriv (fun ξ τ ↦ Real.exp (W ξ τ)) x t =
      Real.exp (W x t) * ((PDE.spaceDeriv W x t) ^ 2 + PDE.spaceSecondDeriv W x t) := by
  have hev := contDiffAt_two_slice_deriv hW_x
  have h0 := hev.self_of_nhds
  have hdx_ev : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ Real.exp (W z τ)) ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ Real.exp (W ξ t) * PDE.spaceDeriv W ξ t :=
    hev.mono fun ξ ⟨h1, _⟩ ↦ exp_spaceDeriv h1
  have hdiff_dW : DifferentiableAt ℝ (fun ξ ↦ PDE.spaceDeriv W ξ t) x := by
    simpa only [PDE.spaceDeriv_apply] using h0.2
  have hd1 : HasDerivAt (fun ξ ↦ Real.exp (W ξ t))
      (Real.exp (W x t) * PDE.spaceDeriv W x t) x :=
    (PDE.hasDerivAt_spaceDeriv h0.1).exp
  have hd2 : HasDerivAt (fun ξ ↦ PDE.spaceDeriv W ξ t) (PDE.spaceSecondDeriv W x t) x := by
    rw [PDE.spaceSecondDeriv_apply]
    exact hdiff_dW.hasDerivAt
  rw [PDE.spaceSecondDeriv_apply, hdx_ev.deriv_eq, (hd1.fun_mul hd2).deriv]
  ring

private lemma exp_neg_spaceSecondDeriv {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun ξ ↦ W ξ t) x) :
    PDE.spaceSecondDeriv (fun ξ τ ↦ Real.exp (-W ξ τ)) x t =
      Real.exp (-W x t) * ((PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t) := by
  have hev := contDiffAt_two_slice_deriv hW_x
  have h0 := hev.self_of_nhds
  have hdx_ev : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ Real.exp (-W z τ)) ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ Real.exp (-W ξ t) * (-PDE.spaceDeriv W ξ t) :=
    hev.mono fun ξ ⟨h1, _⟩ ↦ exp_neg_spaceDeriv h1
  have hdiff_dW : DifferentiableAt ℝ (fun ξ ↦ PDE.spaceDeriv W ξ t) x := by
    simpa only [PDE.spaceDeriv_apply] using h0.2
  have hd1 : HasDerivAt (fun ξ ↦ Real.exp (-W ξ t))
      (Real.exp (-W x t) * (-PDE.spaceDeriv W x t)) x :=
    (PDE.hasDerivAt_spaceDeriv h0.1).fun_neg.exp
  have hd2 : HasDerivAt (fun ξ ↦ -PDE.spaceDeriv W ξ t) (-PDE.spaceSecondDeriv W x t) x := by
    rw [PDE.spaceSecondDeriv_apply]
    exact hdiff_dW.hasDerivAt.fun_neg
  rw [PDE.spaceSecondDeriv_apply, hdx_ev.deriv_eq, (hd1.fun_mul hd2).deriv]
  ring

private lemma isCDRSolOn_congr {P₁ P₂ C r : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T) (heq : ∀ x ∈ U, ∀ t ∈ T, P₁ x t = P₂ x t)
    (hsol : IsCDRSolOn P₁ C r U T) :
    IsCDRSolOn P₂ C r U T := by
  rw [isCDRSolOn_iff]
  intro x hx t ht
  have h1 := (isCDRSolOn_iff.mp hsol) x hx t ht
  have hUx : (fun ξ ↦ P₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ P₂ ξ t :=
    eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦ heq ξ hξ t ht
  have hTt : (fun τ ↦ P₁ x τ) =ᶠ[𝓝 t] fun τ ↦ P₂ x τ :=
    eventually_of_mem (hT.mem_nhds ht) fun τ hτ ↦ heq x hx τ hτ
  have hCx : (fun ξ ↦ C ξ t * P₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ C ξ t * P₂ ξ t :=
    hUx.mono fun ξ hξ ↦ congrArg (C ξ t * ·) hξ
  rw [isCDRSolAt_iff] at h1 ⊢
  rw [← PDE.timeDeriv_congr_time hTt,
    ← PDE.spaceDeriv_congr_space (f := fun ξ τ ↦ C ξ τ * P₁ ξ τ) hCx,
    ← PDE.spaceSecondDeriv_congr_space hUx, ← heq x hx t ht]
  exact h1

private lemma spaceDeriv_add_timeOnly (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x t : ℝ) :
    PDE.spaceDeriv (fun ξ τ ↦ f ξ τ + g τ) x t = PDE.spaceDeriv f x t := by
  rw [PDE.spaceDeriv_apply, PDE.spaceDeriv_apply, deriv_add_const]

private lemma spaceSecondDeriv_add_timeOnly (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ) (x t : ℝ) :
    PDE.spaceSecondDeriv (fun ξ τ ↦ f ξ τ + g τ) x t = PDE.spaceSecondDeriv f x t := by
  have h : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ f z τ + g τ) ξ t) =
      fun ξ ↦ PDE.spaceDeriv f ξ t :=
    funext fun ξ ↦ spaceDeriv_add_timeOnly f g ξ t
  rw [PDE.spaceSecondDeriv_apply, h, PDE.spaceSecondDeriv_apply]

private lemma timeDeriv_add_timeOnly {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {x t dg : ℝ}
    (hf : DifferentiableAt ℝ (fun τ ↦ f x τ) t) (hg : HasDerivAt g dg t) :
    PDE.timeDeriv (fun ξ τ ↦ f ξ τ + g τ) x t = PDE.timeDeriv f x t + dg := by
  rw [PDE.timeDeriv_apply, ((PDE.hasDerivAt_timeDeriv hf).fun_add hg).deriv]

private lemma hasDerivAt_intervalIntegral_of_continuousOn {T : Set ℝ} {t₀ t : ℝ} {f : ℝ → ℝ}
    (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T) (ht : t ∈ T)
    (hf : ContinuousOn f T) :
    HasDerivAt (fun u ↦ ∫ τ in t₀..u, f τ) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (hTc.uIcc_subset ht₀ ht)).intervalIntegrable)
    (hf.stronglyMeasurableAtFilter hTo t ht) (hf.continuousAt (hTo.mem_nhds ht))

private lemma contDiffOn_intervalIntegral {T : Set ℝ} {t₀ : ℝ}
    (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T) (m : ℕ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (m : ℕ) f T) :
    ContDiffOn ℝ (m + 1 : ℕ) (fun t ↦ ∫ τ in t₀..t, f τ) T := by
  have hd : ∀ t ∈ T, HasDerivAt (fun u ↦ ∫ τ in t₀..u, f τ) (f t) t :=
    fun t ht ↦ hasDerivAt_intervalIntegral_of_continuousOn hTo hTc ht₀ ht hf.continuousOn
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen hTo]
  refine ⟨fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt, ?_, ?_⟩
  · intro h
    simp at h
  · exact hf.congr fun t ht ↦ (hd t ht).deriv

private lemma contDiffOn_spaceDeriv {m : ℕ} {f : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hf : ContDiffOn ℝ (m + 1 : ℕ) (Function.uncurry f) (U ×ˢ T)) :
    ContDiffOn ℝ (m : ℕ) (Function.uncurry (PDE.spaceDeriv f)) (U ×ˢ T) := by
  intro p hp
  have hf_at := hf.contDiffAt ((hU.prod hT).mem_nhds hp)
  exact (PDE.contDiffAt_spaceDeriv hf_at (by norm_cast)).contDiffWithinAt

end Helpers

/-! ### Section 2.1: Case A (`r₀ = -2 ∂_x^2 W₀`) and Shape-Invariant Hierarchy -/

section CaseA

/-- Case A imaginary-time Schrödinger potential associated with prepotential `W`:
`V_A(x, t) = (∂_x W)^2 + ∂_x^2 W - ∂_t W`. -/
noncomputable def caseAPotential (W : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (PDE.spaceDeriv W x t) ^ 2 + PDE.spaceSecondDeriv W x t - PDE.timeDeriv W x t

/-- Definitional formula for `caseAPotential`. -/
theorem caseAPotential_def (W : ℝ → ℝ → ℝ) :
    caseAPotential W = fun x t ↦
      (PDE.spaceDeriv W x t) ^ 2 + PDE.spaceSecondDeriv W x t - PDE.timeDeriv W x t := by rfl

/-- Pointwise evaluation formula for `caseAPotential`. -/
@[simp, grind =]
theorem caseAPotential_apply (W : ℝ → ℝ → ℝ) (x t : ℝ) :
    caseAPotential W x t =
      (PDE.spaceDeriv W x t) ^ 2 + PDE.spaceSecondDeriv W x t - PDE.timeDeriv W x t := by rfl

/-- Specialization of `cdrPotential` to the Case A reaction coefficient `r = -2 ∂_x^2 W`. -/
theorem cdrPotential_neg_two_spaceSecondDeriv (W : ℝ → ℝ → ℝ) (x t : ℝ) :
    cdrPotential W (fun ξ τ ↦ -2 * PDE.spaceSecondDeriv W ξ τ) x t = caseAPotential W x t := by
  rw [cdrPotential_apply, caseAPotential_apply]
  ring

/-- The auxiliary function `ψ₀(x, t) = exp(W(x, t))` solves the Case A imaginary-time
Schrödinger equation with potential `caseAPotential W` at `(x, t)`. -/
theorem exp_isImaginaryTimeSchrodingerAt_caseAPotential {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun ξ ↦ W ξ t) x)
    (hW_t : DifferentiableAt ℝ (fun τ ↦ W x τ) t) :
    PDE.IsImaginaryTimeSchrodingerAt (caseAPotential W) (fun ξ τ ↦ Real.exp (W ξ τ)) x t := by
  rw [PDE.isImaginaryTimeSchrodingerAt_iff, caseAPotential_apply,
    exp_timeDeriv hW_t, exp_spaceSecondDeriv hW_x]
  ring

/-- Pointwise Case A generalized Riccati equation:
`(∂_x W₀)^2 - ∂_x^2 W₀ - ∂_t W₀ = (∂_x W₁)^2 + ∂_x^2 W₁ - ∂_t W₁`. -/
def IsCaseARiccatiPairAt (W₀ W₁ : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  (PDE.spaceDeriv W₀ x t) ^ 2 - PDE.spaceSecondDeriv W₀ x t - PDE.timeDeriv W₀ x t =
    (PDE.spaceDeriv W₁ x t) ^ 2 + PDE.spaceSecondDeriv W₁ x t - PDE.timeDeriv W₁ x t

/-- Definitional formula for `IsCaseARiccatiPairAt`. -/
theorem isCaseARiccatiPairAt_def (W₀ W₁ : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsCaseARiccatiPairAt W₀ W₁ x t =
      ((PDE.spaceDeriv W₀ x t) ^ 2 - PDE.spaceSecondDeriv W₀ x t - PDE.timeDeriv W₀ x t =
        (PDE.spaceDeriv W₁ x t) ^ 2 + PDE.spaceSecondDeriv W₁ x t - PDE.timeDeriv W₁ x t) := by
  rfl

/-- Simplification lemma for `IsCaseARiccatiPairAt`. -/
@[simp, grind =]
theorem isCaseARiccatiPairAt_iff {W₀ W₁ : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsCaseARiccatiPairAt W₀ W₁ x t ↔
      (PDE.spaceDeriv W₀ x t) ^ 2 - PDE.spaceSecondDeriv W₀ x t - PDE.timeDeriv W₀ x t =
        (PDE.spaceDeriv W₁ x t) ^ 2 + PDE.spaceSecondDeriv W₁ x t - PDE.timeDeriv W₁ x t := by
  exact Iff.rfl

/-- Domain-wide Case A generalized Riccati relation on `U ×ˢ T`. -/
def IsCaseARiccatiPairOn (W₀ W₁ : ℝ → ℝ → ℝ) (U T : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ T, IsCaseARiccatiPairAt W₀ W₁ x t

/-- Definitional formula for `IsCaseARiccatiPairOn`. -/
theorem isCaseARiccatiPairOn_def (W₀ W₁ : ℝ → ℝ → ℝ) (U T : Set ℝ) :
    IsCaseARiccatiPairOn W₀ W₁ U T =
      (∀ x ∈ U, ∀ t ∈ T, IsCaseARiccatiPairAt W₀ W₁ x t) := by rfl

/-- Simplification lemma for `IsCaseARiccatiPairOn`. -/
@[simp, grind =]
theorem isCaseARiccatiPairOn_iff {W₀ W₁ : ℝ → ℝ → ℝ} {U T : Set ℝ} :
    IsCaseARiccatiPairOn W₀ W₁ U T ↔ ∀ x ∈ U, ∀ t ∈ T, IsCaseARiccatiPairAt W₀ W₁ x t := by
  exact Iff.rfl

/-- Case A Darboux partner CDR solution:
`P₁(x, t) = exp(-W₁(x, t)) (∂_x - ∂_x W₀(x, t)) (exp(W₀(x, t)) P₀(x, t))`. -/
noncomputable def caseADarbouxPartner (W₀ W₁ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-W₁ x t) *
    (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t -
      PDE.spaceDeriv W₀ x t * (Real.exp (W₀ x t) * P₀ x t))

/-- Definitional formula for `caseADarbouxPartner`. -/
theorem caseADarbouxPartner_def (W₀ W₁ P₀ : ℝ → ℝ → ℝ) :
    caseADarbouxPartner W₀ W₁ P₀ = fun x t ↦
      Real.exp (-W₁ x t) *
        (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t -
          PDE.spaceDeriv W₀ x t * (Real.exp (W₀ x t) * P₀ x t)) := by rfl

/-- Pointwise evaluation formula for `caseADarbouxPartner`. -/
@[simp, grind =]
theorem caseADarbouxPartner_apply (W₀ W₁ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    caseADarbouxPartner W₀ W₁ P₀ x t =
      Real.exp (-W₁ x t) *
        (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t -
          PDE.spaceDeriv W₀ x t * (Real.exp (W₀ x t) * P₀ x t)) := by rfl

/-- `caseADarbouxPartner` coincides with `darbouxPartnerCDR` for auxiliary function `exp(W₀)`. -/
theorem caseADarbouxPartner_eq_darbouxPartnerCDR {W₀ W₁ P₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW₀_x : DifferentiableAt ℝ (fun ξ ↦ W₀ ξ t) x) :
    caseADarbouxPartner W₀ W₁ P₀ x t =
      darbouxPartnerCDR W₀ W₁ (fun ξ τ ↦ Real.exp (W₀ ξ τ)) P₀ x t := by
  rw [caseADarbouxPartner_apply, darbouxPartnerCDR_apply,
    PDE.timeDepDarbouxTransform_eq_sub (Real.exp_ne_zero (W₀ x t)), exp_spaceDeriv hW₀_x,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero (W₀ x t))]

/-- **Case A Darboux partner theorem**: if `P₀` solves the Case A CDR equation for `W₀` on open
`U ×ˢ T` and `(W₀, W₁)` satisfies `IsCaseARiccatiPairOn W₀ W₁ U T`, then
`caseADarbouxPartner W₀ W₁ P₀` solves the partner Case A CDR equation for `W₁` on `U ×ˢ T`. -/
theorem caseADarbouxPartner_isCDRSolOn {W₀ W₁ P₀ : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hW₀ : ContDiffOn ℝ 3 (Function.uncurry W₀) (U ×ˢ T))
    (hP₀ : ContDiffOn ℝ 3 (Function.uncurry P₀) (U ×ˢ T))
    (hW₁_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ W₁ ξ t) x)
    (hW₁_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W₁ x τ) t)
    (hsol_P₀ : IsCDRSolOn P₀ (prepotentialConvection W₀)
      (fun ξ τ ↦ -2 * PDE.spaceSecondDeriv W₀ ξ τ) U T)
    (hric : IsCaseARiccatiPairOn W₀ W₁ U T) :
    IsCDRSolOn (caseADarbouxPartner W₀ W₁ P₀) (prepotentialConvection W₁)
      (fun ξ τ ↦ -2 * PDE.spaceSecondDeriv W₁ ξ τ) U T := by
  let ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (W₀ ξ τ)
  let r₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ -2 * PDE.spaceSecondDeriv W₀ ξ τ
  let r₁ : ℝ → ℝ → ℝ := fun ξ τ ↦ -2 * PDE.spaceSecondDeriv W₁ ξ τ
  have hUT : IsOpen (U ×ˢ T) := hU.prod hT
  have hψ₀_cd : ContDiffOn ℝ 3 (Function.uncurry ψ₀) (U ×ˢ T) := hW₀.exp
  have hsol_ψ₀ : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential W₀ r₀) ψ₀ U T := by
    rw [PDE.isImaginaryTimeSchrodingerOn_iff]
    intro x hx t ht
    have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
    have hW₀_at := hW₀.contDiffAt (hUT.mem_nhds hmem)
    have hS := exp_isImaginaryTimeSchrodingerAt_caseAPotential
      ((PDE.contDiffAt_spaceSlice hW₀_at).of_le (by norm_num))
      ((PDE.contDiffAt_timeSlice hW₀_at).differentiableAt (by norm_num))
    rw [PDE.isImaginaryTimeSchrodingerAt_iff, cdrPotential_neg_two_spaceSecondDeriv]
    exact PDE.isImaginaryTimeSchrodingerAt_iff.mp hS
  have hpot : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDepDarbouxPotential (cdrPotential W₀ r₀) ψ₀ x t = cdrPotential W₁ r₁ x t := by
    intro x hx t ht
    have hlog : PDE.spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) x t =
        PDE.spaceSecondDeriv W₀ x t := by
      have heq : (fun ξ ↦ Real.log |ψ₀ ξ t|) = fun ξ ↦ W₀ ξ t := funext fun ξ ↦ by
        simp [ψ₀, abs_of_pos (Real.exp_pos _)]
      rw [PDE.spaceSecondDeriv_congr_space (Eventually.of_forall (congrFun heq))]
    rw [PDE.timeDepDarbouxPotential_apply, hlog, cdrPotential_neg_two_spaceSecondDeriv,
      cdrPotential_neg_two_spaceSecondDeriv, caseAPotential_apply, caseAPotential_apply]
    have hr := hric x hx t ht
    rw [isCaseARiccatiPairAt_iff] at hr
    linarith
  have hdarb := darbouxPartnerCDR_isCDRSolOn hU hT hW₀ hP₀ hψ₀_cd hW₁_x hW₁_t
    (fun _ _ _ _ ↦ Real.exp_ne_zero _) hsol_P₀ hsol_ψ₀ hpot
  refine isCDRSolOn_congr hU hT ?_ hdarb
  intro x hx t ht
  have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
  have hW₀_at := hW₀.contDiffAt (hUT.mem_nhds hmem)
  have hW₀_x : DifferentiableAt ℝ (fun ξ ↦ W₀ ξ t) x :=
    (PDE.contDiffAt_spaceSlice hW₀_at).differentiableAt (by norm_num)
  exact (caseADarbouxPartner_eq_darbouxPartnerCDR hW₀_x).symm

/-- Pointwise shape invariance condition for parameterized prepotential
`W(x; a_n(t), t)` and shift function `R`:
`(∂_x W(x; a_n(t)))^2 + ∂_x^2 W(x; a_n(t)) = (∂_x W(x; a_{n+1}(t)))^2 - ∂_x^2 W(x; a_{n+1}(t)) +
R(a_n(t))`. -/
def IsShapeInvariantAt (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ) (R : ℝ → ℝ)
    (n : ℤ) (x t : ℝ) : Prop :=
  (PDE.spaceDeriv (fun ξ τ ↦ W ξ (a n τ) τ) x t) ^ 2 +
      PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a n τ) τ) x t =
    (PDE.spaceDeriv (fun ξ τ ↦ W ξ (a (n + 1) τ) τ) x t) ^ 2 -
      PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a (n + 1) τ) τ) x t + R (a n t)

/-- Definitional formula for `IsShapeInvariantAt`. -/
theorem isShapeInvariantAt_def (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ) (R : ℝ → ℝ)
    (n : ℤ) (x t : ℝ) :
    IsShapeInvariantAt W a R n x t =
      ((PDE.spaceDeriv (fun ξ τ ↦ W ξ (a n τ) τ) x t) ^ 2 +
          PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a n τ) τ) x t =
        (PDE.spaceDeriv (fun ξ τ ↦ W ξ (a (n + 1) τ) τ) x t) ^ 2 -
          PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a (n + 1) τ) τ) x t + R (a n t)) := by rfl

/-- Simplification lemma for `IsShapeInvariantAt`. -/
@[simp, grind =]
theorem isShapeInvariantAt_iff {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ}
    {n : ℤ} {x t : ℝ} :
    IsShapeInvariantAt W a R n x t ↔
      (PDE.spaceDeriv (fun ξ τ ↦ W ξ (a n τ) τ) x t) ^ 2 +
          PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a n τ) τ) x t =
        (PDE.spaceDeriv (fun ξ τ ↦ W ξ (a (n + 1) τ) τ) x t) ^ 2 -
          PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a (n + 1) τ) τ) x t + R (a n t) := by
  exact Iff.rfl

/-- Domain-wide shape invariance condition on `U ×ˢ T`. -/
def IsShapeInvariantOn (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ) (R : ℝ → ℝ)
    (n : ℤ) (U T : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ T, IsShapeInvariantAt W a R n x t

/-- Definitional formula for `IsShapeInvariantOn`. -/
theorem isShapeInvariantOn_def (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ) (R : ℝ → ℝ)
    (n : ℤ) (U T : Set ℝ) :
    IsShapeInvariantOn W a R n U T =
      (∀ x ∈ U, ∀ t ∈ T, IsShapeInvariantAt W a R n x t) := by rfl

/-- Simplification lemma for `IsShapeInvariantOn`. -/
@[simp, grind =]
theorem isShapeInvariantOn_iff {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ}
    {n : ℤ} {U T : Set ℝ} :
    IsShapeInvariantOn W a R n U T ↔ ∀ x ∈ U, ∀ t ∈ T, IsShapeInvariantAt W a R n x t := by
  exact Iff.rfl

/-- Case A hierarchy prepotential at step `k`:
`W_k(x, t) = W(x; a_{n-k}(t), t) + ∫_{t₀}^t ∑_{s ∈ [n-k, n)} R(a_s(τ)) dτ`. -/
noncomputable def caseAHierarchyPrepotential (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (k : ℕ) (x t : ℝ) : ℝ :=
  W x (a (n - k) t) t + ∫ τ in t₀..t, ∑ s ∈ Finset.Ico (n - k) n, R (a s τ)

/-- Definitional formula for `caseAHierarchyPrepotential`. -/
theorem caseAHierarchyPrepotential_def (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (k : ℕ) :
    caseAHierarchyPrepotential W a R n t₀ k = fun x t ↦
      W x (a (n - k) t) t + ∫ τ in t₀..t, ∑ s ∈ Finset.Ico (n - k) n, R (a s τ) := by rfl

/-- Pointwise evaluation formula for `caseAHierarchyPrepotential`. -/
@[simp, grind =]
theorem caseAHierarchyPrepotential_apply (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (k : ℕ) (x t : ℝ) :
    caseAHierarchyPrepotential W a R n t₀ k x t =
      W x (a (n - k) t) t + ∫ τ in t₀..t, ∑ s ∈ Finset.Ico (n - k) n, R (a s τ) := by rfl

/-- At `k = 0`, `caseAHierarchyPrepotential` reduces to `W(x; a_n(t), t)`. -/
theorem caseAHierarchyPrepotential_zero (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) :
    caseAHierarchyPrepotential W a R n t₀ 0 = fun x t ↦ W x (a n t) t := by
  ext x t
  simp

/-- Sufficient condition for time-derivative invariance under constant parameter shifts: if
`a_n(t)` enters `W` multiplicatively as `a * f(x) + g(x, t)` and `a'(τ) = a(τ) + c` differs by a
constant `c`, then `∂_t (a' * f + g) = ∂_t (a * f + g)`. -/
theorem multiplicative_shape_timeDeriv_eq {f : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {a a' : ℝ → ℝ}
    {c x t : ℝ} (hc : ∀ τ : ℝ, a' τ = a τ + c) (ha : DifferentiableAt ℝ a t)
    (hg : DifferentiableAt ℝ (fun τ ↦ g x τ) t) :
    PDE.timeDeriv (fun ξ τ ↦ a' τ * f ξ + g ξ τ) x t =
      PDE.timeDeriv (fun ξ τ ↦ a τ * f ξ + g ξ τ) x t := by
  have h1 : HasDerivAt (fun τ ↦ a' τ * f x + g x τ)
      (deriv a t * f x + deriv (fun τ ↦ g x τ) t) t := by
    have ha' : HasDerivAt a' (deriv a t) t := by
      simpa [funext hc] using ha.hasDerivAt.add_const c
    exact (ha'.mul_const (f x)).add hg.hasDerivAt
  have h2 : HasDerivAt (fun τ ↦ a τ * f x + g x τ)
      (deriv a t * f x + deriv (fun τ ↦ g x τ) t) t :=
    (ha.hasDerivAt.mul_const (f x)).add hg.hasDerivAt
  rw [PDE.timeDeriv_apply, PDE.timeDeriv_apply, h1.deriv, h2.deriv]

/-- Adjacent prepotentials `(W_k, W_{k+1})` in the Case A hierarchy satisfy `IsCaseARiccatiPairOn`
under shape invariance at `n - (k + 1)` and time-derivative invariance
`∂_t W(x; a_{n-(k+1)}(t), t) = ∂_t W(x; a_{n-k}(t), t)`. -/
theorem caseAHierarchyPrepotential_isCaseARiccatiPairOn
    {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ} {n : ℤ} {t₀ : ℝ} {k : ℕ}
    {U T : Set ℝ} (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T)
    (hSI : IsShapeInvariantOn W a R (n - (k + 1 : ℕ)) U T)
    (hW_dt : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n - (k + 1 : ℕ)) τ) τ) x t =
        PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n - k) τ) τ) x t)
    (hW_t₀ : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W x (a (n - k) τ) τ) t)
    (hW_t₁ : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W x (a (n - (k + 1 : ℕ)) τ) τ) t)
    (hR : ∀ s ∈ Finset.Ico (n - (k + 1 : ℕ)) n, ContinuousOn (fun τ ↦ R (a s τ)) T) :
    IsCaseARiccatiPairOn (caseAHierarchyPrepotential W a R n t₀ k)
      (caseAHierarchyPrepotential W a R n t₀ (k + 1)) U T := by
  let I₀ : ℝ → ℝ := fun τ ↦ ∫ s_1 in t₀..τ, ∑ s ∈ Finset.Ico (n - k) n, R (a s s_1)
  let I₁ : ℝ → ℝ := fun τ ↦ ∫ s_1 in t₀..τ, ∑ s ∈ Finset.Ico (n - (k + 1 : ℕ)) n, R (a s s_1)
  have hsub : Finset.Ico (n - (k : ℤ)) n ⊆ Finset.Ico (n - ((k + 1 : ℕ) : ℤ)) n :=
    Finset.Ico_subset_Ico_left (by omega)
  have hc₀ : ContinuousOn (fun τ ↦ ∑ s ∈ Finset.Ico (n - k) n, R (a s τ)) T :=
    continuousOn_finsetSum _ fun s hs ↦ hR s (hsub hs)
  have hc₁ : ContinuousOn (fun τ ↦ ∑ s ∈ Finset.Ico (n - (k + 1 : ℕ)) n, R (a s τ)) T :=
    continuousOn_finsetSum _ hR
  have hsum_split : ∀ τ : ℝ,
      (∑ s ∈ Finset.Ico (n - (k + 1 : ℕ)) n, R (a s τ)) =
        R (a (n - (k + 1 : ℕ)) τ) + ∑ s ∈ Finset.Ico (n - k) n, R (a s τ) := fun τ ↦ by
    have hins : insert (n - (k + 1 : ℕ) : ℤ) (Finset.Ico (n - (k : ℤ)) n) =
        Finset.Ico (n - (k + 1 : ℕ)) n := by
      have h1 : (n - (k : ℤ)) - 1 = n - ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      simpa [h1] using Finset.insert_Ico_left_eq_Ico_sub_one (by omega : n - (k : ℤ) ≤ n)
    have hnot : (n - (k + 1 : ℕ) : ℤ) ∉ Finset.Ico (n - (k : ℤ)) n := by
      rw [Finset.mem_Ico]
      omega
    rw [← hins, Finset.sum_insert hnot]
  intro x hx t ht
  rw [isCaseARiccatiPairAt_iff]
  have hdI₀ : HasDerivAt I₀ (∑ s ∈ Finset.Ico (n - k) n, R (a s t)) t :=
    hasDerivAt_intervalIntegral_of_continuousOn hTo hTc ht₀ ht hc₀
  have hdI₁ : HasDerivAt I₁ (∑ s ∈ Finset.Ico (n - (k + 1 : ℕ)) n, R (a s t)) t :=
    hasDerivAt_intervalIntegral_of_continuousOn hTo hTc ht₀ ht hc₁
  have hWk_x : PDE.spaceDeriv (caseAHierarchyPrepotential W a R n t₀ k) x t =
      PDE.spaceDeriv (fun ξ τ ↦ W ξ (a (n - k) τ) τ) x t := by
    rw [caseAHierarchyPrepotential_def]
    exact spaceDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n - k) τ) τ) I₀ x t
  have hWk_xx : PDE.spaceSecondDeriv (caseAHierarchyPrepotential W a R n t₀ k) x t =
      PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a (n - k) τ) τ) x t := by
    rw [caseAHierarchyPrepotential_def]
    exact spaceSecondDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n - k) τ) τ) I₀ x t
  have hWk_t : PDE.timeDeriv (caseAHierarchyPrepotential W a R n t₀ k) x t =
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n - k) τ) τ) x t +
        ∑ s ∈ Finset.Ico (n - k) n, R (a s t) := by
    rw [caseAHierarchyPrepotential_def]
    exact timeDeriv_add_timeOnly (hW_t₀ x hx t ht) hdI₀
  have hWkp_x : PDE.spaceDeriv (caseAHierarchyPrepotential W a R n t₀ (k + 1)) x t =
      PDE.spaceDeriv (fun ξ τ ↦ W ξ (a (n - (k + 1 : ℕ)) τ) τ) x t := by
    rw [caseAHierarchyPrepotential_def]
    exact spaceDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n - (k + 1 : ℕ)) τ) τ) I₁ x t
  have hWkp_xx : PDE.spaceSecondDeriv (caseAHierarchyPrepotential W a R n t₀ (k + 1)) x t =
      PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a (n - (k + 1 : ℕ)) τ) τ) x t := by
    rw [caseAHierarchyPrepotential_def]
    exact spaceSecondDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n - (k + 1 : ℕ)) τ) τ) I₁ x t
  have hWkp_t : PDE.timeDeriv (caseAHierarchyPrepotential W a R n t₀ (k + 1)) x t =
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n - (k + 1 : ℕ)) τ) τ) x t +
        (R (a (n - (k + 1 : ℕ)) t) + ∑ s ∈ Finset.Ico (n - k) n, R (a s t)) := by
    rw [caseAHierarchyPrepotential_def,
      timeDeriv_add_timeOnly (hW_t₁ x hx t ht) hdI₁, hsum_split t]
  have hsi := hSI x hx t ht
  rw [isShapeInvariantAt_iff,
    show (n - ((k + 1 : ℕ) : ℤ)) + 1 = n - (k : ℤ) by push_cast; ring] at hsi
  rw [hWk_x, hWk_xx, hWk_t, hWkp_x, hWkp_xx, hWkp_t, hW_dt x hx t ht]
  linarith

/-- Recursive solution hierarchy `P_k` for Case A. -/
noncomputable def caseAHierarchySol (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (P₀ : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => P₀
  | k + 1 =>
      caseADarbouxPartner
        (caseAHierarchyPrepotential W a R n t₀ k)
        (caseAHierarchyPrepotential W a R n t₀ (k + 1))
        (caseAHierarchySol W a R n t₀ P₀ k)

/-- Base case `k = 0` for `caseAHierarchySol`. -/
@[simp, grind =]
theorem caseAHierarchySol_zero (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (P₀ : ℝ → ℝ → ℝ) :
    caseAHierarchySol W a R n t₀ P₀ 0 = P₀ := by rfl

/-- Recursive step `k + 1` for `caseAHierarchySol`. -/
@[simp, grind =]
theorem caseAHierarchySol_succ (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (P₀ : ℝ → ℝ → ℝ) (k : ℕ) :
    caseAHierarchySol W a R n t₀ P₀ (k + 1) =
      caseADarbouxPartner
        (caseAHierarchyPrepotential W a R n t₀ k)
        (caseAHierarchyPrepotential W a R n t₀ (k + 1))
        (caseAHierarchySol W a R n t₀ P₀ k) := by rfl

private lemma caseAHierarchyPrepotential_contDiffOn
    {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ} {n : ℤ} {t₀ : ℝ}
    {k j : ℕ} {U T : Set ℝ}
    (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T) (hjk : j ≤ k)
    (hW_reg : ContDiffOn ℝ (3 + k : ℕ)
      (fun p : ℝ × ℝ ↦ W p.1 (a (n - j) p.2) p.2) (U ×ˢ T))
    (hR_reg : ∀ s ∈ Finset.Ico (n - k) n, ContDiffOn ℝ (2 + k : ℕ) (fun τ ↦ R (a s τ)) T) :
    ContDiffOn ℝ (3 + k : ℕ)
      (Function.uncurry (caseAHierarchyPrepotential W a R n t₀ j)) (U ×ˢ T) := by
  have hsub : Finset.Ico (n - (j : ℤ)) n ⊆ Finset.Ico (n - (k : ℤ)) n :=
    Finset.Ico_subset_Ico_left (by omega)
  have hsum : ContDiffOn ℝ (2 + k : ℕ) (fun τ ↦ ∑ s ∈ Finset.Ico (n - j) n, R (a s τ)) T :=
    ContDiffOn.sum fun s hs ↦ hR_reg s (hsub hs)
  have hint : ContDiffOn ℝ (3 + k : ℕ)
      (fun τ ↦ ∫ s_1 in t₀..τ, ∑ s ∈ Finset.Ico (n - j) n, R (a s s_1)) T := by
    have hcd := contDiffOn_intervalIntegral hTo hTc ht₀ (2 + k) hsum
    rwa [show ((2 + k + 1 : ℕ) : ℕ∞ω) = ((3 + k : ℕ) : ℕ∞ω) by
      exact congrArg Nat.cast (by omega)] at hcd
  have hint2 : ContDiffOn ℝ (3 + k : ℕ)
      (fun p : ℝ × ℝ ↦ ∫ τ in t₀..p.2, ∑ s ∈ Finset.Ico (n - j) n, R (a s τ)) (U ×ˢ T) :=
    hint.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  exact hW_reg.add hint2

/-- **Case A SUSY hierarchy theorem**: under `C^{3+k}` regularity of `P₀` and the parameterized
prepotentials `W(·; a_{n-j}(·), ·)` (`j ≤ k`), `C^{2+k}` regularity of the shifts `R(a_s ·)`,
shape invariance at indices `n - (j + 1)` (`j < k`), and time-derivative invariance
`∂_t W(x; a_{n-(j+1)}(t), t) = ∂_t W(x; a_{n-j}(t), t)`, `caseAHierarchySol W a R n t₀ P₀ k`
solves the `k`-th Case A partner CDR equation on `U ×ˢ T`. -/
theorem caseAHierarchySol_isCDRSolOn
    {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ} {n : ℤ} {t₀ : ℝ}
    {P₀ : ℝ → ℝ → ℝ} {k : ℕ} {U T : Set ℝ}
    (hU : IsOpen U) (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T)
    (hP₀ : ContDiffOn ℝ (3 + k : ℕ) (Function.uncurry P₀) (U ×ˢ T))
    (hW_reg : ∀ j ≤ k, ContDiffOn ℝ (3 + k : ℕ)
      (fun p : ℝ × ℝ ↦ W p.1 (a (n - j) p.2) p.2) (U ×ˢ T))
    (hR_reg : ∀ s ∈ Finset.Ico (n - k) n, ContDiffOn ℝ (2 + k : ℕ) (fun τ ↦ R (a s τ)) T)
    (hSI : ∀ j < k, IsShapeInvariantOn W a R (n - (j + 1 : ℕ)) U T)
    (hW_dt : ∀ j < k, ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n - (j + 1 : ℕ)) τ) τ) x t =
        PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n - j) τ) τ) x t)
    (hsol₀ : IsCDRSolOn P₀ (prepotentialConvection (fun ξ τ ↦ W ξ (a n τ) τ))
      (fun ξ τ ↦ -2 * PDE.spaceSecondDeriv (fun z s ↦ W z (a n s) s) ξ τ) U T) :
    IsCDRSolOn (caseAHierarchySol W a R n t₀ P₀ k)
      (prepotentialConvection (caseAHierarchyPrepotential W a R n t₀ k))
      (fun ξ τ ↦ -2 * PDE.spaceSecondDeriv (caseAHierarchyPrepotential W a R n t₀ k) ξ τ)
      U T := by
  have hUT : IsOpen (U ×ˢ T) := hU.prod hTo
  have hinv : ∀ j : ℕ, j ≤ k →
      ContDiffOn ℝ (3 + (k - j) : ℕ)
        (Function.uncurry (caseAHierarchySol W a R n t₀ P₀ j)) (U ×ˢ T) ∧
      IsCDRSolOn (caseAHierarchySol W a R n t₀ P₀ j)
        (prepotentialConvection (caseAHierarchyPrepotential W a R n t₀ j))
        (fun ξ τ ↦ -2 * PDE.spaceSecondDeriv (caseAHierarchyPrepotential W a R n t₀ j) ξ τ)
        U T := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · simpa using hP₀
      · simpa [caseAHierarchyPrepotential_zero] using hsol₀
    | succ j ih =>
      intro hjk
      have hjk' : j ≤ k := Nat.le_of_succ_le hjk
      have hjlt : j < k := hjk
      rcases ih hjk' with ⟨hP_cd, hP_sol⟩
      let Wj := caseAHierarchyPrepotential W a R n t₀ j
      let Wj1 := caseAHierarchyPrepotential W a R n t₀ (j + 1)
      let Pj := caseAHierarchySol W a R n t₀ P₀ j
      have hWj_cd : ContDiffOn ℝ (3 + k : ℕ) (Function.uncurry Wj) (U ×ˢ T) :=
        caseAHierarchyPrepotential_contDiffOn hTo hTc ht₀ hjk' (hW_reg j hjk') hR_reg
      have hWj1_cd : ContDiffOn ℝ (3 + k : ℕ) (Function.uncurry Wj1) (U ×ˢ T) :=
        caseAHierarchyPrepotential_contDiffOn hTo hTc ht₀ hjk (hW_reg (j + 1) hjk) hR_reg
      have hWj_3 : ContDiffOn ℝ 3 (Function.uncurry Wj) (U ×ˢ T) :=
        hWj_cd.of_le (by exact_mod_cast (by omega : 3 ≤ 3 + k))
      have hPj_3 : ContDiffOn ℝ 3 (Function.uncurry Pj) (U ×ˢ T) :=
        hP_cd.of_le (by exact_mod_cast (by omega : 3 ≤ 3 + (k - j)))
      have hWj1_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ Wj1 ξ t) x := fun x hx t ht ↦ by
        have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
        exact (PDE.contDiffAt_spaceSlice (hWj1_cd.contDiffAt (hUT.mem_nhds hmem))).of_le
          (by exact_mod_cast (by omega : 2 ≤ 3 + k))
      have hWj1_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ Wj1 x τ) t := fun x hx t ht ↦ by
        have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
        exact ((PDE.contDiffAt_timeSlice (hWj1_cd.contDiffAt (hUT.mem_nhds hmem))).of_le
          (by exact_mod_cast (by omega : 1 ≤ 3 + k))).differentiableAt one_ne_zero
      have hW_t₀ : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W x (a (n - j) τ) τ) t :=
        fun x hx t ht ↦ by
          have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
          have hW_at : ContDiffAt ℝ (3 + k : ℕ)
              (Function.uncurry fun ξ τ ↦ W ξ (a (n - j) τ) τ) (x, t) :=
            (hW_reg j hjk').contDiffAt (hUT.mem_nhds hmem)
          exact ((PDE.contDiffAt_timeSlice hW_at).of_le
            (by exact_mod_cast (by omega : 1 ≤ 3 + k))).differentiableAt one_ne_zero
      have hW_t₁ : ∀ x ∈ U, ∀ t ∈ T,
          DifferentiableAt ℝ (fun τ ↦ W x (a (n - (j + 1 : ℕ)) τ) τ) t := fun x hx t ht ↦ by
        have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
        have hW_at : ContDiffAt ℝ (3 + k : ℕ)
            (Function.uncurry fun ξ τ ↦ W ξ (a (n - (j + 1 : ℕ)) τ) τ) (x, t) :=
          (hW_reg (j + 1) hjk).contDiffAt (hUT.mem_nhds hmem)
        exact ((PDE.contDiffAt_timeSlice hW_at).of_le
          (by exact_mod_cast (by omega : 1 ≤ 3 + k))).differentiableAt one_ne_zero
      have hsub : Finset.Ico (n - ((j + 1 : ℕ) : ℤ)) n ⊆ Finset.Ico (n - (k : ℤ)) n :=
        Finset.Ico_subset_Ico_left (by omega)
      have hR_cont : ∀ s ∈ Finset.Ico (n - (j + 1 : ℕ)) n, ContinuousOn (fun τ ↦ R (a s τ)) T :=
        fun s hs ↦ (hR_reg s (hsub hs)).continuousOn
      have hric := caseAHierarchyPrepotential_isCaseARiccatiPairOn hTo hTc ht₀ (hSI j hjlt)
        (hW_dt j hjlt) hW_t₀ hW_t₁ hR_cont
      refine ⟨?_, ?_⟩
      · have hord_W : ContDiffOn ℝ (3 + (k - (j + 1)) + 1 : ℕ) (Function.uncurry Wj) (U ×ˢ T) :=
          hWj_cd.of_le (by exact_mod_cast (by omega : 3 + (k - (j + 1)) + 1 ≤ 3 + k))
        have hord_W1 : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ) (Function.uncurry Wj1) (U ×ˢ T) :=
          hWj1_cd.of_le (by exact_mod_cast (by omega : 3 + (k - (j + 1)) ≤ 3 + k))
        have hord_P :
            ContDiffOn ℝ (3 + (k - (j + 1)) + 1 : ℕ) (Function.uncurry Pj) (U ×ˢ T) := by
          rwa [show 3 + (k - (j + 1)) + 1 = 3 + (k - j) by omega]
        have hprod : ContDiffOn ℝ (3 + (k - (j + 1)) + 1 : ℕ)
            (Function.uncurry (fun ξ τ ↦ Real.exp (Wj ξ τ) * Pj ξ τ)) (U ×ˢ T) :=
          hord_W.exp.mul hord_P
        have hdx1 : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ)
            (Function.uncurry (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (Wj ξ τ) * Pj ξ τ)))
            (U ×ˢ T) :=
          contDiffOn_spaceDeriv hU hTo hprod
        have hdx0 : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ)
            (Function.uncurry (PDE.spaceDeriv Wj)) (U ×ˢ T) :=
          contDiffOn_spaceDeriv hU hTo hord_W
        have hprod_m : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ)
            (Function.uncurry (fun ξ τ ↦ Real.exp (Wj ξ τ) * Pj ξ τ)) (U ×ˢ T) :=
          hprod.of_le (by exact_mod_cast (by omega : 3 + (k - (j + 1)) ≤ 3 + (k - (j + 1)) + 1))
        exact (hord_W1.neg.exp).mul (hdx1.sub (hdx0.mul hprod_m))
      · exact caseADarbouxPartner_isCDRSolOn hU hTo hWj_3 hPj_3 hWj1_x hWj1_t hP_sol hric
  exact (hinv k le_rfl).2

end CaseA

/-! ### Section 2.2: Case B (`r₀ = -2 ∂_t W₀`) and Shape-Invariant Hierarchy -/

section CaseB

/-- Case B imaginary-time Schrödinger potential associated with prepotential `W`:
`V_B(x, t) = (∂_x W)^2 - ∂_x^2 W + ∂_t W`. -/
noncomputable def caseBPotential (W : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  (PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t + PDE.timeDeriv W x t

/-- Definitional formula for `caseBPotential`. -/
theorem caseBPotential_def (W : ℝ → ℝ → ℝ) :
    caseBPotential W = fun x t ↦
      (PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t + PDE.timeDeriv W x t := by rfl

/-- Pointwise evaluation formula for `caseBPotential`. -/
@[simp, grind =]
theorem caseBPotential_apply (W : ℝ → ℝ → ℝ) (x t : ℝ) :
    caseBPotential W x t =
      (PDE.spaceDeriv W x t) ^ 2 - PDE.spaceSecondDeriv W x t + PDE.timeDeriv W x t := by rfl

/-- Specialization of `cdrPotential` to the Case B reaction coefficient `r = -2 ∂_t W`. -/
theorem cdrPotential_neg_two_timeDeriv (W : ℝ → ℝ → ℝ) (x t : ℝ) :
    cdrPotential W (fun ξ τ ↦ -2 * PDE.timeDeriv W ξ τ) x t = caseBPotential W x t := by
  rw [cdrPotential_apply, caseBPotential_apply]
  ring

/-- The auxiliary function `ψ₀(x, t) = exp(-W(x, t))` solves the Case B imaginary-time
Schrödinger equation with potential `caseBPotential W` at `(x, t)`. -/
theorem exp_neg_isImaginaryTimeSchrodingerAt_caseBPotential {W : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : ContDiffAt ℝ 2 (fun ξ ↦ W ξ t) x)
    (hW_t : DifferentiableAt ℝ (fun τ ↦ W x τ) t) :
    PDE.IsImaginaryTimeSchrodingerAt (caseBPotential W) (fun ξ τ ↦ Real.exp (-W ξ τ)) x t := by
  rw [PDE.isImaginaryTimeSchrodingerAt_iff, caseBPotential_apply,
    exp_neg_timeDeriv hW_t, exp_neg_spaceSecondDeriv hW_x]
  ring

/-- Pointwise Case B generalized Riccati equation:
`(∂_x W₀)^2 + ∂_x^2 W₀ + ∂_t W₀ = (∂_x W₁)^2 - ∂_x^2 W₁ + ∂_t W₁`. -/
def IsCaseBRiccatiPairAt (W₀ W₁ : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  (PDE.spaceDeriv W₀ x t) ^ 2 + PDE.spaceSecondDeriv W₀ x t + PDE.timeDeriv W₀ x t =
    (PDE.spaceDeriv W₁ x t) ^ 2 - PDE.spaceSecondDeriv W₁ x t + PDE.timeDeriv W₁ x t

/-- Definitional formula for `IsCaseBRiccatiPairAt`. -/
theorem isCaseBRiccatiPairAt_def (W₀ W₁ : ℝ → ℝ → ℝ) (x t : ℝ) :
    IsCaseBRiccatiPairAt W₀ W₁ x t =
      ((PDE.spaceDeriv W₀ x t) ^ 2 + PDE.spaceSecondDeriv W₀ x t + PDE.timeDeriv W₀ x t =
        (PDE.spaceDeriv W₁ x t) ^ 2 - PDE.spaceSecondDeriv W₁ x t + PDE.timeDeriv W₁ x t) := by
  rfl

/-- Simplification lemma for `IsCaseBRiccatiPairAt`. -/
@[simp, grind =]
theorem isCaseBRiccatiPairAt_iff {W₀ W₁ : ℝ → ℝ → ℝ} {x t : ℝ} :
    IsCaseBRiccatiPairAt W₀ W₁ x t ↔
      (PDE.spaceDeriv W₀ x t) ^ 2 + PDE.spaceSecondDeriv W₀ x t + PDE.timeDeriv W₀ x t =
        (PDE.spaceDeriv W₁ x t) ^ 2 - PDE.spaceSecondDeriv W₁ x t + PDE.timeDeriv W₁ x t := by
  exact Iff.rfl

/-- Domain-wide Case B generalized Riccati relation on `U ×ˢ T`. -/
def IsCaseBRiccatiPairOn (W₀ W₁ : ℝ → ℝ → ℝ) (U T : Set ℝ) : Prop :=
  ∀ x ∈ U, ∀ t ∈ T, IsCaseBRiccatiPairAt W₀ W₁ x t

/-- Definitional formula for `IsCaseBRiccatiPairOn`. -/
theorem isCaseBRiccatiPairOn_def (W₀ W₁ : ℝ → ℝ → ℝ) (U T : Set ℝ) :
    IsCaseBRiccatiPairOn W₀ W₁ U T =
      (∀ x ∈ U, ∀ t ∈ T, IsCaseBRiccatiPairAt W₀ W₁ x t) := by rfl

/-- Simplification lemma for `IsCaseBRiccatiPairOn`. -/
@[simp, grind =]
theorem isCaseBRiccatiPairOn_iff {W₀ W₁ : ℝ → ℝ → ℝ} {U T : Set ℝ} :
    IsCaseBRiccatiPairOn W₀ W₁ U T ↔ ∀ x ∈ U, ∀ t ∈ T, IsCaseBRiccatiPairAt W₀ W₁ x t := by
  exact Iff.rfl

/-- Case B Darboux partner CDR solution:
`P₁(x, t) = exp(-W₁(x, t)) (∂_x + ∂_x W₀(x, t)) (exp(W₀(x, t)) P₀(x, t))`. -/
noncomputable def caseBDarbouxPartner (W₀ W₁ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-W₁ x t) *
    (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t +
      PDE.spaceDeriv W₀ x t * (Real.exp (W₀ x t) * P₀ x t))

/-- Definitional formula for `caseBDarbouxPartner`. -/
theorem caseBDarbouxPartner_def (W₀ W₁ P₀ : ℝ → ℝ → ℝ) :
    caseBDarbouxPartner W₀ W₁ P₀ = fun x t ↦
      Real.exp (-W₁ x t) *
        (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t +
          PDE.spaceDeriv W₀ x t * (Real.exp (W₀ x t) * P₀ x t)) := by rfl

/-- Pointwise evaluation formula for `caseBDarbouxPartner`. -/
@[simp, grind =]
theorem caseBDarbouxPartner_apply (W₀ W₁ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    caseBDarbouxPartner W₀ W₁ P₀ x t =
      Real.exp (-W₁ x t) *
        (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t +
          PDE.spaceDeriv W₀ x t * (Real.exp (W₀ x t) * P₀ x t)) := by rfl

/-- `caseBDarbouxPartner` coincides with `darbouxPartnerCDR` for auxiliary function `exp(-W₀)`. -/
theorem caseBDarbouxPartner_eq_darbouxPartnerCDR {W₀ W₁ P₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW₀_x : DifferentiableAt ℝ (fun ξ ↦ W₀ ξ t) x) :
    caseBDarbouxPartner W₀ W₁ P₀ x t =
      darbouxPartnerCDR W₀ W₁ (fun ξ τ ↦ Real.exp (-W₀ ξ τ)) P₀ x t := by
  rw [caseBDarbouxPartner_apply, darbouxPartnerCDR_apply,
    PDE.timeDepDarbouxTransform_eq_sub (Real.exp_ne_zero (-W₀ x t)), exp_neg_spaceDeriv hW₀_x,
    mul_div_cancel_left₀ _ (Real.exp_ne_zero (-W₀ x t))]
  ring

/-- **Case B Darboux partner theorem**: if `P₀` solves the Case B CDR equation for `W₀` on open
`U ×ˢ T` and `(W₀, W₁)` satisfies `IsCaseBRiccatiPairOn W₀ W₁ U T`, then
`caseBDarbouxPartner W₀ W₁ P₀` solves the partner Case B CDR equation for `W₁` on `U ×ˢ T`. -/
theorem caseBDarbouxPartner_isCDRSolOn {W₀ W₁ P₀ : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hW₀ : ContDiffOn ℝ 3 (Function.uncurry W₀) (U ×ˢ T))
    (hP₀ : ContDiffOn ℝ 3 (Function.uncurry P₀) (U ×ˢ T))
    (hW₁_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ W₁ ξ t) x)
    (hW₁_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W₁ x τ) t)
    (hsol_P₀ : IsCDRSolOn P₀ (prepotentialConvection W₀)
      (fun ξ τ ↦ -2 * PDE.timeDeriv W₀ ξ τ) U T)
    (hric : IsCaseBRiccatiPairOn W₀ W₁ U T) :
    IsCDRSolOn (caseBDarbouxPartner W₀ W₁ P₀) (prepotentialConvection W₁)
      (fun ξ τ ↦ -2 * PDE.timeDeriv W₁ ξ τ) U T := by
  let ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (-W₀ ξ τ)
  let r₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ -2 * PDE.timeDeriv W₀ ξ τ
  let r₁ : ℝ → ℝ → ℝ := fun ξ τ ↦ -2 * PDE.timeDeriv W₁ ξ τ
  have hUT : IsOpen (U ×ˢ T) := hU.prod hT
  have hψ₀_cd : ContDiffOn ℝ 3 (Function.uncurry ψ₀) (U ×ˢ T) := (hW₀.neg).exp
  have hsol_ψ₀ : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential W₀ r₀) ψ₀ U T := by
    rw [PDE.isImaginaryTimeSchrodingerOn_iff]
    intro x hx t ht
    have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
    have hW₀_at := hW₀.contDiffAt (hUT.mem_nhds hmem)
    have hS := exp_neg_isImaginaryTimeSchrodingerAt_caseBPotential
      ((PDE.contDiffAt_spaceSlice hW₀_at).of_le (by norm_num))
      ((PDE.contDiffAt_timeSlice hW₀_at).differentiableAt (by norm_num))
    rw [PDE.isImaginaryTimeSchrodingerAt_iff, cdrPotential_neg_two_timeDeriv]
    exact PDE.isImaginaryTimeSchrodingerAt_iff.mp hS
  have hpot : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDepDarbouxPotential (cdrPotential W₀ r₀) ψ₀ x t = cdrPotential W₁ r₁ x t := by
    intro x hx t ht
    have hlog : PDE.spaceSecondDeriv (fun ξ τ ↦ Real.log |ψ₀ ξ τ|) x t =
        -PDE.spaceSecondDeriv W₀ x t := by
      have heq : (fun ξ ↦ Real.log |ψ₀ ξ t|) =ᶠ[𝓝 x] fun ξ ↦ (fun z τ ↦ -W₀ z τ) ξ t :=
        Eventually.of_forall fun ξ ↦ by simp [ψ₀, abs_of_pos (Real.exp_pos _)]
      rw [PDE.spaceSecondDeriv_congr_space (g := fun z τ ↦ -W₀ z τ) heq,
        PDE.spaceSecondDeriv_apply]
      have hd1 : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ -W₀ z τ) ξ t) =
          fun ξ ↦ -PDE.spaceDeriv W₀ ξ t := funext fun ξ ↦ by
        rw [PDE.spaceDeriv_apply, PDE.spaceDeriv_apply, deriv.fun_neg]
      rw [hd1, deriv.fun_neg, PDE.spaceSecondDeriv_apply]
    rw [PDE.timeDepDarbouxPotential_apply, hlog, cdrPotential_neg_two_timeDeriv,
      cdrPotential_neg_two_timeDeriv, caseBPotential_apply, caseBPotential_apply]
    have hr := hric x hx t ht
    rw [isCaseBRiccatiPairAt_iff] at hr
    linarith
  have hdarb := darbouxPartnerCDR_isCDRSolOn hU hT hW₀ hP₀ hψ₀_cd hW₁_x hW₁_t
    (fun _ _ _ _ ↦ Real.exp_ne_zero _) hsol_P₀ hsol_ψ₀ hpot
  refine isCDRSolOn_congr hU hT ?_ hdarb
  intro x hx t ht
  have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
  have hW₀_at := hW₀.contDiffAt (hUT.mem_nhds hmem)
  have hW₀_x : DifferentiableAt ℝ (fun ξ ↦ W₀ ξ t) x :=
    (PDE.contDiffAt_spaceSlice hW₀_at).differentiableAt (by norm_num)
  exact (caseBDarbouxPartner_eq_darbouxPartnerCDR hW₀_x).symm

/-- Case B hierarchy prepotential at step `k`:
`W_k(x, t) = W(x; a_{n+k}(t), t) + ∫_{t₀}^t ∑_{s ∈ [n, n+k)} R(a_s(τ)) dτ`. -/
noncomputable def caseBHierarchyPrepotential (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (k : ℕ) (x t : ℝ) : ℝ :=
  W x (a (n + k) t) t + ∫ τ in t₀..t, ∑ s ∈ Finset.Ico n (n + k), R (a s τ)

/-- Definitional formula for `caseBHierarchyPrepotential`. -/
theorem caseBHierarchyPrepotential_def (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (k : ℕ) :
    caseBHierarchyPrepotential W a R n t₀ k = fun x t ↦
      W x (a (n + k) t) t + ∫ τ in t₀..t, ∑ s ∈ Finset.Ico n (n + k), R (a s τ) := by rfl

/-- Pointwise evaluation formula for `caseBHierarchyPrepotential`. -/
@[simp, grind =]
theorem caseBHierarchyPrepotential_apply (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (k : ℕ) (x t : ℝ) :
    caseBHierarchyPrepotential W a R n t₀ k x t =
      W x (a (n + k) t) t + ∫ τ in t₀..t, ∑ s ∈ Finset.Ico n (n + k), R (a s τ) := by rfl

/-- At `k = 0`, `caseBHierarchyPrepotential` reduces to `W(x; a_n(t), t)`. -/
theorem caseBHierarchyPrepotential_zero (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) :
    caseBHierarchyPrepotential W a R n t₀ 0 = fun x t ↦ W x (a n t) t := by
  ext x t
  simp

/-- Adjacent prepotentials `(W_k, W_{k+1})` in the Case B hierarchy satisfy `IsCaseBRiccatiPairOn`
under shape invariance at `n + k` (with the `a_{n+k+1}` shift) and time-derivative invariance
`∂_t W(x; a_{n+k+1}(t), t) = ∂_t W(x; a_{n+k}(t), t)`. -/
theorem caseBHierarchyPrepotential_isCaseBRiccatiPairOn
    {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ} {n : ℤ} {t₀ : ℝ} {k : ℕ}
    {U T : Set ℝ} (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T)
    (hSI : IsShapeInvariantOn W a R (n + k) U T)
    (hW_dt : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n + (k + 1 : ℕ)) τ) τ) x t =
        PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n + k) τ) τ) x t)
    (hW_t₀ : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W x (a (n + k) τ) τ) t)
    (hW_t₁ : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W x (a (n + (k + 1 : ℕ)) τ) τ) t)
    (hR : ∀ s ∈ Finset.Ico n (n + (k + 1 : ℕ)), ContinuousOn (fun τ ↦ R (a s τ)) T) :
    IsCaseBRiccatiPairOn (caseBHierarchyPrepotential W a R n t₀ k)
      (caseBHierarchyPrepotential W a R n t₀ (k + 1)) U T := by
  let I₀ : ℝ → ℝ := fun τ ↦ ∫ s_1 in t₀..τ, ∑ s ∈ Finset.Ico n (n + k), R (a s s_1)
  let I₁ : ℝ → ℝ := fun τ ↦ ∫ s_1 in t₀..τ, ∑ s ∈ Finset.Ico n (n + (k + 1 : ℕ)), R (a s s_1)
  have hsub : Finset.Ico n (n + (k : ℤ)) ⊆ Finset.Ico n (n + ((k + 1 : ℕ) : ℤ)) :=
    Finset.Ico_subset_Ico_right (by omega)
  have hc₀ : ContinuousOn (fun τ ↦ ∑ s ∈ Finset.Ico n (n + k), R (a s τ)) T :=
    continuousOn_finsetSum _ fun s hs ↦ hR s (hsub hs)
  have hc₁ : ContinuousOn (fun τ ↦ ∑ s ∈ Finset.Ico n (n + (k + 1 : ℕ)), R (a s τ)) T :=
    continuousOn_finsetSum _ hR
  have hsum_split : ∀ τ : ℝ,
      (∑ s ∈ Finset.Ico n (n + (k + 1 : ℕ)), R (a s τ)) =
        R (a (n + k) τ) + ∑ s ∈ Finset.Ico n (n + k), R (a s τ) := fun τ ↦ by
    have hins : insert (n + (k : ℤ)) (Finset.Ico n (n + (k : ℤ))) =
        Finset.Ico n (n + (k + 1 : ℕ)) := by
      have h1 : (n + (k : ℤ)) + 1 = n + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      simpa [h1] using Finset.insert_Ico_right_eq_Ico_add_one (by omega : n ≤ n + (k : ℤ))
    have hnot : (n + (k : ℤ)) ∉ Finset.Ico n (n + (k : ℤ)) := by
      rw [Finset.mem_Ico]
      omega
    rw [← hins, Finset.sum_insert hnot]
  intro x hx t ht
  rw [isCaseBRiccatiPairAt_iff]
  have hdI₀ : HasDerivAt I₀ (∑ s ∈ Finset.Ico n (n + k), R (a s t)) t :=
    hasDerivAt_intervalIntegral_of_continuousOn hTo hTc ht₀ ht hc₀
  have hdI₁ : HasDerivAt I₁ (∑ s ∈ Finset.Ico n (n + (k + 1 : ℕ)), R (a s t)) t :=
    hasDerivAt_intervalIntegral_of_continuousOn hTo hTc ht₀ ht hc₁
  have hWk_x : PDE.spaceDeriv (caseBHierarchyPrepotential W a R n t₀ k) x t =
      PDE.spaceDeriv (fun ξ τ ↦ W ξ (a (n + k) τ) τ) x t := by
    rw [caseBHierarchyPrepotential_def]
    exact spaceDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n + k) τ) τ) I₀ x t
  have hWk_xx : PDE.spaceSecondDeriv (caseBHierarchyPrepotential W a R n t₀ k) x t =
      PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a (n + k) τ) τ) x t := by
    rw [caseBHierarchyPrepotential_def]
    exact spaceSecondDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n + k) τ) τ) I₀ x t
  have hWk_t : PDE.timeDeriv (caseBHierarchyPrepotential W a R n t₀ k) x t =
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n + k) τ) τ) x t +
        ∑ s ∈ Finset.Ico n (n + k), R (a s t) := by
    rw [caseBHierarchyPrepotential_def]
    exact timeDeriv_add_timeOnly (hW_t₀ x hx t ht) hdI₀
  have hWkp_x : PDE.spaceDeriv (caseBHierarchyPrepotential W a R n t₀ (k + 1)) x t =
      PDE.spaceDeriv (fun ξ τ ↦ W ξ (a (n + (k + 1 : ℕ)) τ) τ) x t := by
    rw [caseBHierarchyPrepotential_def]
    exact spaceDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n + (k + 1 : ℕ)) τ) τ) I₁ x t
  have hWkp_xx : PDE.spaceSecondDeriv (caseBHierarchyPrepotential W a R n t₀ (k + 1)) x t =
      PDE.spaceSecondDeriv (fun ξ τ ↦ W ξ (a (n + (k + 1 : ℕ)) τ) τ) x t := by
    rw [caseBHierarchyPrepotential_def]
    exact spaceSecondDeriv_add_timeOnly (fun ξ τ ↦ W ξ (a (n + (k + 1 : ℕ)) τ) τ) I₁ x t
  have hWkp_t : PDE.timeDeriv (caseBHierarchyPrepotential W a R n t₀ (k + 1)) x t =
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n + (k + 1 : ℕ)) τ) τ) x t +
        (R (a (n + k) t) + ∑ s ∈ Finset.Ico n (n + k), R (a s t)) := by
    rw [caseBHierarchyPrepotential_def,
      timeDeriv_add_timeOnly (hW_t₁ x hx t ht) hdI₁, hsum_split t]
  have hsi := hSI x hx t ht
  rw [isShapeInvariantAt_iff,
    show (n + (k : ℤ)) + 1 = n + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hsi
  rw [hWk_x, hWk_xx, hWk_t, hWkp_x, hWkp_xx, hWkp_t, hW_dt x hx t ht]
  linarith

/-- Recursive solution hierarchy `P_k` for Case B. -/
noncomputable def caseBHierarchySol (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (P₀ : ℝ → ℝ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0 => P₀
  | k + 1 =>
      caseBDarbouxPartner
        (caseBHierarchyPrepotential W a R n t₀ k)
        (caseBHierarchyPrepotential W a R n t₀ (k + 1))
        (caseBHierarchySol W a R n t₀ P₀ k)

/-- Base case `k = 0` for `caseBHierarchySol`. -/
@[simp, grind =]
theorem caseBHierarchySol_zero (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (P₀ : ℝ → ℝ → ℝ) :
    caseBHierarchySol W a R n t₀ P₀ 0 = P₀ := by rfl

/-- Recursive step `k + 1` for `caseBHierarchySol`. -/
@[simp, grind =]
theorem caseBHierarchySol_succ (W : ℝ → ℝ → ℝ → ℝ) (a : ℤ → ℝ → ℝ)
    (R : ℝ → ℝ) (n : ℤ) (t₀ : ℝ) (P₀ : ℝ → ℝ → ℝ) (k : ℕ) :
    caseBHierarchySol W a R n t₀ P₀ (k + 1) =
      caseBDarbouxPartner
        (caseBHierarchyPrepotential W a R n t₀ k)
        (caseBHierarchyPrepotential W a R n t₀ (k + 1))
        (caseBHierarchySol W a R n t₀ P₀ k) := by rfl

private lemma caseBHierarchyPrepotential_contDiffOn
    {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ} {n : ℤ} {t₀ : ℝ}
    {k j : ℕ} {U T : Set ℝ}
    (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T) (hjk : j ≤ k)
    (hW_reg : ContDiffOn ℝ (3 + k : ℕ)
      (fun p : ℝ × ℝ ↦ W p.1 (a (n + j) p.2) p.2) (U ×ˢ T))
    (hR_reg : ∀ s ∈ Finset.Ico n (n + k), ContDiffOn ℝ (2 + k : ℕ) (fun τ ↦ R (a s τ)) T) :
    ContDiffOn ℝ (3 + k : ℕ)
      (Function.uncurry (caseBHierarchyPrepotential W a R n t₀ j)) (U ×ˢ T) := by
  have hsub : Finset.Ico n (n + (j : ℤ)) ⊆ Finset.Ico n (n + (k : ℤ)) :=
    Finset.Ico_subset_Ico_right (by omega)
  have hsum : ContDiffOn ℝ (2 + k : ℕ) (fun τ ↦ ∑ s ∈ Finset.Ico n (n + j), R (a s τ)) T :=
    ContDiffOn.sum fun s hs ↦ hR_reg s (hsub hs)
  have hint : ContDiffOn ℝ (3 + k : ℕ)
      (fun τ ↦ ∫ s_1 in t₀..τ, ∑ s ∈ Finset.Ico n (n + j), R (a s s_1)) T := by
    have hcd := contDiffOn_intervalIntegral hTo hTc ht₀ (2 + k) hsum
    rwa [show ((2 + k + 1 : ℕ) : ℕ∞ω) = ((3 + k : ℕ) : ℕ∞ω) by
      exact congrArg Nat.cast (by omega)] at hcd
  have hint2 : ContDiffOn ℝ (3 + k : ℕ)
      (fun p : ℝ × ℝ ↦ ∫ τ in t₀..p.2, ∑ s ∈ Finset.Ico n (n + j), R (a s τ)) (U ×ˢ T) :=
    hint.comp contDiff_snd.contDiffOn (fun _ hp ↦ hp.2)
  exact hW_reg.add hint2

/-- **Case B SUSY hierarchy theorem**: under `C^{3+k}` regularity of `P₀` and the parameterized
prepotentials `W(·; a_{n+j}(·), ·)` (`j ≤ k`), `C^{2+k}` regularity of the shifts `R(a_s ·)`,
shape invariance at indices `n + j` (`j < k`), and time-derivative invariance
`∂_t W(x; a_{n+j+1}(t), t) = ∂_t W(x; a_{n+j}(t), t)`, `caseBHierarchySol W a R n t₀ P₀ k` solves
the `k`-th Case B partner CDR equation on `U ×ˢ T`. -/
theorem caseBHierarchySol_isCDRSolOn
    {W : ℝ → ℝ → ℝ → ℝ} {a : ℤ → ℝ → ℝ} {R : ℝ → ℝ} {n : ℤ} {t₀ : ℝ}
    {P₀ : ℝ → ℝ → ℝ} {k : ℕ} {U T : Set ℝ}
    (hU : IsOpen U) (hTo : IsOpen T) (hTc : OrdConnected T) (ht₀ : t₀ ∈ T)
    (hP₀ : ContDiffOn ℝ (3 + k : ℕ) (Function.uncurry P₀) (U ×ˢ T))
    (hW_reg : ∀ j ≤ k, ContDiffOn ℝ (3 + k : ℕ)
      (fun p : ℝ × ℝ ↦ W p.1 (a (n + j) p.2) p.2) (U ×ˢ T))
    (hR_reg : ∀ s ∈ Finset.Ico n (n + k), ContDiffOn ℝ (2 + k : ℕ) (fun τ ↦ R (a s τ)) T)
    (hSI : ∀ j < k, IsShapeInvariantOn W a R (n + j) U T)
    (hW_dt : ∀ j < k, ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n + (j + 1 : ℕ)) τ) τ) x t =
        PDE.timeDeriv (fun ξ τ ↦ W ξ (a (n + j) τ) τ) x t)
    (hsol₀ : IsCDRSolOn P₀ (prepotentialConvection (fun ξ τ ↦ W ξ (a n τ) τ))
      (fun ξ τ ↦ -2 * PDE.timeDeriv (fun z s ↦ W z (a n s) s) ξ τ) U T) :
    IsCDRSolOn (caseBHierarchySol W a R n t₀ P₀ k)
      (prepotentialConvection (caseBHierarchyPrepotential W a R n t₀ k))
      (fun ξ τ ↦ -2 * PDE.timeDeriv (caseBHierarchyPrepotential W a R n t₀ k) ξ τ)
      U T := by
  have hUT : IsOpen (U ×ˢ T) := hU.prod hTo
  have hinv : ∀ j : ℕ, j ≤ k →
      ContDiffOn ℝ (3 + (k - j) : ℕ)
        (Function.uncurry (caseBHierarchySol W a R n t₀ P₀ j)) (U ×ˢ T) ∧
      IsCDRSolOn (caseBHierarchySol W a R n t₀ P₀ j)
        (prepotentialConvection (caseBHierarchyPrepotential W a R n t₀ j))
        (fun ξ τ ↦ -2 * PDE.timeDeriv (caseBHierarchyPrepotential W a R n t₀ j) ξ τ)
        U T := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨?_, ?_⟩
      · simpa using hP₀
      · simpa [caseBHierarchyPrepotential_zero] using hsol₀
    | succ j ih =>
      intro hjk
      have hjk' : j ≤ k := Nat.le_of_succ_le hjk
      have hjlt : j < k := hjk
      rcases ih hjk' with ⟨hP_cd, hP_sol⟩
      let Wj := caseBHierarchyPrepotential W a R n t₀ j
      let Wj1 := caseBHierarchyPrepotential W a R n t₀ (j + 1)
      let Pj := caseBHierarchySol W a R n t₀ P₀ j
      have hWj_cd : ContDiffOn ℝ (3 + k : ℕ) (Function.uncurry Wj) (U ×ˢ T) :=
        caseBHierarchyPrepotential_contDiffOn hTo hTc ht₀ hjk' (hW_reg j hjk') hR_reg
      have hWj1_cd : ContDiffOn ℝ (3 + k : ℕ) (Function.uncurry Wj1) (U ×ˢ T) :=
        caseBHierarchyPrepotential_contDiffOn hTo hTc ht₀ hjk (hW_reg (j + 1) hjk) hR_reg
      have hWj_3 : ContDiffOn ℝ 3 (Function.uncurry Wj) (U ×ˢ T) :=
        hWj_cd.of_le (by exact_mod_cast (by omega : 3 ≤ 3 + k))
      have hPj_3 : ContDiffOn ℝ 3 (Function.uncurry Pj) (U ×ˢ T) :=
        hP_cd.of_le (by exact_mod_cast (by omega : 3 ≤ 3 + (k - j)))
      have hWj1_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ Wj1 ξ t) x := fun x hx t ht ↦ by
        have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
        exact (PDE.contDiffAt_spaceSlice (hWj1_cd.contDiffAt (hUT.mem_nhds hmem))).of_le
          (by exact_mod_cast (by omega : 2 ≤ 3 + k))
      have hWj1_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ Wj1 x τ) t := fun x hx t ht ↦ by
        have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
        exact ((PDE.contDiffAt_timeSlice (hWj1_cd.contDiffAt (hUT.mem_nhds hmem))).of_le
          (by exact_mod_cast (by omega : 1 ≤ 3 + k))).differentiableAt one_ne_zero
      have hW_t₀ : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W x (a (n + j) τ) τ) t :=
        fun x hx t ht ↦ by
          have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
          have hW_at : ContDiffAt ℝ (3 + k : ℕ)
              (Function.uncurry fun ξ τ ↦ W ξ (a (n + j) τ) τ) (x, t) :=
            (hW_reg j hjk').contDiffAt (hUT.mem_nhds hmem)
          exact ((PDE.contDiffAt_timeSlice hW_at).of_le
            (by exact_mod_cast (by omega : 1 ≤ 3 + k))).differentiableAt one_ne_zero
      have hW_t₁ : ∀ x ∈ U, ∀ t ∈ T,
          DifferentiableAt ℝ (fun τ ↦ W x (a (n + (j + 1 : ℕ)) τ) τ) t := fun x hx t ht ↦ by
        have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
        have hW_at : ContDiffAt ℝ (3 + k : ℕ)
            (Function.uncurry fun ξ τ ↦ W ξ (a (n + (j + 1 : ℕ)) τ) τ) (x, t) :=
          (hW_reg (j + 1) hjk).contDiffAt (hUT.mem_nhds hmem)
        exact ((PDE.contDiffAt_timeSlice hW_at).of_le
          (by exact_mod_cast (by omega : 1 ≤ 3 + k))).differentiableAt one_ne_zero
      have hsub : Finset.Ico n (n + ((j + 1 : ℕ) : ℤ)) ⊆ Finset.Ico n (n + (k : ℤ)) :=
        Finset.Ico_subset_Ico_right (by omega)
      have hR_cont : ∀ s ∈ Finset.Ico n (n + (j + 1 : ℕ)), ContinuousOn (fun τ ↦ R (a s τ)) T :=
        fun s hs ↦ (hR_reg s (hsub hs)).continuousOn
      have hric := caseBHierarchyPrepotential_isCaseBRiccatiPairOn hTo hTc ht₀ (hSI j hjlt)
        (hW_dt j hjlt) hW_t₀ hW_t₁ hR_cont
      refine ⟨?_, ?_⟩
      · have hord_W : ContDiffOn ℝ (3 + (k - (j + 1)) + 1 : ℕ) (Function.uncurry Wj) (U ×ˢ T) :=
          hWj_cd.of_le (by exact_mod_cast (by omega : 3 + (k - (j + 1)) + 1 ≤ 3 + k))
        have hord_W1 : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ) (Function.uncurry Wj1) (U ×ˢ T) :=
          hWj1_cd.of_le (by exact_mod_cast (by omega : 3 + (k - (j + 1)) ≤ 3 + k))
        have hord_P :
            ContDiffOn ℝ (3 + (k - (j + 1)) + 1 : ℕ) (Function.uncurry Pj) (U ×ˢ T) := by
          rwa [show 3 + (k - (j + 1)) + 1 = 3 + (k - j) by omega]
        have hprod : ContDiffOn ℝ (3 + (k - (j + 1)) + 1 : ℕ)
            (Function.uncurry (fun ξ τ ↦ Real.exp (Wj ξ τ) * Pj ξ τ)) (U ×ˢ T) :=
          hord_W.exp.mul hord_P
        have hdx1 : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ)
            (Function.uncurry (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (Wj ξ τ) * Pj ξ τ)))
            (U ×ˢ T) :=
          contDiffOn_spaceDeriv hU hTo hprod
        have hdx0 : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ)
            (Function.uncurry (PDE.spaceDeriv Wj)) (U ×ˢ T) :=
          contDiffOn_spaceDeriv hU hTo hord_W
        have hprod_m : ContDiffOn ℝ (3 + (k - (j + 1)) : ℕ)
            (Function.uncurry (fun ξ τ ↦ Real.exp (Wj ξ τ) * Pj ξ τ)) (U ×ˢ T) :=
          hprod.of_le (by exact_mod_cast (by omega : 3 + (k - (j + 1)) ≤ 3 + (k - (j + 1)) + 1))
        exact (hord_W1.neg.exp).mul (hdx1.add (hdx0.mul hprod_m))
      · exact caseBDarbouxPartner_isCDRSolOn hU hTo hWj_3 hPj_3 hWj1_x hWj1_t hP_sol hric
  exact (hinv k le_rfl).2

end CaseB

end Papers.arxiv_2209_01647
