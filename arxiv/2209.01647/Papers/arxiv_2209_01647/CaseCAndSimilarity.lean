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
public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Case C Fokker–Planck–CDR Correspondence and Similarity SUSY Pairs

Formalization of Sections 2.3 and 3 of Choon-Lin Ho, *Supersymmetry and
Convection–Diffusion–Reaction equations* (`arXiv:2209.01647v1`), covering:

- **Section 2.3 (Case C)**: the transformation `P_{F,0} = exp(S₀) P₀` between a Fokker–Planck
  equation with prepotential `ω₀` and a CDR equation with prepotential `W₀ = ω₀ + S₀` and
  reaction `caseCReaction W₀ S₀ = 2 W₀' S₀' - S₀'^2 - S₀'' - ∂_t S₀`, the imaginary-time
  Schrödinger correspondence for the FPE (`P_{F,0} = exp(-ω₀) Ψ₀`), and the Case C Darboux
  partner CDR constructions.
- **Section 3 (Similarity scaling)**: the similarity variable `z = x t^(-α)` and scaling ansatz
  `P(x, t) = t^μ y(z)`, exact equivalence between the general `(1+1)`D CDR PDE and the
  similarity ODE, reduction to a time-independent 1D Schrödinger equation when `σ = 1`, `τ = α z`,
  `ρ = -Φ y`, and construction of SUSY partner general CDR solutions via the time-independent
  Darboux transformation `ODE.darbouxTransform` and `ODE.darbouxPotential`.

## Main declarations

- `Papers.arxiv_2209_01647.caseCReaction`, `isFPESolAt_exp_mul_iff_isCDRSolAt_caseC`,
  `isFPESolAt_exp_neg_mul_iff`, `caseCDarbouxPartner`,
  `caseCDarbouxPartner_isCDRSolAt_of_fpe`, `caseCDarbouxPartner_isCDRSolOn_of_darboux`.
- `Papers.arxiv_2209_01647.similarityVar`, `similarityProfile`, `IsSimilarityODESolAt`,
  `isGeneralCDRSolAt_similarityProfile_iff`, `isSimilarityODESolAt_schrodinger_iff`,
  `isSimilarityODESolAt_iff_odeSchrodinger`, `similarityDarbouxPartner_schrodinger`,
  `similarityDarbouxPartner_isGeneralCDRSolAt`.

## Source correspondence

- `main.tex` (`arXiv:2209.01647v1`):
  - Section 2.3 (lines 296–334): `\label{FP}`, `\label{para2}`.
  - Section 3 (lines 364–423, Eqs. 43–51): `\label{z}`, and partner CDR Eqs. (50)–(51)
    (`similarityDarbouxPartner_isGeneralCDRSolAt`).

## Formalization Notes

- In `main.tex` lines 398 and 401, the source
  printed `-y'' + (Φ + μ + σ) y = 0` and `V - E ≡ Φ + μ + σ` with `σ` in place of `α` (whereas
  `σ(z) = 1`, and line 419 uses `α`). `isSimilarityODESolAt_schrodinger_iff` and
  `isSimilarityODESolAt_iff_odeSchrodinger` prove the mathematically valid statement with `α`.
- In line 410, `∂_x` stands for `∂_z` in the similarity variable `z`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2209_01647

private lemma contDiffAt_two_deriv {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ f ξ ∧ DifferentiableAt ℝ (deriv f) ξ := by
  have hf1 : ∀ᶠ ξ in 𝓝 x, ContDiffAt ℝ 2 f ξ := hf.eventually (by simp)
  refine hf1.mono fun ξ hξ ↦ ⟨hξ.differentiableAt (by norm_num), ?_⟩
  exact (hξ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero

/-! ### Section 2.3: Case C Fokker–Planck to CDR Correspondence -/

section CaseC

/-- Case C CDR reaction coefficient:
`r(x, t) = 2 ∂_x W(x, t) ∂_x S(x, t) - (∂_x S(x, t))^2 - ∂_x^2 S(x, t) - ∂_t S(x, t)`. -/
noncomputable def caseCReaction (W S : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  2 * PDE.spaceDeriv W x t * PDE.spaceDeriv S x t - (PDE.spaceDeriv S x t) ^ 2 -
    PDE.spaceSecondDeriv S x t - PDE.timeDeriv S x t

/-- Definitional formula for `caseCReaction`. -/
theorem caseCReaction_def (W S : ℝ → ℝ → ℝ) :
    caseCReaction W S = fun x t ↦
      2 * PDE.spaceDeriv W x t * PDE.spaceDeriv S x t - (PDE.spaceDeriv S x t) ^ 2 -
        PDE.spaceSecondDeriv S x t - PDE.timeDeriv S x t := by rfl

/-- Pointwise evaluation formula for `caseCReaction`. -/
@[simp, grind =]
theorem caseCReaction_apply (W S : ℝ → ℝ → ℝ) (x t : ℝ) :
    caseCReaction W S x t =
      2 * PDE.spaceDeriv W x t * PDE.spaceDeriv S x t - (PDE.spaceDeriv S x t) ^ 2 -
        PDE.spaceSecondDeriv S x t - PDE.timeDeriv S x t := by rfl

private lemma spaceDeriv_eq_add_of_eventuallyEq {W ω₀ S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW : (fun ξ ↦ W ξ t) =ᶠ[𝓝 x] fun ξ ↦ ω₀ ξ t + S ξ t)
    (hω : ContDiffAt ℝ 2 (fun ξ ↦ ω₀ ξ t) x)
    (hS : ContDiffAt ℝ 2 (fun ξ ↦ S ξ t) x) :
    (fun ξ ↦ PDE.spaceDeriv W ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ PDE.spaceDeriv ω₀ ξ t + PDE.spaceDeriv S ξ t := by
  have hω_ev := contDiffAt_two_deriv hω
  have hS_ev := contDiffAt_two_deriv hS
  refine (hW.eventuallyEq_nhds.and (hω_ev.and hS_ev)).mono
    fun ξ ⟨hWξ, ⟨hωξ, _⟩, ⟨hSξ, _⟩⟩ ↦ ?_
  dsimp only
  rw [PDE.spaceDeriv_apply, hWξ.deriv_eq, (hωξ.hasDerivAt.fun_add hSξ.hasDerivAt).deriv]
  simp [PDE.spaceDeriv_apply]

/-- **Case C FPE-to-CDR correspondence**: when `W₀ = ω₀ + S₀` near `(x, t)` in space,
`P_{F,0} = exp(S₀) P₀` solves the Fokker–Planck equation with convection `-2 ∂_x ω₀` at `(x, t)` if
and only if `P₀` solves the CDR equation with convection `-2 ∂_x W₀` and reaction
`caseCReaction W₀ S₀`. -/
theorem isFPESolAt_exp_mul_iff_isCDRSolAt_caseC
    {W₀ ω₀ S₀ P₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : (fun ξ ↦ W₀ ξ t) =ᶠ[𝓝 x] fun ξ ↦ ω₀ ξ t + S₀ ξ t)
    (hω₀_x : ContDiffAt ℝ 2 (fun ξ ↦ ω₀ ξ t) x)
    (hS₀_x : ContDiffAt ℝ 2 (fun ξ ↦ S₀ ξ t) x)
    (hP₀_x : ContDiffAt ℝ 2 (fun ξ ↦ P₀ ξ t) x)
    (hS₀_t : DifferentiableAt ℝ (fun τ ↦ S₀ x τ) t)
    (hP₀_t : DifferentiableAt ℝ (fun τ ↦ P₀ x τ) t) :
    IsFPESolAt (fun ξ τ ↦ Real.exp (S₀ ξ τ) * P₀ ξ τ) (prepotentialConvection ω₀) x t ↔
      IsCDRSolAt P₀ (prepotentialConvection W₀) (caseCReaction W₀ S₀) x t := by
  have hω₀_ev := contDiffAt_two_deriv hω₀_x
  have hS₀_ev := contDiffAt_two_deriv hS₀_x
  have hP₀_ev := contDiffAt_two_deriv hP₀_x
  have hω0 := hω₀_ev.self_of_nhds
  have hS0 := hS₀_ev.self_of_nhds
  have hP0 := hP₀_ev.self_of_nhds
  have hdω0 : HasDerivAt (fun ξ ↦ ω₀ ξ t) (PDE.spaceDeriv ω₀ x t) x :=
    PDE.hasDerivAt_spaceDeriv hω0.1
  have hdS0 : HasDerivAt (fun ξ ↦ S₀ ξ t) (PDE.spaceDeriv S₀ x t) x :=
    PDE.hasDerivAt_spaceDeriv hS0.1
  have hdP0 : HasDerivAt (fun ξ ↦ P₀ ξ t) (PDE.spaceDeriv P₀ x t) x :=
    PDE.hasDerivAt_spaceDeriv hP0.1
  have hdω1 : HasDerivAt (fun ξ ↦ PDE.spaceDeriv ω₀ ξ t) (PDE.spaceSecondDeriv ω₀ x t) x := by
    rw [PDE.spaceSecondDeriv_apply]
    simpa only [PDE.spaceDeriv_apply] using hω0.2.hasDerivAt
  have hdS1 : HasDerivAt (fun ξ ↦ PDE.spaceDeriv S₀ ξ t) (PDE.spaceSecondDeriv S₀ x t) x := by
    rw [PDE.spaceSecondDeriv_apply]
    simpa only [PDE.spaceDeriv_apply] using hS0.2.hasDerivAt
  have hdP1 : HasDerivAt (fun ξ ↦ PDE.spaceDeriv P₀ ξ t) (PDE.spaceSecondDeriv P₀ x t) x := by
    rw [PDE.spaceSecondDeriv_apply]
    simpa only [PDE.spaceDeriv_apply] using hP0.2.hasDerivAt
  have heS0 : HasDerivAt (fun ξ ↦ Real.exp (S₀ ξ t))
      (Real.exp (S₀ x t) * PDE.spaceDeriv S₀ x t) x := by
    simpa [mul_comm] using hdS0.exp
  have hdt_lhs : PDE.timeDeriv (fun ξ τ ↦ Real.exp (S₀ ξ τ) * P₀ ξ τ) x t =
      Real.exp (S₀ x t) * (PDE.timeDeriv S₀ x t * P₀ x t + PDE.timeDeriv P₀ x t) := by
    have heS_t : HasDerivAt (fun τ ↦ Real.exp (S₀ x τ))
        (Real.exp (S₀ x t) * PDE.timeDeriv S₀ x t) t := by
      simpa [PDE.timeDeriv_apply, mul_comm] using hS₀_t.hasDerivAt.exp
    have hP_t := PDE.hasDerivAt_timeDeriv hP₀_t
    rw [PDE.timeDeriv_apply, (heS_t.fun_mul hP_t).deriv]
    ring
  have hconv_lhs :
      PDE.spaceDeriv (fun ξ τ ↦ prepotentialConvection ω₀ ξ τ *
          (Real.exp (S₀ ξ τ) * P₀ ξ τ)) x t =
        Real.exp (S₀ x t) * (-2 * (PDE.spaceSecondDeriv ω₀ x t * P₀ x t +
          PDE.spaceDeriv ω₀ x t * PDE.spaceDeriv S₀ x t * P₀ x t +
          PDE.spaceDeriv ω₀ x t * PDE.spaceDeriv P₀ x t)) := by
    have hfn : (fun ξ ↦ prepotentialConvection ω₀ ξ t * (Real.exp (S₀ ξ t) * P₀ ξ t)) =
        fun ξ ↦ -2 * PDE.spaceDeriv ω₀ ξ t * Real.exp (S₀ ξ t) * P₀ ξ t :=
      funext fun ξ ↦ by simp [prepotentialConvection_apply, mul_assoc]
    rw [PDE.spaceDeriv_apply, hfn]
    have h1 := ((hdω1.const_mul (-2 : ℝ)).fun_mul heS0).fun_mul hdP0
    rw [h1.deriv]
    ring
  have hdx_ev : (fun ξ ↦ PDE.spaceDeriv (fun z τ ↦ Real.exp (S₀ z τ) * P₀ z τ) ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ Real.exp (S₀ ξ t) * (PDE.spaceDeriv S₀ ξ t * P₀ ξ t + PDE.spaceDeriv P₀ ξ t) := by
    refine (hS₀_ev.and hP₀_ev).mono fun ξ ⟨⟨hSξ, _⟩, ⟨hPξ, _⟩⟩ ↦ ?_
    have heξ : HasDerivAt (fun z ↦ Real.exp (S₀ z t))
        (Real.exp (S₀ ξ t) * PDE.spaceDeriv S₀ ξ t) ξ := by
      simpa [PDE.spaceDeriv_apply, mul_comm] using hSξ.hasDerivAt.exp
    have hPξ' := PDE.hasDerivAt_spaceDeriv hPξ
    dsimp only
    rw [PDE.spaceDeriv_apply, (heξ.fun_mul hPξ').deriv]
    ring
  have hsec_lhs : PDE.spaceSecondDeriv (fun ξ τ ↦ Real.exp (S₀ ξ τ) * P₀ ξ τ) x t =
      Real.exp (S₀ x t) * ((PDE.spaceDeriv S₀ x t) ^ 2 * P₀ x t +
        PDE.spaceSecondDeriv S₀ x t * P₀ x t +
        2 * PDE.spaceDeriv S₀ x t * PDE.spaceDeriv P₀ x t + PDE.spaceSecondDeriv P₀ x t) := by
    rw [PDE.spaceSecondDeriv_apply, hdx_ev.deriv_eq]
    have hinner : HasDerivAt (fun ξ ↦ PDE.spaceDeriv S₀ ξ t * P₀ ξ t + PDE.spaceDeriv P₀ ξ t)
        (PDE.spaceSecondDeriv S₀ x t * P₀ x t + PDE.spaceDeriv S₀ x t * PDE.spaceDeriv P₀ x t +
          PDE.spaceSecondDeriv P₀ x t) x :=
      (hdS1.fun_mul hdP0).fun_add hdP1
    rw [(heS0.fun_mul hinner).deriv]
    ring
  have hdW_ev := spaceDeriv_eq_add_of_eventuallyEq hW_x hω₀_x hS₀_x
  have hdW_pt : PDE.spaceDeriv W₀ x t = PDE.spaceDeriv ω₀ x t + PDE.spaceDeriv S₀ x t :=
    hdW_ev.self_of_nhds
  have hconv_rhs :
      PDE.spaceDeriv (fun ξ τ ↦ prepotentialConvection W₀ ξ τ * P₀ ξ τ) x t =
        -2 * ((PDE.spaceSecondDeriv ω₀ x t + PDE.spaceSecondDeriv S₀ x t) * P₀ x t +
          (PDE.spaceDeriv ω₀ x t + PDE.spaceDeriv S₀ x t) * PDE.spaceDeriv P₀ x t) := by
    have hev : (fun ξ ↦ prepotentialConvection W₀ ξ t * P₀ ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ -2 * (PDE.spaceDeriv ω₀ ξ t + PDE.spaceDeriv S₀ ξ t) * P₀ ξ t :=
      hdW_ev.mono fun ξ hξ ↦ by
        dsimp only at hξ ⊢
        rw [prepotentialConvection_apply, hξ]
    rw [PDE.spaceDeriv_apply, hev.deriv_eq]
    have hsum := (hdω1.fun_add hdS1).const_mul (-2 : ℝ)
    rw [(hsum.fun_mul hdP0).deriv]
    ring
  rw [isFPESolAt_iff, isCDRSolAt_iff, caseCReaction_apply, hdt_lhs, hconv_lhs, hsec_lhs,
    hconv_rhs, hdW_pt]
  have hexp : Real.exp (S₀ x t) ≠ 0 := Real.exp_ne_zero _
  constructor
  · intro h
    have hmul : Real.exp (S₀ x t) * PDE.timeDeriv P₀ x t =
        Real.exp (S₀ x t) *
          (-(-2 * ((PDE.spaceSecondDeriv ω₀ x t + PDE.spaceSecondDeriv S₀ x t) * P₀ x t +
              (PDE.spaceDeriv ω₀ x t + PDE.spaceDeriv S₀ x t) * PDE.spaceDeriv P₀ x t)) +
            PDE.spaceSecondDeriv P₀ x t +
            (2 * (PDE.spaceDeriv ω₀ x t + PDE.spaceDeriv S₀ x t) * PDE.spaceDeriv S₀ x t -
              PDE.spaceDeriv S₀ x t ^ 2 - PDE.spaceSecondDeriv S₀ x t -
              PDE.timeDeriv S₀ x t) * P₀ x t) := by
      linarith [h]
    exact mul_left_cancel₀ hexp hmul
  · intro h
    have hmul : Real.exp (S₀ x t) *
          (PDE.timeDeriv S₀ x t * P₀ x t + PDE.timeDeriv P₀ x t) =
        Real.exp (S₀ x t) *
          (-(-2 * (PDE.spaceSecondDeriv ω₀ x t * P₀ x t +
              PDE.spaceDeriv ω₀ x t * PDE.spaceDeriv S₀ x t * P₀ x t +
              PDE.spaceDeriv ω₀ x t * PDE.spaceDeriv P₀ x t)) +
            (PDE.spaceDeriv S₀ x t ^ 2 * P₀ x t + PDE.spaceSecondDeriv S₀ x t * P₀ x t +
              2 * PDE.spaceDeriv S₀ x t * PDE.spaceDeriv P₀ x t +
              PDE.spaceSecondDeriv P₀ x t)) := by
      have hr := congrArg (Real.exp (S₀ x t) * ·) h
      linarith [hr]
    linarith [hmul]

/-- **Case C FPE–Schrödinger correspondence**: `P_F = exp(-ω₀) Ψ₀` solves the Fokker–Planck
equation with convection `-2 ∂_x ω₀` if and only if `Ψ₀` solves the imaginary-time Schrödinger
equation with potential `cdrPotential ω₀ 0`. -/
theorem isFPESolAt_exp_neg_mul_iff {ω₀ Ψ₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hω₀_x : ContDiffAt ℝ 2 (fun ξ ↦ ω₀ ξ t) x)
    (hΨ₀_x : ContDiffAt ℝ 2 (fun ξ ↦ Ψ₀ ξ t) x)
    (hω₀_t : DifferentiableAt ℝ (fun τ ↦ ω₀ x τ) t)
    (hΨ₀_t : DifferentiableAt ℝ (fun τ ↦ Ψ₀ x τ) t) :
    IsFPESolAt (fun ξ τ ↦ Real.exp (-ω₀ ξ τ) * Ψ₀ ξ τ) (prepotentialConvection ω₀) x t ↔
      PDE.IsImaginaryTimeSchrodingerAt (cdrPotential ω₀ 0) Ψ₀ x t := by
  simpa [isFPESolAt_def] using
    isCDRSolAt_exp_neg_mul_iff (W := ω₀) (Ψ := Ψ₀) (r := 0) hω₀_x hΨ₀_x hω₀_t hΨ₀_t

/-- Case C Darboux partner CDR candidate:
`P₁(x, t) = exp(-W₁(x, t)) (∂_x - ∂_x ω₁(x, t))(exp(W₀) P₀)(x, t)`. -/
noncomputable def caseCDarbouxPartner (W₀ W₁ ω₁ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  Real.exp (-W₁ x t) *
    (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t -
      PDE.spaceDeriv ω₁ x t * (Real.exp (W₀ x t) * P₀ x t))

/-- Definitional formula for `caseCDarbouxPartner`. -/
theorem caseCDarbouxPartner_def (W₀ W₁ ω₁ P₀ : ℝ → ℝ → ℝ) :
    caseCDarbouxPartner W₀ W₁ ω₁ P₀ = fun x t ↦
      Real.exp (-W₁ x t) *
        (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t -
          PDE.spaceDeriv ω₁ x t * (Real.exp (W₀ x t) * P₀ x t)) := by rfl

/-- Pointwise evaluation formula for `caseCDarbouxPartner`. -/
@[simp, grind =]
theorem caseCDarbouxPartner_apply (W₀ W₁ ω₁ P₀ : ℝ → ℝ → ℝ) (x t : ℝ) :
    caseCDarbouxPartner W₀ W₁ ω₁ P₀ x t =
      Real.exp (-W₁ x t) *
        (PDE.spaceDeriv (fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ) x t -
          PDE.spaceDeriv ω₁ x t * (Real.exp (W₀ x t) * P₀ x t)) := by rfl

/-- When the logarithmic derivative `∂_x ψ₀ / ψ₀` equals `∂_x ω₁` at `(x, t)` (`ψ₀ x t ≠ 0`),
`darbouxPartnerCDR W₀ W₁ ψ₀ P₀ x t` coincides with `caseCDarbouxPartner W₀ W₁ ω₁ P₀ x t`. -/
theorem darbouxPartnerCDR_eq_caseCDarbouxPartner
    {W₀ W₁ ω₁ ψ₀ P₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hne : ψ₀ x t ≠ 0)
    (hlog : PDE.spaceDeriv ψ₀ x t / ψ₀ x t = PDE.spaceDeriv ω₁ x t) :
    darbouxPartnerCDR W₀ W₁ ψ₀ P₀ x t = caseCDarbouxPartner W₀ W₁ ω₁ P₀ x t := by
  rw [darbouxPartnerCDR_apply, caseCDarbouxPartner_apply,
    PDE.timeDepDarbouxTransform_eq_sub hne, hlog]

private lemma cdrPotential_caseCReaction_eq {W ω₀ S : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW_x : (fun ξ ↦ W ξ t) =ᶠ[𝓝 x] fun ξ ↦ ω₀ ξ t + S ξ t)
    (hW_t : (fun τ ↦ W x τ) =ᶠ[𝓝 t] fun τ ↦ ω₀ x τ + S x τ)
    (hω_x : ContDiffAt ℝ 2 (fun ξ ↦ ω₀ ξ t) x)
    (hS_x : ContDiffAt ℝ 2 (fun ξ ↦ S ξ t) x)
    (hω_t : DifferentiableAt ℝ (fun τ ↦ ω₀ x τ) t)
    (hS_t : DifferentiableAt ℝ (fun τ ↦ S x τ) t) :
    cdrPotential W (caseCReaction W S) x t = cdrPotential ω₀ 0 x t := by
  have hdW_ev := spaceDeriv_eq_add_of_eventuallyEq hW_x hω_x hS_x
  have hω0 := (contDiffAt_two_deriv hω_x).self_of_nhds
  have hS0 := (contDiffAt_two_deriv hS_x).self_of_nhds
  have hdW1 :
      PDE.spaceSecondDeriv W x t = PDE.spaceSecondDeriv ω₀ x t + PDE.spaceSecondDeriv S x t := by
    rw [PDE.spaceSecondDeriv_apply, hdW_ev.deriv_eq]
    have hωd : DifferentiableAt ℝ (fun ξ ↦ PDE.spaceDeriv ω₀ ξ t) x := by
      simpa only [PDE.spaceDeriv_apply] using hω0.2
    have hSd : DifferentiableAt ℝ (fun ξ ↦ PDE.spaceDeriv S ξ t) x := by
      simpa only [PDE.spaceDeriv_apply] using hS0.2
    rw [deriv_fun_add hωd hSd]
    simp [PDE.spaceSecondDeriv_apply]
  have hdW_t : PDE.timeDeriv W x t = PDE.timeDeriv ω₀ x t + PDE.timeDeriv S x t := by
    rw [PDE.timeDeriv_apply, hW_t.deriv_eq, (hω_t.hasDerivAt.fun_add hS_t.hasDerivAt).deriv]
    simp [PDE.timeDeriv_apply]
  have hdW_pt : PDE.spaceDeriv W x t = PDE.spaceDeriv ω₀ x t + PDE.spaceDeriv S x t :=
    hdW_ev.self_of_nhds
  rw [cdrPotential_apply, caseCReaction_apply, cdrPotential_apply,
    hdW_pt, hdW1, hdW_t]
  simp only [Pi.zero_apply]
  ring

/-- **Case C partner CDR theorem from a partner FPE solution**: if `P_{F,1} = exp(-ω₁) Ψ₁`
solves the Fokker–Planck equation with prepotential `ω₁`, where `Ψ₁ = (∂_x - ∂_x ω₁)(exp(W₀) P₀)`,
and `S₁ = W₁ - ω₁` locally near `(x, t)`, then `caseCDarbouxPartner W₀ W₁ ω₁ P₀` solves the
partner CDR equation with convection `-2 ∂_x W₁` and reaction `caseCReaction W₁ S₁`. -/
theorem caseCDarbouxPartner_isCDRSolAt_of_fpe
    {W₀ W₁ ω₁ S₁ P₀ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hW₀ : ContDiffAt ℝ 3 (Function.uncurry W₀) (x, t))
    (hP₀ : ContDiffAt ℝ 3 (Function.uncurry P₀) (x, t))
    (hω₁ : ContDiffAt ℝ 3 (Function.uncurry ω₁) (x, t))
    (hW₁_x : ContDiffAt ℝ 2 (fun ξ ↦ W₁ ξ t) x)
    (hW₁_t : DifferentiableAt ℝ (fun τ ↦ W₁ x τ) t)
    (hS₁_x : (fun ξ ↦ S₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ W₁ ξ t - ω₁ ξ t)
    (hS₁_t : (fun τ ↦ S₁ x τ) =ᶠ[𝓝 t] fun τ ↦ W₁ x τ - ω₁ x τ)
    (hfpe : IsFPESolAt
      (fun ξ τ ↦ Real.exp (-ω₁ ξ τ) *
        (PDE.spaceDeriv (fun ξ' τ' ↦ Real.exp (W₀ ξ' τ') * P₀ ξ' τ') ξ τ -
          PDE.spaceDeriv ω₁ ξ τ * (Real.exp (W₀ ξ τ) * P₀ ξ τ)))
      (prepotentialConvection ω₁) x t) :
    IsCDRSolAt (caseCDarbouxPartner W₀ W₁ ω₁ P₀)
      (prepotentialConvection W₁) (caseCReaction W₁ S₁) x t := by
  let Ψ₀ : ℝ → ℝ → ℝ := fun ξ τ ↦ Real.exp (W₀ ξ τ) * P₀ ξ τ
  let Ψ₁ : ℝ → ℝ → ℝ := fun ξ τ ↦ PDE.spaceDeriv Ψ₀ ξ τ - PDE.spaceDeriv ω₁ ξ τ * Ψ₀ ξ τ
  have hΨ₀_cd : ContDiffAt ℝ 3 (Function.uncurry Ψ₀) (x, t) :=
    (ContDiffAt.exp hW₀).mul hP₀
  have hΨ₁_cd : ContDiffAt ℝ 2 (Function.uncurry Ψ₁) (x, t) := by
    have hΨ₀_dx := PDE.contDiffAt_spaceDeriv hΨ₀_cd (m := 2) (by norm_num)
    have hω₁_dx := PDE.contDiffAt_spaceDeriv hω₁ (m := 2) (by norm_num)
    exact hΨ₀_dx.sub (hω₁_dx.mul (hΨ₀_cd.of_le (by norm_num)))
  have hΨ₁_x : ContDiffAt ℝ 2 (fun ξ ↦ Ψ₁ ξ t) x := PDE.contDiffAt_spaceSlice hΨ₁_cd
  have hΨ₁_t : DifferentiableAt ℝ (fun τ ↦ Ψ₁ x τ) t :=
    (PDE.contDiffAt_timeSlice hΨ₁_cd).differentiableAt (by norm_num)
  have hP₁_x : ContDiffAt ℝ 2 (fun ξ ↦ caseCDarbouxPartner W₀ W₁ ω₁ P₀ ξ t) x :=
    (hW₁_x.neg.exp).mul hΨ₁_x
  have hP₁_t : DifferentiableAt ℝ (fun τ ↦ caseCDarbouxPartner W₀ W₁ ω₁ P₀ x τ) t :=
    (hW₁_t.neg.exp).mul hΨ₁_t
  have hω₁_x : ContDiffAt ℝ 2 (fun ξ ↦ ω₁ ξ t) x :=
    (PDE.contDiffAt_spaceSlice hω₁).of_le (by norm_num)
  have hω₁_t : DifferentiableAt ℝ (fun τ ↦ ω₁ x τ) t :=
    (PDE.contDiffAt_timeSlice hω₁).differentiableAt (by norm_num)
  have hS₁_cdx : ContDiffAt ℝ 2 (fun ξ ↦ S₁ ξ t) x :=
    (hW₁_x.sub hω₁_x).congr_of_eventuallyEq hS₁_x
  have hS₁_dt : DifferentiableAt ℝ (fun τ ↦ S₁ x τ) t :=
    (hW₁_t.sub hω₁_t).congr_of_eventuallyEq hS₁_t
  have hW₁_eq_x : (fun ξ ↦ W₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ ω₁ ξ t + S₁ ξ t :=
    hS₁_x.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; linarith
  have heq_x : (fun ξ ↦ Real.exp (S₁ ξ t) * caseCDarbouxPartner W₀ W₁ ω₁ P₀ ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ Real.exp (-ω₁ ξ t) * Ψ₁ ξ t :=
    hS₁_x.mono fun ξ hξ ↦ by
      dsimp only at hξ ⊢
      rw [caseCDarbouxPartner_apply, ← mul_assoc, ← Real.exp_add, hξ]
      have harg : W₁ ξ t - ω₁ ξ t + -W₁ ξ t = -ω₁ ξ t := by ring
      rw [harg]
  have heq_t : (fun τ ↦ Real.exp (S₁ x τ) * caseCDarbouxPartner W₀ W₁ ω₁ P₀ x τ) =ᶠ[𝓝 t]
      fun τ ↦ Real.exp (-ω₁ x τ) * Ψ₁ x τ :=
    hS₁_t.mono fun τ hτ ↦ by
      dsimp only at hτ ⊢
      rw [caseCDarbouxPartner_apply, ← mul_assoc, ← Real.exp_add, hτ]
      have harg : W₁ x τ - ω₁ x τ + -W₁ x τ = -ω₁ x τ := by ring
      rw [harg]
  have hfpe' : IsFPESolAt (fun ξ τ ↦ Real.exp (S₁ ξ τ) * caseCDarbouxPartner W₀ W₁ ω₁ P₀ ξ τ)
      (prepotentialConvection ω₁) x t := by
    rw [isFPESolAt_iff] at hfpe ⊢
    have heq_conv :
        (fun ξ ↦ prepotentialConvection ω₁ ξ t *
            (Real.exp (S₁ ξ t) * caseCDarbouxPartner W₀ W₁ ω₁ P₀ ξ t)) =ᶠ[𝓝 x]
          fun ξ ↦ prepotentialConvection ω₁ ξ t * (Real.exp (-ω₁ ξ t) * Ψ₁ ξ t) :=
      heq_x.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ]
    rw [PDE.timeDeriv_congr_time (g := fun ξ τ ↦ Real.exp (-ω₁ ξ τ) * Ψ₁ ξ τ) heq_t,
      PDE.spaceDeriv_congr_space
        (g := fun ξ τ ↦ prepotentialConvection ω₁ ξ τ * (Real.exp (-ω₁ ξ τ) * Ψ₁ ξ τ)) heq_conv,
      PDE.spaceSecondDeriv_congr_space (g := fun ξ τ ↦ Real.exp (-ω₁ ξ τ) * Ψ₁ ξ τ) heq_x]
    exact hfpe
  exact (isFPESolAt_exp_mul_iff_isCDRSolAt_caseC hW₁_eq_x hω₁_x hS₁_cdx hP₁_x hS₁_dt hP₁_t).mp
    hfpe'

/-- **General Case C Darboux partner theorem** (via `darbouxPartnerCDR_isCDRSolOn`): if `ψ₀`
solves the FPE imaginary-time Schrödinger equation with potential `cdrPotential ω₀ 0` on open
`U ×ˢ T`, `PDE.timeDepDarbouxPotential (cdrPotential ω₀ 0) ψ₀ = cdrPotential ω₁ 0` on `U ×ˢ T`,
`W₀ = ω₀ + S₀`, and `S₁ = W₁ - ω₁`, then `darbouxPartnerCDR W₀ W₁ ψ₀ P₀` solves the Case C
partner CDR equation with convection `-2 ∂_x W₁` and reaction `caseCReaction W₁ S₁`
on `U ×ˢ T`. -/
theorem darbouxPartnerCDR_isCDRSolOn_caseC
    {W₀ ω₀ S₀ W₁ ω₁ S₁ ψ₀ P₀ : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hW₀ : ContDiffOn ℝ 3 (Function.uncurry W₀) (U ×ˢ T))
    (hP₀ : ContDiffOn ℝ 3 (Function.uncurry P₀) (U ×ˢ T))
    (hψ₀ : ContDiffOn ℝ 3 (Function.uncurry ψ₀) (U ×ˢ T))
    (hω₀_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ ω₀ ξ t) x)
    (hω₀_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ ω₀ x τ) t)
    (hW₀_eq : ∀ x ∈ U, ∀ t ∈ T, W₀ x t = ω₀ x t + S₀ x t)
    (hW₁_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ W₁ ξ t) x)
    (hW₁_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W₁ x τ) t)
    (hω₁_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ ω₁ ξ t) x)
    (hω₁_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ ω₁ x τ) t)
    (hS₁_eq : ∀ x ∈ U, ∀ t ∈ T, S₁ x t = W₁ x t - ω₁ x t)
    (hne : ∀ x ∈ U, ∀ t ∈ T, ψ₀ x t ≠ 0)
    (hsol_P₀ : IsCDRSolOn P₀ (prepotentialConvection W₀) (caseCReaction W₀ S₀) U T)
    (hsol_ψ₀ : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential ω₀ 0) ψ₀ U T)
    (hpot : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDepDarbouxPotential (cdrPotential ω₀ 0) ψ₀ x t = cdrPotential ω₁ 0 x t) :
    IsCDRSolOn (darbouxPartnerCDR W₀ W₁ ψ₀ P₀)
      (prepotentialConvection W₁) (caseCReaction W₁ S₁) U T := by
  have hUT : IsOpen (U ×ˢ T) := hU.prod hT
  have hcdr₀ : ∀ x ∈ U, ∀ t ∈ T,
      cdrPotential W₀ (caseCReaction W₀ S₀) x t = cdrPotential ω₀ 0 x t := by
    intro x hx t ht
    have hmem : (x, t) ∈ U ×ˢ T := ⟨hx, ht⟩
    have hW₀_at := hW₀.contDiffAt (hUT.mem_nhds hmem)
    have hW₀_x : ContDiffAt ℝ 2 (fun ξ ↦ W₀ ξ t) x :=
      (PDE.contDiffAt_spaceSlice hW₀_at).of_le (by norm_num)
    have hW₀_t : DifferentiableAt ℝ (fun τ ↦ W₀ x τ) t :=
      (PDE.contDiffAt_timeSlice hW₀_at).differentiableAt (by norm_num)
    have hW₀_nhds_x : (fun ξ ↦ W₀ ξ t) =ᶠ[𝓝 x] fun ξ ↦ ω₀ ξ t + S₀ ξ t :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦ hW₀_eq ξ hξ t ht
    have hW₀_nhds_t : (fun τ ↦ W₀ x τ) =ᶠ[𝓝 t] fun τ ↦ ω₀ x τ + S₀ x τ :=
      Filter.eventually_of_mem (hT.mem_nhds ht) fun τ hτ ↦ hW₀_eq x hx τ hτ
    have hS₀_nhds_x : (fun ξ ↦ S₀ ξ t) =ᶠ[𝓝 x] fun ξ ↦ W₀ ξ t - ω₀ ξ t :=
      hW₀_nhds_x.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; linarith
    have hS₀_nhds_t : (fun τ ↦ S₀ x τ) =ᶠ[𝓝 t] fun τ ↦ W₀ x τ - ω₀ x τ :=
      hW₀_nhds_t.mono fun τ hτ ↦ by dsimp only at hτ ⊢; linarith
    have hS₀_x : ContDiffAt ℝ 2 (fun ξ ↦ S₀ ξ t) x :=
      (hW₀_x.sub (hω₀_x x hx t ht)).congr_of_eventuallyEq hS₀_nhds_x
    have hS₀_t : DifferentiableAt ℝ (fun τ ↦ S₀ x τ) t :=
      (hW₀_t.sub (hω₀_t x hx t ht)).congr_of_eventuallyEq hS₀_nhds_t
    exact cdrPotential_caseCReaction_eq hW₀_nhds_x hW₀_nhds_t (hω₀_x x hx t ht) hS₀_x
      (hω₀_t x hx t ht) hS₀_t
  have hcdr₁ : ∀ x ∈ U, ∀ t ∈ T,
      cdrPotential W₁ (caseCReaction W₁ S₁) x t = cdrPotential ω₁ 0 x t := by
    intro x hx t ht
    have hS₁_nhds_x : (fun ξ ↦ S₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ W₁ ξ t - ω₁ ξ t :=
      Filter.eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦ hS₁_eq ξ hξ t ht
    have hS₁_nhds_t : (fun τ ↦ S₁ x τ) =ᶠ[𝓝 t] fun τ ↦ W₁ x τ - ω₁ x τ :=
      Filter.eventually_of_mem (hT.mem_nhds ht) fun τ hτ ↦ hS₁_eq x hx τ hτ
    have hW₁_nhds_x : (fun ξ ↦ W₁ ξ t) =ᶠ[𝓝 x] fun ξ ↦ ω₁ ξ t + S₁ ξ t :=
      hS₁_nhds_x.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; linarith
    have hW₁_nhds_t : (fun τ ↦ W₁ x τ) =ᶠ[𝓝 t] fun τ ↦ ω₁ x τ + S₁ x τ :=
      hS₁_nhds_t.mono fun τ hτ ↦ by dsimp only at hτ ⊢; linarith
    have hS₁_x : ContDiffAt ℝ 2 (fun ξ ↦ S₁ ξ t) x :=
      ((hW₁_x x hx t ht).sub (hω₁_x x hx t ht)).congr_of_eventuallyEq hS₁_nhds_x
    have hS₁_t : DifferentiableAt ℝ (fun τ ↦ S₁ x τ) t :=
      ((hW₁_t x hx t ht).sub (hω₁_t x hx t ht)).congr_of_eventuallyEq hS₁_nhds_t
    exact cdrPotential_caseCReaction_eq hW₁_nhds_x hW₁_nhds_t (hω₁_x x hx t ht) hS₁_x
      (hω₁_t x hx t ht) hS₁_t
  have hsol_ψ₀' : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential W₀ (caseCReaction W₀ S₀))
      ψ₀ U T := by
    rw [PDE.isImaginaryTimeSchrodingerOn_iff]
    intro x hx t ht
    have h0 := (PDE.isImaginaryTimeSchrodingerOn_iff.mp hsol_ψ₀) x hx t ht
    rw [PDE.isImaginaryTimeSchrodingerAt_iff] at h0 ⊢
    rw [hcdr₀ x hx t ht]
    exact h0
  have hpot' : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDepDarbouxPotential (cdrPotential W₀ (caseCReaction W₀ S₀)) ψ₀ x t =
        cdrPotential W₁ (caseCReaction W₁ S₁) x t := by
    intro x hx t ht
    rw [PDE.timeDepDarbouxPotential_apply, hcdr₀ x hx t ht, hcdr₁ x hx t ht]
    simpa [PDE.timeDepDarbouxPotential_apply] using hpot x hx t ht
  exact darbouxPartnerCDR_isCDRSolOn hU hT hW₀ hP₀ hψ₀ hW₁_x hW₁_t hne hsol_P₀ hsol_ψ₀' hpot'

/-- **Case C Darboux partner CDR theorem** (via `darbouxPartnerCDR_isCDRSolOn`): under the
hypotheses of `darbouxPartnerCDR_isCDRSolOn_caseC`, whenever the logarithmic derivative
`∂_x ψ₀ / ψ₀` equals `∂_x ω₁` on `U ×ˢ T`, `caseCDarbouxPartner W₀ W₁ ω₁ P₀` solves the Case C
partner CDR equation on `U ×ˢ T`. -/
theorem caseCDarbouxPartner_isCDRSolOn_of_darboux
    {W₀ ω₀ S₀ W₁ ω₁ S₁ ψ₀ P₀ : ℝ → ℝ → ℝ} {U T : Set ℝ}
    (hU : IsOpen U) (hT : IsOpen T)
    (hW₀ : ContDiffOn ℝ 3 (Function.uncurry W₀) (U ×ˢ T))
    (hP₀ : ContDiffOn ℝ 3 (Function.uncurry P₀) (U ×ˢ T))
    (hψ₀ : ContDiffOn ℝ 3 (Function.uncurry ψ₀) (U ×ˢ T))
    (hω₀_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ ω₀ ξ t) x)
    (hω₀_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ ω₀ x τ) t)
    (hW₀_eq : ∀ x ∈ U, ∀ t ∈ T, W₀ x t = ω₀ x t + S₀ x t)
    (hW₁_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ W₁ ξ t) x)
    (hW₁_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ W₁ x τ) t)
    (hω₁_x : ∀ x ∈ U, ∀ t ∈ T, ContDiffAt ℝ 2 (fun ξ ↦ ω₁ ξ t) x)
    (hω₁_t : ∀ x ∈ U, ∀ t ∈ T, DifferentiableAt ℝ (fun τ ↦ ω₁ x τ) t)
    (hS₁_eq : ∀ x ∈ U, ∀ t ∈ T, S₁ x t = W₁ x t - ω₁ x t)
    (hne : ∀ x ∈ U, ∀ t ∈ T, ψ₀ x t ≠ 0)
    (hsol_P₀ : IsCDRSolOn P₀ (prepotentialConvection W₀) (caseCReaction W₀ S₀) U T)
    (hsol_ψ₀ : PDE.IsImaginaryTimeSchrodingerOn (cdrPotential ω₀ 0) ψ₀ U T)
    (hpot : ∀ x ∈ U, ∀ t ∈ T,
      PDE.timeDepDarbouxPotential (cdrPotential ω₀ 0) ψ₀ x t = cdrPotential ω₁ 0 x t)
    (hlog : ∀ x ∈ U, ∀ t ∈ T, PDE.spaceDeriv ψ₀ x t / ψ₀ x t = PDE.spaceDeriv ω₁ x t) :
    IsCDRSolOn (caseCDarbouxPartner W₀ W₁ ω₁ P₀)
      (prepotentialConvection W₁) (caseCReaction W₁ S₁) U T := by
  have hdarb := darbouxPartnerCDR_isCDRSolOn_caseC hU hT hW₀ hP₀ hψ₀ hω₀_x hω₀_t hW₀_eq
    hW₁_x hW₁_t hω₁_x hω₁_t hS₁_eq hne hsol_P₀ hsol_ψ₀ hpot
  rw [isCDRSolOn_iff]
  intro x hx t ht
  have heq_x : (fun ξ ↦ darbouxPartnerCDR W₀ W₁ ψ₀ P₀ ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ caseCDarbouxPartner W₀ W₁ ω₁ P₀ ξ t :=
    Filter.eventually_of_mem (hU.mem_nhds hx) fun ξ hξ ↦
      darbouxPartnerCDR_eq_caseCDarbouxPartner (hne ξ hξ t ht) (hlog ξ hξ t ht)
  have heq_t : (fun τ ↦ darbouxPartnerCDR W₀ W₁ ψ₀ P₀ x τ) =ᶠ[𝓝 t]
      fun τ ↦ caseCDarbouxPartner W₀ W₁ ω₁ P₀ x τ :=
    Filter.eventually_of_mem (hT.mem_nhds ht) fun τ hτ ↦
      darbouxPartnerCDR_eq_caseCDarbouxPartner (hne x hx τ hτ) (hlog x hx τ hτ)
  have heq_conv : (fun ξ ↦ prepotentialConvection W₁ ξ t *
      darbouxPartnerCDR W₀ W₁ ψ₀ P₀ ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ prepotentialConvection W₁ ξ t * caseCDarbouxPartner W₀ W₁ ω₁ P₀ ξ t :=
    heq_x.mono fun ξ hξ ↦ by dsimp only at hξ ⊢; rw [hξ]
  have hd := (isCDRSolOn_iff.mp hdarb) x hx t ht
  rw [isCDRSolAt_iff] at hd ⊢
  rw [← PDE.timeDeriv_congr_time (f := darbouxPartnerCDR W₀ W₁ ψ₀ P₀) heq_t,
    ← PDE.spaceDeriv_congr_space
      (f := fun ξ τ ↦ prepotentialConvection W₁ ξ τ * darbouxPartnerCDR W₀ W₁ ψ₀ P₀ ξ τ)
      heq_conv,
    ← PDE.spaceSecondDeriv_congr_space (f := darbouxPartnerCDR W₀ W₁ ψ₀ P₀) heq_x,
    ← darbouxPartnerCDR_eq_caseCDarbouxPartner (hne x hx t ht) (hlog x hx t ht)]
  exact hd

end CaseC

/-! ### Section 3: SUSY Pairs by Similarity Form -/

section Similarity

/-- Similarity variable `z(x, t) = x * t ^ (-α)` (`= x / t ^ α` for `t ≥ 0`). -/
noncomputable def similarityVar (α x t : ℝ) : ℝ :=
  x * t ^ (-α)

/-- Definitional formula for `similarityVar`. -/
theorem similarityVar_def (α : ℝ) :
    similarityVar α = fun x t ↦ x * t ^ (-α) := by rfl

/-- Pointwise evaluation formula for `similarityVar`. -/
@[simp, grind =]
theorem similarityVar_apply (α x t : ℝ) :
    similarityVar α x t = x * t ^ (-α) := by rfl

/-- Equivalence `similarityVar α x t = x / t ^ α` for `0 ≤ t`. -/
theorem similarityVar_eq_div (α x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    similarityVar α x t = x / t ^ α := by
  rw [similarityVar_apply, Real.rpow_neg ht, div_eq_mul_inv]

/-- Scale-transformation invariance of `similarityVar`: for `0 < ε`, `0 ≤ t`, and `b ≠ 0`,
setting `x' = ε ^ a * x` and `t' = ε ^ b * t` preserves `similarityVar (a / b) x' t'`. -/
theorem similarityVar_scale {ε a b x t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) (hb : b ≠ 0) :
    similarityVar (a / b) (ε ^ a * x) (ε ^ b * t) = similarityVar (a / b) x t := by
  have hεb : 0 ≤ ε ^ b := (Real.rpow_pos_of_pos hε b).le
  rw [similarityVar_apply, similarityVar_apply, Real.mul_rpow hεb ht,
    ← Real.rpow_mul hε.le, show b * -(a / b) = -a by field_simp [hb]]
  calc
    ε ^ a * x * (ε ^ (-a) * t ^ (-(a / b))) =
        (ε ^ a * ε ^ (-a)) * (x * t ^ (-(a / b))) := by ring
    _ = x * t ^ (-(a / b)) := by
        rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Similarity scaling profile `f(x, t) = t ^ μ * g(similarityVar α x t)`. -/
noncomputable def similarityProfile (α μ : ℝ) (f : ℝ → ℝ) (x t : ℝ) : ℝ :=
  t ^ μ * f (similarityVar α x t)

/-- Definitional formula for `similarityProfile`. -/
theorem similarityProfile_def (α μ : ℝ) (f : ℝ → ℝ) :
    similarityProfile α μ f = fun x t ↦ t ^ μ * f (similarityVar α x t) := by rfl

/-- Pointwise evaluation formula for `similarityProfile`. -/
@[simp, grind =]
theorem similarityProfile_apply (α μ : ℝ) (f : ℝ → ℝ) (x t : ℝ) :
    similarityProfile α μ f x t = t ^ μ * f (similarityVar α x t) := by rfl

/-- Similarity-reduced ordinary differential equation predicate:
`σ(z) y''(z) + (σ'(z) + α z - τ(z)) y'(z) - (τ'(z) + μ) y(z) + ρFun(z) = 0`. -/
noncomputable def IsSimilarityODESolAt (α μ : ℝ) (y τ σ ρFun : ℝ → ℝ) (z : ℝ) : Prop :=
  σ z * iteratedDeriv 2 y z + (deriv σ z + α * z - τ z) * deriv y z -
    (deriv τ z + μ) * y z + ρFun z = 0

/-- Definitional formula for `IsSimilarityODESolAt`. -/
theorem isSimilarityODESolAt_def (α μ : ℝ) (y τ σ ρFun : ℝ → ℝ) (z : ℝ) :
    IsSimilarityODESolAt α μ y τ σ ρFun z =
      (σ z * iteratedDeriv 2 y z + (deriv σ z + α * z - τ z) * deriv y z -
        (deriv τ z + μ) * y z + ρFun z = 0) := by rfl

/-- Simplification lemma for `IsSimilarityODESolAt`. -/
@[simp, grind =]
theorem isSimilarityODESolAt_iff {α μ : ℝ} {y τ σ ρFun : ℝ → ℝ} {z : ℝ} :
    IsSimilarityODESolAt α μ y τ σ ρFun z ↔
      σ z * iteratedDeriv 2 y z + (deriv σ z + α * z - τ z) * deriv y z -
        (deriv τ z + μ) * y z + ρFun z = 0 := by
  exact Iff.rfl

private lemma hasDerivAt_similarityVar_space (α x t : ℝ) :
    HasDerivAt (fun ξ ↦ similarityVar α ξ t) (t ^ (-α)) x := by
  simpa [similarityVar_apply] using (hasDerivAt_id x).mul_const (t ^ (-α))

private lemma hasDerivAt_similarityVar_time {α x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ similarityVar α x τ)
      (-α * similarityVar α x t * t⁻¹) t := by
  have hr : HasDerivAt (fun τ : ℝ ↦ τ ^ (-α)) ((-α) * t ^ (-α - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  refine (hr.const_mul x).congr_deriv ?_
  rw [similarityVar_apply, show (-α - 1 : ℝ) = -α + (-1 : ℝ) by ring, Real.rpow_add ht,
    Real.rpow_neg_one]
  ring

private lemma spaceDeriv_similarityProfile_eventually {α μ x t : ℝ} {y : ℝ → ℝ}
    (hy : ContDiffAt ℝ 2 y (similarityVar α x t)) :
    (fun ξ ↦ PDE.spaceDeriv (similarityProfile α μ y) ξ t) =ᶠ[𝓝 x]
      fun ξ ↦ t ^ μ * (deriv y (similarityVar α ξ t) * t ^ (-α)) := by
  have hz_cont : ContinuousAt (fun ξ ↦ similarityVar α ξ t) x :=
    (hasDerivAt_similarityVar_space α x t).continuousAt
  have hev_y : ∀ᶠ ξ in 𝓝 x, DifferentiableAt ℝ y (similarityVar α ξ t) :=
    hz_cont.eventually ((contDiffAt_two_deriv hy).mono fun _ h ↦ h.1)
  refine hev_y.mono fun ξ hξ ↦ ?_
  have hcomp : HasDerivAt (fun ζ ↦ y (similarityVar α ζ t))
      (deriv y (similarityVar α ξ t) * t ^ (-α)) ξ :=
    hξ.hasDerivAt.comp ξ (hasDerivAt_similarityVar_space α ξ t)
  dsimp only
  rw [PDE.spaceDeriv_apply]
  exact (hcomp.const_mul (t ^ μ)).deriv

/-- **Similarity reduction theorem**: for `0 < t`, the general CDR PDE for the similarity
profiles `P(x, t) = t^μ y(z)`, `C(x, t) = t^(α - 1) τ(z)`, `D(x, t) = t^(2α - 1) σ(z)`, and
`R(P, x, t) = t^(μ - 1) ρFun(z)` with `z = x t^(-α)` is equivalent to
`IsSimilarityODESolAt α μ y τ σ ρFun z`. -/
theorem isGeneralCDRSolAt_similarityProfile_iff
    {α μ x t : ℝ} {y τ σ ρFun : ℝ → ℝ}
    (ht : 0 < t)
    (hy : ContDiffAt ℝ 2 y (similarityVar α x t))
    (hτ : DifferentiableAt ℝ τ (similarityVar α x t))
    (hσ : DifferentiableAt ℝ σ (similarityVar α x t)) :
    IsGeneralCDRSolAt
        (similarityProfile α μ y)
        (similarityProfile α (α - 1) τ)
        (similarityProfile α (2 * α - 1) σ)
        (fun _ ξ ϑ ↦ ϑ ^ (μ - 1) * ρFun (similarityVar α ξ ϑ)) x t ↔
      IsSimilarityODESolAt α μ y τ σ ρFun (similarityVar α x t) := by
  let z := similarityVar α x t
  have hy_ev := (contDiffAt_two_deriv hy).self_of_nhds
  have hy_diff : DifferentiableAt ℝ y z := hy_ev.1
  have hdy_diff : DifferentiableAt ℝ (deriv y) z := hy_ev.2
  have h_time : PDE.timeDeriv (similarityProfile α μ y) x t =
      t ^ (μ - 1) * (μ * y z - α * z * deriv y z) := by
    have hpow : HasDerivAt (fun ϑ : ℝ ↦ ϑ ^ μ) (μ * t ^ (μ - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    have hcomp : HasDerivAt (fun ϑ ↦ y (similarityVar α x ϑ))
        (deriv y z * (-α * z * t⁻¹)) t :=
      hy_diff.hasDerivAt.comp t (hasDerivAt_similarityVar_time ht)
    have hfn : (fun ϑ ↦ similarityProfile α μ y x ϑ) =
        fun ϑ ↦ ϑ ^ μ * y (similarityVar α x ϑ) := rfl
    rw [PDE.timeDeriv_apply, hfn, (hpow.fun_mul hcomp).deriv]
    have ht_inv : t ^ μ * t⁻¹ = t ^ (μ - 1) := by
      rw [show (μ - 1 : ℝ) = μ + (-1 : ℝ) by ring, Real.rpow_add ht, Real.rpow_neg_one]
    calc
      μ * t ^ (μ - 1) * y z + t ^ μ * (deriv y z * (-α * z * t⁻¹))
          = μ * t ^ (μ - 1) * y z - (t ^ μ * t⁻¹) * (α * z * deriv y z) := by ring
      _ = t ^ (μ - 1) * (μ * y z - α * z * deriv y z) := by rw [ht_inv]; ring
  have h_conv : PDE.spaceDeriv
      (fun ξ ϑ ↦ similarityProfile α (α - 1) τ ξ ϑ * similarityProfile α μ y ξ ϑ) x t =
      t ^ (μ - 1) * (deriv τ z * y z + τ z * deriv y z) := by
    have hτ_comp : HasDerivAt (fun ξ ↦ τ (similarityVar α ξ t))
        (deriv τ z * t ^ (-α)) x :=
      hτ.hasDerivAt.comp x (hasDerivAt_similarityVar_space α x t)
    have hy_comp : HasDerivAt (fun ξ ↦ y (similarityVar α ξ t))
        (deriv y z * t ^ (-α)) x :=
      hy_diff.hasDerivAt.comp x (hasDerivAt_similarityVar_space α x t)
    have hfn : (fun ξ ↦ similarityProfile α (α - 1) τ ξ t * similarityProfile α μ y ξ t) =
        fun ξ ↦ (t ^ (α - 1) * t ^ μ) * (τ (similarityVar α ξ t) * y (similarityVar α ξ t)) :=
      funext fun ξ ↦ by simp only [similarityProfile_apply]; ring
    rw [PDE.spaceDeriv_apply, hfn, ((hτ_comp.fun_mul hy_comp).const_mul _).deriv]
    have hexp : (t ^ (α - 1) * t ^ μ) * t ^ (-α) = t ^ (μ - 1) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1
      ring
    calc
      (t ^ (α - 1) * t ^ μ) * (deriv τ z * t ^ (-α) * y z + τ z * (deriv y z * t ^ (-α)))
          = ((t ^ (α - 1) * t ^ μ) * t ^ (-α)) * (deriv τ z * y z + τ z * deriv y z) := by ring
      _ = t ^ (μ - 1) * (deriv τ z * y z + τ z * deriv y z) := by rw [hexp]
  have h_diff : PDE.spaceDeriv
      (fun ξ ϑ ↦ similarityProfile α (2 * α - 1) σ ξ ϑ *
        PDE.spaceDeriv (similarityProfile α μ y) ξ ϑ) x t =
      t ^ (μ - 1) * (deriv σ z * deriv y z + σ z * iteratedDeriv 2 y z) := by
    have hsd_ev := spaceDeriv_similarityProfile_eventually (μ := μ) hy
    have hev : (fun ξ ↦ similarityProfile α (2 * α - 1) σ ξ t *
          PDE.spaceDeriv (similarityProfile α μ y) ξ t) =ᶠ[𝓝 x]
        fun ξ ↦ (t ^ (2 * α - 1) * t ^ μ * t ^ (-α)) *
          (σ (similarityVar α ξ t) * deriv y (similarityVar α ξ t)) :=
      hsd_ev.mono fun ξ hξ ↦ by
        dsimp only at hξ ⊢
        rw [hξ, similarityProfile_apply]
        ring
    have hσ_comp : HasDerivAt (fun ξ ↦ σ (similarityVar α ξ t))
        (deriv σ z * t ^ (-α)) x :=
      hσ.hasDerivAt.comp x (hasDerivAt_similarityVar_space α x t)
    have hdy_comp := hdy_diff.hasDerivAt.comp x (hasDerivAt_similarityVar_space α x t)
    change HasDerivAt (fun ξ ↦ deriv y (similarityVar α ξ t))
      (deriv (deriv y) z * t ^ (-α)) x at hdy_comp
    rw [PDE.spaceDeriv_apply, hev.deriv_eq, ((hσ_comp.fun_mul hdy_comp).const_mul _).deriv,
      iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
    have hexp : (t ^ (2 * α - 1) * t ^ μ * t ^ (-α)) * t ^ (-α) = t ^ (μ - 1) := by
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
      congr 1
      ring
    calc
      (t ^ (2 * α - 1) * t ^ μ * t ^ (-α)) *
          (deriv σ z * t ^ (-α) * deriv y z + σ z * (deriv (deriv y) z * t ^ (-α)))
          = ((t ^ (2 * α - 1) * t ^ μ * t ^ (-α)) * t ^ (-α)) *
              (deriv σ z * deriv y z + σ z * deriv (deriv y) z) := by ring
      _ = t ^ (μ - 1) * (deriv σ z * deriv y z + σ z * deriv (deriv y) z) := by rw [hexp]
  have ht_ne : t ^ (μ - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
  rw [isGeneralCDRSolAt_iff, isSimilarityODESolAt_iff, h_time, h_conv, h_diff]
  change t ^ (μ - 1) * (μ * y z - α * z * deriv y z) =
      -(t ^ (μ - 1) * (deriv τ z * y z + τ z * deriv y z)) +
        t ^ (μ - 1) * (deriv σ z * deriv y z + σ z * iteratedDeriv 2 y z) +
        t ^ (μ - 1) * ρFun z ↔
      σ z * iteratedDeriv 2 y z + (deriv σ z + α * z - τ z) * deriv y z -
        (deriv τ z + μ) * y z + ρFun z = 0
  constructor
  · intro h
    have hmul : t ^ (μ - 1) * (σ z * iteratedDeriv 2 y z +
          (deriv σ z + α * z - τ z) * deriv y z - (deriv τ z + μ) * y z + ρFun z) =
        t ^ (μ - 1) * 0 := by
      linarith [h]
    exact mul_left_cancel₀ ht_ne hmul
  · intro h
    have hmul := congrArg (t ^ (μ - 1) * ·) h
    linarith [hmul]

/-- **Schrödinger reduction of the similarity ODE**: setting `τ(z) = α z`, `σ(z) = 1`, and
`ρFun(z) = -Φ(z) y(z)` reduces `IsSimilarityODESolAt` to `-y''(z) + (Φ(z) + μ + α) y(z) = 0`. -/
theorem isSimilarityODESolAt_schrodinger_iff (α μ z : ℝ) (y Φ : ℝ → ℝ) :
    IsSimilarityODESolAt α μ y (fun ζ ↦ α * ζ) (fun _ ↦ 1) (fun ζ ↦ -Φ ζ * y ζ) z ↔
      -iteratedDeriv 2 y z + (Φ z + μ + α) * y z = 0 := by
  have hdσ : deriv (fun _ : ℝ ↦ (1 : ℝ)) z = 0 := deriv_const z (1 : ℝ)
  have hdτ : deriv (fun ζ ↦ α * ζ) z = α := by simp
  rw [isSimilarityODESolAt_iff, hdσ, hdτ]
  constructor <;> intro h <;> linarith

/-- **1D Schrödinger operator equivalence for the similarity ODE**: when
`V(z) - E = Φ(z) + μ + α`, the specialized similarity ODE at `z` is equivalent to
`ODE.schrodingerOp V y z = E * y z`. -/
theorem isSimilarityODESolAt_iff_odeSchrodinger
    {α μ z E : ℝ} {y Φ V : ℝ → ℝ}
    (hV : V z - E = Φ z + μ + α) :
    IsSimilarityODESolAt α μ y (fun ζ ↦ α * ζ) (fun _ ↦ 1) (fun ζ ↦ -Φ ζ * y ζ) z ↔
      ODE.schrodingerOp V y z = E * y z := by
  rw [isSimilarityODESolAt_schrodinger_iff, ODE.schrodingerOp_apply,
    iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  constructor
  · intro h
    have h' : -deriv (deriv y) z + (V z - E) * y z = 0 := by rwa [hV]
    linarith
  · intro h
    have h' : -deriv (deriv y) z + (V z - E) * y z = 0 := by linarith
    rwa [hV] at h'

/-- **Time-independent Darboux theorem for similarity eigenfunctions**: if `y₀` and `y` are `C^2`
solutions to `ODE.schrodingerOp V f = E f` near `z` with `y₀ z ≠ 0`, then
`ODE.darbouxTransform y₀ y` solves `ODE.schrodingerOp (ODE.darbouxPotential V y₀) f = E f`
at `z`. -/
theorem similarityDarbouxPartner_schrodinger
    {V y₀ y : ℝ → ℝ} {E z : ℝ}
    (hy₀ : ContDiffAt ℝ 2 y₀ z)
    (hy : ContDiffAt ℝ 2 y z)
    (hne : y₀ z ≠ 0)
    (heig₀ : ODE.schrodingerOp V y₀ =ᶠ[𝓝 z] fun ζ ↦ E * y₀ ζ)
    (heig : ODE.schrodingerOp V y =ᶠ[𝓝 z] fun ζ ↦ E * y ζ) :
    ODE.schrodingerOp (ODE.darbouxPotential V y₀) (ODE.darbouxTransform y₀ y) z =
      E * ODE.darbouxTransform y₀ y z :=
  ODE.schrodingerOp_darbouxTransform hy₀ hy hne heig₀ heig

/-- **SUSY partner similarity CDR theorem**: for `0 < t`, if `y₀` and `y` are `C^3` eigenfunctions
of `ODE.schrodingerOp V` near `z = similarityVar α x t` with eigenvalue `E` and `y₀ z ≠ 0`, then the
Darboux-transformed similarity profile `P̃(x, t) = t^μ (ODE.darbouxTransform y₀ y)(z)` solves the
general CDR PDE with convection `C̃(x, t) = t^(α - 1) (α z)`, diffusion `D̃(x, t) = t^(2α - 1)`,
and reaction `R̃(P̃, x, t) = -t^(μ - 1) (Ṽ(z) - E - μ - α) ỹ(z)`. -/
theorem similarityDarbouxPartner_isGeneralCDRSolAt
    {α μ E x t : ℝ} {V y₀ y : ℝ → ℝ}
    (ht : 0 < t)
    (hy₀ : ContDiffAt ℝ 3 y₀ (similarityVar α x t))
    (hy : ContDiffAt ℝ 3 y (similarityVar α x t))
    (hne : y₀ (similarityVar α x t) ≠ 0)
    (heig₀ : ODE.schrodingerOp V y₀ =ᶠ[𝓝 (similarityVar α x t)] fun ζ ↦ E * y₀ ζ)
    (heig : ODE.schrodingerOp V y =ᶠ[𝓝 (similarityVar α x t)] fun ζ ↦ E * y ζ) :
    IsGeneralCDRSolAt
      (similarityProfile α μ (ODE.darbouxTransform y₀ y))
      (similarityProfile α (α - 1) (fun ζ ↦ α * ζ))
      (fun _ ϑ ↦ ϑ ^ (2 * α - 1))
      (fun _ ξ ϑ ↦ -ϑ ^ (μ - 1) *
        ((ODE.darbouxPotential V y₀ (similarityVar α ξ ϑ) - E - μ - α) *
          ODE.darbouxTransform y₀ y (similarityVar α ξ ϑ)))
      x t := by
  let z := similarityVar α x t
  let yTilde := ODE.darbouxTransform y₀ y
  let VTilde := ODE.darbouxPotential V y₀
  let PhiTilde : ℝ → ℝ := fun ζ ↦ VTilde ζ - E - μ - α
  have hy₀_2 : ContDiffAt ℝ 2 y₀ z := hy₀.of_le (by norm_num)
  have hy_2 : ContDiffAt ℝ 2 y z := hy.of_le (by norm_num)
  have hyTilde_2 : ContDiffAt ℝ 2 yTilde z := by
    have hdy₀ : ContDiffAt ℝ 2 (deriv y₀) z := hy₀.derivWithin (m := 2) (by norm_num)
    have hdy : ContDiffAt ℝ 2 (deriv y) z := hy.derivWithin (m := 2) (by norm_num)
    have hev : yTilde =ᶠ[𝓝 z] fun ζ ↦ deriv y ζ - (deriv y₀ ζ / y₀ ζ) * y ζ :=
      (hy₀_2.continuousAt.eventually_ne hne).mono fun ζ hζ ↦
        ODE.darbouxTransform_eq_sub hζ
    exact (hdy.sub ((hdy₀.div hy₀_2 hne).mul hy_2)).congr_of_eventuallyEq hev
  have heig_tilde : ODE.schrodingerOp VTilde yTilde z = E * yTilde z :=
    similarityDarbouxPartner_schrodinger hy₀_2 hy_2 hne heig₀ heig
  have hode : IsSimilarityODESolAt α μ yTilde (fun ζ ↦ α * ζ) (fun _ ↦ 1)
      (fun ζ ↦ -PhiTilde ζ * yTilde ζ) z :=
    (isSimilarityODESolAt_iff_odeSchrodinger (V := VTilde) (E := E) (Φ := PhiTilde)
      (by simp only [PhiTilde]; ring)).mpr heig_tilde
  have hτ : DifferentiableAt ℝ (fun ζ ↦ α * ζ) z := (differentiableAt_id.const_mul α)
  have hσ : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) z := differentiableAt_const 1
  have hpde := (isGeneralCDRSolAt_similarityProfile_iff ht hyTilde_2 hτ hσ).mpr hode
  have hD : similarityProfile α (2 * α - 1) (fun _ ↦ 1) = fun _ ϑ ↦ ϑ ^ (2 * α - 1) := by
    ext ξ ϑ
    simp [similarityProfile_apply]
  have hR : (fun (_ : ℝ → ℝ → ℝ) ξ ϑ ↦ ϑ ^ (μ - 1) *
        (-PhiTilde (similarityVar α ξ ϑ) * yTilde (similarityVar α ξ ϑ))) =
      fun _ ξ ϑ ↦ -ϑ ^ (μ - 1) *
        ((VTilde (similarityVar α ξ ϑ) - E - μ - α) * yTilde (similarityVar α ξ ϑ)) := by
    ext _ ξ ϑ
    simp only [PhiTilde]
    ring
  rwa [hD, hR] at hpde

end Similarity

end Papers.arxiv_2209_01647

end
