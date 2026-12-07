module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. L. Yakovlev, "Wave function asymptotics
   for scattering of three-particles with Coulomb interaction", arXiv:2206.07374,
   https://arxiv.org/abs/2206.07374, DOI: https://doi.org/10.1134/S0021364022601348. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07374.SchriefferWolffAlgebra
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Smoothness and Fréchet Derivative of the Schrieffer–Wolff Conjugation Map

Formalization under standard Lean axioms of smoothness and the Fréchet derivative at `(0, 0)` of
the Schrieffer–Wolff off-diagonal residual map $(r, K) \mapsto \mathrm{symOffDiag}
(\exp(-K)(\mathbb{D}_0 + r \mathbb{L}_0)\exp(K))$ from Section 3 of S. L. Yakovlev,
*Wave function asymptotics for scattering of three particles with Coulomb interaction*
(`arXiv:2206.07374`).
-/

public section

noncomputable section

open scoped ContDiff Matrix Matrix.Norms.Frobenius Real RightActions

namespace Papers.arxiv_2206_07374

theorem schriefferWolff_contDiff_and_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D₀ L₀ : Matrix ι ι ℂ) :
    ContDiff ℝ ⊤
        (fun p : ℝ × skewOffDiagSubmodule ι ↦
          symOffDiagCLM (NormedSpace.exp (-p.2.1) * (D₀ + p.1 • L₀) * NormedSpace.exp p.2.1)) ∧
      fderiv ℝ
          (fun p : ℝ × skewOffDiagSubmodule ι ↦
            symOffDiagCLM (NormedSpace.exp (-p.2.1) * (D₀ + p.1 • L₀) * NormedSpace.exp p.2.1))
          (0, 0) =
        symOffDiagCLM.comp
          (D₀ • ((skewOffDiagSubmodule ι).subtypeL.comp
              (ContinuousLinearMap.snd ℝ ℝ (skewOffDiagSubmodule ι))) +
            ((1 : Matrix ι ι ℂ) •
                ((ContinuousLinearMap.fst ℝ ℝ (skewOffDiagSubmodule ι)).smulRight L₀) +
              (-((skewOffDiagSubmodule ι).subtypeL.comp
                (ContinuousLinearMap.snd ℝ ℝ (skewOffDiagSubmodule ι)))) <• D₀) <•
              (1 : Matrix ι ι ℂ)) := by
  let incl : skewOffDiagSubmodule ι →L[ℝ] Matrix ι ι ℂ := (skewOffDiagSubmodule ι).subtypeL
  let d1 : ℝ × skewOffDiagSubmodule ι →L[ℝ] Matrix ι ι ℂ :=
    -(incl.comp (ContinuousLinearMap.snd ℝ ℝ (skewOffDiagSubmodule ι)))
  let d2 : ℝ × skewOffDiagSubmodule ι →L[ℝ] Matrix ι ι ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ (skewOffDiagSubmodule ι)).smulRight L₀
  let d3 : ℝ × skewOffDiagSubmodule ι →L[ℝ] Matrix ι ι ℂ :=
    incl.comp (ContinuousLinearMap.snd ℝ ℝ (skewOffDiagSubmodule ι))
  let d12 : ℝ × skewOffDiagSubmodule ι →L[ℝ] Matrix ι ι ℂ := (1 : Matrix ι ι ℂ) • d2 + d1 <• D₀
  let dΨ : ℝ × skewOffDiagSubmodule ι →L[ℝ] Matrix ι ι ℂ := D₀ • d3 + d12 <• (1 : Matrix ι ι ℂ)
  let G : ℝ × skewOffDiagSubmodule ι → hermOffDiagSubmodule ι :=
    fun p ↦ symOffDiagCLM (NormedSpace.exp (-p.2.1) * (D₀ + p.1 • L₀) * NormedSpace.exp p.2.1)
  change ContDiff ℝ ⊤ G ∧ fderiv ℝ G (0, 0) = symOffDiagCLM.comp dΨ
  have h1s : ContDiff ℝ ⊤ (fun p : ℝ × skewOffDiagSubmodule ι ↦ NormedSpace.exp (-p.2.1)) :=
    (NormedSpace.contDiff_exp ℝ).comp d1.contDiff
  have h2s : ContDiff ℝ ⊤ (fun p : ℝ × skewOffDiagSubmodule ι ↦ D₀ + p.1 • L₀) := by
    have hc : ContDiff ℝ ⊤ (fun _ : ℝ × skewOffDiagSubmodule ι ↦ D₀) := contDiff_const
    exact hc.add d2.contDiff
  have h3s : ContDiff ℝ ⊤ (fun p : ℝ × skewOffDiagSubmodule ι ↦ NormedSpace.exp p.2.1) :=
    (NormedSpace.contDiff_exp ℝ).comp d3.contDiff
  have hGs : ContDiff ℝ ⊤ G := by
    change ContDiff ℝ ⊤ (symOffDiagCLM ∘ fun p : ℝ × skewOffDiagSubmodule ι ↦
      NormedSpace.exp (-p.2.1) * (D₀ + p.1 • L₀) * NormedSpace.exp p.2.1)
    exact symOffDiagCLM.contDiff.comp ((h1s.mul h2s).mul h3s)
  refine ⟨hGs, ?_⟩
  have hd1z : d1 (0, 0) = 0 := map_zero d1
  have hd3z : d3 (0, 0) = 0 := map_zero d3
  have hexp1 : HasFDerivAt NormedSpace.exp (1 : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) (d1 (0, 0)) :=
    hd1z.symm ▸ hasFDerivAt_exp_zero
  have hexp3 : HasFDerivAt NormedSpace.exp (1 : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ) (d3 (0, 0)) :=
    hd3z.symm ▸ hasFDerivAt_exp_zero
  have h1 : HasFDerivAt (fun p : ℝ × skewOffDiagSubmodule ι ↦ NormedSpace.exp (-p.2.1))
      d1 (0, 0) :=
    hexp1.comp ((0 : ℝ), (0 : skewOffDiagSubmodule ι)) d1.hasFDerivAt
  have h2 : HasFDerivAt (fun p : ℝ × skewOffDiagSubmodule ι ↦ D₀ + p.1 • L₀) d2 (0, 0) :=
    ((hasFDerivAt_const D₀ ((0 : ℝ), (0 : skewOffDiagSubmodule ι))).add
      d2.hasFDerivAt).congr_fderiv (zero_add d2)
  have h3 : HasFDerivAt (fun p : ℝ × skewOffDiagSubmodule ι ↦ NormedSpace.exp p.2.1)
      d3 (0, 0) :=
    hexp3.comp ((0 : ℝ), (0 : skewOffDiagSubmodule ι)) d3.hasFDerivAt
  have h12 : HasFDerivAt
      (fun p : ℝ × skewOffDiagSubmodule ι ↦ NormedSpace.exp (-p.2.1) * (D₀ + p.1 • L₀))
      d12 (0, 0) := by
    have hm := h1.mul' h2
    have h0 : NormedSpace.exp (-(((0 : ℝ), (0 : skewOffDiagSubmodule ι)).2.1)) = 1 := by
      simp [ZeroMemClass.coe_zero, NormedSpace.exp_zero]
    have hD : D₀ + ((0 : ℝ), (0 : skewOffDiagSubmodule ι)).1 • L₀ = D₀ := by simp
    rw [h0, hD] at hm
    exact hm
  have h123 : HasFDerivAt
      (fun p : ℝ × skewOffDiagSubmodule ι ↦
        NormedSpace.exp (-p.2.1) * (D₀ + p.1 • L₀) * NormedSpace.exp p.2.1)
      dΨ (0, 0) := by
    have hm := h12.mul' h3
    have h0 : NormedSpace.exp (((0 : ℝ), (0 : skewOffDiagSubmodule ι)).2.1) = 1 := by
      simp [ZeroMemClass.coe_zero, NormedSpace.exp_zero]
    have hD : NormedSpace.exp (-(((0 : ℝ), (0 : skewOffDiagSubmodule ι)).2.1)) *
        (D₀ + ((0 : ℝ), (0 : skewOffDiagSubmodule ι)).1 • L₀) = D₀ := by
      simp [ZeroMemClass.coe_zero, NormedSpace.exp_zero]
    rw [h0, hD] at hm
    exact hm
  exact (symOffDiagCLM.hasFDerivAt.comp ((0 : ℝ), (0 : skewOffDiagSubmodule ι)) h123).fderiv

end Papers.arxiv_2206_07374
