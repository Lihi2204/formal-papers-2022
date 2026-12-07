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

public import Papers.arxiv_2206_07374.MatrixCalculus
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Hermitian

import Papers.arxiv_2206_07374.SchriefferWolffDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Implicit Function Construction for the Schrieffer–Wolff Generator

Formalization under standard Lean axioms of the implicit-function-theorem construction of the
local smooth skew-Hermitian Schrieffer–Wolff generator $K(r)$ near $r = 0$ eliminating the
off-diagonal entries of $\exp(-K(r)) (\mathbb{D}_0 + r \mathbb{L}_0) \exp(K(r))$, from
Section 3 of S. L. Yakovlev, *Wave function asymptotics for scattering of three particles with
Coulomb interaction* (`arXiv:2206.07374`).

## Main declarations

* `exists_schriefferWolff_implicit`.

## Source correspondence

* `3B-Coulomb-en.tex` (Section 3, lines 401–468, Eqs. `C-diag`, `W`):
  `exists_schriefferWolff_implicit`.
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff Matrix Matrix.Norms.Frobenius Real RightActions Topology

namespace Papers.arxiv_2206_07374

private lemma exp_conj_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X M : Matrix ι ι ℂ} (hX : Xᴴ = -X) (hM : M.IsHermitian) :
    (NormedSpace.exp (-X) * M * NormedSpace.exp X).IsHermitian := by
  have h1 : NormedSpace.exp (-X) = (NormedSpace.exp X)ᴴ := by
    rw [← Matrix.exp_conjTranspose, hX]
  rw [h1]
  exact Matrix.isHermitian_conjTranspose_mul_mul (NormedSpace.exp X) hM

/-- Existence of a local $C^3$ skew-Hermitian Schrieffer–Wolff generator $K(r)$ near $r = 0$
diagonalizing $\mathbb{D}_0 + r \mathbb{L}_0$ when $\mathbb{D}_0 = \mathrm{diag}(d)$ has
simple entries and $\mathbb{L}$ is Hermitian. -/
theorem exists_schriefferWolff_implicit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {L V : Matrix ι ι ℂ} {d : ι → ℝ} (hL : L.IsHermitian)
    (hsim : ∀ i j : ι, i ≠ j → d i ≠ d j) :
    ∃ (K : ℝ → Matrix ι ι ℂ),
      (∀ r : ℝ, (K r)ᴴ = -K r) ∧
      ContDiffAt ℝ 3 K 0 ∧
      K 0 = 0 ∧
      deriv K 0 = adiabaticConnection V L d ∧
      ∀ᶠ r in 𝓝 (0 : ℝ),
        NormedSpace.exp (-K r) *
            ((Matrix.diagonal fun k ↦ (d k : ℂ)) + r • (Vᴴ * L * V)) *
            NormedSpace.exp (K r) =
          Matrix.diagonal (Matrix.diag
            (NormedSpace.exp (-K r) *
              ((Matrix.diagonal fun k ↦ (d k : ℂ)) + r • (Vᴴ * L * V)) *
              NormedSpace.exp (K r))) := by
  let D₀ : Matrix ι ι ℂ := Matrix.diagonal fun K ↦ (d K : ℂ)
  let L₀ : Matrix ι ι ℂ := Vᴴ * L * V
  have hL₀ : L₀.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul V hL
  have hD₀ : D₀.IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun K ↦ ?_)
    change star (d K : ℂ) = (d K : ℂ); simp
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
  have ⟨hG_smooth, hG_fderiv⟩ := schriefferWolff_contDiff_and_fderiv D₀ L₀
  have hG_at : ContDiffAt ℝ 3 G (0, 0) :=
    (hG_smooth.contDiffAt : ContDiffAt ℝ ⊤ G (0, 0)).of_le (by norm_num)
  let e : skewOffDiagSubmodule ι ≃L[ℝ] hermOffDiagSubmodule ι :=
    (adDiagEquiv d hsim).toContinuousLinearEquiv
  have hinr : (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (skewOffDiagSubmodule ι)) =
      (e : skewOffDiagSubmodule ι →L[ℝ] hermOffDiagSubmodule ι) := by
    ext1 H
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hG_fderiv,
      ContinuousLinearMap.comp_apply]
    apply Subtype.ext
    have hdΨH : dΨ (0, H) = D₀ * H.1 - H.1 * D₀ := by
      simp [dΨ, d12, d1, d2, d3, incl, sub_eq_add_neg]
    have hH_herm : (D₀ * H.1 - H.1 * D₀).IsHermitian := (commutator_diag_mem_herm d H).1
    change (symOffDiag (dΨ (0, H)) : Matrix ι ι ℂ) = (adDiagEquiv d hsim H : Matrix ι ι ℂ)
    rw [hdΨH, symOffDiag_eq_of_isHermitian hH_herm, adDiagEquiv_apply_val]
    ext i j
    rw [Matrix.sub_apply, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij; simp [H.2.2 i, D₀]
    · simp [hij]
  have hinv :
      (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (skewOffDiagSubmodule ι)).IsInvertible :=
    hinr ▸ ContinuousLinearMap.isInvertible_equiv
  let K_sub : ℝ → skewOffDiagSubmodule ι := hG_at.implicitFunction (by norm_num) hinv
  have hK0 : K_sub 0 = 0 := hG_at.implicitFunction_apply_self (by norm_num) hinv
  have hK_ev : ∀ᶠ r in 𝓝 (0 : ℝ), G (r, K_sub r) = G (0, 0) :=
    hG_at.eventually_apply_implicitFunction (by norm_num) hinv
  have hG00 : G (0, 0) = 0 := by
    apply Subtype.ext
    change (symOffDiag (NormedSpace.exp (-((0 : skewOffDiagSubmodule ι).1)) *
      (D₀ + (0 : ℝ) • L₀) * NormedSpace.exp ((0 : skewOffDiagSubmodule ι).1)) : Matrix ι ι ℂ) = 0
    simp only [ZeroMemClass.coe_zero, neg_zero, NormedSpace.exp_zero, zero_smul, add_zero,
      one_mul, mul_one]
    rw [symOffDiag_eq_of_isHermitian hD₀]
    ext i j; by_cases hij : i = j <;> simp [D₀, hij]
  have hK_sol : ∀ᶠ r in 𝓝 (0 : ℝ), G (r, K_sub r) = 0 := by simpa [hG00] using hK_ev
  have hK_smooth : ContDiffAt ℝ 3 K_sub 0 := hG_at.contDiffAt_implicitFunction (by norm_num) hinv
  have hK_strict : HasStrictFDerivAt K_sub
      (-(fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (skewOffDiagSubmodule ι)).inverse ∘L
        (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ (skewOffDiagSubmodule ι))) 0 :=
    hG_at.hasStrictFDerivAt_implicitFunction (by norm_num) hinv
  have hderivK0 : ((deriv K_sub 0 : skewOffDiagSubmodule ι) : Matrix ι ι ℂ) =
      adiabaticConnection V L d := by
    have hK_eq : deriv K_sub 0 =
        (-(fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (skewOffDiagSubmodule ι)).inverse ∘L
          (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ (skewOffDiagSubmodule ι))) 1 :=
      hK_strict.hasFDerivAt.hasDerivAt.deriv
    have heinv :
        (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inr ℝ ℝ (skewOffDiagSubmodule ι)).inverse =
          (e.symm : hermOffDiagSubmodule ι →L[ℝ] skewOffDiagSubmodule ι) := by
      rw [hinr]; exact ContinuousLinearMap.inverse_equiv e
    have hinl : (fderiv ℝ G (0, 0) ∘L ContinuousLinearMap.inl ℝ ℝ (skewOffDiagSubmodule ι)) 1 =
        symOffDiag L₀ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hG_fderiv,
        ContinuousLinearMap.comp_apply]
      apply Subtype.ext
      have hdΨ1 : dΨ (1, 0) = L₀ := by simp [dΨ, d12, d1, d2, d3, incl]
      change (symOffDiag (dΨ (1, 0)) : Matrix ι ι ℂ) = (symOffDiag L₀ : Matrix ι ι ℂ)
      rw [hdΨ1]
    rw [hK_eq, neg_apply, ContinuousLinearMap.comp_apply, hinl, heinv]
    change -((e.symm (symOffDiag L₀) : skewOffDiagSubmodule ι) : Matrix ι ι ℂ) =
      adiabaticConnection V L d
    ext N K'
    rw [Matrix.neg_apply]
    change -((adDiagEquiv d hsim).symm (symOffDiag L₀) : Matrix ι ι ℂ) N K' =
      adiabaticConnection V L d N K'
    rw [adDiagEquiv_symm_apply_val]
    by_cases hNK : N = K'
    · subst hNK; simp [adiabaticConnection_apply_same]
    · simp only [hNK, ↓reduceIte]
      rw [adiabaticConnection_apply_ne V L d hNK]
      have hsym : (symOffDiag L₀ : Matrix ι ι ℂ) N K' = L₀ N K' := by
        rw [symOffDiag_eq_of_isHermitian hL₀, Matrix.sub_apply,
          Matrix.diagonal_apply_ne _ hNK, sub_zero]
      rw [hsym]; ring
  let K : ℝ → Matrix ι ι ℂ := fun r ↦ (K_sub r).1
  refine ⟨K, fun r ↦ (K_sub r).2.1, incl.contDiff.contDiffAt.comp 0 hK_smooth,
    by simp [K, hK0, ZeroMemClass.coe_zero], ?_, ?_⟩
  · have hdK : HasDerivAt K (incl (deriv K_sub 0)) 0 :=
      incl.hasFDerivAt.comp_hasDerivAt 0 (hK_smooth.differentiableAt (by norm_num)).hasDerivAt
    exact hdK.deriv.trans hderivK0
  · refine hK_sol.mono fun r hr ↦ ?_
    have hD_r : (D₀ + r • L₀).IsHermitian := by
      refine hD₀.add ?_
      ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hij := congrArg (fun A : Matrix ι ι ℂ ↦ A i j) hL₀.eq
      rw [Matrix.conjTranspose_apply] at hij
      rw [← Complex.star_def, hij]
    have hM_herm := exp_conj_isHermitian (K_sub r).2.1 hD_r
    exact (symOffDiag_eq_zero_iff_of_isHermitian hM_herm).mp hr

end Papers.arxiv_2206_07374
