module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Mustafa, "PDM Klein-Gordon particles
   in Som-Raychaudhuri cosmic string spacetime with space-like dislocation and a non-uniform
   magnetic field: spacetime associated degeneracies, vorticity-energy, and charge-energy
   correlations", arXiv:2211.00932 (v2), https://arxiv.org/abs/2211.00932, DOI:
   https://doi.org/10.1142/S0219887823502213. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_00932.KleinGordonOperators

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Cylindrical Separation Ansatz and Effective Radial Klein-Gordon ODE

Formalization of the cylindrical separation ansatz (`e9`) and radial ODE reduction (`e11`)–(`e13`)
from Section 2 of Omar Mustafa (`arXiv:2211.00932v2`):

1. Cylindrical mode decomposition `kgSeparatedAnsatz` (`e9`).
2. Complex and real 1D effective radial Klein-Gordon ODE operators `kgRadialODE`, `kgRadialODEReal`
   (`e11`)–(`e13`), with exact complex/real equivalence `kgRadialODEReal_iff_complex`.
3. Exact equivalence `kgOperatorE8Repaired_separatedAnsatz` and
   `kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff` between the repaired 4D Klein-Gordon equation
   (`e8`) and the 1D radial Klein-Gordon ODE (`e11`).

## Main declarations

* `Papers.arxiv_2211_00932.kgSeparatedAnsatz`, `Papers.arxiv_2211_00932.kgRadialODE`,
  `Papers.arxiv_2211_00932.kgRadialODEReal`, `Papers.arxiv_2211_00932.kgRadialODE_ofReal`,
  `Papers.arxiv_2211_00932.kgRadialODEReal_iff_complex`.
* `Papers.arxiv_2211_00932.kgOperatorE8Repaired_separatedAnsatz`,
  `Papers.arxiv_2211_00932.kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff`.

## Source correspondence

* `GodelPDM1.tex` Section 2 (`arXiv:2211.00932v2`):
  - `e9` (`L156-160`): `kgSeparatedAnsatz`.
  - `e11`, `e12`, `e13` (`L169-185`): `kgRadialODE`, `kgRadialODEReal`,
    `kgOperatorE8Repaired_separatedAnsatz`, `kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff`.

## Source notes

None (uses `kgOperatorE8Repaired` with `∂_t` restored and symmetric PDM radial ordering).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Topology

namespace Papers.arxiv_2211_00932

/-- Cylindrical separation ansatz `Ψ(t, r, φ, z) = exp(i(ℓ φ + k z - E t)) R(r) / √r` (`e9`). -/
def kgSeparatedAnsatz (E k : ℝ) (ℓ : ℤ) (R : ℝ → ℂ) (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ)) *
    (R (x 1) / ((Real.sqrt (x 1) : ℝ) : ℂ))

theorem kgSeparatedAnsatz_def (E k : ℝ) (ℓ : ℤ) (R : ℝ → ℂ) :
    kgSeparatedAnsatz E k ℓ R = fun x ↦
      Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ)) *
        (R (x 1) / ((Real.sqrt (x 1) : ℝ) : ℂ)) := by rfl

@[simp, grind =]
theorem kgSeparatedAnsatz_apply (E k : ℝ) (ℓ : ℤ) (R : ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin 4)) :
    kgSeparatedAnsatz E k ℓ R x =
      Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ)) *
        (R (x 1) / ((Real.sqrt (x 1) : ℝ) : ℂ)) := by rfl

/-- Complex-valued effective 1D radial Klein-Gordon ODE operator (`e11`) with parameters
(`e12`)–(`e13`). -/
def kgRadialODE (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S : ℝ → ℝ) (R : ℝ → ℂ)
    (r : ℝ) : ℂ :=
  deriv (deriv R) r + (((-(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 -
    kgEffFreqSq Ω E e B₀ * r ^ 2 - kgEffPotentialM g r - 2 * m₀ * S r - S r ^ 2 +
    kgSpectralLambda E Ω e B₀ k m₀ (kgIrrationalL α δ e φB k ℓ) : ℝ) : ℂ)) * R r

theorem kgRadialODE_def (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S : ℝ → ℝ) (R : ℝ → ℂ) :
    kgRadialODE α Ω δ m₀ e B₀ φB k E ℓ g S R = fun r ↦
      deriv (deriv R) r + (((-(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 -
        kgEffFreqSq Ω E e B₀ * r ^ 2 - kgEffPotentialM g r - 2 * m₀ * S r - S r ^ 2 +
        kgSpectralLambda E Ω e B₀ k m₀ (kgIrrationalL α δ e φB k ℓ) : ℝ) : ℂ)) * R r := by
  rfl

theorem kgRadialODE_apply (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S : ℝ → ℝ) (R : ℝ → ℂ)
    (r : ℝ) :
    kgRadialODE α Ω δ m₀ e B₀ φB k E ℓ g S R r =
      deriv (deriv R) r + (((-(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 -
        kgEffFreqSq Ω E e B₀ * r ^ 2 - kgEffPotentialM g r - 2 * m₀ * S r - S r ^ 2 +
        kgSpectralLambda E Ω e B₀ k m₀ (kgIrrationalL α δ e φB k ℓ) : ℝ) : ℂ)) * R r := by
  rfl

/-- Real-valued effective 1D radial Klein-Gordon ODE operator (`e11`). -/
def kgRadialODEReal (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S R : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv R) r + (-(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 -
    kgEffFreqSq Ω E e B₀ * r ^ 2 - kgEffPotentialM g r - 2 * m₀ * S r - S r ^ 2 +
    kgSpectralLambda E Ω e B₀ k m₀ (kgIrrationalL α δ e φB k ℓ)) * R r

theorem kgRadialODEReal_def (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S R : ℝ → ℝ) :
    kgRadialODEReal α Ω δ m₀ e B₀ φB k E ℓ g S R = fun r ↦
      deriv (deriv R) r + (-(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 -
        kgEffFreqSq Ω E e B₀ * r ^ 2 - kgEffPotentialM g r - 2 * m₀ * S r - S r ^ 2 +
        kgSpectralLambda E Ω e B₀ k m₀ (kgIrrationalL α δ e φB k ℓ)) * R r := by rfl

theorem kgRadialODEReal_apply (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S R : ℝ → ℝ) (r : ℝ) :
    kgRadialODEReal α Ω δ m₀ e B₀ φB k E ℓ g S R r =
      deriv (deriv R) r + (-(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 -
        kgEffFreqSq Ω E e B₀ * r ^ 2 - kgEffPotentialM g r - 2 * m₀ * S r - S r ^ 2 +
        kgSpectralLambda E Ω e B₀ k m₀ (kgIrrationalL α δ e φB k ℓ)) * R r := by rfl

private lemma deriv_ofReal_comp (f : ℝ → ℝ) (r : ℝ) :
    deriv (fun s : ℝ ↦ (f s : ℂ)) r = ((deriv f r : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f r
  · exact (hf.hasDerivAt.ofReal_comp).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) r := fun hc ↦ by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hc.hasDerivAt
      have heq : (Complex.reCLM ∘ fun s : ℝ ↦ (f s : ℂ)) = f := by
        funext s; simp
      rw [heq] at hre
      exact hf hre.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

theorem kgRadialODE_ofReal (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S R : ℝ → ℝ) (r : ℝ) :
    kgRadialODE α Ω δ m₀ e B₀ φB k E ℓ g S (fun s ↦ (R s : ℂ)) r =
      ((kgRadialODEReal α Ω δ m₀ e B₀ φB k E ℓ g S R r : ℝ) : ℂ) := by
  have hd1 : deriv (fun s : ℝ ↦ (R s : ℂ)) = fun s : ℝ ↦ ((deriv R s : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp R)
  rw [kgRadialODE_apply, kgRadialODEReal_apply, hd1, deriv_ofReal_comp (deriv R) r]
  push_cast
  ring

theorem kgRadialODEReal_iff_complex (α Ω δ m₀ e B₀ φB k E : ℝ) (ℓ : ℤ) (g S R : ℝ → ℝ)
    (r : ℝ) :
    kgRadialODE α Ω δ m₀ e B₀ φB k E ℓ g S (fun s ↦ (R s : ℂ)) r = 0 ↔
      kgRadialODEReal α Ω δ m₀ e B₀ φB k E ℓ g S R r = 0 := by
  rw [kgRadialODE_ofReal, Complex.ofReal_eq_zero]

private noncomputable def kgModePhase (E k : ℝ) (ℓ : ℤ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ))

private lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
  (hasDerivAt_id t).ofReal_comp

private lemma coordPartial_mode_mul {E k : ℝ} {ℓ : ℤ} (h : ℝ → ℂ) :
    coordPartial 0 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
      (fun y ↦ kgModePhase E k ℓ y * ((-Complex.I * (E : ℂ)) * h (y 1))) ∧
    coordPartial 2 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
      (fun y ↦ kgModePhase E k ℓ y * ((Complex.I * (ℓ : ℂ)) * h (y 1))) ∧
    coordPartial 3 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
      (fun y ↦ kgModePhase E k ℓ y * ((Complex.I * (k : ℂ)) * h (y 1))) := by
  refine ⟨funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · rw [coordPartial_apply]
    have heq : (fun t : ℝ ↦ kgModePhase E k ℓ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 0) *
          h ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 0) 1)) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ) +
          (-Complex.I * (E : ℂ)) * (t : ℂ)) * h (x 1) := by
      funext t
      dsimp only [kgModePhase]
      congr 2
      · simp [EuclideanSpace.basisFun_apply]
        ring
      · simp [EuclideanSpace.basisFun_apply]
    rw [heq]
    have hlin : HasDerivAt
        (fun t : ℝ ↦ Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ) +
          (-Complex.I * (E : ℂ)) * (t : ℂ)) (-Complex.I * (E : ℂ)) 0 := by
      simpa using ((hasDerivAt_ofReal_id 0).const_mul (-Complex.I * (E : ℂ))).const_add
        (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ))
    have hexp := (hlin.cexp).mul_const (h (x 1))
    rw [hexp.deriv]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    dsimp only [kgModePhase]
    ring
  · rw [coordPartial_apply]
    have heq : (fun t : ℝ ↦ kgModePhase E k ℓ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 2) *
          h ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 2) 1)) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ) +
          (Complex.I * (ℓ : ℂ)) * (t : ℂ)) * h (x 1) := by
      funext t
      dsimp only [kgModePhase]
      congr 2
      · simp [EuclideanSpace.basisFun_apply]
        ring
      · simp [EuclideanSpace.basisFun_apply]
    rw [heq]
    have hlin : HasDerivAt
        (fun t : ℝ ↦ Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ) +
          (Complex.I * (ℓ : ℂ)) * (t : ℂ)) (Complex.I * (ℓ : ℂ)) 0 := by
      simpa using ((hasDerivAt_ofReal_id 0).const_mul (Complex.I * (ℓ : ℂ))).const_add
        (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ))
    have hexp := (hlin.cexp).mul_const (h (x 1))
    rw [hexp.deriv]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    dsimp only [kgModePhase]
    ring
  · rw [coordPartial_apply]
    have heq : (fun t : ℝ ↦ kgModePhase E k ℓ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 3) *
          h ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 3) 1)) =
        fun t : ℝ ↦ Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ) +
          (Complex.I * (k : ℂ)) * (t : ℂ)) * h (x 1) := by
      funext t
      dsimp only [kgModePhase]
      congr 2
      · simp [EuclideanSpace.basisFun_apply]
        ring
      · simp [EuclideanSpace.basisFun_apply]
    rw [heq]
    have hlin : HasDerivAt
        (fun t : ℝ ↦ Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ) +
          (Complex.I * (k : ℂ)) * (t : ℂ)) (Complex.I * (k : ℂ)) 0 := by
      simpa using ((hasDerivAt_ofReal_id 0).const_mul (Complex.I * (k : ℂ))).const_add
        (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ))
    have hexp := (hlin.cexp).mul_const (h (x 1))
    rw [hexp.deriv]
    simp only [Complex.ofReal_zero, mul_zero, add_zero]
    dsimp only [kgModePhase]
    ring

private lemma coordPartial_one_mode_mul {E k : ℝ} {ℓ : ℤ} (h : ℝ → ℂ) :
    coordPartial 1 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
      fun y ↦ kgModePhase E k ℓ y * deriv h (y 1) := by
  funext x
  rw [coordPartial_apply]
  have heq : (fun t : ℝ ↦ kgModePhase E k ℓ (x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1) *
        h ((x + t • EuclideanSpace.basisFun (Fin 4) ℝ 1) 1)) =
      fun t : ℝ ↦ kgModePhase E k ℓ x * h (t + x 1) := by
    funext t
    dsimp only [kgModePhase]
    congr 2
    · simp [EuclideanSpace.basisFun_apply]
    · simp [EuclideanSpace.basisFun_apply, add_comm]
  rw [heq, deriv_const_mul_field, deriv_comp_add_const, zero_add]

private lemma radial_pdm_second_deriv {g : ℝ → ℝ} {R : ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg_pos : 0 < g r) (hg : ContDiffAt ℝ 2 g r) (hR : ContDiffAt ℝ 2 R r) :
    let ψ : ℝ → ℂ := fun s ↦ R s / ((Real.sqrt s : ℝ) : ℂ)
    let F : ℝ → ℂ := fun s ↦ (kgMassShiftDeriv g s : ℂ)
    (r : ℂ)⁻¹ * (deriv (fun s : ℝ ↦ (s : ℂ) * (deriv ψ s - F s * ψ s)) r +
        F r * ((r : ℂ) * (deriv ψ r - F r * ψ r))) =
      (((Real.sqrt r : ℝ) : ℂ))⁻¹ *
        (deriv (deriv R) r + ((1 / 4 : ℝ) / r ^ 2 - kgEffPotentialM g r : ℝ) * R r) := by
  intro ψ F
  have hR_ev : ∀ᶠ s in 𝓝 r, DifferentiableAt ℝ R s :=
    hR.eventually_differentiableAt (by norm_num)
  have hpos_ev : ∀ᶠ s in 𝓝 r, 0 < s ∧ 0 < g s :=
    Filter.inter_mem (Ioi_mem_nhds hr) (hg.continuousAt.eventually (Ioi_mem_nhds hg_pos))
  have hsqrt_deriv (s : ℝ) (hs : 0 < s) :
      HasDerivAt (fun u : ℝ ↦ ((Real.sqrt u : ℝ) : ℂ))
        ((1 / (2 * Real.sqrt s) : ℝ) : ℂ) s :=
    (Real.hasDerivAt_sqrt hs.ne').ofReal_comp
  have hψ_deriv_ev : ∀ᶠ s in 𝓝 r,
      deriv ψ s = deriv R s / ((Real.sqrt s : ℝ) : ℂ) -
        R s / (2 * (s : ℂ) * ((Real.sqrt s : ℝ) : ℂ)) := by
    filter_upwards [hR_ev, hpos_ev] with s hRs ⟨hs, _⟩
    have hsq_ne : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hs)
    have hq := hRs.hasDerivAt.fun_div (hsqrt_deriv s hs) hsq_ne
    dsimp only [ψ]
    rw [hq.deriv]
    have hsq2 : ((Real.sqrt s : ℝ) : ℂ) ^ 2 = (s : ℂ) := by exact_mod_cast Real.sq_sqrt hs.le
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    push_cast
    field_simp [hsq_ne, hs_ne]
    rw [hsq2]
    ring
  have hev_inner : (fun s : ℝ ↦ (s : ℂ) * (deriv ψ s - F s * ψ s)) =ᶠ[𝓝 r]
      fun s : ℝ ↦ ((s : ℂ) * deriv R s - R s / 2 - (s : ℂ) * F s * R s) /
        ((Real.sqrt s : ℝ) : ℂ) := by
    filter_upwards [hψ_deriv_ev, hpos_ev] with s hds ⟨hs, _⟩
    have hsq_ne : ((Real.sqrt s : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hs)
    have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    rw [hds]
    dsimp only [ψ]
    field_simp [hsq_ne, hs_ne]
  have hg_d1 : DifferentiableAt ℝ g r := hg.differentiableAt (by norm_num)
  have hg_d2 : DifferentiableAt ℝ (deriv g) r := hg.differentiableAt_deriv_two
  have hR_d1 : DifferentiableAt ℝ R r := hR.differentiableAt (by norm_num)
  have hR_d2 : DifferentiableAt ℝ (deriv R) r := hR.differentiableAt_deriv_two
  have hF_deriv : HasDerivAt F
      ((((deriv (deriv g) r) * (4 * g r) - deriv g r * (4 * deriv g r)) /
        (4 * g r) ^ 2 : ℝ) : ℂ) r := by
    have hF_real : HasDerivAt (kgMassShiftDeriv g)
        ((deriv (deriv g) r * (4 * g r) - deriv g r * (4 * deriv g r)) / (4 * g r) ^ 2) r := by
      have h4g : HasDerivAt (fun s ↦ 4 * g s) (4 * deriv g r) r := hg_d1.hasDerivAt.const_mul 4
      rw [kgMassShiftDeriv_def]
      exact hg_d2.hasDerivAt.fun_div h4g (mul_ne_zero (by norm_num) hg_pos.ne')
    exact hF_real.ofReal_comp
  have hid_c : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := hasDerivAt_ofReal_id r
  have hnum_deriv : HasDerivAt
      (fun s : ℝ ↦ (s : ℂ) * deriv R s - R s / 2 - (s : ℂ) * F s * R s)
      ((1 * deriv R r + (r : ℂ) * deriv (deriv R) r) - deriv R r / 2 -
        ((1 * F r + (r : ℂ) * ((((deriv (deriv g) r) * (4 * g r) -
          deriv g r * (4 * deriv g r)) / (4 * g r) ^ 2 : ℝ) : ℂ)) * R r +
          (r : ℂ) * F r * deriv R r)) r :=
    ((hid_c.mul hR_d2.hasDerivAt).sub (hR_d1.hasDerivAt.div_const 2)).sub
      (((hid_c.mul hF_deriv).mul hR_d1.hasDerivAt))
  have hsqrt_ne : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr)
  have hquot_deriv := hnum_deriv.fun_div (hsqrt_deriv r hr) hsqrt_ne
  have houter := hquot_deriv.congr_of_eventuallyEq hev_inner
  rw [houter.deriv, hψ_deriv_ev.self_of_nhds]
  dsimp only [ψ, F]
  rw [kgEffPotentialM_apply, kgMassShiftDeriv_apply]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hg_ne : (g r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  have hsq2 : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by exact_mod_cast Real.sq_sqrt hr.le
  push_cast
  field_simp [hsqrt_ne, hr_ne, hg_ne]
  rw [hsq2]
  ring

/-- **Exact separation theorem (`e8` repaired ↔ `e11`–`e13`)**: under the cylindrical ansatz `Ψ`
(`e9`) and gauge potential `A_φ` (`e10`), the repaired 4D Klein-Gordon operator (`e8`) at `x`
with `0 < x 1` and `0 < g (x 1)` equals the phase-radial factor times the 1D radial ODE (`e11`).
-/
theorem kgOperatorE8Repaired_separatedAnsatz {α Ω δ m₀ e B₀ φB k E : ℝ} (hα : α ≠ 0)
    (ℓ : ℤ) {g S : ℝ → ℝ} {R : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hr : 0 < x 1) (hg_pos : 0 < g (x 1))
    (hg : ContDiffAt ℝ 2 g (x 1)) (hR : ContDiffAt ℝ 2 R (x 1)) :
    kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α B₀ φB) g S
        (kgSeparatedAnsatz E k ℓ R) x =
      Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ)) /
          ((Real.sqrt (x 1) : ℝ) : ℂ) *
        kgRadialODE α Ω δ m₀ e B₀ φB k E ℓ g S R (x 1) := by
  let ψ : ℝ → ℂ := fun r ↦ R r / ((Real.sqrt r : ℝ) : ℂ)
  let h1 : ℝ → ℂ := fun r ↦ (r : ℂ) * (deriv ψ r - (kgMassShiftDeriv g r : ℂ) * ψ r)
  let ft : ℝ → ℂ := fun r ↦ (-Complex.I * (E : ℂ)) * ψ r
  let fp : ℝ → ℂ := fun r ↦
    (Complex.I * (((ℓ : ℝ) - e * kgVectorPotential α B₀ φB r : ℝ) : ℂ)) * ψ r
  let fz : ℝ → ℂ := fun r ↦ (Complex.I * (k : ℂ)) * ψ r
  have hΨ_eq : kgSeparatedAnsatz E k ℓ R = fun y ↦ kgModePhase E k ℓ y * ψ (y 1) := rfl
  have hm0 : ∀ h : ℝ → ℂ, coordPartial 0 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
      fun y ↦ kgModePhase E k ℓ y * ((-Complex.I * (E : ℂ)) * h (y 1)) :=
    fun h ↦ (coordPartial_mode_mul h).1
  have hm2 : ∀ h : ℝ → ℂ, coordPartial 2 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
      fun y ↦ kgModePhase E k ℓ y * ((Complex.I * (ℓ : ℂ)) * h (y 1)) :=
    fun h ↦ (coordPartial_mode_mul h).2.1
  have hm3 : ∀ h : ℝ → ℂ, coordPartial 3 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
      fun y ↦ kgModePhase E k ℓ y * ((Complex.I * (k : ℂ)) * h (y 1)) :=
    fun h ↦ (coordPartial_mode_mul h).2.2
  have hcov2 : ∀ h : ℝ → ℂ,
      kgCovDeriv (kgVectorPotential α B₀ φB) g e 2 (fun y ↦ kgModePhase E k ℓ y * h (y 1)) =
        fun y ↦ kgModePhase E k ℓ y *
          ((Complex.I * (((ℓ : ℝ) - e * kgVectorPotential α B₀ φB (y 1) : ℝ) : ℂ)) * h (y 1)) := by
    intro h
    funext y
    rw [kgCovDeriv_two, hm2 h]
    push_cast
    ring
  have hrad_adj : kgRadialAdjointDeriv g (fun y ↦ kgModePhase E k ℓ y * ψ (y 1)) =
      fun y ↦ kgModePhase E k ℓ y * (deriv ψ (y 1) - (kgMassShiftDeriv g (y 1) : ℂ) * ψ (y 1)) := by
    funext y
    rw [kgRadialAdjointDeriv_apply, coordPartial_one_mode_mul]
    ring
  have hrad_mul : (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv g
        (fun z ↦ kgModePhase E k ℓ z * ψ (z 1)) y) =
      fun y ↦ kgModePhase E k ℓ y * h1 (y 1) := by
    funext y
    rw [hrad_adj]
    dsimp only [h1]
    ring
  have hrad_outer :
      kgCovDeriv (kgVectorPotential α B₀ φB) g e 1
          (fun y ↦ (y 1 : ℂ) * kgRadialAdjointDeriv g (kgSeparatedAnsatz E k ℓ R) y) x =
        kgModePhase E k ℓ x *
          (deriv (fun r : ℝ ↦ (r : ℂ) * (deriv ψ r - (kgMassShiftDeriv g r : ℂ) * ψ r)) (x 1) +
            (kgMassShiftDeriv g (x 1) : ℂ) *
              ((x 1 : ℂ) * (deriv ψ (x 1) - (kgMassShiftDeriv g (x 1) : ℂ) * ψ (x 1)))) := by
    rw [kgCovDeriv_one, hΨ_eq, hrad_mul, coordPartial_one_mode_mul h1, hrad_adj]
    dsimp only [h1]
    ring
  have h00_eq : coordPartial 0 (coordPartial 0 (fun y ↦ kgModePhase E k ℓ y * ψ (y 1))) x =
      kgModePhase E k ℓ x * ((-Complex.I * (E : ℂ)) * ft (x 1)) := by
    rw [hm0 ψ]
    exact congrArg (fun f ↦ f x) (hm0 ft)
  have h02_eq : coordPartial 0 (kgCovDeriv (kgVectorPotential α B₀ φB) g e 2
        (fun y ↦ kgModePhase E k ℓ y * ψ (y 1))) x =
      kgModePhase E k ℓ x * ((-Complex.I * (E : ℂ)) * fp (x 1)) := by
    rw [hcov2 ψ]
    exact congrArg (fun f ↦ f x) (hm0 fp)
  have h03_eq : coordPartial 0 (coordPartial 3 (fun y ↦ kgModePhase E k ℓ y * ψ (y 1))) x =
      kgModePhase E k ℓ x * ((-Complex.I * (E : ℂ)) * fz (x 1)) := by
    rw [hm3 ψ]
    exact congrArg (fun f ↦ f x) (hm0 fz)
  have h22_eq : kgCovDeriv (kgVectorPotential α B₀ φB) g e 2
        (kgCovDeriv (kgVectorPotential α B₀ φB) g e 2
          (fun y ↦ kgModePhase E k ℓ y * ψ (y 1))) x =
      kgModePhase E k ℓ x *
        ((Complex.I * (((ℓ : ℝ) - e * kgVectorPotential α B₀ φB (x 1) : ℝ) : ℂ)) * fp (x 1)) := by
    rw [hcov2 ψ]
    exact congrArg (fun f ↦ f x) (hcov2 fp)
  have h23_eq : kgCovDeriv (kgVectorPotential α B₀ φB) g e 2
        (coordPartial 3 (fun y ↦ kgModePhase E k ℓ y * ψ (y 1))) x =
      kgModePhase E k ℓ x *
        ((Complex.I * (((ℓ : ℝ) - e * kgVectorPotential α B₀ φB (x 1) : ℝ) : ℂ)) * fz (x 1)) := by
    rw [hm3 ψ]
    exact congrArg (fun f ↦ f x) (hcov2 fz)
  have h33_eq : coordPartial 3 (coordPartial 3 (fun y ↦ kgModePhase E k ℓ y * ψ (y 1))) x =
      kgModePhase E k ℓ x * ((Complex.I * (k : ℂ)) * fz (x 1)) := by
    rw [hm3 ψ]
    exact congrArg (fun f ↦ f x) (hm3 fz)
  rw [kgOperatorE8Repaired_apply, hrad_outer, hΨ_eq, h00_eq, h02_eq, h03_eq, h22_eq, h23_eq, h33_eq]
  dsimp only [ft, fp, fz]
  have hrad2 := radial_pdm_second_deriv hr hg_pos hg hR
  dsimp only [ψ] at hrad2 ⊢
  rw [mul_left_comm ((x 1 : ℂ)⁻¹) (kgModePhase E k ℓ x), hrad2]
  rw [kgRadialODE_apply, kgIrrationalL_def, kgMagGaugePhi_def, kgEffFreqSq_def,
    kgSpectralLambda_def, kgVectorPotential_apply]
  dsimp only [kgModePhase]
  have hsqrt_ne : ((Real.sqrt (x 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr)
  have hr_ne : (x 1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hα_c : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  push_cast
  field_simp [hsqrt_ne, hr_ne, hα_c]
  rw [show Complex.I ^ 2 = -1 from Complex.I_sq]
  ring

/-- Equivalence `(e8) = 0 ↔ (e11) = 0` for separated solutions `Ψ` on `0 < x 1`, `0 < g (x 1)`. -/
theorem kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff {α Ω δ m₀ e B₀ φB k E : ℝ}
    (hα : α ≠ 0) (ℓ : ℤ) {g S : ℝ → ℝ} {R : ℝ → ℂ} {x : EuclideanSpace ℝ (Fin 4)}
    (hr : 0 < x 1) (hg_pos : 0 < g (x 1))
    (hg : ContDiffAt ℝ 2 g (x 1)) (hR : ContDiffAt ℝ 2 R (x 1)) :
    kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α B₀ φB) g S
        (kgSeparatedAnsatz E k ℓ R) x = 0 ↔
      kgRadialODE α Ω δ m₀ e B₀ φB k E ℓ g S R (x 1) = 0 := by
  rw [kgOperatorE8Repaired_separatedAnsatz hα ℓ hr hg_pos hg hR, mul_eq_zero]
  have hfac :
      Complex.exp (Complex.I * (((ℓ : ℝ) * x 2 + k * x 3 - E * x 0 : ℝ) : ℂ)) /
        ((Real.sqrt (x 1) : ℝ) : ℂ) ≠ 0 :=
    div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hr))
  exact or_iff_right hfac

end Papers.arxiv_2211_00932
