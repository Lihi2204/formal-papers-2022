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

public import PaperLib.Analysis.SpecialFunctions.BiconfluentHeun
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2211_00932.KleinGordonSeparation

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Topology.Order.DenselyOrdered
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Appendix 6.1: Exact Kummer Solvability at `|ℒ̃| = 1/2` and Heun–Kummer Analysis

Formalization of Appendix 6.1 (`Ae1`–`Ae15`) of Omar Mustafa (`arXiv:2211.00932v2`,
`GodelPDM1.tex`, lines 522–607) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Reduced ODE (`Ae1`)**: `kgAppRadialODE`, `kgAppRadialODEReal`, and bridge
  `kgRadialODE_eq_kgAppRadialODE` from (`e11`)/(`e29`) at `|ℒ̃| = 1/2`.
* **Ansatz (`Ae2`) and reduction (`Ae3`–`Ae5`)**: exact identity `kgAppRadialODE_kgAppAnsatz`
  plus counterexamples witnessing typographical discrepancies in literal (`Ae4`) and (`Ae5`).
* **Kummer reduction (`Ae6`–`Ae10`)**: chain-rule reductions `kgAppOpFRepaired_comp_eta`,
  `kgAppOpGRepaired_comp_eta`, exact general Kummer solution `kgAppGeneralKummerSol` on
  `Complex.kummerM`, unconditional ODE solution `kgAppRadialODE_kgAppGeneralKummerSol`, and
  4D Klein-Gordon solution `kgOperatorE8Repaired_separatedAnsatz_kgAppGeneralKummerSol`.
* **Physical solution (`Ae11`), quantization (`Ae12`), and `L²((0, ∞))`**: `κ = 0` boundary
  selection, quantization iff, smoothness, decay at `∞`, `L²((0, ∞))` integrability, finite
  (nonzero for `n_r = 0, A ≠ 0`) amplitude at `0`, and nontriviality for all `n_r : ℕ`.
* **Heun–Kummer (`Ae14`, `Ae15`) and refutation of (`Ae13`) for `β' ≠ 0`**: recalls of
  `SpecialFunctions.biconfluentHeun_zero_zero`, even polynomial structure at `γ' = 4 n_r + 3`,
  and disproofs `not_ae13_relation_of_beta_ne_zero`, `not_ae13_relation_physical` with
  non-vacuity witness `not_ae13_relation_physical_nonvacuous`.

## Main definitions

* `Papers.arxiv_2211_00932.kgAppRadialODE`, `Papers.arxiv_2211_00932.kgAppRadialODEReal`,
  `Papers.arxiv_2211_00932.kgAppExpWeight`, `Papers.arxiv_2211_00932.kgAppShift`,
  `Papers.arxiv_2211_00932.kgAppEtaVar`, `Papers.arxiv_2211_00932.kgAppAnsatz`,
  `Papers.arxiv_2211_00932.kgAppOpFRepaired`, `Papers.arxiv_2211_00932.kgAppOpGRepaired`,
  `Papers.arxiv_2211_00932.kgAppOpFLiteral`, `Papers.arxiv_2211_00932.kgAppOpGLiteral`,
  `Papers.arxiv_2211_00932.kgAppKummerA1`, `Papers.arxiv_2211_00932.kgAppKummerA2`,
  `Papers.arxiv_2211_00932.kgAppOddKummerSol`, `Papers.arxiv_2211_00932.kgAppEvenKummerSol`,
  `Papers.arxiv_2211_00932.kgAppGeneralKummerSol`,
  `Papers.arxiv_2211_00932.kgAppKummerSolE11`,
  `Papers.arxiv_2211_00932.kgAppQuantizedLambda`.

## Main results

* `Papers.arxiv_2211_00932.kgRadialODE_eq_kgAppRadialODE`,
  `Papers.arxiv_2211_00932.kgAppRadialODE_kgAppAnsatz`,
  `Papers.arxiv_2211_00932.kgAppOpFLiteral_ne_repaired_on_exact_sol`,
  `Papers.arxiv_2211_00932.kgAppOpGLiteral_ne_repaired_on_exact_sol`,
  `Papers.arxiv_2211_00932.kgAppOpFRepaired_comp_eta`,
  `Papers.arxiv_2211_00932.kgAppOpGRepaired_comp_eta`,
  `Papers.arxiv_2211_00932.kgAppRadialODE_kgAppGeneralKummerSol`,
  `Papers.arxiv_2211_00932.kgOperatorE8Repaired_separatedAnsatz_kgAppGeneralKummerSol`,
  `Papers.arxiv_2211_00932.kgAppKummerA1_eq_neg_nat_iff`,
  `Papers.arxiv_2211_00932.kgAppQuantizedLambda_eq_e33`,
  `Papers.arxiv_2211_00932.kgOperatorE8Repaired_kgAppKummerSolE11_quantized`,
  `Papers.arxiv_2211_00932.kgAppKummerSolE11_quantized_integrableOn_sq`,
  `Papers.arxiv_2211_00932.kgAppKummerSolE11_quantized_tendsto_zero`,
  `Papers.arxiv_2211_00932.kgAppKummerSolE11_ground_at_zero_ne_zero`,
  `Papers.arxiv_2211_00932.heunB_zero_zero_eq_kummerM_ae14`,
  `Papers.arxiv_2211_00932.heunB_one_zero_eq_kummerM_ae15`,
  `Papers.arxiv_2211_00932.heunB_one_zero_quantized_even_poly`,
  `Papers.arxiv_2211_00932.not_ae13_relation_of_beta_ne_zero`,
  `Papers.arxiv_2211_00932.not_ae13_relation_physical`,
  `Papers.arxiv_2211_00932.not_ae13_relation_physical_nonvacuous`.

## References

* Omar Mustafa, *PDM Klein-Gordon particles in Som-Raychaudhuri cosmic string spacetime with
  space-like dislocation and a non-uniform magnetic field: spacetime associated degeneracies,
  vorticity-energy, and charge-energy correlations*, arXiv:2211.00932v2, Appendix 6.1
  (`Ae1`–`Ae15`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped Nat Topology

namespace Papers.arxiv_2211_00932

/-! ### 1. Reduced Radial ODE (`Ae1`) and Bridge from (`e11`)/(`e29`) -/

/-- Complex-valued Appendix 6.1 radial ODE operator (`Ae1`). -/
def kgAppRadialODE (omegaSq A_lin lamGrave : ℝ) (R : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv R) r + (((-omegaSq * r ^ 2 - 2 * A_lin * r + lamGrave : ℝ) : ℂ)) * R r

@[grind =]
theorem kgAppRadialODE_apply (omegaSq A_lin lamGrave : ℝ) (R : ℝ → ℂ) (r : ℝ) :
    kgAppRadialODE omegaSq A_lin lamGrave R r =
      deriv (deriv R) r + (((-omegaSq * r ^ 2 - 2 * A_lin * r + lamGrave : ℝ) : ℂ)) * R r := by
  rfl

/-- Real-valued Appendix 6.1 radial ODE operator (`Ae1`). -/
def kgAppRadialODEReal (omegaSq A_lin lamGrave : ℝ) (R : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv R) r + (-omegaSq * r ^ 2 - 2 * A_lin * r + lamGrave) * R r

@[grind =]
theorem kgAppRadialODEReal_apply (omegaSq A_lin lamGrave : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    kgAppRadialODEReal omegaSq A_lin lamGrave R r =
      deriv (deriv R) r + (-omegaSq * r ^ 2 - 2 * A_lin * r + lamGrave) * R r := by
  rfl

private lemma deriv_ofReal_comp_app (f : ℝ → ℝ) (r : ℝ) :
    deriv (fun s : ℝ ↦ (f s : ℂ)) r = ((deriv f r : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f r
  · exact (hf.hasDerivAt.ofReal_comp).deriv
  · have hnc : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ (f s : ℂ)) r := fun hc ↦ by
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hc.hasDerivAt
      have heq : (Complex.reCLM ∘ fun s : ℝ ↦ (f s : ℂ)) = f := funext fun s ↦ by simp
      exact hf (heq ▸ hre).differentiableAt
    rw [deriv_zero_of_not_differentiableAt hnc, deriv_zero_of_not_differentiableAt hf,
      Complex.ofReal_zero]

theorem kgAppRadialODE_ofReal (omegaSq A_lin lamGrave : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    kgAppRadialODE omegaSq A_lin lamGrave (fun s ↦ (R s : ℂ)) r =
      ((kgAppRadialODEReal omegaSq A_lin lamGrave R r : ℝ) : ℂ) := by
  have hd1 : deriv (fun s : ℝ ↦ (R s : ℂ)) = fun s : ℝ ↦ ((deriv R s : ℝ) : ℂ) :=
    funext (deriv_ofReal_comp_app R)
  rw [kgAppRadialODE_apply, kgAppRadialODEReal_apply, hd1, deriv_ofReal_comp_app (deriv R) r]
  push_cast; ring

theorem kgAppRadialODEReal_iff_complex (omegaSq A_lin lamGrave : ℝ) (R : ℝ → ℝ) (r : ℝ) :
    kgAppRadialODE omegaSq A_lin lamGrave (fun s ↦ (R s : ℂ)) r = 0 ↔
      kgAppRadialODEReal omegaSq A_lin lamGrave R r = 0 := by
  rw [kgAppRadialODE_ofReal, Complex.ofReal_eq_zero]

private lemma kgEffPotentialM_powerLaw_app {A_pdm υ r : ℝ} (hA : A_pdm ≠ 0) (hr : 0 < r) :
    kgEffPotentialM (fun s ↦ A_pdm * s ^ υ) r = υ ^ 2 / (16 * r ^ 2) := by
  have hr_ne : r ≠ 0 := hr.ne'
  have hd1_ev : ∀ᶠ s in 𝓝 r,
      deriv (fun t ↦ A_pdm * t ^ υ) s = A_pdm * (υ * s ^ (υ - 1)) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul A_pdm).deriv
  have hd2 : deriv (deriv (fun t ↦ A_pdm * t ^ υ)) r =
      A_pdm * (υ * ((υ - 1) * r ^ (υ - 1 - 1))) := by
    rw [Filter.EventuallyEq.deriv_eq hd1_ev]
    exact (((Real.hasDerivAt_rpow_const (Or.inl hr_ne)).const_mul υ).const_mul A_pdm).deriv
  have hrpow1 : r ^ (υ - 1) / r ^ υ = r⁻¹ := by
    rw [← Real.rpow_sub hr]; simp [Real.rpow_neg_one]
  have hrpow2 : r ^ (υ - 1 - 1) / r ^ υ = (r ^ 2)⁻¹ := by
    rw [← Real.rpow_sub hr, show υ - 1 - 1 - υ = -((2 : ℕ) : ℝ) by norm_num; ring,
      Real.rpow_neg hr.le, Real.rpow_natCast]
  rw [kgEffPotentialM_apply, hd1_ev.self_of_nhds, hd2]
  have h1 : A_pdm * (υ * r ^ (υ - 1)) / (A_pdm * r ^ υ) = υ * r⁻¹ := by
    rw [mul_div_mul_left _ _ hA, mul_div_assoc, hrpow1]
  have h2 : A_pdm * (υ * ((υ - 1) * r ^ (υ - 1 - 1))) / (A_pdm * r ^ υ) =
      υ * (υ - 1) * (r ^ 2)⁻¹ := by
    rw [mul_div_mul_left _ _ hA, ← mul_assoc, mul_div_assoc, hrpow2]
  have h3 : A_pdm * (υ * r ^ (υ - 1)) / (4 * r * (A_pdm * r ^ υ)) = υ / (4 * r ^ 2) := by
    rw [mul_comm (4 * r), ← div_div, h1]; field_simp [hr_ne]
  rw [h1, h2, h3]; field_simp [hr_ne]; ring

/-- Bridge from the Section 2 radial Klein-Gordon ODE (`e11`) with `B₀ = 0`, power-law PDM
`g(r) = A_pdm r^υ`, linear scalar potential `S(r) = κ r`, and `ℒ² + υ² / 16 = 1/4` (`|ℒ̃| = 1/2`)
to Appendix 6.1 equation (`Ae1`). -/
theorem kgRadialODE_eq_kgAppRadialODE {α Ω δ m₀ e φB k E A_pdm υ κ r : ℝ} (ℓ : ℤ)
    (hA : A_pdm ≠ 0) (hr : 0 < r)
    (hLtilde : kgIrrationalL α δ e φB k ℓ ^ 2 + υ ^ 2 / 16 = 1 / 4) (R : ℝ → ℂ) :
    kgRadialODE α Ω δ m₀ e 0 φB k E ℓ (fun s ↦ A_pdm * s ^ υ) (fun s ↦ κ * s) R r =
      kgAppRadialODE ((Ω * E) ^ 2 + κ ^ 2) (m₀ * κ)
        (E ^ 2 - 2 * Ω * E * kgIrrationalL α δ e φB k ℓ - (k ^ 2 + m₀ ^ 2)) R r := by
  rw [kgRadialODE_apply, kgAppRadialODE_apply, kgEffPotentialM_powerLaw_app hA hr,
    kgEffFreqSq_def, kgSpectralLambda_def]
  congr 1; congr 1; congr 1
  have hr_ne : r ≠ 0 := hr.ne'
  have hcent : -(kgIrrationalL α δ e φB k ℓ ^ 2 - 1 / 4) / r ^ 2 - υ ^ 2 / (16 * r ^ 2) = 0 := by
    field_simp [hr_ne]; linarith
  linarith

/-! ### 2. Ansatz (`Ae2`), Exact Reduction (`Ae3`–`Ae5`), and Literal Discrepancies -/

/-- Gaussian–linear exponential weight `exp(-|ω̃| r² / 2 - A r / |ω̃|)` in (`Ae2`). -/
def kgAppExpWeight (omegaAbs A_lin r : ℝ) : ℝ :=
  Real.exp (-(omegaAbs * r ^ 2 / 2) - A_lin * r / omegaAbs)

@[grind =]
theorem kgAppExpWeight_apply (omegaAbs A_lin r : ℝ) :
    kgAppExpWeight omegaAbs A_lin r =
      Real.exp (-(omegaAbs * r ^ 2 / 2) - A_lin * r / omegaAbs) := by rfl

/-- Radial shift parameter `Ã = A / ω̃²` in (`Ae2`). -/
def kgAppShift (omegaAbs A_lin : ℝ) : ℝ := A_lin / omegaAbs ^ 2

theorem kgAppShift_def (omegaAbs A_lin : ℝ) :
    kgAppShift omegaAbs A_lin = A_lin / omegaAbs ^ 2 := by rfl

/-- Kummer variable `η(r) = |ω̃| (r + Ã)²` introduced before (`Ae6`). -/
def kgAppEtaVar (omegaAbs A_lin r : ℝ) : ℝ :=
  omegaAbs * (r + kgAppShift omegaAbs A_lin) ^ 2

@[grind =]
theorem kgAppEtaVar_apply (omegaAbs A_lin r : ℝ) :
    kgAppEtaVar omegaAbs A_lin r = omegaAbs * (r + kgAppShift omegaAbs A_lin) ^ 2 := by rfl

/-- Appendix 6.1 radial ansatz (`Ae2`):
`R(r) = exp(-|ω̃| r²/2 - A r/|ω̃|) [C₁ (r + Ã) F(r) + C₂ G(r)]`. -/
def kgAppAnsatz (omegaAbs A_lin : ℝ) (C₁ C₂ : ℂ) (F G : ℝ → ℂ) (r : ℝ) : ℂ :=
  (kgAppExpWeight omegaAbs A_lin r : ℂ) *
    (C₁ * (((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * F r) + C₂ * G r)

@[grind =]
theorem kgAppAnsatz_apply (omegaAbs A_lin : ℝ) (C₁ C₂ : ℂ) (F G : ℝ → ℂ) (r : ℝ) :
    kgAppAnsatz omegaAbs A_lin C₁ C₂ F G r =
      (kgAppExpWeight omegaAbs A_lin r : ℂ) *
        (C₁ * (((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * F r) + C₂ * G r) := by rfl

/-- Repaired `F`-operator of (`Ae4`) with `(r + Ã)` restored on the zero-order term. -/
def kgAppOpFRepaired (omegaAbs A_lin lamGrave : ℝ) (F : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * deriv (deriv F) r +
    ((2 - 2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) ^ 2 : ℝ) : ℂ) * deriv F r +
    (((lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) *
      (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * F r

@[grind =]
theorem kgAppOpFRepaired_apply (omegaAbs A_lin lamGrave : ℝ) (F : ℝ → ℂ) (r : ℝ) :
    kgAppOpFRepaired omegaAbs A_lin lamGrave F r =
      ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * deriv (deriv F) r +
        ((2 - 2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) ^ 2 : ℝ) : ℂ) * deriv F r +
        (((lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) *
          (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * F r := by rfl

/-- Repaired `G`-operator of (`Ae5`) without the extraneous `(r + Ã)` in front of `∂_r²`. -/
def kgAppOpGRepaired (omegaAbs A_lin lamGrave : ℝ) (G : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv G) r -
    ((2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * deriv G r +
    ((lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 : ℝ) : ℂ) * G r

@[grind =]
theorem kgAppOpGRepaired_apply (omegaAbs A_lin lamGrave : ℝ) (G : ℝ → ℂ) (r : ℝ) :
    kgAppOpGRepaired omegaAbs A_lin lamGrave G r =
      deriv (deriv G) r -
        ((2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * deriv G r +
        ((lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 : ℝ) : ℂ) * G r := by rfl

/-- Literal typeset `F`-operator of (`Ae4`) (`GodelPDM1.tex`, line 540). -/
def kgAppOpFLiteral (omegaAbs A_lin lamGrave : ℝ) (F : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * deriv (deriv F) r -
    ((2 * omegaAbs * ((r + kgAppShift omegaAbs A_lin) ^ 2 - 1 / omegaAbs) : ℝ) : ℂ) *
      deriv F r +
    ((lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 : ℝ) : ℂ) * F r

@[grind =]
theorem kgAppOpFLiteral_apply (omegaAbs A_lin lamGrave : ℝ) (F : ℝ → ℂ) (r : ℝ) :
    kgAppOpFLiteral omegaAbs A_lin lamGrave F r =
      ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * deriv (deriv F) r -
        ((2 * omegaAbs * ((r + kgAppShift omegaAbs A_lin) ^ 2 - 1 / omegaAbs) : ℝ) : ℂ) *
          deriv F r +
        ((lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 : ℝ) : ℂ) * F r := by rfl

/-- Literal typeset `G`-operator of (`Ae5`) (`GodelPDM1.tex`, line 544). -/
def kgAppOpGLiteral (omegaAbs A_lin lamGrave : ℝ) (G : ℝ → ℂ) (r : ℝ) : ℂ :=
  ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * deriv (deriv G) r -
    ((2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * deriv G r +
    ((lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 : ℝ) : ℂ) * G r

@[grind =]
theorem kgAppOpGLiteral_apply (omegaAbs A_lin lamGrave : ℝ) (G : ℝ → ℂ) (r : ℝ) :
    kgAppOpGLiteral omegaAbs A_lin lamGrave G r =
      ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ) * deriv (deriv G) r -
        ((2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * deriv G r +
        ((lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 : ℝ) : ℂ) * G r := by rfl

private lemma hasDerivAt_kgAppExpWeight_complex {omegaAbs A_lin : ℝ} (hw : omegaAbs ≠ 0) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (kgAppExpWeight omegaAbs A_lin s : ℂ))
      (((-omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) *
        (kgAppExpWeight omegaAbs A_lin r : ℂ)) r := by
  have harg : HasDerivAt (fun s : ℝ ↦ -(omegaAbs * s ^ 2 / 2) - A_lin * s / omegaAbs)
      (-omegaAbs * (r + kgAppShift omegaAbs A_lin)) r := by
    have h2 := ((((hasDerivAt_pow 2 r).const_mul omegaAbs).div_const 2).fun_neg).fun_sub
      (((hasDerivAt_id' r).const_mul A_lin).div_const omegaAbs)
    convert h2 using 1
    rw [kgAppShift_def]; norm_num; field_simp [hw]; ring
  have hexp : HasDerivAt (fun s : ℝ ↦ kgAppExpWeight omegaAbs A_lin s)
      (kgAppExpWeight omegaAbs A_lin r * (-omegaAbs * (r + kgAppShift omegaAbs A_lin))) r := by
    simpa only [kgAppExpWeight_apply] using harg.exp
  convert hexp.ofReal_comp using 1
  push_cast; ring

private lemma hasDerivAt_rho_complex (omegaAbs A_lin r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ((s + kgAppShift omegaAbs A_lin : ℝ) : ℂ)) 1 r := by
  simpa using ((hasDerivAt_id r).add_const (kgAppShift omegaAbs A_lin)).ofReal_comp

private lemma deriv2_exp_mul {omegaAbs A_lin : ℝ} (hw : omegaAbs ≠ 0) {H : ℝ → ℂ} {r : ℝ}
    (hH : ContDiffAt ℝ 2 H r) :
    deriv (deriv (fun s : ℝ ↦ (kgAppExpWeight omegaAbs A_lin s : ℂ) * H s)) r =
      (kgAppExpWeight omegaAbs A_lin r : ℂ) *
        (deriv (deriv H) r -
          ((2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * deriv H r +
          ((omegaAbs ^ 2 * (r + kgAppShift omegaAbs A_lin) ^ 2 - omegaAbs : ℝ) : ℂ) * H r) := by
  have hd1_ev : ∀ᶠ s in 𝓝 r,
      deriv (fun t : ℝ ↦ (kgAppExpWeight omegaAbs A_lin t : ℂ) * H t) s =
        (kgAppExpWeight omegaAbs A_lin s : ℂ) *
          (deriv H s - ((omegaAbs * (s + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) * H s) := by
    filter_upwards [hH.eventually_differentiableAt (by norm_num)] with s hs
    have hp := (@hasDerivAt_kgAppExpWeight_complex omegaAbs A_lin hw s).fun_mul hs.hasDerivAt
    rw [hp.deriv]; push_cast; ring
  rw [Filter.EventuallyEq.deriv_eq hd1_ev]
  have hlin : HasDerivAt (fun s : ℝ ↦ ((omegaAbs * (s + kgAppShift omegaAbs A_lin) : ℝ) : ℂ))
      (omegaAbs : ℂ) r := by
    simpa using (((hasDerivAt_id r).add_const (kgAppShift omegaAbs A_lin)).const_mul
      omegaAbs).ofReal_comp
  have hinner := (hH.differentiableAt_deriv_two.hasDerivAt).fun_sub
    (hlin.fun_mul (hH.differentiableAt (by norm_num)).hasDerivAt)
  rw [((@hasDerivAt_kgAppExpWeight_complex omegaAbs A_lin hw r).fun_mul hinner).deriv]
  push_cast; ring

private lemma kgAppRadialODE_exp_mul {omegaAbs A_lin lamGrave : ℝ} (hw : omegaAbs ≠ 0)
    {H : ℝ → ℂ} {r : ℝ} (hH : ContDiffAt ℝ 2 H r) :
    kgAppRadialODE (omegaAbs ^ 2) A_lin lamGrave
        (fun s ↦ (kgAppExpWeight omegaAbs A_lin s : ℂ) * H s) r =
      (kgAppExpWeight omegaAbs A_lin r : ℂ) * kgAppOpGRepaired omegaAbs A_lin lamGrave H r := by
  rw [kgAppRadialODE_apply, deriv2_exp_mul hw hH, kgAppOpGRepaired_apply]
  have hquad :
      (omegaAbs ^ 2 * (r + kgAppShift omegaAbs A_lin) ^ 2 - omegaAbs) +
        (-(omegaAbs ^ 2) * r ^ 2 - 2 * A_lin * r + lamGrave) =
      lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 := by
    rw [kgAppShift_def]; field_simp [hw]; ring
  have hquadC :
      (((omegaAbs ^ 2 * (r + kgAppShift omegaAbs A_lin) ^ 2 - omegaAbs : ℝ) : ℂ) +
        ((-(omegaAbs ^ 2) * r ^ 2 - 2 * A_lin * r + lamGrave : ℝ) : ℂ)) =
      ((lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2 : ℝ) : ℂ) := by exact_mod_cast hquad
  linear_combination (kgAppExpWeight omegaAbs A_lin r : ℂ) * H r * hquadC

/-- Exact differential reduction (`Ae3`)–(`Ae5`) for the Appendix 6.1 ansatz (`Ae2`). -/
theorem kgAppRadialODE_kgAppAnsatz {omegaAbs A_lin lamGrave : ℝ} (hw : 0 < omegaAbs)
    (C₁ C₂ : ℂ) {F G : ℝ → ℂ} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F r) (hG : ContDiffAt ℝ 2 G r) :
    kgAppRadialODE (omegaAbs ^ 2) A_lin lamGrave (kgAppAnsatz omegaAbs A_lin C₁ C₂ F G) r =
      (kgAppExpWeight omegaAbs A_lin r : ℂ) *
        (C₁ * kgAppOpFRepaired omegaAbs A_lin lamGrave F r +
         C₂ * kgAppOpGRepaired omegaAbs A_lin lamGrave G r) := by
  let ρ : ℝ → ℂ := fun s ↦ ((s + kgAppShift omegaAbs A_lin : ℝ) : ℂ)
  let H : ℝ → ℂ := fun s ↦ C₁ * (ρ s * F s) + C₂ * G s
  have hρ_cd : ContDiff ℝ 2 ρ :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)
  have hH_cd : ContDiffAt ℝ 2 H r :=
    (contDiffAt_const.mul (hρ_cd.contDiffAt.mul hF)).add (contDiffAt_const.mul hG)
  have hEq : kgAppAnsatz omegaAbs A_lin C₁ C₂ F G =
      fun s ↦ (kgAppExpWeight omegaAbs A_lin s : ℂ) * H s := funext fun _ ↦ rfl
  rw [hEq, kgAppRadialODE_exp_mul hw.ne' hH_cd, kgAppOpGRepaired_apply]
  have hdH_ev : ∀ᶠ s in 𝓝 r,
      deriv H s = C₁ * (F s + ρ s * deriv F s) + C₂ * deriv G s := by
    filter_upwards [hF.eventually_differentiableAt (by norm_num),
      hG.eventually_differentiableAt (by norm_num)] with s hsF hsG
    have hρF := (hasDerivAt_rho_complex omegaAbs A_lin s).fun_mul hsF.hasDerivAt
    simpa [H, ρ] using ((hρF.const_mul C₁).fun_add (hsG.hasDerivAt.const_mul C₂)).deriv
  have hd2H_r : deriv (deriv H) r =
      C₁ * (2 * deriv F r + ρ r * deriv (deriv F) r) + C₂ * deriv (deriv G) r := by
    rw [Filter.EventuallyEq.deriv_eq hdH_ev]
    have hterm := (hF.differentiableAt (by norm_num)).hasDerivAt.fun_add
      ((hasDerivAt_rho_complex omegaAbs A_lin r).fun_mul hF.differentiableAt_deriv_two.hasDerivAt)
    rw [((hterm.const_mul C₁).fun_add
      (hG.differentiableAt_deriv_two.hasDerivAt.const_mul C₂)).deriv]
    ring
  rw [hdH_ev.self_of_nhds, hd2H_r, kgAppOpFRepaired_apply, kgAppOpGRepaired_apply]
  dsimp only [H, ρ]; push_cast; ring

/-- Counterexample witnessing literal (`Ae4`) (`GodelPDM1.tex`, line 540) disagrees with the exact
(`Ae1`) reduction on the `n_r = 1` polynomial eigenfunction `F(r) = 1 - (2/3) r²`. -/
theorem kgAppOpFLiteral_ne_repaired_on_exact_sol :
    let F : ℝ → ℂ := fun s ↦ 1 - (2 / 3 : ℂ) * (s : ℂ) ^ 2
    (∀ r : ℝ, kgAppRadialODE (1 ^ 2) 0 7 (kgAppAnsatz 1 0 1 0 F 0) r = 0) ∧
    (∀ r : ℝ, kgAppOpFRepaired 1 0 7 F r = 0) ∧
    kgAppOpFLiteral 1 0 7 F 0 = 4 ∧
    kgAppOpFLiteral 1 0 7 F 0 ≠ 0 := by
  intro F
  have hF_real : F = fun s : ℝ ↦ ((1 - (2 / 3 : ℝ) * s ^ 2 : ℝ) : ℂ) :=
    funext fun s ↦ by dsimp only [F]; push_cast; ring
  have hd1 : ∀ s : ℝ, deriv F s = -(4 / 3 : ℂ) * (s : ℂ) := fun s ↦ by
    rw [hF_real]
    have hr := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).const_mul (2 / 3 : ℝ))
    rw [hr.ofReal_comp.deriv]; norm_num; ring
  have hd2 : ∀ s : ℝ, deriv (deriv F) s = -(4 / 3 : ℂ) := fun s ↦ by
    rw [funext hd1]
    have hr : HasDerivAt (fun t : ℝ ↦ -(4 / 3 : ℂ) * (t : ℂ)) (-(4 / 3 : ℂ)) s := by
      have h := ((hasDerivAt_id' s).const_mul (-(4 / 3 : ℝ))).ofReal_comp
      convert h using 1
      · funext t; push_cast; ring
      · push_cast; ring
    exact hr.deriv
  have hRep : ∀ r : ℝ, kgAppOpFRepaired 1 0 7 F r = 0 := fun r ↦ by
    rw [kgAppOpFRepaired_apply, kgAppShift_def, hd1 r, hd2 r]; dsimp only [F]; push_cast; ring
  have hFcd : ContDiff ℝ 2 F := by
    rw [hF_real]
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  refine ⟨fun r ↦ ?_, hRep, ?_, ?_⟩
  · have h0 : ContDiffAt ℝ 2 (0 : ℝ → ℂ) r := contDiffAt_const (c := (0 : ℂ))
    rw [kgAppRadialODE_kgAppAnsatz (by norm_num) 1 0 hFcd.contDiffAt h0, hRep r]; simp
  · rw [kgAppOpFLiteral_apply, kgAppShift_def, hd1 0, hd2 0]; dsimp only [F]; norm_num
  · rw [kgAppOpFLiteral_apply, kgAppShift_def, hd1 0, hd2 0]; dsimp only [F]; norm_num

/-- Counterexample witnessing literal (`Ae5`) (`GodelPDM1.tex`, line 544) disagrees with the exact
(`Ae1`) reduction on the exact even polynomial eigenfunction `G(r) = 1 - 2 r²`. -/
theorem kgAppOpGLiteral_ne_repaired_on_exact_sol :
    let G : ℝ → ℂ := fun s ↦ 1 - 2 * (s : ℂ) ^ 2
    (∀ r : ℝ, kgAppRadialODE (1 ^ 2) 0 5 (kgAppAnsatz 1 0 0 1 0 G) r = 0) ∧
    (∀ r : ℝ, kgAppOpGRepaired 1 0 5 G r = 0) ∧
    kgAppOpGLiteral 1 0 5 G 0 = 4 ∧
    kgAppOpGLiteral 1 0 5 G 0 ≠ 0 := by
  intro G
  have hG_real : G = fun s : ℝ ↦ ((1 - 2 * s ^ 2 : ℝ) : ℂ) :=
    funext fun s ↦ by dsimp only [G]; push_cast; ring
  have hd1 : ∀ s : ℝ, deriv G s = -4 * (s : ℂ) := fun s ↦ by
    rw [hG_real]
    have hr := (hasDerivAt_const s (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 s).const_mul (2 : ℝ))
    rw [hr.ofReal_comp.deriv]; norm_num; ring
  have hd2 : ∀ s : ℝ, deriv (deriv G) s = -4 := fun s ↦ by
    rw [funext hd1]
    have hr : HasDerivAt (fun t : ℝ ↦ -4 * (t : ℂ)) (-4 : ℂ) s := by
      have h := ((hasDerivAt_id' s).const_mul (-4 : ℝ)).ofReal_comp
      convert h using 1
      · funext t; push_cast; ring
      · push_cast; ring
    exact hr.deriv
  have hRep : ∀ r : ℝ, kgAppOpGRepaired 1 0 5 G r = 0 := fun r ↦ by
    rw [kgAppOpGRepaired_apply, kgAppShift_def, hd1 r, hd2 r]; dsimp only [G]; push_cast; ring
  have hGcd : ContDiff ℝ 2 G := by
    rw [hG_real]
    exact Complex.ofRealCLM.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  refine ⟨fun r ↦ ?_, hRep, ?_, ?_⟩
  · have h0 : ContDiffAt ℝ 2 (0 : ℝ → ℂ) r := contDiffAt_const (c := (0 : ℂ))
    rw [kgAppRadialODE_kgAppAnsatz (by norm_num) 0 1 h0 hGcd.contDiffAt, hRep r]; simp
  · rw [kgAppOpGLiteral_apply, kgAppShift_def, hd1 0, hd2 0]; dsimp only [G]; norm_num
  · rw [kgAppOpGLiteral_apply, kgAppShift_def, hd1 0, hd2 0]; dsimp only [G]; norm_num

/-! ### 3. Kummer Variable Reduction (`Ae6`–`Ae7`) and General Solutions (`Ae8`–`Ae10`) -/

/-- First Kummer parameter `a₁ = -(λ̀ - 3|ω̃| + A²/ω̃²) / (4|ω̃|)` in (`Ae6`)/(`Ae8`). -/
def kgAppKummerA1 (omegaAbs A_lin lamGrave : ℝ) : ℂ :=
  -(((lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) / (4 * omegaAbs) : ℝ) : ℂ)

theorem kgAppKummerA1_def (omegaAbs A_lin lamGrave : ℝ) :
    kgAppKummerA1 omegaAbs A_lin lamGrave =
      -(((lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) / (4 * omegaAbs) : ℝ) : ℂ) := by
  rfl

/-- Second Kummer parameter `a₂ = -(λ̀ - |ω̃| + A²/ω̃²) / (4|ω̃|)` in (`Ae7`)/(`Ae9`). -/
def kgAppKummerA2 (omegaAbs A_lin lamGrave : ℝ) : ℂ :=
  -(((lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) / (4 * omegaAbs) : ℝ) : ℂ)

theorem kgAppKummerA2_def (omegaAbs A_lin lamGrave : ℝ) :
    kgAppKummerA2 omegaAbs A_lin lamGrave =
      -(((lamGrave - omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) / (4 * omegaAbs) : ℝ) : ℂ) := by
  rfl

private lemma hasDerivAt_eta_real (omegaAbs A_lin r : ℝ) :
    HasDerivAt (kgAppEtaVar omegaAbs A_lin)
      (2 * omegaAbs * (r + kgAppShift omegaAbs A_lin)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (s + kgAppShift omegaAbs A_lin) ^ 2)
      (2 * (r + kgAppShift omegaAbs A_lin)) r := by
    simpa using ((hasDerivAt_id' r).add_const (kgAppShift omegaAbs A_lin)).fun_pow 2
  exact (h1.const_mul omegaAbs).congr_deriv (by ring)

private lemma deriv_comp_eta {omegaAbs A_lin : ℝ} {H : ℂ → ℂ} (hH : Differentiable ℂ H) (s : ℝ) :
    deriv (fun t : ℝ ↦ H ((kgAppEtaVar omegaAbs A_lin t : ℝ) : ℂ)) s =
      deriv H ((kgAppEtaVar omegaAbs A_lin s : ℝ) : ℂ) *
        ((2 * omegaAbs * (s + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) := by
  have h1 := ((hH ((kgAppEtaVar omegaAbs A_lin s : ℝ) : ℂ)).hasDerivAt.comp_ofReal).scomp s
    (hasDerivAt_eta_real omegaAbs A_lin s)
  rw [show (fun t : ℝ ↦ H ((kgAppEtaVar omegaAbs A_lin t : ℝ) : ℂ)) =
      (fun y : ℝ ↦ H (y : ℂ)) ∘ kgAppEtaVar omegaAbs A_lin from rfl, h1.deriv, Complex.real_smul]
  ring

private lemma deriv2_comp_eta {omegaAbs A_lin : ℝ} {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    {r : ℝ} (hdH : DifferentiableAt ℂ (deriv H) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)) :
    deriv (deriv (fun t : ℝ ↦ H ((kgAppEtaVar omegaAbs A_lin t : ℝ) : ℂ))) r =
      ((4 * omegaAbs : ℝ) : ℂ) * ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ) *
          deriv (deriv H) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ) +
        ((2 * omegaAbs : ℝ) : ℂ) * deriv H ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ) := by
  rw [funext (deriv_comp_eta hH)]
  have h1 : HasDerivAt (fun s : ℝ ↦ deriv H ((kgAppEtaVar omegaAbs A_lin s : ℝ) : ℂ))
      (((2 * omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) *
        deriv (deriv H) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)) r := by
    have hs := (hdH.hasDerivAt.comp_ofReal).scomp r (hasDerivAt_eta_real omegaAbs A_lin r)
    simpa [Function.comp_def, Complex.real_smul] using hs
  have h2 : HasDerivAt (fun s : ℝ ↦ ((2 * omegaAbs * (s + kgAppShift omegaAbs A_lin) : ℝ) : ℂ))
      ((2 * omegaAbs : ℝ) : ℂ) r := by
    simpa using (((hasDerivAt_id r).add_const (kgAppShift omegaAbs A_lin)).const_mul
      (2 * omegaAbs)).ofReal_comp
  rw [(h1.fun_mul h2).deriv, kgAppEtaVar_apply]; push_cast; ring

/-- Chain-rule reduction (`Ae6`) of the repaired `F`-operator under `η = |ω̃| (r + Ã)²`. -/
theorem kgAppOpFRepaired_comp_eta {omegaAbs A_lin lamGrave : ℝ} (hw : 0 < omegaAbs)
    {Ftilde : ℂ → ℂ} (hF : Differentiable ℂ Ftilde) {r : ℝ}
    (hdF : DifferentiableAt ℂ (deriv Ftilde) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)) :
    let η : ℂ := ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)
    kgAppOpFRepaired omegaAbs A_lin lamGrave
        (fun s ↦ Ftilde ((kgAppEtaVar omegaAbs A_lin s : ℝ) : ℂ)) r =
      ((4 * omegaAbs * (r + kgAppShift omegaAbs A_lin) : ℝ) : ℂ) *
        (η * deriv (deriv Ftilde) η + (3 / 2 - η) * deriv Ftilde η -
          kgAppKummerA1 omegaAbs A_lin lamGrave * Ftilde η) := by
  intro η
  rw [kgAppOpFRepaired_apply, deriv_comp_eta hF r, deriv2_comp_eta hF hdF, kgAppKummerA1_def]
  dsimp only [η]; rw [kgAppEtaVar_apply]
  have hw_c : (omegaAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  push_cast; field_simp [hw_c]; ring

/-- Chain-rule reduction (`Ae7`) of the repaired `G`-operator under `η = |ω̃| (r + Ã)²`. -/
theorem kgAppOpGRepaired_comp_eta {omegaAbs A_lin lamGrave : ℝ} (hw : 0 < omegaAbs)
    {Gtilde : ℂ → ℂ} (hG : Differentiable ℂ Gtilde) {r : ℝ}
    (hdG : DifferentiableAt ℂ (deriv Gtilde) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)) :
    let η : ℂ := ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)
    kgAppOpGRepaired omegaAbs A_lin lamGrave
        (fun s ↦ Gtilde ((kgAppEtaVar omegaAbs A_lin s : ℝ) : ℂ)) r =
      ((4 * omegaAbs : ℝ) : ℂ) *
        (η * deriv (deriv Gtilde) η + (1 / 2 - η) * deriv Gtilde η -
          kgAppKummerA2 omegaAbs A_lin lamGrave * Gtilde η) := by
  intro η
  rw [kgAppOpGRepaired_apply, deriv_comp_eta hG r, deriv2_comp_eta hG hdG, kgAppKummerA2_def]
  dsimp only [η]; rw [kgAppEtaVar_apply]
  have hw_c : (omegaAbs : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  push_cast; field_simp [hw_c]; ring

/-- First Kummer factor `F(r) = ₁F₁(a₁; 3/2; |ω̃|(r + Ã)²)` (`Ae8`). -/
def kgAppOddKummerSol (omegaAbs A_lin lamGrave : ℝ) (r : ℝ) : ℂ :=
  Complex.kummerM (kgAppKummerA1 omegaAbs A_lin lamGrave) (3 / 2)
    ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)

@[grind =]
theorem kgAppOddKummerSol_apply (omegaAbs A_lin lamGrave : ℝ) (r : ℝ) :
    kgAppOddKummerSol omegaAbs A_lin lamGrave r =
      Complex.kummerM (kgAppKummerA1 omegaAbs A_lin lamGrave) (3 / 2)
        ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ) := by rfl

/-- Second Kummer factor `G(r) = ₁F₁(a₂; 1/2; |ω̃|(r + Ã)²)` (`Ae9`). -/
def kgAppEvenKummerSol (omegaAbs A_lin lamGrave : ℝ) (r : ℝ) : ℂ :=
  Complex.kummerM (kgAppKummerA2 omegaAbs A_lin lamGrave) (1 / 2)
    ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)

@[grind =]
theorem kgAppEvenKummerSol_apply (omegaAbs A_lin lamGrave : ℝ) (r : ℝ) :
    kgAppEvenKummerSol omegaAbs A_lin lamGrave r =
      Complex.kummerM (kgAppKummerA2 omegaAbs A_lin lamGrave) (1 / 2)
        ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ) := by rfl

/-- General Kummer radial solution (`Ae10`) of Appendix 6.1. -/
def kgAppGeneralKummerSol (omegaAbs A_lin lamGrave : ℝ) (C₁ C₂ : ℂ) (r : ℝ) : ℂ :=
  kgAppAnsatz omegaAbs A_lin C₁ C₂
    (kgAppOddKummerSol omegaAbs A_lin lamGrave)
    (kgAppEvenKummerSol omegaAbs A_lin lamGrave) r

@[grind =]
theorem kgAppGeneralKummerSol_apply (omegaAbs A_lin lamGrave : ℝ) (C₁ C₂ : ℂ) (r : ℝ) :
    kgAppGeneralKummerSol omegaAbs A_lin lamGrave C₁ C₂ r =
      kgAppAnsatz omegaAbs A_lin C₁ C₂
        (kgAppOddKummerSol omegaAbs A_lin lamGrave)
        (kgAppEvenKummerSol omegaAbs A_lin lamGrave) r := by rfl

private lemma pos_ofReal_add_nat_ne_zero {x : ℝ} (hx : 0 < x) (n : ℕ) :
    (x : ℂ) + (n : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma three_halves_add_nat_ne_zero (n : ℕ) : (3 / 2 : ℂ) + (n : ℂ) ≠ 0 := by
  simpa using pos_ofReal_add_nat_ne_zero (by norm_num : (0 : ℝ) < 3 / 2) n

private lemma one_half_add_nat_ne_zero (n : ℕ) : (1 / 2 : ℂ) + (n : ℂ) ≠ 0 := by
  simpa using pos_ofReal_add_nat_ne_zero (by norm_num : (0 : ℝ) < 1 / 2) n

private lemma contDiff_kummerM_comp_eta (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + (n : ℂ) ≠ 0)
    (omegaAbs A_lin : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (fun r : ℝ ↦ Complex.kummerM a b ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)) := by
  have hcdC : ContDiff ℂ (⊤ : ℕ∞) (Complex.kummerM a b) :=
    contDiffOn_univ.mp (Complex.analyticOnNhd_kummerM a hb).contDiffOn_of_completeSpace
  have heta : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_const.mul ((contDiff_id.add contDiff_const).pow 2))
  exact (hcdC.restrict_scalars ℝ).comp heta

/-- Smoothness (`C^∞`) of the general Kummer solution (`Ae10`) on all of `ℝ`. -/
theorem contDiff_kgAppGeneralKummerSol (omegaAbs A_lin lamGrave : ℝ) (C₁ C₂ : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (kgAppGeneralKummerSol omegaAbs A_lin lamGrave C₁ C₂) := by
  have hexp : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ (kgAppExpWeight omegaAbs A_lin r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      ((((contDiff_const.mul (contDiff_id.pow 2)).div_const 2).neg.sub
        ((contDiff_const.mul contDiff_id).div_const omegaAbs)).exp)
  have hρ : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_id.add contDiff_const)
  have hF : ContDiff ℝ (⊤ : ℕ∞) (kgAppOddKummerSol omegaAbs A_lin lamGrave) :=
    contDiff_kummerM_comp_eta _ three_halves_add_nat_ne_zero omegaAbs A_lin
  have hG : ContDiff ℝ (⊤ : ℕ∞) (kgAppEvenKummerSol omegaAbs A_lin lamGrave) :=
    contDiff_kummerM_comp_eta _ one_half_add_nat_ne_zero omegaAbs A_lin
  exact hexp.mul ((contDiff_const.mul (hρ.mul hF)).add (contDiff_const.mul hG))

/-- Unconditional exact solvability of (`Ae1`) by (`Ae10`) on all of `ℝ`. -/
theorem kgAppRadialODE_kgAppGeneralKummerSol {omegaAbs : ℝ} (hw : 0 < omegaAbs)
    (A_lin lamGrave : ℝ) (C₁ C₂ : ℂ) (r : ℝ) :
    kgAppRadialODE (omegaAbs ^ 2) A_lin lamGrave
      (kgAppGeneralKummerSol omegaAbs A_lin lamGrave C₁ C₂) r = 0 := by
  have hF_an := Complex.analyticOnNhd_kummerM (kgAppKummerA1 omegaAbs A_lin lamGrave)
    three_halves_add_nat_ne_zero
  have hG_an := Complex.analyticOnNhd_kummerM (kgAppKummerA2 omegaAbs A_lin lamGrave)
    one_half_add_nat_ne_zero
  have hF_cd : ContDiffAt ℝ 2 (kgAppOddKummerSol omegaAbs A_lin lamGrave) r :=
    (contDiff_kummerM_comp_eta _ three_halves_add_nat_ne_zero omegaAbs A_lin).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hG_cd : ContDiffAt ℝ 2 (kgAppEvenKummerSol omegaAbs A_lin lamGrave) r :=
    (contDiff_kummerM_comp_eta _ one_half_add_nat_ne_zero omegaAbs A_lin).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hgen : kgAppGeneralKummerSol omegaAbs A_lin lamGrave C₁ C₂ =
      kgAppAnsatz omegaAbs A_lin C₁ C₂ (kgAppOddKummerSol omegaAbs A_lin lamGrave)
        (kgAppEvenKummerSol omegaAbs A_lin lamGrave) := rfl
  rw [hgen, kgAppRadialODE_kgAppAnsatz hw C₁ C₂ hF_cd hG_cd]
  have hF_zero : kgAppOpFRepaired omegaAbs A_lin lamGrave
      (kgAppOddKummerSol omegaAbs A_lin lamGrave) r = 0 := by
    rw [show kgAppOddKummerSol omegaAbs A_lin lamGrave = fun s ↦
        Complex.kummerM (kgAppKummerA1 omegaAbs A_lin lamGrave) (3 / 2)
          ((kgAppEtaVar omegaAbs A_lin s : ℝ) : ℂ) from rfl,
      kgAppOpFRepaired_comp_eta hw (fun z ↦ (hF_an z (Set.mem_univ z)).differentiableAt)
        (hF_an.deriv _ (Set.mem_univ _)).differentiableAt,
      Complex.kummerM_ode _ three_halves_add_nat_ne_zero]; ring
  have hG_zero : kgAppOpGRepaired omegaAbs A_lin lamGrave
      (kgAppEvenKummerSol omegaAbs A_lin lamGrave) r = 0 := by
    rw [show kgAppEvenKummerSol omegaAbs A_lin lamGrave = fun s ↦
        Complex.kummerM (kgAppKummerA2 omegaAbs A_lin lamGrave) (1 / 2)
          ((kgAppEtaVar omegaAbs A_lin s : ℝ) : ℂ) from rfl,
      kgAppOpGRepaired_comp_eta hw (fun z ↦ (hG_an z (Set.mem_univ z)).differentiableAt)
        (hG_an.deriv _ (Set.mem_univ _)).differentiableAt,
      Complex.kummerM_ode _ one_half_add_nat_ne_zero]; ring
  rw [hF_zero, hG_zero]; ring

/-- Full 4D separated Klein-Gordon solution theorem at `|ℒ̃| = 1/2`. -/
theorem kgOperatorE8Repaired_separatedAnsatz_kgAppGeneralKummerSol
    {α Ω δ m₀ e φB k E A_pdm υ κ omegaAbs : ℝ} (ℓ : ℤ)
    (hα : α ≠ 0) (hA : 0 < A_pdm) (hw : 0 < omegaAbs)
    (hw_sq : omegaAbs ^ 2 = (Ω * E) ^ 2 + κ ^ 2)
    (hLtilde : kgIrrationalL α δ e φB k ℓ ^ 2 + υ ^ 2 / 16 = 1 / 4)
    (C₁ C₂ : ℂ) {x : EuclideanSpace ℝ (Fin 4)} (hr : 0 < x 1) :
    let lamGrave : ℝ :=
      E ^ 2 - 2 * Ω * E * kgIrrationalL α δ e φB k ℓ - (k ^ 2 + m₀ ^ 2)
    kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α 0 φB)
      (fun s ↦ A_pdm * s ^ υ) (fun s ↦ κ * s)
      (kgSeparatedAnsatz E k ℓ (kgAppGeneralKummerSol omegaAbs (m₀ * κ) lamGrave C₁ C₂)) x = 0 := by
  intro lamGrave
  have hg_pos : 0 < A_pdm * (x 1) ^ υ := mul_pos hA (Real.rpow_pos_of_pos hr υ)
  have hg_cd : ContDiffAt ℝ 2 (fun s : ℝ ↦ A_pdm * s ^ υ) (x 1) :=
    contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hr.ne')
  have hR_cd : ContDiffAt ℝ 2 (kgAppGeneralKummerSol omegaAbs (m₀ * κ) lamGrave C₁ C₂) (x 1) :=
    (contDiff_kgAppGeneralKummerSol omegaAbs (m₀ * κ) lamGrave C₁ C₂).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [kgOperatorE8Repaired_separatedAnsatz_eq_zero_iff hα ℓ hr hg_pos hg_cd hR_cd,
    kgRadialODE_eq_kgAppRadialODE ℓ hA.ne' hr hLtilde, ← hw_sq]
  exact kgAppRadialODE_kgAppGeneralKummerSol hw (m₀ * κ) lamGrave C₁ C₂ (x 1)

/-! ### 4. Physical Solution (`Ae11`), Quantization (`Ae12`), and `L²((0, ∞))` Admissibility -/

/-- Physical Appendix 6.1 Kummer radial solution (`Ae11`) obtained by setting `C₂ = 0`. -/
def kgAppKummerSolE11 (omegaAbs A_lin lamGrave : ℝ) (C : ℂ) (r : ℝ) : ℂ :=
  kgAppGeneralKummerSol omegaAbs A_lin lamGrave C 0 r

@[grind =]
theorem kgAppKummerSolE11_apply (omegaAbs A_lin lamGrave : ℝ) (C : ℂ) (r : ℝ) :
    kgAppKummerSolE11 omegaAbs A_lin lamGrave C r =
      kgAppGeneralKummerSol omegaAbs A_lin lamGrave C 0 r := by rfl

/-- Pure harmonic oscillator boundary value (`κ = 0`, i.e., `A = 0`): `R(0) = C₂` (`L576`). -/
theorem kgAppGeneralKummerSol_zero_of_A_lin_zero (omegaAbs lamGrave : ℝ) (C₁ C₂ : ℂ) :
    kgAppGeneralKummerSol omegaAbs 0 lamGrave C₁ C₂ 0 = C₂ := by
  simp [kgAppGeneralKummerSol_apply, kgAppAnsatz_apply, kgAppExpWeight_apply, kgAppShift_def,
    kgAppOddKummerSol_apply, kgAppEvenKummerSol_apply, kgAppEtaVar_apply,
    Complex.kummerM_zero_right]

/-- Pure harmonic oscillator boundary selection (`L576`): `R(0) = 0 ↔ C₂ = 0` at `A = 0`. -/
theorem kgAppGeneralKummerSol_zero_eq_zero_iff (omegaAbs lamGrave : ℝ) (C₁ C₂ : ℂ) :
    kgAppGeneralKummerSol omegaAbs 0 lamGrave C₁ C₂ 0 = 0 ↔ C₂ = 0 := by
  rw [kgAppGeneralKummerSol_zero_of_A_lin_zero]

/-- Quantized spectral parameter (`Ae12`): `λ̀(n_r) = 2 |ω̃| (2 n_r + 3/2) - A² / ω̃²`. -/
def kgAppQuantizedLambda (omegaAbs A_lin : ℝ) (n_r : ℕ) : ℝ :=
  2 * omegaAbs * (2 * (n_r : ℝ) + 3 / 2) - A_lin ^ 2 / omegaAbs ^ 2

theorem kgAppQuantizedLambda_def (omegaAbs A_lin : ℝ) (n_r : ℕ) :
    kgAppQuantizedLambda omegaAbs A_lin n_r =
      2 * omegaAbs * (2 * (n_r : ℝ) + 3 / 2) - A_lin ^ 2 / omegaAbs ^ 2 := by rfl

/-- Quantization equivalence (`Ae12`): `a₁ = -n_r ↔ λ̀ = 2 |ω̃| (2 n_r + 3/2) - A² / ω̃²`. -/
theorem kgAppKummerA1_eq_neg_nat_iff {omegaAbs : ℝ} (hw : 0 < omegaAbs) (A_lin lamGrave : ℝ)
    (n_r : ℕ) :
    kgAppKummerA1 omegaAbs A_lin lamGrave = -(n_r : ℂ) ↔
      lamGrave = kgAppQuantizedLambda omegaAbs A_lin n_r := by
  rw [kgAppKummerA1_def, kgAppQuantizedLambda_def]
  have hcast :
      -(((lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) / (4 * omegaAbs) : ℝ) : ℂ) =
        -(n_r : ℂ) ↔
      (lamGrave - 3 * omegaAbs + A_lin ^ 2 / omegaAbs ^ 2) / (4 * omegaAbs) = (n_r : ℝ) := by
    rw [neg_inj]; exact_mod_cast Iff.rfl
  rw [hcast, div_eq_iff (by positivity : (4 * omegaAbs : ℝ) ≠ 0)]
  constructor <;> intro h <;> linarith

/-- Exact match between (`Ae12`) and (`e33`) at `|ℒ̃| = 1/2` (`GodelPDM1.tex`, line 590). -/
theorem kgAppQuantizedLambda_eq_e33 (omegaAbs A_lin : ℝ) (n_r : ℕ) (hw : omegaAbs ≠ 0) :
    kgAppQuantizedLambda omegaAbs A_lin n_r =
      2 * omegaAbs * (2 * (n_r : ℝ) + (1 / 2 : ℝ) + 1) -
        (2 * A_lin) ^ 2 / (4 * omegaAbs ^ 2) := by
  rw [kgAppQuantizedLambda_def]
  have hfrac : (2 * A_lin) ^ 2 / (4 * omegaAbs ^ 2) = A_lin ^ 2 / omegaAbs ^ 2 := by
    field_simp [hw]; ring
  rw [hfrac]; ring

private lemma kummerM_neg_nat_eq_sum (n : ℕ) (b z : ℂ) :
    Complex.kummerM (-(n : ℂ)) b z =
      ∑ k ∈ Finset.range (n + 1),
        (ascPochhammer ℂ k).eval (-(n : ℂ)) /
          ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) * z ^ k := by
  have hzero_tail : ∀ k ∉ Finset.range (n + 1),
      (ascPochhammer ℂ k).eval (-(n : ℂ)) /
        ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) * z ^ k = 0 := fun k hk ↦ by
    have hgt : n < k := by have := Finset.mem_range.not.mp hk; omega
    have hzero : (ascPochhammer ℂ k).eval (-(n : ℂ)) = 0 := by
      rw [ascPochhammer_eval_eq_zero_iff]; exact ⟨n, hgt, by simp⟩
    simp [hzero]
  have hsum : HasSum (fun k : ℕ ↦
      (ascPochhammer ℂ k).eval (-(n : ℂ)) /
        ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) * z ^ k) (Complex.kummerM (-(n : ℂ)) b z) := by
    rw [Complex.kummerM_def]; exact (summable_of_ne_finset_zero hzero_tail).hasSum
  exact hsum.unique (hasSum_sum_of_ne_finset_zero hzero_tail)

private lemma kummerM_neg_nat_norm_le (n : ℕ) (b : ℂ) :
    ∃ M ≥ (0 : ℝ), ∀ z : ℂ, ‖Complex.kummerM (-(n : ℂ)) b z‖ ≤ M * (1 + ‖z‖) ^ n := by
  let c : ℕ → ℂ := fun k ↦
    (ascPochhammer ℂ k).eval (-(n : ℂ)) / ((ascPochhammer ℂ k).eval b * (k ! : ℂ))
  refine ⟨∑ k ∈ Finset.range (n + 1), ‖c k‖, Finset.sum_nonneg fun k _ ↦ norm_nonneg _, fun z ↦ ?_⟩
  rw [kummerM_neg_nat_eq_sum]
  calc ‖∑ k ∈ Finset.range (n + 1), c k * z ^ k‖
      ≤ ∑ k ∈ Finset.range (n + 1), ‖c k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (n + 1), ‖c k‖ * (1 + ‖z‖) ^ n := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [norm_mul, norm_pow]; gcongr
        exact (pow_le_pow_left₀ (norm_nonneg z) (by linarith) k).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg z]) hkn)
    _ = (∑ k ∈ Finset.range (n + 1), ‖c k‖) * (1 + ‖z‖) ^ n := by rw [Finset.sum_mul]

private lemma kgAppKummerSolE11_quantized_norm_bound {omegaAbs : ℝ} (hw : 0 < omegaAbs)
    (A_lin : ℝ) (n_r : ℕ) (C : ℂ) :
    ∃ B ≥ (0 : ℝ), ∀ r : ℝ, 0 ≤ r →
      ‖kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C r‖ ≤
        B * (1 + r) ^ (2 * n_r + 1) * Real.exp (-r) := by
  have ha1 : kgAppKummerA1 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) = -(n_r : ℂ) :=
    (kgAppKummerA1_eq_neg_nat_iff hw A_lin _ n_r).mpr rfl
  obtain ⟨M, hM0, hM⟩ := kummerM_neg_nat_norm_le n_r (3 / 2)
  let K1 : ℝ := 1 + |kgAppShift omegaAbs A_lin|
  let K2 : ℝ := 1 + omegaAbs * K1 ^ 2
  let D : ℝ := Real.exp ((1 - A_lin / omegaAbs) ^ 2 / (2 * omegaAbs))
  refine ⟨‖C‖ * K1 * (M * K2 ^ n_r) * D, by positivity, fun r hr ↦ ?_⟩
  rw [kgAppKummerSolE11_apply, kgAppGeneralKummerSol_apply, kgAppAnsatz_apply,
    kgAppOddKummerSol_apply, ha1]
  simp only [zero_mul, add_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hrho : |r + kgAppShift omegaAbs A_lin| ≤ K1 * (1 + r) := by
    have h1 := abs_add_le r (kgAppShift omegaAbs A_lin)
    rw [abs_of_nonneg hr] at h1
    nlinarith [abs_nonneg (kgAppShift omegaAbs A_lin)]
  have heta : 1 + ‖((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)‖ ≤ K2 * (1 + r) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, kgAppEtaVar_apply,
      abs_of_nonneg (mul_nonneg hw.le (sq_nonneg _))]
    have hsq : (r + kgAppShift omegaAbs A_lin) ^ 2 ≤ (K1 * (1 + r)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrho 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hw.le]
  have hexp_bound : |kgAppExpWeight omegaAbs A_lin r| ≤ D * Real.exp (-r) := by
    rw [kgAppExpWeight_apply, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : 0 ≤ (omegaAbs * r - (1 - A_lin / omegaAbs)) ^ 2 / (2 * omegaAbs) := by positivity
    have hident :
        (1 - A_lin / omegaAbs) ^ 2 / (2 * omegaAbs) + (-r) -
          (-(omegaAbs * r ^ 2 / 2) - A_lin * r / omegaAbs) =
        (omegaAbs * r - (1 - A_lin / omegaAbs)) ^ 2 / (2 * omegaAbs) := by
      field_simp [hw.ne']; ring
    linarith
  have hkum :
      ‖Complex.kummerM (-(n_r : ℂ)) (3 / 2) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)‖ ≤
        M * K2 ^ n_r * (1 + r) ^ (2 * n_r) := by
    calc ‖Complex.kummerM (-(n_r : ℂ)) (3 / 2) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)‖
        ≤ M * (1 + ‖((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)‖) ^ n_r := hM _
      _ ≤ M * (K2 * (1 + r) ^ 2) ^ n_r := by gcongr
      _ = M * K2 ^ n_r * (1 + r) ^ (2 * n_r) := by rw [mul_pow, ← pow_mul, mul_comm 2 n_r]; ring
  calc |kgAppExpWeight omegaAbs A_lin r| *
          (‖C‖ * (|r + kgAppShift omegaAbs A_lin| *
            ‖Complex.kummerM (-(n_r : ℂ)) (3 / 2) ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)‖))
      ≤ (D * Real.exp (-r)) *
          (‖C‖ * ((K1 * (1 + r)) * (M * K2 ^ n_r * (1 + r) ^ (2 * n_r)))) := by gcongr
    _ = ‖C‖ * K1 * (M * K2 ^ n_r) * D * (1 + r) ^ (2 * n_r + 1) * Real.exp (-r) := by
        rw [pow_succ]; ring

private lemma tendsto_one_add_pow_mul_exp_neg (d : ℕ) :
    Tendsto (fun r : ℝ ↦ (1 + r) ^ d * Real.exp (-r)) atTop (𝓝 0) := by
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
    (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).const_mul (Real.exp 1)
  rw [mul_zero] at h1
  refine h1.congr fun r ↦ ?_
  have hexp : Real.exp 1 * Real.exp (-(1 + r)) = Real.exp (-r) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp 1 * ((1 + r) ^ d * Real.exp (-(1 + r)))
      = (1 + r) ^ d * (Real.exp 1 * Real.exp (-(1 + r))) := by ring
    _ = (1 + r) ^ d * Real.exp (-r) := by rw [hexp]

/-- Every quantized Appendix 6.1 solution (`Ae11`)–(`Ae12`) is `C^∞` on all of `ℝ`. -/
theorem kgAppKummerSolE11_quantized_smooth (omegaAbs A_lin : ℝ) (n_r : ℕ) (C : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C) :=
  contDiff_kgAppGeneralKummerSol omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C 0

/-- Every quantized Appendix 6.1 solution (`Ae11`)–(`Ae12`) solves (`Ae1`) on all of `ℝ`. -/
theorem kgAppKummerSolE11_quantized_solves_ae1 {omegaAbs : ℝ} (hw : 0 < omegaAbs)
    (A_lin : ℝ) (n_r : ℕ) (C : ℂ) (r : ℝ) :
    kgAppRadialODE (omegaAbs ^ 2) A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r)
      (kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C) r = 0 :=
  kgAppRadialODE_kgAppGeneralKummerSol hw A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C 0 r

/-- Full 4D separated Klein-Gordon solution theorem for the quantized physical (`Ae11`)–(`Ae12`)
wavefunction at `|ℒ̃| = 1/2`. -/
theorem kgOperatorE8Repaired_kgAppKummerSolE11_quantized
    {α Ω δ m₀ e φB k E A_pdm υ κ omegaAbs : ℝ} (ℓ : ℤ) (n_r : ℕ)
    (hα : α ≠ 0) (hA : 0 < A_pdm) (hw : 0 < omegaAbs)
    (hw_sq : omegaAbs ^ 2 = (Ω * E) ^ 2 + κ ^ 2)
    (hLtilde : kgIrrationalL α δ e φB k ℓ ^ 2 + υ ^ 2 / 16 = 1 / 4)
    (hlam : E ^ 2 - 2 * Ω * E * kgIrrationalL α δ e φB k ℓ - (k ^ 2 + m₀ ^ 2) =
      kgAppQuantizedLambda omegaAbs (m₀ * κ) n_r)
    (C : ℂ) {x : EuclideanSpace ℝ (Fin 4)} (hr : 0 < x 1) :
    kgOperatorE8Repaired α Ω δ m₀ e (kgVectorPotential α 0 φB)
      (fun s ↦ A_pdm * s ^ υ) (fun s ↦ κ * s)
      (kgSeparatedAnsatz E k ℓ
        (kgAppKummerSolE11 omegaAbs (m₀ * κ) (kgAppQuantizedLambda omegaAbs (m₀ * κ) n_r) C))
      x = 0 := by
  have h := kgOperatorE8Repaired_separatedAnsatz_kgAppGeneralKummerSol (m₀ := m₀)
    ℓ hα hA hw hw_sq hLtilde C 0 hr
  dsimp only at h
  rwa [hlam] at h

/-- Asymptotic decay at infinity (`L533`, `L584`, `L606`) for every `n_r : ℕ`. -/
theorem kgAppKummerSolE11_quantized_tendsto_zero {omegaAbs : ℝ} (hw : 0 < omegaAbs)
    (A_lin : ℝ) (n_r : ℕ) (C : ℂ) :
    Tendsto (kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C)
      atTop (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := kgAppKummerSolE11_quantized_norm_bound hw A_lin n_r C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htop : Tendsto (fun r : ℝ ↦ B * (1 + r) ^ (2 * n_r + 1) * Real.exp (-r)) atTop (𝓝 0) := by
    have h := (tendsto_one_add_pow_mul_exp_neg (2 * n_r + 1)).const_mul B
    rw [mul_zero] at h
    exact h.congr fun r ↦ by ring
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htop
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact hB r hr

/-- Square-integrability on `(0, ∞)` (`L584`, `L606`) for every `n_r : ℕ`. -/
theorem kgAppKummerSolE11_quantized_integrableOn_sq {omegaAbs : ℝ} (hw : 0 < omegaAbs)
    (A_lin : ℝ) (n_r : ℕ) (C : ℂ) :
    IntegrableOn
      (fun r : ℝ ↦
        ‖kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C r‖ ^ 2)
      (Set.Ioi 0) := by
  obtain ⟨B, _, hB⟩ := kgAppKummerSolE11_quantized_norm_bound hw A_lin n_r C
  obtain ⟨R0, hR0⟩ := (Metric.tendsto_atTop.mp
    (tendsto_one_add_pow_mul_exp_neg (2 * (2 * n_r + 1)))) 1 zero_lt_one
  let M0 : ℝ := max 1 ((1 + max 0 R0) ^ (2 * (2 * n_r + 1)))
  have hpoly_exp : ∀ r : ℝ, 0 ≤ r →
      (1 + r) ^ (2 * (2 * n_r + 1)) * Real.exp (-r) ≤ M0 := fun r hr ↦ by
    by_cases hle : r ≤ max 0 R0
    · calc (1 + r) ^ (2 * (2 * n_r + 1)) * Real.exp (-r)
          ≤ (1 + max 0 R0) ^ (2 * (2 * n_r + 1)) * 1 := by
            gcongr; exact Real.exp_le_one_iff.mpr (by linarith)
        _ ≤ M0 := by rw [mul_one]; exact le_max_right _ _
    · have h1 := hR0 r ((le_max_right 0 R0).trans (le_of_not_ge hle))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1.le.trans (le_max_left _ _)
  have hint : IntegrableOn (fun r : ℝ ↦ (B ^ 2 * M0) * Real.exp ((-1 : ℝ) * r)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0).const_mul (B ^ 2 * M0)
  have hcont : Continuous
      (fun r : ℝ ↦
        ‖kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C r‖ ^ 2) :=
    (((kgAppKummerSolE11_quantized_smooth omegaAbs A_lin n_r C).continuous).norm).pow 2
  refine hint.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C r‖ ^ 2
      ≤ (B * (1 + r) ^ (2 * n_r + 1) * Real.exp (-r)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hB r hr.le) 2
    _ = B ^ 2 * ((1 + r) ^ (2 * (2 * n_r + 1)) * Real.exp (-r)) * Real.exp ((-1 : ℝ) * r) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_comm (2 * n_r + 1) 2, sq (Real.exp (-r)),
          show (-1 : ℝ) * r = -r by ring]; ring
    _ ≤ B ^ 2 * M0 * Real.exp ((-1 : ℝ) * r) := by gcongr; exact hpoly_exp r hr.le

/-- Finite boundary limit as `r → 0+` (`L584`, `L606`) for every `n_r : ℕ`. -/
theorem kgAppKummerSolE11_quantized_tendsto_zero_right (omegaAbs A_lin : ℝ) (n_r : ℕ) (C : ℂ) :
    Tendsto (kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C)
      (𝓝[>] 0)
      (𝓝 (kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C 0)) := by
  have hcont := (kgAppKummerSolE11_quantized_smooth omegaAbs A_lin n_r C).continuous
  exact tendsto_nhdsWithin_of_tendsto_nhds (hcont.tendsto (0 : ℝ))

/-- Nontriviality on `(0, ∞)` for every `n_r : ℕ` when `C ≠ 0`. -/
theorem kgAppKummerSolE11_quantized_nontrivial {omegaAbs : ℝ} (hw : 0 < omegaAbs)
    (A_lin : ℝ) (n_r : ℕ) {C : ℂ} (hC : C ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) C r ≠ 0 := by
  have ha1 : kgAppKummerA1 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin n_r) = -(n_r : ℂ) :=
    (kgAppKummerA1_eq_neg_nat_iff hw A_lin _ n_r).mpr rfl
  let P : Polynomial ℂ := ∑ k ∈ Finset.range (n_r + 1),
    Polynomial.C ((ascPochhammer ℂ k).eval (-(n_r : ℂ)) /
      ((ascPochhammer ℂ k).eval (3 / 2) * (k ! : ℂ))) * Polynomial.X ^ k
  have hP_eval : ∀ z : ℂ, P.eval z = Complex.kummerM (-(n_r : ℂ)) (3 / 2) z := fun z ↦ by
    rw [kummerM_neg_nat_eq_sum]; simp [P, Polynomial.eval_finsetSum]
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h1 := hP_eval 0
    rw [h0, Polynomial.eval_zero, Complex.kummerM_zero_right] at h1
    exact zero_ne_one h1
  let s0 : Set ℝ := Set.Ioi (max 0 (-kgAppShift omegaAbs A_lin))
  let f : ℝ → ℂ := fun r ↦ ((kgAppEtaVar omegaAbs A_lin r : ℝ) : ℂ)
  have hf_inj : Set.InjOn f s0 := fun r₁ hr₁ r₂ hr₂ heq ↦ by
    have hreal : kgAppEtaVar omegaAbs A_lin r₁ = kgAppEtaVar omegaAbs A_lin r₂ :=
      Complex.ofReal_injective heq
    rw [kgAppEtaVar_apply, kgAppEtaVar_apply] at hreal
    have hsq := mul_left_cancel₀ hw.ne' hreal
    have h1 : 0 < r₁ + kgAppShift omegaAbs A_lin := by
      have := lt_of_le_of_lt (le_max_right 0 (-kgAppShift omegaAbs A_lin)) hr₁; linarith
    have h2 : 0 < r₂ + kgAppShift omegaAbs A_lin := by
      have := lt_of_le_of_lt (le_max_right 0 (-kgAppShift omegaAbs A_lin)) hr₂; linarith
    nlinarith
  have hfin : (s0 ∩ f ⁻¹' (P.roots.toFinset : Set ℂ)).Finite :=
    Set.Finite.of_finite_image
      (P.roots.toFinset.finite_toSet.subset (Set.image_subset_iff.mpr fun _ hx ↦ hx.2))
      (hf_inj.mono Set.inter_subset_left)
  obtain ⟨r, hr_s0, hr_not⟩ := ((Set.Ioi_infinite _).sdiff hfin).nonempty
  have hr_pos : 0 < r := lt_of_le_of_lt (le_max_left 0 (-kgAppShift omegaAbs A_lin)) hr_s0
  have hrho_pos : 0 < r + kgAppShift omegaAbs A_lin := by
    have := lt_of_le_of_lt (le_max_right 0 (-kgAppShift omegaAbs A_lin)) hr_s0; linarith
  have hP_nz : P.eval (f r) ≠ 0 := fun hroot ↦ hr_not ⟨hr_s0, by
    rw [Set.mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact hroot⟩
  refine ⟨r, hr_pos, ?_⟩
  rw [kgAppKummerSolE11_apply, kgAppGeneralKummerSol_apply, kgAppAnsatz_apply,
    kgAppOddKummerSol_apply, ha1]
  simp only [zero_mul, add_zero]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (mul_ne_zero hC (mul_ne_zero (Complex.ofReal_ne_zero.mpr hrho_pos.ne') ?_))
  rw [← hP_eval (f r)]; exact hP_nz

/-- Ground-state (`n_r = 0`) explicit closed form of (`Ae11`). -/
theorem kgAppKummerSolE11_ground_eq {omegaAbs : ℝ} (hw : 0 < omegaAbs)
    (A_lin : ℝ) (C : ℂ) (r : ℝ) :
    kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin 0) C r =
      (kgAppExpWeight omegaAbs A_lin r : ℂ) *
        (C * ((r + kgAppShift omegaAbs A_lin : ℝ) : ℂ)) := by
  have ha1 : kgAppKummerA1 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin 0) = 0 := by
    simpa using (kgAppKummerA1_eq_neg_nat_iff hw A_lin _ 0).mpr rfl
  rw [kgAppKummerSolE11_apply, kgAppGeneralKummerSol_apply, kgAppAnsatz_apply,
    kgAppOddKummerSol_apply, ha1, Complex.kummerM_zero_left]; ring

/-- Non-vanishing boundary amplitude at `r = 0` for the ground state (`n_r = 0`) whenever
`A ≠ 0` and `C ≠ 0` (`L584`, `L606`): `R(0) = C (A / ω̃²) ≠ 0`. -/
theorem kgAppKummerSolE11_ground_at_zero_ne_zero {omegaAbs A_lin : ℝ} (hw : 0 < omegaAbs)
    (hA : A_lin ≠ 0) {C : ℂ} (hC : C ≠ 0) :
    kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin 0) C 0 =
        C * ((A_lin / omegaAbs ^ 2 : ℝ) : ℂ) ∧
      kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin 0) C 0 ≠ 0 := by
  have heq : kgAppKummerSolE11 omegaAbs A_lin (kgAppQuantizedLambda omegaAbs A_lin 0) C 0 =
      C * ((A_lin / omegaAbs ^ 2 : ℝ) : ℂ) := by
    rw [kgAppKummerSolE11_ground_eq hw A_lin C 0, kgAppExpWeight_apply, kgAppShift_def]; simp
  refine ⟨heq, heq ▸ mul_ne_zero hC ?_⟩
  exact Complex.ofReal_ne_zero.mpr (div_ne_zero hA (pow_ne_zero 2 hw.ne'))

/-! ### 5. Valid Heun–Kummer Identities (`Ae14`, `Ae15`) and Even Polynomial Structure -/

/-- Valid Heun–Kummer reduction (`Ae14`) (`GodelPDM1.tex`, line 598). -/
theorem heunB_zero_zero_eq_kummerM_ae14 {α' : ℂ}
    (hα : ∀ n : ℕ, α' + (n : ℂ) + 1 ≠ 0)
    (hα2 : ∀ n : ℕ, 1 + α' / 2 + (n : ℂ) ≠ 0) (γ' y : ℂ) :
    SpecialFunctions.biconfluentHeun α' 0 γ' 0 y =
      Complex.kummerM (1 / 2 + α' / 4 - γ' / 4) (1 + α' / 2) (y ^ 2) :=
  SpecialFunctions.biconfluentHeun_zero_zero hα hα2 γ' y

/-- Real non-negative specialization of (`Ae14`) for `α' ≥ 0`. -/
theorem heunB_zero_zero_eq_kummerM_ae14_of_nonneg {α' : ℝ} (hα : 0 ≤ α') (γ' y : ℂ) :
    SpecialFunctions.biconfluentHeun (α' : ℂ) 0 γ' 0 y =
      Complex.kummerM (1 / 2 + (α' : ℂ) / 4 - γ' / 4) (1 + (α' : ℂ) / 2) (y ^ 2) := by
  refine heunB_zero_zero_eq_kummerM_ae14 ?_ ?_ γ' y
  · intro n; rw [show (α' : ℂ) + (n : ℂ) + 1 = ((α' + 1 : ℝ) : ℂ) + (n : ℂ) by push_cast; ring]
    exact pos_ofReal_add_nat_ne_zero (by linarith) n
  · intro n
    rw [show (1 : ℂ) + (α' : ℂ) / 2 + (n : ℂ) = ((1 + α' / 2 : ℝ) : ℂ) + (n : ℂ) by push_cast; ring]
    exact pos_ofReal_add_nat_ne_zero (by linarith) n

/-- Valid Heun–Kummer specialization (`Ae15`) (`GodelPDM1.tex`, line 602). -/
theorem heunB_one_zero_eq_kummerM_ae15 (γ' y : ℂ) :
    SpecialFunctions.biconfluentHeun 1 0 γ' 0 y =
      Complex.kummerM ((3 - γ') / 4) (3 / 2) (y ^ 2) := by
  have h := heunB_zero_zero_eq_kummerM_ae14_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) γ' y
  simp only [Complex.ofReal_one] at h; rw [h]; congr 1 <;> ring

/-- Parity and degree truncation remark (`L596`, `L604`) at `β' = 0`: when `γ' = 4 n_r + 3`,
`H_B(1, 0, 4 n_r + 3, 0, y)` is an even polynomial in `y` of exact degree `2 n_r`. -/
theorem heunB_one_zero_quantized_even_poly (n_r : ℕ) :
    ∃ P : Polynomial ℂ,
      P.natDegree = 2 * n_r ∧
      (∀ y : ℂ, P.eval (-y) = P.eval y) ∧
      ∀ y : ℂ, SpecialFunctions.biconfluentHeun 1 0 (4 * (n_r : ℂ) + 3) 0 y = P.eval y := by
  let c : ℕ → ℂ := fun k ↦
    (ascPochhammer ℂ k).eval (-(n_r : ℂ)) / ((ascPochhammer ℂ k).eval (3 / 2) * (k ! : ℂ))
  let P : Polynomial ℂ := ∑ k ∈ Finset.range (n_r + 1), Polynomial.C (c k) * Polynomial.X ^ (2 * k)
  have hcn_ne : c n_r ≠ 0 := by
    have hnum : (ascPochhammer ℂ n_r).eval (-(n_r : ℂ)) ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, hk, heq⟩
      have hre := congrArg Complex.re heq
      simp only [Complex.natCast_re, Complex.neg_re] at hre
      have : (k : ℝ) < (n_r : ℝ) := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hden1 : (ascPochhammer ℂ n_r).eval (3 / 2) ≠ 0 := by
      rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨k, _, heq⟩
      exact three_halves_add_nat_ne_zero k (by linear_combination heq)
    exact div_ne_zero hnum (mul_ne_zero hden1 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n_r)))
  have hdeg_le : P.natDegree ≤ 2 * n_r := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
    have hkn : k ≤ n_r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    calc (Polynomial.C (c k) * Polynomial.X ^ (2 * k)).natDegree
        ≤ (Polynomial.C (c k)).natDegree + (Polynomial.X ^ (2 * k)).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 2 * k := by simp
      _ ≤ 2 * n_r := by omega
  have hcoeff_top : P.coeff (2 * n_r) = c n_r := by
    have hsum : P.coeff (2 * n_r) =
        ∑ k ∈ Finset.range (n_r + 1),
          (Polynomial.C (c k) * Polynomial.X ^ (2 * k)).coeff (2 * n_r) := by
      simpa only [Polynomial.lcoeff_apply] using
        map_sum (Polynomial.lcoeff ℂ (2 * n_r))
          (fun k ↦ Polynomial.C (c k) * Polynomial.X ^ (2 * k)) (Finset.range (n_r + 1))
    rw [hsum, Finset.sum_eq_single n_r]
    · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    · intro k _ hne; have : 2 * n_r ≠ 2 * k := by omega
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, this]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n_r)) hnot
  refine ⟨P, le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (hcoeff_top.symm ▸ hcn_ne)),
    fun y ↦ ?_, fun y ↦ ?_⟩
  · simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_mul, neg_sq, ← pow_mul]
  · rw [heunB_one_zero_eq_kummerM_ae15,
      show (3 - (4 * (n_r : ℂ) + 3)) / 4 = -(n_r : ℂ) by ring, kummerM_neg_nat_eq_sum]
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [pow_mul]

/-! ### 6. Refutation of (`Ae13`) for `β' ≠ 0` (`GodelPDM1.tex`, lines 593–595) -/

/-- **Refutation of (`Ae13`) up to any constant scalar for every `β' ≠ 0`**:
at `γ' = 3` (`n_r = 0`), there is no constant `c : ℂ` such that
`c * (y + β'/2) * ₁F₁((3 - 3)/4; 3/2; (y + β'/2)²) = y * H_B(1, β', 3, 0, y)` for all `y > 0`. -/
theorem not_ae13_relation_of_beta_ne_zero {β' : ℂ} (hβ : β' ≠ 0) :
    ¬ ∃ c : ℂ, ∀ y : ℝ, 0 < y →
      c * (((y : ℂ) + β' / 2) *
        Complex.kummerM ((3 - 3) / 4) (3 / 2) (((y : ℂ) + β' / 2) ^ 2)) =
        (y : ℂ) * SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ) := by
  rintro ⟨c, hc⟩
  have hα : ∀ n : ℕ, (1 : ℂ) + (n : ℂ) + 1 ≠ 0 := fun n ↦ by
    rw [show (1 : ℂ) + (n : ℂ) + 1 = ((2 : ℝ) : ℂ) + (n : ℂ) by push_cast; ring]
    exact pos_ofReal_add_nat_ne_zero (by norm_num) n
  have hH_cont : Continuous (fun y : ℝ ↦ SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ)) :=
    (continuousOn_univ.mp
      (SpecialFunctions.analyticOnNhd_biconfluentHeun hα β' 3 0).continuousOn).comp
      Complex.continuous_ofReal
  have hEq : ∀ᶠ y : ℝ in 𝓝[>] 0,
      c * ((y : ℂ) + β' / 2) =
        (y : ℂ) * SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := hc y hy
    rw [show (3 - 3 : ℂ) / 4 = 0 by norm_num, Complex.kummerM_zero_left, mul_one] at h
    exact h
  have hLHS : Tendsto (fun y : ℝ ↦ c * ((y : ℂ) + β' / 2)) (𝓝[>] 0) (𝓝 (c * (β' / 2))) := by
    have hcont : Continuous (fun y : ℝ ↦ c * ((y : ℂ) + β' / 2)) :=
      continuous_const.mul (Complex.continuous_ofReal.add continuous_const)
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto (0 : ℝ))
  have hRHS : Tendsto
      (fun y : ℝ ↦ (y : ℂ) * SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous
        (fun y : ℝ ↦ (y : ℂ) * SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ)) :=
      Complex.continuous_ofReal.mul hH_cont
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hcont.tendsto (0 : ℝ))
  have : NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hc0 : c = 0 :=
    (mul_eq_zero.mp (tendsto_nhds_unique (hLHS.congr' hEq) hRHS)).resolve_right
      (div_ne_zero hβ (by norm_num))
  have hH_zero : ∀ᶠ y : ℝ in 𝓝[>] 0,
      SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := hc y hy; rw [hc0, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hy.ne')
  have hH_lim : Tendsto (fun y : ℝ ↦ SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ))
      (𝓝[>] 0) (𝓝 (SpecialFunctions.biconfluentHeun 1 β' 3 0 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by simpa using hH_cont.tendsto (0 : ℝ))
  have hH0 : SpecialFunctions.biconfluentHeun 1 β' 3 0 0 = 0 :=
    tendsto_nhds_unique hH_lim (tendsto_const_nhds.congr' (hH_zero.mono fun _ h ↦ h.symm))
  rw [SpecialFunctions.biconfluentHeun_zero] at hH0
  exact one_ne_zero hH0

/-- Literal equality disproof of (`Ae13`) at `β' ≠ 0`, `γ' = 3`. -/
theorem not_ae13_literal_of_beta_ne_zero {β' : ℂ} (hβ : β' ≠ 0) :
    ¬ ∀ y : ℝ, 0 < y →
      ((y : ℂ) + β' / 2) *
        Complex.kummerM ((3 - 3) / 4) (3 / 2) (((y : ℂ) + β' / 2) ^ 2) =
        (y : ℂ) * SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ) :=
  fun hall ↦ not_ae13_relation_of_beta_ne_zero hβ ⟨1, fun y hy ↦ by simpa using hall y hy⟩

/-- **Physical-parameter refutation of (`Ae13`)**: for every configuration with `m₀ ≠ 0` and
`κ ≠ 0`, (`Ae13`) fails on `(0, ∞)` up to any scalar constant `c : ℂ` at `γ' = 3` (`n_r = 0`). -/
theorem not_ae13_relation_physical {Ω E m₀ κ : ℝ} (hm : m₀ ≠ 0) (hκ : κ ≠ 0) :
    let omegaAbs : ℝ := Real.sqrt ((Ω * E) ^ 2 + κ ^ 2)
    let β' : ℂ := ((2 * m₀ * κ / omegaAbs ^ (3 / 2 : ℝ) : ℝ) : ℂ)
    ¬ ∃ c : ℂ, ∀ r : ℝ, 0 < r →
      let y : ℝ := Real.sqrt omegaAbs * r
      c * (((y : ℂ) + β' / 2) *
        Complex.kummerM ((3 - 3) / 4) (3 / 2) (((y : ℂ) + β' / 2) ^ 2)) =
        (y : ℂ) * SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ) := by
  intro omegaAbs β'
  have hω_pos : 0 < omegaAbs := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_pos : 0 < Real.sqrt omegaAbs := Real.sqrt_pos.mpr hω_pos
  have hβ_ne : β' ≠ 0 := Complex.ofReal_ne_zero.mpr
    (div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hm) hκ)
      (Real.rpow_pos_of_pos hω_pos _).ne')
  rintro ⟨c, hc⟩
  refine not_ae13_relation_of_beta_ne_zero hβ_ne ⟨c, fun y hy ↦ ?_⟩
  have h := hc (y / Real.sqrt omegaAbs) (div_pos hy hsqrt_pos)
  simpa [mul_div_cancel₀ y hsqrt_pos.ne'] using h

/-- Non-vacuity witness for `not_ae13_relation_physical`: concrete spacetime and PDM parameters
simultaneously satisfying `α ≠ 0`, `0 < A_pdm`, `m₀ ≠ 0`, `κ ≠ 0`, `|ℒ̃| = 1/2`, and the (`Ae12`)
`n_r = 0` quantization condition (`γ' = 3`) on which (`Ae13`) fails. -/
theorem not_ae13_relation_physical_nonvacuous :
    ∃ α Ω δ m₀ e φB k E A_pdm υ κ : ℝ, ∃ ℓ : ℤ,
      α ≠ 0 ∧ 0 < A_pdm ∧ m₀ ≠ 0 ∧ κ ≠ 0 ∧
      kgIrrationalL α δ e φB k ℓ ^ 2 + υ ^ 2 / 16 = 1 / 4 ∧
      E ^ 2 - 2 * Ω * E * kgIrrationalL α δ e φB k ℓ - (k ^ 2 + m₀ ^ 2) =
        kgAppQuantizedLambda (Real.sqrt ((Ω * E) ^ 2 + κ ^ 2)) (m₀ * κ) 0 ∧
      let omegaAbs : ℝ := Real.sqrt ((Ω * E) ^ 2 + κ ^ 2)
      let β' : ℂ := ((2 * m₀ * κ / omegaAbs ^ (3 / 2 : ℝ) : ℝ) : ℂ)
      ¬ ∃ c : ℂ, ∀ r : ℝ, 0 < r →
        let y : ℝ := Real.sqrt omegaAbs * r
        c * (((y : ℂ) + β' / 2) *
          Complex.kummerM ((3 - 3) / 4) (3 / 2) (((y : ℂ) + β' / 2) ^ 2)) =
          (y : ℂ) * SpecialFunctions.biconfluentHeun 1 β' 3 0 (y : ℂ) := by
  refine ⟨1, 0, 0, 1, 0, 0, 0, Real.sqrt 3, 1, 2, 1, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_,
    not_ae13_relation_physical (by norm_num) (by norm_num)⟩
  · simp [kgIrrationalL_def, kgMagGaugePhi_def]; norm_num
  · simp only [kgIrrationalL_def, kgMagGaugePhi_def, kgAppQuantizedLambda_def, Int.cast_zero,
      zero_mul, zero_div, sub_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add,
      one_pow, Real.sqrt_one, mul_one, Nat.cast_zero, div_one]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

end Papers.arxiv_2211_00932
