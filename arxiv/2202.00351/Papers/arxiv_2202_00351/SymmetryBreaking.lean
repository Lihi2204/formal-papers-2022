module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Floquet
public import Papers.arxiv_2202_00351.Model
public import Papers.arxiv_2202_00351.RadiationIntegral
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.DysonSeries

/-!
# Inter-Well Symmetry-Breaking Bifurcation and State-Space Floquet Analysis

This module formalizes the inter-well variational linearization, the even-harmonic parametric
stiffness coefficients `K₀, K₂, K₄, K₆, K₈, K₁₀`, the `(2 + n) × (2 + n)` and `5 × 5` state-space
Floquet monodromy formulation, the Liouville determinant volume-contraction law, and the `λ = 1`
symmetry-breaking bifurcation criterion from Khasawneh and Daqaq (`arXiv:2202.00351`), verified
under standard Lean axioms.

## Main declarations

- `interWellRestoring_add`, `hasDerivAt_interWellRestoring`, `sbHarmonicR1`, `sbHarmonicR3`,
  `sbHarmonicR5`, `interWellResponse_eq_oddHarmonicResponse_sb`, `sbCoeffK0`, `sbCoeffK2`,
  `sbCoeffK4`, `sbCoeffK6`, `sbCoeffK8`, `sbCoeffK10`, `interWellVariationalCoeff_eq_fourier`,
  `sbParametricExcitation`, `interWellVariationalCoeff_eq_sbParametricExcitation`,
  `continuous_sbParametricExcitation`, `periodic_sbParametricExcitation`: variational linearization
  and exact five-harmonic cosine expansion along `oddHarmonicResponse`.
- `floquetBlockMatrix`, `eraFloquetMatrix`, `continuous_floquetBlockMatrix`,
  `continuous_eraFloquetMatrix`, `periodic_floquetBlockMatrix`, `periodic_eraFloquetMatrix`,
  `floquetBlockMatrix_mulVec_zero`, `floquetBlockMatrix_mulVec_one`,
  `floquetBlockMatrix_mulVec_natAdd`, `hill_integroDiff_of_hasDerivAt_floquetBlockMatrix`,
  `exists_hasDerivAt_floquetBlockMatrix_iff_hill_integroDiff`,
  `hill_integroDiff_of_hasDerivAt_eraFloquet`,
  `exists_hasDerivAt_eraFloquet_iff_hill_integroDiff`: block state-space Floquet matrices and exact
  equivalence with the integro-differential Hill equation via the state-space Duhamel kernel.
- `floquetFundamentalMatrix`, `floquetMonodromy`, `floquetFundamentalMatrix_zero`,
  `hasDerivAt_floquetFundamentalMatrix`, `floquetMonodromy_eq_fundamentalMatrix`,
  `floquetFundamentalMatrix_add_period`, `trace_floquetBlockMatrix`, `trace_eraMatrix`,
  `trace_eraFloquetMatrix`, `det_floquetMonodromy_block`, `det_floquetMonodromy_era`,
  `det_floquetMonodromy_era_pos_lt_one`: fundamental matrix, monodromy operator, trace identities,
  and dissipative monodromy determinant contraction.
- `IsSymmetryBreakingLocus`, `isSymmetryBreakingLocus_iff_det_sub_eq_zero`,
  `isSymmetryBreakingLocus_iff_charpoly_isRoot_one`,
  `isSymmetryBreakingLocus_iff_exists_periodic_sol`, `oddHarmonicResponse_add_halfPeriod`,
  `interWellResponse_add_halfPeriod`, `oddHarmonicResponse_add_periodic_breaks_halfPeriod`,
  `not_halfPeriod_antisym_of_periodic_perturbation`, `exists_symmetryBreaking_witness`: `λ = 1`
  Floquet multiplier criterion, half-period antisymmetry breaking, and intended-domain witnesses.

## Notes on parametric constants

In the exact square of `R₁ cos θ + R₃ cos (3 θ) + R₅ cos (5 θ)`, the constant Fourier coefficient
is `R₁ ^ 2 / 2 + R₃ ^ 2 / 2 + R₅ ^ 2 / 2`, so `sbCoeffK0` uses `R₁ ^ 2 / 2` (the source prints
`R₁ / 2` without the exponent on `R₁`). The harmonic amplitudes `sbHarmonicR3` and `sbHarmonicR5`
are parameterized by a reference frequency `ωRef`, encompassing both the linear frequency `ωn` and
the excitation frequency `Ω`.
-/

public section

namespace Papers.arxiv_2202_00351

open Filter MeasureTheory
open scoped Matrix Topology

/-! ### Inter-well variational linearization and parametric stiffness constants -/

/-- Exact Taylor expansion of the bi-stable restoring force increment around `Y` by `p`. -/
theorem interWellRestoring_add (ωn γ Y p : ℝ) :
    -ωn ^ 2 * (Y + p) + γ * (Y + p) ^ 3 - (-ωn ^ 2 * Y + γ * Y ^ 3) =
      (-ωn ^ 2 + 3 * γ * Y ^ 2) * p + 3 * γ * Y * p ^ 2 + γ * p ^ 3 := by
  ring

/-- Derivative of the bi-stable restoring force `x ↦ -ωn ^ 2 * x + γ * x ^ 3`. -/
theorem hasDerivAt_interWellRestoring (ωn γ Y : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -ωn ^ 2 * x + γ * x ^ 3) (-ωn ^ 2 + 3 * γ * Y ^ 2) Y := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -ωn ^ 2 * x) (-ωn ^ 2) Y := by
    simpa using (hasDerivAt_id Y).const_mul (-ωn ^ 2)
  have h2 := ((hasDerivAt_pow 3 Y).const_mul γ).congr_deriv
    (by ring : γ * (3 * Y ^ 2) = 3 * γ * Y ^ 2)
  exact h1.add h2

/-- Fundamental odd-harmonic amplitude `R₁ = a₀` in the inter-well response expansion. -/
def sbHarmonicR1 (a₀ : ℝ) : ℝ := a₀

/-- Definitional unfolding of `sbHarmonicR1`. -/
theorem sbHarmonicR1_def (a₀ : ℝ) : sbHarmonicR1 a₀ = a₀ := by rfl

/-- Evaluation of `sbHarmonicR1`. -/
@[simp, grind =] theorem sbHarmonicR1_apply (a₀ : ℝ) : sbHarmonicR1 a₀ = a₀ := by rfl

/-- Third-harmonic amplitude `R₃` parameterized by a reference frequency `ωRef`. -/
noncomputable def sbHarmonicR3 (a₀ γ ωRef : ℝ) : ℝ :=
  γ / (32 * ωRef ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * ωRef ^ 4) * a₀ ^ 5

/-- Definitional unfolding of `sbHarmonicR3`. -/
theorem sbHarmonicR3_def (a₀ γ ωRef : ℝ) : sbHarmonicR3 a₀ γ ωRef =
    γ / (32 * ωRef ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * ωRef ^ 4) * a₀ ^ 5 := by rfl

/-- Evaluation of `sbHarmonicR3`. -/
@[simp, grind =] theorem sbHarmonicR3_apply (a₀ γ ωRef : ℝ) : sbHarmonicR3 a₀ γ ωRef =
    γ / (32 * ωRef ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * ωRef ^ 4) * a₀ ^ 5 := by rfl

/-- Fifth-harmonic amplitude `R₅` parameterized by a reference frequency `ωRef`. -/
noncomputable def sbHarmonicR5 (a₀ γ ωRef : ℝ) : ℝ :=
  γ ^ 2 / (1024 * ωRef ^ 4) * a₀ ^ 5

/-- Definitional unfolding of `sbHarmonicR5`. -/
theorem sbHarmonicR5_def (a₀ γ ωRef : ℝ) :
    sbHarmonicR5 a₀ γ ωRef = γ ^ 2 / (1024 * ωRef ^ 4) * a₀ ^ 5 := by rfl

/-- Evaluation of `sbHarmonicR5`. -/
@[simp, grind =] theorem sbHarmonicR5_apply (a₀ γ ωRef : ℝ) :
    sbHarmonicR5 a₀ γ ωRef = γ ^ 2 / (1024 * ωRef ^ 4) * a₀ ^ 5 := by rfl

/-- Identification of `interWellResponse` with `oddHarmonicResponse` evaluated at
`sbHarmonicR1`, `sbHarmonicR3`, and `sbHarmonicR5` with reference frequency `ωn`. -/
theorem interWellResponse_eq_oddHarmonicResponse_sb (a₀ Ω ψ₀ γ ωn : ℝ) :
    interWellResponse a₀ Ω ψ₀ γ ωn =
      oddHarmonicResponse (sbHarmonicR1 a₀) (sbHarmonicR3 a₀ γ ωn) (sbHarmonicR5 a₀ γ ωn) Ω ψ₀ := by
  rw [sbHarmonicR1_def, sbHarmonicR3_def, sbHarmonicR5_def]
  exact interWellResponse_eq_oddHarmonicResponse a₀ Ω ψ₀ γ ωn

/-- Mean parametric stiffness `K₀ = -ωn ^ 2 + 3 * γ * (R₁ ^ 2 / 2 + R₃ ^ 2 / 2 + R₅ ^ 2 / 2)`. -/
noncomputable def sbCoeffK0 (ωn γ R₁ R₃ R₅ : ℝ) : ℝ :=
  -ωn ^ 2 + 3 * γ * (R₁ ^ 2 / 2 + R₃ ^ 2 / 2 + R₅ ^ 2 / 2)

/-- Definitional unfolding of `sbCoeffK0`. -/
theorem sbCoeffK0_def (ωn γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK0 ωn γ R₁ R₃ R₅ = -ωn ^ 2 + 3 * γ * (R₁ ^ 2 / 2 + R₃ ^ 2 / 2 + R₅ ^ 2 / 2) := by rfl

/-- Evaluation of `sbCoeffK0`. -/
@[simp, grind =] theorem sbCoeffK0_apply (ωn γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK0 ωn γ R₁ R₃ R₅ = -ωn ^ 2 + 3 * γ * (R₁ ^ 2 / 2 + R₃ ^ 2 / 2 + R₅ ^ 2 / 2) := by rfl

/-- Second-harmonic parametric stiffness `K₂ = 3 * γ * (R₁ ^ 2 / 2 + R₁ * R₃ + R₃ * R₅)`. -/
noncomputable def sbCoeffK2 (γ R₁ R₃ R₅ : ℝ) : ℝ :=
  3 * γ * (R₁ ^ 2 / 2 + R₁ * R₃ + R₃ * R₅)

/-- Definitional unfolding of `sbCoeffK2`. -/
theorem sbCoeffK2_def (γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK2 γ R₁ R₃ R₅ = 3 * γ * (R₁ ^ 2 / 2 + R₁ * R₃ + R₃ * R₅) := by rfl

/-- Evaluation of `sbCoeffK2`. -/
@[simp, grind =] theorem sbCoeffK2_apply (γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK2 γ R₁ R₃ R₅ = 3 * γ * (R₁ ^ 2 / 2 + R₁ * R₃ + R₃ * R₅) := by rfl

/-- Fourth-harmonic parametric stiffness `K₄ = 3 * γ * (R₁ * R₃ + R₁ * R₅)`. -/
noncomputable def sbCoeffK4 (γ R₁ R₃ R₅ : ℝ) : ℝ :=
  3 * γ * (R₁ * R₃ + R₁ * R₅)

/-- Definitional unfolding of `sbCoeffK4`. -/
theorem sbCoeffK4_def (γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK4 γ R₁ R₃ R₅ = 3 * γ * (R₁ * R₃ + R₁ * R₅) := by rfl

/-- Evaluation of `sbCoeffK4`. -/
@[simp, grind =] theorem sbCoeffK4_apply (γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK4 γ R₁ R₃ R₅ = 3 * γ * (R₁ * R₃ + R₁ * R₅) := by rfl

/-- Sixth-harmonic parametric stiffness `K₆ = 3 * γ * (R₃ ^ 2 / 2 + R₁ * R₅)`. -/
noncomputable def sbCoeffK6 (γ R₁ R₃ R₅ : ℝ) : ℝ :=
  3 * γ * (R₃ ^ 2 / 2 + R₁ * R₅)

/-- Definitional unfolding of `sbCoeffK6`. -/
theorem sbCoeffK6_def (γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK6 γ R₁ R₃ R₅ = 3 * γ * (R₃ ^ 2 / 2 + R₁ * R₅) := by rfl

/-- Evaluation of `sbCoeffK6`. -/
@[simp, grind =] theorem sbCoeffK6_apply (γ R₁ R₃ R₅ : ℝ) :
    sbCoeffK6 γ R₁ R₃ R₅ = 3 * γ * (R₃ ^ 2 / 2 + R₁ * R₅) := by rfl

/-- Eighth-harmonic parametric stiffness `K₈ = 3 * γ * (R₃ * R₅)`. -/
noncomputable def sbCoeffK8 (γ R₃ R₅ : ℝ) : ℝ := 3 * γ * (R₃ * R₅)

/-- Definitional unfolding of `sbCoeffK8`. -/
theorem sbCoeffK8_def (γ R₃ R₅ : ℝ) : sbCoeffK8 γ R₃ R₅ = 3 * γ * (R₃ * R₅) := by rfl

/-- Evaluation of `sbCoeffK8`. -/
@[simp, grind =] theorem sbCoeffK8_apply (γ R₃ R₅ : ℝ) :
    sbCoeffK8 γ R₃ R₅ = 3 * γ * (R₃ * R₅) := by rfl

/-- Tenth-harmonic parametric stiffness `K₁₀ = 3 * γ * (R₅ ^ 2 / 2)`. -/
noncomputable def sbCoeffK10 (γ R₅ : ℝ) : ℝ := 3 * γ * (R₅ ^ 2 / 2)

/-- Definitional unfolding of `sbCoeffK10`. -/
theorem sbCoeffK10_def (γ R₅ : ℝ) : sbCoeffK10 γ R₅ = 3 * γ * (R₅ ^ 2 / 2) := by rfl

/-- Evaluation of `sbCoeffK10`. -/
@[simp, grind =] theorem sbCoeffK10_apply (γ R₅ : ℝ) :
    sbCoeffK10 γ R₅ = 3 * γ * (R₅ ^ 2 / 2) := by rfl

private lemma cos_sq_eq_half_add (x : ℝ) :
    Real.cos x ^ 2 = (1 + Real.cos (2 * x)) / 2 := by
  linarith [Real.cos_two_mul x]

private lemma two_mul_cos_mul_cos_eq (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (b - a) + Real.cos (a + b) := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Exact five-harmonic cosine expansion of the inter-well variational stiffness
`-ωn ^ 2 + 3 * γ * Y ^ 2` along `Y = oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t`. -/
theorem interWellVariationalCoeff_eq_fourier (ωn γ R₁ R₃ R₅ Ω ψ₀ t : ℝ) :
    let θ := Ω * t - ψ₀;
    -ωn ^ 2 + 3 * γ * oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t ^ 2 =
      sbCoeffK0 ωn γ R₁ R₃ R₅ +
        sbCoeffK2 γ R₁ R₃ R₅ * Real.cos (2 * θ) +
        sbCoeffK4 γ R₁ R₃ R₅ * Real.cos (4 * θ) +
        sbCoeffK6 γ R₁ R₃ R₅ * Real.cos (6 * θ) +
        sbCoeffK8 γ R₃ R₅ * Real.cos (8 * θ) +
        sbCoeffK10 γ R₅ * Real.cos (10 * θ) := by
  intro θ
  rw [oddHarmonicResponse_apply, sbCoeffK0_def, sbCoeffK2_def, sbCoeffK4_def, sbCoeffK6_def,
    sbCoeffK8_def, sbCoeffK10_def]
  have h1 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := cos_sq_eq_half_add θ
  have h3 : Real.cos (3 * θ) ^ 2 = (1 + Real.cos (6 * θ)) / 2 := by
    simpa [show 2 * (3 * θ) = 6 * θ by ring] using cos_sq_eq_half_add (3 * θ)
  have h5 : Real.cos (5 * θ) ^ 2 = (1 + Real.cos (10 * θ)) / 2 := by
    simpa [show 2 * (5 * θ) = 10 * θ by ring] using cos_sq_eq_half_add (5 * θ)
  have h13 : 2 * Real.cos θ * Real.cos (3 * θ) = Real.cos (2 * θ) + Real.cos (4 * θ) := by
    simpa [show 3 * θ - θ = 2 * θ by ring, show θ + 3 * θ = 4 * θ by ring] using
      two_mul_cos_mul_cos_eq θ (3 * θ)
  have h15 : 2 * Real.cos θ * Real.cos (5 * θ) = Real.cos (4 * θ) + Real.cos (6 * θ) := by
    simpa [show 5 * θ - θ = 4 * θ by ring, show θ + 5 * θ = 6 * θ by ring] using
      two_mul_cos_mul_cos_eq θ (5 * θ)
  have h35 : 2 * Real.cos (3 * θ) * Real.cos (5 * θ) = Real.cos (2 * θ) + Real.cos (8 * θ) := by
    simpa [show 5 * θ - 3 * θ = 2 * θ by ring, show 3 * θ + 5 * θ = 8 * θ by ring] using
      two_mul_cos_mul_cos_eq (3 * θ) (5 * θ)
  change -ωn ^ 2 + 3 * γ * (R₁ * Real.cos θ + R₃ * Real.cos (3 * θ) + R₅ * Real.cos (5 * θ)) ^ 2 =
    _
  linear_combination
    3 * γ * R₁ ^ 2 * h1 + 3 * γ * R₃ ^ 2 * h3 + 3 * γ * R₅ ^ 2 * h5 +
      3 * γ * R₁ * R₃ * h13 + 3 * γ * R₁ * R₅ * h15 + 3 * γ * R₃ * R₅ * h35

/-- Five-harmonic even-cosine parametric stiffness function `f(t)` driving the inter-well
variational Hill equation. -/
noncomputable def sbParametricExcitation (K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀ t : ℝ) : ℝ :=
  K₀ + K₂ * Real.cos (2 * (Ω * t - ψ₀)) + K₄ * Real.cos (4 * (Ω * t - ψ₀)) +
    K₆ * Real.cos (6 * (Ω * t - ψ₀)) + K₈ * Real.cos (8 * (Ω * t - ψ₀)) +
    K₁₀ * Real.cos (10 * (Ω * t - ψ₀))

/-- Definitional unfolding of `sbParametricExcitation`. -/
theorem sbParametricExcitation_def (K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀ t : ℝ) :
    sbParametricExcitation K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀ t =
      K₀ + K₂ * Real.cos (2 * (Ω * t - ψ₀)) + K₄ * Real.cos (4 * (Ω * t - ψ₀)) +
        K₆ * Real.cos (6 * (Ω * t - ψ₀)) + K₈ * Real.cos (8 * (Ω * t - ψ₀)) +
        K₁₀ * Real.cos (10 * (Ω * t - ψ₀)) := by rfl

/-- Evaluation of `sbParametricExcitation`. -/
@[simp, grind =] theorem sbParametricExcitation_apply (K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀ t : ℝ) :
    sbParametricExcitation K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀ t =
      K₀ + K₂ * Real.cos (2 * (Ω * t - ψ₀)) + K₄ * Real.cos (4 * (Ω * t - ψ₀)) +
        K₆ * Real.cos (6 * (Ω * t - ψ₀)) + K₈ * Real.cos (8 * (Ω * t - ψ₀)) +
        K₁₀ * Real.cos (10 * (Ω * t - ψ₀)) := by rfl

/-- Reformulation of `interWellVariationalCoeff_eq_fourier` in terms of
`sbParametricExcitation`. -/
theorem interWellVariationalCoeff_eq_sbParametricExcitation (ωn γ R₁ R₃ R₅ Ω ψ₀ t : ℝ) :
    -ωn ^ 2 + 3 * γ * oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t ^ 2 =
      sbParametricExcitation (sbCoeffK0 ωn γ R₁ R₃ R₅) (sbCoeffK2 γ R₁ R₃ R₅)
        (sbCoeffK4 γ R₁ R₃ R₅) (sbCoeffK6 γ R₁ R₃ R₅) (sbCoeffK8 γ R₃ R₅)
        (sbCoeffK10 γ R₅) Ω ψ₀ t := by
  rw [sbParametricExcitation_def]
  exact interWellVariationalCoeff_eq_fourier ωn γ R₁ R₃ R₅ Ω ψ₀ t

/-- Continuity of the five-harmonic parametric excitation `sbParametricExcitation`. -/
theorem continuous_sbParametricExcitation (K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀ : ℝ) :
    Continuous (sbParametricExcitation K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀) := by
  have hfn : sbParametricExcitation K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀ = fun t ↦
      K₀ + K₂ * Real.cos (2 * (Ω * t - ψ₀)) + K₄ * Real.cos (4 * (Ω * t - ψ₀)) +
        K₆ * Real.cos (6 * (Ω * t - ψ₀)) + K₈ * Real.cos (8 * (Ω * t - ψ₀)) +
        K₁₀ * Real.cos (10 * (Ω * t - ψ₀)) :=
    funext (sbParametricExcitation_def K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀)
  rw [hfn]; fun_prop

private lemma cos_even_mul_add_halfPeriod {Ω : ℝ} (hΩ : Ω ≠ 0) (k : ℕ) (c ψ₀ t : ℝ)
    (hc : c = 2 * (k : ℝ)) :
    Real.cos (c * (Ω * (t + Real.pi / Ω) - ψ₀)) = Real.cos (c * (Ω * t - ψ₀)) := by
  subst hc
  have hmul : Ω * (Real.pi / Ω) = Real.pi := mul_div_cancel₀ Real.pi hΩ
  rw [show 2 * (k : ℝ) * (Ω * (t + Real.pi / Ω) - ψ₀) =
      2 * (k : ℝ) * (Ω * t - ψ₀) + (k : ℝ) * (2 * Real.pi) by rw [mul_add, hmul]; ring]
  exact Real.cos_periodic.nat_mul k (2 * (k : ℝ) * (Ω * t - ψ₀))

/-- Half-period periodicity of `sbParametricExcitation` with period `T = π / Ω` for `Ω ≠ 0`. -/
theorem periodic_sbParametricExcitation {Ω : ℝ} (hΩ : Ω ≠ 0) (K₀ K₂ K₄ K₆ K₈ K₁₀ ψ₀ : ℝ) :
    Function.Periodic (sbParametricExcitation K₀ K₂ K₄ K₆ K₈ K₁₀ Ω ψ₀) (Real.pi / Ω) := fun t ↦ by
  simp only [sbParametricExcitation_apply,
    cos_even_mul_add_halfPeriod hΩ 1 2 ψ₀ t (by norm_num),
    cos_even_mul_add_halfPeriod hΩ 2 4 ψ₀ t (by norm_num),
    cos_even_mul_add_halfPeriod hΩ 3 6 ψ₀ t (by norm_num),
    cos_even_mul_add_halfPeriod hΩ 4 8 ψ₀ t (by norm_num),
    cos_even_mul_add_halfPeriod hΩ 5 10 ψ₀ t (by norm_num)]

/-! ### `(2 + n) × (2 + n)` and `5 × 5` state-space Floquet matrices -/

/-- `(2 + n) × (2 + n)` block state-space matrix coupling the mechanical variational coordinates
`(p, p')` to an `n`-state radiation memory realization `(A_r, B_r, C_r)` with radiation weight `δ₁`,
viscous damping `δ₂`, and parametric stiffness `f(t)`. -/
noncomputable def floquetBlockMatrix {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin (2 + n)) (Fin (2 + n)) ℝ :=
  Matrix.of fun i j ↦
    if _hi0 : i.val = 0 then
      if j.val = 1 then 1 else 0
    else if _hi1 : i.val = 1 then
      if _hj0 : j.val = 0 then -f t
      else if _hj1 : j.val = 1 then -δ₂
      else -δ₁ * C_r ⟨j.val - 2, by omega⟩
    else
      if _hj0 : j.val = 0 then 0
      else if _hj1 : j.val = 1 then B_r ⟨i.val - 2, by omega⟩
      else A_r ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

/-- Definitional unfolding of `floquetBlockMatrix`. -/
theorem floquetBlockMatrix_def {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t =
      Matrix.of fun i j ↦
        if _hi0 : i.val = 0 then
          if j.val = 1 then 1 else 0
        else if _hi1 : i.val = 1 then
          if _hj0 : j.val = 0 then -f t
          else if _hj1 : j.val = 1 then -δ₂
          else -δ₁ * C_r ⟨j.val - 2, by omega⟩
        else
          if _hj0 : j.val = 0 then 0
          else if _hj1 : j.val = 1 then B_r ⟨i.val - 2, by omega⟩
          else A_r ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by rfl

/-- Entrywise evaluation of `floquetBlockMatrix`. -/
@[simp, grind =] theorem floquetBlockMatrix_apply {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) (i j : Fin (2 + n)) :
    floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t i j =
      if _hi0 : i.val = 0 then
        if j.val = 1 then 1 else 0
      else if _hi1 : i.val = 1 then
        if _hj0 : j.val = 0 then -f t
        else if _hj1 : j.val = 1 then -δ₂
        else -δ₁ * C_r ⟨j.val - 2, by omega⟩
      else
        if _hj0 : j.val = 0 then 0
        else if _hj1 : j.val = 1 then B_r ⟨i.val - 2, by omega⟩
        else A_r ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by rfl

/-- `5 × 5` ERA state-space Floquet matrix obtained by specializing `floquetBlockMatrix` to the
third-order ERA radiation realization `(eraMatrix μ, eraB, eraC)`. -/
noncomputable def eraFloquetMatrix (μ δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ f t

/-- Definitional unfolding of `eraFloquetMatrix`. -/
theorem eraFloquetMatrix_def (μ δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    eraFloquetMatrix μ δ₁ δ₂ f t = floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ f t := by rfl

/-- Entrywise evaluation of `eraFloquetMatrix`. -/
@[simp, grind =] theorem eraFloquetMatrix_apply (μ δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ)
    (i j : Fin 5) :
    eraFloquetMatrix μ δ₁ δ₂ f t i j =
      floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ f t i j := by rfl

/-- Continuity of `floquetBlockMatrix` whenever the parametric stiffness `f` is continuous. -/
theorem continuous_floquetBlockMatrix {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [floquetBlockMatrix_apply]
  split_ifs <;> first | exact continuous_const | exact hf.neg

/-- Continuity of `eraFloquetMatrix` whenever `f` is continuous. -/
theorem continuous_eraFloquetMatrix (μ δ₁ δ₂ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (eraFloquetMatrix μ δ₁ δ₂ f) :=
  continuous_floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ hf

/-- Periodicity of `floquetBlockMatrix` inherited from `T`-periodicity of `f`. -/
theorem periodic_floquetBlockMatrix {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f) T := fun t ↦ by
  ext i j; simp only [floquetBlockMatrix_apply, hf t]

/-- Periodicity of `eraFloquetMatrix` inherited from `T`-periodicity of `f`. -/
theorem periodic_eraFloquetMatrix (μ δ₁ δ₂ : ℝ) {f : ℝ → ℝ} {T : ℝ} (hf : Function.Periodic f T) :
    Function.Periodic (eraFloquetMatrix μ δ₁ δ₂ f) T :=
  periodic_floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ hf

/-- Row-`0` matrix-vector action of `floquetBlockMatrix` extracts the velocity coordinate. -/
theorem floquetBlockMatrix_mulVec_zero {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) (v : Fin (2 + n) → ℝ) :
    (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t *ᵥ v) (Fin.castAdd n 0) =
      v (Fin.castAdd n 1) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp [floquetBlockMatrix_apply, show ∀ k : Fin n, 2 + k.val ≠ 1 by intro k; omega]

/-- Row-`1` matrix-vector action of `floquetBlockMatrix` evaluates the mechanical acceleration
`-f(t) p - δ₂ p' - δ₁ (C_r ⬝ᵥ x)`. -/
theorem floquetBlockMatrix_mulVec_one {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) (v : Fin (2 + n) → ℝ) :
    (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t *ᵥ v) (Fin.castAdd n 1) =
      -f t * v (Fin.castAdd n 0) - δ₂ * v (Fin.castAdd n 1) -
        δ₁ * (C_r ⬝ᵥ fun k : Fin n ↦ v (Fin.natAdd 2 k)) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [floquetBlockMatrix_apply, Fin.val_castAdd, Fin.val_zero, Fin.val_one,
    Fin.val_natAdd, one_ne_zero, ↓reduceDIte, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and,
    show ∀ k : Fin n, 2 + k.val ≠ 1 by intro k; omega,
    show ∀ k : Fin n, (⟨2 + k.val - 2, by omega⟩ : Fin n) = k by intro k; ext; simp,
    neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Radiation-block matrix-vector action of `floquetBlockMatrix` gives
`(A_r *ᵥ x + p' • B_r) k`. -/
theorem floquetBlockMatrix_mulVec_natAdd {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) (v : Fin (2 + n) → ℝ) (k : Fin n) :
    (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t *ᵥ v) (Fin.natAdd 2 k) =
      (A_r *ᵥ (fun l : Fin n ↦ v (Fin.natAdd 2 l)) + v (Fin.castAdd n 1) • B_r) k := by
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp only [floquetBlockMatrix_apply, Fin.val_castAdd, Fin.val_zero, Fin.val_one,
    Fin.val_natAdd, one_ne_zero, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, false_and, ↓reduceDIte,
    show 2 + k.val ≠ 1 by omega, show ∀ l : Fin n, 2 + l.val ≠ 1 by intro l; omega,
    show (⟨2 + k.val - 2, by omega⟩ : Fin n) = k by ext; simp,
    show ∀ l : Fin n, (⟨2 + l.val - 2, by omega⟩ : Fin n) = l by intro l; ext; simp,
    zero_mul, zero_add]
  ring

/-- Forward reduction from a global state-space trajectory `X'(t) = floquetBlockMatrix ... t *ᵥ X t`
with zero initial radiation memory to the integro-differential Hill equation. -/
theorem hill_integroDiff_of_hasDerivAt_floquetBlockMatrix {n : ℕ}
    (A_r : Matrix (Fin n) (Fin n) ℝ) (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ)
    {X : ℝ → Fin (2 + n) → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t *ᵥ X t) t)
    (hX0 : ∀ k : Fin n, X 0 (Fin.natAdd 2 k) = 0) :
    let p : ℝ → ℝ := fun t ↦ X t (Fin.castAdd n 0);
    let p' : ℝ → ℝ := fun t ↦ X t (Fin.castAdd n 1);
    ∃ p'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt p (p' t) t) ∧
      (∀ t : ℝ, HasDerivAt p' (p'' t) t) ∧
      ∀ t : ℝ,
        p'' t +
          δ₁ * (∫ τ in (0 : ℝ)..t, (C_r ⬝ᵥ (NormedSpace.exp ((t - τ) • A_r) *ᵥ B_r)) * p' τ) +
          δ₂ * p' t + f t * p t = 0 := by
  intro p p'
  let p'' : ℝ → ℝ := fun t ↦
    (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t *ᵥ X t) (Fin.castAdd n 1)
  have hp : ∀ t : ℝ, HasDerivAt p (p' t) t := fun t ↦ by
    have hproj := hasDerivAt_pi.mp (hX t) (Fin.castAdd n 0)
    rwa [floquetBlockMatrix_mulVec_zero] at hproj
  have hp' : ∀ t : ℝ, HasDerivAt p' (p'' t) t := fun t ↦ hasDerivAt_pi.mp (hX t) (Fin.castAdd n 1)
  have hp'_cont : Continuous p' :=
    continuous_iff_continuousAt.mpr fun t ↦ (hp' t).continuousAt
  let x : ℝ → Fin n → ℝ := fun t k ↦ X t (Fin.natAdd 2 k)
  have hx : ∀ t : ℝ, HasDerivAt x (A_r *ᵥ x t + p' t • B_r) t := fun t ↦
    hasDerivAt_pi.mpr fun k ↦ by
      have hk := hasDerivAt_pi.mp (hX t) (Fin.natAdd 2 k)
      rwa [floquetBlockMatrix_mulVec_natAdd] at hk
  refine ⟨p'', hp, hp', fun t ↦ ?_⟩
  have hduhamel := stateSpaceOutput_eq_duhamel_integral A_r B_r C_r hp'_cont (funext hX0) hx t
  have hrow1 := floquetBlockMatrix_mulVec_one A_r B_r C_r δ₁ δ₂ f t (X t)
  dsimp only [p'']
  rw [hrow1, ← hduhamel]
  dsimp only [p, p', x]; ring

open scoped Matrix.Norms.Operator in
private lemma hasDerivAt_duhamelState {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ) (B_r : Fin n → ℝ)
    {u : ℝ → ℝ} (hu : Continuous u) :
    let x : ℝ → Fin n → ℝ := fun t ↦
      NormedSpace.exp (t • A_r) *ᵥ
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • A_r) *ᵥ (u τ • B_r);
    x 0 = 0 ∧ ∀ t : ℝ, HasDerivAt x (A_r *ᵥ x t + u t • B_r) t := by
  intro x
  let g : ℝ → Fin n → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • A_r) *ᵥ (u τ • B_r)
  let I : ℝ → Fin n → ℝ := fun t ↦ ∫ τ in (0 : ℝ)..t, g τ
  let Eneg : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ NormedSpace.exp ((-τ) • A_r)
  have hnegE_deriv : ∀ τ : ℝ, HasDerivAt Eneg (-(Eneg τ * A_r)) τ := fun τ ↦ by
    have h := (hasDerivAt_exp_smul_const A_r (-τ)).scomp τ (hasDerivAt_neg τ)
    refine h.congr_deriv ?_
    simp [Eneg]; rfl
  have hEneg_entry : ∀ i j : Fin n, Continuous (fun τ : ℝ ↦ Eneg τ i j) := fun i j ↦ by
    let pᵢ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ Fin n → ℝ) i
    let pⱼ : (Fin n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j
    exact continuous_iff_continuousAt.mpr fun τ ↦
      ((pⱼ.comp pᵢ).hasFDerivAt.comp_hasDerivAt τ (hnegE_deriv τ)).continuousAt
  have hg_cont : Continuous g := by
    refine continuous_pi fun i ↦ ?_
    have hE : ∀ j : Fin n, Continuous (fun τ : ℝ ↦ Eneg τ i j) := hEneg_entry i
    simp only [g, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    change Continuous fun τ ↦ ∑ j : Fin n, Eneg τ i j * (u τ * B_r j)
    fun_prop
  have hI_deriv : ∀ t : ℝ, HasDerivAt I (g t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
  have hE_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A_r))
        (A_r * NormedSpace.exp (t • A_r)) t := fun t ↦
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) A_r t
  refine ⟨by simp [x], fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
  have hI_j : ∀ j : Fin n, HasDerivAt (fun s : ℝ ↦ I s j) (g t j) t := fun j ↦
    hasDerivAt_pi.mp (hI_deriv t) j
  have hE_ij : ∀ j : Fin n,
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A_r) i j)
        ((A_r * NormedSpace.exp (t • A_r)) i j) t := fun j ↦ by
    let pᵢ : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ Fin n → ℝ) i
    let pⱼ : (Fin n → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) j
    exact (pⱼ.comp pᵢ).hasFDerivAt.comp_hasDerivAt t (hE_deriv t)
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ j : Fin n, NormedSpace.exp (s • A_r) i j * I s j)
        (∑ j : Fin n,
          ((A_r * NormedSpace.exp (t • A_r)) i j * I t j +
            NormedSpace.exp (t • A_r) i j * g t j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (hE_ij j).fun_mul (hI_j j)
  refine hsum.congr_deriv ?_
  have hcomm : Commute (t • A_r) ((-t) • A_r) :=
    ((Commute.refl A_r).smul_left t).smul_right (-t)
  have hvec : (A_r * NormedSpace.exp (t • A_r)) *ᵥ I t + NormedSpace.exp (t • A_r) *ᵥ g t =
      A_r *ᵥ x t + u t • B_r := by
    dsimp only [x, g, I]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      ← Matrix.exp_add_of_commute (t • A_r) ((-t) • A_r) hcomm,
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  simpa only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib] using congrFun hvec i

/-- Exact equivalence between the integro-differential Hill equation and the `(2 + n) × (2 + n)`
block state-space system `X'(t) = floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t *ᵥ X t` with zero
initial radiation memory. -/
theorem exists_hasDerivAt_floquetBlockMatrix_iff_hill_integroDiff {n : ℕ}
    (A_r : Matrix (Fin n) (Fin n) ℝ) (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ)
    {p p' p'' : ℝ → ℝ} (hp : ∀ t : ℝ, HasDerivAt p (p' t) t)
    (hp' : ∀ t : ℝ, HasDerivAt p' (p'' t) t) :
    (∀ t : ℝ,
      p'' t +
        δ₁ * (∫ τ in (0 : ℝ)..t, (C_r ⬝ᵥ (NormedSpace.exp ((t - τ) • A_r) *ᵥ B_r)) * p' τ) +
        δ₂ * p' t + f t * p t = 0) ↔
      ∃ X : ℝ → Fin (2 + n) → ℝ,
        (∀ t : ℝ, X t (Fin.castAdd n 0) = p t) ∧
        (∀ t : ℝ, X t (Fin.castAdd n 1) = p' t) ∧
        (∀ k : Fin n, X 0 (Fin.natAdd 2 k) = 0) ∧
        ∀ t : ℝ, HasDerivAt X (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t *ᵥ X t) t := by
  constructor
  · intro hhill
    have hp'_cont : Continuous p' :=
      continuous_iff_continuousAt.mpr fun t ↦ (hp' t).continuousAt
    let x : ℝ → Fin n → ℝ := fun t ↦
      NormedSpace.exp (t • A_r) *ᵥ
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp ((-τ) • A_r) *ᵥ (p' τ • B_r)
    obtain ⟨hx0, hx_deriv⟩ := hasDerivAt_duhamelState A_r B_r hp'_cont
    let X : ℝ → Fin (2 + n) → ℝ := fun t i ↦
      if _hi0 : i.val = 0 then p t
      else if _hi1 : i.val = 1 then p' t
      else x t ⟨i.val - 2, by omega⟩
    have hX0_val : ∀ t, X t (Fin.castAdd n 0) = p t := fun t ↦ by
      dsimp only [X]; rw [dite_eq_left (by simp)]
    have hX1_val : ∀ t, X t (Fin.castAdd n 1) = p' t := fun t ↦ by
      dsimp only [X]; rw [dite_eq_right (by simp), dite_eq_left (by simp)]
    have hX_rad : ∀ t (k : Fin n), X t (Fin.natAdd 2 k) = x t k := fun t k ↦ by
      dsimp only [X]
      rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
      congr 1; ext; simp
    refine ⟨X, hX0_val, hX1_val, fun k ↦ by rw [hX_rad]; exact congrFun hx0 k,
      fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_⟩
    by_cases hi0 : i.val = 0
    · have hi : i = Fin.castAdd n 0 := Fin.ext hi0
      subst hi
      rw [show (fun s ↦ X s (Fin.castAdd n 0)) = p from funext hX0_val,
        floquetBlockMatrix_mulVec_zero, hX1_val]
      exact hp t
    · by_cases hi1 : i.val = 1
      · have hi : i = Fin.castAdd n 1 := Fin.ext hi1
        subst hi
        rw [show (fun s ↦ X s (Fin.castAdd n 1)) = p' from funext hX1_val,
          floquetBlockMatrix_mulVec_one, hX0_val, hX1_val,
          show (fun k : Fin n ↦ X t (Fin.natAdd 2 k)) = x t from funext (hX_rad t),
          stateSpaceOutput_eq_duhamel_integral A_r B_r C_r hp'_cont hx0 hx_deriv t]
        exact (hp' t).congr_deriv (by linarith [hhill t])
      · obtain ⟨k, rfl⟩ : ∃ k : Fin n, i = Fin.natAdd 2 k :=
          ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [show (fun s ↦ X s (Fin.natAdd 2 k)) = fun s ↦ x s k from funext fun s ↦ hX_rad s k,
          floquetBlockMatrix_mulVec_natAdd, hX1_val,
          show (fun l : Fin n ↦ X t (Fin.natAdd 2 l)) = x t from funext (hX_rad t)]
        exact hasDerivAt_pi.mp (hx_deriv t) k
  · rintro ⟨X, hX0, hX1, hXrad0, hX_deriv⟩
    obtain ⟨q'', _, hq', hq_eq⟩ :=
      hill_integroDiff_of_hasDerivAt_floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f hX_deriv hXrad0
    have hp_eq : (fun t ↦ X t (Fin.castAdd n 0)) = p := funext hX0
    have hp'_eq : (fun t ↦ X t (Fin.castAdd n 1)) = p' := funext hX1
    intro t
    have hq''_eq : q'' t = p'' t := (hp'_eq ▸ hq' t).unique (hp' t)
    have ht := hq_eq t
    rw [hp_eq, hp'_eq, hq''_eq] at ht
    exact ht

/-- Specialization of `hill_integroDiff_of_hasDerivAt_floquetBlockMatrix` to the `5 × 5` ERA
Floquet system, identifying the convolution kernel with `eraKernelExact μ`. -/
theorem hill_integroDiff_of_hasDerivAt_eraFloquet (μ δ₁ δ₂ : ℝ) (f : ℝ → ℝ)
    {X : ℝ → Fin 5 → ℝ}
    (hX : ∀ t : ℝ, HasDerivAt X (eraFloquetMatrix μ δ₁ δ₂ f t *ᵥ X t) t)
    (hX0 : ∀ k : Fin 3, X 0 (Fin.natAdd 2 k) = 0) :
    ∃ p'' : ℝ → ℝ,
      (∀ t : ℝ, HasDerivAt (fun s ↦ X s 0) (X t 1) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s ↦ X s 1) (p'' t) t) ∧
      ∀ t : ℝ,
        p'' t +
          δ₁ * (∫ τ in (0 : ℝ)..t, eraKernelExact μ (t - τ) * X τ 1) +
          δ₂ * X t 1 + f t * X t 0 = 0 := by
  have hX' : ∀ t : ℝ, HasDerivAt X
      (floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ f t *ᵥ X t) t := fun t ↦ by
    simpa only [eraFloquetMatrix_def] using hX t
  have h0 : Fin.castAdd 3 (0 : Fin 2) = (0 : Fin 5) := rfl
  have h1 : Fin.castAdd 3 (1 : Fin 2) = (1 : Fin 5) := rfl
  simpa only [eraKernelExact_apply, h0, h1] using
    hill_integroDiff_of_hasDerivAt_floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ f hX' hX0

/-- Full equivalence between the integro-differential Hill equation with exact ERA radiation kernel
`eraKernelExact μ` and the `5 × 5` ERA state-space Floquet ODE. -/
theorem exists_hasDerivAt_eraFloquet_iff_hill_integroDiff (μ δ₁ δ₂ : ℝ) (f : ℝ → ℝ)
    {p p' p'' : ℝ → ℝ} (hp : ∀ t : ℝ, HasDerivAt p (p' t) t)
    (hp' : ∀ t : ℝ, HasDerivAt p' (p'' t) t) :
    (∀ t : ℝ,
      p'' t + δ₁ * (∫ τ in (0 : ℝ)..t, eraKernelExact μ (t - τ) * p' τ) +
        δ₂ * p' t + f t * p t = 0) ↔
      ∃ X : ℝ → Fin 5 → ℝ,
        (∀ t : ℝ, X t 0 = p t) ∧
        (∀ t : ℝ, X t 1 = p' t) ∧
        (∀ k : Fin 3, X 0 (Fin.natAdd 2 k) = 0) ∧
        ∀ t : ℝ, HasDerivAt X (eraFloquetMatrix μ δ₁ δ₂ f t *ᵥ X t) t := by
  have h0 : Fin.castAdd 3 (0 : Fin 2) = (0 : Fin 5) := rfl
  have h1 : Fin.castAdd 3 (1 : Fin 2) = (1 : Fin 5) := rfl
  simpa only [eraKernelExact_apply, eraFloquetMatrix_def, h0, h1] using
    exists_hasDerivAt_floquetBlockMatrix_iff_hill_integroDiff (eraMatrix μ) eraB eraC δ₁ δ₂ f
      hp hp'

/-! ### Fundamental matrix solution, monodromy matrix, and Liouville determinant -/

section Monodromy

open scoped Matrix.Norms.Operator

/-- Principal fundamental matrix solution `Φ(t)` of `Φ'(t) = A(t) * Φ(t)` with `Φ(0) = 1`. -/
noncomputable def floquetFundamentalMatrix {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft A t

/-- Definitional unfolding of `floquetFundamentalMatrix`. -/
theorem floquetFundamentalMatrix_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    floquetFundamentalMatrix A t = TauCeti.dysonSeriesLeft A t := by rfl

/-- Evaluation of `floquetFundamentalMatrix`. -/
@[simp, grind =] theorem floquetFundamentalMatrix_apply {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    floquetFundamentalMatrix A t = TauCeti.dysonSeriesLeft A t := by rfl

/-- Monodromy matrix `C = monodromyOp A T 0` mapping `Φ(0)` to `Φ(T)` over period `T`. -/
noncomputable def floquetMonodromy {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.monodromyOp A T 0

/-- Definitional unfolding of `floquetMonodromy`. -/
theorem floquetMonodromy_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    floquetMonodromy A T = TauCeti.monodromyOp A T 0 := by rfl

/-- Evaluation of `floquetMonodromy`. -/
@[simp, grind =] theorem floquetMonodromy_apply {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    floquetMonodromy A T = TauCeti.monodromyOp A T 0 := by rfl

/-- Initial condition `Φ(0) = 1` of the fundamental matrix solution. -/
theorem floquetFundamentalMatrix_zero {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    floquetFundamentalMatrix A 0 = 1 := by
  rw [floquetFundamentalMatrix_def, TauCeti.dysonSeriesLeft_zero]

/-- Matrix differential equation `Φ'(t) = A(t) * Φ(t)` for continuous `A`. -/
theorem hasDerivAt_floquetFundamentalMatrix {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) (t : ℝ) :
    HasDerivAt (floquetFundamentalMatrix A) (A t * floquetFundamentalMatrix A t) t := by
  rw [show floquetFundamentalMatrix A = TauCeti.dysonSeriesLeft A from
    funext (floquetFundamentalMatrix_def A)]
  exact TauCeti.hasDerivAt_dysonSeriesLeft hA t

/-- Identification `C = Φ(T)` of the monodromy matrix with the fundamental matrix at `t = T`. -/
theorem floquetMonodromy_eq_fundamentalMatrix {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    floquetMonodromy A T = floquetFundamentalMatrix A T := by
  rw [floquetMonodromy_def, floquetFundamentalMatrix_def, TauCeti.monodromyOp_zero_right]

/-- Floquet shift identity `Φ(t + T) = Φ(t) * C` for continuous `T`-periodic `A`. -/
theorem floquetFundamentalMatrix_add_period {n : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hA : Continuous A) {T : ℝ} (hper : Function.Periodic A T) (t : ℝ) :
    floquetFundamentalMatrix A (t + T) = floquetFundamentalMatrix A t * floquetMonodromy A T := by
  rw [floquetMonodromy_eq_fundamentalMatrix, floquetFundamentalMatrix_def,
    floquetFundamentalMatrix_def, floquetFundamentalMatrix_def]
  exact TauCeti.dysonSeriesLeft_add_of_periodic hA hper t

/-- Trace of the `(2 + n) × (2 + n)` Floquet block matrix equals `-δ₂ + A_r.trace`, independent of
the parametric stiffness `f(t)`. -/
theorem trace_floquetBlockMatrix {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f t).trace = -δ₂ + A_r.trace := by
  simp only [Matrix.trace, Matrix.diag]
  rw [Fin.sum_univ_add, Fin.sum_univ_two]
  simp [floquetBlockMatrix_apply, show ∀ k : Fin n, 2 + k.val ≠ 1 by intro k; omega]

/-- Trace of the scaled `3 × 3` ERA state matrix `eraMatrix μ` equals `-3 * μ`. -/
theorem trace_eraMatrix (μ : ℝ) : (eraMatrix μ).trace = -3 * μ := by
  rw [eraMatrix_def, Matrix.trace_smul, smul_eq_mul, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag, eraBaseMatrix_def, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num; ring

/-- Trace of the `5 × 5` ERA Floquet matrix equals `-δ₂ - 3 * μ`, independent of `f(t)`. -/
theorem trace_eraFloquetMatrix (μ δ₁ δ₂ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (eraFloquetMatrix μ δ₁ δ₂ f t).trace = -δ₂ - 3 * μ := by
  rw [eraFloquetMatrix_def, trace_floquetBlockMatrix, trace_eraMatrix]; ring

/-- Liouville determinant formula for the monodromy matrix of a continuous `T`-periodic
`(2 + n) × (2 + n)` Floquet block system. -/
theorem det_floquetMonodromy_block {n : ℕ} (A_r : Matrix (Fin n) (Fin n) ℝ)
    (B_r C_r : Fin n → ℝ) (δ₁ δ₂ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ}
    (hper : Function.Periodic f T) :
    (floquetMonodromy (floquetBlockMatrix A_r B_r C_r δ₁ δ₂ f) T).det =
      Real.exp ((-δ₂ + A_r.trace) * T) := by
  rw [floquetMonodromy_def,
    TauCeti.det_monodromyOp_eq_exp_integral_trace
      (continuous_floquetBlockMatrix A_r B_r C_r δ₁ δ₂ hf)
      (periodic_floquetBlockMatrix A_r B_r C_r δ₁ δ₂ hper) 0]
  simp only [trace_floquetBlockMatrix, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    mul_comm]

/-- Liouville determinant formula for the `5 × 5` ERA monodromy matrix:
`(floquetMonodromy (eraFloquetMatrix μ δ₁ δ₂ f) T).det = Real.exp ((-δ₂ - 3 * μ) * T)`. -/
theorem det_floquetMonodromy_era (μ δ₁ δ₂ : ℝ) {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ}
    (hper : Function.Periodic f T) :
    (floquetMonodromy (eraFloquetMatrix μ δ₁ δ₂ f) T).det = Real.exp ((-δ₂ - 3 * μ) * T) := by
  rw [show eraFloquetMatrix μ δ₁ δ₂ f = floquetBlockMatrix (eraMatrix μ) eraB eraC δ₁ δ₂ f from
      funext (eraFloquetMatrix_def μ δ₁ δ₂ f),
    det_floquetMonodromy_block (eraMatrix μ) eraB eraC δ₁ δ₂ hf hper, trace_eraMatrix]
  congr 1; ring

/-- Dissipative phase-space volume contraction for the `5 × 5` ERA monodromy matrix over period
`T = π / Ω`: when `0 < μ`, `0 ≤ δ₂`, and `0 < Ω`, the monodromy determinant satisfies
`0 < det(C) < 1`. -/
theorem det_floquetMonodromy_era_pos_lt_one {μ δ₂ Ω : ℝ} (hμ : 0 < μ) (hδ₂ : 0 ≤ δ₂)
    (hΩ : 0 < Ω) (δ₁ : ℝ) {f : ℝ → ℝ} (hf : Continuous f)
    (hper : Function.Periodic f (Real.pi / Ω)) :
    0 < (floquetMonodromy (eraFloquetMatrix μ δ₁ δ₂ f) (Real.pi / Ω)).det ∧
      (floquetMonodromy (eraFloquetMatrix μ δ₁ δ₂ f) (Real.pi / Ω)).det < 1 := by
  rw [det_floquetMonodromy_era μ δ₁ δ₂ hf hper]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr
    (mul_neg_of_neg_of_pos (by linarith) (div_pos Real.pi_pos hΩ))⟩

/-! ### Symmetry-breaking `λ = 1` bifurcation criterion and odd-symmetry breaking -/

/-- Symmetry-breaking bifurcation locus (`λ = 1` Floquet multiplier): the monodromy matrix
`floquetMonodromy A T` admits a nonzero eigenvector with eigenvalue `1`. -/
def IsSymmetryBreakingLocus {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) : Prop :=
  ∃ v : Fin n → ℝ, v ≠ 0 ∧ floquetMonodromy A T *ᵥ v = v

/-- Definitional unfolding of `IsSymmetryBreakingLocus`. -/
theorem isSymmetryBreakingLocus_def {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    IsSymmetryBreakingLocus A T = (∃ v : Fin n → ℝ, v ≠ 0 ∧ floquetMonodromy A T *ᵥ v = v) := by
  rfl

/-- Characterization of `IsSymmetryBreakingLocus`. -/
@[simp, grind =] theorem isSymmetryBreakingLocus_iff {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    IsSymmetryBreakingLocus A T ↔ ∃ v : Fin n → ℝ, v ≠ 0 ∧ floquetMonodromy A T *ᵥ v = v := by
  rfl

/-- Determinant criterion for `IsSymmetryBreakingLocus`: `λ = 1` is a Floquet multiplier if and
only if `(1 - floquetMonodromy A T).det = 0`. -/
theorem isSymmetryBreakingLocus_iff_det_sub_eq_zero {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    IsSymmetryBreakingLocus A T ↔ (1 - floquetMonodromy A T).det = 0 := by
  rw [isSymmetryBreakingLocus_iff, ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

/-- Characteristic-polynomial criterion for `IsSymmetryBreakingLocus`: `λ = 1` is a Floquet
multiplier if and only if `1` is a root of `(floquetMonodromy A T).charpoly`. -/
theorem isSymmetryBreakingLocus_iff_charpoly_isRoot_one {n : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (T : ℝ) :
    IsSymmetryBreakingLocus A T ↔ (floquetMonodromy A T).charpoly.IsRoot 1 := by
  rw [isSymmetryBreakingLocus_iff_det_sub_eq_zero, Polynomial.IsRoot, Matrix.charpoly]
  have hmap :=
    (Polynomial.evalRingHom (1 : ℝ)).map_det (Matrix.charmatrix (floquetMonodromy A T))
  have hmat :
      (Polynomial.evalRingHom (1 : ℝ)).mapMatrix (Matrix.charmatrix (floquetMonodromy A T)) =
        1 - floquetMonodromy A T := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Matrix.charmatrix_apply_eq]
    · simp [hij]
  rw [hmat] at hmap
  change Polynomial.eval (1 : ℝ) (Matrix.charmatrix (floquetMonodromy A T)).det = _ at hmap
  rw [hmap]

/-- Floquet symmetry-breaking theorem: for a continuous `T`-periodic matrix path `A`,
`IsSymmetryBreakingLocus A T` holds if and only if `X'(t) = A(t) *ᵥ X(t)` admits a nonzero
`T`-periodic solution `X(t + T) = X(t)`. -/
theorem isSymmetryBreakingLocus_iff_exists_periodic_sol {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {T : ℝ}
    (hper : Function.Periodic A T) :
    IsSymmetryBreakingLocus A T ↔
      ∃ X : ℝ → Fin n → ℝ, X ≠ 0 ∧ (∀ t : ℝ, HasDerivAt X (A t *ᵥ X t) t) ∧
        Function.Periodic X T := by
  have htw := TauCeti.exists_ne_zero_hasDerivAt_mulVec_and_add_eq_smul_iff hA hper 1
  simp only [one_smul] at htw
  rw [isSymmetryBreakingLocus_iff, floquetMonodromy_def, TauCeti.monodromyOp_zero_right]
  exact htw.symm

/-- Exact half-period antisymmetry of `oddHarmonicResponse`: for `Ω ≠ 0`, shifting time by
`π / Ω` negates `oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀`. -/
theorem oddHarmonicResponse_add_halfPeriod {Ω : ℝ} (hΩ : Ω ≠ 0) (R₁ R₃ R₅ ψ₀ t : ℝ) :
    oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ (t + Real.pi / Ω) =
      -oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t := by
  have hmul : Ω * (Real.pi / Ω) = Real.pi := mul_div_cancel₀ Real.pi hΩ
  have h1 : Real.cos (Ω * (t + Real.pi / Ω) - ψ₀) = -Real.cos (Ω * t - ψ₀) := by
    rw [show Ω * (t + Real.pi / Ω) - ψ₀ = (Ω * t - ψ₀) + Real.pi by rw [mul_add, hmul]; ring]
    exact Real.cos_add_pi _
  have h3 : Real.cos (3 * (Ω * (t + Real.pi / Ω) - ψ₀)) = -Real.cos (3 * (Ω * t - ψ₀)) := by
    rw [show 3 * (Ω * (t + Real.pi / Ω) - ψ₀) = (3 * (Ω * t - ψ₀) + 2 * Real.pi) + Real.pi by
      rw [mul_add, hmul]; ring, Real.cos_add_pi, Real.cos_add_two_pi]
  have h5 : Real.cos (5 * (Ω * (t + Real.pi / Ω) - ψ₀)) = -Real.cos (5 * (Ω * t - ψ₀)) := by
    rw [show 5 * (Ω * (t + Real.pi / Ω) - ψ₀) =
        (5 * (Ω * t - ψ₀) + (2 : ℕ) * (2 * Real.pi)) + Real.pi by
      rw [mul_add, hmul]; push_cast; ring, Real.cos_add_pi, Real.cos_periodic.nat_mul 2]
  simp only [oddHarmonicResponse_apply, h1, h3, h5]; ring

/-- Exact half-period antisymmetry of the steady-state inter-well response `interWellResponse`. -/
theorem interWellResponse_add_halfPeriod {Ω : ℝ} (hΩ : Ω ≠ 0) (a₀ ψ₀ γ ωn t : ℝ) :
    interWellResponse a₀ Ω ψ₀ γ ωn (t + Real.pi / Ω) =
      -interWellResponse a₀ Ω ψ₀ γ ωn t := by
  have h := congrFun (interWellResponse_eq_oddHarmonicResponse a₀ Ω ψ₀ γ ωn)
  rw [h, h]
  exact oddHarmonicResponse_add_halfPeriod hΩ _ _ _ ψ₀ t

/-- Adding a `(π / Ω)`-periodic variational perturbation `p` to `oddHarmonicResponse` yields
half-period sum `2 * p t`. -/
theorem oddHarmonicResponse_add_periodic_breaks_halfPeriod {Ω : ℝ} (hΩ : Ω ≠ 0)
    (R₁ R₃ R₅ ψ₀ : ℝ) {p : ℝ → ℝ} (hp : Function.Periodic p (Real.pi / Ω)) (t : ℝ) :
    (oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ (t + Real.pi / Ω) + p (t + Real.pi / Ω)) +
        (oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t + p t) = 2 * p t := by
  rw [oddHarmonicResponse_add_halfPeriod hΩ, hp t]; ring

/-- Any `(π / Ω)`-periodic perturbation `p` with `p t₀ ≠ 0` strictly breaks the half-period
antisymmetry of `oddHarmonicResponse`. -/
theorem not_halfPeriod_antisym_of_periodic_perturbation {Ω : ℝ} (hΩ : Ω ≠ 0)
    (R₁ R₃ R₅ ψ₀ : ℝ) {p : ℝ → ℝ} (hp : Function.Periodic p (Real.pi / Ω))
    {t₀ : ℝ} (hpt : p t₀ ≠ 0) :
    oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ (t₀ + Real.pi / Ω) + p (t₀ + Real.pi / Ω) ≠
      -(oddHarmonicResponse R₁ R₃ R₅ Ω ψ₀ t₀ + p t₀) := by
  intro heq
  have hsum := oddHarmonicResponse_add_periodic_breaks_halfPeriod hΩ R₁ R₃ R₅ ψ₀ hp t₀
  rw [heq, neg_add_cancel] at hsum
  exact hpt (by linarith)

/-! ### Non-vacuity and sharpness witnesses -/

private lemma periodic_eraHomogeneous_eq_zero {μ T : ℝ} (hμ : 0 < μ) (hT : 0 < T)
    {x : ℝ → Fin 3 → ℝ} (hx : ∀ t : ℝ, HasDerivAt x (eraMatrix μ *ᵥ x t) t)
    (hper : Function.Periodic x T) :
    ∀ t : ℝ, x t = 0 := by
  have hdyson : ∀ t : ℝ, TauCeti.dysonSeriesLeft (fun _ : ℝ ↦ eraMatrix μ) t = eraExp μ t :=
    fun t ↦ by
      have huniq := TauCeti.eq_dysonSeriesLeft_mul (p := fun _ : ℝ ↦ eraMatrix μ)
        continuous_const (fun s ↦ hasDerivAt_eraExp μ s) t
      simpa only [eraExp_zero, mul_one] using huniq.symm
  have hx_eq : ∀ t : ℝ, x t = eraExp μ t *ᵥ x 0 := fun t ↦ by
    rw [← hdyson t]
    exact TauCeti.eq_dysonSeriesLeft_mulVec (A := fun _ : ℝ ↦ eraMatrix μ) continuous_const hx t
  set K : Matrix (Fin 3) (Fin 3) ℝ := eraBaseMatrix + 1
  let C : ℝ := ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x 0‖ + ‖K *ᵥ x 0‖ + 2 * ‖K ^ 2 *ᵥ x 0‖
  have hbound : ∀ t : ℝ, ‖x t‖ ≤ Real.exp (-μ * t) * C := fun t ↦ by
    rw [hx_eq t, eraExp_def]
    dsimp only
    rw [Matrix.smul_mulVec, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
    have h1 : ‖Real.sin (μ * t) • (K *ᵥ x 0)‖ ≤ ‖K *ᵥ x 0‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    have h2 : ‖(1 - Real.cos (μ * t)) • (K ^ 2 *ᵥ x 0)‖ ≤ 2 * ‖K ^ 2 *ᵥ x 0‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hcos : |1 - Real.cos (μ * t)| ≤ 2 := by
        have habs := abs_sub_le (1 : ℝ) 0 (Real.cos (μ * t))
        simp only [sub_zero, zero_sub, abs_one, abs_neg] at habs
        linarith [Real.abs_cos_le_one (μ * t)]
      exact mul_le_mul_of_nonneg_right hcos (norm_nonneg _)
    calc
      ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x 0 + Real.sin (μ * t) • (K *ᵥ x 0) +
          (1 - Real.cos (μ * t)) • (K ^ 2 *ᵥ x 0)‖
        ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x 0 + Real.sin (μ * t) • (K *ᵥ x 0)‖ +
            ‖(1 - Real.cos (μ * t)) • (K ^ 2 *ᵥ x 0)‖ := norm_add_le _ _
      _ ≤ ‖(1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x 0‖ + ‖Real.sin (μ * t) • (K *ᵥ x 0)‖ +
            ‖(1 - Real.cos (μ * t)) • (K ^ 2 *ᵥ x 0)‖ := by gcongr; exact norm_add_le _ _
      _ ≤ C := by dsimp only [C]; linarith
  have hnorm0 : ‖x 0‖ ≤ 0 := by
    have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-μ * ((k : ℝ) * T)) * C) atTop (𝓝 0) := by
      have hmul : Tendsto (fun k : ℕ ↦ (μ * T) * (k : ℝ)) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos hμ hT) tendsto_natCast_atTop_atTop
      have hexp : Tendsto (fun k : ℕ ↦ Real.exp (-((μ * T) * (k : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
      rw [show (fun k : ℕ ↦ Real.exp (-μ * ((k : ℝ) * T)) * C) =
          fun k : ℕ ↦ Real.exp (-((μ * T) * (k : ℝ))) * C from funext fun k ↦ by congr 2; ring]
      simpa using hexp.mul_const C
    refine ge_of_tendsto hlim (Eventually.of_forall fun k : ℕ ↦ ?_)
    have hk : x ((k : ℝ) * T) = x 0 := by simpa using hper.nat_mul k 0
    rw [← hk]; exact hbound ((k : ℝ) * T)
  have hx0 : x 0 = 0 := norm_le_zero_iff.mp hnorm0
  intro t; rw [hx_eq t, hx0, Matrix.mulVec_zero]

private lemma harmonic_pi_periodic_eq_zero {p p' : ℝ → ℝ}
    (hp : ∀ t : ℝ, HasDerivAt p (p' t) t) (hp' : ∀ t : ℝ, HasDerivAt p' (-p t) t)
    (hper_p : Function.Periodic p Real.pi) (hper_p' : Function.Periodic p' Real.pi) :
    (∀ t : ℝ, p t = 0) ∧ (∀ t : ℝ, p' t = 0) := by
  let q : ℝ → ℝ := fun t ↦ p t - (p 0 * Real.cos t + p' 0 * Real.sin t)
  let q' : ℝ → ℝ := fun t ↦ p' t - (-p 0 * Real.sin t + p' 0 * Real.cos t)
  have hq : ∀ t : ℝ, HasDerivAt q (q' t) t := fun t ↦
    ((hp t).sub (((Real.hasDerivAt_cos t).const_mul (p 0)).add
      ((Real.hasDerivAt_sin t).const_mul (p' 0)))).congr_deriv (by dsimp [q']; ring)
  have hq' : ∀ t : ℝ, HasDerivAt q' (-q t) t := fun t ↦
    ((hp' t).sub (((Real.hasDerivAt_sin t).const_mul (-p 0)).add
      ((Real.hasDerivAt_cos t).const_mul (p' 0)))).congr_deriv (by dsimp [q]; ring)
  have hE : ∀ t : ℝ, HasDerivAt (fun s ↦ q s ^ 2 + q' s ^ 2) 0 t := fun t ↦
    (((hq t).pow 2).add ((hq' t).pow 2)).congr_deriv (by ring)
  have hconst : ∀ t : ℝ, q t ^ 2 + q' t ^ 2 = 0 := fun t ↦ by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (hE s).differentiableAt)
      (fun s ↦ (hE s).deriv) t 0
    simp only [q, q', Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, zero_add,
      sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hc
    exact hc
  have hsol : ∀ t : ℝ,
      p t = p 0 * Real.cos t + p' 0 * Real.sin t ∧
        p' t = -p 0 * Real.sin t + p' 0 * Real.cos t := fun t ↦ by
    have hqt : q t = 0 := by nlinarith [hconst t, sq_nonneg (q t), sq_nonneg (q' t)]
    have hq't : q' t = 0 := by nlinarith [hconst t, sq_nonneg (q t), sq_nonneg (q' t)]
    exact ⟨by dsimp [q] at hqt; linarith, by dsimp [q'] at hq't; linarith⟩
  have hp_pi := (hsol Real.pi).1
  have hp'_pi := (hsol Real.pi).2
  simp only [Real.cos_pi, Real.sin_pi, mul_neg_one, mul_zero, add_zero, zero_add] at hp_pi hp'_pi
  have hp0 : p 0 = 0 := by have := hper_p 0; simp only [zero_add] at this; linarith
  have hp'0 : p' 0 = 0 := by have := hper_p' 0; simp only [zero_add] at this; linarith
  exact ⟨fun t ↦ by rw [(hsol t).1, hp0, hp'0]; ring,
    fun t ↦ by rw [(hsol t).2, hp0, hp'0]; ring⟩

private lemma exists_oscillating_era_symmetryBreaking :
    IsSymmetryBreakingLocus (eraFloquetMatrix (4 / 5) 0 0 (fun _ ↦ 4)) Real.pi := by
  rw [isSymmetryBreakingLocus_iff_exists_periodic_sol
    (continuous_eraFloquetMatrix (4 / 5) 0 0 continuous_const)
    (periodic_eraFloquetMatrix (4 / 5) 0 0 (fun _ ↦ rfl))]
  let u : Fin 3 → ℝ := ![-10704 / 19981, 3387 / 39962, 1369 / 39962]
  let v : Fin 3 → ℝ := ![26164 / 99905, 21408 / 99905, 3734 / 19981]
  have huv1 : eraMatrix (4 / 5) *ᵥ u = (2 : ℝ) • v := by
    ext k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul,
      eraMatrix_apply, eraBaseMatrix_def, u, v, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    fin_cases k <;> norm_num
  have huv2 : eraMatrix (4 / 5) *ᵥ v - (2 : ℝ) • eraB = (-2 : ℝ) • u := by
    ext k
    simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply,
      smul_eq_mul, eraMatrix_apply, eraBaseMatrix_def, eraB_def, u, v, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    fin_cases k <;> norm_num
  let X : ℝ → Fin 5 → ℝ := fun t i ↦
    if _hi0 : i.val = 0 then Real.cos (2 * t)
    else if _hi1 : i.val = 1 then -2 * Real.sin (2 * t)
    else u ⟨i.val - 2, by omega⟩ * Real.cos (2 * t) + v ⟨i.val - 2, by omega⟩ * Real.sin (2 * t)
  have hX0 : ∀ t, X t (Fin.castAdd 3 0) = Real.cos (2 * t) := fun t ↦ by
    dsimp only [X]; rw [dite_eq_left (by simp)]
  have hX1 : ∀ t, X t (Fin.castAdd 3 1) = -2 * Real.sin (2 * t) := fun t ↦ by
    dsimp only [X]; rw [dite_eq_right (by simp), dite_eq_left (by simp)]
  have hX_rad : ∀ t (k : Fin 3),
      X t (Fin.natAdd 2 k) = u k * Real.cos (2 * t) + v k * Real.sin (2 * t) := fun t k ↦ by
    dsimp only [X]
    rw [dite_eq_right (by simp), dite_eq_right (by simp; omega)]
    have hk : (⟨2 + k.val - 2, by omega⟩ : Fin 3) = k := by ext; simp
    simp only [Fin.val_natAdd, hk]
  refine ⟨X, fun h0 ↦ by simpa [X] using congrFun (congrFun h0 0) 0, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (2 * s)) (-2 * Real.sin (2 * t)) t :=
      ((Real.hasDerivAt_cos (2 * t)).comp t hlin).congr_deriv (by ring)
    have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (2 * s)) (2 * Real.cos (2 * t)) t :=
      ((Real.hasDerivAt_sin (2 * t)).comp t hlin).congr_deriv (by ring)
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    rw [eraFloquetMatrix_def]
    by_cases hi0 : i.val = 0
    · have hi : i = Fin.castAdd 3 0 := Fin.ext hi0
      subst hi
      rw [show (fun s ↦ X s (Fin.castAdd 3 0)) = fun s ↦ Real.cos (2 * s) from funext hX0,
        floquetBlockMatrix_mulVec_zero, hX1]
      exact hcos
    · by_cases hi1 : i.val = 1
      · have hi : i = Fin.castAdd 3 1 := Fin.ext hi1
        subst hi
        rw [show (fun s ↦ X s (Fin.castAdd 3 1)) = fun s ↦ -2 * Real.sin (2 * s) from funext hX1,
          floquetBlockMatrix_mulVec_one, hX0, hX1]
        exact (hsin.const_mul (-2)).congr_deriv (by ring)
      · obtain ⟨k, rfl⟩ : ∃ k : Fin 3, i = Fin.natAdd 2 k :=
          ⟨⟨i.val - 2, by omega⟩, Fin.ext (by simp; omega)⟩
        rw [show (fun s ↦ X s (Fin.natAdd 2 k)) =
              fun s ↦ u k * Real.cos (2 * s) + v k * Real.sin (2 * s) from
            funext fun s ↦ hX_rad s k,
          floquetBlockMatrix_mulVec_natAdd, hX1]
        refine ((hcos.const_mul (u k)).add (hsin.const_mul (v k))).congr_deriv ?_
        have hx_fun : (fun l : Fin 3 ↦ X t (Fin.natAdd 2 l)) =
            Real.cos (2 * t) • u + Real.sin (2 * t) • v := by
          ext l; rw [hX_rad t l]; simp [mul_comm]
        rw [hx_fun, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, huv1]
        have hv2 := congrFun huv2 k
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hv2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination -Real.sin (2 * t) * hv2
  · have harg : 2 * (t + Real.pi) = 2 * t + 2 * Real.pi := by ring
    ext i
    simp only [X, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma not_era_symmetryBreaking_unit :
    ¬ IsSymmetryBreakingLocus (eraFloquetMatrix (4 / 5) 0 0 (fun _ ↦ 1)) Real.pi := by
  rw [isSymmetryBreakingLocus_iff_exists_periodic_sol
    (continuous_eraFloquetMatrix (4 / 5) 0 0 continuous_const)
    (periodic_eraFloquetMatrix (4 / 5) 0 0 (fun _ ↦ rfl))]
  rintro ⟨X, hX_ne, hX_deriv, hX_per⟩
  let p : ℝ → ℝ := fun t ↦ X t 0
  let p' : ℝ → ℝ := fun t ↦ X t 1
  have hp : ∀ t : ℝ, HasDerivAt p (p' t) t := fun t ↦ by
    have h0 := hasDerivAt_pi.mp (hX_deriv t) (Fin.castAdd 3 0)
    rw [eraFloquetMatrix_def, floquetBlockMatrix_mulVec_zero] at h0
    exact h0
  have hp' : ∀ t : ℝ, HasDerivAt p' (-p t) t := fun t ↦ by
    have h1 := hasDerivAt_pi.mp (hX_deriv t) (Fin.castAdd 3 1)
    rw [eraFloquetMatrix_def, floquetBlockMatrix_mulVec_one] at h1
    exact h1.congr_deriv (by dsimp [p]; ring)
  obtain ⟨hp0, hp'0⟩ := harmonic_pi_periodic_eq_zero hp hp'
    (fun t ↦ congrFun (hX_per t) 0) (fun t ↦ congrFun (hX_per t) 1)
  let x : ℝ → Fin 3 → ℝ := fun t k ↦ X t (Fin.natAdd 2 k)
  have hx : ∀ t : ℝ, HasDerivAt x (eraMatrix (4 / 5) *ᵥ x t) t := fun t ↦
    hasDerivAt_pi.mpr fun k ↦ by
      have hk := hasDerivAt_pi.mp (hX_deriv t) (Fin.natAdd 2 k)
      rw [eraFloquetMatrix_def, floquetBlockMatrix_mulVec_natAdd] at hk
      refine hk.congr_deriv ?_
      have h1 : X t 1 = 0 := hp'0 t
      simp [x, h1]
  have hx0 := periodic_eraHomogeneous_eq_zero (by norm_num) Real.pi_pos hx
    (fun t ↦ funext fun k ↦ congrFun (hX_per t) _)
  apply hX_ne
  funext t i
  fin_cases i
  · exact hp0 t
  · exact hp'0 t
  · exact congrFun (hx0 t) 0
  · exact congrFun (hx0 t) 1
  · exact congrFun (hx0 t) 2

/-- Joint intended-domain non-vacuity and sharpness witness for the `5 × 5` ERA Floquet
monodromy theory:
1. At the absorber parameters `μ = 4/5`, `δ₁ = 1/2`, `δ₂ = 13/100`, `Ω = 1`, `ωn = 78/100`,
   `γ = 50`, `a₀ = 1/5` with full five-harmonic `sbParametricExcitation`, the `5 × 5` monodromy
   determinant satisfies `0 < det(C) < 1`;
2. The `5 × 5` ERA Floquet system admits a non-constant oscillating `π`-periodic witness for
   `IsSymmetryBreakingLocus` (at `K₀ = 4 Ω²`, `δ₁ = δ₂ = 0`, `Ω = 1`), as well as a damped
   witness at `K₀ = 0`;
3. The `5 × 5` ERA Floquet system also admits a negative witness `¬ IsSymmetryBreakingLocus`
   (at non-resonant `K₀ = 1`, `δ₁ = δ₂ = 0`, `T = π`). -/
theorem exists_symmetryBreaking_witness :
    (let μ : ℝ := 4 / 5
     let δ₁ : ℝ := 1 / 2
     let δ₂ : ℝ := 13 / 100
     let Ω : ℝ := 1
     let ωn : ℝ := 78 / 100
     let γ : ℝ := 50
     let a₀ : ℝ := 1 / 5
     let R₁ := sbHarmonicR1 a₀
     let R₃ := sbHarmonicR3 a₀ γ ωn
     let R₅ := sbHarmonicR5 a₀ γ ωn
     let f := sbParametricExcitation (sbCoeffK0 ωn γ R₁ R₃ R₅) (sbCoeffK2 γ R₁ R₃ R₅)
       (sbCoeffK4 γ R₁ R₃ R₅) (sbCoeffK6 γ R₁ R₃ R₅) (sbCoeffK8 γ R₃ R₅)
       (sbCoeffK10 γ R₅) Ω 0
     0 < (floquetMonodromy (eraFloquetMatrix μ δ₁ δ₂ f) (Real.pi / Ω)).det ∧
       (floquetMonodromy (eraFloquetMatrix μ δ₁ δ₂ f) (Real.pi / Ω)).det < 1) ∧
    IsSymmetryBreakingLocus (eraFloquetMatrix (4 / 5) 0 0 (fun _ ↦ 4)) Real.pi ∧
    IsSymmetryBreakingLocus (eraFloquetMatrix (4 / 5) (1 / 2) (13 / 100) (fun _ ↦ 0)) Real.pi ∧
    ¬ IsSymmetryBreakingLocus (eraFloquetMatrix (4 / 5) 0 0 (fun _ ↦ 1)) Real.pi := by
  refine ⟨?_, exists_oscillating_era_symmetryBreaking, ?_, not_era_symmetryBreaking_unit⟩
  · exact det_floquetMonodromy_era_pos_lt_one (by norm_num) (by norm_num) one_pos (1 / 2)
      (continuous_sbParametricExcitation _ _ _ _ _ _ _ _)
      (periodic_sbParametricExcitation one_ne_zero _ _ _ _ _ _ _)
  · rw [isSymmetryBreakingLocus_iff_exists_periodic_sol
      (continuous_eraFloquetMatrix (4 / 5) (1 / 2) (13 / 100) continuous_const)
      (periodic_eraFloquetMatrix (4 / 5) (1 / 2) (13 / 100) (fun _ ↦ rfl))]
    let e₀ : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
    refine ⟨fun _ ↦ e₀, fun h0 ↦ by simpa [e₀] using congrFun (congrFun h0 0) 0, fun t ↦ ?_,
      fun _ ↦ rfl⟩
    refine (hasDerivAt_const t e₀).congr_deriv ?_
    ext i
    fin_cases i <;> simp [floquetBlockMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_five,
      e₀]

end Monodromy

end Papers.arxiv_2202_00351
