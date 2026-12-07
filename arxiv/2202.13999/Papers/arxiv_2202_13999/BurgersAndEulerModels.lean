module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon-Christian Klein, "Using the Dafermos
   Entropy Rate Criterion in Numerical Schemes", arXiv:2202.13999,
   https://arxiv.org/abs/2202.13999, DOI: https://doi.org/10.1007/s10543-022-00927-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.TadmorEntropyFlux
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Burgers and 1D Compressible Euler Models with the Ismail–Roe Flux

This module formalizes the test-problem definitions, entropy-pair identities, and numerical flux
properties from Section 4 (`NT.tex`) of Simon-Christian Klein,
*Using the Dafermos Entropy Rate Criterion in Numerical Schemes* (`arXiv:2202.13999v1`), under
standard Lean axioms:

1. **Inviscid Burgers equation (`NT.tex`, Subsection 4.1)**:
   - Physical flux `burgersScalarFlux u = u ^ 2 / 2`, quadratic entropy pair
     `burgersScalarEntropy u = u ^ 2 / 2` and `burgersScalarEntropyFlux u = u ^ 3 / 3`,
     Tadmor's entropy-conservative flux `burgersScalarECFlux`, and the convex-combination flux
     `burgersGTFlux α`.
   - Cell entropy dissipation of the Burgers Godunov flux
     (`isCellEntropyDissipativePair_burgersGodunov`), Tadmor's scalar entropy-conservation
     identity (`burgersScalarECFlux_entropy_eq`), scheme parameters (`burgersThresholdA`,
     `burgersSmoothWidthB`, `burgersLMROrderP`), and exact evaluation on the transonic
     rarefaction Riemann problem `uL = -1, uR = 1` (`burgersGTFlux_neg_one_one`).
2. **1D Compressible Euler equations and Ismail–Roe (2009) flux (`NT.tex`, Subsection 4.2)**:
   - Logarithmic mean `logMean` with diagonal, symmetry, positivity, and logarithmic-jump
     identities (`logMean_self`, `logMean_comm`, `logMean_pos`, `sub_div_logMean`).
   - Primitive-to-conservative state conversions (`eulerConsOfPrim`, `eulerPressure`,
     `eulerVelocity`, `IsPhysicalEulerState`) and round-trip identities.
   - Physical Euler flux `eulerFlux`, specific entropy `eulerSpecificEntropy`, Harten/Ismail–Roe
     normalized entropy pair (`eulerEntropy`, `eulerEntropyFlux`) with entropy variables
     `eulerEntropyVars` and Tadmor flux potential `eulerFluxPotential_eq` (`ψ(u) = u 1`),
     together with Klein's unscaled `(γ - 1)`-multiple (`kleinEulerEntropy`,
     `kleinEulerEntropyFlux`, `kleinEulerEntropyVars`).
   - Ismail–Roe (2009) parameter vector `ismailRoeParamVec` and two-point flux `ismailRoeFlux`,
     with unconditional proofs of diagonal consistency (`ismailRoeFlux_self`), symmetry
     (`ismailRoeFlux_symm`), and Tadmor entropy conservation on physical states
     (`isEntropyConservativeFlux_ismailRoeFlux`, `isEntropyConservativeFlux_ismailRoeFlux_klein`).
   - Euler scheme parameters (`eulerThresholdA`, `eulerSmoothWidthB`, `eulerLMROrderP`) and the
     Shu–Osher Case 6 (`shuOsherPrimInit`) and smooth density-wave (`smoothEulerWavePrimInit`)
     initial conditions.

## Main declarations

- **Subsection 4.1 (Burgers)**: `burgersScalarFlux`, `burgersScalarEntropy`,
  `burgersScalarEntropyFlux`, `burgersScalarECFlux`, `burgersGTFlux`, `burgersThresholdA`,
  `burgersSmoothWidthB`, `burgersLMROrderP`, `isLMROrderCoeffs_lmrCoeffs4`,
  `isCellEntropyDissipativePair_burgersGodunov`, `burgersScalarECFlux_entropy_eq`,
  `godunovFlux_burgersScalarFlux_neg_one_one`, `burgersScalarECFlux_neg_one_one`,
  `burgersGTFlux_neg_one_one`.
- **Subsection 4.2 (Euler & Ismail–Roe)**: `logMean`, `logMean_self`, `logMean_comm`,
  `logMean_pos`, `sub_div_logMean`, `eulerConsOfPrim`, `eulerPressure`, `eulerVelocity`,
  `IsPhysicalEulerState`, `eulerPressure_eulerConsOfPrim`, `eulerVelocity_eulerConsOfPrim`,
  `eulerConsOfPrim_inverse`, `isPhysicalEulerState_eulerConsOfPrim`, `eulerFlux`,
  `eulerSpecificEntropy`, `eulerEntropy`, `eulerEntropyFlux`, `eulerEntropyVars`,
  `eulerFluxPotential_eq`, `ismailRoeParamVec`, `ismailRoeFlux`, `ismailRoeFlux_self`,
  `ismailRoeFlux_symm`, `isEntropyConservativeFlux_ismailRoeFlux`, `eulerThresholdA`,
  `eulerSmoothWidthB`, `eulerLMROrderP`, `isLMROrderCoeffs_lmrCoeffs3`,
  `shuOsherPrimInit`, `smoothEulerWavePrimInit`.

## Source correspondence

- `NT.tex` (`arXiv:2202.13999v1`), Section 4:
  - Subsection 4.1 (lines 1–71): `burgersScalarFlux`, `burgersScalarEntropy`,
    `burgersScalarEntropyFlux`, `burgersScalarECFlux`, `burgersGTFlux`, `burgersThresholdA`,
    `burgersSmoothWidthB`, `burgersLMROrderP`, `isLMROrderCoeffs_lmrCoeffs4`,
    `isCellEntropyDissipativePair_burgersGodunov`, `burgersScalarECFlux_entropy_eq`,
    `godunovFlux_burgersScalarFlux_neg_one_one`, `burgersScalarECFlux_neg_one_one`,
    `burgersGTFlux_neg_one_one`.
  - Subsection 4.2 (lines 72–152): `logMean`, `eulerConsOfPrim`, `eulerPressure`,
    `eulerVelocity`, `IsPhysicalEulerState`, `eulerFlux`, `eulerSpecificEntropy`,
    `eulerEntropy`, `eulerEntropyFlux`, `eulerEntropyVars`, `eulerFluxPotential_eq`,
    `kleinEulerEntropy`, `kleinEulerEntropyFlux`, `kleinEulerEntropyVars`,
    `ismailRoeParamVec`, `ismailRoeFlux`, `ismailRoeFlux_self`, `ismailRoeFlux_symm`,
    `isEntropyConservativeFlux_ismailRoeFlux`, `eulerThresholdA`, `eulerSmoothWidthB`,
    `eulerLMROrderP`, `isLMROrderCoeffs_lmrCoeffs3`, `shuOsherPrimInit`,
    `smoothEulerWavePrimInit`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2202_13999

/-! ### 1. Subsection 4.1: Inviscid Burgers Equation and Sonic Rarefaction Test -/

section BurgersSection

/-- Scalar inviscid Burgers physical flux `f(u) = u ^ 2 / 2`. -/
noncomputable def burgersScalarFlux (u : ℝ) : ℝ := u ^ 2 / 2

theorem burgersScalarFlux_def : burgersScalarFlux = fun u ↦ u ^ 2 / 2 := by rfl

@[simp, grind =]
theorem burgersScalarFlux_apply (u : ℝ) : burgersScalarFlux u = u ^ 2 / 2 := by rfl

/-- Quadratic mathematical entropy `U(u) = u ^ 2 / 2` for scalar Burgers' equation. -/
noncomputable def burgersScalarEntropy (u : ℝ) : ℝ := u ^ 2 / 2

theorem burgersScalarEntropy_def : burgersScalarEntropy = fun u ↦ u ^ 2 / 2 := by rfl

@[simp, grind =]
theorem burgersScalarEntropy_apply (u : ℝ) : burgersScalarEntropy u = u ^ 2 / 2 := by rfl

/-- Scalar Burgers entropy flux `F(u) = u ^ 3 / 3` paired with `burgersScalarEntropy`. -/
noncomputable def burgersScalarEntropyFlux (u : ℝ) : ℝ := u ^ 3 / 3

theorem burgersScalarEntropyFlux_def : burgersScalarEntropyFlux = fun u ↦ u ^ 3 / 3 := by rfl

@[simp, grind =]
theorem burgersScalarEntropyFlux_apply (u : ℝ) : burgersScalarEntropyFlux u = u ^ 3 / 3 := by rfl

/-- Tadmor's scalar entropy-conservative two-point flux `(uL ^ 2 + uL * uR + uR ^ 2) / 6`
for inviscid Burgers' equation. -/
noncomputable def burgersScalarECFlux (uL uR : ℝ) : ℝ := (uL ^ 2 + uL * uR + uR ^ 2) / 6

theorem burgersScalarECFlux_def :
    burgersScalarECFlux = fun uL uR ↦ (uL ^ 2 + uL * uR + uR ^ 2) / 6 := by rfl

@[simp, grind =]
theorem burgersScalarECFlux_apply (uL uR : ℝ) :
    burgersScalarECFlux uL uR = (uL ^ 2 + uL * uR + uR ^ 2) / 6 := by rfl

/-- Convex-combination numerical flux `α * f^G(uL, uR) + (1 - α) * f^{EC}(uL, uR)` used in
Section 4.1 (`NT.tex`, line 2). -/
noncomputable def burgersGTFlux (α uL uR : ℝ) : ℝ :=
  α * NumericalAnalysis.FiniteVolume.godunovFlux burgersScalarFlux uL uR +
    (1 - α) * burgersScalarECFlux uL uR

theorem burgersGTFlux_def :
    burgersGTFlux = fun α uL uR ↦
      α * NumericalAnalysis.FiniteVolume.godunovFlux burgersScalarFlux uL uR +
        (1 - α) * burgersScalarECFlux uL uR := by rfl

@[simp, grind =]
theorem burgersGTFlux_apply (α uL uR : ℝ) :
    burgersGTFlux α uL uR =
      α * NumericalAnalysis.FiniteVolume.godunovFlux burgersScalarFlux uL uR +
        (1 - α) * burgersScalarECFlux uL uR := by rfl

/-- Entropy-inequality predictor threshold parameter `a = 1 / 20` (`NT.tex`, line 2). -/
noncomputable def burgersThresholdA : ℝ := 1 / 20

theorem burgersThresholdA_def : burgersThresholdA = 1 / 20 := by rfl

/-- Entropy-inequality predictor smoothing-width parameter `b = 1 / 100` (`NT.tex`, line 2). -/
noncomputable def burgersSmoothWidthB : ℝ := 1 / 100

theorem burgersSmoothWidthB_def : burgersSmoothWidthB = 1 / 100 := by rfl

/-- Half-stencil parameter `p = 4` for the 8th-order ($2p$-point) LeFloch–Mercier–Rohde flux
in the Burgers numerical tests (`NT.tex`, line 34). -/
@[expose] def burgersLMROrderP : ℕ := 4

theorem burgersLMROrderP_def : burgersLMROrderP = 4 := by rfl

/-- The 8th-order weights `lmrCoeffs4` satisfy the `burgersLMROrderP = 4` moment conditions. -/
theorem isLMROrderCoeffs_lmrCoeffs4 :
    NumericalAnalysis.FiniteVolume.IsLMROrderCoeffs burgersLMROrderP
      NumericalAnalysis.FiniteVolume.lmrCoeffs4 :=
  NumericalAnalysis.FiniteVolume.isLMROrderCoeffs_lmrCoeffs4

private lemma hasDerivAt_burgersScalarFlux (s : ℝ) :
    HasDerivAt burgersScalarFlux s s := by
  change HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) s s
  convert (hasDerivAt_pow 2 s).div_const 2 using 1
  norm_num

private lemma deriv_burgersScalarFlux_eq (s : ℝ) : deriv burgersScalarFlux s = s :=
  (hasDerivAt_burgersScalarFlux s).deriv

private lemma hasDerivAt_burgersScalarEntropyFlux (s : ℝ) :
    HasDerivAt burgersScalarEntropyFlux (s * deriv burgersScalarFlux s) s := by
  rw [deriv_burgersScalarFlux_eq]
  change HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (s * s) s
  convert (hasDerivAt_pow 3 s).div_const 3 using 1
  norm_num
  ring

/-- Osher's scalar Godunov flux and entropy flux for Burgers' equation with quadratic entropy
form a cell-entropy-dissipative pair on every admissible state set `Ω ⊆ Fin 1 → ℝ`. -/
theorem isCellEntropyDissipativePair_burgersGodunov (Ω : Set (Fin 1 → ℝ)) :
    NumericalAnalysis.FiniteVolume.IsCellEntropyDissipativePair Ω
      (fun u _ ↦ burgersScalarFlux (u 0))
      (fun u ↦ burgersScalarEntropyFlux (u 0))
      (fun u _ ↦ u 0)
      (fun uL uR _ ↦ NumericalAnalysis.FiniteVolume.godunovFlux burgersScalarFlux (uL 0) (uR 0))
      (fun uL uR ↦ NumericalAnalysis.FiniteVolume.godunovEntropyFlux
        burgersScalarFlux burgersScalarEntropyFlux (uL 0) (uR 0)) := by
  refine NumericalAnalysis.FiniteVolume.isCellEntropyDissipativePair_scalarGodunov Ω
    (fun s ↦ (hasDerivAt_burgersScalarFlux s).differentiableAt)
    differentiable_id (fun s ↦ ?_) hasDerivAt_burgersScalarEntropyFlux
  rw [deriv_id]
  norm_num

/-- Tadmor's scalar entropy-conservation identity for `burgersScalarECFlux`:
`(uL - uR) * f^{EC}(uL, uR) = ψ(uL) - ψ(uR)` with `ψ(u) = u * f(u) - F(u) = u ^ 3 / 6`. -/
theorem burgersScalarECFlux_entropy_eq (uL uR : ℝ) :
    (uL - uR) * burgersScalarECFlux uL uR =
      (uL * burgersScalarFlux uL - burgersScalarEntropyFlux uL) -
        (uR * burgersScalarFlux uR - burgersScalarEntropyFlux uR) := by
  simp only [burgersScalarECFlux_apply, burgersScalarFlux_apply, burgersScalarEntropyFlux_apply]
  ring

/-- Transonic rarefaction benchmark (`uL = -1, uR = 1`): Osher's Godunov flux vanishes at the
sonic point (`NT.tex`, line 71). -/
@[simp, grind =]
theorem godunovFlux_burgersScalarFlux_neg_one_one :
    NumericalAnalysis.FiniteVolume.godunovFlux burgersScalarFlux (-1) 1 = 0 := by
  rw [burgersScalarFlux_def, NumericalAnalysis.FiniteVolume.godunovFlux_half_sq_neg_one_one]

/-- On the transonic rarefaction `uL = -1, uR = 1`, the entropy-conservative flux equals `1 / 6`. -/
theorem burgersScalarECFlux_neg_one_one : burgersScalarECFlux (-1) 1 = 1 / 6 := by
  rw [burgersScalarECFlux_apply]
  norm_num

/-- On the transonic rarefaction `uL = -1, uR = 1`, the convex-combination flux evaluates to
`(1 - α) / 6`, so the sonic rarefaction glitch vanishes at `α = 1` (`NT.tex`, lines 68–71). -/
theorem burgersGTFlux_neg_one_one (α : ℝ) : burgersGTFlux α (-1) 1 = (1 - α) / 6 := by
  rw [burgersGTFlux_apply, godunovFlux_burgersScalarFlux_neg_one_one,
    burgersScalarECFlux_neg_one_one]
  ring

end BurgersSection

/-! ### 2. Subsection 4.2: 1D Compressible Euler Equations and Ismail–Roe (2009) Flux -/

section EulerSection

/-! #### 2.1 Logarithmic Mean -/

/-- Logarithmic mean `(b - a) / (log b - log a)` with continuous diagonal extension `a`. -/
noncomputable def logMean (a b : ℝ) : ℝ :=
  if a = b then a else (b - a) / (Real.log b - Real.log a)

theorem logMean_def (a b : ℝ) :
    logMean a b = if a = b then a else (b - a) / (Real.log b - Real.log a) := by rfl

@[simp, grind =]
theorem logMean_self (a : ℝ) : logMean a a = a :=
  ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Symmetry of the logarithmic mean: `logMean a b = logMean b a`. -/
theorem logMean_comm (a b : ℝ) : logMean a b = logMean b a := by
  by_cases h : a = b
  · subst h; rfl
  · have h' : b ≠ a := Ne.symm h
    rw [logMean_def, ite_eq_right_iff.mpr fun h1 ↦ (h h1).elim,
      logMean_def, ite_eq_right_iff.mpr fun h2 ↦ (h' h2).elim,
      ← neg_sub a b, ← neg_sub (Real.log a), neg_div_neg_eq]

/-- Positivity of the logarithmic mean for strictly positive arguments `0 < a` and `0 < b`. -/
theorem logMean_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < logMean a b := by
  by_cases h : a = b
  · subst h; simpa using ha
  · rw [logMean_def, ite_eq_right_iff.mpr fun h1 ↦ (h h1).elim]
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact div_pos (sub_pos.mpr hab) (sub_pos.mpr (Real.log_lt_log ha hab))
    · exact (h rfl).elim
    · exact div_pos_of_neg_of_neg (sub_neg.mpr hba) (sub_neg.mpr (Real.log_lt_log hb hba))

/-- Exact logarithmic-jump identity `(b - a) / logMean a b = Real.log b - Real.log a` for
`0 < a` and `0 < b`. -/
theorem sub_div_logMean {a b : ℝ} (_ha : 0 < a) (hb : 0 < b) :
    (b - a) / logMean a b = Real.log b - Real.log a := by
  by_cases h : a = b
  · subst h; simp
  · rw [logMean_def, ite_eq_right_iff.mpr fun h1 ↦ (h h1).elim,
      div_div_cancel₀ (sub_ne_zero.mpr (Ne.symm h))]

/-- Multiplicative logarithmic-jump identity `logMean a b * (Real.log b - Real.log a) = b - a`
for `0 < a` and `0 < b`. -/
theorem logMean_mul_sub_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    logMean a b * (Real.log b - Real.log a) = b - a := by
  have hpos := logMean_pos ha hb
  rw [← sub_div_logMean ha hb, mul_div_cancel₀ _ hpos.ne']

/-! #### 2.2 Conservative/Primitive Euler State Maps and Admissibility -/

/-- Conservative Euler state vector `u = (ρ, ρ v, p / (γ - 1) + ρ v ^ 2 / 2)` on `Fin 3 → ℝ`. -/
noncomputable def eulerConsOfPrim (γ ρ v p : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * v, p / (γ - 1) + ρ * v ^ 2 / 2]

theorem eulerConsOfPrim_def (γ ρ v p : ℝ) :
    eulerConsOfPrim γ ρ v p = ![ρ, ρ * v, p / (γ - 1) + ρ * v ^ 2 / 2] := by rfl

@[simp, grind =]
theorem eulerConsOfPrim_zero (γ ρ v p : ℝ) : eulerConsOfPrim γ ρ v p 0 = ρ := by rfl

@[simp, grind =]
theorem eulerConsOfPrim_one (γ ρ v p : ℝ) : eulerConsOfPrim γ ρ v p 1 = ρ * v := by rfl

@[simp, grind =]
theorem eulerConsOfPrim_two (γ ρ v p : ℝ) :
    eulerConsOfPrim γ ρ v p 2 = p / (γ - 1) + ρ * v ^ 2 / 2 := by rfl

/-- Ideal-gas pressure `p = (γ - 1) * (E - (ρ v) ^ 2 / (2 ρ))` from conservative variables
`u = (ρ, ρ v, E)` (`NT.tex`, line 77). -/
noncomputable def eulerPressure (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0))

theorem eulerPressure_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPressure γ u = (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) := by rfl

@[simp, grind =]
theorem eulerPressure_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerPressure γ u = (γ - 1) * (u 2 - (u 1) ^ 2 / (2 * u 0)) := by rfl

/-- Fluid velocity `v = (ρ v) / ρ` from conservative variables `u = (ρ, ρ v, E)`. -/
noncomputable def eulerVelocity (u : Fin 3 → ℝ) : ℝ := u 1 / u 0

theorem eulerVelocity_def (u : Fin 3 → ℝ) : eulerVelocity u = u 1 / u 0 := by rfl

@[simp, grind =]
theorem eulerVelocity_apply (u : Fin 3 → ℝ) : eulerVelocity u = u 1 / u 0 := by rfl

/-- Physical admissibility predicate for 1D compressible ideal-gas Euler states:
adiabatic index `1 < γ`, positive density `0 < ρ`, and positive pressure `0 < p`. -/
def IsPhysicalEulerState (γ : ℝ) (u : Fin 3 → ℝ) : Prop :=
  1 < γ ∧ 0 < u 0 ∧ 0 < eulerPressure γ u

theorem isPhysicalEulerState_def (γ : ℝ) (u : Fin 3 → ℝ) :
    IsPhysicalEulerState γ u = (1 < γ ∧ 0 < u 0 ∧ 0 < eulerPressure γ u) := by rfl

@[grind =]
theorem isPhysicalEulerState_iff (γ : ℝ) (u : Fin 3 → ℝ) :
    IsPhysicalEulerState γ u ↔ 1 < γ ∧ 0 < u 0 ∧ 0 < eulerPressure γ u := by rfl

/-- Recovering pressure from a conservative state constructed by `eulerConsOfPrim`. -/
theorem eulerPressure_eulerConsOfPrim {γ ρ v p : ℝ} (hγ : γ ≠ 1) (_hρ : ρ ≠ 0) :
    eulerPressure γ (eulerConsOfPrim γ ρ v p) = p := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  simp only [eulerPressure_apply, eulerConsOfPrim_zero, eulerConsOfPrim_one,
    eulerConsOfPrim_two]
  field_simp
  ring

/-- Recovering velocity from a conservative state constructed by `eulerConsOfPrim`. -/
theorem eulerVelocity_eulerConsOfPrim (γ : ℝ) {ρ : ℝ} (v p : ℝ) (hρ : ρ ≠ 0) :
    eulerVelocity (eulerConsOfPrim γ ρ v p) = v := by
  rw [eulerVelocity_apply, eulerConsOfPrim_zero, eulerConsOfPrim_one]
  exact mul_div_cancel_left₀ v hρ

/-- Left-inverse round-trip identity from conservative to primitive and back to conservative
variables. -/
theorem eulerConsOfPrim_inverse {γ : ℝ} (hγ : γ ≠ 1) {u : Fin 3 → ℝ} (hu0 : u 0 ≠ 0) :
    eulerConsOfPrim γ (u 0) (eulerVelocity u) (eulerPressure γ u) = u := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i
  fin_cases i
  · rfl
  · change u 0 * eulerVelocity u = u 1
    rw [eulerVelocity_apply]
    exact mul_div_cancel₀ (u 1) hu0
  · change eulerPressure γ u / (γ - 1) + u 0 * (eulerVelocity u) ^ 2 / 2 = u 2
    rw [eulerVelocity_apply, eulerPressure_apply]
    field_simp
    ring

/-- Any primitive state with `1 < γ`, `0 < ρ`, and `0 < p` maps to a physical Euler state. -/
theorem isPhysicalEulerState_eulerConsOfPrim {γ ρ v p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ)
    (hp : 0 < p) : IsPhysicalEulerState γ (eulerConsOfPrim γ ρ v p) :=
  ⟨hγ, hρ, by rw [eulerPressure_eulerConsOfPrim hγ.ne' hρ.ne']; exact hp⟩

/-! #### 2.3 Physical Euler Flux, Entropy Pair, Entropy Variables, and Flux Potential -/

/-- 1D compressible Euler physical flux `f(ρ, ρ v, E) = (ρ v, ρ v ^ 2 + p, v (E + p))ᵀ`
(`NT.tex`, line 76). -/
noncomputable def eulerFlux (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1, u 0 * (eulerVelocity u) ^ 2 + eulerPressure γ u,
    eulerVelocity u * (u 2 + eulerPressure γ u)]

theorem eulerFlux_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u = ![u 1, u 0 * (eulerVelocity u) ^ 2 + eulerPressure γ u,
      eulerVelocity u * (u 2 + eulerPressure γ u)] := by rfl

@[simp, grind =]
theorem eulerFlux_zero (γ : ℝ) (u : Fin 3 → ℝ) : eulerFlux γ u 0 = u 1 := by rfl

@[simp, grind =]
theorem eulerFlux_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 1 = u 0 * (eulerVelocity u) ^ 2 + eulerPressure γ u := by rfl

@[simp, grind =]
theorem eulerFlux_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerFlux γ u 2 = eulerVelocity u * (u 2 + eulerPressure γ u) := by rfl

/-- Specific thermodynamic entropy `S = log (p * ρ ^ (-γ))` (`NT.tex`, line 81). -/
noncomputable def eulerSpecificEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  Real.log (eulerPressure γ u * (u 0) ^ (-γ))

theorem eulerSpecificEntropy_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerSpecificEntropy γ u = Real.log (eulerPressure γ u * (u 0) ^ (-γ)) := by rfl

@[simp, grind =]
theorem eulerSpecificEntropy_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerSpecificEntropy γ u = Real.log (eulerPressure γ u * (u 0) ^ (-γ)) := by rfl

/-- Harten / Ismail–Roe normalized physical entropy `U(u) = -ρ S / (γ - 1)`. -/
noncomputable def eulerEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -(u 0) * eulerSpecificEntropy γ u / (γ - 1)

theorem eulerEntropy_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropy γ u = -(u 0) * eulerSpecificEntropy γ u / (γ - 1) := by rfl

@[simp, grind =]
theorem eulerEntropy_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropy γ u = -(u 0) * eulerSpecificEntropy γ u / (γ - 1) := by rfl

/-- Harten / Ismail–Roe normalized physical entropy flux `F(u) = -ρ v S / (γ - 1)`. -/
noncomputable def eulerEntropyFlux (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -(u 1) * eulerSpecificEntropy γ u / (γ - 1)

theorem eulerEntropyFlux_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyFlux γ u = -(u 1) * eulerSpecificEntropy γ u / (γ - 1) := by rfl

@[simp, grind =]
theorem eulerEntropyFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyFlux γ u = -(u 1) * eulerSpecificEntropy γ u / (γ - 1) := by rfl

/-- Entropy variables `w(u) = ((γ - S) / (γ - 1) - ρ v ^ 2 / (2 p), ρ v / p, -ρ / p)ᵀ`
corresponding to `eulerEntropy`. -/
noncomputable def eulerEntropyVars (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(γ - eulerSpecificEntropy γ u) / (γ - 1) -
      u 0 * (eulerVelocity u) ^ 2 / (2 * eulerPressure γ u),
    u 0 * eulerVelocity u / eulerPressure γ u,
    -u 0 / eulerPressure γ u]

theorem eulerEntropyVars_def (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyVars γ u =
      ![(γ - eulerSpecificEntropy γ u) / (γ - 1) -
          u 0 * (eulerVelocity u) ^ 2 / (2 * eulerPressure γ u),
        u 0 * eulerVelocity u / eulerPressure γ u,
        -u 0 / eulerPressure γ u] := by rfl

@[simp, grind =]
theorem eulerEntropyVars_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyVars γ u 0 =
      (γ - eulerSpecificEntropy γ u) / (γ - 1) -
        u 0 * (eulerVelocity u) ^ 2 / (2 * eulerPressure γ u) := by rfl

@[simp, grind =]
theorem eulerEntropyVars_one (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyVars γ u 1 = u 0 * eulerVelocity u / eulerPressure γ u := by rfl

@[simp, grind =]
theorem eulerEntropyVars_two (γ : ℝ) (u : Fin 3 → ℝ) :
    eulerEntropyVars γ u 2 = -u 0 / eulerPressure γ u := by rfl

/-- Unscaled physical entropy `U_Klein(u) = -ρ S` as written in `NT.tex`, line 81. -/
noncomputable def kleinEulerEntropy (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -(u 0) * eulerSpecificEntropy γ u

theorem kleinEulerEntropy_def (γ : ℝ) (u : Fin 3 → ℝ) :
    kleinEulerEntropy γ u = -(u 0) * eulerSpecificEntropy γ u := by rfl

@[simp, grind =]
theorem kleinEulerEntropy_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    kleinEulerEntropy γ u = -(u 0) * eulerSpecificEntropy γ u := by rfl

/-- Unscaled physical entropy flux `F_Klein(u) = -ρ v S` as written in `NT.tex`, line 81. -/
noncomputable def kleinEulerEntropyFlux (γ : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  -(u 1) * eulerSpecificEntropy γ u

theorem kleinEulerEntropyFlux_def (γ : ℝ) (u : Fin 3 → ℝ) :
    kleinEulerEntropyFlux γ u = -(u 1) * eulerSpecificEntropy γ u := by rfl

@[simp, grind =]
theorem kleinEulerEntropyFlux_apply (γ : ℝ) (u : Fin 3 → ℝ) :
    kleinEulerEntropyFlux γ u = -(u 1) * eulerSpecificEntropy γ u := by rfl

/-- Entropy variables `w_Klein(u) = (γ - 1) • eulerEntropyVars γ u` associated with
`kleinEulerEntropy`. -/
noncomputable def kleinEulerEntropyVars (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (γ - 1) • eulerEntropyVars γ u

theorem kleinEulerEntropyVars_def (γ : ℝ) (u : Fin 3 → ℝ) :
    kleinEulerEntropyVars γ u = (γ - 1) • eulerEntropyVars γ u := by rfl

/-- On every physical Euler state, Tadmor's flux potential `ψ(u) = w(u) ⬝ᵥ f(u) - F(u)`
equals the momentum `u 1 = ρ v`. -/
theorem eulerFluxPotential_eq {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalEulerState γ u) :
    NumericalAnalysis.SummationByParts.fluxPotential (eulerFlux γ) (eulerEntropyFlux γ)
      (eulerEntropyVars γ) u = u 1 := by
  rcases hu with ⟨hγ, hu0, hp⟩
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hu0_ne : u 0 ≠ 0 := hu0.ne'
  have hp_ne : eulerPressure γ u ≠ 0 := hp.ne'
  have hu2 : u 2 = eulerPressure γ u / (γ - 1) + u 0 * (u 1 / u 0) ^ 2 / 2 := by
    simp only [eulerPressure_apply]
    field_simp
    ring
  rw [NumericalAnalysis.SummationByParts.fluxPotential_apply, dotProduct, Fin.sum_univ_three]
  simp only [eulerEntropyVars_zero, eulerEntropyVars_one, eulerEntropyVars_two,
    eulerFlux_zero, eulerFlux_one, eulerFlux_two, eulerEntropyFlux_apply, eulerVelocity_apply]
  rw [hu2]
  field_simp
  ring

/-- Flux potential for Klein's unscaled `(γ - 1)`-multiple `kleinEulerEntropyFlux` equals
`(γ - 1) * u 1`. -/
theorem kleinEulerFluxPotential_eq {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalEulerState γ u) :
    NumericalAnalysis.SummationByParts.fluxPotential (eulerFlux γ) (kleinEulerEntropyFlux γ)
      (kleinEulerEntropyVars γ) u = (γ - 1) * u 1 := by
  have hpot := eulerFluxPotential_eq hu
  rw [NumericalAnalysis.SummationByParts.fluxPotential_apply] at hpot ⊢
  simp only [kleinEulerEntropyVars, kleinEulerEntropyFlux, smul_dotProduct, smul_eq_mul]
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hu.1).ne'
  calc
    (γ - 1) * (eulerEntropyVars γ u ⬝ᵥ eulerFlux γ u) - -(u 1) * eulerSpecificEntropy γ u
        = (γ - 1) * (eulerEntropyVars γ u ⬝ᵥ eulerFlux γ u - eulerEntropyFlux γ u) := by
            rw [eulerEntropyFlux_apply]
            field_simp
    _ = (γ - 1) * u 1 := by rw [hpot]

/-! #### 2.4 Ismail–Roe (2009) Entropy-Conservative Two-Point Flux -/

/-- Ismail–Roe (2009) parameter vector `z = √(ρ / p) * (1, v, p)ᵀ` (`NT.tex`, line 85). -/
noncomputable def ismailRoeParamVec (γ : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.sqrt (u 0 / eulerPressure γ u),
    Real.sqrt (u 0 / eulerPressure γ u) * eulerVelocity u,
    Real.sqrt (u 0 / eulerPressure γ u) * eulerPressure γ u]

theorem ismailRoeParamVec_def (γ : ℝ) (u : Fin 3 → ℝ) :
    ismailRoeParamVec γ u =
      ![Real.sqrt (u 0 / eulerPressure γ u),
        Real.sqrt (u 0 / eulerPressure γ u) * eulerVelocity u,
        Real.sqrt (u 0 / eulerPressure γ u) * eulerPressure γ u] := by rfl

@[simp, grind =]
theorem ismailRoeParamVec_zero (γ : ℝ) (u : Fin 3 → ℝ) :
    ismailRoeParamVec γ u 0 = Real.sqrt (u 0 / eulerPressure γ u) := by rfl

@[simp, grind =]
theorem ismailRoeParamVec_one (γ : ℝ) (u : Fin 3 → ℝ) :
    ismailRoeParamVec γ u 1 = Real.sqrt (u 0 / eulerPressure γ u) * eulerVelocity u := by rfl

@[simp, grind =]
theorem ismailRoeParamVec_two (γ : ℝ) (u : Fin 3 → ℝ) :
    ismailRoeParamVec γ u 2 = Real.sqrt (u 0 / eulerPressure γ u) * eulerPressure γ u := by rfl

/-- Ismail–Roe (2009) entropy-conservative two-point numerical flux `f^R(uL, uR)`
(`NT.tex`, lines 84–89). -/
noncomputable def ismailRoeFlux (γ : ℝ) (uL uR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let zL := ismailRoeParamVec γ uL
  let zR := ismailRoeParamVec γ uR
  let zBar1 := (zL 0 + zR 0) / 2
  let zBar2 := (zL 1 + zR 1) / 2
  let zBar3 := (zL 2 + zR 2) / 2
  let z1Ln := logMean (zL 0) (zR 0)
  let z3Ln := logMean (zL 2) (zR 2)
  let rhoHat := zBar1 * z3Ln
  let uHat := zBar2 / zBar1
  let pHat1 := zBar3 / zBar1
  let pHat2 := ((γ + 1) / (2 * γ)) * (z3Ln / z1Ln) + ((γ - 1) / (2 * γ)) * (zBar3 / zBar1)
  let aHat := Real.sqrt (γ * pHat2 / rhoHat)
  let hHat := aHat ^ 2 / (γ - 1) + uHat ^ 2 / 2
  ![rhoHat * uHat, rhoHat * uHat ^ 2 + pHat1, rhoHat * uHat * hHat]

theorem ismailRoeFlux_def (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    ismailRoeFlux γ uL uR =
      let zL := ismailRoeParamVec γ uL
      let zR := ismailRoeParamVec γ uR
      let zBar1 := (zL 0 + zR 0) / 2
      let zBar2 := (zL 1 + zR 1) / 2
      let zBar3 := (zL 2 + zR 2) / 2
      let z1Ln := logMean (zL 0) (zR 0)
      let z3Ln := logMean (zL 2) (zR 2)
      let rhoHat := zBar1 * z3Ln
      let uHat := zBar2 / zBar1
      let pHat1 := zBar3 / zBar1
      let pHat2 := ((γ + 1) / (2 * γ)) * (z3Ln / z1Ln) + ((γ - 1) / (2 * γ)) * (zBar3 / zBar1)
      let aHat := Real.sqrt (γ * pHat2 / rhoHat)
      let hHat := aHat ^ 2 / (γ - 1) + uHat ^ 2 / 2
      ![rhoHat * uHat, rhoHat * uHat ^ 2 + pHat1, rhoHat * uHat * hHat] := by rfl

private lemma ismailRoeParamVec_zero_pos {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) : 0 < ismailRoeParamVec γ u 0 :=
  Real.sqrt_pos.mpr (div_pos hu.2.1 hu.2.2)

private lemma ismailRoeParamVec_two_pos {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) : 0 < ismailRoeParamVec γ u 2 :=
  mul_pos (ismailRoeParamVec_zero_pos hu) hu.2.2

private lemma ismailRoeParamVec_zero_sq {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) :
    (ismailRoeParamVec γ u 0) ^ 2 = u 0 / eulerPressure γ u :=
  Real.sq_sqrt (div_nonneg hu.2.1.le hu.2.2.le)

private lemma u0_eq_ismailRoeParamVec {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) :
    u 0 = ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2 := by
  have hp : eulerPressure γ u ≠ 0 := hu.2.2.ne'
  symm
  calc
    ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2
        = (ismailRoeParamVec γ u 0) ^ 2 * eulerPressure γ u := by
          simp only [ismailRoeParamVec_zero, ismailRoeParamVec_two]
          ring
    _ = (u 0 / eulerPressure γ u) * eulerPressure γ u := by
          rw [ismailRoeParamVec_zero_sq hu]
    _ = u 0 := div_mul_cancel₀ _ hp

private lemma u1_eq_ismailRoeParamVec {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) :
    u 1 = ismailRoeParamVec γ u 1 * ismailRoeParamVec γ u 2 := by
  have hp : eulerPressure γ u ≠ 0 := hu.2.2.ne'
  have hu0 : u 0 ≠ 0 := hu.2.1.ne'
  symm
  calc
    ismailRoeParamVec γ u 1 * ismailRoeParamVec γ u 2
        = (ismailRoeParamVec γ u 0) ^ 2 * eulerPressure γ u * eulerVelocity u := by
          simp only [ismailRoeParamVec_zero, ismailRoeParamVec_one, ismailRoeParamVec_two]
          ring
    _ = u 0 * eulerVelocity u := by
          rw [ismailRoeParamVec_zero_sq hu, div_mul_cancel₀ _ hp]
    _ = u 1 := by
          rw [eulerVelocity_apply]
          exact mul_div_cancel₀ _ hu0

private lemma eulerVelocity_eq_ismailRoeParamVec {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) :
    eulerVelocity u = ismailRoeParamVec γ u 1 / ismailRoeParamVec γ u 0 := by
  have hz0 : ismailRoeParamVec γ u 0 ≠ 0 := (ismailRoeParamVec_zero_pos hu).ne'
  simp only [ismailRoeParamVec_zero, ismailRoeParamVec_one] at hz0 ⊢
  exact (mul_div_cancel_left₀ _ hz0).symm

private lemma eulerPressure_eq_ismailRoeParamVec {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) :
    eulerPressure γ u = ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0 := by
  have hz0 : ismailRoeParamVec γ u 0 ≠ 0 := (ismailRoeParamVec_zero_pos hu).ne'
  simp only [ismailRoeParamVec_zero, ismailRoeParamVec_two] at hz0 ⊢
  exact (mul_div_cancel_left₀ _ hz0).symm

private lemma eulerSpecificEntropy_eq_ismailRoeParamVec {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) :
    eulerSpecificEntropy γ u =
      -(γ + 1) * Real.log (ismailRoeParamVec γ u 0) -
        (γ - 1) * Real.log (ismailRoeParamVec γ u 2) := by
  set z0 := ismailRoeParamVec γ u 0
  set z2 := ismailRoeParamVec γ u 2
  have hz0 : 0 < z0 := ismailRoeParamVec_zero_pos hu
  have hz2 : 0 < z2 := ismailRoeParamVec_two_pos hu
  have hpow : (z2 / z0) * (z0 * z2) ^ (-γ) = z0 ^ (-(γ + 1)) * z2 ^ (-(γ - 1)) := by
    rw [Real.mul_rpow hz0.le hz2.le, div_eq_mul_inv, ← Real.rpow_neg_one z0]
    have h0 : z0 ^ (-1 : ℝ) * z0 ^ (-γ) = z0 ^ (-(γ + 1)) := by
      rw [← Real.rpow_add hz0]
      congr 1
      ring
    have h2 : z2 * z2 ^ (-γ) = z2 ^ (-(γ - 1)) := by
      conv_lhs => congr; rw [← Real.rpow_one z2]
      rw [← Real.rpow_add hz2]
      congr 1
      ring
    calc
      z2 * z0 ^ (-1 : ℝ) * (z0 ^ (-γ) * z2 ^ (-γ))
          = (z0 ^ (-1 : ℝ) * z0 ^ (-γ)) * (z2 * z2 ^ (-γ)) := by ring
      _ = z0 ^ (-(γ + 1)) * z2 ^ (-(γ - 1)) := by rw [h0, h2]
  rw [eulerSpecificEntropy_apply, eulerPressure_eq_ismailRoeParamVec hu,
    u0_eq_ismailRoeParamVec hu, hpow,
    Real.log_mul (Real.rpow_pos_of_pos hz0 _).ne' (Real.rpow_pos_of_pos hz2 _).ne',
    Real.log_rpow hz0, Real.log_rpow hz2]
  ring

private lemma eulerEntropyVars_eq_ismailRoeParamVec {γ : ℝ} {u : Fin 3 → ℝ}
    (hu : IsPhysicalEulerState γ u) :
    eulerEntropyVars γ u 0 =
        γ / (γ - 1) + ((γ + 1) / (γ - 1)) * Real.log (ismailRoeParamVec γ u 0) +
          Real.log (ismailRoeParamVec γ u 2) - (ismailRoeParamVec γ u 1) ^ 2 / 2 ∧
      eulerEntropyVars γ u 1 = ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 1 ∧
      eulerEntropyVars γ u 2 = -(ismailRoeParamVec γ u 0) ^ 2 := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hu.1).ne'
  have hz0 : ismailRoeParamVec γ u 0 ≠ 0 := (ismailRoeParamVec_zero_pos hu).ne'
  have hz2 : ismailRoeParamVec γ u 2 ≠ 0 := (ismailRoeParamVec_two_pos hu).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [eulerEntropyVars_zero]
    rw [eulerSpecificEntropy_eq_ismailRoeParamVec hu, u0_eq_ismailRoeParamVec hu,
      eulerVelocity_eq_ismailRoeParamVec hu, eulerPressure_eq_ismailRoeParamVec hu]
    field_simp
    ring
  · simp only [eulerEntropyVars_one]
    rw [u0_eq_ismailRoeParamVec hu, eulerVelocity_eq_ismailRoeParamVec hu,
      eulerPressure_eq_ismailRoeParamVec hu]
    field_simp
  · simp only [eulerEntropyVars_two]
    rw [u0_eq_ismailRoeParamVec hu, eulerPressure_eq_ismailRoeParamVec hu]
    field_simp

/-- Diagonal consistency of the Ismail–Roe flux on physical Euler states:
`ismailRoeFlux γ u u = eulerFlux γ u`. -/
theorem ismailRoeFlux_self {γ : ℝ} {u : Fin 3 → ℝ} (hu : IsPhysicalEulerState γ u) :
    ismailRoeFlux γ u u = eulerFlux γ u := by
  have hγ0 : γ ≠ 0 := (zero_lt_one.trans hu.1).ne'
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hu.1).ne'
  have hu0 : u 0 ≠ 0 := hu.2.1.ne'
  have hp : eulerPressure γ u ≠ 0 := hu.2.2.ne'
  have hz0 : ismailRoeParamVec γ u 0 ≠ 0 := (ismailRoeParamVec_zero_pos hu).ne'
  have hz2 : ismailRoeParamVec γ u 2 ≠ 0 := (ismailRoeParamVec_two_pos hu).ne'
  have hsqrt :
      Real.sqrt (γ * (((γ + 1) / (2 * γ)) *
          (ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0) +
          ((γ - 1) / (2 * γ)) * (ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0)) /
          (ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2)) ^ 2 =
        γ * (((γ + 1) / (2 * γ)) *
          (ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0) +
          ((γ - 1) / (2 * γ)) * (ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0)) /
          (ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2) := by
    apply Real.sq_sqrt
    have hγ_pos : 0 < γ := zero_lt_one.trans hu.1
    have hγ1_pos : 0 < γ - 1 := sub_pos.mpr hu.1
    have hz0_pos : 0 < ismailRoeParamVec γ u 0 := ismailRoeParamVec_zero_pos hu
    have hz2_pos : 0 < ismailRoeParamVec γ u 2 := ismailRoeParamVec_two_pos hu
    positivity
  have hu2 : u 2 = eulerPressure γ u / (γ - 1) + u 0 * (eulerVelocity u) ^ 2 / 2 := by
    simp only [eulerPressure_apply, eulerVelocity_apply]
    field_simp
    ring
  ext i
  fin_cases i
  · simp only [ismailRoeFlux_def, logMean_self, add_self_div_two]
    change (ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2) *
      (ismailRoeParamVec γ u 1 / ismailRoeParamVec γ u 0) = u 1
    rw [← u0_eq_ismailRoeParamVec hu, ← eulerVelocity_eq_ismailRoeParamVec hu, eulerVelocity_apply]
    exact mul_div_cancel₀ _ hu0
  · simp only [ismailRoeFlux_def, logMean_self, add_self_div_two]
    change (ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2) *
        (ismailRoeParamVec γ u 1 / ismailRoeParamVec γ u 0) ^ 2 +
      ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0 =
      u 0 * (eulerVelocity u) ^ 2 + eulerPressure γ u
    rw [← u0_eq_ismailRoeParamVec hu, ← eulerVelocity_eq_ismailRoeParamVec hu,
      ← eulerPressure_eq_ismailRoeParamVec hu]
  · simp only [ismailRoeFlux_def, logMean_self, add_self_div_two]
    change (ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2) *
        (ismailRoeParamVec γ u 1 / ismailRoeParamVec γ u 0) *
        (Real.sqrt (γ * (((γ + 1) / (2 * γ)) *
          (ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0) +
          ((γ - 1) / (2 * γ)) * (ismailRoeParamVec γ u 2 / ismailRoeParamVec γ u 0)) /
          (ismailRoeParamVec γ u 0 * ismailRoeParamVec γ u 2)) ^ 2 / (γ - 1) +
        (ismailRoeParamVec γ u 1 / ismailRoeParamVec γ u 0) ^ 2 / 2) =
      eulerVelocity u * (u 2 + eulerPressure γ u)
    rw [hsqrt, ← u0_eq_ismailRoeParamVec hu, ← eulerVelocity_eq_ismailRoeParamVec hu,
      ← eulerPressure_eq_ismailRoeParamVec hu, hu2]
    field_simp
    ring

/-- Symmetry of the Ismail–Roe numerical flux: `ismailRoeFlux γ uL uR = ismailRoeFlux γ uR uL`. -/
theorem ismailRoeFlux_symm (γ : ℝ) (uL uR : Fin 3 → ℝ) :
    ismailRoeFlux γ uL uR = ismailRoeFlux γ uR uL := by
  simp only [ismailRoeFlux_def, add_comm (ismailRoeParamVec γ uL _),
    logMean_comm (ismailRoeParamVec γ uL _)]

/-- Ismail–Roe's two-point flux is entropy-conservative in the sense of Tadmor on the set of
physical 1D compressible Euler states `{u | IsPhysicalEulerState γ u}`. -/
theorem isEntropyConservativeFlux_ismailRoeFlux (γ : ℝ) :
    NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux {u | IsPhysicalEulerState γ u}
      (eulerFlux γ) (eulerEntropyFlux γ) (eulerEntropyVars γ) (ismailRoeFlux γ) := by
  refine ⟨fun _ hu ↦ ismailRoeFlux_self hu, fun _ _ _ _ ↦ ismailRoeFlux_symm γ _ _, ?_⟩
  intro uL huL uR huR
  rw [eulerFluxPotential_eq huL, eulerFluxPotential_eq huR]
  have hγ_pos : 0 < γ := zero_lt_one.trans huL.1
  have hγ1_pos : 0 < γ - 1 := sub_pos.mpr huL.1
  have hzL0 : 0 < ismailRoeParamVec γ uL 0 := ismailRoeParamVec_zero_pos huL
  have hzL2 : 0 < ismailRoeParamVec γ uL 2 := ismailRoeParamVec_two_pos huL
  have hzR0 : 0 < ismailRoeParamVec γ uR 0 := ismailRoeParamVec_zero_pos huR
  have hzR2 : 0 < ismailRoeParamVec γ uR 2 := ismailRoeParamVec_two_pos huR
  have hL0_pos : 0 < logMean (ismailRoeParamVec γ uL 0) (ismailRoeParamVec γ uR 0) :=
    logMean_pos hzL0 hzR0
  have hL2_pos : 0 < logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2) :=
    logMean_pos hzL2 hzR2
  have hlog0 :
      Real.log (ismailRoeParamVec γ uL 0) - Real.log (ismailRoeParamVec γ uR 0) =
        (ismailRoeParamVec γ uL 0 - ismailRoeParamVec γ uR 0) /
          logMean (ismailRoeParamVec γ uL 0) (ismailRoeParamVec γ uR 0) := by
    have hsub := sub_div_logMean hzL0 hzR0
    calc
      Real.log (ismailRoeParamVec γ uL 0) - Real.log (ismailRoeParamVec γ uR 0)
          = -(Real.log (ismailRoeParamVec γ uR 0) - Real.log (ismailRoeParamVec γ uL 0)) := by
            ring
      _ = -((ismailRoeParamVec γ uR 0 - ismailRoeParamVec γ uL 0) /
            logMean (ismailRoeParamVec γ uL 0) (ismailRoeParamVec γ uR 0)) := by rw [hsub]
      _ = (ismailRoeParamVec γ uL 0 - ismailRoeParamVec γ uR 0) /
            logMean (ismailRoeParamVec γ uL 0) (ismailRoeParamVec γ uR 0) := by ring
  have hlog2 :
      Real.log (ismailRoeParamVec γ uL 2) - Real.log (ismailRoeParamVec γ uR 2) =
        (ismailRoeParamVec γ uL 2 - ismailRoeParamVec γ uR 2) /
          logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2) := by
    have hsub := sub_div_logMean hzL2 hzR2
    calc
      Real.log (ismailRoeParamVec γ uL 2) - Real.log (ismailRoeParamVec γ uR 2)
          = -(Real.log (ismailRoeParamVec γ uR 2) - Real.log (ismailRoeParamVec γ uL 2)) := by
            ring
      _ = -((ismailRoeParamVec γ uR 2 - ismailRoeParamVec γ uL 2) /
            logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2)) := by rw [hsub]
      _ = (ismailRoeParamVec γ uL 2 - ismailRoeParamVec γ uR 2) /
            logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2) := by ring
  obtain ⟨hwL0, hwL1, hwL2⟩ := eulerEntropyVars_eq_ismailRoeParamVec huL
  obtain ⟨hwR0, hwR1, hwR2⟩ := eulerEntropyVars_eq_ismailRoeParamVec huR
  rw [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.sub_apply, Pi.sub_apply, hwL0, hwL1, hwL2,
    hwR0, hwR1, hwR2, u1_eq_ismailRoeParamVec huL, u1_eq_ismailRoeParamVec huR]
  have hdiff0 :
      (γ / (γ - 1) + ((γ + 1) / (γ - 1)) * Real.log (ismailRoeParamVec γ uL 0) +
          Real.log (ismailRoeParamVec γ uL 2) - (ismailRoeParamVec γ uL 1) ^ 2 / 2) -
        (γ / (γ - 1) + ((γ + 1) / (γ - 1)) * Real.log (ismailRoeParamVec γ uR 0) +
          Real.log (ismailRoeParamVec γ uR 2) - (ismailRoeParamVec γ uR 1) ^ 2 / 2) =
        ((γ + 1) / (γ - 1)) *
          (Real.log (ismailRoeParamVec γ uL 0) - Real.log (ismailRoeParamVec γ uR 0)) +
          (Real.log (ismailRoeParamVec γ uL 2) - Real.log (ismailRoeParamVec γ uR 2)) -
          ((ismailRoeParamVec γ uL 1) ^ 2 - (ismailRoeParamVec γ uR 1) ^ 2) / 2 := by ring
  rw [hdiff0, hlog0, hlog2]
  simp only [ismailRoeFlux_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  have haHat :
      Real.sqrt (γ * (((γ + 1) / (2 * γ)) *
          (logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2) /
            logMean (ismailRoeParamVec γ uL 0) (ismailRoeParamVec γ uR 0)) +
          ((γ - 1) / (2 * γ)) * ((ismailRoeParamVec γ uL 2 + ismailRoeParamVec γ uR 2) / 2 /
            ((ismailRoeParamVec γ uL 0 + ismailRoeParamVec γ uR 0) / 2))) /
          ((ismailRoeParamVec γ uL 0 + ismailRoeParamVec γ uR 0) / 2 *
            logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2))) ^ 2 =
        γ * (((γ + 1) / (2 * γ)) *
          (logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2) /
            logMean (ismailRoeParamVec γ uL 0) (ismailRoeParamVec γ uR 0)) +
          ((γ - 1) / (2 * γ)) * ((ismailRoeParamVec γ uL 2 + ismailRoeParamVec γ uR 2) / 2 /
            ((ismailRoeParamVec γ uL 0 + ismailRoeParamVec γ uR 0) / 2))) /
          ((ismailRoeParamVec γ uL 0 + ismailRoeParamVec γ uR 0) / 2 *
            logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2)) := by
    apply Real.sq_sqrt
    positivity
  rw [haHat]
  have hγ0 : γ ≠ 0 := hγ_pos.ne'
  have hγ1 : γ - 1 ≠ 0 := hγ1_pos.ne'
  have hL0 : logMean (ismailRoeParamVec γ uL 0) (ismailRoeParamVec γ uR 0) ≠ 0 := hL0_pos.ne'
  have hL2 : logMean (ismailRoeParamVec γ uL 2) (ismailRoeParamVec γ uR 2) ≠ 0 := hL2_pos.ne'
  have hbar0 : ismailRoeParamVec γ uL 0 + ismailRoeParamVec γ uR 0 ≠ 0 :=
    (add_pos hzL0 hzR0).ne'
  field_simp
  ring

/-- Entropy conservation of `ismailRoeFlux` with respect to Klein's unscaled physical entropy
pair `kleinEulerEntropyFlux` and `kleinEulerEntropyVars`. -/
theorem isEntropyConservativeFlux_ismailRoeFlux_klein (γ : ℝ) :
    NumericalAnalysis.SummationByParts.IsEntropyConservativeFlux {u | IsPhysicalEulerState γ u}
      (eulerFlux γ) (kleinEulerEntropyFlux γ) (kleinEulerEntropyVars γ) (ismailRoeFlux γ) := by
  have hEC := isEntropyConservativeFlux_ismailRoeFlux γ
  refine ⟨hEC.isConsistent, hEC.isSymmetric, fun uL huL uR huR ↦ ?_⟩
  rw [kleinEulerFluxPotential_eq huL, kleinEulerFluxPotential_eq huR]
  have htd := hEC.tadmor_eq huL huR
  rw [eulerFluxPotential_eq huL, eulerFluxPotential_eq huR] at htd
  simp only [kleinEulerEntropyVars, ← smul_sub, smul_dotProduct, smul_eq_mul]
  rw [htd]
  ring

/-! #### 2.5 Euler Parameters and Shu–Osher / Smooth-Wave Initial Conditions -/

/-- Euler entropy-inequality predictor threshold parameter `a = 1 / 1000` (`NT.tex`, line 92). -/
noncomputable def eulerThresholdA : ℝ := 1 / 1000

theorem eulerThresholdA_def : eulerThresholdA = 1 / 1000 := by rfl

/-- Euler entropy-inequality predictor smoothing-width parameter `b = 1 / 1000`
(`NT.tex`, line 92). -/
noncomputable def eulerSmoothWidthB : ℝ := 1 / 1000

theorem eulerSmoothWidthB_def : eulerSmoothWidthB = 1 / 1000 := by rfl

/-- Half-stencil parameter `p = 3` for the 6th-order ($2p$-point) LeFloch–Mercier–Rohde flux
in the Euler numerical tests (`NT.tex`, line 92). -/
@[expose] def eulerLMROrderP : ℕ := 3

theorem eulerLMROrderP_def : eulerLMROrderP = 3 := by rfl

/-- The 6th-order weights `lmrCoeffs3` satisfy the `eulerLMROrderP = 3` moment conditions. -/
theorem isLMROrderCoeffs_lmrCoeffs3 :
    NumericalAnalysis.FiniteVolume.IsLMROrderCoeffs eulerLMROrderP
      NumericalAnalysis.FiniteVolume.lmrCoeffs3 :=
  NumericalAnalysis.FiniteVolume.isLMROrderCoeffs_lmrCoeffs3

/-- Shu–Osher (1989) Case 6 primitive initial condition `(ρ₀(x), v₀(x), p₀(x))` with
perturbation amplitude `ε` (`NT.tex`, lines 93–98). -/
noncomputable def shuOsherPrimInit (ε x : ℝ) : Fin 3 → ℝ :=
  if x < 1 then ![3.857153, 2.629, 10.333] else ![1 + ε * Real.sin (5 * x), 0, 1]

theorem shuOsherPrimInit_def (ε x : ℝ) :
    shuOsherPrimInit ε x =
      if x < 1 then ![3.857153, 2.629, 10.333] else ![1 + ε * Real.sin (5 * x), 0, 1] := by rfl

/-- Smooth advected density-wave primitive initial condition
`(3.857153 + ε sin(2 x), 2.0, 10.33333)` (`NT.tex`, lines 100–102). -/
noncomputable def smoothEulerWavePrimInit (ε x : ℝ) : Fin 3 → ℝ :=
  ![3.857153 + ε * Real.sin (2 * x), 2.0, 10.33333]

theorem smoothEulerWavePrimInit_def (ε x : ℝ) :
    smoothEulerWavePrimInit ε x = ![3.857153 + ε * Real.sin (2 * x), 2.0, 10.33333] := by rfl

/-- Physical admissibility of the conservative state induced by `shuOsherPrimInit ε x`
whenever `1 < γ` and `|ε| < 1`. -/
theorem isPhysicalEulerState_shuOsherPrimInit {γ ε : ℝ} (hγ : 1 < γ) (hε : |ε| < 1) (x : ℝ) :
    IsPhysicalEulerState γ
      (eulerConsOfPrim γ (shuOsherPrimInit ε x 0) (shuOsherPrimInit ε x 1)
        (shuOsherPrimInit ε x 2)) := by
  rw [shuOsherPrimInit_def]
  split_ifs
  · exact isPhysicalEulerState_eulerConsOfPrim hγ (by norm_num) (by norm_num)
  · have hsin : |ε * Real.sin (5 * x)| ≤ |ε| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
    have hρ : 0 < 1 + ε * Real.sin (5 * x) := by linarith [(abs_le.mp hsin).1]
    exact isPhysicalEulerState_eulerConsOfPrim hγ hρ zero_lt_one

/-- Physical admissibility of the conservative state induced by `smoothEulerWavePrimInit ε x`
whenever `1 < γ` and `|ε| < 3.857153`. -/
theorem isPhysicalEulerState_smoothEulerWavePrimInit {γ ε : ℝ} (hγ : 1 < γ)
    (hε : |ε| < 3.857153) (x : ℝ) :
    IsPhysicalEulerState γ
      (eulerConsOfPrim γ (smoothEulerWavePrimInit ε x 0) (smoothEulerWavePrimInit ε x 1)
        (smoothEulerWavePrimInit ε x 2)) := by
  rw [smoothEulerWavePrimInit_def]
  have hsin : |ε * Real.sin (2 * x)| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
  have hρ : 0 < 3.857153 + ε * Real.sin (2 * x) := by linarith [(abs_le.mp hsin).1]
  exact isPhysicalEulerState_eulerConsOfPrim hγ hρ (by norm_num)

end EulerSection

end Papers.arxiv_2202_13999
