module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gholam Reza Rokni Lamouki, Mahmoud Soufbaf,
   Khosro Tajbakhsh, "Dynamics of Performances in a Competitive Model", arXiv:2212.07630,
   https://arxiv.org/abs/2212.07630. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07630.EigenvalueBifurcation
public import Papers.arxiv_2212_07630.Equilibria
public import Papers.arxiv_2212_07630.Invariance
public import Papers.arxiv_2212_07630.Model
public import Papers.arxiv_2212_07630.NormalForms

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Concrete Parameter, Equilibrium, Bifurcation, and Errata Realizations

This module constructs explicit rational parameter vectors, equilibria, perturbation curves,
normal-form witnesses, and compiling errata counterexamples across all modules of
`Papers/arxiv-2212.07630`, proving non-vacuity of Regions I and II, the Hopf locus $\Omega_0$,
the boundary zero-Hopf locus $\Omega^0$, the quadratic center manifold invariance defect equation,
all four Hopf bifurcation sign cases, and all six zero-Hopf catalog types under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_07630.witnessDimRates`,
  `Papers.arxiv_2212_07630.witnessDimRates_isPositive`,
  `Papers.arxiv_2212_07630.witnessCoexCoeff`,
  `Papers.arxiv_2212_07630.witnessCoexEquil`,
  `Papers.arxiv_2212_07630.witnessCoexEquil_isStrictPositiveEquilibrium`,
  `Papers.arxiv_2212_07630.witnessCoexEquil_inRegionI`,
  `Papers.arxiv_2212_07630.witnessCoexEquil_inRegionII`: strictly positive dimensional and
  dimensionless parameter witnesses with an explicit interior equilibrium lying in both Region I
  and Region II.
* `Papers.arxiv_2212_07630.witnessHopfCoeff`,
  `Papers.arxiv_2212_07630.witnessHopfEquil`,
  `Papers.arxiv_2212_07630.witnessHopfLin_mem_hopfLocus`,
  `Papers.arxiv_2212_07630.witnessHopfCurve`,
  `Papers.arxiv_2212_07630.witnessHopfCurve_transverse_splitting`: strictly positive LV-RM
  interior Hopf equilibrium witness and transverse LV-RM parameter perturbation curve with
  $\mu'(0) \neq 0$.
* `Papers.arxiv_2212_07630.witnessZeroHopfCoeff`,
  `Papers.arxiv_2212_07630.witnessZeroHopfEquil`,
  `Papers.arxiv_2212_07630.witnessZeroHopfEquil_isZeroHopfEquilibrium`,
  `Papers.arxiv_2212_07630.witnessZeroHopfCurve`,
  `Papers.arxiv_2212_07630.witnessZeroHopfCurve_transverse_splitting`: strictly positive LV-RM
  boundary zero-Hopf equilibrium witness on $S_Y$ (`Y^* = 0`) and transverse parameter
  perturbation curve with $\mu'(0) \neq 0$.
* `Papers.arxiv_2212_07630.witnessCenterManifold_invarianceDefect_zero`,
  `Papers.arxiv_2212_07630.hopfBifurcationCase_witnesses`,
  `Papers.arxiv_2212_07630.zeroHopfCatalogType_witnesses`,
  `Papers.arxiv_2212_07630.witnessZeroHopfFirstIntegral_const`: explicit quadratic center
  manifold solution, witnesses for all four Hopf bifurcation sign cases, witnesses for all six
  zero-Hopf catalog types, and conservation of `zeroHopfFirstIntegral` along an explicit ray
  solution.
* `Papers.arxiv_2212_07630.erratum_lem1_positive_a0_not_root`,
  `Papers.arxiv_2212_07630.erratum_th1_constant_perturbation_zero_deriv`,
  `Papers.arxiv_2212_07630.erratum_th2_factorization_fails_when_a_nonzero`,
  `Papers.arxiv_2212_07630.erratum_th2_constant_perturbation_zero_deriv`: compiling
  counterexamples verifying the errata documented in `README.md#formalization-notes`.

## Source correspondence

- `RO_LV-RM.tex` (`arXiv:2212.07630`, Sections 1–3) and
  `README.md#formalization-notes`.
-/

noncomputable section

public section

namespace Papers.arxiv_2212_07630

open Filter Topology

/-! ### 1. Dimensional & Nondimensional Parameter Witness and Region I & II Coexistence -/

/-- Explicit strictly positive dimensional parameter vector `p : DimRates`. -/
@[expose] def witnessDimRates : DimRates where
  rho := 2
  K := 1
  gammaY := 2
  gammaZ := 2
  muY := 1
  muZ := 1
  mY := 1 / 4
  mZ := 1 / 4
  alphaYZ := 1 / 2
  alphaZY := 1 / 2

/-- Definitional formula for `witnessDimRates`. -/
lemma witnessDimRates_def :
    witnessDimRates =
      { rho := 2, K := 1, gammaY := 2, gammaZ := 2, muY := 1, muZ := 1,
        mY := 1 / 4, mZ := 1 / 4, alphaYZ := 1 / 2, alphaZY := 1 / 2 } :=
  rfl

/-- `witnessDimRates` satisfies `DimRates.IsPositive`. -/
theorem witnessDimRates_isPositive : witnessDimRates.IsPositive := by
  rw [DimRates.isPositive_iff]
  norm_num [witnessDimRates_def]

/-- Explicit strictly positive dimensionless parameter vector realizing interior coexistence in
both Region I and Region II. -/
@[expose] def witnessCoexCoeff : LVRMCoefficients where
  a := 2
  b := 2
  c := 1
  d := 1
  mu := 1 / 8
  nu := 1 / 8
  alpha := 1 / 4
  beta := 1 / 4

/-- Definitional formula for `witnessCoexCoeff`. -/
lemma witnessCoexCoeff_def :
    witnessCoexCoeff =
      { a := 2, b := 2, c := 1, d := 1, mu := 1 / 8, nu := 1 / 8,
        alpha := 1 / 4, beta := 1 / 4 } :=
  rfl

/-- Nondimensionalizing `witnessDimRates` yields `witnessCoexCoeff`. -/
theorem toLVRMCoefficients_witnessDimRates :
    toLVRMCoefficients witnessDimRates = witnessCoexCoeff := by
  ext <;> norm_num [witnessDimRates_def, witnessCoexCoeff_def]

/-- `witnessCoexCoeff` satisfies `LVRMCoefficients.IsPositive` and `IsConsumerSymmetric`. -/
theorem witnessCoexCoeff_isPositive_and_symm :
    witnessCoexCoeff.IsPositive ∧ witnessCoexCoeff.IsConsumerSymmetric := by
  refine ⟨?_, ?_⟩
  · rw [← toLVRMCoefficients_witnessDimRates]
    exact witnessDimRates_isPositive.toLVRMCoefficients_isPositive
  · rw [LVRMCoefficients.isConsumerSymmetric_iff]
    norm_num [witnessCoexCoeff_def]

/-- At symmetric abundances `Υ = Π = 1 / 2` and `Ξ = 1 / 2`, `functionalResponseRatio` is `1` and
`competitionAsymmetry` is `(1, 1)`. -/
theorem witnessCoexCoeff_frr_and_asymmetry :
    functionalResponseRatio witnessCoexCoeff (1 / 2) (1 / 2) (1 / 2) = 1 ∧
      competitionAsymmetry witnessCoexCoeff = (1, 1) := by
  refine ⟨?_, ?_⟩
  · refine functionalResponseRatio_eq_one_of_symm ?_ ?_ (by norm_num) ?_ (by norm_num) ?_ <;>
      norm_num [witnessCoexCoeff_def]
  · ext <;> norm_num [witnessCoexCoeff_def]

/-- Explicit strictly positive interior equilibrium `E = (1 / 2, 1 / 2, 1 / 2)` for
`witnessCoexCoeff`. -/
@[expose] def witnessCoexEquil : Fin 3 → ℝ :=
  ![1 / 2, 1 / 2, 1 / 2]

/-- Definitional formula for `witnessCoexEquil`. -/
lemma witnessCoexEquil_def : witnessCoexEquil = ![1 / 2, 1 / 2, 1 / 2] :=
  rfl

/-- `witnessCoexEquil` lies in `strictPositiveRegion` (and hence in `positiveRegion`). -/
theorem witnessCoexEquil_mem_strictPositiveRegion :
    witnessCoexEquil ∈ strictPositiveRegion := by
  rw [mem_strictPositiveRegion_fin3_iff]
  norm_num [witnessCoexEquil_def]

/-- `witnessCoexEquil` is a strictly positive equilibrium of `witnessCoexCoeff`. -/
theorem witnessCoexEquil_isStrictPositiveEquilibrium :
    IsStrictPositiveEquilibrium witnessCoexCoeff witnessCoexEquil := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, witnessCoexEquil_mem_strictPositiveRegion⟩
  · norm_num [witnessCoexCoeff_def, witnessCoexEquil_def]
  · norm_num [witnessCoexCoeff_def, witnessCoexEquil_def]
  · ext i
    fin_cases i <;> norm_num [witnessCoexCoeff_def, witnessCoexEquil_def]

/-- `witnessCoexEquil` lies in Region I (`InRegionI`). -/
theorem witnessCoexEquil_inRegionI :
    InRegionI witnessCoexCoeff (witnessCoexEquil 0) := by
  rw [inRegionI_iff]
  have hsqrt :
      Real.sqrt ((witnessCoexCoeff.alpha * witnessCoexCoeff.a ^ 2 * witnessCoexCoeff.d +
        4 * witnessCoexCoeff.a ^ 2 * witnessCoexCoeff.mu * witnessCoexCoeff.nu -
        4 * witnessCoexCoeff.a * witnessCoexCoeff.b * witnessCoexCoeff.mu * witnessCoexCoeff.nu -
        4 * witnessCoexCoeff.a * witnessCoexCoeff.c * witnessCoexCoeff.nu +
        2 * witnessCoexCoeff.alpha * witnessCoexCoeff.a * witnessCoexCoeff.d +
        4 * witnessCoexCoeff.a * witnessCoexCoeff.d * witnessCoexCoeff.mu +
        witnessCoexCoeff.alpha * witnessCoexCoeff.d) /
        (witnessCoexCoeff.a ^ 2 * witnessCoexCoeff.alpha * witnessCoexCoeff.d)) = 3 / 2 := by
    have harg :
        (witnessCoexCoeff.alpha * witnessCoexCoeff.a ^ 2 * witnessCoexCoeff.d +
          4 * witnessCoexCoeff.a ^ 2 * witnessCoexCoeff.mu * witnessCoexCoeff.nu -
          4 * witnessCoexCoeff.a * witnessCoexCoeff.b * witnessCoexCoeff.mu *
            witnessCoexCoeff.nu -
          4 * witnessCoexCoeff.a * witnessCoexCoeff.c * witnessCoexCoeff.nu +
          2 * witnessCoexCoeff.alpha * witnessCoexCoeff.a * witnessCoexCoeff.d +
          4 * witnessCoexCoeff.a * witnessCoexCoeff.d * witnessCoexCoeff.mu +
          witnessCoexCoeff.alpha * witnessCoexCoeff.d) /
          (witnessCoexCoeff.a ^ 2 * witnessCoexCoeff.alpha * witnessCoexCoeff.d) =
        (3 / 2 : ℝ) ^ 2 := by
      norm_num [witnessCoexCoeff_def]
    rw [harg, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [witnessCoexCoeff_def]
  · norm_num [witnessCoexCoeff_def]
  · norm_num [witnessCoexCoeff_def]
  · norm_num [witnessCoexCoeff_def]
  · norm_num [witnessCoexEquil_def]
  · rw [hsqrt]
    norm_num [witnessCoexCoeff_def, witnessCoexEquil_def]

/-- `witnessCoexEquil` also lies in Region II (`InRegionII`), and `rationalY` / `rationalZ`
recover `1 / 2`. -/
theorem witnessCoexEquil_inRegionII :
    InRegionII witnessCoexCoeff (witnessCoexEquil 0) ∧
      rationalY witnessCoexCoeff (witnessCoexEquil 0) = 1 / 2 ∧
      rationalZ witnessCoexCoeff (witnessCoexEquil 0) = 1 / 2 := by
  have hsqrt :
      Real.sqrt ((-4 * witnessCoexCoeff.a * witnessCoexCoeff.b * witnessCoexCoeff.mu *
        witnessCoexCoeff.nu + witnessCoexCoeff.beta * witnessCoexCoeff.b ^ 2 *
        witnessCoexCoeff.c +
        4 * witnessCoexCoeff.b ^ 2 * witnessCoexCoeff.mu * witnessCoexCoeff.nu +
        2 * witnessCoexCoeff.beta * witnessCoexCoeff.b * witnessCoexCoeff.c +
        4 * witnessCoexCoeff.b * witnessCoexCoeff.c * witnessCoexCoeff.nu -
        4 * witnessCoexCoeff.b * witnessCoexCoeff.d * witnessCoexCoeff.mu +
        witnessCoexCoeff.beta * witnessCoexCoeff.c) /
        (witnessCoexCoeff.b ^ 2 * witnessCoexCoeff.beta * witnessCoexCoeff.c)) = 3 / 2 := by
    have harg :
        (-4 * witnessCoexCoeff.a * witnessCoexCoeff.b * witnessCoexCoeff.mu *
          witnessCoexCoeff.nu + witnessCoexCoeff.beta * witnessCoexCoeff.b ^ 2 *
          witnessCoexCoeff.c +
          4 * witnessCoexCoeff.b ^ 2 * witnessCoexCoeff.mu * witnessCoexCoeff.nu +
          2 * witnessCoexCoeff.beta * witnessCoexCoeff.b * witnessCoexCoeff.c +
          4 * witnessCoexCoeff.b * witnessCoexCoeff.c * witnessCoexCoeff.nu -
          4 * witnessCoexCoeff.b * witnessCoexCoeff.d * witnessCoexCoeff.mu +
          witnessCoexCoeff.beta * witnessCoexCoeff.c) /
          (witnessCoexCoeff.b ^ 2 * witnessCoexCoeff.beta * witnessCoexCoeff.c) =
        (3 / 2 : ℝ) ^ 2 := by
      norm_num [witnessCoexCoeff_def]
    rw [harg, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · rw [inRegionII_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · norm_num [witnessCoexCoeff_def]
    · norm_num [witnessCoexCoeff_def]
    · norm_num [witnessCoexCoeff_def]
    · norm_num [witnessCoexCoeff_def]
    · norm_num [witnessCoexEquil_def]
    · rw [hsqrt]
      norm_num [witnessCoexCoeff_def, witnessCoexEquil_def]
  · norm_num [witnessCoexCoeff_def, witnessCoexEquil_def]
  · norm_num [witnessCoexCoeff_def, witnessCoexEquil_def]

/-! ### 2. Concrete LV-RM Hopf Bifurcation Realization and Transverse Perturbation -/

/-- Explicit strictly positive LV-RM parameter vector realizing an interior Hopf bifurcation. -/
@[expose] def witnessHopfCoeff : LVRMCoefficients where
  a := 8
  b := 8
  c := 4
  d := 4
  mu := 1 / 12
  nu := 1 / 12
  alpha := 2 / 9
  beta := 2 / 9

/-- Definitional formula for `witnessHopfCoeff`. -/
lemma witnessHopfCoeff_def :
    witnessHopfCoeff =
      { a := 8, b := 8, c := 4, d := 4, mu := 1 / 12, nu := 1 / 12,
        alpha := 2 / 9, beta := 2 / 9 } :=
  rfl

/-- Explicit strictly positive interior equilibrium `E_hopf = (1 / 4, 9 / 8, 9 / 8)` for
`witnessHopfCoeff`. -/
@[expose] def witnessHopfEquil : Fin 3 → ℝ :=
  ![1 / 4, 9 / 8, 9 / 8]

/-- Definitional formula for `witnessHopfEquil`. -/
lemma witnessHopfEquil_def : witnessHopfEquil = ![1 / 4, 9 / 8, 9 / 8] :=
  rfl

/-- `witnessHopfCoeff` is strictly positive and `witnessHopfEquil` is a strictly positive
equilibrium. -/
theorem witnessHopf_isPositive_and_equilibrium :
    witnessHopfCoeff.IsPositive ∧
      IsStrictPositiveEquilibrium witnessHopfCoeff witnessHopfEquil := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [LVRMCoefficients.isPositive_iff]
    norm_num [witnessHopfCoeff_def]
  · norm_num [witnessHopfCoeff_def, witnessHopfEquil_def]
  · norm_num [witnessHopfCoeff_def, witnessHopfEquil_def]
  · ext i
    fin_cases i <;> norm_num [witnessHopfCoeff_def, witnessHopfEquil_def]
  · intro i
    fin_cases i <;> norm_num [witnessHopfEquil_def]

/-- Linearization entries `δ_0 = lvrmLinearizationAt witnessHopfCoeff witnessHopfEquil`. -/
@[expose] def witnessHopfLin : LinearizationEntries :=
  lvrmLinearizationAt witnessHopfCoeff witnessHopfEquil

/-- `witnessHopfLin` lies in `hopfLocus` (`a_0 = -1 / 4`, `b_0 = 1 / 48`, `c_0 = -1 / 192`) and
satisfies `HasHopfSpectrum`. -/
theorem witnessHopfLin_mem_hopfLocus :
    witnessHopfLin ∈ hopfLocus ∧
      charpolyCoeffA witnessHopfLin = -1 / 4 ∧
      charpolyCoeffB witnessHopfLin = 1 / 48 ∧
      charpolyCoeffC witnessHopfLin = -1 / 192 ∧
      HasHopfSpectrum (jacobianMatrix witnessHopfLin) := by
  have ha : charpolyCoeffA witnessHopfLin = -1 / 4 := by
    norm_num [witnessHopfLin, witnessHopfCoeff_def, witnessHopfEquil_def]
  have hb : charpolyCoeffB witnessHopfLin = 1 / 48 := by
    norm_num [witnessHopfLin, witnessHopfCoeff_def, witnessHopfEquil_def]
  have hc : charpolyCoeffC witnessHopfLin = -1 / 192 := by
    norm_num [witnessHopfLin, witnessHopfCoeff_def, witnessHopfEquil_def]
  have hmem : witnessHopfLin ∈ hopfLocus := by
    rw [mem_hopfLocus_iff, ha, hb, hc]
    norm_num
  exact ⟨hmem, ha, hb, hc, (lem1_repaired witnessHopfLin).mpr hmem⟩

/-- Smooth LV-RM parameter perturbation curve `ε ↦ φ_hopf(ε)` keeping `witnessHopfEquil` an
exact strictly positive equilibrium for `|ε| < 2 / 27` while crossing `hopfLocus` transversely. -/
@[expose] def witnessHopfCoeffCurve (ε : ℝ) : LVRMCoefficients where
  a := 8
  b := 8
  c := 4
  d := 4
  mu := 1 / 12 - (9 / 8) * ε
  nu := 1 / 12
  alpha := 2 / 9 + ε
  beta := 2 / 9

/-- Linearization curve `ε ↦ lvrmLinearizationAt (witnessHopfCoeffCurve ε) witnessHopfEquil`. -/
@[expose] def witnessHopfCurve (ε : ℝ) : LinearizationEntries :=
  lvrmLinearizationAt (witnessHopfCoeffCurve ε) witnessHopfEquil

private lemma witnessHopfCurve_base_and_coeffs (ε : ℝ) :
    witnessHopfCurve 0 = witnessHopfLin ∧
      IsEquilibrium (witnessHopfCoeffCurve ε) witnessHopfEquil ∧
      charpolyCoeffA (witnessHopfCurve ε) = -1 / 4 ∧
      charpolyCoeffB (witnessHopfCurve ε) = 1 / 48 - (9 / 32) * ε ∧
      charpolyCoeffC (witnessHopfCurve ε) = -1 / 192 + (3 / 128) * ε := by
  refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · ext <;> norm_num [witnessHopfCurve, witnessHopfLin, witnessHopfCoeffCurve,
      witnessHopfCoeff_def, witnessHopfEquil_def]
  · norm_num [witnessHopfCoeffCurve, witnessHopfEquil_def]
  · norm_num [witnessHopfCoeffCurve, witnessHopfEquil_def]
  · ext i
    fin_cases i
    · change lvrmField (witnessHopfCoeffCurve ε) witnessHopfEquil 0 = 0
      norm_num [witnessHopfCoeffCurve, witnessHopfEquil_def]
    · change lvrmField (witnessHopfCoeffCurve ε) witnessHopfEquil 1 = 0
      simp only [lvrmField_one, witnessHopfCoeffCurve, witnessHopfEquil_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · change lvrmField (witnessHopfCoeffCurve ε) witnessHopfEquil 2 = 0
      norm_num [witnessHopfCoeffCurve, witnessHopfEquil_def]
  · simp only [charpolyCoeffA_apply, witnessHopfCurve, witnessHopfCoeffCurve, witnessHopfEquil_def,
      lvrmLinearizationAt_b1, lvrmLinearizationAt_c1, lvrmLinearizationAt_d1,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [charpolyCoeffB_apply, witnessHopfCurve, witnessHopfCoeffCurve, witnessHopfEquil_def,
      lvrmLinearizationAt_b1, lvrmLinearizationAt_b5, lvrmLinearizationAt_b6,
      lvrmLinearizationAt_c1, lvrmLinearizationAt_c2, lvrmLinearizationAt_c10,
      lvrmLinearizationAt_d1, lvrmLinearizationAt_d2, lvrmLinearizationAt_d6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · simp only [charpolyCoeffC_apply, witnessHopfCurve, witnessHopfCoeffCurve, witnessHopfEquil_def,
      lvrmLinearizationAt_b1, lvrmLinearizationAt_b5, lvrmLinearizationAt_b6,
      lvrmLinearizationAt_c1, lvrmLinearizationAt_c2, lvrmLinearizationAt_c10,
      lvrmLinearizationAt_d1, lvrmLinearizationAt_d2, lvrmLinearizationAt_d6,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

/-- Repaired Theorem `th1` applied to `witnessHopfCurve`: produces smooth eigenvalue branches
with nonzero crossing speed `μ'(0) ≠ 0`. -/
theorem witnessHopfCurve_transverse_splitting :
    ∃ (U : Set ℝ) (μ om lam3 : ℝ → ℝ) (μ' : ℝ),
      U ∈ 𝓝 (0 : ℝ) ∧
      (∀ ε ∈ U,
        (jacobianMatrix (witnessHopfCurve ε)).charpoly =
          (Polynomial.X - Polynomial.C (lam3 ε)) *
            ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) ∧
        0 < om ε ∧ lam3 ε ≠ 0) ∧
      HasDerivAt μ μ' 0 ∧ μ' ≠ 0 := by
  have hδ₀ : witnessHopfCurve 0 ∈ hopfLocus := by
    rw [(witnessHopfCurve_base_and_coeffs 0).1]
    exact witnessHopfLin_mem_hopfLocus.1
  have hcont : LinearizationEntries.ContinuousAt witnessHopfCurve 0 := by
    rw [LinearizationEntries.continuousAt_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [witnessHopfCurve, witnessHopfCoeffCurve, witnessHopfEquil_def,
        lvrmLinearizationAt_b1, lvrmLinearizationAt_b5, lvrmLinearizationAt_b6,
        lvrmLinearizationAt_c1, lvrmLinearizationAt_c2, lvrmLinearizationAt_c10,
        lvrmLinearizationAt_d1, lvrmLinearizationAt_d2, lvrmLinearizationAt_d6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      fun_prop
  obtain ⟨U, μ, om, lam3, hU, hfac, _, _, _, _, _, htrans⟩ := th1_repaired hδ₀ hcont
  have ha' : HasDerivAt (fun ε ↦ charpolyCoeffA (witnessHopfCurve ε)) 0 0 := by
    have hfun : (fun ε ↦ charpolyCoeffA (witnessHopfCurve ε)) = fun _ ↦ (-1 / 4 : ℝ) :=
      funext fun ε ↦ (witnessHopfCurve_base_and_coeffs ε).2.2.1
    rw [hfun]
    exact hasDerivAt_const 0 (-1 / 4 : ℝ)
  have hb' : HasDerivAt (fun ε ↦ charpolyCoeffB (witnessHopfCurve ε)) (-9 / 32) 0 := by
    have hfun : (fun ε ↦ charpolyCoeffB (witnessHopfCurve ε)) =
        fun ε ↦ (1 / 48 : ℝ) - (9 / 32) * ε :=
      funext fun ε ↦ (witnessHopfCurve_base_and_coeffs ε).2.2.2.1
    rw [hfun]
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (-9 / 32 : ℝ)).const_add (1 / 48 : ℝ) using 1
    · funext ε
      ring
    · ring
  have hc' : HasDerivAt (fun ε ↦ charpolyCoeffC (witnessHopfCurve ε)) (3 / 128) 0 := by
    have hfun : (fun ε ↦ charpolyCoeffC (witnessHopfCurve ε)) =
        fun ε ↦ (-1 / 192 : ℝ) + (3 / 128) * ε :=
      funext fun ε ↦ (witnessHopfCurve_base_and_coeffs ε).2.2.2.2
    rw [hfun]
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul (3 / 128 : ℝ)).const_add (-1 / 192 : ℝ) using 1
    ring
  obtain ⟨μ', hμ', _, hμ'_ne⟩ := htrans ha' hb' hc'
  have hne : (3 / 128 : ℝ) - charpolyCoeffA (witnessHopfCurve 0) * (-9 / 32) -
      charpolyCoeffB (witnessHopfCurve 0) * 0 ≠ 0 := by
    rw [(witnessHopfCurve_base_and_coeffs 0).2.2.1, (witnessHopfCurve_base_and_coeffs 0).2.2.2.1]
    norm_num
  exact ⟨U, μ, om, lam3, μ', hU, hfac, hμ', hμ'_ne.mpr hne⟩

/-! ### 3. Concrete Boundary Zero-Hopf LV-RM Realization and Transverse Perturbation -/

/-- Explicit strictly positive LV-RM parameter vector realizing a boundary zero-Hopf equilibrium
on `S_Y` (`Y^* = 0`). -/
@[expose] def witnessZeroHopfCoeff : LVRMCoefficients where
  a := 1
  b := 3
  c := 6
  d := 2
  mu := 1 / 6
  nu := 1 / 3
  alpha := 1
  beta := 1

/-- Definitional formula for `witnessZeroHopfCoeff`. -/
lemma witnessZeroHopfCoeff_def :
    witnessZeroHopfCoeff =
      { a := 1, b := 3, c := 6, d := 2, mu := 1 / 6, nu := 1 / 3, alpha := 1, beta := 1 } :=
  rfl

/-- Explicit boundary equilibrium `E^0 = (1 / 3, 0, 4 / 3) ∈ boundaryFaceY` for
`witnessZeroHopfCoeff`. -/
@[expose] def witnessZeroHopfEquil : Fin 3 → ℝ :=
  ![1 / 3, 0, 4 / 3]

/-- Definitional formula for `witnessZeroHopfEquil`. -/
lemma witnessZeroHopfEquil_def : witnessZeroHopfEquil = ![1 / 3, 0, 4 / 3] :=
  rfl

/-- `witnessZeroHopfCoeff` is strictly positive and `witnessZeroHopfEquil` is an equilibrium on
`boundaryFaceY`. -/
theorem witnessZeroHopf_isPositive_and_equilibrium :
    witnessZeroHopfCoeff.IsPositive ∧
      witnessZeroHopfEquil ∈ boundaryFaceY ∧
      IsEquilibrium witnessZeroHopfCoeff witnessZeroHopfEquil := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [LVRMCoefficients.isPositive_iff]
    norm_num [witnessZeroHopfCoeff_def]
  · rw [mem_boundaryFaceY_iff]
    norm_num [witnessZeroHopfEquil_def]
  · norm_num [witnessZeroHopfCoeff_def, witnessZeroHopfEquil_def]
  · norm_num [witnessZeroHopfCoeff_def, witnessZeroHopfEquil_def]
  · ext i
    fin_cases i <;> norm_num [witnessZeroHopfCoeff_def, witnessZeroHopfEquil_def]

/-- Linearization entries `δ^0 = lvrmLinearizationAt witnessZeroHopfCoeff witnessZeroHopfEquil`. -/
@[expose] def witnessZeroHopfLin : LinearizationEntries :=
  lvrmLinearizationAt witnessZeroHopfCoeff witnessZeroHopfEquil

/-- `witnessZeroHopfLin` lies in `zeroHopfLocus` (`a^0 = 0`, `b^0 = 1 / 9`, `c^0 = 0`). -/
theorem witnessZeroHopfLin_mem_zeroHopfLocus :
    witnessZeroHopfLin ∈ zeroHopfLocus ∧
      charpolyCoeffA witnessZeroHopfLin = 0 ∧
      charpolyCoeffB witnessZeroHopfLin = 1 / 9 ∧
      charpolyCoeffC witnessZeroHopfLin = 0 := by
  have ha : charpolyCoeffA witnessZeroHopfLin = 0 := by
    norm_num [witnessZeroHopfLin, witnessZeroHopfCoeff_def, witnessZeroHopfEquil_def]
  have hb : charpolyCoeffB witnessZeroHopfLin = 1 / 9 := by
    norm_num [witnessZeroHopfLin, witnessZeroHopfCoeff_def, witnessZeroHopfEquil_def]
  have hc : charpolyCoeffC witnessZeroHopfLin = 0 := by
    norm_num [witnessZeroHopfLin, witnessZeroHopfCoeff_def, witnessZeroHopfEquil_def]
  have hmem : witnessZeroHopfLin ∈ zeroHopfLocus := by
    rw [mem_zeroHopfLocus_iff, ha, hb, hc]
    norm_num
  exact ⟨hmem, ha, hb, hc⟩

/-- `witnessZeroHopfEquil` is an isolated equilibrium and therefore a genuine zero-Hopf
equilibrium (`IsZeroHopfEquilibrium`). -/
theorem witnessZeroHopfEquil_isZeroHopfEquilibrium :
    IsZeroHopfEquilibrium witnessZeroHopfCoeff witnessZeroHopfEquil := by
  rw [isZeroHopfEquilibrium_iff, isIsolatedEquilibrium_iff_exists_nhds]
  refine ⟨⟨witnessZeroHopf_isPositive_and_equilibrium.2.2, ?_⟩,
    (lem2 witnessZeroHopfLin).mpr witnessZeroHopfLin_mem_zeroHopfLocus.1⟩
  let U : Set (Fin 3 → ℝ) :=
    {x | 1 / 6 < x 0 ∧ x 0 < 1 / 2 ∧ 1 / 2 < x 2 ∧ x 2 < 2}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_apply 0) continuous_const).inter
        ((isOpen_lt continuous_const (continuous_apply 2)).inter
          (isOpen_lt (continuous_apply 2) continuous_const)))
  have hU_mem : witnessZeroHopfEquil ∈ U := by
    dsimp only [U]
    norm_num [witnessZeroHopfEquil_def]
  refine ⟨U, hU_open.mem_nhds hU_mem, ?_⟩
  refine Set.Subset.antisymm ?_
    (Set.singleton_subset_iff.mpr ⟨hU_mem, witnessZeroHopf_isPositive_and_equilibrium.2.2⟩)
  intro x ⟨hxU, hxEq⟩
  rcases hxU with ⟨hx0_lo, hx0_hi, hx2_lo, _⟩
  have hx0_ne : x 0 ≠ 0 := by linarith
  have hx2_ne : x 2 ≠ 0 := by linarith
  have hA_pos : 0 < 1 + x 0 := by linarith
  have hB_pos : 0 < 1 + 3 * x 0 := by linarith
  have hf0 : x 0 * (1 - x 0 - x 1 / (1 + x 0) - x 2 / (1 + 3 * x 0)) = 0 := by
    have h0 : lvrmField witnessZeroHopfCoeff x 0 = 0 := congrFun hxEq.2 0
    rw [lvrmField_zero] at h0
    simp only [witnessZeroHopfCoeff_def] at h0
    linear_combination h0
  have heq0 : 1 - x 0 - x 1 / (1 + x 0) - x 2 / (1 + 3 * x 0) = 0 :=
    (mul_eq_zero.mp hf0).resolve_left hx0_ne
  have hf2 : x 2 * (2 * x 0 / (1 + 3 * x 0) - 1 / 3 - x 1) = 0 := by
    have h2 : lvrmField witnessZeroHopfCoeff x 2 = 0 := congrFun hxEq.2 2
    rw [lvrmField_two] at h2
    simp only [witnessZeroHopfCoeff_def] at h2
    linear_combination h2
  have heq2 : 2 * x 0 / (1 + 3 * x 0) - 1 / 3 - x 1 = 0 :=
    (mul_eq_zero.mp hf2).resolve_left hx2_ne
  have hx1_eq : x 1 = (3 * x 0 - 1) / (3 * (1 + 3 * x 0)) := by
    have hmul : 3 * (1 + 3 * x 0) * (2 * x 0 / (1 + 3 * x 0) - 1 / 3 - x 1) = 0 := by
      rw [heq2, mul_zero]
    have hdiv : (1 + 3 * x 0) * (2 * x 0 / (1 + 3 * x 0)) = 2 * x 0 :=
      mul_div_cancel₀ _ hB_pos.ne'
    have hlin : 3 * (1 + 3 * x 0) * x 1 = 3 * x 0 - 1 := by
      linear_combination -hmul + 3 * hdiv
    rw [eq_div_iff (by positivity)]
    linarith
  by_cases hx1_zero : x 1 = 0
  · have hx0_val : x 0 = 1 / 3 := by
      rw [hx1_eq, div_eq_zero_iff] at hx1_zero
      have h3x : 3 * x 0 - 1 = 0 := hx1_zero.resolve_right (by positivity)
      linarith
    have hx2_val : x 2 = 4 / 3 := by
      rw [hx0_val, hx1_zero] at heq0
      linarith
    rw [Set.mem_singleton_iff]
    ext i
    fin_cases i <;> simp [witnessZeroHopfEquil_def, hx0_val, hx1_zero, hx2_val]
  · exfalso
    have hf1 : x 1 * (6 * x 0 / (1 + x 0) - 1 / 6 - x 2) = 0 := by
      have h1 : lvrmField witnessZeroHopfCoeff x 1 = 0 := congrFun hxEq.2 1
      rw [lvrmField_one] at h1
      simp only [witnessZeroHopfCoeff_def] at h1
      linear_combination h1
    have heq1 : 6 * x 0 / (1 + x 0) - 1 / 6 - x 2 = 0 :=
      (mul_eq_zero.mp hf1).resolve_left hx1_zero
    have hx2_eq : x 2 = (35 * x 0 - 1) / (6 * (1 + x 0)) := by
      have hmul : 6 * (1 + x 0) * (6 * x 0 / (1 + x 0) - 1 / 6 - x 2) = 0 := by
        rw [heq1, mul_zero]
      have hdiv : (1 + x 0) * (6 * x 0 / (1 + x 0)) = 6 * x 0 :=
        mul_div_cancel₀ _ hA_pos.ne'
      have hlin : 6 * (1 + x 0) * x 2 = 35 * x 0 - 1 := by
        linear_combination -hmul + 6 * hdiv
      rw [eq_div_iff (by positivity)]
      linarith
    have hpoly_zero :
        6 * (1 + x 0) * (1 + 3 * x 0) *
          (1 - x 0 - x 1 / (1 + x 0) - x 2 / (1 + 3 * x 0)) = 0 := by
      rw [heq0, mul_zero]
    rw [hx1_eq, hx2_eq] at hpoly_zero
    have hnum : (3 * x 0 - 1) * (-(6 * x 0 ^ 2 + 4 * x 0 + 9)) = 0 := by
      have hden_ne : (1 + x 0) * (1 + 3 * x 0) ≠ 0 := by positivity
      have hcleared :
          6 * (1 + x 0) * (1 + 3 * x 0) * (1 - x 0) - 2 * (3 * x 0 - 1) - (35 * x 0 - 1) = 0 := by
        field_simp [hden_ne] at hpoly_zero
        linarith
      linarith [show (3 * x 0 - 1) * (-(6 * x 0 ^ 2 + 4 * x 0 + 9)) =
        6 * (1 + x 0) * (1 + 3 * x 0) * (1 - x 0) - 2 * (3 * x 0 - 1) - (35 * x 0 - 1) by ring]
    rcases mul_eq_zero.mp hnum with h3x | hquad
    · apply hx1_zero
      rw [hx1_eq, h3x, zero_div]
    · nlinarith [sq_nonneg (x 0 + 1 / 3)]

/-- Smooth LV-RM parameter perturbation curve `ε ↦ φ^0(ε)` crossing `zeroHopfLocus` transversely
along the boundary equilibrium family `witnessZeroHopfEquilCurve ε` on `boundaryFaceY`. -/
@[expose] def witnessZeroHopfCoeffCurve (ε : ℝ) : LVRMCoefficients where
  a := 1
  b := 3 + ε
  c := 6
  d := 2
  mu := 1 / 6 - (2 / 9) * ε
  nu := 2 / (6 + ε)
  alpha := 1
  beta := 1

/-- Smooth family of boundary equilibria `ε ↦ (1 / 3, 0, 4 / 3 + (2 / 9) ε) ∈ boundaryFaceY`
for `witnessZeroHopfCoeffCurve ε`. -/
@[expose] def witnessZeroHopfEquilCurve (ε : ℝ) : Fin 3 → ℝ :=
  ![1 / 3, 0, 4 / 3 + (2 / 9) * ε]

/-- Linearization curve
`ε ↦ lvrmLinearizationAt (witnessZeroHopfCoeffCurve ε) (witnessZeroHopfEquilCurve ε)`. -/
@[expose] def witnessZeroHopfCurve (ε : ℝ) : LinearizationEntries :=
  lvrmLinearizationAt (witnessZeroHopfCoeffCurve ε) (witnessZeroHopfEquilCurve ε)

private lemma witnessZeroHopfCurve_base_and_coeffs {ε : ℝ} (h6 : 6 + ε ≠ 0) :
    witnessZeroHopfCurve 0 = witnessZeroHopfLin ∧
      IsEquilibrium (witnessZeroHopfCoeffCurve ε) (witnessZeroHopfEquilCurve ε) ∧
      charpolyCoeffA (witnessZeroHopfCurve ε) = -ε / (3 * (6 + ε)) ∧
      charpolyCoeffB (witnessZeroHopfCurve ε) = 4 / (6 + ε) ^ 2 ∧
      charpolyCoeffC (witnessZeroHopfCurve ε) = 0 := by
  have hB : 1 + (3 + ε) * (1 / 3 : ℝ) = (6 + ε) / 3 := by ring
  have hB_ne : 1 + (3 + ε) * (1 / 3 : ℝ) ≠ 0 := by rw [hB]; positivity [h6]
  refine ⟨?_, ⟨⟨by norm_num [witnessZeroHopfCoeffCurve, witnessZeroHopfEquilCurve], hB_ne⟩, ?_⟩,
    ?_, ?_, ?_⟩
  · ext <;> norm_num [witnessZeroHopfCurve, witnessZeroHopfLin, witnessZeroHopfCoeffCurve,
      witnessZeroHopfEquilCurve, witnessZeroHopfCoeff_def, witnessZeroHopfEquil_def]
  · ext i
    fin_cases i
    · change lvrmField (witnessZeroHopfCoeffCurve ε) (witnessZeroHopfEquilCurve ε) 0 = 0
      simp only [lvrmField_zero, witnessZeroHopfCoeffCurve, witnessZeroHopfEquilCurve,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hB]
      field_simp [h6]
      ring
    · change lvrmField (witnessZeroHopfCoeffCurve ε) (witnessZeroHopfEquilCurve ε) 1 = 0
      simp [lvrmField_one, witnessZeroHopfEquilCurve]
    · change lvrmField (witnessZeroHopfCoeffCurve ε) (witnessZeroHopfEquilCurve ε) 2 = 0
      simp only [lvrmField_two, witnessZeroHopfCoeffCurve, witnessZeroHopfEquilCurve,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hB]
      field_simp [h6]
      ring
  · simp only [charpolyCoeffA_apply, witnessZeroHopfCurve, witnessZeroHopfCoeffCurve,
      witnessZeroHopfEquilCurve, lvrmLinearizationAt_b1, lvrmLinearizationAt_c1,
      lvrmLinearizationAt_d1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hB]
    field_simp [h6]
    ring
  · simp only [charpolyCoeffB_apply, witnessZeroHopfCurve, witnessZeroHopfCoeffCurve,
      witnessZeroHopfEquilCurve, lvrmLinearizationAt_b1, lvrmLinearizationAt_b5,
      lvrmLinearizationAt_b6, lvrmLinearizationAt_c1, lvrmLinearizationAt_c2,
      lvrmLinearizationAt_c10, lvrmLinearizationAt_d1, lvrmLinearizationAt_d2,
      lvrmLinearizationAt_d6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hB]
    field_simp [h6]
    ring
  · simp only [charpolyCoeffC_apply, witnessZeroHopfCurve, witnessZeroHopfCoeffCurve,
      witnessZeroHopfEquilCurve, lvrmLinearizationAt_b1, lvrmLinearizationAt_b5,
      lvrmLinearizationAt_b6, lvrmLinearizationAt_c1, lvrmLinearizationAt_c2,
      lvrmLinearizationAt_c10, lvrmLinearizationAt_d1, lvrmLinearizationAt_d2,
      lvrmLinearizationAt_d6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hB]
    field_simp [h6]
    ring

/-- Repaired Theorem `th2` applied to `witnessZeroHopfCurve`: produces smooth eigenvalue branches
with nonzero crossing speed `μ'(0) ≠ 0`. -/
theorem witnessZeroHopfCurve_transverse_splitting :
    ∃ (U : Set ℝ) (μ om lam3 : ℝ → ℝ) (μ' : ℝ),
      U ∈ 𝓝 (0 : ℝ) ∧
      (∀ ε ∈ U,
        (jacobianMatrix (witnessZeroHopfCurve ε)).charpoly =
          (Polynomial.X - Polynomial.C (lam3 ε)) *
            ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2)) ∧
        0 < om ε ∧
        lam3 ε = -(charpolyCoeffA (witnessZeroHopfCurve ε) + 2 * μ ε)) ∧
      HasDerivAt μ μ' 0 ∧ μ' ≠ 0 := by
  have hδ₀ : witnessZeroHopfCurve 0 ∈ zeroHopfLocus := by
    rw [(witnessZeroHopfCurve_base_and_coeffs (ε := 0) (by norm_num)).1]
    exact witnessZeroHopfLin_mem_zeroHopfLocus.1
  have hcont : LinearizationEntries.ContinuousAt witnessZeroHopfCurve 0 := by
    rw [LinearizationEntries.continuousAt_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals
      dsimp only [witnessZeroHopfCurve, witnessZeroHopfCoeffCurve, witnessZeroHopfEquilCurve,
        lvrmLinearizationAt_b1, lvrmLinearizationAt_b5, lvrmLinearizationAt_b6,
        lvrmLinearizationAt_c1, lvrmLinearizationAt_c2, lvrmLinearizationAt_c10,
        lvrmLinearizationAt_d1, lvrmLinearizationAt_d2, lvrmLinearizationAt_d6,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      fun_prop (disch := norm_num)
  obtain ⟨U, μ, om, lam3, hU, hfac, _, _, _, _, htrans⟩ := th2_repaired hδ₀ hcont
  have hev6 : ∀ᶠ ε in 𝓝 (0 : ℝ), 6 + ε ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
  have ha' : HasDerivAt (fun ε ↦ charpolyCoeffA (witnessZeroHopfCurve ε)) (-1 / 18) 0 := by
    have hev : (fun ε ↦ charpolyCoeffA (witnessZeroHopfCurve ε)) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ -ε / (3 * (6 + ε)) := by
      filter_upwards [hev6] with ε h6
      exact (witnessZeroHopfCurve_base_and_coeffs h6).2.2.1
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hnum : HasDerivAt (fun ε : ℝ ↦ -ε) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
    have hden : HasDerivAt (fun ε : ℝ ↦ 3 * (6 + ε)) 3 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_add (6 : ℝ)).const_mul (3 : ℝ) using 1
      ring
    convert hnum.div hden (by norm_num) using 1
    norm_num
  have hb' : HasDerivAt (fun ε ↦ charpolyCoeffB (witnessZeroHopfCurve ε)) (-1 / 27) 0 := by
    have hev : (fun ε ↦ charpolyCoeffB (witnessZeroHopfCurve ε)) =ᶠ[𝓝 (0 : ℝ)]
        fun ε ↦ 4 / (6 + ε) ^ 2 := by
      filter_upwards [hev6] with ε h6
      exact (witnessZeroHopfCurve_base_and_coeffs h6).2.2.2.1
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    have hden : HasDerivAt (fun ε : ℝ ↦ (6 + ε) ^ 2) 12 0 := by
      convert ((hasDerivAt_id' (0 : ℝ)).const_add (6 : ℝ)).pow 2 using 1
      norm_num
    convert (hasDerivAt_const (0 : ℝ) (4 : ℝ)).div hden (by norm_num) using 1
    norm_num
  have hc' : HasDerivAt (fun ε ↦ charpolyCoeffC (witnessZeroHopfCurve ε)) 0 0 := by
    have hev : (fun ε ↦ charpolyCoeffC (witnessZeroHopfCurve ε)) =ᶠ[𝓝 (0 : ℝ)]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hev6] with ε h6
      exact (witnessZeroHopfCurve_base_and_coeffs h6).2.2.2.2
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
  obtain ⟨μ', hμ', _, hμ'_ne⟩ := htrans ha' hb' hc'
  have hne : (0 : ℝ) - charpolyCoeffB (witnessZeroHopfCurve 0) * (-1 / 18) ≠ 0 := by
    rw [(witnessZeroHopfCurve_base_and_coeffs (ε := 0) (by norm_num)).2.2.2.1]
    norm_num
  exact ⟨U, μ, om, lam3, μ', hU, hfac, hμ', hμ'_ne.mpr hne⟩

/-! ### 4. Quadratic Center Manifold, Hopf Cases, and Zero-Hopf Catalog Witnesses -/

/-- Concrete quadratic center manifold witness (`ω₀ = 1`, `λ₃ = -1`, `h_uu = h_vv = 2`,
`h_uv = 0`) yielding `(θ, κ, ι) = (1, 0, 1)` and identically vanishing
`Dynamics.invarianceDefect`. -/
theorem witnessCenterManifold_invarianceDefect_zero :
    centerManifoldQuadCoeffs 1 (-1) 2 0 2 = (1, 0, 1) ∧
      ∀ uv : ℝ × ℝ,
        Dynamics.invarianceDefect
          (hopfCenterLinear 1)
          ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
          (0 : (ℝ × ℝ) × ℝ → ℝ × ℝ)
          (fun uvw : (ℝ × ℝ) × ℝ ↦
            (2 / 2) * uvw.1.1 ^ 2 + 0 * uvw.1.1 * uvw.1.2 + (2 / 2) * uvw.1.2 ^ 2)
          (quadCenterManifold 1 0 1)
          (quadCenterManifoldFDeriv 1 0 1 uv)
          uv = 0 := by
  have hcoeffs : centerManifoldQuadCoeffs 1 (-1) 2 0 2 = (1, 0, 1) := by
    ext <;> norm_num
  refine ⟨hcoeffs, fun uv ↦ ?_⟩
  have hdef := invarianceDefect_quadCenterManifold_eq_zero (ω₀ := 1) (lam3 := -1)
    (by norm_num) (by norm_num) 2 0 2 uv
  simpa [hcoeffs] using hdef

/-- Concrete witnesses realizing all four `HopfBifurcationCase` sign regimes (`case1`..`case4`). -/
theorem hopfBifurcationCase_witnesses :
    HopfBifurcationCase.case1.Matches (-1) (firstLyapunovCoeff 1 0 0 0 (-16) 0 0 0 0 0 0) ∧
      HopfBifurcationCase.case2.Matches 1 (firstLyapunovCoeff 1 0 0 0 (-16) 0 0 0 0 0 0) ∧
      HopfBifurcationCase.case3.Matches 1 (firstLyapunovCoeff 1 0 0 0 16 0 0 0 0 0 0) ∧
      HopfBifurcationCase.case4.Matches (-1) (firstLyapunovCoeff 1 0 0 0 16 0 0 0 0 0 0) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩ <;>
    norm_num [firstLyapunovCoeff_apply]

/-- Concrete witnesses realizing all six `ZeroHopfCatalogType` parameter regions
(`typeI`..`typeIVb`). -/
theorem zeroHopfCatalogType_witnesses :
    ZeroHopfCatalogType.typeI.Matches 1 1 ∧
      ZeroHopfCatalogType.typeIIa.Matches (-1 / 2) 1 ∧
      ZeroHopfCatalogType.typeIIb.Matches (-2) 1 ∧
      ZeroHopfCatalogType.typeIII.Matches 1 (-1) ∧
      ZeroHopfCatalogType.typeIVa.Matches (-1 / 2) (-1) ∧
      ZeroHopfCatalogType.typeIVb.Matches (-2) (-1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- Concrete conservation witness for `zeroHopfFirstIntegral`: along the explicit ray solution
`t ↦ ((1 - t)⁻¹, (1 - t)⁻¹)` of `zeroHopfNormalFormField 1 (-2)` on `Set.Iio 1`,
`zeroHopfFirstIntegral 1 (-2)` is constant (and identically zero). -/
theorem witnessZeroHopfFirstIntegral_const {t₁ t₂ : ℝ} (ht₁ : t₁ < 1) (ht₂ : t₂ < 1) :
    let rz : ℝ → ℝ × ℝ := fun t ↦ ((1 - t)⁻¹, (1 - t)⁻¹)
    IsIntegralCurveOn rz (fun _ ↦ zeroHopfNormalFormField 1 (-2)) (Set.Iio 1) ∧
      zeroHopfFirstIntegral 1 (-2) (rz t₁).1 (rz t₁).2 =
        zeroHopfFirstIntegral 1 (-2) (rz t₂).1 (rz t₂).2 := by
  intro rz
  have hcurve : IsIntegralCurveOn rz (fun _ ↦ zeroHopfNormalFormField 1 (-2)) (Set.Iio 1) := by
    intro t ht
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
    have hd1 : HasDerivAt (fun τ ↦ 1 - τ) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hd_inv : HasDerivAt (fun τ ↦ (1 - τ)⁻¹) (((1 - t)⁻¹) ^ 2) t := by
      convert (hasDerivAt_inv h1t).comp t hd1 using 1
      · funext τ
        rfl
      · field_simp [h1t]
    have hd_pair : HasDerivAt rz (((1 - t)⁻¹) ^ 2, ((1 - t)⁻¹) ^ 2) t := hd_inv.prodMk hd_inv
    have hval : (((1 - t)⁻¹) ^ 2, ((1 - t)⁻¹) ^ 2) = zeroHopfNormalFormField 1 (-2) (rz t) := by
      ext <;> simp [rz, zeroHopfNormalFormField_apply] <;> field_simp [h1t]; norm_num
    rw [hval] at hd_pair
    exact hd_pair.hasDerivWithinAt
  exact ⟨hcurve, zeroHopfFirstIntegral_const_on (by norm_num) (convex_Iio 1) hcurve
    (fun t ht ↦ inv_pos.mpr (sub_pos.mpr ht)) ht₁ ht₂⟩

/-! ### 5. Compiling Errata Counterexamples (`README.md#formalization-notes`) -/

/-- Counterexample linearization `δ_0 ∈ hopfLocus` with `a(δ_0) = 1`, `b(δ_0) = 1`,
`c(δ_0) = 1`. -/
@[expose] def erratumHopfLin : LinearizationEntries where
  b1 := 0
  b5 := -1
  b6 := 0
  c1 := 0
  c2 := 1
  c10 := 0
  d1 := -1
  d2 := 0
  d6 := 0

/-- **Erratum 1 Counterexample (`README.md#formalization-notes`, Item 1)**:
`erratumHopfLin ∈ hopfLocus` has `a_0 = charpolyCoeffA erratumHopfLin = 1`, yet `+a_0` is NOT an
eigenvalue (`P(1) = 4 ≠ 0`), whereas `-a_0 = -1` IS a root (`P(-1) = 0`). -/
theorem erratum_lem1_positive_a0_not_root :
    erratumHopfLin ∈ hopfLocus ∧
      charpolyCoeffA erratumHopfLin = 1 ∧
      (jacobianMatrix erratumHopfLin).charpoly.eval (charpolyCoeffA erratumHopfLin) = 4 ∧
      (jacobianMatrix erratumHopfLin).charpoly.eval (charpolyCoeffA erratumHopfLin) ≠ 0 ∧
      (jacobianMatrix erratumHopfLin).charpoly.eval (-charpolyCoeffA erratumHopfLin) = 0 := by
  have ha : charpolyCoeffA erratumHopfLin = 1 := by norm_num [erratumHopfLin]
  have hb : charpolyCoeffB erratumHopfLin = 1 := by norm_num [erratumHopfLin]
  have hc : charpolyCoeffC erratumHopfLin = 1 := by norm_num [erratumHopfLin]
  have hmem : erratumHopfLin ∈ hopfLocus := by
    rw [mem_hopfLocus_iff, ha, hb, hc]
    norm_num
  have hp_pos :
      (jacobianMatrix erratumHopfLin).charpoly.eval (charpolyCoeffA erratumHopfLin) = 4 := by
    rw [eval_charpoly_jacobianMatrix, ha, hb, hc]
    norm_num
  have hp_neg :
      (jacobianMatrix erratumHopfLin).charpoly.eval (-charpolyCoeffA erratumHopfLin) = 0 := by
    rw [eval_charpoly_jacobianMatrix, ha, hb, hc]
    norm_num
  exact ⟨hmem, ha, hp_pos, by rw [hp_pos]; norm_num, hp_neg⟩

/-- **Erratum 2 Counterexample (`README.md#formalization-notes`, Item 2)**:
For the constant perturbation `δ(ε) ≡ erratumHopfLin`, `δ(0) ∈ hopfLocus` and `δ` is continuous
(and smooth) at `0`, yet every differentiable root branch `μ` factoring
`(jacobianMatrix (δ ε)).charpoly = (X - C (lam3 ε)) * ((X - C (μ ε))^2 + C (om ε ^ 2))` near
`0` has `μ'(0) = 0` (disproving the unconditional `μ'(0) ≠ 0` claim in Theorem `th1`). -/
theorem erratum_th1_constant_perturbation_zero_deriv :
    let δ : ℝ → LinearizationEntries := fun _ ↦ erratumHopfLin
    δ 0 ∈ hopfLocus ∧
      LinearizationEntries.ContinuousAt δ 0 ∧
      ∀ {U : Set ℝ} {μ om lam3 : ℝ → ℝ} {μ' : ℝ},
        U ∈ 𝓝 (0 : ℝ) →
        (∀ ε ∈ U,
          (jacobianMatrix (δ ε)).charpoly =
            (Polynomial.X - Polynomial.C (lam3 ε)) *
              ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2))) →
        HasDerivAt μ μ' 0 →
        μ' = 0 := by
  intro δ
  refine ⟨erratum_lem1_positive_a0_not_root.1, ?_, ?_⟩
  · rw [LinearizationEntries.continuousAt_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact continuousAt_const
  · intro U μ om lam3 μ' hU hfac hμ'
    have hev_zero : ∀ᶠ ε in 𝓝 (0 : ℝ), μ ε = 0 := by
      filter_upwards [hU] with ε hε
      have hch := hfac ε hε
      rw [charpoly_jacobianMatrix_eq] at hch
      have ha : charpolyCoeffA (δ ε) = 1 := by norm_num [δ, erratumHopfLin]
      have hb : charpolyCoeffB (δ ε) = 1 := by norm_num [δ, erratumHopfLin]
      have hc : charpolyCoeffC (δ ε) = 1 := by norm_num [δ, erratumHopfLin]
      rw [ha, hb, hc] at hch
      have hch' : Polynomial.X ^ 3 + Polynomial.C (1 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 : ℝ) * Polynomial.X + Polynomial.C (1 : ℝ) =
          Polynomial.X ^ 3 + Polynomial.C (-2 * μ ε - lam3 ε) * Polynomial.X ^ 2 +
          Polynomial.C (μ ε ^ 2 + om ε ^ 2 + 2 * μ ε * lam3 ε) * Polynomial.X +
          Polynomial.C (-lam3 ε * (μ ε ^ 2 + om ε ^ 2)) := by
        rw [hch]
        simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat]
        ring
      have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hch'
      have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hch'
      have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hch'
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
      norm_num at hc2 hc1 hc0
      have hlam : lam3 ε = -1 - 2 * μ ε := by linarith
      have hom : μ ε ^ 2 + om ε ^ 2 = 1 + 2 * μ ε + 4 * μ ε ^ 2 := by nlinarith
      have hcub : 4 * μ ε * (1 + 2 * μ ε + 2 * μ ε ^ 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hcub with h4μ | hquad
      · linarith
      · exfalso
        nlinarith [sq_nonneg (1 + 2 * μ ε)]
    have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 (0 : ℝ)
    exact hμ'.unique (hconst.congr_of_eventuallyEq hev_zero)

/-- Base zero-Hopf linearization `δ^0 ∈ zeroHopfLocus` (`a = 0, b = 1, c = 0`) and linear
perturbation `ε ↦ erratumZeroHopfPerturb ε` with `a(δ(ε)) = ε`. -/
@[expose] def erratumZeroHopfLin : LinearizationEntries where
  b1 := 0
  b5 := -1
  b6 := 0
  c1 := 0
  c2 := 1
  c10 := 0
  d1 := 0
  d2 := 0
  d6 := 0

/-- Perturbation curve `ε ↦ δ(ε)` around `erratumZeroHopfLin` with `charpolyCoeffA (δ ε) = ε`. -/
@[expose] def erratumZeroHopfPerturb (ε : ℝ) : LinearizationEntries where
  b1 := -ε
  b5 := -1
  b6 := 0
  c1 := 0
  c2 := 1
  c10 := 0
  d1 := 0
  d2 := 0
  d6 := 0

/-- **Erratum 3 Counterexample, Part A (`README.md#formalization-notes`, Item 3)**:
Along `erratumZeroHopfPerturb ε` (`erratumZeroHopfPerturb 0 = erratumZeroHopfLin ∈ zeroHopfLocus`),
whenever `ε ≠ 0`, the characteristic polynomial does NOT equal
`(X + C (2 * μ)) * (X^2 - C (2 * μ) * X + C (μ^2 + ω^2))` for ANY `μ, ω : ℝ`, because the
`X^2`-coefficient of `(jacobianMatrix (erratumZeroHopfPerturb ε)).charpoly` is `ε ≠ 0` while that
of the source factorization is `0`. -/
theorem erratum_th2_factorization_fails_when_a_nonzero :
    erratumZeroHopfPerturb 0 = erratumZeroHopfLin ∧
      erratumZeroHopfLin ∈ zeroHopfLocus ∧
      ∀ {ε : ℝ}, ε ≠ 0 → ∀ (μ ω : ℝ),
        (jacobianMatrix (erratumZeroHopfPerturb ε)).charpoly ≠
          (Polynomial.X + Polynomial.C (2 * μ)) *
            (Polynomial.X ^ 2 - Polynomial.C (2 * μ) * Polynomial.X +
              Polynomial.C (μ ^ 2 + ω ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · ext <;> norm_num [erratumZeroHopfPerturb, erratumZeroHopfLin]
  · rw [mem_zeroHopfLocus_iff]
    norm_num [erratumZeroHopfLin]
  · intro ε hε μ ω hfac
    rw [charpoly_jacobianMatrix_eq] at hfac
    have ha : charpolyCoeffA (erratumZeroHopfPerturb ε) = ε := by
      simp [erratumZeroHopfPerturb]
    rw [ha] at hfac
    have hfac' : Polynomial.X ^ 3 + Polynomial.C ε * Polynomial.X ^ 2 +
        Polynomial.C (charpolyCoeffB (erratumZeroHopfPerturb ε)) * Polynomial.X +
        Polynomial.C (charpolyCoeffC (erratumZeroHopfPerturb ε)) =
        Polynomial.X ^ 3 + Polynomial.C (0 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (ω ^ 2 - 3 * μ ^ 2) * Polynomial.X +
        Polynomial.C (2 * μ * (μ ^ 2 + ω ^ 2)) := by
      rw [hfac]
      simp only [map_add, map_sub, map_mul, map_pow, map_zero, map_ofNat]
      ring
    have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hfac'
    simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C] at hc2
    norm_num at hc2
    exact hε hc2

/-- **Erratum 3 Counterexample, Part B (`README.md#formalization-notes`, Item 3)**:
For the constant perturbation `δ(ε) ≡ erratumZeroHopfLin`, `δ(0) ∈ zeroHopfLocus` and `δ` is
continuous at `0`, yet every differentiable root branch `μ` factoring
`(jacobianMatrix (δ ε)).charpoly = (X - C (lam3 ε)) * ((X - C (μ ε))^2 + C (om ε ^ 2))` near
`0` has `μ'(0) = 0` (disproving the unconditional `μ'(0) ≠ 0` claim in Theorem `th2`). -/
theorem erratum_th2_constant_perturbation_zero_deriv :
    let δ : ℝ → LinearizationEntries := fun _ ↦ erratumZeroHopfLin
    δ 0 ∈ zeroHopfLocus ∧
      LinearizationEntries.ContinuousAt δ 0 ∧
      ∀ {U : Set ℝ} {μ om lam3 : ℝ → ℝ} {μ' : ℝ},
        U ∈ 𝓝 (0 : ℝ) →
        (∀ ε ∈ U,
          (jacobianMatrix (δ ε)).charpoly =
            (Polynomial.X - Polynomial.C (lam3 ε)) *
              ((Polynomial.X - Polynomial.C (μ ε)) ^ 2 + Polynomial.C (om ε ^ 2))) →
        HasDerivAt μ μ' 0 →
        μ' = 0 := by
  intro δ
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_zeroHopfLocus_iff]
    norm_num [δ, erratumZeroHopfLin]
  · rw [LinearizationEntries.continuousAt_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact continuousAt_const
  · intro U μ om lam3 μ' hU hfac hμ'
    have hev_zero : ∀ᶠ ε in 𝓝 (0 : ℝ), μ ε = 0 := by
      filter_upwards [hU] with ε hε
      have hch := hfac ε hε
      rw [charpoly_jacobianMatrix_eq] at hch
      have ha : charpolyCoeffA (δ ε) = 0 := by norm_num [δ, erratumZeroHopfLin]
      have hb : charpolyCoeffB (δ ε) = 1 := by norm_num [δ, erratumZeroHopfLin]
      have hc : charpolyCoeffC (δ ε) = 0 := by norm_num [δ, erratumZeroHopfLin]
      rw [ha, hb, hc] at hch
      have hch' : Polynomial.X ^ 3 + Polynomial.C (0 : ℝ) * Polynomial.X ^ 2 +
          Polynomial.C (1 : ℝ) * Polynomial.X + Polynomial.C (0 : ℝ) =
          Polynomial.X ^ 3 + Polynomial.C (-2 * μ ε - lam3 ε) * Polynomial.X ^ 2 +
          Polynomial.C (μ ε ^ 2 + om ε ^ 2 + 2 * μ ε * lam3 ε) * Polynomial.X +
          Polynomial.C (-lam3 ε * (μ ε ^ 2 + om ε ^ 2)) := by
        rw [hch]
        simp only [map_sub, map_neg, map_mul, map_add, map_pow, map_ofNat]
        ring
      have hc2 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 2) hch'
      have hc1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 1) hch'
      have hc0 := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) hch'
      simp only [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C] at hc2 hc1 hc0
      norm_num at hc2 hc1 hc0
      have hlam : lam3 ε = -2 * μ ε := by linarith
      have hom : μ ε ^ 2 + om ε ^ 2 = 1 + 4 * μ ε ^ 2 := by
        rw [hlam] at hc1
        linarith
      rcases hc0 with hlam0 | hom0
      · linarith
      · exfalso
        nlinarith [sq_nonneg (μ ε)]
    have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 (0 : ℝ)
    exact hμ'.unique (hconst.congr_of_eventuallyEq hev_zero)

end Papers.arxiv_2212_07630
