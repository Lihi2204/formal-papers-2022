module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, Pinaki Roy, "Zero energy
   states of Dirac equation in $(2+1)$-dimensional curved spacetime", arXiv:2206.14005 (v1),
   https://arxiv.org/abs/2206.14005, DOI: https://doi.org/10.1142/S0217732322502340. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14005.Defs
import TauCeti.Topology.Algebra.Module.BilinearForm
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Curved-Spacetime Dirac Algebra, Connections, and Separation Reductions

This module proves the Section 2 algebraic, geometric, and differential-operator identities
for the $(2+1)$-dimensional curved-spacetime Dirac equation on
`ds² = Ω(x)² (dt² - dx²) - dy²`, together with the Section 3 separation-of-variables
reduction to a one-dimensional Dirac system. All results are proved under standard Lean axioms.

## Main declarations

* Pauli and flat gamma algebra: `sigma1_sq`, `sigma2_sq`, `sigma3_sq`, `sigma1_mul_sigma2`,
  `gammaBar_anticomm`, `gammaBar_zero_sq`, `gammaBar_zero_mul_one`, `gammaBar_zero_mul_two`.
* Vielbeins, curved Clifford relations, and literature discrepancy counterexamples:
  `vielbein_mul_minkowski`, `invVielbein_mul_vielbein`, `invVielbein_mul_metric_eq_minkowski`,
  `vielbeinLowerUpper_eq_invVielbein`, `invVielbein_mul_vielbeinLowerUpper_metric_eq_minkowski`,
  `mixed_vielbein_eq_minkowski_false`, `mixed_vielbein_eta_lowered_false`,
  `curvedGamma_anticomm`, `curvedGamma_anticomm_literal_false`,
  `curvedGamma_anticomm_diag_literal_false`.
* Levi-Civita Christoffel symbols and spin connections: `spacetimeMetricBilin_symm`,
  `spacetimeMetricBilin_nondegenerate`, `hasFDerivAt_spacetimeMetricBilin`,
  `christoffelCoeff_eq`, `spinConnection_eq`, `spinConnectionLower_eq`, `spinorConnection_zero`,
  `spinorConnection_one`, `spinorConnection_two`.
* Dirac operator reductions: `diracOpEM_pureScalar_eq_diracOp`, `reducedDiracOp_eq_mul_diracOp`,
  `diracOp_eq_zero_iff_reducedDiracOp`, `reducedDiracOp_separationAnsatz`,
  `diracOp_separationAnsatz_eq_zero_iff`.

## Source correspondence

* `HR_DCST_6.28__arXiv.tex` (`arXiv:2206.14005v1`):
  - Section 2: Eqs. (1)–(12).
  - Section 3: Eqs. (13)–(15).
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2206_14005

/-! ### 1. Pauli and Flat-Space Dirac Clifford Algebra -/

private theorem piSingle_dot_self (i : Fin 3) :
    (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single i 1 = 1 := by
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_three]

private theorem piSingle_dot_ne {i j : Fin 3} (hij : i ≠ j) :
    (Pi.single i (1 : ℝ) : Fin 3 → ℝ) ⬝ᵥ Pi.single j 1 = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [dotProduct, Fin.sum_univ_three]

private theorem cross_0_1 :
    (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 1 1 = Pi.single 2 1 := by
  ext i; fin_cases i <;> simp [cross_apply]

private theorem cross_1_2 :
    (Pi.single 1 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 2 1 = Pi.single 0 1 := by
  ext i; fin_cases i <;> simp [cross_apply]

private theorem cross_2_0 :
    (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) ⨯₃ Pi.single 0 1 = Pi.single 1 1 := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Square of the first Pauli matrix `σ₁² = I`. -/
theorem sigma1_sq : sigma1 * sigma1 = 1 := by
  rw [sigma1_def, TauCeti.pauli_mul_self, piSingle_dot_self]
  simp

/-- Square of the second Pauli matrix `σ₂² = I`. -/
theorem sigma2_sq : sigma2 * sigma2 = 1 := by
  rw [sigma2_def, TauCeti.pauli_mul_self, piSingle_dot_self]
  simp

/-- Square of the third Pauli matrix `σ₃² = I`. -/
theorem sigma3_sq : sigma3 * sigma3 = 1 := by
  rw [sigma3_def, TauCeti.pauli_mul_self, piSingle_dot_self]
  simp

/-- Pauli product `σ₁ σ₂ = i σ₃`. -/
theorem sigma1_mul_sigma2 : sigma1 * sigma2 = Complex.I • sigma3 := by
  rw [sigma1_def, sigma2_def, sigma3_def, TauCeti.pauli_mul_pauli,
    piSingle_dot_ne (by decide), cross_0_1]
  simp

/-- Pauli product `σ₂ σ₁ = -i σ₃`. -/
theorem sigma2_mul_sigma1 : sigma2 * sigma1 = -Complex.I • sigma3 := by
  rw [sigma2_def, sigma1_def, sigma3_def, TauCeti.pauli_mul_pauli,
    piSingle_dot_ne (by decide), ← cross_anticomm, cross_0_1, map_neg, smul_neg]
  simp

/-- Pauli product `σ₂ σ₃ = i σ₁`. -/
theorem sigma2_mul_sigma3 : sigma2 * sigma3 = Complex.I • sigma1 := by
  rw [sigma2_def, sigma3_def, sigma1_def, TauCeti.pauli_mul_pauli,
    piSingle_dot_ne (by decide), cross_1_2]
  simp

/-- Pauli product `σ₃ σ₂ = -i σ₁`. -/
theorem sigma3_mul_sigma2 : sigma3 * sigma2 = -Complex.I • sigma1 := by
  rw [sigma3_def, sigma2_def, sigma1_def, TauCeti.pauli_mul_pauli,
    piSingle_dot_ne (by decide), ← cross_anticomm, cross_1_2, map_neg, smul_neg]
  simp

/-- Pauli product `σ₃ σ₁ = i σ₂`. -/
theorem sigma3_mul_sigma1 : sigma3 * sigma1 = Complex.I • sigma2 := by
  rw [sigma3_def, sigma1_def, sigma2_def, TauCeti.pauli_mul_pauli,
    piSingle_dot_ne (by decide), cross_2_0]
  simp

/-- Pauli product `σ₁ σ₃ = -i σ₂`. -/
theorem sigma1_mul_sigma3 : sigma1 * sigma3 = -Complex.I • sigma2 := by
  rw [sigma1_def, sigma3_def, sigma2_def, TauCeti.pauli_mul_pauli,
    piSingle_dot_ne (by decide), ← cross_anticomm, cross_2_0, map_neg, smul_neg]
  simp

/-- Flat-space Dirac Clifford anticommutation relation `{γ̄ᵃ, γ̄ᵇ} = 2 ηᵃᵇ I`. -/
theorem gammaBar_anticomm (a b : Fin 3) :
    gammaBar a * gammaBar b + gammaBar b * gammaBar a =
      (2 * minkowskiMetric a b : ℂ) • 1 := by
  fin_cases a <;> fin_cases b <;> simp [minkowskiMetric_apply]
  · simp [sigma3_sq, two_smul]
  · simp [sigma3_mul_sigma2, sigma2_mul_sigma3]
  · simp [sigma3_mul_sigma1, sigma1_mul_sigma3]
  · simp [sigma2_mul_sigma3, sigma3_mul_sigma2]
  · simp [sigma2_sq, smul_smul, two_smul]
  · simp [sigma2_mul_sigma1, sigma1_mul_sigma2, smul_smul]
  · simp [sigma1_mul_sigma3, sigma3_mul_sigma1]
  · simp [sigma1_mul_sigma2, sigma2_mul_sigma1, smul_smul]
  · simp [sigma1_sq, smul_smul, two_smul]

/-- Square of the flat temporal Dirac matrix `γ̄⁰ γ̄⁰ = I`. -/
theorem gammaBar_zero_sq : gammaBar 0 * gammaBar 0 = 1 := by
  simp [gammaBar_zero, sigma3_sq]

/-- Flat Dirac matrix product `γ̄⁰ γ̄¹ = σ₁`. -/
theorem gammaBar_zero_mul_one : gammaBar 0 * gammaBar 1 = sigma1 := by
  simp [gammaBar_zero, gammaBar_one, sigma3_mul_sigma2, smul_smul]

/-- Flat Dirac matrix product `γ̄⁰ γ̄² = -σ₂`. -/
theorem gammaBar_zero_mul_two : gammaBar 0 * gammaBar 2 = -sigma2 := by
  simp [gammaBar_zero, gammaBar_two, sigma3_mul_sigma1, smul_smul]

/-- Flat Dirac matrix product `γ̄¹ γ̄⁰ = -σ₁`. -/
theorem gammaBar_one_mul_zero : gammaBar 1 * gammaBar 0 = -sigma1 := by
  simp [gammaBar_one, gammaBar_zero, sigma2_mul_sigma3, smul_smul]

/-- Commutator identity `[γ̄⁰, γ̄¹] = 2 γ̄⁰ γ̄¹`. -/
theorem gammaBar_zero_mul_gammaBar_one_comm :
    gammaBar 0 * gammaBar 1 - gammaBar 1 * gammaBar 0 = (2 : ℂ) • (gammaBar 0 * gammaBar 1) := by
  rw [gammaBar_zero_mul_one, gammaBar_one_mul_zero, sub_neg_eq_add, ← two_smul ℂ]

/-! ### 2. Vielbeins, Metric Identities, Curved Gamma Matrices, and Discrepancies -/

/-- The vielbein reconstructs the curved spacetime metric via `eᵃ_μ eᵇ_ν η_{ab} = g_{μν}`. -/
theorem vielbein_mul_minkowski (Ω : ℝ → ℝ) (x : ℝ) (μ ν : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3,
      vielbein Ω x a μ * vielbein Ω x b ν * minkowskiMetric a b =
        spacetimeMetricMatrix Ω x μ ν := by
  fin_cases μ <;> fin_cases ν <;>
    simp [Fin.sum_univ_three, vielbein_apply, minkowskiMetric_apply,
      spacetimeMetricMatrix_apply] <;> ring

/-- Inverse vielbein orthogonality `E_a^μ e^b_μ = δ_a^b` where `Ω(x) ≠ 0`. -/
theorem invVielbein_mul_vielbein {Ω : ℝ → ℝ} {x : ℝ} (hΩ : Ω x ≠ 0) (a b : Fin 3) :
    ∑ μ : Fin 3, invVielbein Ω x a μ * vielbein Ω x b μ =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, invVielbein_apply, vielbein_apply, hΩ]

/-- Repaired inverse-vielbein metric identity `E_a^μ E_b^ν g_{μν} = η_{ab}` where `Ω(x) ≠ 0`. -/
theorem invVielbein_mul_metric_eq_minkowski {Ω : ℝ → ℝ} {x : ℝ} (hΩ : Ω x ≠ 0)
    (a b : Fin 3) :
    ∑ μ : Fin 3, ∑ ν : Fin 3,
      invVielbein Ω x a μ * invVielbein Ω x b ν * spacetimeMetricMatrix Ω x μ ν =
        minkowskiMetric a b := by
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, invVielbein_apply, spacetimeMetricMatrix_apply,
      minkowskiMetric_apply] <;> field_simp [hΩ]

/-- The index-lowered/raised vielbein `e_b^ν = η_{bc} g^{νρ} e^c_ρ` coincides with the inverse
vielbein `E_b^ν` where `Ω(x) ≠ 0`. -/
theorem vielbeinLowerUpper_eq_invVielbein {Ω : ℝ → ℝ} {x : ℝ} (hΩ : Ω x ≠ 0) (b ν : Fin 3) :
    vielbeinLowerUpper Ω x b ν = invVielbein Ω x b ν := by
  rw [vielbeinLowerUpper_def]
  fin_cases b <;> fin_cases ν <;>
    simp [Fin.sum_univ_three, minkowskiMetric_apply, invSpacetimeMetricMatrix_apply,
      vielbein_apply, invVielbein_apply] <;> field_simp [hΩ]

/-- Literal Eq. (3) contraction `E_a^μ e_b^ν g_{μν} = η_{ab}` using the index-lowered/raised
vielbein `e_b^ν = vielbeinLowerUpper Ω x b ν` where `Ω(x) ≠ 0`. -/
theorem invVielbein_mul_vielbeinLowerUpper_metric_eq_minkowski {Ω : ℝ → ℝ} {x : ℝ}
    (hΩ : Ω x ≠ 0) (a b : Fin 3) :
    ∑ μ : Fin 3, ∑ ν : Fin 3,
      invVielbein Ω x a μ * vielbeinLowerUpper Ω x b ν * spacetimeMetricMatrix Ω x μ ν =
        minkowskiMetric a b := by
  simp_rw [vielbeinLowerUpper_eq_invVielbein hΩ]
  exact invVielbein_mul_metric_eq_minkowski hΩ a b

/-- Counterexample showing that Eq. (3) (`E_a^μ e_b^ν g_{μν} = η_{ab}`, which holds literally
when `e_b^ν` denotes the index-lowered/raised vielbein `vielbeinLowerUpper` as in
`invVielbein_mul_vielbeinLowerUpper_metric_eq_minkowski`) fails if `e_b^ν` is paired with the
unlowered/unraised `vielbein` `e^b_ν` whenever `Ω(x)² ≠ 1`. -/
theorem mixed_vielbein_eq_minkowski_false {Ω : ℝ → ℝ} {x : ℝ} (hΩ : Ω x ^ 2 ≠ 1) :
    ∑ μ : Fin 3, ∑ ν : Fin 3,
      invVielbein Ω x 0 μ * vielbein Ω x 0 ν * spacetimeMetricMatrix Ω x μ ν ≠
        minkowskiMetric 0 0 := by
  simp only [Fin.sum_univ_three, invVielbein_apply, vielbein_apply, spacetimeMetricMatrix_apply,
    minkowskiMetric_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_mul, add_zero, Matrix.cons_val_zero]
  by_cases h0 : Ω x = 0
  · simp [h0]
  · have hmul : (Ω x)⁻¹ * Ω x * Ω x ^ 2 = Ω x ^ 2 := by field_simp [h0]
    rw [hmul]
    exact hΩ

/-- Counterexample showing that Eq. (3) also fails if `e_b^ν` is paired with the `η`-lowered
inverse vielbein `∑_c η_{bc} E_c^ν`, yielding `+1 ≠ -1 = η_{11}` at `(1, 1)` whenever
`Ω(x) ≠ 0`. -/
theorem mixed_vielbein_eta_lowered_false {Ω : ℝ → ℝ} {x : ℝ} (hΩ : Ω x ≠ 0) :
    ∑ μ : Fin 3, ∑ ν : Fin 3,
      invVielbein Ω x 1 μ *
        (∑ c : Fin 3, minkowskiMetric 1 c * invVielbein Ω x c ν) *
        spacetimeMetricMatrix Ω x μ ν ≠ minkowskiMetric 1 1 := by
  simp only [Fin.sum_univ_three, invVielbein_apply, minkowskiMetric_apply,
    spacetimeMetricMatrix_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    mul_zero, zero_mul, add_zero, zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hval : (Ω x)⁻¹ * (-1 * (Ω x)⁻¹) * -(Ω x ^ 2) = 1 := by field_simp [hΩ]
  rw [hval]
  norm_num

/-- Curved temporal gamma matrix `γ⁰(x) = Ω(x)⁻¹ γ̄⁰`. -/
theorem curvedGamma_zero (Ω : ℝ → ℝ) (x : ℝ) :
    curvedGamma Ω x 0 = ((Ω x)⁻¹ : ℂ) • gammaBar 0 := by
  rw [curvedGamma_def, Fin.sum_univ_three]
  simp only [invVielbein_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Complex.ofReal_zero, zero_smul, add_zero, Matrix.cons_val_zero, Complex.ofReal_inv]

/-- Curved radial gamma matrix `γ¹(x) = Ω(x)⁻¹ γ̄¹`. -/
theorem curvedGamma_one (Ω : ℝ → ℝ) (x : ℝ) :
    curvedGamma Ω x 1 = ((Ω x)⁻¹ : ℂ) • gammaBar 1 := by
  rw [curvedGamma_def, Fin.sum_univ_three]
  simp only [invVielbein_apply, Matrix.diagonal_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    Complex.ofReal_zero, zero_smul, add_zero, zero_add, Matrix.cons_val_one,
    Matrix.cons_val_zero, Complex.ofReal_inv]

/-- Curved transverse gamma matrix `γ²(x) = γ̄²`. -/
theorem curvedGamma_two (Ω : ℝ → ℝ) (x : ℝ) :
    curvedGamma Ω x 2 = gammaBar 2 := by
  simp [curvedGamma_def, Fin.sum_univ_three, invVielbein_apply]

private theorem curvedGamma_eq_smul_gammaBar (Ω : ℝ → ℝ) (x : ℝ) (μ : Fin 3) :
    curvedGamma Ω x μ = ((invVielbein Ω x μ μ : ℝ) : ℂ) • gammaBar μ := by
  fin_cases μ
  · simp [curvedGamma_zero, invVielbein_apply, Complex.ofReal_inv]
  · simp [curvedGamma_one, invVielbein_apply, Complex.ofReal_inv]
  · simp [curvedGamma_two, invVielbein_apply]

/-- Repaired curved Clifford anticommutation relation `{γ^μ, γ^ν} = 2 g^{μν} I`. -/
theorem curvedGamma_anticomm {Ω : ℝ → ℝ} {x : ℝ} (hΩ : Ω x ≠ 0) (μ ν : Fin 3) :
    curvedGamma Ω x μ * curvedGamma Ω x ν + curvedGamma Ω x ν * curvedGamma Ω x μ =
      (2 * invSpacetimeMetricMatrix Ω x μ ν : ℂ) • 1 := by
  rw [curvedGamma_eq_smul_gammaBar, curvedGamma_eq_smul_gammaBar]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm ((invVielbein Ω x ν ν : ℝ) : ℂ), ← smul_add, gammaBar_anticomm, smul_smul]
  congr 1
  fin_cases μ <;> fin_cases ν <;>
    simp [invVielbein_apply, minkowskiMetric_apply, invSpacetimeMetricMatrix_apply] <;>
    field_simp [hΩ]

/-- Counterexample showing `{γ², γ²} ≠ g²² I` (missing factor of `2` in the literal source). -/
theorem curvedGamma_anticomm_literal_false (Ω : ℝ → ℝ) (x : ℝ) :
    curvedGamma Ω x 2 * curvedGamma Ω x 2 + curvedGamma Ω x 2 * curvedGamma Ω x 2 ≠
      (invSpacetimeMetricMatrix Ω x 2 2 : ℂ) • 1 := by
  intro h
  have h22 : gammaBar 2 * gammaBar 2 + gammaBar 2 * gammaBar 2 = (-2 : ℂ) • 1 := by
    simpa [minkowskiMetric_apply] using gammaBar_anticomm 2 2
  rw [curvedGamma_two, h22] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp [invSpacetimeMetricMatrix_apply] at h00

/-- General diagonal counterexample `{γ^μ, γ^μ} ≠ g^{μμ} I` whenever `Ω(x) ≠ 0`. -/
theorem curvedGamma_anticomm_diag_literal_false {Ω : ℝ → ℝ} {x : ℝ} (hΩ : Ω x ≠ 0)
    (μ : Fin 3) :
    curvedGamma Ω x μ * curvedGamma Ω x μ + curvedGamma Ω x μ * curvedGamma Ω x μ ≠
      (invSpacetimeMetricMatrix Ω x μ μ : ℂ) • 1 := by
  intro h
  rw [curvedGamma_anticomm hΩ μ μ] at h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
  have hnz : (invSpacetimeMetricMatrix Ω x μ μ : ℂ) ≠ 0 := by
    fin_cases μ <;> simp [invSpacetimeMetricMatrix_apply, hΩ]
  exact hnz (by linear_combination h00)

/-! ### 3. Levi-Civita Christoffel Symbols and Spin Connection -/

private def coordProj (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i

/-- Symmetry of the curved spacetime metric bilinear form. -/
theorem spacetimeMetricBilin_symm (Ω : ℝ → ℝ) (p : Fin 3 → ℝ) :
    (spacetimeMetricBilin Ω p).toBilinForm.IsSymm := by
  rw [ContinuousLinearMap.isSymm_toBilinForm_iff]
  intro v w
  simp only [spacetimeMetricBilin_apply]
  ring

/-- Nondegeneracy of the curved spacetime metric bilinear form when `Ω(p 1) ≠ 0`. -/
theorem spacetimeMetricBilin_nondegenerate {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} (hΩ : Ω (p 1) ≠ 0) :
    (spacetimeMetricBilin Ω p).toBilinForm.Nondegenerate := by
  rw [ContinuousLinearMap.nondegenerate_toBilinForm_iff_injective]
  intro v w hvw
  ext i
  have hi (j : Fin 3) := congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hvw
  fin_cases i
  · have h0 : Ω (p 1) ^ 2 * v 0 = Ω (p 1) ^ 2 * w 0 := by
      simpa [spacetimeMetricBilin_apply, Pi.single_apply] using hi 0
    exact mul_left_cancel₀ (pow_ne_zero 2 hΩ) h0
  · have h1 : -(Ω (p 1) ^ 2 * v 1) = -(Ω (p 1) ^ 2 * w 1) := by
      simpa [spacetimeMetricBilin_apply, Pi.single_apply] using hi 1
    exact mul_left_cancel₀ (pow_ne_zero 2 hΩ) (neg_inj.mp h1)
  · have h2 : -v 2 = -w 2 := by
      simpa [spacetimeMetricBilin_apply, Pi.single_apply] using hi 2
    exact neg_inj.mp h2

/-- Fréchet derivative of the curved spacetime metric bilinear form field. -/
theorem hasFDerivAt_spacetimeMetricBilin {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) :
    HasFDerivAt (spacetimeMetricBilin Ω)
      (((2 * Ω (p 1) * Ω') •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).smulRight
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).smulRight
           (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) -
         (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).smulRight
           (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1))) p := by
  let B01 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (coordProj 0).smulRight (coordProj 0) - (coordProj 1).smulRight (coordProj 1)
  let B2 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
    (coordProj 2).smulRight (coordProj 2)
  have hfun : spacetimeMetricBilin Ω = fun q ↦ (Ω (q 1) ^ 2) • B01 - B2 := by
    ext q v w
    simp only [spacetimeMetricBilin_apply, B01, B2, coordProj, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsq : HasDerivAt (fun x ↦ Ω x ^ 2) (2 * Ω (p 1) * Ω') (p 1) := by
    simpa [pow_one] using hΩ.fun_pow 2
  have hsq' : HasFDerivAt (fun q : Fin 3 → ℝ ↦ Ω (q 1) ^ 2)
      ((2 * Ω (p 1) * Ω') • coordProj 1) p :=
    hsq.comp_hasFDerivAt (h₂ := fun x ↦ Ω x ^ 2) p (coordProj 1).hasFDerivAt
  have hsmul : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (Ω (q 1) ^ 2) • B01)
      (((2 * Ω (p 1) * Ω') • coordProj 1).smulRight B01) p := by
    have hcomp := ((ContinuousLinearMap.id ℝ ℝ).smulRight B01).hasFDerivAt.comp p hsq'
    refine hcomp.congr_fderiv ?_
    ext q v w
    simp [ContinuousLinearMap.smulRight_apply, mul_assoc]
  rw [hfun]
  exact hsmul.sub_const B2

/-- Directional derivative evaluation of `spacetimeMetricBilin Ω`. -/
theorem fderiv_spacetimeMetricBilin_apply {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (u v w : Fin 3 → ℝ) :
    fderiv ℝ (spacetimeMetricBilin Ω) p u v w =
      2 * Ω (p 1) * Ω' * u 1 * (v 0 * w 0 - v 1 * w 1) := by
  rw [(hasFDerivAt_spacetimeMetricBilin hΩ).fderiv]
  simp [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]

private def christoffelCandidate (c : ℝ) :
    (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  c • ((coordProj 0).smulRight
      ((coordProj 1).smulRight (Pi.single 0 1) + (coordProj 0).smulRight (Pi.single 1 1)) +
    (coordProj 1).smulRight
      ((coordProj 0).smulRight (Pi.single 0 1) + (coordProj 1).smulRight (Pi.single 1 1)))

private theorem christoffelCandidate_apply (c : ℝ) (u v : Fin 3 → ℝ) :
    christoffelCandidate c u v =
      (c * (u 0 * v 1 + u 1 * v 0)) • (Pi.single 0 1 : Fin 3 → ℝ) +
        (c * (u 0 * v 0 + u 1 * v 1)) • (Pi.single 1 1 : Fin 3 → ℝ) := by
  ext i
  fin_cases i <;>
    simp [christoffelCandidate, coordProj, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply] <;> ring

private theorem christoffelSecondKind_spacetimeMetricBilin {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    christoffelCandidate (Ω' / Ω (p 1)) =
      TauCeti.Manifold.christoffelSecondKind (spacetimeMetricBilin Ω) p := by
  refine TauCeti.Manifold.eq_christoffelSecondKind_of_fderiv_apply_eq
    (spacetimeMetricBilin_symm Ω p) (spacetimeMetricBilin_nondegenerate hΩ0) ?_ ?_
  · intro u v
    rw [christoffelCandidate_apply, christoffelCandidate_apply]
    ring_nf
  · intro u v w
    rw [fderiv_spacetimeMetricBilin_apply hΩ, christoffelCandidate_apply,
      christoffelCandidate_apply]
    simp [spacetimeMetricBilin_apply]
    field_simp [hΩ0]
    ring

/-- Explicit formula for all Levi-Civita Christoffel symbols `Γ^ν_{σμ}`. -/
theorem christoffelCoeff_eq {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) (ν σ μ : Fin 3) :
    christoffelCoeff Ω p ν σ μ =
      if (ν = 0 ∧ ((σ = 0 ∧ μ = 1) ∨ (σ = 1 ∧ μ = 0))) ∨
         (ν = 1 ∧ ((σ = 0 ∧ μ = 0) ∨ (σ = 1 ∧ μ = 1))) then
        Ω' / Ω (p 1)
      else 0 := by
  rw [christoffelCoeff_def, ← christoffelSecondKind_spacetimeMetricBilin hΩ hΩ0,
    Pi.basisFun_repr, christoffelCandidate_apply]
  fin_cases ν <;> fin_cases σ <;> fin_cases μ <;>
    simp [Fin.isValue]

/-- Christoffel component `Γ⁰_{01} = Ω' / Ω`. -/
theorem christoffelCoeff_0_0_1 {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    christoffelCoeff Ω p 0 0 1 = Ω' / Ω (p 1) := by
  simp [christoffelCoeff_eq hΩ hΩ0]

/-- Christoffel component `Γ⁰_{10} = Ω' / Ω`. -/
theorem christoffelCoeff_0_1_0 {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    christoffelCoeff Ω p 0 1 0 = Ω' / Ω (p 1) := by
  simp [christoffelCoeff_eq hΩ hΩ0]

/-- Christoffel component `Γ¹_{00} = Ω' / Ω`. -/
theorem christoffelCoeff_1_0_0 {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    christoffelCoeff Ω p 1 0 0 = Ω' / Ω (p 1) := by
  simp [christoffelCoeff_eq hΩ hΩ0]

/-- Christoffel component `Γ¹_{11} = Ω' / Ω`. -/
theorem christoffelCoeff_1_1_1 {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    christoffelCoeff Ω p 1 1 1 = Ω' / Ω (p 1) := by
  simp [christoffelCoeff_eq hΩ hΩ0]

/-- All remaining Christoffel components vanish. -/
theorem christoffelCoeff_other_eq_zero {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) {ν σ μ : Fin 3}
    (hother : ¬((ν = 0 ∧ ((σ = 0 ∧ μ = 1) ∨ (σ = 1 ∧ μ = 0))) ∨
      (ν = 1 ∧ ((σ = 0 ∧ μ = 0) ∨ (σ = 1 ∧ μ = 1))))) :
    christoffelCoeff Ω p ν σ μ = 0 := by
  rw [christoffelCoeff_eq hΩ hΩ0, ite_eq_right_iff.mpr fun h ↦ (hother h).elim]

private theorem fderiv_inv_comp_coordProj1 {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) (μ : Fin 3) :
    fderiv ℝ (fun q : Fin 3 → ℝ ↦ (Ω (q 1))⁻¹) p (Pi.single μ 1) =
      if μ = 1 then -Ω' / Ω (p 1) ^ 2 else 0 := by
  have hinv : HasDerivAt (fun x ↦ (Ω x)⁻¹) (-Ω' / Ω (p 1) ^ 2) (p 1) :=
    hΩ.inv hΩ0
  have hf : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (Ω (q 1))⁻¹)
      ((-Ω' / Ω (p 1) ^ 2) • coordProj 1) p :=
    hinv.comp_hasFDerivAt (h₂ := fun x ↦ (Ω x)⁻¹) p (coordProj 1).hasFDerivAt
  rw [hf.fderiv]
  fin_cases μ <;> simp [coordProj]

private theorem fderiv_invVielbein {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) (b ν μ : Fin 3) :
    fderiv ℝ (fun q : Fin 3 → ℝ ↦ invVielbein Ω (q 1) b ν) p (Pi.single μ 1) =
      if (b = 0 ∧ ν = 0 ∧ μ = 1) ∨ (b = 1 ∧ ν = 1 ∧ μ = 1) then
        -Ω' / Ω (p 1) ^ 2
      else 0 := by
  fin_cases b <;> fin_cases ν
  · simp [invVielbein_apply, fderiv_inv_comp_coordProj1 hΩ hΩ0]
  · simp [invVielbein_apply]
  · simp [invVielbein_apply]
  · simp [invVielbein_apply]
  · simp [invVielbein_apply, fderiv_inv_comp_coordProj1 hΩ hΩ0]
  · simp [invVielbein_apply]
  · simp [invVielbein_apply]
  · simp [invVielbein_apply]
  · simp [invVielbein_apply]

/-- Explicit formula for all spin connection components `ω^a_{bμ}`. -/
theorem spinConnection_eq {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) (a b μ : Fin 3) :
    spinConnection Ω p a b μ =
      if μ = 0 ∧ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) then Ω' / Ω (p 1) else 0 := by
  have hc1 : -Ω' / Ω (p 1) ^ 2 + Ω' / Ω (p 1) * (Ω (p 1))⁻¹ = 0 := by
    field_simp [hΩ0]; ring
  have hc2 : Ω (p 1) * (Ω' / Ω (p 1) * (Ω (p 1))⁻¹) = Ω' / Ω (p 1) := by
    field_simp [hΩ0]
  rw [spinConnection_def]
  simp_rw [fderiv_invVielbein hΩ hΩ0, christoffelCoeff_eq hΩ hΩ0]
  fin_cases a <;> fin_cases b <;> fin_cases μ <;>
    simp [Fin.sum_univ_three, vielbein_apply, invVielbein_apply, hc1, hc2]

/-- Explicit formula for all lowered-index spin connection components `ω_{abμ}`. -/
theorem spinConnectionLower_eq {Ω : ℝ → ℝ} {p : Fin 3 → ℝ} {Ω' : ℝ}
    (hΩ : HasDerivAt Ω Ω' (p 1)) (hΩ0 : Ω (p 1) ≠ 0) (a b μ : Fin 3) :
    spinConnectionLower Ω p a b μ =
      if μ = 0 ∧ a = 0 ∧ b = 1 then Ω' / Ω (p 1)
      else if μ = 0 ∧ a = 1 ∧ b = 0 then -(Ω' / Ω (p 1))
      else 0 := by
  rw [spinConnectionLower_def]
  fin_cases a <;> fin_cases b <;> fin_cases μ <;>
    simp [minkowskiMetric_apply, spinConnection_eq hΩ hΩ0]

/-- Temporal spinor affine connection in commutator form `Γ₀ = (Ω' / (4 Ω)) [γ̄⁰, γ̄¹]`. -/
theorem spinorConnection_zero_comm {Ω : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hΩ : DifferentiableAt ℝ Ω (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    spinorConnection Ω p 0 =
      ((deriv Ω (p 1) / (4 * Ω (p 1)) : ℝ) : ℂ) •
        (gammaBar 0 * gammaBar 1 - gammaBar 1 * gammaBar 0) := by
  rw [spinorConnection_def]
  have hs := spinConnectionLower_eq hΩ.hasDerivAt hΩ0
  simp only [Fin.sum_univ_three, hs, Fin.isValue, Fin.reduceEq, true_and, and_true,
    and_false, ↓reduceIte, sub_self, Complex.ofReal_zero, zero_smul, add_zero, zero_add]
  have h10 : gammaBar 1 * gammaBar 0 - gammaBar 0 * gammaBar 1 =
      -(gammaBar 0 * gammaBar 1 - gammaBar 1 * gammaBar 0) := by abel
  rw [h10, Complex.ofReal_neg, neg_smul, smul_neg, neg_neg, ← two_smul ℂ]
  simp only [smul_smul]
  congr 1
  push_cast
  field_simp [hΩ0]
  ring

/-- Simplified temporal spinor affine connection `Γ₀ = (Ω' / (2 Ω)) γ̄⁰ γ̄¹`. -/
theorem spinorConnection_zero {Ω : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hΩ : DifferentiableAt ℝ Ω (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    spinorConnection Ω p 0 =
      ((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) • (gammaBar 0 * gammaBar 1) := by
  rw [spinorConnection_zero_comm hΩ hΩ0, gammaBar_zero_mul_gammaBar_one_comm, smul_smul]
  push_cast
  congr 1
  field_simp [hΩ0]
  ring

/-- Radial spinor affine connection `Γ₁ = 0`. -/
theorem spinorConnection_one {Ω : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hΩ : DifferentiableAt ℝ Ω (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    spinorConnection Ω p 1 = 0 := by
  rw [spinorConnection_def]
  simp [spinConnectionLower_eq hΩ.hasDerivAt hΩ0]

/-- Transverse spinor affine connection `Γ₂ = 0`. -/
theorem spinorConnection_two {Ω : ℝ → ℝ} {p : Fin 3 → ℝ}
    (hΩ : DifferentiableAt ℝ Ω (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    spinorConnection Ω p 2 = 0 := by
  rw [spinorConnection_def]
  simp [spinConnectionLower_eq hΩ.hasDerivAt hΩ0]

/-! ### 4. Curved Dirac Equation Reductions -/

/-- For a pure scalar electromagnetic coupling `e A_μ(p) = (V(p 1), 0, 0)`, the general
electromagnetic Dirac operator `diracOpEM` reduces to `diracOp`. -/
theorem diracOpEM_pureScalar_eq_diracOp {Ω V : ℝ → ℝ} {e M : ℝ}
    {A : (Fin 3 → ℝ) → Fin 3 → ℝ} {Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {p : Fin 3 → ℝ}
    (hA0 : e * A p 0 = V (p 1)) (hA1 : e * A p 1 = 0) (hA2 : e * A p 2 = 0) :
    diracOpEM Ω e A M Ψ p = diracOp Ω V M Ψ p := by
  rw [diracOpEM_def, diracOp_def]
  simp_rw [Fin.sum_univ_three, hA0, hA1, hA2]
  simp

/-- Left multiplication by `Ω(x) γ̄⁰` transforms the covariant Dirac operator into `reducedDiracOp`.
-/
theorem reducedDiracOp_eq_mul_diracOp {Ω V : ℝ → ℝ} {M : ℝ}
    {Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {p : Fin 3 → ℝ}
    (hΩ : DifferentiableAt ℝ Ω (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    reducedDiracOp Ω V M Ψ p = (Ω (p 1) : ℂ) • (gammaBar 0).mulVec (diracOp Ω V M Ψ p) := by
  have hΩc : (Ω (p 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ0
  rw [diracOp_def, reducedDiracOp_def, Fin.sum_univ_three]
  simp only [covariantDeriv_def, spinorConnection_zero hΩ hΩ0, spinorConnection_one hΩ hΩ0,
    spinorConnection_two hΩ hΩ0, curvedGamma_zero, curvedGamma_one, curvedGamma_two,
    Matrix.zero_mulVec, add_zero, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add, smul_smul, Matrix.mulVec_mulVec,
    ← mul_assoc]
  have h00 : gammaBar 0 * gammaBar 0 = 1 := gammaBar_zero_sq
  have hinv : (Ω (p 1) : ℂ) * ((Ω (p 1))⁻¹ : ℂ) = 1 := mul_inv_cancel₀ hΩc
  have hmul : (Ω (p 1) : ℂ) * Complex.I * ((Ω (p 1))⁻¹ : ℂ) = Complex.I := by
    calc
      (Ω (p 1) : ℂ) * Complex.I * ((Ω (p 1))⁻¹ : ℂ) =
          Complex.I * ((Ω (p 1) : ℂ) * ((Ω (p 1))⁻¹ : ℂ)) := by ring
      _ = Complex.I := by rw [hinv, mul_one]
  have hpot : (Ω (p 1) : ℂ) * (V (p 1) : ℂ) * ((Ω (p 1))⁻¹ : ℂ) = (V (p 1) : ℂ) := by
    calc
      (Ω (p 1) : ℂ) * (V (p 1) : ℂ) * ((Ω (p 1))⁻¹ : ℂ) =
          (V (p 1) : ℂ) * ((Ω (p 1) : ℂ) * ((Ω (p 1))⁻¹ : ℂ)) := by ring
      _ = (V (p 1) : ℂ) := by rw [hinv, mul_one]
  have hconn : (Ω (p 1) : ℂ) * Complex.I *
      (((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) * ((Ω (p 1))⁻¹ : ℂ)) =
      Complex.I * ((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) := by
    calc
      (Ω (p 1) : ℂ) * Complex.I *
          (((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) * ((Ω (p 1))⁻¹ : ℂ)) =
          Complex.I * ((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) *
            ((Ω (p 1) : ℂ) * ((Ω (p 1))⁻¹ : ℂ)) := by ring
      _ = Complex.I * ((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) := by rw [hinv, mul_one]
  rw [h00]
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mul, smul_smul]
  rw [hmul, hpot, hconn]
  simp only [Complex.ofReal_mul, mul_comm (Ω (p 1) : ℂ) Complex.I]
  abel

/-- Equivalence between `diracOp Ψ = 0` and `reducedDiracOp Ψ = 0` where `Ω(p 1) ≠ 0`. -/
theorem diracOp_eq_zero_iff_reducedDiracOp {Ω V : ℝ → ℝ} {M : ℝ}
    {Ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {p : Fin 3 → ℝ}
    (hΩ : DifferentiableAt ℝ Ω (p 1)) (hΩ0 : Ω (p 1) ≠ 0) :
    diracOp Ω V M Ψ p = 0 ↔ reducedDiracOp Ω V M Ψ p = 0 := by
  rw [reducedDiracOp_eq_mul_diracOp hΩ hΩ0]
  have hΩc : (Ω (p 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ0
  constructor
  · intro h
    rw [h, Matrix.mulVec_zero, smul_zero]
  · intro h
    have h1 : (gammaBar 0).mulVec (diracOp Ω V M Ψ p) = 0 :=
      (smul_eq_zero.mp h).resolve_left hΩc
    have h2 := congrArg (gammaBar 0).mulVec h1
    rw [Matrix.mulVec_mulVec, gammaBar_zero_sq, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
    exact h2

private theorem hasDerivAt_inv_sqrt_comp {Ω : ℝ → ℝ} {x : ℝ}
    (hΩpos : 0 < Ω x) (hΩ : DifferentiableAt ℝ Ω x) :
    HasDerivAt (fun t ↦ (Real.sqrt (Ω t))⁻¹)
      (-(deriv Ω x / (2 * Ω x)) * (Real.sqrt (Ω x))⁻¹) x := by
  have hsqrt : HasDerivAt (fun t ↦ Real.sqrt (Ω t))
      (1 / (2 * Real.sqrt (Ω x)) * deriv Ω x) x :=
    (Real.hasDerivAt_sqrt hΩpos.ne').comp x hΩ.hasDerivAt
  have hsqne : Real.sqrt (Ω x) ≠ 0 := (Real.sqrt_pos.mpr hΩpos).ne'
  have hinv := hsqrt.inv hsqne
  convert hinv using 1
  field_simp [hΩpos.ne', hsqne]
  rw [Real.sq_sqrt hΩpos.le]

private theorem partialDeriv_separationAnsatz {Ω : ℝ → ℝ} {E ky : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} {p : Fin 3 → ℝ}
    (hΩpos : 0 < Ω (p 1)) (hΩ : DifferentiableAt ℝ Ω (p 1)) (hψ : DifferentiableAt ℝ ψ (p 1)) :
    (partialDeriv (separationAnsatz Ω E ky ψ) 0 p =
        (((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ) •
          (Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ)) •
            ((-Complex.I * (E : ℂ)) • ψ (p 1)))) ∧
      (partialDeriv (separationAnsatz Ω E ky ψ) 1 p =
        (((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ) •
          (Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ)) •
            ((-(deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ) • ψ (p 1) + deriv ψ (p 1)))) ∧
      (partialDeriv (separationAnsatz Ω E ky ψ) 2 p =
        (((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ) •
          (Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ)) •
            ((Complex.I * (ky : ℂ)) • ψ (p 1)))) := by
  let L : (Fin 3 → ℝ) →L[ℝ] ℂ :=
    Complex.I • (Complex.ofRealCLM.comp ((-E) • coordProj 0 + ky • coordProj 2))
  have hL : ∀ q, L q = Complex.I * ((-E * q 0 + ky * q 2 : ℝ) : ℂ) := by
    intro q
    simp [L, coordProj]
    ring
  have hL0 : L (Pi.single 0 1) = -Complex.I * (E : ℂ) := by
    rw [hL]; simp
  have hL1 : L (Pi.single 1 1) = 0 := by
    rw [hL]; simp
  have hL2 : L (Pi.single 2 1) = Complex.I * (ky : ℂ) := by
    rw [hL]; simp
  have he : HasFDerivAt (fun q ↦ Complex.exp (L q)) (Complex.exp (L p) • L) p :=
    (Complex.hasDerivAt_exp (L p)).comp_hasFDerivAt (h₂ := Complex.exp) p L.hasFDerivAt
  have hs0 : HasDerivAt (fun t ↦ (Real.sqrt (Ω t))⁻¹)
      (-(deriv Ω (p 1) / (2 * Ω (p 1))) * (Real.sqrt (Ω (p 1)))⁻¹) (p 1) :=
    hasDerivAt_inv_sqrt_comp hΩpos hΩ
  have hs : HasFDerivAt (fun q : Fin 3 → ℝ ↦ (Real.sqrt (Ω (q 1)))⁻¹)
      ((-(deriv Ω (p 1) / (2 * Ω (p 1))) * (Real.sqrt (Ω (p 1)))⁻¹) • coordProj 1) p :=
    hs0.comp_hasFDerivAt (h₂ := fun t ↦ (Real.sqrt (Ω t))⁻¹) p (coordProj 1).hasFDerivAt
  have hψf0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ ψ (q 1))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv ψ (p 1))).comp (coordProj 1)) p :=
    hψ.hasDerivAt.hasFDerivAt.comp p (coordProj 1).hasFDerivAt
  have hψf : HasFDerivAt (fun q : Fin 3 → ℝ ↦ ψ (q 1))
      ((coordProj 1).smulRight (deriv ψ (p 1))) p := by
    refine hψf0.congr_fderiv ?_
    ext q i
    simp [ContinuousLinearMap.smulRight_apply]
  have heψ : HasFDerivAt (fun q ↦ Complex.exp (L q) • ψ (q 1))
      (Complex.exp (L p) • ((coordProj 1).smulRight (deriv ψ (p 1))) +
        (Complex.exp (L p) • L).smulRight (ψ (p 1))) p :=
    he.smul hψf
  have htot : HasFDerivAt (fun q ↦ (Real.sqrt (Ω (q 1)))⁻¹ • (Complex.exp (L q) • ψ (q 1)))
      ((Real.sqrt (Ω (p 1)))⁻¹ •
          (Complex.exp (L p) • ((coordProj 1).smulRight (deriv ψ (p 1))) +
            (Complex.exp (L p) • L).smulRight (ψ (p 1))) +
        ((-(deriv Ω (p 1) / (2 * Ω (p 1))) * (Real.sqrt (Ω (p 1)))⁻¹) • coordProj 1).smulRight
          (Complex.exp (L p) • ψ (p 1))) p :=
    hs.smul heψ
  have hfun : separationAnsatz Ω E ky ψ =
      fun q ↦ (Real.sqrt (Ω (q 1)))⁻¹ • (Complex.exp (L q) • ψ (q 1)) := by
    ext q i
    simp [separationAnsatz_apply, hL, Complex.real_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [partialDeriv_apply, hfun, htot.fderiv]
    ext i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordProj,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_smul, smul_zero, zero_add, hL0, hL, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, mul_zero, Pi.zero_apply, add_zero]
    ring
  · rw [partialDeriv_apply, hfun, htot.fderiv]
    ext i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordProj,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, ↓reduceIte, one_smul, hL1,
      hL, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  · rw [partialDeriv_apply, hfun, htot.fderiv]
    ext i
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, coordProj,
      ContinuousLinearMap.proj_apply, Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_smul, smul_zero, zero_add, hL2, hL, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
      smul_eq_mul, mul_zero, Pi.zero_apply, add_zero]
    ring

/-- Separation-of-variables identity reducing `reducedDiracOp` on `separationAnsatz` to
`reduced1DOp`. -/
theorem reducedDiracOp_separationAnsatz {Ω V : ℝ → ℝ} {M E ky : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} {p : Fin 3 → ℝ}
    (hΩpos : 0 < Ω (p 1)) (hΩ : DifferentiableAt ℝ Ω (p 1)) (hψ : DifferentiableAt ℝ ψ (p 1)) :
    reducedDiracOp Ω V M (separationAnsatz Ω E ky ψ) p =
      -(((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ) •
        (Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ)) •
          reduced1DOp Ω V M E ky ψ (p 1)) := by
  obtain ⟨h0, h1, h2⟩ := partialDeriv_separationAnsatz hΩpos hΩ hψ
  rw [reducedDiracOp_def, reduced1DOp_def, h0, h1, h2, separationAnsatz_apply,
    gammaBar_zero_mul_one, gammaBar_zero_mul_two, gammaBar_zero]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.smul_mulVec, Matrix.mulVec_smul,
    Matrix.mulVec_add, smul_add, smul_sub, smul_neg, neg_smul, smul_smul]
  set r : ℂ := (((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ)
  set w : ℂ := Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ))
  set d : ℂ := ((deriv Ω (p 1) / (2 * Ω (p 1)) : ℝ) : ℂ)
  have ht0 : Complex.I * (r * (w * (-Complex.I * (E : ℂ)))) = r * (w * (E : ℂ)) := by
    calc
      Complex.I * (r * (w * (-Complex.I * (E : ℂ)))) =
          r * (w * ((-(Complex.I * Complex.I)) * (E : ℂ))) := by ring
      _ = r * (w * (E : ℂ)) := by rw [Complex.I_mul_I]; ring
  have ht2 : Complex.I * (Ω (p 1) : ℂ) * (r * (w * (Complex.I * (ky : ℂ)))) =
      -(r * (w * ((ky * Ω (p 1) : ℝ) : ℂ))) := by
    push_cast
    calc
      Complex.I * (Ω (p 1) : ℂ) * (r * (w * (Complex.I * (ky : ℂ)))) =
          r * (w * (Complex.I * Complex.I * (ky : ℂ) * (Ω (p 1) : ℂ))) := by ring
      _ = -(r * (w * ((ky : ℂ) * (Ω (p 1) : ℂ)))) := by rw [Complex.I_mul_I]; ring
  rw [ht0, ht2, neg_smul, neg_neg]
  have hc1 : (Complex.I * (r * w * d)) • sigma1.mulVec (ψ (p 1)) +
      -((Complex.I * (r * (w * d))) • sigma1.mulVec (ψ (p 1))) = 0 := by
    rw [← neg_smul, ← add_smul]
    have hcoeff : Complex.I * (r * w * d) + -(Complex.I * (r * (w * d))) = 0 := by ring
    rw [hcoeff, zero_smul]
  have hc0 : (r * (w * (E : ℂ))) • ψ (p 1) - ((V (p 1) : ℂ) * (r * w)) • ψ (p 1) =
      (-r * (w * ((V (p 1) - E : ℝ) : ℂ))) • ψ (p 1) := by
    push_cast
    rw [← sub_smul]
    congr 1
    ring
  have hc3 : (((Ω (p 1) * M : ℝ) : ℂ) * (r * w)) • sigma3.mulVec (ψ (p 1)) =
      -((-r * (w * ((M * Ω (p 1) : ℝ) : ℂ))) • sigma3.mulVec (ψ (p 1))) := by
    push_cast; rw [← neg_smul]; congr 1; ring
  have hc2 : (r * (w * ((ky * Ω (p 1) : ℝ) : ℂ))) • sigma2.mulVec (ψ (p 1)) =
      -((-r * (w * ((ky * Ω (p 1) : ℝ) : ℂ))) • sigma2.mulVec (ψ (p 1))) := by
    rw [← neg_smul]; congr 1; ring
  have hcd : (Complex.I * (r * w)) • sigma1.mulVec (deriv ψ (p 1)) =
      -((-r * (w * Complex.I)) • sigma1.mulVec (deriv ψ (p 1))) := by
    rw [← neg_smul]; congr 1; ring
  rw [hc3, hc2, hcd]
  calc
    (r * (w * (E : ℂ))) • ψ (p 1) +
        (Complex.I * (r * w * d)) • sigma1.mulVec (ψ (p 1)) -
        ((V (p 1) : ℂ) * (r * w)) • ψ (p 1) +
        (-((Complex.I * (r * (w * d))) • sigma1.mulVec (ψ (p 1))) +
          -((-r * (w * Complex.I)) • sigma1.mulVec (deriv ψ (p 1)))) +
        -((-r * (w * ((ky * Ω (p 1) : ℝ) : ℂ))) • sigma2.mulVec (ψ (p 1))) -
        -((-r * (w * ((M * Ω (p 1) : ℝ) : ℂ))) • sigma3.mulVec (ψ (p 1)))
        = ((r * (w * (E : ℂ))) • ψ (p 1) - ((V (p 1) : ℂ) * (r * w)) • ψ (p 1)) +
            ((Complex.I * (r * w * d)) • sigma1.mulVec (ψ (p 1)) +
              -((Complex.I * (r * (w * d))) • sigma1.mulVec (ψ (p 1)))) -
            ((-r * (w * Complex.I)) • sigma1.mulVec (deriv ψ (p 1))) -
            ((-r * (w * ((ky * Ω (p 1) : ℝ) : ℂ))) • sigma2.mulVec (ψ (p 1))) +
            ((-r * (w * ((M * Ω (p 1) : ℝ) : ℂ))) • sigma3.mulVec (ψ (p 1))) := by
          abel
    _ = (-r * (w * ((V (p 1) - E : ℝ) : ℂ))) • ψ (p 1) + 0 -
          ((-r * (w * Complex.I)) • sigma1.mulVec (deriv ψ (p 1))) -
          ((-r * (w * ((ky * Ω (p 1) : ℝ) : ℂ))) • sigma2.mulVec (ψ (p 1))) +
          ((-r * (w * ((M * Ω (p 1) : ℝ) : ℂ))) • sigma3.mulVec (ψ (p 1))) := by
          rw [hc0, hc1]
    _ = -((-r * (w * Complex.I)) • sigma1.mulVec (deriv ψ (p 1))) -
          (-r * (w * ((ky * Ω (p 1) : ℝ) : ℂ))) • sigma2.mulVec (ψ (p 1)) +
          (-r * (w * ((M * Ω (p 1) : ℝ) : ℂ))) • sigma3.mulVec (ψ (p 1)) +
          (-r * (w * ((V (p 1) - E : ℝ) : ℂ))) • ψ (p 1) := by
          abel

/-- Equivalence between the curved Dirac equation `diracOp Ψ = 0` on the separation ansatz and
the reduced one-dimensional equation `reduced1DOp ψ = 0`. -/
theorem diracOp_separationAnsatz_eq_zero_iff {Ω V : ℝ → ℝ} {M E ky : ℝ}
    {ψ : ℝ → Fin 2 → ℂ} {p : Fin 3 → ℝ}
    (hΩpos : 0 < Ω (p 1)) (hΩ : DifferentiableAt ℝ Ω (p 1)) (hψ : DifferentiableAt ℝ ψ (p 1)) :
    diracOp Ω V M (separationAnsatz Ω E ky ψ) p = 0 ↔ reduced1DOp Ω V M E ky ψ (p 1) = 0 := by
  rw [diracOp_eq_zero_iff_reducedDiracOp hΩ hΩpos.ne',
    reducedDiracOp_separationAnsatz hΩpos hΩ hψ, neg_smul, neg_eq_zero, smul_eq_zero,
    smul_eq_zero]
  have hr : (((Real.sqrt (Ω (p 1)))⁻¹ : ℝ) : ℂ) ≠ 0 := by
    simp [(Real.sqrt_pos.mpr hΩpos).ne']
  have hw : Complex.exp (Complex.I * ((-E * p 0 + ky * p 2 : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  simp only [hr, hw, false_or]

end Papers.arxiv_2206_14005

end
