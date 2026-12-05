module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Dale, Alicia Herrero, Juan Antonio
   Morales-Lladosa, "Essential Fierz identities for a fermionic field", arXiv:2206.00639 (v1),
   https://arxiv.org/abs/2206.00639, DOI: https://doi.org/10.1088/1402-4896/ace1b3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00639.DiracOuterProduct

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Representation-Independent Spinor Fierz Identities

This module derives the quadratic outer-product laws for `Z = 4 Ψ \barΨ` and all
representation-independent Fierz identities for arbitrary `rep : DiracGammaRep` and
`Ψ : DiracSpinor` under standard Lean axioms, including the quadratic spin 2-form invariants, the
Pauli current identities, the Crawford identities, and the vanishing spin 2-form characterization
(`spinTwoForm rep Ψ = 0`).

## Main declarations

- `spinorOuterProd_mul_spinorOuterProd`, `spinorOuterProd_mul_gamma5_mul_spinorOuterProd`,
  `spinorOuterProd_mul_gamma_mul_spinorOuterProd`.
- `trSq_spinTwoForm`, `trMulHodgeStar_spinTwoForm`, `invariantA_spinTwoForm`,
  `invariantB_spinTwoForm`.
- `vectorCurrent_minkowskiBilin_self`, `axialCurrent_minkowskiBilin_self`,
  `minkowskiBilin_vectorCurrent_axialCurrent`.
- `interiorProd_vectorCurrent_spinTwoForm`, `interiorProd_axialCurrent_spinTwoForm`,
  `interiorProd_vectorCurrent_hodgeStar_spinTwoForm`,
  `interiorProd_axialCurrent_hodgeStar_spinTwoForm`, `wedgeOne_vectorCurrent_axialCurrent`,
  `hodgeStarTwo_wedgeOne_vectorCurrent_axialCurrent`.
- `spinTwoForm_eq_zero_imp`.

## Source correspondence

- `main.tex` (`\label{sec:3}` lines 376–392, `\label{sec:4}`
  `\label{JK-productes}`, `\label{Craw1}`–`\label{Craw4}`, and the repaired `S = 0` spinor
  characterization).
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix

/-! ### 1. Quadratic Outer-Product Laws -/

private lemma spinorOuterProd_mul_matrix_mul_spinorOuterProd (rep : DiracGammaRep)
    (Ψ : DiracSpinor) (M : DiracMatrix) :
    spinorOuterProd rep Ψ * M * spinorOuterProd rep Ψ =
      (4 * (diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ))) • spinorOuterProd rep Ψ := by
  ext a d
  simp only [spinorOuterProd_def, Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, dotProduct, Matrix.mulVec]
  calc ∑ b, (∑ c, 4 * (Ψ a * diracAdjoint rep Ψ c) * M c b) *
        (4 * (Ψ b * diracAdjoint rep Ψ d))
      = ∑ b, ∑ c, 16 * diracAdjoint rep Ψ c * M c b * Ψ b *
          (Ψ a * diracAdjoint rep Ψ d) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ = 4 * (∑ c, diracAdjoint rep Ψ c * ∑ b, M c b * Ψ b) *
          (4 * (Ψ a * diracAdjoint rep Ψ d)) := by
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Quadratic outer-product law `Z² = 4 Ω₁ Z`. -/
theorem spinorOuterProd_mul_spinorOuterProd (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    spinorOuterProd rep Ψ * spinorOuterProd rep Ψ =
      (4 * (scalarOmega1 rep Ψ : ℂ)) • spinorOuterProd rep Ψ := by
  have h := spinorOuterProd_mul_matrix_mul_spinorOuterProd rep Ψ 1
  rw [Matrix.mul_one, Matrix.one_mulVec, ← scalarOmega1_cast] at h
  exact h

/-- Chirality outer-product law `Z γ⁵ Z = -4 i Ω₂ Z`. -/
theorem spinorOuterProd_mul_gamma5_mul_spinorOuterProd (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    spinorOuterProd rep Ψ * gamma5 rep * spinorOuterProd rep Ψ =
      (-4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • spinorOuterProd rep Ψ := by
  have h := spinorOuterProd_mul_matrix_mul_spinorOuterProd rep Ψ (gamma5 rep)
  have h2 : diracAdjoint rep Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ) =
      (-Complex.I) * (pseudoscalarOmega2 rep Ψ : ℂ) := by
    rw [pseudoscalarOmega2_cast]; ring_nf; rw [Complex.I_sq]; ring
  rw [h2] at h; rw [h]; congr 1; ring

/-- Vector outer-product law `Z γ^μ Z = 4 J^μ Z`. -/
theorem spinorOuterProd_mul_gamma_mul_spinorOuterProd (rep : DiracGammaRep)
    (Ψ : DiracSpinor) (μ : Fin 4) :
    spinorOuterProd rep Ψ * rep.gamma μ * spinorOuterProd rep Ψ =
      (4 * (vectorCurrentComp rep Ψ μ : ℂ)) • spinorOuterProd rep Ψ := by
  have h := spinorOuterProd_mul_matrix_mul_spinorOuterProd rep Ψ (rep.gamma μ)
  rw [← vectorCurrentComp_cast] at h
  exact h

/-! ### 2. Chirality Even/Odd Decomposition of `Z` -/

private noncomputable def outerEven (rep : DiracGammaRep) (Ψ : DiracSpinor) : DiracMatrix :=
  (scalarOmega1 rep Ψ : ℂ) • (1 : DiracMatrix) +
    Complex.I • bivectorCov rep (spinTwoForm rep Ψ) -
    (Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • gamma5 rep

private lemma outerEven_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerEven rep Ψ = (scalarOmega1 rep Ψ : ℂ) • (1 : DiracMatrix) +
      Complex.I • bivectorCov rep (spinTwoForm rep Ψ) -
      (Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • gamma5 rep := by rfl

private noncomputable def outerOdd (rep : DiracGammaRep) (Ψ : DiracSpinor) : DiracMatrix :=
  -cliffordVecCov rep (vectorCurrent rep Ψ) +
    cliffordVecCov rep (axialCurrent rep Ψ) * gamma5 rep

private lemma outerOdd_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerOdd rep Ψ = -cliffordVecCov rep (vectorCurrent rep Ψ) +
      cliffordVecCov rep (axialCurrent rep Ψ) * gamma5 rep := by rfl

private lemma spinorOuterProd_eq_outerEven_add_outerOdd (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    spinorOuterProd rep Ψ = outerEven rep Ψ + outerOdd rep Ψ := by
  rw [spinorOuterProd_eq_cov, outerEven_def, outerOdd_def]
  abel

private lemma gamma5_mul_cliffordVecCov (rep : DiracGammaRep) (u : MinkowskiVec) :
    gamma5 rep * cliffordVecCov rep u = -(cliffordVecCov rep u * gamma5 rep) :=
  neg_eq_iff_eq_neg.mp (cliffordVecCov_mul_gamma5 rep u).symm

private lemma gamma5_conj_cliffordVecCov (rep : DiracGammaRep) (u : MinkowskiVec) :
    gamma5 rep * cliffordVecCov rep u * gamma5 rep = -cliffordVecCov rep u := by
  rw [gamma5_mul_cliffordVecCov, Matrix.neg_mul, Matrix.mul_assoc, gamma5_mul_self,
    Matrix.mul_one]

private lemma gamma5_conj_cliffordVecCov_mul_gamma5 (rep : DiracGammaRep) (u : MinkowskiVec) :
    gamma5 rep * (cliffordVecCov rep u * gamma5 rep) * gamma5 rep =
      -(cliffordVecCov rep u * gamma5 rep) := by
  rw [Matrix.mul_assoc (gamma5 rep), Matrix.mul_assoc (cliffordVecCov rep u), gamma5_mul_self,
    Matrix.mul_one, gamma5_mul_cliffordVecCov]

private lemma gamma5_conj_mul (rep : DiracGammaRep) (A B : DiracMatrix) :
    gamma5 rep * (A * B) * gamma5 rep =
      (gamma5 rep * A * gamma5 rep) * (gamma5 rep * B * gamma5 rep) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gamma5 rep) (gamma5 rep), gamma5_mul_self, Matrix.one_mul]

private lemma gamma5_conj_outerEven (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    gamma5 rep * outerEven rep Ψ * gamma5 rep = outerEven rep Ψ := by
  rw [outerEven_def]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, gamma5_mul_self,
    gamma5_mul_bivectorCov, Matrix.mul_assoc]

private lemma gamma5_conj_outerOdd (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    gamma5 rep * outerOdd rep Ψ * gamma5 rep = -outerOdd rep Ψ := by
  rw [outerOdd_def]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
  rw [gamma5_conj_cliffordVecCov, gamma5_conj_cliffordVecCov_mul_gamma5]
  abel

private lemma gamma5_mul_outerOdd (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    gamma5 rep * outerOdd rep Ψ = -(outerOdd rep Ψ * gamma5 rep) := by
  have h := congrArg (· * gamma5 rep) (gamma5_conj_outerOdd rep Ψ)
  rw [Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one, Matrix.neg_mul] at h
  exact h

private lemma eq_of_even_add_odd (rep : DiracGammaRep) {E₁ E₂ O₁ O₂ : DiracMatrix}
    (hE₁ : gamma5 rep * E₁ * gamma5 rep = E₁)
    (hE₂ : gamma5 rep * E₂ * gamma5 rep = E₂)
    (hO₁ : gamma5 rep * O₁ * gamma5 rep = -O₁)
    (hO₂ : gamma5 rep * O₂ * gamma5 rep = -O₂)
    (h : E₁ + O₁ = E₂ + O₂) : E₁ = E₂ ∧ O₁ = O₂ := by
  have hconj := congrArg (fun M ↦ gamma5 rep * M * gamma5 rep) h
  simp only [Matrix.mul_add, Matrix.add_mul, hE₁, hE₂, hO₁, hO₂] at hconj
  have hE : (2 : ℂ) • E₁ = (2 : ℂ) • E₂ := by
    rw [two_smul, two_smul]
    exact calc E₁ + E₁ = (E₁ + O₁) + (E₁ + -O₁) := by abel
      _ = (E₂ + O₂) + (E₂ + -O₂) := by rw [h, hconj]
      _ = E₂ + E₂ := by abel
  have hO : (2 : ℂ) • O₁ = (2 : ℂ) • O₂ := by
    rw [two_smul, two_smul]
    exact calc O₁ + O₁ = (E₁ + O₁) - (E₁ + -O₁) := by abel
      _ = (E₂ + O₂) - (E₂ + -O₂) := by rw [h, hconj]
      _ = O₂ + O₂ := by abel
  exact ⟨smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hE,
    smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) hO⟩

private lemma trace_eq_zero_of_even_odd (rep : DiracGammaRep) {E O : DiracMatrix}
    (hE : gamma5 rep * E * gamma5 rep = E) (hO : gamma5 rep * O * gamma5 rep = -O) :
    (E * O).trace = 0 := by
  have hconj : gamma5 rep * (E * O) * gamma5 rep = -(E * O) := by
    rw [gamma5_conj_mul, hE, hO, Matrix.mul_neg]
  have htr := congrArg Matrix.trace hconj
  rw [Matrix.trace_neg, Matrix.trace_mul_comm (gamma5 rep * (E * O)), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, gamma5_mul_self, Matrix.one_mul] at htr
  have h2 : (2 : ℂ) * (E * O).trace = 0 := by linear_combination htr
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma outerEven_mul_outerEven_add_outerOdd_mul_outerOdd (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    outerEven rep Ψ * outerEven rep Ψ + outerOdd rep Ψ * outerOdd rep Ψ =
        (4 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ ∧
      outerEven rep Ψ * outerOdd rep Ψ + outerOdd rep Ψ * outerEven rep Ψ =
        (4 * (scalarOmega1 rep Ψ : ℂ)) • outerOdd rep Ψ := by
  have hsq := spinorOuterProd_mul_spinorOuterProd rep Ψ
  rw [spinorOuterProd_eq_outerEven_add_outerOdd] at hsq
  have hE := gamma5_conj_outerEven rep Ψ
  have hO := gamma5_conj_outerOdd rep Ψ
  have heq : (outerEven rep Ψ * outerEven rep Ψ + outerOdd rep Ψ * outerOdd rep Ψ) +
      (outerEven rep Ψ * outerOdd rep Ψ + outerOdd rep Ψ * outerEven rep Ψ) =
      (4 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ +
        (4 * (scalarOmega1 rep Ψ : ℂ)) • outerOdd rep Ψ := by
    rw [← smul_add, ← hsq]
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  refine eq_of_even_add_odd rep ?_ ?_ ?_ ?_ heq
  · simp only [Matrix.mul_add, Matrix.add_mul, gamma5_conj_mul, hE, hO, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
  · rw [mul_smul_comm, smul_mul_assoc, hE]
  · simp only [Matrix.mul_add, Matrix.add_mul, gamma5_conj_mul, hE, hO, Matrix.neg_mul,
      Matrix.mul_neg, neg_add]
  · rw [mul_smul_comm, smul_mul_assoc, hO, smul_neg]

private lemma outerEven_mul_outerEven_sub_outerOdd_mul_outerOdd (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    outerEven rep Ψ * outerEven rep Ψ - outerOdd rep Ψ * outerOdd rep Ψ =
        (-4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
          (outerEven rep Ψ * gamma5 rep) ∧
      outerOdd rep Ψ * outerEven rep Ψ - outerEven rep Ψ * outerOdd rep Ψ =
        (-4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
          (outerOdd rep Ψ * gamma5 rep) := by
  have h5 := congrArg (· * gamma5 rep) (spinorOuterProd_mul_gamma5_mul_spinorOuterProd rep Ψ)
  rw [spinorOuterProd_eq_outerEven_add_outerOdd] at h5
  have hE := gamma5_conj_outerEven rep Ψ
  have hO := gamma5_conj_outerOdd rep Ψ
  have hconjZ : gamma5 rep * (outerEven rep Ψ + outerOdd rep Ψ) * gamma5 rep =
      outerEven rep Ψ - outerOdd rep Ψ := by
    rw [Matrix.mul_add, Matrix.add_mul, hE, hO, sub_eq_add_neg]
  have heq : (outerEven rep Ψ * outerEven rep Ψ - outerOdd rep Ψ * outerOdd rep Ψ) +
      (outerOdd rep Ψ * outerEven rep Ψ - outerEven rep Ψ * outerOdd rep Ψ) =
      (-4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • (outerEven rep Ψ * gamma5 rep) +
        (-4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
          (outerOdd rep Ψ * gamma5 rep) := by
    rw [← smul_add, ← Matrix.add_mul, ← smul_mul_assoc, ← h5, Matrix.mul_assoc,
      Matrix.mul_assoc, ← Matrix.mul_assoc (gamma5 rep) (outerEven rep Ψ + outerOdd rep Ψ),
      hconjZ]
    simp only [Matrix.add_mul, Matrix.mul_sub]
    abel
  refine eq_of_even_add_odd rep ?_ ?_ ?_ ?_ heq
  · simp only [Matrix.mul_sub, Matrix.sub_mul, gamma5_conj_mul, hE, hO, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
  · rw [mul_smul_comm, smul_mul_assoc]; congr 1
    rw [← Matrix.mul_assoc (gamma5 rep) (outerEven rep Ψ) (gamma5 rep), hE]
  · simp only [Matrix.mul_sub, Matrix.sub_mul, gamma5_conj_mul, hE, hO, Matrix.neg_mul,
      Matrix.mul_neg, neg_sub']
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_neg]; congr 1
    rw [← Matrix.mul_assoc (gamma5 rep) (outerOdd rep Ψ) (gamma5 rep), hO, Matrix.neg_mul]

private lemma outerEven_mul_outerEven (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerEven rep Ψ * outerEven rep Ψ =
      (2 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ -
        (2 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • (outerEven rep Ψ * gamma5 rep) := by
  obtain ⟨hadd, _⟩ := outerEven_mul_outerEven_add_outerOdd_mul_outerOdd rep Ψ
  obtain ⟨hsub, _⟩ := outerEven_mul_outerEven_sub_outerOdd_mul_outerOdd rep Ψ
  have h2 : (2 : ℂ) • (outerEven rep Ψ * outerEven rep Ψ) =
      (2 : ℂ) • ((2 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ -
        (2 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
          (outerEven rep Ψ * gamma5 rep)) := by
    calc (2 : ℂ) • (outerEven rep Ψ * outerEven rep Ψ)
        = (outerEven rep Ψ * outerEven rep Ψ + outerOdd rep Ψ * outerOdd rep Ψ) +
            (outerEven rep Ψ * outerEven rep Ψ - outerOdd rep Ψ * outerOdd rep Ψ) := by
          rw [two_smul]; abel
      _ = (4 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ +
            (-4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
              (outerEven rep Ψ * gamma5 rep) := by rw [hadd, hsub]
      _ = (2 : ℂ) • ((2 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ -
            (2 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
              (outerEven rep Ψ * gamma5 rep)) := by
          simp only [smul_sub, smul_smul]; ring_nf; module
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

private lemma outerOdd_mul_outerOdd (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerOdd rep Ψ * outerOdd rep Ψ =
      (2 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ +
        (2 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • (outerEven rep Ψ * gamma5 rep) := by
  obtain ⟨hadd, _⟩ := outerEven_mul_outerEven_add_outerOdd_mul_outerOdd rep Ψ
  obtain ⟨hsub, _⟩ := outerEven_mul_outerEven_sub_outerOdd_mul_outerOdd rep Ψ
  have h2 : (2 : ℂ) • (outerOdd rep Ψ * outerOdd rep Ψ) =
      (2 : ℂ) • ((2 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ +
        (2 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
          (outerEven rep Ψ * gamma5 rep)) := by
    calc (2 : ℂ) • (outerOdd rep Ψ * outerOdd rep Ψ)
        = (outerEven rep Ψ * outerEven rep Ψ + outerOdd rep Ψ * outerOdd rep Ψ) -
            (outerEven rep Ψ * outerEven rep Ψ - outerOdd rep Ψ * outerOdd rep Ψ) := by
          rw [two_smul]; abel
      _ = (4 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ -
            (-4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
              (outerEven rep Ψ * gamma5 rep) := by rw [hadd, hsub]
      _ = (2 : ℂ) • ((2 * (scalarOmega1 rep Ψ : ℂ)) • outerEven rep Ψ +
            (2 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) •
              (outerEven rep Ψ * gamma5 rep)) := by
          simp only [smul_add, smul_smul]; ring_nf; module
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

private lemma outerEven_mul_outerOdd_add (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerEven rep Ψ * outerOdd rep Ψ + outerOdd rep Ψ * outerEven rep Ψ =
      (4 * (scalarOmega1 rep Ψ : ℂ)) • outerOdd rep Ψ :=
  (outerEven_mul_outerEven_add_outerOdd_mul_outerOdd rep Ψ).2

private lemma outerEven_mul_outerOdd_sub (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerEven rep Ψ * outerOdd rep Ψ - outerOdd rep Ψ * outerEven rep Ψ =
      (4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ)) • (outerOdd rep Ψ * gamma5 rep) := by
  have h := congrArg Neg.neg (outerEven_mul_outerEven_sub_outerOdd_mul_outerOdd rep Ψ).2
  rw [neg_sub, ← neg_smul] at h
  convert h using 2
  ring

/-! ### 3. Quadratic Spin 2-Form Invariants -/

private lemma trace_outerEven (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (outerEven rep Ψ).trace = 4 * (scalarOmega1 rep Ψ : ℂ) := by
  rw [outerEven_def, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, trace_bivectorCov, trace_gamma5]
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  rw [htr1]; ring

private lemma trace_outerEven_mul_gamma5 (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (outerEven rep Ψ * gamma5 rep).trace = -4 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ) := by
  rw [outerEven_def, Matrix.sub_mul, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc,
    smul_mul_assoc, Matrix.one_mul, gamma5_mul_self, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, trace_gamma5, trace_bivectorCov_mul_gamma5]
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  rw [htr1]; ring

private lemma outerEven_mul_outerEven_expanded (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerEven rep Ψ * outerEven rep Ψ =
      ((scalarOmega1 rep Ψ : ℂ) ^ 2 - (pseudoscalarOmega2 rep Ψ : ℂ) ^ 2) • (1 : DiracMatrix) -
        bivectorCov rep (spinTwoForm rep Ψ) * bivectorCov rep (spinTwoForm rep Ψ) +
        (2 * Complex.I * (scalarOmega1 rep Ψ : ℂ)) • bivectorCov rep (spinTwoForm rep Ψ) -
        (2 * Complex.I * (scalarOmega1 rep Ψ : ℂ) * (pseudoscalarOmega2 rep Ψ : ℂ)) •
          gamma5 rep +
        (2 * (pseudoscalarOmega2 rep Ψ : ℂ)) •
          (bivectorCov rep (spinTwoForm rep Ψ) * gamma5 rep) := by
  rw [outerEven_def]
  let Ω₁ : ℂ := (scalarOmega1 rep Ψ : ℂ)
  let Ω₂ : ℂ := (pseudoscalarOmega2 rep Ψ : ℂ)
  let B := bivectorCov rep (spinTwoForm rep Ψ)
  change (Ω₁ • (1 : DiracMatrix) + Complex.I • B - (Complex.I * Ω₂) • gamma5 rep) *
    (Ω₁ • (1 : DiracMatrix) + Complex.I • B - (Complex.I * Ω₂) • gamma5 rep) = _
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, smul_mul_smul_comm,
    Matrix.one_mul, Matrix.mul_one, gamma5_mul_self,
    show gamma5 rep * B = B * gamma5 rep from gamma5_mul_bivectorCov rep _]
  have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hi2' : Complex.I * Ω₂ * (Complex.I * Ω₂) = -(Ω₂ ^ 2) := by
    calc Complex.I * Ω₂ * (Complex.I * Ω₂) = (Complex.I * Complex.I) * Ω₂ ^ 2 := by ring
      _ = -(Ω₂ ^ 2) := by rw [hi2]; ring
  have hi3 : Complex.I * (Complex.I * Ω₂) = -Ω₂ := by
    calc Complex.I * (Complex.I * Ω₂) = (Complex.I * Complex.I) * Ω₂ := by ring
      _ = -Ω₂ := by rw [hi2]; ring
  have hi4 : Complex.I * Ω₂ * Complex.I = -Ω₂ := by
    calc Complex.I * Ω₂ * Complex.I = (Complex.I * Complex.I) * Ω₂ := by ring
      _ = -Ω₂ := by rw [hi2]; ring
  rw [hi2, hi2', hi3, hi4]
  simp only [neg_smul, one_smul, sub_smul]
  module

private lemma trace_outerEven_mul_outerEven (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (outerEven rep Ψ * outerEven rep Ψ).trace =
      4 * ((scalarOmega1 rep Ψ : ℂ) ^ 2 - (pseudoscalarOmega2 rep Ψ : ℂ) ^ 2 +
        (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) (spinTwoForm rep Ψ) : ℂ)) := by
  rw [outerEven_mul_outerEven_expanded]
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1,
    trace_bivectorCov_mul_bivectorCov, trace_bivectorCov, trace_gamma5,
    trace_bivectorCov_mul_gamma5, mul_zero, sub_zero]
  ring

private lemma trace_outerEven_mul_outerEven_mul_gamma5 (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    (outerEven rep Ψ * outerEven rep Ψ * gamma5 rep).trace =
      -8 * Complex.I * (scalarOmega1 rep Ψ : ℂ) * (pseudoscalarOmega2 rep Ψ : ℂ) -
        4 * Complex.I *
          (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ)
            (hodgeStarTwo (spinTwoForm rep Ψ)) : ℂ) := by
  rw [outerEven_mul_outerEven_expanded]
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  simp only [Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, Matrix.mul_assoc,
    gamma5_mul_self, bivectorCov_mul_gamma5, mul_smul_comm]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, htr1,
    trace_gamma5, trace_bivectorCov, trace_bivectorCov_mul_bivectorCov, mul_zero, add_zero,
    zero_sub]
  ring

/-- Quadratic invariant `tr(S²) = 2 (Ω₂² - Ω₁²)`. -/
theorem trSq_spinTwoForm (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    trSq (spinTwoForm rep Ψ) = 2 * (pseudoscalarOmega2 rep Ψ ^ 2 - scalarOmega1 rep Ψ ^ 2) := by
  have htr := congrArg Matrix.trace (outerEven_mul_outerEven rep Ψ)
  rw [trace_outerEven_mul_outerEven, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, trace_outerEven, trace_outerEven_mul_gamma5] at htr
  have hbil : (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) (spinTwoForm rep Ψ) : ℂ) =
      (scalarOmega1 rep Ψ : ℂ) ^ 2 - (pseudoscalarOmega2 rep Ψ : ℂ) ^ 2 := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination htr / 4 + 2 * (pseudoscalarOmega2 rep Ψ : ℂ) ^ 2 * hI2
  have hbilR : minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) (spinTwoForm rep Ψ) =
      scalarOmega1 rep Ψ ^ 2 - pseudoscalarOmega2 rep Ψ ^ 2 :=
    Complex.ofReal_injective (by push_cast; exact hbil)
  rw [trSq_def, hbilR]; ring

/-- Repaired pseudo-scalar invariant `tr(S × *S) = -4 Ω₁ Ω₂`. -/
theorem trMulHodgeStar_spinTwoForm (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    trMulHodgeStar (spinTwoForm rep Ψ) =
      -4 * scalarOmega1 rep Ψ * pseudoscalarOmega2 rep Ψ := by
  have htr := congrArg (fun M ↦ (M * gamma5 rep).trace) (outerEven_mul_outerEven rep Ψ)
  rw [trace_outerEven_mul_outerEven_mul_gamma5, Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc,
    Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, trace_outerEven_mul_gamma5,
    trace_outerEven] at htr
  have hbil : (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ)
      (hodgeStarTwo (spinTwoForm rep Ψ)) : ℂ) =
      2 * (scalarOmega1 rep Ψ : ℂ) * (pseudoscalarOmega2 rep Ψ : ℂ) := by
    have heq : 4 * Complex.I * (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ)
        (hodgeStarTwo (spinTwoForm rep Ψ)) : ℂ) =
        4 * Complex.I * (2 * (scalarOmega1 rep Ψ : ℂ) * (pseudoscalarOmega2 rep Ψ : ℂ)) := by
      linear_combination -htr
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) heq
  have hbilR : minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ)
      (hodgeStarTwo (spinTwoForm rep Ψ)) =
      2 * scalarOmega1 rep Ψ * pseudoscalarOmega2 rep Ψ :=
    Complex.ofReal_injective (by push_cast; exact hbil)
  rw [trMulHodgeStar_def, hbilR]; ring

/-- First quadratic algebraic scalar `A = Ω₂² - Ω₁²`. -/
theorem invariantA_spinTwoForm (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    invariantA (spinTwoForm rep Ψ) =
      pseudoscalarOmega2 rep Ψ ^ 2 - scalarOmega1 rep Ψ ^ 2 := by
  rw [invariantA_def, trSq_spinTwoForm]; ring

/-- Second quadratic algebraic scalar `B = -2 Ω₁ Ω₂`. -/
theorem invariantB_spinTwoForm (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    invariantB (spinTwoForm rep Ψ) = -2 * scalarOmega1 rep Ψ * pseudoscalarOmega2 rep Ψ := by
  rw [invariantB_def, trMulHodgeStar_spinTwoForm]; ring

/-! ### 4. Pauli Identities -/

private lemma outerOdd_mul_outerOdd_eq_bivector (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    outerOdd rep Ψ * outerOdd rep Ψ =
      (-minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) +
        minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) : ℂ) • (1 : DiracMatrix) +
        (2 * Complex.I) •
          bivectorCov rep
            (hodgeStarTwo (wedgeOne (vectorCurrent rep Ψ) (axialCurrent rep Ψ))) := by
  rw [outerOdd_def]
  let J := vectorCurrent rep Ψ
  let K := axialCurrent rep Ψ
  let cJ := cliffordVecCov rep J
  let cK := cliffordVecCov rep K
  have h5J : gamma5 rep * cJ = -(cJ * gamma5 rep) := gamma5_mul_cliffordVecCov rep J
  have h5K : gamma5 rep * cK = -(cK * gamma5 rep) := gamma5_mul_cliffordVecCov rep K
  have h1 : (-cJ + cK * gamma5 rep) * (-cJ + cK * gamma5 rep) =
      cJ * cJ + cK * gamma5 rep * (cK * gamma5 rep) - (cJ * cK - cK * cJ) * gamma5 rep := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc, h5J]
    simp only [← Matrix.mul_assoc]
    module
  have hKK : cK * gamma5 rep * (cK * gamma5 rep) =
      (minkowskiBilin K K : ℂ) • (1 : DiracMatrix) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (gamma5 rep), h5K, Matrix.neg_mul, Matrix.mul_assoc,
      gamma5_mul_self, Matrix.mul_one, Matrix.mul_neg, cliffordVecCov_mul_self, ← neg_smul,
      neg_neg]
  have hJK : (cJ * cK - cK * cJ) * gamma5 rep =
      (-2 * Complex.I) • bivectorCov rep (hodgeStarTwo (wedgeOne J K)) := by
    have hb := congrArg (fun M ↦ ((2 : ℂ) • M) * gamma5 rep) (bivectorCov_wedgeOne rep J K)
    rw [smul_smul, show (2 : ℂ) * (1 / 2 : ℂ) = 1 by ring, one_smul] at hb
    rw [← hb, smul_mul_assoc, bivectorCov_mul_gamma5, smul_smul,
      show (2 : ℂ) * (-Complex.I) = -2 * Complex.I by ring]
  rw [h1, cliffordVecCov_mul_self, hKK, hJK]
  simp only [neg_smul, add_smul]
  module

private noncomputable def diracConjugateSum (rep : DiracGammaRep) (M : DiracMatrix) :
    DiracMatrix :=
  ∑ α : Fin 4, (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) •
    (rep.gamma α * M * rep.gamma α)

private lemma diracConjugateSum_def (rep : DiracGammaRep) (M : DiracMatrix) :
    diracConjugateSum rep M =
      ∑ α : Fin 4, (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) •
        (rep.gamma α * M * rep.gamma α) := by rfl

private lemma diracConjugateSum_add (rep : DiracGammaRep) (M N : DiracMatrix) :
    diracConjugateSum rep (M + N) = diracConjugateSum rep M + diracConjugateSum rep N := by
  simp only [diracConjugateSum_def, Matrix.mul_add, Matrix.add_mul, smul_add,
    Finset.sum_add_distrib]

private lemma diracConjugateSum_sub (rep : DiracGammaRep) (M N : DiracMatrix) :
    diracConjugateSum rep (M - N) = diracConjugateSum rep M - diracConjugateSum rep N := by
  simp only [diracConjugateSum_def, Matrix.mul_sub, Matrix.sub_mul, smul_sub,
    Finset.sum_sub_distrib]

private lemma diracConjugateSum_neg (rep : DiracGammaRep) (M : DiracMatrix) :
    diracConjugateSum rep (-M) = -diracConjugateSum rep M := by
  simp only [diracConjugateSum_def, Matrix.mul_neg, Matrix.neg_mul, smul_neg,
    Finset.sum_neg_distrib]

private lemma diracConjugateSum_smul (rep : DiracGammaRep) (c : ℂ) (M : DiracMatrix) :
    diracConjugateSum rep (c • M) = c • diracConjugateSum rep M := by
  simp only [diracConjugateSum_def, Matrix.mul_smul, Matrix.smul_mul, smul_comm _ c,
    Finset.smul_sum]

private lemma diracConjugateSum_sum {ι : Type*} (rep : DiracGammaRep) (s : Finset ι)
    (f : ι → DiracMatrix) :
    diracConjugateSum rep (∑ i ∈ s, f i) = ∑ i ∈ s, diracConjugateSum rep (f i) := by
  simp only [diracConjugateSum_def, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  rw [Finset.sum_comm]

private lemma diracConjugateSum_one (rep : DiracGammaRep) :
    diracConjugateSum rep 1 = (-4 : ℂ) • (1 : DiracMatrix) := by
  simp only [diracConjugateSum_def, Matrix.mul_one, gamma_sq, smul_smul]
  have hterm : ∀ α : Fin 4,
      (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) *
        (-minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) = -1 := fun α ↦ by
    have hsq : (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) ^ 2 = 1 := by
      exact_mod_cast minkowskiBilin_basis_sq α
    linear_combination -hsq
  simp only [hterm, ← Finset.sum_smul, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  congr 1; norm_num

private lemma diracConjugateSum_gamma (rep : DiracGammaRep) (μ : Fin 4) :
    diracConjugateSum rep (rep.gamma μ) = (2 : ℂ) • rep.gamma μ := by
  have hterm : ∀ α : Fin 4,
      (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) •
        (rep.gamma α * rep.gamma μ * rep.gamma α) =
        (if α = μ then (-1 : ℂ) else 1) • rep.gamma μ := fun α ↦ by
    have hsq : (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) ^ 2 = 1 := by
      exact_mod_cast minkowskiBilin_basis_sq α
    by_cases h : α = μ
    · subst h
      rw [gamma_sq, smul_mul_assoc, Matrix.one_mul, smul_smul, ite_eq_left_iff.mpr (by tauto)]
      congr 1; linear_combination -hsq
    · rw [gamma_anticomm rep h, Matrix.neg_mul, Matrix.mul_assoc, gamma_sq, mul_smul_comm,
        Matrix.mul_one, smul_neg, smul_smul, ← neg_smul,
        ite_eq_right_iff.mpr (fun heq ↦ False.elim (h heq))]
      congr 1; linear_combination hsq
  simp only [diracConjugateSum_def, hterm, ← Finset.sum_smul]
  congr 1
  fin_cases μ <;> simp [Fin.sum_univ_four] <;> norm_num

private lemma diracConjugateSum_gamma_mul_gamma5 (rep : DiracGammaRep) (μ : Fin 4) :
    diracConjugateSum rep (rep.gamma μ * gamma5 rep) = (-2 : ℂ) • (rep.gamma μ * gamma5 rep) := by
  have h : diracConjugateSum rep (rep.gamma μ * gamma5 rep) =
      -(diracConjugateSum rep (rep.gamma μ) * gamma5 rep) := by
    simp only [diracConjugateSum_def, Finset.sum_mul, smul_mul_assoc, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.mul_assoc (rep.gamma α), Matrix.mul_assoc (rep.gamma μ), gamma5_mul_gamma,
      Matrix.mul_neg, Matrix.mul_neg, smul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [h, diracConjugateSum_gamma, smul_mul_assoc, ← neg_smul]

private lemma diracConjugateSum_gamma5 (rep : DiracGammaRep) :
    diracConjugateSum rep (gamma5 rep) = (4 : ℂ) • gamma5 rep := by
  have hterm : ∀ α : Fin 4,
      (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) •
        (rep.gamma α * gamma5 rep * rep.gamma α) = gamma5 rep := fun α ↦ by
    have hsq : (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) ^ 2 = 1 := by
      exact_mod_cast minkowskiBilin_basis_sq α
    rw [Matrix.mul_assoc, gamma5_mul_gamma, Matrix.mul_neg, ← Matrix.mul_assoc, gamma_sq,
      smul_mul_assoc, Matrix.one_mul, smul_neg, smul_smul, ← neg_smul,
      show -((minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) *
        (-minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ)) = 1 by
          linear_combination hsq, one_smul]
  simp only [diracConjugateSum_def, hterm, Finset.sum_const, Finset.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ 4]
  norm_num

private lemma diracConjugateSum_cliffordVecCov (rep : DiracGammaRep) (u : MinkowskiVec) :
    diracConjugateSum rep (cliffordVecCov rep u) = (2 : ℂ) • cliffordVecCov rep u := by
  rw [cliffordVecCov_apply, diracConjugateSum_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [diracConjugateSum_smul, diracConjugateSum_gamma, smul_comm]

private lemma diracConjugateSum_cliffordVecCov_mul_gamma5 (rep : DiracGammaRep)
    (u : MinkowskiVec) :
    diracConjugateSum rep (cliffordVecCov rep u * gamma5 rep) =
      (-2 : ℂ) • (cliffordVecCov rep u * gamma5 rep) := by
  rw [cliffordVecCov_apply, Finset.sum_mul, diracConjugateSum_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_mul_assoc, diracConjugateSum_smul, diracConjugateSum_gamma_mul_gamma5, smul_comm]

private lemma diracConjugateSum_bivectorCov (rep : DiracGammaRep)
    (S : ⋀[ℝ]^2 MinkowskiVec) :
    diracConjugateSum rep (bivectorCov rep S) = 0 := by
  have hp : ∀ {a b : Fin 4}, a < b →
      diracConjugateSum rep (rep.gamma a * rep.gamma b) = 0 := fun {a b} hab ↦ by
    have hterm : ∀ α : Fin 4,
        (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) •
          (rep.gamma α * (rep.gamma a * rep.gamma b) * rep.gamma α) =
          (if α = a ∨ α = b then (1 : ℂ) else -1) • (rep.gamma a * rep.gamma b) := fun α ↦ by
      have hsq : (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) ^ 2 = 1 := by
        exact_mod_cast minkowskiBilin_basis_sq α
      by_cases ha : α = a
      · subst ha
        rw [← Matrix.mul_assoc, gamma_sq, smul_mul_assoc, Matrix.one_mul, neg_smul,
          Matrix.neg_mul, smul_mul_assoc, gamma_anticomm rep hab.ne', smul_neg, smul_smul,
          smul_neg, neg_neg, ite_eq_left_iff.mpr (by tauto)]
        congr 1; linear_combination hsq
      · by_cases hb : α = b
        · subst hb
          rw [Matrix.mul_assoc (rep.gamma α), Matrix.mul_assoc (rep.gamma a), gamma_sq,
            mul_smul_comm, Matrix.mul_one, mul_smul_comm, gamma_anticomm rep ha, smul_smul,
            smul_neg, mul_neg, neg_smul, neg_neg, ite_eq_left_iff.mpr (by tauto)]
          congr 1; linear_combination hsq
        · rw [Matrix.mul_assoc (rep.gamma α), Matrix.mul_assoc (rep.gamma a),
            gamma_anticomm rep (Ne.symm hb)]
          simp only [Matrix.mul_neg]
          rw [← Matrix.mul_assoc (rep.gamma α) (rep.gamma a), gamma_anticomm rep ha,
            Matrix.neg_mul, neg_neg, Matrix.mul_assoc (rep.gamma a),
            ← Matrix.mul_assoc (rep.gamma α), gamma_sq, smul_mul_assoc, Matrix.one_mul,
            mul_smul_comm, smul_smul, ite_eq_right_iff.mpr (by tauto)]
          congr 1; linear_combination -hsq
    simp only [diracConjugateSum_def, hterm, ← Finset.sum_smul]
    have hsum : ∑ α : Fin 4, (if α = a ∨ α = b then (1 : ℂ) else -1) = 0 := by
      fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) |
        simp [Fin.sum_univ_four]
    rw [hsum, zero_smul]
  rw [bivectorCov_apply, diracConjugateSum_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [diracConjugateSum_smul, hp p.2, smul_zero]

private lemma trace_spinorOuterProd_mul_diracConjugateSum_eq (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    (spinorOuterProd rep Ψ * diracConjugateSum rep (spinorOuterProd rep Ψ)).trace =
      16 * (minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) : ℂ) := by
  let Z := spinorOuterProd rep Ψ
  change (Z * diracConjugateSum rep Z).trace = _
  rw [diracConjugateSum_def, Matrix.mul_sum, Matrix.trace_sum]
  have hterm : ∀ α : Fin 4,
      (Z * ((minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) •
        (rep.gamma α * Z * rep.gamma α))).trace =
        (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) *
          (16 * (vectorCurrentComp rep Ψ α : ℂ) ^ 2) := fun α ↦ by
    rw [mul_smul_comm, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc Z,
      ← Matrix.mul_assoc Z, spinorOuterProd_mul_gamma_mul_spinorOuterProd, smul_mul_assoc,
      Matrix.trace_smul, smul_eq_mul, trace_spinorOuterProd_mul, ← vectorCurrentComp_cast]
    ring
  simp only [hterm]
  have hdiag : ∀ α : Fin 4,
      minkowskiBilin (vectorCurrent rep Ψ) (minkowskiBasis α) =
        vectorCurrentComp rep Ψ α *
          minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) := fun α ↦ by
    rw [vectorCurrent_def, map_sum, LinearMap.sum_apply, Finset.sum_eq_single α (fun β _ h ↦ by
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, minkowskiBilin_basis,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq h), mul_zero]) (by simp),
      map_smul, LinearMap.smul_apply, smul_eq_mul, mul_comm]
  rw [minkowskiBilin_eq_sum_diag (vectorCurrent rep Ψ) (vectorCurrent rep Ψ)]
  push_cast; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [hdiag]; push_cast
  have hsq : (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) ^ 2 = 1 := by
    exact_mod_cast minkowskiBilin_basis_sq α
  linear_combination -16 * (vectorCurrentComp rep Ψ α : ℂ) ^ 2 *
    (minkowskiBilin (minkowskiBasis α) (minkowskiBasis α) : ℂ) * hsq

private lemma trace_spinorOuterProd_mul_diracConjugateSum_expand (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    (spinorOuterProd rep Ψ * diracConjugateSum rep (spinorOuterProd rep Ψ)).trace =
      -16 * ((scalarOmega1 rep Ψ : ℂ) ^ 2 + (pseudoscalarOmega2 rep Ψ : ℂ) ^ 2) -
        8 * (minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) : ℂ) -
        8 * (minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) : ℂ) := by
  let Ω₁ : ℂ := (scalarOmega1 rep Ψ : ℂ)
  let Ω₂ : ℂ := (pseudoscalarOmega2 rep Ψ : ℂ)
  let J := vectorCurrent rep Ψ
  let K := axialCurrent rep Ψ
  let ΦE : DiracMatrix := (-4 * Ω₁) • (1 : DiracMatrix) - (4 * Complex.I * Ω₂) • gamma5 rep
  let ΦO : DiracMatrix := (-2 : ℂ) • cliffordVecCov rep J -
    (2 : ℂ) • (cliffordVecCov rep K * gamma5 rep)
  have hΦ : diracConjugateSum rep (spinorOuterProd rep Ψ) = ΦE + ΦO := by
    rw [spinorOuterProd_eq_outerEven_add_outerOdd, diracConjugateSum_add]
    have h1 : diracConjugateSum rep (outerEven rep Ψ) = ΦE := by
      rw [outerEven_def, diracConjugateSum_sub, diracConjugateSum_add, diracConjugateSum_smul,
        diracConjugateSum_smul, diracConjugateSum_smul, diracConjugateSum_one,
        diracConjugateSum_bivectorCov, diracConjugateSum_gamma5, smul_zero, add_zero]
      change _ = (-4 * Ω₁) • (1 : DiracMatrix) - (4 * Complex.I * Ω₂) • gamma5 rep
      simp only [smul_smul]; ring_nf; module
    have h2 : diracConjugateSum rep (outerOdd rep Ψ) = ΦO := by
      rw [outerOdd_def, diracConjugateSum_add, diracConjugateSum_neg,
        diracConjugateSum_cliffordVecCov, diracConjugateSum_cliffordVecCov_mul_gamma5]
      change _ = (-2 : ℂ) • cliffordVecCov rep J -
        (2 : ℂ) • (cliffordVecCov rep K * gamma5 rep)
      module
    rw [h1, h2]
  have hE := gamma5_conj_outerEven rep Ψ
  have hO := gamma5_conj_outerOdd rep Ψ
  have hΦE : gamma5 rep * ΦE * gamma5 rep = ΦE := by
    change gamma5 rep * ((-4 * Ω₁) • (1 : DiracMatrix) - (4 * Complex.I * Ω₂) • gamma5 rep) *
      gamma5 rep = (-4 * Ω₁) • (1 : DiracMatrix) - (4 * Complex.I * Ω₂) • gamma5 rep
    simp only [Matrix.sub_mul, Matrix.mul_sub, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      Matrix.one_mul, gamma5_mul_self]
  have hΦO : gamma5 rep * ΦO * gamma5 rep = -ΦO := by
    change gamma5 rep * ((-2 : ℂ) • cliffordVecCov rep J -
      (2 : ℂ) • (cliffordVecCov rep K * gamma5 rep)) * gamma5 rep =
      -((-2 : ℂ) • cliffordVecCov rep J - (2 : ℂ) • (cliffordVecCov rep K * gamma5 rep))
    simp only [Matrix.sub_mul, Matrix.mul_sub, mul_smul_comm, smul_mul_assoc,
      gamma5_conj_cliffordVecCov, gamma5_conj_cliffordVecCov_mul_gamma5]
    module
  rw [hΦ, spinorOuterProd_eq_outerEven_add_outerOdd]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add,
    trace_eq_zero_of_even_odd rep hE hΦO,
    show (outerOdd rep Ψ * ΦE).trace = (ΦE * outerOdd rep Ψ).trace from
      Matrix.trace_mul_comm _ _,
    trace_eq_zero_of_even_odd rep hΦE hO, add_zero, zero_add]
  have htrE : (outerEven rep Ψ * ΦE).trace = -16 * (Ω₁ ^ 2 + Ω₂ ^ 2) := by
    change (outerEven rep Ψ * ((-4 * Ω₁) • (1 : DiracMatrix) -
      (4 * Complex.I * Ω₂) • gamma5 rep)).trace = -16 * (Ω₁ ^ 2 + Ω₂ ^ 2)
    rw [Matrix.mul_sub, mul_smul_comm, mul_smul_comm, Matrix.mul_one, Matrix.trace_sub,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, trace_outerEven,
      trace_outerEven_mul_gamma5]
    have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination 16 * Ω₂ ^ 2 * hi2
  have htrO : (outerOdd rep Ψ * ΦO).trace =
      -8 * (minkowskiBilin J J : ℂ) - 8 * (minkowskiBilin K K : ℂ) := by
    rw [outerOdd_def]
    change ((-cliffordVecCov rep J + cliffordVecCov rep K * gamma5 rep) *
      ((-2 : ℂ) • cliffordVecCov rep J -
        (2 : ℂ) • (cliffordVecCov rep K * gamma5 rep))).trace = _
    simp only [Matrix.add_mul, Matrix.neg_mul, Matrix.mul_sub, mul_smul_comm, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_neg, Matrix.trace_smul, smul_eq_mul,
      trace_cliffordVecCov_mul_cliffordVecCov]
    have hc1 : (cliffordVecCov rep J * (cliffordVecCov rep K * gamma5 rep)).trace = 0 := by
      rw [← Matrix.mul_assoc, trace_cliffordVecCov_mul_gamma5]
    have hc2 : (cliffordVecCov rep K * gamma5 rep * cliffordVecCov rep J).trace = 0 := by
      rw [Matrix.mul_assoc, gamma5_mul_cliffordVecCov, Matrix.mul_neg, Matrix.trace_neg,
        ← Matrix.mul_assoc, trace_cliffordVecCov_mul_gamma5, neg_zero]
    have hKK : (cliffordVecCov rep K * gamma5 rep *
        (cliffordVecCov rep K * gamma5 rep)).trace = 4 * (minkowskiBilin K K : ℂ) := by
      rw [Matrix.mul_assoc (cliffordVecCov rep K) (gamma5 rep),
        ← Matrix.mul_assoc (gamma5 rep), gamma5_mul_cliffordVecCov, Matrix.neg_mul,
        Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one, Matrix.mul_neg, Matrix.trace_neg,
        trace_cliffordVecCov_mul_cliffordVecCov]
      ring
    rw [hc1, hc2, hKK]
    ring
  rw [htrE, htrO]
  ring

private lemma pauli_norm_diff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    -minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) +
      minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) =
      2 * (scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2) := by
  have htr := congrArg Matrix.trace (outerOdd_mul_outerOdd rep Ψ)
  rw [outerOdd_mul_outerOdd_eq_bivector] at htr
  simp only [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_bivectorCov, mul_zero,
    add_zero, trace_outerEven, trace_outerEven_mul_gamma5] at htr
  have htr1 : (1 : DiracMatrix).trace = 4 := by simp
  rw [htr1] at htr
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  exact Complex.ofReal_injective (by
    push_cast
    linear_combination htr / 4 - 2 * (pseudoscalarOmega2 rep Ψ : ℂ) ^ 2 * hi2)

/-- First Pauli norm identity `-g(J, J) = Ω₁² + Ω₂²`. -/
theorem vectorCurrent_minkowskiBilin_self (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    -minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) =
      scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2 := by
  have hdiff := pauli_norm_diff rep Ψ
  have hsum : 3 * minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) +
      minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) =
      -2 * (scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2) := by
    have heq := (trace_spinorOuterProd_mul_diracConjugateSum_eq rep Ψ).symm.trans
      (trace_spinorOuterProd_mul_diracConjugateSum_expand rep Ψ)
    exact Complex.ofReal_injective (by push_cast; linear_combination heq / 8)
  linarith

/-- Second Pauli norm identity `g(K, K) = Ω₁² + Ω₂²`. -/
theorem axialCurrent_minkowskiBilin_self (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) =
      scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2 := by
  linarith [pauli_norm_diff rep Ψ, vectorCurrent_minkowskiBilin_self rep Ψ]

/-! ### 5. Crawford Identities (`\label{Craw1}`–`\label{Craw3}`) and Orthogonality -/

private lemma bivectorCov_anticomm_cliffordVecCov (rep : DiracGammaRep)
    (S : ⋀[ℝ]^2 MinkowskiVec) (u : MinkowskiVec) :
    bivectorCov rep S * cliffordVecCov rep u + cliffordVecCov rep u * bivectorCov rep S =
      (2 * Complex.I) • (cliffordVecCov rep (interiorProd u (hodgeStarTwo S)) * gamma5 rep) := by
  have h := congrArg (fun M ↦ Complex.I • (M * gamma5 rep))
    (bivectorCov_comm_cliffordVecCov rep (hodgeStarTwo S) u)
  have hstar : bivectorCov rep (hodgeStarTwo S) * gamma5 rep =
      Complex.I • bivectorCov rep S := by
    rw [bivectorCov_mul_gamma5, hodgeStarTwo_hodgeStarTwo, map_neg, smul_neg, neg_smul, neg_neg]
  rw [Matrix.sub_mul, Matrix.mul_assoc, cliffordVecCov_mul_gamma5, Matrix.mul_neg,
    ← Matrix.mul_assoc, hstar, smul_mul_assoc, Matrix.mul_assoc (cliffordVecCov rep u),
    hstar, mul_smul_comm] at h
  have hleft : Complex.I • (-(Complex.I • (bivectorCov rep S * cliffordVecCov rep u)) -
      Complex.I • (cliffordVecCov rep u * bivectorCov rep S)) =
      bivectorCov rep S * cliffordVecCov rep u + cliffordVecCov rep u * bivectorCov rep S := by
    simp only [smul_sub, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
    module
  rw [hleft, smul_mul_assoc, smul_smul, mul_comm Complex.I 2] at h
  exact h

private lemma eq_of_cliffordVecCov_add_mul_gamma5 (rep : DiracGammaRep)
    {u₁ u₂ w₁ w₂ : MinkowskiVec}
    (h : cliffordVecCov rep u₁ + cliffordVecCov rep w₁ * gamma5 rep =
      cliffordVecCov rep u₂ + cliffordVecCov rep w₂ * gamma5 rep) :
    u₁ = u₂ ∧ w₁ = w₂ := by
  have hzero : cliffordVecCov rep (u₁ - u₂) + cliffordVecCov rep (w₁ - w₂) * gamma5 rep = 0 := by
    rw [map_sub, map_sub, Matrix.sub_mul,
      show cliffordVecCov rep u₁ - cliffordVecCov rep u₂ +
        (cliffordVecCov rep w₁ * gamma5 rep - cliffordVecCov rep w₂ * gamma5 rep) =
        (cliffordVecCov rep u₁ + cliffordVecCov rep w₁ * gamma5 rep) -
        (cliffordVecCov rep u₂ + cliffordVecCov rep w₂ * gamma5 rep) by abel,
      h, sub_self]
  have hu : u₁ = u₂ := by
    apply sub_eq_zero.mp
    apply bijective_minkowskiBilin.1
    refine LinearMap.ext fun v ↦ ?_
    have htr := congrArg (fun M ↦ (M * cliffordVecCov rep v).trace) hzero
    rw [Matrix.zero_mul, Matrix.trace_zero, Matrix.add_mul, Matrix.trace_add,
      Matrix.mul_assoc, gamma5_mul_cliffordVecCov, Matrix.mul_neg, Matrix.trace_neg,
      ← Matrix.mul_assoc, trace_cliffordVecCov_mul_gamma5, neg_zero, add_zero,
      trace_cliffordVecCov_mul_cliffordVecCov] at htr
    have hbil : (minkowskiBilin (u₁ - u₂) v : ℂ) = 0 :=
      (mul_eq_zero.mp htr).resolve_left (by norm_num)
    have hbilR : minkowskiBilin (u₁ - u₂) v = 0 :=
      Complex.ofReal_injective (by simpa using hbil)
    simpa using hbilR
  subst hu
  rw [sub_self, map_zero, zero_add] at hzero
  have hw0 : cliffordVecCov rep (w₁ - w₂) = 0 := by
    have h5 := congrArg (· * gamma5 rep) hzero
    rw [Matrix.mul_assoc, gamma5_mul_self, Matrix.mul_one, Matrix.zero_mul] at h5
    exact h5
  have hw : w₁ = w₂ := by
    apply sub_eq_zero.mp
    apply bijective_minkowskiBilin.1
    refine LinearMap.ext fun v ↦ ?_
    have htr := congrArg (fun M ↦ (M * cliffordVecCov rep v).trace) hw0
    rw [Matrix.zero_mul, Matrix.trace_zero, trace_cliffordVecCov_mul_cliffordVecCov] at htr
    have hbil : (minkowskiBilin (w₁ - w₂) v : ℂ) = 0 :=
      (mul_eq_zero.mp htr).resolve_left (by norm_num)
    have hbilR : minkowskiBilin (w₁ - w₂) v = 0 :=
      Complex.ofReal_injective (by simpa using hbil)
    simpa using hbilR
  exact ⟨rfl, hw⟩

private lemma crawford_spinTwoForm_pair (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    interiorProd (vectorCurrent rep Ψ) (spinTwoForm rep Ψ) =
        -(pseudoscalarOmega2 rep Ψ) • axialCurrent rep Ψ ∧
      interiorProd (axialCurrent rep Ψ) (spinTwoForm rep Ψ) =
        -(pseudoscalarOmega2 rep Ψ) • vectorCurrent rep Ψ := by
  let Ω₁ : ℂ := (scalarOmega1 rep Ψ : ℂ)
  let Ω₂ : ℂ := (pseudoscalarOmega2 rep Ψ : ℂ)
  let J := vectorCurrent rep Ψ
  let K := axialCurrent rep Ψ
  let S := spinTwoForm rep Ψ
  have hsub := outerEven_mul_outerOdd_sub rep Ψ
  have h5O : gamma5 rep * outerOdd rep Ψ - outerOdd rep Ψ * gamma5 rep =
      (-2 : ℂ) • (outerOdd rep Ψ * gamma5 rep) := by
    rw [gamma5_mul_outerOdd]; module
  have hcommJ : (Complex.I • bivectorCov rep S) * (-cliffordVecCov rep J) -
      (-cliffordVecCov rep J) * (Complex.I • bivectorCov rep S) =
      (-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, smul_mul_assoc, mul_smul_comm]
    have hc := congrArg ((-Complex.I) • ·) (bivectorCov_comm_cliffordVecCov rep S J)
    rw [smul_smul, show (-Complex.I) * (2 : ℂ) = -2 * Complex.I by ring, smul_sub] at hc
    rw [← hc]; module
  have hcommK : (Complex.I • bivectorCov rep S) * (cliffordVecCov rep K * gamma5 rep) -
      (cliffordVecCov rep K * gamma5 rep) * (Complex.I • bivectorCov rep S) =
      (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Matrix.mul_assoc (bivectorCov rep S),
      Matrix.mul_assoc (cliffordVecCov rep K), gamma5_mul_bivectorCov,
      ← Matrix.mul_assoc (cliffordVecCov rep K), ← Matrix.sub_mul,
      bivectorCov_comm_cliffordVecCov, smul_mul_assoc, smul_smul,
      show Complex.I * (2 : ℂ) = 2 * Complex.I by ring]
  have hBcomm : (Complex.I • bivectorCov rep S) * outerOdd rep Ψ -
      outerOdd rep Ψ * (Complex.I • bivectorCov rep S) =
      (-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) +
        (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep) := by
    rw [outerOdd_def]
    calc (Complex.I • bivectorCov rep S) * (-cliffordVecCov rep J +
          cliffordVecCov rep K * gamma5 rep) -
        (-cliffordVecCov rep J + cliffordVecCov rep K * gamma5 rep) *
          (Complex.I • bivectorCov rep S)
        = ((Complex.I • bivectorCov rep S) * (-cliffordVecCov rep J) -
            (-cliffordVecCov rep J) * (Complex.I • bivectorCov rep S)) +
          ((Complex.I • bivectorCov rep S) * (cliffordVecCov rep K * gamma5 rep) -
            (cliffordVecCov rep K * gamma5 rep) * (Complex.I • bivectorCov rep S)) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
      _ = (-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) +
            (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep) := by
          rw [hcommJ, hcommK]
  have hlhs : outerEven rep Ψ * outerOdd rep Ψ - outerOdd rep Ψ * outerEven rep Ψ =
      (-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) +
        (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep) +
        (2 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep) := by
    rw [outerEven_def]
    calc (Ω₁ • (1 : DiracMatrix) + Complex.I • bivectorCov rep S -
          (Complex.I * Ω₂) • gamma5 rep) * outerOdd rep Ψ -
        outerOdd rep Ψ * (Ω₁ • (1 : DiracMatrix) + Complex.I • bivectorCov rep S -
          (Complex.I * Ω₂) • gamma5 rep)
        = ((Complex.I • bivectorCov rep S) * outerOdd rep Ψ -
            outerOdd rep Ψ * (Complex.I • bivectorCov rep S)) -
          (Complex.I * Ω₂) • (gamma5 rep * outerOdd rep Ψ - outerOdd rep Ψ * gamma5 rep) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
            smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_sub]
          abel
      _ = (-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) +
            (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep) +
            (2 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep) := by
          rw [hBcomm, h5O, smul_smul, sub_eq_add_neg, ← neg_smul,
            show -((Complex.I * Ω₂) * (-2 : ℂ)) = 2 * Complex.I * Ω₂ by ring]
  rw [hlhs] at hsub
  have heq : (-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) +
      (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep) =
      (2 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep) := by
    calc (-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) +
          (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep)
        = ((-2 * Complex.I) • cliffordVecCov rep (interiorProd J S) +
            (2 * Complex.I) • (cliffordVecCov rep (interiorProd K S) * gamma5 rep) +
            (2 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep)) -
            (2 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep) := by module
      _ = (4 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep) -
            (2 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep) := by rw [hsub]
      _ = (2 * Complex.I * Ω₂) • (outerOdd rep Ψ * gamma5 rep) := by
          rw [show (4 * Complex.I * Ω₂) = 2 * Complex.I * Ω₂ + 2 * Complex.I * Ω₂ by ring,
            add_smul]; module
  have hdiv := congrArg ((Complex.I / 2) • ·) heq
  rw [outerOdd_def, Matrix.add_mul, Matrix.neg_mul, Matrix.mul_assoc, gamma5_mul_self,
    Matrix.mul_one] at hdiv
  simp only [smul_add, smul_neg, smul_smul, ← smul_mul_assoc] at hdiv
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hc1 : Complex.I / 2 * (-2 * Complex.I) = 1 := by linear_combination -hi2
  have hc2 : Complex.I / 2 * (2 * Complex.I) = -1 := by linear_combination hi2
  have hc3 : Complex.I / 2 * (2 * Complex.I * Ω₂) = -Ω₂ := by linear_combination Ω₂ * hi2
  rw [hc1, hc2, hc3, one_smul, neg_one_smul, Matrix.neg_mul] at hdiv
  have hdiv' : cliffordVecCov rep (interiorProd J S) +
      cliffordVecCov rep (-interiorProd K S) * gamma5 rep =
      cliffordVecCov rep (-(pseudoscalarOmega2 rep Ψ) • K) +
        cliffordVecCov rep (pseudoscalarOmega2 rep Ψ • J) * gamma5 rep := by
    rw [map_neg, Matrix.neg_mul, map_smul, map_smul, real_smul_diracMatrix,
      real_smul_diracMatrix, smul_mul_assoc]
    change cliffordVecCov rep (interiorProd J S) +
      -(cliffordVecCov rep (interiorProd K S) * gamma5 rep) = _
    rw [hdiv, show Ω₂ = (pseudoscalarOmega2 rep Ψ : ℂ) from rfl]
    simp only [Complex.ofReal_neg, neg_smul, Matrix.neg_mul, neg_neg, smul_mul_assoc]
    change (pseudoscalarOmega2 rep Ψ : ℂ) • (cliffordVecCov rep J * gamma5 rep) +
      -((pseudoscalarOmega2 rep Ψ : ℂ) • cliffordVecCov rep K) = _
    abel
  obtain ⟨hu, hw⟩ := eq_of_cliffordVecCov_add_mul_gamma5 rep hdiv'
  refine ⟨hu, ?_⟩
  have hw' := congrArg Neg.neg hw
  rw [neg_neg, ← neg_smul] at hw'
  exact hw'

/-- First Crawford identity `i(J) S = -Ω₂ K`. -/
theorem interiorProd_vectorCurrent_spinTwoForm (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    interiorProd (vectorCurrent rep Ψ) (spinTwoForm rep Ψ) =
      -(pseudoscalarOmega2 rep Ψ) • axialCurrent rep Ψ :=
  (crawford_spinTwoForm_pair rep Ψ).1

/-- Second Crawford identity `i(K) S = -Ω₂ J`. -/
theorem interiorProd_axialCurrent_spinTwoForm (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    interiorProd (axialCurrent rep Ψ) (spinTwoForm rep Ψ) =
      -(pseudoscalarOmega2 rep Ψ) • vectorCurrent rep Ψ :=
  (crawford_spinTwoForm_pair rep Ψ).2

private lemma crawford_hodgeStar_spinTwoForm_pair (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    interiorProd (vectorCurrent rep Ψ) (hodgeStarTwo (spinTwoForm rep Ψ)) =
        (scalarOmega1 rep Ψ) • axialCurrent rep Ψ ∧
      interiorProd (axialCurrent rep Ψ) (hodgeStarTwo (spinTwoForm rep Ψ)) =
        (scalarOmega1 rep Ψ) • vectorCurrent rep Ψ := by
  let Ω₁ : ℂ := (scalarOmega1 rep Ψ : ℂ)
  let Ω₂ : ℂ := (pseudoscalarOmega2 rep Ψ : ℂ)
  let J := vectorCurrent rep Ψ
  let K := axialCurrent rep Ψ
  let S := spinTwoForm rep Ψ
  have hadd := outerEven_mul_outerOdd_add rep Ψ
  have h5O : gamma5 rep * outerOdd rep Ψ + outerOdd rep Ψ * gamma5 rep = 0 := by
    rw [gamma5_mul_outerOdd, neg_add_cancel]
  have hbJ : (Complex.I • bivectorCov rep S) * (-cliffordVecCov rep J) +
      (-cliffordVecCov rep J) * (Complex.I • bivectorCov rep S) =
      (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep) := by
    rw [Matrix.mul_neg, Matrix.neg_mul, smul_mul_assoc, mul_smul_comm, ← neg_add, ← smul_add,
      ← neg_smul, bivectorCov_anticomm_cliffordVecCov, smul_smul]
    congr 1; linear_combination -2 * Complex.I_sq
  have hbK : (Complex.I • bivectorCov rep S) * (cliffordVecCov rep K * gamma5 rep) +
      (cliffordVecCov rep K * gamma5 rep) * (Complex.I • bivectorCov rep S) =
      (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) := by
    rw [smul_mul_assoc, mul_smul_comm, ← smul_add, ← Matrix.mul_assoc (bivectorCov rep S),
      Matrix.mul_assoc (cliffordVecCov rep K), gamma5_mul_bivectorCov,
      ← Matrix.mul_assoc (cliffordVecCov rep K), ← Matrix.add_mul,
      bivectorCov_anticomm_cliffordVecCov, smul_mul_assoc, Matrix.mul_assoc, gamma5_mul_self,
      Matrix.mul_one, smul_smul]
    congr 1; linear_combination 2 * Complex.I_sq
  have hBanti : (Complex.I • bivectorCov rep S) * outerOdd rep Ψ +
      outerOdd rep Ψ * (Complex.I • bivectorCov rep S) =
      (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) +
        (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep) := by
    rw [outerOdd_def]
    calc (Complex.I • bivectorCov rep S) * (-cliffordVecCov rep J +
          cliffordVecCov rep K * gamma5 rep) +
        (-cliffordVecCov rep J + cliffordVecCov rep K * gamma5 rep) *
          (Complex.I • bivectorCov rep S)
        = ((Complex.I • bivectorCov rep S) * (-cliffordVecCov rep J) +
            (-cliffordVecCov rep J) * (Complex.I • bivectorCov rep S)) +
          ((Complex.I • bivectorCov rep S) * (cliffordVecCov rep K * gamma5 rep) +
            (cliffordVecCov rep K * gamma5 rep) * (Complex.I • bivectorCov rep S)) := by
          simp only [Matrix.mul_add, Matrix.add_mul]; abel
      _ = (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) +
            (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep) := by
          rw [hbJ, hbK]; abel
  have hlhs : outerEven rep Ψ * outerOdd rep Ψ + outerOdd rep Ψ * outerEven rep Ψ =
      (2 * Ω₁) • outerOdd rep Ψ +
        (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) +
        (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep) := by
    rw [outerEven_def]
    calc (Ω₁ • (1 : DiracMatrix) + Complex.I • bivectorCov rep S -
          (Complex.I * Ω₂) • gamma5 rep) * outerOdd rep Ψ +
        outerOdd rep Ψ * (Ω₁ • (1 : DiracMatrix) + Complex.I • bivectorCov rep S -
          (Complex.I * Ω₂) • gamma5 rep)
        = (2 * Ω₁) • outerOdd rep Ψ +
          ((Complex.I • bivectorCov rep S) * outerOdd rep Ψ +
            outerOdd rep Ψ * (Complex.I • bivectorCov rep S)) -
          (Complex.I * Ω₂) • (gamma5 rep * outerOdd rep Ψ + outerOdd rep Ψ * gamma5 rep) := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add,
            smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, smul_add,
            show (2 * Ω₁) • outerOdd rep Ψ = Ω₁ • outerOdd rep Ψ + Ω₁ • outerOdd rep Ψ by
              rw [← add_smul]; congr 1; ring]
          abel
      _ = (2 * Ω₁) • outerOdd rep Ψ +
            (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) +
            (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep) := by
          rw [hBanti, h5O, smul_zero, sub_zero]; abel
  rw [hlhs] at hadd
  have heq : (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) +
      (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep) =
      (2 * Ω₁) • outerOdd rep Ψ := by
    calc (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) +
          (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep)
        = ((2 * Ω₁) • outerOdd rep Ψ +
            (-2 : ℂ) • cliffordVecCov rep (interiorProd K (hodgeStarTwo S)) +
            (2 : ℂ) • (cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep)) -
            (2 * Ω₁) • outerOdd rep Ψ := by module
      _ = (4 * Ω₁) • outerOdd rep Ψ - (2 * Ω₁) • outerOdd rep Ψ := by rw [hadd]
      _ = (2 * Ω₁) • outerOdd rep Ψ := by
          rw [show (4 * Ω₁) = 2 * Ω₁ + 2 * Ω₁ by ring, add_smul]; module
  have hdiv := congrArg ((1 / 2 : ℂ) • ·) heq
  rw [outerOdd_def] at hdiv
  simp only [smul_add, smul_neg, smul_smul, ← smul_mul_assoc] at hdiv
  have hc1 : (1 / 2 : ℂ) * (-2 : ℂ) = -1 := by norm_num
  have hc2 : (1 / 2 : ℂ) * (2 : ℂ) = 1 := by norm_num
  have hc3 : (1 / 2 : ℂ) * (2 * Ω₁) = Ω₁ := by ring
  rw [hc1, hc2, hc3, one_smul, neg_one_smul] at hdiv
  have hdiv' : cliffordVecCov rep (-interiorProd K (hodgeStarTwo S)) +
      cliffordVecCov rep (interiorProd J (hodgeStarTwo S)) * gamma5 rep =
      cliffordVecCov rep (-(scalarOmega1 rep Ψ) • J) +
        cliffordVecCov rep (scalarOmega1 rep Ψ • K) * gamma5 rep := by
    rw [map_neg, map_smul, map_smul, real_smul_diracMatrix, real_smul_diracMatrix,
      smul_mul_assoc, Complex.ofReal_neg, neg_smul,
      show (scalarOmega1 rep Ψ : ℂ) = Ω₁ from rfl]
    simpa [J, K] using hdiv
  obtain ⟨hu, hw⟩ := eq_of_cliffordVecCov_add_mul_gamma5 rep hdiv'
  refine ⟨hw, ?_⟩
  rw [neg_smul] at hu
  exact neg_inj.mp hu

/-- Second Hodge-dual Crawford identity `i(J) (*S) = Ω₁ K`. -/
theorem interiorProd_vectorCurrent_hodgeStar_spinTwoForm (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    interiorProd (vectorCurrent rep Ψ) (hodgeStarTwo (spinTwoForm rep Ψ)) =
      (scalarOmega1 rep Ψ) • axialCurrent rep Ψ :=
  (crawford_hodgeStar_spinTwoForm_pair rep Ψ).1

/-- Second Hodge-dual axial Crawford identity `i(K) (*S) = Ω₁ J`. -/
theorem interiorProd_axialCurrent_hodgeStar_spinTwoForm (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    interiorProd (axialCurrent rep Ψ) (hodgeStarTwo (spinTwoForm rep Ψ)) =
      (scalarOmega1 rep Ψ) • vectorCurrent rep Ψ :=
  (crawford_hodgeStar_spinTwoForm_pair rep Ψ).2

/-- Dual exterior-product Crawford identity `*(J ∧ K) = Ω₁ S + Ω₂ *S`. -/
theorem hodgeStarTwo_wedgeOne_vectorCurrent_axialCurrent (rep : DiracGammaRep)
    (Ψ : DiracSpinor) :
    hodgeStarTwo (wedgeOne (vectorCurrent rep Ψ) (axialCurrent rep Ψ)) =
      scalarOmega1 rep Ψ • spinTwoForm rep Ψ +
        pseudoscalarOmega2 rep Ψ • hodgeStarTwo (spinTwoForm rep Ψ) := by
  refine ext_exteriorPower_two_of_forall fun U ↦ ?_
  have htr := congrArg (fun M ↦ (M * bivectorCov rep U).trace) (outerOdd_mul_outerOdd rep Ψ)
  rw [outerOdd_mul_outerOdd_eq_bivector, Matrix.add_mul, smul_mul_assoc, Matrix.one_mul,
    smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, trace_bivectorCov, mul_zero, zero_add,
    trace_bivectorCov_mul_bivectorCov] at htr
  rw [outerEven_def] at htr
  simp only [Matrix.add_mul, Matrix.sub_mul, smul_mul_assoc, Matrix.one_mul, gamma5_mul_self,
    bivectorCov_mul_gamma5, smul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, trace_bivectorCov, trace_bivectorCov_mul_bivectorCov, mul_zero, sub_zero,
    zero_add] at htr
  have htr5U : (gamma5 rep * bivectorCov rep U).trace = 0 := by
    rw [Matrix.trace_mul_comm, trace_bivectorCov_mul_gamma5]
  rw [htr5U, mul_zero, sub_zero] at htr
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hC : (-8 * Complex.I) * (minkowskiBilin.exteriorPower 2
      (hodgeStarTwo (wedgeOne (vectorCurrent rep Ψ) (axialCurrent rep Ψ))) U : ℂ) =
      (-8 * Complex.I) * ((scalarOmega1 rep Ψ : ℂ) *
        (minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) U : ℂ) +
        (pseudoscalarOmega2 rep Ψ : ℂ) *
        (minkowskiBilin.exteriorPower 2 (hodgeStarTwo (spinTwoForm rep Ψ)) U : ℂ)) := by
    linear_combination htr +
      8 * Complex.I * (pseudoscalarOmega2 rep Ψ : ℂ) *
        (minkowskiBilin.exteriorPower 2 (hodgeStarTwo (spinTwoForm rep Ψ)) U : ℂ) * hi2
  have hC' := mul_left_cancel₀ (mul_ne_zero (by norm_num) Complex.I_ne_zero) hC
  have hR : minkowskiBilin.exteriorPower 2
      (hodgeStarTwo (wedgeOne (vectorCurrent rep Ψ) (axialCurrent rep Ψ))) U =
      scalarOmega1 rep Ψ * minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ) U +
        pseudoscalarOmega2 rep Ψ *
          minkowskiBilin.exteriorPower 2 (hodgeStarTwo (spinTwoForm rep Ψ)) U :=
    Complex.ofReal_injective (by push_cast; exact hC')
  simpa [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] using hR

/-- Exterior-product Crawford identity `J ∧ K = Ω₂ S - Ω₁ *S`. -/
theorem wedgeOne_vectorCurrent_axialCurrent (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    wedgeOne (vectorCurrent rep Ψ) (axialCurrent rep Ψ) =
      pseudoscalarOmega2 rep Ψ • spinTwoForm rep Ψ -
        scalarOmega1 rep Ψ • hodgeStarTwo (spinTwoForm rep Ψ) := by
  have h := congrArg hodgeStarTwo (hodgeStarTwo_wedgeOne_vectorCurrent_axialCurrent rep Ψ)
  simp only [hodgeStarTwo_hodgeStarTwo, map_add, map_smul] at h
  calc wedgeOne (vectorCurrent rep Ψ) (axialCurrent rep Ψ)
      = -(-(wedgeOne (vectorCurrent rep Ψ) (axialCurrent rep Ψ))) := (neg_neg _).symm
    _ = -(scalarOmega1 rep Ψ • hodgeStarTwo (spinTwoForm rep Ψ) +
          pseudoscalarOmega2 rep Ψ • (-spinTwoForm rep Ψ)) := by rw [← h]
    _ = pseudoscalarOmega2 rep Ψ • spinTwoForm rep Ψ -
          scalarOmega1 rep Ψ • hodgeStarTwo (spinTwoForm rep Ψ) := by
        rw [smul_neg]; module

/-- Vector-axial current orthogonality `g(J, K) = 0`. -/
theorem minkowskiBilin_vectorCurrent_axialCurrent (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    minkowskiBilin (vectorCurrent rep Ψ) (axialCurrent rep Ψ) = 0 := by
  let J := vectorCurrent rep Ψ
  let K := axialCurrent rep Ψ
  by_cases h1 : scalarOmega1 rep Ψ ≠ 0
  · have h := congrArg (minkowskiBilin J) (interiorProd_vectorCurrent_hodgeStar_spinTwoForm rep Ψ)
    rw [minkowskiBilin_interiorProd_self, map_smul, smul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h1
  · by_cases h2 : pseudoscalarOmega2 rep Ψ ≠ 0
    · have h := congrArg (minkowskiBilin J) (interiorProd_vectorCurrent_spinTwoForm rep Ψ)
      rw [minkowskiBilin_interiorProd_self, map_smul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr h2)
    · push Not at h1 h2
      have hKK : minkowskiBilin K K = 0 := by
        rw [axialCurrent_minkowskiBilin_self, h1, h2]; norm_num
      have hJK : wedgeOne J K = 0 := by
        rw [wedgeOne_vectorCurrent_axialCurrent, h1, h2, zero_smul, zero_smul, sub_zero]
      have hi := congrArg (interiorProd K) hJK
      rw [map_zero, interiorProd_wedgeOne, hKK, zero_smul, sub_zero, minkowskiBilin_comm] at hi
      rcases smul_eq_zero.mp hi with h0 | hK
      · exact h0
      · change minkowskiBilin J K = 0; rw [hK, map_zero]

/-! ### 6. Spinor Characterization When `S = 0` -/

/-- When the spin 2-form `S` vanishes, `Ω₁ = Ω₂ = 0`, `J` and `K` are mutually orthogonal null
vectors, and `K = J ∨ K = -J`. -/
theorem spinTwoForm_eq_zero_imp (rep : DiracGammaRep) (Ψ : DiracSpinor)
    (hS : spinTwoForm rep Ψ = 0) :
    scalarOmega1 rep Ψ = 0 ∧
      pseudoscalarOmega2 rep Ψ = 0 ∧
      minkowskiBilin (vectorCurrent rep Ψ) (vectorCurrent rep Ψ) = 0 ∧
      minkowskiBilin (axialCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      minkowskiBilin (vectorCurrent rep Ψ) (axialCurrent rep Ψ) = 0 ∧
      (axialCurrent rep Ψ = vectorCurrent rep Ψ ∨
        axialCurrent rep Ψ = -vectorCurrent rep Ψ) := by
  let J := vectorCurrent rep Ψ
  let K := axialCurrent rep Ψ
  have hJK0 : wedgeOne J K = 0 := by
    rw [wedgeOne_vectorCurrent_axialCurrent, hS, map_zero, smul_zero, smul_zero, sub_self]
  have hJK : minkowskiBilin J K = 0 := minkowskiBilin_vectorCurrent_axialCurrent rep Ψ
  have hi := congrArg (interiorProd K) hJK0
  rw [map_zero, interiorProd_wedgeOne, minkowskiBilin_comm K J, hJK, zero_smul, zero_sub,
    neg_eq_zero] at hi
  have hprod : minkowskiBilin K K * minkowskiBilin J J = 0 := by
    have hb := congrArg (minkowskiBilin J) hi
    rw [map_smul, smul_eq_mul, map_zero] at hb
    exact hb
  rw [axialCurrent_minkowskiBilin_self,
    show minkowskiBilin J J = -(scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2) by
      linarith [vectorCurrent_minkowskiBilin_self rep Ψ]] at hprod
  have hsum : scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2 = 0 := by
    have hsq0 : (scalarOmega1 rep Ψ ^ 2 + pseudoscalarOmega2 rep Ψ ^ 2) ^ 2 = 0 := by
      linarith
    exact sq_eq_zero_iff.mp hsq0
  have hΩ1 : scalarOmega1 rep Ψ = 0 :=
    sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (scalarOmega1 rep Ψ), sq_nonneg (pseudoscalarOmega2 rep Ψ)])
  have hΩ2 : pseudoscalarOmega2 rep Ψ = 0 :=
    sq_eq_zero_iff.mp (by
      linarith [sq_nonneg (scalarOmega1 rep Ψ), sq_nonneg (pseudoscalarOmega2 rep Ψ)])
  have hJJ : minkowskiBilin J J = 0 := by
    linarith [vectorCurrent_minkowskiBilin_self rep Ψ, hΩ1, hΩ2]
  have hKK : minkowskiBilin K K = 0 := by
    rw [axialCurrent_minkowskiBilin_self, hΩ1, hΩ2]; norm_num
  refine ⟨hΩ1, hΩ2, hJJ, hKK, hJK, ?_⟩
  by_cases hΨ : Ψ = 0
  · subst hΨ
    left
    have hJ0 : vectorCurrent rep 0 = 0 := (vectorCurrent_eq_zero_iff rep 0).mpr rfl
    rw [hJ0]; exact axialCurrent_zero rep
  · have hJne : J ≠ 0 := fun h ↦ hΨ ((vectorCurrent_eq_zero_iff rep Ψ).mp h)
    have hJtne : J.1 ≠ 0 := by
      intro ht
      apply hJne
      have hss : ∑ i : Fin 3, J.2 i ^ 2 = 0 := by
        have ha := hJJ
        rw [minkowskiBilin_apply, ht] at ha
        have hsq : ∑ i : Fin 3, J.2 i * J.2 i = ∑ i : Fin 3, J.2 i ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq (J.2 i)).symm
        linarith
      ext i
      · exact ht
      · exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          sq_nonneg _)).mp hss i (Finset.mem_univ i))
    have hJJ_lor : LinearMap.BilinForm.lorentzForm ℝ 3 J J = 0 := by
      have hm := hJJ
      rw [minkowskiBilin_def, LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at hm
      exact hm
    have hKK_lor : LinearMap.BilinForm.lorentzForm ℝ 3 K K = 0 := by
      have hm := hKK
      rw [minkowskiBilin_def, LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at hm
      exact hm
    have hJK_lor : LinearMap.BilinForm.lorentzForm ℝ 3 J K = 0 := by
      have hm := hJK
      rw [minkowskiBilin_def, LinearMap.neg_apply, LinearMap.neg_apply, neg_eq_zero] at hm
      exact hm
    obtain ⟨c, hc⟩ :=
      (LinearMap.BilinForm.hasHodgeIndexAt_lorentzForm ℝ 3).exists_smul_eq_of_isotropic
        (LinearMap.BilinForm.isSymm_lorentzForm ℝ 3) hJJ_lor hKK_lor hJK_lor hJne
    let A : DiracMatrix := -(1 : DiracMatrix) + (c : ℂ) • gamma5 rep
    have hAdef : A = -(1 : DiracMatrix) + (c : ℂ) • gamma5 rep := rfl
    have hZ : spinorOuterProd rep Ψ = cliffordVecCov rep J * A := by
      rw [spinorOuterProd_eq_cov, hΩ1, hΩ2, hS, show vectorCurrent rep Ψ = J from rfl,
        show axialCurrent rep Ψ = K from rfl, hc, map_smul, real_smul_diracMatrix, map_zero,
        smul_zero, Complex.ofReal_zero, zero_smul, mul_zero, zero_smul, zero_sub, add_zero,
        sub_zero, smul_mul_assoc, hAdef, Matrix.mul_add, Matrix.mul_neg, Matrix.mul_one,
        mul_smul_comm]
    have hAγ0 : A * rep.gamma 0 = rep.gamma 0 * (-(1 : DiracMatrix) - (c : ℂ) • gamma5 rep) := by
      rw [hAdef, Matrix.add_mul, Matrix.neg_mul, Matrix.one_mul, smul_mul_assoc, gamma5_mul_gamma,
        Matrix.mul_sub, Matrix.mul_neg, Matrix.mul_one, mul_smul_comm, smul_neg, ← sub_eq_add_neg]
    have hAcJ : (-(1 : DiracMatrix) - (c : ℂ) • gamma5 rep) * cliffordVecCov rep J =
        cliffordVecCov rep J * A := by
      rw [hAdef, Matrix.sub_mul, Matrix.neg_mul, Matrix.one_mul, smul_mul_assoc,
        gamma5_mul_cliffordVecCov, smul_neg, sub_neg_eq_add, Matrix.mul_add, Matrix.mul_neg,
        Matrix.mul_one, mul_smul_comm]
    have hγ0cJ : rep.gamma 0 * cliffordVecCov rep J =
        -(cliffordVecCov rep J * rep.gamma 0) + (-2 * (J.1 : ℂ)) • (1 : DiracMatrix) := by
      have hc0 := cliffordVecCov_basis rep 0
      rw [minkowskiBilin_basis] at hc0
      simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at hc0
      have hanti := cliffordVecCov_mul_add_mul rep (minkowskiBasis 0) J
      have hbil0 : minkowskiBilin J (minkowskiBasis 0) = -J.1 := by
        rw [minkowskiBilin_comm, minkowskiBilin_apply, minkowskiBasis_zero]
        simp
      rw [hc0, Matrix.neg_mul, Matrix.mul_neg, minkowskiBilin_comm, hbil0] at hanti
      have hneg := congrArg Neg.neg hanti
      rw [neg_add, neg_neg, neg_neg, ← neg_smul] at hneg
      calc rep.gamma 0 * cliffordVecCov rep J
          = (rep.gamma 0 * cliffordVecCov rep J + cliffordVecCov rep J * rep.gamma 0) -
              cliffordVecCov rep J * rep.gamma 0 := by abel
        _ = (-(-2 * (-J.1 : ℂ))) • (1 : DiracMatrix) -
              cliffordVecCov rep J * rep.gamma 0 := by
            rw [hneg]; simp only [Complex.ofReal_neg, neg_smul]
        _ = -(cliffordVecCov rep J * rep.gamma 0) + (-2 * (J.1 : ℂ)) • (1 : DiracMatrix) := by
            simp only [neg_mul, mul_neg, neg_neg, neg_smul, sub_eq_add_neg]; abel
    have hcJγ0cJ : cliffordVecCov rep J * rep.gamma 0 * cliffordVecCov rep J =
        (-2 * (J.1 : ℂ)) • cliffordVecCov rep J := by
      rw [Matrix.mul_assoc, hγ0cJ, Matrix.mul_add, Matrix.mul_neg, mul_smul_comm, Matrix.mul_one,
        ← Matrix.mul_assoc, cliffordVecCov_mul_self, hJJ, Complex.ofReal_zero, neg_zero,
        zero_smul, Matrix.zero_mul, neg_zero, zero_add]
    have hAA : A * A = (1 + (c : ℂ) ^ 2) • (1 : DiracMatrix) - (2 * (c : ℂ)) • gamma5 rep := by
      rw [hAdef]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul,
        Matrix.mul_one, gamma5_mul_self, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg]
      rw [show (c : ℂ) • (c : ℂ) • (1 : DiracMatrix) = ((c : ℂ) ^ 2) • (1 : DiracMatrix) by
        rw [smul_smul, sq]]
      rw [add_smul, one_smul, show (2 * (c : ℂ)) • gamma5 rep =
        (c : ℂ) • gamma5 rep + (c : ℂ) • gamma5 rep by rw [← add_smul]; congr 1; ring]
      abel
    have hLHS : ((spinorOuterProd rep Ψ * rep.gamma 0 * spinorOuterProd rep Ψ) *
        rep.gamma 0).trace = 16 * (J.1 : ℂ) ^ 2 := by
      have hJ0 : vectorCurrentComp rep Ψ 0 = J.1 := by
        rw [← minkowskiBasis_repr_zero J, vectorCurrent_repr]
      rw [spinorOuterProd_mul_gamma_mul_spinorOuterProd, smul_mul_assoc, Matrix.trace_smul,
        smul_eq_mul, trace_spinorOuterProd_mul, ← vectorCurrentComp_cast, hJ0]
      ring
    have hRHS : ((spinorOuterProd rep Ψ * rep.gamma 0 * spinorOuterProd rep Ψ) *
        rep.gamma 0).trace = 8 * (1 + (c : ℂ) ^ 2) * (J.1 : ℂ) ^ 2 := by
      have hprod : spinorOuterProd rep Ψ * rep.gamma 0 * spinorOuterProd rep Ψ =
          (-2 * (J.1 : ℂ)) • (cliffordVecCov rep J * (A * A)) := by
        calc spinorOuterProd rep Ψ * rep.gamma 0 * spinorOuterProd rep Ψ
            = (cliffordVecCov rep J * A) * rep.gamma 0 * (cliffordVecCov rep J * A) := by
              rw [hZ]
          _ = cliffordVecCov rep J * (A * rep.gamma 0) * (cliffordVecCov rep J * A) := by
              rw [Matrix.mul_assoc (cliffordVecCov rep J)]
          _ = cliffordVecCov rep J * (rep.gamma 0 * (-(1 : DiracMatrix) - (c : ℂ) • gamma5 rep)) *
                (cliffordVecCov rep J * A) := by
              rw [hAγ0]
          _ = cliffordVecCov rep J * rep.gamma 0 *
                ((-(1 : DiracMatrix) - (c : ℂ) • gamma5 rep) * cliffordVecCov rep J * A) := by
              simp only [Matrix.mul_assoc]
          _ = cliffordVecCov rep J * rep.gamma 0 * cliffordVecCov rep J * (A * A) := by
              rw [hAcJ]; simp only [Matrix.mul_assoc]
          _ = (-2 * (J.1 : ℂ)) • (cliffordVecCov rep J * (A * A)) := by
              rw [hcJγ0cJ, smul_mul_assoc]
      have htrJ0 : (cliffordVecCov rep J * rep.gamma 0).trace = -4 * (J.1 : ℂ) := by
        have hc0 := cliffordVecCov_basis rep 0
        rw [minkowskiBilin_basis] at hc0
        simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at hc0
        have hγ : rep.gamma 0 = -cliffordVecCov rep (minkowskiBasis 0) := by rw [hc0, neg_neg]
        have hbil0 : minkowskiBilin J (minkowskiBasis 0) = -J.1 := by
          rw [minkowskiBilin_comm, minkowskiBilin_apply, minkowskiBasis_zero]
          simp
        rw [hγ, Matrix.mul_neg, Matrix.trace_neg, trace_cliffordVecCov_mul_cliffordVecCov, hbil0]
        push_cast; ring
      have htrJ50 : (cliffordVecCov rep J * gamma5 rep * rep.gamma 0).trace = 0 := by
        have hc0 := cliffordVecCov_basis rep 0
        rw [minkowskiBilin_basis] at hc0
        simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] at hc0
        have hγ : rep.gamma 0 = -cliffordVecCov rep (minkowskiBasis 0) := by rw [hc0, neg_neg]
        rw [hγ, Matrix.mul_neg, Matrix.trace_neg, Matrix.mul_assoc,
          gamma5_mul_cliffordVecCov, Matrix.mul_neg, Matrix.trace_neg, neg_neg,
          ← Matrix.mul_assoc, trace_cliffordVecCov_mul_gamma5]
      rw [hprod, hAA, Matrix.mul_sub, mul_smul_comm, mul_smul_comm, Matrix.mul_one,
        smul_mul_assoc, Matrix.sub_mul, smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul,
        Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, htrJ0, htrJ50]
      ring
    have heqC := hLHS.symm.trans hRHS
    have hJtC : (J.1 : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hJtne)
    have hcancel : (8 * (1 + (c : ℂ) ^ 2) - 16) * (J.1 : ℂ) ^ 2 = 0 := by
      linear_combination heqC.symm
    have hcsqC : (c : ℂ) ^ 2 = 1 := by
      have h0 := (mul_eq_zero.mp hcancel).resolve_right hJtC
      linear_combination h0 / 8
    have hcsq : c ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact hcsqC)
    rcases sq_eq_one_iff.mp hcsq with rfl | rfl
    · left; change K = J; rw [hc, one_smul]
    · right; change K = -J; rw [hc, neg_one_smul]

end Papers.arxiv_2206_00639
