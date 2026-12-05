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

public import Papers.arxiv_2206_00639.MinkowskiSpace
public import TauCeti.LinearAlgebra.CliffordAlgebra.Dirac.ThreeOne
public import TauCeti.LinearAlgebra.Matrix.Pauli

import PaperLib.LinearAlgebra.ExteriorAlgebra.HodgeStar.BilinearExtension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dirac Spinors, Gamma Representations, Chirality, and Bilinear Covariants

This module formalizes four-component Dirac spinors `DiracSpinor`, abstract Clifford-algebraic
gamma representations `DiracGammaRep`, the Dirac (`diracGammaRep`) and Weyl (`weylGammaRep`)
representations, general frame gamma matrices (`frameGamma`), Derrick symmetric frames, the
chirality matrix `gamma5`, the Dirac adjoint `diracAdjoint`, and the five real bilinear covariants
`(Ω₁, J, S, K, Ω₂)` with their global `U(1)` phase invariance, following Dale–Herrero–
Morales-Lladosa (`arXiv:2206.00639v1`).

## Main declarations

- `DiracSpinor`, `DiracMatrix`, `DiracGammaRep`, `diracGammaRep`, `weylGammaRep`,
  `weylGammaRep_gamma`.
- `frameGamma`, `frameGamma_def`, `frameGamma_clifford_rel`, `exists_derrick_symmetric_frame`.
- `gamma5`, `gamma5_def`, `gamma5_mul_gamma`, `gamma5_mul_self`, `isHermitian_gamma5`,
  `gamma5_conjTranspose`, `gamma5_weylGammaRep`.
- `diracAdjoint`, `diracAdjoint_def`, `scalarOmega1`, `pseudoscalarOmega2`,
  `vectorCurrentComp`, `vectorCurrent`, `vectorCurrent_time_nonneg`, `vectorCurrent_eq_zero_iff`,
  `axialCurrentComp`, `axialCurrent`, `spinTwoFormComp`, `spinTwoForm`,
  `minkowskiBilin_exteriorPower_spinTwoForm_basis`.
- `scalarOmega1_smul_phase`, `pseudoscalarOmega2_smul_phase`, `vectorCurrent_smul_phase`,
  `axialCurrent_smul_phase`, `spinTwoForm_smul_phase`.

## Source correspondence

- `main.tex` (`\label{sec:2}`(i)–(ii), Footnotes 1–2).
-/

public section

namespace Papers.arxiv_2206_00639

open scoped Matrix ComplexConjugate
open exteriorPower

/-! ### 1. Dirac Spinor & Matrix Representations -/

/-- Four-component Dirac spinor `Ψ ∈ ℂ⁴` indexed by `Fin 2 ⊕ Fin 2`. -/
abbrev DiracSpinor : Type := Fin 2 ⊕ Fin 2 → ℂ

/-- Complex `4 × 4` Dirac matrix acting on `DiracSpinor`. -/
abbrev DiracMatrix : Type := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ

/-- Abstract representation of the Clifford algebra of signature `(-, +, +, +)` by `4 × 4`
complex matrices satisfying Dirac-conjugation compatibility `γ⁰ (γ^μ)ᴴ γ⁰ = γ^μ`. -/
@[ext]
structure DiracGammaRep where
  /-- The four Dirac gamma matrices `γ^0, γ^1, γ^2, γ^3`. -/
  gamma : Fin 4 → DiracMatrix
  /-- Clifford anticommutation relation `{γ^μ, γ^ν} = -2 g^{μν} I`. -/
  clifford_rel : ∀ μ ν : Fin 4,
    gamma μ * gamma ν + gamma ν * gamma μ =
      (if μ = ν then (if μ = 0 then (2 : ℂ) else -2) else 0) • (1 : DiracMatrix)
  /-- Hermiticity of `γ⁰`. -/
  gamma0_herm : (gamma 0).IsHermitian
  /-- Dirac adjoint relation `γ⁰ (γ^μ)ᴴ γ⁰ = γ^μ`. -/
  gamma0_adj : ∀ μ : Fin 4, gamma 0 * (gamma μ)ᴴ * gamma 0 = gamma μ

section GammaRepLemmas

variable (rep : DiracGammaRep)

/-- Clifford anticommutation expressed directly via `minkowskiBilin`. -/
theorem gamma_mul_add_gamma_mul (μ ν : Fin 4) :
    rep.gamma μ * rep.gamma ν + rep.gamma ν * rep.gamma μ =
      (-2 * (minkowskiBilin (minkowskiBasis μ) (minkowskiBasis ν) : ℂ)) •
        (1 : DiracMatrix) := by
  rw [rep.clifford_rel μ ν, minkowskiBilin_basis]
  congr 1; fin_cases μ <;> fin_cases ν <;> simp

/-- `(γ⁰)² = I`. -/
@[simp]
theorem gamma_sq_zero : rep.gamma 0 * rep.gamma 0 = 1 := by
  have h := rep.clifford_rel 0 0
  simp only [↓reduceIte] at h
  have h2 : (2 : ℂ) • (rep.gamma 0 * rep.gamma 0) = (2 : ℂ) • (1 : DiracMatrix) := by
    rw [two_smul, h]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- `(γ^k)² = -I` for spatial indices `k = 1, 2, 3`. -/
@[simp]
theorem gamma_sq_succ (k : Fin 3) : rep.gamma k.succ * rep.gamma k.succ = -1 := by
  have h := rep.clifford_rel k.succ k.succ
  simp only [↓reduceIte, Fin.succ_ne_zero] at h
  have h2 : (2 : ℂ) • (rep.gamma k.succ * rep.gamma k.succ) = (2 : ℂ) • (-1 : DiracMatrix) := by
    rw [two_smul, h, smul_neg, neg_smul]
  exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h2

/-- `(γ^μ)² = -g_{μμ} I` for any `μ : Fin 4`. -/
theorem gamma_sq (μ : Fin 4) :
    rep.gamma μ * rep.gamma μ =
      (-minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) : ℂ) • (1 : DiracMatrix) := by
  rw [minkowskiBilin_basis]
  fin_cases μ
  · simp
  · simpa using gamma_sq_succ rep 0
  · simpa using gamma_sq_succ rep 1
  · simpa using gamma_sq_succ rep 2

/-- Distinct gamma matrices anticommute: `γ^μ γ^ν = - γ^ν γ^μ` for `μ ≠ ν`. -/
theorem gamma_anticomm {μ ν : Fin 4} (h : μ ≠ ν) :
    rep.gamma μ * rep.gamma ν = -(rep.gamma ν * rep.gamma μ) := by
  have hrel := rep.clifford_rel μ ν
  simp only [h, ↓reduceIte, zero_smul] at hrel
  exact eq_neg_of_add_eq_zero_left hrel

/-- `(γ⁰)ᴴ = γ⁰`. -/
@[simp]
theorem gamma0_conjTranspose : (rep.gamma 0)ᴴ = rep.gamma 0 := rep.gamma0_herm.eq

/-- `(γ^μ)ᴴ = γ⁰ γ^μ γ⁰`. -/
theorem gamma_adj_conjTranspose (μ : Fin 4) :
    (rep.gamma μ)ᴴ = rep.gamma 0 * rep.gamma μ * rep.gamma 0 := by
  have h := congrArg (fun M ↦ rep.gamma 0 * M * rep.gamma 0) (rep.gamma0_adj μ)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, gamma_sq_zero, Matrix.one_mul,
    Matrix.mul_assoc, gamma_sq_zero, Matrix.mul_one] at h
  exact h

end GammaRepLemmas

/-- Standard Dirac representation (Footnote 2) built from `TauCeti.pauli`. -/
noncomputable def diracGammaRep : DiracGammaRep where
  gamma := Fin.cases (Matrix.fromBlocks 1 0 0 (-1)) fun k : Fin 3 ↦
    Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single k 1)) (-TauCeti.pauli (Pi.single k 1)) 0
  clifford_rel μ ν := by
    cases μ using Fin.cases with
    | zero =>
      cases ν using Fin.cases with
      | zero => simp [Matrix.fromBlocks_multiply, two_smul]
      | succ k => simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add,
          (Fin.succ_ne_zero k).symm]
    | succ j =>
      cases ν using Fin.cases with
      | zero => simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      | succ k =>
        simp only [Fin.cases_succ, Fin.succ_inj, Fin.succ_ne_zero, ↓reduceIte]
        have hmul :
            Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single j 1))
                (-TauCeti.pauli (Pi.single j 1)) 0 *
              Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single k 1))
                (-TauCeti.pauli (Pi.single k 1)) 0 +
            Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single k 1))
                (-TauCeti.pauli (Pi.single k 1)) 0 *
              Matrix.fromBlocks 0 (TauCeti.pauli (Pi.single j 1))
                (-TauCeti.pauli (Pi.single j 1)) 0 =
              Matrix.fromBlocks
                (-(TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single k 1) +
                  TauCeti.pauli (Pi.single k 1) * TauCeti.pauli (Pi.single j 1))) 0 0
                (-(TauCeti.pauli (Pi.single j 1) * TauCeti.pauli (Pi.single k 1) +
                  TauCeti.pauli (Pi.single k 1) * TauCeti.pauli (Pi.single j 1))) := by
          simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
            Matrix.mul_neg, Matrix.neg_mul, add_zero, zero_add, neg_zero,
            Matrix.fromBlocks_add, neg_add]
        rw [hmul, TauCeti.pauli_mul_pauli, TauCeti.pauli_mul_pauli,
          dotProduct_comm (Pi.single k (1 : ℝ)), ← cross_anticomm, map_neg, smul_neg]
        have hcancel : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
            -(A + -B + (A + B)) = -((2 : ℂ) • A) := fun A B ↦ by module
        have hdot : (Pi.single j (1 : ℝ) ⬝ᵥ Pi.single k (1 : ℝ)) =
            if j = k then (1 : ℝ) else 0 := by
          fin_cases j <;> fin_cases k <;> simp [dotProduct, Fin.sum_univ_three]
        rw [hcancel, hdot]
        split_ifs with hjk
        · subst hjk
          simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg, neg_smul]
        · simp
  gamma0_herm := by
    rw [Matrix.IsHermitian, Fin.cases_zero, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_zero, Matrix.conjTranspose_neg,
      Matrix.conjTranspose_one]
  gamma0_adj μ := by
    cases μ using Fin.cases with
    | zero => simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    | succ k =>
      have hp := (TauCeti.isHermitian_pauli (Pi.single k 1)).eq
      simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hp]

/-- Weyl (chiral) representation built directly from `TauCeti.diracGamma`. -/
noncomputable def weylGammaRep : DiracGammaRep where
  gamma := TauCeti.diracGamma
  clifford_rel μ ν := by
    rw [TauCeti.diracGamma_mul_add_mul_swap]; congr 1
    fin_cases μ <;> fin_cases ν <;>
      simp [TauCeti.realCliffordWeight_of_lt, TauCeti.realCliffordWeight_of_le]
  gamma0_herm := by
    rw [Matrix.IsHermitian, TauCeti.diracGamma_zero, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_one, Matrix.conjTranspose_zero]
  gamma0_adj μ := by
    fin_cases μ <;> dsimp <;> rw [TauCeti.diracGamma_zero]
    · simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
    all_goals
      first
      | rw [TauCeti.diracGamma_one]
      | rw [TauCeti.diracGamma_two]
      | rw [TauCeti.diracGamma_three]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
        simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]

/-- `weylGammaRep.gamma` is `TauCeti.diracGamma`. -/
@[simp]
theorem weylGammaRep_gamma : weylGammaRep.gamma = TauCeti.diracGamma := by rfl

/-- Gamma matrices for a vector frame `v : Fin 4 → MinkowskiVec` (Eq. `\label{algebra}`). -/
noncomputable def frameGamma (rep : DiracGammaRep) (v : Fin 4 → MinkowskiVec) (μ : Fin 4) :
    DiracMatrix :=
  ∑ α : Fin 4, (minkowskiBasis.repr (v μ) α : ℂ) • rep.gamma α

/-- Definitional unfolding of `frameGamma`. -/
theorem frameGamma_def (rep : DiracGammaRep) (v : Fin 4 → MinkowskiVec) (μ : Fin 4) :
    frameGamma rep v μ =
      ∑ α : Fin 4, (minkowskiBasis.repr (v μ) α : ℂ) • rep.gamma α := by rfl

/-- Coordinate expansion of `minkowskiBilin` in `minkowskiBasis`. -/
theorem minkowskiBilin_eq_sum_repr (u w : MinkowskiVec) :
    minkowskiBilin u w = ∑ α : Fin 4, ∑ β : Fin 4,
      minkowskiBasis.repr u α * minkowskiBasis.repr w β *
        minkowskiBilin (minkowskiBasis α) (minkowskiBasis β) := by
  conv_lhs => rw [← minkowskiBasis.sum_repr u, ← minkowskiBasis.sum_repr w]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Clifford anticommutation relations in a general frame `v`. -/
theorem frameGamma_clifford_rel (rep : DiracGammaRep) (v : Fin 4 → MinkowskiVec) (μ ν : Fin 4) :
    frameGamma rep v μ * frameGamma rep v ν + frameGamma rep v ν * frameGamma rep v μ =
      (-2 * (minkowskiBilin (v μ) (v ν) : ℂ)) • (1 : DiracMatrix) := by
  rw [frameGamma_def, frameGamma_def]
  simp only [Finset.sum_mul]; simp only [Finset.mul_sum, smul_mul_smul_comm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  trans ∑ α : Fin 4, ∑ β : Fin 4,
      ((minkowskiBasis.repr (v μ) α : ℂ) * (minkowskiBasis.repr (v ν) β : ℂ) *
        (-2 * (minkowskiBilin (minkowskiBasis α) (minkowskiBasis β) : ℂ))) •
        (1 : DiracMatrix)
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [mul_comm (minkowskiBasis.repr (v ν) β : ℂ), ← smul_add, gamma_mul_add_gamma_mul,
        smul_smul]
  · simp only [← Finset.sum_smul]; congr 1
    rw [minkowskiBilin_eq_sum_repr]; push_cast; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Existence of a Derrick symmetric space-time basis (Footnote 1). -/
theorem exists_derrick_symmetric_frame :
    ∃ v : Fin 4 → MinkowskiVec, LinearIndependent ℝ v ∧
      ∃ μ₀ ν₀ : ℝ, μ₀ ≠ ν₀ ∧ ∀ i j : Fin 4,
        minkowskiBilin (v i) (v j) = if i = j then μ₀ else ν₀ := by
  let v : Fin 4 → MinkowskiVec :=
    ![((1 : ℝ), ![1, 1, 1]), ((1 : ℝ), ![1, -1, -1]),
      ((1 : ℝ), ![-1, 1, -1]), ((1 : ℝ), ![-1, -1, 1])]
  refine ⟨v, Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_, 2, -2, by norm_num, fun i j ↦ ?_⟩
  · have h0 : c 0 + c 1 + c 2 + c 3 = 0 := by
      simpa [v, Fin.sum_univ_four] using congrArg Prod.fst hc
    have h1 : c 0 + c 1 - c 2 - c 3 = 0 := by
      simpa [v, Fin.sum_univ_four, sub_eq_add_neg] using
        congrArg (fun x : MinkowskiVec ↦ x.2 0) hc
    have h2 : c 0 - c 1 + c 2 - c 3 = 0 := by
      simpa [v, Fin.sum_univ_four, sub_eq_add_neg] using
        congrArg (fun x : MinkowskiVec ↦ x.2 1) hc
    have h3 : c 0 - c 1 - c 2 + c 3 = 0 := by
      simpa [v, Fin.sum_univ_four, sub_eq_add_neg] using
        congrArg (fun x : MinkowskiVec ↦ x.2 2) hc
    intro i; fin_cases i <;> simp <;> linarith
  · fin_cases i <;> fin_cases j <;> simp [v, Fin.sum_univ_three] <;> norm_num

/-! ### 2. Chirality `γ⁵`, Dirac Adjoint, and Bilinear Covariants -/

/-- Chirality matrix `γ⁵ = -i γ⁰ γ¹ γ² γ³`. -/
noncomputable def gamma5 (rep : DiracGammaRep) : DiracMatrix :=
  (-Complex.I) • (rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3)

/-- Definitional unfolding of `gamma5`. -/
theorem gamma5_def (rep : DiracGammaRep) :
    gamma5 rep = (-Complex.I) • (rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3) := by rfl

private lemma mul_gamma_left (rep : DiracGammaRep) {i j : Fin 4} (h : j ≠ i) (M : DiracMatrix) :
    rep.gamma j * (rep.gamma i * M) = -(rep.gamma i * (rep.gamma j * M)) := by
  rw [← Matrix.mul_assoc, gamma_anticomm rep h, Matrix.neg_mul, Matrix.mul_assoc]

private lemma mul_gamma_zero_left (rep : DiracGammaRep) (M : DiracMatrix) :
    rep.gamma 0 * (rep.gamma 0 * M) = M := by
  rw [← Matrix.mul_assoc, gamma_sq_zero, Matrix.one_mul]

private lemma gamma_sq_one_left (rep : DiracGammaRep) (M : DiracMatrix) :
    rep.gamma 1 * (rep.gamma 1 * M) = -M := by
  rw [← Matrix.mul_assoc, show rep.gamma 1 * rep.gamma 1 = -1 from gamma_sq_succ rep 0,
    Matrix.neg_mul, Matrix.one_mul]

private lemma gamma_sq_two_left (rep : DiracGammaRep) (M : DiracMatrix) :
    rep.gamma 2 * (rep.gamma 2 * M) = -M := by
  rw [← Matrix.mul_assoc, show rep.gamma 2 * rep.gamma 2 = -1 from gamma_sq_succ rep 1,
    Matrix.neg_mul, Matrix.one_mul]

private lemma gamma_sq_three_left (rep : DiracGammaRep) (M : DiracMatrix) :
    rep.gamma 3 * (rep.gamma 3 * M) = -M := by
  rw [← Matrix.mul_assoc, show rep.gamma 3 * rep.gamma 3 = -1 from gamma_sq_succ rep 2,
    Matrix.neg_mul, Matrix.one_mul]

private lemma gamma0123_mul_gamma (rep : DiracGammaRep) (μ : Fin 4) :
    rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3 * rep.gamma μ =
      -(rep.gamma μ * (rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3)) := by
  simp only [Matrix.mul_assoc]
  fin_cases μ <;> dsimp
  · rw [gamma_anticomm rep (by decide : (3 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg]
    rw [mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg, neg_neg]
    rw [mul_gamma_left rep (by decide : (1 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg]
  · rw [gamma_anticomm rep (by decide : (3 : Fin 4) ≠ 1)]; simp only [Matrix.mul_neg]
    rw [mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 1)]; simp only [Matrix.mul_neg, neg_neg]
    rw [gamma_sq_one_left]; simp only [Matrix.mul_neg]
    conv_rhs =>
      rw [mul_gamma_left rep (by decide : (1 : Fin 4) ≠ 0), gamma_sq_one_left]
      simp only [Matrix.mul_neg, neg_neg]
  · rw [gamma_anticomm rep (by decide : (3 : Fin 4) ≠ 2)]; simp only [Matrix.mul_neg]
    rw [gamma_sq_two_left]; simp only [Matrix.mul_neg, neg_neg]
    conv_rhs =>
      rw [mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg, neg_neg]
      rw [mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 1), gamma_sq_two_left]
      simp only [Matrix.mul_neg, neg_neg]
  · rw [show rep.gamma 3 * rep.gamma 3 = -1 from gamma_sq_succ rep 2]
    simp only [Matrix.mul_neg, Matrix.mul_one]
    conv_rhs =>
      rw [mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 0)]; simp only [Matrix.mul_neg, neg_neg]
      rw [mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 1)]; simp only [Matrix.mul_neg]
      rw [mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 2),
        show rep.gamma 3 * rep.gamma 3 = -1 from gamma_sq_succ rep 2]
      simp only [Matrix.mul_neg, Matrix.mul_one, neg_neg]

/-- `γ⁵` anticommutes with every `γ^μ`: `γ⁵ γ^μ = - γ^μ γ⁵`. -/
theorem gamma5_mul_gamma (rep : DiracGammaRep) (μ : Fin 4) :
    gamma5 rep * rep.gamma μ = -(rep.gamma μ * gamma5 rep) := by
  rw [gamma5_def, smul_mul_assoc, mul_smul_comm, ← smul_neg, gamma0123_mul_gamma]

/-- `(γ⁵)² = I`. -/
@[simp]
theorem gamma5_mul_self (rep : DiracGammaRep) : gamma5 rep * gamma5 rep = 1 := by
  have hprod : (rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3) *
      (rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3) = -1 := by
    calc (rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3) *
          (rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3)
        = ((rep.gamma 0 * rep.gamma 1 * rep.gamma 2 * rep.gamma 3 * rep.gamma 0) *
            rep.gamma 1) * rep.gamma 2 * rep.gamma 3 := by simp only [Matrix.mul_assoc]
      _ = -((rep.gamma 1 * (rep.gamma 2 * (rep.gamma 3 * rep.gamma 1))) *
            rep.gamma 2 * rep.gamma 3) := by
          rw [gamma0123_mul_gamma rep 0]
          simp only [Matrix.neg_mul, Matrix.mul_assoc, mul_gamma_zero_left]
      _ = -(-(rep.gamma 2 * rep.gamma 3) * rep.gamma 2 * rep.gamma 3) := by
          congr 3
          rw [gamma_anticomm rep (by decide : (3 : Fin 4) ≠ 1)]; simp only [Matrix.mul_neg]
          rw [mul_gamma_left rep (by decide : (2 : Fin 4) ≠ 1)]; simp only [Matrix.mul_neg, neg_neg]
          rw [gamma_sq_one_left]
      _ = -(-rep.gamma 3 * rep.gamma 3) := by
          congr 1; rw [Matrix.neg_mul, Matrix.mul_assoc,
            gamma_anticomm rep (by decide : (3 : Fin 4) ≠ 2)]
          simp only [Matrix.mul_neg, neg_neg]; rw [gamma_sq_two_left, Matrix.neg_mul]
      _ = -1 := by
          rw [Matrix.neg_mul, show rep.gamma 3 * rep.gamma 3 = -1 from gamma_sq_succ rep 2, neg_neg]
  rw [gamma5_def, smul_mul_smul_comm, hprod, neg_mul_neg, Complex.I_mul_I, smul_neg, neg_smul,
    neg_neg, one_smul]

/-- `(γ⁵)ᴴ = γ⁵`. -/
theorem isHermitian_gamma5 (rep : DiracGammaRep) : (gamma5 rep).IsHermitian := by
  rw [Matrix.IsHermitian, gamma5_def, Matrix.conjTranspose_smul, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg]
  simp only [Matrix.conjTranspose_mul, gamma_adj_conjTranspose, Matrix.mul_assoc,
    mul_gamma_zero_left, gamma_sq_zero, Matrix.one_mul, Matrix.mul_one]
  rw [gamma_anticomm rep (by decide : (2 : Fin 4) ≠ 1)]; simp only [Matrix.mul_neg]
  rw [mul_gamma_left rep (by decide : (3 : Fin 4) ≠ 1)]; simp only [Matrix.mul_neg, neg_neg]
  rw [gamma_anticomm rep (by decide : (3 : Fin 4) ≠ 2)]
  simp only [Matrix.mul_neg, ← Matrix.mul_assoc, smul_neg, neg_smul]

/-- `(γ⁵)ᴴ = γ⁵` as a `simp`-friendly equality. -/
@[simp]
theorem gamma5_conjTranspose (rep : DiracGammaRep) : (gamma5 rep)ᴴ = gamma5 rep :=
  (isHermitian_gamma5 rep).eq

/-- In the Weyl representation `weylGammaRep`, `gamma5` is `-TauCeti.diracChirality`. -/
theorem gamma5_weylGammaRep : gamma5 weylGammaRep = -TauCeti.diracChirality := by
  rw [gamma5_def, weylGammaRep_gamma, TauCeti.diracGamma_zero, TauCeti.diracGamma_one,
    TauCeti.diracGamma_two, TauCeti.diracGamma_three, TauCeti.diracChirality_eq]
  simp only [Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul, Matrix.fromBlocks_neg]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp

/-- Dirac adjoint spinor `\barΨ = Ψ† γ⁰`. -/
noncomputable def diracAdjoint (rep : DiracGammaRep) (Ψ : DiracSpinor) : DiracSpinor :=
  star Ψ ᵥ* rep.gamma 0

/-- Definitional unfolding of `diracAdjoint`. -/
theorem diracAdjoint_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    diracAdjoint rep Ψ = star Ψ ᵥ* rep.gamma 0 := by rfl

private lemma diracAdjoint_dotProduct_mulVec (rep : DiracGammaRep) (M : DiracMatrix)
    (Ψ : DiracSpinor) :
    diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ) = star Ψ ⬝ᵥ ((rep.gamma 0 * M) *ᵥ Ψ) := by
  rw [diracAdjoint_def, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]

private lemma im_star_dotProduct_mulVec_eq_zero {A : DiracMatrix} (hA : Aᴴ = A)
    (Ψ : DiracSpinor) : (star Ψ ⬝ᵥ (A *ᵥ Ψ)).im = 0 := by
  refine Complex.conj_eq_iff_im.mp ?_
  calc star (star Ψ ⬝ᵥ (A *ᵥ Ψ))
      = ∑ j, ∑ i, star (Ψ j) * Aᴴ j i * Ψ i := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul, star_star,
          Finset.mul_sum, Matrix.conjTranspose_apply, mul_assoc]
        rw [Finset.sum_comm]
    _ = star Ψ ⬝ᵥ (A *ᵥ Ψ) := by
        rw [hA]; simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc]

private lemma ofReal_re_eq_of_herm (rep : DiracGammaRep) {c : ℂ} {A : DiracMatrix}
    (hA : (c • (rep.gamma 0 * A))ᴴ = c • (rep.gamma 0 * A)) (Ψ : DiracSpinor) :
    ((c * (diracAdjoint rep Ψ ⬝ᵥ (A *ᵥ Ψ))).re : ℂ) =
      c * (diracAdjoint rep Ψ ⬝ᵥ (A *ᵥ Ψ)) := by
  refine Complex.ext rfl ?_
  have him : (c * (diracAdjoint rep Ψ ⬝ᵥ (A *ᵥ Ψ))).im = 0 := by
    rw [diracAdjoint_dotProduct_mulVec, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec]
    exact im_star_dotProduct_mulVec_eq_zero hA Ψ
  simp [him]

/-- Scalar bilinear covariant `Ω₁ = \barΨ Ψ` (Eq. `\label{bilinears}`). -/
noncomputable def scalarOmega1 (rep : DiracGammaRep) (Ψ : DiracSpinor) : ℝ :=
  (diracAdjoint rep Ψ ⬝ᵥ Ψ).re

/-- Definitional unfolding of `scalarOmega1`. -/
theorem scalarOmega1_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    scalarOmega1 rep Ψ = (diracAdjoint rep Ψ ⬝ᵥ Ψ).re := by rfl

/-- Complex cast of `scalarOmega1` recovers `\barΨ Ψ`. -/
@[simp]
theorem scalarOmega1_cast (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (scalarOmega1 rep Ψ : ℂ) = diracAdjoint rep Ψ ⬝ᵥ Ψ := by
  simpa [scalarOmega1_def] using
    ofReal_re_eq_of_herm rep (c := 1) (A := 1) (by simp [gamma0_conjTranspose]) Ψ

/-- Pseudoscalar bilinear covariant `Ω₂ = i \barΨ γ⁵ Ψ` (Eq. `\label{bilinears}`). -/
noncomputable def pseudoscalarOmega2 (rep : DiracGammaRep) (Ψ : DiracSpinor) : ℝ :=
  (Complex.I * (diracAdjoint rep Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ))).re

/-- Definitional unfolding of `pseudoscalarOmega2`. -/
theorem pseudoscalarOmega2_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    pseudoscalarOmega2 rep Ψ =
      (Complex.I * (diracAdjoint rep Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ))).re := by rfl

/-- Complex cast of `pseudoscalarOmega2` recovers `i \barΨ γ⁵ Ψ`. -/
@[simp]
theorem pseudoscalarOmega2_cast (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (pseudoscalarOmega2 rep Ψ : ℂ) = Complex.I * (diracAdjoint rep Ψ ⬝ᵥ (gamma5 rep *ᵥ Ψ)) := by
  refine ofReal_re_eq_of_herm rep ?_ Ψ
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.conjTranspose_mul,
    gamma5_conjTranspose, gamma0_conjTranspose, gamma5_mul_gamma, smul_neg, neg_smul, neg_neg]

/-- Component `J^μ = \barΨ γ^μ Ψ` of the vector current (Eq. `\label{bilinears}`). -/
noncomputable def vectorCurrentComp (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) : ℝ :=
  (diracAdjoint rep Ψ ⬝ᵥ (rep.gamma μ *ᵥ Ψ)).re

/-- Definitional unfolding of `vectorCurrentComp`. -/
theorem vectorCurrentComp_def (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) :
    vectorCurrentComp rep Ψ μ = (diracAdjoint rep Ψ ⬝ᵥ (rep.gamma μ *ᵥ Ψ)).re := by rfl

/-- Complex cast of `vectorCurrentComp` recovers `\barΨ γ^μ Ψ`. -/
@[simp]
theorem vectorCurrentComp_cast (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) :
    (vectorCurrentComp rep Ψ μ : ℂ) = diracAdjoint rep Ψ ⬝ᵥ (rep.gamma μ *ᵥ Ψ) := by
  simpa [vectorCurrentComp_def] using ofReal_re_eq_of_herm rep (c := 1) (A := rep.gamma μ) (by
    simp [gamma_adj_conjTranspose, Matrix.mul_assoc]) Ψ

/-- Vector current `J = ∑_μ J^μ e_μ` in `MinkowskiVec` (Eq. `\label{bilinears}`). -/
noncomputable def vectorCurrent (rep : DiracGammaRep) (Ψ : DiracSpinor) : MinkowskiVec :=
  ∑ μ : Fin 4, vectorCurrentComp rep Ψ μ • minkowskiBasis μ

/-- Definitional unfolding of `vectorCurrent`. -/
theorem vectorCurrent_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    vectorCurrent rep Ψ = ∑ μ : Fin 4, vectorCurrentComp rep Ψ μ • minkowskiBasis μ := by rfl

/-- Basis coordinates of `vectorCurrent` are `vectorCurrentComp`. -/
@[simp]
theorem vectorCurrent_repr (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) :
    minkowskiBasis.repr (vectorCurrent rep Ψ) μ = vectorCurrentComp rep Ψ μ := by
  rw [vectorCurrent_def, map_sum]; simp [Finsupp.single_apply]

/-- Time component `J⁰` equals `∑ a, (Ψ a).re ^ 2 + (Ψ a).im ^ 2`. -/
theorem vectorCurrent_time_eq (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    (vectorCurrent rep Ψ).1 = ∑ a : Fin 2 ⊕ Fin 2, ((Ψ a).re ^ 2 + (Ψ a).im ^ 2) := by
  have h0 : (vectorCurrent rep Ψ).1 = vectorCurrentComp rep Ψ 0 := by
    rw [← minkowskiBasis_repr_zero, vectorCurrent_repr]
  rw [h0, vectorCurrentComp_def, diracAdjoint_dotProduct_mulVec, gamma_sq_zero, Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- The vector current is future-directed causal (`J⁰ ≥ 0`). -/
theorem vectorCurrent_time_nonneg (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    0 ≤ (vectorCurrent rep Ψ).1 := by
  rw [vectorCurrent_time_eq]; exact Finset.sum_nonneg fun a _ ↦ by positivity

/-- `vectorCurrent rep Ψ = 0` if and only if `Ψ = 0`. -/
@[simp]
theorem vectorCurrent_eq_zero_iff (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    vectorCurrent rep Ψ = 0 ↔ Ψ = 0 := by
  constructor
  · intro hJ
    have ht : (vectorCurrent rep Ψ).1 = 0 := by rw [hJ]; rfl
    rw [vectorCurrent_time_eq] at ht; ext a
    have ha : (Ψ a).re ^ 2 + (Ψ a).im ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ by positivity)).mp ht a (Finset.mem_univ a)
    exact Complex.ext (sq_eq_zero_iff.mp (by linarith [sq_nonneg (Ψ a).re, sq_nonneg (Ψ a).im]))
      (sq_eq_zero_iff.mp (by linarith [sq_nonneg (Ψ a).re, sq_nonneg (Ψ a).im]))
  · rintro rfl; simp [vectorCurrent_def, vectorCurrentComp_def, diracAdjoint_def]

/-- Component `K^μ = \barΨ γ^μ γ⁵ Ψ` of the axial current (Eq. `\label{bilinears}`). -/
noncomputable def axialCurrentComp (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) : ℝ :=
  (diracAdjoint rep Ψ ⬝ᵥ ((rep.gamma μ * gamma5 rep) *ᵥ Ψ)).re

/-- Definitional unfolding of `axialCurrentComp`. -/
theorem axialCurrentComp_def (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) :
    axialCurrentComp rep Ψ μ =
      (diracAdjoint rep Ψ ⬝ᵥ ((rep.gamma μ * gamma5 rep) *ᵥ Ψ)).re := by rfl

/-- Complex cast of `axialCurrentComp` recovers `\barΨ γ^μ γ⁵ Ψ`. -/
@[simp]
theorem axialCurrentComp_cast (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) :
    (axialCurrentComp rep Ψ μ : ℂ) =
      diracAdjoint rep Ψ ⬝ᵥ ((rep.gamma μ * gamma5 rep) *ᵥ Ψ) := by
  simpa [axialCurrentComp_def] using
    ofReal_re_eq_of_herm rep (c := 1) (A := rep.gamma μ * gamma5 rep) (by
      rw [one_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, gamma5_conjTranspose,
        gamma_adj_conjTranspose, gamma0_conjTranspose]
      simp only [Matrix.mul_assoc, gamma_sq_zero, Matrix.mul_one]
      rw [← Matrix.mul_assoc (gamma5 rep), gamma5_mul_gamma, Matrix.neg_mul, Matrix.mul_assoc,
        gamma5_mul_gamma, Matrix.mul_neg, neg_neg]) Ψ

/-- Axial current `K = ∑_μ K^μ e_μ` in `MinkowskiVec` (Eq. `\label{bilinears}`). -/
noncomputable def axialCurrent (rep : DiracGammaRep) (Ψ : DiracSpinor) : MinkowskiVec :=
  ∑ μ : Fin 4, axialCurrentComp rep Ψ μ • minkowskiBasis μ

/-- Definitional unfolding of `axialCurrent`. -/
theorem axialCurrent_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    axialCurrent rep Ψ = ∑ μ : Fin 4, axialCurrentComp rep Ψ μ • minkowskiBasis μ := by rfl

/-- Basis coordinates of `axialCurrent` are `axialCurrentComp`. -/
@[simp]
theorem axialCurrent_repr (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) :
    minkowskiBasis.repr (axialCurrent rep Ψ) μ = axialCurrentComp rep Ψ μ := by
  rw [axialCurrent_def, map_sum]; simp [Finsupp.single_apply]

/-- Axial current vanishes on the zero spinor. -/
@[simp]
theorem axialCurrent_zero (rep : DiracGammaRep) : axialCurrent rep 0 = 0 := by
  simp [axialCurrent_def, axialCurrentComp_def, diracAdjoint_def]

/-- Component `S^{μν} = (i / 2) \barΨ (γ^μ γ^ν - γ^ν γ^μ) Ψ` of the spin 2-form. -/
noncomputable def spinTwoFormComp (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ ν : Fin 4) : ℝ :=
  ((Complex.I / 2) *
    (diracAdjoint rep Ψ ⬝ᵥ ((rep.gamma μ * rep.gamma ν - rep.gamma ν * rep.gamma μ) *ᵥ Ψ))).re

/-- Definitional unfolding of `spinTwoFormComp`. -/
theorem spinTwoFormComp_def (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ ν : Fin 4) :
    spinTwoFormComp rep Ψ μ ν = ((Complex.I / 2) * (diracAdjoint rep Ψ ⬝ᵥ
      ((rep.gamma μ * rep.gamma ν - rep.gamma ν * rep.gamma μ) *ᵥ Ψ))).re := by rfl

/-- Complex cast of `spinTwoFormComp` recovers `(i / 2) \barΨ (γ^μ γ^ν - γ^ν γ^μ) Ψ`. -/
@[simp]
theorem spinTwoFormComp_cast (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ ν : Fin 4) :
    (spinTwoFormComp rep Ψ μ ν : ℂ) = (Complex.I / 2) *
      (diracAdjoint rep Ψ ⬝ᵥ ((rep.gamma μ * rep.gamma ν - rep.gamma ν * rep.gamma μ) *ᵥ Ψ)) := by
  refine ofReal_re_eq_of_herm rep ?_ Ψ
  rw [Matrix.conjTranspose_smul, show star (Complex.I / 2) = -(Complex.I / 2) by simp [neg_div],
    Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, gamma0_conjTranspose, gamma_adj_conjTranspose,
    gamma_adj_conjTranspose]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, mul_gamma_zero_left, gamma_sq_zero,
    Matrix.mul_one]
  rw [← neg_sub (rep.gamma 0 * (rep.gamma μ * rep.gamma ν)), smul_neg, neg_smul, neg_neg]

/-- Antisymmetry `S^{νμ} = -S^{μν}` of `spinTwoFormComp`. -/
theorem spinTwoFormComp_skew (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ ν : Fin 4) :
    spinTwoFormComp rep Ψ ν μ = -spinTwoFormComp rep Ψ μ ν := by
  apply Complex.ofReal_injective; push_cast
  rw [spinTwoFormComp_cast, spinTwoFormComp_cast,
    show rep.gamma ν * rep.gamma μ - rep.gamma μ * rep.gamma ν =
      -(rep.gamma μ * rep.gamma ν - rep.gamma ν * rep.gamma μ) by abel,
    Matrix.neg_mulVec, dotProduct_neg, mul_neg]

/-- Diagonal vanishing `S^{μμ} = 0`. -/
@[simp]
theorem spinTwoFormComp_self (rep : DiracGammaRep) (Ψ : DiracSpinor) (μ : Fin 4) :
    spinTwoFormComp rep Ψ μ μ = 0 := by simp [spinTwoFormComp_def]

/-- Spin 2-form `S = (1 / 2) ∑_{μ, ν} S^{μν} e_μ ∧ e_ν` in `⋀[ℝ]^2 MinkowskiVec`. -/
noncomputable def spinTwoForm (rep : DiracGammaRep) (Ψ : DiracSpinor) : ⋀[ℝ]^2 MinkowskiVec :=
  (1 / 2 : ℝ) • ∑ μ : Fin 4, ∑ ν : Fin 4,
    spinTwoFormComp rep Ψ μ ν • wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)

/-- Definitional unfolding of `spinTwoForm`. -/
theorem spinTwoForm_def (rep : DiracGammaRep) (Ψ : DiracSpinor) :
    spinTwoForm rep Ψ = (1 / 2 : ℝ) • ∑ μ : Fin 4, ∑ ν : Fin 4,
      spinTwoFormComp rep Ψ μ ν • wedgeOne (minkowskiBasis μ) (minkowskiBasis ν) := by rfl

/-- Pairing `spinTwoForm` with `e_μ ∧ e_ν` lowers both indices: `S_{μν} = g_{μμ} g_{νν} S^{μν}`. -/
theorem minkowskiBilin_exteriorPower_spinTwoForm_basis (rep : DiracGammaRep) (Ψ : DiracSpinor)
    (μ ν : Fin 4) :
    minkowskiBilin.exteriorPower 2 (spinTwoForm rep Ψ)
        (wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)) =
      minkowskiBilin (minkowskiBasis μ) (minkowskiBasis μ) *
        minkowskiBilin (minkowskiBasis ν) (minkowskiBasis ν) *
        spinTwoFormComp rep Ψ μ ν := by
  rw [spinTwoForm_def, map_smul, LinearMap.smul_apply, smul_eq_mul, map_sum, LinearMap.sum_apply]
  have hpair : ∀ α β : Fin 4,
      minkowskiBilin.exteriorPower 2 (wedgeOne (minkowskiBasis α) (minkowskiBasis β))
          (wedgeOne (minkowskiBasis μ) (minkowskiBasis ν)) =
        minkowskiBilin (minkowskiBasis α) (minkowskiBasis μ) *
          minkowskiBilin (minkowskiBasis β) (minkowskiBasis ν) -
          minkowskiBilin (minkowskiBasis α) (minkowskiBasis ν) *
            minkowskiBilin (minkowskiBasis β) (minkowskiBasis μ) := fun α β ↦ by
    rw [wedgeOne_apply, wedgeOne_apply, LinearMap.BilinForm.exteriorPower_ιMulti_ιMulti,
      Matrix.det_fin_two]; rfl
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hpair,
    mul_sub, Finset.sum_sub_distrib, minkowskiBilin_basis]
  have h1 : ∀ x y : Fin 4,
      ∑ α : Fin 4, ∑ β : Fin 4, spinTwoFormComp rep Ψ α β *
        ((if α = x then (if α = 0 then (-1 : ℝ) else 1) else 0) *
          (if β = y then (if β = 0 then (-1 : ℝ) else 1) else 0)) =
      (if x = 0 then (-1 : ℝ) else 1) * (if y = 0 then (-1 : ℝ) else 1) *
        spinTwoFormComp rep Ψ x y := fun x y ↦ by
    rw [Finset.sum_eq_single x (fun α _ h ↦ by simp [h]) (by simp),
      Finset.sum_eq_single y (fun β _ h ↦ by simp [h]) (by simp)]
    simp only [↓reduceIte]; ring
  rw [h1 μ ν, h1 ν μ, spinTwoFormComp_skew rep Ψ μ ν]
  simp only [↓reduceIte]; ring

private lemma diracAdjoint_phase_dotProduct_mulVec (rep : DiracGammaRep) (M : DiracMatrix)
    (Ψ : DiracSpinor) (φ : ℝ) :
    diracAdjoint rep (Complex.exp (Complex.I * (φ : ℂ)) • Ψ) ⬝ᵥ
        (M *ᵥ (Complex.exp (Complex.I * (φ : ℂ)) • Ψ)) =
      diracAdjoint rep Ψ ⬝ᵥ (M *ᵥ Ψ) := by
  have hstar : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp
  have hprod : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ) = 0 by ring,
      Complex.exp_zero]
  rw [diracAdjoint_def, diracAdjoint_def]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMul, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, hstar]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc (∑ i, star (Ψ i) * Complex.exp (-Complex.I * (φ : ℂ)) * rep.gamma 0 i a) *
        ∑ x, M a x * (Complex.exp (Complex.I * (φ : ℂ)) * Ψ x)
      = (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) *
          ((∑ i, star (Ψ i) * rep.gamma 0 i a) * ∑ x, M a x * Ψ x) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (∑ i, star (Ψ i) * rep.gamma 0 i a) * ∑ x, M a x * Ψ x := by rw [hprod, one_mul]

/-- Global `U(1)` phase invariance of `scalarOmega1`. -/
@[simp]
theorem scalarOmega1_smul_phase (rep : DiracGammaRep) (Ψ : DiracSpinor) (φ : ℝ) :
    scalarOmega1 rep (Complex.exp (Complex.I * (φ : ℂ)) • Ψ) = scalarOmega1 rep Ψ := by
  simpa [scalarOmega1_def, Matrix.one_mulVec] using
    congrArg Complex.re (diracAdjoint_phase_dotProduct_mulVec rep 1 Ψ φ)

/-- Global `U(1)` phase invariance of `pseudoscalarOmega2`. -/
@[simp]
theorem pseudoscalarOmega2_smul_phase (rep : DiracGammaRep) (Ψ : DiracSpinor) (φ : ℝ) :
    pseudoscalarOmega2 rep (Complex.exp (Complex.I * (φ : ℂ)) • Ψ) =
      pseudoscalarOmega2 rep Ψ := by
  simp [pseudoscalarOmega2_def, diracAdjoint_phase_dotProduct_mulVec]

/-- Global `U(1)` phase invariance of `vectorCurrent`. -/
@[simp]
theorem vectorCurrent_smul_phase (rep : DiracGammaRep) (Ψ : DiracSpinor) (φ : ℝ) :
    vectorCurrent rep (Complex.exp (Complex.I * (φ : ℂ)) • Ψ) = vectorCurrent rep Ψ := by
  simp [vectorCurrent_def, vectorCurrentComp_def, diracAdjoint_phase_dotProduct_mulVec]

/-- Global `U(1)` phase invariance of `axialCurrent`. -/
@[simp]
theorem axialCurrent_smul_phase (rep : DiracGammaRep) (Ψ : DiracSpinor) (φ : ℝ) :
    axialCurrent rep (Complex.exp (Complex.I * (φ : ℂ)) • Ψ) = axialCurrent rep Ψ := by
  simp [axialCurrent_def, axialCurrentComp_def, diracAdjoint_phase_dotProduct_mulVec]

/-- Global `U(1)` phase invariance of `spinTwoForm`. -/
@[simp]
theorem spinTwoForm_smul_phase (rep : DiracGammaRep) (Ψ : DiracSpinor) (φ : ℝ) :
    spinTwoForm rep (Complex.exp (Complex.I * (φ : ℂ)) • Ψ) = spinTwoForm rep Ψ := by
  simp [spinTwoForm_def, spinTwoFormComp_def, diracAdjoint_phase_dotProduct_mulVec]

end Papers.arxiv_2206_00639
