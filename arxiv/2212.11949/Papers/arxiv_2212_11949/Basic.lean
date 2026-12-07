module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DOrthogonal
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Recurrence Sequences, Dual Functionals, and Null-Functional Representations

This module formalizes the foundational polynomial sequences, recurrence coefficients, dual
functional relations, 2-orthogonality, and null-functional representation definition from
Douak–Maroni (`arXiv:2212.11949`, Section 1 and Subsection 2.6) in Lean with standard axioms.

## Main declarations

* Sequence parameters and recurrence coefficients: `Papers.«arxiv-2212.11949».epsSign`,
  `Papers.«arxiv-2212.11949».deltaSeq`, `Papers.«arxiv-2212.11949».betaCoeff`,
  `Papers.«arxiv-2212.11949».alphaCoeff`, `Papers.«arxiv-2212.11949».gammaCoeff`,
  `Papers.«arxiv-2212.11949».tildeBetaCoeff`, `Papers.«arxiv-2212.11949».tildeAlphaCoeff`,
  `Papers.«arxiv-2212.11949».tildeGammaCoeff`, together with the pairwise interconnection lemmas
  `tildeBetaCoeff_eq`, `tildeAlphaCoeff_eq`, and `tildeGammaCoeff_eq`.
* Polynomial sequences `P` and `Q`: `Papers.«arxiv-2212.11949».polySeq`,
  `Papers.«arxiv-2212.11949».isMonicDegSeq_polySeq`, `Papers.«arxiv-2212.11949».derivPolySeq`,
  `Papers.«arxiv-2212.11949».isMonicDegSeq_derivPolySeq`, the differential-recurrence identity
  `polySeq_eq_derivPolySeq_sub`, and the third-order recurrence for `derivPolySeq`.
* Dual sequences and 2-orthogonality: `Papers.«arxiv-2212.11949».dualSeq`,
  `Papers.«arxiv-2212.11949».derivDualSeq`, `distributionalDeriv_derivDualSeq`,
  `leftMulFunctional_X_dualSeq`, `isDOrthogonal_polySeq`, and `isDOrthogonal_derivPolySeq`.
* Null-functional representations: `Papers.«arxiv-2212.11949».IsNullFunctionalRep`,
  `isNullFunctionalRep_iff_eval`, `not_isNullFunctionalRep_zero`,
  `Papers.«arxiv-2212.11949».stieltjesNullFn`, and `isNullFunctionalRep_stieltjesNullFn`.

## Source correspondence

* `main.tex`:
  * Section 1 (equations (1.1)–(1.14), lines 146–203): `polySeq`, `betaCoeff`, `alphaCoeff`,
    `gammaCoeff`, `derivPolySeq`, `tildeBetaCoeff`, `tildeAlphaCoeff`, `tildeGammaCoeff`,
    `tildeBetaCoeff_eq`, `tildeAlphaCoeff_eq`, `tildeGammaCoeff_eq`, `polySeq_eq_derivPolySeq_sub`,
    `derivPolySeq_zero`, `derivPolySeq_one`, `derivPolySeq_two`, `derivPolySeq_add_three`,
    `distributionalDeriv_derivDualSeq`, `leftMulFunctional_X_dualSeq`, and `isDOrthogonal_polySeq`.
  * Subsection 2.6 (equations (2.32)–(2.33), lines 376–388): `IsNullFunctionalRep`,
    `IsNullFunctionalRep.integral_eval_mul`, `isNullFunctionalRep_iff_eval`, and Stieltjes's
    explicit null-moment witness `stieltjesNullFn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Polynomial

/-! ### 1. Sequence Parameters and Recurrence Coefficients -/

section Parameters

variable {K : Type*} [CommRing K]

/-- Alternating sign sequence `(-1) ^ n` in `K`. -/
@[expose] def epsSign (n : ℕ) : K := (-1 : K) ^ n

/-- Definitional unfolding of `epsSign`. -/
theorem epsSign_def (n : ℕ) : epsSign (K := K) n = (-1 : K) ^ n := rfl

/-- Value of `epsSign` at `0`. -/
@[simp, grind =]
theorem epsSign_zero : epsSign (K := K) 0 = 1 := by simp [epsSign]

/-- Value of `epsSign` at `1`. -/
theorem epsSign_one : epsSign (K := K) 1 = -1 := by simp [epsSign]

/-- Step relation for `epsSign`: `ε_{n + 1} = -ε_n`. -/
@[simp, grind =]
theorem epsSign_succ (n : ℕ) : epsSign (K := K) (n + 1) = -epsSign n := by
  simp [epsSign, pow_succ]

/-- Periodicity of `epsSign`: `ε_{n + 2} = ε_n`. -/
theorem epsSign_add_two (n : ℕ) : epsSign (K := K) (n + 2) = epsSign n := by
  simp [epsSign, pow_add]

/-- Square of `epsSign`: `ε_n ^ 2 = 1`. -/
@[simp]
theorem epsSign_sq (n : ℕ) : epsSign (K := K) n ^ 2 = 1 := by
  simp [epsSign, ← pow_mul]

/-- Self-product of `epsSign`: `ε_n * ε_n = 1`. -/
@[simp]
theorem epsSign_mul_self (n : ℕ) : epsSign (K := K) n * epsSign n = 1 := by
  simpa [sq] using epsSign_sq (K := K) n

/-- Parity-alternating shift sequence `δ_n = s + r * ε_n`. -/
@[expose] def deltaSeq (r s : K) (n : ℕ) : K := s + r * epsSign n

/-- Definitional unfolding of `deltaSeq`. -/
theorem deltaSeq_def (r s : K) (n : ℕ) : deltaSeq r s n = s + r * epsSign n := rfl

/-- Value of `deltaSeq` at `0`: `δ_0 = s + r`. -/
@[simp, grind =]
theorem deltaSeq_zero (r s : K) : deltaSeq r s 0 = s + r := by
  simp [deltaSeq]

/-- Value of `deltaSeq` at `1`: `δ_1 = s - r`. -/
@[simp, grind =]
theorem deltaSeq_one (r s : K) : deltaSeq r s 1 = s - r := by
  simp [deltaSeq, sub_eq_add_neg]

/-- Periodicity of `deltaSeq`: `δ_{n + 2} = δ_n`. -/
@[simp]
theorem deltaSeq_add_two (r s : K) (n : ℕ) : deltaSeq r s (n + 2) = deltaSeq r s n := by
  simp [deltaSeq]

/-- Second recurrence coefficient sequence `α_k` (`0` at `k = 0`, and the shifted polynomial
formula at `k = n + 1`). -/
@[expose] def alphaCoeff (r s α₁ : K) : ℕ → K
  | 0 => 0
  | n + 1 => ((n : K) + 1) * ((r ^ 2 + s ^ 2) * (n : K) + (1 - epsSign n) * r * s + α₁)

/-- Value of `alphaCoeff` at `0`. -/
@[simp, grind =]
theorem alphaCoeff_zero (r s α₁ : K) : alphaCoeff r s α₁ 0 = 0 := rfl

/-- Value of `alphaCoeff` at `n + 1`. -/
@[simp, grind =]
theorem alphaCoeff_succ (r s α₁ : K) (n : ℕ) :
    alphaCoeff r s α₁ (n + 1) =
      ((n : K) + 1) * ((r ^ 2 + s ^ 2) * (n : K) + (1 - epsSign n) * r * s + α₁) := rfl

/-- Initial nontrivial value of `alphaCoeff`: `α_1 = α₁`. -/
theorem alphaCoeff_one (r s α₁ : K) : alphaCoeff r s α₁ 1 = α₁ := by
  simp

/-- Second recurrence coefficient sequence `tildeα_k` for the normalized derivative sequence. -/
@[expose] def tildeAlphaCoeff (r s α₁ : K) (k : ℕ) : K :=
  (k : K) * ((r ^ 2 + s ^ 2) * (k : K) + (1 - epsSign k) * r * s + α₁)

/-- Definitional unfolding of `tildeAlphaCoeff`. -/
theorem tildeAlphaCoeff_def (r s α₁ : K) (k : ℕ) :
    tildeAlphaCoeff r s α₁ k =
      (k : K) * ((r ^ 2 + s ^ 2) * (k : K) + (1 - epsSign k) * r * s + α₁) := rfl

/-- Value of `tildeAlphaCoeff` at `0`. -/
@[simp, grind =]
theorem tildeAlphaCoeff_zero (r s α₁ : K) : tildeAlphaCoeff r s α₁ 0 = 0 := by
  simp [tildeAlphaCoeff]

/-- Interconnection identity between `tildeAlphaCoeff` and `alphaCoeff`:
`(n + 1) * tildeα_n = n * α_{n + 1}` for all `n : ℕ`. -/
theorem tildeAlphaCoeff_eq (r s α₁ : K) (n : ℕ) :
    ((n : K) + 1) * tildeAlphaCoeff r s α₁ n = (n : K) * alphaCoeff r s α₁ (n + 1) := by
  simp only [tildeAlphaCoeff, alphaCoeff_succ]
  ring

end Parameters

section FieldCoefficients

variable {K : Type*} [Field K]

/-- First recurrence coefficient sequence `β_n`. -/
@[expose] def betaCoeff (r s β₀ : K) (n : ℕ) : K :=
  (epsSign n * r - 2 * s) * (n : K) - (2 : K)⁻¹ * (1 - epsSign n) * r + β₀

/-- Definitional unfolding of `betaCoeff`. -/
theorem betaCoeff_def (r s β₀ : K) (n : ℕ) :
    betaCoeff r s β₀ n =
      (epsSign n * r - 2 * s) * (n : K) - (2 : K)⁻¹ * (1 - epsSign n) * r + β₀ := rfl

/-- Value of `betaCoeff` at `0`: `β_0 = β₀`. -/
@[simp, grind =]
theorem betaCoeff_zero (r s β₀ : K) : betaCoeff r s β₀ 0 = β₀ := by
  simp [betaCoeff]

/-- Third recurrence coefficient sequence `γ_k` (`0` at `k = 0`, and the explicit cubic-degree
formula at `k = n + 1`). -/
@[expose] def gammaCoeff (r s α₁ γ : K) : ℕ → K
  | 0 => 0
  | n + 1 =>
    ((n : K) + 2) * ((n : K) + 1) *
      (epsSign n * (r - epsSign n * s) ^ 2 * r * (n : K) -
        (2 : K)⁻¹ * (1 - epsSign n) * ((r + s) ^ 2 + 2 * α₁) * r + γ)

/-- Value of `gammaCoeff` at `0`. -/
@[simp, grind =]
theorem gammaCoeff_zero (r s α₁ γ : K) : gammaCoeff r s α₁ γ 0 = 0 := rfl

/-- Value of `gammaCoeff` at `n + 1`. -/
@[simp, grind =]
theorem gammaCoeff_succ (r s α₁ γ : K) (n : ℕ) :
    gammaCoeff r s α₁ γ (n + 1) =
      ((n : K) + 2) * ((n : K) + 1) *
        (epsSign n * (r - epsSign n * s) ^ 2 * r * (n : K) -
          (2 : K)⁻¹ * (1 - epsSign n) * ((r + s) ^ 2 + 2 * α₁) * r + γ) := rfl

/-- Initial nontrivial value of `gammaCoeff`: `γ_1 = 2 * γ`. -/
theorem gammaCoeff_one (r s α₁ γ : K) : gammaCoeff r s α₁ γ 1 = 2 * γ := by
  simp

/-- First recurrence coefficient sequence `tildeβ_n` for the normalized derivative sequence. -/
@[expose] def tildeBetaCoeff (r s β₀ : K) (n : ℕ) : K :=
  -(epsSign n * r + 2 * s) * (n : K) - (2 : K)⁻¹ * (1 + epsSign n) * r - s + β₀

/-- Definitional unfolding of `tildeBetaCoeff`. -/
theorem tildeBetaCoeff_def (r s β₀ : K) (n : ℕ) :
    tildeBetaCoeff r s β₀ n =
      -(epsSign n * r + 2 * s) * (n : K) - (2 : K)⁻¹ * (1 + epsSign n) * r - s + β₀ := rfl

/-- Third recurrence coefficient sequence `tildeγ_k` for the normalized derivative sequence. -/
@[expose] def tildeGammaCoeff (r s α₁ γ : K) (k : ℕ) : K :=
  ((k : K) + 1) * (k : K) *
    (epsSign k * (r - epsSign k * s) ^ 2 * r * (k : K) -
      (2 : K)⁻¹ * (1 - epsSign k) * ((r + s) ^ 2 + 2 * α₁) * r + γ)

/-- Definitional unfolding of `tildeGammaCoeff`. -/
theorem tildeGammaCoeff_def (r s α₁ γ : K) (k : ℕ) :
    tildeGammaCoeff r s α₁ γ k =
      ((k : K) + 1) * (k : K) *
        (epsSign k * (r - epsSign k * s) ^ 2 * r * (k : K) -
          (2 : K)⁻¹ * (1 - epsSign k) * ((r + s) ^ 2 + 2 * α₁) * r + γ) := rfl

/-- Value of `tildeGammaCoeff` at `0`. -/
@[simp, grind =]
theorem tildeGammaCoeff_zero (r s α₁ γ : K) : tildeGammaCoeff r s α₁ γ 0 = 0 := by
  simp [tildeGammaCoeff]

/-- Interconnection identity between `tildeBetaCoeff` and `betaCoeff`:
`tildeβ_n = β_{n + 1} + δ_n`. -/
theorem tildeBetaCoeff_eq (r s β₀ : K) (n : ℕ) :
    tildeBetaCoeff r s β₀ n = betaCoeff r s β₀ (n + 1) + deltaSeq r s n := by
  simp only [tildeBetaCoeff, betaCoeff, deltaSeq, Nat.cast_add, Nat.cast_one, epsSign_succ]
  ring

/-- Interconnection identity between `tildeGammaCoeff` and `gammaCoeff`:
`(n + 2) * tildeγ_n = n * γ_{n + 1}` for all `n : ℕ`. -/
theorem tildeGammaCoeff_eq (r s α₁ γ : K) (n : ℕ) :
    ((n : K) + 2) * tildeGammaCoeff r s α₁ γ n = (n : K) * gammaCoeff r s α₁ γ (n + 1) := by
  simp only [tildeGammaCoeff, gammaCoeff_succ]
  ring

/-- Difference between `tildeAlphaCoeff (n + 2)` and `alphaCoeff (n + 2)` equals
`(n + 2) * δ_{n + 1} ^ 2`. -/
private theorem tildeAlphaCoeff_eq_add_deltaSeq_sq (r s α₁ : K) (n : ℕ) :
    tildeAlphaCoeff r s α₁ (n + 2) =
      alphaCoeff r s α₁ (n + 2) + ((n : K) + 2) * deltaSeq r s (n + 1) ^ 2 := by
  have he := epsSign_sq (K := K) n
  simp only [tildeAlphaCoeff, alphaCoeff_succ, deltaSeq, Nat.cast_add, Nat.cast_ofNat,
    Nat.cast_one, epsSign_add_two, epsSign_succ]
  ring_nf
  rw [he]
  ring

end FieldCoefficients

section CharZeroCoefficients

variable {K : Type*} [Field K] [CharZero K]

private theorem two_inv_mul_two : (2 : K)⁻¹ * 2 = 1 :=
  inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0)

/-- Transition identity relating `tildeBetaCoeff` and `betaCoeff` along `deltaSeq`. -/
private theorem tildeBetaCoeff_add_succ_mul_deltaSeq (r s β₀ : K) (n : ℕ) :
    tildeBetaCoeff r s β₀ n + ((n : K) + 1) * deltaSeq r s (n + 2) =
      betaCoeff r s β₀ n + (n : K) * deltaSeq r s (n + 1) := by
  simp only [tildeBetaCoeff, betaCoeff, deltaSeq, epsSign_add_two, epsSign_succ]
  linear_combination -(epsSign n * r * (two_inv_mul_two (K := K)))

/-- Transition identity relating `tildeGammaCoeff (n + 1)` and `gammaCoeff (n + 1)` via
`alphaCoeff (n + 2)` and the parity jump `δ_{n + 2} - δ_{n + 1}`. -/
private theorem tildeGammaCoeff_sub_gammaCoeff (r s α₁ γ : K) (n : ℕ) :
    tildeGammaCoeff r s α₁ γ (n + 1) =
      gammaCoeff r s α₁ γ (n + 1) -
        ((n : K) + 1) * alphaCoeff r s α₁ (n + 2) *
          (deltaSeq r s (n + 2) - deltaSeq r s (n + 1)) := by
  have he := epsSign_sq (K := K) n
  have h3 : epsSign (K := K) n ^ 3 = epsSign n := by
    rw [pow_succ, he, one_mul]
  simp only [tildeGammaCoeff, gammaCoeff_succ, alphaCoeff_succ, deltaSeq, Nat.cast_add,
    Nat.cast_one, epsSign_add_two, epsSign_succ]
  field_simp [two_ne_zero (α := K)]
  ring_nf
  rw [h3]
  ring

end CharZeroCoefficients

/-! ### 2. Generic Third-Order Recurrence Infrastructure -/

section ThirdOrderGeneric

variable {K : Type*} [CommRing K]

private def IsThirdOrderRecSeq (R : ℕ → K[X]) (b a c : ℕ → K) : Prop :=
  R 0 = 1 ∧ R 1 = X - C (b 0) ∧ R 2 = (X - C (b 1)) * R 1 - C (a 1) ∧
    ∀ n : ℕ, R (n + 3) =
      (X - C (b (n + 2))) * R (n + 2) - C (a (n + 2)) * R (n + 1) - C (c (n + 1)) * R n

private theorem degree_C_mul_poly_le (a : K) (p : K[X]) : (C a * p).degree ≤ p.degree := by
  refine (degree_mul_le (C a) p).trans ?_
  calc (C a).degree + p.degree ≤ 0 + p.degree := add_le_add degree_C_le le_rfl
    _ = p.degree := zero_add p.degree

private theorem isMonicDegSeq_of_thirdOrder [Nontrivial K] {R : ℕ → K[X]} {b a c : ℕ → K}
    (hR : IsThirdOrderRecSeq R b a c) : IsMonicDegSeq R := by
  rcases hR with ⟨h0, h1, h2, hrec⟩
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 =>
      rw [h0]
      exact ⟨monic_one, natDegree_one⟩
    | 1 =>
      rw [h1]
      exact ⟨monic_X_sub_C (b 0), natDegree_X_sub_C (b 0)⟩
    | 2 =>
      rw [h2]
      have ih1 := ih 1 (by decide)
      have hm : ((X - C (b 1)) * R 1).Monic := (monic_X_sub_C (b 1)).mul ih1.1
      have hdeg : ((X - C (b 1)) * R 1).natDegree = 2 := by
        rw [(monic_X_sub_C (b 1)).natDegree_mul' ih1.1.ne_zero, natDegree_X_sub_C, ih1.2]
      have hlt : (C (a 1)).degree < ((X - C (b 1)) * R 1).degree := by
        rw [degree_eq_natDegree hm.ne_zero, hdeg]
        exact degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by decide))
      refine ⟨hm.sub_of_left hlt, ?_⟩
      rw [natDegree_sub_eq_left_of_natDegree_lt ((natDegree_C (a 1)).symm ▸ (by omega : 0 < _)),
        hdeg]
    | m + 3 =>
      rw [hrec m]
      have ih2 := ih (m + 2) (by omega)
      have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hm : ((X - C (b (m + 2))) * R (m + 2)).Monic :=
        (monic_X_sub_C (b (m + 2))).mul ih2.1
      have hdeg : ((X - C (b (m + 2))) * R (m + 2)).natDegree = m + 3 := by
        rw [(monic_X_sub_C (b (m + 2))).natDegree_mul' ih2.1.ne_zero, natDegree_X_sub_C, ih2.2]
        ring
      have hdeg_bot : ((X - C (b (m + 2))) * R (m + 2)).degree = ((m + 3 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree hm.ne_zero, hdeg]
      have hlt1 : (C (a (m + 2)) * R (m + 1)).degree < ((m + 3 : ℕ) : WithBot ℕ) :=
        (degree_C_mul_poly_le _ _).trans_lt
          (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by rw [ih1.2]; omega)))
      have hlt0 : (C (c (m + 1)) * R m).degree < ((m + 3 : ℕ) : WithBot ℕ) :=
        (degree_C_mul_poly_le _ _).trans_lt
          (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by rw [ih0.2]; omega)))
      have hsub1 : ((X - C (b (m + 2))) * R (m + 2) - C (a (m + 2)) * R (m + 1)).Monic :=
        hm.sub_of_left (hdeg_bot.symm ▸ hlt1)
      have hdeg1 :
          ((X - C (b (m + 2))) * R (m + 2) - C (a (m + 2)) * R (m + 1)).degree =
            ((m + 3 : ℕ) : WithBot ℕ) :=
        (degree_sub_eq_left_of_degree_lt (hdeg_bot.symm ▸ hlt1)).trans hdeg_bot
      refine ⟨hsub1.sub_of_left (hdeg1.symm ▸ hlt0), ?_⟩
      exact natDegree_eq_of_degree_eq_some
        ((degree_sub_eq_left_of_degree_lt (hdeg1.symm ▸ hlt0)).trans hdeg1)

private theorem leftMulFunctional_X_of_thirdOrder [Nontrivial K] {R : ℕ → K[X]} {b a c : ℕ → K}
    (hR : IsThirdOrderRecSeq R b a c) {w : ℕ → (K[X] →ₗ[K] K)} (hw : IsDualSeq R w) (n : ℕ) :
    leftMulFunctional X (w n) =
      (if n = 0 then 0 else w (n - 1)) +
        b n • w n + a (n + 1) • w (n + 1) + c (n + 1) • w (n + 2) := by
  have hmon := isMonicDegSeq_of_thirdOrder hR
  have hwm : ∀ j m : ℕ, w j (R m) = if j = m then 1 else 0 := hw
  rcases hR with ⟨h0, h1, h2, hrec⟩
  refine linearMap_ext_of_isMonicDegSeq hmon fun m ↦ ?_
  rw [leftMulFunctional_apply]
  match m with
  | 0 =>
    have hX0 : X * R 0 = R 1 + C (b 0) * R 0 := by rw [h0, h1]; ring
    rw [hX0, map_add, ← smul_eq_C_mul, map_smul, smul_eq_mul]
    cases n <;> simp [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hwm]
  | 1 =>
    have hX1 : X * R 1 = R 2 + C (b 1) * R 1 + C (a 1) * R 0 := by rw [h2, h0]; ring
    rw [hX1, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
    rcases n with _ | _ | k <;> simp [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hwm]
  | k + 2 =>
    have hXk : X * R (k + 2) =
        R (k + 3) + C (b (k + 2)) * R (k + 2) + C (a (k + 2)) * R (k + 1) +
          C (c (k + 1)) * R k := by
      rw [hrec k]; ring
    rw [hXk, map_add, map_add, map_add, ← smul_eq_C_mul, ← smul_eq_C_mul, ← smul_eq_C_mul,
      map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hwm]
    have h1' : (if n = 0 then (0 : K[X] →ₗ[K] K) else w (n - 1)) (R (k + 2)) =
        if n = k + 3 then 1 else 0 := by
      cases n <;> simp [hwm]
    have h2' : b (k + 2) * (if n = k + 2 then (1 : K) else 0) =
        b n * if n = k + 2 then 1 else 0 := by
      split_ifs with h <;> simp [h]
    have h3' : a (k + 2) * (if n = k + 1 then (1 : K) else 0) =
        a (n + 1) * if n + 1 = k + 2 then 1 else 0 := by
      have : (n = k + 1) ↔ (n + 1 = k + 2) := by omega
      split_ifs with h1' h2' <;> simp_all
    have h4' : c (k + 1) * (if n = k then (1 : K) else 0) =
        c (n + 1) * if n + 2 = k + 2 then 1 else 0 := by
      have : (n = k) ↔ (n + 2 = k + 2) := by omega
      split_ifs with h1' h2' <;> simp_all
    rw [h1', h2', h3', h4']

private theorem dual_X_pow_mul_of_thirdOrder [Nontrivial K] {R : ℕ → K[X]} {b a c : ℕ → K}
    (hR : IsThirdOrderRecSeq R b a c) {w : ℕ → (K[X] →ₗ[K] K)} (hw : IsDualSeq R w) (m : ℕ) :
    (∀ k n : ℕ, 2 * m + k < n → w k (X ^ m * R n) = 0) ∧
      ∀ k : ℕ, w k (X ^ m * R (2 * m + k)) = ∏ j ∈ Finset.range m, c (k + 2 * j + 1) := by
  induction m with
  | zero =>
    refine ⟨fun k n hkn ↦ ?_, fun k ↦ ?_⟩
    · simpa using hw.apply_ne (show k ≠ n by omega)
    · simpa using hw.apply_self k
  | succ m ih =>
    have hstep : ∀ k n : ℕ, w k (X ^ (m + 1) * R n) =
        (if k = 0 then 0 else w (k - 1) (X ^ m * R n)) +
          b k * w k (X ^ m * R n) +
          a (k + 1) * w (k + 1) (X ^ m * R n) +
          c (k + 1) * w (k + 2) (X ^ m * R n) := fun k n ↦ by
      rw [pow_succ', mul_assoc, ← leftMulFunctional_apply,
        leftMulFunctional_X_of_thirdOrder hR hw k]
      cases k <;> simp [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
    refine ⟨fun k n hkn ↦ ?_, fun k ↦ ?_⟩
    · rw [hstep, ih.1 (k + 1) n (by omega), ih.1 (k + 2) n (by omega), ih.1 k n (by omega)]
      have h0 : (if k = 0 then (0 : K) else w (k - 1) (X ^ m * R n)) = 0 := by
        split_ifs with hk
        · rfl
        · exact ih.1 (k - 1) n (by omega)
      rw [h0]; ring
    · have heq : 2 * (m + 1) + k = 2 * m + (k + 2) := by omega
      rw [hstep, heq, ih.1 k _ (by omega), ih.1 (k + 1) _ (by omega), ← heq]
      have h0 : (if k = 0 then (0 : K) else w (k - 1) (X ^ m * R (2 * (m + 1) + k))) = 0 := by
        split_ifs with hk
        · rfl
        · exact ih.1 (k - 1) _ (by omega)
      rw [h0, heq, ih.2 (k + 2), Finset.prod_range_succ']
      simp only [mul_zero, add_zero, zero_add]
      rw [mul_comm (c (k + 1))]
      refine congrArg (· * c (k + 1)) (Finset.prod_congr rfl fun j _ ↦ ?_)
      ring_nf

private theorem isDOrthogonal_two_of_thirdOrder [NoZeroDivisors K] [Nontrivial K]
    {R : ℕ → K[X]} {b a c : ℕ → K} (hR : IsThirdOrderRecSeq R b a c)
    {w : ℕ → (K[X] →ₗ[K] K)} (hw : IsDualSeq R w) (hc : ∀ k : ℕ, 1 ≤ k → c k ≠ 0) :
    IsDOrthogonal 2 R ![w 0, w 1] := by
  rw [isDOrthogonal_iff_X_pow]
  refine ⟨by decide, isMonicDegSeq_of_thirdOrder hR, fun r m n hmn ↦ ?_, fun r n ↦ ?_⟩
  · fin_cases r
    · exact (dual_X_pow_mul_of_thirdOrder hR hw m).1 0 n (by simpa using hmn)
    · exact (dual_X_pow_mul_of_thirdOrder hR hw m).1 1 n (by simpa using hmn)
  · fin_cases r
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, add_zero]
      simpa using (show w 0 (X ^ n * R (2 * n + 0)) ≠ 0 by
        rw [(dual_X_pow_mul_of_thirdOrder hR hw n).2 0]
        exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc _ (by omega))
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [(dual_X_pow_mul_of_thirdOrder hR hw n).2 1]
      exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hc _ (by omega)

end ThirdOrderGeneric

/-! ### 3. Polynomial Sequence `P` and Normalized Derivative Sequence `Q` -/

section PolySeq

variable {K : Type*} [Field K]

/-- Monic 2-orthogonal polynomial sequence `P_n` defined by the explicit third-order
recurrence relation. -/
@[expose] def polySeq (r s β₀ α₁ γ : K) : ℕ → K[X]
  | 0 => 1
  | 1 => X - C β₀
  | 2 => (X - C (betaCoeff r s β₀ 1)) * polySeq r s β₀ α₁ γ 1 - C α₁
  | n + 3 =>
    (X - C (betaCoeff r s β₀ (n + 2))) * polySeq r s β₀ α₁ γ (n + 2) -
      C (alphaCoeff r s α₁ (n + 2)) * polySeq r s β₀ α₁ γ (n + 1) -
      C (gammaCoeff r s α₁ γ (n + 1)) * polySeq r s β₀ α₁ γ n

/-- Degree-zero value of `polySeq`: `P_0 = 1`. -/
@[simp, grind =]
theorem polySeq_zero (r s β₀ α₁ γ : K) : polySeq r s β₀ α₁ γ 0 = 1 := rfl

/-- Degree-one value of `polySeq`: `P_1 = X - β_0`. -/
@[simp, grind =]
theorem polySeq_one (r s β₀ α₁ γ : K) : polySeq r s β₀ α₁ γ 1 = X - C β₀ := rfl

/-- Degree-two value of `polySeq`: `P_2 = (X - β_1) P_1 - α_1`. -/
@[simp, grind =]
theorem polySeq_two (r s β₀ α₁ γ : K) :
    polySeq r s β₀ α₁ γ 2 =
      (X - C (betaCoeff r s β₀ 1)) * polySeq r s β₀ α₁ γ 1 - C α₁ := rfl

/-- Third-order recurrence for `polySeq`:
`P_{n + 3} = (X - β_{n + 2}) P_{n + 2} - α_{n + 2} P_{n + 1} - γ_{n + 1} P_n`. -/
@[simp, grind =]
theorem polySeq_add_three (r s β₀ α₁ γ : K) (n : ℕ) :
    polySeq r s β₀ α₁ γ (n + 3) =
      (X - C (betaCoeff r s β₀ (n + 2))) * polySeq r s β₀ α₁ γ (n + 2) -
        C (alphaCoeff r s α₁ (n + 2)) * polySeq r s β₀ α₁ γ (n + 1) -
        C (gammaCoeff r s α₁ γ (n + 1)) * polySeq r s β₀ α₁ γ n := rfl

private theorem isThirdOrderRecSeq_polySeq (r s β₀ α₁ γ : K) :
    IsThirdOrderRecSeq (polySeq r s β₀ α₁ γ)
      (betaCoeff r s β₀) (alphaCoeff r s α₁) (gammaCoeff r s α₁ γ) := by
  refine ⟨polySeq_zero r s β₀ α₁ γ, ?_, ?_, polySeq_add_three r s β₀ α₁ γ⟩
  · simp [polySeq_one]
  · simp [polySeq_two]

/-- `polySeq r s β₀ α₁ γ` is monic and degree-graded. -/
theorem isMonicDegSeq_polySeq (r s β₀ α₁ γ : K) :
    IsMonicDegSeq (polySeq r s β₀ α₁ γ) :=
  isMonicDegSeq_of_thirdOrder (isThirdOrderRecSeq_polySeq r s β₀ α₁ γ)

end PolySeq

section DerivPolySeq

variable {K : Type*} [Field K] [CharZero K]

/-- Normalized derivative polynomial sequence `Q_n = (n + 1)⁻¹ * P'_{n + 1}`. -/
@[expose] def derivPolySeq (r s β₀ α₁ γ : K) : ℕ → K[X] :=
  normalizedDerivSeq (polySeq r s β₀ α₁ γ)

/-- Definitional unfolding of `derivPolySeq`. -/
theorem derivPolySeq_def (r s β₀ α₁ γ : K) (n : ℕ) :
    derivPolySeq r s β₀ α₁ γ n = normalizedDerivSeq (polySeq r s β₀ α₁ γ) n := rfl

/-- `derivPolySeq r s β₀ α₁ γ` is monic and degree-graded. -/
theorem isMonicDegSeq_derivPolySeq (r s β₀ α₁ γ : K) :
    IsMonicDegSeq (derivPolySeq r s β₀ α₁ γ) :=
  (isMonicDegSeq_polySeq r s β₀ α₁ γ).normalizedDerivSeq

private theorem natCast_mul_derivPolySeq (r s β₀ α₁ γ : K) (n : ℕ) :
    ((n : K) + 1) • derivPolySeq r s β₀ α₁ γ n =
      derivative (polySeq r s β₀ α₁ γ (n + 1)) := by
  rw [derivPolySeq_def]
  exact natCast_add_one_smul_normalizedDerivSeq (polySeq r s β₀ α₁ γ) n

private theorem derivative_polySeq_eq (r s β₀ α₁ γ : K) (n : ℕ) :
    derivative (polySeq r s β₀ α₁ γ n) =
      (n : K) • if n = 0 then 0 else derivPolySeq r s β₀ α₁ γ (n - 1) := by
  cases n with
  | zero => simp [polySeq_zero]
  | succ k =>
    simpa [Nat.cast_add, Nat.cast_one] using (natCast_mul_derivPolySeq r s β₀ α₁ γ k).symm

/-- Simultaneous proof of the differential-recurrence identity relating `polySeq` and
`derivPolySeq`, together with the third-order recurrence for `derivPolySeq`. -/
private theorem polySeq_and_derivPolySeq_rec (r s β₀ α₁ γ : K) (n : ℕ) :
    let P := polySeq r s β₀ α₁ γ
    let Q := derivPolySeq r s β₀ α₁ γ
    let Qpred := fun k : ℕ ↦ if k = 0 then (0 : K[X]) else Q (k - 1)
    (P n = Q n - ((n : K) * deltaSeq r s (n + 1)) • Qpred n) ∧
      match n with
      | 0 => Q 0 = 1
      | 1 => Q 1 = X - C (tildeBetaCoeff r s β₀ 0)
      | 2 => Q 2 = (X - C (tildeBetaCoeff r s β₀ 1)) * Q 1 - C (tildeAlphaCoeff r s α₁ 1)
      | m + 3 => Q (m + 3) =
          (X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2) -
            C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
            C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m := by
  intro P Q Qpred
  have hdiff1 : ∀ k : ℕ, derivative (P k) = (k : K) • Qpred k :=
    fun k ↦ derivative_polySeq_eq r s β₀ α₁ γ k
  have hQ0 : Q 0 = 1 := by
    have h1 := natCast_mul_derivPolySeq r s β₀ α₁ γ 0
    simp only [CharP.cast_eq_zero, zero_add, one_smul, polySeq_one, derivative_sub,
      derivative_X, derivative_C, sub_zero] at h1
    exact h1
  have hQ1 : Q 1 = X - C (tildeBetaCoeff r s β₀ 0) := by
    have h2 := natCast_mul_derivPolySeq r s β₀ α₁ γ 1
    simp only [Nat.cast_one, one_add_one_eq_two, polySeq_two, polySeq_one, derivative_sub,
      derivative_mul, derivative_X, derivative_C, sub_zero, one_mul, mul_one] at h2
    have h2' : (2 : K) • Q 1 = (2 : K) • (X - C (tildeBetaCoeff r s β₀ 0)) := by
      have hc : (2 : K) * tildeBetaCoeff r s β₀ 0 = betaCoeff r s β₀ 1 + β₀ := by
        simp only [tildeBetaCoeff, betaCoeff, Nat.cast_zero, Nat.cast_one, epsSign_zero,
          epsSign_one]
        linear_combination -(2 * r * (two_inv_mul_two (K := K)))
      have h2k : (2 : K) • Q 1 = X - C β₀ + (X - C (betaCoeff r s β₀ 1)) := by
        simpa [Nat.cast_ofNat] using h2
      rw [h2k, smul_sub, smul_eq_C_mul, smul_eq_C_mul, ← C_mul, hc, map_add]
      simp only [map_ofNat]
      ring
    exact smul_right_injective K[X] (two_ne_zero : (2 : K) ≠ 0) h2'
  have hP1 : P 1 = Q 1 - (1 * deltaSeq r s 2) • Q 0 := by
    rw [hQ1, hQ0, smul_eq_C_mul, mul_one]
    change X - C β₀ = X - C (tildeBetaCoeff r s β₀ 0) - C (1 * deltaSeq r s 2)
    have hc : tildeBetaCoeff r s β₀ 0 + 1 * deltaSeq r s 2 = β₀ := by
      simpa using tildeBetaCoeff_add_succ_mul_deltaSeq r s β₀ 0
    conv_lhs => rw [← hc]
    rw [map_add]
    ring
  have hP2_step :
      P 2 = ((X - C (tildeBetaCoeff r s β₀ 1)) * Q 1 - C (tildeAlphaCoeff r s α₁ 1)) -
        ((2 : K) * deltaSeq r s 3) • Q 1 := by
    have hb1 : betaCoeff r s β₀ 1 = tildeBetaCoeff r s β₀ 0 - deltaSeq r s 0 := by
      rw [tildeBetaCoeff_eq]; ring
    have ha1 : tildeAlphaCoeff r s α₁ 1 = deltaSeq r s 0 ^ 2 + α₁ := by
      simp only [tildeAlphaCoeff, deltaSeq, Nat.cast_one, epsSign_one, epsSign_zero]
      ring
    have hb1' : tildeBetaCoeff r s β₀ 1 + (2 : K) * deltaSeq r s 3 =
        tildeBetaCoeff r s β₀ 0 := by
      have h1 := tildeBetaCoeff_add_succ_mul_deltaSeq r s β₀ 1
      have h2 : betaCoeff r s β₀ 1 + deltaSeq r s 2 = tildeBetaCoeff r s β₀ 0 := by
        rw [tildeBetaCoeff_eq, deltaSeq_add_two]
      rw [Nat.cast_one, show (1 : K) + 1 = 2 by ring] at h1
      rw [h1, ← h2]; ring
    have hP2 : P 2 = (X - C (betaCoeff r s β₀ 1)) * P 1 - C α₁ := polySeq_two r s β₀ α₁ γ
    have hP1' : P 1 = Q 1 - C (deltaSeq r s 0) := by
      rw [hP1, hQ0, smul_eq_C_mul, mul_one, one_mul, deltaSeq_add_two]
    rw [hP2, hP1', hb1, hQ1, ha1, ← hb1']
    simp only [smul_eq_C_mul, map_sub, map_add, map_pow]
    ring
  have hQ2 : Q 2 = (X - C (tildeBetaCoeff r s β₀ 1)) * Q 1 - C (tildeAlphaCoeff r s α₁ 1) := by
    have h3 := natCast_mul_derivPolySeq r s β₀ α₁ γ 2
    have hP3 : P 3 = (X - C (betaCoeff r s β₀ 2)) * P 2 -
        C (alphaCoeff r s α₁ 2) * P 1 - C (gammaCoeff r s α₁ γ 1) * P 0 :=
      polySeq_add_three r s β₀ α₁ γ 0
    have hd3 : derivative (P 3) =
        P 2 + (X - C (betaCoeff r s β₀ 2)) * ((2 : K) • Q 1) -
          C (alphaCoeff r s α₁ 2) * ((1 : K) • Q 0) := by
      rw [hP3, derivative_sub, derivative_sub, derivative_mul, derivative_mul, derivative_mul,
        derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, derivative_C, zero_mul,
        zero_add, derivative_C, zero_mul, zero_add, hdiff1 2, hdiff1 1, hdiff1 0]
      simp [Qpred]
    have h3' : (3 : K) • Q 2 =
        (3 : K) • ((X - C (tildeBetaCoeff r s β₀ 1)) * Q 1 - C (tildeAlphaCoeff r s α₁ 1)) := by
      have hcast3 : (3 : K) • Q 2 = derivative (P 3) := by
        rw [show (3 : K) = ((2 : ℕ) : K) + 1 by norm_num, h3]
      rw [hcast3, hd3, hP2_step, hQ0]
      have hb2 : betaCoeff r s β₀ 2 + deltaSeq r s 3 = tildeBetaCoeff r s β₀ 1 := by
        rw [tildeBetaCoeff_eq, show (3 : ℕ) = 1 + 2 by ring, deltaSeq_add_two]
      have ha2 : alphaCoeff r s α₁ 2 = 2 * tildeAlphaCoeff r s α₁ 1 := by
        have h := (tildeAlphaCoeff_eq r s α₁ 1).symm
        rw [Nat.cast_one] at h
        linear_combination h
      simp only [smul_eq_C_mul, mul_one]
      rw [ha2, ← hb2]
      simp only [map_add, map_mul, map_ofNat, map_one]
      ring
    exact smul_right_injective K[X] (by norm_num : (3 : K) ≠ 0) h3'
  have hP2 : P 2 = Q 2 - ((2 : K) * deltaSeq r s 3) • Q 1 := by
    rw [hP2_step, hQ2]
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => exact ⟨by simp [P, polySeq_zero, hQ0], hQ0⟩
    | 1 => exact ⟨by simpa [Qpred] using hP1, hQ1⟩
    | 2 => exact ⟨by simpa [Qpred] using hP2, hQ2⟩
    | m + 3 =>
      have ih_m2 := ih (m + 2) (by omega)
      have ih_m1 := ih (m + 1) (by omega)
      have ih_m0 := ih m (by omega)
      have hPm2 : P (m + 2) = Q (m + 2) - (((m : K) + 2) * deltaSeq r s (m + 3)) • Q (m + 1) := by
        simpa [Qpred, Nat.cast_add, Nat.cast_ofNat] using ih_m2.1
      have hPm1 : P (m + 1) = Q (m + 1) - (((m : K) + 1) * deltaSeq r s (m + 2)) • Q m := by
        simpa [Qpred, Nat.cast_add, Nat.cast_one] using ih_m1.1
      have hPm0 : P m = Q m - ((m : K) * deltaSeq r s (m + 1)) • Qpred m := ih_m0.1
      have hQm2_rec : Q (m + 2) =
          (X - C (tildeBetaCoeff r s β₀ (m + 1))) * Q (m + 1) -
            C (tildeAlphaCoeff r s α₁ (m + 1)) * Q m -
            C (tildeGammaCoeff r s α₁ γ m) * Qpred m := by
        cases m with
        | zero =>
          rw [hQ2, hQ0, tildeGammaCoeff_zero, map_zero, zero_mul, sub_zero, zero_add, mul_one]
        | succ k => simpa [Qpred] using ih_m2.2
      have hXQ : X * Q (m + 1) =
          Q (m + 2) + C (tildeBetaCoeff r s β₀ (m + 1)) * Q (m + 1) +
            C (tildeAlphaCoeff r s α₁ (m + 1)) * Q m +
            C (tildeGammaCoeff r s α₁ γ m) * Qpred m := by
        rw [hQm2_rec]; ring
      let R : K[X] :=
        (X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2) -
          C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
          C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m
      have hP_step : P (m + 3) = R - (((m + 3 : ℕ) : K) * deltaSeq r s (m + 4)) • Q (m + 2) := by
        have hPm3 : P (m + 3) =
            (X - C (betaCoeff r s β₀ (m + 2))) * P (m + 2) -
              C (alphaCoeff r s α₁ (m + 2)) * P (m + 1) -
              C (gammaCoeff r s α₁ γ (m + 1)) * P m :=
          polySeq_add_three r s β₀ α₁ γ m
        rw [hPm3, hPm2, hPm1, hPm0]
        simp only [smul_eq_C_mul, R, Nat.cast_add, Nat.cast_ofNat]
        have hXQ_sub : (X - C (betaCoeff r s β₀ (m + 2))) * Q (m + 1) =
            Q (m + 2) + C (tildeBetaCoeff r s β₀ (m + 1) - betaCoeff r s β₀ (m + 2)) * Q (m + 1) +
              C (tildeAlphaCoeff r s α₁ (m + 1)) * Q m +
              C (tildeGammaCoeff r s α₁ γ m) * Qpred m := by
          rw [map_sub]; linear_combination hXQ
        have hc_b : betaCoeff r s β₀ (m + 2) + ((m : K) + 2) * deltaSeq r s (m + 3) =
            tildeBetaCoeff r s β₀ (m + 2) + ((m : K) + 3) * deltaSeq r s (m + 4) := by
          have hb := (tildeBetaCoeff_add_succ_mul_deltaSeq r s β₀ (m + 2)).symm
          rw [Nat.cast_add, Nat.cast_ofNat] at hb
          rwa [show ((m : K) + 2) + 1 = (m : K) + 3 by ring,
            show m + 2 + 1 = m + 3 by rfl, show m + 2 + 2 = m + 4 by rfl] at hb
        have hc_a : ((m : K) + 2) * deltaSeq r s (m + 3) *
              (tildeBetaCoeff r s β₀ (m + 1) - betaCoeff r s β₀ (m + 2)) +
              alphaCoeff r s α₁ (m + 2) = tildeAlphaCoeff r s α₁ (m + 2) := by
          rw [tildeBetaCoeff_eq, show m + 1 + 1 = m + 2 by rfl, add_sub_cancel_left,
            show m + 3 = m + 1 + 2 by rfl, deltaSeq_add_two]
          linear_combination -(tildeAlphaCoeff_eq_add_deltaSeq_sq r s α₁ m)
        have hc_g : ((m : K) + 2) * deltaSeq r s (m + 3) * tildeAlphaCoeff r s α₁ (m + 1) -
              ((m : K) + 1) * deltaSeq r s (m + 2) * alphaCoeff r s α₁ (m + 2) +
              gammaCoeff r s α₁ γ (m + 1) = tildeGammaCoeff r s α₁ γ (m + 1) := by
          have ha : ((m : K) + 2) * tildeAlphaCoeff r s α₁ (m + 1) =
              ((m : K) + 1) * alphaCoeff r s α₁ (m + 2) := by
            have h := tildeAlphaCoeff_eq r s α₁ (m + 1)
            rw [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] at h
            exact h
          rw [show m + 3 = m + 1 + 2 by rfl, deltaSeq_add_two]
          calc ((m : K) + 2) * deltaSeq r s (m + 1) * tildeAlphaCoeff r s α₁ (m + 1) -
                ((m : K) + 1) * deltaSeq r s (m + 2) * alphaCoeff r s α₁ (m + 2) +
                gammaCoeff r s α₁ γ (m + 1)
              = deltaSeq r s (m + 1) * (((m : K) + 2) * tildeAlphaCoeff r s α₁ (m + 1)) -
                  ((m : K) + 1) * deltaSeq r s (m + 2) * alphaCoeff r s α₁ (m + 2) +
                  gammaCoeff r s α₁ γ (m + 1) := by ring
            _ = deltaSeq r s (m + 1) * (((m : K) + 1) * alphaCoeff r s α₁ (m + 2)) -
                  ((m : K) + 1) * deltaSeq r s (m + 2) * alphaCoeff r s α₁ (m + 2) +
                  gammaCoeff r s α₁ γ (m + 1) := by rw [ha]
            _ = gammaCoeff r s α₁ γ (m + 1) -
                  ((m : K) + 1) * alphaCoeff r s α₁ (m + 2) *
                    (deltaSeq r s (m + 2) - deltaSeq r s (m + 1)) := by ring
            _ = tildeGammaCoeff r s α₁ γ (m + 1) := (tildeGammaCoeff_sub_gammaCoeff r s α₁ γ m).symm
        have hc_p : ((m : K) + 2) * deltaSeq r s (m + 3) * tildeGammaCoeff r s α₁ γ m -
              (m : K) * deltaSeq r s (m + 1) * gammaCoeff r s α₁ γ (m + 1) = 0 := by
          rw [show m + 3 = m + 1 + 2 by rfl, deltaSeq_add_two]
          linear_combination deltaSeq r s (m + 1) * tildeGammaCoeff_eq r s α₁ γ m
        calc (X - C (betaCoeff r s β₀ (m + 2))) *
                (Q (m + 2) - C (((m : K) + 2) * deltaSeq r s (m + 3)) * Q (m + 1)) -
              C (alphaCoeff r s α₁ (m + 2)) *
                (Q (m + 1) - C (((m : K) + 1) * deltaSeq r s (m + 2)) * Q m) -
              C (gammaCoeff r s α₁ γ (m + 1)) *
                (Q m - C ((m : K) * deltaSeq r s (m + 1)) * Qpred m)
            = (X - C (betaCoeff r s β₀ (m + 2))) * Q (m + 2) -
                C (((m : K) + 2) * deltaSeq r s (m + 3)) *
                  ((X - C (betaCoeff r s β₀ (m + 2))) * Q (m + 1)) -
                C (alphaCoeff r s α₁ (m + 2)) * Q (m + 1) +
                C (((m : K) + 1) * deltaSeq r s (m + 2) * alphaCoeff r s α₁ (m + 2)) * Q m -
                C (gammaCoeff r s α₁ γ (m + 1)) * Q m +
                C ((m : K) * deltaSeq r s (m + 1) * gammaCoeff r s α₁ γ (m + 1)) * Qpred m := by
                simp only [map_mul]; ring
          _ = (X - C (betaCoeff r s β₀ (m + 2))) * Q (m + 2) -
                C (((m : K) + 2) * deltaSeq r s (m + 3)) * Q (m + 2) -
                C (((m : K) + 2) * deltaSeq r s (m + 3) *
                  (tildeBetaCoeff r s β₀ (m + 1) - betaCoeff r s β₀ (m + 2)) +
                  alphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                C (((m : K) + 2) * deltaSeq r s (m + 3) * tildeAlphaCoeff r s α₁ (m + 1) -
                  ((m : K) + 1) * deltaSeq r s (m + 2) * alphaCoeff r s α₁ (m + 2) +
                  gammaCoeff r s α₁ γ (m + 1)) * Q m -
                C (((m : K) + 2) * deltaSeq r s (m + 3) * tildeGammaCoeff r s α₁ γ m -
                  (m : K) * deltaSeq r s (m + 1) * gammaCoeff r s α₁ γ (m + 1)) * Qpred m := by
                rw [hXQ_sub]; simp only [map_add, map_sub, map_mul]; ring
          _ = (X - C (betaCoeff r s β₀ (m + 2) + ((m : K) + 2) * deltaSeq r s (m + 3))) *
                  Q (m + 2) -
                C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m := by
                rw [hc_a, hc_g, hc_p, map_zero, zero_mul, sub_zero, map_add]; ring
          _ = (X - C (tildeBetaCoeff r s β₀ (m + 2) + ((m : K) + 3) * deltaSeq r s (m + 4))) *
                  Q (m + 2) -
                C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m := by rw [hc_b]
          _ = (X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2) -
                C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m -
                C (((m : K) + 3) * deltaSeq r s (m + 4)) * Q (m + 2) := by
                rw [map_add]; ring
      have hQ_step : Q (m + 3) = R := by
        have hm4 := natCast_mul_derivPolySeq r s β₀ α₁ γ (m + 3)
        have hPm4 : P (m + 4) =
            (X - C (betaCoeff r s β₀ (m + 3))) * P (m + 3) -
              C (alphaCoeff r s α₁ (m + 3)) * P (m + 2) -
              C (gammaCoeff r s α₁ γ (m + 2)) * P (m + 1) :=
          polySeq_add_three r s β₀ α₁ γ (m + 1)
        have hd4 : derivative (P (m + 4)) =
            P (m + 3) + (X - C (betaCoeff r s β₀ (m + 3))) * (((m + 3 : ℕ) : K) • Q (m + 2)) -
              C (alphaCoeff r s α₁ (m + 3)) * (((m + 2 : ℕ) : K) • Q (m + 1)) -
              C (gammaCoeff r s α₁ γ (m + 2)) * (((m + 1 : ℕ) : K) • Q m) := by
          rw [hPm4, derivative_sub, derivative_sub, derivative_mul, derivative_mul, derivative_mul,
            derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, derivative_C, zero_mul,
            zero_add, derivative_C, zero_mul, zero_add, hdiff1 (m + 3), hdiff1 (m + 2),
            hdiff1 (m + 1)]
          simp [Qpred]
        have hmul4 : (((m + 4 : ℕ) : K)) • Q (m + 3) = (((m + 4 : ℕ) : K)) • R := by
          have hcast4 : (((m + 4 : ℕ) : K)) • Q (m + 3) = derivative (P (m + 4)) := by
            rw [show m + 4 = (m + 3) + 1 by rfl, Nat.cast_add, Nat.cast_one, hm4]
          rw [hcast4, hd4, hP_step]
          simp only [smul_eq_C_mul, R, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
          have hb_step : betaCoeff r s β₀ (m + 3) + deltaSeq r s (m + 4) =
              tildeBetaCoeff r s β₀ (m + 2) := by
            rw [tildeBetaCoeff_eq, show m + 4 = m + 2 + 2 by rfl, deltaSeq_add_two]
          have ha_step : ((m : K) + 2) * alphaCoeff r s α₁ (m + 3) =
              ((m : K) + 3) * tildeAlphaCoeff r s α₁ (m + 2) := by
            have h := (tildeAlphaCoeff_eq r s α₁ (m + 2)).symm
            rw [Nat.cast_add, Nat.cast_ofNat] at h
            rwa [show ((m : K) + 2) + 1 = (m : K) + 3 by ring,
              show m + 2 + 1 = m + 3 by rfl] at h
          have hg_step : ((m : K) + 1) * gammaCoeff r s α₁ γ (m + 2) =
              ((m : K) + 3) * tildeGammaCoeff r s α₁ γ (m + 1) := by
            have h := (tildeGammaCoeff_eq r s α₁ γ (m + 1)).symm
            rw [Nat.cast_add, Nat.cast_one] at h
            rwa [show ((m : K) + 1) + 2 = (m : K) + 3 by ring,
              show m + 1 + 1 = m + 2 by rfl] at h
          calc (X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2) -
                  C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                  C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m -
                  C (((m : K) + 3) * deltaSeq r s (m + 4)) * Q (m + 2) +
                (X - C (betaCoeff r s β₀ (m + 3))) * (C ((m : K) + 3) * Q (m + 2)) -
                C (alphaCoeff r s α₁ (m + 3)) * (C ((m : K) + 2) * Q (m + 1)) -
                C (gammaCoeff r s α₁ γ (m + 2)) * (C ((m : K) + 1) * Q m)
              = (X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2) -
                  C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                  C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m +
                  C ((m : K) + 3) *
                    ((X - C (betaCoeff r s β₀ (m + 3) + deltaSeq r s (m + 4))) * Q (m + 2)) -
                  C (((m : K) + 2) * alphaCoeff r s α₁ (m + 3)) * Q (m + 1) -
                  C (((m : K) + 1) * gammaCoeff r s α₁ γ (m + 2)) * Q m := by
                  simp only [map_add, map_mul]; ring
            _ = (X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2) -
                  C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                  C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m +
                  C ((m : K) + 3) * ((X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2)) -
                  C (((m : K) + 3) * tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                  C (((m : K) + 3) * tildeGammaCoeff r s α₁ γ (m + 1)) * Q m := by
                  rw [hb_step, ha_step, hg_step]
            _ = C ((m : K) + 4) *
                  ((X - C (tildeBetaCoeff r s β₀ (m + 2))) * Q (m + 2) -
                    C (tildeAlphaCoeff r s α₁ (m + 2)) * Q (m + 1) -
                    C (tildeGammaCoeff r s α₁ γ (m + 1)) * Q m) := by
                  have hC4 : C ((m : K) + 4) = 1 + C ((m : K) + 3) := by
                    rw [← C_1, ← map_add]; congr 1; ring
                  rw [hC4]; simp only [map_mul]; ring
        have hne : (((m + 4 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact smul_right_injective K[X] hne hmul4
      refine ⟨?_, hQ_step⟩
      simpa [Qpred, hQ_step, Nat.cast_add, Nat.cast_ofNat] using hP_step

/-- Differential-recurrence identity relating `polySeq` and `derivPolySeq`:
`P_n = Q_n - δ_{n + 1} * n * Q_{n - 1}` (with the `n - 1` term vanishing at `n = 0`). -/
theorem polySeq_eq_derivPolySeq_sub (r s β₀ α₁ γ : K) (n : ℕ) :
    polySeq r s β₀ α₁ γ n =
      derivPolySeq r s β₀ α₁ γ n -
        if n = 0 then 0
        else (deltaSeq r s (n + 1) * (n : K)) • derivPolySeq r s β₀ α₁ γ (n - 1) := by
  have h := (polySeq_and_derivPolySeq_rec r s β₀ α₁ γ n).1
  cases n with
  | zero => simpa using h
  | succ k => simpa [mul_comm] using h

/-- Degree-zero coincidence `P_0 = Q_0`. -/
theorem polySeq_zero_eq_derivPolySeq_zero (r s β₀ α₁ γ : K) :
    polySeq r s β₀ α₁ γ 0 = derivPolySeq r s β₀ α₁ γ 0 := by
  simpa using polySeq_eq_derivPolySeq_sub r s β₀ α₁ γ 0

/-- Differential-recurrence identity at `n + 1`:
`P_{n + 1} = Q_{n + 1} - δ_{n + 2} * (n + 1) * Q_n`. -/
theorem polySeq_succ_eq_derivPolySeq_sub (r s β₀ α₁ γ : K) (n : ℕ) :
    polySeq r s β₀ α₁ γ (n + 1) =
      derivPolySeq r s β₀ α₁ γ (n + 1) -
        (deltaSeq r s (n + 2) * ((n : K) + 1)) • derivPolySeq r s β₀ α₁ γ n := by
  simpa [Nat.cast_add, Nat.cast_one] using polySeq_eq_derivPolySeq_sub r s β₀ α₁ γ (n + 1)

/-- Degree-zero value of `derivPolySeq`: `Q_0 = 1`. -/
@[simp, grind =]
theorem derivPolySeq_zero (r s β₀ α₁ γ : K) : derivPolySeq r s β₀ α₁ γ 0 = 1 :=
  (polySeq_and_derivPolySeq_rec r s β₀ α₁ γ 0).2

/-- Degree-one value of `derivPolySeq`: `Q_1 = X - tildeβ_0`. -/
@[simp, grind =]
theorem derivPolySeq_one (r s β₀ α₁ γ : K) :
    derivPolySeq r s β₀ α₁ γ 1 = X - C (tildeBetaCoeff r s β₀ 0) :=
  (polySeq_and_derivPolySeq_rec r s β₀ α₁ γ 1).2

/-- Degree-two value of `derivPolySeq`: `Q_2 = (X - tildeβ_1) Q_1 - tildeα_1`. -/
@[simp, grind =]
theorem derivPolySeq_two (r s β₀ α₁ γ : K) :
    derivPolySeq r s β₀ α₁ γ 2 =
      (X - C (tildeBetaCoeff r s β₀ 1)) * derivPolySeq r s β₀ α₁ γ 1 -
        C (tildeAlphaCoeff r s α₁ 1) :=
  (polySeq_and_derivPolySeq_rec r s β₀ α₁ γ 2).2

/-- Third-order recurrence for `derivPolySeq`:
`Q_{n + 3} = (X - tildeβ_{n + 2}) Q_{n + 2} - tildeα_{n + 2} Q_{n + 1} - tildeγ_{n + 1} Q_n`. -/
@[simp, grind =]
theorem derivPolySeq_add_three (r s β₀ α₁ γ : K) (n : ℕ) :
    derivPolySeq r s β₀ α₁ γ (n + 3) =
      (X - C (tildeBetaCoeff r s β₀ (n + 2))) * derivPolySeq r s β₀ α₁ γ (n + 2) -
        C (tildeAlphaCoeff r s α₁ (n + 2)) * derivPolySeq r s β₀ α₁ γ (n + 1) -
        C (tildeGammaCoeff r s α₁ γ (n + 1)) * derivPolySeq r s β₀ α₁ γ n :=
  (polySeq_and_derivPolySeq_rec r s β₀ α₁ γ (n + 3)).2

private theorem isThirdOrderRecSeq_derivPolySeq (r s β₀ α₁ γ : K) :
    IsThirdOrderRecSeq (derivPolySeq r s β₀ α₁ γ)
      (tildeBetaCoeff r s β₀) (tildeAlphaCoeff r s α₁) (tildeGammaCoeff r s α₁ γ) :=
  ⟨derivPolySeq_zero r s β₀ α₁ γ, derivPolySeq_one r s β₀ α₁ γ,
    derivPolySeq_two r s β₀ α₁ γ, derivPolySeq_add_three r s β₀ α₁ γ⟩

end DerivPolySeq

/-! ### 4. Dual Sequences `u` and `v` and 2-Orthogonality -/

section DualSequences

section FieldDual

variable {K : Type*} [Field K]

/-- Canonical dual linear functional sequence `u_n` associated to `polySeq r s β₀ α₁ γ`. -/
@[expose] def dualSeq (r s β₀ α₁ γ : K) : ℕ → (K[X] →ₗ[K] K) :=
  dualFunctionalOfMonic (polySeq r s β₀ α₁ γ)

/-- Definitional unfolding of `dualSeq`. -/
theorem dualSeq_def (r s β₀ α₁ γ : K) (n : ℕ) :
    dualSeq r s β₀ α₁ γ n = dualFunctionalOfMonic (polySeq r s β₀ α₁ γ) n := rfl

/-- `dualSeq r s β₀ α₁ γ` is dual to `polySeq r s β₀ α₁ γ`. -/
theorem isDualSeq_dualSeq (r s β₀ α₁ γ : K) :
    IsDualSeq (polySeq r s β₀ α₁ γ) (dualSeq r s β₀ α₁ γ) :=
  isDualSeq_dualFunctionalOfMonic (isMonicDegSeq_polySeq r s β₀ α₁ γ)

/-- Recurrence relation in the algebraic dual space for any sequence `u` dual to
`polySeq r s β₀ α₁ γ`:
`X u_n = u_{n - 1} + β_n u_n + α_{n + 1} u_{n + 1} + γ_{n + 1} u_{n + 2}` (with `u_{-1} = 0`). -/
theorem leftMulFunctional_X_isDualSeq {r s β₀ α₁ γ : K} {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u) (n : ℕ) :
    leftMulFunctional X (u n) =
      (if n = 0 then 0 else u (n - 1)) +
        betaCoeff r s β₀ n • u n +
        alphaCoeff r s α₁ (n + 1) • u (n + 1) +
        gammaCoeff r s α₁ γ (n + 1) • u (n + 2) :=
  leftMulFunctional_X_of_thirdOrder (isThirdOrderRecSeq_polySeq r s β₀ α₁ γ) hu n

/-- Recurrence relation for the canonical dual sequence `dualSeq`:
`X u_n = u_{n - 1} + β_n u_n + α_{n + 1} u_{n + 1} + γ_{n + 1} u_{n + 2}` (with `u_{-1} = 0`). -/
theorem leftMulFunctional_X_dualSeq (r s β₀ α₁ γ : K) (n : ℕ) :
    leftMulFunctional X (dualSeq r s β₀ α₁ γ n) =
      (if n = 0 then 0 else dualSeq r s β₀ α₁ γ (n - 1)) +
        betaCoeff r s β₀ n • dualSeq r s β₀ α₁ γ n +
        alphaCoeff r s α₁ (n + 1) • dualSeq r s β₀ α₁ γ (n + 1) +
        gammaCoeff r s α₁ γ (n + 1) • dualSeq r s β₀ α₁ γ (n + 2) :=
  leftMulFunctional_X_isDualSeq (isDualSeq_dualSeq r s β₀ α₁ γ) n

/-- Any sequence `u` dual to `polySeq r s β₀ α₁ γ` witnesses 2-orthogonality of `polySeq`
with respect to `![u 0, u 1]` whenever `γ_k ≠ 0` for all `k ≥ 1`. -/
theorem isDOrthogonal_polySeq_of_isDualSeq {r s β₀ α₁ γ : K} {u : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u)
    (hγ : ∀ k : ℕ, 1 ≤ k → gammaCoeff r s α₁ γ k ≠ 0) :
    IsDOrthogonal 2 (polySeq r s β₀ α₁ γ) ![u 0, u 1] :=
  isDOrthogonal_two_of_thirdOrder (isThirdOrderRecSeq_polySeq r s β₀ α₁ γ) hu hγ

/-- `polySeq r s β₀ α₁ γ` is 2-orthogonal with respect to `![dualSeq ... 0, dualSeq ... 1]`
whenever `γ_k ≠ 0` for all `k ≥ 1`. -/
theorem isDOrthogonal_polySeq {r s β₀ α₁ γ : K}
    (hγ : ∀ k : ℕ, 1 ≤ k → gammaCoeff r s α₁ γ k ≠ 0) :
    IsDOrthogonal 2 (polySeq r s β₀ α₁ γ)
      ![dualSeq r s β₀ α₁ γ 0, dualSeq r s β₀ α₁ γ 1] :=
  isDOrthogonal_polySeq_of_isDualSeq (isDualSeq_dualSeq r s β₀ α₁ γ) hγ

end FieldDual

section CharZeroDual

variable {K : Type*} [Field K] [CharZero K]

/-- Canonical dual linear functional sequence `v_n` associated to `derivPolySeq r s β₀ α₁ γ`. -/
@[expose] def derivDualSeq (r s β₀ α₁ γ : K) : ℕ → (K[X] →ₗ[K] K) :=
  dualFunctionalOfMonic (derivPolySeq r s β₀ α₁ γ)

/-- Definitional unfolding of `derivDualSeq`. -/
theorem derivDualSeq_def (r s β₀ α₁ γ : K) (n : ℕ) :
    derivDualSeq r s β₀ α₁ γ n = dualFunctionalOfMonic (derivPolySeq r s β₀ α₁ γ) n := rfl

/-- `derivDualSeq r s β₀ α₁ γ` is dual to `derivPolySeq r s β₀ α₁ γ`. -/
theorem isDualSeq_derivDualSeq (r s β₀ α₁ γ : K) :
    IsDualSeq (derivPolySeq r s β₀ α₁ γ) (derivDualSeq r s β₀ α₁ γ) :=
  isDualSeq_dualFunctionalOfMonic (isMonicDegSeq_derivPolySeq r s β₀ α₁ γ)

/-- Interconnection between the dual sequences `u` (dual to `P`) and `v` (dual to `Q`):
`v'_n = -(n + 1) u_{n + 1}`. -/
theorem distributionalDeriv_isDualSeq_derivPolySeq {r s β₀ α₁ γ : K}
    {u v : ℕ → (K[X] →ₗ[K] K)}
    (hu : IsDualSeq (polySeq r s β₀ α₁ γ) u)
    (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v) (n : ℕ) :
    distributionalDeriv (v n) = -(((n : K) + 1) • u (n + 1)) := by
  simpa using distributionalDeriv_isDualSeq (isMonicDegSeq_polySeq r s β₀ α₁ γ) hu hv n

/-- Interconnection between `derivDualSeq` and `dualSeq`:
`v'_n = -(n + 1) u_{n + 1}`. -/
theorem distributionalDeriv_derivDualSeq (r s β₀ α₁ γ : K) (n : ℕ) :
    distributionalDeriv (derivDualSeq r s β₀ α₁ γ n) =
      -(((n : K) + 1) • dualSeq r s β₀ α₁ γ (n + 1)) :=
  distributionalDeriv_isDualSeq_derivPolySeq
    (isDualSeq_dualSeq r s β₀ α₁ γ) (isDualSeq_derivDualSeq r s β₀ α₁ γ) n

/-- Recurrence relation in the algebraic dual space for any sequence `v` dual to
`derivPolySeq r s β₀ α₁ γ`. -/
theorem leftMulFunctional_X_isDualSeq_derivPolySeq {r s β₀ α₁ γ : K}
    {v : ℕ → (K[X] →ₗ[K] K)} (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v) (n : ℕ) :
    leftMulFunctional X (v n) =
      (if n = 0 then 0 else v (n - 1)) +
        tildeBetaCoeff r s β₀ n • v n +
        tildeAlphaCoeff r s α₁ (n + 1) • v (n + 1) +
        tildeGammaCoeff r s α₁ γ (n + 1) • v (n + 2) :=
  leftMulFunctional_X_of_thirdOrder (isThirdOrderRecSeq_derivPolySeq r s β₀ α₁ γ) hv n

/-- Recurrence relation for the canonical derivative dual sequence `derivDualSeq`. -/
theorem leftMulFunctional_X_derivDualSeq (r s β₀ α₁ γ : K) (n : ℕ) :
    leftMulFunctional X (derivDualSeq r s β₀ α₁ γ n) =
      (if n = 0 then 0 else derivDualSeq r s β₀ α₁ γ (n - 1)) +
        tildeBetaCoeff r s β₀ n • derivDualSeq r s β₀ α₁ γ n +
        tildeAlphaCoeff r s α₁ (n + 1) • derivDualSeq r s β₀ α₁ γ (n + 1) +
        tildeGammaCoeff r s α₁ γ (n + 1) • derivDualSeq r s β₀ α₁ γ (n + 2) :=
  leftMulFunctional_X_isDualSeq_derivPolySeq (isDualSeq_derivDualSeq r s β₀ α₁ γ) n

/-- Any sequence `v` dual to `derivPolySeq r s β₀ α₁ γ` witnesses 2-orthogonality of
`derivPolySeq` with respect to `![v 0, v 1]` whenever `γ_k ≠ 0` for all `k ≥ 1`. -/
theorem isDOrthogonal_derivPolySeq_of_isDualSeq {r s β₀ α₁ γ : K}
    {v : ℕ → (K[X] →ₗ[K] K)} (hv : IsDualSeq (derivPolySeq r s β₀ α₁ γ) v)
    (hγ : ∀ k : ℕ, 1 ≤ k → gammaCoeff r s α₁ γ k ≠ 0) :
    IsDOrthogonal 2 (derivPolySeq r s β₀ α₁ γ) ![v 0, v 1] := by
  refine isDOrthogonal_two_of_thirdOrder (isThirdOrderRecSeq_derivPolySeq r s β₀ α₁ γ) hv
    fun k hk ↦ ?_
  have heq := tildeGammaCoeff_eq r s α₁ γ k
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hgk : gammaCoeff r s α₁ γ (k + 1) ≠ 0 := hγ (k + 1) (by omega)
  intro h0
  rw [h0, mul_zero] at heq
  exact mul_ne_zero hk_ne hgk heq.symm

/-- `derivPolySeq r s β₀ α₁ γ` is 2-orthogonal with respect to
`![derivDualSeq ... 0, derivDualSeq ... 1]` whenever `γ_k ≠ 0` for all `k ≥ 1`. -/
theorem isDOrthogonal_derivPolySeq {r s β₀ α₁ γ : K}
    (hγ : ∀ k : ℕ, 1 ≤ k → gammaCoeff r s α₁ γ k ≠ 0) :
    IsDOrthogonal 2 (derivPolySeq r s β₀ α₁ γ)
      ![derivDualSeq r s β₀ α₁ γ 0, derivDualSeq r s β₀ α₁ γ 1] :=
  isDOrthogonal_derivPolySeq_of_isDualSeq (isDualSeq_derivDualSeq r s β₀ α₁ γ) hγ

end CharZeroDual

end DualSequences

/-! ### 5. Null-Functional Representation and Stieltjes Witness -/

section NullFunctional

open MeasureTheory

/-- A real function `g : ℝ → ℝ` represents the null functional if it is not identically zero,
all monomial products `x ↦ x ^ n * g x` are Lebesgue integrable on `ℝ`, and every moment
`∫ x : ℝ, x ^ n * g x` vanishes. -/
@[expose] def IsNullFunctionalRep (g : ℝ → ℝ) : Prop :=
  (∃ x, g x ≠ 0) ∧
    (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * g x)) ∧
    ∀ n : ℕ, ∫ x : ℝ, x ^ n * g x = 0

/-- Definitional unfolding of `IsNullFunctionalRep`. -/
theorem isNullFunctionalRep_def (g : ℝ → ℝ) :
    IsNullFunctionalRep g =
      ((∃ x, g x ≠ 0) ∧
        (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * g x)) ∧
        ∀ n : ℕ, ∫ x : ℝ, x ^ n * g x = 0) := rfl

/-- Characterization of `IsNullFunctionalRep`. -/
@[simp, grind =]
theorem isNullFunctionalRep_iff {g : ℝ → ℝ} :
    IsNullFunctionalRep g ↔
      (∃ x, g x ≠ 0) ∧
        (∀ n : ℕ, Integrable (fun x : ℝ ↦ x ^ n * g x)) ∧
        ∀ n : ℕ, ∫ x : ℝ, x ^ n * g x = 0 := Iff.rfl

/-- A null-functional representative is nonzero at some point. -/
theorem IsNullFunctionalRep.exists_ne_zero {g : ℝ → ℝ} (hg : IsNullFunctionalRep g) :
    ∃ x, g x ≠ 0 := hg.1

/-- Every monomial moment integrand `x ↦ x ^ n * g x` of a null-functional representative is
integrable on `ℝ`. -/
theorem IsNullFunctionalRep.integrable_pow_mul {g : ℝ → ℝ} (hg : IsNullFunctionalRep g)
    (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * g x) := hg.2.1 n

/-- Every monomial moment of a null-functional representative vanishes. -/
theorem IsNullFunctionalRep.integral_pow_mul {g : ℝ → ℝ} (hg : IsNullFunctionalRep g) (n : ℕ) :
    ∫ x : ℝ, x ^ n * g x = 0 := hg.2.2 n

/-- For a null-functional representative `g` and any polynomial `f : ℝ[X]`, `x ↦ f.eval x * g x`
is integrable on `ℝ`. -/
theorem IsNullFunctionalRep.integrable_eval_mul {g : ℝ → ℝ} (hg : IsNullFunctionalRep g)
    (f : ℝ[X]) : Integrable (fun x : ℝ ↦ f.eval x * g x) := by
  have heq : (fun x : ℝ ↦ f.eval x * g x) =
      fun x : ℝ ↦ ∑ i ∈ f.support, f.coeff i * (x ^ i * g x) := by
    ext x
    rw [eval_eq_sum, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq]
  exact integrable_finsetSum _ fun i _ ↦ (hg.integrable_pow_mul i).const_mul (f.coeff i)

/-- For a null-functional representative `g` and any polynomial `f : ℝ[X]`,
`∫ x : ℝ, f.eval x * g x = 0`. -/
theorem IsNullFunctionalRep.integral_eval_mul {g : ℝ → ℝ} (hg : IsNullFunctionalRep g)
    (f : ℝ[X]) : ∫ x : ℝ, f.eval x * g x = 0 := by
  have heq : (fun x : ℝ ↦ f.eval x * g x) =
      fun x : ℝ ↦ ∑ i ∈ f.support, f.coeff i * (x ^ i * g x) := by
    ext x
    rw [eval_eq_sum, sum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [heq, integral_finsetSum _ fun i _ ↦ (hg.integrable_pow_mul i).const_mul (f.coeff i)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [integral_const_mul, hg.integral_pow_mul i, mul_zero]

/-- A null-functional representative integrates every polynomial against the zero functional:
`⟨0, f⟩ = ∫ x : ℝ, f.eval x * g x`. -/
theorem IsNullFunctionalRep.zero_functional_eq_integral_eval_mul {g : ℝ → ℝ}
    (hg : IsNullFunctionalRep g) (f : ℝ[X]) :
    (0 : ℝ[X] →ₗ[ℝ] ℝ) f = ∫ x : ℝ, f.eval x * g x := by
  rw [LinearMap.zero_apply, hg.integral_eval_mul f]

/-- Polynomial-evaluation characterization of `IsNullFunctionalRep`. -/
theorem isNullFunctionalRep_iff_eval {g : ℝ → ℝ} :
    IsNullFunctionalRep g ↔
      (∃ x, g x ≠ 0) ∧
        (∀ f : ℝ[X], Integrable (fun x : ℝ ↦ f.eval x * g x)) ∧
        ∀ f : ℝ[X], ∫ x : ℝ, f.eval x * g x = 0 := by
  constructor
  · intro hg
    exact ⟨hg.exists_ne_zero, hg.integrable_eval_mul, hg.integral_eval_mul⟩
  · rintro ⟨hne, hint, hzero⟩
    refine ⟨hne, fun n ↦ ?_, fun n ↦ ?_⟩
    · simpa using hint (X ^ n)
    · simpa using hzero (X ^ n)

/-- Negative witness: the identically zero function does not satisfy `IsNullFunctionalRep`. -/
theorem not_isNullFunctionalRep_zero : ¬ IsNullFunctionalRep (0 : ℝ → ℝ) := by
  rintro ⟨⟨x, hx⟩, _⟩
  exact hx rfl

/-- Stieltjes's classic null-functional representative supported on `(0, ∞)`:
`g(x) = exp(-x^(1/4)) * sin(x^(1/4))` for `x > 0` and `0` otherwise. -/
@[expose] def stieltjesNullFn (x : ℝ) : ℝ :=
  if 0 < x then Real.exp (-x ^ (1 / 4 : ℝ)) * Real.sin (x ^ (1 / 4 : ℝ)) else 0

/-- Definitional unfolding of `stieltjesNullFn`. -/
theorem stieltjesNullFn_def (x : ℝ) :
    stieltjesNullFn x =
      if 0 < x then Real.exp (-x ^ (1 / 4 : ℝ)) * Real.sin (x ^ (1 / 4 : ℝ)) else 0 := rfl

private theorem integrableOn_Ioi_pow_mul_exp_neg_quarter (n : ℕ) :
    IntegrableOn (fun y : ℝ ↦ y ^ n * Real.exp (-y ^ (1 / 4 : ℝ))) (Set.Ioi 0) := by
  have himg : (fun x : ℝ ↦ x ^ (4 : ℝ)) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext y
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; positivity
    · intro hy
      refine ⟨y ^ (1 / 4 : ℝ), Real.rpow_pos_of_pos hy _, ?_⟩
      rw [← Real.rpow_mul hy.le]
      norm_num
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ ↦ t ^ (4 : ℝ)) (4 * x ^ (3 : ℝ)) (Set.Ioi 0) x :=
    fun x hx ↦ by
      have hd := Real.hasDerivAt_rpow_const (p := (4 : ℝ)) (x := x) (Or.inl hx.ne')
      rw [show (4 : ℝ) - 1 = (3 : ℝ) by norm_num] at hd
      exact hd.hasDerivWithinAt
  have hinj : Set.InjOn (fun x : ℝ ↦ x ^ (4 : ℝ)) (Set.Ioi 0) :=
    (Real.rpow_left_injOn (by norm_num : (4 : ℝ) ≠ 0)).mono (Set.Ioi_subset_Ici le_rfl)
  rw [← himg, integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  have hgamma : IntegrableOn
      (fun x : ℝ ↦ 4 * (Real.exp (-x) * x ^ ((4 * (n : ℝ) + 4) - 1))) (Set.Ioi 0) :=
    (Real.GammaIntegral_convergent (s := 4 * (n : ℝ) + 4) (by positivity)).const_mul 4
  refine hgamma.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hxpos : 0 < x := hx
  rw [smul_eq_mul, abs_of_nonneg (by positivity), ← Real.rpow_natCast (x ^ (4 : ℝ)) n,
    ← Real.rpow_mul hxpos.le, ← Real.rpow_mul hxpos.le]
  norm_num
  rw [show (4 * (n : ℝ) + 4) - 1 = (3 : ℝ) + 4 * (n : ℝ) by ring, Real.rpow_add hxpos,
    show x ^ (3 : ℝ) = x ^ (3 : ℕ) from Real.rpow_natCast x 3]
  ring

private theorem integrableOn_Ioi_pow_mul_exp_neg_complex (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ k * Complex.exp (-(1 - Complex.I) * (u : ℂ)))
      (Set.Ioi 0) := by
  refine ⟨?_, ?_⟩
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Complex.continuous_ofReal.pow k).continuousOn.mul
      ((continuous_const.mul Complex.continuous_ofReal).cexp).continuousOn
  · have hgamma : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-u) * u ^ ((k + 1 : ℝ) - 1)) (Set.Ioi 0) :=
      Real.GammaIntegral_convergent (s := k + 1) (by positivity)
    refine hgamma.hasFiniteIntegral.congr' ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
    have hupos : 0 < u := hu
    have hre : (-(1 - Complex.I) * (u : ℂ)).re = -u := by
      simp [Complex.sub_re, Complex.mul_re]
    rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hupos.le, Complex.norm_exp, hre, add_sub_cancel_right,
      Real.rpow_natCast, mul_comm]

private theorem integral_Ioi_pow_mul_exp_neg_complex (k : ℕ) :
    ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ k * Complex.exp (-(1 - Complex.I) * (u : ℂ)) =
      (Nat.factorial k : ℂ) / (1 - Complex.I) ^ (k + 1) := by
  let c : ℂ := 1 - Complex.I
  have hc : c ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp [c] at hre
  have hint : ∀ m : ℕ, IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ m * Complex.exp (-c * (u : ℂ))) (Set.Ioi 0) :=
    integrableOn_Ioi_pow_mul_exp_neg_complex
  have htend : ∀ m : ℕ, Filter.Tendsto
      (fun u : ℝ ↦ -(1 / c) * (u : ℂ) ^ m * Complex.exp (-c * (u : ℂ)))
      Filter.atTop (nhds 0) := fun m ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun u : ℝ ↦ ‖-(1 / c) * (u : ℂ) ^ m * Complex.exp (-c * (u : ℂ))‖) =ᶠ[
        Filter.atTop] fun u : ℝ ↦ ‖c‖⁻¹ * (u ^ (m : ℝ) * Real.exp (-1 * u)) := by
      refine Filter.eventuallyEq_of_mem (Filter.Ioi_mem_atTop 0) fun u hu ↦ ?_
      have hupos : 0 < u := hu
      rw [norm_mul, norm_mul, norm_neg, one_div, norm_inv, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hupos.le, Complex.norm_exp]
      have hre : (-c * (u : ℂ)).re = -1 * u := by
        simp [c, Complex.sub_re, Complex.mul_re]
      rw [hre, Real.rpow_natCast, mul_assoc]
    refine Filter.Tendsto.congr' hnorm.symm ?_
    have h0 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) 1 zero_lt_one
    simpa using h0.const_mul ‖c‖⁻¹
  induction k with
  | zero =>
    have hd : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(1 / c) * Complex.exp (-c * (t : ℂ)))
          ((u : ℂ) ^ 0 * Complex.exp (-c * (u : ℂ))) u := fun u _ ↦ by
      have hce : HasDerivAt (fun t : ℝ ↦ -c * (t : ℂ)) (-c) u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-c)
      have hmul := (hce.cexp).const_mul (-(1 / c))
      convert hmul using 1
      field_simp [hc]
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd (hint 0) (by simpa using htend 0)
    rw [hI]
    simp [c, neg_sub]
  | succ m ih =>
    let F : ℕ → ℝ → ℂ := fun j u ↦ (u : ℂ) ^ j * Complex.exp (-c * (u : ℂ))
    have hd : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ ↦ -(1 / c) * (t : ℂ) ^ (m + 1) * Complex.exp (-c * (t : ℂ)))
          ((-(((m : ℂ) + 1) / c)) * F m u + F (m + 1) u) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ (m + 1))
          (((m : ℂ) + 1) * (u : ℂ) ^ m) u := by
        simpa [Nat.cast_add, Nat.cast_one] using
          ((hasDerivAt_id (u : ℂ)).pow (m + 1)).comp_ofReal
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp (-c * (t : ℂ)))
          ((-c) * Complex.exp (-c * (u : ℂ))) u := by
        have hce : HasDerivAt (fun t : ℝ ↦ -c * (t : ℂ)) (-c) u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-c)
        simpa [mul_comm] using hce.cexp
      have hprod := (h1.const_mul (-(1 / c))).mul h2
      convert hprod using 1
      dsimp [F]; field_simp [hc]
    have hint_comb : IntegrableOn
        (fun u : ℝ ↦ (-(((m : ℂ) + 1) / c)) * F m u + F (m + 1) u) (Set.Ioi 0) :=
      ((hint m).const_mul _).add (hint (m + 1))
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint_comb (htend (m + 1))
    simp only [Complex.ofReal_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, mul_zero, zero_mul, sub_self] at hI
    rw [integral_add ((hint m).const_mul _) (hint (m + 1)), integral_const_mul] at hI
    have hstep : ∫ u in Set.Ioi (0 : ℝ), F (m + 1) u =
        (((m : ℂ) + 1) / c) * ∫ u in Set.Ioi (0 : ℝ), F m u :=
      eq_of_sub_eq_zero (by linear_combination hI)
    rw [show ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ (m + 1) * Complex.exp (-c * (u : ℂ)) =
        ∫ u in Set.Ioi (0 : ℝ), F (m + 1) u from rfl, hstep, ih]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    dsimp [c]
    field_simp [hc]
    ring

private theorem integrableOn_Ioi_stieltjesNullFn (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ n * stieltjesNullFn x) (Set.Ioi 0) := by
  refine (integrableOn_Ioi_pow_mul_exp_neg_quarter n).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ContinuousOn.mul (continuous_pow n).continuousOn ?_
    refine ContinuousOn.congr (f := fun x : ℝ ↦
        Real.exp (-x ^ (1 / 4 : ℝ)) * Real.sin (x ^ (1 / 4 : ℝ))) ?_ fun x hx ↦ by
      simp [stieltjesNullFn_def, Set.mem_Ioi.mp hx]
    have hrpow : ContinuousOn (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) (Set.Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun _ hx ↦ Or.inl hx.ne'
    exact (Real.continuous_exp.comp_continuousOn hrpow.neg).mul
      (Real.continuous_sin.comp_continuousOn hrpow)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
    have hxpos : 0 < x := hx
    rw [stieltjesNullFn_def, ite_eq_left hxpos, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (pow_nonneg hxpos.le n), abs_of_pos (Real.exp_pos _)]
    calc x ^ n * (Real.exp (-x ^ (1 / 4 : ℝ)) * |Real.sin (x ^ (1 / 4 : ℝ))|)
        ≤ x ^ n * (Real.exp (-x ^ (1 / 4 : ℝ)) * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (Real.exp_pos _).le)
            (pow_nonneg hxpos.le n)
      _ = x ^ n * Real.exp (-x ^ (1 / 4 : ℝ)) := by ring

/-- Positive witness: Stieltjes's function `stieltjesNullFn` represents the null functional on
`ℝ`. -/
theorem isNullFunctionalRep_stieltjesNullFn : IsNullFunctionalRep stieltjesNullFn := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(Real.pi / 2) ^ (4 : ℝ), ?_⟩
    have hxpos : 0 < (Real.pi / 2) ^ (4 : ℝ) := by positivity
    rw [stieltjesNullFn_def, ite_eq_left hxpos, ← Real.rpow_mul (by positivity)]
    norm_num
  · intro n
    have hIic : IntegrableOn (fun x : ℝ ↦ x ^ n * stieltjesNullFn x) (Set.Iic 0) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun (fun x hx ↦ ?_)
        measurableSet_Iic
      simp [stieltjesNullFn_def, not_lt.mpr (Set.mem_Iic.mp hx)]
    rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hIic, integrableOn_Ioi_stieltjesNullFn n⟩
  · intro n
    have hsplit : ∫ x : ℝ, x ^ n * stieltjesNullFn x =
        ∫ x in Set.Ioi (0 : ℝ),
          x ^ n * Real.exp (-x ^ (1 / 4 : ℝ)) * Real.sin (x ^ (1 / 4 : ℝ)) := by
      rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
        setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi]
      · have hzero : ∫ x in Set.Iic (0 : ℝ), x ^ n * stieltjesNullFn x = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
            simp [stieltjesNullFn_def, not_lt.mpr (Set.mem_Iic.mp hx)]
        rw [hzero, zero_add]
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        simp [stieltjesNullFn_def, Set.mem_Ioi.mp hx, mul_assoc]
      · refine (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun (fun x hx ↦ ?_)
          measurableSet_Iic
        simp [stieltjesNullFn_def, not_lt.mpr (Set.mem_Iic.mp hx)]
      · exact integrableOn_Ioi_stieltjesNullFn n
    rw [hsplit, ← integral_comp_rpow_Ioi_of_pos
      (g := fun y : ℝ ↦ y ^ n * Real.exp (-y ^ (1 / 4 : ℝ)) * Real.sin (y ^ (1 / 4 : ℝ)))
      (by norm_num : (0 : ℝ) < 4)]
    have hrw : ∫ u in Set.Ioi (0 : ℝ),
        ((4 : ℝ) * u ^ ((4 : ℝ) - 1)) •
          ((u ^ (4 : ℝ)) ^ n * Real.exp (-(u ^ (4 : ℝ)) ^ (1 / 4 : ℝ)) *
            Real.sin ((u ^ (4 : ℝ)) ^ (1 / 4 : ℝ))) =
        4 * ∫ u in Set.Ioi (0 : ℝ), u ^ (4 * n + 3) * Real.exp (-u) * Real.sin u := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      have hupos : 0 < u := hu
      rw [smul_eq_mul, ← Real.rpow_natCast (u ^ (4 : ℝ)) n, ← Real.rpow_mul hupos.le,
        ← Real.rpow_mul hupos.le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num, Real.rpow_one,
        show (4 : ℝ) - 1 = (3 : ℝ) by norm_num,
        show (u : ℝ) ^ (3 : ℝ) = u ^ (3 : ℕ) from Real.rpow_natCast u 3,
        show u ^ ((4 : ℝ) * (n : ℝ)) = u ^ (4 * n) by
          rw [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat],
        pow_add]
      ring
    rw [hrw]
    have him : ∫ u in Set.Ioi (0 : ℝ), u ^ (4 * n + 3) * Real.exp (-u) * Real.sin u =
        (∫ u in Set.Ioi (0 : ℝ),
          (u : ℂ) ^ (4 * n + 3) * Complex.exp (-(1 - Complex.I) * (u : ℂ))).im := by
      have him_int : ∫ u in Set.Ioi (0 : ℝ),
          ((u : ℂ) ^ (4 * n + 3) * Complex.exp (-(1 - Complex.I) * (u : ℂ))).im =
          (∫ u in Set.Ioi (0 : ℝ),
            (u : ℂ) ^ (4 * n + 3) * Complex.exp (-(1 - Complex.I) * (u : ℂ))).im :=
        integral_im (integrableOn_Ioi_pow_mul_exp_neg_complex (4 * n + 3))
      rw [← him_int]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      have hexp : Complex.exp (-(1 - Complex.I) * (u : ℂ)) =
          ((Real.exp (-u) : ℝ) : ℂ) * ((Real.cos u : ℂ) + (Real.sin u : ℂ) * Complex.I) := by
        rw [show -(1 - Complex.I) * (u : ℂ) = ((-u : ℝ) : ℂ) + (u : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I,
          ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hpow : (u : ℂ) ^ (4 * n + 3) = ((u ^ (4 * n + 3) : ℝ) : ℂ) := by push_cast; rfl
      rw [hpow, hexp]
      simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [him, integral_Ioi_pow_mul_exp_neg_complex (4 * n + 3)]
    have h4 : (1 - Complex.I) ^ (4 * n + 3 + 1) = (((-4 : ℝ) ^ (n + 1) : ℝ) : ℂ) := by
      have hstep : (1 - Complex.I) ^ 4 = (-4 : ℂ) := by
        ring_nf
        simp [Complex.I_sq]
        ring
      rw [show 4 * n + 3 + 1 = 4 * (n + 1) by ring, pow_mul, hstep]
      push_cast
      rfl
    rw [h4]
    have hdiv : ((Nat.factorial (4 * n + 3) : ℂ) / (((-4 : ℝ) ^ (n + 1) : ℝ) : ℂ)) =
        (((Nat.factorial (4 * n + 3) : ℝ) / ((-4 : ℝ) ^ (n + 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdiv, Complex.ofReal_im, mul_zero]

end NullFunctional

end Papers.arxiv_2212_11949

end
