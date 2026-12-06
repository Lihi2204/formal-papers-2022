module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florio M. Ciaglia, Fabio Di Cosmo, Alberto
   Ibort, Giuseppe Marmo, "Quantum Tomography and Schwinger's Picture of Quantum Mechanics",
   arXiv:2205.00170 (v1), https://arxiv.org/abs/2205.00170, DOI:
   https://doi.org/10.1088/1751-8121/ac7591. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00170.QubitTomography
public import TauCeti.LinearAlgebra.Matrix.Pauli

import Mathlib.Analysis.Matrix.Order

/-!
# Single-Qubit Bloch Reconstruction, Mutually Unbiased Bases, and SIC-POVMs

This module formalizes single-qubit ($n = 2$) Pauli Bloch reconstruction, mutually unbiased
bases (MUBs), and symmetric informationally complete POVMs (SIC-POVMs) from Section 4.1 of
Ciaglia, Di Cosmo, Ibort, and Marmo, *Quantum Tomography and Schwinger's Picture of Quantum
Mechanics* (`arXiv:2205.00170v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.00170».pauliPlusProj`, `Papers.«arxiv-2205.00170».pauliMinusProj`,
  `Papers.«arxiv-2205.00170».pauliTomogram`, `Papers.«arxiv-2205.00170».pauliTomogramReal`,
  `Papers.«arxiv-2205.00170».bloch_reconstruction`,
  `Papers.«arxiv-2205.00170».blochMatrix_mul_self_eq_self_iff`,
  `Papers.«arxiv-2205.00170».blochMatrix_posSemidef_iff`,
  `Papers.«arxiv-2205.00170».blochMatrix_posDef_iff`,
  `Papers.«arxiv-2205.00170».density_matrix_bloch_sphere`: qubit Pauli spectral projectors,
  tomographic Bloch reconstruction, and Bloch sphere / ball characterizations with explicit mixed
  and unphysical-cube witnesses.
- `Papers.«arxiv-2205.00170».IsMutuallyUnbiased`, `Papers.«arxiv-2205.00170».pauliMUB`,
  `Papers.«arxiv-2205.00170».isMutuallyUnbiased_pauliMUB`: mutually unbiased bases and verification
  for the three Pauli eigenbases.
- `Papers.«arxiv-2205.00170».sicPOVM`, `Papers.«arxiv-2205.00170».sum_sicPOVM_eq_one`,
  `Papers.«arxiv-2205.00170».trace_sicPOVM_mul`,
  `Papers.«arxiv-2205.00170».sicPOVM_reconstruction`,
  `Papers.«arxiv-2205.00170».linearIndependent_sicPOVM`,
  `Papers.«arxiv-2205.00170».span_sicPOVM_eq_top`,
  `Papers.«arxiv-2205.00170».tetrahedronVecs`: qubit SIC-POVM completeness, symmetry, linear
  independence, state reconstruction, and regular tetrahedron instantiation.

## Source correspondence

- `Tomography_koopman_revision_submitted.tex`, Section 4.1
  ("Finite dimensional quantum tomography: the q-bit").

-/

public section
noncomputable section

open scoped InnerProductSpace ComplexOrder Matrix

namespace Papers.arxiv_2205_00170

private lemma isSelfAdjoint_ofReal (x : ℝ) : IsSelfAdjoint (x : ℂ) := by
  rw [IsSelfAdjoint, RCLike.star_def, Complex.conj_ofReal]

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma inv_sqrt_two_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [sq, inv_sqrt_two_mul_self]

private lemma real_inv_sqrt_three_mul_self :
    (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 : ℝ) / 3 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

section QubitBlochReconstruction

/-- Spectral $+1$-projector $\Pi_k^+ = \frac{1}{2}(\mathbf{1} + \sigma_k)$ of the $k$-th Pauli
observable. -/
def pauliPlusProj (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 + pauliVec k)
lemma pauliPlusProj_def (k : Fin 3) : pauliPlusProj k = (1 / 2 : ℂ) • (1 + pauliVec k) := by
  rfl

/-- Spectral $-1$-projector $\Pi_k^- = \frac{1}{2}(\mathbf{1} - \sigma_k)$ of the $k$-th Pauli
observable. -/
def pauliMinusProj (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • (1 - pauliVec k)
lemma pauliMinusProj_def (k : Fin 3) : pauliMinusProj k = (1 / 2 : ℂ) • (1 - pauliVec k) := by
  rfl

lemma pauliPlusProj_isHermitian (k : Fin 3) : (pauliPlusProj k).IsHermitian := by
  rw [pauliPlusProj_def]
  exact (Matrix.isHermitian_one.add (pauliVec_isHermitian k)).smul (by simp)
lemma pauliMinusProj_isHermitian (k : Fin 3) : (pauliMinusProj k).IsHermitian := by
  rw [pauliMinusProj_def]
  exact (Matrix.isHermitian_one.sub (pauliVec_isHermitian k)).smul (by simp)

@[simp] lemma pauliPlusProj_mul_self (k : Fin 3) :
    pauliPlusProj k * pauliPlusProj k = pauliPlusProj k := by
  rw [pauliPlusProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
    one_mul, mul_one, pauliVec_mul_self]
  ext i j; simp; ring
@[simp] lemma pauliMinusProj_mul_self (k : Fin 3) :
    pauliMinusProj k * pauliMinusProj k = pauliMinusProj k := by
  rw [pauliMinusProj_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
    one_mul, mul_one, pauliVec_mul_self]
  ext i j; simp; ring
@[simp] lemma pauliPlusProj_mul_pauliMinusProj (k : Fin 3) :
    pauliPlusProj k * pauliMinusProj k = 0 := by
  rw [pauliPlusProj_def, pauliMinusProj_def, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_sub,
    mul_sub, one_mul, mul_one, pauliVec_mul_self]
  ext i j; simp
@[simp] lemma pauliPlusProj_add_pauliMinusProj (k : Fin 3) :
    pauliPlusProj k + pauliMinusProj k = 1 := by
  rw [pauliPlusProj_def, pauliMinusProj_def]; ext i j; simp; ring
lemma pauliPlusProj_sub_pauliMinusProj (k : Fin 3) :
    pauliPlusProj k - pauliMinusProj k = pauliVec k := by
  rw [pauliPlusProj_def, pauliMinusProj_def]; ext i j; simp; ring

lemma pauliPlusProj_posSemidef (k : Fin 3) : (pauliPlusProj k).PosSemidef := by
  have h : (pauliPlusProj k)ᴴ * pauliPlusProj k = pauliPlusProj k := by
    rw [(pauliPlusProj_isHermitian k).eq, pauliPlusProj_mul_self]
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _
lemma pauliMinusProj_posSemidef (k : Fin 3) : (pauliMinusProj k).PosSemidef := by
  have h : (pauliMinusProj k)ᴴ * pauliMinusProj k = pauliMinusProj k := by
    rw [(pauliMinusProj_isHermitian k).eq, pauliMinusProj_mul_self]
  rw [← h]; exact Matrix.posSemidef_conjTranspose_mul_self _

@[simp] lemma pauliPlusProj_trace (k : Fin 3) : (pauliPlusProj k).trace = 1 := by
  rw [pauliPlusProj_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_fin, pauliVec_trace, add_zero, smul_eq_mul]
  norm_num
@[simp] lemma pauliMinusProj_trace (k : Fin 3) : (pauliMinusProj k).trace = 1 := by
  rw [pauliMinusProj_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin, pauliVec_trace, sub_zero, smul_eq_mul]
  norm_num

lemma pauliPlusProj_two_eq : pauliPlusProj 2 = qubitProj 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliPlusProj_def]; norm_num
lemma pauliMinusProj_two_eq : pauliMinusProj 2 = qubitProj 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMinusProj_def]; norm_num
lemma pauliPlusProj_zero_eq : pauliPlusProj 0 = qubitProj 2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliPlusProj_def]
lemma pauliPlusProj_one_eq : pauliPlusProj 1 = qubitProj 3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliPlusProj_def] <;> ring

/-- Complex-valued Pauli tomogram $p_k(\rho) = \mathrm{Tr}(\Pi_k^+ \rho)$. -/
def pauliTomogram (ρ : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) : ℂ :=
  (pauliPlusProj k * ρ).trace
lemma pauliTomogram_def (ρ : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) :
    pauliTomogram ρ k = (pauliPlusProj k * ρ).trace := by rfl

/-- Real-valued Pauli tomogram $p_k(\rho) = \mathrm{Re}\,\mathrm{Tr}(\Pi_k^+ \rho)$. -/
def pauliTomogramReal (ρ : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) : ℝ :=
  (pauliTomogram ρ k).re
lemma pauliTomogramReal_def (ρ : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 3) :
    pauliTomogramReal ρ k = (pauliTomogram ρ k).re := by rfl
lemma trace_pauliMinusProj_mul (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hTr : ρ.trace = 1) (k : Fin 3) :
    (pauliMinusProj k * ρ).trace = 1 - pauliTomogram ρ k := by
  have hsub : pauliMinusProj k = 1 - pauliPlusProj k :=
    eq_sub_of_add_eq' (pauliPlusProj_add_pauliMinusProj k)
  rw [hsub, sub_mul, one_mul, Matrix.trace_sub, hTr, pauliTomogram_def]
lemma pauliTomogram_eq_ofReal_of_isHermitian {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hHerm : ρ.IsHermitian) (k : Fin 3) :
    (pauliTomogramReal ρ k : ℂ) = pauliTomogram ρ k := by
  rw [pauliTomogramReal_def, pauliTomogram_def, ← Complex.conj_eq_iff_re, starRingEnd_apply,
    ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (pauliPlusProj_isHermitian k).eq,
    hHerm.eq, Matrix.trace_mul_comm]

/-- For any density matrix $\rho$ ($\rho \ge 0$, $\mathrm{Tr}(\rho) = 1$), each real Pauli
tomogram $p_k(\rho)$ lies in $[0, 1]$. -/
lemma pauliTomogramReal_mem_Icc_of_posSemidef {ρ : Matrix (Fin 2) (Fin 2) ℂ}
    (hPSD : ρ.PosSemidef) (hTr : ρ.trace = 1) (k : Fin 3) :
    pauliTomogramReal ρ k ∈ Set.Icc (0 : ℝ) 1 := by
  have hPlusNonneg : 0 ≤ (pauliPlusProj k * ρ).trace := by
    have hmul : pauliPlusProj k = (pauliPlusProj k)ᴴ * pauliPlusProj k := by
      rw [(pauliPlusProj_isHermitian k).eq, pauliPlusProj_mul_self]
    rw [hmul, mul_assoc, Matrix.trace_mul_comm]
    exact (hPSD.mul_mul_conjTranspose_same (pauliPlusProj k)).trace_nonneg
  have hMinusNonneg : 0 ≤ (pauliMinusProj k * ρ).trace := by
    have hmul : pauliMinusProj k = (pauliMinusProj k)ᴴ * pauliMinusProj k := by
      rw [(pauliMinusProj_isHermitian k).eq, pauliMinusProj_mul_self]
    rw [hmul, mul_assoc, Matrix.trace_mul_comm]
    exact (hPSD.mul_mul_conjTranspose_same (pauliMinusProj k)).trace_nonneg
  rw [trace_pauliMinusProj_mul ρ hTr k] at hMinusNonneg
  rw [pauliTomogramReal_def]
  refine ⟨(Complex.nonneg_iff.mp hPlusNonneg).1, ?_⟩
  have hre := (Complex.nonneg_iff.mp hMinusNonneg).1
  simp only [Complex.sub_re, Complex.one_re] at hre
  linarith

/-- Single-qubit Bloch reconstruction formula: for any matrix $\rho \in M_2(\mathbb{C})$ with
$\mathrm{Tr}(\rho) = 1$,
$\rho = \frac{1}{2}\mathbf{1} + (p_1 - \frac{1}{2})\sigma_1 + (p_2 - \frac{1}{2})\sigma_2 +
(p_3 - \frac{1}{2})\sigma_3$. -/
theorem bloch_reconstruction (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hTr : ρ.trace = 1) :
    ρ = (1 / 2 : ℂ) • 1 + (pauliTomogram ρ 0 - 1 / 2) • sigma1 +
      (pauliTomogram ρ 1 - 1 / 2) • sigma2 + (pauliTomogram ρ 2 - 1 / 2) • sigma3 := by
  have htr' : ρ 0 0 + ρ 1 1 = 1 := by simpa [Matrix.trace, Fin.sum_univ_two] using hTr
  ext i j
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases i <;> fin_cases j <;>
    simp [pauliTomogram, pauliPlusProj, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
  · ring
  · linear_combination -(1 / 2 - Complex.I / 2) * htr' +
      (ρ 0 1 * (1 / 2) - ρ 1 0 * (1 / 2)) * hI
  · linear_combination -(1 / 2 + Complex.I / 2) * htr' +
      (ρ 1 0 * (1 / 2) - ρ 0 1 * (1 / 2)) * hI
  · linear_combination htr'

/-- Indexed sum form of single-qubit Bloch reconstruction. -/
theorem bloch_reconstruction_sum (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hTr : ρ.trace = 1) :
    ρ = (1 / 2 : ℂ) • 1 + ∑ k : Fin 3, (pauliTomogram ρ k - 1 / 2) • pauliVec k := by
  rw [Fin.sum_univ_three]; simpa [add_assoc] using bloch_reconstruction ρ hTr

/-- Real-coefficient Bloch reconstruction for Hermitian unit-trace matrices. -/
theorem bloch_reconstruction_real {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hHerm : ρ.IsHermitian)
    (hTr : ρ.trace = 1) :
    ρ = (1 / 2 : ℂ) • 1 + ((pauliTomogramReal ρ 0 - 1 / 2 : ℝ) : ℂ) • sigma1 +
      ((pauliTomogramReal ρ 1 - 1 / 2 : ℝ) : ℂ) • sigma2 +
      ((pauliTomogramReal ρ 2 - 1 / 2 : ℝ) : ℂ) • sigma3 := by
  have h := bloch_reconstruction ρ hTr
  rw [← pauliTomogram_eq_ofReal_of_isHermitian hHerm 0,
    ← pauliTomogram_eq_ofReal_of_isHermitian hHerm 1,
    ← pauliTomogram_eq_ofReal_of_isHermitian hHerm 2] at h
  push_cast at h ⊢
  exact h

/-- Bloch matrix parameterized by real tomogram coordinates $(p_1, p_2, p_3) \in \mathbb{R}^3$. -/
def blochMatrix (p₁ p₂ p₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • 1 + ((p₁ - 1 / 2 : ℝ) : ℂ) • sigma1 +
    ((p₂ - 1 / 2 : ℝ) : ℂ) • sigma2 + ((p₃ - 1 / 2 : ℝ) : ℂ) • sigma3

lemma blochMatrix_def (p₁ p₂ p₃ : ℝ) :
    blochMatrix p₁ p₂ p₃ = (1 / 2 : ℂ) • 1 + ((p₁ - 1 / 2 : ℝ) : ℂ) • sigma1 +
      ((p₂ - 1 / 2 : ℝ) : ℂ) • sigma2 + ((p₃ - 1 / 2 : ℝ) : ℂ) • sigma3 := by rfl

/-- Compatibility between `pauliVec` linear combinations and `TauCeti.pauli`. -/
theorem sum_pauliVec_eq_tauCeti_pauli (x : Fin 3 → ℝ) :
    ∑ k : Fin 3, (x k : ℂ) • pauliVec k = TauCeti.pauli x := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Fin.sum_univ_three, TauCeti.pauli_apply]
  · simp [Fin.sum_univ_three, TauCeti.pauli_apply]
    ring
  · simp [Fin.sum_univ_three, TauCeti.pauli_apply]
  · simp [Fin.sum_univ_three, TauCeti.pauli_apply]

/-- Compatibility of `blochMatrix` with `TauCeti.pauli`. -/
theorem blochMatrix_eq_tauCeti_pauli (p₁ p₂ p₃ : ℝ) :
    blochMatrix p₁ p₂ p₃ =
      (1 / 2 : ℂ) • 1 + TauCeti.pauli (![p₁ - 1 / 2, p₂ - 1 / 2, p₃ - 1 / 2] : Fin 3 → ℝ) := by
  rw [← sum_pauliVec_eq_tauCeti_pauli, Fin.sum_univ_three, blochMatrix_def]
  simp [add_assoc]
lemma blochMatrix_isHermitian (p₁ p₂ p₃ : ℝ) : (blochMatrix p₁ p₂ p₃).IsHermitian := by
  rw [blochMatrix_def]
  exact (((Matrix.isHermitian_one.smul (by simp)).add
    (sigma1_isHermitian.smul (isSelfAdjoint_ofReal _))).add
    (sigma2_isHermitian.smul (isSelfAdjoint_ofReal _))).add
    (sigma3_isHermitian.smul (isSelfAdjoint_ofReal _))
@[simp] lemma blochMatrix_trace (p₁ p₂ p₃ : ℝ) : (blochMatrix p₁ p₂ p₃).trace = 1 := by
  simp [blochMatrix_def, Matrix.trace_add, Matrix.trace_smul]
@[simp] lemma pauliTomogram_blochMatrix_zero (p₁ p₂ p₃ : ℝ) :
    pauliTomogram (blochMatrix p₁ p₂ p₃) 0 = p₁ := by
  simp [pauliTomogram, pauliPlusProj, blochMatrix_def, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]; ring
@[simp] lemma pauliTomogram_blochMatrix_one (p₁ p₂ p₃ : ℝ) :
    pauliTomogram (blochMatrix p₁ p₂ p₃) 1 = p₂ := by
  simp [pauliTomogram, pauliPlusProj, blochMatrix_def, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]
@[simp] lemma pauliTomogram_blochMatrix_two (p₁ p₂ p₃ : ℝ) :
    pauliTomogram (blochMatrix p₁ p₂ p₃) 2 = p₃ := by
  simp [pauliTomogram, pauliPlusProj, blochMatrix_def, Matrix.trace, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]; ring

/-- Pure-state Bloch sphere characterization: `blochMatrix p₁ p₂ p₃` is idempotent
($\rho^2 = \rho$) if and only if $(p_1 - \frac{1}{2})^2 + (p_2 - \frac{1}{2})^2 +
(p_3 - \frac{1}{2})^2 = \frac{1}{4}$. -/
theorem blochMatrix_mul_self_eq_self_iff (p₁ p₂ p₃ : ℝ) :
    blochMatrix p₁ p₂ p₃ * blochMatrix p₁ p₂ p₃ = blochMatrix p₁ p₂ p₃ ↔
      (p₁ - 1 / 2) ^ 2 + (p₂ - 1 / 2) ^ 2 + (p₃ - 1 / 2) ^ 2 = 1 / 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h00 := congrFun (congrFun h 0) 0
    simp only [blochMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one,
      sigma1_apply_zero_zero, mul_zero, add_zero, zero_add, sigma2_apply_zero_zero,
      sigma3_apply_zero_zero, sigma1_apply_zero_one, sigma2_apply_zero_one, sigma3_apply_zero_one,
      sigma1_apply_one_zero, sigma2_apply_one_zero, sigma3_apply_one_zero] at h00
    push_cast at h00
    have hC : ((1 / 4 + ((p₁ - 1 / 2) ^ 2 + (p₂ - 1 / 2) ^ 2 + (p₃ - 1 / 2) ^ 2) +
        (p₃ - 1 / 2) : ℝ) : ℂ) = ((1 / 2 + (p₃ - 1 / 2) : ℝ) : ℂ) := by
      push_cast
      calc
        (1 / 4 : ℂ) + (((p₁ : ℂ) - 1 / 2) ^ 2 + ((p₂ : ℂ) - 1 / 2) ^ 2 +
            ((p₃ : ℂ) - 1 / 2) ^ 2) + ((p₃ : ℂ) - 1 / 2)
            = (1 / 2 + ((p₃ : ℂ) - 1 / 2)) * (1 / 2 + ((p₃ : ℂ) - 1 / 2)) +
                (((p₁ : ℂ) - 1 / 2) + ((p₂ : ℂ) - 1 / 2) * -Complex.I) *
                  (((p₁ : ℂ) - 1 / 2) + ((p₂ : ℂ) - 1 / 2) * Complex.I) := by
              ring_nf; simp [Complex.I_sq]; ring
        _ = 1 / 2 + ((p₃ : ℂ) - 1 / 2) := h00
    linarith [Complex.ofReal_injective hC]
  · have hC : ((p₁ : ℂ) - 1 / 2) ^ 2 + ((p₂ : ℂ) - 1 / 2) ^ 2 + ((p₃ : ℂ) - 1 / 2) ^ 2 =
        1 / 4 := by
      have h' := congrArg (Complex.ofReal : ℝ → ℂ) h
      push_cast at h'
      exact h'
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
    · linear_combination hC + ((p₂ : ℂ) - (p₂ : ℂ) ^ 2 - 1 / 4) * hI
    · ring
    · ring
    · linear_combination hC + ((p₂ : ℂ) - (p₂ : ℂ) ^ 2 - 1 / 4) * hI

private def blochQuadForm (x₁ x₂ x₃ : ℝ) (v : Fin 2 → ℂ) : ℝ :=
  (1 / 2 + x₃) * ((v 0).re ^ 2 + (v 0).im ^ 2) +
    2 * (x₁ * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
      x₂ * ((v 0).re * (v 1).im - (v 0).im * (v 1).re)) +
    (1 / 2 - x₃) * ((v 1).re ^ 2 + (v 1).im ^ 2)

private lemma dotProduct_mulVec_blochMatrix (p₁ p₂ p₃ : ℝ) (v : Fin 2 → ℂ) :
    star v ⬝ᵥ (blochMatrix p₁ p₂ p₃ *ᵥ v) =
      ((blochQuadForm (p₁ - 1 / 2) (p₂ - 1 / 2) (p₃ - 1 / 2) v : ℝ) : ℂ) := by
  have hre : ∀ r : ℝ, ((r : ℂ) ^ 2).re = r ^ 2 := fun r ↦ by
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have him : ∀ r : ℝ, ((r : ℂ) ^ 2).im = 0 := fun r ↦ by
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  apply Complex.ext <;>
    simp [blochMatrix_def, blochQuadForm, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul, hre, him] <;> ring

private lemma mul_blochQuadForm_eq (x₁ x₂ x₃ : ℝ) (v : Fin 2 → ℂ) :
    (1 / 2 + x₃) * blochQuadForm x₁ x₂ x₃ v =
      ((1 / 2 + x₃) * (v 0).re + x₁ * (v 1).re + x₂ * (v 1).im) ^ 2 +
        ((1 / 2 + x₃) * (v 0).im + x₁ * (v 1).im - x₂ * (v 1).re) ^ 2 +
        (1 / 4 - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) * ((v 1).re ^ 2 + (v 1).im ^ 2) := by
  rw [blochQuadForm]; ring

/-- Bloch ball characterization of quantum states: `blochMatrix p₁ p₂ p₃` is positive semidefinite
if and only if $(p_1 - \frac{1}{2})^2 + (p_2 - \frac{1}{2})^2 + (p_3 - \frac{1}{2})^2 \le
\frac{1}{4}$. -/
theorem blochMatrix_posSemidef_iff (p₁ p₂ p₃ : ℝ) :
    (blochMatrix p₁ p₂ p₃).PosSemidef ↔
      (p₁ - 1 / 2) ^ 2 + (p₂ - 1 / 2) ^ 2 + (p₃ - 1 / 2) ^ 2 ≤ 1 / 4 := by
  set x₁ := p₁ - 1 / 2
  set x₂ := p₂ - 1 / 2
  set x₃ := p₃ - 1 / 2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun hle ↦ ⟨blochMatrix_isHermitian p₁ p₂ p₃, fun v ↦ ?_⟩⟩
  · have h1 := hpos ![-(x₁ - Complex.I * x₂), 1 / 2 + x₃]
    have h2 := hpos ![1 / 2 - x₃, -(x₁ + Complex.I * x₂)]
    rw [dotProduct_mulVec_blochMatrix, Complex.zero_le_real] at h1 h2
    have e1 : blochQuadForm x₁ x₂ x₃ ![-(x₁ - Complex.I * x₂), 1 / 2 + x₃] =
        (1 / 2 + x₃) * (1 / 4 - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) := by simp [blochQuadForm]; ring
    have e2 : blochQuadForm x₁ x₂ x₃ ![1 / 2 - x₃, -(x₁ + Complex.I * x₂)] =
        (1 / 2 - x₃) * (1 / 4 - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2)) := by simp [blochQuadForm]; ring
    linarith
  · rw [dotProduct_mulVec_blochMatrix, Complex.zero_le_real]
    by_cases h0 : 1 / 2 + x₃ = 0
    · have hx3 : x₃ = -1 / 2 := by linarith
      have hx12 : x₁ ^ 2 + x₂ ^ 2 ≤ 0 := by nlinarith
      have hx1 : x₁ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂]
      have hx2 : x₂ = 0 := by nlinarith [sq_nonneg x₁, sq_nonneg x₂]
      dsimp only [x₁, x₂, x₃] at h0 hx1 hx2 hx3
      rw [blochQuadForm, h0, hx1, hx2, hx3]; ring_nf; positivity
    · have hgt : 0 < 1 / 2 + x₃ :=
        lt_of_le_of_ne (by nlinarith [sq_nonneg x₁, sq_nonneg x₂]) (Ne.symm h0)
      have hmul : 0 ≤ (1 / 2 + x₃) * blochQuadForm x₁ x₂ x₃ v := by
        rw [mul_blochQuadForm_eq]
        have hr : 0 ≤ 1 / 4 - (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2) := sub_nonneg.mpr hle
        positivity
      exact nonneg_of_mul_nonneg_right hmul hgt

/-- Determinant of `blochMatrix p₁ p₂ p₃` equals $\frac{1}{4} - \|p - \frac{1}{2}\|^2$. -/
lemma blochMatrix_det (p₁ p₂ p₃ : ℝ) :
    (blochMatrix p₁ p₂ p₃).det =
      ((1 / 4 - ((p₁ - 1 / 2) ^ 2 + (p₂ - 1 / 2) ^ 2 + (p₃ - 1 / 2) ^ 2) : ℝ) : ℂ) := by
  simp [Matrix.det_fin_two, blochMatrix_def, Matrix.smul_apply, smul_eq_mul]
  ring_nf; simp [Complex.I_sq]; ring

/-- Mixed-state interior characterization: `blochMatrix p₁ p₂ p₃` is strictly positive definite
if and only if $(p_1 - \frac{1}{2})^2 + (p_2 - \frac{1}{2})^2 + (p_3 - \frac{1}{2})^2 <
\frac{1}{4}$. -/
theorem blochMatrix_posDef_iff (p₁ p₂ p₃ : ℝ) :
    (blochMatrix p₁ p₂ p₃).PosDef ↔
      (p₁ - 1 / 2) ^ 2 + (p₂ - 1 / 2) ^ 2 + (p₃ - 1 / 2) ^ 2 < 1 / 4 := by
  refine ⟨fun h ↦ ?_, fun hlt ↦ ?_⟩
  · have hPSD := (blochMatrix_posSemidef_iff p₁ p₂ p₃).mp h.posSemidef
    have hdet := h.posSemidef.posDef_iff_det_ne_zero.mp h
    rw [blochMatrix_det, Complex.ofReal_ne_zero] at hdet
    exact lt_of_le_of_ne hPSD (fun heq ↦ hdet (by linarith))
  · refine ((blochMatrix_posSemidef_iff p₁ p₂ p₃).mpr hlt.le).posDef_iff_det_ne_zero.mpr ?_
    rw [blochMatrix_det, Complex.ofReal_ne_zero]; linarith

/-- Bloch ball and sphere theorem for arbitrary density matrices $\rho \in M_2(\mathbb{C})$. -/
theorem density_matrix_bloch_sphere {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hPSD : ρ.PosSemidef)
    (hTr : ρ.trace = 1) :
    (pauliTomogramReal ρ 0 - 1 / 2) ^ 2 + (pauliTomogramReal ρ 1 - 1 / 2) ^ 2 +
        (pauliTomogramReal ρ 2 - 1 / 2) ^ 2 ≤ 1 / 4 ∧
      (ρ * ρ = ρ ↔ (pauliTomogramReal ρ 0 - 1 / 2) ^ 2 + (pauliTomogramReal ρ 1 - 1 / 2) ^ 2 +
        (pauliTomogramReal ρ 2 - 1 / 2) ^ 2 = 1 / 4) := by
  have hBloch : ρ = blochMatrix (pauliTomogramReal ρ 0) (pauliTomogramReal ρ 1)
      (pauliTomogramReal ρ 2) := bloch_reconstruction_real hPSD.isHermitian hTr
  refine ⟨?_, ?_⟩
  · rw [← blochMatrix_posSemidef_iff, ← hBloch]; exact hPSD
  · conv_lhs => rw [hBloch]
    exact blochMatrix_mul_self_eq_self_iff _ _ _

/-- Explicit mixed-state witness at $(1/2, 1/2, 1/2)$ yielding $\frac{1}{2}\mathbf{1}$. -/
def blochMixedWitness : Matrix (Fin 2) (Fin 2) ℂ := blochMatrix (1 / 2) (1 / 2) (1 / 2)

lemma blochMixedWitness_eq : blochMixedWitness = (1 / 2 : ℂ) • 1 := by
  simp [blochMixedWitness, blochMatrix_def]

lemma blochMixedWitness_is_strictly_mixed :
    blochMixedWitness.PosSemidef ∧ blochMixedWitness.PosDef ∧ blochMixedWitness.trace = 1 ∧
      (1 / 2 - 1 / 2 : ℝ) ^ 2 + (1 / 2 - 1 / 2 : ℝ) ^ 2 + (1 / 2 - 1 / 2 : ℝ) ^ 2 < 1 / 4 ∧
      blochMixedWitness * blochMixedWitness ≠ blochMixedWitness := by
  have hlt : (1 / 2 - 1 / 2 : ℝ) ^ 2 + (1 / 2 - 1 / 2 : ℝ) ^ 2 + (1 / 2 - 1 / 2 : ℝ) ^ 2 <
      1 / 4 := by norm_num
  refine ⟨(blochMatrix_posSemidef_iff _ _ _).mpr hlt.le,
    (blochMatrix_posDef_iff _ _ _).mpr hlt, blochMatrix_trace _ _ _, hlt, ?_⟩
  change ¬ (blochMatrix (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) *
    blochMatrix (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) =
    blochMatrix (1 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ))
  rw [blochMatrix_mul_self_eq_self_iff]; norm_num

/-- Explicit uncorrelated probability triple $(1, 1, 1) \in [0, 1]^3$ lying outside the Bloch ball.
-/
lemma bloch_uncorrelated_cube_not_posSemidef :
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ ¬ (blochMatrix 1 1 1).PosSemidef := by
  refine ⟨by norm_num, ?_⟩
  rw [blochMatrix_posSemidef_iff]; norm_num

end QubitBlochReconstruction

section QubitMutuallyUnbiasedBases

/-- A family $B : \mathrm{Fin}\,m \to \mathrm{OrthonormalBasis}\,(\mathrm{Fin}\,n)\,\mathbb{C}\,
\mathbb{C}^n$ is mutually unbiased if $|\langle B_r(j), B_s(k) \rangle|^2 = 1/n$ for all $r \ne s$
and all $j, k$. -/
def IsMutuallyUnbiased {n m : ℕ}
    (B : Fin m → OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) : Prop :=
  ∀ r s : Fin m, r ≠ s → ∀ j k : Fin n, ‖⟪B r j, B s k⟫_ℂ‖ ^ 2 = (1 : ℝ) / n

lemma isMutuallyUnbiased_def {n m : ℕ}
    (B : Fin m → OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    IsMutuallyUnbiased B =
      (∀ r s : Fin m, r ≠ s → ∀ j k : Fin n, ‖⟪B r j, B s k⟫_ℂ‖ ^ 2 = (1 : ℝ) / n) := by rfl

@[simp, grind =]
lemma isMutuallyUnbiased_iff {n m : ℕ}
    (B : Fin m → OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n))) :
    IsMutuallyUnbiased B ↔
      ∀ r s : Fin m, r ≠ s → ∀ j k : Fin n, ‖⟪B r j, B s k⟫_ℂ‖ ^ 2 = (1 : ℝ) / n := Iff.rfl

/-- Orthonormal vector pairs for the three Pauli eigenbases ($\sigma_3, \sigma_1, \sigma_2$). -/
def pauliMUBVec : Fin 3 → Fin 2 → EuclideanSpace ℂ (Fin 2)
  | 0, 0 => WithLp.toLp 2 ![1, 0]
  | 0, 1 => WithLp.toLp 2 ![0, 1]
  | 1, 0 => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, (Real.sqrt 2 : ℂ)⁻¹]
  | 1, 1 => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -(Real.sqrt 2 : ℂ)⁻¹]
  | 2, 0 => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, Complex.I * (Real.sqrt 2 : ℂ)⁻¹]
  | 2, 1 => WithLp.toLp 2 ![(Real.sqrt 2 : ℂ)⁻¹, -Complex.I * (Real.sqrt 2 : ℂ)⁻¹]

/-- Each Pauli eigenbasis `pauliMUBVec r` is orthonormal. -/
lemma orthonormal_pauliMUBVec (r : Fin 3) : Orthonormal ℂ (pauliMUBVec r) := by
  have hI2 : (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) =
      -1 / 2 := by
    ring_nf; rw [Complex.I_sq, inv_sqrt_two_sq]; norm_num
  rw [orthonormal_iff_ite]
  intro j k
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  fin_cases r <;> fin_cases j <;> fin_cases k <;>
    simp only [pauliMUBVec, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
      RCLike.star_def, map_zero, map_one, map_neg, map_mul, map_inv₀, Complex.conj_I,
      Complex.conj_ofReal, neg_mul, mul_neg, neg_neg, inv_sqrt_two_mul_self, hI2] <;>
    split_ifs with h <;>
    first
    | exact absurd h (by decide)
    | norm_num

/-- Each Pauli eigenbasis `pauliMUBVec r` spans $\mathbb{C}^2$. -/
lemma span_pauliMUBVec (r : Fin 3) : ⊤ ≤ Submodule.span ℂ (Set.range (pauliMUBVec r)) := by
  intro x _
  have hmem : ∀ j : Fin 2, pauliMUBVec r j ∈ Submodule.span ℂ (Set.range (pauliMUBVec r)) :=
    fun j ↦ Submodule.subset_span ⟨j, rfl⟩
  have hhalf : ∀ a b : ℂ, (a + b) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (a - b) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = a := fun a b ↦ by
    simp only [mul_assoc, inv_sqrt_two_mul_self]; ring
  have hhalf' : ∀ a b : ℂ, (a + b) * (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ +
      (a - b) * (Real.sqrt 2 : ℂ)⁻¹ * -(Real.sqrt 2 : ℂ)⁻¹ = b := fun a b ↦ by
    simp only [mul_neg, mul_assoc, inv_sqrt_two_mul_self]; ring
  fin_cases r <;> dsimp
  · have hx : x = x 0 • pauliMUBVec 0 0 + x 1 • pauliMUBVec 0 1 := by
      ext i; fin_cases i <;> simp [pauliMUBVec]
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1))
  · have hx : x = ((x 0 + x 1) * (Real.sqrt 2 : ℂ)⁻¹) • pauliMUBVec 1 0 +
        ((x 0 - x 1) * (Real.sqrt 2 : ℂ)⁻¹) • pauliMUBVec 1 1 := by
      ext i; fin_cases i <;> dsimp [pauliMUBVec]
      · exact (hhalf (x.ofLp 0) (x.ofLp 1)).symm
      · exact (hhalf' (x.ofLp 0) (x.ofLp 1)).symm
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1))
  · have hx : x = ((x 0 - Complex.I * x 1) * (Real.sqrt 2 : ℂ)⁻¹) • pauliMUBVec 2 0 +
        ((x 0 + Complex.I * x 1) * (Real.sqrt 2 : ℂ)⁻¹) • pauliMUBVec 2 1 := by
      ext i; fin_cases i <;> dsimp [pauliMUBVec]
      · simpa [sub_eq_add_neg] using (hhalf (x.ofLp 0) (-Complex.I * x.ofLp 1)).symm
      · have h2 : (x.ofLp 0 - Complex.I * x.ofLp 1) * (Real.sqrt 2 : ℂ)⁻¹ *
              (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) +
              (x.ofLp 0 + Complex.I * x.ofLp 1) * (Real.sqrt 2 : ℂ)⁻¹ *
                (-Complex.I * (Real.sqrt 2 : ℂ)⁻¹) = x.ofLp 1 := by
            ring_nf; rw [Complex.I_sq, inv_sqrt_two_sq]; ring
        exact h2.symm
    rw [hx]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hmem 0)) (Submodule.smul_mem _ _ (hmem 1))

/-- The three Pauli eigenbases bundled as a `Fin 3`-indexed family of `OrthonormalBasis`es of
$\mathbb{C}^2$. -/
def pauliMUB (r : Fin 3) : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
  OrthonormalBasis.mk (orthonormal_pauliMUBVec r) (span_pauliMUBVec r)

@[simp]
lemma pauliMUB_apply (r : Fin 3) (j : Fin 2) : pauliMUB r j = pauliMUBVec r j :=
  congrFun (OrthonormalBasis.coe_mk (orthonormal_pauliMUBVec r) (span_pauliMUBVec r)) j

/-- The three Pauli eigenbases `pauliMUB` form a mutually unbiased family on $\mathbb{C}^2$:
$|\langle B_r(j), B_s(k) \rangle|^2 = 1/2$ for all $r \ne s$. -/
theorem isMutuallyUnbiased_pauliMUB : IsMutuallyUnbiased pauliMUB := by
  rw [isMutuallyUnbiased_iff]
  intro r s hrs j k
  rw [← Complex.normSq_eq_norm_sq]
  simp only [pauliMUB_apply]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hdiv1 : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by ring_nf; rw [h2]; norm_num
  have hdiv3 : (2⁻¹ : ℝ) * 2⁻¹ + 2⁻¹ * 2⁻¹ = 2⁻¹ := by norm_num
  fin_cases r <;> fin_cases s <;> simp at hrs
  all_goals
    fin_cases j <;> fin_cases k <;>
      simp [pauliMUBVec, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Complex.normSq_apply, hdiv1, hdiv3]

lemma sigma3_mulVec_pauliMUB_zero :
    sigma3 *ᵥ (pauliMUB 0 0).ofLp = (1 : ℂ) • (pauliMUB 0 0).ofLp := by
  ext i; fin_cases i <;> simp [pauliMUBVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma sigma3_mulVec_pauliMUB_one :
    sigma3 *ᵥ (pauliMUB 0 1).ofLp = (-1 : ℂ) • (pauliMUB 0 1).ofLp := by
  ext i; fin_cases i <;> simp [pauliMUBVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma sigma1_mulVec_pauliMUB_zero :
    sigma1 *ᵥ (pauliMUB 1 0).ofLp = (1 : ℂ) • (pauliMUB 1 0).ofLp := by
  ext i; fin_cases i <;> simp [pauliMUBVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma sigma1_mulVec_pauliMUB_one :
    sigma1 *ᵥ (pauliMUB 1 1).ofLp = (-1 : ℂ) • (pauliMUB 1 1).ofLp := by
  ext i; fin_cases i <;> simp [pauliMUBVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
lemma sigma2_mulVec_pauliMUB_zero :
    sigma2 *ᵥ (pauliMUB 2 0).ofLp = (1 : ℂ) • (pauliMUB 2 0).ofLp := by
  ext i; fin_cases i <;> simp [pauliMUBVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf; simp [Complex.I_sq]
lemma sigma2_mulVec_pauliMUB_one :
    sigma2 *ᵥ (pauliMUB 2 1).ofLp = (-1 : ℂ) • (pauliMUB 2 1).ofLp := by
  ext i; fin_cases i <;> simp [pauliMUBVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring_nf; simp [Complex.I_sq]

/-- Bridge between the Pauli MUB eigenprojectors and the tomographic projectors
$\{P_1, P_2, P_3, P_4\}$. -/
lemma rankOneMatrix_pauliMUB_eq_qubitProj :
    rankOneMatrix (pauliMUB 0 0) (pauliMUB 0 0) = qubitProj 0 ∧
      rankOneMatrix (pauliMUB 0 1) (pauliMUB 0 1) = qubitProj 1 ∧
      rankOneMatrix (pauliMUB 1 0) (pauliMUB 1 0) = qubitProj 2 ∧
      rankOneMatrix (pauliMUB 2 0) (pauliMUB 2 0) = qubitProj 3 := by
  have h0 : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (2⁻¹ : ℂ) := by
    rw [inv_sqrt_two_mul_self]; norm_num
  have h1 : -((Real.sqrt 2 : ℂ)⁻¹ * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) =
      -Complex.I / 2 := by
    rw [← mul_assoc, mul_comm _ Complex.I, mul_assoc, inv_sqrt_two_mul_self]; ring
  have h2 : (Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = Complex.I / 2 := by
    rw [mul_assoc, inv_sqrt_two_mul_self]; ring
  have h3 : -((Complex.I * (Real.sqrt 2 : ℂ)⁻¹) * (Complex.I * (Real.sqrt 2 : ℂ)⁻¹)) =
      (2⁻¹ : ℂ) := by
    ring_nf; rw [Complex.I_sq, inv_sqrt_two_sq]; norm_num
  simp only [pauliMUB_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMUBVec, rankOneMatrix_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMUBVec, rankOneMatrix_apply]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMUBVec, rankOneMatrix_apply, h0]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMUBVec, rankOneMatrix_apply, h0, h1, h2, h3]

end QubitMutuallyUnbiasedBases

section QubitSICPOVM

/-- Single-qubit SIC-POVM operators
$P_j = \frac{1}{4}(\mathbf{1} + \vec{a}_j \cdot \vec{\sigma})$ associated to four vectors
$a : \mathrm{Fin}\,4 \to \mathbb{R}^3$. -/
def sicPOVM (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • (1 + ∑ m : Fin 3, (a j m : ℂ) • pauliVec m)

lemma sicPOVM_def (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    sicPOVM a j = (1 / 4 : ℂ) • (1 + ∑ m : Fin 3, (a j m : ℂ) • pauliVec m) := by rfl
lemma sicPOVM_isHermitian (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    (sicPOVM a j).IsHermitian := by
  rw [sicPOVM_def]
  have hSum : (∑ m : Fin 3, (a j m : ℂ) • pauliVec m).IsHermitian :=
    isSelfAdjoint_sum Finset.univ fun m _ ↦
      (pauliVec_isHermitian m).smul (isSelfAdjoint_ofReal _)
  exact (Matrix.isHermitian_one.add hSum).smul (by simp)
@[simp] lemma sicPOVM_trace (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j : Fin 4) :
    (sicPOVM a j).trace = 1 / 2 := by
  rw [sicPOVM_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin,
    Matrix.trace_sum]
  simp only [Matrix.trace_smul, pauliVec_trace, smul_eq_mul]
  norm_num

private lemma sicPOVM_mul_sicPOVM (a : Fin 4 → EuclideanSpace ℝ (Fin 3)) (j k : Fin 4) :
    sicPOVM a j * sicPOVM a k =
      (1 / 16 : ℂ) • (1 + ∑ m : Fin 3, ((a j m + a k m : ℝ) : ℂ) • pauliVec m +
        (∑ m : Fin 3, (a j m : ℂ) • pauliVec m) * (∑ m : Fin 3, (a k m : ℂ) • pauliVec m)) := by
  rw [sicPOVM_def, sicPOVM_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h1 : (1 / 4 : ℂ) * (1 / 4 : ℂ) = 1 / 16 := by norm_num
  rw [h1]; congr 1
  simp only [add_mul, mul_add, one_mul, mul_one, Complex.ofReal_add, ← add_assoc, add_smul]
  rw [add_assoc 1, ← Finset.sum_add_distrib]

private lemma sum_pauliVec_mul_sum_pauliVec (u v : EuclideanSpace ℝ (Fin 3)) :
    (∑ m : Fin 3, (u m : ℂ) • pauliVec m) * (∑ m : Fin 3, (v m : ℂ) • pauliVec m) =
      (⟪u, v⟫_ℝ : ℂ) • 1 +
        Complex.I • ((u 1 * v 2 - u 2 * v 1 : ℝ) • sigma1 +
          (u 2 * v 0 - u 0 * v 2 : ℝ) • sigma2 +
          (u 0 * v 1 - u 1 * v 0 : ℝ) • sigma3) := by
  have hinner : (⟪u, v⟫_ℝ : ℂ) = (u 0 : ℂ) * v 0 + (u 1 : ℂ) * v 1 + (u 2 : ℂ) * v 2 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, mul_comm]
  rw [hinner]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      smul_eq_mul] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

lemma sicPOVM_mul_self (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) (j : Fin 4) :
    sicPOVM a j * sicPOVM a j = (1 / 2 : ℂ) • sicPOVM a j := by
  rw [sicPOVM_mul_sicPOVM, sum_pauliVec_mul_sum_pauliVec, ha j j, ite_eq_left rfl]
  have hcross : ((a j 1 * a j 2 - a j 2 * a j 1 : ℝ) • sigma1 +
      (a j 2 * a j 0 - a j 0 * a j 2 : ℝ) • sigma2 +
      (a j 0 * a j 1 - a j 1 * a j 0 : ℝ) • sigma3) = 0 := by
    simp [mul_comm]
  rw [hcross, smul_zero, add_zero]
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_add, add_smul, Finset.sum_add_distrib,
    sicPOVM_def, smul_smul]
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (∑ x : Fin 3, (a j x : ℂ) • pauliVec x + ∑ x : Fin 3, (a j x : ℂ) • pauliVec x) + 1 =
      (2 : ℂ) • (1 + ∑ x : Fin 3, (a j x : ℂ) • pauliVec x) := by
    rw [← two_smul ℂ (∑ x : Fin 3, (a j x : ℂ) • pauliVec x),
      add_comm _ (1 : Matrix _ _ ℂ), ← add_assoc, ← two_smul ℂ (1 : Matrix _ _ ℂ), ← smul_add]
  rw [h1, smul_smul]; norm_num

lemma sicPOVM_posSemidef (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) (j : Fin 4) :
    (sicPOVM a j).PosSemidef := by
  have hmul : (2 : ℂ) • ((sicPOVM a j)ᴴ * sicPOVM a j) = sicPOVM a j := by
    rw [(sicPOVM_isHermitian a j).eq, sicPOVM_mul_self a ha j, smul_smul]; norm_num
  rw [← hmul]
  exact (Matrix.posSemidef_conjTranspose_mul_self (sicPOVM a j)).smul (by norm_num)

lemma sum_sicPOVM_vecs_eq_zero (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) :
    ∑ j : Fin 4, a j = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, ha]
  norm_num [Fin.sum_univ_four]

/-- Completeness of the qubit SIC-POVM: $\sum_{j=1}^4 P_j = \mathbf{1}$. -/
theorem sum_sicPOVM_eq_one (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) :
    ∑ j : Fin 4, sicPOVM a j = 1 := by
  have hsumVec : ∀ m : Fin 3, ∑ j : Fin 4, a j m = 0 := fun m ↦ by
    simpa [PiLp.add_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v m) (sum_sicPOVM_vecs_eq_zero a ha)
  simp only [sicPOVM_def, ← Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_comm]
  have hpauli : ∑ x : Fin 3, ∑ x_1 : Fin 4, (a x_1 x : ℂ) • pauliVec x = 0 :=
    Finset.sum_eq_zero fun m _ ↦ by
      rw [← Finset.sum_smul, ← Complex.ofReal_sum, hsumVec m, Complex.ofReal_zero, zero_smul]
  rw [hpauli, add_zero, ← Nat.cast_smul_eq_nsmul ℂ 4, smul_smul]; norm_num

/-- Symmetry of the qubit SIC-POVM:
$\mathrm{Tr}(P_j P_k) = \frac{1}{4}\delta_{jk} + \frac{1}{12}(1 - \delta_{jk})$. -/
theorem trace_sicPOVM_mul (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) (j k : Fin 4) :
    (sicPOVM a j * sicPOVM a k).trace = if j = k then 1 / 4 else 1 / 12 := by
  rw [sicPOVM_mul_sicPOVM, sum_pauliVec_mul_sum_pauliVec, ha j k]
  simp only [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, Matrix.trace_one,
    Fintype.card_fin, pauliVec_trace, smul_eq_mul]
  split_ifs <;> norm_num

lemma hsInner_sicPOVM (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) (j k : Fin 4) :
    hsInner (sicPOVM a j) (sicPOVM a k) = if j = k then 1 / 4 else 1 / 12 := by
  rw [hsInner_eq_trace_mul_of_isHermitian (sicPOVM_isHermitian a j), trace_sicPOVM_mul a ha j k]
lemma sicPOVM_frame_potential (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) :
    ∑ j : Fin 4, ∑ k : Fin 4, ‖hsInner (sicPOVM a j) (sicPOVM a k)‖ ^ 2 = (1 : ℝ) / 3 := by
  simp_rw [hsInner_sicPOVM a ha]; norm_num [Fin.sum_univ_four]

/-- Tight-frame coordinate identity: $\sum_{j=1}^4 a_{jm} a_{jk} = \frac{4}{3} \delta_{mk}$. -/
lemma sicPOVM_coord_tight_frame (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) (m k : Fin 3) :
    ∑ j : Fin 4, a j m * a j k = if m = k then (4 : ℝ) / 3 else 0 := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of (fun r s ↦ ∑ j : Fin 4, a j r * a j s)
  have hsumVec : ∀ r : Fin 3, ∑ j : Fin 4, a j r = 0 := fun r ↦ by
    simpa [PiLp.add_apply] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v r) (sum_sicPOVM_vecs_eq_zero a ha)
  have hM2 : M * M = (4 / 3 : ℝ) • M := by
    ext r s
    simp only [M, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc
      ∑ l : Fin 3, (∑ j : Fin 4, a j r * a j l) * (∑ i : Fin 4, a i l * a i s)
          = ∑ j : Fin 4, ∑ i : Fin 4, a j r * ⟪a j, a i⟫_ℝ * a i s := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3)))]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
            ring
      _ = ∑ j : Fin 4, ∑ i : Fin 4,
            ((if j = i then (4 / 3 : ℝ) * (a j r * a i s) else 0) -
              (1 / 3 : ℝ) * (a j r * a i s)) :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
              rw [ha j i]; split_ifs <;> ring
      _ = (4 / 3 : ℝ) * ∑ j : Fin 4, a j r * a j s := by
            simp_rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
              ← Finset.mul_sum]
            simp only [hsumVec s, mul_zero, Finset.sum_const_zero, sub_zero]
  have hMtr : M.trace = 4 := by
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]; rw [Finset.sum_comm]
    have hnorm : ∀ j : Fin 4, ∑ x : Fin 3, a j x * a j x = 1 := fun j ↦ by
      have hj := ha j j
      rw [ite_eq_left rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hj
      simpa [Fin.sum_univ_three] using hj
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    norm_num
  let B : Matrix (Fin 3) (Fin 3) ℝ := 1 - (3 / 4 : ℝ) • M
  have hBT : Bᵀ = B := by
    ext r s; simp only [B, M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, eq_comm, mul_comm]
  have hB2 : Bᵀ * B = B := by
    rw [hBT, sub_mul, one_mul, mul_sub, mul_one, Matrix.smul_mul, Matrix.mul_smul, hM2, smul_smul]
    ext r s; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hBtr : (Bᵀ * B).trace = 0 := by
    rw [hB2]; simp [B, Matrix.trace_sub, Matrix.trace_smul, hMtr]
  have hBsum : ∑ r : Fin 3, ∑ s : Fin 3, B r s ^ 2 = 0 := by
    rw [← hBtr, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, sq]; rw [Finset.sum_comm]
  have hmk : B m k = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (B m j))).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg (B i j))).mp hBsum m (Finset.mem_univ m))
      k (Finset.mem_univ k))
  simp only [B, M, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul] at hmk
  by_cases h : m = k <;> simp [h] at hmk ⊢ <;> linarith

/-- Informational completeness and explicit SIC-POVM reconstruction formula: for every
$\rho \in M_2(\mathbb{C})$,
$\rho = \sum_{j=1}^4 \left(6\,\mathrm{Tr}(P_j \rho) - \mathrm{Tr}(\rho)\right) P_j$. -/
theorem sicPOVM_reconstruction (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ρ = ∑ j : Fin 4, (6 * (sicPOVM a j * ρ).trace - ρ.trace) • sicPOVM a j := by
  have hsumVec : ∀ m : Fin 3, ∑ j : Fin 4, (a j m : ℂ) = 0 := fun m ↦ by
    simpa [PiLp.add_apply, Complex.ofReal_sum] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v m : ℂ)) (sum_sicPOVM_vecs_eq_zero a ha)
  have htight : ∀ m k : Fin 3,
      ∑ j : Fin 4, (a j m : ℂ) * (a j k : ℂ) = if m = k then (4 : ℂ) / 3 else 0 := by
    intro m k
    have h := congrArg (Complex.ofReal : ℝ → ℂ) (sicPOVM_coord_tight_frame a ha m k)
    rw [apply_ite Complex.ofReal] at h
    simpa using h
  have hcoeff : ∀ j : Fin 4, 6 * (sicPOVM a j * ρ).trace - ρ.trace =
      (1 / 2 : ℂ) * ρ.trace + (3 / 2 : ℂ) * ∑ m : Fin 3, (a j m : ℂ) * (pauliVec m * ρ).trace :=
      fun j ↦ by
    rw [sicPOVM_def, Matrix.smul_mul, add_mul, one_mul, Finset.sum_mul, Matrix.trace_smul,
      Matrix.trace_add, Matrix.trace_sum]
    simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]; ring
  simp_rw [hcoeff, sicPOVM_def, smul_comm _ (1 / 4 : ℂ)]
  rw [← Finset.smul_sum]
  have h1 : ∑ j : Fin 4, ((1 / 2 : ℂ) * ρ.trace + (3 / 2 : ℂ) * ∑ m : Fin 3,
        (a j m : ℂ) * (pauliVec m * ρ).trace) •
      (1 + ∑ k : Fin 3, (a j k : ℂ) • pauliVec k) =
      (2 : ℂ) • ρ.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (2 : ℂ) • ∑ k : Fin 3, (pauliVec k * ρ).trace • pauliVec k := by
    simp only [add_smul, smul_add, add_mul, Finset.sum_add_distrib, Finset.smul_sum,
      Finset.mul_sum, Finset.sum_smul, smul_smul]
    have s1 : ∑ j : Fin 4, ((1 / 2 : ℂ) * ρ.trace) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        (2 : ℂ) • ρ.trace • 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ 4, smul_smul]
      congr 1; ring
    have s2 : ∑ j : Fin 4, ∑ k : Fin 3, (((1 / 2 : ℂ) * ρ.trace) * (a j k : ℂ)) • pauliVec k =
        0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp_rw [mul_comm ((1 / 2 : ℂ) * ρ.trace) _, ← smul_smul, ← Finset.sum_smul, hsumVec k,
        zero_smul]
    have s3 : ∑ j : Fin 4, ∑ m : Fin 3, ((3 / 2 : ℂ) * ((a j m : ℂ) *
        (pauliVec m * ρ).trace)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      have hfac : ∀ j : Fin 4, (3 / 2 : ℂ) * ((a j m : ℂ) * (pauliVec m * ρ).trace) =
          (a j m : ℂ) * ((3 / 2 : ℂ) * (pauliVec m * ρ).trace) := fun j ↦ by ring
      simp_rw [hfac, ← smul_smul, ← Finset.sum_smul, hsumVec m, zero_smul]
    have s4 : ∑ j : Fin 4, ∑ k : Fin 3, ∑ m : Fin 3, ((3 / 2 : ℂ) * ((a j m : ℂ) *
          (pauliVec m * ρ).trace) * (a j k : ℂ)) • pauliVec k =
        (2 : ℂ) • ∑ k : Fin 3, (pauliVec k * ρ).trace • pauliVec k := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4))), Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 4)))]
      have hterm : ∀ m : Fin 3, ∑ j : Fin 4, ((3 / 2 : ℂ) * ((a j m : ℂ) *
            (pauliVec m * ρ).trace) * (a j k : ℂ)) • pauliVec k =
          ((3 / 2 : ℂ) * (pauliVec m * ρ).trace *
            ∑ j : Fin 4, (a j m : ℂ) * (a j k : ℂ)) • pauliVec k := fun m ↦ by
        rw [← Finset.sum_smul]; congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm, htight]
      simp only [mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
        ite_true, smul_smul]
      congr 1; ring
    simp_rw [Finset.sum_mul, Finset.sum_smul]
    rw [s1, s2, s3, s4, add_zero, zero_add]
    simp only [Finset.smul_sum, smul_smul]
  have hq2 : (1 / 4 : ℂ) * 2 = 1 / 2 := by norm_num
  rw [h1, smul_add]
  simp only [smul_smul, hq2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply, smul_eq_mul]
  · ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring_nf; rw [Complex.I_sq]; ring
  · ring

/-- The four SIC-POVM operators $\{P_1, P_2, P_3, P_4\}$ are $\mathbb{C}$-linearly independent. -/
theorem linearIndependent_sicPOVM (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) :
    LinearIndependent ℂ (sicPOVM a) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have htr : ∑ j : Fin 4, c j = 0 := by
    have h0 := congrArg Matrix.trace hc
    rw [Matrix.trace_sum, Matrix.trace_zero] at h0
    simp only [Matrix.trace_smul, sicPOVM_trace, smul_eq_mul, ← Finset.sum_mul] at h0
    exact mul_eq_zero.mp h0 |>.resolve_right (by norm_num)
  have hpauli : ∀ m : Fin 3, ∑ j : Fin 4, c j * (a j m : ℂ) = 0 := fun m ↦ by
    have h0 := congrArg (fun M ↦ (pauliVec m * M).trace) hc
    rw [mul_zero, Matrix.trace_zero, Finset.mul_sum, Matrix.trace_sum] at h0
    have hterm : ∀ j : Fin 4, (pauliVec m * (c j • sicPOVM a j)).trace =
        (1 / 2 : ℂ) * (c j * (a j m : ℂ)) := fun j ↦ by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
        ← hsInner_eq_trace_mul_of_isHermitian (pauliVec_isHermitian m), sicPOVM_def,
        hsInner_smul_right, hsInner_add_right]
      have h1 : hsInner (pauliVec m) (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
        rw [hsInner_def, Matrix.mul_one, (pauliVec_isHermitian m).eq, pauliVec_trace]
      have hsum : hsInner (pauliVec m) (∑ r : Fin 3, (a j r : ℂ) • pauliVec r) =
          ∑ r : Fin 3, (a j r : ℂ) * hsInner (pauliVec m) (pauliVec r) := by
        rw [hsInner_def, (pauliVec_isHermitian m).eq, Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hsInner_def,
          (pauliVec_isHermitian m).eq]
      rw [h1, zero_add, hsum]
      simp_rw [hsInner_pauliVec, mul_comm ((a j _ : ℂ))]
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      ring
    simp_rw [hterm, ← Finset.mul_sum] at h0
    exact mul_eq_zero.mp h0 |>.resolve_left (by norm_num)
  have hgram : (4 / 3 : ℂ) * c k = 0 := by
    calc
      (4 / 3 : ℂ) * c k = (4 / 3 : ℂ) * c k - (1 / 3 : ℂ) * ∑ j : Fin 4, c j := by
        rw [htr, mul_zero, sub_zero]
      _ = ∑ j : Fin 4, c j * (if j = k then (1 : ℂ) else -1 / 3) := by
        simp_rw [Fin.sum_univ_four]
        fin_cases k <;> simp <;> ring
      _ = ∑ j : Fin 4, c j * (⟪a j, a k⟫_ℝ : ℂ) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [ha j k]; split_ifs <;> push_cast <;> rfl
      _ = ∑ m : Fin 3, (∑ j : Fin 4, c j * (a j m : ℂ)) * (a k m : ℂ) := by
        simp_rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
          star_trivial, Complex.ofReal_add, Complex.ofReal_mul, mul_add, Finset.sum_add_distrib,
          Finset.sum_mul]
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
          exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp_rw [hpauli, zero_mul, Finset.sum_const_zero]
  exact mul_eq_zero.mp hgram |>.resolve_left (by norm_num)

/-- The four SIC-POVM operators $\{P_1, P_2, P_3, P_4\}$ span $M_2(\mathbb{C})$. -/
theorem span_sicPOVM_eq_top (a : Fin 4 → EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j k : Fin 4, ⟪a j, a k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3) :
    Submodule.span ℂ (Set.range (sicPOVM a)) = ⊤ := by
  rw [eq_top_iff]; intro ρ _; rw [sicPOVM_reconstruction a ha ρ]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Explicit regular tetrahedron unit vectors in $\mathbb{R}^3$ generating a qubit SIC-POVM. -/
def tetrahedronVecs : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]
  | 1 => WithLp.toLp 2 ![(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹]
  | 2 => WithLp.toLp 2 ![-(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹]
  | 3 => WithLp.toLp 2 ![-(Real.sqrt 3)⁻¹, -(Real.sqrt 3)⁻¹, (Real.sqrt 3)⁻¹]

lemma inner_tetrahedronVecs (j k : Fin 4) :
    ⟪tetrahedronVecs j, tetrahedronVecs k⟫_ℝ = if j = k then 1 else -(1 : ℝ) / 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  fin_cases j <;> fin_cases k <;>
    simp [tetrahedronVecs, real_inv_sqrt_three_mul_self] <;>
    norm_num

theorem sum_sicPOVM_tetrahedron_eq_one : ∑ j : Fin 4, sicPOVM tetrahedronVecs j = 1 :=
  sum_sicPOVM_eq_one tetrahedronVecs inner_tetrahedronVecs
theorem trace_sicPOVM_tetrahedron_mul (j k : Fin 4) :
    (sicPOVM tetrahedronVecs j * sicPOVM tetrahedronVecs k).trace =
      if j = k then 1 / 4 else 1 / 12 :=
  trace_sicPOVM_mul tetrahedronVecs inner_tetrahedronVecs j k
theorem sicPOVM_tetrahedron_reconstruction (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    ρ = ∑ j : Fin 4, (6 * (sicPOVM tetrahedronVecs j * ρ).trace - ρ.trace) •
      sicPOVM tetrahedronVecs j :=
  sicPOVM_reconstruction tetrahedronVecs inner_tetrahedronVecs ρ
theorem linearIndependent_sicPOVM_tetrahedron : LinearIndependent ℂ (sicPOVM tetrahedronVecs) :=
  linearIndependent_sicPOVM tetrahedronVecs inner_tetrahedronVecs

end QubitSICPOVM

attribute [nolint defsWithUnderscore] IsMutuallyUnbiased blochMatrix blochMixedWitness pauliMUB
  pauliMUBVec pauliMinusProj pauliPlusProj pauliTomogram pauliTomogramReal sicPOVM
  tetrahedronVecs

end Papers.arxiv_2205_00170
