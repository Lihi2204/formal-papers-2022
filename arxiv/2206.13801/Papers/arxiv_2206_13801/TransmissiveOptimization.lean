module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xie Xie, Chen He, Feifei Gao, Zhu Han, and Z. Jane Wang, "Joint Precoding for Active Intelligent
Transmitting Surface Empowered Outdoor-to-Indoor Communication in mmWave Cellular Networks",
arXiv:2206.13801 (v1), https://arxiv.org/abs/2206.13801. Original paper copyright (c) 2022 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2206_13801.WMMSEEquivalence

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Active Intelligent Transmitting Surface Coefficient Optimization and BCD Convergence

Formalizes the active intelligent transmitting surface (active-ITS) transmissive coefficient
matrix optimization subproblem via Hadamard-diagonal vectorization, the Schur product theorem,
price-penalized coordinate decomposition, closed-form element-wise alternate sequential
optimization (ASO) updates, and block coordinate descent (BCD) convergence and complexity analysis
for outdoor-to-indoor mmWave downlink communication.

## Main declarations

* `Papers.«arxiv-2206.13801».totalPrecodingCov`,
  `Papers.«arxiv-2206.13801».itsQuadWeightMatrix`,
  `Papers.«arxiv-2206.13801».itsIncidentCovMatrix`,
  `Papers.«arxiv-2206.13801».itsLinearCoeffMatrix`: condensed quadratic and linear coefficient
  matrices `W̃`, `D`, `T`, and `C` of the transmissive subproblem.
* `Papers.«arxiv-2206.13801».sum_trace_quad_eq_re_trace_D_mul_T`,
  `Papers.«arxiv-2206.13801».sum_trace_noise_eq_re_trace_D`,
  `Papers.«arxiv-2206.13801».sum_trace_itsPower_eq_re_trace_T`,
  `Papers.«arxiv-2206.13801».sum_trace_linear_eq_re_trace_C`,
  `Papers.«arxiv-2206.13801».sum_mmse_trace_eq_transmissive_obj_add_const`: trace condensation
  identities reducing the weighted MMSE sum to matrix traces in `Φ`.
* `Papers.«arxiv-2206.13801».itsHadamardKernel`,
  `Papers.«arxiv-2206.13801».itsLinearCoeffVec`,
  `Papers.«arxiv-2206.13801».transmissiveCoeffVec`,
  `Papers.«arxiv-2206.13801».itsHadamardKernel_posSemidef`,
  `Papers.«arxiv-2206.13801».itsHadamardKernel_isHermitian`: Hadamard-diagonal vectorization
  parameters `Ω = D ⊙ Tᵀ`, `c = diag(C)`, `φ_vec`, and the Schur product theorem proving
  positive semidefiniteness and Hermiticity of `Ω`.
* `Papers.«arxiv-2206.13801».itsVectorObj`, `Papers.«arxiv-2206.13801».itsPenalizedObj`,
  `Papers.«arxiv-2206.13801».itsElementResidual`,
  `Papers.«arxiv-2206.13801».itsElementSurrogateObj`,
  `Papers.«arxiv-2206.13801».itsElementConstTerm`,
  `Papers.«arxiv-2206.13801».itsPenalizedObj_eq_elementSurrogate_add_const`: vector objective
  `f(a, φ)`, price-penalized objective `h(a, φ)`, and exact coordinate decomposition at `n`.
* `Papers.«arxiv-2206.13801».optElementPhase`,
  `Papers.«arxiv-2206.13801».optElementPhase_minimizes_phaseTerm`,
  `Papers.«arxiv-2206.13801».optElementAmp`,
  `Papers.«arxiv-2206.13801».optElementAmpConstrained`,
  `Papers.«arxiv-2206.13801».optElementAmp_minimizes_surrogate`,
  `Papers.«arxiv-2206.13801».optElementAmpConstrained_minimizes_surrogate_ge_one`,
  `Papers.«arxiv-2206.13801».erratum_unit_numerator_amp_suboptimal`: closed-form optimal phase
  `φ_n^⋆ = arg(e_n) - π`, repaired closed-form optimal amplification `a_n^⋆` (restoring `‖e_n‖`
  in the numerator), active-constrained amplitude `max 1 a_n^⋆`, global optimality theorems, and a
  counterexample to the unit-numerator amplitude expression.
* `Papers.«arxiv-2206.13801».asoElementUpdate`,
  `Papers.«arxiv-2206.13801».asoElementUpdate_monotone`: coordinate-wise ASO update and monotone
  descent of the price-penalized objective.
* `Papers.«arxiv-2206.13801».bcdJointPrecodingStep`,
  `Papers.«arxiv-2206.13801».bcdJointPrecodingStep_monotone_wsr`,
  `Papers.«arxiv-2206.13801».bcdJointPrecodingSeq_monotone`,
  `Papers.«arxiv-2206.13801».bcdJointPrecodingSeq_converges`,
  `Papers.«arxiv-2206.13801».bcdIterationComplexity`: BCD outer-loop monotonic ascent, boundedness
  and convergence of weighted sum-rate iterates, and computational complexity order.

## Source correspondence

Corresponds to `2022June11Arxiv.tex` (`arXiv:2206.13801v1`),
Section III (`\label{sec3}`):
* Subsection III.C (*Transmissive Coefficient Matrix Optimization*, lines 454--637):
  `\mathcal{P}_{4}'` (`\eqref{p27}`--`\eqref{p29}`), Hadamard vectorization (`\eqref{p30}`,
  `\eqref{apbn}`), `\mathcal{P}_{4\mbox{-}1}` (`\eqref{p31p}`--`\eqref{p312}`), price-penalized
  formulation `\mathcal{P}_{4\mbox{-}1}'` (`\eqref{p31p_pen}`), coordinate decomposition
  (`\eqref{p32}`--`\eqref{p321}`), closed-form phase (`\eqref{phase}`) and amplitude
  (`\eqref{an}`), and Algorithm 3 (`\label{a3}`).
* Subsection III.D (*Convergence and Complexity Analysis*, lines 640--666): monotonic WSR ascent
  and convergence of Algorithm 4 (`\label{a4}`), and computational complexity order.

## Formalization notes

1. In `arXiv:2206.13801v1`, Subsection III.C (`\eqref{p27}` and `\eqref{p29}`), the linear matrix
   `C_k` is written `α_k κ H_k U_k F_k W_kᴴ G`, omitting the conjugate transpose on `G` (`Gᴴ` is
   required so `C_k` has dimensions `N × N` matching `Φ`).
2. In `arXiv:2206.13801v1`, Subsection III.C (`\eqref{an}`, line 606), the closed-form amplitude
   update is written `a_n = 1 / (δ^2 κ^2 D_{n,n} + Ω_{n,n} + η (T_{n,n} + δ^2 κ^2))`, omitting
   `‖e_n‖` from the numerator because line 603 reduces `2 Re {a_n θ_n^* e_n}` to `-2 a_n` instead
   of `-2 ‖e_n‖ a_n`. Restoring `‖e_n‖` in `optElementAmp` yields the exact global minimizer; see
   `erratum_unit_numerator_amp_suboptimal`.
3. In `arXiv:2206.13801v1`, Subsection III.C (line 570), the `n`-independent remainder `χ_n` is
   printed with `+ 2 Re {∑_{i ≠ n} a_i θ_i^* c_i}` instead of `- 2 Re {∑_{i ≠ n} a_i θ_i^* c_i}`.
-/

@[expose] public section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace Papers.arxiv_2206_13801

/-! ### 1. Private helper lemmas -/

section Helpers

private theorem ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.nonneg_iff.mpr ⟨by simpa using hr, by simp⟩

private theorem isHermitian_ofReal_smul {n : Type*} (r : ℝ) {A : Matrix n n ℂ}
    (hA : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA.eq]

private theorem isHermitian_sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).IsHermitian) : (∑ i ∈ s, f i).IsHermitian := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.isHermitian_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem posSemidef_sum {n ι : Type*} (s : Finset ι) (f : ι → Matrix n n ℂ)
    (hf : ∀ i ∈ s, (f i).PosSemidef) : (∑ i ∈ s, f i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Matrix.PosSemidef.zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem re_trace_conjTranspose_eq {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    Aᴴ.trace.re = A.trace.re := by
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]

private theorem re_phase_mul_complex (a φ : ℝ) (e : ℂ) :
    ((a : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) * e).re =
      a * ‖e‖ * Real.cos (Complex.arg e - φ) := by
  conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I e]
  have hprod :
      (a : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) *
        ((‖e‖ : ℂ) * Complex.exp ((Complex.arg e : ℂ) * Complex.I)) =
      ((a * ‖e‖ : ℝ) : ℂ) * Complex.exp (((Complex.arg e - φ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_mul_mul_comm, ← Complex.ofReal_mul, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hprod, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, Complex.I_im]
  ring

end Helpers

/-! ### 2. Condensed matrices and trace identities for the transmissive subproblem -/

section TraceCondensation

/-- Total transmit precoding covariance matrix `W̃ = ∑_i W_i W_iᴴ`. -/
def totalPrecodingCov {M_t K s : ℕ} (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    Matrix (Fin M_t) (Fin M_t) ℂ :=
  ∑ i : Fin K, W i * (W i)ᴴ

/-- Definitional equation for `totalPrecodingCov`. -/
theorem totalPrecodingCov_def {M_t K s : ℕ} (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    totalPrecodingCov W = ∑ i : Fin K, W i * (W i)ᴴ := rfl

/-- `totalPrecodingCov W` is Hermitian. -/
theorem totalPrecodingCov_isHermitian {M_t K s : ℕ}
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    (totalPrecodingCov W).IsHermitian :=
  isHermitian_sum Finset.univ _ fun i _ ↦ Matrix.isHermitian_mul_conjTranspose_self (W i)

/-- `totalPrecodingCov W` is positive semidefinite. -/
theorem totalPrecodingCov_posSemidef {M_t K s : ℕ}
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    (totalPrecodingCov W).PosSemidef :=
  posSemidef_sum Finset.univ _ fun i _ ↦ Matrix.posSemidef_self_mul_conjTranspose (W i)

/-- Quadratic weight matrix `D = ∑_k α_k H_k U_k F_k U_kᴴ H_kᴴ` at the active-ITS. -/
def itsQuadWeightMatrix {M_r N K s : ℕ} (α : Fin K → ℝ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, (α k : ℂ) • (H k * U k * F k * (U k)ᴴ * (H k)ᴴ)

/-- Definitional equation for `itsQuadWeightMatrix`. -/
theorem itsQuadWeightMatrix_def {M_r N K s : ℕ} (α : Fin K → ℝ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) :
    itsQuadWeightMatrix α H F U =
      ∑ k : Fin K, (α k : ℂ) • (H k * U k * F k * (U k)ᴴ * (H k)ᴴ) := rfl

/-- `itsQuadWeightMatrix` is Hermitian whenever each `F k` is Hermitian. -/
theorem itsQuadWeightMatrix_isHermitian {M_r N K s : ℕ} (α : Fin K → ℝ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).IsHermitian) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) :
    (itsQuadWeightMatrix α H F U).IsHermitian := by
  refine isHermitian_sum Finset.univ _ fun k _ ↦ isHermitian_ofReal_smul (α k) ?_
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hF k).eq,
    Matrix.mul_assoc]

/-- `itsQuadWeightMatrix` is positive semidefinite when `0 ≤ α k` and `(F k).PosSemidef`. -/
theorem itsQuadWeightMatrix_posSemidef {M_r N K s : ℕ} (α : Fin K → ℝ) (hα : ∀ k, 0 ≤ α k)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (hF : ∀ k, (F k).PosSemidef) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) :
    (itsQuadWeightMatrix α H F U).PosSemidef := by
  refine posSemidef_sum Finset.univ _ fun k _ ↦ ?_
  have hmul : H k * U k * F k * (U k)ᴴ * (H k)ᴴ = (H k * U k) * F k * (H k * U k)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hmul]
  exact ((hF k).mul_mul_conjTranspose_same (H k * U k)).smul (ofReal_nonneg_complex (hα k))

/-- Incident signal covariance matrix `T = κ^2 G W̃ Gᴴ` at the active-ITS. -/
def itsIncidentCovMatrix {M_t N K s : ℕ} (κ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ((κ ^ 2 : ℝ) : ℂ) • (G * totalPrecodingCov W * Gᴴ)

/-- Definitional equation for `itsIncidentCovMatrix`. -/
theorem itsIncidentCovMatrix_def {M_t N K s : ℕ} (κ : ℝ) (G : Matrix (Fin N) (Fin M_t) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    itsIncidentCovMatrix κ G W = ((κ ^ 2 : ℝ) : ℂ) • (G * totalPrecodingCov W * Gᴴ) := rfl

/-- `itsIncidentCovMatrix` is Hermitian. -/
theorem itsIncidentCovMatrix_isHermitian {M_t N K s : ℕ} (κ : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    (itsIncidentCovMatrix κ G W).IsHermitian := by
  refine isHermitian_ofReal_smul (κ ^ 2) ?_
  rw [Matrix.IsHermitian]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    (totalPrecodingCov_isHermitian W).eq, Matrix.mul_assoc]

/-- `itsIncidentCovMatrix` is positive semidefinite. -/
theorem itsIncidentCovMatrix_posSemidef {M_t N K s : ℕ} (κ : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    (itsIncidentCovMatrix κ G W).PosSemidef :=
  ((totalPrecodingCov_posSemidef W).mul_mul_conjTranspose_same G).smul
    (ofReal_nonneg_complex (sq_nonneg κ))

/-- Linear coefficient matrix `C = ∑_k α_k κ H_k U_k F_k W_kᴴ Gᴴ` (with `Gᴴ` repaired from
`\eqref{p27}`/`\eqref{p29}`). -/
def itsLinearCoeffMatrix {M_t M_r N K s : ℕ} (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ k : Fin K, ((α k * κ : ℝ) : ℂ) • (H k * U k * F k * (W k)ᴴ * Gᴴ)

/-- Definitional equation for `itsLinearCoeffMatrix`. -/
theorem itsLinearCoeffMatrix_def {M_t M_r N K s : ℕ} (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) :
    itsLinearCoeffMatrix κ α G H F U W =
      ∑ k : Fin K, ((α k * κ : ℝ) : ℂ) • (H k * U k * F k * (W k)ᴴ * Gᴴ) := rfl

/-- Trace condensation of the quartic signal-interference term (`\eqref{p28a}`). -/
theorem sum_trace_quad_eq_re_trace_D_mul_T {M_t M_r N K s : ℕ} (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (∑ k : Fin K,
      α k * κ ^ 2 *
        (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * totalPrecodingCov W * Gᴴ * Φᴴ * H k * U k).trace.re) =
      (Φᴴ * itsQuadWeightMatrix α H F U * Φ * itsIncidentCovMatrix κ G W).trace.re := by
  rw [itsQuadWeightMatrix_def, itsIncidentCovMatrix_def, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul,
    Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]
  have hcyc :
      (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * totalPrecodingCov W * Gᴴ * Φᴴ * H k * U k).trace =
      (Φᴴ * (H k * U k * F k * (U k)ᴴ * (H k)ᴴ) * Φ * (G * totalPrecodingCov W * Gᴴ)).trace := by
    rw [show F k * (U k)ᴴ * (H k)ᴴ * Φ * G * totalPrecodingCov W * Gᴴ * Φᴴ * H k * U k =
      (F k * (U k)ᴴ * (H k)ᴴ) * (Φ * (G * totalPrecodingCov W * Gᴴ) * Φᴴ * (H k * U k)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    rw [show Φ * (G * totalPrecodingCov W * Gᴴ) * Φᴴ * (H k * U k) * (F k * (U k)ᴴ * (H k)ᴴ) =
      (Φ * (G * totalPrecodingCov W * Gᴴ)) * (Φᴴ * (H k * U k * F k * (U k)ᴴ * (H k)ᴴ)) by
        simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc]; ring

/-- Trace condensation of the active-ITS dynamic noise term (`\eqref{p28b}`). -/
theorem sum_trace_noise_eq_re_trace_D {M_r N K s : ℕ} (α : Fin K → ℝ)
    (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ) (F : Fin K → Matrix (Fin s) (Fin s) ℂ)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (∑ k : Fin K, α k * (F k * (U k)ᴴ * (H k)ᴴ * Φ * Φᴴ * H k * U k).trace.re) =
      (Φᴴ * itsQuadWeightMatrix α H F U * Φ).trace.re := by
  rw [itsQuadWeightMatrix_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 2
  rw [show F k * (U k)ᴴ * (H k)ᴴ * Φ * Φᴴ * H k * U k =
    (F k * (U k)ᴴ * (H k)ᴴ * Φ) * (Φᴴ * (H k * U k)) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Trace condensation of the active-ITS output signal power term (`\eqref{p28c}`). -/
theorem sum_trace_itsPower_eq_re_trace_T {M_t N K s : ℕ} (κ : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (∑ k : Fin K, (((κ ^ 2 : ℝ) : ℂ) • ((W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k)).trace.re) =
      (Φᴴ * Φ * itsIncidentCovMatrix κ G W).trace.re := by
  rw [itsIncidentCovMatrix_def, totalPrecodingCov_def, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  congr 2
  rw [show (W k)ᴴ * Gᴴ * Φᴴ * Φ * G * W k = ((W k)ᴴ * Gᴴ) * (Φᴴ * Φ * (G * W k)) by
    simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Trace condensation of the two linear cross terms (`\eqref{p29a}`--`\eqref{p29b}`). -/
theorem sum_trace_linear_eq_re_trace_C {M_t M_r N K s : ℕ} (κ : ℝ) (α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).IsHermitian)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (∑ k : Fin K,
      α k * κ * (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k).trace.re =
        ((itsLinearCoeffMatrix κ α G H F U W)ᴴ * Φ).trace.re) ∧
    (∑ k : Fin K,
      α k * κ * (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k).trace.re =
        (Φᴴ * itsLinearCoeffMatrix κ α G H F U W).trace.re) := by
  rw [itsLinearCoeffMatrix_def]
  constructor
  · simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
      smul_eq_mul, Complex.re_sum, Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    rw [show F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k =
      (F k * (U k)ᴴ * (H k)ᴴ * Φ) * (G * W k) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hF k).eq,
      Matrix.mul_assoc]
  · simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
      Complex.re_sum, Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 2
    rw [show F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k =
      (F k * (W k)ᴴ * Gᴴ) * (Φᴴ * (H k * U k)) by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]

/-- Full condensation of the weighted MMSE trace sum in terms of `Φ`, `D`, `T`, and `C` plus a
`Φ`-independent constant (`\eqref{p27}`). -/
theorem sum_mmse_trace_eq_transmissive_obj_add_const {M_t M_r N K s : ℕ}
    (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).IsHermitian)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (Φ : Matrix (Fin N) (Fin N) ℂ) :
    (∑ k : Fin K, α k * ((F k) * mmseMatrix κ δ (σSq k) G (H k) Φ (U k) W k).trace.re) =
      (Φᴴ * itsQuadWeightMatrix α H F U * Φ * itsIncidentCovMatrix κ G W).trace.re +
        δ ^ 2 * κ ^ 2 * (Φᴴ * itsQuadWeightMatrix α H F U * Φ).trace.re -
        ((itsLinearCoeffMatrix κ α G H F U W)ᴴ * Φ).trace.re -
        (Φᴴ * itsLinearCoeffMatrix κ α G H F U W).trace.re +
        ∑ k : Fin K,
          α k * ((F k) * (((σSq k : ℝ) : ℂ) • ((U k)ᴴ * U k) + 1)).trace.re := by
  rw [← sum_trace_quad_eq_re_trace_D_mul_T, ← sum_trace_noise_eq_re_trace_D,
    ← (sum_trace_linear_eq_re_trace_C κ α G H F hF U W Φ).1,
    ← (sum_trace_linear_eq_re_trace_C κ α G H F hF U W Φ).2,
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm :
      F k * mmseMatrix κ δ (σSq k) G (H k) Φ (U k) W k =
      (∑ i : Fin K, ((κ ^ 2 : ℝ) : ℂ) •
        (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W i * (W i)ᴴ * Gᴴ * Φᴴ * H k * U k)) +
      ((κ ^ 2 * δ ^ 2 : ℝ) : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * Φᴴ * H k * U k) -
      (κ : ℂ) • (F k * (U k)ᴴ * (H k)ᴴ * Φ * G * W k) -
      (κ : ℂ) • (F k * (W k)ᴴ * Gᴴ * Φᴴ * H k * U k) +
      F k * (((σSq k : ℝ) : ℂ) • ((U k)ᴴ * U k) + 1) := by
    rw [mmseMatrix_def, Matrix.mul_sub, Matrix.mul_sub, add_assoc, Matrix.mul_add,
      Matrix.mul_add, Matrix.mul_sum]
    simp only [Matrix.mul_smul, Matrix.mul_assoc]
    abel
  rw [hterm, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add,
    Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.add_re,
    Complex.re_sum, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    totalPrecodingCov_def, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mul,
    Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul, Matrix.mul_assoc, mul_add,
    mul_sub, Finset.mul_sum, mul_assoc]
  ring

end TraceCondensation

/-! ### 3. Hadamard-diagonal vectorization and Schur product theorem -/

section HadamardVectorization

/-- Hadamard kernel matrix `Ω = D ⊙ Tᵀ`. -/
def itsHadamardKernel {N : ℕ} (D T : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  D ⊙ Tᵀ

/-- Entrywise formula `Ω m n = D m n * T n m`. -/
@[simp, grind =]
theorem itsHadamardKernel_apply {N : ℕ} (D T : Matrix (Fin N) (Fin N) ℂ) (m n : Fin N) :
    itsHadamardKernel D T m n = D m n * T n m := rfl

/-- Diagonal linear coefficient vector `c = diag(C)`. -/
def itsLinearCoeffVec {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) : Fin N → ℂ :=
  Matrix.diag C

/-- Entrywise formula `c n = C n n`. -/
@[simp, grind =]
theorem itsLinearCoeffVec_apply {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ) (n : Fin N) :
    itsLinearCoeffVec C n = C n n := rfl

/-- Transmissive coefficient vector `φ_vec n = a_n exp(i φ_n)`. -/
noncomputable def transmissiveCoeffVec {N : ℕ} (a φ : Fin N → ℝ) : Fin N → ℂ :=
  fun n ↦ (a n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I)

/-- Entrywise formula for `transmissiveCoeffVec`. -/
@[simp, grind =]
theorem transmissiveCoeffVec_apply {N : ℕ} (a φ : Fin N → ℝ) (n : Fin N) :
    transmissiveCoeffVec a φ n = (a n : ℂ) * Complex.exp ((φ n : ℂ) * Complex.I) := rfl

/-- `transmissiveCoeffMatrix a φ` equals `Matrix.diagonal (transmissiveCoeffVec a φ)`. -/
theorem transmissiveCoeffMatrix_eq_diagonal_vec {N : ℕ} (a φ : Fin N → ℝ) :
    transmissiveCoeffMatrix a φ = Matrix.diagonal (transmissiveCoeffVec a φ) :=
  transmissiveCoeffMatrix_eq_diagonal a φ

private theorem spectral_entry_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (m n : Fin N) :
    A m n =
      ∑ i : Fin N,
        ((hA.eigenvalues i : ℝ) : ℂ) *
          (hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) m i *
          star ((hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) n i) := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Function.comp_apply, Matrix.star_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm ((hA.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) m i)]
  rfl

private theorem sum_comm_2_2 {α β γ : Type*} [AddCommMonoid γ]
    (s₁ s₂ : Finset α) (t₁ t₂ : Finset β) (f : α → α → β → β → γ) :
    (∑ m ∈ s₁, ∑ n ∈ s₂, ∑ i ∈ t₁, ∑ j ∈ t₂, f m n i j) =
      ∑ i ∈ t₁, ∑ j ∈ t₂, ∑ m ∈ s₁, ∑ n ∈ s₂, f m n i j := by
  calc (∑ m ∈ s₁, ∑ n ∈ s₂, ∑ i ∈ t₁, ∑ j ∈ t₂, f m n i j)
      = ∑ i ∈ t₁, ∑ m ∈ s₁, ∑ n ∈ s₂, ∑ j ∈ t₂, f m n i j := by
          simp_rw [Finset.sum_comm (s := s₂) (t := t₁)]
          exact Finset.sum_comm
    _ = ∑ i ∈ t₁, ∑ j ∈ t₂, ∑ m ∈ s₁, ∑ n ∈ s₂, f m n i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [Finset.sum_comm (s := s₂) (t := t₂)]
          exact Finset.sum_comm

private lemma mul8_rearrange (a b c d e f g h : ℂ) :
    a * ((b * c * d) * (e * f * g)) * h = (b * e) * ((a * c * f) * (h * d * g)) := by
  ring

private theorem posSemidef_hadamard {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊙ B).PosSemidef := by
  have hAh := hA.isHermitian
  have hBh := hB.isHermitian
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_hadamard, hAh.eq, hBh.eq,
      Matrix.hadamard_comm]
  · have hsum :
        (x.sum fun m xm ↦ x.sum fun n xn ↦ star xm * (A ⊙ B) m n * xn) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((hAh.eigenvalues i * hBh.eigenvalues j : ℝ) : ℂ) *
            (star (x.sum fun m xm ↦ xm * star ((hAh.eigenvectorUnitary :
                Matrix (Fin N) (Fin N) ℂ) m i) *
              star ((hBh.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) m j)) *
              (x.sum fun n xn ↦ xn * star ((hAh.eigenvectorUnitary :
                Matrix (Fin N) (Fin N) ℂ) n i) *
                star ((hBh.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ) n j))) := by
      simp only [Matrix.hadamard_apply, spectral_entry_eq hAh, spectral_entry_eq hBh,
        Finsupp.sum, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum,
        Complex.ofReal_mul]
      rw [sum_comm_2_2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ mul8_rearrange ..
    rw [hsum]
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    exact mul_nonneg
      (ofReal_nonneg_complex (mul_nonneg (hA.eigenvalues_nonneg i) (hB.eigenvalues_nonneg j)))
      (star_mul_self_nonneg _)

/-- **Schur product theorem**: if `D` and `T` are positive semidefinite, then `Ω = D ⊙ Tᵀ` is
positive semidefinite. -/
theorem itsHadamardKernel_posSemidef {N : ℕ} {D T : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.PosSemidef) (hT : T.PosSemidef) :
    (itsHadamardKernel D T).PosSemidef :=
  posSemidef_hadamard hD hT.transpose

/-- `itsHadamardKernel D T` is Hermitian whenever `D` and `T` are Hermitian; in particular,
`Ω n i = star (Ω i n)`. -/
theorem itsHadamardKernel_isHermitian {N : ℕ} {D T : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.IsHermitian) (hT : T.IsHermitian) :
    (itsHadamardKernel D T).IsHermitian ∧
      ∀ i n : Fin N, itsHadamardKernel D T n i = star (itsHadamardKernel D T i n) := by
  have hTT : Tᵀᴴ = Tᵀ := by
    ext i j
    exact hT.apply j i
  have hΩ : (itsHadamardKernel D T).IsHermitian := by
    dsimp only [itsHadamardKernel]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_hadamard, hD.eq, hTT, Matrix.hadamard_comm]
  exact ⟨hΩ, fun i n ↦ (hΩ.apply n i).symm⟩

/-- The diagonal entries of `Ω = D ⊙ Tᵀ` have nonnegative real part when `D` and `T` are
positive semidefinite. -/
theorem itsHadamardKernel_diag_re_nonneg {N : ℕ} {D T : Matrix (Fin N) (Fin N) ℂ}
    (hD : D.PosSemidef) (hT : T.PosSemidef) (n : Fin N) :
    0 ≤ (itsHadamardKernel D T n n).re :=
  (Complex.nonneg_iff.mp (itsHadamardKernel_posSemidef hD hT).diag_nonneg).1

/-- Diagonal quadratic trace identity `Re Tr(Φᴴ D Φ T) = Re(φ_vecᴴ Ω φ_vec)` (`\eqref{p30a}`). -/
theorem re_trace_conjTranspose_mul_mul_transmissive_eq {N : ℕ}
    (D T : Matrix (Fin N) (Fin N) ℂ) (a φ : Fin N → ℝ) :
    ((transmissiveCoeffMatrix a φ)ᴴ * D * transmissiveCoeffMatrix a φ * T).trace.re =
      (∑ m : Fin N, ∑ n : Fin N,
        star (transmissiveCoeffVec a φ m) * itsHadamardKernel D T m n *
          transmissiveCoeffVec a φ n).re := by
  congr 1
  rw [transmissiveCoeffMatrix_eq_diagonal_vec, Matrix.diagonal_conjTranspose, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, itsHadamardKernel_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Pi.star_apply]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Diagonal linear trace identity `Re Tr(Φᴴ C) = Re(φ_vecᴴ c)` (`\eqref{p30b}`). -/
theorem re_trace_conjTranspose_mul_C_eq {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (a φ : Fin N → ℝ) :
    ((transmissiveCoeffMatrix a φ)ᴴ * C).trace.re =
      (∑ n : Fin N, star (transmissiveCoeffVec a φ n) * itsLinearCoeffVec C n).re := by
  congr 1
  rw [transmissiveCoeffMatrix_eq_diagonal_vec, Matrix.diagonal_conjTranspose, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, itsLinearCoeffVec_apply,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply]

/-- Conjugate diagonal linear trace identity `Re Tr(Cᴴ Φ) = Re(φ_vecᴴ c)` (`\eqref{p30c}`). -/
theorem re_trace_C_conjTranspose_mul_eq {N : ℕ} (C : Matrix (Fin N) (Fin N) ℂ)
    (a φ : Fin N → ℝ) :
    (Cᴴ * transmissiveCoeffMatrix a φ).trace.re =
      (∑ n : Fin N, star (transmissiveCoeffVec a φ n) * itsLinearCoeffVec C n).re := by
  have hconj : (Cᴴ * transmissiveCoeffMatrix a φ)ᴴ = (transmissiveCoeffMatrix a φ)ᴴ * C := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [← re_trace_conjTranspose_eq, hconj, re_trace_conjTranspose_mul_C_eq]

/-- Diagonal noise trace identity `Re Tr(Φᴴ D Φ) = ∑_n a_n^2 Re(D_{n,n})` (`\eqref{apbn_d}`). -/
theorem re_trace_conjTranspose_mul_D_mul_eq {N : ℕ} (D : Matrix (Fin N) (Fin N) ℂ)
    (a φ : Fin N → ℝ) :
    ((transmissiveCoeffMatrix a φ)ᴴ * D * transmissiveCoeffMatrix a φ).trace.re =
      ∑ n : Fin N, a n ^ 2 * (D n n).re := by
  have hcyc :
      ((transmissiveCoeffMatrix a φ)ᴴ * D * transmissiveCoeffMatrix a φ).trace =
      ((transmissiveCoeffMatrix a φ)ᴴ * transmissiveCoeffMatrix a φ * D).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_mul_comm]
    congr 1
    rw [transmissiveCoeffMatrix_eq_diagonal_vec, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext i j; simp [mul_comm]
  rw [hcyc, transmissiveCoeffMatrix_conjTranspose_mul_self, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum, Complex.re_ofReal_mul]

/-- Diagonal incident power trace identity `Re Tr(Φᴴ Φ T) = ∑_n a_n^2 Re(T_{n,n})`
(`\eqref{apbn_t}`). -/
theorem re_trace_conjTranspose_mul_self_mul_T_eq {N : ℕ} (T : Matrix (Fin N) (Fin N) ℂ)
    (a φ : Fin N → ℝ) :
    ((transmissiveCoeffMatrix a φ)ᴴ * transmissiveCoeffMatrix a φ * T).trace.re =
      ∑ n : Fin N, a n ^ 2 * (T n n).re := by
  rw [transmissiveCoeffMatrix_conjTranspose_mul_self, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Complex.re_sum, Complex.re_ofReal_mul]

/-- Active-ITS output amplification power for `Φ = transmissiveCoeffMatrix a φ` equals
`∑_n a_n^2 (Re(T_{n,n}) + δ^2 κ^2)` (`\eqref{apbn}`). -/
theorem itsPowerUsed_transmissive_eq {M_t N K s : ℕ} (κ δ : ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (a φ : Fin N → ℝ) :
    itsPowerUsed κ δ G (transmissiveCoeffMatrix a φ) W =
      ∑ n : Fin N, a n ^ 2 * ((itsIncidentCovMatrix κ G W n n).re + δ ^ 2 * κ ^ 2) := by
  rw [itsPowerUsed_eq_re_trace, sum_trace_itsPower_eq_re_trace_T,
    re_trace_conjTranspose_mul_self_mul_T_eq, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, transmissiveCoeffMatrix_conjTranspose_mul_self, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply, ↓reduceIte, Complex.re_sum,
    Complex.ofReal_re, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; ring

end HadamardVectorization

/-! ### 4. Vectorized objective, price-penalized objective, and coordinate decomposition -/

section CoordinateDecomposition

/-- Vectorized transmissive objective `f(a, φ)` (`\eqref{p31}`). -/
noncomputable def itsVectorObj {N : ℕ} (κ δ : ℝ) (D Ω : Matrix (Fin N) (Fin N) ℂ)
    (c : Fin N → ℂ) (a φ : Fin N → ℝ) : ℝ :=
  (∑ m : Fin N, ∑ n : Fin N,
      star (transmissiveCoeffVec a φ m) * Ω m n * transmissiveCoeffVec a φ n).re +
    δ ^ 2 * κ ^ 2 * (∑ n : Fin N, a n ^ 2 * (D n n).re) -
    2 * (∑ n : Fin N, star (transmissiveCoeffVec a φ n) * c n).re

/-- Equivalence between the weighted MMSE trace objective at `Φ = transmissiveCoeffMatrix a φ`
and `itsVectorObj` plus a `(a, φ)`-independent constant. -/
theorem sum_mmse_trace_transmissive_eq_itsVectorObj_add_const {M_t M_r N K s : ℕ}
    (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (F : Fin K → Matrix (Fin s) (Fin s) ℂ) (hF : ∀ k, (F k).IsHermitian)
    (U : Fin K → Matrix (Fin M_r) (Fin s) ℂ) (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (a φ : Fin N → ℝ) :
    (∑ k : Fin K,
      α k * ((F k) * mmseMatrix κ δ (σSq k) G (H k)
        (transmissiveCoeffMatrix a φ) (U k) W k).trace.re) =
      itsVectorObj κ δ (itsQuadWeightMatrix α H F U)
        (itsHadamardKernel (itsQuadWeightMatrix α H F U) (itsIncidentCovMatrix κ G W))
        (itsLinearCoeffVec (itsLinearCoeffMatrix κ α G H F U W)) a φ +
        ∑ k : Fin K,
          α k * ((F k) * (((σSq k : ℝ) : ℂ) • ((U k)ᴴ * U k) + 1)).trace.re := by
  dsimp only [itsVectorObj]
  rw [sum_mmse_trace_eq_transmissive_obj_add_const κ δ σSq α G H F hF U W,
    re_trace_conjTranspose_mul_mul_transmissive_eq, re_trace_conjTranspose_mul_D_mul_eq,
    re_trace_C_conjTranspose_mul_eq, re_trace_conjTranspose_mul_C_eq]
  ring

/-- Price-penalized objective `h(a, φ) = f(a, φ) + η ∑_n a_n^2 (Re(T_{n,n}) + δ^2 κ^2)`
(`\eqref{p31p_pen}`). -/
noncomputable def itsPenalizedObj {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) (a φ : Fin N → ℝ) : ℝ :=
  itsVectorObj κ δ D Ω c a φ + η * ∑ n : Fin N, a n ^ 2 * ((T n n).re + δ ^ 2 * κ ^ 2)

/-- Off-diagonal interference residual `e_n = ∑_{i ≠ n} Ω_{n,i} a_i exp(i φ_i) - c_n` at element
`n`. -/
noncomputable def itsElementResidual {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ)
    (a φ : Fin N → ℝ) (n : Fin N) : ℂ :=
  (∑ i ∈ Finset.univ.erase n, Ω n i * transmissiveCoeffVec a φ i) - c n

/-- Updating `(a, φ)` at coordinate `n` leaves `itsElementResidual` at `n` unchanged. -/
theorem itsElementResidual_update_self {N : ℕ} (Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ)
    (a φ : Fin N → ℝ) (n : Fin N) (a_new φ_new : ℝ) :
    itsElementResidual Ω c (Function.update a n a_new) (Function.update φ n φ_new) n =
      itsElementResidual Ω c a φ n := by
  dsimp only [itsElementResidual]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [transmissiveCoeffVec_apply, Function.update_of_ne (Finset.mem_erase.mp hi).1]

/-- Coordinate surrogate objective `f_n(a_n, φ_n)` (`\eqref{p32}`) for element `n`. -/
noncomputable def itsElementSurrogateObj {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (a_n φ_n : ℝ) (n : Fin N) : ℝ :=
  2 * ((a_n : ℂ) * Complex.exp (-((φ_n : ℂ) * Complex.I)) * e_n).re +
    a_n ^ 2 * (Ω n n).re + δ ^ 2 * κ ^ 2 * a_n ^ 2 * (D n n).re +
    η * a_n ^ 2 * ((T n n).re + δ ^ 2 * κ ^ 2)

/-- Remainder `χ_n` independent of `(a_n, φ_n)` in the coordinate decomposition of `h(a, φ)`. -/
noncomputable def itsElementConstTerm {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) (a φ : Fin N → ℝ)
    (n : Fin N) : ℝ :=
  (∑ j ∈ Finset.univ.erase n, ∑ i ∈ Finset.univ.erase n,
      star (transmissiveCoeffVec a φ j) * Ω j i * transmissiveCoeffVec a φ i).re +
    δ ^ 2 * κ ^ 2 * (∑ i ∈ Finset.univ.erase n, a i ^ 2 * (D i i).re) -
    2 * (∑ i ∈ Finset.univ.erase n, star (transmissiveCoeffVec a φ i) * c i).re +
    η * (∑ i ∈ Finset.univ.erase n, a i ^ 2 * ((T i i).re + δ ^ 2 * κ ^ 2))

/-- Updating `(a, φ)` at coordinate `n` leaves `itsElementConstTerm` at `n` unchanged. -/
theorem itsElementConstTerm_update_self {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) (a φ : Fin N → ℝ)
    (n : Fin N) (a_new φ_new : ℝ) :
    itsElementConstTerm κ δ η D T Ω c
        (Function.update a n a_new) (Function.update φ n φ_new) n =
      itsElementConstTerm κ δ η D T Ω c a φ n := by
  dsimp only [itsElementConstTerm]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun i hi ↦ ?_
        simp [transmissiveCoeffVec_apply, Function.update_of_ne (Finset.mem_erase.mp hj).1,
          Function.update_of_ne (Finset.mem_erase.mp hi).1]
      · congr 1
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    · congr 2
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [transmissiveCoeffVec_apply, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  · congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]

private theorem star_transmissiveCoeffVec_eq {N : ℕ} (a φ : Fin N → ℝ) (n : Fin N) :
    star (transmissiveCoeffVec a φ n) =
      (a n : ℂ) * Complex.exp (-((φ n : ℂ) * Complex.I)) := by
  simp only [transmissiveCoeffVec_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.exp_conj, map_mul, Complex.conj_I, mul_neg]

private theorem star_transmissiveCoeffVec_mul_self {N : ℕ} (a φ : Fin N → ℝ) (n : Fin N) :
    star (transmissiveCoeffVec a φ n) * transmissiveCoeffVec a φ n = ((a n ^ 2 : ℝ) : ℂ) := by
  rw [star_transmissiveCoeffVec_eq, transmissiveCoeffVec_apply, mul_mul_mul_comm,
    ← Complex.ofReal_mul, sq, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Exact coordinate decomposition `h(a, φ) = f_n(a_n, φ_n) + χ_n` for Hermitian `Ω`. -/
theorem itsPenalizedObj_eq_elementSurrogate_add_const {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (hΩ : Ω.IsHermitian) (c : Fin N → ℂ)
    (a φ : Fin N → ℝ) (n : Fin N) :
    itsPenalizedObj κ δ η D T Ω c a φ =
      itsElementSurrogateObj κ δ η D T Ω (itsElementResidual Ω c a φ n) (a n) (φ n) n +
        itsElementConstTerm κ δ η D T Ω c a φ n := by
  dsimp only [itsPenalizedObj, itsVectorObj, itsElementSurrogateObj,
    itsElementResidual, itsElementConstTerm]
  have hquad_split :
      (∑ j : Fin N, ∑ i : Fin N,
        star (transmissiveCoeffVec a φ j) * Ω j i * transmissiveCoeffVec a φ i).re =
      a n ^ 2 * (Ω n n).re +
        2 * (star (transmissiveCoeffVec a φ n) *
          ∑ i ∈ Finset.univ.erase n, Ω n i * transmissiveCoeffVec a φ i).re +
        (∑ j ∈ Finset.univ.erase n, ∑ i ∈ Finset.univ.erase n,
          star (transmissiveCoeffVec a φ j) * Ω j i * transmissiveCoeffVec a φ i).re := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
    have hinner :
        (∑ j ∈ Finset.univ.erase n, ∑ i : Fin N,
          star (transmissiveCoeffVec a φ j) * Ω j i * transmissiveCoeffVec a φ i) =
        (∑ j ∈ Finset.univ.erase n,
          star (transmissiveCoeffVec a φ j) * Ω j n * transmissiveCoeffVec a φ n) +
        (∑ j ∈ Finset.univ.erase n, ∑ i ∈ Finset.univ.erase n,
          star (transmissiveCoeffVec a φ j) * Ω j i * transmissiveCoeffVec a φ i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦
        (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)).symm
    rw [hinner, Complex.add_re, Complex.add_re, Complex.add_re]
    have hdiag :
        (star (transmissiveCoeffVec a φ n) * Ω n n * transmissiveCoeffVec a φ n).re =
          a n ^ 2 * (Ω n n).re := by
      rw [mul_right_comm, star_transmissiveCoeffVec_mul_self, Complex.re_ofReal_mul]
    have hcross :
        (∑ i ∈ Finset.univ.erase n,
          star (transmissiveCoeffVec a φ n) * Ω n i * transmissiveCoeffVec a φ i).re +
        (∑ j ∈ Finset.univ.erase n,
          star (transmissiveCoeffVec a φ j) * Ω j n * transmissiveCoeffVec a φ n).re =
        2 * (star (transmissiveCoeffVec a φ n) *
          ∑ i ∈ Finset.univ.erase n, Ω n i * transmissiveCoeffVec a φ i).re := by
      rw [← Complex.add_re, ← Finset.sum_add_distrib, Finset.mul_sum, Complex.re_sum,
        Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsym :
          star (transmissiveCoeffVec a φ i) * Ω i n * transmissiveCoeffVec a φ n =
            star (star (transmissiveCoeffVec a φ n) * Ω n i * transmissiveCoeffVec a φ i) := by
        rw [← hΩ.apply i n]; simp only [star_mul', star_star]; ring
      rw [hsym, Complex.add_re, Complex.star_def, Complex.conj_re, mul_assoc]; ring
    rw [hdiag]; linarith
  have hd_split := (Finset.add_sum_erase Finset.univ
    (fun i ↦ a i ^ 2 * (D i i).re) (Finset.mem_univ n)).symm
  have ht_split := (Finset.add_sum_erase Finset.univ
    (fun i ↦ a i ^ 2 * ((T i i).re + δ ^ 2 * κ ^ 2)) (Finset.mem_univ n)).symm
  have hc_split :
      (∑ i : Fin N, star (transmissiveCoeffVec a φ i) * c i).re =
        (star (transmissiveCoeffVec a φ n) * c n).re +
          (∑ i ∈ Finset.univ.erase n, star (transmissiveCoeffVec a φ i) * c i).re := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n), Complex.add_re]
  rw [hquad_split, hd_split, hc_split, ht_split, ← star_transmissiveCoeffVec_eq,
    mul_sub, Complex.sub_re]
  ring

end CoordinateDecomposition

/-! ### 5. Closed-form element-wise phase and amplification updates -/

section ElementUpdates

/-- Closed-form optimal phase shift `φ_n^⋆ = arg(e_n) - π` (`\eqref{phase}`). -/
noncomputable def optElementPhase (e_n : ℂ) : ℝ :=
  Complex.arg e_n - Real.pi

/-- Global phase optimality: for any `a_n ≥ 0` and `φ : ℝ`, `optElementPhase e_n` attains the
global minimum `-a_n ‖e_n‖` of `Re(a_n exp(-i φ) e_n)`. -/
theorem optElementPhase_minimizes_phaseTerm (e_n : ℂ) {a_n : ℝ} (ha : 0 ≤ a_n) (φ : ℝ) :
    ((a_n : ℂ) * Complex.exp (-((optElementPhase e_n : ℂ) * Complex.I)) * e_n).re ≤
      ((a_n : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I)) * e_n).re ∧
    ((a_n : ℂ) * Complex.exp (-((optElementPhase e_n : ℂ) * Complex.I)) * e_n).re =
      -(a_n * ‖e_n‖) := by
  rw [re_phase_mul_complex, re_phase_mul_complex]
  dsimp only [optElementPhase]
  have harg : Complex.arg e_n - (Complex.arg e_n - Real.pi) = Real.pi := by ring
  rw [harg, Real.cos_pi, mul_neg_one]
  refine ⟨?_, rfl⟩
  have hnonneg : 0 ≤ a_n * ‖e_n‖ := mul_nonneg ha (norm_nonneg e_n)
  nlinarith [Real.neg_one_le_cos (Complex.arg e_n - φ)]

/-- Repaired closed-form optimal amplification factor
`a_n^⋆ = ‖e_n‖ / (δ^2 κ^2 Re(D_{n,n}) + Re(Ω_{n,n}) + η (Re(T_{n,n}) + δ^2 κ^2))`
(restoring `‖e_n‖` in `\eqref{an}`). -/
noncomputable def optElementAmp {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (n : Fin N) : ℝ :=
  ‖e_n‖ / (δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2))

/-- `optElementAmp` is nonnegative whenever the quadratic denominator is positive. -/
theorem optElementAmp_nonneg {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (n : Fin N)
    (hq : 0 < δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)) :
    0 ≤ optElementAmp κ δ η D T Ω e_n n :=
  div_nonneg (norm_nonneg e_n) hq.le

/-- Active-constrained optimal amplification factor `max 1 a_n^⋆` enforcing `a_n ≥ 1`. -/
noncomputable def optElementAmpConstrained {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (n : Fin N) : ℝ :=
  max 1 (optElementAmp κ δ η D T Ω e_n n)

private theorem surrogate_at_optPhase_eq {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (x : ℝ) (n : Fin N) :
    itsElementSurrogateObj κ δ η D T Ω e_n x (optElementPhase e_n) n =
      (δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)) * x ^ 2 -
        2 * ‖e_n‖ * x := by
  dsimp only [itsElementSurrogateObj, optElementPhase]
  rw [re_phase_mul_complex]
  have harg : Complex.arg e_n - (Complex.arg e_n - Real.pi) = Real.pi := by ring
  rw [harg, Real.cos_pi]; ring

private theorem surrogate_at_optPhase_sub_opt_eq {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (x : ℝ) (n : Fin N)
    (hq : δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2) ≠ 0) :
    itsElementSurrogateObj κ δ η D T Ω e_n x (optElementPhase e_n) n -
      itsElementSurrogateObj κ δ η D T Ω e_n (optElementAmp κ δ η D T Ω e_n n)
        (optElementPhase e_n) n =
    (δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)) *
      (x - optElementAmp κ δ η D T Ω e_n n) ^ 2 := by
  rw [surrogate_at_optPhase_eq, surrogate_at_optPhase_eq]
  dsimp only [optElementAmp]
  set q := δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)
  have hqy : q * (‖e_n‖ / q) = ‖e_n‖ := mul_div_cancel₀ _ hq
  calc q * x ^ 2 - 2 * ‖e_n‖ * x - (q * (‖e_n‖ / q) ^ 2 - 2 * ‖e_n‖ * (‖e_n‖ / q))
      = q * x ^ 2 - 2 * (q * (‖e_n‖ / q)) * x -
          (q * (‖e_n‖ / q) ^ 2 - 2 * (q * (‖e_n‖ / q)) * (‖e_n‖ / q)) := by rw [hqy]
    _ = q * (x - ‖e_n‖ / q) ^ 2 := by ring

/-- Global unconstrained quadratic optimality of `optElementAmp` on `ℝ` at `optElementPhase e_n`. -/
theorem optElementAmp_minimizes_surrogate {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (n : Fin N)
    (hq : 0 < δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2))
    (x : ℝ) :
    itsElementSurrogateObj κ δ η D T Ω e_n (optElementAmp κ δ η D T Ω e_n n)
        (optElementPhase e_n) n ≤
      itsElementSurrogateObj κ δ η D T Ω e_n x (optElementPhase e_n) n := by
  have hdiff := surrogate_at_optPhase_sub_opt_eq κ δ η D T Ω e_n x n hq.ne'
  have hnonneg :
      0 ≤ (δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)) *
        (x - optElementAmp κ δ η D T Ω e_n n) ^ 2 :=
    mul_nonneg hq.le (sq_nonneg _)
  linarith

/-- Global constrained quadratic optimality of `optElementAmpConstrained` on `[1, ∞)` at
`optElementPhase e_n`. -/
theorem optElementAmpConstrained_minimizes_surrogate_ge_one {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (e_n : ℂ) (n : Fin N)
    (hq : 0 < δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2))
    {x : ℝ} (hx : 1 ≤ x) :
    itsElementSurrogateObj κ δ η D T Ω e_n (optElementAmpConstrained κ δ η D T Ω e_n n)
        (optElementPhase e_n) n ≤
      itsElementSurrogateObj κ δ η D T Ω e_n x (optElementPhase e_n) n := by
  dsimp only [optElementAmpConstrained]
  set y := optElementAmp κ δ η D T Ω e_n n
  by_cases hy : 1 ≤ y
  · rw [max_eq_right hy]
    exact optElementAmp_minimizes_surrogate κ δ η D T Ω e_n n hq x
  · push Not at hy
    rw [max_eq_left hy.le]
    have hdiff_x := surrogate_at_optPhase_sub_opt_eq κ δ η D T Ω e_n x n hq.ne'
    have hdiff_1 := surrogate_at_optPhase_sub_opt_eq κ δ η D T Ω e_n 1 n hq.ne'
    set q := δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)
    have hsub :
        itsElementSurrogateObj κ δ η D T Ω e_n x (optElementPhase e_n) n -
          itsElementSurrogateObj κ δ η D T Ω e_n 1 (optElementPhase e_n) n =
        q * (x - 1) * (x + 1 - 2 * y) := by
      calc itsElementSurrogateObj κ δ η D T Ω e_n x (optElementPhase e_n) n -
            itsElementSurrogateObj κ δ η D T Ω e_n 1 (optElementPhase e_n) n
          = q * (x - y) ^ 2 - q * (1 - y) ^ 2 := by linarith
        _ = q * (x - 1) * (x + 1 - 2 * y) := by ring
    have hprod : 0 ≤ q * (x - 1) * (x + 1 - 2 * y) :=
      mul_nonneg (mul_nonneg hq.le (by linarith)) (by linarith)
    linarith

/-- **Source erratum counterexample (`\eqref{an}`)**: the unit-numerator formula
`a_paper = 1 / (δ^2 κ^2 Re(D_{n,n}) + Re(Ω_{n,n}) + η (Re(T_{n,n}) + δ^2 κ^2))` from line 606
strictly fails to minimize the coordinate surrogate objective `\eqref{p32}` whenever `‖e_n‖ ≠ 1`
(instantiated here on genuine positive-definite `1 × 1` matrices `D = T = Ω = 1`, `c = (-2)`,
where `‖e_0‖ = 2`). -/
theorem erratum_unit_numerator_amp_suboptimal :
    let D : Matrix (Fin 1) (Fin 1) ℂ := 1
    let T : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Ω : Matrix (Fin 1) (Fin 1) ℂ := itsHadamardKernel D T
    let c : Fin 1 → ℂ := fun _ ↦ (-2 : ℂ)
    let a : Fin 1 → ℝ := fun _ ↦ 1
    let φ : Fin 1 → ℝ := fun _ ↦ 0
    let e_0 : ℂ := itsElementResidual Ω c a φ 0
    let a_paper : ℝ :=
      1 / ((1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (D 0 0).re + (Ω 0 0).re +
        (0 : ℝ) * ((T 0 0).re + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2))
    D.PosDef ∧ T.PosDef ∧ Ω.PosSemidef ∧ ‖e_0‖ ≠ 1 ∧
      itsElementSurrogateObj 1 1 0 D T Ω e_0 (optElementAmp 1 1 0 D T Ω e_0 0)
          (optElementPhase e_0) 0 <
        itsElementSurrogateObj 1 1 0 D T Ω e_0 a_paper (optElementPhase e_0) 0 := by
  intro D T Ω c a φ e_0 a_paper
  have hD : D.PosDef := Matrix.PosDef.one
  have hT : T.PosDef := Matrix.PosDef.one
  have hΩ : Ω.PosSemidef := itsHadamardKernel_posSemidef hD.posSemidef hT.posSemidef
  have he0 : e_0 = (2 : ℂ) := by simp [e_0, itsElementResidual, c]
  have hnorm : ‖e_0‖ = 2 := by rw [he0]; norm_num
  have hq :
      (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (D 0 0).re + (Ω 0 0).re +
        (0 : ℝ) * ((T 0 0).re + (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) = 2 := by
    simp [D, T, Ω, itsHadamardKernel_apply]; norm_num
  have ha_opt : optElementAmp 1 1 0 D T Ω e_0 0 = 1 := by
    dsimp only [optElementAmp]; rw [hnorm, hq]; norm_num
  have ha_paper : a_paper = 1 / 2 := by dsimp only [a_paper]; rw [hq]
  refine ⟨hD, hT, hΩ, by linarith, ?_⟩
  rw [surrogate_at_optPhase_eq, surrogate_at_optPhase_eq, hnorm, hq, ha_opt, ha_paper]
  norm_num

private theorem itsPenalizedObj_update_le_of_surrogate_le {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (hΩ : Ω.IsHermitian) (c : Fin N → ℂ)
    (a φ : Fin N → ℝ) (n : Fin N) (ha : 0 ≤ a n) {a_new : ℝ}
    (hsur :
      itsElementSurrogateObj κ δ η D T Ω (itsElementResidual Ω c a φ n) a_new
          (optElementPhase (itsElementResidual Ω c a φ n)) n ≤
        itsElementSurrogateObj κ δ η D T Ω (itsElementResidual Ω c a φ n) (a n)
          (optElementPhase (itsElementResidual Ω c a φ n)) n) :
    itsPenalizedObj κ δ η D T Ω c (Function.update a n a_new)
        (Function.update φ n (optElementPhase (itsElementResidual Ω c a φ n))) ≤
      itsPenalizedObj κ δ η D T Ω c a φ := by
  set e_n := itsElementResidual Ω c a φ n
  set φ_opt := optElementPhase e_n
  rw [itsPenalizedObj_eq_elementSurrogate_add_const κ δ η D T Ω hΩ c
        (Function.update a n a_new) (Function.update φ n φ_opt) n,
    itsPenalizedObj_eq_elementSurrogate_add_const κ δ η D T Ω hΩ c a φ n,
    itsElementResidual_update_self, itsElementConstTerm_update_self]
  simp only [Function.update_self]
  have hstep2 :
      itsElementSurrogateObj κ δ η D T Ω e_n (a n) φ_opt n ≤
        itsElementSurrogateObj κ δ η D T Ω e_n (a n) (φ n) n := by
    dsimp only [itsElementSurrogateObj]
    have hph := (optElementPhase_minimizes_phaseTerm e_n ha (φ n)).1
    linarith
  linarith

/-- One-coordinate element-wise ASO update `(a, φ) ↦ (a', φ')` at element `n` (Algorithm 3). -/
noncomputable def asoElementUpdate {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) (a φ : Fin N → ℝ)
    (n : Fin N) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let e_n := itsElementResidual Ω c a φ n
  (Function.update a n (optElementAmp κ δ η D T Ω e_n n),
   Function.update φ n (optElementPhase e_n))

/-- Monotone descent of `itsPenalizedObj` under each coordinate-wise ASO update (Algorithm 3). -/
theorem asoElementUpdate_monotone {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (hΩ : Ω.IsHermitian) (c : Fin N → ℂ)
    (a φ : Fin N → ℝ) (n : Fin N) (ha : 0 ≤ a n)
    (hq : 0 < δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)) :
    itsPenalizedObj κ δ η D T Ω c
        (asoElementUpdate κ δ η D T Ω c a φ n).1
        (asoElementUpdate κ δ η D T Ω c a φ n).2 ≤
      itsPenalizedObj κ δ η D T Ω c a φ :=
  itsPenalizedObj_update_le_of_surrogate_le κ δ η D T Ω hΩ c a φ n ha
    (optElementAmp_minimizes_surrogate κ δ η D T Ω (itsElementResidual Ω c a φ n) n hq (a n))

/-- One-coordinate active-constrained ASO update enforcing `a_n ≥ 1`. -/
noncomputable def asoElementUpdateConstrained {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (c : Fin N → ℂ) (a φ : Fin N → ℝ)
    (n : Fin N) : (Fin N → ℝ) × (Fin N → ℝ) :=
  let e_n := itsElementResidual Ω c a φ n
  (Function.update a n (optElementAmpConstrained κ δ η D T Ω e_n n),
   Function.update φ n (optElementPhase e_n))

/-- Monotone descent of `itsPenalizedObj` under each active-constrained ASO update when
`1 ≤ a n`. -/
theorem asoElementUpdateConstrained_monotone {N : ℕ} (κ δ η : ℝ)
    (D T Ω : Matrix (Fin N) (Fin N) ℂ) (hΩ : Ω.IsHermitian) (c : Fin N → ℂ)
    (a φ : Fin N → ℝ) (n : Fin N) (ha : 1 ≤ a n)
    (hq : 0 < δ ^ 2 * κ ^ 2 * (D n n).re + (Ω n n).re + η * ((T n n).re + δ ^ 2 * κ ^ 2)) :
    itsPenalizedObj κ δ η D T Ω c
        (asoElementUpdateConstrained κ δ η D T Ω c a φ n).1
        (asoElementUpdateConstrained κ δ η D T Ω c a φ n).2 ≤
      itsPenalizedObj κ δ η D T Ω c a φ :=
  itsPenalizedObj_update_le_of_surrogate_le κ δ η D T Ω hΩ c a φ n (zero_le_one.trans ha)
    (optElementAmpConstrained_minimizes_surrogate_ge_one κ δ η D T Ω
      (itsElementResidual Ω c a φ n) n hq ha)

end ElementUpdates

/-! ### 6. Block coordinate descent convergence and complexity analysis -/

section ConvergenceAndComplexity

/-- One outer block coordinate descent (BCD) step `(W, Φ) ↦ (W', Φ')` of Algorithm 4: after
updating `(U', F')` to the optimal MMSE receiver and auxiliary weight matrices at `(W, Φ)`,
the inner precoding update `W'` and transmissive update `Φ'` each non-decrease
`wmmseTotalObj`. -/
def bcdJointPrecodingStep {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ)
    (W' : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ' : Matrix (Fin N) (Fin N) ℂ) : Prop :=
  let U' := fun k ↦ optMmseReceiver κ δ (σSq k) G (H k) Φ W k
  let F' := fun k ↦ optAuxWeight κ δ (σSq k) G (H k) Φ W k
  wmmseTotalObj κ δ σSq α G H F' U' W Φ ≤ wmmseTotalObj κ δ σSq α G H F' U' W' Φ ∧
    wmmseTotalObj κ δ σSq α G H F' U' W' Φ ≤ wmmseTotalObj κ δ σSq α G H F' U' W' Φ'

/-- Non-vacuity: every pair `(W, Φ)` admits a trivial stationary BCD step `(W, Φ)`. -/
theorem bcdJointPrecodingStep_self {M_t M_r N K s : ℕ} (κ δ : ℝ) (σSq α : Fin K → ℝ)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (W : Fin K → Matrix (Fin M_t) (Fin s) ℂ) (Φ : Matrix (Fin N) (Fin N) ℂ) :
    bcdJointPrecodingStep κ δ σSq α G H W Φ W Φ :=
  ⟨le_rfl, le_rfl⟩

/-- Single-iteration WSR monotonicity of Algorithm 4 (`Section III.D`). -/
theorem bcdJointPrecodingStep_monotone_wsr {M_t M_r N K s : ℕ} (κ δ : ℝ)
    (σSq α : Fin K → ℝ) (hσ : ∀ k, 0 < σSq k) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    {W W' : Fin K → Matrix (Fin M_t) (Fin s) ℂ}
    {Φ Φ' : Matrix (Fin N) (Fin N) ℂ}
    (hstep : bcdJointPrecodingStep κ δ σSq α G H W Φ W' Φ') :
    weightedSumRate κ δ σSq α G H Φ W ≤ weightedSumRate κ δ σSq α G H Φ' W' := by
  let U' := fun k ↦ optMmseReceiver κ δ (σSq k) G (H k) Φ W k
  let F' := fun k ↦ optAuxWeight κ δ (σSq k) G (H k) Φ W k
  have heq_start :
      wmmseTotalObj κ δ σSq α G H F' U' W Φ = weightedSumRate κ δ σSq α G H Φ W :=
    (wmmse_equivalence κ δ σSq α hσ hα G H W Φ).2
  have hle_end :
      wmmseTotalObj κ δ σSq α G H F' U' W' Φ' ≤ weightedSumRate κ δ σSq α G H Φ' W' :=
    (wmmse_equivalence κ δ σSq α hσ hα G H W' Φ').1 F' U'
      (fun k ↦ optAuxWeight_posDef κ δ (hσ k) G (H k) Φ W k)
  obtain ⟨hW, hΦ⟩ := hstep
  linarith

/-- Sequence-level monotonicity of the weighted sum-rate iterates generated by Algorithm 4. -/
theorem bcdJointPrecodingSeq_monotone {M_t M_r N K s : ℕ} (κ δ : ℝ)
    (σSq α : Fin K → ℝ) (hσ : ∀ k, 0 < σSq k) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (W : ℕ → Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (Φ : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (hstep : ∀ t, bcdJointPrecodingStep κ δ σSq α G H (W t) (Φ t) (W (t + 1)) (Φ (t + 1))) :
    Monotone (fun t ↦ weightedSumRate κ δ σSq α G H (Φ t) (W t)) :=
  monotone_nat_of_le_succ fun t ↦
    bcdJointPrecodingStep_monotone_wsr κ δ σSq α hσ hα G H (hstep t)

/-- **Convergence of Algorithm 4 (`Section III.D`)**: any sequence of active-ITS power-feasible
BCD iterates generates a monotonically non-decreasing, bounded-above weighted sum-rate sequence
that converges to its finite supremum. -/
theorem bcdJointPrecodingSeq_converges {M_t M_r N K s : ℕ} (κ δ P_ITS_max : ℝ)
    (σSq α : Fin K → ℝ) (hσ : ∀ k, 0 < σSq k) (hα : ∀ k, 0 ≤ α k)
    (G : Matrix (Fin N) (Fin M_t) ℂ) (H : Fin K → Matrix (Fin N) (Fin M_r) ℂ)
    (W : ℕ → Fin K → Matrix (Fin M_t) (Fin s) ℂ)
    (Φ : ℕ → Matrix (Fin N) (Fin N) ℂ)
    (hstep : ∀ t, bcdJointPrecodingStep κ δ σSq α G H (W t) (Φ t) (W (t + 1)) (Φ (t + 1)))
    (hITS : ∀ t, itsPowerUsed κ δ G (Φ t) (W t) ≤ P_ITS_max) :
    Monotone (fun t ↦ weightedSumRate κ δ σSq α G H (Φ t) (W t)) ∧
      BddAbove (Set.range (fun t ↦ weightedSumRate κ δ σSq α G H (Φ t) (W t))) ∧
      Filter.Tendsto (fun t ↦ weightedSumRate κ δ σSq α G H (Φ t) (W t)) Filter.atTop
        (nhds (⨆ t, weightedSumRate κ δ σSq α G H (Φ t) (W t))) := by
  have hmono := bcdJointPrecodingSeq_monotone κ δ σSq α hσ hα G H W Φ hstep
  have hbdd : BddAbove (Set.range (fun t ↦ weightedSumRate κ δ σSq α G H (Φ t) (W t))) := by
    refine ⟨∑ k : Fin K, α k * ((σSq k)⁻¹ * frobeniusNormSq (H k) * P_ITS_max), ?_⟩
    rintro _ ⟨t, rfl⟩
    exact weightedSumRate_le_upperBound κ δ P_ITS_max σSq α hα hσ G H (Φ t) (W t) (hITS t)
  exact ⟨hmono, hbdd, tendsto_atTop_ciSup hmono hbdd⟩

/-- Total computational complexity order
`I_BCD * (K * M_r^3 + K * s^3 + I_Dual * K * M_t^3 + I_ASO * N^2)` of Algorithm 4
(`Section III.D`, line 645). -/
def bcdIterationComplexity (I_BCD I_Dual I_ASO K M_t M_r N s : ℕ) : ℕ :=
  I_BCD * (K * M_r ^ 3 + K * s ^ 3 + I_Dual * K * M_t ^ 3 + I_ASO * N ^ 2)

/-- Monotonicity of `bcdIterationComplexity` in all iteration counts and system dimensions. -/
theorem bcdIterationComplexity_mono
    {I_BCD₁ I_BCD₂ I_Dual₁ I_Dual₂ I_ASO₁ I_ASO₂ K₁ K₂ M_t₁ M_t₂ M_r₁ M_r₂ N₁ N₂ s₁ s₂ : ℕ}
    (hBCD : I_BCD₁ ≤ I_BCD₂) (hDual : I_Dual₁ ≤ I_Dual₂) (hASO : I_ASO₁ ≤ I_ASO₂)
    (hK : K₁ ≤ K₂) (hMt : M_t₁ ≤ M_t₂) (hMr : M_r₁ ≤ M_r₂) (hN : N₁ ≤ N₂) (hs : s₁ ≤ s₂) :
    bcdIterationComplexity I_BCD₁ I_Dual₁ I_ASO₁ K₁ M_t₁ M_r₁ N₁ s₁ ≤
      bcdIterationComplexity I_BCD₂ I_Dual₂ I_ASO₂ K₂ M_t₂ M_r₂ N₂ s₂ := by
  dsimp only [bcdIterationComplexity]
  gcongr

end ConvergenceAndComplexity

end Papers.arxiv_2206_13801
