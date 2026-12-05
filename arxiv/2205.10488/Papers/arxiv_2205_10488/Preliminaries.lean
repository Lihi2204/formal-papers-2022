module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andriyan Bilyk, Javad Doliskani, Zhiyong
   Gong, "Cryptanalysis of Three Quantum Money Schemes", arXiv:2205.10488,
   https://arxiv.org/abs/2205.10488. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Preliminaries for "Cryptanalysis of Three Quantum Money Schemes"

This module formalizes Section 2 (`main.tex:215-237`) of Bilyk, Doliskani, and Gong
(`arXiv:2205.10488`) on top of `Cslib.Quantum` and `Matrix.traceNorm`:

* `traceNorm_pureState_sub` (`main.tex:223`): for unit states `ψ, φ`,
  `‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = 2 * √(1 - |⟨ψ, φ⟩|²)`, and the corresponding half-normalized
  `Cslib.Quantum.traceDistance` identity `traceDistance_pureState`.
* `traceNorm_kronecker` and `traceNorm_kronecker_sub_le` (`main.tex:225`): multiplicativity of
  trace norm under Kronecker product and subadditivity
  `‖ρ₁ ⊗ ρ₂ - σ₁ ⊗ σ₂‖₁ ≤ ‖ρ₁ - σ₁‖₁ + ‖ρ₂ - σ₂‖₁` for density matrices, plus the `s`-qubit
  product-state telescoping bound `traceNorm_productQubitState_sub_le`.
* `f2Dot`, `hadamardMatrixN`, and character orthogonality on `Fin n → ZMod 2`, used in Sections
  3 and 4.
-/

public section

namespace Papers.arxiv_2205_10488

open Matrix Finset Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Trace norm of pure-state differences (`main.tex:223`) -/

section PureStateTraceNorm

variable {ι : Type*} [Fintype ι]

private theorem pureState_mul_pureState (ψ φ : EuclideanSpace ℂ ι) :
    (pureState ψ * pureState φ) =
      inner ℂ ψ φ • Matrix.of (fun i j ↦ ψ.ofLp i * star (φ.ofLp j)) := by
  ext i j
  simp only [Matrix.mul_apply, pureState_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem pureState_mul_pureState_mul_pureState (ψ φ : EuclideanSpace ℂ ι) :
    pureState ψ * pureState φ * pureState ψ =
      ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) • pureState ψ := by
  ext i j
  rw [pureState_mul_pureState]
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, pureState_apply, smul_eq_mul]
  have hsum :
      ∑ k : ι, inner ℂ ψ φ * (ψ.ofLp i * star (φ.ofLp k)) * (ψ.ofLp k * star (ψ.ofLp j)) =
        inner ℂ ψ φ * (∑ k : ι, ψ.ofLp k * star (φ.ofLp k)) *
          (ψ.ofLp i * star (ψ.ofLp j)) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  have hinner : (∑ k : ι, ψ.ofLp k * star (φ.ofLp k)) = star (inner ℂ ψ φ) := by
    change inner ℂ φ ψ = star (inner ℂ ψ φ)
    rw [Complex.star_def, inner_conj_symm]
  rw [hinner, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem trace_pureState_mul_pureState (ψ φ : EuclideanSpace ℂ ι) :
    (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [pureState_mul_pureState, Matrix.trace_smul, smul_eq_mul]
  have htr : (Matrix.of fun i j ↦ ψ.ofLp i * star (φ.ofLp j)).trace = star (inner ℂ ψ φ) := by
    change inner ℂ φ ψ = star (inner ℂ ψ φ)
    rw [Complex.star_def, inner_conj_symm]
  rw [htr, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private theorem pureState_sub_cube {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    let M := pureState ψ - pureState φ
    M * M * M = (((1 - ‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ)) • M := by
  intro M
  set P := pureState ψ
  set Q := pureState φ
  set c : ℂ := ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ)
  have hP2 : P * P = P := pureState_mul_self_of_norm_eq_one ψ hψ
  have hQ2 : Q * Q = Q := pureState_mul_self_of_norm_eq_one φ hφ
  have hPQP : P * Q * P = c • P := pureState_mul_pureState_mul_pureState ψ φ
  have hQPQ : Q * P * Q = c • Q := by
    have hnorm : ‖inner ℂ φ ψ‖ = ‖inner ℂ ψ φ‖ := by
      rw [← inner_conj_symm (𝕜 := ℂ) ψ φ, Complex.norm_conj]
    simpa [c, hnorm] using pureState_mul_pureState_mul_pureState φ ψ
  have hM2 : M * M = P - P * Q - Q * P + Q := by
    change (P - Q) * (P - Q) = P - P * Q - Q * P + Q
    rw [sub_mul, mul_sub, mul_sub, hP2, hQ2]
    abel
  have hM : M = P - Q := rfl
  calc
    M * M * M = (P - P * Q - Q * P + Q) * (P - Q) := by rw [hM2, hM]
    _ = (P * P - P * Q * P - Q * P * P + Q * P) -
        (P * Q - P * Q * Q - Q * P * Q + Q * Q) := by
      simp only [add_mul, sub_mul, mul_sub, Matrix.mul_assoc]
    _ = (P - c • P - Q * P + Q * P) - (P * Q - P * Q - c • Q + Q) := by
      rw [hP2, hQ2, hPQP, hQPQ, Matrix.mul_assoc Q P P, hP2, Matrix.mul_assoc P Q Q, hQ2]
    _ = P - Q - (c • P - c • Q) := by abel
    _ = ((1 : ℂ) - c) • (P - Q) := by
      rw [sub_smul, one_smul, smul_sub]
    _ = (((1 - ‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ)) • M := by
      rw [← hM]
      simp [c]

private theorem trace_pureState_sub_sq {ψ φ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    ((pureState ψ - pureState φ) * (pureState ψ - pureState φ)).trace =
      ((2 * (1 - ‖inner ℂ ψ φ‖ ^ 2) : ℝ) : ℂ) := by
  set P := pureState ψ
  set Q := pureState φ
  have hP2 : P * P = P := pureState_mul_self_of_norm_eq_one ψ hψ
  have hQ2 : Q * Q = Q := pureState_mul_self_of_norm_eq_one φ hφ
  have htrP : P.trace = 1 := by simp [P, trace_pureState, hψ]
  have htrQ : Q.trace = 1 := by simp [Q, trace_pureState, hφ]
  have htrPQ : (P * Q).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := trace_pureState_mul_pureState ψ φ
  have htrQP : (Q * P).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.trace_mul_comm, htrPQ]
  have hM2 : (P - Q) * (P - Q) = P - P * Q - Q * P + Q := by
    rw [sub_mul, mul_sub, mul_sub, hP2, hQ2]
    abel
  rw [hM2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, htrP, htrQ, htrPQ, htrQP]
  push_cast
  ring

/-- **Pure-state trace-norm formula (`main.tex:223`)**: for unit vectors `ψ, φ ∈ ℂ^ι`,
`‖|ψ⟩⟨ψ| - |φ⟩⟨φ|‖₁ = 2 √(1 - |⟨ψ, φ⟩|²)`. -/
theorem traceNorm_pureState_sub [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (pureState ψ - pureState φ).traceNorm = 2 * Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  set M := pureState ψ - pureState φ
  have hM : M.IsHermitian :=
    (posSemidef_pureState ψ).isHermitian.sub (posSemidef_pureState φ).isHermitian
  have hnorm_le : ‖inner ℂ ψ φ‖ ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) ψ φ
    rwa [hψ, hφ, mul_one] at h
  have h1sub : 0 ≤ 1 - ‖inner ℂ ψ φ‖ ^ 2 := by nlinarith [norm_nonneg (inner ℂ ψ φ)]
  set s : ℝ := Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 - ‖inner ℂ ψ φ‖ ^ 2 := Real.sq_sqrt h1sub
  have hcube : M * M * M = ((s ^ 2 : ℝ) : ℂ) • M := by
    rw [hs2]
    exact pureState_sub_cube hψ hφ
  have htr2 : (M * M).trace = ((2 * s ^ 2 : ℝ) : ℂ) := by
    rw [hs2]
    exact trace_pureState_sub_sq hψ hφ
  have heig_cube : ∀ i : ι, hM.eigenvalues i ^ 3 = s ^ 2 * hM.eigenvalues i := by
    intro i
    let v : ι → ℂ := hM.eigenvectorBasis i
    have hv : M *ᵥ v = ((hM.eigenvalues i : ℝ) : ℂ) • v := hM.mulVec_eigenvectorBasis i
    have hv_ne : v ≠ 0 := by
      intro h0
      have hnorm : ‖(hM.eigenvectorBasis i : EuclideanSpace ℂ ι)‖ = 1 :=
        hM.eigenvectorBasis.orthonormal.1 i
      have hvec0 : (hM.eigenvectorBasis i : EuclideanSpace ℂ ι) = 0 := by
        ext j
        exact congrFun h0 j
      rw [hvec0, norm_zero] at hnorm
      norm_num at hnorm
    have h3 : (M * M * M) *ᵥ v = (((hM.eigenvalues i : ℝ) ^ 3 : ℝ) : ℂ) • v := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv,
        Matrix.mulVec_smul, Matrix.mulVec_smul, hv, smul_smul, smul_smul]
      congr 1
      push_cast
      ring
    have h3' : (M * M * M) *ᵥ v = (((s ^ 2 * hM.eigenvalues i : ℝ)) : ℂ) • v := by
      rw [hcube, Matrix.smul_mulVec, hv, smul_smul]
      congr 1
      push_cast
      ring
    have hsmul : (((hM.eigenvalues i ^ 3 : ℝ) : ℂ) - ((s ^ 2 * hM.eigenvalues i : ℝ) : ℂ)) • v =
        0 := by
      rw [sub_smul, ← h3, ← h3', sub_self]
    rcases smul_eq_zero.mp hsmul with hcoef | hv0
    · have hreal := congrArg Complex.re hcoef
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hreal
      linarith
    · exact absurd hv0 hv_ne
  have hsum_sq : ∑ i : ι, hM.eigenvalues i ^ 2 = 2 * s ^ 2 := by
    have htr_re : ((M * M).trace).re = 2 * s ^ 2 := by
      rw [htr2, Complex.ofReal_re]
    have hM2_spec : (M * M).trace = ∑ i : ι, ((hM.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      let U : Matrix ι ι ℂ := hM.eigenvectorUnitary
      let D : Matrix ι ι ℂ := diagonal (RCLike.ofReal ∘ hM.eigenvalues)
      have hspec : M = U * D * star U := by
        simpa only [Unitary.conjStarAlgAut_apply] using hM.spectral_theorem
      have hUU : star U * U = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
      have hmul : M * M = U * (D * D) * star U := by
        calc
          M * M = (U * D * star U) * (U * D * star U) := by rw [hspec]
          _ = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
          _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hmul, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Function.comp_apply,
        Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change ((hM.eigenvalues i : ℂ) * (hM.eigenvalues i : ℂ)) = ((hM.eigenvalues i : ℂ) ^ 2)
      ring
    have hre := congrArg Complex.re hM2_spec
    rw [htr_re, Complex.re_sum] at hre
    simp only [Complex.ofReal_re] at hre
    exact hre.symm
  have hmul_sum : s * M.traceNorm = 2 * s ^ 2 := by
    rw [hM.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum, ← hsum_sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := heig_cube i
    have hfac : hM.eigenvalues i * (hM.eigenvalues i - s) * (hM.eigenvalues i + s) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | hpos
      · simp [h0]
      · have hval : hM.eigenvalues i = s := by linarith
        rw [hval, abs_of_nonneg hs0, sq]
    · have hval : hM.eigenvalues i = -s := by linarith
      rw [hval, abs_neg, abs_of_nonneg hs0]
      ring
  rcases hs0.eq_or_lt with hs_zero | hs_pos
  · rw [← hs_zero, mul_zero]
    rw [← hs_zero] at hsum_sq
    have heig0 : ∀ i ∈ (Finset.univ : Finset ι), hM.eigenvalues i = 0 := by
      intro i hi
      have hsq0 : hM.eigenvalues i ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp (by simpa using hsum_sq) i hi
      exact sq_eq_zero_iff.mp hsq0
    rw [hM.traceNorm_eq_sum_abs_eigenvalues]
    exact Finset.sum_eq_zero fun i hi ↦ by simp [heig0 i hi]
  · nlinarith

/-- Half-normalized `Cslib.Quantum.traceDistance` between pure states equals
`√(1 - |⟨ψ, φ⟩|²)`. -/
theorem traceDistance_pureState [DecidableEq ι] {ψ φ : EuclideanSpace ℂ ι}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    traceDistance (pureState ψ) (pureState φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  rw [traceDistance, traceNorm_pureState_sub hψ hφ]
  ring

end PureStateTraceNorm

/-! ### Kronecker multiplicativity and subadditivity (`main.tex:225`) -/

section KroneckerTraceNorm

variable {ι κ : Type*}

/-- The trace norm of a density matrix equals `1`. -/
theorem traceNorm_eq_one_of_isDensityMatrix [Fintype ι] [DecidableEq ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) : ρ.traceNorm = 1 := by
  have hsqrt : CFC.sqrt (ρᴴ * ρ) = ρ := by
    apply CFC.sqrt_unique _ hρ.posSemidef.nonneg
    rw [hρ.posSemidef.isHermitian.eq]
  change (CFC.sqrt (ρᴴ * ρ)).trace.re = 1
  rw [hsqrt, hρ.trace_eq_one, Complex.one_re]

/-- Kronecker product of positive semidefinite complex matrices is positive semidefinite. -/
theorem posSemidef_kronecker [Finite ι] [Finite κ] {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (A ⊗ₖ B).PosSemidef := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  let P := CFC.sqrt A
  let Q := CFC.sqrt B
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hQ : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hP2 : Pᴴ * P = A := by rw [hP.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  have hQ2 : Qᴴ * Q = B := by rw [hQ.isHermitian.eq]; exact CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hfac : (P ⊗ₖ Q)ᴴ * (P ⊗ₖ Q) = A ⊗ₖ B := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hP2, hQ2]
  rw [← hfac]
  exact Matrix.posSemidef_conjTranspose_mul_self (P ⊗ₖ Q)

/-- **Kronecker multiplicativity of the trace norm**:
`‖A ⊗ B‖₁ = ‖A‖₁ · ‖B‖₁`. -/
theorem traceNorm_kronecker [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (A ⊗ₖ B).traceNorm = A.traceNorm * B.traceNorm := by
  let P := CFC.sqrt (Aᴴ * A)
  let Q := CFC.sqrt (Bᴴ * B)
  have hP : P.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hQ : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hPQ : (P ⊗ₖ Q).PosSemidef := posSemidef_kronecker hP hQ
  have hsqrt : CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B)) = P ⊗ₖ Q := by
    apply CFC.sqrt_unique _ hPQ.nonneg
    rw [← Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg,
      CFC.sqrt_mul_sqrt_self _ (Matrix.posSemidef_conjTranspose_mul_self B).nonneg]
  change (CFC.sqrt ((A ⊗ₖ B)ᴴ * (A ⊗ₖ B))).trace.re = P.trace.re * Q.trace.re
  rw [hsqrt, Matrix.trace_kronecker, Complex.mul_re]
  have hPim : P.trace.im = 0 := (Complex.nonneg_iff.mp hP.trace_nonneg).2.symm
  have hQim : Q.trace.im = 0 := (Complex.nonneg_iff.mp hQ.trace_nonneg).2.symm
  rw [hPim, hQim]
  ring

/-- **Subadditivity of trace distance under tensor products (`main.tex:225`)**:
for density matrices `ρ₁, σ₁` on `ι` and `ρ₂, σ₂` on `κ`,
`‖ρ₁ ⊗ ρ₂ - σ₁ ⊗ σ₂‖₁ ≤ ‖ρ₁ - σ₁‖₁ + ‖ρ₂ - σ₂‖₁`. -/
theorem traceNorm_kronecker_sub_le [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ}
    (hρ₂ : IsDensityMatrix ρ₂) (hσ₁ : IsDensityMatrix σ₁) :
    (ρ₁ ⊗ₖ ρ₂ - σ₁ ⊗ₖ σ₂).traceNorm ≤ (ρ₁ - σ₁).traceNorm + (ρ₂ - σ₂).traceNorm := by
  have hsplit : ρ₁ ⊗ₖ ρ₂ - σ₁ ⊗ₖ σ₂ = (ρ₁ - σ₁) ⊗ₖ ρ₂ + σ₁ ⊗ₖ (ρ₂ - σ₂) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.kroneckerMap_apply]
    ring
  rw [hsplit]
  calc
    ((ρ₁ - σ₁) ⊗ₖ ρ₂ + σ₁ ⊗ₖ (ρ₂ - σ₂)).traceNorm
      ≤ ((ρ₁ - σ₁) ⊗ₖ ρ₂).traceNorm + (σ₁ ⊗ₖ (ρ₂ - σ₂)).traceNorm :=
        Matrix.traceNorm_add_le _ _
    _ = (ρ₁ - σ₁).traceNorm * ρ₂.traceNorm + σ₁.traceNorm * (ρ₂ - σ₂).traceNorm := by
        rw [traceNorm_kronecker, traceNorm_kronecker]
    _ = (ρ₁ - σ₁).traceNorm + (ρ₂ - σ₂).traceNorm := by
        rw [traceNorm_eq_one_of_isDensityMatrix hρ₂, traceNorm_eq_one_of_isDensityMatrix hσ₁,
          mul_one, one_mul]

/-- Half-normalized `Cslib.Quantum.traceDistance` subadditivity under Kronecker products. -/
theorem traceDistance_kronecker_le [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ}
    (hρ₂ : IsDensityMatrix ρ₂) (hσ₁ : IsDensityMatrix σ₁) :
    traceDistance (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) ≤ traceDistance ρ₁ σ₁ + traceDistance ρ₂ σ₂ := by
  simp only [traceDistance]
  linarith [traceNorm_kronecker_sub_le (ρ₁ := ρ₁) (σ₂ := σ₂) hρ₂ hσ₁]

/-- Reindexing a matrix by a bijection preserves its trace norm. -/
theorem traceNorm_reindex {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (A : Matrix α α ℂ) :
    (Matrix.reindex e e A).traceNorm = A.traceNorm := by
  let U : Matrix β α ℂ := Matrix.of fun b a ↦ if e a = b then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext a₁ a₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (e a₁)]
    · by_cases h : a₁ = a₂
      · subst h; simp
      · have hne : e a₂ ≠ e a₁ := fun hc ↦ h (e.injective hc).symm
        simp [h, hne]
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hre : Matrix.reindex e e A = U * A * Uᴴ := by
    ext b₁ b₂
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, U]
    rw [Finset.sum_eq_single (e.symm b₂)]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, star_one, mul_one]
      rw [Finset.sum_eq_single (e.symm b₁)]
      · simp
      · intro a _ ha
        have hne : e a ≠ b₁ := fun h ↦ ha ((e.symm_apply_eq).mpr h.symm).symm
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha
      have hne : e a ≠ b₂ := fun h ↦ ha ((e.symm_apply_eq).mpr h.symm).symm
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hre, Matrix.traceNorm_isometry_conj hU]

end KroneckerTraceNorm

/-! ### Multi-qubit product states and `s`-fold subadditivity -/

section ProductStates

/-- The `s`-qubit product state `⨂_{r : Fin s} ψ r` on `Fin s → Bool`. -/
noncomputable def productQubitState {s : ℕ} (ψ : Fin s → EuclideanSpace ℂ Bool) :
    EuclideanSpace ℂ (Fin s → Bool) :=
  WithLp.toLp 2 fun b ↦ ∏ r : Fin s, (ψ r).ofLp (b r)

@[simp]
theorem productQubitState_apply {s : ℕ} (ψ : Fin s → EuclideanSpace ℂ Bool) (b : Fin s → Bool) :
    (productQubitState ψ).ofLp b = ∏ r : Fin s, (ψ r).ofLp (b r) := by
  simp [productQubitState]

/-- Squared norm of a product of `s` qubit states equals the product of squared norms. -/
theorem norm_sq_productQubitState {s : ℕ} (ψ : Fin s → EuclideanSpace ℂ Bool) :
    ‖productQubitState ψ‖ ^ 2 = ∏ r : Fin s, ‖ψ r‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hstep :
      ∑ x : Fin s → Bool, ‖(productQubitState ψ).ofLp x‖ ^ 2 =
        ∑ x : Fin s → Bool, ∏ r : Fin s, ‖(ψ r).ofLp (x r)‖ ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [productQubitState_apply, norm_prod, Finset.prod_pow]
  rw [hstep, ← Fintype.prod_sum (fun (r : Fin s) (b : Bool) ↦ ‖(ψ r).ofLp b‖ ^ 2)]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]

/-- A product of unit qubit states is a unit state. -/
theorem norm_productQubitState {s : ℕ} {ψ : Fin s → EuclideanSpace ℂ Bool}
    (hψ : ∀ r, ‖ψ r‖ = 1) : ‖productQubitState ψ‖ = 1 := by
  have hsq : ‖productQubitState ψ‖ ^ 2 = 1 := by
    rw [norm_sq_productQubitState]
    exact Finset.prod_eq_one fun r _ ↦ by simp [hψ r]
  nlinarith [norm_nonneg (productQubitState ψ)]

private def boolConsEquiv (s : ℕ) : (Bool × (Fin s → Bool)) ≃ (Fin (s + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun b := (b 0, fun r ↦ b r.succ)
  left_inv p := by
    ext
    · simp
    · simp
  right_inv b := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

/-- Telescoping subadditivity of trace norm for `s`-qubit pure product states
(`main.tex:829-831`). -/
theorem traceNorm_productQubitState_sub_le :
    ∀ {s : ℕ} (ψ φ : Fin s → EuclideanSpace ℂ Bool),
      (∀ r, ‖ψ r‖ = 1) → (∀ r, ‖φ r‖ = 1) →
      (pureState (productQubitState ψ) - pureState (productQubitState φ)).traceNorm ≤
        ∑ r : Fin s, (pureState (ψ r) - pureState (φ r)).traceNorm
  | 0, ψ, φ, _, _ => by
    have heq : productQubitState ψ = productQubitState φ := by
      ext b; simp [productQubitState]
    rw [heq, sub_self, Matrix.traceNorm_zero]
    simp
  | s + 1, ψ, φ, hψ, hφ => by
    let e := boolConsEquiv s
    let ψ_tail : Fin s → EuclideanSpace ℂ Bool := fun r ↦ ψ r.succ
    let φ_tail : Fin s → EuclideanSpace ℂ Bool := fun r ↦ φ r.succ
    have hre : ∀ (χ : Fin (s + 1) → EuclideanSpace ℂ Bool),
        pureState (productQubitState χ) =
          Matrix.reindex e e
            (pureState (χ 0) ⊗ₖ pureState (productQubitState fun r : Fin s ↦ χ r.succ)) := by
      intro χ
      ext b₁ b₂
      simp only [pureState_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, productQubitState_apply, Fin.prod_univ_succ]
      change ((χ 0).ofLp (b₁ 0) * ∏ i : Fin s, (χ i.succ).ofLp (b₁ i.succ)) *
          star ((χ 0).ofLp (b₂ 0) * ∏ i : Fin s, (χ i.succ).ofLp (b₂ i.succ)) =
        ((χ 0).ofLp (b₁ 0) * star ((χ 0).ofLp (b₂ 0))) *
          ((∏ r : Fin s, (χ r.succ).ofLp (b₁ r.succ)) *
            star (∏ r : Fin s, (χ r.succ).ofLp (b₂ r.succ)))
      rw [star_mul]
      ring
    have hsub :
        pureState (productQubitState ψ) - pureState (productQubitState φ) =
          Matrix.reindex e e
            (pureState (ψ 0) ⊗ₖ pureState (productQubitState ψ_tail) -
              pureState (φ 0) ⊗ₖ pureState (productQubitState φ_tail)) := by
      rw [hre ψ, hre φ]
      ext b₁ b₂
      rfl
    rw [hsub, traceNorm_reindex]
    have hρ₂ : IsDensityMatrix (pureState (productQubitState ψ_tail)) :=
      isDensityMatrix_pureState (norm_productQubitState fun r ↦ hψ r.succ)
    have hσ₁ : IsDensityMatrix (pureState (φ 0)) := isDensityMatrix_pureState (hφ 0)
    have hstep := traceNorm_kronecker_sub_le
      (ρ₁ := pureState (ψ 0)) (σ₁ := pureState (φ 0))
      (ρ₂ := pureState (productQubitState ψ_tail))
      (σ₂ := pureState (productQubitState φ_tail)) hρ₂ hσ₁
    have hih := traceNorm_productQubitState_sub_le ψ_tail φ_tail (fun r ↦ hψ r.succ)
      (fun r ↦ hφ r.succ)
    rw [Fin.sum_univ_succ]
    linarith

end ProductStates

/-! ### Inner product, character orthogonality, and Hadamard transform on `𝔽₂ⁿ` -/

section BinaryHadamard

/-- Standard dot product on `𝔽₂ⁿ`. -/
def f2Dot {n : ℕ} (x y : Fin n → ZMod 2) : ZMod 2 :=
  ∑ i : Fin n, x i * y i

theorem f2Dot_eq_sum {n : ℕ} (x y : Fin n → ZMod 2) :
    f2Dot x y = ∑ i : Fin n, x i * y i := by
  rw [f2Dot]

theorem f2Dot_comm {n : ℕ} (x y : Fin n → ZMod 2) : f2Dot x y = f2Dot y x := by
  simp only [f2Dot, mul_comm]

theorem f2Dot_add_left {n : ℕ} (x y z : Fin n → ZMod 2) :
    f2Dot (x + y) z = f2Dot x z + f2Dot y z := by
  simp only [f2Dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem f2Dot_add_right {n : ℕ} (x y z : Fin n → ZMod 2) :
    f2Dot x (y + z) = f2Dot x y + f2Dot x z := by
  simp only [f2Dot, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem f2Dot_smul_left {n : ℕ} (c : ZMod 2) (x y : Fin n → ZMod 2) :
    f2Dot (c • x) y = c * f2Dot x y := by
  simp only [f2Dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

theorem f2Dot_smul_right {n : ℕ} (c : ZMod 2) (x y : Fin n → ZMod 2) :
    f2Dot x (c • y) = c * f2Dot x y := by
  rw [f2Dot_comm, f2Dot_smul_left, f2Dot_comm]

@[simp]
theorem f2Dot_single_left {n : ℕ} (i : Fin n) (y : Fin n → ZMod 2) :
    f2Dot (Pi.single i 1) y = y i := by
  simp [f2Dot, Pi.single_apply]

@[simp]
theorem f2Dot_single_right {n : ℕ} (x : Fin n → ZMod 2) (i : Fin n) :
    f2Dot x (Pi.single i 1) = x i := by
  rw [f2Dot_comm, f2Dot_single_left]

@[simp]
theorem f2Dot_zero_left {n : ℕ} (y : Fin n → ZMod 2) : f2Dot 0 y = 0 := by
  simp [f2Dot]

@[simp]
theorem f2Dot_zero_right {n : ℕ} (x : Fin n → ZMod 2) : f2Dot x 0 = 0 := by
  simp [f2Dot]

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem zmod2_add_self {n : ℕ} (x : Fin n → ZMod 2) : x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one (x i) with h0 | h1
  · simp [h0]
  · simp [h1, h11]

private theorem zmod2_add_cancel_right {n : ℕ} (x y : Fin n → ZMod 2) : x + y + y = x := by
  rw [add_assoc, zmod2_add_self, add_zero]

theorem zmod2_add_eq_zero_iff {n : ℕ} (x y : Fin n → ZMod 2) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + y + y := (zmod2_add_cancel_right x y).symm
      _ = 0 + y := by rw [h]
      _ = y := zero_add y
  · rintro rfl
    exact zmod2_add_self x

/-- The additive sign character `(-1)^(a)` from `ZMod 2` to `ℂ`. -/
def f2Sign (a : ZMod 2) : ℂ :=
  if a = 0 then 1 else -1

@[simp]
theorem f2Sign_zero : f2Sign 0 = 1 := by
  simp [f2Sign]

@[simp]
theorem f2Sign_one : f2Sign 1 = -1 := by
  simp [f2Sign]

/-- Partitioning a finset by a decidable predicate preserves cardinality. -/
theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn ↦ hn h)]
  congr 1
  ext x
  simp only [Finset.mem_union, Finset.mem_filter]
  tauto

theorem f2Sign_add (a b : ZMod 2) : f2Sign (a + b) = f2Sign a * f2Sign b := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [h11]

@[simp]
theorem f2Sign_mul_self (a : ZMod 2) : f2Sign a * f2Sign a = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

@[simp]
theorem star_f2Sign (a : ZMod 2) : star (f2Sign a) = f2Sign a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

@[simp]
theorem norm_f2Sign (a : ZMod 2) : ‖f2Sign a‖ = 1 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Character sum over a linear subspace `S ⊆ 𝔽₂ⁿ`: equals `|S|` if `z ∈ S⊥`, else `0`. -/
theorem sum_f2Sign_subspace {n : ℕ} (S : Submodule (ZMod 2) (Fin n → ZMod 2))
    [DecidablePred (· ∈ S)] (z : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, (if x ∈ S then f2Sign (f2Dot x z) else 0) =
      if ∀ x ∈ S, f2Dot x z = 0 then ((Finset.univ.filter (· ∈ S)).card : ℂ) else 0 := by
  rw [← Finset.sum_filter]
  by_cases h : ∀ x ∈ S, f2Dot x z = 0
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
    have h1 : ∀ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot x z) = 1 := fun x hx ↦ by
      rw [h x (Finset.mem_filter.mp hx).2, f2Sign_zero]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
    push Not at h
    obtain ⟨w, hwS, hwz⟩ := h
    have hwz1 : f2Dot w z = 1 :=
      (zmod2_eq_zero_or_one (f2Dot w z)).resolve_left hwz
    have hadd_self : ∀ x : Fin n → ZMod 2, x + w + w = x := fun x ↦ by
      ext i
      simp only [Pi.add_apply]
      have hww : w i + w i = 0 := by
        rcases zmod2_eq_zero_or_one (w i) with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      rw [add_assoc, hww, add_zero]
    have hshift :
        ∑ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot x z) =
          ∑ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot (x + w) z) := by
      refine Finset.sum_bij (fun x _ ↦ x + w) ?_ ?_ ?_ ?_
      · intro x hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.add_mem (Finset.mem_filter.mp hx).2 hwS⟩
      · intro x₁ _ x₂ _ h12
        exact add_right_cancel h12
      · intro y hy
        exact ⟨y + w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          S.add_mem (Finset.mem_filter.mp hy).2 hwS⟩, hadd_self y⟩
      · intro x _
        rw [hadd_self x]
    have hneg :
        ∑ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot (x + w) z) =
          -(∑ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot x z)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [f2Dot_add_left, f2Sign_add, hwz1, f2Sign_one, mul_neg_one]
    have heq : ∑ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot x z) =
        -(∑ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot x z)) := hshift.trans hneg
    have h2 : (2 : ℂ) * ∑ x ∈ Finset.univ.filter (· ∈ S), f2Sign (f2Dot x z) = 0 := by
      linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Full character orthogonality over `𝔽₂ⁿ`. -/
theorem sum_f2Sign_univ {n : ℕ} (z : Fin n → ZMod 2) :
    ∑ x : Fin n → ZMod 2, f2Sign (f2Dot x z) = if z = 0 then ((2 : ℂ) ^ n) else 0 := by
  classical
  have h := sum_f2Sign_subspace (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) z
  have hiff : (∀ x ∈ (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)), f2Dot x z = 0) ↔ z = 0 := by
    constructor
    · intro hz
      ext i
      have hi := hz (Pi.single i 1) Submodule.mem_top
      simp only [f2Dot, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hi
      exact hi
    · rintro rfl x _
      exact f2Dot_zero_right x
  simp only [Submodule.mem_top, ↓reduceIte, Finset.filter_true, Finset.card_univ, Fintype.card_pi,
    ZMod.card, Finset.prod_const, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [h]
  by_cases hz : z = 0
  · simp [hz]
  · have hnot : ¬ ∀ x : Fin n → ZMod 2, f2Dot x z = 0 := fun hall ↦
      hz (hiff.mp fun x _ ↦ hall x)
    simp [hz, hnot]

/-- The `n`-qubit Hadamard transform `H^{⊗ n}` on `ℂ^(𝔽₂ⁿ)` (`main.tex:260`). -/
noncomputable def hadamardMatrixN (n : ℕ) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
  Matrix.of fun x y ↦ ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * f2Sign (f2Dot x y)

@[simp]
theorem hadamardMatrixN_apply (n : ℕ) (x y : Fin n → ZMod 2) :
    hadamardMatrixN n x y = ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) * f2Sign (f2Dot x y) := by
  simp [hadamardMatrixN]

theorem hadamardMatrixN_isHermitian (n : ℕ) : (hadamardMatrixN n).IsHermitian := by
  ext x y
  simp [Matrix.conjTranspose_apply, hadamardMatrixN_apply, f2Dot_comm]

theorem hadamardMatrixN_mul_self (n : ℕ) : hadamardMatrixN n * hadamardMatrixN n = 1 := by
  ext x z
  simp only [Matrix.mul_apply, hadamardMatrixN_apply, Matrix.one_apply]
  have hfac :
      ∑ y : Fin n → ZMod 2,
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot x y) *
          ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) * f2Sign (f2Dot y z)) =
        ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) *
          ∑ y : Fin n → ZMod 2, f2Sign (f2Dot y (x + z)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [f2Dot_add_right, f2Sign_add, f2Dot_comm y x]
    ring
  rw [hfac, sum_f2Sign_univ]
  have hxz : x + z = 0 ↔ x = z := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      have h1 : x i = -z i := eq_neg_of_add_eq_zero_left hi
      have hneg : -z i = z i := by
        rcases zmod2_eq_zero_or_one (z i) with h0 | h1
        · rw [h0]; decide
        · rw [h1]; decide
      exact h1.trans hneg
    · rintro rfl
      ext i
      simp only [Pi.add_apply, Pi.zero_apply]
      rcases zmod2_eq_zero_or_one (x i) with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide
  have hsq :
      ((((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ)) = (((2 : ℂ) ^ n)⁻¹) := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hpos]
    push_cast
    rfl
  rw [if_congr hxz rfl rfl]
  split_ifs with h
  · rw [hsq, inv_mul_cancel₀ (by positivity)]
  · simp

theorem hadamardMatrixN_mem_unitaryGroup (n : ℕ) :
    hadamardMatrixN n ∈ unitaryGroup (Fin n → ZMod 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    (hadamardMatrixN_isHermitian n).eq]
  exact hadamardMatrixN_mul_self n

end BinaryHadamard

end Papers.arxiv_2205_10488
