/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Gao, Nengkun Yu, "Sample optimal
   tomography of quantum Markov chains", arXiv:2209.02240, https://arxiv.org/abs/2209.02240,
   DOI: https://doi.org/10.1109/TIT.2025.3584694. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02240.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.TomographyPacking
import Papers.arxiv_2209_02240.UStatChebyshev

/-!
# Two-State `ℓ₂` Closeness Testing (Lemma 2.4, Part 2)

This module proves the second part of **Lemma 2.4 (`BOW17`, `main.tex` L495)** unconditionally
under standard Lean axioms: certifying whether two unknown quantum states `ρ, σ` satisfy
`‖ρ - σ‖₂ < 0.99 ε` or `‖ρ - σ‖₂ > ε` has sample complexity `Θ(1 / ε²)` (independent of the
Hilbert-space dimension).

It also exports a general gap-parameterized upper bound `closeness_upper_general` (`‖ρ - σ‖₂ ≤ α`
vs. `‖ρ - σ‖₂ ≥ β` with error `η`) reused directly in the proof of Theorem 3 (`main-3`).

## Main results

* `Papers.arxiv_2209_02240.closeness_upper_general`: general 4-SWAP U-statistic closeness
  tester distinguishing `‖ρ - σ‖₂ ≤ α` from `‖ρ - σ‖₂ ≥ β` with error probability `≤ η`.
* `Papers.arxiv_2209_02240.lemma_2_4_closeness_upper`: `O(1 / ε²)` upper bound for
  `0.99 ε` vs. `ε` with error `≤ 1/3`.
* `Papers.arxiv_2209_02240.lemma_2_4_closeness_lower`: `Ω(1 / ε²)` lower bound (`n ≥ 1 / (18 ε²)`)
  for every `d ≥ 2` and `0 < ε ≤ 1/4`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Four-SWAP kernel and dimension-free U-statistic closeness tester -/

section ClosenessUpper

/-- Reindexing equivalence identifying `(Fin n → ι) × (Fin n → ι)` with `Fin n → ι × ι`. -/
private def zipCopiesEquiv (ι : Type*) (n : ℕ) :
    (Fin n → ι) × (Fin n → ι) ≃ (Fin n → ι × ι) where
  toFun p k := (p.1 k, p.2 k)
  invFun z := (fun k => (z k).1, fun k => (z k).2)
  left_inv p := by ext <;> rfl
  right_inv z := by funext k; exact Prod.eta (z k)

private theorem reindex_tensorPower_kronecker {ι : Type*} (n : ℕ) (ρ σ : Matrix ι ι ℂ) :
    Matrix.reindex (zipCopiesEquiv ι n) (zipCopiesEquiv ι n)
      (tensorPowerState n ρ ⊗ₖ tensorPowerState n σ) =
      tensorPowerState n (ρ ⊗ₖ σ) := by
  ext z₁ z₂
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, zipCopiesEquiv, Equiv.coe_fn_symm_mk,
    kroneckerMap_apply, tensorPowerState_apply, Finset.prod_mul_distrib]

/-- Involutive permutation matrix associated with an involution `π` on a finite type. -/
private def involPermMat {α : Type*} [DecidableEq α] (π : α → α) : Matrix α α ℂ :=
  Matrix.of fun p q => if π p = q then 1 else 0

private theorem involPermMat_isHermitian {α : Type*} [DecidableEq α] {π : α → α}
    (hπ : ∀ p, π (π p) = p) : (involPermMat π).IsHermitian := by
  ext p q
  simp only [conjTranspose_apply, involPermMat, of_apply]
  by_cases h : π p = q
  · have h' : π q = p := by rw [← h, hπ]
    simp [h, h']
  · have h' : π q ≠ p := fun hc => h (by rw [← hc, hπ])
    simp [h, h']

private theorem involPermMat_mul_self {α : Type*} [Fintype α] [DecidableEq α] {π : α → α}
    (hπ : ∀ p, π (π p) = p) : involPermMat π * involPermMat π = 1 := by
  ext p q
  simp only [Matrix.mul_apply, involPermMat, of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (π p)]
  · simp [hπ]
  · intro r _ hr; simp [Ne.symm hr]
  · simp

private def swapA {ι : Type*} : (ι × ι) × (ι × ι) → (ι × ι) × (ι × ι)
  | ((i₁, j₁), (i₂, j₂)) => ((i₂, j₁), (i₁, j₂))

private def swapB {ι : Type*} : (ι × ι) × (ι × ι) → (ι × ι) × (ι × ι)
  | ((i₁, j₁), (i₂, j₂)) => ((i₁, j₂), (i₂, j₁))

private def swapC {ι : Type*} : (ι × ι) × (ι × ι) → (ι × ι) × (ι × ι)
  | ((i₁, j₁), (i₂, j₂)) => ((j₂, j₁), (i₂, i₁))

private def swapD {ι : Type*} : (ι × ι) × (ι × ι) → (ι × ι) × (ι × ι)
  | ((i₁, j₁), (i₂, j₂)) => ((i₁, i₂), (j₁, j₂))

/-- Four-SWAP 2-copy observable on `(ι × ι) × (ι × ι)` whose expectation on `(ρ ⊗ σ)^{⊗ 2}` is
`Tr(ρ²) + Tr(σ²) - 2 Tr(ρ σ) = ‖ρ - σ‖₂²`. -/
private def closenessKernel (ι : Type*) [DecidableEq ι] :
    Matrix ((ι × ι) × (ι × ι)) ((ι × ι) × (ι × ι)) ℂ :=
  involPermMat (swapA (ι := ι)) + involPermMat (swapB (ι := ι)) -
    involPermMat (swapC (ι := ι)) - involPermMat (swapD (ι := ι))

private theorem isHermitian_closenessKernel (ι : Type*) [DecidableEq ι] :
    (closenessKernel ι).IsHermitian := by
  have hA : (involPermMat (swapA (ι := ι))).IsHermitian :=
    involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hB : (involPermMat (swapB (ι := ι))).IsHermitian :=
    involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hC : (involPermMat (swapC (ι := ι))).IsHermitian :=
    involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hD : (involPermMat (swapD (ι := ι))).IsHermitian :=
    involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  unfold closenessKernel
  rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_sub, conjTranspose_add,
    hA.eq, hB.eq, hC.eq, hD.eq]

private theorem closenessKernel_swap_symm (ι : Type*) [DecidableEq ι]
    (x₁ x₂ y₁ y₂ : ι × ι) :
    closenessKernel ι (x₂, x₁) (y₂, y₁) = closenessKernel ι (x₁, x₂) (y₁, y₂) := by
  rcases x₁ with ⟨i₁, j₁⟩; rcases x₂ with ⟨i₂, j₂⟩
  rcases y₁ with ⟨i₁', j₁'⟩; rcases y₂ with ⟨i₂', j₂'⟩
  simp only [closenessKernel, Matrix.sub_apply, Matrix.add_apply, involPermMat, of_apply,
    swapA, swapB, swapC, swapD, Prod.mk.injEq]
  have hA : ((i₁ = i₂' ∧ j₂ = j₂') ∧ (i₂ = i₁' ∧ j₁ = j₁')) ↔
      ((i₂ = i₁' ∧ j₁ = j₁') ∧ (i₁ = i₂' ∧ j₂ = j₂')) := by tauto
  have hB : ((i₂ = i₂' ∧ j₁ = j₂') ∧ (i₁ = i₁' ∧ j₂ = j₁')) ↔
      ((i₁ = i₁' ∧ j₂ = j₁') ∧ (i₂ = i₂' ∧ j₁ = j₂')) := by tauto
  have hCD : ((j₁ = i₂' ∧ j₂ = j₂') ∧ (i₁ = i₁' ∧ i₂ = j₁')) ↔
      ((i₁ = i₁' ∧ i₂ = j₁') ∧ (j₁ = i₂' ∧ j₂ = j₂')) := by tauto
  have hDC : ((i₂ = i₂' ∧ i₁ = j₂') ∧ (j₂ = i₁' ∧ j₁ = j₁')) ↔
      ((j₂ = i₁' ∧ j₁ = j₁') ∧ (i₂ = i₂' ∧ i₁ = j₂')) := by tauto
  simp only [hA, hB, hCD, hDC]
  ring

/-- Trace of an involutive permutation matrix against a matrix `M` equals `∑ p, M (π p) p`. -/
private theorem trace_involPermMat_mul {α : Type*} [Fintype α] [DecidableEq α]
    (π : α → α) (M : Matrix α α ℂ) :
    (involPermMat π * M).trace = ∑ p : α, M (π p) p := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, involPermMat, of_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (π p)]
  · simp
  · intro q _ hq; simp [Ne.symm hq]
  · simp

/-- Exact expectation of `closenessKernel` on `(ρ ⊗ σ) ⊗ (ρ ⊗ σ)` equals `‖ρ - σ‖₂²`. -/
private theorem closenessKernel_mean_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (closenessKernel ι * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re =
      hilbertSchmidtNorm (ρ - σ) ^ 2 := by
  set W := (ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ)
  have htrA : (involPermMat (swapA (ι := ι)) * W).trace = (ρ * ρ).trace := by
    rw [trace_involPermMat_mul]
    simp only [W, swapA, kroneckerMap_apply, Fintype.sum_prod_type]
    have hfactor : ∀ i₁ j₁ : ι,
        (∑ i₂ : ι, ∑ j₂ : ι, ρ i₂ i₁ * σ j₁ j₁ * (ρ i₁ i₂ * σ j₂ j₂)) =
          (∑ i₂ : ι, ρ i₂ i₁ * ρ i₁ i₂) * (σ j₁ j₁ * ∑ j₂ : ι, σ j₂ j₂) := fun i₁ j₁ => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    simp_rw [hfactor, ← Finset.mul_sum, ← Finset.sum_mul]
    have htr_σ : (∑ j₁ : ι, σ j₁ j₁) = 1 := hσ.trace_eq_one
    rw [htr_σ, mul_one, mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_comm
  have htrB : (involPermMat (swapB (ι := ι)) * W).trace = (σ * σ).trace := by
    rw [trace_involPermMat_mul]
    simp only [W, swapB, kroneckerMap_apply, Fintype.sum_prod_type]
    have hfactor : ∀ i₁ j₁ : ι,
        (∑ i₂ : ι, ∑ j₂ : ι, ρ i₁ i₁ * σ j₂ j₁ * (ρ i₂ i₂ * σ j₁ j₂)) =
          (ρ i₁ i₁ * ∑ i₂ : ι, ρ i₂ i₂) * (∑ j₂ : ι, σ j₂ j₁ * σ j₁ j₂) := fun i₁ j₁ => by
      rw [Finset.mul_sum (a := ρ i₁ i₁), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    simp_rw [hfactor]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have htr_ρ : (∑ i₁ : ι, ρ i₁ i₁) = 1 := hρ.trace_eq_one
    simp_rw [htr_ρ, mul_one, one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_comm
  have htrC : (involPermMat (swapC (ι := ι)) * W).trace = (ρ * σ).trace := by
    rw [trace_involPermMat_mul]
    simp only [W, swapC, kroneckerMap_apply, Fintype.sum_prod_type]
    have hfactor : ∀ i₁ j₁ : ι,
        (∑ i₂ : ι, ∑ j₂ : ι, ρ j₂ i₁ * σ j₁ j₁ * (ρ i₂ i₂ * σ i₁ j₂)) =
          (σ j₁ j₁ * ∑ i₂ : ι, ρ i₂ i₂) * (∑ j₂ : ι, ρ j₂ i₁ * σ i₁ j₂) := fun i₁ j₁ => by
      rw [Finset.mul_sum (a := σ j₁ j₁), Finset.sum_mul]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    simp_rw [hfactor, ← Finset.sum_mul]
    have htr_ρ : (∑ i₂ : ι, ρ i₂ i₂) = 1 := hρ.trace_eq_one
    have htr_σ : (∑ j₁ : ι, σ j₁ j₁) = 1 := hσ.trace_eq_one
    simp_rw [htr_ρ, mul_one, htr_σ, one_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_comm
  have htrD : (involPermMat (swapD (ι := ι)) * W).trace = (ρ * σ).trace := by
    rw [trace_involPermMat_mul]
    simp only [W, swapD, kroneckerMap_apply, Fintype.sum_prod_type]
    have hfactor : ∀ i₁ j₁ : ι,
        (∑ i₂ : ι, ∑ j₂ : ι, ρ i₁ i₁ * σ i₂ j₁ * (ρ j₁ i₂ * σ j₂ j₂)) =
          (ρ i₁ i₁ * ∑ j₂ : ι, σ j₂ j₂) * (∑ i₂ : ι, ρ j₁ i₂ * σ i₂ j₁) := fun i₁ j₁ => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j₂ _ => by ring
    simp_rw [hfactor]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    have htr_ρ : (∑ i₁ : ι, ρ i₁ i₁) = 1 := hρ.trace_eq_one
    have htr_σ : (∑ j₂ : ι, σ j₂ j₂) = 1 := hσ.trace_eq_one
    simp_rw [htr_σ, mul_one, htr_ρ, one_mul]
    rfl
  have htr_total : (closenessKernel ι * W).trace = ((ρ - σ)ᴴ * (ρ - σ)).trace := by
    unfold closenessKernel
    simp only [Matrix.sub_mul, Matrix.add_mul, trace_sub, trace_add, htrA, htrB, htrC, htrD]
    rw [conjTranspose_sub, hρ.posSemidef.isHermitian.eq, hσ.posSemidef.isHermitian.eq,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub, trace_sub,
      Matrix.trace_mul_comm σ ρ]
    ring
  rw [htr_total, (hilbertSchmidtNorm_sq (ρ - σ)).symm]

/-- Operator-square bound via the non-commutative 4-term parallelogram law:
`Re Tr(closenessKernel² (ω ⊗ₖ ω)) ≤ 16` for every density matrix `ω`. -/
private theorem closenessKernel_sq_trace_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : Matrix (ι × ι) (ι × ι) ℂ} (hω : IsDensityMatrix ω) :
    (closenessKernel ι * closenessKernel ι * (ω ⊗ₖ ω)).trace.re ≤ 16 := by
  set A := involPermMat (swapA (ι := ι))
  set B := involPermMat (swapB (ι := ι))
  set C := involPermMat (swapC (ι := ι))
  set D := involPermMat (swapD (ι := ι))
  have hAh : Aᴴ = A := (involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl).eq
  have hBh : Bᴴ = B := (involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl).eq
  have hCh : Cᴴ = C := (involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl).eq
  have hDh : Dᴴ = D := (involPermMat_isHermitian fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl).eq
  have hA2 : A * A = 1 := involPermMat_mul_self fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hB2 : B * B = 1 := involPermMat_mul_self fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hC2 : C * C = 1 := involPermMat_mul_self fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  have hD2 : D * D = 1 := involPermMat_mul_self fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  set M₁ := A + B - C - D
  set M₂ := A - B - C + D
  set M₃ := A + B + C + D
  set M₄ := A - B + C - D
  have hpar : M₁ * M₁ + M₂ * M₂ + M₃ * M₃ + M₄ * M₄ = (16 : ℂ) • 1 := by
    have hexp : M₁ * M₁ + M₂ * M₂ + M₃ * M₃ + M₄ * M₄ =
        (4 : ℂ) • (A * A + B * B + C * C + D * D) := by
      have h4 : ∀ Z : Matrix ((ι × ι) × (ι × ι)) ((ι × ι) × (ι × ι)) ℂ,
          (4 : ℂ) • Z = Z + Z + Z + Z := fun Z => by
        ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
      rw [h4]
      simp only [M₁, M₂, M₃, M₄]
      noncomm_ring
    rw [hexp, hA2, hB2, hC2, hD2]
    ext p q
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hM2_psd : (M₂ * M₂).PosSemidef := by
    have hM2h : M₂ᴴ = M₂ := by
      simp only [M₂, conjTranspose_add, conjTranspose_sub, hAh, hBh, hCh, hDh]
    simpa only [hM2h] using Matrix.posSemidef_conjTranspose_mul_self M₂
  have hM3_psd : (M₃ * M₃).PosSemidef := by
    have hM3h : M₃ᴴ = M₃ := by
      simp only [M₃, conjTranspose_add, hAh, hBh, hCh, hDh]
    simpa only [hM3h] using Matrix.posSemidef_conjTranspose_mul_self M₃
  have hM4_psd : (M₄ * M₄).PosSemidef := by
    have hM4h : M₄ᴴ = M₄ := by
      simp only [M₄, conjTranspose_add, conjTranspose_sub, hAh, hBh, hCh, hDh]
    simpa only [hM4h] using Matrix.posSemidef_conjTranspose_mul_self M₄
  have hdiff_psd : ((16 : ℂ) • (1 : Matrix ((ι × ι) × (ι × ι)) ((ι × ι) × (ι × ι)) ℂ) -
      closenessKernel ι * closenessKernel ι).PosSemidef := by
    have heq : (16 : ℂ) • (1 : Matrix ((ι × ι) × (ι × ι)) ((ι × ι) × (ι × ι)) ℂ) -
        closenessKernel ι * closenessKernel ι = M₂ * M₂ + M₃ * M₃ + M₄ * M₄ := by
      change (16 : ℂ) • 1 - M₁ * M₁ = _
      rw [← hpar]; abel
    rw [heq]
    exact (hM2_psd.add hM3_psd).add hM4_psd
  have hnn : 0 ≤ (((16 : ℂ) • 1 - closenessKernel ι * closenessKernel ι) * (ω ⊗ₖ ω)).trace.re :=
    (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg
      (hω.posSemidef.kronecker hω.posSemidef))).1
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    Matrix.trace_kronecker, hω.trace_eq_one, mul_one, smul_eq_mul, mul_one] at hnn
  simp only [Complex.sub_re, Complex.re_ofNat] at hnn
  linarith

/-- For any density matrix `ω`, `1 - ω` is positive semidefinite. -/
private theorem posSemidef_one_sub_of_isDensityMatrix {α : Type*} [Fintype α] [DecidableEq α]
    {ω : Matrix α α ℂ} (hω : IsDensityMatrix ω) : (1 - ω).PosSemidef := by
  have hH := hω.posSemidef.isHermitian
  let U : Matrix α α ℂ := (hH.eigenvectorUnitary : Matrix α α ℂ)
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hspec : ω = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hev_nn : ∀ i, 0 ≤ hH.eigenvalues i := fun i => hω.posSemidef.eigenvalues_nonneg i
  have hev_sum : ∑ i : α, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [hω.trace_eq_one] at htr
    have hre := congrArg Complex.re htr
    simpa [Complex.re_sum] using hre.symm
  have hev_le1 : ∀ i, hH.eigenvalues i ≤ 1 := fun i => by
    rw [← hev_sum]
    exact Finset.single_le_sum (fun j _ => hev_nn j) (Finset.mem_univ i)
  have heq : 1 - ω = U * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec, ← hUUh]
    calc U * Uᴴ - U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ
        = U * (1 - Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((1 - hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          congr 2; ext i j
          simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
          by_cases h : i = j
          · subst h; simp
          · simp [h]
  rw [heq]
  refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  exact_mod_cast (sub_nonneg.mpr (hev_le1 i))

/-- Exact marginal of `closenessKernel` on `ρ ⊗ₖ σ`:
`uStatMarginal (closenessKernel ι) (ρ ⊗ₖ σ) = (ρ - σ) ⊗ₖ 1 - 1 ⊗ₖ (ρ - σ)`. -/
private theorem uStatMarginal_closenessKernel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    uStatMarginal (closenessKernel ι) (ρ ⊗ₖ σ) =
      (ρ - σ) ⊗ₖ (1 : Matrix ι ι ℂ) - (1 : Matrix ι ι ℂ) ⊗ₖ (ρ - σ) := by
  ext ⟨i₁, j₁⟩ ⟨i₁', j₁'⟩
  rw [uStatMarginal_apply]
  simp only [closenessKernel, Matrix.sub_apply, Matrix.add_apply, involPermMat, of_apply,
    kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hsplit : ∀ (i₂ j₂ i₂' j₂' : ι),
      ((if swapA ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0) +
       (if swapB ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0) -
       (if swapC ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0) -
       (if swapD ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0)) *
        (ρ i₂' i₂ * σ j₂' j₂) =
      (if ((i₂, j₁), (i₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) +
      (if ((i₁, j₂), (i₂, j₁)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) -
      (if ((j₂, j₁), (i₂, i₁)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) -
      (if ((i₁, i₂), (j₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) := by
    intro i₂ j₂ i₂' j₂'
    have hA : (if swapA ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0) =
        if ((i₂, j₁), (i₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0 := by
      by_cases h : ((i₂, j₁), (i₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) <;> simp [swapA, h]
    have hB : (if swapB ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0) =
        if ((i₁, j₂), (i₂, j₁)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0 := by
      by_cases h : ((i₁, j₂), (i₂, j₁)) = ((i₁', j₁'), (i₂', j₂')) <;> simp [swapB, h]
    have hC : (if swapC ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0) =
        if ((j₂, j₁), (i₂, i₁)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0 := by
      by_cases h : ((j₂, j₁), (i₂, i₁)) = ((i₁', j₁'), (i₂', j₂')) <;> simp [swapC, h]
    have hD : (if swapD ((i₁, j₁), (i₂, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0) =
        if ((i₁, i₂), (j₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then (1 : ℂ) else 0 := by
      by_cases h : ((i₁, i₂), (j₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) <;> simp [swapD, h]
    rw [hA, hB, hC, hD]
    simp only [sub_mul, add_mul, ite_mul, one_mul, zero_mul]
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : (∑ i₂, ∑ j₂, ∑ i₂', ∑ j₂',
        if ((i₂, j₁), (i₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) =
      ρ i₁ i₁' * (if j₁ = j₁' then 1 else 0) := by
    rw [Finset.sum_eq_single i₁']
    · have hinner : ∀ j₂ : ι, (∑ i₂', ∑ j₂',
          if ((i₁', j₁), (i₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₁' * σ j₂' j₂ else 0) =
          if j₁ = j₁' then ρ i₁ i₁' * σ j₂ j₂ else 0 := fun j₂ => by
        rw [Finset.sum_eq_single i₁]
        · rw [Finset.sum_eq_single j₂]
          · simp
          · intro j₂' _ hne; simp [Ne.symm hne]
          · simp
        · intro i₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · simp
      simp_rw [hinner]
      by_cases hj : j₁ = j₁'
      · simp only [hj, ↓reduceIte, ← Finset.mul_sum]
        have htr : ∑ j₂ : ι, σ j₂ j₂ = 1 := hσ.trace_eq_one
        rw [htr, mul_one]
      · simp [hj]
    · intro i₂ _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne]
    · simp
  have hB : (∑ i₂, ∑ j₂, ∑ i₂', ∑ j₂',
        if ((i₁, j₂), (i₂, j₁)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) =
      (if i₁ = i₁' then 1 else 0) * σ j₁ j₁' := by
    have hinner : ∀ i₂ : ι, (∑ j₂, ∑ i₂', ∑ j₂',
        if ((i₁, j₂), (i₂, j₁)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) =
        if i₁ = i₁' then ρ i₂ i₂ * σ j₁ j₁' else 0 := fun i₂ => by
      rw [Finset.sum_eq_single j₁']
      · rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_eq_single j₁]
          · simp
          · intro j₂' _ hne; simp [Ne.symm hne]
          · simp
        · intro i₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · simp
      · intro j₂ _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · simp
    simp_rw [hinner]
    by_cases hi : i₁ = i₁'
    · simp only [hi, ↓reduceIte, ← Finset.sum_mul]
      have htr : ∑ i₂ : ι, ρ i₂ i₂ = 1 := hρ.trace_eq_one
      rw [htr, one_mul]
    · simp [hi]
  have hC : (∑ i₂, ∑ j₂, ∑ i₂', ∑ j₂',
        if ((j₂, j₁), (i₂, i₁)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) =
      σ i₁ i₁' * (if j₁ = j₁' then 1 else 0) := by
    have hinner : ∀ i₂ : ι, (∑ j₂, ∑ i₂', ∑ j₂',
        if ((j₂, j₁), (i₂, i₁)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) =
        if j₁ = j₁' then ρ i₂ i₂ * σ i₁ i₁' else 0 := fun i₂ => by
      rw [Finset.sum_eq_single i₁']
      · rw [Finset.sum_eq_single i₂]
        · rw [Finset.sum_eq_single i₁]
          · simp
          · intro j₂' _ hne; simp [Ne.symm hne]
          · simp
        · intro i₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · simp
      · intro j₂ _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · simp
    simp_rw [hinner]
    by_cases hj : j₁ = j₁'
    · simp only [hj, ↓reduceIte, ← Finset.sum_mul]
      have htr : ∑ i₂ : ι, ρ i₂ i₂ = 1 := hρ.trace_eq_one
      rw [htr, one_mul, mul_one]
    · simp [hj]
  have hD : (∑ i₂, ∑ j₂, ∑ i₂', ∑ j₂',
        if ((i₁, i₂), (j₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' i₂ * σ j₂' j₂ else 0) =
      (if i₁ = i₁' then 1 else 0) * ρ j₁ j₁' := by
    rw [Finset.sum_eq_single j₁']
    · have hinner : ∀ j₂ : ι, (∑ i₂', ∑ j₂',
          if ((i₁, j₁'), (j₁, j₂)) = ((i₁', j₁'), (i₂', j₂')) then ρ i₂' j₁' * σ j₂' j₂ else 0) =
          if i₁ = i₁' then ρ j₁ j₁' * σ j₂ j₂ else 0 := fun j₂ => by
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single j₂]
          · simp
          · intro j₂' _ hne; simp [Ne.symm hne]
          · simp
        · intro i₂' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
        · simp
      simp_rw [hinner]
      by_cases hi : i₁ = i₁'
      · simp only [hi, ↓reduceIte, ← Finset.mul_sum]
        have htr : ∑ j₂ : ι, σ j₂ j₂ = 1 := hσ.trace_eq_one
        rw [htr, mul_one, one_mul]
      · simp [hi]
    · intro i₂ _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [hne]
    · simp
  rw [hA, hB, hC, hD]
  ring

/-- Linear variance term bound:
`Re Tr(uStatMarginal (closenessKernel ι) (ρ ⊗ₖ σ)² * (ρ ⊗ₖ σ)) ≤ 4 ‖ρ - σ‖₂²`. -/
private theorem uStatMarginal_closenessKernel_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ σ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (uStatMarginal (closenessKernel ι) (ρ ⊗ₖ σ) *
      uStatMarginal (closenessKernel ι) (ρ ⊗ₖ σ) * (ρ ⊗ₖ σ)).trace.re ≤
      4 * hilbertSchmidtNorm (ρ - σ) ^ 2 := by
  rw [uStatMarginal_closenessKernel hρ hσ]
  set Δ := ρ - σ
  have hΔh : Δᴴ = Δ := by
    simp only [Δ, conjTranspose_sub, hρ.posSemidef.isHermitian.eq, hσ.posSemidef.isHermitian.eq]
  set X : Matrix (ι × ι) (ι × ι) ℂ := Δ ⊗ₖ (1 : Matrix ι ι ℂ)
  set Y : Matrix (ι × ι) (ι × ι) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ Δ
  have hXh : Xᴴ = X := by
    simp only [X, Matrix.conjTranspose_kronecker, hΔh, conjTranspose_one]
  have hYh : Yᴴ = Y := by
    simp only [Y, Matrix.conjTranspose_kronecker, hΔh, conjTranspose_one]
  have hpar : (X - Y) * (X - Y) + (X + Y) * (X + Y) = (2 : ℂ) • (X * X + Y * Y) := by
    have h2 : ∀ Z : Matrix (ι × ι) (ι × ι) ℂ, (2 : ℂ) • Z = Z + Z := fun Z => by
      ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
    rw [h2]; noncomm_ring
  have hXY_psd : ((X + Y) * (X + Y)).PosSemidef := by
    have hH : (X + Y)ᴴ = X + Y := by rw [conjTranspose_add, hXh, hYh]
    simpa only [hH] using Matrix.posSemidef_conjTranspose_mul_self (X + Y)
  have hle_par : ((X - Y) * (X - Y) * (ρ ⊗ₖ σ)).trace.re ≤
      2 * (X * X * (ρ ⊗ₖ σ)).trace.re + 2 * (Y * Y * (ρ ⊗ₖ σ)).trace.re := by
    have hnn : 0 ≤ (((2 : ℂ) • (X * X + Y * Y) - (X - Y) * (X - Y)) * (ρ ⊗ₖ σ)).trace.re := by
      have heq : (2 : ℂ) • (X * X + Y * Y) - (X - Y) * (X - Y) = (X + Y) * (X + Y) := by
        rw [← hpar]; abel
      rw [heq]
      exact (Complex.nonneg_iff.mp (hXY_psd.trace_mul_nonneg
        (hρ.posSemidef.kronecker hσ.posSemidef))).1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, trace_sub, trace_smul, trace_add,
      smul_eq_mul] at hnn
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.add_re] at hnn
    linarith
  have hΔ2_le : ∀ {τ : Matrix ι ι ℂ}, IsDensityMatrix τ →
      (Δ * Δ * τ).trace.re ≤ hilbertSchmidtNorm Δ ^ 2 := fun {τ} hτ => by
    have hΔ2_psd : (Δ * Δ).PosSemidef := by
      simpa only [hΔh] using Matrix.posSemidef_conjTranspose_mul_self Δ
    have hnn : 0 ≤ ((Δ * Δ) * (1 - τ)).trace.re :=
      (Complex.nonneg_iff.mp (hΔ2_psd.trace_mul_nonneg
        (posSemidef_one_sub_of_isDensityMatrix hτ))).1
    rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re] at hnn
    have hhs : (Δ * Δ).trace.re = hilbertSchmidtNorm Δ ^ 2 := by
      rw [hilbertSchmidtNorm_sq Δ, hΔh]
    linarith
  have hX_tr : (X * X * (ρ ⊗ₖ σ)).trace.re = (Δ * Δ * ρ).trace.re := by
    have hmul : X * X * (ρ ⊗ₖ σ) = (Δ * Δ * ρ) ⊗ₖ σ := by
      simp only [X, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [hmul, Matrix.trace_kronecker, hσ.trace_eq_one, mul_one]
  have hY_tr : (Y * Y * (ρ ⊗ₖ σ)).trace.re = (Δ * Δ * σ).trace.re := by
    have hmul : Y * Y * (ρ ⊗ₖ σ) = ρ ⊗ₖ (Δ * Δ * σ) := by
      simp only [Y, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
    rw [hmul, Matrix.trace_kronecker, hρ.trace_eq_one, one_mul]
  rw [hX_tr, hY_tr] at hle_par
  linarith [hΔ2_le hρ, hΔ2_le hσ]

/-- **General dimension-free two-state `ℓ₂` closeness tester**:
for any `0 ≤ α < β`, `0 < η`, and `n ≥ 2` satisfying
`128 ≤ η n² ((β² - α²) / 2)²` and `32 β² ≤ η n ((β² - α²) / 2)²`,
there exists a `ClosenessProtocol ι n` that accepts with probability `≥ 1 - η` whenever
`‖ρ - σ‖₂ ≤ α` and accepts with probability `≤ η` whenever `‖ρ - σ‖₂ ≥ β`. -/
theorem closeness_upper_general (ι : Type*) [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hn : 2 ≤ n) {α β η : ℝ} (hα : 0 ≤ α) (hαβ : α < β) (_hη : 0 < η)
    (hn1 : 128 ≤ η * (n : ℝ) ^ 2 * ((β ^ 2 - α ^ 2) / 2) ^ 2)
    (hn2 : 32 * β ^ 2 ≤ η * (n : ℝ) * ((β ^ 2 - α ^ 2) / 2) ^ 2) :
    ∃ M : ClosenessProtocol ι n,
      (∀ {ρ σ : Matrix ι ι ℂ}, IsDensityMatrix ρ → IsDensityMatrix σ →
        hilbertSchmidtNorm (ρ - σ) ≤ α → 1 - η ≤ closenessAcceptProb M ρ σ) ∧
      (∀ {ρ σ : Matrix ι ι ℂ}, IsDensityMatrix ρ → IsDensityMatrix σ →
        β ≤ hilbertSchmidtNorm (ρ - σ) → closenessAcceptProb M ρ σ ≤ η) := by
  let H := closenessKernel ι
  have hH : H.IsHermitian := isHermitian_closenessKernel ι
  have hsym := closenessKernel_swap_symm ι
  let τ : ℝ := (α ^ 2 + β ^ 2) / 2
  let g : ℝ := (β ^ 2 - α ^ 2) / 2
  have hβ_pos : 0 < β := lt_of_le_of_lt hα hαβ
  have hg_pos : 0 < g := by dsimp only [g]; nlinarith
  let M0 : POVM Bool (Fin n → ι × ι) := spectralThresholdPOVM (isHermitian_uStat n hH) τ
  let e := zipCopiesEquiv ι n
  let M : ClosenessProtocol ι n :=
    { effect := fun b => Matrix.reindex e.symm e.symm (M0.effect b)
      posSemidef := fun b => (M0.posSemidef b).submatrix e
      sum_effect := by
        ext p q
        simp only [Matrix.sum_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, Matrix.one_apply]
        have h1 := congrFun (congrFun M0.sum_effect (e p)) (e q)
        simp only [Matrix.sum_apply, Matrix.one_apply] at h1
        rw [h1]
        by_cases h : p = q
        · subst h; simp
        · simp [h] }
  have hacc_eq : ∀ (ρ σ : Matrix ι ι ℂ),
      closenessAcceptProb M ρ σ = M0.densityProb (tensorPowerState n (ρ ⊗ₖ σ)) true := by
    intro ρ σ
    simp only [closenessAcceptProb_eq, POVM.densityProb, M]
    congr 1
    rw [← reindex_tensorPower_kronecker n ρ σ]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_symm]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun q _ => by simp only [e, Equiv.symm_apply_apply]
  have hvar_bound : ∀ {ρ σ : Matrix ι ι ℂ}, IsDensityMatrix ρ → IsDensityMatrix σ →
      (uStat n H * uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re -
        (uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re ^ 2 ≤
        64 / (n : ℝ) ^ 2 + 16 * hilbertSchmidtNorm (ρ - σ) ^ 2 / (n : ℝ) := by
    intro ρ σ hρ hσ
    have hω : IsDensityMatrix (ρ ⊗ₖ σ) :=
      ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
    rw [uStat_mean_eq hn H hω, uStat_variance_eq hn hH hsym hω]
    have hmean := closenessKernel_mean_eq hρ hσ
    have hsq := closenessKernel_sq_trace_le hω
    have hmarg := uStatMarginal_closenessKernel_sq_le hρ hσ
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hnm1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hprod_ge : (n : ℝ) ^ 2 / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
    have hc1 : 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hc2 : 4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 4 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    have ht1 : (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((H * H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re -
            (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re ^ 2) ≤
        64 / (n : ℝ) ^ 2 := by
      have hle16 : (H * H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re -
            (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re ^ 2 ≤ 16 := by
        nlinarith [sq_nonneg (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re]
      calc (2 / ((n : ℝ) * ((n : ℝ) - 1))) *
              ((H * H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re -
                (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re ^ 2)
          ≤ (2 / ((n : ℝ) * ((n : ℝ) - 1))) * 16 :=
            mul_le_mul_of_nonneg_left hle16 (by positivity)
        _ ≤ (4 / (n : ℝ) ^ 2) * 16 := mul_le_mul_of_nonneg_right hc1 (by norm_num)
        _ = 64 / (n : ℝ) ^ 2 := by ring
    have ht2 : (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) *
          ((uStatMarginal H (ρ ⊗ₖ σ) * uStatMarginal H (ρ ⊗ₖ σ) * (ρ ⊗ₖ σ)).trace.re -
            (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re ^ 2) ≤
        16 * hilbertSchmidtNorm (ρ - σ) ^ 2 / (n : ℝ) := by
      have hle4 : (uStatMarginal H (ρ ⊗ₖ σ) * uStatMarginal H (ρ ⊗ₖ σ) * (ρ ⊗ₖ σ)).trace.re -
            (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re ^ 2 ≤ 4 * hilbertSchmidtNorm (ρ - σ) ^ 2 := by
        nlinarith [sq_nonneg (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re]
      calc (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) *
              ((uStatMarginal H (ρ ⊗ₖ σ) * uStatMarginal H (ρ ⊗ₖ σ) * (ρ ⊗ₖ σ)).trace.re -
                (H * ((ρ ⊗ₖ σ) ⊗ₖ (ρ ⊗ₖ σ))).trace.re ^ 2)
          ≤ (4 * ((n : ℝ) - 2) / ((n : ℝ) * ((n : ℝ) - 1))) *
              (4 * hilbertSchmidtNorm (ρ - σ) ^ 2) :=
            mul_le_mul_of_nonneg_left hle4 (by positivity)
        _ ≤ (4 / (n : ℝ)) * (4 * hilbertSchmidtNorm (ρ - σ) ^ 2) :=
            mul_le_mul_of_nonneg_right hc2 (by positivity)
        _ = 16 * hilbertSchmidtNorm (ρ - σ) ^ 2 / (n : ℝ) := by ring
    linarith
  have h1_half : 64 / ((n : ℝ) ^ 2 * g ^ 2) ≤ η / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn1' : 128 ≤ η * (n : ℝ) ^ 2 * g ^ 2 := hn1
    linarith
  have h2_half : 16 * β ^ 2 / ((n : ℝ) * g ^ 2) ≤ η / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hn2' : 32 * β ^ 2 ≤ η * (n : ℝ) * g ^ 2 := hn2
    linarith
  refine ⟨M, ?_, ?_⟩
  · -- Completeness: ‖ρ - σ‖₂ ≤ α
    intro ρ σ hρ hσ hclose
    have hω : IsDensityMatrix (ρ ⊗ₖ σ) :=
      ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
    have hmean : (uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re =
        hilbertSchmidtNorm (ρ - σ) ^ 2 := by
      rw [uStat_mean_eq hn H hω, closenessKernel_mean_eq hρ hσ]
    have hu_le : hilbertSchmidtNorm (ρ - σ) ^ 2 ≤ α ^ 2 :=
      pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) hclose 2
    have hgap : g ≤ τ - hilbertSchmidtNorm (ρ - σ) ^ 2 := by dsimp only [g, τ]; linarith
    have hcheb := quantum_chebyshev_accept_ge (isHermitian_uStat n hH)
      (isDensityMatrix_tensorPowerState n hω) (τ := τ) (by rw [hmean]; linarith)
    rw [hacc_eq ρ σ]
    have hv := hvar_bound hρ hσ
    rw [hmean] at hcheb hv
    have hdiv_le : ((uStat n H * uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re -
          (hilbertSchmidtNorm (ρ - σ) ^ 2) ^ 2) / (τ - hilbertSchmidtNorm (ρ - σ) ^ 2) ^ 2 ≤
        η := by
      have hden : g ^ 2 ≤ (τ - hilbertSchmidtNorm (ρ - σ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ hg_pos.le hgap 2
      have hnum : (uStat n H * uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re -
            (hilbertSchmidtNorm (ρ - σ) ^ 2) ^ 2 ≤
          64 / (n : ℝ) ^ 2 + 16 * β ^ 2 / (n : ℝ) := by
        have hα2_le : hilbertSchmidtNorm (ρ - σ) ^ 2 ≤ β ^ 2 := hu_le.trans (by nlinarith)
        have : 16 * hilbertSchmidtNorm (ρ - σ) ^ 2 / (n : ℝ) ≤ 16 * β ^ 2 / (n : ℝ) := by
          gcongr
        linarith
      calc ((uStat n H * uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re -
              (hilbertSchmidtNorm (ρ - σ) ^ 2) ^ 2) / (τ - hilbertSchmidtNorm (ρ - σ) ^ 2) ^ 2
          ≤ (64 / (n : ℝ) ^ 2 + 16 * β ^ 2 / (n : ℝ)) / g ^ 2 := by
            have hnum_nn : 0 ≤ 64 / (n : ℝ) ^ 2 + 16 * β ^ 2 / (n : ℝ) := by positivity
            exact div_le_div₀ hnum_nn hnum (sq_pos_of_pos hg_pos) hden
        _ = 64 / ((n : ℝ) ^ 2 * g ^ 2) + 16 * β ^ 2 / ((n : ℝ) * g ^ 2) := by
            rw [add_div, div_div, div_div]
        _ ≤ η / 2 + η / 2 := add_le_add h1_half h2_half
        _ = η := by ring
    linarith
  · -- Soundness: β ≤ ‖ρ - σ‖₂
    intro ρ σ hρ hσ hfar
    have hω : IsDensityMatrix (ρ ⊗ₖ σ) :=
      ⟨hρ.posSemidef.kronecker hσ.posSemidef, by
        rw [Matrix.trace_kronecker, hρ.trace_eq_one, hσ.trace_eq_one, mul_one]⟩
    have hmean : (uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re =
        hilbertSchmidtNorm (ρ - σ) ^ 2 := by
      rw [uStat_mean_eq hn H hω, closenessKernel_mean_eq hρ hσ]
    set u := hilbertSchmidtNorm (ρ - σ) ^ 2
    have hu_ge : β ^ 2 ≤ u := pow_le_pow_left₀ hβ_pos.le hfar 2
    have hgap : g ≤ u - τ := by dsimp only [g, τ]; linarith
    have hcheb := quantum_chebyshev_accept_le (isHermitian_uStat n hH)
      (isDensityMatrix_tensorPowerState n hω) (τ := τ) (by rw [hmean]; linarith)
    rw [hacc_eq ρ σ]
    have hv := hvar_bound hρ hσ
    rw [hmean] at hcheb hv
    have hu_ratio : u / (u - τ) ^ 2 ≤ β ^ 2 / g ^ 2 := by
      rw [div_le_div_iff₀ (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hg_pos)]
      have hs : 0 ≤ u - β ^ 2 := by linarith
      have hg_le : g ≤ β ^ 2 / 2 := by dsimp only [g]; nlinarith
      have hdecomp : u - τ = (u - β ^ 2) + g := by dsimp only [g, τ]; ring
      rw [hdecomp]
      have hid : β ^ 2 * ((u - β ^ 2) + g) ^ 2 - u * g ^ 2 =
          β ^ 2 * (u - β ^ 2) ^ 2 + (u - β ^ 2) * g * (2 * β ^ 2 - g) := by ring
      have hterm : 0 ≤ (u - β ^ 2) * g * (2 * β ^ 2 - g) :=
        mul_nonneg (mul_nonneg hs hg_pos.le) (by linarith)
      nlinarith [sq_nonneg (u - β ^ 2)]
    have hden : g ^ 2 ≤ (u - τ) ^ 2 := pow_le_pow_left₀ hg_pos.le hgap 2
    have hbound : ((uStat n H * uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re - u ^ 2) /
          (u - τ) ^ 2 ≤ η := by
      calc ((uStat n H * uStat n H * tensorPowerState n (ρ ⊗ₖ σ)).trace.re - u ^ 2) / (u - τ) ^ 2
          ≤ (64 / (n : ℝ) ^ 2 + 16 * u / (n : ℝ)) / (u - τ) ^ 2 :=
            div_le_div_of_nonneg_right hv (sq_nonneg _)
        _ = (64 / (n : ℝ) ^ 2) / (u - τ) ^ 2 + (16 / (n : ℝ)) * (u / (u - τ) ^ 2) := by ring
        _ ≤ (64 / (n : ℝ) ^ 2) / g ^ 2 + (16 / (n : ℝ)) * (β ^ 2 / g ^ 2) := by
            have h1 : (64 / (n : ℝ) ^ 2) / (u - τ) ^ 2 ≤ (64 / (n : ℝ) ^ 2) / g ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hg_pos) hden
            have h2 : (16 / (n : ℝ)) * (u / (u - τ) ^ 2) ≤ (16 / (n : ℝ)) * (β ^ 2 / g ^ 2) :=
              mul_le_mul_of_nonneg_left hu_ratio (by positivity)
            linarith
        _ = 64 / ((n : ℝ) ^ 2 * g ^ 2) + 16 * β ^ 2 / ((n : ℝ) * g ^ 2) := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [hn0, hg_pos.ne']
        _ ≤ η / 2 + η / 2 := add_le_add h1_half h2_half
        _ = η := by ring
    exact hcheb.trans hbound

/-- **Lemma 2.4 (`BOW17`), Part 2 — Upper bound** (`main.tex` L495):
for any finite-dimensional Hilbert space `ι`, any `ε > 0`, and any `n ≥ 4000000 / ε²` (`n ≥ 2`),
there exists a two-state closeness tester on `n` copies of `ρ` and `n` copies of `σ` that accepts
with probability `≥ 2/3` when `‖ρ - σ‖₂ < 0.99 ε` and rejects with probability `≥ 2/3` (accepts
with probability `≤ 1/3`) when `‖ρ - σ‖₂ > ε`. -/
theorem lemma_2_4_closeness_upper (ι : Type*) [Fintype ι] [DecidableEq ι]
    {ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn2 : 2 ≤ n) (hn : 4000000 / ε ^ 2 ≤ (n : ℝ)) :
    ∃ M : ClosenessProtocol ι n,
      (∀ {ρ σ : Matrix ι ι ℂ}, IsDensityMatrix ρ → IsDensityMatrix σ →
        hilbertSchmidtNorm (ρ - σ) < (99 / 100 : ℝ) * ε →
        (2 : ℝ) / 3 ≤ closenessAcceptProb M ρ σ) ∧
      (∀ {ρ σ : Matrix ι ι ℂ}, IsDensityMatrix ρ → IsDensityMatrix σ →
        ε < hilbertSchmidtNorm (ρ - σ) →
        closenessAcceptProb M ρ σ ≤ (1 : ℝ) / 3) := by
  have hgap : (ε ^ 2 / 200) ≤ (ε ^ 2 - ((99 / 100 : ℝ) * ε) ^ 2) / 2 := by
    have hval : (ε ^ 2 - ((99 / 100 : ℝ) * ε) ^ 2) / 2 = (199 / 20000 : ℝ) * ε ^ 2 := by ring
    rw [hval]; nlinarith [sq_pos_of_pos hε]
  have hg2 : (ε ^ 2 / 200) ^ 2 ≤ ((ε ^ 2 - ((99 / 100 : ℝ) * ε) ^ 2) / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hgap 2
  have hn_mul : 4000000 ≤ (n : ℝ) * ε ^ 2 := by
    rwa [div_le_iff₀ (sq_pos_of_pos hε)] at hn
  have hcond1 : 128 ≤ (1 / 3 : ℝ) * (n : ℝ) ^ 2 *
      ((ε ^ 2 - ((99 / 100 : ℝ) * ε) ^ 2) / 2) ^ 2 := by
    have h1 : 128 ≤ (1 / 3 : ℝ) * ((n : ℝ) * ε ^ 2) ^ 2 / 40000 := by
      have : (4000000 : ℝ) ^ 2 ≤ ((n : ℝ) * ε ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hn_mul 2
      linarith
    have heq : (1 / 3 : ℝ) * ((n : ℝ) * ε ^ 2) ^ 2 / 40000 =
        (1 / 3 : ℝ) * (n : ℝ) ^ 2 * (ε ^ 2 / 200) ^ 2 := by ring
    rw [heq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
  have hcond2 : 32 * ε ^ 2 ≤ (1 / 3 : ℝ) * (n : ℝ) *
      ((ε ^ 2 - ((99 / 100 : ℝ) * ε) ^ 2) / 2) ^ 2 := by
    have h1 : 32 * ε ^ 2 ≤ (1 / 3 : ℝ) * (n : ℝ) * (ε ^ 2 / 200) ^ 2 := by
      have heq : (1 / 3 : ℝ) * (n : ℝ) * (ε ^ 2 / 200) ^ 2 =
          ((n : ℝ) * ε ^ 2 / 120000) * ε ^ 2 := by ring
      rw [heq]
      have hcoef : (32 : ℝ) ≤ (n : ℝ) * ε ^ 2 / 120000 := by linarith
      exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg ε)
    exact h1.trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
  obtain ⟨M, hcomp, hsound⟩ := closeness_upper_general ι hn2 (α := (99 / 100 : ℝ) * ε) (β := ε)
    (η := 1 / 3) (by positivity) (by linarith) (by norm_num) hcond1 hcond2
  refine ⟨M, fun hρ hσ hlt => ?_, fun hρ hσ hgt => hsound hρ hσ hgt.le⟩
  have h1 := hcomp hρ hσ hlt.le
  linarith

end ClosenessUpper

/-! ### Matching `Ω(1 / ε²)` lower bound -/

section ClosenessLower

/-- **Lemma 2.4 (`BOW17`), Part 2 — Lower bound** (`main.tex` L495):
for any dimension `d ≥ 2` and `0 < ε ≤ 1 / 4`, any two-state closeness tester distinguishing
`‖ρ - σ‖₂ < 0.99 ε` from `‖ρ - σ‖₂ > ε` with error probability `≤ 1/3` requires at least
`n ≥ 1 / (18 ε²)` copies of each state. -/
theorem lemma_2_4_closeness_lower {d n : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (M : ClosenessProtocol (Fin d) n)
    (hcomp : ∀ {ρ σ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ → IsDensityMatrix σ →
      hilbertSchmidtNorm (ρ - σ) < (99 / 100 : ℝ) * ε →
      (2 : ℝ) / 3 ≤ closenessAcceptProb M ρ σ)
    (hsound : ∀ {ρ σ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ → IsDensityMatrix σ →
      ε < hilbertSchmidtNorm (ρ - σ) →
      closenessAcceptProb M ρ σ ≤ (1 : ℝ) / 3) :
    1 / (18 * ε ^ 2) ≤ (n : ℝ) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; simp [i0, i1] at this
  let σ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i =>
    if i = i0 then ((1 / 2 : ℝ) : ℂ) else if i = i1 then ((1 / 2 : ℝ) : ℂ) else 0
  let ρ₁ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i =>
    if i = i0 then ((1 / 2 + ε : ℝ) : ℂ) else if i = i1 then ((1 / 2 - ε : ℝ) : ℂ) else 0
  have hσ_d : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs
      · exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      · exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      · exact le_rfl
    · simp only [σ, Matrix.trace_diagonal]
      rw [Finset.sum_eq_add i0 i1 hi01]
      · simp [hi01.symm]; norm_num
      · intro i _ ⟨hi0, hi1⟩; simp [hi0, hi1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hρ₁_d : IsDensityMatrix ρ₁ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]; intro i; split_ifs
      · exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 + ε by linarith)
      · exact_mod_cast (show (0 : ℝ) ≤ 1 / 2 - ε by linarith)
      · exact le_rfl
    · simp only [ρ₁, Matrix.trace_diagonal]
      rw [Finset.sum_eq_add i0 i1 hi01]
      · simp only [↓reduceIte, hi01.symm]; push_cast; ring
      · intro i _ ⟨hi0, hi1⟩; simp [hi0, hi1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hclose : hilbertSchmidtNorm (σ - σ) < (99 / 100 : ℝ) * ε := by
    rw [sub_self, hilbertSchmidtNorm_zero]; positivity
  have hfar : ε < hilbertSchmidtNorm (ρ₁ - σ) := by
    have hsq : hilbertSchmidtNorm (ρ₁ - σ) ^ 2 = 2 * ε ^ 2 := by
      rw [hilbertSchmidtNorm_sq_eq_sum]
      have hrow : ∀ i : Fin d, ∑ j : Fin d, ‖(ρ₁ - σ) i j‖ ^ 2 =
          if i = i0 ∨ i = i1 then ε ^ 2 else 0 := fun i => by
        rw [Finset.sum_eq_single i]
        · simp only [Matrix.sub_apply, ρ₁, σ, Matrix.diagonal_apply_eq]
          by_cases h0 : i = i0
          · subst h0
            simp only [↓reduceIte, true_or]
            have heq : ((1 / 2 + ε : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = (ε : ℂ) := by push_cast; ring
            rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          · by_cases h1 : i = i1
            · subst h1
              simp only [h0, ↓reduceIte, or_true]
              have heq : ((1 / 2 - ε : ℝ) : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((-ε : ℝ) : ℂ) := by
                push_cast; ring
              rw [heq, Complex.norm_real, Real.norm_eq_abs, sq_abs, neg_sq]
            · simp [h0, h1]
        · intro j _ hji; simp [ρ₁, σ, Ne.symm hji]
        · simp
      simp_rw [hrow]
      rw [Finset.sum_eq_add i0 i1 hi01]
      · simp; ring
      · intro i _ ⟨hi0, hi1⟩; simp [hi0, hi1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    nlinarith [hilbertSchmidtNorm_nonneg (ρ₁ - σ)]
  -- Helstrom + Fuchs–van de Graaf on ω₀ = σ^{⊗ n} ⊗ σ^{⊗ n} vs ω₁ = ρ₁^{⊗ n} ⊗ σ^{⊗ n}
  set ω₀ := tensorPowerState n σ ⊗ₖ tensorPowerState n σ
  set ω₁ := tensorPowerState n ρ₁ ⊗ₖ tensorPowerState n σ
  have hω₀ : IsDensityMatrix ω₀ :=
    ⟨(isDensityMatrix_tensorPowerState n hσ_d).posSemidef.kronecker
      (isDensityMatrix_tensorPowerState n hσ_d).posSemidef, by
      rw [Matrix.trace_kronecker, (isDensityMatrix_tensorPowerState n hσ_d).trace_eq_one, mul_one]⟩
  have hω₁ : IsDensityMatrix ω₁ :=
    ⟨(isDensityMatrix_tensorPowerState n hρ₁_d).posSemidef.kronecker
      (isDensityMatrix_tensorPowerState n hσ_d).posSemidef, by
      rw [Matrix.trace_kronecker, (isDensityMatrix_tensorPowerState n hρ₁_d).trace_eq_one,
        (isDensityMatrix_tensorPowerState n hσ_d).trace_eq_one, mul_one]⟩
  have hhel : closenessAcceptProb M σ σ - closenessAcceptProb M ρ₁ σ ≤ traceDistance ω₀ ω₁ := by
    have h1 := POVM.abs_sum_densityProb_sub_le_traceDistance M {true} hω₀ hω₁
    simp only [Finset.sum_singleton] at h1
    exact (le_abs_self _).trans h1
  have htd_ge : (1 : ℝ) / 3 ≤ traceDistance ω₀ ω₁ := by
    linarith [hcomp hσ_d hσ_d hclose, hsound hρ₁_d hσ_d hfar]
  have hfg := lemma_2_1_b_repaired hω₀ hω₁
  have htd_eq : traceDistance ω₀ ω₁ = (ω₀ - ω₁).traceNorm / 2 := by
    simp [traceDistance, div_eq_inv_mul]
  rw [htd_eq] at htd_ge
  have hfid_ω : rootFidelity ω₀ ω₁ = rootFidelity σ ρ₁ ^ n := by
    rw [rootFidelity_kronecker (isDensityMatrix_tensorPowerState n hσ_d).posSemidef
      (isDensityMatrix_tensorPowerState n hρ₁_d).posSemidef
      (isDensityMatrix_tensorPowerState n hσ_d).posSemidef
      (isDensityMatrix_tensorPowerState n hσ_d).posSemidef,
      rootFidelity_tensorPowerState n hσ_d hρ₁_d,
      rootFidelity_self (isDensityMatrix_tensorPowerState n hσ_d), mul_one]
  rw [hfid_ω] at hfg
  -- Compute F(σ, ρ₁) = (√(1 + 2 ε) + √(1 - 2 ε)) / 2, hence F(σ, ρ₁)² ≥ 1 - 2 ε²
  have hfid_lb : 1 - 2 * ε ^ 2 ≤ rootFidelity σ ρ₁ ^ 2 := by
    have hdiag_sqrt : ∀ (f : Fin d → ℝ), (∀ i, 0 ≤ f i) →
        CFC.sqrt (Matrix.diagonal fun i => (f i : ℂ)) =
          Matrix.diagonal fun i => (Real.sqrt (f i) : ℂ) := by
      intro f hf
      refine CFC.sqrt_eq_iff (Matrix.diagonal fun i => (f i : ℂ))
        (Matrix.diagonal fun i => (Real.sqrt (f i) : ℂ))
        (Matrix.nonneg_iff_posSemidef.mpr (by
          rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast hf i))
        (Matrix.nonneg_iff_posSemidef.mpr (by
          rw [Matrix.posSemidef_diagonal_iff]; intro i
          exact_mod_cast Real.sqrt_nonneg (f i))) |>.mpr ?_
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact_mod_cast Real.mul_self_sqrt (hf i)
    have hprod_sqrt : CFC.sqrt σ * CFC.sqrt ρ₁ =
        Matrix.diagonal fun i =>
          if i = i0 then (Real.sqrt ((1 / 2) * (1 / 2 + ε)) : ℂ)
          else if i = i1 then (Real.sqrt ((1 / 2) * (1 / 2 - ε)) : ℂ) else 0 := by
      have h1 : σ = Matrix.diagonal fun i =>
          ((if i = i0 then (1 / 2 : ℝ) else if i = i1 then 1 / 2 else 0 : ℝ) : ℂ) := by
        ext i j; simp only [σ, Matrix.diagonal_apply]; split_ifs <;> simp
      have h2 : ρ₁ = Matrix.diagonal fun i =>
          ((if i = i0 then (1 / 2 + ε : ℝ) else if i = i1 then 1 / 2 - ε else 0 : ℝ) : ℂ) := by
        ext i j; simp only [ρ₁, Matrix.diagonal_apply]; split_ifs <;> simp
      rw [h1, h2, hdiag_sqrt _ (fun i => by split_ifs <;> norm_num),
        hdiag_sqrt _ (fun i => by split_ifs <;> linarith), Matrix.diagonal_mul_diagonal]
      congr 1; funext i
      by_cases h0 : i = i0
      · subst h0
        simp only [↓reduceIte]
        rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      · by_cases h1' : i = i1
        · subst h1'
          simp only [h0, ↓reduceIte]
          rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        · simp [h0, h1']
    have hfid_val : rootFidelity σ ρ₁ =
        Real.sqrt ((1 / 2) * (1 / 2 + ε)) + Real.sqrt ((1 / 2) * (1 / 2 - ε)) := by
      unfold rootFidelity Matrix.traceNorm
      rw [hprod_sqrt]
      set D := Matrix.diagonal fun i : Fin d =>
        ((if i = i0 then Real.sqrt ((1 / 2) * (1 / 2 + ε))
          else if i = i1 then Real.sqrt ((1 / 2) * (1 / 2 - ε)) else 0 : ℝ) : ℂ)
      have hD_eq : (Matrix.diagonal fun i : Fin d =>
          if i = i0 then (Real.sqrt ((1 / 2) * (1 / 2 + ε)) : ℂ)
          else if i = i1 then (Real.sqrt ((1 / 2) * (1 / 2 - ε)) : ℂ) else 0) = D := by
        ext i j; simp only [D, Matrix.diagonal_apply]; split_ifs <;> simp
      rw [hD_eq]
      have hD_psd : D.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i
        exact_mod_cast (by split_ifs <;> positivity : (0 : ℝ) ≤ _)
      rw [hD_psd.isHermitian.eq, CFC.sqrt_mul_self D hD_psd.nonneg]
      simp only [D, Matrix.trace_diagonal, Complex.re_sum]
      rw [Finset.sum_eq_add i0 i1 hi01]
      · simp only [hi01.symm, ↓reduceIte, Complex.ofReal_re]
      · intro i _ ⟨hi0, hi1⟩; simp [hi0, hi1]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hfid_val]
    have ha : (0 : ℝ) ≤ (1 / 2) * (1 / 2 + ε) := by linarith
    have hb : (0 : ℝ) ≤ (1 / 2) * (1 / 2 - ε) := by linarith
    have hsq : (Real.sqrt ((1 / 2) * (1 / 2 + ε)) + Real.sqrt ((1 / 2) * (1 / 2 - ε))) ^ 2 =
        1 / 2 + 2 * Real.sqrt ((1 / 4) * (1 / 4 - ε ^ 2)) := by
      rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb, mul_assoc 2, ← Real.sqrt_mul ha]
      ring_nf
    have hrt : 1 / 2 - 2 * ε ^ 2 ≤ 2 * Real.sqrt ((1 / 4) * (1 / 4 - ε ^ 2)) := by
      have h1 : (1 / 2 - 2 * ε ^ 2) ^ 2 ≤ (2 * Real.sqrt ((1 / 4) * (1 / 4 - ε ^ 2))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith)]
        have h4 : 0 ≤ ε ^ 2 * (1 - 4 * ε ^ 2) := mul_nonneg (sq_nonneg ε) (by nlinarith)
        linarith
      nlinarith [Real.sqrt_nonneg ((1 / 4) * (1 / 4 - ε ^ 2))]
    linarith
  -- Bernoulli: (1 - 2 ε²)^n ≥ 1 - 2 n ε², combined with (rootFidelity σ ρ₁ ^ n)² ≤ 8 / 9
  have hpow_lb : 1 - 2 * (n : ℝ) * ε ^ 2 ≤ (rootFidelity σ ρ₁ ^ n) ^ 2 := by
    have h1 : (1 - 2 * ε ^ 2) ^ n ≤ (rootFidelity σ ρ₁ ^ 2) ^ n :=
      pow_le_pow_left₀ (by nlinarith) hfid_lb n
    have h2 : (rootFidelity σ ρ₁ ^ 2) ^ n = (rootFidelity σ ρ₁ ^ n) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hbern : 1 - 2 * (n : ℝ) * ε ^ 2 ≤ (1 - 2 * ε ^ 2) ^ n := by
      have hb := one_add_mul_sub_le_pow (a := 1 - 2 * ε ^ 2) (by nlinarith) n
      linarith
    linarith
  have hupper : (rootFidelity σ ρ₁ ^ n) ^ 2 ≤ 8 / 9 := by nlinarith
  have h2n : 1 / 9 ≤ 2 * (n : ℝ) * ε ^ 2 := by linarith
  rw [div_le_iff₀ (by positivity)]
  linarith

end ClosenessLower

end

end Papers.arxiv_2209_02240
