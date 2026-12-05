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

public import Papers.arxiv_2209_02240.BuresChiSq

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.UStatChebyshev

/-!
# Known-State Quantum Certification Upper Bounds (Lemma 2.4, Part 1)

This module proves the upper-bound half of **Lemma 2.4 (`BOW17`, `main.tex` L493)** unconditionally
under standard Lean axioms using the Bures `χ²` U-statistic combined with the tail-leakage test
and protocol combinators from `BuresChiSq.lean`.

## Main results

* `Papers.arxiv_2209_02240.certification_upper_infidelity_general`: `O(d / (η δ))` certification
  protocol for arbitrary known `σ` and target error `η ∈ (0, 1]`.
* `Papers.arxiv_2209_02240.lemma_2_4_certification_upper_infidelity`: `O(d / δ)` upper bound
  at error `1/3`.
* `Papers.arxiv_2209_02240.lemma_2_4_certification_upper_trace`: `O(d / ε²)` upper bound at
  error `1/3`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

/-! ### Step 2: Bures `χ²` U-statistic test on `O(d / (η δ))` copies -/

section BuresUStatTest

/-- Weighted SWAP operator `W_Bures` on `Fin d × Fin d` supported on `S × S`. -/
private noncomputable def buresSwap {d : ℕ} (q : Fin d → ℝ) (S : Finset (Fin d)) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ =>
    if i₁ ∈ S ∧ j₁ ∈ S ∧ i₁ = j₂ ∧ j₁ = i₂ then ((2 / (q i₁ + q j₁) : ℝ) : ℂ) else 0

/-- Two-copy Bures `χ²` kernel `H_Bures = W_Bures - (P_S ⊗ 1 + 1 ⊗ P_S) + (∑_{i ∈ S} q_i) (1 ⊗ 1)`
whose expectation on `ρ ⊗ ρ` equals `∑_{i,j ∈ S} 2 |ρ_{i,j} - σ_{i,j}|² / (q_i + q_j)`. -/
private noncomputable def buresKernel {d : ℕ} (q : Fin d → ℝ) (S : Finset (Fin d)) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let PS : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
  buresSwap q S - (PS ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) + (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PS) +
    ((∑ i ∈ S, q i : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)

private theorem isHermitian_buresKernel {d : ℕ} (q : Fin d → ℝ) (S : Finset (Fin d)) :
    (buresKernel q S).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [conjTranspose_apply, buresKernel, buresSwap, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, of_apply, kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply,
    smul_eq_mul, star_add, star_sub, Complex.star_def]
  have hW : (starRingEnd ℂ) (if i₂ ∈ S ∧ j₂ ∈ S ∧ i₂ = j₁ ∧ j₂ = i₁ then
        ((2 / (q i₂ + q j₂) : ℝ) : ℂ) else 0) =
      if i₁ ∈ S ∧ j₁ ∈ S ∧ i₁ = j₂ ∧ j₁ = i₂ then ((2 / (q i₁ + q j₁) : ℝ) : ℂ) else 0 := by
    by_cases h : i₁ ∈ S ∧ j₁ ∈ S ∧ i₁ = j₂ ∧ j₁ = i₂
    · rcases h with ⟨h1, h2, rfl, rfl⟩
      simp only [h1, h2, and_self, ↓reduceIte, add_comm (q j₁) (q i₁), Complex.conj_ofReal]
    · have h' : ¬ (i₂ ∈ S ∧ j₂ ∈ S ∧ i₂ = j₁ ∧ j₂ = i₁) :=
        fun ⟨a, b, c, d⟩ => h ⟨d ▸ b, c ▸ a, d.symm, c.symm⟩
      simp [h, h']
  have hP1 : (starRingEnd ℂ) ((if i₂ = i₁ then if i₂ ∈ S then (1 : ℂ) else 0 else 0) *
        if j₂ = j₁ then 1 else 0) =
      (if i₁ = i₂ then if i₁ ∈ S then (1 : ℂ) else 0 else 0) * if j₁ = j₂ then 1 else 0 := by
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
    · subst hi; subst hj; split_ifs <;> simp
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj; simp [hi, Ne.symm hi]
    · simp [hi, Ne.symm hi]
  have hP2 : (starRingEnd ℂ) ((if i₂ = i₁ then (1 : ℂ) else 0) *
        if j₂ = j₁ then if j₂ ∈ S then 1 else 0 else 0) =
      (if i₁ = i₂ then (1 : ℂ) else 0) * if j₁ = j₂ then if j₁ ∈ S then 1 else 0 else 0 := by
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
    · subst hi; subst hj; split_ifs <;> simp
    · subst hi; simp [hj, Ne.symm hj]
    · subst hj; simp [hi, Ne.symm hi]
    · simp [hi, Ne.symm hi]
  have hI : (starRingEnd ℂ) (if (i₂, j₂) = (i₁, j₁) then (1 : ℂ) else 0) =
      if (i₁, j₁) = (i₂, j₂) then (1 : ℂ) else 0 := by
    by_cases h : (i₁, j₁) = (i₂, j₂)
    · rw [h]; simp
    · simp [h, Ne.symm h]
  have hS_term : (starRingEnd ℂ) (((∑ i ∈ S, q i : ℝ) : ℂ) *
        if (i₂, j₂) = (i₁, j₁) then (1 : ℂ) else 0) =
      ((∑ i ∈ S, q i : ℝ) : ℂ) * if (i₁, j₁) = (i₂, j₂) then (1 : ℂ) else 0 := by
    rw [map_mul, Complex.conj_ofReal, hI]
  rw [hW, hP1, hP2, hS_term]

private theorem buresKernel_swap_symm {d : ℕ} (q : Fin d → ℝ) (S : Finset (Fin d))
    (x₁ x₂ y₁ y₂ : Fin d) :
    buresKernel q S (x₂, x₁) (y₂, y₁) = buresKernel q S (x₁, x₂) (y₁, y₂) := by
  simp only [buresKernel, buresSwap, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    of_apply, kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul,
    Prod.mk.injEq]
  have hW : (if x₂ ∈ S ∧ x₁ ∈ S ∧ x₂ = y₁ ∧ x₁ = y₂ then ((2 / (q x₂ + q x₁) : ℝ) : ℂ) else 0) =
      if x₁ ∈ S ∧ x₂ ∈ S ∧ x₁ = y₂ ∧ x₂ = y₁ then ((2 / (q x₁ + q x₂) : ℝ) : ℂ) else 0 := by
    by_cases h : x₁ ∈ S ∧ x₂ ∈ S ∧ x₁ = y₂ ∧ x₂ = y₁
    · rcases h with ⟨h1, h2, rfl, rfl⟩; simp [h1, h2, add_comm]
    · have h' : ¬ (x₂ ∈ S ∧ x₁ ∈ S ∧ x₂ = y₁ ∧ x₁ = y₂) :=
        fun ⟨a, b, c, d⟩ => h ⟨b, a, d, c⟩
      simp [h, h']
  have hI : (x₂ = y₂ ∧ x₁ = y₁) ↔ (x₁ = y₁ ∧ x₂ = y₂) := by tauto
  rw [hW]; simp only [hI]; ring

/-- Exact expectation of `buresKernel q S` on `ρ ⊗ₖ ρ` equals the Bures `χ²` divergence
`Q = ∑_{i,j ∈ S} 2 |ρ_{i,j} - σ_{i,j}|² / (q_i + q_j)`. -/
private theorem buresKernel_mean_eq {d : ℕ} {q : Fin d → ℝ} {S : Finset (Fin d)}
    (hqS : ∀ i ∈ S, 0 < q i) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let σ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (q i : ℂ)
    (buresKernel q S * (ρ ⊗ₖ ρ)).trace.re =
      ∑ i ∈ S, ∑ j ∈ S, 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j) := by
  intro σ
  have hρh : ρᴴ = ρ := hρ.posSemidef.isHermitian.eq
  have hW_tr : (buresSwap q S * (ρ ⊗ₖ ρ)).trace.re =
      ∑ i ∈ S, ∑ j ∈ S, 2 * ‖ρ i j‖ ^ 2 / (q i + q j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, buresSwap, of_apply,
      kroneckerMap_apply, Fintype.sum_prod_type]
    have hinner : ∀ i₁ j₁ : Fin d,
        (∑ i₂ : Fin d, ∑ j₂ : Fin d,
          (if i₁ ∈ S ∧ j₁ ∈ S ∧ i₁ = j₂ ∧ j₁ = i₂ then ((2 / (q i₁ + q j₁) : ℝ) : ℂ) else 0) *
            (ρ i₂ i₁ * ρ j₂ j₁)) =
        if i₁ ∈ S ∧ j₁ ∈ S then ((2 * ‖ρ i₁ j₁‖ ^ 2 / (q i₁ + q j₁) : ℝ) : ℂ) else 0 := by
      intro i₁ j₁
      by_cases hS : i₁ ∈ S ∧ j₁ ∈ S
      · simp only [hS, true_and, ↓reduceIte]
        rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single i₁]
          · simp only [↓reduceIte, and_self]
            have hconj : ρ j₁ i₁ = star (ρ i₁ j₁) := by
              have := congrFun (congrFun hρh j₁) i₁
              simpa [conjTranspose_apply] using this.symm
            rw [hconj, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
              ← Complex.ofReal_mul]
            congr 1; ring
          · intro j₂ _ hj; simp [Ne.symm hj]
          · simp
        · intro i₂ _ hi; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hi]
        · simp
      · simp only [hS, ↓reduceIte]
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          have : ¬ (i₁ ∈ S ∧ j₁ ∈ S ∧ i₁ = b ∧ j₁ = a) := fun h => hS ⟨h.1, h.2.1⟩
          simp [this]
    have hre_pt : ∀ i j : Fin d,
        (if i ∈ S ∧ j ∈ S then ((2 * ‖ρ i j‖ ^ 2 / (q i + q j) : ℝ) : ℂ) else 0).re =
          if i ∈ S then (if j ∈ S then 2 * ‖ρ i j‖ ^ 2 / (q i + q j) else 0) else 0 := fun i j => by
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp only [hi, hj, and_self, and_false, false_and, ↓reduceIte, Complex.ofReal_re,
          Complex.zero_re]
    simp_rw [hinner, Complex.re_sum, hre_pt]
    have hfilt : Finset.univ.filter (fun i : Fin d => i ∈ S) = S := by ext i; simp
    calc ∑ i : Fin d, ∑ j : Fin d,
            (if i ∈ S then if j ∈ S then 2 * ‖ρ i j‖ ^ 2 / (q i + q j) else 0 else 0)
        = ∑ i : Fin d, if i ∈ S then ∑ j ∈ S, 2 * ‖ρ i j‖ ^ 2 / (q i + q j) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte, ← Finset.sum_filter, hfilt]
          · simp [hi]
      _ = ∑ i ∈ S, ∑ j ∈ S, 2 * ‖ρ i j‖ ^ 2 / (q i + q j) := by
          rw [← Finset.sum_filter, hfilt]
  let PS : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
  have hPS_tr : (PS * ρ).trace.re = ∑ i ∈ S, (ρ i i).re := by
    simp only [Matrix.trace, Matrix.diag_apply, PS, Matrix.diagonal_mul, Complex.re_sum]
    have hpt : ∀ i : Fin d, ((if i ∈ S then (1 : ℂ) else 0) * ρ i i).re =
        if i ∈ S then (ρ i i).re else 0 := fun i => by split_ifs <;> simp
    simp_rw [hpt, ← Finset.sum_filter]
    congr 1; ext i; simp
  have hkr1 : ((PS ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (ρ ⊗ₖ ρ)).trace.re =
      ∑ i ∈ S, (ρ i i).re := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, hρ.trace_eq_one,
      mul_one, hPS_tr]
  have hkr2 : (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PS) * (ρ ⊗ₖ ρ)).trace.re =
      ∑ i ∈ S, (ρ i i).re := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, hρ.trace_eq_one,
      one_mul, hPS_tr]
  have hid_tr : (((∑ i ∈ S, q i : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) *
        (ρ ⊗ₖ ρ)).trace.re = ∑ i ∈ S, q i := by
    rw [Matrix.smul_mul, Matrix.one_mul, trace_smul, Matrix.trace_kronecker, hρ.trace_eq_one,
      mul_one, smul_eq_mul, mul_one, Complex.ofReal_re]
  have hsplit_tr : (buresKernel q S * (ρ ⊗ₖ ρ)).trace.re =
      (buresSwap q S * (ρ ⊗ₖ ρ)).trace.re - 2 * (∑ i ∈ S, (ρ i i).re) + ∑ i ∈ S, q i := by
    unfold buresKernel
    simp only [Matrix.add_mul, Matrix.sub_mul, trace_add, trace_sub, Complex.add_re,
      Complex.sub_re]
    change (buresSwap q S * (ρ ⊗ₖ ρ)).trace.re -
      (((PS ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ)) * (ρ ⊗ₖ ρ)).trace.re +
       (((1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PS) * (ρ ⊗ₖ ρ)).trace.re) +
      (((∑ i ∈ S, q i : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) *
        (ρ ⊗ₖ ρ)).trace.re = _
    rw [hkr1, hkr2, hid_tr]; ring
  rw [hsplit_tr, hW_tr]
  -- Expand ∑_{i,j ∈ S} 2 |ρ i j - σ i j|² / (q i + q j)
  have hdiag_im : ∀ i : Fin d, (ρ i i).im = 0 := fun i =>
    (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).2.symm
  have hdiag_diff : ∀ i ∈ S,
      2 * ‖ρ i i - σ i i‖ ^ 2 / (q i + q i) =
        2 * ‖ρ i i‖ ^ 2 / (q i + q i) - 2 * (ρ i i).re + q i := fun i hi => by
    have hqi : 0 < q i := hqS i hi
    have hρii : ρ i i = ((ρ i i).re : ℂ) := Complex.ext (by simp) (by simp [hdiag_im i])
    have h1 : ρ i i - σ i i = (((ρ i i).re - q i : ℝ) : ℂ) := by
      simp only [σ, Matrix.diagonal_apply_eq]; rw [hρii]; push_cast; rfl
    have hnr : ‖ρ i i‖ = |(ρ i i).re| := by
      conv_lhs => rw [hρii]
      rw [Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hnr, Complex.norm_real, Real.norm_eq_abs, sq_abs, sq_abs]
    field_simp [hqi.ne']; ring
  have hrow : ∀ i ∈ S,
      ∑ j ∈ S, 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j) =
        (∑ j ∈ S, 2 * ‖ρ i j‖ ^ 2 / (q i + q j)) - 2 * (ρ i i).re + q i := fun i hi => by
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase S (fun j => 2 * ‖ρ i j‖ ^ 2 /
      (q i + q j)) hi]
    have hoff : ∑ j ∈ S.erase i, 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j) =
        ∑ j ∈ S.erase i, 2 * ‖ρ i j‖ ^ 2 / (q i + q j) :=
      Finset.sum_congr rfl fun j hj => by
        simp [σ, Ne.symm (Finset.mem_erase.mp hj).1]
    rw [hoff, hdiag_diff i hi]; ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Second-moment upper bound for `buresKernel q S` on `ρ ⊗ₖ ρ`:
`Re Tr(H_Bures² (ρ ⊗ ρ)) ≤ 4 d² + 4 Q d / c + 8` when `q_i > c` on `S`. -/
private theorem buresKernel_sq_trace_le {d : ℕ} {q : Fin d → ℝ} {S : Finset (Fin d)}
    {c : ℝ} (hc : 0 < c) (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin d, q i = 1)
    (hqS : ∀ i ∈ S, c < q i) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let σ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (q i : ℂ)
    let Q : ℝ := ∑ i ∈ S, ∑ j ∈ S, 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j)
    (buresKernel q S * buresKernel q S * (ρ ⊗ₖ ρ)).trace.re ≤
      4 * (d : ℝ) ^ 2 + 4 * Q * (d : ℝ) / c + 8 := by
  intro σ Q
  let W := buresSwap q S
  let PS : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
  let R : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    -(PS ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℂ) + (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ PS) +
      ((∑ i ∈ S, q i : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
  have hH_eq : buresKernel q S = W + R := by unfold buresKernel; simp only [W, R]; abel
  have hWh : Wᴴ = W := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [conjTranspose_apply, W, buresSwap, of_apply]
    by_cases h : i₁ ∈ S ∧ j₁ ∈ S ∧ i₁ = j₂ ∧ j₁ = i₂
    · rcases h with ⟨h1, h2, rfl, rfl⟩
      simp only [h1, h2, and_self, ↓reduceIte, add_comm (q j₁) (q i₁), Complex.star_def,
        Complex.conj_ofReal]
    · have h' : ¬ (i₂ ∈ S ∧ j₂ ∈ S ∧ i₂ = j₁ ∧ j₂ = i₁) :=
        fun ⟨a, b, c, d⟩ => h ⟨d ▸ b, c ▸ a, d.symm, c.symm⟩
      simp [h, h']
  have hRh : Rᴴ = R := by
    have hPSh : PSᴴ = PS := by
      ext i j; simp only [PS, conjTranspose_apply, Matrix.diagonal_apply]
      by_cases h : j = i
      · subst h; split_ifs <;> simp
      · simp [h, Ne.symm h]
    simp only [R, conjTranspose_add, conjTranspose_neg, Matrix.conjTranspose_kronecker,
      conjTranspose_smul, hPSh, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have hpar_le : ((W + R) * (W + R) * (ρ ⊗ₖ ρ)).trace.re ≤
      2 * (W * W * (ρ ⊗ₖ ρ)).trace.re + 2 * (R * R * (ρ ⊗ₖ ρ)).trace.re := by
    have hpar : (W + R) * (W + R) + (W - R) * (W - R) = (2 : ℂ) • (W * W + R * R) := by
      have h2 : ∀ Z : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ, (2 : ℂ) • Z = Z + Z := fun Z => by
        ext p q; simp; ring
      rw [h2]; noncomm_ring
    have hWR_psd : ((W - R) * (W - R)).PosSemidef := by
      have hh : (W - R)ᴴ = W - R := by rw [conjTranspose_sub, hWh, hRh]
      simpa only [hh] using Matrix.posSemidef_conjTranspose_mul_self (W - R)
    have hnn : 0 ≤ (((2 : ℂ) • (W * W + R * R) - (W + R) * (W + R)) * (ρ ⊗ₖ ρ)).trace.re := by
      have heq : (2 : ℂ) • (W * W + R * R) - (W + R) * (W + R) = (W - R) * (W - R) := by
        rw [← hpar]; abel
      rw [heq]
      exact (Complex.nonneg_iff.mp (hWR_psd.trace_mul_nonneg
        (hρ.posSemidef.kronecker hρ.posSemidef))).1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, trace_sub, trace_smul, trace_add,
      smul_eq_mul] at hnn
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero, Complex.add_re] at hnn
    linarith
  -- Bound Tr(R² (ρ ⊗ ρ)) ≤ 4 since R is diagonal with entries in [-2, 1]
  have hR_le : (R * R * (ρ ⊗ₖ ρ)).trace.re ≤ 4 := by
    have hsS_nn : 0 ≤ ∑ i ∈ S, q i := Finset.sum_nonneg fun i _ => hq_nn i
    have hsS_le1 : ∑ i ∈ S, q i ≤ 1 := by
      rw [← hq_sum]; exact Finset.sum_le_univ_sum_of_nonneg hq_nn
    let rVal : Fin d × Fin d → ℝ := fun ⟨i, j⟩ =>
      (∑ k ∈ S, q k) - (if i ∈ S then 1 else 0) - (if j ∈ S then 1 else 0)
    have hR_diag : R = Matrix.diagonal fun p => (rVal p : ℂ) := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [R, PS, rVal, Matrix.add_apply, Matrix.neg_apply, kroneckerMap_apply,
        Matrix.diagonal_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Prod.mk.injEq]
      by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂
      · subst hi; subst hj; simp only [↓reduceIte, and_self, mul_one, one_mul]
        split_ifs <;> push_cast <;> ring
      · subst hi; simp [hj]
      · subst hj; simp [hi]
      · simp [hi]
    have hdiff_psd : ((4 : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) -
      R * R).PosSemidef := by
      rw [hR_diag, Matrix.diagonal_mul_diagonal]
      have heq : (4 : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) -
          Matrix.diagonal (fun p => (rVal p : ℂ) * (rVal p : ℂ)) =
          Matrix.diagonal fun p => ((4 - rVal p ^ 2 : ℝ) : ℂ) := by
        ext p₁ p₂
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        by_cases h : p₁ = p₂
        · subst h; simp only [↓reduceIte, mul_one]; push_cast; ring
        · simp [h]
      rw [heq, Matrix.posSemidef_diagonal_iff]
      intro ⟨i, j⟩
      have hbd : -2 ≤ rVal (i, j) ∧ rVal (i, j) ≤ 1 := by
        dsimp only [rVal]; constructor <;> (split_ifs <;> linarith)
      exact_mod_cast (by nlinarith : (0 : ℝ) ≤ 4 - rVal (i, j) ^ 2)
    have hnn : 0 ≤ (((4 : ℂ) • 1 - R * R) * (ρ ⊗ₖ ρ)).trace.re :=
      (Complex.nonneg_iff.mp (hdiff_psd.trace_mul_nonneg
        (hρ.posSemidef.kronecker hρ.posSemidef))).1
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
      Matrix.trace_kronecker, hρ.trace_eq_one, mul_one, smul_eq_mul, mul_one] at hnn
    simp only [Complex.sub_re, Complex.re_ofNat] at hnn
    linarith
  -- Compute W * W = diag(4 / (q i + q j)² on S × S) and bound Tr(W² (ρ ⊗ ρ)) ≤ 2 d² + 2 Q d / c
  have hW_le : (W * W * (ρ ⊗ₖ ρ)).trace.re ≤ 2 * (d : ℝ) ^ 2 + 2 * Q * (d : ℝ) / c := by
    have hW2 : W * W = Matrix.diagonal fun ⟨i, j⟩ =>
        if i ∈ S ∧ j ∈ S then ((4 / (q i + q j) ^ 2 : ℝ) : ℂ) else 0 := by
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.mul_apply, W, buresSwap, of_apply, Matrix.diagonal_apply,
        Fintype.sum_prod_type]
      by_cases hS : i₁ ∈ S ∧ j₁ ∈ S
      · rw [Finset.sum_eq_single j₁]
        · rw [Finset.sum_eq_single i₁]
          · by_cases heq : (i₁, j₁) = (i₂, j₂)
            · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              simp only [hS, and_self, ↓reduceIte, add_comm (q j₁) (q i₁)]
              rw [← Complex.ofReal_mul]; congr 1; rw [div_mul_div_comm, ← sq]; ring
            · have hne : ¬ (i₁ = i₂ ∧ j₁ = j₂) := fun h => heq (Prod.ext h.1 h.2)
              have hne2 : ¬ (j₁ ∈ S ∧ i₁ ∈ S ∧ j₁ = j₂ ∧ i₁ = i₂) := fun h =>
                hne ⟨h.2.2.2, h.2.2.1⟩
              simp [heq, hne2]
          · intro b _ hb; simp [Ne.symm hb]
          · simp
        · intro a _ ha; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm ha]
        · simp
      · have hzero : (if (i₁, j₁) = (i₂, j₂) then if i₁ ∈ S ∧ j₁ ∈ S then
            ((4 / (q i₁ + q j₁) ^ 2 : ℝ) : ℂ) else 0 else 0) = 0 := by
          split_ifs <;> simp_all
        rw [hzero]
        exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
          have : ¬ (i₁ ∈ S ∧ j₁ ∈ S ∧ i₁ = b ∧ j₁ = a) := fun h => hS ⟨h.1, h.2.1⟩
          simp [this]
    have hdiag_nn : ∀ i : Fin d, 0 ≤ (ρ i i).re := fun i =>
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).1
    have hdiag_im : ∀ i : Fin d, (ρ i i).im = 0 := fun i =>
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).2.symm
    have htr_W2 : (W * W * (ρ ⊗ₖ ρ)).trace.re =
        ∑ i ∈ S, ∑ j ∈ S, (4 / (q i + q j) ^ 2) * (ρ i i).re * (ρ j j).re := by
      rw [hW2]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul, kroneckerMap_apply,
        Fintype.sum_prod_type, Complex.re_sum]
      have hterm : ∀ i j : Fin d,
          ((if i ∈ S ∧ j ∈ S then ((4 / (q i + q j) ^ 2 : ℝ) : ℂ) else 0) *
            (ρ i i * ρ j j)).re =
          if i ∈ S ∧ j ∈ S then (4 / (q i + q j) ^ 2) * (ρ i i).re * (ρ j j).re else 0 := by
        intro i j
        by_cases h : i ∈ S ∧ j ∈ S
        · simp only [h, and_self, ↓reduceIte, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            hdiag_im i, hdiag_im j, mul_zero, zero_mul, sub_zero]; ring
        · simp [h]
      simp_rw [hterm]
      have hfilt : Finset.univ.filter (fun i : Fin d => i ∈ S) = S := by ext i; simp
      calc ∑ i : Fin d, ∑ j : Fin d,
            (if i ∈ S ∧ j ∈ S then (4 / (q i + q j) ^ 2) * (ρ i i).re * (ρ j j).re else 0)
          = ∑ i : Fin d, if i ∈ S then
              ∑ j ∈ S, (4 / (q i + q j) ^ 2) * (ρ i i).re * (ρ j j).re else 0 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hi : i ∈ S
            · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, hfilt]
            · simp [hi]
        _ = ∑ i ∈ S, ∑ j ∈ S, (4 / (q i + q j) ^ 2) * (ρ i i).re * (ρ j j).re := by
            rw [← Finset.sum_filter, hfilt]
    -- Use 4 / (q i + q j)² ≤ 1 / (q i * q j) to factor into (∑_{i ∈ S} p_i / q_i)²
    have hfac : (W * W * (ρ ⊗ₖ ρ)).trace.re ≤ (∑ i ∈ S, (ρ i i).re / q i) ^ 2 := by
      rw [htr_W2, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj => ?_
      have hqi : 0 < q i := lt_trans hc (hqS i hi)
      have hqj : 0 < q j := lt_trans hc (hqS j hj)
      have h4le : 4 / (q i + q j) ^ 2 ≤ 1 / (q i * q j) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (q i - q j)]
      calc (4 / (q i + q j) ^ 2) * (ρ i i).re * (ρ j j).re
          = (4 / (q i + q j) ^ 2) * ((ρ i i).re * (ρ j j).re) := by ring
        _ ≤ (1 / (q i * q j)) * ((ρ i i).re * (ρ j j).re) :=
            mul_le_mul_of_nonneg_right h4le (mul_nonneg (hdiag_nn i) (hdiag_nn j))
        _ = ((ρ i i).re / q i) * ((ρ j j).re / q j) := by field_simp [hqi.ne', hqj.ne']
    -- Bound ∑_{i ∈ S} p_i / q_i ≤ d + √(Q * d / c)
    have hdiag_Q : ∑ i ∈ S, ((ρ i i).re - q i) ^ 2 / q i ≤ Q := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hqi : 0 < q i := lt_trans hc (hqS i hi)
      have hterm_eq : ((ρ i i).re - q i) ^ 2 / q i = 2 * ‖ρ i i - σ i i‖ ^ 2 / (q i + q i) := by
        have hρii : ρ i i = ((ρ i i).re : ℂ) := Complex.ext (by simp) (by simp [hdiag_im i])
        have h1 : ρ i i - σ i i = (((ρ i i).re - q i : ℝ) : ℂ) := by
          simp only [σ, Matrix.diagonal_apply_eq]; rw [hρii]; push_cast; rfl
        rw [h1, Complex.norm_real, Real.norm_eq_abs, sq_abs]; field_simp [hqi.ne']; ring
      rw [hterm_eq]
      exact Finset.single_le_sum (f := fun j => 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j))
        (fun j hj => div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (add_pos hqi (lt_trans hc (hqS j hj))).le) hi
    have hsum_inv : ∑ i ∈ S, 1 / q i ≤ (d : ℝ) / c := by
      calc ∑ i ∈ S, 1 / q i
          ≤ ∑ _i ∈ S, 1 / c := Finset.sum_le_sum fun i hi =>
            one_div_le_one_div_of_le hc (hqS i hi).le
        _ = (S.card : ℝ) / c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (d : ℝ) / c := by
            gcongr
            exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin d))
    have hsum_p_le : ∑ i ∈ S, (ρ i i).re / q i ≤ (d : ℝ) + Real.sqrt (Q * (d : ℝ) / c) := by
      have hsplit : ∑ i ∈ S, (ρ i i).re / q i =
          (S.card : ℝ) + ∑ i ∈ S, ((ρ i i).re - q i) / q i := by
        have hpt : ∀ i ∈ S, (ρ i i).re / q i = 1 + ((ρ i i).re - q i) / q i := fun i hi => by
          have hqi : 0 < q i := lt_trans hc (hqS i hi)
          field_simp [hqi.ne']; ring
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
          mul_one]
      have hScard : (S.card : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (S.card_le_univ.trans_eq (Fintype.card_fin d))
      have hdiff_le : ∑ i ∈ S, ((ρ i i).re - q i) / q i ≤ Real.sqrt (Q * (d : ℝ) / c) := by
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
          (fun i => |(ρ i i).re - q i| / Real.sqrt (q i))
          (fun i => 1 / Real.sqrt (q i))
        have hL_le : ∑ i ∈ S, ((ρ i i).re - q i) / q i ≤
            ∑ i ∈ S, (|(ρ i i).re - q i| / Real.sqrt (q i)) * (1 / Real.sqrt (q i)) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hqi : 0 < q i := lt_trans hc (hqS i hi)
          have h1 : (|(ρ i i).re - q i| / Real.sqrt (q i)) * (1 / Real.sqrt (q i)) =
              |(ρ i i).re - q i| / q i := by
            rw [div_mul_div_comm, mul_one, Real.mul_self_sqrt hqi.le]
          rw [h1]
          exact div_le_div_of_nonneg_right (le_abs_self _) hqi.le
        have hsq1 : ∑ i ∈ S, (|(ρ i i).re - q i| / Real.sqrt (q i)) ^ 2 =
            ∑ i ∈ S, ((ρ i i).re - q i) ^ 2 / q i :=
          Finset.sum_congr rfl fun i hi => by
            rw [div_pow, sq_abs, Real.sq_sqrt (lt_trans hc (hqS i hi)).le]
        have hsq2 : ∑ i ∈ S, (1 / Real.sqrt (q i)) ^ 2 = ∑ i ∈ S, 1 / q i :=
          Finset.sum_congr rfl fun i hi => by
            rw [div_pow, one_pow, Real.sq_sqrt (lt_trans hc (hqS i hi)).le]
        rw [hsq1, hsq2] at hcs
        have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
          div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
            (add_pos (lt_trans hc (hqS i hi)) (lt_trans hc (hqS j hj))).le
        have hprod_le : (∑ i ∈ S, ((ρ i i).re - q i) ^ 2 / q i) * (∑ i ∈ S, 1 / q i) ≤
            Q * (d : ℝ) / c := by
          rw [mul_div_assoc]
          exact mul_le_mul hdiag_Q hsum_inv
            (Finset.sum_nonneg fun i hi => div_nonneg (by norm_num) (lt_trans hc (hqS i hi)).le)
            hQ_nn
        have hsq_bound : (∑ i ∈ S, (|(ρ i i).re - q i| / Real.sqrt (q i)) *
            (1 / Real.sqrt (q i))) ^ 2 ≤ Real.sqrt (Q * (d : ℝ) / c) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]
          exact hcs.trans hprod_le
        have hrt_le : ∑ i ∈ S, (|(ρ i i).re - q i| / Real.sqrt (q i)) * (1 / Real.sqrt (q i)) ≤
            Real.sqrt (Q * (d : ℝ) / c) := by
          have hnn : 0 ≤ ∑ i ∈ S, (|(ρ i i).re - q i| / Real.sqrt (q i)) * (1 / Real.sqrt (q i)) :=
            Finset.sum_nonneg fun i _ => by positivity
          nlinarith [Real.sqrt_nonneg (Q * (d : ℝ) / c)]
        exact hL_le.trans hrt_le
      linarith
    have hsum_nn : 0 ≤ ∑ i ∈ S, (ρ i i).re / q i :=
      Finset.sum_nonneg fun i hi => div_nonneg (hdiag_nn i) (lt_trans hc (hqS i hi)).le
    have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (add_pos (lt_trans hc (hqS i hi)) (lt_trans hc (hqS j hj))).le
    have hsq_le : (∑ i ∈ S, (ρ i i).re / q i) ^ 2 ≤
        ((d : ℝ) + Real.sqrt (Q * (d : ℝ) / c)) ^ 2 :=
      pow_le_pow_left₀ hsum_nn hsum_p_le 2
    have h2ab : ((d : ℝ) + Real.sqrt (Q * (d : ℝ) / c)) ^ 2 ≤
        2 * (d : ℝ) ^ 2 + 2 * Q * (d : ℝ) / c := by
      have hsq_rt : Real.sqrt (Q * (d : ℝ) / c) ^ 2 = Q * (d : ℝ) / c :=
        Real.sq_sqrt (by positivity)
      have hmul : 2 * (Q * (d : ℝ) / c) = 2 * Q * (d : ℝ) / c := by ring
      nlinarith [sq_nonneg ((d : ℝ) - Real.sqrt (Q * (d : ℝ) / c)), hsq_rt, hmul]
    exact hfac.trans (hsq_le.trans h2ab)
  rw [hH_eq]
  have h4 : 2 * (2 * (d : ℝ) ^ 2 + 2 * Q * (d : ℝ) / c) = 4 * (d : ℝ) ^ 2 + 4 * Q * (d : ℝ) / c :=
    by ring
  linarith

/-- Linear variance term bound for `buresKernel q S` via `uStat_marginal_shift_var_le` and
Lyapunov factorization `Δ = (σ_S G + G σ_S) / 2`:
`Re Tr(g_H(ρ)² ρ) - Q² ≤ Q + Q · √(Q / c)`. -/
private theorem buresKernel_marginal_var_le {d : ℕ} {q : Fin d → ℝ} {S : Finset (Fin d)}
    {c : ℝ} (hc : 0 < c) (hqS : ∀ i ∈ S, c < q i)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    let σ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (q i : ℂ)
    let Q : ℝ := ∑ i ∈ S, ∑ j ∈ S, 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j)
    (uStatMarginal (buresKernel q S) ρ * uStatMarginal (buresKernel q S) ρ * ρ).trace.re -
      (buresKernel q S * (ρ ⊗ₖ ρ)).trace.re ^ 2 ≤ Q + Q * Real.sqrt (Q / c) := by
  intro σ Q
  let PS : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
  let G : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
    if i ∈ S ∧ j ∈ S then ((2 / (q i + q j) : ℝ) : ℂ) * (ρ i j - σ i j) else 0
  let shift : ℝ := (∑ i ∈ S, q i) - (∑ i ∈ S, (ρ i i).re)
  have hmarg_eq : uStatMarginal (buresKernel q S) ρ - (shift : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      G := by
    have hdiag_im : ∀ i : Fin d, (ρ i i).im = 0 := fun i =>
      (Complex.nonneg_iff.mp (hρ.posSemidef.diag_nonneg (i := i))).2.symm
    have hPS_sum : ∑ u : Fin d, (if u ∈ S then (1 : ℂ) else 0) * ρ u u =
        ((∑ i ∈ S, (ρ i i).re : ℝ) : ℂ) := by
      have h1 : ∀ u : Fin d, (if u ∈ S then (1 : ℂ) else 0) * ρ u u =
          if u ∈ S then ((ρ u u).re : ℂ) else 0 := fun u => by
        by_cases hu : u ∈ S
        · simp only [hu, ↓reduceIte, one_mul]
          exact Complex.ext (by simp) (by simp [hdiag_im u])
        · simp [hu]
      simp_rw [h1, ← Finset.sum_filter, Complex.ofReal_sum]
      congr 1; ext i; simp
    ext x y
    simp only [Matrix.sub_apply, uStatMarginal_apply, buresKernel, buresSwap, of_apply,
      Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, Matrix.diagonal_apply,
      Matrix.one_apply, smul_eq_mul, Prod.mk.injEq, G, σ, shift]
    have hsplit : ∀ u v : Fin d,
        (((if x ∈ S ∧ u ∈ S ∧ x = v ∧ u = y then ((2 / (q x + q u) : ℝ) : ℂ) else 0) -
          ((if x = y then if x ∈ S then (1 : ℂ) else 0 else 0) * (if u = v then 1 else 0) +
           (if x = y then 1 else 0) * (if u = v then if u ∈ S then 1 else 0 else 0)) +
          ((∑ i ∈ S, q i : ℝ) : ℂ) * if x = y ∧ u = v then 1 else 0) * ρ v u) =
        (if x ∈ S ∧ u ∈ S ∧ x = v ∧ u = y then ((2 / (q x + q u) : ℝ) : ℂ) * ρ v u else 0) -
        ((if x = y then if x ∈ S then (1 : ℂ) else 0 else 0) * (if u = v then ρ v u else 0)) -
        ((if x = y then 1 else 0) * (if u = v then (if u ∈ S then 1 else 0) * ρ v u else 0)) +
        ((∑ i ∈ S, q i : ℝ) : ℂ) * (if x = y then if u = v then ρ v u else 0 else 0) :=
      fun u v => by
        by_cases hxy : x = y <;> by_cases huv : u = v <;>
          simp only [hxy, huv, and_self, and_false, false_and, ↓reduceIte] <;> split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hW_u : (∑ u : Fin d, ∑ v : Fin d,
          if x ∈ S ∧ u ∈ S ∧ x = v ∧ u = y then ((2 / (q x + q u) : ℝ) : ℂ) * ρ v u else 0) =
        if x ∈ S ∧ y ∈ S then ((2 / (q x + q y) : ℝ) : ℂ) * ρ x y else 0 := by
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases h : x ∈ S ∧ y ∈ S <;> simp [h]
        · intro v _ hv; simp [Ne.symm hv]
        · simp
      · intro u _ hu; exact Finset.sum_eq_zero fun _ _ => by simp [hu]
      · simp
    have hP1_u : (∑ u : Fin d, ∑ v : Fin d,
          (if x = y then if x ∈ S then (1 : ℂ) else 0 else 0) * (if u = v then ρ v u else 0)) =
        if x = y then if x ∈ S then (1 : ℂ) else 0 else 0 := by
      simp_rw [← Finset.mul_sum]
      have htr : ∑ u : Fin d, ∑ v : Fin d, (if u = v then ρ v u else 0) = 1 := by
        have h2 : ∀ u : Fin d, ∑ v : Fin d, (if u = v then ρ v u else 0) = ρ u u := fun u => by
          rw [Finset.sum_eq_single u]; · simp
          · intro v _ hv; simp [Ne.symm hv]
          · simp
        simp_rw [h2]; exact hρ.trace_eq_one
      rw [htr, mul_one]
    have hP2_u : (∑ u : Fin d, ∑ v : Fin d,
          (if x = y then (1 : ℂ) else 0) * (if u =
            v then (if u ∈ S then 1 else 0) * ρ v u else 0)) =
        (if x = y then (1 : ℂ) else 0) * ((∑ i ∈ S, (ρ i i).re : ℝ) : ℂ) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      have h2 : ∀ u : Fin d, ∑ v : Fin d, (if u = v then (if u ∈ S then (1 : ℂ) else 0) * ρ v u
            else 0) = (if u ∈ S then (1 : ℂ) else 0) * ρ u u := fun u => by
        rw [Finset.sum_eq_single u]; · simp
        · intro v _ hv; simp [Ne.symm hv]
        · simp
      simp_rw [h2]; exact hPS_sum
    have hI_u : (∑ u : Fin d, ∑ v : Fin d,
          ((∑ i ∈ S, q i : ℝ) : ℂ) * (if x = y then if u = v then ρ v u else 0 else 0)) =
        ((∑ i ∈ S, q i : ℝ) : ℂ) * (if x = y then (1 : ℂ) else 0) := by
      simp_rw [← Finset.mul_sum]
      congr 1
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
        have h2 : ∀ u : Fin d, ∑ v : Fin d, (if u = v then ρ v u else 0) = ρ u u := fun u => by
          rw [Finset.sum_eq_single u]; · simp
          · intro v _ hv; simp [Ne.symm hv]
          · simp
        simp_rw [h2]; exact hρ.trace_eq_one
      · simp [hxy]
    rw [hW_u, hP1_u, hP2_u, hI_u]
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ S
      · have hqx : 0 < q x := lt_trans hc (hqS x hx)
        simp only [hx, and_self, ↓reduceIte, mul_one, one_mul]
        have hdiv : ((2 / (q x + q x) : ℝ) : ℂ) * (q x : ℂ) = 1 := by
          rw [← Complex.ofReal_mul]; exact_mod_cast (by field_simp [hqx.ne']; ring :
            (2 / (q x + q x)) * q x = 1)
        rw [mul_sub, hdiv]; push_cast; ring
      · simp only [hx, and_self, ↓reduceIte, mul_one, one_mul]; push_cast; ring
    · by_cases hS : x ∈ S ∧ y ∈ S <;> simp [hxy, hS]
  have hshift := uStat_marginal_shift_var_le (isHermitian_buresKernel q S) hρ shift
  rw [hmarg_eq] at hshift
  refine hshift.trans ?_
  -- Split Re Tr(G² ρ) = Re Tr(G² σ_S) + Re Tr(G² Δ_S) = Q + Re Tr((G √σ_S)ᴴ (G (G √σ_S)))
  have hGh : Gᴴ = G := by
    have hρh := hρ.posSemidef.isHermitian.eq
    ext i j
    simp only [conjTranspose_apply, G, σ, of_apply, Matrix.diagonal_apply]
    by_cases h : i ∈ S ∧ j ∈ S
    · rcases h with ⟨hi, hj⟩
      simp only [hi, hj, and_self, ↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal,
        star_sub, add_comm (q j) (q i)]
      have h1 : (starRingEnd ℂ) (ρ j i) = ρ i j := by
        simpa [conjTranspose_apply, Complex.star_def] using congrFun (congrFun hρh i) j
      have h2 : (starRingEnd ℂ) (if j = i then (q j : ℂ) else 0) =
          if i = j then (q i : ℂ) else 0 := by
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      rw [h1, h2]
    · have h' : ¬ (j ∈ S ∧ i ∈ S) := fun hc => h ⟨hc.2, hc.1⟩
      simp [h, h']
  let sσ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i =>
    if i ∈ S then (Real.sqrt (q i) : ℂ) else 0
  have hsσ_h : sσᴴ = sσ := by
    ext i j; simp only [sσ, conjTranspose_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; split_ifs <;> simp
    · simp [h, Ne.symm h]
  let σS : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i ∈ S then (q i : ℂ) else 0
  have hsσ_sq : sσ * sσ = σS := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte]; exact_mod_cast Real.mul_self_sqrt (lt_trans hc (hqS i hi)).le
    · simp [hi]
  let ΔS : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j =>
    if i ∈ S ∧ j ∈ S then ρ i j - σ i j else 0
  have hLyap : ΔS = ((1 / 2 : ℂ)) • (σS * G + G * σS) := by
    ext i j
    simp only [ΔS, σS, G, of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul,
      Matrix.mul_diagonal, smul_eq_mul]
    by_cases h : i ∈ S ∧ j ∈ S
    · rcases h with ⟨hi, hj⟩
      have hqij : 0 < q i + q j := add_pos (lt_trans hc (hqS i hi)) (lt_trans hc (hqS j hj))
      simp only [hi, hj, and_self, ↓reduceIte]
      have hc1 : (1 / 2 : ℂ) * (((q i : ℂ) * (((2 / (q i + q j) : ℝ) : ℂ) * (ρ i j - σ i j))) +
          (((2 / (q i + q j) : ℝ) : ℂ) * (ρ i j - σ i j)) * (q j : ℂ)) =
          ((((1 / 2) * ((q i + q j) * (2 / (q i + q j))) : ℝ) : ℂ)) * (ρ i j - σ i j) := by
        push_cast; ring
      rw [hc1]
      have h1 : (1 / 2 : ℝ) * ((q i + q j) * (2 / (q i + q j))) = 1 := by
        field_simp [hqij.ne']
      rw [h1, Complex.ofReal_one, one_mul]
    · by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
      · exact (h ⟨hi, hj⟩).elim
      · simp [hi, hj]
      · simp [hi, hj]
      · simp [hi, hj]
  have hGG_supp : (G * G * ρ).trace = (G * G * σS).trace + (G * G * ΔS).trace := by
    rw [← trace_add, ← Matrix.mul_add]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i ∈ S ∧ j ∈ S
    · rcases h with ⟨hi, hj⟩
      congr 1
      simp only [σS, ΔS, σ, of_apply, Matrix.diagonal_apply, hi, hj, and_self, ↓reduceIte]
      ring
    · have hGG0 : ∑ k : Fin d, G i k * G k j = 0 := by
        simp only [G, of_apply]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hi : i ∈ S
        · have hj : j ∉ S := fun hc => h ⟨hi, hc⟩
          simp [hj]
        · simp [hi]
      rw [hGG0, zero_mul, zero_mul]
  have hGsσ_hs : hilbertSchmidtNorm (G * sσ) ^ 2 = Q := by
    rw [hilbertSchmidtNorm_sq_eq_sum]
    have hrow : ∀ i : Fin d, ∑ j : Fin d, ‖(G * sσ) i j‖ ^ 2 =
        if i ∈ S then ∑ j ∈ S, (4 * q j / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2 else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hpt : ∀ j : Fin d, ‖(G * sσ) i j‖ ^ 2 =
            if j ∈ S then (4 * q j / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2 else 0 := fun j => by
          simp only [Matrix.mul_diagonal, G, sσ, of_apply]
          by_cases hj : j ∈ S
          · simp only [hi, hj, and_self, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real,
              Real.norm_eq_abs, sq_abs, Real.sq_sqrt (lt_trans hc (hqS j hj)).le]
            rw [div_pow]; ring
          · simp [hj]
        simp_rw [hpt, ← Finset.sum_filter]
        congr 1; ext j; simp
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ => by simp [Matrix.mul_diagonal, G, sσ, hi]
    simp_rw [hrow, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin d => i ∈ S) = S := by ext i; simp
    rw [hfilt]
    have hsym_norm : ∀ i ∈ S, ∀ j ∈ S, ‖ρ j i - σ j i‖ = ‖ρ i j - σ i j‖ := fun i _ j _ => by
      have h1 : (ρ - σ)ᴴ = ρ - σ := by
        rw [conjTranspose_sub, hρ.posSemidef.isHermitian.eq]
        congr 1; ext a b; simp only [σ, conjTranspose_apply, Matrix.diagonal_apply]
        by_cases h : b = a
        · subst h; simp
        · simp [h, Ne.symm h]
      have heq := congrFun (congrFun h1 i) j
      simp only [conjTranspose_apply, Matrix.sub_apply] at heq
      rw [← heq, norm_star]
    have hswap : ∑ i ∈ S, ∑ j ∈ S, (4 * q j / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2 =
        ∑ i ∈ S, ∑ j ∈ S, (4 * q i / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
      rw [hsym_norm i hi j hj, add_comm (q j) (q i)]
    have havg : (∑ i ∈ S, ∑ j ∈ S, (4 * q j / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2) =
        ((∑ i ∈ S, ∑ j ∈ S, (4 * q j / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2) +
         (∑ i ∈ S, ∑ j ∈ S, (4 * q i / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2)) / 2 := by
      linarith
    rw [havg, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hqij : 0 < q i + q j := add_pos (lt_trans hc (hqS i hi)) (lt_trans hc (hqS j hj))
    field_simp [hqij.ne']; ring
  have hGGσ_eq : (G * G * σS).trace.re = Q := by
    rw [← hGsσ_hs, hilbertSchmidtNorm_sq, conjTranspose_mul, hsσ_h, hGh]
    congr 1
    calc (G * G * σS).trace
        = (G * G * (sσ * sσ)).trace := by rw [hsσ_sq]
      _ = ((G * G * sσ) * sσ).trace := by simp only [Matrix.mul_assoc]
      _ = (sσ * (G * G * sσ)).trace := Matrix.trace_mul_comm _ _
      _ = (sσ * G * (G * sσ)).trace := by simp only [Matrix.mul_assoc]
  have hG_hs_le : hilbertSchmidtNorm G ^ 2 ≤ Q / c := by
    rw [hilbertSchmidtNorm_sq_eq_sum]
    have hrow : ∀ i : Fin d, ∑ j : Fin d, ‖G i j‖ ^ 2 =
        if i ∈ S then ∑ j ∈ S, 4 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j) ^ 2 else 0 := fun i => by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte]
        have hpt : ∀ j : Fin d, ‖G i j‖ ^ 2 =
            if j ∈ S then 4 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j) ^ 2 else 0 := fun j => by
          by_cases hj : j ∈ S
          · simp only [G, of_apply, hi, hj, and_self, ↓reduceIte, norm_mul, mul_pow,
              Complex.norm_real, Real.norm_eq_abs, sq_abs]
            rw [div_pow]; ring
          · simp [G, hi, hj]
        simp_rw [hpt, ← Finset.sum_filter]; congr 1; ext j; simp
      · simp only [hi, ↓reduceIte]
        exact Finset.sum_eq_zero fun j _ => by simp [G, hi]
    simp_rw [hrow, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin d => i ∈ S) = S := by ext i; simp
    rw [hfilt, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun j hj => ?_
    have h2c : 2 * c ≤ q i + q j := by linarith [hqS i hi, hqS j hj]
    have hqij : 0 < q i + q j := by linarith
    have h1 : 4 / (q i + q j) ^ 2 ≤ (2 / (q i + q j)) / c := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc 4 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j) ^ 2
        = (4 / (q i + q j) ^ 2) * ‖ρ i j - σ i j‖ ^ 2 := by ring
      _ ≤ ((2 / (q i + q j)) / c) * ‖ρ i j - σ i j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j) / c := by ring
  have hGGΔ_le : (G * G * ΔS).trace.re ≤ Q * Real.sqrt (Q / c) := by
    have htr_eq : (G * G * ΔS).trace = ((G * sσ)ᴴ * (G * (G * sσ))).trace := by
      rw [hLyap, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, conjTranspose_mul,
        hsσ_h, hGh]
      have hc1 : (G * G * (σS * G)).trace = (sσ * G * (G * (G * sσ))).trace := by
        rw [← hsσ_sq]
        calc (G * G * (sσ * sσ * G)).trace
            = ((G * G * sσ) * (sσ * G)).trace := by simp only [Matrix.mul_assoc]
          _ = ((sσ * G) * (G * G * sσ)).trace := Matrix.trace_mul_comm _ _
          _ = (sσ * G * (G * (G * sσ))).trace := by simp only [Matrix.mul_assoc]
      have hc2 : (G * G * (G * σS)).trace = (sσ * G * (G * (G * sσ))).trace := by
        rw [← hsσ_sq]
        calc (G * G * (G * (sσ * sσ))).trace
            = ((G * G * G * sσ) * sσ).trace := by simp only [Matrix.mul_assoc]
          _ = (sσ * (G * G * G * sσ)).trace := Matrix.trace_mul_comm _ _
          _ = (sσ * G * (G * (G * sσ))).trace := by simp only [Matrix.mul_assoc]
      rw [hc1, hc2, smul_eq_mul]; ring
    rw [htr_eq]
    have hcs_mat : ∀ (X Y : Matrix (Fin d) (Fin d) ℂ),
        (Xᴴ * Y).trace.re ≤ hilbertSchmidtNorm X * hilbertSchmidtNorm Y := fun X Y => by
      have hre : (Xᴴ * Y).trace.re ≤ ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ := by
        rw [Fintype.sum_prod_type]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, conjTranspose_apply,
          Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        calc (star (X i j) * Y i j).re ≤ ‖star (X i j) * Y i j‖ := Complex.re_le_norm _
          _ = ‖X i j‖ * ‖Y i j‖ := by rw [norm_mul, norm_star]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d × Fin d))
        (fun p => ‖X p.1 p.2‖) (fun p => ‖Y p.1 p.2‖)
      have hX : ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ ^ 2 = hilbertSchmidtNorm X ^ 2 := by
        rw [Fintype.sum_prod_type]; exact (hilbertSchmidtNorm_sq_eq_sum X).symm
      have hY : ∑ p : Fin d × Fin d, ‖Y p.1 p.2‖ ^ 2 = hilbertSchmidtNorm Y ^ 2 := by
        rw [Fintype.sum_prod_type]; exact (hilbertSchmidtNorm_sq_eq_sum Y).symm
      rw [hX, hY] at hcs
      have hnn : 0 ≤ ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have hle : ∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖ ≤
          hilbertSchmidtNorm X * hilbertSchmidtNorm Y := by
        have hsq : (∑ p : Fin d × Fin d, ‖X p.1 p.2‖ * ‖Y p.1 p.2‖) ^ 2 ≤
            (hilbertSchmidtNorm X * hilbertSchmidtNorm Y) ^ 2 := by
          rw [mul_pow]; exact hcs
        have hrt := Real.sqrt_le_sqrt hsq
        rwa [Real.sqrt_sq hnn, Real.sqrt_sq (mul_nonneg (hilbertSchmidtNorm_nonneg X)
          (hilbertSchmidtNorm_nonneg Y))] at hrt
      exact hre.trans hle
    have hG_rt : hilbertSchmidtNorm G ≤ Real.sqrt (Q / c) := by
      have hQ_nn : 0 ≤ Q := by rw [← hGsσ_hs]; exact sq_nonneg _
      have h1 := Real.sqrt_le_sqrt hG_hs_le
      rwa [Real.sqrt_sq (hilbertSchmidtNorm_nonneg G)] at h1
    calc ((G * sσ)ᴴ * (G * (G * sσ))).trace.re
        ≤ hilbertSchmidtNorm (G * sσ) * hilbertSchmidtNorm (G * (G * sσ)) := hcs_mat _ _
      _ ≤ hilbertSchmidtNorm (G * sσ) * (hilbertSchmidtNorm G * hilbertSchmidtNorm (G * sσ)) :=
          mul_le_mul_of_nonneg_left (hilbertSchmidtNorm_mul_le G (G * sσ))
            (hilbertSchmidtNorm_nonneg _)
      _ = hilbertSchmidtNorm (G * sσ) ^ 2 * hilbertSchmidtNorm G := by ring
      _ = Q * hilbertSchmidtNorm G := by rw [hGsσ_hs]
      _ ≤ Q * Real.sqrt (Q / c) :=
          mul_le_mul_of_nonneg_left hG_rt (by rw [← hGsσ_hs]; exact sq_nonneg _)
  rw [hGG_supp, Complex.add_re, hGGσ_eq]
  linarith

/-- Step 2 Bures `χ²` U-statistic certification protocol on `n₂` copies for diagonal
`σ = diag(q)`. -/
private theorem exists_bures_ustat_protocol {d n₂ : ℕ} (hd : 1 ≤ d) (hn₂ : 2 ≤ n₂)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hbound : 300 * (d : ℝ) ≤ η * (n₂ : ℝ) * δ)
    {q : Fin d → ℝ} (hq_nn : ∀ i, 0 ≤ q i) (hq_sum : ∑ i : Fin d, q i = 1) :
    let c : ℝ := δ / (20 * (d : ℝ))
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d => c < q i
    let σ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (q i : ℂ)
    ∃ M₂ : CertificationProtocol (Fin d) n₂,
      1 - η / 2 ≤ acceptProb M₂ σ ∧
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        ∑ i ∈ Sᶜ, (ρ i i).re < δ / 4 →
        rootFidelity ρ σ < 1 - δ →
        acceptProb M₂ ρ ≤ η / 2 := by
  intro c S σ
  have hc_pos : 0 < c := by positivity
  have hqS : ∀ i ∈ S, c < q i := fun i hi => (Finset.mem_filter.mp hi).2
  have hqS_pos : ∀ i ∈ S, 0 < q i := fun i hi => lt_trans hc_pos (hqS i hi)
  have hσ_d : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast hq_nn i
    · simp only [σ, Matrix.trace_diagonal, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one]
  let H := buresKernel q S
  have hH := isHermitian_buresKernel q S
  have hsym := buresKernel_swap_symm q S
  let M₂ : CertificationProtocol (Fin d) n₂ :=
    spectralThresholdPOVM (isHermitian_uStat n₂ hH) (δ / 2)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn₂_ge2 : (2 : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn₂
  have hn₂_1 : (0 : ℝ) < (n₂ : ℝ) - 1 := by linarith
  have hn₂_2 : (0 : ℝ) ≤ (n₂ : ℝ) - 2 := by linarith
  have hc1 : 2 / ((n₂ : ℝ) * ((n₂ : ℝ) - 1)) ≤ 4 / (n₂ : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hc2 : 4 * ((n₂ : ℝ) - 2) / ((n₂ : ℝ) * ((n₂ : ℝ) - 1)) ≤ 4 / (n₂ : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hratio_le : (d : ℝ) / ((n₂ : ℝ) * δ) ≤ η / 300 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨M₂, ?_, ?_⟩
  · -- Completeness at ρ = σ: Q = 0
    have hmean0 : (uStat n₂ H * tensorPowerState n₂ σ).trace.re = 0 := by
      rw [uStat_mean_eq hn₂ H hσ_d, buresKernel_mean_eq hqS_pos hσ_d]
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by simp [σ]
    have hcheb := quantum_chebyshev_accept_ge (isHermitian_uStat n₂ hH)
      (isDensityMatrix_tensorPowerState n₂ hσ_d) (τ := δ / 2) (by rw [hmean0]; linarith)
    rw [hmean0] at hcheb
    have hvar0 : (uStat n₂ H * uStat n₂ H * tensorPowerState n₂ σ).trace.re - 0 ^ 2 ≤
        48 * (d : ℝ) ^ 2 / (n₂ : ℝ) ^ 2 := by
      have hQ0 : ∑ i ∈ S, ∑ j ∈ S,
          2 * ‖σ i j - (Matrix.diagonal fun k => (q k : ℂ)) i j‖ ^ 2 / (q i + q j) = 0 := by
        simp [σ]
      have hmeanH0 : (H * (σ ⊗ₖ σ)).trace.re = 0 := by
        rw [buresKernel_mean_eq hqS_pos hσ_d]; exact hQ0
      have hsq0 := buresKernel_sq_trace_le hc_pos hq_nn hq_sum hqS hσ_d
      have hmarg0 := buresKernel_marginal_var_le hc_pos hqS hσ_d
      dsimp only at hsq0 hmarg0
      rw [hQ0] at hsq0 hmarg0
      simp only [mul_zero, zero_mul, zero_div, add_zero] at hsq0 hmarg0
      rw [← hmeanH0, uStat_variance_eq hn₂ hH hsym hσ_d, hmeanH0]
      have h12d2 : (H * H * (σ ⊗ₖ σ)).trace.re - 0 ^ 2 ≤ 12 * (d : ℝ) ^ 2 := by
        nlinarith
      have hmarg_le0 : (uStatMarginal H σ * uStatMarginal H σ * σ).trace.re - 0 ^ 2 ≤ 0 := by
        rwa [hmeanH0] at hmarg0
      have ht1 : (2 / ((n₂ : ℝ) * ((n₂ : ℝ) - 1))) * ((H * H * (σ ⊗ₖ σ)).trace.re - 0 ^ 2) ≤
          48 * (d : ℝ) ^ 2 / (n₂ : ℝ) ^ 2 := by
        calc (2 / ((n₂ : ℝ) * ((n₂ : ℝ) - 1))) * ((H * H * (σ ⊗ₖ σ)).trace.re - 0 ^ 2)
            ≤ (2 / ((n₂ : ℝ) * ((n₂ : ℝ) - 1))) * (12 * (d : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left h12d2 (by positivity)
          _ ≤ (4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hc1 (by positivity)
          _ = 48 * (d : ℝ) ^ 2 / (n₂ : ℝ) ^ 2 := by ring
      have ht2 : (4 * ((n₂ : ℝ) - 2) / ((n₂ : ℝ) * ((n₂ : ℝ) - 1))) *
            ((uStatMarginal H σ * uStatMarginal H σ * σ).trace.re - 0 ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hmarg_le0
      linarith
    have hdiv_le : ((uStat n₂ H * uStat n₂ H * tensorPowerState n₂ σ).trace.re - 0 ^ 2) /
          (δ / 2 - 0) ^ 2 ≤ η / 2 := by
      calc ((uStat n₂ H * uStat n₂ H * tensorPowerState n₂ σ).trace.re - 0 ^ 2) / (δ / 2 - 0) ^ 2
          ≤ (48 * (d : ℝ) ^ 2 / (n₂ : ℝ) ^ 2) / (δ / 2) ^ 2 := by
            rw [sub_zero]; exact div_le_div_of_nonneg_right hvar0 (by positivity)
        _ = 192 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 := by ring
        _ ≤ 192 * (η / 300) ^ 2 := by gcongr
        _ ≤ η / 2 := by nlinarith
    change 1 - η / 2 ≤ M₂.densityProb (tensorPowerState n₂ σ) true
    linarith
  · -- Soundness when p_leak < δ / 4 and F(ρ, σ) < 1 - δ: Q ≥ δ
    intro ρ hρ hleak hfar
    set Q : ℝ := ∑ i ∈ S, ∑ j ∈ S, 2 * ‖ρ i j - σ i j‖ ^ 2 / (q i + q j)
    -- Lower bound Q ≥ δ using bures_chiSq_le + rootFidelity_proj_le
    have hQ_ge : δ ≤ Q := by
      let κ := {i : Fin d // i ∈ S}
      let A : Matrix κ κ ℂ := ρ.submatrix Subtype.val Subtype.val
      let qκ : κ → ℝ := fun i => q i.1
      let B : Matrix κ κ ℂ := Matrix.diagonal fun i => (qκ i : ℂ)
      let V : Matrix (Fin d) κ ℂ := Matrix.of fun i j => if i = j.1 then 1 else 0
      have hV_iso : Vᴴ * V = 1 := by
        ext j₁ j₂
        simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single j₁.1]
        · by_cases h : j₁ = j₂
          · subst h; simp
          · have hne : j₁.1 ≠ j₂.1 := fun hc => h (Subtype.ext hc)
            simp [h, hne]
        · intro i _ hi; simp [hi]
        · simp
      let PS : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => if i ∈ S then (1 : ℂ) else 0
      have hVAV : V * A * Vᴴ = PS * ρ * PS := by
        ext i₁ i₂
        simp only [PS, Matrix.diagonal_mul, Matrix.mul_diagonal]
        simp only [Matrix.mul_apply, conjTranspose_apply, V, A, of_apply, Matrix.submatrix_apply]
        by_cases h1 : i₁ ∈ S
        · by_cases h2 : i₂ ∈ S
          · simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
            rw [Finset.sum_eq_single (⟨i₂, h2⟩ : κ)]
            · rw [Finset.sum_eq_single (⟨i₁, h1⟩ : κ)]
              · simp
              · intro j _ hj; have : i₁ ≠ j.1 := fun hc => hj (Subtype.ext hc.symm); simp [this]
              · simp
            · intro j _ hj; have : i₂ ≠ j.1 := fun hc => hj (Subtype.ext hc.symm); simp [this]
            · simp
          · simp only [h1, h2, ↓reduceIte, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by
              have : i₂ ≠ j.1 := fun hc => h2 (hc ▸ j.2); simp [this]
        · simp only [h1, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          have h0 : ∑ j₁ : κ, (if i₁ = j₁.1 then (1 : ℂ) else 0) * ρ j₁.1 j₂.1 = 0 :=
            Finset.sum_eq_zero fun j₁ _ => by
              have : i₁ ≠ j₁.1 := fun hc => h1 (hc ▸ j₁.2); simp [this]
          rw [h0, zero_mul]
      have hVBV : V * B * Vᴴ = PS * σ * PS := by
        ext i₁ i₂
        simp only [PS, Matrix.diagonal_mul, Matrix.mul_diagonal]
        simp only [Matrix.mul_apply, conjTranspose_apply, V, B, qκ, σ, of_apply,
          Matrix.diagonal_apply]
        by_cases h1 : i₁ ∈ S
        · by_cases h2 : i₂ ∈ S
          · simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
            rw [Finset.sum_eq_single (⟨i₂, h2⟩ : κ)]
            · rw [Finset.sum_eq_single (⟨i₁, h1⟩ : κ)]
              · by_cases heq : i₁ = i₂
                · subst heq; simp
                · have hne : (⟨i₁, h1⟩ : κ) ≠ ⟨i₂, h2⟩ := fun h => heq (congrArg Subtype.val h)
                  simp [heq, hne]
              · intro j _ hj; have : i₁ ≠ j.1 := fun hc => hj (Subtype.ext hc.symm); simp [this]
              · simp
            · intro j _ hj; have : i₂ ≠ j.1 := fun hc => hj (Subtype.ext hc.symm); simp [this]
            · simp
          · simp only [h1, h2, ↓reduceIte, mul_zero]
            exact Finset.sum_eq_zero fun j _ => by
              have : i₂ ≠ j.1 := fun hc => h2 (hc ▸ j.2); simp [this]
        · simp only [h1, ↓reduceIte, zero_mul]
          refine Finset.sum_eq_zero fun j₂ _ => ?_
          have h0 : ∑ j₁ : κ, (if i₁ = j₁.1 then (1 : ℂ) else 0) *
              (if j₁ = j₂ then (q j₁.1 : ℂ) else 0) = 0 :=
            Finset.sum_eq_zero fun j₁ _ => by
              have : i₁ ≠ j₁.1 := fun hc => h1 (hc ▸ j₁.2); simp [this]
          rw [h0, zero_mul]
      have hA_psd : A.PosSemidef := hρ.posSemidef.submatrix Subtype.val
      have hB_psd : B.PosSemidef := by
        rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast (hqS_pos i.1 i.2).le
      have hfid_sub : rootFidelity A B ≤ rootFidelity ρ σ := by
        rw [← rootFidelity_conj_isometry hV_iso hA_psd hB_psd, hVAV, hVBV]
        exact rootFidelity_proj_le hρ.posSemidef hq_nn S
      have hbures := bures_chiSq_le hA_psd (fun i : κ => hqS_pos i.1 i.2)
      have hQ_eq : ∑ i : κ, ∑ j : κ, 2 * ‖A i j - B i j‖ ^ 2 / (qκ i + qκ j) = Q := by
        simp only [Q, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have heq : B i j = σ i.1 j.1 := by
          simp only [B, σ, qκ, Matrix.diagonal_apply]
          by_cases h : i = j
          · subst h; simp
          · have hne : i.1 ≠ j.1 := fun hc => h (Subtype.ext hc)
            simp [h, hne]
        rw [heq]; rfl
      have hAtr : A.trace.re = 1 - ∑ i ∈ Sᶜ, (ρ i i).re := by
        have htot : (∑ i ∈ S, (ρ i i).re) + (∑ i ∈ Sᶜ, (ρ i i).re) = 1 := by
          rw [Finset.sum_add_sum_compl]
          have h := congrArg Complex.re hρ.trace_eq_one
          simpa [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using h
        have hA_eq : A.trace.re = ∑ i ∈ S, (ρ i i).re := by
          simp only [Matrix.trace, Matrix.diag_apply, A, Matrix.submatrix_apply, Complex.re_sum]
          exact Finset.sum_coe_sort S fun i => (ρ i i).re
        linarith
      have hBtr : 1 - δ / 20 ≤ B.trace.re := by
        have htot : (∑ i ∈ S, q i) + (∑ i ∈ Sᶜ, q i) = 1 := by
          rw [Finset.sum_add_sum_compl]; exact hq_sum
        have hB_eq : B.trace.re = ∑ i ∈ S, q i := by
          simp only [Matrix.trace, Matrix.diag_apply, B, qκ, Matrix.diagonal_apply_eq,
            Complex.re_sum, Complex.ofReal_re]
          exact Finset.sum_coe_sort S q
        have hcompl : ∑ i ∈ Sᶜ, q i ≤ δ / 20 := by
          calc ∑ i ∈ Sᶜ, q i
              ≤ ∑ _i ∈ Sᶜ, c := Finset.sum_le_sum fun i hi => by
                have hnot : ¬ c < q i := by
                  simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
                exact le_of_not_gt hnot
            _ = (Sᶜ.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (d : ℝ) * c := by
                gcongr
                exact_mod_cast (Sᶜ.card_le_univ.trans_eq (Fintype.card_fin d))
            _ = δ / 20 := by dsimp only [c]; field_simp [(show (d : ℝ) ≠ 0 by positivity)]
        linarith
      dsimp only at hbures
      rw [hQ_eq] at hbures
      linarith
    have hQ_pos : 0 < Q := lt_of_lt_of_le hδ hQ_ge
    have hmeanQ : (uStat n₂ H * tensorPowerState n₂ ρ).trace.re = Q := by
      rw [uStat_mean_eq hn₂ H hρ, buresKernel_mean_eq hqS_pos hρ]
    have hcheb := quantum_chebyshev_accept_le (isHermitian_uStat n₂ hH)
      (isDensityMatrix_tensorPowerState n₂ hρ) (τ := δ / 2) (by rw [hmeanQ]; linarith)
    rw [hmeanQ] at hcheb
    have hsq_le := buresKernel_sq_trace_le hc_pos hq_nn hq_sum hqS hρ
    have hmarg_le := buresKernel_marginal_var_le hc_pos hqS hρ
    dsimp only at hsq_le hmarg_le
    have hmeanH : (H * (ρ ⊗ₖ ρ)).trace.re = Q := buresKernel_mean_eq hqS_pos hρ
    have hvar_le : (uStat n₂ H * uStat n₂ H * tensorPowerState n₂ ρ).trace.re - Q ^ 2 ≤
        (4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2 + 80 * (d : ℝ) ^ 2 * Q / δ) +
        (4 / (n₂ : ℝ)) * (Q + Q * Real.sqrt (Q / c)) := by
      rw [← hmeanH, uStat_variance_eq hn₂ hH hsym hρ, hmeanH]
      have ht1_in : (H * H * (ρ ⊗ₖ ρ)).trace.re - Q ^ 2 ≤
          12 * (d : ℝ) ^ 2 + 80 * (d : ℝ) ^ 2 * Q / δ := by
        have h4c : 4 * Q * (d : ℝ) / c = 80 * (d : ℝ) ^ 2 * Q / δ := by
          dsimp only [c]; field_simp [hδ.ne', (show (d : ℝ) ≠ 0 by positivity)]; ring
        nlinarith [sq_nonneg Q]
      have ht1 : (2 / ((n₂ : ℝ) * ((n₂ : ℝ) - 1))) * ((H * H * (ρ ⊗ₖ ρ)).trace.re - Q ^ 2) ≤
          (4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2 + 80 * (d : ℝ) ^ 2 * Q / δ) :=
        (mul_le_mul_of_nonneg_left ht1_in (by positivity)).trans
          (mul_le_mul_of_nonneg_right hc1 (by positivity))
      have ht2 : (4 * ((n₂ : ℝ) - 2) / ((n₂ : ℝ) * ((n₂ : ℝ) - 1))) *
            ((uStatMarginal H ρ * uStatMarginal H ρ * ρ).trace.re - Q ^ 2) ≤
          (4 / (n₂ : ℝ)) * (Q + Q * Real.sqrt (Q / c)) := by
        rw [hmeanH] at hmarg_le
        exact (mul_le_mul_of_nonneg_left hmarg_le (by positivity)).trans
          (mul_le_mul_of_nonneg_right hc2 (by positivity))
      linarith
    have hden : (Q / 2) ^ 2 ≤ (Q - δ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hdiv_le : ((uStat n₂ H * uStat n₂ H * tensorPowerState n₂ ρ).trace.re - Q ^ 2) /
          (Q - δ / 2) ^ 2 ≤ η / 2 := by
      have hstep1 : ((uStat n₂ H * uStat n₂ H * tensorPowerState n₂ ρ).trace.re - Q ^ 2) /
            (Q - δ / 2) ^ 2 ≤
          ((4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2 + 80 * (d : ℝ) ^ 2 * Q / δ) +
           (4 / (n₂ : ℝ)) * (Q + Q * Real.sqrt (Q / c))) / (Q / 2) ^ 2 :=
        div_le_div₀ (by positivity) hvar_le (by positivity) hden
      have hterm1 : ((4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2)) / (Q / 2) ^ 2 ≤
          192 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 := by
        have hQ2 : δ ^ 2 ≤ Q ^ 2 := pow_le_pow_left₀ hδ.le hQ_ge 2
        calc ((4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2)) / (Q / 2) ^ 2
            = 192 * (d : ℝ) ^ 2 / ((n₂ : ℝ) ^ 2 * Q ^ 2) := by ring
          _ ≤ 192 * (d : ℝ) ^ 2 / ((n₂ : ℝ) ^ 2 * δ ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
          _ = 192 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 := by ring
      have hterm2 : ((4 / (n₂ : ℝ) ^ 2) * (80 * (d : ℝ) ^ 2 * Q / δ)) / (Q / 2) ^ 2 ≤
          1280 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 := by
        calc ((4 / (n₂ : ℝ) ^ 2) * (80 * (d : ℝ) ^ 2 * Q / δ)) / (Q / 2) ^ 2
            = 1280 * (d : ℝ) ^ 2 / ((n₂ : ℝ) ^ 2 * δ * Q) := by
              field_simp [hQ_pos.ne', hδ.ne', (show (n₂ : ℝ) ≠ 0 by positivity)]; ring
          _ ≤ 1280 * (d : ℝ) ^ 2 / ((n₂ : ℝ) ^ 2 * δ * δ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
          _ = 1280 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 := by ring
      have hterm3 : ((4 / (n₂ : ℝ)) * Q) / (Q / 2) ^ 2 ≤ 16 * ((d : ℝ) / ((n₂ : ℝ) * δ)) := by
        calc ((4 / (n₂ : ℝ)) * Q) / (Q / 2) ^ 2
            = 16 / ((n₂ : ℝ) * Q) := by
              field_simp [hQ_pos.ne', (show (n₂ : ℝ) ≠ 0 by positivity)]; ring
          _ ≤ 16 / ((n₂ : ℝ) * δ) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr)
          _ ≤ 16 * (d : ℝ) / ((n₂ : ℝ) * δ) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [show (0 : ℝ) < (n₂ : ℝ) * δ by positivity]
          _ = 16 * ((d : ℝ) / ((n₂ : ℝ) * δ)) := by ring
      have hterm4 : ((4 / (n₂ : ℝ)) * (Q * Real.sqrt (Q / c))) / (Q / 2) ^ 2 ≤
          80 * ((d : ℝ) / ((n₂ : ℝ) * δ)) := by
        have hrt_le : Real.sqrt (Q / c) / Q ≤ 5 * (d : ℝ) / δ := by
          rw [div_le_iff₀ hQ_pos]
          have hsq : Real.sqrt (Q / c) ^ 2 ≤ (5 * (d : ℝ) / δ * Q) ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
            have h1 : Q / c = 20 * (d : ℝ) * Q / δ := by
              dsimp only [c]; field_simp [hδ.ne', (show (d : ℝ) ≠ 0 by positivity)]
            rw [h1, mul_pow, div_pow, div_le_iff₀ hδ]
            have h2 : 20 * (d : ℝ) * Q ≤ 25 * (d : ℝ) ^ 2 * Q ^ 2 / δ := by
              rw [le_div_iff₀ hδ]
              calc 20 * (d : ℝ) * Q * δ
                  ≤ 20 * (d : ℝ) * Q * Q := by gcongr
                _ = 20 * 1 * (d : ℝ) * Q ^ 2 := by ring
                _ ≤ 25 * (d : ℝ) * (d : ℝ) * Q ^ 2 := by gcongr; norm_num
                _ = 25 * (d : ℝ) ^ 2 * Q ^ 2 := by ring
            calc 20 * (d : ℝ) * Q
                ≤ 25 * (d : ℝ) ^ 2 * Q ^ 2 / δ := h2
              _ = (5 * (d : ℝ)) ^ 2 / δ ^ 2 * Q ^ 2 * δ := by field_simp [hδ.ne']; ring
          have hrt := Real.sqrt_le_sqrt hsq
          rwa [Real.sqrt_sq (Real.sqrt_nonneg (Q / c)),
            Real.sqrt_sq (show (0 : ℝ) ≤ 5 * (d : ℝ) / δ * Q by positivity)] at hrt
        calc ((4 / (n₂ : ℝ)) * (Q * Real.sqrt (Q / c))) / (Q / 2) ^ 2
            = (16 / (n₂ : ℝ)) * (Real.sqrt (Q / c) / Q) := by
              field_simp [hQ_pos.ne', (show (n₂ : ℝ) ≠ 0 by positivity)]; ring
          _ ≤ (16 / (n₂ : ℝ)) * (5 * (d : ℝ) / δ) :=
              mul_le_mul_of_nonneg_left hrt_le (by positivity)
          _ = 80 * ((d : ℝ) / ((n₂ : ℝ) * δ)) := by ring
      have hsum_split :
          ((4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2 + 80 * (d : ℝ) ^ 2 * Q / δ) +
           (4 / (n₂ : ℝ)) * (Q + Q * Real.sqrt (Q / c))) / (Q / 2) ^ 2 =
          ((4 / (n₂ : ℝ) ^ 2) * (12 * (d : ℝ) ^ 2)) / (Q / 2) ^ 2 +
          ((4 / (n₂ : ℝ) ^ 2) * (80 * (d : ℝ) ^ 2 * Q / δ)) / (Q / 2) ^ 2 +
          ((4 / (n₂ : ℝ)) * Q) / (Q / 2) ^ 2 +
          ((4 / (n₂ : ℝ)) * (Q * Real.sqrt (Q / c))) / (Q / 2) ^ 2 := by ring
      have hr2 : ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 ≤ (η / 300) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio_le 2
      have hη2 : η ^ 2 ≤ η := by
        have h := mul_le_mul_of_nonneg_left hη1 hη.le
        rwa [← sq, mul_one] at h
      have hfinal : 192 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 +
          1280 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ^ 2 +
          16 * ((d : ℝ) / ((n₂ : ℝ) * δ)) +
          80 * ((d : ℝ) / ((n₂ : ℝ) * δ)) ≤ η / 2 := by
        have h1 : 1472 * (η / 300) ^ 2 = (1472 / 90000) * η ^ 2 := by ring
        have h2 : 96 * (η / 300) = (96 / 300) * η := by ring
        linarith
      linarith
    change M₂.densityProb (tensorPowerState n₂ ρ) true ≤ η / 2
    exact hcheb.trans hdiv_le

end BuresUStatTest

/-! ### Full known-state certification upper bounds (Lemma 2.4, Part 1) -/

section CertificationUpper

/-- **General known-state quantum certification upper bound**:
for any `1 ≤ d`, `0 < δ`, `0 < η ≤ 1`, arbitrary known density matrix `σ` on `Fin d`, and any
`n ≥ 400 d / (η δ)`, there exists a certification protocol `M` on `n` copies that accepts `σ` with
probability `≥ 1 - η` and accepts every density matrix `ρ` with `F(ρ, σ) < 1 - δ` with probability
`≤ η`. -/
theorem certification_upper_infidelity_general {d n : ℕ} (hd : 1 ≤ d)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1)
    (hn : 400 * (d : ℝ) / (η * δ) ≤ (n : ℝ))
    {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : IsDensityMatrix σ) :
    ∃ M : CertificationProtocol (Fin d) n,
      1 - η ≤ acceptProb M σ ∧
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        rootFidelity ρ σ < 1 - δ → acceptProb M ρ ≤ η := by
  by_cases hδ1 : 1 < δ
  · refine ⟨alwaysAcceptPOVM (Fin d) n, ?_, ?_⟩
    · rw [acceptProb_alwaysAcceptPOVM n hσ]; linarith
    · intro ρ _ hfar
      exfalso; linarith [rootFidelity_nonneg ρ σ]
  · push Not at hδ1
    -- Diagonalize σ = U * diag(q) * Uᴴ
    have hσh := hσ.posSemidef.isHermitian
    let U : Matrix.unitaryGroup (Fin d) ℂ := hσh.eigenvectorUnitary
    let q : Fin d → ℝ := hσh.eigenvalues
    let σ₀ : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal fun i => (q i : ℂ)
    have hq_nn : ∀ i, 0 ≤ q i := fun i => hσ.posSemidef.eigenvalues_nonneg i
    have hq_sum : ∑ i : Fin d, q i = 1 := by
      have h := congrArg Complex.re hσh.trace_eq_sum_eigenvalues
      rw [hσ.trace_eq_one, Complex.one_re, Complex.re_sum] at h
      simpa using h.symm
    have hσ_diag : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * σ * (U : Matrix (Fin d) (Fin d) ℂ) = σ₀ := by
      have hspec : σ = (U : Matrix (Fin d) (Fin d) ℂ) * σ₀ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
        simpa [U, σ₀, q, Matrix.star_eq_conjTranspose, Function.comp_def] using hσh.spectral_theorem
      have hUhU : (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp U.2
      rw [hspec]
      calc (U : Matrix (Fin d) (Fin d) ℂ)ᴴ *
              ((U : Matrix (Fin d) (Fin d) ℂ) * σ₀ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) *
              (U : Matrix (Fin d) (Fin d) ℂ)
          = ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) * σ₀ *
              ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) := by
            simp only [Matrix.mul_assoc]
        _ = σ₀ := by rw [hUhU, Matrix.one_mul, Matrix.mul_one]
    -- Allocate n₁ and n₂ copies with n₁ + n₂ ≤ n
    let n₁ : ℕ := Nat.ceil (32 / (η * δ))
    let n₂ : ℕ := Nat.ceil (300 * (d : ℝ) / (η * δ))
    have hηδ_le1 : η * δ ≤ 1 := by nlinarith
    have h1_le_inv : 1 ≤ (d : ℝ) / (η * δ) := by
      rw [one_le_div (by positivity)]
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hn₁_ge1 : 1 ≤ n₁ := by
      have hpos : (0 : ℝ) < 32 / (η * δ) := by positivity
      exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
    have hn₂_ge2 : 2 ≤ n₂ := by
      have hge2 : (2 : ℝ) ≤ 300 * (d : ℝ) / (η * δ) := by
        have h300 : 300 * (d : ℝ) / (η * δ) = 300 * ((d : ℝ) / (η * δ)) := by ring
        linarith
      have h2le : (2 : ℝ) ≤ (n₂ : ℝ) := hge2.trans (Nat.le_ceil _)
      exact_mod_cast h2le
    have hn₁_bound : 32 ≤ η * (n₁ : ℝ) * δ := by
      have h1 : 32 / (η * δ) ≤ (n₁ : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hn₂_bound : 300 * (d : ℝ) ≤ η * (n₂ : ℝ) * δ := by
      have h1 : 300 * (d : ℝ) / (η * δ) ≤ (n₂ : ℝ) := Nat.le_ceil _
      rw [div_le_iff₀ (by positivity)] at h1; linarith
    have hsum_le : n₁ + n₂ ≤ n := by
      have h1 : (n₁ : ℝ) < 32 / (η * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (n₂ : ℝ) < 300 * (d : ℝ) / (η * δ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h32 : 32 / (η * δ) ≤ 32 * (d : ℝ) / (η * δ) := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < η * δ by positivity]
      have hr1 : 32 * (d : ℝ) / (η * δ) = 32 * ((d : ℝ) / (η * δ)) := by ring
      have hr2 : 300 * (d : ℝ) / (η * δ) = 300 * ((d : ℝ) / (η * δ)) := by ring
      have hr3 : 400 * (d : ℝ) / (η * δ) = 400 * ((d : ℝ) / (η * δ)) := by ring
      have hlt : ((n₁ + n₂ : ℕ) : ℝ) < (n : ℝ) := by push_cast; linarith
      exact le_of_lt (Nat.cast_lt.mp hlt)
    let c : ℝ := δ / (20 * (d : ℝ))
    let S : Finset (Fin d) := Finset.univ.filter fun i : Fin d => c < q i
    obtain ⟨M₁, hM₁_comp, hM₁_sound⟩ :=
      exists_tail_leakage_protocol hn₁_ge1 hδ hη hn₁_bound S
    obtain ⟨M₂, hM₂_comp, hM₂_sound⟩ :=
      exists_bures_ustat_protocol hd hn₂_ge2 hδ hη hη1 hn₂_bound hq_nn hq_sum
    let Mdiag : CertificationProtocol (Fin d) n :=
      padCertificationPOVM (combineCertificationPOVM M₁ M₂) hsum_le
    let M : CertificationProtocol (Fin d) n := unitaryConjCertificationPOVM U Mdiag
    have hσ₀_d : IsDensityMatrix σ₀ := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_diagonal_iff]; intro i; exact_mod_cast hq_nn i
      · simp only [σ₀, Matrix.trace_diagonal, ← Complex.ofReal_sum, hq_sum, Complex.ofReal_one]
    have hσ₀_leak : ∑ i ∈ Sᶜ, (σ₀ i i).re ≤ δ / 20 := by
      have hpt : ∀ i ∈ Sᶜ, (σ₀ i i).re ≤ c := fun i hi => by
        simp only [σ₀, Matrix.diagonal_apply_eq, Complex.ofReal_re]
        have hnot : ¬ c < q i := by simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
        exact le_of_not_gt hnot
      calc ∑ i ∈ Sᶜ, (σ₀ i i).re
          ≤ ∑ _i ∈ Sᶜ, c := Finset.sum_le_sum hpt
        _ = (Sᶜ.card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (d : ℝ) * c := by
            gcongr; exact_mod_cast (Sᶜ.card_le_univ.trans_eq (Fintype.card_fin d))
        _ = δ / 20 := by dsimp only [c]; field_simp [(show (d : ℝ) ≠ 0 by positivity)]
    refine ⟨M, ?_, ?_⟩
    · rw [acceptProb_unitaryConjCertificationPOVM, hσ_diag,
      acceptProb_padCertificationPOVM _ _ hσ₀_d,
        acceptProb_combineCertificationPOVM M₁ M₂ hσ₀_d]
      have h1 := hM₁_comp hσ₀_d hσ₀_leak
      have h2 : 1 - η / 2 ≤ acceptProb M₂ σ₀ := hM₂_comp
      nlinarith [sq_nonneg η]
    · intro ρ hρ hfar
      let ρ₀ : Matrix (Fin d) (Fin d) ℂ :=
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ * (U : Matrix (Fin d) (Fin d) ℂ)
      have hUh_iso : ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 := by
        rw [conjTranspose_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp U.2
      have hρ₀_d : IsDensityMatrix ρ₀ := by
        refine ⟨?_, ?_⟩
        · have h1 : ρ₀ = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ)ᴴ :=
            by rw [conjTranspose_conjTranspose]
          rw [h1]; exact hρ.posSemidef.mul_mul_conjTranspose_same _
        · have hUUh : (U : Matrix (Fin d) (Fin d) ℂ) * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ = 1 :=
            Matrix.mem_unitaryGroup_iff.mp U.2
          rw [Matrix.trace_mul_cycle, hUUh, Matrix.one_mul, hρ.trace_eq_one]
      have hfar₀ : rootFidelity ρ₀ σ₀ < 1 - δ := by
        have heq : rootFidelity ρ₀ σ₀ = rootFidelity ρ σ := by
          have h1 : ρ₀ = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * ρ * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ)ᴴ :=
            by rw [conjTranspose_conjTranspose]
          have h2 : σ₀ = (U : Matrix (Fin d) (Fin d) ℂ)ᴴ * σ * ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ)ᴴ :=
            by rw [conjTranspose_conjTranspose]; exact hσ_diag.symm
          rw [h1, h2]
          exact rootFidelity_conj_isometry hUh_iso hρ.posSemidef hσ.posSemidef
        rwa [heq]
      rw [acceptProb_unitaryConjCertificationPOVM]
      change acceptProb Mdiag ρ₀ ≤ η
      rw [acceptProb_padCertificationPOVM _ _ hρ₀_d,
        acceptProb_combineCertificationPOVM M₁ M₂ hρ₀_d]
      by_cases hleak : δ / 4 ≤ ∑ i ∈ Sᶜ, (ρ₀ i i).re
      · have h1 := hM₁_sound hρ₀_d hleak
        have h2 := acceptProb_le_one M₂ hρ₀_d
        have h2nn := acceptProb_nonneg M₂ hρ₀_d
        have h1nn := acceptProb_nonneg M₁ hρ₀_d
        nlinarith
      · push Not at hleak
        have h1 := acceptProb_le_one M₁ hρ₀_d
        have h1nn := acceptProb_nonneg M₁ hρ₀_d
        have h2 := hM₂_sound hρ₀_d hleak hfar₀
        have h2nn := acceptProb_nonneg M₂ hρ₀_d
        nlinarith

/-- **Lemma 2.4 (`BOW17`), Part 1 — Infidelity certification upper bound** (`main.tex` L493):
for any `1 ≤ d`, `0 < δ`, known density matrix `σ` on `Fin d`, and `n ≥ 1200 d / δ`, there exists
a certification protocol on `n` copies accepting `σ` with probability `≥ 2/3` and rejecting every
`ρ` with `F(ρ, σ) < 1 - δ` with probability `≥ 2/3` (`acceptProb ≤ 1/3`). -/
theorem lemma_2_4_certification_upper_infidelity {d n : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ) (hn : 1200 * (d : ℝ) / δ ≤ (n : ℝ))
    {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : IsDensityMatrix σ) :
    ∃ M : CertificationProtocol (Fin d) n,
      (2 : ℝ) / 3 ≤ acceptProb M σ ∧
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        rootFidelity ρ σ < 1 - δ → acceptProb M ρ ≤ (1 : ℝ) / 3 := by
  have hn' : 400 * (d : ℝ) / ((1 / 3 : ℝ) * δ) ≤ (n : ℝ) := by
    have : 400 * (d : ℝ) / ((1 / 3 : ℝ) * δ) = 1200 * (d : ℝ) / δ := by ring
    linarith
  obtain ⟨M, h1, h2⟩ := certification_upper_infidelity_general hd hδ (by norm_num) (by norm_num)
    hn' hσ
  exact ⟨M, by linarith, h2⟩

/-- **Lemma 2.4 (`BOW17`), Part 1 — Trace-norm certification upper bound** (`main.tex` L493):
for any `1 ≤ d`, `0 < ε`, known density matrix `σ` on `Fin d`, and `n ≥ 9600 d / ε²`, there exists
a certification protocol on `n` copies accepting `σ` with probability `≥ 2/3` and rejecting every
`ρ` with `‖ρ - σ‖₁ > ε` (in particular, `traceDistance ρ σ > ε`) with probability `≥ 2/3`. -/
theorem lemma_2_4_certification_upper_trace {d n : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) (hn : 9600 * (d : ℝ) / ε ^ 2 ≤ (n : ℝ))
    {σ : Matrix (Fin d) (Fin d) ℂ} (hσ : IsDensityMatrix σ) :
    ∃ M : CertificationProtocol (Fin d) n,
      (2 : ℝ) / 3 ≤ acceptProb M σ ∧
      ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
        ε < (ρ - σ).traceNorm → acceptProb M ρ ≤ (1 : ℝ) / 3 := by
  by_cases hε2 : 2 < ε
  · refine ⟨alwaysAcceptPOVM (Fin d) n, ?_, ?_⟩
    · rw [acceptProb_alwaysAcceptPOVM n hσ]; norm_num
    · intro ρ hρ hfar
      exfalso
      have htri : (ρ - σ).traceNorm ≤ ρ.traceNorm + σ.traceNorm := by
        rw [sub_eq_add_neg]
        exact (Matrix.traceNorm_add_le _ _).trans_eq (by rw [Matrix.traceNorm_neg])
      have h1 : ρ.traceNorm = 1 := by
        unfold Matrix.traceNorm
        rw [hρ.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hρ.posSemidef.nonneg,
          hρ.trace_eq_one, Complex.one_re]
      have h2 : σ.traceNorm = 1 := by
        unfold Matrix.traceNorm
        rw [hσ.posSemidef.isHermitian.eq, CFC.sqrt_mul_self _ hσ.posSemidef.nonneg,
          hσ.trace_eq_one, Complex.one_re]
      linarith
  · push Not at hε2
    have hδ : 0 < ε ^ 2 / 8 := by positivity
    have hn' : 1200 * (d : ℝ) / (ε ^ 2 / 8) ≤ (n : ℝ) := by
      have : 1200 * (d : ℝ) / (ε ^ 2 / 8) = 9600 * (d : ℝ) / ε ^ 2 := by ring
      linarith
    obtain ⟨M, hcomp, hsound⟩ := lemma_2_4_certification_upper_infidelity hd hδ hn' hσ
    refine ⟨M, hcomp, fun {ρ} hρ hfar => hsound hρ ?_⟩
    have hfg := lemma_2_1_b_repaired hρ hσ
    have hsq : ε ^ 2 / 4 < (ρ - σ).traceNorm ^ 2 / 4 := by
      have h1 : ε ^ 2 < (ρ - σ).traceNorm ^ 2 := pow_lt_pow_left₀ hfar hε.le (by norm_num)
      linarith
    have hF2 : rootFidelity ρ σ ^ 2 < 1 - ε ^ 2 / 4 := by linarith
    have h1m : 0 < 1 - ε ^ 2 / 8 := by nlinarith
    have hsq_le : 1 - ε ^ 2 / 4 ≤ (1 - ε ^ 2 / 8) ^ 2 := by nlinarith [sq_nonneg (ε ^ 2)]
    nlinarith [rootFidelity_nonneg ρ σ]

end CertificationUpper

end

end Papers.arxiv_2209_02240
