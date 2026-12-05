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

import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import CslibFrontier.Foundations.Quantum.POVM.Mixture
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Spectrum
import Papers.arxiv_2209_02240.Prelims
import Papers.arxiv_2209_02240.TomographyLowerBounds
import Papers.arxiv_2209_02240.TomographyPacking

/-!
# Sample Complexity Lower Bounds for Quantum State Certification (Lemma 2.4, Part 1)

This module proves the matching `Ω(d / ε²)` trace-distance and `Ω(d / δ)` infidelity lower bounds
of **Lemma 2.4 (`BOW17`, `main.tex` L494)** at the maximally mixed state `σ = I_d / d` for every
dimension `d ≥ 2`, unconditionally under standard Lean axioms.

## Main results

* `Papers.arxiv_2209_02240.lemma_2_4_certification_lower_maximallyMixed_trace`: certifying
  `ρ = I_d / d` vs. `‖ρ - I_d / d‖₁ > ε` (and in fact `traceDistance ρ (I_d / d) > ε`) with error
  `≤ 1/3` requires `n ≥ d / (5000 ε²)`.
* `Papers.arxiv_2209_02240.lemma_2_4_certification_lower_maximallyMixed_infidelity`: certifying
  `ρ = I_d / d` vs. `F(ρ, I_d / d) < 1 - δ` with error `≤ 1/3` requires `n ≥ d / (10000 δ)`.
-/

namespace Papers.arxiv_2209_02240

open Matrix ComplexOrder Cslib.Quantum
open scoped MatrixOrder BigOperators Kronecker ComplexConjugate

public section

section CertificationLower

/-- Entrywise inner product `Tr(rademacherMatrix ε * rademacherMatrix ε') = 2 ∑_p sgn(ε p = ε' p)`.
-/
private theorem trace_rademacherMatrix_mul {d : ℕ} (ε ε' : UpperPair d → Bool) :
    (rademacherMatrix ε * rademacherMatrix ε').trace =
      ((2 * ∑ p : UpperPair d, if ε p = ε' p then (1 : ℝ) else -1 : ℝ) : ℂ) := by
  have hentry : ∀ i j : Fin d,
      rademacherMatrix ε i j * rademacherMatrix ε' j i =
        if h : i < j then ((if ε ⟨(i, j), h⟩ = ε' ⟨(i, j), h⟩ then (1 : ℝ) else -1 : ℝ) : ℂ)
        else if h' : j < i then
          ((if ε ⟨(j, i), h'⟩ = ε' ⟨(j, i), h'⟩ then (1 : ℝ) else -1 : ℝ) : ℂ)
        else 0 := fun i j => by
    rw [rademacherMatrix_apply, rademacherMatrix_apply]
    rcases lt_trichotomy i j with h | rfl | h'
    · have hnot : ¬ j < i := lt_asymm h
      simp only [h, hnot, ↓reduceDIte]
      cases ε ⟨(i, j), h⟩ <;> cases ε' ⟨(i, j), h⟩ <;> norm_num
    · simp only [lt_irrefl, ↓reduceDIte, mul_zero]
    · have hnot : ¬ i < j := lt_asymm h'
      simp only [h', hnot, ↓reduceDIte]
      cases ε ⟨(j, i), h'⟩ <;> cases ε' ⟨(j, i), h'⟩ <;> norm_num
  have hsum_split : (rademacherMatrix ε * rademacherMatrix ε').trace =
      ((∑ p : Fin d × Fin d,
          if h : p.1 < p.2 then (if ε ⟨p, h⟩ = ε' ⟨p, h⟩ then (1 : ℝ) else -1) else 0) +
        (∑ p : Fin d × Fin d,
          if h' : p.2 < p.1 then (if ε ⟨p.swap, h'⟩ = ε' ⟨p.swap, h'⟩ then (1 : ℝ) else -1)
          else 0) : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hentry, Complex.ofReal_add,
      Complex.ofReal_sum, Fintype.sum_prod_type]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | rfl | h'
    · have hnot : ¬ j < i := lt_asymm h
      simp [h, hnot]
    · simp
    · have hnot : ¬ i < j := lt_asymm h'
      simp [h', hnot, Prod.swap]
  have h1 : (∑ p : Fin d × Fin d,
        if h : p.1 < p.2 then (if ε ⟨p, h⟩ = ε' ⟨p, h⟩ then (1 : ℝ) else -1) else 0) =
      ∑ p : UpperPair d, if ε p = ε' p then (1 : ℝ) else -1 :=
    sum_upperPair_eq (fun p => if ε p = ε' p then (1 : ℝ) else -1)
  have h2 : (∑ p : Fin d × Fin d,
        if h' : p.2 < p.1 then (if ε ⟨p.swap, h'⟩ = ε' ⟨p.swap, h'⟩ then (1 : ℝ) else -1)
        else 0) =
      ∑ p : UpperPair d, if ε p = ε' p then (1 : ℝ) else -1 := by
    rw [← h1]
    refine Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun ⟨i, j⟩ => ?_
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
    by_cases h : j < i
    · simp only [h, ↓reduceDIte]; rfl
    · simp [h]
  rw [hsum_split, h1, h2]
  congr 1; ring

/-- Trace norm of a symmetric Rademacher matrix with eigenvalues bounded by `12 √d` satisfies
`d (d - 1) / (12 √d) ≤ ‖rademacherMatrix ε‖₁`. -/
private theorem traceNorm_rademacherMatrix_ge {d : ℕ} (hd : 2 ≤ d) (ε : UpperPair d → Bool)
    (heig : ∀ i : Fin d, |(isHermitian_rademacherMatrix ε).eigenvalues i| ≤ 12 * Real.sqrt d) :
    (d : ℝ) * ((d : ℝ) - 1) / (12 * Real.sqrt d) ≤ (rademacherMatrix ε).traceNorm := by
  set A := rademacherMatrix ε
  have hH : A.IsHermitian := isHermitian_rademacherMatrix ε
  let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
    simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
  have hsq : Aᴴ * A = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    rw [hH.eq]
    conv_lhs => rw [hspec]
    calc (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; funext i; rw [← Complex.ofReal_mul, ← sq]
  have hsqrt : CFC.sqrt (Aᴴ * A) =
      U * Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) * Uᴴ := by
    have hpsd_rhs :
        (U * Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) * Uᴴ).PosSemidef := by
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
      rw [Matrix.posSemidef_diagonal_iff]
      intro i; exact_mod_cast abs_nonneg (hH.eigenvalues i)
    refine (CFC.sqrt_eq_iff (Aᴴ * A) _
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self A))
      (Matrix.nonneg_iff_posSemidef.mpr hpsd_rhs)).mpr ?_
    calc (U * Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) * Uᴴ) *
            (U * Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ)) *
            Matrix.diagonal (fun i => ((|hH.eigenvalues i| : ℝ) : ℂ))) * Uᴴ := by
          rw [hUhU, Matrix.mul_one]
      _ = U * Matrix.diagonal (fun i => ((hH.eigenvalues i ^ 2 : ℝ) : ℂ)) * Uᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 3; funext i; rw [← Complex.ofReal_mul, ← sq, sq_abs]
      _ = Aᴴ * A := hsq.symm
  have htn_eq : A.traceNorm = ∑ i : Fin d, |hH.eigenvalues i| := by
    unfold Matrix.traceNorm
    rw [hsqrt, Matrix.trace_mul_comm (U * _) Uᴴ, ← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    simp
  have hsq_sum : ∑ i : Fin d, hH.eigenvalues i ^ 2 = (d : ℝ) * ((d : ℝ) - 1) := by
    have h1 : (Aᴴ * A).trace.re = ∑ i : Fin d, hH.eigenvalues i ^ 2 := by
      rw [hsq, Matrix.trace_mul_comm (U * _) Uᴴ, ← Matrix.mul_assoc Uᴴ U, hUhU, Matrix.one_mul,
        Matrix.trace_diagonal, Complex.re_sum]
      simp only [Complex.ofReal_re]
    have h2 : (Aᴴ * A).trace.re = ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 := by
      rw [← hilbertSchmidtNorm_sq A, hilbertSchmidtNorm_sq_eq_sum]
    have h3 : ∀ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2 = (d : ℝ) - 1 := fun i => by
      have hterm : ∀ j : Fin d, ‖A i j‖ ^ 2 = if j = i then (0 : ℝ) else 1 := fun j => by
        simp only [A, rademacherMatrix_apply]
        rcases lt_trichotomy i j with h | rfl | h'
        · have hne : j ≠ i := ne_of_gt h
          simp only [h, hne, ↓reduceDIte, ↓reduceIte]
          cases ε ⟨(i, j), h⟩ <;> norm_num
        · simp
        · have hnot : ¬ i < j := lt_asymm h'
          have hne : j ≠ i := ne_of_lt h'
          simp only [hnot, h', hne, ↓reduceDIte, ↓reduceIte]
          cases ε ⟨(j, i), h'⟩ <;> norm_num
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]
      have herase : ∑ j ∈ Finset.univ.erase i, (if j = i then (0 : ℝ) else 1) =
          ∑ _j ∈ Finset.univ.erase i, (1 : ℝ) :=
        Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    rw [← h1, h2]
    simp_rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hle : ∑ i : Fin d, hH.eigenvalues i ^ 2 ≤
      (12 * Real.sqrt d) * ∑ i : Fin d, |hH.eigenvalues i| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← sq_abs (hH.eigenvalues i), sq]
    exact mul_le_mul_of_nonneg_right (heig i) (abs_nonneg _)
  rw [htn_eq]
  have hden_pos : (0 : ℝ) < 12 * Real.sqrt d := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  rw [div_le_iff₀ hden_pos]
  linarith

/-- Master Rademacher lower bound for certifying the maximally mixed state `σ = (1 / d) • 1` on
`Fin d` (`d ≥ 2`): for any `α ∈ (0, 1]` and any certification protocol `M` accepting `σ` with
probability `≥ 2/3` and rejecting all perturbations `ρ` with `‖ρ - σ‖₁ ≥ α / 288` with probability
`≥ 2/3`, one must have `72 d / α² ≤ n`. -/
private theorem certification_lower_maximallyMixed_master {d n : ℕ} (hd : 2 ≤ d)
    {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (M : CertificationProtocol (Fin d) n)
    (hacc : (2 : ℝ) / 3 ≤ acceptProb M (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)))
    (hrej : ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      α / 288 ≤ (ρ - ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)).traceNorm →
      acceptProb M ρ ≤ (1 : ℝ) / 3) :
    72 * (d : ℝ) / α ^ 2 ≤ (n : ℝ) := by
  classical
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd_pos : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
  set σ : Matrix (Fin d) (Fin d) ℂ := ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hσ_d : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · have heq : σ = ((d : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; simp [σ, Complex.real_smul]
      rw [heq]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hd_pos.le)
    · simp only [σ, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  set m := Fintype.card (UpperPair d)
  obtain ⟨𝒢, h𝒢_card, h𝒢_eig⟩ := exists_rademacher_good_set d hd
  have h𝒢_pos : 0 < 𝒢.card := by
    have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    change 99 * 2 ^ m ≤ 100 * 𝒢.card at h𝒢_card
    omega
  set γ : ℝ := α / (12 * (d : ℝ) * Real.sqrt (d : ℝ))
  have hγ_pos : 0 < γ := by positivity
  let ρOf : (UpperPair d → Bool) → Matrix (Fin d) (Fin d) ℂ := fun ε =>
    σ + (γ : ℂ) • rademacherMatrix ε
  have hρ_dens : ∀ ε ∈ 𝒢, IsDensityMatrix (ρOf ε) := fun ε hε => by
    set A := rademacherMatrix ε
    have hH : A.IsHermitian := isHermitian_rademacherMatrix ε
    let U : Matrix (Fin d) (Fin d) ℂ := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
    have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    have hspec : A = U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ := by
      simpa [U, Matrix.star_eq_conjTranspose, Function.comp_def] using hH.spectral_theorem
    refine ⟨?_, ?_⟩
    · have hdiag : ρOf ε =
          U * Matrix.diagonal (fun i => (((d : ℝ)⁻¹ + γ * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
        have h1 : σ = U * Matrix.diagonal (fun _ : Fin d => ((d : ℝ)⁻¹ : ℂ)) * Uᴴ := by
          calc σ = ((d : ℂ)⁻¹) • (U * Uᴴ) := by rw [hUUh]
            _ = U * (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) * Uᴴ := by
                rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
            _ = U * Matrix.diagonal (fun _ : Fin d => ((d : ℝ)⁻¹ : ℂ)) * Uᴴ := by
                congr 2; ext i j
                simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
                by_cases h : i = j <;> simp [h]
        have h2 : (γ : ℂ) • A =
            U * Matrix.diagonal (fun i => ((γ * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
          calc (γ : ℂ) • A
              = (γ : ℂ) • (U * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) * Uᴴ) := by
                  conv_lhs => rw [hspec]
            _ = U * ((γ : ℂ) • Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) * Uᴴ := by
                  rw [Matrix.mul_smul, Matrix.smul_mul]
            _ = U * Matrix.diagonal (fun i => ((γ * hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
                  congr 2; ext i j
                  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
                  by_cases h : i = j
                  · subst h; simp
                  · simp [h]
        change σ + (γ : ℂ) • A = _
        rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add]
        congr 2; ext i j
        simp only [Matrix.add_apply, Matrix.diagonal_apply]
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      rw [hdiag]
      refine Matrix.PosSemidef.mul_mul_conjTranspose_same ?_ U
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      have hge : 0 ≤ (d : ℝ)⁻¹ + γ * hH.eigenvalues i := by
        have habs := h𝒢_eig ε hε i
        have hlow : -(12 * Real.sqrt (d : ℝ)) ≤ hH.eigenvalues i := (abs_le.mp habs).1
        have hmul : -(γ * (12 * Real.sqrt (d : ℝ))) ≤ γ * hH.eigenvalues i := by
          nlinarith
        have hγ_le : γ * (12 * Real.sqrt (d : ℝ)) ≤ (d : ℝ)⁻¹ := by
          dsimp only [γ]
          have h1 : α / (12 * (d : ℝ) * Real.sqrt (d : ℝ)) * (12 * Real.sqrt (d : ℝ)) =
              α / (d : ℝ) := by field_simp [hd_pos.ne', hsd_pos.ne']
          rw [h1, div_eq_mul_inv]
          nlinarith [inv_nonneg.mpr hd_pos.le]
        linarith
      exact_mod_cast hge
    · simp only [ρOf, trace_add, trace_smul, hσ_d.trace_eq_one, trace_rademacherMatrix,
        smul_zero, add_zero]
  have hρ_far : ∀ ε ∈ 𝒢, α / 288 ≤ (ρOf ε - σ).traceNorm := fun ε hε => by
    have hdiff : ρOf ε - σ = (γ : ℂ) • rademacherMatrix ε := by simp [ρOf]
    rw [hdiff, Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hγ_pos.le]
    have htn := traceNorm_rademacherMatrix_ge hd ε (h𝒢_eig ε hε)
    have h1 : γ * ((d : ℝ) * ((d : ℝ) - 1) / (12 * Real.sqrt (d : ℝ))) =
        α * ((d : ℝ) - 1) / (144 * (d : ℝ)) := by
      dsimp only [γ]
      have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) := Real.mul_self_sqrt hd_pos.le
      field_simp [hd_pos.ne', hsd_pos.ne']
      nlinarith [hsq]
    have h2 : α / 288 ≤ α * ((d : ℝ) - 1) / (144 * (d : ℝ)) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact h2.trans (h1 ▸ mul_le_mul_of_nonneg_left htn hγ_pos.le)
  -- Mixture state ρ_avg = (1 / |𝒢|) ∑_{ε ∈ 𝒢} ρ_ε^{⊗ n} vs σ_n = σ^{⊗ n}
  set σn : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ := tensorPowerState n σ
  set ρavg : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    ((𝒢.card : ℂ)⁻¹) • ∑ ε ∈ 𝒢, tensorPowerState n (ρOf ε)
  have hσn_d : IsDensityMatrix σn := isDensityMatrix_tensorPowerState n hσ_d
  have hρavg_d : IsDensityMatrix ρavg := by
    have hcard_pos : (0 : ℝ) < (𝒢.card : ℝ) := Nat.cast_pos.mpr h𝒢_pos
    refine ⟨?_, ?_⟩
    · have heq : ρavg = ((𝒢.card : ℝ)⁻¹ : ℝ) • ∑ ε ∈ 𝒢, tensorPowerState n (ρOf ε) := by
        ext x y; simp [ρavg, Complex.real_smul]
      rw [heq]
      refine Matrix.PosSemidef.smul ?_ (inv_nonneg.mpr hcard_pos.le)
      refine Finset.sum_induction _ (fun M : Matrix (Fin n → Fin d) (Fin n →
        Fin d) ℂ => M.PosSemidef)
        (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero fun ε hε =>
          (isDensityMatrix_tensorPowerState n (hρ_dens ε hε)).posSemidef
    · simp only [ρavg, trace_smul, trace_sum, smul_eq_mul]
      have hsum : ∑ ε ∈ 𝒢, (tensorPowerState n (ρOf ε)).trace = (𝒢.card : ℂ) := by
        calc ∑ ε ∈ 𝒢, (tensorPowerState n (ρOf ε)).trace
            = ∑ _ε ∈ 𝒢, (1 : ℂ) :=
              Finset.sum_congr rfl fun ε hε =>
                (isDensityMatrix_tensorPowerState n (hρ_dens ε hε)).trace_eq_one
          _ = (𝒢.card : ℂ) := by simp
      rw [hsum, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr h𝒢_pos.ne')]
  have hρavg_acc : M.densityProb ρavg true ≤ (1 : ℝ) / 3 := by
    have hcard_pos : (0 : ℝ) < (𝒢.card : ℝ) := Nat.cast_pos.mpr h𝒢_pos
    have hrew : ρavg = ((𝒢.card : ℝ)⁻¹ : ℝ) • ∑ ε ∈ 𝒢, tensorPowerState n (ρOf ε) := by
      ext x y; simp [ρavg, Complex.real_smul]
    rw [hrew, POVM.densityProb_smul, POVM.densityProb_sum]
    have hsum_le : ∑ ε ∈ 𝒢, M.densityProb (tensorPowerState n (ρOf ε)) true ≤
        (𝒢.card : ℝ) * ((1 : ℝ) / 3) := by
      calc ∑ ε ∈ 𝒢, M.densityProb (tensorPowerState n (ρOf ε)) true
          ≤ ∑ _ε ∈ 𝒢, ((1 : ℝ) / 3) :=
            Finset.sum_le_sum fun ε hε => hrej (hρ_dens ε hε) (hρ_far ε hε)
        _ = (𝒢.card : ℝ) * ((1 : ℝ) / 3) := by simp [nsmul_eq_mul]
    calc (𝒢.card : ℝ)⁻¹ * ∑ ε ∈ 𝒢, M.densityProb (tensorPowerState n (ρOf ε)) true
        ≤ (𝒢.card : ℝ)⁻¹ * ((𝒢.card : ℝ) * ((1 : ℝ) / 3)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = 1 / 3 := inv_mul_cancel_left₀ hcard_pos.ne' _
  -- Helstrom + Cauchy-Schwarz gives 13 / 9 ≤ d^n * Tr(ρavg²)
  have htd_ge : (1 : ℝ) / 3 ≤ traceDistance σn ρavg := by
    have h1 := POVM.abs_sum_densityProb_sub_le_traceDistance M {true} hσn_d hρavg_d
    simp only [Finset.sum_singleton] at h1
    have hsub : (1 : ℝ) / 3 ≤ M.densityProb σn true - M.densityProb ρavg true := by
      change (1 : ℝ) / 3 ≤ acceptProb M σ - M.densityProb ρavg true
      linarith
    exact hsub.trans ((le_abs_self _).trans h1)
  have htn_ge : (2 : ℝ) / 3 ≤ (σn - ρavg).traceNorm := by
    have htd : traceDistance σn ρavg = (σn - ρavg).traceNorm / 2 := by
      simp [traceDistance, div_eq_inv_mul]
    linarith
  have hcs_tn : (σn - ρavg).traceNorm ≤
      Real.sqrt ((d : ℝ) ^ n) * hilbertSchmidtNorm (σn - ρavg) := by
    have h := traceNorm_le_sqrt_card_mul_hilbertSchmidtNorm (σn - ρavg)
    have hcard : (Fintype.card (Fin n → Fin d) : ℝ) = (d : ℝ) ^ n := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow]
    rwa [hcard] at h
  have hσn_eq : σn = (((d : ℂ)⁻¹) ^ n) • (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) := by
    ext x y
    simp only [σn, tensorPowerState_apply, σ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : x = y
    · subst h
      simp only [↓reduceIte, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · simp only [h, ↓reduceIte, mul_zero]
      obtain ⟨k, hk⟩ : ∃ k : Fin n, x k ≠ y k := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have hhs_diff : hilbertSchmidtNorm (σn - ρavg) ^ 2 =
      (ρavg * ρavg).trace.re - ((d : ℝ) ^ n)⁻¹ := by
    rw [hilbertSchmidtNorm_sq, conjTranspose_sub, hσn_d.posSemidef.isHermitian.eq,
      hρavg_d.posSemidef.isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      trace_sub, trace_sub, trace_sub, Matrix.trace_mul_comm ρavg σn]
    have htr1 : (σn * σn).trace = ((((d : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
      rw [hσn_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, trace_smul, trace_smul,
        trace_one, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      have hdn : ((d : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
      push_cast
      rw [inv_pow]
      field_simp [hdn]
    have htr2 : (σn * ρavg).trace = ((((d : ℝ) ^ n)⁻¹ : ℝ) : ℂ) := by
      rw [hσn_eq, Matrix.smul_mul, Matrix.one_mul, trace_smul, hρavg_d.trace_eq_one, smul_eq_mul,
        mul_one]
      push_cast; rw [inv_pow]
    rw [htr1, htr2]
    simp only [Complex.sub_re, Complex.ofReal_re]
    ring
  have hl2_lower : (13 : ℝ) / 9 ≤ (d : ℝ) ^ n * (ρavg * ρavg).trace.re := by
    have hsq1 : ((2 : ℝ) / 3) ^ 2 ≤ (Real.sqrt ((d : ℝ) ^ n) * hilbertSchmidtNorm (σn - ρavg)) ^ 2
        :=
      pow_le_pow_left₀ (by norm_num) (htn_ge.trans hcs_tn) 2
    rw [mul_pow, Real.sq_sqrt (by positivity), hhs_diff] at hsq1
    have hdn_ne : (d : ℝ) ^ n ≠ 0 := by positivity
    have hexp : (d : ℝ) ^ n * ((ρavg * ρavg).trace.re - ((d : ℝ) ^ n)⁻¹) =
        (d : ℝ) ^ n * (ρavg * ρavg).trace.re - 1 := by
      rw [mul_sub, mul_inv_cancel₀ hdn_ne]
    linarith
  -- Compute and bound d^n * Tr(ρavg²) via the Rademacher cosh identity
  let S : (UpperPair d → Bool) → (UpperPair d → Bool) → ℝ := fun ε ε' =>
    ∑ p : UpperPair d, if ε p = ε' p then (1 : ℝ) else -1
  set t : ℝ := α ^ 2 / (72 * (d : ℝ) ^ 2)
  have ht_pos : 0 < t := by positivity
  have htr_pair : ∀ ε ε' : UpperPair d → Bool,
      (ρOf ε * ρOf ε').trace = ((((d : ℝ)⁻¹ * (1 + t * S ε ε') : ℝ)) : ℂ) := fun ε ε' => by
    have hσ2 : (σ * σ).trace = (((d : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp only [σ, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, trace_smul, trace_one,
        Fintype.card_fin, smul_eq_mul]
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hd0]
    have hσA : ∀ η : UpperPair d → Bool, (σ * rademacherMatrix η).trace = 0 := fun η => by
      simp only [σ, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_rademacherMatrix, smul_zero]
    have hAσ : ∀ η : UpperPair d → Bool, (rademacherMatrix η * σ).trace = 0 := fun η => by
      simp only [σ, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_rademacherMatrix, smul_zero]
    simp only [ρOf, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      trace_add, trace_smul, hσ2, hσA, hAσ, trace_rademacherMatrix_mul, zero_add, smul_eq_mul,
      mul_zero, add_zero]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    dsimp only [γ, t, S]
    have hsq : Real.sqrt (d : ℝ) ^ 2 = (d : ℝ) := Real.sq_sqrt hd_pos.le
    field_simp [hd_pos.ne', hsd_pos.ne']
    rw [hsq]; ring
  have h1_plus_nn : ∀ ε ε' : UpperPair d → Bool, 0 ≤ 1 + t * S ε ε' := fun ε ε' => by
    have hS_abs : |S ε ε'| ≤ (m : ℝ) := by
      calc |S ε ε'|
          ≤ ∑ p : UpperPair d, |if ε p = ε' p then (1 : ℝ) else -1| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _p : UpperPair d, (1 : ℝ) :=
            Finset.sum_congr rfl fun p _ => by split_ifs <;> norm_num
        _ = (m : ℝ) := by simp [m]
    have hm_le : (m : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
      have hm_nat : 2 * m ≤ d * d := by
        have h1 : m = d * (d - 1) / 2 := card_upperPair d
        have h2 : 2 * (d * (d - 1) / 2) ≤ d * (d - 1) := Nat.mul_div_le _ 2
        have h3 : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
        omega
      have : (2 : ℝ) * (m : ℝ) ≤ (d : ℝ) ^ 2 := by
        have hcast : ((2 * m : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) := Nat.cast_le.mpr hm_nat
        push_cast at hcast; linarith
      linarith
    have htS : t * |S ε ε'| ≤ 1 / 144 := by
      calc t * |S ε ε'|
          ≤ (1 / (72 * (d : ℝ) ^ 2)) * ((d : ℝ) ^ 2 / 2) := by
            refine mul_le_mul ?_ (hS_abs.trans hm_le) (abs_nonneg _) (by positivity)
            dsimp only [t]
            have hα2 : α ^ 2 ≤ 1 := by nlinarith
            exact div_le_div_of_nonneg_right hα2 (by positivity)
        _ = 1 / 144 := by field_simp [hd_pos.ne']; ring
    have hS_low : -|S ε ε'| ≤ S ε ε' := neg_abs_le _
    nlinarith
  have htr_ρavg : (d : ℝ) ^ n * (ρavg * ρavg).trace.re =
      ((𝒢.card : ℝ) ^ 2)⁻¹ *
        ∑ ε ∈ 𝒢, ∑ ε' ∈ 𝒢, (1 + t * S ε ε') ^ n := by
    have hmul : (ρavg * ρavg).trace =
        (((𝒢.card : ℂ)⁻¹) * ((𝒢.card : ℂ)⁻¹)) *
          ∑ ε ∈ 𝒢, ∑ ε' ∈ 𝒢, (ρOf ε * ρOf ε').trace ^ n := by
      simp only [ρavg, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
        Matrix.sum_mul, Matrix.mul_sum, trace_sum]
      rw [← Finset.mul_sum, ← mul_assoc]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ε _ => Finset.sum_congr rfl fun ε' _ => ?_
      rw [tensorPowerState_mul, trace_tensorPowerState]
    rw [hmul]
    simp_rw [htr_pair, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
    have hcard_c : ((𝒢.card : ℂ)⁻¹ * (𝒢.card : ℂ)⁻¹) = ((((𝒢.card : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; rw [sq, mul_inv]
    rw [hcard_c, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hfactor : ∀ ε ε' : UpperPair d → Bool,
        ((d : ℝ)⁻¹ * (1 + t * S ε ε')) ^ n = ((d : ℝ) ^ n)⁻¹ * (1 + t * S ε ε') ^ n :=
      fun ε ε' => by rw [mul_pow, inv_pow]
    simp_rw [hfactor, ← Finset.mul_sum]
    have hdn_ne : (d : ℝ) ^ n ≠ 0 := by positivity
    field_simp [hdn_ne]
  have hupper : (d : ℝ) ^ n * (ρavg * ρavg).trace.re ≤
      ((100 : ℝ) / 99) ^ 2 * Real.exp ((n : ℝ) ^ 2 * α ^ 4 / (20736 * (d : ℝ) ^ 2)) := by
    rw [htr_ρavg]
    have hexp_term : ∀ ε ε' : UpperPair d → Bool,
        (1 + t * S ε ε') ^ n ≤ Real.exp ((n : ℝ) * t * S ε ε') := fun ε ε' => by
      have h1 : 1 + t * S ε ε' ≤ Real.exp (t * S ε ε') := by
        linarith [Real.add_one_le_exp (t * S ε ε')]
      calc (1 + t * S ε ε') ^ n
          ≤ (Real.exp (t * S ε ε')) ^ n := pow_le_pow_left₀ (h1_plus_nn ε ε') h1 n
        _ = Real.exp ((n : ℝ) * t * S ε ε') := by
            rw [← Real.exp_nat_mul]; ring_nf
    have hsum_le_univ : ∑ ε ∈ 𝒢, ∑ ε' ∈ 𝒢, (1 + t * S ε ε') ^ n ≤
        ∑ ε : UpperPair d → Bool, ∑ ε' : UpperPair d → Bool,
          Real.exp ((n : ℝ) * t * S ε ε') := by
      calc ∑ ε ∈ 𝒢, ∑ ε' ∈ 𝒢, (1 + t * S ε ε') ^ n
          ≤ ∑ ε ∈ 𝒢, ∑ ε' ∈ 𝒢, Real.exp ((n : ℝ) * t * S ε ε') :=
            Finset.sum_le_sum fun ε _ => Finset.sum_le_sum fun ε' _ => hexp_term ε ε'
        _ ≤ ∑ ε ∈ 𝒢, ∑ ε' : UpperPair d → Bool, Real.exp ((n : ℝ) * t * S ε ε') :=
            Finset.sum_le_sum fun ε _ =>
              Finset.sum_le_univ_sum_of_nonneg fun ε' => (Real.exp_pos _).le
        _ ≤ ∑ ε : UpperPair d → Bool, ∑ ε' : UpperPair d → Bool,
              Real.exp ((n : ℝ) * t * S ε ε') :=
            Finset.sum_le_univ_sum_of_nonneg fun ε =>
              Finset.sum_nonneg fun ε' _ => (Real.exp_pos _).le
    have hcosh_exact : ∑ ε : UpperPair d → Bool, ∑ ε' : UpperPair d → Bool,
          Real.exp ((n : ℝ) * t * S ε ε') =
        ((2 : ℝ) ^ m) ^ 2 * (Real.cosh ((n : ℝ) * t)) ^ m := by
      have hinner : ∀ ε : UpperPair d → Bool,
          ∑ ε' : UpperPair d → Bool, Real.exp ((n : ℝ) * t * S ε ε') =
            (2 : ℝ) ^ m * (Real.cosh ((n : ℝ) * t)) ^ m := fun ε => by
        have hprod : ∀ ε' : UpperPair d → Bool,
            Real.exp ((n : ℝ) * t * S ε ε') =
              ∏ p : UpperPair d, Real.exp (if ε p = ε' p then (n : ℝ) * t else -((n : ℝ) * t)) :=
          fun ε' => by
            dsimp only [S]
            rw [Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun p _ => by split_ifs <;> ring_nf
        simp_rw [hprod]
        rw [← Fintype.prod_sum (fun (p : UpperPair d) (b : Bool) =>
          Real.exp (if ε p = b then (n : ℝ) * t else -((n : ℝ) * t)))]
        have hfac : ∀ p : UpperPair d,
            (∑ b : Bool, Real.exp (if ε p = b then (n : ℝ) * t else -((n : ℝ) * t))) =
              2 * Real.cosh ((n : ℝ) * t) := fun p => by
          rw [Fintype.sum_bool, Real.cosh_eq]
          cases ε p <;> simp <;> ring
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, mul_pow]
        dsimp only [m]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      ring
    have hcosh_ub : (Real.cosh ((n : ℝ) * t)) ^ m ≤
        Real.exp ((n : ℝ) ^ 2 * α ^ 4 / (20736 * (d : ℝ) ^ 2)) := by
      have hcosh_le : Real.cosh ((n : ℝ) * t) ≤ Real.exp (((n : ℝ) * t) ^ 2 / 2) := by
        rw [Real.cosh_eq]; exact cosh_le_exp_sq_div_two ((n : ℝ) * t)
      have h1 : (Real.cosh ((n : ℝ) * t)) ^ m ≤
          (Real.exp (((n : ℝ) * t) ^ 2 / 2)) ^ m :=
        pow_le_pow_left₀ (Real.cosh_pos _).le hcosh_le m
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.mpr ?_)
      have hm_le : (m : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
        have hm_nat : 2 * m ≤ d * d := by
          have h1' : m = d * (d - 1) / 2 := card_upperPair d
          have h2' : 2 * (d * (d - 1) / 2) ≤ d * (d - 1) := Nat.mul_div_le _ 2
          have h3' : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
          omega
        have hcast : ((2 * m : ℕ) : ℝ) ≤ ((d * d : ℕ) : ℝ) := Nat.cast_le.mpr hm_nat
        push_cast at hcast; linarith
      calc (m : ℝ) * (((n : ℝ) * t) ^ 2 / 2)
          ≤ ((d : ℝ) ^ 2 / 2) * (((n : ℝ) * t) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = (n : ℝ) ^ 2 * α ^ 4 / (20736 * (d : ℝ) ^ 2) := by
            dsimp only [t]; field_simp [hd_pos.ne']; ring
    have hratio : ((𝒢.card : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ m) ^ 2 ≤ ((100 : ℝ) / 99) ^ 2 := by
      have h1 : (2 : ℝ) ^ m / (𝒢.card : ℝ) ≤ 100 / 99 := by
        have hcard_pos : (0 : ℝ) < (𝒢.card : ℝ) := Nat.cast_pos.mpr h𝒢_pos
        rw [div_le_div_iff₀ hcard_pos (by norm_num)]
        have hcast : ((99 * 2 ^ m : ℕ) : ℝ) ≤ ((100 * 𝒢.card : ℕ) : ℝ) :=
          Nat.cast_le.mpr h𝒢_card
        push_cast at hcast; linarith
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have hrew : ((𝒢.card : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ m) ^ 2 = ((2 : ℝ) ^ m / (𝒢.card : ℝ)) ^ 2 := by
        rw [div_pow, div_eq_inv_mul]
      rwa [hrew]
    calc ((𝒢.card : ℝ) ^ 2)⁻¹ * ∑ ε ∈ 𝒢, ∑ ε' ∈ 𝒢, (1 + t * S ε ε') ^ n
        ≤ ((𝒢.card : ℝ) ^ 2)⁻¹ *
            (((2 : ℝ) ^ m) ^ 2 * (Real.cosh ((n : ℝ) * t)) ^ m) := by
          rw [← hcosh_exact]
          exact mul_le_mul_of_nonneg_left hsum_le_univ (by positivity)
      _ = (((𝒢.card : ℝ) ^ 2)⁻¹ * ((2 : ℝ) ^ m) ^ 2) * (Real.cosh ((n : ℝ) * t)) ^ m := by ring
      _ ≤ ((100 : ℝ) / 99) ^ 2 * Real.exp ((n : ℝ) ^ 2 * α ^ 4 / (20736 * (d : ℝ) ^ 2)) :=
          mul_le_mul hratio hcosh_ub (by positivity) (by positivity)
  -- Compare (13/9) / (100/99)^2 = 14157/10000 > 1.3 > exp(1/4)
  have hexp_quarter : Real.exp (1 / 4 : ℝ) < (13 / 9 : ℝ) / ((100 / 99 : ℝ) ^ 2) := by
    have hlt13 : Real.exp (1 / 4 : ℝ) < 13 / 10 := by
      have hpow4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (13 / 10 : ℝ) ^ 4 := by
        rw [← Real.exp_nat_mul]
        norm_num
        exact lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hpos := Real.exp_pos (1 / 4 : ℝ)
      by_contra hge
      push Not at hge
      have hsq : (13 / 10 : ℝ) ^ 2 ≤ (Real.exp (1 / 4 : ℝ)) ^ 2 := by nlinarith
      have h4 : (13 / 10 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 := by nlinarith
      linarith
    linarith
  have hexp_ge : Real.exp (1 / 4 : ℝ) ≤
      Real.exp ((n : ℝ) ^ 2 * α ^ 4 / (20736 * (d : ℝ) ^ 2)) := by
    have h1 : (13 / 9 : ℝ) / ((100 / 99 : ℝ) ^ 2) ≤
        Real.exp ((n : ℝ) ^ 2 * α ^ 4 / (20736 * (d : ℝ) ^ 2)) := by
      rw [div_le_iff₀ (by norm_num)]
      linarith
    exact hexp_quarter.le.trans h1
  have harg : (1 / 4 : ℝ) ≤ (n : ℝ) ^ 2 * α ^ 4 / (20736 * (d : ℝ) ^ 2) :=
    Real.exp_le_exp.mp hexp_ge
  rw [le_div_iff₀ (by positivity)] at harg
  have hsq_n : (72 * (d : ℝ)) ^ 2 ≤ ((n : ℝ) * α ^ 2) ^ 2 := by nlinarith
  have hlin : 72 * (d : ℝ) ≤ (n : ℝ) * α ^ 2 := by
    nlinarith [show (0 : ℝ) ≤ (n : ℝ) * α ^ 2 by positivity]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma 2.4 (`BOW17`), Part 1 — Trace-distance lower bound at `I_d / d`** (`main.tex` L494,
L1171–1175): for every `d ≥ 2` and `0 < ε ≤ 1 / 600`, any quantum state certification protocol on
`n` copies that accepts `σ = (1 / d) • 1` with probability `≥ 2/3` and rejects every density matrix
`ρ` with `‖ρ - σ‖₁ > ε` (in fact even `traceDistance ρ σ > ε`) with probability `≥ 2/3` requires
`d / (5000 ε²) ≤ n`. -/
theorem lemma_2_4_certification_lower_maximallyMixed_trace {d n : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 600)
    (M : CertificationProtocol (Fin d) n)
    (hacc : (2 : ℝ) / 3 ≤ acceptProb M (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)))
    (hrej : ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      ε < traceDistance ρ (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) →
      acceptProb M ρ ≤ (1 : ℝ) / 3) :
    (d : ℝ) / (5000 * ε ^ 2) ≤ (n : ℝ) := by
  have hm := certification_lower_maximallyMixed_master hd (α := 600 * ε)
    (by positivity) (by linarith) M hacc (fun {ρ} hρ hfar => by
      refine hrej hρ ?_
      have htd : traceDistance ρ (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
          (ρ - ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)).traceNorm / 2 := by
        simp [traceDistance, div_eq_inv_mul]
      linarith)
  calc (d : ℝ) / (5000 * ε ^ 2)
      = 72 * (d : ℝ) / (600 * ε) ^ 2 := by ring
    _ ≤ (n : ℝ) := hm

/-- **Lemma 2.4 (`BOW17`), Part 1 — Trace-norm (`‖ρ - σ‖₁ > ε`) lower bound at `I_d / d`**:
immediate corollary of `lemma_2_4_certification_lower_maximallyMixed_trace`. -/
theorem lemma_2_4_certification_lower_maximallyMixed_traceNorm {d n : ℕ} (hd : 2 ≤ d)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 600)
    (M : CertificationProtocol (Fin d) n)
    (hacc : (2 : ℝ) / 3 ≤ acceptProb M (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)))
    (hrej : ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      ε < (ρ - ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)).traceNorm →
      acceptProb M ρ ≤ (1 : ℝ) / 3) :
    (d : ℝ) / (5000 * ε ^ 2) ≤ (n : ℝ) :=
  lemma_2_4_certification_lower_maximallyMixed_trace hd hε_pos hε_le M hacc fun {ρ} hρ htd =>
    hrej hρ (by
      have h := (show traceDistance ρ (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
          (ρ - ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)).traceNorm / 2 by
        simp [traceDistance, div_eq_inv_mul])
      linarith)

/-- **Lemma 2.4 (`BOW17`), Part 1 — Infidelity lower bound at `I_d / d`** (`main.tex` L494,
L1177–1181): for every `d ≥ 2` and `0 < δ ≤ 1 / 720000`, any quantum state certification protocol on
`n` copies that accepts `σ = (1 / d) • 1` with probability `≥ 2/3` and rejects every density matrix
`ρ` with `F(ρ, σ) < 1 - δ` with probability `≥ 2/3` requires `d / (10000 δ) ≤ n`. -/
theorem lemma_2_4_certification_lower_maximallyMixed_infidelity {d n : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 720000)
    (M : CertificationProtocol (Fin d) n)
    (hacc : (2 : ℝ) / 3 ≤ acceptProb M (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)))
    (hrej : ∀ {ρ : Matrix (Fin d) (Fin d) ℂ}, IsDensityMatrix ρ →
      rootFidelity ρ (((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)) < 1 - δ →
      acceptProb M ρ ≤ (1 : ℝ) / 3) :
    (d : ℝ) / (10000 * δ) ≤ (n : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  set σ : Matrix (Fin d) (Fin d) ℂ := ((d : ℂ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℂ)
  have hσ_d : IsDensityMatrix σ := by
    refine ⟨?_, ?_⟩
    · have heq : σ = ((d : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
        ext i j; simp [σ, Complex.real_smul]
      rw [heq]
      exact Matrix.PosSemidef.one.smul (inv_nonneg.mpr hd_pos.le)
    · simp only [σ, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  set α : ℝ := 600 * Real.sqrt (2 * δ)
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 := by
    have hsq : α ^ 2 ≤ 1 ^ 2 := by
      dsimp only [α]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    nlinarith
  have hm := certification_lower_maximallyMixed_master hd hα_pos hα_le M hacc fun {ρ} hρ hfar => by
    refine hrej hρ ?_
    have hfg := lemma_2_1_b_repaired hρ hσ_d
    have htn_gt : 2 * Real.sqrt (2 * δ) < (ρ - σ).traceNorm := by
      have h1 : 2 * Real.sqrt (2 * δ) < α / 288 := by
        dsimp only [α]
        have : 0 < Real.sqrt (2 * δ) := Real.sqrt_pos.mpr (by positivity)
        linarith
      linarith
    have hsq_gt : 2 * δ < (ρ - σ).traceNorm ^ 2 / 4 := by
      have h1 : (2 * Real.sqrt (2 * δ)) ^ 2 < (ρ - σ).traceNorm ^ 2 :=
        pow_lt_pow_left₀ htn_gt (by positivity) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
      linarith
    have hf_sq : rootFidelity ρ σ ^ 2 < (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
    have hf_nn : 0 ≤ rootFidelity ρ σ := rootFidelity_nonneg ρ σ
    nlinarith
  calc (d : ℝ) / (10000 * δ)
      = 72 * (d : ℝ) / α ^ 2 := by
        dsimp only [α]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        ring
    _ ≤ (n : ℝ) := hm

end CertificationLower

end

end Papers.arxiv_2209_02240
